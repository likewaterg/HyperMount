#include "sm_platform.h"

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>

#include "sm_dlc_backport.h"
#include "sm_appdb.h"
#include "sm_dlc_emu_assets.h"
#include "sm_dlc_extract.h"
#include "sm_limits.h"
#include "sm_log.h"
#include "sm_paths.h"
#include "sm_pkg_native.h"
#include "sm_runtime.h"
#include "sm_scan.h"

#define DLC_CACHE_ROOT "/data/hypermount/dlc"
#define DLC_MAX_ENTRIES 256
#define DLC_MAX_TITLE_ID 16
#define DLC_MAX_DIR_NAME 32
#define DLC_MAX_SIZE 131072

typedef struct {
  char content_id[48];
  char dir_name[32];
  char title_name[129];
  char version[13];
  char pkg_path[MAX_PATH];
  uint64_t pkg_size;
  int64_t pkg_mtime;
} dlc_entry_t;

typedef struct {
  const char *name;
  const unsigned char *data;
  size_t len;
} dlc_module_asset_t;

static const dlc_module_asset_t g_modules[] = {
    {"libSceAppContent.sprx", dlc_emu_appcontent_sprx,
     DLC_EMU_APPCONTENT_SPRX_LEN},
    {"libSceNpEntitlementAccess.sprx", dlc_emu_np_entitlement_sprx,
     DLC_EMU_NP_ENTITLEMENT_SPRX_LEN},
    {"libSceGameUpdate.sprx", dlc_emu_game_update_sprx,
     DLC_EMU_GAME_UPDATE_SPRX_LEN},
};

static pthread_mutex_t g_dlc_backport_mutex = PTHREAD_MUTEX_INITIALIZER;
static bool g_dlc_backport_stopping = false;

static bool path_exists(const char *path) {
  struct stat st;
  return lstat(path, &st) == 0;
}

static bool is_dir_path(const char *path) {
  struct stat st;
  return stat(path, &st) == 0 && S_ISDIR(st.st_mode);
}

static int mkdir_p(const char *path) {
  char tmp[MAX_PATH];
  size_t len = strlen(path);
  if (len == 0 || len >= sizeof(tmp)) return -1;
  memcpy(tmp, path, len + 1);
  for (size_t i = 1; i <= len; ++i) {
    if (i == len || tmp[i] == '/') {
      char saved = tmp[i];
      tmp[i] = '\0';
      if (tmp[0] && mkdir(tmp, 0777) != 0 && errno != EEXIST) return -1;
      tmp[i] = saved;
    }
  }
  return 0;
}

static int remove_tree(const char *path) {
  struct stat st;
  if (lstat(path, &st) != 0) return errno == ENOENT ? 0 : -1;
  if (!S_ISDIR(st.st_mode)) return unlink(path) == 0 ? 0 : -1;
  DIR *d = opendir(path);
  if (!d) return -1;
  struct dirent *ent;
  int rc = 0;
  while ((ent = readdir(d)) != NULL) {
    if (!strcmp(ent->d_name, ".") || !strcmp(ent->d_name, "..")) continue;
    char child[MAX_PATH];
    int n = snprintf(child, sizeof(child), "%s/%s", path, ent->d_name);
    if (n <= 0 || (size_t)n >= sizeof(child)) { rc = -1; continue; }
    if (remove_tree(child) != 0) rc = -1;
  }
  closedir(d);
  if (rmdir(path) != 0) rc = -1;
  return rc;
}

static bool write_all_fd(int fd, const void *data, size_t len) {
  const unsigned char *p = data;
  size_t done = 0;
  while (done < len) {
    ssize_t n = write(fd, p + done, len - done);
    if (n < 0) {
      if (errno == EINTR) continue;
      return false;
    }
    done += (size_t)n;
  }
  return true;
}

static bool write_file_atomic(const char *path, const void *data, size_t len) {
  char tmp[MAX_PATH];
  int n = snprintf(tmp, sizeof(tmp), "%s.tmp.%ld", path, (long)getpid());
  if (n <= 0 || (size_t)n >= sizeof(tmp)) return false;
  int fd = open(tmp, O_WRONLY | O_CREAT | O_TRUNC, 0666);
  if (fd < 0) return false;
  bool ok = write_all_fd(fd, data, len);
  if (close(fd) != 0) ok = false;
  if (!ok) {
    unlink(tmp);
    return false;
  }
  if (rename(tmp, path) != 0) {
    unlink(tmp);
    return false;
  }
  return true;
}

static bool read_text_file(const char *path, char *buf, size_t cap, size_t *len_out) {
  if (cap == 0) return false;
  int fd = open(path, O_RDONLY);
  if (fd < 0) return false;
  size_t total = 0;
  while (total + 1 < cap) {
    ssize_t n = read(fd, buf + total, cap - 1 - total);
    if (n < 0) {
      if (errno == EINTR) continue;
      close(fd);
      return false;
    }
    if (n == 0) break;
    total += (size_t)n;
  }
  close(fd);
  buf[total] = '\0';
  if (len_out) *len_out = total;
  return true;
}

static bool copy_file_contents(const char *src, const char *dst) {
  int in = open(src, O_RDONLY);
  if (in < 0) return false;
  int out = open(dst, O_WRONLY | O_CREAT | O_TRUNC, 0666);
  if (out < 0) {
    close(in);
    return false;
  }
  size_t buf_size = 65536;
  unsigned char *buf = malloc(buf_size);
  if (!buf) { close(in); close(out); unlink(dst); return false; }
  bool ok = true;
  for (;;) {
    ssize_t n = read(in, buf, buf_size);
    if (n < 0) {
      if (errno == EINTR) continue;
      ok = false;
      break;
    }
    if (n == 0) break;
    if (!write_all_fd(out, buf, (size_t)n)) { ok = false; break; }
  }
  free(buf);
  if (close(in) != 0) ok = false;
  if (close(out) != 0) ok = false;
  if (!ok) unlink(dst);
  return ok;
}

static bool copy_tree_contents(const char *src, const char *dst) {
  if (mkdir_p(dst) != 0) return false;
  DIR *d = opendir(src);
  if (!d) return false;
  bool ok = true;
  struct dirent *ent;
  while ((ent = readdir(d)) != NULL) {
    if (!strcmp(ent->d_name, ".") || !strcmp(ent->d_name, "..")) continue;
    char s[MAX_PATH], t[MAX_PATH];
    int ns = snprintf(s, sizeof(s), "%s/%s", src, ent->d_name);
    int nt = snprintf(t, sizeof(t), "%s/%s", dst, ent->d_name);
    if (ns <= 0 || (size_t)ns >= sizeof(s) || nt <= 0 || (size_t)nt >= sizeof(t)) {
      ok = false;
      break;
    }
    struct stat st;
    if (lstat(s, &st) != 0) { ok = false; break; }
    if (S_ISDIR(st.st_mode)) {
      if (!copy_tree_contents(s, t)) { ok = false; break; }
    } else if (S_ISREG(st.st_mode)) {
      if (!copy_file_contents(s, t)) { ok = false; break; }
    }
  }
  closedir(d);
  return ok;
}

static bool valid_content_id(const char *cid) {
  size_t len = strlen(cid);
  if (len < 21 || len >= 48) return false;
  if (cid[6] != '-' || cid[16] != '_' || cid[17] != '0' || cid[18] != '0' ||
      cid[19] != '-')
    return false;
  for (size_t i = 0; i < len; ++i) {
    unsigned char c = (unsigned char)cid[i];
    if (!((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') ||
          (c >= '0' && c <= '9') || c == '-' || c == '_'))
      return false;
  }
  return true;
}

static bool title_cache_root_path(const char *title_id, char out[MAX_PATH]) {
  int n = snprintf(out, MAX_PATH, "%s/%s", DLC_CACHE_ROOT, title_id);
  return n > 0 && n < MAX_PATH;
}

static bool ensure_title_cache_root(const char *title_id, char out[MAX_PATH]) {
  if (!title_cache_root_path(title_id, out)) return false;
  return mkdir_p(out) == 0;
}

static bool find_dlc_pkg_path(const char *title_id, const char *dir_name,
                              char out[MAX_PATH]) {
  const char *roots[] = {"/user", "/mnt/ext0/user", "/mnt/ext1/user"};
  for (size_t i = 0; i < sizeof(roots) / sizeof(roots[0]); ++i) {
    int n = snprintf(out, MAX_PATH, "%s/addcont/%s/%s/ac.pkg", roots[i],
                     title_id, dir_name);
    if (n > 0 && n < MAX_PATH && path_exists(out)) return true;
  }
  out[0] = '\0';
  return false;
}

static size_t collect_installed_dlc(const char *title_id, dlc_entry_t *out,
                                    size_t max_out) {
  enum { PAGE = 16, LIMIT = DLC_MAX_ENTRIES };
  sm_pkg_native_addcont_t page[PAGE];
  uint64_t total = 0;
  size_t offset = 0;
  size_t count = 0;
  while (offset < LIMIT && count < max_out) {
    memset(page, 0, sizeof(page));
    int rc = sceAppInstUtilGetAddcontInfoList2(title_id, 0, (int)offset, PAGE,
                                               page, &total);
    if (rc != 0) {
      log_debug("  [DLC] addon list failed for %s: 0x%08X", title_id,
                (unsigned)rc);
      break;
    }
    if (total > INT64_MAX) break;
    size_t n = total > offset ? (size_t)(total - offset) : 0;
    if (n > PAGE) n = PAGE;
    if (n == 0) break;
    for (size_t i = 0; i < n && count < max_out; ++i) {
      sm_pkg_native_addcont_t *e = &page[i];
      e->content_id[sizeof(e->content_id) - 1] = '\0';
      e->version[sizeof(e->version) - 1] = '\0';
      e->title_name[sizeof(e->title_name) - 1] = '\0';
      if (!valid_content_id(e->content_id)) continue;
      const char *dir = e->content_id + strlen(e->content_id) - 16;
      dlc_entry_t *d = &out[count];
      memset(d, 0, sizeof(*d));
      strlcpy(d->content_id, e->content_id, sizeof(d->content_id));
      strlcpy(d->dir_name, dir, sizeof(d->dir_name));
      strlcpy(d->title_name, e->title_name, sizeof(d->title_name));
      strlcpy(d->version, e->version, sizeof(d->version));
      if (!find_dlc_pkg_path(title_id, d->dir_name, d->pkg_path)) {
        log_debug("  [DLC] %s: ac.pkg missing for %s", title_id,
                  d->content_id);
        continue;
      }
      struct stat st;
      if (stat(d->pkg_path, &st) != 0) continue;
      d->pkg_size = (uint64_t)st.st_size;
      d->pkg_mtime = (int64_t)st.st_mtime;
      count++;
    }
    offset += n;
    if (offset >= total) break;
  }
  /* Stable order by content_id keeps mount slots stable across runs. */
  for (size_t i = 1; i < count; ++i) {
    dlc_entry_t key = out[i];
    size_t j = i;
    while (j > 0 && strcmp(out[j - 1].content_id, key.content_id) > 0) {
      out[j] = out[j - 1];
      j--;
    }
    out[j] = key;
  }
  return count;
}

static void build_state_text(const char *title_id, const dlc_entry_t *entries,
                             size_t count, char *buf, size_t cap) {
  size_t used = 0;
  used += (size_t)snprintf(buf + used, cap - used, "%s\n", title_id);
  for (size_t i = 0; i < count && used < cap; ++i)
    used += (size_t)snprintf(buf + used, cap - used, "%s|%s|%llu|%lld\n",
                             entries[i].content_id, entries[i].dir_name,
                             (unsigned long long)entries[i].pkg_size,
                             (long long)entries[i].pkg_mtime);
}

static int dlc_extract_filter(const char *path, void *user) {
  (void)user;
  return strncmp(path, "sce_sys/", 8) != 0;
}

static bool verify_backport_ready(const char *backport_root, size_t count) {
  char path[MAX_PATH];
  int n = snprintf(path, sizeof(path), "%s/dlc_emu.ini", backport_root);
  if (n <= 0 || (size_t)n >= sizeof(path) || !path_exists(path)) return false;
  n = snprintf(path, sizeof(path), "%s/fakelib", backport_root);
  if (n <= 0 || (size_t)n >= sizeof(path) || !is_dir_path(path)) return false;
  for (size_t i = 0; i < sizeof(g_modules) / sizeof(g_modules[0]); ++i) {
    n = snprintf(path, sizeof(path), "%s/fakelib/%s", backport_root,
                 g_modules[i].name);
    if (n <= 0 || (size_t)n >= sizeof(path)) return false;
    struct stat st;
    if (stat(path, &st) != 0 || !S_ISREG(st.st_mode) ||
        (uint64_t)st.st_size != (uint64_t)g_modules[i].len)
      return false;
  }
  for (size_t i = 0; i < count; ++i) {
    n = snprintf(path, sizeof(path), "%s/addcont%zu", backport_root, i);
    if (n <= 0 || (size_t)n >= sizeof(path) || !is_dir_path(path)) return false;
  }
  return true;
}

static bool write_module_assets(const char *backport_root) {
  char dir[MAX_PATH], path[MAX_PATH];
  int n = snprintf(dir, sizeof(dir), "%s/fakelib", backport_root);
  if (n <= 0 || (size_t)n >= sizeof(dir) || mkdir_p(dir) != 0) return false;
  for (size_t i = 0; i < sizeof(g_modules) / sizeof(g_modules[0]); ++i) {
    n = snprintf(path, sizeof(path), "%s/%s", dir, g_modules[i].name);
    if (n <= 0 || (size_t)n >= sizeof(path)) return false;
    if (!write_file_atomic(path, g_modules[i].data, g_modules[i].len)) {
      log_debug("  [DLC] failed writing %s: %s", path, strerror(errno));
      return false;
    }
  }
  return true;
}

static bool write_dlc_ini(const char *backport_root, const dlc_entry_t *entries,
                          size_t count) {
  char *text = malloc(DLC_MAX_SIZE);
  if (!text) return false;
  size_t used = 0;
  bool ok = false;
  for (size_t i = 0; i < count; ++i) {
    int n = snprintf(text + used, DLC_MAX_SIZE - used,
                     "[PSAC]\ncontent_id=%s\ndownload_status=INSTALLED\n"
                     "mount_point=/app0/addcont%zu\n\n",
                     entries[i].content_id, i);
    if (n <= 0 || (size_t)n >= DLC_MAX_SIZE - used) goto out;
    used += (size_t)n;
  }
  char path[MAX_PATH];
  int n = snprintf(path, sizeof(path), "%s/dlc_emu.ini", backport_root);
  if (n > 0 && (size_t)n < sizeof(path))
    ok = write_file_atomic(path, text, used);
out:
  free(text);
  return ok;
}

static bool prepare_cache_entry(const char *cache_root, dlc_entry_t *e,
                                char cache_dir[MAX_PATH]) {
  int n = snprintf(cache_dir, MAX_PATH, "%s/%s", cache_root, e->dir_name);
  if (n <= 0 || n >= MAX_PATH) return false;
  char marker[MAX_PATH];
  n = snprintf(marker, sizeof(marker), "%s/%s.state", cache_root, e->dir_name);
  if (n <= 0 || (size_t)n >= sizeof(marker)) return false;
  char expected[128];
  int en = snprintf(expected, sizeof(expected), "%llu %lld\n",
                    (unsigned long long)e->pkg_size,
                    (long long)e->pkg_mtime);
  if (en <= 0 || (size_t)en >= sizeof(expected)) return false;
  char current[128];
  bool cache_ok = is_dir_path(cache_dir) &&
                  read_text_file(marker, current, sizeof(current), NULL) &&
                  strcmp(current, expected) == 0;
  if (!cache_ok) {
    if (remove_tree(cache_dir) != 0 && errno != ENOENT) {
      log_debug("  [DLC] cannot clear cache %s: %s", cache_dir,
                strerror(errno));
      return false;
    }
    if (mkdir_p(cache_dir) != 0) {
      log_debug("  [DLC] cannot create cache %s: %s", cache_dir,
                strerror(errno));
      return false;
    }
    char err[512] = {0};
    if (sm_dlc_extract_pkg(e->pkg_path, cache_dir, dlc_extract_filter, NULL,
                           err, sizeof(err)) != 0) {
      log_debug("  [DLC] extract failed for %s: %s", e->pkg_path, err);
      remove_tree(cache_dir);
      unlink(marker);
      return false;
    }
    if (!write_file_atomic(marker, expected, (size_t)en)) {
      log_debug("  [DLC] cannot write cache marker %s", marker);
      return false;
    }
  }
  return true;
}

static bool cleanup_title_generated(const char *title_id,
                                    const char *backport_root,
                                    const char *cache_root) {
  char path[MAX_PATH];
  int n;
  n = snprintf(path, sizeof(path), "%s/dlc_emu.ini", backport_root);
  if (n > 0 && (size_t)n < sizeof(path)) unlink(path);
  for (size_t i = 0; i < sizeof(g_modules) / sizeof(g_modules[0]); ++i) {
    n = snprintf(path, sizeof(path), "%s/fakelib/%s", backport_root,
                 g_modules[i].name);
    if (n > 0 && (size_t)n < sizeof(path)) unlink(path);
  }
  for (size_t i = 0; i < 16; ++i) {
    n = snprintf(path, sizeof(path), "%s/addcont%zu", backport_root, i);
    if (n > 0 && (size_t)n < sizeof(path) && path_exists(path))
      remove_tree(path);
  }
  (void)title_id;
  remove_tree(cache_root);
  return true;
}

bool sm_dlc_backport_prepare_title(const char *title_id) {
  if (!title_id || title_id[0] == '\0' ||
      strlen(title_id) >= DLC_MAX_TITLE_ID)
    return false;
  if (path_exists("/data/hypermount/dlc_backport.disabled")) return true;
  // PS4 add-ons are mounted by the system itself; dlc_emu is PS5-only.
  if (strncmp(title_id, "PPSA", 4) != 0)
    return true;
  if (g_dlc_backport_stopping || should_stop_requested() ||
      runtime_sleep_mode_active())
    return false;

  dlc_entry_t *entries = calloc(DLC_MAX_ENTRIES, sizeof(dlc_entry_t));
  char *state_text = NULL;
  char *state_current = NULL;
  if (!entries) return false;
  pthread_mutex_lock(&g_dlc_backport_mutex);
  bool ok = false;

  size_t count = collect_installed_dlc(title_id, entries, DLC_MAX_ENTRIES);
  char cache_root[MAX_PATH], state_path[MAX_PATH];
  if (!title_cache_root_path(title_id, cache_root)) goto out;
  char backport_root[MAX_PATH];
  if (!resolve_backport_path_for_title(title_id, NULL, backport_root)) {
    int sn = snprintf(backport_root, sizeof(backport_root), "%s/%s",
                      INSTALLED_BACKPORTS_PATH, title_id);
    if (sn <= 0 || (size_t)sn >= sizeof(backport_root)) goto out;
  }
  int sn = snprintf(state_path, sizeof(state_path), "%s/state", cache_root);
  if (sn <= 0 || (size_t)sn >= sizeof(state_path)) goto out;

  if (count == 0) {
    if (path_exists(state_path)) {
      log_debug("  [DLC] %s: no installed DLC, cleaning generated backport",
                title_id);
      cleanup_title_generated(title_id, backport_root, cache_root);
    }
    ok = true;
    goto out;
  }

  if (mkdir_p(cache_root) != 0) {
    log_debug("  [DLC] cannot prepare cache root for %s: %s", title_id,
              strerror(errno));
    goto out;
  }
  state_text = malloc(DLC_MAX_SIZE);
  state_current = malloc(DLC_MAX_SIZE);
  if (!state_text || !state_current) goto out;
  build_state_text(title_id, entries, count, state_text, DLC_MAX_SIZE);
  bool state_matches = read_text_file(state_path, state_current,
                                     DLC_MAX_SIZE, NULL) &&
                       strcmp(state_text, state_current) == 0;
  if (state_matches && verify_backport_ready(backport_root, count)) {
    ok = true;
    goto out;
  }
  if (mkdir_p(backport_root) != 0) {
    log_debug("  [DLC] cannot create backport %s: %s", backport_root,
              strerror(errno));
    goto out;
  }
  if (!write_module_assets(backport_root)) goto out;

  for (size_t i = 0; i < count; ++i) {
    if (g_dlc_backport_stopping || should_stop_requested()) goto out;
    char cache_dir[MAX_PATH];
    if (!prepare_cache_entry(cache_root, &entries[i], cache_dir)) goto out;
    char target[MAX_PATH];
    int n = snprintf(target, sizeof(target), "%s/addcont%zu", backport_root, i);
    if (n <= 0 || (size_t)n >= sizeof(target)) goto out;
    if (remove_tree(target) != 0 && errno != ENOENT) {
      log_debug("  [DLC] cannot clear %s: %s", target, strerror(errno));
      goto out;
    }
    if (!copy_tree_contents(cache_dir, target)) {
      log_debug("  [DLC] cannot copy %s -> %s: %s", cache_dir, target,
                strerror(errno));
      goto out;
    }
  }
  if (!write_dlc_ini(backport_root, entries, count)) {
    log_debug("  [DLC] cannot write dlc_emu.ini for %s", title_id);
    goto out;
  }
  if (!write_file_atomic(state_path, state_text, strlen(state_text))) {
    log_debug("  [DLC] cannot write state for %s: %s", title_id,
              strerror(errno));
    goto out;
  }
  log_debug("  [DLC] prepared %s: %zu add-on(s), backport=%s",
            title_id, count, backport_root);
  ok = true;

out:
  pthread_mutex_unlock(&g_dlc_backport_mutex);
  free(state_text);
  free(state_current);
  free(entries);
  return ok;
}

bool sm_dlc_backport_clear_title(const char *title_id) {
  if (!title_id || title_id[0] == '\0') return false;
  if (strncmp(title_id, "PPSA", 4) != 0) return true;
  char cache_root[MAX_PATH];
  if (!ensure_title_cache_root(title_id, cache_root)) return false;
  char backport_root[MAX_PATH];
  if (!resolve_backport_path_for_title(title_id, NULL, backport_root)) {
    int sn = snprintf(backport_root, sizeof(backport_root), "%s/%s",
                      INSTALLED_BACKPORTS_PATH, title_id);
    if (sn <= 0 || (size_t)sn >= sizeof(backport_root)) return false;
  }
  pthread_mutex_lock(&g_dlc_backport_mutex);
  bool ok = cleanup_title_generated(title_id, backport_root, cache_root);
  pthread_mutex_unlock(&g_dlc_backport_mutex);
  return ok;
}

bool sm_dlc_backport_get_status(const char *title_id,
                                sm_dlc_backport_status_t *out) {
  if (!out) return false;
  memset(out, 0, sizeof(*out));
  if (!title_id || title_id[0] == '\0' ||
      strlen(title_id) >= DLC_MAX_TITLE_ID)
    return false;
  if (strncmp(title_id, "PPSA", 4) != 0) {
    out->prepared = true;
    out->dlc_count = 0;
    strlcpy(out->state, "native", sizeof(out->state));
    return true;
  }
  dlc_entry_t *entries = calloc(DLC_MAX_ENTRIES, sizeof(dlc_entry_t));
  if (!entries) return false;
  pthread_mutex_lock(&g_dlc_backport_mutex);
  size_t count = collect_installed_dlc(title_id, entries, DLC_MAX_ENTRIES);
  out->dlc_count = count;
  if (!resolve_backport_path_for_title(title_id, NULL, out->backport_path)) {
    int n = snprintf(out->backport_path, sizeof(out->backport_path), "%s/%s",
                     INSTALLED_BACKPORTS_PATH, title_id);
    if (n <= 0 || (size_t)n >= sizeof(out->backport_path))
      out->backport_path[0] = '\0';
  }
  char cache_root[MAX_PATH], state_path[MAX_PATH];
  if (title_cache_root_path(title_id, cache_root)) {
    int n = snprintf(state_path, sizeof(state_path), "%s/state", cache_root);
    char *state_text = malloc(DLC_MAX_SIZE);
    char *expected = malloc(DLC_MAX_SIZE);
    bool read_ok = state_text && expected && n > 0 &&
                   (size_t)n < sizeof(state_path) &&
                   read_text_file(state_path, state_text, DLC_MAX_SIZE, NULL);
    if (read_ok && count > 0) {
      build_state_text(title_id, entries, count, expected, DLC_MAX_SIZE);
      if (strcmp(state_text, expected) == 0 &&
          verify_backport_ready(out->backport_path, count)) {
        out->prepared = true;
        strlcpy(out->state, "ready", sizeof(out->state));
      } else {
        strlcpy(out->state, "stale", sizeof(out->state));
      }
    } else if (count == 0) {
      strlcpy(out->state, "no_dlc", sizeof(out->state));
      out->prepared = true;
    } else {
      strlcpy(out->state, "pending", sizeof(out->state));
    }
    free(state_text);
    free(expected);
  } else {
    strlcpy(out->state, "no_cache", sizeof(out->state));
  }
  pthread_mutex_unlock(&g_dlc_backport_mutex);
  free(entries);
  return true;
}

bool sm_dlc_backport_prepare_all_installed(void) {
  sm_app_db_game_info_t *entries = NULL;
  size_t count = 0;
  if (!app_db_game_info_snapshot(&entries, &count)) return false;
  bool any = false;
  for (size_t i = 0; i < count; ++i) {
    if (g_dlc_backport_stopping || should_stop_requested()) break;
    if (runtime_sleep_mode_active()) break;
    if (strncmp(entries[i].title_id, "PPSA", 4) != 0) continue;
    if (entries[i].metadata_path[0] &&
        strncmp(entries[i].metadata_path, "/user/appmeta", 13) != 0)
      continue;
    if (sm_dlc_backport_prepare_title(entries[i].title_id)) any = true;
  }
  free(entries);
  return any;
}

static void *dlc_backport_worker(void *arg) {
  (void)arg;
  while (!g_dlc_backport_stopping && !should_stop_requested()) {
    if (!runtime_sleep_mode_active()) {
      (void)sm_dlc_backport_prepare_all_installed();
    }
    for (int i = 0; i < 60 && !g_dlc_backport_stopping &&
                    !should_stop_requested(); ++i) {
      if (runtime_sleep_mode_active()) break;
      usleep(1000000);
    }
  }
  return NULL;
}

static pthread_t g_dlc_worker;
static bool g_dlc_worker_started = false;

void sm_dlc_backport_start(void) {
  if (g_dlc_worker_started) return;
  g_dlc_backport_stopping = false;
  if (pthread_create(&g_dlc_worker, NULL, dlc_backport_worker, NULL) == 0)
    g_dlc_worker_started = true;
  else
    log_debug("  [DLC] background worker unavailable: %s", strerror(errno));
}

void sm_dlc_backport_stop(void) {
  g_dlc_backport_stopping = true;
  if (g_dlc_worker_started) {
    pthread_join(g_dlc_worker, NULL);
    g_dlc_worker_started = false;
  }
}

void sm_dlc_backport_shutdown(void) {
  sm_dlc_backport_stop();
}
