// 고정 크기 장부: 수를 적고, 합과 최댓값을 묻고, 비운다. 할당자도 표준 라이브러리도 쓰지 않는다.
#define EXPORT(name) __attribute__((export_name(#name))) name
typedef unsigned int u32;

#define CAP 256
static u32 buf[CAP];
static u32 len;

// 적었으면 1, 꽉 찼으면 0
u32 EXPORT(add)(u32 x) {
  if (len == CAP) return 0;
  buf[len++] = x;
  return 1;
}

u32 EXPORT(sum)(void) {
  u32 s = 0;
  for (u32 i = 0; i < len; i++) s += buf[i];
  return s;
}

u32 EXPORT(largest)(void) {
  u32 m = 0;
  for (u32 i = 0; i < len; i++)
    if (buf[i] > m) m = buf[i];
  return m;
}

void EXPORT(reset)(void) { len = 0; }
