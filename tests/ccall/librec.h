#ifndef STAVE_CCALL_LIBREC_H
#define STAVE_CCALL_LIBREC_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct RecStruct {
    int32_t id;
    uint8_t tag;
    int16_t flags;
    double value;
    uint64_t count;
} RecStruct;

#define REC_DIRTY_PATTERN 0xdeadbeefcafebabeULL

void rec_reset(void);
void rec_dump(void);
uint32_t rec_count(void);
uint32_t rec_align_bad(void);
int32_t rec_ctor_ran(void);
uint64_t rec_last_hash(void);

void rec_unit(void);
_Noreturn void rec_exit(int32_t code);

bool rec_bool(bool a);
int8_t rec_i8(int8_t a);
uint8_t rec_u8(uint8_t a);
int16_t rec_i16(int16_t a);
uint16_t rec_u16(uint16_t a);
int32_t rec_i32(int32_t a);
uint32_t rec_u32(uint32_t a);
int64_t rec_i64(int64_t a);
uint64_t rec_u64(uint64_t a);
intptr_t rec_isize(intptr_t a);
uintptr_t rec_usize(uintptr_t a);
float rec_f32(float a);
double rec_f64(double a);

int64_t rec_all_scalars(
    bool b,
    int8_t a8,
    uint8_t u8v,
    int16_t a16,
    uint16_t u16v,
    int32_t a32,
    uint32_t u32v,
    int64_t a64,
    uint64_t u64v,
    intptr_t isz,
    uintptr_t usz,
    float f32v,
    double f64v
);

uint64_t rec_ptr_const_u8(const uint8_t *p, size_t n);
size_t rec_ptr_mut_u8(uint8_t *p, size_t n, uint8_t fill);
double rec_struct_read(const RecStruct *s);
void rec_struct_write(
    RecStruct *s,
    int32_t id,
    uint8_t tag,
    int16_t flags,
    double value,
    uint64_t count
);
const uint8_t *rec_ptr_roundtrip(const uint8_t *p);

int64_t rec_ai0(void);
int64_t rec_ai1(int64_t a0);
int64_t rec_ai2(int64_t a0, int64_t a1);
int64_t rec_ai3(int64_t a0, int64_t a1, int64_t a2);
int64_t rec_ai4(int64_t a0, int64_t a1, int64_t a2, int64_t a3);
int64_t rec_ai5(int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4);
int64_t rec_ai6(int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5);
int64_t rec_ai7(int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t a6);
int64_t rec_ai8(int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t a6, int64_t a7);
int64_t rec_ai9(int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t a6, int64_t a7, int64_t a8);
int64_t rec_ai10(int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t a6, int64_t a7, int64_t a8, int64_t a9);
int64_t rec_ai11(int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t a6, int64_t a7, int64_t a8, int64_t a9, int64_t a10);
int64_t rec_ai12(int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t a6, int64_t a7, int64_t a8, int64_t a9, int64_t a10, int64_t a11);

double rec_af0(void);
double rec_af1(double a0);
double rec_af2(double a0, double a1);
double rec_af3(double a0, double a1, double a2);
double rec_af4(double a0, double a1, double a2, double a3);
double rec_af5(double a0, double a1, double a2, double a3, double a4);
double rec_af6(double a0, double a1, double a2, double a3, double a4, double a5);
double rec_af7(double a0, double a1, double a2, double a3, double a4, double a5, double a6);
double rec_af8(double a0, double a1, double a2, double a3, double a4, double a5, double a6, double a7);
double rec_af9(double a0, double a1, double a2, double a3, double a4, double a5, double a6, double a7, double a8);
double rec_af10(double a0, double a1, double a2, double a3, double a4, double a5, double a6, double a7, double a8, double a9);
double rec_af11(double a0, double a1, double a2, double a3, double a4, double a5, double a6, double a7, double a8, double a9, double a10);
double rec_af12(double a0, double a1, double a2, double a3, double a4, double a5, double a6, double a7, double a8, double a9, double a10, double a11);

float rec_f32_12(
    float a0, float a1, float a2, float a3, float a4, float a5,
    float a6, float a7, float a8, float a9, float a10, float a11
);

double rec_mix(
    int64_t i0, double f0, int32_t i1, float f1, int64_t i2, double f2,
    int64_t i3, double f3, int64_t i4, double f4, int64_t i5, double f5,
    int64_t i6, double f6, int64_t i7, double f7, int64_t i8, double f8
);

int64_t rec_mix_narrow(
    bool b, int8_t i8v, float f0, uint16_t u16v, double f1, int16_t i16v,
    uint8_t u8v, int32_t i32v, uint32_t u32v, float f2, intptr_t isz,
    uintptr_t usz, double f3
);

int64_t rec_var_int(int32_t count, ...);
double rec_var_flt(int32_t count, ...);
double rec_var_mix(const uint8_t *tag, int32_t ni, int32_t nf, ...);
double rec_var_types(const uint8_t *spec, ...);

bool rec_dirty_bool(bool x);
int8_t rec_dirty_i8(int8_t x);
uint8_t rec_dirty_u8(uint8_t x);
int16_t rec_dirty_i16(int16_t x);
uint16_t rec_dirty_u16(uint16_t x);
int32_t rec_dirty_i32(int32_t x);
uint32_t rec_dirty_u32(uint32_t x);

#endif
