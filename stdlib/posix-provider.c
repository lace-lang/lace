/*
 * Repository-owned POSIX provider boundary for Lace one-shot byte I/O.
 *
 * The ordinary Lace wrappers deliberately do not call libc directly.  This
 * small provider owns the ambient `errno` interaction and presents one stable,
 * scalar result protocol to the private declarations in
 * `posix-implementation.lace`.  It does not retry, allocate, or translate a
 * partial transfer: each exported operation invokes exactly one POSIX
 * primitive and reports exactly that primitive's result.
 *
 * A failed POSIX call makes `errno` meaningful only until another operation
 * can replace it.  Each wrapper therefore snapshots `errno` in the statement
 * immediately following `read` or `write`, before even branching on the
 * result.  Successful byte counts stay nonnegative.  Failure values use -1
 * for EINTR, -2 when the provider cannot faithfully encode errno, and
 * -(errno + 2) for every other positive errno value.
 */

#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <sys/types.h>
#include <unistd.h>

/*
 * Convert one captured errno value without relying on signed overflow.
 *
 * POSIX defines errno values as positive `int` values, but this boundary is
 * intentionally defensive: zero, negative values, and any positive value that
 * does not leave room for the two reserved codes become the provider-invalid
 * sentinel.  Comparing through `uintmax_t` keeps the range proof explicit
 * before the conversion to `ssize_t` and the following addition/negation.
 */
static ssize_t lace_posix_encode_error(int error_code)
{
    if (error_code == EINTR) {
        return -1;
    }
    if (error_code <= 0) {
        return -2;
    }
    if ((uintmax_t)error_code > (uintmax_t)SSIZE_MAX - 2u) {
        return -2;
    }
    return -((ssize_t)error_code + 2);
}

ssize_t lace_posix_read_once(int descriptor, void *destination, size_t count)
{
    ssize_t const result = read(descriptor, destination, count);
    int const error_code = errno;

    if (result >= 0) {
        return result;
    }
    return lace_posix_encode_error(error_code);
}

ssize_t lace_posix_write_once(
    int descriptor,
    void const *source,
    size_t count)
{
    ssize_t const result = write(descriptor, source, count);
    int const error_code = errno;

    if (result >= 0) {
        return result;
    }
    return lace_posix_encode_error(error_code);
}
