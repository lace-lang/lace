/*
 * A deliberately nonconforming implementation of the private provider ABI.
 * Its code denotes errno INT_MAX + 1, which fits ssize_t on the audited host
 * but cannot be represented by the Lace-facing C.Int carrier.
 */
#define _POSIX_C_SOURCE 200809L

#include <limits.h>
#include <stdint.h>
#include <sys/types.h>

_Static_assert(SSIZE_MAX > (ssize_t)INT_MAX + 2,
               "fixture requires an errno encoding wider than C int");

ssize_t lace_posix_read_once(
    int descriptor,
    void *destination,
    size_t count)
{
    unsigned char *bytes = destination;
    size_t index = 0;
    (void)descriptor;
    while (index < count) {
        bytes[index] = 203;
        ++index;
    }
    return -((ssize_t)INT_MAX + 3);
}
