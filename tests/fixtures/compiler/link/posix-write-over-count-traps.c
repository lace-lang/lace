/*
 * Exercise Lace-side rejection of a write count beyond the granted region.
 *
 * The production provider deliberately preserves a nonnegative primitive
 * result. Validation belongs to the shared Lace provider-result decoder, so a
 * count greater than the request must trap before the strong wrapper can
 * advance and present a fabricated suffix to another call.
 */
#include "../../../../stdlib/posix-provider.c"

ssize_t write(int descriptor, void const *source, size_t count)
{
    (void)descriptor;
    (void)source;
    return (ssize_t)count + 1;
}
