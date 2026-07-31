/* Exercise Lace-side rejection of a provider count beyond its exact region. */
#include "../../../../stdlib/posix-provider.c"

ssize_t read(int descriptor, void *destination, size_t count)
{
    unsigned char *bytes = destination;
    size_t index = 0;
    (void)descriptor;
    while (index < count) {
        bytes[index] = 202;
        ++index;
    }
    return (ssize_t)count + 1;
}
