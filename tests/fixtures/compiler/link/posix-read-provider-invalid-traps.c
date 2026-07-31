/* Exercise the production shim's reserved provider-invalid encoding. */
#include "../../../../stdlib/posix-provider.c"

ssize_t read(int descriptor, void *destination, size_t count)
{
    unsigned char *bytes = destination;
    size_t index = 0;
    (void)descriptor;
    while (index < count) {
        bytes[index] = 201;
        ++index;
    }
    errno = 0;
    return -1;
}
