#include <stddef.h>

int lace_fixture_string_region_must_not_run(
    const unsigned char *bytes,
    size_t count,
    int later)
{
    (void)bytes;
    (void)count;
    (void)later;
    return 0;
}

int lace_fixture_string_region_later_must_not_run(void)
{
    return 0;
}
