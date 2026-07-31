#include <stddef.h>

_Static_assert(sizeof(unsigned char) == 1,
               "the fixture requires addressable C bytes");

int lace_fixture_mutate_middle(unsigned char *bytes, size_t count)
{
    if (count != 2) {
        return 0;
    }
    bytes[0] = 21;
    bytes[1] = 31;
    return 1;
}

int lace_fixture_verify_complete(const unsigned char *bytes, size_t count)
{
    return count == 4
        && bytes[0] == 10
        && bytes[1] == 21
        && bytes[2] == 31
        && bytes[3] == 40;
}

int lace_fixture_mutate_distinct(
    unsigned char *first,
    size_t first_count,
    int marker,
    unsigned char *second,
    size_t second_count)
{
    if (first_count != 2 || marker != 99 || second_count != 2) {
        return 0;
    }
    first[0] = 12;
    first[1] = 13;
    second[0] = 15;
    second[1] = 16;
    return 1;
}

int lace_fixture_verify_distinct(
    const unsigned char *first,
    size_t first_count,
    const unsigned char *second,
    size_t second_count)
{
    return first_count == 4
        && second_count == 4
        && first[0] == 1
        && first[1] == 12
        && first[2] == 13
        && first[3] == 4
        && second[0] == 15
        && second[1] == 16
        && second[2] == 7
        && second[3] == 8;
}

int lace_fixture_accept_empty_mutable(unsigned char *bytes, size_t count)
{
    (void)bytes;
    return count == 0;
}

int lace_fixture_accept_empty_read_only(
    const unsigned char *bytes,
    size_t count)
{
    (void)bytes;
    return count == 0;
}

int lace_fixture_accept_empty_at_end(
    const unsigned char *bytes,
    size_t count)
{
    (void)bytes;
    return count == 0;
}
