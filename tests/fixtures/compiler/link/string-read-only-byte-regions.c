#include <stddef.h>

_Static_assert(sizeof(unsigned char) == 1,
               "the fixture requires addressable C bytes");

static int next_expected_position = 0;
static int observation_failed = 0;

int lace_fixture_verify_empty_string_region(
    const unsigned char *bytes,
    size_t count)
{
    (void)bytes;
    return count == 0;
}

int lace_fixture_verify_complete_string_region(
    const unsigned char *bytes,
    size_t count)
{
    return count == 5
        && bytes[0] == 'A'
        && bytes[1] == 0
        && bytes[2] == 0xc3
        && bytes[3] == 0xa9
        && bytes[4] == 'Z';
}

int lace_fixture_verify_partial_string_region(
    const unsigned char *bytes,
    size_t count)
{
    return count == 3
        && bytes[0] == 0
        && bytes[1] == 0xc3
        && bytes[2] == 0xa9;
}

void lace_fixture_observe_string_region_order(int expected_position)
{
    if (expected_position != next_expected_position) {
        observation_failed = 1;
    }
    next_expected_position += 1;
}

int lace_fixture_observe_string_region_marker(int expected_position)
{
    lace_fixture_observe_string_region_order(expected_position);
    return 99;
}

int lace_fixture_verify_mixed_string_array_regions(
    const unsigned char *text,
    size_t text_count,
    int marker,
    const unsigned char *array,
    size_t array_count)
{
    return !observation_failed
        && next_expected_position == 7
        && text_count == 3
        && text[0] == 0
        && text[1] == 0xc3
        && text[2] == 0xa9
        && marker == 99
        && array_count == 2
        && array[0] == 20
        && array[1] == 30;
}
