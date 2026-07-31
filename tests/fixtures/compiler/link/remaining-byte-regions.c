#include <stddef.h>

static int bytes_equal(
    const unsigned char *actual,
    const unsigned char *expected,
    size_t count)
{
    for (size_t index = 0; index < count; ++index) {
        if (actual[index] != expected[index]) {
            return 0;
        }
    }
    return 1;
}

int lace_fixture_verify_remaining_text(
    const unsigned char *bytes,
    size_t count,
    int scenario)
{
    static const unsigned char zero_progress[] = {'B', 'C', 'D'};
    static const unsigned char partial_progress[] = {'C', 'D'};

    switch (scenario) {
    case 0:
        return count == 3 && bytes_equal(bytes, zero_progress, 3);
    case 1:
        return count == 2 && bytes_equal(bytes, partial_progress, 2);
    case 2:
        return count == 0;
    default:
        return 0;
    }
}

int lace_fixture_mutate_remaining_array(
    unsigned char *bytes,
    size_t count,
    int scenario)
{
    switch (scenario) {
    case 0:
        if (count != 3 || bytes[0] != 20 || bytes[1] != 30 || bytes[2] != 40) {
            return 0;
        }
        bytes[0] = 21;
        bytes[1] = 31;
        bytes[2] = 41;
        return 1;
    case 1:
        if (count != 2 || bytes[0] != 30 || bytes[1] != 40) {
            return 0;
        }
        bytes[0] = 32;
        bytes[1] = 42;
        return 1;
    case 2:
        return count == 0;
    default:
        return 0;
    }
}

int lace_fixture_verify_mutated_array(
    const unsigned char *bytes,
    size_t count,
    int scenario)
{
    static const unsigned char zero_progress[] = {10, 21, 31, 41};
    static const unsigned char partial_progress[] = {10, 20, 32, 42};
    static const unsigned char full_progress[] = {10, 20, 30, 40};

    if (count != 4) {
        return 0;
    }
    switch (scenario) {
    case 0:
        return bytes_equal(bytes, zero_progress, 4);
    case 1:
        return bytes_equal(bytes, partial_progress, 4);
    case 2:
        return bytes_equal(bytes, full_progress, 4);
    default:
        return 0;
    }
}
