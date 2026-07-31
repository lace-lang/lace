/*
 * Repetition is observed at its element-expression boundary. Exactly four
 * source expressions execute in order even though their result cardinalities
 * are 0, 1, 256, and 256 respectively.
 */

static int next_expected_position = 0;
static int observation_failed = 0;

static void observe_position(int expected_position)
{
    if (expected_position != next_expected_position)
    {
        observation_failed = 1;
    }
    next_expected_position += 1;
}

int lace_fixture_repeated_value(int expected_position, int value)
{
    observe_position(expected_position);
    return value;
}

void lace_fixture_repeated_unit(int expected_position)
{
    observe_position(expected_position);
}

int lace_fixture_repeated_status(void)
{
    return observation_failed || next_expected_position != 4;
}
