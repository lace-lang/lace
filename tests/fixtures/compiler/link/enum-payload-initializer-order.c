/*
 * Enum-payload order observation is deliberately stateful, so source
 * evaluation order becomes one native executable result. This self-contained
 * sidecar calls no library API and enters the Lace build only as an explicit
 * object.
 */

static int next_expected_position = 0;
static int observation_failed = 0;

/*
 * Every call must present the position currently expected by the sidecar.
 * Advancing after every observation detects duplicates and reordering
 * immediately, while the final position also detects omitted calls.
 */
static void observe_position(int expected_position)
{
    if (expected_position != next_expected_position)
    {
        observation_failed = 1;
    }
    next_expected_position += 1;
}

int lace_fixture_observe_enum_payload_value(int expected_position, int value)
{
    observe_position(expected_position);
    return value;
}

void lace_fixture_observe_enum_payload_unit(int expected_position)
{
    observe_position(expected_position);
}

int lace_fixture_enum_payload_status(void)
{
    return observation_failed || next_expected_position != 3;
}
