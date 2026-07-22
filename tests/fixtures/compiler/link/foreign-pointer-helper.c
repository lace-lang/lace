/*
 * This sidecar deliberately calls no library API. Its helper-owned static
 * objects provide stable pointer identities for the duration of the process;
 * C alone creates, dereferences, and compares those pointers. The Lace build
 * receives this object only through its explicit --native-input argument.
 */
#include <limits.h>

_Static_assert(sizeof(int) * CHAR_BIT == 32,
               "fixture requires the audited C int width");
_Static_assert(sizeof(void *) * CHAR_BIT == 64,
               "fixture requires the audited C pointer width");
_Static_assert(sizeof(void *) == sizeof(int *),
               "fixture requires one C object-pointer carrier width");
_Static_assert(sizeof(int *) == sizeof(int **),
               "fixture requires recursive C object-pointer carrier width");

static int raw_storage = 17;
static int typed_storage = 29;
static int *nested_storage = &typed_storage;

void *lace_fixture_make_raw_pointer(void)
{
    return (void *)&raw_storage;
}

int *lace_fixture_make_typed_pointer(void)
{
    return &typed_storage;
}

int **lace_fixture_make_nested_pointer(void)
{
    return &nested_storage;
}

void *lace_fixture_make_raw_null(void)
{
    return (void *)0;
}

int *lace_fixture_make_typed_null(void)
{
    return (int *)0;
}

int lace_fixture_check_pointer_round_trip(void *raw_pointer,
                                          int *typed_pointer,
                                          int **nested_pointer,
                                          void *raw_null_pointer,
                                          int *typed_null_pointer)
{
    if (raw_pointer != (void *)&raw_storage || *(int *)raw_pointer != 17) {
        return 1;
    }
    if (typed_pointer != &typed_storage || *typed_pointer != 29) {
        return 2;
    }
    if (nested_pointer != &nested_storage || *nested_pointer != &typed_storage ||
        **nested_pointer != 29) {
        return 3;
    }
    if (raw_null_pointer != (void *)0) {
        return 4;
    }
    if (typed_null_pointer != (int *)0) {
        return 5;
    }
    return 0;
}
