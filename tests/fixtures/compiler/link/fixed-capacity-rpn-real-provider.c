/*
 * Production provider for the canonical fixed-capacity RPN application.
 *
 * Including the audited shim rather than restating its ABI keeps this fixture
 * focused on application behavior. Its unresolved POSIX operations are
 * supplied by the explicitly later C-library input in the fixture manifest.
 */
#include "../../../../stdlib/posix-provider.c"
