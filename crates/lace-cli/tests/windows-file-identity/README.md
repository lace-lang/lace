# Windows File Identity Tests

Run the standalone suite from the repository root on every Windows host, including hosts with LLVM installed.
It compiles the production file identity module without linking LLVM and runs the module's unit tests and the default live test.
The live test uses the Windows temporary directory and needs a volume with hard links and comparable file identities, such as NTFS.
It checks that a repeated path and a hard link identify the source, a separate file with the same contents is distinct, and the lookup skips `NUL`.

```powershell
cargo test --locked --manifest-path crates/lace-cli/tests/windows-file-identity/Cargo.toml
```

With Windows LLVM available, the production CLI manifest can also run just the module's unit tests.
The live NTFS test and the opt-in WSL case run through the standalone suite.

```powershell
cargo test --locked -p lace-cli --lib cli::file_identity
```

## Live WSL Fixture

The ignored fixture test exercises the Win32 lookups that supply WSL legacy identity evidence.
Use a running WSL distribution exposed as a Windows UNC disk share, such as `\\wsl.localhost\Ubuntu`, whose regular files supply legacy indexes when `FileIdInfo` is unavailable.
The commands below create a source, its hard link, and a distinct file on the distribution's Linux filesystem.
Replace `Ubuntu` with the distribution name if needed.

```powershell
$fixture = (wsl -d Ubuntu -- mktemp -d /tmp/lace-file-identity.XXXXXX).Trim()
'source' | wsl -d Ubuntu -- tee "$fixture/source.lace" | Out-Null
wsl -d Ubuntu -- ln -- "$fixture/source.lace" "$fixture/hard-link.lace"
wsl -d Ubuntu -- cp -- "$fixture/source.lace" "$fixture/distinct.lace"
$share = (wsl -d Ubuntu -- wslpath -w $fixture).Trim()
$env:LACE_WSL_IDENTITY_SOURCE = Join-Path $share source.lace
$env:LACE_WSL_IDENTITY_HARD_LINK = Join-Path $share hard-link.lace
$env:LACE_WSL_IDENTITY_DISTINCT = Join-Path $share distinct.lace
cargo test --locked --manifest-path crates/lace-cli/tests/windows-file-identity/Cargo.toml compares_live_wsl_legacy_file_identities -- --ignored
```

The test verifies that the source's UNC share root is a disk share before opening the three fixture paths for metadata.
It checks that a repeated path confirms identity, matching indexes under different hard-link names remain inconclusive, and the distinct file is identified as distinct.
After the test, remove the fixture files and their now-empty directory.

```powershell
wsl -d Ubuntu -- rm -- "$fixture/source.lace" "$fixture/hard-link.lace" "$fixture/distinct.lace"
wsl -d Ubuntu -- rmdir -- $fixture
```
