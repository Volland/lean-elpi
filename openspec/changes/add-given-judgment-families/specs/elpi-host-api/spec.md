## ADDED Requirements

### Requirement: LF export and certificates through the host API

`Elpi.Host` SHALL offer the Lean source of a loaded LF signature (`lfExportSource`) and the certificate of an LF answer (`lfCertify`), so that a host needs no module behind the host API. A certificate SHALL hold the statement and the proof as explicit constructor applications, and the atoms of given families the proof relies on (its leaves), in order of first use and without duplicates.

#### Scenario: A host reads the leaves of a certificate
- **WHEN** a host solves `reach 1 3` over host-answered `link` facts and calls `lfCertify` on the answer
- **THEN** the certificate lists each given atom the proof uses once, and its statement names the exported `Reach`

#### Scenario: The export is a function of the signature
- **WHEN** a host calls `lfExportSource` twice on the same loaded signature
- **THEN** the two sources are equal
