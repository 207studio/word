# std-fs

- Contents are bytes. `read_to_string` does not validate UTF-8; use `string_is_utf8` when that matters.
- `Err` is a positive OS error code (`GetLastError` on Windows).
- An empty path gives `ERR_NOT_FOUND`, a path over 4095 bytes gives `ERR_NAME_TOO_LONG`, a path containing NUL gives the invalid-argument code.
- `read_to_string` returns the file-too-large code above 2^28 bytes. `file_read` traps if the target `Vec` would exceed 2^28 bytes.
- `file_read` reads until `max` bytes are appended or a read comes back short. On `Err`, bytes already appended stay in the `Vec`.
- `File` closes on drop. Close errors are not reported.
