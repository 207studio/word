use std::fs::File;
use std::io;
use std::os::windows::io::{AsRawHandle, RawHandle};

pub const REPARSE_POINT: u32 = 0x400;

#[repr(C)]
#[derive(Default)]
struct FileInformation {
    attributes: u32,
    timestamps: [u32; 6],
    volume: u32,
    size: [u32; 2],
    links: u32,
    index: [u32; 2],
}

#[link(name = "kernel32")]
unsafe extern "system" {
    fn GetFileInformationByHandle(file: RawHandle, info: *mut FileInformation) -> i32;
}

pub fn identity(file: &File) -> io::Result<(u32, [u32; 2])> {
    let mut info = FileInformation::default();
    if unsafe { GetFileInformationByHandle(file.as_raw_handle(), &mut info) } == 0 {
        return Err(io::Error::last_os_error());
    }
    if info.links != 1 || info.attributes & REPARSE_POINT != 0 || info.index == [0; 2] {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "expected an identifiable regular file without links",
        ));
    }
    Ok((info.volume, info.index))
}
