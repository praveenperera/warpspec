//! The checksums in the `BEGIN TRANSLATION` line (pcal.trans's `Validator.checksum`): the CRC-32
//! of the text's UTF-8 bytes, printed in lowercase hex without leading zeros

const fn table() -> [u32; 256] {
    let mut table = [0u32; 256];
    let mut i = 0;
    while i < 256 {
        let mut c = i as u32;
        let mut k = 0;
        while k < 8 {
            c = if c & 1 != 0 {
                0xEDB8_8320 ^ (c >> 1)
            } else {
                c >> 1
            };
            k += 1;
        }
        table[i] = c;
        i += 1;
    }
    table
}

static TABLE: [u32; 256] = table();

/// The CRC-32 (IEEE) of `bytes`
pub fn crc32(bytes: &[u8]) -> u32 {
    let mut crc = 0xFFFF_FFFFu32;
    for &b in bytes {
        crc = TABLE[((crc ^ u32::from(b)) & 0xFF) as usize] ^ (crc >> 8);
    }
    crc ^ 0xFFFF_FFFF
}

/// `Validator.checksum(String)`
pub fn checksum(text: &str) -> String {
    format!("{:x}", crc32(text.as_bytes()))
}

/// `Validator.checksum(Vector<String>)`: the lines joined with no separator
pub fn checksum_lines<S: AsRef<str>>(lines: &[S]) -> String {
    let joined: String = lines.iter().map(AsRef::as_ref).collect();
    checksum(&joined)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matches_java_crc32() {
        // java.util.zip.CRC32 of "123456789" is 0xcbf43926, and Long.toHexString drops zeros
        assert_eq!(checksum("123456789"), "cbf43926");
        assert_eq!(checksum("a"), "e8b7be43");
        assert_eq!(checksum(""), "0");
    }
}
