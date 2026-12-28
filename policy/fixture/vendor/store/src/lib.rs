pub fn save(table: &str, row: &str) {
    println!("{table}: {row}");
}

pub fn count(table: &str, key: u32) -> u64 {
    table.len() as u64 + u64::from(key)
}
