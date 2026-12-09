//! Reads the algorithm's text a character at a time (pcal.trans's `PcalCharReader`)

/// What `next_char` returns past the end of the text it may read
pub const END: char = '\t';

/// A cursor over the module's lines, from a starting position up to an end position. Tabs in
/// the text read as spaces to the next multiple of 8; the end of the text reads as `END`
#[derive(Clone, Debug)]
pub struct PcalCharReader {
    lines: Vec<Vec<char>>,
    current_line: Option<usize>,
    line: usize,
    column: usize,
    vcolumn: usize,
    last_line: usize,
    last_column: usize,
    tab_to_spaces: bool,
}

impl PcalCharReader {
    /// A reader of `lines` from (`first_line`, `first_col`) up to (`last_line`, `last_col`)
    pub fn new(
        lines: &[String],
        first_line: usize,
        first_col: usize,
        last_line: usize,
        last_col: usize,
    ) -> Self {
        let lines: Vec<Vec<char>> = lines.iter().map(|l| l.chars().collect()).collect();
        let mut vcolumn = 0;
        if let Some(ln) = lines.get(first_line) {
            for &c in ln.iter().take(first_col) {
                if c == '\t' {
                    vcolumn = (vcolumn / 8 + 1) * 8;
                } else {
                    vcolumn += 1;
                }
            }
        }
        let current_line = (first_line < lines.len()).then_some(first_line);
        Self {
            lines,
            current_line,
            line: first_line,
            column: first_col,
            vcolumn,
            last_line,
            last_column: last_col,
            tab_to_spaces: false,
        }
    }

    /// The 0-based line of the next character
    pub fn line_number(&self) -> usize {
        self.line
    }

    /// The 0-based column of the next character, counting tabs to multiples of 8
    pub fn column_number(&self) -> usize {
        self.vcolumn
    }

    /// The next character: `'\n'` at the end of a line and `END` past the end of the text
    pub fn next_char(&mut self) -> char {
        let Some(cur) = self.current_line else {
            return END;
        };
        if self.tab_to_spaces {
            self.vcolumn += 1;
            if self.vcolumn.is_multiple_of(8) {
                self.tab_to_spaces = false;
            }
            return ' ';
        }
        if self.line > self.last_line
            || (self.line == self.last_line && self.column >= self.last_column)
        {
            return END;
        }
        if self.lines[cur].len() == self.column {
            self.line += 1;
            self.column = 0;
            self.vcolumn = 0;
            self.current_line = (self.line < self.lines.len()).then_some(self.line);
            return '\n';
        }
        let c = self.lines[cur][self.column];
        self.column += 1;
        self.vcolumn += 1;
        if c == '\t' {
            if !self.vcolumn.is_multiple_of(8) {
                self.tab_to_spaces = true;
            }
            return ' ';
        }
        c
    }

    /// Steps back one character, to the end of the previous line from the start of a line
    pub fn backspace(&mut self) {
        if self.column == 0 {
            assert!(
                self.line != 0,
                "PcalCharReader.backspace trying to move past beginning of reader"
            );
            self.line -= 1;
            self.current_line = Some(self.line);
            self.column = 0;
            self.vcolumn = 0;
            while self.column + 1 < self.lines[self.line].len() {
                self.next_char();
            }
        } else {
            self.column -= 1;
            self.vcolumn -= 1;
        }
    }

    /// Skips spaces and line ends and returns the rest of the line from the next character,
    /// with a `'\n'`, without consuming it; `"\t"` past the end of the text
    pub fn peek(&mut self) -> String {
        let mut next = self.next_char();
        while next == ' ' || next == '\n' {
            next = self.next_char();
        }
        if next == END {
            return "\t".to_string();
        }
        self.backspace();
        let cur = self.current_line.expect("peek past the end of the text");
        let mut rest: String = self.lines[cur][self.column..].iter().collect();
        rest.push('\n');
        rest
    }
}
