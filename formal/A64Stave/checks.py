import re

import checked


def has_check(line):
    return any(re.fullmatch(r'[0-9a-f]{8}', w) and int(w, 16) >> 21 == 0b11010100001 for w in line.split(' ')[4:])


def before(program, d, line):
    if not has_check(line):
        return ''
    return checked.start(program, d, line)[0] + checked.wants(program, d, line)[0] + '\n'
