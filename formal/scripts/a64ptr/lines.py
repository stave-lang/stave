import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'A64Stave'))
import outside

folder = os.environ['LINES']
os.makedirs(folder, exist_ok=True)


def study(self, n, line):
    with open(os.path.join(folder, n + '.line'), 'w') as f:
        f.write(line + '\n')
    return [[n, '', 'outside', 'unknown', '', '']], False, []


outside.Outside.study = study
import chain
sys.exit(chain.main())
