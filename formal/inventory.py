"""Check the inventory for this project's public theorem declarations."""
from pathlib import Path
import re


def check(ok,thing):
    if not ok:
        raise ValueError(thing)


def inventory():
    root = Path(__file__).resolve().parent
    names = set()
    for file in [*(root/'Incidence').glob('*.lean'),root/'Incidence.lean']:
        prefix = []
        for line in file.read_text().splitlines():
            if line.startswith('namespace '):
                prefix.append(line.split()[1])
            elif line.startswith('end '):
                check(prefix.pop()==line.split()[1],file)
            elif m:=re.match(r'^(?:@\[[^]]+\] )?theorem ([^ (:{]+)',line):
                key='.'.join([*prefix,m[1]])
                check(key not in names,key)
                names.add(key)
        check(not prefix,file)
    audit = set(re.findall(r'^#print axioms (\S+)',
                           (root/'Inspect.lean').read_text(),re.M))
    check(len(names) == 524 and names == audit and {'Incidence.Groups.Tight.joint',
          'Incidence.Groups.Data.crossed_charge','Incidence.Groups.Data.cost_total',
          'Incidence.projected_rank','Incidence.bound',
          'Incidence.Balance.weighted_lines','Incidence.orthogonal_incidence','Incidence.geometric_limit',
          'Incidence.Groups.one_square','Incidence.Arrays.family_bound','Incidence.Arrays.maximum_bound'} <= audit,
          'theorem audit list')
    return audit


if __name__ == '__main__':
    print('PASS audit list for',len(inventory()),'public theorems')

