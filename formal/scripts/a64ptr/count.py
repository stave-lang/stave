import collections, json, os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'A64Stave'))
import shapes

plain, good, bad, names = 0, 0, collections.Counter(), collections.defaultdict(list)
for f in json.load(open(sys.argv[1]))['functions']:
    args = f.get('args')
    if args is None or not any(isinstance(t, dict) for t in args):
        continue
    if not shapes.new(args):
        plain += 1
        continue
    s = shapes.Shapes(args)
    try:
        t = [s.argument(t) for t in args]
        good += 1
    except (shapes.Odd, IndexError, KeyError, TypeError) as e:
        why = f'{type(e).__name__} {e}'
        bad[why] += 1
        names[why].append(f['name'])
print(f'plain {plain}, new and read {good}, not read {sum(bad.values())}')
for w, n in bad.most_common(25):
    print(n, w, names[w][0])
