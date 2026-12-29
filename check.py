"""School-choice regression. All inputs are in memory. Only itertools is needed."""
from itertools import permutations, product


def check(got, expected):
    if got != expected:
        raise AssertionError((got, expected))


def dated(names, quota, priority, prefs, consent):
    """Simultaneous proposals, with a record of the days of rejection."""
    ballot = dict(prefs)
    log = []
    while True:
        entered = {a: 0 for a in names}
        rejected = {s: [] for s in quota}
        candidates = []
        lists = dict(ballot)
        day = 0
        while True:
            head = {a: lists[a][:1] or '-' for a in names}
            expelled = []
            for s, cap in quota.items():
                queue = [a for a in priority[s] if head[a] == s]
                if len(queue) > cap:
                    expelled.extend(queue[cap:])
                    rejected[s].append(day)
            if not expelled:
                break
            for a in expelled:
                s = head[a]
                if a in consent and any(entered[a] <= t < day for t in rejected[s]):
                    candidates.append((day, a + s))
                lists[a] = lists[a][1:]
                entered[a] = day + 1
            day += 1
        last = max((t for t, _ in candidates), default=-1)
        remove = sorted(pair for t, pair in candidates if t == last)
        log.append((''.join(head[a] for a in names), ','.join(remove)))
        if not remove:
            return log
        for a, s in remove:
            check(ballot[a].count(s), 1)
            ballot[a] = ballot[a].replace(s, '')


def exchange(names, quota, priority, prefs, consent):
    """Serial DA with immediate continuation by a displaced proposer. Then TP."""
    seat = dict.fromkeys(names, '-')
    choices = {a: iter(prefs[a]) for a in names}
    for newcomer in reversed(names):
        free = newcomer
        while True:
            s = next(choices[free], None)
            if s is None:
                break
            seat[free] = s
            incumbents = [a for a in names if seat[a] == s]
            if len(incumbents) <= quota[s]:
                break
            free = max(incumbents, key=priority[s].index)
            seat[free] = '-'
    while True:
        demand = {a: (prefs[a] + '-').split(seat[a])[0] for a in names}
        incoming = {}
        for s, order in priority.items():
            holders = [a for a in names if seat[a] == s]
            ask = [a for a in order if s in demand[a]]
            protected = [a for a in ask if a not in consent]
            if ask:
                check(len(holders), quota[s])
            if protected:
                check(all(order.index(a) < order.index(protected[0]) for a in holders), True)
                ask = ask[:ask.index(protected[0]) + 1]
            for a in holders:
                incoming[a] = ask
        live = set(incoming)
        while True:
            sources = {a for a in live if live.isdisjoint(incoming[a])}
            if not sources:
                break
            live -= sources
        if not live:
            return ''.join(seat[a] for a in names)
        # Trace backwards along highest temporary eligible bids.
        trail = []
        vertex = max(live)
        while vertex not in trail:
            trail.append(vertex)
            vertex = next(a for a in incoming[vertex] if a in live)
        loop = trail[trail.index(vertex):]
        moves = dict(zip(loop[1:] + [vertex], (seat[a] for a in loop)))
        for a, s in moves.items():
            check(s in demand[a], True)
        seat.update(moves)


def replay(names, caps, orders, rows, yes):
    schools = 'ABCD'[:len(caps)]
    quota = dict(zip(schools, caps))
    priority = dict(zip(schools, orders))
    check(len(orders), len(schools))
    check(len(names), len(rows))
    for order in orders:
        check(sorted(order), sorted(names))
    for row in rows:
        check(len(row), len(set(row)))
        check(set(row) <= set(schools), True)
    prefs = dict(zip(names, rows))
    log = dated(names, quota, priority, prefs, yes)
    check(log[-1], (exchange(names, quota, priority, prefs, yes), ''))
    return log


def timing():
    # Rejecting someone else upon admission counts; rejection on exit does not.
    pair = ('abcd', (1, 1), ('cabd', 'dcab'))
    check(replay(*pair, ('A', 'A', 'BA', 'B'), 'a'), [('--AB', 'aA'), ('--AB', '')])
    check(replay(*pair, ('A', 'BA', 'BA', 'B'), 'a'), [('--AB', '')])
    check(replay('abcdefgh', (1, 1, 1, 1), ('cabdefgh', 'dcabefgh', 'gefhabcd', 'hgefabcd'),
                 ('A', 'A', 'BA', 'B', 'C', 'C', 'DC', 'D'), 'ae'),
          [('--AB--CD', 'aA,eC'), ('--AB--CD', '')])
    print('Interruption endpoints and simultaneous deletion: OK')
    count = 0
    for x, y, w in product((0, 1), repeat=3):
        for report in ('ABC', 'AC', 'ACB'):
            log = replay('ixywz', (1, 1, 2), ('wyzix', 'izwxy', 'ixwyz'),
                         (report, 'AC', 'CA', 'CBA', 'AB'), 'iz' + 'x'*x + 'y'*y + 'w'*w)
            if report == 'ABC':
                expected = [('BCAC-', 'zA'), ('BCAC-', 'iA'), ('BACC-', '')]
            elif y:
                expected = [('CC-AB', 'yA'), ('CC-BA', '')]
            else:
                expected = [('CC-AB', p) for p in ['zA'] + ['wC']*w + ['iA', '']]
            check(log, expected)
            count += 1
    check(count, 24)
    print('Example L: 24 histories OK')


def main():
    names, caps = 'ibxzju', (1, 2, 1, 1)
    orders = ('juxibz', 'xzjibu', 'ixujbz', 'ibxzju')
    mu, truth, swap = 'BBCDA-', 'ABCD', 'ABDC'
    tail = ('BD', 'DACB', 'DB', 'BA', 'CA')
    flat = ('B', 'C', 'D', 'A', '')
    c, refusal = 'ibxj', 'ixj'
    check(set(c) ^ set(refusal), {'b'})
    base = [('CDBBA-', 'jB'), ('BDCBA-', 'xD'), (mu, '')]

    def run(r, yes, others=tail, rank=orders):
        return replay(names, caps, rank, (r,) + others, yes)

    def signal(rank, lift=False):
        induced = []
        for s, cap, own, line, row in zip(truth, caps, (3, 3, 6, 6), (6, 2, 5, 3), rank):
            scores = dict(zip(row, range(12, 0, -2)))
            if lift and s in 'CD':
                scores['b'] = 13
            check(len(set(scores.values())), 6)
            check(all(0 < k < 14 for k in scores.values()), True)
            group = [scores[a] for a, dest in zip(names, mu) if dest == s]
            check((len(group), min(group), scores['i']), (cap, 2*line, 2*own))
            if truth.index(s) < truth.index(mu[0]):
                check(scores['i'] < min(group), True)
            induced.append(''.join(sorted(names, key=scores.get, reverse=True)))
        return tuple(induced)

    check(signal(orders), orders)
    for vector, expected in [(c, [('D-ABBC', 'bD'), ('A-DBBC', '')]),
                             (refusal, [('D-ABBC', 'xD'), ('D-ABBC', 'iB'), ('D-ABBC', '')])]:
        p, r = run(truth, vector), run(swap, vector)
        check(p, base)
        check(r, expected)
        print(vector, 'ABCD:', p, 'ABDC:', r)
    raised = signal(orders, True)
    for report in (truth, swap):
        check(run(report, c, rank=raised), base)
    print('Four full schools, no justified envy. Raising b at C,D to 13/14: B and B.')
    check(run(truth, refusal, flat), [(mu, '')])
    strict = [''.join(row).split('-')[0] for row in permutations('ABCD-')]
    reports = sorted(set(strict))
    check((len(strict), len(reports)), (120, 65))
    counts = [0, 0, 0, 0]
    loss = {}
    for report in reports:
        rest = report.replace('A', '')
        if 'A' not in report:
            counts[0] += 1
        elif rest in ('BC', 'BCD'):
            counts[1] += 1
        elif rest.startswith('B'):
            counts[2] += 1
            loss[report] = run(report, refusal)[-1][0][0]
        else:
            counts[3] += 1
            check(run(report, refusal, flat)[-1][0][0], rest[:1] or '-')
    check(counts, [16, 7, 9, 33])
    check(loss, {r: '-' if len(r) == 2 else 'D' for r in
                 'AB BA ABD BAD BDA ABDC BADC BDAC BDCA'.split()})
    print('120 strict orders; 65 prefixes:', counts, 'chain awards:', sorted(loss.items()))
    pairs = 0
    for flags in product((False, True), repeat=5):
        yes = ''.join(a for a, bit in zip(names[1:], flags) if bit)
        for report in reports:
            check(run(report, yes)[-1][0][0], run(report, 'i' + yes)[-1][0][0])
            pairs += 1
    check(pairs, 2080)
    print('Dated EDA vs serial DA + TP:', 2*pairs, 'full outcomes agree;', pairs, 'own-bit pairs agree')
    # Try to falsify safety without freezing the score order. Relocate one
    # unobserved score within the open unit interval, independently replacing
    # one other student's entire acceptable list. Deduplicate ordinal orders.
    changes = set()
    for k, school in enumerate(truth):
        for who, assigned in zip(names[1:], mu[1:]):
            if assigned == school:
                continue
            for numerator in range(1, 14, 2):
                marks = dict(zip(orders[k], range(12, 0, -2)))
                marks[who] = numerator
                row = ''.join(sorted(names, key=marks.get, reverse=True))
                if row != orders[k]:
                    changes.add(orders[:k] + (row,) + orders[k+1:])
    variants = {tail[:k] + (rep,) + tail[k+1:] for k in range(5) for rep in reports}
    transitions = {}
    for ranks in sorted(changes):
        for lists in sorted(variants):
            if run(truth, c, lists, ranks)[-1][0] != mu:
                continue
            outcome = run(swap, c, lists, ranks)
            start, end = outcome[0][0][0], outcome[-1][0][0]
            check(end in 'AB', True)
            check(run(swap, 'bxj', lists, ranks)[-1][0][0], end)
            key = start + '->' + end
            transitions[key] = transitions.get(key, 0) + 1
    check((len(changes), len(variants)), (71, 321))
    check(transitions, {'B->B': 2171, 'C->B': 121, 'D->A': 3179, 'D->B': 1831})
    print('One hidden score and one list:', len(changes)*len(variants),
          'ordinal inputs; compatible DA-to-EDA awards under ABDC:', sorted(transitions.items()))
    timing()


if __name__ == '__main__':
    main()
