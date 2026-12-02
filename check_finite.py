"""Exhaustive small finite checks; not a Lean kernel replay or physical simulation."""
from itertools import product
import json


def maps(n, m):
    return product(range(m), repeat=n)


def test_factorizations():
    count = 0
    empty_counterexamples = 0
    for nx, ny, nz in product(range(5), range(4), range(4)):
        for p in maps(nx, ny):
            image = sorted(set(p))
            index = {y: i for i, y in enumerate(image)}
            for f in maps(nx, nz):
                fiber_constant = all(p[i] != p[j] or f[i] == f[j]
                                     for i in range(nx) for j in range(nx))
                image_decoders = sum(all(g[index[p[x]]] == f[x] for x in range(nx))
                                     for g in maps(len(image), nz))
                total_exists = any(all(g[p[x]] == f[x] for x in range(nx))
                                   for g in maps(ny, nz))
                assert image_decoders == int(fiber_constant), (nx, ny, nz, p, f)
                assert total_exists == (fiber_constant and (nz > 0 or len(image) == ny))
                if fiber_constant and not total_exists:
                    empty_counterexamples += 1
                count += 1
    return count, empty_counterexamples


def encode_valve(v):
    a, b, c = v
    return 16*a + 4*b + c


def decode_valve(n):
    return n//16, (n%16)//4, n%4


def encode_augmented(v, m):
    return 3*encode_valve(v) + m


def decode_augmented(n):
    return decode_valve(n//3), n%3


def main():
    finite_cases, empty_counterexamples = test_factorizations()
    valves = list(product(range(4), repeat=3))
    augmented = [(v, m) for v in valves for m in range(3)]
    assert {encode_valve(v) for v in valves} == set(range(64))
    assert all(decode_valve(encode_valve(v)) == v for v in valves)
    assert all(encode_valve(decode_valve(n)) == n for n in range(64))
    assert {encode_augmented(v, m) for v, m in augmented} == set(range(192))
    assert all(decode_augmented(encode_augmented(v, m)) == (v, m) for v, m in augmented)
    assert all(encode_augmented(*decode_augmented(n)) == n for n in range(192))
    collisions = sum(v == v2 and m != m2 for v, m in augmented for v2, m2 in augmented)
    assert collisions == 384
    print(json.dumps({
        "status": "PASS_BOUNDED_FINITE_CHECKS",
        "lean_kernel_replay": "NOT_RUN",
        "finite_factorization_cases": finite_cases,
        "domain_sizes": {"X": [0, 1, 2, 3, 4], "Y": [0, 1, 2, 3], "Z": [0, 1, 2, 3]},
        "image_decoders_unique_when_sufficient": True,
        "total_factorization_exact_condition": True,
        "empty_codomain_counterexamples_to_unqualified_total_theorem": empty_counterexamples,
        "valve_configurations": len(valves),
        "augmented_states": len(augmented),
        "ordered_breath_mode_collisions": collisions,
        "valve_bijection_both_directions": True,
        "augmented_bijection_both_directions": True,
        "tetrahedral_geometry": "UNRESOLVED",
        "millennium_prize_solution": "NOT_CLAIMED"
    }, indent=2))


if __name__ == "__main__":
    main()
