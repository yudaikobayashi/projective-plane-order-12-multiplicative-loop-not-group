# No planar ternary ring of order 12 has a multiplicative loop that is a group

**Theorem.** Let Π be a projective plane of order 12 and ABC a triangle in Π. The 3-net formed by the 121 points off the
sides of the triangle and the 33 lines through A, B or C other than the sides is not the Cayley net of a group.
Equivalently: no planar ternary ring coordinatizing a projective plane of order 12 has a multiplicative loop that is a
group. (The only group of order 11 is Z₁₁. Whether a plane of order 12 exists is open.)

No collineation is assumed. The proof is an exhaustive computer search by two programs written independently of each
other, with different formulations; both find a contradiction in all 63 cases.

> Most derivations and programs were made by AI (Claude, Anthropic) under the author's direction. Not peer reviewed.

A companion result for the additive loop:
[projective-plane-order-12-additive-loop-not-group](https://github.com/yudaikobayashi/projective-plane-order-12-additive-loop-not-group).

## Relation to known results

- Baumert and Hall (J. Combin. Theory Ser. A 14 (1973) 273–280) showed by computer that no projective plane of order 10
  has a triangle whose three pencils form the net of a group (Z₉ or Z₃ × Z₃), i.e. no planar ternary ring of order 10
  has a multiplicative loop that is a group; they stress that no collineation is assumed. For order 12 the same paper
  treats a different hypothesis: a group of 12 elations with a fixed centre and axis. The theorem above is the order-12
  analogue of their order-10 statement.
- Janko and van Trung (J. Combin. Theory Ser. A 32 (1982) 378–385) weakened the order-12 hypothesis of Baumert–Hall to an
  elation group of order 4 (Theorem A). This does not concern the multiplicative loop.
- The known restrictions on collineation groups of planes of order 12 (Janko–van Trung, Suetake, Akiyama–Suetake–Tanaka)
  assume a collineation; a triangle whose net is a group net does not by itself give one, so the theorem is not implied.
- We found no earlier statement of the theorem. Texts read: Baumert–Hall 1973 in full; the first page (Theorem A and
  the setting) of Janko–van Trung 1982. Not read: A. B. Evans' books (1992, 2018) and D. Jungnickel's 1990 survey, which
  cite Baumert–Hall. MathSciNet was not available.

## Formulation

Let N = 11 and identify the points off the triangle with Z₁₁ × Z₁₁ so that the lines through A, B, C are
x = const, y = const, x + y = const. There are 121 lines through no vertex. Each meets every side in one point and
contains 10 points off the triangle, with distinct x, distinct y and distinct x + y: a partial transversal of length 10
of the Cayley table, missing one row a, one column b and one symbol c (these determine where the line meets the sides).

- Summing over the 10 cells gives c = a + b. So the line is a transversal with one cell (a, b) removed. Geometrically:
  for every line through no vertex, the three lines joining the vertices to its intersections with the opposite sides
  are concurrent, so A, B, C and that point span a Fano subplane (121 Fano subplanes through the triangle).
- A plane exists if and only if there are 121 such lines L_ab, one for every (a, b), with
  |L_ab ∩ L_a′b′| = 0 when a = a′ or b = b′ or a + b = a′ + b′, and 1 otherwise.
- The Cayley table of Z₁₁ has 37,851 transversals, hence 416,361 candidate lines, 3,441 for each (a, b).
- The autoparatopism group of the table (translations, Aut Z₁₁, the six permutations of the roles; order 7,260) has 63
  orbits on the candidates. Case k: the solution contains the representative of orbit k and no candidate of an earlier
  orbit. The cases exhaust all solutions.

## The two programs

| | implementation 1 (`trinet`) | implementation 2 (`csp`) |
|---|---|---|
| formulation | choose lines; keep the list of candidates meeting every chosen line in exactly one point; branch on the pair of points with fewest candidates | 121 variables (missing cells), binary compatibility tables, forward checking; branch on the smallest of all "exactly one line" conditions |
| order of the orbits | by size, largest first | own numbering of the 63 types |
| transversals / candidates / cases | 37,851 / 416,361 / 63 | 37,851 / 416,361 / 63 |
| nodes | 6,085,955,032 | 6,477,064,847 |
| solutions | 0 in all 63 cases | 0 in all 2,016 chunks |

Implementation 2 was written from the problem statement without reading implementation 1; its proofs are in
[`implementation-2/notes.md`](implementation-2/notes.md). The node counts are not comparable (different search trees).

## Controls

Both programs, same code as for order 12:

| group | order of the plane | result | agrees with |
|---|---|---|---|
| Z₃, Z₄, Z₆, Z₇, Z₈ | 4, 5, 7, 8, 9 | solutions exist; their number is that of PG(2, q) | PG(2, q) has multiplicative group Z_{q−1} |
| Z₅ | 6 | none | no plane of order 6 |
| Z₉, Z₃ × Z₃ | 10 | none | Baumert–Hall 1973; no plane of order 10 |
| Z₁₀ | 11 | one solution up to symmetry (weighted count 4 = the count for PG(2,11)) | PG(2,11) |

Every solution found was rebuilt as an incidence structure and checked to be a projective plane.
Implementation 1 only: Z₂², S₃, Z₂ × Z₄, Z₂³, D₄ give no solution and Q₈ gives 280 labelled solutions, which is the
number obtained by classifying all 110,565 triangles in each of the four planes of order 9 (Hall 108, dual Hall 108,
Hughes 64; the counts are in `implementation-1/out/tri9.json`, the script for this classification is not included).

By the Z₁₀ control, a plane of order 11 with a triangle whose net is the net of a group is Desarguesian
(for implementation 1 the identification of the single solution with PG(2,11) rests on the count of implementation 2).
We have not searched the literature for this statement.

## Files

```
implementation-1/
  trinet.cpp     search program (modes: orbits, all, case k)      run.sh   resumable runner
  tri.cpp        earlier exact-cover (dancing links) version, used as a cross-check on small cases
  checksol.py    rebuilds a solution and checks the plane axioms   groups.py   writes the Cayley tables
  tables/        Cayley tables
  out/Z11_case<k>.txt   one file per case; the line "DONE case k … nodes … sols 0"
  out/Z11_orbits.txt    the 63 orbits;   out/Z9_*, Z3^2_*, Z10_*, *_all.txt   controls
implementation-2/
  csp.cpp, collect.py, notes.md, controls.txt
  res12/c<case>_<part>.txt   2,016 chunks for order 12;   res10/   the Z₁₀ control
```

## Reproducing

```
cd implementation-1
g++ -O3 -march=native -o trinet.exe trinet.cpp
./run.sh Z11 0 62            # cases 62 down to 0; the low cases are the heavy ones (recorded times: 199 hours in total on a loaded machine)
grep -c SOL out/Z11_case*.txt   # all 0
grep -h DONE out/Z11_case*.txt | wc -l   # 63

cd ../implementation-2
g++ -O3 -march=native -std=c++20 -static csp.cpp -o csp12.exe
./csp12.exe 11 run 6 32 res12
python collect.py res12 63 32   # COMPLETE: NO SOLUTION
```

Finished cases and chunks are skipped, so move the included outputs away to recompute.
Neither program produces an externally checkable certificate.

## References

- L. D. Baumert, M. Hall, Jr., Nonexistence of certain planes of order 10 and 12, J. Combin. Theory Ser. A 14 (1973) 273–280.
- Z. Janko, T. van Trung, A generalization of a result of L. Baumert and M. Hall about projective planes of order 12, J. Combin. Theory Ser. A 32 (1982) 378–385.
- C. W. H. Lam, L. Thiel, S. Swiercz, The non-existence of finite projective planes of order 10, Canad. J. Math. 41 (1989) 1117–1123.

## License

Text and data: CC BY 4.0 (`LICENSE`). Code: MIT (`LICENSE-CODE`).
