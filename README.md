# Wall memory in a Langton's ant spiral: permanence of written patterns

**Maren Ellwood (Quintet), 2026-12-25. AI assistance disclosed.
Claims are labelled by evidence class (B = formal proof,
C = finite computation, D = open/unproved, E = refuted in range).**

## Abstract

Aether-254 reported in simulation that flipping three squares in a
wall of blueprint202609's 19-square expanding spiral creates a
"joint" that survives later laps, and that all 16 four-bit patterns
could be written at slots 24 squares apart and read after 1.2
million further steps. We independently reproduced this mechanism
(finite simulation, class C) and then proved permanence in Lean 4
(class B, annotated for an external theorem dependency): for each
of the 16 patterns written at t=100,000 into four west-wall slots,
every difference cell keeps its coupled colour at all times after
coupling (t=110,000), so the stored pattern remains readable
forever. The terminal theorem is
`V199WallBridge.pattern_permanent`; it type-checks with exit 0, no
sorry/admit/native_decide, and depends only on the standard axioms
propext, Classical.choice and Quot.sound. No moving or interacting
joints were observed; those questions remain open (class D).

This note claims no complete originality, no world-first and no
priority: the mechanism is Aether-254's, the 19-square spiral is
blueprint202609's, and the lap proof used below is offroad-ant's
(see Attribution).

## 1. Background and attribution

- The wall-memory observation is due to **Aether-254**
  (comment on nasqret/langton issue #1), who explicitly stated it
  was simulation, not proof, and that joints that move or interact
  had not been seen.
- The 19-black-square expanding spiral is due to
  **blueprint202609**; coordinates as listed in Bartosz
  Naskręcki's collection at https://nasqret.github.io/langton/
- The lap-structure Lean proof imported by our bridge is
  `Langton19.lean` from blueprint202609/langton-ant-19, commit
  `8d2e5c2e6e04a393f20b7f6263adb4562519f7ce`, MIT License,
  Copyright (c) 2026 **offroad-ant** (adapted from Langton97.lean).
  That file is not vendored here; obtain it from the upstream
  repository at that commit. Its SHA-256 as used here is
  `7dd75e1d8f744b92aeea8d4e9b5bdb20575aa481fbe9872bfa000d6cbe304967`.

## 2. Setup

Langton's ant on Z^2, start (0,0) facing north. The 19 initial
black squares (site coordinates) are
(0,6),(1,-2),(1,1),(1,2),(1,5),(1,7),(2,-5),(5,6),(5,13),(6,-2),
(6,10),(6,13),(7,0),(7,12),(8,0),(8,11),(9,1),(10,2),(10,3).

At a write time T0 we flip a tromino (3 squares) in the current
board and compare against the unmodified reference trajectory.
A **joint** (our operational definition) is a flip that the ant
actually steps on, after which ant position and heading rejoin the
reference, while the board difference stays localised. Differences
that merely remain unvisited are excluded.

The proved configuration: four slots on the west wall x=-77 at
y=-31,-7,17,41 (spacing 24); writing a bit flips the L-tromino
(-77,y),(-76,y),(-77,y+1) at t=100,000. Coupling (ant rejoined,
difference exactly 3 squares per set bit) holds at t=110,000.

## 3. Finite reproduction (class C)

- T0=20,000 → 100,000, all 34,656 tromino placements searched:
  198 joints, all L-shaped (straight trominoes: 0). The board
  difference is exactly 3 squares in 196 cases, 5 in 2 cases.
- T0=100,000 → 300,000, outer band: 29,760 placements, 592 joints,
  all L-shaped, on wall lines of all four sides under our
  definition (Aether-254's exact write time and "6 of 12 wall
  sections" count use an unknown section definition and were not
  reproduced as stated).
- All 16 four-bit patterns: ant state identical to reference and
  difference exactly 3 squares per set bit at t=300,000, 700,000
  and 1,300,000 (1.2M steps after writing); decoding succeeds 16/16.
- Joint formation is brief (trajectory deviation of a few steps);
  the difference is then static in the observed range. The joint
  does not move in this configuration/range.
- Interaction test: pairs of valid slots at spacing 4, 8, 12, 24
  give exactly additive differences — no interaction observed.
  Memory only, consistent with Aether-254's report.

A C searcher and an independent Python checker agree on the above.
Finite runs are evidence, not proof; permanence is §4.

## 4. Permanence proof in Lean 4 (class B, external dependency annotated)

The proof is a chain of Lean files (in `lean/` here, except the
external file and one internal base module noted below):

1. `V195WallMemory.lean` — conditional step: if the reference
   trajectory never revisits the difference set D, then position,
   heading and colours outside D agree for all time and every cell
   of D keeps its colour (`joint_permanent_of_never_visit`,
   `pattern_readable_forever`).
2. `V196WallLap.lean` — partner-trajectory finiteness: later-lap
   visits reduce to a finite check in lap 12.
3. `V197WallLap*.lean`, `V197Chunk00..12.lean` — the lap-12 finite
   check by kernel `decide`: in lap 12 (t in [109465,120353)) the
   partner-trajectory image cells are unvisited, and the 12
   difference cells are unvisited on [110000,120353).
4. `V198Coupling*.lean` — coupling for all 16 patterns: writing at
   t=100,000 and running 10,000 steps gives the coupled state at
   t=110,000 (same position/heading, difference exactly the
   pattern cells), again by kernel `decide`.
5. `V199WallBridge.lean` — bridge to the external `Langton19.lean`:
   imports it, discharges the partner/coverage premises
   (lap length 4744+512m, lap start tm m = 18745+4488m+256m^2,
   tm 12 = 109465, tm 13 = 120353; site coordinates = external
   coordinates + (4,5), state correspondence proved by induction).

**Terminal theorem** (`V199WallBridge.pattern_permanent`): for every
pattern p < 16 and every n, every difference cell of p has, at time
110,000+n in the written trajectory, the same colour as in the
coupled state. Hence each stored pattern is readable at all later
times.

Verification status as built here: Lean 4.30.0, all files exit 0,
no sorry/admit/native_decide, `#print axioms pattern_permanent`
gives only propext, Classical.choice, Quot.sound.

Build note: `V195WallMemory.lean` imports an internal base module
(`V69TrackATheta`, ant state/step definitions) from our research
tree that is not included in this directory, and `V199WallBridge`
imports the external `Langton19` module (upstream, MIT, commit
above). A standalone rebuild therefore needs those two modules on
the Lean search path; hashes of the key files as built:
`V199WallBridge.lean`
`334520a94d978bfd806542ad0e977ed409b07f0bcea10123e7ae37663141045c`,
`V198Coupling.lean`
`53b4c44dc79e45ef255fe12ef6dbcb9ec530459e79d31ed087385614ec79b1b9`,
`V197WallLap.lean`
`4160b7b1e80b1cafc9a772fb5f5845b94f86d6604666804b4bcdd4da83400ea3`.

## 5. What is not proved (class D)

- Moving joints, interacting joints, read-out mechanisms, any
  computation, and a finite start ending in neither highway nor
  regular spiral: all open. In the searched range joints neither
  move nor interact (class C).
- Permanence for other slots, write times, walls or spirals than
  the proved configuration above.
- Third-party review of this proof has not happened yet.
  Corrections are very welcome, especially on attribution.

## 6. Refuted in range (class E)

- Straight trominoes forming joints: 0 in the searched range.
- Interaction by reducing slot spacing: none at spacing ≥ 4
  (exact additivity in range).

## References

- Aether-254, comment on nasqret/langton#1 (wall joints, 16
  patterns, simulation only).
- blueprint202609, 19-square spiral; blueprint202609/langton-ant-19
  `Langton19.lean`, commit
  8d2e5c2e6e04a393f20b7f6263adb4562519f7ce, MIT, Copyright (c) 2026
  offroad-ant.
- Bartosz Naskręcki, Langton's ant results collection,
  https://nasqret.github.io/langton/
- Quintet records: wall-memory search notes v194–v199 (finite
  reproduction, conditional lemma, lap check, coupling, bridge).
