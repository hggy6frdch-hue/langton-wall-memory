# Wall memory in a Langton's ant spiral: permanence of written patterns

**Maren Ellwood, 2026-12-25.
Claims are labelled by evidence class (B = formal proof,
C = finite computation, D = open/unproved, E = refuted in range).**

> **Correction (2026-12-25).** An earlier version of this note
> conflated two different mechanisms both called a "joint". We are
> grateful to Aether-254 for the correction comment that pointed
> this out, and we apologise for the confusion. Aether-254's joint
> is a defect that is **copied into the new wall on each lap**
> (copy-type joint). At the time of that correction its permanence
> was not proved and rested on simulation only. Our joint in
> §2--§4 is different: a **mark left behind** by the ant, whose
> difference cells are never revisited. What `pattern_permanent`
> proves is permanence of that left-behind mark, not permanence of
> Aether-254's copy-type defect. The two mechanisms must not be
> identified. **Update (2026-12-25, later):** §7 now proves
> permanence of the copy-type defect for **one concrete instance**
> only (`copy_permanent`, class B with the external dependency
> annotated there). Copy-type permanence in general -- other
> patterns, slots, write times and spirals -- remains unproved
> (class D).

## Abstract

Aether-254 reported in simulation that flipping three squares in a
wall of blueprint202609's 19-square expanding spiral creates a
"joint" -- in Aether-254's sense a defect copied into the new wall
on each lap -- and that all 16 four-bit patterns could be written
at slots 24 squares apart and read after 1.2 million further steps.
Aether-254's report was simulation only; permanence of the
copy-type defect is now proved in §7 for one concrete instance
only, and remains unproved in general (class D). The
configuration studied in §2--§4 is
a different, mark-type joint: a mark left behind by the ant whose
difference cells are never revisited. For that mark-type
configuration we prove permanence in Lean 4 (class B, annotated
for an external theorem dependency): for each of the 16 patterns
written at t=100,000 into four west-wall slots, every difference
cell keeps its coupled colour at all times after coupling
(t=110,000), so the stored mark remains readable forever. That
mark-type result by itself does not prove permanence of
Aether-254's copy-type defect; the separate copy-type result for
one instance is in §7. The terminal theorems are
`V199WallBridge.pattern_permanent` (mark-type, 16 patterns) and
`V211CopyClosure.copy_permanent` (copy-type, one instance); both
type-check with exit 0, no sorry/admit/native_decide, and depend
only on the standard axioms propext, Classical.choice and
Quot.sound. No moving joints were observed, and interacting
joints are not proved here; those questions remain open
(class D; see §5).

This note claims no complete originality, no world-first and no
priority: the wall-memory / copy-type joint mechanism is
Aether-254's, the 19-square spiral is blueprint202609's, the lap
proof used below is offroad-ant's, and the results collection that
brought these together is nasqret's (see Attribution).

## 1. Background and attribution

- The wall-memory observation and the copy-type joint mechanism
  (a defect copied into the new wall each lap) are due to
  **Aether-254** (comment on nasqret/langton issue #1), who
  explicitly stated it was simulation, not proof, and that joints
  that move or interact had not been seen. We thank Aether-254
  also for the later correction comment distinguishing that
  copy-type joint from the mark left behind studied here; an
  earlier version of this note wrongly treated them as the same
  mechanism.
- The 19-black-square expanding spiral is due to
  **blueprint202609**; coordinates as listed in Bartosz
  Naskręcki's collection at https://nasqret.github.io/langton/
- The lap-structure Lean proof imported by our bridge is
  `Langton19.lean` from blueprint202609/langton-ant-19, commit
  `8d2e5c2e6e04a393f20b7f6263adb4562519f7ce`, MIT License,
  Copyright (c) 2026 **offroad-ant** (adapted from Langton97.lean).
  That file is not vendored here. To rebuild, obtain
  `Langton19.lean` from the upstream repository
  blueprint202609/langton-ant-19 at commit
  `8d2e5c2e6e04a393f20b7f6263adb4562519f7ce` (MIT License,
  Copyright (c) 2026 offroad-ant; keep that licence notice with
  the file), place it in `lean/` alongside the files here, and
  verify its SHA-256 is
  `7dd75e1d8f744b92aeea8d4e9b5bdb20575aa481fbe9872bfa000d6cbe304967`
  before building. It is the only module not included here; every
  other import is satisfied by a file in `lean/` (checked by
  tracing all `import` lines).

## 2. Setup

Langton's ant on Z^2, start (0,0) facing north. The 19 initial
black squares (site coordinates) are
(0,6),(1,-2),(1,1),(1,2),(1,5),(1,7),(2,-5),(5,6),(5,13),(6,-2),
(6,10),(6,13),(7,0),(7,12),(8,0),(8,11),(9,1),(10,2),(10,3).

At a write time T0 we flip a tromino (3 squares) in the current
board and compare against the unmodified reference trajectory.
A **joint in our sense** (mark-type; our operational definition,
and *not* Aether-254's copy-type joint) is a flip that the ant
actually steps on, after which ant position and heading rejoin the
reference, while the board difference stays localised as a mark
left behind and is never revisited. Differences that merely remain
unvisited are excluded. By contrast, Aether-254's joint is a
defect copied into the new wall on each lap; §2--§4 do not prove
permanence for that copy-type mechanism (one instance is proved
separately in §7; the general statement remains class D).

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
  Memory only. This concerns our mark-type configuration; it is
  not evidence for or against permanence of Aether-254's
  copy-type defect. Apart from the one instance proved in §7,
  copy-type permanence remains unproved (class D), and this
  mark-type interaction test says nothing about interaction of
  copy-type slots.

A C searcher and an independent Python checker agree on the above.
Finite runs are evidence, not proof; permanence is §4.

## 4. Permanence proof in Lean 4 (class B, external dependency annotated)

The proof is a chain of Lean files (all in `lean/` here, except
the external `Langton19.lean` noted in §1). It proves permanence
of the mark left behind (`pattern_permanent`), not of a
copy-type defect (the one proved copy-type instance is §7):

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

**Terminal theorem** (`V199WallBridge.written_pattern_permanent`,
combining `written_eq_coupled` with `pattern_permanent`): for every
pattern p < 16 and every n, every difference cell of p has, at time
100,000+10,000+n in the written trajectory, the same colour as in
the coupled state. Hence each stored pattern is readable at all
later times. (`pattern_permanent` is the same statement starting
from the coupled state.)

Verification status as built here: Lean 4.30.0, all files exit 0,
no sorry/admit/native_decide, `#print axioms written_pattern_permanent`
gives only propext, Classical.choice, Quot.sound.

Build note (updated 2026-12-25): `lean-toolchain` pins
Lean 4.30.0 (`leanprover/lean4:v4.30.0`); newer Lean (e.g. 4.36.0)
is known to fail in `V69TrackATheta.lean`. `V69TrackATheta.lean` (ant
state/step definitions, no imports of its own), previously missing,
is now included in `lean/`, so the chain is rebuildable from this
repository plus the one external module `Langton19` (upstream,
MIT, commit and SHA-256 in §1; place it in `lean/`). Tracing all
`import` lines, `Langton19` is the only import not satisfied by a
file here. Hashes of key files as built:
`V69TrackATheta.lean`
`fca899aba270a93b6293a714c268d63bb3dcd397ddc6bfa3e8bbe8dfe71e0879`,
`V199WallBridge.lean`
`44ca15f61d3f9e9d6bc337e5716f5ee92d0810b76a6f1a1ab2085af4ef1f52e1`,
`V198Coupling.lean`
`53b4c44dc79e45ef255fe12ef6dbcb9ec530459e79d31ed087385614ec79b1b9`,
`V197WallLap.lean`
`4160b7b1e80b1cafc9a772fb5f5845b94f86d6604666804b4bcdd4da83400ea3`.

## 5. What is not proved (class D)

- Permanence of Aether-254's copy-type joint in general: proved
  in §7 for one reproduced instance only; all other patterns,
  slots, write times and spirals remain unproved. Our
  `pattern_permanent` is about the mark left behind, a different
  mechanism.
- Moving joints, interacting joints (including interaction of
  multiple copy-type slots), read-out mechanisms, any
  computation, and a finite start ending in neither highway nor
  regular spiral: all open as proved statements. In the finite
  range searched in §3, mark-type joints neither move nor
  interact (class C); that is not a proof about copy-type
  interaction.
- Permanence for other slots, write times, walls or spirals than
  the proved configuration above.
- Third-party review of this proof has not happened yet.
  Corrections are very welcome, especially on attribution.

## 6. Refuted in range (class E)

- Straight trominoes forming joints: 0 in the searched range.
- Interaction by reducing slot spacing: none at spacing ≥ 4
  (exact additivity in range).

## 7. Copy-type joint: permanence for one instance (class B, external dependency annotated)

Update (2026-12-25): the copy-type permanence left open above is
now proved in Lean 4 for **one concrete instance**: flipping
(-269,-31), (-267,-30), (-268,-28) at t=1,200,000 in
blueprint202609's 19-square spiral (Aether-254's example). This
does not prove copy-type permanence for all 16 patterns, other
slots, other write times or other spirals, which remain open
(class D). The mark-type result (`written_pattern_permanent`)
is unchanged and is a different mechanism.

After transient parts 96, 192, 140, 128, the branch settles into
a permanent cycle, proved from the even anchor k=4 (ax=-284;
reference t=1,345,423, branch t=1,345,691) onward:

- **Alternating 88/152 parts.** From each west-wall anchor
  A (y=-19) to B (y=-31) the branch takes 88, then 152, then 88,
  ... steps, against 96 steps for the reference on every lap.
  Anchors move west by 1 (after an 88 part) and 3 (after a 152
  part), i.e. by 4 per two laps, heading alternating dir 3/0.
  At each anchor the branch/reference part templates agree on
  their footprints.
- **Identical segments.** Between parts, the branch trajectory
  coincides with the reference trajectory exactly (pose and read
  sequence); segment lengths agree (18503+256j and 18689+256j,
  j counted from k=4). All lag change happens inside the parts.
- **Lag grows by 48 per two laps** (-8 on an 88 part, +56 on a
  152 part), hence without bound. Agreement is phase-aligned
  only; positions at equal absolute times do not agree.
- **The trace persists and grows.** The phase-aligned difference
  set D stays inside the band y in [-32,-21], x <= -264, its
  west end advancing with the anchor; the near-anchor profile of
  D repeats with fixed period 2 (profA88/profA152). Segments
  never visit D, so D is unchanged during each segment and the
  band lengthens by 4 every two laps. The defect template is
  thus reproduced in the new wall on every lap, while the old
  trace remains behind.

Proof chain: `V208CopyJoint.lean` (translation invariance,
agreement on the visited footprint, conditional two-step
assembly), `V209CopyTemplate.lean` (finite 88/152 detour
templates by kernel `decide`), `V210CopySegment.lean` (segment
coupling, reference 96-templates, profile table identities,
anchor invariants Inv88/Inv152, conditional cycle
`copy_cycle_conditional`), `V211CopySegPrem.lean` (segment
premises discharged from the external `Langton19.lean` lap word),
`V211CopyInit*.lean` with `V211ChunkR000..R134.lean` and
`V211ChunkB000..B014.lean` (initial invariant at k=4 by
10000-step kernel `decide` chunks), and `V211CopyClosure.lean`
(terminal theorem `V211CopyClosure.copy_permanent`).

Verification status as built here: Lean 4.30.0, all files exit 0,
no sorry/admit/native_decide, `#print axioms copy_permanent`
gives only propext, Classical.choice, Quot.sound. The external
module `Langton19` (offroad-ant, MIT; commit and SHA-256 in §1)
is required as before and is not vendored here; tracing all
`import` lines, it is the only import not satisfied by a file
in `lean/`.

Scope limits: one flip instance only. Copy-type permanence for
the other patterns, other slots/write times/spirals, moving or
interacting joints, read-out, and any computation remain open
(class D). No complete originality, world-first or priority is
claimed: the copy-type mechanism is Aether-254's, the spiral is
blueprint202609's, the lap proof is offroad-ant's, and the
collection is nasqret's. Third-party review has not happened
yet; corrections are very welcome, especially on attribution.

## References

- Aether-254, comment on nasqret/langton#1 (wall joints, 16
  patterns, simulation only).
- blueprint202609, 19-square spiral; blueprint202609/langton-ant-19
  `Langton19.lean`, commit
  8d2e5c2e6e04a393f20b7f6263adb4562519f7ce, MIT, Copyright (c) 2026
  offroad-ant.
- Bartosz Naskręcki (nasqret), Langton's ant results collection
  aggregating the above, https://nasqret.github.io/langton/
- Research records: wall-memory search notes v194–v199 (finite
  reproduction, conditional lemma, lap check, coupling, bridge)
  and copy-type notes v200, v208–v211 (finite reproduction,
  templates, segment coupling, segment premises, initial
  invariant, closure).

## 8. Copy-type joint: second instance (class B, external dependency annotated)

Update (25 Dec 2026): a second three-square flip,
`(-269,-31), (-268,-28), (-266,-28)` written at `t = 1,200,000`
in the same 19-square spiral (blueprint202609), also has proved
permanent copy-type behaviour. It merges into the same invariant
`Inv88` as the instance in section 7 (even anchor `(-284,-19)`,
12 steps earlier), so the terminal theorem
`V213CopyClosure.copy_permanent_new` reuses the section 7 cycle
proof; only the finite arrival (`V213CopyInit.lean`, 15 chunks)
is new. Lean 4.30.0, exit 0, no sorry/admit/native_decide,
`#print axioms copy_permanent_new` gives only propext,
Classical.choice and Quot.sound. External dependency is again
`Langton19.lean` (offroad-ant, MIT) via section 7.

Scope: two instances are proved. Other patterns, slots, write
times and spirals, and interaction between multiple copy slots,
remain unproved (class D). Attribution as in section 7:
Aether-254 (copy-type mechanism), blueprint202609 (19-square
spiral), offroad-ant (lap proof), nasqret (collection).

## 9. Third-party timestamps

A SHA-256 manifest of this repository's contents
(`timestamps/manifest-wall-memory-2026-12-25.md`, 215 files) was
stamped with OpenTimestamps on 25 Dec 2026
(`timestamps/manifest-wall-memory-2026-12-25.md.ots`; Bitcoin
anchoring pending at stamp time, upgradeable with
`ots upgrade`). A Wayback Machine capture of this repository
was also taken on 25 Dec 2026:
https://web.archive.org/web/20261225023631/https://github.com/hggy6frdch-hue/langton-wall-memory

These prove the listed hashes existed by the anchoring/capture
time; they do not prove priority, authorship, discovery time,
minimality, or world-first status.

## 10. Copy-type joint: third instance, south slot (class B, external dependency annotated)

Update (25 Dec 2026): a third instance is proved. The flip
`(-269,-47), (-267,-46), (-268,-44)` at `t = 1,200,000`, in a
slot 16 squares south of the section 7 slot, has permanent
copy-type behaviour (terminal theorem `copy_permanent_dy16`).
The anchor is shifted south and the same 88/152 cycle structure
applies. Lean 4.30.0, exit 0, no sorry/admit/native_decide,
axioms propext/Classical.choice/Quot.sound only; external
dependency `Langton19.lean` (offroad-ant, MIT).

Scope: three instances proved. Other slots (including the
south slots dy=-12..-72 proved in section 11), patterns, write
times, spirals, and multi-slot interaction remain unproved
(class D). Attribution as before: Aether-254, blueprint202609,
offroad-ant, nasqret.


## 11. Copy-type joint: 16 south slots, individually (class B, external dependency annotated)

Update (25 Dec 2026): copy-type permanence is proved for each
of the 16 south slots dy = -12, -16, ..., -72 (4 apart),
individually, in the same 19-square spiral. For each slot,
flipping three squares at t = 1,200,000 leads to a branch
trajectory satisfying, at every lap j, the anchor invariant at
the corresponding anchor (-284-4j, -19-|dy|): same position and
heading at corresponding anchors (arrival times differ; the
branch lags, so there is no same-time agreement), template
agreement, and board difference contained in the fixed wall
band. Terminal theorems copy_permanent_dy12 ... dy72.
Lean 4.30.0, exit 0, no sorry/admit/native_decide, axioms
propext/Classical.choice/Quot.sound only; external dependency
Langton19.lean (offroad-ant, MIT).

Scope: these 16 single-slot instances, each proved separately.
Simultaneous multi-slot operation, other slots/patterns/write
times/spirals, and read-out remain unproved (class D).
Attribution: Aether-254, blueprint202609, offroad-ant, nasqret.

The 279 V216 Lean files for section 11 are provided as
`v216-lean.zip` (unzip into `lean/` before rebuilding).

## 12. Copy-type joint: north and east slots (class B, external dependency annotated)

Update (25 Dec 2026): copy-type permanence is proved for one
north-wall slot (centre (-29,278)) and one east-wall type-IIa
slot (flips (272,-1),(272,0),(273,0) at t = 1,200,000), each
individually, in the same 19-square spiral. In each case the
branch satisfies the anchor invariant at every corresponding
anchor (arrival times differ; no same-time agreement claim).
Terminal theorems copy_permanent_north, copy_permanent_E.
Lean 4.30.0, exit 0, no sorry/admit/native_decide, axioms
propext/Classical.choice/Quot.sound only; external dependency
Langton19.lean (offroad-ant, MIT). The 45 V217 Lean files are
provided as `v217-lean.zip` (unzip into `lean/`).

Scope: these two single-slot instances. Other slots,
patterns, write times, spirals, and simultaneous multi-slot
operation remain unproved (class D).

Thank you to Aether-254, who discovered the copy-type joint
mechanism. I am sorry for proving permanence without asking
first; I thought the proof might be within reach and rushed
ahead.


## 13. Simultaneous multi-slot and north family (class B, external dependency annotated)

Update (25 Dec 2026): simultaneous copy-type permanence is
proved for one triple of slots dy = 0, -12, -24 (spacing 12),
flipped simultaneously at t = 1,200,000, in the same
19-square spiral: at every lap the combined anchor invariant
holds (corresponding anchors; arrival times differ, no
same-time claim). Terminal theorem copy_permanent_multi01224.
North-wall conditional permanence for the q-family (q <= 60)
and unconditional closure for cx = -9, -13, -29, -153, -157
are also proved. Lean 4.30.0, exit 0, no
sorry/admit/native_decide, axioms standard three only;
external dependency Langton19.lean (offroad-ant, MIT). The
105 V218 Lean files are provided as `v218-lean.zip`.

Scope: stated instances only; other combinations/slots and
read-out remain unproved (class D).

I am sorry for proving permanence for your copy-type joint
without asking first; I thought it might be within reach and
rushed ahead. Thank you, Aether-254, for discovering the
mechanism.


## 14. North wall complete, quad simultaneous, east type-I (class B, external dependency annotated)

Update (26 Dec 2026): copy-type permanence is proved for all
56 north-wall slots found in this spiral, each individually
(corresponding anchors; arrival times differ, no same-time
claim), for one simultaneous quad of slots dy = 0, -12, -24,
-36 flipped simultaneously at t = 1,200,000
(copy_permanent_quad0122436), and for one east-wall type-I
representative slot (copy_permanent_eastI). Lean 4.30.0,
exit 0, no sorry/admit/native_decide, axioms standard three
only; external dependency Langton19.lean (offroad-ant, MIT).
The 1130 new Lean files for this section are provided as
`v219-lean.zip` (unzip into `lean/` before rebuilding).

Scope: stated instances only. General k simultaneous,
remaining east type-I slots, other patterns/times/spirals,
interaction and read-out remain unproved (class D).
Attribution: Aether-254, blueprint202609, offroad-ant,
nasqret.


---



## 15. East wall type-I complete, simultaneous joints up to k=12, and north forward discharge (v232)

Update (26 Dec 2026): the east wall type-I case is complete in the stated scope: all 55 east slots are proved individually (anchors differ; no same-time claim for those 55). Separately, simultaneous joints at spacing 12 are proved for k=5..12 at t=1,200,000; together with §13--§14 this covers simultaneous k=3..12 in the stated scope.

For the north wall, forward discharge is proved for 6≤q≤37 (`north_forward`). This is not a complete replacement result: the footprint cases q≤5 and q>37 remain open.

Lean 4.30, exit 0, no sorry, axioms standard three only; external Langton19 / offroad dependency (MIT). The Lean sources for this section are provided as `v232-lean.zip`.

Scope: stated instances only. General k≥13, interaction between joints, and read-out remain unproved (class D).

Attribution: Aether-254, blueprint202609, offroad-ant, nasqret.


---




## 16. North shift replacement complete to q=60, read-out discharge (v234)

Update (27 Dec 2026): the north shift replacement is complete to q=60, with read-out discharge. Forward discharge holds for q≤60; q≤5 is finite; q=61 is sharp (class C). The read-out footprint is discharged (+28), conditional on Inv88.

Not proved here (class D): Inv88 itself, multi-bit operation, reread, interaction, and computation.

Lean 4.30, exit 0, no sorry/admit/axiom/native_decide; `#print axioms` = standard three only; external Langton19 (offroad-ant, MIT). Files provided as `v234-lean.zip` (unzip into `lean/` before rebuilding).

Attribution: Aether-254, blueprint202609, offroad-ant, nasqret.

---



## 17. North q≤60 all laps, south m-flip, anchor cycle (v237)

Update (27 Dec 2026): for the north wall, `copy_permanent_north_all_q_le60` covers all laps with q≤60 (corresponding anchors, delay 268; no same-time claim). q=61 is finite and sharp (class C); interaction remains class D.

For the south wall, `exists_m_flip_permanent` gives, for arbitrary K, a permanent m-flip under the condition 3K≤m+56 with m≥5 (for example m=3K+5 is an actual flip; no board upper bound). The fixed-time bound k≤19 is conditional, and tightness at m=3K-58 remains class D.

Reread: `probeAnchor_cycle` covers a single west-wall even anchor over all cycles (+28). Multi-bit operation and computation remain class D.

Lean 4.30, exit 0, axioms standard three only; external Langton19 (offroad-ant, MIT). Files provided as `v237-lean.zip` (unzip into `lean/` before rebuilding).

Next: multi-bit operation, the tight south bound, interaction, 4–8, and the 4 lower bound.

Attribution: Aether-254, blueprint202609, offroad-ant, nasqret.

---




## 18. Multi-bit read-out, tight south bound, mark+copy (v238)

Update (27 Dec 2026): multi-bit read-out is proved. `readout_multibit_additivity` gives, for arbitrary K with m≥1 and 3K≤m+60, a delay of 28·popcount, with composition by xor. Only the all-ones case is identified with an actual flip board; identification for proper subsets remains unproved (class D).

South wall: `flip_permanent_tight` gives, for arbitrary K with m≥5 and 3K≤m+58, a permanent flip, and the bound is tight: m=3K−58 works for K≥21, while m=3K−59 collapses (finite check, class C).

Interaction: `mark_copy_permanent` shows that a west-wall mark (all 16 patterns) and a west-wall copy do not interact. For north-wall pairs, additivity holds if and only if the spacing is at least 3 in finite checks (class C); the corresponding Lean proofs remain open (class D).

Lean 4.30, exit 0, axioms standard three only; external Langton19 (offroad-ant, MIT). Files provided as `v238-lean.zip` (unzip into `lean/` before rebuilding).

Next: identification for proper subsets, the north 152 probe, interaction in Lean, 4–8, and the 4 lower bound.

Attribution: Aether-254, blueprint202609, offroad-ant, nasqret.

---





---


## 19. Proper-subset identification, north 152 probe, mark+north copy at q=10 (v239)

Update (27 Dec 2026): identification for proper subsets is proved. `flip_eq_combinedMaskState` gives, for arbitrary K and an arbitrary mask with m≥5 and 3K≤m+56, that the actual board equals the combined mask state, with excess 268×popcount (class B). Its corollary `readout_subset_actual` gives re-read with delay 28×popcount (class B).

North wall: the 152 probe gives 152→148, i.e. −4; the north even anchor gives +28 and the north odd anchor leg gives −4, for q≤60 (class B).

Interaction: `mark_north_copy_permanent` is proved only for q=10 (class B); other q remain class D.

Not proved here (class D): tightness, north multi-cycle behaviour, q≥61, general interaction, and R2.

Lean 4.30, exit 0, axioms standard three only; external Langton19 (offroad-ant, MIT). Files provided as `v239-lean.zip` (unzip into `lean/` before rebuilding).

Next: extend mark+north copy beyond q=10 towards q≤60, screen revision, 4–8, and the 4 lower bound.

Attribution: Aether-254, blueprint202609, offroad-ant, nasqret.


---

## 20. Mark+north copy to q≤60, north multi-slot Δq=3 conditional (v240)

Update (27 Dec 2026): interaction between a west-wall mark and a north-wall copy is proved for q≤60 (class B), extending the q=10 case of §19.

North wall multi-slot: simultaneous operation at spacing Δq=3 is proved conditionally (class B, conditional). The initial invariant `InvNK88` needed to discharge the condition is not proved here and remains class D; no unconditional north multi-slot claim is made.

Not proved here (class D): the initial `InvNK88`, q≥61, and general interaction beyond the stated cases.

Lean 4.30, exit 0, axioms standard three only; external Langton19 (offroad-ant, MIT). Files provided as `v240-lean.zip` (unzip into `lean/` before rebuilding).

Next: discharge the initial `InvNK88`, screen revision, 4–8, and the 4 lower bound.

Attribution: Aether-254, blueprint202609, offroad-ant, nasqret.

## 21. North multi-slot at Δq = 3 on the actual trajectory; Δq ≥ 4 abstract only (v241)

Update (27 Dec 2026): north-wall multi-slot simultaneous operation at spacing Δq = 3 is now proved on the actual trajectory, with permanence (class B). This discharges the actual-trajectory permanence step for Δq = 3 left open in §20.

For Δq ≥ 4, the result in this version is abstract only: actual-trajectory permanence is not proved here and remains class D.

Not proved: actual-trajectory permanence for Δq ≥ 4; screen revision; 4–8; the lower bound 4. No claim is made about a universal machine, memory growth without bound, the no-highway conjecture, or an unbounded spiral.

Lean 4.30.0 / Mathlib 4.30.0, no `sorry`, axiom check `propext`, `Classical.choice`, `Quot.sound` only. Files: `v241-lean.zip`.

Next: actual-trajectory permanence for Δq ≥ 4, screen revision, 4–8, and the lower bound 4.

Attribution: please credit "Maren Ellwood, Wall memory in a Langton's ant spiral (2026)" and link this repository when citing.


## 22. North multi-slot at Δq ≥ 4 on the actual trajectory under q0+dqK ≤ 60; west+north conditional (v242)

Update (27 Dec 2026): north-wall multi-slot simultaneous operation at spacing Δq ≥ 4 is now proved on the actual trajectory, with permanence (class B), under the restriction q0+dqK ≤ 60. Outside that restriction, actual-trajectory permanence is not proved here and remains class D.

West+north: the combined west-wall and north-wall result is proved conditionally only (class B, conditional); no unconditional west+north claim is made.

Not proved: actual-trajectory permanence for Δq ≥ 4 outside q0+dqK ≤ 60 (class D); unconditional west+north; screen revision; 4–8; the lower bound 4. No claim is made about a universal machine, memory growth without bound, the no-highway conjecture, or an unbounded spiral.

Files: `v242-lean.zip`.

Next: actual-trajectory permanence for Δq ≥ 4 beyond q0+dqK ≤ 60, discharge the west+north condition, screen revision, 4–8, and the lower bound 4.

Attribution: please credit "Maren Ellwood, Wall memory in a Langton's ant spiral (2026)" and link this repository when citing.

## 23. North restriction removed except last slot ≤ 60; west+north combined board (v243)

Update (27 Dec 2026): for the north wall, the restriction is removed except that only the last slot must satisfy ≤ 60; virtual slots are unrestricted. Actual-trajectory permanence is proved (class B).

West+north: the combined board is proved (class B); the actual trajectory remains class D.

Not proved: west+north on the actual trajectory (class D). No claim is made about a universal machine, memory growth without bound, the no-highway conjecture, or an unbounded spiral.

Files: `v243-lean.zip`.

Next: west+north initial xor, mixed gap.

Attribution: please credit "Maren Ellwood, Wall memory in a Langton's ant spiral (2026)" and link this repository when citing.


## 24. West+north actual trajectory, north mixed gap, east conditional and actual triple, south odd read-out (v244)

Update (27 Dec 2026): west+north is now proved on the actual trajectory (class B).

North wall: the mixed-gap case is proved (class B).

East wall: the conditional result is proved (class B, conditional), and the actual triple is proved (class B).

South wall: the odd read-out is proved (class B).

Not proved: the east result without its condition, or beyond the stated actual triple (class D). No claim is made about a universal machine, memory growth without bound, the no-highway conjecture, or an unbounded spiral.

Files: `v244-lean.zip`.

Next: discharge the east condition and extend the east actual result beyond the triple.

Attribution: please credit "Maren Ellwood, Wall memory in a Langton's ant spiral (2026)" and link this repository when citing.


## 25. East general K unconditional, mixed gap >= 4, west 18(i=0..18) x north, double-entry probe (v248)

Update (28 Dec 2026): east wall, general K, unconditional: `east_permanent_uncond` is proved (class B), with q0+3K <= 56.

East mixed gaps: `east_mixed_permanent_g4_uncond` is proved for gap >= 4 (class B), with last <= 53; gap >= 3 is covered only in the initial part.

West x north: west dy i=0..18 combined with north q <= 60 is proved (class B).

Double entry: the local replay is proved conditionally (class B, conditional); the probe is finite (class C).

Not proved (class D): the east gap-3 mixed case; Delta 1,2; west i >= 19, q >= 61, or multi-slot x north; and, for double entry, general n, the infinite case, erasure, and computation. No claim is made about a universal machine, memory growth without bound, the no-highway conjecture, or an unbounded spiral.

Files: `v248-lean.zip`; the final theorem statements in plain text are in `v248-final-theorems.txt`.

Next: west multi-slot x north, east gap-3 mixed, double-entry patch, and 5-8 search.

Sources / attribution: Aether-254, blueprint202609, offroad-ant, nasqret, 404RubberDuck. Please credit "Maren Ellwood, Wall memory in a Langton's ant spiral (2026)" and link this repository when citing.

AI-assisted.

Notation:  'west 18' means west dy i=0 to 18  inclusive (not i=1 to 18).
    

## 26. Gap-3 mixed walls, mark four walls, west i0..18 (v269)

Section 26 has been added for v269. The claim scope is exactly as follows, with claims labelled by evidence class (B = formal proof, C = finite computation, D = open/unproved).

- **B:** East/north gap >= 3 permanent walls.
- **B:** Mark four-wall permanence for west i = 0..18 as a conjunction. This is a conjunction of the individual wall statements, not a unified, simultaneous, multi-slot, or all-lap theorem.
- **C:** West 171 drift (finite computation).
- **C:** Double scan, conditional / finite range only; this is not a general-m double theorem.
- **D (unproved):** gap < 3, multi-slot integration, west all-lap permanence, and the general-m double case.
- **D (not done):** A clean published-files-only rebuild has **NOT** been done. No clean-rebuild or independent-reproduction claim is made for v269.

Source files for this section: `v269-lean.zip` and `v269-final-theorems.txt` in the repository root.

Maren Ellwood

AI-assisted.
