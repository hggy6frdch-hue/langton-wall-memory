import V210CopySegment

/-! v214: II-type (bounded-delay, growing-band) copy mechanism, finite
part templates and conditional scaffold (2026-12-25).

Mechanism: Aether-254's copy-type joint; 19-black spiral
blueprint202609 (attribution required); external lap proof
offroad-ant Langton19.lean (MIT); aggregation nasqret.
No minimality, world-first, priority or complete-originality claim.

Data (class C, wall-memory/v214_templates.py): IIa-east flips
(272,-1),(272,0),(273,0) at t=1.2M and IIb flips
(-51,-38),(-50,-35),(-49,-37) at t=50k.  Per lap there is a single
divergence block (entry = last common pose, exit = first common pose);
outside it branch and reference trajectories coincide exactly.
Part lengths entry->exit: IIa-east reference 37/65, branch 69/33
(excess +32 / -32, delay bounded 52<->84); IIb reference 61/21,
branch 21/61 (exact swap, excess -40 / +40, delay -4<->-44).
Templates below were identical over 13 laps per parity (class C).

This file proves only the FINITE template facts by `decide +kernel`
(end pose, visited subset, final footprint colours, D-profile table
identities, profile shift, template restoration) and states the
anchor invariant / segment premise structures for IIa-east.
NOT proved here (D): the segment premises themselves (segment end
pose, band localisation of segment visits, reference template at the
next entry -- external Langton19 lap-word content for the east entry
anchor), the initial invariant for the actual trajectory, and the
conditional lap-step assembly.  Hence no II-type permanence claim
(B) is made.  No incomplete proofs, no native evaluation. -/
namespace V214IITemplate
open V69TrackA V208CopyJoint V209CopyTemplate V210CopySegment

/-- Profile window dx in [-12,6], dy in [-8,8] relative to entry. -/
def windowII : List Cell :=
  (List.range 19).flatMap fun i : Nat =>
    (List.range 17).map fun j : Nat => ((i : Int) - 12, (j : Int) - 8)


/-! ## IIa-east parity 0: reference part 37 steps,
branch part 69 steps, entry dir 0,
exit rel (1, 4, 1) -/
def footRE0 : List Cell := [(-1, -1), (-1, 0), (0, -1), (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (3, 1), (3, 2)]
def blacksRE0 : List Cell := [(-1, -1), (-1, 0), (0, -1), (0, 0), (0, 1), (0, 2), (0, 5), (1, 0), (1, 3), (1, 4), (1, 5)]
def finRE0 : List Cell := [(0, 3), (0, 4), (1, 1), (1, 4), (2, 0), (2, 1), (3, 1), (3, 2)]
def footBE0 : List Cell := [(-3, 0), (-3, 1), (-2, -1), (-2, 0), (-2, 1), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (3, 4)]
def blacksBE0 : List Cell := [(-2, 1), (-1, -1), (-1, 2), (0, -1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 5)]
def finBE0 : List Cell := [(-3, 0), (-3, 1), (-2, -1), (-2, 0), (-2, 1), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (0, -2), (0, 0), (0, 1), (0, 3), (1, 3), (1, 4), (2, 0), (2, 3), (3, 1), (3, 2), (3, 3), (3, 4)]
def profEntryE0 : List Cell := [(-12, -2), (-12, 0), (-12, 2), (-12, 4), (-11, 2), (-11, 3), (-11, 4), (-11, 5), (-10, -1), (-10, 1), (-10, 3), (-10, 5), (-9, -2), (-9, -1), (-9, 0), (-9, 1), (-8, -2), (-8, 0), (-8, 2), (-8, 4), (-7, 2), (-7, 3), (-7, 4), (-7, 5), (-6, -1), (-6, 1), (-6, 3), (-6, 5), (-5, -2), (-5, -1), (-5, 0), (-5, 1), (-4, -2), (-4, 0), (-4, 2), (-4, 4), (-3, 0), (-3, 1), (-3, 2), (-3, 3), (-3, 4), (-3, 5), (-2, 0), (-2, 1), (-2, 3), (-2, 5), (-1, 0), (-1, 2), (0, 0), (0, 1), (0, 3), (0, 4), (1, 3), (1, 4)]
def profExitE0 : List Cell := [(-12, -2), (-12, 0), (-12, 2), (-12, 4), (-11, 2), (-11, 3), (-11, 4), (-11, 5), (-10, -1), (-10, 1), (-10, 3), (-10, 5), (-9, -2), (-9, -1), (-9, 0), (-9, 1), (-8, -2), (-8, 0), (-8, 2), (-8, 4), (-7, 2), (-7, 3), (-7, 4), (-7, 5), (-6, -1), (-6, 1), (-6, 3), (-6, 5), (-5, -2), (-5, -1), (-5, 0), (-5, 1), (-4, -2), (-4, 0), (-4, 2), (-4, 4), (-3, 2), (-3, 3), (-3, 4), (-3, 5), (-2, -1), (-2, 1), (-2, 3), (-2, 5), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (0, -2), (0, 0), (0, 1), (0, 4), (1, 1), (1, 3), (2, 1), (2, 3), (3, 3), (3, 4)]
def tplRE0 : State := ⟨(0, 0), 0, fun c => decide (c ∈ blacksRE0)⟩
def tplBE0 : State := ⟨(0, 0), 0, fun c => decide (c ∈ blacksBE0)⟩


set_option maxRecDepth 100000 in
theorem tplRE0_end :
    (run tplRE0 37).pos = (1, 4) ∧
    (run tplRE0 37).dir = 1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem tplRE0_visited :
    ∀ i, i < 37 → (run tplRE0 i).pos ∈ footRE0 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem tplRE0_fin :
    footRE0.filter (fun c => (run tplRE0 37).col c) = finRE0 := by
  decide +kernel


set_option maxRecDepth 100000 in
theorem tplBE0_end :
    (run tplBE0 69).pos = (1, 4) ∧
    (run tplBE0 69).dir = 1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem tplBE0_visited :
    ∀ i, i < 69 → (run tplBE0 i).pos ∈ footBE0 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem tplBE0_fin :
    footBE0.filter (fun c => (run tplBE0 69).col c) = finBE0 := by
  decide +kernel


def rInitE0 (c : Cell) : Bool :=
  if c ∈ footRE0 then tplRE0.col c
  else if c ∈ footBE0 then xor (tplBE0.col c) (decide (c ∈ profEntryE0))
  else false
def bInitE0 (c : Cell) : Bool := xor (rInitE0 c) (decide (c ∈ profEntryE0))
def bFinE0 (c : Cell) : Bool :=
  if c ∈ footBE0 then decide (c ∈ finBE0) else bInitE0 c
def rFinE0 (c : Cell) : Bool :=
  if c ∈ footRE0 then decide (c ∈ finRE0) else rInitE0 c
set_option maxRecDepth 100000 in
theorem tableE0 : ∀ c ∈ windowII,
    ((bFinE0 c != rFinE0 c) = true ↔ c ∈ profExitE0) ∧
    (c ∈ footBE0 → bInitE0 c = tplBE0.col c) ∧
    (c ∈ footRE0 → rInitE0 c = tplRE0.col c) := by
  decide +kernel


/-! ## IIa-east parity 1: reference part 65 steps,
branch part 33 steps, entry dir 3,
exit rel (0, 3, 2) -/
def footRE1 : List Cell := [(-3, 1), (-3, 2), (-2, 0), (-2, 1), (-2, 2), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (-1, 4), (0, -1), (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, -1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (2, -1), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3)]
def blacksRE1 : List Cell := [(-2, 2), (-1, 0), (-1, 3), (0, -1), (0, 0), (0, 3), (0, 4), (1, -1), (1, 1)]
def finRE1 : List Cell := [(-3, 1), (-3, 2), (-2, 0), (-2, 1), (-2, 2), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (-1, 4), (0, -1), (0, 1), (0, 2), (0, 3), (0, 4), (1, -1), (1, 3), (2, -1), (2, 0), (2, 1), (2, 4), (3, 2), (3, 3)]
def footBE1 : List Cell := [(-1, 2), (-1, 3), (0, -1), (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, -1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (2, 3), (2, 4)]
def blacksBE1 : List Cell := [(-1, 2), (-1, 3), (0, -1), (0, 2), (0, 3), (0, 4), (1, -1), (1, 1), (1, 2), (1, 3)]
def finBE1 : List Cell := [(0, 0), (0, 1), (0, 3), (1, 1), (1, 3), (2, 1), (2, 2), (2, 3), (2, 4)]
def profEntryE1 : List Cell := [(-12, -2), (-12, 0), (-12, 2), (-12, 4), (-11, -3), (-11, -2), (-11, -1), (-11, 0), (-10, -3), (-10, -1), (-10, 1), (-10, 3), (-9, 1), (-9, 2), (-9, 3), (-9, 4), (-8, -2), (-8, 0), (-8, 2), (-8, 4), (-7, -3), (-7, -2), (-7, -1), (-7, 0), (-6, -3), (-6, -1), (-6, 1), (-6, 3), (-5, 1), (-5, 2), (-5, 3), (-5, 4), (-4, -2), (-4, 0), (-4, 2), (-4, 4), (-3, -3), (-3, -2), (-3, -1), (-3, 0), (-3, 1), (-3, 2), (-2, -3), (-2, -1), (-2, 0), (-2, 3), (-1, 0), (-1, 2), (0, 0), (0, 2), (1, 2), (1, 3)]
def profExitE1 : List Cell := [(-12, -2), (-12, 0), (-12, 2), (-12, 4), (-11, -3), (-11, -2), (-11, -1), (-11, 0), (-10, -3), (-10, -1), (-10, 1), (-10, 3), (-9, 1), (-9, 2), (-9, 3), (-9, 4), (-8, -2), (-8, 0), (-8, 2), (-8, 4), (-7, -3), (-7, -2), (-7, -1), (-7, 0), (-6, -3), (-6, -1), (-6, 1), (-6, 3), (-5, 1), (-5, 2), (-5, 3), (-5, 4), (-4, -2), (-4, 0), (-4, 2), (-4, 4), (-3, -3), (-3, -2), (-3, -1), (-3, 0), (-2, -3), (-2, -1), (-2, 1), (-2, 3), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (-1, 4), (0, -1), (0, 0), (0, 2), (0, 4), (1, -1), (1, 1), (2, -1), (2, 0), (2, 2), (2, 3), (3, 2), (3, 3)]
def tplRE1 : State := ⟨(0, 0), 3, fun c => decide (c ∈ blacksRE1)⟩
def tplBE1 : State := ⟨(0, 0), 3, fun c => decide (c ∈ blacksBE1)⟩


set_option maxRecDepth 100000 in
theorem tplRE1_end :
    (run tplRE1 65).pos = (0, 3) ∧
    (run tplRE1 65).dir = 2 := by decide +kernel
set_option maxRecDepth 100000 in
theorem tplRE1_visited :
    ∀ i, i < 65 → (run tplRE1 i).pos ∈ footRE1 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem tplRE1_fin :
    footRE1.filter (fun c => (run tplRE1 65).col c) = finRE1 := by
  decide +kernel


set_option maxRecDepth 100000 in
theorem tplBE1_end :
    (run tplBE1 33).pos = (0, 3) ∧
    (run tplBE1 33).dir = 2 := by decide +kernel
set_option maxRecDepth 100000 in
theorem tplBE1_visited :
    ∀ i, i < 33 → (run tplBE1 i).pos ∈ footBE1 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem tplBE1_fin :
    footBE1.filter (fun c => (run tplBE1 33).col c) = finBE1 := by
  decide +kernel


def rInitE1 (c : Cell) : Bool :=
  if c ∈ footRE1 then tplRE1.col c
  else if c ∈ footBE1 then xor (tplBE1.col c) (decide (c ∈ profEntryE1))
  else false
def bInitE1 (c : Cell) : Bool := xor (rInitE1 c) (decide (c ∈ profEntryE1))
def bFinE1 (c : Cell) : Bool :=
  if c ∈ footBE1 then decide (c ∈ finBE1) else bInitE1 c
def rFinE1 (c : Cell) : Bool :=
  if c ∈ footRE1 then decide (c ∈ finRE1) else rInitE1 c
set_option maxRecDepth 100000 in
theorem tableE1 : ∀ c ∈ windowII,
    ((bFinE1 c != rFinE1 c) = true ↔ c ∈ profExitE1) ∧
    (c ∈ footBE1 → bInitE1 c = tplBE1.col c) ∧
    (c ∈ footRE1 → rInitE1 c = tplRE1.col c) := by
  decide +kernel


/-! ## IIb parity 0: reference part 61 steps,
branch part 21 steps, entry dir 2,
exit rel (-1, -2, 1) -/
def footRC0 : List Cell := [(-3, -2), (-3, -1), (-2, -3), (-2, -2), (-2, -1), (-2, 0), (-1, -3), (-1, -2), (-1, -1), (-1, 0), (0, -3), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (1, -3), (1, -2), (1, -1), (1, 0), (1, 1), (1, 2), (2, -2), (2, -1), (2, 0), (2, 1), (3, -1), (3, 0)]
def blacksRC0 : List Cell := [(-1, -3), (-1, 0), (0, -2), (0, 1), (1, 0), (1, 1), (2, -1), (2, 0)]
def finRC0 : List Cell := [(-3, -2), (-3, -1), (-2, -3), (-2, -2), (-2, -1), (-2, 0), (-1, -3), (-1, -1), (0, -1), (0, 0), (0, 2), (1, -3), (1, -2), (1, -1), (1, 0), (1, 1), (1, 2), (2, -2), (2, -1), (2, 0), (2, 1), (3, -1), (3, 0)]
def footBC0 : List Cell := [(-3, -2), (-3, -1), (-2, -2), (-2, -1), (-2, 0), (-1, -2), (-1, -1), (-1, 0), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1)]
def blacksBC0 : List Cell := [(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1)]
def finBC0 : List Cell := [(-3, -2), (-3, -1), (-2, -1), (-2, 0), (-1, -1)]
def profEntryC0 : List Cell := [(0, -1), (0, 0), (2, 0), (2, 1), (2, 2), (2, 4), (3, -1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 2), (4, 4), (4, 6), (5, 3), (5, 4), (5, 5), (5, 6), (6, 2), (6, 4), (6, 6), (6, 8)]
def profExitC0 : List Cell := [(-2, -3), (-2, -2), (0, -2), (0, -1), (0, 0), (0, 2), (1, -3), (1, -2), (1, -1), (1, 0), (1, 1), (1, 2), (2, -2), (2, 0), (2, 2), (2, 4), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 2), (4, 4), (4, 6), (5, 3), (5, 4), (5, 5), (5, 6), (6, 2), (6, 4), (6, 6), (6, 8)]
def tplRC0 : State := ⟨(0, 0), 2, fun c => decide (c ∈ blacksRC0)⟩
def tplBC0 : State := ⟨(0, 0), 2, fun c => decide (c ∈ blacksBC0)⟩


set_option maxRecDepth 100000 in
theorem tplRC0_end :
    (run tplRC0 61).pos = (-1, -2) ∧
    (run tplRC0 61).dir = 1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem tplRC0_visited :
    ∀ i, i < 61 → (run tplRC0 i).pos ∈ footRC0 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem tplRC0_fin :
    footRC0.filter (fun c => (run tplRC0 61).col c) = finRC0 := by
  decide +kernel


set_option maxRecDepth 100000 in
theorem tplBC0_end :
    (run tplBC0 21).pos = (-1, -2) ∧
    (run tplBC0 21).dir = 1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem tplBC0_visited :
    ∀ i, i < 21 → (run tplBC0 i).pos ∈ footBC0 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem tplBC0_fin :
    footBC0.filter (fun c => (run tplBC0 21).col c) = finBC0 := by
  decide +kernel


def rInitC0 (c : Cell) : Bool :=
  if c ∈ footRC0 then tplRC0.col c
  else if c ∈ footBC0 then xor (tplBC0.col c) (decide (c ∈ profEntryC0))
  else false
def bInitC0 (c : Cell) : Bool := xor (rInitC0 c) (decide (c ∈ profEntryC0))
def bFinC0 (c : Cell) : Bool :=
  if c ∈ footBC0 then decide (c ∈ finBC0) else bInitC0 c
def rFinC0 (c : Cell) : Bool :=
  if c ∈ footRC0 then decide (c ∈ finRC0) else rInitC0 c
set_option maxRecDepth 100000 in
theorem tableC0 : ∀ c ∈ windowII,
    ((bFinC0 c != rFinC0 c) = true ↔ c ∈ profExitC0) ∧
    (c ∈ footBC0 → bInitC0 c = tplBC0.col c) ∧
    (c ∈ footRC0 → rInitC0 c = tplRC0.col c) := by
  decide +kernel


/-! ## IIb parity 1: reference part 21 steps,
branch part 61 steps, entry dir 2,
exit rel (-1, -2, 1) -/
def footRC1 : List Cell := [(-3, -2), (-3, -1), (-2, -2), (-2, -1), (-2, 0), (-1, -2), (-1, -1), (-1, 0), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1)]
def blacksRC1 : List Cell := [(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0), (1, 1)]
def finRC1 : List Cell := [(-3, -2), (-3, -1), (-2, -1), (-2, 0), (-1, -1)]
def footBC1 : List Cell := [(-3, -2), (-3, -1), (-2, -3), (-2, -2), (-2, -1), (-2, 0), (-1, -3), (-1, -2), (-1, -1), (-1, 0), (0, -3), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (1, -3), (1, -2), (1, -1), (1, 0), (1, 1), (1, 2), (2, -2), (2, -1), (2, 0), (2, 1), (3, -1), (3, 0)]
def blacksBC1 : List Cell := [(-1, -3), (-1, 0), (0, -2), (0, 1), (1, 0), (1, 1), (2, -1), (2, 0)]
def finBC1 : List Cell := [(-3, -2), (-3, -1), (-2, -3), (-2, -2), (-2, -1), (-2, 0), (-1, -3), (-1, -1), (0, -1), (0, 0), (0, 2), (1, -3), (1, -2), (1, -1), (1, 0), (1, 1), (1, 2), (2, -2), (2, -1), (2, 0), (2, 1), (3, -1), (3, 0)]
def profEntryC1 : List Cell := [(0, -1), (0, 0), (2, 0), (2, 1), (2, 2), (2, 4), (3, -1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 2), (4, 4), (4, 6), (5, 3), (5, 4), (5, 5), (5, 6), (6, 2), (6, 4), (6, 6), (6, 8)]
def profExitC1 : List Cell := [(-2, -3), (-2, -2), (0, -2), (0, -1), (0, 0), (0, 2), (1, -3), (1, -2), (1, -1), (1, 0), (1, 1), (1, 2), (2, -2), (2, 0), (2, 2), (2, 4), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 2), (4, 4), (4, 6), (5, 3), (5, 4), (5, 5), (5, 6), (6, 2), (6, 4), (6, 6), (6, 8)]
def tplRC1 : State := ⟨(0, 0), 2, fun c => decide (c ∈ blacksRC1)⟩
def tplBC1 : State := ⟨(0, 0), 2, fun c => decide (c ∈ blacksBC1)⟩


set_option maxRecDepth 100000 in
theorem tplRC1_end :
    (run tplRC1 21).pos = (-1, -2) ∧
    (run tplRC1 21).dir = 1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem tplRC1_visited :
    ∀ i, i < 21 → (run tplRC1 i).pos ∈ footRC1 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem tplRC1_fin :
    footRC1.filter (fun c => (run tplRC1 21).col c) = finRC1 := by
  decide +kernel


set_option maxRecDepth 100000 in
theorem tplBC1_end :
    (run tplBC1 61).pos = (-1, -2) ∧
    (run tplBC1 61).dir = 1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem tplBC1_visited :
    ∀ i, i < 61 → (run tplBC1 i).pos ∈ footBC1 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem tplBC1_fin :
    footBC1.filter (fun c => (run tplBC1 61).col c) = finBC1 := by
  decide +kernel


def rInitC1 (c : Cell) : Bool :=
  if c ∈ footRC1 then tplRC1.col c
  else if c ∈ footBC1 then xor (tplBC1.col c) (decide (c ∈ profEntryC1))
  else false
def bInitC1 (c : Cell) : Bool := xor (rInitC1 c) (decide (c ∈ profEntryC1))
def bFinC1 (c : Cell) : Bool :=
  if c ∈ footBC1 then decide (c ∈ finBC1) else bInitC1 c
def rFinC1 (c : Cell) : Bool :=
  if c ∈ footRC1 then decide (c ∈ finRC1) else rInitC1 c
set_option maxRecDepth 100000 in
theorem tableC1 : ∀ c ∈ windowII,
    ((bFinC1 c != rFinC1 c) = true ↔ c ∈ profExitC1) ∧
    (c ∈ footBC1 → bInitC1 c = tplBC1.col c) ∧
    (c ∈ footRC1 → rInitC1 c = tplRC1.col c) := by
  decide +kernel


set_option maxRecDepth 100000 in
theorem profShiftE0 : ∀ c ∈ windowII,
    (c ∈ profEntryE1 ↔ (c.1 + 2, c.2 + 1) ∈ profExitE0) := by
  decide +kernel
/-- Reference colours on the branch footprint at next entry
(restoration data; SegPrem must supply these for the real segment). -/
def refOnBE1 (c : Cell) : Bool :=
  xor (tplBE1.col c) (decide (c ∈ profEntryE1))
theorem restoreE1 : ∀ c ∈ footBE1,
    xor (refOnBE1 c) (decide (c ∈ profEntryE1)) =
      tplBE1.col c := by
  intro c _
  unfold refOnBE1
  cases h : decide (c ∈ profEntryE1) <;> simp [h]


set_option maxRecDepth 100000 in
theorem profShiftE1 : ∀ c ∈ windowII,
    (c ∈ profEntryE0 ↔ (c.1 + 2, c.2 + -1) ∈ profExitE1) := by
  decide +kernel
/-- Reference colours on the branch footprint at next entry
(restoration data; SegPrem must supply these for the real segment). -/
def refOnBE0 (c : Cell) : Bool :=
  xor (tplBE0.col c) (decide (c ∈ profEntryE0))
theorem restoreE0 : ∀ c ∈ footBE0,
    xor (refOnBE0 c) (decide (c ∈ profEntryE0)) =
      tplBE0.col c := by
  intro c _
  unfold refOnBE0
  cases h : decide (c ∈ profEntryE0) <;> simp [h]


set_option maxRecDepth 100000 in
theorem profShiftC0 : ∀ c ∈ windowII,
    (c ∈ profEntryC1 ↔ (c.1 + -2, c.2 + -2) ∈ profExitC0) := by
  decide +kernel
/-- Reference colours on the branch footprint at next entry
(restoration data; SegPrem must supply these for the real segment). -/
def refOnBC1 (c : Cell) : Bool :=
  xor (tplBC1.col c) (decide (c ∈ profEntryC1))
theorem restoreC1 : ∀ c ∈ footBC1,
    xor (refOnBC1 c) (decide (c ∈ profEntryC1)) =
      tplBC1.col c := by
  intro c _
  unfold refOnBC1
  cases h : decide (c ∈ profEntryC1) <;> simp [h]


set_option maxRecDepth 100000 in
theorem profShiftC1 : ∀ c ∈ windowII,
    (c ∈ profEntryC0 ↔ (c.1 + -2, c.2 + -2) ∈ profExitC1) := by
  decide +kernel
/-- Reference colours on the branch footprint at next entry
(restoration data; SegPrem must supply these for the real segment). -/
def refOnBC0 (c : Cell) : Bool :=
  xor (tplBC0.col c) (decide (c ∈ profEntryC0))
theorem restoreC0 : ∀ c ∈ footBC0,
    xor (refOnBC0 c) (decide (c ∈ profEntryC0)) =
      tplBC0.col c := by
  intro c _
  unfold refOnBC0
  cases h : decide (c ∈ profEntryC0) <;> simp [h]

/-! ## IIa-east anchor invariant and segment premise (conditional)

Entry anchors: even `(X, -2)` dir 0, odd `(X, -1)` dir 3, with
`X` increasing by 2 per lap (even X = 302 + 4j at lap 14 + 2j in the
class-C data).  Trace band: `y ∈ [-4, 3]`, `270 ≤ x ≤ X + 1` at entry
(`x ≤ X + 3` at exit, since the tip advances 2 per lap).
Segment = exit -> next entry; class-C data (13/12 laps): reference
segment visits the band rectangle only in the 13 (even) resp. 9 (odd)
cells `segE0`/`segE1` relative to the next entry, and visits no
D-exit cell. -/

/-- Segment band-rectangle visits rel. next entry, even -> odd. -/
def segE0 : List Cell := [(-3, 4), (-2, 4), (-1, -3), (-1, 3), (-1, 4),
  (0, -3), (0, -2), (0, 3), (0, 4), (1, -3), (1, -2), (1, -1), (1, 0)]
/-- Segment band-rectangle visits rel. next entry, odd -> even. -/
def segE1 : List Cell := [(-2, 4), (-1, 4), (-1, 5), (0, -2), (0, -1),
  (0, 5), (1, -2), (1, -1), (1, 5)]

set_option maxRecDepth 100000 in
theorem segE0_disjoint : ∀ c ∈ segE0, c ∉ profEntryE1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem segE1_disjoint : ∀ c ∈ segE1, c ∉ profEntryE0 := by decide +kernel

/-- Even entry invariant: branch `s`, reference `t` at `(X,-2)` dir 0,
templates on footprints, diff contained in the trace band, D profile
`profEntryE0` on the window. -/
structure InvE0 (s t : State) (X : Int) : Prop where
  hspos : s.pos = (X, -2)
  htpos : t.pos = (X, -2)
  hsdir : s.dir = 0
  htdir : t.dir = 0
  hX : 302 ≤ X
  htpl : ∀ c ∈ footBE0, s.col (X + c.1, -2 + c.2) = tplBE0.col c
  href : ∀ c ∈ footRE0, t.col (X + c.1, -2 + c.2) = tplRE0.col c
  hcont : ∀ c, s.col c ≠ t.col c →
    -4 ≤ c.2 ∧ c.2 ≤ 3 ∧ 270 ≤ c.1 ∧ c.1 ≤ X + 1
  hprof : ∀ c, -12 ≤ c.1 - X → c.1 - X ≤ 6 →
    -8 ≤ c.2 + 2 → c.2 + 2 ≤ 8 →
    (s.col c ≠ t.col c ↔ (c.1 - X, c.2 + 2) ∈ profEntryE0)

/-- Odd entry invariant at `(X,-1)` dir 3. -/
structure InvE1 (s t : State) (X : Int) : Prop where
  hspos : s.pos = (X, -1)
  htpos : t.pos = (X, -1)
  hsdir : s.dir = 3
  htdir : t.dir = 3
  hX : 304 ≤ X
  htpl : ∀ c ∈ footBE1, s.col (X + c.1, -1 + c.2) = tplBE1.col c
  href : ∀ c ∈ footRE1, t.col (X + c.1, -1 + c.2) = tplRE1.col c
  hcont : ∀ c, s.col c ≠ t.col c →
    -4 ≤ c.2 ∧ c.2 ≤ 3 ∧ 270 ≤ c.1 ∧ c.1 ≤ X + 1
  hprof : ∀ c, -12 ≤ c.1 - X → c.1 - X ≤ 6 →
    -8 ≤ c.2 + 1 → c.2 + 1 ≤ 8 →
    (s.col c ≠ t.col c ↔ (c.1 - X, c.2 + 1) ∈ profEntryE1)

/-- Segment premise, even exit -> odd entry: reference segment of
length `L` from exit state `tExit` (pose `(X+1,2)` dir 1) ends at
`(X+2,-1)` dir 3, its band-rectangle visits are localised to `segE0`
(relative to next entry) or `x ≤ 269`, and the reference templates
hold at the next entry.  External lap-word content, NOT proved here
(D); finite-backed for 13 laps (class C). -/
structure SegPremE0 (tExit : State) (X : Int) (L : Nat) : Prop where
  endpos : (run tExit L).pos = (X + 2, -1)
  enddir : (run tExit L).dir = 3
  loc : ∀ i, i < L → -4 ≤ (run tExit i).pos.2 → (run tExit i).pos.2 ≤ 3 →
    270 ≤ (run tExit i).pos.1 →
    ((run tExit i).pos.1 - (X + 2), (run tExit i).pos.2 + 1) ∈ segE0 ∨
      (run tExit i).pos.1 ≤ 269
  refnext : ∀ c ∈ footRE1,
    (run tExit L).col ((X + 2) + c.1, -1 + c.2) = tplRE1.col c
  refnextB : ∀ c ∈ footBE1,
    (run tExit L).col ((X + 2) + c.1, -1 + c.2) = refOnBE1 c

/-- Segment premise, odd exit -> even entry. -/
structure SegPremE1 (tExit : State) (X : Int) (L : Nat) : Prop where
  endpos : (run tExit L).pos = (X + 2, -2)
  enddir : (run tExit L).dir = 0
  loc : ∀ i, i < L → -4 ≤ (run tExit i).pos.2 → (run tExit i).pos.2 ≤ 3 →
    270 ≤ (run tExit i).pos.1 →
    ((run tExit i).pos.1 - (X + 2), (run tExit i).pos.2 + 2) ∈ segE1 ∨
      (run tExit i).pos.1 ≤ 269
  refnext : ∀ c ∈ footRE0,
    (run tExit L).col ((X + 2) + c.1, -2 + c.2) = tplRE0.col c
  refnextB : ∀ c ∈ footBE0,
    (run tExit L).col ((X + 2) + c.1, -2 + c.2) = refOnBE0 c

end V214IITemplate
