import V209CopyTemplate

/-! v210: copy-type joint (Aether-254; 19-black spiral blueprint202609,
attribution required) — reference-segment coupling and lap-step assembly.

Finite data (class C, wall-memory/v210_segment3.c, steady parts
k=0..59, flip at t=1.2M): branch segment B_k -> A_{k+1} has exactly
the reference segment length and trajectory (60/60, lengths
17991..25601); phase-aligned diff D satisfies D_{A,k+1} = D_{B,k}
(60/60) and segments visit no D_{B,k} cell (0/60).  Segment visits
inside the trace band y in [-32,-21] with dx <= 8 are only the
6 (88) resp. 5 (152) cells seg88/seg152 near B, disjoint from the
D_B profile; visits with ax+4 <= x <= -264 in the band: 0 total.
D profiles (dx in [-4,8], dy in [-14,0] rel. anchor A) are stable
per parity from k=4/5 on (profA88/profB88/profA152/profB152 below,
extracted at k=6/7).

This file proves (annotated B, conditional where stated):
1. `segment_couple`: finite coupling — same pose, agreement outside
   D, reference segment never visiting D implies identical segment
   trajectory, equal end pose, and diff set preserved exactly.
2. Reference 96-step part templates tplRef88/tplRef152 (decide),
   with detour transfer mirroring v209.
3. Finite table identities (decide): D profile update through the
   part (profA -> profB), template restoration at the next anchor
   (ref template xor D_B profile = branch template), profile shift,
   segband/profile disjointness.
4. `step88`/`step152`: one full lap (part + reference segment)
   preserves the anchor invariant Inv88/Inv152, GIVEN the segment
   premise SegPrem88/SegPrem152 (segment end pose, band localisation
   of segment visits, reference template at next anchor).
5. `copy_cycle_conditional`: two-step induction — given the initial
   invariant and segment premises at every lap, the invariant (hence
   88/152 part templates and D profile) holds at every lap.

NOT proved here (D): the segment premises themselves (external
Langton19 lap-word connection: segment length/end pose, band
localisation via segE event bounds, reference template from the
lap word), and the initial invariant for the actual trajectory
(finite check at k=4, ax=-284, class C).  Hence no unconditional
copy-type permanence, minimality, world-first, priority or
complete-originality claim.  No incomplete proofs, no native
evaluation. -/
namespace V210CopySegment
open V69TrackA V208CopyJoint V209CopyTemplate

/-! ## Extracted finite data (class C; see header) -/

/-- Reference 96-part footprint, even parity (dir 3), 52 cells. -/
def footRef88 : List Cell := [(0, -13), (1, -13), (-2, -12), (-1, -12), (0, -12), (1, -12), (-2, -11), (-1, -11), (0, -11), (1, -11), (-1, -10), (0, -10), (1, -10), (2, -10), (-1, -9), (0, -9), (1, -9), (2, -9), (-2, -8), (-1, -8), (0, -8), (1, -8), (-2, -7), (-1, -7), (0, -7), (1, -7), (-1, -6), (0, -6), (1, -6), (2, -6), (-1, -5), (0, -5), (1, -5), (2, -5), (-2, -4), (-1, -4), (0, -4), (1, -4), (-2, -3), (-1, -3), (0, -3), (1, -3), (-1, -2), (0, -2), (1, -2), (2, -2), (-1, -1), (0, -1), (1, -1), (2, -1), (-1, 0), (0, 0)]
/-- Reference 96-part initial black cells, even parity (25). -/
def blacksRef88 : List Cell := [(0, -13), (1, -13), (1, -12), (1, -11), (0, -10), (1, -10), (2, -10), (0, -9), (1, -9), (2, -9), (1, -8), (1, -7), (0, -6), (1, -6), (2, -6), (0, -5), (1, -5), (2, -5), (1, -4), (1, -3), (0, -2), (1, -2), (2, -2), (2, -1), (0, 0)]
/-- Reference 96-part final black cells in footprint, even (25). -/
def finRef88 : List Cell := [(-2, -12), (0, -12), (-2, -11), (-1, -11), (0, -11), (-1, -10), (-1, -9), (-2, -8), (-1, -8), (0, -8), (-2, -7), (-1, -7), (0, -7), (-1, -6), (-1, -5), (-2, -4), (-1, -4), (0, -4), (-2, -3), (-1, -3), (0, -3), (-1, -2), (-1, -1), (-1, 0), (0, 0)]
/-- Reference 96-part footprint, odd parity (dir 0), 52 cells. -/
def footRef152 : List Cell := [(-2, -13), (-1, -13), (0, -13), (-2, -12), (-1, -12), (0, -12), (1, -12), (-2, -11), (-1, -11), (0, -11), (1, -11), (-3, -10), (-2, -10), (-1, -10), (0, -10), (-3, -9), (-2, -9), (-1, -9), (0, -9), (-2, -8), (-1, -8), (0, -8), (1, -8), (-2, -7), (-1, -7), (0, -7), (1, -7), (-3, -6), (-2, -6), (-1, -6), (0, -6), (-3, -5), (-2, -5), (-1, -5), (0, -5), (-2, -4), (-1, -4), (0, -4), (1, -4), (-2, -3), (-1, -3), (0, -3), (1, -3), (-3, -2), (-2, -2), (-1, -2), (0, -2), (-3, -1), (-2, -1), (-1, -1), (-1, 0), (0, 0)]
/-- Reference 96-part initial black cells, odd parity (27). -/
def blacksRef152 : List Cell := [(0, -13), (-1, -12), (0, -12), (1, -12), (-1, -11), (0, -11), (1, -11), (0, -10), (0, -9), (-1, -8), (0, -8), (1, -8), (-1, -7), (0, -7), (1, -7), (0, -6), (0, -5), (-1, -4), (0, -4), (1, -4), (-1, -3), (0, -3), (1, -3), (0, -2), (-2, -1), (-1, 0), (0, 0)]
/-- Reference 96-part final black cells in footprint, odd (27). -/
def finRef152 : List Cell := [(-2, -13), (-2, -12), (-1, -12), (0, -12), (-2, -11), (-3, -10), (-2, -10), (-1, -10), (-3, -9), (-2, -9), (-1, -9), (-2, -8), (-2, -7), (-3, -6), (-2, -6), (-1, -6), (-3, -5), (-2, -5), (-1, -5), (-2, -4), (-2, -3), (-3, -2), (-2, -2), (-1, -2), (-3, -1), (-2, -1), (-1, -1)]

/-- D profile at A, even parity (68 cells, dx[-4,8] dy[-14,0]). -/
def profA88 : List Cell := [(3, -13), (4, -13), (7, -13), (8, -13), (0, -12), (1, -12), (4, -12), (5, -12), (8, -12), (0, -11), (1, -11), (3, -11), (4, -11), (5, -11), (6, -11), (7, -11), (8, -11), (0, -10), (2, -10), (3, -10), (4, -10), (5, -10), (6, -10), (7, -10), (8, -10), (0, -9), (2, -9), (4, -9), (5, -9), (8, -9), (0, -8), (2, -8), (3, -8), (4, -8), (7, -8), (8, -8), (0, -7), (2, -7), (3, -7), (4, -7), (7, -7), (8, -7), (1, -6), (2, -6), (4, -6), (5, -6), (8, -6), (1, -5), (2, -5), (3, -5), (4, -5), (5, -5), (6, -5), (7, -5), (8, -5), (3, -4), (4, -4), (5, -4), (6, -4), (7, -4), (8, -4), (4, -3), (5, -3), (8, -3), (3, -2), (4, -2), (7, -2), (8, -2)]
/-- D profile at B, even parity (72 cells). -/
def profB88 : List Cell := [(3, -13), (4, -13), (7, -13), (8, -13), (-2, -12), (1, -12), (4, -12), (5, -12), (8, -12), (-2, -11), (-1, -11), (0, -11), (1, -11), (3, -11), (4, -11), (5, -11), (6, -11), (7, -11), (8, -11), (-2, -10), (-1, -10), (3, -10), (4, -10), (5, -10), (6, -10), (7, -10), (8, -10), (-2, -9), (0, -9), (4, -9), (5, -9), (8, -9), (-2, -8), (0, -8), (3, -8), (4, -8), (7, -8), (8, -8), (-2, -7), (0, -7), (3, -7), (4, -7), (7, -7), (8, -7), (0, -6), (1, -6), (4, -6), (5, -6), (8, -6), (-1, -5), (1, -5), (3, -5), (4, -5), (5, -5), (6, -5), (7, -5), (8, -5), (-1, -4), (0, -4), (3, -4), (4, -4), (5, -4), (6, -4), (7, -4), (8, -4), (4, -3), (5, -3), (8, -3), (3, -2), (4, -2), (7, -2), (8, -2)]
/-- D profile at A, odd parity (60 cells). -/
def profA152 : List Cell := [(4, -13), (5, -13), (8, -13), (-1, -12), (2, -12), (5, -12), (6, -12), (-1, -11), (0, -11), (1, -11), (2, -11), (4, -11), (5, -11), (6, -11), (7, -11), (8, -11), (-1, -10), (0, -10), (4, -10), (5, -10), (6, -10), (7, -10), (8, -10), (-1, -9), (1, -9), (5, -9), (6, -9), (-1, -8), (1, -8), (4, -8), (5, -8), (8, -8), (-1, -7), (1, -7), (4, -7), (5, -7), (8, -7), (1, -6), (2, -6), (5, -6), (6, -6), (0, -5), (2, -5), (4, -5), (5, -5), (6, -5), (7, -5), (8, -5), (0, -4), (1, -4), (4, -4), (5, -4), (6, -4), (7, -4), (8, -4), (5, -3), (6, -3), (4, -2), (5, -2), (8, -2)]
/-- D profile at B, odd parity (88 cells). -/
def profB152 : List Cell := [(0, -13), (1, -13), (4, -13), (5, -13), (8, -13), (-3, -12), (-2, -12), (1, -12), (2, -12), (5, -12), (6, -12), (-3, -11), (-2, -11), (0, -11), (1, -11), (2, -11), (3, -11), (4, -11), (5, -11), (6, -11), (7, -11), (8, -11), (-3, -10), (-1, -10), (0, -10), (1, -10), (2, -10), (3, -10), (4, -10), (5, -10), (6, -10), (7, -10), (8, -10), (-3, -9), (-1, -9), (1, -9), (2, -9), (5, -9), (6, -9), (-3, -8), (-1, -8), (0, -8), (1, -8), (4, -8), (5, -8), (8, -8), (-3, -7), (-1, -7), (0, -7), (1, -7), (4, -7), (5, -7), (8, -7), (-2, -6), (-1, -6), (1, -6), (2, -6), (5, -6), (6, -6), (-2, -5), (-1, -5), (0, -5), (1, -5), (2, -5), (3, -5), (4, -5), (5, -5), (6, -5), (7, -5), (8, -5), (0, -4), (1, -4), (2, -4), (3, -4), (4, -4), (5, -4), (6, -4), (7, -4), (8, -4), (1, -3), (2, -3), (5, -3), (6, -3), (0, -2), (1, -2), (4, -2), (5, -2), (8, -2)]
/-- Segment band visits (dx,dy rel. A), even parity (6 cells). -/
def seg88 : List Cell := [(-1, -13), (0, -13), (1, -13), (2, -13), (-1, -12), (0, -12)]
/-- Segment band visits (dx,dy rel. A), odd parity (5 cells). -/
def seg152 : List Cell := [(-3, -13), (-2, -13), (-1, -13), (-1, -12), (0, -12)]

/-- Profile window dx in [-4,8], dy in [-14,0]. -/
def window : List Cell :=
  (List.range 13).flatMap fun i : Nat =>
    (List.range 15).map fun j : Nat => ((i : Int) - 4, (j : Int) - 14)

theorem window_mem_iff {c : Cell} :
    c ∈ window ↔ -4 ≤ c.1 ∧ c.1 ≤ 8 ∧ -14 ≤ c.2 ∧ c.2 ≤ 0 := by
  constructor
  · intro h
    simp only [window, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨i, hi, j, hj, hji⟩ := h
    have h1 : c.1 = (i : Int) - 4 := by rw [← hji]
    have h2 : c.2 = (j : Int) - 14 := by rw [← hji]
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    simp only [window, List.mem_flatMap, List.mem_range, List.mem_map]
    have e1 : ((c.1 + 4).toNat : Int) = c.1 + 4 := Int.toNat_of_nonneg (by omega)
    have e2 : ((c.2 + 14).toNat : Int) = c.2 + 14 := Int.toNat_of_nonneg (by omega)
    refine ⟨(c.1 + 4).toNat, by omega, (c.2 + 14).toNat, by omega, ?_⟩
    exact Prod.ext (by omega) (by omega)

/-! ## Reference 96-part templates -/

def tplRef88 : State := ⟨(0, 0), 3, fun c => decide (c ∈ blacksRef88)⟩
def tplRef152 : State := ⟨(0, 0), 0, fun c => decide (c ∈ blacksRef152)⟩

set_option maxRecDepth 100000 in
theorem tplRef88_end :
    (run tplRef88 96).pos = (0, -12) ∧ (run tplRef88 96).dir = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tplRef152_end :
    (run tplRef152 96).pos = (0, -12) ∧ (run tplRef152 96).dir = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tplRef88_visited_subset :
    ∀ i, i < 96 → (run tplRef88 i).pos ∈ footRef88 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tplRef152_visited_subset :
    ∀ i, i < 96 → (run tplRef152 i).pos ∈ footRef152 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem footRef88_visited :
    ∀ c ∈ footRef88, ∃ i, i < 96 ∧ (run tplRef88 i).pos = c := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem footRef152_visited :
    ∀ c ∈ footRef152, ∃ i, i < 96 ∧ (run tplRef152 i).pos = c := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tplRef88_fin :
    footRef88.filter (fun c => (run tplRef88 96).col c) = finRef88 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tplRef152_fin :
    footRef152.filter (fun c => (run tplRef152 96).col c) = finRef152 := by
  decide +kernel

/-- Reference 96-part detour, even parity (transfer via v209). -/
theorem detourRef88 (t : State) (v : Cell)
    (hpos : t.pos = v) (hdir : t.dir = 3)
    (hagree : ∀ c ∈ footRef88,
      t.col (v.1 + c.1, v.2 + c.2) = tplRef88.col c) :
    (run t 96).pos = (v.1, v.2 - 12) ∧ (run t 96).dir = 3 ∧
    ∀ c ∈ footRef88,
      (run t 96).col (v.1 + c.1, v.2 + c.2) =
        decide (c ∈ finRef88) := by
  obtain ⟨hp, hd, hcol⟩ := detour_transfer rfl tplRef88_visited_subset
    footRef88_visited tplRef88_end t v hpos hdir hagree
  refine ⟨?_, hd, fun c hc => ?_⟩
  · rw [hp]; exact Prod.ext (by simp only []; omega) (by simp only []; omega)
  · rw [hcol c hc, fin_colour tplRef88_fin hc]

/-- Reference 96-part detour, odd parity. -/
theorem detourRef152 (t : State) (v : Cell)
    (hpos : t.pos = v) (hdir : t.dir = 0)
    (hagree : ∀ c ∈ footRef152,
      t.col (v.1 + c.1, v.2 + c.2) = tplRef152.col c) :
    (run t 96).pos = (v.1, v.2 - 12) ∧ (run t 96).dir = 0 ∧
    ∀ c ∈ footRef152,
      (run t 96).col (v.1 + c.1, v.2 + c.2) =
        decide (c ∈ finRef152) := by
  obtain ⟨hp, hd, hcol⟩ := detour_transfer rfl tplRef152_visited_subset
    footRef152_visited tplRef152_end t v hpos hdir hagree
  refine ⟨?_, hd, fun c hc => ?_⟩
  · rw [hp]; exact Prod.ext (by simp only []; omega) (by simp only []; omega)
  · rw [hcol c hc, fin_colour tplRef152_fin hc]

/-! ## Generic lemmas -/

theorem run_add (s : State) : ∀ m n : Nat,
    run s (m + n) = run (run s m) n := by
  intro m n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 from by omega]
    show step (run s (m + n)) = step (run (run s m) n)
    rw [ih]

/-- Colour of a never-visited cell is unchanged. -/
theorem col_run_eq_of_not_visited {s : State} {c : Cell} :
    ∀ {n : Nat}, (∀ i, i < n → (run s i).pos ≠ c) →
      (run s n).col c = s.col c := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have h1 : (run s n).col c = s.col c :=
      ih (fun i hi => h i (by omega))
    show (step (run s n)).col c = s.col c
    simp only [step]
    rw [if_neg (fun hc => h n (by omega) hc.symm), h1]

/-- Visited positions transfer from a template (companion to
v209 `detour_transfer`). -/
theorem visited_transfer {tpl : State} {n : Nat} {foot : List Cell}
    (htplpos : tpl.pos = (0, 0))
    (hvis : ∀ i, i < n → (run tpl i).pos ∈ foot)
    (s : State) (v : Cell)
    (hpos : s.pos = v) (hdir : s.dir = tpl.dir)
    (hagree : ∀ c ∈ foot,
      s.col (v.1 + c.1, v.2 + c.2) = tpl.col c) :
    ∀ i, i ≤ n → (run s i).pos =
      (v.1 + (run tpl i).pos.1, v.2 + (run tpl i).pos.2) := by
  have hshift_pos : ∀ i, (run (shiftState v tpl) i).pos =
      (v.1 + (run tpl i).pos.1, v.2 + (run tpl i).pos.2) := by
    intro i
    rw [run_shift, shiftState_pos]
    exact Prod.ext (by simp only []; omega) (by simp only []; omega)
  have hagree' : ∀ c, (∃ i, i < n ∧ c = (run (shiftState v tpl) i).pos) →
      (shiftState v tpl).col c = s.col c := by
    rintro c ⟨i, hi, rfl⟩
    rw [hshift_pos i]
    have hmem := hvis i hi
    show tpl.col ((v.1 + (run tpl i).pos.1) - v.1,
        (v.2 + (run tpl i).pos.2) - v.2) = _
    rw [show (v.1 + (run tpl i).pos.1) - v.1 = (run tpl i).pos.1 by omega,
      show (v.2 + (run tpl i).pos.2) - v.2 = (run tpl i).pos.2 by omega]
    exact (hagree _ hmem).symm
  have hpos' : (shiftState v tpl).pos = s.pos := by
    rw [shiftState_pos, htplpos, hpos]
    exact Prod.ext (by simp only []; omega) (by simp only []; omega)
  intro i hi
  obtain ⟨hp, -, -⟩ :=
    run_agree_on_visited hpos' hdir.symm hagree' i hi
  rw [← hp, hshift_pos i]

/-- Finite segment coupling: same pose, agreement outside `D`, and
the reference (`t`) segment never visiting `D` imply identical
segment trajectory, equal end pose, agreement outside `D` at the
end, and unchanged colours on `D` (diff set preserved exactly). -/
theorem segment_couple {s t : State} {D : Cell → Prop} {n : Nat}
    (hpos : s.pos = t.pos) (hdir : s.dir = t.dir)
    (hagree : ∀ c, ¬ D c → s.col c = t.col c)
    (hnever : ∀ i, i < n → ¬ D (run t i).pos) :
    (run s n).pos = (run t n).pos ∧ (run s n).dir = (run t n).dir ∧
    (∀ c, ¬ D c → (run s n).col c = (run t n).col c) ∧
    (∀ c, D c → (run s n).col c = s.col c ∧
      (run t n).col c = t.col c) := by
  induction n with
  | zero => exact ⟨hpos, hdir, hagree, fun c _ => ⟨rfl, rfl⟩⟩
  | succ n ih =>
    obtain ⟨hp, hd, ha, hD⟩ :=
      ih (fun i hi => hnever i (by omega))
    have hout : ¬ D (run s n).pos := by
      rw [hp]; exact hnever n (by omega)
    obtain ⟨hp', hd', ha', hD'⟩ :=
      V195WallMemory.step_preserves hp hd ha hout
    refine ⟨hp', hd', ha', fun c hc => ⟨?_, ?_⟩⟩
    · show (step (run s n)).col c = s.col c
      rw [(hD' c hc).1, (hD c hc).1]
    · show (step (run t n)).col c = t.col c
      rw [(hD' c hc).2, (hD c hc).2]

theorem bool_xor_of_ne_iff {a b : Bool} {p : Prop} [Decidable p]
    (h : a ≠ b ↔ p) : a = xor b (decide p) := by
  cases a <;> cases b <;> simp_all

theorem ne_iff_of_xor_eq {a b : Bool} {p : Prop} [Decidable p]
    (h : a = xor b (decide p)) : a ≠ b ↔ p := by
  cases a <;> cases b <;> simp_all

/-! ## Finite table identities (decide) -/

/-- Initial/final colour tables on the profile window, even parity.
`rInit88`/`bInit88`: reference/branch colour at A; outside both
footprints the reference colour is set to `false` and the branch
colour to the D-profile bit, which is consistent because only the
difference matters there. -/
def rInit88 (c : Cell) : Bool :=
  if c ∈ footRef88 then tplRef88.col c
  else if c ∈ foot88 then xor (tpl88.col c) (decide (c ∈ profA88))
  else false
def bInit88 (c : Cell) : Bool := xor (rInit88 c) (decide (c ∈ profA88))
def bFin88 (c : Cell) : Bool :=
  if c ∈ foot88 then decide (c ∈ finBlacks88) else bInit88 c
def rFin88 (c : Cell) : Bool :=
  if c ∈ footRef88 then decide (c ∈ finRef88) else rInit88 c

def rInit152 (c : Cell) : Bool :=
  if c ∈ footRef152 then tplRef152.col c
  else if c ∈ foot152 then xor (tpl152.col c) (decide (c ∈ profA152))
  else false
def bInit152 (c : Cell) : Bool := xor (rInit152 c) (decide (c ∈ profA152))
def bFin152 (c : Cell) : Bool :=
  if c ∈ foot152 then decide (c ∈ finBlacks152) else bInit152 c
def rFin152 (c : Cell) : Bool :=
  if c ∈ footRef152 then decide (c ∈ finRef152) else rInit152 c

set_option maxRecDepth 100000 in
theorem table88 : ∀ c ∈ window,
    ((bFin88 c != rFin88 c) = true ↔ c ∈ profB88) ∧
    (c ∈ foot88 → bInit88 c = tpl88.col c) ∧
    (c ∈ footRef88 → rInit88 c = tplRef88.col c) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem table152 : ∀ c ∈ window,
    ((bFin152 c != rFin152 c) = true ↔ c ∈ profB152) ∧
    (c ∈ foot152 → bInit152 c = tpl152.col c) ∧
    (c ∈ footRef152 → rInit152 c = tplRef152.col c) := by
  decide +kernel

/-- Template restoration, even -> odd: reference template at the
next anchor xor D_B profile (shifted by -1) is the 152 template. -/
theorem restore152 : ∀ c ∈ foot152,
    xor (tplRef152.col c) (decide ((c.1 - 1, c.2) ∈ profB88)) =
      tpl152.col c := by
  decide +kernel

/-- Template restoration, odd -> even (shift -3). -/
theorem restore88 : ∀ c ∈ foot88,
    xor (tplRef88.col c) (decide ((c.1 - 3, c.2) ∈ profB152)) =
      tpl88.col c := by
  decide +kernel

theorem profShift88 : ∀ c ∈ window,
    (c ∈ profA152 ↔ (c.1 - 1, c.2) ∈ profB88) := by
  decide +kernel

theorem profShift152 : ∀ c ∈ window,
    (c ∈ profA88 ↔ (c.1 - 3, c.2) ∈ profB152) := by
  decide +kernel

theorem segDisjoint88 : ∀ c ∈ seg88, c ∉ profB88 := by decide +kernel
theorem segDisjoint152 : ∀ c ∈ seg152, c ∉ profB152 := by decide +kernel

theorem foot88_bounds : ∀ c ∈ foot88,
    -2 ≤ c.1 ∧ c.1 ≤ 3 ∧ -13 ≤ c.2 ∧ c.2 ≤ 0 := by decide +kernel
theorem foot152_bounds : ∀ c ∈ foot152,
    -3 ≤ c.1 ∧ c.1 ≤ 3 ∧ -13 ≤ c.2 ∧ c.2 ≤ 0 := by decide +kernel
theorem footRef88_bounds : ∀ c ∈ footRef88,
    -2 ≤ c.1 ∧ c.1 ≤ 3 ∧ -13 ≤ c.2 ∧ c.2 ≤ 0 := by decide +kernel
theorem footRef152_bounds : ∀ c ∈ footRef152,
    -3 ≤ c.1 ∧ c.1 ≤ 3 ∧ -13 ≤ c.2 ∧ c.2 ≤ 0 := by decide +kernel
theorem profB88_bounds : ∀ c ∈ profB88,
    -2 ≤ c.1 ∧ c.1 ≤ 8 ∧ -13 ≤ c.2 ∧ c.2 ≤ -2 := by decide +kernel
theorem profB152_bounds : ∀ c ∈ profB152,
    -3 ≤ c.1 ∧ c.1 ≤ 8 ∧ -13 ≤ c.2 ∧ c.2 ≤ -2 := by decide +kernel
theorem seg88_bounds : ∀ c ∈ seg88,
    -4 ≤ c.1 ∧ c.1 ≤ 8 ∧ -14 ≤ c.2 ∧ c.2 ≤ 0 := by decide +kernel
theorem seg152_bounds : ∀ c ∈ seg152,
    -4 ≤ c.1 ∧ c.1 ≤ 8 ∧ -14 ≤ c.2 ∧ c.2 ≤ 0 := by decide +kernel

/-! ## Anchor invariants and segment premises -/

/-- Even anchor invariant: branch `s` and reference `t` at
`(ax,-19)` dir 3, branch/ref templates on footprints, diff set
contained in the trace band east of `ax`, D profile `profA88`. -/
structure Inv88 (s t : State) (ax : Int) : Prop where
  hspos : s.pos = (ax, -19)
  htpos : t.pos = (ax, -19)
  hsdir : s.dir = 3
  htdir : t.dir = 3
  hax : ax ≤ -276
  htpl : ∀ c ∈ foot88, s.col (ax + c.1, -19 + c.2) = tpl88.col c
  href : ∀ c ∈ footRef88, t.col (ax + c.1, -19 + c.2) = tplRef88.col c
  hcont : ∀ c, s.col c ≠ t.col c →
    -32 ≤ c.2 ∧ c.2 ≤ -21 ∧ ax ≤ c.1 ∧ c.1 ≤ -264
  hprof : ∀ c, -4 ≤ c.1 - ax → c.1 - ax ≤ 8 →
    -14 ≤ c.2 + 19 → c.2 + 19 ≤ 0 →
    (s.col c ≠ t.col c ↔ (c.1 - ax, c.2 + 19) ∈ profA88)

/-- Odd anchor invariant (dir 0, 152 template, profile profA152). -/
structure Inv152 (s t : State) (ax : Int) : Prop where
  hspos : s.pos = (ax, -19)
  htpos : t.pos = (ax, -19)
  hsdir : s.dir = 0
  htdir : t.dir = 0
  hax : ax ≤ -277
  htpl : ∀ c ∈ foot152, s.col (ax + c.1, -19 + c.2) = tpl152.col c
  href : ∀ c ∈ footRef152, t.col (ax + c.1, -19 + c.2) = tplRef152.col c
  hcont : ∀ c, s.col c ≠ t.col c →
    -32 ≤ c.2 ∧ c.2 ≤ -21 ∧ ax - 1 ≤ c.1 ∧ c.1 ≤ -264
  hprof : ∀ c, -4 ≤ c.1 - ax → c.1 - ax ≤ 8 →
    -14 ≤ c.2 + 19 → c.2 + 19 ≤ 0 →
    (s.col c ≠ t.col c ↔ (c.1 - ax, c.2 + 19) ∈ profA152)

/-- Segment premise, even -> odd: reference segment of length `L`
from B anchor state `tB` ends at the next A anchor `(ax-1,-19)`
dir 0, its band visits are localised to seg88 or x >= -263, and
the reference template holds at the next anchor.  This is the
external Langton19 lap-word content, NOT proved here (D);
finite-backed for 60 laps (class C). -/
structure SegPrem88 (tB : State) (ax : Int) (L : Nat) : Prop where
  endpos : (run tB L).pos = (ax - 1, -19)
  enddir : (run tB L).dir = 0
  loc : ∀ i, i < L → -32 ≤ (run tB i).pos.2 → (run tB i).pos.2 ≤ -21 →
    ((run tB i).pos.1 - ax, (run tB i).pos.2 + 19) ∈ seg88 ∨
      -263 ≤ (run tB i).pos.1
  refnext : ∀ c ∈ footRef152,
    (run tB L).col ((ax - 1) + c.1, -19 + c.2) = tplRef152.col c
  refnextB : ∀ c ∈ foot152,
    (run tB L).col ((ax - 1) + c.1, -19 + c.2) = tplRef152.col c

/-- Segment premise, odd -> even (next anchor ax-3, dir 3). -/
structure SegPrem152 (tB : State) (ax : Int) (L : Nat) : Prop where
  endpos : (run tB L).pos = (ax - 3, -19)
  enddir : (run tB L).dir = 3
  loc : ∀ i, i < L → -32 ≤ (run tB i).pos.2 → (run tB i).pos.2 ≤ -21 →
    ((run tB i).pos.1 - ax, (run tB i).pos.2 + 19) ∈ seg152 ∨
      -263 ≤ (run tB i).pos.1
  refnext : ∀ c ∈ footRef88,
    (run tB L).col ((ax - 3) + c.1, -19 + c.2) = tplRef88.col c
  refnextB : ∀ c ∈ foot88,
    (run tB L).col ((ax - 3) + c.1, -19 + c.2) = tplRef88.col c

/-! ## Generic lap step core -/

theorem bne_eq_true_iff {a b : Bool} : ((a != b) = true ↔ a ≠ b) := by
  cases a <;> cases b <;> simp

theorem bne_eq_decide_of_ne_iff {a b : Bool} {p : Prop} [Decidable p]
    (h : a ≠ b ↔ p) : (a != b) = decide p := by
  cases a <;> cases b <;> simp_all

theorem eq_xor_of_ne_iff' {a b : Bool} {p : Prop} [Decidable p]
    (h : a ≠ b ↔ p) : b = xor a (decide p) := by
  cases a <;> cases b <;> simp_all

/-- Generic one-lap step: part detours (branch `nB` steps, reference
96 steps, both ending at B `(ax,-31)`), D profile/containment at A,
finite table identities, and the segment premise (end pose
`(ax-sh,-19)`, band localisation, reference template next) imply
the next anchor invariant data.  Instantiated as `step88`/`step152`. -/
theorem lap_step_core {s t : State} {ax sh wA wB wNext : Int}
    {dirB dirN nB L : Nat}
    {footB footR footBnext profA profB profAnext seg
      finB finR : List Cell}
    {tplB tplR tplBnext tplRnext : State}
    {rInit bInit bFin rFin : Cell → Bool}
    (hax : ax ≤ -276)
    (htpl : ∀ c ∈ footB, s.col (ax + c.1, -19 + c.2) = tplB.col c)
    (href : ∀ c ∈ footR, t.col (ax + c.1, -19 + c.2) = tplR.col c)
    (hcont : ∀ c, s.col c ≠ t.col c →
      -32 ≤ c.2 ∧ c.2 ≤ -21 ∧ ax + wA ≤ c.1 ∧ c.1 ≤ -264)
    (hprof : ∀ c, -4 ≤ c.1 - ax → c.1 - ax ≤ 8 →
      -14 ≤ c.2 + 19 → c.2 + 19 ≤ 0 →
      (s.col c ≠ t.col c ↔ (c.1 - ax, c.2 + 19) ∈ profA))
    (hrInit : ∀ c, rInit c =
      if c ∈ footR then tplR.col c
      else if c ∈ footB then xor (tplB.col c) (decide (c ∈ profA))
      else false)
    (hbInit : ∀ c, bInit c = xor (rInit c) (decide (c ∈ profA)))
    (hbFin : ∀ c, bFin c =
      if c ∈ footB then decide (c ∈ finB) else bInit c)
    (hrFin : ∀ c, rFin c =
      if c ∈ footR then decide (c ∈ finR) else rInit c)
    (htable : ∀ c ∈ window,
      ((bFin c != rFin c) = true ↔ c ∈ profB) ∧
      (c ∈ footB → bInit c = tplB.col c) ∧
      (c ∈ footR → rInit c = tplR.col c))
    (hrestore : ∀ c ∈ footBnext,
      xor (tplRnext.col c) (decide ((c.1 - sh, c.2) ∈ profB)) =
        tplBnext.col c)
    (hprofShift : ∀ c ∈ window,
      (c ∈ profAnext ↔ (c.1 - sh, c.2) ∈ profB))
    (hsegDisjoint : ∀ c ∈ seg, c ∉ profB)
    (hfootB_bounds : ∀ c ∈ footB,
      wB ≤ c.1 ∧ c.1 ≤ 3 ∧ -13 ≤ c.2 ∧ c.2 ≤ 0)
    (hfootR_bounds : ∀ c ∈ footR,
      wB ≤ c.1 ∧ c.1 ≤ 3 ∧ -13 ≤ c.2 ∧ c.2 ≤ 0)
    (hfootBnext_bounds : ∀ c ∈ footBnext,
      -3 ≤ c.1 ∧ c.1 ≤ 3 ∧ -13 ≤ c.2 ∧ c.2 ≤ 0)
    (hprofB_bounds : ∀ c ∈ profB,
      wB ≤ c.1 ∧ c.1 ≤ 8 ∧ -13 ≤ c.2 ∧ c.2 ≤ -2)
    (hseg_bounds : ∀ c ∈ seg,
      -4 ≤ c.1 ∧ c.1 ≤ 8 ∧ -14 ≤ c.2 ∧ c.2 ≤ 0)
    (hwB : -3 ≤ wB) (hwBA : wB ≤ wA) (hwNext : wB = -sh + wNext)
    (hsh : 1 ≤ sh ∧ sh ≤ 3)
    (hsBpos : (run s nB).pos = (ax, -31))
    (hsBdir : (run s nB).dir = dirB)
    (hsBfin : ∀ c ∈ footB,
      (run s nB).col (ax + c.1, -19 + c.2) = decide (c ∈ finB))
    (hsvis : ∀ i, i < nB → ∃ d ∈ footB,
      (run s i).pos = (ax + d.1, -19 + d.2))
    (htBpos : (run t 96).pos = (ax, -31))
    (htBdir : (run t 96).dir = dirB)
    (htBfin : ∀ c ∈ footR,
      (run t 96).col (ax + c.1, -19 + c.2) = decide (c ∈ finR))
    (htvis : ∀ i, i < 96 → ∃ d ∈ footR,
      (run t i).pos = (ax + d.1, -19 + d.2))
    (hendpos : (run (run t 96) L).pos = (ax - sh, -19))
    (henddir : (run (run t 96) L).dir = dirN)
    (hloc : ∀ i, i < L → -32 ≤ (run (run t 96) i).pos.2 →
      (run (run t 96) i).pos.2 ≤ -21 →
      ((run (run t 96) i).pos.1 - ax,
        (run (run t 96) i).pos.2 + 19) ∈ seg ∨
        -263 ≤ (run (run t 96) i).pos.1)
    (hrefnextB : ∀ c ∈ footBnext,
      (run (run t 96) L).col ((ax - sh) + c.1, -19 + c.2) =
        tplRnext.col c) :
    (run (run s nB) L).pos = (ax - sh, -19) ∧
    (run (run s nB) L).dir = dirN ∧
    (∀ c ∈ footBnext,
      (run (run s nB) L).col ((ax - sh) + c.1, -19 + c.2) =
        tplBnext.col c) ∧
    (∀ c, (run (run s nB) L).col c ≠ (run (run t 96) L).col c →
      -32 ≤ c.2 ∧ c.2 ≤ -21 ∧ (ax - sh) + wNext ≤ c.1 ∧
        c.1 ≤ -264) ∧
    (∀ c, -4 ≤ c.1 - (ax - sh) → c.1 - (ax - sh) ≤ 8 →
      -14 ≤ c.2 + 19 → c.2 + 19 ≤ 0 →
      ((run (run s nB) L).col c ≠ (run (run t 96) L).col c ↔
        (c.1 - (ax - sh), c.2 + 19) ∈ profAnext)) := by
  -- colour unchanged outside the part footprints
  have hs_unchanged : ∀ c, (c.1 - ax, c.2 + 19) ∉ footB →
      (run s nB).col c = s.col c := by
    intro c hc
    apply col_run_eq_of_not_visited
    intro i hi hposi
    obtain ⟨d, hd, hposd⟩ := hsvis i hi
    apply hc
    have e1 : c.1 - ax = d.1 := by
      have := congrArg Prod.fst hposi
      rw [hposd] at this; simp at this; omega
    have e2 : c.2 + 19 = d.2 := by
      have := congrArg Prod.snd hposi
      rw [hposd] at this; simp at this; omega
    have : (c.1 - ax, c.2 + 19) = d := Prod.ext e1 e2
    rw [this]; exact hd
  have ht_unchanged : ∀ c, (c.1 - ax, c.2 + 19) ∉ footR →
      (run t 96).col c = t.col c := by
    intro c hc
    apply col_run_eq_of_not_visited
    intro i hi hposi
    obtain ⟨d, hd, hposd⟩ := htvis i hi
    apply hc
    have e1 : c.1 - ax = d.1 := by
      have := congrArg Prod.fst hposi
      rw [hposd] at this; simp at this; omega
    have e2 : c.2 + 19 = d.2 := by
      have := congrArg Prod.snd hposi
      rw [hposd] at this; simp at this; omega
    have : (c.1 - ax, c.2 + 19) = d := Prod.ext e1 e2
    rw [this]; exact hd
  -- D_B profile on the window
  have hDBprof : ∀ c, -4 ≤ c.1 - ax → c.1 - ax ≤ 8 →
      -14 ≤ c.2 + 19 → c.2 + 19 ≤ 0 →
      ((run s nB).col c ≠ (run t 96).col c ↔
        (c.1 - ax, c.2 + 19) ∈ profB) := by
    intro c h1 h2 h3 h4
    generalize hd : (c.1 - ax, c.2 + 19) = d
    have hd1 : d.1 = c.1 - ax := by rw [← hd]
    have hd2 : d.2 = c.2 + 19 := by rw [← hd]
    have hc : c = (ax + d.1, -19 + d.2) :=
      Prod.ext (by omega) (by omega)
    have hdwin : d ∈ window :=
      window_mem_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨htab, -, -⟩ := htable d hdwin
    have hprofC : (s.col c ≠ t.col c ↔ d ∈ profA) := by
      have h := hprof c h1 h2 h3 h4
      rwa [hd] at h
    have hsB_eq : (run s nB).col c =
        if d ∈ footB then decide (d ∈ finB) else s.col c := by
      by_cases hdB : d ∈ footB
      · rw [if_pos hdB, hc]; exact hsBfin d hdB
      · rw [if_neg hdB]; exact hs_unchanged c (fun h => hdB (hd ▸ h))
    have htB_eq : (run t 96).col c =
        if d ∈ footR then decide (d ∈ finR) else t.col c := by
      by_cases hdR : d ∈ footR
      · rw [if_pos hdR, hc]; exact htBfin d hdR
      · rw [if_neg hdR]; exact ht_unchanged c (fun h => hdR (hd ▸ h))
    have hbne : ((run s nB).col c != (run t 96).col c) =
        (bFin d != rFin d) := by
      rw [hsB_eq, htB_eq, hbFin d, hrFin d, hbInit d, hrInit d]
      by_cases hdB : d ∈ footB <;> by_cases hdR : d ∈ footR
      · simp only [if_pos hdB, if_pos hdR]
      · -- d in footB only: t.col c = xor (tplB.col d) (profA bit)
        simp only [if_pos hdB, if_neg hdR]
        have hs_eq : s.col c = tplB.col d := by
          have := htpl d hdB; rwa [← hc] at this
        have ht_eq : t.col c = xor (tplB.col d) (decide (d ∈ profA)) := by
          rw [← hs_eq]; exact eq_xor_of_ne_iff' hprofC
        rw [ht_eq]
      · -- d in footR only: s.col c = xor (tplR.col d) (profA bit)
        simp only [if_neg hdB, if_pos hdR]
        have ht_eq : t.col c = tplR.col d := by
          have := href d hdR; rwa [← hc] at this
        have hs_eq : s.col c = xor (tplR.col d) (decide (d ∈ profA)) := by
          rw [← ht_eq]; exact bool_xor_of_ne_iff hprofC
        rw [hs_eq]
      · -- neither: difference is the profA bit
        simp only [if_neg hdB, if_neg hdR]
        have h1 : (s.col c != t.col c) = decide (d ∈ profA) :=
          bne_eq_decide_of_ne_iff hprofC
        have h2 : (xor false (decide (d ∈ profA)) != false) =
            decide (d ∈ profA) := by
          cases decide (d ∈ profA) <;> rfl
        rw [h2]; exact h1
    rw [← bne_eq_true_iff, hbne]
    exact htab
  -- D_B containment
  have hDBcont : ∀ c, (run s nB).col c ≠ (run t 96).col c →
      -32 ≤ c.2 ∧ c.2 ≤ -21 ∧ ax + wB ≤ c.1 ∧ c.1 ≤ -264 := by
    intro c hc
    by_cases hwin : -4 ≤ c.1 - ax ∧ c.1 - ax ≤ 8 ∧
        -14 ≤ c.2 + 19 ∧ c.2 + 19 ≤ 0
    · obtain ⟨h1, h2, h3, h4⟩ := hwin
      have hmem : (c.1 - ax, c.2 + 19) ∈ profB :=
        (hDBprof c h1 h2 h3 h4).mp hc
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hprofB_bounds _ hmem
      simp only [] at hb1 hb2 hb3 hb4
      omega
    · -- outside window: outside both footprints, diff = D_A
      have hdB : (c.1 - ax, c.2 + 19) ∉ footB := by
        intro hd
        obtain ⟨hb1, hb2, hb3, hb4⟩ := hfootB_bounds _ hd
        simp only [] at hb1 hb2 hb3 hb4
        apply hwin; omega
      have hdR : (c.1 - ax, c.2 + 19) ∉ footR := by
        intro hd
        obtain ⟨hb1, hb2, hb3, hb4⟩ := hfootR_bounds _ hd
        simp only [] at hb1 hb2 hb3 hb4
        apply hwin; omega
      rw [hs_unchanged c hdB, ht_unchanged c hdR] at hc
      obtain ⟨h1, h2, h3, h4⟩ := hcont c hc
      exact ⟨h1, h2, by omega, h4⟩
  -- segment never visits D_B
  have hnever : ∀ i, i < L →
      ¬ ((run s nB).col (run (run t 96) i).pos ≠
        (run t 96).col (run (run t 96) i).pos) := by
    intro i hi hD
    obtain ⟨h1, h2, h3, h4⟩ := hDBcont _ hD
    rcases hloc i hi h1 h2 with hseg | heast
    · have hb := hseg_bounds _ hseg
      have hmem : ((run (run t 96) i).pos.1 - ax,
          (run (run t 96) i).pos.2 + 19) ∈ profB :=
        (hDBprof _ (by omega) (by omega) (by omega) (by omega)).mp hD
      exact hsegDisjoint _ hseg hmem
    · omega
  -- coupling over the segment
  obtain ⟨hpos', hdir', hagree', hD'⟩ := segment_couple
    (s := run s nB) (t := run t 96)
    (D := fun c => (run s nB).col c ≠ (run t 96).col c)
    (by rw [hsBpos, htBpos]) (by rw [hsBdir, htBdir])
    (fun c hc => by
      cases h1 : (run s nB).col c <;> cases h2 : (run t 96).col c <;>
        simp_all) hnever
  -- diff at next anchor = D_B
  have hdiff_next : ∀ c,
      ((run (run s nB) L).col c ≠ (run (run t 96) L).col c ↔
        (run s nB).col c ≠ (run t 96).col c) := by
    intro c
    cases hs : (run s nB).col c <;> cases ht : (run t 96).col c
    · have e := hagree' c (by simp [hs, ht])
      simp [e]
    · obtain ⟨e1, e2⟩ := hD' c (by simp [hs, ht])
      rw [e1, e2, hs, ht]
    · obtain ⟨e1, e2⟩ := hD' c (by simp [hs, ht])
      rw [e1, e2, hs, ht]
    · have e := hagree' c (by simp [hs, ht])
      simp [e]
  refine ⟨by rw [hpos', hendpos], by rw [hdir', henddir], ?_, ?_, ?_⟩
  · -- branch template restoration
    intro c hc
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hfootBnext_bounds c hc
    generalize he : ((ax - sh) + c.1, -19 + c.2) = e
    have he1 : e.1 = (ax - sh) + c.1 := by rw [← he]
    have he2 : e.2 = -19 + c.2 := by rw [← he]
    have hd_eq : (e.1 - ax, e.2 + 19) = (c.1 - sh, c.2) :=
      Prod.ext (by omega) (by omega)
    have hD_iff : ((run s nB).col e ≠ (run t 96).col e ↔
        (c.1 - sh, c.2) ∈ profB) := by
      by_cases hwin : -4 ≤ e.1 - ax ∧ e.1 - ax ≤ 8 ∧
          -14 ≤ e.2 + 19 ∧ e.2 + 19 ≤ 0
      · obtain ⟨g1, g2, g3, g4⟩ := hwin
        rw [← hd_eq]
        exact hDBprof e g1 g2 g3 g4
      · have hnotD : ¬ ((run s nB).col e ≠ (run t 96).col e) := by
          intro hD
          obtain ⟨g1, g2, g3, g4⟩ := hDBcont e hD
          apply hwin
          omega
        have hnotmem : (c.1 - sh, c.2) ∉ profB := by
          intro hmem
          obtain ⟨g1, g2, g3, g4⟩ := hprofB_bounds _ hmem
          apply hwin
          omega
        simp [hnotD, hnotmem]
    have hs_eq : (run (run s nB) L).col e =
        xor ((run (run t 96) L).col e) (decide ((c.1 - sh, c.2) ∈ profB)) := by
      apply bool_xor_of_ne_iff
      rw [hdiff_next e]
      exact hD_iff
    show (run (run s nB) L).col e = tplBnext.col c
    rw [hs_eq]
    have ht_eq : (run (run t 96) L).col e = tplRnext.col c := by
      rw [← he]; exact hrefnextB c hc
    rw [ht_eq]
    exact hrestore c hc
  · -- containment next
    intro c hc
    obtain ⟨h1, h2, h3, h4⟩ := hDBcont c ((hdiff_next c).mp hc)
    exact ⟨h1, h2, by omega, h4⟩
  · -- profile next
    intro c h1 h2 h3 h4
    generalize hd' : (c.1 - (ax - sh), c.2 + 19) = d'
    have hd'1 : d'.1 = c.1 - (ax - sh) := by rw [← hd']
    have hd'2 : d'.2 = c.2 + 19 := by rw [← hd']
    have hd'win : d' ∈ window :=
      window_mem_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
    have hshift := hprofShift d' hd'win
    have hd_eq : (d'.1 - sh, d'.2) = (c.1 - ax, c.2 + 19) :=
      Prod.ext (by omega) (by omega)
    rw [hd_eq] at hshift
    rw [hdiff_next c]
    by_cases hwin : -4 ≤ c.1 - ax ∧ c.1 - ax ≤ 8 ∧
        -14 ≤ c.2 + 19 ∧ c.2 + 19 ≤ 0
    · obtain ⟨g1, g2, g3, g4⟩ := hwin
      rw [hDBprof c g1 g2 g3 g4]
      exact hshift.symm
    · have hnotD : ¬ ((run s nB).col c ≠ (run t 96).col c) := by
        intro hD
        obtain ⟨g1, g2, g3, g4⟩ := hDBcont c hD
        apply hwin; omega
      have hnotmem : (c.1 - ax, c.2 + 19) ∉ profB := by
        intro hmem
        obtain ⟨g1, g2, g3, g4⟩ := hprofB_bounds _ hmem
        simp only [] at g1 g2 g3 g4
        apply hwin; omega
      simp [hnotD, hnotmem, hshift]

/-! ## One lap step wrappers -/

set_option maxRecDepth 100000 in
theorem step88 {s t : State} {ax : Int} {L : Nat}
    (h : Inv88 s t ax) (hseg : SegPrem88 (run t 96) ax L) :
    Inv152 (run (run s 88) L) (run (run t 96) L) (ax - 1) := by
  obtain ⟨hspos, htpos, hsdir, htdir, hax, htpl, href, hcont, hprof⟩ := h
  obtain ⟨hendpos, henddir, hloc, hrefnext, hrefnextB⟩ := hseg
  obtain ⟨hsBpos0, hsBdir, hsBfin0⟩ := detour88 s (ax, -19) hspos hsdir htpl
  obtain ⟨htBpos0, htBdir, htBfin0⟩ :=
    detourRef88 t (ax, -19) htpos htdir href
  have hsBpos : (run s 88).pos = (ax, -31) := hsBpos0
  have htBpos : (run t 96).pos = (ax, -31) := htBpos0
  have hsBfin : ∀ c ∈ foot88,
      (run s 88).col (ax + c.1, -19 + c.2) = decide (c ∈ finBlacks88) :=
    hsBfin0
  have htBfin : ∀ c ∈ footRef88,
      (run t 96).col (ax + c.1, -19 + c.2) = decide (c ∈ finRef88) :=
    htBfin0
  have hsvis : ∀ i, i < 88 → ∃ d ∈ foot88,
      (run s i).pos = (ax + d.1, -19 + d.2) := by
    intro i hi
    refine ⟨(run tpl88 i).pos, tpl88_visited_subset i hi, ?_⟩
    exact visited_transfer rfl tpl88_visited_subset s (ax, -19)
      hspos hsdir htpl i (by omega)
  have htvis : ∀ i, i < 96 → ∃ d ∈ footRef88,
      (run t i).pos = (ax + d.1, -19 + d.2) := by
    intro i hi
    refine ⟨(run tplRef88 i).pos, tplRef88_visited_subset i hi, ?_⟩
    exact visited_transfer rfl tplRef88_visited_subset t (ax, -19)
      htpos htdir href i (by omega)
  obtain ⟨hpos', hdir', htpl', hcont', hprof'⟩ := lap_step_core
    (s := s) (t := t) (ax := ax) (L := L)
    (sh := 1) (wA := 0) (wB := -2) (wNext := -1)
    (dirB := 3) (dirN := 0) (nB := 88)
    (footB := foot88) (footR := footRef88) (footBnext := foot152)
    (profA := profA88) (profB := profB88)
    (profAnext := profA152) (seg := seg88) (finB := finBlacks88)
    (finR := finRef88) (tplB := tpl88) (tplR := tplRef88)
    (tplBnext := tpl152) (tplRnext := tplRef152)
    (rInit := rInit88) (bInit := bInit88) (bFin := bFin88)
    (rFin := rFin88)
    hax htpl href
    (fun c hc => by obtain ⟨a, b, cc, d⟩ := hcont c hc
                    exact ⟨a, b, by omega, d⟩)
    hprof
    (fun c => rfl) (fun c => rfl) (fun c => rfl) (fun c => rfl)
    table88 restore152 profShift88 segDisjoint88
    foot88_bounds footRef88_bounds foot152_bounds profB88_bounds
    seg88_bounds (by omega) (by omega) (by omega) (by omega)
    hsBpos hsBdir hsBfin hsvis htBpos htBdir htBfin htvis
    hendpos henddir hloc hrefnextB
  exact ⟨hpos', hendpos, hdir', henddir, by omega, htpl', hrefnext,
    fun c hc => by obtain ⟨a, b, cc, d⟩ := hcont' c hc
                   exact ⟨a, b, by omega, d⟩, hprof'⟩

set_option maxRecDepth 100000 in
theorem step152 {s t : State} {ax : Int} {L : Nat}
    (h : Inv152 s t ax) (hseg : SegPrem152 (run t 96) ax L) :
    Inv88 (run (run s 152) L) (run (run t 96) L) (ax - 3) := by
  obtain ⟨hspos, htpos, hsdir, htdir, hax, htpl, href, hcont, hprof⟩ := h
  obtain ⟨hendpos, henddir, hloc, hrefnext, hrefnextB⟩ := hseg
  have hdx3 : s.col (ax + 3, -19 - 11) = false ∧
      s.col (ax + 3, -19 - 10) = false ∧
      s.col (ax + 3, -19 - 5) = false ∧
      s.col (ax + 3, -19 - 4) = false := by
    obtain ⟨w1, w2, w3, w4⟩ := tpl152_dx3_white
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := htpl (3, -11) (by decide); rw [w1] at this; exact this
    · have := htpl (3, -10) (by decide); rw [w2] at this; exact this
    · have := htpl (3, -5) (by decide); rw [w3] at this; exact this
    · have := htpl (3, -4) (by decide); rw [w4] at this; exact this
  obtain ⟨hsBpos0, hsBdir, hsBfin0⟩ := detour152 s (ax, -19) hspos hsdir
    (fun c hc _ => htpl c hc) hdx3
  obtain ⟨htBpos0, htBdir, htBfin0⟩ :=
    detourRef152 t (ax, -19) htpos htdir href
  have hsBpos : (run s 152).pos = (ax, -31) := hsBpos0
  have htBpos : (run t 96).pos = (ax, -31) := htBpos0
  have hsBfin : ∀ c ∈ foot152,
      (run s 152).col (ax + c.1, -19 + c.2) =
        decide (c ∈ finBlacks152) := hsBfin0
  have htBfin : ∀ c ∈ footRef152,
      (run t 96).col (ax + c.1, -19 + c.2) = decide (c ∈ finRef152) :=
    htBfin0
  have hsvis : ∀ i, i < 152 → ∃ d ∈ foot152,
      (run s i).pos = (ax + d.1, -19 + d.2) := by
    intro i hi
    refine ⟨(run tpl152 i).pos, tpl152_visited_subset i hi, ?_⟩
    exact visited_transfer rfl tpl152_visited_subset s (ax, -19)
      hspos hsdir htpl i (by omega)
  have htvis : ∀ i, i < 96 → ∃ d ∈ footRef152,
      (run t i).pos = (ax + d.1, -19 + d.2) := by
    intro i hi
    refine ⟨(run tplRef152 i).pos, tplRef152_visited_subset i hi, ?_⟩
    exact visited_transfer rfl tplRef152_visited_subset t (ax, -19)
      htpos htdir href i (by omega)
  obtain ⟨hpos', hdir', htpl', hcont', hprof'⟩ := lap_step_core
    (s := s) (t := t) (ax := ax) (L := L)
    (sh := 3) (wA := -1) (wB := -3) (wNext := 0)
    (dirB := 0) (dirN := 3) (nB := 152)
    (footB := foot152) (footR := footRef152) (footBnext := foot88)
    (profA := profA152) (profB := profB152)
    (profAnext := profA88) (seg := seg152) (finB := finBlacks152)
    (finR := finRef152) (tplB := tpl152) (tplR := tplRef152)
    (tplBnext := tpl88) (tplRnext := tplRef88)
    (rInit := rInit152) (bInit := bInit152) (bFin := bFin152)
    (rFin := rFin152)
    (by omega) htpl href
    (fun c hc => by obtain ⟨a, b, cc, d⟩ := hcont c hc
                    exact ⟨a, b, by omega, d⟩)
    hprof
    (fun c => rfl) (fun c => rfl) (fun c => rfl) (fun c => rfl)
    table152 restore88 profShift152 segDisjoint152
    foot152_bounds footRef152_bounds
    (fun c hc => by obtain ⟨a, b, cc, d⟩ := foot88_bounds c hc
                    exact ⟨by omega, b, cc, d⟩)
    profB152_bounds
    seg152_bounds (by omega) (by omega) (by omega) (by omega)
    hsBpos hsBdir hsBfin hsvis htBpos htBdir htBfin htvis
    hendpos henddir hloc hrefnextB
  exact ⟨hpos', hendpos, hdir', henddir, by omega, htpl', hrefnext,
    fun c hc => by obtain ⟨a, b, cc, d⟩ := hcont' c hc
                   exact ⟨a, b, by omega, d⟩, hprof'⟩

/-! ## Conditional two-step induction -/

/-- Conditional copy-type permanence: given the even anchor
invariant at `ax0`, the state recurrences, and the segment
premises at every lap, the invariant holds at every even and odd
anchor (anchors moving west by 4 per two laps).  The segment
premises and the initial invariant are the remaining D items;
see the file header. -/
theorem copy_cycle_conditional {S T : Nat → State}
    {L88 L152 : Nat → Nat} {ax0 : Int}
    (h0 : Inv88 (S 0) (T 0) ax0)
    (hS : ∀ j, S (j + 1) =
      run (run (run (run (S j) 88) (L88 j)) 152) (L152 j))
    (hT : ∀ j, T (j + 1) =
      run (run (run (run (T j) 96) (L88 j)) 96) (L152 j))
    (hseg88 : ∀ j, Inv88 (S j) (T j) (ax0 - 4 * (j : Int)) →
      SegPrem88 (run (T j) 96) (ax0 - 4 * (j : Int)) (L88 j))
    (hseg152 : ∀ j,
      Inv152 (run (run (S j) 88) (L88 j))
        (run (run (T j) 96) (L88 j)) (ax0 - 4 * (j : Int) - 1) →
      SegPrem152 (run (run (run (T j) 96) (L88 j)) 96)
        (ax0 - 4 * (j : Int) - 1) (L152 j)) :
    ∀ j, Inv88 (S j) (T j) (ax0 - 4 * (j : Int)) ∧
      Inv152 (run (run (S j) 88) (L88 j))
        (run (run (T j) 96) (L88 j)) (ax0 - 4 * (j : Int) - 1) := by
  intro j
  induction j with
  | zero =>
    have h0' : Inv88 (S 0) (T 0) (ax0 - 4 * ((0 : Nat) : Int)) := by
      simpa using h0
    exact ⟨h0', step88 h0' (hseg88 0 h0')⟩
  | succ j ih =>
    obtain ⟨hEven, hOdd⟩ := ih
    have hNext : Inv88 (S (j + 1)) (T (j + 1))
        (ax0 - 4 * ((j + 1 : Nat) : Int)) := by
      have hstep := step152 hOdd (hseg152 j hOdd)
      rw [hS j, hT j]
      have heq : ax0 - 4 * ((j + 1 : Nat) : Int) =
          (ax0 - 4 * (j : Int) - 1) - 3 := by
        omega
      rw [heq]
      exact hstep
    exact ⟨hNext, step88 hNext (hseg88 (j + 1) hNext)⟩

#print axioms segment_couple
#print axioms tplRef88_end
#print axioms tplRef152_end
#print axioms detourRef88
#print axioms detourRef152
#print axioms table88
#print axioms table152
#print axioms restore152
#print axioms restore88
#print axioms lap_step_core
#print axioms step88
#print axioms step152
#print axioms copy_cycle_conditional
end V210CopySegment
