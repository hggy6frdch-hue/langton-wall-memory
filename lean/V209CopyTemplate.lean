import V208CopyJoint

/-! v209: copy-type finite detour templates 88/152 (2026-12-25).

Mechanism: Aether-254's copy-type joint; 19-black spiral:
blueprint202609 (attribution required).  Data extracted by
wall-memory/v209_copy_template.py from the branch simulation
(flip at t=1.2M): the first 12 steady west-wall parts
(6 x 88-step, 6 x 152-step) all share, per parity, the same
footprint, initial footprint colours, read sequence, end pose and
final footprint colours (finite class C; see search-v209-copy.md).

This file discharges the FINITE part of the `copy_cycle` transition
hypotheses of V208CopyJoint: the 88- and 152-step detours themselves.
`tpl88`/`tpl152` are canonical template states (anchor-relative pose
(0,0), dir 3 resp. 0, black exactly on the extracted initial-black
footprint cells).  By `decide +kernel`:
  * each template run ends at relative (0,-12) with its start dir;
  * every visited cell lies in the stated footprint list, and every
    footprint cell is visited;
  * the final black cells inside the footprint are the stated lists;
  * footprint88 has dx <= 2; footprint152 has dx <= 3 and its dx = 3
    cells are exactly (3,-11), (3,-10), (3,-5), (3,-4), all initially
    white in the template (matching the simulation, class C).
`detour88`/`detour152` transfer this to ANY state `s` at anchor `v`
whose board agrees with the template on the footprint (for 152:
agreement on the dx <= 2 footprint cells plus the four explicit
dx = 3 white cells), regardless of the board outside the footprint
(in particular regardless of the accumulated trace east of dx = 3).
Note the template board does NOT match the real board on the whole
dx <= 2 window outside the footprint; footprint agreement is the
correct, weaker hypothesis, via V208 `run_agree_on_visited`.

NOT proved here (D): that the real trajectory reaches an anchor
satisfying the template hypothesis at every lap.  That still needs
the reference-lap segment (B anchor to next A anchor, external
Langton19 lap theorem, already-approved scope), template restoration
along that segment, and trace never-revisit.  No unconditional
copy-type permanence, minimality, world-first, priority or
complete-originality claim.  No incomplete proofs, no native evaluation. -/
namespace V209CopyTemplate
open V69TrackA V208CopyJoint

/-- 88-step part footprint (45 cells, dx in [-2,2], dy in [-13,0]). -/
def foot88 : List Cell := [(-2, -10), (-2, -9), (-2, -4), (-2, -3), (-1, -10), (-1, -9), (-1, -8), (-1, -7), (-1, -6), (-1, -4), (-1, -3), (-1, -2), (-1, -1), (-1, 0), (0, -13), (0, -12), (0, -11), (0, -10), (0, -9), (0, -8), (0, -7), (0, -6), (0, -5), (0, -4), (0, -3), (0, -2), (0, -1), (0, 0), (1, -13), (1, -12), (1, -11), (1, -10), (1, -9), (1, -8), (1, -7), (1, -6), (1, -5), (1, -4), (1, -3), (1, -2), (1, -1), (2, -8), (2, -7), (2, -2), (2, -1)]

/-- Initial black cells of the 88 template (21 cells). -/
def blacks88 : List Cell := [(0, -13), (0, -12), (0, -11), (0, -8), (0, -7), (0, -6), (0, -5), (0, -2), (0, 0), (1, -13), (1, -10), (1, -9), (1, -8), (1, -7), (1, -4), (1, -3), (1, -2), (2, -8), (2, -7), (2, -2), (2, -1)]

/-- Final black cells inside foot88 after 88 steps (21 cells). -/
def finBlacks88 : List Cell := [(-2, -10), (-2, -9), (-2, -4), (-2, -3), (-1, -9), (-1, -8), (-1, -7), (-1, -6), (-1, -3), (-1, -2), (-1, -1), (-1, 0), (0, -12), (0, -9), (0, -6), (0, -3), (0, 0), (1, -12), (1, -11), (1, -6), (1, -5)]

/-- 152-step part footprint (70 cells, dx in [-3,3], dy in [-13,0]). -/
def foot152 : List Cell := [(-3, -12), (-3, -11), (-3, -8), (-3, -7), (-3, -6), (-3, -5), (-3, -2), (-3, -1), (-2, -13), (-2, -12), (-2, -11), (-2, -10), (-2, -9), (-2, -8), (-2, -7), (-2, -6), (-2, -5), (-2, -4), (-2, -3), (-2, -2), (-2, -1), (-1, -13), (-1, -12), (-1, -11), (-1, -10), (-1, -9), (-1, -8), (-1, -7), (-1, -6), (-1, -5), (-1, -4), (-1, -3), (-1, -2), (-1, -1), (-1, 0), (0, -13), (0, -12), (0, -11), (0, -10), (0, -9), (0, -8), (0, -7), (0, -6), (0, -5), (0, -4), (0, -3), (0, -2), (0, 0), (1, -13), (1, -12), (1, -11), (1, -10), (1, -9), (1, -8), (1, -7), (1, -6), (1, -5), (1, -4), (1, -3), (1, -2), (2, -11), (2, -10), (2, -9), (2, -5), (2, -4), (2, -3), (3, -11), (3, -10), (3, -5), (3, -4)]

/-- Initial black cells of the 152 template (21 cells, all dx <= 2). -/
def blacks152 : List Cell := [(-2, -1), (-1, -10), (-1, -9), (-1, -4), (-1, -3), (-1, 0), (0, -13), (0, -12), (0, -9), (0, -8), (0, -7), (0, -6), (0, -3), (0, -2), (0, 0), (1, -12), (1, -9), (1, -6), (1, -3), (2, -11), (2, -5)]

/-- Final black cells inside foot152 after 152 steps (53 cells). -/
def finBlacks152 : List Cell := [(-3, -12), (-3, -11), (-3, -8), (-3, -7), (-3, -6), (-3, -5), (-3, -2), (-3, -1), (-2, -13), (-2, -10), (-2, -9), (-2, -8), (-2, -7), (-2, -4), (-2, -3), (-2, -2), (-2, -1), (-1, -12), (-1, -8), (-1, -7), (-1, -2), (-1, -1), (0, -13), (0, -12), (0, -11), (0, -10), (0, -8), (0, -7), (0, -5), (0, -4), (0, -2), (1, -13), (1, -12), (1, -11), (1, -10), (1, -9), (1, -8), (1, -7), (1, -6), (1, -5), (1, -4), (1, -3), (1, -2), (2, -11), (2, -10), (2, -9), (2, -5), (2, -4), (2, -3), (3, -11), (3, -10), (3, -5), (3, -4)]

/-- The four dx = 3 footprint cells of the 152 part. -/
def dx3Cells : List Cell := [(3, -11), (3, -10), (3, -5), (3, -4)]

/-- Canonical 88 template state: pose (0,0), dir 3 (west). -/
def tpl88 : State := ⟨(0, 0), 3, fun c => decide (c ∈ blacks88)⟩

/-- Canonical 152 template state: pose (0,0), dir 0 (north). -/
def tpl152 : State := ⟨(0, 0), 0, fun c => decide (c ∈ blacks152)⟩

set_option maxRecDepth 100000 in
theorem tpl88_end :
    (run tpl88 88).pos = (0, -12) ∧ (run tpl88 88).dir = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tpl152_end :
    (run tpl152 152).pos = (0, -12) ∧ (run tpl152 152).dir = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tpl88_visited_subset :
    ∀ i, i < 88 → (run tpl88 i).pos ∈ foot88 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tpl152_visited_subset :
    ∀ i, i < 152 → (run tpl152 i).pos ∈ foot152 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem foot88_visited :
    ∀ c ∈ foot88, ∃ i, i < 88 ∧ (run tpl88 i).pos = c := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem foot152_visited :
    ∀ c ∈ foot152, ∃ i, i < 152 ∧ (run tpl152 i).pos = c := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tpl88_fin :
    foot88.filter (fun c => (run tpl88 88).col c) = finBlacks88 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tpl152_fin :
    foot152.filter (fun c => (run tpl152 152).col c) = finBlacks152 := by
  decide +kernel

theorem foot88_dx_le : ∀ c ∈ foot88, c.1 ≤ 2 := by decide +kernel

theorem foot152_dx_le :
    ∀ c ∈ foot152, c.1 ≤ 3 ∧ (c.1 = 3 → c ∈ dx3Cells) := by
  decide +kernel

/-- The four dx = 3 cells are initially white in the 152 template. -/
theorem tpl152_dx3_white :
    tpl152.col (3, -11) = false ∧ tpl152.col (3, -10) = false ∧
    tpl152.col (3, -5) = false ∧ tpl152.col (3, -4) = false := by
  decide +kernel

/-- Generic transfer: footprint agreement with a template at anchor
`v` reproduces the detour end pose and final footprint colours,
whatever the board outside the footprint. -/
theorem detour_transfer {tpl : State} {n : Nat} {foot : List Cell}
    {endPos : Cell} {endDir : Nat}
    (htplpos : tpl.pos = (0, 0))
    (hvis : ∀ i, i < n → (run tpl i).pos ∈ foot)
    (hfoot : ∀ c ∈ foot, ∃ i, i < n ∧ (run tpl i).pos = c)
    (hend : (run tpl n).pos = endPos ∧ (run tpl n).dir = endDir)
    (s : State) (v : Cell)
    (hpos : s.pos = v) (hdir : s.dir = tpl.dir)
    (hagree : ∀ c ∈ foot,
      s.col (v.1 + c.1, v.2 + c.2) = tpl.col c) :
    (run s n).pos = (v.1 + endPos.1, v.2 + endPos.2) ∧
    (run s n).dir = endDir ∧
    ∀ c ∈ foot,
      (run s n).col (v.1 + c.1, v.2 + c.2) = (run tpl n).col c := by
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
  have hdir' : (shiftState v tpl).dir = s.dir := hdir.symm
  obtain ⟨hp, hd, hcol⟩ :=
    run_agree_on_visited hpos' hdir' hagree' n (Nat.le_refl n)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hp, hshift_pos n, hend.1]
  · rw [← hd, run_shift]
    show (shiftState v (run tpl n)).dir = endDir
    exact hend.2
  · intro c hc
    obtain ⟨i, hi, hci⟩ := hfoot c hc
    have h := hcol (v.1 + c.1, v.2 + c.2)
      ⟨i, hi, by rw [hshift_pos i, ← hci]⟩
    show (run s n).col (v.1 + c.1, v.2 + c.2) = (run tpl n).col c
    rw [← h]
    show (run (shiftState v tpl) n).col (v.1 + c.1, v.2 + c.2) = _
    rw [run_shift]
    show (run tpl n).col ((v.1 + c.1) - v.1, (v.2 + c.2) - v.2) = _
    rw [show (v.1 + c.1) - v.1 = c.1 by omega,
      show (v.2 + c.2) - v.2 = c.2 by omega]

/-- Final-colour form of a filter certificate. -/
theorem fin_colour {tpl : State} {n : Nat} {foot fin : List Cell}
    (hfin : foot.filter (fun c => (run tpl n).col c) = fin)
    {c : Cell} (hc : c ∈ foot) :
    (run tpl n).col c = decide (c ∈ fin) := by
  cases hcol : (run tpl n).col c with
  | true =>
      have hmem : c ∈ foot.filter (fun c => (run tpl n).col c) := by
        rw [List.mem_filter]
        exact ⟨hc, hcol⟩
      rw [hfin] at hmem
      simp [hmem]
  | false =>
      have hnmem : c ∉ fin := by
        intro hmem
        rw [← hfin, List.mem_filter] at hmem
        rw [hcol] at hmem
        exact Bool.false_ne_true hmem.2
      simp [hnmem]

/-- 88-step detour discharge: any state at anchor `v` with dir 3
agreeing with `tpl88` on foot88 (all dx <= 2) ends 88 steps later at
`(v.1, v.2 - 12)` with dir 3 and the stated final footprint colours,
regardless of the board outside foot88. -/
theorem detour88 (s : State) (v : Cell)
    (hpos : s.pos = v) (hdir : s.dir = 3)
    (hagree : ∀ c ∈ foot88,
      s.col (v.1 + c.1, v.2 + c.2) = tpl88.col c) :
    (run s 88).pos = (v.1, v.2 - 12) ∧ (run s 88).dir = 3 ∧
    ∀ c ∈ foot88,
      (run s 88).col (v.1 + c.1, v.2 + c.2) =
        decide (c ∈ finBlacks88) := by
  obtain ⟨hp, hd, hcol⟩ := detour_transfer rfl tpl88_visited_subset
    foot88_visited tpl88_end s v hpos hdir hagree
  refine ⟨?_, hd, fun c hc => ?_⟩
  · rw [hp]
    exact Prod.ext (by simp only []; omega) (by simp only []; omega)
  · rw [hcol c hc, fin_colour tpl88_fin hc]

/-- 152-step detour discharge: any state at anchor `v` with dir 0
agreeing with `tpl152` on the dx <= 2 footprint cells and white on
the four dx = 3 cells `(v.1+3, v.2-11)`, `(v.1+3, v.2-10)`,
`(v.1+3, v.2-5)`, `(v.1+3, v.2-4)` ends 152 steps later at
`(v.1, v.2 - 12)` with dir 0 and the stated final footprint colours,
regardless of the board outside foot152 (trace included). -/
theorem detour152 (s : State) (v : Cell)
    (hpos : s.pos = v) (hdir : s.dir = 0)
    (hagree_le : ∀ c ∈ foot152, c.1 ≤ 2 →
      s.col (v.1 + c.1, v.2 + c.2) = tpl152.col c)
    (hdx3 : s.col (v.1 + 3, v.2 - 11) = false ∧
      s.col (v.1 + 3, v.2 - 10) = false ∧
      s.col (v.1 + 3, v.2 - 5) = false ∧
      s.col (v.1 + 3, v.2 - 4) = false) :
    (run s 152).pos = (v.1, v.2 - 12) ∧ (run s 152).dir = 0 ∧
    ∀ c ∈ foot152,
      (run s 152).col (v.1 + c.1, v.2 + c.2) =
        decide (c ∈ finBlacks152) := by
  have hagree : ∀ c ∈ foot152,
      s.col (v.1 + c.1, v.2 + c.2) = tpl152.col c := by
    intro c hc
    by_cases hle : c.1 ≤ 2
    · exact hagree_le c hc hle
    · obtain ⟨hdx, hmem⟩ := foot152_dx_le c hc
      have hc3 : c.1 = 3 := by omega
      have hcand := hmem hc3
      simp only [dx3Cells, List.mem_cons, List.not_mem_nil,
        or_false] at hcand
      obtain ⟨hw1, hw2, hw3, hw4⟩ := tpl152_dx3_white
      rcases hcand with rfl | rfl | rfl | rfl
      · show s.col (v.1 + 3, v.2 + -11) = tpl152.col (3, -11)
        rw [show v.2 + -11 = v.2 - 11 by omega, hdx3.1, hw1]
      · show s.col (v.1 + 3, v.2 + -10) = tpl152.col (3, -10)
        rw [show v.2 + -10 = v.2 - 10 by omega, hdx3.2.1, hw2]
      · show s.col (v.1 + 3, v.2 + -5) = tpl152.col (3, -5)
        rw [show v.2 + -5 = v.2 - 5 by omega, hdx3.2.2.1, hw3]
      · show s.col (v.1 + 3, v.2 + -4) = tpl152.col (3, -4)
        rw [show v.2 + -4 = v.2 - 4 by omega, hdx3.2.2.2, hw4]
  obtain ⟨hp, hd, hcol⟩ := detour_transfer rfl tpl152_visited_subset
    foot152_visited tpl152_end s v hpos hdir hagree
  refine ⟨?_, hd, fun c hc => ?_⟩
  · rw [hp]
    exact Prod.ext (by simp only []; omega) (by simp only []; omega)
  · rw [hcol c hc, fin_colour tpl152_fin hc]

#print axioms tpl88_end
#print axioms tpl152_end
#print axioms tpl88_visited_subset
#print axioms tpl152_visited_subset
#print axioms foot88_visited
#print axioms foot152_visited
#print axioms tpl88_fin
#print axioms tpl152_fin
#print axioms foot88_dx_le
#print axioms foot152_dx_le
#print axioms tpl152_dx3_white
#print axioms detour_transfer
#print axioms detour88
#print axioms detour152
end V209CopyTemplate
