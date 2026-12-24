import Langton19
import V198Coupling

/-! v199: bridge to external Langton19.lean.

External file: blueprint202609/langton-ant-19, commit
8d2e5c2e6e04a393f20b7f6263adb4562519f7ce, MIT License,
Copyright (c) 2026 offroad-ant (adapted from Langton97.lean).
19-square start due to blueprint202609; wall-memory joint
mechanism due to Aether-254.  This file imports that external
proof (user-approved) and discharges the partner/coverage
premises of V198Coupling.pattern_permanent_of_external,
giving unconditional (external-theorem-dependent, annotated)
permanence of the 16 written patterns.
No sorry/admit/native_decide. -/
set_option maxRecDepth 1000000
namespace V199WallBridge
open V69TrackA V196WallLap V197WallLap V198Coupling

/-- Lap-visit predicate from the external proof. -/
def Vis (m : Nat) (a c : Int) : Prop := Langton.T m a c ≠ []

theorem fx_eq : ∀ a, Langton.fx a = fx a := fun a => rfl
theorem fy_eq : ∀ c, Langton.fy c = fy c := fun c => rfl

theorem partner : ∀ m a c, Vis (m + 1) a c ↔ Vis m (fx a) (fy c) := by
  intro m a c
  unfold Vis
  rw [Langton.partner, fx_eq, fy_eq]

/-! ## Lap lengths and lap start times -/

theorem lapW_length_succ (m : Nat) :
    (Langton.lapW (m + 1)).length = (Langton.lapW m).length + 512 := by
  have hgen : ∀ l : List Langton.Seg,
      (l.flatMap (Langton.segW (m + 1))).length =
        (l.flatMap (Langton.segW m)).length + 32 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons g l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hg : (Langton.segW (m + 1) g).length =
          (Langton.segW m g).length + 32 := by
        simp [Langton.segW, Langton.reps_length]
        omega
      omega
  have h := hgen Langton.segs
  have hlen : Langton.segs.length = 16 := by decide
  unfold Langton.lapW
  omega

theorem lapW_length (m : Nat) :
    (Langton.lapW m).length = 4744 + 512 * m := by
  induction m with
  | zero => decide +kernel
  | succ m ih => rw [lapW_length_succ, ih]; omega

theorem tm_eq (m : Nat) :
    Langton.tm m = 18745 + 4488 * m + 256 * m * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show Langton.tm m + (Langton.lapW m).length = _
    rw [ih, lapW_length]
    have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
      rw [Nat.succ_mul, Nat.mul_succ]; omega
    have h1 : 256 * (m + 1) * (m + 1) = 256 * (m * m) + 512 * m + 256 := by
      rw [Nat.mul_assoc, hsq]; omega
    have h2 : 256 * m * m = 256 * (m * m) := by rw [Nat.mul_assoc]
    omega

theorem tm12 : Langton.tm 12 = 109465 := by rw [tm_eq]
theorem tm13 : Langton.tm 13 = 120353 := by rw [tm_eq]

/-! ## Correspondence between the two state definitions -/

def dirOf (dx dy : Int) : Nat :=
  if dx = 0 ∧ dy = 1 then 0
  else if dx = 1 ∧ dy = 0 then 1
  else if dx = 0 ∧ dy = -1 then 2
  else 3

/-- External state `s` corresponds to own state `t` shifted by
(+4,+5): site coordinates = external coordinates + (4,5). -/
structure RelExt (s : Langton.State) (t : State) : Prop where
  pos : t.pos = (s.x + 4, s.y + 5)
  dir : t.dir = dirOf s.dx s.dy
  col : ∀ c, t.col c = s.black (c.1 - 4) (c.2 - 5)
  unit : (s.dx = 0 ∧ s.dy = 1) ∨ (s.dx = 1 ∧ s.dy = 0) ∨
    (s.dx = 0 ∧ s.dy = -1) ∨ (s.dx = -1 ∧ s.dy = 0)

theorem relExt_step {s : Langton.State} {t : State} (h : RelExt s t) :
    RelExt (Langton.step s) (step t) := by
  obtain ⟨hpos, hdir, hcol, hunit⟩ := h
  have hb : t.col t.pos = s.black s.x s.y := by
    rw [hcol, hpos]; simp
  have hb' : t.col (s.x + 4, s.y + 5) = s.black s.x s.y := by
    rw [← hpos]; exact hb
  rcases hunit with ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩ <;>
    · refine ⟨?_, ?_, ?_, ?_⟩
      · show (step t).pos = _
        cases hb2 : s.black s.x s.y <;>
          simp [step, Langton.step, hpos, hdir, hb', hb2, hdx, hdy, dirOf,
            turnDir, moveCell, Prod.ext_iff] <;> omega
      · show (step t).dir = _
        cases hb2 : s.black s.x s.y <;>
          simp [step, Langton.step, hdir, hb, hb2, hdx, hdy, dirOf, turnDir]
      · intro c
        show (step t).col c = _
        by_cases hc : c = t.pos
        · subst hc
          simp [step, Langton.step, hcol, hpos, hb]
        · have hne : ¬ (c.1 - 4 = s.x ∧ c.2 - 5 = s.y) := by
            rintro ⟨h1, h2⟩
            apply hc
            rw [hpos]
            exact Prod.ext (by omega) (by omega)
          simp [step, Langton.step, hcol, hc, hne]
      · cases hb2 : s.black s.x s.y <;>
          simp [Langton.step, hdx, hdy, hb2]

theorem own_run_step (t : State) (n : Nat) :
    run (step t) n = step (run t n) := by
  have h := run_add t 1 n
  rw [show 1 + n = n + 1 from by omega] at h
  exact h.symm

theorem relExt_run (n : Nat) : ∀ {s : Langton.State} {t : State},
    RelExt s t → RelExt (Langton.run n s) (run t n) := by
  induction n with
  | zero => intro s t h; exact h
  | succ n ih =>
    intro s t h
    show RelExt (Langton.run n (Langton.step s)) (step (run t n))
    rw [← own_run_step]
    exact ih (relExt_step h)

theorem initCells_inWin : ∀ d ∈ initCells, inWin d.1 d.2 := by
  intro d hd
  have hall : (initCells.all fun c => decide (inWin c.1 c.2)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall d hd)

theorem initCells_eq_map :
    initCells = Langton.cells.map (fun p => (p.1 + 4, p.2 + 5)) := by
  decide +kernel

theorem mem_initCells_iff (c : Cell) :
    c ∈ initCells ↔ (c.1 - 4, c.2 - 5) ∈ Langton.cells := by
  rw [initCells_eq_map, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa using hp
  · intro h
    exact ⟨(c.1 - 4, c.2 - 5), h, Prod.ext (by omega) (by omega)⟩

theorem relExt_init : RelExt Langton.start (decodeMS startM) := by
  refine ⟨rfl, rfl, ?_, Or.inl ⟨rfl, rfl⟩⟩
  intro c
  by_cases hw : inWin c.1 c.2
  · rw [decode_col_inWin startM hw]
    show startM.mask.testBit (idx c.1 c.2) = _
    rw [show startM.mask = initMask from rfl, initMask_eq,
      mask_testBit_mem hw initCells_inWin]
    show decide (c ∈ initCells) =
      Langton.cells.contains (c.1 - 4, c.2 - 5)
    rw [List.contains_eq_mem]
    exact decide_eq_decide.mpr (mem_initCells_iff c)
  · have hcol : (decodeMS startM).col c = false := by
      simp [decodeMS, hw]
    rw [hcol]
    show false = Langton.cells.contains (c.1 - 4, c.2 - 5)
    rw [List.contains_eq_mem]
    symm
    rw [decide_eq_false_iff_not]
    intro hmem
    apply hw
    have hc : c ∈ initCells := (mem_initCells_iff c).mpr hmem
    exact initCells_inWin c hc

theorem own_pos (t : Nat) :
    (run (decodeMS startM) t).pos =
      ((Langton.run t Langton.start).x + 4,
       (Langton.run t Langton.start).y + 5) :=
  (relExt_run t relExt_init).pos

/-! ## Events in a lap word -/

/-- If `vl` of the lap events at `(a,c)` is nonempty, some step
of the lap visits `(a,c)`. -/
theorem vl_evS_ne (w : List Bool) : ∀ (s : Langton.State),
    Langton.foll w s → ∀ a c,
    Langton.vl (Langton.evS w s) a c ≠ [] →
    ∃ i, i < w.length ∧ (Langton.run i s).x = a ∧
      (Langton.run i s).y = c := by
  induction w with
  | nil =>
    intro s _ a c h
    simp [Langton.evS, Langton.ev, Langton.vl] at h
  | cons b w ih =>
    intro s hf a c h
    obtain ⟨hb, hf'⟩ := hf
    rw [Langton.evS_cons b w s hb, Langton.vl_cons] at h
    by_cases hm : s.x = a ∧ s.y = c
    · exact ⟨0, by simp, hm.1, hm.2⟩
    · rw [if_neg hm] at h
      obtain ⟨i, hi, hx, hy⟩ := ih (Langton.step s) hf' a c h
      exact ⟨i + 1, by simp [hi], hx, hy⟩

/-- The event at step `i` of a lap is in the event list. -/
theorem evS_mem (w : List Bool) : ∀ (s : Langton.State),
    Langton.foll w s → ∀ i, i < w.length →
    ((Langton.run i s).x, (Langton.run i s).y,
      (Langton.run i s).black (Langton.run i s).x
        (Langton.run i s).y) ∈ Langton.evS w s := by
  induction w with
  | nil => intro s _ i hi; cases hi
  | cons b w ih =>
    intro s hf i hi
    obtain ⟨hb, hf'⟩ := hf
    rw [Langton.evS_cons b w s hb]
    cases i with
    | zero =>
      show (s.x, s.y, s.black s.x s.y) ∈ _
      simp [hb]
    | succ i =>
      have := ih (Langton.step s) hf' i (by simpa using hi)
      exact List.mem_cons_of_mem _ this

theorem vl_ne_of_mem {l : List Langton.Ev} {e : Langton.Ev}
    (he : e ∈ l) : Langton.vl l e.1 e.2.1 ≠ [] := by
  intro h
  have : e.2.2 ∈ Langton.vl l e.1 e.2.1 := by
    simp only [Langton.vl, List.mem_filterMap]
    exact ⟨e, he, by simp⟩
  rw [h] at this
  cases this

/-! ## Coverage premises -/

theorem coverage12 : ∀ a c, Vis 12 a c →
    ∃ k, 109465 ≤ k ∧ k < 120353 ∧
      posCell (mrun startM k) = (a + 4, c + 5) := by
  intro a c hVis
  have hT : Langton.T 12 a c ≠ [] := hVis
  have hev : Langton.vl (Langton.evS (Langton.lapW 12)
      (Langton.Z 12)) a c ≠ [] := by
    rw [Langton.evZ 12 (Langton.inv 12).pos]
    exact hT
  obtain ⟨i, hi, hx, hy⟩ := vl_evS_ne _ _ (Langton.inv 12).fol a c hev
  have hi' : i < 10888 := by
    rw [lapW_length] at hi; omega
  refine ⟨Langton.tm 12 + i, by rw [tm12]; omega,
    by rw [tm12]; omega, ?_⟩
  have hk : Langton.tm 12 + i ≤ 120353 := by
    rw [tm12]; omega
  rw [← pos_identity hk, own_pos]
  have hrun : Langton.run (Langton.tm 12 + i) Langton.start =
      Langton.run i (Langton.Z 12) := by
    rw [Langton.run_add]
    rfl
  rw [hrun, hx, hy]

theorem tm_interval : ∀ d : Nat, ∃ m, 13 ≤ m ∧
    Langton.tm m ≤ 120353 + d ∧ 120353 + d < Langton.tm (m + 1) := by
  intro d
  induction d with
  | zero =>
    refine ⟨13, Nat.le_refl 13, by rw [tm13]; omega, ?_⟩
    show 120353 + 0 < Langton.tm (13 + 1)
    have h : Langton.tm (13 + 1) = Langton.tm 13 +
        (Langton.lapW 13).length := rfl
    rw [h, tm13, lapW_length]
    omega
  | succ d ih =>
    obtain ⟨m, hm, h1, h2⟩ := ih
    by_cases hlt : 120353 + (d + 1) < Langton.tm (m + 1)
    · exact ⟨m, hm, by omega, hlt⟩
    · refine ⟨m + 1, by omega, by omega, ?_⟩
      have h : Langton.tm (m + 1 + 1) = Langton.tm (m + 1) +
          (Langton.lapW (m + 1)).length := rfl
      rw [h, lapW_length]
      omega

theorem futureCover : ∀ t, 120353 ≤ t →
    ∃ m, 13 ≤ m ∧ Vis m ((run (decodeMS startM) t).pos.1 - 4)
      ((run (decodeMS startM) t).pos.2 - 5) := by
  intro t ht
  obtain ⟨m, hm, h1, h2⟩ := tm_interval (t - 120353)
  rw [show 120353 + (t - 120353) = t from by omega] at h1 h2
  refine ⟨m, hm, ?_⟩
  have hi : t - Langton.tm m < (Langton.lapW m).length := by
    have h : Langton.tm (m + 1) = Langton.tm m +
        (Langton.lapW m).length := rfl
    omega
  have hrun : Langton.run t Langton.start =
      Langton.run (t - Langton.tm m) (Langton.Z m) := by
    calc Langton.run t Langton.start =
          Langton.run (Langton.tm m + (t - Langton.tm m)) Langton.start := by
          congr 1; omega
      _ = Langton.run (t - Langton.tm m) (Langton.Z m) := by
          rw [Langton.run_add]; rfl
  have hmem := evS_mem _ _ (Langton.inv m).fol (t - Langton.tm m) hi
  rw [Langton.evZ m (Langton.inv m).pos] at hmem
  have hne := vl_ne_of_mem hmem
  have hx : (run (decodeMS startM) t).pos.1 - 4 =
      (Langton.run (t - Langton.tm m) (Langton.Z m)).x := by
    rw [own_pos, hrun]; simp
  have hy : (run (decodeMS startM) t).pos.2 - 5 =
      (Langton.run (t - Langton.tm m) (Langton.Z m)).y := by
    rw [own_pos, hrun]; simp
  rw [hx, hy]
  exact hne

/-! ## Endpoint: unconditional permanence -/

/-- **Wall-memory permanence (unconditional modulo the external
MIT-licensed Langton19.lean lap proof, imported above).**
For every 4-bit pattern `p < 16` written at t=100000 into the
four west-wall slots, every diff cell keeps its coupled colour
at all later times after coupling (t=110000 + n). -/
theorem pattern_permanent (p : Nat) (hp : p < 16) (n : Nat) :
    ∀ c ∈ patternCells slotDiff p,
      (run (decodeMS (coupledState p)) n).col c =
        (decodeMS (coupledState p)).col c :=
  pattern_permanent_of_external partner coverage12 futureCover p hp n

/-- **Final combined statement.** For every 4-bit pattern `p < 16`
written at t=100000 into the four west-wall slots, every diff cell
keeps its coupled colour at every time `10000 + n` after writing
(i.e. all times from coupling at t=110000 onward).  This combines
`written_eq_coupled` (written state reaches the coupled state in
10000 steps) with `pattern_permanent`. -/
theorem written_pattern_permanent (p : Nat) (hp : p < 16) (n : Nat) :
    ∀ c ∈ patternCells slotDiff p,
      (run (decodeMS (writeState p)) (10000 + n)).col c =
        (decodeMS (coupledState p)).col c := by
  intro c hc
  rw [run_add, written_eq_coupled p hp]
  exact pattern_permanent p hp n c hc

#print axioms pattern_permanent
#print axioms written_pattern_permanent
#print axioms partner
#print axioms coverage12
#print axioms futureCover
end V199WallBridge
