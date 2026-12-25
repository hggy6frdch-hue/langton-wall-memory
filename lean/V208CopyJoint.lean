import V195WallMemory

/-! v208: copy-type joint (Aether-254) — Lean scaffold (2026-12-25).

Context: Aether-254's copy-type defect in blueprint202609's 19-black
spiral is reproduced finitely in v200 (class C): after the transient,
west-wall parts alternate 88/152 steps, delay grows +48 per two laps,
and the phase-aligned difference grows +32 cells per two laps in the
west-wall band.  Permanence for all laps is NOT proved here.

This file proves the two reusable, unconditional lemmas that a
2-state (parity) lap induction needs, plus the conditional assembly:

1. `run_shift`: dynamics commutes with board translation.  Hence a
   defect template transported by (-4,0) every two laps (v200 anchor
   motion) has the identical detour.
2. `run_agree_on_visited`: if two states share pose and agree on
   every cell visited during the next `n` steps of the first, then
   pose/read sequences agree for `n` steps and final colours agree
   on the whole footprint.  Hence agreement on a local window that
   contains the 88/152-step footprint reproduces the detour exactly,
   regardless of the board outside the window (in particular
   regardless of the accumulated trace and of the time delay).
3. `copy_cycle`: conditional 2-state induction.  Given anchor states
   `a k`, lap lengths `L k`, and the two transition hypotheses
   (even anchor template -> odd, odd -> even, each including the
   stated part length), every anchor has its parity template and
   part lengths alternate.  The transition hypotheses themselves
   (finite detour check + reference-lap segment from the external
   Langton19 lap theorem + trace never-revisit) remain D; this file
   does not discharge them and claims no unconditional permanence,
   no computation, no priority.  Mechanism: Aether-254; 19-black
   spiral: blueprint202609.  No sorry/admit/native_decide. -/
namespace V208CopyJoint
open V69TrackA

/-- Translate a state by `v` (board and ant together). -/
def shiftState (v : Cell) (s : State) : State :=
  ⟨(s.pos.1 + v.1, s.pos.2 + v.2), s.dir,
   fun c => s.col (c.1 - v.1, c.2 - v.2)⟩

theorem shiftState_pos (v : Cell) (s : State) :
    (shiftState v s).pos = (s.pos.1 + v.1, s.pos.2 + v.2) := rfl

theorem step_shift (v : Cell) (s : State) :
    step (shiftState v s) = shiftState v (step s) := by
  obtain ⟨p, d, col⟩ := s
  obtain ⟨vx, vy⟩ := v
  have hread : col ((p.1 + vx) - vx, (p.2 + vy) - vy) = col p := by
    rw [show (p.1 + vx) - vx = p.1 by omega,
        show (p.2 + vy) - vy = p.2 by omega]
  simp only [shiftState, step]
  rw [hread]
  have hmove : moveCell (p.1 + vx, p.2 + vy) (turnDir d (col p)) =
      ((moveCell p (turnDir d (col p))).1 + vx,
       (moveCell p (turnDir d (col p))).2 + vy) := by
    have hlt : turnDir d (col p) % 4 = 0 ∨ turnDir d (col p) % 4 = 1 ∨
        turnDir d (col p) % 4 = 2 ∨ turnDir d (col p) % 4 = 3 := by omega
    rcases hlt with h | h | h | h <;> simp [moveCell, h] <;> omega
  rw [hmove]
  congr 1
  funext c
  by_cases hc : c = (p.1 + vx, p.2 + vy)
  · have hc' : (c.1 - vx, c.2 - vy) = p := by
      rw [hc]; exact Prod.ext (by simp) (by simp)
    simp [hc, hc']
  · have hc' : (c.1 - vx, c.2 - vy) ≠ p := by
      intro h; apply hc
      exact Prod.ext (by have := congrArg Prod.fst h; simp at this ⊢; omega)
        (by have := congrArg Prod.snd h; simp at this ⊢; omega)
    simp [hc, hc']

theorem run_shift (v : Cell) (s : State) (n : Nat) :
    run (shiftState v s) n = shiftState v (run s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show step (run (shiftState v s) n) = shiftState v (step (run s n))
    rw [ih, step_shift]

/-- Footprint agreement lemma: agreement on the visited footprint
reproduces pose, reads, and final footprint colours exactly. -/
theorem run_agree_on_visited {s t : State} {n : Nat}
    (hpos : s.pos = t.pos) (hdir : s.dir = t.dir)
    (hagree : ∀ c, (∃ i, i < n ∧ c = (run s i).pos) → s.col c = t.col c) :
    ∀ i, i ≤ n →
      (run s i).pos = (run t i).pos ∧ (run s i).dir = (run t i).dir ∧
      ∀ c, (∃ j, j < n ∧ c = (run s j).pos) →
        (run s i).col c = (run t i).col c := by
  intro i hi
  induction i with
  | zero => exact ⟨hpos, hdir, hagree⟩
  | succ i ih =>
    have hi' : i ≤ n := Nat.le_of_succ_le hi
    obtain ⟨hp, hd, ha⟩ := ih hi'
    have hlt : i < n := Nat.lt_of_succ_le hi
    have hcur : (run s i).col (run s i).pos = (run t i).col (run t i).pos := by
      rw [← hp]; exact ha _ ⟨i, hlt, rfl⟩
    have hnd : turnDir (run s i).dir ((run s i).col (run s i).pos) =
        turnDir (run t i).dir ((run t i).col (run t i).pos) := by
      rw [hd, hcur]
    refine ⟨?_, ?_, ?_⟩
    · show moveCell (run s i).pos
          (turnDir (run s i).dir ((run s i).col (run s i).pos)) =
        moveCell (run t i).pos
          (turnDir (run t i).dir ((run t i).col (run t i).pos))
      rw [hnd, hp]
    · show turnDir (run s i).dir ((run s i).col (run s i).pos) =
        turnDir (run t i).dir ((run t i).col (run t i).pos)
      exact hnd
    · intro c hc
      by_cases h : c = (run s i).pos
      · subst h
        show (if (run s i).pos = (run s i).pos
              then !((run s i).col (run s i).pos) else _) =
            (if (run s i).pos = (run t i).pos
              then !((run t i).col (run s i).pos) else _)
        rw [if_pos rfl, if_pos hp]; congr 1; exact ha _ ⟨i, hlt, rfl⟩
      · have h' : c ≠ (run t i).pos := by rw [← hp]; exact h
        show (if c = (run s i).pos then _ else (run s i).col c) =
            (if c = (run t i).pos then _ else (run t i).col c)
        rw [if_neg h, if_neg h', ha c hc]

/-- Conditional 2-state cycle assembly.  `P p a` is the parity-`p`
anchor template predicate (local window + pose); `partLen k` is the
west-wall part length at lap `k`.  The two transition hypotheses are
exactly what remains to discharge (D): finite 88/152 detour check,
reference-lap segment, trace never-revisit. -/
theorem copy_cycle {a : Nat → State} {P : Nat → State → Prop}
    {partLen : Nat → Nat}
    (h0 : P 0 (a 0))
    (heven : ∀ k, P 0 (a (2 * k)) →
      partLen (2 * k) = 88 ∧ P 1 (a (2 * k + 1)))
    (hodd : ∀ k, P 1 (a (2 * k + 1)) →
      partLen (2 * k + 1) = 152 ∧ P 0 (a (2 * k + 2))) :
    ∀ k, P 0 (a (2 * k)) ∧ partLen (2 * k) = 88 ∧
      partLen (2 * k + 1) = 152 := by
  intro k
  induction k with
  | zero =>
    obtain ⟨h88, h1⟩ := heven 0 h0
    obtain ⟨h152, _⟩ := hodd 0 h1
    exact ⟨h0, h88, h152⟩
  | succ k ih =>
    obtain ⟨hPk, _, _⟩ := ih
    obtain ⟨_, h1⟩ := heven k hPk
    obtain ⟨_, hPnext⟩ := hodd k h1
    have hP : P 0 (a (2 * (k + 1))) := by
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this]; exact hPnext
    obtain ⟨h88, h1'⟩ := heven (k + 1) hP
    obtain ⟨h152, _⟩ := hodd (k + 1) h1'
    exact ⟨hP, h88, h152⟩

#print axioms step_shift
#print axioms run_shift
#print axioms run_agree_on_visited
#print axioms copy_cycle
end V208CopyJoint
