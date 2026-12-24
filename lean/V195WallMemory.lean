import V69TrackATheta

/-! v195: wall-memory joint permanence scaffold (2026-12-24).

Context: Aether-254 reported (nasqret/langton#1) that flipping three
wall squares in blueprint202609's 19-square spiral creates a joint
surviving later laps in simulation; v194 independently reproduced
16 four-bit patterns readable after 1.2M further steps (finite C).

This file proves only the conditional permanence step, with explicit
premises (annotated B): if two states share pose, agree outside a
difference set D, and the reference trajectory never visits D, then
the two trajectories stay pose-identical forever, agree outside D
forever, and every D cell keeps its initial colour forever.  Hence a
bit pattern stored in D is readable at all later times.

NOT proved here (D): that the 19-square spiral trajectory in fact
never revisits the joint cells after formation.  That needs the
expanding-wall / lap-template geometry of the specific spiral.
No unconditional permanence, computation, or priority claim.
No sorry/admit/native_decide. -/
namespace V195WallMemory
open V69TrackA

/-- One step preserves pose equality, agreement outside D, and the
colours on D, provided the shared current cell is outside D. -/
theorem step_preserves {s t : State} {D : Cell → Prop}
    (hpos : s.pos = t.pos) (hdir : s.dir = t.dir)
    (hagree : ∀ c, ¬ D c → s.col c = t.col c)
    (hout : ¬ D s.pos) :
    (step s).pos = (step t).pos ∧ (step s).dir = (step t).dir ∧
    (∀ c, ¬ D c → (step s).col c = (step t).col c) ∧
    (∀ c, D c → (step s).col c = s.col c ∧ (step t).col c = t.col c) := by
  have hcol : s.col s.pos = t.col s.pos := hagree s.pos hout
  have hnd : turnDir s.dir (s.col s.pos) = turnDir t.dir (t.col t.pos) := by
    rw [hdir, ← hpos, hcol]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show moveCell s.pos (turnDir s.dir (s.col s.pos)) =
        moveCell t.pos (turnDir t.dir (t.col t.pos))
    rw [hnd, hpos]
  · show turnDir s.dir (s.col s.pos) = turnDir t.dir (t.col t.pos)
    exact hnd
  · intro c hc
    by_cases h : c = s.pos
    · subst h; simp [step, ← hpos, hcol]
    · have h' : c ≠ t.pos := by rw [← hpos]; exact h
      simp [step, h, h', hagree c hc]
  · intro c hc
    have h : c ≠ s.pos := fun h => hout (h ▸ hc)
    have h' : c ≠ t.pos := by rw [← hpos]; exact h
    simp [step, h, h']

/-- Conditional joint permanence: under the never-visit premise on D,
pose identity, outside-D agreement, and D colours persist for all
times.  This is the exact gap between the finite simulation (C) and
a permanence proof: the premise itself is not discharged here. -/
theorem joint_permanent_of_never_visit {s t : State} {D : Cell → Prop}
    (hpos : s.pos = t.pos) (hdir : s.dir = t.dir)
    (hagree : ∀ c, ¬ D c → s.col c = t.col c)
    (hnever : ∀ n : Nat, ¬ D (run s n).pos) :
    ∀ n : Nat,
      (run s n).pos = (run t n).pos ∧ (run s n).dir = (run t n).dir ∧
      (∀ c, ¬ D c → (run s n).col c = (run t n).col c) ∧
      (∀ c, D c → (run s n).col c = s.col c ∧ (run t n).col c = t.col c) := by
  intro n
  induction n with
  | zero => exact ⟨hpos, hdir, hagree, fun c _ => ⟨rfl, rfl⟩⟩
  | succ n ih =>
    obtain ⟨hp, hd, ha, hD⟩ := ih
    have hout : ¬ D (run s n).pos := hnever n
    obtain ⟨hp', hd', ha', hD'⟩ :=
      step_preserves hp hd ha hout
    refine ⟨hp', hd', ha', fun c hc => ⟨?_, ?_⟩⟩
    · rw [show run s (n + 1) = step (run s n) from rfl,
        (hD' c hc).1, (hD c hc).1]
    · rw [show run t (n + 1) = step (run t n) from rfl,
        (hD' c hc).2, (hD c hc).2]

/-- Readability corollary: a pattern stored on finitely many slot
cells inside D can be decoded identically at every later time,
under the same never-visit premise. -/
theorem pattern_readable_forever {s t : State} {D : Cell → Prop}
    (hpos : s.pos = t.pos) (hdir : s.dir = t.dir)
    (hagree : ∀ c, ¬ D c → s.col c = t.col c)
    (hnever : ∀ n : Nat, ¬ D (run s n).pos)
    (slot : List Cell) (hslot : ∀ c ∈ slot, D c) (n : Nat) :
    ∀ c ∈ slot, (run t n).col c = t.col c := by
  intro c hc
  exact ((joint_permanent_of_never_visit hpos hdir hagree hnever n).2.2.2
    c (hslot c hc)).2

#print axioms step_preserves
#print axioms joint_permanent_of_never_visit
#print axioms pattern_readable_forever
end V195WallMemory
