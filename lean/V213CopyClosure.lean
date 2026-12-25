import V211CopyClosure
import V213CopyInit

/-! v213: copy-type permanence for the second (replace-1) example.
Mechanism: Aether-254's copy-type joint; 19-black spiral:
blueprint202609 (attribution required); external lap proof
offroad-ant Langton19 (MIT, via V211CopySegPrem); aggregation
nasqret.  Combines `V213CopyInit.initial_inv88_new` (flip
(-269,-31),(-268,-28),(-266,-28) at t=1200000, anchor t=1345679)
with the v211 segment premises through
`V210CopySegment.copy_cycle_conditional`.  Hence the 88/152
west-wall parts, D profile and trace-band containment persist at
every lap for this branch too (annotated B, external-theorem-
dependent).  No minimality, world-first, priority or complete-
originality claim; no moving/interacting joint claim. -/
set_option maxRecDepth 1000000
namespace V213CopyClosure
open V69TrackA V210CopySegment V211CopySegPrem V211CopyInit
  V211CopyClosure V213CopyInit

/-- Branch anchor states for the replace-1 example. -/
def branchAnchor2 : Nat → State
  | 0 => branchState2
  | j + 1 => run (run (run (run (branchAnchor2 j) 88)
      (18503 + 256 * j)) 152) (18689 + 256 * j)

/-- **Copy-type permanence, second example.**  For every j, the
even anchor invariant holds at ax = -284-4j and the odd anchor
invariant holds after the 88-step part and reference segment. -/
theorem copy_permanent_new (j : Nat) :
    Inv88 (branchAnchor2 j) (evenState j) (-284 - 4 * (j : Int)) ∧
    Inv152 (run (run (branchAnchor2 j) 88) (18503 + 256 * j))
      (run (run (evenState j) 96) (18503 + 256 * j))
      (-284 - 4 * (j : Int) - 1) := by
  have h := copy_cycle_conditional
    (S := branchAnchor2) (T := evenState)
    (L88 := fun j => 18503 + 256 * j)
    (L152 := fun j => 18689 + 256 * j)
    (ax0 := -284)
    (by rw [evenState_zero]; exact initial_inv88_new)
    (fun j => rfl)
    (fun j => by
      show evenState (j + 1) = _
      rw [evenState_succ_eq, oddState_eq])
    (fun j _ => segPrem88_actual j)
    (fun j _ => by
      rw [← oddState_eq]
      have e : -284 - 4 * (j : Int) - 1 = -285 - 4 * (j : Int) := by omega
      rw [e]
      exact segPrem152_actual j)
    j
  exact h

#print axioms copy_permanent_new
end V213CopyClosure
