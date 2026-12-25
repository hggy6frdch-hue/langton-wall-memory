import V211CopySegPrem
import V211CopyInit

/-! v211: unconditional copy-type permanence (assembly).

Mechanism: Aether-254's copy-type joint; 19-black spiral:
blueprint202609 (attribution required).  External lap proof:
offroad-ant's Langton19.lean, MIT License (via V199WallBridge).
This file combines:
* `V211CopyInit.initial_inv88` (initial invariant at k=4), and
* `V211CopySegPrem.segPrem88_actual` / `segPrem152_actual`
  (segment premises at every lap, from the external lap word),
through `V210CopySegment.copy_cycle_conditional`, giving the
anchor invariant at every even and odd anchor for the actual
branch trajectory obtained by flipping
(-269,-31), (-267,-30), (-268,-28) at t=1200000.
Hence the 88/152 west-wall parts, the D profile and the trace-band
containment persist at every lap (annotated B,
external-theorem-dependent).  No minimality, world-first, priority
or complete-originality claim; no moving/interacting joint claim.
No incomplete proofs, no native evaluation. -/
set_option maxRecDepth 1000000
namespace V211CopyClosure
open V69TrackA V210CopySegment V211CopySegPrem V211CopyInit

/-- The two initial-state definitions agree. -/
theorem ownInit_eq_initState : ownInit = initState := by
  apply V211CopyInit.state_eq_of_components
  · rfl
  · rfl
  · intro c
    by_cases hc : V197WallLap.inWin c.1 c.2
    · show ownInit.col c = initState.col c
      unfold ownInit
      rw [V197WallLap.decode_col_inWin _ hc]
      show V197WallLap.startM.mask.testBit (V197WallLap.idx c.1 c.2) = _
      have hm : V197WallLap.startM.mask =
          V197WallLap.maskOfCells V197WallLap.initCells := by
        show V197WallLap.initMask = _
        exact V197WallLap.initMask_eq
      rw [hm, V197WallLap.mask_testBit_mem hc
        V199WallBridge.initCells_inWin]
      rfl
    · have h1 : ownInit.col c = false := by
        unfold ownInit V197WallLap.decodeMS
        simp [hc]
      have h2 : initState.col c = false := by
        show decide (c ∈ V211CopyInit.initCells) = false
        rw [decide_eq_false]
        intro hm
        apply hc
        have : c ∈ V197WallLap.initCells := hm
        exact V199WallBridge.initCells_inWin c this
      rw [h1, h2]

theorem evenATime_formula (j : Nat) :
    evenATime j = 1345423 + 37128 * j + 256 * (j * j) := by
  unfold evenATime
  rw [V199WallBridge.tm_eq (m := 63 + j)]
  have h1 : (63 + j) * (63 + j) = 3969 + 126 * j + j * j := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have h2 : 256 * (63 + j) * (63 + j) =
      1016064 + 32256 * j + 256 * (j * j) := by
    rw [Nat.mul_assoc, h1]; omega
  omega

theorem evenATime_zero : evenATime 0 = 1345423 := by
  have h := evenATime_formula 0
  omega

theorem evenState_zero : evenState 0 = V211CopyInit.refState := by
  unfold evenState V211CopyInit.refState
  rw [ownInit_eq_initState, evenATime_zero]

/-- Branch anchor states, by the lap recurrence. -/
def branchAnchor : Nat → State
  | 0 => V211CopyInit.branchState
  | j + 1 => run (run (run (run (branchAnchor j) 88)
      (18503 + 256 * j)) 152) (18689 + 256 * j)

/-- **Copy-type permanence.**  For every j, the even anchor
invariant holds for the branch/reference pair at
ax = -284-4j, and the odd anchor invariant holds after the
88-step part and the following reference segment.  In
particular the branch west-wall part templates (88 then 152),
the D profile and the trace-band containment persist at every
lap, with anchors moving west by 4 every two laps. -/
theorem copy_permanent (j : Nat) :
    Inv88 (branchAnchor j) (evenState j) (-284 - 4 * (j : Int)) ∧
    Inv152 (run (run (branchAnchor j) 88) (18503 + 256 * j))
      (run (run (evenState j) 96) (18503 + 256 * j))
      (-284 - 4 * (j : Int) - 1) := by
  have h := copy_cycle_conditional
    (S := branchAnchor) (T := evenState)
    (L88 := fun j => 18503 + 256 * j)
    (L152 := fun j => 18689 + 256 * j)
    (ax0 := -284)
    (by rw [evenState_zero]; exact initial_inv88)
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

#print axioms ownInit_eq_initState
#print axioms evenState_zero
#print axioms copy_permanent
end V211CopyClosure
