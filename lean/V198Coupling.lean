import V198Coupling00
import V198Coupling01
import V198Coupling02
import V198Coupling03
import V198Coupling04
import V198Coupling05
import V198Coupling06
import V198Coupling07
import V198Coupling08
import V198Coupling09
import V198Coupling10
import V198Coupling11
import V198Coupling12
import V198Coupling13
import V198Coupling14
import V198Coupling15

/-! v198: coupling condition for the 16 wall-memory patterns, in Lean.

Write operation (v194, Aether-254 mechanism): at t=100000 flip the
L-tromino (-77,y),(-76,y),(-77,y+1) for each set bit, slots
y=-31,-7,17,41 on the west wall of blueprint202609's 19-square
spiral.  Each pattern is run 10000 steps by kernel `decide`
(V198Coupling00..15) and lands exactly on the reference state at
t=110000 with mask flipped precisely on the pattern's diff cells
(3 per set bit, subset of diffList), same position and direction.
Hence the coupling premises of
`V197WallLap.pattern_permanent_conditional` are discharged here;
the only remaining premises are the external Langton19.lean lap
facts (partner relation / lap coverage), to be discharged by
importing that file (MIT, blueprint202609 / offroad-ant).
No sorry/admit/native_decide. -/
set_option maxRecDepth 1000000
namespace V198Coupling
open V69TrackA V197WallLap V196WallLap

theorem coupling_all (p : Nat) (hp : p < 16) :
    mrun (writeState p) 10000 = coupledState p ∧
    allOk (writeState p) 100000 10000 = true := by
  cases p with
  | zero => exact checkChunk_spec coupling_0
  | succ p =>
    cases p with
    | zero => exact checkChunk_spec coupling_1
    | succ p =>
      cases p with
      | zero => exact checkChunk_spec coupling_2
      | succ p =>
        cases p with
        | zero => exact checkChunk_spec coupling_3
        | succ p =>
          cases p with
          | zero => exact checkChunk_spec coupling_4
          | succ p =>
            cases p with
            | zero => exact checkChunk_spec coupling_5
            | succ p =>
              cases p with
              | zero => exact checkChunk_spec coupling_6
              | succ p =>
                cases p with
                | zero => exact checkChunk_spec coupling_7
                | succ p =>
                  cases p with
                  | zero => exact checkChunk_spec coupling_8
                  | succ p =>
                    cases p with
                    | zero => exact checkChunk_spec coupling_9
                    | succ p =>
                      cases p with
                      | zero => exact checkChunk_spec coupling_10
                      | succ p =>
                        cases p with
                        | zero => exact checkChunk_spec coupling_11
                        | succ p =>
                          cases p with
                          | zero => exact checkChunk_spec coupling_12
                          | succ p =>
                            cases p with
                            | zero => exact checkChunk_spec coupling_13
                            | succ p =>
                              cases p with
                              | zero => exact checkChunk_spec coupling_14
                              | succ p =>
                                cases p with
                                | zero => exact checkChunk_spec coupling_15
                                | succ p =>
                                  omega

theorem ref110 : mrun startM 110000 = state11 ∧
    allOk startM 0 110000 = true := by
  have h0 : mrun startM 10000 = state1 ∧ allOk startM 0 10000 = true :=
    checkChunk_spec chunk0
  have h1 := compose_chunks h0 (checkChunk_spec chunk1)
  have h2 := compose_chunks h1 (checkChunk_spec chunk2)
  have h3 := compose_chunks h2 (checkChunk_spec chunk3)
  have h4 := compose_chunks h3 (checkChunk_spec chunk4)
  have h5 := compose_chunks h4 (checkChunk_spec chunk5)
  have h6 := compose_chunks h5 (checkChunk_spec chunk6)
  have h7 := compose_chunks h6 (checkChunk_spec chunk7)
  have h8 := compose_chunks h7 (checkChunk_spec chunk8)
  have h9 := compose_chunks h8 (checkChunk_spec chunk9)
  have h10 := compose_chunks h9 (checkChunk_spec chunk10)
  exact h10

/-- The actually-written pattern state, 10000 steps after writing,
is the coupled state (decoded). -/
theorem written_eq_coupled (p : Nat) (hp : p < 16) :
    run (decodeMS (writeState p)) 10000 = decodeMS (coupledState p) := by
  have h := coupling_all p hp
  have hb := boundsOK_of_allOk (writeState p) 100000 10000 h.2
  rw [← decode_mrun (writeState p) 10000 hb, h.1]

theorem ref_eq_state11 :
    run (decodeMS startM) 110000 = decodeMS state11 := by
  have hb := boundsOK_of_allOk startM 0 110000 ref110.2
  rw [← decode_mrun startM 110000 hb, ref110.1]

theorem patternDiff_subset_diffList (p : Nat) (hp : p < 16) :
    ∀ c ∈ patternCells slotDiff p, c ∈ diffList := by
  have hall : ∀ p < 16, ∀ c ∈ patternCells slotDiff p, c ∈ diffList := by
    decide +kernel
  exact hall p hp

theorem patternDiff_inWin (p : Nat) (hp : p < 16) :
    ∀ c ∈ patternCells slotDiff p, inWin c.1 c.2 := by
  intro c hc
  exact diffList_inWin c (patternDiff_subset_diffList p hp c hc)

/-- Coupling agreement: coupled pattern state agrees with the
reference state at t=110000 outside diffList, same pose. -/
theorem coupling_pose_agree (p : Nat) (hp : p < 16) :
    (run (decodeMS startM) 110000).pos = (decodeMS (coupledState p)).pos ∧
    (run (decodeMS startM) 110000).dir = (decodeMS (coupledState p)).dir ∧
    ∀ c, c ∉ diffList →
      (run (decodeMS startM) 110000).col c =
        (decodeMS (coupledState p)).col c := by
  rw [ref_eq_state11]
  refine ⟨rfl, rfl, ?_⟩
  intro c hc
  by_cases hw : inWin c.1 c.2
  · rw [decode_col_inWin _ hw, decode_col_inWin _ hw]
    show state11.mask.testBit (idx c.1 c.2) =
      (state11.mask ^^^ maskOfCells (patternCells slotDiff p)).testBit
        (idx c.1 c.2)
    rw [Nat.testBit_xor, bit_maskOfCells]
    have hnex : ¬ ∃ d ∈ patternCells slotDiff p, idx d.1 d.2 = idx c.1 c.2 := by
      rintro ⟨d, hd, hde⟩
      obtain ⟨h1, h2⟩ := idx_inj (patternDiff_inWin p hp d hd) hw hde
      exact hc (Prod.ext h1 h2 ▸ patternDiff_subset_diffList p hp d hd)
    rw [decide_eq_false hnex]
    cases state11.mask.testBit (idx c.1 c.2) <;> rfl
  · simp [decodeMS, hw]

/-- Endpoint with coupling discharged: given only the external lap
premises, every written pattern's diff cells keep their coupled
colours at all later times. -/
theorem pattern_permanent_of_external
    {Vis : Nat → Int → Int → Prop}
    (partner : ∀ m a c, Vis (m + 1) a c ↔ Vis m (fx a) (fy c))
    (coverage12 : ∀ a c, Vis 12 a c →
      ∃ k, 109465 ≤ k ∧ k < 120353 ∧
        posCell (mrun startM k) = (a + 4, c + 5))
    (futureCover : ∀ t, 120353 ≤ t →
      ∃ m, 13 ≤ m ∧ Vis m ((run (decodeMS startM) t).pos.1 - 4)
        ((run (decodeMS startM) t).pos.2 - 5))
    (p : Nat) (hp : p < 16) (n : Nat) :
    ∀ c ∈ patternCells slotDiff p,
      (run (decodeMS (coupledState p)) n).col c =
        (decodeMS (coupledState p)).col c := by
  obtain ⟨hpos, hdir, hagree⟩ := coupling_pose_agree p hp
  exact pattern_permanent_conditional partner coverage12 futureCover
    hpos hdir hagree (patternCells slotDiff p)
    (patternDiff_subset_diffList p hp) n

#print axioms coupling_all
#print axioms written_eq_coupled
#print axioms pattern_permanent_of_external
end V198Coupling
