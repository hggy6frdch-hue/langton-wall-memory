import V213CopyInitFinal
import V213ChunkB000
import V213ChunkB001
import V213ChunkB002
import V213ChunkB003
import V213ChunkB004
import V213ChunkB005
import V213ChunkB006
import V213ChunkB007
import V213ChunkB008
import V213ChunkB009
import V213ChunkB010
import V213ChunkB011
import V213ChunkB012
import V213ChunkB013
import V213ChunkB014

/-! v213: second copy-type example, initial Inv88 assembly.
Mechanism: Aether-254; 19-black spiral: blueprint202609;
external lap proof offroad-ant Langton19 (MIT, via v211);
aggregation nasqret.  The 15 new branch chunks compose to the
anchor mask state branchFinalM2; finite checks give the tpl88
template, trace-band containment and profA88 profile, i.e.
`Inv88 branchState2 refState (-284)` -- the identical invariant
as the known example (v211), reached 12 steps earlier with a
127-cell diff.  No minimality/world-first/priority claim. -/
set_option maxRecDepth 1000000
namespace V213CopyInit
open V69TrackA V209CopyTemplate V210CopySegment V211CopyInit

theorem branch_chain2 :
    mrun branchStartM2 145679 = branchFinalM2 ∧
    boundsOK branchStartM2 145679 = true := by
  have c0 := checkChunk_spec V213ChunkB000.chunk
  have c1 := checkChunk_spec V213ChunkB001.chunk
  have h1 := compose c0 c1
  have c2 := checkChunk_spec V213ChunkB002.chunk
  have h2 := compose h1 c2
  have c3 := checkChunk_spec V213ChunkB003.chunk
  have h3 := compose h2 c3
  have c4 := checkChunk_spec V213ChunkB004.chunk
  have h4 := compose h3 c4
  have c5 := checkChunk_spec V213ChunkB005.chunk
  have h5 := compose h4 c5
  have c6 := checkChunk_spec V213ChunkB006.chunk
  have h6 := compose h5 c6
  have c7 := checkChunk_spec V213ChunkB007.chunk
  have h7 := compose h6 c7
  have c8 := checkChunk_spec V213ChunkB008.chunk
  have h8 := compose h7 c8
  have c9 := checkChunk_spec V213ChunkB009.chunk
  have h9 := compose h8 c9
  have c10 := checkChunk_spec V213ChunkB010.chunk
  have h10 := compose h9 c10
  have c11 := checkChunk_spec V213ChunkB011.chunk
  have h11 := compose h10 c11
  have c12 := checkChunk_spec V213ChunkB012.chunk
  have h12 := compose h11 c12
  have c13 := checkChunk_spec V213ChunkB013.chunk
  have h13 := compose h12 c13
  have c14 := checkChunk_spec V213ChunkB014.chunk
  have h14 := compose h13 c14
  exact h14
theorem branchStart_eq2 : branchInitM2 refFlipM = branchStartM2 := by
  decide +kernel
theorem branchState_eq2 : branchState2 = decode branchFinalM2 := by
  have hflip : flipState2 (run initState 1200000) = decode branchStartM2 := by
    rw [← decode_refInitM,
      ← decode_mrun 1200000 refInitM ref_chain_flip.2 (by rfl),
      ref_chain_flip.1,
      ← decode_branchInitM2, branchStart_eq2]
  unfold branchState2
  rw [hflip, ← decode_mrun 145679 branchStartM2 branch_chain2.2 (by rfl),
    branch_chain2.1]

/-! ## Finite anchor checks (decide) -/
theorem branchFinal_pose2 :
    branchFinalM2.x = -284 ∧ branchFinalM2.y = -19 ∧ branchFinalM2.dir = 3 := by
  decide +kernel
theorem branch_template2 : ∀ c ∈ foot88,
    (decode branchFinalM2).col (-284 + c.1, -19 + c.2) = tpl88.col c := by
  decide +kernel
theorem diff_band2 :
    (branchFinalM2.mask ^^^ refFinalM.mask) &&& maskOfCells bandCells =
      branchFinalM2.mask ^^^ refFinalM.mask := by
  decide +kernel

/-- The anchor diff mask restricted to the profile window is
exactly profA88 (absolute). -/
theorem diff_prof2 :
    (branchFinalM2.mask ^^^ refFinalM.mask) &&&
        maskOfCells profWindowCells =
      maskOfCells profCellsAbs := by
  decide +kernel
theorem diff_bit_of_ne2 {c : Cell} (hc : inWin c.1 c.2)
    (hne : (decode branchFinalM2).col c ≠ (decode refFinalM).col c) :
    (branchFinalM2.mask ^^^ refFinalM.mask).testBit (idxOf c.1 c.2) = true := by
  rw [decode_col_inWin _ hc, decode_col_inWin _ hc] at hne
  rw [Nat.testBit_xor]
  cases hb : branchFinalM2.mask.testBit (idxOf c.1 c.2) <;>
    cases hr : refFinalM.mask.testBit (idxOf c.1 c.2) <;>
    simp_all

/-! ## Initial invariant -/

/-- Initial Inv88 at k=4, ax=-284: branch state (flip at t=1.2M,
anchor t=1345679) against reference state (t=1345423), all fields
proved.  Segment premises remain D (see header). -/
theorem initial_inv88_new : Inv88 branchState2 refState (-284) := by
  rw [branchState_eq2, refState_eq]
  obtain ⟨bx, byy, bd⟩ := branchFinal_pose2
  obtain ⟨rx, ry, rd⟩ := refFinal_pose
  refine ⟨?_, ?_, ?_, ?_, by omega, branch_template2, ref_template, ?_, ?_⟩
  · show (decode branchFinalM2).pos = (-284, -19)
    simp [decode, bx, byy]
  · show (decode refFinalM).pos = (-284, -19)
    simp [decode, rx, ry]
  · show (decode branchFinalM2).dir = 3
    simp [decode, bd]
  · show (decode refFinalM).dir = 3
    simp [decode, rd]
  · -- containment
    intro c hne
    by_cases hc : inWin c.1 c.2
    · have hbit := diff_bit_of_ne2 hc hne
      have hband : (maskOfCells bandCells).testBit (idxOf c.1 c.2) = true := by
        have h : ((branchFinalM2.mask ^^^ refFinalM.mask) &&&
            maskOfCells bandCells).testBit (idxOf c.1 c.2) =
            (branchFinalM2.mask ^^^ refFinalM.mask).testBit
              (idxOf c.1 c.2) :=
          congrArg (fun m => m.testBit (idxOf c.1 c.2)) diff_band2
        rw [Nat.testBit_and, hbit] at h
        simpa using h.symm
      rw [mask_testBit_mem hc bandCells_inWin] at hband
      have hmem : c ∈ bandCells := of_decide_eq_true hband
      obtain ⟨h1, h2, h3, h4⟩ := bandCells_mem_iff.mp hmem
      exact ⟨h3, h4, h1, h2⟩
    · exfalso
      apply hne
      have h1 : (decode branchFinalM2).col c = false := by simp [decode, hc]
      have h2 : (decode refFinalM).col c = false := by simp [decode, hc]
      rw [h1, h2]
  · -- profile
    intro c h1 h2 h3 h4
    have hcwin : inWin c.1 c.2 := ⟨by omega, by omega, by omega, by omega⟩
    have hcmem : c ∈ profWindowCells :=
      profWindowCells_mem_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
    have hwinbit : (maskOfCells profWindowCells).testBit (idxOf c.1 c.2) =
        true := by
      rw [mask_testBit_mem hcwin profWindowCells_inWin,
        decide_eq_true hcmem]
    have hprofbit : (maskOfCells profCellsAbs).testBit (idxOf c.1 c.2) =
        decide ((c.1 - -284, c.2 + 19) ∈ profA88) := by
      rw [mask_testBit_mem hcwin profCellsAbs_inWin]
      apply decide_eq_decide.mpr
      simp only [profCellsAbs, List.mem_map]
      constructor
      · rintro ⟨d, hd, hde⟩
        have e1 : -284 + d.1 = c.1 := congrArg Prod.fst hde
        have e2 : -19 + d.2 = c.2 := congrArg Prod.snd hde
        have he : (c.1 - -284, c.2 + 19) = d :=
          Prod.ext (by omega) (by omega)
        rw [he]; exact hd
      · intro hd
        exact ⟨(c.1 - -284, c.2 + 19), hd,
          Prod.ext (by omega) (by omega)⟩
    have hdiffbit : (branchFinalM2.mask ^^^ refFinalM.mask).testBit
        (idxOf c.1 c.2) =
        decide ((c.1 - -284, c.2 + 19) ∈ profA88) := by
      have h : ((branchFinalM2.mask ^^^ refFinalM.mask) &&&
            maskOfCells profWindowCells).testBit (idxOf c.1 c.2) =
          (maskOfCells profCellsAbs).testBit (idxOf c.1 c.2) :=
        congrArg (fun m => m.testBit (idxOf c.1 c.2)) diff_prof2
      rw [Nat.testBit_and, hwinbit, Bool.and_true, hprofbit] at h
      exact h
    constructor
    · intro hne
      have hbit := diff_bit_of_ne2 hcwin hne
      rw [hdiffbit] at hbit
      exact of_decide_eq_true hbit
    · intro hmem
      intro heq
      have hbit : (branchFinalM2.mask ^^^ refFinalM.mask).testBit
          (idxOf c.1 c.2) = false := by
        have hbits : branchFinalM2.mask.testBit (idxOf c.1 c.2) =
            refFinalM.mask.testBit (idxOf c.1 c.2) := by
          rw [← decode_col_inWin _ hcwin, ← decode_col_inWin _ hcwin]
          exact heq
        rw [Nat.testBit_xor]
        cases hb : branchFinalM2.mask.testBit (idxOf c.1 c.2) <;>
          cases hr : refFinalM.mask.testBit (idxOf c.1 c.2) <;> simp_all
      rw [hdiffbit, decide_eq_true hmem] at hbit
      exact absurd hbit (by decide)
#print axioms initial_inv88_new
#print axioms branch_chain2
end V213CopyInit
