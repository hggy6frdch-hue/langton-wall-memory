import V215CopyDyInitFinal
import V215ChunkB000
import V215ChunkB001
import V215ChunkB002
import V215ChunkB003
import V215ChunkB004
import V215ChunkB005
import V215ChunkB006
import V215ChunkB007
import V215ChunkB008
import V215ChunkB009
import V215ChunkB010
import V215ChunkB011
import V215ChunkB012
import V215ChunkB013
import V215ChunkB014

/-! v215-A: south dy=-16 copy slot, initial Inv88At assembly.
Mechanism: Aether-254; 19-black spiral: blueprint202609;
external lap proof offroad-ant Langton19 (MIT, via v211/v214);
aggregation nasqret.  The 15 new branch chunks (10000 x 14 + 5819
= 145819 steps after the flip at t=1200000) compose to the
re-anchor mask state branchFinalMDy; the reference side is
refState advanced 128 steps (one 128-step mask check from
refFinalM).  Finite checks give the tpl88 template, trace-band
containment y[-48,-37] and profA88 profile, i.e.
`Inv88At branchStateDy refStateDy (-284) (-35)`.  Segment
premises at every lap and permanence are separate (see
V215CopyDySegPrem if present); no minimality/world-first/
priority claim. -/
set_option maxRecDepth 1000000
namespace V215CopyDyInit
open V69TrackA V209CopyTemplate V210CopySegment V211CopyInit V214CopyDy

theorem branch_chainDy :
    mrun branchStartMDy 145819 = branchFinalMDy ∧
    boundsOK branchStartMDy 145819 = true := by
  have c0 := checkChunk_spec V215ChunkB000.chunk
  have c1 := checkChunk_spec V215ChunkB001.chunk
  have h1 := compose c0 c1
  have c2 := checkChunk_spec V215ChunkB002.chunk
  have h2 := compose h1 c2
  have c3 := checkChunk_spec V215ChunkB003.chunk
  have h3 := compose h2 c3
  have c4 := checkChunk_spec V215ChunkB004.chunk
  have h4 := compose h3 c4
  have c5 := checkChunk_spec V215ChunkB005.chunk
  have h5 := compose h4 c5
  have c6 := checkChunk_spec V215ChunkB006.chunk
  have h6 := compose h5 c6
  have c7 := checkChunk_spec V215ChunkB007.chunk
  have h7 := compose h6 c7
  have c8 := checkChunk_spec V215ChunkB008.chunk
  have h8 := compose h7 c8
  have c9 := checkChunk_spec V215ChunkB009.chunk
  have h9 := compose h8 c9
  have c10 := checkChunk_spec V215ChunkB010.chunk
  have h10 := compose h9 c10
  have c11 := checkChunk_spec V215ChunkB011.chunk
  have h11 := compose h10 c11
  have c12 := checkChunk_spec V215ChunkB012.chunk
  have h12 := compose h11 c12
  have c13 := checkChunk_spec V215ChunkB013.chunk
  have h13 := compose h12 c13
  have c14 := checkChunk_spec V215ChunkB014.chunk
  have h14 := compose h13 c14
  exact h14

theorem branchStart_eqDy : branchInitMDy refFlipM = branchStartMDy := by
  decide +kernel

theorem ref_chunkDy : checkChunk refFinalM refFinalMDy 128 = true := by
  decide +kernel

theorem refStateDy_eq : refStateDy = decode refFinalMDy := by
  obtain ⟨hm, hb⟩ := checkChunk_spec ref_chunkDy
  unfold refStateDy
  rw [refState_eq, ← decode_mrun 128 refFinalM hb (by rfl), hm]

theorem branchStateDy_eq : branchStateDy = decode branchFinalMDy := by
  have hflip : flipStateDy (run initState 1200000) =
      decode branchStartMDy := by
    rw [← decode_refInitM,
      ← decode_mrun 1200000 refInitM ref_chain_flip.2 (by rfl),
      ref_chain_flip.1,
      ← decode_branchInitMDy, branchStart_eqDy]
  unfold branchStateDy
  rw [hflip, ← decode_mrun 145819 branchStartMDy branch_chainDy.2 (by rfl),
    branch_chainDy.1]

/-! ## Finite anchor checks (decide) -/

theorem branchFinalDy_pose :
    branchFinalMDy.x = -284 ∧ branchFinalMDy.y = -35 ∧
    branchFinalMDy.dir = 3 := by
  decide +kernel

theorem refFinalDy_pose :
    refFinalMDy.x = -284 ∧ refFinalMDy.y = -35 ∧ refFinalMDy.dir = 3 := by
  decide +kernel

theorem branch_templateDy : ∀ c ∈ foot88,
    (decode branchFinalMDy).col (-284 + c.1, -35 + c.2) = tpl88.col c := by
  decide +kernel

theorem ref_templateDy : ∀ c ∈ footRef88,
    (decode refFinalMDy).col (-284 + c.1, -35 + c.2) = tplRef88.col c := by
  decide +kernel

/-- Trace band cells x[-284,-264], y[-48,-37] (dy=-16). -/
def bandCellsDy : List Cell :=
  (List.range 21).flatMap fun i : Nat =>
    (List.range 12).map fun j : Nat => (-284 + (i : Int), -48 + (j : Int))

theorem bandCellsDy_mem_iff {c : Cell} :
    c ∈ bandCellsDy ↔ -284 ≤ c.1 ∧ c.1 ≤ -264 ∧ -48 ≤ c.2 ∧ c.2 ≤ -37 := by
  constructor
  · intro h
    simp only [bandCellsDy, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨i, hi, j, hj, hji⟩ := h
    have h1 : c.1 = -284 + (i : Int) := by rw [← hji]
    have h2 : c.2 = -48 + (j : Int) := by rw [← hji]
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    simp only [bandCellsDy, List.mem_flatMap, List.mem_range, List.mem_map]
    have e1 : ((c.1 + 284).toNat : Int) = c.1 + 284 :=
      Int.toNat_of_nonneg (by omega)
    have e2 : ((c.2 + 48).toNat : Int) = c.2 + 48 :=
      Int.toNat_of_nonneg (by omega)
    refine ⟨(c.1 + 284).toNat, by omega, (c.2 + 48).toNat, by omega, ?_⟩
    exact Prod.ext (by omega) (by omega)

theorem bandCellsDy_inWin : ∀ c ∈ bandCellsDy, inWin c.1 c.2 := by
  intro c hc
  obtain ⟨h1, h2, h3, h4⟩ := bandCellsDy_mem_iff.mp hc
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Profile window cells (absolute): dx[-4,8], dy[-14,0] rel.
re-anchor (-284,-35). -/
def profWindowCellsDy : List Cell :=
  (List.range 13).flatMap fun i : Nat =>
    (List.range 15).map fun j : Nat => (-288 + (i : Int), -49 + (j : Int))

theorem profWindowCellsDy_mem_iff {c : Cell} :
    c ∈ profWindowCellsDy ↔
    -288 ≤ c.1 ∧ c.1 ≤ -276 ∧ -49 ≤ c.2 ∧ c.2 ≤ -35 := by
  constructor
  · intro h
    simp only [profWindowCellsDy, List.mem_flatMap, List.mem_range,
      List.mem_map] at h
    obtain ⟨i, hi, j, hj, hji⟩ := h
    have h1 : c.1 = -288 + (i : Int) := by rw [← hji]
    have h2 : c.2 = -49 + (j : Int) := by rw [← hji]
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    simp only [profWindowCellsDy, List.mem_flatMap, List.mem_range,
      List.mem_map]
    have e1 : ((c.1 + 288).toNat : Int) = c.1 + 288 :=
      Int.toNat_of_nonneg (by omega)
    have e2 : ((c.2 + 49).toNat : Int) = c.2 + 49 :=
      Int.toNat_of_nonneg (by omega)
    refine ⟨(c.1 + 288).toNat, by omega, (c.2 + 49).toNat, by omega, ?_⟩
    exact Prod.ext (by omega) (by omega)

theorem profWindowCellsDy_inWin : ∀ c ∈ profWindowCellsDy, inWin c.1 c.2 := by
  intro c hc
  obtain ⟨h1, h2, h3, h4⟩ := profWindowCellsDy_mem_iff.mp hc
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- profA88 cells in absolute coordinates at (-284,-35). -/
def profCellsAbsDy : List Cell :=
  profA88.map fun c => (-284 + c.1, -35 + c.2)

theorem profCellsAbsDy_inWin : ∀ c ∈ profCellsAbsDy, inWin c.1 c.2 := by
  intro c hc
  have hall : (profCellsAbsDy.all fun c => decide (inWin c.1 c.2)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall c hc)

/-- The re-anchor diff mask is supported inside the trace band. -/
theorem diff_bandDy :
    (branchFinalMDy.mask ^^^ refFinalMDy.mask) &&& maskOfCells bandCellsDy =
      branchFinalMDy.mask ^^^ refFinalMDy.mask := by
  decide +kernel

/-- The re-anchor diff mask restricted to the profile window is
exactly profA88 (absolute). -/
theorem diff_profDy :
    (branchFinalMDy.mask ^^^ refFinalMDy.mask) &&&
        maskOfCells profWindowCellsDy =
      maskOfCells profCellsAbsDy := by
  decide +kernel

theorem diff_bit_of_neDy {c : Cell} (hc : inWin c.1 c.2)
    (hne : (decode branchFinalMDy).col c ≠ (decode refFinalMDy).col c) :
    (branchFinalMDy.mask ^^^ refFinalMDy.mask).testBit (idxOf c.1 c.2) =
      true := by
  rw [decode_col_inWin _ hc, decode_col_inWin _ hc] at hne
  rw [Nat.testBit_xor]
  cases hb : branchFinalMDy.mask.testBit (idxOf c.1 c.2) <;>
    cases hr : refFinalMDy.mask.testBit (idxOf c.1 c.2) <;>
    simp_all

/-! ## Initial invariant at the dy=-16 re-anchor -/

/-- **Initial Inv88At, dy=-16 south slot**: branch state (flip
(-269,-47),(-267,-46),(-268,-44) at t=1200000, re-anchor
t=1345819) against reference state (refState + 128 steps,
t=1345551), all fields proved. -/
theorem initial_inv88At_dy16 :
    Inv88At branchStateDy refStateDy (-284) (-35) := by
  rw [branchStateDy_eq, refStateDy_eq]
  obtain ⟨bx, byy, bd⟩ := branchFinalDy_pose
  obtain ⟨rx, ry, rd⟩ := refFinalDy_pose
  refine ⟨?_, ?_, ?_, ?_, by omega, branch_templateDy, ref_templateDy, ?_, ?_⟩
  · show (decode branchFinalMDy).pos = (-284, -35)
    simp [decode, bx, byy]
  · show (decode refFinalMDy).pos = (-284, -35)
    simp [decode, rx, ry]
  · show (decode branchFinalMDy).dir = 3
    simp [decode, bd]
  · show (decode refFinalMDy).dir = 3
    simp [decode, rd]
  · -- containment: band y[-48,-37], x[-284,-264]
    intro c hne
    by_cases hc : inWin c.1 c.2
    · have hbit := diff_bit_of_neDy hc hne
      have hband : (maskOfCells bandCellsDy).testBit (idxOf c.1 c.2) =
          true := by
        have h : ((branchFinalMDy.mask ^^^ refFinalMDy.mask) &&&
            maskOfCells bandCellsDy).testBit (idxOf c.1 c.2) =
            (branchFinalMDy.mask ^^^ refFinalMDy.mask).testBit
              (idxOf c.1 c.2) :=
          congrArg (fun m => m.testBit (idxOf c.1 c.2)) diff_bandDy
        rw [Nat.testBit_and, hbit] at h
        simpa using h.symm
      rw [mask_testBit_mem hc bandCellsDy_inWin] at hband
      have hmem : c ∈ bandCellsDy := of_decide_eq_true hband
      obtain ⟨h1, h2, h3, h4⟩ := bandCellsDy_mem_iff.mp hmem
      exact ⟨by omega, by omega, h1, h2⟩
    · exfalso
      apply hne
      have h1 : (decode branchFinalMDy).col c = false := by simp [decode, hc]
      have h2 : (decode refFinalMDy).col c = false := by simp [decode, hc]
      rw [h1, h2]
  · -- profile profA88 in window rel. (-284,-35)
    intro c h1 h2 h3 h4
    have hcwin : inWin c.1 c.2 := ⟨by omega, by omega, by omega, by omega⟩
    have hcmem : c ∈ profWindowCellsDy :=
      profWindowCellsDy_mem_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
    have hwinbit : (maskOfCells profWindowCellsDy).testBit (idxOf c.1 c.2) =
        true := by
      rw [mask_testBit_mem hcwin profWindowCellsDy_inWin,
        decide_eq_true hcmem]
    have hprofbit : (maskOfCells profCellsAbsDy).testBit (idxOf c.1 c.2) =
        decide ((c.1 - -284, c.2 - -35) ∈ profA88) := by
      rw [mask_testBit_mem hcwin profCellsAbsDy_inWin]
      apply decide_eq_decide.mpr
      simp only [profCellsAbsDy, List.mem_map]
      constructor
      · rintro ⟨d, hd, hde⟩
        have e1 : -284 + d.1 = c.1 := congrArg Prod.fst hde
        have e2 : -35 + d.2 = c.2 := congrArg Prod.snd hde
        have he : (c.1 - -284, c.2 - -35) = d :=
          Prod.ext (by omega) (by omega)
        rw [he]; exact hd
      · intro hd
        exact ⟨(c.1 - -284, c.2 - -35), hd,
          Prod.ext (by omega) (by omega)⟩
    have hdiffbit : (branchFinalMDy.mask ^^^ refFinalMDy.mask).testBit
        (idxOf c.1 c.2) =
        decide ((c.1 - -284, c.2 - -35) ∈ profA88) := by
      have h : ((branchFinalMDy.mask ^^^ refFinalMDy.mask) &&&
            maskOfCells profWindowCellsDy).testBit (idxOf c.1 c.2) =
          (maskOfCells profCellsAbsDy).testBit (idxOf c.1 c.2) :=
        congrArg (fun m => m.testBit (idxOf c.1 c.2)) diff_profDy
      rw [Nat.testBit_and, hwinbit, Bool.and_true, hprofbit] at h
      exact h
    constructor
    · intro hne
      have hbit := diff_bit_of_neDy hcwin hne
      rw [hdiffbit] at hbit
      exact of_decide_eq_true hbit
    · intro hmem
      intro heq
      have hbit : (branchFinalMDy.mask ^^^ refFinalMDy.mask).testBit
          (idxOf c.1 c.2) = false := by
        have hbits : branchFinalMDy.mask.testBit (idxOf c.1 c.2) =
            refFinalMDy.mask.testBit (idxOf c.1 c.2) := by
          rw [← decode_col_inWin _ hcwin, ← decode_col_inWin _ hcwin]
          exact heq
        rw [Nat.testBit_xor]
        cases hb : branchFinalMDy.mask.testBit (idxOf c.1 c.2) <;>
          cases hr : refFinalMDy.mask.testBit (idxOf c.1 c.2) <;> simp_all
      rw [hdiffbit, decide_eq_true hmem] at hbit
      exact absurd hbit (by decide)

#print axioms initial_inv88At_dy16
#print axioms branch_chainDy
end V215CopyDyInit
