import V211CopySegPrem
import V214CopyDy
import V211CopyClosure
import V215CopyDyInit

/-! v215-A: SegPremAt at every lap for the south dy=-16 copy slot,
and copy permanence at ay=-35.

Mechanism: Aether-254's copy-type joint; 19-black spiral:
blueprint202609 (attribution required); external lap proof
offroad-ant Langton19 (MIT, via V211CopySegPrem); aggregation
nasqret.  No minimality, world-first, priority or complete-
originality claim.  No incomplete proofs, no native evaluation.
No posting/push.

Re-anchoring (v214): A_dy = (-284-4j,-35) even, (-285-4j,-35)
odd; reference states evenStateDy j = run (evenState j) 128,
oddStateDy j = run (oddState j) 128.  The segment word from
B_dy is the rotation of the v211 lap word by 128 steps:
  W88rot  = (W88 j).drop 128 ++ Wref152 ++ (W152 j).take 32,
  W152rot = (W152 j).drop 128 ++ Wref88 ++ (W88 (j+1)).take 32,
with the same lengths L88 = 18503+256j, L152 = 18689+256j.
Drop-128 decompositions: (W88 j).drop 128 = V.drop 8 ++
reps (54+j) ++ (w6-side tail of W88); (W152 j).drop 128 =
V.drop 27 ++ V ++ reps (55+j) ++ (w2-side tail); similarly
W152prev.  Band localisation for the south band (own
y[-48,-37], external y[-53,-42]) is re-derived componentwise
from the v211 ev boundary lemmas: the head drop-8/drop-27 (and
first V for 152) gives the seg88/seg152 cells, the south-wall
reps-east component is east (x >= -267 external), every other
component is outside the band by its ev bounds.  Anchor
templates at ay=-35 by the same visit-list phase propagation
as v211 ext_evenA_black_S88/ext_oddA_black_S152, with rotated
segment phases; the reference-part words at the dy anchors are
Wref88/Wref152 because (W88 j).drop 32 = Wref88 ++ (drop-128
remainder) and (W152 j).drop 32 = Wref152 ++ (drop-128
remainder) as lists. -/
namespace V215CopyDySegPrem
open V69TrackA V209CopyTemplate V210CopySegment V211CopySegPrem
  V214CopyDy V211CopyClosure V215CopyDyInit
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-! ## Rotated segment words (decomposed form) -/

/-- Tail of (W88 j).drop 128 after the head V.drop 8. -/
def rest88rot (j : Nat) : List Bool :=
  Langton.reps (54 + j) ++ (Langton.w6 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps (66 + j) ++ (Langton.w7 ++ (Langton.reps (69 + j) ++ (Langton.w1 ++ (Langton.reps (69 + j) ++ (Langton.w0 ++ (Langton.reps (69 + j) ++ (Langton.w1 ++ (Langton.reps (69 + j) ++ (Langton.w2 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps 5 ++ (Langton.V.take 27)))))))))))))))))

/-- Rest of W88rot after its head V.drop 8 (segment tail plus
Wref152 plus the first 32 steps of W152). -/
def rest88rotFull (j : Nat) : List Bool :=
  Langton.reps (54 + j) ++ (Langton.w6 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps (66 + j) ++ (Langton.w7 ++ (Langton.reps (69 + j) ++ (Langton.w1 ++ (Langton.reps (69 + j) ++ (Langton.w0 ++ (Langton.reps (69 + j) ++ (Langton.w1 ++ (Langton.reps (69 + j) ++ (Langton.w2 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps 5 ++ (Langton.V.take 27 ++ (Wref152 ++ (Langton.V.drop 27 ++ (Langton.V.take 27))))))))))))))))))))

/-- Rotated even segment word, B_dy -> oddDy. -/
def W88rot (j : Nat) : List Bool :=
  Langton.V.drop 8 ++ rest88rotFull j

/-- Rotated odd segment word, B_oddDy -> evenNextDy. -/
def W152rot (j : Nat) : List Bool :=
  Langton.V.drop 27 ++ (Langton.V ++ (Langton.reps (55 + j) ++ (Langton.w2 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps (68 + j) ++ (Langton.w3 ++ (Langton.reps (69 + j) ++ (Langton.w4 ++ (Langton.reps (69 + j) ++ (Langton.w5 ++ (Langton.reps (69 + j) ++ (Langton.w4 ++ (Langton.reps (69 + j) ++ (Langton.w6 ++ (Langton.reps (72 + j) ++ (([] : List Bool) ++ (Langton.reps 5 ++ (Langton.V.take 8 ++ (Wref88 ++ (Langton.V.drop 8 ++ (Langton.V.take 8))))))))))))))))))))))

/-- Rotated previous-odd segment word, B_prevOddDy -> evenDy. -/
def W152prevRot (j : Nat) : List Bool :=
  Langton.V.drop 27 ++ (Langton.V ++ (Langton.reps (54 + j) ++ (Langton.w2 ++ (Langton.reps (70 + j) ++ (([] : List Bool) ++ (Langton.reps (67 + j) ++ (Langton.w3 ++ (Langton.reps (68 + j) ++ (Langton.w4 ++ (Langton.reps (68 + j) ++ (Langton.w5 ++ (Langton.reps (68 + j) ++ (Langton.w4 ++ (Langton.reps (68 + j) ++ (Langton.w6 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps 5 ++ (Langton.V.take 8 ++ (Wref88 ++ (Langton.V.drop 8 ++ (Langton.V.take 8))))))))))))))))))))))

/-! ## Word decomposition helpers -/

theorem reps_add4 (n : Nat) :
    Langton.reps (n + 4) =
      Langton.V ++ Langton.V ++ Langton.V ++ Langton.V ++
        Langton.reps n := by
  rw [show n + 4 = (n + 3) + 1 by omega, reps_succ,
    show n + 3 = (n + 2) + 1 by omega, reps_succ,
    show n + 2 = (n + 1) + 1 by omega, reps_succ, reps_succ]
  simp only [List.append_assoc]

theorem drop_append_eq {a b : List Bool} {n m : Nat}
    (h : a.length = n) : (a ++ b).drop (n + m) = b.drop m := by
  rw [List.drop_append, h, List.drop_of_length_le (by omega)]
  simp

theorem take_append_eq {a b : List Bool} {n m : Nat}
    (h : a.length = n) : (a ++ b).take (n + m) = a ++ b.take m := by
  rw [List.take_append, h, List.take_of_length_le (by omega)]
  simp

/-- (W88 j).drop 128 decomposition (head form, arbitrary tail). -/
theorem drop128_W88head (j : Nat) (tail : List Bool) :
    ((Langton.V.drop 8 ++ Langton.reps (58 + j) ++ tail).drop 128) =
      Langton.V.drop 8 ++ Langton.reps (54 + j) ++ tail := by
  have hW : Langton.V.drop 8 ++ Langton.reps (58 + j) ++ tail =
      (Langton.V.drop 8 ++ Langton.V ++ Langton.V ++ Langton.V ++
        Langton.V.take 8) ++
        (Langton.V.drop 8 ++ Langton.reps (54 + j) ++ tail) := by
    rw [show 58 + j = (54 + j) + 4 by omega, reps_add4]
    have hpre : Langton.V.drop 8 ++ Langton.V ++ Langton.V ++ Langton.V ++
        Langton.V =
        (Langton.V.drop 8 ++ Langton.V ++ Langton.V ++ Langton.V ++
          Langton.V.take 8) ++ Langton.V.drop 8 := by
      decide +kernel
    simp only [← List.append_assoc]
    rw [show Langton.V.drop 8 ++ Langton.V ++ Langton.V ++ Langton.V ++
        Langton.V ++ Langton.reps (54 + j) ++ tail =
        (Langton.V.drop 8 ++ Langton.V ++ Langton.V ++ Langton.V ++
          Langton.V) ++ (Langton.reps (54 + j) ++ tail) by
      simp only [List.append_assoc]]
    rw [hpre]
    simp only [List.append_assoc]
  rw [hW]
  have h := drop_append_eq (a := Langton.V.drop 8 ++ Langton.V ++
    Langton.V ++ Langton.V ++ Langton.V.take 8)
    (b := Langton.V.drop 8 ++ Langton.reps (54 + j) ++ tail)
    (n := 128) (m := 0) (by decide +kernel)
  simpa using h

/-- (W88 j).drop 32 = Wref88 ++ (drop-128 remainder). -/
theorem drop32_W88head (j : Nat) (tail : List Bool) :
    ((Langton.V.drop 8 ++ Langton.reps (58 + j) ++ tail).drop 32) =
      Wref88 ++ (Langton.V.drop 8 ++ Langton.reps (54 + j) ++ tail) := by
  have hW : Langton.V.drop 8 ++ Langton.reps (58 + j) ++ tail =
      (Langton.V.drop 8 ++ Langton.V.take 8) ++
        (Langton.V.drop 8 ++ Langton.V ++ Langton.V ++ Langton.V ++
          Langton.reps (54 + j) ++ tail) := by
    rw [show 58 + j = (54 + j) + 4 by omega, reps_add4]
    have hpre : Langton.V.drop 8 ++ Langton.V =
        (Langton.V.drop 8 ++ Langton.V.take 8) ++ Langton.V.drop 8 := by
      decide +kernel
    simp only [← List.append_assoc]
    rw [show Langton.V.drop 8 ++ Langton.V ++ Langton.V ++ Langton.V ++
        Langton.V ++ Langton.reps (54 + j) ++ tail =
        (Langton.V.drop 8 ++ Langton.V) ++
          (Langton.V ++ Langton.V ++ Langton.V ++
            Langton.reps (54 + j) ++ tail) by
      simp only [List.append_assoc]]
    rw [hpre]
    simp only [List.append_assoc]
  rw [hW]
  have h := drop_append_eq (a := Langton.V.drop 8 ++ Langton.V.take 8)
    (b := Langton.V.drop 8 ++ Langton.V ++ Langton.V ++ Langton.V ++
      Langton.reps (54 + j) ++ tail)
    (n := 32) (m := 0) (by decide +kernel)
  rw [show (32 : Nat) = 32 + 0 from rfl, h]
  simp only [List.drop_zero]
  have hpre2 : Langton.V.drop 8 ++ Langton.V ++ Langton.V ++ Langton.V =
      Wref88 ++ Langton.V.drop 8 := by
    unfold Wref88
    decide +kernel
  simp only [← List.append_assoc]
  rw [show Langton.V.drop 8 ++ Langton.V ++ Langton.V ++ Langton.V ++
      Langton.reps (54 + j) ++ tail =
      (Langton.V.drop 8 ++ Langton.V ++ Langton.V ++ Langton.V) ++
        (Langton.reps (54 + j) ++ tail) by
    simp only [List.append_assoc]]
  rw [hpre2]
  simp only [List.append_assoc]

theorem take32_W88head (j : Nat) (tail : List Bool) :
    ((Langton.V.drop 8 ++ Langton.reps (58 + j) ++ tail).take 32) =
      Langton.V.drop 8 ++ Langton.V.take 8 := by
  have hW : Langton.V.drop 8 ++ Langton.reps (58 + j) ++ tail =
      (Langton.V.drop 8 ++ Langton.V.take 8) ++
        (Langton.V.drop 8 ++ Langton.reps (57 + j) ++ tail) := by
    rw [show 58 + j = (57 + j) + 1 by omega, reps_succ]
    have hpre : Langton.V.drop 8 ++ Langton.V =
        (Langton.V.drop 8 ++ Langton.V.take 8) ++ Langton.V.drop 8 := by
      decide +kernel
    simp only [← List.append_assoc]
    rw [show Langton.V.drop 8 ++ Langton.V ++ Langton.reps (57 + j) ++
        tail =
        (Langton.V.drop 8 ++ Langton.V) ++
          (Langton.reps (57 + j) ++ tail) by
      simp only [List.append_assoc]]
    rw [hpre]
    simp only [List.append_assoc]
  rw [hW]
  have h := take_append_eq (a := Langton.V.drop 8 ++ Langton.V.take 8)
    (b := Langton.V.drop 8 ++ Langton.reps (57 + j) ++ tail)
    (n := 32) (m := 0) (by decide +kernel)
  simpa using h

/-- (W152 j).drop 128 / (W152prev j).drop 128 head form:
drop27 ++ V ++ reps (k+4+j) ++ tail, k = 55 (152) / 54 (prev). -/
theorem drop128_W152head (k j : Nat) (tail : List Bool) :
    ((Langton.V.drop 27 ++ Langton.V ++ Langton.reps (k + 4 + j) ++
      tail).drop 128) =
      Langton.V.drop 27 ++ Langton.V ++ Langton.reps (k + j) ++ tail := by
  have hW : Langton.V.drop 27 ++ Langton.V ++
        Langton.reps (k + 4 + j) ++ tail =
      (Langton.V.drop 27 ++ Langton.V ++ Langton.V ++ Langton.V ++
        Langton.V.take 27) ++
        (Langton.V.drop 27 ++ Langton.V ++ Langton.reps (k + j) ++
          tail) := by
    rw [show k + 4 + j = (k + j) + 4 by omega, reps_add4]
    have hpre : Langton.V.drop 27 ++ Langton.V ++ Langton.V ++
        Langton.V ++ Langton.V =
        (Langton.V.drop 27 ++ Langton.V ++ Langton.V ++ Langton.V ++
          Langton.V.take 27) ++ Langton.V.drop 27 := by
      decide +kernel
    simp only [← List.append_assoc]
    rw [show Langton.V.drop 27 ++ Langton.V ++ Langton.V ++ Langton.V ++
        Langton.V ++ Langton.V ++ Langton.reps (k + j) ++ tail =
        (Langton.V.drop 27 ++ Langton.V ++ Langton.V ++ Langton.V ++
          Langton.V) ++
          (Langton.V ++ Langton.reps (k + j) ++ tail) by
      simp only [List.append_assoc]]
    rw [hpre]
    simp only [List.append_assoc]
  rw [hW]
  have h := drop_append_eq (a := Langton.V.drop 27 ++ Langton.V ++
    Langton.V ++ Langton.V ++ Langton.V.take 27)
    (b := Langton.V.drop 27 ++ Langton.V ++ Langton.reps (k + j) ++ tail)
    (n := 128) (m := 0) (by decide +kernel)
  simpa using h

/-- (W152 j).drop 32 = Wref152 ++ (drop-128 remainder), head form. -/
theorem drop32_W152head (k j : Nat) (tail : List Bool) :
    ((Langton.V.drop 27 ++ Langton.V ++ Langton.reps (k + 4 + j) ++
      tail).drop 32) =
      Wref152 ++ (Langton.V.drop 27 ++ Langton.V ++
        Langton.reps (k + j) ++ tail) := by
  have hW : Langton.V.drop 27 ++ Langton.V ++
        Langton.reps (k + 4 + j) ++ tail =
      (Langton.V.drop 27 ++ Langton.V.take 27) ++
        (Langton.V.drop 27 ++ Langton.V ++ Langton.V ++ Langton.V ++
          Langton.V ++ Langton.reps (k + j) ++ tail) := by
    rw [show k + 4 + j = (k + j) + 4 by omega, reps_add4]
    have hpre : Langton.V.drop 27 ++ Langton.V =
        (Langton.V.drop 27 ++ Langton.V.take 27) ++
          Langton.V.drop 27 := by
      decide +kernel
    simp only [← List.append_assoc]
    rw [show Langton.V.drop 27 ++ Langton.V ++ Langton.V ++ Langton.V ++
        Langton.V ++ Langton.V ++ Langton.reps (k + j) ++ tail =
        (Langton.V.drop 27 ++ Langton.V) ++
          (Langton.V ++ Langton.V ++ Langton.V ++ Langton.V ++
            Langton.reps (k + j) ++ tail) by
      simp only [List.append_assoc]]
    rw [hpre]
    simp only [List.append_assoc]
  rw [hW]
  have h := drop_append_eq (a := Langton.V.drop 27 ++ Langton.V.take 27)
    (b := Langton.V.drop 27 ++ Langton.V ++ Langton.V ++ Langton.V ++
      Langton.V ++ Langton.reps (k + j) ++ tail)
    (n := 32) (m := 0) (by decide +kernel)
  rw [show (32 : Nat) = 32 + 0 from rfl, h]
  simp only [List.drop_zero]
  have hpre2 : Langton.V.drop 27 ++ Langton.V ++ Langton.V ++
      Langton.V =
      Wref152 ++ Langton.V.drop 27 := by
    unfold Wref152
    decide +kernel
  simp only [← List.append_assoc]
  rw [show Langton.V.drop 27 ++ Langton.V ++ Langton.V ++ Langton.V ++
      Langton.V ++ Langton.reps (k + j) ++ tail =
      (Langton.V.drop 27 ++ Langton.V ++ Langton.V ++ Langton.V) ++
        (Langton.V ++ Langton.reps (k + j) ++ tail) by
    simp only [List.append_assoc]]
  rw [hpre2]
  simp only [List.append_assoc]

theorem take32_W152head (tail : List Bool) :
    ((Langton.V.drop 27 ++ Langton.V ++ tail).take 32) =
      Langton.V.drop 27 ++ Langton.V.take 27 := by
  have hW : Langton.V.drop 27 ++ Langton.V ++ tail =
      (Langton.V.drop 27 ++ Langton.V.take 27) ++
        (Langton.V.drop 27 ++ tail) := by
    have hpre : Langton.V.drop 27 ++ Langton.V =
        (Langton.V.drop 27 ++ Langton.V.take 27) ++
          Langton.V.drop 27 := by
      decide +kernel
    simp only [← List.append_assoc]
    rw [show Langton.V.drop 27 ++ Langton.V ++ tail =
        (Langton.V.drop 27 ++ Langton.V) ++ tail by
      simp only [List.append_assoc]]
    rw [hpre]
  rw [hW]
  have h := take_append_eq (a := Langton.V.drop 27 ++ Langton.V.take 27)
    (b := Langton.V.drop 27 ++ tail)
    (n := 32) (m := 0) (by decide +kernel)
  simpa using h

theorem take128_W88head (j : Nat) (tail : List Bool) :
    ((Langton.V.drop 8 ++ Langton.reps (58 + j) ++ tail).take 128) =
      Langton.V.drop 8 ++ Langton.V ++ Langton.V ++ Langton.V ++
        Langton.V.take 8 := by
  have hW : Langton.V.drop 8 ++ Langton.reps (58 + j) ++ tail =
      (Langton.V.drop 8 ++ Langton.V ++ Langton.V ++ Langton.V ++
        Langton.V.take 8) ++
        (Langton.V.drop 8 ++ Langton.reps (54 + j) ++ tail) := by
    rw [show 58 + j = (54 + j) + 4 by omega, reps_add4]
    have hpre : Langton.V.drop 8 ++ Langton.V ++ Langton.V ++ Langton.V ++
        Langton.V =
        (Langton.V.drop 8 ++ Langton.V ++ Langton.V ++ Langton.V ++
          Langton.V.take 8) ++ Langton.V.drop 8 := by
      decide +kernel
    simp only [← List.append_assoc]
    rw [show Langton.V.drop 8 ++ Langton.V ++ Langton.V ++ Langton.V ++
        Langton.V ++ Langton.reps (54 + j) ++ tail =
        (Langton.V.drop 8 ++ Langton.V ++ Langton.V ++ Langton.V ++
          Langton.V) ++ (Langton.reps (54 + j) ++ tail) by
      simp only [List.append_assoc]]
    rw [hpre]
    simp only [List.append_assoc]
  rw [hW]
  have h := take_append_eq (a := Langton.V.drop 8 ++ Langton.V ++
    Langton.V ++ Langton.V ++ Langton.V.take 8)
    (b := Langton.V.drop 8 ++ Langton.reps (54 + j) ++ tail)
    (n := 128) (m := 0) (by decide +kernel)
  simpa using h

theorem take128_W152head (k j : Nat) (tail : List Bool) :
    ((Langton.V.drop 27 ++ Langton.V ++ Langton.reps (k + 4 + j) ++
      tail).take 128) =
      Langton.V.drop 27 ++ Langton.V ++ Langton.V ++ Langton.V ++
        Langton.V.take 27 := by
  have hW : Langton.V.drop 27 ++ Langton.V ++
        Langton.reps (k + 4 + j) ++ tail =
      (Langton.V.drop 27 ++ Langton.V ++ Langton.V ++ Langton.V ++
        Langton.V.take 27) ++
        (Langton.V.drop 27 ++ Langton.V ++ Langton.reps (k + j) ++
          tail) := by
    rw [show k + 4 + j = (k + j) + 4 by omega, reps_add4]
    have hpre : Langton.V.drop 27 ++ Langton.V ++ Langton.V ++
        Langton.V ++ Langton.V =
        (Langton.V.drop 27 ++ Langton.V ++ Langton.V ++ Langton.V ++
          Langton.V.take 27) ++ Langton.V.drop 27 := by
      decide +kernel
    simp only [← List.append_assoc]
    rw [show Langton.V.drop 27 ++ Langton.V ++ Langton.V ++ Langton.V ++
        Langton.V ++ Langton.V ++ Langton.reps (k + j) ++ tail =
        (Langton.V.drop 27 ++ Langton.V ++ Langton.V ++ Langton.V ++
          Langton.V) ++
          (Langton.V ++ Langton.reps (k + j) ++ tail) by
      simp only [List.append_assoc]]
    rw [hpre]
    simp only [List.append_assoc]
  rw [hW]
  have h := take_append_eq (a := Langton.V.drop 27 ++ Langton.V ++
    Langton.V ++ Langton.V ++ Langton.V.take 27)
    (b := Langton.V.drop 27 ++ Langton.V ++ Langton.reps (k + j) ++ tail)
    (n := 128) (m := 0) (by decide +kernel)
  simpa using h

/-! ## Rotated words = drop-128 rotations; lengths; fin -/

theorem drop128_W88 (j : Nat) :
    (W88 j).drop 128 = Langton.V.drop 8 ++ rest88rot j := by
  unfold W88 rest88rot
  show ((Langton.V.drop 8 ++ Langton.reps (58 + j) ++ (Langton.w6 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps (66 + j) ++ (Langton.w7 ++ (Langton.reps (69 + j) ++ (Langton.w1 ++ (Langton.reps (69 + j) ++ (Langton.w0 ++ (Langton.reps (69 + j) ++ (Langton.w1 ++ (Langton.reps (69 + j) ++ (Langton.w2 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps 5 ++ (Langton.V.take 27)))))))))))))))))).drop 128) =
    Langton.V.drop 8 ++ Langton.reps (54 + j) ++ (Langton.w6 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps (66 + j) ++ (Langton.w7 ++ (Langton.reps (69 + j) ++ (Langton.w1 ++ (Langton.reps (69 + j) ++ (Langton.w0 ++ (Langton.reps (69 + j) ++ (Langton.w1 ++ (Langton.reps (69 + j) ++ (Langton.w2 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps 5 ++ (Langton.V.take 27)))))))))))))))))
  exact drop128_W88head j _

theorem drop32_W88 (j : Nat) :
    (W88 j).drop 32 =
      Wref88 ++ (Langton.V.drop 8 ++ rest88rot j) := by
  unfold W88 rest88rot
  show ((Langton.V.drop 8 ++ Langton.reps (58 + j) ++ (Langton.w6 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps (66 + j) ++ (Langton.w7 ++ (Langton.reps (69 + j) ++ (Langton.w1 ++ (Langton.reps (69 + j) ++ (Langton.w0 ++ (Langton.reps (69 + j) ++ (Langton.w1 ++ (Langton.reps (69 + j) ++ (Langton.w2 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps 5 ++ (Langton.V.take 27)))))))))))))))))).drop 32) =
    Wref88 ++ (Langton.V.drop 8 ++ Langton.reps (54 + j) ++ (Langton.w6 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps (66 + j) ++ (Langton.w7 ++ (Langton.reps (69 + j) ++ (Langton.w1 ++ (Langton.reps (69 + j) ++ (Langton.w0 ++ (Langton.reps (69 + j) ++ (Langton.w1 ++ (Langton.reps (69 + j) ++ (Langton.w2 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps 5 ++ (Langton.V.take 27))))))))))))))))))
  exact drop32_W88head j _

theorem take32_W88 (j : Nat) :
    (W88 j).take 32 = Langton.V.drop 8 ++ Langton.V.take 8 := by
  unfold W88
  show ((Langton.V.drop 8 ++ Langton.reps (58 + j) ++ (Langton.w6 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps (66 + j) ++ (Langton.w7 ++ (Langton.reps (69 + j) ++ (Langton.w1 ++ (Langton.reps (69 + j) ++ (Langton.w0 ++ (Langton.reps (69 + j) ++ (Langton.w1 ++ (Langton.reps (69 + j) ++ (Langton.w2 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps 5 ++ (Langton.V.take 27)))))))))))))))))).take 32) =
    Langton.V.drop 8 ++ Langton.V.take 8
  exact take32_W88head j _

theorem take128_W88 (j : Nat) :
    (W88 j).take 128 =
      Langton.V.drop 8 ++ Langton.V ++ Langton.V ++ Langton.V ++
        Langton.V.take 8 := by
  unfold W88
  show ((Langton.V.drop 8 ++ Langton.reps (58 + j) ++ (Langton.w6 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps (66 + j) ++ (Langton.w7 ++ (Langton.reps (69 + j) ++ (Langton.w1 ++ (Langton.reps (69 + j) ++ (Langton.w0 ++ (Langton.reps (69 + j) ++ (Langton.w1 ++ (Langton.reps (69 + j) ++ (Langton.w2 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps 5 ++ (Langton.V.take 27)))))))))))))))))).take 128) =
    Langton.V.drop 8 ++ Langton.V ++ Langton.V ++ Langton.V ++ Langton.V.take 8
  exact take128_W88head j _

theorem drop128_W152 (j : Nat) :
    (W152 j).drop 128 =
      Langton.V.drop 27 ++ Langton.V ++ Langton.reps (55 + j) ++
        (Langton.w2 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++
        (Langton.reps (68 + j) ++ (Langton.w3 ++
        (Langton.reps (69 + j) ++ (Langton.w4 ++
        (Langton.reps (69 + j) ++ (Langton.w5 ++
        (Langton.reps (69 + j) ++ (Langton.w4 ++
        (Langton.reps (69 + j) ++ (Langton.w6 ++
        (Langton.reps (72 + j) ++ (([] : List Bool) ++
        (Langton.reps 5 ++ Langton.V.take 8)))))))))))))))) := by
  unfold W152
  show ((Langton.V.drop 27 ++ Langton.V ++ Langton.reps (55 + 4 + j) ++ (Langton.w2 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps (68 + j) ++ (Langton.w3 ++ (Langton.reps (69 + j) ++ (Langton.w4 ++ (Langton.reps (69 + j) ++ (Langton.w5 ++ (Langton.reps (69 + j) ++ (Langton.w4 ++ (Langton.reps (69 + j) ++ (Langton.w6 ++ (Langton.reps (72 + j) ++ (([] : List Bool) ++ (Langton.reps 5 ++ (Langton.V.take 8)))))))))))))))))).drop 128) =
    Langton.V.drop 27 ++ Langton.V ++ Langton.reps (55 + j) ++ (Langton.w2 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps (68 + j) ++ (Langton.w3 ++ (Langton.reps (69 + j) ++ (Langton.w4 ++ (Langton.reps (69 + j) ++ (Langton.w5 ++ (Langton.reps (69 + j) ++ (Langton.w4 ++ (Langton.reps (69 + j) ++ (Langton.w6 ++ (Langton.reps (72 + j) ++ (([] : List Bool) ++ (Langton.reps 5 ++ (Langton.V.take 8)))))))))))))))))
  exact drop128_W152head 55 j _

theorem drop32_W152 (j : Nat) :
    (W152 j).drop 32 =
      Wref152 ++ ((W152 j).drop 128) := by
  rw [drop128_W152]
  unfold W152
  show ((Langton.V.drop 27 ++ Langton.V ++ Langton.reps (55 + 4 + j) ++ (Langton.w2 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps (68 + j) ++ (Langton.w3 ++ (Langton.reps (69 + j) ++ (Langton.w4 ++ (Langton.reps (69 + j) ++ (Langton.w5 ++ (Langton.reps (69 + j) ++ (Langton.w4 ++ (Langton.reps (69 + j) ++ (Langton.w6 ++ (Langton.reps (72 + j) ++ (([] : List Bool) ++ (Langton.reps 5 ++ (Langton.V.take 8)))))))))))))))))).drop 32) =
    Wref152 ++ (Langton.V.drop 27 ++ Langton.V ++ Langton.reps (55 + j) ++ (Langton.w2 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps (68 + j) ++ (Langton.w3 ++ (Langton.reps (69 + j) ++ (Langton.w4 ++ (Langton.reps (69 + j) ++ (Langton.w5 ++ (Langton.reps (69 + j) ++ (Langton.w4 ++ (Langton.reps (69 + j) ++ (Langton.w6 ++ (Langton.reps (72 + j) ++ (([] : List Bool) ++ (Langton.reps 5 ++ (Langton.V.take 8))))))))))))))))))
  exact drop32_W152head 55 j _

theorem take32_W152 (j : Nat) :
    (W152 j).take 32 = Langton.V.drop 27 ++ Langton.V.take 27 := by
  unfold W152
  show ((Langton.V.drop 27 ++ Langton.V ++ Langton.reps (59 + j) ++ (Langton.w2 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps (68 + j) ++ (Langton.w3 ++ (Langton.reps (69 + j) ++ (Langton.w4 ++ (Langton.reps (69 + j) ++ (Langton.w5 ++ (Langton.reps (69 + j) ++ (Langton.w4 ++ (Langton.reps (69 + j) ++ (Langton.w6 ++ (Langton.reps (72 + j) ++ (([] : List Bool) ++ (Langton.reps 5 ++ (Langton.V.take 8)))))))))))))))))).take 32) =
    Langton.V.drop 27 ++ Langton.V.take 27
  exact take32_W152head _

theorem take128_W152 (j : Nat) :
    (W152 j).take 128 =
      Langton.V.drop 27 ++ Langton.V ++ Langton.V ++ Langton.V ++
        Langton.V.take 27 := by
  unfold W152
  show ((Langton.V.drop 27 ++ Langton.V ++ Langton.reps (55 + 4 + j) ++ (Langton.w2 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps (68 + j) ++ (Langton.w3 ++ (Langton.reps (69 + j) ++ (Langton.w4 ++ (Langton.reps (69 + j) ++ (Langton.w5 ++ (Langton.reps (69 + j) ++ (Langton.w4 ++ (Langton.reps (69 + j) ++ (Langton.w6 ++ (Langton.reps (72 + j) ++ (([] : List Bool) ++ (Langton.reps 5 ++ (Langton.V.take 8)))))))))))))))))).take 128) =
    Langton.V.drop 27 ++ Langton.V ++ Langton.V ++ Langton.V ++ Langton.V.take 27
  exact take128_W152head 55 j _

theorem drop128_W152prev (j : Nat) :
    (W152prev j).drop 128 =
      Langton.V.drop 27 ++ Langton.V ++ Langton.reps (54 + j) ++
        (Langton.w2 ++ (Langton.reps (70 + j) ++ (([] : List Bool) ++
        (Langton.reps (67 + j) ++ (Langton.w3 ++
        (Langton.reps (68 + j) ++ (Langton.w4 ++
        (Langton.reps (68 + j) ++ (Langton.w5 ++
        (Langton.reps (68 + j) ++ (Langton.w4 ++
        (Langton.reps (68 + j) ++ (Langton.w6 ++
        (Langton.reps (71 + j) ++ (([] : List Bool) ++
        (Langton.reps 5 ++ Langton.V.take 8)))))))))))))))) := by
  unfold W152prev
  show ((Langton.V.drop 27 ++ Langton.V ++ Langton.reps (54 + 4 + j) ++ (Langton.w2 ++ (Langton.reps (70 + j) ++ (([] : List Bool) ++ (Langton.reps (67 + j) ++ (Langton.w3 ++ (Langton.reps (68 + j) ++ (Langton.w4 ++ (Langton.reps (68 + j) ++ (Langton.w5 ++ (Langton.reps (68 + j) ++ (Langton.w4 ++ (Langton.reps (68 + j) ++ (Langton.w6 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps 5 ++ (Langton.V.take 8)))))))))))))))))).drop 128) =
    Langton.V.drop 27 ++ Langton.V ++ Langton.reps (54 + j) ++ (Langton.w2 ++ (Langton.reps (70 + j) ++ (([] : List Bool) ++ (Langton.reps (67 + j) ++ (Langton.w3 ++ (Langton.reps (68 + j) ++ (Langton.w4 ++ (Langton.reps (68 + j) ++ (Langton.w5 ++ (Langton.reps (68 + j) ++ (Langton.w4 ++ (Langton.reps (68 + j) ++ (Langton.w6 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps 5 ++ (Langton.V.take 8)))))))))))))))))
  exact drop128_W152head 54 j _

theorem drop32_W152prev (j : Nat) :
    (W152prev j).drop 32 =
      Wref152 ++ ((W152prev j).drop 128) := by
  rw [drop128_W152prev]
  unfold W152prev
  show ((Langton.V.drop 27 ++ Langton.V ++ Langton.reps (54 + 4 + j) ++ (Langton.w2 ++ (Langton.reps (70 + j) ++ (([] : List Bool) ++ (Langton.reps (67 + j) ++ (Langton.w3 ++ (Langton.reps (68 + j) ++ (Langton.w4 ++ (Langton.reps (68 + j) ++ (Langton.w5 ++ (Langton.reps (68 + j) ++ (Langton.w4 ++ (Langton.reps (68 + j) ++ (Langton.w6 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps 5 ++ (Langton.V.take 8)))))))))))))))))).drop 32) =
    Wref152 ++ (Langton.V.drop 27 ++ Langton.V ++ Langton.reps (54 + j) ++ (Langton.w2 ++ (Langton.reps (70 + j) ++ (([] : List Bool) ++ (Langton.reps (67 + j) ++ (Langton.w3 ++ (Langton.reps (68 + j) ++ (Langton.w4 ++ (Langton.reps (68 + j) ++ (Langton.w5 ++ (Langton.reps (68 + j) ++ (Langton.w4 ++ (Langton.reps (68 + j) ++ (Langton.w6 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps 5 ++ (Langton.V.take 8))))))))))))))))))
  exact drop32_W152head 54 j _

theorem take128_W152prev (j : Nat) :
    (W152prev j).take 128 =
      Langton.V.drop 27 ++ Langton.V ++ Langton.V ++ Langton.V ++
        Langton.V.take 27 := by
  unfold W152prev
  show ((Langton.V.drop 27 ++ Langton.V ++ Langton.reps (54 + 4 + j) ++ (Langton.w2 ++ (Langton.reps (70 + j) ++ (([] : List Bool) ++ (Langton.reps (67 + j) ++ (Langton.w3 ++ (Langton.reps (68 + j) ++ (Langton.w4 ++ (Langton.reps (68 + j) ++ (Langton.w5 ++ (Langton.reps (68 + j) ++ (Langton.w4 ++ (Langton.reps (68 + j) ++ (Langton.w6 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++ (Langton.reps 5 ++ (Langton.V.take 8)))))))))))))))))).take 128) =
    Langton.V.drop 27 ++ Langton.V ++ Langton.V ++ Langton.V ++ Langton.V.take 27
  exact take128_W152head 54 j _


theorem take32_W152prev (j : Nat) :
    (W152prev j).take 32 = Langton.V.drop 27 ++ Langton.V.take 27 := by
  unfold W152prev
  show ((Langton.V.drop 27 ++ Langton.V ++ Langton.reps (58 + j) ++
      (Langton.w2 ++ (Langton.reps (70 + j) ++ (([] : List Bool) ++
      (Langton.reps (67 + j) ++ (Langton.w3 ++ (Langton.reps (68 + j) ++
      (Langton.w4 ++ (Langton.reps (68 + j) ++ (Langton.w5 ++
      (Langton.reps (68 + j) ++ (Langton.w4 ++ (Langton.reps (68 + j) ++
      (Langton.w6 ++ (Langton.reps (71 + j) ++ (([] : List Bool) ++
      (Langton.reps 5 ++ (Langton.V.take 8)))))))))))))))))).take 32) =
    Langton.V.drop 27 ++ Langton.V.take 27
  exact take32_W152head _

theorem W88rot_eq (j : Nat) :
    W88rot j =
      (W88 j).drop 128 ++ Wref152 ++ (W152 j).take 32 := by
  rw [drop128_W88, take32_W152]
  unfold W88rot rest88rotFull rest88rot
  simp only [List.append_assoc]

theorem W152rot_eq (j : Nat) :
    W152rot j =
      (W152 j).drop 128 ++ Wref88 ++ (W88 (j + 1)).take 32 := by
  rw [drop128_W152, take32_W88]
  unfold W152rot
  simp only [List.append_assoc]

theorem W152prevRot_eq (j : Nat) :
    W152prevRot j =
      (W152prev j).drop 128 ++ Wref88 ++ (W88 j).take 32 := by
  rw [drop128_W152prev, take32_W88]
  unfold W152prevRot
  simp only [List.append_assoc]

theorem length_W88rot (j : Nat) :
    (W88rot j).length = 18503 + 256 * j := by
  rw [W88rot_eq]
  simp only [List.length_append, List.length_drop, List.length_take,
    length_W88, length_W152, length_Wref152]
  omega

theorem length_W152rot (j : Nat) :
    (W152rot j).length = 18689 + 256 * j := by
  rw [W152rot_eq]
  simp only [List.length_append, List.length_drop, List.length_take,
    length_W152, length_W88, length_Wref88]
  omega

theorem length_W152prevRot (j : Nat) :
    (W152prevRot j).length = 18433 + 256 * j := by
  rw [W152prevRot_eq]
  simp only [List.length_append, List.length_drop, List.length_take,
    length_W152prev, length_W88, length_Wref88]
  omega

theorem length_rest88rotFull (j : Nat) :
    (rest88rotFull j).length = 18479 + 256 * j := by
  have h : (W88rot j).length =
      (Langton.V.drop 8).length + (rest88rotFull j).length := by
    unfold W88rot
    rw [List.length_append]
  rw [length_W88rot, length_drop8] at h
  omega

theorem fin_W88rot (j : Nat) :
    Langton.fin (W88rot j) (-288 - 4 * (j : Int)) (-52) (-1) 0 =
      (-289 - 4 * (j : Int), -40, 0, 1) := by
  unfold W88rot rest88rotFull Wref152
  simp only [Langton.fin_append, fin_nil, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south]
  refine Prod.ext (by simp only []; omega)
    (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))

theorem fin_W152rot (j : Nat) :
    Langton.fin (W152rot j) (-289 - 4 * (j : Int)) (-52) 0 1 =
      (-292 - 4 * (j : Int), -40, -1, 0) := by
  unfold W152rot Wref88
  simp only [Langton.fin_append, fin_nil, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south]
  refine Prod.ext (by simp only []; omega)
    (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))

theorem fin_W152prevRot (j : Nat) :
    Langton.fin (W152prevRot j) (-285 - 4 * (j : Int)) (-52) 0 1 =
      (-288 - 4 * (j : Int), -40, -1, 0) := by
  unfold W152prevRot Wref88
  simp only [Langton.fin_append, fin_nil, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south]
  refine Prod.ext (by simp only []; omega)
    (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))

/-! ## South-band localisation of the rotated words (external
band y[-53,-42]; seg cells or east x >= -267) -/



theorem fin_Wref152_north (x y : Int) :
    Langton.fin Wref152 x y 0 1 = (0 + x, -12 + y, 0, 1) :=
  fin_fixed (w := Wref152) (dx := 0) (dy := 1) (a := 0) (b := -12)
    (dx' := 0) (dy' := 1) (by decide +kernel) x y

theorem fin_Wref88_west (x y : Int) :
    Langton.fin Wref88 x y (-1) 0 = (0 + x, -12 + y, -1, 0) :=
  fin_fixed (w := Wref88) (dx := -1) (dy := 0) (a := 0) (b := -12)
    (dx' := -1) (dy' := 0) (by decide +kernel) x y

theorem ev_Wref152_north_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev Wref152 x y 0 1) :
    -20 ≤ e.1 - x ∧ e.1 - x ≤ 20 ∧ -13 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 20 :=
  ev_fixed_of_origin (P := fun p : Int × Int =>
    -20 ≤ p.1 ∧ p.1 ≤ 20 ∧ -13 ≤ p.2 ∧ p.2 ≤ 20)
    (by decide +kernel) he

theorem ev_Wref88_west_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev Wref88 x y (-1) 0) :
    -20 ≤ e.1 - x ∧ e.1 - x ≤ 20 ∧ -13 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 20 :=
  ev_fixed_of_origin (P := fun p : Int × Int =>
    -20 ≤ p.1 ∧ p.1 ≤ 20 ∧ -13 ≤ p.2 ∧ p.2 ≤ 20)
    (by decide +kernel) he

theorem loc88rot (j : Nat) {e : Langton.Ev}
    (he : e ∈ Langton.ev (W88rot j) (-288 - 4 * (j : Int)) (-52) (-1) 0)
    (hband1 : -53 ≤ e.2.1) (hband2 : e.2.1 ≤ -42) :
    (e.1 + 288 + 4 * (j : Int), e.2.1 + 40) ∈ seg88 ∨ -267 ≤ e.1 := by
  unfold W88rot rest88rotFull at he
  simp only [Langton.ev_append, List.mem_append, ev_nil, List.nil_append, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south, fin_Wref152_north, fin_Wref88_west] at he
  rcases he with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · left
    have hseg := ev_drop8_seg88 he (by omega)
    have hcell : (e.1 + 288 + 4 * (j : Int), e.2.1 + 40) =
        (e.1 - (-288 - 4 * (j : Int)), e.2.1 - (-52) - 12) :=
      Prod.ext (by simp only []; omega) (by simp only []; omega)
    rw [hcell]; exact hseg
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_west_bounds he
    omega
  · exfalso
    have hb := ev_w6_west_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_south_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_south_bounds he
    omega
  · exfalso
    have hb := ev_w7_south_bounds he
    omega
  · right
    obtain ⟨q, hq, hb⟩ := ev_reps_east_bounds he
    omega
  · exfalso
    have hb := ev_w1_east_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_east_bounds he
    omega
  · exfalso
    have hb := ev_w0_east_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_north_bounds he
    omega
  · exfalso
    have hb := ev_w1_north_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_north_bounds he
    omega
  · exfalso
    have hb := ev_w2_north_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_west_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_west_bounds he
    omega
  · exfalso
    have hb := ev_take27_west_bounds he
    omega
  · exfalso
    have hb := ev_Wref152_north_bounds he
    omega
  · exfalso
    have hb := ev_drop27_north_bounds he
    omega
  · exfalso
    have hb := ev_take27_west_bounds he
    omega

theorem loc152rot (j : Nat) {e : Langton.Ev}
    (he : e ∈ Langton.ev (W152rot j) (-289 - 4 * (j : Int)) (-52) 0 1)
    (hband1 : -53 ≤ e.2.1) (hband2 : e.2.1 ≤ -42) :
    (e.1 + 289 + 4 * (j : Int), e.2.1 + 40) ∈ seg152 ∨ -267 ≤ e.1 := by
  unfold W152rot at he
  simp only [Langton.ev_append, List.mem_append, ev_nil, List.nil_append, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south, fin_Wref152_north, fin_Wref88_west] at he
  rcases he with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · left
    have hseg := ev_drop27_seg152 he (by omega)
    have hcell : (e.1 + 289 + 4 * (j : Int), e.2.1 + 40) =
        (e.1 - (-289 - 4 * (j : Int)), e.2.1 - (-52) - 12) :=
      Prod.ext (by simp only []; omega) (by simp only []; omega)
    rw [hcell]; exact hseg
  · left
    have hseg := ev_V_west_seg152 he (by omega)
    have hcell : (e.1 + 289 + 4 * (j : Int), e.2.1 + 40) =
        (e.1 - (-3 + (-289 - 4 * (j : Int))) - 3, e.2.1 - (-2 + -52) - 14) :=
      Prod.ext (by simp only []; omega) (by simp only []; omega)
    rw [hcell]; exact hseg
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_west_bounds he
    omega
  · exfalso
    have hb := ev_w2_west_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_south_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_south_bounds he
    omega
  · exfalso
    have hb := ev_w3_south_bounds he
    omega
  · right
    obtain ⟨q, hq, hb⟩ := ev_reps_east_bounds he
    omega
  · exfalso
    have hb := ev_w4_east_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_east_bounds he
    omega
  · exfalso
    have hb := ev_w5_east_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_north_bounds he
    omega
  · exfalso
    have hb := ev_w4_north_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_north_bounds he
    omega
  · exfalso
    have hb := ev_w6_north_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_west_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_west_bounds he
    omega
  · exfalso
    have hb := ev_take8_west_bounds he
    omega
  · exfalso
    have hb := ev_Wref88_west_bounds he
    omega
  · exfalso
    have hb := ev_drop8_west_bounds he
    omega
  · exfalso
    have hb := ev_take8_west_bounds he
    omega

theorem loc152prevRot (j : Nat) {e : Langton.Ev}
    (he : e ∈ Langton.ev (W152prevRot j) (-285 - 4 * (j : Int)) (-52) 0 1)
    (hband1 : -53 ≤ e.2.1) (hband2 : e.2.1 ≤ -42) :
    (e.1 + 285 + 4 * (j : Int), e.2.1 + 40) ∈ seg152 ∨ -267 ≤ e.1 := by
  unfold W152prevRot at he
  simp only [Langton.ev_append, List.mem_append, ev_nil, List.nil_append, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south, fin_Wref152_north, fin_Wref88_west] at he
  rcases he with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · left
    have hseg := ev_drop27_seg152 he (by omega)
    have hcell : (e.1 + 285 + 4 * (j : Int), e.2.1 + 40) =
        (e.1 - (-285 - 4 * (j : Int)), e.2.1 - (-52) - 12) :=
      Prod.ext (by simp only []; omega) (by simp only []; omega)
    rw [hcell]; exact hseg
  · left
    have hseg := ev_V_west_seg152 he (by omega)
    have hcell : (e.1 + 285 + 4 * (j : Int), e.2.1 + 40) =
        (e.1 - (-3 + (-285 - 4 * (j : Int))) - 3, e.2.1 - (-2 + -52) - 14) :=
      Prod.ext (by simp only []; omega) (by simp only []; omega)
    rw [hcell]; exact hseg
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_west_bounds he
    omega
  · exfalso
    have hb := ev_w2_west_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_south_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_south_bounds he
    omega
  · exfalso
    have hb := ev_w3_south_bounds he
    omega
  · right
    obtain ⟨q, hq, hb⟩ := ev_reps_east_bounds he
    omega
  · exfalso
    have hb := ev_w4_east_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_east_bounds he
    omega
  · exfalso
    have hb := ev_w5_east_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_north_bounds he
    omega
  · exfalso
    have hb := ev_w4_north_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_north_bounds he
    omega
  · exfalso
    have hb := ev_w6_north_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_west_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_west_bounds he
    omega
  · exfalso
    have hb := ev_take8_west_bounds he
    omega
  · exfalso
    have hb := ev_Wref88_west_bounds he
    omega
  · exfalso
    have hb := ev_drop8_west_bounds he
    omega
  · exfalso
    have hb := ev_take8_west_bounds he
    omega

theorem locRest88rotFull (j : Nat) {e : Langton.Ev}
    (he : e ∈ Langton.ev (rest88rotFull j) (-290 - 4 * (j : Int)) (-56)
      (-1) 0)
    (hband1 : -53 ≤ e.2.1) (hband2 : e.2.1 ≤ -42) :
    -267 ≤ e.1 := by
  unfold rest88rotFull at he
  simp only [Langton.ev_append, List.mem_append, ev_nil, List.nil_append, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south, fin_Wref152_north, fin_Wref88_west] at he
  rcases he with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_west_bounds he
    omega
  · exfalso
    have hb := ev_w6_west_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_south_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_south_bounds he
    omega
  · exfalso
    have hb := ev_w7_south_bounds he
    omega
  · obtain ⟨q, hq, hb⟩ := ev_reps_east_bounds he
    omega
  · exfalso
    have hb := ev_w1_east_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_east_bounds he
    omega
  · exfalso
    have hb := ev_w0_east_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_north_bounds he
    omega
  · exfalso
    have hb := ev_w1_north_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_north_bounds he
    omega
  · exfalso
    have hb := ev_w2_north_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_west_bounds he
    omega
  · exfalso
    obtain ⟨q, hq, hb⟩ := ev_reps_west_bounds he
    omega
  · exfalso
    have hb := ev_take27_west_bounds he
    omega
  · exfalso
    have hb := ev_Wref152_north_bounds he
    omega
  · exfalso
    have hb := ev_drop27_north_bounds he
    omega
  · exfalso
    have hb := ev_take27_west_bounds he
    omega

/-! ## Visit-list nil lemmas for rotated segment phases -/

theorem vl_W88rot_eq_nil (j : Nat) {sB : Langton.State} {a c : Int}
    (hpose : sB.x = -288 - 4 * (j : Int) ∧ sB.y = -52 ∧
      sB.dx = -1 ∧ sB.dy = 0)
    (hband1 : -53 ≤ c) (hband2 : c ≤ -42) (hwest : a < -267)
    (hnotseg : (a + 288 + 4 * (j : Int), c + 40) ∉ seg88) :
    Langton.vl (Langton.evS (W88rot j) sB) a c = [] := by
  apply vl_eq_nil_of_not_mem
  intro e he
  by_cases h1 : e.1 = a
  · right
    intro h2
    apply hnotseg
    have hev : e ∈ Langton.ev (W88rot j) (-288 - 4 * (j : Int)) (-52)
        (-1) 0 := by
      unfold Langton.evS at he
      rw [hpose.1, hpose.2.1, hpose.2.2.1, hpose.2.2.2] at he
      exact he
    rcases loc88rot j hev (by omega) (by omega) with hseg | heast
    · have e1 : e.1 + 288 + 4 * (j : Int) = a + 288 + 4 * (j : Int) := by
        omega
      have e2 : e.2.1 + 40 = c + 40 := by omega
      rw [e1, e2] at hseg
      exact hseg
    · omega
  · left
    exact h1

theorem vl_W152rot_eq_nil (j : Nat) {sB : Langton.State} {a c : Int}
    (hpose : sB.x = -289 - 4 * (j : Int) ∧ sB.y = -52 ∧
      sB.dx = 0 ∧ sB.dy = 1)
    (hband1 : -53 ≤ c) (hband2 : c ≤ -42) (hwest : a < -267)
    (hnotseg : (a + 289 + 4 * (j : Int), c + 40) ∉ seg152) :
    Langton.vl (Langton.evS (W152rot j) sB) a c = [] := by
  apply vl_eq_nil_of_not_mem
  intro e he
  by_cases h1 : e.1 = a
  · right
    intro h2
    apply hnotseg
    have hev : e ∈ Langton.ev (W152rot j) (-289 - 4 * (j : Int)) (-52)
        0 1 := by
      unfold Langton.evS at he
      rw [hpose.1, hpose.2.1, hpose.2.2.1, hpose.2.2.2] at he
      exact he
    rcases loc152rot j hev (by omega) (by omega) with hseg | heast
    · have e1 : e.1 + 289 + 4 * (j : Int) = a + 289 + 4 * (j : Int) := by
        omega
      have e2 : e.2.1 + 40 = c + 40 := by omega
      rw [e1, e2] at hseg
      exact hseg
    · omega
  · left
    exact h1

theorem vl_W152prevRot_eq_nil (j : Nat) {sB : Langton.State} {a c : Int}
    (hpose : sB.x = -285 - 4 * (j : Int) ∧ sB.y = -52 ∧
      sB.dx = 0 ∧ sB.dy = 1)
    (hband1 : -53 ≤ c) (hband2 : c ≤ -42) (hwest : a < -267)
    (hnotseg : (a + 285 + 4 * (j : Int), c + 40) ∉ seg152) :
    Langton.vl (Langton.evS (W152prevRot j) sB) a c = [] := by
  apply vl_eq_nil_of_not_mem
  intro e he
  by_cases h1 : e.1 = a
  · right
    intro h2
    apply hnotseg
    have hev : e ∈ Langton.ev (W152prevRot j) (-285 - 4 * (j : Int))
        (-52) 0 1 := by
      unfold Langton.evS at he
      rw [hpose.1, hpose.2.1, hpose.2.2.1, hpose.2.2.2] at he
      exact he
    rcases loc152prevRot j hev (by omega) (by omega) with hseg | heast
    · have e1 : e.1 + 285 + 4 * (j : Int) = a + 285 + 4 * (j : Int) := by
        omega
      have e2 : e.2.1 + 40 = c + 40 := by omega
      rw [e1, e2] at hseg
      exact hseg
    · omega
  · left
    exact h1

theorem vl_rest88rotFull_eq_nil (j : Nat) {sB : Langton.State}
    {a c : Int}
    (hpose : sB.x = -290 - 4 * (j : Int) ∧ sB.y = -56 ∧
      sB.dx = -1 ∧ sB.dy = 0)
    (hband1 : -53 ≤ c) (hband2 : c ≤ -42) (hwest : a < -267) :
    Langton.vl (Langton.evS (rest88rotFull j) sB) a c = [] := by
  apply vl_eq_nil_of_not_mem
  intro e he
  by_cases h1 : e.1 = a
  · right
    intro h2
    have hev : e ∈ Langton.ev (rest88rotFull j) (-290 - 4 * (j : Int))
        (-56) (-1) 0 := by
      unfold Langton.evS at he
      rw [hpose.1, hpose.2.1, hpose.2.2.1, hpose.2.2.2] at he
      exact he
    have heast := locRest88rotFull j hev (by omega) (by omega)
    omega
  · left
    exact h1

theorem black_after_W88rot_eq (j : Nat) {sB : Langton.State} {a c : Int}
    (hpose : sB.x = -288 - 4 * (j : Int) ∧ sB.y = -52 ∧
      sB.dx = -1 ∧ sB.dy = 0)
    (hfoll : Langton.foll (W88rot j) sB)
    (hband1 : -53 ≤ c) (hband2 : c ≤ -42) (hwest : a < -267)
    (hnotseg : (a + 288 + 4 * (j : Int), c + 40) ∉ seg88) :
    (Langton.run (W88rot j).length sB).black a c = sB.black a c :=
  black_after_phase_nil hfoll
    (vl_W88rot_eq_nil j hpose hband1 hband2 hwest hnotseg)

theorem black_after_W152rot_eq (j : Nat) {sB : Langton.State} {a c : Int}
    (hpose : sB.x = -289 - 4 * (j : Int) ∧ sB.y = -52 ∧
      sB.dx = 0 ∧ sB.dy = 1)
    (hfoll : Langton.foll (W152rot j) sB)
    (hband1 : -53 ≤ c) (hband2 : c ≤ -42) (hwest : a < -267)
    (hnotseg : (a + 289 + 4 * (j : Int), c + 40) ∉ seg152) :
    (Langton.run (W152rot j).length sB).black a c = sB.black a c :=
  black_after_phase_nil hfoll
    (vl_W152rot_eq_nil j hpose hband1 hband2 hwest hnotseg)

theorem black_after_W152prevRot_eq (j : Nat) {sB : Langton.State}
    {a c : Int}
    (hpose : sB.x = -285 - 4 * (j : Int) ∧ sB.y = -52 ∧
      sB.dx = 0 ∧ sB.dy = 1)
    (hfoll : Langton.foll (W152prevRot j) sB)
    (hband1 : -53 ≤ c) (hband2 : c ≤ -42) (hwest : a < -267)
    (hnotseg : (a + 285 + 4 * (j : Int), c + 40) ∉ seg152) :
    (Langton.run (W152prevRot j).length sB).black a c = sB.black a c :=
  black_after_phase_nil hfoll
    (vl_W152prevRot_eq_nil j hpose hband1 hband2 hwest hnotseg)

theorem black_after_rest88rotFull_eq (j : Nat) {sB : Langton.State}
    {a c : Int}
    (hpose : sB.x = -290 - 4 * (j : Int) ∧ sB.y = -56 ∧
      sB.dx = -1 ∧ sB.dy = 0)
    (hfoll : Langton.foll (rest88rotFull j) sB)
    (hband1 : -53 ≤ c) (hband2 : c ≤ -42) (hwest : a < -267) :
    (Langton.run (rest88rotFull j).length sB).black a c =
      sB.black a c :=
  black_after_phase_nil hfoll
    (vl_rest88rotFull_eq_nil j hpose hband1 hband2 hwest)

/-! ## External dy-anchor states: poses, foll, state equalities -/

def extEvenDyA (j : Nat) : Langton.State :=
  Langton.run 128 (extEvenA j)
def extEvenDyB (j : Nat) : Langton.State :=
  Langton.run 128 (extEvenB j)
def extOddDyA (j : Nat) : Langton.State :=
  Langton.run 128 (extOddA j)
def extOddDyB (j : Nat) : Langton.State :=
  Langton.run 128 (extOddB j)
def extPrevOddDyA (j : Nat) : Langton.State :=
  Langton.run 128 (extPrevOddA j)
def extPrevOddDyB (j : Nat) : Langton.State :=
  Langton.run 128 (extPrevOddB j)
def extEvenNextDyA (j : Nat) : Langton.State :=
  Langton.run 128 (extEvenNextA j)

theorem run_comm128_ext (n : Nat) (s : Langton.State) :
    Langton.run n (Langton.run 128 s) =
      Langton.run 128 (Langton.run n s) := by
  rw [← Langton.run_add, ← Langton.run_add, Nat.add_comm]

theorem extEvenDyA_pose (j : Nat) :
    (extEvenDyA j).x = -288 - 4 * (j : Int) ∧ (extEvenDyA j).y = -40 ∧
      (extEvenDyA j).dx = -1 ∧ (extEvenDyA j).dy = 0 := by
  have hfoll : Langton.foll (Wref88 ++ (W88 j).take 32) (extEvenA j) := by
    apply Langton.foll_append
    · exact foll_Wref88_ext_evenA' j
    · rw [run_Wref88_extEvenA]
      exact (foll_take_drop (foll_W88_ext_evenB j) 32
        (by rw [length_W88]; omega)).1
  have hfin : Langton.fin (Wref88 ++ (W88 j).take 32)
      (-288 - 4 * (j : Int)) (-24) (-1) 0 =
      (-288 - 4 * (j : Int), -40, -1, 0) := by
    rw [take32_W88]
    unfold Wref88
    simp only [Langton.fin_append, fin_nil, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south]
    refine Prod.ext (by simp only []; omega)
      (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))
  have h := pose_run_of_foll_fin (ext_evenA_pose' j) hfoll hfin
  have hlen : (Wref88 ++ (W88 j).take 32).length = 128 := by
    rw [List.length_append, length_Wref88, List.length_take, length_W88]
    omega
  rw [hlen] at h
  exact h

theorem extOddDyA_pose (j : Nat) :
    (extOddDyA j).x = -289 - 4 * (j : Int) ∧ (extOddDyA j).y = -40 ∧
      (extOddDyA j).dx = 0 ∧ (extOddDyA j).dy = 1 := by
  have hfoll : Langton.foll (Wref152 ++ (W152 j).take 32)
      (extOddA j) := by
    apply Langton.foll_append
    · exact foll_Wref152_ext_oddA' j
    · rw [run_Wref152_extOddA]
      exact (foll_take_drop (foll_W152_ext_oddB j) 32
        (by rw [length_W152]; omega)).1
  have hfin : Langton.fin (Wref152 ++ (W152 j).take 32)
      (-289 - 4 * (j : Int)) (-24) 0 1 =
      (-289 - 4 * (j : Int), -40, 0, 1) := by
    rw [take32_W152]
    unfold Wref152
    simp only [Langton.fin_append, fin_nil, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south]
    refine Prod.ext (by simp only []; omega)
      (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))
  have h := pose_run_of_foll_fin (ext_oddA_pose' j) hfoll hfin
  have hlen : (Wref152 ++ (W152 j).take 32).length = 128 := by
    rw [List.length_append, length_Wref152, List.length_take, length_W152]
    omega
  rw [hlen] at h
  exact h

theorem extPrevOddDyA_pose (j : Nat) :
    (extPrevOddDyA j).x = -285 - 4 * (j : Int) ∧
      (extPrevOddDyA j).y = -40 ∧ (extPrevOddDyA j).dx = 0 ∧
      (extPrevOddDyA j).dy = 1 := by
  have hfoll : Langton.foll (Wref152 ++ (W152prev j).take 32)
      (extPrevOddA j) := by
    apply Langton.foll_append
    · exact foll_Wref152_ext_prevOddA j
    · rw [run_Wref152_extPrevOddA]
      exact (foll_take_drop (foll_W152prev_ext_prevOddB j) 32
        (by rw [length_W152prev]; omega)).1
  have hfin : Langton.fin (Wref152 ++ (W152prev j).take 32)
      (-285 - 4 * (j : Int)) (-24) 0 1 =
      (-285 - 4 * (j : Int), -40, 0, 1) := by
    have htake : (W152prev j).take 32 =
        Langton.V.drop 27 ++ Langton.V.take 27 :=
      take32_W152prev j
    rw [htake]
    unfold Wref152
    simp only [Langton.fin_append, fin_nil, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south]
    refine Prod.ext (by simp only []; omega)
      (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))
  have h := pose_run_of_foll_fin (ext_prevOddA_pose j) hfoll hfin
  have hlen : (Wref152 ++ (W152prev j).take 32).length = 128 := by
    rw [List.length_append, length_Wref152, List.length_take,
      length_W152prev]
    omega
  rw [hlen] at h
  exact h

theorem extEvenNextDyA_pose (j : Nat) :
    (extEvenNextDyA j).x = -292 - 4 * (j : Int) ∧
      (extEvenNextDyA j).y = -40 ∧ (extEvenNextDyA j).dx = -1 ∧
      (extEvenNextDyA j).dy = 0 := by
  have h := extEvenDyA_pose (j + 1)
  unfold extEvenNextDyA extEvenDyA extEvenNextA extEvenA at *
  simp only [Int.natCast_add, Int.natCast_one] at h
  exact ⟨by omega, h.2.1, h.2.2.1, h.2.2.2⟩

theorem extEvenDyB_pose (j : Nat) :
    (extEvenDyB j).x = -288 - 4 * (j : Int) ∧ (extEvenDyB j).y = -52 ∧
      (extEvenDyB j).dx = -1 ∧ (extEvenDyB j).dy = 0 := by
  have hfoll := (foll_take_drop (foll_W88_ext_evenB j) 128
    (by rw [length_W88]; omega)).1
  have hfin : Langton.fin ((W88 j).take 128)
      (-288 - 4 * (j : Int)) (-36) (-1) 0 =
      (-288 - 4 * (j : Int), -52, -1, 0) := by
    rw [take128_W88]
    simp only [Langton.fin_append, fin_nil, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south]
    refine Prod.ext (by simp only []; omega)
      (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))
  have h := pose_run_of_foll_fin (ext_evenB_pose' j) hfoll hfin
  have hlen : ((W88 j).take 128).length = 128 := by
    rw [List.length_take, length_W88]
    omega
  rw [hlen] at h
  exact h

theorem extOddDyB_pose (j : Nat) :
    (extOddDyB j).x = -289 - 4 * (j : Int) ∧ (extOddDyB j).y = -52 ∧
      (extOddDyB j).dx = 0 ∧ (extOddDyB j).dy = 1 := by
  have hfoll := (foll_take_drop (foll_W152_ext_oddB j) 128
    (by rw [length_W152]; omega)).1
  have hfin : Langton.fin ((W152 j).take 128)
      (-289 - 4 * (j : Int)) (-36) 0 1 =
      (-289 - 4 * (j : Int), -52, 0, 1) := by
    rw [take128_W152]
    simp only [Langton.fin_append, fin_nil, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south]
    refine Prod.ext (by simp only []; omega)
      (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))
  have h := pose_run_of_foll_fin (ext_oddB_pose' j) hfoll hfin
  have hlen : ((W152 j).take 128).length = 128 := by
    rw [List.length_take, length_W152]
    omega
  rw [hlen] at h
  exact h

theorem extPrevOddDyB_pose (j : Nat) :
    (extPrevOddDyB j).x = -285 - 4 * (j : Int) ∧
      (extPrevOddDyB j).y = -52 ∧ (extPrevOddDyB j).dx = 0 ∧
      (extPrevOddDyB j).dy = 1 := by
  have hfoll := (foll_take_drop (foll_W152prev_ext_prevOddB j) 128
    (by rw [length_W152prev]; omega)).1
  have hfin : Langton.fin ((W152prev j).take 128)
      (-285 - 4 * (j : Int)) (-36) 0 1 =
      (-285 - 4 * (j : Int), -52, 0, 1) := by
    rw [take128_W152prev]
    simp only [Langton.fin_append, fin_nil, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south]
    refine Prod.ext (by simp only []; omega)
      (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))
  have h := pose_run_of_foll_fin (ext_prevOddB_pose j) hfoll hfin
  have hlen : ((W152prev j).take 128).length = 128 := by
    rw [List.length_take, length_W152prev]
    omega
  rw [hlen] at h
  exact h

theorem run_Wref88_extEvenDyA (j : Nat) :
    Langton.run Wref88.length (extEvenDyA j) = extEvenDyB j := by
  unfold extEvenDyA extEvenDyB
  rw [length_Wref88, run_comm128_ext, ← length_Wref88,
    run_Wref88_extEvenA]

theorem run_Wref152_extOddDyA (j : Nat) :
    Langton.run Wref152.length (extOddDyA j) = extOddDyB j := by
  unfold extOddDyA extOddDyB
  rw [length_Wref152, run_comm128_ext, ← length_Wref152,
    run_Wref152_extOddA]

theorem run_Wref152_extPrevOddDyA (j : Nat) :
    Langton.run Wref152.length (extPrevOddDyA j) = extPrevOddDyB j := by
  unfold extPrevOddDyA extPrevOddDyB
  rw [length_Wref152, run_comm128_ext, ← length_Wref152,
    run_Wref152_extPrevOddA]

theorem run_W88rot_extEvenDyB (j : Nat) :
    Langton.run (W88rot j).length (extEvenDyB j) = extOddDyA j := by
  unfold extEvenDyB extOddDyA
  rw [length_W88rot, run_comm128_ext, ← length_W88,
    run_W88_extEvenB]

theorem run_W152rot_extOddDyB (j : Nat) :
    Langton.run (W152rot j).length (extOddDyB j) = extEvenNextDyA j := by
  unfold extOddDyB extEvenNextDyA
  rw [length_W152rot, run_comm128_ext, ← length_W152,
    run_W152_extOddB]

theorem run_W152prevRot_extPrevOddDyB (j : Nat) :
    Langton.run (W152prevRot j).length (extPrevOddDyB j) =
      extEvenDyA j := by
  unfold extPrevOddDyB extEvenDyA
  rw [length_W152prevRot, run_comm128_ext, ← length_W152prev,
    run_W152prev_extPrevOddB]

/-- Reference-part word at the even dy anchor is Wref88, since
(W88 j).drop 32 = Wref88 ++ (drop-128 remainder). -/
theorem foll_Wref88_extEvenDyA (j : Nat) :
    Langton.foll Wref88 (extEvenDyA j) := by
  have hf := (foll_take_drop (foll_W88_ext_evenB j) 32
    (by rw [length_W88]; omega)).2
  rw [drop32_W88] at hf
  have hstate : Langton.run 32 (extEvenB j) = extEvenDyA j := by
    unfold extEvenDyA
    rw [← run_Wref88_extEvenA, length_Wref88, ← Langton.run_add]
  rw [hstate] at hf
  exact (foll_append_inv hf).1

theorem foll_Wref152_extOddDyA (j : Nat) :
    Langton.foll Wref152 (extOddDyA j) := by
  have hf := (foll_take_drop (foll_W152_ext_oddB j) 32
    (by rw [length_W152]; omega)).2
  rw [drop32_W152] at hf
  have hstate : Langton.run 32 (extOddB j) = extOddDyA j := by
    unfold extOddDyA
    rw [← run_Wref152_extOddA, length_Wref152, ← Langton.run_add]
  rw [hstate] at hf
  exact (foll_append_inv hf).1

theorem foll_Wref152_extPrevOddDyA (j : Nat) :
    Langton.foll Wref152 (extPrevOddDyA j) := by
  have hf := (foll_take_drop (foll_W152prev_ext_prevOddB j) 32
    (by rw [length_W152prev]; omega)).2
  rw [drop32_W152prev] at hf
  have hstate : Langton.run 32 (extPrevOddB j) = extPrevOddDyA j := by
    unfold extPrevOddDyA
    rw [← run_Wref152_extPrevOddA, length_Wref152, ← Langton.run_add]
  rw [hstate] at hf
  exact (foll_append_inv hf).1

theorem foll_W88rot_extEvenDyB (j : Nat) :
    Langton.foll (W88rot j) (extEvenDyB j) := by
  rw [W88rot_eq, List.append_assoc]
  apply Langton.foll_append
  · exact (foll_take_drop (foll_W88_ext_evenB j) 128
      (by rw [length_W88]; omega)).2
  · have hstate : Langton.run ((W88 j).drop 128).length
        (extEvenDyB j) = extOddA j := by
      unfold extEvenDyB
      rw [List.length_drop, length_W88, ← Langton.run_add,
        show 128 + (18503 + 256 * j - 128) = 18503 + 256 * j by omega,
        ← length_W88, run_W88_extEvenB]
    rw [hstate]
    apply Langton.foll_append
    · exact foll_Wref152_ext_oddA' j
    · rw [run_Wref152_extOddA]
      exact (foll_take_drop (foll_W152_ext_oddB j) 32
        (by rw [length_W152]; omega)).1

theorem foll_W152rot_extOddDyB (j : Nat) :
    Langton.foll (W152rot j) (extOddDyB j) := by
  rw [W152rot_eq, List.append_assoc]
  apply Langton.foll_append
  · exact (foll_take_drop (foll_W152_ext_oddB j) 128
      (by rw [length_W152]; omega)).2
  · have hstate : Langton.run ((W152 j).drop 128).length
        (extOddDyB j) = extEvenNextA j := by
      unfold extOddDyB
      rw [List.length_drop, length_W152, ← Langton.run_add,
        show 128 + (18689 + 256 * j - 128) = 18689 + 256 * j by omega,
        ← length_W152, run_W152_extOddB]
    rw [hstate]
    apply Langton.foll_append
    · exact foll_Wref88_ext_evenNextA j
    · rw [length_Wref88]
      have hB : Langton.run 96 (extEvenNextA j) = extEvenB (j + 1) := by
        show Langton.run 96 (extEvenA (j + 1)) = extEvenB (j + 1)
        rw [← length_Wref88]
        exact run_Wref88_extEvenA (j + 1)
      rw [hB]
      exact (foll_take_drop (foll_W88_ext_evenB (j + 1)) 32
        (by rw [length_W88]; omega)).1

theorem foll_W152prevRot_extPrevOddDyB (j : Nat) :
    Langton.foll (W152prevRot j) (extPrevOddDyB j) := by
  rw [W152prevRot_eq, List.append_assoc]
  apply Langton.foll_append
  · exact (foll_take_drop (foll_W152prev_ext_prevOddB j) 128
      (by rw [length_W152prev]; omega)).2
  · have hstate : Langton.run ((W152prev j).drop 128).length
        (extPrevOddDyB j) = extEvenA j := by
      unfold extPrevOddDyB
      rw [List.length_drop, length_W152prev, ← Langton.run_add,
        show 128 + (18433 + 256 * j - 128) = 18433 + 256 * j by omega,
        ← length_W152prev, run_W152prev_extPrevOddB]
    rw [hstate]
    apply Langton.foll_append
    · exact foll_Wref88_ext_evenA' j
    · rw [run_Wref88_extEvenA]
      exact (foll_take_drop (foll_W88_ext_evenB j) 32
        (by rw [length_W88]; omega)).1

/-! ## Anchor templates at ay=-35 (phase propagation) -/

/-- Reference template colours on footRef88 ∪ foot88 at the even
dy anchor (external coordinates, anchor (-288-4j,-40)). -/
theorem ext_evenDyA_black_S88 (j : Nat) :
    ∀ c ∈ footRef88 ++ foot88,
      (extEvenDyA j).black ((-288 - 4 * (j : Int)) + c.1) (-40 + c.2) =
        tplRef88.col c := by
  intro c hc
  have hRef : ∀ c ∈ footRef88,
      (extEvenDyA j).black ((-288 - 4 * (j : Int)) + c.1)
          (-40 + c.2) =
        tplRef88.col c := by
    intro c hc
    unfold extEvenDyA extEvenA
    have hown : (run (evenState j) 128).col
        ((-284 - 4 * (j : Int)) + c.1, -35 + c.2) =
        tplRef88.col c := by
      have h := ref_col_of_foll wref88_first length_Wref88
        (extEvenDyA_pose j) (foll_Wref88_extEvenDyA j)
        (V199WallBridge.relExt_run 128 (relExt_evenA j)) c hc
      have e : ((-284 - 4 * (j : Int)) + c.1, -35 + c.2) =
          ((-288 - 4 * (j : Int) + 4) + c.1, (-40 + 5) + c.2) :=
        Prod.ext (by simp only []; omega) (by simp only []; omega)
      rw [e]; exact h
    rw [(V199WallBridge.relExt_run 128 (relExt_evenA j)).col] at hown
    have e1 : (-288 - 4 * (j : Int)) + c.1 =
        ((-284 - 4 * (j : Int)) + c.1) - 4 := by omega
    have e2 : -40 + c.2 = (-35 + c.2) - 5 := by omega
    rw [e1, e2]
    simp only [] at hown
    exact hown
  rcases List.mem_append.mp hc with hc | hc
  · exact hRef c hc
  · rcases foot88_cases c hc with href | hwest | heast
    · exact hRef c href
    · have hspec := diff88West_spec c hwest
      have htpl : tplRef88.col c = false :=
        tplRef88_diff_false c (List.mem_append_left diff88East hwest)
      rw [htpl]
      have h1 : (extEvenDyB j).black ((-288 - 4 * (j : Int)) + c.1)
            (-40 + c.2) =
          (extEvenDyA j).black ((-288 - 4 * (j : Int)) + c.1)
            (-40 + c.2) := by
        have h := black_after_Wref88_eq (extEvenDyA_pose j)
          (foll_Wref88_extEvenDyA j)
          (vl_Wref88_diff88West_nil c hwest)
        rw [run_Wref88_extEvenDyA] at h
        exact h
      have h2 : (extOddDyA j).black ((-288 - 4 * (j : Int)) + c.1)
            (-40 + c.2) =
          (extEvenDyB j).black ((-288 - 4 * (j : Int)) + c.1)
            (-40 + c.2) := by
        have hnotseg :
            (((-288 - 4 * (j : Int)) + c.1) + 288 + 4 * (j : Int),
              (-40 + c.2) + 40) ∉ seg88 := by
          have e1 : ((-288 - 4 * (j : Int)) + c.1) + 288 +
              4 * (j : Int) = c.1 := by omega
          have e2 : (-40 + c.2) + 40 = c.2 := by omega
          rw [e1, e2]
          exact hspec.2.2.2
        have h := black_after_W88rot_eq j (extEvenDyB_pose j)
          (foll_W88rot_extEvenDyB j) (by omega) (by omega) (by omega)
          hnotseg
        rw [run_W88rot_extEvenDyB] at h
        exact h
      have h3 : (extOddDyA j).black ((-288 - 4 * (j : Int)) + c.1)
            (-40 + c.2) = false := by
        have h := black_before_Wref152_false (extOddDyA_pose j)
          (foll_Wref152_extOddDyA j)
          (cx := c.1 + 1) (cy := c.2)
          (Or.inr (vl_Wref152_diff88West_next c hwest))
        have e1 : (-289 - 4 * (j : Int)) + (c.1 + 1) =
            (-288 - 4 * (j : Int)) + c.1 := by omega
        rw [e1] at h
        exact h
      exact h1.symm.trans (h2.symm.trans h3)
    · have hspec := diff88East_spec c heast
      have htpl : tplRef88.col c = false :=
        tplRef88_diff_false c (List.mem_append_right diff88West heast)
      rw [htpl]
      have h1 : (extPrevOddDyB j).black ((-288 - 4 * (j : Int)) + c.1)
            (-40 + c.2) = false := by
        have h := black_after_Wref152_false (extPrevOddDyA_pose j)
          (foll_Wref152_extPrevOddDyA j)
          (cx := c.1 - 3) (cy := c.2)
          (Or.inr (vl_Wref152_diff88East_prev c heast))
        rw [run_Wref152_extPrevOddDyA] at h
        have e1 : (-285 - 4 * (j : Int)) + (c.1 - 3) =
            (-288 - 4 * (j : Int)) + c.1 := by omega
        rw [e1] at h
        exact h
      have h2 : (extEvenDyA j).black ((-288 - 4 * (j : Int)) + c.1)
            (-40 + c.2) =
          (extPrevOddDyB j).black ((-288 - 4 * (j : Int)) + c.1)
            (-40 + c.2) := by
        have hnotseg :
            (((-288 - 4 * (j : Int)) + c.1) + 285 + 4 * (j : Int),
              (-40 + c.2) + 40) ∉ seg152 := by
          have e1 : ((-288 - 4 * (j : Int)) + c.1) + 285 +
              4 * (j : Int) = c.1 - 3 := by omega
          have e2 : (-40 + c.2) + 40 = c.2 := by omega
          rw [e1, e2]
          exact hspec.2.2.2
        have h := black_after_W152prevRot_eq j (extPrevOddDyB_pose j)
          (foll_W152prevRot_extPrevOddDyB j) (by omega) (by omega)
          (by omega) hnotseg
        rw [run_W152prevRot_extPrevOddDyB] at h
        exact h
      exact h2.trans h1

/-- Reference template colours on footRef152 ∪ foot152 at the odd
dy anchor (external coordinates, anchor (-289-4j,-40)). -/
theorem ext_oddDyA_black_S152 (j : Nat) :
    ∀ c ∈ footRef152 ++ foot152,
      (extOddDyA j).black ((-289 - 4 * (j : Int)) + c.1) (-40 + c.2) =
        tplRef152.col c := by
  intro c hc
  have hRef : ∀ c ∈ footRef152,
      (extOddDyA j).black ((-289 - 4 * (j : Int)) + c.1)
          (-40 + c.2) =
        tplRef152.col c := by
    intro c hc
    unfold extOddDyA extOddA
    have hown : (run (oddState j) 128).col
        ((-285 - 4 * (j : Int)) + c.1, -35 + c.2) =
        tplRef152.col c := by
      have h := ref_col_of_foll wref152_first length_Wref152
        (extOddDyA_pose j) (foll_Wref152_extOddDyA j)
        (V199WallBridge.relExt_run 128 (relExt_oddA j)) c hc
      have e : ((-285 - 4 * (j : Int)) + c.1, -35 + c.2) =
          ((-289 - 4 * (j : Int) + 4) + c.1, (-40 + 5) + c.2) :=
        Prod.ext (by simp only []; omega) (by simp only []; omega)
      rw [e]; exact h
    rw [(V199WallBridge.relExt_run 128 (relExt_oddA j)).col] at hown
    have e1 : (-289 - 4 * (j : Int)) + c.1 =
        ((-285 - 4 * (j : Int)) + c.1) - 4 := by omega
    have e2 : -40 + c.2 = (-35 + c.2) - 5 := by omega
    rw [e1, e2]
    simp only [] at hown
    exact hown
  rcases List.mem_append.mp hc with hc | hc
  · exact hRef c hc
  · rcases foot152_cases c hc with href | hwest | hspecial | hmid | hfar
    · exact hRef c href
    · have hspec := diff152West_spec c hwest
      have htpl : tplRef152.col c = false :=
        tplRef152_diff_false c (List.mem_append_left _ hwest)
      rw [htpl]
      have h1 : (extOddDyB j).black ((-289 - 4 * (j : Int)) + c.1)
            (-40 + c.2) =
          (extOddDyA j).black ((-289 - 4 * (j : Int)) + c.1)
            (-40 + c.2) := by
        have h := black_after_Wref152_eq (extOddDyA_pose j)
          (foll_Wref152_extOddDyA j)
          (vl_Wref152_diff152West_nil c hwest)
        rw [run_Wref152_extOddDyA] at h
        exact h
      have h2 : (extEvenNextDyA j).black ((-289 - 4 * (j : Int)) + c.1)
            (-40 + c.2) =
          (extOddDyB j).black ((-289 - 4 * (j : Int)) + c.1)
            (-40 + c.2) := by
        have hnotseg :
            (((-289 - 4 * (j : Int)) + c.1) + 289 + 4 * (j : Int),
              (-40 + c.2) + 40) ∉ seg152 := by
          have e1 : ((-289 - 4 * (j : Int)) + c.1) + 289 +
              4 * (j : Int) = c.1 := by omega
          have e2 : (-40 + c.2) + 40 = c.2 := by omega
          rw [e1, e2]
          exact hspec.2.2.2
        have h := black_after_W152rot_eq j (extOddDyB_pose j)
          (foll_W152rot_extOddDyB j) (by omega) (by omega) (by omega)
          hnotseg
        rw [run_W152rot_extOddDyB] at h
        exact h
      have h3 : (extEvenNextDyA j).black ((-289 - 4 * (j : Int)) + c.1)
            (-40 + c.2) = false := by
        have hfoll88 : Langton.foll Wref88 (extEvenNextDyA j) := by
          have hf := (foll_take_drop (foll_W88_ext_evenB (j + 1)) 32
            (by rw [length_W88]; omega)).2
          rw [drop32_W88] at hf
          have hstate : Langton.run 32 (extEvenB (j + 1)) =
              extEvenNextDyA j := by
            show Langton.run 32 (extEvenB (j + 1)) =
              Langton.run 128 (extEvenA (j + 1))
            rw [← run_Wref88_extEvenA, length_Wref88,
              ← Langton.run_add]
          rw [hstate] at hf
          exact (foll_append_inv hf).1
        have h := black_before_Wref88_false (extEvenNextDyA_pose j)
          hfoll88
          (cx := c.1 + 3) (cy := c.2)
          (vl_Wref88_diff152West_next c hwest)
        have e1 : (-292 - 4 * (j : Int)) + (c.1 + 3) =
            (-289 - 4 * (j : Int)) + c.1 := by omega
        rw [e1] at h
        exact h
      exact h1.symm.trans (h2.symm.trans h3)
    · subst hspecial
      have htpl : tplRef152.col (1, -13) = false := by decide +kernel
      rw [htpl]
      have hfoll88rot : Langton.foll
          (Langton.V.drop 8 ++ rest88rotFull j) (extEvenDyB j) := by
        unfold W88rot at *
        exact foll_W88rot_extEvenDyB j
      obtain ⟨hfollHead, hfollRest⟩ := foll_append_inv hfoll88rot
      have hHead :
          (Langton.run (Langton.V.drop 8).length (extEvenDyB j)).black
              ((-289 - 4 * (j : Int)) + 1) (-40 + -13) = false := by
        have h := black_after_drop8_false (extEvenDyB_pose j)
          hfollHead (cx := 0) (cy := -1) vl_drop8_special
        have e1 : (-288 - 4 * (j : Int)) + 0 =
            (-289 - 4 * (j : Int)) + 1 := by omega
        have e2 : -52 + -1 = -40 + -13 := by omega
        rw [e1, e2] at h
        exact h
      have hRestPose :
          (Langton.run (Langton.V.drop 8).length (extEvenDyB j)).x =
              -290 - 4 * (j : Int) ∧
          (Langton.run (Langton.V.drop 8).length (extEvenDyB j)).y =
              -56 ∧
          (Langton.run (Langton.V.drop 8).length (extEvenDyB j)).dx =
              -1 ∧
          (Langton.run (Langton.V.drop 8).length (extEvenDyB j)).dy =
              0 := by
        have h := pose_run_of_foll_fin (extEvenDyB_pose j) hfollHead
          (fin_drop8_west (-288 - 4 * (j : Int)) (-52))
        exact ⟨by omega, by omega, h.2.2.1, h.2.2.2⟩
      have hRest :
          (Langton.run (rest88rotFull j).length
              (Langton.run (Langton.V.drop 8).length
                (extEvenDyB j))).black
              ((-289 - 4 * (j : Int)) + 1) (-40 + -13) =
          (Langton.run (Langton.V.drop 8).length (extEvenDyB j)).black
              ((-289 - 4 * (j : Int)) + 1) (-40 + -13) :=
        black_after_rest88rotFull_eq j hRestPose hfollRest (by omega)
          (by omega) (by omega)
      have hState :
          Langton.run (rest88rotFull j).length
              (Langton.run (Langton.V.drop 8).length (extEvenDyB j)) =
            extOddDyA j := by
        have hlen : (Langton.V.drop 8).length +
            (rest88rotFull j).length = (W88rot j).length := by
          unfold W88rot
          rw [List.length_append]
        calc Langton.run (rest88rotFull j).length
              (Langton.run (Langton.V.drop 8).length (extEvenDyB j))
            = Langton.run (W88rot j).length (extEvenDyB j) := by
              rw [← Langton.run_add, hlen]
          _ = extOddDyA j := run_W88rot_extEvenDyB j
      rw [hState] at hRest
      exact hRest.trans hHead
    · have hspec := diff152Mid_spec c hmid
      have htpl : tplRef152.col c = false := by
        apply tplRef152_diff_false
        apply List.mem_append_right
        apply List.mem_cons_of_mem
        exact List.mem_append_left diff152Far hmid
      rw [htpl]
      have h1 : (extEvenDyB j).black ((-289 - 4 * (j : Int)) + c.1)
            (-40 + c.2) = false := by
        have h := black_after_Wref88_false (extEvenDyA_pose j)
          (foll_Wref88_extEvenDyA j)
          (cx := c.1 - 1) (cy := c.2)
          (vl_Wref88_diff152Mid_prev c hmid)
        rw [run_Wref88_extEvenDyA] at h
        have e1 : (-288 - 4 * (j : Int)) + (c.1 - 1) =
            (-289 - 4 * (j : Int)) + c.1 := by omega
        rw [e1] at h
        exact h
      have h2 : (extOddDyA j).black ((-289 - 4 * (j : Int)) + c.1)
            (-40 + c.2) =
          (extEvenDyB j).black ((-289 - 4 * (j : Int)) + c.1)
            (-40 + c.2) := by
        have hnotseg :
            (((-289 - 4 * (j : Int)) + c.1) + 288 + 4 * (j : Int),
              (-40 + c.2) + 40) ∉ seg88 := by
          have e1 : ((-289 - 4 * (j : Int)) + c.1) + 288 +
              4 * (j : Int) = c.1 - 1 := by omega
          have e2 : (-40 + c.2) + 40 = c.2 := by omega
          rw [e1, e2]
          exact hspec.2.2.2
        have h := black_after_W88rot_eq j (extEvenDyB_pose j)
          (foll_W88rot_extEvenDyB j) (by omega) (by omega) (by omega)
          hnotseg
        rw [run_W88rot_extEvenDyB] at h
        exact h
      exact h2.trans h1
    · have hspec := diff152Far_spec c hfar
      have htpl : tplRef152.col c = false := by
        apply tplRef152_diff_false
        apply List.mem_append_right
        apply List.mem_cons_of_mem
        exact List.mem_append_right diff152Mid hfar
      rw [htpl]
      have h1 : (extPrevOddDyB j).black ((-289 - 4 * (j : Int)) + c.1)
            (-40 + c.2) = false := by
        have h := black_after_Wref152_false (extPrevOddDyA_pose j)
          (foll_Wref152_extPrevOddDyA j)
          (cx := c.1 - 4) (cy := c.2)
          (Or.inr (vl_Wref152_diff152Far_prev c hfar))
        rw [run_Wref152_extPrevOddDyA] at h
        have e1 : (-285 - 4 * (j : Int)) + (c.1 - 4) =
            (-289 - 4 * (j : Int)) + c.1 := by omega
        rw [e1] at h
        exact h
      have h2 : (extEvenDyA j).black ((-289 - 4 * (j : Int)) + c.1)
            (-40 + c.2) =
          (extPrevOddDyB j).black ((-289 - 4 * (j : Int)) + c.1)
            (-40 + c.2) := by
        have hnotseg :
            (((-289 - 4 * (j : Int)) + c.1) + 285 + 4 * (j : Int),
              (-40 + c.2) + 40) ∉ seg152 := by
          have e1 : ((-289 - 4 * (j : Int)) + c.1) + 285 +
              4 * (j : Int) = c.1 - 4 := by omega
          have e2 : (-40 + c.2) + 40 = c.2 := by omega
          rw [e1, e2]
          exact hspec.2.2.2.1
        have h := black_after_W152prevRot_eq j (extPrevOddDyB_pose j)
          (foll_W152prevRot_extPrevOddDyB j) (by omega) (by omega)
          (by omega) hnotseg
        rw [run_W152prevRot_extPrevOddDyB] at h
        exact h
      have h3 : (extEvenDyB j).black ((-289 - 4 * (j : Int)) + c.1)
            (-40 + c.2) =
          (extEvenDyA j).black ((-289 - 4 * (j : Int)) + c.1)
            (-40 + c.2) := by
        have h := black_after_Wref88_eq (extEvenDyA_pose j)
          (foll_Wref88_extEvenDyA j)
          (cx := c.1 - 1) (cy := c.2)
          (vl_Wref88_diff152Far_prev_nil c hfar)
        rw [run_Wref88_extEvenDyA] at h
        have e1 : (-288 - 4 * (j : Int)) + (c.1 - 1) =
            (-289 - 4 * (j : Int)) + c.1 := by omega
        rw [e1] at h
        exact h
      have h4 : (extOddDyA j).black ((-289 - 4 * (j : Int)) + c.1)
            (-40 + c.2) =
          (extEvenDyB j).black ((-289 - 4 * (j : Int)) + c.1)
            (-40 + c.2) := by
        have hnotseg :
            (((-289 - 4 * (j : Int)) + c.1) + 288 + 4 * (j : Int),
              (-40 + c.2) + 40) ∉ seg88 := by
          have e1 : ((-289 - 4 * (j : Int)) + c.1) + 288 +
              4 * (j : Int) = c.1 - 1 := by omega
          have e2 : (-40 + c.2) + 40 = c.2 := by omega
          rw [e1, e2]
          exact hspec.2.2.2.2
        have h := black_after_W88rot_eq j (extEvenDyB_pose j)
          (foll_W88rot_extEvenDyB j) (by omega) (by omega) (by omega)
          hnotseg
        rw [run_W88rot_extEvenDyB] at h
        exact h
      exact h4.trans (h3.trans (h2.trans h1))

/-! ## SegPremAt from foll of the rotated word -/

theorem segPrem88At_of_foll (j : Nat) {sB : Langton.State} {tB : State}
    (hrel : V199WallBridge.RelExt sB tB)
    (hpose : sB.x = -288 - 4 * (j : Int) ∧ sB.y = -52 ∧
      sB.dx = -1 ∧ sB.dy = 0)
    (hfoll : Langton.foll (W88rot j) sB)
    (hrefnext : ∀ c ∈ footRef152 ++ foot152,
      (run tB (18503 + 256 * j)).col
          ((-284 - 4 * (j : Int) - 1) + c.1, -35 + c.2) =
        tplRef152.col c) :
    SegPrem88At tB (-284 - 4 * (j : Int)) (-35)
      (18503 + 256 * j) := by
  have hend : (Langton.run (18503 + 256 * j) sB).x =
        -289 - 4 * (j : Int) ∧
      (Langton.run (18503 + 256 * j) sB).y = -40 ∧
      (Langton.run (18503 + 256 * j) sB).dx = 0 ∧
      (Langton.run (18503 + 256 * j) sB).dy = 1 := by
    have h := pose_run_of_foll_fin hpose hfoll (fin_W88rot j)
    rwa [length_W88rot] at h
  have hrelNext := V199WallBridge.relExt_run (18503 + 256 * j) hrel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrelNext.pos, hend.1, hend.2.1]
    exact Prod.ext (by simp only []; omega) (by simp only []; omega)
  · rw [hrelNext.dir, hend.2.2.1, hend.2.2.2]
    rfl
  · intro i hi hband1 hband2
    have hrel_i := V199WallBridge.relExt_run i hrel
    have hpos_i : (run tB i).pos =
        ((Langton.run i sB).x + 4, (Langton.run i sB).y + 5) := hrel_i.pos
    have hev := V199WallBridge.evS_mem (W88rot j) sB hfoll i
      (by rw [length_W88rot]; exact hi)
    unfold Langton.evS at hev
    rw [hpose.1, hpose.2.1, hpose.2.2.1, hpose.2.2.2] at hev
    have hband_ext1 : -53 ≤ (Langton.run i sB).y := by
      rw [hpos_i] at hband1
      simp only [] at hband1
      omega
    have hband_ext2 : (Langton.run i sB).y ≤ -42 := by
      rw [hpos_i] at hband2
      simp only [] at hband2
      omega
    have hloc := loc88rot j hev hband_ext1 hband_ext2
    rcases hloc with hseg | heast
    · left
      have e : ((run tB i).pos.1 - (-284 - 4 * (j : Int)),
            (run tB i).pos.2 - -35) =
          ((Langton.run i sB).x + 288 + 4 * (j : Int),
            (Langton.run i sB).y + 40) := by
        rw [hpos_i]
        exact Prod.ext (by simp only []; omega) (by simp only []; omega)
      rw [e]; exact hseg
    · right
      rw [hpos_i]
      simp only []
      omega
  · intro c hc
    exact hrefnext c (List.mem_append_left foot152 hc)
  · intro c hc
    exact hrefnext c (List.mem_append_right footRef152 hc)

theorem segPrem152At_of_foll (j : Nat) {sB : Langton.State} {tB : State}
    (hrel : V199WallBridge.RelExt sB tB)
    (hpose : sB.x = -289 - 4 * (j : Int) ∧ sB.y = -52 ∧
      sB.dx = 0 ∧ sB.dy = 1)
    (hfoll : Langton.foll (W152rot j) sB)
    (hrefnext : ∀ c ∈ footRef88 ++ foot88,
      (run tB (18689 + 256 * j)).col
          ((-285 - 4 * (j : Int) - 3) + c.1, -35 + c.2) =
        tplRef88.col c) :
    SegPrem152At tB (-285 - 4 * (j : Int)) (-35)
      (18689 + 256 * j) := by
  have hend : (Langton.run (18689 + 256 * j) sB).x =
        -292 - 4 * (j : Int) ∧
      (Langton.run (18689 + 256 * j) sB).y = -40 ∧
      (Langton.run (18689 + 256 * j) sB).dx = -1 ∧
      (Langton.run (18689 + 256 * j) sB).dy = 0 := by
    have h := pose_run_of_foll_fin hpose hfoll (fin_W152rot j)
    rwa [length_W152rot] at h
  have hrelNext := V199WallBridge.relExt_run (18689 + 256 * j) hrel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrelNext.pos, hend.1, hend.2.1]
    exact Prod.ext (by simp only []; omega) (by simp only []; omega)
  · rw [hrelNext.dir, hend.2.2.1, hend.2.2.2]
    rfl
  · intro i hi hband1 hband2
    have hrel_i := V199WallBridge.relExt_run i hrel
    have hpos_i : (run tB i).pos =
        ((Langton.run i sB).x + 4, (Langton.run i sB).y + 5) := hrel_i.pos
    have hev := V199WallBridge.evS_mem (W152rot j) sB hfoll i
      (by rw [length_W152rot]; exact hi)
    unfold Langton.evS at hev
    rw [hpose.1, hpose.2.1, hpose.2.2.1, hpose.2.2.2] at hev
    have hband_ext1 : -53 ≤ (Langton.run i sB).y := by
      rw [hpos_i] at hband1
      simp only [] at hband1
      omega
    have hband_ext2 : (Langton.run i sB).y ≤ -42 := by
      rw [hpos_i] at hband2
      simp only [] at hband2
      omega
    have hloc := loc152rot j hev hband_ext1 hband_ext2
    rcases hloc with hseg | heast
    · left
      have e : ((run tB i).pos.1 - (-285 - 4 * (j : Int)),
            (run tB i).pos.2 - -35) =
          ((Langton.run i sB).x + 289 + 4 * (j : Int),
            (Langton.run i sB).y + 40) := by
        rw [hpos_i]
        exact Prod.ext (by simp only []; omega) (by simp only []; omega)
      rw [e]; exact hseg
    · right
      rw [hpos_i]
      simp only []
      omega
  · intro c hc
    exact hrefnext c (List.mem_append_left foot88 hc)
  · intro c hc
    exact hrefnext c (List.mem_append_right footRef88 hc)

/-! ## Actual dy reference trajectory and SegPremAt at every lap -/

def evenStateDy (j : Nat) : State := run (evenState j) 128
def oddStateDy (j : Nat) : State := run (oddState j) 128

theorem relExt_evenDyB (j : Nat) :
    V199WallBridge.RelExt (extEvenDyB j) (run (evenStateDy j) 96) := by
  have h := V199WallBridge.relExt_run 128 (relExt_evenB j)
  have hown : run (evenStateDy j) 96 = run (run (evenState j) 96) 128 := by
    unfold evenStateDy
    rw [← run_add, ← run_add]
  rw [hown]
  exact h

theorem relExt_oddDyB (j : Nat) :
    V199WallBridge.RelExt (extOddDyB j) (run (oddStateDy j) 96) := by
  have h := V199WallBridge.relExt_run 128 (relExt_oddB j)
  have hown : run (oddStateDy j) 96 = run (run (oddState j) 96) 128 := by
    unfold oddStateDy
    rw [← run_add, ← run_add]
  rw [hown]
  exact h

theorem evenDy_anchor_S (j : Nat) :
    ∀ c ∈ footRef88 ++ foot88,
      (evenStateDy j).col ((-284 - 4 * (j : Int)) + c.1, -35 + c.2) =
        tplRef88.col c := by
  intro c hc
  have hrel : V199WallBridge.RelExt (extEvenDyA j) (evenStateDy j) :=
    V199WallBridge.relExt_run 128 (relExt_evenA j)
  rw [hrel.col]
  have h := ext_evenDyA_black_S88 j c hc
  have e1 : (-284 - 4 * (j : Int)) + c.1 - 4 =
      (-288 - 4 * (j : Int)) + c.1 := by omega
  have e2 : -35 + c.2 - 5 = -40 + c.2 := by omega
  simp only []
  rw [e1, e2]
  exact h

theorem oddDy_anchor_S (j : Nat) :
    ∀ c ∈ footRef152 ++ foot152,
      (oddStateDy j).col ((-285 - 4 * (j : Int)) + c.1, -35 + c.2) =
        tplRef152.col c := by
  intro c hc
  have hrel : V199WallBridge.RelExt (extOddDyA j) (oddStateDy j) :=
    V199WallBridge.relExt_run 128 (relExt_oddA j)
  rw [hrel.col]
  have h := ext_oddDyA_black_S152 j c hc
  have e1 : (-285 - 4 * (j : Int)) + c.1 - 4 =
      (-289 - 4 * (j : Int)) + c.1 := by omega
  have e2 : -35 + c.2 - 5 = -40 + c.2 := by omega
  simp only []
  rw [e1, e2]
  exact h

theorem run_evenDyB_L88 (j : Nat) :
    run (run (evenStateDy j) 96) (18503 + 256 * j) = oddStateDy j := by
  unfold evenStateDy oddStateDy
  rw [oddState_eq]
  simp only [← run_add]
  congr 1
  omega

theorem run_oddDyB_L152 (j : Nat) :
    run (run (oddStateDy j) 96) (18689 + 256 * j) =
      evenStateDy (j + 1) := by
  unfold evenStateDy oddStateDy
  rw [evenState_succ_eq]
  simp only [← run_add]
  congr 1
  omega

/-- **SegPrem88At discharged at every lap, dy=-16** (ay=-35). -/
theorem segPrem88At_actual_dy16 (j : Nat) :
    SegPrem88At (run (evenStateDy j) 96) (-284 - 4 * (j : Int)) (-35)
      (18503 + 256 * j) := by
  apply segPrem88At_of_foll j (relExt_evenDyB j) (extEvenDyB_pose j)
    (foll_W88rot_extEvenDyB j)
  intro c hc
  have h := oddDy_anchor_S j c hc
  rw [run_evenDyB_L88]
  have e1 : (-284 - 4 * (j : Int) - 1) + c.1 =
      (-285 - 4 * (j : Int)) + c.1 := by omega
  rw [e1]
  exact h

/-- **SegPrem152At discharged at every lap, dy=-16** (ay=-35). -/
theorem segPrem152At_actual_dy16 (j : Nat) :
    SegPrem152At (run (oddStateDy j) 96) (-285 - 4 * (j : Int)) (-35)
      (18689 + 256 * j) := by
  apply segPrem152At_of_foll j (relExt_oddDyB j) (extOddDyB_pose j)
    (foll_W152rot_extOddDyB j)
  intro c hc
  have h := evenDy_anchor_S (j + 1) c hc
  rw [run_oddDyB_L152]
  simp only [Int.natCast_add, Int.natCast_one] at h
  have e1 : (-285 - 4 * (j : Int) - 3) + c.1 =
      (-284 - 4 * ((j : Int) + 1)) + c.1 := by omega
  rw [e1]
  exact h

/-! ## Copy permanence at ay=-35 (dy=-16 slot) -/

/-- Branch anchor states for the dy=-16 slot, by the lap
recurrence (88/152 branch parts, common segment lengths). -/
def branchAnchorDy : Nat → State
  | 0 => branchStateDy
  | j + 1 => run (run (run (run (branchAnchorDy j) 88)
      (18503 + 256 * j)) 152) (18689 + 256 * j)

theorem evenStateDy_zero : evenStateDy 0 = refStateDy := by
  unfold evenStateDy refStateDy
  rw [evenState_zero]

theorem evenStateDy_succ (j : Nat) :
    evenStateDy (j + 1) =
      run (run (run (run (evenStateDy j) 96)
        (18503 + 256 * j)) 96) (18689 + 256 * j) := by
  unfold evenStateDy
  rw [evenState_succ_eq, oddState_eq]
  simp only [← run_add]
  congr 1
  omega

/-- **Copy-type permanence, south dy=-16 slot.**  Flip
(-269,-47),(-267,-46),(-268,-44) at t=1200000; for every j the
even re-anchor invariant Inv88At holds at (-284-4j,-35) and the
odd invariant Inv152At after the 88-step part and segment.
Annotated B (external Langton19 lap proof via v211, ay-core via
v214, initial finite chunks via V215CopyDyInit).  No minimality,
world-first, priority, complete-originality, moving/interacting
joint, or multi-slot claim. -/
theorem copy_permanent_dy16 (j : Nat) :
    Inv88At (branchAnchorDy j) (evenStateDy j)
        (-284 - 4 * (j : Int)) (-35) ∧
      Inv152At (run (run (branchAnchorDy j) 88) (18503 + 256 * j))
        (run (run (evenStateDy j) 96) (18503 + 256 * j))
        (-284 - 4 * (j : Int) - 1) (-35) := by
  have h := copy_cycle_conditional_at
    (S := branchAnchorDy) (T := evenStateDy)
    (L88 := fun j => 18503 + 256 * j)
    (L152 := fun j => 18689 + 256 * j)
    (ax0 := -284) (ay := -35)
    (by rw [evenStateDy_zero]; exact initial_inv88At_dy16)
    (fun j => rfl)
    (fun j => evenStateDy_succ j)
    (fun j _ => segPrem88At_actual_dy16 j)
    (fun j _ => by
      have hstate : run (run (run (evenStateDy j) 96)
            (18503 + 256 * j)) 96 =
          run (oddStateDy j) 96 := by
        rw [run_evenDyB_L88]
      rw [hstate]
      have e : -284 - 4 * (j : Int) - 1 = -285 - 4 * (j : Int) := by
        omega
      rw [e]
      exact segPrem152At_actual_dy16 j)
    j
  exact h

#print axioms loc88rot
#print axioms loc152rot
#print axioms ext_evenDyA_black_S88
#print axioms ext_oddDyA_black_S152
#print axioms segPrem88At_actual_dy16
#print axioms segPrem152At_actual_dy16
#print axioms copy_permanent_dy16
end V215CopyDySegPrem
