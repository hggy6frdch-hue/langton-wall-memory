import V210CopySegment
import V199WallBridge

/-! v211: discharge of the v210 segment premises SegPrem88/SegPrem152
from the external Langton19 lap word.

Mechanism: Aether-254's copy-type joint; 19-black spiral:
blueprint202609 (attribution required).  External lap proof:
offroad-ant's Langton19.lean, MIT License (imported via
V199WallBridge, already-approved scope).  Coordinate correspondence
own = external + (4,5) (V199WallBridge.RelExt).

Anchor identification (verified against the lap word; this corrects
the index origin in the v210 note): with j counted from the k=4
anchor (ax = -284), the even anchor is in lap m = 63+j, segment 12
at seg-start+168 (B at +264), and the odd anchor is in lap
64+j, segment 4 at seg-start+187 (B at +283).  (The v210 values
m = 61+j / 62+j are the same statement with j counted from k=0,
ax = -276.)  Segment lengths are L88 = 18503+256j and
L152 = 18689+256j.

This file proves (annotated B, external-theorem-dependent):
`segPrem88_actual` / `segPrem152_actual`: for the actual reference
trajectory (own initial state `ownInit`) at the even/odd anchors
`evenState j` / `oddState j`, the v210 segment premises hold:
segment end pose, band localisation of segment visits (only the
seg88/seg152 cells near B, or x >= -263), and the reference
template at the next anchor (refnext/refnextB: footRef colours from
the first-visit reading word Wref152/Wref88, and the remaining
branch-footprint colours by finite visit-list phase propagation
through the neighbouring reference parts and segments, using band
localisation for the segment phases).  Also anchor pose/dir/reference
template and the time recurrences between anchors.

NOT proved here (D): the initial invariant Inv88 at k=4 for the
branch/reference pair (diff profile and containment at the first
anchor), hence still no unconditional copy-type permanence,
minimality, world-first, priority or complete-originality claim.
No incomplete proofs, no native evaluation. -/
namespace V211CopySegPrem
open V69TrackA V209CopyTemplate V210CopySegment
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-! ## Words: reference parts, segments, lap prefixes/suffixes -/
def Wref88 : List Bool :=
  Langton.V.drop 8 ++ (Langton.V ++ (Langton.V ++ (Langton.V.take 8)))
def Wref152 : List Bool :=
  Langton.V.drop 27 ++ (Langton.V ++ (Langton.V ++ (Langton.V.take 27)))
def prefixEvenA (j : Nat) : List Bool :=
  Langton.reps (68+j) ++ (Langton.w0 ++ (Langton.reps (68+j) ++ (Langton.w1 ++ (Langton.reps (68+j) ++ (Langton.w2 ++ (Langton.reps (70+j) ++ (([] : List Bool) ++ (Langton.reps (68+j) ++ (Langton.w2 ++ (Langton.reps (70+j) ++ (([] : List Bool) ++ (Langton.reps (67+j) ++ (Langton.w3 ++ (Langton.reps (68+j) ++ (Langton.w4 ++ (Langton.reps (68+j) ++ (Langton.w5 ++ (Langton.reps (68+j) ++ (Langton.w4 ++ (Langton.reps (68+j) ++ (Langton.w6 ++ (Langton.reps (71+j) ++ (([] : List Bool) ++ (Langton.reps (5) ++ (Langton.V.take 8)))))))))))))))))))))))))
def prefixEvenB (j : Nat) : List Bool :=
  Langton.reps (68+j) ++ (Langton.w0 ++ (Langton.reps (68+j) ++ (Langton.w1 ++ (Langton.reps (68+j) ++ (Langton.w2 ++ (Langton.reps (70+j) ++ (([] : List Bool) ++ (Langton.reps (68+j) ++ (Langton.w2 ++ (Langton.reps (70+j) ++ (([] : List Bool) ++ (Langton.reps (67+j) ++ (Langton.w3 ++ (Langton.reps (68+j) ++ (Langton.w4 ++ (Langton.reps (68+j) ++ (Langton.w5 ++ (Langton.reps (68+j) ++ (Langton.w4 ++ (Langton.reps (68+j) ++ (Langton.w6 ++ (Langton.reps (71+j) ++ (([] : List Bool) ++ (Langton.reps (8) ++ (Langton.V.take 8)))))))))))))))))))))))))
def suffixEvenLap (j : Nat) : List Bool :=
  Langton.V.drop 8 ++ (Langton.reps (58+j) ++ (Langton.w6 ++ (Langton.reps (71+j) ++ (([] : List Bool) ++ (Langton.reps (66+j) ++ (Langton.w7 ++ (Langton.reps (69+j) ++ (Langton.w1))))))))
def W88 (j : Nat) : List Bool :=
  Langton.V.drop 8 ++ (Langton.reps (58+j) ++ (Langton.w6 ++ (Langton.reps (71+j) ++ (([] : List Bool) ++ (Langton.reps (66+j) ++ (Langton.w7 ++ (Langton.reps (69+j) ++ (Langton.w1 ++ (Langton.reps (69+j) ++ (Langton.w0 ++ (Langton.reps (69+j) ++ (Langton.w1 ++ (Langton.reps (69+j) ++ (Langton.w2 ++ (Langton.reps (71+j) ++ (([] : List Bool) ++ (Langton.reps (5) ++ (Langton.V.take 27))))))))))))))))))
def prefixOddA (j : Nat) : List Bool :=
  Langton.reps (69+j) ++ (Langton.w0 ++ (Langton.reps (69+j) ++ (Langton.w1 ++ (Langton.reps (69+j) ++ (Langton.w2 ++ (Langton.reps (71+j) ++ (([] : List Bool) ++ (Langton.reps (5) ++ (Langton.V.take 27)))))))))
def prefixOddB (j : Nat) : List Bool :=
  Langton.reps (69+j) ++ (Langton.w0 ++ (Langton.reps (69+j) ++ (Langton.w1 ++ (Langton.reps (69+j) ++ (Langton.w2 ++ (Langton.reps (71+j) ++ (([] : List Bool) ++ (Langton.reps (8) ++ (Langton.V.take 27)))))))))
def restOddB (j : Nat) : List Bool :=
  Langton.V.drop 27 ++ (Langton.reps (60+j) ++ (Langton.w2 ++ (Langton.reps (71+j) ++ (([] : List Bool) ++ (Langton.reps (68+j) ++ (Langton.w3 ++ (Langton.reps (69+j) ++ (Langton.w4 ++ (Langton.reps (69+j) ++ (Langton.w5 ++ (Langton.reps (69+j) ++ (Langton.w4 ++ (Langton.reps (69+j) ++ (Langton.w6 ++ (Langton.reps (72+j) ++ (([] : List Bool) ++ (Langton.reps (68+j) ++ (Langton.w6 ++ (Langton.reps (72+j) ++ (([] : List Bool) ++ (Langton.reps (67+j) ++ (Langton.w7 ++ (Langton.reps (70+j) ++ (Langton.w1))))))))))))))))))))))))
def W152 (j : Nat) : List Bool :=
  Langton.V.drop 27 ++ (Langton.V ++ (Langton.reps (59+j) ++ (Langton.w2 ++ (Langton.reps (71+j) ++ (([] : List Bool) ++ (Langton.reps (68+j) ++ (Langton.w3 ++ (Langton.reps (69+j) ++ (Langton.w4 ++ (Langton.reps (69+j) ++ (Langton.w5 ++ (Langton.reps (69+j) ++ (Langton.w4 ++ (Langton.reps (69+j) ++ (Langton.w6 ++ (Langton.reps (72+j) ++ (([] : List Bool) ++ (Langton.reps (5) ++ (Langton.V.take 8)))))))))))))))))))
def suffixOddLap (j : Nat) : List Bool :=
  Langton.V.drop 27 ++ (Langton.reps (60+j) ++ (Langton.w2 ++ (Langton.reps (71+j) ++ (([] : List Bool) ++ (Langton.reps (68+j) ++ (Langton.w3 ++ (Langton.reps (69+j) ++ (Langton.w4 ++ (Langton.reps (69+j) ++ (Langton.w5 ++ (Langton.reps (69+j) ++ (Langton.w4 ++ (Langton.reps (69+j) ++ (Langton.w6 ++ (Langton.reps (72+j) ++ (([] : List Bool) ++ (Langton.reps (8) ++ (Langton.V.take 8))))))))))))))))))
def restAfterBeven (j : Nat) : List Bool :=
  Langton.V.drop 8 ++ (Langton.reps (59+j) ++ (Langton.w6 ++ (Langton.reps (72+j) ++ (([] : List Bool) ++ (Langton.reps (67+j) ++ (Langton.w7 ++ (Langton.reps (70+j) ++ (Langton.w1))))))))
def prefixOddAprev (j : Nat) : List Bool :=
  Langton.reps (68+j) ++ (Langton.w0 ++ (Langton.reps (68+j) ++ (Langton.w1 ++ (Langton.reps (68+j) ++ (Langton.w2 ++ (Langton.reps (70+j) ++ (([] : List Bool) ++ (Langton.reps (5) ++ (Langton.V.take 27)))))))))
def prefixOddBprev (j : Nat) : List Bool :=
  Langton.reps (68+j) ++ (Langton.w0 ++ (Langton.reps (68+j) ++ (Langton.w1 ++ (Langton.reps (68+j) ++ (Langton.w2 ++ (Langton.reps (70+j) ++ (([] : List Bool) ++ (Langton.reps (8) ++ (Langton.V.take 27)))))))))
def restOddBprev (j : Nat) : List Bool :=
  Langton.V.drop 27 ++ (Langton.reps (59+j) ++ (Langton.w2 ++ (Langton.reps (70+j) ++ (([] : List Bool) ++ (Langton.reps (67+j) ++ (Langton.w3 ++ (Langton.reps (68+j) ++ (Langton.w4 ++ (Langton.reps (68+j) ++ (Langton.w5 ++ (Langton.reps (68+j) ++ (Langton.w4 ++ (Langton.reps (68+j) ++ (Langton.w6 ++ (Langton.reps (71+j) ++ (([] : List Bool) ++ (Langton.reps (67+j) ++ (Langton.w6 ++ (Langton.reps (71+j) ++ (([] : List Bool) ++ (Langton.reps (66+j) ++ (Langton.w7 ++ (Langton.reps (69+j) ++ (Langton.w1))))))))))))))))))))))))
def W152prev (j : Nat) : List Bool :=
  Langton.V.drop 27 ++ (Langton.V ++ (Langton.reps (58+j) ++ (Langton.w2 ++ (Langton.reps (70+j) ++ (([] : List Bool) ++ (Langton.reps (67+j) ++ (Langton.w3 ++ (Langton.reps (68+j) ++ (Langton.w4 ++ (Langton.reps (68+j) ++ (Langton.w5 ++ (Langton.reps (68+j) ++ (Langton.w4 ++ (Langton.reps (68+j) ++ (Langton.w6 ++ (Langton.reps (71+j) ++ (([] : List Bool) ++ (Langton.reps (5) ++ (Langton.V.take 8)))))))))))))))))))
def suffixOddLapPrev (j : Nat) : List Bool :=
  Langton.V.drop 27 ++ (Langton.reps (59+j) ++ (Langton.w2 ++ (Langton.reps (70+j) ++ (([] : List Bool) ++ (Langton.reps (67+j) ++ (Langton.w3 ++ (Langton.reps (68+j) ++ (Langton.w4 ++ (Langton.reps (68+j) ++ (Langton.w5 ++ (Langton.reps (68+j) ++ (Langton.w4 ++ (Langton.reps (68+j) ++ (Langton.w6 ++ (Langton.reps (71+j) ++ (([] : List Bool) ++ (Langton.reps (8) ++ (Langton.V.take 8))))))))))))))))))
def rest88 (j : Nat) : List Bool :=
  Langton.reps (58+j) ++ (Langton.w6 ++ (Langton.reps (71+j) ++ (([] : List Bool) ++ (Langton.reps (66+j) ++ (Langton.w7 ++ (Langton.reps (69+j) ++ (Langton.w1 ++ (Langton.reps (69+j) ++ (Langton.w0 ++ (Langton.reps (69+j) ++ (Langton.w1 ++ (Langton.reps (69+j) ++ (Langton.w2 ++ (Langton.reps (71+j) ++ (([] : List Bool) ++ (Langton.reps (5) ++ (Langton.V.take 27)))))))))))))))))
/-! ## Generic word/fin/ev lemmas -/

theorem fin_fixed {w : List Bool} {dx dy a b dx' dy' : Int}
    (h : Langton.fin w 0 0 dx dy = (a, b, dx', dy')) (x y : Int) :
    Langton.fin w x y dx dy = (a + x, b + y, dx', dy') := by
  have h2 := Langton.fin_shift w 0 0 dx dy x y
  rw [h] at h2
  simpa using h2

theorem fin_nil (x y dx dy : Int) :
    Langton.fin [] x y dx dy = (x, y, dx, dy) := rfl

theorem ev_nil (x y dx dy : Int) :
    Langton.ev [] x y dx dy = [] := rfl

theorem ev_fixed_of_origin {w : List Bool} {dx dy : Int}
    {P : Int × Int → Prop}
    (h : ∀ e ∈ Langton.ev w 0 0 dx dy, P (e.1, e.2.1))
    {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev w x y dx dy) :
    P (e.1 - x, e.2.1 - y) := by
  have h2 := Langton.ev_shift w 0 0 dx dy x y
  simp only [Int.zero_add] at h2
  rw [h2] at he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
  have h3 := h e0 he0
  simpa [Langton.sh] using h3
theorem fin_V_east (x y : Int) :
    Langton.fin (Langton.V) x y (1) (0) = (0 + x, 4 + y, 1, 0) :=
  fin_fixed (w := Langton.V) (dx := 1) (dy := 0) (a := 0) (b := 4)
    (dx' := 1) (dy' := 0) (by decide +kernel) x y
theorem ev_V_east_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.V) x y (1) (0)) :
    -4 ≤ e.1 - x ∧ e.1 - x ≤ 0 ∧ -1 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 4 :=
  ev_fixed_of_origin (P := fun p : Int × Int => -4 ≤ p.1 ∧ p.1 ≤ 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 4) (by decide +kernel) he
theorem fin_V_north (x y : Int) :
    Langton.fin (Langton.V) x y (0) (1) = (-4 + x, 0 + y, 0, 1) :=
  fin_fixed (w := Langton.V) (dx := 0) (dy := 1) (a := -4) (b := 0)
    (dx' := 0) (dy' := 1) (by decide +kernel) x y
theorem ev_V_north_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.V) x y (0) (1)) :
    -4 ≤ e.1 - x ∧ e.1 - x ≤ 1 ∧ -4 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 0 :=
  ev_fixed_of_origin (P := fun p : Int × Int => -4 ≤ p.1 ∧ p.1 ≤ 1 ∧ -4 ≤ p.2 ∧ p.2 ≤ 0) (by decide +kernel) he
theorem fin_V_west (x y : Int) :
    Langton.fin (Langton.V) x y (-1) (0) = (0 + x, -4 + y, -1, 0) :=
  fin_fixed (w := Langton.V) (dx := -1) (dy := 0) (a := 0) (b := -4)
    (dx' := -1) (dy' := 0) (by decide +kernel) x y
theorem ev_V_west_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.V) x y (-1) (0)) :
    0 ≤ e.1 - x ∧ e.1 - x ≤ 4 ∧ -4 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 1 :=
  ev_fixed_of_origin (P := fun p : Int × Int => 0 ≤ p.1 ∧ p.1 ≤ 4 ∧ -4 ≤ p.2 ∧ p.2 ≤ 1) (by decide +kernel) he
theorem fin_V_south (x y : Int) :
    Langton.fin (Langton.V) x y (0) (-1) = (4 + x, 0 + y, 0, -1) :=
  fin_fixed (w := Langton.V) (dx := 0) (dy := -1) (a := 4) (b := 0)
    (dx' := 0) (dy' := -1) (by decide +kernel) x y
theorem ev_V_south_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.V) x y (0) (-1)) :
    -1 ≤ e.1 - x ∧ e.1 - x ≤ 4 ∧ 0 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 4 :=
  ev_fixed_of_origin (P := fun p : Int × Int => -1 ≤ p.1 ∧ p.1 ≤ 4 ∧ 0 ≤ p.2 ∧ p.2 ≤ 4) (by decide +kernel) he
theorem fin_drop8_west (x y : Int) :
    Langton.fin (Langton.V.drop 8) x y (-1) (0) = (-2 + x, -4 + y, -1, 0) :=
  fin_fixed (w := Langton.V.drop 8) (dx := -1) (dy := 0) (a := -2) (b := -4)
    (dx' := -1) (dy' := 0) (by decide +kernel) x y
theorem ev_drop8_west_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.V.drop 8) x y (-1) (0)) :
    -1 ≤ e.1 - x ∧ e.1 - x ≤ 2 ∧ -4 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 0 :=
  ev_fixed_of_origin (P := fun p : Int × Int => -1 ≤ p.1 ∧ p.1 ≤ 2 ∧ -4 ≤ p.2 ∧ p.2 ≤ 0) (by decide +kernel) he
theorem fin_take8_west (x y : Int) :
    Langton.fin (Langton.V.take 8) x y (-1) (0) = (2 + x, 0 + y, -1, 0) :=
  fin_fixed (w := Langton.V.take 8) (dx := -1) (dy := 0) (a := 2) (b := 0)
    (dx' := -1) (dy' := 0) (by decide +kernel) x y
theorem ev_take8_west_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.V.take 8) x y (-1) (0)) :
    0 ≤ e.1 - x ∧ e.1 - x ≤ 3 ∧ -1 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 1 :=
  ev_fixed_of_origin (P := fun p : Int × Int => 0 ≤ p.1 ∧ p.1 ≤ 3 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1) (by decide +kernel) he
theorem fin_drop27_north (x y : Int) :
    Langton.fin (Langton.V.drop 27) x y (0) (1) = (-3 + x, -2 + y, -1, 0) :=
  fin_fixed (w := Langton.V.drop 27) (dx := 0) (dy := 1) (a := -3) (b := -2)
    (dx' := -1) (dy' := 0) (by decide +kernel) x y
theorem ev_drop27_north_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.V.drop 27) x y (0) (1)) :
    -2 ≤ e.1 - x ∧ e.1 - x ≤ 0 ∧ -2 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 0 :=
  ev_fixed_of_origin (P := fun p : Int × Int => -2 ≤ p.1 ∧ p.1 ≤ 0 ∧ -2 ≤ p.2 ∧ p.2 ≤ 0) (by decide +kernel) he
theorem fin_take27_west (x y : Int) :
    Langton.fin (Langton.V.take 27) x y (-1) (0) = (3 + x, -2 + y, 0, 1) :=
  fin_fixed (w := Langton.V.take 27) (dx := -1) (dy := 0) (a := 3) (b := -2)
    (dx' := 0) (dy' := 1) (by decide +kernel) x y
theorem ev_take27_west_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.V.take 27) x y (-1) (0)) :
    0 ≤ e.1 - x ∧ e.1 - x ≤ 4 ∧ -3 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 1 :=
  ev_fixed_of_origin (P := fun p : Int × Int => 0 ≤ p.1 ∧ p.1 ≤ 4 ∧ -3 ≤ p.2 ∧ p.2 ≤ 1) (by decide +kernel) he
theorem fin_w0_east (x y : Int) :
    Langton.fin (Langton.w0) x y (1) (0) = (-9 + x, 14 + y, 0, 1) :=
  fin_fixed (w := Langton.w0) (dx := 1) (dy := 0) (a := -9) (b := 14)
    (dx' := 0) (dy' := 1) (by decide +kernel) x y
theorem ev_w0_east_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.w0) x y (1) (0)) :
    -9 ≤ e.1 - x ∧ e.1 - x ≤ 0 ∧ -1 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 15 :=
  ev_fixed_of_origin (P := fun p : Int × Int => -9 ≤ p.1 ∧ p.1 ≤ 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 15) (by decide +kernel) he
theorem fin_w1_east (x y : Int) :
    Langton.fin (Langton.w1) x y (1) (0) = (0 + x, 6 + y, 1, 0) :=
  fin_fixed (w := Langton.w1) (dx := 1) (dy := 0) (a := 0) (b := 6)
    (dx' := 1) (dy' := 0) (by decide +kernel) x y
theorem ev_w1_east_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.w1) x y (1) (0)) :
    -4 ≤ e.1 - x ∧ e.1 - x ≤ 0 ∧ -1 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 6 :=
  ev_fixed_of_origin (P := fun p : Int × Int => -4 ≤ p.1 ∧ p.1 ≤ 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 6) (by decide +kernel) he
theorem fin_w1_north (x y : Int) :
    Langton.fin (Langton.w1) x y (0) (1) = (-6 + x, 0 + y, 0, 1) :=
  fin_fixed (w := Langton.w1) (dx := 0) (dy := 1) (a := -6) (b := 0)
    (dx' := 0) (dy' := 1) (by decide +kernel) x y
theorem ev_w1_north_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.w1) x y (0) (1)) :
    -6 ≤ e.1 - x ∧ e.1 - x ≤ 1 ∧ -4 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 0 :=
  ev_fixed_of_origin (P := fun p : Int × Int => -6 ≤ p.1 ∧ p.1 ≤ 1 ∧ -4 ≤ p.2 ∧ p.2 ≤ 0) (by decide +kernel) he
theorem fin_w2_north (x y : Int) :
    Langton.fin (Langton.w2) x y (0) (1) = (-14 + x, -9 + y, -1, 0) :=
  fin_fixed (w := Langton.w2) (dx := 0) (dy := 1) (a := -14) (b := -9)
    (dx' := -1) (dy' := 0) (by decide +kernel) x y
theorem ev_w2_north_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.w2) x y (0) (1)) :
    -15 ≤ e.1 - x ∧ e.1 - x ≤ 1 ∧ -9 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 0 :=
  ev_fixed_of_origin (P := fun p : Int × Int => -15 ≤ p.1 ∧ p.1 ≤ 1 ∧ -9 ≤ p.2 ∧ p.2 ≤ 0) (by decide +kernel) he
theorem fin_w2_west (x y : Int) :
    Langton.fin (Langton.w2) x y (-1) (0) = (9 + x, -14 + y, 0, -1) :=
  fin_fixed (w := Langton.w2) (dx := -1) (dy := 0) (a := 9) (b := -14)
    (dx' := 0) (dy' := -1) (by decide +kernel) x y
theorem ev_w2_west_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.w2) x y (-1) (0)) :
    0 ≤ e.1 - x ∧ e.1 - x ≤ 9 ∧ -15 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 1 :=
  ev_fixed_of_origin (P := fun p : Int × Int => 0 ≤ p.1 ∧ p.1 ≤ 9 ∧ -15 ≤ p.2 ∧ p.2 ≤ 1) (by decide +kernel) he
theorem fin_w3_south (x y : Int) :
    Langton.fin (Langton.w3) x y (0) (-1) = (18 + x, 9 + y, 1, 0) :=
  fin_fixed (w := Langton.w3) (dx := 0) (dy := -1) (a := 18) (b := 9)
    (dx' := 1) (dy' := 0) (by decide +kernel) x y
theorem ev_w3_south_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.w3) x y (0) (-1)) :
    -1 ≤ e.1 - x ∧ e.1 - x ≤ 19 ∧ 0 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 9 :=
  ev_fixed_of_origin (P := fun p : Int × Int => -1 ≤ p.1 ∧ p.1 ≤ 19 ∧ 0 ≤ p.2 ∧ p.2 ≤ 9) (by decide +kernel) he
theorem fin_w4_east (x y : Int) :
    Langton.fin (Langton.w4) x y (1) (0) = (0 + x, 6 + y, 1, 0) :=
  fin_fixed (w := Langton.w4) (dx := 1) (dy := 0) (a := 0) (b := 6)
    (dx' := 1) (dy' := 0) (by decide +kernel) x y
theorem ev_w4_east_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.w4) x y (1) (0)) :
    -6 ≤ e.1 - x ∧ e.1 - x ≤ 0 ∧ -1 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 6 :=
  ev_fixed_of_origin (P := fun p : Int × Int => -6 ≤ p.1 ∧ p.1 ≤ 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 6) (by decide +kernel) he
theorem fin_w4_north (x y : Int) :
    Langton.fin (Langton.w4) x y (0) (1) = (-6 + x, 0 + y, 0, 1) :=
  fin_fixed (w := Langton.w4) (dx := 0) (dy := 1) (a := -6) (b := 0)
    (dx' := 0) (dy' := 1) (by decide +kernel) x y
theorem ev_w4_north_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.w4) x y (0) (1)) :
    -6 ≤ e.1 - x ∧ e.1 - x ≤ 1 ∧ -6 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 0 :=
  ev_fixed_of_origin (P := fun p : Int × Int => -6 ≤ p.1 ∧ p.1 ≤ 1 ∧ -6 ≤ p.2 ∧ p.2 ≤ 0) (by decide +kernel) he
theorem fin_w5_east (x y : Int) :
    Langton.fin (Langton.w5) x y (1) (0) = (-9 + x, 18 + y, 0, 1) :=
  fin_fixed (w := Langton.w5) (dx := 1) (dy := 0) (a := -9) (b := 18)
    (dx' := 0) (dy' := 1) (by decide +kernel) x y
theorem ev_w5_east_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.w5) x y (1) (0)) :
    -9 ≤ e.1 - x ∧ e.1 - x ≤ 0 ∧ -1 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 19 :=
  ev_fixed_of_origin (P := fun p : Int × Int => -9 ≤ p.1 ∧ p.1 ≤ 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 19) (by decide +kernel) he
theorem fin_w6_west (x y : Int) :
    Langton.fin (Langton.w6) x y (-1) (0) = (9 + x, -18 + y, 0, -1) :=
  fin_fixed (w := Langton.w6) (dx := -1) (dy := 0) (a := 9) (b := -18)
    (dx' := 0) (dy' := -1) (by decide +kernel) x y
theorem ev_w6_west_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.w6) x y (-1) (0)) :
    0 ≤ e.1 - x ∧ e.1 - x ≤ 9 ∧ -19 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 1 :=
  ev_fixed_of_origin (P := fun p : Int × Int => 0 ≤ p.1 ∧ p.1 ≤ 9 ∧ -19 ≤ p.2 ∧ p.2 ≤ 1) (by decide +kernel) he
theorem fin_w6_north (x y : Int) :
    Langton.fin (Langton.w6) x y (0) (1) = (-18 + x, -9 + y, -1, 0) :=
  fin_fixed (w := Langton.w6) (dx := 0) (dy := 1) (a := -18) (b := -9)
    (dx' := -1) (dy' := 0) (by decide +kernel) x y
theorem ev_w6_north_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.w6) x y (0) (1)) :
    -19 ≤ e.1 - x ∧ e.1 - x ≤ 1 ∧ -9 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 0 :=
  ev_fixed_of_origin (P := fun p : Int × Int => -19 ≤ p.1 ∧ p.1 ≤ 1 ∧ -9 ≤ p.2 ∧ p.2 ≤ 0) (by decide +kernel) he
theorem fin_w7_south (x y : Int) :
    Langton.fin (Langton.w7) x y (0) (-1) = (22 + x, 9 + y, 1, 0) :=
  fin_fixed (w := Langton.w7) (dx := 0) (dy := -1) (a := 22) (b := 9)
    (dx' := 1) (dy' := 0) (by decide +kernel) x y
theorem ev_w7_south_bounds {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.w7) x y (0) (-1)) :
    -1 ≤ e.1 - x ∧ e.1 - x ≤ 23 ∧ 0 ≤ e.2.1 - y ∧ e.2.1 - y ≤ 9 :=
  ev_fixed_of_origin (P := fun p : Int × Int => -1 ≤ p.1 ∧ p.1 ≤ 23 ∧ 0 ≤ p.2 ∧ p.2 ≤ 9) (by decide +kernel) he

/-- Band cells of the even segment head (drop-8 of V, heading west). -/
theorem ev_drop8_seg88 {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.V.drop 8) x y (-1) 0)
    (hband : -1 ≤ e.2.1 - y) :
    (e.1 - x, e.2.1 - y - 12) ∈ seg88 :=
  ev_fixed_of_origin
    (P := fun p : Int × Int => -1 ≤ p.2 → (p.1, p.2 - 12) ∈ seg88)
    (by decide +kernel) he hband

/-- Band cells of the odd segment head (drop-27 of V, heading north). -/
theorem ev_drop27_seg152 {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.V.drop 27) x y 0 1)
    (hband : -1 ≤ e.2.1 - y) :
    (e.1 - x, e.2.1 - y - 12) ∈ seg152 :=
  ev_fixed_of_origin
    (P := fun p : Int × Int => -1 ≤ p.2 → (p.1, p.2 - 12) ∈ seg152)
    (by decide +kernel) he hband

/-- Top-row band cells of the first full V after the odd segment head. -/
theorem ev_V_west_seg152 {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev Langton.V x y (-1) 0)
    (hband : 1 ≤ e.2.1 - y) :
    (e.1 - x - 3, e.2.1 - y - 14) ∈ seg152 :=
  ev_fixed_of_origin
    (P := fun p : Int × Int => 1 ≤ p.2 → (p.1 - 3, p.2 - 14) ∈ seg152)
    (by decide +kernel) he hband

/-! ## Reps: fin and visit bounds -/
theorem fin_reps_east (n : Nat) (x y : Int) :
    Langton.fin (Langton.reps n) x y (1) (0) =
      (x + 0 * (n : Int), y + 4 * (n : Int), 1, 0) := by
  have h := (Langton.reps_ev (0) (4) (1) (0)
    (fun x y => by
      rw [fin_V_east]
      refine Prod.ext (by simp only []; omega)
        (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))) n x y).2
  rw [h]
  refine Prod.ext (by simp only []; omega)
    (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))

theorem ev_reps_east_bounds {n : Nat} {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.reps n) x y (1) (0)) :
    ∃ q : Nat, q < n ∧
      -4 + 0 * (q : Int) ≤ e.1 - x ∧
      e.1 - x ≤ 0 + 0 * (q : Int) ∧
      -1 + 4 * (q : Int) ≤ e.2.1 - y ∧
      e.2.1 - y ≤ 4 + 4 * (q : Int) := by
  have h := (Langton.reps_ev (0) (4) (1) (0)
    (fun x y => by
      rw [fin_V_east]
      refine Prod.ext (by simp only []; omega)
        (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))) n x y).1
  rw [h] at he
  obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
  have hb := ev_V_east_bounds he0
  refine ⟨q, List.mem_range.mp hq, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Langton.sh] <;> omega
theorem fin_reps_north (n : Nat) (x y : Int) :
    Langton.fin (Langton.reps n) x y (0) (1) =
      (x + -4 * (n : Int), y + 0 * (n : Int), 0, 1) := by
  have h := (Langton.reps_ev (-4) (0) (0) (1)
    (fun x y => by
      rw [fin_V_north]
      refine Prod.ext (by simp only []; omega)
        (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))) n x y).2
  rw [h]
  refine Prod.ext (by simp only []; omega)
    (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))

theorem ev_reps_north_bounds {n : Nat} {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.reps n) x y (0) (1)) :
    ∃ q : Nat, q < n ∧
      -4 + -4 * (q : Int) ≤ e.1 - x ∧
      e.1 - x ≤ 1 + -4 * (q : Int) ∧
      -4 + 0 * (q : Int) ≤ e.2.1 - y ∧
      e.2.1 - y ≤ 0 + 0 * (q : Int) := by
  have h := (Langton.reps_ev (-4) (0) (0) (1)
    (fun x y => by
      rw [fin_V_north]
      refine Prod.ext (by simp only []; omega)
        (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))) n x y).1
  rw [h] at he
  obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
  have hb := ev_V_north_bounds he0
  refine ⟨q, List.mem_range.mp hq, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Langton.sh] <;> omega
theorem fin_reps_west (n : Nat) (x y : Int) :
    Langton.fin (Langton.reps n) x y (-1) (0) =
      (x + 0 * (n : Int), y + -4 * (n : Int), -1, 0) := by
  have h := (Langton.reps_ev (0) (-4) (-1) (0)
    (fun x y => by
      rw [fin_V_west]
      refine Prod.ext (by simp only []; omega)
        (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))) n x y).2
  rw [h]
  refine Prod.ext (by simp only []; omega)
    (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))

theorem ev_reps_west_bounds {n : Nat} {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.reps n) x y (-1) (0)) :
    ∃ q : Nat, q < n ∧
      0 + 0 * (q : Int) ≤ e.1 - x ∧
      e.1 - x ≤ 4 + 0 * (q : Int) ∧
      -4 + -4 * (q : Int) ≤ e.2.1 - y ∧
      e.2.1 - y ≤ 1 + -4 * (q : Int) := by
  have h := (Langton.reps_ev (0) (-4) (-1) (0)
    (fun x y => by
      rw [fin_V_west]
      refine Prod.ext (by simp only []; omega)
        (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))) n x y).1
  rw [h] at he
  obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
  have hb := ev_V_west_bounds he0
  refine ⟨q, List.mem_range.mp hq, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Langton.sh] <;> omega
theorem fin_reps_south (n : Nat) (x y : Int) :
    Langton.fin (Langton.reps n) x y (0) (-1) =
      (x + 4 * (n : Int), y + 0 * (n : Int), 0, -1) := by
  have h := (Langton.reps_ev (4) (0) (0) (-1)
    (fun x y => by
      rw [fin_V_south]
      refine Prod.ext (by simp only []; omega)
        (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))) n x y).2
  rw [h]
  refine Prod.ext (by simp only []; omega)
    (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))

theorem ev_reps_south_bounds {n : Nat} {x y : Int} {e : Langton.Ev}
    (he : e ∈ Langton.ev (Langton.reps n) x y (0) (-1)) :
    ∃ q : Nat, q < n ∧
      -1 + 4 * (q : Int) ≤ e.1 - x ∧
      e.1 - x ≤ 4 + 4 * (q : Int) ∧
      0 + 0 * (q : Int) ≤ e.2.1 - y ∧
      e.2.1 - y ≤ 4 + 0 * (q : Int) := by
  have h := (Langton.reps_ev (4) (0) (0) (-1)
    (fun x y => by
      rw [fin_V_south]
      refine Prod.ext (by simp only []; omega)
        (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))) n x y).1
  rw [h] at he
  obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
  have hb := ev_V_south_bounds he0
  refine ⟨q, List.mem_range.mp hq, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Langton.sh] <;> omega

/-! ## Segment end poses and prefix end poses (fin computation) -/

theorem fin_W88 (j : Nat) :
    Langton.fin (W88 j) (-288 - 4 * (j : Int)) (-36) (-1) 0 =
      (-289 - 4 * (j : Int), -24, 0, 1) := by
  unfold W88
  simp only [Langton.fin_append, fin_nil, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south]
  refine Prod.ext (by simp only []; omega)
    (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))

theorem fin_W152 (j : Nat) :
    Langton.fin (W152 j) (-289 - 4 * (j : Int)) (-36) 0 1 =
      (-292 - 4 * (j : Int), -24, -1, 0) := by
  unfold W152
  simp only [Langton.fin_append, fin_nil, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south]
  refine Prod.ext (by simp only []; omega)
    (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))

theorem fin_prefixEvenA (j : Nat) :
    Langton.fin (prefixEvenA j) (285 + 4 * (j : Int)) 1 1 0 =
      (-288 - 4 * (j : Int), -24, -1, 0) := by
  unfold prefixEvenA
  simp only [Langton.fin_append, fin_nil, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south]
  refine Prod.ext (by simp only []; omega)
    (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))

theorem fin_prefixEvenB (j : Nat) :
    Langton.fin (prefixEvenB j) (285 + 4 * (j : Int)) 1 1 0 =
      (-288 - 4 * (j : Int), -36, -1, 0) := by
  unfold prefixEvenB
  simp only [Langton.fin_append, fin_nil, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south]
  refine Prod.ext (by simp only []; omega)
    (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))

theorem fin_prefixOddA (j : Nat) :
    Langton.fin (prefixOddA j) (289 + 4 * (j : Int)) 1 1 0 =
      (-289 - 4 * (j : Int), -24, 0, 1) := by
  unfold prefixOddA
  simp only [Langton.fin_append, fin_nil, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south]
  refine Prod.ext (by simp only []; omega)
    (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))

theorem fin_prefixOddB (j : Nat) :
    Langton.fin (prefixOddB j) (289 + 4 * (j : Int)) 1 1 0 =
      (-289 - 4 * (j : Int), -36, 0, 1) := by
  unfold prefixOddB
  simp only [Langton.fin_append, fin_nil, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south]
  refine Prod.ext (by simp only []; omega)
    (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))

theorem fin_prefixOddAprev (j : Nat) :
    Langton.fin (prefixOddAprev j) (285 + 4 * (j : Int)) 1 1 0 =
      (-285 - 4 * (j : Int), -24, 0, 1) := by
  unfold prefixOddAprev
  simp only [Langton.fin_append, fin_nil, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south]
  refine Prod.ext (by simp only []; omega)
    (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))

theorem fin_prefixOddBprev (j : Nat) :
    Langton.fin (prefixOddBprev j) (285 + 4 * (j : Int)) 1 1 0 =
      (-285 - 4 * (j : Int), -36, 0, 1) := by
  unfold prefixOddBprev
  simp only [Langton.fin_append, fin_nil, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south]
  refine Prod.ext (by simp only []; omega)
    (Prod.ext (by simp only []; omega) (Prod.ext rfl rfl))

/-! ## Word lengths -/

theorem length_V : Langton.V.length = 32 := by decide
theorem length_drop8 : (Langton.V.drop 8).length = 24 := by decide
theorem length_take8 : (Langton.V.take 8).length = 8 := by decide
theorem length_drop27 : (Langton.V.drop 27).length = 5 := by decide
theorem length_take27 : (Langton.V.take 27).length = 27 := by decide
theorem length_w0 : Langton.w0.length = 131 := by decide +kernel
theorem length_w1 : Langton.w1.length = 44 := by decide +kernel
theorem length_w2 : Langton.w2.length = 211 := by decide +kernel
theorem length_w3 : Langton.w3.length = 163 := by decide +kernel
theorem length_w4 : Langton.w4.length = 76 := by decide +kernel
theorem length_w5 : Langton.w5.length = 283 := by decide +kernel
theorem length_w6 : Langton.w6.length = 203 := by decide +kernel
theorem length_w7 : Langton.w7.length = 315 := by decide +kernel

theorem length_W88 (j : Nat) : (W88 j).length = 18503 + 256 * j := by
  unfold W88
  simp only [List.length_append, List.length_nil, Langton.reps_length, length_V, length_drop8, length_take8, length_drop27, length_take27, length_w0, length_w1, length_w2, length_w3, length_w4, length_w5, length_w6, length_w7]
  omega

theorem length_W152 (j : Nat) : (W152 j).length = 18689 + 256 * j := by
  unfold W152
  simp only [List.length_append, List.length_nil, Langton.reps_length, length_V, length_drop8, length_take8, length_drop27, length_take27, length_w0, length_w1, length_w2, length_w3, length_w4, length_w5, length_w6, length_w7]
  omega

theorem length_prefixEvenA (j : Nat) : (prefixEvenA j).length = 27870 + 384 * j := by
  unfold prefixEvenA
  simp only [List.length_append, List.length_nil, Langton.reps_length, length_V, length_drop8, length_take8, length_drop27, length_take27, length_w0, length_w1, length_w2, length_w3, length_w4, length_w5, length_w6, length_w7]
  omega

theorem length_prefixEvenB (j : Nat) : (prefixEvenB j).length = 27966 + 384 * j := by
  unfold prefixEvenB
  simp only [List.length_append, List.length_nil, Langton.reps_length, length_V, length_drop8, length_take8, length_drop27, length_take27, length_w0, length_w1, length_w2, length_w3, length_w4, length_w5, length_w6, length_w7]
  omega

theorem length_prefixOddA (j : Nat) : (prefixOddA j).length = 9469 + 128 * j := by
  unfold prefixOddA
  simp only [List.length_append, List.length_nil, Langton.reps_length, length_V, length_drop8, length_take8, length_drop27, length_take27, length_w0, length_w1, length_w2, length_w3, length_w4, length_w5, length_w6, length_w7]
  omega

theorem length_prefixOddB (j : Nat) : (prefixOddB j).length = 9565 + 128 * j := by
  unfold prefixOddB
  simp only [List.length_append, List.length_nil, Langton.reps_length, length_V, length_drop8, length_take8, length_drop27, length_take27, length_w0, length_w1, length_w2, length_w3, length_w4, length_w5, length_w6, length_w7]
  omega

theorem length_suffixEvenLap (j : Nat) : (suffixEvenLap j).length = 9034 + 128 * j := by
  unfold suffixEvenLap
  simp only [List.length_append, List.length_nil, Langton.reps_length, length_V, length_drop8, length_take8, length_drop27, length_take27, length_w0, length_w1, length_w2, length_w3, length_w4, length_w5, length_w6, length_w7]
  omega

theorem length_prefixOddAprev (j : Nat) :
    (prefixOddAprev j).length = 9341 + 128 * j := by
  unfold prefixOddAprev
  simp only [List.length_append, List.length_nil, Langton.reps_length, length_V, length_drop8, length_take8, length_drop27, length_take27, length_w0, length_w1, length_w2, length_w3, length_w4, length_w5, length_w6, length_w7]
  omega

theorem length_prefixOddBprev (j : Nat) :
    (prefixOddBprev j).length = 9437 + 128 * j := by
  unfold prefixOddBprev
  simp only [List.length_append, List.length_nil, Langton.reps_length, length_V, length_drop8, length_take8, length_drop27, length_take27, length_w0, length_w1, length_w2, length_w3, length_w4, length_w5, length_w6, length_w7]
  omega

theorem length_W152prev (j : Nat) :
    (W152prev j).length = 18433 + 256 * j := by
  unfold W152prev
  simp only [List.length_append, List.length_nil, Langton.reps_length, length_V, length_drop8, length_take8, length_drop27, length_take27, length_w0, length_w1, length_w2, length_w3, length_w4, length_w5, length_w6, length_w7]
  omega

theorem length_rest88 (j : Nat) :
    (rest88 j).length = 18479 + 256 * j := by
  unfold rest88
  simp only [List.length_append, List.length_nil, Langton.reps_length, length_V, length_drop8, length_take8, length_drop27, length_take27, length_w0, length_w1, length_w2, length_w3, length_w4, length_w5, length_w6, length_w7]
  omega

/-! ## Band localisation of segment visits -/

theorem loc88 (j : Nat) {e : Langton.Ev}
    (he : e ∈ Langton.ev (W88 j) (-288 - 4 * (j : Int)) (-36) (-1) 0)
    (hband1 : -37 ≤ e.2.1) (hband2 : e.2.1 ≤ -26) :
    (e.1 + 288 + 4 * (j : Int), e.2.1 + 24) ∈ seg88 ∨ -267 ≤ e.1 := by
  unfold W88 at he
  simp only [Langton.ev_append, List.mem_append, ev_nil, List.nil_append, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south] at he
  rcases he with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · left
    have hseg := ev_drop8_seg88 he (by omega)
    have hcell : (e.1 + 288 + 4 * (j : Int), e.2.1 + 24) =
        (e.1 - (-288 - 4 * (j : Int)), e.2.1 - (-36) - 12) :=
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

theorem loc152 (j : Nat) {e : Langton.Ev}
    (he : e ∈ Langton.ev (W152 j) (-289 - 4 * (j : Int)) (-36) 0 1)
    (hband1 : -37 ≤ e.2.1) (hband2 : e.2.1 ≤ -26) :
    (e.1 + 289 + 4 * (j : Int), e.2.1 + 24) ∈ seg152 ∨ -267 ≤ e.1 := by
  unfold W152 at he
  simp only [Langton.ev_append, List.mem_append, ev_nil, List.nil_append, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south] at he
  rcases he with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · left
    have hseg := ev_drop27_seg152 he (by omega)
    have hcell : (e.1 + 289 + 4 * (j : Int), e.2.1 + 24) =
        (e.1 - (-289 - 4 * (j : Int)), e.2.1 - (-36) - 12) :=
      Prod.ext (by simp only []; omega) (by simp only []; omega)
    rw [hcell]; exact hseg
  · left
    have hseg := ev_V_west_seg152 he (by omega)
    have hcell : (e.1 + 289 + 4 * (j : Int), e.2.1 + 24) =
        (e.1 - (-3 + (-289 - 4 * (j : Int))) - 3, e.2.1 - (-2 + -36) - 14) :=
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

theorem loc152prev (j : Nat) {e : Langton.Ev}
    (he : e ∈ Langton.ev (W152prev j) (-285 - 4 * (j : Int)) (-36) 0 1)
    (hband1 : -37 ≤ e.2.1) (hband2 : e.2.1 ≤ -26) :
    (e.1 + 285 + 4 * (j : Int), e.2.1 + 24) ∈ seg152 ∨ -267 ≤ e.1 := by
  unfold W152prev at he
  simp only [Langton.ev_append, List.mem_append, ev_nil, List.nil_append, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south] at he
  rcases he with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
  · left
    have hseg := ev_drop27_seg152 he (by omega)
    have hcell : (e.1 + 285 + 4 * (j : Int), e.2.1 + 24) =
        (e.1 - (-285 - 4 * (j : Int)), e.2.1 - (-36) - 12) :=
      Prod.ext (by simp only []; omega) (by simp only []; omega)
    rw [hcell]; exact hseg
  · left
    have hseg := ev_V_west_seg152 he (by omega)
    have hcell : (e.1 + 285 + 4 * (j : Int), e.2.1 + 24) =
        (e.1 - (-3 + (-285 - 4 * (j : Int))) - 3, e.2.1 - (-2 + -36) - 14) :=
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

theorem locRest88 (j : Nat) {e : Langton.Ev}
    (he : e ∈ Langton.ev (rest88 j) (-290 - 4 * (j : Int)) (-40) (-1) 0)
    (hband1 : -37 ≤ e.2.1) (hband2 : e.2.1 ≤ -26) :
    -267 ≤ e.1 := by
  unfold rest88 at he
  simp only [Langton.ev_append, List.mem_append, ev_nil, List.nil_append, fin_reps_east, fin_reps_north, fin_reps_west, fin_reps_south, fin_V_east, fin_V_north, fin_V_west, fin_V_south, fin_drop8_west, fin_take8_west, fin_drop27_north, fin_take27_west, fin_w0_east, fin_w1_east, fin_w1_north, fin_w2_north, fin_w2_west, fin_w3_south, fin_w4_east, fin_w4_north, fin_w5_east, fin_w6_west, fin_w6_north, fin_w7_south] at he
  rcases he with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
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

/-! ## Foll manipulation -/

theorem foll_append_inv {a b : List Bool} {s : Langton.State}
    (h : Langton.foll (a ++ b) s) :
    Langton.foll a s ∧ Langton.foll b (Langton.run a.length s) := by
  induction a generalizing s with
  | nil => exact ⟨trivial, h⟩
  | cons x a ih =>
    obtain ⟨hx, h'⟩ := h
    obtain ⟨h1, h2⟩ := ih h'
    exact ⟨⟨hx, h1⟩, h2⟩

theorem foll_take_drop {w : List Bool} {s : Langton.State}
    (h : Langton.foll w s) (i : Nat) (hi : i ≤ w.length) :
    Langton.foll (w.take i) s ∧
      Langton.foll (w.drop i) (Langton.run i s) := by
  have h2 : Langton.foll (w.take i ++ w.drop i) s := by
    rwa [List.take_append_drop]
  obtain ⟨h1, h3⟩ := foll_append_inv h2
  rw [List.length_take, Nat.min_eq_left hi] at h3
  exact ⟨h1, h3⟩

theorem take_drop_append (k : Nat) (l rest : List Bool) :
    l.take k ++ (l.drop k ++ rest) = l ++ rest := by
  rw [← List.append_assoc, List.take_append_drop]

theorem run_succ_ext (s : Langton.State) (i : Nat) :
    Langton.run (i + 1) s = Langton.step (Langton.run i s) := by
  have h := Langton.run_add i 1 s
  rwa [show i + 1 = i + 1 from rfl] at h

theorem black_run_eq_of_not_visited {s : Langton.State} {a c : Int} :
    ∀ {i : Nat},
      (∀ k, k < i → (Langton.run k s).x ≠ a ∨ (Langton.run k s).y ≠ c) →
      (Langton.run i s).black a c = s.black a c := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro h
    have h1 := ih (fun k hk => h k (by omega))
    rw [run_succ_ext, Langton.step_black]
    have hne : ¬ ((Langton.run i s).x = a ∧ (Langton.run i s).y = c) := by
      intro hcon
      rcases h i (by omega) with hx | hy
      · exact hx hcon.1
      · exact hy hcon.2
    rw [if_neg hne, h1]

theorem foll_get?_eq {w : List Bool} {s : Langton.State} {i : Nat}
    {b : Bool} (h : Langton.foll w s) (hi : w[i]? = some b) :
    (Langton.run i s).black (Langton.run i s).x (Langton.run i s).y = b := by
  obtain ⟨hi_len, hi_eq⟩ := List.getElem?_eq_some_iff.mp hi
  have hget := Langton.foll_get w s h i hi_len
  rw [hi_eq] at hget
  exact hget

theorem pose_run_of_foll_fin {w : List Bool} {s : Langton.State}
    {X Y dx dy X' Y' dx' dy' : Int}
    (hpose : s.x = X ∧ s.y = Y ∧ s.dx = dx ∧ s.dy = dy)
    (hfoll : Langton.foll w s)
    (hfin : Langton.fin w X Y dx dy = (X', Y', dx', dy')) :
    (Langton.run w.length s).x = X' ∧ (Langton.run w.length s).y = Y' ∧
      (Langton.run w.length s).dx = dx' ∧
      (Langton.run w.length s).dy = dy' := by
  have hg := (Langton.good_of_foll w s hfoll).2
  unfold Langton.finS at hg
  rw [hpose.1, hpose.2.1, hpose.2.2.1, hpose.2.2.2, hfin] at hg
  simp only [Prod.mk.injEq] at hg
  exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2⟩

/-! ## Reps splitting and lap-word decomposition -/

theorem reps_succ (n : Nat) :
    Langton.reps (n + 1) = Langton.V ++ Langton.reps n := rfl

theorem reps_add (a b : Nat) :
    Langton.reps (a + b) = Langton.reps a ++ Langton.reps b := by
  induction a with
  | zero => simp [Langton.reps]
  | succ a ih =>
    have h1 : Langton.reps (a + 1 + b) =
        Langton.V ++ Langton.reps (a + b) := by
      rw [show a + 1 + b = (a + b) + 1 by omega, reps_succ]
    rw [h1, ih]
    show Langton.V ++ (Langton.reps a ++ Langton.reps b) =
      (Langton.V ++ Langton.reps a) ++ Langton.reps b
    rw [List.append_assoc]

theorem reps_split_67_8 (j : Nat) :
    Langton.reps (67 + j) =
      Langton.reps 8 ++ (Langton.V ++ Langton.reps (58 + j)) := by
  calc Langton.reps (67 + j) = Langton.reps 8 ++ Langton.reps (59 + j) := by
        rw [← reps_add]; congr 1; omega
    _ = Langton.reps 8 ++ (Langton.V ++ Langton.reps (58 + j)) := by
        congr 1; rw [show 59 + j = (58 + j) + 1 by omega, reps_succ]

theorem reps_split_69_8 (j : Nat) :
    Langton.reps (69 + j) =
      Langton.reps 8 ++ (Langton.V ++ Langton.reps (60 + j)) := by
  calc Langton.reps (69 + j) = Langton.reps 8 ++ Langton.reps (61 + j) := by
        rw [← reps_add]; congr 1; omega
    _ = Langton.reps 8 ++ (Langton.V ++ Langton.reps (60 + j)) := by
        congr 1; rw [show 61 + j = (60 + j) + 1 by omega, reps_succ]

theorem reps_split_67_5 (j : Nat) :
    Langton.reps (67 + j) = Langton.reps 5 ++ (Langton.V ++ (Langton.V ++
      (Langton.V ++ (Langton.V ++ Langton.reps (58 + j))))) := by
  calc Langton.reps (67 + j) = Langton.reps 5 ++ Langton.reps (62 + j) := by
        rw [← reps_add]; congr 1; omega
    _ = Langton.reps 5 ++ (Langton.V ++ Langton.reps (61 + j)) := by
        congr 1; rw [show 62 + j = (61 + j) + 1 by omega, reps_succ]
    _ = Langton.reps 5 ++ (Langton.V ++ (Langton.V ++
          Langton.reps (60 + j))) := by
        congr 1; congr 1; rw [show 61 + j = (60 + j) + 1 by omega, reps_succ]
    _ = Langton.reps 5 ++ (Langton.V ++ (Langton.V ++ (Langton.V ++
          Langton.reps (59 + j)))) := by
        congr 1; congr 1; congr 1; rw [show 60 + j = (59 + j) + 1 by omega, reps_succ]
    _ = Langton.reps 5 ++ (Langton.V ++ (Langton.V ++ (Langton.V ++
          (Langton.V ++ Langton.reps (58 + j))))) := by
        congr 1; congr 1; congr 1; congr 1
        rw [show 59 + j = (58 + j) + 1 by omega, reps_succ]

theorem reps_split_69_5 (j : Nat) :
    Langton.reps (69 + j) = Langton.reps 5 ++ (Langton.V ++ (Langton.V ++
      (Langton.V ++ (Langton.V ++ Langton.reps (60 + j))))) := by
  calc Langton.reps (69 + j) = Langton.reps 5 ++ Langton.reps (64 + j) := by
        rw [← reps_add]; congr 1; omega
    _ = Langton.reps 5 ++ (Langton.V ++ Langton.reps (63 + j)) := by
        congr 1; rw [show 64 + j = (63 + j) + 1 by omega, reps_succ]
    _ = Langton.reps 5 ++ (Langton.V ++ (Langton.V ++
          Langton.reps (62 + j))) := by
        congr 1; congr 1; rw [show 63 + j = (62 + j) + 1 by omega, reps_succ]
    _ = Langton.reps 5 ++ (Langton.V ++ (Langton.V ++ (Langton.V ++
          Langton.reps (61 + j)))) := by
        congr 1; congr 1; congr 1; rw [show 62 + j = (61 + j) + 1 by omega, reps_succ]
    _ = Langton.reps 5 ++ (Langton.V ++ (Langton.V ++ (Langton.V ++
          (Langton.V ++ Langton.reps (60 + j))))) := by
        congr 1; congr 1; congr 1; congr 1
        rw [show 61 + j = (60 + j) + 1 by omega, reps_succ]

theorem reps_split_68_5 (j : Nat) :
    Langton.reps (68 + j) = Langton.reps 5 ++ (Langton.V ++ (Langton.V ++
      (Langton.V ++ (Langton.V ++ Langton.reps (59 + j))))) := by
  calc Langton.reps (68 + j) = Langton.reps 5 ++ Langton.reps (63 + j) := by
        rw [← reps_add]; congr 1; omega
    _ = Langton.reps 5 ++ (Langton.V ++ Langton.reps (62 + j)) := by
        congr 1; rw [show 63 + j = (62 + j) + 1 by omega, reps_succ]
    _ = Langton.reps 5 ++ (Langton.V ++ (Langton.V ++
          Langton.reps (61 + j))) := by
        congr 1; congr 1; rw [show 62 + j = (61 + j) + 1 by omega, reps_succ]
    _ = Langton.reps 5 ++ (Langton.V ++ (Langton.V ++ (Langton.V ++
          Langton.reps (60 + j)))) := by
        congr 1; congr 1; congr 1; rw [show 61 + j = (60 + j) + 1 by omega, reps_succ]
    _ = Langton.reps 5 ++ (Langton.V ++ (Langton.V ++ (Langton.V ++
          (Langton.V ++ Langton.reps (59 + j))))) := by
        congr 1; congr 1; congr 1; congr 1
        rw [show 60 + j = (59 + j) + 1 by omega, reps_succ]

theorem reps_split_60 (j : Nat) :
    Langton.reps (60 + j) = Langton.V ++ Langton.reps (59 + j) := by
  rw [show 60 + j = (59 + j) + 1 by omega, reps_succ]

theorem reps_split_68_8 (j : Nat) :
    Langton.reps (68 + j) =
      Langton.reps 8 ++ (Langton.V ++ Langton.reps (59 + j)) := by
  calc Langton.reps (68 + j) = Langton.reps 8 ++ Langton.reps (60 + j) := by
        rw [← reps_add]; congr 1; omega
    _ = Langton.reps 8 ++ (Langton.V ++ Langton.reps (59 + j)) := by
        congr 1; rw [show 60 + j = (59 + j) + 1 by omega, reps_succ]

theorem reps_split_59 (j : Nat) :
    Langton.reps (59 + j) = Langton.V ++ Langton.reps (58 + j) := by
  rw [show 59 + j = (58 + j) + 1 by omega, reps_succ]

theorem reps8_split :
    Langton.reps 8 = Langton.reps 5 ++ (Langton.V ++ (Langton.V ++ Langton.V)) := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem lapW_eq (m : Nat) : Langton.lapW m =
    ((Langton.reps (5 + m) ++ Langton.w0) ++
    ((Langton.reps (5 + m) ++ Langton.w1) ++
    ((Langton.reps (5 + m) ++ Langton.w2) ++
    ((Langton.reps (7 + m) ++ []) ++
    ((Langton.reps (5 + m) ++ Langton.w2) ++
    ((Langton.reps (7 + m) ++ []) ++
    ((Langton.reps (4 + m) ++ Langton.w3) ++
    ((Langton.reps (5 + m) ++ Langton.w4) ++
    ((Langton.reps (5 + m) ++ Langton.w5) ++
    ((Langton.reps (5 + m) ++ Langton.w4) ++
    ((Langton.reps (5 + m) ++ Langton.w6) ++
    ((Langton.reps (8 + m) ++ []) ++
    ((Langton.reps (4 + m) ++ Langton.w6) ++
    ((Langton.reps (8 + m) ++ []) ++
    ((Langton.reps (3 + m) ++ Langton.w7) ++
    ((Langton.reps (6 + m) ++ Langton.w1) ++
    [])))))))))))))))) := rfl

theorem lap_evenB_eq (j : Nat) :
    Langton.lapW (63 + j) = prefixEvenB j ++ suffixEvenLap j := by
  unfold prefixEvenB suffixEvenLap
  rw [lapW_eq,
    show 5 + (63 + j) = 68 + j by omega,
    show 7 + (63 + j) = 70 + j by omega,
    show 4 + (63 + j) = 67 + j by omega,
    show 8 + (63 + j) = 71 + j by omega,
    show 3 + (63 + j) = 66 + j by omega,
    show 6 + (63 + j) = 69 + j by omega,
    reps_split_67_8]
  simp only [List.append_assoc, List.append_nil, List.nil_append, take_drop_append]

theorem lap_oddB_eq (j : Nat) :
    Langton.lapW (64 + j) = prefixOddB j ++ restOddB j := by
  unfold prefixOddB restOddB
  rw [lapW_eq,
    show 5 + (64 + j) = 69 + j by omega,
    show 7 + (64 + j) = 71 + j by omega,
    show 4 + (64 + j) = 68 + j by omega,
    show 8 + (64 + j) = 72 + j by omega,
    show 3 + (64 + j) = 67 + j by omega,
    show 6 + (64 + j) = 70 + j by omega,
    reps_split_69_8]
  simp only [List.append_assoc, List.append_nil, List.nil_append, take_drop_append]

theorem lap_evenA_eq (j : Nat) :
    Langton.lapW (63 + j) =
      prefixEvenA j ++ (Wref88 ++ suffixEvenLap j) := by
  unfold prefixEvenA Wref88 suffixEvenLap
  rw [lapW_eq,
    show 5 + (63 + j) = 68 + j by omega,
    show 7 + (63 + j) = 70 + j by omega,
    show 4 + (63 + j) = 67 + j by omega,
    show 8 + (63 + j) = 71 + j by omega,
    show 3 + (63 + j) = 66 + j by omega,
    show 6 + (63 + j) = 69 + j by omega,
    reps_split_67_5]
  simp only [List.append_assoc, List.append_nil, List.nil_append, take_drop_append]

theorem lap_oddA_eq (j : Nat) :
    Langton.lapW (64 + j) =
      prefixOddA j ++ (Wref152 ++ restOddB j) := by
  unfold prefixOddA Wref152 restOddB
  rw [lapW_eq,
    show 5 + (64 + j) = 69 + j by omega,
    show 7 + (64 + j) = 71 + j by omega,
    show 4 + (64 + j) = 68 + j by omega,
    show 8 + (64 + j) = 72 + j by omega,
    show 3 + (64 + j) = 67 + j by omega,
    show 6 + (64 + j) = 70 + j by omega,
    reps_split_69_5]
  simp only [List.append_assoc, List.append_nil, List.nil_append, take_drop_append]

theorem combined88_eq (j : Nat) :
    W88 j ++ Wref152 = suffixEvenLap j ++ prefixOddB j := by
  unfold W88 Wref152 suffixEvenLap prefixOddB
  rw [reps8_split]
  simp only [List.append_assoc, List.append_nil, List.nil_append, take_drop_append]

theorem combined152_eq (j : Nat) :
    W152 j ++ Wref88 = suffixOddLap j := by
  unfold W152 Wref88 suffixOddLap
  rw [reps_split_60, reps8_split]
  simp only [List.append_assoc, List.append_nil, List.nil_append, take_drop_append]

theorem restOddB_eq (j : Nat) :
    restOddB j = suffixOddLap j ++ restAfterBeven j := by
  unfold restOddB suffixOddLap restAfterBeven
  rw [reps_split_68_5, reps8_split]
  simp only [List.append_assoc, List.append_nil, List.nil_append, take_drop_append]

theorem lap_prevOddB_eq (j : Nat) :
    Langton.lapW (63 + j) = prefixOddBprev j ++ restOddBprev j := by
  unfold prefixOddBprev restOddBprev
  rw [lapW_eq,
    show 5 + (63 + j) = 68 + j by omega,
    show 7 + (63 + j) = 70 + j by omega,
    show 4 + (63 + j) = 67 + j by omega,
    show 8 + (63 + j) = 71 + j by omega,
    show 3 + (63 + j) = 66 + j by omega,
    show 6 + (63 + j) = 69 + j by omega,
    reps_split_68_8]
  simp only [List.append_assoc, List.append_nil, List.nil_append, take_drop_append]

theorem lap_prevOddA_eq (j : Nat) :
    Langton.lapW (63 + j) =
      prefixOddAprev j ++ (Wref152 ++ restOddBprev j) := by
  unfold prefixOddAprev Wref152 restOddBprev
  rw [lapW_eq,
    show 5 + (63 + j) = 68 + j by omega,
    show 7 + (63 + j) = 70 + j by omega,
    show 4 + (63 + j) = 67 + j by omega,
    show 8 + (63 + j) = 71 + j by omega,
    show 3 + (63 + j) = 66 + j by omega,
    show 6 + (63 + j) = 69 + j by omega,
    reps_split_68_5]
  simp only [List.append_assoc, List.append_nil, List.nil_append, take_drop_append]

theorem combined152prev_eq (j : Nat) :
    W152prev j ++ Wref88 = suffixOddLapPrev j := by
  unfold W152prev Wref88 suffixOddLapPrev
  rw [reps_split_59, reps8_split]
  simp only [List.append_assoc, List.append_nil, List.nil_append, take_drop_append]

theorem restOddBprev_eq (j : Nat) :
    restOddBprev j = suffixOddLapPrev j ++ suffixEvenLap j := by
  unfold restOddBprev suffixOddLapPrev suffixEvenLap
  rw [reps_split_67_5, reps8_split]
  simp only [List.append_assoc, List.append_nil, List.nil_append, take_drop_append]

theorem W88_eq_drop8_rest88 (j : Nat) :
    W88 j = Langton.V.drop 8 ++ rest88 j := rfl

/-! ## Reference template from the first-visit reading word -/

set_option maxRecDepth 100000 in
theorem wref88_first : ∀ c ∈ footRef88, ∃ i, i < 96 ∧
    (Langton.fin (Wref88.take i) 0 0 (-1) 0).1 = c.1 ∧
    (Langton.fin (Wref88.take i) 0 0 (-1) 0).2.1 = c.2 ∧
    (∀ k, k < i →
      (Langton.fin (Wref88.take k) 0 0 (-1) 0).1 ≠ c.1 ∨
      (Langton.fin (Wref88.take k) 0 0 (-1) 0).2.1 ≠ c.2) ∧
    Wref88[i]? = some (tplRef88.col c) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wref152_first : ∀ c ∈ footRef152, ∃ i, i < 96 ∧
    (Langton.fin (Wref152.take i) 0 0 0 1).1 = c.1 ∧
    (Langton.fin (Wref152.take i) 0 0 0 1).2.1 = c.2 ∧
    (∀ k, k < i →
      (Langton.fin (Wref152.take k) 0 0 0 1).1 ≠ c.1 ∨
      (Langton.fin (Wref152.take k) 0 0 0 1).2.1 ≠ c.2) ∧
    Wref152[i]? = some (tplRef152.col c) := by
  decide +kernel

theorem length_Wref88 : Wref88.length = 96 := by
  unfold Wref88
  simp only [List.length_append, length_V, length_drop8, length_take8]

theorem length_Wref152 : Wref152.length = 96 := by
  unfold Wref152
  simp only [List.length_append, length_V, length_drop27, length_take27]

/-- Colours on a footprint at a state following the reference word:
first-visit reading bits give the template colours. -/
theorem ref_col_of_foll {w : List Bool} {foot : List Cell}
    {tplcol : Cell → Bool} {dx dy X Y : Int}
    {s : Langton.State} {t : State}
    (hfirst : ∀ c ∈ foot, ∃ i, i < 96 ∧
      (Langton.fin (w.take i) 0 0 dx dy).1 = c.1 ∧
      (Langton.fin (w.take i) 0 0 dx dy).2.1 = c.2 ∧
      (∀ k, k < i →
        (Langton.fin (w.take k) 0 0 dx dy).1 ≠ c.1 ∨
        (Langton.fin (w.take k) 0 0 dx dy).2.1 ≠ c.2) ∧
      w[i]? = some (tplcol c))
    (hlen : w.length = 96)
    (hpose : s.x = X ∧ s.y = Y ∧ s.dx = dx ∧ s.dy = dy)
    (hfoll : Langton.foll w s)
    (hrel : V199WallBridge.RelExt s t) :
    ∀ c ∈ foot, t.col ((X + 4) + c.1, (Y + 5) + c.2) = tplcol c := by
  intro c hc
  obtain ⟨i, hi, hfx, hfy, hfirstv, hbit⟩ := hfirst c hc
  have hpose_i : (Langton.run i s).x = X + c.1 ∧
      (Langton.run i s).y = Y + c.2 := by
    have hfoll_take := (foll_take_drop hfoll i (by omega)).1
    have hg := (Langton.good_of_foll (w.take i) s hfoll_take).2
    unfold Langton.finS at hg
    rw [hpose.1, hpose.2.1, hpose.2.2.1, hpose.2.2.2] at hg
    have hshift := Langton.fin_shift (w.take i) 0 0 dx dy X Y
    simp only [Int.zero_add] at hshift
    rw [hshift] at hg
    have hlen_take : (w.take i).length = i := by
      rw [List.length_take, hlen, Nat.min_eq_left (by omega)]
    rw [hlen_take] at hg
    have hx := congrArg Prod.fst hg
    have hy := congrArg (fun p : Int × Int × Int × Int => p.2.1) hg
    simp only [] at hx hy
    rw [hfx] at hx
    rw [hfy] at hy
    exact ⟨by omega, by omega⟩
  have hnotvis : ∀ k, k < i →
      (Langton.run k s).x ≠ X + c.1 ∨ (Langton.run k s).y ≠ Y + c.2 := by
    intro k hk
    have hfoll_take := (foll_take_drop hfoll k (by omega)).1
    have hg := (Langton.good_of_foll (w.take k) s hfoll_take).2
    unfold Langton.finS at hg
    rw [hpose.1, hpose.2.1, hpose.2.2.1, hpose.2.2.2] at hg
    have hshift := Langton.fin_shift (w.take k) 0 0 dx dy X Y
    simp only [Int.zero_add] at hshift
    rw [hshift] at hg
    have hlen_take : (w.take k).length = k := by
      rw [List.length_take, hlen, Nat.min_eq_left (by omega)]
    rw [hlen_take] at hg
    have hx := congrArg Prod.fst hg
    have hy := congrArg (fun p : Int × Int × Int × Int => p.2.1) hg
    simp only [] at hx hy
    rcases hfirstv k hk with hne | hne
    · left; omega
    · right; omega
  have hblack_i : (Langton.run i s).black (X + c.1) (Y + c.2) =
      tplcol c := by
    have h := foll_get?_eq hfoll hbit
    rw [hpose_i.1, hpose_i.2] at h
    exact h
  have hblack : s.black (X + c.1) (Y + c.2) = tplcol c := by
    rw [← hblack_i]
    exact (black_run_eq_of_not_visited hnotvis).symm
  rw [hrel.col]
  have e1 : (X + 4) + c.1 - 4 = X + c.1 := by omega
  have e2 : (Y + 5) + c.2 - 5 = Y + c.2 := by omega
  simp only [] 
  rw [e1, e2]
  exact hblack

/-! ## Visit-list phase propagation (branch-footprint colours)

The cells of `foot88`/`foot152` outside `footRef88`/`footRef152`
are not visited by the 96-step reference word at their own anchor,
so their template colour is not read off there.  Each such cell is
instead determined by a visit list in a neighbouring reference
part, with the intervening segment phases visiting it never
(band localisation).  The finite visit lists below are decide
checks on the explicit 96-step words; the segment phases are the
proved localisation lemmas. -/

def diff88West : List Cell := [(-2, -10), (-2, -9)]
def diff88East : List Cell := [(2, -8), (2, -7)]
def diff152West : List Cell := [(-3, -12), (-3, -11), (-3, -8), (-3, -7)]
def diff152Mid : List Cell :=
  [(1, -10), (1, -9), (1, -6), (1, -5), (1, -2), (2, -11), (2, -10),
   (2, -9), (2, -5), (2, -4), (2, -3), (3, -10), (3, -5)]
def diff152Far : List Cell := [(3, -11), (3, -4)]

set_option maxRecDepth 100000 in
theorem foot88_cases : ∀ c ∈ foot88,
    c ∈ footRef88 ∨ c ∈ diff88West ∨ c ∈ diff88East := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem foot152_cases : ∀ c ∈ foot152,
    c ∈ footRef152 ∨ c ∈ diff152West ∨ c = (1, -13) ∨
      c ∈ diff152Mid ∨ c ∈ diff152Far := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tplRef88_diff_false :
    ∀ c ∈ diff88West ++ diff88East, tplRef88.col c = false := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tplRef152_diff_false :
    ∀ c ∈ diff152West ++ (1, -13) :: (diff152Mid ++ diff152Far),
      tplRef152.col c = false := by
  decide +kernel

theorem vl_eq_nil_of_not_mem {l : List Langton.Ev} {a c : Int}
    (h : ∀ e ∈ l, e.1 ≠ a ∨ e.2.1 ≠ c) :
    Langton.vl l a c = [] := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨x, y, b⟩ := e
    rw [Langton.vl_cons]
    by_cases hcond : x = a ∧ y = c
    · exfalso
      rcases h (x, y, b) (by simp) with h1 | h2
      · exact h1 hcond.1
      · exact h2 hcond.2
    · rw [if_neg hcond]
      exact ih (fun e he => h e (List.mem_cons_of_mem _ he))

theorem vl_map_sh (l : List Langton.Ev) (u v a c : Int) :
    Langton.vl (l.map (Langton.sh u v)) (a + u) (c + v) =
      Langton.vl l a c := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨x, y, b⟩ := e
    simp only [List.map_cons, Langton.sh]
    rw [Langton.vl_cons, Langton.vl_cons, ih]
    by_cases hcond : x = a ∧ y = c
    · have hcond' : x + u = a + u ∧ y + v = c + v :=
        ⟨by omega, by omega⟩
      rw [if_pos hcond, if_pos hcond']
    · have hcond' : ¬ (x + u = a + u ∧ y + v = c + v) := by
        rintro ⟨h1, h2⟩
        exact hcond ⟨by omega, by omega⟩
      rw [if_neg hcond, if_neg hcond']

theorem vl_ev_shift_origin {w : List Bool} {dx dy X Y cx cy : Int} :
    Langton.vl (Langton.ev w X Y dx dy) (X + cx) (Y + cy) =
      Langton.vl (Langton.ev w 0 0 dx dy) cx cy := by
  have h := Langton.ev_shift w 0 0 dx dy X Y
  simp only [Int.zero_add] at h
  rw [h]
  have h2 := vl_map_sh (Langton.ev w 0 0 dx dy) X Y cx cy
  have e1 : cx + X = X + cx := by omega
  have e2 : cy + Y = Y + cy := by omega
  rw [e1, e2] at h2
  exact h2

theorem black_after_phase {w : List Bool} {s : Langton.State}
    {a c : Int} {l : List Bool}
    (hfoll : Langton.foll w s)
    (hvl : Langton.vl (Langton.evS w s) a c = l) :
    (Langton.run w.length s).black a c = Langton.par (s.black a c) l ∧
      Langton.good (s.black a c) l = true := by
  have h := (Langton.good_of_foll w s hfoll).1 a c
  rw [hvl] at h
  exact ⟨h.2, h.1⟩

theorem black_after_phase_nil {w : List Bool} {s : Langton.State}
    {a c : Int} (hfoll : Langton.foll w s)
    (hvl : Langton.vl (Langton.evS w s) a c = []) :
    (Langton.run w.length s).black a c = s.black a c := by
  have h := (black_after_phase hfoll hvl).1
  simpa [Langton.par] using h

theorem black_before_phase_false {w : List Bool} {s : Langton.State}
    {a c : Int} (hfoll : Langton.foll w s)
    (hvl : Langton.vl (Langton.evS w s) a c = [false] ∨
      Langton.vl (Langton.evS w s) a c = [false, true, false]) :
    s.black a c = false := by
  rcases hvl with hvl | hvl
  · have h := (black_after_phase hfoll hvl).2
    cases hb : s.black a c <;> simp [Langton.good, hb] at h ⊢
  · have h := (black_after_phase hfoll hvl).2
    cases hb : s.black a c <;> simp [Langton.good, hb] at h ⊢

theorem black_after_phase_false_true {w : List Bool}
    {s : Langton.State} {a c : Int} (hfoll : Langton.foll w s)
    (hvl : Langton.vl (Langton.evS w s) a c = [true] ∨
      Langton.vl (Langton.evS w s) a c = [true, false, true]) :
    (Langton.run w.length s).black a c = false := by
  rcases hvl with hvl | hvl
  · obtain ⟨hpar, hgood⟩ := black_after_phase hfoll hvl
    cases hb : s.black a c <;> simp [Langton.good, Langton.par, hb] at hgood hpar ⊢ <;> exact hpar
  · obtain ⟨hpar, hgood⟩ := black_after_phase hfoll hvl
    cases hb : s.black a c <;> simp [Langton.good, Langton.par, hb] at hgood hpar ⊢ <;> exact hpar

theorem black_after_phase_false_false_true {w : List Bool}
    {s : Langton.State} {a c : Int} (hfoll : Langton.foll w s)
    (hvl : Langton.vl (Langton.evS w s) a c = [false, true]) :
    (Langton.run w.length s).black a c = false := by
  obtain ⟨hpar, hgood⟩ := black_after_phase hfoll hvl
  cases hb : s.black a c <;> simp [Langton.good, Langton.par, hb] at hgood hpar ⊢ <;> exact hpar

/-! ### Finite visit lists of the reference words (decide) -/

set_option maxRecDepth 100000 in
theorem vl_Wref88_diff88West_nil : ∀ c ∈ diff88West,
    Langton.vl (Langton.ev Wref88 0 0 (-1) 0) c.1 c.2 = [] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem vl_Wref152_diff88West_next : ∀ c ∈ diff88West,
    Langton.vl (Langton.ev Wref152 0 0 0 1) (c.1 + 1) c.2 =
      [false, true, false] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem vl_Wref152_diff88East_prev : ∀ c ∈ diff88East,
    Langton.vl (Langton.ev Wref152 0 0 0 1) (c.1 - 3) c.2 =
      [true, false, true] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem vl_Wref152_diff152West_nil : ∀ c ∈ diff152West,
    Langton.vl (Langton.ev Wref152 0 0 0 1) c.1 c.2 = [] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem vl_Wref88_diff152West_next : ∀ c ∈ diff152West,
    Langton.vl (Langton.ev Wref88 0 0 (-1) 0) (c.1 + 3) c.2 = [false] ∨
      Langton.vl (Langton.ev Wref88 0 0 (-1) 0) (c.1 + 3) c.2 =
        [false, true, false] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem vl_Wref88_diff152Mid_prev : ∀ c ∈ diff152Mid,
    Langton.vl (Langton.ev Wref88 0 0 (-1) 0) (c.1 - 1) c.2 = [true] ∨
      Langton.vl (Langton.ev Wref88 0 0 (-1) 0) (c.1 - 1) c.2 =
        [true, false, true] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem vl_Wref152_diff152Far_prev : ∀ c ∈ diff152Far,
    Langton.vl (Langton.ev Wref152 0 0 0 1) (c.1 - 4) c.2 =
      [true, false, true] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem vl_Wref88_diff152Far_prev_nil : ∀ c ∈ diff152Far,
    Langton.vl (Langton.ev Wref88 0 0 (-1) 0) (c.1 - 1) c.2 = [] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem vl_Wref88_special_prev :
    Langton.vl (Langton.ev Wref88 0 0 (-1) 0) 0 (-13) = [true] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem vl_drop8_special :
    Langton.vl (Langton.ev (Langton.V.drop 8) 0 0 (-1) 0) 0 (-1) =
      [false, true] := by
  decide +kernel

/-! ### Segment phases never visit the diff cells -/

theorem vl_W88_eq_nil (j : Nat) {sB : Langton.State} {a c : Int}
    (hpose : sB.x = -288 - 4 * (j : Int) ∧ sB.y = -36 ∧
      sB.dx = -1 ∧ sB.dy = 0)
    (hband1 : -37 ≤ c) (hband2 : c ≤ -26) (hwest : a < -267)
    (hnotseg : (a + 288 + 4 * (j : Int), c + 24) ∉ seg88) :
    Langton.vl (Langton.evS (W88 j) sB) a c = [] := by
  apply vl_eq_nil_of_not_mem
  intro e he
  by_cases h1 : e.1 = a
  · right
    intro h2
    apply hnotseg
    have hev : e ∈ Langton.ev (W88 j) (-288 - 4 * (j : Int)) (-36) (-1) 0 := by
      unfold Langton.evS at he
      rw [hpose.1, hpose.2.1, hpose.2.2.1, hpose.2.2.2] at he
      exact he
    rcases loc88 j hev (by omega) (by omega) with hseg | heast
    · have e1 : e.1 + 288 + 4 * (j : Int) = a + 288 + 4 * (j : Int) := by omega
      have e2 : e.2.1 + 24 = c + 24 := by omega
      rw [e1, e2] at hseg
      exact hseg
    · omega
  · left
    exact h1

theorem vl_W152_eq_nil (j : Nat) {sB : Langton.State} {a c : Int}
    (hpose : sB.x = -289 - 4 * (j : Int) ∧ sB.y = -36 ∧
      sB.dx = 0 ∧ sB.dy = 1)
    (hband1 : -37 ≤ c) (hband2 : c ≤ -26) (hwest : a < -267)
    (hnotseg : (a + 289 + 4 * (j : Int), c + 24) ∉ seg152) :
    Langton.vl (Langton.evS (W152 j) sB) a c = [] := by
  apply vl_eq_nil_of_not_mem
  intro e he
  by_cases h1 : e.1 = a
  · right
    intro h2
    apply hnotseg
    have hev : e ∈ Langton.ev (W152 j) (-289 - 4 * (j : Int)) (-36) 0 1 := by
      unfold Langton.evS at he
      rw [hpose.1, hpose.2.1, hpose.2.2.1, hpose.2.2.2] at he
      exact he
    rcases loc152 j hev (by omega) (by omega) with hseg | heast
    · have e1 : e.1 + 289 + 4 * (j : Int) = a + 289 + 4 * (j : Int) := by omega
      have e2 : e.2.1 + 24 = c + 24 := by omega
      rw [e1, e2] at hseg
      exact hseg
    · omega
  · left
    exact h1

theorem vl_W152prev_eq_nil (j : Nat) {sB : Langton.State} {a c : Int}
    (hpose : sB.x = -285 - 4 * (j : Int) ∧ sB.y = -36 ∧
      sB.dx = 0 ∧ sB.dy = 1)
    (hband1 : -37 ≤ c) (hband2 : c ≤ -26) (hwest : a < -267)
    (hnotseg : (a + 285 + 4 * (j : Int), c + 24) ∉ seg152) :
    Langton.vl (Langton.evS (W152prev j) sB) a c = [] := by
  apply vl_eq_nil_of_not_mem
  intro e he
  by_cases h1 : e.1 = a
  · right
    intro h2
    apply hnotseg
    have hev : e ∈ Langton.ev (W152prev j) (-285 - 4 * (j : Int)) (-36) 0 1 := by
      unfold Langton.evS at he
      rw [hpose.1, hpose.2.1, hpose.2.2.1, hpose.2.2.2] at he
      exact he
    rcases loc152prev j hev (by omega) (by omega) with hseg | heast
    · have e1 : e.1 + 285 + 4 * (j : Int) = a + 285 + 4 * (j : Int) := by omega
      have e2 : e.2.1 + 24 = c + 24 := by omega
      rw [e1, e2] at hseg
      exact hseg
    · omega
  · left
    exact h1

theorem vl_rest88_eq_nil (j : Nat) {sB : Langton.State} {a c : Int}
    (hpose : sB.x = -290 - 4 * (j : Int) ∧ sB.y = -40 ∧
      sB.dx = -1 ∧ sB.dy = 0)
    (hband1 : -37 ≤ c) (hband2 : c ≤ -26) (hwest : a < -267) :
    Langton.vl (Langton.evS (rest88 j) sB) a c = [] := by
  apply vl_eq_nil_of_not_mem
  intro e he
  by_cases h1 : e.1 = a
  · right
    intro h2
    have hev : e ∈ Langton.ev (rest88 j) (-290 - 4 * (j : Int)) (-40) (-1) 0 := by
      unfold Langton.evS at he
      rw [hpose.1, hpose.2.1, hpose.2.2.1, hpose.2.2.2] at he
      exact he
    have heast := locRest88 j hev (by omega) (by omega)
    omega
  · left
    exact h1

theorem black_after_W88_eq (j : Nat) {sB : Langton.State} {a c : Int}
    (hpose : sB.x = -288 - 4 * (j : Int) ∧ sB.y = -36 ∧
      sB.dx = -1 ∧ sB.dy = 0)
    (hfoll : Langton.foll (W88 j) sB)
    (hband1 : -37 ≤ c) (hband2 : c ≤ -26) (hwest : a < -267)
    (hnotseg : (a + 288 + 4 * (j : Int), c + 24) ∉ seg88) :
    (Langton.run (W88 j).length sB).black a c = sB.black a c :=
  black_after_phase_nil hfoll
    (vl_W88_eq_nil j hpose hband1 hband2 hwest hnotseg)

theorem black_after_W152_eq (j : Nat) {sB : Langton.State} {a c : Int}
    (hpose : sB.x = -289 - 4 * (j : Int) ∧ sB.y = -36 ∧
      sB.dx = 0 ∧ sB.dy = 1)
    (hfoll : Langton.foll (W152 j) sB)
    (hband1 : -37 ≤ c) (hband2 : c ≤ -26) (hwest : a < -267)
    (hnotseg : (a + 289 + 4 * (j : Int), c + 24) ∉ seg152) :
    (Langton.run (W152 j).length sB).black a c = sB.black a c :=
  black_after_phase_nil hfoll
    (vl_W152_eq_nil j hpose hband1 hband2 hwest hnotseg)

theorem black_after_W152prev_eq (j : Nat) {sB : Langton.State}
    {a c : Int}
    (hpose : sB.x = -285 - 4 * (j : Int) ∧ sB.y = -36 ∧
      sB.dx = 0 ∧ sB.dy = 1)
    (hfoll : Langton.foll (W152prev j) sB)
    (hband1 : -37 ≤ c) (hband2 : c ≤ -26) (hwest : a < -267)
    (hnotseg : (a + 285 + 4 * (j : Int), c + 24) ∉ seg152) :
    (Langton.run (W152prev j).length sB).black a c = sB.black a c :=
  black_after_phase_nil hfoll
    (vl_W152prev_eq_nil j hpose hband1 hband2 hwest hnotseg)

theorem black_after_rest88_eq (j : Nat) {sB : Langton.State}
    {a c : Int}
    (hpose : sB.x = -290 - 4 * (j : Int) ∧ sB.y = -40 ∧
      sB.dx = -1 ∧ sB.dy = 0)
    (hfoll : Langton.foll (rest88 j) sB)
    (hband1 : -37 ≤ c) (hband2 : c ≤ -26) (hwest : a < -267) :
    (Langton.run (rest88 j).length sB).black a c = sB.black a c :=
  black_after_phase_nil hfoll
    (vl_rest88_eq_nil j hpose hband1 hband2 hwest)

/-! ### Reference-part phases at a posed state -/

theorem vl_Wref88_at {s : Langton.State} {X Y cx cy : Int}
    (hpose : s.x = X ∧ s.y = Y ∧ s.dx = -1 ∧ s.dy = 0) :
    Langton.vl (Langton.evS Wref88 s) (X + cx) (Y + cy) =
      Langton.vl (Langton.ev Wref88 0 0 (-1) 0) cx cy := by
  unfold Langton.evS
  rw [hpose.1, hpose.2.1, hpose.2.2.1, hpose.2.2.2]
  exact vl_ev_shift_origin

theorem vl_Wref152_at {s : Langton.State} {X Y cx cy : Int}
    (hpose : s.x = X ∧ s.y = Y ∧ s.dx = 0 ∧ s.dy = 1) :
    Langton.vl (Langton.evS Wref152 s) (X + cx) (Y + cy) =
      Langton.vl (Langton.ev Wref152 0 0 0 1) cx cy := by
  unfold Langton.evS
  rw [hpose.1, hpose.2.1, hpose.2.2.1, hpose.2.2.2]
  exact vl_ev_shift_origin

theorem vl_drop8_at {s : Langton.State} {X Y cx cy : Int}
    (hpose : s.x = X ∧ s.y = Y ∧ s.dx = -1 ∧ s.dy = 0) :
    Langton.vl (Langton.evS (Langton.V.drop 8) s) (X + cx) (Y + cy) =
      Langton.vl (Langton.ev (Langton.V.drop 8) 0 0 (-1) 0) cx cy := by
  unfold Langton.evS
  rw [hpose.1, hpose.2.1, hpose.2.2.1, hpose.2.2.2]
  exact vl_ev_shift_origin

theorem black_before_Wref88_false {s : Langton.State}
    {X Y cx cy : Int}
    (hpose : s.x = X ∧ s.y = Y ∧ s.dx = -1 ∧ s.dy = 0)
    (hfoll : Langton.foll Wref88 s)
    (hvl : Langton.vl (Langton.ev Wref88 0 0 (-1) 0) cx cy = [false] ∨
      Langton.vl (Langton.ev Wref88 0 0 (-1) 0) cx cy =
        [false, true, false]) :
    s.black (X + cx) (Y + cy) = false :=
  black_before_phase_false hfoll (by
    rw [vl_Wref88_at hpose]; exact hvl)

theorem black_after_Wref88_false {s : Langton.State}
    {X Y cx cy : Int}
    (hpose : s.x = X ∧ s.y = Y ∧ s.dx = -1 ∧ s.dy = 0)
    (hfoll : Langton.foll Wref88 s)
    (hvl : Langton.vl (Langton.ev Wref88 0 0 (-1) 0) cx cy = [true] ∨
      Langton.vl (Langton.ev Wref88 0 0 (-1) 0) cx cy =
        [true, false, true]) :
    (Langton.run Wref88.length s).black (X + cx) (Y + cy) = false :=
  black_after_phase_false_true hfoll (by
    rw [vl_Wref88_at hpose]; exact hvl)

theorem black_after_Wref88_eq {s : Langton.State} {X Y cx cy : Int}
    (hpose : s.x = X ∧ s.y = Y ∧ s.dx = -1 ∧ s.dy = 0)
    (hfoll : Langton.foll Wref88 s)
    (hvl : Langton.vl (Langton.ev Wref88 0 0 (-1) 0) cx cy = []) :
    (Langton.run Wref88.length s).black (X + cx) (Y + cy) =
      s.black (X + cx) (Y + cy) :=
  black_after_phase_nil hfoll (by
    rw [vl_Wref88_at hpose]; exact hvl)

theorem black_before_Wref152_false {s : Langton.State}
    {X Y cx cy : Int}
    (hpose : s.x = X ∧ s.y = Y ∧ s.dx = 0 ∧ s.dy = 1)
    (hfoll : Langton.foll Wref152 s)
    (hvl : Langton.vl (Langton.ev Wref152 0 0 0 1) cx cy = [false] ∨
      Langton.vl (Langton.ev Wref152 0 0 0 1) cx cy =
        [false, true, false]) :
    s.black (X + cx) (Y + cy) = false :=
  black_before_phase_false hfoll (by
    rw [vl_Wref152_at hpose]; exact hvl)

theorem black_after_Wref152_false {s : Langton.State}
    {X Y cx cy : Int}
    (hpose : s.x = X ∧ s.y = Y ∧ s.dx = 0 ∧ s.dy = 1)
    (hfoll : Langton.foll Wref152 s)
    (hvl : Langton.vl (Langton.ev Wref152 0 0 0 1) cx cy = [true] ∨
      Langton.vl (Langton.ev Wref152 0 0 0 1) cx cy =
        [true, false, true]) :
    (Langton.run Wref152.length s).black (X + cx) (Y + cy) = false :=
  black_after_phase_false_true hfoll (by
    rw [vl_Wref152_at hpose]; exact hvl)

theorem black_after_Wref152_eq {s : Langton.State} {X Y cx cy : Int}
    (hpose : s.x = X ∧ s.y = Y ∧ s.dx = 0 ∧ s.dy = 1)
    (hfoll : Langton.foll Wref152 s)
    (hvl : Langton.vl (Langton.ev Wref152 0 0 0 1) cx cy = []) :
    (Langton.run Wref152.length s).black (X + cx) (Y + cy) =
      s.black (X + cx) (Y + cy) :=
  black_after_phase_nil hfoll (by
    rw [vl_Wref152_at hpose]; exact hvl)

theorem black_after_drop8_false {s : Langton.State} {X Y cx cy : Int}
    (hpose : s.x = X ∧ s.y = Y ∧ s.dx = -1 ∧ s.dy = 0)
    (hfoll : Langton.foll (Langton.V.drop 8) s)
    (hvl : Langton.vl (Langton.ev (Langton.V.drop 8) 0 0 (-1) 0) cx cy =
      [false, true]) :
    (Langton.run (Langton.V.drop 8).length s).black (X + cx) (Y + cy) =
      false :=
  black_after_phase_false_false_true hfoll (by
    rw [vl_drop8_at hpose]; exact hvl)

/-! ## Core segment premises from foll of the combined word -/

theorem segPrem88_of_foll (j : Nat) {sB : Langton.State} {tB : State}
    (hrel : V199WallBridge.RelExt sB tB)
    (hpose : sB.x = -288 - 4 * (j : Int) ∧ sB.y = -36 ∧
      sB.dx = -1 ∧ sB.dy = 0)
    (hfoll : Langton.foll (W88 j ++ Wref152) sB)
    (hrefnext : ∀ c ∈ footRef152 ++ foot152,
      (run tB (18503 + 256 * j)).col
          ((-284 - 4 * (j : Int) - 1) + c.1, -19 + c.2) =
        tplRef152.col c) :
    SegPrem88 tB (-284 - 4 * (j : Int)) (18503 + 256 * j) := by
  obtain ⟨hfoll88, -⟩ := foll_append_inv hfoll
  have hend : (Langton.run (18503 + 256 * j) sB).x =
        -289 - 4 * (j : Int) ∧
      (Langton.run (18503 + 256 * j) sB).y = -24 ∧
      (Langton.run (18503 + 256 * j) sB).dx = 0 ∧
      (Langton.run (18503 + 256 * j) sB).dy = 1 := by
    have h := pose_run_of_foll_fin hpose hfoll88 (fin_W88 j)
    rwa [length_W88] at h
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
    have hev := V199WallBridge.evS_mem (W88 j) sB hfoll88 i
      (by rw [length_W88]; exact hi)
    unfold Langton.evS at hev
    rw [hpose.1, hpose.2.1, hpose.2.2.1, hpose.2.2.2] at hev
    have hband_ext1 : -37 ≤ (Langton.run i sB).y := by
      rw [hpos_i] at hband1
      simp only [] at hband1
      omega
    have hband_ext2 : (Langton.run i sB).y ≤ -26 := by
      rw [hpos_i] at hband2
      simp only [] at hband2
      omega
    have hloc := loc88 j hev hband_ext1 hband_ext2
    rcases hloc with hseg | heast
    · left
      have e : ((run tB i).pos.1 - (-284 - 4 * (j : Int)),
            (run tB i).pos.2 + 19) =
          ((Langton.run i sB).x + 288 + 4 * (j : Int),
            (Langton.run i sB).y + 24) := by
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

theorem segPrem152_of_foll (j : Nat) {sB : Langton.State} {tB : State}
    (hrel : V199WallBridge.RelExt sB tB)
    (hpose : sB.x = -289 - 4 * (j : Int) ∧ sB.y = -36 ∧
      sB.dx = 0 ∧ sB.dy = 1)
    (hfoll : Langton.foll (W152 j ++ Wref88) sB)
    (hrefnext : ∀ c ∈ footRef88 ++ foot88,
      (run tB (18689 + 256 * j)).col
          ((-285 - 4 * (j : Int) - 3) + c.1, -19 + c.2) =
        tplRef88.col c) :
    SegPrem152 tB (-285 - 4 * (j : Int)) (18689 + 256 * j) := by
  obtain ⟨hfoll152, -⟩ := foll_append_inv hfoll
  have hend : (Langton.run (18689 + 256 * j) sB).x =
        -292 - 4 * (j : Int) ∧
      (Langton.run (18689 + 256 * j) sB).y = -24 ∧
      (Langton.run (18689 + 256 * j) sB).dx = -1 ∧
      (Langton.run (18689 + 256 * j) sB).dy = 0 := by
    have h := pose_run_of_foll_fin hpose hfoll152 (fin_W152 j)
    rwa [length_W152] at h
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
    have hev := V199WallBridge.evS_mem (W152 j) sB hfoll152 i
      (by rw [length_W152]; exact hi)
    unfold Langton.evS at hev
    rw [hpose.1, hpose.2.1, hpose.2.2.1, hpose.2.2.2] at hev
    have hband_ext1 : -37 ≤ (Langton.run i sB).y := by
      rw [hpos_i] at hband1
      simp only [] at hband1
      omega
    have hband_ext2 : (Langton.run i sB).y ≤ -26 := by
      rw [hpos_i] at hband2
      simp only [] at hband2
      omega
    have hloc := loc152 j hev hband_ext1 hband_ext2
    rcases hloc with hseg | heast
    · left
      have e : ((run tB i).pos.1 - (-285 - 4 * (j : Int)),
            (run tB i).pos.2 + 19) =
          ((Langton.run i sB).x + 289 + 4 * (j : Int),
            (Langton.run i sB).y + 24) := by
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

/-! ## Actual reference trajectory: anchors, B states, foll extraction -/

def ownInit : State := V197WallLap.decodeMS V197WallLap.startM

def evenATime (j : Nat) : Nat := Langton.tm (63 + j) + (27870 + 384 * j)
def oddATime (j : Nat) : Nat := Langton.tm (64 + j) + (9469 + 128 * j)
def evenState (j : Nat) : State := run ownInit (evenATime j)
def oddState (j : Nat) : State := run ownInit (oddATime j)

def extPrevOddA (j : Nat) : Langton.State :=
  Langton.run (prefixOddAprev j).length (Langton.Z (63 + j))
def extPrevOddB (j : Nat) : Langton.State :=
  Langton.run (prefixOddBprev j).length (Langton.Z (63 + j))
def extEvenA (j : Nat) : Langton.State :=
  Langton.run (prefixEvenA j).length (Langton.Z (63 + j))
def extEvenB (j : Nat) : Langton.State :=
  Langton.run (prefixEvenB j).length (Langton.Z (63 + j))
def extOddA (j : Nat) : Langton.State :=
  Langton.run (prefixOddA j).length (Langton.Z (64 + j))
def extOddB (j : Nat) : Langton.State :=
  Langton.run (prefixOddB j).length (Langton.Z (64 + j))
def extEvenNextA (j : Nat) : Langton.State :=
  Langton.run (prefixEvenA (j + 1)).length (Langton.Z (63 + (j + 1)))

theorem foll_prefix_suffix_of_lap {m : Nat} {pre rest : List Bool}
    (h : Langton.lapW m = pre ++ rest) :
    Langton.foll pre (Langton.Z m) ∧
      Langton.foll rest (Langton.run pre.length (Langton.Z m)) := by
  have hf := (Langton.inv m).fol
  rw [h] at hf
  exact foll_append_inv hf

theorem pose_Z (m : Nat) :
    (Langton.Z m).x = 33 + 4 * (m : Int) ∧ (Langton.Z m).y = 1 ∧
      (Langton.Z m).dx = 1 ∧ (Langton.Z m).dy = 0 := by
  obtain ⟨hx, hy, hdx, hdy⟩ := (Langton.inv m).pos
  exact ⟨by omega, by omega, hdx, hdy⟩

theorem ext_evenA_pose (j : Nat) :
    (Langton.run (prefixEvenA j).length (Langton.Z (63 + j))).x =
        -288 - 4 * (j : Int) ∧
    (Langton.run (prefixEvenA j).length (Langton.Z (63 + j))).y = -24 ∧
    (Langton.run (prefixEvenA j).length (Langton.Z (63 + j))).dx = -1 ∧
    (Langton.run (prefixEvenA j).length (Langton.Z (63 + j))).dy = 0 := by
  have hfoll := (foll_prefix_suffix_of_lap (lap_evenA_eq j)).1
  have hfin : Langton.fin (prefixEvenA j)
      (33 + 4 * ((63 + j : Nat) : Int)) 1 1 0 =
      (-288 - 4 * (j : Int), -24, -1, 0) := by
    have e : 33 + 4 * ((63 + j : Nat) : Int) = 285 + 4 * (j : Int) := by
      simp only [Int.natCast_add]; omega
    rw [e]; exact fin_prefixEvenA j
  exact pose_run_of_foll_fin (pose_Z (63 + j)) hfoll hfin

theorem ext_evenB_pose (j : Nat) :
    (Langton.run (prefixEvenB j).length (Langton.Z (63 + j))).x =
        -288 - 4 * (j : Int) ∧
    (Langton.run (prefixEvenB j).length (Langton.Z (63 + j))).y = -36 ∧
    (Langton.run (prefixEvenB j).length (Langton.Z (63 + j))).dx = -1 ∧
    (Langton.run (prefixEvenB j).length (Langton.Z (63 + j))).dy = 0 := by
  have hfoll := (foll_prefix_suffix_of_lap (lap_evenB_eq j)).1
  have hfin : Langton.fin (prefixEvenB j)
      (33 + 4 * ((63 + j : Nat) : Int)) 1 1 0 =
      (-288 - 4 * (j : Int), -36, -1, 0) := by
    have e : 33 + 4 * ((63 + j : Nat) : Int) = 285 + 4 * (j : Int) := by
      simp only [Int.natCast_add]; omega
    rw [e]; exact fin_prefixEvenB j
  exact pose_run_of_foll_fin (pose_Z (63 + j)) hfoll hfin

theorem ext_oddA_pose (j : Nat) :
    (Langton.run (prefixOddA j).length (Langton.Z (64 + j))).x =
        -289 - 4 * (j : Int) ∧
    (Langton.run (prefixOddA j).length (Langton.Z (64 + j))).y = -24 ∧
    (Langton.run (prefixOddA j).length (Langton.Z (64 + j))).dx = 0 ∧
    (Langton.run (prefixOddA j).length (Langton.Z (64 + j))).dy = 1 := by
  have hfoll := (foll_prefix_suffix_of_lap (lap_oddA_eq j)).1
  have hfin : Langton.fin (prefixOddA j)
      (33 + 4 * ((64 + j : Nat) : Int)) 1 1 0 =
      (-289 - 4 * (j : Int), -24, 0, 1) := by
    have e : 33 + 4 * ((64 + j : Nat) : Int) = 289 + 4 * (j : Int) := by
      simp only [Int.natCast_add]; omega
    rw [e]; exact fin_prefixOddA j
  exact pose_run_of_foll_fin (pose_Z (64 + j)) hfoll hfin

theorem ext_oddB_pose (j : Nat) :
    (Langton.run (prefixOddB j).length (Langton.Z (64 + j))).x =
        -289 - 4 * (j : Int) ∧
    (Langton.run (prefixOddB j).length (Langton.Z (64 + j))).y = -36 ∧
    (Langton.run (prefixOddB j).length (Langton.Z (64 + j))).dx = 0 ∧
    (Langton.run (prefixOddB j).length (Langton.Z (64 + j))).dy = 1 := by
  have hfoll := (foll_prefix_suffix_of_lap (lap_oddB_eq j)).1
  have hfin : Langton.fin (prefixOddB j)
      (33 + 4 * ((64 + j : Nat) : Int)) 1 1 0 =
      (-289 - 4 * (j : Int), -36, 0, 1) := by
    have e : 33 + 4 * ((64 + j : Nat) : Int) = 289 + 4 * (j : Int) := by
      simp only [Int.natCast_add]; omega
    rw [e]; exact fin_prefixOddB j
  exact pose_run_of_foll_fin (pose_Z (64 + j)) hfoll hfin

theorem ext_prevOddA_pose (j : Nat) :
    (extPrevOddA j).x = -285 - 4 * (j : Int) ∧
    (extPrevOddA j).y = -24 ∧
    (extPrevOddA j).dx = 0 ∧
    (extPrevOddA j).dy = 1 := by
  unfold extPrevOddA
  have hfoll := (foll_prefix_suffix_of_lap (lap_prevOddA_eq j)).1
  have hfin : Langton.fin (prefixOddAprev j)
      (33 + 4 * ((63 + j : Nat) : Int)) 1 1 0 =
      (-285 - 4 * (j : Int), -24, 0, 1) := by
    have e : 33 + 4 * ((63 + j : Nat) : Int) = 285 + 4 * (j : Int) := by
      simp only [Int.natCast_add]; omega
    rw [e]; exact fin_prefixOddAprev j
  exact pose_run_of_foll_fin (pose_Z (63 + j)) hfoll hfin

theorem ext_prevOddB_pose (j : Nat) :
    (extPrevOddB j).x = -285 - 4 * (j : Int) ∧
    (extPrevOddB j).y = -36 ∧
    (extPrevOddB j).dx = 0 ∧
    (extPrevOddB j).dy = 1 := by
  unfold extPrevOddB
  have hfoll := (foll_prefix_suffix_of_lap (lap_prevOddB_eq j)).1
  have hfin : Langton.fin (prefixOddBprev j)
      (33 + 4 * ((63 + j : Nat) : Int)) 1 1 0 =
      (-285 - 4 * (j : Int), -36, 0, 1) := by
    have e : 33 + 4 * ((63 + j : Nat) : Int) = 285 + 4 * (j : Int) := by
      simp only [Int.natCast_add]; omega
    rw [e]; exact fin_prefixOddBprev j
  exact pose_run_of_foll_fin (pose_Z (63 + j)) hfoll hfin

theorem ext_evenA_pose' (j : Nat) :
    (extEvenA j).x = -288 - 4 * (j : Int) ∧
    (extEvenA j).y = -24 ∧
    (extEvenA j).dx = -1 ∧
    (extEvenA j).dy = 0 := ext_evenA_pose j

theorem ext_evenB_pose' (j : Nat) :
    (extEvenB j).x = -288 - 4 * (j : Int) ∧
    (extEvenB j).y = -36 ∧
    (extEvenB j).dx = -1 ∧
    (extEvenB j).dy = 0 := ext_evenB_pose j

theorem ext_oddA_pose' (j : Nat) :
    (extOddA j).x = -289 - 4 * (j : Int) ∧
    (extOddA j).y = -24 ∧
    (extOddA j).dx = 0 ∧
    (extOddA j).dy = 1 := ext_oddA_pose j

theorem ext_oddB_pose' (j : Nat) :
    (extOddB j).x = -289 - 4 * (j : Int) ∧
    (extOddB j).y = -36 ∧
    (extOddB j).dx = 0 ∧
    (extOddB j).dy = 1 := ext_oddB_pose j

theorem ext_evenNextA_pose (j : Nat) :
    (extEvenNextA j).x = -292 - 4 * (j : Int) ∧
    (extEvenNextA j).y = -24 ∧
    (extEvenNextA j).dx = -1 ∧
    (extEvenNextA j).dy = 0 := by
  have h := ext_evenA_pose (j + 1)
  unfold extEvenNextA
  simp only [Int.natCast_add, Int.natCast_one] at h
  exact ⟨by omega, h.2.1, h.2.2.1, h.2.2.2⟩


theorem foll_Wref88_ext_evenA (j : Nat) :
    Langton.foll Wref88
      (Langton.run (prefixEvenA j).length (Langton.Z (63 + j))) :=
  (foll_append_inv (foll_prefix_suffix_of_lap (lap_evenA_eq j)).2).1

theorem foll_Wref152_ext_oddA (j : Nat) :
    Langton.foll Wref152
      (Langton.run (prefixOddA j).length (Langton.Z (64 + j))) :=
  (foll_append_inv (foll_prefix_suffix_of_lap (lap_oddA_eq j)).2).1

theorem foll_combined88_ext_evenB (j : Nat) :
    Langton.foll (W88 j ++ Wref152)
      (Langton.run (prefixEvenB j).length (Langton.Z (63 + j))) := by
  rw [combined88_eq]
  apply Langton.foll_append
  · exact (foll_prefix_suffix_of_lap (lap_evenB_eq j)).2
  · have hstate : Langton.run (suffixEvenLap j).length
        (Langton.run (prefixEvenB j).length (Langton.Z (63 + j))) =
        Langton.Z (64 + j) := by
      have hlen : (prefixEvenB j).length + (suffixEvenLap j).length =
          (Langton.lapW (63 + j)).length := by
        rw [lap_evenB_eq, List.length_append]
      calc Langton.run (suffixEvenLap j).length
            (Langton.run (prefixEvenB j).length (Langton.Z (63 + j)))
          = Langton.run ((prefixEvenB j).length +
              (suffixEvenLap j).length) (Langton.Z (63 + j)) :=
            (Langton.run_add _ _ _).symm
        _ = Langton.run (Langton.lapW (63 + j)).length
              (Langton.Z (63 + j)) := by rw [hlen]
        _ = Langton.Z (64 + j) := by
            have h := Langton.Z_succ (63 + j)
            rw [show 63 + j + 1 = 64 + j by omega] at h
            exact h.symm
    rw [hstate]
    exact (foll_prefix_suffix_of_lap (lap_oddB_eq j)).1

theorem foll_combined152_ext_oddB (j : Nat) :
    Langton.foll (W152 j ++ Wref88)
      (Langton.run (prefixOddB j).length (Langton.Z (64 + j))) := by
  rw [combined152_eq]
  have hrest := (foll_prefix_suffix_of_lap (lap_oddB_eq j)).2
  rw [restOddB_eq] at hrest
  exact (foll_append_inv hrest).1

theorem foll_Wref152_ext_prevOddA (j : Nat) :
    Langton.foll Wref152 (extPrevOddA j) :=
  (foll_append_inv (foll_prefix_suffix_of_lap (lap_prevOddA_eq j)).2).1

theorem foll_combined152prev_ext_prevOddB (j : Nat) :
    Langton.foll (W152prev j ++ Wref88) (extPrevOddB j) := by
  unfold extPrevOddB
  rw [combined152prev_eq]
  have hrest := (foll_prefix_suffix_of_lap (lap_prevOddB_eq j)).2
  rw [restOddBprev_eq] at hrest
  exact (foll_append_inv hrest).1

theorem foll_W152prev_ext_prevOddB (j : Nat) :
    Langton.foll (W152prev j) (extPrevOddB j) :=
  (foll_append_inv (foll_combined152prev_ext_prevOddB j)).1

theorem foll_Wref88_ext_evenA' (j : Nat) :
    Langton.foll Wref88 (extEvenA j) :=
  foll_Wref88_ext_evenA j

theorem foll_W88_ext_evenB (j : Nat) :
    Langton.foll (W88 j) (extEvenB j) :=
  (foll_append_inv (foll_combined88_ext_evenB j)).1

theorem foll_Wref152_ext_oddA' (j : Nat) :
    Langton.foll Wref152 (extOddA j) :=
  foll_Wref152_ext_oddA j

theorem foll_W152_ext_oddB (j : Nat) :
    Langton.foll (W152 j) (extOddB j) :=
  (foll_append_inv (foll_combined152_ext_oddB j)).1

theorem foll_Wref88_ext_evenNextA (j : Nat) :
    Langton.foll Wref88 (extEvenNextA j) :=
  foll_Wref88_ext_evenA (j + 1)

theorem run_Z_eq (m n : Nat) :
    Langton.run n (Langton.Z m) =
      Langton.run (Langton.tm m + n) Langton.start := by
  unfold Langton.Z
  exact (Langton.run_add _ _ _).symm

theorem ext_state_eq_of_time {m1 m2 n1 n2 : Nat}
    (h : Langton.tm m1 + n1 = Langton.tm m2 + n2) :
    Langton.run n1 (Langton.Z m1) = Langton.run n2 (Langton.Z m2) := by
  rw [run_Z_eq, run_Z_eq, h]

theorem run_ext_state_eq {m n k m2 n2 : Nat}
    (h : Langton.tm m + (n + k) = Langton.tm m2 + n2) :
    Langton.run k (Langton.run n (Langton.Z m)) =
      Langton.run n2 (Langton.Z m2) := by
  rw [← Langton.run_add]
  exact ext_state_eq_of_time h

theorem run_Wref152_extPrevOddA (j : Nat) :
    Langton.run Wref152.length (extPrevOddA j) = extPrevOddB j := by
  unfold extPrevOddA extPrevOddB
  apply run_ext_state_eq
  rw [length_Wref152, length_prefixOddAprev, length_prefixOddBprev]
  omega

theorem run_W152prev_extPrevOddB (j : Nat) :
    Langton.run (W152prev j).length (extPrevOddB j) = extEvenA j := by
  unfold extPrevOddB extEvenA
  apply run_ext_state_eq
  rw [length_W152prev, length_prefixOddBprev, length_prefixEvenA]
  omega

theorem run_Wref88_extEvenA (j : Nat) :
    Langton.run Wref88.length (extEvenA j) = extEvenB j := by
  unfold extEvenA extEvenB
  apply run_ext_state_eq
  rw [length_Wref88, length_prefixEvenA, length_prefixEvenB]
  omega

theorem run_W88_extEvenB (j : Nat) :
    Langton.run (W88 j).length (extEvenB j) = extOddA j := by
  unfold extEvenB extOddA
  apply run_ext_state_eq
  have htm : Langton.tm (64 + j) =
      Langton.tm (63 + j) + (Langton.lapW (63 + j)).length := by
    rw [show 64 + j = (63 + j) + 1 by omega]
    rfl
  rw [length_W88, length_prefixEvenB, length_prefixOddA, htm,
    V199WallBridge.lapW_length]
  omega

theorem run_Wref152_extOddA (j : Nat) :
    Langton.run Wref152.length (extOddA j) = extOddB j := by
  unfold extOddA extOddB
  apply run_ext_state_eq
  rw [length_Wref152, length_prefixOddA, length_prefixOddB]
  omega

theorem run_W152_extOddB (j : Nat) :
    Langton.run (W152 j).length (extOddB j) = extEvenNextA j := by
  unfold extOddB extEvenNextA
  rw [show 63 + (j + 1) = 64 + j by omega]
  apply run_ext_state_eq
  rw [length_W152, length_prefixOddB, length_prefixEvenA]
  omega


theorem relExt_evenA (j : Nat) :
    V199WallBridge.RelExt
      (Langton.run (prefixEvenA j).length (Langton.Z (63 + j)))
      (evenState j) := by
  have hown : evenState j =
      run ownInit (Langton.tm (63 + j) + (prefixEvenA j).length) := by
    unfold evenState evenATime
    rw [length_prefixEvenA]
  have hext : Langton.run (prefixEvenA j).length (Langton.Z (63 + j)) =
      Langton.run (Langton.tm (63 + j) + (prefixEvenA j).length)
        Langton.start :=
    run_Z_eq _ _
  rw [hown, hext]
  exact V199WallBridge.relExt_run _ V199WallBridge.relExt_init

theorem relExt_oddA (j : Nat) :
    V199WallBridge.RelExt
      (Langton.run (prefixOddA j).length (Langton.Z (64 + j)))
      (oddState j) := by
  have hown : oddState j =
      run ownInit (Langton.tm (64 + j) + (prefixOddA j).length) := by
    unfold oddState oddATime
    rw [length_prefixOddA]
  have hext : Langton.run (prefixOddA j).length (Langton.Z (64 + j)) =
      Langton.run (Langton.tm (64 + j) + (prefixOddA j).length)
        Langton.start :=
    run_Z_eq _ _
  rw [hown, hext]
  exact V199WallBridge.relExt_run _ V199WallBridge.relExt_init

theorem relExt_evenB (j : Nat) :
    V199WallBridge.RelExt
      (Langton.run (prefixEvenB j).length (Langton.Z (63 + j)))
      (run (evenState j) 96) := by
  have hown : run (evenState j) 96 =
      run ownInit (Langton.tm (63 + j) + (prefixEvenB j).length) := by
    unfold evenState evenATime
    rw [← run_add, length_prefixEvenB]
    congr 1
    omega
  have hext : Langton.run (prefixEvenB j).length (Langton.Z (63 + j)) =
      Langton.run (Langton.tm (63 + j) + (prefixEvenB j).length)
        Langton.start :=
    run_Z_eq _ _
  rw [hown, hext]
  exact V199WallBridge.relExt_run _ V199WallBridge.relExt_init

theorem relExt_oddB (j : Nat) :
    V199WallBridge.RelExt
      (Langton.run (prefixOddB j).length (Langton.Z (64 + j)))
      (run (oddState j) 96) := by
  have hown : run (oddState j) 96 =
      run ownInit (Langton.tm (64 + j) + (prefixOddB j).length) := by
    unfold oddState oddATime
    rw [← run_add, length_prefixOddB]
    congr 1
    omega
  have hext : Langton.run (prefixOddB j).length (Langton.Z (64 + j)) =
      Langton.run (Langton.tm (64 + j) + (prefixOddB j).length)
        Langton.start :=
    run_Z_eq _ _
  rw [hown, hext]
  exact V199WallBridge.relExt_run _ V199WallBridge.relExt_init

/-! ## Anchor pose/template and segment premises for the actual trajectory -/

theorem even_anchor_pose (j : Nat) :
    (evenState j).pos = (-284 - 4 * (j : Int), -19) ∧
      (evenState j).dir = 3 := by
  have hrel := relExt_evenA j
  have hpose := ext_evenA_pose j
  refine ⟨?_, ?_⟩
  · rw [hrel.pos, hpose.1, hpose.2.1]
    exact Prod.ext (by simp only []; omega) (by simp only []; omega)
  · rw [hrel.dir, hpose.2.2.1, hpose.2.2.2]
    rfl

theorem odd_anchor_pose (j : Nat) :
    (oddState j).pos = (-285 - 4 * (j : Int), -19) ∧
      (oddState j).dir = 0 := by
  have hrel := relExt_oddA j
  have hpose := ext_oddA_pose j
  refine ⟨?_, ?_⟩
  · rw [hrel.pos, hpose.1, hpose.2.1]
    exact Prod.ext (by simp only []; omega) (by simp only []; omega)
  · rw [hrel.dir, hpose.2.2.1, hpose.2.2.2]
    rfl

theorem even_anchor_ref (j : Nat) :
    ∀ c ∈ footRef88,
      (evenState j).col ((-284 - 4 * (j : Int)) + c.1, -19 + c.2) =
        tplRef88.col c := by
  intro c hc
  have h := ref_col_of_foll wref88_first length_Wref88
    (ext_evenA_pose j) (foll_Wref88_ext_evenA j) (relExt_evenA j)
    c hc
  have e : ((-284 - 4 * (j : Int)) + c.1, -19 + c.2) =
      ((-288 - 4 * (j : Int) + 4) + c.1, (-24 + 5) + c.2) :=
    Prod.ext (by simp only []; omega) (by simp only []; omega)
  rw [e]; exact h

theorem odd_anchor_ref (j : Nat) :
    ∀ c ∈ footRef152,
      (oddState j).col ((-285 - 4 * (j : Int)) + c.1, -19 + c.2) =
        tplRef152.col c := by
  intro c hc
  have h := ref_col_of_foll wref152_first length_Wref152
    (ext_oddA_pose j) (foll_Wref152_ext_oddA j) (relExt_oddA j)
    c hc
  have e : ((-285 - 4 * (j : Int)) + c.1, -19 + c.2) =
      ((-289 - 4 * (j : Int) + 4) + c.1, (-24 + 5) + c.2) :=
    Prod.ext (by simp only []; omega) (by simp only []; omega)
  rw [e]; exact h

set_option maxRecDepth 100000 in
theorem diff88West_spec : ∀ c ∈ diff88West,
    c.1 = -2 ∧ -10 ≤ c.2 ∧ c.2 ≤ -9 ∧ c ∉ seg88 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem diff88East_spec : ∀ c ∈ diff88East,
    c.1 = 2 ∧ -8 ≤ c.2 ∧ c.2 ≤ -7 ∧ (c.1 - 3, c.2) ∉ seg152 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem diff152West_spec : ∀ c ∈ diff152West,
    c.1 = -3 ∧ -12 ≤ c.2 ∧ c.2 ≤ -7 ∧ c ∉ seg152 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem diff152Mid_spec : ∀ c ∈ diff152Mid,
    c.1 ≤ 3 ∧ -11 ≤ c.2 ∧ c.2 ≤ -2 ∧ (c.1 - 1, c.2) ∉ seg88 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem diff152Far_spec : ∀ c ∈ diff152Far,
    c.1 = 3 ∧ -11 ≤ c.2 ∧ c.2 ≤ -4 ∧
      (c.1 - 4, c.2) ∉ seg152 ∧ (c.1 - 1, c.2) ∉ seg88 := by
  decide +kernel

/-- Reference template colours on `footRef88 ∪ foot88` at the even
anchor (external coordinates).  `footRef88` by first-visit reading;
the four remaining `foot88` cells by phase propagation. -/
theorem ext_evenA_black_S88 (j : Nat) :
    ∀ c ∈ footRef88 ++ foot88,
      (extEvenA j).black ((-288 - 4 * (j : Int)) + c.1) (-24 + c.2) =
        tplRef88.col c := by
  intro c hc
  have hRef : ∀ c ∈ footRef88,
      (extEvenA j).black ((-288 - 4 * (j : Int)) + c.1) (-24 + c.2) =
        tplRef88.col c := by
    intro c hc
    have hown := even_anchor_ref j c hc
    rw [(relExt_evenA j).col] at hown
    have e1 : (-288 - 4 * (j : Int)) + c.1 =
        ((-284 - 4 * (j : Int)) + c.1) - 4 := by omega
    have e2 : -24 + c.2 = (-19 + c.2) - 5 := by omega
    rw [e1, e2]
    exact hown
  rcases List.mem_append.mp hc with hc | hc
  · exact hRef c hc
  · rcases foot88_cases c hc with href | hwest | heast
    · exact hRef c href
    · have hspec := diff88West_spec c hwest
      have htpl : tplRef88.col c = false :=
        tplRef88_diff_false c (List.mem_append_left diff88East hwest)
      rw [htpl]
      have h1 : (extEvenB j).black ((-288 - 4 * (j : Int)) + c.1)
            (-24 + c.2) =
          (extEvenA j).black ((-288 - 4 * (j : Int)) + c.1)
            (-24 + c.2) := by
        have h := black_after_Wref88_eq (ext_evenA_pose' j)
          (foll_Wref88_ext_evenA' j)
          (vl_Wref88_diff88West_nil c hwest)
        rw [run_Wref88_extEvenA] at h
        exact h
      have h2 : (extOddA j).black ((-288 - 4 * (j : Int)) + c.1)
            (-24 + c.2) =
          (extEvenB j).black ((-288 - 4 * (j : Int)) + c.1)
            (-24 + c.2) := by
        have hnotseg :
            (((-288 - 4 * (j : Int)) + c.1) + 288 + 4 * (j : Int),
              (-24 + c.2) + 24) ∉ seg88 := by
          have e1 : ((-288 - 4 * (j : Int)) + c.1) + 288 +
              4 * (j : Int) = c.1 := by omega
          have e2 : (-24 + c.2) + 24 = c.2 := by omega
          rw [e1, e2]
          exact hspec.2.2.2
        have h := black_after_W88_eq j (ext_evenB_pose' j)
          (foll_W88_ext_evenB j) (by omega) (by omega) (by omega)
          hnotseg
        rw [run_W88_extEvenB] at h
        exact h
      have h3 : (extOddA j).black ((-288 - 4 * (j : Int)) + c.1)
            (-24 + c.2) = false := by
        have h := black_before_Wref152_false (ext_oddA_pose' j)
          (foll_Wref152_ext_oddA' j)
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
      have h1 : (extPrevOddB j).black ((-288 - 4 * (j : Int)) + c.1)
            (-24 + c.2) = false := by
        have h := black_after_Wref152_false (ext_prevOddA_pose j)
          (foll_Wref152_ext_prevOddA j)
          (cx := c.1 - 3) (cy := c.2)
          (Or.inr (vl_Wref152_diff88East_prev c heast))
        rw [run_Wref152_extPrevOddA] at h
        have e1 : (-285 - 4 * (j : Int)) + (c.1 - 3) =
            (-288 - 4 * (j : Int)) + c.1 := by omega
        rw [e1] at h
        exact h
      have h2 : (extEvenA j).black ((-288 - 4 * (j : Int)) + c.1)
            (-24 + c.2) =
          (extPrevOddB j).black ((-288 - 4 * (j : Int)) + c.1)
            (-24 + c.2) := by
        have hnotseg :
            (((-288 - 4 * (j : Int)) + c.1) + 285 + 4 * (j : Int),
              (-24 + c.2) + 24) ∉ seg152 := by
          have e1 : ((-288 - 4 * (j : Int)) + c.1) + 285 +
              4 * (j : Int) = c.1 - 3 := by omega
          have e2 : (-24 + c.2) + 24 = c.2 := by omega
          rw [e1, e2]
          exact hspec.2.2.2
        have h := black_after_W152prev_eq j (ext_prevOddB_pose j)
          (foll_W152prev_ext_prevOddB j) (by omega) (by omega)
          (by omega) hnotseg
        rw [run_W152prev_extPrevOddB] at h
        exact h
      exact h2.trans h1

/-- Reference template colours on `footRef152 ∪ foot152` at the odd
anchor (external coordinates). -/
theorem ext_oddA_black_S152 (j : Nat) :
    ∀ c ∈ footRef152 ++ foot152,
      (extOddA j).black ((-289 - 4 * (j : Int)) + c.1) (-24 + c.2) =
        tplRef152.col c := by
  intro c hc
  have hRef : ∀ c ∈ footRef152,
      (extOddA j).black ((-289 - 4 * (j : Int)) + c.1) (-24 + c.2) =
        tplRef152.col c := by
    intro c hc
    have hown := odd_anchor_ref j c hc
    rw [(relExt_oddA j).col] at hown
    have e1 : (-289 - 4 * (j : Int)) + c.1 =
        ((-285 - 4 * (j : Int)) + c.1) - 4 := by omega
    have e2 : -24 + c.2 = (-19 + c.2) - 5 := by omega
    rw [e1, e2]
    exact hown
  rcases List.mem_append.mp hc with hc | hc
  · exact hRef c hc
  · rcases foot152_cases c hc with href | hwest | hspecial | hmid | hfar
    · exact hRef c href
    · have hspec := diff152West_spec c hwest
      have htpl : tplRef152.col c = false :=
        tplRef152_diff_false c (List.mem_append_left _ hwest)
      rw [htpl]
      have h1 : (extOddB j).black ((-289 - 4 * (j : Int)) + c.1)
            (-24 + c.2) =
          (extOddA j).black ((-289 - 4 * (j : Int)) + c.1)
            (-24 + c.2) := by
        have h := black_after_Wref152_eq (ext_oddA_pose' j)
          (foll_Wref152_ext_oddA' j)
          (vl_Wref152_diff152West_nil c hwest)
        rw [run_Wref152_extOddA] at h
        exact h
      have h2 : (extEvenNextA j).black ((-289 - 4 * (j : Int)) + c.1)
            (-24 + c.2) =
          (extOddB j).black ((-289 - 4 * (j : Int)) + c.1)
            (-24 + c.2) := by
        have hnotseg :
            (((-289 - 4 * (j : Int)) + c.1) + 289 + 4 * (j : Int),
              (-24 + c.2) + 24) ∉ seg152 := by
          have e1 : ((-289 - 4 * (j : Int)) + c.1) + 289 +
              4 * (j : Int) = c.1 := by omega
          have e2 : (-24 + c.2) + 24 = c.2 := by omega
          rw [e1, e2]
          exact hspec.2.2.2
        have h := black_after_W152_eq j (ext_oddB_pose' j)
          (foll_W152_ext_oddB j) (by omega) (by omega) (by omega)
          hnotseg
        rw [run_W152_extOddB] at h
        exact h
      have h3 : (extEvenNextA j).black ((-289 - 4 * (j : Int)) + c.1)
            (-24 + c.2) = false := by
        have h := black_before_Wref88_false (ext_evenNextA_pose j)
          (foll_Wref88_ext_evenNextA j)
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
      have hfoll88 : Langton.foll (Langton.V.drop 8 ++ rest88 j)
          (extEvenB j) := by
        rw [← W88_eq_drop8_rest88]
        exact foll_W88_ext_evenB j
      obtain ⟨hfollHead, hfollRest⟩ := foll_append_inv hfoll88
      have hHead :
          (Langton.run (Langton.V.drop 8).length (extEvenB j)).black
              ((-289 - 4 * (j : Int)) + 1) (-24 + -13) = false := by
        have h := black_after_drop8_false (ext_evenB_pose' j)
          hfollHead (cx := 0) (cy := -1) vl_drop8_special
        have e1 : (-288 - 4 * (j : Int)) + 0 =
            (-289 - 4 * (j : Int)) + 1 := by omega
        have e2 : -36 + -1 = -24 + -13 := by omega
        rw [e1, e2] at h
        exact h
      have hRestPose :
          (Langton.run (Langton.V.drop 8).length (extEvenB j)).x =
              -290 - 4 * (j : Int) ∧
          (Langton.run (Langton.V.drop 8).length (extEvenB j)).y =
              -40 ∧
          (Langton.run (Langton.V.drop 8).length (extEvenB j)).dx =
              -1 ∧
          (Langton.run (Langton.V.drop 8).length (extEvenB j)).dy =
              0 := by
        have h := pose_run_of_foll_fin (ext_evenB_pose' j) hfollHead
          (fin_drop8_west (-288 - 4 * (j : Int)) (-36))
        exact ⟨by omega, by omega, h.2.2.1, h.2.2.2⟩
      have hRest :
          (Langton.run (rest88 j).length
              (Langton.run (Langton.V.drop 8).length
                (extEvenB j))).black
              ((-289 - 4 * (j : Int)) + 1) (-24 + -13) =
          (Langton.run (Langton.V.drop 8).length (extEvenB j)).black
              ((-289 - 4 * (j : Int)) + 1) (-24 + -13) :=
        black_after_rest88_eq j hRestPose hfollRest (by omega)
          (by omega) (by omega)
      have hState :
          Langton.run (rest88 j).length
              (Langton.run (Langton.V.drop 8).length (extEvenB j)) =
            extOddA j := by
        have hlen : (Langton.V.drop 8).length + (rest88 j).length =
            (W88 j).length := by
          rw [length_drop8, length_rest88, length_W88]
          omega
        calc Langton.run (rest88 j).length
              (Langton.run (Langton.V.drop 8).length (extEvenB j))
            = Langton.run (W88 j).length (extEvenB j) := by
              rw [← Langton.run_add, hlen]
          _ = extOddA j := run_W88_extEvenB j
      rw [hState] at hRest
      exact hRest.trans hHead
    · have hspec := diff152Mid_spec c hmid
      have htpl : tplRef152.col c = false := by
        apply tplRef152_diff_false
        apply List.mem_append_right
        apply List.mem_cons_of_mem
        exact List.mem_append_left diff152Far hmid
      rw [htpl]
      have h1 : (extEvenB j).black ((-289 - 4 * (j : Int)) + c.1)
            (-24 + c.2) = false := by
        have h := black_after_Wref88_false (ext_evenA_pose' j)
          (foll_Wref88_ext_evenA' j)
          (cx := c.1 - 1) (cy := c.2)
          (vl_Wref88_diff152Mid_prev c hmid)
        rw [run_Wref88_extEvenA] at h
        have e1 : (-288 - 4 * (j : Int)) + (c.1 - 1) =
            (-289 - 4 * (j : Int)) + c.1 := by omega
        rw [e1] at h
        exact h
      have h2 : (extOddA j).black ((-289 - 4 * (j : Int)) + c.1)
            (-24 + c.2) =
          (extEvenB j).black ((-289 - 4 * (j : Int)) + c.1)
            (-24 + c.2) := by
        have hnotseg :
            (((-289 - 4 * (j : Int)) + c.1) + 288 + 4 * (j : Int),
              (-24 + c.2) + 24) ∉ seg88 := by
          have e1 : ((-289 - 4 * (j : Int)) + c.1) + 288 +
              4 * (j : Int) = c.1 - 1 := by omega
          have e2 : (-24 + c.2) + 24 = c.2 := by omega
          rw [e1, e2]
          exact hspec.2.2.2
        have h := black_after_W88_eq j (ext_evenB_pose' j)
          (foll_W88_ext_evenB j) (by omega) (by omega) (by omega)
          hnotseg
        rw [run_W88_extEvenB] at h
        exact h
      exact h2.trans h1
    · have hspec := diff152Far_spec c hfar
      have htpl : tplRef152.col c = false := by
        apply tplRef152_diff_false
        apply List.mem_append_right
        apply List.mem_cons_of_mem
        exact List.mem_append_right diff152Mid hfar
      rw [htpl]
      have h1 : (extPrevOddB j).black ((-289 - 4 * (j : Int)) + c.1)
            (-24 + c.2) = false := by
        have h := black_after_Wref152_false (ext_prevOddA_pose j)
          (foll_Wref152_ext_prevOddA j)
          (cx := c.1 - 4) (cy := c.2)
          (Or.inr (vl_Wref152_diff152Far_prev c hfar))
        rw [run_Wref152_extPrevOddA] at h
        have e1 : (-285 - 4 * (j : Int)) + (c.1 - 4) =
            (-289 - 4 * (j : Int)) + c.1 := by omega
        rw [e1] at h
        exact h
      have h2 : (extEvenA j).black ((-289 - 4 * (j : Int)) + c.1)
            (-24 + c.2) =
          (extPrevOddB j).black ((-289 - 4 * (j : Int)) + c.1)
            (-24 + c.2) := by
        have hnotseg :
            (((-289 - 4 * (j : Int)) + c.1) + 285 + 4 * (j : Int),
              (-24 + c.2) + 24) ∉ seg152 := by
          have e1 : ((-289 - 4 * (j : Int)) + c.1) + 285 +
              4 * (j : Int) = c.1 - 4 := by omega
          have e2 : (-24 + c.2) + 24 = c.2 := by omega
          rw [e1, e2]
          exact hspec.2.2.2.1
        have h := black_after_W152prev_eq j (ext_prevOddB_pose j)
          (foll_W152prev_ext_prevOddB j) (by omega) (by omega)
          (by omega) hnotseg
        rw [run_W152prev_extPrevOddB] at h
        exact h
      have h3 : (extEvenB j).black ((-289 - 4 * (j : Int)) + c.1)
            (-24 + c.2) =
          (extEvenA j).black ((-289 - 4 * (j : Int)) + c.1)
            (-24 + c.2) := by
        have h := black_after_Wref88_eq (ext_evenA_pose' j)
          (foll_Wref88_ext_evenA' j)
          (cx := c.1 - 1) (cy := c.2)
          (vl_Wref88_diff152Far_prev_nil c hfar)
        rw [run_Wref88_extEvenA] at h
        have e1 : (-288 - 4 * (j : Int)) + (c.1 - 1) =
            (-289 - 4 * (j : Int)) + c.1 := by omega
        rw [e1] at h
        exact h
      have h4 : (extOddA j).black ((-289 - 4 * (j : Int)) + c.1)
            (-24 + c.2) =
          (extEvenB j).black ((-289 - 4 * (j : Int)) + c.1)
            (-24 + c.2) := by
        have hnotseg :
            (((-289 - 4 * (j : Int)) + c.1) + 288 + 4 * (j : Int),
              (-24 + c.2) + 24) ∉ seg88 := by
          have e1 : ((-289 - 4 * (j : Int)) + c.1) + 288 +
              4 * (j : Int) = c.1 - 1 := by omega
          have e2 : (-24 + c.2) + 24 = c.2 := by omega
          rw [e1, e2]
          exact hspec.2.2.2.2
        have h := black_after_W88_eq j (ext_evenB_pose' j)
          (foll_W88_ext_evenB j) (by omega) (by omega) (by omega)
          hnotseg
        rw [run_W88_extEvenB] at h
        exact h
      exact h4.trans (h3.trans (h2.trans h1))

theorem even_anchor_S (j : Nat) :
    ∀ c ∈ footRef88 ++ foot88,
      (evenState j).col ((-284 - 4 * (j : Int)) + c.1, -19 + c.2) =
        tplRef88.col c := by
  intro c hc
  have h := ext_evenA_black_S88 j c hc
  rw [(relExt_evenA j).col]
  have e1 : ((-284 - 4 * (j : Int)) + c.1) - 4 =
      (-288 - 4 * (j : Int)) + c.1 := by omega
  have e2 : (-19 + c.2) - 5 = -24 + c.2 := by omega
  rw [e1, e2]
  exact h

theorem odd_anchor_S (j : Nat) :
    ∀ c ∈ footRef152 ++ foot152,
      (oddState j).col ((-285 - 4 * (j : Int)) + c.1, -19 + c.2) =
        tplRef152.col c := by
  intro c hc
  have h := ext_oddA_black_S152 j c hc
  rw [(relExt_oddA j).col]
  have e1 : ((-285 - 4 * (j : Int)) + c.1) - 4 =
      (-289 - 4 * (j : Int)) + c.1 := by omega
  have e2 : (-19 + c.2) - 5 = -24 + c.2 := by omega
  rw [e1, e2]
  exact h



/-! ## Anchor time/state recurrences -/

theorem oddATime_eq (j : Nat) :
    oddATime j = evenATime j + (96 + (18503 + 256 * j)) := by
  unfold oddATime evenATime
  have htm : Langton.tm (64 + j) =
      Langton.tm (63 + j) + (Langton.lapW (63 + j)).length := by
    rw [show 64 + j = (63 + j) + 1 by omega]
    rfl
  rw [htm, V199WallBridge.lapW_length]
  omega

theorem evenATime_succ_eq (j : Nat) :
    evenATime (j + 1) = oddATime j + (96 + (18689 + 256 * j)) := by
  unfold evenATime oddATime
  rw [show 63 + (j + 1) = 64 + j by omega]
  omega

theorem oddState_eq (j : Nat) :
    oddState j = run (run (evenState j) 96) (18503 + 256 * j) := by
  unfold oddState evenState
  rw [oddATime_eq]
  simp only [run_add]

theorem evenState_succ_eq (j : Nat) :
    evenState (j + 1) = run (run (oddState j) 96) (18689 + 256 * j) := by
  unfold evenState oddState
  rw [evenATime_succ_eq]
  simp only [run_add]

/-- **SegPrem88 discharged** for the actual reference trajectory:
even anchor `evenState j` (ax = -284-4j, lap 63+j seg12+168),
segment length 18503+256j to the odd anchor. -/
theorem segPrem88_actual (j : Nat) :
    SegPrem88 (run (evenState j) 96) (-284 - 4 * (j : Int))
      (18503 + 256 * j) := by
  apply segPrem88_of_foll j (relExt_evenB j) (ext_evenB_pose j)
    (foll_combined88_ext_evenB j)
  intro c hc
  have h := odd_anchor_S j c hc
  rw [← oddState_eq]
  have e1 : (-284 - 4 * (j : Int) - 1) + c.1 =
      (-285 - 4 * (j : Int)) + c.1 := by omega
  rw [e1]
  exact h

/-- **SegPrem152 discharged** for the actual reference trajectory:
odd anchor `oddState j` (ax = -285-4j, lap 64+j seg4+187),
segment length 18689+256j to the next even anchor. -/
theorem segPrem152_actual (j : Nat) :
    SegPrem152 (run (oddState j) 96) (-285 - 4 * (j : Int))
      (18689 + 256 * j) := by
  apply segPrem152_of_foll j (relExt_oddB j) (ext_oddB_pose j)
    (foll_combined152_ext_oddB j)
  intro c hc
  have h := even_anchor_S (j + 1) c hc
  rw [← evenState_succ_eq]
  simp only [Int.natCast_add, Int.natCast_one] at h
  have e1 : (-285 - 4 * (j : Int) - 3) + c.1 =
      (-284 - 4 * ((j : Int) + 1)) + c.1 := by omega
  rw [e1]
  exact h


#print axioms segPrem88_of_foll
#print axioms segPrem152_of_foll
#print axioms even_anchor_pose
#print axioms odd_anchor_pose
#print axioms even_anchor_ref
#print axioms odd_anchor_ref
#print axioms even_anchor_S
#print axioms odd_anchor_S
#print axioms segPrem88_actual
#print axioms segPrem152_actual
#print axioms oddState_eq
#print axioms evenState_succ_eq
end V211CopySegPrem
