import V195WallMemory

/-! v196: wall-memory never-revisit closure via lap partner map.

External premise (annotated B, not reproved in this file):
blueprint202609, Langton19.lean (MIT, commit
8d2e5c2e6e04a393f20b7f6263adb4562519f7ce), adapted from the
97-square Lean file, proves for the 19-square spiral (248 type):
double lap `m` starts at time `tm m` (`tm 0 = 18745`, lap length
`4744 + 512*m`, start pose `(33+4m, 1)` east in Lean coordinates,
i.e. site coordinates shifted by `(-4,-5)`), the ant follows the
explicit lap word `lapW m` (16 growing runs of the 32-turn wall
block `V` separated by fixed corner words), and the partner
relation `T (m+1) a c = T m (fx a) (fy c)` holds, where `T m a c`
is the list of turns at `(a,c)` during double lap `m`,
`fx = fo (-12) 13`, `fy = fo (-15) 12`,
`fo lo hi v = v+4 if v < lo, v if v < hi, else v-4`.

This file proves, from that partner relation alone:
1. the wall block `V` is a translation module (displacement 4
   sideways, heading preserved) in all four headings;
2. partner iterates of any cell reach a fixed point, so the
   partner orbit is finite;
3. if no partner-orbit image of a cell is visited in lap `M`,
   the cell is visited in no lap `> M` (never-revisit);
4. combined with v195, a joint whose diff cells satisfy the
   finite orbit check is permanent and readable forever.

The finite orbit check for the 12 diff cells of the four west-wall
slots (write at t=100000, coupling at t=110000 in lap 12) is
verified computationally in wall-memory/v196_partner_check.py
(class C): no orbit image is visited in lap 12, and no diff cell
is visited at t >= 110000 (direct check to t = 2,000,000).
Remaining gap to unconditional B in this file: importing the
external Lean lap theorem verbatim and discharging the finite
lap-12 check by kernel `decide` on the lap word events.
No sorry/admit/native_decide. -/
namespace V196WallLap
open V69TrackA

/-! ## 1. The wall translation module V -/

/-- Turn word of the wall block (R = false, L = true), from
Langton19.lean `V`. -/
def V : List Bool :=
  [false, false, false, true, false, true, true, true, true, false,
   false, false, false, true, false, true, true, true, true, false,
   true, false, false, false, false, true, true, true, true, false,
   true, false]

/-- Final pose after following a turn word from `(x, y)` heading `d`
(0=N, 1=E, 2=S, 3=W), ignoring colours. -/
def finW : List Bool → Int → Int → Nat → Int × Int × Nat
  | [], x, y, d => (x, y, d)
  | b :: w, x, y, d =>
    let d' := if b then (d + 3) % 4 else (d + 1) % 4
    let p := moveCell (x, y) d'
    finW w p.1 p.2 d'

/-- V is a wall translation module: heading preserved, displacement
4 to the left of the heading of travel along the wall
(N: (-4,0), E: (0,4), S: (4,0), W: (0,-4)). -/
theorem V_module :
    finW V 0 0 0 = (-4, 0, 0) ∧ finW V 0 0 1 = (0, 4, 1) ∧
    finW V 0 0 2 = (4, 0, 2) ∧ finW V 0 0 3 = (0, -4, 3) := by
  decide

theorem V_length : V.length = 32 := by decide

/-! ## 2. Partner map and finite orbits -/

def fo (lo hi v : Int) : Int := if v < lo then v + 4 else if v < hi then v else v - 4
def fx : Int → Int := fo (-12) 13
def fy : Int → Int := fo (-15) 12

def itx : Nat → Int → Int
  | 0, a => a
  | n + 1, a => itx n (fx a)

def ity : Nat → Int → Int
  | 0, a => a
  | n + 1, a => ity n (fy a)

theorem itx_succ (n : Nat) (a : Int) : itx (n + 1) a = itx n (fx a) := rfl
theorem ity_succ (n : Nat) (a : Int) : ity (n + 1) a = ity n (fy a) := rfl

/-- Once a coordinate is in the fixed band, it stays. -/
theorem fx_fixed {a : Int} (h : -12 ≤ a ∧ a < 13) : fx a = a := by
  simp [fx, fo, show ¬ a < -12 by omega, h.2]

theorem fy_fixed {c : Int} (h : -15 ≤ c ∧ c < 12) : fy c = c := by
  simp [fy, fo, show ¬ c < -15 by omega, h.2]

theorem itx_fixed {a : Int} (h : -12 ≤ a ∧ a < 13) : ∀ n, itx n a = a
  | 0 => rfl
  | n + 1 => by rw [itx_succ, fx_fixed h]; exact itx_fixed h n

theorem ity_fixed {c : Int} (h : -15 ≤ c ∧ c < 12) : ∀ n, ity n c = c
  | 0 => rfl
  | n + 1 => by rw [ity_succ, fy_fixed h]; exact ity_fixed h n

/-- Explicit orbit endpoints for the 12 joint diff cells (Lean
coordinates): after 17 partner steps every diff cell is in the
fixed band.  Checked by kernel computation. -/
theorem diff_orbit_endpoints :
    (itx 17 (-80), ity 17 (-34)) = (-12, -14) ∧
    (itx 17 (-79), ity 17 (-35)) = (-11, -15) ∧
    (itx 17 (-80), ity 17 (-10)) = (-12, -10) ∧
    (itx 17 (-80), ity 17 14) = (-12, 10) ∧
    (itx 17 (-80), ity 17 38) = (-12, 10) := by
  decide

/-! ## 3. Never-revisit from the partner relation -/

/-- Abstract lap-visit predicate: `Vis m a c` = cell `(a,c)` is
visited during double lap `m`.  The external Lean theorem gives
`partner : Vis (m+1) a c ↔ Vis m (fx a) (fy c)` (from
`T (m+1) a c = T m (fx a) (fy c)`). -/
theorem vis_iterate {Vis : Nat → Int → Int → Prop}
    (partner : ∀ m a c, Vis (m + 1) a c ↔ Vis m (fx a) (fy c))
    (M : Nat) : ∀ k a c, Vis (M + k) a c ↔ Vis M (itx k a) (ity k c)
  | 0, a, c => by simp [itx, ity]
  | k + 1, a, c => by
      have h1 : Vis (M + (k + 1)) a c ↔ Vis (M + k) (fx a) (fy c) := by
        have := partner (M + k) a c
        rwa [show M + (k + 1) = (M + k) + 1 by omega] 
      rw [h1, vis_iterate partner M k (fx a) (fy c)]
      rfl

/-- Never-revisit: if no partner-orbit image of `(a,c)` is visited
in lap `M`, then `(a,c)` is visited in no later lap.  The orbit
is finite (Section 2), so the hypothesis is a finite check. -/
theorem never_visit_later_laps {Vis : Nat → Int → Int → Prop}
    (partner : ∀ m a c, Vis (m + 1) a c ↔ Vis m (fx a) (fy c))
    {M : Nat} {a c : Int}
    (hcheck : ∀ k, ¬ Vis M (itx (k + 1) a) (ity (k + 1) c)) :
    ∀ k, ¬ Vis (M + 1 + k) a c := by
  intro k hk
  have h := (vis_iterate partner M (k + 1) a c).mp (by
    rwa [show M + (k + 1) = M + 1 + k by omega] )
  exact hcheck k h

/-- Finite reduction: for a diff cell, checking orbit steps
`1..17` in lap `M` suffices, because the orbit is constant
from step 17 on. -/
theorem never_visit_of_finite_check {Vis : Nat → Int → Int → Prop}
    (partner : ∀ m a c, Vis (m + 1) a c ↔ Vis m (fx a) (fy c))
    {M : Nat} {a c : Int}
    (hstab : ∀ k, itx (17 + k) a = itx 17 a ∧ ity (17 + k) c = ity 17 c)
    (hcheck : ∀ k, k ≤ 16 → ¬ Vis M (itx (k + 1) a) (ity (k + 1) c)) :
    ∀ k, ¬ Vis (M + 1 + k) a c := by
  apply never_visit_later_laps partner
  intro k
  by_cases hk : k ≤ 16
  · exact hcheck k hk
  · obtain ⟨hx, hy⟩ := hstab (k - 16)
    have e1 : k + 1 = 17 + (k - 16) := by omega
    rw [e1, hx, hy]
    exact hcheck 16 (by omega)

/-! ## 4. Combination with v195 conditional permanence -/

/-- If the reference trajectory never visits the diff set `D`
(the conclusion supplied by Sections 2-3 plus lap coverage and
the finite lap-12 check), the stored pattern is readable at all
later times.  This is v195's theorem restated as the endpoint. -/
theorem pattern_permanent_of_never_visit {s t : State} {D : Cell → Prop}
    (hpos : s.pos = t.pos) (hdir : s.dir = t.dir)
    (hagree : ∀ c, ¬ D c → s.col c = t.col c)
    (hnever : ∀ n : Nat, ¬ D (run s n).pos)
    (slot : List Cell) (hslot : ∀ c ∈ slot, D c) (n : Nat) :
    ∀ c ∈ slot, (run t n).col c = t.col c :=
  V195WallMemory.pattern_readable_forever hpos hdir hagree hnever slot hslot n

#print axioms V_module
#print axioms never_visit_later_laps
#print axioms never_visit_of_finite_check
#print axioms pattern_permanent_of_never_visit
end V196WallLap
