/-!
# v69 Track A: forward-corridor exact condition C1' formalization

Self-contained (Lean core only, no Mathlib, no native_decide).
Dynamics convention matches the v68 Python judge (checked numerically
against v68-trackB-geometry.json, finite C): dir 0=N,1=E,2=S,3=W;
white cell: turn right, flip to black; black cell: turn left, flip to
white; then move one step in the new direction.  States are taken
just before reading the current cell.

Theta is the 104-period standard highway template (empty-board steady
highway, phase 0 at step 20000, displacement (-2,-2) per period),
extracted by v69_trackA_gen.py and cross-checked against v68 geometry.
Cai116 etc. are Peiyuan_Cai's published work; this file concerns the
ideal highway geometry and a Lazy lower-bound certificate only.
No minimal / world-first / priority / complete-originality claim.
-/

namespace V69TrackA

abbrev Cell := Int × Int

structure State where
  pos : Cell
  dir : Nat
  col : Cell → Bool

def turnDir (d : Nat) (b : Bool) : Nat := if b then (d + 3) % 4 else (d + 1) % 4

def moveCell (c : Cell) (d : Nat) : Cell :=
  match d % 4 with
  | 0 => (c.1, c.2 + 1)
  | 1 => (c.1 + 1, c.2)
  | 2 => (c.1, c.2 - 1)
  | _ => (c.1 - 1, c.2)

def step (s : State) : State :=
  let nd := turnDir s.dir (s.col s.pos)
  ⟨moveCell s.pos nd, nd,
   fun c => if c = s.pos then !(s.col c) else s.col c⟩

def run (s : State) : Nat → State
  | 0 => s
  | n + 1 => step (run s n)

theorem run_succ (s : State) (n : Nat) : run s (n + 1) = step (run s n) := rfl

/-! ## The Theta table, packed

Entry `i` (phase) occupies bits `[10*i, 10*i+10)` of `packed`:
`dx+4` (4 bits), `dy+6` (3 bits), `dir` (2 bits), `read` (1 bit).
The human-readable table is v69-trackA-theta-table.csv, generated and
decode-checked by v69_trackA_gen.py; the packed form is used because
kernel `decide` on a 104-arm match definition exhausts memory, while
Nat arithmetic is kernel-accelerated. -/

def packed : Nat :=
  4996732347593041577612456120573709933504073448745366265645850971144537037960032730201026121046318819119102182671191830573323436930091786174991696862266388975778572360654073048436480933436328491473157073007185398203659377800872679214593135008832023291175411218550644772562697999075158695157676270116564399713129572

def entBits (i : Nat) : Nat := (packed / 2 ^ (10 * (i % 104))) % 1024

/-- Template position at integer time `j` (104-periodic, displacement
(-2,-2) per period). -/
def posAtZ (j : Int) : Cell :=
  let b := entBits (j % 104).toNat
  ((b % 16 : Int) - 4 - 2 * (j / 104),
   ((b / 16) % 8 : Int) - 6 - 2 * (j / 104))

def dirAtZ (j : Int) : Nat := (entBits (j % 104).toNat / 128) % 4
def readAtZ (j : Int) : Bool := entBits (j % 104).toNat / 512 = 1

/-- Future trajectory cell at step `j` for phase offset `o` and
translation `T`. -/
def cellAt (o : Nat) (T : Cell) (j : Nat) : Cell :=
  (T.1 + (posAtZ (o + j)).1 - (posAtZ o).1,
   T.2 + (posAtZ (o + j)).2 - (posAtZ o).2)

theorem posAtZ_add104 (j : Int) :
    posAtZ (j + 104) = ((posAtZ j).1 - 2, (posAtZ j).2 - 2) := by
  unfold posAtZ
  have h1 : (j + 104) % 104 = j % 104 := by omega
  have h2 : (j + 104) / 104 = j / 104 + 1 := by omega
  rw [h1, h2]
  simp only []
  exact Prod.ext (by omega) (by omega)

theorem dirAtZ_add104 (j : Int) : dirAtZ (j + 104) = dirAtZ j := by
  unfold dirAtZ
  have h1 : (j + 104) % 104 = j % 104 := by omega
  rw [h1]

theorem readAtZ_add104 (j : Int) : readAtZ (j + 104) = readAtZ j := by
  unfold readAtZ
  have h1 : (j + 104) % 104 = j % 104 := by omega
  rw [h1]

theorem posAtZ_add104_mul (j : Int) : ∀ q : Nat,
    posAtZ (j + 104 * q) = ((posAtZ j).1 - 2 * q, (posAtZ j).2 - 2 * q)
  | 0 => by simp
  | q + 1 => by
      have ih := posAtZ_add104_mul j q
      have e : j + 104 * ((q + 1 : Nat) : Int) = (j + 104 * q) + 104 := by
        omega
      rw [e, posAtZ_add104, ih]
      exact Prod.ext (by omega) (by omega)

theorem readAtZ_add104_mul (j : Int) : ∀ q : Nat,
    readAtZ (j + 104 * q) = readAtZ j
  | 0 => by simp
  | q + 1 => by
      have e : j + 104 * ((q + 1 : Nat) : Int) = (j + 104 * q) + 104 := by
        omega
      rw [e, readAtZ_add104, readAtZ_add104_mul j q]

theorem dirAtZ_add104_mul (j : Int) : ∀ q : Nat,
    dirAtZ (j + 104 * q) = dirAtZ j
  | 0 => by simp
  | q + 1 => by
      have e : j + 104 * ((q + 1 : Nat) : Int) = (j + 104 * q) + 104 := by
        omega
      rw [e, dirAtZ_add104, dirAtZ_add104_mul j q]

/-- Shift by any integer multiple of 104: position equality, direction
and read are preserved. -/
theorem posAtZ_eq_shift (a b : Int) (q : Int) :
    posAtZ (a + 104 * q) = posAtZ (b + 104 * q) ↔ posAtZ a = posAtZ b := by
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg q
  · rw [hn, posAtZ_add104_mul, posAtZ_add104_mul]
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [] at h1 h2
      exact Prod.ext (by omega) (by omega)
    · intro h
      rw [h]
  · rw [hn]
    have e1 : a + 104 * (-(n : Int)) + 104 * n = a := by omega
    have e2 : b + 104 * (-(n : Int)) + 104 * n = b := by omega
    constructor
    · intro h
      have h' : posAtZ (a + 104 * (-(n : Int)) + 104 * n) =
          posAtZ (b + 104 * (-(n : Int)) + 104 * n) := by
        rw [posAtZ_add104_mul, posAtZ_add104_mul, h]
      rwa [e1, e2] at h'
    · intro h
      have h' : posAtZ a = posAtZ b := h
      rw [← e1, ← e2, posAtZ_add104_mul, posAtZ_add104_mul] at h'
      have h1 := congrArg Prod.fst h'
      have h2 := congrArg Prod.snd h'
      simp only [] at h1 h2
      exact Prod.ext (by omega) (by omega)

theorem readAtZ_shift (j : Int) (q : Int) :
    readAtZ (j + 104 * q) = readAtZ j := by
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg q
  · rw [hn]; exact readAtZ_add104_mul j n
  · rw [hn]
    have e : j + 104 * (-(n : Int)) + 104 * n = j := by omega
    have h := readAtZ_add104_mul (j + 104 * (-(n : Int))) n
    rw [e] at h
    exact h.symm

theorem dirAtZ_shift (j : Int) (q : Int) :
    dirAtZ (j + 104 * q) = dirAtZ j := by
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg q
  · rw [hn]; exact dirAtZ_add104_mul j n
  · rw [hn]
    have e : j + 104 * (-(n : Int)) + 104 * n = j := by omega
    have h := dirAtZ_add104_mul (j + 104 * (-(n : Int))) n
    rw [e] at h
    exact h.symm

/-! ## Nearest previous visit and the finite table checks -/

/-- `nearestPrev c j n = some k` iff the nearest visit to cell `c`
strictly before time `j`, searching gaps `1..n`, is at gap `k+1`. -/
def nearestPrev (c : Cell) (j : Int) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
      if posAtZ (j - 1) = c then some 0
      else (nearestPrev c (j - 1) n).map (· + 1)

theorem nearestPrev_some_spec : ∀ (n : Nat) (c : Cell) (j : Int) (k : Nat),
    nearestPrev c j n = some k →
    k < n ∧ posAtZ (j - (k + 1)) = c ∧
      ∀ m : Nat, m < k → posAtZ (j - (m + 1)) ≠ c
  | 0, _, _, _, h => by simp [nearestPrev] at h
  | n + 1, c, j, k, h => by
      unfold nearestPrev at h
      by_cases hc : posAtZ (j - 1) = c
      · rw [if_pos hc] at h
        have hk : k = 0 := by injection h with h'; exact h'.symm
        subst hk
        refine ⟨Nat.zero_lt_succ n, ?_, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
        have e : j - ((0 : Nat) + 1 : Int) = j - 1 := by omega
        rw [e]; exact hc
      · rw [if_neg hc] at h
        cases hnp : nearestPrev c (j - 1) n with
        | none => simp [hnp] at h
        | some k' =>
            rw [hnp] at h
            simp only [Option.map_some] at h
            have hk : k = k' + 1 := by injection h with h'; exact h'.symm
            subst hk
            obtain ⟨hkn, hpos, hmin⟩ := nearestPrev_some_spec n c (j - 1) k' hnp
            refine ⟨Nat.succ_lt_succ hkn, ?_, ?_⟩
            · have e : j - (((k' + 1 : Nat) : Int) + 1) =
                  (j - 1) - (k' + 1) := by omega
              rw [e]; exact hpos
            · intro m hm
              cases m with
              | zero =>
                  have e : j - ((0 : Nat) + 1 : Int) = j - 1 := by omega
                  rw [e]; exact hc
              | succ m' =>
                  have e : j - (((m' + 1 : Nat) : Int) + 1) =
                      (j - 1) - (m' + 1) := by omega
                  rw [e]
                  exact hmin m' (by omega)

theorem nearestPrev_none_spec : ∀ (n : Nat) (c : Cell) (j : Int),
    nearestPrev c j n = none →
    ∀ k : Nat, k < n → posAtZ (j - (k + 1)) ≠ c
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, c, j, h, k, hk => by
      unfold nearestPrev at h
      by_cases hc : posAtZ (j - 1) = c
      · rw [if_pos hc] at h; simp at h
      · rw [if_neg hc] at h
        cases hnp : nearestPrev c (j - 1) n with
        | some k' => simp [hnp] at h
        | none =>
            cases k with
            | zero =>
                have e : j - ((0 : Nat) + 1 : Int) = j - 1 := by omega
                rw [e]; exact hc
            | succ k' =>
                have e : j - (((k' + 1 : Nat) : Int) + 1) =
                    (j - 1) - (k' + 1) := by omega
                rw [e]
                exact nearestPrev_none_spec n c (j - 1) hnp k' (by omega)

theorem nearestPrev_shift (q : Int) (c : Cell) : ∀ (n : Nat) (j : Int),
    nearestPrev (c.1 - 2 * q, c.2 - 2 * q) (j + 104 * q) n =
      nearestPrev c j n
  | 0, _ => rfl
  | n + 1, j => by
      unfold nearestPrev
      have hc : (posAtZ (j + 104 * q - 1) = (c.1 - 2 * q, c.2 - 2 * q)) ↔
          posAtZ (j - 1) = c := by
        have e1 : j + 104 * q - 1 = (j - 1) + 104 * q := by omega
        rw [e1]
        obtain ⟨n', hn' | hn'⟩ := Int.eq_nat_or_neg q
        · rw [hn', posAtZ_add104_mul]
          constructor
          · intro h
            have h1 := congrArg Prod.fst h
            have h2 := congrArg Prod.snd h
            simp only [] at h1 h2
            exact Prod.ext (by omega) (by omega)
          · intro h
            rw [h]
        · rw [hn']
          constructor
          · intro h
            have e2 : j - 1 = ((j - 1) + 104 * (-(n' : Int))) + 104 * n' := by
              omega
            have hgoal : posAtZ (j - 1) = c := by
              rw [e2, posAtZ_add104_mul, h]
              exact Prod.ext (by omega) (by omega)
            exact hgoal
          · intro h
            have e2 : j - 1 = ((j - 1) + 104 * (-(n' : Int))) + 104 * n' := by
              omega
            rw [e2, posAtZ_add104_mul] at h
            have h1 := congrArg Prod.fst h
            have h2 := congrArg Prod.snd h
            simp only [] at h1 h2
            exact Prod.ext (by omega) (by omega)
      by_cases h : posAtZ (j - 1) = c
      · rw [if_pos (hc.mpr h), if_pos h]
      · rw [if_neg (fun hh => h (hc.mp hh)), if_neg h]
        have e1 : j + 104 * q - 1 = (j - 1) + 104 * q := by omega
        rw [e1, nearestPrev_shift q c n (j - 1)]

/-- (F1) turn/move consistency on one period. -/
def checkF1 : Bool := (List.range 104).all fun r =>
  let j : Int := r
  let nd := turnDir (dirAtZ j) (readAtZ j)
  decide (moveCell (posAtZ j) nd = posAtZ (j + 1)) &&
    decide (nd = dirAtZ (j + 1))

theorem checkF1_true : checkF1 = true := by decide +kernel

/-- (F3) on the window j in [116,220): no previous visit within 116
implies white read (new cell); otherwise the nearest previous read is
opposite; and there is no nearest previous visit at gap in (116,312]. -/
def checkF3 : Bool := (List.range 104).all fun r =>
  let j : Int := 116 + r
  (match nearestPrev (posAtZ j) j 116 with
   | none => decide (readAtZ j = false)
   | some k => decide (readAtZ j = !(readAtZ (j - (k + 1))))) &&
  (match nearestPrev (posAtZ j) j 312 with
   | none => true
   | some k => decide (k < 116))

set_option maxRecDepth 16384 in
theorem checkF3_true : checkF3 = true := by decide +kernel

/-- (F4) descriptive statistics: 41 distinct cells, 46 black reads,
22 new cells per period, base perp range [-8,2] and proj range [-4,5]
(hence future perp band |perp| <= 10 by differencing), read sequence
has no nontrivial rotation symmetry. -/
def checkF4 : Bool :=
  decide (((List.range 104).filter (fun (r : Nat) =>
    (List.range r).all (fun (s : Nat) =>
      decide (posAtZ (s : Int) ≠ posAtZ (r : Int))))).length = 41) &&
  decide (((List.range 104).filter (fun (r : Nat) => readAtZ (r : Int))).length = 46) &&
  decide (((List.range 104).filter
    (fun (r : Nat) => (nearestPrev (posAtZ (116 + (r : Int))) (116 + (r : Int)) 116).isNone)).length = 22) &&
  (List.range 104).all (fun (o : Nat) =>
    let c := posAtZ (o : Int)
    decide (-8 ≤ c.2 - c.1 ∧ c.2 - c.1 ≤ 2 ∧
      -4 ≤ -c.1 - c.2 ∧ -c.1 - c.2 ≤ 5)) &&
  (List.range 104).all (fun s =>
    decide (s = 0) ||
      !((List.range 104).all (fun r =>
        decide (readAtZ ((s : Int) + r) = readAtZ (r : Int)))))

set_option maxRecDepth 16384 in
theorem checkF4_true : checkF4 = true := by decide +kernel


/-! ## From the finite table to general lemmas -/

theorem posAtZ_shift_components (j q : Int) :
    posAtZ (j + 104 * q) = ((posAtZ j).1 - 2 * q, (posAtZ j).2 - 2 * q) := by
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg q
  · rw [hn, posAtZ_add104_mul]
  · rw [hn]
    have e : j = (j + 104 * (-(n : Int))) + 104 * n := by omega
    have h : posAtZ j =
        ((posAtZ (j + 104 * (-(n : Int)))).1 - 2 * n,
         (posAtZ (j + 104 * (-(n : Int)))).2 - 2 * n) := by
      have h1 : posAtZ j = posAtZ ((j + 104 * (-(n : Int))) + 104 * n) := by
        congr 1 <;> omega
      rw [h1, posAtZ_add104_mul]
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [] at h1 h2
    exact Prod.ext (by omega) (by omega)

theorem moveCell_translate (c : Cell) (dx dy : Int) (d : Nat) :
    moveCell (c.1 + dx, c.2 + dy) d =
      ((moveCell c d).1 + dx, (moveCell c d).2 + dy) := by
  unfold moveCell
  have h : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;>
    exact Prod.ext (by simp only [] <;> omega) (by simp only [] <;> omega)

/-- (F1) for all integer times. -/
theorem f1_general (j : Int) :
    moveCell (posAtZ j) (turnDir (dirAtZ j) (readAtZ j)) = posAtZ (j + 1) ∧
    turnDir (dirAtZ j) (readAtZ j) = dirAtZ (j + 1) := by
  have hr : (j % 104).toNat < 104 := by
    have h1 : 0 ≤ j % 104 := by omega
    have h2 : j % 104 < 104 := by omega
    omega
  have hcheck := List.all_eq_true.mp checkF1_true (j % 104).toNat
    (List.mem_range.mpr hr)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨hmove, hdir⟩ := hcheck
  have e_j : j = (j % 104) + 104 * (j / 104) := by omega
  have e_r : ((j % 104).toNat : Int) = j % 104 := by omega
  have hpos : posAtZ j =
      ((posAtZ ((j % 104).toNat : Int)).1 - 2 * (j / 104),
       (posAtZ ((j % 104).toNat : Int)).2 - 2 * (j / 104)) := by
    have h1 : posAtZ j =
        posAtZ (((j % 104).toNat : Int) + 104 * (j / 104)) := by
      congr 1 <;> omega
    rw [h1]
    exact posAtZ_shift_components _ _
  have hpos1 : posAtZ (j + 1) =
      ((posAtZ (((j % 104).toNat : Int) + 1)).1 - 2 * (j / 104),
       (posAtZ (((j % 104).toNat : Int) + 1)).2 - 2 * (j / 104)) := by
    have e : j + 1 = (((j % 104).toNat : Int) + 1) + 104 * (j / 104) := by
      omega
    have h1 : posAtZ (j + 1) =
        posAtZ ((((j % 104).toNat : Int) + 1) + 104 * (j / 104)) := by
      congr 1 <;> omega
    rw [h1]
    exact posAtZ_shift_components _ _
  have hdirj : dirAtZ j = dirAtZ ((j % 104).toNat : Int) := by
    have h1 : dirAtZ j =
        dirAtZ (((j % 104).toNat : Int) + 104 * (j / 104)) := by
      congr 1 <;> omega
    rw [h1]
    exact dirAtZ_shift _ _
  have hreadj : readAtZ j = readAtZ ((j % 104).toNat : Int) := by
    have h1 : readAtZ j =
        readAtZ (((j % 104).toNat : Int) + 104 * (j / 104)) := by
      congr 1 <;> omega
    rw [h1]
    exact readAtZ_shift _ _
  have hdirj1 : dirAtZ (j + 1) = dirAtZ (((j % 104).toNat : Int) + 1) := by
    have e : j + 1 = (((j % 104).toNat : Int) + 1) + 104 * (j / 104) := by
      omega
    have h1 : dirAtZ (j + 1) =
        dirAtZ ((((j % 104).toNat : Int) + 1) + 104 * (j / 104)) := by
      congr 1 <;> omega
    rw [h1]
    exact dirAtZ_shift _ _
  constructor
  · rw [hpos, hdirj, hreadj, hpos1]
    have hmv := moveCell_translate (posAtZ ((j % 104).toNat : Int))
      (-2 * (j / 104)) (-2 * (j / 104))
      (turnDir (dirAtZ ((j % 104).toNat : Int))
        (readAtZ ((j % 104).toNat : Int)))
    rw [show ((posAtZ ((j % 104).toNat : Int)).1 - 2 * (j / 104),
        (posAtZ ((j % 104).toNat : Int)).2 - 2 * (j / 104)) =
        ((posAtZ ((j % 104).toNat : Int)).1 + -2 * (j / 104),
         (posAtZ ((j % 104).toNat : Int)).2 + -2 * (j / 104)) from
        Prod.ext (by omega) (by omega)]
    rw [hmv, hmove]
    exact Prod.ext (by omega) (by omega)
  · rw [hdirj, hreadj, hdirj1]; exact hdir

/-- Window extraction from checkF3: j in [116,220). -/
theorem f3_window (r : Nat) (hr : r < 104) :
    (nearestPrev (posAtZ (116 + r)) (116 + r) 116 = none →
      readAtZ (116 + r) = false) ∧
    (∀ k : Nat, nearestPrev (posAtZ (116 + r)) (116 + r) 116 = some k →
      readAtZ (116 + r) = !(readAtZ (116 + r - (k + 1)))) ∧
    (∀ k : Nat, nearestPrev (posAtZ (116 + r)) (116 + r) 312 = some k →
      k < 116) := by
  have hcheck := List.all_eq_true.mp checkF3_true r (List.mem_range.mpr hr)
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨h116, h312⟩ := hcheck
  refine ⟨fun h => ?_, fun k h => ?_, fun k h => ?_⟩
  · rw [h] at h116
    exact of_decide_eq_true h116
  · rw [h] at h116
    exact of_decide_eq_true h116
  · rw [h] at h312
    exact of_decide_eq_true h312

/-- Reduce an arbitrary time to the window [116,220) by a 104-shift. -/
theorem window_reduce (j : Int) :
    ∃ q : Int, ∃ r : Nat, r < 104 ∧ j = (116 + r) + 104 * q := by
  refine ⟨(j - 116) / 104, ((j - 116) % 104).toNat, by omega, by omega⟩

/-- Transfer of nearestPrev/read under the window reduction. -/
theorem nearestPrev_window (j : Int) (n : Nat) :
    ∃ q : Int, ∃ r : Nat, r < 104 ∧ j = (116 + r) + 104 * q ∧
      nearestPrev (posAtZ j) j n =
        nearestPrev (posAtZ (116 + r)) (116 + r) n ∧
      readAtZ j = readAtZ (116 + r) ∧
      ∀ k : Nat, readAtZ (j - (k + 1)) = readAtZ (116 + r - (k + 1)) := by
  obtain ⟨q, r, hr, hj⟩ := window_reduce j
  refine ⟨q, r, hr, hj, ?_, ?_, fun k => ?_⟩
  · have h := nearestPrev_shift q (posAtZ (116 + r)) n (116 + r)
    have hcell : posAtZ j =
        ((posAtZ (116 + r)).1 - 2 * q, (posAtZ (116 + r)).2 - 2 * q) := by
      have h1 : posAtZ j = posAtZ ((116 + r) + 104 * q) := by
        congr 1 <;> omega
      rw [h1]
      exact posAtZ_shift_components _ _
    rw [hcell, hj]
    exact h
  · have h1 : readAtZ j = readAtZ ((116 + r) + 104 * q) := by
      congr 1 <;> omega
    rw [h1]
    exact readAtZ_shift _ _
  · have h1 : readAtZ (j - (k + 1)) =
        readAtZ ((116 + r - (k + 1)) + 104 * q) := by
      congr 1 <;> omega
    rw [h1]
    exact readAtZ_shift _ _

/-- (F2) black read implies a previous visit within 116 steps. -/
theorem black_gap (j : Int) (hj : readAtZ j = true) :
    ∃ k : Nat, k < 116 ∧ posAtZ (j - (k + 1)) = posAtZ j := by
  obtain ⟨q, r, hr, hj', hnp, hread, -⟩ := nearestPrev_window j 116
  obtain ⟨hwin, -, -⟩ := f3_window r hr
  cases h : nearestPrev (posAtZ (116 + r)) (116 + r) 116 with
  | none =>
      rw [hread, hwin h] at hj
      simp at hj
  | some k =>
      obtain ⟨hk, hpos, -⟩ := nearestPrev_some_spec 116 _ _ k h
      refine ⟨k, hk, ?_⟩
      have e : j - (k + 1) = (116 + r - (k + 1)) + 104 * q := by omega
      have hcell : posAtZ j =
          ((posAtZ (116 + r)).1 - 2 * q, (posAtZ (116 + r)).2 - 2 * q) := by
        have h1 : posAtZ j = posAtZ ((116 + r) + 104 * q) := by
          congr 1 <;> omega
        rw [h1]
        exact posAtZ_shift_components _ _
      rw [e, posAtZ_shift_components, hpos, hcell]


/-- Base proj range, for the gap bound. -/
def checkProj : Bool := (List.range 104).all fun (r : Nat) =>
  let c := posAtZ (r : Int)
  decide (-4 ≤ -c.1 - c.2 ∧ -c.1 - c.2 ≤ 5)

theorem checkProj_true : checkProj = true := by decide +kernel

theorem proj_bounds (t : Int) :
    4 * (t / 104) - 4 ≤ -(posAtZ t).1 - (posAtZ t).2 ∧
    -(posAtZ t).1 - (posAtZ t).2 ≤ 4 * (t / 104) + 5 := by
  have hr : (t % 104).toNat < 104 := by omega
  have hcheck := List.all_eq_true.mp checkProj_true (t % 104).toNat
    (List.mem_range.mpr hr)
  simp only [decide_eq_true_eq] at hcheck
  have hpos : posAtZ t =
      ((posAtZ ((t % 104).toNat : Int)).1 - 2 * (t / 104),
       (posAtZ ((t % 104).toNat : Int)).2 - 2 * (t / 104)) := by
    have h1 : posAtZ t =
        posAtZ (((t % 104).toNat : Int) + 104 * (t / 104)) := by
      congr 1 <;> omega
    rw [h1]
    exact posAtZ_shift_components _ _
  rw [hpos]
  simp only []
  omega

theorem nearestPrev_eq_of_gap : ∀ (n : Nat) (c : Cell) (j : Int) (k : Nat),
    k < n → posAtZ (j - (k + 1)) = c →
    (∀ m : Nat, m < k → posAtZ (j - (m + 1)) ≠ c) →
    nearestPrev c j n = some k
  | 0, _, _, k, hk, _, _ => absurd hk (Nat.not_lt_zero k)
  | n + 1, c, j, k, hk, hpos, hmin => by
      unfold nearestPrev
      cases k with
      | zero =>
          have e : j - ((0 : Nat) + 1 : Int) = j - 1 := by omega
          rw [e] at hpos
          rw [if_pos hpos]
      | succ k' =>
          have hc : posAtZ (j - 1) ≠ c := by
            have h := hmin 0 (Nat.zero_lt_succ k')
            have e : j - ((0 : Nat) + 1 : Int) = j - 1 := by omega
            rwa [e] at h
          rw [if_neg hc]
          have ih := nearestPrev_eq_of_gap n c (j - 1) k' (by omega)
            (by
              have e : (j - 1) - (k' + 1) =
                  j - (((k' + 1 : Nat) : Int) + 1) := by omega
              rw [e]; exact hpos)
            (fun m hm => by
              have e : (j - 1) - (m + 1) =
                  j - (((m + 1 : Nat) : Int) + 1) := by omega
              rw [e]
              exact hmin (m + 1) (by omega))
          rw [ih]
          rfl

/-- (F3) successive visits to the same cell read opposite colours. -/
theorem alternation (i j : Int) (hij : i < j)
    (hcell : posAtZ i = posAtZ j)
    (hsucc : ∀ m : Int, i < m → m < j → posAtZ m ≠ posAtZ j) :
    readAtZ j = !(readAtZ i) := by
  have hgap : j - i ≤ 312 := by
    by_cases hg : j - i ≤ 312
    · exact hg
    · exfalso
      obtain ⟨hlo_i, hhi_i⟩ := proj_bounds i
      obtain ⟨hlo_j, hhi_j⟩ := proj_bounds j
      have hproj : -(posAtZ i).1 - (posAtZ i).2 =
          -(posAtZ j).1 - (posAtZ j).2 := by rw [hcell]
      omega
  obtain ⟨gN, hgN⟩ : ∃ g : Nat, g = (j - i).toNat := ⟨_, rfl⟩
  have hgN1 : 1 ≤ gN := by omega
  have hgN312 : gN ≤ 312 := by omega
  have hgNi : (gN : Int) = j - i := by omega
  obtain ⟨q, r, hr, hj, hnp, hread, hreadk⟩ := nearestPrev_window j 312
  obtain ⟨-, hf3some, hf3gap⟩ := f3_window r hr
  have hEq : posAtZ (116 + r - gN) = posAtZ (116 + r) := by
    have h1 : posAtZ ((116 + r - gN) + 104 * q) =
        posAtZ ((116 + r) + 104 * q) := by
      have e1 : (116 + (r : Int) - gN) + 104 * q = i := by omega
      have e2 : (116 + (r : Int)) + 104 * q = j := by omega
      rw [e1, e2]
      exact hcell
    exact (posAtZ_eq_shift _ _ q).mp h1
  cases h : nearestPrev (posAtZ (116 + r)) (116 + r) 312 with
  | none =>
      exfalso
      have hne := nearestPrev_none_spec 312 _ _ h (gN - 1) (by omega)
      have e : (116 + (r : Int)) - ((gN - 1 : Nat) + 1 : Int) =
          116 + r - gN := by omega
      rw [e] at hne
      exact hne hEq
  | some k =>
      have hk116 : k < 116 := hf3gap k h
      obtain ⟨-, hpos, hmin⟩ := nearestPrev_some_spec 312 _ _ k h
      have hkg : k + 1 = gN := by
        by_cases hlt : k + 1 < gN
        · exfalso
          have hm : posAtZ (j - (k + 1)) = posAtZ j := by
            have e1 : j - ((k : Int) + 1) =
                (116 + r - (k + 1)) + 104 * q := by omega
            have e2 : j = (116 + (r : Int)) + 104 * q := by omega
            rw [e1, e2, posAtZ_shift_components, posAtZ_shift_components,
              hpos]
          exact hsucc (j - (k + 1)) (by omega) (by omega) hm
        · by_cases hgt : gN < k + 1
          · exfalso
            have hne := hmin (gN - 1) (by omega)
            have e : (116 + (r : Int)) - ((gN - 1 : Nat) + 1 : Int) =
                116 + r - gN := by omega
            rw [e] at hne
            exact hne hEq
          · omega
      have hnp116 : nearestPrev (posAtZ (116 + r)) (116 + r) 116 = some k :=
        nearestPrev_eq_of_gap 116 _ _ k hk116 hpos hmin
      have hreadwin := hf3some k hnp116
      have hi : readAtZ i = readAtZ (116 + r - (k + 1)) := by
        have h := hreadk (gN - 1)
        have e1 : j - ((gN - 1 : Nat) + 1 : Int) = i := by omega
        have e2 : (116 + (r : Int)) - ((gN - 1 : Nat) + 1 : Int) =
            116 + r - (k + 1) := by omega
        rwa [e1, e2] at h
      rw [hread, hi]
      exact hreadwin


/-! ## C1' : exact forward condition implies permanent highway -/

theorem exists_minimal (p : Nat → Prop) (h : ∃ j, p j) :
    ∃ j, p j ∧ ∀ i : Nat, i < j → ¬ p i := by
  obtain ⟨j, hj⟩ := h
  induction j using Nat.strongRecOn with
  | ind j ih =>
      by_cases hmin : ∀ i : Nat, i < j → ¬ p i
      · exact ⟨j, hj, hmin⟩
      · have hex : ∃ i, i < j ∧ p i := by
          apply Classical.byContradiction
          intro hcon
          apply hmin
          intro i hij hpi
          exact hcon ⟨i, hij, hpi⟩
        obtain ⟨i, hij, hi⟩ := hex
        exact ih i hij hi

theorem exists_greatest_le (p : Nat → Prop) :
    ∀ (j : Nat), (∃ i, i ≤ j ∧ p i) →
      ∃ i, i ≤ j ∧ p i ∧ ∀ m : Nat, m ≤ j → p m → m ≤ i
  | 0, h => by
      obtain ⟨i, hi, hpi⟩ := h
      have : i = 0 := by omega
      subst this
      exact ⟨0, Nat.le_refl 0, hpi, fun m hm _ => hm⟩
  | j + 1, h => by
      by_cases hp : p (j + 1)
      · exact ⟨j + 1, Nat.le_refl _, hp, fun m hm _ => hm⟩
      · obtain ⟨i, hi, hpi⟩ := h
        have hij : i ≤ j := by
          by_cases hc : i ≤ j
          · exact hc
          · exfalso
            have : i = j + 1 := by omega
            subst this
            exact hp hpi
        obtain ⟨i', hi'j, hpi', hmax⟩ :=
          exists_greatest_le p j ⟨i, hij, hpi⟩
        refine ⟨i', by omega, hpi', fun m hm hpm => ?_⟩
        by_cases hmj : m ≤ j
        · exact hmax m hmj hpm
        · have : m = j + 1 := by omega
          subst this
          exact absurd hpm hp

theorem step_pos (s : State) :
    (step s).pos = moveCell s.pos (turnDir s.dir (s.col s.pos)) := rfl

theorem step_dir (s : State) :
    (step s).dir = turnDir s.dir (s.col s.pos) := rfl

theorem step_col (s : State) (c : Cell) :
    (step s).col c = if c = s.pos then !(s.col c) else s.col c := rfl

theorem cellAt_eq_iff (o : Nat) (T : Cell) (a b : Nat) :
    cellAt o T a = cellAt o T b ↔
      posAtZ ((o : Int) + a) = posAtZ ((o : Int) + b) := by
  unfold cellAt
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [] at h1 h2
    exact Prod.ext (by omega) (by omega)
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [] at h1 h2
    exact Prod.ext (by omega) (by omega)

theorem cellAt_succ_move (o : Nat) (T : Cell) (j : Nat) :
    moveCell (cellAt o T j)
        (turnDir (dirAtZ ((o : Int) + j)) (readAtZ ((o : Int) + j))) =
      cellAt o T (j + 1) := by
  have hmove := (f1_general ((o : Int) + j)).1
  have hcell : cellAt o T j =
      ((posAtZ ((o : Int) + j)).1 + (T.1 - (posAtZ (o : Int)).1),
       (posAtZ ((o : Int) + j)).2 + (T.2 - (posAtZ (o : Int)).2)) := by
    unfold cellAt
    exact Prod.ext (by simp only []; omega) (by simp only []; omega)
  have hcell1 : cellAt o T (j + 1) =
      ((posAtZ ((o : Int) + j + 1)).1 + (T.1 - (posAtZ (o : Int)).1),
       (posAtZ ((o : Int) + j + 1)).2 + (T.2 - (posAtZ (o : Int)).2)) := by
    unfold cellAt
    have e : (o : Int) + ((j + 1 : Nat) : Int) = (o : Int) + j + 1 := by omega
    rw [e]
    exact Prod.ext (by simp only []; omega) (by simp only []; omega)
  rw [hcell, moveCell_translate, hmove, hcell1]

theorem color_unchanged (s : State) (c : Cell) :
    ∀ (a n : Nat), (∀ i : Nat, i < n → (run s (a + i)).pos ≠ c) →
      (run s (a + n)).col c = (run s a).col c
  | a, 0, _ => by simp
  | a, n + 1, h => by
      have e : a + (n + 1) = (a + n) + 1 := by omega
      have hpos : (run s (a + n)).pos ≠ c := h n (by omega)
      have ih := color_unchanged s c a n (fun i hi => h i (by omega))
      rw [e, run_succ, step_col, if_neg (fun hc => hpos hc.symm)]
      exact ih

/-- Reference colouring: first-visit reads prescribed by Theta. -/
noncomputable def refCol (o : Nat) (T : Cell) (c : Cell) : Bool :=
  @dite Bool (∃ j, cellAt o T j = c) (Classical.propDecidable _)
    (fun h => readAtZ ((o : Int) +
      Classical.choose (exists_minimal (fun j => cellAt o T j = c) h)))
    (fun _ => false)

theorem refCol_spec (o : Nat) (T : Cell) (j : Nat)
    (hfirst : ∀ i : Nat, i < j → cellAt o T i ≠ cellAt o T j) :
    refCol o T (cellAt o T j) = readAtZ ((o : Int) + j) := by
  unfold refCol
  rw [dif_pos ⟨j, rfl⟩]
  obtain ⟨hcell, hmin⟩ :=
    Classical.choose_spec (exists_minimal
      (fun j' => cellAt o T j' = cellAt o T j) ⟨j, rfl⟩)
  have hchoose :
      Classical.choose (exists_minimal
        (fun j' => cellAt o T j' = cellAt o T j) ⟨j, rfl⟩) = j := by
    by_cases hc : Classical.choose (exists_minimal
        (fun j' => cellAt o T j' = cellAt o T j) ⟨j, rfl⟩) = j
    · exact hc
    · exfalso
      by_cases hlt : Classical.choose (exists_minimal
          (fun j' => cellAt o T j' = cellAt o T j) ⟨j, rfl⟩) < j
      · exact hfirst _ hlt hcell
      · have hgt : j < Classical.choose (exists_minimal
            (fun j' => cellAt o T j' = cellAt o T j) ⟨j, rfl⟩) := by omega
        exact hmin j hgt rfl
  rw [hchoose]


noncomputable def refState (o : Nat) (T : Cell) : State :=
  ⟨cellAt o T 0, dirAtZ (o : Int), refCol o T⟩

/-- The reference trajectory follows Theta forever. -/
theorem ref_follows_aux (o : Nat) (T : Cell) :
    ∀ (j i : Nat), i ≤ j →
      (run (refState o T) i).pos = cellAt o T i ∧
      (run (refState o T) i).dir = dirAtZ ((o : Int) + i) ∧
      (run (refState o T) i).col (cellAt o T i) =
        readAtZ ((o : Int) + i)
  | 0, i, hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨rfl, ?_, ?_⟩
      · congr 1 <;> omega
      · have h := refCol_spec o T 0 (fun i hi => absurd hi (Nat.not_lt_zero i))
        show refCol o T (cellAt o T 0) = readAtZ ((o : Int) + 0)
        exact h
  | j + 1, i, hi => by
      by_cases hij : i ≤ j
      · exact ref_follows_aux o T j i hij
      · have hi1 : i = j + 1 := by omega
        subst hi1
        have ihj := ref_follows_aux o T j j (Nat.le_refl j)
        obtain ⟨hposj, hdirj, hcolj⟩ := ihj
        have ecast : (o : Int) + ((j + 1 : Nat) : Int) =
            (o : Int) + j + 1 := by omega
        have hstep_pos : (run (refState o T) (j + 1)).pos =
            cellAt o T (j + 1) := by
          rw [run_succ, step_pos, hposj, hdirj]
          have hcolpos : (run (refState o T) j).col (cellAt o T j) =
              readAtZ ((o : Int) + j) := hcolj
          rw [hcolpos]
          exact cellAt_succ_move o T j
        have hstep_dir : (run (refState o T) (j + 1)).dir =
            dirAtZ ((o : Int) + (j + 1 : Nat)) := by
          rw [run_succ, step_dir, hposj, hdirj, hcolj, ecast]
          exact (f1_general ((o : Int) + j)).2
        refine ⟨hstep_pos, hstep_dir, ?_⟩
        by_cases hfirst : ∀ i : Nat, i ≤ j →
            cellAt o T i ≠ cellAt o T (j + 1)
        · have hunch := color_unchanged (refState o T) (cellAt o T (j + 1))
            0 (j + 1) (fun t ht => by
              have iht := ref_follows_aux o T j t (by omega)
              rw [Nat.zero_add, iht.1]
              exact hfirst t (by omega))
          rw [Nat.zero_add] at hunch
          rw [hunch]
          show refCol o T (cellAt o T (j + 1)) =
            readAtZ ((o : Int) + (j + 1 : Nat))
          exact refCol_spec o T (j + 1) (fun i hi => hfirst i (by omega))
        · have hex : ∃ i, i ≤ j ∧ cellAt o T i = cellAt o T (j + 1) := by
            apply Classical.byContradiction
            intro hcon
            apply hfirst
            intro i hij hcell
            exact hcon ⟨i, hij, hcell⟩
          obtain ⟨i0, hi0j, hcelli0, hmax⟩ :=
            exists_greatest_le (fun i => cellAt o T i = cellAt o T (j + 1))
              j hex
          obtain ⟨hposi0, -, hcoli0⟩ :=
            ref_follows_aux o T j i0 hi0j
          have hcol1 : (run (refState o T) (i0 + 1)).col
                (cellAt o T (j + 1)) = !(readAtZ ((o : Int) + i0)) := by
            rw [run_succ, step_col,
              if_pos (by rw [hposi0]; exact hcelli0.symm)]
            rw [← hcelli0]
            exact congrArg Bool.not hcoli0
          have hunch := color_unchanged (refState o T) (cellAt o T (j + 1))
            (i0 + 1) (j - i0) (fun t ht => by
              have hm : i0 + 1 + t ≤ j := by omega
              have ihm := ref_follows_aux o T j (i0 + 1 + t) hm
              rw [ihm.1]
              intro hcell
              have hle := hmax (i0 + 1 + t) hm hcell
              omega)
          have eidx : i0 + 1 + (j - i0) = j + 1 := by omega
          rw [eidx] at hunch
          have halt : readAtZ ((o : Int) + (j + 1 : Nat)) =
              !(readAtZ ((o : Int) + i0)) := by
            apply alternation ((o : Int) + i0)
              ((o : Int) + (j + 1 : Nat)) (by omega)
            · exact (cellAt_eq_iff o T i0 (j + 1)).mp hcelli0
            · intro m hm1 hm2
              obtain ⟨m', hm'⟩ : ∃ m' : Nat, m = (o : Int) + m' :=
                ⟨(m - o).toNat, by omega⟩
              have hm'j : m' ≤ j := by omega
              have hm'i0 : i0 < m' := by omega
              rw [hm']
              intro hpos
              have hcell : cellAt o T m' = cellAt o T (j + 1) :=
                (cellAt_eq_iff o T m' (j + 1)).mpr hpos
              have hle := hmax m' hm'j hcell
              omega
          rw [hunch, hcol1]
          exact halt.symm

theorem ref_follows (o : Nat) (T : Cell) (j : Nat) :
    (run (refState o T) j).pos = cellAt o T j ∧
    (run (refState o T) j).dir = dirAtZ ((o : Int) + j) ∧
    (run (refState o T) j).col (cellAt o T j) =
      readAtZ ((o : Int) + j) :=
  ref_follows_aux o T j j (Nat.le_refl j)

/-- C1': pose alignment + first-visit colour agreement (b') implies
the trajectory follows Theta forever (uninterrupted highway). -/
theorem c1_prime (o : Nat) (T : Cell) (s0 : State)
    (hpos : s0.pos = cellAt o T 0)
    (hdir : s0.dir = dirAtZ (o : Int))
    (hb : ∀ j : Nat, (∀ i : Nat, i < j → cellAt o T i ≠ cellAt o T j) →
      s0.col (cellAt o T j) = readAtZ ((o : Int) + j)) :
    ∀ j : Nat, (run s0 j).pos = cellAt o T j ∧
      (run s0 j).dir = dirAtZ ((o : Int) + j) ∧
      (run s0 j).col (cellAt o T j) = readAtZ ((o : Int) + j) := by
  have inv : ∀ j : Nat,
      ((run s0 j).pos = cellAt o T j ∧
        (run s0 j).dir = dirAtZ ((o : Int) + j) ∧
        (run s0 j).col (cellAt o T j) = readAtZ ((o : Int) + j)) ∧
      ∀ c : Cell, (∃ t : Nat, cellAt o T t = c) →
        (run s0 j).col c = (run (refState o T) j).col c := by
    intro j
    induction j with
    | zero =>
        refine ⟨⟨hpos, by congr 1 <;> omega, ?_⟩, ?_⟩
        · have h := hb 0 (fun i hi => absurd hi (Nat.not_lt_zero i))
          exact h
        · intro c hc
          obtain ⟨t0, ht0, ht0min⟩ :=
            exists_minimal (fun t => cellAt o T t = c) hc
          have h1 : s0.col c = readAtZ ((o : Int) + t0) := by
            rw [← ht0]
            exact hb t0 (fun i hi hcell =>
              ht0min i hi (hcell.trans ht0))
          have h2 : refCol o T c = readAtZ ((o : Int) + t0) := by
            rw [← ht0]
            exact refCol_spec o T t0 (fun i hi hcell =>
              ht0min i hi (hcell.trans ht0))
          show s0.col c = refCol o T c
          rw [h1, h2]
    | succ j ih =>
        obtain ⟨⟨hposj, hdirj, hcolj⟩, hagree⟩ := ih
        obtain ⟨hrpos, hrdir, hrcol⟩ := ref_follows o T (j + 1)
        have hagree' : ∀ c : Cell, (∃ t : Nat, cellAt o T t = c) →
            (run s0 (j + 1)).col c =
              (run (refState o T) (j + 1)).col c := by
          intro c hc
          rw [run_succ, run_succ, step_col, step_col, hposj,
            (ref_follows o T j).1]
          by_cases hcj : c = cellAt o T j
          · rw [if_pos hcj, if_pos hcj, hagree c hc]
          · rw [if_neg hcj, if_neg hcj, hagree c hc]
        refine ⟨⟨?_, ?_, ?_⟩, hagree'⟩
        · rw [run_succ, step_pos, hposj, hdirj, hcolj]
          exact cellAt_succ_move o T j
        · rw [run_succ, step_dir, hposj, hdirj, hcolj]
          have ecast : (o : Int) + ((j + 1 : Nat) : Int) =
              (o : Int) + j + 1 := by omega
          rw [ecast]
          exact (f1_general ((o : Int) + j)).2
        · rw [hagree' _ ⟨j + 1, rfl⟩]
          exact hrcol
  intro j
  exact (inv j).1

/-- Finite-check form: (H116) direct first-visit check up to step 116
plus (Htube) no extra black cell in the future tube implies (b'),
hence permanent Theta following. -/
theorem c1_finite (o : Nat) (T : Cell) (s0 : State)
    (hpos : s0.pos = cellAt o T 0)
    (hdir : s0.dir = dirAtZ (o : Int))
    (h116 : ∀ j : Nat, j ≤ 116 →
      (∀ i : Nat, i < j → cellAt o T i ≠ cellAt o T j) →
      s0.col (cellAt o T j) = readAtZ ((o : Int) + j))
    (htube : ∀ c : Cell, s0.col c = true →
      (∃ t : Nat, cellAt o T t = c) →
      ∃ j : Nat, j ≤ 116 ∧ cellAt o T j = c) :
    ∀ j : Nat, (run s0 j).pos = cellAt o T j ∧
      (run s0 j).dir = dirAtZ ((o : Int) + j) ∧
      (run s0 j).col (cellAt o T j) = readAtZ ((o : Int) + j) := by
  apply c1_prime o T s0 hpos hdir
  intro j hfirst
  by_cases hj : j ≤ 116
  · exact h116 j hj hfirst
  · have hread : readAtZ ((o : Int) + j) = false := by
      cases hr : readAtZ ((o : Int) + j) with
      | false => rfl
      | true =>
          exfalso
          obtain ⟨k, hk, hposk⟩ := black_gap ((o : Int) + j) hr
          have hcell : cellAt o T (j - (k + 1)) = cellAt o T j := by
            apply (cellAt_eq_iff o T (j - (k + 1)) j).mpr
            have e : (o : Int) + ((j - (k + 1) : Nat) : Int) =
                ((o : Int) + j) - (k + 1) := by omega
            rw [e]
            exact hposk
          exact hfirst (j - (k + 1)) (by omega) hcell
    have hcol : s0.col (cellAt o T j) = false := by
      cases hc : s0.col (cellAt o T j) with
      | false => rfl
      | true =>
          exfalso
          obtain ⟨j', hj'116, hj'cell⟩ :=
            htube _ hc ⟨j, rfl⟩
          exact hfirst j' (by omega) hj'cell
    rw [hcol, hread]


/-! ## Certificate checker (canonical frame) and its soundness -/

def firstVisitBool (o : Nat) (T : Cell) (j : Nat) : Bool :=
  (List.range j).all fun i => decide (cellAt o T i ≠ cellAt o T j)

/-- Tube membership: `c` differs from some phase cell `cellAt o T i`
(i < 104) by a nonpositive even diagonal shift `(-2q,-2q)`, q >= 0. -/
def tubeBool (o : Nat) (T : Cell) (c : Cell) : Bool :=
  (List.range 104).any fun i =>
    let d1 := c.1 - (cellAt o T i).1
    let d2 := c.2 - (cellAt o T i).2
    decide (d1 = d2 ∧ d1 ≤ 0 ∧ d1 % 2 = 0)

def certCheck (o : Nat) (T : Cell) (blackList : List Cell) : Bool :=
  ((List.range 117).all fun j =>
    !firstVisitBool o T j ||
      decide ((cellAt o T j ∈ blackList) ↔
        readAtZ ((o : Int) + j) = true)) &&
  (blackList.all fun b =>
    !tubeBool o T b ||
      (List.range 117).any fun j => decide (cellAt o T j = b))

theorem tubeBool_of_future (o : Nat) (T : Cell) (t : Nat) :
    tubeBool o T (cellAt o T t) = true := by
  unfold tubeBool
  rw [List.any_eq_true]
  refine ⟨t % 104, List.mem_range.mpr (by omega), ?_⟩
  have hcell : cellAt o T t =
      ((cellAt o T (t % 104)).1 - 2 * (t / 104 : Nat),
       (cellAt o T (t % 104)).2 - 2 * (t / 104 : Nat)) := by
    unfold cellAt
    have hpos : posAtZ ((o : Int) + t) =
        ((posAtZ ((o : Int) + (t % 104 : Nat))).1 - 2 * (t / 104 : Nat),
         (posAtZ ((o : Int) + (t % 104 : Nat))).2 - 2 * (t / 104 : Nat)) := by
      have h1 : posAtZ ((o : Int) + t) =
          posAtZ (((o : Int) + (t % 104 : Nat)) + 104 * (t / 104 : Nat)) := by
        congr 1 <;> omega
      rw [h1, posAtZ_shift_components]
    rw [hpos]
    exact Prod.ext (by simp only []; omega) (by simp only []; omega)
  rw [hcell]
  simp only []
  apply decide_eq_true_eq.mpr
  constructor
  · omega
  · constructor <;> omega

/-- Certificate soundness: a passing `certCheck` (with a complete
black list) implies permanent Theta following. -/
theorem cert_sound (o : Nat) (T : Cell) (s0 : State)
    (blackList : List Cell)
    (hpos : s0.pos = cellAt o T 0)
    (hdir : s0.dir = dirAtZ (o : Int))
    (hblack : ∀ c : Cell, s0.col c = true ↔ c ∈ blackList)
    (hcert : certCheck o T blackList = true) :
    ∀ j : Nat, (run s0 j).pos = cellAt o T j ∧
      (run s0 j).dir = dirAtZ ((o : Int) + j) ∧
      (run s0 j).col (cellAt o T j) = readAtZ ((o : Int) + j) := by
  unfold certCheck at hcert
  rw [Bool.and_eq_true] at hcert
  obtain ⟨hcert116, hcerttube⟩ := hcert
  apply c1_finite o T s0 hpos hdir
  · intro j hj hfirst
    have hfv : firstVisitBool o T j = true := by
      unfold firstVisitBool
      rw [List.all_eq_true]
      intro i hi
      rw [List.mem_range] at hi
      exact decide_eq_true_eq.mpr (hfirst i hi)
    have hcheck := List.all_eq_true.mp hcert116 j
      (List.mem_range.mpr (by omega))
    rw [hfv] at hcheck
    simp only [Bool.not_true, Bool.false_or] at hcheck
    have hiff := of_decide_eq_true hcheck
    cases hcol : s0.col (cellAt o T j) with
    | true =>
        have hmem : cellAt o T j ∈ blackList := (hblack _).mp hcol
        have hread := hiff.mp hmem
        rw [hread]
    | false =>
        have hread : readAtZ ((o : Int) + j) = false := by
          cases hr : readAtZ ((o : Int) + j) with
          | false => rfl
          | true =>
              exfalso
              have hmem : cellAt o T j ∈ blackList := hiff.mpr hr
              have hcol' := (hblack _).mpr hmem
              rw [hcol] at hcol'
              simp at hcol'
        rw [hread]
  · intro c hcol hfuture
    have hmem : c ∈ blackList := (hblack c).mp hcol
    have hcheck := List.all_eq_true.mp hcerttube c hmem
    obtain ⟨t, ht⟩ := hfuture
    have htube : tubeBool o T c = true := by
      rw [← ht]
      exact tubeBool_of_future o T t
    rw [htube] at hcheck
    simp only [Bool.not_true, Bool.false_or] at hcheck
    rw [List.any_eq_true] at hcheck
    obtain ⟨j, hjrange, hjcell⟩ := hcheck
    rw [List.mem_range] at hjrange
    exact ⟨j, by omega, of_decide_eq_true hjcell⟩

/-! ## Rotation equivariance (4 rotations) -/

def rot1 (c : Cell) : Cell := (-c.2, c.1)

def rotN : Nat → Cell → Cell
  | 0, c => c
  | k + 1, c => rot1 (rotN k c)

theorem rotN_add : ∀ (a b : Nat) (c : Cell),
    rotN (a + b) c = rotN a (rotN b c)
  | 0, _, _ => by rw [Nat.zero_add]; rfl
  | a + 1, b, c => by
      have e : a + 1 + b = (a + b) + 1 := by omega
      rw [e]
      show rot1 (rotN (a + b) c) = rot1 (rotN a (rotN b c))
      rw [rotN_add a b c]

theorem rotN_4 (c : Cell) : rotN 4 c = c := by
  show rot1 (rot1 (rot1 (rot1 c))) = c
  unfold rot1
  exact Prod.ext (by simp only []; omega) (by simp only []; omega)

theorem rotN_add_mul4 : ∀ (m k : Nat) (c : Cell),
    rotN (k + 4 * m) c = rotN k c
  | 0, _, _ => by simp
  | m + 1, k, c => by
      have e : k + 4 * (m + 1) = (k + 4 * m) + 4 := by omega
      rw [e, rotN_add, rotN_4, rotN_add_mul4 m k c]

theorem rotN_injective (k : Nat) (a b : Cell) :
    rotN k a = rotN k b → a = b := by
  intro h
  have h1 : rotN (3 * k) (rotN k a) = rotN (3 * k) (rotN k b) := by rw [h]
  rw [← rotN_add, ← rotN_add] at h1
  have e : 3 * k + k = 0 + 4 * k := by omega
  rw [e, rotN_add_mul4, rotN_add_mul4] at h1
  exact h1

def rotState1 (s : State) : State :=
  ⟨rot1 s.pos, (s.dir + 3) % 4, fun c => s.col (rotN 3 c)⟩

def rotStateN : Nat → State → State
  | 0, s => s
  | k + 1, s => rotState1 (rotStateN k s)

theorem rotStateN_pos : ∀ (k : Nat) (s : State),
    (rotStateN k s).pos = rotN k s.pos
  | 0, _ => rfl
  | k + 1, s => by
      show rot1 (rotStateN k s).pos = rot1 (rotN k s.pos)
      rw [rotStateN_pos k s]

theorem rotStateN_dir : ∀ (k : Nat) (s : State), s.dir < 4 →
    (rotStateN k s).dir = (s.dir + 3 * k) % 4
  | 0, s, hs => by show s.dir = (s.dir + 3 * 0) % 4; simp [Nat.mod_eq_of_lt hs]
  | k + 1, s, hs => by
      show ((rotStateN k s).dir + 3) % 4 = (s.dir + 3 * (k + 1)) % 4
      rw [rotStateN_dir k s hs]
      omega

theorem rotStateN_col : ∀ (k : Nat) (s : State) (c : Cell),
    (rotStateN k s).col c = s.col (rotN (3 * k) c)
  | 0, _, _ => rfl
  | k + 1, s, c => by
      show (rotStateN k s).col (rotN 3 c) = s.col (rotN (3 * (k + 1)) c)
      rw [rotStateN_col k s (rotN 3 c), ← rotN_add]
      congr 2 <;> omega

theorem turnDir_rot (d : Nat) (b : Bool) :
    turnDir ((d + 3) % 4) b = (turnDir d b + 3) % 4 := by
  cases b <;> simp [turnDir] <;> omega

theorem moveCell_rot1 (c : Cell) (d : Nat) :
    moveCell (rot1 c) ((d + 3) % 4) = rot1 (moveCell c d) := by
  unfold moveCell rot1
  have h : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  rcases h with h | h | h | h <;>
    rw [h, show ((d + 3) % 4) % 4 = (d + 3) % 4 by omega,
      show (d + 3) % 4 = (d % 4 + 3) % 4 by omega, h] <;>
    exact Prod.ext (by simp only [] <;> omega) (by simp only [] <;> omega)

theorem state_ext {s t : State} (hpos : s.pos = t.pos)
    (hdir : s.dir = t.dir) (hcol : s.col = t.col) : s = t := by
  obtain ⟨p, d, c⟩ := s
  obtain ⟨p', d', c'⟩ := t
  simp only [] at hpos hdir hcol
  subst hpos; subst hdir; subst hcol
  rfl

theorem step_rotState1 (s : State) :
    step (rotState1 s) = rotState1 (step s) := by
  apply state_ext
  · show moveCell (rot1 s.pos)
        (turnDir ((s.dir + 3) % 4) (s.col (rotN 3 (rot1 s.pos)))) =
      rot1 (moveCell s.pos (turnDir s.dir (s.col s.pos)))
    have hrot : rotN 3 (rot1 s.pos) = s.pos := by
      show rotN 3 (rotN 1 s.pos) = s.pos
      rw [← rotN_add]
      exact rotN_4 s.pos
    rw [hrot, turnDir_rot, moveCell_rot1]
  · show turnDir ((s.dir + 3) % 4) (s.col (rotN 3 (rot1 s.pos))) =
      (turnDir s.dir (s.col s.pos) + 3) % 4
    have hrot : rotN 3 (rot1 s.pos) = s.pos := by
      show rotN 3 (rotN 1 s.pos) = s.pos
      rw [← rotN_add]
      exact rotN_4 s.pos
    rw [hrot, turnDir_rot]
  · funext c
    show (if c = rot1 s.pos then !(s.col (rotN 3 c))
        else s.col (rotN 3 c)) =
      (if rotN 3 c = s.pos then !(s.col (rotN 3 c))
        else s.col (rotN 3 c))
    by_cases hc : c = rot1 s.pos
    · have hc' : rotN 3 c = s.pos := by
        rw [hc]
        show rotN 3 (rotN 1 s.pos) = s.pos
        rw [← rotN_add]
        exact rotN_4 s.pos
      rw [if_pos hc, if_pos hc']
    · have hc' : rotN 3 c ≠ s.pos := by
        intro hcon
        apply hc
        have h1 : rotN 1 (rotN 3 c) = rotN 1 s.pos := by rw [hcon]
        rw [← rotN_add] at h1
        have h2 : rotN 4 c = rot1 s.pos := h1
        rw [rotN_4] at h2
        exact h2
      rw [if_neg hc, if_neg hc']

theorem step_rotStateN : ∀ (k : Nat) (s : State),
    step (rotStateN k s) = rotStateN k (step s)
  | 0, _ => rfl
  | k + 1, s => by
      show step (rotState1 (rotStateN k s)) =
        rotState1 (rotStateN k (step s))
      rw [step_rotState1, step_rotStateN k s]

theorem run_rotStateN (k : Nat) (s : State) :
    ∀ j : Nat, run (rotStateN k s) j = rotStateN k (run s j)
  | 0 => rfl
  | j + 1 => by
      rw [run_succ, run_succ, run_rotStateN k s j, step_rotStateN]

theorem run_dir_lt (s : State) (hs : s.dir < 4) :
    ∀ j : Nat, (run s j).dir < 4
  | 0 => hs
  | j + 1 => by
      rw [run_succ, step_dir]
      cases (run s j).col (run s j).pos <;>
        simp [turnDir] <;> omega

theorem dirAtZ_lt (j : Int) : dirAtZ j < 4 := by
  unfold dirAtZ
  omega

/-- Rotated finite-check form (k < 4 rotations of the canonical
frame; checker alignment candidate (phase o, rotation k)). -/
theorem c1_finite_rot (k : Nat) (hk : k < 4) (o : Nat) (T : Cell)
    (s0 : State)
    (hpos : s0.pos = rotN k (cellAt o T 0))
    (hdir : s0.dir = (dirAtZ (o : Int) + 3 * k) % 4)
    (h116 : ∀ j : Nat, j ≤ 116 →
      (∀ i : Nat, i < j →
        rotN k (cellAt o T i) ≠ rotN k (cellAt o T j)) →
      s0.col (rotN k (cellAt o T j)) = readAtZ ((o : Int) + j))
    (htube : ∀ c : Cell, s0.col c = true →
      (∃ t : Nat, rotN k (cellAt o T t) = c) →
      ∃ j : Nat, j ≤ 116 ∧ rotN k (cellAt o T j) = c) :
    ∀ j : Nat, (run s0 j).pos = rotN k (cellAt o T j) ∧
      (run s0 j).dir = (dirAtZ ((o : Int) + j) + 3 * k) % 4 ∧
      (run s0 j).col (rotN k (cellAt o T j)) =
        readAtZ ((o : Int) + j) := by
  have hrot3 : ∀ c : Cell, rotN (3 * (4 - k)) c = rotN k c := by
    intro c
    have e : 3 * (4 - k) = k + 4 * (3 - k) := by omega
    rw [e, rotN_add_mul4]
  have hcanon := c1_finite o T (rotStateN (4 - k) s0)
    (by
      rw [rotStateN_pos, hpos, ← rotN_add]
      have e : 4 - k + k = 4 := by omega
      rw [e, rotN_4])
    (by
      rw [rotStateN_dir (4 - k) s0 (by rw [hdir]; omega), hdir]
      have hlt := dirAtZ_lt (o : Int)
      omega)
    (by
      intro j hj hfirst
      rw [rotStateN_col, hrot3]
      exact h116 j hj (fun i hi hcell =>
        hfirst i hi (rotN_injective k _ _ hcell)))
    (by
      intro c hcol hfuture
      rw [rotStateN_col, hrot3] at hcol
      obtain ⟨t, ht⟩ := hfuture
      obtain ⟨j, hj116, hjcell⟩ := htube (rotN k c) hcol
        ⟨t, by rw [ht]⟩
      exact ⟨j, hj116, rotN_injective k _ _ hjcell⟩)
  intro j
  obtain ⟨hposj, hdirj, hcolj⟩ := hcanon j
  have hrun : run (rotStateN (4 - k) s0) j =
      rotStateN (4 - k) (run s0 j) := run_rotStateN _ _ j
  refine ⟨?_, ?_, ?_⟩
  · have h1 : rotN (4 - k) (run s0 j).pos = cellAt o T j := by
      rw [← rotStateN_pos, ← hrun]
      exact hposj
    have h2 : rotN k (rotN (4 - k) (run s0 j).pos) =
        rotN k (cellAt o T j) := by rw [h1]
    rw [← rotN_add] at h2
    have e : k + (4 - k) = 4 := by omega
    rw [e, rotN_4] at h2
    exact h2
  · have hlt1 : (run s0 j).dir < 4 :=
      run_dir_lt s0 (by rw [hdir]; omega) j
    have h1 : ((run s0 j).dir + 3 * (4 - k)) % 4 =
        dirAtZ ((o : Int) + j) := by
      have h2 := rotStateN_dir (4 - k) (run s0 j) hlt1
      rw [hrun, h2] at hdirj
      exact hdirj
    have hlt2 := dirAtZ_lt ((o : Int) + j)
    omega
  · have h1 : (rotStateN (4 - k) (run s0 j)).col (cellAt o T j) =
        readAtZ ((o : Int) + j) := by
      rw [← hrun]
      exact hcolj
    rw [rotStateN_col, hrot3] at h1
    exact h1


#print axioms checkF1_true
#print axioms checkF3_true
#print axioms checkF4_true
#print axioms alternation
#print axioms black_gap
#print axioms c1_prime
#print axioms c1_finite
#print axioms cert_sound
#print axioms c1_finite_rot

end V69TrackA
