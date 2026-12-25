import V214IITemplate

/-! v215-B: north-wall I-type proof connection + IIa-east segment premise
correction/formulation (2026-12-25).

Mechanism: Aether-254's copy-type joint; 19-black spiral
blueprint202609 (attribution required); external lap proof
offroad-ant Langton19.lean (MIT, via V210/V211); aggregation nasqret.
No minimality, world-first, priority or complete-originality claim.
No posting. No incomplete proofs, no native evaluation.

Finite data (class C, wall-memory/v215_main.py, v215_part2.py):
north-I representative flips (-30,279),(-29,277),(-27,278) at t=1.2M
(slot centre (-29,278)).  Entry even (-23,Y) dir 2 / odd (-22,Y) dir 3,
Y += 2 per lap; exit (-30,Y+1) dir 0 / (-30,Y) dir 1; part lengths
reference 66/76, branch 58/132 -- exactly the west I-type template
rotated clockwise: footprint, initial/final blacks, reading words,
added/removed D cells all equal the CW rotation of the west template
(18 laps per parity, k=6..41).  Anchors A_N = (-18,Ay) dir 0 (even,
Ay=Y+1) / dir 1 (odd, Ay=Y), B_N = exit = (-30,Ay); part A_N->B_N is
branch 88/152 vs reference 96, as in the west.  D profile on the
rotated window equals R(profA88)/R(profA152) for k>=8 (36 laps
checked, stabilises at k=8), containment x in [-31,-20],
274 <= y <= Ay (even) / Ay+1 (odd) at A_N.  Segment B_N -> next A_N:
lengths L = 18447+256j (even, k=6+2j) / 18425+256j (odd), band
visits x in [-31,-20] with y > 273 are exactly R(seg88)/R(seg152)
relative to A_N, escape y <= 273, D_B visits 0 (35 segments).

This file proves (annotated B, conditional where stated):
1. Run equivariance under CW rotation + translation of the whole
   state (`run_affine`), hence the north anchor invariant / segment
   premise, DEFINED as the pullback of the west Inv88/Inv152 and
   SegPrem88/SegPrem152 under such an affine map, satisfy the same
   one-lap steps (`stepN88`, `stepN152`) by transport of v210
   `step88`/`step152`.  Expanded anchor/containment/profile
   characterisations of the pullback invariant are proved.
2. Corrected IIa-east segment premises `SegPremE0'`/`SegPremE1'`:
   the v214 `SegPremE0/E1` localisation as written is FALSE for the
   actual trajectory (class C: segment visits band cells with
   x >= X+4, east of the D-exit band, 5 cells even / 3 cells odd
   relative to next entry); the corrected form adds the east escape
   `x >= X+4`, exactly analogous to the west escape `x >= -263`.
   Finite backing (C): 35 segments k=6..40, corrected localisation
   violations 0, D-exit visits 0, refnext template holds, segment
   lengths L_E0 = 19318+256j (k=14+2j), L_E1 = 19628+256j (k=15+2j),
   InvE profile/containment for k>=9.

NOT proved here (D): north initial invariant for the actual
trajectory (finite chunk, ~160k steps from the flip to the k=8
anchor, same scale as v211), north SegPrem from the Langton19 lap
word, east SegPremE' from the lap word, east conditional lap-step
assembly and initial invariant.  Hence no north-I or II-type
permanence claim. -/
namespace V215NorthEast
open V69TrackA V208CopyJoint V209CopyTemplate V210CopySegment V214IITemplate
set_option maxRecDepth 100000

/-! ## CW rotation + translation of states -/

/-- CW rotation of a cell: (x,y) |-> (y,-x).  Dirs: 0=N,1=E,2=S,3=W
rotate by +1 mod 4. -/
def rotC (c : Cell) : Cell := (c.2, -c.1)
/-- Inverse (CCW) rotation. -/
def rotCi (c : Cell) : Cell := (-c.2, c.1)

theorem rotC_rotCi (c : Cell) : rotC (rotCi c) = c := by
  simp [rotC, rotCi]
theorem rotCi_rotC (c : Cell) : rotCi (rotC c) = c := by
  simp [rotC, rotCi]

/-- Affine map: CW rotation then translation by `v`. -/
def aff (v : Cell) (c : Cell) : Cell := ((rotC c).1 + v.1, (rotC c).2 + v.2)
/-- Inverse affine map. -/
def affi (v : Cell) (c : Cell) : Cell := rotCi (c.1 - v.1, c.2 - v.2)

theorem aff_affi (v c : Cell) : aff v (affi v c) = c := by
  simp [aff, affi, rotC, rotCi]
theorem affi_aff (v c : Cell) : affi v (aff v c) = c := by
  simp [aff, affi, rotC, rotCi]

/-- Push a state forward under the affine map. -/
def affState (v : Cell) (s : State) : State :=
  ⟨aff v s.pos, (s.dir + 1) % 4, fun c => s.col (affi v c)⟩
/-- Pull a state back under the affine map (CCW rotation). -/
def affStatei (v : Cell) (s : State) : State :=
  ⟨affi v s.pos, (s.dir + 3) % 4,
   fun c => s.col (aff v c)⟩

theorem affState_affStatei_pos (v : Cell) (s : State) :
    (affState v (affStatei v s)).pos = s.pos := aff_affi v s.pos
theorem affState_affStatei_col (v : Cell) (s : State) (c : Cell) :
    (affState v (affStatei v s)).col c = s.col c := by
  simp only [affState, affStatei]; rw [aff_affi]

theorem moveCell_rot (c : Cell) (d : Nat) :
    rotC (moveCell c d) = moveCell (rotC c) ((d + 1) % 4) := by
  have h : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  rcases h with h | h | h | h <;>
    simp [moveCell, rotC, h, show (d + 1) % 4 = (d % 4 + 1) % 4 from by omega] <;> omega

theorem moveCell_add (v c : Cell) (d : Nat) :
    moveCell (c.1 + v.1, c.2 + v.2) d =
      ((moveCell c d).1 + v.1, (moveCell c d).2 + v.2) := by
  have h : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [moveCell, h] <;> omega

theorem aff_moveCell (v c : Cell) (d : Nat) :
    aff v (moveCell c d) = moveCell (aff v c) ((d + 1) % 4) := by
  have h := moveCell_rot c d
  simp only [aff]
  rw [h]
  exact (moveCell_add v (rotC c) ((d + 1) % 4)).symm

theorem turnDir_rot (d : Nat) (b : Bool) :
    turnDir ((d + 1) % 4) b = (turnDir d b + 1) % 4 := by
  unfold turnDir
  cases b <;> simp <;> omega

theorem step_affState (v : Cell) (s : State) :
    step (affState v s) = affState v (step s) := by
  obtain ⟨p, d, col⟩ := s
  simp only [affState, step]
  simp only [affi_aff]
  rw [turnDir_rot]
  congr 1
  · exact (aff_moveCell v p (turnDir d (col p))).symm
  · funext c
    by_cases hc : c = aff v p
    · subst hc; simp [affi_aff]
    · have hc' : affi v c ≠ p := by
        intro e; apply hc
        have := congrArg (aff v) e; rwa [aff_affi] at this
      simp [hc, hc']

theorem run_affState (v : Cell) (s : State) :
    ∀ n : Nat, run (affState v s) n = affState v (run s n) := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, run_succ, ih, step_affState]

/-! ## North invariant / segment premise as pullback of the west ones -/

/-- North even anchor invariant: pullback of west `Inv88` under the
affine map with translation `v`.  For the actual slot `v = (1, vy)`
gives anchor x = -18 (see `InvN88_anchor`), band x in [-31,-20]. -/
def InvN88 (v : Cell) (s t : State) (ax : Int) : Prop :=
  Inv88 (affStatei v s) (affStatei v t) ax
/-- North odd anchor invariant (pullback of `Inv152`). -/
def InvN152 (v : Cell) (s t : State) (ax : Int) : Prop :=
  Inv152 (affStatei v s) (affStatei v t) ax
/-- North segment premise, even -> odd (pullback of `SegPrem88`). -/
def SegPremN88 (v : Cell) (tB : State) (ax : Int) (L : Nat) : Prop :=
  SegPrem88 (affStatei v tB) ax L
/-- North segment premise, odd -> even (pullback of `SegPrem152`). -/
def SegPremN152 (v : Cell) (tB : State) (ax : Int) (L : Nat) : Prop :=
  SegPrem152 (affStatei v tB) ax L

theorem turnDir_rot3 (d : Nat) (b : Bool) :
    turnDir ((d + 3) % 4) b = (turnDir d b + 3) % 4 := by
  unfold turnDir
  cases b <;> simp <;> omega

theorem moveCell_rotCi (c : Cell) (d : Nat) :
    rotCi (moveCell c d) = moveCell (rotCi c) ((d + 3) % 4) := by
  have h : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  rcases h with h | h | h | h <;>
    simp [moveCell, rotCi, h, show (d + 3) % 4 = (d % 4 + 3) % 4 from by omega] <;> omega

theorem affi_moveCell (v c : Cell) (d : Nat) :
    affi v (moveCell c d) = moveCell (affi v c) ((d + 3) % 4) := by
  have h := moveCell_rotCi (c.1 - v.1, c.2 - v.2) d
  simp only [affi]
  have e : ((moveCell c d).1 - v.1, (moveCell c d).2 - v.2) =
      moveCell (c.1 - v.1, c.2 - v.2) d := by
    have h4 : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
    rcases h4 with h4 | h4 | h4 | h4 <;> simp [moveCell, h4] <;> omega
  rw [e]; exact h

theorem step_affStatei (v : Cell) (s : State) :
    step (affStatei v s) = affStatei v (step s) := by
  obtain ⟨p, d, col⟩ := s
  simp only [affStatei, step]
  simp only [aff_affi]
  rw [turnDir_rot3]
  congr 1
  · exact (affi_moveCell v p (turnDir d (col p))).symm
  · funext c
    by_cases hc : aff v c = p
    · have hc2 : c = affi v p := by
        have := congrArg (affi v) hc; rwa [affi_aff] at this
      simp [hc2, aff_affi]
    · have hc2 : c ≠ affi v p := by
        intro e; apply hc; rw [e, aff_affi]
      simp [hc, hc2]

theorem run_affStatei (v : Cell) (s : State) :
    ∀ n : Nat, run (affStatei v s) n = affStatei v (run s n) := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, run_succ, ih, step_affStatei]

/-- North one-lap step, even -> odd, by transport of v210 `step88`
(annotated B, conditional on the segment premise). -/
theorem stepN88 {v : Cell} {s t : State} {ax : Int} {L : Nat}
    (h : InvN88 v s t ax)
    (hseg : SegPremN88 v (run t 96) ax L) :
    InvN152 v (run (run s 88) L) (run (run t 96) L) (ax - 1) := by
  unfold InvN88 InvN152 SegPremN88 at *
  rw [← run_affStatei] at hseg
  have := step88 h hseg
  rwa [run_affStatei, run_affStatei, run_affStatei, run_affStatei] at this

/-- North one-lap step, odd -> even, by transport of v210 `step152`. -/
theorem stepN152 {v : Cell} {s t : State} {ax : Int} {L : Nat}
    (h : InvN152 v s t ax)
    (hseg : SegPremN152 v (run t 96) ax L) :
    InvN88 v (run (run s 152) L) (run (run t 96) L) (ax - 3) := by
  unfold InvN88 InvN152 SegPremN152 at *
  rw [← run_affStatei] at hseg
  have := step152 h hseg
  rwa [run_affStatei, run_affStatei, run_affStatei, run_affStatei] at this

/-! ### Expanded characterisation (anchor, containment, profile) -/

/-- Rotated D profile lists (relative to the north anchor). -/
def profA88N : List Cell := profA88.map rotC
def profA152N : List Cell := profA152.map rotC
/-- Rotated segment localisation lists. -/
def seg88N : List Cell := seg88.map rotC
def seg152N : List Cell := seg152.map rotC

theorem mem_rotC_map {l : List Cell} {c : Cell} :
    c ∈ l.map rotC ↔ rotCi c ∈ l := by
  constructor
  · intro h; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    rwa [rotCi_rotC]
  · intro h; exact List.mem_map.mpr ⟨rotCi c, h, rotC_rotCi c⟩

/-- With `v = (1, vy)` the north even anchor is `(-18, -ax + vy)`
dir 0; for the actual slot at k=14, ax=-296, vy=10 gives (-18,306). -/
theorem InvN88_anchor {vy : Int} {s t : State} {ax : Int}
    (h : InvN88 (1, vy) s t ax) :
    s.pos = (-18, -ax + vy) ∧ t.pos = (-18, -ax + vy) ∧
    s.dir % 4 = 0 ∧ t.dir % 4 = 0 := by
  obtain ⟨hspos, htpos, hsdir, htdir, -⟩ := h
  have hsp : s.pos = aff (1, vy) (ax, -19) := by
    have e : (affStatei (1, vy) s).pos = (ax, -19) := hspos
    simp only [affStatei] at e
    have := congrArg (aff (1, vy)) e
    rwa [aff_affi] at this
  have htp : t.pos = aff (1, vy) (ax, -19) := by
    have e : (affStatei (1, vy) t).pos = (ax, -19) := htpos
    simp only [affStatei] at e
    have := congrArg (aff (1, vy)) e
    rwa [aff_affi] at this
  have hsd : (s.dir + 3) % 4 = 3 := hsdir
  have htd : (t.dir + 3) % 4 = 3 := htdir
  refine ⟨?_, ?_, by omega, by omega⟩
  · rw [hsp]; simp [aff, rotC]
  · rw [htp]; simp [aff, rotC]
  
/-- North even containment: diff cells lie in the band
x in [-31,-20], `264 + vy <= y <= -ax + vy` (actual slot:
274 <= y <= Ay). -/
theorem InvN88_cont {vy : Int} {s t : State} {ax : Int}
    (h : InvN88 (1, vy) s t ax) :
    ∀ c, s.col c ≠ t.col c →
      -31 ≤ c.1 ∧ c.1 ≤ -20 ∧ 264 + vy ≤ c.2 ∧ c.2 ≤ -ax + vy := by
  intro c hc
  obtain ⟨-, -, -, -, -, -, -, hcont, -⟩ := h
  have hc' : (affStatei (1, vy) s).col (affi (1, vy) c) ≠
      (affStatei (1, vy) t).col (affi (1, vy) c) := by
    simpa only [affStatei, aff_affi] using hc
  obtain ⟨h1, h2, h3, h4⟩ := hcont _ hc'
  simp only [affi, rotCi] at h1 h2 h3 h4
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- North even D profile on the rotated window
dx in [-14,0], dy in [-8,4] relative to the anchor (-18,-ax+vy),
equal to `profA88N = profA88.map rotC`. -/
theorem InvN88_prof {vy : Int} {s t : State} {ax : Int}
    (h : InvN88 (1, vy) s t ax) :
    ∀ c, -14 ≤ c.1 + 18 → c.1 + 18 ≤ 0 →
      -8 ≤ c.2 - (-ax + vy) → c.2 - (-ax + vy) ≤ 4 →
      (s.col c ≠ t.col c ↔
        (c.1 + 18, c.2 - (-ax + vy)) ∈ profA88N) := by
  intro c hdx1 hdx2 hdy1 hdy2
  obtain ⟨-, -, -, -, -, -, -, -, hprof⟩ := h
  have key := hprof (affi (1, vy) c) (by simp [affi, rotCi]; omega)
    (by simp [affi, rotCi]; omega) (by simp [affi, rotCi]; omega)
    (by simp [affi, rotCi]; omega)
  simp only [affStatei, aff_affi] at key
  rw [key]
  simp only [affi, rotCi, profA88N, mem_rotC_map]
  constructor
  · intro hm
    have e : (-(c.2 - (-ax + vy)), c.1 + 18) =
        ((affi (1, vy) c).1 - ax, (affi (1, vy) c).2 + 19) := by
      simp only [affi, rotCi, Prod.mk.injEq]; constructor <;> omega
    rw [e]; exact hm
  · intro hm
    have e : (-(c.2 - (-ax + vy)), c.1 + 18) =
        ((affi (1, vy) c).1 - ax, (affi (1, vy) c).2 + 19) := by
      simp only [affi, rotCi, Prod.mk.injEq]; constructor <;> omega
    rw [e] at hm; exact hm

/-! ## Corrected IIa-east segment premises

The v214 localisation omitted the east escape.  Class C (35 segments,
k=6..40): band visits with `270 <= x <= X+3` are exactly `segE0/segE1`
relative to the next entry; the remaining band visits have
`x >= X+4` (east escape, cells rel. exit: even
(1,-6),(1,-5),(2,-6),(2,-5),(2,-4) shifted -- see record).
Deriving these premises from the Langton19 lap word remains D:
east entry even is at lap m offset laplen-61, exit at laplen-24
(segment E0 crosses the lap boundary after 24 steps, then runs
19294+256j steps into lap m+1 to the odd entry); segment E1 lies
inside one lap (exit offset 19359+256j, next entry 38987+256j at
m=67+2j).  Segment lengths L_E0 = 19318+256j, L_E1 = 19628+256j. -/

/-- Corrected segment premise, even exit -> odd entry. -/
structure SegPremE0' (tExit : State) (X : Int) (L : Nat) : Prop where
  endpos : (run tExit L).pos = (X + 2, -1)
  enddir : (run tExit L).dir = 3
  loc : ∀ i, i < L → -4 ≤ (run tExit i).pos.2 → (run tExit i).pos.2 ≤ 3 →
    270 ≤ (run tExit i).pos.1 →
    ((run tExit i).pos.1 - (X + 2), (run tExit i).pos.2 + 1) ∈ segE0 ∨
      X + 4 ≤ (run tExit i).pos.1
  refnext : ∀ c ∈ footRE1,
    (run tExit L).col ((X + 2) + c.1, -1 + c.2) = tplRE1.col c
  refnextB : ∀ c ∈ footBE1,
    (run tExit L).col ((X + 2) + c.1, -1 + c.2) = refOnBE1 c

/-- Corrected segment premise, odd exit -> even entry. -/
structure SegPremE1' (tExit : State) (X : Int) (L : Nat) : Prop where
  endpos : (run tExit L).pos = (X + 2, -2)
  enddir : (run tExit L).dir = 0
  loc : ∀ i, i < L → -4 ≤ (run tExit i).pos.2 → (run tExit i).pos.2 ≤ 3 →
    270 ≤ (run tExit i).pos.1 →
    ((run tExit i).pos.1 - (X + 2), (run tExit i).pos.2 + 2) ∈ segE1 ∨
      X + 4 ≤ (run tExit i).pos.1
  refnext : ∀ c ∈ footRE0,
    (run tExit L).col ((X + 2) + c.1, -2 + c.2) = tplRE0.col c
  refnextB : ∀ c ∈ footBE0,
    (run tExit L).col ((X + 2) + c.1, -2 + c.2) = refOnBE0 c

/-- The corrected localisation still excludes every D-exit profile
cell: segE0 cells are disjoint from profEntryE1 (v214), and escape
cells x >= X+4 lie east of the D-exit containment x <= X+3. -/
theorem segE0'_loc_avoids_prof {tExit : State} {X : Int} {L : Nat}
    (h : SegPremE0' tExit X L) (i : Nat) (hi : i < L)
    (hy1 : -4 ≤ (run tExit i).pos.2) (hy2 : (run tExit i).pos.2 ≤ 3)
    (hx : 270 ≤ (run tExit i).pos.1) (hx3 : (run tExit i).pos.1 ≤ X + 3) :
    ((run tExit i).pos.1 - (X + 2), (run tExit i).pos.2 + 1) ∉
      profEntryE1 := by
  rcases h.loc i hi hy1 hy2 hx with hseg | hesc
  · exact segE0_disjoint _ hseg
  · omega

theorem segE1'_loc_avoids_prof {tExit : State} {X : Int} {L : Nat}
    (h : SegPremE1' tExit X L) (i : Nat) (hi : i < L)
    (hy1 : -4 ≤ (run tExit i).pos.2) (hy2 : (run tExit i).pos.2 ≤ 3)
    (hx : 270 ≤ (run tExit i).pos.1) (hx3 : (run tExit i).pos.1 ≤ X + 3) :
    ((run tExit i).pos.1 - (X + 2), (run tExit i).pos.2 + 2) ∉
      profEntryE0 := by
  rcases h.loc i hi hy1 hy2 hx with hseg | hesc
  · exact segE1_disjoint _ hseg
  · omega

#print axioms stepN88
#print axioms stepN152
#print axioms InvN88_prof
#print axioms segE0'_loc_avoids_prof
end V215NorthEast
