import V210CopySegment

/-! v214: south dy-slot family — band-parameterised copy core and
two-slot band-separation scaffold (2026-12-25).

Mechanism: Aether-254's copy-type joint; 19-black spiral:
blueprint202609 (attribution required); lap proof offroad-ant
Langton19.lean (MIT, external dependency via V210/V211); aggregation
nasqret.  No minimality / world-first / priority / complete-originality
claim.  No incomplete proofs, no native evaluation.

Background (finite, class C; search-v213-copy.md, search-v213-slots.md,
search-v213-copy131.md, wall-memory/v214_sim.py): translating the known
3-cell write south by dy=-12..-72 keeps delay 268 and diff 131, with the
trace band and D profile exactly y-translated, but at the usual anchor
A=(ax,-19) the branch part is tplRef88 (96 steps): the detour is in the
segment, not in the west part, so the v210 invariant Inv88 (ay=-19
hard-coded) does not apply.  Re-anchoring at A_dy=(ax,-19+dy) restores
the v210 structure: for dy=-16 (ay=-35, ax=-284) the finite check gives
Inv88At/Inv152At data (tpl88/tpl152, profA88/profA152, band
y[-48,-37], diff 131/135) and SegPremAt localisation at j=0 with the
same segment lengths L=18503/18689 as the known example (class C).

This file proves (annotated B, conditional where stated):
1. `lap_step_core_at`: v210 `lap_step_core` with the anchor height
   `ay` (band y[ay-13,ay-2], B point (ax,ay-12), profile window
   relative to ay) as a parameter, by y-translation to v210.  The east
   cap -264 / escape -263 and ax <= -276 are NOT parameterised (they
   are unchanged by y-translation; see the record for where a general
   east cap would break).
2. `Inv88At`/`Inv152At`/`SegPrem88At`/`SegPrem152At`, `step88At`,
   `step152At`, `copy_cycle_conditional_at`: the full conditional
   two-step induction at arbitrary anchor height ay, GIVEN the initial
   Inv88At and SegPremAt at every lap.  Discharging those premises for
   a concrete dy (initial finite chunk; SegPremAt from the external
   lap word re-split at A_dy) remains D.
3. Band separation for two slots: bands of height 12 with slot spacing
   >= 12 are disjoint (`bandY_disjoint_of_spacing`); hence diff counts
   add (`diff_count_additive_of_bands`), xor-superposed writes have
   diff predicate exactly the union (`combined_diff_eq_union`), a
   reference segment avoiding both diff sets couples the combined
   branch (`segment_couple_two`), and lap excesses add given an
   explicit disjoint-detour segment split
   (`lap_excess_additive_of_split`).  `two_slot_additive` assembles
   these under explicit premises.  That the premises hold for the
   actual two-slot trajectory at every lap remains D (finite check at
   spacing 12/16: class C, v214_sim.py). -/
namespace V214CopyDy
open V69TrackA V208CopyJoint V209CopyTemplate V210CopySegment

/-! ## y-translation helpers -/

/-- Colour of a y-shifted state at the shifted cell. -/
theorem shift_col_at (s : State) (d x y : Int) :
    (shiftState (0, d) s).col (x, y + d) = s.col (x, y) := by
  show s.col (x - 0, y + d - d) = s.col (x, y)
  rw [show x - 0 = x by omega, show y + d - d = y by omega]

theorem shift_pos_at (s : State) (d : Int) :
    (shiftState (0, d) s).pos = (s.pos.1, s.pos.2 + d) := by
  rw [shiftState_pos]
  exact Prod.ext (by simp) rfl

theorem shift_dir_at (s : State) (d : Int) :
    (shiftState (0, d) s).dir = s.dir := rfl

theorem run_shift_col_at (s : State) (d x y : Int) (n : Nat) :
    (run (shiftState (0, d) s) n).col (x, y + d) = (run s n).col (x, y) := by
  rw [run_shift]; exact shift_col_at (run s n) d x y

theorem run_shift_pos_at (s : State) (d : Int) (n : Nat) :
    (run (shiftState (0, d) s) n).pos =
      ((run s n).pos.1, (run s n).pos.2 + d) := by
  rw [run_shift]; exact shift_pos_at (run s n) d

theorem run_shift_dir_at (s : State) (d : Int) (n : Nat) :
    (run (shiftState (0, d) s) n).dir = (run s n).dir := by
  rw [run_shift]; exact shift_dir_at (run s n) d

theorem run_run_shift (s : State) (d : Int) (m n : Nat) :
    run (run (shiftState (0, d) s) m) n =
      shiftState (0, d) (run (run s m) n) := by
  rw [run_shift, run_shift]

theorem run_run_shift_pos_at (s : State) (d : Int) (m n : Nat) :
    (run (run (shiftState (0, d) s) m) n).pos =
      ((run (run s m) n).pos.1, (run (run s m) n).pos.2 + d) := by
  rw [run_run_shift]; exact shift_pos_at _ _

theorem run_run_shift_col_at (s : State) (d x y : Int) (m n : Nat) :
    (run (run (shiftState (0, d) s) m) n).col (x, y + d) =
      (run (run s m) n).col (x, y) := by
  rw [run_run_shift]; exact shift_col_at _ _ _ _

theorem run_run_shift_dir_at (s : State) (d : Int) (m n : Nat) :
    (run (run (shiftState (0, d) s) m) n).dir =
      (run (run s m) n).dir := by
  rw [run_run_shift]; exact shift_dir_at _ _

/-! ## Parameterised lap-step core -/

/-- `lap_step_core` with anchor height `ay` as a parameter: anchor
`(ax,ay)`, B point `(ax,ay-12)`, trace band `y[ay-13,ay-2]`, profile
window `dx[-4,8]`, `dy[-14,0]` relative to `(ax,ay)`.  All other data
(footprints, profiles, seg cells, table identities, east cap -264,
escape -263, `ax <= -276`) are as in v210.  Proof: y-translate by
`d = -19-ay` and apply v210 `lap_step_core`. -/
theorem lap_step_core_at {s t : State} {ax ay sh wA wB wNext : Int}
    {dirB dirN nB L : Nat}
    {footB footR footBnext profA profB profAnext seg
      finB finR : List Cell}
    {tplB tplR tplBnext tplRnext : State}
    {rInit bInit bFin rFin : Cell → Bool}
    (hax : ax ≤ -276)
    (htpl : ∀ c ∈ footB, s.col (ax + c.1, ay + c.2) = tplB.col c)
    (href : ∀ c ∈ footR, t.col (ax + c.1, ay + c.2) = tplR.col c)
    (hcont : ∀ c, s.col c ≠ t.col c →
      ay - 13 ≤ c.2 ∧ c.2 ≤ ay - 2 ∧ ax + wA ≤ c.1 ∧ c.1 ≤ -264)
    (hprof : ∀ c, -4 ≤ c.1 - ax → c.1 - ax ≤ 8 →
      -14 ≤ c.2 - ay → c.2 - ay ≤ 0 →
      (s.col c ≠ t.col c ↔ (c.1 - ax, c.2 - ay) ∈ profA))
    (hrInit : ∀ c, rInit c =
      if c ∈ footR then tplR.col c
      else if c ∈ footB then xor (tplB.col c) (decide (c ∈ profA))
      else false)
    (hbInit : ∀ c, bInit c = xor (rInit c) (decide (c ∈ profA)))
    (hbFin : ∀ c, bFin c =
      if c ∈ footB then decide (c ∈ finB) else bInit c)
    (hrFin : ∀ c, rFin c =
      if c ∈ footR then decide (c ∈ finR) else rInit c)
    (htable : ∀ c ∈ window,
      ((bFin c != rFin c) = true ↔ c ∈ profB) ∧
      (c ∈ footB → bInit c = tplB.col c) ∧
      (c ∈ footR → rInit c = tplR.col c))
    (hrestore : ∀ c ∈ footBnext,
      xor (tplRnext.col c) (decide ((c.1 - sh, c.2) ∈ profB)) =
        tplBnext.col c)
    (hprofShift : ∀ c ∈ window,
      (c ∈ profAnext ↔ (c.1 - sh, c.2) ∈ profB))
    (hsegDisjoint : ∀ c ∈ seg, c ∉ profB)
    (hfootB_bounds : ∀ c ∈ footB,
      wB ≤ c.1 ∧ c.1 ≤ 3 ∧ -13 ≤ c.2 ∧ c.2 ≤ 0)
    (hfootR_bounds : ∀ c ∈ footR,
      wB ≤ c.1 ∧ c.1 ≤ 3 ∧ -13 ≤ c.2 ∧ c.2 ≤ 0)
    (hfootBnext_bounds : ∀ c ∈ footBnext,
      -3 ≤ c.1 ∧ c.1 ≤ 3 ∧ -13 ≤ c.2 ∧ c.2 ≤ 0)
    (hprofB_bounds : ∀ c ∈ profB,
      wB ≤ c.1 ∧ c.1 ≤ 8 ∧ -13 ≤ c.2 ∧ c.2 ≤ -2)
    (hseg_bounds : ∀ c ∈ seg,
      -4 ≤ c.1 ∧ c.1 ≤ 8 ∧ -14 ≤ c.2 ∧ c.2 ≤ 0)
    (hwB : -3 ≤ wB) (hwBA : wB ≤ wA) (hwNext : wB = -sh + wNext)
    (hsh : 1 ≤ sh ∧ sh ≤ 3)
    (hsBpos : (run s nB).pos = (ax, ay - 12))
    (hsBdir : (run s nB).dir = dirB)
    (hsBfin : ∀ c ∈ footB,
      (run s nB).col (ax + c.1, ay + c.2) = decide (c ∈ finB))
    (hsvis : ∀ i, i < nB → ∃ d ∈ footB,
      (run s i).pos = (ax + d.1, ay + d.2))
    (htBpos : (run t 96).pos = (ax, ay - 12))
    (htBdir : (run t 96).dir = dirB)
    (htBfin : ∀ c ∈ footR,
      (run t 96).col (ax + c.1, ay + c.2) = decide (c ∈ finR))
    (htvis : ∀ i, i < 96 → ∃ d ∈ footR,
      (run t i).pos = (ax + d.1, ay + d.2))
    (hendpos : (run (run t 96) L).pos = (ax - sh, ay))
    (henddir : (run (run t 96) L).dir = dirN)
    (hloc : ∀ i, i < L → ay - 13 ≤ (run (run t 96) i).pos.2 →
      (run (run t 96) i).pos.2 ≤ ay - 2 →
      ((run (run t 96) i).pos.1 - ax,
        (run (run t 96) i).pos.2 - ay) ∈ seg ∨
        -263 ≤ (run (run t 96) i).pos.1)
    (hrefnextB : ∀ c ∈ footBnext,
      (run (run t 96) L).col ((ax - sh) + c.1, ay + c.2) =
        tplRnext.col c) :
    (run (run s nB) L).pos = (ax - sh, ay) ∧
    (run (run s nB) L).dir = dirN ∧
    (∀ c ∈ footBnext,
      (run (run s nB) L).col ((ax - sh) + c.1, ay + c.2) =
        tplBnext.col c) ∧
    (∀ c, (run (run s nB) L).col c ≠ (run (run t 96) L).col c →
      ay - 13 ≤ c.2 ∧ c.2 ≤ ay - 2 ∧ (ax - sh) + wNext ≤ c.1 ∧
        c.1 ≤ -264) ∧
    (∀ c, -4 ≤ c.1 - (ax - sh) → c.1 - (ax - sh) ≤ 8 →
      -14 ≤ c.2 - ay → c.2 - ay ≤ 0 →
      ((run (run s nB) L).col c ≠ (run (run t 96) L).col c ↔
        (c.1 - (ax - sh), c.2 - ay) ∈ profAnext)) := by
  -- y-translate by d = -19 - ay so the anchor height becomes -19.
  obtain ⟨d, hd⟩ : ∃ d : Int, d = -19 - ay := ⟨-19 - ay, rfl⟩
  have hcolS : ∀ x y : Int,
      (shiftState (0, d) s).col (x, y + d) = s.col (x, y) :=
    fun x y => shift_col_at s d x y
  have hcolT : ∀ x y : Int,
      (shiftState (0, d) t).col (x, y + d) = t.col (x, y) :=
    fun x y => shift_col_at t d x y
  have htpl' : ∀ c ∈ footB,
      (shiftState (0, d) s).col (ax + c.1, -19 + c.2) = tplB.col c := by
    intro c hc
    have e : -19 + c.2 = (ay + c.2) + d := by omega
    rw [e, hcolS]; exact htpl c hc
  have href' : ∀ c ∈ footR,
      (shiftState (0, d) t).col (ax + c.1, -19 + c.2) = tplR.col c := by
    intro c hc
    have e : -19 + c.2 = (ay + c.2) + d := by omega
    rw [e, hcolT]; exact href c hc
  have hcont' : ∀ c, (shiftState (0, d) s).col c ≠
        (shiftState (0, d) t).col c →
      -32 ≤ c.2 ∧ c.2 ≤ -21 ∧ ax + wA ≤ c.1 ∧ c.1 ≤ -264 := by
    intro c hc
    have hc' : s.col (c.1, c.2 - d) ≠ t.col (c.1, c.2 - d) := by
      have e1 : (shiftState (0, d) s).col c = s.col (c.1, c.2 - d) := by
        show s.col (c.1 - 0, c.2 - d) = s.col (c.1, c.2 - d)
        rw [show c.1 - 0 = c.1 by omega]
      have e2 : (shiftState (0, d) t).col c = t.col (c.1, c.2 - d) := by
        show t.col (c.1 - 0, c.2 - d) = t.col (c.1, c.2 - d)
        rw [show c.1 - 0 = c.1 by omega]
      rw [e1, e2] at hc; exact hc
    obtain ⟨g1, g2, g3, g4⟩ := hcont (c.1, c.2 - d) hc'
    exact ⟨by omega, by omega, g3, g4⟩
  have hprof' : ∀ c, -4 ≤ c.1 - ax → c.1 - ax ≤ 8 →
      -14 ≤ c.2 + 19 → c.2 + 19 ≤ 0 →
      ((shiftState (0, d) s).col c ≠ (shiftState (0, d) t).col c ↔
        (c.1 - ax, c.2 + 19) ∈ profA) := by
    intro c h1 h2 h3 h4
    have e1 : (shiftState (0, d) s).col c = s.col (c.1, c.2 - d) := by
      show s.col (c.1 - 0, c.2 - d) = s.col (c.1, c.2 - d)
      rw [show c.1 - 0 = c.1 by omega]
    have e2 : (shiftState (0, d) t).col c = t.col (c.1, c.2 - d) := by
      show t.col (c.1 - 0, c.2 - d) = t.col (c.1, c.2 - d)
      rw [show c.1 - 0 = c.1 by omega]
    rw [e1, e2]
    have h := hprof (c.1, c.2 - d) h1 h2 (by omega) (by omega)
    have e3 : ((c.1, c.2 - d).1 - ax, (c.1, c.2 - d).2 - ay) =
        (c.1 - ax, c.2 + 19) := Prod.ext rfl (by omega)
    rw [e3] at h; exact h
  have hsBpos' : (run (shiftState (0, d) s) nB).pos = (ax, -31) := by
    rw [run_shift_pos_at, hsBpos]
    exact Prod.ext rfl (by omega)
  have htBpos' : (run (shiftState (0, d) t) 96).pos = (ax, -31) := by
    rw [run_shift_pos_at, htBpos]
    exact Prod.ext rfl (by omega)
  have hsBfin' : ∀ c ∈ footB,
      (run (shiftState (0, d) s) nB).col (ax + c.1, -19 + c.2) =
        decide (c ∈ finB) := by
    intro c hc
    have e : -19 + c.2 = (ay + c.2) + d := by omega
    rw [e, run_shift_col_at]; exact hsBfin c hc
  have htBfin' : ∀ c ∈ footR,
      (run (shiftState (0, d) t) 96).col (ax + c.1, -19 + c.2) =
        decide (c ∈ finR) := by
    intro c hc
    have e : -19 + c.2 = (ay + c.2) + d := by omega
    rw [e, run_shift_col_at]; exact htBfin c hc
  have hsvis' : ∀ i, i < nB → ∃ e ∈ footB,
      (run (shiftState (0, d) s) i).pos = (ax + e.1, -19 + e.2) := by
    intro i hi
    obtain ⟨e, he, hpos⟩ := hsvis i hi
    refine ⟨e, he, ?_⟩
    rw [run_shift_pos_at, hpos]
    exact Prod.ext rfl (by omega)
  have htvis' : ∀ i, i < 96 → ∃ e ∈ footR,
      (run (shiftState (0, d) t) i).pos = (ax + e.1, -19 + e.2) := by
    intro i hi
    obtain ⟨e, he, hpos⟩ := htvis i hi
    refine ⟨e, he, ?_⟩
    rw [run_shift_pos_at, hpos]
    exact Prod.ext rfl (by omega)
  have hendpos' : (run (run (shiftState (0, d) t) 96) L).pos =
      (ax - sh, -19) := by
    rw [run_run_shift_pos_at, hendpos]
    exact Prod.ext rfl (by omega)
  have henddir' : (run (run (shiftState (0, d) t) 96) L).dir = dirN := by
    rw [run_run_shift_dir_at]; exact henddir
  have hloc' : ∀ i, i < L →
      -32 ≤ (run (run (shiftState (0, d) t) 96) i).pos.2 →
      (run (run (shiftState (0, d) t) 96) i).pos.2 ≤ -21 →
      ((run (run (shiftState (0, d) t) 96) i).pos.1 - ax,
        (run (run (shiftState (0, d) t) 96) i).pos.2 + 19) ∈ seg ∨
        -263 ≤ (run (run (shiftState (0, d) t) 96) i).pos.1 := by
    intro i hi h1 h2
    have hposeq : (run (run (shiftState (0, d) t) 96) i).pos =
        ((run (run t 96) i).pos.1, (run (run t 96) i).pos.2 + d) := by
      exact run_run_shift_pos_at _ _ _ _
    rw [hposeq] at h1 h2 ⊢
    rcases hloc i hi (by omega) (by omega) with hseg | heast
    · left
      have e : ((run (run t 96) i).pos.1 - ax,
          (run (run t 96) i).pos.2 + d + 19) =
          ((run (run t 96) i).pos.1 - ax,
            (run (run t 96) i).pos.2 - ay) :=
        Prod.ext rfl (by omega)
      rw [e]; exact hseg
    · right; exact heast
  have hrefnextB' : ∀ c ∈ footBnext,
      (run (run (shiftState (0, d) t) 96) L).col
          ((ax - sh) + c.1, -19 + c.2) = tplRnext.col c := by
    intro c hc
    have e : -19 + c.2 = (ay + c.2) + d := by omega
    rw [e, run_run_shift_col_at]
    exact hrefnextB c hc
  have hsBdir' : (run (shiftState (0, d) s) nB).dir = dirB := by
    rw [run_shift_dir_at]; exact hsBdir
  have htBdir' : (run (shiftState (0, d) t) 96).dir = dirB := by
    rw [run_shift_dir_at]; exact htBdir
  obtain ⟨hpos', hdir', htpl', hcont'', hprof''⟩ := lap_step_core
    (s := shiftState (0, d) s) (t := shiftState (0, d) t)
    hax htpl' href' hcont' hprof'
    hrInit hbInit hbFin hrFin htable hrestore hprofShift hsegDisjoint
    hfootB_bounds hfootR_bounds hfootBnext_bounds hprofB_bounds
    hseg_bounds hwB hwBA hwNext hsh
    hsBpos' hsBdir' hsBfin' hsvis'
    htBpos' htBdir' htBfin' htvis'
    hendpos' henddir' hloc' hrefnextB'
  -- translate the conclusion back
  have hpos_eq : (run (run (shiftState (0, d) s) nB) L).pos =
      ((run (run s nB) L).pos.1, (run (run s nB) L).pos.2 + d) := by
    exact run_run_shift_pos_at _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpos_eq] at hpos'
    have h1 : (run (run s nB) L).pos.1 = ax - sh := by
      have := congrArg Prod.fst hpos'; simpa using this
    have h2 : (run (run s nB) L).pos.2 = ay := by
      have := congrArg Prod.snd hpos'; simp at this; omega
    exact Prod.ext h1 h2
  · have e : (run (run (shiftState (0, d) s) nB) L).dir =
        (run (run s nB) L).dir := by
      exact run_run_shift_dir_at _ _ _ _
    rw [e] at hdir'; exact hdir'
  · intro c hc
    have h := htpl' c hc
    have e : -19 + c.2 = (ay + c.2) + d := by omega
    rw [e, run_run_shift_col_at] at h
    exact h
  · intro c hc
    have hc' : (run (run (shiftState (0, d) s) nB) L).col (c.1, c.2 + d) ≠
        (run (run (shiftState (0, d) t) 96) L).col (c.1, c.2 + d) := by
      rw [run_run_shift_col_at, run_run_shift_col_at]
      exact hc
    obtain ⟨g1, g2, g3, g4⟩ := hcont'' (c.1, c.2 + d) hc'
    exact ⟨by omega, by omega, g3, g4⟩
  · intro c h1 h2 h3 h4
    have h := hprof'' (c.1, c.2 + d) h1 h2 (by omega) (by omega)
    have e1 : (run (run (shiftState (0, d) s) nB) L).col (c.1, c.2 + d) =
        (run (run s nB) L).col c := by
      rw [run_run_shift_col_at]
    have e2 : (run (run (shiftState (0, d) t) 96) L).col (c.1, c.2 + d) =
        (run (run t 96) L).col c := by
      rw [run_run_shift_col_at]
    rw [e1, e2] at h
    have e3 : ((c.1, c.2 + d).1 - (ax - sh), (c.1, c.2 + d).2 + 19) =
        (c.1 - (ax - sh), c.2 - ay) := Prod.ext rfl (by omega)
    rw [e3] at h; exact h

/-! ## Anchor invariants and segment premises at height ay -/

/-- Even anchor invariant at anchor `(ax,ay)` dir 3: branch/ref
templates, diff contained in band `y[ay-13,ay-2]`, `x[ax,-264]`,
D profile `profA88` in the window relative to `(ax,ay)`.
At `ay=-19` this is v210 `Inv88`; at `ay=-35` it is the south
dy=-16 slot invariant (finite check class C, see header). -/
structure Inv88At (s t : State) (ax ay : Int) : Prop where
  hspos : s.pos = (ax, ay)
  htpos : t.pos = (ax, ay)
  hsdir : s.dir = 3
  htdir : t.dir = 3
  hax : ax ≤ -276
  htpl : ∀ c ∈ foot88, s.col (ax + c.1, ay + c.2) = tpl88.col c
  href : ∀ c ∈ footRef88, t.col (ax + c.1, ay + c.2) = tplRef88.col c
  hcont : ∀ c, s.col c ≠ t.col c →
    ay - 13 ≤ c.2 ∧ c.2 ≤ ay - 2 ∧ ax ≤ c.1 ∧ c.1 ≤ -264
  hprof : ∀ c, -4 ≤ c.1 - ax → c.1 - ax ≤ 8 →
    -14 ≤ c.2 - ay → c.2 - ay ≤ 0 →
    (s.col c ≠ t.col c ↔ (c.1 - ax, c.2 - ay) ∈ profA88)

/-- Odd anchor invariant at `(ax,ay)` dir 0 (152 template). -/
structure Inv152At (s t : State) (ax ay : Int) : Prop where
  hspos : s.pos = (ax, ay)
  htpos : t.pos = (ax, ay)
  hsdir : s.dir = 0
  htdir : t.dir = 0
  hax : ax ≤ -277
  htpl : ∀ c ∈ foot152, s.col (ax + c.1, ay + c.2) = tpl152.col c
  href : ∀ c ∈ footRef152, t.col (ax + c.1, ay + c.2) = tplRef152.col c
  hcont : ∀ c, s.col c ≠ t.col c →
    ay - 13 ≤ c.2 ∧ c.2 ≤ ay - 2 ∧ ax - 1 ≤ c.1 ∧ c.1 ≤ -264
  hprof : ∀ c, -4 ≤ c.1 - ax → c.1 - ax ≤ 8 →
    -14 ≤ c.2 - ay → c.2 - ay ≤ 0 →
    (s.col c ≠ t.col c ↔ (c.1 - ax, c.2 - ay) ∈ profA152)

/-- Segment premise at height ay, even -> odd: reference segment of
length `L` from B state `tB` ends at `(ax-1,ay)` dir 0, band visits
localised to seg88 or `x >= -263`, reference template at next anchor.
External lap-word content, NOT proved here (D in general; finite
j=0 check for ay=-35 is class C). -/
structure SegPrem88At (tB : State) (ax ay : Int) (L : Nat) : Prop where
  endpos : (run tB L).pos = (ax - 1, ay)
  enddir : (run tB L).dir = 0
  loc : ∀ i, i < L → ay - 13 ≤ (run tB i).pos.2 →
    (run tB i).pos.2 ≤ ay - 2 →
    ((run tB i).pos.1 - ax, (run tB i).pos.2 - ay) ∈ seg88 ∨
      -263 ≤ (run tB i).pos.1
  refnext : ∀ c ∈ footRef152,
    (run tB L).col ((ax - 1) + c.1, ay + c.2) = tplRef152.col c
  refnextB : ∀ c ∈ foot152,
    (run tB L).col ((ax - 1) + c.1, ay + c.2) = tplRef152.col c

/-- Segment premise at height ay, odd -> even (next anchor ax-3). -/
structure SegPrem152At (tB : State) (ax ay : Int) (L : Nat) : Prop where
  endpos : (run tB L).pos = (ax - 3, ay)
  enddir : (run tB L).dir = 3
  loc : ∀ i, i < L → ay - 13 ≤ (run tB i).pos.2 →
    (run tB i).pos.2 ≤ ay - 2 →
    ((run tB i).pos.1 - ax, (run tB i).pos.2 - ay) ∈ seg152 ∨
      -263 ≤ (run tB i).pos.1
  refnext : ∀ c ∈ footRef88,
    (run tB L).col ((ax - 3) + c.1, ay + c.2) = tplRef88.col c
  refnextB : ∀ c ∈ foot88,
    (run tB L).col ((ax - 3) + c.1, ay + c.2) = tplRef88.col c

set_option maxRecDepth 100000 in
theorem step88At {s t : State} {ax ay : Int} {L : Nat}
    (h : Inv88At s t ax ay) (hseg : SegPrem88At (run t 96) ax ay L) :
    Inv152At (run (run s 88) L) (run (run t 96) L) (ax - 1) ay := by
  obtain ⟨hspos, htpos, hsdir, htdir, hax, htpl, href, hcont, hprof⟩ := h
  obtain ⟨hendpos, henddir, hloc, hrefnext, hrefnextB⟩ := hseg
  obtain ⟨hsBpos, hsBdir, hsBfin⟩ := detour88 s (ax, ay) hspos hsdir htpl
  obtain ⟨htBpos, htBdir, htBfin⟩ :=
    detourRef88 t (ax, ay) htpos htdir href
  have hsvis : ∀ i, i < 88 → ∃ e ∈ foot88,
      (run s i).pos = (ax + e.1, ay + e.2) := by
    intro i hi
    refine ⟨(run tpl88 i).pos, tpl88_visited_subset i hi, ?_⟩
    exact visited_transfer rfl tpl88_visited_subset s (ax, ay)
      hspos hsdir htpl i (by omega)
  have htvis : ∀ i, i < 96 → ∃ e ∈ footRef88,
      (run t i).pos = (ax + e.1, ay + e.2) := by
    intro i hi
    refine ⟨(run tplRef88 i).pos, tplRef88_visited_subset i hi, ?_⟩
    exact visited_transfer rfl tplRef88_visited_subset t (ax, ay)
      htpos htdir href i (by omega)
  obtain ⟨hpos', hdir', htpl', hcont', hprof'⟩ := lap_step_core_at
    (s := s) (t := t) (ax := ax) (ay := ay) (L := L)
    (sh := 1) (wA := 0) (wB := -2) (wNext := -1)
    (dirB := 3) (dirN := 0) (nB := 88)
    (footB := foot88) (footR := footRef88) (footBnext := foot152)
    (profA := profA88) (profB := profB88)
    (profAnext := profA152) (seg := seg88) (finB := finBlacks88)
    (finR := finRef88) (tplB := tpl88) (tplR := tplRef88)
    (tplBnext := tpl152) (tplRnext := tplRef152)
    (rInit := rInit88) (bInit := bInit88) (bFin := bFin88)
    (rFin := rFin88)
    hax htpl href
    (fun c hc => by obtain ⟨a, b, cc, dd⟩ := hcont c hc
                    exact ⟨a, b, by omega, dd⟩)
    hprof
    (fun c => rfl) (fun c => rfl) (fun c => rfl) (fun c => rfl)
    table88 restore152 profShift88 segDisjoint88
    foot88_bounds footRef88_bounds foot152_bounds profB88_bounds
    seg88_bounds (by omega) (by omega) (by omega) (by omega)
    hsBpos hsBdir hsBfin hsvis htBpos htBdir htBfin htvis
    hendpos henddir hloc hrefnextB
  exact ⟨hpos', hendpos, hdir', henddir, by omega, htpl', hrefnext,
    fun c hc => by obtain ⟨a, b, cc, dd⟩ := hcont' c hc
                   exact ⟨a, b, by omega, dd⟩, hprof'⟩

set_option maxRecDepth 100000 in
theorem step152At {s t : State} {ax ay : Int} {L : Nat}
    (h : Inv152At s t ax ay) (hseg : SegPrem152At (run t 96) ax ay L) :
    Inv88At (run (run s 152) L) (run (run t 96) L) (ax - 3) ay := by
  obtain ⟨hspos, htpos, hsdir, htdir, hax, htpl, href, hcont, hprof⟩ := h
  obtain ⟨hendpos, henddir, hloc, hrefnext, hrefnextB⟩ := hseg
  have hdx3 : s.col (ax + 3, ay - 11) = false ∧
      s.col (ax + 3, ay - 10) = false ∧
      s.col (ax + 3, ay - 5) = false ∧
      s.col (ax + 3, ay - 4) = false := by
    obtain ⟨w1, w2, w3, w4⟩ := tpl152_dx3_white
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hh := htpl (3, -11) (by decide)
      rw [w1] at hh
      have e : ay + -11 = ay - 11 := by omega
      rw [e] at hh; exact hh
    · have hh := htpl (3, -10) (by decide)
      rw [w2] at hh
      have e : ay + -10 = ay - 10 := by omega
      rw [e] at hh; exact hh
    · have hh := htpl (3, -5) (by decide)
      rw [w3] at hh
      have e : ay + -5 = ay - 5 := by omega
      rw [e] at hh; exact hh
    · have hh := htpl (3, -4) (by decide)
      rw [w4] at hh
      have e : ay + -4 = ay - 4 := by omega
      rw [e] at hh; exact hh
  obtain ⟨hsBpos, hsBdir, hsBfin⟩ := detour152 s (ax, ay) hspos hsdir
    (fun c hc _ => htpl c hc) hdx3
  obtain ⟨htBpos, htBdir, htBfin⟩ :=
    detourRef152 t (ax, ay) htpos htdir href
  have hsvis : ∀ i, i < 152 → ∃ e ∈ foot152,
      (run s i).pos = (ax + e.1, ay + e.2) := by
    intro i hi
    refine ⟨(run tpl152 i).pos, tpl152_visited_subset i hi, ?_⟩
    exact visited_transfer rfl tpl152_visited_subset s (ax, ay)
      hspos hsdir htpl i (by omega)
  have htvis : ∀ i, i < 96 → ∃ e ∈ footRef152,
      (run t i).pos = (ax + e.1, ay + e.2) := by
    intro i hi
    refine ⟨(run tplRef152 i).pos, tplRef152_visited_subset i hi, ?_⟩
    exact visited_transfer rfl tplRef152_visited_subset t (ax, ay)
      htpos htdir href i (by omega)
  obtain ⟨hpos', hdir', htpl', hcont', hprof'⟩ := lap_step_core_at
    (s := s) (t := t) (ax := ax) (ay := ay) (L := L)
    (sh := 3) (wA := -1) (wB := -3) (wNext := 0)
    (dirB := 0) (dirN := 3) (nB := 152)
    (footB := foot152) (footR := footRef152) (footBnext := foot88)
    (profA := profA152) (profB := profB152)
    (profAnext := profA88) (seg := seg152) (finB := finBlacks152)
    (finR := finRef152) (tplB := tpl152) (tplR := tplRef152)
    (tplBnext := tpl88) (tplRnext := tplRef88)
    (rInit := rInit152) (bInit := bInit152) (bFin := bFin152)
    (rFin := rFin152)
    (by omega) htpl href
    (fun c hc => by obtain ⟨a, b, cc, dd⟩ := hcont c hc
                    exact ⟨a, b, by omega, dd⟩)
    hprof
    (fun c => rfl) (fun c => rfl) (fun c => rfl) (fun c => rfl)
    table152 restore88 profShift152 segDisjoint152
    foot152_bounds footRef152_bounds
    (fun c hc => by obtain ⟨a, b, cc, dd⟩ := foot88_bounds c hc
                    exact ⟨by omega, b, cc, dd⟩)
    profB152_bounds
    seg152_bounds (by omega) (by omega) (by omega) (by omega)
    hsBpos hsBdir hsBfin hsvis htBpos htBdir htBfin htvis
    hendpos henddir hloc hrefnextB
  exact ⟨hpos', hendpos, hdir', henddir, by omega, htpl', hrefnext,
    fun c hc => by obtain ⟨a, b, cc, dd⟩ := hcont' c hc
                   exact ⟨a, b, by omega, dd⟩, hprof'⟩

/-- Conditional copy permanence at anchor height `ay`: given the
initial Inv88At, the state recurrences (88/152 branch parts, 96/96
reference parts, common segment lengths), and SegPremAt at every lap,
the invariant holds at every even and odd anchor.  The initial
invariant and segment premises are the remaining D items for any
concrete south dy slot. -/
theorem copy_cycle_conditional_at {S T : Nat → State}
    {L88 L152 : Nat → Nat} {ax0 ay : Int}
    (h0 : Inv88At (S 0) (T 0) ax0 ay)
    (hS : ∀ j, S (j + 1) =
      run (run (run (run (S j) 88) (L88 j)) 152) (L152 j))
    (hT : ∀ j, T (j + 1) =
      run (run (run (run (T j) 96) (L88 j)) 96) (L152 j))
    (hseg88 : ∀ j, Inv88At (S j) (T j) (ax0 - 4 * (j : Int)) ay →
      SegPrem88At (run (T j) 96) (ax0 - 4 * (j : Int)) ay (L88 j))
    (hseg152 : ∀ j,
      Inv152At (run (run (S j) 88) (L88 j))
        (run (run (T j) 96) (L88 j)) (ax0 - 4 * (j : Int) - 1) ay →
      SegPrem152At (run (run (run (T j) 96) (L88 j)) 96)
        (ax0 - 4 * (j : Int) - 1) ay (L152 j)) :
    ∀ j, Inv88At (S j) (T j) (ax0 - 4 * (j : Int)) ay ∧
      Inv152At (run (run (S j) 88) (L88 j))
        (run (run (T j) 96) (L88 j)) (ax0 - 4 * (j : Int) - 1) ay := by
  intro j
  induction j with
  | zero =>
    have h0' : Inv88At (S 0) (T 0) (ax0 - 4 * ((0 : Nat) : Int)) ay := by
      simpa using h0
    exact ⟨h0', step88At h0' (hseg88 0 h0')⟩
  | succ j ih =>
    obtain ⟨hEven, hOdd⟩ := ih
    have hNext : Inv88At (S (j + 1)) (T (j + 1))
        (ax0 - 4 * ((j + 1 : Nat) : Int)) ay := by
      have hstep := step152At hOdd (hseg152 j hOdd)
      rw [hS j, hT j]
      have heq : ax0 - 4 * ((j + 1 : Nat) : Int) =
          (ax0 - 4 * (j : Int) - 1) - 3 := by
        omega
      rw [heq]
      exact hstep
    exact ⟨hNext, step88At hNext (hseg88 (j + 1) hNext)⟩

/-! ## Two-slot band separation -/

/-- Trace band of a slot written at south/north offset `dy`:
12 rows `y[-32+dy, -21+dy]`. -/
def bandY (dy : Int) (c : Cell) : Prop :=
  -32 + dy ≤ c.2 ∧ c.2 ≤ -21 + dy

/-- Bands of height 12 with slot spacing at least 12 are disjoint.
Spacing exactly 12 makes them adjacent, still disjoint; spacing
4 or 8 overlaps (finite: both destroy the copy, class C). -/
theorem bandY_disjoint_of_spacing {dy1 dy2 : Int} {c : Cell}
    (hsp : dy1 + 12 ≤ dy2) (h1 : bandY dy1 c) (h2 : bandY dy2 c) :
    False := by
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  omega

theorem filter_length_add_of_disjoint {D1 D2 : Cell → Prop}
    [DecidablePred D1] [DecidablePred D2]
    (hdisj : ∀ c, D1 c → D2 c → False) :
    ∀ L : List Cell,
      (L.filter (fun c => decide (D1 c) || decide (D2 c))).length =
        (L.filter D1).length + (L.filter D2).length := by
  intro L
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases h1 : D1 a <;> by_cases h2 : D2 a
    · exact absurd h2 (fun h => hdisj a h1 h)
    · simp [h1, h2, ih] <;> omega
    · simp [h1, h2, ih] <;> omega
    · simp [h1, h2, ih] <;> omega

/-- Diff-count additivity: if the two diff predicates are contained
in their slot bands and the spacing is at least 12, the union diff
count over any finite cell list is the sum of the single counts. -/
theorem diff_count_additive_of_bands {dy1 dy2 : Int}
    {D1 D2 : Cell → Prop} [DecidablePred D1] [DecidablePred D2]
    (hsp : dy1 + 12 ≤ dy2)
    (h1 : ∀ c, D1 c → bandY dy1 c)
    (h2 : ∀ c, D2 c → bandY dy2 c)
    (L : List Cell) :
    (L.filter (fun c => decide (D1 c) || decide (D2 c))).length =
      (L.filter D1).length + (L.filter D2).length :=
  filter_length_add_of_disjoint
    (fun c hc1 hc2 =>
      bandY_disjoint_of_spacing hsp (h1 c hc1) (h2 c hc2)) L

/-- Xor superposition: if single-slot boards are the reference board
xored with their diff predicates, the combined board is the xor of
both, and the diff predicates are disjoint, then the combined diff
predicate is exactly the union. -/
theorem combined_diff_eq_union {t s12 : State} {D1 D2 : Cell → Prop}
    [DecidablePred D1] [DecidablePred D2]
    (h12 : ∀ c, s12.col c =
      xor (t.col c) (xor (decide (D1 c)) (decide (D2 c))))
    (hdisj : ∀ c, D1 c → D2 c → False) :
    ∀ c, (s12.col c ≠ t.col c ↔ D1 c ∨ D2 c) := by
  intro c
  rw [h12 c]
  by_cases h1 : D1 c <;> by_cases h2 : D2 c
  · exact absurd h2 (fun h => hdisj c h1 h)
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Two-band segment coupling: a reference segment visiting neither
diff set couples the combined branch exactly (wraps v210
`segment_couple` with D = D1 ∪ D2). -/
theorem segment_couple_two {s t : State} {D1 D2 : Cell → Prop}
    {n : Nat}
    (hpos : s.pos = t.pos) (hdir : s.dir = t.dir)
    (hagree : ∀ c, ¬ (D1 c ∨ D2 c) → s.col c = t.col c)
    (hnever1 : ∀ i, i < n → ¬ D1 (run t i).pos)
    (hnever2 : ∀ i, i < n → ¬ D2 (run t i).pos) :
    (run s n).pos = (run t n).pos ∧ (run s n).dir = (run t n).dir ∧
    (∀ c, ¬ (D1 c ∨ D2 c) → (run s n).col c = (run t n).col c) ∧
    (∀ c, (D1 c ∨ D2 c) → (run s n).col c = s.col c ∧
      (run t n).col c = t.col c) :=
  segment_couple hpos hdir hagree
    (fun i hi h => by
      rcases h with h | h
      · exact hnever1 i hi h
      · exact hnever2 i hi h)

/-- Delay (lap-excess) additivity given an explicit disjoint-detour
segment split: the lap decomposes into segment A (detour 1, excess
e1), segment B (detour 2, excess e2) and a common rest.  The split
length equations are the premises a SegPrem-style localisation must
supply; excesses are signed (e.g. -8/+56 per lap for one slot). -/
theorem lap_excess_additive_of_split
    {a b r e1 e2 refLap single1 single2 combined : Int}
    (href : refLap = a + b + r)
    (h1 : single1 = (a + e1) + b + r)
    (h2 : single2 = a + (b + e2) + r)
    (h12 : combined = (a + e1) + (b + e2) + r) :
    combined - refLap = e1 + e2 ∧
    combined - single1 = e2 ∧
    combined - single2 = e1 := by
  refine ⟨by omega, by omega, by omega⟩

/-- Assembled two-slot additivity under explicit premises: spacing
>= 12, diff predicates band-contained, combined board = xor
superposition, and the disjoint-detour lap split.  Conclusions:
combined diff predicate = union, diff count over any finite list
adds, lap excess adds.  Premise discharge for the actual trajectory
at every lap remains D (spacing 12/16 finite check: class C). -/
theorem two_slot_additive {dy1 dy2 : Int} {t s12 : State}
    {D1 D2 : Cell → Prop} [DecidablePred D1] [DecidablePred D2]
    {a b r e1 e2 refLap single1 single2 combined : Int}
    (hsp : dy1 + 12 ≤ dy2)
    (h1 : ∀ c, D1 c → bandY dy1 c)
    (h2 : ∀ c, D2 c → bandY dy2 c)
    (h12 : ∀ c, s12.col c =
      xor (t.col c) (xor (decide (D1 c)) (decide (D2 c))))
    (href : refLap = a + b + r)
    (hs1 : single1 = (a + e1) + b + r)
    (hs2 : single2 = a + (b + e2) + r)
    (hc12 : combined = (a + e1) + (b + e2) + r)
    (L : List Cell) :
    (∀ c, (s12.col c ≠ t.col c ↔ D1 c ∨ D2 c)) ∧
    (L.filter (fun c => decide (D1 c) || decide (D2 c))).length =
      (L.filter D1).length + (L.filter D2).length ∧
    combined - refLap = e1 + e2 := by
  have hdisj : ∀ c, D1 c → D2 c → False :=
    fun c hc1 hc2 =>
      bandY_disjoint_of_spacing hsp (h1 c hc1) (h2 c hc2)
  exact ⟨combined_diff_eq_union h12 hdisj,
    diff_count_additive_of_bands hsp h1 h2 L,
    (lap_excess_additive_of_split href hs1 hs2 hc12).1⟩

#print axioms lap_step_core_at
#print axioms step88At
#print axioms step152At
#print axioms copy_cycle_conditional_at
#print axioms bandY_disjoint_of_spacing
#print axioms diff_count_additive_of_bands
#print axioms combined_diff_eq_union
#print axioms segment_couple_two
#print axioms lap_excess_additive_of_split
#print axioms two_slot_additive
end V214CopyDy
