import GWMemoir.General.DomainCompactnessCapping
import GWMemoir.General.DomainCompactnessGluing

/-!
# Cutting a noded surface along annuli: the gluing data

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.2: a tool for the
compactness of the space of stable noded surfaces.  Let `(S, j, M, D)` be a noded surface with a small disk
structure and finitely many disjoint embedded annuli `{s_e² < |v_e| < 1}` which do not meet the discs and the
marked points.  The surface `S` is cut along the circles `|v_e| = s_e`, and every one of the `2n` ends is
closed by a disc, with the coordinate `v_e`, respectively `s_e² / v_e`.

* `NeckSystem Y n`: the annuli, with the small disk structure.
* `NeckSystem.endChart`, `NeckSystem.capChart`: the coordinates of the ends and of the discs.
* **`NeckSystem.capData`**: the gluing data on `S ⊔ S²`; the discs lie in `S²`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir.General

variable {m n : ℕ}

/-- **Finitely many disjoint annuli in a noded surface**, away from the discs of a small disk structure and
from the marked points. -/
structure NeckSystem (Y : NodalSurface m) (n : ℕ) where
  𝒟 : SmallDiskStructure Y
  v : Fin n → OpenPartialHomeomorph Y.S ℂ
  hol : ∀ e, P1soHolChart Y (v e)
  s : Fin n → ℝ
  s_pos : ∀ e, 0 < s e
  s_lt : ∀ e, s e < 1 / 2
  target : ∀ e, (v e).target = {z | s e ^ 2 < ‖z‖ ∧ ‖z‖ < 1}
  disjoint : ∀ e e', e ≠ e' → Disjoint (v e).source (v e').source
  off_disks : ∀ x e, Disjoint (𝒟.cdisk x 1) (v e).source
  off_marked : ∀ i e, Y.marked i ∉ (v e).source

/-- The ends: the outer and the inner end of every annulus. -/
abbrev NeckEnd (n : ℕ) : Type := Fin n × Bool

/-- The other end of the same annulus. -/
def NeckEnd.other (i : NeckEnd n) : NeckEnd n := (i.1, !i.2)

lemma NeckEnd.other_other (i : NeckEnd n) : i.other.other = i := by simp [NeckEnd.other]

lemma NeckEnd.other_ne (i : NeckEnd n) : i.other ≠ i := fun h => by
  have := congrArg Prod.snd h
  simp [NeckEnd.other] at this

namespace NeckSystem

variable {Y : NodalSurface m} (𝔑 : NeckSystem Y n)

lemma sq_lt (e : Fin n) : 𝔑.s e ^ 2 < 𝔑.s e := by nlinarith [𝔑.s_pos e, 𝔑.s_lt e]

lemma s_lt_one (e : Fin n) : 𝔑.s e < 1 := (𝔑.s_lt e).trans (by norm_num)

/-- The parameter `v` of the point with the coordinate `w` at an end: `w`, or `s² / w`. -/
def flip (i : NeckEnd n) (w : ℂ) : ℂ := if i.2 then w else (𝔑.s i.1 ^ 2 : ℝ) / w

variable {𝔑} {i i' : NeckEnd n} {w : ℂ} {e : Fin n}

lemma norm_sq_div (e : Fin n) (w : ℂ) : ‖((𝔑.s e ^ 2 : ℝ) : ℂ) / w‖ = 𝔑.s e ^ 2 / ‖w‖ := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

lemma flip_mem (h1 : 𝔑.s i.1 ^ 2 < ‖w‖) (h2 : ‖w‖ < 1) :
    𝔑.s i.1 ^ 2 < ‖𝔑.flip i w‖ ∧ ‖𝔑.flip i w‖ < 1 := by
  unfold flip
  split_ifs
  · exact ⟨h1, h2⟩
  · have h0 := (pow_pos (𝔑.s_pos i.1) 2).trans h1
    rw [norm_sq_div]
    exact ⟨by rw [lt_div_iff₀ h0]; nlinarith [pow_pos (𝔑.s_pos i.1) 2], (div_lt_one h0).2 h1⟩

lemma flip_flip (_ : w ≠ 0) : 𝔑.flip i (𝔑.flip i w) = w := by
  have h0 : ((𝔑.s i.1 ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (𝔑.s_pos i.1) 2).ne'
  unfold flip
  split_ifs
  · rfl
  · rw [div_div_cancel₀ h0]

lemma ne_zero_of_lt (h : 𝔑.s e ^ 2 < ‖w‖) : w ≠ 0 :=
  norm_pos_iff.1 ((pow_pos (𝔑.s_pos e) 2).trans h)

lemma analyticAt_flip (h : w ≠ 0) : AnalyticAt ℂ (𝔑.flip i) w := by
  by_cases hi : i.2
  · exact analyticAt_id.congr (Eventually.of_forall fun z => by simp [flip, hi])
  · exact ((analyticAt_const (v := ((𝔑.s i.1 ^ 2 : ℝ) : ℂ))).div analyticAt_id h).congr
      (Eventually.of_forall fun z => by simp [flip, hi])

variable (𝔑) in
/-- The point of `S` with the coordinate `w` at an end. -/
def endPt (i : NeckEnd n) (w : ℂ) : Y.S := (𝔑.v i.1).symm (𝔑.flip i w)

lemma flip_mem_target (h1 : 𝔑.s i.1 ^ 2 < ‖w‖) (h2 : ‖w‖ < 1) : 𝔑.flip i w ∈ (𝔑.v i.1).target := by
  rw [𝔑.target]; exact flip_mem h1 h2

lemma endPt_mem (h1 : 𝔑.s i.1 ^ 2 < ‖w‖) (h2 : ‖w‖ < 1) : 𝔑.endPt i w ∈ (𝔑.v i.1).source :=
  (𝔑.v i.1).map_target (flip_mem_target h1 h2)

lemma v_endPt (h1 : 𝔑.s i.1 ^ 2 < ‖w‖) (h2 : ‖w‖ < 1) : 𝔑.v i.1 (𝔑.endPt i w) = 𝔑.flip i w :=
  (𝔑.v i.1).right_inv (flip_mem_target h1 h2)

lemma holInto_endPt (h1 : 𝔑.s i.1 ^ 2 < ‖w‖) (h2 : ‖w‖ < 1) : HolInto Y (𝔑.endPt i) w :=
  HolInto.of_chart (𝔑.hol i.1) (analyticAt_flip (ne_zero_of_lt h1)) (flip_mem_target h1 h2)

lemma endPt_injOn : InjOn (𝔑.endPt i) {w | 𝔑.s i.1 ^ 2 < ‖w‖ ∧ ‖w‖ < 1} := by
  intro w hw w' hw' h
  have h1 : 𝔑.flip i w = 𝔑.flip i w' := by rw [← v_endPt hw.1 hw.2, h, v_endPt hw'.1 hw'.2]
  rw [← flip_flip (𝔑 := 𝔑) (i := i) (ne_zero_of_lt hw.1), h1, flip_flip (ne_zero_of_lt hw'.1)]

/-- Every point of an annulus is given by its coordinate at an end. -/
lemma endPt_v (i : NeckEnd n) {p : Y.S} (hp : p ∈ (𝔑.v i.1).source) :
    𝔑.endPt i (𝔑.flip i (𝔑.v i.1 p)) = p := by
  have h1 := (𝔑.v i.1).map_source hp
  rw [𝔑.target] at h1
  rw [endPt, flip_flip (ne_zero_of_lt h1.1), (𝔑.v i.1).left_inv hp]

/-! ## 1. The coordinates at the ends -/

private lemma isOpen_ann (a : ℝ) : IsOpen {w : ℂ | a < ‖w‖ ∧ ‖w‖ < 1} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private lemma exists_endChart (i : NeckEnd n) :
    ∃ φ : OpenPartialHomeomorph Y.S ℂ, P1soHolChart Y φ ∧
      φ.target = {w | 𝔑.s i.1 < ‖w‖ ∧ ‖w‖ < 1} ∧
      φ.source = 𝔑.endPt i '' {w | 𝔑.s i.1 < ‖w‖ ∧ ‖w‖ < 1} ∧
      (∀ z, φ.symm z = 𝔑.endPt i z) ∧ ∀ z ∈ {w : ℂ | 𝔑.s i.1 < ‖w‖ ∧ ‖w‖ < 1}, φ (𝔑.endPt i z) = z :=
  exists_holChart_of_injOn (O := {w | 𝔑.s i.1 < ‖w‖ ∧ ‖w‖ < 1}) (isOpen_ann _)
    (fun _ hz => holInto_endPt ((𝔑.sq_lt _).trans hz.1) hz.2)
    ((endPt_injOn (𝔑 := 𝔑) (i := i)).mono fun _ hz => And.intro ((𝔑.sq_lt _).trans hz.1) hz.2)

variable (𝔑) in
/-- The coordinate at an end, with values in `{s < |w| < 1}`. -/
def endChart (i : NeckEnd n) : OpenPartialHomeomorph Y.S ℂ := (exists_endChart (𝔑 := 𝔑) i).choose

lemma endChart_hol (i : NeckEnd n) : P1soHolChart Y (𝔑.endChart i) := (exists_endChart i).choose_spec.1

lemma endChart_target (i : NeckEnd n) : (𝔑.endChart i).target = {w | 𝔑.s i.1 < ‖w‖ ∧ ‖w‖ < 1} :=
  (exists_endChart i).choose_spec.2.1

lemma endChart_source (i : NeckEnd n) :
    (𝔑.endChart i).source = 𝔑.endPt i '' {w | 𝔑.s i.1 < ‖w‖ ∧ ‖w‖ < 1} :=
  (exists_endChart i).choose_spec.2.2.1

lemma endChart_symm (i : NeckEnd n) (z : ℂ) : (𝔑.endChart i).symm z = 𝔑.endPt i z :=
  (exists_endChart i).choose_spec.2.2.2.1 z

lemma endChart_endPt (h1 : 𝔑.s i.1 < ‖w‖) (h2 : ‖w‖ < 1) : 𝔑.endChart i (𝔑.endPt i w) = w :=
  (exists_endChart i).choose_spec.2.2.2.2 w ⟨h1, h2⟩

lemma endChart_source_subset (i : NeckEnd n) : (𝔑.endChart i).source ⊆ (𝔑.v i.1).source := by
  rw [endChart_source]
  rintro _ ⟨w, hw, rfl⟩
  exact endPt_mem ((𝔑.sq_lt _).trans hw.1) hw.2

lemma mem_endChart_iff {p : Y.S} (hp : p ∈ (𝔑.v i.1).source) :
    p ∈ (𝔑.endChart i).source ↔ 𝔑.s i.1 < ‖𝔑.flip i (𝔑.v i.1 p)‖ := by
  have h1 := (𝔑.v i.1).map_source hp
  rw [𝔑.target] at h1
  rw [endChart_source]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [v_endPt ((𝔑.sq_lt _).trans hw.1) hw.2, flip_flip (ne_zero_of_lt ((𝔑.sq_lt _).trans hw.1))]
    exact hw.1
  · exact fun h => ⟨_, ⟨h, (flip_mem h1.1 h1.2).2⟩, endPt_v i hp⟩

lemma endChart_apply {p : Y.S} (hp : p ∈ (𝔑.endChart i).source) :
    𝔑.endChart i p = 𝔑.flip i (𝔑.v i.1 p) := by
  rw [endChart_source] at hp
  obtain ⟨w, hw, rfl⟩ := hp
  rw [endChart_endPt hw.1 hw.2, v_endPt ((𝔑.sq_lt _).trans hw.1) hw.2,
    flip_flip (ne_zero_of_lt ((𝔑.sq_lt _).trans hw.1))]

/-- The condition `s < |w|` at the outer and at the inner end. -/
lemma lt_flip_true {z : ℂ} : 𝔑.s e < ‖𝔑.flip (e, true) z‖ ↔ 𝔑.s e < ‖z‖ := by simp [flip]

lemma lt_flip_false {z : ℂ} (hz : z ≠ 0) : 𝔑.s e < ‖𝔑.flip (e, false) z‖ ↔ ‖z‖ < 𝔑.s e := by
  have h0 := norm_pos_iff.2 hz
  have h1 := 𝔑.s_pos e
  have : 𝔑.flip (e, false) z = ((𝔑.s e ^ 2 : ℝ) : ℂ) / z := by simp [flip]
  rw [this, norm_sq_div, lt_div_iff₀ h0]
  constructor <;> intro h
  · by_contra h2; push Not at h2; nlinarith
  · nlinarith

lemma endChart_disjoint (h : i ≠ i') : Disjoint (𝔑.endChart i).source (𝔑.endChart i').source := by
  refine disjoint_left.2 fun p hp hp' => ?_
  have h1 := endChart_source_subset i hp
  have h2 := endChart_source_subset i' hp'
  by_cases he : i.1 = i'.1
  · obtain ⟨e, b⟩ := i
    obtain ⟨e', b'⟩ := i'
    obtain rfl : e = e' := he
    have h3 := (𝔑.v e).map_source h1
    rw [𝔑.target] at h3
    have h4 := (mem_endChart_iff h1).1 hp
    have h5 := (mem_endChart_iff h2).1 hp'
    have h0 := ne_zero_of_lt h3.1
    cases b <;> cases b'
    · exact h rfl
    · exact lt_asymm ((lt_flip_false h0).1 h4) (lt_flip_true.1 h5)
    · exact lt_asymm (lt_flip_true.1 h4) ((lt_flip_false h0).1 h5)
    · exact h rfl
  · exact disjoint_left.1 (𝔑.disjoint _ _ he) h1 h2

/-! ## 2. The discs in the sphere -/

/-- The number of an end. -/
def endNo (i : NeckEnd n) : ℕ := 2 * i.1 + if i.2 then 1 else 0

lemma endNo_injective : Injective (endNo (n := n)) := by
  rintro ⟨e, b⟩ ⟨e', b'⟩ h
  have : e = e' ∧ b = b' := by
    cases b <;> cases b' <;> simp only [endNo] at h <;> constructor <;>
      first | rfl | exact Fin.ext (by simp at h; omega) | (exfalso; simp at h; omega)
  rw [this.1, this.2]

/-- The point of the sphere with the coordinate `w` in the disc number `i`. -/
def capPt (i : NeckEnd n) (w : ℂ) : S2 := zetaS.symm (w + 3 * endNo i)

lemma zetaS_capPt (i : NeckEnd n) (w : ℂ) : zetaS (capPt i w) = w + 3 * endNo i := zetaS_symm_apply _

lemma capPt_injective (i : NeckEnd n) : Injective (capPt i) := fun w w' h =>
  add_right_cancel (by rw [← zetaS_capPt, ← zetaS_capPt, h])

/-- The discs of radius `1` are disjoint. -/
lemma capPt_disc {w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) (h : capPt i w = capPt i' w') :
    i = i' ∧ w = w' := by
  have h1 : w + 3 * endNo i = w' + 3 * endNo i' := by rw [← zetaS_capPt, ← zetaS_capPt, h]
  have h2 : endNo i = endNo i' := by
    by_contra hne
    obtain ⟨z, hz⟩ : ∃ z : ℤ, z = (endNo i : ℤ) - endNo i' := ⟨_, rfl⟩
    have hz0 : z ≠ 0 := by omega
    have h3 : 3 * (z : ℂ) = w' - w := by
      rw [hz]; push_cast; linear_combination h1
    have h4 : (1 : ℝ) ≤ ‖(z : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hz0
    have h5 := congrArg norm h3
    rw [norm_mul, Complex.norm_ofNat] at h5
    have h6 := norm_sub_le w' w
    linarith
  refine ⟨endNo_injective h2, ?_⟩
  rw [h2] at h1; exact add_right_cancel h1

private lemma exists_capChart (i : NeckEnd n) :
    ∃ φ : OpenPartialHomeomorph S2 ℂ, P1soHolChart sphere3 φ ∧ φ.target = ball 0 1 ∧
      φ.source = capPt i '' ball 0 1 ∧ (∀ z, φ.symm z = capPt i z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, φ (capPt i z) = z :=
  exists_holChart_of_injOn (X := sphere3) isOpen_ball
    (fun z _ => HolInto.of_chart (X := sphere3) (ψ := zetaS)
      ⟨holChart_zetaS.smooth, holChart_zetaS.smooth_symm, holChart_zetaS.holo⟩
      (w := fun w => w + 3 * endNo i) (by fun_prop) (mem_univ _)) (capPt_injective i).injOn

/-- The coordinate of the disc number `i`. -/
def capChart (i : NeckEnd n) : OpenPartialHomeomorph S2 ℂ := (exists_capChart i).choose

lemma capChart_hol (i : NeckEnd n) : HolChart jStd (capChart i) :=
  let h := (exists_capChart i).choose_spec.1
  ⟨h.smooth, h.smooth_symm, h.holo⟩

lemma capChart_target (i : NeckEnd n) : (capChart i).target = ball 0 1 :=
  (exists_capChart i).choose_spec.2.1

lemma capChart_source (i : NeckEnd n) : (capChart i).source = capPt i '' ball 0 1 :=
  (exists_capChart i).choose_spec.2.2.1

lemma capChart_symm (i : NeckEnd n) (z : ℂ) : (capChart i).symm z = capPt i z :=
  (exists_capChart i).choose_spec.2.2.2.1 z

lemma capChart_capPt (h : ‖w‖ < 1) : capChart i (capPt i w) = w :=
  (exists_capChart i).choose_spec.2.2.2.2 w (mem_ball_zero_iff.2 h)

lemma capPt_mem (h : ‖w‖ < 1) : capPt i w ∈ (capChart i).source := by
  rw [capChart_source]; exact mem_image_of_mem _ (mem_ball_zero_iff.2 h)

lemma capChart_disjoint (h : i ≠ i') : Disjoint (capChart i).source (capChart i').source := by
  rw [capChart_source, capChart_source]
  refine disjoint_left.2 ?_
  rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', h'⟩
  exact h (capPt_disc (mem_ball_zero_iff.1 hw).le (mem_ball_zero_iff.1 hw').le h'.symm).1

/-! ## 3. The gluing data -/

variable (𝔑) in
/-- The surface `S` without the circles `|v_e| = s_e`. -/
def core : Set Y.S := {p | ∀ e, p ∈ (𝔑.v e).source → ‖𝔑.v e p‖ ≠ 𝔑.s e}

lemma isOpen_core : IsOpen 𝔑.core := by
  have : 𝔑.core = ⋂ e, ((𝔑.v e).symm '' sphere 0 (𝔑.s e))ᶜ := by
    ext p
    simp only [core, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    refine forall_congr' fun e => ?_
    constructor
    · rintro h ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      have hzt : z ∈ (𝔑.v e).target := by rw [𝔑.target, mem_ofPred_eq, hz]; exact ⟨𝔑.sq_lt e, 𝔑.s_lt_one e⟩
      exact h ((𝔑.v e).map_target hzt) (by rw [(𝔑.v e).right_inv hzt, hz])
    · exact fun h hp h1 => h ⟨𝔑.v e p, mem_sphere_zero_iff_norm.2 h1, (𝔑.v e).left_inv hp⟩
  rw [this]
  refine isOpen_iInter_of_finite fun e => (IsCompact.isClosed ?_).isOpen_compl
  refine (isCompact_sphere 0 _).image_of_continuousOn ((𝔑.v e).continuousOn_symm.mono fun z hz => ?_)
  rw [mem_sphere_zero_iff_norm] at hz
  rw [𝔑.target, mem_ofPred_eq, hz]; exact ⟨𝔑.sq_lt e, 𝔑.s_lt_one e⟩

lemma mem_core_of {e : Fin n} {p : Y.S} (hp : p ∈ (𝔑.v e).source) (h : ‖𝔑.v e p‖ ≠ 𝔑.s e) :
    p ∈ 𝔑.core := fun e' hp' => by
  by_cases he : e = e'
  · subst he; exact h
  · exact absurd hp' (disjoint_left.1 (𝔑.disjoint _ _ he) hp)

lemma mem_core_of_not {p : Y.S} (hp : ∀ e, p ∉ (𝔑.v e).source) : p ∈ 𝔑.core :=
  fun e h => absurd h (hp e)

lemma norm_flip_eq (h : ‖w‖ = 𝔑.s i.1) : ‖𝔑.flip i w‖ = 𝔑.s i.1 := by
  unfold flip
  split_ifs
  · exact h
  · rw [norm_sq_div, h, sq, mul_div_cancel_right₀ _ (𝔑.s_pos i.1).ne']

lemma endPt_mem_core (h1 : 𝔑.s i.1 < ‖w‖) (h2 : ‖w‖ < 1) : 𝔑.endPt i w ∈ 𝔑.core := by
  have h3 := (𝔑.sq_lt i.1).trans h1
  refine mem_core_of (endPt_mem h3 h2) ?_
  rw [v_endPt h3 h2]
  intro h
  have := norm_flip_eq (i := i) h
  rw [flip_flip (ne_zero_of_lt h3)] at this
  exact h1.ne' this

/-- A point of an annulus off the circle lies in one of the two ends. -/
lemma mem_core_cases {e : Fin n} {p : Y.S} (hp : p ∈ (𝔑.v e).source) (h : p ∈ 𝔑.core) :
    ∃ b, p ∈ (𝔑.endChart (e, b)).source := by
  have h1 := (𝔑.v e).map_source hp
  rw [𝔑.target] at h1
  rcases lt_or_gt_of_ne (h e hp) with h2 | h2
  · exact ⟨false, (mem_endChart_iff (i := (e, false)) hp).2 ((lt_flip_false (ne_zero_of_lt h1.1)).2 h2)⟩
  · exact ⟨true, (mem_endChart_iff (i := (e, true)) hp).2 (lt_flip_true.2 h2)⟩

lemma core_nonempty : 𝔑.core.Nonempty := by
  obtain ⟨p⟩ : Nonempty Y.S := by
    obtain ⟨x⟩ := Y.connected.toNonempty
    exact ⟨Quot.out x⟩
  by_cases h : ∃ e, p ∈ (𝔑.v e).source
  · obtain ⟨e, -⟩ := h
    have h2 : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    exact ⟨_, endPt_mem_core (i := (e, true)) (w := ((1 / 2 : ℝ) : ℂ)) (by rw [h2]; exact 𝔑.s_lt e)
      (by rw [h2]; norm_num)⟩
  · push Not at h
    exact ⟨p, mem_core_of_not h⟩

private lemma end_closure {r : ℝ} (hr : r < 1) {p : Y.S}
    (hp : p ∈ closure {q ∈ (𝔑.endChart i).source | ‖𝔑.endChart i q‖ ≤ r}) (hc : p ∈ 𝔑.core) :
    p ∈ (𝔑.endChart i).source := by
  set K := {w : ℂ | 𝔑.s i.1 ≤ ‖w‖} ∩ closedBall 0 r with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall 0 r).inter_left (isClosed_le continuous_const continuous_norm)
  have hKs : ∀ w ∈ K, 𝔑.s i.1 ^ 2 < ‖w‖ ∧ ‖w‖ < 1 := fun w hw =>
    ⟨(𝔑.sq_lt _).trans_le hw.1, (mem_closedBall_zero_iff.1 hw.2).trans_lt hr⟩
  have h1 : IsCompact (𝔑.endPt i '' K) := hKc.image_of_continuousOn fun w hw =>
    (holInto_endPt (hKs w hw).1 (hKs w hw).2).1.continuousWithinAt
  have h2 : {q ∈ (𝔑.endChart i).source | ‖𝔑.endChart i q‖ ≤ r} ⊆ 𝔑.endPt i '' K := by
    rintro q ⟨hq, hq'⟩
    have h3 := (𝔑.endChart i).map_source hq
    rw [endChart_target] at h3
    exact ⟨𝔑.endChart i q, ⟨h3.1.le, mem_closedBall_zero_iff.2 hq'⟩, by
      rw [← endChart_symm, (𝔑.endChart i).left_inv hq]⟩
  obtain ⟨w, hw, rfl⟩ := closure_minimal h2 h1.isClosed hp
  rcases (show 𝔑.s i.1 ≤ ‖w‖ from hw.1).lt_or_eq with h3 | h3
  · rw [endChart_source]; exact ⟨w, ⟨h3, (hKs w hw).2⟩, rfl⟩
  · refine absurd ?_ (hc i.1 (endPt_mem (hKs w hw).1 (hKs w hw).2))
    rw [v_endPt (hKs w hw).1 (hKs w hw).2]
    exact norm_flip_eq h3.symm

variable (𝔑) in
/-- **The gluing data** on `S ⊔ S²`. -/
def capData : CapData (Y.j.sum jStd) (NeckEnd n) where
  dom := Sum.inl '' 𝔑.core ∪ ⋃ i, Sum.inr '' (capChart i).source
  isOpen_dom := (isOpenMap_inl _ isOpen_core).union
    (isOpen_iUnion fun i => isOpenMap_inr _ (capChart i).open_source)
  nonempty_dom := (core_nonempty.image _).mono subset_union_left
  A i := chartInl (𝔑.endChart i)
  B i := chartInr (capChart i)
  s i := 𝔑.s i.1
  holA i := holChart_chartInl ⟨(endChart_hol i).smooth, (endChart_hol i).smooth_symm, (endChart_hol i).holo⟩
  holB i := holChart_chartInr (capChart_hol i)
  targetA i := by rw [chartInl_target, endChart_target]
  targetB i := by rw [chartInr_target, capChart_target]
  subA i := by
    rw [chartInl_source, endChart_source]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact Or.inl ⟨_, endPt_mem_core hw.1 hw.2, rfl⟩
  subB i := fun p hp => Or.inr (mem_iUnion.2 ⟨i, hp⟩)
  disjA i i' h := by
    rw [chartInl_source, chartInl_source]
    exact (disjoint_image_iff Sum.inl_injective).2 (endChart_disjoint h)
  disjB i i' h := by
    rw [chartInr_source, chartInr_source]
    exact (disjoint_image_iff Sum.inr_injective).2 (capChart_disjoint h)
  disjAB i i' := by
    rw [chartInl_source, chartInr_source]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, -, rfl⟩ ⟨q, -, h⟩
    exact Sum.inr_ne_inl h
  properA i r hr p hp hc := by
    have h1 : {q ∈ (chartInl (𝔑.endChart i) : OpenPartialHomeomorph (Y.S ⊕ S2) ℂ).source |
        ‖chartInl (𝔑.endChart i) q‖ ≤ r} =
        Sum.inl '' {q ∈ (𝔑.endChart i).source | ‖𝔑.endChart i q‖ ≤ r} := by
      ext q
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, h2⟩
        exact ⟨q, ⟨hq, by rwa [chartInl_apply] at h2⟩, rfl⟩
      · rintro ⟨q, ⟨hq, h2⟩, rfl⟩
        exact ⟨⟨q, hq, rfl⟩, by rwa [chartInl_apply]⟩
    rw [h1, Topology.IsClosedEmbedding.inl.closure_image_eq] at hc
    obtain ⟨q, hq, rfl⟩ := hc
    rcases hp with ⟨q', hq', h2⟩ | hp
    · exact ⟨q, end_closure hr hq (Sum.inl_injective h2 ▸ hq'), rfl⟩
    · obtain ⟨i', q', -, h2⟩ := mem_iUnion.1 hp
      exact absurd h2 Sum.inr_ne_inl
  properB i p hp hc := by
    rw [chartInr_source] at hc ⊢
    rcases hp with ⟨q, -, rfl⟩ | hp
    · have h1 := closure_minimal (image_subset_range _ _)
        Topology.IsClosedEmbedding.inr.isClosed_range hc
      obtain ⟨q', h2⟩ := h1
      exact absurd h2 Sum.inr_ne_inl
    · obtain ⟨i', h2⟩ := mem_iUnion.1 hp
      by_cases h : i = i'
      · subst h; exact h2
      · refine absurd h2 ?_
        have h3 : Disjoint (Sum.inr '' (capChart i).source : Set (Y.S ⊕ S2))
            (Sum.inr '' (capChart i').source) :=
          (disjoint_image_iff Sum.inr_injective).2 (capChart_disjoint h)
        exact disjoint_left.1 (h3.closure_left (isOpenMap_inr _ (capChart i').open_source)) hc

end NeckSystem

end GWMemoir.General
