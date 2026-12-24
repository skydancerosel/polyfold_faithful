import SFT.Building.EndCylinder
import SFT.Building.EndSections
import SFT.Building.SphereSurface
import SFT.Fredholm.MapIndexWeights

/-!
# The spaces on a surface with ends and the operators on the cylinder

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §6.3 and Definition 18.21. The cylinder `ℝ × S¹` is the
sphere without two points. Here the spaces of sections and of `(0,1)`-forms with weights at the two points, defined in
`SFT.Building.EndSections` and `SFT.Building.EndForms` for every noded surface, are compared with the spaces `H^{k;a,b}` on the cylinder
of `SFT.Fredholm.TwoWeights`.

* `sphEnd`: the sphere with the weights `a_m` at `∞` and `b_m` at `0`; `pt p`: the point with the cylinder coordinates `p = (s, t)`.
* `cylBundle`, `cylZero`, `cylFields`: the bundle, the term of order zero and the asymptotic constants which belong to
  `D h = P (∂_s h + j ∂_t h + c h)` on the cylinder.
* `secs_iff`, `forms_iff`: the sections and the forms of level `m` in cylinder coordinates.
* **`exists_compare`**: isomorphisms of the spaces of level `m` with `H^{ℓ+1+m;a_m,b_m} ⊕ C` and `H^{ℓ+m;a_m,b_m}` which carry the
  Cauchy–Riemann operator to `D`.
* **`index_cyl`**: so the kernel, the cokernel and the index agree.
* **`AsymMap₂.index_sphere`**, **`index_sphere_weightSequence`**: the index formula at a map asymptotic to periodic orbits, for the operator on
  these spaces, with a weight for each orbit; `trivCyl₂_index_sphere`: the trivial cylinder has the index `2`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (IsCoef IsCoefL CROp Cl vl)

local notation "chi" => SFT.Fredholm.chi
local notation "μc" => Polyfold.CylinderSobolev.cyl

noncomputable section

namespace SFT

namespace CylEnd

/-! ## 1. The sphere with two weights -/

/-- Two sequences of weights in `(0, 2π)`. -/
structure Weights (a b : ℕ → ℝ) : Prop where
  posa : ∀ m, 0 < a m
  posb : ∀ m, 0 < b m
  monoa : StrictMono a
  monob : StrictMono b
  lta : ∀ m, a m < 2 * Real.pi
  ltb : ∀ m, b m < 2 * Real.pi

/-- The sphere. -/
abbrev Sp : NodedSurface := spheres Unit

/-- The coordinate at `0`, that is at `s → ∞`. -/
abbrev zt : OpenPartialHomeomorph Sp.S ℂ := liftChart () zetaS
/-- The coordinate at `∞`, that is at `s → -∞`. -/
abbrev et : OpenPartialHomeomorph Sp.S ℂ := liftChart () etaS
abbrev p0 : Sp.S := sp () zeroS
abbrev pI : Sp.S := sp () inftyS

/-- The point with the cylinder coordinates `(s, t)`. -/
def pt (p : ℝ × ℝ) : Sp.S := sp () (zetaS.symm (expPolar p))

lemma hz : Sp.IsHolChart zt p0 := (isPolar_zeta () 0).1
lemma he : Sp.IsHolChart et pI := (isPolar_eta () 0).1
lemma polar_z (p : ℝ × ℝ) : Sp.polar zt p = pt p := polar_zeta () p
lemma polar_e (p : ℝ × ℝ) : Sp.polar et p = pt (-p) := polar_eta () p
lemma tz (z : ℂ) : z ∈ zt.target := by rw [liftChart_target]; exact mem_univ _
lemma te (z : ℂ) : z ∈ et.target := by rw [liftChart_target]; exact mem_univ _
lemma zt_pt (p : ℝ × ℝ) : zt (pt p) = expPolar p := by rw [pt, liftChart_sp, zetaS_symm_apply]
lemma pt_zs (p : ℝ × ℝ) : pt p ∈ zt.source := by rw [← polar_z]; exact zt.map_target (tz _)
lemma pt_es (p : ℝ × ℝ) : pt p ∈ et.source := by
  have := et.map_target (te (expPolar (-p)))
  rwa [show et.symm (expPolar (-p)) = pt p from (polar_e (-p)).trans (by rw [neg_neg])] at this

lemma p0_ne_pI : p0 ≠ pI := fun h => zeroS_ne_inftyS (sp_inj.1 h).2

variable {a b : ℕ → ℝ}

open Classical in
/-- **The sphere with the weight `b_m` at `0` and the weight `a_m` at `∞`**; the maps vanish at the two points. -/
def sphEnd (w : Weights a b) : EndSystem Sp where
  Γ := {p0, pI}
  D := ∅
  finite := by simp
  sub := empty_subset _
  disj := fun p hp => hp.elim
  w m x := if x = pI then a m else b m
  pos x := by split_ifs; exacts [w.posa 0, w.posb 0]
  mono x := by by_cases h : x = pI <;> simp only [h, if_true, if_false]; exacts [w.monoa, w.monob]
  lt m x := by split_ifs; exacts [w.lta m, w.ltb m]

variable (w : Weights a b)

lemma pts_eq : (sphEnd w).pts = {p0, pI} := by
  ext x; simp [EndSystem.pts, sphEnd]

lemma w_p0 (m : ℕ) : (sphEnd w).w m p0 = b m := if_neg p0_ne_pI
lemma w_pI (m : ℕ) : (sphEnd w).w m pI = a m := if_pos rfl
lemma p0_mem : p0 ∈ (sphEnd w).pts := by simp [pts_eq]
lemma pI_mem : pI ∈ (sphEnd w).pts := by simp [pts_eq]

lemma pt_notMem (p : ℝ × ℝ) : pt p ∉ (sphEnd w).pts := by
  rw [pts_eq]
  rintro (h | h)
  · have h1 := congrArg zt h
    rw [zt_pt, hz.2.1] at h1
    exact expPolar_ne_zero p h1
  · have h1 : pI ∈ zt.source := (mem_singleton_iff.1 h) ▸ pt_zs p
    have h2 : zt.symm (zt pI) = pI := zt.left_inv h1
    rw [liftChart_symm] at h2
    have h3 : zetaS.symm (zt pI) ∈ zetaS.source := zetaS.map_target (mem_univ _)
    exact mem_zetaS_source.1 h3 (sp_inj.1 h2).2

lemma exists_pt {y : Sp.S} (hy : y ∉ (sphEnd w).pts) : ∃ p, pt p = y := by
  obtain ⟨i, q, rfl⟩ := sp_surj y
  rw [pts_eq] at hy
  have h1 : q ≠ zeroS := fun h => hy (Or.inl (by rw [h]))
  have h2 : q ≠ inftyS := fun h => hy (Or.inr (by rw [h]; rfl))
  have h3 := mem_zetaS_source.2 h2
  exact ⟨cyl (zetaS q), by rw [pt, expPolar_cyl (zetaS_ne_zero h3 h1), zetaS.left_inv h3]⟩

/-- The function on the sphere with the cylinder expression `G`. -/
def pull {V : Type*} (G : ℝ × ℝ → V) (y : Sp.S) : V := G (cyl (zt y))

lemma pull_pt {V : Type*} {G : ℝ × ℝ → V} (hG : ∀ s t, G (s, t + 1) = G (s, t)) (p : ℝ × ℝ) : pull G (pt p) = G p := by
  rw [pull, zt_pt, per_cyl hG]

lemma pt_per (s t : ℝ) : pt (s, t + 1) = pt (s, t) := by rw [pt, pt, expPolar_add_one]

lemma pull_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : ℝ × ℝ → V} (hs : ContDiff ℝ ∞ G) (hG : ∀ s t, G (s, t + 1) = G (s, t))
    {y : Sp.S} (hy : y ∉ (sphEnd w).pts) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ (pull G) y := by
  obtain ⟨p, rfl⟩ := exists_pt w hy
  exact contMDiffAt_cyl (hz.smooth _ (pt_zs p)) (by rw [zt_pt]; exact expPolar_ne_zero p) hs.contMDiff hG

lemma pull_coeff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : ℝ × ℝ → V} (hs : ContDiff ℝ ∞ G) (hG : ∀ s t, G (s, t + 1) = G (s, t))
    (h1 : BddEnd G) (h2 : BddEnd fun p => G (-p)) : (sphEnd w).IsCoeff (pull G) := by
  refine EndSystem.isCoeff_iff_exists.2 ⟨fun y hy => pull_smooth w hs hG hy, fun x hx => ?_⟩
  rw [pts_eq] at hx
  rcases hx with rfl | hx
  · exact ⟨zt, hz, by simpa only [polar_z, pull_pt hG] using h1⟩
  · obtain rfl := mem_singleton_iff.1 hx
    exact ⟨et, he, by simpa only [polar_e, pull_pt hG] using h2⟩

/-! ## 2. Derivatives in cylinder coordinates -/

section Deriv

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The vector field `∂_s`. -/
abbrev dsz (y : Sp.S) : E2 := Sp.ds zt y

theorem hasFDerivAt_pt {h : Sp.S → F} {p : ℝ × ℝ} (hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) h (pt p)) :
    DifferentiableAt ℝ (fun q => h (pt q)) p ∧ fderiv ℝ (fun q => h (pt q)) p (1, 0) = Sp.d h (pt p) (dsz (pt p)) ∧
      fderiv ℝ (fun q => h (pt q)) p (0, 1) = Sp.d h (pt p) (Sp.j.J (pt p) (dsz (pt p))) := by
  have h1 := NodedSurface.d_polar (f := h) hz (p := p) (tz _) (by rw [polar_z]; exact hh)
  simp only [polar_z] at h1
  refine ⟨h1.differentiableAt, ?_, ?_⟩
  · rw [h1.fderiv, dsz, NodedSurface.ds, zt_pt]
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, areaPLin_apply]
    congr 2; simp; ring
  · rw [h1.fderiv, dsz, NodedSurface.ds, hz.J_vec (pt_zs p), zt_pt]
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, areaPLin_apply]
    congr 2; simp; ring

/-- `∂_s` in the coordinate at `∞` is `-∂_s`. -/
theorem ds_e (p : ℝ × ℝ) : Sp.ds et (pt p) = -dsz (pt p) := by
  have h1 := (hasFDerivAt_pt (h := et) (p := p) (he.2.2 _ (pt_es p)).1).2.1
  have h2 : (fun q => et (pt q)) = fun q => expPolar (-q) := funext fun q => by
    have := et.right_inv (te (expPolar (-q)))
    rwa [show et.symm (expPolar (-q)) = pt q from (polar_e (-q)).trans (by rw [neg_neg])] at this
  have h3 : HasFDerivAt (fun q : ℝ × ℝ => expPolar (-q)) _ p := (areaP_hasFDerivAt_expPolar (-p)).comp p (hasFDerivAt_id p).neg
  have h4 : Sp.dφ et (pt p) (dsz (pt p)) = 2 * Real.pi * et (pt p) := by
    refine h1.symm.trans ?_
    rw [h2, h3.fderiv, congrFun h2 p]
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.neg_apply, areaPLin_apply]
    simp; ring
  rw [← he.vec_dφ (pt_es p) (dsz (pt p)), h4, ← map_neg, NodedSurface.ds]
  congr 1; ring

end Deriv

/-! ## 3. The bundle -/

variable {κ : Type} [Fintype κ] [DecidableEq κ] (T : CROp κ)

/-- `j` is a complex structure on the bundle, the range of `P`. -/
structure IsCx : Prop where
  P_j : ∀ x v, T.P x (T.j x (T.P x v)) = T.j x (T.P x v)
  j_j : ∀ x v, T.j x (T.j x (T.P x v)) = -T.P x v

variable {T} (hT : IsCx T)

/-- **The bundle on the sphere.** -/
def cylBundle : (sphEnd w).EndBundle (κ → ℝ) where
  P := pull T.P
  K := pull fun x => T.j x ∘L T.P x
  P_P _ _ v := T.proj _ v
  K_K y _ v := by
    change T.j _ (T.P _ (T.j _ (T.P _ v))) = _
    rw [hT.P_j, hT.j_j]; rfl
  P_K _ _ v := hT.P_j _ v
  K_P y _ v := congrArg (T.j _) (T.proj _ v)
  P_coeff := by
    obtain ⟨h1, h2, h3, h4⟩ := isCoefL_facts T.coef_P
    exact pull_coeff w h1 h2 h3 h4
  K_coeff := by
    obtain ⟨h1, h2, h3, h4⟩ := isCoefL_facts T.coef_P
    obtain ⟨g1, g2, g3, g4⟩ := isCoefL_facts T.coef_j
    exact pull_coeff w (g1.clm_comp h1) (fun s t => by simp only [h2, g2]) (g3.bilin (ContinuousLinearMap.compL ℝ _ _ _) h3)
      (g4.bilin (ContinuousLinearMap.compL ℝ _ _ _) h4)

lemma P_pt (p : ℝ × ℝ) : (cylBundle w hT).P (pt p) = T.P p := pull_pt (isCoefL_facts T.coef_P).2.1 p

lemma K_pt (p : ℝ × ℝ) : (cylBundle w hT).K (pt p) = T.j p ∘L T.P p :=
  pull_pt (G := fun x => T.j x ∘L T.P x) (fun s t => by simp only [(isCoefL_facts T.coef_P).2.1, (isCoefL_facts T.coef_j).2.1]) p

theorem isMatched_cyl : (cylBundle w hT).IsMatched :=
  ⟨fun x hx h => absurd (by rw [pts_eq] at hx; exact hx) h, fun _ _ h => h.elim⟩

/-- The coefficient `½ (c + j ∂_t P)`. -/
def zc (T : CROp κ) (x : ℝ × ℝ) : (κ → ℝ) →L[ℝ] (κ → ℝ) := (1 / 2 : ℝ) • (T.c x + T.j x ∘L fderiv ℝ T.P x (0, 1))

/-- Products of matrices of coefficients. -/
lemma isCoefL_mul {A B : ℝ × ℝ → (κ → ℝ) →L[ℝ] (κ → ℝ)} (hA : IsCoefL A) (hB : IsCoefL B) : IsCoefL fun x => A x ∘L B x := fun j i => by
  have key : ∀ s : Finset κ, IsCoef fun x => ∑ l ∈ s, A x (Pi.single l 1) j * B x (Pi.single i 1) l := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using IsCoef.const 0
    | insert l s hl ih => simp only [Finset.sum_insert hl]; exact ((hA j l).mul (hB l i)).add ih
  refine (congrArg IsCoef (funext fun x => ?_)).mp (key Finset.univ)
  have h1 : B x (Pi.single i 1) = ∑ l, B x (Pi.single i 1) l • (Pi.single l (1 : ℝ) : κ → ℝ) := by
    funext l; simp [Finset.sum_apply, Pi.single_apply]
  rw [ContinuousLinearMap.comp_apply]
  conv_rhs => rw [h1, map_sum]
  simp [Finset.sum_apply, mul_comm]

lemma zc_coef (T : CROp κ) : IsCoefL (zc T) := by
  have hP := isCoefL_facts T.coef_P
  have h1 : IsCoefL fun x => fderiv ℝ T.P x (0, 1) := (SFT.Fredholm.isCoefL_fderiv T.coef_P hP.1).2
  exact fun j i => (IsCoef.const (1 / 2)).mul ((T.coef_c j i).add (isCoefL_mul T.coef_j h1 j i))

/-- **The term of order zero.** -/
def cylZero (y : Sp.S) : (κ → ℝ) →L[ℝ] E2 →L[ℝ] (κ → ℝ) := (cylBundle w hT).antiForm zt y ∘L pull (zc T) y

lemma cylZero_ds (p : ℝ × ℝ) (v : κ → ℝ) : cylZero w hT (pt p) v (dsz (pt p)) = T.P p (zc T p v) := by
  rw [cylZero, ContinuousLinearMap.comp_apply, EndSystem.EndBundle.antiForm_ds _ hz (pt_zs p) (by rw [zt_pt]; exact expPolar_ne_zero p), P_pt,
    pull_pt (isCoefL_facts (zc_coef T)).2.1]

theorem isZeroOrder_cyl : (cylBundle w hT).IsZeroOrder (cylZero w hT) := by
  obtain ⟨h1, h2, h3, h4⟩ := isCoefL_facts (zc_coef T)
  obtain ⟨g1, g2, g3, g4⟩ := isCoefL_facts T.coef_P
  have hs : ∀ {y : Sp.S}, y ∉ (sphEnd w).pts → y ∈ zt.source ∧ zt y ≠ 0 := fun hy => by
    obtain ⟨p, rfl⟩ := exists_pt w hy
    exact ⟨pt_zs p, by rw [zt_pt]; exact expPolar_ne_zero p⟩
  refine ⟨fun y hy u v => ?_, fun y hy => ?_, fun x hx => ?_⟩
  · exact (cylBundle w hT).antiForm_anti hy hz (hs hy).1 _ v
  · obtain ⟨φ, hφ⟩ := Sp.exists_isHolChart y
    refine ⟨φ, hφ, ?_⟩
    filter_upwards [EndSystem.eventually_notMem hy, φ.open_source.eventually_mem hφ.1] with z hzn hzs
    have e1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun y => EndSystem.EndBundle.lam zt y (Sp.vec φ y 1)) z := by
      have k1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun y => (-2 * Real.pi * zt y : ℂ)⁻¹) z := by
        have k2 : (-2 * Real.pi * zt z : ℂ) ≠ 0 := mul_ne_zero (by simp [Real.pi_ne_zero]) (hs hzn).2
        have k3 : ContDiffAt ℝ ∞ (fun c : ℂ => (-2 * Real.pi * c : ℂ)⁻¹) (zt z) := (contDiffAt_const.mul contDiffAt_id).inv k2
        exact k3.contMDiffAt.comp z (hz.smooth z (hs hzn).1)
      exact ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt).comp z
        (k1.prodMk_space (hz.smooth_factor hφ (hs hzn).1 hzs contMDiffAt_const))
    have e2 := ((Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp z e1).smul ((cylBundle w hT).P_coeff.smooth z hzn)).sub
      ((Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp z e1).smul ((cylBundle w hT).K_coeff.smooth z hzn))
    exact e2.clm_comp (pull_smooth w h1 h2 hzn)
  · have key : ∀ p, ContinuousLinearMap.apply ℝ (κ → ℝ) (dsz (pt p)) ∘L cylZero w hT (pt p) = T.P p ∘L zc T p := fun p =>
      ContinuousLinearMap.ext fun v => cylZero_ds w hT p v
    rw [pts_eq] at hx
    rcases hx with rfl | hx
    · refine ⟨zt, hz, ?_, fun h => absurd (Or.inl rfl) h⟩
      simp only [polar_z]
      exact (g3.bilin (ContinuousLinearMap.compL ℝ _ _ _) h3).congr (s₁ := 0) fun p _ => (key p).symm
    · obtain rfl := mem_singleton_iff.1 hx
      refine ⟨et, he, ?_, fun h => absurd (Or.inr rfl) h⟩
      simp only [polar_e]
      refine ((g4.bilin (ContinuousLinearMap.compL ℝ _ _ _) h4).clm (-ContinuousLinearMap.id ℝ _)).congr (s₁ := 0) fun p _ => ?_
      rw [ds_e, map_neg, ContinuousLinearMap.neg_comp, key]; rfl

/-- **The operator in cylinder coordinates**: `2 cr(h)(∂_s) = D h` for sections `h`. -/
theorem cr_pt {h : Sp.S → κ → ℝ} (hh : ∀ y ∉ (sphEnd w).pts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, κ → ℝ) h y) (hP : ∀ p, T.P p (h (pt p)) = h (pt p))
    (p : ℝ × ℝ) : (cylBundle w hT).cr (cylZero w hT) h (pt p) (dsz (pt p)) = (1 / 2 : ℝ) • T.fn (fun q => h (pt q)) p := by
  have hp := pt_notMem w p
  obtain ⟨d1, d2, d3⟩ := hasFDerivAt_pt (hh _ hp)
  have hPd := ((isCoefL_facts T.coef_P).1.differentiable (by simp) p).hasFDerivAt
  have e1 : fderiv ℝ (fun q => h (pt q)) p (0, 1) = T.P p (fderiv ℝ (fun q => h (pt q)) p (0, 1)) + fderiv ℝ T.P p (0, 1) (h (pt p)) := by
    have h1 := (hPd.clm_apply d1.hasFDerivAt).fderiv
    simp only [hP] at h1
    conv_lhs => rw [h1]
    simp [ContinuousLinearMap.comp_apply]
  rw [EndSystem.EndBundle.cr_off _ _ hp, _root_.add_apply, EndSystem.EndBundle.dbar_apply _ _ hp, ← d2, ← d3, cylZero_ds, P_pt, K_pt, CROp.fn, zc]
  have e2 : T.P p (T.j p (fderiv ℝ (fun q => h (pt q)) p (0, 1))) = T.j p (T.P p (fderiv ℝ (fun q => h (pt q)) p (0, 1))) +
      T.P p (T.j p (fderiv ℝ T.P p (0, 1) (h (pt p)))) := by
    conv_lhs => rw [e1]
    rw [map_add, map_add, hT.P_j]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.add_apply, map_smul, map_add, e2, ← smul_add]
  congr 1; abel

/-! ## 4. The sections and the forms in cylinder coordinates -/

variable {ℓ m : ℕ}

lemma ne_pt {x : Sp.S} (hx : x ∈ (sphEnd w).pts) : x = p0 ∨ x = pI := by rwa [pts_eq] at hx

/-- **The sections of level `m`** are the functions of class `(ℓ + m; a_m, b_m)` with values in the bundle. -/
theorem secs_iff {hℓ : 2 ≤ ℓ} {h : Sp.S → κ → ℝ} : h ∈ (cylBundle w hT).secs ℓ hℓ m ↔
    h p0 = 0 ∧ h pI = 0 ∧ CylCl (ℓ + m) (a m) (b m) (fun p => h (pt p)) ∧ ∀ p, T.P p (h (pt p)) = h (pt p) := by
  have hloc : ∀ {p : ℝ × ℝ}, SobInvHloc (ℓ + m) h (pt p) → SobInvAt saGL (ℓ + m) (fun q => h (pt q)) p := fun {p} h1 => by
    have := NodedSurface.polar_of_hloc hz (p := p) (tz _) (by rw [polar_z]; exact h1)
    simpa only [polar_z] using this
  constructor
  · rintro ⟨h1, h2⟩
    have z0 : h p0 = 0 := (EndSystem.mem_maps.1 h1).2.1 p0 (Or.inl rfl)
    have zI : h pI = 0 := (EndSystem.mem_maps.1 h1).2.1 pI (Or.inr rfl)
    have l1 := fun p => EndSystem.hloc_of_mem h1 (pt_notMem w p)
    refine ⟨z0, zI, ⟨⟨fun s t => by simp only [pt_per], fun p => hloc (l1 p), ?_⟩, ⟨fun s t => ?_, fun p => ?_, ?_⟩⟩, fun p => ?_⟩
    · have h3 := EndSystem.end_of_mem h1 (p0_mem w) hz
      rw [EndClass, z0, w_p0] at h3
      simpa only [polar_z, sub_zero] using h3
    · have h3 := pt_per (-s) (-(t + 1))
      change h (pt (-s, -(t + 1))) = h (pt (-s, -t))
      rw [← h3]; congr 3; ring
    · have := NodedSurface.polar_of_hloc he (p := p) (te _) (by rw [polar_e]; exact l1 (-p))
      simpa only [polar_e] using this
    · have h3 := EndSystem.end_of_mem h1 (pI_mem w) he
      rw [EndClass, zI, w_pI] at h3
      simpa only [polar_e, sub_zero] using h3
    · have := h2 _ (pt_notMem w p); rwa [P_pt] at this
  · rintro ⟨z0, zI, h1, h2⟩
    have l1 : ∀ x ∉ (sphEnd w).pts, SobInvHloc (ℓ + m) h x := fun x hx => by
      obtain ⟨p, rfl⟩ := exists_pt w hx
      have := NodedSurface.hloc_of_polar (f := h) (k := ℓ + m) hz (p := p) (tz _) (by simp only [polar_z]; exact h1.pos.loc p)
      rwa [polar_z] at this
    have l2 : ∀ x ∈ (sphEnd w).pts, ∃ φ, Sp.IsHolChart φ x ∧ EndClass (ℓ + m) ((sphEnd w).w m x) (fun p => h (Sp.polar φ p)) (h x) := fun x hx => by
      rcases ne_pt w hx with rfl | rfl
      · refine ⟨zt, hz, ?_⟩
        rw [EndClass, z0, w_p0]
        simpa only [polar_z, sub_zero] using h1.pos.end_
      · refine ⟨et, he, ?_⟩
        rw [EndClass, zI, w_pI]
        simpa only [polar_e, sub_zero] using h1.neg.end_
    refine ⟨EndSystem.mem_maps.2 ⟨EndSystem.continuous_of_classes hℓ l2 l1, fun x hx => ?_, fun _ _ hxy => hxy.elim, l2, l1⟩, fun y hy => ?_⟩
    · rcases hx with rfl | hx
      · exact z0
      · rw [mem_singleton_iff.1 hx]; exact zI
    · obtain ⟨p, rfl⟩ := exists_pt w hy
      rw [P_pt]; exact h2 p

/-- **The forms of level `m`**, by their values on `∂_s`. -/
theorem forms_iff {ξ : Sp.S → E2 →L[ℝ] (κ → ℝ)} (hξ : (cylBundle w hT).IsForm ξ) : ξ ∈ (cylBundle w hT).forms ℓ m ↔
    CylCl (ℓ + m) (a m) (b m) fun p => ξ (pt p) (dsz (pt p)) := by
  have hds : ∀ {c : ℝ × ℝ → ℝ × ℝ} p, ξ (pt p) (Sp.ds et (pt p)) = -ξ (pt p) (dsz (pt p)) := fun p => by rw [ds_e, map_neg]
  constructor
  · intro h1
    have l1 : ∀ p, SobInvHloc (ℓ + m) (fun y => ξ y (dsz y)) (pt p) := fun p => by
      refine EndSystem.EndBundle.forms_hloc h1 (pt_notMem w p) hz (pt_zs p) (c := fun y => -2 * Real.pi * zt y) ?_
      filter_upwards [zt.open_source.mem_nhds (pt_zs p)] with z hz'
      exact ((contDiff_const.mul contDiff_id).contMDiff.contMDiffAt (x := zt z)).comp z (hz.smooth z hz')
    have e1 : ∀ s t, ξ (pt (s, t + 1)) (dsz (pt (s, t + 1))) = ξ (pt (s, t)) (dsz (pt (s, t))) := fun s t => by rw [pt_per]
    refine ⟨⟨e1, fun p => ?_, ?_⟩, ⟨fun s t => ?_, fun p => ?_, ?_⟩⟩
    · have := NodedSurface.polar_of_hloc hz (p := p) (tz _) (by rw [polar_z]; exact l1 p)
      simpa only [polar_z] using this
    · have h3 := EndSystem.EndBundle.forms_end h1 (p0_mem w) hz
      rw [w_p0] at h3
      simpa only [polar_z] using h3
    · have h3 := e1 (-s) (-(t + 1))
      have h4 : ((-s, -(t + 1) + 1) : ℝ × ℝ) = -(s, t) := Prod.ext rfl (by simp)
      rw [h4] at h3; exact h3.symm
    · have := NodedSurface.polar_of_hloc he (p := p) (te _) (by rw [polar_e]; exact l1 (-p))
      simpa only [polar_e] using this
    · have h3 := (EndSystem.EndBundle.forms_end h1 (pI_mem w) he).clm (-ContinuousLinearMap.id ℝ (κ → ℝ))
      rw [w_pI] at h3
      refine h3.congr (s₁ := 0) fun p _ => ?_
      rw [polar_e, ds_e, map_neg]; exact neg_neg _
  · intro h1
    refine EndSystem.EndBundle.mem_forms.2 ⟨hξ, fun x hx => ?_, fun y hy => ?_⟩
    · rcases ne_pt w hx with rfl | rfl
      · refine ⟨zt, hz, ?_⟩
        rw [w_p0]; simpa only [polar_z] using h1.pos.end_
      · refine ⟨et, he, ?_⟩
        rw [w_pI]
        refine (h1.neg.end_.clm (-ContinuousLinearMap.id ℝ (κ → ℝ))).congr (s₁ := 0) fun p _ => ?_
        rw [polar_e, ds_e, map_neg]; rfl
    · obtain ⟨p, rfl⟩ := exists_pt w hy
      refine EndSystem.EndBundle.hloc_of_ds hξ hy hz (pt_zs p) (by rw [zt_pt]; exact expPolar_ne_zero p) ?_
      have := NodedSurface.hloc_of_polar (f := fun y => ξ y (dsz y)) (k := ℓ + m) hz (p := p) (tz _) (by simp only [polar_z]; exact h1.pos.loc p)
      rwa [polar_z] at this

/-- The section with the cylinder expression `g`. -/
theorem exists_secs {hℓ : 2 ≤ ℓ} {g : ℝ × ℝ → κ → ℝ} (hg : CylCl (ℓ + m) (a m) (b m) g) (hP : ∀ p, T.P p (g p) = g p) :
    ∃ h ∈ (cylBundle w hT).secs ℓ hℓ m, ∀ p, h (pt p) = g p := by
  classical
  let h : Sp.S → κ → ℝ := fun y => if y ∈ (sphEnd w).pts then 0 else pull g y
  have e : ∀ p, h (pt p) = g p := fun p => (if_neg (pt_notMem w p)).trans (pull_pt hg.pos.per p)
  exact ⟨h, (secs_iff w hT).2 ⟨if_pos (p0_mem w), if_pos (pI_mem w), by simpa only [e] using hg, fun p => by rw [e, hP]⟩, e⟩

/-- The form with the cylinder expression `g ds + (j g) dt`, up to sign. -/
theorem exists_forms {g : ℝ × ℝ → κ → ℝ} (hg : CylCl (ℓ + m) (a m) (b m) g) (hP : ∀ p, T.P p (g p) = g p) :
    ∃ ξ ∈ (cylBundle w hT).forms ℓ m, ∀ p, ξ (pt p) (dsz (pt p)) = g p := by
  classical
  let ξ : Sp.S → E2 →L[ℝ] (κ → ℝ) := fun y => if y ∈ (sphEnd w).pts then 0 else (cylBundle w hT).antiForm zt y (pull g y)
  have e : ∀ p, ξ (pt p) (dsz (pt p)) = g p := fun p => by
    simp only [ξ, if_neg (pt_notMem w p)]
    rw [EndSystem.EndBundle.antiForm_ds _ hz (pt_zs p) (by rw [zt_pt]; exact expPolar_ne_zero p), P_pt, pull_pt hg.pos.per, hP]
  have h1 : (cylBundle w hT).IsForm ξ := ⟨fun y hy v => by
    obtain ⟨p, rfl⟩ := exists_pt w hy
    simp only [ξ, if_neg hy]
    exact (cylBundle w hT).antiForm_anti hy hz (pt_zs p) _ v, fun y hy => if_pos hy⟩
  exact ⟨ξ, (forms_iff w hT h1).2 (by simpa only [e] using hg), e⟩

lemma forms_proj {ξ : Sp.S → E2 →L[ℝ] (κ → ℝ)} (hξ : (cylBundle w hT).IsForm ξ) (p : ℝ × ℝ) (v : E2) : T.P p (ξ (pt p) v) = ξ (pt p) v := by
  have := hξ.proj (pt_notMem w p) v
  rwa [P_pt] at this

/-! ## 5. The asymptotic constants -/

section Fields

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

/-- Functions of class `H^k` at each end are of class `CylCl`. -/
theorem cylCl_of_cl {k : ℕ} (hk : 2 ≤ k) {a b : ℝ} {g : ℝ × ℝ → κ → ℝ} (hs : ContDiff ℝ ∞ g) (hper : ∀ s t, g (s, t + 1) = g (s, t))
    (h1 : Cl k a fun y => chi false y.1 • g y) (h2 : Cl k b fun y => chi true y.1 • g y) : CylCl k a b g := by
  have key : ∀ (e : Bool) {c : ℝ} (hc : 0 ≤ c) (u : κ → H k hc) (_ : ∀ᵐ y ∂μc, vl u y = chi e y.1 • g y) (i : κ) (p : ℝ × ℝ),
      evC hk (u i) p = chi e p.1 * g p i := by
    intro e c hc u h i p
    refine congrFun (evC_eq hk (u i) (g := fun p => chi e p.1 * g p i) ((chi_nonneg_cont e).mul ((continuous_apply i).comp hs.continuous))
      (fun s t => ?_) ?_) p
    · simp only [hper]
    · filter_upwards [h] with y e1
      exact congrFun e1 i
  have hsm : ∀ {f : ℝ × ℝ → κ → ℝ}, ContDiff ℝ ∞ f → ∀ i p, SobInvAt saGL k (fun p => f p i) p := fun {f} hf i p => by
    have h1 := (sobInvAt_const (k := k) saGL (1 : ℝ) p).smul (h := fun p => f p i) (Eventually.of_forall fun q => ((contDiff_apply ℝ ℝ i).comp hf).contDiffAt)
    simpa only [smul_eq_mul, mul_one] using h1
  obtain ⟨ha, u, hu⟩ := h1
  obtain ⟨hb, v, hv⟩ := h2
  constructor
  · refine .pi hb fun i => ⟨fun s t => by rw [hper], hsm hs i, (end_evC hk (v i)).congr (s₁ := 1) fun p hp => ?_⟩
    rw [key true hb v hv i p, chi_true_one hp, one_mul]
  · refine .pi ha fun i => ⟨fun s t => ?_, hsm (hs.comp contDiff_neg) i, ?_⟩
    · have h3 := hper (-s) (-(t + 1))
      have h4 : ((-s, -(t + 1) + 1) : ℝ × ℝ) = -(s, t) := Prod.ext rfl (by simp)
      rw [h4] at h3; exact congrFun h3.symm i
    · have h4 := end_evC hk (GWMemoir.Neck.reflH 0 0 (u i))
      rw [evC_refl] at h4
      refine h4.congr (s₁ := 1) fun p hp => ?_
      rw [key false ha u hu i (-p), Prod.fst_neg, chi_neg, chi_true_one hp, one_mul]

/-- `D f` is smooth, periodic and has values in the bundle. -/
lemma fn_facts {f : ℝ × ℝ → κ → ℝ} (hs : ContDiff ℝ ∞ f) (hper : ∀ s t, f (s, t + 1) = f (s, t)) :
    ContDiff ℝ ∞ (T.fn f) ∧ (∀ s t, T.fn f (s, t + 1) = T.fn f (s, t)) ∧ ∀ p, T.P p (T.fn f p) = T.fn f p := by
  obtain ⟨h1, h1', -, -⟩ := isCoefL_facts T.coef_P
  obtain ⟨h2, h2', -, -⟩ := isCoefL_facts T.coef_j
  obtain ⟨h3, h3', -, -⟩ := isCoefL_facts T.coef_c
  have h4 : ∀ v, ContDiff ℝ ∞ fun x => fderiv ℝ f x v := fun v => (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  refine ⟨h1.clm_apply (((h4 _).add (h2.clm_apply (h4 _))).add (h3.clm_apply hs)), fun s t => ?_, fun p => T.proj _ _⟩
  simp only [CROp.fn, h1', h2', h3', hper, SFT.Fredholm.EndFrame.fderiv_per hper]

/-- **The asymptotic constants on the sphere.** -/
def cylFields {X : C →ₗ[ℝ] (ℝ × ℝ → κ → ℝ)} (hX : ∀ z, ContDiff ℝ ∞ (X z)) (hper : ∀ z s t, X z (s, t + 1) = X z (s, t))
    (hP : ∀ z p, T.P p (X z p) = X z p) (hz' : ∀ k m, T.AsymAt k (a m) (b m) X) : (cylBundle w hT).EndFields (cylZero w hT) C where
  X := { toFun := fun z => pull (X z)
         map_add' := fun z z' => by rw [map_add]; rfl
         map_smul' := fun r z => by rw [map_smul]; rfl }
  smooth z y hy := pull_smooth w (hX z) (hper z) hy
  proj z y hy := by
    obtain ⟨p, rfl⟩ := exists_pt w hy
    change (cylBundle w hT).P (pt p) (pull (X z) (pt p)) = pull (X z) (pt p)
    rw [P_pt, pull_pt (hper z), hP]
  mem z ℓ m hℓ := by
    have h0 : ∀ q, pull (X z) (pt q) = X z q := pull_pt (hper z)
    have hf : (cylBundle w hT).IsForm ((cylBundle w hT).cr (cylZero w hT) (pull (X z))) := by
      refine ⟨fun y hy v => ?_, fun y hy => EndSystem.EndBundle.cr_pt _ _ hy⟩
      rw [EndSystem.EndBundle.cr_off _ _ hy, _root_.add_apply, _root_.add_apply, ((cylBundle w hT).isForm_dbar _).anti y hy,
        (isZeroOrder_cyl w hT).anti y hy, map_add, neg_add]
    refine (forms_iff w hT hf).2 ?_
    have h1 : (fun p => (cylBundle w hT).cr (cylZero w hT) (pull (X z)) (pt p) (dsz (pt p))) = fun p => (1 / 2 : ℝ) • T.fn (X z) p := funext fun p => by
      rw [cr_pt w hT (fun y hy => (pull_smooth w (hX z) (hper z) hy).mdifferentiableAt (by simp)) (fun p => by rw [h0, hP])]
      simp only [h0]
    rw [h1]
    obtain ⟨f1, f2, -⟩ := fn_facts (T := T) (hX z) (hper z)
    have h2 := cylCl_of_cl (k := ℓ + m) (by omega) f1 f2 ((hz' (ℓ + m) m).left z) ((hz' (ℓ + m) m).right z)
    exact h2.smul (1 / 2)

end Fields

/-! ## 6. The comparison -/

/-- Two Banach spaces with the same functions, for continuous evaluations which separate the points, are isomorphic. -/
theorem exists_equiv {E E' V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*} (f : Y → E →L[ℝ] V) (g : Y → E' →L[ℝ] V) (hf : ∀ x x', (∀ y, f y x = f y x') → x = x')
    (hg : ∀ x x', (∀ y, g y x = g y x') → x = x') (h1 : ∀ x, ∃ x', ∀ y, g y x' = f y x) (h2 : ∀ x', ∃ x, ∀ y, f y x = g y x') :
    ∃ α : E ≃L[ℝ] E', ∀ x y, g y (α x) = f y x := by
  choose A hA using h1
  choose A' hA' using h2
  let L : E →ₗ[ℝ] E' :=
    { toFun := A
      map_add' := fun x x' => hg _ _ fun y => by simp only [map_add, hA]
      map_smul' := fun c x => hg _ _ fun y => by simp only [map_smul, hA, RingHom.id_apply] }
  have hL : ∀ x y, g y (L x) = f y x := hA
  have hcl : IsClosed {q : E × E' | q.2 = L q.1} := by
    have h3 : {q : E × E' | q.2 = L q.1} = ⋂ y, {q | g y q.2 = f y q.1} := by
      ext q; simp only [mem_iInter, mem_ofPred_eq]
      exact ⟨fun h y => by rw [h, hL], fun h => hg _ _ fun y => by rw [h, hL]⟩
    rw [h3]
    exact isClosed_iInter fun y => isClosed_eq ((g y).continuous.comp continuous_snd) ((f y).continuous.comp continuous_fst)
  have hc : Continuous L := L.continuous_of_isClosed_graph (by
    convert hcl using 1; ext q; simp [LinearMap.mem_graph_iff])
  let Le : E ≃ₗ[ℝ] E' := LinearEquiv.ofBijective L ⟨fun x x' h => hf _ _ fun y => by rw [← hL, ← hL, h], fun x' => ⟨A' x', hg _ _ fun y => by rw [hL, hA']⟩⟩
  exact ⟨Le.toContinuousLinearEquivOfContinuous hc, hL⟩

section Compare

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

/-- The value of the representative, as a continuous linear map. -/
def repL {k : ℕ} {a b : ℝ} {ha : 0 ≤ a} {hb : 0 ≤ b} (T : CROp κ) (hk : 2 ≤ k) (p : ℝ × ℝ) : T.Tan₂ k ha hb →L[ℝ] (κ → ℝ) :=
  ContinuousLinearMap.pi fun i => evL hk p ∘L ContinuousLinearMap.proj i ∘L (T.Tan k (le_min ha hb)).subtypeL ∘L
    ContinuousLinearMap.fst ℝ _ _ ∘L (T.Tan₂ k ha hb).subtypeL

lemma repL_apply {k : ℕ} {a b : ℝ} {ha : 0 ≤ a} {hb : 0 ≤ b} (hk : 2 ≤ k) (p : ℝ × ℝ) (x : T.Tan₂ k ha hb) : repL T hk p x = Rep.rep T hk x p := rfl

/-- **The sections of level `m` are the elements of `H^{ℓ+m;a_m,b_m}`**, with equivalent norms. -/
theorem exists_secIso (hℓ : 2 ≤ ℓ) {k : ℕ} (hk : 2 ≤ k) (hkl : k = ℓ + m) :
    ∃ α : (EndSystem.EndBundle.sec (isMatched_cyl w hT) ℓ hℓ) m ≃L[ℝ] T.Tan₂ k (w.posa m).le (w.posb m).le,
      ∀ x p, Rep.rep T hk (α x) p = EndSystem.EndBundle.sev (isMatched_cyl w hT) hℓ m (pt p) x := by
  subst hkl
  refine exists_equiv (fun p => EndSystem.EndBundle.sev (isMatched_cyl w hT) hℓ m (pt p)) (fun p => repL (k := ℓ + m) (ha := (w.posa m).le) (hb := (w.posb m).le) T hk p) (fun x x' h => ?_)
    (fun x x' h => Rep.rep_injective hk (funext h)) (fun x => ?_) fun x' => ?_
  · refine EndSystem.EndBundle.sev_inj _ fun y => ?_
    have h1 := (secs_iff w hT).1 (EndSystem.EndBundle.sev_mem (isMatched_cyl w hT) x)
    have h2 := (secs_iff w hT).1 (EndSystem.EndBundle.sev_mem (isMatched_cyl w hT) x')
    by_cases hy : y ∈ (sphEnd w).pts
    · rcases ne_pt w hy with rfl | rfl
      · exact h1.1.trans h2.1.symm
      · exact h1.2.1.trans h2.2.1.symm
    · obtain ⟨p, rfl⟩ := exists_pt w hy; exact h p
  · obtain ⟨-, -, h1, h2⟩ := (secs_iff w hT).1 (EndSystem.EndBundle.sev_mem (isMatched_cyl w hT) x)
    obtain ⟨v, hv⟩ := Rep.exists_rep (T := T) (ha := (w.posa m).le) (hb := (w.posb m).le) hk h1 h2
    exact ⟨v, fun p => congrFun hv p⟩
  · obtain ⟨h, h1, h2⟩ := exists_secs w hT (hℓ := hℓ) (Rep.rep_cl hk x') (Rep.rep_proj hk x')
    obtain ⟨v, hv⟩ := EndSystem.EndBundle.exists_sec (isMatched_cyl w hT) h1
    exact ⟨v, fun p => (hv _).trans (h2 p)⟩

/-- **The forms of level `m` are the elements of `H^{ℓ+m;a_m,b_m}`**, by `ξ ↦ 2 ξ(∂_s)`, with equivalent norms. -/
theorem exists_formIso (hℓ : 2 ≤ ℓ) (hk : 2 ≤ ℓ + m) :
    ∃ β : ((cylBundle w hT).sp ℓ hℓ) m ≃L[ℝ] T.Tan₂ (ℓ + m) (w.posa m).le (w.posb m).le,
      ∀ x p, Rep.rep T hk (β x) p = (2 : ℝ) • (cylBundle w hT).ev hℓ m (pt p) x (dsz (pt p)) := by
  refine exists_equiv (fun p => (2 : ℝ) • (ContinuousLinearMap.apply ℝ (κ → ℝ) (dsz (pt p)) ∘L (cylBundle w hT).ev hℓ m (pt p))) (fun p => repL (k := ℓ + m) (ha := (w.posa m).le) (hb := (w.posb m).le) T hk p)
    (fun x x' h => ?_) (fun x x' h => Rep.rep_injective hk (funext h)) (fun x => ?_) fun x' => ?_
  · have h1 := EndSystem.EndBundle.ev_mem_forms (B := cylBundle w hT) x
    have h2 := EndSystem.EndBundle.ev_mem_forms (B := cylBundle w hT) x'
    refine ((cylBundle w hT).formEquiv ℓ hℓ m).injective (Subtype.ext (funext fun y => ?_))
    change (cylBundle w hT).ev hℓ m y x = (cylBundle w hT).ev hℓ m y x'
    by_cases hy : y ∈ (sphEnd w).pts
    · exact (h1.1.zero y hy).trans (h2.1.zero y hy).symm
    · obtain ⟨p, rfl⟩ := exists_pt w hy
      have h0 : zt (pt p) ≠ 0 := by rw [zt_pt]; exact expPolar_ne_zero p
      have h3 := smul_right_injective (κ → ℝ) (two_ne_zero (α := ℝ)) (h p)
      rw [← EndSystem.EndBundle.antiForm_eq h1.1 hy hz (pt_zs p) h0, ← EndSystem.EndBundle.antiForm_eq h2.1 hy hz (pt_zs p) h0]
      exact congrArg _ h3
  · have h1 := EndSystem.EndBundle.ev_mem_forms (B := cylBundle w hT) x
    obtain ⟨v, hv⟩ := Rep.exists_rep (T := T) (ha := (w.posa m).le) (hb := (w.posb m).le) hk (((forms_iff w hT h1.1).1 h1).smul 2)
      (fun p => by rw [map_smul, forms_proj w hT h1.1])
    exact ⟨v, fun p => congrFun hv p⟩
  · obtain ⟨ξ, h1, h2⟩ := exists_forms w hT ((Rep.rep_cl hk x').smul (1 / 2)) (fun p => by rw [map_smul, Rep.rep_proj])
    obtain ⟨v, hv⟩ := EndSystem.EndBundle.exists_form (cylBundle w hT) (hℓ := hℓ) h1
    refine ⟨v, fun p => ?_⟩
    change (2 : ℝ) • ((cylBundle w hT).ev hℓ m (pt p) v) (dsz (pt p)) = Rep.rep T hk x' p
    rw [hv, h2, smul_smul]; norm_num

variable {X : C →ₗ[ℝ] (ℝ × ℝ → κ → ℝ)} (hX : ∀ z, ContDiff ℝ ∞ (X z)) (hper : ∀ z s t, X z (s, t + 1) = X z (s, t))
  (hP : ∀ z p, T.P p (X z p) = X z p) (hz' : ∀ k m, T.AsymAt k (a m) (b m) X)
  (hf : ∀ m z i, SmoothW (min (a m) (b m)) fun x => T.fn (X z) x i)

/-- The Cauchy–Riemann operator on the sphere with two weights, with the asymptotic constants. -/
abbrev sphOp (hℓ : 2 ≤ ℓ) := (cylFields w hT hX hper hP hz').crFull (isMatched_cyl w hT) (isZeroOrder_cyl w hT) hℓ

/-- **The Cauchy–Riemann operator on the sphere is `D` on the cylinder**, on every level. -/
theorem exists_compare (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∃ (α : ((ScBanach.const C).prod (EndSystem.EndBundle.sec (isMatched_cyl w hT) (ℓ + 1) (by omega))) m ≃L[ℝ]
        (T.Tan₂ (ℓ + m + 1) (w.posa m).le (w.posb m).le × C))
      (β : ((cylBundle w hT).sp ℓ hℓ) m ≃L[ℝ] T.Tan₂ (ℓ + m) (w.posa m).le (w.posb m).le),
      ∀ x, T.full₂ (ℓ + m) (w.posa m).le (w.posb m).le hX (hf m) (hz' (ℓ + m) m) (α x) = β (sphOp w hT hX hper hP hz' hℓ m x) := by
  have hk : 2 ≤ ℓ + m := by omega
  obtain ⟨α, hα⟩ := exists_secIso w hT (m := m) (ℓ := ℓ + 1) (by omega) (k := ℓ + m + 1) (by omega) (by omega)
  obtain ⟨β, hβ⟩ := exists_formIso w hT hℓ hk
  let γ := (ContinuousLinearEquiv.prodComm ℝ C ((EndSystem.EndBundle.sec (isMatched_cyl w hT) (ℓ + 1) (by omega)) m)).trans
    (α.prodCongr (ContinuousLinearEquiv.refl ℝ C))
  refine ⟨γ, β, ?_⟩
  rintro ⟨z, v⟩
  have e0 : γ (z, v) = (α v, z) := rfl
  refine Rep.rep_injective hk (funext fun p => ?_)
  have e1 := Rep.rep_full₂ (T := T) (hX := hX) (hf := hf m) hk (hz' (ℓ + m) m) (α v) z
  have hv := (secs_iff w hT).1 (EndSystem.EndBundle.sev_mem (isMatched_cyl w hT) v)
  have h0 : ∀ q, pull (X z) (pt q) = X z q := pull_pt (hper z)
  have e2 : ∀ p, Rep.rep T hk (β (sphOp w hT hX hper hP hz' hℓ m (z, v))) p =
      T.fn (fun q => Rep.rep T (show 2 ≤ ℓ + m + 1 by omega) (α v) q + X z q) p := fun p => by
    rw [hβ, EndSystem.EndBundle.EndFields.crFull_ev]
    refine (congrArg ((2 : ℝ) • ·) (cr_pt w hT (fun y hy => ?_) (fun p => ?_) p)).trans ?_
    · exact (EndSystem.EndBundle.mdiff_of_maps (by omega) (EndSystem.EndBundle.sev_mem (isMatched_cyl w hT) v).1 hy).add
        ((pull_smooth w (hX z) (hper z) hy).mdifferentiableAt (by simp))
    · change T.P p (_ + pull (X z) (pt p)) = _ + pull (X z) (pt p)
      rw [map_add, h0, hP, hv.2.2.2]
    · have e3 : (fun q => EndSystem.EndBundle.sev (isMatched_cyl w hT) (ℓ := ℓ + 1) (by omega) m (pt q) v +
          (cylFields w hT hX hper hP hz').X z (pt q)) = fun q => Rep.rep T (show 2 ≤ ℓ + m + 1 by omega) (α v) q + X z q := funext fun q =>
        congrArg₂ (· + ·) (hα v q).symm (h0 q)
      beta_reduce
      rw [e3, smul_smul]; norm_num
  have c1 := (Rep.rep_cl hk (T.full₂ (ℓ + m) (w.posa m).le (w.posb m).le hX (hf m) (hz' (ℓ + m) m) (α v, z))).pos
  have c2 := (Rep.rep_cl hk (β (sphOp w hT hX hper hP hz' hℓ m (z, v)))).pos
  rw [e0]
  funext i
  refine congrFun (gwIsoQ_rep_unique ((continuous_apply i).comp c1.continuous) ((continuous_apply i).comp c2.continuous)
    (fun s t => congrFun (c1.per s t) i) (fun s t => congrFun (c2.per s t) i) ?_) p
  filter_upwards [e1] with y hy
  exact congrFun (hy.trans (e2 y).symm) i

/-- The index of operators which are conjugate by isomorphisms. -/
theorem index_conj {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (α : E₁ ≃L[ℝ] E₂) (β : F₁ ≃L[ℝ] F₂) {S : E₁ →L[ℝ] F₁} {T : E₂ →L[ℝ] F₂}
    (h : ∀ x, T (α x) = β (S x)) (h1 : HasFiniteIndex T.toLinearMap) (h2 : IsClosed (T.range : Set F₂)) :
    HasFiniteIndex S.toLinearMap ∧ IsClosed (S.range : Set F₁) ∧ fredholmIndex S = fredholmIndex T := by
  have e : S.toLinearMap = ((β.symm.toLinearEquiv : F₂ →ₗ[ℝ] F₁) ∘ₗ T.toLinearMap) ∘ₗ (α.toLinearEquiv : E₁ →ₗ[ℝ] E₂) := LinearMap.ext fun x =>
    ((β.symm_apply_apply (S x)).symm.trans (congrArg β.symm (h x).symm))
  have f1 := h1.comp (HasFiniteIndex.equiv β.symm.toLinearEquiv)
  have f2 := (HasFiniteIndex.equiv α.toLinearEquiv).comp f1
  refine ⟨e ▸ f2, ?_, ?_⟩
  · have h3 : (S.range : Set F₁) = β ⁻¹' (T.range : Set F₂) := by
      ext y; constructor
      · rintro ⟨x, rfl⟩; exact ⟨α x, h x⟩
      · rintro ⟨z, hz⟩
        refine ⟨α.symm z, β.injective ?_⟩
        have := h (α.symm z)
        rw [α.apply_symm_apply] at this
        exact this.symm.trans hz
    rw [h3]; exact h2.preimage β.continuous
  · have g1 := linIndex_comp h1 (HasFiniteIndex.equiv β.symm.toLinearEquiv)
    have g2 := linIndex_comp (HasFiniteIndex.equiv α.toLinearEquiv) f1
    rw [linIndex_equiv, add_zero] at g1
    rw [linIndex_equiv, zero_add, g1] at g2
    rw [fredholmIndex, e]; exact g2

/-- **The index on the sphere is the index on the cylinder.** -/
theorem index_cyl (hℓ : 2 ≤ ℓ) (m : ℕ)
    (h1 : HasFiniteIndex (T.full₂ (ℓ + m) (w.posa m).le (w.posb m).le hX (hf m) (hz' (ℓ + m) m)).toLinearMap)
    (h2 : IsClosed ((T.full₂ (ℓ + m) (w.posa m).le (w.posb m).le hX (hf m) (hz' (ℓ + m) m)).range : Set (T.Tan₂ (ℓ + m) (w.posa m).le (w.posb m).le))) :
    HasFiniteIndex (sphOp w hT hX hper hP hz' hℓ m).toLinearMap ∧ IsClosed ((sphOp w hT hX hper hP hz' hℓ m).range : Set (((cylBundle w hT).sp ℓ hℓ) m)) ∧
      fredholmIndex (sphOp w hT hX hper hP hz' hℓ m) = fredholmIndex (T.full₂ (ℓ + m) (w.posa m).le (w.posb m).le hX (hf m) (hz' (ℓ + m) m)) := by
  obtain ⟨α, β, h⟩ := exists_compare w hT hX hper hP hz' hf hℓ m
  exact index_conj α β h h1 h2

end Compare

end CylEnd

/-! ## 7. The index formula for maps asymptotic to periodic orbits -/

end SFT

namespace SFT.Fredholm

section Maps

open SFT.Orbit SFT.Filler SFT.CylEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {Pm Pp : PeriodicOrbit E Q}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : ComplexStr F} {φm φp : SpecialCoord J J₀}
  {Φ : Q → ι → ℝ} {δ δm δp : ℕ → ℝ}

/-- `J̃` along a map is a complex structure on the bundle `ũ^* T(ℝ × Q)`. -/
theorem isCx_crop (u : AsymMap Φ δ φm Pm φp Pp) (𝒜 : Ambient J Φ) : IsCx (u.crop 𝒜) := by
  have key : ∀ x (v : ℝ × (ι → ℝ)), ∃ (r : ℝ) (η : E), u.proj 𝒜 x v = (r, tanMap E Φ (u.v x) η) := fun x v => by
    obtain ⟨η, hη⟩ := 𝒜.pr_mem (u.v x) v.2
    exact ⟨v.1, η, by rw [AsymMap.proj, idProd_apply, hη]⟩
  constructor
  · intro x v
    obtain ⟨r, η, h⟩ := key x (vecE ι v)
    simp only [AsymMap.crop, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, h, 𝒜.ext_A]
    congr 1
    rw [AsymMap.proj, idProd_apply, 𝒜.pr_tan]
  · intro x v
    obtain ⟨r, η, h⟩ := key x (vecE ι v)
    simp only [AsymMap.crop, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, h, 𝒜.ext_A]
    rw [← map_neg, Prod.mk.eta, J.Jtilde_Jtilde]
    congr 1
    simp only [Prod.neg_mk, map_neg]

lemma proj_fieldL (u : AsymMap Φ δ φm Pm φp Pp) (𝒜 : Ambient J Φ) (z : ℂ × ℂ) (x : ℝ × ℝ) : (u.crop 𝒜).P x (u.fieldL z x) = u.fieldL z x := by
  change (vecE ι).symm (u.proj 𝒜 x (vecE ι ((vecE ι).symm (u.field z x)))) = (vecE ι).symm (u.field z x)
  rw [ContinuousLinearEquiv.apply_symm_apply, AsymMap.proj, idProd_apply, AsymMap.field, 𝒜.pr_tan]

lemma per_fieldL (u : AsymMap Φ δ φm Pm φp Pp) (z : ℂ × ℂ) (s t : ℝ) : u.fieldL z (s, t + 1) = u.fieldL z (s, t) :=
  congrArg (vecE ι).symm (u.per_field z s t)

namespace AsymMap₂

variable (u : AsymMap₂ Φ δm δp φm Pm φp Pp) (𝒜 : Ambient J Φ) (hPm : IsReebOrbit H Pm) (hPp : IsReebOrbit H Pp) (hφm : φm.IsFor Pm) (hφp : φp.IsFor Pp)
  (hm : StrictMono δm) (hp : StrictMono δp) (hm2 : ∀ m, δm m < 2 * Real.pi) (hp2 : ∀ m, δp m < 2 * Real.pi)

include u hm hp hm2 hp2 in
theorem weights : Weights δm δp := ⟨u.pos_m, u.pos_p, hm, hp, hm2, hp2⟩

/-- **The linearized operator at a map asymptotic to periodic orbits**, on the sphere with weights `δ₋_m` at `∞` and `δ₊_m` at `0`, with the
asymptotic constants `ℂ ⊕ ℂ`; an sc-operator. -/
abbrev opSphere {ℓ : ℕ} (hℓ : 2 ≤ ℓ) := sphOp (ℓ := ℓ) (u.weights hm hp hm2 hp2) (isCx_crop u.toAsymMap 𝒜) (u.contDiff_fieldL 𝒜) (per_fieldL u.toAsymMap)
  (proj_fieldL u.toAsymMap 𝒜) (u.asymAt 𝒜 hPm hPp hφm hφp hm hp) hℓ

end AsymMap₂

variable [T2Space Q] {φm φp : StdCoord J}

/-- **The index formula on the sphere with weights**: on every level the operator has the index of the formula for the cylinder. -/
theorem AsymMap₂.index_sphere (u : AsymMap₂ Φ δm δp φm Pm φp Pp) (𝒜 : Ambient J Φ) (hPm : IsReebOrbit H Pm) (hPp : IsReebOrbit H Pp)
    (hφm : φm.IsFor Pm) (hφp : φp.IsFor Pp) (hm : StrictMono δm) (hp : StrictMono δp) (hm2 : ∀ m, δm m < 2 * Real.pi) (hp2 : ∀ m, δp m < 2 * Real.pi)
    (am : ∀ m, IsAdmissibleWeight J Pm (δm m)) (ap : ∀ m, IsAdmissibleWeight J Pp (δp m)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    HasFiniteIndex (u.opSphere 𝒜 hPm hPp hφm hφp hm hp hm2 hp2 hℓ m).toLinearMap ∧
      IsClosed ((u.opSphere 𝒜 hPm hPp hφm hφp hm hp hm2 hp2 hℓ m).range : Set (((cylBundle (u.weights hm hp hm2 hp2) (isCx_crop u.toAsymMap 𝒜)).sp ℓ hℓ) m)) ∧
      fredholmIndex (u.opSphere 𝒜 hPm hPp hφm hφp hm hp hm2 hp2 hℓ m) =
        orbitIndex hPp hφp ((ap 0).isNondegenerate hPp) - orbitIndex hPm hφm ((am 0).isNondegenerate hPm) + 2 + 2 * u.chern := by
  obtain ⟨h1, h2, h3⟩ := u.index_chern 𝒜 hPm hPp hφm hφp hm hp hm2 hp2 am ap ℓ m (by omega)
  obtain ⟨g1, g2, g3⟩ := index_cyl (u.weights hm hp hm2 hp2) (isCx_crop u.toAsymMap 𝒜) (u.contDiff_fieldL 𝒜) (per_fieldL u.toAsymMap)
    (proj_fieldL u.toAsymMap 𝒜) (u.asymAt 𝒜 hPm hPp hφm hφp hm hp) (u.smoothW_field 𝒜 hPm hPp hφm hφp (strictMono_min hm hp)) hℓ m h1 h2
  exact ⟨g1, g2, g3.trans h3⟩

/-- **The index formula for every weight sequence** of Definition 18.21, on the sphere with the weights `δ_m(P₋)`, `δ_m(P₊)`. -/
theorem AsymMap₂.index_sphere_weightSequence (d : WeightSequence J) (Pm Pp : orbits H)
    (u : AsymMap₂ Φ (fun m => (d.δ m).δ (some Pm)) (fun m => (d.δ m).δ (some Pp)) φm Pm.1 φp Pp.1) (𝒜 : Ambient J Φ) (hφm : φm.IsFor Pm.1)
    (hφp : φp.IsFor Pp.1) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    HasFiniteIndex (u.opSphere 𝒜 Pm.2 Pp.2 hφm hφp (d.strictMono _) (d.strictMono _) (fun m => (d.δ m).lt _) (fun m => (d.δ m).lt _) hℓ m).toLinearMap ∧
      fredholmIndex (u.opSphere 𝒜 Pm.2 Pp.2 hφm hφp (d.strictMono _) (d.strictMono _) (fun m => (d.δ m).lt _) (fun m => (d.δ m).lt _) hℓ m) =
        orbitIndex Pp.2 hφp (((d.δ 0).admissible Pp).isNondegenerate Pp.2) - orbitIndex Pm.2 hφm (((d.δ 0).admissible Pm).isNondegenerate Pm.2) +
          2 + 2 * u.chern := by
  obtain ⟨h1, -, h3⟩ := u.index_sphere 𝒜 Pm.2 Pp.2 hφm hφp (d.strictMono _) (d.strictMono _) (fun m => (d.δ m).lt _) (fun m => (d.δ m).lt _)
    (fun m => (d.δ m).admissible Pm) (fun m => (d.δ m).admissible Pp) hℓ m
  exact ⟨h1, h3⟩

/-- **All hypotheses hold for the trivial cylinder** over a periodic orbit, with any two sequences of admissible weights; the index is `2`. -/
theorem trivCyl₂_index_sphere {φ : StdCoord J} {P : PeriodicOrbit E Q} (𝒜 : Ambient J Φ) (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (hm : StrictMono δm)
    (hp : StrictMono δp) (hm2 : ∀ m, δm m < 2 * Real.pi) (hp2 : ∀ m, δp m < 2 * Real.pi) (am : ∀ m, IsAdmissibleWeight J P (δm m))
    (ap : ∀ m, IsAdmissibleWeight J P (δp m)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    fredholmIndex ((trivCyl₂ 𝒜.emb (fun m => (am m).1) (fun m => (ap m).1) φ P).opSphere 𝒜 hP hP hφ hφ hm hp hm2 hp2 hℓ m) = 2 :=
  ((AsymMap₂.index_sphere _ 𝒜 hP hP hφ hφ hm hp hm2 hp2 am ap hℓ m).2.2.trans
    (AsymMap₂.index_chern _ 𝒜 hP hP hφ hφ hm hp hm2 hp2 am ap ℓ m (by omega)).2.2.symm).trans (trivCyl₂_index 𝒜 hP hφ hm hp hm2 hp2 am ap ℓ m (by omega))

end Maps

end SFT.Fredholm
