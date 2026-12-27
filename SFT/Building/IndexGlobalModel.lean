import SFT.Building.IndexGlobalLoop
import SFT.Building.IndexBundle
import SFT.Building.MapSpaceCenter

/-!
# Frames near the special points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3. The local frames for the construction of a frame over a punctured surface.

* `exists_cx_equiv`: a real space of dimension `2n` with a complex structure is `ℂ^n`.
* `exists_fib`: for `T³ = -T` of rank `2n` an injective complex linear map `g : F₀ → F` with values in the image of `T`; `fibF T` is a choice, which depends only on `T`.
* `lam g T = ½ (P g - T g i)`, `P = -T²`: a complex linear map into the image of `T`, equal to `g` if `T g = g i`. So `lam (fibF (K z)) (K y)` is a frame near `z`, also if `z` is a nodal point; at the two points of
  a nodal pair the values are equal.
* `lamL g T`: its left inverse, with `lam g T ∘ lamL g T = P`.
* `Values B F₀`: the conditions on `K` at the points of the nodal pairs.
* `exists_step`: a frame off a finite set `E` can be changed near a point `z` such that it is the given local frame there; the change needs a second point `x` of the same component, near which the frame is changed too.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev SFT.Fredholm

noncomputable section

namespace SFT.Global

local notation "S¹" => AddCircle (1 : ℝ)

variable {X : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀]

/-! ## 1. Linear algebra -/

variable (F₀) in
/-- **A space of dimension `2n` with a complex structure is `ℂ^n`.** -/
theorem exists_cx_equiv {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] (J : G →L[ℝ] G) (hJ : ∀ v, J (J v) = -v) (hd : finrank ℝ G = 2 * finrank ℂ F₀) :
    ∃ e : G ≃L[ℝ] F₀, ∀ v, e (J v) = Complex.I • e v := by
  obtain ⟨k, T, hT⟩ := exists_cxE J hJ
  have h1 : finrank ℂ (CxE k) = k := finrank_euclideanSpace_fin
  have h2 : finrank ℝ (CxE k) = 2 * k := by rw [finrank_real_of_complex, h1]
  have h3 : k = finrank ℂ F₀ := by have := T.toLinearEquiv.finrank_eq; omega
  let e : CxE k ≃L[ℂ] F₀ := (LinearEquiv.ofFinrankEq (CxE k) F₀ (h1.trans h3)).toContinuousLinearEquiv
  refine ⟨T.symm.trans (LinearEquiv.toContinuousLinearEquiv (e.toLinearEquiv.restrictScalars ℝ)), fun v => ?_⟩
  obtain ⟨w, rfl⟩ := T.surjective v
  change e (T.symm (J (T w))) = Complex.I • e (T.symm (T w))
  rw [hT, T.symm_apply_apply, T.symm_apply_apply]
  exact map_smul e Complex.I w

variable (F₀) in
/-- `T³ = -T`, of rank `2 dim_ℂ F₀`. -/
def IsCxMap (T : F →L[ℝ] F) : Prop := (∀ v, T (T (T v)) = -T v) ∧ finrank ℝ (LinearMap.range (T : F →ₗ[ℝ] F)) = 2 * finrank ℂ F₀

theorem exists_fib {T : F →L[ℝ] F} (hT : IsCxMap F₀ T) : ∃ g : F₀ →L[ℝ] F, Injective g ∧ ∀ v, T (g v) = g (Complex.I • v) := by
  let G : Submodule ℝ F := LinearMap.range (T : F →ₗ[ℝ] F)
  let J : G →L[ℝ] G := (T ∘L G.subtypeL).codRestrict G fun v => ⟨v, rfl⟩
  obtain ⟨e, he⟩ := exists_cx_equiv F₀ J (fun ⟨v, w, hw⟩ => Subtype.ext (by
    change T (T v) = -v
    rw [← hw]; exact hT.1 w)) hT.2
  refine ⟨G.subtypeL ∘L (e.symm : F₀ →L[ℝ] G), Subtype.val_injective.comp e.symm.injective, fun v => ?_⟩
  change ((J (e.symm v) : G) : F) = (e.symm (Complex.I • v) : G)
  refine congrArg _ (e.injective ?_)
  rw [he, e.apply_symm_apply, e.apply_symm_apply]

open Classical in
variable (F₀) in
/-- A choice of `g`. -/
def fibF (T : F →L[ℝ] F) : F₀ →L[ℝ] F := if h : IsCxMap F₀ T then (exists_fib h).choose else 0

lemma fibF_inj {T : F →L[ℝ] F} (hT : IsCxMap F₀ T) : Injective (fibF F₀ T) := by rw [fibF, dif_pos hT]; exact (exists_fib hT).choose_spec.1

lemma fibF_cplx {T : F →L[ℝ] F} (hT : IsCxMap F₀ T) (v : F₀) : T (fibF F₀ T v) = fibF F₀ T (Complex.I • v) := by rw [fibF, dif_pos hT]; exact (exists_fib hT).choose_spec.2 v

variable (F₀) in
/-- The multiplication with `i`. -/
def mI : F₀ →L[ℝ] F₀ := (Complex.I • ContinuousLinearMap.id ℂ F₀).restrictScalars ℝ

/-- `½ (P g - T g i)`. -/
def lam (g : F₀ →L[ℝ] F) (T : F →L[ℝ] F) : F₀ →L[ℝ] F := (1 / 2 : ℝ) • (-(T ∘L (T ∘L g)) - T ∘L (g ∘L mI F₀))

lemma lam_apply (g : F₀ →L[ℝ] F) (T : F →L[ℝ] F) (v : F₀) : lam g T v = (1 / 2 : ℝ) • (-T (T (g v)) - T (g (Complex.I • v))) := rfl

lemma contDiff_lam (g : F₀ →L[ℝ] F) : ContDiff ℝ ∞ (lam g) :=
  ((contDiff_id.clm_comp (contDiff_id.clm_comp contDiff_const)).neg.sub (contDiff_id.clm_comp contDiff_const)).const_smul (1 / 2 : ℝ)

lemma lam_cplx (g : F₀ →L[ℝ] F) {T : F →L[ℝ] F} (hT : ∀ v, T (T (T v)) = -T v) (v : F₀) : T (lam g T v) = lam g T (Complex.I • v) := by
  rw [lam_apply, lam_apply, smul_smul, Complex.I_mul_I, neg_one_smul, map_smul, map_sub, map_neg, hT, map_neg, map_neg]
  congr 1; abel

lemma lam_self {T : F →L[ℝ] F} (hT : IsCxMap F₀ T) : lam (fibF F₀ T) T = fibF F₀ T := ContinuousLinearMap.ext fun v => by
  rw [lam_apply, fibF_cplx hT, fibF_cplx hT, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, sub_neg_eq_add, neg_neg, ← two_smul ℝ, smul_smul]
  norm_num

/-- A complex linear injective map into the image of `T` is onto the image. -/
lemma mem_range_of_cplx {g : F₀ →L[ℝ] F} {T : F →L[ℝ] F} (hT : IsCxMap F₀ T) (hg : Injective g) (hc : ∀ v, T (g v) = g (Complex.I • v)) (v : F) : T v ∈ range g := by
  have h1 : LinearMap.range (g : F₀ →ₗ[ℝ] F) ≤ LinearMap.range (T : F →ₗ[ℝ] F) := by
    rintro _ ⟨w, rfl⟩
    refine ⟨-g (Complex.I • w), ?_⟩
    change T (-g (Complex.I • w)) = g w
    rw [map_neg, hc, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_neg]
  have h2 := Submodule.eq_of_le_of_finrank_eq h1 (by rw [LinearMap.finrank_range_of_inj (f := (g : F₀ →ₗ[ℝ] F)) hg, hT.2, finrank_real_of_complex])
  have h3 : T v ∈ LinearMap.range (T : F →ₗ[ℝ] F) := ⟨v, rfl⟩
  rw [← h2] at h3
  exact h3

/-- The left inverse of `g`, applied to `P v`. -/
def lInv (g : F₀ →L[ℝ] F) (T : F →L[ℝ] F) : F →L[ℝ] F₀ := lft F₀ F g ∘L (-(T ∘L T))

lemma lInv_left {g : F₀ →L[ℝ] F} {T : F →L[ℝ] F} (hg : Injective g) (hc : ∀ v, T (g v) = g (Complex.I • v)) (v : F₀) : lInv g T (g v) = v := by
  change lft F₀ F g (-T (T (g v))) = v
  rw [hc, hc, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, map_neg, map_neg, neg_neg, lft_apply hg]

lemma lInv_right {g : F₀ →L[ℝ] F} {T : F →L[ℝ] F} (hT : IsCxMap F₀ T) (hg : Injective g) (hc : ∀ v, T (g v) = g (Complex.I • v)) (v : F) : g (lInv g T v) = -T (T v) := by
  obtain ⟨w, hw⟩ := mem_range_of_cplx hT hg hc (-T v)
  rw [map_neg] at hw
  change g (lft F₀ F g (-T (T v))) = _
  rw [← hw, lft_apply hg]

/-- The left inverse of `lam g T`. -/
def lamL (g : F₀ →L[ℝ] F) (T : F →L[ℝ] F) : F →L[ℝ] F₀ := lInv (lam g T) T

/-- `lam` and `lamL` near `T`. -/
lemma lam_near {T : F →L[ℝ] F} (hT : IsCxMap F₀ T) : ∀ᶠ T' in 𝓝 T, Injective (lam (fibF F₀ T) T') ∧ ContDiffAt ℝ ∞ (lamL (fibF F₀ T)) T' := by
  have h0 : Injective (lam (fibF F₀ T) T) := by rw [lam_self hT]; exact fibF_inj hT
  have h1 : ∀ᶠ T' in 𝓝 T, Injective (lam (fibF F₀ T) T') := (contDiff_lam (fibF F₀ T)).continuous.continuousAt.eventually (contDiffAt_lft h0).2
  filter_upwards [h1] with T' h
  exact ⟨h, ((contDiffAt_lft h).1.comp T' (contDiff_lam _).contDiffAt).clm_comp (contDiffAt_id.clm_comp contDiffAt_id).neg⟩

/-! ## 2. The values at the nodal points -/

variable {W : EndSystem X}

variable (F₀) in
/-- **The bundle has rank `dim_ℂ F₀`, also at the points of the nodal pairs**, where `K` has a limit of every class of the system, with equal values at the two points of a pair. -/
structure Values (B : W.EndBundle F) : Prop where
  cx : ∀ x ∉ W.Γ, IsCxMap F₀ (B.K x)
  lim : ∀ x ∈ W.pts, x ∉ W.Γ → ∃ φ, X.IsHolChart φ x ∧ ∀ k m, 2 ≤ k → EndClass k (W.w m x) (fun p => B.K (X.polar φ p)) (B.K x)
  pair : ∀ x y, s(x, y) ∈ W.D → B.K x = B.K y

variable {B : W.EndBundle F}

lemma mem_pts_of_Γ {x : X.S} (hx : x ∈ W.Γ) : x ∈ W.pts := Or.inl hx

namespace Values

variable (hB : Values F₀ B)
include hB

lemma cx' {y : X.S} (hy : y ∉ W.pts) : IsCxMap F₀ (B.K y) := hB.cx y fun h => hy (mem_pts_of_Γ h)

lemma isCx : IsCx B.K W.ptsᶜ := ⟨W.finite_pts.isClosed.isOpen_compl, fun y hy => B.K_coeff.smooth y hy, fun _ hy => (hB.cx' hy).1⟩

lemma tendsto {z : X.S} (hz : z ∉ W.Γ) : Tendsto B.K (𝓝[≠] z) (𝓝 (B.K z)) := by
  by_cases h : z ∈ W.pts
  · obtain ⟨φ, hφ, h1⟩ := hB.lim z h hz
    intro U hU
    obtain ⟨s, hs⟩ := (h1 3 0 (by norm_num)).eventually le_rfl hU
    exact hφ.eventually_of_polar_ge hs
  · exact (B.K_coeff.smooth z h).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

variable (F₀ B) in
omit hB in
/-- The frame near `z`. -/
def mdl (z y : X.S) : F₀ →L[ℝ] F := lam (fibF F₀ (B.K z)) (B.K y)

omit hB in
lemma mdl_smooth (z : X.S) {y : X.S} (hy : y ∉ W.pts) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F₀ →L[ℝ] F) ∞ (mdl F₀ B z) y := (contDiff_lam _).contDiffAt.contMDiffAt.comp y (B.K_coeff.smooth y hy)

lemma mdl_cplx (z : X.S) {y : X.S} (hy : y ∉ W.pts) (v : F₀) : B.K y (mdl F₀ B z y v) = mdl F₀ B z y (Complex.I • v) := lam_cplx _ (hB.cx' hy).1 v

/-- **The frame near a point which is not a puncture.** -/
theorem exists_mdl {z : X.S} (hz : z ∉ W.Γ) : ∃ O : Set X.S, IsOpen O ∧ z ∈ O ∧ IsFr B.K (O \ {z}) (mdl F₀ B z) ∧ (z ∉ W.pts → IsFr B.K O (mdl F₀ B z)) := by
  have h0 : Injective (mdl F₀ B z z) := by rw [mdl, lam_self (hB.cx z hz)]; exact fibF_inj (hB.cx z hz)
  have h1 : ∀ᶠ y in 𝓝[≠] z, Injective (mdl F₀ B z y) := ((hB.tendsto hz).eventually (lam_near (hB.cx z hz))).mono fun y h => h.1
  have h2 : ∀ᶠ y in 𝓝 z, (y ≠ z → y ∉ W.pts) := by
    have := (EndSystem.eventually_ne_notMem (W := W) z)
    exact (eventually_nhdsWithin_iff.1 this).mono fun y h h' => h h'
  obtain ⟨O, hO, hOo, hzO⟩ := _root_.eventually_nhds_iff.1 ((eventually_nhdsWithin_iff.1 h1).and h2)
  refine ⟨O, hOo, hzO, ⟨hOo.sdiff isClosed_singleton, fun _ hy => mdl_smooth z ((hO _ hy.1).2 hy.2), fun y hy => hB.mdl_cplx z ((hO y hy.1).2 hy.2), fun y hy => (hO y hy.1).1 hy.2⟩, fun hzp => ?_⟩
  have h3 : ∀ y ∈ O, y ∉ W.pts := fun y hy => by
    by_cases h : y = z
    · rw [h]; exact hzp
    · exact (hO y hy).2 h
  exact ⟨hOo, fun y hy => mdl_smooth z (h3 y hy), fun y hy => hB.mdl_cplx z (h3 y hy), fun y hy => by
    by_cases h : y = z
    · rw [h]; exact h0
    · exact (hO y hy).1 h⟩

/-- A frame has the fibres as images. -/
lemma mem_range {Ω : Set X.S} (hΩ : Ω ⊆ W.ptsᶜ) {G : X.S → F₀ →L[ℝ] F} (hG : IsFr B.K Ω G) : ∀ y ∈ Ω, ∀ v, B.K y v ∈ range (G y) :=
  fun y hy => mem_range_of_cplx (hB.cx' (hΩ hy)) (hG.inj y hy) (hG.cplx y hy)

end Values

/-! ## 3. The change of the frame near one point -/

section Step

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V}

/-- A path from `β(0)` to `1`. -/
theorem exists_gamma (β : UnitaryLoop J₀) : ∃ γ : ℝ → V →L[ℝ] V, ContDiff ℝ ∞ γ ∧ (∀ t v, γ t (J₀.J v) = J₀.J (γ t v)) ∧ (∀ t, Injective (γ t)) ∧ (∀ v, γ 1 v = v) ∧
    ∀ v, γ 0 v = β.U ((0 : ℝ) : S¹) v := by
  obtain ⟨u, h1, h2, h3, h4⟩ := J₀.exists_unitary_path (N := β.U ((0 : ℝ) : S¹)) (β.complex _) (β.isom _)
  have hi : ∀ t, Injective (u t) := fun t => (injective_iff_map_eq_zero _).2 fun v hv => by
    have := h3 t v v
    rw [hv, inner_zero_left] at this
    exact inner_self_eq_zero.1 this.symm
  let q : V ≃L[ℝ] V := (LinearEquiv.ofInjectiveEndo (u 0 : V →ₗ[ℝ] V) (hi 0)).toContinuousLinearEquiv
  have hq : ∀ v, u 0 (q.symm v) = v := fun v => q.apply_symm_apply v
  refine ⟨fun t => u (1 - t) ∘L (q.symm : V →L[ℝ] V), (h1.comp (contDiff_const.sub contDiff_id)).clm_comp contDiff_const, fun t v => ?_, fun t => (hi _).comp q.symm.injective, fun v => ?_, fun v => ?_⟩
  · change u (1 - t) (q.symm (J₀.J v)) = J₀.J (u (1 - t) (q.symm v))
    rw [← h2]
    exact congrArg _ (hi 0 (by rw [hq, h2, hq]))
  · change u (1 - 1) (q.symm v) = v
    rw [sub_self, hq]
  · change u (1 - 0) (q.symm v) = _
    have h5 := h4 0 (q.symm v)
    rw [zero_add, hq] at h5
    rw [sub_zero, h5]

variable {K : X.S → F →L[ℝ] F}

/-- **The frame near one point.** A frame off the finite set `E` is changed such that it is `Λ` near `z`; near the points of `E` other than `z` and `x` it is not changed. -/
theorem exists_step_aux (e : V ≃L[ℝ] F₀) (he : ∀ v, e (J₀.J v) = Complex.I • e v) {E : Set X.S} (hE : E.Finite) {z x : X.S} (hzE : z ∈ E) (hxE : x ∈ E) (hzx : z ≠ x) (hc : z ∈ connectedComponent x) {O : Set X.S} (hO : IsOpen O) (hz : z ∈ O)
    {Λ : X.S → F₀ →L[ℝ] F} (hΛ : IsFr K (O \ {z}) Λ) (hr : ∀ y ∈ O \ {z}, ∀ v, K y v ∈ range (Λ y)) {G : X.S → F₀ →L[ℝ] F} (hG : IsFr K Eᶜ G) :
    ∃ G' : X.S → F₀ →L[ℝ] F, IsFr K Eᶜ G' ∧ (∀ᶠ y in 𝓝[≠] z, G' y = Λ y) ∧ ∀ t ∈ E, t ≠ z → t ≠ x → G' =ᶠ[𝓝 t] G := by
  obtain ⟨φ, hφ, hT⟩ := exists_phase hc hzx
  let O' : Set X.S := O ∩ (E \ {z})ᶜ
  have hO' : IsOpen O' := hO.inter (hE.subset sdiff_subset).isClosed.isOpen_compl
  have hzO' : z ∈ O' := ⟨hz, fun h => h.2 rfl⟩
  have hsub : O' \ {z} ⊆ O \ {z} := fun y hy => ⟨hy.1.1, hy.2⟩
  obtain ⟨D, -, -, hD⟩ := exists_surgery hφ hO' hzO' (hΛ.mono (hO'.sdiff isClosed_singleton) hsub) (fun y hy => hr y (hsub hy)) e he
  obtain ⟨G₁, β, hβ, hG₁, h1, s₁, h2⟩ := hD Eᶜ G (by rw [compl_compl]; exact hE.countable) hG
  have hG₁' : IsFr K Eᶜ G₁ := hG₁.mono hG.isOpen fun y hy => ⟨Or.inl hy, fun h => hy (by rw [show y = z from h]; exact hzE)⟩
  obtain ⟨g, g1, g2, g3⟩ := hT (E \ {z, x}) (hE.subset sdiff_subset) (fun h => h.2 (Or.inl rfl)) (fun h => h.2 (Or.inr rfl))
  obtain ⟨γ, c1, c2, c3, c4, c5⟩ := exists_gamma β
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) z).mem_iff.1 (hO'.mem_nhds hzO')
  obtain ⟨H, hH, hHp, H1, H2, H3, H4⟩ : ∃ H : ℝ × ℝ → V →L[ℝ] V, ContDiff ℝ ∞ H ∧ (∀ s t, H (s, t + 1) = H (s, t)) ∧ (∀ p v, H p (J₀.J v) = J₀.J (H p v)) ∧ (∀ p, Injective (H p)) ∧
      (∀ (p : ℝ × ℝ) v, β.U (p.2 : S¹) (H p v) = v) ∧ ∀ v, H (0, 0) (β.U ((0 : ℝ) : S¹) v) = v :=
    ⟨fun p => β.inv.U (p.2 : S¹), ContDiff.comp (g := fun t : ℝ => β.inv.U (t : S¹)) hβ.inv contDiff_snd, fun s t => by simp only [AddCircle.coe_add_period], fun p v => β.inv.complex _ v,
      fun p => β.inv.injective _, fun p v => β.apply_inv _ v, fun v => β.inv_apply _ v⟩
  let N : X.S → F₀ →L[ℝ] F₀ := fun y => cj e (H (cyl (g y)) ∘L γ (χ y))
  have hN : ∀ y, y ≠ z → y ≠ x → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F₀ →L[ℝ] F₀) ∞ N y := fun y hy hy' => by
    have a1 := contMDiffAt_cyl (g1 y hy hy').1 (g1 y hy hy').2 hH.contMDiff hHp
    have a2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V →L[ℝ] V) ∞ (fun y => γ (χ y)) y := c1.contDiffAt.contMDiffAt.comp y (χ.contMDiff y)
    exact (contDiff_cj e).contDiffAt.contMDiffAt.comp y (a1.clm_comp a2)
  have hne : ∀ y ∈ Eᶜ, y ≠ z ∧ y ≠ x := fun y hy => ⟨fun h => hy (h ▸ hzE), fun h => hy (h ▸ hxE)⟩
  refine ⟨fun y => G₁ y ∘L N y, ⟨hG.isOpen, fun y hy => (hG₁'.smooth y hy).clm_comp (hN y (hne y hy).1 (hne y hy).2), fun y hy v => ?_, fun y hy => ?_⟩, ?_, fun t ht htz htx => ?_⟩
  · change K y (G₁ y (N y v)) = G₁ y (N y (Complex.I • v))
    rw [hG₁'.cplx y hy, show N y (Complex.I • v) = Complex.I • N y v from cj_cplx he (fun w => by
      change H _ (γ _ (J₀.J w)) = J₀.J (H _ (γ _ w))
      rw [c2, H1]) v]
  · exact (hG₁'.inj y hy).comp (cj_injective e ((H2 _).comp (c3 _)))
  · obtain ⟨s₂, h3⟩ := hφ.exists_polar_mem (inter_mem g2 (nhdsWithin_le_nhds χ.eventuallyEq_one))
    refine hφ.eventually_of_polar_ge (s := max s₁ s₂) fun p hp => ?_
    have h4 := h3 p ((le_max_right _ _).trans hp)
    have h5 : g (X.polar φ p) = φ (X.polar φ p) := h4.2.1
    have h6 : χ (X.polar φ p) = 1 := h4.2.2
    have h7 : φ (X.polar φ p) = expPolar p := φ.right_inv h4.1
    refine ContinuousLinearMap.ext fun v => ?_
    change G₁ (X.polar φ p) (e (H (cyl (g (X.polar φ p))) (γ (χ (X.polar φ p)) (e.symm v)))) = _
    rw [h2 p ((le_max_left _ _).trans hp), h5, h6, h7, per_cyl hHp p, c4]
    change Λ _ (e (β.U _ (e.symm (e (H p (e.symm v)))))) = _
    rw [e.symm_apply_apply, H3, e.apply_symm_apply]
  · have a1 : t ∉ O' := fun h => h.2 ⟨ht, htz⟩
    have a2 : ∀ᶠ y in 𝓝 t, χ y = 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => a1 (hχ h)] with y hy using image_eq_zero_of_notMem_tsupport hy
    filter_upwards [h1 t a1, a2, g3 t ⟨ht, by rintro (h | h); exacts [htz h, htx h]⟩] with y e1 e2 e3
    refine ContinuousLinearMap.ext fun v => ?_
    change G₁ y (e (H (cyl (g y)) (γ (χ y) (e.symm v)))) = G y v
    have e4 : H (cyl (1 : ℂ)) = H (0, 0) := by
      have : (1 : ℂ) = expPolar (0, 0) := by simp [expPolar]
      rw [this]; exact per_cyl hHp _
    rw [e1, e2, e3, e4, c5, H4, e.apply_symm_apply]

/-- `exists_step_aux` with the model `ℂ^n`. -/
theorem exists_step {E : Set X.S} (hE : E.Finite) {z x : X.S} (hzE : z ∈ E) (hxE : x ∈ E) (hzx : z ≠ x) (hc : z ∈ connectedComponent x) {O : Set X.S} (hO : IsOpen O) (hz : z ∈ O)
    {Λ : X.S → F₀ →L[ℝ] F} (hΛ : IsFr K (O \ {z}) Λ) (hr : ∀ y ∈ O \ {z}, ∀ v, K y v ∈ range (Λ y)) {G : X.S → F₀ →L[ℝ] F} (hG : IsFr K Eᶜ G) :
    ∃ G' : X.S → F₀ →L[ℝ] F, IsFr K Eᶜ G' ∧ (∀ᶠ y in 𝓝[≠] z, G' y = Λ y) ∧ ∀ t ∈ E, t ≠ z → t ≠ x → G' =ᶠ[𝓝 t] G := by
  obtain ⟨e, he⟩ := exists_cx_equiv F₀ (cxE (finrank ℂ F₀)).J (cxE _).sq (by rw [finrank_real_of_complex]; exact congrArg _ finrank_euclideanSpace_fin)
  exact exists_step_aux e he hE hzE hxE hzx hc hO hz hΛ hr hG

end Step

end SFT.Global
