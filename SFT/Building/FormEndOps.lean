import SFT.Building.EndForms
import SFT.Building.EndLocalization
import SFT.Orbit.CauchyRiemannGlued
import SFT.Orbit.GluedBundle

/-!
# Restriction of `(0,1)`-forms to the ends, and extension by zero

Compare Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (memoir), Section 2.4 (the hat gluing), and Fish–Hofer, *Polyfold and SFT Notes II*
(arXiv 1808.04939), Section 2.2.

Let `W` be a system of points with weights on a noded surface, `B` a complex bundle over `S ∖ W` as in `EndForms.lean`, and `σ(s, t)` holomorphic
polar coordinates at a point `x` of `W`.

* `IsDisk.exists_plateau`: a cut-off which is `1` on the closed disc and vanishes near the other points of `W`.
* `IsDisk.exists_readOp`: `ξ ↦ χ ξ(∂_s)`, from the forms to the maps which vanish at `W`; `exists_writeOp`: the form with the value `χ P u` on `∂_s`.
* **`FormOps`**, **`exists_formOps`**: the restriction `ρ ξ = ε ξ(∂_s)(σ(ε s, ε t))` on the half-cylinder `J × S¹`, `ε = ± 1`, and the extension by zero `η`
  with a cut-off. For `ε = -1` the value is that on `∂_{s'}`, `s' = - s`; so on a neck the two values are those on the same vector field.
  There are no constants.
* `FormOps.rho_eta`, `rho_eta_fix`, `rho_eta_disjoint`: `ρ(η v) = κ v`, and `ρ'(η v) = 0` for disjoint discs, if `P = Id`.
* **`fnC_gluCut_fst'`**, **`fnC_gluCut_snd'`**: the values of `𝑓̂_a(⊕̂_a ξ)` on the two half-cylinders; **`fnC_gluCut_fst`**, **`fnC_gluCut_snd`**: it is `ξ` for `|s| ≤ 2`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-! ## 1. Forms and maps near a point -/

namespace EndSystem

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} {ℓ : ℕ} {hℓ : 2 ≤ ℓ}

/-- A cut-off on the surface for a disc at `x`. -/
structure IsPlateau (W : EndSystem X) (φ : OpenPartialHomeomorph X.S ℂ) (x : X.S) (χ : X.S → ℝ) : Prop where
  smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ
  one : ∀ y ∈ φ.symm '' closedBall 0 1, χ y = 1
  zero : ∀ y, y ∉ φ.source ∨ (y ∈ W.pts ∧ y ≠ x) → ∀ᶠ z in 𝓝 y, χ z = 0

theorem IsDisk.exists_plateau (h : W.IsDisk φ x) : ∃ χ, W.IsPlateau φ x χ := by
  have hK : IsCompact (φ.symm '' closedBall 0 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (φ.continuousOn_symm.mono h.target)
  have hU : IsOpen (φ.source ∩ (W.pts \ {x})ᶜ) :=
    φ.open_source.inter (W.finite_pts.subset sdiff_subset).isClosed.isOpen_compl
  have hKU : φ.symm '' closedBall 0 1 ⊆ φ.source ∩ (W.pts \ {x})ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨φ.map_target (h.target hz), fun h1 => h1.2 (h.sep _ h1.1 (φ.map_target (h.target hz)) ?_)⟩
    rw [φ.right_inv (h.target hz)]; exact mem_closedBall_zero_iff.1 hz
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, E2) hU.isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.2 hKU)
  refine ⟨χ, χ.contMDiff, fun y hy => (h1.self_of_nhdsSet) y hy, fun y hy => ?_⟩
  refine (eventually_nhdsSet_iff_forall.1 h0) y ?_
  rcases hy with hy | hy
  · exact fun h2 => hy h2.1
  · exact fun h2 => h2.2 ⟨hy.1, hy.2⟩

namespace IsPlateau

variable {χ : X.S → ℝ} (hχ : W.IsPlateau φ x χ) (h : W.IsDisk φ x)
include hχ h

lemma near : ∀ᶠ y in 𝓝 x, χ y = 1 := by
  have h1 : φ ⁻¹' ball 0 1 ∈ 𝓝 x := (φ.continuousAt h.hol.1).preimage_mem_nhds (by rw [h.hol.2.1]; exact ball_mem_nhds _ one_pos)
  filter_upwards [h1, φ.open_source.mem_nhds h.hol.1] with y hy hys
  exact hχ.one y ⟨φ y, ball_subset_closedBall hy, φ.left_inv hys⟩

lemma polar {p : ℝ × ℝ} (hp : 0 ≤ p.1) : χ (X.polar φ p) = 1 :=
  hχ.one _ ⟨expPolar p, mem_closedBall_zero_iff.2 (by
    rw [GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])), rfl⟩

lemma cases {y : X.S} (hy : y ∉ W.pts) (hx : x ∈ W.pts) : (∀ᶠ z in 𝓝 y, χ z = 0) ∨ y ∈ φ.source ∧ φ y ≠ 0 := by
  by_cases hys : y ∈ φ.source
  · refine Or.inr ⟨hys, fun h0 => hy ?_⟩
    rwa [φ.injOn hys h.hol.1 (h0.trans h.hol.2.1.symm)]
  · exact Or.inl (hχ.zero y (Or.inl hys))

end IsPlateau

/-- The zero function is of every class at an end. -/
lemma p1WiEnd_zero {k : ℕ} {d : ℝ} (hd : 0 ≤ d) : P1WiEnd k d fun _ : ℝ × ℝ => (0 : F) := by
  have := EndClass.const (F := F) (k := k) hd 0
  rw [EndClass] at this
  simpa using this

variable (B : W.EndBundle F)

/-- **The values on `∂_s`**: `ξ ↦ χ ξ(∂_s)` is an sc-operator into the maps which vanish at the points of `W`. -/
theorem IsDisk.exists_readOp (h : W.IsDisk φ x) (hx : x ∈ W.pts) {χ : X.S → ℝ} (hχ : W.IsPlateau φ x χ) (hℓ : 2 ≤ ℓ) :
    ∃ T : ScOperator (B.sp ℓ hℓ) (W.free.sp F ℓ hℓ), ∀ m v y, W.free.ev F hℓ m y (T m v) = χ y • B.ev hℓ m y v (X.ds φ y) := by
  obtain ⟨T, hT⟩ := exists_opTo (E := B.sp ℓ hℓ) (W := W.free) (hℓ := hℓ) (F := F)
    (fun y => χ y • (ContinuousLinearMap.apply ℝ F (X.ds φ y) ∘L B.ev hℓ 0 y)) fun m v => by
      have hv := B.ev_mem_forms v
      simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, B.ev_base]
      refine mem_free.2 ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
      · rw [hv.1.zero y hy]; simp
      · by_cases hyx : y = x
        · subst hyx
          obtain ⟨s, hs⟩ := h.hol.exists_polar_nhds (hχ.near h)
          refine ⟨φ, h.hol, (EndBundle.forms_end hv hx h.hol).congr (s₁ := s) fun p hp => ?_⟩
          rw [(hs p hp).2, one_smul]
        · obtain ⟨ψ, hψ⟩ := X.exists_isHolChart y
          obtain ⟨s, hs⟩ := hψ.exists_polar_nhds (hχ.zero y (Or.inr ⟨hy, hyx⟩))
          refine ⟨ψ, hψ, (p1WiEnd_zero (W.w_nonneg m y)).congr (s₁ := s) fun p hp => ?_⟩
          rw [(hs p hp).2, zero_smul]
      · rcases hχ.cases h hy hx with h1 | ⟨h1, -⟩
        · refine NodedSurface.hloc_congr (NodedSurface.hloc_const (0 : F)) ?_
          filter_upwards [h1] with z hz
          rw [hz, zero_smul]
        · exact NodedSurface.hloc_smul (EndBundle.forms_hloc hv hy h.hol h1 (EndBundle.smooth_ds h.hol h1))
            (Eventually.of_forall fun z => hχ.smooth z)
  exact ⟨T, fun m v y => by
    rw [hT]
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, B.ev_base]⟩

/-- **The form with given values on `∂_s`**: `u ↦ χ · (the anti-linear form with the value P u on ∂_s)` is an sc-operator. -/
theorem IsDisk.exists_writeOp (h : W.IsDisk φ x) (hx : x ∈ W.pts) {χ : X.S → ℝ} (hχ : W.IsPlateau φ x χ) (hℓ : 2 ≤ ℓ) :
    ∃ T : ScOperator (W.free.sp F ℓ hℓ) (B.sp ℓ hℓ),
      ∀ m u, ∀ y ∉ W.pts, B.ev hℓ m y (T m u) = χ y • B.antiForm φ y (W.free.ev F hℓ m y u) := by
  classical
  let c : X.S → (W.free.sp F ℓ hℓ) 0 →L[ℝ] E2 →L[ℝ] F := fun y =>
    if y ∈ W.pts then 0 else χ y • (B.antiForm φ y ∘L W.free.ev F hℓ 0 y)
  have hc : ∀ m (u : (W.free.sp F ℓ hℓ) m), ∀ y ∉ W.pts, c y ((W.free.sp F ℓ hℓ).toBase m u) = χ y • B.antiForm φ y (W.free.ev F hℓ m y u) :=
    fun m u y hy => by
      simp only [c, if_neg hy, _root_.smul_apply, ContinuousLinearMap.comp_apply, ev_toBase]
  obtain ⟨T, hT⟩ := B.exists_opForm (hℓ := hℓ) c fun m u => by
    have hu := ev_mem u
    have hP : (fun y => B.P y (W.free.ev F hℓ m y u)) ∈ W.free.maps F ℓ hℓ m := B.P_coeff.mul_mem hu
    have hF : B.IsForm fun y => c y ((W.free.sp F ℓ hℓ).toBase m u) := ⟨fun y hy v => by
      rw [hc m u y hy]
      rcases hχ.cases h hy hx with h1 | ⟨h1, -⟩
      · simp [h1.self_of_nhds]
      · simp only [_root_.smul_apply, B.antiForm_anti hy h.hol h1, map_smul, smul_neg], fun y hy => by simp only [c, if_pos hy]; rfl⟩
    refine ⟨hF, fun y hy => ?_, fun y hy => ?_⟩
    · by_cases hyx : y = x
      · subst hyx
        obtain ⟨s, hs⟩ := h.hol.exists_polar_mem ((eventually_ne_notMem (W := W) y).and (nhdsWithin_le_nhds (hχ.near h)))
        refine ⟨φ, h.hol, (free_end hP hx h.hol).congr (s₁ := s) fun p hp => ?_⟩
        obtain ⟨h2, h3, h4⟩ := hs p hp
        have h5 : φ (X.polar φ p) = expPolar p := φ.right_inv h2
        beta_reduce
        rw [hc m u _ h3, h4, one_smul]
        exact (B.antiForm_ds h.hol (φ.map_target h2) (h5.trans_ne (expPolar_ne_zero p)) _).symm
      · obtain ⟨ψ, hψ⟩ := X.exists_isHolChart y
        obtain ⟨s, hs⟩ := hψ.exists_polar_mem ((eventually_ne_notMem (W := W) y).and (nhdsWithin_le_nhds (hχ.zero y (Or.inr ⟨hy, hyx⟩))))
        refine ⟨ψ, hψ, (p1WiEnd_zero (W.w_nonneg m y)).congr (s₁ := s) fun p hp => ?_⟩
        beta_reduce
        rw [hc m u _ (hs p hp).2.1, (hs p hp).2.2, zero_smul]; rfl
    · rcases hχ.cases h hy hx with h1 | ⟨h1, h2⟩
      · obtain ⟨ψ, hψ⟩ := X.exists_isHolChart y
        refine ⟨ψ, hψ, NodedSurface.hloc_congr (NodedSurface.hloc_const (0 : F)) ?_⟩
        filter_upwards [h1, eventually_notMem hy] with z hz hz'
        rw [hc m u z hz', hz, zero_smul]; rfl
      · refine EndBundle.hloc_of_ds hF hy h.hol h1 h2 (NodedSurface.hloc_congr (NodedSurface.hloc_smul ((mem_free.1 hP).2.2 y hy)
          (Eventually.of_forall fun z => hχ.smooth z)) ?_)
        filter_upwards [φ.open_source.mem_nhds h1, (φ.continuousAt h1).eventually_ne h2, eventually_notMem hy] with z hz hz0 hz'
        rw [hc m u z hz', _root_.smul_apply, B.antiForm_ds h.hol hz hz0]
  exact ⟨T, fun m u y hy => by rw [hT, hc m u y hy]⟩

end EndSystem

/-! ## 2. The operators of an end -/

open GWMemoir.Neck (S1)

namespace EndSystem

open SFT.Orbit (SobModel)

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ℓ : ℕ} {ι : Type} [Fintype ι] {φ φ' : OpenPartialHomeomorph X.S ℂ} {x x' : X.S} {ε ε' : ℝ} {I J I' J' : Set ℝ}
  {E E' : ScBanach} {M : SobModel I E} {M' : SobModel I' E'}

/-- A disc for `W` is a disc for the system without pairs. -/
theorem IsDisk.free (h : W.IsDisk φ x) : W.free.IsDisk φ x := ⟨h.hol, h.target, fun y hy => h.sep y (free_pts W ▸ hy)⟩

/-- **The operators of an end for forms**: `ρ ξ = ε ξ(∂_s)` at `σ(ε s, ε t)`, `(s, t) ∈ J × S¹`, in linear coordinates of `F`, and the extension by zero `η`, with
the cut-off `κ`. -/
structure FormOps (B : W.EndBundle F) (hℓ : 2 ≤ ℓ) (φ : OpenPartialHomeomorph X.S ℂ) (x : X.S) (κ : ℂ → ℝ) (hs : IsSide ε I J) (M : SobModel I E)
    (hk : ∀ m, 2 ≤ M.k m) (e : F ≃L[ℝ] (ι → ℝ)) where
  ρ : ScOperator (B.sp ℓ hℓ) (vecSc ι E)
  η : ScOperator (vecSc ι E) (B.sp ℓ hℓ)
  ρ_apply : ∀ m v i (s : J) (t : ℝ), fnC J M (hk m) (ρ m v i) (s, (t : S1)) =
    ε * e (B.ev hℓ m (X.polar φ (ε * s, ε * t)) v (X.ds φ (X.polar φ (ε * s, ε * t)))) i
  η_apply : ∀ m v (p : ℝ × ℝ), 0 ≤ p.1 → ∃ u : F, B.ev hℓ m (X.polar φ p) (η m v) = B.antiForm φ (X.polar φ p) u ∧
    ∀ (hp : 0 ≤ p.1) i, e u i = ε * (κ (expPolar p) * fnC J M (hk m) (v i) (⟨ε * p.1, (hs.mem _).2 hp⟩, ((ε * p.2 : ℝ) : S1)))
  η_zero : ∀ m v y, (y ∈ φ.source → 1 ≤ ‖φ y‖ ∨ φ y = 0) → B.ev hℓ m y (η m v) = 0

/-- **At every point of `W` there are such operators** into and from the spaces with the same number of derivatives and the same weights. -/
theorem exists_formOps (B : W.EndBundle F) (h : W.IsDisk φ x) (hx : x ∈ W.pts) {κ : ℂ → ℝ} (hκ : W.IsCut x κ) (hs : IsSide ε I J)
    (hk : ∀ m, 2 ≤ M.k m) (e : F ≃L[ℝ] (ι → ℝ)) (hℓ : 2 ≤ ℓ) (hkm : ∀ m, M.k m = ℓ + m) (hδ : ∀ m, M.δ m = W.w m x) :
    Nonempty (FormOps B hℓ φ x κ hs M hk e) := by
  obtain ⟨χ, hχ⟩ := h.exists_plateau
  have hx' : x ∈ W.free.pts := by rw [free_pts]; exact hx
  obtain ⟨A⟩ := exists_endOps (F := F) h.free hx' (κ := κ) ⟨hκ.smooth, hκ.zero, hκ.near, fun h' => absurd hx' h'⟩ hs hk e hℓ hkm hδ
  obtain ⟨R, hR⟩ := h.exists_readOp B hx hχ hℓ
  obtain ⟨S, hS⟩ := h.exists_writeOp B hx hχ hℓ
  let c : ScOperator (W.free.sp F ℓ hℓ) (W.free.sp F ℓ hℓ) := (exists_clmOp W.free hℓ (ε • ContinuousLinearMap.id ℝ F)).choose
  have hc : ∀ m v y, W.free.ev F hℓ m y (c m v) = ε • W.free.ev F hℓ m y v :=
    (exists_clmOp W.free hℓ (ε • ContinuousLinearMap.id ℝ F)).choose_spec
  refine ⟨⟨A.ρ.comp (c.comp R), S.comp (c.comp A.η), fun m v i s t => ?_, fun m v p hp => ?_, fun m v y hy => ?_⟩⟩
  · change fnC J M (hk m) (A.ρ m (c m (R m v)) i) (s, (t : S1)) = _
    have hp : 0 ≤ (ε * s, ε * t).1 := hs.nonneg s.2
    rw [A.ρ_apply, hc, hc, hR, hR, hχ.polar h hp, (B.ev_mem_forms v).1.zero x hx]
    simp only [one_smul, _root_.zero_apply, smul_zero, sub_zero, map_smul, Pi.smul_apply, smul_eq_mul]
  · refine ⟨ε • W.free.ev F hℓ m (X.polar φ p) (A.η m v), ?_, fun hp i => ?_⟩
    · change B.ev hℓ m (X.polar φ p) (S m (c m (A.η m v))) = _
      rw [hS m _ _ (h.polar_notMem hp), hχ.polar h hp, one_smul, hc]
    · rw [map_smul, Pi.smul_apply, smul_eq_mul, A.η_apply m v p hp]
  · change B.ev hℓ m y (S m (c m (A.η m v))) = 0
    by_cases hyp : y ∈ W.pts
    · exact (B.ev_mem_forms _).1.zero y hyp
    · rw [hS m _ y hyp, hc, A.η_zero m v y hy, smul_zero, map_zero, smul_zero]

namespace FormOps

variable {B : W.EndBundle F} {hℓ : 2 ≤ ℓ} {κ κ' : ℂ → ℝ} {hs : IsSide ε I J} {hs' : IsSide ε' I' J'} {hk : ∀ m, 2 ≤ M.k m}
  {hk' : ∀ m, 2 ≤ M'.k m} {e e' : F ≃L[ℝ] (ι → ℝ)} (A : FormOps B hℓ φ x κ hs M hk e) (A' : FormOps B hℓ φ' x' κ' hs' M' hk' e')

/-- The functions `v` on the half-cylinder with `κ v = v`. -/
def fixSet (_ : FormOps B hℓ φ x κ hs M hk e) : Set ((vecSc ι E) 0) :=
  {v | ∀ i (s : J) (t : ℝ), κ (expPolar (ε * s, ε * t)) * fnC J M (hk 0) (v i) (s, (t : S1)) = fnC J M (hk 0) (v i) (s, (t : S1))}

include A in
/-- **`ρ(η v) = κ v`** if `P = Id`. -/
theorem rho_eta (h : W.IsDisk φ x) (hP : ∀ y ∉ W.pts, ∀ v, B.P y v = v) (m : ℕ) (v : (vecSc ι E) m) (i : ι) (s : J) (t : ℝ) :
    fnC J M (hk m) (A.ρ m (A.η m v) i) (s, (t : S1)) = κ (expPolar (ε * s, ε * t)) * fnC J M (hk m) (v i) (s, (t : S1)) := by
  have hp : 0 ≤ (ε * s, ε * t).1 := hs.nonneg s.2
  obtain ⟨u, h1, h2⟩ := A.η_apply m v (ε * s, ε * t) hp
  rw [A.ρ_apply, h1, B.antiForm_ds h.hol (h.polar_mem hp) (by rw [h.apply_polar hp]; exact expPolar_ne_zero _), hP _ (h.polar_notMem hp),
    h2 hp, ← mul_assoc, hs.sign.mul_self, one_mul]
  simp only [← mul_assoc, hs.sign.mul_self, one_mul]

/-- **`ρ(η v) = v`** on the functions with `κ v = v`. -/
theorem rho_eta_fix (h : W.IsDisk φ x) (hP : ∀ y ∉ W.pts, ∀ v, B.P y v = v) {v : (vecSc ι E) 0} (hv : v ∈ A.fixSet) : A.ρ 0 (A.η 0 v) = v :=
  funext fun i => fnC_injective M hs.half hk 0 (funext fun p => by
    obtain ⟨s, t⟩ := p
    obtain ⟨t, rfl⟩ := coeCircle_surj t
    rw [A.rho_eta h hP]; exact hv i s t)

/-- **`ρ ξ` depends only on the values of `ξ` on the disc.** -/
theorem rho_eq_zero (m : ℕ) {v : (B.sp ℓ hℓ) m} (hv : ∀ y ∈ φ.symm '' closedBall 0 1, B.ev hℓ m y v = 0) : A.ρ m v = 0 := by
  refine funext fun i => fnC_injective M hs.half hk m (funext fun p => ?_)
  obtain ⟨s, t⟩ := p
  obtain ⟨t, rfl⟩ := coeCircle_surj t
  have h0 : fnC J M (hk m) (0 : E m) (s, (t : S1)) = 0 :=
    congrFun (congrArg Subtype.val (map_zero (SFT.fnEquiv M hs.half m (hk m)))) _
  refine Eq.trans ?_ h0.symm
  rw [A.ρ_apply, hv (X.polar φ (ε * s, ε * t)) ⟨expPolar (ε * s, ε * t), ?_, rfl⟩]
  · simp
  · rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_one_iff]
    have := hs.nonneg s.2
    nlinarith [Real.pi_pos]

/-- **Two forms with the same restriction agree on the closed disc.** -/
theorem ev_eq_of_rho (h : W.IsDisk φ x) (hx : x ∈ W.pts) {m : ℕ} {v w : (B.sp ℓ hℓ) m} (hvw : A.ρ m v = A.ρ m w) {y : X.S}
    (hy : y ∈ φ.symm '' closedBall 0 1) : B.ev hℓ m y v = B.ev hℓ m y w := by
  obtain ⟨z, hz, rfl⟩ := hy
  by_cases h0 : z = 0
  · subst h0
    have h1 : φ.symm 0 = x := by have := φ.left_inv h.hol.1; rwa [h.hol.2.1] at this
    rw [h1, (B.ev_mem_forms v).1.zero x hx, (B.ev_mem_forms w).1.zero x hx]
  · obtain ⟨p, rfl, -⟩ := exists_expPolar_eq h0
    have hp : 0 ≤ p.1 := by
      rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_one_iff] at hz
      nlinarith [Real.pi_pos]
    change B.ev hℓ m (X.polar φ p) v = B.ev hℓ m (X.polar φ p) w
    have hq : (ε * (⟨ε * p.1, (hs.mem _).2 hp⟩ : J), ε * (ε * p.2)) = p := Prod.ext
      (by change ε * (ε * p.1) = p.1; rw [← mul_assoc, hs.sign.mul_self, one_mul])
      (by change ε * (ε * p.2) = p.2; rw [← mul_assoc, hs.sign.mul_self, one_mul])
    have hε : ε ≠ 0 := fun h => by have := hs.sign.mul_self; rw [h, mul_zero] at this; exact zero_ne_one this
    have h1 : B.ev hℓ m (X.polar φ p) v (X.ds φ (X.polar φ p)) = B.ev hℓ m (X.polar φ p) w (X.ds φ (X.polar φ p)) :=
      e.injective (funext fun i => by
        have h2 := A.ρ_apply m v i ⟨ε * p.1, (hs.mem _).2 hp⟩ (ε * p.2)
        have h3 := A.ρ_apply m w i ⟨ε * p.1, (hs.mem _).2 hp⟩ (ε * p.2)
        rw [hq] at h2 h3
        rw [hvw, h3] at h2
        exact (mul_left_cancel₀ hε h2).symm)
    have h4 := h.polar_notMem hp
    have h5 : φ (X.polar φ p) ≠ 0 := by rw [h.apply_polar hp]; exact expPolar_ne_zero p
    rw [← EndBundle.antiForm_eq (B.ev_mem_forms v).1 h4 h.hol (h.polar_mem hp) h5, h1,
      EndBundle.antiForm_eq (B.ev_mem_forms w).1 h4 h.hol (h.polar_mem hp) h5]

/-- The extension by zero vanishes off the closed disc. -/
theorem eta_off (m : ℕ) (v : (vecSc ι E) m) {y : X.S} (hy : y ∉ φ.symm '' closedBall 0 1) : B.ev hℓ m y (A.η m v) = 0 :=
  A.η_zero m v y fun hys => Or.inl (by
    by_contra hcon
    exact hy ⟨φ y, mem_closedBall_zero_iff.2 (not_le.1 hcon).le, φ.left_inv hys⟩)

/-- **`ρ'(η v) = 0` for disjoint discs.** -/
theorem rho_eta_disjoint (hd : Disjoint (φ.symm '' closedBall 0 1) (φ'.symm '' closedBall 0 1))
    (m : ℕ) (v : (vecSc ι E) m) : A'.ρ m (A.η m v) = 0 :=
  A'.rho_eq_zero m fun _ hy => A.eta_off m v (Set.disjoint_right.1 hd hy)

end FormOps

end EndSystem

/-! ## 3. The hat retraction on a neck -/

section Neck

open Polyfold.CylinderSobolev GWMemoir.Neck
open SFT.Orbit (three_lt_glLength)

variable {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {ι : Type} [Fintype ι] {β : ℝ → ℝ} (hβ : IsCutoff β)

omit [Fintype ι] in
lemma fnC_modP_mk (m : ℕ) (hk : 2 ≤ ℓ + m) (u : Polyfold.CylinderSobolev.H (ℓ + m) (δ_nonneg δ h0 hmono m)) (p : Ici (0 : ℝ) × S1) :
    fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk (qPo ℓ δ h0 hmono m u) p = repC hk u (p.1.1, p.2) :=
  congrFun (fnC_π (Orbit.modP ℓ δ h0 hmono) halfPos hk u) p

omit [Fintype ι] in
lemma fnC_modN_mk (m : ℕ) (hk : 2 ≤ ℓ + m) (u : Polyfold.CylinderSobolev.H (ℓ + m) (δ_nonneg δ h0 hmono m)) (p : Iic (0 : ℝ) × S1) :
    fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk (qNo ℓ δ h0 hmono m u) p = repC hk u (p.1.1, p.2) :=
  congrFun (fnC_π (Orbit.modN ℓ δ h0 hmono) halfNeg hk u) p

/-- **`𝑓̂_a(⊕̂_a ξ) = β(s - R/2 - 2) ⊕_a(ξ)`** on the first half-cylinder, `0 ≤ s ≤ R`. -/
theorem fnC_gluCut_fst' {a : ℂ} (h : a ≠ 0) (ha : ‖a‖ < 1 / 4) {m : ℕ} (hk : 2 ≤ ℓ + m) (x : (pairSc ℓ δ h0 hmono ι) m) (i : ι)
    (p : Ici (0 : ℝ) × S1) (hp : p.1.1 ≤ glLength a) :
    fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk ((gluCut ℓ δ h0 hmono hβ ι a m x).1 i) p = β (p.1.1 - glLength a / 2 - 2) *
      (β (p.1.1 - glLength a / 2) * fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk (x.1 i) p + (1 - β (p.1.1 - glLength a / 2)) *
        fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk (x.2 i) (⟨p.1.1 - glLength a, sub_nonpos.2 hp⟩, p.2 - ((glTwist a : ℝ) : S1))) := by
  obtain ⟨u, v, rfl⟩ := pairMk_surjective m x
  rw [gluCut_mk hβ h (ha.trans_le (quarter_le_stepRad (by norm_num)))]
  change fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk (qPo ℓ δ h0 hmono m _) p = _ * (_ * fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk (qPo ℓ δ h0 hmono m _) p +
    _ * fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk (qNo ℓ δ h0 hmono m _) _)
  rw [fnC_modP_mk, fnC_modP_mk, fnC_modN_mk, repC_mulHL, repC_plusRep]

/-- **`𝑓̂_a(⊕̂_a ξ) = β(-s' - R/2 - 2) ⊕_a(ξ)(s' + R, t' + ϑ)`** on the second half-cylinder, `-R ≤ s' ≤ 0`. -/
theorem fnC_gluCut_snd' {a : ℂ} (h : a ≠ 0) (ha : ‖a‖ < 1 / 4) {m : ℕ} (hk : 2 ≤ ℓ + m) (x : (pairSc ℓ δ h0 hmono ι) m) (i : ι)
    (p : Iic (0 : ℝ) × S1) (hp : 0 ≤ p.1.1 + glLength a) :
    fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk ((gluCut ℓ δ h0 hmono hβ ι a m x).2 i) p = β (-p.1.1 - glLength a / 2 - 2) *
      (β (p.1.1 + glLength a / 2) * fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk (x.1 i) (⟨p.1.1 + glLength a, hp⟩, p.2 + ((glTwist a : ℝ) : S1)) +
        (1 - β (p.1.1 + glLength a / 2)) * fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk (x.2 i) p) := by
  obtain ⟨u, v, rfl⟩ := pairMk_surjective m x
  rw [gluCut_mk hβ h (ha.trans_le (quarter_le_stepRad (by norm_num)))]
  change fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk (qNo ℓ δ h0 hmono m _) p = _ * (_ * fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk (qPo ℓ δ h0 hmono m _) _ +
    _ * fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk (qNo ℓ δ h0 hmono m _) p)
  rw [fnC_modN_mk, fnC_modP_mk, fnC_modN_mk, repC_mulHL, repC_shH', repC_plusRep]
  dsimp only
  have e1 : (p.1 : ℝ) - -glLength a = p.1 + glLength a := sub_neg_eq_add _ _
  have e2 : p.2 - ((-glTwist a : ℝ) : S1) = p.2 + ((glTwist a : ℝ) : S1) := by rw [AddCircle.coe_neg]; exact sub_neg_eq_add _ _
  rw [e1, e2, show (p.1 : ℝ) + glLength a - glLength a / 2 = p.1 + glLength a / 2 by ring, add_sub_cancel_right,
    show p.2 + ((glTwist a : ℝ) : S1) - ((glTwist a : ℝ) : S1) = p.2 from add_sub_cancel_right _ _]

/-- It vanishes for `s ≥ R/2 + 3`. -/
theorem fnC_gluCut_fst_zero {a : ℂ} (h : a ≠ 0) (ha : ‖a‖ < 1 / 4) {m : ℕ} (hk : 2 ≤ ℓ + m) (x : (pairSc ℓ δ h0 hmono ι) m) (i : ι)
    (p : Ici (0 : ℝ) × S1) (hp : glLength a / 2 + 3 ≤ p.1.1) :
    fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk ((gluCut ℓ δ h0 hmono hβ ι a m x).1 i) p = 0 := by
  obtain ⟨u, v, rfl⟩ := pairMk_surjective m x
  rw [gluCut_mk hβ h (ha.trans_le (quarter_le_stepRad (by norm_num)))]
  change fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk (qPo ℓ δ h0 hmono m _) p = _
  rw [fnC_modP_mk, repC_mulHL, hβ.zero_of_ge (by linarith), zero_mul]

/-- **`𝑓̂_a(⊕̂_a ξ)` for `s ≤ 2`**: on the first half-cylinder it is equal to `ξ` there. -/
theorem fnC_gluCut_fst {a : ℂ} (ha : ‖a‖ < 1 / 4) {m : ℕ} (hk : 2 ≤ ℓ + m) (x : (pairSc ℓ δ h0 hmono ι) m) (i : ι) (p : Ici (0 : ℝ) × S1)
    (hp : p.1.1 ≤ 2) : fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk ((gluCut ℓ δ h0 hmono hβ ι a m x).1 i) p = fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk (x.1 i) p := by
  by_cases h : a = 0
  · rw [h, gluCut_zero]
  obtain ⟨u, v, rfl⟩ := pairMk_surjective m x
  have hR := three_lt_glLength h ha
  rw [gluCut_mk hβ h (ha.trans_le (quarter_le_stepRad (by norm_num)))]
  change fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk (qPo ℓ δ h0 hmono m _) p = fnC (Ici 0) (Orbit.modP ℓ δ h0 hmono) hk (qPo ℓ δ h0 hmono m _) p
  rw [fnC_modP_mk, fnC_modP_mk, repC_mulHL, repC_plusRep]
  dsimp only
  rw [hβ.one_of_le _ (by linarith), hβ.one_of_le _ (by linarith)]
  ring

/-- The same on the second half-cylinder, for `s' ≥ -2`. -/
theorem fnC_gluCut_snd {a : ℂ} (ha : ‖a‖ < 1 / 4) {m : ℕ} (hk : 2 ≤ ℓ + m) (x : (pairSc ℓ δ h0 hmono ι) m) (i : ι) (p : Iic (0 : ℝ) × S1)
    (hp : -2 ≤ p.1.1) : fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk ((gluCut ℓ δ h0 hmono hβ ι a m x).2 i) p = fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk (x.2 i) p := by
  by_cases h : a = 0
  · rw [h, gluCut_zero]
  obtain ⟨u, v, rfl⟩ := pairMk_surjective m x
  have hR := three_lt_glLength h ha
  rw [gluCut_mk hβ h (ha.trans_le (quarter_le_stepRad (by norm_num)))]
  change fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk (qNo ℓ δ h0 hmono m _) p = fnC (Iic 0) (Orbit.modN ℓ δ h0 hmono) hk (qNo ℓ δ h0 hmono m _) p
  rw [fnC_modN_mk, fnC_modN_mk, repC_mulHL, repC_shH', repC_plusRep]
  dsimp only
  rw [hβ.one_of_le _ (by linarith), hβ.zero_of_ge (by linarith)]
  have e : ((p.1 : ℝ) - -glLength a - glLength a, p.2 - ((-glTwist a : ℝ) : S1) - ((glTwist a : ℝ) : S1)) = ((p.1 : ℝ), p.2) :=
    Prod.ext (by ring) (by rw [AddCircle.coe_neg]; exact (sub_neg_eq_add p.2 _ ▸ add_sub_cancel_right p.2 _))
  rw [e]; ring

end Neck

end SFT
