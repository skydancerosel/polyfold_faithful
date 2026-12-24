import SFT.Building.EndParametrix
import SFT.Building.CRNodes

/-!
# The Cauchy–Riemann operator on a noded surface with weights is sc-Fredholm

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §6.3, Theorem 11.3 (stated there without proof) and Definition 18.21;
HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.4.

The surface is any noded surface, with any finite set of punctures and nodal pairs, each point with its own weights (`EndSystem`).

* `HasFrame B A U`: there is a frame of the bundle over `U`. **`exists_hasFrame`**: every point without a weight has a neighbourhood with a frame.
* `exists_consts`: sections with given asymptotic constants, `h ↦ s_h`; `EndSystem.exists_cut`: the partition of unity.
* **`isScFredholm_cr`**: if every point with a weight has a neighbourhood with a frame, then `∂̄ + A` on the sections of the bundle is sc-Fredholm, with an
  index which does not depend on the level. The frames at the points with weights are constructed in `SFT/Building/EndAsymptotics`.
* **`EndFields.isScFredholm_crFull`**: the same with the asymptotic constants of the punctures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (IsSymm IsLoopSmooth LocalPar)
open SFT.Node (isSymm_zero isLoopSmooth_zero eq_zero_of_mem_specSet)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ## 1. Frames off the points with weights -/

/-- `ℂ^k` with its real inner product. -/
abbrev CxE (k : ℕ) : Type := EuclideanSpace ℂ (Fin k)

/-- The multiplication with `i`. -/
def cxE (k : ℕ) : ComplexStr (CxE k) where
  J := (Complex.I • ContinuousLinearMap.id ℂ (CxE k)).restrictScalars ℝ
  sq v := by
    change Complex.I • Complex.I • v = -v
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  skew u v := by
    rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪Complex.I * u i, v i⟫ = -⟪u i, Complex.I * v i⟫
    rw [Complex.inner, Complex.inner]; simp; ring

/-- **A vector space with a complex structure is `ℂ^k`.** -/
theorem exists_cxE {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] (K : G →L[ℝ] G) (hK : ∀ v, K (K v) = -v) :
    ∃ (k : ℕ) (T : CxE k ≃L[ℝ] G), ∀ v, K (T v) = T ((cxE k).J v) := by
  have hK' : (K : G →ₗ[ℝ] G) * (K : G →ₗ[ℝ] G) = -1 := LinearMap.ext hK
  let ρ : ℂ →ₐ[ℝ] Module.End ℝ G := Complex.lift ⟨(K : G →ₗ[ℝ] G), hK'⟩
  let _ : Module ℂ G := Module.compHom G ρ.toRingHom
  have h1 : ∀ (c : ℂ) (v : G), c • v = ρ c v := fun _ _ => rfl
  have : IsScalarTower ℝ ℂ G := ⟨fun r c v => by rw [h1, h1, map_smul]; rfl⟩
  have : Module.Finite ℂ G := Module.Finite.of_restrictScalars_finite ℝ ℂ G
  let e : CxE (finrank ℂ G) ≃ₗ[ℂ] G := (WithLp.linearEquiv 2 ℂ (Fin (finrank ℂ G) → ℂ)).trans (finBasis ℂ G).equivFun.symm
  refine ⟨finrank ℂ G, (e.restrictScalars ℝ).toContinuousLinearEquiv, fun v => ?_⟩
  change K (e v) = e (Complex.I • v)
  rw [map_smul, h1, show ρ Complex.I = (K : G →ₗ[ℝ] G) from Complex.liftAux_apply_I _ hK']; rfl

namespace EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}

variable (B) in
/-- **Frames near a point `y` off the points with weights.** -/
theorem exists_frame_near {y : X.S} (hy : y ∉ W.pts) : ∃ (k : ℕ) (Λ : X.S → CxE k →L[ℝ] F) (Λ' : X.S → F →L[ℝ] CxE k), ∀ᶠ z in 𝓝 y,
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, CxE k →L[ℝ] F) ∞ Λ z ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] CxE k) ∞ Λ' z ∧ (∀ v, Λ' z (Λ z v) = v) ∧ (∀ v, Λ z (Λ' z v) = B.P z v) ∧
      ∀ v, B.K z (Λ z v) = Λ z ((cxE k).J v) := by
  -- the fibre at `y`
  let G : Submodule ℝ F := B.fib y
  have hG : ∀ v : G, B.P y v = v := fun v => (B.mem_fib hy).1 v.2
  let K₀ : G →L[ℝ] G := ((B.K y).comp G.subtypeL).codRestrict G fun v => (B.mem_fib hy).2 (B.P_K y hy _)
  obtain ⟨k, T, hT⟩ := exists_cxE K₀ fun v => Subtype.ext (by
    change B.K y (B.K y v) = -(v : F)
    rw [B.K_K y hy, hG])
  let a : CxE k →L[ℝ] F := G.subtypeL.comp (T : CxE k →L[ℝ] G)
  let b : F →L[ℝ] CxE k := (T.symm : G →L[ℝ] CxE k).comp ((B.P y).codRestrict G fun v => ⟨v, rfl⟩)
  have ha1 : ∀ v, B.P y (a v) = a v := fun v => hG (T v)
  have ha2 : ∀ v, B.K y (a v) = a ((cxE k).J v) := fun v => congrArg Subtype.val (hT v)
  have hab : ∀ v, a (b v) = B.P y v := fun v => by
    change ((T (T.symm _) : G) : F) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]; rfl
  have hba : ∀ v, b (a v) = v := fun v => by
    change T.symm _ = v
    rw [ContinuousLinearEquiv.symm_apply_eq]; exact Subtype.ext (ha1 v)
  let Λ : X.S → CxE k →L[ℝ] F := fun z => (1 / 2 : ℝ) • (B.P z ∘L (B.P y ∘L a) - B.K z ∘L (B.K y ∘L a))
  let L : X.S → F →L[ℝ] CxE k := fun z => (1 / 2 : ℝ) • ((b ∘L B.P y) ∘L B.P z - (b ∘L B.K y) ∘L B.K z)
  let D : X.S → CxE k →L[ℝ] CxE k := fun z => L z ∘L Λ z
  have hΛ : ∀ z v, Λ z v = (1 / 2 : ℝ) • (B.P z (B.P y (a v)) - B.K z (B.K y (a v))) := fun _ _ => rfl
  have hL : ∀ z v, L z v = (1 / 2 : ℝ) • (b (B.P y (B.P z v)) - b (B.K y (B.K z v))) := fun _ _ => rfl
  have hΛy : ∀ v, Λ y v = a v := fun v => by
    rw [hΛ, B.K_K y hy, ha1, ha1, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
  have hLy : ∀ v, L y v = b v := fun v => by
    have h1 : ∀ v, b (B.P y v) = b v := fun v => by rw [← hab, hba]
    rw [hL, B.K_K y hy, B.P_P y hy, map_neg, h1, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
  have hDy : D y = 1 := by
    ext1 v; change L y (Λ y v) = v; rw [hΛy, hLy, hba]
  have sΛ : ∀ z ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, CxE k →L[ℝ] F) ∞ Λ z := fun z hz =>
    (contMDiffAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℝ)) (c := (1 / 2 : ℝ))).smul
      (((B.P_coeff.smooth z hz).clm_comp contMDiffAt_const).sub ((B.K_coeff.smooth z hz).clm_comp contMDiffAt_const))
  have sL : ∀ z ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] CxE k) ∞ L z := fun z hz =>
    (contMDiffAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℝ)) (c := (1 / 2 : ℝ))).smul
      ((contMDiffAt_const.clm_comp (B.P_coeff.smooth z hz)).sub (contMDiffAt_const.clm_comp (B.K_coeff.smooth z hz)))
  have sD : ∀ z ∉ W.pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, CxE k →L[ℝ] CxE k) ∞ D z := fun z hz => (sL z hz).clm_comp (sΛ z hz)
  let Λ' : X.S → F →L[ℝ] CxE k := fun z => (Ring.inverse (D z)).comp (L z)
  have hn := EndSystem.eventually_notMem hy
  have hu : ∀ᶠ z in 𝓝 y, IsUnit (D z) := by
    refine (sD y hy).continuousAt.eventually_mem (Units.isOpen.mem_nhds ?_)
    rw [hDy]; exact isUnit_one
  have sΛ' : ∀ z ∉ W.pts, IsUnit (D z) → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] CxE k) ∞ Λ' z := fun z hz hz' => by
    obtain ⟨u, hu⟩ := hz'
    have h1 : ContDiffAt ℝ ∞ Ring.inverse (D z) := hu ▸ contDiffAt_ringInverse ℝ u
    exact (h1.contMDiffAt.comp z (sD z hz)).clm_comp (sL z hz)
  -- the difference of two projections
  let q : X.S → F →L[ℝ] F := fun z => B.P z - Λ z ∘L Λ' z
  have hqy : q y = 0 := by
    ext1 v
    change B.P y v - Λ y (Ring.inverse (D y) (L y v)) = 0
    rw [hDy, Ring.inverse_one, hΛy, hLy]
    change B.P y v - a (b v) = 0
    rw [hab, sub_self]
  have hq : ∀ᶠ z in 𝓝 y, ‖q z‖ < 1 := by
    have h1 : ContinuousAt q y := (B.P_coeff.smooth y hy).continuousAt.sub ((sΛ y hy).clm_comp (sΛ' y hy (by rw [hDy]; exact isUnit_one))).continuousAt
    exact h1.norm.eventually_lt continuousAt_const (by rw [hqy, norm_zero]; exact one_pos)
  refine ⟨k, Λ, Λ', ?_⟩
  filter_upwards [hn, hu, hq] with z hz hz' hqz
  have i1 : ∀ v, Λ' z (Λ z v) = v := fun v => congrArg (fun M : CxE k →L[ℝ] CxE k => M v) (Ring.inverse_mul_cancel _ hz')
  have i2 : ∀ v, B.P z (Λ z v) = Λ z v := fun v => by rw [hΛ, map_smul, map_sub, B.P_P z hz, B.P_K z hz]
  have i3 : ∀ v, Λ' z (B.P z v) = Λ' z v := fun v => by
    change Ring.inverse (D z) (L z (B.P z v)) = Ring.inverse (D z) (L z v)
    rw [hL, hL, B.P_P z hz, B.K_P z hz]
  have i4 : q z * q z = q z := by
    ext1 v
    change B.P z (B.P z v - Λ z (Λ' z v)) - Λ z (Λ' z (B.P z v - Λ z (Λ' z v))) = B.P z v - Λ z (Λ' z v)
    rw [map_sub, map_sub, B.P_P z hz, i2, i3, i1, sub_self, map_zero, sub_zero]
  have i5 : q z = 0 := by
    by_contra hne
    have h1 : 0 < ‖q z‖ := norm_pos_iff.2 hne
    have h2 := norm_mul_le (q z) (q z)
    rw [i4] at h2
    nlinarith
  refine ⟨sΛ z hz, sΛ' z hz hz', i1, fun v => ?_, fun v => ?_⟩
  · have := congrArg (fun M : F →L[ℝ] F => M v) i5
    exact (sub_eq_zero.1 this).symm
  · rw [hΛ, hΛ, map_smul, map_sub, B.K_P z hz, B.K_K z hz, ← ha2, B.P_K y hy, B.K_K y hy, map_neg, ha1]
    congr 1; abel

variable (B A) in
/-- `U` is the domain of a frame. -/
def HasFrame (U : Set X.S) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V) (Φ : B.Frame V A), Φ.U = U

/-- **Off the points with weights there are always frames.** -/
theorem exists_hasFrame {y : X.S} (hy : y ∉ W.pts) : ∃ U, IsOpen U ∧ y ∈ U ∧ (∀ x ∈ W.pts, x ∉ U) ∧ HasFrame B A U := by
  obtain ⟨k, Λ, Λ', h⟩ := B.exists_frame_near hy
  obtain ⟨φ, x, h1, -, h3, h4, h5⟩ := X.exists_shifted_chart y (Filter.inter_mem h (EndSystem.eventually_notMem hy))
  have h3' : ∀ z ∈ φ.source, z ∉ W.pts := fun z hz => (h3 hz).2
  have hx := h3' x h1.1
  refine ⟨φ.source \ {x}, φ.open_source.sdiff isClosed_singleton, ⟨h4, fun h => ?_⟩, fun z hz hz' => h3' z hz'.1 hz, CxE k, inferInstance, inferInstance, inferInstance, {
    φ := φ
    x := x
    hφ := h1
    U := φ.source \ {x}
    isOpen := φ.open_source.sdiff isClosed_singleton
    sub := sdiff_subset
    pt := fun z hz hz' => absurd hz' (h3' z hz.1)
    off := Or.inr fun h => h.2 rfl
    J₀ := cxE k
    S := 0
    symm := isSymm_zero
    smooth_S := isLoopSmooth_zero
    gap := fun m μ hμ h => h.2.ne (eq_zero_of_mem_specSet hμ (by rw [abs_of_neg h.2]; linarith [h.1, W.lt m x]))
    Λ := Λ
    Λ' := Λ'
    smooth := fun z hz _ => (h3 hz.1).1.1
    smooth' := fun z hz _ => (h3 hz.1).1.2.1
    bdd := fun h => absurd h hx
    bdd' := fun h => absurd h hx
    inv := fun z hz _ => (h3 hz.1).1.2.2.1
    proj := fun z hz _ => (h3 hz.1).1.2.2.2.1
    cplx := fun z hz _ => (h3 hz.1).1.2.2.2.2
    rest := fun h => absurd h hx }, rfl⟩
  have h6 : φ y = 0 := by rw [mem_singleton_iff.1 h]; exact h1.2.1
  rw [h5] at h6
  exact (Real.exp_pos (-3 * Real.pi)).ne' (by exact_mod_cast h6)

/-! ## 2. The multiplications with a cut-off function -/

variable {ℓ m : ℕ}

/-- `h ↦ χ (h - s h)` and `ξ ↦ χ ξ`. -/
theorem Frame.exists_cutOps {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (Φ : B.Frame V A) (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) (m : ℕ)
    (π : (sec hB (ℓ + 1) (by omega)) m →L[ℝ] (sec hB (ℓ + 1) (by omega)) m) (hπ : ∀ h, ∀ x ∈ W.pts, sev hB (by omega) m x (π h) = 0)
    {χ χ₁ : W.Cut Φ.U} (h1 : ∀ y ∈ tsupport χ.χ, χ₁.χ y = 1) :
    (∃ c : (sec hB (ℓ + 1) (by omega)) m →L[ℝ] (sec hB (ℓ + 1) (by omega)) m, ∀ h, ∀ y ∉ W.pts, sev hB (by omega) m y (c h) = χ.χ y • sev hB (by omega) m y (π h)) ∧
      ∃ c' : (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m, ∀ ξ, ∀ y ∉ W.pts, B.ev hℓ m y (c' ξ) = χ.χ y • B.ev hℓ m y ξ := by
  have hk1 : 2 ≤ ℓ + m + 1 := by omega
  have hk0 : 2 ≤ ℓ + m := by omega
  obtain ⟨a, ha⟩ := Φ.exists_readSec hB χ hℓ m π hπ
  obtain ⟨e, he⟩ := Φ.exists_pushSec hB χ₁ (ℓ := ℓ + 1) (by omega) m (k := ℓ + m + 1) (by omega)
  obtain ⟨b, hb⟩ := Φ.exists_readForm χ hℓ m
  obtain ⟨f, hf⟩ := Φ.exists_pushForm χ₁ hℓ m
  have k3 : ∀ y, χ₁.χ y * χ.χ y = χ.χ y := fun y => by
    by_cases hy1 : y ∈ tsupport χ.χ
    · rw [h1 y hy1, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy1, mul_zero]
  have key : ∀ y ∈ Φ.U, y ∉ W.pts → ∃ p ∈ cyl X Φ.φ Φ.U, expPolar p = Φ.φ y ∧ X.polar Φ.φ p = y := fun y hU hy => by
    obtain ⟨p, hp, -⟩ := exists_expPolar_eq (Φ.ne_zero hU hy)
    have hpy : X.polar Φ.φ p = y := by rw [NodedSurface.polar, hp, Φ.φ.left_inv (Φ.sub hU)]
    exact ⟨p, ⟨hp ▸ Φ.φ.map_source (Φ.sub hU), hpy ▸ hU⟩, hp, hpy⟩
  refine ⟨⟨e ∘L a, fun h y hy => ?_⟩, ⟨f ∘L b, fun ξ y hy => ?_⟩⟩
  · refine (he (a h) y).trans ?_
    by_cases hU : y ∈ Φ.U
    · obtain ⟨p, hpU, hp, hpy⟩ := key y hU hy
      rw [Frame.push, ← hp, Mdl.pval_expPolar, ha, Φ.rd_mem hpU, hpy, map_smul, Φ.proj y hU hy, sev_proj, smul_smul, k3]
    · rw [Φ.push_off χ₁ hk1 _ fun h => hU (χ₁.supp h), image_eq_zero_of_notMem_tsupport fun h => hU (χ.supp h), zero_smul]
  · refine (hf (b ξ) y).trans ?_
    by_cases hU : y ∈ Φ.U
    · obtain ⟨p, hpU, hp, hpy⟩ := key y hU hy
      have f1 : B.IsForm fun y => B.ev hℓ m y (f (b ξ)) := (B.ev_mem_forms _).1
      have f0 := (B.ev_mem_forms ξ).1
      have f2 : B.IsForm fun y => χ.χ y • B.ev hℓ m y ξ := ⟨fun z hz v => by
        rw [_root_.smul_apply, _root_.smul_apply, map_smul, f0.anti z hz, smul_neg], fun z hz => by rw [f0.zero z hz, smul_zero]⟩
      rw [← hf]
      refine Φ.form_ext f1 f2 hU hy ?_
      beta_reduce
      rw [hf, _root_.smul_apply, _root_.smul_apply, Φ.pushF_ds χ₁ hk0 _ hU hy, Frame.push, ← hp, Mdl.pval_expPolar, hb, Φ.rd_mem hpU, hpy, map_smul, Φ.proj y hU hy,
        f0.proj hy, smul_smul, smul_smul]
      exact congrArg (· • B.ev hℓ m y ξ (X.ds Φ.φ y)) (by linear_combination k3 y)
    · rw [Φ.pushF_off χ₁ hk0 _ fun h => hU (χ₁.supp h), image_eq_zero_of_notMem_tsupport fun h => hU (χ.supp h), zero_smul, smul_zero]

/-! ## 3. The asymptotic constants at the nodes -/

/-- **Sections with given asymptotic constants**: an operator which raises the level, with `s h = h` at the points with weights. -/
theorem exists_consts (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) (m : ℕ) : ∃ s : (sec hB ℓ hℓ) m →L[ℝ] (sec hB ℓ hℓ) (m + 1),
    ∀ h, ∀ x ∈ W.pts, sev hB hℓ (m + 1) x (s h) = sev hB hℓ m x h := by
  classical
  let c : X.S → (sec hB ℓ hℓ) m →L[ℝ] F := fun y => ∑ x : W.pts, W.part (Sum.inr x) y • (B.P y ∘L sev hB hℓ m x.1)
  let g : (sec hB ℓ hℓ) m → X.S → F := fun h y => ∑ x : W.pts, W.part (Sum.inr x) y • sev hB hℓ m x.1 h
  have hc : ∀ h y, c y h = B.P y (g h y) := fun h y => by simp only [c, g, sum_apply, map_sum, map_smul]; rfl
  have hnear : ∀ h (x : W.pts), ∀ᶠ y in 𝓝 x.1, g h y = sev hB hℓ m x.1 h := fun h x => by
    filter_upwards [part_near x] with y hy
    change ∑ x' : W.pts, _ = _
    rw [Finset.sum_eq_single x (fun x' _ hx' => by rw [hy.2.2 (Sum.inr x') fun h => hx' (Sum.inr_injective h), zero_smul]) (by simp), hy.1, one_smul]
  have hpt : ∀ h, ∀ x ∈ W.pts, g h x = sev hB hℓ m x h := fun h x hx => (hnear h ⟨x, hx⟩).self_of_nhds
  have hgm : ∀ h, g h ∈ W.maps F ℓ hℓ (m + 1) := fun h => by
    have hh := mem_maps.1 (sev_mem hB h).1
    have e1 : ∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧ EndClass (ℓ + (m + 1)) (W.w (m + 1) x) (fun p => g h (X.polar φ p)) (g h x) := fun x hx => by
      obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
      obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (hnear h ⟨x, hx⟩)
      refine ⟨φ, hφ, (EndClass.const (W.w_pos (m + 1) x).le (g h x)).congr (s₁ := s) fun p hp => ?_⟩
      rw [hpt h x hx]; exact (hs p hp).2.symm
    have e2 : ∀ y ∉ W.pts, SobInvHloc (ℓ + (m + 1)) (g h) y := fun y _ =>
      NodedSurface.hloc_sum _ fun x _ => NodedSurface.hloc_of_smooth (Eventually.of_forall fun z => (W.part (Sum.inr x)).contMDiff z) _
    refine mem_maps.2 ⟨EndSystem.continuous_of_classes hℓ e1 e2, fun x hx => ?_, fun x y hxy => ?_, e1, e2⟩
    · rw [hpt h x (Or.inl hx)]; exact hh.2.1 x hx
    · rw [hpt h x (W.mem_pts_left hxy), hpt h y (W.mem_pts_right hxy)]; exact hh.2.2.1 x y hxy
  obtain ⟨s, hs⟩ := exists_clm c (fun y => sev hB hℓ (m + 1) y) (fun u v h => sev_inj hB h) fun h => by
    simp only [hc]; exact exists_sec hB (hB.proj_mem_secs (hgm h))
  exact ⟨s, fun h x hx => by rw [hs, hc, hpt h x hx, sev_proj]⟩

/-! ## 4. Cut-off functions -/

/-- **Cut-off functions**, equal to `1` on a closed subset of `U`. -/
theorem _root_.SFT.EndSystem.exists_cut {C U : Set X.S} (hC : IsClosed C) (hU : IsOpen U) (h : C ⊆ U) : ∃ χ : W.Cut U, ∀ y ∈ C, χ.χ y = 1 := by
  have h1 : IsCompact (C ∪ W.pts ∩ U) := hC.isCompact.union (W.finite_pts.subset inter_subset_left).isCompact
  obtain ⟨L, hL, h2, h3⟩ := exists_compact_between h1 hU (union_subset h inter_subset_right)
  obtain ⟨L', hL', h4, h5⟩ := exists_compact_between hL hU h3
  obtain ⟨f, hf1, hf2, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, E2) hL.isClosed h4
  have hs : tsupport f ⊆ L' := closure_minimal (fun y hy => by_contra fun h => hy (hf2 y h)) hL'.isClosed
  have hone : ∀ y ∈ L, f y = 1 := fun y hy => hf1.self_of_nhdsSet y hy
  refine ⟨⟨f, f.contMDiff, hs.trans h5, fun x hx => ?_⟩, fun y hy => hone y (interior_subset (h2 (Or.inl hy)))⟩
  by_cases hxU : x ∈ U
  · have h6 : x ∈ interior L := h2 (Or.inr ⟨hx, hxU⟩)
    filter_upwards [isOpen_interior.mem_nhds h6] with y hy
    rw [hone y (interior_subset hy), hone x (interior_subset h6)]
  · have h6 : x ∉ L' := fun h => hxU (h5 h)
    filter_upwards [hL'.isClosed.isOpen_compl.mem_nhds h6] with y hy
    rw [hf2 y hy, hf2 x h6]

/-! ## 5. The theorem -/

/-- **The Cauchy–Riemann operator is sc-Fredholm** (Fish–Hofer, Theorem 11.3; HWZ, §4.4), and its index does not depend on the level: `X` is a noded surface of any
genus, `W` a finite set of punctures and of pairs of points with weights below `2π`, `A` a term of order zero, and near every point with a weight the operator has an
asymptotic form `∂_s + J₀ ∂_t + S(t)` in a frame, without eigenvalues of `-J₀ ∂_t - S` between `-w_m(x)` and `0`. -/
theorem isScFredholm_cr (hB : B.IsMatched) (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U)
    {T : ScOperator (sec hB (ℓ + 1) (by omega)) (B.sp ℓ hℓ)} (hT : ∀ m v y, B.ev hℓ m y (T m v) = B.cr A (fun z => sev hB (by omega) m z v) y) :
    Polyfold.IsScFredholm T ∧ ∀ m, (T m).IsFredholm ∧ fredholmIndex (T m) = fredholmIndex (T 0) := by
  classical
  have h1 : ∀ y, ∃ U, IsOpen U ∧ y ∈ U ∧ (∀ x ∈ W.pts, x ∈ U → x = y) ∧ HasFrame B A U := fun y => by
    by_cases hy : y ∈ W.pts
    · obtain ⟨U, hyU, V, i1, i2, i3, Φ, rfl⟩ := hE y hy
      exact ⟨Φ.U, Φ.isOpen, hyU, fun x hx hxU => (Φ.pt x hxU hx).trans (Φ.pt y hyU hy).symm, V, i1, i2, i3, Φ, rfl⟩
    · obtain ⟨U, a1, a2, a3, a4⟩ := exists_hasFrame (B := B) (A := A) hy
      exact ⟨U, a1, a2, fun x hx hxU => absurd hxU (a3 x hx), a4⟩
  choose U hUo hyU hUp hUf using h1
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo fun y _ => mem_iUnion.2 ⟨y, hyU y⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2) isClosed_univ (fun i : t => U i.1) (fun i => hUo i.1) fun y hy => by
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hyi⟩
  have hsum : ∀ y, ∑ i, ρ i y = 1 := fun y => by rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ y)
  have hzero : ∀ (i : t), ∀ x ∈ W.pts, x ≠ i.1 → ∀ᶠ y in 𝓝 x, ρ i y = 0 := fun i x hx hxi => by
    filter_upwards [(isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds fun h => hxi (hUp i.1 x hx (hρ i h))] with y hy using image_eq_zero_of_notMem_tsupport hy
  have hnear : ∀ (i : t), ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, ρ i y = ρ i x := fun i x hx => by
    by_cases hxi : x = i.1
    · have h2 : ∀ᶠ y in 𝓝 x, ∀ j ∈ Finset.univ.erase i, ρ j y = 0 := (Filter.eventually_all_finset _).2 fun j hj =>
        hzero j x hx fun h => Finset.ne_of_mem_erase hj (Subtype.ext (h.symm.trans hxi))
      have h3 : ∀ᶠ y in 𝓝 x, ρ i y = 1 := h2.mono fun y hy => by
        rw [← hsum y, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_zero hy, add_zero]
      exact h3.mono fun y hy => hy.trans h3.self_of_nhds.symm
    · have h3 := hzero i x hx hxi
      exact h3.mono fun y hy => hy.trans h3.self_of_nhds.symm
  let E := sec hB (ℓ + 1) (by omega)
  have key : ∀ m, ∃ (s : E m →L[ℝ] E (m + 1)) (c : t → E m →L[ℝ] E m) (c' : t → (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m),
      (∀ i, Nonempty (LocalPar (fun _ : Unit => T) () m (fun _ => c i) fun _ => c' i)) ∧ (∀ h, E.incl m (s h) + ∑ i, c i h = h) ∧ ∀ ξ, ∑ i, c' i ξ = ξ := fun m => by
    obtain ⟨s, hs⟩ := exists_consts hB (ℓ := ℓ + 1) (by omega) m
    have einc : ∀ (v : E (m + 1)) y, sev hB (by omega) m y (E.incl m v) = sev hB (by omega) (m + 1) y v := fun v y =>
      (sev_base hB (E.incl m v) y).symm.trans (sev_base hB v y)
    let π : E m →L[ℝ] E m := ContinuousLinearMap.id ℝ _ - E.incl m ∘L s
    have hπ : ∀ h y, sev hB (by omega) m y (π h) = sev hB (by omega) m y h - sev hB (by omega) (m + 1) y (s h) := fun h y => by
      change sev hB _ m y (h - E.incl m (s h)) = _
      rw [map_sub, einc]
    have hπ0 : ∀ h, ∀ x ∈ W.pts, sev hB (by omega) m x (π h) = 0 := fun h x hx => by rw [hπ, hs h x hx, sub_self]
    have piece : ∀ i : t, ∃ (c : E m →L[ℝ] E m) (c' : (B.sp ℓ hℓ) m →L[ℝ] (B.sp ℓ hℓ) m), Nonempty (LocalPar (fun _ : Unit => T) () m (fun _ => c) fun _ => c') ∧
        (∀ h, ∀ y ∉ W.pts, sev hB (by omega) m y (c h) = ρ i y • sev hB (by omega) m y (π h)) ∧ ∀ ξ, ∀ y ∉ W.pts, B.ev hℓ m y (c' ξ) = ρ i y • B.ev hℓ m y ξ := fun i => by
      obtain ⟨V, i1, i2, i3, Φ, hΦ⟩ := hUf i.1
      let χ : W.Cut Φ.U := ⟨ρ i, (ρ i).contMDiff, hΦ ▸ hρ i, hnear i⟩
      obtain ⟨χ₁, e1⟩ := EndSystem.exists_cut (W := W) (isClosed_tsupport χ.χ) Φ.isOpen χ.supp
      obtain ⟨χ₂, e2⟩ := EndSystem.exists_cut (W := W) (isClosed_tsupport χ₁.χ) Φ.isOpen χ₁.supp
      obtain ⟨⟨c, hc⟩, c', hc'⟩ := Φ.exists_cutOps hB hℓ m π hπ0 e1
      exact ⟨c, c', Φ.exists_localPar hB hA hℓ m hT s hs e1 e2 c c' (fun h y hy => by rw [hc h y hy, hπ]) hc', hc, hc'⟩
    choose c c' p1 p2 p3 using piece
    refine ⟨s, c, c', p1, fun h => ?_, fun ξ => ?_⟩
    · refine sev_inj hB fun y => congrFun (EndSystem.maps_eq_of_off (sev_mem hB _).1 (sev_mem hB _).1 fun y hy => ?_) y
      simp only [map_add, map_sum, p2 _ h y hy, ← Finset.sum_smul, hsum, one_smul, einc, hπ]
      abel
    · refine B.ev_inj fun y => ?_
      by_cases hy : y ∈ W.pts
      · exact ((B.ev_mem_forms _).1.zero y hy).trans ((B.ev_mem_forms _).1.zero y hy).symm
      · simp only [map_sum, p3 _ ξ y hy, ← Finset.sum_smul, hsum, one_smul]
  choose s c c' p1 p2 p3 using key
  refine Fredholm.isScFredholm_of_localPar (𝒩 := Option t) (c := fun m => fun o => o.elim (E.incl m ∘L s m) (c m)) (c' := fun m => fun o => o.elim 0 (c' m)) (fun m o => ?_)
    (fun m x => ?_) fun m y => ?_
  · cases o with
    | none => exact ⟨.finite () (s m) fun x => rfl⟩
    | some i => exact p1 m i
  · rw [Fintype.sum_option]; exact p2 m x
  · rw [Fintype.sum_option]; exact (zero_add _).trans (p3 m y)

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

/-- **The operator with the asymptotic constants is sc-Fredholm**, with an index which does not depend on the level. -/
theorem EndFields.isScFredholm_crFull (Z : B.EndFields A C) (hB : B.IsMatched) (hA : B.IsZeroOrder A) (hℓ : 2 ≤ ℓ) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) :
    Polyfold.IsScFredholm (Z.crFull hB hA hℓ) ∧
      ∀ m, (Z.crFull hB hA hℓ m).IsFredholm ∧ fredholmIndex (Z.crFull hB hA hℓ m) = fredholmIndex (Z.crFull hB hA hℓ 0) := by
  obtain ⟨T, hT⟩ := exists_crOp hB hA hℓ
  refine Fredholm.isScFredholm_add_const (isScFredholm_cr hB hA hℓ hE hT).1 ((Z.crFull hB hA hℓ).comp (ScBanach.prodInlOp _ _)) fun m z v => ?_
  have h1 : ((z, v) : ((ScBanach.const C).prod (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ)))) m) = ((0 : C), v) + (z, 0) :=
    Prod.ext (zero_add z).symm (add_zero v).symm
  have h2 : Z.crFull hB hA hℓ m ((0 : C), v) = T m v := B.ev_inj fun y => by
    rw [Z.crFull_ev, hT]; simp
  exact (congrArg (Z.crFull hB hA hℓ m) h1).trans ((map_add _ _ _).trans (congrArg (· + _) h2))

end EndSystem.EndBundle

end SFT
