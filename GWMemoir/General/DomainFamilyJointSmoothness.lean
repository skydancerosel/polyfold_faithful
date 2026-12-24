import GWMemoir.General.DomainFamilyCharts

/-!
# Families of holomorphic maps which are smooth in the parameter and the point

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1: tools for Theorems 2.13 and 2.19.

Let `k(w, ·)` and `J(w, ·)` be smooth families of complex structures and `f_w` holomorphic maps from
the first to the second, such that `w ↦ f_w` is smooth as a map into the space of continuous functions.
Then `(w, z) ↦ f_w(z)` is smooth.  In isothermal coordinates `ζ_w`, `η_w` which depend smoothly on `w`
the formula of Pompeiu expresses `η_w(f_w(z))` near `z₀` by an integral of its values over a fixed ring
around `z₀`.

## Main results

* `superposeC`, **`contDiff_superposeC`**, `exists_superposeC`: composition with a `C^n` map on
  continuous functions.
* `exists_holCoord_general`: families of isothermal coordinates.
* **`pompeiu_pullback`**: the formula of Pompeiu in the coordinate `ζ`.
* **`contDiffAt_joint`**: smoothness in `(w, z)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Manifold
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir.General

/-! ## 1. Superposition on continuous functions -/

section Superpose

variable {K : Type} [TopologicalSpace K] [CompactSpace K]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The map `g ↦ Φ ∘ g`. -/
def superposeC (Φ : E → V) (hΦ : Continuous Φ) (g : C(K, E)) : C(K, V) := ⟨fun x => Φ (g x), by fun_prop⟩

lemma continuous_superposeC (Φ : E → V) (hΦ : Continuous Φ) :
    Continuous (superposeC (K := K) Φ hΦ) :=
  ContinuousMap.continuous_postcomp (⟨Φ, hΦ⟩ : C(E, V))

/-- The product of a function with values in the linear maps and a function. -/
def applyC : C(K, E →L[ℝ] V) →L[ℝ] C(K, E) →L[ℝ] C(K, V) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (A : C(K, E →L[ℝ] V)) (g : C(K, E)) => (⟨fun x => A x (g x), by fun_prop⟩ : C(K, V)))
      (fun A B g => by ext x; simp) (fun c A g => by ext x; simp) (fun A g h => by ext x; simp)
      (fun c A g => by ext x; simp)) 1 fun A g => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    exact ((A x).le_opNorm _).trans (mul_le_mul (A.norm_coe_le_norm x) (g.norm_coe_le_norm x)
      (norm_nonneg _) (norm_nonneg A))

lemma applyC_apply (A : C(K, E →L[ℝ] V)) (g : C(K, E)) (x : K) : applyC A g x = A x (g x) := rfl

theorem hasFDerivAt_superposeC {Φ : E → V} (hΦ : ContDiff ℝ 1 Φ) (g : C(K, E)) :
    HasFDerivAt (superposeC (K := K) Φ hΦ.continuous)
      (applyC (superposeC (fderiv ℝ Φ) (hΦ.continuous_fderiv one_ne_zero) g)) g := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have h1 := (continuous_superposeC (K := K) (fderiv ℝ Φ) (hΦ.continuous_fderiv one_ne_zero)).continuousAt
    (x := g)
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 h1 ε hε
  filter_upwards [ball_mem_nhds (0 : C(K, E)) hδ] with h hh
  rw [mem_ball_zero_iff] at hh
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
  have h3 : ∀ y ∈ ball (g x) δ, ‖fderiv ℝ Φ y - fderiv ℝ Φ (g x)‖ ≤ ε := fun y hy => by
    have h4 := h2 (x := g + ContinuousMap.const K (y - g x)) (by
      rw [dist_eq_norm, add_sub_cancel_left]
      refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (norm_nonneg (y - g x))).2 fun _ => le_rfl) ?_
      rwa [← dist_eq_norm])
    have h5 := (ContinuousMap.dist_apply_le_dist x).trans h4.le
    simpa [superposeC, dist_eq_norm] using h5
  have h4 := (convex_ball (g x) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ)
    (f := Φ) (φ := fderiv ℝ Φ (g x)) (C := ε) (f' := fderiv ℝ Φ)
    (fun y _ => ((hΦ.differentiable one_ne_zero) y).hasFDerivAt.hasFDerivWithinAt) h3
    (mem_ball_self hδ) (y := g x + h x) (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact (h.norm_coe_le_norm x).trans_lt hh)
  rw [add_sub_cancel_left] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm x) hε.le)

/-- **Composition with a map of class `C^n` is of class `C^n`.** -/
theorem contDiff_superposeC (n : ℕ) : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : E → V}
    (hΦ : ContDiff ℝ n Φ), ContDiff ℝ n (superposeC (K := K) Φ hΦ.continuous) := by
  induction n with
  | zero => exact fun hΦ => contDiff_zero.2 (continuous_superposeC _ _)
  | succ n ih =>
    intro V _ _ Φ hΦ
    have h1 : ContDiff ℝ 1 Φ := hΦ.of_le (by exact_mod_cast Nat.le_add_left 1 n)
    have h2 : ContDiff ℝ n (fderiv ℝ Φ) := hΦ.fderiv_right (by norm_cast)
    have h3 := (contDiff_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := n)
      (f := superposeC (K := K) Φ hΦ.continuous)).2
      ⟨_, applyC.contDiff.comp (ih h2), hasFDerivAt_superposeC h1⟩
    exact_mod_cast h3

end Superpose

/-- The area of the subsets of a compact set. -/
def volC (S : TopologicalSpace.Compacts ℂ) : Measure S := Measure.comap Subtype.val volume

instance (S : TopologicalSpace.Compacts ℂ) : IsFiniteMeasure (volC S) := ⟨by
  have h : volC S univ = volume (S : Set ℂ) := by
    refine (Measure.comap_apply _ Subtype.val_injective
      (fun s hs => S.isCompact.measurableSet.subtype_image hs) _ MeasurableSet.univ).trans ?_
    rw [image_univ]; congr 1; exact Subtype.range_coe
  rw [h]; exact S.isCompact.measure_lt_top⟩

lemma integrable_volC (S : TopologicalSpace.Compacts ℂ) (g : C(S, ℂ)) : Integrable g (volC S) :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The integral over a compact set of functions on it. -/
def intC (S : TopologicalSpace.Compacts ℂ) : C(S, ℂ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ x, g x ∂(volC S)
      map_add' := fun g h => integral_add (integrable_volC S g) (integrable_volC S h)
      map_smul' := fun r g => integral_smul r _ } ((volC S).real univ) fun g => by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => g.norm_coe_le_norm x)

lemma intC_apply (S : TopologicalSpace.Compacts ℂ) (g : C(S, ℂ)) (G : ℂ → ℂ) (h : ∀ x : S, g x = G x) :
    intC S g = ∫ x in (S : Set ℂ), G x := by
  change ∫ x, g x ∂(volC S) = _
  rw [← integral_subtype_comap S.isCompact.measurableSet]
  exact integral_congr_ae (Eventually.of_forall h)

/-- **Superposition near a point.**  Let `g` be a map of class `C^n` into the continuous functions on a
compact space, and `Φ` of class `C^n` near the values of `g_{a₀}`.  Then `a ↦ Φ ∘ g_a` is of class `C^n`
at `a₀`. -/
theorem exists_superposeC {A E V K : Type} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} {g : A → C(K, E)}
    {a₀ : A} (hg : ContDiffAt ℝ n g a₀) {Φ : E → V} (hΦ : ∀ x, ContDiffAt ℝ n Φ (g a₀ x)) :
    ∃ G : A → C(K, V), ContDiffAt ℝ n G a₀ ∧ ∀ᶠ a in 𝓝 a₀, ∀ x, G a x = Φ (g a x) := by
  set C : Set E := range (g a₀) with hC
  have hCc : IsCompact C := isCompact_range (g a₀).continuous
  have hU : ∀ᶠ y in 𝓝ˢ C, ContDiffAt ℝ n Φ y := by
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro _ ⟨x, rfl⟩
    exact (hΦ x).eventually (by exact_mod_cast ENat.natCast_ne_coe_top n)
  obtain ⟨U, hUo, hCU, hU⟩ := eventually_nhdsSet_iff_exists.1 hU
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E) (n := (n : ℕ∞))
    hUo.isClosed_compl hCc.isClosed (disjoint_left.2 fun x hx hxC => hx (hCU hxC))
  have hχ : ContDiff ℝ n χ := χ.contMDiff.contDiff
  have hΨ : ContDiff ℝ n fun y => χ y • Φ y := contDiff_cutMul hχ fun y hy => hU y (by
    by_contra hyU
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hy
    exact (eventually_nhdsSet_iff_forall.1 h0) y hyU)
  refine ⟨fun a => superposeC (fun y => χ y • Φ y) hΨ.continuous (g a),
    (contDiff_superposeC n hΨ).contDiffAt.comp a₀ hg, ?_⟩
  obtain ⟨V, hVo, hCV, hV⟩ := eventually_nhdsSet_iff_exists.1 h1
  have h3 : ∀ᶠ a in 𝓝 a₀, ∀ x, g a x ∈ V := by
    have h4 : {f : C(K, E) | MapsTo f univ V} ∈ 𝓝 (g a₀) :=
      (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hVo).mem_nhds fun x _ => hCV ⟨x, rfl⟩
    filter_upwards [hg.continuousAt h4] with a ha x
    exact ha (mem_univ x)
  filter_upwards [h3] with a hV' x
  change χ (g a x) • Φ (g a x) = _
  rw [hV _ (hV' x), one_smul]

/-- **Integrals of superpositions.** -/
theorem contDiffAt_intC {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (S : TopologicalSpace.Compacts ℂ) {g : A → C(S, E)}
    {a₀ : A} (hg : ContDiffAt ℝ n g a₀) {Φ : E → ℂ} (hΦ : ∀ x, ContDiffAt ℝ n Φ (g a₀ x))
    {G : A → ℂ} (hG : ∀ᶠ a in 𝓝 a₀, ∀ Ψ : C(S, ℂ), (∀ x, Ψ x = Φ (g a x)) → G a = intC S Ψ) :
    ContDiffAt ℝ n G a₀ := by
  obtain ⟨Ψ, h1, h2⟩ := exists_superposeC hg hΦ
  refine ((intC S).contDiff.contDiffAt.comp a₀ h1).congr_of_eventuallyEq ?_
  filter_upwards [hG, h2] with a ha hΨ using ha _ hΨ

/-! ## 2. Families of isothermal coordinates -/

/-- **Smooth families of isothermal coordinates**, for an arbitrary smooth family of structures. -/
theorem exists_holCoord_general {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] (n : ℕ) {k : A × ℂ → ℂ →L[ℝ] ℂ} {a₀ : A} {z₀ : ℂ}
    (hk : ContDiffAt ℝ ∞ k (a₀, z₀))
    (hkz : ∀ᶠ p in 𝓝 (a₀, z₀), ContDiffAt ℝ ∞ (fun z => k (p.1, z)) p.2)
    (hsq : ∀ᶠ p in 𝓝 (a₀, z₀), ∀ v, k p (k p v) = -v) :
    ∃ ζ : A × ℂ → ℂ, ContDiffAt ℝ n ζ (a₀, z₀) ∧
      (fderiv ℝ (fun z => ζ (a₀, z)) z₀).IsInvertible ∧
      ∀ᶠ p in 𝓝 (a₀, z₀), ∀ v, fderiv ℝ (fun z => ζ (p.1, z)) p.2 (k p v) =
        Complex.I * fderiv ℝ (fun z => ζ (p.1, z)) p.2 v := by
  obtain ⟨c⟩ : Nonempty (E2 ≃L[ℝ] ℂ) := ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩
  have hs0 : ContinuousAt (fun z : ℂ => (a₀, z)) z₀ := by fun_prop
  obtain ⟨U, hU, hUo, hzU⟩ := _root_.eventually_nhds_iff.1 ((hs0.eventually hkz).and (hs0.eventually hsq))
  let k₁ : E2 → E2 →L[ℝ] E2 := fun y =>
    (c.symm : ℂ →L[ℝ] E2) ∘L k (a₀, c y) ∘L (c : E2 →L[ℝ] ℂ)
  obtain ⟨e, he, h1, -⟩ := p1so_isothermal_plane (k := k₁) (U := c ⁻¹' U) (hUo.preimage c.continuous)
    (fun y hy => (contDiffAt_const.clm_comp ((((hU _ hy).1).comp y c.contDiff.contDiffAt).clm_comp
      contDiffAt_const)).contDiffWithinAt)
    (fun y hy v => by
      change c.symm (k _ (c (c.symm (k _ (c v))))) = _
      rw [c.apply_symm_apply, (hU _ hy).2, map_neg, c.symm_apply_apply]) (y₀ := c.symm z₀)
    (by simpa using hzU)
  let g : ℂ → ℂ := fun z => e (c.symm z)
  let h : ℂ → ℂ := fun ξ => c (e.symm ξ)
  have hsrc : ∀ᶠ z in 𝓝 z₀, c.symm z ∈ e.source :=
    c.symm.continuous.continuousAt.eventually (e.open_source.mem_nhds h1)
  have hg : ∀ z, c.symm z ∈ e.source → ContDiffAt ℝ ∞ g z := fun z hz =>
    (he.smooth _ hz).comp z c.symm.contDiff.contDiffAt
  have hg' : ∀ z, c.symm z ∈ e.source →
      HasFDerivAt g ((fderiv ℝ e (c.symm z)).comp (c.symm : ℂ →L[ℝ] E2)) z := fun z hz =>
    ((he.smooth _ hz).differentiableAt (by simp)).hasFDerivAt.comp z c.symm.hasFDerivAt
  have hinv : ∀ z, c.symm z ∈ e.source → (fderiv ℝ g z).IsInvertible := fun z hz => by
    rw [(hg' z hz).fderiv]
    exact (he.inv _ hz).comp ⟨c.symm, rfl⟩
  have hhol : ∀ z, c.symm z ∈ e.source → ∀ v, fderiv ℝ g z (k (a₀, z) v) = Complex.I * fderiv ℝ g z v := by
    intro z hz v
    have h2 := he.holo _ hz (c.symm v)
    rw [(hg' z hz).fderiv]
    simpa [k₁] using h2
  have hgh : ∀ᶠ ξ in 𝓝 (g z₀), g (h ξ) = ξ := by
    filter_upwards [e.open_target.mem_nhds (e.map_source h1)] with ξ hξ
    change e (c.symm (c (e.symm ξ))) = ξ
    rw [c.symm_apply_apply, e.right_inv hξ]
  have hhg : ∀ z, c.symm z ∈ e.source → h (g z) = z := fun z hz => by
    change c (e.symm (e (c.symm z))) = z
    rw [e.left_inv hz, c.apply_symm_apply]
  have hh : ∀ z, c.symm z ∈ e.source → ContDiffAt ℝ ∞ h (g z) := fun z hz => by
    obtain ⟨L, hL⟩ := he.inv _ hz
    have h3 : ContDiffAt ℝ ∞ e.symm (e (c.symm z)) := e.contDiffAt_symm (f₀' := L) (e.map_source hz)
      (by rw [e.left_inv hz, hL]; exact ((he.smooth _ hz).differentiableAt (by simp)).hasFDerivAt)
      (by rw [e.left_inv hz]; exact he.smooth _ hz)
    exact c.contDiff.contDiffAt.comp (g z) h3
  -- the structures in the new coordinate
  let k₂ : A × ℂ → ℂ →L[ℝ] ℂ := fun p =>
    fderiv ℝ g (h p.2) ∘L k (p.1, h p.2) ∘L fderiv ℝ h p.2
  have hDg : ∀ z, c.symm z ∈ e.source → ContDiffAt ℝ ∞ (fun ξ => fderiv ℝ g (h ξ)) (g z) := fun z hz =>
    ContDiffAt.comp (g z) (g := fderiv ℝ g) (by
      rw [hhg z hz]; exact (hg z hz).fderiv_right (by simp)) (hh z hz)
  have hDh : ∀ z, c.symm z ∈ e.source → ContDiffAt ℝ ∞ (fun ξ => fderiv ℝ h ξ) (g z) := fun z hz =>
    (hh z hz).fderiv_right (by simp)
  have hinvD : ∀ z, c.symm z ∈ e.source → ∀ v, fderiv ℝ h (g z) (fderiv ℝ g z v) = v := fun z hz v => by
    have h3 : HasFDerivAt (fun z => h (g z)) ((fderiv ℝ h (g z)).comp (fderiv ℝ g z)) z :=
      ((hh z hz).differentiableAt (by simp)).hasFDerivAt.comp z ((hg z hz).differentiableAt (by simp)).hasFDerivAt
    have h4 : HasFDerivAt (fun z => h (g z)) (ContinuousLinearMap.id ℝ ℂ) z := by
      refine (hasFDerivAt_id z).congr_of_eventuallyEq ?_
      filter_upwards [(e.open_source.preimage c.symm.continuous).mem_nhds hz] with y hy using hhg y hy
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h3.unique h4)
  have hinvD' : ∀ z, c.symm z ∈ e.source → ∀ v, fderiv ℝ g z (fderiv ℝ h (g z) v) = v := fun z hz v => by
    obtain ⟨L, hL⟩ := hinv z hz
    have h3 := hinvD z hz (L.symm v)
    rw [← hL] at h3 ⊢
    change fderiv ℝ h (g z) (L (L.symm v)) = _ at h3
    rw [L.apply_symm_apply] at h3
    change L (fderiv ℝ h (g z) v) = v
    rw [h3, L.apply_symm_apply]
  have hz₀ : c.symm z₀ ∈ e.source := h1
  have hcG : ContinuousAt (fun p : A × ℂ => (p.1, h p.2)) (a₀, g z₀) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (g := h) (hh z₀ hz₀).continuousAt continuousAt_snd)
  have hval : (a₀, h (g z₀)) = (a₀, z₀) := by rw [hhg z₀ hz₀]
  have hcG' : Tendsto (fun p : A × ℂ => (p.1, h p.2)) (𝓝 (a₀, g z₀)) (𝓝 (a₀, z₀)) := by
    rw [← hval]; exact hcG.tendsto
  have hξ : ∀ᶠ p : A × ℂ in 𝓝 (a₀, g z₀), ∃ z, c.symm z ∈ e.source ∧ g z = p.2 := by
    have h3 : ∀ᶠ p : A × ℂ in 𝓝 (a₀, g z₀), p.2 ∈ e.target :=
      continuousAt_snd.eventually (e.open_target.mem_nhds (e.map_source h1))
    filter_upwards [h3] with p hp
    refine ⟨c (e.symm p.2), by rw [c.symm_apply_apply]; exact e.map_target hp, ?_⟩
    change e (c.symm (c (e.symm p.2))) = _
    rw [c.symm_apply_apply, e.right_inv hp]
  obtain ⟨ζ, hζ, hζ0, hζ1⟩ := exists_holCoord (n + 1) (k := k₂) (a₀ := a₀) (z₀ := g z₀)
    (by
      refine ((hDg z₀ hz₀).comp (a₀, g z₀) contDiffAt_snd).clm_comp (ContDiffAt.clm_comp ?_
        ((hDh z₀ hz₀).comp (a₀, g z₀) contDiffAt_snd))
      exact ContDiffAt.comp (a₀, g z₀) (g := k) (f := fun p : A × ℂ => (p.1, h p.2))
        (by change ContDiffAt ℝ ∞ k (a₀, h (g z₀)); rw [hval]; exact hk)
        (contDiffAt_fst.prodMk (ContDiffAt.comp (a₀, g z₀) (g := h) (hh z₀ hz₀) contDiffAt_snd)))
    (by
      filter_upwards [hξ, hcG'.eventually hkz] with p hp hp2
      obtain ⟨z, hz, hzp⟩ := hp
      rw [← hzp] at hp2 ⊢
      refine (hDg z hz).clm_comp (ContDiffAt.clm_comp ?_ (hDh z hz))
      exact ContDiffAt.comp (g z) (g := fun z => k (p.1, z)) hp2 (hh z hz))
    (by
      filter_upwards [hξ, hcG'.eventually hsq] with p hp hp2 v
      obtain ⟨z, hz, hzp⟩ := hp
      rw [← hzp] at hp2
      change fderiv ℝ g (h p.2) (k (p.1, h p.2) (fderiv ℝ h p.2 (fderiv ℝ g (h p.2)
        (k (p.1, h p.2) (fderiv ℝ h p.2 v))))) = -v
      rw [← hzp]
      rw [hhg z hz] at hp2 ⊢
      rw [hinvD z hz, hp2, map_neg, hinvD' z hz])
    (by
      filter_upwards [e.open_target.mem_nhds (e.map_source h1)] with ξ hξt
      have hz : c.symm (h ξ) ∈ e.source := by
        change c.symm (c (e.symm ξ)) ∈ _
        rw [c.symm_apply_apply]; exact e.map_target hξt
      have h3 : g (h ξ) = ξ := by
        change e (c.symm (c (e.symm ξ))) = ξ
        rw [c.symm_apply_apply, e.right_inv hξt]
      refine ContinuousLinearMap.ext fun v => ?_
      change fderiv ℝ g (h ξ) (k (a₀, h ξ) (fderiv ℝ h ξ v)) = _
      rw [hhol _ hz]
      have h4 := hinvD' (h ξ) hz v
      rw [h3] at h4
      rw [h4, nodeBel_Jc_apply])
  have hchain : ∀ᶠ p : A × ℂ in 𝓝 (a₀, z₀), DifferentiableAt ℝ (fun ξ => ζ (p.1, ξ)) (g p.2) := by
    have h3 : ∀ᶠ q in 𝓝 (a₀, g z₀), DifferentiableAt ℝ (fun ξ => ζ (q.1, ξ)) q.2 := by
      filter_upwards [hζ.eventually (by exact_mod_cast ENat.natCast_ne_coe_top (n + 1))] with q hq
      exact ((hq.differentiableAt (by simp)).comp q.2
        (f := fun ξ => (q.1, ξ)) (by fun_prop) : _)
    exact (continuousAt_fst.prodMk (ContinuousAt.comp (g := g) (x := (a₀, z₀)) (hg z₀ hz₀).continuousAt
      continuousAt_snd)).eventually h3
  have hsrc' : ∀ᶠ p : A × ℂ in 𝓝 (a₀, z₀), c.symm p.2 ∈ e.source :=
    (continuousAt_snd (p := (a₀, z₀))).eventually hsrc
  refine ⟨fun p => ζ (p.1, g p.2), ?_, ?_, ?_⟩
  · exact ContDiffAt.comp (a₀, z₀) (g := ζ) (f := fun p : A × ℂ => (p.1, g p.2))
      (hζ.of_le (by exact_mod_cast Nat.le_succ n))
      (contDiffAt_fst.prodMk (ContDiffAt.comp (a₀, z₀) (g := g)
        ((hg z₀ hz₀).of_le (WithTop.coe_le_coe.2 le_top)) contDiffAt_snd))
  · simp only [hζ0]; exact hinv z₀ hz₀
  · filter_upwards [hchain, hsrc', (continuousAt_fst.prodMk (ContinuousAt.comp (g := g) (x := (a₀, z₀))
      (hg z₀ hz₀).continuousAt continuousAt_snd)).eventually hζ1] with p hp hz hp1 v
    have h3 : fderiv ℝ (fun z => ζ (p.1, g z)) p.2 =
        (fderiv ℝ (fun ξ => ζ (p.1, ξ)) (g p.2)).comp (fderiv ℝ g p.2) :=
      (hp.hasFDerivAt.comp p.2 ((hg _ hz).differentiableAt (by simp)).hasFDerivAt).fderiv
    have h4 := hp1 (fderiv ℝ g p.2 v)
    change fderiv ℝ (fun ξ => ζ (p.1, ξ)) (g p.2) (fderiv ℝ g (h (g p.2)) (k (p.1, h (g p.2))
      (fderiv ℝ h (g p.2) (fderiv ℝ g p.2 v)))) = _ at h4
    rw [hinvD _ hz, hhg _ hz] at h4
    change fderiv ℝ (fun z => ζ (p.1, g z)) p.2 _ = Complex.I * fderiv ℝ (fun z => ζ (p.1, g z)) p.2 v
    rw [h3]; exact h4

/-! ## 3. The formula of Pompeiu in a coordinate -/

section Pompeiu

variable {U : Set ℂ} {ζ : ℂ → ℂ}

/-- An injective map with invertible derivative is a homeomorphism onto an open set. -/
theorem exists_openPartialHomeomorph (hU : IsOpen U) (hi : InjOn ζ U) (hζ : ∀ x ∈ U, ContDiffAt ℝ 1 ζ x)
    (hinv : ∀ x ∈ U, (fderiv ℝ ζ x).IsInvertible) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, e.source = U ∧ ⇑e = ζ ∧ ∀ x ∈ U, ContDiffAt ℝ 1 e.symm (ζ x) := by
  have ho : IsOpenMap (U.domRestrict ζ) := by
    refine isOpenMap_iff_nhds_le.2 fun x => ?_
    obtain ⟨L, hL⟩ := hinv x x.2
    have h1 : HasStrictFDerivAt ζ (L : ℂ →L[ℝ] ℂ) x := by
      rw [hL]; exact (hζ x x.2).hasStrictFDerivAt one_ne_zero
    have h2 := h1.map_nhds_eq_of_equiv
    have h3 : Filter.map Subtype.val (𝓝 x) = 𝓝 (x : ℂ) := hU.isOpenEmbedding_subtypeVal.map_nhds_eq x
    change 𝓝 (ζ x) ≤ Filter.map (ζ ∘ Subtype.val) (𝓝 x)
    rw [← Filter.map_map, h3, h2]
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict hi.toPartialEquiv
    (fun x hx => (hζ x hx).continuousAt.continuousWithinAt) ho hU
  refine ⟨e, rfl, rfl, fun x hx => ?_⟩
  obtain ⟨L, hL⟩ := hinv x hx
  have h1 : e.symm (ζ x) = x := e.left_inv hx
  exact e.contDiffAt_symm (f₀' := L) (e.map_source hx)
    (by rw [h1, hL]; exact ((hζ x hx).differentiableAt one_ne_zero).hasFDerivAt)
    (by rw [h1]; exact hζ x hx)

/-- The function `∂̄(χ ∘ ζ⁻¹)(ζ(x))`, written with the inverse `A` of the derivative of `ζ` at `x`. -/
def barCut (D : ℂ →L[ℝ] ℝ) (A : ℂ →L[ℝ] ℂ) : ℂ := (1 / 2 : ℂ) * ((D (A 1) : ℂ) + Complex.I * (D (A Complex.I) : ℂ))

/-- **The formula of Pompeiu in the coordinate `ζ`** for a function `χ H`, where `H` is holomorphic for the
structure defined by `ζ`, and `χ` is a cut-off function. -/
theorem pompeiu_pullback (hU : IsOpen U) (hi : InjOn ζ U) (hζ : ∀ x ∈ U, ContDiffAt ℝ 1 ζ x)
    (hinv : ∀ x ∈ U, (fderiv ℝ ζ x).IsInvertible) {χ : ℂ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) {H : ℂ → ℂ} (hH : ∀ x ∈ U, ContDiffAt ℝ 1 H x)
    (hol : ∀ x ∈ U, ∀ v w, fderiv ℝ ζ x v = Complex.I * fderiv ℝ ζ x w →
      fderiv ℝ H x v = Complex.I * fderiv ℝ H x w) {z : ℂ} (hz : z ∈ U) :
    χ z • H z = ∫ x in U, |(fderiv ℝ ζ x).det| •
      (cauchyKer (ζ z - ζ x) * (barCut (fderiv ℝ χ x) (fderiv ℝ ζ x).inverse * H x)) := by
  classical
  obtain ⟨e, he, heζ, hsymm⟩ := exists_openPartialHomeomorph hU hi hζ hinv
  set V : Set ℂ := ζ '' U with hV
  have hVt : V = e.target := by rw [hV, ← heζ, ← he]; exact e.image_source_eq_target
  have hVo : IsOpen V := by rw [hVt]; exact e.open_target
  let u : ℂ → ℂ := V.indicator fun ξ => χ (e.symm ξ) • H (e.symm ξ)
  have hl : ∀ x ∈ U, e.symm (ζ x) = x := fun x hx => by rw [← heζ]; exact e.left_inv (he ▸ hx)
  have hK : IsCompact (ζ '' tsupport χ) :=
    hχc.isCompact.image_of_continuousOn fun x hx => (hζ x (hχU hx)).continuousAt.continuousWithinAt
  have hu0 : ∀ ξ ∉ ζ '' tsupport χ, u ξ = 0 := fun ξ hξ => by
    by_cases h : ξ ∈ V
    · obtain ⟨x, hx, rfl⟩ := h
      have h1 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hξ ⟨x, h, rfl⟩
      refine (indicator_of_mem (mem_image_of_mem ζ hx) _).trans ?_
      rw [hl x hx, h1, zero_smul]
    · exact indicator_of_notMem h _
  have hu0' : ∀ ξ ∉ V, u =ᶠ[𝓝 ξ] fun _ => 0 := fun ξ hξ => by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hξ (image_mono hχU h)] with y hy
    exact hu0 y hy
  have hu : ContDiff ℝ 1 u := contDiff_iff_contDiffAt.2 fun ξ => by
    by_cases h : ξ ∈ V
    · have h1 : u =ᶠ[𝓝 ξ] fun ξ => χ (e.symm ξ) • H (e.symm ξ) := by
        filter_upwards [hVo.mem_nhds h] with y hy using indicator_of_mem hy _
      refine ContDiffAt.congr_of_eventuallyEq ?_ h1
      obtain ⟨x, hx, rfl⟩ := h
      refine (hχ.contDiffAt.comp _ (hsymm x hx)).smul (ContDiffAt.comp (ζ x) (g := H) ?_ (hsymm x hx))
      rw [hl x hx]; exact hH x hx
    · exact contDiffAt_const.congr_of_eventuallyEq (hu0' ξ h)
  have huc : HasCompactSupport u := HasCompactSupport.intro hK hu0
  have huz : ∀ x ∈ U, u (ζ x) = χ x • H x := fun x hx => by
    refine (indicator_of_mem (mem_image_of_mem ζ hx) _).trans ?_
    rw [hl x hx]
  have hbar0 : ∀ ξ ∉ V, nodeBel_dbarF u ξ = 0 := fun ξ hξ => by
    rw [nodeBel_dbarF, (hu0' ξ hξ).fderiv_eq]; simp
  have hbar : ∀ x ∈ U, nodeBel_dbarF u (ζ x) = barCut (fderiv ℝ χ x) (fderiv ℝ ζ x).inverse * H x := by
    intro x hx
    have h1 : HasFDerivAt (fun x => u (ζ x)) ((fderiv ℝ u (ζ x)).comp (fderiv ℝ ζ x)) x :=
      ((hu.differentiable one_ne_zero) _).hasFDerivAt.comp x
        ((hζ x hx).differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (fun x => u (ζ x))
        (χ x • fderiv ℝ H x + (fderiv ℝ χ x).smulRight (H x)) x := by
      refine (((hχ.differentiable one_ne_zero) x).hasFDerivAt.smul
        ((hH x hx).differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hx] with y hy using huz y hy
    obtain ⟨L, hL⟩ := hinv x hx
    have hA : ∀ v, fderiv ℝ ζ x ((fderiv ℝ ζ x).inverse v) = v := fun v => by
      rw [← hL, ContinuousLinearMap.inverse_equiv]; exact L.apply_symm_apply v
    have h3 : ∀ v, fderiv ℝ u (ζ x) v = χ x • fderiv ℝ H x ((fderiv ℝ ζ x).inverse v) +
        fderiv ℝ χ x ((fderiv ℝ ζ x).inverse v) • H x := fun v => by
      have h4 := congrArg (fun T : ℂ →L[ℝ] ℂ => T ((fderiv ℝ ζ x).inverse v)) (h1.unique h2)
      change fderiv ℝ u (ζ x) (fderiv ℝ ζ x ((fderiv ℝ ζ x).inverse v)) = _ at h4
      rw [hA] at h4; exact h4
    have h5 := hol x hx ((fderiv ℝ ζ x).inverse Complex.I) ((fderiv ℝ ζ x).inverse 1)
      (by rw [hA, hA, mul_one])
    rw [nodeBel_dbarF, h3, h3, h5, barCut]
    simp only [Complex.real_smul]
    linear_combination (1 / 2 : ℂ) * (χ x : ℂ) * (fderiv ℝ H x ((fderiv ℝ ζ x).inverse 1)) * Complex.I_mul_I
  have h6 := pompeiu nodeBel_Jc_sq hu huc (ζ z)
  rw [← huz z hz, ← h6]
  simp only [nodeBel_dbar_eq, nodeBel_cmulL_Jc]
  have h7 : ∫ t, cauchyKer t * nodeBel_dbarF u (ζ z - t) = ∫ ξ, cauchyKer (ζ z - ξ) * nodeBel_dbarF u ξ := by
    rw [← integral_sub_left_eq_self (fun t => cauchyKer t * nodeBel_dbarF u (ζ z - t)) volume (ζ z)]
    simp only [sub_sub_cancel]
  rw [h7, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) fun ξ hξ => by rw [hbar0 ξ hξ, mul_zero],
    hV, integral_image_eq_integral_abs_det_fderiv_smul volume hU.measurableSet
      (fun x hx => ((hζ x hx).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt) hi]
  exact setIntegral_congr_fun hU.measurableSet fun x hx => by
    rw [hbar x hx]

end Pompeiu

/-! ## 4. Partial derivatives -/

section Joint

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivative in the point. -/
def dPt (ζ : W × ℂ → ℂ) (p : W × ℂ) : ℂ →L[ℝ] ℂ := fderiv ℝ (fun z => ζ (p.1, z)) p.2

lemma dPt_eq {ζ : W × ℂ → ℂ} {p : W × ℂ} (h : DifferentiableAt ℝ ζ p) :
    dPt ζ p = (fderiv ℝ ζ p).comp (ContinuousLinearMap.inr ℝ W ℂ) := by
  have h1 : HasFDerivAt (fun z : ℂ => (p.1, z)) (ContinuousLinearMap.inr ℝ W ℂ) p.2 := hasFDerivAt_prodMk_right _ _
  exact (HasFDerivAt.comp p.2 (g := ζ) (f := fun z : ℂ => (p.1, z)) h.hasFDerivAt h1).fderiv

lemma contDiffAt_dPt {ζ : W × ℂ → ℂ} {p : W × ℂ} {n : ℕ} (h : ContDiffAt ℝ (n + 1 : ℕ) ζ p) :
    ContDiffAt ℝ n (dPt ζ) p := by
  have h1 : ContDiffAt ℝ n (fun p => (fderiv ℝ ζ p).comp (ContinuousLinearMap.inr ℝ W ℂ)) p :=
    (h.fderiv_right (by norm_cast)).clm_comp contDiffAt_const
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [h.eventually (by exact_mod_cast ENat.natCast_ne_coe_top (n + 1))] with q hq
  exact dPt_eq (hq.differentiableAt (by simp))

lemma eventually_dPt_invertible {ζ : W × ℂ → ℂ} {p : W × ℂ} (h : ContDiffAt ℝ (1 : ℕ) ζ p)
    (hi : (dPt ζ p).IsInvertible) : ∀ᶠ q in 𝓝 p, (dPt ζ q).IsInvertible := by
  obtain ⟨L, hL⟩ := hi
  have h1 := (contDiffAt_dPt (n := 0) h).continuousAt
  have h2 := h1 (by rw [← hL]; exact ContinuousLinearEquiv.nhds L)
  exact h2

/-- The map `(w, z) ↦ (w, ζ(w, z))` has a local inverse. -/
theorem exists_fibre_inverse [CompleteSpace W] {ζ : W × ℂ → ℂ} {p : W × ℂ} {n : ℕ}
    (h : ContDiffAt ℝ (n + 1 : ℕ) ζ p) (hi : (dPt ζ p).IsInvertible) :
    ∃ e : OpenPartialHomeomorph (W × ℂ) (W × ℂ), p ∈ e.source ∧ (∀ q, e q = (q.1, ζ q)) ∧
      ContDiffAt ℝ (n + 1 : ℕ) e.symm (p.1, ζ p) := by
  obtain ⟨L, hL⟩ := hi
  have hd := h.differentiableAt (by simp)
  let T : (W × ℂ) ≃L[ℝ] (W × ℂ) := ContinuousLinearEquiv.skewProd (ContinuousLinearEquiv.refl ℝ W) L
    ((fderiv ℝ ζ p).comp (ContinuousLinearMap.inl ℝ W ℂ))
  have h1 : ContDiffAt ℝ (n + 1 : ℕ) (fun q : W × ℂ => (q.1, ζ q)) p := contDiffAt_fst.prodMk h
  have h2 : HasFDerivAt (fun q : W × ℂ => (q.1, ζ q)) (T : (W × ℂ) →L[ℝ] (W × ℂ)) p := by
    have h3 : (T : (W × ℂ) →L[ℝ] (W × ℂ)) = (ContinuousLinearMap.fst ℝ W ℂ).prod (fderiv ℝ ζ p) := by
      refine ContinuousLinearMap.ext fun q => ?_
      have h4 : L q.2 = fderiv ℝ ζ p (0, q.2) := by
        change (L : ℂ →L[ℝ] ℂ) q.2 = _
        rw [hL, dPt_eq hd]; rfl
      refine Prod.ext rfl ?_
      change L q.2 + fderiv ℝ ζ p (q.1, 0) = fderiv ℝ ζ p q
      rw [h4, ← map_add]; congr 1; ext <;> simp
    rw [h3]; exact hasFDerivAt_fst.prodMk hd.hasFDerivAt
  exact ⟨h1.toOpenPartialHomeomorph _ h2 (by simp), h1.mem_toOpenPartialHomeomorph_source h2 (by simp),
    fun q => rfl, h1.to_localInverse h2 (by simp)⟩

lemma det_eq (L : ℂ →L[ℝ] ℂ) : L.det = (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
  change LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

lemma contDiff_det {n : WithTop ℕ∞} : ContDiff ℝ n fun L : ℂ →L[ℝ] ℂ => L.det := by
  have e : (fun L : ℂ →L[ℝ] ℂ => L.det) = fun L => Complex.reCLM (L 1) * Complex.imCLM (L Complex.I) -
      Complex.reCLM (L Complex.I) * Complex.imCLM (L 1) := funext det_eq
  rw [e]
  have h : ∀ v : ℂ, ContDiff ℝ n fun L : ℂ →L[ℝ] ℂ => L v := fun v =>
    (ContinuousLinearMap.apply ℝ ℂ v).contDiff
  exact ((Complex.reCLM.contDiff.comp (h _)).mul (Complex.imCLM.contDiff.comp (h _))).sub
    ((Complex.reCLM.contDiff.comp (h _)).mul (Complex.imCLM.contDiff.comp (h _)))

lemma det_ne_zero_of_invertible {L : ℂ →L[ℝ] ℂ} (h : L.IsInvertible) : L.det ≠ 0 := by
  obtain ⟨T, rfl⟩ := h
  exact (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero

/-- The compact disc of radius `r` around `z₀`. -/
def discC (z₀ : ℂ) (r : ℝ) : TopologicalSpace.Compacts ℂ := ⟨closedBall z₀ r, isCompact_closedBall z₀ r⟩

/-- The compact ring `r ≤ |z - z₀| ≤ R`. -/
def ringC (z₀ : ℂ) (r R : ℝ) : TopologicalSpace.Compacts ℂ :=
  ⟨closedBall z₀ R \ ball z₀ r, (isCompact_closedBall z₀ R).diff isOpen_ball⟩

variable [FiniteDimensional ℝ W]

/-- The argument `((w, z), (x, f_w(x)))` as a continuous function of `x` in a smaller compact set. -/
lemma exists_argument {S S' : TopologicalSpace.Compacts ℂ} (h : (S' : Set ℂ) ⊆ S) :
    ∃ T : (W × ℂ) × C(S, ℂ) →L[ℝ] C(S', (W × ℂ) × (ℂ × ℂ)), ∃ c : C(S', (W × ℂ) × (ℂ × ℂ)),
      ∀ a g (x : S'), (T (a, g) + c) x = (a, ((x : ℂ), g ⟨x, h x.2⟩)) := by
  refine ⟨LinearMap.mkContinuous
    { toFun := fun a => ⟨fun x : S' => (a.1, ((0 : ℂ), a.2 ⟨x, h x.2⟩)), by fun_prop⟩
      map_add' := fun a b => by ext x <;> simp
      map_smul' := fun r a => by ext x <;> simp } 1 fun a => ?_,
    ⟨fun x : S' => ((0 : W × ℂ), ((x : ℂ), (0 : ℂ))), by fun_prop⟩, fun a g x => ?_⟩
  · rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => ?_
    change ‖(a.1, ((0 : ℂ), a.2 ⟨x, h x.2⟩))‖ ≤ _
    refine max_le (norm_fst_le a) (max_le (by rw [norm_zero]; exact norm_nonneg _) ?_)
    exact (a.2.norm_coe_le_norm _).trans (norm_snd_le a)
  · change ((a, ((0 : ℂ), g ⟨x, h x.2⟩)) : (W × ℂ) × (ℂ × ℂ)) + ((0 : W × ℂ), ((x : ℂ), (0 : ℂ))) = _
    simp

/-- **Smoothness in the parameter and the point.**  Let `f_w` be holomorphic maps from `k(w, ·)` to
`J(w, ·)` near `z₀`, for smooth families `k` and `J` of complex structures.  If `w ↦ f_w` is of class
`C^n` at `w₀` into the continuous functions on a disc around `z₀`, then `(w, z) ↦ f_w(z)` is of class
`C^n` at `(w₀, z₀)`. -/
theorem contDiffAt_joint (n : ℕ) {k J : W × ℂ → ℂ →L[ℝ] ℂ} {f : W → ℂ → ℂ} {w₀ : W} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hk : ContDiffAt ℝ ∞ k (w₀, z₀))
    (hkz : ∀ᶠ p in 𝓝 (w₀, z₀), ContDiffAt ℝ ∞ (fun z => k (p.1, z)) p.2)
    (hksq : ∀ᶠ p in 𝓝 (w₀, z₀), ∀ v, k p (k p v) = -v)
    (hJ : ContDiffAt ℝ ∞ J (w₀, f w₀ z₀))
    (hJz : ∀ᶠ p in 𝓝 (w₀, f w₀ z₀), ContDiffAt ℝ ∞ (fun z => J (p.1, z)) p.2)
    (hJsq : ∀ᶠ p in 𝓝 (w₀, f w₀ z₀), ∀ v, J p (J p v) = -v)
    {g : W → C(discC z₀ r, ℂ)} (hg : ContDiffAt ℝ n g w₀) (hgf : ∀ᶠ w in 𝓝 w₀, ∀ x, g w x = f w x)
    (hf : ∀ᶠ w in 𝓝 w₀, ∀ z ∈ ball z₀ r, ContDiffAt ℝ 1 (f w) z ∧
      ∀ v, fderiv ℝ (f w) z (k (w, z) v) = J (w, f w z) (fderiv ℝ (f w) z v)) :
    ContDiffAt ℝ n (fun p : W × ℂ => f p.1 p.2) (w₀, z₀) := by
  have hcf0 : ContinuousAt (fun p : W × ℂ => f p.1 p.2) (w₀, z₀) := by
    rw [Metric.continuousAt_iff']
    intro ε hε
    have h1 : ∀ᶠ p : W × ℂ in 𝓝 (w₀, z₀), p.2 ∈ ball z₀ r :=
      (continuousAt_snd (p := (w₀, z₀))).eventually (ball_mem_nhds z₀ hr)
    have h2 := (continuousAt_fst (p := (w₀, z₀))).eventually hgf
    have h3 := (continuousAt_fst (p := (w₀, z₀))).eventually
      (Metric.continuousAt_iff'.1 hg.continuousAt (ε / 2) (half_pos hε))
    have h4 := (continuousAt_snd (p := (w₀, z₀))).eventually (Metric.continuousAt_iff'.1
      (hf.self_of_nhds z₀ (mem_ball_self hr)).1.continuousAt (ε / 2) (half_pos hε))
    filter_upwards [h1, h2, h3, h4] with p hp1 hp2 hp3 hp4
    have h5 := (ContinuousMap.dist_apply_le_dist (f := g p.1) (g := g w₀)
      ⟨p.2, ball_subset_closedBall hp1⟩).trans_lt hp3
    rw [hp2, hgf.self_of_nhds] at h5
    exact (dist_triangle _ (f w₀ p.2) _).trans_lt (by linarith)
  have hcF : ContinuousAt (fun p : W × ℂ => (p.1, f p.1 p.2)) (w₀, z₀) := continuousAt_fst.prodMk hcf0
  obtain ⟨ζ, hζ, hζi, hζh⟩ := exists_holCoord_general (n + 2) hk hkz hksq
  obtain ⟨η, hη, hηi, hηh⟩ := exists_holCoord_general (n + 2) hJ hJz hJsq
  obtain ⟨eζ, heζ, heζ', -⟩ := exists_fibre_inverse (n := n + 1) (p := (w₀, z₀)) hζ hζi
  obtain ⟨eη, heη, heη', heηs⟩ := exists_fibre_inverse (n := n + 1) (p := (w₀, f w₀ z₀)) hη hηi
  have hne : ((n + 2 : ℕ) : WithTop ℕ∞) ≠ ∞ := by exact_mod_cast ENat.natCast_ne_coe_top (n + 2)
  have h12 : ((1 : ℕ) : WithTop ℕ∞) ≤ ((n + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_add_left 1 (n + 1)
  -- the neighbourhood
  have hP : ∀ᶠ p in 𝓝 (w₀, z₀), (p ∈ eζ.source ∧ ContDiffAt ℝ (n + 2 : ℕ) ζ p ∧ (dPt ζ p).IsInvertible ∧
      (∀ v, dPt ζ p (k p v) = Complex.I * dPt ζ p v)) ∧
      ((p.1, f p.1 p.2) ∈ eη.source ∧ ContDiffAt ℝ (n + 2 : ℕ) η (p.1, f p.1 p.2) ∧
      (∀ v, dPt η (p.1, f p.1 p.2) (J (p.1, f p.1 p.2) v) = Complex.I * dPt η (p.1, f p.1 p.2) v)) ∧
      (p.2 ∈ ball z₀ r ∧ (∀ x, g p.1 x = f p.1 x) ∧ ContDiffAt ℝ 1 (f p.1) p.2 ∧
      ∀ v, fderiv ℝ (f p.1) p.2 (k p v) = J (p.1, f p.1 p.2) (fderiv ℝ (f p.1) p.2 v)) := by
    have h1 : ∀ᶠ p : W × ℂ in 𝓝 (w₀, z₀), p.2 ∈ ball z₀ r :=
      (continuousAt_snd (p := (w₀, z₀))).eventually (ball_mem_nhds z₀ hr)
    have h2 := (continuousAt_fst (p := (w₀, z₀))).eventually hgf
    have h3 := (continuousAt_fst (p := (w₀, z₀))).eventually hf
    have h4 : ∀ᶠ p in 𝓝 (w₀, z₀), p ∈ eζ.source := eζ.open_source.mem_nhds heζ
    have h5 : ∀ᶠ p in 𝓝 (w₀, f w₀ z₀), p ∈ eη.source := eη.open_source.mem_nhds heη
    refine (h4.and ((hζ.eventually hne).and
      ((eventually_dPt_invertible (hζ.of_le h12) hζi).and hζh))).and
      ((hcF.eventually (h5.and ((hη.eventually hne).and hηh))).and ?_)
    filter_upwards [h1, h2, h3] with p hp1 hp2 hp3 using ⟨hp1, hp2, hp3 p.2 hp1⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hP
  have hmem : ∀ w ∈ ball w₀ ρ, ∀ x ∈ ball z₀ ρ, (w, x) ∈ ball (w₀, z₀) ρ := fun w hw x hx =>
    mem_ball.2 (max_lt (mem_ball.1 hw) (mem_ball.1 hx))
  let χ : ContDiffBump z₀ := ⟨ρ / 3, 2 * ρ / 3, by positivity, by linarith⟩
  have hχU : tsupport χ ⊆ ball z₀ ρ := by
    rw [χ.tsupport_eq]; exact closedBall_subset_ball (by change 2 * ρ / 3 < ρ; linarith)
  let S' : TopologicalSpace.Compacts ℂ := ringC z₀ (ρ / 3) (2 * ρ / 3)
  have hS'U : (S' : Set ℂ) ⊆ ball z₀ ρ := fun x hx => closedBall_subset_ball (by linarith) hx.1
  have hS'S : (S' : Set ℂ) ⊆ discC z₀ r := fun x hx =>
    ball_subset_closedBall (hball (w₀, x) (hmem _ (mem_ball_self hρ) _ (hS'U hx))).2.2.1
  have hχ0 : ∀ x ∉ (S' : Set ℂ), fderiv ℝ χ x = 0 := fun x hx => by
    by_cases h : x ∈ ball z₀ (ρ / 3)
    · have h1 : (χ : ℂ → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [isOpen_ball.mem_nhds h] with y hy
        exact χ.one_of_mem_closedBall (ball_subset_closedBall hy)
      rw [h1.fderiv_eq]; simp
    · have h1 : x ∉ tsupport χ := by rw [χ.tsupport_eq]; exact fun h2 => hx ⟨h2, h⟩
      rw [(notMem_tsupport_iff_eventuallyEq.1 h1).fderiv_eq]; simp
  -- the integrand
  let Φ : (W × ℂ) × (ℂ × ℂ) → ℂ := fun q => |(dPt ζ (q.1.1, q.2.1)).det| •
    (cauchyKer (ζ q.1 - ζ (q.1.1, q.2.1)) * (barCut (fderiv ℝ χ q.2.1) (dPt ζ (q.1.1, q.2.1)).inverse *
      η (q.1.1, q.2.2)))
  have hform : ∀ w ∈ ball w₀ ρ, ∀ z ∈ ball z₀ (ρ / 3), η (w, f w z) =
      ∫ x in (S' : Set ℂ), Φ ((w, z), (x, f w x)) := by
    intro w hw z hz
    have hz' : z ∈ ball z₀ ρ := ball_subset_ball (by linarith) hz
    have hb := fun x hx => hball (w, x) (hmem w hw x hx)
    have hd : ∀ x ∈ ball z₀ ρ, ContDiffAt ℝ 1 (fun z => ζ (w, z)) x := fun x hx =>
      ContDiffAt.comp x (g := ζ) (f := fun z => (w, z)) (((hb x hx).1.2.1).of_le (by exact_mod_cast h12))
        (contDiffAt_const.prodMk contDiffAt_id)
    have hdη : ∀ x ∈ ball z₀ ρ, ContDiffAt ℝ 1 (fun z => η (w, z)) (f w x) := fun x hx =>
      ContDiffAt.comp (f w x) (g := η) (f := fun z => (w, z)) (((hb x hx).2.1.2.1).of_le (by exact_mod_cast h12))
        (contDiffAt_const.prodMk contDiffAt_id)
    have hH : ∀ x ∈ ball z₀ ρ, ContDiffAt ℝ 1 (fun z => η (w, f w z)) x := fun x hx =>
      ContDiffAt.comp x (g := fun z => η (w, z)) (hdη x hx) (hb x hx).2.2.2.2.1
    have h1 := pompeiu_pullback (U := ball z₀ ρ) (ζ := fun z => ζ (w, z)) isOpen_ball
      (fun x hx y hy hxy => by
        have h2 := eζ.injOn (hb x hx).1.1 (hb y hy).1.1 (by rw [heζ', heζ']; exact Prod.ext rfl hxy)
        exact congrArg Prod.snd h2) hd (fun x hx => (hb x hx).1.2.2.1) (χ.contDiff (n := 1))
      χ.hasCompactSupport hχU hH (fun x hx v u hvu => by
        obtain ⟨L, hL⟩ := (hb x hx).1.2.2.1
        have h2 : v = k (w, x) u := by
          have h3 : dPt ζ (w, x) v = dPt ζ (w, x) (k (w, x) u) := by
            rw [(hb x hx).1.2.2.2]; exact hvu
          rw [← hL] at h3; exact L.injective h3
        have h4 : fderiv ℝ (fun z => η (w, f w z)) x = (dPt η (w, f w x)).comp (fderiv ℝ (f w) x) :=
          (HasFDerivAt.comp x (g := fun z => η (w, z)) ((hdη x hx).differentiableAt one_ne_zero).hasFDerivAt
            ((hb x hx).2.2.2.2.1.differentiableAt one_ne_zero).hasFDerivAt).fderiv
        rw [h4, h2]
        change dPt η (w, f w x) (fderiv ℝ (f w) x (k (w, x) u)) = _
        rw [(hb x hx).2.2.2.2.2]
        exact (hb x hx).2.1.2.2 _) hz'
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul] at h1
    rw [h1]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_ball.measurableSet hS'U fun x hx => by
      rw [hχ0 x hx.2]; simp [barCut]
  -- smoothness of the integral
  obtain ⟨T, c, hT⟩ := exists_argument (W := W) hS'S
  have hG : ContDiffAt ℝ n (fun p : W × ℂ => η (p.1, f p.1 p.2)) (w₀, z₀) := by
    refine contDiffAt_intC S' (g := fun p : W × ℂ => T (p, g p.1) + c) (Φ := Φ) ?_ (fun x => ?_) ?_
    · exact (T.contDiff.contDiffAt.comp (w₀, z₀) (contDiffAt_id.prodMk
        (ContDiffAt.comp (w₀, z₀) (g := g) hg contDiffAt_fst))).add
          contDiffAt_const
    · rw [hT]
      have hx : (x : ℂ) ∈ ball z₀ ρ := hS'U x.2
      have h0 := hball _ (hmem w₀ (mem_ball_self hρ) x hx)
      have h00 := hball _ (hmem w₀ (mem_ball_self hρ) z₀ (mem_ball_self hρ))
      have hgx : g w₀ ⟨x, hS'S x.2⟩ = f w₀ x := h0.2.2.2.1 _
      rw [hgx]
      have hnn : ((n : ℕ) : WithTop ℕ∞) ≤ ((n + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_add_right n 2
      have p1 : ContDiffAt ℝ n (fun q : (W × ℂ) × (ℂ × ℂ) => (q.1.1, q.2.1)) ((w₀, z₀), ((x : ℂ), f w₀ x)) := by
        fun_prop
      have p2 : ContDiffAt ℝ n (fun q : (W × ℂ) × (ℂ × ℂ) => (q.1.1, q.2.2)) ((w₀, z₀), ((x : ℂ), f w₀ x)) := by
        fun_prop
      have a1 := ContDiffAt.comp ((w₀, z₀), ((x : ℂ), f w₀ x)) (g := dPt ζ)
        ((contDiffAt_dPt (n := n + 1) h0.1.2.1).of_le (by exact_mod_cast Nat.le_succ n)) p1
      have a2 := ContDiffAt.comp ((w₀, z₀), ((x : ℂ), f w₀ x)) (g := ζ) (h0.1.2.1.of_le hnn) p1
      have a3 := ContDiffAt.comp ((w₀, z₀), ((x : ℂ), f w₀ x)) (g := ζ) (f := Prod.fst)
        (h00.1.2.1.of_le hnn) contDiffAt_fst
      have a4 := ContDiffAt.comp ((w₀, z₀), ((x : ℂ), f w₀ x)) (g := η) (h0.2.1.2.1.of_le hnn) p2
      have hne' : ζ (w₀, z₀) - ζ (w₀, x) ≠ 0 := fun h => by
        have h2 := eζ.injOn h00.1.1 h0.1.1 (by rw [heζ', heζ', sub_eq_zero.1 h])
        have h3 : z₀ = x := congrArg Prod.snd h2
        exact x.2.2 (by rw [← h3]; exact mem_ball_self (by positivity))
      have a5 : ContDiffAt ℝ n (fun q : (W × ℂ) × (ℂ × ℂ) => cauchyKer (ζ q.1 - ζ (q.1.1, q.2.1)))
          ((w₀, z₀), ((x : ℂ), f w₀ x)) := by
        unfold cauchyKer
        exact (contDiffAt_const.mul (a3.sub a2)).inv (mul_ne_zero
          (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) hne')
      have a6 : ContDiffAt ℝ n (fun q : (W × ℂ) × (ℂ × ℂ) => |(dPt ζ (q.1.1, q.2.1)).det|)
          ((w₀, z₀), ((x : ℂ), f w₀ x)) :=
        (contDiff_det.contDiffAt.comp _ a1).abs (det_ne_zero_of_invertible h0.1.2.2.1)
      have a7 : ContDiffAt ℝ n (fun q : (W × ℂ) × (ℂ × ℂ) => (dPt ζ (q.1.1, q.2.1)).inverse)
          ((w₀, z₀), ((x : ℂ), f w₀ x)) :=
        ContDiffAt.comp ((w₀, z₀), ((x : ℂ), f w₀ x)) (g := ContinuousLinearMap.inverse)
          (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse h0.1.2.2.1) a1
      have a8 : ContDiffAt ℝ n (fun q : (W × ℂ) × (ℂ × ℂ) => fderiv ℝ χ q.2.1)
          ((w₀, z₀), ((x : ℂ), f w₀ x)) :=
        ((χ.contDiff (n := (n + 1 : ℕ))).fderiv_right (by norm_cast)).contDiffAt.comp _ (by fun_prop)
      have a9 : ContDiffAt ℝ n (fun q : (W × ℂ) × (ℂ × ℂ) =>
          barCut (fderiv ℝ χ q.2.1) (dPt ζ (q.1.1, q.2.1)).inverse) ((w₀, z₀), ((x : ℂ), f w₀ x)) := by
        have b : ∀ v : ℂ, ContDiffAt ℝ n (fun q : (W × ℂ) × (ℂ × ℂ) =>
            ((fderiv ℝ χ q.2.1 ((dPt ζ (q.1.1, q.2.1)).inverse v) : ℝ) : ℂ))
            ((w₀, z₀), ((x : ℂ), f w₀ x)) := fun v =>
          Complex.ofRealCLM.contDiff.contDiffAt.comp _ (a8.clm_apply (a7.clm_apply contDiffAt_const))
        exact contDiffAt_const.mul ((b 1).add (contDiffAt_const.mul (b Complex.I)))
      exact a6.smul (a5.mul (a9.mul a4))
    · have h1 : ∀ᶠ p : W × ℂ in 𝓝 (w₀, z₀), p.1 ∈ ball w₀ ρ ∧ p.2 ∈ ball z₀ (ρ / 3) :=
        (prod_mem_nhds (ball_mem_nhds w₀ hρ) (ball_mem_nhds z₀ (by positivity)))
      filter_upwards [h1] with p hp Ψ hΨ
      rw [hform p.1 hp.1 p.2 hp.2]
      refine (intC_apply S' Ψ (fun x => Φ ((p.1, p.2), (x, f p.1 x))) fun x => ?_).symm
      rw [hΨ, hT]
      congr 3
      exact (hball _ (hmem p.1 hp.1 x (hS'U x.2))).2.2.2.1 _
  have hfin : ContDiffAt ℝ n (fun p : W × ℂ => (eη.symm (p.1, η (p.1, f p.1 p.2))).2) (w₀, z₀) :=
    contDiffAt_snd.comp _ (ContDiffAt.comp (w₀, z₀) (g := eη.symm)
      (f := fun p : W × ℂ => (p.1, η (p.1, f p.1 p.2)))
      (heηs.of_le (by exact_mod_cast Nat.le_add_right n 2)) (contDiffAt_fst.prodMk hG))
  refine hfin.congr_of_eventuallyEq ?_
  filter_upwards [hP] with p hp
  have h1 := eη.left_inv hp.2.1.1
  rw [heη'] at h1
  rw [h1]

end Joint

end GWMemoir.General
