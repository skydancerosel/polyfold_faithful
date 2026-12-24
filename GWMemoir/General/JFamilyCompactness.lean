import GWMemoir.General.JFamilyCompactnessProduct
import GWMemoir.General.JFamilyPath
import GWMemoir.General.CompactnessTheorem

/-!
# Compactness for a path of compatible structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, p. 9 (the invariants do not depend on the
compatible almost complex structure `J`), Theorem 2.2 and Proposition 4.9.

Let `J_s`, `s ∈ Q'`, be structures on the closed symplectic manifold `(Q, ω)`, compatible with `ω`, which depend smoothly on
the point `s` of a closed symplectic manifold `(Q', ω')` with a compatible structure `J'`.  Let `α_n` be `J_{s_n}`-holomorphic
stable maps of arithmetic genus `g` with `m` marked points in the class `A`.  The maps `(u_n, s_n)` into `Q × Q'` are
holomorphic for the structure `J_s ⊕ J'`, which is compatible with `ω ⊕ ω'`, and their areas are `ω(A)`.  By the compactness
theorem for one structure they have a subsequence with a limit `(u, s₀)`, whose second component is constant.  The path `J_t`,
`t ∈ [0,1]`, is the case `Q' = S²`, where `t` is the height on the sphere.

## Main results

* `isCompatible_jStd`: the structure of `S²` is compatible with the area form;
* **`exists_limit_family`**: a subsequence of `α_n` converges, `s_n → s₀`, and the limit is `J_{s₀}`-holomorphic;
  **`exists_geometricConvergence_family`**: the convergence is geometric convergence;
* **`exists_tendsto_orbitTop_family`**: the classes converge in the natural topology of `Z`;
* **`CompatiblePath.exists_limit`**: the same for a path `J_t`, `0 ≤ t ≤ 1`;
* **`CompatiblePath.isCompact_holomorphicClasses`**: `{(t, [α]) | α is J_t-holomorphic of genus g and class A}` is compact in
  `[0,1] × Z`.

The hypothesis is the memoir's Theorem 2.13, which gives the good families at the limit.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ENNReal unitInterval
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir.General

/-! ## 1. The sphere as a space of parameters -/

/-- **The structure of `S²` is compatible with the area form.** -/
theorem isCompatible_jStd : IsCompatible omS2 jStd := by
  have e : ∀ (x : S2) (v : E2), incD x (jStdMap x v) = crossL (x : E3) (incD x v) := fun x v =>
    incD_retrD_of_perp x (inner_crossL_self _ _)
  have e2 : ∀ (x : S2) (v : E2), crossL (x : E3) (crossL (x : E3) (incD x v)) = -incD x v := fun x v => by
    rw [crossL_crossL, inner_incD, zero_smul, zero_sub, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow, one_smul]
  refine ⟨fun x v w => ?_, fun x v hv => ?_⟩
  · change omS2Map x (jStdMap x v) (jStdMap x w) = omS2Map x v w
    rw [omS2Map_antisymm x v w, omS2Map_apply, omS2Map_apply, e, e, e2, inner_neg_left, real_inner_comm]
  · change 0 < omS2Map x v (jStdMap x v)
    rw [omS2Map_apply, e, real_inner_self_eq_norm_sq]
    have h : crossL (x : E3) (incD x v) ≠ 0 := fun h0 => hv (by
      have h1 := e2 x v
      rw [h0, map_zero, eq_comm, neg_eq_zero] at h1
      rw [← retrD_incD x v, h1, map_zero])
    have := norm_pos_iff.2 h
    positivity

/-- The height on `S²`. -/
def sphereHeight (x : S2) : ℝ := (x : E3) 2

lemma contMDiff_sphereHeight : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ sphereHeight :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contMDiff.comp (contMDiff_coe_sphere (m := ∞) (n := 2))

lemma exists_sphereHeight {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∃ x : S2, sphereHeight x = t := by
  refine ⟨⟨!₂[Real.sqrt (1 - t ^ 2), 0, t], ?_⟩, rfl⟩
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  have h2 : 0 ≤ 1 - t ^ 2 := by nlinarith
  simp only [Real.norm_eq_abs, sq_abs]
  change Real.sqrt (1 - t ^ 2) ^ 2 + 0 ^ 2 + t ^ 2 = 1
  rw [Real.sq_sqrt h2]; ring

/-! ## 2. Points off a finite set -/

private lemma dense_compl_nodalPts {m : ℕ} (X : NodalSurface m) : Dense (nodalPts X)ᶜ := by
  have h : ∀ p : X.S, (𝓝[≠] p).NeBot := fun p => by
    set e := chartAt E2 p
    have hp := mem_chart_source E2 p
    have h1 : Tendsto e.symm (𝓝[≠] (e p)) (𝓝[≠] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 := (e.continuousAt_symm (e.map_source hp)).tendsto
        rw [e.left_inv hp] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds (e.map_source hp))] with y hy ht h3
        have h4 : e.symm y = p := h3
        exact hy (by rw [mem_singleton_iff, ← h4, e.right_inv ht])
    have : (𝓝[≠] (e p)).NeBot := Module.punctured_nhds_neBot ℝ E2 (e p)
    exact h1.neBot
  have h3 := (dense_univ (X := X.S)).sdiff_finite (finite_nodalPts X)
  rwa [← compl_eq_univ_sdiff] at h3

/-! ## 3. The limit of a sequence -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [CompactSpace Q] [T2Space Q]
  {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E' Q'] [IsManifold 𝓘(ℝ, E') ∞ Q'] [CompactSpace Q'] [T2Space Q']
  {J : Q' → AlmostComplexStructure E Q} {J' : AlmostComplexStructure E' Q'}
  {om : SymplecticForm E Q} {om' : SymplecticForm E' Q'} {m : ℕ}

/-- **The limit of holomorphic stable maps for varying structures.**  Let `α_n` be `J_{s_n}`-holomorphic stable maps of
arithmetic genus `g` and class `A`.  For a subsequence, `s_n → s₀`, and there is a `J_{s₀}`-holomorphic stable map `α` such that
the domains of the `α_n` are glued from the domain of `α` and the maps `(u_n, s_n)` converge to `(u, s₀)` off the nodal points,
without loss of energy in the necks. -/
theorem exists_limit_family (hJ : SmoothStructures E' J) (hc : ∀ s, IsCompatible om (J s)) (hc' : IsCompatible om' J')
    {δ : ℝ} {h0 : 0 < δ} {h1 : δ < 2 * Real.pi} {g : ℤ} {A : Module.Dual ℝ (DeRhamH2 E Q)} {s : ℕ → Q'}
    {αs : ℕ → StableMap om m 3 δ} (hα : ∀ n, IsJHolMap (J (s n)) (αs n).dom (αs n).u) (hA : ∀ n, HasInvariants h0 h1 g A (αs n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (s₀ : Q') (α : StableMap om m 3 δ) (P : GluedPresentation α.dom fun n => (αs (φ n)).dom),
      Tendsto (fun n => s (φ n)) atTop (𝓝 s₀) ∧ IsJHolMap (J s₀) α.dom α.u ∧
        P.ConvTo (om.prod om') (productJ hJ J') (fun n y => ProductTarget.mk ((αs (φ n)).u y) (s (φ n)))
          fun y => ProductTarget.mk (α.u y) s₀ := by
  have hT : ∀ s, IsTame om (J s) := fun s => (hc s).isTame
  have hĴ := isCompatible_productJ hJ hc hc'
  obtain ⟨N, hN⟩ := exists_type_bound_family (m := m) (om := om) h0 h1 g A hJ hT hc'.isTame
  obtain ⟨φ₁, hφ₁, ⟨D₁⟩⟩ := domainCompactness m N (fun n => (αs n).dom) (fun n => (hN _ _ (hα n) (hA n)).1)
    (fun n => (hN _ _ (hα n) (hA n)).2.1) fun n => (hN _ _ (hα n) (hA n)).2.2
  have hU := isHolSeq_prodMk (om' := om') hJ hT hc'.isTame hα hA
  obtain ⟨φ₂, hφ₂, D₂, V₂, hV₂⟩ := D₁.exists_bubbleLimit hĴ (hU.comp φ₁)
  obtain ⟨φ₃, hφ₃, D, V, hV, hst⟩ := contractsConstantComponents hĴ D₂ V₂ ((hU.comp φ₁).comp φ₂) (fun n x hx => by
    obtain ⟨y, hy, hne⟩ := StableMap.exists_ne_of_unstable (αs (φ₁ (φ₂ n))) hx
    exact ⟨y, hy, fun h => hne (congrArg ProductTarget.fst h)⟩) hV₂
  set φ : ℕ → ℕ := fun n => φ₁ (φ₂ (φ₃ n)) with hφd
  have hφ : StrictMono φ := hφ₁.comp (hφ₂.comp hφ₃)
  have hUφ := ((hU.comp φ₁).comp φ₂).comp φ₃
  -- the second component of the limit
  have hlim : ∀ p, p ∉ nodalPts D.X → Tendsto (fun n => s (φ n)) atTop (𝓝 (ProductTarget.snd (V p))) := fun p hp => by
    have h2 := (hV.conv p hp).tendsto.comp (tendsto_id.prodMk (tendsto_const_nhds (x := p) (f := (atTop : Filter ℕ))))
    exact (ProductTarget.continuous_snd.tendsto _).comp h2
  have hd := dense_compl_nodalPts D.X
  have hne : Nonempty D.X.S := by
    obtain ⟨q⟩ := D.X.connected.toNonempty
    induction q using Quot.ind with | _ x => exact ⟨x⟩
  obtain ⟨p₀, hp₀⟩ := hd.nonempty
  set s₀ := ProductTarget.snd (V p₀) with hs₀
  have hs : ∀ y, ProductTarget.snd (V y) = s₀ := congrFun (Continuous.ext_on hd
    (ProductTarget.continuous_snd.comp hV.hol.contMDiff.continuous) continuous_const fun p hp =>
      tendsto_nhds_unique (hlim p hp) (hlim p₀ hp₀))
  have hVe : (fun y => ProductTarget.mk (ProductTarget.fst (V y)) s₀) = V := funext fun y => by
    rw [← hs y, ProductTarget.mk_fst_snd]
  -- the limit
  have hhol : IsJHolMap (J s₀) D.X fun y => ProductTarget.fst (V y) := hV.hol.of_prod hJ hs
  let α : StableMap om m 3 δ := StableMap.ofMapClass D.X le_rfl h0.le (MapClass.of_contMDiff hhol.contMDiff le_rfl h0.le h1)
    (fun a b hab => by
      have h2 := mem_nodalPts_of_mem_nodes hab
      have h3 := hV.matching hĴ hUφ ⟨a, h2.1⟩
      rw [← (mem_nodes_iff (x := ⟨a, h2.1⟩) (y := ⟨b, h2.2⟩)).1 hab] at h3
      exact congrArg ProductTarget.fst h3)
    (hhol.area_nonneg (hT s₀)) fun x hx => hhol.area_pos (hT s₀) (by
      obtain ⟨y, hy, hne⟩ := hst x hx
      refine ⟨y, hy, fun h => hne ?_⟩
      rw [← ProductTarget.mk_fst_snd (V y), ← ProductTarget.mk_fst_snd (V x), h, hs, hs])
  refine ⟨φ, hφ, s₀, α, D.presentation, hlim p₀ hp₀, hhol, ?_⟩
  change D.presentation.ConvTo _ _ _ fun y => ProductTarget.mk (ProductTarget.fst (V y)) s₀
  rw [hVe]
  refine ⟨hV.conv, fun x => ?_⟩
  have h3 : ∀ n, (D.presentation.c n).at' x = parAt x.1 (D.c n) := fun n => (parAt_of_eq x.1 _ rfl).symm
  simp only [h3]
  exact hV.neck x

/-- A presentation in which the maps converge without loss of energy is a geometric convergence. -/
def GluedPresentation.ConvTo.toGeometric {δ : ℝ} {J₀ : AlmostComplexStructure E Q} {αs : ℕ → StableMap om m 3 δ}
    {α : StableMap om m 3 δ} {P : GluedPresentation α.dom fun n => (αs n).dom} (h : P.ConvTo om J₀ (fun n => (αs n).u) α.u) :
    GeometricConvergence J₀ αs α where
  𝒟 := P.𝒟
  c := P.c
  k := P.k
  agrees := P.agrees
  iso := P.iso
  c_lim := P.c_lim
  k_lim := P.k_lim
  conv := h.conv
  neck x := by
    have h1 : ∀ n, parAt x.1 (P.c n) = (P.c n).at' x := fun n => parAt_of_eq x.1 _ rfl
    simp only [h1]
    exact h.neck x

/-- **Gromov compactness for varying structures**: a subsequence of `J_{s_n}`-holomorphic stable maps of arithmetic genus `g`
and class `A` converges geometrically to a `J_{s₀}`-holomorphic stable map, `s₀ = lim s_n`. -/
theorem exists_geometricConvergence_family (hJ : SmoothStructures E' J) (hc : ∀ s, IsCompatible om (J s))
    (hc' : IsCompatible om' J') {δ : ℝ} {h0 : 0 < δ} {h1 : δ < 2 * Real.pi} {g : ℤ} {A : Module.Dual ℝ (DeRhamH2 E Q)}
    {s : ℕ → Q'} {αs : ℕ → StableMap om m 3 δ} (hα : ∀ n, IsJHolMap (J (s n)) (αs n).dom (αs n).u)
    (hA : ∀ n, HasInvariants h0 h1 g A (αs n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (s₀ : Q') (α : StableMap om m 3 δ), Tendsto (fun n => s (φ n)) atTop (𝓝 s₀) ∧
      IsJHolMap (J s₀) α.dom α.u ∧ Nonempty (GeometricConvergence (J s₀) (fun n => αs (φ n)) α) := by
  obtain ⟨φ, hφ, s₀, α, P, h2, h3, h4⟩ := exists_limit_family hJ hc hc' hα hA
  have hT : ∀ s, IsTame om (J s) := fun s => (hc s).isTame
  have h5 := h4.fst hT hc'.isTame s₀ ((isHolSeq_prodMk (om' := om') hJ hT hc'.isTame hα hA).comp φ)
  exact ⟨φ, hφ, s₀, α, h2, h3, ⟨h5.toGeometric⟩⟩

/-! ## 4. Convergence in `Z` and compactness -/

variable {δ : ℕ → ℝ}

/-- **Convergence in `Z` for varying structures**: for a subsequence of `J_{s_n}`-holomorphic stable maps of arithmetic genus
`g` and class `A`, `s_n → s₀` and the classes converge in the natural topology of `Z` to the class of a `J_{s₀}`-holomorphic
stable map of genus `g` and class `A`. -/
theorem exists_tendsto_orbitTop_family (hJ : SmoothStructures E' J) (hc : ∀ s, IsCompatible om (J s))
    (hc' : IsCompatible om' J') {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} (h213 : Theorem_2_13 Unit .exponential)
    (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) {CS : CSPred (goodUniformizers om m δ)}
    (D : PolyfoldData (goodUniformizers om m δ) CS) {g : ℤ} {A : Module.Dual ℝ (DeRhamH2 E Q)}
    {s : ℕ → Q'} {αs : ℕ → StableMap om m 3 (δ 0)} (hα : ∀ n, IsJHolMap (J (s n)) (αs n).dom (αs n).u)
    (hA : ∀ n, HasInvariants h0 h1 g A (αs n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (s₀ : Q') (α : StableMap om m 3 (δ 0)), Tendsto (fun n => s (φ n)) atTop (𝓝 s₀) ∧
      IsJHolMap (J s₀) α.dom α.u ∧ HasInvariants h0 h1 g A α ∧
      Tendsto (fun n => stableClass (αs (φ n))) atTop (@nhds _ (orbitTop D.compatible D.cover) (stableClass α)) := by
  obtain ⟨φ, hφ, s₀, α, P, h2, h3, h4⟩ := exists_limit_family hJ hc hc' hα hA
  have hT : ∀ s, IsTame om (J s) := fun s => (hc s).isTame
  have hU := (isHolSeq_prodMk (om' := om') hJ hT hc'.isTame hα hA).comp φ
  obtain ⟨D₀⟩ := exists_goodData (prop_2_7 Unit) h213 α h3.contMDiff h0 hmono hlt
  obtain ⟨U', a1, a2, a3, a4, hR⟩ := D₀.exists_restrict_zero_isWithinExpRadius
  obtain ⟨ψ, hψ, C, hC⟩ := exists_familyConvergence_of_lift (J := J s₀) changesPresentations hU P h4 (π := ProductTarget.fst)
    (@fun Y P' W hW hP' => hP'.fst hT hc'.isTame s₀ hW) (fun _ _ => rfl) (D₀.restrict U' a1 a2 a3 a4)
  have hsm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, WithLp 2 (E × E')) ∞ fun y => ProductTarget.mk (α.u y) s₀ := fun y =>
    ProductTarget.contMDiffAt_mk (h3.contMDiff y) contMDiffAt_const
  have he : C.Estimates := fun x => by
    have hN := hC.neckMaps (hU.comp ψ) hsm x
    exact (hN.estimates (isCompatible_productJ hJ hc hc')).fst (s := s₀) (fun _ _ => rfl) fun z hz =>
      (ProductTarget.contMDiff_fst _).comp z (hN.smooth z hz)
  have h5 := C.tendsto_orbitTop_of_estimates hR he D.cover D.compatible
  refine ⟨fun n => φ (ψ n), hφ.comp hψ, s₀, α, h2.comp hψ.tendsto_atTop, h3, ?_, h5⟩
  let _inst := orbitTop D.compatible D.cover
  have hcl := (isClopen_typeClasses_family D.cover D.compatible h0 h1 g A).1
  exact mem_typeClasses.1 (hcl.mem_of_tendsto h5 (Eventually.of_forall fun n => mem_typeClasses.2 (hA _)))

/-- **Compactness for the path `J_t`**: the limit of `J_{t_n}`-holomorphic stable maps, `t_n ∈ [0,1]`. -/
theorem CompatiblePath.exists_limit (𝒥 : CompatiblePath om) {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi}
    (h213 : Theorem_2_13 Unit .exponential) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    {CS : CSPred (goodUniformizers om m δ)} (D : PolyfoldData (goodUniformizers om m δ) CS) {g : ℤ}
    {A : Module.Dual ℝ (DeRhamH2 E Q)} {t : ℕ → I} {αs : ℕ → StableMap om m 3 (δ 0)}
    (hα : ∀ n, IsJHolMap (𝒥.J (t n)) (αs n).dom (αs n).u) (hA : ∀ n, HasInvariants h0 h1 g A (αs n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (t₀ : I) (α : StableMap om m 3 (δ 0)), Tendsto (fun n => t (φ n)) atTop (𝓝 t₀) ∧
      IsJHolMap (𝒥.J t₀) α.dom α.u ∧ HasInvariants h0 h1 g A α ∧
      Tendsto (fun n => stableClass (αs (φ n))) atTop (@nhds _ (orbitTop D.compatible D.cover) (stableClass α)) := by
  have hJ : SmoothStructures E2 fun x : S2 => 𝒥.J (sphereHeight x) := fun p₀ =>
    ContMDiffAt.comp (g := fun p : ℝ × Q => inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id (𝒥.J p.1).J p₀.2 p.2)
      (f := fun p : S2 × Q => (sphereHeight p.1, p.2)) p₀ (𝒥.smooth (sphereHeight p₀.1, p₀.2))
      ((ContMDiffAt.comp p₀ (contMDiff_sphereHeight p₀.1) contMDiffAt_fst).prodMk contMDiffAt_snd)
  choose s hs using fun n => exists_sphereHeight (t n).2.1 (t n).2.2
  obtain ⟨φ, hφ, s₀, α, a1, a2, a3, a4⟩ := exists_tendsto_orbitTop_family (J' := jStd) (om' := omS2) hJ
    (fun x => 𝒥.compatible _) isCompatible_jStd h213 hmono hlt D (s := s) (αs := αs) (fun n => by rw [hs]; exact hα n) hA
  have h2 : Tendsto (fun n => (t (φ n) : ℝ)) atTop (𝓝 (sphereHeight s₀)) := by
    simp only [← hs]
    exact (contMDiff_sphereHeight.continuous.tendsto s₀).comp a1
  have h3 : sphereHeight s₀ ∈ I := isClosed_Icc.mem_of_tendsto h2 (Eventually.of_forall fun n => (t (φ n)).2)
  exact ⟨φ, hφ, ⟨sphereHeight s₀, h3⟩, α, tendsto_subtype_rng.2 h2, a2, a3, a4⟩

/-- **The solution set for a path of compatible structures is compact.**  For structures `J_t`, `0 ≤ t ≤ 1`, compatible with `ω`
and smooth in `t`, the pairs `(t, [α])`, where `α` is a `J_t`-holomorphic stable map of arithmetic genus `g` and class `A`, form
a compact subset of `[0,1] × Z`. -/
theorem CompatiblePath.isCompact_holomorphicClasses (𝒥 : CompatiblePath om) {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi}
    (h213 : Theorem_2_13 Unit .exponential) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    {CS : CSPred (goodUniformizers om m δ)} (D : PolyfoldData (goodUniformizers om m δ) CS) (g : ℤ)
    (A : Module.Dual ℝ (DeRhamH2 E Q)) :
    letI := orbitTop D.compatible D.cover
    IsCompact {p : I × (stableMaps om m δ).OrbitSpace | ∃ a, (stableMaps om m δ).π a = p.2 ∧ HasInvariants h0 h1 g A a.1 ∧
      IsJHolMap (𝒥.J p.1) a.1.dom a.1.u} := by
  let _inst := orbitTop D.compatible D.cover
  have hm : TopologicalSpace.MetrizableSpace (stableMaps om m δ).OrbitSpace := D.metrizable
  let _ := TopologicalSpace.metrizableSpaceMetric (stableMaps om m δ).OrbitSpace
  refine isCompact_iff_isSeqCompact.2 fun z hz => ?_
  choose a haz ha hol using hz
  obtain ⟨φ, hφ, t₀, α, b1, b2, b3, b4⟩ := 𝒥.exists_limit h213 hmono hlt D (t := fun n => (z n).1) (αs := fun n => (a n).1) hol ha
  have e : ∀ n, stableClass (a (φ n)).1 = (z (φ n)).2 := fun n => by
    rw [← haz]; exact stableClass_eq ⟨StableMap.Iso.refl _⟩ _
  simp only [e] at b4
  exact ⟨(t₀, stableClass α), ⟨(α, none), rfl, b3, b2⟩, φ, hφ, b1.prodMk_nhds b4⟩

end GWMemoir.General
