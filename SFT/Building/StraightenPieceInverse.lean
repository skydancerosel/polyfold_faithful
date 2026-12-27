import SFT.Building.StraightenPieceForms

/-!
# The inverse maps of the core, and the transport of forms from the pieces to the building

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 13; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6.

* `exists_fibre_leftInverse`: a smooth family of maps of surfaces which is immersive at a point has a smooth family of local inverses, on both sides.
* **`exists_compact_inverse`**: if in addition the map for `w₀` is injective on a compact set `C`, there is one inverse family `g`, `g(w, θ(w, p)) = p` for `p ∈ C` and `w` near `w₀`, smooth near the values at the interior points of `C`.
* **`exists_formOp_symm`**: the operators for the forms over a piece, extended by `0` to the building: `B(q) η' = μ · g_q^* η'`, `g` the inverse family of the maps `θ` of the core.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev SmallDiskStructure

noncomputable section

namespace SFT

/-! ## 1. Inverse families -/

section Inverse

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {M N : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] [TopologicalSpace N] [ChartedSpace E2 N]
  [IsManifold 𝓘(ℝ, E2) ∞ N] {θ : W × M → N} {w₀ : W}

/-- **Local inverse families**, on both sides. -/
theorem exists_fibre_leftInverse {p₀ : M} (hθ : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ θ (w₀, p₀)) (hi : Immersive (fun p => θ (w₀, p)) p₀) :
    ∃ G : W × N → M, ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G (w₀, θ (w₀, p₀)) ∧ G (w₀, θ (w₀, p₀)) = p₀ ∧ (∀ᶠ z in 𝓝 (w₀, θ (w₀, p₀)), θ (z.1, G z) = z.2) ∧
      ∀ᶠ z in 𝓝 (w₀, p₀), G (z.1, θ z) = z.2 := by
  obtain ⟨T, a1, a2⟩ := hi
  obtain ⟨G, h1, h2, h3⟩ := exists_inverse_family hθ (by rw [a1.mfderiv]; exact a2)
  have c1 : Tendsto (fun q : N => (w₀, q)) (𝓝 (θ (w₀, p₀))) (𝓝 (w₀, θ (w₀, p₀))) := (Continuous.prodMk_right w₀).tendsto _
  have h4 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun q => G (w₀, q)) (θ (w₀, p₀)) := ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (f := fun q : N => (w₀, q)) _ h1 (contMDiffAt_const.prodMk contMDiffAt_id)
  have h5 : Immersive (fun q => G (w₀, q)) (θ (w₀, p₀)) := by
    refine Immersive.of_comp (χ := fun p => θ (w₀, p)) (h4.mdifferentiableAt (by simp)) ?_ ?_
    · rw [h2]; exact a1.mdifferentiableAt
    · exact immersive_id.congr ((c1.eventually h3).mono fun q hq => hq)
  obtain ⟨T', b1, b2⟩ := h5
  obtain ⟨H, k1, k2, k3⟩ := exists_inverse_family h1 (by rw [b1.mfderiv]; exact b2)
  rw [h2] at k1 k2 k3
  refine ⟨G, h1, h2, h3, ?_⟩
  have c2 : Tendsto (fun z : W × M => (z.1, H z)) (𝓝 (w₀, p₀)) (𝓝 (w₀, θ (w₀, p₀))) := by
    have h := k1.continuousAt.tendsto
    rw [k2] at h
    exact continuousAt_fst.tendsto.prodMk_nhds h
  filter_upwards [k3, c2.eventually h3] with z e1 e2
  have e3 : θ z = H z := by
    have e4 : θ (z.1, G (z.1, H z)) = H z := e2
    rwa [e1] at e4
  rw [e3]; exact e1

/-- The maps nearby are immersive too. -/
theorem eventually_immersive {p₀ : M} (hθ : ∀ᶠ y in 𝓝 (w₀, p₀), ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ θ y) (hi : Immersive (fun p => θ (w₀, p)) p₀) : ∀ᶠ y in 𝓝 (w₀, p₀), Immersive (fun p => θ (y.1, p)) y.2 := by
  obtain ⟨G, h1, -, -, h4⟩ := exists_fibre_leftInverse hθ.self_of_nhds hi
  have h5 : ∀ᶠ z in 𝓝 (w₀, θ (w₀, p₀)), ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) 1 G z := by
    have i1 : IsManifold 𝓘(ℝ, E2) 1 M := .of_le (n := ∞) (by exact_mod_cast le_top)
    have i2 : IsManifold 𝓘(ℝ, E2) 1 N := .of_le (n := ∞) (by exact_mod_cast le_top)
    exact (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (h1.of_le (by exact_mod_cast le_top))
  have c1 : Tendsto (fun y : W × M => (y.1, θ y)) (𝓝 (w₀, p₀)) (𝓝 (w₀, θ (w₀, p₀))) := continuousAt_fst.tendsto.prodMk_nhds hθ.self_of_nhds.continuousAt
  filter_upwards [hθ, c1.eventually h5, h4.eventually_nhds] with y a1 a2 a3
  have c2 : Tendsto (fun p : M => (y.1, p)) (𝓝 y.2) (𝓝 y) := (Continuous.prodMk_right y.1).tendsto _
  refine Immersive.of_comp (χ := fun q => G (y.1, q)) ?_ ?_ (immersive_id.congr ((c2.eventually a3).mono fun p hp => hp))
  · exact (ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (g := θ) (f := fun p : M => (y.1, p)) y.2 a1 (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  · exact (ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (g := G) (f := fun q : N => (y.1, q)) (θ y) a2 (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)

/-- **The inverse of a smooth family of maps on a compact set.** -/
theorem exists_compact_inverse [T2Space N] [Nonempty M] {C : Set M} (hC : IsCompact C) (hθ' : ∀ᶠ w in 𝓝 w₀, ∀ p ∈ C, ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ θ (w, p)) (hi : ∀ p ∈ C, Immersive (fun p => θ (w₀, p)) p)
    (hinj : InjOn (fun p => θ (w₀, p)) C) :
    ∃ g : W × N → M, (∀ᶠ w in 𝓝 w₀, ∀ p ∈ C, g (w, θ (w, p)) = p) ∧ ∀ p ∈ interior C, ∀ᶠ z in 𝓝 (w₀, θ (w₀, p)), ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ g z ∧ g z ∈ C ∧ θ (z.1, g z) = z.2 := by
  have hθ := hθ'.self_of_nhds
  have h1 : ∃ t ∈ 𝓝ˢ ({w₀} ×ˢ C), InjOn (fun z : W × M => (z.1, θ z)) t := by
    refine InjOn.exists_mem_nhdsSet ?_ (isCompact_singleton.prod hC) ?_ ?_
    · rintro ⟨w, p⟩ ⟨rfl, hp⟩ ⟨w', p'⟩ ⟨rfl, hp'⟩ h
      exact Prod.ext rfl (hinj hp hp' (congrArg Prod.snd h))
    · rintro ⟨w, p⟩ ⟨rfl, hp⟩; exact continuousAt_fst.prodMk (hθ p hp).continuousAt
    · rintro ⟨w, p⟩ ⟨rfl, hp⟩
      obtain ⟨G, -, -, -, h⟩ := exists_fibre_leftInverse (hθ p hp) (hi p hp)
      refine ⟨_, h, fun z hz z' hz' e => ?_⟩
      have e1 : z.1 = z'.1 := (Prod.ext_iff.1 e).1
      have e2 : θ z = θ z' := (Prod.ext_iff.1 e).2
      have hz : G (z.1, θ z) = z.2 := hz
      have hz' : G (z'.1, θ z') = z'.2 := hz'
      exact Prod.ext e1 (hz.symm.trans (by rw [e1, e2, hz']))
  obtain ⟨t, ht, h2⟩ := h1
  have h3 : ∀ᶠ w in 𝓝 w₀, ∀ p ∈ C, (w, p) ∈ t := by
    refine hC.eventually_forall_of_forall_eventually (P := fun w p => (w, p) ∈ t) fun p hp => ?_
    exact mem_nhdsSet_iff_forall.1 ht (w₀, p) ⟨rfl, hp⟩
  classical
  let g : W × N → M := fun z => if h : ∃ p ∈ C, θ (z.1, p) = z.2 then h.choose else Classical.arbitrary M
  have hg : ∀ w, (∀ p ∈ C, (w, p) ∈ t) → ∀ p ∈ C, g (w, θ (w, p)) = p := fun w hw p hp => by
    have h : ∃ p' ∈ C, θ (w, p') = θ (w, p) := ⟨p, hp, rfl⟩
    have e : g (w, θ (w, p)) = h.choose := dif_pos h
    rw [e]
    exact congrArg Prod.snd (h2 (hw _ h.choose_spec.1) (hw p hp) (Prod.ext rfl h.choose_spec.2))
  refine ⟨g, h3.mono hg, fun p hp => ?_⟩
  obtain ⟨G, k1, k2, k3, -⟩ := exists_fibre_leftInverse (hθ p (interior_subset hp)) (hi p (interior_subset hp))
  have k0 : Tendsto (fun z => (z.1, G z)) (𝓝 (w₀, θ (w₀, p))) (𝓝 (w₀, p)) := by
    have h := k1.continuousAt.tendsto
    rw [k2] at h
    exact continuousAt_fst.tendsto.prodMk_nhds h
  have k4 : ∀ᶠ z in 𝓝 (w₀, θ (w₀, p)), G z ∈ interior C := k1.continuousAt.eventually (by rw [k2]; exact isOpen_interior.mem_nhds hp)
  have k5 : ∀ᶠ z : W × N in 𝓝 (w₀, θ (w₀, p)), ∀ p ∈ C, (z.1, p) ∈ t := (continuousAt_fst (p := (w₀, θ (w₀, p)))).tendsto.eventually h3
  have k6 : ∀ᶠ y : W × M in 𝓝 (w₀, p), ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ θ y := by
    rw [nhds_prod_eq]
    exact eventually_prod_iff.2 ⟨_, hθ', _, mem_interior_iff_mem_nhds.1 hp, fun hw p' hp' => hw p' hp'⟩
  filter_upwards [k3, k4, k5.eventually_nhds, k0.eventually k6, k0.eventually (eventually_immersive k6 (hi p (interior_subset hp)))] with z a1 a2 a3 a4 a5
  have a6 : g z = G z := by
    have h := hg z.1 a3.self_of_nhds (G z) (interior_subset a2)
    rwa [a1] at h
  refine ⟨?_, a6 ▸ interior_subset a2, by rw [a6]; exact a1⟩
  -- near `z` the map `g` is the local inverse at the point `(z.1, G z)`
  obtain ⟨G', l1, l2, l3, -⟩ := exists_fibre_leftInverse (w₀ := z.1) (p₀ := G z) a4 a5
  rw [a1] at l1 l2 l3
  refine ContMDiffAt.congr_of_eventuallyEq l1 ?_
  have l4 : ∀ᶠ u in 𝓝 z, G' u ∈ C := l1.continuousAt.eventually (by change C ∈ 𝓝 (G' (z.1, z.2)); rw [l2]; exact mem_interior_iff_mem_nhds.1 a2)
  filter_upwards [l3, l4, a3] with u b1 b2 b3
  have h := hg u.1 b3 (G' u) b2
  rwa [b1] at h

end Inverse

/-! ## 2. The operators from a piece to the building -/

open BuildingDisks NodedSurface EndSystem BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {X X' : ChartData δ} {c : X.I} {c' : X'.I}
  {K : Type} [Finite K] {Z : K → NodalSurface 0} {κ : (NodedSurface.sigma Z).S → (X.Y c).S} {b : K} {o₀' : (X'.𝓕.T.F c').O}

/-- At the base point the map of the core is injective, if nothing is glued in the member `o₀'`. -/
theorem injOn_core_base (hκ : IsCut (X.Y c) Z κ) (χ : (Z b).Iso ((X'.𝓕.T.F c').surf .exponential o₀').X) {f : (X'.Y c').S → (X.Y c).S} {C : Set (X'.Y c').S} (hz : ∀ x, ((X'.𝓕.T.F c').c .exponential o₀').at' x = 0)
    (hC : ∀ p ∈ C, p ∈ (X'.𝓕.T.F c').𝒟.dom ((X'.𝓕.T.F c').c .exponential o₀')) (hf : ∀ p ∈ C, ∀ q : (Z b).S, χ.φ q = (X'.𝓕.T.F c').𝒟.proj ((X'.𝓕.T.F c').c .exponential o₀') p → f p = κ ⟨b, q⟩) : InjOn f C := by
  intro p hp p' hp' h
  obtain ⟨q, hq⟩ := χ.φ.surjective ((X'.𝓕.T.F c').𝒟.proj ((X'.𝓕.T.F c').c .exponential o₀') p)
  obtain ⟨q', hq'⟩ := χ.φ.surjective ((X'.𝓕.T.F c').𝒟.proj ((X'.𝓕.T.F c').c .exponential o₀') p')
  rw [hf p hp q hq, hf p' hp' q' hq'] at h
  have h1 : q = q' := (hκ.isEmb b).emb.injective h
  have h2 := hq.symm.trans ((congrArg χ.φ h1).trans hq')
  exact ((proj_eq_iff (hC p hp) (hC p' hp')).1 h2).resolve_right fun ⟨x, hx⟩ => hx.1 (hz x)

/-- **The inverse maps of the core**: `g(w, θ(w, p)) = p`. -/
theorem exists_core_inverse (hκ : IsCut (X.Y c) Z κ) (χ : (Z b).Iso ((X'.𝓕.T.F c').surf .exponential o₀').X) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {θ : W × (X'.Y c').S → (X.Y c).S} {w₀ : W}
    {C C₁ : Set (X'.Y c').S} (hC₁ : IsCompact C₁) (hC : C₁ ⊆ interior C) (hz : ∀ x, ((X'.𝓕.T.F c').c .exponential o₀').at' x = 0) (hCd : ∀ p ∈ C, p ∈ (X'.𝓕.T.F c').𝒟.dom ((X'.𝓕.T.F c').c .exponential o₀'))
    (hθ₀ : ∀ p ∈ C, ∀ q : (Z b).S, χ.φ q = (X'.𝓕.T.F c').𝒟.proj ((X'.𝓕.T.F c').c .exponential o₀') p → θ (w₀, p) = κ ⟨b, q⟩)
    (hθ : ∀ᶠ w in 𝓝 w₀, ∀ p ∈ C, ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ θ (w, p)) :
    ∃ g : W × (X.Y c).S → (X'.Y c').S, (∀ᶠ w in 𝓝 w₀, ∀ p ∈ C₁, g (w, θ (w, p)) = p) ∧ ∀ p ∈ interior C₁, ∀ᶠ z in 𝓝 (w₀, θ (w₀, p)), ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ g z ∧ g z ∈ C₁ ∧ θ (z.1, g z) = z.2 := by
  have hs : C₁ ⊆ C := hC.trans interior_subset
  have : Nonempty (X'.Y c').S := by
    obtain ⟨q⟩ := (Z b).connected.toNonempty
    exact ⟨(GluingRel.exists_rep (G := (X'.𝓕.T.F c').𝒟.plumb ((X'.𝓕.T.F c').c .exponential o₀')) (χ.φ (Quot.out q))).choose⟩
  exact exists_compact_inverse hC₁ (hθ.mono fun w hw p hp => hw p (hs hp)) (fun p hp => immersive_core_base hκ χ hCd hθ₀ (hC hp)) ((injOn_core_base hκ χ hz hCd hθ₀).mono hs)

/-- **The operators on forms from a piece to the building.** `g` is an inverse family of `θ` on `C₁`. The support of `μ` lies over a closed set `K₁` in the image of the interior of `C₁`, off the punctures and nodal points. For the parameters `q = (w, (v', v))` near the base point
there are operators `B(q)`, sc-smooth in `q` on both filtrations, with `(B(q) η')(z) = μ(z) η'(G_q(z)) ∘ R_q(z)`, for the maps `G_q(⟨c, z⟩) = ⟨c', g_w(z)⟩`. -/
theorem exists_formOp_symm (D : X.FormData) (D' : X'.FormData) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {θ : W × (X'.Y c').S → (X.Y c).S} {w₀ : W} {C₁ : Set (X'.Y c').S} {g : W × (X.Y c).S → (X'.Y c').S}
    (hg₀ : ∀ p ∈ C₁, g (w₀, θ (w₀, p)) = p)
    (hθ : ∀ p ∈ C₁, ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ θ (w₀, p))
    (hg : ∀ p ∈ interior C₁, ∀ᶠ z in 𝓝 (w₀, θ (w₀, p)), ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ g z ∧ g z ∈ C₁ ∧ θ (z.1, g z) = z.2)
    {K₁ : Set (X.Y c).S} (hK : IsClosed K₁) (hKC : K₁ ⊆ (fun p => θ (w₀, p)) '' interior C₁) (hK' : ∀ p ∈ C₁, θ (w₀, p) ∈ K₁ → (⟨c', p⟩ : X'.Srf.S) ∉ X'.Wt.pts ∧ (⟨c, θ (w₀, p)⟩ : X.Srf.S) ∉ X.Wt.pts)
    {μ : X.Srf.S → ℝ} (hμ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ μ) (hμK : ∀ y ∉ Sigma.mk c '' K₁, μ y = 0) (y₀ : (X.Y c).S) {T : Type*} [TopologicalSpace T] {t₀ : T} {q : T → FormPar W X' X} (hq : ContinuousAt q t₀)
    (hq₀ : q t₀ = (w₀, (X'.center.2, X.center.2))) :
    ∃ (N : Set (FormPar W X' X)) (A : FormPar W X' X → (X'.Wt.cform hJ 2 le_rfl) 0 →L[ℝ] (X.Wt.cform hJ 2 le_rfl) 0),
      IsOpen N ∧ q t₀ ∈ N ∧ ScFibMap (E := ScBanach.const (FormPar W X' X)) (F := X'.Wt.cform hJ 2 le_rfl) (F' := X.Wt.cform hJ 2 le_rfl) N A ∧
      ∀ᶠ t in 𝓝 t₀, ∀ v η', coreRel (X := X'.Srf) (X' := X.Srf) J₀ q (coreG c' c y₀ g) (coreR c' c y₀ g) μ t (evLin hJ X'.Wt 2 le_rfl 0 v) η' → evLin hJ X.Wt 2 le_rfl 0 (A (q t) v) = η' := by
  refine exists_coreOp hJ hq (K := Sigma.mk c '' K₁) ((isClosedMap_sigmaMk (σ := fun i => (X.Y i).S)) _ hK) hμK ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hKC hz
    exact (hK' p (interior_subset hp) hz).2
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hKC hz
    have hp' := interior_subset hp
    rw [hq₀]
    have h1 : ∀ᶠ z in 𝓝 (w₀, θ (w₀, p)), ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ g z := (hg p hp).mono fun _ h => h.1
    have c1 : Tendsto (fun z : (X.Y c).S => (w₀, z)) (𝓝 (θ (w₀, p))) (𝓝 (w₀, θ (w₀, p))) := (Continuous.prodMk_right w₀).tendsto _
    refine isTransport_core D' D y₀ h1 ?_ (by rw [hg₀ p hp']; exact (hK' p hp' hz).1) hμ
    refine Immersive.of_comp (χ := fun p => θ (w₀, p)) ?_ ?_ ?_
    · exact (ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (g := g) (f := fun z : (X.Y c).S => (w₀, z)) _ h1.self_of_nhds (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    · rw [hg₀ p hp']
      exact (ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (g := θ) (f := fun z : (X'.Y c').S => (w₀, z)) _ (hθ p hp') (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    · exact immersive_id.congr ((c1.eventually (hg p hp)).mono fun z hz => hz.2.2)

end SFT
