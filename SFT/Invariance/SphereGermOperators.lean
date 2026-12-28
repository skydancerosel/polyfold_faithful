import SFT.Perturbation.ProductPosition

/-!
# The operators at a point and at its parts along a germ

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §15.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 14.

Let `𝔤` be a germ of variations of a point `x` and of its parts `x_b`, and let `Λ` be carried by the `Λ_b` along `𝔤`.

* **`PartGerm.exists_operators_values`**: for every operator `L` of `T(f, Λ)(x)` there are operators `L_b` of `T(f, Λ_b)(x_b)` such that for every variation `v` the restriction of `L(Dg(0) v)` to the part `b` is `L_b(Dg_b(0) v)`.
* **`PartGerm.isReducedOntoAtPt_of_sub_mem`**: a criterion for general position in which only those tangent vectors of the parts occur whose image lies in a given set.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff NNRat

noncomputable section

universe u

namespace Polyfold

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15

variable {A : SEP.{u}}

namespace PartGerm

variable {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach}

/-- **The operators along a germ.** For every operator `L` of `T(f, Λ)(x)` there are operators `L_b` of `T(f, Λ_b)(x_b)` with the following property. For every `v` there is a tangent vector `α` at `x` with the coordinates `Dg(0) v`; it is reduced, the restriction of `L α` to the part `b` is `L_b τ`, where `τ` has the coordinates `Dg_b(0) v`, and the values of `L α` under `n_y` are `D(n_y ∘ f ∘ g)(0) v`. -/
theorem exists_operators_values (𝔤 : PartGerm A f x xb G) (hf : A.E.IsScFredholmSectionFunctor f) {Λ : A.W → ℚ≥0} {Λb : B → A.W → ℚ≥0} (hsupp : 𝔤.Supports Λ Λb) (hΛb : ∀ b, Nonempty (LocalLinData A (Λb b) (xb b))) :
    ∀ L ∈ (linearization f Λ x).support, ∃ Lb : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}, (∀ b, Lb b ∈ (linearization f (Λb b) (xb b)).support) ∧ ∀ v : 𝔤.V 0, ∃ α : A.X.PObj.tangentFiber x,
      fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v ∧
      (∀ (φ : MChart A.Obj) (hφ : A.X.PObj.IsChart φ) (hx : A.X.PObj.levelVal 1 x ∈ φ.source) (m : ℕ) (W : ScBanach) (T : ScIso φ.model.E ((ScBanach.const (Fin m → ℝ)).prod W)), φ.model.C = T 0 ⁻¹' quadrant m W 0 → α ∈ reducedTangentFiber hφ hx T) ∧
      (∀ (b : B) (τ : A.X.PObj.tangentFiber (xb b)), fiberCoord (𝔤.cb b).isChart (𝔤.memb b) τ = scDeriv 𝔤.U (𝔤.gb b) 0 v → 𝔤.n b 0 (𝔤.c.fiberLin 𝔤.mem (L α)) = (𝔤.cb b).fiberLin (𝔤.memb b) (Lb b τ)) ∧
      ∀ y, 𝔤.nY y 0 (𝔤.c.fiberLin 𝔤.mem (L α)) = 𝔤.dY f y v := by
  classical
  intro L hL
  have hfs : A.B.IsScSmoothSection f := hf.1.1
  have hsecf : IsSection A.P f := hfs.1
  by_cases hd : Nonempty (LocalLinData A Λ x)
  swap
  · rw [linearization, dif_neg hd] at hL
    simp at hL
  obtain ⟨d⟩ := hd
  -- the branch of `L`
  have hxO : A.X.PObj.levelVal 1 x ∈ d.O := d.sub d.mem
  set s : Fin d.k → A.Obj → A.W := fun i => extendZero d.O (d.s i) with hsdef
  have hs : ∀ i, IsSection A.P (s i) := fun i => isSection_extendZero d.O _
  have hrep : IsLocalRepOn A Λ d.O s d.σ := d.rep.extendZero
  set c' := 𝔤.c.restrictInter d.isOpen with hc'def
  have hc' : A.B.IsChart c' := 𝔤.isChart.restrict _ _
  have hsub : c'.φ.source ⊆ d.O := 𝔤.c.restrictInter_source_subset d.isOpen
  have hx' : A.X.PObj.levelVal 1 x ∈ c'.φ.source := ⟨𝔤.mem, hxO⟩
  let d' : LocalLinData A Λ x := ⟨d.O, d.isOpen, d.k, s, d.σ, hrep, c', hc', hsub, hx'⟩
  rw [linearization_eq hf d'] at hL
  obtain ⟨i, hi, rfl⟩ := (mem_support_linSumIntr_iff hsecf hrep.1 (fun j => (hrep.2.1 j).1) hsub hx' L).1 hL
  -- the smaller domain
  obtain ⟨U', hU's, hU'o, h0'⟩ := mem_nhds_iff.1 ((eventually_mem_restrictInter d.isOpen 𝔤.isOpen 𝔤.zero_mem 𝔤.mem hxO 𝔤.smooth_g 𝔤.maps_g 𝔤.g_zero).and ((show ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), _ from hsupp).and (𝔤.isOpen.mem_nhds 𝔤.zero_mem)))
  have hU'U : U' ⊆ 𝔤.U := fun u hu => (hU's hu).2.2
  have hUd := (relOpen_univ hU'o).isScDomain
  have hg' : IsScSmooth U' 𝔤.g := (IsScSmooth.of_subset hUd hU'U 𝔤.smooth_g)
  have hgO' : MapsTo 𝔤.g U' c'.φ.model.O := fun u hu => (hU's hu).1
  set h : 𝔤.V 0 → 𝔤.c.F 0 := fun u => c'.principal f (𝔤.g u) - c'.principal (s i) (𝔤.g u) with hhdef
  have hh : IsScSmooth U' h := isScSmooth_along hU'o hfs (hrep.2.1 i) hc' hsub hg' hgO'
  have hh0 : h 0 = 0 := by
    have h1 : c'.principal f (c'.φ (A.X.PObj.levelVal 1 x)) = c'.principal (s i) (c'.φ (A.X.PObj.levelVal 1 x)) := by
      rw [principal_eq_fiberLin hx' (hsecf _), principal_eq_fiberLin hx' (hs i _)]
      exact congrArg _ (Subtype.ext hi.symm)
    rw [hhdef]
    simp only [𝔤.g_zero]
    exact sub_eq_zero.2 h1
  -- the branch over the germ has positive weight
  have hpos : ∀ u ∈ U', A.P (s i (𝔤.c.φ.symm (𝔤.g u))) = 𝔤.c.φ.symm (𝔤.g u) ∧ 0 < Λ (s i (𝔤.c.φ.symm (𝔤.g u))) := fun u hu => by
    have hy : 𝔤.c.φ.symm (𝔤.g u) ∈ d.O := hsub (c'.φ.symm_mapsTo (hgO' hu))
    have h1 : s i (𝔤.c.φ.symm (𝔤.g u)) ∈ suppAt Λ (𝔤.c.φ.symm (𝔤.g u)) := by rw [hrep.suppAt_eq hy]; exact ⟨i, rfl⟩
    exact h1
  have hnsm : ∀ b, IsScSmooth (E := 𝔤.V.prod 𝔤.c.F) (F := (𝔤.cb b).F) (U' ×ˢ (univ : Set (𝔤.c.F 0))) (fun p => 𝔤.n b p.1 p.2) := fun b =>
    IsScSmooth.of_subset ((relOpen_univ hU'o).prod_univ _).isScDomain (prod_mono hU'U subset_rfl) (𝔤.smooth_n b)
  have hnYsm : ∀ y, IsScSmooth (E := 𝔤.V.prod 𝔤.c.F) (F := G y) (U' ×ˢ (univ : Set (𝔤.c.F 0))) (fun p => 𝔤.nY y p.1 p.2) := fun y =>
    IsScSmooth.of_subset ((relOpen_univ hU'o).prod_univ _).isScDomain (prod_mono hU'U subset_rfl) (𝔤.smooth_nY y)
  -- the operators of the parts
  have hLb : ∀ b, ∃ Lb ∈ (linearization f (Λb b) (xb b)).support, ∀ v, ∃ α : A.X.PObj.tangentFiber (xb b), fiberCoord (𝔤.cb b).isChart (𝔤.memb b) α = scDeriv U' (𝔤.gb b) 0 v ∧
      scDeriv (E := 𝔤.V) (F := (𝔤.cb b).F) U' (fun u => 𝔤.n b u (h u)) 0 v = (𝔤.cb b).fiberLin (𝔤.memb b) (Lb α) := fun b => by
    obtain ⟨db⟩ := hΛb b
    refine exists_operator_along hf db hU'o h0' (𝔤.isChartb b) (𝔤.memb b) (IsScSmooth.of_subset hUd hU'U (𝔤.smooth_gb b)) ((𝔤.maps_gb b).mono_left hU'U) (𝔤.gb_zero b) (isScSmooth_linear_comp hU'o (hnsm b) hh) (by simp only [hh0, map_zero]) ?_
    filter_upwards [hU'o.mem_nhds h0'] with u hu
    obtain ⟨w', hw', hp', he⟩ := ((hU's hu).2.1 _ (hpos u hu).1 (hpos u hu).2).1 b
    refine ⟨w', hw', hp', ?_⟩
    rw [he, ← 𝔤.n_f b u (hU'U hu), ← map_sub]
    rfl
  choose Lb hLb hLbv using hLb
  refine ⟨Lb, hLb, fun v => ?_⟩
  obtain ⟨α, hα, hαL⟩ := scDeriv_along (c := c') (x := x) hU'o h0' hfs (hrep.2.1 i) hc' hsub hx' hi.symm hg' hgO' 𝔤.g_zero v
  have hα1 : fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v :=
    (fiberCoord_restrictInter d.isOpen 𝔤.mem hx' α).symm.trans (hα.trans (congrArg (fun L : 𝔤.V 0 →L[ℝ] 𝔤.c.φ.model.E 0 => L v) (scDeriv_shrink hU'o hU'U h0' 𝔤.smooth_g.isSc1)))
  have hαr : ∀ (φ : MChart A.Obj) (hφ : A.X.PObj.IsChart φ) (hx : A.X.PObj.levelVal 1 x ∈ φ.source) (m : ℕ) (W : ScBanach) (T : ScIso φ.model.E ((ScBanach.const (Fin m → ℝ)).prod W)), φ.model.C = T 0 ⁻¹' quadrant m W 0 → α ∈ reducedTangentFiber hφ hx T := by
    intro φ hφ hxφ m W T hT
    obtain ⟨n, Wq, Tq, hTq⟩ := 𝔤.c.φ.model.isPartialQuadrant
    rw [reducedTangentFiber_eq (hφ := hφ) (hx := hxφ) (T := T) (hψ := 𝔤.c.isChart) (hx' := 𝔤.mem) (T' := Tq) hT hTq, reducedTangentFiber, Submodule.mem_comap, hα1]
    exact 𝔤.reduced v n Wq Tq hTq
  set La := toIntr c' hx' (subDeriv c' f (s i) (levelLift c'.φ 1 (A.X.PObj.levelVal 1 x))) α with hLa
  have hαL' : scDeriv U' h 0 v = 𝔤.c.fiberLin 𝔤.mem La := hαL
  refine ⟨α, hα1, hαr, fun b τ hτ => ?_, fun y => ?_⟩
  · obtain ⟨β, hβ, hβL⟩ := hLbv b v
    have hβτ : β = τ := by
      rw [scDeriv_shrink hU'o hU'U h0' (𝔤.smooth_gb b).isSc1, ← hτ, fiberCoord_eq_coe, fiberCoord_eq_coe] at hβ
      exact (tangentFiberEquiv (𝔤.cb b).isChart (𝔤.memb b)).injective (Subtype.ext hβ)
    rw [(scDeriv_linear_comp hU'o h0' (hnsm b) hh hh0).2 v, hβτ, hαL'] at hβL
    exact hβL
  · have h1 := (scDeriv_linear_comp hU'o h0' (hnYsm y) hh hh0).2 v
    have hfg : IsScSmooth 𝔤.U (fun u => 𝔤.c.principal f (𝔤.g u)) := by
      refine (IsScSmooth.comp (relOpen_univ 𝔤.isOpen).isScDomain 𝔤.c.relOpen.isScDomain (isScSmooth_principal_comp_r hfs 𝔤.isChart) 𝔤.smooth_g fun u hu => mem_U_of_mem_O 𝔤.c.isRetraction (𝔤.c.r_image ▸ 𝔤.maps_g hu)).congr
        (relOpen_univ 𝔤.isOpen).isScDomain fun u hu => ?_
      exact congrArg (𝔤.c.principal f) (StrongRetr.r_eq_self 𝔤.c.isRetraction (𝔤.c.r_image ▸ 𝔤.maps_g hu))
    have hsm := isScSmooth_linear_comp 𝔤.isOpen (𝔤.smooth_nY y) hfg
    have h2 : scDeriv (E := 𝔤.V) (F := G y) U' (fun u => 𝔤.nY y u (h u)) 0 = scDeriv (E := 𝔤.V) (F := G y) U' (fun u => 𝔤.nY y u (𝔤.c.principal f (𝔤.g u))) 0 := by
      refine scDeriv_congr hUd (IsScSmooth.of_subset hUd hU'U hsm).isSc1 (fun u hu => ?_) (by rw [ScBanach.mem_lvlSet, map_zero]; exact h0')
      have h3 := ((hU's hu).2.1 _ (hpos u hu).1 (hpos u hu).2).2 y
      change 𝔤.nY y u (𝔤.c.principal f (𝔤.g u)) = 𝔤.nY y u (𝔤.c.principal f (𝔤.g u) - (𝔤.c (s i (𝔤.c.φ.symm (𝔤.g u)))).2)
      rw [map_sub, h3, sub_zero]
    rw [h2, scDeriv_shrink hU'o hU'U h0' hsm.isSc1, hαL'] at h1
    exact h1.symm

/-- **A criterion for general position.** `S` is a subspace of the vectors over `x` such that every operator at `x` is onto modulo `S` on the reduced tangent space, and such that the `n_b(0)` are injective on the vectors which have the same values under the `n_y` as the vectors in `S`. For every operators `L_b` at the parts and every `w ∈ S` there is a variation `v` whose tangent vectors `τ_b` at the parts satisfy
`L_b τ_b = n_b(0) w`, and along which `n_y ∘ f ∘ g` has the derivative `n_y(0) w`. Then all operators at `x` are onto on the reduced tangent space. -/
theorem isReducedOntoAtPt_of_sub_mem (𝔤 : PartGerm A f x xb G) (hf : A.E.IsScFredholmSectionFunctor f) {Λ : A.W → ℚ≥0} {Λb : B → A.W → ℚ≥0} (hsupp : 𝔤.Supports Λ Λb) (hΛb : ∀ b, Nonempty (LocalLinData A (Λb b) (xb b)))
    (S : Set (A.P ⁻¹' {A.X.PObj.levelVal 1 x}))
    (hS : ∀ L ∈ (linearization f Λ x).support, ∀ (φ : MChart A.Obj) (hφ : A.X.PObj.IsChart φ) (hx : A.X.PObj.levelVal 1 x ∈ φ.source) (m : ℕ) (W : ScBanach) (T : ScIso φ.model.E ((ScBanach.const (Fin m → ℝ)).prod W)), φ.model.C = T 0 ⁻¹' quadrant m W 0 →
      ∀ w, ∃ α ∈ reducedTangentFiber hφ hx T, w - L α ∈ S)
    (honto : ∀ Lb : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}, (∀ b, Lb b ∈ (linearization f (Λb b) (xb b)).support) → ∀ w ∈ S, ∃ (v : 𝔤.V 0) (τ : ∀ b, A.X.PObj.tangentFiber (xb b)),
      (∀ b, fiberCoord (𝔤.cb b).isChart (𝔤.memb b) (τ b) = scDeriv 𝔤.U (𝔤.gb b) 0 v ∧ (𝔤.cb b).fiberLin (𝔤.memb b) (Lb b (τ b)) = 𝔤.n b 0 (𝔤.c.fiberLin 𝔤.mem w)) ∧ ∀ y, 𝔤.dY f y v = 𝔤.nY y 0 (𝔤.c.fiberLin 𝔤.mem w)) :
    IsReducedOntoAtPt f Λ x := by
  intro L hL φ hφ hxφ m W T hT w
  obtain ⟨Lb, hLb, h1⟩ := 𝔤.exists_operators_values hf hsupp hΛb L hL
  obtain ⟨α, hα, hαS⟩ := hS L hL φ hφ hxφ m W T hT w
  obtain ⟨v, τ, hτ, hvY⟩ := honto Lb hLb _ hαS
  obtain ⟨β, -, hβ, hb, hy⟩ := h1 v
  refine ⟨⟨α + β, Submodule.add_mem _ hα (hβ φ hφ hxφ m W T hT)⟩, ?_⟩
  rw [LinearMap.domRestrict_apply, map_add]
  have h2 : w - L α - L β = 0 := 𝔤.inj _ (fun b => by rw [map_sub, map_sub, hb b (τ b) (hτ b).1, (hτ b).2, sub_self]) fun y => by
    rw [map_sub, map_sub, hy y, hvY y, sub_self]
  rw [sub_sub, sub_eq_zero] at h2
  exact h2.symm

end PartGerm

end SBLocalization

end Polyfold
