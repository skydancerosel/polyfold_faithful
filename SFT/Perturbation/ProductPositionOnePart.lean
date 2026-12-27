import SFT.Perturbation.ProductPosition

/-!
# The operator of one part along a germ of variations

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 14.1 and §18.1; HWZ, *Polyfold and Fredholm Theory*, Definition 15.3.5.

Let `𝔤` be a germ of variations of `x` with parts `x_b`, and `b` one part. If `Λ` is carried by `Λ_b` on this part, and the operators of `T(f, Λ_b)(x_b)` are onto, then every operator `L` of `T(f, Λ)(x)` is onto modulo the vectors whose restriction to the part `b` is `0`. There is no condition on the other parts.

* **`VarGerm.exists_reduced_restrict_eq_zero`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter

noncomputable section

namespace Polyfold

universe u

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach}

/-- **Every operator of `T(f, Λ)(x)` is onto modulo the vectors whose restriction to the part `b` is `0`**, on the reduced tangent space, if the operators at the part `b` are onto: `hsupp` says that `Λ` is carried by `Λ_b` on this part, and `honto` that all tangent vectors at `x_b` are attained. -/
theorem VarGerm.exists_reduced_restrict_eq_zero (𝔤 : VarGerm A x xb G) (hf : A.E.IsScFredholmSectionFunctor f) (b : B) {Λ Λb : A.W → ℚ≥0}
    (hfib : ∀ w : A.P ⁻¹' {A.X.PObj.levelVal 1 x}, ∃ w' : A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}, (𝔤.cb b).fiberLin (𝔤.memb b) w' = 𝔤.n b 0 (𝔤.c.fiberLin 𝔤.mem w))
    (hnf : ∀ u ∈ 𝔤.U, 𝔤.n b u (𝔤.c.principal f (𝔤.g u)) = (𝔤.cb b).principal f (𝔤.gb b u))
    (hsupp : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∀ w : A.W, A.P w = 𝔤.c.φ.symm (𝔤.g u) → 0 < Λ w → ∃ w' : A.W, A.P w' = (𝔤.cb b).φ.symm (𝔤.gb b u) ∧ 0 < Λb w' ∧ ((𝔤.cb b) w').2 = 𝔤.n b u (𝔤.c w).2)
    (honto : ∀ τ : A.X.PObj.tangentFiber (xb b), ∃ v : 𝔤.V 0, scDeriv 𝔤.U (𝔤.gb b) 0 v = fiberCoord (𝔤.cb b).isChart (𝔤.memb b) τ) (hΛb : Nonempty (LocalLinData A Λb (xb b)))
    (hgp : ∀ Lb ∈ (linearization f Λb (xb b)).support, Surjective Lb) :
    ∀ L ∈ (linearization f Λ x).support, ∀ (φ : MChart A.Obj) (hφ : A.X.PObj.IsChart φ) (hx : A.X.PObj.levelVal 1 x ∈ φ.source) (m : ℕ) (W : ScBanach) (T : ScIso φ.model.E ((ScBanach.const (Fin m → ℝ)).prod W)), φ.model.C = T 0 ⁻¹' quadrant m W 0 →
      ∀ w : A.P ⁻¹' {A.X.PObj.levelVal 1 x}, ∃ u ∈ reducedTangentFiber hφ hx T, 𝔤.n b 0 (𝔤.c.fiberLin 𝔤.mem (w - L u)) = 0 := by
  classical
  intro L hL φ hφ hxφ m W T hT w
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
  have hnsm : IsScSmooth (E := 𝔤.V.prod 𝔤.c.F) (F := (𝔤.cb b).F) (U' ×ˢ (univ : Set (𝔤.c.F 0))) (fun p => 𝔤.n b p.1 p.2) :=
    IsScSmooth.of_subset ((relOpen_univ hU'o).prod_univ _).isScDomain (prod_mono hU'U subset_rfl) (𝔤.smooth_n b)
  -- the operator of the part
  obtain ⟨Lb, hLb, hLbv⟩ : ∃ Lb ∈ (linearization f Λb (xb b)).support, ∀ v, ∃ α : A.X.PObj.tangentFiber (xb b), fiberCoord (𝔤.cb b).isChart (𝔤.memb b) α = scDeriv U' (𝔤.gb b) 0 v ∧
      scDeriv (E := 𝔤.V) (F := (𝔤.cb b).F) U' (fun u => 𝔤.n b u (h u)) 0 v = (𝔤.cb b).fiberLin (𝔤.memb b) (Lb α) := by
    obtain ⟨db⟩ := hΛb
    refine exists_operator_along hf db hU'o h0' (𝔤.isChartb b) (𝔤.memb b) (IsScSmooth.of_subset hUd hU'U (𝔤.smooth_gb b)) ((𝔤.maps_gb b).mono_left hU'U) (𝔤.gb_zero b) (isScSmooth_linear_comp hU'o hnsm hh) (by simp only [hh0, map_zero]) ?_
    filter_upwards [hU'o.mem_nhds h0'] with u hu
    obtain ⟨w', hw', hp', he⟩ := (hU's hu).2.1 _ (hpos u hu).1 (hpos u hu).2
    refine ⟨w', hw', hp', ?_⟩
    rw [he, ← hnf u (hU'U hu), ← map_sub]
    rfl
  -- the tangent vector at the part
  obtain ⟨wb, hwb⟩ := hfib w
  obtain ⟨τ, hτ⟩ := hgp Lb hLb wb
  obtain ⟨v, hv⟩ := honto τ
  obtain ⟨α, hα, hαL⟩ := scDeriv_along (c := c') (x := x) hU'o h0' hfs (hrep.2.1 i) hc' hsub hx' hi.symm hg' hgO' 𝔤.g_zero v
  have hα1 : fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v :=
    (fiberCoord_restrictInter d.isOpen 𝔤.mem hx' α).symm.trans (hα.trans (congrArg (fun L : 𝔤.V 0 →L[ℝ] 𝔤.c.φ.model.E 0 => L v) (scDeriv_shrink hU'o hU'U h0' 𝔤.smooth_g.isSc1)))
  have hαr : α ∈ reducedTangentFiber hφ hxφ T := by
    obtain ⟨n, Wq, Tq, hTq⟩ := 𝔤.c.φ.model.isPartialQuadrant
    rw [reducedTangentFiber_eq (hφ := hφ) (hx := hxφ) (T := T) (hψ := 𝔤.c.isChart) (hx' := 𝔤.mem) (T' := Tq) hT hTq, reducedTangentFiber, Submodule.mem_comap, hα1]
    exact 𝔤.reduced v n Wq Tq hTq
  refine ⟨α, hαr, ?_⟩
  set La := toIntr c' hx' (subDeriv c' f (s i) (levelLift c'.φ 1 (A.X.PObj.levelVal 1 x))) α with hLa
  have hαL' : scDeriv U' h 0 v = 𝔤.c.fiberLin 𝔤.mem La := hαL
  obtain ⟨β, hβ, hβL⟩ := hLbv v
  have hβτ : β = τ := by
    rw [scDeriv_shrink hU'o hU'U h0' (𝔤.smooth_gb b).isSc1, hv, fiberCoord_eq_coe, fiberCoord_eq_coe] at hβ
    exact (tangentFiberEquiv (𝔤.cb b).isChart (𝔤.memb b)).injective (Subtype.ext hβ)
  rw [(scDeriv_linear_comp hU'o h0' hnsm hh hh0).2 v, hβτ, hτ, hwb, hαL'] at hβL
  rw [map_sub, map_sub, hβL, sub_self]

end SBLocalization

end Polyfold
