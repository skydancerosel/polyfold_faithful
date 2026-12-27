import SFT.Perturbation.ProductPosition
import Polyfold.Chapter15.KernelBranchingIndex

/-!
# The index at a point and the indices at its parts

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definitions 6.2.1 and 15.3.5; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.7; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3 and 14.1.

Let `f` be an sc-Fredholm section, `𝔤` a germ of variations of a point `x` together with its parts `x_b` (`PartGerm`).

* `finrank_ker_inf_range`, `finrank_ker_eq_add`: the linear algebra;
* `PartGerm.exists_operators`: every operator `L` of `T(f, Λ)(x)` restricts to operators `L_b` of `T(f, Λ_b)(x_b)` along the variations;
* `finrank_ker_of_isIndexAt`: at a smooth point an operator of `T(f, Λ)(x)` which is onto has a kernel of dimension `ind(f, x)`;
* **`PartGerm.index_eq`**: if the `(f, Λ_b)` are in general position at the `x_b`, and the variations are the whole reduced tangent space, of codimension `d`, then `ind(f, x) = d + Σ_b ind(f, x_b) + m`, where `m` is the dimension of the space of those variations
  of `x` along which all parts and all values `n_y` are constant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module

noncomputable section

namespace Polyfold

universe u

/-! ## 1. Linear algebra -/

/-- **The solutions of a linear problem which splits into parts.** -/
theorem finrank_ker_inf_range {ι : Type*} [Fintype ι] {V T F Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup T] [Module ℝ T] [AddCommGroup F] [Module ℝ F] [AddCommGroup Z] [Module ℝ Z]
    {Tb Fb : ι → Type*} [∀ b, AddCommGroup (Tb b)] [∀ b, Module ℝ (Tb b)] [∀ b, AddCommGroup (Fb b)] [∀ b, Module ℝ (Fb b)]
    (D : V →ₗ[ℝ] T) (Db : ∀ b, V →ₗ[ℝ] Tb b) (Y : V →ₗ[ℝ] Z) (L : T →ₗ[ℝ] F) (Lb : ∀ b, Tb b →ₗ[ℝ] Fb b) (hL : ∀ v, L (D v) = 0 ↔ (∀ b, Lb b (Db b v) = 0) ∧ Y v = 0) (hD : ∀ v, D v = 0 → ∀ b, Db b v = 0)
    (honto : ∀ τ : ∀ b, Tb b, ∃ v, (∀ b, Db b v = τ b) ∧ Y v = 0) [FiniteDimensional ℝ (LinearMap.ker L)] :
    (∀ b, FiniteDimensional ℝ (LinearMap.ker (Lb b))) ∧ finrank ℝ ↥(LinearMap.ker L ⊓ LinearMap.range D) = ∑ b, finrank ℝ (LinearMap.ker (Lb b)) + finrank ℝ (((⨅ b, LinearMap.ker (Db b)) ⊓ LinearMap.ker Y).map D) := by
  classical
  let ψ : ∀ b, LinearMap.range D →ₗ[ℝ] Tb b := fun b => ((LinearMap.ker D).liftQ (Db b) fun v hv => hD v hv b) ∘ₗ D.quotKerEquivRange.symm.toLinearMap
  have hψ : ∀ b v (h : D v ∈ LinearMap.range D), ψ b ⟨D v, h⟩ = Db b v := fun b v h => by
    have h1 : D.quotKerEquivRange.symm ⟨D v, h⟩ = Submodule.Quotient.mk v := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    change ((LinearMap.ker D).liftQ (Db b) fun v hv => hD v hv b) (D.quotKerEquivRange.symm ⟨D v, h⟩) = _
    rw [h1]; rfl
  set W := LinearMap.ker L ⊓ LinearMap.range D with hW
  have hfin : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le (S₂ := LinearMap.ker L) inf_le_left
  let φ : W →ₗ[ℝ] ∀ b, LinearMap.ker (Lb b) := LinearMap.pi fun b => LinearMap.codRestrict (LinearMap.ker (Lb b)) (ψ b ∘ₗ Submodule.inclusion inf_le_right) (by
    rintro ⟨_, h1, v, rfl⟩
    exact (congrArg (Lb b) (hψ b v ⟨v, rfl⟩)).trans (((hL v).1 h1).1 b))
  have hφ : ∀ v (h : D v ∈ W) b, (φ ⟨D v, h⟩ b : Tb b) = Db b v := fun v h b => hψ b v ⟨v, rfl⟩
  have hsurj : Surjective φ := fun τ => by
    obtain ⟨v, h1, h2⟩ := honto fun b => (τ b : Tb b)
    have h3 : D v ∈ W := ⟨(hL v).2 ⟨fun b => by rw [h1 b]; exact (τ b).2, h2⟩, v, rfl⟩
    exact ⟨⟨D v, h3⟩, funext fun b => Subtype.ext ((hφ v h3 b).trans (h1 b))⟩
  have hfb : ∀ b, FiniteDimensional ℝ (LinearMap.ker (Lb b)) := fun b =>
    Module.Finite.of_surjective ((LinearMap.proj (R := ℝ) (φ := fun b => LinearMap.ker (Lb b)) b) ∘ₗ φ) (fun t => by
      obtain ⟨w, hw⟩ := hsurj (Function.update (fun _ => 0) b t)
      have h := congrFun hw b
      simp only [Function.update_self] at h
      exact ⟨w, h⟩)
  refine ⟨hfb, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_pi_fintype ℝ] at h1
  rw [← h1]
  refine congrArg _ ?_
  have h2 : (LinearMap.ker φ).map W.subtype = ((⨅ b, LinearMap.ker (Db b)) ⊓ LinearMap.ker Y).map D := by
    ext t
    constructor
    · rintro ⟨⟨_, h3, v, rfl⟩, h4, rfl⟩
      refine ⟨v, ⟨?_, ((hL v).1 h3).2⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_iInf]
      intro b
      have h5 := congrArg (fun f => ((f b : LinearMap.ker (Lb b)) : Tb b)) h4
      exact (hφ v ⟨h3, v, rfl⟩ b).symm.trans h5
    · rintro ⟨v, ⟨h3, h4⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_iInf] at h3
      have h5 : D v ∈ W := ⟨(hL v).2 ⟨fun b => by rw [show Db b v = 0 from h3 b, map_zero], h4⟩, v, rfl⟩
      exact ⟨⟨D v, h5⟩, funext fun b => Subtype.ext ((hφ v h5 b).trans (h3 b)), rfl⟩
  rw [← h2]
  exact ((Submodule.equivMapOfInjective _ W.injective_subtype _).finrank_eq)

/-- The dimension of a kernel, from a subspace of the source with a complement of known dimension: if `r : T → ℝ^d` is onto on the kernel. -/
theorem finrank_ker_eq_add {T F : Type*} [AddCommGroup T] [Module ℝ T] [AddCommGroup F] [Module ℝ F] (L : T →ₗ[ℝ] F) [FiniteDimensional ℝ (LinearMap.ker L)] {d : ℕ} (r : T →ₗ[ℝ] (Fin d → ℝ)) (hr : Surjective r) (T₀ : Submodule ℝ T) (h0 : T₀ = LinearMap.ker r)
    (hL : Surjective (L.domRestrict T₀)) : finrank ℝ (LinearMap.ker L) = d + finrank ℝ ↥(LinearMap.ker L ⊓ T₀) := by
  subst h0
  let ρ : LinearMap.ker L →ₗ[ℝ] (Fin d → ℝ) := r ∘ₗ (LinearMap.ker L).subtype
  have h1 : Surjective ρ := fun c => by
    obtain ⟨t, rfl⟩ := hr c
    obtain ⟨⟨t', ht'⟩, h2⟩ := hL (L t)
    refine ⟨⟨t - t', ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact h2.symm
    · change r (t - t') = r t
      rw [map_sub, LinearMap.mem_ker.1 ht', sub_zero]
  have h3 := LinearMap.finrank_range_add_finrank_ker ρ
  rw [LinearMap.range_eq_top.2 h1, finrank_top, finrank_fin_fun] at h3
  rw [← h3]
  congr 1
  have h4 : (LinearMap.ker ρ).map (LinearMap.ker L).subtype = LinearMap.ker L ⊓ LinearMap.ker r := by
    ext t
    constructor
    · rintro ⟨t', h5, rfl⟩
      exact ⟨t'.2, h5⟩
    · rintro ⟨h5, h6⟩
      exact ⟨⟨t, h5⟩, h6, rfl⟩
  rw [← h4]
  exact (Submodule.equivMapOfInjective _ (LinearMap.ker L).injective_subtype _).finrank_eq

/-- A linear map with values in the range of an injective linear map. -/
theorem exists_linear_lift {V T E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup T] [Module ℝ T] [AddCommGroup E] [Module ℝ E] {e : T →ₗ[ℝ] E} (he : Injective e) (g : V →ₗ[ℝ] E) (h : ∀ v, ∃ t, e t = g v) : ∃ D : V →ₗ[ℝ] T, ∀ v, e (D v) = g v := by
  refine ⟨(LinearEquiv.ofInjective e he).symm.toLinearMap ∘ₗ g.codRestrict (LinearMap.range e) h, fun v => ?_⟩
  exact congrArg Subtype.val ((LinearEquiv.ofInjective e he).apply_symm_apply (g.codRestrict (LinearMap.range e) h v))

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15

variable {A : SEP.{u}}

/-! ## 2. Operators and the index -/

theorem fiberCoord_injective {c : StrongBundleChart A.X.PObj A.P} {x : A.X.PObj.Level 1} (hx : A.X.PObj.levelVal 1 x ∈ c.φ.source) : Injective (fiberCoord c.isChart hx) := fun α β h => by
  rw [fiberCoord_eq_coe, fiberCoord_eq_coe] at h
  exact (tangentFiberEquiv c.isChart hx).injective (Subtype.ext h)

/-- **The kernel of an operator which is onto has the dimension of the index.** -/
theorem finrank_ker_of_isIndexAt {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) {Λ : A.W → ℚ≥0} {x : A.X.PObj.Level 1} (hxs : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (d : LocalLinData A Λ x)
    {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization f Λ x).support) {i : ℤ} (hi : A.B.IsIndexAt f (A.X.PObj.levelVal 1 x) i) :
    FiniteDimensional ℝ (LinearMap.ker L) ∧ (Surjective L → (finrank ℝ (LinearMap.ker L) : ℤ) = i) := by
  have hfs : A.B.IsScSmoothSection f := hf.1.1
  have hsecf : IsSection A.P f := hfs.1
  rw [linearization_eq hf d] at hL
  obtain ⟨j, hj, rfl⟩ := (mem_support_linSumIntr_iff hsecf d.rep.1 (fun j => (d.rep.2.1 j).1) d.sub d.mem L).1 hL
  let p : ChartPoint A.B (A.X.PObj.levelVal 1 x) := ⟨d.c, d.isChart, d.mem, levelLift d.c.φ 1 (A.X.PObj.levelVal 1 x), A.X.PObj.toBase_levelLift d.c.isChart d.mem (levelVal_mem x)⟩
  have hM := subOp_mem_linSet hf.2 d.isOpen (d.rep.2.1 j) p d.sub hj.symm hxs hsec
  obtain ⟨hF, hidx⟩ := p.fredholmIndex_of_mem_linSet hf.2 hi hM
  set M := subOp hf.2.isScSmooth (d.rep.2.1 j) p d.sub hj.symm with hMdef
  set L := toIntr d.c d.mem (subDeriv d.c f (d.s j) (levelLift d.c.φ 1 (A.X.PObj.levelVal 1 x))) with hLdef
  -- the tangent space in the chart
  let R := d.c.isRetraction.baseRetraction d.c.relOpen
  have hR : R.retract = d.c.φ.model.O := d.c.base_retract
  have hzR : levelLift d.c.φ 1 (A.X.PObj.levelVal 1 x) ∈ d.c.φ.model.E.lvlSet R.retract 1 := by
    rw [ScBanach.mem_lvlSet, p.toBase_z, hR]
    exact d.c.φ.mapsTo_model _ d.mem
  have hT : ∀ v, v ∈ tangentFiberModel d.c.isChart d.mem ↔ v ∈ p.T := fun v => by
    rw [mem_tangentFiberModel, ← hR, retractTangent_eq]
    exact R.mem_tangent_iff_mem_range hzR
  let e : A.X.PObj.tangentFiber x ≃ₗ[ℝ] ↥p.T := (tangentFiberLinearEquiv d.c.isChart d.mem).trans (LinearEquiv.ofEq _ _ (Submodule.ext hT))
  have he : ∀ α, d.c.fiberLin d.mem (L α) = (M (e α) : d.c.F 0) := fun α => fiberLin_toIntr_subDeriv hfs (d.rep.2.1 j) d.isChart d.sub d.mem hj.symm α
  have hk : LinearMap.ker L = (LinearMap.ker (M : ↥p.T →ₗ[ℝ] ↥p.K)).comap e.toLinearMap := by
    ext α
    rw [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.mem_ker]
    constructor
    · intro h
      exact Subtype.ext ((he α).symm.trans (by rw [h, map_zero]; rfl))
    · intro h
      exact d.c.fiberLin_injective d.mem ((he α).trans ((congrArg Subtype.val h).trans (map_zero _).symm))
  have hkf := hF.finite_ker
  have hk' : LinearMap.ker L ≃ₗ[ℝ] LinearMap.ker (M : ↥p.T →ₗ[ℝ] ↥p.K) := (LinearEquiv.ofEq _ _ hk).trans (e.ofSubmodule' (LinearMap.ker (M : ↥p.T →ₗ[ℝ] ↥p.K)))
  refine ⟨hk'.symm.finiteDimensional, fun hs => ?_⟩
  have hMs : Surjective M := (surjective_subOp_iff hf.2.isScSmooth (d.rep.2.1 j) p d.sub hj.symm).2 ((surjective_toIntr_subDeriv_iff hfs (d.rep.2.1 j) d.isChart d.sub d.mem hj.symm).1 hs)
  rw [hk'.finrank_eq]
  exact (finrank_ker_eq_fredholmIndex_of_surjective hF hMs).trans hidx

/-! ## 3. The operators of a point and of its parts -/

namespace PartGerm

variable {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach}

/-- **The operators of the parts.** Let `Λ` be carried by the `Λ_b` along the germ `𝔤`. For every operator `L` of `T(f, Λ)(x)` there are operators `L_b` of `T(f, Λ_b)(x_b)` with `n_b(L(Dg(0)v)) = L_b(Dg_b(0)v)` and `n_y(L(Dg(0)v)) = D(n_y ∘ f ∘ g)(0)v` for all variations `v`. -/
theorem exists_operators (𝔤 : PartGerm A f x xb G) (hf : A.E.IsScFredholmSectionFunctor f) {Λ : A.W → ℚ≥0} {Λb : B → A.W → ℚ≥0} (hsupp : 𝔤.Supports Λ Λb) (d : LocalLinData A Λ x) (hΛb : ∀ b, Nonempty (LocalLinData A (Λb b) (xb b)))
    {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization f Λ x).support) :
    ∃ Lb : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}, (∀ b, Lb b ∈ (linearization f (Λb b) (xb b)).support) ∧ ∀ v, ∃ α : A.X.PObj.tangentFiber x, fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v ∧
      (∀ b, ∃ β : A.X.PObj.tangentFiber (xb b), fiberCoord (𝔤.cb b).isChart (𝔤.memb b) β = scDeriv 𝔤.U (𝔤.gb b) 0 v ∧ 𝔤.n b 0 (𝔤.c.fiberLin 𝔤.mem (L α)) = (𝔤.cb b).fiberLin (𝔤.memb b) (Lb b β)) ∧
        ∀ y, 𝔤.nY y 0 (𝔤.c.fiberLin 𝔤.mem (L α)) = 𝔤.dY f y v := by
  classical
  have hfs : A.B.IsScSmoothSection f := hf.1.1
  have hsecf : IsSection A.P f := hfs.1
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
  obtain ⟨i, hi, hLi⟩ := (mem_support_linSumIntr_iff hsecf hrep.1 (fun j => (hrep.2.1 j).1) hsub hx' L).1 hL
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
  have hαL' : scDeriv U' h 0 v = 𝔤.c.fiberLin 𝔤.mem (L α) := by rw [← hLi]; exact hαL
  refine ⟨α, hα1, fun b => ?_, fun y => ?_⟩
  · obtain ⟨β, hβ, hβL⟩ := hLbv b v
    refine ⟨β, hβ.trans (congrArg (fun L : 𝔤.V 0 →L[ℝ] (𝔤.cb b).φ.model.E 0 => L v) (scDeriv_shrink hU'o hU'U h0' (𝔤.smooth_gb b).isSc1)), ?_⟩
    rw [← hβL, (scDeriv_linear_comp hU'o h0' (hnsm b) hh hh0).2 v, hαL']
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
    rw [h2, scDeriv_shrink hU'o hU'U h0' hsm.isSc1, show scDeriv (E := 𝔤.V) (F := G y) 𝔤.U (fun u => 𝔤.nY y u (𝔤.c.principal f (𝔤.g u))) 0 v = 𝔤.dY f y v from rfl, hαL'] at h1
    exact h1.symm


/-- The variations along which all parts and all values `n_y` are constant, to first order. -/
def constVar (𝔤 : PartGerm A f x xb G) : Submodule ℝ (𝔤.V 0) := (⨅ b, LinearMap.ker (scDeriv 𝔤.U (𝔤.gb b) 0 : 𝔤.V 0 →ₗ[ℝ] (𝔤.cb b).φ.model.E 0)) ⊓ ⨅ y, LinearMap.ker (𝔤.dY f y : 𝔤.V 0 →ₗ[ℝ] (G y) 0)

theorem mem_constVar (𝔤 : PartGerm A f x xb G) {v : 𝔤.V 0} : v ∈ 𝔤.constVar ↔ (∀ b, scDeriv 𝔤.U (𝔤.gb b) 0 v = 0) ∧ ∀ y, 𝔤.dY f y v = 0 := by
  rw [constVar, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_iInf]
  rfl

/-- The vectors `Dg(0)v` for the variations `v` along which all parts and all values `n_y` are constant. -/
def constVec (𝔤 : PartGerm A f x xb G) : Submodule ℝ (𝔤.c.φ.model.E 0) := 𝔤.constVar.map (scDeriv 𝔤.U 𝔤.g 0 : 𝔤.V 0 →ₗ[ℝ] 𝔤.c.φ.model.E 0)

/-- An independent family of such variations. -/
theorem finrank_le_constVec (𝔤 : PartGerm A f x xb G) (hfin : FiniteDimensional ℝ 𝔤.constVec) {K : Type*} [AddCommGroup K] [Module ℝ K] (s : K →ₗ[ℝ] 𝔤.V 0) (hs : ∀ c, s c ∈ 𝔤.constVar) (h : ∀ c, scDeriv 𝔤.U 𝔤.g 0 (s c) = 0 → c = 0) : finrank ℝ K ≤ finrank ℝ 𝔤.constVec := by
  let j : K →ₗ[ℝ] 𝔤.constVec := LinearMap.codRestrict 𝔤.constVec ((scDeriv 𝔤.U 𝔤.g 0 : 𝔤.V 0 →ₗ[ℝ] 𝔤.c.φ.model.E 0) ∘ₗ s) fun c => Submodule.mem_map_of_mem (hs c)
  refine LinearMap.finrank_le_finrank_of_injective (f := j) ((injective_iff_map_eq_zero j).2 fun c hc => h c ?_)
  exact congrArg Subtype.val hc

/-- **The index at a point and the indices at its parts.** Let `𝔤` be a germ of variations of `x` and of its parts `x_b` such that `Λ` is carried by the `Λ_b`, the variations of the parts are independent, and `(f, Λ_b)` is in general position at `x_b` for all `b`. Let the vectors `Dg(0)v` be exactly the
tangent vectors at `x` on which `r : E → ℝ^k` vanishes, `r` onto on the tangent space, and let `Dg_b(0)v = 0` if `Dg(0)v = 0`. Then `ind(f, x) = k + Σ_b ind(f, x_b) + m`, with the dimension `m` of the space of the vectors `Dg(0)v` for the variations `v` along which all parts and all values `n_y` are constant. -/
theorem index_eq [Fintype B] (𝔤 : PartGerm A f x xb G) (hf : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) {Λ : A.W → ℚ≥0} {Λb : B → A.W → ℚ≥0} (hsupp : 𝔤.Supports Λ Λb) (honto : 𝔤.Onto) (d : LocalLinData A Λ x) (hne : (linearization f Λ x).support.Nonempty)
    (hΛb : ∀ b, Nonempty (LocalLinData A (Λb b) (xb b))) (hgp : ∀ b, IsReducedOntoAtPt f (Λb b) (xb b)) (hxs : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hxbs : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet)
    (h1 : ∀ v, scDeriv 𝔤.U 𝔤.g 0 v = 0 → ∀ b, scDeriv 𝔤.U (𝔤.gb b) 0 v = 0) {k : ℕ} (r : 𝔤.c.φ.model.E 0 →ₗ[ℝ] (Fin k → ℝ)) (hr : ∀ ρ, ∃ α : A.X.PObj.tangentFiber x, r (fiberCoord 𝔤.c.isChart 𝔤.mem α) = ρ)
    (hr0 : ∀ α : A.X.PObj.tangentFiber x, r (fiberCoord 𝔤.c.isChart 𝔤.mem α) = 0 ↔ ∃ v, scDeriv 𝔤.U 𝔤.g 0 v = fiberCoord 𝔤.c.isChart 𝔤.mem α)
    {i : ℤ} (hi : A.B.IsIndexAt f (A.X.PObj.levelVal 1 x) i) {ib : B → ℤ} (hib : ∀ b, A.B.IsIndexAt f (A.X.PObj.levelVal 1 (xb b)) (ib b)) :
    FiniteDimensional ℝ 𝔤.constVec ∧ i = k + ∑ b, ib b + finrank ℝ 𝔤.constVec := by
  obtain ⟨L, hL⟩ := hne
  obtain ⟨Lb, hLb, hrel⟩ := 𝔤.exists_operators hf hsupp d hΛb hL
  have hLbs : ∀ b, Surjective (Lb b) := fun b w => by
    obtain ⟨n, Wq, Tq, hTq⟩ := (𝔤.cb b).φ.model.isPartialQuadrant
    obtain ⟨τ, hτ⟩ := hgp b (Lb b) (hLb b) (𝔤.cb b).φ (𝔤.cb b).isChart (𝔤.memb b) n Wq Tq hTq w
    exact ⟨τ, hτ⟩
  obtain ⟨D, hD⟩ := exists_linear_lift (fiberCoord_injective 𝔤.mem) (scDeriv 𝔤.U 𝔤.g 0 : 𝔤.V 0 →ₗ[ℝ] 𝔤.c.φ.model.E 0) fun v => ⟨_, (hrel v).choose_spec.1⟩
  choose Db hDb using fun b => exists_linear_lift (fiberCoord_injective (𝔤.memb b)) (scDeriv 𝔤.U (𝔤.gb b) 0 : 𝔤.V 0 →ₗ[ℝ] (𝔤.cb b).φ.model.E 0) fun v => ⟨_, ((hrel v).choose_spec.2.1 b).choose_spec.1⟩
  let Yv : 𝔤.V 0 →ₗ[ℝ] ∀ y, (G y) 0 := LinearMap.pi fun y => (𝔤.dY f y : 𝔤.V 0 →ₗ[ℝ] (G y) 0)
  have hrel' : ∀ v, (∀ b, 𝔤.n b 0 (𝔤.c.fiberLin 𝔤.mem (L (D v))) = (𝔤.cb b).fiberLin (𝔤.memb b) (Lb b (Db b v))) ∧ ∀ y, 𝔤.nY y 0 (𝔤.c.fiberLin 𝔤.mem (L (D v))) = 𝔤.dY f y v := fun v => by
    obtain ⟨α, hα, h2, h3⟩ := hrel v
    obtain rfl : D v = α := fiberCoord_injective 𝔤.mem ((hD v).trans hα.symm)
    refine ⟨fun b => ?_, h3⟩
    obtain ⟨β, hβ, h4⟩ := h2 b
    obtain rfl : Db b v = β := fiberCoord_injective (𝔤.memb b) ((hDb b v).trans hβ.symm)
    exact h4
  obtain ⟨hfd, hk⟩ := finrank_ker_of_isIndexAt hf hsec hxs d hL hi
  have hkb := fun b => finrank_ker_of_isIndexAt hf hsec (hxbs b) (hΛb b).some (hLb b) (hib b)
  have hker : ∀ v, L (D v) = 0 ↔ (∀ b, Lb b (Db b v) = 0) ∧ Yv v = 0 := fun v => by
    constructor
    · intro h
      refine ⟨fun b => (𝔤.cb b).fiberLin_injective (𝔤.memb b) ?_, funext fun y => ?_⟩
      · rw [← (hrel' v).1 b, h, map_zero, map_zero, map_zero]
      · exact ((hrel' v).2 y).symm.trans (by rw [h, map_zero, map_zero]; rfl)
    · rintro ⟨h, h'⟩
      refine 𝔤.inj _ (fun b => ?_) fun y => ?_
      · rw [(hrel' v).1 b, h b, map_zero]
      · exact ((hrel' v).2 y).trans (congrFun h' y)
  have hD0 : ∀ v, D v = 0 → ∀ b, Db b v = 0 := fun v h b => by
    refine fiberCoord_injective (𝔤.memb b) ?_
    rw [map_zero]
    exact (hDb b v).trans (h1 v ((hD v).symm.trans (by rw [h, map_zero])) b)
  have honto' : ∀ (τ : ∀ b, A.X.PObj.tangentFiber (xb b)) (w : A.P ⁻¹' {A.X.PObj.levelVal 1 x}), ∃ v, (∀ b, Db b v = τ b) ∧ ∀ y, 𝔤.dY f y v = 𝔤.nY y 0 (𝔤.c.fiberLin 𝔤.mem w) := fun τ w => by
    obtain ⟨v, h2, h3⟩ := honto τ w
    exact ⟨v, fun b => fiberCoord_injective (𝔤.memb b) ((hDb b v).trans (h2 b)), h3⟩
  obtain ⟨-, hsum⟩ := finrank_ker_inf_range D Db Yv L Lb hker hD0 fun τ => by
    obtain ⟨v, h2, h3⟩ := honto' τ 0
    exact ⟨v, h2, funext fun y => (h3 y).trans (by rw [map_zero, map_zero]; rfl)⟩
  -- the range of `D`
  have hrange : LinearMap.range D = LinearMap.ker (r ∘ₗ fiberCoord 𝔤.c.isChart 𝔤.mem) := by
    ext α
    refine Iff.trans ?_ (hr0 α).symm
    exact ⟨fun ⟨v, hv⟩ => ⟨v, (hD v).symm.trans (congrArg _ hv)⟩, fun ⟨v, hv⟩ => ⟨v, fiberCoord_injective 𝔤.mem ((hD v).trans hv)⟩⟩
  have hLD : Surjective (L.domRestrict (LinearMap.range D)) := fun w => by
    choose wb hwb using fun b => 𝔤.n_fib b w
    choose τ hτ using fun b => hLbs b (wb b)
    obtain ⟨v, h2, h3⟩ := honto' τ w
    refine ⟨⟨D v, v, rfl⟩, ?_⟩
    refine (sub_eq_zero.1 (𝔤.inj (w - L (D v)) (fun b => ?_) fun y => ?_)).symm
    · rw [map_sub, map_sub, (hrel' v).1 b, h2 b, hτ b, hwb b, sub_self]
    · rw [map_sub, map_sub, (hrel' v).2 y, h3 y, sub_self]
  have hLs : Surjective L := fun w => by
    obtain ⟨t, ht⟩ := hLD w
    exact ⟨t, ht⟩
  have h2 := finrank_ker_eq_add L (r ∘ₗ fiberCoord 𝔤.c.isChart 𝔤.mem) hr (LinearMap.range D) hrange hLD
  have h3 : ((⨅ b, LinearMap.ker (Db b)) ⊓ LinearMap.ker Yv) = 𝔤.constVar := by
    ext v
    rw [mem_constVar, Submodule.mem_inf, Submodule.mem_iInf]
    refine and_congr (forall_congr' fun b => ?_) ⟨fun h y => congrFun h y, fun h => funext h⟩
    exact ⟨fun h => (hDb b v).symm.trans ((congrArg _ (LinearMap.mem_ker.1 h)).trans (map_zero _)), fun h => fiberCoord_injective (𝔤.memb b) ((hDb b v).trans (Eq.trans h (map_zero _).symm))⟩
  have h4 : (𝔤.constVar.map D).map (fiberCoord 𝔤.c.isChart 𝔤.mem) = 𝔤.constVec := by
    rw [← Submodule.map_comp]
    exact congrArg (fun F => Submodule.map F 𝔤.constVar) (LinearMap.ext hD)
  have h5 := (Submodule.equivMapOfInjective _ (fiberCoord_injective 𝔤.mem) (𝔤.constVar.map D)).finrank_eq
  have h6 : FiniteDimensional ℝ (𝔤.constVar.map D) := by
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.ker L) ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [← h3] at hv
    exact (hker v).2 ⟨fun b => (congrArg (Lb b) (LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hv.1 b))).trans (map_zero _), hv.2⟩
  refine ⟨h4 ▸ inferInstance, ?_⟩
  rw [h4] at h5
  rw [h3, h5] at hsum
  rw [← hk hLs, h2, hsum]
  push_cast
  rw [Finset.sum_congr rfl fun b _ => (hkb b).2 (hLbs b)]
  ring

end PartGerm

/-- **At a solution in general position the index is not negative.** -/
theorem index_nonneg {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) {Λ : A.W → ℚ≥0} {x : A.X.PObj.Level 1} (hxs : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (d : LocalLinData A Λ x)
    (hne : (linearization f Λ x).support.Nonempty) (hgp : IsReducedOntoAtPt f Λ x) {i : ℤ} (hi : A.B.IsIndexAt f (A.X.PObj.levelVal 1 x) i) : 0 ≤ i := by
  obtain ⟨L, hL⟩ := hne
  have hs : Surjective L := fun w => by
    obtain ⟨n, Wq, Tq, hTq⟩ := d.c.φ.model.isPartialQuadrant
    obtain ⟨τ, hτ⟩ := hgp L hL d.c.φ d.c.isChart d.mem n Wq Tq hTq w
    exact ⟨τ, hτ⟩
  rw [← (finrank_ker_of_isIndexAt hf hsec hxs d hL hi).2 hs]
  exact Int.natCast_nonneg _

/-- At a solution there is an operator in `T(f, Λ)(x)`. -/
theorem support_nonempty {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f) {Λ : A.W → ℚ≥0} {x : A.X.PObj.Level 1} (d : LocalLinData A Λ x) (h : 0 < Λ (f (A.X.PObj.levelVal 1 x))) : (linearization f Λ x).support.Nonempty := by
  have h1 : f (A.X.PObj.levelVal 1 x) ∈ suppAt Λ (A.X.PObj.levelVal 1 x) := ⟨hf.1.1.1 _, h⟩
  rw [d.rep.suppAt_eq (d.sub d.mem)] at h1
  obtain ⟨i, hi⟩ := h1
  rw [linearization_eq hf d]
  exact ⟨_, (mem_support_linSumIntr_iff hf.1.1.1 d.rep.1 (fun j => (d.rep.2.1 j).1) d.sub d.mem _).2 ⟨i, hi, rfl⟩⟩

end SBLocalization

end Polyfold
