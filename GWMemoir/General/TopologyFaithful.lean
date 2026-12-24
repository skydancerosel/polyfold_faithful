import GWMemoir.General.TopologyClosure
import GWMemoir.General.TotalGluing
import GWMemoir.General.FiniteAutHolomorphic
import GWMemoir.GwIsoFullFaith

/-!
# The automorphisms act effectively on the tangent spaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 and Theorem 1.6; HWZ, *Polyfold and
Fredholm Theory*, 2021, Definition 19.5.6.

Let `q ↦ α_q`, `q ∈ O`, be a good uniformizing family with the group `G`, and `dim Q > 0`.  If `g ∈ G`, `g ≠ 1`, then by
the identity theorem there is a point `z` outside the discs `D_x` and outside `Σ` with `g⁻¹(z) ≠ z`.  A smooth section
`η` with support near `z` and `η(z) ≠ 0` belongs to `E_u`, `π_a η = η` for all `a`, and `η ∘ g⁻¹ ≠ η`.  Since
`(a, v, η' + t η) ∈ O` for small `t`, the vector `(0, 0, η)` is tangent to `O` at `(a, v, η')`, and `g` moves it.

* `mem_retractTangent_of_line`: the direction of a line in a retract is a tangent vector.
* `SmallDiskStructure.exists_not_mem_cdisk`: no component of `S` is covered by the discs `D_x`.
* `exists_moved_point`, **`GoodData.exists_moved_section`**.
* **`isTangentFaithfulAt_uniformizer`**, **`isTangentFaithfulAt_goodUniformizers`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.MPolyfold
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {m : ℕ}

/-! ## 1. Lines in a retract -/

/-- **The direction of a line in a retract is a tangent vector.** -/
theorem mem_retractTangent_of_line {F : ScBanach} {C O : Set (F 0)} (hO : IsScRetract F C O)
    {x h : F 1} (hl : ∀ᶠ t in 𝓝 (0 : ℝ), F.toBase 1 (x + t • h) ∈ O) :
    ((x, F.toBase 1 h) : F.tangent 0) ∈ retractTangent F C O := by
  obtain ⟨R, rfl⟩ := hO
  have hx : x ∈ F.lvlSet R.retract 1 := by
    have h0 := hl.self_of_nhds
    rw [zero_smul, add_zero] at h0
    exact h0
  rw [retractTangent_eq, R.mem_tangent_iff_of_mem hx]
  have h1 := (R.isSc1.isSc1With_scDeriv).hasFDerivWithinAt x (R.lvlSet_retract_subset 1 hx)
  have h2 : HasDerivAt (fun t : ℝ => x + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
  have h3 := HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (0 : ℝ) h1
    (h2.hasDerivWithinAt (s := {t : ℝ | F.toBase 1 (x + t • h) ∈ R.retract}))
    (fun t ht => R.lvlSet_retract_subset 1 ht) (by simp)
  have h4 : HasDerivAt (fun t : ℝ => F.toBase 1 x + t • F.toBase 1 h)
      (((scDeriv R.U R x).comp (F.toBase 1)) h) 0 := by
    refine (h3.hasDerivAt hl).congr_of_eventuallyEq ?_
    filter_upwards [hl] with t ht
    have h5 : R (F.toBase 1 (x + t • h)) = F.toBase 1 (x + t • h) := by
      obtain ⟨y, hy, hy'⟩ := ht
      rw [← hy', R.idem y hy]
    refine Eq.trans ?_ h5.symm
    rw [map_add, map_smul]
  have h5 : HasDerivAt (fun t : ℝ => F.toBase 1 x + t • F.toBase 1 h) (F.toBase 1 h) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (F.toBase 1 h)).const_add (F.toBase 1 x)
  exact h4.unique h5

/-! ## 2. The complement of the discs -/

/-- A nonempty open subset of `S` is not contained in a finite set. -/
lemma exists_mem_open_notMem_finite {X : NodalSurface m} {N T : Set X.S} (hN : IsOpen N) (hT : T.Finite)
    (hne : N.Nonempty) : ∃ z ∈ N, z ∉ T := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨φ, -, hφ, -⟩ := p1so_exists_holChart X p
  by_contra hc
  push Not at hc
  have h1 : (φ.symm ⁻¹' N) ∩ φ.target ∈ 𝓝 (φ p) :=
    inter_mem ((φ.continuousAt_symm (φ.map_source hφ)).preimage_mem_nhds (hN.mem_nhds (by
      rw [φ.left_inv hφ]; exact hp))) (φ.open_target.mem_nhds (φ.map_source hφ))
  refine infinite_of_mem_nhds _ h1 (Finite.subset (hT.image φ) fun w hw => ?_)
  exact ⟨φ.symm w, hc _ hw.1, φ.right_inv hw.2⟩

/-- **No component of `S` is covered by the discs `D_x`.** -/
theorem SmallDiskStructure.exists_not_mem_cdisk {X : NodalSurface m} (𝒟 : SmallDiskStructure X) (p : X.S) :
    ∃ z ∈ connectedComponent p, ∀ x, z ∉ 𝒟.cdisk x 1 := by
  by_contra hc
  push Not at hc
  have hC := p1ut_isOpen_comp X p
  have himg : ∀ x, 𝒟.cdisk x 1 = (𝒟.chart x).symm '' closedBall 0 1 := fun x => by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨𝒟.chart x z, mem_closedBall_zero_iff.2 h2, (𝒟.chart x).left_inv h1⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(𝒟.chart x).map_target (𝒟.target x hw), by
        rw [(𝒟.chart x).right_inv (𝒟.target x hw)]; exact mem_closedBall_zero_iff.1 hw⟩
  have hcl : ∀ x, IsClosed (𝒟.cdisk x 1) := fun x => by
    rw [himg]
    exact ((isCompact_closedBall _ _).image_of_continuousOn
      ((𝒟.chart x).continuousOn_symm.mono (𝒟.target x))).isClosed
  obtain ⟨x, hx⟩ := hc p mem_connectedComponent
  -- the whole disc `D_x` lies in the component
  have hsub : 𝒟.cdisk x 1 ⊆ connectedComponent p := by
    refine IsPreconnected.subset_connectedComponent ?_ hx
    rw [himg]
    exact (convex_closedBall (0 : ℂ) 1).isPreconnected.image _
      ((𝒟.chart x).continuousOn_symm.mono (𝒟.target x))
  have h1t : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  set y : X.S := (𝒟.chart x).symm 1
  have hy : y ∈ 𝒟.cdisk x 1 := by rw [himg]; exact ⟨1, h1t, rfl⟩
  -- near the boundary point `y` there are no points of the other discs
  have hN : (connectedComponent p ∩ ⋂ x' : {x' // x' ≠ x}, (𝒟.cdisk x'.1 1)ᶜ) ∈ 𝓝 y := by
    refine inter_mem (hC.mem_nhds (hsub hy)) (iInter_mem.2 fun x' =>
      (hcl x'.1).isOpen_compl.mem_nhds fun h => ?_)
    rw [himg] at h hy
    exact disjoint_left.1 (𝒟.disjoint x x'.1 (Ne.symm x'.2)) hy h
  have h2 : Tendsto (fun t : ℝ => (𝒟.chart x).symm (t : ℂ)) (𝓝[>] 1) (𝓝 y) := by
    have h3 : ContinuousAt (𝒟.chart x).symm ((1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_one]; exact (𝒟.chart x).continuousAt_symm (𝒟.target x h1t)
    have h4 := h3.comp (f := fun t : ℝ => (t : ℂ)) Complex.continuous_ofReal.continuousAt
    have h5 := h4.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
    simpa only [comp_def, Complex.ofReal_one] using h5
  have h3 : ∀ᶠ t : ℝ in 𝓝[>] 1, (t : ℂ) ∈ (𝒟.chart x).target := by
    refine nhdsWithin_le_nhds (Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
      ((𝒟.chart x).open_target.mem_nhds ?_))
    rw [Complex.ofReal_one]; exact 𝒟.target x h1t
  obtain ⟨t, ht1, ht2, ht3⟩ := ((h2.eventually hN).and (h3.and self_mem_nhdsWithin)).exists
  obtain ⟨x', hx'⟩ := hc _ ht1.1
  by_cases h : x' = x
  · subst h
    have h4 := hx'.2
    rw [(𝒟.chart x').right_inv ht2, Complex.norm_real, Real.norm_eq_abs] at h4
    exact absurd ((le_abs_self t).trans h4) (not_le.2 ht3)
  · exact mem_iInter.1 ht1.2 ⟨x', h⟩ hx'

/-- **The identity theorem for automorphisms**: `g ≠ id` moves a point outside the discs `D_x` and a given
finite set. -/
theorem exists_moved_point {X : NodalSurface m} (𝒟 : SmallDiskStructure X) {T : Set X.S} (hT : T.Finite)
    (g : X.Iso X) (hg : ∃ p, g.φ p ≠ p) : ∃ z, g.φ z ≠ z ∧ (∀ x, z ∉ 𝒟.cdisk x 1) ∧ z ∉ T := by
  obtain ⟨p, hp⟩ := hg
  by_contra hc
  push Not at hc
  have hcl : ∀ x, IsClosed (𝒟.cdisk x 1) := fun x => by
    have himg : 𝒟.cdisk x 1 = (𝒟.chart x).symm '' closedBall 0 1 := by
      ext z
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨𝒟.chart x z, mem_closedBall_zero_iff.2 h2, (𝒟.chart x).left_inv h1⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(𝒟.chart x).map_target (𝒟.target x hw), by
          rw [(𝒟.chart x).right_inv (𝒟.target x hw)]; exact mem_closedBall_zero_iff.1 hw⟩
    rw [himg]
    exact ((isCompact_closedBall _ _).image_of_continuousOn
      ((𝒟.chart x).continuousOn_symm.mono (𝒟.target x))).isClosed
  obtain ⟨z₀, hz₀, hz₀'⟩ := 𝒟.exists_not_mem_cdisk p
  let N : Set X.S := connectedComponent p ∩ ⋂ x, (𝒟.cdisk x 1)ᶜ
  have hN : IsOpen N := (p1ut_isOpen_comp X p).inter (isOpen_iInter_of_finite fun x =>
    (hcl x).isOpen_compl)
  obtain ⟨z, hz, hzT⟩ := exists_mem_open_notMem_finite hN hT ⟨z₀, hz₀, mem_iInter.2 hz₀'⟩
  have h1 : ∀ᶠ y in 𝓝 z, g.φ y = id y := by
    filter_upwards [hN.mem_nhds hz, hT.isClosed.isOpen_compl.mem_nhds hzT] with y hy hyT
    by_contra h
    exact hyT (hc y h (mem_iInter.1 hy.2))
  exact hp (holSelfMap_eqOn (isHolSelfMap_iso g) isHolSelfMap_id hz.1 h1 p mem_connectedComponent)

/-! ## 3. A section which is moved by `g` -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **A smooth section with small support** and `η(z) ≠ 0`. -/
theorem exists_smoothSection_support [Nontrivial E] {X : NodalSurface m} {u : X.S → Q} (hu : Continuous u)
    {N : Set X.S} (hN : IsOpen N) {z : X.S} (hz : z ∈ N) :
    ∃ η : Section E X, IsSmoothSection u η ∧ (η z : E) ≠ 0 ∧ ∀ y ∉ N, (η y : E) = 0 := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  let ψ : OpenPartialHomeomorph Q E := chartAt E (u z)
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := HolAtlas.chartAt_mem (u z)
  have hzψ : u z ∈ ψ.source := mem_chart_source E (u z)
  have hN' : N ∩ u ⁻¹' ψ.source ∈ 𝓝 z :=
    inter_mem (hN.mem_nhds hz) (hu.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hzψ))
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) z).mem_iff.1 hN'
  have h0 : ∀ y ∉ tsupport b, (b y • e : E) = 0 := fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  refine ⟨fun y => HolAtlas.rdInv ψ (u y) (b y • e), isSmoothSection_term hu hψ (h := fun y => b y • e)
    (isClosed_tsupport b) hb (fun y hy => hy.2)
    (fun y _ => (b.contMDiff.contMDiffAt).smul contMDiffAt_const) h0, fun h => he ?_, fun y hy => ?_⟩
  · have h1 := congrArg (HolAtlas.rd ψ (u z)) h
    rw [HolAtlas.rd_rdInv hψ hzψ, map_zero, b.eq_one, one_smul] at h1
    exact h1
  · change HolAtlas.rdInv ψ (u y) (b y • e) = 0
    rw [h0 y fun h => hy (hb h).1, map_zero]

namespace GoodData

variable {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} (D : GoodData α)

lemma deep_zero_eq (x : nodalPts α.dom) : D.A.deep x 0 = D.𝒟.cdisk x 1 := by
  ext z
  rw [HolAtlas.deep, D.neck_eq x]
  simp only [mul_zero, Real.exp_zero]
  exact Iff.rfl

/-- **For `g ≠ 1` there is `η ∈ E_u` of level `1` with `π_a η = η` for all `a` and `η ∘ g⁻¹ ≠ η`.** -/
theorem exists_moved_section [Nontrivial E] {g : StableMap.Iso α α} (hg : g ≠ 1) {β : ℝ → ℝ}
    (hβ : IsCutoff β) :
    ∃ w : D.Eu 1, (∀ a : α.dom.nodes → ℂ, ‖a‖ < HolAtlas.neckRadius D.σ →
        HolAtlas.projSec D.A β a (D.sec (D.Eu.toBase 1 w)) = D.sec (D.Eu.toBase 1 w)) ∧
      D.actE g 0 (D.Eu.toBase 1 w) ≠ D.Eu.toBase 1 w := by
  have hg' : ∃ p, g.φ.φ p ≠ p := by
    by_contra h
    push Not at h
    exact hg (stableMapIso_ext h)
  obtain ⟨z, hz, hzD, hzT⟩ := exists_moved_point D.𝒟 D.stab.finite g.φ hg'
  let N : Set α.dom.S := ({g.φ.φ z}ᶜ ∩ D.stabSetᶜ) ∩ ⋂ x, (D.A.deep x 0)ᶜ
  have hN : IsOpen N := (isOpen_compl_singleton.inter D.stab.finite.isClosed.isOpen_compl).inter
    (isOpen_iInter_of_finite fun x => (D.A.isCompact_deep le_rfl).isClosed.isOpen_compl)
  have hzN : z ∈ N := ⟨⟨fun h => hz (mem_singleton_iff.1 h).symm, hzT⟩, mem_iInter.2 fun x h =>
    hzD x (D.deep_zero_eq x ▸ h)⟩
  obtain ⟨η, h1, h2, h3⟩ := exists_smoothSection_support (E := E) α.continuous hN hzN
  have hdeep : ∀ x, ∀ y ∈ D.A.deep x 0, η y = 0 := fun x y hy =>
    h3 y fun h => mem_iInter.1 h.2 x hy
  have hcl : ∀ j, SecClass (3 + j) (δ j) α.u η := fun j =>
    h1.secClass D.centre.smooth (Nat.le_add_right 3 j) (D.centre.nonneg j) (D.centre.lt j)
  have hc : IsContSection α.u η := (hcl 0).isContSection le_rfl α.continuous
  have hm : IsMatchingSection α.dom η := fun x y hxy =>
    (hdeep ⟨x, _, hxy, Sym2.mem_mk_left _ _⟩ x (HolAtlas.self_mem_deep _ _)).trans
      (hdeep ⟨y, _, hxy, Sym2.mem_mk_right _ _⟩ y (HolAtlas.self_mem_deep _ _)).symm
  obtain ⟨v, hv⟩ := HolAtlas.exists_rep_of_secClass (h0 := D.centre.pos.le) (hmono := D.centre.mono)
    (n := 1) D.centre.sep (D.centre.regular.cls 1) (hcl 1)
  have hvC : (D.A.blocks δ D.centre.pos.le D.centre.mono).toBase 1 v ∈
      D.A.constraintSpace δ D.centre.pos.le D.centre.mono D.constr :=
    (HolAtlas.mem_constraintSpace α.continuous D.constr).2 ⟨η, hc, hm, hv, (D.constr_iff η).2
      fun y hy => by
        rw [show (η y : E) = 0 from h3 y fun h => h.1.2 hy]; exact Submodule.zero_mem _⟩
  let w : D.Eu 1 := ⟨v, hvC⟩
  have hw : D.sec (D.Eu.toBase 1 w) = η := by
    refine HolAtlas.IsRep.section_unique α.continuous (D.isContSection_sec _) hc (D.isRep_sec _) ?_
    have h4 : (D.Eu.toBase 1 w).1 = (D.A.blocks δ D.centre.pos.le D.centre.mono).toBase 1 v :=
      ScBanach.ofSubspaceScale_coe_toBase (D.A.blocks δ D.centre.pos.le D.centre.mono)
        D.constr_dense.isClosed 1 w
    rw [h4]; exact hv
  refine ⟨w, fun a ha => ?_, fun h => h2 ?_⟩
  · rw [hw]
    have hs := HolAtlas.smallFor_of_lt ha
    funext y
    by_cases hy : ∃ x, y ∈ D.A.deep x 0
    · obtain ⟨x, hx⟩ := hy
      refine HolAtlas.rd_injective (D.A.neckQ_mem x) (D.A.neck_image x y hx.1) ?_
      have h5 := HolAtlas.norm_projSec_le (β := β) hβ D.deep hs (η := η) (M := 0)
        (fun x' y' hy' => by rw [hdeep x' y' hy', map_zero, norm_zero]) hx
      rw [mul_zero] at h5
      rw [hdeep x y hx, map_zero]
      exact norm_le_zero_iff.1 h5
    · exact HolAtlas.projSec_eq_self_of_near hs fun x hx =>
        hy ⟨x, HolAtlas.deep_mono D.deep.nonneg hx⟩
  · have h5 := congrFun ((D.sec_actE g _).symm.trans (congrArg D.sec h)) (g.φ.φ z)
    rw [hw] at h5
    have h6 : (pushSec g.φ η (g.φ.φ z) : E) = η z := pushSec_apply g.φ η z
    exact h6.symm.trans (h5.trans (h3 _ fun h => h.1.1 rfl))

/-! ## 4. Tangent faithfulness -/

variable {D} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {hT : SmallDiskStructure.TorusConstituents α.dom} (V : D.UniformizingDomain o hβ hT)

/-- **The lines `(a, v, η' + t η)`** lie in `O` for small `t` if `π_a η = η`. -/
theorem eventually_line_mem_dom {x : D.ParSp 1} (hx : D.ParSp.toBase 1 x ∈ V.dom) {w : D.Eu 1}
    (hw : HolAtlas.projSec D.A β (D.ParSp.toBase 1 x).1 (D.sec (D.Eu.toBase 1 w)) =
      D.sec (D.Eu.toBase 1 w)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), D.ParSp.toBase 1 (x + t • ((0, (0, w)) : D.ParSp 1)) ∈ V.dom := by
  set p : D.ParSp 0 := D.ParSp.toBase 1 x
  set h : D.ParSp 0 := (0, (0, D.Eu.toBase 1 w))
  have hh : D.ParSp.toBase 1 ((0, (0, w)) : D.ParSp 1) = h := by
    rw [ScBanach.prod_toBase]
    refine Prod.ext (map_zero _) ?_
    have h2 := ScBanach.prod_toBase D.Vsp D.Eu 1 (0, w)
    exact h2.trans (Prod.ext (map_zero _) rfl)
  have hl : ∀ t : ℝ, D.ParSp.toBase 1 (x + t • ((0, (0, w)) : D.ParSp 1)) = p + t • h := fun t => by
    rw [map_add, map_smul, hh]
  have h1 := (D.mem_params_iff o hβ).1 hx.1
  have hcont : Continuous fun t : ℝ => p + t • h :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : p + (0 : ℝ) • h = p := by rw [zero_smul, add_zero]
  have hU : D.parOpen ∩ V.W ∈ 𝓝 (p + (0 : ℝ) • h) := by
    rw [h0]; exact (D.isOpen_parOpen.inter V.isOpen).mem_nhds ⟨⟨h1.1, h1.2.2.1⟩, hx.2⟩
  filter_upwards [hcont.continuousAt.preimage_mem_nhds hU] with t ht
  rw [hl t]
  have e1 : (p + t • h).1 = p.1 := by
    change p.1 + t • (0 : α.dom.nodes → ℂ) = p.1
    rw [smul_zero, add_zero]
  have e2 : D.secOf (p + t • h) = D.secOf p + t • D.sec (D.Eu.toBase 1 w) := by
    change D.sec (p.2.2 + t • D.Eu.toBase 1 w) = _
    rw [sec, map_add, map_smul, map_add, map_smul]; rfl
  refine ⟨(D.mem_params_iff o hβ).2 ⟨ht.1.1, by rw [e1]; exact h1.2.1, ht.1.2, ?_⟩, ht.2⟩
  have hs := HolAtlas.smallFor_of_lt h1.2.1
  have hc : IsContSection α.u (t • D.sec (D.Eu.toBase 1 w)) := by
    have : t • D.sec (D.Eu.toBase 1 w) = D.sec (t • D.Eu.toBase 1 w) := by
      rw [sec, sec, map_smul, map_smul]
    rw [this]; exact D.isContSection_sec _
  rw [e1, e2, HolAtlas.projSec_add hβ D.deep hs α.continuous (η := D.secOf p) (D.isContSection_sec p.2.2) hc,
    HolAtlas.projSec_smul D.deep hs, hw, h1.2.2.2]

open UniformizingDomain in
/-- **An element of `G` which fixes a smooth point of `O` and acts trivially on the tangent space there is
the identity**, for `dim Q > 0`. -/
theorem isTangentFaithfulAt_uniformizer [T2Space Q] [Nontrivial E]
    (y : (uniformizer V).P.SmoothLevel) : IsTangentFaithfulAt (uniformizer V) y := by
  intro g _ hT'
  by_contra hg
  have hg' : g.down ≠ 1 := fun h => hg (ULift.ext _ _ h)
  obtain ⟨w, hwK, hwm⟩ := D.exists_moved_section hg' hβ
  let χ := saURetractChart V.isScRetract ⟨0, V.zero_mem_dom⟩
  have hχ : (uniformizer V).P.IsChart χ := V.polyfold.isChart_of_mem (mem_singleton _)
  let x₀ := (uniformizer V).P.levelVal 1 ((uniformizer V).P.smoothIncl y 1)
  have hx₀ : x₀ ∈ (uniformizer V).P.levelSet 1 := ((uniformizer V).P.smoothIncl y 1).2
  set X : D.ParSp 1 := levelLift χ 1 x₀
  have hXb : D.ParSp.toBase 1 X = x₀.down.1 :=
    (uniformizer V).P.toBase_levelLift hχ (mem_univ _) hx₀
  have hXm : D.ParSp.toBase 1 X ∈ V.dom := by rw [hXb]; exact x₀.down.2
  have ha : ‖((D.ParSp.toBase 1 X).1 : α.dom.nodes → ℂ)‖ < HolAtlas.neckRadius D.σ :=
    ((D.mem_params_iff o hβ).1 hXm.1).2.1
  set u : D.ParSp 0 := D.ParSp.toBase 1 ((0, (0, w)) : D.ParSp 1)
  have hu : (X, u) ∈ retractTangent χ.model.E χ.model.C χ.model.O :=
    mem_retractTangent_of_line V.isScRetract (eventually_line_mem_dom V hXm (hwK _ ha))
  let ξ : (uniformizer V).P.TangentSpace := TangentSpace.mk (TangentPre.ofVec hχ hu)
  have hξ : ξ ∈ (uniformizer V).P.tangentFiber ((uniformizer V).P.smoothIncl y 1) := by
    refine MPolyfold.level_ext ?_
    change χ.symm (χ.model.E.toBase 1 (levelLift χ 1 x₀)) = x₀
    exact (congrArg χ.symm ((uniformizer V).P.toBase_levelLift hχ (mem_univ _) hx₀)).trans
      (χ.symm_apply_apply (mem_univ _))
  have hξχ : ξ ∈ tangentChartSet χ := mem_univ _
  have hL := tangentChartMap_tangentMap_of_linear ((uniformizer V).smooth_smul g) hχ hχ
    (D.actOp g.down) (fun _ _ => mem_univ _) (fun _ _ => rfl) hξχ
  rw [show tangentMap ((uniformizer V).smooth_smul g) ξ = ξ from hT' ξ hξ] at hL
  have e1 : (tangentChartMap hχ ξ).2 = u := congrArg Prod.snd (tangentChartMap_mk_ofVec hχ hu)
  have e2 : (tangentChartMap hχ ξ).2 = D.actOp g.down 0 (tangentChartMap hχ ξ).2 :=
    congrArg Prod.snd hL
  rw [e1] at e2
  exact hwm (congrArg (fun p : D.ParSp 0 => p.2.2) e2).symm

end GoodData

/-- **The good uniformizing families are tangent-faithful at every smooth point**, for `dim Q > 0`. -/
theorem isTangentFaithfulAt_goodUniformizers [T2Space Q] [Nontrivial E] {om : SymplecticForm E Q}
    {δ : ℕ → ℝ} (Ψ : (goodUniformizers om m δ).Unif) (y : Ψ.1.P.SmoothLevel) :
    IsTangentFaithfulAt Ψ.1 y := by
  obtain ⟨_, a, -, α, D, -, o, β, hβ, hT, V, rfl⟩ := Ψ
  exact GoodData.isTangentFaithfulAt_uniformizer V y

end GWMemoir.General
