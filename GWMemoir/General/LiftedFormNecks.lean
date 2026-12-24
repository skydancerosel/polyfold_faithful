import GWMemoir.General.LiftedFormNeckValues

/-!
# The transition between two lifted families in the necks is sc-smooth

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.6, the proof of Proposition 3.39,
pp. 96–98, Theorem 2.57 and Appendix 5.1.  Let `ξ'(z)` be the solution of `Ξ'(q'(z), ξ'(z)) ∘ TΦ_z = Ξ(q(z), ξ(z))`,
`⊖̂_{a'(z)} ξ'(z) = 0`.

* `IsNeckGerm`: near a nodal point `x'` of `S'` which `g_{x₀} = Φ_{x₀}⁻¹` maps to the nodal point `x` of `S`, the maps
  `g_z` are, in the coordinates `(s, t)` of the necks, a smooth family of maps with the hypotheses of Theorem 5.1;
* `GoodData.exists_isScCyl_neck_end`: then the values of `ξ'(z)` for large `s` depend sc-smoothly on `z`, also if the
  gluing parameter `a'` vanishes at `x₀`;
* **`GoodData.exists_isScCyl_neckBlock`**: the blocks of `ξ'(z)` in the necks are sc-smooth in `z`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Module
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck GWMemoir.Comp51

noncomputable section

namespace GWMemoir.General

open HolAtlas GWMemoir.P1soHolChart SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α α' : StableMap om m 3 (δ 0)}

/-! ## 1. Translated cut-offs -/

lemma iteratedDeriv_translate (i : ℕ) (f : ℝ → ℝ) (T : ℝ) :
    iteratedDeriv i (fun s => f (s - T)) = fun s => iteratedDeriv i f (s - T) := by
  induction i with
  | zero => simp [iteratedDeriv_zero]
  | succ i ih =>
    funext s
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    exact deriv_comp_sub_const _ _ _

lemma cbdd_translate {χ : ℝ → ℝ} (h : saQJVA_CBdd χ) (T : ℝ) : saQJVA_CBdd fun s => χ (s - T) where
  smooth := h.smooth.comp (contDiff_id.sub contDiff_const)
  bdd i := by
    obtain ⟨C, hC⟩ := h.bdd i
    exact ⟨C, fun s => by rw [iteratedDeriv_translate]; exact hC _⟩

lemma cbdd_step : saQJVA_CBdd Real.smoothTransition where
  smooth := Real.smoothTransition.contDiff
  bdd i := by
    cases i with
    | zero =>
      refine ⟨1, fun s => ?_⟩
      rw [iteratedDeriv_zero, abs_of_nonneg (Real.smoothTransition.nonneg s)]
      exact Real.smoothTransition.le_one s
    | succ i =>
      have hd : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
        ((contDiff_infty_iff_deriv (𝕜 := ℝ)).1 Real.smoothTransition.contDiff).2
      have hc : HasCompactSupport (deriv Real.smoothTransition) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun s hs => ?_
        by_contra hn
        refine hs ?_
        rw [mem_Icc, not_and_or, not_le, not_le] at hn
        rcases hn with hn | hn
        · have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds hn] with r hr using Real.smoothTransition.zero_of_nonpos (le_of_lt hr)
          rw [this.deriv_eq, deriv_const]
        · have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 1 := by
            filter_upwards [Ioi_mem_nhds hn] with r hr using Real.smoothTransition.one_of_one_le (le_of_lt hr)
          rw [this.deriv_eq, deriv_const]
      obtain ⟨C, hC⟩ := (saQJVCZ_cbdd_of_hcs hd hc).bdd i
      exact ⟨C, fun s => by rw [iteratedDeriv_succ']; exact hC s⟩

/-- The zero function is sc-smooth. -/
lemma isScCyl_zero {X : ScBanach} {U : Set (X 0)} (hU : IsScDomain X U) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {k : ℕ} {ε : ℕ → ℝ} {e0 : 0 ≤ ε 0} {emono : StrictMono ε} :
    IsScCyl ε e0 emono k U fun (_ : X 0) (_ : ℝ × ℝ) => (0 : V) := fun ℓ => by
  let T : ScOperator X (Zs ε e0 emono k) := ⟨fun _ => 0, fun _ _ => by simp⟩
  refine ⟨fun x => T 0 x, T.isScSmooth hU, fun x _ => ?_⟩
  have h1 : valCLM (k + 0) (δ_nonneg ε e0 emono 0) (T 0 x) = 0 := map_zero _
  rw [HasVal, h1]
  filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 2 cyl] with p hp
  rw [hp]; simp

namespace GoodData

variable {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom} {o' : NodeOrder α'.dom} {β β' : ℝ → ℝ}
  {hβ : IsCutoff β} {hβ' : IsCutoff β'} {J : AlmostComplexStructure E Q} {X : ScBanach}

/-! ## 2. The maps `Φ_z⁻¹` in the necks -/

/-- **The maps `g_z : S'_{a'(z)} → S_{a(z)}` in the coordinates of the necks at `x'` and `x`**, for `z` in a space
`T` with a map `r` into an open set `N` of an sc-Banach space.  The point `x` is a nodal point with `a_x(x₀) = 0` and
`g_{x₀}(x') = x`.  For `s > S₀` (and `s < R'/2 + 2` if `a'_{x'}(z) ≠ 0`) the map `g_z` is
`(s, t) ↦ Ψ(θ(r(z)), (s, t))` where `θ` is sc-smooth and `Ψ` a smooth family with the hypotheses of Theorem 5.1. -/
def IsNeckGerm {T : Type*} [TopologicalSpace T] (N : Set (X 0)) (r : T → X 0) (q : T → D.params o hβ)
    (q' : T → D'.params o' hβ')
    (g : ∀ z, D'.𝒟.Glued (gl (q' z)).toPlumbing → D.𝒟.Glued (gl (q z)).toPlumbing) (x₀ : T)
    (x' : nodalPts α'.dom) (x : nodalPts α.dom) : Prop :=
  ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P) (_ : FiniteDimensional ℝ P) (B : Set P)
    (θ : X 0 → P) (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (M : ℕ) (S₀ : ℝ),
    IsScSmooth (F := ScBanach.const P) N θ ∧ θ (r x₀) ∈ B ∧ c51_MapHyp B Ψ ∧ (gl (q x₀)).toPlumbing.at' x = 0 ∧
    g x₀ (D'.𝒟.proj (gl (q' x₀)).toPlumbing x'.1) = D.𝒟.proj (gl (q x₀)).toPlumbing x.1 ∧
    ∀ᶠ z in 𝓝 x₀, ∀ p : ℝ × ℝ, S₀ < p.1 →
      ((gl (q' z)).toPlumbing.at' x' ≠ 0 → p.1 < neckLen (q' z) x' / 2 + 2) →
      ((gl (q z)).toPlumbing.at' x ≠ 0 → (Ψ (θ (r z), p)).1 ≤ neckLen (q z) x / 2 + M) ∧
        D.𝒟.proj (gl (q z)).toPlumbing (D.A.neckPt x (Ψ (θ (r z), p))) =
          g z (D'.𝒟.proj (gl (q' z)).toPlumbing (D'.A.neckPt x' p))

/-- The same after a map into the parameters. -/
theorem IsNeckGerm.comp {T : Type*} [TopologicalSpace T] {Y : ScBanach} {N : Set (X 0)} {r : T → X 0}
    {q : T → D.params o hβ} {q' : T → D'.params o' hβ'}
    {g : ∀ z, D'.𝒟.Glued (gl (q' z)).toPlumbing → D.𝒟.Glued (gl (q z)).toPlumbing} {ρ : Y 0 → T} {y₀ : Y 0}
    {x' : nodalPts α'.dom} {x : nodalPts α.dom} (h : IsNeckGerm N r q q' g (ρ y₀) x' x) (hN : IsOpen N)
    {N' : Set (Y 0)} (hN' : IsOpen N') (hρ : ContinuousAt ρ y₀) (hr : IsScSmooth N' fun y => r (ρ y))
    (hm : ∀ y ∈ N', r (ρ y) ∈ N) :
    IsNeckGerm N' id (fun y => q (ρ y)) (fun y => q' (ρ y)) (fun y => g (ρ y)) y₀ x' x := by
  obtain ⟨P, i1, i2, i3, B, θ, Ψ, M, S₀, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨P, i1, i2, i3, B, fun y => θ (r (ρ y)), Ψ, M, S₀,
    IsScSmooth.comp (isScDomain_open hN') (isScDomain_open hN) h1 hr hm, h2, h3, h4, h5, hρ.eventually h6⟩

/-- The glued map sends the neck into the chart. -/
lemma gmap_neck_mem_source {q : D.params o hβ} {x : nodalPts α.dom} {p : ℝ × ℝ} (hp : 0 < p.1)
    (h : (gl q).toPlumbing.at' x ≠ 0 → p.1 < neckLen q x) : gmap q (D.A.neckPt x p) ∈ (D.A.neckQ x).source := by
  by_cases h0 : (gl q).toPlumbing.at' x = 0
  · have hc : ∀ x', (gl q).toPlumbing.at' x' ≠ 0 → D.A.neckPt x p ∉ D.𝒟.disk x' 1 := fun x' h1 h2 => by
      obtain rfl := SmallDiskStructure.eq_of_mem (disk_subset_cdisk _ _ h2)
        (disk_subset_cdisk _ _ (neckPt_mem_disk hp).1)
      exact h1 h0
    rw [gmap, gluedMap_core hβ D.isGluingData.glueCharts hc]
    exact D.A.neck_image x _ (D.A.neckPt_mem hp.le)
  · exact gluedMap_mem_source D.isGluingData hβ h0 (neckPt_mem_dom hp h) (neckPt_mem_disk hp).1

variable {N : Set (X 0)} (hN : IsOpen N) {x₀ : X 0} (hx₀ : x₀ ∈ N)

include hN in
lemma isScSmooth_glAt {q : X 0 → D.params o hβ} (hq : IsScSmooth N fun z => (q z).1) (e : α.dom.nodes) :
    IsScSmooth (F := ScBanach.const ℂ) N fun z => (gl (q z)).1 e :=
  IsScSmooth.comp (isScDomain_open hN) (isScDomain_univ _)
    ((ScOperator.ofConst ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α.dom.nodes => ℂ) e).comp
      (ContinuousLinearMap.fst ℝ (α.dom.nodes → ℂ) D.family.𝔡.E))).isScSmooth (isScDomain_univ _))
    (isScSmooth_surfPar hN hq) (mapsTo_univ _ _)

include hN in
lemma isScSmooth_incE {q : X 0 → D.params o hβ} (hq : IsScSmooth N fun z => (q z).1) :
    IsScSmooth N fun z => D.incE (q z).1.2.2 :=
  IsScSmooth.comp (g := fun p : D.ParSp 0 => D.incE p.2.2) (f := fun z => (q z).1) (isScDomain_open hN)
    (isScDomain_open D.isOpen_parOpen) isScSmooth_section hq fun z _ => params_subset (q z)

variable {q : X 0 → D.params o hβ} (hq : IsScSmooth N fun z => (q z).1)
  {q' : X 0 → D'.params o' hβ'} (hq' : IsScSmooth N fun z => (q' z).1)
  {k : ℕ} {ε : ℕ → ℝ} {e0 : 0 ≤ ε 0} {emono : StrictMono ε} (hk2 : 2 ≤ k) (hk3 : k ≤ 3)
  (hT : SmallDiskStructure.TorusConstituents α.dom) (hT' : SmallDiskStructure.TorusConstituents α'.dom)
  (hU : D.IsShort J) (hU' : D'.IsShort J)
  {g : ∀ z, D'.𝒟.Glued (gl (q' z)).toPlumbing → D.𝒟.Glued (gl (q z)).toPlumbing}
  {w : X 0 → D.Fu J 0} {w' : X 0 → D'.Fu J 0} (hw' : ∀ z ∈ N, w' z ∈ hatFibre J (q' z) 0)
  (hiso : ∀ᶠ z in 𝓝 x₀, ∃ Φ : StableMap.Iso (fam hT (q z)) (fam hT' (q' z)), (∀ ζ, Φ.φ.symm.φ ζ = g z ζ) ∧
    Φ.φ.pullbackForm (liftForm hT' (q' z) (w' z)) = liftForm hT (q z) (w z))
  {x : nodalPts α.dom} {x' : nodalPts α'.dom}

include hN hx₀ hq hq' hk2 hk3 hU hU' hw' hiso

/-- **The solution `ξ'` far out in a neck**, near a parameter with `a'_{x'} = 0`. -/
theorem exists_isScCyl_neck_end (h0' : (gl (q' x₀)).toPlumbing.at' x' = 0) (hg : IsNeckGerm N id q q' g x₀ x' x)
    (hw : ∀ y, IsScCyl ε e0 emono k N fun z => neckBlock D.A y (D.formOf J (w z))) :
    ∃ T : ℝ, 1 ≤ T ∧ ∃ N₁ : Set (X 0), IsOpen N₁ ∧ x₀ ∈ N₁ ∧ IsScCyl ε e0 emono k N₁ fun z p =>
      Real.smoothTransition (p.1 - T) • D'.A.formVal (D'.formOf J (w' z)) x' p := by
  classical
  obtain ⟨P, i1, i2, i3, B, θ, Ψ, M₀, S₀, hθ, hθB, hΨ, h0, hnode, hev⟩ := hg
  simp only [id] at hθB hev
  set M := M₀ + 1 with hM
  -- the values at the nodal points
  set t₀ : TangentBundle 𝓘(ℝ, E) Q := ⟨α.u x.1, D.secOf (q x₀).1 x.1⟩ with ht₀
  set t₀' : TangentBundle 𝓘(ℝ, E) Q := ⟨α'.u x'.1, D'.secOf (q' x₀).1 x'.1⟩ with ht₀'
  have g1 : gvec (q x₀) x.1 = t₀ := gvec_node h0
  have g2 : gvec (q' x₀) x'.1 = t₀' := gvec_node h0'
  have m1 : t₀ ∈ transportUnits D.L J := g1 ▸ gvec_mem hU (q x₀) x.1
  have m2 : t₀' ∈ transportUnits D'.L J := g2 ▸ gvec_mem hU' (q' x₀) x'.1
  have hb : D.L.ex t₀ = D'.L.ex t₀' := by
    obtain ⟨Φ, h1, -⟩ := hiso.self_of_nhds
    have a1 : D.L.ex (gvec (q x₀) x.1) = (fam hT (q x₀)).u (D.𝒟.proj (gl (q x₀)).toPlumbing x.1) :=
      (fam_u_eq hT (q x₀) _).symm
    have a2 : D'.L.ex (gvec (q' x₀) x'.1) = (fam hT' (q' x₀)).u (D'.𝒟.proj (gl (q' x₀)).toPlumbing x'.1) :=
      (fam_u_eq hT' (q' x₀) _).symm
    have a3 : (fam hT (q x₀)).u (Φ.φ.symm.φ (D'.𝒟.proj (gl (q' x₀)).toPlumbing x'.1)) =
        (fam hT' (q' x₀)).u (D'.𝒟.proj (gl (q' x₀)).toPlumbing x'.1) := by
      rw [← Φ.comm]; exact congrArg _ (Φ.φ.φ.apply_symm_apply _)
    rw [← g1, ← g2, a1, a2]
    exact (congrArg _ (hnode.symm.trans (h1 _).symm)).trans a3
  set χ := chartAt E (D.L.ex t₀) with hχ
  have hχm : χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem _
  have hχs : D.L.ex t₀ ∈ χ.source := mem_chart_source E _
  have hs : α.u x.1 ∈ (D.A.neckQ x).source := D.A.neck_image x _ (D.A.neck_mem x)
  have hs' : α'.u x'.1 ∈ (D'.A.neckQ x').source := D'.A.neck_image x' _ (D'.A.neck_mem x')
  -- the coefficients
  obtain ⟨Φ₁, s1, c1⟩ := exists_smooth_coefficient D.L.isOpen (f := fun t => t.proj) (g := D.L.ex)
    (Γ := transportMap J D.L) (fun _ _ => contMDiff_proj.contMDiffAt) (fun _ h => contMDiffAt_ex_of_mem D.L h)
    (fun _ h => contMDiffAt_transport D.L J h) (D.A.neckQ_mem x) (D.A.neckQ_mem x) hχm m1.1 hs hs hχs
  obtain ⟨Φ₂, s2, c2⟩ := exists_smooth_coefficient D.L.isOpen (f := fun t => t.proj) (g := D.L.ex)
    (Γ := transportNegJ J D.L) (fun _ _ => contMDiff_proj.contMDiffAt) (fun _ h => contMDiffAt_ex_of_mem D.L h)
    (fun _ h => contMDiffAt_transportNegJ J D.L h) (D.A.neckQ_mem x) (D.A.neckQ_mem x) hχm m1.1 hs hs hχs
  obtain ⟨Φ₃, s3, c3⟩ := exists_smooth_coefficient (isOpen_transportUnits D'.L J) (f := D'.L.ex) (g := fun t => t.proj)
    (Γ := transportInv J D'.L) (fun _ h => contMDiffAt_ex_of_mem D'.L h.1) (fun _ _ => contMDiff_proj.contMDiffAt)
    (fun _ h => contMDiffAt_transport_inverse D'.L J h) (D'.A.neckQ_mem x') hχm (D'.A.neckQ_mem x') m2 hs'
    (hb ▸ hχs) hs'
  obtain ⟨T₁, hT₁, e1⟩ := eventually_pair_mem hN hx₀ hq h0 M (c1.and (c2.and
    ((D.A.neckQ x).open_target.preimage continuous_fst |>.mem_nhds ((D.A.neckQ x).map_source hs))))
  obtain ⟨T₂, hT₂, e2⟩ := eventually_pair_mem hN hx₀ hq' h0' M c3
  -- the displacement
  have hθc : ContinuousAt θ x₀ := (continuousOn_of_isScSmooth (Y := ScBanach.const P) hθ).continuousAt (hN.mem_nhds hx₀)
  obtain ⟨C, hC⟩ := hΨ.disp _ hθB
  have e3 := hθc.eventually hC
  have e4 := hθc.eventually (hΨ.isOpen.mem_nhds hθB)
  set T := max (max (S₀ + 1) T₂) (T₁ + |C|) with hTdef
  have hT1 : 1 ≤ T := hT₂.trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨N₁, hN₁, hN₁o, hx₁⟩ := _root_.mem_nhds_iff.1 (inter_mem (hN.mem_nhds hx₀)
    (hiso.and (hev.and (e1.and (e2.and (e3.and e4))))))
  have hsub : N₁ ⊆ N := fun z hz => (hN₁ hz).1
  have hd := isScDomain_open hN₁o
  refine ⟨T, hT1, N₁, hN₁o, hx₁, ?_⟩
  have res : ∀ {Y : ScBanach} {f : X 0 → Y 0}, IsScSmooth N f → IsScSmooth N₁ f := fun h =>
    IsScSmooth.of_subset hd hsub h
  have pb : ∀ y : nodalPts α.dom, ∀ z ∈ N₁, ∀ s t, formBlock (w z) y (s, t + 1) = formBlock (w z) y (s, t) :=
    fun y z _ s t => formBlock_periodic _ _ _ _
  have key := isScCyl_neckTransition hβ hβ' (U := N₁) hd hk2 hk3 (a := fun z => (gl (q z)).1 (nodeOf x))
    (a' := fun z => (gl (q' z)).1 (nodeOf x')) (θ := θ) (res (isScSmooth_glAt hN hq _))
    (fun z _ => (gl (q z)).2 _) (res (isScSmooth_glAt hN hq' _)) (fun z _ => (gl (q' z)).2 _) (res hθ)
    (fun z hz => (hN₁ hz).2.2.2.2.2.2) hΨ
    (c := fun z => D.A.neckPairConst (D.secOf (q z).1) x) (c' := fun z => D'.A.neckPairConst (D'.secOf (q' z).1) x')
    (isScSmooth_neckPairConst D.centre hd (res (isScSmooth_incE hN hq)) x)
    (isScSmooth_neckPairConst D'.centre hd (res (isScSmooth_incE hN hq')) x')
    (isScCyl_neckPairRem D.centre hd (res (isScSmooth_incE hN hq)) x)
    (isScCyl_neckPairRem D.centre hd (res (isScSmooth_incE hN hq)) (partner x))
    (isScCyl_neckPairRem D'.centre hd (res (isScSmooth_incE hN hq')) x')
    (isScCyl_neckPairRem D'.centre hd (res (isScSmooth_incE hN hq')) (partner x'))
    (fun z _ s t => neckPairRem_periodic _ _ _) (fun z _ s t => neckPairRem_periodic _ _ _)
    (fun z _ s t => neckPairRem_periodic _ _ _) s1 s2 s3
    (F₁ := fun z => formBlock (w z) x) (F₂ := fun z p => -formBlock (w z) (partner x) p)
    ((hw x).restrict hd hsub) ((hw (partner x)).restrict hd hsub).neg (pb x)
    (fun z hz s t => congrArg Neg.neg (pb (partner x) z hz s t)) M (cbdd_translate cbdd_step T)
  refine key.congr fun z hz => funext fun p => ?_
  obtain ⟨hzN, ⟨Φ, hΦ1, hΦ2⟩, b1, ⟨b2, b2'⟩, ⟨b3, b3'⟩, b4, b5⟩ := hN₁ hz
  have hdisp := abs_le.1 (b4 p)
  rcases lt_or_ge p.1 T with hp | hp
  · simp only [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hp.le), zero_smul]
  have hp1 : 1 ≤ p.1 := hT1.trans hp
  have hpS : S₀ < p.1 := by
    have := (le_max_left _ _).trans ((le_max_left _ _).trans hp); linarith
  have hpT₂ : T₂ ≤ p.1 := (le_max_right _ _).trans ((le_max_left _ _).trans hp)
  have hpT₁ : T₁ ≤ (Ψ (θ z, p)).1 := by
    have := (le_max_right _ _).trans hp
    linarith [le_abs_self C, hdisp.1]
  have hσ1 : 1 ≤ (Ψ (θ z, p)).1 := hT₁.trans hpT₁
  congr 1
  by_cases hfar : (gl (q' z)).toPlumbing.at' x' ≠ 0 ∧ neckLen (q' z) x' / 2 + 1 ≤ p.1
  · -- far out both sides vanish
    obtain ⟨n0, hfar⟩ := hfar
    have n1 := at_ne_zero_iff.1 n0
    obtain ⟨hd1, hch⟩ := neckPt_mem_disk (D := D') (x := x') (by linarith : 0 < p.1)
    have k1 := nval_of_fixed_far D'.isGluingData hβ' D'.centre.smooth D'.centre.sep
      (D'.isForm_formOf J (w' z)) (hatUnglue_of_mem_hatFibre (hw' z hzN)) n0 hd1 (D'.A.neckPt_ne (by linarith))
      (by rw [hch, radius_expPolar, radius_at n0]; exact hfar)
    rw [nval_neckPt _ x' (by linarith)] at k1
    rw [k1, if_neg n1]
    change F3 (β' (p.1 - neckLen (q' z) x' / 2)) • _ = _
    rw [cutoff_eq_zero hβ' (by linarith), F3_zero, zero_smul]
  have hn : (gl (q' z)).toPlumbing.at' x' ≠ 0 → p.1 < neckLen (q' z) x' / 2 + 1 := fun h => by
    by_contra h'; exact hfar ⟨h, not_lt.1 h'⟩
  have hM' : ((M₀ : ℕ) : ℝ) + 1 = (M : ℕ) := by rw [hM]; push_cast; ring
  have hM1 : (1 : ℝ) ≤ (M : ℕ) := by rw [← hM']; linarith [Nat.cast_nonneg (α := ℝ) M₀]
  have hσ2 : (gl (q z)).toPlumbing.at' x ≠ 0 → (Ψ (θ z, p)).1 ≤ neckLen (q z) x / 2 + M ∧
      M + 1 ≤ neckLen (q z) x / 2 := fun h =>
    ⟨((b1 p hpS fun h => by linarith [hn h]).1 h).trans (by linarith), b2 h⟩
  have r1 := pair_on_neck (q := q z) (x := x) (M := M) (p := Ψ (θ z, p)) (by linarith)
    fun h => ⟨(hσ2 h).1, by linarith [hσ2 h]⟩
  have r2 := pair_on_neck (q := q' z) (x := x') (M := M) (p := p) (by linarith)
    fun h => ⟨by linarith [hn h], by linarith [b3 h]⟩
  obtain ⟨u1, u2, u3⟩ := b2' _ hpT₁ fun h => (hσ2 h).1
  have u4 := b3' p hpT₂ fun h => by linarith [hn h]
  rw [← r1] at u1 u2 u3
  rw [← r2] at u4
  have v1 : gmap (q z) (D.A.neckPt x (Ψ (θ z, p))) ∈ (D.A.neckQ x).source :=
    gmap_neck_mem_source (by linarith) fun h => by linarith [hσ2 h]
  have v2 : gmap (q' z) (D'.A.neckPt x' p) ∈ (D'.A.neckQ x').source :=
    gmap_neck_mem_source (by linarith) fun h => by linarith [hn h, b3 h]
  have fin := formVal_transition (q := q z) (q' := q' z) (x := x) (x' := x') (p := p) hT hT' hU' (hw' z hzN) Φ
    ((pullbackForm_eq_iff Φ.φ).1 hΦ2) (σ := fun y => Ψ (θ z, y)) (M := M) (by omega) hp1
    (fun h => ⟨hn h, b3 h⟩) hσ1 hσ2
    ((hΨ.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p) (by
      have o1 : ∀ᶠ t : ℝ × ℝ in 𝓝 p, S₀ < t.1 := continuousAt_fst.eventually (lt_mem_nhds hpS)
      have o2 : ∀ᶠ t : ℝ × ℝ in 𝓝 p, (gl (q' z)).toPlumbing.at' x' ≠ 0 → t.1 < neckLen (q' z) x' / 2 + 2 := by
        by_cases h : (gl (q' z)).toPlumbing.at' x' = 0
        · exact Eventually.of_forall fun _ h' => absurd h h'
        · exact (continuousAt_fst.eventually (gt_mem_nhds (by linarith [hn h] :
            p.1 < neckLen (q' z) x' / 2 + 2))).mono fun _ h _ => h
      filter_upwards [o1, o2] with t w1 w2
      exact (b1 t w1 w2).2.trans (hΦ1 _).symm) (χ := χ) (Φ₁ := Φ₁) (Φ₂ := Φ₂) (Φ₃ := Φ₃)
    (fun e => (u1 _ _ v1 rfl).2.2 e) (fun e => (u2 _ _ v1 rfl).2.2 e) (fun e => (u4 _ _ v2 rfl).2.2 e)
  rw [fin]
  split_ifs with h
  · rw [one_smul]; rfl
  · rfl

/-- **Proposition 3.39, the solution `ξ'` in the necks**: the blocks of `ξ'(z)` depend sc-smoothly on `z`, if this holds
for the blocks of `ξ(z)` in the necks and for `ξ'(z)` near the points which are not nodal. -/
theorem exists_isScCyl_neckBlock (hg : (gl (q' x₀)).toPlumbing.at' x' = 0 → ∃ x, IsNeckGerm N id q q' g x₀ x' x)
    (hw : ∀ y, IsScCyl ε e0 emono k N fun z => neckBlock D.A y (D.formOf J (w z)))
    (hF : ∀ y ∉ nodalPts α'.dom, SurfFormAt k ε e0 emono (fun _ => α'.u) (fun z => D'.formOf J (w' z)) x₀ y) :
    ∃ N₁ : Set (X 0), IsOpen N₁ ∧ x₀ ∈ N₁ ∧ IsScCyl ε e0 emono k N₁ fun z => neckBlock D'.A x' (D'.formOf J (w' z)) := by
  -- the part for large `s`
  obtain ⟨T, hT1, N₁, hN₁, hx₁, h1⟩ : ∃ T : ℝ, 1 ≤ T ∧ ∃ N₁ : Set (X 0), IsOpen N₁ ∧ x₀ ∈ N₁ ∧
      IsScCyl ε e0 emono k N₁ fun z p => Real.smoothTransition (p.1 - T) • D'.A.formVal (D'.formOf J (w' z)) x' p := by
    by_cases h0' : (gl (q' x₀)).toPlumbing.at' x' = 0
    · obtain ⟨x, hx⟩ := hg h0'
      exact exists_isScCyl_neck_end hN hx₀ hq hq' hk2 hk3 hT hT' hU hU' hw' hiso h0' hx hw
    · have n1 := at_ne_zero_iff.1 h0'
      have hc : ContinuousAt (fun z => (gl (q' z)).1 (nodeOf x')) x₀ :=
        (continuousOn_of_isScSmooth (Y := ScBanach.const ℂ) (isScSmooth_glAt hN hq' _)).continuousAt (hN.mem_nhds hx₀)
      have hl := ContinuousAt.comp (g := glLength) (f := fun z => (gl (q' z)).1 (nodeOf x')) (x := x₀)
        (continuousAt_glLength n1) hc
      set T := max 1 (glLength ((gl (q' x₀)).1 (nodeOf x')) / 2 + 2) with hTd
      obtain ⟨N₁, hN₁, hN₁o, hx₁⟩ := _root_.mem_nhds_iff.1 (inter_mem (hN.mem_nhds hx₀)
        ((hc.eventually (isOpen_ne.mem_nhds n1)).and (hl.eventually (gt_mem_nhds (lt_add_one _)))))
      refine ⟨T, le_max_left _ _, N₁, hN₁o, hx₁, ?_⟩
      refine (isScCyl_zero (isScDomain_open hN₁o)).congr fun z hz => funext fun p => ?_
      obtain ⟨hzN, b1, b2⟩ := hN₁ hz
      rcases le_or_gt p.1 T with hp | hp
      · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hp), zero_smul]
      have hp0 : 0 < p.1 := by linarith [le_max_left 1 (glLength ((gl (q' x₀)).1 (nodeOf x')) / 2 + 2)]
      have n0 : (gl (q' z)).toPlumbing.at' x' ≠ 0 := at_ne_zero_iff.2 b1
      obtain ⟨hd1, hch⟩ := neckPt_mem_disk (D := D') (x := x') hp0
      have b2' : neckLen (q' z) x' < glLength ((gl (q' x₀)).1 (nodeOf x')) + 1 := b2
      have k1 := nval_of_fixed_far D'.isGluingData hβ' D'.centre.smooth D'.centre.sep
        (D'.isForm_formOf J (w' z)) (hatUnglue_of_mem_hatFibre (hw' z hzN)) n0 hd1 (D'.A.neckPt_ne hp0.le)
        (by
          rw [hch, radius_expPolar, radius_at n0]
          linarith [le_max_right 1 (glLength ((gl (q' x₀)).1 (nodeOf x')) / 2 + 2)])
      rw [nval_neckPt _ x' hp0.le] at k1
      rw [k1, smul_zero]
  -- the compact part
  obtain ⟨N₂, hN₂, hx₂, h2⟩ := exists_isScCyl_neck_compact (A := D'.A) hk2 hk3 D'.centre.smooth hF D'.centre.sep x'
    (a := 0) (c := T + 1) le_rfl
    (b := fun s => Real.smoothTransition s * (1 - Real.smoothTransition (s - T)))
    (Real.smoothTransition.contDiff.mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))) fun s hs => by
      rcases not_and_or.1 hs with h | h
      · rw [Real.smoothTransition.zero_of_nonpos (not_le.1 h).le, zero_mul]
      · rw [Real.smoothTransition.one_of_one_le (x := s - T) (by linarith [not_le.1 h]), sub_self, mul_zero]
  have hd := isScDomain_open (X := X) (hN₁.inter hN₂)
  refine ⟨N₁ ∩ N₂, hN₁.inter hN₂, ⟨hx₁, hx₂⟩, ((h2.restrict hd inter_subset_right).add hd
    (h1.restrict hd inter_subset_left)).congr fun z _ => funext fun p => ?_⟩
  rw [neckBlock, ← add_smul]
  congr 1
  rcases le_or_gt p.1 T with hp | hp
  · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hp)]; ring
  · rw [Real.smoothTransition.one_of_one_le (hT1.trans hp.le)]; ring

end GoodData

end GWMemoir.General
