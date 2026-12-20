import GWMemoir.P1BunT3

/-!
# Fibre parts into the trivial bundle from ambient fibre maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98,
Proposition 3.39, with Lemma 3.17 and Theorem 2.55 for the fibres), read through the 2021 book,
Definitions 2.6.4–2.6.8 (strong bundle charts, the pull-back of Proposition 2.6.8).

The bundles of the nodal charts of `P1GData2` (`N_{s,j}`, `T_j`, `C_{s,j}`) are all of the form
`p1bgBundle hO o₀ DB`: `K = {(u, ζ) | u ∈ O, P_{u₁} ζ = ζ} ⊂ (V ⊕ W) ⊕ X` over the retract
`O ⊂ V ⊕ W`, with one chart (the inclusion).  The bundle of the smooth chart is the trivial bundle
`cpB Ψ E F`, the pull-back of `E₀ ◁ F` along the constant map `O_sm → E₀`.  Over a base map
`τ : O → O_sm` with inverse `σ`, the maps

* `p1bt4Fwd τ A : k ↦ (τ(p k), (0, A(k)))`, for `A : (V ⊕ W) ⊕ X → F`;
* `p1bt4Inv σ B : (z, (0, w)) ↦ (σ(z), B(σ(z), w))`, for `B : (V ⊕ W) ⊕ F → X` with
  `P_{u₁} B(u, w) = B(u, w)` on `O`,

are read in the charts of the two bundles (the pulled-back charts `Φ_f(z, y) = (ψ(z), pr_F y)` of
the trivial bundle) as `(u, ζ) ↦ (ψ(τ u), A(u, ζ))` and `(e, w) ↦ (σ̂(e), B(σ̂(e), w))`.

## Main results

* **`p1bt4_ofCharts`**: sc-smoothness on an open set from local chart readings alone;
* **`p1bt4_fwd0`**, **`p1bt4_inv0`**: `p1bt4Fwd` is sc-smooth on `P⁻¹(U)` when `τ` is sc-smooth
  on `U` and `A` is sc-smooth on `G₀ × X` (`G₀ ⊃ U` open); `p1bt4Inv` likewise over `U'`;
* **`p1bt4_diffeo0`**: with `B(u, A(u, ζ)) = ζ` and `A(u, B(u, w)) = w` over `U`, they are inverse
  sc-diffeomorphisms `P⁻¹(U) → P⁻¹(U')`;
* **`p1bt4_fwd1`**, **`p1bt4_inv1`**: the maps `p1bt4Fwd1`, `p1bt4Inv1` of the `[1]`-parts are
  sc-smooth when `A`, `B` restrict to sc-smooth `A₁ : (V ⊕ W) ⊕ X¹ → F¹`, `B₁ : (V ⊕ W) ⊕ F¹ → X¹`
  over `G₀`;
* **`p1bt4_fibPart`**: all of this together is `P1BtFibPart (p1bgBundle hO o₀ DB) (cpB Ψ E F)
  (p1bt4Fwd τ A) U U'`, the field `fib` of `P1Bt3Chart` once the nodal fibre transport is
  written as `(u, ζ) ↦ A(u, ζ)`; `p1bt4_fibPart_nil` is a witness for its hypotheses.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle

noncomputable section

namespace GWMemoir

section Charts

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {PY : MPolyfold Y}

/-- **Sc-smoothness on an open set from local chart readings** (the continuity on `U` follows
from the readings). -/
theorem p1bt4_ofCharts {f : X → Y} {U : Set X} (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ (φ : MChart X) (ψ : MChart Y) (V : Set X), PX.IsChart φ ∧ PY.IsChart ψ ∧
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∩ φ.source ∧ MapsTo f V ψ.source ∧
      IsScSmoothRetractMap φ.model.E φ.model.C (φ '' V) ψ.model.E ψ.model.C ψ.model.O
        (ψ ∘ f ∘ φ.symm)) :
    PX.IsScSmoothOn PY f U := by
  refine MPolyfold.IsScSmoothOn.of_exists_charts hU (fun x hx => ?_) h
  obtain ⟨φ, ψ, V, -, -, hV, hxV, hVU, hmaps, hsm⟩ := h x hx
  have hVφ : V ⊆ φ.source := fun z hz => (hVU hz).2
  have h1 : ContinuousOn (ψ.symm ∘ (ψ ∘ f ∘ φ.symm) ∘ φ) V :=
    (ψ.continuousOn_invFun.comp (hsm.continuousOn (φ.isScRetract_image hVφ hV))
      fun _ hz => by
        obtain ⟨z', hz', rfl⟩ := hz
        change ψ (f (φ.symm (φ z'))) ∈ ψ.model.O
        rw [φ.symm_apply_apply (hVφ hz')]
        exact ψ.mapsTo_model _ (hmaps hz')).comp
      (φ.continuousOn_toFun.mono hVφ) fun z hz => ⟨z, hz, rfl⟩
  have h2 : ContinuousOn f V := h1.congr fun z hz => by
    simp only [Function.comp_apply, φ.symm_apply_apply (hVφ hz), ψ.symm_apply_apply (hmaps hz)]
  exact (h2.continuousAt (hV.mem_nhds hxV)).continuousWithinAt

end Charts

section Amb

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O)
  (o₀ : O) {Φ : P1FibFam V} (DB : P1BgBase O Φ)
  {Cat : GroupoidalCategory.{1}} (Ψ : Cat.Uniformizer) (E F : ScBanach)

/-- **The bundle map into the trivial bundle**: `k ↦ (τ(p k), (0, A(k)))`. -/
def p1bt4Fwd (τ : ULift.{1} O → Ψ.O) (A : (parDom V W) 0 × Φ.X 0 → F 0)
    (k : P1bgY (O := O) Φ) : cpK Ψ E F :=
  ⟨(τ (p1bgP Φ k), (lmPt, A k.down.1)), rfl⟩

/-- **The bundle map out of the trivial bundle**: `(z, (0, w)) ↦ (σ(z), B(σ(z), w))`. -/
def p1bt4Inv (σ : Ψ.O → ULift.{1} O) (B : (parDom V W) 0 × F 0 → Φ.X 0)
    (hBK : ∀ u ∈ O, ∀ w, Φ.P u.1 0 (B (u, w)) = B (u, w)) (y : cpK Ψ E F) :
    P1bgY (O := O) Φ :=
  ULift.up ⟨((σ y.1.1).down.1, B ((σ y.1.1).down.1, y.1.2.2)), (σ y.1.1).down.2,
    hBK _ (σ y.1.1).down.2 _⟩

variable {Ψ E F}

lemma p1bt4_relOpen {X : ScBanach} {G₀ : Set ((parDom V W) 0)} (hG₀ : IsOpen G₀) :
    IsRelOpenInQuadrant ((parDom V W).prod X) ((univ ×ˢ univ) ×ˢ univ) (G₀ ×ˢ univ) := by
  rw [univ_prod_univ, univ_prod_univ]
  exact relOpen_of_isOpen (hG₀.prod isOpen_univ)

lemma p1bt4_chartN_symm {k : P1bgY (O := O) Φ} :
    ((p1bgChart hO o₀ DB).toMChart (p1bgBundle hO o₀ DB).continuous).symm k.down.1 = k := by
  have h := ((p1bgChart hO o₀ DB).toMChart (p1bgBundle hO o₀ DB).continuous).symm_apply_apply
    (x := k) (mem_univ _)
  exact h

lemma p1bt4_chartO_symm {k : P1bgY (O := O) Φ} :
    (saURetractChart hO o₀).symm k.down.1.1 = p1bgP Φ k := by
  have h := (saURetractChart hO o₀).symm_apply_apply (x := p1bgP Φ k) (mem_univ _)
  exact h

/-- **The forward bundle map is sc-smooth on `[0]`.** -/
theorem p1bt4_fwd0 {τ : ULift.{1} O → Ψ.O} {U : Set (ULift.{1} O)}
    (hτ : (saUPolyR hO o₀).IsScSmoothOn Ψ.P τ U) {G₀ : Set ((parDom V W) 0)} (hG₀ : IsOpen G₀)
    (hUG : ∀ x ∈ U, x.down.1 ∈ G₀) {A : (parDom V W) 0 × Φ.X 0 → F 0}
    (hA : IsScSmooth (E := (parDom V W).prod Φ.X) (F := F) (G₀ ×ˢ univ) A) :
    (p1bgBundle hO o₀ DB).toMPolyfold0.IsScSmoothOn (cpB Ψ E F).toMPolyfold0
      (p1bt4Fwd Ψ E F τ A) (p1bgP Φ ⁻¹' U) := by
  have hU := hτ.isOpen
  have hPc := continuous_p1bgP (O := O) Φ
  have hAc : ContinuousOn A (G₀ ×ˢ univ) := (hA 0).continuousOn_base
  have hval : Continuous fun k : P1bgY (O := O) Φ => (k.down : (parDom V W) 0 × Φ.X 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  refine MPolyfold.IsScSmoothOn.of_exists_charts (hU.preimage hPc) ?_ fun k hk => ?_
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact ContinuousOn.prodMk (hτ.continuousOn.comp hPc.continuousOn fun _ h => h)
      (continuousOn_const.prodMk (hAc.comp hval.continuousOn fun k' hk' =>
        ⟨hUG _ hk', mem_univ _⟩))
  obtain ⟨⟨c, ψ, hψ, hmaps, RZ, hRZ, hsm⟩, hd, hz⟩ :=
    PullbackChartData.exists_mem_atlas (iaBundle E F) (cp_isScSmoothMap_f Ψ E)
      (p1bt4Fwd Ψ E F τ A k)
  obtain rfl := mem_singleton_iff.1 hd
  have hmem := (iaBundle E F).toChart_mem_pullback_atlas (cp_isScSmoothMap_f Ψ E)
    (d := ⟨_, ψ, hψ, hmaps, RZ, hRZ, hsm⟩) hd (p1bt4Fwd Ψ E F τ A k)
  have hVbo : IsOpen (U ∩ τ ⁻¹' ψ.source) :=
    hτ.continuousOn.isOpen_inter_preimage hU ψ.isOpen_source
  have hVo : IsOpen (p1bgP Φ ⁻¹' (U ∩ τ ⁻¹' ψ.source)) := hVbo.preimage hPc
  refine ⟨(p1bgChart hO o₀ DB).toMChart (p1bgBundle hO o₀ DB).continuous, _,
    p1bgP Φ ⁻¹' (U ∩ τ ⁻¹' ψ.source),
    (p1bgBundle hO o₀ DB).isChart_toMChart (mem_singleton _),
    (cpB Ψ E F).isChart_toMChart hmem, hVo, ⟨hk, hz⟩, fun k' hk' => ⟨hk'.1, mem_univ _⟩,
    fun k' hk' => hk'.2, ?_⟩
  -- the reading in the charts
  have hbase := hτ.smooth (saURetractChart hO o₀) ψ ((saUPolyR hO o₀).isChart_of_mem
    (mem_singleton _)) hψ _ hVbo (fun x hx => ⟨hx.1, mem_univ _⟩) fun x hx => hx.2
  have hretV := ((p1bgChart hO o₀ DB).toMChart (p1bgBundle hO o₀ DB).continuous).isScRetract_image
    (fun _ _ => mem_univ _) hVo
  have hretB := (saURetractChart hO o₀).isScRetract_image (fun _ _ => mem_univ _) hVbo
  have hfst := (ScBanach.prodFstOp (parDom V W) Φ.X).isScSmoothRetractMap hretV
    (C₁ := univ ×ˢ univ) (O₁ := saURetractChart hO o₀ '' (U ∩ τ ⁻¹' ψ.source)) (by
      rintro _ ⟨k', hk', rfl⟩
      exact ⟨p1bgP Φ k', hk', rfl⟩)
  have h1 := hbase.comp hfst hretB
  have h2 : IsScSmoothRetractMap ((parDom V W).prod Φ.X) ((univ ×ˢ univ) ×ˢ univ)
      ((p1bgChart hO o₀ DB).toMChart (p1bgBundle hO o₀ DB).continuous ''
        (p1bgP Φ ⁻¹' (U ∩ τ ⁻¹' ψ.source))) F univ univ A :=
    hA.isScSmoothRetractMap_of_subset (p1bt4_relOpen hG₀) (by
      rintro _ ⟨k', hk', rfl⟩
      exact ⟨hUG _ hk'.1, mem_univ _⟩) (mapsTo_univ _ _)
  have heq : ∀ k' : P1bgY (O := O) Φ,
      scPair ((ψ ∘ τ ∘ (saURetractChart hO o₀).symm) ∘
        (ScBanach.prodFstOp (parDom V W) Φ.X 0)) A k'.down.1 =
        (PullbackChartData.toChart ⟨_, ψ, hψ, hmaps, RZ, hRZ, hsm⟩ (p1bt4Fwd Ψ E F τ A k))
          (p1bt4Fwd Ψ E F τ A k') := by
    intro k'
    refine Prod.ext ?_ rfl
    change ψ (τ ((saURetractChart hO o₀).symm k'.down.1.1)) = ψ (τ (p1bgP Φ k'))
    rw [p1bt4_chartO_symm]
  refine (IsScSmoothRetractMap.scPair h1 h2 (C' := _) (O' := _) ?_).congr ?_
  · rintro _ ⟨k', hk', rfl⟩
    have hs : p1bt4Fwd Ψ E F τ A k' ∈ (PullbackChartData.toChart
        ⟨_, ψ, hψ, hmaps, RZ, hRZ, hsm⟩ (p1bt4Fwd Ψ E F τ A k)).toPartialEquiv.source := hk'.2
    have := ((PullbackChartData.toChart ⟨_, ψ, hψ, hmaps, RZ, hRZ, hsm⟩
      (p1bt4Fwd Ψ E F τ A k)).toMChart (cpB Ψ E F).continuous).mapsTo_model _ hs
    exact (congrArg (· ∈ _) (heq k')).mpr this
  · rintro _ ⟨k', hk', rfl⟩
    refine (heq k').trans ?_
    change _ = (PullbackChartData.toChart ⟨_, ψ, hψ, hmaps, RZ, hRZ, hsm⟩ (p1bt4Fwd Ψ E F τ A k))
      (p1bt4Fwd Ψ E F τ A (((p1bgChart hO o₀ DB).toMChart
        (p1bgBundle hO o₀ DB).continuous).symm k'.down.1))
    rw [p1bt4_chartN_symm]

lemma p1bt4_retract_target {E₁ E₂ : ScBanach} {C₁ O₁ : Set (E₁ 0)} {C₂ O₂ O₃ : Set (E₂ 0)}
    {f : E₁ 0 → E₂ 0} (h : IsScSmoothRetractMap E₁ C₁ O₁ E₂ C₂ O₂ f) (hm : MapsTo f O₁ O₃) :
    IsScSmoothRetractMap E₁ C₁ O₁ E₂ C₂ O₃ f :=
  ⟨hm, h.comp_isScSmooth⟩

/-- The projection of the trivial bundle. -/
abbrev p1bt4P : cpK Ψ E F → Ψ.O :=
  pullbackProj (LocalBundle.proj (U := (univ : Set (E 0))) (F := F)) (cpF Ψ E)

/-- **The inverse bundle map is sc-smooth on `[0]`.** -/
theorem p1bt4_inv0 {σ : Ψ.O → ULift.{1} O} {U' : Set Ψ.O}
    (hσ : Ψ.P.IsScSmoothOn (saUPolyR hO o₀) σ U') {G₀ : Set ((parDom V W) 0)} (hG₀ : IsOpen G₀)
    (hσG : ∀ z ∈ U', (σ z).down.1 ∈ G₀) {B : (parDom V W) 0 × F 0 → Φ.X 0}
    (hBK : ∀ u ∈ O, ∀ w, Φ.P u.1 0 (B (u, w)) = B (u, w))
    (hB : IsScSmooth (E := (parDom V W).prod F) (F := Φ.X) (G₀ ×ˢ univ) B) :
    (cpB Ψ E F).toMPolyfold0.IsScSmoothOn (p1bgBundle hO o₀ DB).toMPolyfold0
      (p1bt4Inv Ψ E F σ B hBK) (p1bt4P ⁻¹' U') := by
  have hU' := hσ.isOpen
  have hPc : Continuous (p1bt4P (Ψ := Ψ) (E := E) (F := F)) := continuous_pullbackProj _ _
  have hBc : ContinuousOn B (G₀ ×ˢ univ) := (hB 0).continuousOn_base
  have hu : ContinuousOn (fun y : cpK Ψ E F => (σ y.1.1).down.1) (p1bt4P ⁻¹' U') :=
    (continuous_subtype_val.comp continuous_uliftDown).comp_continuousOn
      (hσ.continuousOn.comp hPc.continuousOn fun _ h => h)
  have hw : Continuous fun y : cpK Ψ E F => y.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  refine MPolyfold.IsScSmoothOn.of_exists_charts (hU'.preimage hPc) ?_ fun y hy => ?_
  · refine continuous_uliftUp.comp_continuousOn ?_
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact hu.prodMk (hBc.comp (hu.prodMk hw.continuousOn) fun y hy => ⟨hσG _ hy, mem_univ _⟩)
  obtain ⟨⟨c, ψ, hψ, hmaps, RZ, hRZ, hsm⟩, hd, hz⟩ :=
    PullbackChartData.exists_mem_atlas (iaBundle E F) (cp_isScSmoothMap_f Ψ E) y
  obtain rfl := mem_singleton_iff.1 hd
  have hmem := (iaBundle E F).toChart_mem_pullback_atlas (cp_isScSmoothMap_f Ψ E)
    (d := ⟨_, ψ, hψ, hmaps, RZ, hRZ, hsm⟩) hd y
  have hVbo : IsOpen (U' ∩ ψ.source) := hU'.inter ψ.isOpen_source
  have hVo : IsOpen (p1bt4P ⁻¹' (U' ∩ ψ.source)) := hVbo.preimage hPc
  have hVs : p1bt4P ⁻¹' (U' ∩ ψ.source) ⊆
      ((PullbackChartData.toChart ⟨_, ψ, hψ, hmaps, RZ, hRZ, hsm⟩ y).toMChart
        (cpB Ψ E F).continuous).source := fun q hq => hq.2
  refine ⟨_, (p1bgChart hO o₀ DB).toMChart (p1bgBundle hO o₀ DB).continuous,
    p1bt4P ⁻¹' (U' ∩ ψ.source), (cpB Ψ E F).isChart_toMChart hmem,
    (p1bgBundle hO o₀ DB).isChart_toMChart (mem_singleton _), hVo, ⟨hy, hz⟩,
    fun q hq => ⟨hq.1, hq.2⟩, fun _ _ => mem_univ _, ?_⟩
  have hbase := hσ.smooth ψ (saURetractChart hO o₀) hψ ((saUPolyR hO o₀).isChart_of_mem
    (mem_singleton _)) _ hVbo (fun z hz => ⟨hz.1, hz.2⟩) fun _ _ => mem_univ _
  have hretV := ((PullbackChartData.toChart ⟨_, ψ, hψ, hmaps, RZ, hRZ, hsm⟩ y).toMChart
    (cpB Ψ E F).continuous).isScRetract_image hVs hVo
  have hretB := ψ.isScRetract_image (fun _ hz => hz.2) hVbo
  have hfst := (ScBanach.prodFstOp ψ.model.E F).isScSmoothRetractMap hretV
    (C₁ := ψ.model.C) (O₁ := ψ '' (U' ∩ ψ.source)) (by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨q.1.1, hq, rfl⟩)
  have h1 := p1bt4_retract_target (hbase.comp hfst hretB) (O₃ := O ∩ G₀) (by
    rintro _ ⟨q, hq, rfl⟩
    change (saURetractChart hO o₀ (σ (ψ.symm (ψ q.1.1)))) ∈ O ∩ G₀
    rw [ψ.symm_apply_apply (x := q.1.1) hq.2]
    exact ⟨(σ q.1.1).down.2, hσG _ hq.1⟩)
  have hsnd := (ScBanach.prodSndOp ψ.model.E F).isScSmoothRetractMap hretV
    (C₁ := univ) (O₁ := univ) (mapsTo_univ _ _)
  have h12 := IsScSmoothRetractMap.scPair h1 hsnd (C' := (univ ×ˢ univ) ×ˢ univ)
    (O' := (O ∩ G₀) ×ˢ univ) fun _ hp => ⟨h1.mapsTo hp, mem_univ _⟩
  have hBs : IsScSmooth (E := (parDom V W).prod F) (F := (parDom V W).prod Φ.X) (G₀ ×ˢ univ)
      (scPair (ScBanach.prodFstOp (parDom V W) F 0) B) :=
    IsScSmooth.scPair (p1bt4_relOpen hG₀).isScDomain
      ((ScBanach.prodFstOp (parDom V W) F).isScSmooth (p1bt4_relOpen hG₀).isScDomain) hB
  have hBB := hBs.isScSmoothRetractMap_of_subset (p1bt4_relOpen hG₀)
    (C' := (univ ×ˢ univ) ×ˢ univ) (O' := p1bgK (O := O) (Φ := Φ))
    (O := (O ∩ G₀) ×ˢ univ)
    (show (O ∩ G₀) ×ˢ (univ : Set (F 0)) ⊆ G₀ ×ˢ univ from fun p hp => ⟨hp.1.2, mem_univ _⟩)
    (show MapsTo (scPair (ScBanach.prodFstOp (parDom V W) F 0) B) ((O ∩ G₀) ×ˢ univ)
      (p1bgK (O := O) (Φ := Φ)) from fun p hp => ⟨hp.1.1, hBK _ hp.1.1 _⟩)
  have hretOG : IsScRetract ((parDom V W).prod F) ((univ ×ˢ univ) ×ˢ univ) ((O ∩ G₀) ×ˢ univ) :=
    (proposition_2_3_1_one hO hG₀).prod (isScRetract_univ F)
  have hcomp := hBB.comp h12 hretOG
  have heq : ∀ q ∈ p1bt4P ⁻¹' (U' ∩ ψ.source),
      (scPair (ScBanach.prodFstOp (parDom V W) F 0) B ∘
        scPair ((saURetractChart hO o₀ ∘ σ ∘ ψ.symm) ∘ ScBanach.prodFstOp ψ.model.E F 0)
          (ScBanach.prodSndOp ψ.model.E F 0)) ((ψ q.1.1, q.1.2.2) : ψ.model.E 0 × F 0) =
        (p1bgChart hO o₀ DB) (p1bt4Inv Ψ E F σ B hBK q) := by
    intro q hq
    change ((saURetractChart hO o₀ (σ (ψ.symm (ψ q.1.1)))),
      B ((saURetractChart hO o₀ (σ (ψ.symm (ψ q.1.1)))), q.1.2.2)) = _
    rw [ψ.symm_apply_apply (x := q.1.1) hq.2]
    rfl
  refine (p1bt4_retract_target hcomp ?_).congr ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact (congrArg (· ∈ _) (heq q hq)).mpr
      (((p1bgChart hO o₀ DB).toMChart (p1bgBundle hO o₀ DB).continuous).mapsTo_model _
        (mem_univ _))
  · rintro _ ⟨q, hq, rfl⟩
    refine (heq q hq).trans ?_
    change _ = (p1bgChart hO o₀ DB) (p1bt4Inv Ψ E F σ B hBK
      (((PullbackChartData.toChart ⟨_, ψ, hψ, hmaps, RZ, hRZ, hsm⟩ y).toMChart
        (cpB Ψ E F).continuous).symm (ψ q.1.1, q.1.2.2)))
    have hs := MChart.symm_apply_apply ((PullbackChartData.toChart
      ⟨_, ψ, hψ, hmaps, RZ, hRZ, hsm⟩ y).toMChart (cpB Ψ E F).continuous) (hVs hq)
    exact congrArg (fun q' => (p1bgChart hO o₀ DB) (p1bt4Inv Ψ E F σ B hBK q')) hs.symm

/-- **On `[0]` the two bundle maps are inverse sc-diffeomorphisms** `P⁻¹(U) → P⁻¹(U')`, over an
sc-diffeomorphism `τ : U → U'` with inverse `σ`, when `A`, `B` are sc-smooth on `G₀ × X`,
`G₀ × F` (`G₀` open, containing `U`) and inverse to each other on the fibres over `U`. -/
theorem p1bt4_diffeo0 {τ : ULift.{1} O → Ψ.O} {σ : Ψ.O → ULift.{1} O} {U : Set (ULift.{1} O)}
    {U' : Set Ψ.O} (hτ : (saUPolyR hO o₀).IsScDiffeoOn Ψ.P τ σ U U')
    {G₀ : Set ((parDom V W) 0)} (hG₀ : IsOpen G₀) (hUG : ∀ x ∈ U, x.down.1 ∈ G₀)
    {A : (parDom V W) 0 × Φ.X 0 → F 0}
    (hA : IsScSmooth (E := (parDom V W).prod Φ.X) (F := F) (G₀ ×ˢ univ) A)
    {B : (parDom V W) 0 × F 0 → Φ.X 0} (hBK : ∀ u ∈ O, ∀ w, Φ.P u.1 0 (B (u, w)) = B (u, w))
    (hB : IsScSmooth (E := (parDom V W).prod F) (F := Φ.X) (G₀ ×ˢ univ) B)
    (hBA : ∀ x ∈ U, ∀ ζ, Φ.P x.down.1.1 0 ζ = ζ → B (x.down.1, A (x.down.1, ζ)) = ζ)
    (hAB : ∀ x ∈ U, ∀ w, A (x.down.1, B (x.down.1, w)) = w) :
    (p1bgBundle hO o₀ DB).toMPolyfold0.IsScDiffeoOn (cpB Ψ E F).toMPolyfold0
      (p1bt4Fwd Ψ E F τ A) (p1bt4Inv Ψ E F σ B hBK) (p1bgP Φ ⁻¹' U) (p1bt4P ⁻¹' U') where
  isScSmoothOn := p1bt4_fwd0 hO o₀ DB hτ.isScSmoothOn hG₀ hUG hA
  isScSmoothOn_inv := p1bt4_inv0 hO o₀ DB hτ.isScSmoothOn_inv hG₀
    (fun z hz => hUG _ (hτ.mapsTo_inv hz)) hBK hB
  mapsTo _ hk := hτ.mapsTo hk
  mapsTo_inv _ hy := hτ.mapsTo_inv hy
  left_inv k hk := by
    have e : σ (τ (p1bgP Φ k)) = p1bgP Φ k := hτ.left_inv _ hk
    apply ULift.ext
    apply Subtype.ext
    change ((σ (τ (p1bgP Φ k))).down.1, B ((σ (τ (p1bgP Φ k))).down.1, A k.down.1)) = k.down.1
    rw [e]
    exact Prod.ext rfl (hBA _ hk _ k.down.2.2)
  right_inv y hy := by
    have e : τ (σ y.1.1) = y.1.1 := hτ.right_inv _ hy
    apply Subtype.ext
    change (τ (σ y.1.1), (lmPt, A ((σ y.1.1).down.1, B ((σ y.1.1).down.1, y.1.2.2)))) = y.1
    have hy' : σ y.1.1 ∈ U := hτ.mapsTo_inv hy
    rw [e, hAB _ hy']
    exact Prod.ext rfl (Prod.ext y.2.symm rfl)

/-! ### Level `[1]` -/

lemma p1bt4_memN {k : P1bgY (O := O) Φ} :
    k ∈ (p1bgBundle hO o₀ DB).oneSet ↔ k.down.1.2 ∈ range (Φ.X.toBase 1) :=
  (p1bgBundle hO o₀ DB).mem_oneSet_iff (c := p1bgChart hO o₀ DB) (mem_singleton _) (mem_univ _)

lemma p1bt4_memC {y : cpK Ψ E F} : y ∈ (cpB Ψ E F).oneSet ↔ y.1.2.2 ∈ range (F.toBase 1) :=
  (mem_oneSet_pullback_iff (B := iaBundle E F) (hf := cp_isScSmoothMap_f Ψ E) y).trans
    ((iaBundle E F).mem_oneSet_iff (c := LocalBundle.chart _ lmPt) (mem_singleton _)
      (mem_univ _))

variable (Ψ E F) in
/-- The zero of the fibre over `z` of the trivial bundle, as a point of `Y[1]`. -/
def p1bt4C1 (z : Ψ.O) : (cpB Ψ E F).One :=
  (cpB Ψ E F).oneMk ⟨(z, (lmPt, 0)), rfl⟩ (p1bt4_memC.2 ⟨0, map_zero _⟩)

/-- The zero of the fibre over `o₀`, as a point of `Y[1]`. -/
def p1bt4N1 : (p1bgBundle hO o₀ DB).One :=
  (p1bgBundle hO o₀ DB).oneMk (ULift.up ⟨(o₀.1, 0), o₀.2, map_zero _⟩)
    ((p1bt4_memN hO o₀ DB).2 ⟨0, map_zero _⟩)

variable (Ψ E F) in
open scoped Classical in
/-- **The forward bundle map on `[1]`** (`p1bt4Fwd` where it lands in `Y_{0,1}`). -/
def p1bt4Fwd1 (τ : ULift.{1} O → Ψ.O) (A : (parDom V W) 0 × Φ.X 0 → F 0)
    (y : (p1bgBundle hO o₀ DB).One) : (cpB Ψ E F).One :=
  if h : p1bt4Fwd Ψ E F τ A ((p1bgBundle hO o₀ DB).oneVal y) ∈ (cpB Ψ E F).oneSet then
    (cpB Ψ E F).oneMk _ h else p1bt4C1 Ψ E F (τ (ULift.up o₀))

variable (Ψ E F) in
open scoped Classical in
/-- **The inverse bundle map on `[1]`** (`p1bt4Inv` where it lands in `Y_{0,1}`). -/
def p1bt4Inv1 (σ : Ψ.O → ULift.{1} O) (B : (parDom V W) 0 × F 0 → Φ.X 0)
    (hBK : ∀ u ∈ O, ∀ w, Φ.P u.1 0 (B (u, w)) = B (u, w)) (y : (cpB Ψ E F).One) :
    (p1bgBundle hO o₀ DB).One :=
  if h : p1bt4Inv Ψ E F σ B hBK ((cpB Ψ E F).oneVal y) ∈ (p1bgBundle hO o₀ DB).oneSet then
    (p1bgBundle hO o₀ DB).oneMk _ h else p1bt4N1 hO o₀ DB

lemma p1bt4_fwd_mem {τ : ULift.{1} O → Ψ.O} {G₀ : Set ((parDom V W) 0)}
    {A : (parDom V W) 0 × Φ.X 0 → F 0} {A₁ : (parDom V W) 0 × Φ.X 1 → F 1}
    (hAA : ∀ u ∈ G₀, ∀ ζ, F.toBase 1 (A₁ (u, ζ)) = A (u, Φ.X.toBase 1 ζ))
    {k : P1bgY (O := O) Φ} (hk : k.down.1.1 ∈ G₀) (hk1 : k ∈ (p1bgBundle hO o₀ DB).oneSet) :
    p1bt4Fwd Ψ E F τ A k ∈ (cpB Ψ E F).oneSet ∧
      A k.down.1 = F.toBase 1 (A₁ (k.down.1.1, invFun (Φ.X.toBase 1) k.down.1.2)) := by
  have h1 := (p1bt4_memN hO o₀ DB).1 hk1
  have e : A k.down.1 = F.toBase 1 (A₁ (k.down.1.1, invFun (Φ.X.toBase 1) k.down.1.2)) := by
    rw [hAA _ hk, invFun_eq h1]
  exact ⟨p1bt4_memC.2 ⟨_, e.symm⟩, e⟩

lemma p1bt4_oneVal_fwd1 {τ : ULift.{1} O → Ψ.O} {G₀ : Set ((parDom V W) 0)}
    {A : (parDom V W) 0 × Φ.X 0 → F 0} {A₁ : (parDom V W) 0 × Φ.X 1 → F 1}
    (hAA : ∀ u ∈ G₀, ∀ ζ, F.toBase 1 (A₁ (u, ζ)) = A (u, Φ.X.toBase 1 ζ))
    {y : (p1bgBundle hO o₀ DB).One} (hy : ((p1bgBundle hO o₀ DB).oneVal y).down.1.1 ∈ G₀) :
    (cpB Ψ E F).oneVal (p1bt4Fwd1 hO o₀ DB Ψ E F τ A y) =
      p1bt4Fwd Ψ E F τ A ((p1bgBundle hO o₀ DB).oneVal y) := by
  unfold p1bt4Fwd1
  rw [dif_pos (p1bt4_fwd_mem hO o₀ DB hAA hy ((p1bgBundle hO o₀ DB).oneVal_mem y)).1]
  rfl

/-- **The forward bundle map is sc-smooth on `[1]`**, when its fibre part `A` restricts to an
sc-smooth `A₁ : (V ⊕ W) ⊕ X¹ → F¹` over `G₀`. -/
theorem p1bt4_fwd1 {τ : ULift.{1} O → Ψ.O} {U : Set (ULift.{1} O)}
    (hτ : (saUPolyR hO o₀).IsScSmoothOn Ψ.P τ U) {G₀ : Set ((parDom V W) 0)} (hG₀ : IsOpen G₀)
    (hUG : ∀ x ∈ U, x.down.1 ∈ G₀) {A : (parDom V W) 0 × Φ.X 0 → F 0}
    {A₁ : (parDom V W) 0 × Φ.X 1 → F 1}
    (hA₁ : IsScSmooth (E := (parDom V W).prod Φ.X.shift) (F := F.shift) (G₀ ×ˢ univ) A₁)
    (hAA : ∀ u ∈ G₀, ∀ ζ, F.toBase 1 (A₁ (u, ζ)) = A (u, Φ.X.toBase 1 ζ)) :
    (p1bgBundle hO o₀ DB).toMPolyfold1.IsScSmoothOn (cpB Ψ E F).toMPolyfold1
      (p1bt4Fwd1 hO o₀ DB Ψ E F τ A) ((p1bgP Φ ∘ (p1bgBundle hO o₀ DB).oneVal) ⁻¹' U) := by
  have hU := hτ.isOpen
  have hPc : Continuous (p1bgP Φ ∘ (p1bgBundle hO o₀ DB).oneVal) :=
    (continuous_p1bgP Φ).comp (p1bgBundle hO o₀ DB).continuous_oneVal
  have hval : ∀ y' ∈ (p1bgP Φ ∘ (p1bgBundle hO o₀ DB).oneVal) ⁻¹' U,
      (cpB Ψ E F).oneVal (p1bt4Fwd1 hO o₀ DB Ψ E F τ A y') =
        p1bt4Fwd Ψ E F τ A ((p1bgBundle hO o₀ DB).oneVal y') := fun y' hy' =>
    p1bt4_oneVal_fwd1 hO o₀ DB hAA (hUG _ hy')
  refine p1bt4_ofCharts (hU.preimage hPc) fun y hy => ?_
  obtain ⟨⟨c, ψ, hψ, hmaps, RZ, hRZ, hsm⟩, hd, hz⟩ :=
    PullbackChartData.exists_mem_atlas (iaBundle E F) (cp_isScSmoothMap_f Ψ E)
      (p1bt4Fwd Ψ E F τ A ((p1bgBundle hO o₀ DB).oneVal y))
  obtain rfl := mem_singleton_iff.1 hd
  have hmem := (iaBundle E F).toChart_mem_pullback_atlas (cp_isScSmoothMap_f Ψ E)
    (d := ⟨_, ψ, hψ, hmaps, RZ, hRZ, hsm⟩) hd
    (p1bt4Fwd Ψ E F τ A ((p1bgBundle hO o₀ DB).oneVal y))
  have hVbo : IsOpen (U ∩ τ ⁻¹' ψ.source) :=
    hτ.continuousOn.isOpen_inter_preimage hU ψ.isOpen_source
  have hVo : IsOpen ((p1bgP Φ ∘ (p1bgBundle hO o₀ DB).oneVal) ⁻¹' (U ∩ τ ⁻¹' ψ.source)) :=
    hVbo.preimage hPc
  have hVs : (p1bgP Φ ∘ (p1bgBundle hO o₀ DB).oneVal) ⁻¹' (U ∩ τ ⁻¹' ψ.source) ⊆
      (oneChart (B := p1bgBundle hO o₀ DB) (c := p1bgChart hO o₀ DB) (mem_singleton _)
        y).source := fun _ _ => mem_univ _
  have hmapsV : MapsTo (p1bt4Fwd1 hO o₀ DB Ψ E F τ A)
      ((p1bgP Φ ∘ (p1bgBundle hO o₀ DB).oneVal) ⁻¹' (U ∩ τ ⁻¹' ψ.source))
      (oneChart (B := cpB Ψ E F) hmem (p1bt4Fwd1 hO o₀ DB Ψ E F τ A y)).source := by
    intro y' hy'
    change (cpB Ψ E F).oneVal (p1bt4Fwd1 hO o₀ DB Ψ E F τ A y') ∈
      (PullbackChartData.toChart ⟨_, ψ, hψ, hmaps, RZ, hRZ, hsm⟩
        (p1bt4Fwd Ψ E F τ A ((p1bgBundle hO o₀ DB).oneVal y))).toPartialEquiv.source
    rw [hval y' hy'.1]
    exact hy'.2
  refine ⟨oneChart (B := p1bgBundle hO o₀ DB) (c := p1bgChart hO o₀ DB) (mem_singleton _) y,
    oneChart (B := cpB Ψ E F) hmem (p1bt4Fwd1 hO o₀ DB Ψ E F τ A y), _,
    (p1bgBundle hO o₀ DB).isChart_oneChart (mem_singleton _) y,
    (cpB Ψ E F).isChart_oneChart hmem _, hVo, ⟨hy, hz⟩, fun y' hy' => ⟨hy'.1, hVs hy'⟩,
    hmapsV, ?_⟩
  have hbase := hτ.smooth (saURetractChart hO o₀) ψ ((saUPolyR hO o₀).isChart_of_mem
    (mem_singleton _)) hψ _ hVbo (fun x hx => ⟨hx.1, mem_univ _⟩) fun x hx => hx.2
  have hretV := (oneChart (B := p1bgBundle hO o₀ DB) (c := p1bgChart hO o₀ DB)
    (mem_singleton _) y).isScRetract_image hVs hVo
  have hretB := (saURetractChart hO o₀).isScRetract_image (fun _ _ => mem_univ _) hVbo
  have hfst := (ScBanach.prodFstOp (parDom V W) Φ.X.shift).isScSmoothRetractMap hretV
    (C₁ := univ ×ˢ univ) (O₁ := saURetractChart hO o₀ '' (U ∩ τ ⁻¹' ψ.source)) (by
      rintro _ ⟨y', hy', rfl⟩
      exact ⟨p1bgP Φ ((p1bgBundle hO o₀ DB).oneVal y'), hy', rfl⟩)
  have h1 := hbase.comp hfst hretB
  have h2 : IsScSmoothRetractMap ((parDom V W).prod Φ.X.shift) ((univ ×ˢ univ) ×ˢ univ)
      (oneChart (B := p1bgBundle hO o₀ DB) (c := p1bgChart hO o₀ DB) (mem_singleton _) y ''
        ((p1bgP Φ ∘ (p1bgBundle hO o₀ DB).oneVal) ⁻¹' (U ∩ τ ⁻¹' ψ.source))) F.shift univ univ
      A₁ :=
    hA₁.isScSmoothRetractMap_of_subset (p1bt4_relOpen (X := Φ.X.shift) hG₀) (by
      rintro _ ⟨y', hy', rfl⟩
      exact ⟨hUG _ hy'.1, mem_univ _⟩) (mapsTo_univ _ _)
  have heq : ∀ y' ∈ (p1bgP Φ ∘ (p1bgBundle hO o₀ DB).oneVal) ⁻¹' (U ∩ τ ⁻¹' ψ.source),
      scPair ((ψ ∘ τ ∘ (saURetractChart hO o₀).symm) ∘
        (ScBanach.prodFstOp (parDom V W) Φ.X.shift 0)) A₁
        (oneChart (B := p1bgBundle hO o₀ DB) (c := p1bgChart hO o₀ DB) (mem_singleton _) y y') =
      oneChart (B := cpB Ψ E F) hmem (p1bt4Fwd1 hO o₀ DB Ψ E F τ A y)
        (p1bt4Fwd1 hO o₀ DB Ψ E F τ A y') := by
    intro y' hy'
    have e := hval y' hy'.1
    refine Prod.ext ?_ ?_
    · change ψ (τ ((saURetractChart hO o₀).symm ((p1bgBundle hO o₀ DB).oneVal y').down.1.1)) =
        ψ ((cpB Ψ E F).oneVal (p1bt4Fwd1 hO o₀ DB Ψ E F τ A y')).1.1
      rw [e, p1bt4_chartO_symm]
      rfl
    · change A₁ (((p1bgBundle hO o₀ DB).oneVal y').down.1.1,
          invFun (Φ.X.toBase 1) ((p1bgBundle hO o₀ DB).oneVal y').down.1.2) =
        invFun (F.toBase 1) ((cpB Ψ E F).oneVal (p1bt4Fwd1 hO o₀ DB Ψ E F τ A y')).1.2.2
      rw [e]
      change _ = invFun (F.toBase 1) (A ((p1bgBundle hO o₀ DB).oneVal y').down.1)
      rw [(p1bt4_fwd_mem hO o₀ DB (Ψ := Ψ) (E := E) (τ := τ) hAA (hUG _ hy'.1)
        ((p1bgBundle hO o₀ DB).oneVal_mem y')).2, leftInverse_invFun (F.toBase_injective 1)]
  refine (IsScSmoothRetractMap.scPair h1 h2 (C' := _) (O' := _) ?_).congr ?_
  · rintro _ ⟨y', hy', rfl⟩
    exact (congrArg (· ∈ _) (heq y' hy')).mpr
      ((oneChart (B := cpB Ψ E F) hmem (p1bt4Fwd1 hO o₀ DB Ψ E F τ A y)).mapsTo_model _
        (hmapsV hy'))
  · rintro _ ⟨y', hy', rfl⟩
    refine (heq y' hy').trans ?_
    change _ = oneChart (B := cpB Ψ E F) hmem (p1bt4Fwd1 hO o₀ DB Ψ E F τ A y)
      (p1bt4Fwd1 hO o₀ DB Ψ E F τ A ((oneChart (B := p1bgBundle hO o₀ DB)
        (c := p1bgChart hO o₀ DB) (mem_singleton _) y).symm
        (oneChart (B := p1bgBundle hO o₀ DB) (c := p1bgChart hO o₀ DB) (mem_singleton _) y y')))
    rw [MChart.symm_apply_apply _ (hVs hy')]

lemma p1bt4_inv_mem {σ : Ψ.O → ULift.{1} O} {G₀ : Set ((parDom V W) 0)}
    {B : (parDom V W) 0 × F 0 → Φ.X 0} (hBK : ∀ u ∈ O, ∀ w, Φ.P u.1 0 (B (u, w)) = B (u, w))
    {B₁ : (parDom V W) 0 × F 1 → Φ.X 1}
    (hBB : ∀ u ∈ G₀, ∀ w, Φ.X.toBase 1 (B₁ (u, w)) = B (u, F.toBase 1 w))
    {q : cpK Ψ E F} (hq : (σ q.1.1).down.1 ∈ G₀) (hq1 : q ∈ (cpB Ψ E F).oneSet) :
    p1bt4Inv Ψ E F σ B hBK q ∈ (p1bgBundle hO o₀ DB).oneSet ∧
      B ((σ q.1.1).down.1, q.1.2.2) =
        Φ.X.toBase 1 (B₁ ((σ q.1.1).down.1, invFun (F.toBase 1) q.1.2.2)) := by
  have h1 := p1bt4_memC.1 hq1
  have e : B ((σ q.1.1).down.1, q.1.2.2) =
      Φ.X.toBase 1 (B₁ ((σ q.1.1).down.1, invFun (F.toBase 1) q.1.2.2)) := by
    rw [hBB _ hq, invFun_eq h1]
  exact ⟨(p1bt4_memN hO o₀ DB).2 ⟨_, e.symm⟩, e⟩

lemma p1bt4_oneVal_inv1 {σ : Ψ.O → ULift.{1} O} {G₀ : Set ((parDom V W) 0)}
    {B : (parDom V W) 0 × F 0 → Φ.X 0} (hBK : ∀ u ∈ O, ∀ w, Φ.P u.1 0 (B (u, w)) = B (u, w))
    {B₁ : (parDom V W) 0 × F 1 → Φ.X 1}
    (hBB : ∀ u ∈ G₀, ∀ w, Φ.X.toBase 1 (B₁ (u, w)) = B (u, F.toBase 1 w))
    {y : (cpB Ψ E F).One} (hy : (σ ((cpB Ψ E F).oneVal y).1.1).down.1 ∈ G₀) :
    (p1bgBundle hO o₀ DB).oneVal (p1bt4Inv1 hO o₀ DB Ψ E F σ B hBK y) =
      p1bt4Inv Ψ E F σ B hBK ((cpB Ψ E F).oneVal y) := by
  unfold p1bt4Inv1
  rw [dif_pos (p1bt4_inv_mem hO o₀ DB hBK hBB hy ((cpB Ψ E F).oneVal_mem y)).1]
  rfl

/-- **The inverse bundle map is sc-smooth on `[1]`**, when its fibre part `B` restricts to an
sc-smooth `B₁ : (V ⊕ W) ⊕ F¹ → X¹` over `G₀`. -/
theorem p1bt4_inv1 {σ : Ψ.O → ULift.{1} O} {U' : Set Ψ.O}
    (hσ : Ψ.P.IsScSmoothOn (saUPolyR hO o₀) σ U') {G₀ : Set ((parDom V W) 0)} (hG₀ : IsOpen G₀)
    (hσG : ∀ z ∈ U', (σ z).down.1 ∈ G₀) {B : (parDom V W) 0 × F 0 → Φ.X 0}
    (hBK : ∀ u ∈ O, ∀ w, Φ.P u.1 0 (B (u, w)) = B (u, w)) {B₁ : (parDom V W) 0 × F 1 → Φ.X 1}
    (hB₁ : IsScSmooth (E := (parDom V W).prod F.shift) (F := Φ.X.shift) (G₀ ×ˢ univ) B₁)
    (hBB : ∀ u ∈ G₀, ∀ w, Φ.X.toBase 1 (B₁ (u, w)) = B (u, F.toBase 1 w)) :
    (cpB Ψ E F).toMPolyfold1.IsScSmoothOn (p1bgBundle hO o₀ DB).toMPolyfold1
      (p1bt4Inv1 hO o₀ DB Ψ E F σ B hBK) ((p1bt4P ∘ (cpB Ψ E F).oneVal) ⁻¹' U') := by
  have hU' := hσ.isOpen
  have hPc : Continuous (p1bt4P ∘ (cpB Ψ E F).oneVal) :=
    (continuous_pullbackProj _ _).comp (cpB Ψ E F).continuous_oneVal
  have hval : ∀ y' ∈ (p1bt4P ∘ (cpB Ψ E F).oneVal) ⁻¹' U',
      (p1bgBundle hO o₀ DB).oneVal (p1bt4Inv1 hO o₀ DB Ψ E F σ B hBK y') =
        p1bt4Inv Ψ E F σ B hBK ((cpB Ψ E F).oneVal y') := fun y' hy' =>
    p1bt4_oneVal_inv1 hO o₀ DB hBK hBB (hσG _ hy')
  refine p1bt4_ofCharts (hU'.preimage hPc) fun y hy => ?_
  obtain ⟨⟨c, ψ, hψ, hmaps, RZ, hRZ, hsm⟩, hd, hz⟩ :=
    PullbackChartData.exists_mem_atlas (iaBundle E F) (cp_isScSmoothMap_f Ψ E)
      ((cpB Ψ E F).oneVal y)
  obtain rfl := mem_singleton_iff.1 hd
  have hmem := (iaBundle E F).toChart_mem_pullback_atlas (cp_isScSmoothMap_f Ψ E)
    (d := ⟨_, ψ, hψ, hmaps, RZ, hRZ, hsm⟩) hd ((cpB Ψ E F).oneVal y)
  have hVbo : IsOpen (U' ∩ ψ.source) := hU'.inter ψ.isOpen_source
  have hVo : IsOpen ((p1bt4P ∘ (cpB Ψ E F).oneVal) ⁻¹' (U' ∩ ψ.source)) := hVbo.preimage hPc
  have hVs : (p1bt4P ∘ (cpB Ψ E F).oneVal) ⁻¹' (U' ∩ ψ.source) ⊆
      (oneChart (B := cpB Ψ E F) hmem y).source := fun q hq => hq.2
  refine ⟨oneChart (B := cpB Ψ E F) hmem y,
    oneChart (B := p1bgBundle hO o₀ DB) (c := p1bgChart hO o₀ DB) (mem_singleton _)
      (p1bt4Inv1 hO o₀ DB Ψ E F σ B hBK y), _,
    (cpB Ψ E F).isChart_oneChart hmem _,
    (p1bgBundle hO o₀ DB).isChart_oneChart (mem_singleton _) _, hVo, ⟨hy, hz⟩,
    fun q hq => ⟨hq.1, hVs hq⟩, fun _ _ => mem_univ _, ?_⟩
  have hbase := hσ.smooth ψ (saURetractChart hO o₀) hψ ((saUPolyR hO o₀).isChart_of_mem
    (mem_singleton _)) _ hVbo (fun z hz => ⟨hz.1, hz.2⟩) fun _ _ => mem_univ _
  have hretV := (oneChart (B := cpB Ψ E F) hmem y).isScRetract_image hVs hVo
  have hretB := ψ.isScRetract_image (fun _ hz => hz.2) hVbo
  have hfst := (ScBanach.prodFstOp ψ.model.E F.shift).isScSmoothRetractMap hretV
    (C₁ := ψ.model.C) (O₁ := ψ '' (U' ∩ ψ.source)) (by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨((cpB Ψ E F).oneVal q).1.1, hq, rfl⟩)
  have h1 := p1bt4_retract_target (hbase.comp hfst hretB) (O₃ := O ∩ G₀) (by
    rintro _ ⟨q, hq, rfl⟩
    change (saURetractChart hO o₀ (σ (ψ.symm (ψ ((cpB Ψ E F).oneVal q).1.1)))) ∈ O ∩ G₀
    rw [ψ.symm_apply_apply (x := ((cpB Ψ E F).oneVal q).1.1) hq.2]
    exact ⟨(σ _).down.2, hσG _ hq.1⟩)
  have hsnd := (ScBanach.prodSndOp ψ.model.E F.shift).isScSmoothRetractMap hretV
    (C₁ := univ) (O₁ := univ) (mapsTo_univ _ _)
  have h12 := IsScSmoothRetractMap.scPair h1 hsnd (C' := (univ ×ˢ univ) ×ˢ univ)
    (O' := (O ∩ G₀) ×ˢ univ) fun _ hp => ⟨h1.mapsTo hp, mem_univ _⟩
  have hBs : IsScSmooth (E := (parDom V W).prod F.shift) (F := (parDom V W).prod Φ.X.shift)
      (G₀ ×ˢ univ) (scPair (ScBanach.prodFstOp (parDom V W) F.shift 0) B₁) :=
    IsScSmooth.scPair (p1bt4_relOpen (X := F.shift) hG₀).isScDomain
      ((ScBanach.prodFstOp (parDom V W) F.shift).isScSmooth
        (p1bt4_relOpen (X := F.shift) hG₀).isScDomain) hB₁
  have hBB' := hBs.isScSmoothRetractMap_of_subset (p1bt4_relOpen (X := F.shift) hG₀)
    (C' := (univ ×ˢ univ) ×ˢ univ) (O' := univ) (O := (O ∩ G₀) ×ˢ univ)
    (show (O ∩ G₀) ×ˢ (univ : Set (F.shift 0)) ⊆ G₀ ×ˢ univ from
      fun p hp => ⟨hp.1.2, mem_univ _⟩) (mapsTo_univ _ _)
  have hretOG : IsScRetract ((parDom V W).prod F.shift) ((univ ×ˢ univ) ×ˢ univ)
      ((O ∩ G₀) ×ˢ univ) :=
    (proposition_2_3_1_one hO hG₀).prod (isScRetract_univ F.shift)
  have hcomp := hBB'.comp h12 hretOG
  have heq : ∀ q ∈ (p1bt4P ∘ (cpB Ψ E F).oneVal) ⁻¹' (U' ∩ ψ.source),
      (scPair (ScBanach.prodFstOp (parDom V W) F.shift 0) B₁ ∘
        scPair ((saURetractChart hO o₀ ∘ σ ∘ ψ.symm) ∘ ScBanach.prodFstOp ψ.model.E F.shift 0)
          (ScBanach.prodSndOp ψ.model.E F.shift 0))
        (oneChart (B := cpB Ψ E F) hmem y q) =
      oneChart (B := p1bgBundle hO o₀ DB) (c := p1bgChart hO o₀ DB) (mem_singleton _)
        (p1bt4Inv1 hO o₀ DB Ψ E F σ B hBK y) (p1bt4Inv1 hO o₀ DB Ψ E F σ B hBK q) := by
    intro q hq
    have e := hval q hq.1
    change (saURetractChart hO o₀ (σ (ψ.symm (ψ ((cpB Ψ E F).oneVal q).1.1))),
      B₁ (saURetractChart hO o₀ (σ (ψ.symm (ψ ((cpB Ψ E F).oneVal q).1.1))),
        invFun (F.toBase 1) ((cpB Ψ E F).oneVal q).1.2.2)) =
      (((p1bgBundle hO o₀ DB).oneVal (p1bt4Inv1 hO o₀ DB Ψ E F σ B hBK q)).down.1.1,
        invFun (Φ.X.toBase 1)
          ((p1bgBundle hO o₀ DB).oneVal (p1bt4Inv1 hO o₀ DB Ψ E F σ B hBK q)).down.1.2)
    rw [ψ.symm_apply_apply (x := ((cpB Ψ E F).oneVal q).1.1) hq.2, e]
    refine Prod.ext rfl ?_
    change _ = invFun (Φ.X.toBase 1) (B ((σ ((cpB Ψ E F).oneVal q).1.1).down.1,
      ((cpB Ψ E F).oneVal q).1.2.2))
    rw [(p1bt4_inv_mem hO o₀ DB hBK hBB (hσG _ hq.1) ((cpB Ψ E F).oneVal_mem q)).2,
      leftInverse_invFun (Φ.X.toBase_injective 1)]
    rfl
  refine (p1bt4_retract_target hcomp ?_).congr ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact (congrArg (· ∈ _) (heq q hq)).mpr
      ((oneChart (B := p1bgBundle hO o₀ DB) (c := p1bgChart hO o₀ DB) (mem_singleton _)
        (p1bt4Inv1 hO o₀ DB Ψ E F σ B hBK y)).mapsTo_model _ (mem_univ _))
  · rintro _ ⟨q, hq, rfl⟩
    refine (heq q hq).trans ?_
    change _ = oneChart (B := p1bgBundle hO o₀ DB) (c := p1bgChart hO o₀ DB) (mem_singleton _)
      (p1bt4Inv1 hO o₀ DB Ψ E F σ B hBK y) (p1bt4Inv1 hO o₀ DB Ψ E F σ B hBK
        ((oneChart (B := cpB Ψ E F) hmem y).symm (oneChart (B := cpB Ψ E F) hmem y q)))
    rw [MChart.symm_apply_apply _ (hVs hq)]

/-- **The fibre part over `U`** (`P1BtFibPart`) of the bundle map `p1bt4Fwd` from the nodal
bundle `p1bgBundle` into the trivial bundle `cpB`: over an sc-diffeomorphism `τ : U → U'` of the
bases, with fibre parts `A`, `B` sc-smooth on `G₀ × X`, `G₀ × F` and inverse to each other over
`U`, restricting to sc-smooth `A₁`, `B₁` on the `[1]`-parts. -/
theorem p1bt4_fibPart {τ : ULift.{1} O → Ψ.O} {σ : Ψ.O → ULift.{1} O} {U : Set (ULift.{1} O)}
    {U' : Set Ψ.O} (hτ : (saUPolyR hO o₀).IsScDiffeoOn Ψ.P τ σ U U')
    {G₀ : Set ((parDom V W) 0)} (hG₀ : IsOpen G₀) (hUG : ∀ x ∈ U, x.down.1 ∈ G₀)
    {A : (parDom V W) 0 × Φ.X 0 → F 0}
    (hA : IsScSmooth (E := (parDom V W).prod Φ.X) (F := F) (G₀ ×ˢ univ) A)
    {A₁ : (parDom V W) 0 × Φ.X 1 → F 1}
    (hA₁ : IsScSmooth (E := (parDom V W).prod Φ.X.shift) (F := F.shift) (G₀ ×ˢ univ) A₁)
    (hAA : ∀ u ∈ G₀, ∀ ζ, F.toBase 1 (A₁ (u, ζ)) = A (u, Φ.X.toBase 1 ζ))
    {B : (parDom V W) 0 × F 0 → Φ.X 0} (hBK : ∀ u ∈ O, ∀ w, Φ.P u.1 0 (B (u, w)) = B (u, w))
    (hB : IsScSmooth (E := (parDom V W).prod F) (F := Φ.X) (G₀ ×ˢ univ) B)
    {B₁ : (parDom V W) 0 × F 1 → Φ.X 1}
    (hB₁ : IsScSmooth (E := (parDom V W).prod F.shift) (F := Φ.X.shift) (G₀ ×ˢ univ) B₁)
    (hBB : ∀ u ∈ G₀, ∀ w, Φ.X.toBase 1 (B₁ (u, w)) = B (u, F.toBase 1 w))
    (hBA : ∀ x ∈ U, ∀ ζ, Φ.P x.down.1.1 0 ζ = ζ → B (x.down.1, A (x.down.1, ζ)) = ζ)
    (hAB : ∀ x ∈ U, ∀ w, A (x.down.1, B (x.down.1, w)) = w) :
    P1BtFibPart (p1bgBundle hO o₀ DB) (cpB Ψ E F) (p1bt4Fwd Ψ E F τ A) U U' := by
  have h0 := p1bt4_diffeo0 hO o₀ DB (E := E) hτ hG₀ hUG hA hBK hB hBA hAB
  have hσG : ∀ z ∈ U', (σ z).down.1 ∈ G₀ := fun z hz => hUG _ (hτ.mapsTo_inv hz)
  have hv1 : ∀ y, p1bgP Φ ((p1bgBundle hO o₀ DB).oneVal y) ∈ U →
      (cpB Ψ E F).oneVal (p1bt4Fwd1 hO o₀ DB Ψ E F τ A y) =
        p1bt4Fwd Ψ E F τ A ((p1bgBundle hO o₀ DB).oneVal y) := fun y hy =>
    p1bt4_oneVal_fwd1 hO o₀ DB hAA (hUG _ hy)
  have hv2 : ∀ y, p1bt4P ((cpB Ψ E F).oneVal y) ∈ U' →
      (p1bgBundle hO o₀ DB).oneVal (p1bt4Inv1 hO o₀ DB Ψ E F σ B hBK y) =
        p1bt4Inv Ψ E F σ B hBK ((cpB Ψ E F).oneVal y) := fun y hy =>
    p1bt4_oneVal_inv1 hO o₀ DB hBK hBB (hσG _ hy)
  refine ⟨⟨_, h0⟩, p1bt4Fwd1 hO o₀ DB Ψ E F τ A, p1bt4Inv1 hO o₀ DB Ψ E F σ B hBK, hv1, ?_⟩
  exact
    { isScSmoothOn := p1bt4_fwd1 hO o₀ DB hτ.isScSmoothOn hG₀ hUG hA₁ hAA
      isScSmoothOn_inv := p1bt4_inv1 hO o₀ DB hτ.isScSmoothOn_inv hG₀ hσG hBK hB₁ hBB
      mapsTo := fun y hy => by
        change p1bt4P ((cpB Ψ E F).oneVal (p1bt4Fwd1 hO o₀ DB Ψ E F τ A y)) ∈ U'
        rw [hv1 y hy]
        exact h0.mapsTo hy
      mapsTo_inv := fun y hy => by
        change p1bgP Φ ((p1bgBundle hO o₀ DB).oneVal (p1bt4Inv1 hO o₀ DB Ψ E F σ B hBK y)) ∈ U
        rw [hv2 y hy]
        exact h0.mapsTo_inv hy
      left_inv := fun y hy => by
        apply (p1bgBundle hO o₀ DB).oneVal_injective
        have hy' : p1bt4P ((cpB Ψ E F).oneVal (p1bt4Fwd1 hO o₀ DB Ψ E F τ A y)) ∈ U' := by
          rw [hv1 y hy]; exact h0.mapsTo hy
        rw [hv2 _ hy', hv1 y hy]
        exact h0.left_inv _ hy
      right_inv := fun y hy => by
        apply (cpB Ψ E F).oneVal_injective
        have hy' : p1bgP Φ ((p1bgBundle hO o₀ DB).oneVal
            (p1bt4Inv1 hO o₀ DB Ψ E F σ B hBK y)) ∈ U := by
          rw [hv2 y hy]; exact h0.mapsTo_inv hy
        rw [hv1 _ hy', hv2 y hy]
        exact h0.right_inv _ hy }

/-! ### The hypotheses of `p1bt4_fibPart` are satisfiable -/

lemma p1bt4_zero_smooth {G H : ScBanach} {S : Set (G 0)} (hS : IsScDomain G S) :
    IsScSmooth (E := G) (F := H) S fun _ => (0 : H 0) :=
  UntamedCorner.isScSmooth_const hS (zero_mem _)

/-- **Witness for `p1bt4_fibPart`**: the zero fibre maps, over `G₀ = univ`, satisfy every
analytic hypothesis (`hA`, `hA₁`, `hAA`, `hB`, `hB₁`, `hBB`, `hBK`) on all of `G₀`, and with
`U = U' = ∅` the conclusion holds. -/
theorem p1bt4_fibPart_nil (τ : ULift.{1} O → Ψ.O) (σ : Ψ.O → ULift.{1} O) :
    P1BtFibPart (p1bgBundle hO o₀ DB) (cpB Ψ E F)
      (p1bt4Fwd Ψ E F τ fun _ => (0 : F 0)) ∅ ∅ := by
  have hd : ∀ {X : ScBanach},
      IsScDomain ((parDom V W).prod X) ((univ : Set ((parDom V W) 0)) ×ˢ (univ : Set (X 0))) :=
    fun {X} => (p1bt4_relOpen (X := X) isOpen_univ).isScDomain
  refine p1bt4_fibPart hO o₀ DB (σ := σ) (G₀ := univ) (A₁ := fun _ => 0) (B := fun _ => 0)
    (B₁ := fun _ => 0) (hBK := fun _ _ _ => map_zero _)
    { isScSmoothOn := MPolyfold.isScSmoothOn_empty _
      isScSmoothOn_inv := MPolyfold.isScSmoothOn_empty _
      mapsTo := fun _ h => h.elim
      mapsTo_inv := fun _ h => h.elim
      left_inv := fun _ h => h.elim
      right_inv := fun _ h => h.elim } isOpen_univ (fun _ _ => mem_univ _)
    (p1bt4_zero_smooth hd) (p1bt4_zero_smooth hd)
    (fun _ _ _ => map_zero _) (p1bt4_zero_smooth hd)
    (p1bt4_zero_smooth hd) (fun _ _ _ => map_zero _) (fun _ h => h.elim)
    fun _ h => h.elim

end Amb

end GWMemoir
