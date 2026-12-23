import GWMemoir.P1Hs7

/-!
# Isomorphisms of trivial strong bundles with fibre maps depending on the base point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.52 (p. 53) and
Proposition 3.39 (p. 98); the book, §2.6 (strong bundle isomorphisms).

* `p1hsTb A τ`: the map `(q, (0, w)) ↦ (τ q, (0, A(q) w))` of trivial bundles;
* **`p1hsTb_smooth0`**, **`p1hsTb_smooth1`**: it is sc-smooth on `[0]` and on `[1]` when
  `A(q) = a(b(q))` for fibre maps `a` of the class `GWMemoir.P1BvFib` and an sc-smooth `b`;
* **`p1hs_locIso_var`**: with inverse fibre maps it is a local strong bundle isomorphism;
  `p1hsTb_fib`: it is continuous and linear on the fibres.

For constant `A` this is `GWMemoir.p1zb_locIso_const`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {Cat Cat' : GroupoidalCategory.{1}} {Ψ : Cat.Uniformizer} {Ψ' : Cat'.Uniformizer}
  {E E' F F' : ScBanach}

/-- **The map `(q, (0, w)) ↦ (τ q, (0, A(q) w))`.** -/
def p1hsTb (A : Ψ.O → F 0 →L[ℝ] F' 0) (τ : Ψ.O → Ψ'.O) (y : cpK Ψ E F) : cpK Ψ' E' F' :=
  ⟨(τ y.1.1, (lmPt, A y.1.1 y.1.2.2)), rfl⟩

/-- **It is continuous and linear on the fibres.** -/
theorem p1hsTb_fib (A : Ψ.O → F 0 →L[ℝ] F' 0) (τ : Ψ.O → Ψ'.O) (x : Ψ.O) :
    ∃ t : p1bt4P (Ψ := Ψ) (E := E) (F := F) ⁻¹' {x} →L[ℝ]
        p1bt4P (Ψ := Ψ') (E := E') (F := F') ⁻¹' {τ x},
      ∀ k, (t k : cpK Ψ' E' F') = p1hsTb (E := E) (E' := E') A τ k := by
  let a : p1bt4P (Ψ := Ψ) (E := E) (F := F) ⁻¹' {x} ≃L[ℝ] F 0 :=
    (pullbackFiberCLE x).trans (cpFibCLE E F _)
  let b : p1bt4P (Ψ := Ψ') (E := E') (F := F') ⁻¹' {τ x} ≃L[ℝ] F' 0 :=
    (pullbackFiberCLE (τ x)).trans (cpFibCLE E' F' _)
  refine ⟨(b.symm : F' 0 →L[ℝ] _).comp ((A x).comp (a : _ →L[ℝ] F 0)), ?_⟩
  rintro ⟨k, rfl⟩
  rfl

lemma p1hsTb_inv {A : Ψ.O → F 0 →L[ℝ] F' 0} {B : Ψ'.O → F' 0 →L[ℝ] F 0} {τ : Ψ.O → Ψ'.O}
    {σ : Ψ'.O → Ψ.O} {y : cpK Ψ E F} (hy : σ (τ y.1.1) = y.1.1)
    (h : ∀ w, B (τ y.1.1) (A y.1.1 w) = w) :
    p1hsTb (E := E') (E' := E) B σ (p1hsTb (E := E) (E' := E') A τ y) = y := by
  apply Subtype.ext
  change (σ (τ y.1.1), (lmPt, B (τ y.1.1) (A y.1.1 y.1.2.2))) = y.1
  rw [hy, h]
  exact Prod.ext rfl (Prod.ext y.2.symm rfl)

section Smooth

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} {hO : IsScRetract (parDom V W) (univ ×ˢ univ) O}
  {o₀ : O} {b : Ψ.O → ULift.{1} O} {U : Set Ψ.O} {G : Set ((parDom V W) 0)}
  {a : (parDom V W) 0 → F 0 →L[ℝ] F' 0}

/-- **It is sc-smooth on `[0]`.** -/
theorem p1hsTb_smooth0 {τ : Ψ.O → Ψ'.O} (hτ : Ψ.P.IsScSmoothOn Ψ'.P τ U)
    (hb : Ψ.P.IsScSmoothOn (saUPolyR hO o₀) b U) (hG : IsOpen G)
    (hbG : ∀ x ∈ U, (b x).down.1 ∈ G) (ha : P1BvFib G a) :
    (cpB Ψ E F).toMPolyfold0.IsScSmoothOn (cpB Ψ' E' F').toMPolyfold0
      (p1hsTb (E := E) (E' := E') (fun x => a (b x).down.1) τ) (p1bt4P ⁻¹' U) := by
  have hU := hτ.isOpen
  have hPc : Continuous (p1bt4P (Ψ := Ψ) (E := E) (F := F)) := continuous_pullbackProj _ _
  refine p1bt4_ofCharts (hU.preimage hPc) fun y hy => ?_
  obtain ⟨⟨c, ψ, hψ, hmaps, RZ, hRZ, hsm⟩, hd, hz⟩ :=
    PullbackChartData.exists_mem_atlas (iaBundle E F) (cp_isScSmoothMap_f Ψ E) y
  obtain rfl := mem_singleton_iff.1 hd
  have hmem := (iaBundle E F).toChart_mem_pullback_atlas (cp_isScSmoothMap_f Ψ E)
    (d := ⟨_, ψ, hψ, hmaps, RZ, hRZ, hsm⟩) hd y
  set f := p1hsTb (Ψ := Ψ) (Ψ' := Ψ') (E := E) (E' := E') (fun x => a (b x).down.1) τ with hf
  obtain ⟨⟨c', ψ', hψ', hmaps', RZ', hRZ', hsm'⟩, hd', hz'⟩ :=
    PullbackChartData.exists_mem_atlas (iaBundle E' F') (cp_isScSmoothMap_f Ψ' E') (f y)
  obtain rfl := mem_singleton_iff.1 hd'
  have hmem' := (iaBundle E' F').toChart_mem_pullback_atlas (cp_isScSmoothMap_f Ψ' E')
    (d := ⟨_, ψ', hψ', hmaps', RZ', hRZ', hsm'⟩) hd' (f y)
  have hVbo : IsOpen ((U ∩ ψ.source) ∩ τ ⁻¹' ψ'.source) :=
    (hτ.continuousOn.mono inter_subset_left).isOpen_inter_preimage (hU.inter ψ.isOpen_source)
      ψ'.isOpen_source
  set Vb := (U ∩ ψ.source) ∩ τ ⁻¹' ψ'.source with hVb
  have hVo : IsOpen (p1bt4P (Ψ := Ψ) (E := E) (F := F) ⁻¹' Vb) := hVbo.preimage hPc
  set c₁ := (PullbackChartData.toChart ⟨_, ψ, hψ, hmaps, RZ, hRZ, hsm⟩ y).toMChart
    (cpB Ψ E F).continuous with hc₁
  set c₂ := (PullbackChartData.toChart ⟨_, ψ', hψ', hmaps', RZ', hRZ', hsm'⟩ (f y)).toMChart
    (cpB Ψ' E' F').continuous with hc₂
  have hVs : p1bt4P ⁻¹' Vb ⊆ c₁.source := fun q hq => hq.1.2
  refine ⟨c₁, c₂, p1bt4P ⁻¹' Vb, (cpB Ψ E F).isChart_toMChart hmem,
    (cpB Ψ' E' F').isChart_toMChart hmem', hVo, ⟨⟨hy, hz⟩, hz'⟩, fun q hq => ⟨hq.1.1, hq.1.2⟩,
    fun q hq => hq.2, ?_⟩
  have hbase := hτ.smooth ψ ψ' hψ hψ' _ hVbo (fun z hz => hz.1) fun z hz => hz.2
  have hbb := hb.smooth ψ (saURetractChart hO o₀) hψ ((saUPolyR hO o₀).isChart_of_mem
    (mem_singleton _)) _ hVbo (fun z hz => hz.1) fun _ _ => mem_univ _
  have hretV := c₁.isScRetract_image hVs hVo
  have hretB := ψ.isScRetract_image (fun _ hz => hz.1.2) hVbo
  have hfst := (ScBanach.prodFstOp ψ.model.E F).isScSmoothRetractMap hretV
    (C₁ := ψ.model.C) (O₁ := ψ '' Vb) (by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨q.1.1, hq, rfl⟩)
  have h1 := hbase.comp hfst hretB
  have hsnd := (ScBanach.prodSndOp ψ.model.E F).isScSmoothRetractMap hretV
    (C₁ := univ) (O₁ := univ) (mapsTo_univ _ _)
  have hb1 := p1bt4_retract_target (hbb.comp hfst hretB) (O₃ := O ∩ G) (by
    rintro _ ⟨q, hq, rfl⟩
    change (saURetractChart hO o₀ (b (ψ.symm (ψ q.1.1)))) ∈ O ∩ G
    rw [ψ.symm_apply_apply (x := q.1.1) hq.1.2]
    exact ⟨(b q.1.1).down.2, hbG _ hq.1.1⟩)
  have h12 := IsScSmoothRetractMap.scPair hb1 hsnd (C' := (univ ×ˢ univ) ×ˢ univ)
    (O' := (O ∩ G) ×ˢ univ) fun _ hp => ⟨hb1.mapsTo hp, mem_univ _⟩
  have hAA := ha.sm.isScSmoothRetractMap_of_subset (p1bt4_relOpen hG)
    (C' := univ) (O' := univ) (O := (O ∩ G) ×ˢ univ)
    (show (O ∩ G) ×ˢ (univ : Set (F 0)) ⊆ G ×ˢ univ from fun p hp => ⟨hp.1.2, mem_univ _⟩)
    (mapsTo_univ _ _)
  have hretOG : IsScRetract ((parDom V W).prod F) ((univ ×ˢ univ) ×ˢ univ) ((O ∩ G) ×ˢ univ) :=
    (proposition_2_3_1_one hO hG).prod (isScRetract_univ F)
  have h2 := hAA.comp h12 hretOG
  have heq : ∀ q ∈ p1bt4P ⁻¹' Vb,
      scPair ((ψ' ∘ τ ∘ ψ.symm) ∘ ScBanach.prodFstOp ψ.model.E F 0)
        ((fun p : (parDom V W) 0 × F 0 => a p.1 p.2) ∘
          scPair ((saURetractChart hO o₀ ∘ b ∘ ψ.symm) ∘ ScBanach.prodFstOp ψ.model.E F 0)
            (ScBanach.prodSndOp ψ.model.E F 0)) (c₁ q) = c₂ (f q) := by
    intro q hq
    refine Prod.ext ?_ ?_
    · change ψ' (τ (ψ.symm (ψ q.1.1))) = ψ' (τ q.1.1)
      rw [ψ.symm_apply_apply (x := q.1.1) hq.1.2]
    · change a (b (ψ.symm (ψ q.1.1))).down.1 q.1.2.2 = a (b q.1.1).down.1 q.1.2.2
      rw [ψ.symm_apply_apply (x := q.1.1) hq.1.2]
  refine (IsScSmoothRetractMap.scPair h1 h2 (C' := _) (O' := _) ?_).congr ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact (congrArg (· ∈ _) (heq q hq)).mpr (c₂.mapsTo_model _ (show _ ∈ c₂.source from hq.2))
  · rintro _ ⟨q, hq, rfl⟩
    refine (heq q hq).trans ?_
    change _ = c₂ (f (c₁.symm (c₁ q)))
    rw [c₁.symm_apply_apply (hVs hq)]

lemma p1hsTb_mem {A : Ψ.O → F 0 →L[ℝ] F' 0} {τ : Ψ.O → Ψ'.O} {A₁ : F 1 → F' 1} {y : cpK Ψ E F}
    (hA : ∀ ζ, F'.toBase 1 (A₁ ζ) = A y.1.1 (F.toBase 1 ζ)) (hy : y ∈ (cpB Ψ E F).oneSet) :
    p1hsTb (E := E) (E' := E') A τ y ∈ (cpB Ψ' E' F').oneSet ∧
      A y.1.1 y.1.2.2 = F'.toBase 1 (A₁ (invFun (F.toBase 1) y.1.2.2)) := by
  have e : A y.1.1 y.1.2.2 = F'.toBase 1 (A₁ (invFun (F.toBase 1) y.1.2.2)) := by
    rw [hA, invFun_eq (p1bt4_memC.1 hy)]
  exact ⟨p1bt4_memC.2 ⟨_, e.symm⟩, e⟩

variable (Ψ Ψ' E E' F F') in
open scoped Classical in
/-- **The map on `[1]`** (where the map lands in the total space `[1]`). -/
def p1hsTb1 (A : Ψ.O → F 0 →L[ℝ] F' 0) (τ : Ψ.O → Ψ'.O) (y : (cpB Ψ E F).One) :
    (cpB Ψ' E' F').One :=
  if h : p1hsTb (E := E) (E' := E') A τ ((cpB Ψ E F).oneVal y) ∈ (cpB Ψ' E' F').oneSet then
    (cpB Ψ' E' F').oneMk _ h else p1bt4C1 Ψ' E' F' (τ ((cpB Ψ E F).oneVal y).1.1)

lemma p1hsTb1_val {A : Ψ.O → F 0 →L[ℝ] F' 0} {τ : Ψ.O → Ψ'.O} {y : (cpB Ψ E F).One}
    {A₁ : F 1 → F' 1}
    (hA : ∀ ζ, F'.toBase 1 (A₁ ζ) = A ((cpB Ψ E F).oneVal y).1.1 (F.toBase 1 ζ)) :
    (cpB Ψ' E' F').oneVal (p1hsTb1 Ψ Ψ' E E' F F' A τ y) =
      p1hsTb (E := E) (E' := E') A τ ((cpB Ψ E F).oneVal y) := by
  unfold p1hsTb1
  rw [dif_pos (p1hsTb_mem hA ((cpB Ψ E F).oneVal_mem y)).1]
  rfl

/-- **It is sc-smooth on `[1]`.** -/
theorem p1hsTb_smooth1 {τ : Ψ.O → Ψ'.O} (hτ : Ψ.P.IsScSmoothOn Ψ'.P τ U)
    (hb : Ψ.P.IsScSmoothOn (saUPolyR hO o₀) b U) (hG : IsOpen G)
    (hbG : ∀ x ∈ U, (b x).down.1 ∈ G) (ha : P1BvFib G a) :
    (cpB Ψ E F).toMPolyfold1.IsScSmoothOn (cpB Ψ' E' F').toMPolyfold1
      (p1hsTb1 Ψ Ψ' E E' F F' (fun x => a (b x).down.1) τ)
        ((p1bt4P ∘ (cpB Ψ E F).oneVal) ⁻¹' U) := by
  obtain ⟨a₁, ha₁, haa⟩ := ha.ex
  have hU := hτ.isOpen
  have hPc : Continuous (p1bt4P ∘ (cpB Ψ E F).oneVal) :=
    (continuous_pullbackProj _ _).comp (cpB Ψ E F).continuous_oneVal
  set f := p1hsTb (Ψ := Ψ) (Ψ' := Ψ') (E := E) (E' := E') (fun x => a (b x).down.1) τ with hf
  set f₁ := p1hsTb1 Ψ Ψ' E E' F F' (fun x => a (b x).down.1) τ with hf₁
  have hval : ∀ y ∈ (p1bt4P ∘ (cpB Ψ E F).oneVal) ⁻¹' U,
      (cpB Ψ' E' F').oneVal (f₁ y) = f ((cpB Ψ E F).oneVal y) := fun y hy =>
    p1hsTb1_val (A₁ := fun ζ => a₁ ((b ((cpB Ψ E F).oneVal y).1.1).down.1, ζ))
      fun ζ => haa _ (hbG _ hy) ζ
  refine p1bt4_ofCharts (hU.preimage hPc) fun y hy => ?_
  obtain ⟨⟨c, ψ, hψ, hmaps, RZ, hRZ, hsm⟩, hd, hz⟩ :=
    PullbackChartData.exists_mem_atlas (iaBundle E F) (cp_isScSmoothMap_f Ψ E)
      ((cpB Ψ E F).oneVal y)
  obtain rfl := mem_singleton_iff.1 hd
  have hmem := (iaBundle E F).toChart_mem_pullback_atlas (cp_isScSmoothMap_f Ψ E)
    (d := ⟨_, ψ, hψ, hmaps, RZ, hRZ, hsm⟩) hd ((cpB Ψ E F).oneVal y)
  obtain ⟨⟨c', ψ', hψ', hmaps', RZ', hRZ', hsm'⟩, hd', hz'⟩ :=
    PullbackChartData.exists_mem_atlas (iaBundle E' F') (cp_isScSmoothMap_f Ψ' E')
      (f ((cpB Ψ E F).oneVal y))
  obtain rfl := mem_singleton_iff.1 hd'
  have hmem' := (iaBundle E' F').toChart_mem_pullback_atlas (cp_isScSmoothMap_f Ψ' E')
    (d := ⟨_, ψ', hψ', hmaps', RZ', hRZ', hsm'⟩) hd' (f ((cpB Ψ E F).oneVal y))
  have hVbo : IsOpen ((U ∩ ψ.source) ∩ τ ⁻¹' ψ'.source) :=
    (hτ.continuousOn.mono inter_subset_left).isOpen_inter_preimage (hU.inter ψ.isOpen_source)
      ψ'.isOpen_source
  set Vb := (U ∩ ψ.source) ∩ τ ⁻¹' ψ'.source with hVb
  have hVo : IsOpen ((p1bt4P ∘ (cpB Ψ E F).oneVal) ⁻¹' Vb) := hVbo.preimage hPc
  set c₁ := oneChart (B := cpB Ψ E F) hmem y with hc₁
  set c₂ := oneChart (B := cpB Ψ' E' F') hmem' (f₁ y) with hc₂
  have hVs : (p1bt4P ∘ (cpB Ψ E F).oneVal) ⁻¹' Vb ⊆ c₁.source := fun q hq => hq.1.2
  have hVs' : ∀ q ∈ (p1bt4P ∘ (cpB Ψ E F).oneVal) ⁻¹' Vb, f₁ q ∈ c₂.source := fun q hq => by
    change (cpB Ψ' E' F').oneVal (f₁ q) ∈ (PullbackChartData.toChart
      ⟨_, ψ', hψ', hmaps', RZ', hRZ', hsm'⟩ (f ((cpB Ψ E F).oneVal y))).toPartialEquiv.source
    rw [hval q hq.1.1]
    exact hq.2
  refine ⟨c₁, c₂, _, (cpB Ψ E F).isChart_oneChart hmem _,
    (cpB Ψ' E' F').isChart_oneChart hmem' _, hVo, ⟨⟨hy, hz⟩, hz'⟩, fun q hq => ⟨hq.1.1, hVs hq⟩,
    hVs', ?_⟩
  have hbase := hτ.smooth ψ ψ' hψ hψ' _ hVbo (fun z hz => hz.1) fun z hz => hz.2
  have hbb := hb.smooth ψ (saURetractChart hO o₀) hψ ((saUPolyR hO o₀).isChart_of_mem
    (mem_singleton _)) _ hVbo (fun z hz => hz.1) fun _ _ => mem_univ _
  have hretV := c₁.isScRetract_image hVs hVo
  have hretB := ψ.isScRetract_image (fun _ hz => hz.1.2) hVbo
  have hfst := (ScBanach.prodFstOp ψ.model.E F.shift).isScSmoothRetractMap hretV
    (C₁ := ψ.model.C) (O₁ := ψ '' Vb) (by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨((cpB Ψ E F).oneVal q).1.1, hq, rfl⟩)
  have h1 := hbase.comp hfst hretB
  have hsnd := (ScBanach.prodSndOp ψ.model.E F.shift).isScSmoothRetractMap hretV
    (C₁ := univ) (O₁ := univ) (mapsTo_univ _ _)
  have hb1 := p1bt4_retract_target (hbb.comp hfst hretB) (O₃ := O ∩ G) (by
    rintro _ ⟨q, hq, rfl⟩
    change (saURetractChart hO o₀ (b (ψ.symm (ψ ((cpB Ψ E F).oneVal q).1.1)))) ∈ O ∩ G
    rw [ψ.symm_apply_apply (x := ((cpB Ψ E F).oneVal q).1.1) hq.1.2]
    exact ⟨(b ((cpB Ψ E F).oneVal q).1.1).down.2, hbG _ hq.1.1⟩)
  have h12 := IsScSmoothRetractMap.scPair hb1 hsnd (C' := (univ ×ˢ univ) ×ˢ univ)
    (O' := (O ∩ G) ×ˢ univ) fun _ hp => ⟨hb1.mapsTo hp, mem_univ _⟩
  have hAA := ha₁.isScSmoothRetractMap_of_subset (p1bt4_relOpen (X := F.shift) hG)
    (C' := univ) (O' := univ) (O := (O ∩ G) ×ˢ univ)
    (show (O ∩ G) ×ˢ (univ : Set (F.shift 0)) ⊆ G ×ˢ univ from fun p hp => ⟨hp.1.2, mem_univ _⟩)
    (mapsTo_univ _ _)
  have hretOG : IsScRetract ((parDom V W).prod F.shift) ((univ ×ˢ univ) ×ˢ univ)
      ((O ∩ G) ×ˢ univ) :=
    (proposition_2_3_1_one hO hG).prod (isScRetract_univ F.shift)
  have h2 := hAA.comp h12 hretOG
  have heq : ∀ q ∈ (p1bt4P ∘ (cpB Ψ E F).oneVal) ⁻¹' Vb,
      scPair ((ψ' ∘ τ ∘ ψ.symm) ∘ ScBanach.prodFstOp ψ.model.E F.shift 0)
        (a₁ ∘ scPair ((saURetractChart hO o₀ ∘ b ∘ ψ.symm) ∘
          ScBanach.prodFstOp ψ.model.E F.shift 0) (ScBanach.prodSndOp ψ.model.E F.shift 0))
            (c₁ q) = c₂ (f₁ q) := by
    intro q hq
    have e := hval q hq.1.1
    refine Prod.ext ?_ ?_
    · change ψ' (τ (ψ.symm (ψ ((cpB Ψ E F).oneVal q).1.1))) =
        ψ' ((cpB Ψ' E' F').oneVal (f₁ q)).1.1
      rw [e, ψ.symm_apply_apply (x := ((cpB Ψ E F).oneVal q).1.1) hq.1.2]
      rfl
    · change a₁ ((b (ψ.symm (ψ ((cpB Ψ E F).oneVal q).1.1))).down.1,
          invFun (F.toBase 1) ((cpB Ψ E F).oneVal q).1.2.2) =
        invFun (F'.toBase 1) ((cpB Ψ' E' F').oneVal (f₁ q)).1.2.2
      rw [e, ψ.symm_apply_apply (x := ((cpB Ψ E F).oneVal q).1.1) hq.1.2]
      change _ = invFun (F'.toBase 1) (a (b ((cpB Ψ E F).oneVal q).1.1).down.1
        ((cpB Ψ E F).oneVal q).1.2.2)
      rw [(p1hsTb_mem (Ψ' := Ψ') (E := E) (E' := E') (τ := τ) (A := fun x => a (b x).down.1)
        (A₁ := fun ζ => a₁ ((b ((cpB Ψ E F).oneVal q).1.1).down.1, ζ))
        (fun ζ => haa _ (hbG _ hq.1.1) ζ) ((cpB Ψ E F).oneVal_mem q)).2,
        leftInverse_invFun (F'.toBase_injective 1)]
  refine (IsScSmoothRetractMap.scPair h1 h2 (C' := _) (O' := _) ?_).congr ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact (congrArg (· ∈ _) (heq q hq)).mpr (c₂.mapsTo_model _ (hVs' q hq))
  · rintro _ ⟨q, hq, rfl⟩
    refine (heq q hq).trans ?_
    change _ = c₂ (f₁ (c₁.symm (c₁ q)))
    rw [c₁.symm_apply_apply (hVs hq)]

/-- **Fibre isomorphisms depending on the base point over a local sc-diffeomorphism** give a
local strong bundle isomorphism of the trivial bundles. -/
theorem p1hs_locIso_var {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [FiniteDimensional ℝ V'] {W' : ScBanach} {O' : Set ((parDom V' W') 0)}
    {hO' : IsScRetract (parDom V' W') (univ ×ˢ univ) O'} {o₀' : O'} {b' : Ψ'.O → ULift.{1} O'}
    {G' : Set ((parDom V' W') 0)} {τ : Ψ.O → Ψ'.O} {σ : Ψ'.O → Ψ.O} {U' : Set Ψ'.O}
    (hτ : Ψ.P.IsScDiffeoOn Ψ'.P τ σ U U') (hb : Ψ.P.IsScSmoothOn (saUPolyR hO o₀) b U)
    (hG : IsOpen G) (hbG : ∀ x ∈ U, (b x).down.1 ∈ G) (ha : P1BvFib G a)
    (hb' : Ψ'.P.IsScSmoothOn (saUPolyR hO' o₀') b' U') (hG' : IsOpen G')
    (hbG' : ∀ z ∈ U', (b' z).down.1 ∈ G') {a' : (parDom V' W') 0 → F' 0 →L[ℝ] F 0}
    (ha' : P1BvFib G' a')
    (h₁ : ∀ x ∈ U, ∀ w, a' (b' (τ x)).down.1 (a (b x).down.1 w) = w)
    (h₂ : ∀ x ∈ U, ∀ w, a (b x).down.1 (a' (b' (τ x)).down.1 w) = w) :
    MBLocIso (cpB Ψ E F) (cpB Ψ' E' F') τ
      (p1hsTb (E := E) (E' := E') (fun x => a (b x).down.1) τ) U U' := by
  obtain ⟨a₁, -, haa⟩ := ha.ex
  obtain ⟨a₁', -, haa'⟩ := ha'.ex
  have i₁ : ∀ y : cpK Ψ E F, y.1.1 ∈ U → p1hsTb (E := E') (E' := E)
      (fun z => a' (b' z).down.1) σ
        (p1hsTb (E := E) (E' := E') (fun x => a (b x).down.1) τ y) = y := fun y hy =>
    p1hsTb_inv (hτ.left_inv _ hy) fun w => h₁ _ hy w
  have i₂ : ∀ y : cpK Ψ' E' F', y.1.1 ∈ U' → p1hsTb (E := E) (E' := E')
      (fun x => a (b x).down.1) τ
        (p1hsTb (E := E') (E' := E) (fun z => a' (b' z).down.1) σ y) = y := fun y hy =>
    p1hsTb_inv (hτ.right_inv _ hy) fun w => by
      have h := h₂ _ (hτ.mapsTo_inv hy) w
      rw [hτ.right_inv _ hy] at h
      exact h
  have v₁ : ∀ y, p1bt4P ((cpB Ψ E F).oneVal y) ∈ U →
      (cpB Ψ' E' F').oneVal (p1hsTb1 Ψ Ψ' E E' F F' (fun x => a (b x).down.1) τ y) =
        p1hsTb (E := E) (E' := E') (fun x => a (b x).down.1) τ ((cpB Ψ E F).oneVal y) :=
    fun y hy => p1hsTb1_val (A₁ := fun ζ => a₁ ((b ((cpB Ψ E F).oneVal y).1.1).down.1, ζ))
      fun ζ => haa _ (hbG _ hy) ζ
  have v₂ : ∀ y, p1bt4P ((cpB Ψ' E' F').oneVal y) ∈ U' →
      (cpB Ψ E F).oneVal (p1hsTb1 Ψ' Ψ E' E F' F (fun z => a' (b' z).down.1) σ y) =
        p1hsTb (E := E') (E' := E) (fun z => a' (b' z).down.1) σ ((cpB Ψ' E' F').oneVal y) :=
    fun y hy => p1hsTb1_val
      (A₁ := fun ζ => a₁' ((b' ((cpB Ψ' E' F').oneVal y).1.1).down.1, ζ))
      fun ζ => haa' _ (hbG' _ hy) ζ
  exact
    { covers := fun _ _ => rfl
      base := ⟨σ, hτ⟩
      zero := ⟨p1hsTb (E := E') (E' := E) (fun z => a' (b' z).down.1) σ,
        { isScSmoothOn := p1hsTb_smooth0 hτ.isScSmoothOn hb hG hbG ha
          isScSmoothOn_inv := p1hsTb_smooth0 hτ.isScSmoothOn_inv hb' hG' hbG' ha'
          mapsTo := fun _ hy => hτ.mapsTo hy
          mapsTo_inv := fun _ hy => hτ.mapsTo_inv hy
          left_inv := fun y hy => i₁ y hy
          right_inv := fun y hy => i₂ y hy }⟩
      one := ⟨p1hsTb1 Ψ Ψ' E E' F F' (fun x => a (b x).down.1) τ,
        p1hsTb1 Ψ' Ψ E' E F' F (fun z => a' (b' z).down.1) σ, v₁,
        { isScSmoothOn := p1hsTb_smooth1 hτ.isScSmoothOn hb hG hbG ha
          isScSmoothOn_inv := p1hsTb_smooth1 hτ.isScSmoothOn_inv hb' hG' hbG' ha'
          mapsTo := fun y hy => by
            change p1bt4P ((cpB Ψ' E' F').oneVal _) ∈ U'
            rw [v₁ y hy]; exact hτ.mapsTo hy
          mapsTo_inv := fun y hy => by
            change p1bt4P ((cpB Ψ E F).oneVal _) ∈ U
            rw [v₂ y hy]; exact hτ.mapsTo_inv hy
          left_inv := fun y hy => by
            apply (cpB Ψ E F).oneVal_injective
            rw [v₂ _ (by rw [v₁ y hy]; exact hτ.mapsTo hy), v₁ y hy]
            exact i₁ _ hy
          right_inv := fun y hy => by
            apply (cpB Ψ' E' F').oneVal_injective
            rw [v₁ _ (by rw [v₂ y hy]; exact hτ.mapsTo_inv hy), v₂ y hy]
            exact i₂ _ hy }⟩ }

end Smooth

end GWMemoir
