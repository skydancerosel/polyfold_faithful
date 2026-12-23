import GWMemoir.P1Zb6
import GWMemoir.P1OrjL3
import GWMemoir.P1BunV5

/-!
# The comparison of the smooth charts of two families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 (p. 72) and
Proposition 3.39 (p. 98), for two families of charts, on their smooth charts.

* `p1zbK T τ`: the map `(q, (0, w)) ↦ (τ q, (0, T w))` of trivial bundles;
  **`p1zb_locIso_const`**: for an sc-isomorphism `T` of the fibres it is a local strong bundle
  isomorphism over every local sc-diffeomorphism `τ`;
* **`p1zb_fib_op`**: the change of atlas and weights on the `(0,1)`-forms along the identity;
* **`p1zb_loc_smsm`**: the smooth charts of two families are comparable, with forms.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Trivial bundles -/

section Triv

variable {Cat Cat' : GroupoidalCategory.{1}} {Ψ : Cat.Uniformizer} {Ψ' : Cat'.Uniformizer}
  {E E' F F' : ScBanach}

/-- **The map `(q, (0, w)) ↦ (τ q, (0, T w))`.** -/
def p1zbK (T : ScOperator F F') (τ : Ψ.O → Ψ'.O) (y : cpK Ψ E F) : cpK Ψ' E' F' :=
  ⟨(τ y.1.1, (lmPt, T 0 y.1.2.2)), rfl⟩

/-- **It is sc-smooth on `[0]`.** -/
theorem p1zbK_smooth0 (T : ScOperator F F') {τ : Ψ.O → Ψ'.O} {U : Set Ψ.O}
    (hτ : Ψ.P.IsScSmoothOn Ψ'.P τ U) :
    (cpB Ψ E F).toMPolyfold0.IsScSmoothOn (cpB Ψ' E' F').toMPolyfold0
      (p1zbK (E := E) (E' := E') T τ) (p1bt4P ⁻¹' U) := by
  have hU := hτ.isOpen
  have hPc : Continuous (p1bt4P (Ψ := Ψ) (E := E) (F := F)) := continuous_pullbackProj _ _
  refine p1bt4_ofCharts (hU.preimage hPc) fun y hy => ?_
  obtain ⟨⟨c, ψ, hψ, hmaps, RZ, hRZ, hsm⟩, hd, hz⟩ :=
    PullbackChartData.exists_mem_atlas (iaBundle E F) (cp_isScSmoothMap_f Ψ E) y
  obtain rfl := mem_singleton_iff.1 hd
  have hmem := (iaBundle E F).toChart_mem_pullback_atlas (cp_isScSmoothMap_f Ψ E)
    (d := ⟨_, ψ, hψ, hmaps, RZ, hRZ, hsm⟩) hd y
  obtain ⟨⟨c', ψ', hψ', hmaps', RZ', hRZ', hsm'⟩, hd', hz'⟩ :=
    PullbackChartData.exists_mem_atlas (iaBundle E' F') (cp_isScSmoothMap_f Ψ' E')
      (p1zbK (E := E) (E' := E') T τ y)
  obtain rfl := mem_singleton_iff.1 hd'
  have hmem' := (iaBundle E' F').toChart_mem_pullback_atlas (cp_isScSmoothMap_f Ψ' E')
    (d := ⟨_, ψ', hψ', hmaps', RZ', hRZ', hsm'⟩) hd' (p1zbK (E := E) (E' := E') T τ y)
  have hVbo : IsOpen ((U ∩ ψ.source) ∩ τ ⁻¹' ψ'.source) :=
    (hτ.continuousOn.mono inter_subset_left).isOpen_inter_preimage (hU.inter ψ.isOpen_source)
      ψ'.isOpen_source
  set Vb := (U ∩ ψ.source) ∩ τ ⁻¹' ψ'.source with hVb
  have hVo : IsOpen (p1bt4P (Ψ := Ψ) (E := E) (F := F) ⁻¹' Vb) := hVbo.preimage hPc
  set c₁ := (PullbackChartData.toChart ⟨_, ψ, hψ, hmaps, RZ, hRZ, hsm⟩ y).toMChart
    (cpB Ψ E F).continuous with hc₁
  set c₂ := (PullbackChartData.toChart ⟨_, ψ', hψ', hmaps', RZ', hRZ', hsm'⟩
    (p1zbK (E := E) (E' := E') T τ y)).toMChart (cpB Ψ' E' F').continuous with hc₂
  have hVs : p1bt4P ⁻¹' Vb ⊆ c₁.source := fun q hq => hq.1.2
  refine ⟨c₁, c₂, p1bt4P ⁻¹' Vb, (cpB Ψ E F).isChart_toMChart hmem,
    (cpB Ψ' E' F').isChart_toMChart hmem', hVo, ⟨⟨hy, hz⟩, hz'⟩, fun q hq => ⟨hq.1.1, hq.1.2⟩,
    fun q hq => hq.2, ?_⟩
  have hbase := hτ.smooth ψ ψ' hψ hψ' _ hVbo (fun z hz => hz.1) fun z hz => hz.2
  have hretV := c₁.isScRetract_image hVs hVo
  have hretB := ψ.isScRetract_image (fun _ hz => hz.1.2) hVbo
  have hfst := (ScBanach.prodFstOp ψ.model.E F).isScSmoothRetractMap hretV
    (C₁ := ψ.model.C) (O₁ := ψ '' Vb) (by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨q.1.1, hq, rfl⟩)
  have h1 := hbase.comp hfst hretB
  have h2 := (T.comp (ScBanach.prodSndOp ψ.model.E F)).isScSmoothRetractMap hretV
    (C₁ := univ) (O₁ := univ) (mapsTo_univ _ _)
  have heq : ∀ q ∈ p1bt4P ⁻¹' Vb,
      scPair ((ψ' ∘ τ ∘ ψ.symm) ∘ ScBanach.prodFstOp ψ.model.E F 0)
        (T.comp (ScBanach.prodSndOp ψ.model.E F) 0) (c₁ q) =
          c₂ (p1zbK (E := E) (E' := E') T τ q) := by
    intro q hq
    refine Prod.ext ?_ rfl
    change ψ' (τ (ψ.symm (ψ q.1.1))) = ψ' (τ q.1.1)
    rw [ψ.symm_apply_apply (x := q.1.1) hq.1.2]
  refine (IsScSmoothRetractMap.scPair h1 h2 (C' := _) (O' := _) ?_).congr ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact (congrArg (· ∈ _) (heq q hq)).mpr (c₂.mapsTo_model _ (show _ ∈ c₂.source from hq.2))
  · rintro _ ⟨q, hq, rfl⟩
    refine (heq q hq).trans ?_
    change _ = c₂ (p1zbK (E := E) (E' := E') T τ (c₁.symm (c₁ q)))
    rw [c₁.symm_apply_apply (hVs hq)]

lemma p1zbK_mem (T : ScOperator F F') (τ : Ψ.O → Ψ'.O) {y : cpK Ψ E F}
    (hy : y ∈ (cpB Ψ E F).oneSet) :
    p1zbK (E := E) (E' := E') T τ y ∈ (cpB Ψ' E' F').oneSet ∧
      T 0 y.1.2.2 = F'.toBase 1 (T 1 (invFun (F.toBase 1) y.1.2.2)) := by
  have e : T 0 y.1.2.2 = F'.toBase 1 (T 1 (invFun (F.toBase 1) y.1.2.2)) := by
    rw [T.toBase_comm, invFun_eq (p1bt4_memC.1 hy)]
  exact ⟨p1bt4_memC.2 ⟨_, e.symm⟩, e⟩

/-- **The map on `[1]`.** -/
def p1zbK1 (T : ScOperator F F') (τ : Ψ.O → Ψ'.O) (y : (cpB Ψ E F).One) : (cpB Ψ' E' F').One :=
  (cpB Ψ' E' F').oneMk _ (p1zbK_mem (E' := E') T τ ((cpB Ψ E F).oneVal_mem y)).1

lemma p1zbK1_val (T : ScOperator F F') (τ : Ψ.O → Ψ'.O) (y : (cpB Ψ E F).One) :
    (cpB Ψ' E' F').oneVal (p1zbK1 (E' := E') T τ y) =
      p1zbK (E := E) (E' := E') T τ ((cpB Ψ E F).oneVal y) := rfl

/-- **It is sc-smooth on `[1]`.** -/
theorem p1zbK_smooth1 (T : ScOperator F F') {τ : Ψ.O → Ψ'.O} {U : Set Ψ.O}
    (hτ : Ψ.P.IsScSmoothOn Ψ'.P τ U) :
    (cpB Ψ E F).toMPolyfold1.IsScSmoothOn (cpB Ψ' E' F').toMPolyfold1
      (p1zbK1 (E := E) (E' := E') T τ) ((p1bt4P ∘ (cpB Ψ E F).oneVal) ⁻¹' U) := by
  have hU := hτ.isOpen
  have hPc : Continuous (p1bt4P ∘ (cpB Ψ E F).oneVal) :=
    (continuous_pullbackProj _ _).comp (cpB Ψ E F).continuous_oneVal
  refine p1bt4_ofCharts (hU.preimage hPc) fun y hy => ?_
  obtain ⟨⟨c, ψ, hψ, hmaps, RZ, hRZ, hsm⟩, hd, hz⟩ :=
    PullbackChartData.exists_mem_atlas (iaBundle E F) (cp_isScSmoothMap_f Ψ E)
      ((cpB Ψ E F).oneVal y)
  obtain rfl := mem_singleton_iff.1 hd
  have hmem := (iaBundle E F).toChart_mem_pullback_atlas (cp_isScSmoothMap_f Ψ E)
    (d := ⟨_, ψ, hψ, hmaps, RZ, hRZ, hsm⟩) hd ((cpB Ψ E F).oneVal y)
  obtain ⟨⟨c', ψ', hψ', hmaps', RZ', hRZ', hsm'⟩, hd', hz'⟩ :=
    PullbackChartData.exists_mem_atlas (iaBundle E' F') (cp_isScSmoothMap_f Ψ' E')
      (p1zbK (E := E) (E' := E') T τ ((cpB Ψ E F).oneVal y))
  obtain rfl := mem_singleton_iff.1 hd'
  have hmem' := (iaBundle E' F').toChart_mem_pullback_atlas (cp_isScSmoothMap_f Ψ' E')
    (d := ⟨_, ψ', hψ', hmaps', RZ', hRZ', hsm'⟩) hd'
    (p1zbK (E := E) (E' := E') T τ ((cpB Ψ E F).oneVal y))
  have hVbo : IsOpen ((U ∩ ψ.source) ∩ τ ⁻¹' ψ'.source) :=
    (hτ.continuousOn.mono inter_subset_left).isOpen_inter_preimage (hU.inter ψ.isOpen_source)
      ψ'.isOpen_source
  set Vb := (U ∩ ψ.source) ∩ τ ⁻¹' ψ'.source with hVb
  have hVo : IsOpen ((p1bt4P ∘ (cpB Ψ E F).oneVal) ⁻¹' Vb) := hVbo.preimage hPc
  set c₁ := oneChart (B := cpB Ψ E F) hmem y with hc₁
  set c₂ := oneChart (B := cpB Ψ' E' F') hmem' (p1zbK1 (E := E) (E' := E') T τ y) with hc₂
  have hVs : (p1bt4P ∘ (cpB Ψ E F).oneVal) ⁻¹' Vb ⊆ c₁.source := fun q hq => hq.1.2
  have hVs' : ∀ q ∈ (p1bt4P ∘ (cpB Ψ E F).oneVal) ⁻¹' Vb,
      p1zbK1 (E := E) (E' := E') T τ q ∈ c₂.source := fun q hq => hq.2
  refine ⟨c₁, c₂, _, (cpB Ψ E F).isChart_oneChart hmem _,
    (cpB Ψ' E' F').isChart_oneChart hmem' _, hVo, ⟨⟨hy, hz⟩, hz'⟩, fun q hq => ⟨hq.1.1, hVs hq⟩,
    hVs', ?_⟩
  have hbase := hτ.smooth ψ ψ' hψ hψ' _ hVbo (fun z hz => hz.1) fun z hz => hz.2
  have hretV := c₁.isScRetract_image hVs hVo
  have hretB := ψ.isScRetract_image (fun _ hz => hz.1.2) hVbo
  have hfst := (ScBanach.prodFstOp ψ.model.E F.shift).isScSmoothRetractMap hretV
    (C₁ := ψ.model.C) (O₁ := ψ '' Vb) (by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨((cpB Ψ E F).oneVal q).1.1, hq, rfl⟩)
  have h1 := hbase.comp hfst hretB
  have h2 := (T.shiftOp.comp (ScBanach.prodSndOp ψ.model.E F.shift)).isScSmoothRetractMap hretV
    (C₁ := univ) (O₁ := univ) (mapsTo_univ _ _)
  have heq : ∀ q ∈ (p1bt4P ∘ (cpB Ψ E F).oneVal) ⁻¹' Vb,
      scPair ((ψ' ∘ τ ∘ ψ.symm) ∘ ScBanach.prodFstOp ψ.model.E F.shift 0)
        (T.shiftOp.comp (ScBanach.prodSndOp ψ.model.E F.shift) 0) (c₁ q) =
          c₂ (p1zbK1 (E := E) (E' := E') T τ q) := by
    intro q hq
    refine Prod.ext ?_ ?_
    · change ψ' (τ (ψ.symm (ψ ((cpB Ψ E F).oneVal q).1.1))) = ψ' (τ ((cpB Ψ E F).oneVal q).1.1)
      rw [ψ.symm_apply_apply (x := ((cpB Ψ E F).oneVal q).1.1) hq.1.2]
    · change T 1 (invFun (F.toBase 1) ((cpB Ψ E F).oneVal q).1.2.2) =
        invFun (F'.toBase 1) (T 0 ((cpB Ψ E F).oneVal q).1.2.2)
      rw [(p1zbK_mem (E := E) (E' := E') T τ ((cpB Ψ E F).oneVal_mem q)).2,
        leftInverse_invFun (F'.toBase_injective 1)]
  refine (IsScSmoothRetractMap.scPair h1 h2 (C' := _) (O' := _) ?_).congr ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact (congrArg (· ∈ _) (heq q hq)).mpr (c₂.mapsTo_model _ (hVs' q hq))
  · rintro _ ⟨q, hq, rfl⟩
    refine (heq q hq).trans ?_
    change _ = c₂ (p1zbK1 (E := E) (E' := E') T τ (c₁.symm (c₁ q)))
    rw [c₁.symm_apply_apply (hVs hq)]

lemma p1zbK_inv {T : ScOperator F F'} {T' : ScOperator F' F} (hT : ∀ w, T' 0 (T 0 w) = w)
    {τ : Ψ.O → Ψ'.O} {σ : Ψ'.O → Ψ.O} {y : cpK Ψ E F} (hy : σ (τ y.1.1) = y.1.1) :
    p1zbK (E := E') (E' := E) T' σ (p1zbK (E := E) (E' := E') T τ y) = y := by
  apply Subtype.ext
  change (σ (τ y.1.1), (lmPt, T' 0 (T 0 y.1.2.2))) = y.1
  rw [hy, hT]
  exact Prod.ext rfl (Prod.ext y.2.symm rfl)

/-- **A constant sc-isomorphism of the fibres over a local sc-diffeomorphism** is a local strong
bundle isomorphism of the trivial bundles. -/
theorem p1zb_locIso_const {T : ScOperator F F'} {T' : ScOperator F' F}
    (h₁ : ∀ w, T' 0 (T 0 w) = w) (h₂ : ∀ w, T 0 (T' 0 w) = w) {τ : Ψ.O → Ψ'.O} {σ : Ψ'.O → Ψ.O}
    {U : Set Ψ.O} {U' : Set Ψ'.O} (hτ : Ψ.P.IsScDiffeoOn Ψ'.P τ σ U U') :
    MBLocIso (cpB Ψ E F) (cpB Ψ' E' F') τ (p1zbK (E := E) (E' := E') T τ) U U' where
  covers _ _ := rfl
  base := ⟨σ, hτ⟩
  zero := ⟨p1zbK (E := E') (E' := E) T' σ,
    { isScSmoothOn := p1zbK_smooth0 T hτ.isScSmoothOn
      isScSmoothOn_inv := p1zbK_smooth0 T' hτ.isScSmoothOn_inv
      mapsTo := fun _ hy => hτ.mapsTo hy
      mapsTo_inv := fun _ hy => hτ.mapsTo_inv hy
      left_inv := fun _ hy => p1zbK_inv h₁ (hτ.left_inv _ hy)
      right_inv := fun _ hy => p1zbK_inv h₂ (hτ.right_inv _ hy) }⟩
  one := ⟨p1zbK1 T τ, p1zbK1 T' σ, fun _ _ => rfl,
    { isScSmoothOn := p1zbK_smooth1 T hτ.isScSmoothOn
      isScSmoothOn_inv := p1zbK_smooth1 T' hτ.isScSmoothOn_inv
      mapsTo := fun _ hy => hτ.mapsTo hy
      mapsTo_inv := fun _ hy => hτ.mapsTo_inv hy
      left_inv := fun _ hy => (cpB Ψ E F).oneVal_injective (p1zbK_inv h₁ (hτ.left_inv _ hy))
      right_inv := fun _ hy =>
        (cpB Ψ' E' F').oneVal_injective (p1zbK_inv h₂ (hτ.right_inv _ hy)) }⟩

/-- **It is continuous and linear on the fibres.** -/
theorem p1zbK_fib (T : ScOperator F F') (τ : Ψ.O → Ψ'.O) (x : Ψ.O) :
    ∃ t : p1bt4P (Ψ := Ψ) (E := E) (F := F) ⁻¹' {x} →L[ℝ]
        p1bt4P (Ψ := Ψ') (E := E') (F := F') ⁻¹' {τ x},
      ∀ k, (t k : cpK Ψ' E' F') = p1zbK (E := E) (E' := E') T τ k := by
  let a : p1bt4P (Ψ := Ψ) (E := E) (F := F) ⁻¹' {x} ≃L[ℝ] F 0 :=
    (pullbackFiberCLE x).trans (cpFibCLE E F _)
  let b : p1bt4P (Ψ := Ψ') (E := E') (F := F') ⁻¹' {τ x} ≃L[ℝ] F' 0 :=
    (pullbackFiberCLE (τ x)).trans (cpFibCLE E' F' _)
  refine ⟨(b.symm : F' 0 →L[ℝ] _).comp ((T 0).comp (a : _ →L[ℝ] F 0)), ?_⟩
  rintro ⟨k, rfl⟩
  rfl

end Triv

/-! ## 2. The change of atlas and weights on the fibre -/

/-- **The change of atlas and weights** on the `(0,1)`-forms along the identity. -/
theorem p1zb_fib_op {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    {A' : SectionAtlas (E := E2) sphere3 ncMU} (hA' : DiscsInCharts A') (δ' : ℕ → ℝ)
    (h0' : 0 ≤ δ' 0) (hmono' : StrictMono δ') :
    ∃ T : ScOperator (s2FibSc jStd hA δ h0 hmono) (s2FibSc jStd hA' δ' h0' hmono'),
      ∀ (ζ : Form E2 sphere3) (w), IsAntiOff jStd sphere3 ncMU ζ →
        IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) ζ w.1 →
          IsFormRep (A := A') (δ := δ') (h0 := h0') (hmono := hmono') ζ (T 0 w).1 := by
  obtain ⟨P, hP⟩ := p1bu1_exists_fibProj (X := sphere3) rfl sphere3_chartsOnto contMDiff_ncMU jStd
    A' hA' δ' h0' hmono' (ncM_formsDense δ' h0' hmono' jStd A' hA')
  obtain ⟨I, hI⟩ := p1oll_inc_op contMDiff_ncMU A hA δ h0 hmono A δ h0 hmono
  obtain ⟨R, hR⟩ := p1oll_ret_op contMDiff_ncMU A' hA' δ' h0' hmono' A δ h0 hmono
  refine ⟨P.comp (R.comp (I.comp (p1ncbIncl (ncM_formsDense δ h0 hmono jStd A hA)))),
    fun ζ w ha hw => ?_⟩
  have f := hR _ _ (hI _ _ hw)
  have e : p1bvMl (fun y => retrD (ncMU y)) (p1bvMl (fun y => incD (ncMU y)) ζ) = ζ := by
    refine funext fun y : S2 => ContinuousLinearMap.ext fun x => ?_
    exact retrD_incD (ncMU y) (ζ y x)
  replace f := (congrArg (fun r => IsFormRep (A := A') (δ := δ') (h0 := h0') (hmono := hmono')
    r _) e).mp f
  have hmem := formsSub_le jStd A' δ' h0' hmono' ⟨_, ha, f⟩
  exact (congrArg (fun r => IsFormRep (A := A') (δ := δ') (h0 := h0') (hmono := hmono') ζ r)
    (congrArg Subtype.val (hP _ hmem))).mpr f

/-! ## 3. The smooth charts of two families -/

section SmSm

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **The relation `Rep` on the smooth chart**, for every inverse of the transport. -/
theorem p1zb_sm_rep (x : (p1gbΨ D In h322 .sm).O) (v : (p1gbBsm D In h322).rep.L x)
    (ζ : Form E2 sphere3) {Ki : S2 → E2 →L[ℝ] E2}
    (hK : ∀ y, (p1bvLS x.1 (p1H0Sec D.hAs D.δs D.h0s D.hmonos x.2.down.1.1) y).comp (Ki y) =
      ContinuousLinearMap.id ℝ E2) :
    (p1bz10Sm D In h322 x).Rep v ζ ↔
      (∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd
        (p1SmU D.hAs D.δs D.h0s D.hmonos x.1 x.2.down.1 y) y) ∧
      IsFormRep (A := D.As) (δ := D.δs) (h0 := D.h0s) (hmono := D.hmonos)
        (fun y : S2 => (Ki y).comp (ζ y)) v.1.down.1 := by
  have key : ∀ {K : S2 → E2 →L[ℝ] E2},
      (∀ y, (K y).comp (p1bvLS x.1 (p1H0Sec D.hAs D.δs D.h0s D.hmonos x.2.down.1.1) y) =
        ContinuousLinearMap.id ℝ E2) → K = Ki := fun {K} h => funext fun y => by
    have h1 := congrArg (fun T => T.comp (Ki y)) (h y)
    beta_reduce at h1
    rw [ContinuousLinearMap.comp_assoc, hK, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp] at h1
    exact h1
  have hU := fun y => ((p1Sm_section_eq D.hAs D.GS D.δs D.h0s D.hmonos x.1
    (((mem_ball_zero_iff.1 x.2.down.2).trans_le
      ((min_le_right _ _).trans ((s2RegRad_le_eta D.As).trans (s2EtaRad_le jStd D.As)))) :
        ‖x.2.down.1‖ < s2Rad jStd D.As)).2 y).1
  have e := key (K := fun y => (p1bz10_tr (p1MobAut x.1) ncM_localAddition (ncMU y)
    (p1H0Sec D.hAs D.δs D.h0s D.hmonos x.2.down.1.1 y) (hU y)).choose) fun y =>
      (p1bz10_tr (p1MobAut x.1) ncM_localAddition (ncMU y)
        (p1H0Sec D.hAs D.δs D.h0s D.hmonos x.2.down.1.1 y) (hU y)).choose_spec.2
  have e' := congrArg (fun K : S2 → E2 →L[ℝ] E2 => IsFormRep (A := D.As) (δ := D.δs)
    (h0 := D.h0s) (hmono := D.hmonos) (fun y : S2 => (K y).comp (ζ y)) v.1.down.1) e
  exact and_congr_right fun _ => Iff.of_eq e'

end SmSm

section Two

variable {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) {X Y : P1zbFam}
  (hX : P1zbAdm σ X) (hY : P1zbAdm σ Y) (HX : P1zbIn X) (HY : P1zbIn Y)

/-- **Isomorphic objects of the smooth charts of two families**: the isomorphism is the identity,
and the points of `Conf₃(S²)` and the sections agree. -/
theorem p1zb_sm_iso (x : (p1g2Psi X.F .sm).O) (y : (p1g2Psi Y.F .sm).O)
    (f : (p1zfo X.F .sm x).Iso (p1zfo Y.F .sm y)) :
    (∀ z : S2, f.φ.φ z = z) ∧ x.1 = y.1 ∧
      p1H0Sec X.F.hAs X.F.δs X.F.h0s X.F.hmonos x.2.down.1.1 =
        p1H0Sec Y.F.hAs Y.F.δs Y.F.h0s Y.F.hmonos y.2.down.1.1 := by
  have hid : ∀ z : S2, f.φ.φ z = z := p1sm_sphere3_iso_apply f.φ
  have h : ∀ z, p1SmU Y.F.hAs Y.F.δs Y.F.h0s Y.F.hmonos y.1 y.2.down.1 z =
      p1SmU X.F.hAs X.F.δs X.F.h0s X.F.hmonos x.1 x.2.down.1 z := fun z => by
    have h1 := f.comm z
    have h2 : f.φ.φ z = z := hid z
    rw [h2] at h1
    exact h1
  have hpt : ∀ i, p1Pt x.1 i = p1Pt y.1 i := fun i => by
    rw [← p1SmU_eval X.F.hAs X.F.δs X.F.h0s X.F.hmonos x.1 x.2.down.1 i,
      ← p1SmU_eval Y.F.hAs Y.F.δs Y.F.h0s Y.F.hmonos y.1 y.2.down.1 i, h]
  have hp : x.1 = y.1 := Subtype.ext (Prod.ext (hpt 0) (Prod.ext (hpt 1) (hpt 2)))
  refine ⟨hid, hp, funext fun z => p1sm_ex_inj z (p1Mob_injective x.1 ?_)⟩
  have h3 := h z
  rw [p1SmU, p1SmU, ← hp] at h3
  exact h3.symm

include S hX hY in
/-- **The smooth charts of two families are comparable**, with forms. -/
theorem p1zb_loc_smsm : P1zbLoc (p1zbW X HX .sm) (p1zbW Y HY .sm) := by
  intro q q' hi
  have aX := S.adm hX
  have aY := S.adm hY
  obtain ⟨V, τ, g, hVo, hq, hqq, hiso, hd⟩ :=
    p1zf_cross aX.ok aY.ok aX.charts aY.charts .sm .sm q q' hi
  obtain ⟨T, hT⟩ := p1zb_fib_op X.F.hAs X.F.δs X.F.h0s X.F.hmonos Y.F.hAs Y.F.δs Y.F.h0s
    Y.F.hmonos
  obtain ⟨T', hT'⟩ := p1zb_fib_op Y.F.hAs Y.F.δs Y.F.h0s Y.F.hmonos X.F.hAs X.F.δs X.F.h0s
    X.F.hmonos
  have h₁ : ∀ w, T' 0 (T 0 w) = w := fun w => by
    obtain ⟨ζ, ha, hr⟩ := p1bz9_ex_form w.2
    exact Subtype.ext ((hT' ζ _ ha (hT ζ _ ha hr)).unique hr)
  have h₂ : ∀ w, T 0 (T' 0 w) = w := fun w => by
    obtain ⟨ζ, ha, hr⟩ := p1bz9_ex_form w.2
    exact Subtype.ext ((hT ζ _ ha (hT' ζ _ ha hr)).unique hr)
  let Θ : (p1zbW X HX .sm).K → (p1zbW Y HY .sm).K := p1zbK T τ
  have hl : MBLocIso (p1zbW X HX .sm).B (p1zbW Y HY .sm).B τ Θ V (τ '' V) :=
    p1zb_locIso_const h₁ h₂ hd
  refine ⟨V, _, τ, Θ, hq, hqq, hl, hiso, fun x hx => ?_, fun k hk f => ?_⟩
  · exact p1zbK_fib (Ψ := p1g2Psi X.F .sm) (Ψ' := p1g2Psi Y.F .sm) T τ x
  · obtain ⟨hid, hp, hs⟩ := p1zb_sm_iso (X := X) (Y := Y) _ _ f
    let x : (p1g2Psi X.F .sm).O := (p1zbW X HX .sm).p k
    let y : (p1g2Psi Y.F .sm).O := τ x
    replace hp : x.1 = y.1 := hp
    replace hs : p1H0Sec X.F.hAs X.F.δs X.F.h0s X.F.hmonos x.2.down.1.1 =
        p1H0Sec Y.F.hAs Y.F.δs Y.F.h0s Y.F.hmonos y.2.down.1.1 := hs
    have hU := fun y => ((p1Sm_section_eq X.F.hAs X.F.GS X.F.δs X.F.h0s X.F.hmonos x.1
      (((mem_ball_zero_iff.1 x.2.down.2).trans_le
        ((min_le_right _ _).trans ((s2RegRad_le_eta X.F.As).trans (s2EtaRad_le jStd X.F.As)))) :
          ‖x.2.down.1‖ < s2Rad jStd X.F.As)).2 y).1
    choose Ki hK hK' using fun y => p1bz10_tr (p1MobAut x.1) ncM_localAddition (ncMU y)
      (p1H0Sec X.F.hAs X.F.δs X.F.h0s X.F.hmonos x.2.down.1.1 y) (hU y)
    have r₁ := fun ζ => p1zb_sm_rep X.F HX.choose HX.choose_spec x
      ((p1gbBsm X.F HX.choose HX.choose_spec).fiber _ ⟨k, rfl⟩) ζ hK
    have hK₀ := hK
    rw [hp, hs] at hK
    have r₂ := fun ζ => p1zb_sm_rep Y.F HY.choose HY.choose_spec y
      ((p1gbBsm Y.F HY.choose HY.choose_spec).fiber _ ⟨Θ k, rfl⟩) ζ hK
    have hu : p1SmU X.F.hAs X.F.δs X.F.h0s X.F.hmonos x.1 x.2.down.1 =
        p1SmU Y.F.hAs Y.F.δs Y.F.h0s Y.F.hmonos y.1 y.2.down.1 := by
      unfold p1SmU
      rw [hp, hs]
    have hanti : ∀ ζ : Form E2 sphere3, (∀ z : S2, ζ z ∈ sphere3.antiLinearForms jStd
        (p1SmU X.F.hAs X.F.δs X.F.h0s X.F.hmonos x.1 x.2.down.1 z) z) →
        IsAntiOff jStd sphere3 ncMU fun z : S2 => (Ki z).comp (ζ z) := fun ζ hζ =>
      p1bvg_mz_anti hK₀ hK' hζ
    have hidi : ∀ z : S2, f.symm.φ.φ z = z := p1sm_sphere3_iso_apply f.symm.φ
    have e₁ : ∀ ζ : Form E2 sphere3, f.symm.φ.pullbackForm ζ = ζ := fun ζ =>
      NodalSurface.Iso.pullbackForm_of_eq_id (X := sphere3) f.symm.φ hidi ζ
    have e₂ : ∀ ζ : Form E2 sphere3, f.φ.pullbackForm ζ = ζ := fun ζ =>
      NodalSurface.Iso.pullbackForm_of_eq_id (X := sphere3) f.φ hid ζ
    refine ⟨fun ξ hξ => ?_, fun ξ hξ => ?_⟩
    · have h1 := (r₁ ξ).1 hξ
      have h2 := (r₂ ξ).2 ⟨hu ▸ h1.1, hT _ _ (hanti ξ h1.1) h1.2⟩
      exact (congrArg ((p1zbW Y HY .sm).Rep (Θ k)) (e₁ ξ)).mpr h2
    · have h1 := (r₂ ξ).1 hξ
      have h0 := hu.symm ▸ h1.1
      have h3 := hT' _ _ (hanti ξ h0) h1.2
      have h2 := (r₁ ξ).2 ⟨h0, (congrArg (fun w => IsFormRep (A := X.F.As) (δ := X.F.δs)
        (h0 := X.F.h0s) (hmono := X.F.hmonos) (fun z : S2 => (Ki z).comp (ξ z))
          (Subtype.val w)) (h₁ _)).mp h3⟩
      exact (congrArg ((p1zbW X HX .sm).Rep k) (e₂ ξ)).mpr h2

end Two

end GWMemoir
