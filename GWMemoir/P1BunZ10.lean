import GWMemoir.P1BunZ9
import GWMemoir.P1BunZ1

/-!
# Realisations of the fibres by `(0,1)`-forms: the smooth chart and the nodal points of `N_{s,j}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8: the fibre of
`W` over a stable map and `∂̄_J`), (4.2) (p. 102: the section `Γ⁻¹ ∂̄(exp_u η)` of a chart) and
Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the family `P1GData2`.

A chart of `W` carries a form `ζ` along the map `u = exp_{u₀}(η)` (followed by a holomorphic
automorphism of `S²`) to the form `𝓛⁻¹ ζ` along the centre `u₀`, `𝓛(y) : T_{u₀(y)} S² → T_{u(y)} S²`
the transport.  A vector of the fibre represents `ζ` when its blocks represent `𝓛⁻¹ ζ`.

* `p1bz10_congr`: forms which agree off the nodal points have the same representatives;
* `P1Bz10At`: a realisation at one point, with the complex structure; `p1bz10Real`: realisations
  at all points give `P1Bz7Real`, with the property of `J` used in `GWMemoir.p1bz7_cxFor`;
* **`p1bz10Val`**: the realisation from a transport `𝓛`;
* **`p1bz10Sm`**: at every point of the smooth chart; **`p1bz10N0`**: at every point `(0, η)` of
  `N_{s,j}`, the stable maps with one node;
* **`p1bz10_nil_witness`**: on the family with the smooth chart alone, the hypotheses of
  `GWMemoir.p1bz8_ordTrans_w13` and `GWMemoir.p1bz8_cxFor_w13` hold together.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Forms which agree off the nodal points -/

section Congr

variable {m : ℕ} {X : NodalSurface m} {u : X.S → S2} {A : SectionAtlas (E := E2) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- A set of points of the cylinder with one value of `s` is null. -/
lemma p1bz10_null {S : Set (ℝ × ℝ)} (h : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1) : cyl S = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact measure_empty
  · refine measure_mono_null (t := {q.1} ×ˢ univ) (fun p hp => ⟨h p hp q hq, mem_univ _⟩) ?_
    rw [cyl, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- The neck coordinates meet the nodal points in a null set. -/
lemma p1bz10_ae_polar (j : Fin A.nn) : ∀ᵐ p ∂cyl, A.s0 j ≤ p.1 →
    ∀ q ∈ X.nodes, X.polar (A.hol j) p ∉ q := by
  have h : ∀ᵐ p ∂cyl, ∀ i : Fin A.nn, ¬ (A.s0 j ≤ p.1 ∧ X.polar (A.hol j) p = A.node i) := by
    refine ae_all_iff.2 fun i => ?_
    rw [ae_iff]
    simp only [not_not]
    refine p1bz10_null fun p hp q hq => (expPolar_injOn ?_).1
    have h1 := (A.neck_chart j p hp.1).1
    have h2 := (A.neck_chart j q hq.1).1
    exact (A.hol j).symm.injOn h1 h2 (hp.2.trans hq.2.symm)
  filter_upwards [h] with p hp hs q hq hpq
  obtain ⟨i, hi⟩ := A.nodal_node q hq _ hpq
  exact hp i ⟨hs, hi.symm⟩

/-- **Forms which agree off the nodal points have the same representatives.** -/
theorem p1bz10_congr {ξ ξ' : Form E2 X} (h : ∀ y, (∀ q ∈ X.nodes, y ∉ q) → ξ y = ξ' y)
    {v : (fibreBlocks A δ h0 hmono) 0} (hv : IsFormRep ξ v) : IsFormRep ξ' v := by
  refine ⟨fun i d k => (hv.1 i d k).trans (EventuallyEq.of_eq (funext fun p => ?_)),
    fun j k => (hv.2 j k).trans ?_⟩
  · simp only [formDiscRep]
    by_cases hc : discCut p = 0
    · rw [hc, zero_mul, zero_mul]
    · simp only [formAt]
      rw [h _ (A.disc_avoid i p (discD_of_discCut_ne hc))]
  · filter_upwards [p1bz10_ae_polar (A := A) j] with p hp
    simp only [formNeckRep]
    by_cases hs : p.1 - A.s0 j ≤ 0
    · rw [Real.smoothTransition.zero_of_nonpos hs, zero_mul, zero_mul]
    · simp only [NodalSurface.formInPolar]
      rw [h _ (hp (by linarith [not_le.1 hs]))]

end Congr

/-! ## 2. A realisation at one point -/

section At

/-- **A realisation at one point**: the relation "`v` represents `ζ`" between a fibre `L` with
the value `g₀` of the section and the complex structure `J`, and the forms on `X` along `u`. -/
structure P1Bz10At (L : Type 1) (g₀ : L) (J : L → L) {m : ℕ} (X : NodalSurface m)
    (u : X.S → S2) where
  Rep : L → Form E2 X → Prop
  ex : ∀ v, ∃ ζ, Rep v ζ
  uniq : ∀ v w ζ, Rep v ζ → Rep w ζ → v = w
  sec : Rep g₀ (X.dbar jStd u)
  cx : ∀ v ζ, Rep v ζ → Rep (J v) fun p => (ζ p).comp (X.j.J p)

variable {m : ℕ} {X : NodalSurface m} {u₀ u : X.S → S2} (A : SectionAtlas (E := E2) X u₀)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The realisation from a transport `𝓛(y) : T_{u₀(y)} S² → T_{u(y)} S²`**, complex linear and
invertible: `v` represents `ζ` when `ζ` is anti-linear along `u` and the blocks of `v` represent
`𝓛⁻¹ ζ`.  The section is `𝓛⁻¹ ∂̄ u`. -/
def p1bz10Val {L : Type 1} {g₀ : L} {J : L → L} (rd : L → (fibreBlocks A δ h0 hmono) 0)
    (hinj : Injective rd) (hmem : ∀ v, rd v ∈ fibreSpace jStd A δ h0 hmono)
    (hrJ : ∀ v, rd (J v) = p1bz9JB A δ h0 hmono 0 (rd v)) (𝓛 𝓛i : X.S → E2 →L[ℝ] E2)
    (hL : ∀ y, (𝓛 y).comp (𝓛i y) = ContinuousLinearMap.id ℝ E2)
    (hL' : ∀ y, (𝓛i y).comp (𝓛 y) = ContinuousLinearMap.id ℝ E2)
    (hLJ : ∀ y, (𝓛 y).comp (jStd.J (u₀ y)) = (jStd.J (u y)).comp (𝓛 y))
    {F₀ : Form E2 X} (hF : IsFormRep F₀ (rd g₀))
    (hF' : ∀ y, X.dbar jStd u y = (𝓛 y).comp (F₀ y)) : P1Bz10At L g₀ J X u where
  Rep v ζ := (∀ y, ζ y ∈ X.antiLinearForms jStd (u y) y) ∧
    IsFormRep (fun y => (𝓛i y).comp (ζ y)) (rd v)
  ex v := by
    classical
    obtain ⟨F, ha, hr⟩ := p1bz9_ex_form (hmem v)
    set F' : Form E2 X := fun y => if ∀ q ∈ X.nodes, y ∉ q then F y else 0 with hF'
    have hr' : IsFormRep F' (rd v) := p1bz10_congr (fun y hy => (if_pos hy).symm) hr
    have ha' : ∀ y, F' y ∈ X.antiLinearForms jStd (u₀ y) y := by
      intro y
      by_cases hy : ∀ q ∈ X.nodes, y ∉ q
      · rw [show F' y = F y from if_pos hy]; exact ha y hy
      · rw [show F' y = 0 from if_neg hy]; exact Submodule.zero_mem _
    refine ⟨fun y => (𝓛 y).comp (F' y), fun y => ?_, ?_⟩
    · have h : (jStd.J (u₀ y)).comp (F' y) = -((F' y).comp (X.j.J y)) := ha' y
      change (jStd.J (u y)).comp ((𝓛 y).comp (F' y)) = -(((𝓛 y).comp (F' y)).comp (X.j.J y))
      rw [← ContinuousLinearMap.comp_assoc, ← hLJ, ContinuousLinearMap.comp_assoc, h,
        ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_assoc]
    · have e : (fun y => (𝓛i y).comp ((𝓛 y).comp (F' y))) = F' := funext fun y => by
        rw [← ContinuousLinearMap.comp_assoc, hL', ContinuousLinearMap.id_comp]
      rw [e]; exact hr'
  uniq v w ζ hv hw := hinj (hv.2.unique hw.2)
  sec := by
    refine ⟨fun y => X.dbar_mem_antiLinearForms jStd u y, ?_⟩
    have e : (fun y => (𝓛i y).comp (X.dbar jStd u y)) = F₀ := funext fun y => by
      rw [hF', ← ContinuousLinearMap.comp_assoc, hL', ContinuousLinearMap.id_comp]
    rw [e]; exact hF
  cx v ζ hv := by
    have hz : ∀ y, (ζ y).comp (X.j.J y) = -((jStd.J (u y)).comp (ζ y)) := fun y => by
      have h : (jStd.J (u y)).comp (ζ y) = -((ζ y).comp (X.j.J y)) := hv.1 y
      rw [h, neg_neg]
    refine ⟨fun y => ?_, ?_⟩
    · change (jStd.J (u y)).comp ((ζ y).comp (X.j.J y)) = -(((ζ y).comp (X.j.J y)).comp (X.j.J y))
      have h : (jStd.J (u y)).comp (ζ y) = -((ζ y).comp (X.j.J y)) := hv.1 y
      rw [← ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.neg_comp]
    · have hiJ : ∀ y, (𝓛i y).comp (jStd.J (u y)) = (jStd.J (u₀ y)).comp (𝓛i y) := fun y => by
        have h := congrArg (fun K => (𝓛i y).comp (K.comp (𝓛i y))) (hLJ y)
        simp only [← ContinuousLinearMap.comp_assoc, hL', ContinuousLinearMap.id_comp] at h
        rw [h, ContinuousLinearMap.comp_assoc, hL, ContinuousLinearMap.comp_id]
      have e : (fun y => (𝓛i y).comp ((ζ y).comp (X.j.J y))) =
          p1bz9Form u₀ fun y => (𝓛i y).comp (ζ y) := funext fun y => by
        rw [hz, ContinuousLinearMap.comp_neg, ← ContinuousLinearMap.comp_assoc, hiJ,
          ContinuousLinearMap.comp_assoc]
        rfl
      rw [e, hrJ]
      exact p1bz9_isFormRep hv.2

end At

/-! ## 3. Realisations at all points -/

section Real

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {In : P1G2TransIn D}
  {h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)}
  {F : P1GIdx nN nT nC → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {B : ∀ i, GwIsoBunData (p1gbΨ D In h322 i).toUniformizer (F i)}
  {g : ∀ i x, (B i).rep.L x}
  {J : ∀ i (x : (p1gbΨ D In h322 i).O), (B i).rep.L x →L[ℝ] (B i).rep.L x}

/-- **Realisations at all points give `P1Bz7Real`.** -/
def p1bz10Real (P : ∀ i (x : (p1gbΨ D In h322 i).O),
    P1Bz10At ((B i).rep.L x) (g i x) (J i x) (p1bz7Ob D i x).dom (p1bz7Ob D i x).u) :
    P1Bz7Real D In h322 B g where
  Rep i x := (P i x).Rep
  ex i x := (P i x).ex
  uniq i x := (P i x).uniq
  sec i x := (P i x).sec

/-- The complex structures represent `ζ ↦ ζ ∘ j`. -/
theorem p1bz10Real_cx (P : ∀ i (x : (p1gbΨ D In h322 i).O),
    P1Bz10At ((B i).rep.L x) (g i x) (J i x) (p1bz7Ob D i x).dom (p1bz7Ob D i x).u) :
    ∀ i x v ζ, (p1bz10Real P).Rep i x v ζ →
      (p1bz10Real P).Rep i x (J i x v) fun p => (ζ p).comp ((p1bz7Ob D i x).dom.j.J p) :=
  fun i x => (P i x).cx

end Real

/-! ## 4. The smooth chart -/

section Sm

/-- `dM_p` commutes with `jStd`. -/
lemma p1bz10_d_J (N : HolAutS2) (q : S2) :
    (N.d q).comp (jStd.J q) = (jStd.J (N.φ q)).comp (N.d q) :=
  ContinuousLinearMap.ext fun v => (N.holo q v).symm

/-- The transport `dN ∘ Γ` along `exp`, for an invertible `Γ`. -/
lemma p1bz10_tr (N : HolAutS2) (Lo : LocalAddition E2 S2) (q : S2) (v : E2)
    (hU : IsUnit (Lo.transport jStd q v)) :
    ∃ Ki : E2 →L[ℝ] E2,
      ((N.d (Lo.ex ⟨q, v⟩)).comp (Lo.transport jStd q v)).comp Ki = ContinuousLinearMap.id ℝ E2 ∧
      Ki.comp ((N.d (Lo.ex ⟨q, v⟩)).comp (Lo.transport jStd q v)) =
        ContinuousLinearMap.id ℝ E2 := by
  set p := Lo.ex ⟨q, v⟩
  set Γ := Lo.transport jStd q v
  set dψ : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ (N.φ p)
  have h1 : (N.d p).comp dψ = ContinuousLinearMap.id ℝ E2 := ContinuousLinearMap.ext fun w => by
    have h := N.d_dψ (N.φ p) w
    rw [N.left] at h
    exact h
  have h2 : dψ.comp (N.d p) = ContinuousLinearMap.id ℝ E2 :=
    ContinuousLinearMap.ext fun w => N.dψ_d p w
  have h3 : Γ.comp (Ring.inverse Γ) = ContinuousLinearMap.id ℝ E2 := Ring.mul_inverse_cancel Γ hU
  have h4 : (Ring.inverse Γ).comp Γ = ContinuousLinearMap.id ℝ E2 := Ring.inverse_mul_cancel Γ hU
  refine ⟨(Ring.inverse Γ).comp dψ, ?_, ?_⟩
  · rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc Γ, h3,
      ContinuousLinearMap.id_comp, h1]
  · rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc dψ, h2,
      ContinuousLinearMap.id_comp, h4]

/-- `dN ∘ Γ` is complex linear. -/
lemma p1bz10_tr_J (N : HolAutS2) (Lo : LocalAddition E2 S2) (q : S2) (v : E2) :
    ((N.d (Lo.ex ⟨q, v⟩)).comp (Lo.transport jStd q v)).comp (jStd.J q) =
      (jStd.J (N.φ (Lo.ex ⟨q, v⟩))).comp ((N.d (Lo.ex ⟨q, v⟩)).comp (Lo.transport jStd q v)) := by
  rw [ContinuousLinearMap.comp_assoc]
  refine (congrArg (fun K => (N.d (Lo.ex ⟨q, v⟩)).comp K) (Lo.transport_comp_J jStd q v)).trans ?_
  rw [← ContinuousLinearMap.comp_assoc, p1bz10_d_J, ContinuousLinearMap.comp_assoc]

/-- On the fibre the operator `J₀` of `GWMemoir.P1Ori14` is `p1bz9JB`: both represent
`ξ ∘ j`. -/
lemma p1bz10_J0 {A : SectionAtlas (E := E2) sphere3 ncMU} (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : v ∈ fibreSpace jStd A δ h0 hmono) :
    p1ordJ0 δ h0 hmono v = p1bz9JB A δ h0 hmono 0 v := by
  obtain ⟨ξ, ha, hr⟩ := p1bz9_ex_form hv
  have h1 := p1ord_isFormRep_j δ h0 hmono hr
  have e : (fun y => (ξ y).comp (sphere3.j.J y)) = p1bz9Form ncMU ξ := funext fun y =>
    (p1bz9Form_eq (ha y fun q hq => absurd hq (Set.notMem_empty q))).symm
  rw [e] at h1
  exact h1.unique (p1bz9_isFormRep hr)

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **The realisation at every point `(p, ξ)` of the smooth chart**: `v` represents `ζ` along
`M_p ∘ ex_id(ξ)` when its blocks represent `(dM_p Γ)⁻¹ ζ`. -/
def p1bz10Sm (x : (p1gbΨ D In h322 .sm).O) :
    P1Bz10At ((p1gbBsm D In h322).rep.L x) (p1gbGsm D In h322 x) (p1ordJL D In h322 x)
      (p1bz7Ob D .sm x).dom (p1bz7Ob D .sm x).u := by
  have hS := p1Sm_section_eq D.hAs D.GS D.δs D.h0s D.hmonos x.1
    (((mem_ball_zero_iff.1 x.2.down.2).trans_le
      ((min_le_right _ _).trans ((s2RegRad_le_eta D.As).trans (s2EtaRad_le jStd D.As)))) :
        ‖x.2.down.1‖ < s2Rad jStd D.As)
  let η := p1H0Sec D.hAs D.δs D.h0s D.hmonos x.2.down.1.1
  have hU := fun y => (hS.2 y).1
  choose Ki hK hK' using fun y : sphere3.S =>
    p1bz10_tr (p1MobAut x.1) ncM_localAddition (ncMU y) (η y) (hU y)
  exact p1bz10Val (X := sphere3) (u := p1SmU D.hAs D.δs D.h0s D.hmonos x.1 x.2.down.1)
    D.As D.δs D.h0s D.hmonos (fun v => v.1.down.1)
    (fun v w h => Subtype.ext (ULift.ext _ _ (Subtype.ext h))) (fun v => v.1.down.2)
    (fun v => p1bz10_J0 D.δs D.h0s D.hmonos v.1.down.2)
    (fun y => ((p1MobAut x.1).d (ncM_localAddition.ex ⟨ncMU y, η y⟩)).comp
      (ncM_localAddition.transport jStd (ncMU y) (η y))) Ki hK hK'
    (fun y => p1bz10_tr_J (p1MobAut x.1) ncM_localAddition (ncMU y) (η y)) hS.1
    fun y => (hS.2 y).2.trans (ContinuousLinearMap.comp_assoc _ _ _).symm

end Sm

/-! ## 5. The points of `N_{s,j}` with a node -/

section Node

/-- **`∂̄` on any domain is equivariant**: `∂̄(φ ∘ w) = dφ ∘ ∂̄ w`. -/
lemma p1bz10_dbar_aut {m : ℕ} (X : NodalSurface m) (N : HolAutS2) (w : X.S → S2) (y : X.S) :
    X.dbar jStd (N.φ ∘ w) y = (N.d (w y)).comp (X.dbar jStd w y) := by
  have hT : X.Tu (E := E2) (N.φ ∘ w) y = (N.d (w y)).comp (X.Tu w y) := N.mfderiv_comp_left w y
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [NodalSurface.dbar, hT]
  change (1 / 2 : ℝ) • (N.d (w y) (X.Tu w y v) + jStdMap (N.φ (w y))
      (N.d (w y) (X.Tu w y (X.j.J y v)))) =
    N.d (w y) ((1 / 2 : ℝ) • (X.Tu w y v + jStdMap (w y) (X.Tu w y (X.j.J y v))))
  rw [map_smul, map_add]
  exact congrArg (fun q => (1 / 2 : ℝ) • (N.d (w y) (X.Tu w y v) + q)) (N.holo _ _)

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **The realisation at every point `(0, η)` of `N_{s,j}`**, a stable map with one node, for
`‖η‖` below the radius of the zeros: `v` represents `ζ` along `M_c ∘ exp_{u₀}(η)` when its blocks
represent `(dM_c Γ)⁻¹ ζ`. -/
def p1bz10N0 (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O) (ha0 : x.down.1.1 = 0)
    (hr : ‖x.down.1.2‖ < p1bzRadF NF) :
    P1Bz10At ((p1gb10B NF In h322 s j).rep.L x) (p1gb10g NF In h322 s j x)
      (p1bz9JL (p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam NF.C)) (p1bz9JC NF.C 0)
        (fun _ w => p1bz9_rho NF.C _ w) x.down.1.1)
      (p1bz7Ob D (.N s j) x).dom (p1bz7Ob D (.N s j) x).u := by
  have hob : p1bz7Ob D (.N s j) x = p1NZeroObjO s (D.hRN s j).zero le_rfl x.down.2 :=
    p1bz_obj_zero In h322 s j x ha0
  rw [hob]
  let y := p1gb10ι NF 0 x.down.1.2
  have hyr : ‖y‖ < p1bzRadF NF := by
    change ‖p1gb10ι NF 0 x.down.1.2‖ < _
    rw [p1bz_norm]; exact hr
  have H := (p1bzRad_spec NF.C NF.hL NF.hs0 hyr).1
  let N := p1MobAut (D.cN s j)
  choose Ki hK hK' using fun z : sphTree2.X.S =>
    p1bz10_tr N NF.C.L (ntCentre2.fold z) (ntKEta NF.C y z) (H.unit z)
  have hu : (p1NZeroObjO s (D.hRN s j).zero le_rfl x.down.2).u =
      N.φ ∘ ntExp ntCentre2 NF.C.L (ntKEta NF.C y) := by
    have h1 : ntExp ntCentre2 NF.C.L (ntKEta NF.C y) = p1NPre p1NLoc (ntKEta NF.C y) :=
      (ntbg_exp_two NF.C (ntKEta NF.C y)).trans (by rw [NF.hL])
    rw [h1]
    change p1NMap0 p1NLoc (D.cN s j)
      (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN x.down.1.2) = _
    rw [p1bz_kEta NF]
    rfl
  have hG : IsFormRep (A := NF.C.ntAtlas) (δ := NF.C.δ) (h0 := NF.C.h0) (hmono := NF.C.hmono)
      (ntSecF ntCentre2 NF.C.L (ntKEta NF.C y)) (p1gb10G NF x.down.1).1 := by
    rw [p1gb10G_apply, p1bz_L_zero NF _ ha0, ntFillG_zero]
    exact H.rep
  let P := p1bz10Val (L := (p1gb10B NF In h322 s j).rep.L x) (g₀ := p1gb10g NF In h322 s j x)
    (J := p1bz9JL (p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam NF.C)) (p1bz9JC NF.C 0)
        (fun _ w => p1bz9_rho NF.C _ w) x.down.1.1)
    (X := sphTree2.X) (u := N.φ ∘ ntExp ntCentre2 NF.C.L (ntKEta NF.C y))
    NF.C.ntAtlas NF.C.δ NF.C.h0 NF.C.hmono (fun v => v.1.down.1)
    (fun v w h => Subtype.ext (ULift.ext _ _ (Subtype.ext h))) (fun v => v.1.down.2)
    (fun v => rfl)
    (fun z => (N.d (NF.C.L.ex ⟨ntCentre2.fold z, ntKEta NF.C y z⟩)).comp
      (NF.C.L.transport jStd (ntCentre2.fold z) (ntKEta NF.C y z))) Ki hK hK'
    (fun z => p1bz10_tr_J N NF.C.L (ntCentre2.fold z) (ntKEta NF.C y z)) hG
    (fun z => by
      rw [p1bz10_dbar_aut, ContinuousLinearMap.comp_assoc]
      congr 1
      change _ = NF.C.L.transport jStd (ntCentre2.fold z) (ntKEta NF.C y z) *
        (Ring.inverse (NF.C.L.transport jStd (ntCentre2.fold z) (ntKEta NF.C y z)) *
          sphTree2.X.dbar jStd (ntExp ntCentre2 NF.C.L (ntKEta NF.C y)) z)
      rw [← mul_assoc, Ring.mul_inverse_cancel _ (H.unit z), one_mul])
  rw [hu]
  exact ⟨P.Rep, P.ex, P.uniq, P.sec, P.cx⟩

end Node

/-! ## 6. The family with the smooth chart alone -/

section Nil

variable {D : P1GData2 0 0 0} {NF : P1GBNFit D} {TF : P1GBTFit D} (CF : P1GBCFit D)
  (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

set_option hygiene false in
local notation "NW" => p1bw13Nodal CF In h322 hrN hrT hrC

/-- The realisation of the family with the smooth chart alone. -/
def p1bz10AtNil : ∀ i (x : (p1gbΨ D In h322 i).O),
    P1Bz10At ((p1gbAllB (NW) i).rep.L x) (p1gbAllG (NW) i x)
      (p1bz9J (p1bz6_zeros In h322 hrN) (p1bwT_zeros In h322 hrT) (p1bw13_zeros CF In h322 hrC) i x)
      (p1bz7Ob D i x).dom (p1bz7Ob D i x).u
  | .sm, x => p1bz10Sm D In h322 x
  | .N _ j, _ => j.elim0
  | .T j, _ => j.elim0
  | .C _ j, _ => j.elim0

/-- **The hypotheses of `p1bz8_ordTrans_w13` and `p1bz8_cxFor_w13` hold together** on the family
with the smooth chart alone, for the realisation by the forms along the stable maps. -/
theorem p1bz10_nil_witness (H : P1Bt5Data NF In h322) :
    ∃ (R : P1Bz8Real CF In h322 hrN hrT hrC)
      (J : ∀ i (x : (p1gbΨ D In h322 i).O),
        (p1gbAllB (NW) i).rep.L x →L[ℝ] (p1gbAllB (NW) i).rep.L x),
      P1Bz7ChGeo R (p1bt3Φ (p1bt5Charts (TF := TF) (CF := CF) (hzN := p1bz6_zeros In h322 hrN)
          (hzT := p1bwT_zeros In h322 hrT) (hzC := p1bw13_zeros CF In h322 hrC) H))
        (p1bt3Φi (p1bt5Charts (TF := TF) (CF := CF) (hzN := p1bz6_zeros In h322 hrN)
          (hzT := p1bwT_zeros In h322 hrT) (hzC := p1bw13_zeros CF In h322 hrC) H)) ∧
      P1Bz8LocW CF In h322 hrN hrT hrC R ∧ (∀ i x v, J i x (J i x v) = -v) ∧
      ∀ i x v ξ, R.Rep i x v ξ →
        R.Rep i x (J i x v) fun p => (ξ p).comp ((p1bz7Ob D i x).dom.j.J p) := by
  refine ⟨p1bz10Real (p1bz10AtNil CF In h322 hrN hrT hrC), _, ⟨?_, ?_⟩,
    ⟨fun _ j => j.elim0, fun _ j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      fun _ j => j.elim0⟩, p1bz9J_sq _ _ _, p1bz10Real_cx (p1bz10AtNil CF In h322 hrN hrT hrC)⟩
  · rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x z h
    · obtain rfl := mb_eq_of_rel (p1gb_hG D In h322 .sm) h
      exact P1Bz7Real.geo_refl .sm x
    all_goals exact j.elim0
  · rintro (_ | ⟨_, j⟩ | j | ⟨_, j⟩) x z h
    · obtain rfl := mb_eq_of_rel (p1gb_hG D In h322 .sm) h
      exact P1Bz7Real.geo_refl .sm x
    all_goals exact j.elim0

end Nil

end GWMemoir
