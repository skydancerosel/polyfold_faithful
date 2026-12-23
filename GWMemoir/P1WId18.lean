import GWMemoir.P1WId17
import GWMemoir.P1BunT36
import GWMemoir.P1BunY11
import GWMemoir.P1BunX24
import GWMemoir.P1BunU16

/-!
# The fibres over the smooth chart and over the nodal stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.1–1.2 (pp. 3–8) and
Section 4.

* `p1wi_at_eq`, `p1wi_at_map`, …: the property `P1WiAt` along equal stable maps;
* `p1wi_atl_tree`: the atlas of a chart on a tree of spheres keeps away from the nodal points;
* **`p1wi_at_tree`**: a realisation by `𝓛 = dN ∘ Γ` over `a = 0` of a tree chart is a linear
  bijection onto the forms of class `(2, δ₀)`;
* **`p1wi_at_sm`**, **`p1wi_at_N0`**, **`p1wi_at_T0`**, **`p1wi_at_C0`**: the fibres over the points
  of the smooth chart, and over the points with all gluing parameters `0` of the nodal charts, are
  the forms of class `(2, δ₀)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Equal stable maps -/

section Cast

variable {L : Type 1} [AddCommGroup L] [Module ℝ L] {g₀ : L} {J : L → L} {δ : ℝ}

theorem p1wi_at_eq {m : ℕ} {d : ℝ} {α α' : StableMap omS2 m 3 d} (h : α = α')
    (P : P1Bz10At L g₀ J α'.dom α'.u) (H : P1WiAt α'.dom α'.u δ P.Rep) :
    P1WiAt α.dom α.u δ (p1bz13Eq h P).Rep := by subst h; exact H

theorem p1wi_at_map {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} (h : u' = u)
    (P : P1Bz10At L g₀ J X u) (H : P1WiAt X u δ P.Rep) : P1WiAt X u' δ (p1bz13Map h P).Rep := by
  subst h; exact H

theorem p1wi_at_cast {m : ℕ} {d : ℝ} {α α' : StableMap omS2 m 3 d} (h : α = α')
    (e : P1Bz10At L g₀ J α.dom α.u = P1Bz10At L g₀ J α'.dom α'.u)
    (P : P1Bz10At L g₀ J α'.dom α'.u) (H : P1WiAt α'.dom α'.u δ P.Rep) :
    P1WiAt α.dom α.u δ (Eq.mpr e P).Rep := by subst h; exact H

/-- The class and the property do not depend on the marked points. -/
theorem p1wi_class_marked {m n : ℕ} {X : NodalSurface m} {u : X.S → S2} {d : ℝ} (ι : Fin n ↪ Fin m)
    {ζ : Form E2 X} : P1WiClass (X.forgetMarked ι) u d ζ ↔ P1WiClass X u d ζ :=
  ⟨fun h => ⟨h.anti, h.reg, h.cont, h.node, h.zero⟩,
    fun h => ⟨h.anti, h.reg, h.cont, h.node, h.zero⟩⟩

theorem p1wi_at_forget {m n : ℕ} {X : NodalSurface m} {u : X.S → S2} (ι : Fin n ↪ Fin m)
    {Rep : L → Form E2 X → Prop} (H : P1WiAt X u δ Rep) : P1WiAt (X.forgetMarked ι) u δ Rep :=
  P1WiBij.congr (V := Form E2 X) H (fun _ => (p1wi_class_marked ι).symm) fun _ _ => Iff.rfl

theorem p1wi_at_set {L : Type*} [AddCommGroup L] [Module ℝ L] {m n : ℕ} {X : NodalSurface m}
    {u : X.S → S2} (z : Fin n → X.S)
    (hz : Injective z) (hzn : ∀ i, ∀ p ∈ X.nodes, z i ∉ p)
    {Rep : L → Form E2 X → Prop} (H : P1WiAt X u δ Rep) :
    P1WiAt (X.setMarked z hz hzn) u δ Rep :=
  P1WiBij.congr (V := Form E2 X) H (fun _ =>
    ⟨fun h => ⟨h.anti, h.reg, h.cont, h.node, h.zero⟩,
      fun h => ⟨h.anti, h.reg, h.cont, h.node, h.zero⟩⟩) fun _ _ => Iff.rfl

/-- The nodal sphere `sphTree2.X` and `twoSpheres`. -/
theorem p1wi_at_two {u : S22 → S2} {Rep : L → Form E2 sphTree2.X → Prop}
    (H : P1WiAt sphTree2.X u δ Rep) : P1WiAt twoSpheres u δ Rep := by
  have hn : ∀ x : S22, x ∈ sphTree2.X.nodalPts ↔ x ∈ twoSpheres.nodalPts := fun x => by
    rw [p1nb_nodalPts]; exact Iff.rfl
  refine P1WiBij.congr (V := Form E2 sphTree2.X) H (fun _ => ⟨fun h => ?_, fun h => ?_⟩)
    fun _ _ => Iff.rfl
  · exact ⟨fun x hx => h.anti x fun hx' => hx ((hn x).1 hx'),
      fun x hx => h.reg x fun hx' => hx ((hn x).1 hx'),
      fun x hx => h.cont x fun hx' => hx ((hn x).1 hx'), fun x hx => h.node x ((hn x).2 hx),
      fun x hx => h.zero x ((hn x).2 hx)⟩
  · exact ⟨fun x hx => h.anti x fun hx' => hx ((hn x).2 hx'),
      fun x hx => h.reg x fun hx' => hx ((hn x).2 hx'),
      fun x hx => h.cont x fun hx' => hx ((hn x).2 hx'), fun x hx => h.node x ((hn x).1 hx),
      fun x hx => h.zero x ((hn x).1 hx)⟩

/-- The objects over `a = 0` of the charts `T_j`. -/
theorem p1wi_at_obj0 {l κ : ℂ} (h : P1TripLam l κ) (d : ℝ) {U : twoSpheres.S → S2}
    (hr : P1NReg0 d U) (har : P1NArea0 U) {α : StableMap omS2 5 3 d}
    (hα : α = p1toObj0 h d U hr har) {U' : sphTree2.X.S → S2} (hU : U = U')
    (P : P1Bz10At L g₀ J sphTree2.X U')
    (hs : ∀ x, (α.dom.forgetMarked p1TripLab).IsUnstableComponent x → 0 < α.dom.area omS2 α.u x)
    (H : P1WiAt sphTree2.X U' δ P.Rep) :
    P1WiAt (α.forgetMarked p1TripLab hs).dom (α.forgetMarked p1TripLab hs).u δ
      (p1bz13Eq hα (p1bx24ObjP h d hr har (p1bz13Map (X := twoSpheres) hU (p1bz13Two P)))).Rep := by
  subst hα; subst hU
  exact p1wi_at_forget (X := (p1toObj0 h d U hr har).dom) p1TripLab
    (p1wi_at_set (X := twoSpheres) _ _ _ (p1wi_at_two H))

end Cast

/-! ## 2. A tree of spheres over `a = 0` -/

section Tree

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

theorem p1wi_base_fold : P1WiBase (X := T.X) (NTSph.comp T.k) c.fold :=
  p1wi_base_smooth c.contMDiff_fold.continuous fun w =>
    c.contMDiff_fold.comp (NTSph.contMDiff_comp T.k w)

theorem p1wi_atl_tree : P1WiAtl C.ntAtlas where
  src i p hp := nt_discsInCharts (C := C) i p (closedDisc_sub_KP hp)
  disc i p hp := by
    rintro ⟨q, hq, hx⟩
    obtain ⟨j, hj⟩ := C.A.nodal_node q hq _ hx
    exact C.hG.avoid i p hp j hj.symm
  pol j p _ := g5_polar_not_nodal C j p

/-- **Over `a = 0`** the vectors of the fibre are the forms of class `(2, δ₀)` along
`u = N ∘ exp_c(η)`. -/
theorem p1wi_at_tree (hL : C.L = p1NLoc) (η : Section E2 T.X) (N : HolAutS2)
    (hU : ∀ z, IsUnit (C.L.transport jStd (c.fold z) (η z)))
    (hB : P1WiBase (X := T.X) (NTSph.comp T.k) (N.φ ∘ ntExp c C.L η))
    {L : Type 1} [AddCommGroup L] [Module ℝ L] (rd : L →ₗ[ℝ] (ntFib C) 0) (hrd : Surjective rd)
    {Rep : L → Form E2 T.X → Prop} (hRep : ∀ v ζ, Rep v ζ ↔
      (∀ z, ζ z ∈ T.X.antiLinearForms jStd (N.φ (C.L.ex ⟨c.fold z, η z⟩)) z) ∧
      ∀ Ki : T.X.S → E2 →L[ℝ] E2,
        (∀ z, ((N.d (C.L.ex ⟨c.fold z, η z⟩)).comp (C.L.transport jStd (c.fold z) (η z))).comp
          (Ki z) = ContinuousLinearMap.id ℝ E2) →
        (∀ z, (Ki z).comp ((N.d (C.L.ex ⟨c.fold z, η z⟩)).comp
          (C.L.transport jStd (c.fold z) (η z))) = ContinuousLinearMap.id ℝ E2) →
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (fun z => (Ki z).comp (ζ z)) (rd v).1) :
    P1WiAt T.X (N.φ ∘ ntExp c C.L η) (C.δ 0) Rep := by
  have hC := p1wiComps_comp T.k
  have hJ : ∀ w z, T.X.j.J (NTSph.comp T.k w z) = jStdMap z := NTSph.ntJ_comp T.k
  have hE : P1WiBase (X := T.X) (NTSph.comp T.k) (ntExp c C.L η) := by
    have h := hB.map N.smooth_ψ
    have e : N.ψ ∘ (N.φ ∘ ntExp c C.L η) = ntExp c C.L η := funext fun y => N.left _
    rwa [e] at h
  have h1 : P1WiTrs (X := T.X) (NTSph.comp T.k) c.fold (ntExp c C.L η)
      fun y => C.L.transport jStd (c.fold y) (η y) := by
    have h2 := p1wi_trs_N (p1wi_base_fold (c := c)) hE η fun y => by
      change C.L.ex ⟨c.fold y, η y⟩ = _; rw [hL]
    rw [hL] at h2 ⊢; exact h2
  have h3 := (p1wi_trs_d N hE).comp h1
  choose Ki hK hK' using fun z => p1bz10_tr N C.L (c.fold z) (η z) (hU z)
  have hrd' : ∀ v, v ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono ↔
      ∃ l, ((fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono).subtype.comp rd) l = v := fun v =>
    ⟨fun hv => (hrd ⟨v, hv⟩).imp fun l hl => congrArg Subtype.val hl, fun ⟨l, hl⟩ => hl ▸ (rd l).2⟩
  have h4 := p1wi_at_val (h0 := C.h0) (hmono := C.hmono) hC hJ p1wi_base_fold hB (p1wi_atl_tree C)
    hK hK' (fun z => p1bz10_tr_J N C.L (c.fold z) (η z)) h3 _ hrd'
  refine h4.congr fun v ζ => ?_
  rw [hRep]
  refine and_congr Iff.rfl ⟨fun h Ki' h5 h6 => ?_, fun h => h Ki hK hK'⟩
  have e : Ki' = Ki := funext fun z => p1by_inv_unique (h6 z) (hK z)
  rw [e]; exact h

end Tree

/-! ## 3. The smooth chart -/

section Sm

/-- Without nodes the class does not depend on the weight. -/
theorem p1wi_class_smooth {m : ℕ} {X : NodalSurface m} (hX : X.nodes = ∅) {u : X.S → S2}
    {d d' : ℝ} {ζ : Form E2 X} (h : P1WiClass X u d ζ) : P1WiClass X u d' ζ := by
  have h0 : ∀ x, x ∉ X.nodalPts := by
    rintro x ⟨q, hq, -⟩
    rw [hX] at hq; exact hq
  exact ⟨h.anti, h.reg, h.cont, fun x hx => absurd hx (h0 x), h.zero⟩

theorem p1wi_at_smooth {m : ℕ} {X : NodalSurface m} (hX : X.nodes = ∅) {u : X.S → S2} {d : ℝ}
    (d' : ℝ) {L : Type*} [AddCommGroup L] [Module ℝ L] {Rep : L → Form E2 X → Prop}
    (H : P1WiAt X u d Rep) : P1WiAt X u d' Rep :=
  P1WiBij.congr H (fun _ => ⟨p1wi_class_smooth hX, p1wi_class_smooth hX⟩) fun _ _ => Iff.rfl

/-- An atlas without nodes. -/
theorem p1wi_atl_sm {u : sphere3.S → S2} {A : SectionAtlas (E := E2) sphere3 u}
    (hA : DiscsInCharts A) : P1WiAtl A where
  src i p hp := hA i p (closedDisc_sub_KP hp)
  disc _ _ _ := by rintro ⟨q, hq, -⟩; exact absurd hq (notMem_empty q)
  pol _ _ _ := by rintro ⟨q, hq, -⟩; exact absurd hq (notMem_empty q)

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

lemma p1wi_d_nonneg : 0 ≤ D.d := D.CT.h0

/-- **The fibres over the smooth chart are the forms of class `2`.** -/
theorem p1wi_at_sm (z : (p1gbΨ D In h322 .sm).O) :
    P1WiAt (p1bz7Ob D .sm z).dom (p1bz7Ob D .sm z).u D.d (p1bz10Sm D In h322 z).Rep := by
  obtain ⟨Ki, hK, hK', hrep⟩ := p1bv_sm_rep D In h322 z
  have hC : P1WiComps (fun _ : Unit => (id : S2 → S2)) := p1wiComps_id
  have hJ : ∀ (w : Unit) (y : S2), sphere3.j.J y = jStdMap y := fun _ _ => rfl
  set ξ := p1bvXi D In h322 z
  set u : S2 → S2 := p1SmU D.hAs D.δs D.h0s D.hmonos z.1 (p1ssXi D.hAs D.δs D.h0s D.hmonos z)
  have hB : P1WiBase (X := sphere3) (fun _ : Unit => (id : S2 → S2)) u := by
    have h := p1wi_base_of_stable (p1wi_d_nonneg D) (α := p1bz7Ob D .sm z)
      (c := fun _ : Unit => (id : S2 → S2)) hC hJ
    exact ⟨h.cont, h.reg, h.node⟩
  have hB₀ : P1WiBase (X := sphere3) (fun _ : Unit => (id : S2 → S2)) ncMU :=
    p1wi_base_smooth contMDiff_ncMU.continuous fun _ => contMDiff_ncMU
  have hE : P1WiBase (X := sphere3) (fun _ : Unit => (id : S2 → S2)) (p1SmEx ξ) := by
    have h := hB.map (p1MobAut z.1).smooth_ψ
    have e : (p1MobAut z.1).ψ ∘ u = p1SmEx ξ := funext fun y => (p1MobAut z.1).left _
    exact e ▸ h
  have h1 := p1wi_trs_M hB₀ hE ξ fun y => rfl
  have h3 := (p1wi_trs_d (p1MobAut z.1) hE).comp h1
  let rd : (p1gbBsm D In h322).rep.L z →ₗ[ℝ] (fibreBlocks D.As D.δs D.h0s D.hmonos) 0 :=
    { toFun := fun v => v.1.down.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrd : ∀ v, v ∈ fibreSpace jStd D.As D.δs D.h0s D.hmonos ↔ ∃ l, rd l = v := fun v =>
    ⟨fun hv => ⟨⟨⟨⟨v, hv⟩⟩, trivial⟩, rfl⟩, fun ⟨l, hl⟩ => hl ▸ l.1.down.2⟩
  have h4 := p1wi_at_val (X := sphere3) (h0 := D.h0s) (hmono := D.hmonos) hC hJ hB₀ hB
    (p1wi_atl_sm D.hAs) hK hK'
    (fun y => p1bz10_tr_J (p1MobAut z.1) ncM_localAddition (ncMU y) (ξ y)) h3 rd hrd
  have h5 := p1wi_at_smooth (X := sphere3) rfl D.d (h4.congr fun v ζ => (hrep v ζ).symm)
  exact p1wi_at_forget (X := sphere3) (Function.Embedding.refl _) h5

end Sm

/-! ## 4. The nodal charts over the parameters `0` -/

section Nodal

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D) (TF : P1GBTFit D)
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

omit NF TF CF In h322 in
/-- The maps of the stable maps with one node. -/
theorem p1wi_base_two {d : ℝ} (hd : 0 ≤ d) {u : S22 → S2} (hr : P1NReg0 d u) :
    P1WiBase (X := sphTree2.X) (NTSph.comp sphTree2.k) u := by
  have hn : ∀ x : S22, x ∈ sphTree2.X.nodalPts ↔ x ∈ twoSpheres.nodalPts := fun x => by
    rw [p1nb_nodalPts]; exact Iff.rfl
  exact p1wi_base_of (X := sphTree2.X) (p1wiComps_comp sphTree2.k) (NTSph.ntJ_comp sphTree2.k)
    hr.continuous hd (fun x hx => hr.nodal x ((hn x).1 hx))
    fun x hx => hr.regular x fun hx' => hx ((hn x).2 hx')

/-- **The fibres of `N_{s,j}` over `a = 0`.** -/
theorem p1wi_at_N0 (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O)
    (ha0 : x.down.1.1 = 0) (hr : ‖x.down.1.2‖ < p1bzRadF NF) :
    P1WiAt (p1bz7Ob D (.N s j) x).dom (p1bz7Ob D (.N s j) x).u D.d
      (p1bz10N0 NF In h322 s j x ha0 hr).Rep := by
  obtain ⟨P, e, hP, hPr⟩ := p1by_rep_zero NF In h322 s j x ha0 hr
  rw [hP]
  refine p1wi_at_cast (p1bz_obj_zero In h322 s j x ha0) e P ?_
  set η := ntKEta NF.C (p1gb10ι NF 0 x.down.1.2) with hη
  have H := (p1bzRad_spec NF.C NF.hL NF.hs0
    (show ‖p1gb10ι NF 0 x.down.1.2‖ < _ by rw [p1bz_norm]; exact hr)).1
  have hu : (p1byOb0 In h322 s j x).u = (p1MobAut (D.cN s j)).φ ∘ ntExp ntCentre2 NF.C.L η := by
    have h1 : ntExp ntCentre2 NF.C.L η = p1NPre p1NLoc η :=
      (ntbg_exp_two NF.C η).trans (by rw [NF.hL])
    rw [h1]
    change p1NMap0 p1NLoc (D.cN s j)
      (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN x.down.1.2) = _
    rw [p1bz_kEta NF]
    rfl
  have hB : P1WiBase (X := sphTree2.X) (NTSph.comp sphTree2.k)
      ((p1MobAut (D.cN s j)).φ ∘ ntExp ntCentre2 NF.C.L η) := by
    have h := p1wi_base_two (p1wi_d_nonneg D) (u := (p1byOb0 In h322 s j x).u)
      ⟨(p1byOb0 In h322 s j x).continuous,
        fun y ⟨q, hq, hy⟩ => (p1byOb0 In h322 s j x).nodal q hq y hy,
        fun y hy => (p1byOb0 In h322 s j x).regular y fun q hq h => hy ⟨q, hq, h⟩,
        (p1byOb0 In h322 s j x).matching _ _ rfl⟩
    exact hu ▸ h
  let rd : (p1gb10B NF In h322 s j).rep.L x →ₗ[ℝ] (ntFib NF.C) 0 :=
    { toFun := fun v => v.1.down
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrd : Surjective rd := fun w => ⟨⟨⟨w⟩, (p1f_mem_LU _).2 (by
    change (p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam NF.C)).P x.down.1.1 0 w = w
    rw [ha0]; exact (p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam NF.C)).zero w)⟩, rfl⟩
  have h2 := p1wi_at_tree NF.C NF.hL η (p1MobAut (D.cN s j)) H.unit hB rd hrd
    (Rep := fun v ζ => P1byRepZ NF (D.cN s j) x.down.1.2 v.1.down ζ) fun v ζ => by
      have e : ∀ z, (p1MobAut (D.cN s j)).φ (NF.C.L.ex ⟨ntCentre2.fold z, η z⟩) =
          p1nnU0 (hA := D.hA) (hD := D.hDN) (D.cN s j) x.down.1.2 z := fun z =>
        (congrFun hu z).symm
      simp only [e]
      exact Iff.rfl
  have hd : NF.C.δ 0 = D.d := (congrFun NF.hδ 0).symm
  rw [hd, ← hu] at h2
  exact p1wi_at_set (X := twoSpheres) _ _ _ (p1wi_at_two (h2.congr fun v ζ => (hPr v ζ).symm))

/-- **The fibres of `T_j` over `a = 0`.** -/
theorem p1wi_at_T0 {j : Fin nT} (hrT : D.rT j ≤ p1bwTRad TF) (x : (p1gbΨ D In h322 (.T j)).O)
    (ha0 : x.down.1.1.2 p1nbJ = 0) :
    P1WiAt (p1bz7Ob D (.T j) x).dom (p1bz7Ob D (.T j) x).u D.d
      (p1bz13T TF In h322 j hrT x).Rep := by
  have H := (p1bzRad_spec D.CT TF.hL p1bwT_hs0 ((p1bwT_mem In h322 j x).2.2.trans_le hrT)).1
  set η := ntKEta D.CT x.down.1.2 with hη
  have hu := p1bw_map0 D.CT D.hle TF.hL (D.cT j) x.down.1.2
  have hB : P1WiBase (X := sphTree2.X) (NTSph.comp sphTree2.k)
      ((p1MobAut (D.cT j)).φ ∘ ntExp ntCentre2 D.CT.L η) := by
    have h := p1wi_base_two (p1wi_d_nonneg D) (u := (p1bx24Ob0 In h322 x).u)
      ⟨(p1bx24Ob0 In h322 x).continuous,
        fun y ⟨q, hq, hy⟩ => (p1bx24Ob0 In h322 x).nodal q hq y hy,
        fun y hy => (p1bx24Ob0 In h322 x).regular y fun q hq h => hy ⟨q, hq, h⟩,
        (p1bx24Ob0 In h322 x).matching _ _ rfl⟩
    exact hu ▸ h
  let rd : (p1bcTB TF In h322 j).rep.L x →ₗ[ℝ] (ntFib D.CT) 0 :=
    { toFun := fun v => v.1.down
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrd : Surjective rd := fun w => ⟨⟨⟨w⟩, (p1f_mem_LU (p1bcTFam D.CT)).2 (by
    have hP : (p1bcTFam D.CT).P x.down.1.1 = p1b3Rho D.CT x.down.1.1.2 :=
      p1bcFam_P ℂ (p1b3Fam D.CT) (ntSpA1_pos D.CT) (p1bc_ntSpA1_lt_ntA0 D.CT) one_pos
        (p1bwT_mem In h322 j x).1.le
    have ha : x.down.1.1.2 = 0 := funext fun k => by rw [p1nb_fin_eq k]; exact ha0
    rw [hP, ha]; exact p1b3Rho_zero D.CT w)⟩, rfl⟩
  have h2 := p1wi_at_tree D.CT TF.hL η (p1MobAut (D.cT j)) H.unit hB rd hrd
    (Rep := (p1bz13T0 TF In h322 j hrT x ha0).Rep) fun v ζ =>
      p1bx24_rep0 TF In h322 hrT x ha0 v ζ
  refine P1WiAt.congr ?_ fun v ζ => (p1bx24_T_eq TF In h322 hrT ha0 v ζ).symm
  rw [p1bx24TP_eq]
  exact p1wi_at_obj0 _ _ _ _ (p1bx24_ob0 In h322 ha0) hu (p1bz13T0 TF In h322 j hrT x ha0)
    (p1TripObj_forget_stable _ _ _) h2

/-- **The fibres of `C_{s,j}` over `(a₁, a₂) = 0`.** -/
theorem p1wi_at_C0 (s : Fin 3) (j : Fin nC) (hrC : D.rC s j ≤ p1bwCRad D)
    (x : (p1gbΨ D In h322 (.C s j)).O) (h0 : x.down.1.1 = 0) :
    P1WiAt (p1bz7Ob D (.C s j) x).dom (p1bz7Ob D (.C s j) x).u D.d
      (p1bz13C0 CF In h322 s j hrC x h0).Rep := by
  have H := (p1bwRad_spec D.CC ntNodeDiscs_centre3 p1bcC_capBall
    ((p1bwC_norm_lt In h322 s j x).trans_le hrC)).1
  set η := ntKEta D.CC x.down.1.2 with hη
  let α : StableMap omS2 5 3 (D.CC.δ 0) := p1bucOb00 (x := x)
  have hB : P1WiBase (X := chain3.X) (NTSph.comp chain3.k)
      ((p1MobAut (D.κC s j)).φ ∘ ntExp ntCentre3 D.CC.L η) := by
    have h := p1wi_base_of_stable (p1wi_d_nonneg D) (α := α)
      (c := NTSph.comp chain3.k) (p1wiComps_comp chain3.k) (NTSph.ntJ_comp chain3.k)
    exact ⟨h.cont, h.reg, h.node⟩
  let rd : (p1bcCB CF In h322 s j).rep.L x →ₗ[ℝ] (ntFib D.CC) 0 :=
    { toFun := fun v => v.1.down
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrd : Surjective rd := fun w => ⟨⟨⟨w⟩, (p1f_mem_LU _).2 (by
    change (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)).P x.down.1.1 0 w = w
    rw [h0]; exact (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)).zero w)⟩, rfl⟩
  have h2 := p1wi_at_tree D.CC D.hL η (p1MobAut (D.κC s j)) H.unit hB rd hrd
    (Rep := (p1bz13C00 CF In h322 s j hrC x h0).Rep) fun v ζ => by
      have hK := fun z : chain3.X.S => Classical.choose_spec
        (p1bz10_tr (p1MobAut (D.κC s j)) D.CC.L (ntCentre3.fold z) (η z) (H.unit z))
      refine and_congr Iff.rfl ⟨fun h Ki h1 h2 => ?_, fun h => ?_⟩
      · have e : Ki = fun z => Classical.choose (p1bz10_tr (p1MobAut (D.κC s j)) D.CC.L
            (ntCentre3.fold z) (η z) (H.unit z)) :=
          funext fun z => p1by_inv_unique (h2 z) (hK z).1
        rw [e]; exact h
      · exact h _ (fun z => (hK z).1) fun z => (hK z).2
  exact p1wi_at_forget (X := (p1bz13ObC In h322 s j x).dom) _
    (p1wi_at_eq (p1CObj_of_00 _ _ _ (congrArg Prod.fst h0) (congrArg Prod.snd h0)) _
      (p1wi_at_forget (X := chain3.X) (Function.Embedding.refl _) h2))

end Nodal

end GWMemoir
