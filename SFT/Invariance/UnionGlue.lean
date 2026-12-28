import SFT.Perturbation.ProductPositionGerm

/-!
# Variations of parts with a common component

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 8.4 and 9.3, §18.3.

Let `C` and `C₁` be parts of a building `B` with one floor, which may have components in common, and let `X`, `X'`, `X₁` be compatible charts at `B`, `C`, `C₁`. For parts which are disjoint, `SFT.Perturbation.ProductPositionGerm` shows that the variations of the parts are independent of each other.

* `scDeriv_eq_along_section`: two maps which agree on the image of a section have the same derivative on its tangent space.
* `PreChart.Part.retr_res_eq`: the point of the chart at the part `C₁` is determined by the glued map of `B`, if the anchors lie in `C₁`.
* `PreChart.Part.exists_right_inverse`: a right inverse `σ` of the restriction of the deformation parameters to `C`, for which the restriction to `C₁` is `0`, if the common components have no deformations.
* `PreChart.Part.scDeriv_varb_sigOp_eq_zero`: if a tangent vector `τ` at the centre of the chart at `C` is `0` on the common components, then the derivative of the variation of `C₁` along `Σ τ` is `0`.
* **`PreChart.Part.exists_common_variation`**: tangent vectors at the parts which are `0` on the common components come from one variation of the building.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

/-! ## 1. Two maps which agree along a section -/

section General

variable {F V G : ScBanach}

/-- **Two maps which agree on the image of a section** have the same derivative on its tangent space. Here `r` is a retraction with open domain, `c` a smooth point of its image, and the section is `ξ ↦ Σ(r(c + ξ) - c)` with an sc-operator `Σ`. -/
theorem scDeriv_eq_along_section {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) {g g' : V 0 → G 0} (hg : IsScSmooth (E := V) (F := G) U g) (hg' : IsScSmooth (E := V) (F := G) U g') {C : Set (F 0)} (r : ScRetraction F C) (hr : IsOpen r.U) {c : F 1} (hc : F.toBase 1 c ∈ r.retract)
    (hcs : F.toBase 1 c ∈ F.smooth) (T : ScOperator F V) (h : ∀ ξ : F 0, F.toBase 1 c + ξ ∈ r.U → T 0 (r (F.toBase 1 c + ξ) - F.toBase 1 c) ∈ U → g (T 0 (r (F.toBase 1 c + ξ) - F.toBase 1 c)) = g' (T 0 (r (F.toBase 1 c + ξ) - F.toBase 1 c))) (ζ : F 0) :
    scDeriv U g 0 (T 0 (scDeriv r.U r c ζ)) = scDeriv U g' 0 (T 0 (scDeriv r.U r c ζ)) := by
  set e := F.toBase 1 c with he
  have her : r e = e := r.apply_eq_self_of_mem_retract hc
  let W₁ : Set (F 0) := (fun ξ => ξ + e) ⁻¹' r.U
  have hW₁ : IsOpen W₁ := hr.preimage (continuous_add_const e)
  have hW₁d : IsScDomain F W₁ := (relOpen_univ' hW₁).isScDomain
  have h1 : IsScSmooth (E := F) (F := F) W₁ (fun ξ => r (ξ + e)) := r.isScSmooth.comp hW₁d r.isScDomain (isScSmooth_add_const hcs hW₁d) fun ξ hξ => hξ
  have h01 : (0 : F 0) ∈ W₁ := by
    change 0 + e ∈ r.U
    rw [zero_add]; exact r.retract_subset hc
  have h2 : IsScSmooth (E := F) (F := F) W₁ (fun ξ => r (ξ + e) + -e) := IsScSmooth.comp hW₁d (isScDomain_univ _) (isScSmooth_add_const (F.smooth.neg_mem hcs) (isScDomain_univ _)) h1 (mapsTo_univ _ _)
  have hk1 : r (0 + e) = e := by rw [zero_add, her]
  have hk0 : r (0 + e) + -e = 0 := by rw [hk1, add_neg_cancel]
  let W : Set (F 0) := W₁ ∩ (fun ξ => T 0 (r (ξ + e) + -e)) ⁻¹' U
  have hcont : ContinuousOn (fun ξ => T 0 (r (ξ + e) + -e)) W₁ := (T 0).continuous.comp_continuousOn (IsSck.isSc0 (h2 0)).continuousOn_base
  have hW : IsOpen W := hcont.isOpen_inter_preimage hW₁ hU
  have hWd : IsScDomain F W := (relOpen_univ' hW).isScDomain
  have h0W : (0 : F 0) ∈ W := ⟨h01, by change T 0 (r (0 + e) + -e) ∈ U; rw [hk0, map_zero]; exact h0⟩
  have h0W₁ : (0 : F 1) ∈ F.lvlSet W 1 := by
    change F.toBase 1 0 ∈ W
    rw [map_zero]; exact h0W
  have hWW : W ⊆ W₁ := fun ξ hξ => hξ.1
  have b1 : IsScSmooth (E := F) (F := F) W (fun ξ => r (ξ + e)) := h1.of_subset hWd hWW
  have b2 : IsScSmooth (E := F) (F := F) W (fun ξ => r (ξ + e) + -e) := h2.of_subset hWd hWW
  have hTs := T.isScSmooth (isScDomain_univ F)
  have b3 : IsScSmooth (E := F) (F := V) W (fun ξ => T 0 (r (ξ + e) + -e)) := IsScSmooth.comp hWd (isScDomain_univ _) hTs b2 (mapsTo_univ _ _)
  have hlift0 : ∀ {A : ScBanach} (f : F 0 → A 0), f 0 = 0 → levelMap f 1 (0 : F 1) = 0 := fun f hf => levelMap_eq_of_toBase_eq (by rw [map_zero, map_zero, hf])
  have d1 : ∀ ζ, scDeriv W (fun ξ => r (ξ + e)) 0 ζ = scDeriv r.U r c ζ := fun ζ => by
    have h5 := scDeriv_comp_apply' (relOpen_univ' hW) r.relOpen (isScSmooth_add_const hcs hWd).isSc1 r.isSc1 (fun v hv => hWW hv) h0W₁ ζ
    rw [GWMemoir.scDeriv_add_const_eq hWd hcs h0W₁, ContinuousLinearMap.id_apply, levelMap_eq_of_toBase_eq (y := c) (by rw [map_zero, zero_add])] at h5
    exact h5.symm
  have d2 : ∀ ζ, scDeriv W (fun ξ => r (ξ + e) + -e) 0 ζ = scDeriv r.U r c ζ := fun ζ => by
    have h5 := scDeriv_comp_apply' (relOpen_univ' hW) (relOpen_univ' isOpen_univ) b1.isSc1 (isScSmooth_add_const (F.smooth.neg_mem hcs) (isScDomain_univ _)).isSc1 (mapsTo_univ _ _) h0W₁ ζ
    rw [GWMemoir.scDeriv_add_const_eq (isScDomain_univ _) (F.smooth.neg_mem hcs) (mem_univ _), ContinuousLinearMap.id_apply, d1] at h5
    exact h5.symm
  have d3 : ∀ ζ, scDeriv W (fun ξ => T 0 (r (ξ + e) + -e)) 0 ζ = T 0 (scDeriv r.U r c ζ) := fun ζ => by
    have h5 := scDeriv_comp_apply' (g := T 0) (relOpen_univ' hW) (relOpen_univ' isOpen_univ) b2.isSc1 hTs.isSc1 (mapsTo_univ _ _) h0W₁ ζ
    rw [T.scDeriv_eq (isScDomain_univ _) (mem_univ _), d2] at h5
    exact h5.symm
  have key : ∀ {f : V 0 → G 0}, IsScSmooth (E := V) (F := G) U f → scDeriv W (f ∘ fun ξ => T 0 (r (ξ + e) + -e)) 0 ζ = scDeriv U f 0 (T 0 (scDeriv r.U r c ζ)) := fun {f} hf => by
    have e1 := scDeriv_comp_apply' (g := f) (relOpen_univ' hW) (relOpen_univ' hU) b3.isSc1 hf.isSc1 (fun v hv => hv.2) h0W₁ ζ
    rw [hlift0 _ (by rw [hk0, map_zero]), d3] at e1
    exact e1.symm
  have h6 : IsScSmooth (E := F) (F := G) W (g ∘ fun ξ => T 0 (r (ξ + e) + -e)) := IsScSmooth.comp hWd (relOpen_univ' hU).isScDomain hg b3 fun v hv => hv.2
  have h7 : EqOn (g ∘ fun ξ => T 0 (r (ξ + e) + -e)) (g' ∘ fun ξ => T 0 (r (ξ + e) + -e)) W := fun ξ hξ => by
    have h9 : ∀ w : F 0, w - e = w + -e := fun w => sub_eq_add_neg w e
    have h8 := h ξ (by rw [add_comm]; exact hξ.1)
    rw [add_comm e ξ, h9] at h8
    exact h8 hξ.2
  rw [← key hg, ← key hg', Polyfold.scDeriv_congr hWd h6.isSc1 h7 h0W₁]

end General

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  [T2Space Q] {I I' I₁ : Type} [Fintype I] [Fintype I'] [Fintype I₁] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {Y₁ : I₁ → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {C₁ : BuildingData H (NodedSurface.sigma Y₁)}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}

namespace PreChart.Part

variable {D : PreChart δ B hB L R} {hC : C.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e)
  {hC₁ : C₁.IsBuilding 3 (δ.δ 0).δ} {e₁ : (NodedSurface.sigma Y₁).S → (NodedSurface.sigma Y).S} (𝔮₁ : D.Part hC₁ e₁)
  {β : ℝ → ℝ} {hβ : IsCutoff β} (S : D.Dom hβ) (S' : 𝔮.D'.Dom hβ) (S₁ : 𝔮₁.D'.Dom hβ)

/-! ## 2. The point of the chart at a part -/

include S in
/-- **The level of the restriction** is the level of the floor of the part, if the anchors of this floor lie in the part. -/
theorem level_res (hA : (D.A.Υ 𝔮.i : Set (NodedSurface.sigma Y).S) ⊆ range e) (p : (D.chart S).Sp 0) (j : Fin (C.top + 1)) : (𝔮.D'.chart S').level (𝔮.res p) j = (D.chart S).level p 𝔮.i := by
  classical
  let f : (NodedSurface.sigma Y').S ↪ (NodedSurface.sigma Y).S := ⟨e, 𝔮.hR.emb.injective⟩
  have h1 : D.A.Υ 𝔮.i = (𝔮.D'.A.Υ j).map f := Finset.ext fun x => by
    rw [Finset.mem_map]
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := hA hx
      exact ⟨y, (𝔮.restr.anchor j y).2 hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact (𝔮.restr.anchor j y).1 hy
  refine (congrArg (fun t : ℝ => ((𝔮.D'.A.Υ j).card : ℝ)⁻¹ * t) (Finset.sum_congr rfl fun y hy => congrArg Prod.fst (𝔮.mapOf_res p (𝔮.D'.A.off j y hy)))).trans ?_
  have h2 : ((D.A.Υ 𝔮.i).card : ℝ) = ((𝔮.D'.A.Υ j).card : ℝ) := by rw [h1, Finset.card_map]
  have h3 : ∑ x ∈ D.A.Υ 𝔮.i, (mapOf δ D.𝓕.𝔅 L hB p.1.2.2 x).1 = ∑ y ∈ 𝔮.D'.A.Υ j, (mapOf δ D.𝓕.𝔅 L hB p.1.2.2 (e y)).1 := by rw [h1, Finset.sum_map]; rfl
  exact congrArg₂ (fun a b : ℝ => a⁻¹ * b) h2.symm h3.symm

set_option maxHeartbeats 1000000 in
/-- **The point of the chart at the part is determined by the glued map.** Let the anchors of the floor of the part lie in the part. Let `p` have the levels of the centre, let it satisfy the constraints, and let its glued map have values in `ℝ × Q`. If `p₁` has the same gluing parameters and
deformation parameters and the same glued map as `p`, then the restrictions of `p` and `p₁` have the same image under the retraction of the chart at the part. -/
theorem retr_res_eq (hA : (D.A.Υ 𝔮.i : Set (NodedSurface.sigma Y).S) ⊆ range e) {p p₁ : (D.chart S).Sp 0} (hp : p.1 ∈ glueDom hB) (hp₁ : p₁.1 ∈ glueDom hB) (hr : ∀ m, p.1.1 m = 0) (h1 : p₁.1.1 = p.1.1) (h2 : p₁.1.2.1 = p.1.2.1) (h3 : p₁.2 = p.2)
    (hg : ∀ y ∈ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1), y ∉ B.punct → glueAt β D.𝓕.𝔅 L D.agrees_zero p₁.1 y = glueAt β D.𝓕.𝔅 L D.agrees_zero p.1 y)
    (hl : (D.chart S).level p = (D.chart S).lam) (hs : D.K.Sat L hB p.1.2.2) (hv : ∀ y ∈ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar p.1), y ∉ B.punct → (glueAt β D.𝓕.𝔅 L D.agrees_zero p.1 y).2 ∈ range L.emb)
    (hU₁ : 𝔮.res p₁ ∈ (𝔮.D'.chart S').retr.U) (hU : 𝔮.res p ∈ (𝔮.D'.chart S').retr.U) : (𝔮.D'.chart S').retr (𝔮.res p₁) = (𝔮.D'.chart S').retr (𝔮.res p) := by
  let X := D.chart S
  let X' := 𝔮.D'.chart S'
  have hT := 𝔮.top
  have hE : IsEmpty (Fin C.top) := by rw [hT]; infer_instance
  have hi := isEmpty_ifacePair hC hT
  have hr₁ : ∀ m, p₁.1.1 m = 0 := fun m => (congrFun h1 m).trans (hr m)
  have hqd : (𝔮.res p).1 ∈ glueDom hC := 𝔮.agree.resG_mem_glueDom 𝔮.htop 𝔮.hR hp
  have hqd₁ : (𝔮.res p₁).1 ∈ glueDom hC := 𝔮.agree.resG_mem_glueDom 𝔮.htop 𝔮.hR hp₁
  have ha : (𝔮.res p₁).1.2.1 = (𝔮.res p).1.2.1 := funext fun z => congrFun h2 _
  have hgp : gluePar (𝔮.res p₁).1 = gluePar (𝔮.res p).1 := gluePar_floor hT ha
  have hr' : ∀ x : X'.Sp 0, ∀ m, x.1.1 m = 0 := fun x m => hE.elim m
  have key : ∀ y ∈ MultiDisks.dom 𝔮.D'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p).1), y ∉ C.punct →
      glueAt β 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) 𝔮.D'.agrees_zero (𝔮.res p₁).1 y = glueAt β 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) 𝔮.D'.agrees_zero (𝔮.res p).1 y := fun y hy hy' => by
    have e1 := 𝔮.glueAt_res D.agrees_zero 𝔮.D'.agrees_zero hβ hp₁ hr₁ (hgp ▸ hy) hy'
    have e2 := 𝔮.glueAt_res D.agrees_zero 𝔮.D'.agrees_zero hβ hp hr hy hy'
    exact e1.trans ((hg (e y) (((𝔮.glueEmb hp hr).mem_dom_iff y).2 hy) fun h => hy' ((𝔮.hR.punct y).1 h)).trans e2.symm)
  -- the maps at the anchors and at the additional points
  have hm : ∀ y ∈ (⋃ i, (X'.A.Υ i : Set _)) ∪ X'.P, y ∉ C.special → mapOf δ X'.𝓕.𝔅 X'.L X'.hB (𝔮.res p₁).1.2.2 y = mapOf δ X'.𝓕.𝔅 X'.L X'.hB (𝔮.res p).1.2.2 y := fun y hy hs => by
    have b0 := ChartData.notMem_punct X' hy hs
    have b1 : OffGlued X'.𝓕.𝔅 (𝔮.res p).1 y := ChartData.offGlued X' hy hs
    have b2 : OffGlued X'.𝓕.𝔅 (𝔮.res p₁).1 y := ChartData.offGlued X' hy hs
    exact (ChartData.glueAt_eq_mapOf (X := X') hqd₁ (hr' _) 𝔮.D'.agrees_zero b2 b0).symm.trans ((key y (ChartData.mem_dom_of_offGlued (X := X') hqd b1) b0).trans (ChartData.glueAt_eq_mapOf (X := X') hqd (hr' _) 𝔮.D'.agrees_zero b1 b0))
  have hlam : ∀ j, X'.lam j = X.lam 𝔮.i := fun j => by
    have h5 := 𝔮.level_res S S' hA X.center j
    rw [𝔮.res_center S S'] at h5
    exact h5
  have hl' : X'.level (𝔮.res p) = X'.lam := funext fun j => (𝔮.level_res S S' hA p j).trans ((congrFun hl _).trans (hlam j).symm)
  have hl₁ : X'.level (𝔮.res p₁) = X'.lam := by
    rw [← hl']
    funext j
    refine congrArg _ (Finset.sum_congr rfl fun y hy => ?_)
    rw [hm y (Or.inl (mem_iUnion.2 ⟨j, hy⟩)) (X'.anchor_spec j y hy).2]
  have hs' : X'.K.Sat X'.L X'.hB (𝔮.res p).1.2.2 := by
    intro y hy
    have hyP : y ∈ X'.P := X'.pts_eq.subset hy
    have hy1 : e y ∈ D.K.pts := by
      have h5 : e y ∈ D.P := 𝔮.restr.pts.subset hyP
      exact Finset.mem_coe.1 (D.pts_eq.symm.subset h5)
    have hy' : y ∉ C.punct := ChartData.notMem_punct X' (Or.inr hyP) (X'.con y hy).1
    have h4 := hs (e y) hy1
    have h5 := 𝔮.mapOf_res p hy'
    rw [← h5, ← 𝔮.restr.type y] at h4
    have h6 : anchorLevel D.𝓕.𝔅 L hB D.A p.1.2.2 (flo hB (e y)) = anchorLevel X'.𝓕.𝔅 X'.L X'.hB X'.A (𝔮.res p).1.2.2 (flo hC y) := by
      have h7 : flo hB (e y) = 𝔮.i := Fin.ext (𝔮.floor_eq y)
      rw [h7]
      exact (𝔮.level_res S S' hA p _).symm
    rw [h6] at h4
    exact h4
  have hs₁ : X'.K.Sat X'.L X'.hB (𝔮.res p₁).1.2.2 := by
    intro z hz
    have h5 := hs' z hz
    rw [← hm z (Or.inr (X'.pts_eq.subset hz)) (X'.con z hz).1] at h5
    have h6 : anchorLevel X'.𝓕.𝔅 X'.L X'.hB X'.A (𝔮.res p₁).1.2.2 = anchorLevel X'.𝓕.𝔅 X'.L X'.hB X'.A (𝔮.res p).1.2.2 := hl₁.trans hl'.symm
    rw [h6]; exact h5
  have hv' : ∀ y ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p).1), y ∉ X'.B.punct → (glueAt X'.β X'.𝓕.𝔅 X'.L 𝔮.D'.agrees_zero (𝔮.res p).1 y).2 ∈ range X'.L.emb := fun y hy hy' => by
    have e2 := 𝔮.glueAt_res D.agrees_zero 𝔮.D'.agrees_zero hβ hp hr hy hy'
    have h5 := hv (e y) (((𝔮.glueEmb hp hr).mem_dom_iff y).2 hy) fun h => hy' ((𝔮.hR.punct y).1 h)
    exact (congrArg (fun t : Tgt N => t.2 ∈ range L.emb) e2).mpr h5
  have hv₁ : ∀ y ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p₁).1), y ∉ X'.B.punct → (glueAt X'.β X'.𝓕.𝔅 X'.L 𝔮.D'.agrees_zero (𝔮.res p₁).1 y).2 ∈ range X'.L.emb := fun y hy hy' => by
    have hy : y ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p).1) := hgp ▸ hy
    exact (congrArg (fun t : Tgt N => t.2 ∈ range L.emb) (key y hy hy')).mpr (hv' y hy hy')
  have hF : ∀ x x' : X'.Sp 0, x.1.1 = x'.1.1 := fun x x' => funext fun m => hE.elim m
  have hx := ChartData.toLevel_eq hl'
  have hx₁ := ChartData.toLevel_eq hl₁
  refine (ChartData.eq_of_glued (X'.retr.apply_mem_retract hU) (X'.retr.apply_mem_retract hU₁) 𝔮.D'.agrees_zero ?_ ?_ (fun z => hi.elim z) (c := 0) (fun i _ => by rw [hF (X'.retr (𝔮.res p₁)) (X'.retr (𝔮.res p))]) ?_).1
  · exact congrArg 𝔮.lam h3
  · exact fun e => glPar_floor (hC := hC) hT (x' := (X'.retr (𝔮.res p₁)).1) (x := (X'.retr (𝔮.res p)).1) ha e
  · intro y hy hy'
    have hy : y ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (𝔮.res p).1) := by
      have h5 : gluePar (X'.retr (𝔮.res p)).1 = gluePar (𝔮.res p).1 := gluePar_floor hT rfl
      exact h5 ▸ hy
    have h5 := ChartData.glueAt_retr hU₁ (by rw [hx₁]; exact hs₁) 𝔮.D'.agrees_zero (by rw [hx₁]; exact hv₁) (y := y) (by rw [hx₁]; exact hgp.symm ▸ hy) hy'
    have h6 := ChartData.glueAt_retr hU (by rw [hx]; exact hs') 𝔮.D'.agrees_zero (by rw [hx]; exact hv') (y := y) (by rw [hx]; exact hy) hy'
    rw [hx₁] at h5
    rw [hx] at h6
    exact h5.trans ((key y hy hy').trans (h6.symm.trans (tShift_zero _).symm))

/-! ## 3. The restriction as an operator -/

/-- The restriction of the constants and phases at the ends, as a linear map. -/
def resParL (hR : C.IsRestr B e) : NPar B →ₗ[ℝ] NPar C where
  toFun := hR.resPar 0
  map_add' m m' := by
    refine Prod.ext (funext fun z => Prod.ext (PEnd.cst_add' _ _ _) (Prod.ext (PEnd.cst_add' _ _ _) (Prod.ext (PEnd.phase_add' _ _ _) ?_))) (funext fun z => Prod.ext (PEnd.cst_add' _ _ _) (PEnd.phase_add' _ _ _))
    simp only [BuildingData.IsRestr.resPar, PEnd.phase_add', Pi.zero_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply]; push_cast; ring
  map_smul' t m := by
    refine Prod.ext (funext fun z => Prod.ext (PEnd.cst_smul _ _ _) (Prod.ext (PEnd.cst_smul _ _ _) (Prod.ext (PEnd.phase_smul _ _ _) ?_))) (funext fun z => Prod.ext (PEnd.cst_smul _ _ _) (PEnd.phase_smul _ _ _))
    simp only [BuildingData.IsRestr.resPar, PEnd.phase_smul, Pi.zero_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; push_cast; ring

/-- **The restriction of the parameters is an sc-operator.** -/
def resOp : ScOperator (D.𝓕.PSp N hB) (𝔮.D'.𝓕.PSp N hC) :=
  letI := hB.fintypeFree
  letI := hC.fintypeFree
  ScOperator.prodMap (ScOperator.prodMap (ScOperator.ofConst (LinearMap.toContinuousLinearMap (LinearMap.funLeft ℝ ℝ fun m : Fin C.top => (⟨m + 𝔮.i, by have := 𝔮.htop; omega⟩ : Fin B.top))))
    (ScOperator.prodMap (ScOperator.ofConst (LinearMap.toContinuousLinearMap (LinearMap.funLeft ℝ ℂ 𝔮.agree.resNode)))
      (ScOperator.prodMap (ScOperator.ofConst (LinearMap.toContinuousLinearMap (resParL 𝔮.hR))) (𝔮.hR.compE hC hB N)))) (ScOperator.ofConst (𝔮.lam.restrictScalars ℝ))

theorem resOp_apply (p : (D.𝓕.PSp N hB) 0) : 𝔮.resOp 0 p = 𝔮.res p := rfl

/-- The restriction of the extension by `0` is `0`, for a tangent vector `τ` which is `0` on the common part of `C` and `C₁`: this part has no punctures and no nodal points, and the map of `τ` is `0` there. -/
theorem res_ins_sigOp {σ : 𝔮.D'.𝓕.DefPar →L[ℝ] D.𝓕.DefPar} (hσ₁ : ∀ w, 𝔮₁.lam (σ w) = 0) (hp : ∀ x ∈ range e₁ ∩ range e, x ∉ B.punct) (hn : ∀ x ∈ range e₁ ∩ range e, x ∉ (NodedSurface.sigma Y).nodalPts) {τ : (𝔮.D'.chart S').Sp 0}
    (hτ : ∀ y, e y ∈ range e₁ → (endSystem δ hC).ev (ℝ × RN N) (by norm_num) 0 y (ZSp.rest τ.1.2.2) = 0) : 𝔮₁.res ((D.chart S).ins 0 (𝔮.sigOp S S' σ 0 τ)) = 0 := by
  have hE : IsEmpty (Fin C₁.top) := by rw [𝔮₁.top]; infer_instance
  have hi := isEmpty_ifacePair hC₁ 𝔮₁.top
  refine Prod.ext (Prod.ext (funext fun m => hE.elim m) (Prod.ext (funext fun z => ?_) ?_)) (hσ₁ _)
  · obtain ⟨⟨a, b⟩, hz⟩ := z
    have h1 : e₁ a ∈ (𝔮₁.agree.resNode ⟨s(a, b), hz⟩).1 := Sym2.mem_map.2 ⟨a, Sym2.mem_mk_left _ _, rfl⟩
    exact 𝔮.agree.extA_eq_zero _ h1 fun h => hn _ ⟨⟨a, rfl⟩, h⟩ ⟨_, (𝔮₁.agree.resNode ⟨s(a, b), hz⟩).2.1, h1⟩
  · refine ZSp.ext ?_ ?_
    · refine Prod.ext (funext fun z => isEmptyElim z) (funext fun z => ?_)
      have h1 := BuildingData.IsRestr.cst_extPar (e := e) (ZSp.par τ.1.2.2) (𝔮₁.hR.pEnd (.inr (.inr z)))
      have h2 := BuildingData.IsRestr.phase_extPar (e := e) (ZSp.par τ.1.2.2) (𝔮₁.hR.pEnd (.inr (.inr z)))
      have h3 : (𝔮₁.hR.pEnd (.inr (.inr z))).pt ∉ range e := fun h => hp _ ⟨by rw [𝔮₁.hR.pt_pEnd]; exact ⟨_, rfl⟩, h⟩ (PEnd.pt_mem _)
      rw [show PEnd.valAt e (ZSp.par τ.1.2.2) (𝔮₁.hR.pEnd (.inr (.inr z))).pt = 0 from PEnd.valAt_off _ h3] at h1 h2
      exact Prod.ext h1 h2
    · refine EndSystem.ev_injective fun y => ?_
      refine (𝔮₁.hR.ev_compE hC₁ hB 0 _ y).trans (Eq.trans ?_ (map_zero _).symm)
      by_cases h : e₁ y ∈ range e
      · obtain ⟨y', hy'⟩ := h
        have h1 := (𝔮.agree.exists_extE hC hB 𝔮.hR N).choose_spec.1 0 (ZSp.rest τ.1.2.2) y'
        rw [hy'] at h1
        exact h1.trans (hτ y' ⟨y, hy'.symm⟩)
      · exact (𝔮.agree.exists_extE hC hB 𝔮.hR N).choose_spec.2 0 _ _ h

/-! ## 4. The derivative -/

set_option maxHeartbeats 1000000 in
/-- **The variation of the part `C₁` does not change to first order** along `Σ τ`, for a tangent vector `τ` at the centre of the chart at `C` which is `0` on the common part of `C` and `C₁`. The anchors of the floor lie in `C₁`. -/
theorem scDeriv_varb_sigOp_eq_zero (h : D.v₀ ∈ (ZSp δ hB N).smooth) (hA : (D.A.Υ 𝔮₁.i : Set (NodedSurface.sigma Y).S) ⊆ range e₁) {σ : 𝔮.D'.𝓕.DefPar →L[ℝ] D.𝓕.DefPar} (hσ : ∀ w, 𝔮.lam (σ w) = w) (hσ₁ : ∀ w, 𝔮₁.lam (σ w) = 0)
    (hp : ∀ x ∈ range e₁ ∩ range e, x ∉ B.punct) (hn : ∀ x ∈ range e₁ ∩ range e, x ∉ (NodedSurface.sigma Y).nodalPts) {c' : (𝔮.D'.chart S').Sp 1} (hc' : (𝔮.D'.chart S').Sp.toBase 1 c' = (𝔮.D'.chart S').center) {τ : (𝔮.D'.chart S').Sp 0}
    (hτ : τ ∈ range (scDeriv (𝔮.D'.chart S').retr.U (𝔮.D'.chart S').retr c')) (h0 : ∀ y, e y ∈ range e₁ → (endSystem δ hC).ev (ℝ × RN N) (by norm_num) 0 y (ZSp.rest τ.1.2.2) = 0) :
    scDeriv (E := (D.chart S).Var) (F := (𝔮₁.D'.chart S₁).Sp) (𝔮₁.varbDom S S₁) (𝔮₁.varb S S₁) 0 (𝔮.sigOp S S' σ 0 τ) = 0 := by
  let X := D.chart S
  let X' := 𝔮.D'.chart S'
  let X₁ := 𝔮₁.D'.chart S₁
  -- the restriction of the parameters before the retraction
  let T : ScOperator X.Var X₁.Sp := 𝔮₁.resOp.comp X.ins
  have hT : ∀ u, 𝔮₁.res (X.center + X.ins 0 u) = T 0 u + X₁.center := fun u =>
    (map_add (𝔮₁.resOp 0) X.center (X.ins 0 u)).trans ((add_comm _ _).trans (congrArg (T 0 u + ·) (𝔮₁.res_center S S₁)))
  let U : Set (X.Var 0) := 𝔮₁.varbDom S S₁ ∩ (fun u => T 0 u + X₁.center) ⁻¹' X₁.retr.U
  have hU : IsOpen U := (𝔮₁.isOpen_varbDom S S₁ h).inter ((𝔮₁.isOpen_retr_U S₁).preimage ((T 0).continuous.add continuous_const))
  have h0U : (0 : X.Var 0) ∈ U := ⟨𝔮₁.zero_mem_varbDom S S₁, by
    change T 0 0 + X₁.center ∈ X₁.retr.U
    rw [map_zero, zero_add]; exact X₁.retr.retract_subset X₁.center_mem⟩
  have hUd := (relOpen_univ' hU).isScDomain
  have hcs := 𝔮₁.center_smooth' S S₁ h
  have g1 : IsScSmooth (E := X.Var) (F := X₁.Sp) U (𝔮₁.varb S S₁) := (𝔮₁.isScSmooth_varb S S₁ h).of_subset hUd inter_subset_left
  have g2 : IsScSmooth (E := X.Var) (F := X₁.Sp) U (fun u => T 0 u + X₁.center) := IsScSmooth.comp hUd (isScDomain_univ _) (isScSmooth_add_const hcs (isScDomain_univ _)) (T.isScSmooth hUd) (mapsTo_univ _ _)
  have g3 : IsScSmooth (E := X.Var) (F := X₁.Sp) U (fun u => X₁.retr (T 0 u + X₁.center)) := IsScSmooth.comp hUd X₁.retr.isScDomain X₁.retr.isScSmooth g2 fun u hu => hu.2
  obtain ⟨ζ, rfl⟩ := hτ
  have a1 : X'.Sp.toBase 1 c' ∈ X'.retr.retract := by rw [hc']; exact X'.center_mem
  have a2 : X'.Sp.toBase 1 c' ∈ X'.Sp.smooth := by rw [hc']; exact 𝔮.center_smooth' S S' h
  have e1 := scDeriv_eq_along_section hU h0U g1 g3 X'.retr (𝔮.isOpen_retr_U S') a1 a2 (𝔮.sigOp S S' σ) (fun ξ hξ hu => by
    rw [hc'] at hξ hu ⊢
    have b1 := X'.retr.apply_mem_retract hξ
    set q := X'.retr (X'.center + ξ)
    have b2 : X.center + X.ins 0 (𝔮.sigOp S S' σ 0 (q - X'.center)) = 𝔮.put σ q := 𝔮.center_add_sigOp S S' σ q
    have b3 : 𝔮.put σ q ∈ X.retr.U := b2 ▸ hu.1.1
    have b4 : X.var (𝔮.sigOp S S' σ 0 (q - X'.center)) = X.retr (𝔮.put σ q) := congrArg X.retr b2
    have b5 : 𝔮₁.res (X.retr (𝔮.put σ q)) ∈ X₁.retr.U := b4 ▸ hu.1.2
    have b6 := hT (𝔮.sigOp S S' σ 0 (q - X'.center))
    rw [b2] at b6
    have b7 : 𝔮₁.res (𝔮.put σ q) ∈ X₁.retr.U := by rw [b6]; exact hu.2
    obtain ⟨hd, hg⟩ := 𝔮.glueAt_retr_put S S' σ hσ b1 b3
    refine Eq.trans ?_ (congrArg X₁.retr b6)
    refine (congrArg (fun p => X₁.retr (𝔮₁.res p)) b4).trans ?_
    exact 𝔮₁.retr_res_eq S S₁ hA hd (ChartData.mem_glueDom (X.retr.apply_mem_retract b3)) (fun _ => rfl) rfl rfl rfl hg (𝔮.level_put S S' σ hσ b1) (𝔮.sat_put S S' σ hσ b1) (fun x hx hx' => 𝔮.range_put S S' σ hσ b1 hd hx hx') b5 b7) ζ
  have e0 : scDeriv (E := X.Var) (F := X₁.Sp) U (𝔮₁.varb S S₁) 0 = scDeriv (𝔮₁.varbDom S S₁) (𝔮₁.varb S S₁) 0 := scDeriv_shrink hU inter_subset_left h0U (𝔮₁.isScSmooth_varb S S₁ h).isSc1
  refine (congrArg (fun A : X.Var 0 →L[ℝ] X₁.Sp 0 => A (𝔮.sigOp S S' σ 0 (scDeriv X'.retr.U X'.retr c' ζ))) e0).symm.trans (e1.trans ?_)
  -- the derivative of the second map
  have h0W : (0 : X.Var 1) ∈ X.Var.lvlSet U 1 := by
    change X.Var.toBase 1 0 ∈ U
    rw [map_zero]; exact h0U
  let W : Set (X₁.Sp 0) := (fun w => w + X₁.center) ⁻¹' X₁.retr.U
  have hW : IsOpen W := (𝔮₁.isOpen_retr_U S₁).preimage (continuous_id.add continuous_const)
  have hWd := (relOpen_univ' hW).isScDomain
  have g4 : IsScSmooth (E := X₁.Sp) (F := X₁.Sp) W (fun w => X₁.retr (w + X₁.center)) := IsScSmooth.comp hWd X₁.retr.isScDomain X₁.retr.isScSmooth (isScSmooth_add_const hcs hWd) fun w hw => hw
  have e2 := scDeriv_comp_apply' (f := T 0) (g := fun w => X₁.retr (w + X₁.center)) (relOpen_univ' hU) (relOpen_univ' hW) (T.isScSmooth hUd).isSc1 g4.isSc1 (fun u hu => hu.2) h0W (𝔮.sigOp S S' σ 0 (scDeriv X'.retr.U X'.retr c' ζ))
  rw [T.scDeriv_eq hUd h0W] at e2
  refine e2.symm.trans ?_
  have e3 : T 0 (𝔮.sigOp S S' σ 0 (scDeriv X'.retr.U X'.retr c' ζ)) = 0 := 𝔮.res_ins_sigOp 𝔮₁ S S' hσ₁ hp hn h0
  rw [e3, map_zero]

/-! ## 5. The deformation parameters -/

/-- **A right inverse of the restriction to `C`** for which the restrictions to other parts are `0`: the surfaces `Y_c` which contain components of both parts have no deformations. -/
theorem exists_right_inverse {𝒥 : Type} {J₁ : 𝒥 → Type} [∀ b, Fintype (J₁ b)] {Z : ∀ b, J₁ b → NodalSurface 0} {G : ∀ b, BuildingData H (NodedSurface.sigma (Z b))} {hG : ∀ b, (G b).IsBuilding 3 (δ.δ 0).δ} {ε : ∀ b, (NodedSurface.sigma (Z b)).S → (NodedSurface.sigma Y).S} (𝔯 : ∀ b, D.Part (hG b) (ε b))
    (hs : ∀ b c₁ c, (𝔯 b).emb.κ c₁ = 𝔮.emb.κ c → Subsingleton (D.𝓕.S.G (𝔮.emb.κ c)).𝔡.E) : ∃ σ : 𝔮.D'.𝓕.DefPar →L[ℝ] D.𝓕.DefPar, (∀ w, 𝔮.lam (σ w) = w) ∧ ∀ b w, (𝔯 b).lam (σ w) = 0 := by
  classical
  obtain ⟨σ, hσ⟩ := exists_defPar_ext (𝒥 := Unit) (q := fun c => (𝔮.nat c).choose) (fun _ => 𝔮.defr) (fun _ => 𝔮.hR.emb.injective) (fun _ _ _ _ _ => rfl) ()
  -- the restriction depends only on the parameters of the surfaces which contain components of the part
  have hloc : ∀ {I₂ : Type} [Fintype I₂] {Y₂ : I₂ → NodalSurface 0} {C₂ : BuildingData H (NodedSurface.sigma Y₂)} {hC₂ : C₂.IsBuilding 3 (δ.δ 0).δ} {e₂ : (NodedSurface.sigma Y₂).S → (NodedSurface.sigma Y).S} (𝔯 : D.Part hC₂ e₂) (v v' : D.𝓕.DefPar),
      (∀ c, v (𝔯.emb.κ c) = v' (𝔯.emb.κ c)) → 𝔯.lam v = 𝔯.lam v' := fun 𝔯 v v' hv => funext fun c => by
    obtain ⟨hZ, q', hq'⟩ := 𝔯.defr.coh c
    refine q'.injective ?_
    rw [hq', hq', hv]
  let P : D.𝓕.DefPar →ₗ[ℝ] D.𝓕.DefPar := {
    toFun := fun v c => if ∃ c', 𝔮.emb.κ c' = c then v c else 0
    map_add' := fun v v' => funext fun c => by
      by_cases hc : ∃ c', 𝔮.emb.κ c' = c
      · simp only [if_pos hc, Pi.add_apply]
      · simp only [if_neg hc, Pi.add_apply, add_zero]
    map_smul' := fun t v => funext fun c => by
      by_cases hc : ∃ c', 𝔮.emb.κ c' = c
      · simp only [if_pos hc, Pi.smul_apply, RingHom.id_apply]
      · simp only [if_neg hc, Pi.smul_apply, RingHom.id_apply, smul_zero] }
  have hP : ∀ v c, P v c = if ∃ c', 𝔮.emb.κ c' = c then v c else 0 := fun v c => rfl
  refine ⟨(LinearMap.toContinuousLinearMap P).comp σ, fun w => ?_, fun b w => ?_⟩
  · refine (hloc 𝔮 _ (σ w) fun c => ?_).trans (hσ w).1
    exact (hP _ _).trans (if_pos ⟨c, rfl⟩)
  · refine (hloc (𝔯 b) _ 0 fun c₁ => ?_).trans (map_zero _)
    refine (hP _ _).trans ?_
    by_cases hc : ∃ c', 𝔮.emb.κ c' = (𝔯 b).emb.κ c₁
    · obtain ⟨c', hc'⟩ := hc
      have := hs b c₁ c' hc'.symm
      rw [hc'] at this
      exact Subsingleton.elim _ _
    · exact if_neg hc

/-! ## 6. All parts together -/

/-- **Tangent vectors at the parts which are `0` on the common components are attained together.** Let `C_k` be parts of `B`, the common points of two of which lie in a set `Z` without punctures and nodal points. Let the anchors of the floors lie in all parts, and let the surfaces `Y_c` which contain
components of two parts have no deformations. If `τ_k` is a tangent vector at the centre of the chart at `C_k` whose map is `0` on `Z`, for all `k`, then there is one direction `v` at the building with `D varb_k(0) v = τ_k` for all `k`. -/
theorem exists_common_variation {𝒦 : Type} [Finite 𝒦] {J₁ : 𝒦 → Type} [∀ k, Fintype (J₁ k)] {Z₁ : ∀ k, J₁ k → NodalSurface 0} {G : ∀ k, BuildingData H (NodedSurface.sigma (Z₁ k))} {hG : ∀ k, (G k).IsBuilding 3 (δ.δ 0).δ} {ε : ∀ k, (NodedSurface.sigma (Z₁ k)).S → (NodedSurface.sigma Y).S}
    (𝔯 : ∀ k, D.Part (hG k) (ε k)) (Sr : ∀ k, (𝔯 k).D'.Dom hβ) (h : D.v₀ ∈ (ZSp δ hB N).smooth) {Z : Set (NodedSurface.sigma Y).S} (hZ : ∀ k k', k ≠ k' → range (ε k) ∩ range (ε k') ⊆ Z) (hp : ∀ x ∈ Z, x ∉ B.punct) (hn : ∀ x ∈ Z, x ∉ (NodedSurface.sigma Y).nodalPts)
    (hA : ∀ k, (D.A.Υ (𝔯 k).i : Set (NodedSurface.sigma Y).S) ⊆ range (ε k)) (hs : ∀ k k', k ≠ k' → ∀ c₁ c, (𝔯 k').emb.κ c₁ = (𝔯 k).emb.κ c → Subsingleton (D.𝓕.S.G ((𝔯 k).emb.κ c)).𝔡.E)
    {c' : ∀ k, ((𝔯 k).D'.chart (Sr k)).Sp 1} (hc' : ∀ k, ((𝔯 k).D'.chart (Sr k)).Sp.toBase 1 (c' k) = ((𝔯 k).D'.chart (Sr k)).center) (τ : ∀ k, ((𝔯 k).D'.chart (Sr k)).Sp 0)
    (hτ : ∀ k, τ k ∈ range (scDeriv ((𝔯 k).D'.chart (Sr k)).retr.U ((𝔯 k).D'.chart (Sr k)).retr (c' k))) (h0 : ∀ k y, ε k y ∈ Z → (endSystem δ (hG k)).ev (ℝ × RN N) (by norm_num) 0 y (ZSp.rest (τ k).1.2.2) = 0) :
    ∃ v : (D.chart S).Var 0, ∀ k, scDeriv (E := (D.chart S).Var) (F := ((𝔯 k).D'.chart (Sr k)).Sp) ((𝔯 k).varbDom S (Sr k)) ((𝔯 k).varb S (Sr k)) 0 v = τ k := by
  classical
  have := Fintype.ofFinite 𝒦
  have hσ : ∀ k, ∃ σ : (𝔯 k).D'.𝓕.DefPar →L[ℝ] D.𝓕.DefPar, (∀ w, (𝔯 k).lam (σ w) = w) ∧ ∀ k', k' ≠ k → ∀ w, (𝔯 k').lam (σ w) = 0 := fun k => by
    obtain ⟨σ, h1, h2⟩ := (𝔯 k).exists_right_inverse (fun k' : {k' // k' ≠ k} => 𝔯 k'.1) fun k' c₁ c hc => hs k k'.1 k'.2.symm c₁ c hc
    exact ⟨σ, h1, fun k' hk' => h2 ⟨k', hk'⟩⟩
  choose σ hσ hσ' using hσ
  choose ζ hζ using hτ
  refine ⟨∑ k, (𝔯 k).sigOp S (Sr k) (σ k) 0 (τ k), fun k => ?_⟩
  rw [map_sum, Finset.sum_eq_single k]
  · rw [← hζ k]
    exact (𝔯 k).scDeriv_varb_sigOp S (Sr k) (σ k) h (hσ k) (hc' k) (ζ k)
  · intro k' _ hk
    exact (𝔯 k').scDeriv_varb_sigOp_eq_zero (𝔯 k) S (Sr k') (Sr k) h (hA k) (hσ k') (hσ' k' k hk.symm) (fun x hx => hp x (hZ k k' hk.symm hx)) (fun x hx => hn x (hZ k k' hk.symm hx)) (hc' k') ⟨ζ k', hζ k'⟩
      fun y hy => h0 k' y (hZ k k' hk.symm ⟨hy, ⟨y, rfl⟩⟩)
  · exact fun hk => absurd (Finset.mem_univ k) hk

end PreChart.Part

end SFT
