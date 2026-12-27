import SFT.Orbit.StraightenMap
import SFT.Filler.OrbitDecorations
import Polyfold.Chapter10.StrongBundleEquivalence
import Polyfold.Chapter18.LinearizationSetLocal

/-!
# The straightening on the strong bundles of the `(0,1)`-forms

`Y` is the space of the glued cylinders near an orbit (Fish–Hofer, *Polyfold and SFT Notes II*, arXiv 1808.04939, Theorem 3.22), and the
strong bundle over `Y` is, as in 3.7.1, the pull-back of `X₀^{ℓ,δ}(ℝ^ι)` by the gluing parameter `ā : Y → 𝔹`.  Over `EndX` take the trivial
strong bundle with the fibre `F = H^{ℓ,δ}(ℝ⁺ × S¹, ℝ^ι)`, `F_m = H^{ℓ+m,δ_m}`.  Let `θ_L(s) = β(s - L)`; the support is in `s ≤ L + 1`, where
`ρ_L(v) = v`.  The order `ℓ` and the finite set `ι` are arbitrary; Notes II have `ℓ = 2`.

* `formBun`, `endBun`: the two strong bundles; `formBun_eq`: for `ℓ = 2`, `ι = Option (Fin N)` the first is `SFT.Filler.EBun`.
* `formX`: `(y, ζ) ↦ (κ_L(y), θ_L ζ)`; `formX_node`, `formX_cyl`: its values over `(0, u)` and over the points with `a ≠ 0`;
  **`isStrongBundleMapOn_formX`**: it is a strong bundle map over `𝒲_L` which covers `κ_L`.
* `extX`: `(y, ξ) ↦ (y, θ_L ξ)`, extended by `0`; `extX_node`, `extX_cyl`; **`isStrongBundleMapOn_extX`**: it is a strong bundle map covering the
  identity; `formX_extX`: `formX ∘ extX = θ_L²`.
* **`isScPlusSectionOn_pull`**: if `s` is an sc⁺-section over the open set `O ⊂ EndX`, then `y ↦ θ_L · s(κ_L(y))` is an sc⁺-section over
  `𝒲_L ∩ κ_L⁻¹(O)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev Polyfold.StrongBundle GWMemoir GWMemoir.Neck SFT.Filler

noncomputable section

namespace SFT

open PointedDisk DiskPair

/-! ## 1. Trivial bundles on the level `[1]` -/

section TrivOne

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {B₀ : Set W} (hB : IsOpen B₀) (b₀ : B₀)
  {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {S : Set X} {F : ScBanach}

lemma mem_oneSet_trivB (y : TrivTot B₀ F) : y ∈ (trivB hB b₀ F).oneSet ↔ y.2 ∈ range (F.toBase 1) :=
  (trivB hB b₀ F).mem_oneSet_iff (trivChart_mem hB b₀ F) (mem_univ y)

/-- **Change of the base point**: if `x ↦ (b(x), ξ(x))` is sc-smooth into `(B₀ ◁ F)[1]` and `g : X → B₀` is sc-smooth, then
`x ↦ (g(x), ξ(x))` is sc-smooth into `(B₀ ◁ F)[1]`. -/
theorem exists_one_base {G : X → (trivB hB b₀ F).One} (hG : P.IsScSmoothOn (trivB hB b₀ F).toMPolyfold1 G S) {g : X → B₀}
    (hg : P.IsScSmoothOn (openBase hB b₀) g S) : ∃ G' : X → (trivB hB b₀ F).One,
      (∀ x, (trivB hB b₀ F).oneVal (G' x) = (g x, ((trivB hB b₀ F).oneVal (G x)).2)) ∧
        P.IsScSmoothOn (trivB hB b₀ F).toMPolyfold1 G' S := by
  have hm : ∀ x, ((g x, ((trivB hB b₀ F).oneVal (G x)).2) : TrivTot B₀ F) ∈ (trivB hB b₀ F).oneSet := fun x =>
    (mem_oneSet_trivB hB b₀ (F := F) (g x, ((trivB hB b₀ F).oneVal (G x)).2)).2
      ((mem_oneSet_trivB hB b₀ ((trivB hB b₀ F).oneVal (G x))).1 ((trivB hB b₀ F).oneVal_mem (G x)))
  refine ⟨fun x => (trivB hB b₀ F).oneMk _ (hm x), fun x => rfl, ?_⟩
  refine isScSmoothOn_of_exists_charts hG.isOpen fun x hx => ?_
  obtain ⟨φ, hφ, hxφ⟩ := P.exists_isChart_mem_source x
  have hS := hG.isOpen.inter φ.isOpen_source
  have hc := trivChart_mem hB b₀ F
  have h1 := hg.smooth φ (trivChart hB b₀ F).φ hφ (trivChart hB b₀ F).isChart _ hS subset_rfl fun _ _ => mem_univ _
  have h2 := hG.smooth φ (oneChart hc (G x)) hφ ((trivB hB b₀ F).isChart_oneChart hc _) _ hS subset_rfl fun _ _ => mem_univ _
  have h3 : IsScSmoothRetractMap ((trivChart hB b₀ F).φ.model.E.prod (trivChart hB b₀ F).F.shift) ((trivChart hB b₀ F).φ.model.C ×ˢ univ)
      (strongShiftOne (trivChart hB b₀ F).K) (trivChart hB b₀ F).F.shift univ univ Prod.snd :=
    ((trivChart hB b₀ F).φ.model.E.prodSndOp (trivChart hB b₀ F).F.shift).isScSmoothRetractMap (trivChart hB b₀ F).isScRetract_one
      (mapsTo_univ _ _)
  have h4 := h3.comp h2 (trivChart hB b₀ F).isScRetract_one
  refine ⟨φ, oneChart hc _, S ∩ φ.source, hφ, (trivB hB b₀ F).isChart_oneChart hc (G x), hS, ⟨hx, hxφ⟩, subset_rfl,
    fun _ _ => mem_univ _, (IsScSmoothRetractMap.scPair h1 h4 ?_).congr fun _ _ => rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (oneChart hc (G x)).mapsTo_model ((trivB hB b₀ F).oneMk _ (hm (φ.symm (φ z)))) (mem_univ _)

end TrivOne

/-! ## 2. The bundles -/

section Defs

variable {N : ℕ} {D : DiskPair} (o : WOrbitRN N) {β : ℝ → ℝ} (hβ : IsCutoff β) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (ℓ : ℕ) (ι : Type) [Fintype ι]

/-- The pairs of functions on the two half-cylinders, of class `H^{ℓ+m,δ_m}`, for the weights of the orbit. -/
abbrev gluedFormSc : ScBanach := pairSc ℓ o.δ o.δ_pos.le o.δ_mono ι

/-- The fibre `F`, `F_m = H^{ℓ+m,δ_m}(ℝ⁺ × S¹, ℝ^ι)`. -/
abbrev endSc : ScBanach := vecSc ι (scHalfPosOff ℓ o.δ o.δ_pos.le o.δ_mono)

/-- The total space over `Y`. -/
abbrev FormTot : Type := pullbackSpace (X0proj ℓ o.δ o.δ_pos.le o.δ_mono hβ ι) (aD (o := o) hβ x₀ y₀)

instance : TopologicalSpace.MetrizableSpace (FormTot o hβ x₀ y₀ ℓ ι) := inferInstance

instance : ParacompactSpace (FormTot o hβ x₀ y₀ ℓ ι) := paracompactSpace_of_metrizableSpace _

/-- **The strong bundle over `Y`**: the pull-back of `X₀^{ℓ,δ}(ℝ^ι)` by `ā`. -/
def formBun : StrongBundle (yPolyfold D o hβ) (pullbackProj (X0proj ℓ o.δ o.δ_pos.le o.δ_mono hβ ι) (aD (o := o) hβ x₀ y₀)) :=
  (X0bundle ℓ o.δ o.δ_pos.le o.δ_mono hβ ι).pullback (isScSmoothMap_aD hβ x₀ y₀)

/-- For `ℓ = 2` and values in `ℝ × ℝᴺ` this is the bundle of Notes II, 3.7.1. -/
theorem formBun_eq : formBun o hβ x₀ y₀ 2 (Option (Fin N)) = EBun hβ x₀ y₀ o := rfl

instance (F : ScBanach) : TopologicalSpace.MetrizableSpace (TrivOver F (fun _ : EndX D o => zeroD)) := inferInstance

instance (F : ScBanach) : ParacompactSpace (TrivOver F (fun _ : EndX D o => zeroD)) := paracompactSpace_of_metrizableSpace _

lemma isScSmoothMap_zeroD : (endXPolyfold D o).IsScSmoothMap discPolyfold (fun _ : EndX D o => zeroD) :=
  isScSmoothOn_openBase Metric.isOpen_ball zeroD ((isScSmoothOn_const (P := scPolyfold (ScBanach.const ℂ)) (x := (0 : ℂ))
    (mem_iInter.2 fun _ => ((scPolyfold (ScBanach.const ℂ)).mem_levelSet_iff (isChart_scChart _) (mem_univ _)).2 ⟨0, map_zero _⟩)
    isOpen_univ).congr fun _ _ => rfl)

/-- **The strong bundle over `EndX`**: `EndX ◁ F`. -/
def endBun : StrongBundle (endXPolyfold D o) (pullbackProj (trivProj glDisc (endSc o ℓ ι)) (fun _ : EndX D o => zeroD)) :=
  pullTriv Metric.isOpen_ball zeroD (endSc o ℓ ι) (isScSmoothMap_zeroD o)

/-- Multiplication by `θ_L(s) = β(s - L)` on `F`. -/
def thetaOp (L : ℝ) : ScOperator (endSc o ℓ ι) (endSc o ℓ ι) :=
  vecOp (resOp (mulSc ℓ o.δ o.δ_pos.le o.δ_mono ((IsStep.of_cutoff hβ).mult_shift L)) (Ioi 0) (Ioi 0) measurableSet_Ioi measurableSet_Ioi)

variable {o ℓ ι}

/-- The class on `ℝ⁺ × S¹` of an `ι`-tuple `w` of functions on `ℝ × S¹`. -/
def endMk (w : ι → H (ℓ + 0) (δ_nonneg o.δ o.δ_pos.le o.δ_mono 0)) : (endSc o ℓ ι) 0 := fun i => qPo ℓ o.δ o.δ_pos.le o.δ_mono 0 (w i)

lemma endMk_surjective (ξ : (endSc o ℓ ι) 0) : ∃ w, ξ = endMk w := by
  choose w hw using fun i => Submodule.mkQ_surjective _ (ξ i)
  exact ⟨w, funext fun i => (hw i).symm⟩

/-- `θ_L w`. -/
def thetaRep (L : ℝ) (w : ι → H (ℓ + 0) (δ_nonneg o.δ o.δ_pos.le o.δ_mono 0)) : ι → H (ℓ + 0) (δ_nonneg o.δ o.δ_pos.le o.δ_mono 0) :=
  fun i => mulHL _ ((IsStep.of_cutoff hβ).mult_shift L (ℓ + 0)) (w i)

lemma thetaOp_mk (L : ℝ) (w : ι → H (ℓ + 0) (δ_nonneg o.δ o.δ_pos.le o.δ_mono 0)) :
    thetaOp o hβ ℓ ι L 0 (endMk w) = endMk (thetaRep hβ L w) :=
  funext fun i => resOp_mk (keeps_mul _ _) _ _ 0 (w i)

variable {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (A : AveragingCoordinate (orbitLoop hγ₀)) (L : ℝ)

/-- **`(y, ζ) ↦ (κ_L(y), θ_L ζ)`**; the function `ζ` on `Z_a` is extended by `0` after the multiplication. -/
def formX (e : FormTot o hβ x₀ y₀ ℓ ι) : TrivOver (endSc o ℓ ι) (fun _ : EndX D o => zeroD) :=
  TrivOver.mk (kapX hβ hγ₀ A x₀ y₀ L e.1.1) (thetaOp o hβ ℓ ι L 0 (hatCo hβ e.1.2).2.1)

/-- **`(y, ξ) ↦ (y, θ_L ξ)`**, extended by `0`. -/
def extX (z : TrivOver (endSc o ℓ ι) (aD (o := o) hβ x₀ y₀)) : FormTot o hβ x₀ y₀ ℓ ι :=
  ⟨(z.1.1, hatPlus hβ (aD hβ x₀ y₀ z.1.1, (thetaOp o hβ ℓ ι L 0 z.1.2.2, 0))), rfl⟩

end Defs

/-! ## 3. The values -/

section Values

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) {ℓ : ℕ} {ι : Type} [Fintype ι]
  {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (A : AveragingCoordinate (orbitLoop hγ₀)) {L : ℝ}

/-- The point `(ũ, ξ)`, `ξ = (ξ^x, ξ^y)`, over the nodal element `(0, u)`. -/
def formNode (u : ZD D o) (ξ : (gluedFormSc o ℓ ι) 0) : FormTot o hβ x₀ y₀ ℓ ι := ⟨(YD.node hβ u, X0.node hβ ξ), aD_node u⟩

/-- The point `(y, ζ)`, `ζ ∈ H^ℓ(Z_a, ℝ^ι)`, over a point with `a ≠ 0`. -/
def formCyl (y : YD D o hβ) (ha : (aD hβ x₀ y₀ y : ℂ) ≠ 0) (ζ : (finSc ℓ o.δ o.δ_pos.le o.δ_mono ι (aD hβ x₀ y₀ y)) 0) :
    FormTot o hβ x₀ y₀ ℓ ι := ⟨(y, X0.cyl hβ (aD hβ x₀ y₀ y) ha ζ), rfl⟩

/-- **Over `(0, u)`**: `(ξ^x, ξ^y) ↦ (ρ_L(ũ^x), θ_L ξ^x)`. -/
theorem formX_node (u : ZD D o) (ξ : (gluedFormSc o ℓ ι) 0) : formX hβ x₀ y₀ hγ₀ A L (formNode hβ x₀ y₀ u ξ) =
    TrivOver.mk (rhoX hβ hγ₀ A x₀ L (resX u)) (thetaOp o hβ ℓ ι L 0 ξ.1) := by
  change TrivOver.mk _ (thetaOp o hβ ℓ ι L 0 (hatCo hβ (X0.node hβ ξ)).2.1) = _
  rw [hatCo_node]; rfl

/-- **Over `(0, u)`**: `ξ ↦ (θ_L ξ, 0)`. -/
theorem extX_node (u : ZD D o) (ξ : (endSc o ℓ ι) 0) : extX hβ x₀ y₀ L (TrivOver.mk (YD.node hβ u) ξ) =
    formNode hβ x₀ y₀ u (thetaOp o hβ ℓ ι L 0 ξ, 0) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change hatPlus hβ (aD hβ x₀ y₀ (YD.node hβ u), _) = X0.node hβ _
  rw [← aD_node, hatPlus_zero]; rfl

variable {x₀ y₀ hγ₀ A}

/-- On `𝒲_L` the length of the neck is greater than `2L + 8`. -/
lemma lt_glLength_of_mem {y : YD D o hβ} (hy : y ∈ kapDom hβ hγ₀ A x₀ y₀ L) (ha : (aD hβ x₀ y₀ y : ℂ) ≠ 0) :
    2 * L + 8 < glLength (aD hβ x₀ y₀ y) := by
  rcases y with u | z
  · exact absurd (congrArg Subtype.val (aD_node (hβ := hβ) (x₀ := x₀) (y₀ := y₀) u)).symm ha
  · change 2 * L + 8 < glLength (GluePar.coord x₀ y₀ (aBarY hβ (YD.glued hβ z)))
    rw [glLength_coord]
    exact hy.1

include hβ in
/-- `θ_L(s) β(s - R/2 - e) = θ_L(s)` for `0 ≤ e ≤ 2` and `R > 2L + 8`. -/
lemma theta_mul {R e : ℝ} (hR : 2 * L + 8 < R) (he : 0 ≤ e) (s : ℝ) : β (s - L) * β (s - R / 2 - e) = β (s - L) := by
  rcases le_total s (L + 1) with h | h
  · rw [hβ.one_of_le (s - R / 2 - e) (by linarith), mul_one]
  · rw [hβ.zero_of_ge (by linarith), zero_mul]

/-- **Over the points of `𝒲_L` with `a ≠ 0`**: `ζ ↦ θ_L ζ`, for `ζ = w|_{Z_a}`. -/
theorem formX_cyl {y : YD D o hβ} (hy : y ∈ kapDom hβ hγ₀ A x₀ y₀ L) (ha : (aD hβ x₀ y₀ y : ℂ) ≠ 0)
    (w : ι → H (ℓ + 0) (δ_nonneg o.δ o.δ_pos.le o.δ_mono 0)) :
    formX hβ x₀ y₀ hγ₀ A L (formCyl hβ x₀ y₀ y ha (finMk ℓ o.δ o.δ_pos.le o.δ_mono ι _ 0 w)) =
      TrivOver.mk (kapX hβ hγ₀ A x₀ y₀ L y) (endMk (thetaRep hβ L w)) := by
  change TrivOver.mk _ (thetaOp o hβ ℓ ι L 0 (hatCo hβ (X0.cyl hβ _ ha _)).2.1) = _
  rw [hatCo_cyl]
  refine congrArg (TrivOver.mk _) ((thetaOp_mk hβ L _).trans (congrArg endMk (funext fun i => ?_)))
  exact mulHL_mulHL _ _ _ (fun s => theta_mul hβ (lt_glLength_of_mem hβ hy ha) zero_le_two s) (w i)

/-- **Over the points of `𝒲_L` with `a ≠ 0`**: `ξ ↦ θ_L w|_{Z_a}`, for `ξ = w|_{ℝ⁺}`. -/
theorem extX_cyl {y : YD D o hβ} (hy : y ∈ kapDom hβ hγ₀ A x₀ y₀ L) (ha : (aD hβ x₀ y₀ y : ℂ) ≠ 0)
    (w : ι → H (ℓ + 0) (δ_nonneg o.δ o.δ_pos.le o.δ_mono 0)) :
    extX hβ x₀ y₀ L (TrivOver.mk y (endMk w)) =
      formCyl hβ x₀ y₀ y ha (finMk ℓ o.δ o.δ_pos.le o.δ_mono ι _ 0 (thetaRep hβ L w)) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change hatPlus hβ (aD hβ x₀ y₀ y, (thetaOp o hβ ℓ ι L 0 (endMk w), 0)) = X0.cyl hβ _ ha _
  have e : ((thetaOp o hβ ℓ ι L 0 (endMk w), 0) : (gluedFormSc o ℓ ι) 0) = pairMk 0 (thetaRep hβ L w) 0 :=
    Prod.ext (thetaOp_mk hβ L w) (funext fun i => (map_zero _).symm)
  rw [e, hatPlus_cyl hβ _ ha]
  refine congrArg _ (congrArg _ (funext fun i => ?_))
  change mulHL _ _ (mulHL _ _ (w i)) + mulHL _ _ (shH _ _ 0) = _
  rw [map_zero, map_zero]
  refine (add_zero (mulHL _ _ (mulHL _ _ (w i)))).trans (mulHL_mulHL _ _ _ (fun s => ?_) (w i))
  have h := theta_mul hβ (lt_glLength_of_mem hβ hy ha) le_rfl s
  rw [sub_zero] at h
  exact (mul_comm _ _).trans h

/-- **`formX ∘ extX = θ_L²`** over `𝒲_L`. -/
theorem formX_extX {y : YD D o hβ} (hy : y ∈ kapDom hβ hγ₀ A x₀ y₀ L) (ξ : (endSc o ℓ ι) 0) :
    formX hβ x₀ y₀ hγ₀ A L (extX hβ x₀ y₀ L (TrivOver.mk y ξ)) =
      TrivOver.mk (kapX hβ hγ₀ A x₀ y₀ L y) (thetaOp o hβ ℓ ι L 0 (thetaOp o hβ ℓ ι L 0 ξ)) := by
  by_cases ha : (aD hβ x₀ y₀ y : ℂ) = 0
  · have ha' : aD hβ x₀ y₀ y = zeroD := Subtype.ext ha
    refine congrArg (TrivOver.mk _) (congrArg _ ?_)
    change (hatCo hβ (hatPlus hβ (aD hβ x₀ y₀ y, (thetaOp o hβ ℓ ι L 0 ξ, 0)))).2.1 = _
    rw [ha', hatPlus_zero, hatCo_node]
  · obtain ⟨w, rfl⟩ := endMk_surjective ξ
    rw [extX_cyl hβ hy ha, formX_cyl hβ hy ha, thetaOp_mk, thetaOp_mk]

end Values

/-! ## 4. The strong bundle maps -/

section Maps

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) {ℓ : ℕ} {ι : Type} [Fintype ι]
  {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (A : AveragingCoordinate (orbitLoop hγ₀)) {L : ℝ}

/-- **`(y, ζ) ↦ (κ_L(y), θ_L ζ)` is a strong bundle map over `𝒲_L` which covers `κ_L`.** -/
theorem isStrongBundleMapOn_formX (hL : 26 ≤ L) : IsStrongBundleMapOn (formBun o hβ x₀ y₀ ℓ ι) (endBun o ℓ ι) (kapX hβ hγ₀ A x₀ y₀ L)
    (formX hβ x₀ y₀ hγ₀ A L) (kapDom hβ hγ₀ A x₀ y₀ L) := by
  refine isStrongBundleMapOn_to_pullback (trivB Metric.isOpen_ball zeroD (endSc o ℓ ι)) (isScSmoothMap_zeroD o)
    (isScSmoothOn_kapX hβ hγ₀ A x₀ y₀ hL) (fun _ _ => rfl) ?_
  have h1 := isStrongBundleMapOn_univ.2 (StrongBundle.isStrongBundleMap_pullbackProj' (X0bundle ℓ o.δ o.δ_pos.le o.δ_mono hβ ι)
    (isScSmoothMap_aD (o := o) hβ x₀ y₀))
  have h2 := (isStrongBundleMapOn_hatCo ℓ o.δ o.δ_pos.le o.δ_mono hβ ι).comp h1 (mapsTo_univ _ _)
  have h3 := (isStrongBundleMapOn_fam Metric.isOpen_ball zeroD (T := fun _ : ℂ => (thetaOp o hβ ℓ ι L).comp (GWMemoir.Neck.fstSc _ _))
    fun n => isScFam_const n _ _).comp h2 (mapsTo_univ _ _)
  have h4 := (isStrongBundleMapOn_base Metric.isOpen_ball zeroD Metric.isOpen_ball zeroD (endSc o ℓ ι) (r := fun _ : glDisc => zeroD)
    (ρ := fun _ => (0 : ℂ)) contDiffOn_const fun _ => rfl).comp h3 (mapsTo_univ _ _)
  exact (h4.mono (isOpen_kapDom hβ hγ₀ A x₀ y₀ hL) (subset_univ _)).congr (fun _ _ => rfl) fun _ _ => rfl

/-- **`(y, ξ) ↦ (y, θ_L ξ)` is a strong bundle map** `Y ◁ F → formBun` which covers the identity. -/
theorem isStrongBundleMapOn_extX : IsStrongBundleMapOn (pullTriv Metric.isOpen_ball zeroD (endSc o ℓ ι) (isScSmoothMap_aD (o := o) hβ x₀ y₀))
    (formBun o hβ x₀ y₀ ℓ ι) id (extX hβ x₀ y₀ L) univ := by
  refine isStrongBundleMapOn_to_pullback (l := id) (X0bundle ℓ o.δ o.δ_pos.le o.δ_mono hβ ι) (isScSmoothMap_aD hβ x₀ y₀) isScSmoothMap_id
    (fun _ _ => rfl) ?_
  have h1 := isStrongBundleMapOn_univ.2 (StrongBundle.isStrongBundleMap_pullbackProj' (trivB Metric.isOpen_ball zeroD (endSc o ℓ ι))
    (isScSmoothMap_aD (o := o) hβ x₀ y₀))
  have h2 := (isStrongBundleMapOn_fam Metric.isOpen_ball zeroD (T := fun _ : ℂ => (GWMemoir.Neck.inlSc (endSc o ℓ ι)
    (vecSc ι (scHalfNegOff ℓ o.δ o.δ_pos.le o.δ_mono))).comp (thetaOp o hβ ℓ ι L)) fun n => isScFam_const n _ _).comp h1 (mapsTo_univ _ _)
  refine ((isStrongBundleMapOn_hatPlus ℓ o.δ o.δ_pos.le o.δ_mono hβ ι).comp h2 (mapsTo_univ _ _)).congr (fun _ _ => rfl) fun z _ => ?_
  exact congrArg (hatPlus hβ) (Prod.ext (show z.1.2.1 = _ from z.2) rfl)

/-- The section `y ↦ θ_L · s(κ_L(y))` over `Y`, for a section `s` over `EndX`. -/
def pullSec (L : ℝ) (s : EndX D o → TrivOver (endSc o ℓ ι) (fun _ : EndX D o => zeroD)) (y : YD D o hβ) : FormTot o hβ x₀ y₀ ℓ ι :=
  extX hβ x₀ y₀ L (TrivOver.mk y (s (kapX hβ hγ₀ A x₀ y₀ L y)).1.2.2)

/-- **The sc⁺-sections over `EndX` give sc⁺-sections over `𝒲_L`.** -/
theorem isScPlusSectionOn_pull (hL : 26 ≤ L) {s : EndX D o → TrivOver (endSc o ℓ ι) (fun _ : EndX D o => zeroD)} {O : Set (EndX D o)}
    (hs : (endBun o ℓ ι).IsScPlusSectionOn s O) :
    (formBun o hβ x₀ y₀ ℓ ι).IsScPlusSectionOn (pullSec hβ x₀ y₀ hγ₀ A L s) (kapDom hβ hγ₀ A x₀ y₀ L ∩ kapX hβ hγ₀ A x₀ y₀ L ⁻¹' O) := by
  obtain ⟨-, G, hGs, hG⟩ := hs
  have hκ := isScSmoothOn_kapX hβ hγ₀ A x₀ y₀ hL
  have hW : IsOpen (kapDom hβ hγ₀ A x₀ y₀ L ∩ kapX hβ hγ₀ A x₀ y₀ L ⁻¹' O) :=
    hκ.continuousOn.isOpen_inter_preimage (isOpen_kapDom hβ hγ₀ A x₀ y₀ hL) hG.isOpen
  have h1 := hG.comp (hκ.mono hW inter_subset_left) fun y hy => hy.2
  obtain ⟨Φ, hΦ, hΦs⟩ := (isStrongBundleMapOn_univ.2 (StrongBundle.isStrongBundleMap_pullbackProj'
    (trivB Metric.isOpen_ball zeroD (endSc o ℓ ι)) (isScSmoothMap_zeroD (D := D) o))).exists_one
  have h2 := hΦs.comp h1 fun _ _ => mem_univ _
  have ha := (isScSmoothMap_aD (o := o) hβ x₀ y₀).mono hW (subset_univ _)
  obtain ⟨G', hG', hG's⟩ := exists_one_base Metric.isOpen_ball zeroD h2 ha
  let B := trivB Metric.isOpen_ball zeroD (endSc o ℓ ι)
  let G₂ : YD D o hβ → (B.pullback (isScSmoothMap_aD (o := o) hβ x₀ y₀)).One := fun y =>
    (B.pullback (isScSmoothMap_aD (o := o) hβ x₀ y₀)).oneMk ⟨(y, B.oneVal (G' y)), congrArg Prod.fst (hG' y)⟩
      ((B.mem_oneSet_pullback_iff _ _).2 (B.oneVal_mem _))
  have h3 : (yPolyfold D o hβ).IsScSmoothOn (B.pullback (isScSmoothMap_aD (o := o) hβ x₀ y₀)).toMPolyfold1 G₂ _ :=
    B.isScSmoothOn_to_pullback_one _ ((isScSmoothMap_id (P := yPolyfold D o hβ)).mono hW (subset_univ _))
      (hG's.congr fun y _ => B.oneVal_injective rfl)
  obtain ⟨Ψ, hΨ, hΨs⟩ := (isStrongBundleMapOn_extX (o := o) (L := L) (ℓ := ℓ) (ι := ι) hβ x₀ y₀).exists_one
  refine ⟨fun _ _ => rfl, Ψ ∘ G₂, fun y hy => ?_, hΨs.comp h3 fun _ _ => mem_univ _⟩
  refine (hΨ (G₂ y) (mem_univ _)).trans (congrArg (extX hβ x₀ y₀ L) (Subtype.ext (Prod.ext rfl ?_)))
  refine (hG' y).trans (Prod.ext rfl ?_)
  exact (congrArg (fun z : TrivTot glDisc (endSc o ℓ ι) => z.2) (hΦ (G (kapX hβ hγ₀ A x₀ y₀ L y)) (mem_univ _))).trans
    (congrArg (fun z : TrivOver (endSc o ℓ ι) (fun _ : EndX D o => zeroD) => z.1.2.2) (hGs _ hy.2))

end Maps

end SFT
