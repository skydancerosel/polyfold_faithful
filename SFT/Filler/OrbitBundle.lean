import SFT.Filler.OrbitFilledChart
import SFT.Filler.SplitBundleChart
import SFT.Orbit.GluedBundle

/-!
# The strong bundle over the space of maps near a broken periodic orbit, and the Cauchy–Riemann section

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), 3.7.1 (the strong bundle `E^{3,2,δ} → Y` as a fibre product), 2.3.3, formula (3.53).

* **`EBun`**: the strong bundle `𝓔 = ā^* X₀^{2,δ}(ℝ × ℝⁿ)` over `Y = Y_{D,φ}(ℝ × ℝⁿ, γ̄)`, for the coordinate `ā : Y → {|a| < 1/4}` of two decorations.
  The fibre over a point with `a ≠ 0` is `H²(Z_a, ℝ × ℝⁿ)`, the fibre over a broken curve is `H^{2,δ₀}(D, ℝ × ℝⁿ)` (`nodeFibE`, `cylFibE`).
* **`exists_isCR`**: for every `y ∈ Y` the Cauchy–Riemann operator of the curve of `y` is represented by exactly one `ξ` with `π̂_a ξ = ξ`; `crY` is this `ξ`, and
  **`isScSmoothMap_crY`**: `crY : Y → H^{2,δ}(D, ℝ × ℝⁿ)` is sc-smooth.
* **`dbarY`**, **`isScSmoothSection_dbarY`**: the section `∂̄(y) = ⊕̂_a(crY(y))` of `𝓔` is sc-smooth on all of `Y`.  `IsCR.dbarY_glued`, `IsCR.dbarY_node`: its values are the
  expressions `½(∂_s w + 𝐉(w̄) ∂_t w)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck SFT.Fredholm

noncomputable section

namespace SFT.Filler

open PointedDisk DiskPair

/-! ## 1. Maps into trivial bundles -/

section Triv

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {B₀ : Set W} (hB : IsOpen B₀) (b₀ : B₀)
  {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {S : Set X}

/-- Maps to the open set `B₀ ⊂ W` are sc-smooth if they are so as maps to `W`. -/
theorem isScSmoothOn_openBase {f : X → B₀} (h : P.IsScSmoothOn (scPolyfold (ScBanach.const W)) (fun x => (f x : W)) S) :
    P.IsScSmoothOn (openBase hB b₀) f S := by
  refine IsScSmoothOn.of_exists_charts h.isOpen
    (continuousOn_iff_continuous_domRestrict.2 (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 h.continuousOn) _)) fun x hx => ?_
  obtain ⟨φ, hφ, hxφ⟩ := P.exists_isChart_mem_source x
  have hS := h.isOpen.inter φ.isOpen_source
  have h1 := h.smooth φ (scChart (ScBanach.const W)) hφ (isChart_scChart _) _ hS subset_rfl fun _ _ => mem_univ _
  exact ⟨φ, (trivChart hB b₀ (ScBanach.const W)).φ, S ∩ φ.source, hφ, (trivChart hB b₀ (ScBanach.const W)).isChart, hS, ⟨hx, hxφ⟩, subset_rfl,
    fun _ _ => mem_univ _, fun z _ => (f (φ.symm z)).2, h1.comp_isScSmooth⟩

/-- Maps to the trivial bundle `B₀ × F` are sc-smooth if their components are so. -/
theorem isScSmoothOn_trivTot {F : ScBanach} {f : X → TrivTot B₀ F} (h1 : P.IsScSmoothOn (scPolyfold (ScBanach.const W)) (fun x => ((f x).1 : W)) S)
    (h2 : P.IsScSmoothOn (scPolyfold F) (fun x => (f x).2) S) : P.IsScSmoothOn (trivB hB b₀ F).toMPolyfold0 f S := by
  have h := isScSmoothOn_sc_pair h1 h2
  have hc : ContinuousOn f S := (isScSmoothOn_openBase hB b₀ (f := fun x => (f x).1) h1).continuousOn.prodMk h2.continuousOn
  refine IsScSmoothOn.of_exists_charts h.isOpen hc fun x hx => ?_
  obtain ⟨φ, hφ, hxφ⟩ := P.exists_isChart_mem_source x
  have hS := h.isOpen.inter φ.isOpen_source
  have h3 := h.smooth φ (scChart ((ScBanach.const W).prod F)) hφ (isChart_scChart _) _ hS subset_rfl fun _ _ => mem_univ _
  exact ⟨φ, (trivChart hB b₀ F).toMChart (trivB hB b₀ F).continuous, S ∩ φ.source, hφ, (trivB hB b₀ F).isChart_toMChart (trivChart_mem hB b₀ F), hS,
    ⟨hx, hxφ⟩, subset_rfl, fun _ _ => mem_univ _, fun z _ => ⟨(((f (φ.symm z)).1 : W), (f (φ.symm z)).2), ⟨(f (φ.symm z)).1.2, mem_univ _⟩, rfl⟩, h3.comp_isScSmooth⟩

end Triv

/-! ## 2. The bundle -/

section Bundle

variable {n : ℕ} {D : DiskPair} {o : WOrbitRN n} {β : ℝ → ℝ} (hβ : IsCutoff β) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

/-- **`ā : Y → {|a| < 1/4}`** in the coordinate of the decorations `(x₀, y₀)`. -/
def aD (y : YD D o hβ) : glDisc := GluePar.chart x₀ y₀ (aBarY hβ y)

@[simp] lemma coe_aD (y : YD D o hβ) : (aD hβ x₀ y₀ y : ℂ) = GluePar.coord x₀ y₀ (aBarY hβ y) := rfl

/-- `ā` is sc-smooth (Proposition 3.25). -/
theorem isScSmoothMap_aD : (yPolyfold D o hβ).IsScSmoothMap discPolyfold (aD hβ x₀ y₀) :=
  isScSmoothOn_openBase Metric.isOpen_ball zeroD (isScSmoothMap_coord_aBarY hβ x₀ y₀)

/-- The strong bundle `X₀^{2,δ}(ℝ × ℝⁿ)` for the weights of the orbit. -/
abbrev XBun (o : WOrbitRN n) : StrongBundle discPolyfold (X0proj 2 o.δ o.δ_pos.le o.δ_mono hβ (Option (Fin n))) :=
  X0bundle 2 o.δ o.δ_pos.le o.δ_mono hβ (Option (Fin n))

/-- The total space of `𝓔 = ā^* X₀^{2,δ}(ℝ × ℝⁿ)`. -/
abbrev ETot (o : WOrbitRN n) : Type := pullbackSpace (X0proj 2 o.δ o.δ_pos.le o.δ_mono hβ (Option (Fin n))) (aD (o := o) hβ x₀ y₀)

instance : TopologicalSpace.MetrizableSpace (ETot hβ x₀ y₀ o) := inferInstance

instance : ParacompactSpace (ETot hβ x₀ y₀ o) := paracompactSpace_of_metrizableSpace _

/-- The projection `𝓔 → Y`. -/
abbrev Eproj (o : WOrbitRN n) : ETot hβ x₀ y₀ o → YD D o hβ := pullbackProj _ _

/-- **The strong bundle `𝓔 → Y`** (Notes II, 3.7.1). -/
def EBun (o : WOrbitRN n) : StrongBundle (yPolyfold D o hβ) (Eproj hβ x₀ y₀ o) := (XBun hβ o).pullback (isScSmoothMap_aD hβ x₀ y₀)

variable {hβ x₀ y₀}

/-- The point `(y, ⊕̂_a ξ)` of `𝓔`, `a = ā(y)`. -/
def ptE (y : YD D o hβ) (ξ : (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) 0) : ETot hβ x₀ y₀ o :=
  ⟨(y, hatPlus hβ (aD hβ x₀ y₀ y, ξ)), rfl⟩

/-- The representative `π̂_a(𝑓̂(e))` of a point of `𝓔`. -/
def repE (e : ETot hβ x₀ y₀ o) : (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) 0 :=
  rhoOp 2 o.δ o.δ_pos.le o.δ_mono hβ (aD hβ x₀ y₀ (Eproj hβ x₀ y₀ o e)) 0 (hatCo hβ e.1.2).2

end Bundle

/-! ## 3. `⊕̂` and `π̂_a` -/

section Hat

variable {ι : Type} [Fintype ι] {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)

lemma disc_lt_half (a : glDisc) : ‖(a : ℂ)‖ < 1 / 2 := lt_trans (mem_ball_zero_iff.1 a.2) (by norm_num)

/-- `⊕̂_a` in the two notations. -/
lemma finPlus_eq_glueZ (a : ℂ) (m : ℕ) (ξ : (pairSc ℓ δ h0 hmono (Option ι)) m) :
    finPlus ℓ δ h0 hmono hβ (Option ι) a m ξ = SFT.Orbit.glueZ ℓ δ h0 hmono hβ (glLength a) (glTwist a) m ξ := by
  conv_lhs => rw [← SFT.Orbit.pairMk_rep ξ]
  rw [finPlus_mk]
  exact funext fun i => (SFT.Orbit.glueZ_apply hβ _ _ ξ i).symm

/-- For `a ≠ 0`, `⊕̂(a, ξ)` is the point `⊕̂_a ξ` of `H^ℓ(Z_a)`. -/
lemma hatPlus_ne (a : glDisc) (ha : (a : ℂ) ≠ 0) (ξ : (pairSc ℓ δ h0 hmono (Option ι)) 0) :
    hatPlus hβ (a, ξ) = X0.cyl hβ a ha (SFT.Orbit.glueZ ℓ δ h0 hmono hβ (glLength a) (glTwist a) 0 ξ) := by
  rw [← finPlus_eq_glueZ]
  exact congrArg (FamSplit.pt _ a) (gPlus_ne hβ ha 0 _)

/-- **`⊕̂_a ∘ π̂_a = ⊕̂_a`**, `a = 0` included. -/
theorem hatPlus_rhoOp (a : glDisc) (ξ : (pairSc ℓ δ h0 hmono (Option ι)) 0) : hatPlus hβ (a, rhoOp ℓ δ h0 hmono hβ a 0 ξ) = hatPlus hβ (a, ξ) := by
  by_cases ha : (a : ℂ) = 0
  · rw [ha, rhoOp_zero]
  · rw [hatPlus_ne hβ a ha, hatPlus_ne hβ a ha, glueZ_rhoOp hβ ha (disc_lt_half a)]

/-- **`⊕̂_a` is injective on the image of `π̂_a`.** -/
theorem hatPlus_injOn (a : glDisc) {ξ ξ' : (pairSc ℓ δ h0 hmono (Option ι)) 0} (h : rhoOp ℓ δ h0 hmono hβ a 0 ξ = ξ)
    (h' : rhoOp ℓ δ h0 hmono hβ a 0 ξ' = ξ') (e : hatPlus hβ (a, ξ) = hatPlus hβ (a, ξ')) : ξ = ξ' := by
  by_cases ha : (a : ℂ) = 0
  · obtain rfl : a = zeroD := Subtype.ext ha
    rw [hatPlus_zero, hatPlus_zero] at e
    exact X0.node_injective hβ e
  · rw [hatPlus_ne hβ a ha, hatPlus_ne hβ a ha] at e
    exact eq_of_glueZ_eq hβ ha (disc_lt_half a) 0 h h' (X0.cyl_injective hβ a ha e)

/-- **`π̂_a 𝑓̂_a ⊕̂_a = π̂_a`.** -/
theorem rhoOp_hatCo_hatPlus (a : glDisc) (ξ : (pairSc ℓ δ h0 hmono (Option ι)) 0) :
    rhoOp ℓ δ h0 hmono hβ a 0 (hatCo hβ (hatPlus hβ (a, ξ))).2 = rhoOp ℓ δ h0 hmono hβ a 0 ξ := by
  have h1 : hatCo hβ (hatPlus hβ (a, ξ)) = (a, (hatCo hβ (hatPlus hβ (a, ξ))).2) := by rw [hatCo_hatPlus]
  refine hatPlus_injOn hβ a (rhoOp_idem hβ (disc_lt_half a) 0 _) (rhoOp_idem hβ (disc_lt_half a) 0 _) ?_
  rw [hatPlus_rhoOp, hatPlus_rhoOp, ← h1, hatPlus_hatCo]

end Hat

/-! ## 4. Points of the bundle and strong bundle maps -/

section Maps

variable {n : ℕ} {D : DiskPair} {o : WOrbitRN n} {β : ℝ → ℝ} {hβ : IsCutoff β} {x₀ : D.X.Dec} {y₀ : D.Y.Dec}

lemma hatCo_fst (e : ETot hβ x₀ y₀ o) : (hatCo hβ e.1.2).1 = aD hβ x₀ y₀ (Eproj hβ x₀ y₀ o e) := by
  exact Eq.trans rfl e.2

@[simp] lemma Eproj_ptE (y : YD D o hβ) (ξ : (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) 0) :
    Eproj hβ x₀ y₀ o (ptE y ξ) = y := rfl

lemma ptE_repE (e : ETot hβ x₀ y₀ o) : ptE (Eproj hβ x₀ y₀ o e) (repE e) = e := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change hatPlus hβ (_, rhoOp _ _ _ _ hβ _ 0 _) = e.1.2
  rw [hatPlus_rhoOp, ← hatCo_fst]
  exact hatPlus_hatCo hβ _

lemma repE_ptE (y : YD D o hβ) (ξ : (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) 0) :
    repE (ptE (x₀ := x₀) (y₀ := y₀) y ξ) = rhoOp 2 o.δ o.δ_pos.le o.δ_mono hβ (aD hβ x₀ y₀ y) 0 ξ := rhoOp_hatCo_hatPlus hβ _ ξ

/-- `(y, ξ) ↦ (y, ⊕̂_a ξ)` is a strong bundle map from the trivial strong bundle. -/
theorem isStrongBundleMapOn_ptE [ParacompactSpace (TrivOver (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) (aD (o := o) hβ x₀ y₀))] :
    IsStrongBundleMapOn (pullTriv Metric.isOpen_ball zeroD (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) (isScSmoothMap_aD hβ x₀ y₀))
      (EBun hβ x₀ y₀ o) id (fun z => ptE z.1.1 z.1.2.2) univ := by
  refine isStrongBundleMapOn_to_pullback (l := id) (XBun hβ o) (isScSmoothMap_aD hβ x₀ y₀) isScSmoothMap_id (fun _ _ => rfl) ?_
  refine ((isStrongBundleMapOn_hatPlus _ _ _ _ hβ _).comp (isStrongBundleMapOn_univ.2
    (StrongBundle.isStrongBundleMap_pullbackProj' (discTriv 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) (isScSmoothMap_aD hβ x₀ y₀)))
    (mapsTo_univ _ _)).congr (fun _ _ => rfl) fun z _ => ?_
  change hatPlus hβ z.1.2 = hatPlus hβ (aD hβ x₀ y₀ z.1.1, z.1.2.2)
  exact congrArg _ (Prod.ext (show z.1.2.1 = _ from z.2) rfl)

/-- `e ↦ (ā(y), repE(e))` is a strong bundle map to the trivial strong bundle. -/
theorem isStrongBundleMapOn_repE :
    IsStrongBundleMapOn (EBun hβ x₀ y₀ o) (discTriv 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) (aD hβ x₀ y₀)
      (fun e => ((aD hβ x₀ y₀ (Eproj hβ x₀ y₀ o e), repE e) : TrivTot glDisc _)) univ := by
  have h1 := isStrongBundleMapOn_fam Metric.isOpen_ball zeroD (T := rhoOp 2 o.δ o.δ_pos.le o.δ_mono (ι := Option (Fin n)) hβ) fun m =>
    (isScFam_rhoOp 2 o.δ o.δ_pos.le o.δ_mono hβ m).mono (Metric.ball_subset_ball (by norm_num))
  refine ((h1.comp (isStrongBundleMapOn_hatCo _ _ _ _ hβ _) (mapsTo_univ _ _)).comp (isStrongBundleMapOn_univ.2
    (StrongBundle.isStrongBundleMap_pullbackProj' (XBun hβ o) (isScSmoothMap_aD hβ x₀ y₀))) (mapsTo_univ _ _)).congr (fun _ _ => rfl) fun e _ => ?_
  exact Prod.ext (hatCo_fst e) (congrArg (fun a : glDisc => rhoOp 2 o.δ o.δ_pos.le o.δ_mono hβ a 0 (hatCo hβ e.1.2).2) (hatCo_fst e))

/-- The fibres of `X₀` over equal parameters. -/
def castFib {a b : glDisc} (h : a = b) : (X0proj 2 o.δ o.δ_pos.le o.δ_mono hβ (Option (Fin n)) ⁻¹' {a}) ≃ₗ[ℝ]
    (X0proj 2 o.δ o.δ_pos.le o.δ_mono hβ (Option (Fin n)) ⁻¹' {b}) := h ▸ LinearEquiv.refl ℝ _

lemma coe_castFib {a b : glDisc} (h : a = b) (v : X0proj 2 o.δ o.δ_pos.le o.δ_mono hβ (Option (Fin n)) ⁻¹' {a}) : (castFib h v).1 = v.1 := by
  subst h; rfl

lemma aD_node (u : ZD D o) : zeroD = aD hβ x₀ y₀ (YD.node hβ u) := by
  refine Subtype.ext (norm_eq_zero.1 ?_).symm
  rw [coe_aD, GluePar.norm_coord]
  exact GluePar.abs_mk _ _

variable (hβ x₀ y₀) in
/-- **The fibre over a broken curve** is `H^{2,δ₀}(D, ℝ × ℝⁿ)`. -/
def nodeFibE (u : ZD D o) : (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) 0 ≃ₗ[ℝ] (Eproj hβ x₀ y₀ o ⁻¹' {YD.node hβ u}) :=
  ((X0.nodeFib hβ).trans (castFib (aD_node u))).trans (pullbackFiberCLE (YD.node hβ u)).symm.toLinearEquiv

variable (hβ x₀ y₀) in
/-- **The fibre over a point with `a ≠ 0`** is `H²(Z_a, ℝ × ℝⁿ)`. -/
def cylFibE (y : YD D o hβ) (ha : (aD hβ x₀ y₀ y : ℂ) ≠ 0) :
    (finSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n)) (aD hβ x₀ y₀ y)) 0 ≃ₗ[ℝ] (Eproj hβ x₀ y₀ o ⁻¹' {y}) :=
  (X0.cylFib hβ (aD hβ x₀ y₀ y) ha).trans (pullbackFiberCLE y).symm.toLinearEquiv

/-- In the fibre over a broken curve the point `(y, ⊕̂_0 ξ)` is `ξ`. -/
theorem nodeFibE_apply (u : ZD D o) (ξ : (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) 0) :
    (nodeFibE hβ x₀ y₀ u ξ : ETot hβ x₀ y₀ o) = ptE (YD.node hβ u) ξ := by
  refine Subtype.ext (Prod.ext rfl ?_)
  refine (coe_castFib (aD_node u) _).trans ?_
  change X0.node hβ ξ = hatPlus hβ (aD hβ x₀ y₀ (YD.node hβ u), ξ)
  rw [← aD_node, hatPlus_zero]

/-- In the fibre over a point with `a ≠ 0` the point `(y, ⊕̂_a ξ)` is `⊕̂_a ξ ∈ H²(Z_a)`. -/
theorem cylFibE_apply (y : YD D o hβ) (ha : (aD hβ x₀ y₀ y : ℂ) ≠ 0) (ξ : (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) 0) :
    (cylFibE hβ x₀ y₀ y ha (SFT.Orbit.glueZ 2 o.δ o.δ_pos.le o.δ_mono hβ (glLength (aD hβ x₀ y₀ y)) (glTwist (aD hβ x₀ y₀ y)) 0 ξ) :
      ETot hβ x₀ y₀ o) = ptE y ξ := Subtype.ext (Prod.ext rfl (hatPlus_ne hβ _ ha ξ).symm)

end Maps

/-! ## 5. The section -/

section Section

variable {n : ℕ} {D : DiskPair} {o : WOrbitRN n} {β : ℝ → ℝ} (hβ : IsCutoff β) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)
  (A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n))

open Classical in
/-- **The principal part of `∂̄`**: the `ξ` with `IsCR A y ξ`, if there is one. -/
def crY (y : YD D o hβ) : (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) 0 := if h : ∃ ξ, IsCR hβ x₀ y₀ A y ξ then h.choose else 0

variable {hβ x₀ y₀ A}

lemma IsCR.crY_eq {y : YD D o hβ} {ξ : (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) 0} (h : IsCR hβ x₀ y₀ A y ξ) :
    crY hβ x₀ y₀ A y = ξ := by
  have h1 : ∃ ξ, IsCR hβ x₀ y₀ A y ξ := ⟨ξ, h⟩
  rw [crY, dif_pos h1]
  exact h1.choose_spec.unique hβ x₀ y₀ h

variable (hβ x₀ y₀ A) in
/-- **The Cauchy–Riemann section** `∂̄(y) = (y, ⊕̂_a(crY(y)))` of `𝓔`. -/
def dbarY (y : YD D o hβ) : ETot hβ x₀ y₀ o := ptE y (crY hβ x₀ y₀ A y)

lemma isSection_dbarY : IsSection (Eproj hβ x₀ y₀ o) (dbarY hβ x₀ y₀ A) := fun _ => rfl

/-- **The values of `∂̄` for `r > 0`**: `∂̄(y) ∈ H²(Z_a, ℝ × ℝⁿ)` is `½(∂_s w + 𝐉(w̄) ∂_t w)`, `w = readY y` the curve of `y`. -/
theorem IsCR.dbarY_glued {y : YD D o hβ} {ξ : (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) 0} (h : IsCR hβ x₀ y₀ A y ξ)
    (hr : 0 < (rBarY hβ y : ℝ)) (ha : (aD hβ x₀ y₀ y : ℂ) ≠ 0) : ∃ ζ : (finSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n)) (aD hβ x₀ y₀ y)) 0,
      dbarY hβ x₀ y₀ A y = cylFibE hβ x₀ y₀ y ha ζ ∧ ∀ᵐ z ∂cyl, z.1 ∈ Ioo 0 (glLength (aD hβ x₀ y₀ y)) → DifferentiableAt ℝ (readY hβ x₀ y₀ y) z ∧
        (SFT.Orbit.modZ 2 o.δ o.δ_pos.le o.δ_mono (glLength (aD hβ x₀ y₀ y))).vfn ζ z = SFT.Orbit.dbarAt A (readY hβ x₀ y₀ y) z :=
  ⟨_, by rw [dbarY, h.crY_eq]; exact (cylFibE_apply y ha ξ).symm, h.glued hr⟩

/-- **The values of `∂̄` at a broken curve** `u`: the pair of the `½(∂_s w + 𝐉(w̄) ∂_t w)` for the two maps of `u`. -/
theorem IsCR.dbarY_node {u : ZD D o} {ξ : (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) 0} (h : IsCR hβ x₀ y₀ A (YD.node hβ u) ξ) :
    dbarY hβ x₀ y₀ A (YD.node hβ u) = nodeFibE hβ x₀ y₀ u ξ ∧
      (∀ᵐ z ∂cyl, z.1 ∈ Ioi (0 : ℝ) → DifferentiableAt ℝ (readP x₀ u.1.1) z ∧
        (SFT.Orbit.modP 2 o.δ o.δ_pos.le o.δ_mono).vfn (m := 0) ξ.1 z = SFT.Orbit.dbarAt A (readP x₀ u.1.1) z) ∧
      ∀ᵐ z ∂cyl, z.1 ∈ Iio (0 : ℝ) → DifferentiableAt ℝ (readN y₀ u.1.2.2) z ∧
        (SFT.Orbit.modN 2 o.δ o.δ_pos.le o.δ_mono).vfn (m := 0) ξ.2 z = SFT.Orbit.dbarAt A (readN y₀ u.1.2.2) z :=
  ⟨by rw [dbarY, h.crY_eq]; exact (nodeFibE_apply u ξ).symm, h.node u rfl⟩

/-- **`∂̄(y) = 0`** if and only if the curve of `y` is a solution. -/
theorem IsCR.dbarY_eq_zero_iff {y : YD D o hβ} {ξ : (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))) 0} (h : IsCR hβ x₀ y₀ A y ξ) :
    dbarY hβ x₀ y₀ A y = ptE y 0 ↔ IsCR hβ x₀ y₀ A y 0 := by
  constructor
  · intro e
    rw [dbarY, h.crY_eq] at e
    have h1 : ξ = 0 := hatPlus_injOn hβ (aD hβ x₀ y₀ y) h.rho (map_zero _) (congrArg (fun e : ETot hβ x₀ y₀ o => e.1.2) e)
    rwa [h1] at h
  · intro h'
    rw [dbarY, h'.crY_eq]

variable (hβ x₀ y₀ A) in
/-- `∂̄` is sc-smooth if its principal part is so. -/
theorem isScSmoothSection_dbarY_of (h : (yPolyfold D o hβ).IsScSmoothMap (scPolyfold (pairSc 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n)))) (crY hβ x₀ y₀ A)) :
    (EBun hβ x₀ y₀ o).IsScSmoothSection (dbarY hβ x₀ y₀ A) := by
  refine ⟨isSection_dbarY, ?_⟩
  have h1 : (yPolyfold D o hβ).IsScSmoothMap (discTriv 2 o.δ o.δ_pos.le o.δ_mono (Option (Fin n))).toMPolyfold0
      fun y => ((aD hβ x₀ y₀ y, crY hβ x₀ y₀ A y) : TrivTot glDisc _) :=
    isScSmoothOn_trivTot Metric.isOpen_ball zeroD (isScSmoothMap_coord_aBarY hβ x₀ y₀) h
  have h2 := IsScSmoothOn.comp (isStrongBundleMapOn_hatPlus _ _ _ _ hβ _).isScSmoothOn h1 fun _ _ => mem_univ _
  exact (XBun hβ o).isScSmoothOn_to_pullback_of_eqOn (isScSmoothMap_aD hβ x₀ y₀) isScSmoothMap_id h2 fun _ _ => rfl

end Section

/-! ## 6. The section near an orbit of a stable Hamiltonian structure -/

section Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n n' : ℕ}
  {H : StableHamiltonian E Q n'} {J : H.CompatibleJ} {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q}
  (c : OrbitChart E (γ.1 : S1 → Q) (Fin n)) (hi : Injective (c.Φ ∘ γ.1)) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)} (hA : ContDiff ℝ ∞ A)
  (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (hE : c.Extends J A) {β : ℝ → ℝ} (hβ : IsCutoff β) {D : DiskPair} (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

omit hA hP hγ hE in
lemma orbPt_zero (r : Ico (0 : ℝ) 1) (p : Par4) (h : (orbitSc n δ h0.le hmono) 0) :
    orbPt P c hi h0 hmono 0 hβ x₀ y₀ r p h = glueBar hβ (r, zdLift (hatLoop_mem (P := P) c hi h0 hmono) x₀ y₀ (p, h)) :=
  congrArg (fun q : Par4 => glueBar hβ (r, zdLift (hatLoop_mem (P := P) c hi h0 hmono) x₀ y₀ (q, h))) (zero_add p)

include hP hγ hE hA

/-- **Every point of `Y` has a principal part.** -/
theorem exists_isCR (y : YD D (orbitRN P c hi h0 hmono) hβ) : ∃ ξ, IsCR hβ x₀ y₀ A y ξ := by
  obtain ⟨⟨⟨r, u⟩, hq⟩, rfl⟩ := glueBar_surjective hβ y
  obtain ⟨⟨p, h⟩, rfl⟩ := zdLift_surjective (hatLoop_mem (P := P) c hi h0 hmono) x₀ y₀ u
  have h1 := (mem_vSet_zdLift_iff (hatLoop_mem (P := P) c hi h0 hmono) x₀ y₀ r p h).1 hq
  have h2 := isCR_crSec c hi h0 hmono hA 0 hP hγ hE hβ x₀ y₀ r p (by rw [← zero_add p] at h1; exact h1) h
  exact ⟨_, (congrArg (fun y => IsCR hβ x₀ y₀ A y _) (orbPt_zero (P := P) c hi h0 hmono hβ x₀ y₀ r p h)).mp h2⟩

/-- `crY` represents the Cauchy–Riemann operator of every point. -/
theorem isCR_crY (y : YD D (orbitRN P c hi h0 hmono) hβ) : IsCR hβ x₀ y₀ A y (crY hβ x₀ y₀ A y) := by
  obtain ⟨ξ, h⟩ := exists_isCR c hi h0 hmono hA hP hγ hE hβ x₀ y₀ y
  rw [h.crY_eq]; exact h

/-- **The principal part is sc-smooth on all of `Y`**, as a map to `H^{2,δ}(D, ℝ × ℝⁿ)`. -/
theorem isScSmoothMap_crY : (yPolyfold D (orbitRN P c hi h0 hmono) hβ).IsScSmoothMap (scPolyfold (pairSc 2 δ h0.le hmono (Option (Fin n))))
    (crY hβ x₀ y₀ A) := by
  refine (isScSmoothMap_yd_iff hβ).2 ?_
  set N := c.neck γ.2 hA (k_ne_zero P) P.T 0
  let X := rParSc (orbitRN P c hi h0 hmono)
  let O : Set (X 0) := {x | x.1 ∈ N.D}
  have hO : IsOpen O := N.isOpen_D.preimage continuous_fst
  have hd := (SFT.Orbit.isScDomain_of_isOpen hO : IsScDomain X O)
  let g : X 0 → (pairSc 2 δ h0.le hmono (Option (Fin n))) 0 := fun x => orbCR P c h0 hmono hA 0 hβ (x.1, unswapSc n δ h0.le hmono 0 x.2)
  have hg : IsScSmooth (E := X) (F := pairSc 2 δ h0.le hmono (Option (Fin n))) O g := by
    have f1 := (fstSc (ScBanach.const (ℝ × Par4)) (orbitSc n δ h0.le hmono)).isScSmooth hd
    have f2 := ((unswapSc n δ h0.le hmono).comp (sndSc (ScBanach.const (ℝ × Par4)) (orbitSc n δ h0.le hmono))).isScSmooth hd
    have f3 : IsScSmooth (E := X) (F := ScBanach.const ℂ) O fun x => N.a x.1 :=
      IsScSmooth.of_contDiffOn_finiteDimensional hd (N.smooth_a.comp contDiff_fst.contDiffOn fun x hx => hx)
    have f4 := SFT.Orbit.isScSmooth_crGlue_comp (ℓ := 2) le_rfl hβ (c.dataAt γ.2 hA P.k (contDiff_phX 0)) (c.dataAt γ.2 hA P.k (contDiff_phY P.k 0)) hd f3 f1 f2
      fun x hx => N.small _ hx
    exact isScSmooth_family_comp hd N.isOpen_D (fun m => N.isScFam_a (by norm_num) (isScFam_rhoOp 2 δ h0.le hmono hβ m)) f1 f4 fun x hx => hx
  refine isScSmoothOn_of_lift (hatLoop_mem (P := P) c hi h0 hmono) x₀ y₀ isOpen_vSet fun r p hp => ⟨O, g, ?_, isScSmoothOn_sc hO hg, fun r' p' _ h' => ?_⟩
  · have h1 := (mem_vSet_zdLift_iff (hatLoop_mem (P := P) c hi h0 hmono) x₀ y₀ r p.1 p.2).1 hp
    rw [← zero_add p.1] at h1; exact h1
  · have h2 := isCR_crSec c hi h0 hmono hA 0 hP hγ hE hβ x₀ y₀ r' p'.1 h' p'.2
    exact ((congrArg (fun y => IsCR hβ x₀ y₀ A y _) (orbPt_zero (P := P) c hi h0 hmono hβ x₀ y₀ r' p'.1 p'.2)).mp h2).crY_eq.symm

/-- **The Cauchy–Riemann section `∂̄` of `𝓔` is sc-smooth on all of `Y`.** -/
theorem isScSmoothSection_dbarY : (EBun hβ x₀ y₀ (orbitRN P c hi h0 hmono)).IsScSmoothSection (dbarY hβ x₀ y₀ A) :=
  isScSmoothSection_dbarY_of hβ x₀ y₀ A (isScSmoothMap_crY c hi h0 hmono hA hP hγ hE hβ x₀ y₀)

end Orbit

end SFT.Filler
