import SFT.Filler.OrbitBundleChart

/-!
# Strong bundles pulled back from the bundle of the gluings

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), 3.7.1: the strong bundle over a space of maps is the fibre product with `X₀^{2,δ}` over the gluing parameters.

For an sc-smooth map `a : Z → {|a| < 1/4}` of an M-polyfold:

* **`GBun hβ a`**: the strong bundle `a^* X₀^{ℓ,δ}(ℝ × ℝⁿ)`; `ptG z ξ = (z, ⊕̂_{a(z)} ξ)`, `repG e = π̂_a 𝑓̂(e)`; `ptG_repG`, `repG_ptG`.
* **`isStrongBundleMapOn_ptG`**, **`isStrongBundleMapOn_repG`**: these are strong bundle maps from and to trivial strong bundles.

`EBun` of `OrbitBundle` is the case `Z = Y(ℝ × ℝⁿ)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT.Filler

variable {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {ι : Type} [Fintype ι] {β : ℝ → ℝ} (hβ : IsCutoff β)
  {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] [TopologicalSpace.MetrizableSpace Z] {PZ : MPolyfold Z} {a : Z → glDisc}

variable (ℓ δ h0 hmono ι a) in
/-- The total space of `a^* X₀^{ℓ,δ}(ℝ × ℝ^ι)`. -/
abbrev GTot : Type _ := pullbackSpace (X0proj ℓ δ h0 hmono hβ (Option ι)) a

variable (ℓ δ h0 hmono ι a) in
/-- The projection. -/
abbrev Gproj : GTot ℓ δ h0 hmono ι hβ a → Z := pullbackProj _ _

instance : TopologicalSpace.MetrizableSpace (GTot ℓ δ h0 hmono ι hβ a) := inferInstance

instance : ParacompactSpace (GTot ℓ δ h0 hmono ι hβ a) := paracompactSpace_of_metrizableSpace _

instance (G : ScBanach) : ParacompactSpace (TrivOver G a) := paracompactSpace_of_metrizableSpace _

variable (ℓ δ h0 hmono ι) in
/-- **The strong bundle `a^* X₀^{ℓ,δ}(ℝ × ℝ^ι)`.** -/
def GBun (ha : PZ.IsScSmoothMap discPolyfold a) : StrongBundle PZ (Gproj ℓ δ h0 hmono ι hβ a) := (X0bundle ℓ δ h0 hmono hβ (Option ι)).pullback ha

variable {hβ}

/-- The point `(z, ⊕̂_a ξ)`, `a = a(z)`. -/
def ptG (z : Z) (ξ : (pairSc ℓ δ h0 hmono (Option ι)) 0) : GTot ℓ δ h0 hmono ι hβ a := ⟨(z, hatPlus hβ (a z, ξ)), rfl⟩

/-- The representative `π̂_a(𝑓̂(e))`. -/
def repG (e : GTot ℓ δ h0 hmono ι hβ a) : (pairSc ℓ δ h0 hmono (Option ι)) 0 :=
  rhoOp ℓ δ h0 hmono hβ (a (Gproj ℓ δ h0 hmono ι hβ a e)) 0 (hatCo hβ e.1.2).2

lemma hatCo_fstG (e : GTot ℓ δ h0 hmono ι hβ a) : (hatCo hβ e.1.2).1 = a (Gproj ℓ δ h0 hmono ι hβ a e) := by exact Eq.trans rfl e.2

@[simp] lemma Gproj_ptG (z : Z) (ξ : (pairSc ℓ δ h0 hmono (Option ι)) 0) : Gproj ℓ δ h0 hmono ι hβ a (ptG z ξ) = z := rfl

lemma ptG_repG (e : GTot ℓ δ h0 hmono ι hβ a) : ptG (Gproj ℓ δ h0 hmono ι hβ a e) (repG e) = e := by
  refine Subtype.ext (Prod.ext rfl ?_)
  exact (hatPlus_rhoOp hβ _ _).trans ((congrArg (fun b : glDisc => hatPlus hβ (b, (hatCo hβ e.1.2).2)) (hatCo_fstG e).symm).trans (hatPlus_hatCo hβ _))

lemma repG_ptG (z : Z) (ξ : (pairSc ℓ δ h0 hmono (Option ι)) 0) : repG (ptG z ξ : GTot ℓ δ h0 hmono ι hβ a) = rhoOp ℓ δ h0 hmono hβ (a z) 0 ξ :=
  rhoOp_hatCo_hatPlus hβ _ ξ

lemma rhoOp_repG (e : GTot ℓ δ h0 hmono ι hβ a) : rhoOp ℓ δ h0 hmono hβ (a (Gproj ℓ δ h0 hmono ι hβ a e)) 0 (repG e) = repG e :=
  rhoOp_idem hβ (disc_lt_half _) 0 _

/-- The points of a fibre are the elements in the image of `π̂_a`. -/
lemma ptG_injOn {z : Z} {ξ ξ' : (pairSc ℓ δ h0 hmono (Option ι)) 0} (h : rhoOp ℓ δ h0 hmono hβ (a z) 0 ξ = ξ) (h' : rhoOp ℓ δ h0 hmono hβ (a z) 0 ξ' = ξ')
    (e : (ptG z ξ : GTot ℓ δ h0 hmono ι hβ a) = ptG z ξ') : ξ = ξ' := by
  rw [← h, ← h', ← repG_ptG, ← repG_ptG, e]

/-- **`(z, ξ) ↦ (z, ⊕̂_a ξ)`** is a strong bundle map from the trivial strong bundle. -/
theorem isStrongBundleMapOn_ptG (ha : PZ.IsScSmoothMap discPolyfold a) :
    IsStrongBundleMapOn (pullTriv Metric.isOpen_ball zeroD (pairSc ℓ δ h0 hmono (Option ι)) ha) (GBun ℓ δ h0 hmono ι hβ ha) id (fun z => ptG z.1.1 z.1.2.2) univ := by
  refine isStrongBundleMapOn_to_pullback (l := id) (X0bundle ℓ δ h0 hmono hβ (Option ι)) ha isScSmoothMap_id (fun _ _ => rfl) ?_
  refine ((isStrongBundleMapOn_hatPlus _ _ _ _ hβ _).comp (isStrongBundleMapOn_univ.2
    (StrongBundle.isStrongBundleMap_pullbackProj' (discTriv ℓ δ h0 hmono (Option ι)) ha)) (mapsTo_univ _ _)).congr (fun _ _ => rfl) fun z _ => ?_
  change hatPlus hβ z.1.2 = hatPlus hβ (a z.1.1, z.1.2.2)
  exact congrArg _ (Prod.ext (show z.1.2.1 = _ from z.2) rfl)

/-- **`e ↦ (a(z), repG(e))`** is a strong bundle map to the trivial strong bundle. -/
theorem isStrongBundleMapOn_repG (ha : PZ.IsScSmoothMap discPolyfold a) :
    IsStrongBundleMapOn (GBun ℓ δ h0 hmono ι hβ ha) (discTriv ℓ δ h0 hmono (Option ι)) a
      (fun e => ((a (Gproj ℓ δ h0 hmono ι hβ a e), repG e) : TrivTot glDisc _)) univ := by
  have h1 := isStrongBundleMapOn_fam Metric.isOpen_ball zeroD (T := rhoOp ℓ δ h0 hmono (ι := Option ι) hβ) fun m =>
    (isScFam_rhoOp ℓ δ h0 hmono hβ m).mono (Metric.ball_subset_ball (by norm_num))
  refine ((h1.comp (isStrongBundleMapOn_hatCo _ _ _ _ hβ _) (mapsTo_univ _ _)).comp (isStrongBundleMapOn_univ.2
    (StrongBundle.isStrongBundleMap_pullbackProj' (X0bundle ℓ δ h0 hmono hβ (Option ι)) ha)) (mapsTo_univ _ _)).congr (fun _ _ => rfl) fun e _ => ?_
  exact Prod.ext (hatCo_fstG e) (congrArg (fun a : glDisc => rhoOp ℓ δ h0 hmono hβ a 0 (hatCo hβ e.1.2).2) (hatCo_fstG e))

/-- **A section `z ↦ (z, ⊕̂_a ξ(z))` is sc-smooth** if `ξ` is so. -/
theorem isScSmoothOn_ptG (ha : PZ.IsScSmoothMap discPolyfold a) {ξ : Z → (pairSc ℓ δ h0 hmono (Option ι)) 0} {U : Set Z}
    (h0' : PZ.IsScSmoothOn (scPolyfold (ScBanach.const ℂ)) (fun z => (a z : ℂ)) U)
    (h : PZ.IsScSmoothOn (scPolyfold (pairSc ℓ δ h0 hmono (Option ι))) ξ U) :
    PZ.IsScSmoothOn (GBun ℓ δ h0 hmono ι hβ ha).toMPolyfold0 (fun z => ptG z (ξ z)) U := by
  have h1 : PZ.IsScSmoothOn (discTriv ℓ δ h0 hmono (Option ι)).toMPolyfold0 (fun z => ((a z, ξ z) : TrivTot glDisc _)) U :=
    isScSmoothOn_trivTot Metric.isOpen_ball zeroD h0' h
  have h2 := IsScSmoothOn.comp (isStrongBundleMapOn_hatPlus _ _ _ _ hβ _).isScSmoothOn h1 fun _ _ => mem_univ _
  exact (X0bundle ℓ δ h0 hmono hβ (Option ι)).isScSmoothOn_to_pullback_of_eqOn ha ((isScSmoothMap_id (P := PZ)).mono h.isOpen (subset_univ _)) h2 fun _ _ => rfl

end SFT.Filler
