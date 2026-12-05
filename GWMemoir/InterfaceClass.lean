import GWMemoir.Thm110Hyps
import GWMemoir.GwIsoFormThm

/-!
# Bundle uniformizers on classes and point-finiteness (Memoir Theorem 1.10)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.10 (p. 8) and
§3.6 (the lifted families, pp. 91–98), §3.5 (the locally finite family), read through the book
(2021), Definition 17.7.3 and Theorem 19.5.3.

`memoir_theorem_1_10` (`GWMemoir.Bundle`) takes the bundle uniformizers on classes
(`HasBundleUniformizersOnClasses`, what `exists_bundleCoveringFamily` uses) together with
`PointFinite U`.  `GWMemoir.Thm110Hyps` shows that bundle uniformizers at every object
(`HasBundleUniformizers`) and `PointFinite U` leave no object on the category of stable maps with
at least three marked points.  This file adds:

* `not_pointFinite_hasBundleUniformizers_of_infinite_class`: on any groupoidal category with one
  infinite isomorphism class, `PointFinite U` and `HasBundleUniformizers Fb` do not hold together
  (for the polyfold construction of a basic construction, Theorem 19.5.3 (2));
* **`gwIsoLen_pointFinite_and_onClasses`**: the class form and `PointFinite` hold together on a
  local instance with non-trivial isotropy, the self-node family at `sphereNode` with `ℤ/2`
  (`GWMemoir.GwIsoFormThm`), with the bundle of the `(0,1)`-forms of class `(2, δ₀)`; there
  `memoir_theorem_1_10_gwIsoLen` is the conclusion of Theorem 1.10.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT BasicConstruction

/-! ## Bundle uniformizers at every object and an infinite class -/

section General

/-- **`PointFinite U` and bundle uniformizers at every object exclude infinite classes**: for the
polyfold construction of a basic construction `B` (Theorem 19.5.3 (2)), if some isomorphism class
of `C` is an infinite set of objects, then `PointFinite B.U` and `HasBundleUniformizers Fb` do
not hold together.  On the category of stable maps the class of a constant map is infinite
(`gw_class_infinite`). -/
theorem not_pointFinite_hasBundleUniformizers_of_infinite_class {C : GroupoidalCategory.{1}}
    {B : C.BasicConstruction} {hB : B.U.HasClassUniformizers}
    {hm : @TopologicalSpace.MetrizableSpace C.OrbitSpace (B.natTop hB)}
    {V : (B.toGCTOfMetrizable hB hm).VectorBundle}
    (Fb : V.StrongBundleUniformizerConstruction (toPolyfoldConstruction hm))
    {α : C.Obj} (hα : {β : C.Obj | C.π β = C.π α}.Infinite) :
    ¬ (PointFinite B.U ∧ HasBundleUniformizers Fb) := fun ⟨hPF, hF⟩ =>
  hα (pointFinite_objectsInImages_finite hPF (HasBundleUniformizers.objectsInImages hF) α)

end General

/-! ## A witness for the class form: the self-node family -/

section Witness

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "UC" => gwIsoLF_UC om S j hD hS hF hδ0 hδ hβ
local notation "HB" => gwIsoLF_UC_hasClassUniformizers om S j hD hS hF hδ0 hδ hβ
local notation "H313" => gwIsoLTC_theorem_3_13 om S j hD hS hF hδ0 hδ hβ
local notation "HCS" => gwIsoLRed_csClosed om S j hD hS hF hδ0 hδ hβ
local notation "HPF" => gwIsoLRed_pointFinite om S j hD hS hF hδ0 hδ hβ
local notation "TT" => gwIsoLRed_T om S j hD hS hF hδ0 hδ hβ
local notation "H322" => gwIsoLRed_theorem_3_22 om S j hD hS hF hδ0 hδ hβ (TT)
local notation "H16" => gwIsoLRed_theorem_1_6_sc om S j hD hS hF hδ0 hδ hβ (TT)
local notation "SZ" => gwPolyfoldConstruction (HB) (H313) (HCS) (HPF) (H322) (H16)

/-- **`PointFinite` and bundle uniformizers on classes hold together on the self-node family**
(isotropy `ℤ/2`, `GWMemoir.GwIsoFormThm`): for the bundle of the `(0,1)`-forms of class
`(2, δ₀)` (`gwIsoFT_data`, fibre `Π_a(X₀)` over `Ψ(a, v)`), the uniformizer construction is
point-finite and the strong bundle uniformizer `Ψ̄` meets every class.  For `E ≠ 0` the fibre is
not zero and the generator of `ℤ/2` moves a vector of it (`gwIsoFT_exists_ne`). -/
theorem gwIsoLen_pointFinite_and_onClasses :
    PointFinite (UC) ∧
      HasBundleUniformizersOnClasses (gwIsoBun_Fb (gwIsoBunL_surj om S j hD hS hF hδ0 hδ hβ)
        (gwIsoFT_data om J S j hD hS hF hδ0 hδ hβ) (SZ)
        (gwIsoBunL_mem om S j hD hS hF hδ0 hδ hβ)) :=
  ⟨HPF, gwIsoBunL_hasBundleUniformizersOnClasses om S j hD hS hF hδ0 hδ hβ _⟩

end Witness

end GWMemoir
