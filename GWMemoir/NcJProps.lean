import GWMemoir.NcJGenLin
import GWMemoir.NcJGenReg
import GWMemoir.NcMapProps

/-!
# Propositions 4.7, 4.8, 4.23 and 4.25 for the class `NcJData` at a smooth centre `u`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.8 (p. 104), 4.23 (p. 118) and 4.25 (p. 121), in memoir form (`GWMemoir.FilledSection`, with
`A = 0` and `H` the whole section space), for the section

  `f_u(η) = Γ(u + η, u)⁻¹ ∂̄_J(u + η)`

on `sphere3`, `Q = E` a finite-dimensional real inner-product space,
`J(w) = Φ(λ w) J₀ Φ(λ w)⁻¹` (`GWMemoir.NcJBase`), `ex = +`, at an arbitrary smooth centre `u`.

## Main results

* **`prop_4_7_uF`** (in `GWMemoir.NcJGenReg`), **`prop_4_23_uF`**, **`prop_4_25_uF`** (in
  `GWMemoir.NcJGenMap`), **`prop_4_8_uF`**: the four propositions for `uF`, from
  `H^{3,δ₀}_c(S², u*TQ)` to the fibre at `u`.
* `uFu`: the same map with the domain built with the atlas at `u` (`ncJ_secSc`); `uFu_rep`: it
  represents `f_u` in the representatives at `u`; **`prop_4_7_uFu`**, **`prop_4_23_uFu`**,
  **`prop_4_25_uFu`**, **`prop_4_8_uFu`**: the four propositions for `uFu`, and
  **`derivOpAt_uFu_isScFredholm`**: sc-Fredholm of index `dim E` at every smooth point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace NcJData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : NcJData E)



/-! ## 1. The four propositions for `uF` -/

section Props

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

/-- **Memoir Proposition 4.23, p. 118, at an arbitrary smooth centre `u`**, as printed (`A = 0`,
`H` the section space). -/
theorem prop_4_23_uF (hδ : 0 < δ 0) :
    Prop_4_23 univ (D.uF G δ h0 hmono hus) ⊥ ⊤ (D.isScSmooth_uF G δ h0 hmono hus) := by
  refine ⟨⟨fun x hx hs => (D.derivOpAt_uF_isScFredholm G δ h0 hmono hus hδ hx hs).1,
    fun x hx hs x' hx' hs' => ?_⟩, D.prop_4_23_2_uF G δ h0 hmono hus,
    D.prop_4_23_3_uF G δ h0 hmono hus hδ⟩
  rw [(D.derivOpAt_uF_isScFredholm G δ h0 hmono hus hδ hx hs).2.1,
    (D.derivOpAt_uF_isScFredholm G δ h0 hmono hus hδ hx' hs').2.1]

/-- **Memoir Proposition 4.8, p. 104, at an arbitrary smooth centre `u`**: `f_u` is sc-smooth
and, with the constant `s = f_u(0)` (which represents `∂̄_J u`, `uF_zero_rep`), the germ
`f_u − s` is conjugated near `0` to a basic germ. -/
theorem prop_4_8_uF (hδ : 0 < δ 0) :
    Prop_4_8 univ (D.uF G δ h0 hmono hus) :=
  ncMap_prop_4_8_of (D.isScSmooth_uF G δ h0 hmono hus)
    (D.prop_4_23_uF G δ h0 hmono hus hδ)
    (D.prop_4_25_uF G δ h0 hmono hus)

end Props

/-! ## 2. The domain built with the atlas at `u` -/

section Centre

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

lemma ncJ_mem_secSc (x : (ncJ_secSc u A δ h0 hmono) 0) :
    (show (blocks A δ h0 hmono) 0 from x.1) ∈ sectionSpace A δ h0 hmono := by
  rw [← ncJ_sectionSpace_eq u A δ h0 hmono]; exact x.2

/-- **The block representative of `f_u` on the sc-spaces at the centre `u`**:
`H^{3,δ₀}_c(S², u*TQ)` built with the atlas at `u`, to the fibre at `u` (`fibScU_eq`). -/
def uFu (x : (ncJ_secSc u A δ h0 hmono) 0) : (D.fibScU hus A δ h0 hmono) 0 :=
  ⟨D.uFL G δ h0 hmono hus 0 (show (blocks A δ h0 hmono) 0 from x.1),
    D.uFL_mem G δ h0 hmono hus (ncJ_mem_secSc δ h0 hmono x)⟩

/-- **`uFu` represents `f_u`**: if `v` represents a continuous section `η` along `u` (in the
representatives at `u`), then `uFu v` represents `f_u(η)`. -/
theorem uFu_rep {η : Section E sphere3} (hc : IsContSection u η)
    (x : (ncJ_secSc u A δ h0 hmono) 0) (hr : IsRep (A := ncJ_atlas u A) η x.1) :
    IsFormRep (A := ncJ_atlas u A) (D.Fu u η) (D.uFu G δ h0 hmono hus x).1 :=
  (ncJ_isFormRep_iff u A δ h0 hmono _ _).2 (D.isFormRep_uFL G δ h0 hmono hus
    ((ncJ_isContSection_iff u η).1 hc) ((ncJ_isRep_iff u A δ h0 hmono η _).1 hr))

/-- `uFu` is `uF` under the identification of the sc-spaces at `u` with those at `0`. -/
theorem uFu_heq : HEq (D.uFu G δ h0 hmono hus) (D.uF G δ h0 hmono hus) :=
  ncMap_heq_ofSubspace (E := blocks A δ h0 hmono) (F := fibreBlocks A δ h0 hmono)
    (ncJ_sectionSpace_eq u A δ h0 hmono) rfl _ _ _ _ _ _ fun _ _ _ => rfl

/-- **`f_u` is sc-smooth** on the sc-spaces at `u`. -/
theorem isScSmooth_uFu : IsScSmooth univ (D.uFu G δ h0 hmono hus) :=
  ncMap_isScSmooth_transport (ncJ_secSc_eq u A δ h0 hmono).symm rfl
    (D.uFu_heq G δ h0 hmono hus).symm (D.isScSmooth_uF G δ h0 hmono hus)

/-- **At every smooth point the linearization of `f_u` is sc-Fredholm of index `dim E`**, every
level
is Fredholm of index `dim E`, and it is regularizing (on the sc-spaces at `u`). -/
theorem derivOpAt_uFu_isScFredholm (hδ : 0 < δ 0) {x : (ncJ_secSc u A δ h0 hmono) 1}
    (hx : x ∈ (ncJ_secSc u A δ h0 hmono).lvlSet univ 1)
    (hs : x ∈ (ncJ_secSc u A δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (D.isScSmooth_uFu G δ h0 hmono hus) hx hs) ∧
      scIndex (derivOpAt (D.isScSmooth_uFu G δ h0 hmono hus) hx hs) = Module.finrank ℝ E ∧
      (∀ m, (derivOpAt (D.isScSmooth_uFu G δ h0 hmono hus) hx hs m).IsFredholm ∧
        fredholmIndex (derivOpAt (D.isScSmooth_uFu G δ h0 hmono hus) hx hs m) = Module.finrank ℝ
            E) ∧
      (derivOpAt (D.isScSmooth_uFu G δ h0 hmono hus) hx hs).IsRegularizing :=
  ncMap_transport_fredholm (ncJ_secSc_eq u A δ h0 hmono).symm rfl
    (D.uFu_heq G δ h0 hmono hus).symm (D.isScSmooth_uF G δ h0 hmono hus)
    (D.isScSmooth_uFu G δ h0 hmono hus) (Module.finrank ℝ E)
    (fun _ hx hs => D.derivOpAt_uF_isScFredholm G δ h0 hmono hus hδ hx hs) x hx hs

/-- **Memoir Proposition 4.7, p. 102, at the centre `u`**, on the sc-spaces at `u`. -/
theorem prop_4_7_uFu : Prop_4_7 univ (D.uFu G δ h0 hmono hus) :=
  (ncMap_transport (ncJ_secSc_eq u A δ h0 hmono).symm rfl
    (D.uFu_heq G δ h0 hmono hus).symm).1 (D.prop_4_7_uF G δ h0 hmono hus)

/-- **Memoir Proposition 4.25, p. 121, at the centre `u`**, on the sc-spaces at `u`. -/
theorem prop_4_25_uFu : Prop_4_25 univ (D.uFu G δ h0 hmono hus) ⊥ ⊤ :=
  (ncMap_transport (ncJ_secSc_eq u A δ h0 hmono).symm rfl
    (D.uFu_heq G δ h0 hmono hus).symm).2.1 (D.prop_4_25_uF G δ h0 hmono hus)

/-- **Memoir Proposition 4.23, p. 118, at the centre `u`**, on the sc-spaces at `u`. -/
theorem prop_4_23_uFu (hδ : 0 < δ 0) :
    Prop_4_23 univ (D.uFu G δ h0 hmono hus) ⊥ ⊤ (D.isScSmooth_uFu G δ h0 hmono hus) :=
  (ncMap_transport (ncJ_secSc_eq u A δ h0 hmono).symm rfl
    (D.uFu_heq G δ h0 hmono hus).symm).2.2.2 _ _ (D.prop_4_23_uF G δ h0 hmono hus hδ)

/-- **Memoir Proposition 4.8, p. 104, at the centre `u`**, on the sc-spaces at `u`. -/
theorem prop_4_8_uFu (hδ : 0 < δ 0) :
    Prop_4_8 univ (D.uFu G δ h0 hmono hus) :=
  (ncMap_transport (ncJ_secSc_eq u A δ h0 hmono).symm rfl
    (D.uFu_heq G δ h0 hmono hus).symm).2.2.1 (D.prop_4_8_uF G δ h0 hmono hus hδ)

end Centre

end NcJData

end GWMemoir
