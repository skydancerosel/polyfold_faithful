import GWMemoir.NcGenLin
import GWMemoir.NcGenReg
import GWMemoir.NcMapProps

/-!
# Propositions 4.7, 4.8, 4.23 and 4.25 at an arbitrary smooth centre `u`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.8 (p. 104), 4.23 (p. 118) and 4.25 (p. 121), in memoir form (`GWMemoir.FilledSection`, with
`A = 0` and `H` the whole section space), for the section

  `f_u(η) = Γ(u + η, u)⁻¹ ∂̄_J(u + η)`

on `sphere3`, `Q = ℝ⁴`, `J = jR4`, `ex = +`, at an arbitrary smooth centre `u`.  No condition is
put on `u₂`: the fibre at `u` is carried to the fibre at `0` by the frame `Φ_{u₂}`
(`GWMemoir.NcGenFibre`), the section is `Φ_{u₂} g` with `g` of the form of
`GWMemoir.NonconstSection` (`GWMemoir.NcGenMap`), its linearization is `Φ_{u₂}` after an operator
of the class of `GWMemoir.VarCoeffCRFredholm` (`GWMemoir.NcGenLin`), and the regularizing clause
reduces to the frozen operator at `0` (`GWMemoir.NcGenReg`).

## Main results

* **`memoir_proposition_4_7_ncGen`** (in `GWMemoir.NcGenReg`), **`memoir_proposition_4_23_ncGen`**,
  **`memoir_proposition_4_25_ncGen`** (in `GWMemoir.NcGenMap`), **`memoir_proposition_4_8_ncGen`**:
  the four propositions for `ncGen_F`, from `H^{3,δ₀}_c(S², u*TQ)` to the fibre at `u`.
* `ncGen_Fu`: the same map with the domain built with the atlas at `u` (`ncMap_secSc`);
  `ncGen_Fu_rep`: it represents `f_u` in the representatives at `u`; the four propositions for
  `ncGen_Fu` (`memoir_proposition_4_7_ncGenU`, ...), and
  `ncGen_Fu_derivOpAt_isScFredholm`: sc-Fredholm of index `4` at every smooth point.
* **`ncGen_witness`**: for `u(y) = y₀ e₂`, whose component `u₂` is not constant (so `u` is not in
  the hyperplane `y₂ = 0` of `GWMemoir.NcMapProps`), an atlas, gluing data and `δ_n = n + 1`, all
  four propositions hold.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The four propositions for `ncGen_F` -/

section Props

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section Euc4 sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ u)

/-- **Memoir Proposition 4.23, p. 118, at an arbitrary smooth centre `u`**, as printed (`A = 0`,
`H` the section space). -/
theorem memoir_proposition_4_23_ncGen (hδ : 0 < δ 0) :
    Prop_4_23 univ (ncGen_F G δ h0 hmono hus) ⊥ ⊤ (ncGen_isScSmooth G δ h0 hmono hus) := by
  refine ⟨⟨fun x hx hs => (ncGen_derivOpAt_isScFredholm G δ h0 hmono hus hδ hx hs).1,
    fun x hx hs x' hx' hs' => ?_⟩, ncGen_prop_4_23_2 G δ h0 hmono hus,
    ncGen_prop_4_23_3 G δ h0 hmono hus hδ⟩
  rw [(ncGen_derivOpAt_isScFredholm G δ h0 hmono hus hδ hx hs).2.1,
    (ncGen_derivOpAt_isScFredholm G δ h0 hmono hus hδ hx' hs').2.1]

/-- **Memoir Proposition 4.8, p. 104, at an arbitrary smooth centre `u`**: `f_u` is sc-smooth
and, with the constant `s = f_u(0)` (which represents `∂̄_J u`, `ncGen_F_zero_rep`), the germ
`f_u − s` is conjugated near `0` to a basic germ. -/
theorem memoir_proposition_4_8_ncGen (hδ : 0 < δ 0) :
    Prop_4_8 univ (ncGen_F G δ h0 hmono hus) :=
  ncMap_prop_4_8_of (ncGen_isScSmooth G δ h0 hmono hus)
    (memoir_proposition_4_23_ncGen G δ h0 hmono hus hδ)
    (memoir_proposition_4_25_ncGen G δ h0 hmono hus)

end Props

/-! ## 2. The domain built with the atlas at `u` -/

section Centre

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section Euc4 sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ u)

lemma ncGen_mem_secSc (x : (ncMap_secSc u A δ h0 hmono) 0) :
    (show (blocks A δ h0 hmono) 0 from x.1) ∈ sectionSpace A δ h0 hmono := by
  rw [← ncMap_sectionSpace_eq u A δ h0 hmono]; exact x.2

/-- **The block representative of `f_u` on the sc-spaces at the centre `u`**:
`H^{3,δ₀}_c(S², u*TQ)` built with the atlas at `u`, to the fibre at `u` (`ncGen_fibSc_eq`). -/
def ncGen_Fu (x : (ncMap_secSc u A δ h0 hmono) 0) : (ncGen_fibSc hus A δ h0 hmono) 0 :=
  ⟨ncGen_FL G δ h0 hmono hus 0 (show (blocks A δ h0 hmono) 0 from x.1),
    ncGen_FL_mem G δ h0 hmono hus (ncGen_mem_secSc δ h0 hmono x)⟩

/-- **`ncGen_Fu` represents `f_u`**: if `v` represents a continuous section `η` along `u` (in the
representatives at `u`), then `ncGen_Fu v` represents `f_u(η)`. -/
theorem ncGen_Fu_rep {η : Section Euc4 sphere3} (hc : IsContSection u η)
    (x : (ncMap_secSc u A δ h0 hmono) 0) (hr : IsRep (A := ncMap_atlas u A) η x.1) :
    IsFormRep (A := ncMap_atlas u A) (ncMapF u η) (ncGen_Fu G δ h0 hmono hus x).1 :=
  (ncMap_isFormRep_iff u A δ h0 hmono _ _).2 (ncGen_isFormRep_FL G δ h0 hmono hus
    ((ncMap_isContSection_iff u η).1 hc) ((ncMap_isRep_iff u A δ h0 hmono η _).1 hr))

/-- `ncGen_Fu` is `ncGen_F` under the identification of the sc-spaces at `u` with those at `0`. -/
theorem ncGen_heq : HEq (ncGen_Fu G δ h0 hmono hus) (ncGen_F G δ h0 hmono hus) :=
  ncMap_heq_ofSubspace (E := blocks A δ h0 hmono) (F := fibreBlocks A δ h0 hmono)
    (ncMap_sectionSpace_eq u A δ h0 hmono) rfl _ _ _ _ _ _ fun _ _ _ => rfl

/-- **`f_u` is sc-smooth** on the sc-spaces at `u`. -/
theorem ncGen_Fu_isScSmooth : IsScSmooth univ (ncGen_Fu G δ h0 hmono hus) :=
  ncMap_isScSmooth_transport (ncMap_secSc_eq u A δ h0 hmono).symm rfl
    (ncGen_heq G δ h0 hmono hus).symm (ncGen_isScSmooth G δ h0 hmono hus)

/-- **At every smooth point the linearization of `f_u` is sc-Fredholm of index `4`**, every level
is Fredholm of index `4`, and it is regularizing (on the sc-spaces at `u`). -/
theorem ncGen_Fu_derivOpAt_isScFredholm (hδ : 0 < δ 0) {x : (ncMap_secSc u A δ h0 hmono) 1}
    (hx : x ∈ (ncMap_secSc u A δ h0 hmono).lvlSet univ 1)
    (hs : x ∈ (ncMap_secSc u A δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (ncGen_Fu_isScSmooth G δ h0 hmono hus) hx hs) ∧
      scIndex (derivOpAt (ncGen_Fu_isScSmooth G δ h0 hmono hus) hx hs) = 4 ∧
      (∀ m, (derivOpAt (ncGen_Fu_isScSmooth G δ h0 hmono hus) hx hs m).IsFredholm ∧
        fredholmIndex (derivOpAt (ncGen_Fu_isScSmooth G δ h0 hmono hus) hx hs m) = 4) ∧
      (derivOpAt (ncGen_Fu_isScSmooth G δ h0 hmono hus) hx hs).IsRegularizing :=
  ncMap_transport_fredholm (ncMap_secSc_eq u A δ h0 hmono).symm rfl
    (ncGen_heq G δ h0 hmono hus).symm (ncGen_isScSmooth G δ h0 hmono hus)
    (ncGen_Fu_isScSmooth G δ h0 hmono hus) 4
    (fun _ hx hs => ncGen_derivOpAt_isScFredholm G δ h0 hmono hus hδ hx hs) x hx hs

/-- **Memoir Proposition 4.7, p. 102, at the centre `u`**, on the sc-spaces at `u`. -/
theorem memoir_proposition_4_7_ncGenU : Prop_4_7 univ (ncGen_Fu G δ h0 hmono hus) :=
  (ncMap_transport (ncMap_secSc_eq u A δ h0 hmono).symm rfl
    (ncGen_heq G δ h0 hmono hus).symm).1 (memoir_proposition_4_7_ncGen G δ h0 hmono hus)

/-- **Memoir Proposition 4.25, p. 121, at the centre `u`**, on the sc-spaces at `u`. -/
theorem memoir_proposition_4_25_ncGenU : Prop_4_25 univ (ncGen_Fu G δ h0 hmono hus) ⊥ ⊤ :=
  (ncMap_transport (ncMap_secSc_eq u A δ h0 hmono).symm rfl
    (ncGen_heq G δ h0 hmono hus).symm).2.1 (memoir_proposition_4_25_ncGen G δ h0 hmono hus)

/-- **Memoir Proposition 4.23, p. 118, at the centre `u`**, on the sc-spaces at `u`. -/
theorem memoir_proposition_4_23_ncGenU (hδ : 0 < δ 0) :
    Prop_4_23 univ (ncGen_Fu G δ h0 hmono hus) ⊥ ⊤ (ncGen_Fu_isScSmooth G δ h0 hmono hus) :=
  (ncMap_transport (ncMap_secSc_eq u A δ h0 hmono).symm rfl
    (ncGen_heq G δ h0 hmono hus).symm).2.2.2 _ _ (memoir_proposition_4_23_ncGen G δ h0 hmono hus hδ)

/-- **Memoir Proposition 4.8, p. 104, at the centre `u`**, on the sc-spaces at `u`. -/
theorem memoir_proposition_4_8_ncGenU (hδ : 0 < δ 0) :
    Prop_4_8 univ (ncGen_Fu G δ h0 hmono hus) :=
  (ncMap_transport (ncMap_secSc_eq u A δ h0 hmono).symm rfl
    (ncGen_heq G δ h0 hmono hus).symm).2.2.1 (memoir_proposition_4_8_ncGen G δ h0 hmono hus hδ)

end Centre

/-! ## 3. The witness: a centre with `u₂` not constant -/

/-- **The witness centre** `u(y) = y₀ e₂`: its component `u₂ = y₀` is not constant. -/
def ncGenU (y : sphere3.S) : Euc4 := vcG y • EuclideanSpace.single 2 1

theorem contMDiff_ncGenU : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ ncGenU :=
  contMDiff_vcG.smul contMDiff_const

/-- **The component `u₂` of the witness centre is not constant.** -/
theorem ncGenU_two_nonconst :
    ncGenU (show sphere3.S from pt 0) 2 ≠ ncGenU (show sphere3.S from pt 1) 2 := by
  intro h
  simp only [ncGenU, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one] at h
  change (pt 0 : E3) 0 = (pt 1 : E3) 0 at h
  simp [pt] at h

/-- **The witness centre is not in the hyperplane `y₂ = 0`.** -/
theorem ncGenU_not_flat : ¬ NcMapFlat ncGenU := fun h =>
  ncGenU_two_nonconst (by rw [h, h])

/-- **Witness**: an atlas and gluing data exist, and for them, the weights `δ_n = n + 1` and the
centre `u(y) = y₀ e₂` (with `u₂` not constant), the section `f_u` is sc-smooth, its linearization
at every smooth point is sc-Fredholm of index `4`, and Propositions 4.7, 4.23, 4.25 and 4.8 hold in
memoir form on the sc-spaces at `u`. -/
theorem ncGen_witness :
    ∃ (A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))) (G : GlueData A),
      ncGenU (show sphere3.S from pt 0) 2 ≠ ncGenU (show sphere3.S from pt 1) 2 ∧
      (∀ (x : (ncMap_secSc ncGenU A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono) 1)
        (hx : x ∈ (ncMap_secSc ncGenU A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono).lvlSet univ 1)
        (hs : x ∈ (ncMap_secSc ncGenU A ncFull_δ ncFull_δ_nonneg ncFull_δ_mono).smoothLvl 1),
        IsScFredholm (derivOpAt (ncGen_Fu_isScSmooth G _ _ _ contMDiff_ncGenU) hx hs) ∧
          scIndex (derivOpAt (ncGen_Fu_isScSmooth G _ _ _ contMDiff_ncGenU) hx hs) = 4) ∧
      Prop_4_7 univ (ncGen_Fu G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncGenU) ∧
      Prop_4_23 univ (ncGen_Fu G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncGenU)
        ⊥ ⊤ (ncGen_Fu_isScSmooth G _ _ _ contMDiff_ncGenU) ∧
      Prop_4_25 univ (ncGen_Fu G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncGenU) ⊥ ⊤ ∧
      Prop_4_8 univ (ncGen_Fu G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncGenU) := by
  obtain ⟨A⟩ := sphere3_sectionAtlas (E := Euc4) (0 : Euc4)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  refine ⟨A, G, ncGenU_two_nonconst, fun x hx hs => ?_, memoir_proposition_4_7_ncGenU G _ _ _ _,
    memoir_proposition_4_23_ncGenU G _ _ _ _ ncFull_δ_pos, memoir_proposition_4_25_ncGenU G _ _ _ _,
    memoir_proposition_4_8_ncGenU G _ _ _ _ ncFull_δ_pos⟩
  obtain ⟨h1, h2, -⟩ := ncGen_Fu_derivOpAt_isScFredholm G _ _ _ contMDiff_ncGenU ncFull_δ_pos hx hs
  exact ⟨h1, h2⟩

end GWMemoir
