import GWMemoir.GwIsoFormCmpASob

/-!
# Every vector of the fibre `L(q)` is represented by a regular form

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.10 (p. 9), §2.4
(Theorem 2.50, pp. 49–52) and §3.1 (the fibre of p. 66), at the self-node of `sphereNode` along
`u ≡ 0` into `Q = E`.

`GWMemoir.GwIsoFormCmpThm` compares the fibre `L(q) = Π_{ρ(a)}(X₀)` with the forms on `S_a` on the
vectors represented by a regular form (`gwIsoCmp_reg`: a form anti-linear off `±e₂`, `0` at
`±e₂`, whose reading on `∂_s` is continuous and locally `H²` off `±e₂`).  Here every vector is
of this kind.

* **`gwIsoCmpA_glue_mem_reg`**: for `v` in the fibre `X₀`, the glued form `gwIsoCmpA_glue J F v`
  of the continuous readings of the blocks of `v` is regular, and it represents `v`
  (`gwIsoCmpA_isFormRep_glue`).
* **`gwIsoCmpA_exists_reg`**: every `v ∈ X₀` is represented by a regular form.
* **`gwIsoCmpA_exists_vec`**: every vector of the fibre `F = X₀` of the bundle of
  `memoir_theorem_1_10_gwIsoLen` is `gwIsoCmp_vec` of a regular form.
* **`gwIsoCmpA_exists_vec_L`**: over `q = (a, v)` with `a ≠ 0`, every vector of `L(q)` is
  `gwIsoCmp_vec` of a regular form whose reading lies in `ker ⊖̂_a` (`gwIsoCmp_regA`).
* **`memoir_theorem_1_10_gwIsoLen_onSaL_rep_partial`**: with the hypotheses of
  `memoir_theorem_1_10_gwIsoLen`, over `a ≠ 0` the hat gluing `ξ ↦ ⊕̂_a(ξ(∂_s))` of
  `gwIsoCmp_toSa` reaches every vector of `L(q)`: each is represented by a form of
  `gwIsoCmp_regA`, to which `gwIsoCmp_toSa` applies.
* `gwIsoCmpA_witness`: the hypotheses can be met (`gwIsoCmp_witness`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT

noncomputable section

namespace GWMemoir

open Neck BasicConstruction StrongBundle

/-! ## 1. The glued form is regular -/

section Reg

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The glued form of the continuous block readings is regular**: for `v` in the fibre, the
form `gwIsoCmpA_glue J F v` lies in `gwIsoCmp_reg`. -/
theorem gwIsoCmpA_glue_mem_reg (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (F : FormGlueN A)
    {v : (fibreBlocks A δ h0 hmono) 0} (hv : v ∈ fibreSpace J A δ h0 hmono) :
    gwIsoCmpA_glue J F v ∈ gwIsoCmp_reg J A δ h0 hmono := by
  have hC := gwIsoKD_charts_of_std hF hS
  exact ⟨gwIsoCmpA_glue_mem J F v, fun y hy => gwIsoCmpA_continuousAt_glue J F hS hC v hy,
    fun y h2 hn => gwIsoCmpA_sobInvHloc_glue J F hS hC v h2 hn,
    v, gwIsoCmpA_isFormRep_glue J hC F hF hv⟩

/-- **The fibre `X₀`**: every vector of the fibre is represented by a regular form. -/
theorem gwIsoCmpA_exists_reg (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
    {v : (fibreBlocks A δ h0 hmono) 0} (hv : v ∈ fibreSpace J A δ h0 hmono) :
    ∃ ξ ∈ gwIsoCmp_reg J A δ h0 hmono, IsFormRep ξ v := by
  obtain ⟨F⟩ := gwIsoKD_nonempty_glue (gwIsoKD_charts_of_std hF hS) S2_target
  exact ⟨_, gwIsoCmpA_glue_mem_reg J hS hF F hv,
    gwIsoCmpA_isFormRep_glue J (gwIsoKD_charts_of_std hF hS) F hF hv⟩

end Reg

/-! ## 2. The vectors of the bundle -/

section Vec

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "DD" => gwIsoFT_data om J S j hD hS hF hδ0 hδ hβ
local notation "FAM" => gwIsoFT_fam J S j δ h0 hmono hS hF hβ

/-- **The bundle fibre**: every vector `x` of the fibre `F = X₀` is the vector
`gwIsoCmp_vec` of a regular form. -/
theorem gwIsoCmpA_exists_vec (x : gwIsoFB_F (FAM)) :
    ∃ (ξ : Form E sphereNode) (hξ : ξ ∈ gwIsoCmp_reg J A δ h0 hmono)
      (hr : IsFormRep ξ x.down.1),
      gwIsoCmp_vec J S j hS hF hβ hξ hr = x := by
  obtain ⟨ξ, hξ, hr⟩ := gwIsoCmpA_exists_reg J hS hF (v := x.down.1)
    x.down.2
  exact ⟨ξ, hξ, hr, rfl⟩

include hδ in
/-- **The fibre `L(q)`, `a ≠ 0`**: every vector `x ∈ L(q)` is `gwIsoCmp_vec` of a regular form
whose reading lies in `ker ⊖̂_a` (`gwIsoCmp_regA`). -/
theorem gwIsoCmpA_exists_vec_L (q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O)
    (ha0 : q.down.1.1 ≠ 0) (x : gwIsoFB_F (FAM)) (hx : x ∈ (DD).rep.L q) :
    ∃ (ξ : Form E sphereNode) (hξ : ξ ∈ gwIsoCmp_reg J A δ h0 hmono)
      (hr : IsFormRep ξ x.down.1),
      ξ ∈ gwIsoCmp_regA J A δ h0 hmono β q.down.1.1 ∧
        gwIsoCmp_vec J S j hS hF hβ hξ hr = x := by
  obtain ⟨ξ, hξ, hr, hvec⟩ := gwIsoCmpA_exists_vec J S j hS hF hβ x
  refine ⟨ξ, hξ, hr, ?_, hvec⟩
  rw [← gwIsoCmp_mem_L_iff om J S j hD hS hF hδ0 hδ hβ q ha0 hξ hr, hvec]
  exact hx

include hδ in
/-- **Memoir Theorem 1.10 for the self-node family: every vector of `L(q)` has a regular
representative** (partial), for `E ≠ 0`.  With the hypotheses of `memoir_theorem_1_10_gwIsoLen`:

1. over `q = (0, v)` the fibre `L(q)` is all of `X₀`;
2. over `q = (a, v)` with `a ≠ 0`, the vector represented by a regular form `ξ` lies in `L(q)`
   if and only if `ξ` lies in `gwIsoCmp_regA` (its reading lies in `ker ⊖̂_a`);
3. over `q = (a, v)` with `a ≠ 0`, every vector `x ∈ L(q)` is the vector represented by a form
   of `gwIsoCmp_regA`, on which the injective, `ℤ/2`-equivariant hat gluing `gwIsoCmp_toSa`
   (`ξ ↦ ⊕̂_a(ξ(∂_s))`) is defined.

The bundle structure itself is the first statement of
`memoir_theorem_1_10_gwIsoLen_onSaL_partial`. -/
theorem memoir_theorem_1_10_gwIsoLen_onSaL_rep_partial [Nontrivial E] :
    (∀ q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O, q.down.1.1 = 0 → (DD).rep.L q = ⊤) ∧
    (∀ (q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O), q.down.1.1 ≠ 0 →
      ∀ (ξ : Form E sphereNode) (hξ : ξ ∈ gwIsoCmp_reg J A δ h0 hmono)
        (v : (fibreBlocks A δ h0 hmono) 0) (hr : IsFormRep ξ v),
        gwIsoCmp_vec J S j hS hF hβ hξ hr ∈ (DD).rep.L q ↔
          ξ ∈ gwIsoCmp_regA J A δ h0 hmono β q.down.1.1) ∧
    (∀ (q : (gwIsoBunL_Ψ om S j hD hS hF hδ0 hδ hβ).O), q.down.1.1 ≠ 0 →
      ∀ x ∈ (DD).rep.L q,
        ∃ (ξ : Form E sphereNode) (hξ : ξ ∈ gwIsoCmp_reg J A δ h0 hmono)
          (hr : IsFormRep ξ x.down.1),
          ξ ∈ gwIsoCmp_regA J A δ h0 hmono β q.down.1.1 ∧
            gwIsoCmp_vec J S j hS hF hβ hξ hr = x) :=
  ⟨(memoir_theorem_1_10_gwIsoLen_onSaL_partial om J S j hD hS hF hδ0 hδ hβ).2.1,
    (memoir_theorem_1_10_gwIsoLen_onSaL_partial om J S j hD hS hF hδ0 hδ hβ).2.2.1,
    fun q ha0 x hx => gwIsoCmpA_exists_vec_L om J S j hD hS hF hδ0 hδ hβ q ha0 x hx⟩

end Vec

/-! ## 3. The hypotheses can be met -/

/-- **The hypotheses can be met** (`gwIsoCmp_witness`): `J` on `E = ℝ⁴`, an atlas with `S`, `hS`,
`hF`, a parameter `0 < |a₀| < a₁`, and nonzero readings in `ker ⊖̂_{a₀}` with nonzero hat
gluing. -/
theorem gwIsoCmpA_witness :
    (∃ J : AlmostComplexStructure Euc4 Euc4,
      ∃ (A : SectionAtlas (E := Euc4) sphereNode (fun _ => (0 : Euc4))) (_ : gwIso_Sym A)
        (_ : Fin A.nn) (_ : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ) (ha0 : a₀ ≠ 0)
        (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
        ∃ f : gwIsoFHG_dom (E := Euc4) stdCutoff a₀ 2, f ≠ 0 ∧
          gwIsoFH_equiv J isCutoff_stdCutoff ha0 (gwIsoKP_a1_half hF ha1) 2 f ≠ 0) :=
  gwIsoCmp_witness

end GWMemoir
