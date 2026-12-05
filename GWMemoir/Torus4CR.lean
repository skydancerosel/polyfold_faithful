import GWMemoir.Torus4Bundle
import GWMemoir.Torus4ProdFredholm
import GWMemoir.TorusThm112

/-!
# The Cauchy–Riemann section on the smooth part of `Z_{0,4}(T^{2n})`: `CRProps`, Theorems 1.11
and 4.6

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.23,
4.25 (pp. 102–121), Theorem 1.11 (p. 8) and Theorem 4.6 (p. 101), for the four-point family
`(κ, [ξ]) ↦ (S(κ), π ∘ ξ)` of `GWMemoir.Torus4Base` over `O = Λ₀ × E₀ / Λ'`, with the constant
complex structure `J₀` on `T^{2n}`, genus `0`, `k = 4` marked points and `A = 0`, at `0 < δ₀`.

On `O` the section is `(κ, [ξ]) ↦ ((κ, [ξ]), Dξ)`, `D = ∂̄_{J₀}` on `S²`: it does not depend on
`κ`.  In the product chart of `Λ₀` (a chart of the manifold `Λ₀ ⊆ ℂ`) and of `E₀ / Λ'` (the
descended chart of `GWMemoir.TorusCR`), re-centred at a smooth point (2021 Definition 2.5.1), its
principal part is `(c, v) ↦ D(v + e)`, the sc-operator `scOpSnd D` on `ℂ ⊕ E₀`, which is
sc-Fredholm of index `ind D + 2 = 2n + 2` (`isScFredholm_constProd`).

* `t4Chart`, `t4RChart`: the product chart and its re-centring; `torus4CR`.
* `torus4CR_prop_4_7`, `torus4CR_chartProps`, `torus4CR_fillerIndex`.
* `torus4_dbarPiece_eq`, **`torus4_crProps`**: `CRProps` on the smooth four-point part;
  **`memoir_theorem_1_11_torus4_smooth`**; **`torus4_index_4_6`**: the index is `2n + 2` at every
  smooth point (Riemann–Roch with `g = 0`, `A = 0`, `k = 4`: `2n + 6g − 6 + 2k = 2n + 2`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### 1. Product charts of `Λ₀ × E₀ / Λ'` and the section `(κ, [ξ]) ↦ Dξ` -/

section Charts

variable {Λ₀ : TopologicalSpace.Opens ℂ}
variable (L : TorusLattice E) {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]
  [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q} (J : AlmostComplexStructure E Q)
  {A : SectionAtlas (E := E) sphere3 (fun _ => q)} (G : GlueData A) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
  {hmono : StrictMono δ}

local notation "E₀" => secSc A δ h0 hmono

/-- The chart of the manifold `Λ₀ ⊆ ℂ` at `κ`, as an M-polyfold chart (`manifoldChart`). -/
abbrev t4ΛChart (κ : Λ₀) : MChart Λ₀ :=
  manifoldChart 𝓘(ℝ, ℂ) (Homeomorph.refl Λ₀) (chartAt ℂ κ)

lemma t4ΛChart_isChart (κ : Λ₀) : (torus4ΛPoly Λ₀).IsChart (t4ΛChart κ) :=
  isChart_manifoldChart_chartAt (Homeomorph.refl Λ₀) κ

variable (A δ h0 hmono) in
/-- **The product chart** of `Λ₀ × E₀ / Λ'` at `(κ, [a])`: the chart of `Λ₀` at `κ` times the
descended chart `[b] ↦ b` of `E₀ / Λ'` on the ball of radius `r/2` around `a`. -/
abbrev t4Chart (κ : Λ₀) (a : TorusE A δ h0 hmono) : MChart (Torus4O Λ₀ L A δ h0 hmono) :=
  (t4ΛChart κ).prod (tChart L A δ h0 hmono a 0 (zero_mem_secSc_smooth A δ h0 hmono))

lemma t4Chart_isChart (κ : Λ₀) (a : TorusE A δ h0 hmono) :
    (torus4Poly Λ₀ L A δ h0 hmono).IsChart (t4Chart L A δ h0 hmono κ a) :=
  (t4ΛChart_isChart κ).prod (tChart_isChart L a 0 _)

lemma mem_t4Chart_source (κ : Λ₀) (a : TorusE A δ h0 hmono) :
    ((κ, torusP L A δ h0 hmono a) : Torus4O Λ₀ L A δ h0 hmono) ∈
      (t4Chart L A δ h0 hmono κ a).source :=
  ⟨mem_manifoldChart_chartAt_source (Homeomorph.refl Λ₀) κ, mem_tChart_source L a 0 _⟩

lemma t4Chart_model_C (κ : Λ₀) (a : TorusE A δ h0 hmono) :
    (t4Chart L A δ h0 hmono κ a).model.C = univ := by
  change (t4ΛChart κ).model.C ×ˢ (tChart L A δ h0 hmono a 0 _).model.C = univ
  rw [tChart_model_C]
  exact univ_prod_univ

lemma t4Chart_isOpen_O (κ : Λ₀) (a : TorusE A δ h0 hmono) :
    IsOpen (t4Chart L A δ h0 hmono κ a).model.O := by
  rw [MChart.prod_model_O]
  exact (chartAt ℂ κ).isOpen_extend_target.prod (tChart_isOpen_O L a 0 _)

variable (δ h0 hmono) in
/-- **`(κ, [ξ]) ↦ Dξ` on `Λ₀ × E₀ / Λ'`**: it does not depend on `κ`. -/
def torus4CR (p : Torus4O Λ₀ L A δ h0 hmono) : (fibSc J A δ h0 hmono) 0 :=
  torusCR L J G δ h0 hmono p.2

variable (δ h0 hmono) in
/-- **The model operator `(c, v) ↦ Dv` on `ℂ ⊕ E₀`.** -/
abbrev t4Op : ScOperator ((ScBanach.const ℂ).prod (E₀)) (fibSc J A δ h0 hmono) :=
  scOpSnd (crSc J G δ h0 hmono)

lemma t4Op_isScFredholm (hδ : 0 < δ 0) :
    IsScFredholm (t4Op J G δ h0 hmono) ∧
      scIndex (t4Op J G δ h0 hmono) = (Module.finrank ℝ E : ℤ) + 2 := by
  have h := isScFredholm_constProd (crSc_isScFredholm_uncond J G δ h0 hmono hδ)
    (S := t4Op J G δ h0 hmono) fun _ => rfl
  rw [scIndex_crSc J G δ h0 hmono hδ] at h
  exact h

/-- In the product chart, the section reads `w ↦ D w₂`. -/
lemma torus4CR_t4Chart_symm (κ : Λ₀) (a : TorusE A δ h0 hmono)
    (w : (t4Chart L A δ h0 hmono κ a).model.E 0) :
    torus4CR L J G δ h0 hmono ((t4Chart L A δ h0 hmono κ a).symm w) =
      t4Op J G δ h0 hmono 0 w := by
  exact (torusCR_tChart_symm L J G a 0 (zero_mem_secSc_smooth A δ h0 hmono) w.2).trans
    (congrArg (crSc J G δ h0 hmono 0) (add_zero w.2))

variable (A δ h0 hmono) in
/-- **The product chart re-centred at a smooth point `e`** (2021 Definition 2.5.1, `C = E₀`). -/
abbrev t4RChart (κ : Λ₀) (a : TorusE A δ h0 hmono) (e : (t4Chart L A δ h0 hmono κ a).model.E 0)
    (he : e ∈ (t4Chart L A δ h0 hmono κ a).model.E.smooth) : MChart (Torus4O Λ₀ L A δ h0 hmono) :=
  (t4Chart L A δ h0 hmono κ a).recentre (TrivialBundle.univPres _)
    ((t4Chart_model_C L κ a).trans (TrivialBundle.univ_eq_univPres _)) e he

lemma t4RChart_isChart (κ : Λ₀) (a : TorusE A δ h0 hmono) (e) (he) :
    (torus4Poly Λ₀ L A δ h0 hmono).IsChart (t4RChart L A δ h0 hmono κ a e he) :=
  MChart.recentre_isChart _ _ _ _ _ (t4Chart_isChart L κ a)

lemma mem_t4RChart_source (κ : Λ₀) (a : TorusE A δ h0 hmono) (he) :
    ((κ, torusP L A δ h0 hmono a) : Torus4O Λ₀ L A δ h0 hmono) ∈
      (t4RChart L A δ h0 hmono κ a (t4Chart L A δ h0 hmono κ a (κ, torusP L A δ h0 hmono a))
        he).source :=
  MChart.mem_recentre_source _ _ _ _ _ (mem_t4Chart_source L κ a) rfl

lemma t4RChart_apply_self (κ : Λ₀) (a : TorusE A δ h0 hmono) (he) :
    t4RChart L A δ h0 hmono κ a (t4Chart L A δ h0 hmono κ a (κ, torusP L A δ h0 hmono a)) he
      (κ, torusP L A δ h0 hmono a) = 0 :=
  MChart.recentre_apply_self _ _ _ _ _ rfl

lemma t4RChart_model_C (κ : Λ₀) (a : TorusE A δ h0 hmono) (e) (he) :
    (t4RChart L A δ h0 hmono κ a e he).model.C = univ :=
  ia_partialQuadrantAtWith_eq (TrivialBundle.univ_eq_univPres _) e

lemma t4RChart_isOpen_O (κ : Λ₀) (a : TorusE A δ h0 hmono) (e) (he) :
    IsOpen (t4RChart L A δ h0 hmono κ a e he).model.O := by
  rw [MChart.recentre_model_O]
  exact (Homeomorph.subRight e).isOpenMap _
    ((t4Chart_isOpen_O L κ a).inter (isOpen_recentreNbhd _ e))

end Charts

/-! ### 2. Propositions 4.7, 4.23, 4.25 and the filling index on `Λ₀ × E₀ / Λ'` -/

section CRProps

open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable (Λ₀ : TopologicalSpace.Opens ℂ) (hΛ : ∀ κ ∈ Λ₀, κ ≠ 0 ∧ κ ≠ 1) [Nonempty Λ₀]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  (J : AlmostComplexStructure E Q) (A : SectionAtlas (E := E) sphere3 (fun _ => q))
  (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ)

/-- `Ψ` as a uniformizer. -/
abbrev torus4Ψu := (torus4Ψ Λ₀ hΛ L hsq hskew A δ h0 hmono d).toUniformizer

local notation "ΨT" => torus4Ψu Λ₀ hΛ L hsq hskew A δ h0 hmono d
local notation "E₀" => secSc A δ h0 hmono
local notation "F₀" => fibSc J A δ h0 hmono

/-- **Memoir Proposition 4.7 on the four-point family** (p. 102): the section
`(κ, [ξ]) ↦ ((κ, [ξ]), Dξ)` of `O × F₀ → O`, `O = Λ₀ × E₀ / Λ'`, is sc-smooth and regularizing,
for `0 < δ₀`. -/
theorem torus4CR_prop_4_7 (hδ : 0 < δ 0) :
    Prop_4_7_section (cpB (ΨT) (E₀) (F₀)) (cpSec (ΨT) (E₀) (F₀) (torus4CR L J G δ h0 hmono)) := by
  refine cp_prop_4_7_section _ fun z => ?_
  obtain ⟨κ, w⟩ := z
  obtain ⟨a, rfl⟩ := (torusP_isDescentMap L A δ h0 hmono).surjective w
  exact ⟨t4Chart L A δ h0 hmono κ a, t4Chart_isChart L κ a, t4Chart_model_C L κ a,
    t4Chart_isOpen_O L κ a, t4Op J G δ h0 hmono, 0, (t4Op_isScFredholm J G hδ).1,
    Submodule.zero_mem _, mem_t4Chart_source L κ a,
    fun v _ => (torus4CR_t4Chart_symm L J G κ a v).trans
      (congrArg (t4Op J G δ h0 hmono 0) (add_zero v)).symm⟩

/-- The re-centred chart data at a smooth point of `O`. -/
lemma torus4_smooth_chart (x₀ : (ΨT).O) (hx : x₀ ∈ (ΨT).P.smoothSet) :
    ∃ (κ : Λ₀) (a : TorusE A δ h0 hmono),
      x₀ = ((κ, torusP L A δ h0 hmono a) : Torus4O Λ₀ L A δ h0 hmono) ∧
      t4Chart L A δ h0 hmono κ a x₀ ∈ (t4Chart L A δ h0 hmono κ a).model.E.smooth := by
  obtain ⟨κ, w⟩ := x₀
  obtain ⟨a, rfl⟩ := (torusP_isDescentMap L A δ h0 hmono).surjective w
  exact ⟨κ, a, rfl, (MPolyfold.mem_smoothSet_iff (t4Chart_isChart L κ a)
    (mem_t4Chart_source L κ a)).1 hx⟩

/-- **Memoir Propositions 4.7, 4.23, 4.25 on the four-point family** (pp. 102–121): `ChartProps`
at every smooth point of `O = Λ₀ × E₀ / Λ'`, in the re-centred product chart, where the section
reads `w ↦ (scOpSnd D)(w + e)`; for `0 < δ₀`. -/
theorem torus4CR_chartProps (hδ : 0 < δ 0) (x₀ : (ΨT).O) (hx : x₀ ∈ (ΨT).P.smoothSet) :
    ChartProps (B := cpB (ΨT) (E₀) (F₀)) (cpSec (ΨT) (E₀) (F₀) (torus4CR L J G δ h0 hmono))
      x₀ := by
  obtain ⟨κ, a, rfl, he⟩ := torus4_smooth_chart Λ₀ hΛ L hsq hskew A δ h0 hmono d _ hx
  exact cp_chartProps (Ψ := ΨT) (ψ := t4RChart L A δ h0 hmono κ a _ he)
    (t4RChart_isChart L κ a _ he) _
    (t4RChart_model_C L κ a _ he) (t4RChart_isOpen_O L κ a _ he) (mem_t4RChart_source L κ a he)
    (t4RChart_apply_self L κ a he) (t4Op J G δ h0 hmono)
    (t4Op_isScFredholm J G hδ).1 he fun v _ => torus4CR_t4Chart_symm L J G κ a _

/-- **The filling index on the four-point family is `dim E + 2`** at every smooth point of
`O = Λ₀ × E₀ / Λ'` (memoir Theorem 4.6, p. 101, with `g = 0`, `A = 0`, `k = 4`), for `0 < δ₀`. -/
theorem torus4CR_fillerIndex (hδ : 0 < δ 0) (x₀ : (ΨT).O) (hx : x₀ ∈ (ΨT).P.smoothSet) :
    Index46FFillerIndex (cpB (ΨT) (E₀) (F₀)) (cpSec (ΨT) (E₀) (F₀) (torus4CR L J G δ h0 hmono)) x₀
      (Module.finrank ℝ E + 2 : ℕ) := by
  obtain ⟨κ, a, rfl, he⟩ := torus4_smooth_chart Λ₀ hΛ L hsq hskew A δ h0 hmono d _ hx
  have h := cp_fillerIndex (Ψ := ΨT) (E := E₀) (F := F₀)
    (ψ := t4RChart L A δ h0 hmono κ a _ he) (t4RChart_isChart L κ a _ he)
    (torus4CR L J G δ h0 hmono)
    (t4RChart_model_C L κ a _ he) (t4RChart_isOpen_O L κ a _ he) (mem_t4RChart_source L κ a he)
    (t4RChart_apply_self L κ a he) (t4Op J G δ h0 hmono)
    (t4Op_isScFredholm J G hδ).1 he fun v _ => torus4CR_t4Chart_symm L J G κ a _
  have hi : scIndex (t4Op J G δ h0 hmono) = (Module.finrank ℝ E : ℤ) + 2 :=
    (t4Op_isScFredholm J G hδ).2
  convert h using 1
  push_cast
  exact hi.symm

end CRProps

/-! ### 3. The model functor `F = ∂̄_J`, `CRProps`, Theorems 1.11 and 4.6 -/

section Piece

open Polyfold.StrongPolyfoldBundle GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable (Λ₀ : TopologicalSpace.Opens ℂ) (hΛ : ∀ κ ∈ Λ₀, κ ≠ 0 ∧ κ ≠ 1) [Nonempty Λ₀]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q : TorusQ L} (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ) (k' : ℕ) (δ' : ℝ)

local notation "J'" => torusJ L J₀ hsq
local notation "FbT" => torus4Fb Λ₀ hΛ L hsq hskew J' A δ h0 hmono d
local notation "h339T" => torus4Fb_proposition_3_39 Λ₀ hΛ L hsq hskew J' A δ h0 hmono d
local notation "ιT" => torus4FibRep Λ₀ hΛ L hsq hskew A δ h0 hmono d k' δ'
local notation "hdT" => torus4FibRep_dbarInDom (Λ₀ := Λ₀) (hΛ := hΛ) (L := L) (hsq := hsq)
  (hskew := hskew) (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (d := d) G k' δ'
local notation "cT" => torus4Cover Λ₀ hΛ L hsq hskew J' A δ h0 hmono d

/-- **The pieces of the model functor `F = ∂̄_J`** (memoir p. 101): on `O = Λ₀ × E₀ / Λ'` the
piece is `(κ, [ξ]) ↦ ((κ, [ξ]), (0, Dξ))`, `D = ∂̄_{J₀}` read on `S²`. -/
theorem torus4_dbarPiece_eq (i) :
    dbarPiece (FbT) (h339T) (ιT) (hdT) (cT) i =
    cpSec (torus4Ψu Λ₀ hΛ L hsq hskew A δ h0 hmono d) (secSc A δ h0 hmono) (fibSc J' A δ h0 hmono)
      (torus4CR L J' G δ h0 hmono) := by
  refine funext fun z => ?_
  have hP := modelP_modelSection (ofProposition_3_39 (FbT) (h339T)) (cT).Ψ ((ιT).dbar (hdT))
    ⟨i, z⟩
  have hfst := congrArg Sigma.fst hP
  have hmk := mk_sigmaLift (Y := fun j => ((cT).Ψ j).1.K) i
    (modelSection (ofProposition_3_39 (FbT) (h339T)) (cT).Ψ ((ιT).dbar (hdT)) ⟨i, z⟩) hfst
  set D := torus4D Λ₀ hΛ L hsq hskew J' A δ h0 hmono d
  set σ := (ιT).dbar (hdT)
  set k := dbarPiece (FbT) (h339T) (ιT) (hdT) (cT) i z with hk
  have hp : D.p k = z := by
    have h := hP
    rw [← hmk] at h
    exact eq_of_heq (Sigma.mk.inj h).2
  have hobj := bundleModelObj_modelSection (ofProposition_3_39 (FbT) (h339T)) (cT).Ψ σ ⟨i, z⟩
  rw [← hmk] at hobj
  have hι : D.ι k = ((show ↥(⊤ : Submodule ℝ (cpFF (fibSc J' A δ h0 hmono))) from
      σ ((torus4Ψu Λ₀ hΛ L hsq hskew A δ h0 hmono d).obj z)) : cpFF (fibSc J' A δ h0 hmono)) :=
    congrArg (gwIsoBun_ev (torus4Ψ_surj Λ₀ hΛ L hsq hskew A δ h0 hmono d) D.rep) hobj
  have hσ : ∀ z : (torus4Ψu Λ₀ hΛ L hsq hskew A δ h0 hmono d).O,
      ((show ↥(⊤ : Submodule ℝ (cpFF (fibSc J' A δ h0 hmono))) from
        σ ((torus4Ψu Λ₀ hΛ L hsq hskew A δ h0 hmono d).obj z)) :
          cpFF (fibSc J' A δ h0 hmono)).down = torus4CR L J' G δ h0 hmono z := by
    rintro ⟨κ, ⟨z⟩⟩
    induction z using QuotientAddGroup.induction_on with | H x => ?_
    exact torus4FibRep_dbar G k' δ' κ x
  exact D.ext (hp.trans rfl) (hι.trans (ULift.ext _ _ (hσ z)))

/-- **`CRProps` on the smooth part of `Z_{0,4}(T^{2n})`** (memoir Propositions 4.7, 4.23, 4.25,
pp. 102–121, for `T^{2n}`, `A = 0`, `k = 4`): the model functor `F = ∂̄_J` is sc-smooth and
regularizing, and at every smooth point of the model it has the chart data of `ChartProps`; for
`0 < δ₀`. -/
theorem torus4_crProps (hδ : 0 < δ 0) : CRProps (FbT) (h339T) (ιT) (hdT) (cT) :=
  crProps_of_pieces
    (fun i => by
      rw [torus4_dbarPiece_eq]
      exact torus4CR_prop_4_7 Λ₀ hΛ L hsq hskew J' A G δ h0 hmono d hδ)
    (fun i x hx => by
      rw [torus4_dbarPiece_eq]
      exact torus4CR_chartProps Λ₀ hΛ L hsq hskew J' A G δ h0 hmono d hδ x hx)

local notation "hTFT" => torus4U_tangentFaithful (Λ₀ := Λ₀) (hΛ := hΛ) (L := L) (hsq := hsq)
  (hskew := hskew) (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hLFT" => torus4U_locallyFaithful (Λ₀ := Λ₀) (hΛ := hΛ) (L := L) (hsq := hsq)
  (hskew := hskew) (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (d := d)

/-- **Memoir Theorem 1.11 on the smooth part of `Z_{0,4}(T^{2n})`** (p. 8, Fredholm part; 2021
Definitions 3.1.16, 3.6.4): the Cauchy–Riemann section `∂̄_J` is an sc-Fredholm section with tame
germs on the model `W_Ψ̄ → X_Ψ` over `Λ₀ × E₀ / Λ'`, for `0 < δ₀`. -/
theorem memoir_theorem_1_11_torus4_smooth (hδ : 0 < δ 0) :
    ((ofProposition_3_39 (FbT) (h339T)).modelSEP (cT).Ψ).B.IsScFredholmSectionTame
      (dbarFunctor (FbT) (h339T) (ιT) (hdT) (cT)) :=
  (memoir_theorem_1_11 (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT)
    (torus4_crProps Λ₀ hΛ L hsq hskew A G δ h0 hmono d k' δ' hδ)).1

/-- **Memoir Theorem 4.6 on the smooth part of `Z_{0,4}(T^{2n})`** (p. 101; Riemann–Roch with
`g = 0`, `A = 0`, `k = 4`: `2n(1 − g) + 2c₁(A) + 6g − 6 + 2k = 2n + 2`): for the orientation on
the model functor, the index is `dim E + 2 = 2n + 2` at every smooth point, for `0 < δ₀`.  The
two extra dimensions are the conformal parameter `κ` of the fourth marked point. -/
theorem torus4_index_4_6 (hδ : 0 < δ 0)
    (o : OrientationRep (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT)
      (torus4_crProps Λ₀ hΛ L hsq hskew A G δ h0 hmono d k' δ' hδ)))
    (ho : o.a = sectionRepOfFunctor (gwStructure (hTFT) (hLFT) (FbT) (h339T) (cT)) rfl _
      (dbarFunctor_mem_fredholm (torus4_crProps Λ₀ hΛ L hsq hskew A G δ h0 hmono d k' δ' hδ)).1) :
    Index_4_6 o (Module.finrank ℝ E + 2) :=
  index_4_6_of_fillerIndex (index_4_6_of_pieces
    (h := torus4_crProps Λ₀ hΛ L hsq hskew A G δ h0 hmono d k' δ' hδ)
    (fun i x hx => by
      rw [torus4_dbarPiece_eq]
      exact torus4CR_fillerIndex Λ₀ hΛ L hsq hskew J' A G δ h0 hmono d hδ x hx) o.a ho)

end Piece

/-- The whole smooth stratum `ℂ \ {0, 1}` is nonempty, so the results above apply to it. -/
instance torus4ΛStd_nonemptyInst : Nonempty torus4ΛStd := torus4ΛStd_nonempty

end GWMemoir
