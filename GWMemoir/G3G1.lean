import GWMemoir.G3E4
import GWMemoir.G3F2
import GWMemoir.G3D5
import GWMemoir.G1WF6

/-!
# The value `-(1/24) ∫ α` in genus `1`, given the signed weight

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12; 2021 book,
Theorems 9.5.4 and 16.6.6, Definition 9.5.6, for the space `Z` of the null-homotopic stable maps of
genus `1` with one marked point into `E/Λ`, `dim E = 2`, the section `∂̄_{J₀}` with its natural
orientation `g2fOr`, and the branches `t β b`, `b = g3Br`.

* `g3g_integral_sheet`: the integral over a perturbed solution set which is a sheet over a torus, in
  terms of the signed weight of the frame of the sheet at one point.
* `G3gWeight`: the signed weight of the frame of the sheet `g3eSheet τs` is `-(2/24)`; `g3g_near`:
  near the sheet the weight is `2/24` on the sheet and `0` off it.
* **`G3eInput`**: what is used of the branches: `G3cTransv` and `G3gWeight`, for every cut-off
  function `β` around the solution set and all `t > 0`.
* **`g3g_integral`**: for the perturbed solution set of `t β b`,
  `∫ ev^*α = -(1/24) ∫_{E/Λ} α`, and the same for `∮`.
* **`g3g_value`**: for every pair `(n, U)` controlling compactness there are admissible
  perturbations which inherit the orientation, and for each of them the integral has this value.
* `G3gValue`: this statement for one form and a value `c`; **`g3g_value_std`**: for `ℝ²/ℤ²` and
  `dx ∧ dy` the value is `-1/24`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev Polyfold.PolyfoldClass
  Polyfold.StrongPolyfoldBundle Polyfold.GroupoidalCategory.BasicConstruction
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir

/-! ## 1. A solution set which is a sheet -/

section Gen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {W Z : Type 1} [TopologicalSpace W] [TopologicalSpace Z] {pr : W → Z}
  {c : StrongPolyfoldBundle pr} {s : FredholmSection c} {m : ℕ}

/-- **The integral over a solution set which is a sheet** (Theorem 9.5.4, Definition 9.5.6): let the
perturbed solution set `Q`, with the canonical orientation of `(f, o)`, be given on the model `a`
by the weight function `Λ₀`, let `s : E/Λ → X` be a section with isotropy groups of order `k`, such
that `Λ₀ ∘ f` is `q > 0` along `s` and `0` off its saturation.  If `w` is the signed weight of the
frame `fr b e₁` for the canonical orientation, then `∫_Q τ = (1/k) · w · ∫_{E/Λ} α` for
`τ = ev^*α` and an sc-smooth map `ev : Z → E/Λ` with `ev ∘ s = id`. -/
theorem g3g_integral_sheet {L : TorusLattice E} [Fact L.Cocompact] {a : SectionRep c}
    (ha : ⟦a⟧ = s.1) {hF : a.S.A.B.IsScFredholmSection a.F}
    {hsec : a.S.A.B.HasScPlusSectionsThrough}
    {oo : ∀ x (hs : x ∈ a.S.A.X.PObj.smoothSet), Orx a.F hF x hs}
    {Λ₀ : a.S.A.W → ℚ≥0} {Q : OrientedPerturbation s.1 m}
    (hcan : ∃ M : ModelSolutionSet a m, IsCanonicalFor M.Λ hF hsec oo (m + 1) M.T ∧
      M.toOrientedPerturbation ha = Q)
    (hΛ : ∀ M : ModelSolutionSet a m, M.toOrientedPerturbation ha = Q → M.Λ = Λ₀)
    (heff : a.S.A.X.IsEffective) {k : ℕ} {sh : TorusQ L → a.S.A.Obj}
    {r : a.S.A.Obj → TorusQ L} (S : G3eSec a.S.A.X L k sh r) {q : ℚ} (hq0 : 0 < q)
    (hq : ∀ x, (Λ₀ (a.F (sh x)) : ℚ) = q)
    (hsupp : ∀ y, 0 < (Λ₀ (a.F y) : ℚ) → ∃ x, a.S.A.X.π (sh x) = a.S.A.X.π y)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ E) (e₁ : E) {w : ℝ}
    (hw : ∀ T, IsCanonicalFor Λ₀ hF hsec oo (m + 1) T →
      G1WLat.frWt (T (sh (torusPi L e₁))) (S.fr b e₁) = w)
    {α : ManifoldForm 𝓘(ℝ, E) (TorusQ L) (m + 1)} (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ α)
    {ev : ScMap c.polyfold (manifoldClass 𝓘(ℝ, E) (TorusQ L) Homeomorph.ulift.{1})}
    (hf : a.S.A.X.PObj.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, E) (TorusQ L) Homeomorph.ulift.{1})
      fun x => ULift.up (r x))
    (hinv : ∀ χ : a.S.A.Mor, ULift.up.{1} (r (a.S.A.X.src χ)) = ULift.up.{1} (r (a.S.A.X.tgt χ)))
    {G : Z → ULift.{1} (TorusQ L)}
    (hG : ∀ x, G (a.S.toPolyfoldStructure.β (a.S.A.X.π x)) = ULift.up (r x))
    (hev : ev = toTrivialScMap a.S.toPolyfoldStructure
      (manifoldMPolyfold 𝓘(ℝ, E) (TorusQ L) Homeomorph.ulift.{1}) hf hinv hG
        (toPolyfoldStructure_mem a.hS)) :
    Q.integral (g3ePull ev α hα) = (k : ℝ)⁻¹ * w * g1wTInt L b α ∧
      Q.integralEff (g3ePull ev α hα) = Q.integral (g3ePull ev α hα) := by
  have hφ := fun e => g3ePull_ev a.S.toPolyfoldStructure (toPolyfoldStructure_mem a.hS) hf hinv hG
    hev S (funext fun x => congrArg ULift.up (S.left x)) (Nat.succ_pos m) α hα b e
  rw [← ScForm.mk_toStructure a.S.toPolyfoldStructure (toPolyfoldStructure_mem a.hS)
    (g3ePull ev α hα)]
  set φ := ScForm.toStructure a.S.toPolyfoldStructure (toPolyfoldStructure_mem a.hS)
    (g3ePull ev α hα)
  obtain ⟨M, hM, rfl⟩ := hcan
  have hL := hΛ M rfl
  have h1 := M.integral_toCompact φ
  have h2 := M.integralEff_toCompact φ
  have h3 : M.toSolution.integralEff (a.S.A.X.proposition_7_4_10_of_isZhou a.S.isZhou) φ =
      M.toSolution.integral φ :=
    g3e_integralEff_eq heff _ _ _ _ _ _ _ _
  obtain ⟨Λ', hΛp, T, hbr, hcp, hor, hloc⟩ := M
  dsimp only at hL hM
  subst hL
  have hper : ∀ (γ : L.Λ) e, α (torusPi L (γ +ᵥ e)) (fun j => b j) =
      α (torusPi L e) fun j => b j := fun γ e => by
    have h : torusPi L (γ +ᵥ e) = torusPi L e := (g3e_pi_eq_iff L).2 (by
      change (γ : E) + e - e ∈ L.Λ
      rw [add_sub_cancel_right]; exact γ.2)
    exact congrArg (fun m => α m fun j => b j) h
  have key := (S.latticeSheet (Θ := fun y => (Λ' (a.F y) : ℚ)) (fun y => NNRat.cast_nonneg _)
    hq0 hq hsupp b).integral_eq (T := T) Fact.out
    (a.S.A.baseEP.epFormsInftyEval (m + 1)) (Nat.succ_pos m) hbr hcp hor hloc φ
    (g := fun e => α (torusPi L e) fun j => b j) (continuous_g1wCoef L hα fun j => b j) hper hφ e₁
  rw [hw T hM] at key
  exact ⟨h1.trans key, h2.trans (h3.trans h1.symm)⟩

end Gen

/-! ## 2. The perturbed solution sets of `t β b` -/

section Main

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (L : TorusLattice E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {δ : ℕ → ℝ} {hmono : StrictMono δ} (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  (X : G2gAux E hδ0.le hmono) (N : G3Num) {e₀ : E} (he : e₀ ≠ 0) (k' : ℕ) (δ' : ℝ)
  [Fact L.Cocompact]

local notation "HH" => G2gAux.data L hsq hskew hδ0 hδ X
local notation "MM" => g2fMX (G2gAux.data L hsq hskew hδ0 hδ X)
local notation "FF" => g2fFF (HH) (G2gAux.sec L hsq hskew hδ0 hδ X) k' δ'
local notation "DB" => G2gAux.dbar L hsq hskew hδ0 hδ X k' δ'
local notation "OR" => g2fOr L hsq hskew hδ0 hδ X k' δ'
local notation "BR" => g3Br L hsq hskew hδ0 hδ X N e₀
local notation "VV" => G2gAux.val L hsq hskew hδ0 hδ X
local notation "SH" => g3eSheet L hsq hskew hδ0 hδ X N.τs

/-- The sheet of the constant maps on `T_{τs}`; its isotropy groups are `{±1}`. -/
theorem g3gSec : G3eSec (MM).X L 2 (SH) (g3eRet L hsq hskew hδ0 hδ X) :=
  g3eSheet_sec L hsq hskew hδ0 hδ X N.τs_stab

variable (e₀) in
/-- **The signed weight of the frame of the sheet is `-(2/24)`** at the point `π e₁`, for every
canonical orientation of the perturbed solution set of `t β b`. -/
def G3gWeight (β : G3fFn L hsq hskew hδ0 hδ X) (t : ℝ) (b₀ : OrthonormalBasis (Fin 2) ℝ E)
    (e₁ : E) : Prop :=
  ∀ T : (MM).Obj → (MM).X.PObj.OrTangent →₀ ℚ,
    IsCanonicalFor (g3cLam (HH) ((BR).smul (β.scale t))) (OR).hF.2 (OR).hsec (OR).o 2 T →
      G1WLat.frWt (T ((SH) (torusPi L e₁)))
        ((g3gSec L hsq hskew hδ0 hδ X N).fr b₀ e₁) = -(2 / 24)

section One

variable {β : G3fFn L hsq hskew hδ0 hδ X} (hβ : G3fOne L hsq hskew hδ0 hδ X β) {t : ℝ} (ht : t ≠ 0)

include he hβ ht in
/-- **The perturbed solution set near a point of the sheet**: the point is smooth and in the
support, and near it the weight is `2/24` on the sheet and `0` off it. -/
theorem g3g_near (x : TorusQ L) :
    (SH) x ∈ (MM).X.PObj.smoothSet ∧
    (SH) x ∈ EpGroupoid.supp (fun y => (g3cLam (HH) ((BR).smul (β.scale t)) (FF y) : ℚ)) ∧
    ∃ W, IsOpen W ∧ (SH) x ∈ W ∧ ∀ y ∈ W, (g3cLam (HH) ((BR).smul (β.scale t)) (FF y) : ℚ) =
      (range (SH)).indicator (fun _ => (2 / 24 : ℚ)) y := by
  have S := g3gSec L hsq hskew hδ0 hδ X N
  have hq : ∀ x, (g3cLam (HH) ((BR).smul (β.scale t)) (FF ((SH) x)) : ℚ) = 2 / 24 := fun x => by
    rw [g3f_weight L hsq hskew hδ0 hδ X N he k' δ' hβ ht ⟨x, rfl⟩]; norm_num
  refine ⟨?_, ?_, S.weight (fun y => NNRat.cast_nonneg _) hq (fun y hy =>
    (g3f_pos_iff L hsq hskew hδ0 hδ X N he k' δ' hβ ht y).1 (NNRat.cast_pos.1 hy)) x⟩
  · exact mem_iInter.2 fun m => S.smooth.mapsTo_levelSet m
      (mem_levelSet_g1wTP L x m)
  · exact lt_of_lt_of_eq (by norm_num) (hq x).symm

include he hβ ht in
/-- **The integral over the perturbed solution set of `t β b`**: given the signed weight,
`∫ ev^*α = ∮ ev^*α = (1/2) · (-(2/24)) · ∫_{E/Λ} α = -(1/24) ∫_{E/Λ} α`. -/
theorem g3g_integral {b₀ : OrthonormalBasis (Fin 2) ℝ E} {e₁ : E}
    (hw : G3gWeight L hsq hskew hδ0 hδ X N e₀ k' δ' β t b₀ e₁)
    {P : OrientedPerturbation (DB).1 1}
    (hP : P.t = g3cT (HH) ((BR).smul (β.scale t)) (by norm_num : 0 < 24))
    (hcan : IsCanonicalSolutionSet (OR) P)
    (α : ManifoldForm 𝓘(ℝ, E) (TorusQ L) 2) (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ α) :
    P.integral (g3eForm L hsq hskew hδ0 hδ X α hα) = -(1 / 24) * g1wTInt L b₀ α ∧
      P.integralEff (g3eForm L hsq hskew hδ0 hδ X α hα) = -(1 / 24) * g1wTInt L b₀ α := by
  have S := g3gSec L hsq hskew hδ0 hδ X N
  have key := g3g_integral_sheet (a := X.rep L hsq hskew hδ0 hδ k' δ')
    (OR).ha (Λ₀ := g3cLam (HH) ((BR).smul (β.scale t))) hcan
    (fun M hM => eq_g3cLam_of_mk_eq (HH) ((BR).smul (β.scale t)) (by norm_num)
      M.isScPlusMultisection ((congrArg OrientedPerturbation.t hM).trans hP))
    (g3e_isEffective (HH)) S (q := 2 / 24) (by norm_num)
    (fun x => by
      refine (congrArg (NNRat.cast (K := ℚ))
        (g3f_weight L hsq hskew hδ0 hδ X N he k' δ' hβ ht ⟨x, rfl⟩)).trans ?_
      norm_num)
    (fun y hy => (g3f_pos_iff L hsq hskew hδ0 hδ X N he k' δ' hβ ht y).1 (NNRat.cast_pos.1 hy))
    b₀ e₁ hw hα (g3eEv_smooth L hsq hskew hδ0 hδ X) (g3eEv_inv L hsq hskew hδ0 hδ X)
    (g3eEv_β L hsq hskew hδ0 hδ X) (g3eEv_eq L hsq hskew hδ0 hδ X)
  have hv : ((2 : ℕ) : ℝ)⁻¹ * -(2 / 24) * g1wTInt L b₀ α = -(1 / 24) * g1wTInt L b₀ α := by
    norm_num
  exact ⟨key.1.trans hv, key.2.trans (key.1.trans hv)⟩

end One

/-! ## 3. The value -/

variable (e₀) in
/-- **The input about the branches `t β b`**, for a cut-off function `β` around the solution set of
`∂̄_{J₀}` and `t > 0`: they are transversal, and at some point of the sheet the signed weight of its
frame `b₀ = (e, J₀ e)` is `-(2/24)`. -/
structure G3eInput (b₀ : OrthonormalBasis (Fin 2) ℝ E) : Prop where
  transv : ∀ {U : Set (g3cZ (HH))} {β : G3fFn L hsq hskew hδ0 hδ X} {t : ℝ},
    G3Cut (HH) (DB).1.solutionSet U β → 0 < t → G3cTransv ((BR).smul (β.scale t)) (VV)
  weight : ∃ e₁ : E, ∀ {U : Set (g3cZ (HH))} {β : G3fFn L hsq hskew hδ0 hδ X} {t : ℝ},
    G3Cut (HH) (DB).1.solutionSet U β → 0 < t →
      G3gWeight L hsq hskew hδ0 hδ X N e₀ k' δ' β t b₀ e₁

include he in
/-- **For `dim E = 2` the signed weight is the only input**, as the branches are transversal by
`g3Br_transv`. -/
theorem G3eInput.of_weight (hE : finrank ℝ E = 2) {b₀ : OrthonormalBasis (Fin 2) ℝ E}
    (hw : ∃ e₁ : E, ∀ {U : Set (g3cZ (HH))} {β : G3fFn L hsq hskew hδ0 hδ X} {t : ℝ},
      G3Cut (HH) (DB).1.solutionSet U β → 0 < t →
        G3gWeight L hsq hskew hδ0 hδ X N e₀ k' δ' β t b₀ e₁) :
    G3eInput L hsq hskew hδ0 hδ X N e₀ k' δ' b₀ :=
  ⟨fun hβ ht => g3Br_transv L hsq hskew hδ0 hδ X N k' δ' he hE ht.ne' hβ, hw⟩

variable {b₀ : OrthonormalBasis (Fin 2) ℝ E}

include he in
/-- **A perturbation given by the branches `t β b`** for every pair `(n, U)` which controls
compactness: it is admissible, has the canonical orientation, and the integral of every `ev^*α` over
it is `-(1/24) ∫_{E/Λ} α`. -/
theorem g3g_exists (H : G3eInput L hsq hskew hδ0 hδ X N e₀ k' δ' b₀)
    {n : g3cY (HH) → ℝ} {U : Set (g3cZ (HH))} (hcc : (DB).1.ControlsCompactness n U) :
    ∃ P : OrientedPerturbation (DB).1 1, P.IsAdmissible n U ∧ IsCanonicalSolutionSet (OR) P ∧
      ∀ (α : ManifoldForm 𝓘(ℝ, E) (TorusQ L) 2) (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ α),
        P.integral (g3eForm L hsq hskew hδ0 hδ X α hα) = -(1 / 24) * g1wTInt L b₀ α ∧
          P.integralEff (g3eForm L hsq hskew hδ0 hδ X α hα) = -(1 / 24) * g1wTInt L b₀ α := by
  obtain ⟨β, t, hβ, ht, hct⟩ := X.exists_control L hsq hskew hδ0 hδ k' δ' (BR)
    (by norm_num : 0 < 24) hcc
  obtain ⟨P, hP, ha, hc⟩ := X.exists_canonical L hsq hskew hδ0 hδ k' δ' ((BR).smul (β.scale t))
    (by norm_num) hcc (hct t ht.le le_rfl) (H.transv hβ ht) (OR)
    (g2fOr_a L hsq hskew hδ0 hδ X k' δ')
  obtain ⟨e₁, hw⟩ := H.weight
  exact ⟨P, ha, hc, fun α hα => g3g_integral L hsq hskew hδ0 hδ X N he k' δ'
    (g3f_cut_one L hsq hskew hδ0 hδ X k' δ' hβ) ht.ne' (hw hβ ht) hP hc α hα⟩

include he in
/-- **The value for all perturbations with the canonical orientation**: for every pair `(n, U)`
which controls compactness, every admissible perturbation with the canonical orientation of the
natural orientation of `∂̄_{J₀}`, and every closed smooth `2`-form `α` on `E/Λ`. -/
theorem g3g_value_canonical (H : G3eInput L hsq hskew hδ0 hδ X N e₀ k' δ' b₀)
    {n : g3cY (HH) → ℝ} {U : Set (g3cZ (HH))} (hcc : (DB).1.ControlsCompactness n U)
    {P : OrientedPerturbation (DB).1 1} (ha : P.IsAdmissible n U)
    (hc : IsCanonicalSolutionSet (OR) P) (α : ManifoldForm 𝓘(ℝ, E) (TorusQ L) 2)
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ α) (hd : ManifoldForm.extDeriv α = 0) :
    P.integral (g3eForm L hsq hskew hδ0 hδ X α hα) = -(1 / 24) * g1wTInt L b₀ α ∧
      P.integralEff (g3eForm L hsq hskew hδ0 hδ X α hα) = -(1 / 24) * g1wTInt L b₀ α := by
  obtain ⟨P₀, ha₀, hc₀, h⟩ := g3g_exists L hsq hskew hδ0 hδ X N he k' δ' H hcc
  obtain ⟨h1, h2⟩ := g3e_integral_eq_of_pairs L hsq hskew hδ0 hδ X k' δ' hcc hcc ha hc ha₀ hc₀
    (g3eForm L hsq hskew hδ0 hδ X α hα) (g3eForm_closed L hsq hskew hδ0 hδ X α hα hd)
  exact ⟨h1.trans (h α hα).1, h2.trans (h α hα).2⟩

include he in
/-- **Memoir Theorem 1.12 with the value of the integral** in genus `1`, class `0`, one marked
point, target `E/Λ` with `dim E = 2`: for every pair `(n, U)` which controls compactness there are
admissible perturbations of `∂̄_{J₀}` which inherit its natural orientation, and for each of them
and every smooth `2`-form `α` on `E/Λ`
`∫ ev^*α = ∮ ev^*α = -(1/24) ∫_{E/Λ} α`, `E/Λ` with the orientation of `b₀ = (e, J₀ e)`. -/
theorem g3g_value (hE : finrank ℝ E = 2) (H : G3eInput L hsq hskew hδ0 hδ X N e₀ k' δ' b₀)
    {n : g3cY (HH) → ℝ} {U : Set (g3cZ (HH))} (hcc : (DB).1.ControlsCompactness n U) :
    (∃ P : OrientedPerturbation (DB).1 1, P.IsAdmissible n U ∧
      IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) (OR) P) ∧
    ∀ P : OrientedPerturbation (DB).1 1, P.IsAdmissible n U →
      IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) (OR) P →
      ∀ (α : ManifoldForm 𝓘(ℝ, E) (TorusQ L) 2) (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ α),
        P.integral (g3eForm L hsq hskew hδ0 hδ X α hα) = -(1 / 24) * g1wTInt L b₀ α ∧
          P.integralEff (g3eForm L hsq hskew hδ0 hδ X α hα) = -(1 / 24) * g1wTInt L b₀ α := by
  have G := g3e_germ L hsq hskew hδ0 hδ X k' δ'
  have M := g2gMain L hsq hskew hδ0 hδ X k' δ'
  exact ⟨theorem_16_6_6_canonical_exists_all M.bump M.boundary M.compact hcc.1 hcc.2.1 hcc
      (o := OR) ⟨G.tame, G.index⟩,
    fun P ha hi α hα => g3g_value_canonical L hsq hskew hδ0 hδ X N he k' δ' H hcc ha
      hi.isCanonicalSolutionSet α hα (g3e_extDeriv_eq_zero hE L α)⟩

/-- **The value of the integral is `c`** for the form `ev^*α`: for every pair `(n, U)` which
controls compactness there are admissible perturbations of `∂̄_{J₀}` which inherit its natural
orientation, and for each of them `∫ ev^*α = ∮ ev^*α = c`. -/
def G3gValue (α : ManifoldForm 𝓘(ℝ, E) (TorusQ L) 2)
    (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ α) (c : ℝ) : Prop :=
  ∀ (n : g3cY (HH) → ℝ) (U : Set (g3cZ (HH))), (DB).1.ControlsCompactness n U →
    (∃ P : OrientedPerturbation (DB).1 1, P.IsAdmissible n U ∧
      IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) (OR) P) ∧
    ∀ P : OrientedPerturbation (DB).1 1, P.IsAdmissible n U →
      IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) (OR) P →
        P.integral (g3eForm L hsq hskew hδ0 hδ X α hα) = c ∧
          P.integralEff (g3eForm L hsq hskew hδ0 hδ X α hα) = c

include he in
/-- `g3g_value`, for one form. -/
theorem g3gValue_of (hE : finrank ℝ E = 2) (H : G3eInput L hsq hskew hδ0 hδ X N e₀ k' δ' b₀)
    {α : ManifoldForm 𝓘(ℝ, E) (TorusQ L) 2} (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ α) {c : ℝ}
    (hc : -(1 / 24) * g1wTInt L b₀ α = c) : G3gValue L hsq hskew hδ0 hδ X k' δ' α hα c := by
  subst hc
  intro n U hcc
  obtain ⟨h1, h2⟩ := g3g_value L hsq hskew hδ0 hδ X N he k' δ' hE H hcc
  exact ⟨h1, fun P ha hi => h2 P ha hi α hα⟩

end Main

/-! ## 4. The case `ℝ² / ℤ²` -/

section Std

theorem g3g_finrank_std : finrank ℝ (StdE 1) = 2 := by
  simp

/-- `(∂_x, ∂_y) = (∂_x, J₀ ∂_x)`. -/
theorem g3g_stdJ : stdJ 1 (g1wStdON 0) = g1wStdON 1 := by
  have h : ∀ i, g1wStdON i = EuclideanSpace.single ((stdIdx 1).symm i) (1 : ℝ) := fun i => by
    rw [g1wStdON, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply]
  have h0 : (stdIdx 1).symm 0 = (0, 0) := by decide
  have h1 : (stdIdx 1).symm 1 = (0, 1) := by decide
  rw [h, h, h0, h1]
  ext ⟨i, k⟩
  fin_cases i
  fin_cases k <;> simp [stdJ_apply]

/-- **The value `-1/24`** for `ℝ²/ℤ²`, `J₀(x, y) = (-y, x)` and `α = dx ∧ dy`, `∫ dx ∧ dy = 1`:
for every pair which controls compactness, admissible perturbations of `∂̄_{J₀}` with its natural
orientation exist, and the integral of `ev^*(dx ∧ dy)` over each of them is `-1/24`. -/
theorem g3g_value_std (X : G2gAux (StdE 1) nodeWeights_spec.1.le nodeWeights_spec.2.1) (N : G3Num)
    {e₀ : StdE 1} (he : e₀ ≠ 0) (k' : ℕ) (δ' : ℝ)
    (H : G3eInput (stdLattice 1) (stdJ_sq 1) (stdJ_skew 1) nodeWeights_spec.1 nodeWeights_spec.2.2
      X N e₀ k' δ' g1wStdON) :
    G3gValue (stdLattice 1) (stdJ_sq 1) (stdJ_skew 1) nodeWeights_spec.1 nodeWeights_spec.2.2
      X k' δ' g1wDxDy contMDiffForm_g1wDxDy (-(1 / 24)) :=
  g3gValue_of (stdLattice 1) (stdJ_sq 1) (stdJ_skew 1) nodeWeights_spec.1 nodeWeights_spec.2.2
    X N he k' δ' g3g_finrank_std H contMDiffForm_g1wDxDy (by rw [g1wTInt_g1wDxDy, mul_one])

end Std

end GWMemoir
