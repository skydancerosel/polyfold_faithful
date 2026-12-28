import SFT.MarkedInvariance.FormHeights
import SFT.Marked.FormSplit
import GWMemoir.P1Jc7
import Polyfold.Chapter11.EpFormsWedge

/-!
# The form `τ ∧ Ω_w(b)` with heights

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4: the comparison of the forms `Θ` and `Θ + dβ`.

On the buildings `b ⊔ c`, where `c` is a constant sphere with three marked points, let `s(z)` be the numbers of `SFT.MarkedInvariance.FormHeights` at the marked points `z` of `b`: `s = 0` far below `c`, `s = 1` far above `c`. For forms `Θ_i`, `β_i`, `η` on `Q` and a word `w` we define the form `τ ∧ Ω_w(b)` with the letters `Θ_i + d(s β_i)`, where `τ = ∑_z ev_z^*η` over the points of `c`.

* **`heightForm Θ β`** `= pr^*Θ + d(s · pr^*β)` on `ℝ × Q`; `extDeriv_heightForm`: it is closed if `Θ` is closed; **`pull_slice_heightForm`**: on the slice `s = c` it is `Θ + c dβ`.
* **`wordForm_map`**: `Ω_w` for the values `g(e_j)` is the form with the letters `g^*Θ_i`.
* `sumForm`, **`sumForm_eq`**: the sum of the pull-backs of one form by three values without numbers.
* `sphereForm R η` `= τ`; `heightWordForm R hρ Θ β w` `= Ω_w(b)`; **`sphereBlockForm`** `= τ ∧ Ω_w(b)`.
* **`sphereBlockForm_mem_epForms`**: it is sc-smooth on all buildings, also with several floors and nodes, and compatible with the morphisms; `sphereBlockClass`: its class, to which the theorem of Stokes applies; **`epFormsInftyD_sphereBlockClass`**: it is closed if `η` and all `Θ_i` are closed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.MPolyfold Polyfold.ManifoldForm Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation

noncomputable section

namespace SFT

/-! ## 1. The forms on `ℝ × Q` -/

section Forms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- `dβ` for a form `β` of degree `k - 1`; for `k = 0` this is `0`. -/
def primD : ∀ {k : ℕ}, ManifoldForm 𝓘(ℝ, E) Q (k - 1) → ManifoldForm 𝓘(ℝ, E) Q k
  | 0, _ => 0
  | _ + 1, β => ManifoldForm.extDeriv β

/-- `d(s · pr^*β)` on `ℝ × Q`, where `s` is the first coordinate. -/
def heightD : ∀ {k : ℕ}, ManifoldForm 𝓘(ℝ, E) Q (k - 1) → ManifoldForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ℝ × Q) k
  | 0, _ => 0
  | _ + 1, β => ManifoldForm.extDeriv (smulFun (fun x : ℝ × Q => x.1) (pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Prod.snd β))

/-- **The form `pr^*Θ + d(s · pr^*β)`** on `ℝ × Q`. Its pull-back by `(s, q)`, with a function `s` of the position, is `Θ + d(sβ)`. -/
def heightForm {k : ℕ} (Θ : ManifoldForm 𝓘(ℝ, E) Q k) (β : ManifoldForm 𝓘(ℝ, E) Q (k - 1)) : ManifoldForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ℝ × Q) k :=
  pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Prod.snd Θ + heightD β

variable {k : ℕ} {Θ : ManifoldForm 𝓘(ℝ, E) Q k} {β : ManifoldForm 𝓘(ℝ, E) Q (k - 1)}

theorem smooth_smul_pull {k : ℕ} {β : ManifoldForm 𝓘(ℝ, E) Q k} (hβ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ β) :
    ManifoldForm.ContMDiffForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ (smulFun (fun x : ℝ × Q => x.1) (pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Prod.snd β)) :=
  ManifoldForm.ContMDiffForm.smulFun le_rfl contMDiff_fst (SFT.ContMDiffForm.pull contMDiff_snd hβ)

theorem smooth_heightD : ∀ {k : ℕ} {β : ManifoldForm 𝓘(ℝ, E) Q (k - 1)}, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ β → ManifoldForm.ContMDiffForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ (heightD β)
  | 0, _, _ => ManifoldForm.contMDiffForm_zero_form _
  | _ + 1, _, h => ManifoldForm.ContMDiffForm.extDeriv (r := ∞) (smooth_smul_pull h)

theorem smooth_heightForm (hΘ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ Θ) (hβ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ β) :
    ManifoldForm.ContMDiffForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ (heightForm Θ β) := (SFT.ContMDiffForm.pull contMDiff_snd hΘ).add (smooth_heightD hβ)

theorem extDeriv_heightD : ∀ {k : ℕ} {β : ManifoldForm 𝓘(ℝ, E) Q (k - 1)}, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ β → ManifoldForm.extDeriv (heightD β) = 0
  | 0, _, _ => by
    have h := ManifoldForm.extDeriv_add (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (M := ℝ × Q) (k := 0) (ManifoldForm.contMDiffForm_zero_form 1) (ManifoldForm.contMDiffForm_zero_form 1)
    rw [add_zero] at h
    exact left_eq_add.1 h
  | _ + 1, _, h => ManifoldForm.extDeriv_extDeriv ((smooth_smul_pull h).of_le (by norm_cast))

/-- **`pr^*Θ + d(s · pr^*β)` is closed if `Θ` is closed.** -/
theorem extDeriv_heightForm (hΘ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ Θ) (hβ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ β) (hc : ManifoldForm.extDeriv Θ = 0) : ManifoldForm.extDeriv (heightForm Θ β) = 0 := by
  rw [heightForm, ManifoldForm.extDeriv_add ((SFT.ContMDiffForm.pull contMDiff_snd hΘ).of_le (by norm_cast)) ((smooth_heightD hβ).of_le (by norm_cast)), extDeriv_heightD hβ, add_zero]
  funext x
  rw [extDeriv_pull (hΘ.of_le (by norm_cast)) contMDiffAt_snd, hc]
  rfl

theorem extDeriv_smul_real (c : ℝ) {k : ℕ} (β : ManifoldForm 𝓘(ℝ, E) Q k) : ManifoldForm.extDeriv (smulFun (fun _ => c) β) = c • ManifoldForm.extDeriv β := by
  funext x
  change _ = c • ManifoldForm.extDeriv β x
  rw [ManifoldForm.extDeriv_apply, ManifoldForm.extDeriv_apply]
  exact extDerivWithin_smul c (ManifoldForm.chartForm 𝓘(ℝ, E) (chartAt E x) β) (by simpa using uniqueDiffWithinAt_univ)

theorem mfderiv_slice (c : ℝ) (q : Q) (v : E) : mfderiv 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun q : Q => (c, q)) q v = ((0, v) : ℝ × E) := by
  rw [mfderiv_prod_right]; rfl

theorem pull_slice_snd (c : ℝ) {k : ℕ} (Θ : ManifoldForm 𝓘(ℝ, E) Q k) : pull 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun q : Q => (c, q)) (pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Prod.snd Θ) = Θ := by
  funext q
  ext v
  rw [pull_apply, pull_apply]
  refine congrArg (Θ q) (funext fun i => ?_)
  refine (congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (Prod.snd : ℝ × Q → Q) (c, q)) (mfderiv_slice (E := E) c q (v i))).trans ?_
  rw [mfderiv_snd]; rfl

/-- **On the slice `s = c` the form is `Θ + c dβ`.** -/
theorem pull_slice_heightForm (c : ℝ) (hβ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ β) : pull 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun q : Q => (c, q)) (heightForm Θ β) = Θ + c • primD β := by
  have hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ fun q : Q => (c, q) := contMDiff_const.prodMk contMDiff_id
  refine (rfl : _ = pull 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun q : Q => (c, q)) (pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Prod.snd Θ) + pull 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun q : Q => (c, q)) (heightD β)).trans ?_
  rw [pull_slice_snd]
  congr 1
  cases k with
  | zero => funext q; ext v; simp [heightD, primD, pull_apply]
  | succ k =>
    funext q
    have h1 := extDeriv_pull (J := 𝓘(ℝ, E)) (f := fun q : Q => (c, q)) (x := q) ((smooth_smul_pull hβ).of_le (by norm_cast)) (hs q)
    refine h1.symm.trans ?_
    have h2 : pull 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun q : Q => (c, q)) (smulFun (fun x : ℝ × Q => x.1) (pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Prod.snd β)) = smulFun (fun _ => c) β := by
      funext q
      have h3 := congrFun (pull_slice_snd c β) q
      change c • pull 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun q : Q => (c, q)) (pull (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Prod.snd β) q = c • β q
      rw [h3]
    rw [h2]
    exact congrFun (extDeriv_smul_real c β) q

end Forms

/-! ## 2. The form of a word for values which are the images of others -/

section Map

universe u

variable {X Y Z : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y}
  [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {R : MPolyfold Z} {ι : Type*} {d : ι → ℕ} {m : X → Multiset Z} {m' : X → Multiset Y} {g : Z → Y}

/-- The numbering of the images of the values. -/
def Numbering.map (hg : R.IsScSmoothMap Q g) (h : ∀ y, m' y = (m y).map g) {x : X} (T : Numbering P R m x) : Numbering P Q m' x where
  U := T.U
  isOpen := T.isOpen
  mem := T.mem
  n := T.n
  e j := g ∘ T.e j
  smooth j := MPolyfold.IsScSmoothOn.comp hg (T.smooth j) (mapsTo_univ _ _)
  values y hy := by rw [h y, T.values y hy, Multiset.map_map]; rfl

theorem IsFiniteValued.map (hm : IsFiniteValued P R m) (hg : R.IsScSmoothMap Q g) (h : ∀ y, m' y = (m y).map g) : IsFiniteValued P Q m' := fun x => (hm x).map (Numbering.map hg h)

/-- **`Ω_w` for the values `g(e_j)` is the form of the letters `g^*Θ_i` for the values `e_j`.** -/
theorem wordForm_map (hm : IsFiniteValued P R m) (hm' : IsFiniteValued P Q m') (hg : R.IsScSmoothMap Q g) (h : ∀ y, m' y = (m y).map g) (Θ : ∀ i, FormFam Q (d i)) (w : List ι) :
    wordForm hm' Θ w = wordForm hm (fun i => formPullback hg (Θ i)) w := by
  funext x
  obtain ⟨T⟩ := hm (P.levelVal 1 x)
  rw [wordForm_eq hm' Θ w (T.map hg h) x T.mem, wordForm_eq hm _ w T x T.mem]
  refine congrArg (fun a : ∀ i, Fin T.n → P.tangentFiber x [⋀^Fin (d i)]→ₗ[ℝ] ℝ => altWord a w Finset.univ) (funext fun i => funext fun j => ?_)
  refine (pullOn_compOn (T.smooth j) (U := univ) hg _ subset_rfl (mapsTo_univ _ _) (Θ i) x T.mem (mem_univ _)).trans ?_
  rw [pullOn_univ]
  rfl

end Map

/-! ## 3. The sum of the pull-backs of one form -/

section Sum

universe u

variable {X N : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} [TopologicalSpace N] [T2Space N] [ParacompactSpace N] {Q : MPolyfold N} {m : X → Multiset N} {k : ℕ}

/-- The degrees of the letters `η` and `1`. -/
abbrev oneDeg (k : ℕ) : Bool → ℕ := fun b => cond b k 0

/-- The letters `η` and `1`. -/
def oneLetters (η : FormFam Q k) : ∀ b, FormFam Q (oneDeg k b)
  | true => η
  | false => formOne Q

theorem oneLetters_mem {η : FormFam Q k} (hη : η ∈ Q.scForms k) : ∀ b, oneLetters η b ∈ Q.scForms (oneDeg k b)
  | true => hη
  | false => formOne_mem_scForms

/-- **`τ = ∑_z e_z^*η`** for three values `e_z`: half the form of the word `η 1 1`, in which each `e_z^*η` occurs twice. -/
def sumForm (hm : IsFiniteValued P Q m) (η : FormFam Q k) : FormFam P k := (2 : ℝ)⁻¹ • wordForm hm (oneLetters η) [true, false, false]

/-- **`τ` is the sum of the pull-backs.** -/
theorem sumForm_eq (hm : IsFiniteValued P Q m) (η : FormFam Q k) {x₀ : X} (T : Numbering P Q m x₀) (x : P.Level 1) (hx : P.levelVal 1 x ∈ T.U) (h3 : T.n = 3) : sumForm hm η x = ∑ j, pullOn (T.smooth j) η x hx := by
  classical
  have h1 : wordForm hm (oneLetters η) [true, false, false] x = (2 : ℝ) • ∑ j, pullOn (T.smooth j) η x hx := by
    rw [wordForm_eq hm _ _ T x hx]
    refine ofAlt_injective k ?_
    have h2 := ofAlt_altWord (fun i j => pullOn (T.smooth j) (oneLetters η i) x hx) [true, false, false] Finset.univ
    refine h2.trans ?_
    have h4 : ∀ j, ofAlt (oneDeg k false) (pullOn (T.smooth j) (oneLetters η false) x hx) = 1 := fun j => (congrArg (ofAlt 0) (AlternatingMap.ext fun _ => rfl)).trans ofAlt_altOne
    have h5 : ∀ j, wordSum (fun i y => ofAlt (oneDeg k i) (pullOn (T.smooth y) (oneLetters η i) x hx)) [false, false] (Finset.univ.erase j) = 2 := fun j => by
      have h6 : ((Finset.univ : Finset (Fin T.n)).erase j).card = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, h3]
      rw [wordSum_cons, Finset.sum_congr rfl fun l hl => (?_ : _ = (1 : AltAlg (P.tangentFiber x))), Finset.sum_const, h6]
      · norm_num
      · have h7 : (((Finset.univ : Finset (Fin T.n)).erase j).erase l).card = 1 := by rw [Finset.card_erase_of_mem hl, h6]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h7
        rw [h4, one_mul, wordSum_cons, ha, Finset.sum_singleton, h4, one_mul, Finset.erase_singleton, wordSum_nil, if_pos rfl]
    rw [wordSum_cons, map_smul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h5, two_smul, mul_two]
    rfl
  change (2 : ℝ)⁻¹ • wordForm hm (oneLetters η) [true, false, false] x = _
  exact (congrArg ((2 : ℝ)⁻¹ • ·) h1).trans (inv_smul_smul₀ two_ne_zero _)

theorem extD_sumForm (hm : IsFiniteValued P Q m) {η : FormFam Q k} (hη : η ∈ Q.scForms k) (hc : extD η = 0) : extD (sumForm hm η) = 0 := by
  have h : extD (wordForm hm (oneLetters η) [true, false, false]) = 0 := extD_wordForm_eq_zero _ (oneLetters_mem hη) (fun b => by cases b; exacts [extD_formOne, hc]) hm _
  exact (extD_smul _ (wordForm_mem_scForms _ (oneLetters_mem hη) hm _)).trans ((congrArg _ h).trans (smul_zero _))

/-- The product of two closed forms is closed. -/
theorem extD_formWedge_eq_zero {l : ℕ} {a : FormFam P k} {b : FormFam P l} (ha : a ∈ P.scForms k) (hb : b ∈ P.scForms l) (ha' : extD a = 0) (hb' : extD b = 0) : extD (formWedge a b) = 0 := by
  rw [extD_formWedge (Nat.add_right_comm k 1 l) ha hb, ha', hb']
  funext x
  refine ofAlt_injective _ ?_
  refine (map_add _ _ _).trans ?_
  have h1 : ofAlt (k + l + 1) (formCast (P := P.shift) (Nat.add_right_comm k 1 l) (formWedge (0 : FormFam P.shift (k + 1)) (formLower b)) x) = 0 :=
    (ofAlt_formCast _ _ x).trans ((ofAlt_mul_ofAlt _ _).symm.trans ((congrArg (· * _) (map_zero _)).trans (zero_mul _)))
  have h2 : ofAlt (k + (l + 1)) (formWedge (formLower a) (0 : FormFam P.shift (l + 1)) x) = 0 :=
    (ofAlt_mul_ofAlt _ _).symm.trans ((congrArg (_ * ·) (map_zero _)).trans (mul_zero _))
  refine (congrArg₂ (· + ·) h1 ((map_smul _ _ _).trans ((congrArg _ h2).trans (smul_zero _)))).trans ?_
  rw [add_zero]; exact (map_zero _).symm

end Sum

/-! ## 4. The forms on the buildings with a sphere -/

section Slice

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q]

/-- The map `q ↦ (c, q)`. -/
def sliceMap (c : ℝ) (q : ULift.{1} Q) : ULift.{1} (ℝ × Q) := ULift.up (c, q.down)

theorem contMDiff_sliceMap (c : ℝ) : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ (Homeomorph.ulift.{1} ∘ sliceMap c ∘ (Homeomorph.ulift.{1} : ULift.{1} Q ≃ₜ Q).symm) :=
  (contMDiff_const.prodMk contMDiff_id : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ fun q : Q => (c, q))

theorem isScSmoothMap_sliceMap (c : ℝ) : (QPoly E Q).IsScSmoothMap (RQPoly E Q) (sliceMap c) := p1ev_isScSmoothMap_of_contMDiff _ _ (contMDiff_sliceMap c)

/-- **The pull-back of `pr^*Θ + d(s · pr^*β)` by `q ↦ (c, q)` is `Θ + c dβ`**, for the forms on the M-polyfolds. -/
theorem formPullback_sliceMap (c : ℝ) {k : ℕ} (Θ : ManifoldForm 𝓘(ℝ, E) Q k) {β : ManifoldForm 𝓘(ℝ, E) Q (k - 1)} (hβ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ β) :
    formPullback (isScSmoothMap_sliceMap c) (formFamily Homeomorph.ulift.{1} (heightForm Θ β) : FormFam (RQPoly E Q) k) = formFamily Homeomorph.ulift.{1} (Θ + c • primD β) := by
  rw [← pull_slice_heightForm c hβ]
  refine p1jc_formPullback Homeomorph.ulift.{1} Homeomorph.ulift.{1} (contMDiff_sliceMap c) (fun q => mfderiv 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun q : Q => (c, q)) q) (fun q => ?_) _ _ fun q v => rfl
  have h := (((contMDiff_sliceMap (E := E) (Q := Q) c).mdifferentiable (by simp)) q).hasMFDerivAt.2
  rw [ModelWithCorners.range_eq_univ] at h
  exact hasFDerivWithinAt_univ.1 h

end Slice

section Rep

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] {J : H.CompatibleJ} {δ : WeightSequence J}
  [CompactSpace Q] [HasProperEmbedding E Q] (R : CRRep δ) {ρ : ℝ → ℝ} (hρ : IsRise ρ)

section Tau

variable {k : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η)

/-- **`τ = ∑_z ev_z^*η`** over the three marked points `z` of the sphere; it is `0` at the buildings without a sphere. -/
def sphereForm : FormFam R.S.A.X.PObj k := sumForm (isFiniteValued_sphereValues R) (formFamily Homeomorph.ulift.{1} η)

include hη in
theorem sphereForm_mem_epForms : sphereForm R η ∈ R.S.A.baseEP.X.epForms k :=
  (R.S.A.baseEP.X.epForms k).smul_mem _ (wordForm_mem_epForms (A := R.S.A.baseEP) (isFiniteValued_sphereValues R) (sphereValues_src_eq_tgt R) _ (oneLetters_mem (formFamily_mem_scForms _ hη)) [true, false, false])

include hη in
theorem extD_sphereForm (hc : ManifoldForm.extDeriv η = 0) : extD (sphereForm R η) = 0 := extD_sumForm _ (formFamily_mem_scForms _ hη) (extD_formFamily_eq_zero _ hη hc)

end Tau

variable {ι : Type*} {d : ι → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i))

/-- **`Ω_w(b)` with heights**: the form of the word `w` with the letters `Θ_i + d(s β_i)`, over the marked points which do not lie on the sphere; `s(z)` is the number `Building.markHeight ρ`. -/
def heightWordForm (w : List ι) : FormFam R.S.A.X.PObj (wordDeg d w) := wordForm (isFiniteValued_blockValues R hρ) (fun i => formFamily Homeomorph.ulift.{1} (heightForm (Θ i) (β i))) w

include hΘ hβ in
theorem heightLetters_mem (i : ι) : (formFamily Homeomorph.ulift.{1} (heightForm (Θ i) (β i)) : FormFam (RQPoly E Q) (d i)) ∈ (RQPoly E Q).scForms (d i) := formFamily_mem_scForms _ (smooth_heightForm (hΘ i) (hβ i))

include hΘ hβ in
theorem heightWordForm_mem_epForms (w : List ι) : heightWordForm R hρ Θ β w ∈ R.S.A.baseEP.X.epForms (wordDeg d w) :=
  wordForm_mem_epForms (A := R.S.A.baseEP) (isFiniteValued_blockValues R hρ) (blockValues_src_eq_tgt ρ R) _ (heightLetters_mem Θ β hΘ hβ) w

include hΘ hβ in
theorem extD_heightWordForm (hc : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) (w : List ι) : extD (heightWordForm R hρ Θ β w) = 0 :=
  extD_wordForm_eq_zero _ (heightLetters_mem Θ β hΘ hβ) (fun i => extD_formFamily_eq_zero _ (smooth_heightForm (hΘ i) (hβ i)) (extDeriv_heightForm (hΘ i) (hβ i) (hc i))) _ w

variable {k : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η)

/-- **The form `τ ∧ Ω_w(b)`** on the buildings `b ⊔ c` with a sphere `c`, with the form of the sphere in front. -/
def sphereBlockForm (w : List ι) : FormFam R.S.A.X.PObj (k + wordDeg d w) := formWedge (sphereForm R η) (heightWordForm R hρ Θ β w)

include hΘ hβ hη in
/-- **`τ ∧ Ω_w(b)` is an sc-differential form on the ep-groupoid of the buildings**: it is sc-smooth, also at the buildings with several floors and nodes, and compatible with the morphisms. -/
theorem sphereBlockForm_mem_epForms (w : List ι) : sphereBlockForm R hρ Θ β η w ∈ R.S.A.baseEP.X.epForms (k + wordDeg d w) :=
  R.S.A.baseEP.X.formWedge_mem_epForms (sphereForm_mem_epForms R η hη) (heightWordForm_mem_epForms R hρ Θ β hΘ hβ w)

/-- **The class of `τ ∧ Ω_w(b)`** in the forms to which the theorem of Stokes applies. -/
def sphereBlockClass (w : List ι) : R.S.A.baseEP.epFormsInfty (k + wordDeg d w) :=
  R.S.A.baseEP.epFormsInftyOf (k + wordDeg d w) 0 ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩

include hΘ hβ hη in
theorem extD_sphereBlockForm (hc : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) (hcη : ManifoldForm.extDeriv η = 0) (w : List ι) : extD (sphereBlockForm R hρ Θ β η w) = 0 := by
  exact extD_formWedge_eq_zero (sphereForm_mem_epForms R η hη).1 (heightWordForm_mem_epForms R hρ Θ β hΘ hβ w).1 (extD_sphereForm R η hη hcη) (extD_heightWordForm R hρ Θ β hΘ hβ hc w)

/-- **`τ ∧ Ω_w(b)` is closed** if `η` and all `Θ_i` are closed. -/
theorem epFormsInftyD_sphereBlockClass (hc : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) (hcη : ManifoldForm.extDeriv η = 0) (w : List ι) : R.S.A.baseEP.epFormsInftyD _ (sphereBlockClass R hρ Θ β hΘ hβ η hη w) = 0 := by
  refine (R.S.A.baseEP.epFormsInftyD_of _ 0 _).trans ((congrArg (R.S.A.baseEP.epFormsInftyOf _ 1) (Subtype.ext ?_)).trans (map_zero _))
  exact extD_sphereBlockForm R hρ Θ β hΘ hβ η hη hc hcη w

end Rep

end SFT
