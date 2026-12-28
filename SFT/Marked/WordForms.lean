import SFT.Marked.AltWord
import SFT.Marked.TangentNumbering
import Polyfold.Chapter9.EpForms
import Polyfold.Chapter11.FormDescent

/-!
Eliashberg–Givental–Hofer, *Introduction to symplectic field theory* (GAFA 2000, Special volume), 1.7, 2.2 and 2.3;
Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §4.4 and Definition 8.2.1.

# The forms `Ω_w = ∑_σ ev_{σ(1)}^*Θ_{i₁} ∧ … ∧ ev_{σ(r)}^*Θ_{i_r}` for finitely many unnumbered values

Let `m` assign to each point of an M-polyfold `X` a finite multiset of points of an M-polyfold `N`, which near each point is
`{e₁(y), …, e_n(y)}` for sc-smooth maps `e_j` (`Numbering`, `IsFiniteValued`). Let `Θ_i` be sc-differential forms of degree `d i` on
`N`, and `w = i₁ … i_r` a word.

* **`wordForm hm Θ w`** `= Ω_w`, the sum over all bijections `σ` from `{1, …, r}` onto the numbers `{1, …, n}` (`Numbering.form`,
  `altWord`); it does not depend on the numbering (**`Numbering.form_eq`**).
* `wordForm_mem_scForms`: it is an sc-differential form. **`wordForm_comp`**: `f^*Ω_w` is the form of `m ∘ f`.
  **`wordForm_mem_epForms`**: on an ep-groupoid, for `m` with equal values at the two ends of each morphism, `Ω_w` is compatible with
  the morphisms.
* **`extD_wordForm`**: `dΩ_w = ∑_j ± Ω_{w_j}`, where in `w_j` the letter `Θ_{i_j}` is replaced by `dΘ_{i_j}`;
  `extD_wordForm_eq_zero`: `dΩ_w = 0` for closed `Θ_i`.
* `wordForm_eq_zero_of_card`, `wordForm_swap`, **`wordForm_eq_zero_of_odd`**: the value `0` if the number of letters is not the number of
  values, the sign for the exchange of two neighbours, the value `0` if a letter of odd degree occurs twice.
* **`wordForm_add`**: for `m = m₁ + m₂` the form is `∑ ± Ω_{w'}(m₁) ∧ Ω_{w''}(m₂)` over all splittings of `w` in two subwords.
* **`wordForm_eq_zero_of_null`**: `Ω_w` vanishes on a subspace of dimension `≤ deg w` which contains a vector `v ≠ 0` with
  `Te_j(v) = 0` for all `j`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Polyfold Polyfold.MPolyfold

noncomputable section

namespace SFT

variable {X X' N : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}
  [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {P' : MPolyfold X'}
  [TopologicalSpace N] [T2Space N] [ParacompactSpace N] {Q : MPolyfold N}

/-- The families of alternating `k`-forms on the tangent spaces of an M-polyfold. -/
abbrev FormFam {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (P : MPolyfold X) (k : ℕ) := ∀ x : P.Level 1, P.tangentFiber x [⋀^Fin k]→ₗ[ℝ] ℝ

/-! ## 1. The pull-back at one point -/

section PullOn

variable {f g : X → N} {U U' : Set X} {k : ℕ}

/-- The pull-back of a form by a map which is sc-smooth near `x`, at the point `x`. -/
def pullOn (hf : P.IsScSmoothOn Q f U) (θ : FormFam Q k) (x : P.Level 1) (hx : P.levelVal 1 x ∈ U) : P.tangentFiber x [⋀^Fin k]→ₗ[ℝ] ℝ :=
  (θ (Q.levelMk 1 _ (hf.mapsTo_levelSet 1 ⟨hx, levelVal_mem x⟩))).compLinearMap (tangentMapOnCLM hf hx (levelVal_levelMk _ _ _).symm : P.tangentFiber x →ₗ[ℝ] _)

theorem pullOn_congr (hf : P.IsScSmoothOn Q f U) (hg : P.IsScSmoothOn Q g U') (θ : FormFam Q k) {x : P.Level 1} (hx : P.levelVal 1 x ∈ U) (hx' : P.levelVal 1 x ∈ U')
    (h : f (P.levelVal 1 x) = g (P.levelVal 1 x)) (hT : ∀ α ∈ P.tangentFiber x, tangentMapOn hf α = tangentMapOn hg α) : pullOn hf θ x hx = pullOn hg θ x hx' := by
  ext α
  refine altFamily_congr θ (level_ext (by rw [levelVal_levelMk, levelVal_levelMk, h])) _ _ fun i => ?_
  exact (tangentMapOnCLM_apply _ _ _ _).trans ((hT _ (α i).2).trans (tangentMapOnCLM_apply _ _ _ _).symm)

theorem pullOn_univ (hf : P.IsScSmoothMap Q f) (θ : FormFam Q k) (x : P.Level 1) : pullOn (U := univ) hf θ x (mem_univ _) = formPullback hf θ x := by
  ext α
  have h : Q.levelMk 1 _ (IsScSmoothOn.mapsTo_levelSet hf 1 ⟨mem_univ _, levelVal_mem x⟩) = liftLevelOneMap hf x := level_ext (levelVal_levelMk _ _ _)
  refine altFamily_congr θ h _ _ fun i => ?_
  exact (tangentMapOnCLM_apply _ _ _ _).trans ((congrFun (tangentMapOn_univ hf) _).trans (coe_tangentFiberMap_apply hf (α i)).symm)

/-- `(g ∘ f)^* = f^* ∘ g^*` at one point. -/
theorem pullOn_comp {f : X' → X} {g : X → N} (hf : P'.IsScSmoothMap P f) (hg : P.IsScSmoothOn Q g U) (hgf : P'.IsScSmoothOn Q (g ∘ f) (f ⁻¹' U)) (θ : FormFam Q k) (x : P'.Level 1)
    (hx : P'.levelVal 1 x ∈ f ⁻¹' U) : pullOn hgf θ x hx = (pullOn hg θ (liftLevelOneMap hf x) hx).compLinearMap (tangentFiberMap hf x : P'.tangentFiber x →ₗ[ℝ] _) := by
  ext α
  refine altFamily_congr θ (level_ext (by rw [levelVal_levelMk, levelVal_levelMk]; rfl)) _ _ fun i => ?_
  have hα : (α i).1 ∈ P'.tangentPreimage (f ⁻¹' U) := by
    rw [mem_tangentPreimage, tangentProj_eq_of_mem_fiber (α i).2]; exact hx
  have hf' : P'.IsScSmoothOn P f (f ⁻¹' U) := IsScSmoothOn.mono hf hgf.isOpen (subset_univ _)
  refine (tangentMapOnCLM_apply _ _ _ _).trans (((tangentMapOn_comp hg hf' (fun _ h => h) hα).trans ?_).trans (tangentMapOnCLM_apply _ _ _ _).symm)
  exact congrArg (tangentMapOn hg) ((tangentMapOn_eq_tangentMap hf hf' hα).trans (coe_tangentFiberMap_apply hf (α i)).symm)

end PullOn

/-! ## 2. Finitely many values without numbers -/

/-- **A local numbering** near `x` of the finitely many values `m`. -/
structure Numbering (P : MPolyfold X) (Q : MPolyfold N) (m : X → Multiset N) (x : X) where
  U : Set X
  isOpen : IsOpen U
  mem : x ∈ U
  n : ℕ
  e : Fin n → X → N
  smooth : ∀ j, P.IsScSmoothOn Q (e j) U
  values : ∀ y ∈ U, m y = Finset.univ.val.map fun j => e j y

/-- **`m` consists of finitely many sc-smooth values**: there are local numberings. -/
def IsFiniteValued (P : MPolyfold X) (Q : MPolyfold N) (m : X → Multiset N) : Prop := ∀ x, Nonempty (Numbering P Q m x)

theorem exists_perm_of_map_eq {n : ℕ} {N : Type*} {a b : Fin n → N} (h : (Finset.univ.val.map a : Multiset N) = Finset.univ.val.map b) : ∃ τ : Equiv.Perm (Fin n), ∀ j, a j = b (τ j) := by
  classical
  have h1 : ∀ q, Nonempty ({j // a j = q} ≃ {j // b j = q}) := fun q => by
    refine Fintype.card_eq.1 ?_
    have h2 := congrArg (Multiset.count q) h
    rw [Multiset.count_map, Multiset.count_map] at h2
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card, Finset.filter, eq_comm] using h2
  exact ⟨Equiv.ofFiberEquiv fun q => (h1 q).some, fun j => (Equiv.ofFiberEquiv_map (fun q => (h1 q).some) j).symm⟩

section WordForm

variable {m : X → Multiset N} {ι : Type*} {d : ι → ℕ}

/-- **`Ω_w` at the point `x`, computed with a numbering.** -/
def Numbering.form {x₀ : X} (T : Numbering P Q m x₀) (Θ : ∀ i, FormFam Q (d i)) (w : List ι) (x : P.Level 1) (hx : P.levelVal 1 x ∈ T.U) :
    P.tangentFiber x [⋀^Fin (wordDeg d w)]→ₗ[ℝ] ℝ := altWord (fun i j => pullOn (T.smooth j) (Θ i) x hx) w Finset.univ

/-- **`Ω_w` does not depend on the numbering.** -/
theorem Numbering.form_eq {x₀ x₁ : X} (T : Numbering P Q m x₀) (T' : Numbering P Q m x₁) (Θ : ∀ i, FormFam Q (d i)) (w : List ι) (x : P.Level 1)
    (hx : P.levelVal 1 x ∈ T.U) (hx' : P.levelVal 1 x ∈ T'.U) : T.form Θ w x hx = T'.form Θ w x hx' := by
  obtain ⟨U, hU, h0, n, e, he, hv⟩ := T
  obtain ⟨U', hU', h0', n', e', he', hv'⟩ := T'
  obtain rfl : n = n' := by
    have h := congrArg Multiset.card ((hv _ hx).symm.trans (hv' _ hx'))
    simpa using h
  have hW := hU.inter hU'
  have he1 : ∀ j, P.IsScSmoothOn Q (e j) (U ∩ U') := fun j => (he j).mono hW inter_subset_left
  have he2 : ∀ j, P.IsScSmoothOn Q (e' j) (U ∩ U') := fun j => (he' j).mono hW inter_subset_right
  obtain ⟨τ, h1, h2⟩ := exists_perm_tangentMapOn he1 he2 (fun y hy => exists_perm_of_map_eq ((hv y hy.1).symm.trans (hv' y hy.2))) (x := x) ⟨hx, hx'⟩ hW
  refine Eq.trans ?_ (altWord_univ_equiv (fun i j => pullOn (he' j) (Θ i) x hx') τ w).symm
  refine congrArg (fun a : ∀ i, Fin n → P.tangentFiber x [⋀^Fin (d i)]→ₗ[ℝ] ℝ => altWord a w Finset.univ) (funext fun i => funext fun j => ?_)
  refine pullOn_congr _ _ _ _ _ (h1 j) fun α hα => ?_
  have hα' : α ∈ P.tangentPreimage (U ∩ U') := by
    rw [mem_tangentPreimage, tangentProj_eq_of_mem_fiber hα]; exact ⟨hx, hx'⟩
  exact (tangentMapOn_mono (he j) hW inter_subset_left hα').symm.trans ((h2 j α hα).trans (tangentMapOn_mono (he' (τ j)) hW inter_subset_right hα'))

/-- **The form `Ω_w = ∑_σ ev_{σ(1)}^*Θ_{i₁} ∧ … ∧ ev_{σ(r)}^*Θ_{i_r}`** of a word `w = i₁ … i_r`, for finitely many values without
numbers. -/
def wordForm (hm : IsFiniteValued P Q m) (Θ : ∀ i, FormFam Q (d i)) (w : List ι) : FormFam P (wordDeg d w) := fun x =>
  (hm (P.levelVal 1 x)).some.form Θ w x (hm (P.levelVal 1 x)).some.mem

theorem wordForm_eq (hm : IsFiniteValued P Q m) (Θ : ∀ i, FormFam Q (d i)) (w : List ι) {x₀ : X} (T : Numbering P Q m x₀) (x : P.Level 1) (hx : P.levelVal 1 x ∈ T.U) :
    wordForm hm Θ w x = T.form Θ w x hx := Numbering.form_eq _ _ _ _ _ _ _

/-- The values along a map. -/
def Numbering.comp {f : X' → X} (hf : P'.IsScSmoothMap P f) {x : X'} (T : Numbering P Q m (f x)) : Numbering P' Q (m ∘ f) x where
  U := f ⁻¹' T.U
  isOpen := T.isOpen.preimage (continuousOn_univ.1 hf.continuousOn)
  mem := T.mem
  n := T.n
  e j := T.e j ∘ f
  smooth j := (T.smooth j).comp (IsScSmoothOn.mono hf (T.isOpen.preimage (continuousOn_univ.1 hf.continuousOn)) (subset_univ _)) fun _ h => h
  values y hy := T.values (f y) hy

theorem IsFiniteValued.comp {f : X' → X} (hm : IsFiniteValued P Q m) (hf : P'.IsScSmoothMap P f) : IsFiniteValued P' Q (m ∘ f) := fun x =>
  (hm (f x)).map (Numbering.comp hf)

/-- **`f^*Ω_w` is the form of the values `m ∘ f`.** -/
theorem wordForm_comp (hm : IsFiniteValued P Q m) {f : X' → X} (hf : P'.IsScSmoothMap P f) (Θ : ∀ i, FormFam Q (d i)) (w : List ι) :
    wordForm (hm.comp hf) Θ w = formPullback hf (wordForm hm Θ w) := by
  funext x
  obtain ⟨T⟩ := hm (f (P'.levelVal 1 x))
  rw [wordForm_eq _ Θ w (T.comp hf) x T.mem]
  change _ = (wordForm hm Θ w (liftLevelOneMap hf x)).compLinearMap (tangentFiberMap hf x : P'.tangentFiber x →ₗ[ℝ] _)
  rw [wordForm_eq hm Θ w T (liftLevelOneMap hf x) T.mem]
  refine Eq.trans ?_ (altWord_compLinearMap _ _ w Finset.univ).symm
  exact congrArg (fun a : ∀ i, Fin T.n → P'.tangentFiber x [⋀^Fin (d i)]→ₗ[ℝ] ℝ => altWord a w Finset.univ)
    (funext fun i => funext fun j => pullOn_comp hf (T.smooth j) _ (Θ i) x T.mem)

theorem wordForm_congr {m' : X → Multiset N} (hm : IsFiniteValued P Q m) (hm' : IsFiniteValued P Q m') (h : m = m') (Θ : ∀ i, FormFam Q (d i)) (w : List ι) :
    wordForm hm Θ w = wordForm hm' Θ w := by
  subst h; rfl

/-! ## 3. Global numberings -/

/-- `Ω_w` for values `e₁, …, e_n` which are numbered on the whole space. -/
def numForm {n : ℕ} {e : Fin n → X → N} (he : ∀ j, P.IsScSmoothMap Q (e j)) (Θ : ∀ i, FormFam Q (d i)) (w : List ι) (S : Finset (Fin n)) : FormFam P (wordDeg d w) := fun x =>
  altWord (fun i j => formPullback (he j) (Θ i) x) w S

variable {n : ℕ} {e : Fin n → X → N} (he : ∀ j, P.IsScSmoothMap Q (e j)) (Θ : ∀ i, FormFam Q (d i))

/-- A numbering on the whole space. -/
def Numbering.ofGlobal (x : X) : Numbering P Q (fun y => Finset.univ.val.map fun j => e j y) x where
  U := univ
  isOpen := isOpen_univ
  mem := mem_univ _
  n := n
  e := e
  smooth := he
  values _ _ := rfl

theorem wordForm_eq_numForm (hm : IsFiniteValued P Q m) (h : ∀ y, m y = Finset.univ.val.map fun j => e j y) (w : List ι) : wordForm hm Θ w = numForm he Θ w Finset.univ := by
  obtain rfl : m = fun y => Finset.univ.val.map fun j => e j y := funext h
  funext x
  rw [wordForm_eq hm Θ w (Numbering.ofGlobal he (P.levelVal 1 x)) x (mem_univ _)]
  exact congrArg (fun a : ∀ i, Fin n → P.tangentFiber x [⋀^Fin (d i)]→ₗ[ℝ] ℝ => altWord a w Finset.univ) (funext fun i => funext fun j => pullOn_univ (he j) (Θ i) x)

theorem numForm_cons (i : ι) (w : List ι) (S : Finset (Fin n)) : numForm he Θ (i :: w) S = ∑ j ∈ S, formWedge (formPullback (he j) (Θ i)) (numForm he Θ w (S.erase j)) := by
  funext x
  rw [Finset.sum_apply]
  rfl

variable (hΘ : ∀ i, Θ i ∈ Q.scForms (d i))
include hΘ

theorem numForm_mem_scForms : ∀ (w : List ι) (S : Finset (Fin n)), numForm he Θ w S ∈ P.scForms (wordDeg d w)
  | [], S => by
    by_cases h : S = ∅
    · have h1 : numForm he Θ [] S = formOne P := funext fun x => if_pos h
      rw [h1]; exact formOne_mem_scForms
    · have h1 : numForm he Θ [] S = 0 := funext fun x => if_neg h
      rw [h1]; exact (P.scForms 0).zero_mem
  | i :: w, S => by
    rw [numForm_cons]
    exact (P.scForms _).sum_mem fun j _ => formWedge_mem_scForms (formPullback_mem_scForms _ (hΘ i)) (numForm_mem_scForms w _)

/-- `Ω_w` on an open set with a numbering. -/
theorem formRestrict_wordForm (hm : IsFiniteValued P Q m) {x₀ : X} (T : Numbering P Q m x₀) (w : List ι) [Nonempty T.U] [ParacompactSpace T.U] :
    formRestrict T.isOpen (wordForm hm Θ w) = numForm (fun j => (T.smooth j).comp (isScSmoothMap_subtypeVal T.isOpen) fun v _ => v.2) Θ w Finset.univ :=
  (wordForm_comp hm (isScSmoothMap_subtypeVal T.isOpen) Θ w).symm.trans (wordForm_eq_numForm _ Θ _ (fun y : T.U => T.values y.1 y.2) w)

/-- **`Ω_w` is an sc-differential form.** -/
theorem wordForm_mem_scForms (hm : IsFiniteValued P Q m) (w : List ι) : wordForm hm Θ w ∈ P.scForms (wordDeg d w) := by
  refine isScForm_of_cover _ fun x => ?_
  obtain ⟨T⟩ := hm (P.levelVal 1 x)
  have : Nonempty T.U := ⟨⟨_, T.mem⟩⟩
  have : ParacompactSpace T.U := P.paracompactSpace_subtype T.U
  obtain ⟨φ, hφ, hxφ⟩ := P.exists_isChart_mem_source (P.levelVal 1 x)
  refine ⟨φ.restrict (s := φ.source ∩ T.U) inter_subset_left (φ.isOpen_source.inter T.isOpen), MPolyfold.IsChart.restrict P hφ _ _, ⟨hxφ, T.mem⟩,
    isChartScSmooth_of_formRestrict T.isOpen ?_ (MPolyfold.IsChart.restrict P hφ _ _) inter_subset_right⟩
  rw [formRestrict_wordForm Θ hΘ hm T w]
  exact numForm_mem_scForms _ Θ hΘ w _

end WordForm

/-! ## 4. The exterior derivative -/

section ExtD

theorem ofAlt_formCast {k k' : ℕ} (h : k = k') (ω : FormFam P k) (x : P.Level 1) : ofAlt k' (formCast h ω x) = ofAlt k (ω x) := ofAlt_domDomCongr h _

theorem extD_formOne : extD (formOne P) = 0 := by
  have h := extD_formWedge (P := P) (k := 0) (l := 0) rfl (formOne_mem_scForms (P := P)) formOne_mem_scForms
  have h1 : formWedge (formOne P) (formOne P) = formOne P := formWedge_formOne _
  rw [h1, formLower_formOne] at h
  funext x
  refine ofAlt_injective 1 ?_
  have h2 : ofAlt 1 (extD (formOne P) x) = ofAlt 1 (extD (formOne P) x) + ofAlt 1 (extD (formOne P) x) := by
    nth_rewrite 1 [h]
    change ofAlt 1 ((altWedge (extD (formOne P) x) altOne).domDomCongr (finCongr rfl) + (-1 : ℝ) ^ 0 • altWedge altOne (extD (formOne P) x)) = _
    rw [map_add, pow_zero, one_smul]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact (ofAlt_mul_ofAlt _ _).symm.trans ((congrArg (_ * ·) ofAlt_altOne).trans (mul_one _))
    · exact (ofAlt_mul_ofAlt (k := 0) (l := 1) _ _).symm.trans ((congrArg (· * _) ofAlt_altOne).trans (one_mul _))
  have h3 : ofAlt 1 (extD (formOne P) x + extD (formOne P) x) = ofAlt 1 (extD (formOne P) x) := (map_add _ _ _).trans h2.symm
  have h4 := ofAlt_injective 1 h3
  rw [add_eq_left] at h4
  rw [h4]; rfl

theorem extD_zero' {k : ℕ} : extD (0 : FormFam P k) = 0 := by
  have h := extD_smul (0 : ℝ) (P := P) (k := k) (ω := 0) ((P.scForms k).zero_mem)
  rwa [zero_smul, zero_smul] at h

theorem extD_finsetSum {k : ℕ} {T : Type*} (s : Finset T) (ω : T → FormFam P k) (h : ∀ t, ω t ∈ P.scForms k) : extD (∑ t ∈ s, ω t) = ∑ t ∈ s, extD (ω t) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact extD_zero'
  | cons t s ht ih => rw [Finset.sum_cons, Finset.sum_cons, extD_add (h t) ((P.scForms k).sum_mem fun t _ => h t), ih]

variable {ι : Type*} {d : ι → ℕ} {n : ℕ} {e : Fin n → X → N} (he : ∀ j, P.IsScSmoothMap Q (e j)) (Θ : ∀ i, FormFam Q (d i)) (hΘ : ∀ i, Θ i ∈ Q.scForms (d i))

include hΘ in
theorem ofAlt_extD_numForm (x : P.shift.Level 1) : ∀ (w : List ι) (S : Finset (Fin n)), ofAlt (wordDeg d w + 1) (extD (numForm he Θ w S) x) =
    wordSumD d (fun i j => ofAlt (d i) (formLower (formPullback (he j) (Θ i)) x)) (fun i j => ofAlt (d i + 1) (extD (formPullback (he j) (Θ i)) x)) w S
  | [], S => by
    have h1 : extD (numForm he Θ [] S) = 0 := by
      by_cases h : S = ∅
      · have h1 : numForm he Θ [] S = formOne P := funext fun x => if_pos h
        exact (congrArg extD h1).trans extD_formOne
      · have h1 : numForm he Θ [] S = 0 := funext fun x => if_neg h
        exact (congrArg extD h1).trans extD_zero'
    rw [h1]; exact map_zero _
  | i :: w, S => by
    have hw : ∀ j, formPullback (he j) (Θ i) ∈ P.scForms (d i) := fun j => formPullback_mem_scForms _ (hΘ i)
    have hw' : ∀ j, numForm he Θ w (S.erase j) ∈ P.scForms (wordDeg d w) := fun j => numForm_mem_scForms he Θ hΘ w _
    have h1 : extD (numForm he Θ (i :: w) S) = ∑ j ∈ S, extD (formWedge (formPullback (he j) (Θ i)) (numForm he Θ w (S.erase j))) :=
      (congrArg extD (numForm_cons he Θ i w S)).trans (extD_finsetSum S _ fun j => formWedge_mem_scForms (hw j) (hw' j))
    rw [h1, Finset.sum_apply, wordSumD]
    refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [extD_formWedge (Nat.add_right_comm (d i) 1 (wordDeg d w)) (hw j) (hw' j)]
    refine (map_add _ _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · refine (ofAlt_formCast (P := P.shift) (Nat.add_right_comm (d i) 1 (wordDeg d w)) _ x).trans ((ofAlt_mul_ofAlt _ _).symm.trans (congrArg (_ * ·) ?_))
      refine (congrArg (ofAlt (wordDeg d w)) (altWord_compLinearMap _ _ w (S.erase j))).trans (ofAlt_altWord _ w _)
    · refine (map_smul _ _ _).trans (congrArg _ ((ofAlt_mul_ofAlt _ _).symm.trans (congrArg (_ * ·) (ofAlt_extD_numForm x w _))))

/-- The degrees of the letters `Θ_i` and `dΘ_i`. -/
abbrev dExt (d : ι → ℕ) : ι ⊕ ι → ℕ := Sum.elim d fun i => d i + 1

theorem wordDeg_replaceAt : ∀ (w : List ι) (j : Fin w.length), wordDeg (dExt d) (replaceAt w j) = wordDeg d w + 1
  | [], j => j.elim0
  | i :: w, j => by
    have h1 : ∀ w : List ι, wordDeg (dExt d) (w.map Sum.inl) = wordDeg d w := fun w => by
      simp only [wordDeg, List.map_map]; rfl
    refine Fin.cases ?_ (fun j => ?_) j
    · change (d i + 1) + wordDeg (dExt d) (w.map Sum.inl) = d i + wordDeg d w + 1
      rw [h1]; omega
    · change d i + wordDeg (dExt d) (replaceAt w j) = d i + wordDeg d w + 1
      rw [wordDeg_replaceAt w j]; omega

/-- The letters `Θ_i` and their partners `Θ'_i`, `= dΘ_i` in the applications. -/
def famExt (Θ : ∀ i, FormFam Q (d i)) (Θ' : ∀ i, FormFam Q (d i + 1)) : ∀ s : ι ⊕ ι, FormFam Q (dExt d s)
  | Sum.inl i => Θ i
  | Sum.inr i => Θ' i

variable (Θ' : ∀ i, FormFam Q (d i + 1)) (hd : ∀ i, extD (Θ i) = formLower (Θ' i))

include hΘ hd in
theorem extD_numForm (w : List ι) (S : Finset (Fin n)) : extD (numForm he Θ w S) =
    ∑ j : Fin w.length, (-1 : ℝ) ^ wordDeg d (w.take j) • formLower (formCast (wordDeg_replaceAt w j) (numForm he (famExt Θ Θ') (replaceAt w j) S)) := by
  funext x
  refine ofAlt_injective _ ?_
  rw [ofAlt_extD_numForm he Θ hΘ x w S, wordSumD_eq_sum, Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (map_sum _ _ _).symm
  refine Eq.trans (congrArg _ ?_) (map_smul _ _ _).symm
  have h1 : ofAlt (wordDeg d w + 1) (formLower (formCast (wordDeg_replaceAt w j) (numForm he (famExt Θ Θ') (replaceAt w j) S)) x) =
      ofAlt (wordDeg (dExt d) (replaceAt w j)) (formLower (numForm he (famExt Θ Θ') (replaceAt w j) S) x) :=
    ofAlt_formCast (P := P.shift) (wordDeg_replaceAt w j) (formLower (numForm he (famExt Θ Θ') (replaceAt w j) S)) x
  refine Eq.trans ?_ (h1.trans ((congrArg (ofAlt _) (altWord_compLinearMap _ _ (replaceAt w j) S)).trans (ofAlt_altWord _ _ _))).symm
  refine congrArg (fun a : ι ⊕ ι → Fin n → AltAlg (P.shift.tangentFiber x) => wordSum a (replaceAt w j) S) (funext fun s => funext fun l => ?_)
  rcases s with i | i
  · rfl
  · change ofAlt (d i + 1) (extD (formPullback (he l) (Θ i)) x) = ofAlt (d i + 1) (formLower (formPullback (he l) (Θ' i)) x)
    rw [extD_formPullback (he l) (hΘ i), hd i, formLower_formPullback (he l) (fun _ => rfl)]

/-- Two families with the same pull-back by a local sc-diffeomorphism agree over the points of its image. -/
theorem eq_of_formPullback_eq {X Y : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : MPolyfold X} {Q : MPolyfold Y}
    {q : X → Y} {k : ℕ} (hq : P.IsLocalScDiffeo Q q) (hq' : P.IsScSmoothMap Q q) {τ τ' : FormFam Q k} (h : formPullback hq' τ = formPullback hq' τ')
    (x : P.Level 1) (y : Q.Level 1) (hxy : q (P.levelVal 1 x) = Q.levelVal 1 y) : τ y = τ' y := by
  ext β
  have h1 := fun i => hq.tangentFiber_subset_image x y hxy (β i).2
  choose a ha hab using h1
  rw [← formPullback_eq hq' τ (fun i => ⟨a i, ha i⟩) hxy β hab, ← formPullback_eq hq' τ' (fun i => ⟨a i, ha i⟩) hxy β hab, h]

variable {m : X → Multiset N}

include hΘ hd in
/-- **The exterior derivative**: `dΩ_w = ∑_j (-1)^{d(i₁) + ⋯ + d(i_{j-1})} Ω_{w_j}`, where in `w_j` the letter `Θ_{i_j}` is replaced by
`Θ'_{i_j} = dΘ_{i_j}`. As in the text, `d` of a form on `X` is a form on `X¹`, and a form on `X` is read as a form on `X¹` by
`formLower`. -/
theorem extD_wordForm (hm : IsFiniteValued P Q m) (w : List ι) : extD (wordForm hm Θ w) =
    ∑ j : Fin w.length, (-1 : ℝ) ^ wordDeg d (w.take j) • formLower (formCast (wordDeg_replaceAt w j) (wordForm hm (famExt Θ Θ') (replaceAt w j))) := by
  funext x
  obtain ⟨T⟩ := hm (P.levelVal 1 (P.shift.levelVal 1 x))
  have : Nonempty T.U := ⟨⟨_, T.mem⟩⟩
  have : ParacompactSpace T.U := P.paracompactSpace_subtype T.U
  have hq := isLocalScDiffeo_subtypeVal (P := P) T.isOpen
  have hq0 := isScSmoothMap_subtypeVal (P := P) T.isOpen
  have hq1 : (P.restrictOpen T.isOpen).shift.IsLocalScDiffeo P.shift (liftLevelOneMap hq0) := hq.levelOne
  -- a point over `x`
  have hx0 : (⟨_, T.mem⟩ : T.U) ∈ (P.restrictOpen T.isOpen).levelSet 1 := (hq.mem_levelSet_iff _ 1).1 (levelVal_mem _)
  have hx1 : liftLevelOneMap hq0 ((P.restrictOpen T.isOpen).levelMk 1 _ hx0) = P.shift.levelVal 1 x := level_ext (by
    rw [levelVal_liftLevelOneMap, levelVal_levelMk])
  have hx2 : (P.restrictOpen T.isOpen).levelMk 1 _ hx0 ∈ (P.restrictOpen T.isOpen).shift.levelSet 1 := (hq1.mem_levelSet_iff _ 1).1 (by rw [hx1]; exact levelVal_mem x)
  refine eq_of_formPullback_eq hq1 (isScSmoothMap_liftLevelOneMap hq0) ?_ ((P.restrictOpen T.isOpen).shift.levelMk 1 _ hx2) x (by rw [levelVal_levelMk]; exact hx1)
  have he : ∀ j, (P.restrictOpen T.isOpen).IsScSmoothMap Q (T.e j ∘ (Subtype.val : T.U → X)) := fun j => (T.smooth j).comp hq0 fun v _ => v.2
  have hv : ∀ y : T.U, (m ∘ (Subtype.val : T.U → X)) y = Finset.univ.val.map fun j => (T.e j ∘ (Subtype.val : T.U → X)) y := fun y => T.values y.1 y.2
  have hl : ∀ {ι : Type _} {d : ι → ℕ} (Θ : ∀ i, FormFam Q (d i)) (w : List ι), formPullback hq0 (wordForm hm Θ w) = numForm he Θ w Finset.univ := fun Θ w =>
    (wordForm_comp hm hq0 Θ w).symm.trans (wordForm_eq_numForm he Θ _ hv w)
  rw [← extD_formPullback hq0 (wordForm_mem_scForms Θ hΘ hm w), hl Θ w, extD_numForm he Θ hΘ Θ' hd w Finset.univ]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (map_sum (formPullbackₗ (wordDeg d w + 1) (isScSmoothMap_liftLevelOneMap hq0)) _ _).symm
  refine Eq.trans (congrArg _ ?_) (formPullback_smul _ _ _).symm
  rw [formLower_formPullback hq0 (fun _ => rfl), ← hl (famExt Θ Θ') (replaceAt w j)]
  rfl

include hΘ in
/-- **`Ω_w` is closed if all `Θ_i` are closed.** -/
theorem extD_wordForm_eq_zero (hc : ∀ i, extD (Θ i) = 0) (hm : IsFiniteValued P Q m) (w : List ι) : extD (wordForm hm Θ w) = 0 := by
  rw [extD_wordForm Θ hΘ (fun _ => 0) (fun i => by rw [hc i]; rfl) hm w]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 : wordForm hm (famExt Θ fun _ => 0) (replaceAt w j) = 0 := by
    funext x
    refine ofAlt_injective _ ((ofAlt_altWord _ _ _).trans ((wordSum_eq_zero_of_mem _ _ _ ⟨Sum.inr (w.get j), List.mem_set (l := w.map Sum.inl) (i := j) (by rw [List.length_map]; exact j.2) (Sum.inr (w.get j)), fun l => ?_⟩).trans (map_zero _).symm))
    exact map_zero _
  rw [h1]
  exact smul_zero _

end ExtD

/-! ## 5. The value `0` and the exchange of letters -/

section Signs

variable {m m₁ m₂ : X → Multiset N} {ι : Type*} {d : ι → ℕ} (hm : IsFiniteValued P Q m) (Θ : ∀ i, FormFam Q (d i))

theorem wordForm_eq_zero_of_card (w : List ι) (x : P.Level 1) (h : w.length ≠ Multiset.card (m (P.levelVal 1 x))) : wordForm hm Θ w x = 0 := by
  obtain ⟨T⟩ := hm (P.levelVal 1 x)
  rw [wordForm_eq hm Θ w T x T.mem]
  refine altWord_eq_zero_of_length _ _ _ fun h' => h ?_
  rw [h', T.values _ T.mem]; simp

/-- **A letter of odd degree which occurs twice gives `Ω_w = 0`.** -/
theorem wordForm_eq_zero_of_odd {i : ι} (hi : Odd (d i)) (w₁ w₂ w₃ : List ι) : wordForm hm Θ (w₁ ++ i :: (w₂ ++ i :: w₃)) = 0 :=
  funext fun _ => altWord_eq_zero_of_odd _ hi w₁ w₂ w₃ _

theorem wordDeg_append (d : ι → ℕ) (w w' : List ι) : wordDeg d (w ++ w') = wordDeg d w + wordDeg d w' := by simp [wordDeg]

theorem wordDeg_swap (d : ι → ℕ) (i j : ι) (w w' : List ι) : wordDeg d (w ++ j :: i :: w') = wordDeg d (w ++ i :: j :: w') := by
  simp only [wordDeg_append, wordDeg_cons]; omega

/-- **The exchange of two neighbours.** -/
theorem wordForm_swap (i j : ι) (w w' : List ι) : wordForm hm Θ (w ++ i :: j :: w') = (-1 : ℝ) ^ (d i * d j) • formCast (wordDeg_swap d i j w w') (wordForm hm Θ (w ++ j :: i :: w')) := by
  funext x
  refine ofAlt_injective _ ?_
  refine Eq.trans ?_ ((map_smul _ _ _).trans (congrArg _ (ofAlt_formCast _ _ x))).symm
  exact (ofAlt_altWord _ _ _).trans ((wordSum_swap (ofAlt_comm' _) i j w' w _).trans (congrArg _ (ofAlt_altWord _ _ _).symm))

/-! ## 6. Two families of values -/

/-- The numbering of the values of `m₁` and then of those of `m₂`. -/
def Numbering.add {x : X} (T₁ : Numbering P Q m₁ x) (T₂ : Numbering P Q m₂ x) : Numbering P Q (fun y => m₁ y + m₂ y) x where
  U := T₁.U ∩ T₂.U
  isOpen := T₁.isOpen.inter T₂.isOpen
  mem := ⟨T₁.mem, T₂.mem⟩
  n := T₁.n + T₂.n
  e := Fin.append T₁.e T₂.e
  smooth := Fin.addCases (fun j => by
      rw [Fin.append_left]; exact (T₁.smooth j).mono (T₁.isOpen.inter T₂.isOpen) inter_subset_left) fun j => by
      rw [Fin.append_right]; exact (T₂.smooth j).mono (T₁.isOpen.inter T₂.isOpen) inter_subset_right
  values y hy := by
    have h1 : (fun j => Fin.append T₁.e T₂.e j y) = Fin.append (fun j => T₁.e j y) fun j => T₂.e j y := funext <| Fin.addCases (fun j => by simp only [Fin.append_left]) fun j => by simp only [Fin.append_right]
    rw [h1, T₁.values y hy.1, T₂.values y hy.2, Fin.univ_val_map, Fin.univ_val_map, Fin.univ_val_map, List.ofFn_fin_append]
    rfl

theorem IsFiniteValued.add (h₁ : IsFiniteValued P Q m₁) (h₂ : IsFiniteValued P Q m₂) : IsFiniteValued P Q fun y => m₁ y + m₂ y := fun x =>
  ⟨(h₁ x).some.add (h₂ x).some⟩

/-- **The distribution of the values over two floors**: if `m = m₁ + m₂`, then
`Ω_w(m) = ∑ ± Ω_{w'}(m₁) ∧ Ω_{w''}(m₂)` over all splittings of the word `w` in two subwords `w'` (the letters of the colour `true`) and
`w''`, with the sign which brings `w` into the order `w' w''`. On a face take for `m₁` the values on the upper floor and for `m₂` those on
the lower floor; `m₁` and `m₂` may also be exchanged, which gives the other order. -/
theorem wordForm_add (h₁ : IsFiniteValued P Q m₁) (h₂ : IsFiniteValued P Q m₂) (h : IsFiniteValued P Q fun y => m₁ y + m₂ y) (w : List ι) : wordForm h Θ w =
    ∑ c : Fin w.length → Bool, (-1 : ℝ) ^ shuffleExp d w c • formCast (wordDeg_subword_add d w c) (formWedge (wordForm h₁ Θ (subword w c true)) (wordForm h₂ Θ (subword w c false))) := by
  classical
  funext x
  obtain ⟨T₁⟩ := h₁ (P.levelVal 1 x)
  obtain ⟨T₂⟩ := h₂ (P.levelVal 1 x)
  refine ofAlt_injective _ ?_
  rw [wordForm_eq h Θ w (T₁.add T₂) x (T₁.add T₂).mem, Finset.sum_apply]
  refine (ofAlt_altWord _ w _).trans ?_
  refine Eq.trans ?_ (map_sum _ _ _).symm
  let a : ι → Fin (T₁.n + T₂.n) → AltAlg (P.tangentFiber x) := fun i j => ofAlt (d i) (pullOn ((T₁.add T₂).smooth j) (Θ i) x (T₁.add T₂).mem)
  have ha1 : ∀ i j, a i (Fin.castAdd _ j) = ofAlt (d i) (pullOn (T₁.smooth j) (Θ i) x T₁.mem) := fun i j => congrArg (ofAlt (d i)) (pullOn_congr _ _ _ _ _
    (congrFun (Fin.append_left T₁.e T₂.e j) _) fun α hα => tangentMapOn_congr _ _ (T₁.isOpen.inter T₂.isOpen) subset_rfl inter_subset_left (fun y _ => congrFun (Fin.append_left T₁.e T₂.e j) y) (by
      rw [mem_tangentPreimage, tangentProj_eq_of_mem_fiber hα]; exact ⟨T₁.mem, T₂.mem⟩))
  have ha2 : ∀ i j, a i (Fin.natAdd _ j) = ofAlt (d i) (pullOn (T₂.smooth j) (Θ i) x T₂.mem) := fun i j => congrArg (ofAlt (d i)) (pullOn_congr _ _ _ _ _
    (congrFun (Fin.append_right T₁.e T₂.e j) _) fun α hα => tangentMapOn_congr _ _ (T₁.isOpen.inter T₂.isOpen) subset_rfl inter_subset_right (fun y _ => congrFun (Fin.append_right T₁.e T₂.e j) y) (by
      rw [mem_tangentPreimage, tangentProj_eq_of_mem_fiber hα]; exact ⟨T₁.mem, T₂.mem⟩))
  have hU : (Finset.univ : Finset (Fin (T₁.n + T₂.n))) = Finset.univ.map (Fin.castAddEmb T₂.n) ∪ Finset.univ.map (Fin.natAddEmb T₁.n) := by
    refine Finset.ext fun j => ⟨fun _ => ?_, fun _ => Finset.mem_univ _⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact Finset.mem_union_left _ (Finset.mem_map_of_mem (Fin.castAddEmb T₂.n) (Finset.mem_univ j))
    · exact Finset.mem_union_right _ (Finset.mem_map_of_mem (Fin.natAddEmb T₁.n) (Finset.mem_univ j))
  have hdis : Disjoint (Finset.univ.map (Fin.castAddEmb T₂.n)) (Finset.univ.map (Fin.natAddEmb (m := T₂.n) T₁.n)) := by
    refine Finset.disjoint_left.2 fun j h1 h2 => ?_
    obtain ⟨j1, -, rfl⟩ := Finset.mem_map.1 h1
    obtain ⟨j2, -, h3⟩ := Finset.mem_map.1 h2
    have h4 := congrArg Fin.val h3
    simp only [Fin.natAddEmb_apply, Fin.castAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at h4
    omega
  change wordSum a w Finset.univ = _
  rw [hU, wordSum_union (d := d) (a := a) (ofAlt_comm' _) w hdis]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Eq.trans ?_ ((map_smul _ _ _).trans (congrArg _ ((ofAlt_formCast _ _ x).trans (ofAlt_mul_ofAlt _ _).symm))).symm
  refine congrArg (fun z : AltAlg (P.tangentFiber x) => (-1 : ℝ) ^ shuffleExp d w c • z) ?_
  rw [wordSum_map, wordSum_map, wordForm_eq h₁ Θ _ T₁ x T₁.mem, wordForm_eq h₂ Θ _ T₂ x T₂.mem]
  exact (congrArg₂ (· * ·) ((ofAlt_altWord _ _ _).trans (congrArg (fun b : ι → Fin T₁.n → AltAlg (P.tangentFiber x) => wordSum b _ Finset.univ) (funext fun i => funext fun j => (ha1 i j).symm)))
    ((ofAlt_altWord _ _ _).trans (congrArg (fun b : ι → Fin T₂.n → AltAlg (P.tangentFiber x) => wordSum b _ Finset.univ) (funext fun i => funext fun j => (ha2 i j).symm)))).symm

/-! ## 7. Vectors on which the evaluations are constant -/

/-- **A null vector.** Let `V ⊆ T_xX` be a subspace of dimension `≤ deg w` and `v ∈ V`, `v ≠ 0`, with `Te_j(v) = 0` for all values
`e_j`. Then `Ω_w = 0` on `V`. -/
theorem wordForm_eq_zero_of_null (w : List ι) {x₀ : X} (T : Numbering P Q m x₀) (x : P.Level 1) (hx : P.levelVal 1 x ∈ T.U) (V : Submodule ℝ (P.tangentFiber x)) [FiniteDimensional ℝ V]
    (hV : Module.finrank ℝ V ≤ wordDeg d w) {v : P.tangentFiber x} (hvV : v ∈ V) (hv0 : v ≠ 0)
    (hv : ∀ j (y : Q.Level 1) (hy : T.e j (P.levelVal 1 x) = Q.levelVal 1 y), tangentMapOnCLM (T.smooth j) hx hy v = 0)
    (α : Fin (wordDeg d w) → P.tangentFiber x) (hα : ∀ i, α i ∈ V) : wordForm hm Θ w x α = 0 := by
  let y : Fin T.n → Q.Level 1 := fun j => Q.levelMk 1 _ ((T.smooth j).mapsTo_levelSet 1 ⟨hx, levelVal_mem x⟩)
  let L : P.tangentFiber x →ₗ[ℝ] ∀ j, Q.tangentFiber (y j) := LinearMap.pi fun j => (tangentMapOnCLM (T.smooth j) hx (levelVal_levelMk _ _ _).symm : P.tangentFiber x →ₗ[ℝ] Q.tangentFiber (y j))
  have h1 : wordForm hm Θ w x = (altWord (fun i j => (Θ i (y j)).compLinearMap (LinearMap.proj j : (∀ j, Q.tangentFiber (y j)) →ₗ[ℝ] _)) w Finset.univ).compLinearMap L := by
    rw [wordForm_eq hm Θ w T x hx, altWord_compLinearMap]
    rfl
  rw [h1, AlternatingMap.compLinearMap_apply]
  refine AlternatingMap.map_linearDependent _ _ fun hli => ?_
  let K : V →ₗ[ℝ] ∀ j, Q.tangentFiber (y j) := L.comp V.subtype
  have hK : K ⟨v, hvV⟩ = 0 := funext fun j => hv j _ _
  have h2 : 0 < Module.finrank ℝ (LinearMap.ker K) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨⟨v, hvV⟩, hK⟩, fun h => hv0 (congrArg (fun z : LinearMap.ker K => (z.1 : P.tangentFiber x)) h)⟩
  have h3 := LinearMap.finrank_range_add_finrank_ker K
  have h4 : LinearIndependent ℝ fun i => (⟨L (α i), ⟨α i, hα i⟩, rfl⟩ : LinearMap.range K) := LinearIndependent.of_comp (LinearMap.range K).subtype hli
  have h5 := h4.fintype_card_le_finrank
  rw [Fintype.card_fin] at h5
  omega

end Signs

/-! ## 8. Ep-groupoids -/

section EpGroupoid

universe u

variable {A : EP.{u}} {m : A.Obj → Multiset N} {ι : Type*} {d : ι → ℕ} (hm : IsFiniteValued A.X.PObj Q m) (hinv : ∀ φ, m (A.X.src φ) = m (A.X.tgt φ))
  (Θ : ∀ i, FormFam Q (d i)) (hΘ : ∀ i, Θ i ∈ Q.scForms (d i))

include hΘ hinv

/-- **`Ω_w` is a form on the ep-groupoid**, if the values `m` are equal at the two ends of each morphism. -/
theorem wordForm_mem_epForms (w : List ι) : wordForm hm Θ w ∈ A.X.epForms (wordDeg d w) := by
  refine A.X.mem_epForms_iff_formPullback.2 ⟨wordForm_mem_scForms Θ hΘ hm w, ?_⟩
  exact (wordForm_comp hm A.X.isScSmoothMap_src Θ w).symm.trans ((wordForm_congr _ _ (funext hinv) Θ w).trans (wordForm_comp hm A.X.isScSmoothMap_tgt Θ w))

omit hΘ hinv in
/-- **The class of `Ω_w`** in the forms `Ω*_{ep,∞}` of the ep-groupoid, to which the theorem of Stokes applies. -/
def wordClass (hinv : ∀ φ, m (A.X.src φ) = m (A.X.tgt φ)) (hΘ : ∀ i, Θ i ∈ Q.scForms (d i)) (w : List ι) : A.epFormsInfty (wordDeg d w) :=
  A.epFormsInftyOf (wordDeg d w) 0 ⟨wordForm hm Θ w, wordForm_mem_epForms hm hinv Θ hΘ w⟩

/-- **`d[Ω_w] = 0` for closed `Θ_i`.** -/
theorem epFormsInftyD_wordClass_eq_zero (hc : ∀ i, extD (Θ i) = 0) (w : List ι) : A.epFormsInftyD _ (wordClass hm Θ hinv hΘ w) = 0 := by
  refine (A.epFormsInftyD_of _ 0 _).trans ((congrArg (A.epFormsInftyOf _ 1) (Subtype.ext ?_)).trans (map_zero _))
  exact extD_wordForm_eq_zero Θ hΘ hc hm w

variable (Θ' : ∀ i, FormFam Q (d i + 1)) (hΘ' : ∀ i, Θ' i ∈ Q.scForms (d i + 1)) (hd : ∀ i, extD (Θ i) = formLower (Θ' i))

omit hinv in
include hΘ' in
theorem famExt_mem : ∀ s, famExt Θ Θ' s ∈ Q.scForms (dExt d s)
  | Sum.inl i => hΘ i
  | Sum.inr i => hΘ' i

include hΘ' in
theorem formCast_wordForm_mem (w : List ι) (j : Fin w.length) : formCast (wordDeg_replaceAt w j) (wordForm hm (famExt Θ Θ') (replaceAt w j)) ∈ A.X.epForms (wordDeg d w + 1) := by
  have h : ∀ {k k' : ℕ} (h : k = k') {ω : FormFam A.X.PObj k}, ω ∈ A.X.epForms k → formCast h ω ∈ A.X.epForms k' := fun h _ hω => by subst h; exact hω
  exact h _ (wordForm_mem_epForms hm hinv _ (famExt_mem Θ hΘ Θ' hΘ') _)

include hd in
/-- **`d[Ω_w] = ∑_j ± [Ω_{w_j}]`**, `Θ_{i_j}` replaced by `dΘ_{i_j}` in `w_j`. -/
theorem epFormsInftyD_wordClass (w : List ι) : A.epFormsInftyD _ (wordClass hm Θ hinv hΘ w) =
    ∑ j : Fin w.length, (-1 : ℝ) ^ wordDeg d (w.take j) • A.epFormsInftyOf (wordDeg d w + 1) 0 ⟨_, formCast_wordForm_mem hm hinv Θ hΘ Θ' hΘ' w j⟩ := by
  refine (A.epFormsInftyD_of _ 0 _).trans ?_
  have h0 : ∀ ω : A.epForms (wordDeg d w + 1) 0, A.epFormsInftyOf (wordDeg d w + 1) 0 ω = A.epFormsInftyOf (wordDeg d w + 1) 1 (A.epFormsStep _ 0 ω) := fun ω => by
    rw [← A.epFormsInftyOf_epFormsMap _ (Nat.zero_le 1), EP.epFormsMap_succ _ _ le_rfl, EP.epFormsMap_self]; rfl
  simp only [h0, ← map_smul, ← map_sum]
  refine congrArg (A.epFormsInftyOf _ 1) (Subtype.ext ?_)
  refine (extD_wordForm Θ hΘ Θ' hd hm w).trans ?_
  exact (map_sum ((formLowerₗ (P := A.X.PObj) (wordDeg d w + 1)).comp (Submodule.subtype (A.X.epForms (wordDeg d w + 1))))
    (fun j : Fin w.length => (-1 : ℝ) ^ wordDeg d (w.take j) • (⟨_, formCast_wordForm_mem hm hinv Θ hΘ Θ' hΘ' w j⟩ : A.X.epForms (wordDeg d w + 1))) Finset.univ).symm

end EpGroupoid

end SFT
