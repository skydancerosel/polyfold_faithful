import SFT.Building.FormPatching
import SFT.Building.RetractBundle

/-!
# Families of operators between spaces of forms, from local formulas

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 11; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.6, the proof
of Proposition 3.39.

Let `Λ_y(t, η)`, `y ∈ S'`, be local formulas which assign to a parameter `t` in a finite dimensional space and to a form `η` on `S` a form on a neighbourhood `U_y` of `y`, linear in `η`.

* `IsTransferOn`: the formula is sc-smooth in `(t, η)`, for both filtrations.
* **`exists_linear`**: a family which is given near `(t₀, 0)` and is linear in the second variable is defined and sc-smooth for all values of the second variable.
* **`exists_transfer`**: there is a family `A(t)` of operators from the forms on `S` to the forms on `S'`, sc-smooth for both filtrations, with `A(t) η = ω` if `Λ_y(t, η) = ω` on `U_y` for all `y`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

/-! ## 1. Families which are linear in one variable -/

section Linear

variable {P E F : ScBanach} {G : Type*} [AddCommGroup G] [Module ℝ G] {t₀ : P 0}

/-- The multiplication by `c` is an sc-operator. -/
def scaleOp (E : ScBanach) (c : ℝ) : ScOperator E E := ⟨fun _ => c • ContinuousLinearMap.id ℝ _, fun _ v => map_smul _ c v⟩

/-- **Homogeneity.** Let `u(t, e)` be sc-smooth near `(t₀, 0)`, and let `j(u(t, e)) = L_t(e)` with an injective linear map `j` and linear maps `L_t`. Then there are operators `A(t)`, `t` near `t₀`, with
`j(A(t) e) = L_t(e)` for all `e`, and `A(t) e` is sc-smooth in `(t, e)`. -/
theorem exists_linear (j : F 0 →ₗ[ℝ] G) (hj : Injective j) (L : P 0 → E 0 →ₗ[ℝ] G) {O : Set ((P.prod E) 0)} (hO : IsOpen O) (h0 : ((t₀, 0) : P 0 × E 0) ∈ O) {u : (P.prod E) 0 → F 0}
    (hu : IsScSmooth O u) (hL : ∀ x ∈ O, j (u x) = L x.1 x.2) : ∃ (N : Set (P 0)) (A : P 0 → E 0 →L[ℝ] F 0), IsOpen N ∧ t₀ ∈ N ∧
      IsScSmooth (E := P.prod E) (F := F) (N ×ˢ univ) (fun p => A p.1 p.2) ∧ ∀ t ∈ N, ∀ e, j (A t e) = L t e := by
  classical
  obtain ⟨N₀, hN₀, M, hM, hNM⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds h0)
  obtain ⟨N, hNN, hN, ht⟩ := _root_.mem_nhds_iff.1 hN₀
  obtain ⟨ε, hε, hεM⟩ := Metric.mem_nhds_iff.1 hM
  have hin : ∀ t ∈ N, ∀ e : E 0, ‖e‖ < ε → ((t, e) : P 0 × E 0) ∈ O := fun t ht e he => hNM ⟨hNN ht, hεM (mem_ball_zero_iff.2 he)⟩
  -- the scaling
  have hc : ∀ e : E 0, 0 < ε / (2 * (‖e‖ + 1)) ∧ ∀ e' : E 0, ‖e'‖ < ‖e‖ + 1 → ‖(ε / (2 * (‖e‖ + 1))) • e'‖ < ε := fun e => by
    have h1 : 0 < ‖e‖ + 1 := by positivity
    refine ⟨by positivity, fun e' he' => ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ε / (2 * (‖e‖ + 1)) * ‖e'‖ ≤ ε / (2 * (‖e‖ + 1)) * (‖e‖ + 1) := mul_le_mul_of_nonneg_left he'.le (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have key : ∀ t ∈ N, ∀ e e' : E 0, ‖e'‖ < ‖e‖ + 1 → j ((ε / (2 * (‖e‖ + 1)))⁻¹ • u ((t, (ε / (2 * (‖e‖ + 1))) • e') : P 0 × E 0)) = L t e' := fun t ht e e' he' => by
    rw [map_smul, hL _ (hin t ht _ ((hc e).2 e' he')), map_smul, smul_smul, inv_mul_cancel₀ (hc e).1.ne', one_smul]
  have hex : ∀ t ∈ N, ∃ T : E 0 →L[ℝ] F 0, ∀ e, j (T e) = L t e := fun t ht => by
    choose f hf using fun e => (⟨_, key t ht e e (by linarith)⟩ : ∃ v, j v = L t e)
    let T : E 0 →ₗ[ℝ] F 0 := ⟨⟨f, fun a b => hj (by rw [map_add, hf, hf, hf, map_add])⟩, fun c a => hj (by rw [RingHom.id_apply, map_smul, hf, hf, map_smul])⟩
    refine ⟨⟨T, ?_⟩, hf⟩
    have h1 : ContinuousAt T 0 := by
      have h2 : ContinuousAt (fun e : E 0 => u ((t, e) : P 0 × E 0)) 0 := ContinuousAt.comp (g := u) (f := fun e : E 0 => ((t, e) : P 0 × E 0))
        ((continuousOn_of_isScSmooth hu).continuousAt (hO.mem_nhds (hin t ht 0 (by rwa [norm_zero])))) (Continuous.prodMk_right t).continuousAt
      refine h2.congr ?_
      filter_upwards [ball_mem_nhds (0 : E 0) hε] with e he
      exact hj ((hL _ (hin t ht e (mem_ball_zero_iff.1 he))).trans (hf e).symm)
    exact continuous_of_continuousAt_zero T h1
  let A : P 0 → E 0 →L[ℝ] F 0 := fun t => if h : ∃ T : E 0 →L[ℝ] F 0, ∀ e, j (T e) = L t e then h.choose else 0
  have hA : ∀ t ∈ N, ∀ e, j (A t e) = L t e := fun t ht => by
    simp only [A]; rw [dif_pos (hex t ht)]; exact (hex t ht).choose_spec
  refine ⟨N, A, hN, ht, ?_, hA⟩
  have ho : IsOpen (N ×ˢ (univ : Set (E 0))) := hN.prod isOpen_univ
  refine IsScSmooth.of_locally (isScDomain_open (X := P.prod E) ho) fun x hx => ?_
  have ho' : IsOpen (N ×ˢ ball (0 : E 0) (‖x.2‖ + 1)) := hN.prod isOpen_ball
  have hd' := isScDomain_open (X := P.prod E) ho'
  set c := ε / (2 * (‖x.2‖ + 1)) with hcdef
  have h1 : IsScSmooth (E := P.prod E) (F := P.prod E) (N ×ˢ ball (0 : E 0) (‖x.2‖ + 1)) fun p => (p.1, c • p.2) :=
    IsScSmooth.scPair hd' ((P.prodFstOp E).isScSmooth hd') (((scaleOp E c).comp (P.prodSndOp E)).isScSmooth hd')
  have h2 := IsScSmooth.comp hd' (isScDomain_open (X := P.prod E) hO) hu h1 fun p hp => hin _ hp.1 _ ((hc x.2).2 _ (mem_ball_zero_iff.1 hp.2))
  have h3 := IsScSmooth.comp hd' (isScDomain_univ _) ((scaleOp F c⁻¹).isScSmooth (isScDomain_univ _)) h2 (mapsTo_univ _ _)
  have e1 : N ×ˢ (univ : Set (E 0)) ∩ N ×ˢ ball (0 : E 0) (‖x.2‖ + 1) = N ×ˢ ball (0 : E 0) (‖x.2‖ + 1) := inter_eq_right.2 (prod_mono_right (subset_univ _))
  refine ⟨N ×ˢ ball (0 : E 0) (‖x.2‖ + 1), ho', ⟨hx.1, mem_ball_zero_iff.2 (by linarith)⟩, ?_⟩
  rw [e1]
  refine h3.congr hd' fun p hp => hj ?_
  rw [hA p.1 hp.1]
  exact (key p.1 hp.1 x.2 p.2 (mem_ball_zero_iff.1 hp.2))

end Linear

/-! ## 2. The operators -/

section Transfer

variable {X X' : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (W : EndSystem X) (W' : EndSystem X')

/-- The family of forms on `S'` given by the formula `Λ`, on the product of the parameters and the forms on `S` of class `(ℓ + m, w_m)`. -/
def transferFam (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (Λ : P → (X.S → E2 →L[ℝ] F) →ₗ[ℝ] X'.S → E2 →L[ℝ] F) (x : ((ScBanach.const P).prod (W.cform hJ ℓ hℓ)) 0) : X'.S → E2 →L[ℝ] F :=
  Λ x.1 fun y => (EndSystem.EndBundle.const W J₀ hJ).ev hℓ 0 y x.2

/-- **The formula `Λ(t, η)`, linear in `η`, is sc-smooth near `t₀` over `U`**, on the forms of class `(2 + m, w_m)` and on those of class `(3 + m, w_{m+1})`. -/
structure IsTransferOn (Λ : P → (X.S → E2 →L[ℝ] F) →ₗ[ℝ] X'.S → E2 →L[ℝ] F) (t₀ : P) (U : Set X'.S) : Prop where
  isOpen : IsOpen U
  zero : ∃ O, IsLocalFamilyOn W' J₀ 2 δ h0 hmono (transferFam hJ W 2 le_rfl Λ) ((t₀, 0) : P × (W.cform hJ 2 le_rfl) 0) O U
  one : ∃ O, IsLocalFamilyOn W'.raise J₀ 3 δ h0 hmono (transferFam hJ W.raise 3 (Nat.le_succ 2) Λ) ((t₀, 0) : P × (W.raise.cform hJ 3 (Nat.le_succ 2)) 0) O U

/-- The values of the forms, as a linear map. -/
def evLin (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (m : ℕ) : (W.cform hJ ℓ hℓ) m →ₗ[ℝ] X.S → E2 →L[ℝ] F where
  toFun v y := (EndSystem.EndBundle.const W J₀ hJ).ev hℓ m y v
  map_add' v w := funext fun _ => map_add _ v w
  map_smul' c v := funext fun _ => map_smul _ c v

lemma evLin_injective (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (m : ℕ) : Injective (evLin hJ W ℓ hℓ m) := fun _ _ h => EndSystem.EndBundle.ev_inj _ fun y => congrFun h y

/-- `∑ χ_i Λ_i(t, η)`. -/
def sumLin {ι : Type} [Fintype ι] (χ : ι → X'.S → ℝ) (Λ : ι → P → (X.S → E2 →L[ℝ] F) →ₗ[ℝ] X'.S → E2 →L[ℝ] F) (t : P) : (X.S → E2 →L[ℝ] F) →ₗ[ℝ] X'.S → E2 →L[ℝ] F where
  toFun η y := ∑ i, χ i y • Λ i t η y
  map_add' η η' := funext fun y => by simp only [map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c η := funext fun y => by simp only [map_smul, Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]; exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

variable {δ h0 hmono W W'}

theorem exists_transfer_level {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓ3 : ℓ ≤ 3) {ι : Type} [Fintype ι] {U : ι → Set X'.S} {χ : ι → X'.S → ℝ} (hχ : IsPatch W' U χ) {Λ : ι → P → (X.S → E2 →L[ℝ] F) →ₗ[ℝ] X'.S → E2 →L[ℝ] F} {t₀ : P}
    (h : ∀ i, ∃ O, IsLocalFamilyOn W' J₀ ℓ δ h0 hmono (transferFam hJ W ℓ hℓ (Λ i)) ((t₀, 0) : P × (W.cform hJ ℓ hℓ) 0) O (U i)) :
    ∃ (N : Set P) (A : P → (W.cform hJ ℓ hℓ) 0 →L[ℝ] (W'.cform hJ ℓ hℓ) 0), IsOpen N ∧ t₀ ∈ N ∧
      IsScSmooth (E := (ScBanach.const P).prod (W.cform hJ ℓ hℓ)) (F := W'.cform hJ ℓ hℓ) (N ×ˢ univ) (fun p => A p.1 p.2) ∧
      ∀ t ∈ N, ∀ v, evLin hJ W' ℓ hℓ 0 (A t v) = sumLin χ Λ t (evLin hJ W ℓ hℓ 0 v) := by
  choose O hO using h
  obtain ⟨O₁, a1, a2, -, u, hu, hu'⟩ := (hχ.isLocalFamily hℓ hℓ3 hO).exists_isScSmooth hJ hℓ hℓ3
  exact exists_linear (P := ScBanach.const P) (evLin hJ W' ℓ hℓ 0) (evLin_injective hJ W' ℓ hℓ 0) (fun t => (sumLin χ Λ t).comp (evLin hJ W ℓ hℓ 0)) a1 a2 hu fun x hx => funext fun y => hu' x hx y

lemma IsPatch.raise {ι : Type} [Fintype ι] {U : ι → Set X'.S} {χ : ι → X'.S → ℝ} (h : IsPatch W' U χ) : IsPatch W'.raise U χ := ⟨h.isOpen, h.smooth, h.sub, h.sum, h.near⟩

/-- **The operators given by local formulas.** Let `Λ_y`, `y ∈ S'`, be formulas over neighbourhoods `U_y ∋ y`, linear in the form and sc-smooth near `t₀` for both filtrations. Then there is a
family `A(t)`, `t` near `t₀`, of operators from the forms on `S` to the forms on `S'`, sc-smooth for both filtrations, such that `A(t) η = ω` for every form `ω` with `ω = Λ_y(t, η)` on `U_y` for all `y`. -/
theorem exists_transfer {t₀ : P} {U : X'.S → Set X'.S} {Λ : X'.S → P → (X.S → E2 →L[ℝ] F) →ₗ[ℝ] X'.S → E2 →L[ℝ] F} (hy : ∀ y, y ∈ U y) (h : ∀ y, IsTransferOn hJ δ h0 hmono W W' (Λ y) t₀ (U y)) :
    ∃ (N : Set P) (A : P → (W.cform hJ 2 le_rfl) 0 →L[ℝ] (W'.cform hJ 2 le_rfl) 0), IsOpen N ∧ t₀ ∈ N ∧ ScFibMap (E := ScBanach.const P) (F := W.cform hJ 2 le_rfl) (F' := W'.cform hJ 2 le_rfl) N A ∧
      ∀ t ∈ N, ∀ v, ∀ τ : X'.S → E2 →L[ℝ] F, (∀ y, ∀ y' ∈ U y, Λ y t (evLin hJ W 2 le_rfl 0 v) y' = τ y') → evLin hJ W' 2 le_rfl 0 (A t v) = τ := by
  obtain ⟨ι, _, a, χ, hχ⟩ := exists_patch W' (fun y => (h y).isOpen) hy
  obtain ⟨N₀, A, a1, a2, a3, a4⟩ := exists_transfer_level hJ le_rfl (Nat.le_succ 2) hχ fun i => (h (a i)).zero
  obtain ⟨N₁, B, b1, b2, b3, b4⟩ := exists_transfer_level hJ (Nat.le_succ 2) le_rfl hχ.raise fun i => (h (a i)).one
  obtain ⟨T, hT⟩ := exists_toRaise hJ W (le_refl 2)
  obtain ⟨S, hS⟩ := exists_ofRaise hJ W' (le_refl 2)
  have hN := a1.inter b1
  have hd : ∀ G : ScBanach, IsScDomain ((ScBanach.const P).prod G) ((N₀ ∩ N₁) ×ˢ (univ : Set (G 0))) := fun G => isScDomain_open (X := (ScBanach.const P).prod G) (hN.prod isOpen_univ)
  refine ⟨N₀ ∩ N₁, A, hN, ⟨a2, b2⟩, ⟨IsScSmooth.of_subset (hd _) (prod_mono_left inter_subset_left) a3, fun p => S 0 (B p.1 (T 0 p.2)), ?_, fun t ht v => ?_⟩, fun t ht v τ hτ => ?_⟩
  · have h1 : IsScSmooth (E := (ScBanach.const P).prod (W.cform hJ 2 le_rfl).shift) (F := (ScBanach.const P).prod (W.raise.cform hJ 3 (Nat.le_succ 2))) ((N₀ ∩ N₁) ×ˢ univ) fun p => (p.1, T 0 p.2) :=
      IsScSmooth.scPair (hd _) (((ScBanach.const P).prodFstOp _).isScSmooth (hd _)) ((T.comp ((ScBanach.const P).prodSndOp _)).isScSmooth (hd _))
    have h2 := IsScSmooth.comp (hd _) (isScDomain_open (X := (ScBanach.const P).prod (W.raise.cform hJ 3 (Nat.le_succ 2))) (b1.prod isOpen_univ)) b3 h1 fun p hp => ⟨hp.1.2, mem_univ _⟩
    exact IsScSmooth.comp (hd _) (isScDomain_univ _) (S.isScSmooth (isScDomain_univ _)) h2 (mapsTo_univ _ _)
  · refine evLin_injective hJ W' 2 le_rfl 0 ?_
    rw [a4 t ht.1]
    have h1 : evLin hJ W' 2 le_rfl 0 ((W'.cform hJ 2 le_rfl).toBase 1 (S 0 (B t (T 0 v)))) = evLin hJ W'.raise 3 (Nat.le_succ 2) 0 (B t (T 0 v)) := funext fun y =>
      (EndSystem.EndBundle.ev_base _ _ _).trans (hS 0 _ y)
    have h2 : evLin hJ W 2 le_rfl 0 ((W.cform hJ 2 le_rfl).toBase 1 v) = evLin hJ W.raise 3 (Nat.le_succ 2) 0 (T 0 v) := funext fun y =>
      (EndSystem.EndBundle.ev_base _ _ _).trans (hT 0 v y).symm
    rw [h1, b4 t ht.2, h2]
  · rw [a4 t ht.1]
    funext y
    have h1 : ∀ i, χ i y • Λ (a i) t (evLin hJ W 2 le_rfl 0 v) y = χ i y • τ y := fun i => by
      by_cases h2 : y ∈ tsupport (χ i)
      · rw [hτ (a i) y (hχ.sub i h2)]
      · rw [image_eq_zero_of_notMem_tsupport h2, zero_smul, zero_smul]
    exact (Finset.sum_congr rfl fun i _ => h1 i).trans (by rw [← Finset.sum_smul, hχ.sum, one_smul])

end Transfer

end SFT
