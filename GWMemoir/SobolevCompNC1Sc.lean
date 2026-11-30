import GWMemoir.SobolevCompNC1
import GWMemoir.SobolevCompC1Sc

/-!
# Composition with smooth functions of several variables: inclusions, sc¹, and the shift

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (2), (3)
(p. 107) and its proof (pp. 165–169), for `G : ℝⁿ → ℝ` smooth with `G 0 = 0`:

* `sobCompNC1_inclH_compH0`, `sobCompNC1_inclH_dComp`: `u ↦ G(u)` and its derivative commute
  with the inclusions `H^{k',δ'} → H^{k,δ}`; **`sobCompNC1_hasFDerivAt_incl`**,
  **`sobCompNC1_contDiff_one_incl`**: the map from level `(k', δ')` into level `(k, δ)`.
* On the sc-Banach space `Eⁿ`, `E_m = H^{ℓ+m,δ_m}(ℝ × S¹)`, `ℓ ≥ 3`: the level maps commute with
  the inclusions (`sobCompNC1_toBase_compLvl`, `sobCompNC1_toBase_dCompLvl`) and
  **`sobCompNC1_isSc1With`**: `u ↦ G(u) : Eⁿ → E` is sc¹ with `Df(x) h = Σ_l ∂_l G(x) h_l`.
* **The shift with parameter**: for `c ∈ ℝⁿ`, `G(c + r) - G(c)` (`sobCompN_compShift`) is the
  composition with `G_c = G(c + ·) - G(c)` (`sobCompNC1_compShift_eq`), so it is `C¹` in `r`
  (`sobCompNC1_compShift_hasFDerivAt`, `sobCompNC1_compShift_contDiff_one`); its derivative is
  `h ↦ Σ_l ∂_l G(c + r) h_l` (`sobCompNC1_compShift_val_dComp`) and is Lipschitz in `r` on
  balls, uniformly for `‖c‖ ≤ ρ` (`sobCompNC1_compShift_dComp_lip`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory Finset
open Polyfold Polyfold.CylinderSobolev GWMemoir.SobAlg GWMemoir.SobCompN
open GWMemoir.SobAlg.CompC1 (mulB Cm Cm_nonneg norm_mulB_le opNorm_mulB_le val_inclH Esc
  three_le_lvl val_toBase_Esc)

noncomputable section

namespace GWMemoir.SobCompNC1

variable {n : ℕ}

/-! ## 1. The inclusions -/

section Levels

variable {δ δ' : ℝ} {k k' : ℕ} (hk : 3 ≤ k) (hk' : 3 ≤ k') (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
  (hkk : k ≤ k') (hδδ : δ ≤ δ') {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (hG0 : G 0 = 0)

/-- The inclusion on `n`-tuples. -/
def sobCompNC1_inclN : (Fin n → H k' hδ') →L[ℝ] (Fin n → H k hδ) :=
  ContinuousLinearMap.pi fun i => (inclH hδ hδ' hkk hδδ).comp (ContinuousLinearMap.proj i)

lemma sobCompNC1_inclN_apply (u : Fin n → H k' hδ') (i : Fin n) :
    sobCompNC1_inclN hδ hδ' hkk hδδ u i = inclH hδ hδ' hkk hδδ (u i) := rfl

/-- `u ↦ G(u)` commutes with the inclusions. -/
theorem sobCompNC1_inclH_compH0 (u : Fin n → H k' hδ') :
    inclH hδ hδ' hkk hδδ (sobCompN_compH0 hk' hδ' hG hG0 u) =
      sobCompN_compH0 hk hδ hG hG0 (sobCompNC1_inclN hδ hδ' hkk hδδ u) :=
  sobCompN_eq_compH0 hk hδ hG hG0 (by
    rw [val_inclH]
    exact sobCompN_val_compH0 hk' hδ' hG hG0 u)

/-- The derivatives commute with the inclusions. -/
theorem sobCompNC1_inclH_dComp (u h : Fin n → H k' hδ') :
    inclH hδ hδ' hkk hδδ (sobCompNC1_dComp hk' hδ' hG u h) =
      sobCompNC1_dComp hk hδ hG (sobCompNC1_inclN hδ hδ' hkk hδδ u)
        (sobCompNC1_inclN hδ hδ' hkk hδδ h) := by
  apply valCLM_injective
  refine Lp.ext ?_
  change (H.val (inclH hδ hδ' hkk hδδ (sobCompNC1_dComp hk' hδ' hG u h)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
    H.val (sobCompNC1_dComp hk hδ hG (sobCompNC1_inclN hδ hδ' hkk hδδ u)
      (sobCompNC1_inclN hδ hδ' hkk hδδ h))
  rw [val_inclH]
  filter_upwards [sobCompNC1_val_dComp hk' hδ' hG u h,
    sobCompNC1_val_dComp hk hδ hG (sobCompNC1_inclN hδ hδ' hkk hδδ u)
      (sobCompNC1_inclN hδ hδ' hkk hδδ h)] with x h1 h2
  rw [h1, h2]
  rfl

/-- **The level-wise form**: `u ↦ G(u)` from `(H^{k',δ'})ⁿ` into `H^{k,δ}` is differentiable
with derivative `h ↦ Σ_l ∂_l G(u) h_l`, the operator of the lower level. -/
theorem sobCompNC1_hasFDerivAt_incl (u : Fin n → H k' hδ') :
    HasFDerivAt (fun v => sobCompN_compH0 hk hδ hG hG0 (sobCompNC1_inclN hδ hδ' hkk hδδ v))
      ((sobCompNC1_dComp hk hδ hG (sobCompNC1_inclN hδ hδ' hkk hδδ u)).comp
        (sobCompNC1_inclN hδ hδ' hkk hδδ)) u :=
  (sobCompNC1_hasFDerivAt hk hδ hG hG0 _).comp u (sobCompNC1_inclN hδ hδ' hkk hδδ).hasFDerivAt

/-- The map from level `(k', δ')` into level `(k, δ)` is `C¹`. -/
theorem sobCompNC1_contDiff_one_incl :
    ContDiff ℝ 1 (fun v => sobCompN_compH0 hk hδ hG hG0 (sobCompNC1_inclN hδ hδ' hkk hδδ v)) :=
  (sobCompNC1_contDiff_one hk hδ hG hG0).comp (sobCompNC1_inclN hδ hδ' hkk hδδ).contDiff

end Levels

/-! ## 2. sc¹ on the scale `(H^{ℓ+m,δ_m})ⁿ` -/

section Sc

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hℓ : 3 ≤ ℓ)
  {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (hG0 : G 0 = 0)

variable (n) in
/-- The scale `(E_m)ⁿ`, `E_m = H^{ℓ+m,δ_m}(ℝ × S¹)`. -/
abbrev EscN : ScBanach := finPiSc fun _ : Fin n => Esc ℓ δ h0 hmono

/-- `u ↦ G(u)` on level `m`. -/
def sobCompNC1_compLvl (m : ℕ) (u : EscN n ℓ δ h0 hmono m) : Esc ℓ δ h0 hmono m :=
  sobCompN_compH0 (three_le_lvl ℓ hℓ m) (GWMemoir.Neck.δ_nonneg δ h0 hmono m) hG hG0 u

/-- `(u, h) ↦ Σ_l ∂_l G(u) h_l` on level `m`. -/
def sobCompNC1_dCompLvl (m : ℕ) (u : EscN n ℓ δ h0 hmono m) :
    EscN n ℓ δ h0 hmono m →L[ℝ] Esc ℓ δ h0 hmono m :=
  sobCompNC1_dComp (three_le_lvl ℓ hℓ m) (GWMemoir.Neck.δ_nonneg δ h0 hmono m) hG u

lemma sobCompNC1_toBase_N (m : ℕ) (u : EscN n ℓ δ h0 hmono m) (i : Fin n) :
    (EscN n ℓ δ h0 hmono).toBase m u i = (Esc ℓ δ h0 hmono).toBase m (u i) := by
  exact congrFun (finPiScale_toBase (fun _ : Fin n => (Esc ℓ δ h0 hmono).toScScale) m u) i

/-- The level maps commute with the inclusions. -/
theorem sobCompNC1_toBase_compLvl (m : ℕ) (u : EscN n ℓ δ h0 hmono m) :
    (Esc ℓ δ h0 hmono).toBase m (sobCompNC1_compLvl ℓ δ h0 hmono hℓ hG hG0 m u) =
      sobCompNC1_compLvl ℓ δ h0 hmono hℓ hG hG0 0 ((EscN n ℓ δ h0 hmono).toBase m u) := by
  refine sobCompN_eq_compH0 (three_le_lvl ℓ hℓ 0) (GWMemoir.Neck.δ_nonneg δ h0 hmono 0) hG hG0
    ?_
  rw [val_toBase_Esc]
  have e : ∀ x, (fun i => H.val ((EscN n ℓ δ h0 hmono).toBase m u i) x) =
      fun i => H.val (u i) x := fun x => funext fun i => by
    rw [sobCompNC1_toBase_N, val_toBase_Esc]
  simp only [e]
  exact sobCompN_val_compH0 (three_le_lvl ℓ hℓ m) (GWMemoir.Neck.δ_nonneg δ h0 hmono m) hG hG0 u

/-- The level derivatives commute with the inclusions. -/
theorem sobCompNC1_toBase_dCompLvl (m : ℕ) (u h : EscN n ℓ δ h0 hmono m) :
    (Esc ℓ δ h0 hmono).toBase m (sobCompNC1_dCompLvl ℓ δ h0 hmono hℓ hG m u h) =
      sobCompNC1_dCompLvl ℓ δ h0 hmono hℓ hG 0 ((EscN n ℓ δ h0 hmono).toBase m u)
        ((EscN n ℓ δ h0 hmono).toBase m h) := by
  apply valCLM_injective
  refine Lp.ext ?_
  change (H.val ((Esc ℓ δ h0 hmono).toBase m (sobCompNC1_dCompLvl ℓ δ h0 hmono hℓ hG m u h)) :
    ℝ × ℝ → ℝ) =ᵐ[cyl] H.val (sobCompNC1_dCompLvl ℓ δ h0 hmono hℓ hG 0
      ((EscN n ℓ δ h0 hmono).toBase m u) ((EscN n ℓ δ h0 hmono).toBase m h))
  rw [val_toBase_Esc]
  have h1 := sobCompNC1_val_dComp (three_le_lvl ℓ hℓ m) (GWMemoir.Neck.δ_nonneg δ h0 hmono m)
    hG u h
  have h2 := sobCompNC1_val_dComp (three_le_lvl ℓ hℓ 0) (GWMemoir.Neck.δ_nonneg δ h0 hmono 0)
    hG ((EscN n ℓ δ h0 hmono).toBase m u) ((EscN n ℓ δ h0 hmono).toBase m h)
  have e : ∀ (w : EscN n ℓ δ h0 hmono m) x, (fun i => H.val ((EscN n ℓ δ h0 hmono).toBase m w i) x)
      = fun i => H.val (w i) x := fun w x => funext fun i => by
    rw [sobCompNC1_toBase_N, val_toBase_Esc]
  have e2 : ∀ (w : EscN n ℓ δ h0 hmono m) (i : Fin n) x,
      H.val ((EscN n ℓ δ h0 hmono).toBase m w i) x = H.val (w i) x := fun w i x => by
    rw [sobCompNC1_toBase_N, val_toBase_Esc]
  simp only [e2] at h2
  exact h1.trans h2.symm

/-- The composition map `f = G(·)` on `E₀ⁿ`. -/
abbrev sobCompNC1_fSc : EscN n ℓ δ h0 hmono 0 → Esc ℓ δ h0 hmono 0 :=
  sobCompNC1_compLvl ℓ δ h0 hmono hℓ hG hG0 0

/-- The derivative family `Df(x) h = Σ_l ∂_l G(x) h_l`, `x ∈ E₁ⁿ`. -/
def sobCompNC1_DSc (x : EscN n ℓ δ h0 hmono 1) :
    EscN n ℓ δ h0 hmono 0 →L[ℝ] Esc ℓ δ h0 hmono 0 :=
  sobCompNC1_dCompLvl ℓ δ h0 hmono hℓ hG 0 ((EscN n ℓ δ h0 hmono).toBase 1 x)

theorem sobCompNC1_levelMap (m : ℕ) (u : EscN n ℓ δ h0 hmono m) :
    levelMap (sobCompNC1_fSc ℓ δ h0 hmono hℓ hG hG0) m u =
      sobCompNC1_compLvl ℓ δ h0 hmono hℓ hG hG0 m u :=
  levelMap_eq_of_toBase_eq (sobCompNC1_toBase_compLvl ℓ δ h0 hmono hℓ hG hG0 m u)

theorem sobCompNC1_isSc0 : IsSc0 (EscN n ℓ δ h0 hmono) (Esc ℓ δ h0 hmono) univ
    (sobCompNC1_fSc ℓ δ h0 hmono hℓ hG hG0) where
  mem_range m x _ := ⟨sobCompNC1_compLvl ℓ δ h0 hmono hℓ hG hG0 m x,
    sobCompNC1_toBase_compLvl ℓ δ h0 hmono hℓ hG hG0 m x⟩
  continuousOn m := by
    rw [funext (sobCompNC1_levelMap ℓ δ h0 hmono hℓ hG hG0 m)]
    exact (sobCompN_continuous_compH0 (three_le_lvl ℓ hℓ m)
      (GWMemoir.Neck.δ_nonneg δ h0 hmono m) hG hG0).continuousOn

/-- The level-`m` tangent map `(x, h) ↦ (G(x), Σ_l ∂_l G(x) h_l)`. -/
def sobCompNC1_tanLvl (m : ℕ) (p : (EscN n ℓ δ h0 hmono).tangent m) :
    (Esc ℓ δ h0 hmono).tangent m :=
  (sobCompNC1_compLvl ℓ δ h0 hmono hℓ hG hG0 (m + 1) p.1,
    sobCompNC1_dCompLvl ℓ δ h0 hmono hℓ hG m ((EscN n ℓ δ h0 hmono).incl m p.1) p.2)

theorem sobCompNC1_toBase_tanLvl (m : ℕ) (p : (EscN n ℓ δ h0 hmono).tangent m) :
    (Esc ℓ δ h0 hmono).tangent.toBase m (sobCompNC1_tanLvl ℓ δ h0 hmono hℓ hG hG0 m p) =
      tangentMapWith (sobCompNC1_fSc ℓ δ h0 hmono hℓ hG hG0)
        (sobCompNC1_DSc ℓ δ h0 hmono hℓ hG) ((EscN n ℓ δ h0 hmono).tangent.toBase m p) := by
  rw [ScBanach.tangent_toBase, ScBanach.tangent_toBase]
  simp only [tangentMapWith, sobCompNC1_tanLvl]
  refine Prod.ext ?_ ?_
  · change (Esc ℓ δ h0 hmono).shift.toBase m
        (sobCompNC1_compLvl ℓ δ h0 hmono hℓ hG hG0 (m + 1) p.1) =
      levelMap (sobCompNC1_fSc ℓ δ h0 hmono hℓ hG hG0) 1
        ((EscN n ℓ δ h0 hmono).shift.toBase m p.1)
    rw [sobCompNC1_levelMap]
    apply (Esc ℓ δ h0 hmono).toBase_injective 1
    rw [← (Esc ℓ δ h0 hmono).shift_toBase m, sobCompNC1_toBase_compLvl,
      sobCompNC1_toBase_compLvl, ← (EscN n ℓ δ h0 hmono).shift_toBase m]
  · change (Esc ℓ δ h0 hmono).toBase m (sobCompNC1_dCompLvl ℓ δ h0 hmono hℓ hG m
        ((EscN n ℓ δ h0 hmono).incl m p.1) p.2) =
      sobCompNC1_DSc ℓ δ h0 hmono hℓ hG ((EscN n ℓ δ h0 hmono).shift.toBase m p.1)
        ((EscN n ℓ δ h0 hmono).toBase m p.2)
    rw [sobCompNC1_toBase_dCompLvl, sobCompNC1_DSc, ← (EscN n ℓ δ h0 hmono).shift_toBase m,
      ScScale.toBase_succ]

/-- **`u ↦ G(u₁, …, uₙ)` is sc¹** from `(H^{ℓ+m,δ_m})ⁿ` to `H^{ℓ+m,δ_m}`, `ℓ ≥ 3`
(Definition 1.1.15 of the book), with `Df(x) h = Σ_l ∂_l G(x) h_l`. -/
theorem sobCompNC1_isSc1With :
    IsSc1With (E := EscN n ℓ δ h0 hmono) (F := Esc ℓ δ h0 hmono) univ
      (sobCompNC1_fSc ℓ δ h0 hmono hℓ hG hG0) (sobCompNC1_DSc ℓ δ h0 hmono hℓ hG) where
  isSc0 := sobCompNC1_isSc0 ℓ δ h0 hmono hℓ hG hG0
  hasFDerivWithinAt x _ :=
    ((sobCompNC1_hasFDerivAt (three_le_lvl ℓ hℓ 0) (GWMemoir.Neck.δ_nonneg δ h0 hmono 0) hG hG0
      _).comp x ((EscN n ℓ δ h0 hmono).toBase 1).hasFDerivAt).hasFDerivWithinAt
  tangent_isSc0 :=
    { mem_range := fun m p _ => ⟨sobCompNC1_tanLvl ℓ δ h0 hmono hℓ hG hG0 m p,
        sobCompNC1_toBase_tanLvl ℓ δ h0 hmono hℓ hG hG0 m p⟩
      continuousOn := fun m => by
        have e : levelMap (tangentMapWith (sobCompNC1_fSc ℓ δ h0 hmono hℓ hG hG0)
            (sobCompNC1_DSc ℓ δ h0 hmono hℓ hG)) m = sobCompNC1_tanLvl ℓ δ h0 hmono hℓ hG hG0 m :=
          funext fun p => levelMap_eq_of_toBase_eq
            (sobCompNC1_toBase_tanLvl ℓ δ h0 hmono hℓ hG hG0 m p)
        rw [e]
        refine Continuous.continuousOn ?_
        refine ((sobCompN_continuous_compH0 (three_le_lvl ℓ hℓ (m + 1))
          (GWMemoir.Neck.δ_nonneg δ h0 hmono (m + 1)) hG hG0).comp continuous_fst).prodMk ?_
        exact ((sobCompNC1_continuous_dComp (three_le_lvl ℓ hℓ m)
          (GWMemoir.Neck.δ_nonneg δ h0 hmono m) hG).comp
          (((EscN n ℓ δ h0 hmono).incl m).continuous.comp continuous_fst)).clm_apply
            continuous_snd }

theorem sobCompNC1_isSc1 : IsSc1 (E := EscN n ℓ δ h0 hmono) (F := Esc ℓ δ h0 hmono) univ
    (sobCompNC1_fSc ℓ δ h0 hmono hℓ hG hG0) :=
  (sobCompNC1_isSc1With ℓ δ h0 hmono hℓ hG hG0).isSc1

end Sc

/-! ## 3. The shift with a parameter `c ∈ ℝⁿ` -/

section Shift

variable {δ : ℝ} {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ) {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)

/-- `G_c(y) = G(c + y) - G(c)`. -/
def sobCompNC1_Gc (G : (Fin n → ℝ) → ℝ) (c y : Fin n → ℝ) : ℝ := G (c + y) - G c

include hG in
lemma sobCompNC1_contDiff_Gc (c : Fin n → ℝ) : ContDiff ℝ ∞ (sobCompNC1_Gc G c) :=
  (hG.comp (contDiff_const.add contDiff_id)).sub contDiff_const

lemma sobCompNC1_Gc_zero (G : (Fin n → ℝ) → ℝ) (c : Fin n → ℝ) : sobCompNC1_Gc G c 0 = 0 := by
  simp [sobCompNC1_Gc]

lemma sobCompNC1_pd_Gc (c : Fin n → ℝ) (l : Fin n) (y : Fin n → ℝ) :
    sobCompNC1_pd (sobCompNC1_Gc G c) l y = sobCompNC1_pd G l (c + y) := by
  simp only [sobCompNC1_pd]
  change fderiv ℝ (fun y => G (c + y) - G c) y _ = _
  rw [fderiv_sub_const, fderiv_comp_add_left]

/-- `G(c + r) - G(c)` is the composition with `G_c`. -/
theorem sobCompNC1_compShift_eq (c : Fin n → ℝ) (r : Fin n → H k hδ) :
    sobCompN_compShift hk hδ hG c r =
      sobCompN_compH0 hk hδ (sobCompNC1_contDiff_Gc hG c) (sobCompNC1_Gc_zero G c) r :=
  sobCompN_eq_compH0 hk hδ _ _ (sobCompN_val_compShift hk hδ hG c r)

/-- **`r ↦ G(c + r) - G(c)` is differentiable** with derivative `h ↦ Σ_l ∂_l G(c + r) h_l`. -/
theorem sobCompNC1_compShift_hasFDerivAt (c : Fin n → ℝ) (r : Fin n → H k hδ) :
    HasFDerivAt (sobCompN_compShift hk hδ hG c)
      (sobCompNC1_dComp hk hδ (sobCompNC1_contDiff_Gc hG c) r) r := by
  rw [funext (sobCompNC1_compShift_eq hk hδ hG c)]
  exact sobCompNC1_hasFDerivAt hk hδ _ _ r

/-- **`r ↦ G(c + r) - G(c)` is `C¹`** on `(H^{k,δ})ⁿ`. -/
theorem sobCompNC1_compShift_contDiff_one (c : Fin n → ℝ) :
    ContDiff ℝ 1 (sobCompN_compShift hk hδ hG c) := by
  rw [funext (sobCompNC1_compShift_eq hk hδ hG c)]
  exact sobCompNC1_contDiff_one hk hδ _ _

/-- The derivative represents `Σ_l ∂_l G(c + r) h_l`. -/
lemma sobCompNC1_compShift_val_dComp (c : Fin n → ℝ) (r h : Fin n → H k hδ) :
    (H.val (sobCompNC1_dComp hk hδ (sobCompNC1_contDiff_Gc hG c) r h) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, sobCompNC1_pd G l (c + fun m => H.val (r m) x) * H.val (h l) x := by
  filter_upwards [sobCompNC1_val_dComp hk hδ (sobCompNC1_contDiff_Gc hG c) r h] with x hx
  rw [hx]
  exact Finset.sum_congr rfl fun l _ => by rw [sobCompNC1_pd_Gc]

/-- The coefficient blocks of the derivative are shifted compositions of `∂_l G`. -/
lemma sobCompNC1_dG1_Gc (c : Fin n → ℝ) (l : Fin n) (r : Fin n → H k hδ) :
    sobCompNC1_dG1 hk hδ (sobCompNC1_contDiff_Gc hG c) l r =
      sobCompN_compShift hk hδ (sobCompNC1_contDiff_pd hG l) c r := by
  refine sobCompN_eq_compShift hk hδ (sobCompNC1_contDiff_pd hG l) ?_
  filter_upwards [sobCompNC1_val_dG1 hk hδ (sobCompNC1_contDiff_Gc hG c) l r] with x hx
  rw [hx, sobCompNC1_pdS, sobCompNC1_pd_Gc, sobCompNC1_pd_Gc, add_zero]

omit hG in
/-- The difference of two coefficient operators. -/
lemma sobCompNC1_dCompL_sub {F : (Fin n → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (l : Fin n)
    (u u' : Fin n → H k hδ) (x : H k hδ) :
    sobCompNC1_dCompL hk hδ hF l u x - sobCompNC1_dCompL hk hδ hF l u' x =
      mulB hk hδ (sobCompNC1_dG1 hk hδ hF l u - sobCompNC1_dG1 hk hδ hF l u') x := by
  have e1 : sobCompNC1_dCompL hk hδ hF l u x =
      sobCompNC1_pd F l 0 • x + mulB hk hδ (sobCompNC1_dG1 hk hδ hF l u) x := rfl
  have e2 : sobCompNC1_dCompL hk hδ hF l u' x =
      sobCompNC1_pd F l 0 • x + mulB hk hδ (sobCompNC1_dG1 hk hδ hF l u') x := rfl
  rw [e1, e2, map_sub, sub_apply]
  abel

/-- **The derivative is Lipschitz in `r` on balls, uniformly in `‖c‖ ≤ ρ`**: the estimate behind
Prop 4.12 (3). -/
theorem sobCompNC1_compShift_dComp_lip (ρ R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ c : Fin n → ℝ, ‖c‖ ≤ ρ →
    ∀ r r' : Fin n → H k hδ, ‖r‖ ≤ R → ‖r'‖ ≤ R →
      ‖sobCompNC1_dComp hk hδ (sobCompNC1_contDiff_Gc hG c) r -
        sobCompNC1_dComp hk hδ (sobCompNC1_contDiff_Gc hG c) r'‖ ≤ C * ‖r - r'‖ := by
  choose L hL0 hL using fun l : Fin n =>
    sobCompN_compShift_lip hk hδ (sobCompNC1_contDiff_pd hG l) ρ R
  set L' := ∑ l, L l
  have hL' : 0 ≤ L' := Finset.sum_nonneg fun l _ => hL0 l
  have hC := Cm_nonneg k δ
  refine ⟨n * (Cm k δ * L'), by positivity, fun c hc r r' hr hr' => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  have e : (sobCompNC1_dComp hk hδ (sobCompNC1_contDiff_Gc hG c) r -
      sobCompNC1_dComp hk hδ (sobCompNC1_contDiff_Gc hG c) r') h =
      ∑ l, mulB hk hδ (sobCompN_compShift hk hδ (sobCompNC1_contDiff_pd hG l) c r -
        sobCompN_compShift hk hδ (sobCompNC1_contDiff_pd hG l) c r') (h l) := by
    rw [sub_apply, sobCompNC1_dComp_apply, sobCompNC1_dComp_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [sobCompNC1_dCompL_sub, sobCompNC1_dG1_Gc hk hδ hG c l r,
      sobCompNC1_dG1_Gc hk hδ hG c l r']
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ l, ‖mulB hk hδ (sobCompN_compShift hk hδ (sobCompNC1_contDiff_pd hG l) c r -
      sobCompN_compShift hk hδ (sobCompNC1_contDiff_pd hG l) c r') (h l)‖ ≤
      Cm k δ * L' * ‖r - r'‖ * ‖h‖ := by
    intro l
    have h1 : L l ≤ L' := Finset.single_le_sum (fun l _ => hL0 l) (Finset.mem_univ l)
    calc _ ≤ Cm k δ * ‖sobCompN_compShift hk hδ (sobCompNC1_contDiff_pd hG l) c r -
          sobCompN_compShift hk hδ (sobCompNC1_contDiff_pd hG l) c r'‖ * ‖h l‖ :=
          norm_mulB_le hk hδ _ _
      _ ≤ Cm k δ * (L' * ‖r - r'‖) * ‖h‖ := by
          gcongr
          · exact (hL l c hc r r' hr hr').trans (by gcongr)
          · exact norm_le_pi_norm h l
      _ = _ := by ring
  refine (Finset.sum_le_sum fun l _ => hterm l).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Shift

end GWMemoir.SobCompNC1
