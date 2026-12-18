import GWMemoir.P1NN24

/-!
# Two ghost-bubble charts of one stratum: the neck block of the rest at the node of the main sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66: the neck
blocks `(c, β⁺(v⁺ − c))`) and Lemmas 3.14–3.17 (the transitions between charts of the same type),
for the ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

`GWMemoir.P1NN24` reads the rest `ζ' = p1nnRest χ η'` of the new section near the node and
computes its neck representative at the node `inl e₂` of the main sphere from a far
representative `r_f` (`GWMemoir.p1nn_rest_neck_far`): `(1 − κ) r_f − κ β⁺ c`, with
`κ = p1nnKapN`.  Here this is an sc-operator on the neck blocks:

* `p1nnOmK = 1 − κ` (smooth, `0` on `s < 3/2`, `1` on `s ≥ 13/8`, all derivatives bounded:
  `p1nn_mult_omK`) and `p1nnKB = κ β⁺` (a test function on the cylinder, supported in
  `0 ≤ s ≤ 13/8`: `p1nn_isTest_kb`);
* **`p1nnNOp`**: the sc-operator `(c, r) ↦ (c, (1 − κ) r − c κ β⁺)` on `ℝ ⊕ H^{3+m,δ_m}(ℝ × S¹)`,
  and **`p1nnNPi`** the same on the pairs of neck blocks `p1mcNB`;
* **`p1nn_restNeck_isScSmooth`**: `p1nnNPi ∘ p1nnFar` is sc-smooth on the domain of the far neck
  map;
* **`p1nn_restNeck_rep`**: a block `(c, r_f)` with `c` the neck constant of `η` and `r_f` the neck
  representative of `η` almost everywhere on `s ≥ 3/2` (in `p1NAtlas`) is sent to the neck block
  of the rest `p1nnRest p1nnChiN η` in the constant atlas;
* **`p1nn_restNeck_tau_small`**: with `GWMemoir.p1nn_far_rep_tau_small`, the map
  `p1nnNPi ∘ p1nnFar` at the old block of a small `x` gives the neck block of the rest of the new
  section `η'_x` at `inl e₂`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The multiplier `1 − κ` and the vector `κ β⁺` -/

section Mult

/-- `H` is smooth. -/
lemma contDiff_p1nnHs : ContDiff ℝ ∞ p1nnHs := by
  have e : p1nnHs = fun s => 2 / (1 + Real.exp (-2 * Real.pi * s) ^ 2) - 1 := funext p1nnHs_eq
  rw [e]
  refine ContDiff.sub (ContDiff.div contDiff_const (contDiff_const.add
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).pow 2)) fun s => by positivity)
    contDiff_const

/-- `1 − κ(s)`. -/
def p1nnOmK (s : ℝ) : ℝ := 1 - p1nnKapN s

lemma p1nnOmK_eq (s : ℝ) : p1nnOmK s = Real.smoothTransition ((p1nnHs (s + 1) - p1nnHs (5 / 2)) /
    (p1nnHs (21 / 8) - p1nnHs (5 / 2))) := by
  simp only [p1nnOmK, p1nnKapN, sub_sub_cancel]

lemma contDiff_p1nnOmK : ContDiff ℝ ∞ p1nnOmK := by
  have e : p1nnOmK = fun s => Real.smoothTransition ((p1nnHs (s + 1) - p1nnHs (5 / 2)) /
      (p1nnHs (21 / 8) - p1nnHs (5 / 2))) := funext p1nnOmK_eq
  rw [e]
  exact Real.smoothTransition.contDiff.comp
    (((contDiff_p1nnHs.comp (contDiff_id.add contDiff_const)).sub contDiff_const).div_const _)

lemma contDiff_p1nnKapN : ContDiff ℝ ∞ p1nnKapN := by
  have e : p1nnKapN = fun s => 1 - p1nnOmK s := by funext s; simp [p1nnOmK]
  rw [e]; exact contDiff_const.sub contDiff_p1nnOmK

lemma p1nnOmK_zero {s : ℝ} (hs : s < 3 / 2) : p1nnOmK s = 0 := by
  rw [p1nnOmK, p1nnKapN_one hs, sub_self]

lemma p1nnOmK_one {s : ℝ} (hs : 13 / 8 ≤ s) : p1nnOmK s = 1 := by
  rw [p1nnOmK_eq]
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : p1nnHs (21 / 8) ≤ p1nnHs (s + 1) := p1nnHs_mono (by linarith)
  have h2 := p1nnChiN_lohi
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma p1nnKapN_zero {s : ℝ} (hs : 13 / 8 ≤ s) : p1nnKapN s = 0 := by
  have := p1nnOmK_one hs
  rw [p1nnOmK] at this; linarith

lemma p1nnOmK_mem (s : ℝ) : 0 ≤ p1nnOmK s ∧ p1nnOmK s ≤ 1 := by
  rw [p1nnOmK_eq]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- **`1 − κ` has bounded derivatives of every order.** -/
lemma p1nn_mult_omK (m : ℕ) : Mult m p1nnOmK := by
  refine Neck.mult_of_deriv contDiff_p1nnOmK (C := 1) (fun s => ?_) ?_ m
  · rw [abs_le]; constructor <;> linarith [(p1nnOmK_mem s).1, (p1nnOmK_mem s).2]
  · refine Neck.hasCompactSupport_deriv_of_locConst (a := 3 / 2) (b := 13 / 8) fun s hs => ?_
    simp only [mem_Icc, not_and_or, not_le] at hs
    rcases hs with hs | hs
    · filter_upwards [Iio_mem_nhds hs] with y hy
      rw [p1nnOmK_zero hy, p1nnOmK_zero hs]
    · filter_upwards [Ioi_mem_nhds hs] with y hy
      rw [p1nnOmK_one (le_of_lt hy), p1nnOmK_one hs.le]

/-- `κ β⁺` on the cylinder. -/
def p1nnKB (x : ℝ × ℝ) : ℝ := p1nnKapN x.1 * Real.smoothTransition x.1

/-- **`κ β⁺` is a test function** (supported in `0 ≤ s ≤ 13/8`). -/
lemma p1nn_isTest_kb : IsTest p1nnKB := by
  refine isTest_of_s (χ := fun s => p1nnKapN s * Real.smoothTransition s)
    (contDiff_p1nnKapN.mul Real.smoothTransition.contDiff) (R := 2) fun s hs => ?_
  rcases le_or_gt 0 s with h | h
  · rw [abs_of_nonneg h] at hs
    rw [p1nnKapN_zero (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos h.le, mul_zero]

end Mult

/-! ## 2. The neck operator `(c, r) ↦ (c, (1 − κ) r − c κ β⁺)` -/

section Op

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `κ β⁺` at level `m`. -/
def p1nnKBH (m : ℕ) : H (3 + m) (Neck.δ_nonneg δ h0 hmono m) :=
  toH (3 + m) (Neck.δ_nonneg δ h0 hmono m) p1nn_isTest_kb

lemma p1nn_val_kbh (m n : ℕ) :
    valCLM (3 + m) (Neck.δ_nonneg δ h0 hmono m) (p1nnKBH δ h0 hmono m) =
      valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n) (p1nnKBH δ h0 hmono n) :=
  Lp.ext ((Neck.val_toH p1nn_isTest_kb).trans (Neck.val_toH p1nn_isTest_kb).symm)

/-- The level-`m` map `(c, r) ↦ (c, (1 − κ) r − c κ β⁺)`. -/
def p1nnNLvl (m : ℕ) : (Neck.scCylC δ h0 hmono) m →L[ℝ] (Neck.scCylC δ h0 hmono) m :=
  (ContinuousLinearMap.fst ℝ ℝ ((Neck.scCyl δ h0 hmono) m)).prod
    ((Neck.mulHL (hδ := Neck.δ_nonneg δ h0 hmono m) p1nnOmK (p1nn_mult_omK (3 + m))).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Neck.scCyl δ h0 hmono) m)) -
      (ContinuousLinearMap.fst ℝ ℝ ((Neck.scCyl δ h0 hmono) m)).smulRight
        (p1nnKBH δ h0 hmono m))

lemma p1nnNLvl_apply (m : ℕ) (b : (Neck.scCylC δ h0 hmono) m) :
    p1nnNLvl δ h0 hmono m b = (b.1, Neck.mulHL (hδ := Neck.δ_nonneg δ h0 hmono m) p1nnOmK
      (p1nn_mult_omK (3 + m)) b.2 - b.1 • p1nnKBH δ h0 hmono m) := rfl

/-- **The neck operator** `(c, r) ↦ (c, (1 − κ) r − c κ β⁺)` on `ℝ ⊕ H^{3+m,δ_m}(ℝ × S¹)`. -/
def p1nnNOp : ScOperator (Neck.scCylC δ h0 hmono) (Neck.scCylC δ h0 hmono) where
  lvl := p1nnNLvl δ h0 hmono
  incl_comm m x := by
    obtain ⟨c, r⟩ := x
    refine Prod.ext rfl ?_
    apply valCLM_injective (m := 3 + m) (hδ := Neck.δ_nonneg δ h0 hmono m)
    change valCLM (3 + (m + 1)) (Neck.δ_nonneg δ h0 hmono (m + 1))
        (Neck.mulHL p1nnOmK (p1nn_mult_omK (3 + (m + 1))) r - c • p1nnKBH δ h0 hmono (m + 1)) =
      valCLM (3 + m) (Neck.δ_nonneg δ h0 hmono m)
        (Neck.mulHL p1nnOmK (p1nn_mult_omK (3 + m)) ((Neck.scCyl δ h0 hmono).incl m r) -
          c • p1nnKBH δ h0 hmono m)
    rw [map_sub, map_sub, map_smul, map_smul,
      Neck.val_mulHL_eq p1nnOmK _ _ r ((Neck.scCyl δ h0 hmono).incl m r) rfl,
      p1nn_val_kbh δ h0 hmono (m + 1) m]

/-- **The neck operator on the pairs of neck blocks.** -/
def p1nnNPi : ScOperator (p1mcNB δ h0 hmono) (p1mcNB δ h0 hmono) where
  lvl m := ContinuousLinearMap.pi fun k =>
    ((p1nnNOp δ h0 hmono).lvl m).comp (ContinuousLinearMap.proj k)
  incl_comm m x := funext fun k => (p1nnNOp δ h0 hmono).incl_comm m (x k)

lemma p1nnNPi_apply (b : (p1mcNB δ h0 hmono) 0) (k : Fin p1mcN) :
    p1nnNPi δ h0 hmono 0 b k = p1nnNLvl δ h0 hmono 0 (b k) := rfl

/-- The constant is kept. -/
lemma p1nnNPi_fst (b : (p1mcNB δ h0 hmono) 0) (k : Fin p1mcN) :
    (p1nnNPi δ h0 hmono 0 b k).1 = (b k).1 := rfl

/-- **The remainder**: `(1 − κ) r − c κ β⁺` almost everywhere. -/
lemma p1nnNPi_snd (b : (p1mcNB δ h0 hmono) 0) (k : Fin p1mcN) :
    (H.val (p1nnNPi δ h0 hmono 0 b k).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      (1 - p1nnKapN x.1) * (H.val (b k).2 : ℝ × ℝ → ℝ) x -
        p1nnKapN x.1 * (Real.smoothTransition x.1 * (b k).1) := by
  have e : (p1nnNPi δ h0 hmono 0 b k).2 = Neck.mulHL (hδ := Neck.δ_nonneg δ h0 hmono 0) p1nnOmK
      (p1nn_mult_omK (3 + 0)) (b k).2 - (b k).1 • p1nnKBH δ h0 hmono 0 := rfl
  have h1 := Neck.val_mulHL (hδ := Neck.δ_nonneg δ h0 hmono 0) p1nnOmK (p1nn_mult_omK (3 + 0))
    (b k).2
  have h2 := Neck.val_toH (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0) p1nn_isTest_kb
  have h3 := Lp.coeFn_sub
    (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (Neck.mulHL p1nnOmK (p1nn_mult_omK (3 + 0))
      (b k).2))
    ((b k).1 • valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (p1nnKBH δ h0 hmono 0))
  have h4 := Lp.coeFn_smul (b k).1
    (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (p1nnKBH δ h0 hmono 0))
  rw [e]
  change (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (Neck.mulHL p1nnOmK
    (p1nn_mult_omK (3 + 0)) (b k).2 - (b k).1 • p1nnKBH δ h0 hmono 0) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
  rw [map_sub, map_smul]
  filter_upwards [h1, h2, h3, h4] with x e1 e2 e3 e4
  rw [e3, Pi.sub_apply, e1, e4, Pi.smul_apply, smul_eq_mul]
  change p1nnOmK x.1 * _ - (b k).1 * (valCLM (3 + 0) _ (toH (3 + 0) _ p1nn_isTest_kb) : ℝ × ℝ → ℝ) x
    = _
  rw [e2, p1nnKB, p1nnOmK]
  have hv : (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (b k).2 : ℝ × ℝ → ℝ) =
      (H.val (b k).2 : ℝ × ℝ → ℝ) := rfl
  rw [hv]; ring

end Op

/-! ## 3. The neck block of the rest from the far neck map -/

section Far

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {Y : ScBanach} {d : ℕ} {G : (Fin d → ℝ) × E2 → E2} (hG : ContDiff ℝ ∞ G)
variable {U : Set (Y 0)} (hU : IsOpen U) {g : Y 0 → (ScBanach.const E2) 0}
  (hgc : ContinuousOn g U) (hgs : IsScSmooth U g)
  {wf : Y 0 → (ScBanach.const (Fin d → ℝ)) 0} (hws : IsScSmooth U wf)
  {B : Set (ℂ × E2)} (hB : IsOpen B) {Λ dd : ℂ × E2 → ℂ} (hd : ContDiff ℝ ∞ dd)
  (hΛ : ContDiff ℝ ∞ Λ) (hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8)
  (hBs : ∀ p ∈ B, ‖Λ p - 1‖ ≤ Neck.Trans257.lift257_η / 2)
  {Ub : (p1mcNU δ h0 hmono) 0} (hUb : Ub ∈ (p1mcNU δ h0 hmono).smooth)

include hU hgc hgs hws hB hd hΛ hΛb hBs hUb in
/-- **The neck map of the rest is sc-smooth**: `(y, b) ↦ p1nnNPi(p1nnFar(y, b))` on the domain
of the far neck map. -/
theorem p1nn_restNeck_isScSmooth :
    IsScSmooth (p1nnFarDom δ h0 hmono U g B) fun yb =>
      p1nnNPi δ h0 hmono 0
        (p1nnFar δ h0 hmono hG (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) wf g Ub yb) := by
  have hDd : IsScDomain (Y.prod (p1mcNB δ h0 hmono)) (p1nnFarDom δ h0 hmono U g B) :=
    p1nsi_isScDomain (p1nn_isOpen_farDom δ h0 hmono hU hgc hB)
  exact IsScSmooth.comp hDd (isScDomain_univ _)
    ((p1nnNPi δ h0 hmono).isScSmooth (isScDomain_univ _))
    (p1nn_far_isScSmooth δ h0 hmono hG hU hgc hgs hws hB hd hΛ hΛb hBs hUb) (mapsTo_univ _ _)

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)

include hA in
/-- **The neck block of the rest at `inl e₂`**: a block `(c, r_f)` with `c` the neck constant of
`η` and `r_f` its neck representative almost everywhere on `s ≥ 3/2` (in `p1NAtlas`) is sent by
`p1nnNPi` to the neck block of `p1nnRest p1nnChiN η` in the constant atlas. -/
theorem p1nn_restNeck_rep (hs : ∀ j, A.s0 j = 1) (η : Section E2 twoSpheres) {j : Fin A.nn}
    (hj : A.node j = Sum.inl (pt 2)) (b : (p1mcNB δ h0 hmono) 0) (k : Fin p1mcN)
    (hc : (b k).1 = neckConst (p1NAtlas A hA) j k η)
    (hr : ∀ᵐ x ∂cyl, 3 / 2 ≤ x.1 →
      (H.val (b k).2 : ℝ × ℝ → ℝ) x = neckRep (p1NAtlas A hA) j k η x) :
    (p1nnNPi δ h0 hmono 0 b k).1 = neckConst (p1nsCst E2 A) j k (p1nnRest p1nnChiN η) ∧
      (H.val (p1nnNPi δ h0 hmono 0 b k).2 : ℝ × ℝ → ℝ) =ᵐ[cyl]
        neckRep (p1nsCst E2 A) j k (p1nnRest p1nnChiN η) := by
  obtain ⟨-, -, -, hχ0, hκ⟩ := p1nn_chiN_spec hA hs
  refine ⟨by rw [p1nnNPi_fst, hc, p1nn_rest_neckConst hA hχ0 η j k], ?_⟩
  have h := p1nn_rest_neck_far hA hs hχ0 η hj k (κ := p1nnKapN) (hκ j hj)
    (fun s hs => p1nnKapN_one hs) hr
  filter_upwards [p1nnNPi_snd δ h0 hmono b k, h] with x e1 e2
  rw [e1, e2, hc]

variable (hD : P1NDense hA δ h0 hmono)

include hA in
/-- **The neck block of the rest of the transition over `a = 0` for small sections**, at the
node `inl e₂`: there is `r > 0` such that for `‖x‖ < r` and the data of
`GWMemoir.p1nn_far_rep_tau_small`, `p1nnNPi ∘ p1nnFar` at the old block of `x` is the neck block
of the rest `p1nnRest p1nnChiN η'_x` in the constant atlas. -/
theorem p1nn_restNeck_tau_small (sp : Fin 3) (hs : ∀ j, A.s0 j = 1) {j : Fin A.nn}
    (hj : A.node j = Sum.inl (pt 2)) :
    ∃ r : ℝ, 0 < r ∧ ∀ (x x' : (p1NEuSc hA δ h0 hmono hD) 0), ‖x‖ < r →
      ∀ {c c' : p1Conf3}
        (hg : ∀ v : E2, ‖v‖ < 1 → (p1MobInv c' ∘ p1Mob c) ((φ₂).symm v) ∈ (φ₂).source)
        {Y : ScBanach} {d : ℕ} {g : Y 0 → (ScBanach.const E2) 0}
        {wf : Y 0 → (ScBanach.const (Fin d → ℝ)) 0} {z : S2} {κ₀ : E2} {ρ : ℝ}
        {Λ dd : ℂ × E2 → ℂ} (_hd : ContDiff ℝ ∞ dd) (_hΛ : ContDiff ℝ ∞ Λ)
        (_hΛb : ∀ p, ‖Λ p - 1‖ ≤ 1 / 8) (_hF : P1NNFam1 z κ₀ ρ Λ dd)
        (hδ : ∀ n, δ n < 2 * Real.pi)
        (yb : (Y.prod (p1mcNB δ h0 hmono)) 0) (_hyb : g yb.1 ∈ ball κ₀ ρ)
        (hq0 : (extChartAt 𝓘(ℝ, E2) z).symm (g yb.1) ≠ pt 0)
        (hq2 : (extChartAt 𝓘(ℝ, E2) z).symm (g yb.1) ≠ pt 2)
        (_hτ : ∀ y, p1NEta hA δ h0 hmono hD x' y = p1NLocInv (p1NFold y)
          (p1MobInv c' (p1nnU0 c x
            ((p1nnDom sp ((extChartAt 𝓘(ℝ, E2) z).symm (g yb.1)) hq0 hq2).φ y))))
        (_hyb2 : yb.2 = p1nnOldB δ h0 hmono j x.1) (k : Fin p1mcN),
      (p1nnNPi δ h0 hmono 0 (p1nnFar δ h0 hmono
          (contDiff_p1nnGExt (p1nn_contMDiff_mobG c c') hg d)
          (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) wf g (p1nnBg hA δ h0 hmono hδ j) yb) k).1 =
        neckConst (p1nsCst E2 A) j k (p1nnRest p1nnChiN (p1NEta hA δ h0 hmono hD x')) ∧
      (H.val (p1nnNPi δ h0 hmono 0 (p1nnFar δ h0 hmono
          (contDiff_p1nnGExt (p1nn_contMDiff_mobG c c') hg d)
          (Neck.Trans257.lift257_Ψ dd (p1nnRc Λ)) wf g (p1nnBg hA δ h0 hmono hδ j) yb) k).2 :
            ℝ × ℝ → ℝ) =ᵐ[cyl]
        neckRep (p1nsCst E2 A) j k (p1nnRest p1nnChiN (p1NEta hA δ h0 hmono hD x')) := by
  obtain ⟨r, hr, hR⟩ := p1nn_far_rep_tau_small hA δ h0 hmono hD sp hj (hs j)
  refine ⟨r, hr, fun x x' hx c c' hg Y d g wf z κ₀ ρ Λ dd hd hΛ hΛb hF hδ yb hyb hq0 hq2 hτ
    hyb2 k => ?_⟩
  obtain ⟨h1, h2⟩ := hR x x' hx hg hd hΛ hΛb hF hδ yb hyb hq0 hq2 hτ hyb2 k
  exact p1nn_restNeck_rep δ h0 hmono hA hs _ hj _ k h1 h2

end Far

end GWMemoir
