import GWMemoir.General.JFamilyCrossFill

/-!
# The estimates for maps given by coefficients on good data

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.5, Propositions 4.23 and 4.25.

Let `D` be good data and `g : (a, v, η) ↦ g(a, v, η) ∈ F` a map whose forms are given in the blocks of the atlas by coefficients
(`FillData.IsJet`).  The filled section `f̂` and the map `ĝ_S` of `GoodData.crossFill` are of this kind.

## Main results

* `GoodData.levelMap_of_jet`, `GoodData.scDeriv_of_jet`, `GoodData.levelDeriv_of_jet`: the map and its derivative in the direction of
  `η` on the levels; for `p` on the level `n + 1` the derivative acts on the level `n`;
* **`GoodData.contDiffOn_of_jet`**: Proposition 4.23 (2): `η ↦ g(a, v, η)` is of class `C¹` on every level;
* **`GoodData.contraction_of_jet`**: Proposition 4.25;
* **`GoodData.exists_bound_of_jet`**: `|D₃g(x) h|_n ≤ C |h|_n` for `x` near a point in the norm of the level `n`;
* **`GoodData.contDiffOn_crossFill`**, **`GoodData.contraction_crossFill`**, **`GoodData.exists_bound_crossFill`**: the case of `ĝ_S`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open HolAtlas (rd)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodData

variable {D : GoodData α} {J : AlmostComplexStructure E Q} {β : ℝ → ℝ} (hβ : IsCutoff β) (hU : D.IsShort J)
  {p₀ : D.ParSp 0} (hp₀ : p₀ ∈ D.fillDom)

/-! ## 1. The maps on the levels -/

section Jet

variable {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {O : D.A.ι → Set (D.family.𝔡.E × ℂ × V₁)}
  {Λ : D.A.ι → D.family.𝔡.E × ℂ × V₁ → ℝ × V₁ × V₁ →L[ℝ] E} {r : E × E →L[ℝ] V₁}
  {Φ₁ Φ₂ : nodalPts α.dom → V₂ → V₂ →L[ℝ] E} {P₁ P₂ : nodalPts α.dom → V₂ →L[ℝ] E}
  {R : (E × E) × (E × E) →L[ℝ] V₂}
  {B : (D.fillData hβ hU (D.secMem hp₀)).par 0 → Form E α.dom}
  (H : (D.fillData hβ hU (D.secMem hp₀)).IsJet (fun p _ => B p) O Λ r Φ₁ Φ₂ P₁ P₂ R)
  {g : D.ParSp 0 → D.Fu J 0} (hg : ∀ p ∈ D.fillNear hβ hU hp₀, D.formOf J (g p) = B (D.parInc 0 p))
  {N : Set (D.ParSp 0)} (hN : IsOpen N) (hNs : N ⊆ D.fillNear hβ hU hp₀)

include hg hNs in
/-- **The map on the level `n`.** -/
theorem levelMap_of_jet {n : ℕ} {p : D.ParSp n} (hp : p ∈ D.ParSp.lvlSet N n) :
    levelMap (F := D.Fu J) g n p = H.lvl n (D.parInc n p) 0 := by
  have hm := parInc_mem_lvl hβ hU hp₀ hNs hp
  have h1 : D.centre.form (D.fillData hβ hU (D.secMem hp₀)).JJ
      ((D.centre.forms (D.fillData hβ hU (D.secMem hp₀)).JJ).toBase n (H.lvl n (D.parInc n p) 0)) =
        B (D.parInc 0 (D.ParSp.toBase n p)) := by
    rw [H.toBase_lvl hm, H.form_fam hm]
    exact congrArg _ (toBase_parInc n p)
  exact levelMap_eq_of_toBase_eq (D.centre.form_injective (JJ := D.JJ J)
    (h1.trans (hg _ (hNs hp)).symm))

variable (hf : IsScSmooth N g)

include hg hN hNs hf in
/-- The derivative of the map in the direction of `η`. -/
theorem scDeriv_of_jet {x : D.ParSp 1} (hx : x ∈ D.ParSp.lvlSet N 1) {k : D.ParSp 0} (hk : k ∈ D.etaSub) :
    scDeriv N g x k = H.levelOp 0 (D.parInc 0 (D.ParSp.toBase 1 x)) (D.secPart 0 k) := by
  have hx0 : D.ParSp.toBase 1 x ∈ N := hx
  have hfd := p1ncd_hasFDerivAt hN hf.isSc1 hx
  have key : ∀ w : D.Eu 1, scDeriv N g x (D.etaInc (D.Eu.toBase 1 w)) =
      H.levelOp 0 (D.parInc 0 (D.ParSp.toBase 1 x)) (D.secPart 0 (D.etaInc (D.Eu.toBase 1 w))) := fun w => by
    have ek : D.ParSp.toBase 1 ((0, (0, w)) : D.ParSp 1) = D.etaInc (D.Eu.toBase 1 w) :=
      Prod.ext (toBase_fst 1 _) (Prod.ext (toBase_snd_fst 1 _) (toBase_snd_snd 1 _))
    have hm : D.etaInc (D.Eu.toBase 1 w) ∈ D.ParSp.levelSub D.etaSub 0 := by
      rw [ScBanach.levelSub_zero]; exact ⟨rfl, rfl, trivial⟩
    have h1 := hasDerivAt_line hfd ((0, (0, w)) : D.ParSp 1)
    rw [ContinuousLinearMap.comp_apply, ek] at h1
    have hp := parInc_mem_lvl (n := 0) hβ hU hp₀ hNs hx0
    have h2 := (H.dirJet 0).der₁ _ hp (D.secPart 0 (D.etaInc (D.Eu.toBase 1 w)))
    rw [FillData.IsJet.levelOp, (H.dirJet 0).op_apply hp]
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    have hc : Continuous fun t : ℝ => D.ParSp.toBase 1 (x + t • ((0, (0, w)) : D.ParSp 1)) :=
      (D.ParSp.toBase 1).continuous.comp (by fun_prop)
    have hev : ∀ᶠ t : ℝ in 𝓝 0, D.ParSp.toBase 1 (x + t • ((0, (0, w)) : D.ParSp 1)) ∈ N :=
      hc.continuousAt.preimage_mem_nhds (hN.mem_nhds (by rw [zero_smul, add_zero]; exact hx0))
    filter_upwards [hev] with t ht
    have e1 := levelMap_of_jet (n := 0) hβ hU hp₀ H hg hNs ht
    rw [levelMap_zero] at e1
    refine e1.trans ?_
    rw [map_add, map_smul, ek, map_add, map_smul, parInc_of_mem hβ hU hm]
  have hd : DenseRange (D.Eu.toBase 1) := D.Eu.denseRange_inclK 0 1
  have h3 := congrFun (hd.equalizer
    ((scDeriv N g x).continuous.comp D.etaInc.continuous)
    ((H.levelOp 0 (D.parInc 0 (D.ParSp.toBase 1 x))).continuous.comp
      ((D.secPart 0).continuous.comp D.etaInc.continuous)) (funext key)) k.2.2
  have e : D.etaInc k.2.2 = k :=
    Prod.ext (show (0 : α.dom.nodes → ℂ) = k.1 from hk.1.symm)
      (Prod.ext (show (0 : D.family.𝔡.E) = k.2.1 from hk.2.1.symm) rfl)
  simp only [Function.comp_apply, e] at h3
  exact h3

include hg hN hNs hf in
/-- **`D₃g(p)` on the level `n` without loss of level**: for `p` on the level `n + 1` it is the operator of the data at `p`
as a point of the level `n`. -/
theorem levelDeriv_of_jet {n : ℕ} {x : D.ParSp (n + 1)} (hx : x ∈ D.ParSp.lvlSet N (n + 1)) {k : D.ParSp n}
    (hk : k ∈ D.ParSp.levelSub D.etaSub n) :
    levelDeriv (scDeriv N g) n x k =
      H.levelOp n (D.parInc n (D.ParSp.incl n x)) (D.secPart n k) := by
  refine (D.Fu J).toBase_injective n ?_
  have hx1 : D.ParSp.incl n x ∈ D.ParSp.lvlSet N n := hx
  rw [hf.isSc1.isSc1With_scDeriv.toBase_levelDeriv hx k]
  refine (scDeriv_of_jet hβ hU hp₀ H hg hN hNs hf (D.ParSp.mem_lvlSet_shift_toBase.2 hx) hk).trans ?_
  refine Eq.trans ?_ (H.toBase_levelOp (parInc_mem_lvl hβ hU hp₀ hNs hx1) (D.secPart n k)).symm
  rw [toBase_secPart, ← D.ParSp.shift_toBase, D.ParSp.toBase_succ]
  exact congrArg (fun q => H.levelOp 0 q _) (toBase_parInc n _).symm

/-! ## 2. Class `C¹`, contraction, and bounds -/

variable {e : D.ParSp 0} (he : e ∈ D.ParSp.smooth)

include H hg hNs in
/-- **Proposition 4.23 (2)**: on every level `n` the map `η ↦ g(e + a + η)` is of class `C¹`, for every `a`. -/
theorem contDiffOn_of_jet (n : ℕ) (a : D.ParSp n) :
    ContDiffOn ℝ 1 (fun η : D.ParSp.levelSub D.etaSub n =>
      levelMap (F := D.Fu J) g n (a + η + ncMap_lift he n))
      {η | a + (η : D.ParSp n) + ncMap_lift he n ∈ D.ParSp.lvlSet N n} := by
  have h1 := H.contDiffOn_levelMap_line n (D.parInc n (a + ncMap_lift he n))
  have e1 : ∀ η : D.ParSp.levelSub D.etaSub n, D.parInc n (a + η + ncMap_lift he n) =
      D.parInc n (a + ncMap_lift he n) + (D.fillData hβ hU (D.secMem hp₀)).secInc n (D.secPart n η) :=
    fun η => by rw [add_right_comm, map_add, parInc_of_mem hβ hU η.2]
  have h2 := h1.comp (f := fun η : D.ParSp.levelSub D.etaSub n => D.secPart n η)
    ((D.secPart n).comp (D.ParSp.levelSub D.etaSub n).subtypeL).contDiff.contDiffOn
    (s := {η : D.ParSp.levelSub D.etaSub n | a + (η : D.ParSp n) + ncMap_lift he n ∈
      D.ParSp.lvlSet N n}) fun η hη => by
      have h3 := parInc_mem_lvl hβ hU hp₀ hNs hη
      rw [e1] at h3; exact h3
  refine h2.congr fun η hη => ?_
  rw [levelMap_of_jet hβ hU hp₀ H hg hNs hη, e1]; rfl

include H hg hN hNs hf in
/-- **Proposition 4.25 at a smooth point `e`**: `|[D₃g(e + a) - D₃g(e + a + η)] h|_n ≤ λ |h|_n` for `a` small and `η` small
on the level `n`. -/
theorem contraction_of_jet (heN : e ∈ N) (n : ℕ) {lam : ℝ} (hl : 0 < lam) :
    ∃ r > 0, ∀ a : D.ParSp (n + 1), D.ParSp.toBase (n + 1) a ∈ D.finSub →
      ‖D.ParSp.toBase (n + 1) a‖ < r → a + ncMap_lift he (n + 1) ∈ D.ParSp.lvlSet N (n + 1) →
      ∀ η : D.ParSp (n + 1), η ∈ D.ParSp.levelSub D.etaSub (n + 1) → ‖D.ParSp.incl n η‖ < r →
      a + η + ncMap_lift he (n + 1) ∈ D.ParSp.lvlSet N (n + 1) →
      ∀ h : D.ParSp n, h ∈ D.ParSp.levelSub D.etaSub n →
        ‖levelDeriv (scDeriv N g) n (a + ncMap_lift he (n + 1)) h -
          levelDeriv (scDeriv N g) n (a + η + ncMap_lift he (n + 1)) h‖ ≤ lam * ‖h‖ := by
  have he' : ncMap_lift he n ∈ D.ParSp.lvlSet N n := by
    rw [ScBanach.mem_lvlSet, ncMap_toBase_lift]; exact heN
  obtain ⟨C, hC, r, hr, -, hlip⟩ := H.exists_levelOp_lipschitz (parInc_mem_lvl hβ hU hp₀ hNs he')
  set M := ‖D.parInc n‖ + ‖D.secPart n‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  have hM1 : ‖D.parInc n‖ ≤ M := by rw [hM]; linarith [norm_nonneg (D.secPart n)]
  have hM2 : ‖D.secPart n‖ ≤ M := by rw [hM]; linarith [norm_nonneg (D.parInc n)]
  refine ⟨min (r / M) (lam / (C * M * M)), by positivity, fun a haA har haN η hη hηr haη h hh => ?_⟩
  have hηr1 : ‖D.ParSp.incl n η‖ < r / M := hηr.trans_le (min_le_left _ _)
  have hηr2 : ‖D.ParSp.incl n η‖ ≤ lam / (C * M * M) := (hηr.trans_le (min_le_right _ _)).le
  have hηm : D.ParSp.incl n η ∈ D.ParSp.levelSub D.etaSub n := hη
  -- the points on the level `n`
  have ha1 : ‖D.ParSp.incl n a‖ < r / M := by
    have : D.ParSp.toBase n (D.ParSp.incl n a) ∈ D.finSub := haA
    rw [norm_of_mem this]; exact lt_of_lt_of_le har (min_le_left _ _)
  have hp : D.parInc n (D.ParSp.incl n (a + ncMap_lift he (n + 1))) ∈ ball (D.parInc n (ncMap_lift he n)) r := by
    rw [mem_ball, dist_eq_norm, map_add, ncMap_incl_lift, map_add, add_sub_cancel_right]
    calc ‖D.parInc n (D.ParSp.incl n a)‖ ≤ M * ‖D.ParSp.incl n a‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
      _ < M * (r / M) := by gcongr
      _ = r := mul_div_cancel₀ _ hM0.ne'
  have hs1 : ‖D.secPart n (D.ParSp.incl n η)‖ ≤ M * ‖D.ParSp.incl n η‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  have hs2 : ‖D.secPart n (D.ParSp.incl n η)‖ < r := hs1.trans_lt (by
    calc M * ‖D.ParSp.incl n η‖ < M * (r / M) := by gcongr
      _ = r := mul_div_cancel₀ _ hM0.ne')
  have h1 := (hlip _ hp _ hs2).2
  have e1 : D.parInc n (D.ParSp.incl n (a + η + ncMap_lift he (n + 1))) =
      D.parInc n (D.ParSp.incl n (a + ncMap_lift he (n + 1))) +
        (D.fillData hβ hU (D.secMem hp₀)).secInc n (D.secPart n (D.ParSp.incl n η)) := by
    rw [add_right_comm, map_add, map_add, parInc_of_mem hβ hU hηm]
  rw [levelDeriv_of_jet hβ hU hp₀ H hg hN hNs hf haN hh, levelDeriv_of_jet hβ hU hp₀ H hg hN hNs hf haη hh, e1]
  refine (norm_sub_rev _ _).trans_le ?_
  calc _ ≤ ‖H.levelOp n (D.parInc n (D.ParSp.incl n (a + ncMap_lift he (n + 1))) +
          (D.fillData hβ hU (D.secMem hp₀)).secInc n (D.secPart n (D.ParSp.incl n η))) -
          H.levelOp n (D.parInc n (D.ParSp.incl n (a + ncMap_lift he (n + 1))))‖ * ‖D.secPart n h‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (C * (M * (lam / (C * M * M)))) * (M * ‖h‖) := by
        have h2 : ‖D.secPart n h‖ ≤ M * ‖h‖ := (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
        have h3 := h1.trans (mul_le_mul_of_nonneg_left (hs1.trans (mul_le_mul_of_nonneg_left hηr2 hM0.le)) hC.le)
        exact mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
    _ = lam * ‖h‖ := by field_simp


include H hg hN hNs hf in
/-- **`D₃g` is bounded on the level `n`**, uniformly for the points `x` of the level `n + 1` near a point `y₀` in the norm of the
level `n`. -/
theorem exists_bound_of_jet {n : ℕ} {y₀ : D.ParSp n} (hy₀ : y₀ ∈ D.ParSp.lvlSet N n) :
    ∃ C > 0, ∃ r > 0, ∀ x : D.ParSp (n + 1), ‖D.ParSp.incl n x - y₀‖ < r → x ∈ D.ParSp.lvlSet N (n + 1) →
      ∀ k : D.ParSp n, k ∈ D.ParSp.levelSub D.etaSub n → ‖levelDeriv (scDeriv N g) n x k‖ ≤ C * ‖k‖ := by
  obtain ⟨C, hC⟩ := H.bddNear_levelOp (parInc_mem_lvl hβ hU hp₀ hNs hy₀)
  have h1 : ∀ᶠ y in 𝓝 y₀, ‖H.levelOp n (D.parInc n y)‖ ≤ C :=
    (D.parInc n).continuous.continuousAt.eventually hC
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have hC0 : 0 ≤ C := (norm_nonneg _).trans h1.self_of_nhds
  refine ⟨C * ‖D.secPart n‖ + 1, by positivity, r, hr, fun x hx hxN k hk => ?_⟩
  rw [levelDeriv_of_jet hβ hU hp₀ H hg hN hNs hf hxN hk]
  have h3 := h2 (by rwa [dist_eq_norm] : dist (D.ParSp.incl n x) y₀ < r)
  calc _ ≤ ‖H.levelOp n (D.parInc n (D.ParSp.incl n x))‖ * ‖D.secPart n k‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * (‖D.secPart n‖ * ‖k‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (C * ‖D.secPart n‖ + 1) * ‖k‖ := by nlinarith [norm_nonneg k]

end Jet

/-! ## 3. The map `ĝ_S` -/

section Cross

variable (S : AntiField J)

/-- The form of `ĝ_S` near a point of the domain. -/
lemma formOf_crossFill_eq (p : D.ParSp 0) (hp : p ∈ D.fillNear hβ hU hp₀) :
    D.formOf J (crossFill hβ hU S p) = (D.fillData hβ hU (D.secMem hp₀)).crossForm S (D.parInc 0 p) :=
  (formOf_crossFill hβ hU S hp.1).trans (crossForm_parInc hβ hU S hp₀ p).symm

variable {N : Set (D.ParSp 0)} (hN : IsOpen N) (hNs : N ⊆ D.fillNear hβ hU hp₀)
  {e : D.ParSp 0} (he : e ∈ D.ParSp.smooth)

include hNs in
/-- **Proposition 4.23 (2) for `ĝ_S`**: on every level `n` the map `η ↦ ĝ_S(e + a + η)` is of class `C¹`. -/
theorem contDiffOn_crossFill (n : ℕ) (a : D.ParSp n) :
    ContDiffOn ℝ 1 (fun η : D.ParSp.levelSub D.etaSub n =>
      levelMap (F := D.Fu J) (crossFill hβ hU S) n (a + η + ncMap_lift he n))
      {η | a + (η : D.ParSp n) + ncMap_lift he n ∈ D.ParSp.lvlSet N n} := by
  obtain ⟨Φ₁, Φ₂, H⟩ := (D.fillData hβ hU (D.secMem hp₀)).exists_isJet_cross S
  exact contDiffOn_of_jet hβ hU hp₀ H (formOf_crossFill_eq hβ hU hp₀ S) hNs he n a

variable (hf : IsScSmooth N (crossFill hβ hU S))

include hN hNs hf in
/-- **Proposition 4.25 for `ĝ_S`** at a smooth point `e`. -/
theorem contraction_crossFill (heN : e ∈ N) (n : ℕ) {lam : ℝ} (hl : 0 < lam) :
    ∃ r > 0, ∀ a : D.ParSp (n + 1), D.ParSp.toBase (n + 1) a ∈ D.finSub →
      ‖D.ParSp.toBase (n + 1) a‖ < r → a + ncMap_lift he (n + 1) ∈ D.ParSp.lvlSet N (n + 1) →
      ∀ η : D.ParSp (n + 1), η ∈ D.ParSp.levelSub D.etaSub (n + 1) → ‖D.ParSp.incl n η‖ < r →
      a + η + ncMap_lift he (n + 1) ∈ D.ParSp.lvlSet N (n + 1) →
      ∀ h : D.ParSp n, h ∈ D.ParSp.levelSub D.etaSub n →
        ‖levelDeriv (scDeriv N (crossFill hβ hU S)) n (a + ncMap_lift he (n + 1)) h -
          levelDeriv (scDeriv N (crossFill hβ hU S)) n (a + η + ncMap_lift he (n + 1)) h‖ ≤ lam * ‖h‖ := by
  obtain ⟨Φ₁, Φ₂, H⟩ := (D.fillData hβ hU (D.secMem hp₀)).exists_isJet_cross S
  exact contraction_of_jet hβ hU hp₀ H (formOf_crossFill_eq hβ hU hp₀ S) hN hNs hf he heN n hl

include hN hNs hf in
/-- **`|D₃ĝ_S(x) k|_n ≤ C |k|_n`** for the points `x` of the level `n + 1` near a point `y₀` in the norm of the level `n`. -/
theorem exists_bound_crossFill {n : ℕ} {y₀ : D.ParSp n} (hy₀ : y₀ ∈ D.ParSp.lvlSet N n) :
    ∃ C > 0, ∃ r > 0, ∀ x : D.ParSp (n + 1), ‖D.ParSp.incl n x - y₀‖ < r → x ∈ D.ParSp.lvlSet N (n + 1) →
      ∀ k : D.ParSp n, k ∈ D.ParSp.levelSub D.etaSub n →
        ‖levelDeriv (scDeriv N (crossFill hβ hU S)) n x k‖ ≤ C * ‖k‖ := by
  obtain ⟨Φ₁, Φ₂, H⟩ := (D.fillData hβ hU (D.secMem hp₀)).exists_isJet_cross S
  exact exists_bound_of_jet hβ hU hp₀ H (formOf_crossFill_eq hβ hU hp₀ S) hN hNs hf hy₀

end Cross

end GoodData

end GWMemoir.General
