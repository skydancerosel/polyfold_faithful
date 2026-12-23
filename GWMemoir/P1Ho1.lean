import GWMemoir.P1BunG12
import GWMemoir.NcNodeFilled
import Polyfold.Chapter4.LocalStructure

/-!
# The chart data of a section are stable under terms of order zero

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.2–§4.5 (Propositions 4.7,
4.23, 4.25, pp. 101–121), read through the 2021 book, Definitions 3.1.4 (fillings) and 3.1.16
(sc-Fredholm sections).

A map `s : U → F` on an open set of an sc-Banach space is **of order zero** (`P1hoPlus U s`) if it
is sc-smooth and, on every level, `C¹` from `U_m` into `F_{m+1}`.  Let `g` satisfy the propositions
of the memoir on `U` and let `s` be of order zero.

* `P1hoPlus.exists_deriv`: `Ds(x) : E_m → F_m` factors through `F_{m+1}`, and the factor depends
  continuously on `x ∈ U_m` in the operator norm.
* **`p1ho_prop_4_7`**, **`p1ho_prop_4_23`**, **`p1ho_prop_4_25`**: Propositions 4.7, 4.23, 4.25 for
  `g` give them for `g + s`, with the same splitting `A ⊕ H`.
* `p1ho_exists_split`: for a splitting `E = A ⊕ H` with `A` finite-dimensional and a
  finite-dimensional space `N` of smooth points there is a splitting `E = B' ⊕ X'` with `B'`
  finite-dimensional, `A ⊆ B'`, `N ⊆ B'` and `X' ⊆ H`.  So the kernel of the linearization puts no
  further condition on the chart data.
* **`p1ho_point_add`**: `P1BgPoint D g e` gives `P1BgPoint D (g + s) e` if `P_{y₁} s(y) = s(y)` on
  the domain of the retraction.
* `p1ho_deriv_index`: the linearization of `g + s` is Fredholm of the index of that of `g`.
* `P1hoPlus.of_levels`: a map which is `C^∞` from `U_m` into `F_{m+1}` for every `m` is of order
  zero, and sc-smooth into `F¹`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Maps of order zero -/

/-- **A map of order zero** on `U`: it is sc-smooth, and on every level it is `C¹` from `U_m` into
the next level `F_{m+1}`. -/
def P1hoPlus {E F : ScBanach} (U : Set (E 0)) (s : E 0 → F 0) : Prop :=
  IsScSmooth U s ∧ ∀ m, ∃ S : E m → F (m + 1), ContDiffOn ℝ 1 S (E.lvlSet U m) ∧
    ∀ x ∈ E.lvlSet U m, F.toBase (m + 1) (S x) = s (E.toBase m x)

section Order

variable {E F : ScBanach} {U : Set (E 0)} {g s : E 0 → F 0}

/-- The level maps of a map of order zero are `C¹`. -/
theorem P1hoPlus.contDiffOn_levelMap (hs : P1hoPlus U s) (m : ℕ) :
    ContDiffOn ℝ 1 (levelMap s m) (E.lvlSet U m) := by
  obtain ⟨S, hS, hSb⟩ := hs.2 m
  refine ((F.incl m).contDiff.comp_contDiffOn hS).congr fun x hx => ?_
  exact levelMap_eq_of_toBase_eq (by rw [Function.comp_apply, ← F.toBase_succ]; exact hSb x hx)

/-- A map of order zero takes the points of level `m` to level `m + 1`. -/
theorem P1hoPlus.mem_range (hs : P1hoPlus U s) {m : ℕ} {x : E m} (hx : x ∈ E.lvlSet U m) :
    s (E.toBase m x) ∈ range (F.toBase (m + 1)) := by
  obtain ⟨S, -, hSb⟩ := hs.2 m
  exact ⟨S x, hSb x hx⟩

/-- **The derivative of a map of order zero raises the level by one**, and depends continuously on
the point of level `m` in the operator norm of `L(E_m, F_{m+1})`. -/
theorem P1hoPlus.exists_deriv (hU : IsOpen U) (hs : P1hoPlus U s) (m : ℕ) :
    ∃ K : E m → E m →L[ℝ] F (m + 1), ContinuousOn K (E.lvlSet U m) ∧
      ∀ x ∈ E.lvlSet U (m + 1), ∀ v,
        levelDeriv (scDeriv U s) m x v = F.incl m (K (E.incl m x) v) := by
  obtain ⟨S, hS, hSb⟩ := hs.2 m
  have hUm : IsOpen (E.lvlSet U m) := E.isOpen_lvlSet hU m
  refine ⟨fun x => fderiv ℝ S x, hS.continuousOn_fderiv_of_isOpen hUm le_rfl, fun x hx v => ?_⟩
  have hx' : E.incl m x ∈ E.lvlSet U m := by
    rw [ScBanach.mem_lvlSet, ← E.toBase_succ]; exact hx
  have hd : HasFDerivAt S (fderiv ℝ S (E.incl m x)) (E.incl m x) :=
    ((hS.differentiableOn (by norm_num)).differentiableAt (hUm.mem_nhds hx')).hasFDerivAt
  have h1 : HasFDerivWithinAt (levelMap s m) ((F.incl m).comp (fderiv ℝ S (E.incl m x)))
      (E.lvlSet U m) (E.incl m x) := by
    have h2 := ((F.incl m).hasFDerivAt.comp (E.incl m x) hd).hasFDerivWithinAt (s := E.lvlSet U m)
    have h3 : ∀ y ∈ E.lvlSet U m, levelMap s m y = (F.incl m ∘ S) y := fun y hy =>
      levelMap_eq_of_toBase_eq (by rw [Function.comp_apply, ← F.toBase_succ]; exact hSb y hy)
    exact h2.congr h3 (h3 _ hx')
  rw [hs.1.isSc1.isSc1With_scDeriv.levelDeriv_eq (relOpen_of_isOpen hU).isScDomain hx h1]
  rfl

/-- **The level derivatives of `g + s`.** -/
theorem p1ho_levelDeriv_add (hU : IsOpen U) (hg : IsScSmooth U g) (hs : P1hoPlus U s) {m : ℕ}
    {x : E (m + 1)} (hx : x ∈ E.lvlSet U (m + 1)) (v : E m) :
    levelDeriv (scDeriv U fun y => g y + s y) m x v =
      levelDeriv (scDeriv U g) m x v + levelDeriv (scDeriv U s) m x v :=
  have hUD : IsScDomain E U := (relOpen_of_isOpen hU).isScDomain
  ncNode_levelDeriv_add hUD subset_rfl hg.isSc1 hs.1.isSc1 hs.1.isSc1 (hg.add hUD hs.1).isSc1 hx v

/-- The linearization of `g + s` on level `0`. -/
theorem p1ho_scDeriv_add (hU : IsOpen U) (hg : IsScSmooth U g) (hs : P1hoPlus U s)
    {x : E 1} (hx : x ∈ E.lvlSet U 1) :
    scDeriv U (fun y => g y + s y) x = scDeriv U g x + scDeriv U s x :=
  have hUD : IsScDomain E U := (relOpen_of_isOpen hU).isScDomain
  ncNode_scDeriv_add hUD hg.isSc1 hs.1.isSc1 (hg.add hUD hs.1).isSc1 hx

/-- **The linearization of a map of order zero is compact.** -/
theorem P1hoPlus.isCompactOperator (hU : IsOpen U) (hs : P1hoPlus U s) {x : E 1}
    (hx : x ∈ E.lvlSet U 1) : IsCompactOperator (scDeriv U s x) := by
  obtain ⟨K, -, hK⟩ := hs.exists_deriv hU 0
  have h : scDeriv U s x = (F.incl 0).comp (K (E.incl 0 x)) := by
    ext v
    have := hK x hx v
    rwa [levelDeriv_zero] at this
  rw [h]
  exact (F.incl_isCompactOperator 0).comp_clm _

/-- **The linearization of `g + s` is Fredholm of the index of that of `g`.** -/
theorem p1ho_deriv_index (hU : IsOpen U) (hg : IsScSmooth U g) (hs : P1hoPlus U s) {x : E 1}
    (hx : x ∈ E.lvlSet U 1) (hF : (scDeriv U g x).IsFredholm) :
    (scDeriv U (fun y => g y + s y) x).IsFredholm ∧
      fredholmIndex (scDeriv U (fun y => g y + s y) x) = fredholmIndex (scDeriv U g x) := by
  rw [p1ho_scDeriv_add hU hg hs hx]
  exact ⟨isFredholm_add_isCompactOperator hF (hs.isCompactOperator hU hx),
    fredholmIndex_add_isCompactOperator hF (hs.isCompactOperator hU hx)⟩

/-- **At a smooth point the linearization of `g + s` is sc-Fredholm**, of the same index. -/
theorem p1ho_derivOpAt (hU : IsOpen U) (hg : IsScSmooth U g) (hs : P1hoPlus U s)
    (hgs : IsScSmooth U fun y => g y + s y) {x : E 1}
    (hx : x ∈ E.lvlSet U 1) (hxs : x ∈ E.smoothLvl 1) (hF : IsScFredholm (derivOpAt hg hx hxs)) :
    IsScFredholm (derivOpAt hgs hx hxs) ∧
      scIndex (derivOpAt hgs hx hxs) = scIndex (derivOpAt hg hx hxs) := by
  obtain ⟨hF0, hreg⟩ := isScFredholm_iff.1 hF
  rw [derivOpAt_zero] at hF0
  obtain ⟨h1, h2⟩ := p1ho_deriv_index hU hg hs hx hF0
  refine ⟨isScFredholm_iff.2 ⟨by rw [derivOpAt_zero]; exact h1, ?_⟩, ?_⟩
  · -- the kernel argument, level by level
    intro m
    induction m with
    | zero => exact fun e _ => ⟨e, rfl⟩
    | succ m ih =>
      intro e he
      obtain ⟨e', rfl⟩ := ih e (F.range_toBase_succ_le m he)
      apply hreg (m + 1)
      rw [derivOpAt_zero] at he ⊢
      obtain ⟨z, hz⟩ := E.mem_smooth_iff.1 (show E.toBase 1 x ∈ E.smooth from hxs) (m + 1)
      have hzx : E.shift.toBase m z = x :=
        E.toBase_injective 1 (by rw [← E.shift_toBase]; exact hz)
      have hzU : z ∈ E.lvlSet U (m + 1) := by rw [ScBanach.mem_lvlSet, hz]; exact hx
      obtain ⟨K, -, hK⟩ := hs.exists_deriv hU m
      have h3 : scDeriv U s x (E.toBase m e') = F.toBase (m + 1) (K (E.incl m z) e') := by
        rw [F.toBase_succ, ← hK z hzU e',
          hs.1.isSc1.isSc1With_scDeriv.toBase_levelDeriv hzU, hzx]
      rw [p1ho_scDeriv_add hU hg hs hx] at he
      obtain ⟨w, hw⟩ := he
      refine ⟨w - K (E.incl m z) e', ?_⟩
      rw [map_sub, hw, ← h3]
      simp
  · rw [scIndex_eq_fredholmIndex, scIndex_eq_fredholmIndex, derivOpAt_zero, derivOpAt_zero]
    exact h2

/-! ## 2. Propositions 4.7, 4.23, 4.25 for `g + s` -/

/-- **Proposition 4.7 is stable under terms of order zero.** -/
theorem p1ho_prop_4_7 (hU : IsOpen U) (h : Prop_4_7 U g) (hs : P1hoPlus U s) :
    Prop_4_7 U fun y => g y + s y := by
  refine ⟨h.1.add (relOpen_of_isOpen hU).isScDomain hs.1, fun m x hx hfx => h.2 m x hx ?_⟩
  obtain ⟨w, hw⟩ := hfx
  obtain ⟨z, hz⟩ := hs.mem_range hx
  exact ⟨w - z, by rw [map_sub, hw, hz]; exact add_sub_cancel_right _ _⟩

variable {A H : Submodule ℝ (E 0)}

/-- **Proposition 4.23 is stable under terms of order zero**, with the same `A` and `H`. -/
theorem p1ho_prop_4_23 (hU : IsOpen U) (hg : IsScSmooth U g) (hs : P1hoPlus U s)
    (hgs : IsScSmooth U fun y => g y + s y) (h : Prop_4_23 U g A H hg) :
    Prop_4_23 U (fun y => g y + s y) A H hgs := by
  obtain ⟨⟨h1, h1'⟩, h2, h3⟩ := h
  refine ⟨⟨fun x hx hxs => (p1ho_derivOpAt hU hg hs hgs hx hxs (h1 x hx hxs)).1,
    fun x hx hxs x' hx' hxs' => ?_⟩, fun m => ?_, ?_⟩
  · rw [(p1ho_derivOpAt hU hg hs hgs hx hxs (h1 x hx hxs)).2,
      (p1ho_derivOpAt hU hg hs hgs hx' hxs' (h1 x' hx' hxs')).2]
    exact h1' x hx hxs x' hx' hxs'
  · obtain ⟨r, hr, hc⟩ := h2 m
    refine ⟨r, hr, fun a hA ha => ?_⟩
    have hsum : ∀ x ∈ E.lvlSet U m, levelMap (fun y => g y + s y) m x =
        levelMap g m x + levelMap s m x := fun x hx =>
      levelMap_eq_of_toBase_eq (by
        rw [map_add, hg.isSc1.isSc0.toBase_levelMap hx, hs.1.isSc1.isSc0.toBase_levelMap hx])
    have hsc : ContDiffOn ℝ 1 (fun η : E.levelSub H m => levelMap s m (a + η))
        {η | a + (η : E m) ∈ E.lvlSet U m} :=
      (hs.contDiffOn_levelMap m).comp
        (contDiff_const.add (E.levelSub H m).subtypeL.contDiff).contDiffOn fun η hη => hη
    exact ((hc a hA ha).add hsc).congr fun η hη => hsum _ hη
  · intro K hK hKH hKs m p p₀ hh y z hp hp₀ hlim hH hM hD hy hz
    obtain ⟨Q, hQc, hQ⟩ := hs.exists_deriv hU m
    obtain ⟨M, hM⟩ := hM
    obtain ⟨Z, hZ⟩ := hz
    have hin : ∀ j, E.incl m (p j) ∈ E.lvlSet U m := fun j => by
      rw [ScBanach.mem_lvlSet, ← E.toBase_succ]; exact (hp j).2
    -- the operators `Ds(p_j)` are bounded in `L(E_m, F_{m+1})`
    have hQt : Tendsto (fun j => ‖Q (E.incl m (p j))‖) atTop (𝓝 ‖Q p₀‖) :=
      (((hQc.continuousAt ((E.isOpen_lvlSet hU m).mem_nhds hp₀)).tendsto).comp hlim).norm
    obtain ⟨R, hR⟩ := hQt.bddAbove_range
    have hR' : ∀ j, ‖Q (E.incl m (p j))‖ ≤ R := fun j => hR ⟨j, rfl⟩
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR' 0)
    refine h3 K hK hKH hKs m p p₀ hh y (fun j => z j - Q (E.incl m (p j)) (hh j)) hp hp₀ hlim hH
      ⟨M, hM⟩ (fun j => ?_) hy ⟨Z + R * M, fun j => ?_⟩
    · have h4 := hD j
      rw [p1ho_levelDeriv_add hU hg hs (hp j).2, hQ _ (hp j).2] at h4
      rw [map_sub, ← add_sub_assoc, ← h4, add_sub_cancel_right]
    · refine (norm_sub_le _ _).trans (add_le_add (hZ j) ?_)
      exact ((Q _).le_opNorm _).trans (mul_le_mul (hR' j) (hM j) (norm_nonneg _) hR0)

/-- **Proposition 4.25 is stable under terms of order zero**, with the same `A` and `H`. -/
theorem p1ho_prop_4_25 (hU : IsOpen U) (h0 : (0 : E 0) ∈ U) (hAH : E.IsScSplitting A H)
    [FiniteDimensional ℝ A] (hg : IsScSmooth U g) (hs : P1hoPlus U s) (h : Prop_4_25 U g A H) :
    Prop_4_25 U (fun y => g y + s y) A H := by
  intro m lam hlam
  obtain ⟨r, hr, hb⟩ := h m (lam / 2) (half_pos hlam)
  obtain ⟨Q, hQc, hQ⟩ := hs.exists_deriv hU m
  have h0m : (0 : E m) ∈ E.lvlSet U m := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  -- `‖Ds(x) − Ds(0)‖ ≤ λ/4` for `x` small on level `m`
  set c : ℝ := ‖F.incl m‖ + 1 with hcdef
  have hc : 0 < c := by positivity
  have hQ0 := Metric.continuousAt_iff.1 (hQc.continuousAt ((E.isOpen_lvlSet hU m).mem_nhds h0m))
    (lam / (4 * c)) (by positivity)
  obtain ⟨ρ, hρ, hQρ⟩ := hQ0
  have hAs : A ≤ E.smooth := (E.proposition_1_1_7_iff A).1 hAH.1
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_mem hAs m
  refine ⟨min r (min (ρ / 2) (ρ / (2 * (C + 1)))), by positivity,
    fun a hA ha haU η hη hηr haη k hk => ?_⟩
  have hηρ : ‖E.incl m η‖ < ρ / 2 := hηr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have haρ : ‖E.incl m a‖ < ρ / 2 := by
    have h1 := hC (E.incl m a) (by rw [← E.toBase_succ]; exact hA)
    rw [← E.toBase_succ] at h1
    have h2 : ‖E.toBase (m + 1) a‖ < ρ / (2 * (C + 1)) :=
      ha.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc ‖E.incl m a‖ ≤ C * ‖E.toBase (m + 1) a‖ := h1
      _ ≤ (C + 1) * ‖E.toBase (m + 1) a‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ρ / (2 * (C + 1))) := mul_lt_mul_of_pos_left h2 (by linarith)
      _ = ρ / 2 := by field_simp
  have h1 : dist (Q (E.incl m a)) (Q 0) < lam / (4 * c) :=
    hQρ (by rw [dist_zero_right]; linarith)
  have h2 : dist (Q (E.incl m (a + η))) (Q 0) < lam / (4 * c) := hQρ (by
    rw [dist_zero_right, map_add]
    exact (norm_add_le _ _).trans_lt (by linarith))
  have h3 : ‖Q (E.incl m a) - Q (E.incl m (a + η))‖ ≤ lam / (2 * c) := by
    rw [← dist_eq_norm]
    refine (dist_triangle_right _ _ (Q 0)).trans ?_
    have : lam / (4 * c) + lam / (4 * c) = lam / (2 * c) := by field_simp; norm_num
    linarith
  have h4 : ‖levelDeriv (scDeriv U s) m a k - levelDeriv (scDeriv U s) m (a + η) k‖ ≤
      lam / 2 * ‖k‖ := by
    rw [hQ a haU, hQ (a + η) haη, ← map_sub, ← sub_apply]
    calc ‖F.incl m ((Q (E.incl m a) - Q (E.incl m (a + η))) k)‖
        ≤ ‖F.incl m‖ * ‖(Q (E.incl m a) - Q (E.incl m (a + η))) k‖ := (F.incl m).le_opNorm _
      _ ≤ c * (lam / (2 * c) * ‖k‖) := by
        refine mul_le_mul (by rw [hcdef]; linarith) ?_ (norm_nonneg _) hc.le
        exact ((Q (E.incl m a) - Q (E.incl m (a + η))).le_opNorm k).trans
          (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
      _ = lam / 2 * ‖k‖ := by field_simp
  have h5 := hb a hA (ha.trans_le (min_le_left _ _)) haU η hη (hηr.trans_le (min_le_left _ _)) haη
    k hk
  rw [p1ho_levelDeriv_add hU hg hs haU, p1ho_levelDeriv_add hU hg hs haη, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add h5 h4).trans (le_of_eq ?_))
  ring

/-! ## 3. The splitting `B' ⊕ X'` -/

/-- **A splitting adapted to a finite-dimensional space of smooth points**: for `E = A ⊕ H` with `A`
finite-dimensional and `N ⊆ E_∞` finite-dimensional there is a splitting `E = B' ⊕ X'` with `B'`
finite-dimensional, `A ⊆ B'`, `N ⊆ B'` and `X' ⊆ H`. -/
theorem p1ho_exists_split (hAH : E.IsScSplitting A H) [FiniteDimensional ℝ A]
    (N : Submodule ℝ (E 0)) [FiniteDimensional ℝ N] (hN : N ≤ E.smooth) :
    ∃ B' X' : Submodule ℝ (E 0), E.IsScSplitting B' X' ∧ FiniteDimensional ℝ B' ∧ A ≤ B' ∧
      X' ≤ H ∧ N ≤ B' := by
  have hAs : A ≤ E.smooth := (E.proposition_1_1_7_iff A).1 hAH.1
  have hBs : A ⊔ N ≤ E.smooth := sup_le hAs hN
  have htop : (⊤ : Submodule ℝ (E 0)) = (A ⊔ N) ⊔ H := by
    refine (eq_top_iff.2 ?_).symm
    rw [← hAH.isCompl_zero.sup_eq_top]
    exact sup_le_sup_right le_sup_left H
  obtain ⟨X', hX, hXs, hc⟩ := Polyfold.exists_scComplement_le hBs hAH.2.1 htop
  refine ⟨A ⊔ N, X', ⟨(E.proposition_1_1_7_iff _).2 hBs, hXs, fun m => ⟨(hc m).1, ?_⟩⟩,
    inferInstance, le_sup_left, hX, le_sup_right⟩
  rw [codisjoint_iff, (hc m).2]
  exact Submodule.comap_top _

/-- **The kernel of the linearization at `0`** is finite-dimensional and consists of smooth points,
when Proposition 4.23 (1) holds; so a splitting `B' ⊕ X'` as in
`memoir_proposition_4_8_of_4_23` exists. -/
theorem p1ho_exists_split_ker (h0 : (0 : E 0) ∈ U) (hAH : E.IsScSplitting A H)
    [FiniteDimensional ℝ A] (hg : IsScSmooth U g) (h : Prop_4_23 U g A H hg) :
    ∃ B' X' : Submodule ℝ (E 0), E.IsScSplitting B' X' ∧ FiniteDimensional ℝ B' ∧ A ≤ B' ∧
      X' ≤ H ∧ LinearMap.ker (scDeriv U g 0 : E 0 →ₗ[ℝ] F 0) ≤ B' := by
  have hz1 := filled_zero_lvl h0
  have hs1 := filled_zero_smooth E
  have hF := h.1.1 0 hz1 hs1
  have hk := hF.isRegularizing.ker_le_smooth
  obtain ⟨S⟩ := hF
  have hfin := S.finite_K
  rw [S.ker_eq] at hfin
  rw [derivOpAt_zero] at hk hfin
  exact p1ho_exists_split hAH _ hk

/-! ## 4. Maps which are smooth into the next level -/

/-- **A map which is `C^∞` from `U_m` into `F_{m+1}` for every `m` is of order zero**, and it is
sc-smooth as a map into `F¹`. -/
theorem P1hoPlus.of_levels (hU : IsOpen U)
    (h : ∀ m, ∃ S : E m → F (m + 1), ContDiffOn ℝ ∞ S (E.lvlSet U m) ∧
      ∀ x ∈ E.lvlSet U m, F.toBase (m + 1) (S x) = s (E.toBase m x)) :
    P1hoPlus U s ∧ ∃ s₁ : E 0 → F.shift 0, IsScSmooth (F := F.shift) U s₁ ∧
      ∀ x ∈ U, F.toBase 1 (s₁ x) = s x := by
  have hUD : IsScDomain E U := (relOpen_of_isOpen hU).isScDomain
  refine ⟨⟨?_, fun m => ?_⟩, ?_⟩
  · refine IsScSmooth.of_contDiffOn_levels hUD (fun m x hx => ?_) fun m => ?_
    · obtain ⟨S, -, hSb⟩ := h m
      exact ⟨F.incl m (S x), by rw [← F.toBase_succ]; exact hSb x hx⟩
    · obtain ⟨S, hS, hSb⟩ := h m
      refine ((F.incl m).contDiff.comp_contDiffOn hS).congr fun x hx => ?_
      exact levelMap_eq_of_toBase_eq (by rw [Function.comp_apply, ← F.toBase_succ]; exact hSb x hx)
  · obtain ⟨S, hS, hSb⟩ := h m
    exact ⟨S, hS.of_le (by simp), hSb⟩
  · obtain ⟨S0, -, hS0b⟩ := h 0
    have hval : ∀ m, ∀ x ∈ E.lvlSet U m, ∀ y : F (m + 1),
        F.toBase (m + 1) y = s (E.toBase m x) → F.shift.toBase m y = S0 (E.toBase m x) := by
      intro m x hx y hy
      apply F.toBase_injective 1
      rw [← F.shift_toBase, hy]
      exact (hS0b (E.toBase m x) hx).symm
    refine ⟨S0, IsScSmooth.of_contDiffOn_levels hUD (fun m x hx => ?_) fun m => ?_, hS0b⟩
    · obtain ⟨S, -, hSb⟩ := h m
      exact ⟨S x, hval m x hx _ (hSb x hx)⟩
    · obtain ⟨S, hS, hSb⟩ := h m
      exact hS.congr fun x hx => levelMap_eq_of_toBase_eq (hval m x hx _ (hSb x hx))

end Order

/-! ## 5. `P1BgPoint` -/

section Point

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} {Φ : P1FibFam V} (D : P1BgBase O Φ)
  {g s : (parDom V W) 0 → Φ.X 0} {e : (parDom V W) 0}

/-- **The translate of a map of order zero** by a smooth point. -/
theorem P1hoPlus.transl {E F : ScBanach} {U : Set (E 0)} (hU : IsOpen U) {s : E 0 → F 0}
    (hs : P1hoPlus U s) {e : E 0} (he : e ∈ E.smooth) :
    P1hoPlus ((fun v => v + e) ⁻¹' U) fun v => s (v + e) := by
  refine ⟨p1b4_isScSmooth_transl hU he hs.1, fun m => ?_⟩
  obtain ⟨S, hS, hSb⟩ := hs.2 m
  have hmaps : MapsTo (fun v => v + ncMap_lift he m) (E.lvlSet ((fun v => v + e) ⁻¹' U) m)
      (E.lvlSet U m) := fun v hv => p1b4_mem_transl subset_rfl he hv
  refine ⟨fun v => S (v + ncMap_lift he m),
    hS.comp (contDiff_id.add contDiff_const).contDiffOn hmaps, fun v hv => ?_⟩
  rw [hSb _ (hmaps hv), map_add, ncMap_toBase_lift]

/-- **`P1BgPoint` is stable under terms of order zero** in the fibres: at a smooth point `e` of the
domain of the retraction, if `s` is of order zero and `P_{y₁} s(y) = s(y)` on the domain, then
`P1BgPoint` for `g` gives `P1BgPoint` for `g + s`. -/
theorem p1ho_point_add (he : e ∈ (parDom V W).smooth) (heU : e ∈ D.r.U) (h : P1BgPoint D g e)
    (hs : P1hoPlus D.r.U s) (hsP : ∀ y ∈ D.r.U, Φ.P y.1 0 (s y) = s y) :
    P1BgPoint D (fun y => g y + s y) e := by
  obtain ⟨hfix, hker, A, H, h47, h423, h425, hAH, hA, -⟩ := h
  have hUe : IsOpen ((fun v : (parDom V W) 0 => v + e) ⁻¹' D.r.U) := p1bg_isOpen_Ue D
  have h0 : (0 : (parDom V W) 0) ∈ (fun v : (parDom V W) 0 => v + e) ⁻¹' D.r.U := by
    change 0 + e ∈ D.r.U
    rw [zero_add]; exact heU
  have hst := hs.transl D.isOpen he
  have h47' := p1ho_prop_4_7 hUe h47 hst
  have h423' := p1ho_prop_4_23 hUe h47.1 hst h47'.1 h423
  refine ⟨?_, ?_, A, H, h47', h423', p1ho_prop_4_25 hUe h0 hAH h47.1 hst h425, hAH, hA,
    p1ho_exists_split_ker h0 hAH h47'.1 h423'⟩
  · filter_upwards [hfix] with y hy hyU hP
    refine hy hyU ?_
    rw [map_add, hsP y hyU] at hP
    exact add_right_cancel hP
  · have hDU : IsScDomain (parDom V W) ((fun v : (parDom V W) 0 => v + e) ⁻¹' D.r.U) :=
      (relOpen_of_isOpen hUe).isScDomain
    have hEq : EqOn (fun v : (parDom V W) 0 => g (v + e) - Φ.P (v + e).1 0 (g (v + e)))
        (fun v => (g (v + e) + s (v + e)) - Φ.P (v + e).1 0 (g (v + e) + s (v + e)))
        ((fun v => v + e) ⁻¹' D.r.U) := fun v hv => by
      simp only
      rw [map_add, hsP _ hv, add_sub_add_right_eq_sub]
    -- `g` is sc-smooth on `U`, since its translate is
    have hg : IsScSmooth D.r.U g := by
      have hD := D.r.isScDomain
      refine (IsScSmooth.comp hD hDU h47.1 (isScSmooth_sub_const he hD) fun v hv => ?_).congr hD
        fun v _ => ?_
      · change v - e + e ∈ D.r.U
        rw [sub_add_cancel]; exact hv
      · simp only [Function.comp_apply, sub_add_cancel]
    have hk := p1b4_isScSmooth_transl D.isOpen he (p1bg_fill_smooth (D := D) hg)
    have hk' := hk.congr hDU hEq
    have hz : (0 : (parDom V W) 1) ∈ (parDom V W).lvlSet ((fun v => v + e) ⁻¹' D.r.U) 1 :=
      filled_zero_lvl h0
    have hD0 : scDeriv ((fun v => v + e) ⁻¹' D.r.U)
        (fun v => (g (v + e) + s (v + e)) - Φ.P (v + e).1 0 (g (v + e) + s (v + e)))
          (0 : (parDom V W) 1) =
        scDeriv ((fun v => v + e) ⁻¹' D.r.U)
          (fun v => g (v + e) - Φ.P (v + e).1 0 (g (v + e))) 0 := by
      refine p1ncd_scDeriv_eq hUe hk'.isSc1 hz ?_
      refine (p1ncd_hasFDerivAt hUe hk.isSc1 hz).congr_of_eventuallyEq ?_
      filter_upwards [((parDom V W).isOpen_lvlSet hUe 1).mem_nhds hz] with y hy
      exact (hEq hy).symm
    obtain ⟨Ψ, hΨ⟩ := hker
    exact ⟨Ψ, fun v => (hΨ v).trans (congrArg (fun T => T (v : (parDom V W) 0)) hD0).symm⟩

end Point

end GWMemoir
