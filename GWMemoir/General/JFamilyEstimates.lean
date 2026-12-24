import GWMemoir.General.JFamilyCrossEstimates
import GWMemoir.General.JFamilyLinearizations
import GWMemoir.General.TransitionLocal

/-!
# The estimates of Chapter 4 for the family of the filled sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3–4.5, Propositions 4.20, 4.21, 4.23 (2), 4.25, and Theorem 1.12
with the paragraph after Remark 1.13.

Let `D` be good data, `J` an almost complex structure, `S` a smooth field with `S J = -J S` and `c : ℝ → ℝ` a smooth function.  The
filled section of the family is

  `f̂(a, (t, v), η) = f̂_J(a, v, η) + c(t) ĝ_S(a, v, η)`;

here `t` is an additional parameter beside the parameter `v` of the complex structures on the domain, and `a`, `(t, v)` span the
finite-dimensional factor of the splitting in Propositions 4.23 and 4.25.

## Main definitions and results

* `ParameterLine.levelMap_family`, `ParameterLine.levelDeriv_family`: the maps `f(p) + c(t) g(p)` and their derivatives in the
  directions with `t = const`, on the levels;
* `ParameterLine.contDiffOn_family`, `ParameterLine.contraction_family`: Propositions 4.23 (2) and 4.25 for such maps;
* `GoodData.ParSpT`: the space of the parameters `(a, (t, v), η)`; `GoodData.parLine`: it is `ℝ × ParSp`;
  `GoodData.finSubT`, `GoodData.etaSubT`: the two factors;
* `GoodData.familyFill`: the filled section of the family; **`GoodData.isScSmooth_familyFill`**: it is sc-smooth;
* **`GoodData.exists_nhds_familyFill`**: Propositions 4.23 (2) and 4.25 near every point, in the form of `FilledEstimates`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

/-! ## 1. Families with one real parameter -/

namespace ParameterLine

variable {E T Y : ScBanach} (L : ParameterLine E T) {U : Set (E 0)} {f g : E 0 → Y 0} {c : ℝ → ℝ}
  (hU : IsOpen U) (hf : IsScSmooth U f) (hg : IsScSmooth U g)
  {UT : Set (T 0)} (hUT : IsOpen UT) (hUTU : ∀ x ∈ UT, L.proj 0 x ∈ U)
  {F : T 0 → Y 0} (hFf : ∀ x ∈ UT, F x = f (L.proj 0 x) + c (L.coord x) • g (L.proj 0 x))

include hf hg hUTU hFf in
/-- The family on the level `n`. -/
theorem levelMap_family {n : ℕ} {x : T n} (hx : x ∈ T.lvlSet UT n) :
    levelMap F n x = levelMap f n (L.proj n x) + c (L.coord (T.toBase n x)) • levelMap g n (L.proj n x) := by
  have hx' := proj_mem_lvlSet L hUTU hx
  refine levelMap_eq_of_toBase_eq ?_
  rw [map_add, map_smul, (hf 0).toBase_levelMap hx', (hg 0).toBase_levelMap hx', L.proj.toBase_comm, hFf _ hx]

lemma proj_shift (n : ℕ) (x : T (n + 1)) : L.proj 1 (T.shift.toBase n x) = E.shift.toBase n (L.proj (n + 1) x) := by
  refine E.toBase_injective 1 ?_
  have h1 : T.toBase 1 (T.shift.toBase n x) = T.toBase (n + 1) x := (T.shift_toBase n x).symm
  have h2 : E.toBase 1 (E.shift.toBase n (L.proj (n + 1) x)) = E.toBase (n + 1) (L.proj (n + 1) x) :=
    (E.shift_toBase n _).symm
  rw [L.proj.toBase_comm, h1, h2, L.proj.toBase_comm]

variable (hfg : ∀ s : ℝ, IsScSmooth U fun p => f p + s • g p) (hc : Differentiable ℝ c) (hF : IsScSmooth UT F)

include hU hf hg hUT hUTU hFf hfg hc hF in
/-- **The derivative of the family on the level `n`** in the directions with `t = const`. -/
theorem levelDeriv_family {n : ℕ} {x : T (n + 1)} (hx : x ∈ T.lvlSet UT (n + 1)) {k : T n} (hk : L.coord (T.toBase n k) = 0) :
    levelDeriv (scDeriv UT F) n x k = levelDeriv (scDeriv U f) n (L.proj (n + 1) x) (L.proj n k) +
      c (L.coord (T.toBase (n + 1) x)) • levelDeriv (scDeriv U g) n (L.proj (n + 1) x) (L.proj n k) := by
  have hx' := proj_mem_lvlSet L hUTU hx
  have h1 : T.shift.toBase n x ∈ T.lvlSet UT 1 := T.mem_lvlSet_shift_toBase.2 hx
  have h1' : E.shift.toBase n (L.proj (n + 1) x) ∈ E.lvlSet U 1 := E.mem_lvlSet_shift_toBase.2 hx'
  have h2 : T.toBase 1 (T.shift.toBase n x) = T.toBase (n + 1) x := (T.shift_toBase n x).symm
  refine Y.toBase_injective n ?_
  rw [map_add, map_smul, hF.isSc1.isSc1With_scDeriv.toBase_levelDeriv hx, hf.isSc1.isSc1With_scDeriv.toBase_levelDeriv hx',
    hg.isSc1.isSc1With_scDeriv.toBase_levelDeriv hx', scDeriv_family L hU hf hg hfg hUT hUTU hc hF hFf h1, hk, mul_zero, zero_smul,
    add_zero, L.proj_shift, scDeriv_add_smul hU hf hg hfg _ h1', h2, ← L.proj.toBase_comm]
  rfl

variable {A H : Submodule ℝ (E 0)} {AT HT : Submodule ℝ (T 0)} (hAT : ∀ x ∈ AT, L.proj 0 x ∈ A)
  (hHT : ∀ x ∈ HT, L.proj 0 x ∈ H ∧ L.coord x = 0) {e : T 0} (he : e ∈ T.smooth) (he' : L.proj 0 e ∈ E.smooth)

lemma proj_lift (n : ℕ) : L.proj n (ncMap_lift he n) = ncMap_lift he' n :=
  E.toBase_injective n (by rw [L.proj.toBase_comm, ncMap_toBase_lift, ncMap_toBase_lift])

include hHT in
lemma proj_mem_levelSub {n : ℕ} {k : T n} (hk : k ∈ T.levelSub HT n) : L.proj n k ∈ E.levelSub H n := by
  change E.toBase n (L.proj n k) ∈ H
  rw [L.proj.toBase_comm]; exact (hHT _ hk).1

include hf hg hUTU hFf hHT in
/-- **Class `C¹` on the levels** in the directions with `t = const`. -/
theorem contDiffOn_family {n : ℕ} (a : T n)
    (h1 : ContDiffOn ℝ 1 (fun η : E.levelSub H n => levelMap f n (L.proj n a + η + ncMap_lift he' n))
      {η | L.proj n a + (η : E n) + ncMap_lift he' n ∈ E.lvlSet U n})
    (h2 : ContDiffOn ℝ 1 (fun η : E.levelSub H n => levelMap g n (L.proj n a + η + ncMap_lift he' n))
      {η | L.proj n a + (η : E n) + ncMap_lift he' n ∈ E.lvlSet U n}) :
    ContDiffOn ℝ 1 (fun η : T.levelSub HT n => levelMap F n (a + η + ncMap_lift he n))
      {η | a + (η : T n) + ncMap_lift he n ∈ T.lvlSet UT n} := by
  let P : T.levelSub HT n →L[ℝ] E.levelSub H n :=
    ((L.proj n).comp (T.levelSub HT n).subtypeL).codRestrict (E.levelSub H n) fun η => proj_mem_levelSub L hHT η.2
  have e1 : ∀ η : T.levelSub HT n, L.proj n (a + η + ncMap_lift he n) = L.proj n a + (P η : E n) + ncMap_lift he' n := fun η => by
    rw [map_add, map_add, L.proj_lift he he']; rfl
  have e2 : ∀ η : T.levelSub HT n, L.coord (T.toBase n (a + η + ncMap_lift he n)) =
      L.coord (T.toBase n (a + ncMap_lift he n)) := fun η => by
    have : L.coord (T.toBase n (η : T n)) = 0 := (hHT _ η.2).2
    rw [map_add, map_add, map_add, map_add, this, add_zero, map_add, map_add]
  have hm : MapsTo P {η | a + (η : T n) + ncMap_lift he n ∈ T.lvlSet UT n}
      {η | L.proj n a + (η : E n) + ncMap_lift he' n ∈ E.lvlSet U n} := fun η hη => by
    have := proj_mem_lvlSet L hUTU hη
    rw [e1] at this; exact this
  refine ((h1.comp P.contDiff.contDiffOn hm).add
    ((h2.comp P.contDiff.contDiffOn hm).const_smul (c (L.coord (T.toBase n (a + ncMap_lift he n)))))).congr fun η hη => ?_
  rw [levelMap_family L hf hg hUTU hFf hη, e1, e2]; rfl

include hU hf hg hUT hUTU hFf hfg hc hF hAT hHT in
/-- **The contraction property of the family** follows from that of the two maps. -/
theorem contraction_family {n : ℕ}
    (h1 : ∀ lam > 0, ∃ r > 0, ∀ a : E (n + 1), E.toBase (n + 1) a ∈ A → ‖E.toBase (n + 1) a‖ < r →
      a + ncMap_lift he' (n + 1) ∈ E.lvlSet U (n + 1) → ∀ η : E (n + 1), η ∈ E.levelSub H (n + 1) → ‖E.incl n η‖ < r →
      a + η + ncMap_lift he' (n + 1) ∈ E.lvlSet U (n + 1) → ∀ k : E n, k ∈ E.levelSub H n →
        ‖levelDeriv (scDeriv U f) n (a + ncMap_lift he' (n + 1)) k -
          levelDeriv (scDeriv U f) n (a + η + ncMap_lift he' (n + 1)) k‖ ≤ lam * ‖k‖)
    (h2 : ∀ lam > 0, ∃ r > 0, ∀ a : E (n + 1), E.toBase (n + 1) a ∈ A → ‖E.toBase (n + 1) a‖ < r →
      a + ncMap_lift he' (n + 1) ∈ E.lvlSet U (n + 1) → ∀ η : E (n + 1), η ∈ E.levelSub H (n + 1) → ‖E.incl n η‖ < r →
      a + η + ncMap_lift he' (n + 1) ∈ E.lvlSet U (n + 1) → ∀ k : E n, k ∈ E.levelSub H n →
        ‖levelDeriv (scDeriv U g) n (a + ncMap_lift he' (n + 1)) k -
          levelDeriv (scDeriv U g) n (a + η + ncMap_lift he' (n + 1)) k‖ ≤ lam * ‖k‖) {lam : ℝ} (hl : 0 < lam) :
    ∃ r > 0, ∀ a : T (n + 1), T.toBase (n + 1) a ∈ AT → ‖T.toBase (n + 1) a‖ < r →
      a + ncMap_lift he (n + 1) ∈ T.lvlSet UT (n + 1) → ∀ η : T (n + 1), η ∈ T.levelSub HT (n + 1) → ‖T.incl n η‖ < r →
      a + η + ncMap_lift he (n + 1) ∈ T.lvlSet UT (n + 1) → ∀ k : T n, k ∈ T.levelSub HT n →
        ‖levelDeriv (scDeriv UT F) n (a + ncMap_lift he (n + 1)) k -
          levelDeriv (scDeriv UT F) n (a + η + ncMap_lift he (n + 1)) k‖ ≤ lam * ‖k‖ := by
  -- the function `c` is bounded near the parameter of `e`
  have hcc : ContinuousAt (fun x : T 0 => |c (L.coord (x + e))|) 0 :=
    (continuous_abs.comp (hc.continuous.comp (L.coord.continuous.comp (continuous_id.add continuous_const)))).continuousAt
  set M := |c (L.coord e)| + 1 with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨r₀, hr₀, hb⟩ := Metric.eventually_nhds_iff.1 (hcc.eventually_lt (g := fun _ => M) continuousAt_const
    (by simp only [zero_add, hM]; linarith))
  set K := ‖L.proj n‖ + ‖L.proj 0‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have hKn : ‖L.proj n‖ ≤ K := by rw [hK]; linarith [norm_nonneg (L.proj 0)]
  have hK1 : ‖L.proj 0‖ ≤ K := by rw [hK]; linarith [norm_nonneg (L.proj n)]
  obtain ⟨r₁, hr₁, k1⟩ := h1 (lam / (2 * K)) (by positivity)
  obtain ⟨r₂, hr₂, k2⟩ := h2 (lam / (2 * M * K)) (by positivity)
  refine ⟨min r₀ (min r₁ r₂ / K), by positivity, fun a haA har haU η hη hηr haη k hk => ?_⟩
  have har0 : ‖T.toBase (n + 1) a‖ < min r₁ r₂ / K := har.trans_le (min_le_right _ _)
  have hηr0 : ‖T.incl n η‖ < min r₁ r₂ / K := hηr.trans_le (min_le_right _ _)
  have e0 : L.coord (T.toBase (n + 1) η) = 0 := (hHT _ hη).2
  have ek : L.coord (T.toBase n k) = 0 := (hHT _ hk).2
  have b1 : E.toBase (n + 1) (L.proj (n + 1) a) ∈ A := by rw [L.proj.toBase_comm]; exact hAT _ haA
  have b2 : ‖E.toBase (n + 1) (L.proj (n + 1) a)‖ < min r₁ r₂ := by
    rw [L.proj.toBase_comm]
    calc _ ≤ K * ‖T.toBase (n + 1) a‖ := (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
      _ < K * (min r₁ r₂ / K) := by gcongr
      _ = _ := mul_div_cancel₀ _ hK0.ne'
  have b3 : ‖E.incl n (L.proj (n + 1) η)‖ < min r₁ r₂ := by
    rw [L.proj.incl_comm]
    calc _ ≤ K * ‖T.incl n η‖ := (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
      _ < K * (min r₁ r₂ / K) := by gcongr
      _ = _ := mul_div_cancel₀ _ hK0.ne'
  have b4 := proj_mem_levelSub L hHT hη
  have b5 := proj_mem_levelSub L hHT hk
  have p1 : L.proj (n + 1) (a + ncMap_lift he (n + 1)) = L.proj (n + 1) a + ncMap_lift he' (n + 1) := by
    rw [map_add, L.proj_lift he he']
  have p2 : L.proj (n + 1) (a + η + ncMap_lift he (n + 1)) = L.proj (n + 1) a + L.proj (n + 1) η + ncMap_lift he' (n + 1) := by
    rw [map_add, map_add, L.proj_lift he he']
  have b6 := proj_mem_lvlSet L hUTU haU
  have b7 := proj_mem_lvlSet L hUTU haη
  rw [p1] at b6
  rw [p2] at b7
  have q1 := k1 _ b1 (b2.trans_le (min_le_left _ _)) b6 _ b4 (b3.trans_le (min_le_left _ _)) b7 _ b5
  have q2 := k2 _ b1 (b2.trans_le (min_le_right _ _)) b6 _ b4 (b3.trans_le (min_le_right _ _)) b7 _ b5
  have c1 : L.coord (T.toBase (n + 1) (a + η + ncMap_lift he (n + 1))) =
      L.coord (T.toBase (n + 1) (a + ncMap_lift he (n + 1))) := by
    rw [map_add, map_add, map_add, map_add, e0, add_zero, map_add, map_add]
  have c2 : |c (L.coord (T.toBase (n + 1) (a + ncMap_lift he (n + 1))))| ≤ M := by
    rw [map_add, ncMap_toBase_lift]
    exact (hb (by rw [dist_zero_right]; exact har.trans_le (min_le_left _ _))).le
  rw [levelDeriv_family L hU hf hg hUT hUTU hFf hfg hc hF haU ek, levelDeriv_family L hU hf hg hUT hUTU hFf hfg hc hF haη ek, p1, p2, c1]
  set s := c (L.coord (T.toBase (n + 1) (a + ncMap_lift he (n + 1))))
  have hk' : ‖L.proj n k‖ ≤ K * ‖k‖ := (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  set x1 := levelDeriv (scDeriv U f) n (L.proj (n + 1) a + ncMap_lift he' (n + 1)) (L.proj n k)
  set x2 := levelDeriv (scDeriv U f) n (L.proj (n + 1) a + L.proj (n + 1) η + ncMap_lift he' (n + 1)) (L.proj n k)
  set y1 := levelDeriv (scDeriv U g) n (L.proj (n + 1) a + ncMap_lift he' (n + 1)) (L.proj n k)
  set y2 := levelDeriv (scDeriv U g) n (L.proj (n + 1) a + L.proj (n + 1) η + ncMap_lift he' (n + 1)) (L.proj n k)
  have hsum : x1 + s • y1 - (x2 + s • y2) = (x1 - x2) + s • (y1 - y2) := by module
  rw [hsum]
  calc ‖(x1 - x2) + s • (y1 - y2)‖ ≤ ‖x1 - x2‖ + |s| * ‖y1 - y2‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
    _ ≤ lam / (2 * K) * (K * ‖k‖) + M * (lam / (2 * M * K) * (K * ‖k‖)) := by
        refine add_le_add (q1.trans (by gcongr)) (mul_le_mul c2 (q2.trans (by gcongr)) (norm_nonneg _) hM0.le)
    _ = lam * ‖k‖ := by field_simp; ring

end ParameterLine

/-! ## 2. The parameters of the family -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodData

variable (D : GoodData α)

/-- **The space of the parameters `(a, (t, v), η)`.** -/
abbrev ParSpT : ScBanach := parDom (α.dom.nodes → ℂ) ((ScBanach.const (ℝ × D.family.𝔡.E)).prod D.Eu)

/-- The space `{(0, (0, 0), η)}`. -/
abbrev etaSubT : Submodule ℝ (D.ParSpT 0) := parSnd (α.dom.nodes → ℂ) (ℝ × D.family.𝔡.E) D.Eu

/-- The space `{(a, (t, v), 0)}`. -/
abbrev finSubT : Submodule ℝ (D.ParSpT 0) := parFst (α.dom.nodes → ℂ) (ℝ × D.family.𝔡.E) D.Eu

/-- The projection `(a, (t, v), η) ↦ (a, v, η)`. -/
def projT : ScOperator D.ParSpT D.ParSp where
  lvl n := (ContinuousLinearMap.fst ℝ (α.dom.nodes → ℂ) ((ℝ × D.family.𝔡.E) × D.Eu n)).prod
    ((((ContinuousLinearMap.snd ℝ ℝ D.family.𝔡.E).comp (ContinuousLinearMap.fst ℝ (ℝ × D.family.𝔡.E) (D.Eu n))).prod
      (ContinuousLinearMap.snd ℝ (ℝ × D.family.𝔡.E) (D.Eu n))).comp
        (ContinuousLinearMap.snd ℝ (α.dom.nodes → ℂ) ((ℝ × D.family.𝔡.E) × D.Eu n)))
  incl_comm _ _ := rfl

/-- The inclusion `(a, v, η) ↦ (a, (0, v), η)`. -/
def secT : ScOperator D.ParSp D.ParSpT where
  lvl n := (ContinuousLinearMap.fst ℝ (α.dom.nodes → ℂ) (D.family.𝔡.E × D.Eu n)).prod
    ((((ContinuousLinearMap.inr ℝ ℝ D.family.𝔡.E).comp (ContinuousLinearMap.fst ℝ D.family.𝔡.E (D.Eu n))).prod
      (ContinuousLinearMap.snd ℝ D.family.𝔡.E (D.Eu n))).comp
        (ContinuousLinearMap.snd ℝ (α.dom.nodes → ℂ) (D.family.𝔡.E × D.Eu n)))
  incl_comm _ _ := rfl

/-- The coordinate `t`. -/
def coordT : D.ParSpT 0 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ D.family.𝔡.E).comp ((ContinuousLinearMap.fst ℝ (ℝ × D.family.𝔡.E) (D.Eu 0)).comp
    (ContinuousLinearMap.snd ℝ (α.dom.nodes → ℂ) ((ℝ × D.family.𝔡.E) × D.Eu 0)))

/-- **The space of the parameters `(a, (t, v), η)` is `ℝ × ParSp`.** -/
def parLine : ParameterLine D.ParSp D.ParSpT where
  proj := D.projT
  sec := D.secT
  coord := D.coordT
  dir := (0, ((1, 0), 0))
  dir_smooth := D.ParSpT.mem_smooth_iff.2 fun n => ⟨(0, ((1, 0), 0)), by
    rw [ScBanach.prod_toBase, ScBanach.prod_toBase]
    exact Prod.ext (map_zero _) (Prod.ext (ScBanach.const_toBase _ n _) (map_zero _))⟩
  coord_dir := rfl
  proj_dir := rfl
  proj_sec _ := rfl
  decomp x := by
    obtain ⟨a, ⟨t, v⟩, η⟩ := x
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)
    · change a = a + t • (0 : α.dom.nodes → ℂ); rw [smul_zero, add_zero]
    · change t = 0 + t • (1 : ℝ); simp
    · change v = v + t • (0 : D.family.𝔡.E); rw [smul_zero, add_zero]
    · change η = η + t • (0 : D.Eu 0); rw [smul_zero, add_zero]

variable {D}

lemma parLine_proj (x : D.ParSpT 0) : D.parLine.proj 0 x = ((x.1, (x.2.1.2, x.2.2)) : D.ParSp 0) := rfl

lemma parLine_coord (x : D.ParSpT 0) : D.parLine.coord x = x.2.1.1 := rfl

lemma proj_mem_finSub {x : D.ParSpT 0} (hx : x ∈ D.finSubT) : D.parLine.proj 0 x ∈ D.finSub :=
  ⟨trivial, trivial, hx.2.2⟩

lemma proj_mem_etaSub {x : D.ParSpT 0} (hx : x ∈ D.etaSubT) :
    D.parLine.proj 0 x ∈ D.etaSub ∧ D.parLine.coord x = 0 := by
  have h2 : x.2.1 = 0 := hx.2.1
  exact ⟨⟨hx.1, congrArg Prod.snd h2, trivial⟩, congrArg Prod.fst h2⟩

/-! ## 3. The filled section of the family -/

variable {J : AlmostComplexStructure E Q} {β : ℝ → ℝ} (hβ : IsCutoff β) (hU : D.IsShort J) (S : AntiField J) (c : ℝ → ℝ)

/-- **The filled section of the family**: `(a, (t, v), η) ↦ f̂_J(a, v, η) + c(t) ĝ_S(a, v, η)`. -/
def familyFill (x : D.ParSpT 0) : D.Fu J 0 :=
  fill hβ hU (D.parLine.proj 0 x) + c (D.parLine.coord x) • crossFill hβ hU S (D.parLine.proj 0 x)

variable (D) in
/-- The domain of the filled section of the family. -/
def fillDomT : Set (D.ParSpT 0) := D.parLine.proj 0 ⁻¹' D.fillDom

lemma isOpen_fillDomT : IsOpen D.fillDomT := D.isOpen_fillDom.preimage (D.parLine.proj 0).continuous

variable {c} (hc : ContDiff ℝ ∞ c)

include hc in
/-- **The filled section of the family is sc-smooth.** -/
theorem isScSmooth_familyFill : IsScSmooth D.fillDomT (familyFill hβ hU S c) := by
  have hd : IsScDomain D.ParSpT D.fillDomT := isScDomain_open isOpen_fillDomT
  have hp : IsScSmooth D.fillDomT (D.parLine.proj 0) := D.parLine.proj.isScSmooth hd
  have h1 : IsScSmooth D.fillDomT (fill hβ hU ∘ D.parLine.proj 0) :=
    IsScSmooth.comp hd D.isScDomain_fillDom (isScSmooth_fill hβ hU) hp fun _ hx => hx
  have h2 : IsScSmooth D.fillDomT (crossFill hβ hU S ∘ D.parLine.proj 0) :=
    IsScSmooth.comp hd D.isScDomain_fillDom (isScSmooth_crossFill hβ hU S) hp fun _ hx => hx
  have h3 : IsScSmooth (F := ScBanach.const ℝ) D.fillDomT fun x => c (D.parLine.coord x) :=
    IsScSmooth.of_contDiffOn_finiteDimensional hd (hc.comp D.parLine.coord.contDiff).contDiffOn
  exact h1.add hd (h3.smul hd h2)

variable {o : NodeOrder α.dom}

include hc in
/-- **Propositions 4.23 (2) and 4.25 for the family near every point**, in the form of `FilledEstimates`: the neighbourhood is the same
for all levels, and the statements hold at all of its smooth points. -/
theorem exists_nhds_familyFill {e₀ : D.ParSpT 0} (he₀ : D.parLine.proj 0 e₀ ∈ D.fillOpen J o hβ) :
    ∃ N₀ : Set (D.ParSpT 0), IsOpen N₀ ∧ e₀ ∈ N₀ ∧ (∀ x ∈ N₀, D.parLine.proj 0 x ∈ D.fillOpen J o hβ) ∧
      ∀ N : Set (D.ParSpT 0), IsOpen N → N ⊆ N₀ → ∀ (_ : IsScSmooth N (familyFill hβ hU S c)) (e : D.ParSpT 0)
        (he : e ∈ D.ParSpT.smooth), e ∈ N →
        (∀ n : ℕ, ∃ r > 0, ∀ a : D.ParSpT n, D.ParSpT.toBase n a ∈ D.finSubT → ‖D.ParSpT.toBase n a‖ < r →
          ContDiffOn ℝ 1 (fun η : D.ParSpT.levelSub D.etaSubT n =>
            levelMap (F := D.Fu J) (familyFill hβ hU S c) n (a + η + ncMap_lift he n))
            {η | a + (η : D.ParSpT n) + ncMap_lift he n ∈ D.ParSpT.lvlSet N n}) ∧
        ∀ n : ℕ, ∀ lam > 0, ∃ r > 0, ∀ a : D.ParSpT (n + 1), D.ParSpT.toBase (n + 1) a ∈ D.finSubT →
          ‖D.ParSpT.toBase (n + 1) a‖ < r → a + ncMap_lift he (n + 1) ∈ D.ParSpT.lvlSet N (n + 1) →
          ∀ η : D.ParSpT (n + 1), η ∈ D.ParSpT.levelSub D.etaSubT (n + 1) → ‖D.ParSpT.incl n η‖ < r →
          a + η + ncMap_lift he (n + 1) ∈ D.ParSpT.lvlSet N (n + 1) →
          ∀ h : D.ParSpT n, h ∈ D.ParSpT.levelSub D.etaSubT n →
            ‖levelDeriv (scDeriv N (familyFill hβ hU S c)) n (a + ncMap_lift he (n + 1)) h -
              levelDeriv (scDeriv N (familyFill hβ hU S c)) n (a + η + ncMap_lift he (n + 1)) h‖ ≤ lam * ‖h‖ := by
  have h0 : D.parLine.proj 0 e₀ ∈ D.fillDom := fillOpen_subset o hβ he₀
  set U := D.fillNear hβ hU h0 with hUdef
  have hUo : IsOpen U := isOpen_fillNear hβ hU h0
  have hUd : IsScDomain D.ParSp U := isScDomain_open hUo
  have hUs : U ⊆ D.fillDom := inter_subset_left
  have hf := (isScSmooth_fill hβ hU).of_subset hUd hUs
  have hg := (isScSmooth_crossFill hβ hU S).of_subset hUd hUs
  have hfg : ∀ s : ℝ, IsScSmooth U fun p => fill hβ hU p + s • crossFill hβ hU S p := fun s =>
    hf.add hUd (hg.const_smul hUd s)
  refine ⟨D.parLine.proj 0 ⁻¹' (U ∩ D.fillOpen J o hβ),
    (hUo.inter (D.fillBase J o hβ).isOpen).preimage (D.parLine.proj 0).continuous,
    ⟨mem_fillNear hβ hU h0, he₀⟩, fun x hx => hx.2, fun N hN hNs hF e he heN => ?_⟩
  have hNU : ∀ x ∈ N, D.parLine.proj 0 x ∈ U := fun x hx => (hNs hx).1
  have he' : D.parLine.proj 0 e ∈ D.ParSp.smooth := D.parLine.proj.map_smooth he
  refine ⟨fun n => ⟨1, one_pos, fun a _ _ => ?_⟩, fun n lam hl => ?_⟩
  · exact D.parLine.contDiffOn_family hf hg hNU (fun _ _ => rfl) (fun _ => proj_mem_etaSub) he he' a
      (contDiffOn_fill hβ hU h0 subset_rfl he' n _) (contDiffOn_crossFill hβ hU h0 S subset_rfl he' n _)
  · exact D.parLine.contraction_family hUo hf hg hN hNU (fun _ _ => rfl) hfg (hc.differentiable (by simp)) hF
      (fun _ => proj_mem_finSub) (fun _ => proj_mem_etaSub) he he'
      (fun lam hl => contraction_fill hβ hU h0 hUo subset_rfl he' (hNU e heN) hf n hl)
      (fun lam hl => contraction_crossFill hβ hU h0 S hUo subset_rfl he' hg (hNU e heN) n hl) hl

end GoodData

end GWMemoir.General
