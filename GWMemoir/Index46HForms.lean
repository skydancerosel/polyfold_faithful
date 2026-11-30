import GWMemoir.FormsDensity

/-!
# The fibre of class `(2, δ₀)` at a constant map is infinite-dimensional

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, p. 7 and p. 51: the fibre of the
strong bundle `W` over a map `u` is the space of the anti-linear forms along `u` of class
`(2, δ₀)`, the Hilbert space `fibreSpace` of `GWMemoir.Fibres` (the closure of the
representatives `formsSub` in the block space).

On a surface without nodes whose charts are onto `ℝ²`, for a constant map `u ≡ q` into a target
of positive dimension, any almost complex structure and any atlas, this space is
infinite-dimensional.  The forms are those of the proof of `formsDense_const`: test functions in
the disc charts, glued by the partition of unity `ρ` of the atlas and projected to the
anti-linear forms (`projF`).  In one disc chart `j₀` where `ρ_{j₀}` does not vanish, one test
function `β_n(s)` of the first strip coordinate in one block, with disjoint supports, gives
forms `ρ_{j₀} · β_n · N` with `N` nowhere zero on the disc (a rank-one form has a non-zero
anti-linear part), and their representatives are linearly independent.

## What is formalized (namespace `GWMemoir`)

* `index46H_exists_reps`: the representatives of the glued and projected test forms lie in
  `formsSub` (the step of `formsDense_const` with the test tuples).
* `index46H_add_smul_ne_zero`: for `J₀² = -1` and `e ≠ 0`, `e + b • J₀ e ≠ 0`.
* `index46HBump`, `index46H_isTest_bump`, `index46H_ball_disjoint`: smooth bumps `β_n` of `s`
  with disjoint supports in a small interval, test functions on the cylinder.
* `index46H_projF_apply`: the glued and projected form of a tuple in one block.
* `index46H_fibreSpace_infinite`: the fibre space is infinite-dimensional.
* `index46H_sphere3_fibreSpace_infinite`: the instance on `sphere3`.
-/

set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Bundle
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Reps

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m}

/-- **The glued and projected test forms have representatives in `formsSub`** (the test tuples
in the proof of `formsDense_const`): for the partition of unity `ρ` of the atlas, every tuple
`φ` of test functions gives the representative of `projF J_q (∑_j ρ_j · testForm φ j)`. -/
theorem index46H_exists_reps (hX : X.nodes = ∅) (hT : ChartsOnto X) {q : Q} {u : X.S → Q}
    (hu : ∀ x, u x = q) (J : AlmostComplexStructure E Q) (A : SectionAtlas (E := E) X u)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ∃ ρ : SmoothPartitionOfUnity (Fin A.nd) 𝓘(ℝ, E2) X.S univ,
      (∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j)) ∧
      ∀ φ : Ix A → ℝ × ℝ → ℝ, (∀ o, IsTest (φ o)) →
        ∃ v ∈ formsSub J A δ h0 hmono,
          IsFormRep (projF (J.J q) fun y => ∑ j, ρ j y • testForm A φ j y) v := by
  obtain ⟨ρ, hρ⟩ := exists_partition hX hT A
  have hρ' : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j) := hρ
  refine ⟨ρ, hρ', fun φ hφ => ?_⟩
  choose D hDK hDψ using fun i j : Fin A.nd =>
    exists_chartChange hT (ρ := ρ j) (z := A.center i) (A.ε_pos i).ne' (A.ε_pos j).ne' (hρ' j)
  have hcG : ∀ o t, ContDiff ℝ ∞ (aG A (fun j => ρ j) o t) :=
    fun o t => contDiff_coef hT (ρ t.1) _ _ _ _ (hρ' t.1) _ _
  have hsG : ∀ o t, tsupport (aG A (fun j => ρ j) o t) ⊆ (D o.1 t.1).K :=
    fun o t => by
      rw [hDK o.1 t.1]
      exact tsupport_coef_sub hT _ _ _ _ _ _ _
  have hcP : ∀ o t, ContDiff ℝ ∞ (aPI A (J.J q) o t) := fun o t => contDiff_aP hT _ _ _ _ _ _ _
  have hsP : ∀ o t, tsupport (aPI A (J.J q) o t) ⊆ ((fun _ _ => idCC) o t : ChartChange).K :=
    fun o t => tsupport_aP _ _ _ _ _ _ _
  have hnn := isEmpty_neck_of_nodes_empty hX A
  set G := fOp δ h0 hmono (fun o t => D o.1 t.1) (aG A (fun j => ρ j)) hcG hsG (srcG A) with hG
  set P := fOp δ h0 hmono (fun _ _ => idCC) (aPI A (J.J q)) hcP hsP (srcP A) with hP
  set Φ : ∀ n, (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
    fun n => (1 / 2 : ℝ) • (G n + (P n).comp (G n)) with hΦ
  have hrep : ∀ ξ v, IsFormRep ξ (G 0 v) → IsFormRep (projF (J.J q) ξ) (Φ 0 v) := fun ξ v hv =>
    (hv.add (P_rep hT hu hnn (J.J q) hcP hsP hv)).smul (1 / 2 : ℝ)
  let w : (fibreBlocks A δ h0 hmono) 0 :=
    (fun o => toH (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hφ o), 0)
  have hwφ : ∀ o, w.1 o = toH (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hφ o) := fun o => rfl
  have hG' : IsFormRep (fun y => ∑ j, ρ j y • testForm A φ j y) (G 0 w) := by
    refine ⟨fun i d k => ?_, fun j => isEmptyElim j⟩
    refine (G_ae hT hu hρ' hDK hDψ hcG hsG (fun j => testForm A φ j) (fun o t => ?_)
      (i, d, k)).trans (Eventually.of_forall fun x =>
        (formDiscRep_sum hu A (fun j => ρ j) _ i d k x).symm)
    refine (ChartChange.comp_congr (hsG o t) (f' := φ (srcG A o t)) (by
      rw [hwφ (srcG A o t)]; exact MemLp.coeFn_toLp ((hφ _).memLp 2))).trans
      (Eventually.of_forall fun x => ?_)
    change aG A (fun j => ρ j) o t x * φ (srcG A o t) ((D o.1 t.1).ψ x) =
      aG A (fun j => ρ j) o t x * formDiscRep A t.1 t.2 o.2.2 (testForm A φ t.1) ((D o.1 t.1).ψ x)
    by_cases hx : aG A (fun j => ρ j) o t x = 0
    · rw [hx, zero_mul, zero_mul]
    have hxK : x ∈ pieceK (ρ t.1) (A.center o.1) (A.ε o.1) :=
      tsupport_coef_sub hT _ _ _ _ _ _ _ (subset_tsupport _ hx)
    have hxD := pieceK_sub (hρ' t.1) hxK
    rw [hDψ o.1 t.1 x ((hDK o.1 t.1).symm ▸ hxK),
      formDiscRep_testForm hT hu A φ t.1 t.2 o.2.2 (discCut_pos (pieceDom_sub hxD).2).ne']
    rfl
  exact ⟨Φ 0 w, ⟨projF (J.J q) _, fun y _ => by rw [hu y]; exact projF_mem J q _ y,
    hrep _ w hG'⟩, hrep _ w hG'⟩

end Reps

/-! ## An anti-linear part that does not vanish -/

section Algebra

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `J₀² = -1` and `e ≠ 0`, `e + b • J₀ e ≠ 0`: else `J₀ e = b • e` and `(1 + b²) e = 0`. -/
theorem index46H_add_smul_ne_zero {J₀ : E →L[ℝ] E} (hJ : ∀ v, J₀ (J₀ v) = -v) (b : ℝ) {e : E}
    (he : e ≠ 0) : e + b • J₀ e ≠ 0 := by
  intro h
  have h2 : J₀ e - b • e = 0 := by
    have h1 := congrArg J₀ h
    rw [map_add, map_smul, hJ, map_zero] at h1
    rw [← h1]; module
  have h3 : (1 + b ^ 2) • e = 0 := by
    have h4 : (1 + b ^ 2) • e = (e + b • J₀ e) - b • (J₀ e - b • e) := by module
    rw [h4, h, h2, smul_zero, sub_zero]
  have hpos : (1 + b ^ 2 : ℝ) ≠ 0 := by positivity
  exact he ((smul_eq_zero.1 h3).resolve_left hpos)

end Algebra

/-! ## Disjoint bumps in the first strip coordinate -/

section Bump

/-- The centre of the `n`-th bump: `s₀ + r 2⁻ⁿ / 2`. -/
def index46HCen (s₀ r : ℝ) (n : ℕ) : ℝ := s₀ + r * (1 / 2) ^ n / 2

/-- The radius of the `n`-th bump: `r 2⁻ⁿ / 8`. -/
def index46HRad (r : ℝ) (n : ℕ) : ℝ := r * (1 / 2) ^ n / 8

lemma index46HRad_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < index46HRad r n := by
  unfold index46HRad; positivity

lemma index46H_ball_sub {s₀ r : ℝ} (hr : 0 < r) (n : ℕ) {s : ℝ}
    (hs : s ∈ Metric.ball (index46HCen s₀ r n) (index46HRad r n)) : dist s s₀ < r := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
  rw [Real.dist_eq, abs_lt]
  have ht : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ht0 : 0 < (1 / 2 : ℝ) ^ n := by positivity
  have h1 : r * (1 / 2) ^ n ≤ r := by nlinarith
  have h2 : 0 < r * (1 / 2) ^ n := by positivity
  unfold index46HCen index46HRad at hs
  constructor <;> nlinarith [hs.1, hs.2]

lemma index46H_ball_disjoint {s₀ r : ℝ} (hr : 0 < r) {m n : ℕ} (hmn : m ≠ n) {s : ℝ}
    (hm : s ∈ Metric.ball (index46HCen s₀ r m) (index46HRad r m)) :
    s ∉ Metric.ball (index46HCen s₀ r n) (index46HRad r n) := by
  intro hn
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hm hn
  unfold index46HCen index46HRad at hm hn
  have key : ∀ {a b : ℕ}, a < b → r * (1 / 2 : ℝ) ^ b ≤ r * ((1 / 2) ^ a / 2) := by
    intro a b hab
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    calc (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ (a + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hab)
      _ = (1 / 2) ^ a / 2 := by rw [pow_succ]; ring
  rcases lt_or_gt_of_ne hmn with h | h
  · have h1 := key h
    have h0 : 0 < r * (1 / 2 : ℝ) ^ m := by positivity
    nlinarith [hm.1, hm.2, hn.1, hn.2]
  · have h1 := key h
    have h0 : 0 < r * (1 / 2 : ℝ) ^ n := by positivity
    nlinarith [hm.1, hm.2, hn.1, hn.2]

/-- The `n`-th bump: positive on the ball of radius `index46HRad r n`, zero off it. -/
def index46HBump (s₀ r : ℝ) (hr : 0 < r) (n : ℕ) : ContDiffBump (index46HCen s₀ r n) :=
  ⟨index46HRad r n / 2, index46HRad r n, by have := index46HRad_pos hr n; linarith,
    by have := index46HRad_pos hr n; linarith⟩

lemma index46H_isTest_bump (s₀ r : ℝ) (hr : 0 < r) (n : ℕ) :
    IsTest fun x : ℝ × ℝ => index46HBump s₀ r hr n x.1 :=
  isTest_of_s (index46HBump s₀ r hr n).contDiff
    (R := |index46HCen s₀ r n| + index46HRad r n) fun s hs => by
      refine (index46HBump s₀ r hr n).zero_of_le_dist ?_
      change index46HRad r n ≤ dist s (index46HCen s₀ r n)
      rw [Real.dist_eq]
      have := abs_sub_abs_le_abs_sub s (index46HCen s₀ r n)
      linarith

end Bump

/-! ## The test forms in one block of one disc chart -/

section Single

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} (A : SectionAtlas (E := E) X u)

lemma index46H_eq_of_crd {v w : E} (h : ∀ k, crd k v = crd k w) : v = w :=
  (Module.finBasis ℝ E).ext_elem fun k => by
    simpa only [crd, Module.Basis.coord_apply] using h k

lemma index46H_crd_basis (k k₀ : Fin (Module.finrank ℝ E)) :
    crd k (Module.finBasis ℝ E k₀) = if k₀ = k then 1 else 0 := by
  simp [crd, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

lemma index46H_crd_testForm (φ : Ix A → ℝ × ℝ → ℝ) (j : Fin A.nd)
    (k : Fin (Module.finrank ℝ E)) (y : X.S) (v : E2) :
    crd k (testForm A φ j y v) = (discCut (stripPt (A.center j) (A.ε j) y))⁻¹ *
      ∑ d' : Fin 2, φ (j, d', k) (stripPt (A.center j) (A.ε j) y) *
        (tangentCoordChange 𝓘(ℝ, E2) y (A.center j) y v) d' := by
  simp only [testForm, smul_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe, map_smul, crd_symm,
    ContinuousLinearMap.pi_apply, smul_eq_mul]
  simp

variable {A} {j₀ : Fin A.nd} {d₀ : Fin 2} {k₀ : Fin (Module.finrank ℝ E)}

lemma index46H_testForm_off (φ : Ix A → ℝ × ℝ → ℝ) (hφ : ∀ o, o ≠ (j₀, d₀, k₀) → φ o = 0)
    {j : Fin A.nd} (hj : j ≠ j₀) (y : X.S) (v : E2) : testForm A φ j y v = 0 :=
  index46H_eq_of_crd fun k => by
    rw [index46H_crd_testForm, map_zero, Finset.sum_eq_zero fun d' _ => by
      rw [hφ _ fun h => hj (congrArg Prod.fst h), Pi.zero_apply, zero_mul], mul_zero]

lemma index46H_testForm_on (φ : Ix A → ℝ × ℝ → ℝ) (hφ : ∀ o, o ≠ (j₀, d₀, k₀) → φ o = 0)
    (y : X.S) (v : E2) : testForm A φ j₀ y v =
      ((discCut (stripPt (A.center j₀) (A.ε j₀) y))⁻¹ *
        φ (j₀, d₀, k₀) (stripPt (A.center j₀) (A.ε j₀) y) *
          (tangentCoordChange 𝓘(ℝ, E2) y (A.center j₀) y v) d₀) • Module.finBasis ℝ E k₀ :=
  index46H_eq_of_crd fun k => by
    rw [index46H_crd_testForm, map_smul, index46H_crd_basis, smul_eq_mul]
    by_cases hk : k₀ = k
    · subst hk
      rw [if_pos rfl, Finset.sum_eq_single d₀ (fun d' _ hd' => by
        rw [hφ _ fun h => hd' (congrArg (fun o => o.2.1) h), Pi.zero_apply, zero_mul])
        (by simp)]
      ring
    · rw [if_neg hk, Finset.sum_eq_zero fun d' _ => by
        rw [hφ _ fun h => hk (congrArg (fun o => o.2.2) h).symm, Pi.zero_apply, zero_mul]]
      ring

/-- **The glued and projected form of a tuple in the block `(j₀, d₀, k₀)`**:
`½ ρ_{j₀} β⁻¹ φ · ((T v)_{d₀} e_{k₀} + (T (j v))_{d₀} J₀ e_{k₀})`. -/
lemma index46H_projF_apply (ρ : Fin A.nd → X.S → ℝ) (J₀ : E →L[ℝ] E) (φ : Ix A → ℝ × ℝ → ℝ)
    (hφ : ∀ o, o ≠ (j₀, d₀, k₀) → φ o = 0) (y : X.S) (v : E2) :
    projF J₀ (fun y => ∑ j, ρ j y • testForm A φ j y) y v =
      ((1 / 2) * ρ j₀ y * (discCut (stripPt (A.center j₀) (A.ε j₀) y))⁻¹ *
        φ (j₀, d₀, k₀) (stripPt (A.center j₀) (A.ε j₀) y)) •
        ((tangentCoordChange 𝓘(ℝ, E2) y (A.center j₀) y v) d₀ • Module.finBasis ℝ E k₀ +
          (tangentCoordChange 𝓘(ℝ, E2) y (A.center j₀) y (X.j.J y v)) d₀ •
            J₀ (Module.finBasis ℝ E k₀)) := by
  have hη : ∀ w, (∑ j, ρ j y • testForm A φ j y) w =
      (ρ j₀ y * ((discCut (stripPt (A.center j₀) (A.ε j₀) y))⁻¹ *
        φ (j₀, d₀, k₀) (stripPt (A.center j₀) (A.ε j₀) y) *
          (tangentCoordChange 𝓘(ℝ, E2) y (A.center j₀) y w) d₀)) • Module.finBasis ℝ E k₀ :=
    fun w => by
      rw [sum_apply, Finset.sum_eq_single j₀ (fun j _ hj => by
        rw [smul_apply, index46H_testForm_off φ hφ hj, smul_zero])
        (by simp), smul_apply, index46H_testForm_on φ hφ, smul_smul]
  simp only [projF, twist, Pi.smul_apply, Pi.add_apply, smul_apply,
    add_apply, ContinuousLinearMap.comp_apply]
  rw [hη, hη, map_smul]
  module

end Single

/-! ## The fibre space is infinite-dimensional -/

section Infinite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m}

/-- **The fibre of class `(2, δ₀)` at a constant map is infinite-dimensional** (Memoir p. 7):
on a surface without nodes whose charts are onto `ℝ²`, for a constant map into a target of
positive dimension, any almost complex structure and any atlas.  The representatives of the
forms `ρ_{j₀} β_n N` (disjoint bumps `β_n` in one block of the disc chart `j₀`) are linearly
independent. -/
theorem index46H_fibreSpace_infinite [Nontrivial E] [Nonempty X.S] (hX : X.nodes = ∅)
    (hT : ChartsOnto X) {q : Q} {u : X.S → Q} (hu : ∀ x, u x = q)
    (J : AlmostComplexStructure E Q) (A : SectionAtlas (E := E) X u) (δ : ℕ → ℝ)
    (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ¬ FiniteDimensional ℝ (fibreSpace J A δ h0 hmono) := by
  classical
  obtain ⟨ρ, hρ, hrep⟩ := index46H_exists_reps hX hT hu J A δ h0 hmono
  -- a disc chart where `ρ` does not vanish
  obtain ⟨y₀⟩ := ‹Nonempty X.S›
  obtain ⟨j₀, hj₀⟩ : ∃ j, ρ j y₀ ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := ρ.sum_eq_one (x := y₀) (mem_univ _)
    rw [finsum_eq_sum_of_fintype, Finset.sum_eq_zero fun j _ => h j] at h1
    exact zero_ne_one h1
  have hy₀ : y₀ ∈ discSet (A.center j₀) (A.ε j₀) := hρ j₀ (subset_tsupport _ hj₀)
  have hx₀D : stripPt (A.center j₀) (A.ε j₀) y₀ ∈ discD := hy₀.2
  have hx₀y : X.discPt (A.center j₀) (A.ε j₀) (stripPt (A.center j₀) (A.ε j₀) y₀) = y₀ :=
    by rw [NodalSurface.discPt, stripPt, place_placeInv _ (A.ε_pos j₀).ne']
       exact (extChartAt 𝓘(ℝ, E2) (A.center j₀)).left_inv hy₀.1
  set x₀ := stripPt (A.center j₀) (A.ε j₀) y₀ with hx₀
  let W : Set (ℝ × ℝ) := discD ∩ {x | ρ j₀ (X.discPt (A.center j₀) (A.ε j₀) x) ≠ 0}
  have hW : IsOpen W := isOpen_discD.inter
    (isOpen_ne_fun ((ρ j₀).contMDiff.continuous.comp (continuous_discPt hT _ _)) continuous_const)
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW x₀ ⟨hx₀D, by
    change ρ j₀ _ ≠ 0
    rw [hx₀y]; exact hj₀⟩
  -- the sets `U n` of the strip, of positive measure, with disjoint first coordinates
  let B : Set ℝ := Metric.ball x₀.2 r ∩ Ioo 0 1
  have hx₀B : x₀.2 ∈ B := by
    refine ⟨Metric.mem_ball_self hr, ?_⟩
    have h1 : x₀.1 ^ 2 + (x₀.2 - 1 / 2) ^ 2 < 1 / 8 := hx₀D
    constructor <;> nlinarith [sq_nonneg x₀.1]
  let U : ℕ → Set (ℝ × ℝ) :=
    fun n => Metric.ball (index46HCen x₀.1 r n) (index46HRad r n) ×ˢ B
  have hUW : ∀ n, U n ⊆ W := fun n p hp => hrW (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨index46H_ball_sub hr n hp.1, hp.2.1⟩)
  have hUpos : ∀ n, cyl (U n) ≠ 0 := fun n => by
    rw [cyl, Measure.prod_prod]
    refine mul_ne_zero ?_ ?_
    · rw [Real.volume_ball]
      exact (ENNReal.ofReal_pos.2 (by have := index46HRad_pos hr n; linarith)).ne'
    · refine (lt_of_lt_of_le ?_ (Measure.le_restrict_apply _ _)).ne'
      rw [inter_eq_left.2 fun t ht => Ioo_subset_Ioc_self ht.2]
      exact (Metric.isOpen_ball.inter isOpen_Ioo).measure_pos volume ⟨_, hx₀B⟩
  -- the test tuples
  let k₀ : Fin (Module.finrank ℝ E) := ⟨0, Module.finrank_pos⟩
  let o₀ : Ix A := (j₀, 0, k₀)
  let β : ℕ → ℝ × ℝ → ℝ := fun n x => index46HBump x₀.1 r hr n x.1
  have hβz : ∀ n x, x.1 ∉ Metric.ball (index46HCen x₀.1 r n) (index46HRad r n) → β n x = 0 :=
    fun n x hx => by
      by_contra h
      have h1 : x.1 ∈ Function.support (index46HBump x₀.1 r hr n) := h
      rw [(index46HBump x₀.1 r hr n).support_eq] at h1
      exact hx h1
  have hβp : ∀ n x, x.1 ∈ Metric.ball (index46HCen x₀.1 r n) (index46HRad r n) → β n x ≠ 0 :=
    fun n x hx => ((index46HBump x₀.1 r hr n).pos_of_mem_ball hx).ne'
  let φ : ℕ → Ix A → ℝ × ℝ → ℝ := fun n o => if o = o₀ then β n else 0
  have hφt : ∀ n o, IsTest (φ n o) := fun n o => by
    by_cases h : o = o₀
    · simp only [φ, if_pos h]; exact index46H_isTest_bump _ _ hr n
    · simp only [φ, if_neg h]
      exact ⟨contDiff_const, fun _ _ => rfl, ⟨0, fun _ _ _ => rfl⟩⟩
  have hφ0 : ∀ n o, o ≠ o₀ → φ n o = 0 := fun n o h => if_neg h
  choose v hvS hv using fun n => hrep (φ n) (hφt n)
  let ξ : ℕ → Form E X := fun n => projF (J.J q) fun y => ∑ j, ρ j y • testForm A (φ n) j y
  have hRall : ∀ (g : ℕ → ℝ) (t : Finset ℕ),
      IsFormRep (∑ n ∈ t, g n • ξ n) (∑ n ∈ t, g n • v n) := fun g t => by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact isFormRep_zero
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ((hv a).smul (g a)).add ih
  let F : ℕ → fibreSpace J A δ h0 hmono := fun n => ⟨v n, formsSub_le J A δ h0 hmono (hvS n)⟩
  have hli : LinearIndependent ℝ F := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    by_contra hgi
    have hg' : ∑ n ∈ s, g n • v n = 0 := by
      have h1 := congrArg Subtype.val hg
      simpa [F] using h1
    have hR := hRall g s
    rw [hg'] at hR
    have hae : ∀ᵐ x ∂cyl, ∀ k, formDiscRep A j₀ 0 k (∑ n ∈ s, g n • ξ n) x = 0 := by
      rw [ae_all_iff]
      intro k
      filter_upwards [hR.1 j₀ 0 k, val_zero_ae (k := 2) (hd := Neck.δ_nonneg δ h0 hmono 0)]
        with x h1 h2
      rw [← h1, show fDiscBlock (0 : (fibreBlocks A δ h0 hmono) 0) j₀ 0 k = 0 from rfl, h2]
      rfl
    obtain ⟨x, hxU, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hUpos i)
      (ae_restrict_of_ae hae)
    have hxW := hUW i hxU
    have hys : stripPt (A.center j₀) (A.ε j₀) (X.discPt (A.center j₀) (A.ε j₀) x) = x := by
      rw [stripPt, extChartAt_discPt hT, placeInv_place _ (A.ε_pos j₀).ne']
    have hyS := discPt_mem_source hT (A.center j₀) (A.ε j₀) x
    have hw₀ : tangentCoordChange 𝓘(ℝ, E2) (X.discPt (A.center j₀) (A.ε j₀) x) (A.center j₀)
        (X.discPt (A.center j₀) (A.ε j₀) x) (tangentCoordChange 𝓘(ℝ, E2) (A.center j₀)
          (X.discPt (A.center j₀) (A.ε j₀) x) (X.discPt (A.center j₀) (A.ε j₀) x)
            (EuclideanSpace.single 0 1)) = EuclideanSpace.single 0 1 := by
      rw [tangentCoordChange_comp ⟨⟨hyS, mem_extChartAt_source _⟩, hyS⟩,
        tangentCoordChange_self hyS]
    -- the value of the sum at the disc point of `x`
    have hsum : ∑ n ∈ s, g n * ((1 / 2) * ρ j₀ (X.discPt (A.center j₀) (A.ε j₀) x) *
        (discCut x)⁻¹ * β n x) = g i * ((1 / 2) * ρ j₀ (X.discPt (A.center j₀) (A.ε j₀) x) *
          (discCut x)⁻¹ * β i x) := by
      refine Finset.sum_eq_single_of_mem i hi fun n _ hn => ?_
      rw [hβz n x (index46H_ball_disjoint hr (Ne.symm hn) hxU.1), mul_zero, mul_zero]
    have hval : ((∑ n ∈ s, g n • ξ n) (X.discPt (A.center j₀) (A.ε j₀) x))
        (tangentCoordChange 𝓘(ℝ, E2) (A.center j₀) (X.discPt (A.center j₀) (A.ε j₀) x)
          (X.discPt (A.center j₀) (A.ε j₀) x) (EuclideanSpace.single 0 1)) =
        (g i * ((1 / 2) * ρ j₀ (X.discPt (A.center j₀) (A.ε j₀) x) * (discCut x)⁻¹ * β i x)) •
          (Module.finBasis ℝ E k₀ + (tangentCoordChange 𝓘(ℝ, E2)
            (X.discPt (A.center j₀) (A.ε j₀) x) (A.center j₀) (X.discPt (A.center j₀) (A.ε j₀) x)
            (X.j.J (X.discPt (A.center j₀) (A.ε j₀) x) (tangentCoordChange 𝓘(ℝ, E2)
              (A.center j₀) (X.discPt (A.center j₀) (A.ε j₀) x)
              (X.discPt (A.center j₀) (A.ε j₀) x) (EuclideanSpace.single 0 1)))) 0 •
            J.J q (Module.finBasis ℝ E k₀)) := by
      rw [← hsum, Finset.sum_smul, Finset.sum_apply, sum_apply]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Pi.smul_apply, smul_apply]
      change g n • projF (J.J q) (fun y => ∑ j, ρ j y • testForm A (φ n) j y) _ _ = _
      rw [index46H_projF_apply (j₀ := j₀) (d₀ := 0) (k₀ := k₀) (fun j => ρ j) (J.J q) (φ n)
        (hφ0 n), hys, hw₀, smul_smul]
      simp [φ, o₀]
    have hzero : ((∑ n ∈ s, g n • ξ n) (X.discPt (A.center j₀) (A.ε j₀) x))
        (tangentCoordChange 𝓘(ℝ, E2) (A.center j₀) (X.discPt (A.center j₀) (A.ε j₀) x)
          (X.discPt (A.center j₀) (A.ε j₀) x) (EuclideanSpace.single 0 1)) = 0 := by
      refine index46H_eq_of_crd fun k => ?_
      have h1 := hx k
      simp only [formDiscRep, formAt_of_const hu, ContinuousLinearMap.comp_apply] at h1
      rw [map_zero]
      exact (mul_eq_zero.1 h1).resolve_left (discCut_pos hxW.1).ne'
    rw [hval] at hzero
    refine (smul_eq_zero.1 hzero).elim (fun h => ?_) fun h => index46H_add_smul_ne_zero
      (J.J_J q) _ ((Module.finBasis ℝ E).ne_zero k₀) h
    have hc : g i * ((1 / 2) * ρ j₀ (X.discPt (A.center j₀) (A.ε j₀) x) * (discCut x)⁻¹ *
        β i x) ≠ 0 := mul_ne_zero hgi (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
          hxW.2) (inv_ne_zero (discCut_pos hxW.1).ne')) (hβp i x hxU.1))
    exact hc h
  intro hfin
  have : Finite ℕ := hli.finite
  exact not_finite ℕ

/-- **Instance**: the fibre at a constant map from the three-pointed sphere is
infinite-dimensional, for any almost complex structure and any atlas. -/
theorem index46H_sphere3_fibreSpace_infinite [Nontrivial E] (J : AlmostComplexStructure E Q)
    (q : Q) (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) : ¬ FiniteDimensional ℝ (fibreSpace J A δ h0 hmono) :=
  have : Nonempty sphere3.S := ⟨(sphere3.marked : Fin 3 ↪ sphere3.S) 0⟩
  index46H_fibreSpace_infinite rfl sphere3_chartsOnto (fun _ => rfl) J A δ h0 hmono

end Infinite

end GWMemoir
