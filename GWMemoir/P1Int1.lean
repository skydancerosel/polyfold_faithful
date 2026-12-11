import GWMemoir.P1Ev
import GWMemoir.Torus4ZL1

/-!
# The local sheet formula with one sign for a family of forms, its constancy and the integral

HWZ, *Applications of Polyfold Theory I* (Mem. AMS 248, no. 1179), Theorem 1.12 (p. 9), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`; read through the 2021 book, Definition 9.3.5 (p. 426), (9.21) (p. 441), the
sheet integrals of §9.5, Theorem 9.5.4 (p. 438), Theorem 15.4.1 and Definition 15.4.2
(pp. 701–702).  The statements are for a strong ep-bundle model `A`, a section `f`, an oriented
regular perturbation `P`, and a parametrization `Φ : (ℝ²)³ → |supp Θ|`.

The forms `ev^*τ_D` for the data `D` of `P1DiscData` do not all have densities of one sign; the
sign of the local sheet formula is the sign of the frame of a graph chart against the
orientation, the same for every form.  So the formula is stated for a family `w k` of forms with
densities `ρ k`, with one sign for the whole family.

* `p1_sheetSum_eq_unif`: `t4zl_sheetSum_eq` with one sign for every form.
* `P1LocAt`: the local sheet formula at `Φ(y₀)` with sign `σ`, for every member of the family.
* **`p1_locAt`**: the local sheet formula with a sign `σ = ±1` from a parametrization of the
  zeros near the point, trivial isotropy, and graph charts with measure preserving coordinates
  on whose frames `w k` takes the value `s₀ ρ_k` (`t4zl_locAt`, for a family).
* `p1_sign_eq`, **`p1_sign_const`**: on a preconnected open `Ω`, at each point of which some
  member of the family has a continuous nonnegative integrable density positive there, the signs
  of the local formulas at the points of `Ω` are all equal.
* **`p1_integral_eq`**: with the formula of sign `ε` at every point of `Ω`, `Φ` injective on `Ω`,
  the local values near the points with `G ∉ K₀` equal to `0` (`t4zi_loc_off`), and every point
  with `G ∈ K₀` of the form `Φ(y)`, `y ∈ Ω`: `∫_{(Θ, T̂)} w_k = ε ∫ ρ_k` for every `ρ_k`
  supported in `Ω` and nonzero only where `G ∘ Φ ∈ K₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.SBLocalization Polyfold.EpGroupoid

universe u

/-! ## 1. One sign for every form -/

section Sheet

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {n : ℕ} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] {Θ : Obj → ℚ}

open scoped Classical in
/-- **The sum of the sheet integrals near `x` with one sign for every form** ((9.21)): as
`t4zl_sheetSum_eq`; the sign `s = ±1` is the sign of the frame of the graph chart against the
common orientation, chosen before the form. -/
theorem p1_sheetSum_eq_unif (F : X.FormEval n Ω) (hn : 0 < n) {x : Obj}
    (C : X.OrientedTameStructure n Θ x) {N : Set Obj} (hM : ∀ i, C.M i = N)
    (hS : ∀ i, C.M i ∈ F.sheets) (c : X.PObj.GraphChart n N) (hx : x ∈ N)
    (hagree : ∀ i j, ∀ y ∈ N, ((C.orient i).tangent y).IsPos (c.tvec y) ↔
      ((C.orient j).tangent y).IsPos (c.tvec y))
    (hσ : ∑ i, (C.σ i : ℝ) = 1) :
    ∃ W : Set Obj, IsOpen W ∧ x ∈ W ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ w : Ω, ∀ A ⊆ N ∩ W, MeasurableSet (c.coord '' A) →
        C.sheetSum (F.sheetIntegration hn) w A =
          s * ∫ u in c.coord '' A, F.ev w (c.tvec (c.q u)) := by
  have hne : Nonempty C.ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hσ
    exact zero_ne_one hσ
  obtain ⟨i₀⟩ := hne
  have hNs : X.PObj.IsSmoothSubmanifold N := hM i₀ ▸ (C.isSubmanifoldOfDim i₀).1
  obtain ⟨W, hW, hxW, s, hs, hsW⟩ := t4zl_sign_local hn (hM i₀) hNs c (C.orient i₀) hx
  refine ⟨W, hW, hxW, s, hs, fun w A hA hAm => ?_⟩
  have hsi : ∀ i, ∀ y ∈ A, c.frameSgn (C.orient i).tangent y = s := fun i y hy => by
    rw [← hsW y (hA hy)]
    unfold MPolyfold.GraphChart.frameSgn
    by_cases h : ((C.orient i).tangent y).IsPos (c.tvec y)
    · rw [if_pos h, if_pos ((hagree i i₀ y (hA hy).1).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((hagree i i₀ y (hA hy).1).2 h'))]
  unfold OrientedTameStructure.sheetSum
  rw [Finset.sum_congr rfl fun i _ => by
    rw [FormEval.sheetIntegration_integ, t4zl_integ_eq F (hM i) (hS i) c (C.orient i) w
      (fun y hy => (hA hy).1) hAm (hsi i)], ← Finset.sum_mul, hσ, one_mul]

end Sheet

/-! ## 2. The local sheet formula for a family of forms -/

section Local

variable {A : SEP.{u}} {f : A.Obj → A.W} {m : ℕ} (P : OrientedRegularPerturbation A f m)
  {ι : Type*} (w : ι → A.baseEP.epFormsInfty (m + 1)) (ρ : ι → (Fin 3 → E2) → ℝ)

/-- **The local sheet formula at `Φ(y₀)` with sign `σ`, for the whole family** (Definition
9.3.5, (9.21)): there are `r > 0` with `B(y₀, r) ⊆ Ω`, an open `O ∋ Φ(y₀)` inside `Φ(B(y₀, r))`,
and an oriented tame structure `C` describing `T̂`, with sheets in the integration class and
`O ⊆ |U(C)|`, whose local measure of `Φ(A')` for `w k` is `σ ∫_{A'} ρ_k`, for every `k` and
every measurable `A' ⊆ B(y₀, r)` with `Φ(A') ⊆ O`. -/
def P1LocAt (σ : ℝ) (Φ : (Fin 3 → E2) → A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))
    (Ω : Set (Fin 3 → E2)) (y₀ : Fin 3 → E2) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Metric.ball y₀ r ⊆ Ω ∧
    ∃ O : Set (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ))), IsOpen O ∧ Φ y₀ ∈ O ∧
      O ⊆ Φ '' Metric.ball y₀ r ∧
      ∃ x, ∃ C : A.X.OrientedTameStructure (m + 1) (fun z => (P.Λ (f z) : ℚ)) x,
        (∀ i, C.M i ∈ (A.baseEP.epFormsInftyEval (m + 1)).sheets) ∧ C.Represents P.T ∧
        Subtype.val '' O ⊆ A.X.π '' C.U ∧
        ∀ k, ∀ A' ⊆ Metric.ball y₀ r, MeasurableSet A' → Φ '' A' ⊆ O →
          C.localMeasure ((A.baseEP.epFormsInftyEval (m + 1)).sheetIntegration
            (Nat.succ_pos m)) (w k) (Subtype.val '' (Φ '' A')) = σ * ∫ p in A', ρ k p

/-- **The local sheet formula at `Φ(y₀)` with a sign `σ = ±1`, for a family** (Definition 9.3.5,
(9.21), Theorem 15.4.1; `t4zl_locAt` with one sign for every form), for the trivial
multisection with a canonical orientation.  The zeros of `f` near `x = obj y₀` are the points
`obj p`, `p ∈ B(y₀, r) ⊆ Ω`; the isotropy of `x` is trivial; and on every small open `U ∋ x` the
sheet `Z ∩ U` has a graph chart whose coordinates are a measure preserving `ψ` and on whose
frames `w k = s₀ ρ_k`; `Φ` reads `π ∘ obj` on `B(y₀, r)`. -/
theorem p1_locAt (Φ : (Fin 3 → E2) → A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))
    (Ω : Set (Fin 3 → E2)) (y₀ : Fin 3 → E2)
    (hΛ : P.Λ = zeroMultisection A) (hf : A.B.IsScFredholmSection f)
    (hsec : A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf y hy)
    (hcan : ∀ x ∈ EpGroupoid.supp (fun z => (P.Λ (f z) : ℚ)),
      ∃ (K : KernelBranching A f P.Λ x) (hc : K.FramesContinuous hf hsec o)
        (hn : ∀ i, K.dim i = m + 1), (K.toOrientedTame hc hn).Represents P.T)
    {Z : Set A.Obj} (hΘ : (fun z => (P.Λ (f z) : ℚ)) = Z.indicator 1)
    (obj : (Fin 3 → E2) → A.Obj) (hxZ : obj y₀ ∈ Z)
    (hiso : Nat.card (A.X.Isotropy (obj y₀)) = 1) {r : ℝ} (hr0 : 0 < r)
    (hΦ : ∀ p ∈ Metric.ball y₀ r, (Φ p).1 = A.X.π (obj p)) (hrΩ : Metric.ball y₀ r ⊆ Ω)
    {W₀ : Set A.Obj} (hW₀ : IsOpen W₀) (hxW₀ : obj y₀ ∈ W₀)
    (hNb : ∀ y ∈ Z ∩ W₀, ∃ p ∈ Metric.ball y₀ r, obj p = y)
    (hinj : ∀ p ∈ Metric.ball y₀ r, ∀ p' ∈ Metric.ball y₀ r,
      A.X.π (obj p) = A.X.π (obj p') → obj p = obj p')
    (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (hchart : ∀ (K : KernelBranching A f P.Λ (obj y₀)) (U : Set A.Obj), IsOpen U →
      obj y₀ ∈ U → U ⊆ W₀ → U ⊆ K.U →
      (∀ y ∈ Z ∩ U, ∃ j, y ∈ K.M j ∧
        A.X.PObj.submanifoldTangent (Z ∩ U) y = A.X.PObj.submanifoldTangent (K.M j) y) →
      ∃ (c : A.X.PObj.GraphChart (m + 1) (Z ∩ U))
        (ψ : (Fin 3 → E2) ≃ₜ EuclideanSpace ℝ (Fin (m + 1))),
        MeasurePreserving ψ volume volume ∧
        (∀ p ∈ Metric.ball y₀ r, obj p ∈ U → c.coord (obj p) = ψ p) ∧
        ∀ k, ∀ p ∈ Metric.ball y₀ r, obj p ∈ U →
          (A.baseEP.epFormsInftyEval (m + 1)).ev (w k) (c.tvec (obj p)) = s₀ * ρ k p) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ P1LocAt P w ρ σ Φ Ω y₀ := by
  classical
  have hsupp : EpGroupoid.supp (fun z => (P.Λ (f z) : ℚ)) = Z := by
    ext y
    change 0 < (fun z => (P.Λ (f z) : ℚ)) y ↔ _
    rw [hΘ]
    by_cases hy : y ∈ Z
    · rw [indicator_of_mem hy]; exact ⟨fun _ => hy, fun _ => zero_lt_one⟩
    · rw [indicator_of_notMem hy]; exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h hy⟩
  have hsat : ∀ y y', y ∈ Z → A.X.π y' = A.X.π y → y' ∈ Z := by
    intro y y' hy hπ
    obtain ⟨φ, hφs, hφt⟩ := (A.X.π_eq_π_iff).1 hπ
    rw [← hsupp] at hy ⊢
    have hfun := P.isBranched.isFunctorial φ
    rw [hφs, hφt] at hfun
    have hy0 : (0 : ℚ) < (P.Λ (f y) : ℚ) := hy
    have hy1 : (0 : ℚ) < (P.Λ (f y') : ℚ) := by rw [hfun]; exact hy0
    exact hy1
  have hxs : obj y₀ ∈ EpGroupoid.supp (fun z => (P.Λ (f z) : ℚ)) := hsupp ▸ hxZ
  obtain ⟨K, hc, hn, hR⟩ := hcan _ hxs
  obtain ⟨C, hS, hCT, hCW, hCU, hM, hσ, hag, htan⟩ := t4zl_exists_structure hΛ hf hsec o K hc
    hn hR (A.baseEP.epFormsInftyEval (m + 1)) hΘ hxZ hW₀ hxW₀
  obtain ⟨c, ψ, hψ, hcoord, hev⟩ := hchart K C.U C.isOpen_U C.mem_U hCW hCU htan
  obtain ⟨W, hW, hxW, s, hs, hsum⟩ := p1_sheetSum_eq_unif (A.baseEP.epFormsInftyEval (m + 1))
    (Nat.succ_pos m) C hM hS c ⟨hxZ, C.mem_U⟩ (fun i j y hy => hag i j y hy _) hσ
  have hpt : ∀ p ∈ Metric.ball y₀ r, ∀ y ∈ C.U, A.X.π y = (Φ p).1 → y = obj p := by
    intro p hp y hy hπ
    obtain ⟨y', hy', hπ'⟩ := (Φ p).2
    rw [hsupp] at hy'
    have hyZ : y ∈ Z := hsat y' y hy' (hπ.trans hπ'.symm)
    obtain ⟨p', hp', rfl⟩ := hNb y ⟨hyZ, hCW hy⟩
    exact hinj p' hp' p hp (hπ.trans (hΦ p hp))
  set O : Set (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ))) :=
    Subtype.val ⁻¹' (A.X.π '' (W ∩ C.U)) with hOdef
  have hOo : IsOpen O :=
    (A.X.proposition_7_1_8 _ (hW.inter C.isOpen_U)).preimage continuous_subtype_val
  have hsub : ∀ A' ⊆ Metric.ball y₀ r, Φ '' A' ⊆ O → obj '' A' ⊆ (Z ∩ C.U) ∩ W := by
    rintro A' hA' hΦA _ ⟨p, hp, rfl⟩
    obtain ⟨y, hy, hπ⟩ := hΦA (mem_image_of_mem Φ hp)
    have hyp := hpt p (hA' hp) y hy.2 hπ
    obtain ⟨y', hy', hπ'⟩ := (Φ p).2
    rw [hsupp] at hy'
    rw [← hyp]
    exact ⟨⟨hsat y' y hy' (hπ.trans hπ'.symm), hy.2⟩, hy.1⟩
  refine ⟨s * s₀, ?_, r, hr0, hrΩ, O, hOo,
    ⟨obj y₀, ⟨hxW, C.mem_U⟩, (hΦ y₀ (Metric.mem_ball_self hr0)).symm⟩, ?_,
    obj y₀, C, hS, hCT, ?_, fun k A' hA' hA'm hΦA => ?_⟩
  · rcases hs with rfl | rfl <;> rcases hs₀ with rfl | rfl <;> norm_num
  · rintro t ⟨y, hy, hπ⟩
    obtain ⟨y', hy', hπ'⟩ := t.2
    rw [hsupp] at hy'
    have hyZ : y ∈ Z := hsat y' y hy' (hπ.trans hπ'.symm)
    obtain ⟨p, hp, rfl⟩ := hNb y ⟨hyZ, hCW hy.2⟩
    exact ⟨p, hp, Subtype.ext ((hΦ p hp).trans hπ)⟩
  · rintro _ ⟨t, ⟨y, hy, hπ⟩, rfl⟩
    exact ⟨y, hy.2, hπ⟩
  · have hAN := hsub A' hA' hΦA
    have hpre : ∀ i, A.X.π ⁻¹' (Subtype.val '' (Φ '' A')) ∩ C.M i = obj '' A' ∩ C.M i := by
      intro i
      ext y
      constructor
      · rintro ⟨⟨_, ⟨p, hp, rfl⟩, hπ⟩, hyM⟩
        refine ⟨⟨p, hp, ?_⟩, hyM⟩
        exact (hpt p (hA' hp) y (C.subset_U i hyM) hπ.symm).symm
      · rintro ⟨⟨p, hp, rfl⟩, hyM⟩
        exact ⟨⟨Φ p, mem_image_of_mem Φ hp, hΦ p (hA' hp)⟩, hyM⟩
    have him : c.coord '' (obj '' A') = ψ '' A' := by
      rw [image_image]
      exact image_congr fun p hp =>
        hcoord p (hA' hp) (hAN (mem_image_of_mem obj hp)).1.2
    have hI : ∫ p in A', (A.baseEP.epFormsInftyEval (m + 1)).ev (w k) (c.tvec (c.q (ψ p))) =
        s₀ * ∫ p in A', ρ k p := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hA'm fun p hp => ?_
      have hpN := hAN (mem_image_of_mem obj hp)
      change (A.baseEP.epFormsInftyEval (m + 1)).ev (w k) (c.tvec (c.q (ψ p))) = s₀ * ρ k p
      rw [← hcoord p (hA' hp) hpN.1.2, c.q_coord' hpN.1, hev k p (hA' hp) hpN.1.2]
    have h1 : C.sheetSum ((A.baseEP.epFormsInftyEval (m + 1)).sheetIntegration
        (Nat.succ_pos m)) (w k) (A.X.π ⁻¹' (Subtype.val '' (Φ '' A'))) =
        C.sheetSum ((A.baseEP.epFormsInftyEval (m + 1)).sheetIntegration (Nat.succ_pos m)) (w k)
          (obj '' A') := C.sheetSum_congr _ (w k) hpre
    have h2 := hsum (w k) (obj '' A') hAN
      (by rw [him]; exact ψ.measurableEmbedding.measurableSet_image' hA'm)
    rw [him, hψ.setIntegral_image_emb ψ.measurableEmbedding, hI, ← mul_assoc] at h2
    have h3 : C.localMeasure ((A.baseEP.epFormsInftyEval (m + 1)).sheetIntegration
        (Nat.succ_pos m)) (w k) (Subtype.val '' (Φ '' A')) =
        ((Nat.card (A.X.Isotropy (obj y₀)) : ℝ))⁻¹ *
          C.sheetSum ((A.baseEP.epFormsInftyEval (m + 1)).sheetIntegration (Nat.succ_pos m)) (w k)
            (A.X.π ⁻¹' (Subtype.val '' (Φ '' A'))) := rfl
    rw [h3, hiso, Nat.cast_one, inv_one, one_mul, h1, h2]

end Local

/-! ## 3. The sign is constant on a preconnected open set -/

/-- `∫_{A'} g > 0` for a continuous nonnegative integrable `g` when `A'` contains an open set
on which `g` is somewhere positive. -/
theorem p1_setIntegral_pos {g : (Fin 3 → E2) → ℝ} (hgc : Continuous g) (hg0 : ∀ y, 0 ≤ g y)
    (hgi : Integrable g) {A' W : Set (Fin 3 → E2)} (hW : IsOpen W) (hWA : W ⊆ A')
    {q : Fin 3 → E2} (hqW : q ∈ W) (hq : 0 < g q) : 0 < ∫ p in A', g p := by
  have hnn : 0 ≤ᵐ[volume.restrict A'] g := Eventually.of_forall hg0
  refine (setIntegral_pos_iff_support_of_nonneg_ae hnn hgi.integrableOn).2 ?_
  have hWo : IsOpen (support g ∩ W) := (isOpen_ne_fun hgc continuous_const).inter hW
  exact lt_of_lt_of_le (hWo.measure_pos volume ⟨q, hq.ne', hqW⟩)
    (measure_mono (inter_subset_inter_right _ hWA))

section Sign

variable {A : SEP.{u}} {f : A.Obj → A.W} {m : ℕ} (P : OrientedRegularPerturbation A f m)
  {ι : Type*} (w : ι → A.baseEP.epFormsInfty (m + 1)) (ρ : ι → (Fin 3 → E2) → ℝ)

/-- **The points carried by a local formula of sign `σ`**: `q` lies in `B(y₀, r) ∩ Φ⁻¹(O)` for
the data of a local formula `P1LocAt σ` at some `y₀`. -/
def P1Carried (σ : ℝ) (Φ : (Fin 3 → E2) → A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))
    (Ω : Set (Fin 3 → E2)) (q : Fin 3 → E2) : Prop :=
  ∃ y₀ : Fin 3 → E2, ∃ r : ℝ, 0 < r ∧ Metric.ball y₀ r ⊆ Ω ∧
    ∃ O : Set (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ))), IsOpen O ∧
      O ⊆ Φ '' Metric.ball y₀ r ∧
      (∃ x, ∃ C : A.X.OrientedTameStructure (m + 1) (fun z => (P.Λ (f z) : ℚ)) x,
        (∀ i, C.M i ∈ (A.baseEP.epFormsInftyEval (m + 1)).sheets) ∧ C.Represents P.T ∧
        Subtype.val '' O ⊆ A.X.π '' C.U ∧
        ∀ k, ∀ A' ⊆ Metric.ball y₀ r, MeasurableSet A' → Φ '' A' ⊆ O →
          C.localMeasure ((A.baseEP.epFormsInftyEval (m + 1)).sheetIntegration
            (Nat.succ_pos m)) (w k) (Subtype.val '' (Φ '' A')) = σ * ∫ p in A', ρ k p) ∧
      q ∈ Metric.ball y₀ r ∩ Φ ⁻¹' O

lemma p1Carried_of_locAt {σ : ℝ} {Φ : (Fin 3 → E2) → A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ))}
    {Ω : Set (Fin 3 → E2)} {y₀ : Fin 3 → E2} (h : P1LocAt P w ρ σ Φ Ω y₀) :
    P1Carried P w ρ σ Φ Ω y₀ := by
  obtain ⟨r, hr0, hrΩ, O, hO, hsO, hOΦ, hC⟩ := h
  exact ⟨y₀, r, hr0, hrΩ, O, hO, hOΦ, hC, Metric.mem_ball_self hr0, hsO⟩

/-- **Two local formulas carrying a point where a density of the family is positive have the
same sign**: both give the branched measure of `K = O₁ ∩ O₂` (`t4zj_localMeasure_eq`), as
`σᵢ ∫_{Φ⁻¹K ∩ Bᵢ} ρ_k`, and these integrals are positive. -/
theorem p1_sign_eq (Φ : (Fin 3 → E2) → A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))
    {Ω : Set (Fin 3 → E2)} (hΩ : IsOpen Ω)
    (hΦm : ∀ K, MeasurableSet[borel (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))] K →
      MeasurableSet (Φ ⁻¹' K))
    (hΦc : ContinuousOn Φ Ω) {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1)
    {q : Fin 3 → E2} (h₁ : P1Carried P w ρ σ₁ Φ Ω q) (h₂ : P1Carried P w ρ σ₂ Φ Ω q)
    {k : ι} (hkc : Continuous (ρ k)) (hk0 : ∀ y, 0 ≤ ρ k y) (hki : Integrable (ρ k))
    (hkq : 0 < ρ k q) : σ₁ = σ₂ := by
  obtain ⟨y₁, r₁, -, hrΩ₁, O₁, hO₁, hOΦ₁, ⟨x₁, C₁, hS₁, hT₁, hOU₁, hl₁⟩, hq₁⟩ := h₁
  obtain ⟨y₂, r₂, -, hrΩ₂, O₂, hO₂, hOΦ₂, ⟨x₂, C₂, hS₂, hT₂, hOU₂, hl₂⟩, hq₂⟩ := h₂
  set K := O₁ ∩ O₂ with hKdef
  have hKo : IsOpen K := hO₁.inter hO₂
  have hKb : MeasurableSet[borel (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))] K :=
    MeasurableSpace.measurableSet_generateFrom hKo
  have hKm := hΦm K hKb
  have himg : ∀ {y : Fin 3 → E2} {r : ℝ} {O : Set (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))},
      K ⊆ O → O ⊆ Φ '' Metric.ball y r → Φ '' (Φ ⁻¹' K ∩ Metric.ball y r) = K :=
    fun hKO hOΦ => by
      refine Subset.antisymm (fun _ ⟨p, hp, hp'⟩ => hp' ▸ hp.1) fun t ht => ?_
      obtain ⟨p, hp, rfl⟩ := hOΦ (hKO ht)
      exact ⟨p, ⟨ht, hp⟩, rfl⟩
  have hK₁ : K ⊆ O₁ := inter_subset_left
  have hK₂ : K ⊆ O₂ := inter_subset_right
  have e₁ := hl₁ k _ inter_subset_right (hKm.inter Metric.isOpen_ball.measurableSet)
    ((himg hK₁ hOΦ₁).symm ▸ hK₁)
  have e₂ := hl₂ k _ inter_subset_right (hKm.inter Metric.isOpen_ball.measurableSet)
    ((himg hK₂ hOΦ₂).symm ▸ hK₂)
  rw [himg hK₁ hOΦ₁] at e₁
  rw [himg hK₂ hOΦ₂] at e₂
  have heq := EpLocal.t4zj_localMeasure_eq (A.baseEP.epFormsInftyEval (m + 1)) (Nat.succ_pos m)
    P.isBranched P.isCompact P.isOrientation P.loc (w k) C₁ C₂ hS₁ hS₂ hT₁ hT₂ hKb
    ((image_mono hK₁).trans hOU₁) ((image_mono hK₂).trans hOU₂)
  rw [e₁, e₂] at heq
  have hdom : ∀ {y : Fin 3 → E2} {r : ℝ}, Metric.ball y r ⊆ Ω →
      IsOpen (Φ ⁻¹' K ∩ Metric.ball y r) := fun {y r} hrΩ => by
    have h := hΦc.isOpen_inter_preimage hΩ hKo
    have e : Φ ⁻¹' K ∩ Metric.ball y r = (Ω ∩ Φ ⁻¹' K) ∩ Metric.ball y r := by
      ext p
      exact ⟨fun hp => ⟨⟨hrΩ hp.2, hp.1⟩, hp.2⟩, fun hp => ⟨hp.1.2, hp.2⟩⟩
    rw [e]
    exact h.inter Metric.isOpen_ball
  have hqK : q ∈ Φ ⁻¹' K := ⟨hq₁.2, hq₂.2⟩
  have p₁ := p1_setIntegral_pos hkc hk0 hki (hdom hrΩ₁) subset_rfl ⟨hqK, hq₁.1⟩ hkq
  have p₂ := p1_setIntegral_pos hkc hk0 hki (hdom hrΩ₂) subset_rfl ⟨hqK, hq₂.1⟩ hkq
  rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl
  · rfl
  · nlinarith
  · nlinarith
  · rfl

/-- **The sign of the local sheet formula is constant on a preconnected open `Ω`** (Definition
9.3.5, (9.21)): from the formula with a sign `σ(y₀) = ±1` at every `y₀ ∈ Ω`, the formula with
one sign `ε = ±1` at every point of `Ω`, when at every point of `Ω` some member of the family
has a continuous nonnegative integrable density positive there.  The points carried by a
formula of sign `σ` form an open set `S σ`; `Ω ⊆ S 1 ∪ S (−1)`, and `S 1`, `S (−1)` do not meet
in `Ω` (`p1_sign_eq`). -/
theorem p1_sign_const (Φ : (Fin 3 → E2) → A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))
    {Ω : Set (Fin 3 → E2)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hΦm : ∀ K, MeasurableSet[borel (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))] K →
      MeasurableSet (Φ ⁻¹' K))
    (hΦc : ContinuousOn Φ Ω)
    (hpos : ∀ q ∈ Ω, ∃ k, Continuous (ρ k) ∧ (∀ y, 0 ≤ ρ k y) ∧ Integrable (ρ k) ∧ 0 < ρ k q)
    (hpt : ∀ y₀ ∈ Ω, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ P1LocAt P w ρ σ Φ Ω y₀) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ y₀ ∈ Ω, P1LocAt P w ρ ε Φ Ω y₀ := by
  classical
  let S : ℝ → Set (Fin 3 → E2) := fun σ => {q | P1Carried P w ρ σ Φ Ω q}
  have hSo : ∀ σ, IsOpen (S σ) := fun σ => by
    refine isOpen_iff_forall_mem_open.2 fun q hq => ?_
    obtain ⟨y₀, r, hr0, hrΩ, O, hO, hOΦ, hC, hqd⟩ := hq
    have hd : IsOpen (Metric.ball y₀ r ∩ Φ ⁻¹' O) := by
      have h := hΦc.isOpen_inter_preimage hΩ hO
      have e : Metric.ball y₀ r ∩ Φ ⁻¹' O = Metric.ball y₀ r ∩ (Ω ∩ Φ ⁻¹' O) := by
        ext p
        exact ⟨fun hp => ⟨hp.1, hrΩ hp.1, hp.2⟩, fun hp => ⟨hp.1, hp.2.2⟩⟩
      rw [e]
      exact Metric.isOpen_ball.inter h
    exact ⟨_, fun q' hq' => ⟨y₀, r, hr0, hrΩ, O, hO, hOΦ, hC, hq'⟩, hd, hqd⟩
  have hdis : ∀ {σ₁ σ₂ : ℝ}, (σ₁ = 1 ∨ σ₁ = -1) → (σ₂ = 1 ∨ σ₂ = -1) → ∀ q ∈ Ω,
      q ∈ S σ₁ → q ∈ S σ₂ → σ₁ = σ₂ := by
    intro σ₁ σ₂ hσ₁ hσ₂ q hqΩ hq₁ hq₂
    obtain ⟨k, hkc, hk0, hki, hkq⟩ := hpos q hqΩ
    exact p1_sign_eq P w ρ Φ hΩ hΦm hΦc hσ₁ hσ₂ hq₁ hq₂ hkc hk0 hki hkq
  have hcov : Ω ⊆ S 1 ∪ S (-1) := fun q hq => by
    obtain ⟨σ, hσ, hl⟩ := hpt q hq
    have hmem : q ∈ S σ := p1Carried_of_locAt P w ρ hl
    rcases hσ with rfl | rfl
    · exact Or.inl hmem
    · exact Or.inr hmem
  have hside : Ω ⊆ S 1 ∨ Ω ⊆ S (-1) := by
    refine isPreconnected_iff_subset_of_disjoint.1 hΩc (S 1) (S (-1)) (hSo 1) (hSo (-1)) hcov
      (eq_empty_iff_forall_notMem.2 fun q hq => ?_)
    have := hdis (Or.inl rfl) (Or.inr rfl) q hq.1 hq.2.1 hq.2.2
    norm_num at this
  set ε : ℝ := if Ω ⊆ S 1 then 1 else -1 with hεdef
  have hεS : Ω ⊆ S ε := by
    rw [hεdef]
    split_ifs with h
    · exact h
    · exact hside.resolve_left h
  have hε : ε = 1 ∨ ε = -1 := by
    rw [hεdef]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨ε, hε, fun y₀ hy₀ => ?_⟩
  obtain ⟨σ, hσ, hl⟩ := hpt y₀ hy₀
  have hσε : σ = ε := hdis hσ hε y₀ hy₀ (p1Carried_of_locAt P w ρ hl) (hεS hy₀)
  rw [← hσε]
  exact hl

/-! ## 4. The integral -/

/-- **`∫_{(Θ, T̂)} w_k = ε ∫ ρ_k`** (Theorem 9.5.4 through `t4zi_integral_eq_of_param`): with the
local formula of sign `ε` at every point of `Ω`, `Φ` injective on `Ω`, `ρ_k` integrable,
supported in `Ω` and nonzero only where `G ∘ Φ ∈ K₀`, `w_k` vanishing on tuples tangent to
submanifolds over `G ∉ K₀` (`t4zi_loc_off`), and every point of `|supp Θ|` with `G ∈ K₀` of the
form `Φ(y)`, `y ∈ Ω`. -/
theorem p1_integral_eq (Φ : (Fin 3 → E2) → A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))
    {Ω : Set (Fin 3 → E2)}
    (hΦm : ∀ K, MeasurableSet[borel (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))] K →
      MeasurableSet (Φ ⁻¹' K))
    (hΦi : ∀ p ∈ Ω, ∀ q ∈ Ω, Φ p = Φ q → p = q) {ε : ℝ}
    (hloc : ∀ y₀ ∈ Ω, P1LocAt P w ρ ε Φ Ω y₀) (k : ι) (hki : Integrable (ρ k))
    (hkΩ : ∀ y ∉ Ω, ρ k y = 0)
    {Q : Type*} [TopologicalSpace Q] (G : A.X.OrbitSpace → Q) (hG : Continuous G)
    {K₀ : Set Q} (hK₀ : IsClosed K₀)
    (hw : ∀ N, A.X.PObj.IsSmoothSubmanifold N → ∀ y ∈ N, G (A.X.π y) ∉ K₀ →
      ∀ α : Fin (m + 1) → A.X.PObj.TangentSpace,
        (∀ i, α i ∈ A.X.PObj.submanifoldTangent N y) →
          (A.baseEP.epFormsInftyEval (m + 1)).ev (w k) α = 0)
    (hg : ∀ y, ρ k y ≠ 0 → G (Φ y).1 ∈ K₀)
    (hcov : ∀ s : A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)), G s.1 ∈ K₀ → ∃ y ∈ Ω, Φ y = s) :
    P.integral (w k) = ε * ∫ y, ρ k y := by
  rw [← integral_const_mul]
  refine t4zi_integral_eq_of_param P (w k) volume Φ hΦm _ (hki.const_mul ε) fun s => ?_
  by_cases hs : G s.1 ∈ K₀
  · obtain ⟨y₀, hy₀, rfl⟩ := hcov s hs
    obtain ⟨r, hr0, hrΩ, O, hO, hsO, hOΦ, x, C, hS, hCT, hOU, hl⟩ := hloc y₀ hy₀
    refine ⟨O, hO, hsO, x, C, hS, hCT, hOU, fun K hK hKO => ?_⟩
    have hKm := hΦm K hK
    have hA'K : Φ '' (Φ ⁻¹' K ∩ Metric.ball y₀ r) = K := by
      refine Subset.antisymm (fun _ ⟨q, hq, hq'⟩ => hq' ▸ hq.1) fun t ht => ?_
      obtain ⟨q, hq, rfl⟩ := hOΦ (hKO ht)
      exact ⟨q, ⟨ht, hq⟩, rfl⟩
    have e := hl k _ inter_subset_right (hKm.inter Metric.isOpen_ball.measurableSet)
      (hA'K.symm ▸ hKO)
    rw [hA'K] at e
    rw [e, ← integral_const_mul]
    symm
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hKm inter_subset_left ?_
    rintro p ⟨hpK, hpB⟩
    by_contra hne
    have hρ : ρ k p ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    have hpΩ : p ∈ Ω := by
      by_contra hpΩ
      exact hρ (hkΩ p hpΩ)
    obtain ⟨q, hq, hqp⟩ := hOΦ (hKO hpK)
    exact hpB ⟨hpK, (hΦi q (hrΩ hq) p hpΩ hqp) ▸ hq⟩
  · exact t4zi_loc_off P (w k) G hG hK₀ hw volume Φ _
      (fun p hp => hg p fun h0 => hp (by rw [h0, mul_zero])) s hs

end Sign

end GWMemoir
