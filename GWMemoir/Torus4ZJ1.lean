import GWMemoir.Torus4ZI3

/-!
# The sign of the local sheet formula on `Z_{0,4}(T^{2n})` is constant: the generic part

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z = Z_{0,4}(T^{2n})`; read through the 2021 book, Definition 9.3.5 (p. 426), (9.21) (p. 441) and
Theorem 9.5.4 (p. 438).  The statements are for an oriented regular perturbation `P` of any strong
ep-bundle model `A`, a form `w` and a parametrization `Φ : E × ℂ → |supp Θ|`.

The local sheet formula `T4ziSmLoc ε` asks for one sign `ε` at all points `Φ(e₀, κ₀)`,
`κ₀ ∈ B̄(−1, ½)`.  Here it is derived from the same formula with a sign `σ(e₀, κ₀) = ±1` that may
depend on the point.

* `t4zj_localMeasure_eq` (generic): two oriented tame structures describing `T` with sheets in the
  integration class have the same local measure on the Borel sets inside both `|U|`
  (`branchedMeasure_apply`, Theorem 9.5.4).
* `T4zjLocAt σ e₀ κ₀`: the local sheet formula at `Φ(e₀, κ₀)` with sign `σ`;
  `T4ziSmLoc ε` is `T4zjLocAt ε` at every point (`t4zj_smLoc_iff`).
* `T4zjSmLocPt`: at every point, `T4zjLocAt σ` for some `σ = ±1`.
* `t4zj_sign_eq`: two such local formulas whose domains meet at a point with `b(κ) ≠ 0` have
  the same sign (both give the branched measure of `O₁ ∩ O₂`, and `∫ b > 0` there).
* **`t4zj_smLoc_of_pt`**: `T4zjSmLocPt` gives `T4ziSmLoc ε` for one `ε = ±1`, when `Φ` is
  continuous on `E × B(−1, 1)`.  The set `E × B(−1, ½)` where `b ≠ 0` is connected, and the
  sign is locally constant on it; near the other points `b = 0`, and every sign gives `0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.SBLocalization Polyfold.EpGroupoid

universe u

/-! ## 1. Local measures of two structures agree -/

namespace EpLocal

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {n : ℕ} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] {Θ : Obj → ℚ}
  {T : Obj → X.PObj.OrTangent →₀ ℚ}

/-- **Two oriented tame structures describing `T` have the same local measure** (Theorem 9.5.4,
2021 p. 438): both are the branched measure `μ_ω^Θ̂` on the Borel sets inside `|U|`. -/
theorem t4zj_localMeasure_eq (F : X.FormEval n Ω) (hn : 0 < n)
    (hΘ : X.IsBranchedEpSubgroupoid Θ) (hcpt : X.IsCompactBranched Θ) (hT : X.IsOrientation Θ T)
    (hloc : ∀ x ∈ supp Θ, ∃ C : X.OrientedTameStructure n Θ x, C.Represents T) (w : Ω)
    {x₁ x₂ : Obj} (C₁ : X.OrientedTameStructure n Θ x₁) (C₂ : X.OrientedTameStructure n Θ x₂)
    (hS₁ : ∀ i, C₁.M i ∈ F.sheets) (hS₂ : ∀ i, C₂.M i ∈ F.sheets) (hT₁ : C₁.Represents T)
    (hT₂ : C₂.Represents T) {K : Set (X.orbitSupp Θ)} (hK : MeasurableSet[borel (X.orbitSupp Θ)] K)
    (hK₁ : Subtype.val '' K ⊆ X.π '' C₁.U) (hK₂ : Subtype.val '' K ⊆ X.π '' C₂.U) :
    C₁.localMeasure (F.sheetIntegration hn) w (Subtype.val '' K) =
      C₂.localMeasure (F.sheetIntegration hn) w (Subtype.val '' K) :=
  (branchedMeasure_apply (F.sheetIntegration hn) hΘ hcpt hT
      (FormEval.hcov_of_tameOpen (FormEval.tameOpen X) hloc) w C₁ hS₁ hT₁
      (borel_le_borelNullSigma _ K hK) hK₁).symm.trans
    (branchedMeasure_apply (F.sheetIntegration hn) hΘ hcpt hT
      (FormEval.hcov_of_tameOpen (FormEval.tameOpen X) hloc) w C₂ hS₂ hT₂
      (borel_le_borelNullSigma _ K hK) hK₂)

end EpLocal

/-! ## 2. The bump `b` on `E × ℂ` -/

section Bump

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

lemma t4zj_bump_nonneg (κ : ℂ) : 0 ≤ t4γBump κ := by
  unfold t4γBump; exact t4γBumpF.nonneg_normed κ

lemma continuous_t4zj_bump : Continuous fun p : E × ℂ => t4γBump p.2 := by
  have h : Continuous t4γBump := by unfold t4γBump; exact t4γBumpF.continuous_normed
  exact h.comp continuous_snd

/-- `∫_{A'} b(κ) > 0` when `A'` contains an open set meeting `{b ≠ 0}`, `A'` bounded. -/
theorem t4zj_setIntegral_pos {m₀ : ℕ}
    (hm₀ : m₀ + 1 = Module.finrank ℝ E) {A' W : Set (E × ℂ)}
    {p₀ : E × ℂ} {r : ℝ} (hAr : A' ⊆ Metric.ball p₀ r) (hW : IsOpen W) (hWA : W ⊆ A')
    {q : E × ℂ} (hqW : q ∈ W) (hq : t4γBump q.2 ≠ 0) :
    0 < ∫ p in A', t4γBump p.2 ∂((torusBasis hm₀).addHaar.prod volume) := by
  have hint : IntegrableOn (fun p : E × ℂ => t4γBump p.2) A'
      ((torusBasis hm₀).addHaar.prod volume) :=
    ((continuous_t4zj_bump.continuousOn).integrableOn_compact
      (isCompact_closedBall p₀ r)).mono_set (hAr.trans Metric.ball_subset_closedBall)
  have hnn : 0 ≤ᵐ[((torusBasis hm₀).addHaar.prod volume).restrict A']
      fun p : E × ℂ => t4γBump p.2 :=
    Eventually.of_forall fun p => t4zj_bump_nonneg p.2
  refine (setIntegral_pos_iff_support_of_nonneg_ae hnn hint).2 ?_
  have hWo : IsOpen ((support fun p : E × ℂ => t4γBump p.2) ∩ W) :=
    (isOpen_ne_fun continuous_t4zj_bump continuous_const).inter hW
  refine lt_of_lt_of_le (hWo.measure_pos ((torusBasis hm₀).addHaar.prod volume) ⟨q, hq, hqW⟩)
    (measure_mono ?_)
  exact inter_subset_inter_right _ hWA

end Bump

/-! ## 3. The sign of the local sheet formula -/

section Generic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

variable {A : SEP.{u}} {f : A.Obj → A.W} {m : ℕ} (P : OrientedRegularPerturbation A f m)
  (w : A.baseEP.epFormsInfty (m + 1))

/-- **The local sheet formula at `Φ(e₀, κ₀)` with sign `σ`** (Definition 9.3.5, (9.21)): the
clause of `T4ziSmLoc` at one point. -/
def T4zjLocAt {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E) (σ : ℝ)
    (Φ : E × ℂ → A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ))) (e₀ : E) (κ₀ : ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
    ∃ O : Set (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ))), IsOpen O ∧ Φ (e₀, κ₀) ∈ O ∧
      O ⊆ Φ '' Metric.ball (e₀, κ₀) r ∧
      ∃ x, ∃ C : A.X.OrientedTameStructure (m + 1) (fun z => (P.Λ (f z) : ℚ)) x,
        (∀ i, C.M i ∈ (A.baseEP.epFormsInftyEval (m + 1)).sheets) ∧ C.Represents P.T ∧
        Subtype.val '' O ⊆ A.X.π '' C.U ∧
        ∀ A' ⊆ Metric.ball (e₀, κ₀) r, MeasurableSet A' → Φ '' A' ⊆ O →
          C.localMeasure ((A.baseEP.epFormsInftyEval (m + 1)).sheetIntegration
            (Nat.succ_pos m)) w (Subtype.val '' (Φ '' A')) =
            σ * ∫ p in A', t4γBump p.2 ∂((torusBasis hm₀).addHaar.prod volume)

theorem t4zj_smLoc_iff {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E) (ε : ℝ)
    (Φ : E × ℂ → A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ))) :
    T4ziSmLoc P w hm₀ ε Φ ↔
      ∀ e₀ κ₀, κ₀ ∈ Metric.closedBall (-1 : ℂ) (1 / 2) → T4zjLocAt P w hm₀ ε Φ e₀ κ₀ :=
  Iff.rfl

/-- **The local sheet formula with a sign at every point** (Definition 9.3.5, (9.21)): at every
`Φ(e₀, κ₀)`, `κ₀ ∈ B̄(−1, ½)`, the formula of `T4ziSmLoc` holds with some sign `σ = ±1`. -/
def T4zjSmLocPt {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (Φ : E × ℂ → A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ))) : Prop :=
  ∀ e₀ κ₀, κ₀ ∈ Metric.closedBall (-1 : ℂ) (1 / 2) →
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ T4zjLocAt P w hm₀ σ Φ e₀ κ₀

/-- A ball of radius `r ≤ ½` about a point of `E × B̄(−1, ½)` lies in `E × B(−1, 1)`. -/
lemma t4zj_ball_subset {e₀ : E} {κ₀ : ℂ} (hκ₀ : κ₀ ∈ Metric.closedBall (-1 : ℂ) (1 / 2)) {r : ℝ}
    (hr : r ≤ 1 / 2) : Metric.ball (e₀, κ₀) r ⊆ univ ×ˢ Metric.ball (-1 : ℂ) 1 := by
  intro q hq
  refine ⟨mem_univ _, ?_⟩
  have h1 : dist q.2 κ₀ < r :=
    lt_of_le_of_lt (le_max_right _ _) (by rw [Metric.mem_ball, Prod.dist_eq] at hq; exact hq)
  rw [Metric.mem_closedBall] at hκ₀
  rw [Metric.mem_ball]
  linarith [dist_triangle q.2 κ₀ (-1)]

/-- The domain `Φ⁻¹(O) ∩ B((e₀, κ₀), r)` of a local formula is open. -/
lemma t4zj_isOpen_dom
    {Φ : E × ℂ → A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ))}
    (hΦc : ContinuousOn Φ (univ ×ˢ Metric.ball (-1 : ℂ) 1)) {e₀ : E} {κ₀ : ℂ}
    (hκ₀ : κ₀ ∈ Metric.closedBall (-1 : ℂ) (1 / 2)) {r : ℝ} (hr : r ≤ 1 / 2)
    {O : Set (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))} (hO : IsOpen O) :
    IsOpen (Metric.ball (e₀, κ₀) r ∩ Φ ⁻¹' O) := by
  have h := hΦc.isOpen_inter_preimage (isOpen_univ.prod Metric.isOpen_ball) hO
  have : Metric.ball (e₀, κ₀) r ∩ Φ ⁻¹' O =
      Metric.ball (e₀, κ₀) r ∩ ((univ ×ˢ Metric.ball (-1 : ℂ) 1) ∩ Φ ⁻¹' O) := by
    rw [← inter_assoc, inter_eq_left.2 (t4zj_ball_subset hκ₀ hr)]
  rw [this]
  exact Metric.isOpen_ball.inter h

variable {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)

/-- **Two local formulas meeting at a point with `b ≠ 0` have the same sign**: both give the
branched measure of `K = O₁ ∩ O₂` (`t4zj_localMeasure_eq`), as `σᵢ ∫_{Φ⁻¹K ∩ Bᵢ} b`, and these
integrals are positive. -/
theorem t4zj_sign_eq
    (Φ : E × ℂ → A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))
    (hΦm : ∀ K, MeasurableSet[borel (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))] K →
      MeasurableSet (Φ ⁻¹' K))
    (hΦc : ContinuousOn Φ (univ ×ˢ Metric.ball (-1 : ℂ) 1))
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1)
    {e₁ e₂ : E} {κ₁ κ₂ : ℂ} (hκ₁ : κ₁ ∈ Metric.closedBall (-1 : ℂ) (1 / 2))
    (hκ₂ : κ₂ ∈ Metric.closedBall (-1 : ℂ) (1 / 2))
    {r₁ r₂ : ℝ} (hr₁ : r₁ ≤ 1 / 2) (hr₂ : r₂ ≤ 1 / 2)
    {O₁ O₂ : Set (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (hOΦ₁ : O₁ ⊆ Φ '' Metric.ball (e₁, κ₁) r₁) (hOΦ₂ : O₂ ⊆ Φ '' Metric.ball (e₂, κ₂) r₂)
    {x₁ x₂ : A.Obj} (C₁ : A.X.OrientedTameStructure (m + 1) (fun z => (P.Λ (f z) : ℚ)) x₁)
    (C₂ : A.X.OrientedTameStructure (m + 1) (fun z => (P.Λ (f z) : ℚ)) x₂)
    (hS₁ : ∀ i, C₁.M i ∈ (A.baseEP.epFormsInftyEval (m + 1)).sheets)
    (hS₂ : ∀ i, C₂.M i ∈ (A.baseEP.epFormsInftyEval (m + 1)).sheets)
    (hT₁ : C₁.Represents P.T) (hT₂ : C₂.Represents P.T)
    (hOU₁ : Subtype.val '' O₁ ⊆ A.X.π '' C₁.U) (hOU₂ : Subtype.val '' O₂ ⊆ A.X.π '' C₂.U)
    (hl₁ : ∀ A' ⊆ Metric.ball (e₁, κ₁) r₁, MeasurableSet A' → Φ '' A' ⊆ O₁ →
      C₁.localMeasure ((A.baseEP.epFormsInftyEval (m + 1)).sheetIntegration
        (Nat.succ_pos m)) w (Subtype.val '' (Φ '' A')) =
        σ₁ * ∫ p in A', t4γBump p.2 ∂((torusBasis hm₀).addHaar.prod volume))
    (hl₂ : ∀ A' ⊆ Metric.ball (e₂, κ₂) r₂, MeasurableSet A' → Φ '' A' ⊆ O₂ →
      C₂.localMeasure ((A.baseEP.epFormsInftyEval (m + 1)).sheetIntegration
        (Nat.succ_pos m)) w (Subtype.val '' (Φ '' A')) =
        σ₂ * ∫ p in A', t4γBump p.2 ∂((torusBasis hm₀).addHaar.prod volume))
    {q : E × ℂ} (hq₁ : q ∈ Metric.ball (e₁, κ₁) r₁) (hq₂ : q ∈ Metric.ball (e₂, κ₂) r₂)
    (hqO₁ : Φ q ∈ O₁) (hqO₂ : Φ q ∈ O₂) (hqb : t4γBump q.2 ≠ 0) : σ₁ = σ₂ := by
  set K := O₁ ∩ O₂ with hKdef
  have hKo : IsOpen K := hO₁.inter hO₂
  have hKb : MeasurableSet[borel (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))] K :=
    MeasurableSpace.measurableSet_generateFrom hKo
  have hKm := hΦm K hKb
  -- the two pieces `A'ᵢ = Φ⁻¹K ∩ Bᵢ`
  have himg : ∀ {e κ r} {O : Set (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))},
      K ⊆ O → O ⊆ Φ '' Metric.ball (e, κ) r →
      Φ '' (Φ ⁻¹' K ∩ Metric.ball (e, κ) r) = K := fun hKO hOΦ => by
    refine Subset.antisymm (fun _ ⟨p, hp, hp'⟩ => hp' ▸ hp.1) fun k hk => ?_
    obtain ⟨p, hp, rfl⟩ := hOΦ (hKO hk)
    exact ⟨p, ⟨hk, hp⟩, rfl⟩
  have hK₁ : K ⊆ O₁ := inter_subset_left
  have hK₂ : K ⊆ O₂ := inter_subset_right
  have h₁ := hl₁ _ inter_subset_right (hKm.inter Metric.isOpen_ball.measurableSet)
    ((himg hK₁ hOΦ₁).symm ▸ hK₁)
  have h₂ := hl₂ _ inter_subset_right (hKm.inter Metric.isOpen_ball.measurableSet)
    ((himg hK₂ hOΦ₂).symm ▸ hK₂)
  rw [himg hK₁ hOΦ₁] at h₁
  rw [himg hK₂ hOΦ₂] at h₂
  have heq := EpLocal.t4zj_localMeasure_eq (A.baseEP.epFormsInftyEval (m + 1)) (Nat.succ_pos m)
    P.isBranched P.isCompact P.isOrientation P.loc w C₁ C₂ hS₁ hS₂ hT₁ hT₂ hKb
    ((image_mono hK₁).trans hOU₁) ((image_mono hK₂).trans hOU₂)
  rw [h₁, h₂] at heq
  -- both integrals are positive
  have hpos : ∀ {e κ r} {O : Set (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))},
      κ ∈ Metric.closedBall (-1 : ℂ) (1 / 2) → r ≤ 1 / 2 → q ∈ Metric.ball (e, κ) r →
      0 < ∫ p in Φ ⁻¹' K ∩ Metric.ball (e, κ) r, t4γBump p.2
        ∂((torusBasis hm₀).addHaar.prod volume) := fun hκ hr hq => by
    refine t4zj_setIntegral_pos hm₀ inter_subset_right (t4zj_isOpen_dom P hΦc hκ hr hKo) ?_
      ⟨hq, ⟨hqO₁, hqO₂⟩⟩ hqb
    exact fun p hp => ⟨hp.2, hp.1⟩
  have p₁ := hpos (O := O₁) hκ₁ hr₁ hq₁
  have p₂ := hpos (O := O₂) hκ₂ hr₂ hq₂
  rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl
  · rfl
  · nlinarith
  · nlinarith
  · rfl

/-- **The sign of the local sheet formula is constant** (Definition 9.3.5, (9.21)): from the
formula with a sign `σ(e₀, κ₀) = ±1` at every point, the formula with one sign `ε = ±1`.  The
points `q` with `b(q) ≠ 0` form the connected set `E × B(−1, ½)`; the points carried by a formula
of sign `σ` form an open set `S σ` (`t4zj_isOpen_dom`), `S 1` and `S (−1)` are disjoint
(`t4zj_sign_eq`), so one of them is everything.  A formula of the other sign sees only `b = 0`. -/
theorem t4zj_smLoc_of_pt
    (Φ : E × ℂ → A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))
    (hΦm : ∀ K, MeasurableSet[borel (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ)))] K →
      MeasurableSet (Φ ⁻¹' K))
    (hΦc : ContinuousOn Φ (univ ×ˢ Metric.ball (-1 : ℂ) 1))
    (hpt : T4zjSmLocPt P w hm₀ Φ) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ T4ziSmLoc P w hm₀ ε Φ := by
  -- the points carried by a local formula of sign `σ`
  let S : ℝ → Set (E × ℂ) := fun σ => {q | ∃ e₀ κ₀, κ₀ ∈ Metric.closedBall (-1 : ℂ) (1 / 2) ∧
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
    ∃ O : Set (A.X.orbitSupp (fun z => (P.Λ (f z) : ℚ))), IsOpen O ∧ Φ (e₀, κ₀) ∈ O ∧
      O ⊆ Φ '' Metric.ball (e₀, κ₀) r ∧
      (∃ x, ∃ C : A.X.OrientedTameStructure (m + 1) (fun z => (P.Λ (f z) : ℚ)) x,
        (∀ i, C.M i ∈ (A.baseEP.epFormsInftyEval (m + 1)).sheets) ∧ C.Represents P.T ∧
        Subtype.val '' O ⊆ A.X.π '' C.U ∧
        ∀ A' ⊆ Metric.ball (e₀, κ₀) r, MeasurableSet A' → Φ '' A' ⊆ O →
          C.localMeasure ((A.baseEP.epFormsInftyEval (m + 1)).sheetIntegration
            (Nat.succ_pos m)) w (Subtype.val '' (Φ '' A')) =
            σ * ∫ p in A', t4γBump p.2 ∂((torusBasis hm₀).addHaar.prod volume)) ∧
      q ∈ Metric.ball (e₀, κ₀) r ∩ Φ ⁻¹' O}
  let Pos : Set (E × ℂ) := {q | t4γBump q.2 ≠ 0}
  have hPos : Pos = univ ×ˢ Metric.ball (-1 : ℂ) (1 / 2) := by
    ext q
    change q.2 ∈ support t4γBump ↔ _
    rw [t4γBump_support]
    simp
  have hPosc : IsPreconnected Pos := by
    rw [hPos]
    exact isPreconnected_univ.prod (convex_ball _ _).isPreconnected
  have hSo : ∀ σ, IsOpen (S σ) := fun σ => by
    refine isOpen_iff_forall_mem_open.2 fun q hq => ?_
    obtain ⟨e₀, κ₀, hκ₀, r, hr0, hr, O, hO, hsO, hOΦ, hC, hqd⟩ := hq
    exact ⟨_, fun q' hq' => ⟨e₀, κ₀, hκ₀, r, hr0, hr, O, hO, hsO, hOΦ, hC, hq'⟩,
      t4zj_isOpen_dom P hΦc hκ₀ hr hO, hqd⟩
  -- two formulas of signs `σ₁ ≠ σ₂` do not meet over `b ≠ 0`
  have hdis : ∀ {σ₁ σ₂ : ℝ}, (σ₁ = 1 ∨ σ₁ = -1) → (σ₂ = 1 ∨ σ₂ = -1) → ∀ q ∈ S σ₁,
      q ∈ S σ₂ → q ∈ Pos → σ₁ = σ₂ := by
    intro σ₁ σ₂ hσ₁ hσ₂ q hq₁ hq₂ hqb
    obtain ⟨e₁, κ₁, hκ₁, r₁, -, hr₁, O₁, hO₁, -, hOΦ₁, ⟨x₁, C₁, hS₁, hT₁, hOU₁, hl₁⟩, hqd₁⟩ := hq₁
    obtain ⟨e₂, κ₂, hκ₂, r₂, -, hr₂, O₂, hO₂, -, hOΦ₂, ⟨x₂, C₂, hS₂, hT₂, hOU₂, hl₂⟩, hqd₂⟩ := hq₂
    exact t4zj_sign_eq P w hm₀ Φ hΦm hΦc hσ₁ hσ₂ hκ₁ hκ₂ hr₁ hr₂ hO₁ hO₂ hOΦ₁ hOΦ₂ C₁ C₂
      hS₁ hS₂ hT₁ hT₂ hOU₁ hOU₂ hl₁ hl₂ hqd₁.1 hqd₂.1 hqd₁.2 hqd₂.2 hqb
  -- the points with `b ≠ 0` are covered
  have hcov : Pos ⊆ S 1 ∪ S (-1) := fun q hq => by
    have hqκ : q.2 ∈ Metric.closedBall (-1 : ℂ) (1 / 2) := t4zi_mem_ball_of_bump hq
    obtain ⟨σ, hσ, r, hr0, hr, O, hO, hsO, hOΦ, hC⟩ := hpt q.1 q.2 hqκ
    have hmem : q ∈ S σ := ⟨q.1, q.2, hqκ, r, hr0, hr, O, hO, hsO, hOΦ, hC,
      Metric.mem_ball_self hr0, hsO⟩
    rcases hσ with rfl | rfl
    · exact Or.inl hmem
    · exact Or.inr hmem
  have hdis' : Disjoint (S 1 ∩ Pos) (S (-1) ∩ Pos) := by
    refine disjoint_left.2 fun q hq hq' => ?_
    have := hdis (Or.inl rfl) (Or.inr rfl) q hq.1 hq'.1 hq.2
    norm_num at this
  have hside : Pos ⊆ S 1 ∨ Pos ⊆ S (-1) := by
    have hpre := isPreconnected_iff_subset_of_disjoint.1 hPosc (S 1) (S (-1)) (hSo 1)
      (hSo (-1)) hcov
    refine hpre (eq_empty_iff_forall_notMem.2 fun q hq => ?_)
    exact disjoint_left.1 hdis' ⟨hq.2.1, hq.1⟩ ⟨hq.2.2, hq.1⟩
  classical
  refine ⟨if Pos ⊆ S 1 then 1 else -1, ?_, fun e₀ κ₀ hκ₀ => ?_⟩
  · split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  set ε : ℝ := if Pos ⊆ S 1 then 1 else -1 with hεdef
  have hεS : Pos ⊆ S ε := by
    rw [hεdef]
    split_ifs with h
    · exact h
    · exact hside.resolve_left h
  have hε : ε = 1 ∨ ε = -1 := by
    rw [hεdef]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨σ, hσ, r, hr0, hr, O, hO, hsO, hOΦ, x, C, hS, hCT, hOU, hl⟩ := hpt e₀ κ₀ hκ₀
  refine ⟨r, hr0, hr, O, hO, hsO, hOΦ, x, C, hS, hCT, hOU, fun A' hA'B hA' hA'O => ?_⟩
  rw [hl A' hA'B hA' hA'O]
  by_cases hσε : σ = ε
  · rw [hσε]
  -- a formula of the other sign sees only `b = 0`
  have h0 : ∫ p in A', t4γBump p.2 ∂((torusBasis hm₀).addHaar.prod volume) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun q hq => ?_
    by_contra hqb
    have hqS : q ∈ S σ := ⟨e₀, κ₀, hκ₀, r, hr0, hr, O, hO, hsO, hOΦ,
      ⟨x, C, hS, hCT, hOU, hl⟩, hA'B hq, hA'O ⟨q, hq, rfl⟩⟩
    exact hσε (hdis hσ hε q hqS (hεS hqb) hqb)
  rw [h0, mul_zero, mul_zero]

end Generic

end GWMemoir
