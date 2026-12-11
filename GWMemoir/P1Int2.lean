import GWMemoir.P1Int1

/-!
# `∫ ev^*τ = ε · mass` on a strong polyfold bundle structure, from the smooth chart

HWZ, *Applications of Polyfold Theory I* (Mem. AMS 248, no. 1179), Theorem 1.12 (p. 9), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`, `ev = (ev₁, ev₂, ev₃)` and `τ = pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃`; read through
the 2021 book, Definition 9.3.5 (p. 426), (9.21) (p. 441), Theorem 9.5.4 (p. 438) and
Theorem 16.2.6 (p. 721).

The family of forms is `ev^*τ_{D'}`, `D'` running over all `P1DiscData`, with the densities
`ρ_{D'}(y) = β'₁(y₁) β'₂(y₂) β'₃(y₃)` in the coordinates `y = χ̂³` of `(S²)³`.

* `p1Rho`, `continuous_p1Rho`, `integrable_p1Rho`, `integral_p1Rho` (`= mass`).
* `p1Omega D = Πᵢ B(cᵢ, r + η)` with `η > 0` (`p1Eta`), pairwise disjoint balls: open,
  preconnected (`isPreconnected_p1Omega`), its points have distinct coordinates
  (`p1Omega_injective`), and `ρ_D` vanishes off it.
* `p1PosData q`: for `q` with distinct coordinates, disc data with nonnegative bumps centred at
  the `qᵢ`; `ρ_{p1PosData q}(q) > 0` (`p1Rho_posData_pos`).
* `p1W`: the family `ev^*τ_{D'}` read on a structure `S` on which `ev = [(f, [Φ])]` is given;
  **`p1_ev_frame`**: on tuples tangent to a submanifold whose images under `Tf` read the frame
  `(Dχ̂³)⁻¹ B` in the charts of `(S²)³`, `ev^*τ_{D'}` takes the value `ρ_{D'}` at the
  `χ̂³`-coordinates of `f`; `p1_ev_eq_zero`: it vanishes where `τ_{D'}` does.
* `P1SmChartAt`: the reading of the smooth chart at `obj y₀` in the model: graph charts of the
  sheet `Z ∩ U` with the coordinates `p1Coord` whose frames are sent by `T(ev)` to `(Dχ̂³)⁻¹ B`.
* **`p1_locAt_rep`**: the local sheet formula `P1LocAt` with a sign at `Φ(y₀)` from
  `P1SmChartAt` (`p1_locAt`, `p1_ev_frame`, `measurePreserving_p1Coord`).
* **`p1_integral_rep`**: `∫_{(Λ₀ ∘ f, T̂)} ev^*τ_D = ε · mass D` for one sign `ε = ±1`, from the
  local formula with a sign at the points of `p1Omega D` (`p1_sign_const`, `p1_integral_eq`), the
  injectivity and continuity of `Φ` there, `ev ∘ Φ = χ̂⁻¹ ∘ y`, and the covering of the points of
  `|supp Θ|` with `ev ∈ D̄₁ × D̄₂ × D̄₃` by `Φ(p1Omega D)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open Polyfold.EpGroupoid

/-! ## 1. The densities -/

/-- **The density of `τ_D` in the coordinates `χ̂³`**: `ρ_D(y) = β₁(y₁) β₂(y₂) β₃(y₃)`. -/
def p1Rho (D : P1DiscData) (y : Fin 3 → E2) : ℝ := ∏ i, D.β i (y i)

lemma continuous_p1Rho (D : P1DiscData) : Continuous (p1Rho D) :=
  continuous_finsetProd _ fun i _ => (D.β_contDiff i).continuous.comp (continuous_apply i)

lemma p1Rho_eq_zero (D : P1DiscData) {y : Fin 3 → E2}
    (hy : y ∉ univ.pi fun i => Metric.closedBall (D.c i) D.r) : p1Rho D y = 0 := by
  simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hy
  obtain ⟨i, hi⟩ := hy
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  by_contra h
  exact hi (D.β_support i h)

lemma p1Rho_ne_zero (D : P1DiscData) {y : Fin 3 → E2} (hy : p1Rho D y ≠ 0) (i : Fin 3) :
    y i ∈ Metric.closedBall (D.c i) D.r := by
  by_contra h
  exact hy (p1Rho_eq_zero D fun h' => h (h' i (mem_univ i)))

lemma integrable_p1Rho (D : P1DiscData) : Integrable (p1Rho D) := by
  refine (continuous_p1Rho D).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_univ_pi fun i => isCompact_closedBall (D.c i) D.r)
    fun y hy => p1Rho_eq_zero D hy

lemma integral_p1Rho (D : P1DiscData) : ∫ y, p1Rho D y = D.mass := rfl

/-! ## 2. The domain `Ω = Πᵢ B(cᵢ, r + η)` -/

/-- The least distance of the three points of a triple. -/
def p1MinDist (q : Fin 3 → E2) : ℝ :=
  min (dist (q 0) (q 1)) (min (dist (q 0) (q 2)) (dist (q 1) (q 2)))

lemma p1MinDist_le (q : Fin 3 → E2) {i j : Fin 3} (hij : i ≠ j) :
    p1MinDist q ≤ dist (q i) (q j) := by
  have h01 : p1MinDist q ≤ dist (q 0) (q 1) := min_le_left _ _
  have h02 : p1MinDist q ≤ dist (q 0) (q 2) := (min_le_right _ _).trans (min_le_left _ _)
  have h12 : p1MinDist q ≤ dist (q 1) (q 2) := (min_le_right _ _).trans (min_le_right _ _)
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact h01 | exact h02 | exact h12
    | (rw [dist_comm]; exact h01) | (rw [dist_comm]; exact h02) | (rw [dist_comm]; exact h12)

lemma p1MinDist_pos {q : Fin 3 → E2} (hq : Injective q) : 0 < p1MinDist q := by
  have h : ∀ i j : Fin 3, i ≠ j → 0 < dist (q i) (q j) := fun i j hij =>
    dist_pos.2 fun h => hij (hq h)
  unfold p1MinDist
  exact lt_min (h 0 1 (by decide)) (lt_min (h 0 2 (by decide)) (h 1 2 (by decide)))

lemma p1_two_r_lt (D : P1DiscData) : 2 * D.r < p1MinDist D.c := by
  have h : ∀ i j : Fin 3, i ≠ j → 2 * D.r < dist (D.c i) (D.c j) := fun i j hij => by
    have := D.sep hij; linarith
  unfold p1MinDist
  exact lt_min (h 0 1 (by decide)) (lt_min (h 0 2 (by decide)) (h 1 2 (by decide)))

/-- The margin `η = (d − 2r)/4 > 0`, `d` the least distance of the centres. -/
def p1Eta (D : P1DiscData) : ℝ := (p1MinDist D.c - 2 * D.r) / 4

lemma p1Eta_pos (D : P1DiscData) : 0 < p1Eta D := by
  unfold p1Eta; linarith [p1_two_r_lt D]

/-- **`Ω = Πᵢ B(cᵢ, r + η)`**, the product of pairwise disjoint balls about the centres. -/
def p1Omega (D : P1DiscData) : Set (Fin 3 → E2) :=
  univ.pi fun i => Metric.ball (D.c i) (D.r + p1Eta D)

lemma isOpen_p1Omega (D : P1DiscData) : IsOpen (p1Omega D) :=
  isOpen_set_pi finite_univ fun _ _ => Metric.isOpen_ball

lemma isPreconnected_p1Omega (D : P1DiscData) : IsPreconnected (p1Omega D) :=
  (convex_pi fun i _ => convex_ball (D.c i) (D.r + p1Eta D)).isPreconnected

/-- **The coordinates of a point of `Ω` are distinct.** -/
lemma p1Omega_injective (D : P1DiscData) {y : Fin 3 → E2} (hy : y ∈ p1Omega D) :
    Injective y := by
  intro i j hij
  by_contra hne
  have h1 : dist (D.c i) (D.c j) < 2 * (D.r + p1Eta D) := by
    have hi : dist (D.c i) (y i) < D.r + p1Eta D := by
      rw [dist_comm]; exact hy i (mem_univ i)
    have hj : dist (y j) (D.c j) < D.r + p1Eta D := hy j (mem_univ j)
    have := dist_triangle (D.c i) (y i) (D.c j)
    rw [hij] at this hi
    linarith
  have h2 := p1MinDist_le D.c hne
  have h3 := p1_two_r_lt D
  unfold p1Eta at h1
  linarith

lemma pi_closedBall_subset_p1Omega (D : P1DiscData) :
    (univ.pi fun i => Metric.closedBall (D.c i) D.r) ⊆ p1Omega D := fun y hy i _ =>
  Metric.closedBall_subset_ball (by linarith [p1Eta_pos D]) (hy i (mem_univ i))

lemma p1Rho_eq_zero_of_not_mem (D : P1DiscData) {y : Fin 3 → E2} (hy : y ∉ p1Omega D) :
    p1Rho D y = 0 :=
  p1Rho_eq_zero D fun h => hy (pi_closedBall_subset_p1Omega D h)

/-! ## 3. Disc data with nonnegative bumps at a triple -/

/-- The radius `d/4` of the bumps at a triple `q` with least distance `d`. -/
def p1PosR (q : Fin 3 → E2) : ℝ := p1MinDist q / 4

/-- The bump at `qᵢ`, of outer radius `d/4`. -/
def p1PosBump {q : Fin 3 → E2} (hq : Injective q) (i : Fin 3) : ContDiffBump (q i) :=
  ⟨p1PosR q / 2, p1PosR q, by unfold p1PosR; linarith [p1MinDist_pos hq],
    by unfold p1PosR; linarith [p1MinDist_pos hq]⟩

/-- **Disc data with nonnegative bumps centred at a triple `q` of distinct points.** -/
def p1PosData {q : Fin 3 → E2} (hq : Injective q) : P1DiscData where
  c := q
  r := p1PosR q
  r_pos := by unfold p1PosR; linarith [p1MinDist_pos hq]
  sep := fun i j hij => by
    have := p1MinDist_le q hij
    have := p1MinDist_pos hq
    unfold p1PosR; linarith
  β := fun i => (p1PosBump hq i).normed volume
  β_contDiff := fun i => (p1PosBump hq i).contDiff_normed
  β_support := fun i => by
    rw [(p1PosBump hq i).support_normed_eq]
    exact Metric.ball_subset_closedBall
  β_integral := fun i => (p1PosBump hq i).integral_normed

lemma p1Rho_posData_nonneg {q : Fin 3 → E2} (hq : Injective q) (y : Fin 3 → E2) :
    0 ≤ p1Rho (p1PosData hq) y :=
  Finset.prod_nonneg fun i _ => (p1PosBump hq i).nonneg_normed _

lemma p1Rho_posData_pos {q : Fin 3 → E2} (hq : Injective q) : 0 < p1Rho (p1PosData hq) q :=
  Finset.prod_pos fun i _ => by
    have hmem : q i ∈ support ((p1PosBump hq i).normed volume) := by
      rw [(p1PosBump hq i).support_normed_eq]
      exact Metric.mem_ball_self (p1PosBump hq i).rOut_pos
    exact lt_of_le_of_ne ((p1PosBump hq i).nonneg_normed _) (Ne.symm hmem)

/-- **At every point of `Ω` some member of the family has a continuous nonnegative integrable
density positive there.** -/
theorem p1_pos_member (D : P1DiscData) :
    ∀ q ∈ p1Omega D, ∃ D' : P1DiscData, Continuous (p1Rho D') ∧ (∀ y, 0 ≤ p1Rho D' y) ∧
      Integrable (p1Rho D') ∧ 0 < p1Rho D' q := fun _ hq =>
  ⟨p1PosData (p1Omega_injective D hq), continuous_p1Rho _,
    p1Rho_posData_nonneg (p1Omega_injective D hq), integrable_p1Rho _,
    p1Rho_posData_pos (p1Omega_injective D hq)⟩

/-! ## 4. The forms `ev^*τ_{D'}` on a structure -/

section Rep

variable {Y Z : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] {pr : Y → Z}
  (S : StrongPolyfoldBundleStructure pr) {c : PolyfoldClass Z}
  (hS : (⟦S.toPolyfoldStructure⟧ : PolyfoldClass Z) = c)
  {f : S.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2)}
  (hf : S.toPolyfoldStructure.X.X.PObj.IsScSmoothMap (powMPolyfold E2 S2 3) f)
  (hinv : ∀ φ : S.toPolyfoldStructure.X.Mor,
    f (S.toPolyfoldStructure.X.X.src φ) = f (S.toPolyfoldStructure.X.X.tgt φ))
  {Gm : Z → ULift.{1} (Fin 3 → S2)}
  (hGm : ∀ x, Gm (S.toPolyfoldStructure.β (S.toPolyfoldStructure.X.X.π x)) = f x)

/-- **The family `ev^*τ_{D'}`** read on the structure `S`, for `ev = [(f, [Φ])]`. -/
abbrev p1W (D' : P1DiscData) : S.A.baseEP.epFormsInfty (5 + 1) :=
  ScForm.toStructure S.toPolyfoldStructure hS
    (ScMap.pullback (toTrivialScMap S.toPolyfoldStructure (powMPolyfold E2 S2 3) hf hinv hGm hS)
      6 (p1Tau D'))

/-- **`ev^*τ_{D'}` on a frame read as `(Dχ̂³)⁻¹ B`** (2021 Theorem 16.2.6 through
`t4zi_ev_pullback_toScForm`, and `p1ev_evalFamily_frame`): on tuples `α` tangent to a smooth
submanifold at `y` whose images `Tf α_j` read `(Dχ̂³)⁻¹ B_j` in the charts of `(S²)³` at `f(y)`,
the value is `ρ_{D'}(χ̂³ f(y))`. -/
theorem p1_ev_frame (D' : P1DiscData) {N : Set S.A.Obj} (hN : S.A.X.PObj.IsSmoothSubmanifold N)
    {y : S.A.Obj} (hy : y ∈ N) {α : Fin 6 → S.A.X.PObj.TangentSpace}
    (hα : ∀ j, α j ∈ S.A.X.PObj.submanifoldTangent N y)
    (hχ : ∀ i, (f y).down i ∈ t4fChi.source)
    (hw : ∀ j, ∀ y' : (powMPolyfold E2 S2 3).Level 1,
      (powMPolyfold E2 S2 3).levelVal 1 y' = f y →
      (MPolyfold.tangentChartMap (isChart_baseChart Homeomorph.ulift y')
        (MPolyfold.tangentMap hf (α j))).2 =
        ContinuousLinearMap.piMap (fun i => P1DiscData.dchiInv ((f y).down i)) (p1Basis j)) :
    (S.A.baseEP.epFormsInftyEval (5 + 1)).ev (p1W S hS hf hinv hGm D') α =
      p1Rho D' fun i => t4fChi ((f y).down i) := by
  refine (t4zi_ev_pullback_toScForm Homeomorph.ulift S.toPolyfoldStructure hf hinv hGm hS
    D'.form (D'.formD_contMDiff _) hN hy hα).trans ?_
  exact p1ev_evalFamily_frame D' hf (fun j => (hα j).1) hχ hw

set_option maxHeartbeats 1000000 in -- the unfolding of `p1Tau`
/-- **`ev^*τ_D` vanishes on tuples tangent to a submanifold at `y` when `ev(y) ∉ D̄₁ × D̄₂ × D̄₃`**
(`t4zi_ev_eq_zero_of`, `form_eq_zero_of_not_mem`). -/
theorem p1_ev_eq_zero (D : P1DiscData) {N : Set S.A.Obj} (hN : S.A.X.PObj.IsSmoothSubmanifold N)
    {y : S.A.Obj} (hy : y ∈ N) (hy0 : (f y).down ∉ univ.pi D.disc)
    {α : Fin 6 → S.A.X.PObj.TangentSpace}
    (hα : ∀ j, α j ∈ S.A.X.PObj.submanifoldTangent N y) :
    (S.A.baseEP.epFormsInftyEval (5 + 1)).ev (p1W S hS hf hinv hGm D) α = 0 :=
  t4zi_ev_eq_zero_of Homeomorph.ulift hf hinv hGm hS D.form (D.formD_contMDiff _) hN hy
    (D.form_eq_zero_of_not_mem hy0) hα

/-! ## 5. The local formula from the smooth chart -/

variable {fS : S.A.Obj → S.A.W} {m : ℕ}

/-- **The reading of the smooth chart at `obj y₀` in the model** (the hypothesis `hchart` of
`p1_locAt`, for the family `ev^*τ_{D'}`): for every kernel branching `K` at `obj y₀` and every
small open `U ∋ obj y₀` on which the sheet `Z ∩ U` has the tangent spaces of the sheets of `K`,
the sheet `Z ∩ U` has a graph chart whose coordinates at `obj p` are `p1Coord p` and whose frame
at `obj p` is sent by `T(ev)` to the vectors reading `(Dχ̂³)⁻¹ B_j` in the charts of `(S²)³`.
On the smooth chart `O_sm` the frame of `Conf₃ × {0}` given by `χ̂³` has this property
(`p1SmEv_tangentChartMap`). -/
def P1SmChartAt (fS : S.A.Obj → S.A.W) (Λ : S.A.W → ℚ≥0) (Z₀ : Set S.A.Obj)
    (obj : (Fin 3 → E2) → S.A.Obj) (y₀ : Fin 3 → E2) (r : ℝ) (W₀ : Set S.A.Obj) : Prop :=
  ∀ (K : KernelBranching S.A fS Λ (obj y₀)) (U : Set S.A.Obj), IsOpen U →
    obj y₀ ∈ U → U ⊆ W₀ → U ⊆ K.U →
    (∀ y ∈ Z₀ ∩ U, ∃ j, y ∈ K.M j ∧
      S.A.X.PObj.submanifoldTangent (Z₀ ∩ U) y = S.A.X.PObj.submanifoldTangent (K.M j) y) →
    ∃ c : S.A.X.PObj.GraphChart (5 + 1) (Z₀ ∩ U),
      (∀ p ∈ Metric.ball y₀ r, obj p ∈ U → c.coord (obj p) = p1Coord p) ∧
      ∀ p ∈ Metric.ball y₀ r, obj p ∈ U → ∀ j, ∀ y' : (powMPolyfold E2 S2 3).Level 1,
        (powMPolyfold E2 S2 3).levelVal 1 y' = f (obj p) →
        (MPolyfold.tangentChartMap (isChart_baseChart Homeomorph.ulift y')
          (MPolyfold.tangentMap hf (c.tvec (obj p) j))).2 =
          ContinuousLinearMap.piMap (fun i => P1DiscData.dchiInv ((f (obj p)).down i))
            (p1Basis j)

/-- **The local sheet formula with a sign at `Φ(y₀)` from the smooth chart** (`p1_locAt` with
`s₀ = 1`): the frame value of `ev^*τ_{D'}` is `ρ_{D'}(p)` at `obj p` when `ev(obj p) = χ̂⁻¹ ∘ p`
(`p1_ev_frame`), and the coordinates `p1Coord` preserve the volume. -/
theorem p1_locAt_rep (P : OrientedRegularPerturbation S.A fS 5)
    (Φ : (Fin 3 → E2) → S.A.X.orbitSupp (fun z => (P.Λ (fS z) : ℚ)))
    (Ω : Set (Fin 3 → E2)) (y₀ : Fin 3 → E2)
    (hΛ : P.Λ = zeroMultisection S.A) (hfF : S.A.B.IsScFredholmSection fS)
    (hsec : S.A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy)
    (hcan : ∀ x ∈ EpGroupoid.supp (fun z => (P.Λ (fS z) : ℚ)),
      ∃ (K : KernelBranching S.A fS P.Λ x) (hc : K.FramesContinuous hfF hsec o)
        (hn : ∀ i, K.dim i = 5 + 1), (K.toOrientedTame hc hn).Represents P.T)
    {Z₀ : Set S.A.Obj} (hΘ : (fun z => (P.Λ (fS z) : ℚ)) = Z₀.indicator 1)
    (obj : (Fin 3 → E2) → S.A.Obj) (hxZ : obj y₀ ∈ Z₀)
    (hiso : Nat.card (S.A.X.Isotropy (obj y₀)) = 1) {r : ℝ} (hr0 : 0 < r)
    (hΦ : ∀ p ∈ Metric.ball y₀ r, (Φ p).1 = S.A.X.π (obj p)) (hrΩ : Metric.ball y₀ r ⊆ Ω)
    {W₀ : Set S.A.Obj} (hW₀ : IsOpen W₀) (hxW₀ : obj y₀ ∈ W₀)
    (hNb : ∀ y ∈ Z₀ ∩ W₀, ∃ p ∈ Metric.ball y₀ r, obj p = y)
    (hinj : ∀ p ∈ Metric.ball y₀ r, ∀ p' ∈ Metric.ball y₀ r,
      S.A.X.π (obj p) = S.A.X.π (obj p') → obj p = obj p')
    (hevp : ∀ p ∈ Metric.ball y₀ r, (f (obj p)).down = fun i => t4fChi.symm (p i))
    (hchart : P1SmChartAt S hf fS P.Λ Z₀ obj y₀ r W₀) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ P1LocAt P (p1W S hS hf hinv hGm) p1Rho σ Φ Ω y₀ := by
  refine p1_locAt P (p1W S hS hf hinv hGm) p1Rho Φ Ω y₀ hΛ hfF hsec o hcan hΘ obj hxZ hiso
    hr0 hΦ hrΩ hW₀ hxW₀ hNb hinj 1 (Or.inl rfl) fun K U hU hxU hUW hUK htan => ?_
  obtain ⟨c, hcoord, hfr⟩ := hchart K U hU hxU hUW hUK htan
  refine ⟨c, p1Coord.toHomeomorph, measurePreserving_p1Coord, hcoord, fun D' p hp hpU => ?_⟩
  have hyN : obj p ∈ Z₀ ∩ U := by
    obtain ⟨y', hy', hπ'⟩ := (Φ p).2
    refine ⟨?_, hpU⟩
    have hsupp : EpGroupoid.supp (fun z => (P.Λ (fS z) : ℚ)) = Z₀ := by
      ext y
      change 0 < (fun z => (P.Λ (fS z) : ℚ)) y ↔ _
      rw [hΘ]
      by_cases hy : y ∈ Z₀
      · rw [indicator_of_mem hy]; exact ⟨fun _ => hy, fun _ => zero_lt_one⟩
      · rw [indicator_of_notMem hy]
        exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h hy⟩
    rw [hsupp] at hy'
    obtain ⟨φ, hφs, hφt⟩ := (S.A.X.π_eq_π_iff).1 (hπ'.trans (hΦ p hp))
    rw [← hsupp] at hy' ⊢
    have hfun := P.isBranched.isFunctorial φ
    rw [hφs, hφt] at hfun
    have hy0 : (0 : ℚ) < (P.Λ (fS y') : ℚ) := hy'
    change (0 : ℚ) < (P.Λ (fS (obj p)) : ℚ)
    rw [← hfun]; exact hy0
  have hχ : ∀ i, (f (obj p)).down i ∈ t4fChi.source := fun i => by
    rw [hevp p hp]; exact t4fChi_symm_mem_source _
  obtain ⟨jK, hyj, hTj⟩ := htan _ hyN
  have hαN : ∀ j, c.tvec (obj p) j ∈ S.A.X.PObj.submanifoldTangent (K.M jK) (obj p) :=
    fun j => by rw [← hTj]; exact c.tvec_mem hyN j
  rw [one_mul, p1_ev_frame S hS hf hinv hGm D' (K.isSubmanifoldOfDim jK).1 hyj hαN hχ
    (hfr p hp hpU), hevp p hp]
  congr 1
  funext i
  exact t4fChi.right_inv (by rw [t4fChi_target]; exact mem_univ _)

/-! ## 6. The integral -/

/-- **`∫_{(Θ, T̂)} ev^*τ_D = ε · mass D` for one sign `ε = ±1`** (Theorem 9.5.4): from the local
formula with a sign at every point of `Ω = p1Omega D` (constant by `p1_sign_const`, the densities
of `p1PosData` being nonnegative and positive at the points of `Ω`), `Φ` continuous and injective
on `Ω` with `ev ∘ Φ = χ̂⁻¹ ∘ y`, and every point of `|supp Θ|` with `ev ∈ D̄₁ × D̄₂ × D̄₃` of the
form `Φ(y)`, `y ∈ Ω` (`p1_integral_eq`; `ev^*τ_D` vanishes over `ev ∉ D̄₁ × D̄₂ × D̄₃`). -/
theorem p1_integral_rep (P : OrientedRegularPerturbation S.A fS 5) (D : P1DiscData)
    (Φ : (Fin 3 → E2) → S.A.X.orbitSupp (fun z => (P.Λ (fS z) : ℚ)))
    (hΦm : ∀ K, MeasurableSet[borel (S.A.X.orbitSupp (fun z => (P.Λ (fS z) : ℚ)))] K →
      MeasurableSet (Φ ⁻¹' K))
    (hΦc : ContinuousOn Φ (p1Omega D))
    (hΦi : ∀ p ∈ p1Omega D, ∀ q ∈ p1Omega D, Φ p = Φ q → p = q)
    (hΦev : ∀ y ∈ p1Omega D, (Gm (S.γ (Φ y).1)).down = fun i => t4fChi.symm (y i))
    (hcov : ∀ s : S.A.X.orbitSupp (fun z => (P.Λ (fS z) : ℚ)),
      (Gm (S.γ s.1)).down ∈ univ.pi D.disc → ∃ y ∈ p1Omega D, Φ y = s)
    (hpt : ∀ y₀ ∈ p1Omega D, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      P1LocAt P (p1W S hS hf hinv hGm) p1Rho σ Φ (p1Omega D) y₀) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ P.integral (p1W S hS hf hinv hGm D) = ε * D.mass := by
  obtain ⟨ε, hε, hloc⟩ := p1_sign_const P (p1W S hS hf hinv hGm) p1Rho Φ (isOpen_p1Omega D)
    (isPreconnected_p1Omega D) hΦm hΦc (p1_pos_member D) hpt
  refine ⟨ε, hε, ?_⟩
  have hGc : Continuous fun s : S.A.X.OrbitSpace => (Gm (S.γ s)).down := by
    have h1 : Continuous Gm := by
      have := (ScMap.remark_16_1_9
        (toTrivialScMap S.toPolyfoldStructure (powMPolyfold E2 S2 3) hf hinv hGm hS)).1
      rwa [toFun_toTrivialScMap] at this
    exact continuous_uliftDown.comp (h1.comp S.γ.continuous)
  rw [← integral_p1Rho D]
  refine p1_integral_eq P (p1W S hS hf hinv hGm) p1Rho Φ hΦm hΦi hloc D (integrable_p1Rho D)
    (fun y hy => p1Rho_eq_zero_of_not_mem D hy) (fun s => (Gm (S.γ s)).down) hGc
    D.isCompact_pi_disc.isClosed ?_ ?_ hcov
  · intro N hN y hy hγ α hα
    refine p1_ev_eq_zero S hS hf hinv hGm D hN hy ?_ hα
    have e := hGm y
    change (Gm (S.γ (S.A.X.π y))).down ∉ univ.pi D.disc at hγ
    change (Gm (S.γ (S.A.X.π y))) = f y at e
    rw [← e]; exact hγ
  · intro y hy
    have hyΩ : y ∈ p1Omega D := by
      by_contra h
      exact hy (p1Rho_eq_zero_of_not_mem D h)
    rw [hΦev y hyΩ]
    intro i _
    exact ⟨y i, p1Rho_ne_zero D hy i, rfl⟩

end Rep

end GWMemoir
