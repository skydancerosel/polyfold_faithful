import SFT.Orientation.StabStrong
import SFT.Orientation.GluedMatch
import SFT.Orientation.GluedLineLimit
import SFT.Orientation.CentreTrue
import SFT.Orientation.FaceCentre
import SFT.Orientation.BuildingStab

/-!
# The transport along the path to the glued operators, for stabilizations which vary

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.4–6.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

The conditions of a stabilization at a glued curve are the values of a vector field at finitely many points. Read in the chart they depend on the constants of the point `u_i` of the chart, and they converge to the conditions at the building for `u_i → c`. The transport along the path from the building to the operator at the glued
curve is the one through a fixed stabilization `𝒮`; here the same is proved for stabilizations `𝒮_i → 𝒮`.

* `Stab.eventually_read_const`: at a fixed operator the readings by `𝒮_i` and by `𝒮` agree finally.
* `GoodAlong.of_read`: `GoodAlong` depends only on the readings at the two ends of the path.
* `FillNecks.eventually_ball_sub`: `𝒮` is good in balls of a fixed radius around the ends of the paths.
* **`BuildingNecks.eventually_goodAlong_vary`**: the transport along the paths of `BuildingNecks.eventually_goodAlong_floor` is the one through `𝒮_i`.
* `Stab.addK`: a change of the first conditions only; `Stab.extK_cutK_addK`; **`PathNear.map_eq_of_glued_addK`**: `PathNear.map_eq_of_glued` with changed conditions, for the readings by `𝒮`.
* **`BuildingNecks.eventually_goodAlong_addK`**: the hypotheses of the last theorem on the stabilizations, finally along the paths.
* **`tendsto_condDiff`**: the change of the conditions `∑ f_j V_u(y_j)` tends to `0` at each vector and is bounded; `sum_cond_add_condDiff`: with this change they are the conditions of the glued curve; `dTot_condPts`: at the points of the constraints there is no change.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module TensorProduct

noncomputable section

namespace SFT.Orientation

open Polyfold SFT.Fredholm

/-! ## 1. Readings at the two ends -/

section Read

variable {E F C K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  {T : FredholmOp E F} {𝒮 : Stab E F C K}

/-- **At a fixed operator** the readings by `𝒮_i` and by `𝒮` agree finally, if `𝒮_i → 𝒮` at each vector and the conditions are bounded. -/
theorem Stab.eventually_read_const (h𝒮 : 𝒮.Good T) {ι : Type*} {l : Filter ι} {𝒮' : ι → Stab E F C K} (hc : ∀ x, Tendsto (fun i => (𝒮' i).c x) l (𝓝 (𝒮.c x))) (hπ : ∀ e, Tendsto (fun i => (𝒮' i).π e) l (𝓝 (𝒮.π e))) {N : ℝ} (hN : ∀ᶠ i in l, ‖(𝒮' i).π‖ ≤ N) :
    ∀ᶠ i in l, ∃ h : (𝒮' i).Good T, ∀ o, Stab.read h o = Stab.read h𝒮 o := by
  obtain ⟨ε, hε, H⟩ := Stab.exists_ball h𝒮
  filter_upwards [Stab.eventually_read_strong h𝒮 hε (A := fun _ : ι => T.1) (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ S hS => (H S (mem_ball_iff_norm.2 hS)).2) (fun _ => tendsto_const_nhds) hc hπ hN] with i hi
  obtain ⟨_, h, e⟩ := hi T.2
  exact ⟨h, e⟩

/-- **`GoodAlong` depends only on the readings at the two ends.** -/
theorem GoodAlong.of_read {h𝒮 : 𝒮.Good T} {P : C(unitInterval, FredholmOp E F)} (h : GoodAlong T P 𝒮 h𝒮) {𝒯 : Stab E F C K} (h₀ : 𝒯.Good T) (e₀ : ∀ o, Stab.read h₀ o = Stab.read h𝒮 o) {S : FredholmOp E F} (e : P 1 = S) (e₁ : ∃ (h' : 𝒮.Good S) (h₁ : 𝒯.Good S), ∀ o, Stab.read h₁ o = Stab.read h' o) : GoodAlong T P 𝒯 h₀ := by
  subst e
  obtain ⟨κ, h', h3⟩ := h
  obtain ⟨_, h₁, e₁⟩ := e₁
  refine ⟨κ, h₁, fun o => (h3 o).trans ((Stab.read_bijective h₁).1 ?_)⟩
  rw [e₁, Stab.read_move, Stab.read_move, e₀]

end Read

/-- Conditions `∑ f_j ∘ (D_{i,j} R_i - D_j)` tend to `0` at each vector and are bounded, if `D_{i,j} → D_j` in the norm and `R_i → 1` at each vector, with a bound. -/
theorem tendsto_sum_cond {E V G B₀ P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [Fintype P] {l : Filter ι} (f : P → V →L[ℝ] B₀) (j₀ : G →L[ℝ] E)
    {D : ι → P → E →L[ℝ] V} {D₀ : P → E →L[ℝ] V} (hD : ∀ j, Tendsto (fun i => D i j) l (𝓝 (D₀ j))) {R : ι → E →L[ℝ] E} (hR : ∀ x, Tendsto (fun i => R i x) l (𝓝 x)) {M : ℝ} (hM : ∀ᶠ i in l, ‖R i‖ ≤ M) :
    (∀ x, Tendsto (fun i => (∑ j, f j ∘L (D i j ∘L R i - D₀ j) ∘L j₀) x) l (𝓝 0)) ∧ ∃ N : ℝ, ∀ᶠ i in l, ‖∑ j, f j ∘L (D i j ∘L R i - D₀ j) ∘L j₀‖ ≤ N := by
  refine ⟨fun x => ?_, ∑ j, ‖f j‖ * (((‖D₀ j‖ + 1) * M + ‖D₀ j‖) * ‖j₀‖), ?_⟩
  · have a1 : ∀ j, Tendsto (fun i => f j (D i j (R i (j₀ x)) - D₀ j (j₀ x))) l (𝓝 0) := fun j => by
      have b0 : Tendsto (fun i => D i j (R i (j₀ x))) l (𝓝 (D₀ j (j₀ x))) := (isBoundedBilinearMap_apply.continuous.tendsto (D₀ j, j₀ x)).comp ((hD j).prodMk_nhds (hR (j₀ x)))
      have b2 := b0.sub_const (D₀ j (j₀ x))
      rw [sub_self] at b2
      have b3 := ((f j).continuous.tendsto 0).comp b2
      rwa [map_zero] at b3
    have a2 := tendsto_finsetSum Finset.univ fun j _ => a1 j
    rw [Finset.sum_const_zero] at a2
    refine a2.congr fun i => ?_
    rw [_root_.sum_apply]; rfl
  · filter_upwards [hM, eventually_all.2 fun j => (hD j).norm.eventually_lt_const (lt_add_one _)] with i a b
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) (norm_nonneg _)))
    exact (norm_sub_le _ _).trans (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (b j).le a (norm_nonneg _) (by positivity))) le_rfl)

/-! ## 2. Balls of a fixed radius around the ends of the paths -/

section Path

variable {𝒩 : Type*} [Fintype 𝒩] [DecidableEq 𝒩] {X Y W : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, CompleteSpace (X n)] [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, CompleteSpace (Y n)]
  [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)] [∀ n, FiniteDimensional ℝ (W n)]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  {D : ∀ n, (X n × W n) →L[ℝ] Y n} {N : ∀ n, ℝ → X n →L[ℝ] Y n} {ψ : ∀ n, ℝ → X n →L[ℝ] X n} {ψ' : ∀ n, ℝ → Y n →L[ℝ] Y n} {η : ∀ n, X n →L[ℝ] X n}
  {e : ∀ n, X n →L[ℝ] E} {e' : ∀ n, Y n →L[ℝ] F} {r : ∀ n, E →L[ℝ] X n} {r' : ∀ n, F →L[ℝ] Y n}
  {ι : Type*} {l : Filter ι} {R : ι → 𝒩 → ℝ} {A : ι → 𝒩 → E →L[ℝ] F} {Q : ι → 𝒩 → F →L[ℝ] F}
  (hD : ∀ n, IsNeckModel (D n) (N n) (ψ n) (ψ' n) (η n))

theorem CollCpt.comp_tendsto {κ : ι → E →L[ℝ] F} (h : CollCpt κ l) {ι' : Type*} {l' : Filter ι'} {g : ι' → ι} (hg : Tendsto g l' l) : CollCpt (fun i => κ (g i)) l' := by
  obtain ⟨𝒦, h1, h2⟩ := h
  exact ⟨𝒦, h1, hg.eventually h2⟩

include hD in
/-- **`𝒮` is good in balls of a fixed radius around the ends of the paths** of `FillNecks.eventually_goodAlong_sub`: this theorem is applied to the operators `S_i + Z` for `Z → 0`. -/
theorem FillNecks.eventually_ball_sub (hψ : ∀ n (g : Y n →L[ℝ] ℝ), Tendsto (fun R => ‖g ∘L ψ' n R‖) atTop (𝓝 0)) {T K : E →L[ℝ] F} (h : FillNecks T D N ψ ψ' e e' r r' l R A Q) (hR : ∀ n, Tendsto (fun i => R i n) l atTop)
    (hE : SurfaceEnds T D ψ e e' r) (hK : IsCompactOperator K) {T' : FredholmOp E F} (hT' : T'.1 = T - K) {S₁ κ : ι → E →L[ℝ] F} (hS : Tendsto (fun i => ‖S₁ i - fillLim T (A i) (Q i)‖) l (𝓝 0)) (hS0 : ∀ v, Tendsto (fun i => S₁ i v) l (𝓝 (T v)))
    (hκ : CollCpt κ l) (hκ0 : ∀ v, Tendsto (fun i => κ i v) l (𝓝 (K v))) (𝒮 : Stab E F A₀ B₀) (h𝒮 : 𝒮.Good T') :
    ∃ ρ > 0, ∀ᶠ i in l, ∀ S : E →L[ℝ] F, ‖S - (S₁ i - κ i)‖ < ρ → Function.Bijective (𝒮.opL S) := by
  have tf : Tendsto (Prod.fst : ι × (E →L[ℝ] F) → ι) (l ×ˢ 𝓝 0) l := tendsto_fst
  have ts : Tendsto (Prod.snd : ι × (E →L[ℝ] F) → _) (l ×ˢ 𝓝 0) (𝓝 0) := tendsto_snd
  have key := FillNecks.eventually_goodAlong_sub hD hψ (h.comp tf) (fun n => (hR n).comp tf) hE hK hT' (S₁ := fun q => S₁ q.1 + q.2) (κ := fun q => κ q.1) (by
      have n1 := (hS.comp tf).add ts.norm
      rw [norm_zero, add_zero] at n1
      refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) n1
      rw [add_sub_right_comm]
      exact norm_add_le _ _) (fun w => by
      have n1 := ((hS0 w).comp tf).add (((ContinuousLinearMap.apply ℝ F w).continuous.tendsto _).comp ts)
      rw [map_zero, add_zero] at n1
      exact n1) (hκ.comp_tendsto tf) (fun w => (hκ0 w).comp tf) 𝒮 h𝒮
  obtain ⟨p, hp, q, hq, H⟩ := eventually_prod_iff.1 key
  obtain ⟨ρ, hρ, h1⟩ := Metric.eventually_nhds_iff_ball.1 hq
  refine ⟨ρ, hρ, hp.mono fun i hi S hS => ?_⟩
  obtain ⟨-, h2⟩ := H hi (h1 (S - (S₁ i - κ i)) (mem_ball_zero_iff.2 hS))
  obtain ⟨hF, _, h', -⟩ := h2 S (by change S = S₁ i + (S - (S₁ i - κ i)) - κ i; abel)
  have e1 : (toPath _ (continuous_fillPath _ _ _ _ _) hF 1).1 = S := fillPath_one _ _ _ _ _
  have h3 : Function.Bijective (𝒮.opL (toPath _ (continuous_fillPath _ _ _ _ _) hF 1).1) := h'
  rwa [e1] at h3

end Path

/-! ## 3. A change of the first conditions -/

section AddK

variable {E E' F F' G C K N N' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [CompleteSpace C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N'] [CompleteSpace N']
  {H H₀ L L₀ : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L₀] [NormedSpace ℝ L₀] [CompleteSpace L₀]
  {e : E ≃L[ℝ] (G × N)} {T : FredholmOp E F} {T' : FredholmOp E' F'} (e' : E' ≃L[ℝ] (G × N')) (θ : F ≃L[ℝ] F')

/-- **The conditions in `K` are changed by `ϖ` on `G`**; the forms and the conditions in `N'` remain. -/
def Stab.addK (𝒮 : Stab E' F' C (K × N')) (ϖ : G →L[ℝ] K) : Stab E' F' C (K × N') := ⟨𝒮.c, 𝒮.π + ContinuousLinearMap.inl ℝ K N' ∘L ϖ ∘L ContinuousLinearMap.fst ℝ G N' ∘L (e' : E' →L[ℝ] (G × N'))⟩

theorem Stab.addK_π (𝒮 : Stab E' F' C (K × N')) (ϖ : G →L[ℝ] K) (v : E') : (𝒮.addK e' ϖ).π v = ((𝒮.π v).1 + ϖ (e' v).1, (𝒮.π v).2) := Prod.ext rfl (add_zero _)

variable {ι : Type*} {l : Filter ι} {ϖ : ι → G →L[ℝ] K}

/-- For `ϖ_i → 0` at each vector, with a bound, the readings at a fixed operator agree finally. -/
theorem Stab.eventually_read_addK {𝒮 : Stab E' F' C (K × N')} (h𝒮 : 𝒮.Good T') (hϖ : ∀ x, Tendsto (fun i => ϖ i x) l (𝓝 0)) {M : ℝ} (hM : ∀ᶠ i in l, ‖ϖ i‖ ≤ M) : ∀ᶠ i in l, ∃ h : (𝒮.addK e' (ϖ i)).Good T', ∀ o, Stab.read h o = Stab.read h𝒮 o := by
  refine Stab.eventually_read_const h𝒮 (fun _ => tendsto_const_nhds) (fun v => ?_) (N := ‖𝒮.π‖ + ‖ContinuousLinearMap.inl ℝ K N'‖ * (M * ‖ContinuousLinearMap.fst ℝ G N' ∘L (e' : E' →L[ℝ] (G × N'))‖)) (hM.mono fun i hi => ?_)
  · have h1 : Tendsto (fun i => 𝒮.π v + ContinuousLinearMap.inl ℝ K N' (ϖ i (e' v).1)) l (𝓝 (𝒮.π v + ContinuousLinearMap.inl ℝ K N' 0)) := tendsto_const_nhds.add (((ContinuousLinearMap.inl ℝ K N').continuous.tendsto _).comp (hϖ _))
    rwa [map_zero, add_zero] at h1
  · exact (norm_add_le _ _).trans (add_le_add le_rfl ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))) (norm_nonneg _))))

/-- **The restriction to `G`** of the changed stabilization. -/
theorem Stab.extK_cutK_addK (𝒮 : Stab E' F' C (K × N')) (ϖ : G →L[ℝ] K) (e : E ≃L[ℝ] (G × N)) : ((𝒮.addK e' ϖ).cutK e' θ).extK e = ((𝒮.cutK e' θ).extK e).addK e ϖ := by
  refine congrArg (Stab.mk _) (ContinuousLinearMap.ext fun v => Prod.ext ?_ (add_zero _).symm)
  change ((𝒮.addK e' ϖ).π (e'.symm ((e v).1, 0))).1 = (𝒮.π (e'.symm ((e v).1, 0))).1 + ϖ (e v).1
  rw [Stab.addK_π, e'.apply_symm_apply]

variable {e' θ}

/-- **`PathNear.map_eq_of_glued` with changed conditions**: the glued conditions are on `G` those of `𝒮` plus `ϖ`, and the orientation `o` is read by `𝒮`. -/
theorem PathNear.map_eq_of_glued_addK (hT : ∀ x, T'.1 (e'.symm (x, 0)) = θ (T.1 (e.symm (x, 0)))) {𝒮 : Stab E' F' C (K × N')} (h𝒮 : 𝒮.Good T') {ϖ : G →L[ℝ] K} (h₁ : (𝒮.addK e' ϖ).Good T') (hr : ∀ o, Stab.read h₁ o = Stab.read h𝒮 o)
    {B : N' ≃L[ℝ] N'} (hB0 : 0 < LinearMap.det (B : N' →ₗ[ℝ] N')) (hB : ∀ v, (𝒮.π v).2 = B (e' v).2)
    {P : C(unitInterval, FredholmOp E F)} {h₂ : (((𝒮.addK e' ϖ).cutK e' θ).extK e).Good T} (hP : GoodAlong T P (((𝒮.addK e' ϖ).cutK e' θ).extK e) h₂) {A : E' ≃L[ℝ] (H × H₀)} {Γ : F' ≃L[ℝ] (L × L₀)} {S : FredholmOp H L} {Φ : FredholmOp H₀ L₀} (Q : PathNear A Γ T' (prodOp S Φ)) (hΦ : IsIso Φ)
    (hQ : ∀ t, IsCompactOperator fun x : G => θ ((P t).1 (e.symm (x, 0))) - (Q.path t).1 (e'.symm (x, 0))) (hs : ∀ x, (prodOp S Φ).1 (A (e'.symm (x, 0))) = Γ (θ ((P 1).1 (e.symm (x, 0)))))
    {𝒮' : Stab H L C (K × N')} (hc : ∀ x, Γ (𝒮.c x) = (𝒮'.c x, 0)) (U : (K × N') ≃L[ℝ] (K × N')) (hU : 0 < LinearMap.det (U : (K × N') →ₗ[ℝ] (K × N'))) (hπ : ∀ v, 𝒮'.π (A v).1 = U ((𝒮.π (e'.symm ((e' v).1, 0))).1 + ϖ (e' v).1, (e' v).2)) :
    ∃ h' : 𝒮'.Good S, ∀ (o : Or T') (r : Or S), Stab.read h' r = Stab.read h𝒮 o → Q.map o = sumRay r (unitOr hΦ) := by
  obtain ⟨h', key⟩ := PathNear.map_eq_of_glued hT h₁ hB0 (fun v => (congrArg Prod.snd (𝒮.addK_π e' ϖ v)).trans (hB v)) hP Q hΦ hQ hs hc U hU fun v => by
    rw [hπ, Stab.addK_π, e'.apply_symm_apply]
  exact ⟨h', fun o r h => key o r (h.trans (hr o).symm)⟩

end AddK

end SFT.Orientation

/-! ## 4. The transport near a building -/

namespace SFT.Filler

open Polyfold SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord RetractBundle SFT.Orientation
open SFT.Fredholm hiding fillLvl
open scoped Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}
  {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰)

set_option maxHeartbeats 2000000 in
/-- **The transport along the paths of `BuildingNecks.eventually_goodAlong_floor` is the one through `𝒮_i`**, for stabilizations `𝒮_i → 𝒮` (at each vector, with bounded conditions), where `𝒮` is good at `T`. Finally `𝒮_i` is good at `T`, with the same readings as `𝒮`. -/
theorem BuildingNecks.eventually_goodAlong_vary (D₁ : X.FormData) {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} [DecidableEq (Pr X.B)] (𝔅 : BuildingNecks C f (trU Fch.r)) (h0 : (0 : (KSrc X 𝒜 h) 0) ∈ trU Fch.r)
    (hf : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU Fch.r) fun q => f (kcen X 𝒜 h + q))
    {T : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hT : T.1 = Fch.floorOp D₁ f 0)
    {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] (𝒮 : Stab ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) A₀ B₀) (h𝒮 : 𝒮.Good T)
    {I : Type*} {l : Filter I} {v : I → (KSrc X 𝒜 h) 2} (hv : Tendsto v l (𝓝 0)) (hvs : ∀ᶠ i in l, (KSrc X 𝒜 h).toBase 2 (v i) ∈ (KSrc X 𝒜 h).smooth) (hvr : ∀ᶠ i in l, (KSrc X 𝒜 h).incl 1 (v i) ∈ rayPts (trU Fch.r))
    {𝒮' : I → Stab ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) A₀ B₀} (hc : ∀ x, Tendsto (fun i => (𝒮' i).c x) l (𝓝 (𝒮.c x))) (hπ : ∀ w, Tendsto (fun i => (𝒮' i).π w) l (𝓝 (𝒮.π w))) {N : ℝ} (hN : ∀ᶠ i in l, ‖(𝒮' i).π‖ ≤ N) :
    ∀ᶠ i in l, ∃ h₁ : (𝒮' i).Good T, (∀ o, Stab.read h₁ o = Stab.read h𝒮 o) ∧
      ∃ hF : ∀ t : unitInterval, (𝔅.path T.1 ((KSrc X 𝒜 h).incl 1 (v i)) (Fch.floorOp D₁ f ((KSrc X 𝒜 h).incl 1 (v i))) t).IsFredholm, GoodAlong T (toPath _ (𝔅.continuous_path _ _ _) hF) (𝒮' i) h₁ := by
  have key₀ := BuildingNecks.eventually_goodAlong_floor Fch D₁ 𝔅 h0 hf hT 𝒮 h𝒮 hv hvs hvr
  have hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) (trU Fch.r) := (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen
  have z1 : (KSrc X 𝒜 h).toBase 1 0 = 0 := map_zero _
  have z2 : (KSrc X 𝒜 h).toBase 2 0 = 0 := map_zero _
  have hz : (0 : (KSrc X 𝒜 h) 0) ∈ (KSrc X 𝒜 h).smooth := (ScScale.mem_smooth_iff _).2 fun m => ⟨0, map_zero _⟩
  -- the points in the level `1`
  have t1 : Tendsto (fun i => (KSrc X 𝒜 h).incl 1 (v i)) l (𝓝 0) := by
    have := (((KSrc X 𝒜 h).incl 1).continuous.tendsto 0).comp hv
    rwa [map_zero] at this
  have t2 : Tendsto (fun i => (KSrc X 𝒜 h).incl 1 (v i)) l (𝓝[rayPts (trU Fch.r)] 0) := tendsto_nhdsWithin_iff.2 ⟨t1, hvr⟩
  have tU : ∀ᶠ i in l, (KSrc X 𝒜 h).toBase 1 ((KSrc X 𝒜 h).incl 1 (v i)) ∈ (trU Fch.r) := hvr.mono fun i hi => hi.1
  -- the values in the level `2`
  let F₀ := (mapBundle 𝒜 h).sp 2 le_rfl
  let g : (KSrc X 𝒜 h) 0 → F₀ 0 := fun q => f (kcen X 𝒜 h + q)
  let η : I → F₀ 2 := fun i => levelMap (E := KSrc X 𝒜 h) (F := F₀) g 2 (v i)
  let η₀ : F₀ 2 := levelMap (E := KSrc X 𝒜 h) (F := F₀) g 2 0
  have g0 : IsSc0 (KSrc X 𝒜 h) F₀ (trU Fch.r) g := hf.isSc1.isSc0
  have m0 : (0 : (KSrc X 𝒜 h) 2) ∈ (KSrc X 𝒜 h).lvlSet (trU Fch.r) 2 := by change (KSrc X 𝒜 h).toBase 2 0 ∈ (trU Fch.r); rw [z2]; exact h0
  have mi : ∀ᶠ i in l, v i ∈ (KSrc X 𝒜 h).lvlSet (trU Fch.r) 2 := tU
  have e0 : F₀.toBase 2 η₀ = g 0 := (g0.toBase_levelMap m0).trans (by rw [z2])
  have ei : ∀ᶠ i in l, F₀.toBase 2 (η i) = g ((KSrc X 𝒜 h).toBase 1 ((KSrc X 𝒜 h).incl 1 (v i))) := mi.mono fun i hi => g0.toBase_levelMap hi
  have tη : Tendsto η l (𝓝 η₀) := (g0.continuousOn 2 0 m0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hv, mi⟩)
  have s0 : F₀.toBase 2 η₀ ∈ F₀.smooth := by rw [e0]; exact hf.mem_smooth h0 hz
  have si : ∀ᶠ i in l, F₀.toBase 2 (η i) ∈ F₀.smooth := by
    filter_upwards [ei, tU, hvs] with i a b d
    rw [a]; exact hf.mem_smooth b d
  -- the derivatives of the sc⁺-sections, without the added terms
  have x0 : (KSrc X 𝒜 h).toBase 1 0 ∈ (trU Fch.r) := by rw [z1]; exact h0
  have fs0 : f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 0) ∈ F₀.smooth := by rw [z1]; exact hf.mem_smooth h0 hz
  let κ : (KSrc X 𝒜 h) 1 → F₀ 0 → (KSrc X 𝒜 h) 0 →L[ℝ] F₀ 0 := fun x ζ => scDeriv (E := KSrc X 𝒜 h) (F := F₀) (trU Fch.r) (fun q => (Fch.fibRead D₁).P q ζ) x - (Fch.fibRead D₁).corr x ζ
  have c1 : CollCpt (fun i => κ ((KSrc X 𝒜 h).incl 1 (v i)) (F₀.toBase 2 (η i))) l := ((Fch.fibRead D₁).smooth_P.collCpt_scDeriv hU t1 tU x0 tη si).sub ((Fch.fibRead D₁).collCpt_corr t1 tU x0 tη si)
  have c2 : ∀ w, Tendsto (fun i => κ ((KSrc X 𝒜 h).incl 1 (v i)) (F₀.toBase 2 (η i)) w) l (𝓝 (κ 0 (F₀.toBase 2 η₀) w)) := fun w =>
    ((Fch.fibRead D₁).smooth_P.tendsto_scDeriv hU t1 tU x0 tη si s0 w).sub ((Fch.fibRead D₁).tendsto_corr t1 tU x0 tη si s0 w)
  have hκ : ∀ {x : (KSrc X 𝒜 h) 1}, (KSrc X 𝒜 h).toBase 1 x ∈ trU Fch.r → f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 x) ∈ F₀.smooth → Fch.floorOp D₁ f x = dF f (trU Fch.r) x - κ x (f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 x)) := fun {x} a b => by
    unfold SFT.FaceChart.floorOp
    rw [dShift_eq Fch.𝓜 Fch.hrO hf a b]
    exact sub_add (dF f (trU Fch.r) x) _ _
  have hT' : T.1 = dF f (trU Fch.r) 0 - κ 0 (F₀.toBase 2 η₀) := by
    rw [hT, hκ x0 fs0, e0, z1]
  have hK : IsCompactOperator (κ 0 (F₀.toBase 2 η₀)) := by
    have hc : Tendsto (fun _ : Unit => (0 : (KSrc X 𝒜 h) 1)) ⊤ (𝓝 0) := tendsto_const_nhds
    have hc' : Tendsto (fun _ : Unit => η₀) ⊤ (𝓝 η₀) := tendsto_const_nhds
    have k := ((Fch.fibRead D₁).smooth_P.collCpt_scDeriv hU hc (Eventually.of_forall fun _ => x0) x0 hc' (Eventually.of_forall fun _ => s0)).sub ((Fch.fibRead D₁).collCpt_corr hc (Eventually.of_forall fun _ => x0) x0 hc' (Eventually.of_forall fun _ => s0))
    exact k.isCompact.exists.choose_spec
  have h4 : ∀ (j : Pr X.B) (g : mdP (fun j => (𝔅.S j).T) 0 j →L[ℝ] ℝ), Tendsto (fun R => ‖g ∘L mdC 0 (fun j => (𝔅.S j).T) j R‖) atTop (𝓝 0) := fun j g => tendsto_functional_cutE isEndCut_endCut g
  have c3 : ∀ w, Tendsto (fun i => dF f (trU Fch.r) ((KSrc X 𝒜 h).incl 1 (v i)) w) l (𝓝 (dF f (trU Fch.r) 0 w)) := fun w => tendsto_scDeriv_apply hf.isSc1 x0 t1 tU w
  -- the ends of the paths
  have eS : ∀ᶠ i in l, dF f (trU Fch.r) ((KSrc X 𝒜 h).incl 1 (v i)) - κ ((KSrc X 𝒜 h).incl 1 (v i)) (F₀.toBase 2 (η i)) = Fch.floorOp D₁ f ((KSrc X 𝒜 h).incl 1 (v i)) := by
    filter_upwards [ei, tU, hvs] with i b d e
    rw [hκ d (hf.mem_smooth d e), b]
  obtain ⟨ρ, hρ, hb⟩ := FillNecks.eventually_ball_sub (isNeckModel_choice 𝔅.S) h4 (𝔅.necks.comp t2) (fun j => (𝔅.len j).comp t2) 𝔅.ends hK hT' (𝔅.near.comp t2) c3 c1 c2 𝒮 h𝒮
  have hS : ∀ᶠ i in l, ∀ S : (KSrc X 𝒜 h) 0 →L[ℝ] F₀ 0, ‖S - Fch.floorOp D₁ f ((KSrc X 𝒜 h).incl 1 (v i))‖ < ρ → Function.Bijective (𝒮.opL S) := by
    filter_upwards [hb, eS] with i a b
    rw [← b]; exact a
  have hA : ∀ w, Tendsto (fun i => Fch.floorOp D₁ f ((KSrc X 𝒜 h).incl 1 (v i)) w) l (𝓝 (T.1 w)) := fun w => by
    rw [hT']
    exact ((c3 w).sub (c2 w)).congr' (eS.mono fun i hi => congrArg (fun L : (KSrc X 𝒜 h) 0 →L[ℝ] F₀ 0 => L w) hi)
  obtain ⟨M₁, hM₁⟩ := exists_bound_scDeriv hf.isSc1 x0 t1 tU
  obtain ⟨M₂, -, hM₂⟩ := c1.bound
  have hM : ∀ᶠ i in l, ‖Fch.floorOp D₁ f ((KSrc X 𝒜 h).incl 1 (v i))‖ ≤ M₁ + M₂ := by
    filter_upwards [hM₁, hM₂, eS] with i a b c
    rw [← c]; exact (norm_sub_le _ _).trans (add_le_add a b)
  filter_upwards [key₀, Stab.eventually_read_const h𝒮 hc hπ hN, Stab.eventually_read_strong h𝒮 hρ hM hS hA hc hπ hN] with i ⟨hF, k1⟩ ⟨h₁, k2⟩ k3
  have e1 : toPath _ (𝔅.continuous_path T.1 ((KSrc X 𝒜 h).incl 1 (v i)) (Fch.floorOp D₁ f ((KSrc X 𝒜 h).incl 1 (v i)))) hF 1 = ⟨Fch.floorOp D₁ f ((KSrc X 𝒜 h).incl 1 (v i)), by have := hF 1; rwa [Set.Icc.coe_one, 𝔅.path_one] at this⟩ := Subtype.ext (𝔅.path_one _ _ _)
  refine ⟨h₁, k2, hF, k1.of_read h₁ k2 e1 (k3 _)⟩

/-- **The data for `PathNear.map_eq_of_glued_addK` near a building**: `𝒮` is a stabilization of the operator `T'` which agrees with `T` on `G`, and its first conditions are changed by bounded `ϖ_i`, which tend to `0` at each vector. Finally the changed stabilization is good at `T'`, with the same readings, and the transport along the path is the one through its restriction to `G`. -/
theorem BuildingNecks.eventually_goodAlong_addK (D₁ : X.FormData) {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} [DecidableEq (Pr X.B)] (𝔅 : BuildingNecks C f (trU Fch.r)) (h0 : (0 : (KSrc X 𝒜 h) 0) ∈ trU Fch.r)
    (hf : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU Fch.r) fun q => f (kcen X 𝒜 h + q))
    {T : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hT : T.1 = Fch.floorOp D₁ f 0)
    {E' F' G A₀ K N N' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [CompleteSpace A₀] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N'] [CompleteSpace N']
    {T' : FredholmOp E' F'} {e : (KSrc X 𝒜 h) 0 ≃L[ℝ] (G × N)} {e' : E' ≃L[ℝ] (G × N')} {θ : ((mapBundle 𝒜 h).sp 2 le_rfl) 0 ≃L[ℝ] F'} (hTT : ∀ x, T'.1 (e'.symm (x, 0)) = θ (T.1 (e.symm (x, 0))))
    {𝒮 : Stab E' F' A₀ (K × N')} (h𝒮 : 𝒮.Good T') (B : N' ≃L[ℝ] N') (hB : ∀ v, (𝒮.π v).2 = B (e' v).2)
    {I : Type*} {l : Filter I} {v : I → (KSrc X 𝒜 h) 2} (hv : Tendsto v l (𝓝 0)) (hvs : ∀ᶠ i in l, (KSrc X 𝒜 h).toBase 2 (v i) ∈ (KSrc X 𝒜 h).smooth) (hvr : ∀ᶠ i in l, (KSrc X 𝒜 h).incl 1 (v i) ∈ rayPts (trU Fch.r)) {ϖ : I → G →L[ℝ] K} (hϖ : ∀ x, Tendsto (fun i => ϖ i x) l (𝓝 0)) {M : ℝ} (hM : ∀ᶠ i in l, ‖ϖ i‖ ≤ M) :
    ∀ᶠ i in l, ∃ h₁ : (𝒮.addK e' (ϖ i)).Good T', (∀ o, Stab.read h₁ o = Stab.read h𝒮 o) ∧ ∃ (h₂ : (((𝒮.addK e' (ϖ i)).cutK e' θ).extK e).Good T)
      (hF : ∀ t : unitInterval, (𝔅.path T.1 ((KSrc X 𝒜 h).incl 1 (v i)) (Fch.floorOp D₁ f ((KSrc X 𝒜 h).incl 1 (v i))) t).IsFredholm), GoodAlong T (toPath _ (𝔅.continuous_path _ _ _) hF) (((𝒮.addK e' (ϖ i)).cutK e' θ).extK e) h₂ := by
  have k2 : ∀ w, Tendsto (fun i => (((𝒮.cutK e' θ).extK e).addK e (ϖ i)).π w) l (𝓝 (((𝒮.cutK e' θ).extK e).π w)) := fun w => by
    have h1 : Tendsto (fun i => ((𝒮.cutK e' θ).extK e).π w + ContinuousLinearMap.inl ℝ K N (ϖ i (e w).1)) l (𝓝 (((𝒮.cutK e' θ).extK e).π w + ContinuousLinearMap.inl ℝ K N 0)) := tendsto_const_nhds.add (((ContinuousLinearMap.inl ℝ K N).continuous.tendsto _).comp (hϖ _))
    rwa [map_zero, add_zero] at h1
  have k3 : ∀ᶠ i in l, ‖(((𝒮.cutK e' θ).extK e).addK e (ϖ i)).π‖ ≤ ‖((𝒮.cutK e' θ).extK e).π‖ + ‖ContinuousLinearMap.inl ℝ K N‖ * (M * ‖ContinuousLinearMap.fst ℝ G N ∘L (e : (KSrc X 𝒜 h) 0 →L[ℝ] (G × N))‖) := hM.mono fun i hi =>
    (norm_add_le _ _).trans (add_le_add le_rfl ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))) (norm_nonneg _))))
  filter_upwards [Stab.eventually_read_addK e' h𝒮 hϖ hM, BuildingNecks.eventually_goodAlong_vary Fch D₁ 𝔅 h0 hf hT _ (Stab.good_cutK hTT h𝒮 B hB) hv hvs hvr (𝒮' := fun i => ((𝒮.cutK e' θ).extK e).addK e (ϖ i)) (fun _ => tendsto_const_nhds) k2 k3] with i ⟨h₁, a⟩ ⟨h₂, _, hF, b⟩
  refine ⟨h₁, a, ?_⟩
  rw [Stab.extK_cutK_addK]
  exact ⟨h₂, hF, b⟩

/-! ## 5. The conditions at the glued curves -/

section Conditions

/-- **The change of the conditions** at the points `v_i → 0` of the chart: on the glued curves they are `∑ f_j V_u(y_j)` after the derivative of the retraction, `u = r(c + v_i)`, and at the building `∑ f_j V_c(y_j)`. The difference tends to `0` at each vector and is bounded, also after restriction to a subspace. -/
theorem tendsto_condDiff [IsEmpty (FloorNode X.B)] {G B₀ : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] {P : Type*} [Fintype P] {y : P → X.Srf.S} (hy : ∀ j, y j ∉ X.B.punct) (f : P → ℝ × (Fin X.N → ℝ) →L[ℝ] B₀) (j₀ : G →L[ℝ] (KSrc X 𝒜 h) 0)
    {I : Type*} {l : Filter I} {v : I → (KSrc X 𝒜 h) 1} (hv : Tendsto v l (𝓝 0)) (hvU : ∀ᶠ i in l, (KSrc X 𝒜 h).toBase 1 (v i) ∈ trU Fch.r) :
    (∀ x, Tendsto (fun i => (∑ j, f j ∘L (dTot C (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v i))) (y j) ∘L retL Fch (v i) - dTot C (kcen X 𝒜 h) (y j)) ∘L j₀) x) l (𝓝 0)) ∧ ∃ M : ℝ, ∀ᶠ i in l, ‖∑ j, f j ∘L (dTot C (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v i))) (y j) ∘L retL Fch (v i) - dTot C (kcen X 𝒜 h) (y j)) ∘L j₀‖ ≤ M := by
  have hsm : IsSc1 (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) (trU Fch.r) Fch.rc := Fch.rc.isScSmooth.isSc1
  have z0 : (KSrc X 𝒜 h).toBase 1 0 = 0 := map_zero _
  have m0 : (KSrc X 𝒜 h).toBase 1 0 ∈ trU Fch.r := Fch.zero_mem_rc
  have hu : Tendsto (fun i => Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (v i))) l (𝓝 (kcen X 𝒜 h)) := by
    have a1 : Tendsto (fun i => (KSrc X 𝒜 h).toBase 1 (v i)) l (𝓝 ((KSrc X 𝒜 h).toBase 1 0)) := (((KSrc X 𝒜 h).toBase 1).continuous.tendsto 0).comp hv
    have a2 := (hsm.isSc0.continuousOn_base _ m0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨a1, hvU⟩)
    rw [z0, Fch.rc_zero] at a2
    have a3 := a2.const_add (kcen X 𝒜 h)
    rw [add_zero] at a3
    exact a3.congr fun i => add_sub_cancel _ _
  obtain ⟨M, hM⟩ := exists_bound_scDeriv hsm m0 hv hvU
  have hR : ∀ x, Tendsto (fun i => retL Fch (v i) x) l (𝓝 x) := fun x => by
    have := tendsto_scDeriv_apply hsm m0 hv hvU x
    rwa [Fch.scDeriv_rc] at this
  exact tendsto_sum_cond f j₀ (fun j => tendsto_dTot C (hy j) hu) hR hM

/-- **The changed conditions are those of the glued curve**: `∑ f_j V_c(y_j) x` and the difference of `tendsto_condDiff` add up to `∑ f_j V_u(y_j) (Dr x)`. By `FaceChart.gVel_centre` this is the sum of the `f_j` of the derivatives of the glued maps at the images of the `y_j`. -/
theorem sum_cond_add_condDiff {G B₀ : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] {P : Type*} [Fintype P] {y : P → X.Srf.S} (f : P → ℝ × (Fin X.N → ℝ) →L[ℝ] B₀) (j₀ : G →L[ℝ] (KSrc X 𝒜 h) 0) (v : (KSrc X 𝒜 h) 1) (x : G) :
    ∑ j, f j (dTot C (kcen X 𝒜 h) (y j) (j₀ x)) + (∑ j, f j ∘L (dTot C (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v)) (y j) ∘L retL Fch v - dTot C (kcen X 𝒜 h) (y j)) ∘L j₀) x =
      ∑ j, f j (dTot C (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v)) (y j) (retL Fch v (j₀ x))) := by
  rw [_root_.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => (map_add (f j) _ _).symm.trans (congrArg (f j) ?_)
  exact add_sub_cancel _ _

/-- **At the points of the constraints** the condition does not depend on the point of the chart. -/
theorem dTot_condPts [IsEmpty (FloorNode X.B)] (C : SecCoord X 𝒜 h) {y : X.Srf.S} (hy : y ∈ X.condPts) (u u' : (KSrc X 𝒜 h) 0) : dTot C u y = dTot C u' y := dTot_off C (fun e => X.condPts_off hy e) u u'

end Conditions

end SFT.Filler
