import GWMemoir.General.DomainFamilyStructures
import GWMemoir.General.ExponentialData

/-!
# Families of isomorphisms for surfaces of a fixed type

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorems 2.13 and 2.19 for a fixed nodal type.

Let `J(v)` be a smooth family of complex structures on `S` whose Kodaira–Spencer differential at `v = 0`
is an isomorphism onto `H¹`.  For every structure `k` near `J(0)` there are `v(k)` near `0` and a
biholomorphic map `(S, k) → (S, J(v(k)))` near the identity which fixes the special points; they depend
continuously on `k`, and along smooth families of structures `v(k)` and the map are smooth.

## Main results

* **`exists_solution_family`**: the solutions of the nonlinear Cauchy–Riemann equation with an arbitrary
  smooth perturbation, as a family over the structures of the source.
* **`contDiffAt_read_family`**, `contMDiffAt_psi_family`: smoothness in the parameter and the point.
* `represents_ksHalf`: effective families represent `H¹`.
* **`exists_isomorphisms_fixedType`**: the statement above.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface

variable {m : ℕ} {X : NodalSurface m} {Z : Set X.S}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : LocalAddition E2 X.S} {J : E → AlmostComplexStructure E2 X.S} {𝒜 : DiscAtlas (J 0) Z}

/-! ## 1. The family of solutions -/

/-- **The solutions as a family over the structures of the source** and the parameter `c` of the
perturbation. -/
theorem exists_solution_family [Nonempty X.S] {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [CompleteSpace C] (R : C × 𝒜.FieldSpace → 𝒜.FormSpace) (hJ : ∀ᶠ v in 𝓝 (0 : E), SmoothJ J v)
    (hrep : Represents Z (ksHalf J hJ.self_of_nhds)) {c₀ : C}
    (hR : ∀ᶠ a in 𝓝 ((c₀, 0) : C × 𝒜.FieldSpace), ContDiffAt ℝ ∞ R a)
    (hR0 : ∀ᶠ V in 𝓝 (0 : 𝒜.FieldSpace), R (c₀, V) = 0) :
    ∃ 𝓜 : CRModel L 𝒜, ∃ U : Set (AlmostComplexStructure E2 X.S × C), IsOpen U ∧ (J 0, c₀) ∈ U ∧
      ∃ W ∈ 𝓝 (0 : 𝒜.FieldSpace × E), ∃ σ : AlmostComplexStructure E2 X.S × C → 𝒜.FieldSpace × E,
        σ (J 0, c₀) = 0 ∧ ∀ p ∈ U,
          (𝒜.GoodData L (σ p).1 ∧ IsHomeomorph (𝒜.psi L (σ p).1) ∧ ∀ᶠ v in 𝓝 (σ p).2, SmoothJ J v) ∧
          (∀ i, ∀ z ∈ Disc, ((R (p.2, (σ p).1)).1 i).fn z = 0 →
            𝒜.HoloAt L (J := J) p.1 (σ p).2 (σ p).1 i z) ∧
          (∀ q ∈ W, 𝓜.eqn R ((𝒜.toEndJ p.1, p.2), q) = 0 → q = σ p) ∧
          ContinuousAt σ p ∧
          ∀ (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
            (τ : T → AlmostComplexStructure E2 X.S) (γ : T → C) (t₀ : T), (τ t₀, γ t₀) = p →
            SmoothJ τ t₀ → ContDiffAt ℝ ∞ γ t₀ → ContDiffAt ℝ ∞ (fun t => σ (τ t, γ t)) t₀ := by
  obtain ⟨𝓜, h𝓜⟩ := exists_holomorphic_model (L := L) (𝒜 := 𝒜) hJ
  obtain ⟨U₁, hU₁, W, hW, s, hs0, hs⟩ := 𝓜.exists_solution hJ hrep hR hR0
  let e : AlmostComplexStructure E2 X.S × C → 𝒜.EndSpace × C := fun p => (𝒜.toEndJ p.1, p.2)
  have he : Continuous e := (𝒜.continuous_toEndJ.comp continuous_fst).prodMk continuous_snd
  have hcs : ContinuousAt s (e (J 0, c₀)) := (hs _ (mem_of_mem_nhds hU₁)).2.2.2.continuousAt
  have hcs' : Tendsto (fun p => s (e p)) (𝓝 (J 0, c₀)) (𝓝 0) := by
    have h1 := ContinuousAt.comp (g := s) hcs he.continuousAt
    have h2 : s (e (J 0, c₀)) = 0 := hs0
    have h3 := h1.tendsto
    rw [comp_apply, h2] at h3
    exact h3
  have hfst : Tendsto (fun p => (s (e p)).1) (𝓝 (J 0, c₀)) (𝓝 0) := (continuous_fst.tendsto _).comp hcs'
  have hsnd : Tendsto (fun p => (s (e p)).2) (𝓝 (J 0, c₀)) (𝓝 0) := (continuous_snd.tendsto _).comp hcs'
  have hsm : ∀ᶠ p in 𝓝 (J 0, c₀), 𝓜.Small (CRModel.ambOf (𝒜 := 𝒜) (e p, s (e p))) := by
    have h1 : Tendsto (fun p => (e p, s (e p))) (𝓝 (J 0, c₀)) (𝓝 (CRModel.basePt 𝒜 c₀)) :=
      (he.tendsto (J 0, c₀)).prodMk_nhds hcs'
    exact h1.eventually (𝓜.eventually_small c₀)
  have hin : ∀ᶠ p in 𝓝 (J 0, c₀), e p ∈ U₁ := he.continuousAt.preimage_mem_nhds hU₁
  have hall := hin.and
    (hsm.and ((hfst.eventually (𝒜.eventually_goodData L)).and
      ((hfst.eventually (𝒜.eventually_isHomeomorph_psi L)).and (hsnd.eventually hJ.eventually_nhds))))
  obtain ⟨U, hU, hUo, hU0⟩ := _root_.eventually_nhds_iff.1 hall
  refine ⟨𝓜, U, hUo, hU0, W, hW, fun p => s (e p), hs0, fun p hp => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hU p hp
  obtain ⟨-, b2, b3, b4⟩ := hs (e p) a1
  refine ⟨⟨a3, a4, a5⟩, fun i z hz h0 => h𝓜 _ _ _ a2 i z hz ?_, fun q hq h => b3 q hq h,
    ContinuousAt.comp (g := s) b4.continuousAt he.continuousAt, fun T _ _ _ τ γ t₀ ht hτ hγ => ?_⟩
  · have h1 := congrArg (fun y : 𝒜.FormSpace => (y.1 i).fn z) b2
    have h2 : (𝓜.eqn R (e p, s (e p))).1 i =
        𝓜.map ((𝒜.toEndJ p.1).1, (s (e p)).2, (s (e p)).1.1) i + (R (p.2, (s (e p)).1)).1 i := by
      have h3 := CRModel.toSpace_val (𝓜.map_mem (𝒜.toEndJ p.1) (s (e p)).2 (s (e p)).1 a2)
      change (CRModel.toSpace 𝒜 _).1 i + _ = _
      exact congrArg (· + (R (p.2, (s (e p)).1)).1 i) (congrFun h3 i)
    change (((𝓜.eqn R (e p, s (e p))).1 i).fn z) = _ at h1
    rw [h2, HolderSpace.fn_add, h0, add_zero] at h1
    exact h1.trans (HolderSpace.fn_zero z)
  · have h1 : ContDiffAt ℝ ∞ (fun t => e (τ t, γ t)) t₀ := (𝒜.contDiffAt_toEndJ hτ).prodMk hγ
    exact ContDiffAt.comp t₀ (g := s) (by rw [ht]; exact b4) h1

/-! ## 2. Smoothness in the parameter and the point -/

/-- The restriction to a compact subset of the disc. -/
def restrC (S : TopologicalSpace.Compacts ℂ) (hS : (S : Set ℂ) ⊆ Disc) : HolderSpace ℂ →L[ℝ] C(S, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun z => u.fn z, continuousOn_iff_continuous_domRestrict.1
        (u.continuousOn_fn.mono hS)⟩
      map_add' := fun u v => by ext z; exact HolderSpace.fn_add u v z
      map_smul' := fun r u => by ext z; exact HolderSpace.fn_smul r u z } 1 fun u => by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun z => u.norm_fn_le z

lemma restrC_apply (S : TopologicalSpace.Compacts ℂ) (hS : (S : Set ℂ) ⊆ Disc) (u : HolderSpace ℂ) (z : S) :
    restrC S hS u z = u.fn z := rfl

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The reading of `ψ_{u(w)}` in the disc `i`. -/
def readFam (𝒜 : DiscAtlas (J 0) Z) (L : LocalAddition E2 X.S) (u : W → 𝒜.FieldSpace) (i : 𝒜.ι)
    (w : W) (z : ℂ) : ℂ := exR L (𝒜.ψ i) (z, ((u w).1 i).1.fn z)

/-- The readings are smooth in `w` as continuous functions on compact subsets of the disc. -/
theorem exists_readFam_C0 {u : W → 𝒜.FieldSpace} {w₀ : W} (hu : ContDiffAt ℝ ∞ u w₀)
    (hg : 𝒜.GoodData L (u w₀)) (i : 𝒜.ι) (S : TopologicalSpace.Compacts ℂ) (hS : (S : Set ℂ) ⊆ Disc)
    (n : ℕ) : ∃ G : W → C(S, ℂ), ContDiffAt ℝ n G w₀ ∧
      ∀ᶠ w in 𝓝 w₀, ∀ z, G w z = readFam 𝒜 L u i w z := by
  let ι₁ : C(S, ℂ × ℂ) := ⟨fun z => ((z : ℂ), 0), by fun_prop⟩
  let ι₂ : C(S, ℂ) →L[ℝ] C(S, ℂ × ℂ) := ContinuousLinearMap.compLeftContinuous ℝ S (ContinuousLinearMap.inr ℝ ℂ ℂ)
  let P : 𝒜.FieldSpace →L[ℝ] HolderSpace ℂ := (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : 𝒜.ι => HolderSpace ℂ × HolderSpace (ℂ →L[ℝ] ℂ))
      i).comp 𝒜.FieldSpace.subtypeL)
  have h1 : ContDiffAt ℝ n (fun w => ι₁ + ι₂ (restrC S hS (P (u w)))) w₀ :=
    contDiffAt_const.add ((ι₂.comp ((restrC S hS).comp P)).contDiff.contDiffAt.comp w₀
      (hu.of_le (WithTop.coe_le_coe.2 le_top)))
  have h2 : ∀ w (z : S), (ι₁ + ι₂ (restrC S hS (P (u w)))) z = ((z : ℂ), ((u w).1 i).1.fn z) := fun w z => by
    change ((z : ℂ), (0 : ℂ)) + ((0 : ℂ), ((u w).1 i).1.fn z) = _
    simp
  obtain ⟨G, hG, hG'⟩ := exists_superposeC (Φ := exR L (𝒜.ψ i)) h1 (fun z => by
    rw [h2]
    exact (contDiffAt_exR (𝒜.smooth i) (hg i z (hS z.2)).1).of_le (WithTop.coe_le_coe.2 le_top))
  refine ⟨G, hG, ?_⟩
  filter_upwards [hG'] with w hw z
  rw [hw z, h2]; rfl

/-- The reading is of class `C¹` in the point. -/
lemma contDiffAt_readFam {u : W → 𝒜.FieldSpace} {w : W} (hg : 𝒜.GoodData L (u w)) (i : 𝒜.ι) {z : ℂ}
    (hz : ‖z‖ < 1) : ContDiffAt ℝ 1 (readFam 𝒜 L u i w) z := by
  refine contDiffAt_one_iff.2 ⟨fun z => 𝒜.tanR L i (z, ((u w).1 i).1.fn z, ((u w).1 i).2.fn z), ball 0 1,
    isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz), fun y hy => ?_, fun y hy =>
      hg.hasFDerivAt_read (mem_ball_zero_iff.1 hy)⟩
  have hn' : Disc ∈ 𝓝 y := mem_of_superset (isOpen_ball.mem_nhds hy) ball_subset_closedBall
  exact (ContinuousAt.comp (g := 𝒜.tanR L i) (f := fun z => (z, ((u w).1 i).1.fn z, ((u w).1 i).2.fn z))
      (𝒜.contDiffAt_tanR L i (hg i y (ball_subset_closedBall hy)).1).continuousAt
      (continuousAt_id.prodMk ((((u w).1 i).1.continuousOn_fn.continuousAt hn').prodMk
        (((u w).1 i).2.continuousOn_fn.continuousAt hn')))).continuousWithinAt

/-- **Smoothness of a family of solutions in the parameter and the point**, near points where the
perturbation vanishes. -/
theorem contDiffAt_read_family {τ : W → AlmostComplexStructure E2 X.S} {v : W → E} {u : W → 𝒜.FieldSpace}
    {w₀ : W} (hτ : SmoothJ τ w₀) (hv : ContDiffAt ℝ ∞ v w₀) (hu : ContDiffAt ℝ ∞ u w₀)
    (hJ : ∀ᶠ y in 𝓝 (v w₀), SmoothJ J y) (hg : ∀ᶠ w in 𝓝 w₀, 𝒜.GoodData L (u w)) {i : 𝒜.ι} {z₀ : ℂ}
    (hz₀ : ‖z₀‖ < 1)
    (hol : ∀ᶠ p in 𝓝 (w₀, z₀), 𝒜.HoloAt L (J := J) (τ p.1) (v p.1) (u p.1) i p.2) :
    ContDiffAt ℝ ∞ (fun p : W × ℂ => readFam 𝒜 L u i p.1 p.2) (w₀, z₀) := by
  have hz₀' : z₀ ∈ Disc := mem_closedBall_zero_iff.2 hz₀.le
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 hol
  set r := min (r₁ / 2) ((1 - ‖z₀‖) / 2) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by linarith)
  have hS : (discC z₀ r : Set ℂ) ⊆ Disc := fun z hz => by
    have h1 : dist z z₀ ≤ r := hz
    have h2 := norm_sub_norm_le z z₀
    rw [dist_eq_norm] at h1
    refine mem_closedBall_zero_iff.2 ?_
    have := min_le_right (r₁ / 2) ((1 - ‖z₀‖) / 2)
    linarith
  have ht := (hg.self_of_nhds i z₀ hz₀').1
  have htar : exR L (𝒜.ψ i) (z₀, ((u w₀).1 i).1.fn z₀) ∈ (𝒜.ψ i).target := exR_mem_target ht
  have hz₀t := 𝒜.closedBall_subset_target i hz₀'
  -- the family of structures of the target
  have hJJ : ∀ y ∈ (𝒜.ψ i).target, ContDiffAt ℝ ∞ (fun p : W × ℂ => readE (𝒜.ψ i) (J (v p.1)).J p.2)
      (w₀, y) := fun y hy =>
    ContDiffAt.comp (w₀, y) (g := fun p : E × ℂ => readE (𝒜.ψ i) (J p.1).J p.2)
      (f := fun p : W × ℂ => (v p.1, p.2)) (contDiffAt_readE_family (𝒜.hol i) hJ.self_of_nhds hy)
      ((ContDiffAt.comp (w₀, y) (g := v) hv contDiffAt_fst).prodMk contDiffAt_snd)
  have hslice : ∀ (κ : W → AlmostComplexStructure E2 X.S) (y : ℂ), y ∈ (𝒜.ψ i).target →
      ∀ᶠ p in 𝓝 (w₀, y), ContDiffAt ℝ ∞ (fun z => readE (𝒜.ψ i) (κ p.1).J z) p.2 := fun κ y hy => by
    filter_upwards [(continuousAt_snd (p := (w₀, y))).eventually ((𝒜.ψ i).open_target.mem_nhds hy)] with p hp
    exact (SmoothField.contDiffOn (A := (κ p.1).J) (κ p.1).smooth (𝒜.smooth i)).contDiffAt
      ((𝒜.ψ i).open_target.mem_nhds hp)
  have hsq : ∀ (κ : W → AlmostComplexStructure E2 X.S) (y : ℂ), y ∈ (𝒜.ψ i).target →
      ∀ᶠ p : W × ℂ in 𝓝 (w₀, y), ∀ a, readE (𝒜.ψ i) (κ p.1).J p.2 (readE (𝒜.ψ i) (κ p.1).J p.2 a) = -a :=
    fun κ y hy => by
      filter_upwards [(continuousAt_snd (p := (w₀, y))).eventually ((𝒜.ψ i).open_target.mem_nhds hy)] with p hp a
      exact readE_sq (𝒜.smooth i) hp a
  refine contDiffAt_infty.2 fun n => ?_
  obtain ⟨G, hG, hG'⟩ := exists_readFam_C0 hu hg.self_of_nhds i (discC z₀ r) hS n
  refine contDiffAt_joint n (k := fun p => readE (𝒜.ψ i) (τ p.1).J p.2)
    (J := fun p => readE (𝒜.ψ i) (J (v p.1)).J p.2) (f := readFam 𝒜 L u i) hr0
    (contDiffAt_readE_family (J := τ) (𝒜.hol i) hτ hz₀t) (hslice τ z₀ hz₀t) (hsq τ z₀ hz₀t)
    (hJJ _ htar) (hslice (fun w => J (v w)) _ htar) (hsq (fun w => J (v w)) _ htar) hG hG' ?_
  filter_upwards [hg, ball_mem_nhds w₀ hr₁] with w hw hwr z hz
  have hz1 : ‖z‖ < 1 := by
    have h1 : dist z z₀ < r := hz
    have h2 := norm_sub_norm_le z z₀
    rw [dist_eq_norm] at h1
    have := min_le_right (r₁ / 2) ((1 - ‖z₀‖) / 2)
    linarith
  refine ⟨contDiffAt_readFam hw i hz1, fun a => ?_⟩
  have h1 := hball (w, z) (mem_ball.2 (max_lt hwr ((mem_ball.1 hz).trans_le
    ((min_le_left _ _).trans (by linarith)))))
  have h2 : HasFDerivAt (readFam 𝒜 L u i w) _ z := hw.hasFDerivAt_read (i := i) hz1
  rw [h2.fderiv]
  exact congrArg (fun S : ℂ →L[ℝ] ℂ => S a) h1

/-- **Smoothness of `(w, x) ↦ ψ_{u(w)}(x)`** near points where the perturbation vanishes. -/
theorem contMDiffAt_psi_family {τ : W → AlmostComplexStructure E2 X.S} {v : W → E} {u : W → 𝒜.FieldSpace}
    {w₀ : W} (hτ : SmoothJ τ w₀) (hv : ContDiffAt ℝ ∞ v w₀) (hu : ContDiffAt ℝ ∞ u w₀)
    (hJ : ∀ᶠ y in 𝓝 (v w₀), SmoothJ J y) (hg : ∀ᶠ w in 𝓝 w₀, 𝒜.GoodData L (u w)) {i : 𝒜.ι} {x₀ : X.S}
    (hx : x₀ ∈ (𝒜.ψ i).source) (hd : ‖𝒜.ψ i x₀‖ < 1)
    (hol : ∀ᶠ p in 𝓝 (w₀, 𝒜.ψ i x₀), 𝒜.HoloAt L (J := J) (τ p.1) (v p.1) (u p.1) i p.2) :
    ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun p : W × X.S => 𝒜.psi L (u p.1) p.2) (w₀, x₀) := by
  have h1 := contDiffAt_read_family (L := L) hτ hv hu hJ hg hd hol
  have h2 : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, W × ℂ) ∞ (fun p : W × X.S => (p.1, 𝒜.ψ i p.2)) (w₀, x₀) :=
    contMDiffAt_fst.prodMk_space (ContMDiffAt.comp (w₀, x₀) ((𝒜.smooth i).smooth _ hx) contMDiffAt_snd)
  have h3 : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞
      (fun p : W × X.S => readFam 𝒜 L u i p.1 (𝒜.ψ i p.2)) (w₀, x₀) :=
    ContMDiffAt.comp (w₀, x₀) (g := fun q : W × ℂ => readFam 𝒜 L u i q.1 q.2) h1.contMDiffAt h2
  have hdom := (hg.self_of_nhds i _ (mem_closedBall_zero_iff.2 hd.le)).1
  have h4 : ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun p : W × X.S => (𝒜.ψ i).symm (readFam 𝒜 L u i p.1 (𝒜.ψ i p.2))) (w₀, x₀) :=
    ContMDiffAt.comp (w₀, x₀) (g := (𝒜.ψ i).symm) ((𝒜.smooth i).smooth_symm _ (exR_mem_target hdom)) h3
  refine h4.congr_of_eventuallyEq ?_
  have hn1 : ∀ᶠ x in 𝓝 x₀, x ∈ (𝒜.ψ i).source := (𝒜.ψ i).open_source.mem_nhds hx
  have hn2 : ∀ᶠ x in 𝓝 x₀, 𝒜.ψ i x ∈ Disc := ((𝒜.ψ i).continuousAt hx).preimage_mem_nhds
      (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hd)) ball_subset_closedBall)
  have hn := hn1.and hn2
  filter_upwards [(continuousAt_fst (p := (w₀, x₀))).eventually hg,
    (continuousAt_snd (p := (w₀, x₀))).eventually hn] with p hp hpx
  obtain ⟨h5, h6⟩ := hp.read hpx.1 hpx.2
  change _ = (𝒜.ψ i).symm (exR L (𝒜.ψ i) (𝒜.ψ i p.2, ((u p.1).1 i).1.fn (𝒜.ψ i p.2)))
  rw [← h6, (𝒜.ψ i).left_inv h5]

/-! ## 3. Surfaces of a fixed type -/

/-- **An effective family represents `H¹`**: if `∂̄` is injective on the fields which vanish on `Z` and the
Kodaira–Spencer differential at `v = 0` is bijective, then `e ↦ -½ i DJ(0)e` represents `H¹`. -/
theorem represents_ksHalf (hker : ∀ V ∈ Gamma0 Z, IsDbar (J 0) V (0 : Omega01 (J 0)).val → V = 0)
    (h : SmoothJ J 0) (hks : Bijective (ks J Z h)) : Represents Z (ksHalf J h) := by
  have hc : (-(Complex.I / 2) : ℂ) ≠ 0 := by simp
  refine ⟨hker, fun e he => ?_, fun A => ?_⟩
  · have h1 : KSfield J h e ∈ imDbar (J 0) Z := ((imDbar (J 0) Z).smul_mem_iff hc).1 he
    refine hks.1 (?_ : ks J Z h e = ks J Z h 0)
    rw [map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).2 h1
  · obtain ⟨e, he⟩ := hks.2 (H1.mk (J 0) Z ((-(Complex.I / 2) : ℂ)⁻¹ • A))
    refine ⟨e, ?_⟩
    have h1 : (-(Complex.I / 2) : ℂ)⁻¹ • A - KSfield J h e ∈ imDbar (J 0) Z :=
      (Submodule.Quotient.eq _).1 he.symm
    have h2 := (imDbar (J 0) Z).smul_mem (-(Complex.I / 2) : ℂ) h1
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hc, one_smul] at h2
    exact h2

variable (X) in
/-- A local addition on the surface. -/
theorem nonempty_localAddition : Nonempty (LocalAddition E2 X.S) := by
  classical
  obtain ⟨g, -⟩ := exists_metric_isFlatOver (E := E2) (Q := X.S) ∅ (fun q => chartAt E2 q)
    (by simp) (by simp) (by simp) 1
  obtain ⟨L, -⟩ := exists_localAddition (E := E2) (Q := X.S) ∅ (fun q => chartAt E2 q)
    (by simp) (by simp) (by simp) g 1 1
  exact ⟨L⟩

/-- **Isomorphisms for a fixed nodal type.**  Let `J(v)` be a smooth family of structures whose derivative
at `v = 0` represents `H¹`.  There are an open neighbourhood `U` of `J(0)`, a map `ν : U → E` and maps
`F_k : S → S` such that `ν(J(0)) = 0`, `F_{J(0)} = id`, and `F_k` is a biholomorphic map
`(S, k) → (S, J(ν(k)))` which fixes the special points; `ν` is continuous, and along smooth families of
structures `ν(k)` and `F_k(x)` are smooth. -/
theorem exists_isomorphisms_fixedType [Nonempty X.S] (hZ : Z.Finite)
    (hJ : ∀ᶠ v in 𝓝 (0 : E), SmoothJ J v) (hrep : Represents Z (ksHalf J hJ.self_of_nhds)) :
    ∃ U : Set (AlmostComplexStructure E2 X.S), IsOpen U ∧ J 0 ∈ U ∧
      ∃ (ν : AlmostComplexStructure E2 X.S → E) (F : AlmostComplexStructure E2 X.S → X.S → X.S),
        ν (J 0) = 0 ∧ (∀ x, F (J 0) x = x) ∧ ∀ k ∈ U,
          (∃ H : X.S ≃ₜ X.S, (∀ x, H x = F k x) ∧ (∀ x, HolMapAt (withJ X k) (withJ X (J (ν k))) H x) ∧
            ∀ x, HolMapAt (withJ X (J (ν k))) (withJ X k) H.symm x) ∧
          (∀ x ∈ Z, F k x = x) ∧ (∀ᶠ v in 𝓝 (ν k), SmoothJ J v) ∧ ContinuousAt ν k ∧
          ∀ (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
            (τ : T → AlmostComplexStructure E2 X.S) (t₀ : T), τ t₀ = k → SmoothJ τ t₀ →
            ContDiffAt ℝ ∞ (fun t => ν (τ t)) t₀ ∧ ∀ x, ContMDiffAt (𝓘(ℝ, T).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
              (fun p : T × X.S => F (τ p.1) p.2) (t₀, x) := by
  obtain ⟨𝒜⟩ := exists_discAtlas (J 0) hZ
  obtain ⟨L⟩ := nonempty_localAddition X
  obtain ⟨𝓜, U, hUo, hU0, W, hW, σ, hσ0, hσ⟩ := exists_solution_family (L := L) (𝒜 := 𝒜) (C := ℝ)
    (fun _ => 0) hJ hrep (c₀ := 0) (Eventually.of_forall fun _ => contDiffAt_const)
    (Eventually.of_forall fun _ => rfl)
  have hhol : ∀ k, (k, (0 : ℝ)) ∈ U → ∀ i, ∀ z ∈ Disc,
      𝒜.HoloAt L (J := J) k (σ (k, 0)).2 (σ (k, 0)).1 i z := fun k hk i z hz =>
    (hσ _ hk).2.1 i z hz (HolderSpace.fn_zero z)
  have hincl : Continuous fun k : AlmostComplexStructure E2 X.S => (k, (0 : ℝ)) := by fun_prop
  refine ⟨{k | (k, (0 : ℝ)) ∈ U}, hUo.preimage hincl, hU0, fun k => (σ (k, 0)).2,
    fun k => 𝒜.psi L (σ (k, 0)).1, by dsimp only; rw [hσ0]; rfl, fun x => ?_, fun k hk => ?_⟩
  · dsimp only
    rw [hσ0]
    change L.ex ⟨x, 𝒜.vecAt x 0⟩ = x
    rw [map_zero]; exact L.ex_zero x
  obtain ⟨⟨hg, hh, hsm⟩, -, -, hc, hsmooth⟩ := hσ _ hk
  have hH : ∀ x, HolMapAt (withJ X k) (withJ X (J (σ (k, 0)).2)) (𝒜.psi L (σ (k, 0)).1) x := fun x =>
    holMapAt_of_hasMFDerivAt hg.continuous.continuousAt (Eventually.of_forall fun y => by
      obtain ⟨i, hy, hyd⟩ := 𝒜.cover y
      exact (hhol k hk i _ (mem_closedBall_zero_iff.2 hyd.le)).exists_mfderiv hg hy hyd)
  refine ⟨⟨hh.homeomorph, fun x => rfl, hH, fun x => holMapAt_symm (X := withJ X k)
    (X' := withJ X (J (σ (k, 0)).2)) hh.homeomorph hH (fun x => hg.injective_mfderiv x) x⟩,
    fun x hx => 𝒜.psi_eq_self _ hx, hsm, ?_, fun T _ _ _ τ t₀ ht hτ => ?_⟩
  · exact (ContinuousAt.comp (g := σ) (f := fun k : AlmostComplexStructure E2 X.S => (k, (0 : ℝ))) hc
      hincl.continuousAt).snd
  · have h1 := hsmooth T τ (fun _ => 0) t₀ (by rw [ht]) hτ contDiffAt_const
    have hU' : ∀ᶠ t in 𝓝 t₀, (τ t, (0 : ℝ)) ∈ U :=
      (hincl.continuousAt.comp hτ.continuousAt).eventually (hUo.mem_nhds (by
        change (τ t₀, (0 : ℝ)) ∈ U; rw [ht]; exact hk))
    refine ⟨h1.snd, fun x => ?_⟩
    obtain ⟨i, hx, hxd⟩ := 𝒜.cover x
    refine contMDiffAt_psi_family (i := i) hτ h1.snd h1.fst (by rw [ht]; exact hsm)
      (hU'.mono fun t ht => (hσ _ ht).1.1) hx hxd ?_
    have hn : ∀ᶠ z in 𝓝 (𝒜.ψ i x), z ∈ Disc :=
      mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxd)) ball_subset_closedBall
    filter_upwards [(continuousAt_fst (p := (t₀, 𝒜.ψ i x))).eventually hU',
      (continuousAt_snd (p := (t₀, 𝒜.ψ i x))).eventually hn] with p hp1 hp2
    exact hhol _ hp1 i _ hp2

end GWMemoir.General
