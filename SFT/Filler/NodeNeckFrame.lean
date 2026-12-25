import SFT.Filler.NeckLocalPar
import SFT.Filler.GluedLinearizationCases
import SFT.Fredholm.LoopPairs

/-!
# The frames at a node

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3–§4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11.

`J(p, x)` is a smooth family of endomorphisms of `ℝ × ℝ^ι` with `J² = -1` near `(0, b(0))`, and `b(p)` is the value at the node.

* `twist`, `exists_inverse`: `G(p) = ½ (1 - J(p, b(p)) J(0, b(0)))` satisfies `J(p, b(p)) G(p) = G(p) J(0, b(0))`, and it is invertible for `p` near `0`.
* **`exists_neckFrame_node`**: the frames at the two ends; the asymptotic constants are all vectors, `S = 0`, the weights are bounded by `2π`.
* **`exists_localPar_node`**: the uniform local parametrix of the filled operators `𝓛_v` at a node, on every level, for all weights `δ_m < 2π`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.General SFT.Fredholm
open GWMemoir.Neck (IsCutoff glTwist glLength)
open SFT.Orbit (vecE CRData)
open SFT.Node

noncomputable section

namespace SFT.Filler

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## 1. The frame -/

section Inverse

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- `½ (1 - M M₀)`. -/
def twist (M₀ M : V →L[ℝ] V) : V →L[ℝ] V := (1 / 2 : ℝ) • (1 - M.comp M₀)

lemma twist_comm {M₀ M : V →L[ℝ] V} (h₀ : ∀ v, M₀ (M₀ v) = -v) (h : ∀ v, M (M v) = -v) (v : V) : M (twist M₀ M v) = twist M₀ M (M₀ v) := by
  simp only [twist, smul_apply, sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, map_smul, map_sub, h, h₀, map_neg]
  module

lemma twist_self {M₀ : V →L[ℝ] V} (h₀ : ∀ v, M₀ (M₀ v) = -v) : twist M₀ M₀ = 1 := by
  ext v
  simp only [twist, smul_apply, sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, h₀]
  module

/-- **A smooth family of endomorphisms which is `1` at `0` has a smooth family of inverses near `0`**, which is defined for all parameters. -/
theorem exists_inverse {G : P → V →L[ℝ] V} (hG : ContDiff ℝ ∞ G) (h1 : G 0 = 1) :
    ∃ L : P → V →L[ℝ] V, ContDiff ℝ ∞ L ∧ ∃ s > 0, ∀ p, ‖p‖ ≤ s → (∀ v, L p (G p v) = v) ∧ ∀ v, G p (L p v) = v := by
  have hU : ∀ᶠ p in 𝓝 (0 : P), IsUnit (G p) := by
    have h2 := (Units.isOpen (R := V →L[ℝ] V)).mem_nhds (show IsUnit (G 0) by rw [h1]; exact isUnit_one)
    exact hG.continuous.continuousAt h2
  obtain ⟨t, ht, hU'⟩ := Metric.eventually_nhds_iff.1 hU
  let f : ContDiffBump (0 : P) := ⟨t / 4, t / 2, by positivity, by linarith⟩
  have hs : ∀ p : P, ‖p‖ < t → IsUnit (G p) := fun p hp => hU' (by rwa [dist_zero_right])
  refine ⟨fun p => f p • Ring.inverse (G p), contDiff_iff_contDiffAt.2 fun p => ?_, t / 4, by positivity, fun p hp => ?_⟩
  · by_cases hp : ‖p‖ < t
    · obtain ⟨u, hu⟩ := hs p hp
      have h3 : ContDiffAt ℝ ∞ (Ring.inverse : (V →L[ℝ] V) → _) (G p) := by rw [← hu]; exact contDiffAt_ringInverse ℝ u
      exact f.contDiff.contDiffAt.smul (h3.comp p hG.contDiffAt)
    · have h3 : (fun p => f p • Ring.inverse (G p)) =ᶠ[𝓝 p] fun _ => 0 := by
        have h4 : ∀ᶠ q : P in 𝓝 p, t / 2 < ‖q‖ := (continuous_norm.tendsto p).eventually (lt_mem_nhds (by linarith [not_lt.1 hp]))
        filter_upwards [h4] with q hq
        rw [f.zero_of_le_dist (by rw [dist_zero_right]; exact hq.le), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq h3
  · have h2 := hs p (by linarith)
    have h3 : f p = 1 := f.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hp)
    simp only [h3, one_smul]
    exact ⟨fun v => congrArg (fun A : V →L[ℝ] V => A v) (Ring.inverse_mul_cancel _ h2), fun v => congrArg (fun A : V →L[ℝ] V => A v) (Ring.mul_inverse_cancel _ h2)⟩

end Inverse

/-! ## 2. The frames at the two ends -/

variable {J : P × (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hJ : ContDiff ℝ ∞ J) {b : P → ι → ℝ} (hb : ContDiff ℝ ∞ b)
  {a : P → ℂ} {O : Set P} (hO : IsOpen O) (ha : ContDiffOn ℝ ∞ a O) (ha4 : ∀ p ∈ O, ‖a p‖ < 1 / 4)

lemma sum_single_smul (z : SFT.Orbit.Tgt ι) : ∑ j, (vecE ι).symm z j • vecE ι (Pi.single j 1) = z := by
  have h : ∀ x : Option ι → ℝ, ∑ j, x j • (Pi.single j (1 : ℝ) : Option ι → ℝ) = x := fun x => by
    funext i
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  simp only [← map_smul]
  rw [← map_sum, h, ContinuousLinearEquiv.apply_symm_apply]

include hJ hb in
/-- **The frames at a node.** -/
theorem exists_neckFrame_node (hJ2 : ∀ᶠ x in 𝓝 ((0 : P), b 0), ∀ v, J x (J x v) = -v) :
    ∃ K ∈ 𝓝 (0 : P), IsCompact K ∧ ∃ Φ : NeckFrame P (SFT.Orbit.Tgt ι) (SFT.Orbit.Tgt ι) K, Φ.gap = 2 * Real.pi ∧
      IsNeckFrame (neck hJ hb hO ha ha4) (crData hJ hb) (crData hJ hb) Φ := by
  set J₀ := J (0, b 0) with hJ₀
  have h0 : ∀ v, J₀ (J₀ v) = -v := hJ2.self_of_nhds
  let g : P → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι := fun p => twist J₀ (J (p, b p))
  have hg : ContDiff ℝ ∞ g := (contDiff_const.sub ((hJ.comp (contDiff_id.prodMk hb)).clm_comp contDiff_const)).const_smul _
  obtain ⟨L, hL, s, hs, h1⟩ := exists_inverse hg (twist_self h0)
  -- the radius
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 hJ2
  obtain ⟨s', hs', h3⟩ := Metric.eventually_nhds_iff.1 ((hb.continuous.tendsto (0 : P)).eventually (Metric.ball_mem_nhds (b 0) (half_pos hε)))
  set t := min s (min (s' / 2) (ε / 2)) with ht
  have ht0 : 0 < t := by positivity
  have sq : ∀ p ∈ Metric.closedBall (0 : P) t, ∀ z : ι → ℝ, ‖z‖ < ε / 2 → ∀ u, J (p, b p + z) (J (p, b p + z) u) = -u := fun p hp z hz => by
    have hp' := mem_closedBall_zero_iff.1 hp
    refine h2 ?_
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_zero_right]; exact (hp'.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hε)
    · have h4 : dist (b p) (b 0) < ε / 2 := h3 (by rw [dist_zero_right]; exact (hp'.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hs'))
      calc dist (b p + z) (b 0) ≤ dist (b p + z) (b p) + dist (b p) (b 0) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using hz) h4
        _ = ε := by ring
  have hLG : ∀ p ∈ Metric.closedBall (0 : P) t, (∀ v, L p (g p v) = v) ∧ ∀ v, g p (L p v) = v := fun p hp => h1 p ((mem_closedBall_zero_iff.1 hp).trans (min_le_left _ _))
  have hJg : ∀ p ∈ Metric.closedBall (0 : P) t, ∀ u, J (p, b p) (g p u) = g p (J₀ u) := fun p hp => by
    refine twist_comm h0 fun v => ?_
    have := sq p hp 0 (by simpa using half_pos hε) v
    rwa [add_zero] at this
  have dconst : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : P → V} (_ : ContDiff ℝ ∞ f) (p : P) (t : ℝ), fderiv ℝ (fun x : P × ℝ => f x.1) (p, t) (0, 1) = 0 := fun {V} _ _ f hf p t => by
    have h4 := (hf.differentiable (by simp) p).hasFDerivAt.comp (p, t) (hasFDerivAt_fst (𝕜 := ℝ) (E := P) (F := ℝ))
    rw [show fderiv ℝ (fun x : P × ℝ => f x.1) (p, t) = _ from h4.fderiv]
    simp
  let A : EndFrame P (SFT.Orbit.Tgt ι) (SFT.Orbit.Tgt ι) (Metric.closedBall 0 t) J₀ :=
    { J := fun x => J (x.1, x.2.2)
      q := fun x => (0, b x.1)
      G := fun x => g x.1
      L := fun x => L x.1
      J₁ := fun _ => J₀
      S := fun _ _ => 0
      smooth_J := hJ.comp (contDiff_fst.prodMk contDiff_snd.snd)
      smooth_q := contDiff_const.prodMk (hb.comp contDiff_fst)
      smooth_G := hg.comp contDiff_fst
      smooth_L := hL.comp contDiff_fst
      per_q := fun _ _ => rfl
      per_G := fun _ _ => rfl
      per_L := fun _ _ => rfl
      L_G := fun p hp _ => (hLG p hp).1
      G_L := fun p hp _ => (hLG p hp).2
      J_eq := fun p hp _ => hJg p hp
      S_eq := fun p _ t' u => by
        rw [dconst hg, dconst (f := fun p => ((0 : ℝ), b p)) (contDiff_const.prodMk hb), zero_apply, map_zero, map_zero, map_zero, add_zero]
      ε := ε / 2
      ε_pos := half_pos hε
      sq := fun p hp _ z hz => sq p hp z.2 ((norm_snd_le z).trans_lt hz)
      close := fun _ _ => by rw [sub_self, ContinuousLinearMap.zero_comp, norm_zero]; norm_num }
  let Φ : NeckFrame P (SFT.Orbit.Tgt ι) (SFT.Orbit.Tgt ι) (Metric.closedBall 0 t) :=
    { J₀ := J₀
      pr := 1
      gap := 2 * Real.pi
      loops := {fun _ => 0}
      cls := loopClass_zero h0
      side := fun _ => A
      S_mem := fun _ _ _ => rfl
      comm := fun _ _ _ _ _ => by change (0 : SFT.Orbit.Tgt ι) = J₀ (J₀ 0); rw [map_zero, map_zero]
      J₁_pr := fun _ _ _ _ => rfl
      W := fun _ _ => 1
      smooth_W := fun _ => contDiff_const
      per_W := fun _ _ _ => rfl
      int_W := fun _ _ _ v _ => by simp }
  refine ⟨_, Metric.closedBall_mem_nhds _ ht0, isCompact_closedBall _ _, Φ, rfl, ?_⟩
  have aJ : ∀ p t z, act (neck hJ hb hO ha ha4).Jx p t z = J (p, b p) z := fun p t z => by
    change vecE ι ((crMatJ (crData hJ hb)).app p t ((vecE ι).symm z)) = _
    rw [Fredholm.app_crMatJ, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]; rfl
  have aS : ∀ p t z, act (neck hJ hb hO ha ha4).Sx p t z = 0 := fun p t z => by
    have h4 : (neck hJ hb hO ha ha4).Sx.app p t ((vecE ι).symm z) = 0 := funext fun i => Finset.sum_eq_zero fun j _ => zero_mul _
    rw [act, h4, map_zero]
  have aY : ∀ p t x, (neck hJ hb hO ha ha4).Yx.app p t x = x := fun p t x => funext fun i => by
    change ∑ j, (1 : Matrix (Option ι) (Option ι) ℝ) i j * x j = x i
    simp [Matrix.one_apply]
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun p hp t' u => (aJ _ _ _).trans (hJg p hp u), fun p hp t' u => ?_, fun p hp => ?_, fun p hp _ _ => ?_⟩
  · have h4 : (Φ.side true).Gt (p, t') = 0 := dconst hg p t'
    rw [h4, aS, zero_apply, add_zero, act, map_zero]
    have h5 : (neck hJ hb hO ha ha4).Jx.app p t' 0 = 0 := funext fun i => Finset.sum_eq_zero fun j _ => mul_zero _
    rw [h5, map_zero]
    exact (map_zero ((Φ.side true).G (p, t'))).symm
  · refine ⟨fun j => L p (vecE ι (Pi.single j 1)), fun j => rfl, fun j t' => ?_, fun t' u => ?_⟩
    · refine Eq.trans ?_ ((hLG p hp).2 _).symm
      refine congrArg (vecE ι) (funext fun i => ?_)
      change (1 : Matrix (Option ι) (Option ι) ℝ) i j = (Pi.single j (1 : ℝ) : Option ι → ℝ) i
      rw [Matrix.one_apply, Pi.single_apply]
    · simp only [aY]
      refine ((hLG p hp).1 u).symm.trans ?_
      conv_lhs => rw [← sum_single_smul (g p u), map_sum]
      simp only [map_smul]; rfl
  · exact ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => (neg_zero (G := SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι)).symm⟩, fun _ => rfl⟩

/-! ## 3. The local parametrix -/

variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The filled operators at a node have a uniform local parametrix**, on every level `m`, for all weights `δ_m < 2π`, at every smooth `h₀`: `J² = -1` near `(0, b(0))`, and `a` is any smooth
gluing parameter with `a(0) = 0`. -/
theorem exists_localPar_node (hJ2 : ∀ᶠ x in 𝓝 ((0 : P), b 0), ∀ v, J x (J x v) = -v) (h2 : ∀ m, δ m < 2 * Real.pi)
    {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) (hO0 : (0 : P) ∈ O) (ha0 : a 0 = 0) (m : ℕ) :
    ∃ σ₀ : ℝ, 0 ≤ σ₀ ∧ ∀ σ, σ₀ ≤ σ → ∀ (c : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m)
      (c' : (pairSc ℓ δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m), IsCutOp σ c → IsCutOp σ c' →
      Nonempty (LocalPar (fun v : ↥((neck hJ hb hO ha ha4).D ∩ (neck hJ hb hO ha ha4).C) => linFill (neck hJ hb hO ha ha4) (crData hJ hb) (crData hJ hb) hℓ δ h0 hmono hβ hh v)
        ⟨0, hO0, mem_univ _⟩ m (fun _ => c) fun _ => c') := by
  obtain ⟨K, hK0, hK, Φ, hg, hN⟩ := exists_neckFrame_node hJ hb hO ha ha4 hJ2
  exact exists_localPar_linFill hN (isCRNeck_node hJ hb hO ha ha4) hK hK0 ⟨hO0, mem_univ _⟩ ha0 hℓ δ h0 hmono (fun m => by rw [hg]; exact h2 m) hβ hh m

/-- **An example**: the node in `ℝ × ℝ` with `J(r, x) = (-x, r)`, `a(p) = p`, at `h₀ = 0`. -/
example := fun m => exists_localPar_node (P := ℂ) (ι := Fin 1) (J := fun _ => exJ) contDiff_const (b := fun _ => 0) contDiff_const Metric.isOpen_ball (a := id) contDiffOn_id
  (fun p (hp : p ∈ Metric.ball (0 : ℂ) (1 / 4)) => mem_ball_zero_iff.1 hp) hℓ exδ_pos exδ_mono hβ (Eventually.of_forall fun _ => exJ_sq) exδ_lt (h₀ := 0) (fun _ => ⟨0, map_zero _⟩)
  (Metric.mem_ball_self (by norm_num)) rfl m

end SFT.Filler
