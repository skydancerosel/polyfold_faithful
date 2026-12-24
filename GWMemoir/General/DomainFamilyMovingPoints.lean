import GWMemoir.General.DomainFamilyDiscMaps
import GWMemoir.General.DeformationAtlas

/-!
# Moving points on a surface

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, pp. 26–28: tools for Theorem 2.19, where the marked points of the source surfaces move.

## Main results

* `exists_translation_family`: diffeomorphisms of the plane which carry `0` to `a`.
* **`exists_moving_points`**: diffeomorphisms `Φ_a` of a surface which carry finitely many points `s_i` to the
  points with the coordinates `a_i`, and are the identity near a given closed set.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
open scoped Manifold ContDiff Topology
open Set Function Filter Metric
noncomputable section
namespace GWMemoir.General

/-- **Diffeomorphisms of the plane which move the origin to `a`**, for small `a`, and are the identity for `|z| ≥ 1`. -/
lemma exists_translation_family : ∃ E : ℂ → ℂ ≃ₜ ℂ, (∀ a, ContDiff ℝ ∞ (E a)) ∧ (∀ a, ContDiff ℝ ∞ (E a).symm) ∧
    (∀ a z, 1 ≤ ‖z‖ → E a z = z) ∧ (∀ z, E 0 z = z) ∧
      ∀ᶠ a in 𝓝 (0 : ℂ), E a 0 = a ∧ ∀ z, ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => E q.1 q.2) (a, z) := by
  let β : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hg : ContDiff ℝ ∞ fun q : ℂ × ℂ => (β q.2 : ℝ) • q.1 := (β.contDiff.comp contDiff_snd).smul contDiff_fst
  obtain ⟨E, h1, h2, h3, h4⟩ := exists_homeomorph_family hg (p₀ := 0) (fun z => smul_zero _) fun p z hz => by
    have : β z = 0 := β.zero_of_le_dist (by rw [dist_zero_right]; change (1 / 2 : ℝ) ≤ _; linarith)
    dsimp only
    rw [this, zero_smul]
  refine ⟨E, h2, h3, h4, fun z => ?_, ?_⟩
  · rw [h1.self_of_nhds, smul_zero, add_zero]
  · filter_upwards [h1, eventually_eventually_nhds.2 h1] with a a1 a2
    refine ⟨?_, fun z => ?_⟩
    · have : β 0 = 1 := β.one_of_mem_closedBall (mem_closedBall_self (by change (0 : ℝ) ≤ 1 / 4; norm_num))
      rw [a1, this, one_smul, zero_add]
    · refine (contDiff_snd.add hg).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(continuousAt_fst (p := (a, z))).eventually a2] with q hq using hq q.2

/-- **Moving finitely many points of a surface**, away from a closed set `A`. -/
theorem exists_moving_points {m : ℕ} (Y : NodalSurface m) {ι : Type} [Fintype ι] (s : ι → Y.S) (hs : Injective s)
    (A : Set Y.S) (hA : IsClosed A) (hsA : ∀ i, s i ∉ A) : ∃ (φ : ι → OpenPartialHomeomorph Y.S ℂ)
    (Φ : (ι → ℂ) → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) Y.S Y.S ∞), (∀ i, SmoothChart (φ i) ∧ s i ∈ (φ i).source ∧ φ i (s i) = 0) ∧
    (∀ a, ∀ p ∈ A, ∀ᶠ p' in 𝓝 p, Φ a p' = p') ∧ (∀ p, Φ 0 p = p) ∧
    ∀ᶠ a in 𝓝 0, (∀ i, Φ a (s i) = (φ i).symm (a i)) ∧
      ∀ p, ContMDiffAt (𝓘(ℝ, ι → ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : (ι → ℂ) × Y.S => Φ z.1 z.2) (a, p) := by
  obtain ⟨U, hU, hUd⟩ := (finite_range s).t2_separation
  choose φ hφ hm h0 ht hsub using fun i => exists_centredDisc Y.j (s i)
    (W := U (s i) ∩ Aᶜ) (((hU (s i)).2.inter hA.isOpen_compl).mem_nhds ⟨(hU (s i)).1, hsA i⟩)
  have hd : DisjointDiscs φ := by
    refine ⟨fun i => (closedBall_subset_closedBall one_le_two).trans (ht i), fun i j p hi _ hj _ => ?_⟩
    by_contra hij
    exact disjoint_left.1 (hUd (mem_range_self i) (mem_range_self j) (hs.ne hij)) (hsub i hi).1 (hsub j hj).1
  obtain ⟨E, e1, e2, e3, e4, e5⟩ := exists_translation_family
  let Φ : (ι → ℂ) → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) Y.S Y.S ∞ := fun a =>
    discDiffeo hd (fun i => (hφ i).smoothChart) (fun i => E (a i)) (fun i => e3 (a i)) (fun i => e1 (a i)) fun i => e2 (a i)
  have hΦ : ∀ a p, Φ a p = discsMap φ (fun i => E (a i)) p := fun a p => rfl
  refine ⟨φ, Φ, fun i => ⟨(hφ i).smoothChart, hm i, h0 i⟩, fun a p hp => ?_, fun p => ?_, ?_⟩
  · filter_upwards [eventually_discsMap_off hd fun i h => (hsub i h.1).2 hp] with q hq using hq (fun i => E (a i))
  · rw [hΦ]
    by_cases hp : ∃ i, p ∈ (φ i).source ∧ ‖φ i p‖ ≤ 1
    · obtain ⟨i, h1, h2⟩ := hp
      rw [discsMap_of_mem hd _ h1 h2]
      change (φ i).symm (E 0 (φ i p)) = p
      rw [e4, (φ i).left_inv h1]
    · push Not at hp
      exact discsMap_of_notMem _ fun i h => absurd h.2 (not_le.2 (hp i h.1))
  · have h1 : ∀ᶠ a in 𝓝 (0 : ι → ℂ), ∀ i, E (a i) 0 = a i ∧
        ∀ z, ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => E q.1 q.2) (a i, z) :=
      eventually_all.2 fun i => ((continuous_apply i).tendsto (0 : ι → ℂ)).eventually e5
    filter_upwards [h1] with a ha
    refine ⟨fun i => ?_, fun p => ?_⟩
    · rw [hΦ, discsMap_of_mem hd _ (hm i) (by rw [h0, norm_zero]; exact zero_le_one), h0, (ha i).1]
    · refine contMDiffAt_discsMap (P := ι → ℂ) hd (fun i => (hφ i).smoothChart) (e := fun a i => E (a i))
        (fun a i => e3 (a i)) (fun a i z => norm_le_of_support (e3 (a i))) (fun i z => ?_) p
      exact ContDiffAt.comp (a, z) (g := fun q : ℂ × ℂ => E q.1 q.2) (f := fun q : (ι → ℂ) × ℂ => (q.1 i, q.2))
        ((ha i).2 z) (by fun_prop)

end GWMemoir.General
