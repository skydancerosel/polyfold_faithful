import GWMemoir.General.DomainFamilyPullback
import GWMemoir.General.DomainFamilyHomeomorphism
import GWMemoir.General.GluedFamily

/-!
# Families of diffeomorphisms supported in discs

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, pp. 19–20 and 26–28: tools for the freezing of gluing parameters.

## Main results

* **`exists_homeomorph_family`**: a smooth family `z ↦ z + g(p, z)`, `g(p₀, ·) = 0`, `g(p, z) = 0` for
  `|z| ≥ 1`, consists of diffeomorphisms of `ℂ` for `p` near `p₀`.
* `discsMap`, **`discDiffeo`**: the diffeomorphism of a surface given by diffeomorphisms of finitely many
  disjoint discs; `contMDiffAt_discDiffeo`: families.
* `contMDiffAt_symm_family`: the inverses of a smooth family of diffeomorphisms.
* `twistMap`: the map `w ↦ w exp(χ(|w|) ℓ)`, with `χ = 0` for `|w| ≥ 1`, `χ = 1` for `|w| ≤ r`, and
  **`twistMap_mul`**: `w w' = c`, `|c| = r`, implies `T(w) T(w') = c exp(ℓ)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

/-! ## 1. Diffeomorphisms of the plane -/

section Plane

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Diffeomorphisms of the plane close to the identity.** -/
theorem exists_homeomorph_family {g : P × ℂ → ℂ} (hg : ContDiff ℝ ∞ g) {p₀ : P} (h0 : ∀ z, g (p₀, z) = 0)
    (h1 : ∀ p z, 1 ≤ ‖z‖ → g (p, z) = 0) :
    ∃ e : P → ℂ ≃ₜ ℂ, (∀ᶠ p in 𝓝 p₀, ∀ z, e p z = z + g (p, z)) ∧ (∀ p, ContDiff ℝ ∞ (e p)) ∧
      (∀ p, ContDiff ℝ ∞ (e p).symm) ∧ ∀ p z, 1 ≤ ‖z‖ → e p z = z := by
  classical
  have hs : ∀ p, ContDiff ℝ ∞ fun z => g (p, z) := fun p => hg.comp (contDiff_const.prodMk contDiff_id)
  have hd : Continuous fun q : P × ℂ => fderiv ℝ (fun z => g (q.1, z)) q.2 :=
    (ContDiff.fderiv (m := ∞) (n := 0) (f := fun (q : P × ℂ) (z : ℂ) => g (q.1, z)) (g := Prod.snd)
      (hg.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by simp)).continuous
  have hz : ∀ z, fderiv ℝ (fun z => g (p₀, z)) z = 0 := fun z => by
    have : (fun z => g (p₀, z)) = fun _ => 0 := funext h0
    rw [this]; exact fderiv_const_apply _
  have hc : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ closedBall (0 : ℂ) 1, ‖fderiv ℝ (fun z => g (p, z)) z‖ < 1 / 2 :=
    domainFamily_eventually_forall_compact (Q := fun p z => ‖fderiv ℝ (fun z => g (p, z)) z‖ < 1 / 2)
      (isCompact_closedBall 0 1) fun z _ => by
        have h2 : ‖fderiv ℝ (fun z => g ((p₀, z).1, z)) (p₀, z).2‖ < 1 / 2 := by
          change ‖fderiv ℝ (fun z => g (p₀, z)) z‖ < _
          rw [hz, norm_zero]; norm_num
        exact (hd.norm.continuousAt (x := (p₀, z))).eventually (gt_mem_nhds h2)
  have hall : ∀ᶠ p in 𝓝 p₀, ∀ z, ‖fderiv ℝ (fun z => g (p, z)) z‖ ≤ 1 / 2 := by
    filter_upwards [hc] with p hp z
    by_cases hz1 : z ∈ closedBall (0 : ℂ) 1
    · exact (hp z hz1).le
    · have : (fun z => g (p, z)) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz1] with w hw
        exact h1 p w (by rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw; exact hw.le)
      rw [this.fderiv_eq, fderiv_const_apply, norm_zero]; norm_num
  choose! e he using fun (p : P) (hp : ∀ z, ‖fderiv ℝ (fun z => g (p, z)) z‖ ≤ 1 / 2) =>
    exists_homeomorph_id_add (hs p) hp
  refine ⟨fun p => if ∀ z, ‖fderiv ℝ (fun z => g (p, z)) z‖ ≤ 1 / 2 then e p else Homeomorph.refl ℂ,
    ?_, fun p => ?_, fun p => ?_, fun p z hz => ?_⟩
  · filter_upwards [hall] with p hp z
    rw [if_pos hp]; exact (he p hp).1 z
  · dsimp only; split_ifs with hp
    · exact (he p hp).2.1
    · exact contDiff_id
  · dsimp only; split_ifs with hp
    · exact (he p hp).2.2
    · exact contDiff_id
  · dsimp only; split_ifs with hp
    · rw [(he p hp).1, h1 p z hz, add_zero]
    · rfl

end Plane

/-! ## 2. Diffeomorphisms of a surface -/

section Disc

variable {M : Type} [TopologicalSpace M] {ι : Type} (φ : ι → OpenPartialHomeomorph M ℂ)

open Classical in
/-- The map which is `e_i` in the coordinate `φ_i` on the disc `|φ_i| ≤ 1`, and the identity elsewhere. -/
def discsMap (e : ι → ℂ → ℂ) (p : M) : M :=
  if h : ∃ i, p ∈ (φ i).source ∧ ‖φ i p‖ ≤ 1 then (φ h.choose).symm (e h.choose (φ h.choose p)) else p

/-- Disjoint closed discs `|φ_i| ≤ 1`. -/
structure DisjointDiscs : Prop where
  target : ∀ i, closedBall (0 : ℂ) 1 ⊆ (φ i).target
  unique : ∀ i j p, p ∈ (φ i).source → ‖φ i p‖ ≤ 1 → p ∈ (φ j).source → ‖φ j p‖ ≤ 1 → i = j

variable {φ}

lemma DisjointDiscs.image (h : DisjointDiscs φ) (i : ι) :
    (φ i).symm '' closedBall 0 1 = {p | p ∈ (φ i).source ∧ ‖φ i p‖ ≤ 1} := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(φ i).map_target (h.target i hz), by
      rw [(φ i).right_inv (h.target i hz)]; exact mem_closedBall_zero_iff.1 hz⟩
  · rintro ⟨hp, h1⟩
    exact ⟨φ i p, mem_closedBall_zero_iff.2 h1, (φ i).left_inv hp⟩

lemma DisjointDiscs.isClosed [T2Space M] (h : DisjointDiscs φ) (i : ι) :
    IsClosed {p | p ∈ (φ i).source ∧ ‖φ i p‖ ≤ 1} := by
  rw [← h.image i]
  exact ((isCompact_closedBall _ _).image_of_continuousOn ((φ i).continuousOn_symm.mono (h.target i))).isClosed

lemma discsMap_of_mem (h : DisjointDiscs φ) (e : ι → ℂ → ℂ) {i : ι} {p : M} (hp : p ∈ (φ i).source)
    (h1 : ‖φ i p‖ ≤ 1) : discsMap φ e p = (φ i).symm (e i (φ i p)) := by
  have hx : ∃ i, p ∈ (φ i).source ∧ ‖φ i p‖ ≤ 1 := ⟨i, hp, h1⟩
  have h2 := h.unique _ _ p hx.choose_spec.1 hx.choose_spec.2 hp h1
  rw [discsMap, dif_pos hx, h2]

lemma discsMap_of_notMem (e : ι → ℂ → ℂ) {p : M} (hp : ∀ i, ¬ (p ∈ (φ i).source ∧ ‖φ i p‖ ≤ 1)) :
    discsMap φ e p = p := dif_neg fun ⟨i, hi⟩ => hp i hi

variable [T2Space M] [Finite ι]

lemma eventually_discsMap (h : DisjointDiscs φ) {i : ι} {p : M} (hp : p ∈ (φ i).source) (h1 : ‖φ i p‖ ≤ 1) :
    ∀ᶠ q in 𝓝 p, q ∈ (φ i).source ∧ ∀ e : ι → ℂ → ℂ, (∀ i z, 1 ≤ ‖z‖ → e i z = z) →
      discsMap φ e q = (φ i).symm (e i (φ i q)) := by
  have h2 : ∀ᶠ q in 𝓝 p, ∀ j, j ≠ i → ¬ (q ∈ (φ j).source ∧ ‖φ j q‖ ≤ 1) := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => absurd hj h
    · filter_upwards [(h.isClosed j).isOpen_compl.mem_nhds fun hq => hj (h.unique _ _ p hq.1 hq.2 hp h1)]
        with q hq _ using hq
  filter_upwards [(φ i).open_source.mem_nhds hp, h2] with q h3 h4
  refine ⟨h3, fun e he => ?_⟩
  by_cases h5 : ‖φ i q‖ ≤ 1
  · exact discsMap_of_mem h e h3 h5
  · rw [discsMap_of_notMem e fun j hj => ?_, he i _ (not_le.1 h5).le, (φ i).left_inv h3]
    by_cases hji : j = i
    · subst hji; exact h5 hj.2
    · exact h4 j hji hj

lemma eventually_discsMap_off (h : DisjointDiscs φ) {p : M} (hp : ∀ i, ¬ (p ∈ (φ i).source ∧ ‖φ i p‖ ≤ 1)) :
    ∀ᶠ q in 𝓝 p, ∀ e : ι → ℂ → ℂ, discsMap φ e q = q := by
  have h2 : ∀ᶠ q in 𝓝 p, ∀ j, ¬ (q ∈ (φ j).source ∧ ‖φ j q‖ ≤ 1) :=
    eventually_all.2 fun j => (h.isClosed j).isOpen_compl.mem_nhds (hp j)
  filter_upwards [h2] with q hq e using discsMap_of_notMem e hq

omit [T2Space M] [Finite ι] in
lemma norm_le_of_support {e : ℂ ≃ₜ ℂ} (he : ∀ z, 1 ≤ ‖z‖ → e z = z) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖e z‖ ≤ 1 := by
  by_contra h1
  have h2 := e.injective (he _ (not_le.1 h1).le)
  exact h1 (by rw [h2]; exact hz)

omit [T2Space M] [Finite ι] in
lemma support_symm' {e : ℂ ≃ₜ ℂ} (he : ∀ z, 1 ≤ ‖z‖ → e z = z) : ∀ z, 1 ≤ ‖z‖ → e.symm z = z :=
  fun z hz => by rw [Homeomorph.symm_apply_eq, he z hz]

omit [T2Space M] [Finite ι] in
/-- A point of the disc `i` is mapped to the disc `i`. -/
lemma discsMap_mem (h : DisjointDiscs φ) {e : ι → ℂ ≃ₜ ℂ} (he : ∀ i z, 1 ≤ ‖z‖ → e i z = z) {i : ι} {p : M}
    (hp : p ∈ (φ i).source) (h1 : ‖φ i p‖ ≤ 1) :
    discsMap φ (fun i => e i) p ∈ (φ i).source ∧ φ i (discsMap φ (fun i => e i) p) = e i (φ i p) := by
  have h2 := h.target i (mem_closedBall_zero_iff.2 (norm_le_of_support (he i) h1))
  rw [discsMap_of_mem h _ hp h1]
  exact ⟨(φ i).map_target h2, (φ i).right_inv h2⟩

omit [T2Space M] [Finite ι] in
lemma discsMap_symm_discsMap (h : DisjointDiscs φ) {e : ι → ℂ ≃ₜ ℂ} (he : ∀ i z, 1 ≤ ‖z‖ → e i z = z) (p : M) :
    discsMap φ (fun i => (e i).symm) (discsMap φ (fun i => e i) p) = p := by
  by_cases hp : ∃ i, p ∈ (φ i).source ∧ ‖φ i p‖ ≤ 1
  · obtain ⟨i, hp, h1⟩ := hp
    obtain ⟨h2, h3⟩ := discsMap_mem h he hp h1
    rw [discsMap_of_mem h _ h2 (by rw [h3]; exact norm_le_of_support (he i) h1), h3,
      (e i).symm_apply_apply, (φ i).left_inv hp]
  · push Not at hp
    have h1 : ∀ i, ¬ (p ∈ (φ i).source ∧ ‖φ i p‖ ≤ 1) := fun i h => absurd h.2 (not_le.2 (hp i h.1))
    rw [discsMap_of_notMem (p := p) (fun i => e i) h1, discsMap_of_notMem _ h1]

variable [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Smooth families.** -/
theorem contMDiffAt_discsMap (h : DisjointDiscs φ) (hφ : ∀ i, SmoothChart (φ i)) {e : P → ι → ℂ → ℂ}
    (he : ∀ p i z, 1 ≤ ‖z‖ → e p i z = z) (hm : ∀ p i z, ‖z‖ ≤ 1 → ‖e p i z‖ ≤ 1) {p₀ : P}
    (hs : ∀ i z, ContDiffAt ℝ ∞ (fun q : P × ℂ => e q.1 i q.2) (p₀, z)) (x₀ : M) :
    ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : P × M => discsMap φ (e q.1) q.2) (p₀, x₀) := by
  by_cases hp : ∃ i, x₀ ∈ (φ i).source ∧ ‖φ i x₀‖ ≤ 1
  · obtain ⟨i, hp, h1⟩ := hp
    have a1 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, P × ℂ) ∞ (fun q : P × M => (q.1, φ i q.2)) (p₀, x₀) :=
      ContMDiffAt.prodMk_space contMDiffAt_fst
        (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (p₀, x₀) ((hφ i).smooth x₀ hp) contMDiffAt_snd)
    have a2 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun q : P × M => e q.1 i (φ i q.2)) (p₀, x₀) :=
      ContMDiffAt.comp (p₀, x₀) (g := fun q : P × ℂ => e q.1 i q.2) (hs i _).contMDiffAt a1
    have a3 := ContMDiffAt.comp (p₀, x₀) (g := (φ i).symm)
      ((hφ i).smooth_symm _ (h.target i (mem_closedBall_zero_iff.2 (hm p₀ i _ h1)))) a2
    refine a3.congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_snd (p := (p₀, x₀))).eventually (eventually_discsMap h hp h1)] with q hq
      using hq.2 _ (he q.1)
  · push Not at hp
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_snd (p := (p₀, x₀))).eventually
      (eventually_discsMap_off h fun i h => absurd h.2 (not_le.2 (hp i h.1)))] with q hq using hq _

/-- **The diffeomorphism which is `e_i` on the disc `i`**, and the identity off the discs. -/
def discDiffeo (h : DisjointDiscs φ) (hφ : ∀ i, SmoothChart (φ i)) (e : ι → ℂ ≃ₜ ℂ)
    (he : ∀ i z, 1 ≤ ‖z‖ → e i z = z) (hs : ∀ i, ContDiff ℝ ∞ (e i)) (hs' : ∀ i, ContDiff ℝ ∞ (e i).symm) :
    Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M ∞ where
  toFun := discsMap φ fun i => e i
  invFun := discsMap φ fun i => (e i).symm
  left_inv := discsMap_symm_discsMap h he
  right_inv := discsMap_symm_discsMap (e := fun i => (e i).symm) h fun i => support_symm' (he i)
  contMDiff_toFun x := by
    have := contMDiffAt_discsMap (P := ℝ) (p₀ := 0) h hφ (e := fun _ i => e i) (fun _ => he)
      (fun _ i z => norm_le_of_support (he i)) (fun i z => ((hs i).comp contDiff_snd).contDiffAt) x
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) x (f := fun x : M => ((0 : ℝ), x)) this
      (contMDiffAt_const.prodMk contMDiffAt_id)
  contMDiff_invFun x := by
    have := contMDiffAt_discsMap (P := ℝ) (p₀ := 0) h hφ (e := fun _ i => (e i).symm)
      (fun _ i => support_symm' (he i)) (fun _ i z => norm_le_of_support (support_symm' (he i)))
      (fun i z => ((hs' i).comp contDiff_snd).contDiffAt) x
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) x (f := fun x : M => ((0 : ℝ), x)) this
      (contMDiffAt_const.prodMk contMDiffAt_id)

end Disc

/-! ## 3. Inverse families -/

/-- **The inverses of a smooth family of diffeomorphisms.** -/
theorem contMDiffAt_symm_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {M N : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] [TopologicalSpace N]
    [ChartedSpace E2 N] [IsManifold 𝓘(ℝ, E2) ∞ N] {Φ : P → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M N ∞} {p₀ : P}
    (h : ∀ x, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : P × M => Φ q.1 q.2) (p₀, x)) (y : N) :
    ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : P × N => (Φ q.1).symm q.2) (p₀, y) := by
  have hi : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun x => Φ p₀ x) ((Φ p₀).symm y)) :=
    ((Φ p₀).mfderivToContinuousLinearEquiv (by simp) ((Φ p₀).symm y)).injective
  obtain ⟨G, hG, -, h2⟩ := exists_inverse_family (F := fun q : P × M => Φ q.1 q.2) (h ((Φ p₀).symm y)) hi
  simp only [(Φ p₀).apply_symm_apply] at hG h2
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [h2] with z hz
  rw [← hz, (Φ z.1).symm_apply_apply]

/-! ## 4. The twist -/

lemma smoothTransition_add (s : ℝ) : Real.smoothTransition s + Real.smoothTransition (1 - s) = 1 := by
  have h1 := Real.smoothTransition.pos_denom s
  rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel, add_comm (expNegInvGlue (1 - s)),
    ← add_div, div_self h1.ne']

/-- The cut-off function of the twist. -/
def twistCut (r : ℝ) (z : ℂ) : ℝ := Real.smoothTransition (Real.log ‖z‖ / Real.log r)

lemma twistCut_of_one_le {r : ℝ} (hr : r < 1) (hr0 : 0 < r) {z : ℂ} (hz : 1 ≤ ‖z‖) : twistCut r z = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonneg_of_nonpos (Real.log_nonneg hz) (Real.log_neg hr0 hr).le)

lemma twistCut_of_le {r : ℝ} (hr : r < 1) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ r) : twistCut r z = 1 := by
  have h0 := norm_pos_iff.2 hz0
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff_of_neg (Real.log_neg (h0.trans_le hz) hr), one_mul]
  exact Real.log_le_log h0 hz

lemma twistCut_add {r : ℝ} (hr : r < 1) (hr0 : 0 < r) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h : ‖z‖ * ‖w‖ = r) : twistCut r z + twistCut r w = 1 := by
  have h1 : Real.log ‖w‖ / Real.log r = 1 - Real.log ‖z‖ / Real.log r := by
    have h2 := (Real.log_neg hr0 hr).ne
    have h3 : Real.log ‖z‖ + Real.log ‖w‖ = Real.log r := by
      rw [← Real.log_mul (norm_ne_zero_iff.2 hz) (norm_ne_zero_iff.2 hw), h]
    field_simp; linarith
  rw [twistCut, twistCut, h1, smoothTransition_add]

/-- **The twist** `w ↦ w exp(χ(|w|) ℓ)`. -/
def twistMap (r : ℝ) (ℓ z : ℂ) : ℂ := z * Complex.exp (twistCut r z * ℓ)

lemma twistMap_of_one_le {r : ℝ} (hr : r < 1) (hr0 : 0 < r) (ℓ : ℂ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    twistMap r ℓ z = z := by
  rw [twistMap, twistCut_of_one_le hr hr0 hz, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]

lemma twistMap_of_le {r : ℝ} (hr : r < 1) (ℓ : ℂ) {z : ℂ} (hz : ‖z‖ ≤ r) :
    twistMap r ℓ z = z * Complex.exp ℓ := by
  rcases eq_or_ne z 0 with rfl | h0
  · simp [twistMap]
  · rw [twistMap, twistCut_of_le hr h0 hz, Complex.ofReal_one, one_mul]

lemma twistMap_zero (r : ℝ) (z : ℂ) : twistMap r 0 z = z := by simp [twistMap]

/-- **The twist and the relation of the plumbing.** -/
theorem twistMap_mul {r : ℝ} (hr : r < 1) (hr0 : 0 < r) (ℓ : ℂ) {z w : ℂ} (h : ‖z * w‖ = r) :
    twistMap r ℓ z * twistMap r ℓ w = z * w * Complex.exp ℓ := by
  have hz : z ≠ 0 := by rintro rfl; rw [zero_mul, norm_zero] at h; exact hr0.ne h
  have hw : w ≠ 0 := by rintro rfl; rw [mul_zero, norm_zero] at h; exact hr0.ne h
  have h1 : (twistCut r z : ℂ) + twistCut r w = 1 := by
    rw [← Complex.ofReal_add, twistCut_add hr hr0 hz hw (by rwa [norm_mul] at h), Complex.ofReal_one]
  rw [twistMap, twistMap, mul_mul_mul_comm, ← Complex.exp_add, ← add_mul, h1, one_mul]

lemma contDiff_twistMap {r : ℝ} (hr : r < 1) (hr0 : 0 < r) :
    ContDiff ℝ ∞ fun q : ℂ × ℂ => twistMap r q.1 q.2 := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  by_cases hq : q.2 = 0
  · have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => q.2 * Complex.exp q.1) q :=
      contDiffAt_snd.mul (Complex.contDiff_exp.contDiffAt.comp q contDiffAt_fst)
    refine h1.congr_of_eventuallyEq ?_
    have h2 : ‖q.2‖ < r := by rw [hq, norm_zero]; exact hr0
    filter_upwards [(continuousAt_snd (p := q)).norm.eventually (gt_mem_nhds h2)] with p hp
    exact twistMap_of_le hr _ (le_of_lt hp)
  · have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => twistCut r q.2) q := by
      refine Real.smoothTransition.contDiffAt.comp q ?_
      exact ((((contDiffAt_norm ℝ hq).comp q contDiffAt_snd).log (norm_ne_zero_iff.2 hq))).div_const _
    refine contDiffAt_snd.mul (Complex.contDiff_exp.contDiffAt.comp q ?_)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp q h1).mul contDiffAt_fst

end GWMemoir.General
