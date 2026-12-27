import SFT.Building.PubMapSets

/-!
# Neck coordinates along an ultrafilter

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 4.4 and 4.5.  The pairs of nodal points which are replaced by curves depend on `n`; along an ultrafilter they are constant.  The
coordinates on the necks exist for each subsequence, and so along the ultrafilter.

* `exists_along`: data on subsequences give data along an ultrafilter.
* `SideChart`: a coordinate on one side of a neck, and its relation to the images of small discs.
* `exists_point_side`, `exists_curve_sides`: the coordinates at a point and at a curve.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General NodalSurface SmallDiskStructure

noncomputable section

namespace SFT

/-- **Data on all subsequences in `S` give data along an ultrafilter which contains `S`.** -/
theorem exists_along {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {S : Set ℕ} (hS : S ∈ 𝒰) {D : ℕ → Type} [∀ n, Nonempty (D n)] {I : Type} {R : I → ∀ n, D n → Prop}
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → (∀ k, σ k ∈ S) → ∃ d : ∀ k, D (σ k), ∀ i, ∀ᶠ k in atTop, R i (σ k) (d k)) : ∃ d : ∀ n, D n, ∀ i, ∀ᶠ n in 𝒰, R i n (d n) := by
  classical
  have hinf : S.Infinite := fun hf => by
    have h1 : ∀ᶠ n in 𝒰, n ∉ S := h𝒰 (by rw [← Nat.cofinite_eq_atTop]; exact hf.compl_mem_cofinite)
    obtain ⟨n, h2, h3⟩ := (h1.and (show ∀ᶠ n in 𝒰, n ∈ S from hS)).exists
    exact h2 h3
  have hr : ∀ n ∈ S, ∃ k, Nat.nth (· ∈ S) k = n := fun n hn => ⟨_, Nat.nth_count hn⟩
  have hm : StrictMono (Nat.nth (· ∈ S)) := Nat.nth_strictMono hinf
  obtain ⟨d, hd⟩ := h _ hm fun k => Nat.nth_mem_of_infinite hinf k
  refine ⟨fun n => if hn : ∃ k, Nat.nth (· ∈ S) k = n then hn.choose_spec ▸ d hn.choose else Classical.arbitrary _, fun i => ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hd i)
  filter_upwards [hS, h𝒰 (eventually_ge_atTop (Nat.nth (· ∈ S) K))] with n hn hnK
  have h1 := hr n hn
  rw [dif_pos h1]
  have h2 : K ≤ h1.choose := hm.le_iff_le.1 (hnK.trans h1.choose_spec.ge)
  have key : ∀ k n (e : Nat.nth (· ∈ S) k = n), K ≤ k → R i n (e ▸ d k) := by rintro k _ rfl hk; exact hK k hk
  exact key _ _ h1.choose_spec h2

/-- A map with a constant limit along the rays has this limit. -/
theorem RayLim.tendsto {T : Type} [TopologicalSpace T] {f : ℂ → T} {y : T} (h : RayLim f fun _ => y) : Tendsto f (𝓝[≠] 0) (𝓝 y) := fun U hU => by
  have h1 : {p : ℝ × Circle | f ((p.1 : ℂ) * (p.2 : ℂ)) ∈ U} ∈ 𝓝[>] (0 : ℝ) ×ˢ 𝓝ˢ (univ : Set Circle) := isCompact_univ.mem_prod_nhdsSet_of_forall fun θ _ => h θ hU
  rw [nhdsSet_univ, mem_prod_iff] at h1
  obtain ⟨t, ht, s, hs, hts⟩ := h1
  obtain rfl : s = univ := by simpa using hs
  obtain ⟨ε, hε, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ht
  refine mem_nhdsWithin_iff.2 ⟨ε, hε, fun z ⟨hz, hz0⟩ => ?_⟩
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have h3 := @hts (‖z‖, ⟨z / ‖z‖, by rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self h0.ne']⟩) ⟨h2 ⟨h0, mem_ball_zero_iff.1 hz⟩, trivial⟩
  have h4 : (‖z‖ : ℂ) * (z / ‖z‖) = z := mul_div_cancel₀ z (by exact_mod_cast h0.ne')
  show f z ∈ U
  rw [← h4]; exact h3

theorem rayLim_of_tendsto {T : Type} [TopologicalSpace T] {f : ℂ → T} {y : T} (h : Tendsto f (𝓝 0) (𝓝 y)) : RayLim f fun _ => y := fun θ => by
  have h1 : ContinuousAt (fun p : ℝ × Circle => (p.1 : ℂ) * (p.2 : ℂ)) (0, θ) := by fun_prop
  have h2 := h1.tendsto
  simp only [Complex.ofReal_zero, zero_mul, nhds_prod_eq] at h2
  exact h.comp (h2.mono_left (prod_mono nhdsWithin_le_nhds le_rfl))

theorem SidesSeq.comp {m N : ℕ} {Z : ℕ → NodalSurface m} {f : Fin N → ∀ n, ℂ → (Z n).S} (h : SidesSeq Z f) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) : SidesSeq (fun k => Z (σ k)) fun e k => f e (σ k) := by
  refine ⟨hσ.eventually h.smooth, hσ.eventually h.dinj, hσ.eventually h.inj, hσ.eventually h.nodal, hσ.eventually h.marked, fun e z₀ h0 h1 => ?_⟩
  obtain ⟨A, h2, h3⟩ := h.str e z₀ h0 h1
  have h4 : Tendsto (fun p : ℕ × ℂ => (σ p.1, p.2)) (atTop ×ˢ 𝓝 z₀) (atTop ×ˢ 𝓝 z₀) := (hσ.comp tendsto_fst).prodMk tendsto_snd
  exact ⟨fun k => A (σ k), h4.eventually h2, ⟨h4.eventually h3.smooth, h3.smooth_lim, fun i hi => (h3.tendsto i hi).comp h4⟩⟩

/-- The restriction of a coordinate to a part of its target. -/
def cutTarget {S : Type} [TopologicalSpace S] (V : OpenPartialHomeomorph S ℂ) (B : Set ℂ) (hB : IsOpen B) : OpenPartialHomeomorph S ℂ := (V.symm.restrOpen B hB).symm

section Cut
variable {S : Type} [TopologicalSpace S] {V : OpenPartialHomeomorph S ℂ} {B : Set ℂ} {hB : IsOpen B}
theorem cutTarget_apply (t : S) : cutTarget V B hB t = V t := rfl
theorem cutTarget_symm (z : ℂ) : (cutTarget V B hB).symm z = V.symm z := rfl
theorem cutTarget_target : (cutTarget V B hB).target = V.target ∩ B := rfl
theorem cutTarget_source {t : S} : t ∈ (cutTarget V B hB).source ↔ t ∈ V.source ∧ V t ∈ B := by
  constructor
  · intro h
    have h1 := (cutTarget V B hB).map_source h
    rw [cutTarget_target] at h1
    refine ⟨?_, h1.2⟩
    have h2 := (cutTarget V B hB).left_inv h
    rw [← h2]; exact V.map_target h1.1
  · rintro ⟨h1, h2⟩
    have h3 : V t ∈ (cutTarget V B hB).target := ⟨V.map_source h1, h2⟩
    have h4 := (cutTarget V B hB).map_target h3
    rwa [cutTarget_symm, V.left_inv h1] at h4
end Cut

theorem cutTarget_hol {Z : NodalSurface 0} {V : OpenPartialHomeomorph Z.S ℂ} {B : Set ℂ} {hB : IsOpen B} (h : P1soHolChart Z V) : P1soHolChart Z (cutTarget V B hB) :=
  ⟨fun y hy => h.smooth y (cutTarget_source.1 hy).1, fun z hz => h.smooth_symm z hz.1, fun y hy v => h.holo y (cutTarget_source.1 hy).1 v⟩

/-- The target of a coordinate of a neck. -/
def neckTarget (c : ℂ) : Set ℂ := {z | ‖z‖ < 1 ∧ (c = 0 ∨ ‖c‖ < ‖z‖)}

theorem isOpen_neckTarget (c : ℂ) : IsOpen (neckTarget c) := by
  refine (isOpen_lt continuous_norm continuous_const).inter ?_
  by_cases h : c = 0
  · have e : {z : ℂ | c = 0 ∨ ‖c‖ < ‖z‖} = univ := eq_univ_of_forall fun z => Or.inl h
    show IsOpen {z : ℂ | c = 0 ∨ ‖c‖ < ‖z‖}
    rw [e]; exact isOpen_univ
  · have e : {z : ℂ | c = 0 ∨ ‖c‖ < ‖z‖} = {z | ‖c‖ < ‖z‖} := Set.ext fun z => or_iff_right h
    show IsOpen {z : ℂ | c = 0 ∨ ‖c‖ < ‖z‖}
    rw [e]; exact isOpen_lt continuous_const continuous_norm

/-- **A coordinate `W_n` on one side of a neck**, with parameters `c_n`, and its relation to the maps `f_n` on small discs and to the neighbourhoods `A_n κ` of the neck. -/
structure SideChart (𝒰 : Ultrafilter ℕ) {Z : ℕ → NodalSurface 0} (f : ∀ n, ℂ → (Z n).S) (c : ℕ → ℂ) (W : ∀ n, OpenPartialHomeomorph (Z n).S ℂ) (A : ∀ n, ℝ → Set (Z n).S) : Prop where
  hol : ∀ᶠ n in 𝒰, P1soHolChart (Z n) (W n)
  target : ∀ᶠ n in 𝒰, (W n).target = neckTarget (c n)
  app : ∀ κ ε, 0 < κ → 0 < ε → ∀ᶠ n in 𝒰, ∀ z, κ ≤ ‖z‖ → ‖z‖ ≤ 1 - κ → f n z ∈ (W n).source ∧ ‖W n (f n z) - z‖ ≤ ε
  inv : ∀ κ ε, 0 < κ → 0 < ε → ∀ᶠ n in 𝒰, ∀ z, κ ≤ ‖z‖ → ‖z‖ < 2 → ∃ z', ‖z' - z‖ ≤ ε ∧ (W n).symm z = f n z'
  sub : ∀ κ, 0 < κ → κ ≤ 1 / 4 → ∀ᶠ n in 𝒰, ∀ t ∈ A n κ, t ∈ (W n).source ∧ ‖W n t‖ < 2 * κ ∧ (c n = 0 ∨ ‖c n‖ < 2 * κ * ‖W n t‖)
  sup : ∀ κ, 0 < κ → κ ≤ 1 / 4 → ∀ᶠ n in 𝒰, ∀ t ∈ (W n).source, ‖W n t‖ < κ → (c n = 0 ∨ ‖c n‖ < κ * ‖W n t‖) → t ∈ A n (2 * κ)

variable {𝒰 : Ultrafilter ℕ} {Z : ℕ → NodalSurface 0}

/-- **The coordinate at a point.** -/
theorem exists_point_side (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {f : ∀ n, ℂ → (Z n).S} (h : SidesSeq (N := 1) Z fun _ => f) {y : ∀ n, (Z n).S} {S : Set ℕ} (hS : S ∈ 𝒰) (hc : ∀ n ∈ S, ContinuousOn (f n) {z | 0 < ‖z‖ ∧ ‖z‖ < 16})
    (hi : ∀ n ∈ S, ∀ z z', 0 < ‖z‖ → ‖z‖ < 16 → 0 < ‖z'‖ → ‖z'‖ < 16 → f n z = f n z' → z = z') (h0 : ∀ n ∈ S, RayLim (f n) fun _ => y n) (hne : ∀ n ∈ S, ∀ z, 0 < ‖z‖ → ‖z‖ < 16 → f n z ≠ y n)
    (hop : ∀ n ∈ S, ∀ κ, 0 < κ → κ ≤ 1 → IsOpen (pointSet (f n) (y n) κ)) :
    ∃ W : ∀ n, OpenPartialHomeomorph (Z n).S ℂ, SideChart 𝒰 f (fun _ => 0) W (fun n => pointSet (f n) (y n)) ∧ ∀ᶠ n in 𝒰, y n ∈ (W n).source ∧ W n (y n) = 0 := by
  have hN : ∀ n, Nonempty (OpenPartialHomeomorph (Z n).S ℂ) := fun n => ⟨(exists_holChart (Z n) (Z n).j (y n)).choose⟩
  obtain ⟨V, hV⟩ := exists_along h𝒰 hS (D := fun n => OpenPartialHomeomorph (Z n).S ℂ) (I := ℝ × ℝ)
    (R := fun i n V => 0 < i.1 → 0 < i.2 → (P1soHolChart (Z n) V ∧ V.target = {z | ‖z‖ < 2} ∧ y n ∈ V.source ∧ V (y n) = 0) ∧ (∀ z, i.1 ≤ ‖z‖ → ‖z‖ ≤ 2 - i.1 → f n z ∈ V.source ∧ ‖V (f n z) - z‖ ≤ i.2) ∧
      ∀ z, i.1 ≤ ‖z‖ → ‖z‖ < 2 → ∃ z', ‖z' - z‖ ≤ i.2 ∧ V.symm z = f n z') fun σ hσ hσS => by
    obtain ⟨V, h1, h2, h3⟩ := exists_point_charts (h.comp hσ.tendsto_atTop) (y := fun k => y (σ k)) (Eventually.of_forall fun k => (h0 _ (hσS k)).tendsto) (Eventually.of_forall fun k => hne _ (hσS k))
      (Eventually.of_forall fun k => by
        have := hop _ (hσS k) 1 one_pos le_rfl
        rw [pointSet, range_const, union_comm, singleton_union] at this; exact this)
    refine ⟨V, fun ⟨κ, ε⟩ => ?_⟩
    by_cases hκ : 0 < κ ∧ 0 < ε
    · filter_upwards [h1, h2 κ ε hκ.1 hκ.2, h3 κ ε hκ.1 hκ.2] with k a1 a2 a3 _ _
      exact ⟨⟨a1.1, a1.2.1, a1.2.2.1, a1.2.2.2.1⟩, a2, a3⟩
    · exact Eventually.of_forall fun k a1 a2 => absurd ⟨a1, a2⟩ hκ
  have hV' := fun (κ ε : ℝ) (a1 : 0 < κ) (a2 : 0 < ε) => (hV (κ, ε)).mono fun n hn => hn a1 a2
  dsimp only at hV'
  have hB := hV' 1 1 one_pos one_pos
  have hP : ∀ κ, 0 < κ → κ ≤ 1 / 2 → ∀ᶠ n in 𝒰, PointPair (f n) (y n) (V n) κ := fun κ h1 h2 => by
    filter_upwards [hS, hB, hV' (κ / 2) (κ / 4) (by linarith) (by linarith)] with n a1 a2 a3
    exact ⟨hc n a1, hi n a1, hne n a1, h0 n a1, a2.1.2.1, h1, h2, a3.2.1, a3.2.2⟩
  have hsub : ∀ z : ℂ, ‖z‖ < 1 → z ∈ neckTarget 0 := fun z hz => ⟨hz, Or.inl rfl⟩
  refine ⟨fun n => cutTarget (V n) _ (isOpen_neckTarget 0), ⟨?_, ?_, fun κ ε h1 h2 => ?_, fun κ ε h1 h2 => ?_, fun κ h1 h2 => ?_, fun κ h1 h2 => ?_⟩, ?_⟩
  · filter_upwards [hB] with n hn; exact cutTarget_hol hn.1.1
  · filter_upwards [hB] with n hn
    rw [cutTarget_target, hn.1.2.1]; exact inter_eq_right.2 fun z hz => hz.1.trans (by norm_num)
  · filter_upwards [hV' κ (min ε (κ / 2)) h1 (by positivity)] with n hn z h3 h4
    obtain ⟨a1, a2⟩ := hn.2.1 z h3 (by linarith)
    have a3 := norm_sub_norm_le (V n (f n z)) z
    exact ⟨cutTarget_source.2 ⟨a1, hsub _ (by linarith [min_le_right ε (κ / 2)])⟩, a2.trans (min_le_left _ _)⟩
  · filter_upwards [hV' κ ε h1 h2] with n hn; exact hn.2.2
  · filter_upwards [hP κ h1 (by linarith)] with n hn t ht
    obtain ⟨a1, a2⟩ := hn.pointSet_subset_coord ht
    exact ⟨cutTarget_source.2 ⟨a1, hsub _ (by linarith)⟩, a2, Or.inl rfl⟩
  · filter_upwards [hP κ h1 (by linarith), hS] with n hn hnS t ht h3 _
    exact hn.coord_subset_pointSet (hop n hnS _ (by linarith) (by linarith)) ⟨(cutTarget_source.1 ht).1, h3⟩
  · filter_upwards [hB] with n hn
    exact ⟨cutTarget_source.2 ⟨hn.1.2.2.1, by rw [hn.1.2.2.2]; exact hsub 0 (by simp)⟩, hn.1.2.2.2⟩

/-- **The coordinates at a curve.** -/
theorem exists_curve_sides (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {f : Fin 2 → ∀ n, ℂ → (Z n).S} (h : SidesSeq Z f) {Γ : ∀ n, Circle → (Z n).S} {r : ℕ → Circle} {S : Set ℕ} (hS : S ∈ 𝒰) (hc : ∀ n ∈ S, ∀ e, ContinuousOn (f e n) {z | 0 < ‖z‖ ∧ ‖z‖ < 16})
    (hi : ∀ n ∈ S, ∀ e e' z z', 0 < ‖z‖ → ‖z‖ < 16 → 0 < ‖z'‖ → ‖z'‖ < 16 → f e n z = f e' n z' → e = e' ∧ z = z') (hΓ : ∀ n ∈ S, Continuous (Γ n) ∧ Injective (Γ n)) (h0 : ∀ n ∈ S, RayLim (f 0 n) (Γ n))
    (h1 : ∀ n ∈ S, RayLim (f 1 n) fun θ => Γ n (r n * θ⁻¹)) (hne : ∀ n ∈ S, ∀ e z, 0 < ‖z‖ → ‖z‖ < 16 → f e n z ∉ range (Γ n)) (hop : ∀ n ∈ S, ∀ κ, 0 < κ → κ ≤ 1 → IsOpen (neckSet (fun e => f e n) (Γ n) κ)) :
    ∃ (c : ℕ → ℂ) (W : Fin 2 → ∀ n, OpenPartialHomeomorph (Z n).S ℂ), Tendsto c 𝒰 (𝓝 0) ∧ (∀ᶠ n in 𝒰, c n ≠ 0) ∧ (∀ e, SideChart 𝒰 (f e) c (W e) fun n => neckSet (fun e => f e n) (Γ n)) ∧
      (∀ᶠ n in 𝒰, ∀ z, ‖c n‖ < ‖z‖ → ‖z‖ < 1 → (W 0 n).symm z = (W 1 n).symm (c n / z)) ∧ ∀ᶠ n in 𝒰, ∀ z, ‖c n‖ < ‖z‖ → ‖z‖ < 1 → (W 1 n).symm z = (W 0 n).symm (c n / z) := by
  have hN : ∀ n, Nonempty (ℂ × (Fin 2 → OpenPartialHomeomorph (Z n).S ℂ)) := fun n => ⟨0, fun _ => (exists_holChart (Z n) (Z n).j (Γ n 1)).choose⟩
  obtain ⟨V, hV⟩ := exists_along h𝒰 hS (D := fun n => ℂ × (Fin 2 → OpenPartialHomeomorph (Z n).S ℂ)) (I := ℝ × ℝ)
    (R := fun i n V => 0 < i.1 → 0 < i.2 → (V.1 ≠ 0 ∧ ‖V.1‖ < i.2 ∧ (∀ e, P1soHolChart (Z n) (V.2 e)) ∧ (∀ e, (V.2 e).target = {z | ‖V.1‖ / 2 < ‖z‖ ∧ ‖z‖ < 2}) ∧
        ∀ z, ‖V.1‖ / 2 < ‖z‖ → ‖z‖ < 2 → (V.2 0).symm z = (V.2 1).symm (V.1 / z)) ∧
      (∀ e z, i.1 ≤ ‖z‖ → ‖z‖ ≤ 2 - i.1 → f e n z ∈ (V.2 e).source ∧ ‖V.2 e (f e n z) - z‖ ≤ i.2) ∧ ∀ e z, i.1 ≤ ‖z‖ → ‖z‖ < 2 → ∃ z', ‖z' - z‖ ≤ i.2 ∧ (V.2 e).symm z = f e n z') fun σ hσ hσS => by
    obtain ⟨c, V, h2, h3, h4, h5⟩ := exists_curve_charts (h.comp hσ.tendsto_atTop) (Γ := fun k => Γ (σ k)) (r := fun k => r (σ k)) (Eventually.of_forall fun k => hΓ _ (hσS k)) (Eventually.of_forall fun k => h0 _ (hσS k)) (Eventually.of_forall fun k => h1 _ (hσS k))
      (Eventually.of_forall fun k e z θ a1 a2 a3 => hne _ (hσS k) e z a1 a2 ⟨θ, a3.symm⟩)
      (Eventually.of_forall fun k => by have := hop _ (hσS k) 1 one_pos le_rfl; rw [neckSet, union_comm] at this; exact this)
    refine ⟨fun k => (c k, fun e => V e k), fun ⟨κ, ε⟩ => ?_⟩
    by_cases hκ : 0 < κ ∧ 0 < ε
    · have h2' := (tendsto_zero_iff_norm_tendsto_zero.1 h2).eventually (gt_mem_nhds hκ.2)
      filter_upwards [h3, h2', eventually_all.2 fun e => h4 e κ ε hκ.1 hκ.2, eventually_all.2 fun e => h5 e κ ε hκ.1 hκ.2] with k a1 a0 a2 a3 _ _
      exact ⟨⟨a1.1, a0, a1.2.1, a1.2.2.1, a1.2.2.2.2⟩, a2, a3⟩
    · exact Eventually.of_forall fun k a1 a2 => absurd ⟨a1, a2⟩ hκ
  have hV' := fun (κ ε : ℝ) (a1 : 0 < κ) (a2 : 0 < ε) => (hV (κ, ε)).mono fun n hn => hn a1 a2
  dsimp only at hV'
  have hB := hV' 1 1 one_pos one_pos
  have hP : ∀ κ, 0 < κ → κ ≤ 1 / 2 → ∀ᶠ n in 𝒰, NeckPair (fun e => f e n) (Γ n) (r n) (V n).1 (V n).2 κ := fun κ h2 h3 => by
    filter_upwards [hS, hB, hV' (κ / 2) (κ / 4) (by linarith) (by linarith), hV' 1 (κ ^ 2 / 4) one_pos (by positivity)] with n a1 a2 a3 a4
    exact ⟨hc n a1, hi n a1, (hΓ n a1).1, hne n a1, h0 n a1, h1 n a1, a2.1.1, a2.1.2.2.2.1, a2.1.2.2.2.2, h2, h3, a4.1.2.1, a3.2.1, a3.2.2⟩
  -- the neighbourhoods in the two coordinates
  have hcs : ∀ κ, 0 < κ → κ ≤ 1 / 4 → ∀ᶠ n in 𝒰, ∀ e, (∀ t ∈ neckSet (fun e => f e n) (Γ n) κ, t ∈ ((V n).2 e).source ∧ ‖(V n).2 e t‖ < 2 * κ ∧ ‖(V n).1‖ < 2 * κ * ‖(V n).2 e t‖) := fun κ h2 h3 => by
    filter_upwards [hP κ h2 (by linarith)] with n hn
    refine Fin.forall_fin_two.2 ⟨fun t ht => hn.neckSet_subset_coord ht, fun t ht => ?_⟩
    obtain ⟨a1, a2, a3⟩ := hn.neckSet_subset_coord ht
    obtain ⟨a4, a5⟩ := hn.partner a1
    have hc0 := hn.c_pos
    have a6 : 0 < ‖(V n).2 0 t‖ := (mul_pos_iff_of_pos_left (by linarith)).1 (hc0.trans a3)
    rw [a5, norm_div]
    refine ⟨a4, by rwa [div_lt_iff₀ a6], ?_⟩
    rw [← mul_div_assoc, lt_div_iff₀ a6]; nlinarith
  refine ⟨fun n => (V n).1, fun e n => cutTarget ((V n).2 e) _ (isOpen_neckTarget (V n).1), ?_, hB.mono fun n hn => hn.1.1, fun e => ⟨?_, ?_, fun κ ε h2 h3 => ?_, fun κ ε h2 h3 => ?_, fun κ h2 h3 => ?_, fun κ h2 h3 => ?_⟩, ?_, ?_⟩
  · refine tendsto_zero_iff_norm_tendsto_zero.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
    filter_upwards [hV' 1 ε one_pos hε] with n hn; rw [Real.dist_0_eq_abs, abs_norm]; exact hn.1.2.1
  · filter_upwards [hB] with n hn; exact cutTarget_hol (hn.1.2.2.1 e)
  · filter_upwards [hB] with n hn
    rw [cutTarget_target, hn.1.2.2.2.1]
    exact inter_eq_right.2 fun z hz => ⟨by have := hz.2.resolve_left hn.1.1; linarith [norm_nonneg (V n).1], hz.1.trans (by norm_num)⟩
  · filter_upwards [hV' κ (min ε (κ / 2)) h2 (by positivity)] with n hn z h4 h5
    obtain ⟨a1, a2⟩ := hn.2.1 e z h4 (by linarith)
    have a3 := norm_sub_norm_le ((V n).2 e (f e n z)) z
    have a4 := norm_sub_norm_le z ((V n).2 e (f e n z))
    rw [norm_sub_rev] at a4
    have a5 := hn.1.2.1
    have a6 := min_le_right ε (κ / 2)
    exact ⟨cutTarget_source.2 ⟨a1, by linarith, Or.inr (by linarith)⟩, a2.trans (min_le_left _ _)⟩
  · filter_upwards [hV' κ ε h2 h3] with n hn; exact hn.2.2 e
  · filter_upwards [hcs κ h2 h3] with n hn t ht
    obtain ⟨a1, a2, a3⟩ := hn e t ht
    exact ⟨cutTarget_source.2 ⟨a1, by linarith, Or.inr (by nlinarith [norm_nonneg ((V n).2 e t)])⟩, a2, Or.inr a3⟩
  · filter_upwards [hP κ h2 (by linarith), hS] with n hn hnS t ht h4 h5
    have h6 := h5.resolve_left hn.c_ne
    have h7 := hn.coord_subset_neckSet (hop n hnS _ (by linarith) (by linarith))
    have h8 := (cutTarget_source.1 ht).1
    have hc0 := hn.c_pos
    have key : ∀ e, t ∈ ((V n).2 e).source → ‖(V n).2 e t‖ < κ → ‖(V n).1‖ < κ * ‖(V n).2 e t‖ → t ∈ coordSet ((V n).2 0) (V n).1 κ := by
      refine Fin.forall_fin_two.2 ⟨fun a1 a2 a3 => ⟨a1, a2, a3⟩, fun a1 a2 a3 => ?_⟩
      -- the point in the coordinate at the other end
      have b1 := ((V n).2 1).map_source a1
      rw [hn.target] at b1
      have b2 : 0 < ‖(V n).2 1 t‖ := by linarith [b1.1]
      have b3 : ‖(V n).1 / (V n).2 1 t‖ = ‖(V n).1‖ / ‖(V n).2 1 t‖ := norm_div _ _
      have b4 : ‖(V n).1‖ / 2 < ‖(V n).1 / (V n).2 1 t‖ := by rw [b3, div_lt_div_iff₀ two_pos b2]; nlinarith [b1.2]
      have b5 : ‖(V n).1 / (V n).2 1 t‖ < 2 := by rw [b3, div_lt_iff₀ b2]; linarith [b1.1]
      have b6 := hn.symm _ b4 b5
      rw [div_div_cancel₀ hn.c_ne, ((V n).2 1).left_inv a1] at b6
      have b7 : (V n).1 / (V n).2 1 t ∈ ((V n).2 0).target := by rw [hn.target]; exact ⟨b4, b5⟩
      have b8 := ((V n).2 0).map_target b7
      have b9 := ((V n).2 0).right_inv b7
      rw [b6] at b8 b9
      refine ⟨b8, ?_, ?_⟩ <;> rw [b9, b3]
      · rwa [div_lt_iff₀ b2]
      · rw [← mul_div_assoc, lt_div_iff₀ b2]; nlinarith
    exact h7 (key e h8 h4 h6)
  · filter_upwards [hB] with n hn z h2 h3
    exact hn.1.2.2.2.2 z (by linarith [norm_nonneg (V n).1]) (by linarith)
  · filter_upwards [hB] with n hn z h2 h3
    have hc0 : 0 < ‖(V n).1‖ := norm_pos_iff.2 hn.1.1
    have hz : 0 < ‖z‖ := hc0.trans h2
    have h4 := hn.1.2.2.2.2 ((V n).1 / z) (by rw [norm_div, div_lt_div_iff₀ two_pos hz]; nlinarith) (by rw [norm_div, div_lt_iff₀ hz]; linarith)
    rw [div_div_cancel₀ hn.1.1] at h4
    exact h4.symm

end SFT
