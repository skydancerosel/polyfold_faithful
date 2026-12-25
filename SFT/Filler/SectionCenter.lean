import SFT.Building.MapSpaceGroup
import SFT.Building.GluedTarget

/-!
# A smooth building is a smooth point of the space of maps

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.1.

* `stdVal_unique`: the constant and the loop of the asymptotic cylinder of a map are determined by the map.
* `isMapWith_center`: a building of class `(3 + l, δ_l)` is of this class as an element of the space of maps, with the same parameters for all `l`.
* **`center_mem_smooth`**: a building of all classes is a smooth point of the space of maps.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {v₀ : (ZSp δ hB N) 0}

/-- Two asymptotic cylinders of one map are equal. -/
theorem stdVal_unique {f : ℝ × ℝ → ℝ × RN N} {ε T : ℝ} {k : ℕ} {g : S¹ → RN N} {c c' m m' : ℝ} {k₁ k₂ : ℕ} {d₁ d₂ : ℝ} (h1' : 3 ≤ k₁) (h2' : 3 ≤ k₂)
    (h1 : P1WiEnd k₁ d₁ fun p => f p - stdVal ε T k g c m p) (h2 : P1WiEnd k₂ d₂ fun p => f p - stdVal ε T k g c' m' p) (p : ℝ × ℝ) :
    stdVal ε T k g c m p = stdVal ε T k g c' m' p := by
  have key : ∀ {k₁ : ℕ} {d₁ c m : ℝ}, 3 ≤ k₁ → P1WiEnd k₁ d₁ (fun p => f p - stdVal ε T k g c m p) → ∀ r > 0, ∃ s, ∀ q : ℝ × ℝ, s ≤ q.1 → ‖f q - stdVal ε T k g c m q‖ < r :=
    fun {k₁ d₁ c m} hk h r hr => by
      obtain ⟨s, hs⟩ := (show EndClass k₁ d₁ (fun p => f p - stdVal ε T k g c m p) 0 from P1WiEnd.congr h (s₁ := 0) fun p _ => (sub_zero _).symm).eventually hk (ball_mem_nhds 0 hr)
      exact ⟨s, fun q hq => mem_ball_zero_iff.1 (hs q hq)⟩
  have h3 : ∀ s, stdVal ε T k g c m (s, p.2) - stdVal ε T k g c' m' (s, p.2) = stdVal ε T k g c m p - stdVal ε T k g c' m' p := fun s => by
    simp only [stdVal, Prod.mk_sub_mk]; congr 1; ring
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun r hr => ?_))
  obtain ⟨s₁, a1⟩ := key h1' h1 (r / 2) (half_pos hr)
  obtain ⟨s₂, a2⟩ := key h2' h2 (r / 2) (half_pos hr)
  have b1 := a1 (max s₁ s₂, p.2) (le_max_left _ _)
  have b2 := a2 (max s₁ s₂, p.2) (le_max_right _ _)
  rw [← h3 (max s₁ s₂), zero_add]
  calc _ = ‖(f (max s₁ s₂, p.2) - stdVal ε T k g c' m' (max s₁ s₂, p.2)) - (f (max s₁ s₂, p.2) - stdVal ε T k g c m (max s₁ s₂, p.2))‖ := by congr 1; abel
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith)

/-- **The class of the centre**, with the parameters of `v₀`. -/
theorem isMapWith_center [T2Space Q] (h₀ : IsCenter 𝔅 L v₀) {l : ℕ} (hl : B.IsBuilding (2 + l + 1) (δ.δ l).δ) : IsMapWith 𝔅 L δ l (ZSp.par v₀) (mapOf δ 𝔅 L hB v₀) := by
  have hk : 3 ≤ 3 + l := Nat.le_add_right 3 l
  have hl' : B.IsBuilding (3 + l) (δ.δ l).δ := by rwa [show 3 + l = 2 + l + 1 by omega]
  have h1 := isMapWith_self (𝔅 := 𝔅) (L := L) (hB := hB) v₀
  have hne : ∀ x ∉ B.punct, ∀ᶠ y in 𝓝 x, y ∉ B.punct ∧ ContinuousAt B.a y ∧ ContinuousAt B.u y := fun x hx =>
    (hB.eventually_nhds hx).mono fun y hy => ⟨hy.1, hB.continuousAt hy.1⟩
  have he : ∀ x ∉ B.punct, mapOf δ 𝔅 L hB v₀ =ᶠ[𝓝 x] fun x => (B.a x, L.emb (B.u x)) := fun x hx => (hne x hx).mono fun y hy => h₀.1 y hy.1
  have hce : ∀ x ∉ B.punct, ∀ᶠ y in 𝓝 x, ContinuousAt (mapOf δ 𝔅 L hB v₀) y := fun x hx => (hne x hx).mono fun y hy => h1.cont y hy.1
  refine ⟨h1.cont, fun x hx hn => ?_, h1.node, fun x hx hn => ?_, fun e => ?_⟩
  · obtain ⟨h2, h3⟩ := hl'.regular x hx hn
    have h4 := (isHlocNear_iff_model ((hne x hx).mono fun y hy => hy.2.1)).1 h2
    have h5 := hloc_comp hk ((hne x hx).mono fun y hy => hy.2.2) h3 L.smooth
    have h6 : SobInvHloc (3 + l) (fun y => ContinuousLinearMap.inl ℝ ℝ (RN N) (B.a y) + ContinuousLinearMap.inr ℝ ℝ (RN N) (L.emb (B.u y))) x :=
      SobInvAt.add (hloc_clm h4 _) (hloc_clm h5 _)
    exact (isHlocNear_iff_model (hce x hx)).2 (hloc_congr h6 ((he x hx).mono fun y hy => by rw [hy]; simp))
  · obtain ⟨y, hy⟩ := hB.exists_isNode hx hn
    obtain ⟨h2, h3, -, -⟩ := hl'.nodal x y hy
    obtain ⟨φ, hφ, h4⟩ := endClass_read_comp hk ((δ.δ l).pos _).le ((hne x hx).mono fun y hy => hy.2.2) h3 L.smooth
    have h5 := (h2.read ((δ.δ l).pos _).le ((hne x hx).mono fun y hy => hy.2.1) hφ).pair h4
    obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (he x hx)
    refine (isClassNear_iff_exists ((δ.δ l).pos _).le (hce x hx)).2 ⟨φ, hφ, ?_⟩
    rw [h₀.1 x hx]
    exact h5.congr (s₁ := s) fun p hp => (hs p hp).2.symm
  · obtain ⟨P, γ, hP, hγ, h2, h3, h4⟩ := L.exists_rep (z := e.pt) fun h => (hB.orbit_none _).1 h e.pt_mem
    obtain ⟨c, θ, h5⟩ : ∃ c θ, (NodedSurface.sigma Y).EndRep (3 + l) ((δ.δ l).δ (some P)) e.sgn P.1 B.a B.u (𝔅.chart e.pt) c (loopRot γ θ) := by
      have h6 := hl'.end_read (by omega) (fun o => ((δ.δ l).pos o).le) (δ.δ l).lt hP (chart_hol (𝔅 := 𝔅) e.pt) hγ
      rcases e with z | z | z
      · exact h6.1 (Or.inr ⟨_, z.2⟩)
      · exact h6.2 (Or.inr ⟨_, z.2⟩)
      · by_cases hz : z.1 ∈ B.pos
        · rw [show PEnd.sgn (.inr (.inr z) : PEnd B) = 1 from if_pos hz]; exact h6.1 (Or.inl hz)
        · rw [show PEnd.sgn (.inr (.inr z) : PEnd B) = -1 from if_neg hz]; exact h6.2 (Or.inl (z.2.resolve_right hz))
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have h6 := end_of_endRep h5 L.smooth
    have h7 := h1.ends e
    rw [h2, h3, h4] at h7
    obtain ⟨s, hs⟩ := (chart_hol (𝔅 := 𝔅) e.pt).exists_polar_mem (hB.eventually_punct e.pt)
    have h8 : P1WiEnd (3 + l) ((δ.δ l).δ (some P)) fun p => mapOf δ 𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) p) - stdVal e.sgn P.1.T P.1.k (L.emb ∘ γ.1) c m p :=
      P1WiEnd.congr h6 (s₁ := s) fun p hp => by rw [h₀.1 _ (hs p hp).2.1]
    rw [h2, h3, h4, hP]
    exact P1WiEnd.congr h8 (s₁ := 0) fun p _ => by rw [stdVal_unique hk le_rfl h8 h7 p]

/-- **A building of all classes is a smooth point of the space of maps.** -/
theorem center_mem_smooth [T2Space Q] (h₀ : IsCenter 𝔅 L v₀) (hl : ∀ l, B.IsBuilding (2 + l + 1) (δ.δ l).δ) :
    ZSp.rest v₀ ∈ ((endSystem δ hB).sp (ℝ × RN N) 3 (Nat.le_succ 2)).smooth := by
  refine ((endSystem δ hB).sp (ℝ × RN N) 3 (Nat.le_succ 2)).mem_smooth_iff.2 fun l => ?_
  obtain ⟨h, hh⟩ := (isMapWith_center h₀ (hl l)).exists_rest hB
  refine ⟨h, EndSystem.ev_injective fun y => ?_⟩
  by_cases hy : y ∈ B.punct
  · exact ((EndSystem.ev_mem _).2.1 _ hy).trans ((EndSystem.ev_mem _).2.1 _ hy).symm
  · have h1 := hh y hy
    rw [mapOf_eq, mapOf_eq, ZSp.par_mk, ZSp.rest_mk] at h1
    exact add_right_cancel h1

end SFT.Filler
