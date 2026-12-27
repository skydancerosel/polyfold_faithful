import SFT.Building.IndexGlueHomotopy
import SFT.Building.ChartData

/-!
# The glued surface as a surface glued along necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.2 and 10.1; preparation for the first Chern number of a glued building.

Let `S_a` be the surface glued from `S` with discs `𝒟` and parameters `a`.

* `neckPar`: numbers `(R, ϑ)` with `a = e^{-2π(R + iϑ)}`.
* **`gluedGeom`**: `S_a` with the projection `S° → S_a` as a `GlueGeom`: the glued points are the nodal points with `a ≠ 0`, the necks have the length `R` and the twist `ϑ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Glue

open BuildingDisks SmallDiskStructure

open Classical in
/-- Numbers `(R, ϑ)` with `e^{-2π(R + iϑ)} = ζ`. -/
def neckPar (ζ : ℂ) : ℝ × ℝ := if h : ζ ≠ 0 then (General.exists_expPolar h).choose else 0

lemma expPolar_neckPar {ζ : ℂ} (h : ζ ≠ 0) : expPolar (neckPar ζ) = ζ := by
  rw [neckPar, dif_pos h]; exact (General.exists_expPolar h).choose_spec

/-- Long necks for small parameters. -/
lemma le_neckPar {ζ : ℂ} (h : ζ ≠ 0) {R : ℝ} (hR : ‖ζ‖ ≤ Real.exp (-2 * Real.pi * R)) : R ≤ (neckPar ζ).1 := by
  have h1 := expPolar_neckPar h
  rw [← h1, General.norm_expPolar', Real.exp_le_exp] at hR
  nlinarith [Real.pi_pos]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} (𝔅 : BuildingDisks B) (a : MultiPar Y) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))

variable {𝔅 a}

lemma polar_nodal {c : I} (x : nodalPts (Y c)) (p : ℝ × ℝ) :
    (NodedSurface.sigma Y).polar (𝔅.chart ⟨c, x.1⟩) p = ⟨c, (𝔅.𝒟 c).pt x (expPolar p)⟩ := by
  have h1 : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∉ B.neg ∪ B.pos := fun h =>
    Set.disjoint_left.1 (𝔅.free_nodal _ h c x) (chart_free (𝔅 := 𝔅) h ▸ 𝔅.mem_disc (Or.inl (by
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inl h)))) ⟨x.1, self_mem_cdisk x zero_le_one, rfl⟩
  rw [chart_nodal' x h1, NodedSurface.polar, sigmaChart_symm]
  rfl

/-- A point of the closed punctured disc at a nodal point. -/
lemma polar_mem_disc {z : (NodedSurface.sigma Y).S} (hz : z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    (NodedSurface.sigma Y).polar (𝔅.chart z) p ∈ (𝔅.chart z).symm '' closedBall 0 1 ∧ (NodedSurface.sigma Y).polar (𝔅.chart z) p ≠ z := by
  have h1 : expPolar p ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, General.norm_expPolar', Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
  refine ⟨⟨_, h1, rfl⟩, fun h => expPolar_ne_zero p ?_⟩
  have h2 := (𝔅.isHolChart hz).2 h1
  rw [← (𝔅.chart z).right_inv h2, show (𝔅.chart z).symm (expPolar p) = z from h, (𝔅.isHolChart hz).1.2.1]

lemma at_ne_of_nodes {z z' : (NodedSurface.sigma Y).S} (h : s(z, z') ∈ (NodedSurface.sigma Y).nodes) : a.at' z = a.at' z' := a.at_eq_of_mem_nodes h

/-- The other point of a nodal pair. -/
def partnerS (z : (NodedSurface.sigma Y).S) : (NodedSurface.sigma Y).S := by
  classical exact if h : z.2 ∈ nodalPts (Y z.1) then ⟨z.1, (partner ⟨z.2, h⟩).1⟩ else z

lemma partnerS_mk {c : I} (x : nodalPts (Y c)) : partnerS (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) = ⟨c, (partner x).1⟩ := dif_pos x.2

lemma partnerS_nodes {c : I} (x : nodalPts (Y c)) : s((⟨c, x.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner x).1⟩) ∈ (NodedSurface.sigma Y).nodes := mem_nodes_sigma.2 ⟨c, x, rfl, rfl⟩

variable (a) in
/-- The glued points: the nodal points with `a ≠ 0`. -/
def gluedPts : Finset (NodedSurface.sigma Y).S := (((NodedSurface.sigma Y).finite_nodalPts).subset (sep_subset _ fun z => a.at' z ≠ 0)).toFinset

lemma mem_gluedPts {z : (NodedSurface.sigma Y).S} : z ∈ gluedPts a ↔ z ∈ (NodedSurface.sigma Y).nodalPts ∧ a.at' z ≠ 0 := by simp [gluedPts]

lemma exists_of_gluedPts {z : (NodedSurface.sigma Y).S} (h : z ∈ gluedPts a) : ∃ (c : I) (x : nodalPts (Y c)), z = ⟨c, x.1⟩ ∧ (a c).at' x ≠ 0 := by
  obtain ⟨h1, h2⟩ := mem_gluedPts.1 h
  obtain ⟨c, z⟩ := z
  exact ⟨c, ⟨z, nodal_piece.1 h1⟩, rfl, by rwa [← a.at_mk]⟩

lemma mk_mem_gluedPts {c : I} {x : nodalPts (Y c)} (h : (a c).at' x ≠ 0) : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ gluedPts a :=
  mem_gluedPts.2 ⟨nodal_piece.2 x.2, by rwa [a.at_mk]⟩

/-- On the half necks the points lie in `S°` and not in the core. -/
lemma polar_mem_dom {c : I} {x : nodalPts (Y c)} (h : (a c).at' x ≠ 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 < (neckPar ((a c).at' x)).1) :
    (⟨c, (𝔅.𝒟 c).pt x (expPolar p)⟩ : (NodedSurface.sigma Y).S) ∈ MultiDisks.dom 𝔅.𝒟 a ∧ (⟨c, (𝔅.𝒟 c).pt x (expPolar p)⟩ : (NodedSurface.sigma Y).S) ∉ MultiDisks.core 𝔅.𝒟 a := by
  have h1 : ‖expPolar p‖ ≤ 1 := by rw [General.norm_expPolar', Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
  have h2 : (𝔅.𝒟 c).chart x ((𝔅.𝒟 c).pt x (expPolar p)) = expPolar p := ((𝔅.𝒟 c).chart x).right_inv (mem_target h1)
  have h3 : (𝔅.𝒟 c).pt x (expPolar p) ∈ (𝔅.𝒟 c).cdisk x 1 := ⟨((𝔅.𝒟 c).chart x).map_target (mem_target h1), h2.symm ▸ h1⟩
  refine ⟨fun y hy hyp => ?_, fun h' => h' x h h3⟩
  obtain rfl := eq_of_mem h3 (cdisk_mono ((a c).norm_lt y).le hyp)
  have h4 : ‖expPolar p‖ ≤ ‖(a c).at' x‖ := h2 ▸ hyp.2
  rw [← expPolar_neckPar h, General.norm_expPolar', General.norm_expPolar', Real.exp_le_exp] at h4
  nlinarith [Real.pi_pos]

/-- The points which are neither on a disc of a glued point nor one of them lie in the core. -/
lemma mem_core_of_polar {y : (NodedSurface.sigma Y).S} (h1 : ∀ z ∈ gluedPts a, y ≠ z) (h2 : ∀ z ∈ gluedPts a, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (NodedSurface.sigma Y).polar (𝔅.chart z) p ≠ y) :
    y ∈ MultiDisks.core 𝔅.𝒟 a := fun x hx hy => by
  have h3 := mk_mem_gluedPts hx
  have h0 : (𝔅.𝒟 y.1).chart x y.2 ≠ 0 := fun h0 => h1 _ h3 (by
    have h4 : y.2 = x.1 := ((𝔅.𝒟 y.1).chart x).injOn hy.1 ((𝔅.𝒟 y.1).mem x) (h0.trans ((𝔅.𝒟 y.1).zero x).symm)
    exact Sigma.ext rfl (heq_of_eq h4))
  obtain ⟨p, hp⟩ := General.exists_expPolar h0
  have h5 : 0 ≤ p.1 := by
    have h6 := hy.2
    rw [← hp, General.norm_expPolar', Real.exp_le_one_iff] at h6
    nlinarith [Real.pi_pos]
  refine h2 _ h3 p h5 ((polar_nodal x p).trans (Sigma.ext rfl (heq_of_eq ?_)))
  change ((𝔅.𝒟 y.1).chart x).symm (expPolar p) = y.2
  rw [hp]; exact ((𝔅.𝒟 y.1).chart x).left_inv hy.1

/-- The two sides of a neck. -/
lemma proj_neck {c : I} {x : nodalPts (Y c)} (h : (a c).at' x ≠ 0) (hR : 0 < (neckPar ((a c).at' x)).1) (t : ℝ) :
    MultiDisks.proj 𝔅.𝒟 a hk ⟨c, (𝔅.𝒟 c).pt x (expPolar ((neckPar ((a c).at' x)).1 / 2, t))⟩ =
      MultiDisks.proj 𝔅.𝒟 a hk ⟨c, (𝔅.𝒟 c).pt (partner x) (expPolar ((neckPar ((a c).at' x)).1 / 2, (neckPar ((a c).at' x)).2 - t))⟩ := by
  set q := neckPar ((a c).at' x) with hq
  have h1 := (MultiDisks.rel_polar_iff (𝒟 := 𝔅.𝒟) x (R := q.1) (ϑ := q.2) (s := q.1 / 2) (t := t) (s' := -(q.1 / 2)) (t' := t - q.2) (expPolar_neckPar h).symm (by linarith) (by linarith)).2
    ⟨by ring, 0, by push_cast; ring⟩
  have h2 : (-(-(q.1 / 2), t - q.2) : ℝ × ℝ) = (q.1 / 2, q.2 - t) := by ext <;> simp
  rw [h2] at h1
  exact h1.proj_eq hk

/-- **The glued surface** with the projection. -/
def gluedGeom {P : Set (NodedSurface.sigma Y).S} {P' : Set (MultiDisks.glued 𝔅.𝒟 a hk).S} (hP : (NodedSurface.sigma Y).nodalPts ⊆ P)
    (hsep : ∀ z ∈ (NodedSurface.sigma Y).nodalPts, ∀ w ∈ P, w ∈ (𝔅.chart z).symm '' closedBall 0 1 → w = z) (hR : ∀ z ∈ gluedPts a, 4 ≤ (neckPar (a.at' z)).1)
    (hP' : ∀ ζ ∈ P', ∃ q ∈ P, q ∈ MultiDisks.core 𝔅.𝒟 a ∧ MultiDisks.proj 𝔅.𝒟 a hk q = ζ) : GlueGeom (NodedSurface.sigma Y) (MultiDisks.glued 𝔅.𝒟 a hk) P P' where
  pr := MultiDisks.proj 𝔅.𝒟 a hk
  N := gluedPts a
  sub z hz := hP (mem_gluedPts.1 hz).1
  φ := 𝔅.chart
  hol z _ := chart_hol z
  S₀ := 0
  m z := (neckPar (a.at' z)).1 / 2
  hm z hz := by have := hR z hz; linarith
  target z hz p hp := (𝔅.isHolChart (Or.inr (mem_gluedPts.1 hz).1)).2 (by
    rw [mem_closedBall_zero_iff, General.norm_expPolar', Real.exp_le_one_iff]; nlinarith [Real.pi_pos])
  sep z hz w hw p hp h := by
    have hz' := (mem_gluedPts.1 hz).1
    obtain ⟨h1, h2⟩ := polar_mem_disc (𝔅 := 𝔅) (Or.inr hz' : z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) hp
    exact h2 (h.trans (hsep z hz' w hw (h ▸ h1)))
  disj z hz w hw hne p q hp hq h := by
    have h1 := (polar_mem_disc (𝔅 := 𝔅) (Or.inr (mem_gluedPts.1 hz).1 : z ∈ B.punct ∪ _) hp).1
    have h2 := (polar_mem_disc (𝔅 := 𝔅) (Or.inr (mem_gluedPts.1 hw).1 : w ∈ B.punct ∪ _) hq).1
    exact Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inr (mem_gluedPts.1 hz).1) (Or.inr (mem_gluedPts.1 hw).1) hne) h1 (h ▸ h2)
  smooth_core y hy h := by
    have h1 : y ∈ MultiDisks.core 𝔅.𝒟 a := mem_core_of_polar (fun z hz h' => hy (h' ▸ hP (mem_gluedPts.1 hz).1)) h
    refine ⟨MultiDisks.contMDiffAt_proj hk (MultiDisks.core_subset_dom h1), fun h' => ?_⟩
    obtain ⟨q, h2, h3, h4⟩ := hP' _ h'
    exact hy (MultiDisks.eq_of_proj_eq hk h3 (MultiDisks.core_subset_dom h1) h4 ▸ h2)
  smooth_neck z hz p hp hpm := by
    obtain ⟨c, x, rfl, h0⟩ := exists_of_gluedPts hz
    have h1 := hR _ hz
    rw [a.at_mk] at h1 hpm
    obtain ⟨h2, h3⟩ := polar_mem_dom (𝔅 := 𝔅) h0 hp (by linarith)
    rw [polar_nodal]
    refine ⟨MultiDisks.contMDiffAt_proj hk h2, fun h' => ?_⟩
    obtain ⟨q, -, h5, h4⟩ := hP' _ h'
    exact h3 (MultiDisks.eq_of_proj_eq hk h5 h2 h4 ▸ h5)
  τ := partnerS
  θ z := (neckPar (a.at' z)).2
  τ_mem z hz := by
    obtain ⟨c, x, rfl, h0⟩ := exists_of_gluedPts hz
    rw [partnerS_mk]; exact mk_mem_gluedPts (by rwa [PlumbingPar.at_partner])
  τ_τ z hz := by
    obtain ⟨c, x, rfl, h0⟩ := exists_of_gluedPts hz
    rw [partnerS_mk, partnerS_mk, partner_partner]
  τ_ne z hz h := by
    obtain ⟨c, x, rfl, h0⟩ := exists_of_gluedPts hz
    rw [partnerS_mk] at h
    exact partner_ne x (Subtype.ext (sigma_mk_injective (β := fun c => (Y c).S) h))
  m_τ z hz := by
    obtain ⟨c, x, rfl, h0⟩ := exists_of_gluedPts hz
    rw [partnerS_mk, a.at_mk, a.at_mk, PlumbingPar.at_partner]
  neck z hz t := by
    obtain ⟨c, x, rfl, h0⟩ := exists_of_gluedPts hz
    have h1 := hR _ hz
    rw [a.at_mk] at h1
    rw [partnerS_mk, polar_nodal, polar_nodal, a.at_mk]
    exact proj_neck hk h0 (by linarith) t

end SFT.Glue
