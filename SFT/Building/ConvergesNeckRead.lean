import SFT.Building.ConvergesNeckPoints
import SFT.Building.AreaStrip
import SFT.Building.PiecesNearWalkConst

/-!
# The cylinders in convergent buildings at the special points of the limit

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 7.3 and 10.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*
(arXiv 1808.07147), Lecture 10 and Theorem 11.3.

Let the buildings `B_n` converge to `B`, let their domains be glued from the domain `S` of `B` (`DomRep`), and let `z` be a puncture or a nodal point of `B`. The polar coordinates `(s, t)` of the disc of `z`
give a cylinder `[0, R_n) × S¹` in the domain of `B_n` if the neck at `z` is glued with length `R_n`, and `[0, ∞) × S¹` if it is not glued (`DomRep.InNeck`).

* `DomRep.strip`: the cylinder; **`DomRep.eventually_strip`**: it is holomorphic, and avoids the punctures and the nodal points of `B_n`; `DomRep.eventually_strip_injective`: it is injective.
* `DomRep.cylA`, `DomRep.cylU`: the map of `B_n` along the cylinder, with the shift of the floor of `z`; **`DomRep.eventually_curveHol`**: it is `J̃`-holomorphic.
* **`DomRep.eventually_area_le`**: the integral of `u_n^*ω` over a part of the cylinder is at most the `ω`-area of `B_n`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Fintype I] {X : I → NodalSurface 0}
  {𝒟 : ∀ c, SmallDiskStructure (X c)} {δ₀ : OrbitsStar H → ℝ} {B : BuildingData H (NodedSurface.sigma X)} {P F₀ : Set (NodedSurface.sigma X).S}

namespace DomRep

variable {ι : Type} {𝒰 : Ultrafilter ι} {Z : ι → I → NodalSurface 0} {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))}
  {Λ : GeometricLim Φ B Bn} {𝓕 : BuildingFamily B P F₀} (R : DomRep Λ 𝓕) {J : H.CompatibleJ}

/-! ## 1. The cylinders in the domains -/

/-- The point `(s, t)` of the disc of `z`, in the domain of `B_n`. -/
def strip (i : ι) (z : (NodedSurface.sigma X).S) (p : ℝ × ℝ) : (NodedSurface.sigma (Z i)).S := R.pnt i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p)

/-- `(s, t)` belongs to the neck at `z`: `0 ≤ s`, and `s < R_n` if the neck is glued with length `R_n`. -/
def InNeck (i : ι) (z : (NodedSurface.sigma X).S) (p : ℝ × ℝ) : Prop := 0 ≤ p.1 ∧ ((R.cc i).at' z ≠ 0 → ‖(R.cc i).at' z‖ < ‖expPolar p‖)

theorem strip_add_one (i : ι) (z : (NodedSurface.sigma X).S) (s t : ℝ) : R.strip i z (s, t + 1) = R.strip i z (s, t) := congrArg (R.pnt i) (NodedSurface.polar_add_one _ _ s t)

/-- The structures `j(v_n)` are equal to `j` on the discs. -/
theorem eventually_str (hB : B.IsShape) : ∀ᶠ i in 𝒰, ∀ z ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts, ∀ y ∈ (𝓕.𝔅.chart z).symm '' closedBall 0 1,
    ((𝓕.S.G y.1).𝔡.j (R.v i y.1)).J y.2 = (X y.1).j.J y.2 := by
  have h1 : ∀ᶠ i in 𝒰, ∀ c, R.v i c ∈ (𝓕.S.G c).𝔡.V := eventually_all.2 fun c =>
    (tendsto_pi_nhds.1 R.v_lim c).eventually ((𝓕.S.G c).𝔡.isOpen_V.mem_nhds (𝓕.S.G c).𝔡.zero_mem)
  filter_upwards [h1, eventually_all.2 fun c => (R.rep c).iso] with i hi h2 z hz y hy
  rcases free_or_nodal hz with h | h
  · obtain ⟨c, y⟩ := y
    exact 𝓕.free_agrees z h c y (by rwa [← chart_free h]) _ (hi c)
  · obtain ⟨hk, -⟩ := h2 z.1
    have hc : 𝓕.𝔅.chart z = sigmaChart z.1 ((𝓕.𝔅.𝒟 z.1).chart ⟨z.2, h⟩) := chart_iface hB 𝓕.𝔅 ⟨z.2, h⟩
    rw [hc, image_nodal] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    exact hk _ q hq

/-- **The cylinders are holomorphic** and avoid the punctures and the nodal points. -/
theorem eventually_strip (hB : B.IsShape) : ∀ᶠ i in 𝒰, ∀ z ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts, ∀ p, R.InNeck i z p →
    HolStrip (NodedSurface.sigma (Z i)).j (R.strip i z) p ∧ R.strip i z p ∉ (Bn i).punct ∧ R.strip i z p ∉ (NodedSurface.sigma (Z i)).nodalPts := by
  filter_upwards [R.exists_iso, eventually_all.2 fun c => (R.rep c).iso, R.eventually_str hB, eventually_all.2 fun c => eventually_all.2 fun x => ((R.at_lim c x).norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact one_pos))),
    R.eventually_notMem_nodal, R.eventually_notMem_punct hB] with i h1 h2 h3 h4 h5 h6 z hz p hp
  choose hk e' he' using h2
  obtain ⟨e, he⟩ := h1 (R.cc i) _ hk rfl rfl
  set y := (NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p with hy
  have hw : expPolar p ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, hp.1])
  obtain ⟨hc1, hc2⟩ := 𝓕.𝔅.isHolChart hz
  have hd : y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (R.cc i) := polar_mem_dom_of 𝓕.𝔅 hB (fun c x => (h4 c x).le) hz hp.1 hp.2
  have hns := polar_notMem_special 𝓕.𝔅 hz hp.1
  have hj : (MultiDisks.withK fun c => (𝓕.S.G c).𝔡.j (R.v i c)).j.J y = (NodedSurface.sigma X).j.J y := h3 z hz y ⟨_, hw, rfl⟩
  have k1 : HolStrip (MultiDisks.withK fun c => (𝓕.S.G c).𝔡.j (R.v i c)).j ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z)) p := (holStrip_polar hc1 (hc2 hw)).change hj
  have k2 : HolStrip (MultiDisks.glued 𝓕.𝔅.𝒟 (R.cc i) hk).j (fun q => MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) q)) p :=
    HolStrip.comp (M := (MultiDisks.withK fun c => (𝓕.S.G c).𝔡.j (R.v i c)).S) (M' := (MultiDisks.glued 𝓕.𝔅.𝒟 (R.cc i) hk).S) (f := MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk) k1 (MultiDisks.contMDiffAt_proj hk hd) fun v => MultiDisks.D_J hk hd v
  have k3 : HolStrip (NodedSurface.sigma (Z i)).j (fun q => e.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) q))) p :=
    HolStrip.comp k2 (e.φ.contMDiff _) fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (e.holo _)
  have hf : R.strip i z = fun q => e.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) q)) := funext fun q => (he _ _).1.symm
  refine ⟨hf ▸ k3, h6 y hd (fun h => hns (Or.inr h)) fun h => hns (Or.inl h), fun h => ?_⟩
  exact h5 y.1 y.2 hd (fun h => hns (Or.inr (mem_nodalPts_sigma.2 h))) (mem_nodalPts_sigma.1 h)

/-- **The cylinders are injective**, up to the period. -/
theorem eventually_strip_injective (hB : B.IsShape) : ∀ᶠ i in 𝒰, ∀ z ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts, ∀ p q, R.InNeck i z p → R.InNeck i z q → R.strip i z p = R.strip i z q → expPolar p = expPolar q := by
  filter_upwards [R.exists_iso, eventually_all.2 fun c => (R.rep c).iso, eventually_all.2 fun c => eventually_all.2 fun x => ((R.at_lim c x).norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact one_pos)))] with
    i h1 h2 h4 z hz p q hp hq h
  choose hk e' he' using h2
  obtain ⟨e, he⟩ := h1 (R.cc i) _ hk rfl rfl
  have hw : ∀ p : ℝ × ℝ, 0 ≤ p.1 → expPolar p ∈ closedBall (0 : ℂ) 1 := fun p hp => by
    rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  obtain ⟨-, hc2⟩ := 𝓕.𝔅.isHolChart hz
  have hd : ∀ p, R.InNeck i z p → (NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (R.cc i) := fun p hp => polar_mem_dom_of 𝓕.𝔅 hB (fun c x => (h4 c x).le) hz hp.1 hp.2
  have h5 : MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p) = MultiDisks.proj 𝓕.𝔅.𝒟 (R.cc i) hk ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) q) :=
    e.injective ((he _ _).1.trans (h.trans (he _ _).1.symm))
  rcases (MultiDisks.proj_eq_iff hk (hd p hp) (hd q hq)).1 h5 with h6 | h6
  · exact (𝓕.𝔅.chart z).symm.injOn (hc2 (hw p hp.1)) (hc2 (hw q hq.1)) h6
  · exfalso
    obtain ⟨c, x, -, h7, h8⟩ := h6.exists_discs
    have h9 : ∀ x : nodalPts (X c), ∀ p, 0 ≤ p.1 → (NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p ∈ Sigma.mk c '' (𝓕.𝔅.𝒟 c).cdisk x 1 → z = inc X c x.1 := fun x p hp h => by
      have hx : inc X c x.1 ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts := Or.inr (mem_nodalPts_sigma.2 x.2)
      refine by_contra fun hne => Set.disjoint_left.1 (𝓕.𝔅.disjoint_disc hz hx hne) ⟨_, hw p hp, rfl⟩ ?_
      have hc : 𝓕.𝔅.chart (inc X c x.1) = sigmaChart c ((𝓕.𝔅.𝒟 c).chart x) := chart_iface hB 𝓕.𝔅 x
      rw [hc, image_nodal]; exact h
    have h10 : (inc X c x.1 : (NodedSurface.sigma X).S) = inc X c (partner x).1 := (h9 x p hp.1 h7).symm.trans (h9 _ q hq.1 h8)
    exact partner_ne_coe x (sigma_mk_injective h10).symm

/-! ## 2. The maps -/

/-- The `ℝ`-component of `B_n` along the cylinder at `z`, with the shift of the floor of `z`. -/
def cylA (i : ι) (z : (NodedSurface.sigma X).S) (p : ℝ × ℝ) : ℝ := (Bn i).a (R.strip i z p) - Λ.s (B.floor z) i

/-- The `Q`-component of `B_n` along the cylinder at `z`. -/
def cylU (i : ι) (z : (NodedSurface.sigma X).S) (p : ℝ × ℝ) : Q := (Bn i).u (R.strip i z p)

theorem cylA_add_one (i : ι) (z : (NodedSurface.sigma X).S) (s t : ℝ) : R.cylA i z (s, t + 1) = R.cylA i z (s, t) := by rw [cylA, cylA, strip_add_one]

theorem cylU_add_one (i : ι) (z : (NodedSurface.sigma X).S) (s t : ℝ) : R.cylU i z (s, t + 1) = R.cylU i z (s, t) := by rw [cylU, cylU, strip_add_one]

variable (hB : B.IsShape) (hBn : ∀ n, (Bn n).IsBuilding 3 δ₀)
  (hh : ∀ n, ∀ x ∉ (Bn n).punct, x ∉ (NodedSurface.sigma (Z n)).nodalPts → ∀ v, (NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x ((NodedSurface.sigma (Z n)).j.J x v) =
      J.Jtilde ((Bn n).u x) ((NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x v))
include hB hBn hh

/-- **The maps along the cylinders are holomorphic.** -/
theorem eventually_curveHol : ∀ᶠ i in 𝒰, ∀ z ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts, ∀ p, R.InNeck i z p → CurveHol J (R.cylA i z) (R.cylU i z) p := by
  filter_upwards [R.eventually_strip hB] with i h z hz p hp
  obtain ⟨h1, h2, h3⟩ := h z hz p hp
  exact (((hBn i).cylHol J (hh i) h2 h3).sub_const (Λ.s (B.floor z) i)).strip h1

/-- **The maps along the cylinders**, on an interval. -/
theorem eventually_isJCyl : ∀ᶠ i in 𝒰, ∀ z ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts, ∀ S : Set ℝ, (∀ s ∈ S, ∀ t, R.InNeck i z (s, t)) → IsJCyl J S (R.cylA i z) (R.cylU i z) := by
  filter_upwards [R.eventually_curveHol hB hBn hh] with i h z hz S hS
  exact isJCyl_of_curveHol (fun p hp => h z hz p (hS p.1 hp p.2)) (R.cylA_add_one i z) (R.cylU_add_one i z)

/-- **The area of a part of a cylinder** is at most the `ω`-area of `B_n`. -/
theorem eventually_area_le (hδ : ∀ o, 0 < δ₀ o) : ∀ᶠ i in 𝒰, ∀ z ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts, ∀ s₀ s₁ : ℝ, (∀ s ∈ Icc s₀ s₁, ∀ t, R.InNeck i z (s, t)) → ∀ τ,
    ∫ q in Icc s₀ s₁ ×ˢ Icc τ (τ + 1), cylOm H (R.cylU i z) q ≤ (NodedSurface.sigma (Z i)).surfaceIntegral (pullOm H.om (Bn i).u) := by
  filter_upwards [R.eventually_strip hB, R.eventually_strip_injective hB, R.eventually_isJCyl hB hBn hh] with i h1 h2 h3 z hz s₀ s₁ hs τ
  have e : (Icc s₀ s₁ ×ˢ Icc τ (τ + 1) : Set (ℝ × ℝ)) =ᵐ[volume] Ioo s₀ s₁ ×ˢ Ioo τ (τ + 1) := Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm Ioo_ae_eq_Icc.symm
  rw [setIntegral_congr_set e]
  have hn : ∀ p ∈ Ioo s₀ s₁ ×ˢ Ioo τ (τ + 1), R.InNeck i z p := fun p hp => hs p.1 (Ioo_subset_Icc_self hp.1) p.2
  refine (hBn i).setIntegral_cylOm_le hδ J (hh i) (κ := R.strip i z) (isOpen_Ioo.prod isOpen_Ioo) (fun p hp => (h1 z hz p (hn p hp)).1.1.mdifferentiableAt (by simp)) (fun p hp q hq hpq => ?_) (fun p hp => (h1 z hz p (hn p hp)).2) fun p hp => ?_
  · obtain ⟨e1, k, e2⟩ := expPolar_injOn (h2 z hz p q (hn p hp) (hn q hq) hpq)
    have b1 := hp.2; have b2 := hq.2
    have b3 : (-1 : ℝ) < k := by have := b1.1; have := b2.2; linarith
    have b4 : (k : ℝ) < 1 := by have := b1.2; have := b2.1; linarith
    have b5 : k = 0 := by
      have c1 : (-1 : ℤ) < k := by exact_mod_cast b3
      have c2 : k < 1 := by exact_mod_cast b4
      omega
    exact Prod.ext e1 (by rw [e2, b5]; simp)
  · obtain ⟨D, hD, -, -, h4⟩ := (h3 z hz (Icc s₀ s₁) hs).jeq (p := p) (Ioo_subset_Icc_self hp.1)
    have h5 := om_nonneg_J J (R.cylU i z p) (D (0, 1)) (fderiv ℝ (R.cylA i z) p (0, 1))
    change 0 ≤ H.om (R.cylU i z p) ![(dPl (R.cylU i z) p (1, 0) : E), (dPl (R.cylU i z) p (0, 1) : E)]
    rw [← hD, h4]
    have h6 : ∀ x y : E, H.om (R.cylU i z p) ![x, y] = -H.om (R.cylU i z p) ![y, x] := fun x y => two_swap _ _ _
    rw [h6, ← twoL_apply, ← map_neg, twoL_apply]
    refine h5.trans_eq (congrArg (fun x : E => H.om (R.cylU i z p) ![D (0, 1), x]) ?_)
    rw [neg_sub, neg_smul, sub_neg_eq_add, add_comm]

end DomRep

end SFT
