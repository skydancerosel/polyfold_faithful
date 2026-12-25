import SFT.Building.TransitionCore

/-!
# The transition between two charts: the floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 10; blueprint for the stable buildings, 12.1. The isomorphisms are those of HWZ, *Applications of
Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.19.

* `SmallDiskStructure.exists_segment`: every point of the core and of the necks is joined in this set to a point outside the open discs.
* **`MovedPoints.Heights.eventually_floor`**: for all `p` near `p₀` with `r ≥ 0` the isomorphisms `φ_p : S_{ã(p)} → S'_{ã'(p)}` map the floors of the glued building for `r(p)` to those for `r'(p)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

section Segment

open SmallDiskStructure

variable {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {c : PlumbingPar X}

/-- Every point of the domain of the projection is joined inside this domain, and inside one closed disc if it lies in a disc, to a point which lies in no open disc. -/
theorem exists_segment {q : X.S} (hq : q ∈ 𝒟.dom c) : (∀ x, q ∉ 𝒟.disk x 1) ∨
    ∃ (x : nodalPts X) (u : X.S), q ∈ 𝒟.cdisk x 1 ∧ u ∈ 𝒟.cdisk x 1 ∧ (∀ y, u ∉ 𝒟.disk y 1) ∧ ∃ A ⊆ 𝒟.dom c, IsPreconnected A ∧ q ∈ A ∧ u ∈ A := by
  by_cases h : ∃ x, q ∈ 𝒟.disk x 1
  · right
    obtain ⟨x, hx⟩ := h
    have hx' := disk_subset_cdisk _ _ hx
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ closedBall (0 : ℂ) 1, 𝒟.pt x z = q := by rwa [cdisk_eq_image le_rfl] at hx'
    have hz1 := mem_closedBall_zero_iff.1 hz
    obtain ⟨u, hu, t₀, ht₀, ht₀', rfl⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (t : ℂ) * u = z := by
      by_cases h0 : z = 0
      · exact ⟨1, norm_one, 0, le_rfl, zero_le_one, by simp [h0]⟩
      · have h1 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
        exact ⟨z / ‖z‖, by rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)], ‖z‖, norm_nonneg _, hz1, mul_div_cancel₀ _ h1⟩
    have hn : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ) * u‖ = t := fun t ht => by rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ht]
    have hs : (fun t : ℝ => (t : ℂ) * u) '' Icc t₀ 1 ⊆ closedBall 0 1 := by
      rintro _ ⟨t, ht, rfl⟩
      exact mem_closedBall_zero_iff.2 ((hn t (ht₀.trans ht.1)).trans_le ht.2)
    have hu1 : 𝒟.pt x u ∈ 𝒟.cdisk x 1 := pt_mem_cdisk hu.le hu.le
    refine ⟨x, 𝒟.pt x u, hx', hu1, fun y hy => ?_, 𝒟.pt x '' ((fun t : ℝ => (t : ℂ) * u) '' Icc t₀ 1), ?_, ?_, ⟨_, ⟨t₀, left_mem_Icc.2 ht₀', rfl⟩, rfl⟩, ⟨_, ⟨1, right_mem_Icc.2 ht₀', rfl⟩, by simp⟩⟩
    · obtain rfl := eq_of_mem hu1 (disk_subset_cdisk _ _ hy)
      have h1 := hy.2
      rw [chart_pt hu.le, hu] at h1
      exact lt_irrefl _ h1
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have h1 := hn t (ht₀.trans ht.1)
      have h2 : ‖(t : ℂ) * u‖ ≤ 1 := h1.trans_le ht.2
      refine (mem_dom_iff (pt_mem_cdisk h2 h2)).2 fun h0 => ?_
      have h3 := (mem_dom_iff hx').1 hq h0
      rw [chart_pt hz1, hn t₀ ht₀] at h3
      rw [chart_pt h2, h1]
      exact h3.trans_le ht.1
    · exact ((isPreconnected_Icc.image _ (by fun_prop)).image _ ((continuousOn_pt x).mono hs))
  · exact Or.inl fun x hx => h ⟨x, hx⟩

end Segment

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}

namespace BuildingFamily

variable {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F₀'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0}

namespace MovedPoints

variable {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} {D : MoveData S} {A' : Anchors B'} {ℛ' : RN N' → RN N'} {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} {hP : ↑K'.pts ⊆ P'}
  [∀ c, Fintype (markedPieces B' P' c).marks] {M : MovedPoints D K' hP} {lam' : Fin (B'.top + 1) → ℝ}

/-- The point `[q]` of the target surface for the parameter `p`. -/
abbrev tgtPr (M : MovedPoints D K' hP) (p : (𝓕.PSp N hB) 0) (c : I) (q : (Y' (D.e c)).S) : (𝓕'.S.G (D.e c)).𝒟.Glued ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p, M.x p) c))) :=
  (𝓕'.S.G (D.e c)).𝒟.proj ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p, M.x p) c))) q

/-- Near `p₀` and near a point outside the open discs the floors correspond. -/
theorem eventually_floor_core (M : MovedPoints D K' hP) (c : I) {q₀ : (Y' (D.e c)).S} (hq₀ : ∀ x, q₀ ∉ (𝓕'.S.G (D.e c)).𝒟.disk x 1) :
    ∀ᶠ z : (𝓕.PSp N hB) 0 × (Y' (D.e c)).S in 𝓝 (p₀, q₀), ∃ y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO z.1) c),
      (D.g c).inv (D.tau K' (z.1, M.x z.1) c) (M.tgtPr z.1 c z.2) = (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO z.1) c) y ∧
        floorIndex p₀.1.1 (B.floor ⟨c, y⟩) = floorIndex p₀'.1.1 (B'.floor ⟨D.e c, z.2⟩) := by
  have hd : ∀ a, q₀ ∈ (𝓕'.S.G (D.e c)).𝒟.dom a := fun a => mem_dom_of_not_mem hq₀
  obtain ⟨Φ, h1, -, h3⟩ := (M.smoothIsoAt_theta M.mem_U c).lifts' q₀ (hd _) fun h => hq₀ ⟨q₀, h⟩ (self_mem_disk ⟨q₀, h⟩ one_pos)
  have h4 := h3.self_of_nhds
  have h5 := S.floor c _ h4.1 _ _ (hd _) (M.start_inv h4.2)
  have hθ : Tendsto (fun z : (𝓕.PSp N hB) 0 × (Y' (D.e c)).S => (M.theta z.1 c, z.2)) (𝓝 (p₀, q₀)) (𝓝 (M.theta p₀ c, q₀)) :=
    ((M.continuousAt_theta M.mem_U c).tendsto.comp (continuous_fst.tendsto (p₀, q₀))).prodMk_nhds (continuous_snd.tendsto (p₀, q₀))
  have h6 : Tendsto (fun z : (𝓕.PSp N hB) 0 × (Y' (D.e c)).S => (⟨c, Φ (M.theta z.1 c, z.2)⟩ : (NodedSurface.sigma Y).S)) (𝓝 (p₀, q₀)) (𝓝 ⟨c, Φ (M.theta p₀ c, q₀)⟩) :=
    ((isOpenEmbedding_pieceMk (Y := Y) c).continuous.tendsto _).comp (h1.self_of_nhds.continuousAt.tendsto.comp hθ)
  have h7 : Tendsto (fun z : (𝓕.PSp N hB) 0 × (Y' (D.e c)).S => (⟨D.e c, z.2⟩ : (NodedSurface.sigma Y').S)) (𝓝 (p₀, q₀)) (𝓝 ⟨D.e c, q₀⟩) :=
    ((isOpenEmbedding_pieceMk (Y := Y') (D.e c)).continuous.tendsto _).comp (continuous_snd.tendsto (p₀, q₀))
  filter_upwards [h3, h6.eventually ((IsLocallyConstant.iff_eventually_eq _).1 hB.floor_const _), h7.eventually ((IsLocallyConstant.iff_eventually_eq _).1 hB'.floor_const _)] with z a1 a2 a3
  exact ⟨_, a1.1, a1.2.symm, by rw [a2, a3, h5]⟩

/-- **The isomorphisms `φ_p` preserve the floors of the glued buildings**: for all `p` near `p₀` with `r ≥ 0`, if `φ_p⁻¹[q] = [y]`, the floor of `y`, for the parameters `r(p)`, is the floor of `q` for the
parameters `r'(p)`. -/
theorem Heights.eventually_floor (T : M.Heights lam') : ∀ᶠ p in 𝓝 p₀, p.1 ∈ glueDom hB → ∀ c, ∀ y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p) c),
    ∀ q ∈ (𝓕'.S.G (D.e c)).𝒟.dom ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p, M.x p) c))),
      (D.g c).inv (D.tau K' (p, M.x p) c) (M.tgtPr p c q) = (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) y →
        floorIndex p.1.1 (B.floor ⟨c, y⟩) = floorIndex (M.newR lam' p) (B'.floor ⟨D.e c, q⟩) := by
  have hK : ∀ c : I, IsCompact {q : (Y' (D.e c)).S | ∀ x, q ∉ (𝓕'.S.G (D.e c)).𝒟.disk x 1} := fun c => by
    refine IsClosed.isCompact ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun x => ((𝓕'.S.G (D.e c)).𝒟.isOpen_disk x 1).isClosed_compl
  have h1 := eventually_all.2 fun c => (hK c).eventually_forall_of_forall_eventually (x₀ := p₀) (P := fun p q => ∃ y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p) c),
      (D.g c).inv (D.tau K' (p, M.x p) c) (M.tgtPr p c q) = (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) y ∧
        floorIndex p₀.1.1 (B.floor ⟨c, y⟩) = floorIndex p₀'.1.1 (B'.floor ⟨D.e c, q⟩)) fun q hq => M.eventually_floor_core c hq
  filter_upwards [h1, T.isOpen_W.mem_nhds T.mem_W] with p a1 hpW hp c y hy q hq hqy
  have hpU := T.sub hpW
  have hO := M.param p hpU
  -- the floors of the glued building
  obtain ⟨e, he⟩ := exists_memberIso (GlueReg.of_mem hp) hO
  let gb := glueBuilding Neck.stdCutoff 𝓕.𝔅 L (𝓕.agrees_parO p) p.1
  let f : (Y' (D.e c)).S → ℕ := fun q => gb.floor (e.symm.φ ⟨c, (D.g c).inv (D.tau K' (p, M.x p) c) (M.tgtPr p c q)⟩)
  have hf : ∀ y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p) c), ∀ q, (D.g c).inv (D.tau K' (p, M.x p) c) (M.tgtPr p c q) = (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) y →
      f q = floorIndex p.1.1 (B.floor ⟨c, y⟩) := fun y hy q h => by
    have h2 : e.symm.φ ⟨c, (D.g c).inv (D.tau K' (p, M.x p) c) (M.tgtPr p c q)⟩ = MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, y⟩ :=
      (congrArg (fun ζ => e.symm.φ ⟨c, ζ⟩) h).trans ((congrArg e.symm.φ (he c y).symm).trans (e.symm_φ_apply _))
    exact (congrArg gb.floor h2).trans (glueBuilding_floor (𝓕.agrees_parO p) hp ((mem_dom_iff_member (GlueReg.of_mem hp) hO).2 hy))
  have hcont : ContinuousOn f ((𝓕'.S.G (D.e c)).𝒟.dom ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p, M.x p) c)))) := fun q hq => by
    have h6 := M.germ p hpU _ (M.mem_V p hpU) c
    obtain ⟨χ, hχ⟩ := h6.iso
    have h7 : ∀ ζ, (D.g c).inv (D.tau K' (p, M.x p) c) ζ = χ.φ.symm ζ := fun ζ =>
      χ.φ.injective ((hχ _).trans (((PtGerm.inv_apply (D.g c) h6).2 ζ).trans (χ.φ.apply_symm_apply ζ).symm))
    have h8 : Continuous fun ζ => gb.floor (e.symm.φ ⟨c, χ.φ.symm ζ⟩) :=
      (isShape_glueBuilding (𝓕.agrees_parO p) hp).floor_const.continuous.comp (e.symm.φ.continuous.comp (continuous_sigmaMk.comp χ.φ.symm.continuous))
    have h9 : f = fun q => gb.floor (e.symm.φ ⟨c, χ.φ.symm (M.tgtPr p c q)⟩) := funext fun q => congrArg (fun ζ => gb.floor (e.symm.φ ⟨c, ζ⟩)) (h7 _)
    rw [h9]
    exact (h8.continuousAt.comp (GluingRel.continuousAt_proj (G := (𝓕'.S.G (D.e c)).𝒟.plumb _) hq)).continuousWithinAt
  have key : ∀ u : (Y' (D.e c)).S, (∀ x, u ∉ (𝓕'.S.G (D.e c)).𝒟.disk x 1) → f u = floorIndex (M.newR lam' p) (B'.floor ⟨D.e c, u⟩) := fun u hu => by
    obtain ⟨y', b1, b2, b3⟩ := a1 c u hu
    rw [hf y' b1 u b2]
    exact T.floorIndex_eq hpW (hB.floor_le _) (hB'.floor_le _) b3
  rw [← hf y hy q hqy]
  rcases exists_segment hq with h | ⟨x, u, b1, b2, b3, A, b4, b5, b6, b7⟩
  · exact key q h
  · rw [b5.constant (hcont.mono b4) b6 b7, key u b3]
    have h2 : ∀ v ∈ (𝓕'.S.G (D.e c)).𝒟.cdisk x 1, B'.floor ⟨D.e c, v⟩ = B'.floor ⟨D.e c, x.1⟩ := fun v hv => by
      rw [cdisk_eq_image le_rfl] at hv
      obtain ⟨z, hz, rfl⟩ := hv
      have h3 := flo_pt 𝓕'.𝔅 x (mem_closedBall_zero_iff.1 hz) hB'
      rw [𝓕'.discs] at h3
      exact congrArg Fin.val h3
    rw [h2 u b2, h2 q b1]

end MovedPoints

end BuildingFamily

end SFT
