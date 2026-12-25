import SFT.Building.GluedForms
import SFT.Building.ModelBundle
import SFT.Building.BuildingFamily

/-!
# The fibres of the model bundle and the forms along the glued buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 11.2; blueprint for the stable buildings, 14.4 and 14.5.

* `isHolCover_proj`: the projection to the glued surface is a holomorphic local diffeomorphism for the structures `k` and `k_a`.
* **`neckGluing_building`**: the glued surface of the building arises by gluing the necks of `HatNecks.lean`.
* `gluedFib`: the fibre of the model bundle over `x`; `bundleRet_eq_self_iff_mem`: it is the fibre of the retraction `R` of `ModelBundle.lean`.
* `IsGoodStructure`: the hypotheses on the structure `k` of the pieces; for the structures `j(v)` of a family of domains they are proved in `GluedCenter.lean`.
* **`fibreEquiv`**: `ξ ↦ ⊕̂(ξ) ∘ χ` is a linear isomorphism from the fibre over `x` to the space `μ` of the forms along the glued building with values in `T(ℝ × Q)`, on all levels
  `(2 + m, δ_m)`, `m ≤ m₀ + 1`, if the glued building is of class `(3 + m₀, δ_{m₀})`; **`fibreEquiv_apply`**, **`fibreEquiv_neck`**: its values.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

/-! ## 1. The projection to the glued surface -/

section Proj

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {𝒟 : MultiDisks Y} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c))

/-- **The projection `S° → S_a` is a holomorphic local diffeomorphism** for the structures `k` and `k_a`. -/
theorem isHolCover_proj : NodedSurface.IsHolCover (X := (NodedSurface.sigma Y).withJ (MultiDisks.withK k).j) (X' := 𝒟.glued a hk) (𝒟.proj a hk) (𝒟.dom a) where
  isOpen := MultiDisks.isOpen_dom
  loc (p : (NodedSurface.sigma Y).S) hp := by
    obtain ⟨g, h1, -, h3, -⟩ := MultiDisks.exists_local_inverse hk hp
    obtain ⟨V, hV, hVo, hpV⟩ := _root_.eventually_nhds_iff.1 (h3.and (MultiDisks.isOpen_dom.mem_nhds hp))
    have hi : InjOn (𝒟.proj a hk) V := fun q hq q' hq' h => (hV q hq).1.symm.trans ((congrArg g h).trans (hV q' hq').1)
    have : Nonempty (NodedSurface.sigma Y).S := ⟨p⟩
    refine ⟨@OpenPartialHomeomorph.ofContinuousOpenRestrict (NodedSurface.sigma Y).S (𝒟.glued a hk).S _ _ (hi.toPartialEquiv (𝒟.proj a hk) V) (fun q hq => (MultiDisks.continuousAt_proj hk (hV q hq).2).continuousWithinAt) ?_ hVo, hpV, rfl⟩
    intro O hO
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    have h5 : (hi.toPartialEquiv (𝒟.proj a hk) V).source.domRestrict (hi.toPartialEquiv (𝒟.proj a hk) V) '' (Subtype.val ⁻¹' O') = 𝒟.proj a hk '' (V ∩ O') := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, ⟨q.2, hq⟩, rfl⟩
      · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
        exact ⟨⟨q, h1⟩, h2, rfl⟩
    rw [h5]
    exact MultiDisks.isOpen_image hk (hVo.inter hO') fun q hq => (hV q hq.1).2
  diff p hp := MultiDisks.mdifferentiableAt_proj hk hp
  holo p hp v := MultiDisks.D_J hk hp v
  surj ζ := MultiDisks.exists_rep hk ζ

end Proj

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

section Glued

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))
  {x : (GSp δ hB N) 0} (hx : x ∈ hatDom hB)
include hx

/-- A point of a glued neck, on its piece. -/
lemma polar_piece {i : (NodedSurface.sigma Y).nodes} (h0 : hatPar x i ≠ 0) (b : Bool) : ∃ c, ∃ y : nodalPts (Y c),
    (∀ p, (NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, b)) p = ⟨c, (𝔅.𝒟 c).pt y (expPolar p)⟩) ∧
    (∀ p, (NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, !b)) p = ⟨c, (𝔅.𝒟 c).pt (partner y) (expPolar p)⟩) ∧
    (gluePar x c).at' y = expPolar (glLength (hatPar x i), glTwist (hatPar x i)) ∧
    (𝔅.necks hB).φ (i, b) = 𝔅.chart ⟨c, y.1⟩ := by
  obtain ⟨c, y, h1, h2, -, h4⟩ := necks_piece 𝔅 hx.1 i b
  refine ⟨c, y, fun p => ?_, fun p => ?_, by rw [h4, gluingConst_eq h0], congrArg 𝔅.chart h1⟩
  · rw [← polar_chart 𝔅 y p hB, ← h1]; rfl
  · rw [← polar_chart 𝔅 (partner y) p hB, ← h2]; rfl

/-- Every nodal point with a parameter which is not zero is on one side of a neck. -/
lemma exists_side {c : I} (y : nodalPts (Y c)) (h0 : (gluePar x c).at' y ≠ 0) : ∃ i b, hatPar x i ≠ 0 ∧ (𝔅.necks hB).pt (i, b) = ⟨c, y.1⟩ ∧
    (𝔅.necks hB).pt (i, !b) = ⟨c, (partner y).1⟩ ∧ (gluePar x c).at' y = expPolar (glLength (hatPar x i), glTwist (hatPar x i)) := by
  have hn : s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩) ∈ (NodedSurface.sigma Y).nodes := mem_nodes_sigma.2 ⟨c, y, rfl, rfl⟩
  have h2 : (gluePar x c).at' y = gluingConst (hatPar x ⟨_, hn⟩) := gluePar_at hx.1 c y
  have h1 : hatPar x ⟨_, hn⟩ ≠ 0 := fun h => h0 (by rw [h2, h, gluingConst_zero])
  rw [gluingConst_eq h1] at h2
  rcases Sym2.eq_iff.1 (necks_pair hB 𝔅 ⟨_, hn⟩) with h | h
  · exact ⟨_, true, h1, h.1.symm, h.2.symm, h2⟩
  · exact ⟨_, false, h1, h.1.symm, h.2.symm, h2⟩

/-- **The points `S°`** are the points with `s < R_i` on the glued necks, and the points off these necks. -/
theorem below_eq_dom : (𝔅.necks hB).below (hatPar x) (fun i => glLength (hatPar x i)) = MultiDisks.dom 𝔅.𝒟 (gluePar x) := by
  have hp := Necks.NeckGluing.len_pos (hatPar_mem hx)
  ext q
  constructor
  · intro hq
    rcases Necks.below_cases hp hq with h | ⟨i, b, p, h0, h1, h2, rfl⟩
    · exact MultiDisks.core_subset_dom (mem_core_of_notMem_active 𝔅 hx.1 h)
    · obtain ⟨c, y, e1, -, e3, -⟩ := polar_piece 𝔅 hB hx h0 b
      rw [e1]
      have hz : ‖expPolar p‖ ≤ 1 := by rw [GWMemoir.norm_expPolar, Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
      refine (SmallDiskStructure.mem_dom_iff (SmallDiskStructure.pt_mem_cdisk hz hz)).2 fun _ => ?_
      rw [e3, SmallDiskStructure.chart_pt hz, GWMemoir.norm_expPolar, GWMemoir.norm_expPolar, Real.exp_lt_exp]
      dsimp only
      nlinarith [Real.pi_pos]
  · intro hq i h0 b hb
    obtain ⟨c, y, -, -, e3, e4⟩ := polar_piece 𝔅 hB hx h0 b
    obtain ⟨z, hz, rfl⟩ := hb
    have hz1 := mem_closedBall_zero_iff.1 (closedBall_subset_closedBall (Necks.exp_le_one (hp i h0)) hz)
    have hf : (⟨c, y.1⟩ : (NodedSurface.sigma Y).S) ∉ B.neg ∪ B.pos := fun h =>
      Set.disjoint_left.1 hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 y.2)
    rw [e4, chart_nodal' y hf, sigmaChart_symm] at hq
    refine hq y (by rw [e3]; exact expPolar_ne_zero _) (SmallDiskStructure.pt_mem_cdisk hz1 ?_)
    rw [e3, GWMemoir.norm_expPolar]
    exact mem_closedBall_zero_iff.1 hz

/-- **The glued surface of the building arises by gluing the necks.** The structure `k` is `j` on the discs at the nodal points, and near the free punctures. -/
theorem neckGluing_building (hkf : ∀ z ∈ B.neg ∪ B.pos, ∀ᶠ y : (NodedSurface.sigma Y).S in 𝓝 z, (k y.1).J y.2 = (Y y.1).j.J y.2)
    (h : (glueBuilding β 𝔅 L hk x).IsBuilding 3 (δ.δ 0).δ) :
    (𝔅.necks hB).NeckGluing (MultiDisks.withK k).j ((glueBuilding β 𝔅 L hk x).ends δ h.finite_punct) (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk) (hatPar x) := by
  have hd := below_eq_dom 𝔅 hB hx
  have hs := isShape_withAngles 𝔅 (hB := hB) x.2.2
  have had := admissible_withAngles (𝔅 := 𝔅) hx.1
  have hfc := 𝔅.free_subset_core (gluePar x)
  have hdisc : ∀ c (y : nodalPts (Y c)), ∀ q ∈ (𝔅.𝒟 c).cdisk y 1, (k c).J q = (Y c).j.J q := fun c y q hq => hk c y q hq
  constructor
  · rw [hd]; exact isHolCover_proj hk
  · intro i h0 b s t hs hs'
    obtain ⟨c, y, e1, e2, e3, -⟩ := polar_piece 𝔅 hB hx h0 b
    rw [e1, e2]
    refine MultiDisks.Rel.proj_eq hk ?_
    have := (MultiDisks.rel_polar_iff (𝒟 := 𝔅.𝒟) (a := gluePar x) y (s := s) (t := t) (s' := s - glLength (hatPar x i)) (t' := t - glTwist (hatPar x i)) e3 hs (by linarith)).2
      ⟨by ring, 0, by push_cast; ring⟩
    simpa only [Prod.neg_mk, neg_sub] using this
  · rw [hd]
    intro q hq q' hq' h1
    refine ((MultiDisks.proj_eq_iff hk hq hq').1 h1).imp id ?_
    rintro ⟨c, y, p, p', rfl, rfl, h2, h3, h4, h5⟩
    obtain ⟨i, b, h0, e1, e2, e3⟩ := exists_side 𝔅 hB hx y h2
    have hz : (𝔅.𝒟 c).chart y p ≠ 0 := fun h => h2 (by rw [← h5, h, zero_mul])
    obtain ⟨⟨s, t⟩, hst, -⟩ := exists_expPolar_eq hz
    have hz' : (𝔅.𝒟 c).chart (partner y) p' = expPolar (glLength (hatPar x i) - s, glTwist (hatPar x i) - t) := by
      refine mul_left_cancel₀ hz (h5.trans ?_)
      rw [e3, ← hst, expPolar, expPolar, expPolar, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hs1 := h3.2
    have hs2 := h4.2
    rw [← hst, GWMemoir.norm_expPolar, Real.exp_lt_one_iff] at hs1
    rw [hz', GWMemoir.norm_expPolar, Real.exp_lt_one_iff] at hs2
    dsimp only at hs1 hs2
    refine ⟨i, h0, b, s, t, by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos], ?_, ?_⟩
    · rw [necks_φ, e1, polar_chart 𝔅 y _ hB, hst]
      exact congrArg (Sigma.mk c) (((𝔅.𝒟 c).chart y).left_inv h3.1).symm
    · rw [necks_φ, e2, polar_chart 𝔅 (partner y) _ hB, ← hz']
      exact congrArg (Sigma.mk c) (((𝔅.𝒟 c).chart (partner y)).left_inv h4.1).symm
  · rw [hd]
    intro q hq
    refine (h.mem_pts _).trans ((or_congr (hs.proj_mem_glue_punct hk had hfc hq) ?_).trans (hB.mem_pts _).symm)
    refine (MultiDisks.mem_nodalPts_glued hk).trans ⟨?_, fun hn => ⟨q, hn, ?_, rfl⟩⟩
    · rintro ⟨z, hz, h0, e⟩
      rwa [← MultiDisks.eq_of_proj_eq hk (MultiDisks.mem_core_of_at hz h0) hq e]
    · obtain ⟨c, q⟩ := q
      have hq' : q ∈ nodalPts (Y c) := mem_nodalPts_sigma.1 hn
      refine ((gluePar x).at_mk ⟨q, hq'⟩).trans ?_
      by_contra h0
      exact hq ⟨q, hq'⟩ h0 (SmallDiskStructure.self_mem_cdisk ⟨q, hq'⟩ (norm_nonneg _))
  · rw [hd]
    intro q hq _ m
    exact congrArg (δ.δ m).δ (hs.glue_orbit hk hfc hq)
  · intro z hz
    rcases BuildingDisks.free_or_nodal ((mem_pts_iff hB).1 hz) with h1 | h1
    · exact hkf z h1
    · obtain ⟨c, z⟩ := z
      let y : nodalPts (Y c) := ⟨z, h1⟩
      have h2 : ∀ᶠ q in 𝓝 z, (k c).J q = (Y c).j.J q := by
        have h3 := (SmallDiskStructure.isHolChart (𝒟 := 𝔅.𝒟 c) y)
        have h4 : (𝔅.𝒟 c).chart y ⁻¹' closedBall 0 1 ∈ 𝓝 z := (((𝔅.𝒟 c).chart y).continuousAt h3.1).preimage_mem_nhds (by
          rw [show (𝔅.𝒟 c).chart y z = 0 from h3.2.1]; exact closedBall_mem_nhds _ one_pos)
        filter_upwards [h4, ((𝔅.𝒟 c).chart y).open_source.mem_nhds h3.1] with q hq hq'
        exact hdisc c y q ⟨hq', mem_closedBall_zero_iff.1 hq⟩
      exact (congrArg (fun F => ∀ᶠ q : (NodedSurface.sigma Y).S in F, (k q.1).J q.2 = (Y q.1).j.J q.2) (MultiDisks.nhds_mk c z)).mpr (eventually_map.2 h2)
  · intro i h0 b q hq
    obtain ⟨c, y, -, -, -, e4⟩ := polar_piece 𝔅 hB hx h0 b
    have hf : (⟨c, y.1⟩ : (NodedSurface.sigma Y).S) ∉ B.neg ∪ B.pos := fun h =>
      Set.disjoint_left.1 hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 y.2)
    rw [Necks.disc, e4, chart_nodal' y hf, image_nodal] at hq
    obtain ⟨q, hq, rfl⟩ := hq
    exact hdisc c y q hq

end Glued

/-! ## 2. The fibre over a point of the model -/

section Fibre

open EndSystem.Necks.NeckGluing

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))
  (Pr : RN N → Cx (RN N) →L[ℝ] Cx (RN N)) (x : (GSp δ hB N) 0)

/-- The component in `ℝᴺ` of the glued map, on the surface before gluing. -/
abbrev wAt (β : ℝ → ℝ) (y : (NodedSurface.sigma Y).S) : RN N := (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)).2

/-- **The fibre of the model bundle over `x`**: the forms `ξ` on the surface before gluing with `ρ_a ξ = ξ`, and `Pr(w_x) ξ = ξ` at the points used for the glued surface. -/
def gluedFib : Submodule ℝ ((formSc N δ hB) 0) where
  carrier := {ξ | hatRho 𝔅 hB hβ (hatPar x) 0 ξ = ξ ∧ ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → ∀ v, Pr (wAt 𝔅 L hB hk x β y) (evF 0 y ξ v) = evF 0 y ξ v}
  add_mem' h h' := ⟨by rw [map_add, h.1, h'.1], fun y hy hyk v => by simp only [map_add, _root_.add_apply, h.2 y hy hyk, h'.2 y hy hyk]⟩
  zero_mem' := ⟨map_zero _, fun y _ _ v => by simp⟩
  smul_mem' c ξ h := ⟨by rw [map_smul, h.1], fun y hy hyk v => by simp only [map_smul, _root_.smul_apply, h.2 y hy hyk]⟩

variable {Pr x}

/-- It is the fibre of the retraction `R` of the model. -/
theorem bundleRet_eq_self_iff_mem {C : Set ((GSp δ hB N) 0)} {r : ScRetraction (GSp δ hB N) C} {A : Set (RN N)} (h : IsBundleBase 𝔅 L hB β hk r A) (hc : IsProjFamily A Pr) (hx : x ∈ r.U)
    (ξ : (formSc N δ hB) 0) : bundleRet hβ h hc (x, ξ) = (x, ξ) ↔ r x = x ∧ ξ ∈ gluedFib hβ 𝔅 L hB hk Pr x :=
  (bundleRet_eq_self_iff hβ h hc hx ξ).trans (and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ContinuousLinearMap.ext_iff)

/-- **The hypotheses on the structure `k` of the pieces**: it is `j` near the free punctures, and `χ = ½ (id - j k)` is injective. On the discs at the nodal points `k = j` by `hk`. For
`k = j(v)`, `v` near `0`, they hold (`BuildingFamily.eventually_isGoodStructure`). -/
structure IsGoodStructure (B : BuildingData H (NodedSurface.sigma Y)) (k : ∀ c, AlmostComplexStructure E2 (Y c).S) : Prop where
  free : ∀ z ∈ B.neg ∪ B.pos, ∀ᶠ y : (NodedSurface.sigma Y).S in 𝓝 z, (k y.1).J y.2 = (Y y.1).j.J y.2
  inj : ∀ y : (NodedSurface.sigma Y).S, Injective (shiftJ (NodedSurface.sigma Y).j (MultiDisks.withK k).j y)

variable (hx : x ∈ hatDom hB) (hkg : IsGoodStructure B k) (h : (glueBuilding β 𝔅 L hk x).IsBuilding 3 (δ.δ 0).δ)

/-- The glued building. -/
abbrev gluedB : Building H 3 (δ.δ 0).δ := ⟨_, glueBuilding β 𝔅 L hk x, h⟩

/-- **The hat gluing `ξ ↦ ⊕̂(ξ) ∘ χ`** for the glued building, on every level, with values in `(ℝ × ℝᴺ) ⊗ ℂ`. -/
def glueForms (m : ℕ) : (formSc N δ hB) m →ₗ[ℝ] ((gluedB 𝔅 L hB hk h).formSp δ (RN N)) m :=
  ((((gluedB 𝔅 L hB hk h).ends δ).cxBundle (RN N)).formEquiv 2 le_rfl m).symm.toLinearMap ∘ₗ
    (neckGluing_building 𝔅 L hB hk hx hkg.free h).hatGlue mulI_mulI (crdCx N) hβ (hatPar_mem hx) m

theorem isHatGlue_glueForms {m : ℕ} (ξ : (formSc N δ hB) m) :
    IsHatGlue (𝔅.necks hB) mulI_mulI (crdCx N) hβ (MultiDisks.withK k).j (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk) (hatPar x) ξ
      fun ζ => (((gluedB 𝔅 L hB hk h).ends δ).cxBundle (RN N)).ev le_rfl m ζ (glueForms hβ 𝔅 L hB hk hx hkg h m ξ) := by
  set G := neckGluing_building 𝔅 L hB hk hx hkg.free h
  have h1 := G.isHatGlue_hatGlue mulI_mulI (crdCx N) hβ (hatPar_mem hx) ξ
  have h2 := (((gluedB 𝔅 L hB hk h).ends δ).cxBundle (RN N)).formEquiv 2 le_rfl m |>.apply_symm_apply (G.hatGlue mulI_mulI (crdCx N) hβ (hatPar_mem hx) m ξ)
  exact fun y hy v => (DFunLike.congr_fun (congrFun (congrArg Subtype.val h2) (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)) _).trans (h1 y hy v)

/-- At the points with `ρ_a ξ = ξ` the condition of `gluedFib` is that of the fibre over the glued building. -/
theorem glueForms_mem_iff {J' : Q → ℝ × E →L[ℝ] ℝ × E} (hP : IsCxProj J' L.emb Pr) (hA : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → wAt 𝔅 L hB hk x β y ∈ range L.emb)
    {m : ℕ} (ξ : (formSc N δ hB) m) (hξ : hatRho 𝔅 hB hβ (hatPar x) m ξ = ξ) :
    glueForms hβ 𝔅 L hB hk hx hkg h m ξ ∈ ((gluedB 𝔅 L hB hk h).formSp δ (RN N)).levelSub ((gluedB 𝔅 L hB hk h).fibSub δ L.emb Pr) m ↔
      ξ ∈ (formSc N δ hB).levelSub (gluedFib hβ 𝔅 L hB hk Pr x) m := by
  set G := neckGluing_building 𝔅 L hB hk hx hkg.free h
  have h1 := isHatGlue_glueForms hβ 𝔅 L hB hk hx hkg h ξ
  have hd := below_eq_dom 𝔅 hB hx
  have hR := fun i (hi : hatPar x i ≠ 0) => ten_lt (hatPar_mem hx) hi
  have h2 := IsHatGlue.proj_iff mulI_mulI (crdCx N) hβ G (hatPar_mem hx) hkg.inj h1 hξ (P := fun ζ => Pr (glueMap β 𝔅 L hk x ζ).2) fun ζ v => hP.mulI _ v
  have h3 : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → L.emb (glueQ β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)) = wAt 𝔅 L hB hk x β y := fun y hy hyk => emb_glueQ hk (hA y hy hyk)
  have h4 : hatRho 𝔅 hB hβ (hatPar x) 0 ((formSc N δ hB).toBase m ξ) = (formSc N δ hB).toBase m ξ := by rw [← (hatRho 𝔅 hB hβ (hatPar x)).toBase_comm, hξ]
  have hb : ∀ y, evF 0 y ((formSc N δ hB).toBase m ξ) = evF m y ξ := fun y => EndBundle.ev_base _ _ _
  have hbS : ∀ ζ, (((gluedB 𝔅 L hB hk h).ends δ).cxBundle (RN N)).ev le_rfl 0 ζ (((gluedB 𝔅 L hB hk h).formSp δ (RN N)).toBase m (glueForms hβ 𝔅 L hB hk hx hkg h m ξ)) =
      (((gluedB 𝔅 L hB hk h).ends δ).cxBundle (RN N)).ev le_rfl m ζ (glueForms hβ 𝔅 L hB hk hx hkg h m ξ) := fun ζ => EndBundle.ev_base _ _ _
  constructor
  · intro h5
    refine ⟨h4, fun y hy hyk v => ?_⟩
    refine (congrArg (fun T : E2 →L[ℝ] Cx (RN N) => Pr (wAt 𝔅 L hB hk x β y) (T v)) (hb y)).trans (Eq.trans ?_ (DFunLike.congr_fun (hb y) v).symm)
    refine h2.1 (fun ζ hζ v => ?_) y hy hyk v
    obtain ⟨y, hy, rfl⟩ := (G.cover_mid (hatPar_mem hx)).surj ζ
    have h6 : Pr (L.emb (glueQ β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y))) _ = _ := (congrArg (fun T : E2 →L[ℝ] Cx (RN N) =>
      Pr (L.emb (glueQ β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y))) (T v)) (hbS _)).symm.trans ((h5 _ hζ v).trans (DFunLike.congr_fun (hbS _) v))
    rw [h3 y (fun hp => hζ ((G.pts y (mid_subset (hatPar_mem hx) hy)).2 hp)) fun i h0 b p hp hyp => ?_] at h6
    · exact h6
    · have h7 := (Necks.polar_mem_below h0 b hp (mid_pos (hatPar_mem hx))).1 (hyp ▸ hy)
      linarith
  · intro h5 ζ hζ v
    obtain ⟨y, hy, rfl⟩ := (G.cover_mid (hatPar_mem hx)).surj ζ
    refine (congrArg (fun T : E2 →L[ℝ] Cx (RN N) => Pr (L.emb (glueQ β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y))) (T v)) (hbS _)).trans
      (Eq.trans ?_ (DFunLike.congr_fun (hbS _) v).symm)
    rw [h3 y (fun hp => hζ ((G.pts y (mid_subset (hatPar_mem hx) hy)).2 hp)) fun i h0 b p hp hyp => ?_]
    · refine h2.2 (fun y hy hyk v => ?_) _ hζ v
      exact (congrArg (fun T : E2 →L[ℝ] Cx (RN N) => Pr (wAt 𝔅 L hB hk x β y) (T v)) (hb y)).symm.trans ((h5.2 y hy hyk v).trans (DFunLike.congr_fun (hb y) v))
    · have h7 := (Necks.polar_mem_below h0 b hp (mid_pos (hatPar_mem hx))).1 (hyp ▸ hy)
      linarith

/-- The hat gluing from the fibre of the model to the fibre over the glued building, on level `m`. -/
def fibGlue {J' : Q → ℝ × E →L[ℝ] ℝ × E} (hP : IsCxProj J' L.emb Pr) (hA : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → wAt 𝔅 L hB hk x β y ∈ range L.emb) (m : ℕ) :
    (formSc N δ hB).levelSub (gluedFib hβ 𝔅 L hB hk Pr x) m →ₗ[ℝ] ((gluedB 𝔅 L hB hk h).formSp δ (RN N)).levelSub ((gluedB 𝔅 L hB hk h).fibSub δ L.emb Pr) m :=
  ((glueForms hβ 𝔅 L hB hk hx hkg h m).comp (Submodule.subtype _)).codRestrict _ fun ξ => (glueForms_mem_iff hβ 𝔅 L hB hk hx hkg h hP hA ξ.1 (by
    refine (formSc N δ hB).toBase_injective m ?_
    rw [(hatRho 𝔅 hB hβ (hatPar x)).toBase_comm]; exact ξ.2.1)).2 ξ.2

theorem bijective_fibGlue {J' : Q → ℝ × E →L[ℝ] ℝ × E} (hP : IsCxProj J' L.emb Pr) (hA : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → wAt 𝔅 L hB hk x β y ∈ range L.emb)
    (m : ℕ) : Bijective (fibGlue hβ 𝔅 L hB hk hx hkg h hP hA m) := by
  set G := neckGluing_building 𝔅 L hB hk hx hkg.free h
  have hb := G.bijective_hatGlue mulI_mulI (crdCx N) hβ (hatPar_mem hx) hkg.inj m
  have hfix : ∀ ξ ∈ (formSc N δ hB).levelSub (gluedFib hβ 𝔅 L hB hk Pr x) m, hatRho 𝔅 hB hβ (hatPar x) m ξ = ξ := fun ξ hξ => by
    refine (formSc N δ hB).toBase_injective m ?_
    rw [(hatRho 𝔅 hB hβ (hatPar x)).toBase_comm]; exact hξ.1
  constructor
  · intro ξ ξ' h1
    have h2 := (((gluedB 𝔅 L hB hk h).ends δ).cxBundle (RN N)).formEquiv 2 le_rfl m |>.symm.injective (congrArg Subtype.val h1)
    have h3 := hb.1 (a₁ := ⟨ξ.1, hfix _ ξ.2⟩) (a₂ := ⟨ξ'.1, hfix _ ξ'.2⟩) h2
    have h4 := congrArg Subtype.val h3
    exact Subtype.ext h4
  · intro η
    obtain ⟨ξ, hξ⟩ := hb.2 ((((gluedB 𝔅 L hB hk h).ends δ).cxBundle (RN N)).formEquiv 2 le_rfl m η.1)
    have h1 : glueForms hβ 𝔅 L hB hk hx hkg h m ξ.1 = η.1 := (LinearEquiv.symm_apply_eq _).2 hξ
    exact ⟨⟨ξ.1, (glueForms_mem_iff hβ 𝔅 L hB hk hx hkg h hP hA ξ.1 ξ.2).1 (h1 ▸ η.2)⟩, Subtype.ext h1⟩

variable (hΦ : IsProperEmbedding E L.emb) (hP : IsCxProj J.Jtilde L.emb Pr) (hA : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → wAt 𝔅 L hB hk x β y ∈ range L.emb)
  {m₀ m : ℕ} (hl : (gluedB 𝔅 L hB hk h).IsLevel δ m₀) (hm : m ≤ m₀ + 1)

/-- **The fibrewise bijection `ξ ↦ ⊕̂(ξ) ∘ χ`** from the fibre of the model over `x` to the space `μ` of the `(0,1)`-forms along the glued building of class `(2 + m, δ_m)` with values in
`T(ℝ × Q)`, linear, and on all levels `m ≤ m₀ + 1` if the glued building is of class `(3 + m₀, δ_{m₀})`: these are the two filtrations of a strong bundle. -/
def fibreEquiv : (formSc N δ hB).levelSub (gluedFib hβ 𝔅 L hB hk Pr x) m ≃ₗ[ℝ] (gluedB 𝔅 L hB hk h).mu δ m :=
  (LinearEquiv.ofBijective _ (bijective_fibGlue hβ 𝔅 L hB hk hx hkg h hP hA m)).trans (Building.fibEquiv hΦ hP hl hm)

/-- **The values** `(ξ ↦ e)`: `(e(π y)(Tπ v))^ - i (J̃ e(π y)(Tπ v))^ = ξ(y)(χ v)` at the points `y` with `s < R/2 + 1`; the images of these points cover the glued surface. -/
theorem fibreEquiv_apply (ξ : (formSc N δ hB).levelSub (gluedFib hβ 𝔅 L hB hk Pr x) m) {y : (NodedSurface.sigma Y).S} (hy : y ∈ (𝔅.necks hB).mid (hatPar x)) (v : E2) :
    embC L.emb J.Jtilde (glueQ β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y))
      ((fibreEquiv hβ 𝔅 L hB hk hx hkg h hΦ hP hA hl hm ξ).1 (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) (MultiDisks.D 𝔅.𝒟 (gluePar x) hk y v)) =
      evF m y ξ.1 (shiftJ (NodedSurface.sigma Y).j (MultiDisks.withK k).j y v) := by
  have h1 := isHatGlue_glueForms hβ 𝔅 L hB hk hx hkg h ξ.1 y hy v
  have h2 : hatRho 𝔅 hB hβ (hatPar x) m ξ.1 = ξ.1 := by
    refine (formSc N δ hB).toBase_injective m ?_
    rw [(hatRho 𝔅 hB hβ (hatPar x)).toBase_comm]; exact ξ.2.1
  refine (DFunLike.congr_fun (Building.fibEquiv_apply hΦ hP hl hm (fibGlue hβ 𝔅 L hB hk hx hkg h hP hA m ξ) _) _).trans (h1.trans ?_)
  exact congrArg (fun ζ => evF m y ζ (shiftJ (NodedSurface.sigma Y).j (MultiDisks.withK k).j y v)) h2

/-- **The values on the glued necks**, for `0 < s < R`: the hat gluing `⊕̂(ξ)(∂_s) = β(s - R/2) ξ(∂_s)(s, t) - β(-(s - R/2)) ξ(∂_s)(R - s, ϑ - t)`. -/
theorem fibreEquiv_neck (ξ : (formSc N δ hB).levelSub (gluedFib hβ 𝔅 L hB hk Pr x) m) {i : (NodedSurface.sigma Y).nodes} (h0 : hatPar x i ≠ 0) (b : Bool) {s t : ℝ} (hs : 0 < s)
    (hs' : s < glLength (hatPar x i)) {y : (NodedSurface.sigma Y).S} (hy : y = (NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, b)) (s, t)) :
    embC L.emb J.Jtilde (glueQ β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y))
      ((fibreEquiv hβ 𝔅 L hB hk hx hkg h hΦ hP hA hl hm ξ).1 (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)
        (MultiDisks.D 𝔅.𝒟 (gluePar x) hk y ((NodedSurface.sigma Y).ds ((𝔅.necks hB).φ (i, b)) y))) =
      (𝔅.necks hB).hatPlus β (hatPar x) i b (fun y => evF m y ξ.1) s t := by
  subst hy
  exact (DFunLike.congr_fun (Building.fibEquiv_apply hΦ hP hl hm (fibGlue hβ 𝔅 L hB hk hx hkg h hP hA m ξ) _) _).trans
    (IsHatGlue.neck mulI_mulI (crdCx N) hβ (neckGluing_building 𝔅 L hB hk hx hkg.free h) (hatPar_mem hx) (isHatGlue_glueForms hβ 𝔅 L hB hk hx hkg h ξ.1) h0 b hs hs')

end Fibre

end SFT
