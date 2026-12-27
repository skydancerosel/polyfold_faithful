import SFT.Building.PiecesNearWalkNatural
import SFT.Building.PiecesNearWitness
import SFT.Building.NaturalCharts
import SFT.Building.DropCylinderExample

/-!
# The constant sequence

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Lectures 8, 11 (the family of domains and maps near a building).

* **`exists_famConv_const`**: the constant sequence `α_i = B` converges to `B` in the sense of `FamConv`, with all parameters equal to those of the centre and with the map `(a, u)` of `B`.
* **`exists_walk_example`**: for this sequence all hypotheses of `FamConv.exists_neck_walk` hold, if the map of `B` is holomorphic near the two punctures and the trivial cylinders are orbit cylinders.  So the theorem applies to it.
* `isJCyl_disc`, **`exists_walk_tower`**: such a building, with a natural family and a chain with one orbit cylinder, exists over every periodic orbit of a closed manifold.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {N : ℕ}

/-! ## 1. The constant sequence converges -/

lemma farCut_eq_zero {s₀ : ℝ} {z : ℂ} (hz : Real.exp (-2 * Real.pi * s₀) < ‖z‖) : farCut s₀ z = 0 := by
  obtain ⟨p, rfl, -⟩ := exists_expPolar_eq (norm_pos_iff.1 ((Real.exp_pos _).trans hz))
  rw [GWMemoir.norm_expPolar, Real.exp_lt_exp] at hz
  rw [farCut_expPolar]
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith [Real.pi_pos])

/-- **An element of the space of maps which is `ũ` off the discs `{s ≥ 2}`.** -/
theorem exists_coreMap_two (𝔅 : BuildingDisks B) (L : BaseLoops B N) (v : (ZSp δ hB N) 0) : ∃ c : ((endSystem δ hB).sp (Tgt N) 3 (by norm_num)) 0,
    ∀ y ∉ deep 𝔅 hB 2, (endSystem δ hB).ev (Tgt N) (by norm_num) 0 y c = mapOf δ 𝔅 L hB v y := by
  let _ := hB.fintypeFree
  set W := endSystem δ hB with hW
  let χ : (NodedSurface.sigma Y).S → ℝ := fun y => 1 - ∑ x ∈ W.finite_pts.toFinset, surfCut (farCut 2) (𝔅.chart x) y
  have hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ := contMDiff_const.sub (contMDiff_finsetSum fun x hx =>
    contMDiff_surfCut (𝔅.isDisk hB (W.finite_pts.mem_toFinset.1 hx)) (isCut_farCut (W.finite_pts.mem_toFinset.1 hx) zero_le_two))
  have near : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, χ y = 0 := fun x hx => by
    have hd := 𝔅.isDisk hB hx
    have h1 : (𝔅.chart x) ⁻¹' ball 0 (Real.exp (-2 * Real.pi * 3)) ∈ 𝓝 x :=
      ((𝔅.chart x).continuousAt hd.hol.1).preimage_mem_nhds (by rw [hd.hol.2.1]; exact ball_mem_nhds _ (Real.exp_pos _))
    filter_upwards [h1, (𝔅.chart x).open_source.mem_nhds hd.hol.1] with y hy hys
    have hy1 := mem_ball_zero_iff.1 hy
    have h2 : surfCut (farCut 2) (𝔅.chart x) y = 1 := by
      rw [surfCut, if_pos hys]
      by_cases h0 : 𝔅.chart x y = 0
      · rw [h0, farCut_zero]
      · obtain ⟨p, hp, -⟩ := exists_expPolar_eq h0
        rw [← hp, GWMemoir.norm_expPolar, Real.exp_lt_exp] at hy1
        rw [← hp, farCut_expPolar]
        exact Real.smoothTransition.one_of_one_le (by nlinarith [Real.pi_pos])
    have h3 : y ∈ (𝔅.chart x).symm '' closedBall 0 1 :=
      ⟨_, mem_closedBall_zero_iff.2 (hy1.le.trans (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))), (𝔅.chart x).left_inv hys⟩
    simp only [χ]
    rw [Finset.sum_eq_single x, h2, sub_self]
    · intro x' hx' hne
      have hx' := W.finite_pts.mem_toFinset.1 hx'
      exact surfCut_eq_zero (isCut_farCut hx' zero_le_two) fun h =>
        Set.disjoint_left.1 (𝔅.disjoint_disc ((mem_pts_iff hB).1 hx) ((mem_pts_iff hB).1 hx') hne.symm) h3 h
    · exact fun h => absurd (W.finite_pts.mem_toFinset.2 hx) h
  have hf : ContMDiffOn (𝓘(ℝ, NPar B).prod 𝓘(ℝ, E2)) 𝓘(ℝ, Tgt N) ∞ (fun q : NPar B × (NodedSurface.sigma Y).S => χ q.2 • stdMap 𝔅 L q.1 q.2) (univ ×ˢ univ) := by
    rintro ⟨m, y⟩ -
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hy : y ∈ B.punct
    · have h1 : ∀ᶠ q : NPar B × (NodedSurface.sigma Y).S in 𝓝 (m, y), χ q.2 = 0 :=
        (continuous_snd.tendsto (m, y)).eventually (near y ((mem_pts_iff hB).2 (Or.inl hy)))
      refine (contMDiffAt_const (c := (0 : Tgt N))).congr_of_eventuallyEq ?_
      filter_upwards [h1] with q hq
      rw [hq, zero_smul]
    · exact ((hχ.comp contMDiff_snd).contMDiffAt).smul (contMDiffAt_stdMap hB (𝔅 := 𝔅) (L := L) (q := (m, y)) hy)
  obtain ⟨T, -, hT'⟩ := W.exists_family (Tgt N) (by norm_num : 2 ≤ 3) isOpen_univ (f := fun m y => χ y • stdMap 𝔅 L m y) hf (N := {y | χ y = 0})
    (fun x hx => near x hx) fun p _ y hy => by rw [show χ y = 0 from hy, zero_smul]
  refine ⟨ZSp.rest v + T (ZSp.par v), fun y hy => ?_⟩
  have h1 : χ y = 1 := by
    simp only [χ]
    rw [Finset.sum_eq_zero, sub_zero]
    intro x hx
    rw [surfCut]
    split_ifs with hs
    · refine farCut_eq_zero (not_le.1 fun h => hy (mem_iUnion₂.2 ⟨x, hx, 𝔅.chart x y, mem_closedBall_zero_iff.2 h, (𝔅.chart x).left_inv hs⟩))
    · rfl
  rw [map_add, hT' _ (mem_univ _), h1, one_smul, mapOf_eq]

/-- A function on the surface is a function on the glued surface with the parameter `0`. -/
lemma exists_desc_zero {T : Type*} (𝒟 : MultiDisks Y) {m : MultiPar Y} (hm : m = 0) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hkj : k = fun c => (Y c).j) (hk : ∀ c, (𝒟 c).AgreesOn (k c)) (f : (NodedSurface.sigma Y).S → T) :
    ∃ g : (𝒟.glued m hk).S → T, ∀ y, g (𝒟.proj m hk y) = f y := by
  subst hm hkj
  have hi : Injective (𝒟.proj 0 hk) := (𝒟.gluedZeroIso hk).injective
  exact ⟨fun ζ => haveI := Classical.dec; if h : ∃ y, 𝒟.proj 0 hk y = ζ then f h.choose else f ((𝒟.gluedZeroIso hk).φ.symm ζ), fun y => by
    have h : ∃ y', 𝒟.proj 0 hk y' = 𝒟.proj 0 hk y := ⟨y, rfl⟩
    simp only [dif_pos h]
    exact congrArg f (hi h.choose_spec)⟩

variable {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0}

/-- **The constant sequence converges.** -/
theorem exists_famConv_const (hβ : IsCutoff β) (hv : IsCenter 𝓕.𝔅 L v₀) {ι : Type*} (l : Filter ι) : ∃ C : FamConv 𝓕 L β v₀ l (fun _ => bld hB), (∀ i, C.r i = 0) ∧ (∀ i, C.P i = ZSp.par v₀) ∧
    ∀ i y, C.a' i (𝓕.prP (𝓕.parPt (C.r i) (C.a i) (C.P i) (C.v i)) y) = B.a y ∧ C.u' i (𝓕.prP (𝓕.parPt (C.r i) (C.a i) (C.P i) (C.v i)) y) = B.u y := by
  let p' : (𝓕.PSp N hB) 0 := 𝓕.parPt 0 0 (ZSp.par v₀) 0
  have hm : gluePar p'.1 = 0 := gluePar_center _
  have hm₀ : gluePar (𝓕.pZero N hB v₀).1 = 0 := gluePar_center _
  have hfam : ∀ c, 𝓕.famPar p' c = 0 := fun c => 𝓕.famPar_zero _ c
  have hO : 𝓕.parO p' = 𝓕.parO (𝓕.pZero N hB v₀) := funext fun c => by unfold BuildingFamily.parO; rw [hfam, 𝓕.famPar_zero]
  have hj : (fun c => (𝓕.S.G c).𝔡.j (𝓕.parO p' c).1.2) = fun c => (Y c).j := funext fun c => by
    have h3 : (𝓕.parO p' c).1 = 0 := (optO_val _ (by rw [hfam]; exact 𝓕.T.zero_mem c)).trans (hfam c)
    rw [h3]; exact (𝓕.S.G c).𝔡.j_zero
  obtain ⟨a', ha'⟩ := exists_desc_zero 𝓕.𝔅.𝒟 hm hj (𝓕.agrees_parO p') B.a
  obtain ⟨u', hu'⟩ := exists_desc_zero 𝓕.𝔅.𝒟 hm hj (𝓕.agrees_parO p') B.u
  obtain ⟨-, hb₀, -, ⟨Φ⟩⟩ := FamConv.exists_center_member (𝓕 := 𝓕) hβ hv
  have e4 : angleOf δ 𝓕.𝔅 hB p'.1.2.2 = angleOf δ 𝓕.𝔅 hB (𝓕.pZero N hB v₀).1.2.2 := funext fun z => funext fun z' => Set.ext fun w => by rw [mem_angleOf, mem_angleOf]; rfl
  have hiso : ∃ hb : (𝓕.gluedData p' a' u').IsBuilding 3 (δ.δ 0).δ, Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (bld hB)) := by
    obtain ⟨hb, ⟨Ψ⟩⟩ := BuildingData.exists_glueIso (fun o => ((δ.δ 0).pos o).le) B e4 (isShape_withAngles 𝓕.𝔅 _) 𝓕.𝔅.𝒟 (hm.trans hm₀.symm) (rfl : p'.1.1 = (𝓕.pZero N hB v₀).1.1) (admissible_withAngles (mem_glueDom_of_zero rfl rfl))
      (𝓕.𝔅.free_subset_core _) (funext fun c => by rw [hO]) (𝓕.agrees_parO p') (𝓕.agrees_parO (𝓕.pZero N hB v₀)) (a := a') (u := u')
      (fun q _ hqp => by
        have h1 := (glueMap_zero (β := β) (𝔅 := 𝓕.𝔅) (L := L) (𝓕.agrees_parO (𝓕.pZero N hB v₀)) hβ v₀ hqp).trans (hv.1 q hqp)
        exact ⟨(ha' q).trans (congrArg Prod.fst h1).symm, (hu' q).trans (glueQ_eq _ (congrArg Prod.snd h1)).symm⟩) hb₀
    exact ⟨hb, ⟨Ψ.trans Φ.symm⟩⟩
  have hread : ∀ y ∉ B.punct, 𝓕.readMap (δ := δ) (hB := hB) L p' a' u' y = mapOf δ 𝓕.𝔅 L hB v₀ y := fun y hy => by
    rw [hv.1 y hy]
    refine Prod.ext ?_ (congrArg L.emb (hu' y))
    change a' (𝓕.prP p' y) - gluedShift (0 : Fin B.top → ℝ) (flo hB y) = B.a y
    rw [gluedShift_zero_fun, Pi.zero_apply, sub_zero]; exact ha' y
  obtain ⟨c, hc⟩ := exists_coreMap_two 𝓕.𝔅 L v₀
  have hdp : ∀ y ∉ deep 𝓕.𝔅 hB 2, y ∉ B.punct := fun y hy h => by
    have h1 : y ∈ (endSystem δ hB).pts := (mem_pts_iff hB).2 (.inl h)
    have h2 := 𝓕.𝔅.isDisk hB h1
    exact hy (mem_iUnion₂.2 ⟨y, (endSystem δ hB).finite_pts.mem_toFinset.2 h1, 0, mem_closedBall_self (Real.exp_pos _).le, by rw [← h2.hol.2.1]; exact (𝓕.𝔅.chart y).left_inv h2.hol.1⟩)
  exact ⟨{
    r := fun _ => 0, a := fun _ => 0, P := fun _ => ZSp.par v₀, v := fun _ => 0
    r_nonneg := .of_forall fun _ _ => le_rfl
    r_lim := tendsto_const_nhds, a_lim := tendsto_const_nhds, P_lim := tendsto_const_nhds, v_lim := tendsto_const_nhds
    a' := fun _ => a', u' := fun _ => u', iso := .of_forall fun _ => hiso
    core := fun _ => c, core₀ := c, core_lim := tendsto_const_nhds
    core_eq := .of_forall fun _ y hy => (hc y hy).trans (hread y (hdp y hy)).symm
    core₀_eq := hc
    hi := fun _ z => ifaceH 𝓕.𝔅 L hB z v₀, hi_lim := fun _ => tendsto_const_nhds
    iface := .of_forall fun _ z =>
      { zero := fun _ p hp => ⟨(hread _ (polar_notMem_punct 𝓕.𝔅 (.inl z) hp)).trans (mapOf_lower 𝓕.𝔅 L z v₀ hp), (hread _ (polar_notMem_punct 𝓕.𝔅 (.inr (.inl z)) hp)).trans (mapOf_upper 𝓕.𝔅 L z v₀ hp)⟩
        neck := fun h => absurd h (lt_irrefl _)
        rev := fun h => absurd h (lt_irrefl _) }
    hn := fun _ e => ndIn 𝓕.𝔅 L hB e (𝓕.pZero N hB v₀).1, hn_lim := fun _ => tendsto_const_nhds
    node := .of_forall fun _ e p hp _ => by
      refine ⟨(hread _ (polar_pair_notMem (hB := hB) (.inr e) false hp)).trans ((mapOf_nodeX 𝓕.𝔅 L (node_mem e) (nodeL_notMem e) v₀ hp).trans ?_), (hread _ (polar_pair_notMem (hB := hB) (.inr e) true hp)).trans ((mapOf_nodeY 𝓕.𝔅 L (node_mem e) (nodeL_notMem e) v₀ hp).trans ?_)⟩
      · rw [Pi.zero_apply, nodeLow, if_pos rfl]; rfl
      · rw [Pi.zero_apply, nodeUp, if_pos rfl]; rfl
    node_zero := .of_forall fun _ e _ => ⟨hread _ (nodeL_notMem e), (hread _ (nodeR_notMem e)).trans (mapOf_node 𝓕.𝔅 L (node_mem e) (nodeL_notMem e) v₀)⟩
    hf := fun _ z => freeH 𝓕.𝔅 L hB z v₀, hf_lim := fun _ => tendsto_const_nhds
    free := .of_forall fun _ z p hp => (hread _ (polar_notMem_punct 𝓕.𝔅 (.inr (.inr z)) hp)).trans (mapOf_free 𝓕.𝔅 L hB z v₀ hp) }, fun _ => rfl, fun _ => rfl, fun _ y => ⟨ha' y, hu' y⟩⟩

/-! ## 2. The hypotheses of the theorem on the necks -/

variable {P : orbits H} {γ : EmbeddedLoop E Q}

/-- The points of the cylinder of a step are not punctures. -/
lemma IsCylStep.notMem_punct {𝔅 : BuildingDisks B} {d : Bool} {σ : Step B} (h : IsCylStep 𝔅 L v₀ d P γ σ) (p : ℝ × ℝ) : σ.K p ∉ B.punct := by
  have key : ∀ x ∈ (endSystem δ hB).pts, ∀ q : ℝ × ℝ, 0 ≤ q.1 → (NodedSurface.sigma Y).polar (𝔅.chart x) q ∉ B.punct := fun x hx q hq hp => (𝔅.isDisk hB hx).polar_notMem hq ((mem_pts_iff hB).2 (.inl hp))
  rcases le_or_gt p.1 0 with h1 | h1
  · have h2 := h.discs.low (-p) (by change 0 ≤ -p.1; linarith)
    rw [neg_neg] at h2
    rw [← h2]
    exact key _ (by cases d; exacts [(iface_mem_pts σ.z).1, (iface_mem_pts σ.z).2]) _ (by change 0 ≤ -p.1; linarith)
  rcases le_or_gt σ.e.1 p.1 with h2 | h2
  · have h3 := h.discs.up (p - σ.e) (by change 0 ≤ p.1 - σ.e.1; linarith)
    rw [sub_add_cancel] at h3
    rw [← h3]
    exact key _ h.mem _ (by change 0 ≤ p.1 - σ.e.1; linarith)
  · exact fun hp => h.discs.core p (by linarith) (by linarith) (pts_subset_deep 𝔅 ((mem_pts_iff hB).2 (.inl hp)))

lemma IsWalk.step_of_append {𝔅 : BuildingDisks B} {d : Bool} {σ : Step B} {w₂ : List (Step B)} : ∀ {w₁ : List (Step B)} {x y : (NodedSurface.sigma Y).S}, IsWalk 𝔅 L v₀ d P γ x (w₁ ++ σ :: w₂) y → IsCylStep 𝔅 L v₀ d P γ σ
  | [], _, _, h => h.2.1
  | _ :: w₁, _, _, h => IsWalk.step_of_append (w₁ := w₁) h.2.2

/-- **The map on an orbit cylinder of a chain is holomorphic.** -/
lemma IsCylStep.isJCyl {𝔅 : BuildingDisks B} (hv : IsCenter 𝔅 L v₀) (hγ : γ ∈ P.1.reps) {d : Bool} {σ : Step B} (h : IsCylStep 𝔅 L v₀ d P γ σ) (S : Set ℝ) : IsJCyl J S (fun p => B.a (σ.K p)) (fun p => B.u (σ.K p)) := by
  obtain ⟨c, m, hm⟩ := h.map
  have k1 : ((sgnK d P.1.k : ℤ) : ℝ) = sgn d * P.1.k := by cases d <;> simp [sgnK, sgn]
  have e : ∀ p, B.a (σ.K p) = sgn d * P.1.T * p.1 + c ∧ B.u (σ.K p) = γ.1 ((sgn d * P.1.k * p.2 + m : ℝ) : S1) := fun p => by
    have h1 := (hv.1 _ (h.notMem_punct p)).symm.trans (hm p)
    refine ⟨congrArg Prod.fst h1, L.embedding.injective ((congrArg Prod.snd h1).trans ?_)⟩
    change L.emb (γ.1 ((_ : ℝ) : S1)) = _
    rw [k1]
  rw [show (fun p => B.a (σ.K p)) = _ from funext fun p => (e p).1, show (fun p => B.u (σ.K p)) = _ from funext fun p => (e p).2]
  exact isJCyl_orbit P.2 hγ d c m S

/-- **An example for `FamConv.exists_neck_walk`**: the constant sequence.  Let the map of `B` be holomorphic for `s > ℓ₀` in the discs at the two ends of a chain.  Then the constant sequence, the parameters `ρ_i` of the chain and the
readings `vx`, `vy` satisfy all hypotheses of the theorem. -/
theorem exists_walk_example (hβ : IsCutoff β) (hv : IsCenter 𝓕.𝔅 L v₀) (hγ : γ ∈ P.1.reps) {z₀ z : IfacePair B} {w : List (Step B)} (hw : IsWalk 𝓕.𝔅 L v₀ true P γ z₀.1.1 w z.1.1) {ℓ₀ : ℝ}
    (hx : IsJCyl J (Ioi ℓ₀) (fun p => B.a ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z₀.1.1) p)) (fun p => B.u ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z₀.1.1) p)))
    (hy : IsJCyl J (Ioi ℓ₀) (fun p => B.a ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) p)) (fun p => B.u ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) p))) {ι : Type*} (l : Filter ι) :
    ∃ (C : FamConv 𝓕 L β v₀ l (fun _ => bld hB)) (ρ : ι → ℝ) (vx vy : ι → ℂ → Tgt N), (∀ᶠ i in l, IsChainPar (C.chainPar i z w) (ρ i)) ∧
      (∀ᶠ i in l, IsJCyl J (cylI (ℓ₀ : WithBot ℝ) (cylTop (0 < ρ i) ℓ₀ (C.tot' i z w).1)) (C.walkA w z₀.1.1 i) (C.walkU w z₀.1.1 i)) ∧
      (∀ᶠ i in l, ρ i = 0 → IsJCyl J (Ioi ℓ₀) (C.backA z w i) (C.backU z w i)) ∧ C.MidHol z w ∧
      (∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (0 < ρ i → p.1 < (C.tot' i z w).1) → vx i (expPolar p) = C.rdAt i z₀.1.1 (C.walkPt i w z₀.1.1 p)) ∧
      ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (0 < ρ i → p.1 < (C.tot' i z w).1) → vy i (expPolar p) = C.rdAt i z.1.2 (C.backPt i z w p) := by
  obtain ⟨C, hr, -, hC⟩ := exists_famConv_const (𝓕 := 𝓕) (L := L) hβ hv l
  have hrr : ∀ i z', ¬ 0 < C.rr z' i := fun i z' h => by unfold FamConv.rr at h; rw [hr i] at h; exact lt_irrefl _ h
  have hsh : ∀ i j, gluedShift (C.r i) j = 0 := fun i j => by rw [hr i, gluedShift_zero_fun]; rfl
  have hub : ∀ i w', ¬ C.Unbroken' i z w' := fun i w' h => hrr i z h.2
  have hwp : ∀ i (w' : List (Step B)) x p, C.walkPt i w' x p = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart x) p := fun i w' x p => by
    cases w' with
    | nil => rfl
    | cons σ w' => exact C.walkPt_disc fun h => absurd h (hrr i _)
  have hbp : ∀ i (w' : List (Step B)) p, C.backPt i z w' p = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) p := fun i w' p => by
    induction w' with
    | nil => rfl
    | cons σ w' ih => rw [C.backPt_of_lt fun h => absurd h (hub i w'), ih]
  obtain ⟨ρ, hρ⟩ := C.exists_chainPar z w
  refine ⟨C, ρ, fun i ζ => C.rdAt i z₀.1.1 ((𝓕.𝔅.chart z₀.1.1).symm ζ), fun i ζ => C.rdAt i z.1.2 ((𝓕.𝔅.chart z.1.2).symm ζ), hρ, .of_forall fun i => ?_, .of_forall fun i _ => ?_, .of_forall fun i w₁ σ w₂ e _ _ => ?_,
    .of_forall fun i p _ _ => by rw [hwp]; rfl, .of_forall fun i p _ _ => by rw [hbp]; rfl⟩
  · have e1 : C.walkA w z₀.1.1 i = fun p => B.a ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z₀.1.1) p) := funext fun p => by unfold FamConv.walkA; rw [hwp, (hC i _).1, hsh, sub_zero]
    have e2 : C.walkU w z₀.1.1 i = fun p => B.u ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z₀.1.1) p) := funext fun p => by unfold FamConv.walkU; rw [hwp, (hC i _).2]
    rw [e1, e2]
    exact hx.mono fun s hs => (mem_cylI_top.1 hs).1
  · have e1 : C.backA z w i = fun p => B.a ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) p) := funext fun p => by unfold FamConv.backA; rw [hbp, (hC i _).1, hsh, sub_zero]
    have e2 : C.backU z w i = fun p => B.u ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) p) := funext fun p => by unfold FamConv.backU; rw [hbp, (hC i _).2]
    rw [e1, e2]; exact hy
  · subst e
    have hσ := hw.step_of_append
    have hb : ∀ q, FamConv.behind σ (C.walkPt i w₂ σ.p) q = σ.K q := fun q => by
      rcases lt_or_ge q.1 σ.e.1 with h | h
      · exact FamConv.behind_of_lt h
      · rw [FamConv.behind_of_ge h, hwp, hσ.discs.up _ (by change 0 ≤ q.1 - σ.e.1; linarith), sub_add_cancel]
    have e1 : C.midA σ w₂ i = fun p => B.a (σ.K p) := funext fun p => by unfold FamConv.midA; rw [hb, (hC i _).1, hsh, sub_zero]
    have e2 : C.midU σ w₂ i = fun p => B.u (σ.K p) := funext fun p => by unfold FamConv.midU; rw [hb, (hC i _).2]
    rw [e1, e2]; exact hσ.isJCyl hv hγ univ

/-- A map which agrees on `I × ℝ` with a holomorphic one is holomorphic there. -/
lemma IsJCyl.congr {S : Set ℝ} (hS : IsOpen S) {a a' : ℝ × ℝ → ℝ} {u u' : ℝ × ℝ → Q} (h : IsJCyl J S a u) (ha : ∀ p : ℝ × ℝ, p.1 ∈ S → a' p = a p) (hu : ∀ p : ℝ × ℝ, p.1 ∈ S → u' p = u p) (hpa : ∀ s t, a' (s, t + 1) = a' (s, t))
    (hpu : ∀ s t, u' (s, t + 1) = u' (s, t)) : IsJCyl J S a' u' where
  smooth_a := h.smooth_a.congr fun p hp => ha p hp.1
  smooth_u := h.smooth_u.congr fun p hp => hu p hp.1
  per_a := hpa
  per_u := hpu
  eq p hp := by
    have hn : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 ∈ S := continuous_fst.continuousAt.eventually (hS.mem_nhds hp.1)
    have e1 : a' =ᶠ[𝓝 p] a := hn.mono fun q hq => ha q hq
    have e2 : u' =ᶠ[𝓝 p] u := hn.mono fun q hq => hu q hq
    have e3 : ∀ v, cylT E a' u' p v = cylT E a u p v := fun v => by unfold cylT; rw [e1.fderiv_eq, e2.mfderiv_eq]; rfl
    rw [e3, e3, hu p hp.1]; exact h.eq p hp

lemma polar_add_one {X : NodedSurface} (φ : OpenPartialHomeomorph X.S ℂ) (s t : ℝ) : X.polar φ (s, t + 1) = X.polar φ (s, t) := by
  have h := expPolar_add_int s t 1
  rw [Int.cast_one] at h
  exact congrArg φ.symm h

/-- **The map in the discs at the two punctures of an orbit cylinder is holomorphic**, if they are coordinate discs. So the hypotheses of `exists_walk_example` at the two ends hold if these lie on orbit cylinders. -/
theorem isJCyl_disc {𝔅 : BuildingDisks B} {q p : (NodedSurface.sigma Y).S} (ho : IsOrbitCylDiscs 𝔅 p q) :
    IsJCyl J (Ioi 0) (fun r => B.a ((NodedSurface.sigma Y).polar (𝔅.chart p) r)) (fun r => B.u ((NodedSurface.sigma Y).polar (𝔅.chart p) r)) ∧
      IsJCyl J (Ioi 0) (fun r => B.a ((NodedSurface.sigma Y).polar (𝔅.chart q) r)) (fun r => B.u ((NodedSurface.sigma Y).polar (𝔅.chart q) r)) := by
  obtain ⟨φ, φ', hc, ⟨P, -, γ, hγ, c, hf⟩, d₁, d₂, hd⟩ := ho
  constructor
  · refine IsJCyl.congr isOpen_Ioi (isJCyl_orbit P.2 hγ true (P.1.T * d₁.1 + c) (P.1.k * d₁.2) _) (fun r hr => ?_) (fun r hr => ?_) (fun s t => by simp only [polar_add_one]) fun s t => by simp only [polar_add_one]
    · rw [hd.low r (le_of_lt hr), (hf _).1, sgn_true, Prod.fst_add]; ring
    · rw [hd.low r (le_of_lt hr), (hf _).2, sgn_true, Prod.snd_add]; refine congrArg (fun x : ℝ => γ.1 (x : S1)) ?_; ring
  · refine IsJCyl.congr isOpen_Ioi (isJCyl_orbit P.2 hγ false (c - P.1.T * d₂.1) (-(P.1.k * d₂.2)) _) (fun r hr => ?_) (fun r hr => ?_) (fun s t => by simp only [polar_add_one]) fun s t => by simp only [polar_add_one]
    · rw [hd.up r (le_of_lt hr), hc.polar_neg, (hf _).1, sgn_false, Prod.fst_neg, Prod.fst_add]; ring
    · rw [hd.up r (le_of_lt hr), hc.polar_neg, (hf _).2, sgn_false, Prod.snd_neg, Prod.snd_add]; refine congrArg (fun x : ℝ => γ.1 (x : S1)) ?_; ring

/-! ## 3. A building with a chain -/

/-- **Chains with an orbit cylinder exist, over every periodic orbit**: there are a building `B` with three floors, a natural family at `B`, a centre `v₀`, and a chain of two interface pairs with an orbit cylinder between them, at whose ends the map is
holomorphic in the discs.  So the hypotheses of `exists_walk_example` hold, and with it those of `FamConv.exists_neck_walk`. -/
theorem exists_walk_tower [CompactSpace Q] (δ : WeightSequence J) (P : orbits H) (q₀ : Q) : ∃ (I : Type) (_ : Fintype I) (Y : I → NodalSurface 0) (B : BuildingData H (NodedSurface.sigma Y)) (hB : B.IsBuilding 3 (δ.δ 0).δ) (N : ℕ)
    (L : BaseLoops B N) (P₁ F₁ : Set (NodedSurface.sigma Y).S) (𝓕 : BuildingFamily B P₁ F₁) (v₀ : (ZSp δ hB N) 0) (γ : EmbeddedLoop E Q) (z₀ z : IfacePair B) (w : List (Step B)), γ ∈ P.1.reps ∧ L.γ z₀.1.1 = γ.1 ∧ B.orbit z₀.1.1 = some P ∧
      IsCenter 𝓕.𝔅 L v₀ ∧ w.length = 1 ∧ IsWalk 𝓕.𝔅 L v₀ true P γ z₀.1.1 w z.1.1 ∧
      IsJCyl J (Ioi 0) (fun p => B.a ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z₀.1.1) p)) (fun p => B.u ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z₀.1.1) p)) ∧
      IsJCyl J (Ioi 0) (fun p => B.a ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) p)) (fun p => B.u ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) p)) := by
  obtain ⟨γ₀, hγ₀⟩ := P.1.reps_nonempty
  let α : Building H 3 (δ.δ 0).δ := ⟨_, towerData q₀ 2 hγ₀, isBuilding_tower q₀ 2 hγ₀ le_rfl (δ.δ 0).δ⟩
  obtain ⟨I, hI, Y, e, hB, h⟩ := Building.exists_nat_family δ α
  let _ := Fintype.ofFinite I
  obtain ⟨N, L, ℛ, O₁, A, P₁, 𝓕, K, v₀, ρ, hN, -, -, -, -, -, hv, -⟩ := h (fun _ => univ) fun _ => univ_mem
  have hcyl : ∀ (i : Fin 3) (x y : (NodedSurface.sigma Y).S), e.φ x = cp i zeroS → e.φ y = cp i inftyS → (α.data.pull e).IsCylPair y x ∧ IsOrbitCylDiscs 𝓕.𝔅 x y := fun i x y hx hy => by
    have h1 : (α.data.pull e).IsCylPair y x := by
      rw [BuildingData.isCylPair_pull, hx, hy]
      refine ⟨(tower_negAll P γ₀ q₀ 2).symm.subset ⟨i, rfl⟩, (tower_posAll P γ₀ q₀ 2).symm.subset ⟨i, rfl⟩, ?_, isTrivialCyl_tower q₀ 2 hγ₀ i inftyS⟩
      have hC : connectedComponent (α := (towerSurface 2).S) (cp i inftyS) = range (cp i) := component_sp (I := TowerIndex 2) (i, false) inftyS
      exact hC.symm.subset ⟨zeroS, rfl⟩
    exact ⟨h1, hN.isOrbitCylDiscs hB h1 (BuildingData.isOrbitCyl_pull e (by rw [hx, hy]; exact isOrbitCyl_tower q₀ hγ₀ 2 i))⟩
  obtain ⟨x₀, hx₀⟩ := e.surjective (cp 0 zeroS)
  obtain ⟨y₁, hy₁⟩ := e.surjective (cp 1 inftyS)
  obtain ⟨x₁, hx₁⟩ := e.surjective (cp 1 zeroS)
  obtain ⟨y₂, hy₂⟩ := e.surjective (cp 2 inftyS)
  obtain ⟨y₀, hy₀⟩ := e.surjective (cp 0 inftyS)
  obtain ⟨x₂, hx₂⟩ := e.surjective (cp 2 zeroS)
  let z₀ : IfacePair (α.data.pull e) := ⟨(x₀, y₁), (α.data.isIface_pull e x₀ y₁).2 (by rw [hx₀, hy₁]; exact (tower_iface P γ₀ q₀ 2 _ _).2 ⟨0, rfl, rfl⟩)⟩
  let z : IfacePair (α.data.pull e) := ⟨(x₁, y₂), (α.data.isIface_pull e x₁ y₂).2 (by rw [hx₁, hy₂]; exact (tower_iface P γ₀ q₀ 2 _ _).2 ⟨1, rfl, rfl⟩)⟩
  have hP : (α.data.pull e).orbit z₀.1.1 = some P := by
    change α.data.orbit (e.φ x₀) = _
    rw [hx₀]; exact tower_orbit P γ₀ q₀ 2 ((tower_punct P γ₀ q₀ 2 _).2 ⟨0, .inl rfl⟩)
  obtain ⟨γ, hγ, hL⟩ := L.mem _ _ hP
  obtain ⟨σ, e1, e2, hσ⟩ := exists_cylStep (hB := hB) hv hγ (d := true) hP (p := x₁) (hcyl 1 x₁ y₁ hx₁ hy₁).1 (hcyl 1 x₁ y₁ hx₁ hy₁).2
  exact ⟨I, inferInstance, Y, _, hB, N, L, _, _, 𝓕, v₀, γ, z₀, z, [σ], hγ, hL, hP, hv, rfl, ⟨by rw [e1]; rfl, hσ, e2⟩, (isJCyl_disc (hcyl 0 x₀ y₀ hx₀ hy₀).2).1, (isJCyl_disc (hcyl 2 x₂ y₂ hx₂ hy₂).2).2⟩

end SFT
