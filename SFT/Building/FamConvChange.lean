import SFT.Building.FamConvParams
import SFT.Building.TransitionMember
import SFT.Building.NaturalCharts

/-!
# Convergence in the coordinates of another family

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 10 and 12.1; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 and Section 3.3.

The transitions of `TransitionMember.lean` go from a family of domains into a chart.  A chart carries additional points which are invariant under the automorphisms of the building at its centre; on a trivial cylinder over a `k`-fold orbit
these are at least `k` points.  The construction of the transition does not use this invariance.  Here the right side is a family with constraints, and the additional points are arbitrary.

* `FamTarget`: the data on the right side: anchors, constraints at the additional points, a retraction onto the target, and the condition that the glued data near the centre are buildings;
* **`FamTarget.exists_transition`**: the transition near the centre;
* **`exists_famTarget`**: such data exist, with a natural family, for all additional points at which the building is transversal to a constraint and which stabilize the domain;
* **`FamConv.change`**: buildings which converge in the coordinates of one family converge in the coordinates of the other.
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

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S} {P' F' : Set (NodedSurface.sigma Y').S}

/-- **The data on the right side of a transition**: anchors `A` off the special points and off the trivial cylinders, constraints `K` at the additional points `P'`, which are satisfied by the building in the sense of `ConstraintAt`, and a
retraction `R` onto the target.  Near the centre the glued data are buildings.  There is no condition on the automorphisms of the building. -/
structure FamTarget (𝓕' : BuildingFamily B' P' F') (L' : BaseLoops B' N') {β' : ℝ → ℝ} (hβ' : IsCutoff β') (v₀' : (ZSp δ hB' N') 0) where
  center : IsCenter 𝓕'.𝔅 L' v₀'
  split : ∀ c, IsSplit (𝓕'.S.G c).𝔡
  R : TargetProj L'
  A : Anchors B'
  anchor_sub : (⋃ i, (A.Υ i : Set (NodedSurface.sigma Y').S)) ⊆ F'
  anchor_spec : ∀ i, ∀ x ∈ A.Υ i, ¬ B'.IsTrivialCyl x ∧ x ∉ B'.special
  K : Constraints (E := E) 𝓕'.𝔅 A L'.emb R.toFun
  pts_eq : (K.pts : Set (NodedSurface.sigma Y').S) = P'
  con : ∀ z ∈ K.pts, z ∉ B'.special ∧ ConstraintAt A hB' (K.type z) z
  building : ∀ᶠ p in 𝓝 (𝓕'.pZero N' hB' v₀'), (∀ m, 0 ≤ p.1.1 m) → tgt hβ' 𝓕'.𝔅 R hB' p.1 = p.1 → (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ

namespace FamTarget

variable {𝓕' : BuildingFamily B' P' F'} {L' : BaseLoops B' N'} {β' : ℝ → ℝ} {hβ' : IsCutoff β'} {v₀' : (ZSp δ hB' N') 0} (𝔗 : FamTarget 𝓕' L' hβ' v₀')

theorem anchor_off : ∀ i, ∀ υ ∈ 𝔗.A.Υ i, υ.2 ∉ (𝓕'.S.G υ.1).𝒟.union := fun i υ hυ =>
  𝓕'.notMem_union (fun _ hx => 𝓕'.notMem_disc hx (Or.inl (𝔗.anchor_sub (mem_iUnion.2 ⟨i, hυ⟩))) (𝔗.anchor_spec i υ hυ).2) hB'

/-- The building satisfies the constraints. -/
theorem sat : 𝔗.K.Sat L' hB' v₀' := fun z hz => by
  have hat := (𝔗.con z hz).2
  have hnp : z ∉ B'.punct := fun h => (𝔗.con z hz).1 (BuildingData.punct_subset_special h)
  refine ⟨?_, ?_, ?_⟩
  · rw [𝔗.center.1 z hnp]
    change L'.emb (B'.u z) ∈ _
    rw [← hat.center]; exact (𝔗.K.type z).C.center
  · rw [𝔗.center.1 z hnp]
    change (𝔗.K.type z).C.pr ((𝔗.K.type z).C.ψ (L'.emb (B'.u z))) = 0
    rw [← hat.center, ((𝔗.K.type z).C.pr_emb _ (𝔗.K.type z).C.center).2, (𝔗.K.type z).H.h_center]
  · rw [𝔗.center.1 z hnp, anchorLevel_center 𝔗.center]
    change (𝔗.K.type z).dev (B'.a z) _ = 0
    unfold ConstraintType.dev
    cases hl : (𝔗.K.type z).lev with
    | none => rfl
    | some r => exact sub_eq_zero.2 (hat.second r hl).2.1

lemma pts_subset : ↑𝔗.K.pts ⊆ P' := 𝔗.pts_eq.le

/-- The levels at the centre. -/
abbrev lam : Fin (B'.top + 1) → ℝ := anchorLevel 𝓕'.𝔅 L' hB' 𝔗.A v₀'

variable [CompactSpace Q]

include 𝔗 in
/-- **The transition near the centre.**  Let `𝓕` be a family of the building `B` with loops `L` and centre `v₀`, and `𝓕'` a family of a building isomorphic to `B` with data `𝔗`.  There are a neighbourhood `O` of the centre and a map `f`,
sc-smooth on `O ∩ {r ≥ 0}`, which maps the centre to the centre, such that for `q ∈ O` with `r ≥ 0` for which `Ψ(q)` is a building with values in `ℝ × Q`, `Ψ'(f(q))` is such a building and is isomorphic to `Ψ(q)`. -/
theorem exists_transition (𝓕 : BuildingFamily B P F₀) (L : BaseLoops B N) {β : ℝ → ℝ} (hβ : IsCutoff β) {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) (Φ : Building.Iso (bld hB) (bld hB')) :
    ∃ (O : Set ((𝓕.PSp N hB) 0)) (f : (𝓕.PSp N hB) 0 → (𝓕'.PSp N' hB') 0), IsOpen O ∧ 𝓕.pZero N hB v₀ ∈ O ∧ f (𝓕.pZero N hB v₀) = 𝓕'.pZero N' hB' v₀' ∧
      IsScSmooth (E := 𝓕.PSp N hB) (F := 𝓕'.PSp N' hB') (O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) f ∧
      ∀ p ∈ O, (∀ m, 0 ≤ p.1.1 m) → ∀ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ,
        (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 ζ).2 ∈ range L.emb) →
        (∀ m, 0 ≤ (f p).1.1 m) ∧ ∃ hb' : (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_parO (f p)) (f p).1).IsBuilding 3 (δ.δ 0).δ,
          (∀ ζ ∉ (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_parO (f p)) (f p).1).punct, (glueMap β' 𝓕'.𝔅 L' (𝓕'.agrees_parO (f p)) (f p).1 ζ).2 ∈ range L'.emb) ∧
          Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb'⟩) := by
  have hPs : Disjoint P' B'.special := 𝔗.pts_eq ▸ disjoint_left.2 fun z hz => (𝔗.con z (Finset.mem_coe.1 hz)).1
  have hPf : P'.Finite := 𝔗.pts_eq ▸ 𝔗.K.pts.finite_toSet
  have hfin : ∀ c, Finite (markedPieces B' P' c).marks := fun c => (admissible_markedPieces hB' hPf hPs c).finite
  let _ : ∀ c, Fintype (markedPieces B' P' c).marks := fun c => Fintype.ofFinite _
  have hA := 𝔗.anchor_off
  let g' : ∀ c, MovingGerm (𝓕'.T.F c) := 𝓕'.T.movingGerm
  -- the two centres
  obtain ⟨hO, hb₀, hv₀, ⟨Φ₁⟩⟩ := FamConv.exists_center_member (𝓕 := 𝓕) (L := L) (β := β) hβ h₀
  obtain ⟨hO', hb₀', hv₀', ⟨Φ₂⟩⟩ := FamConv.exists_center_member (𝓕 := 𝓕') (L := L') (β := β') hβ' 𝔗.center
  have hp : (𝓕.pZero N hB v₀).1 ∈ glueDom hB := mem_glueDom_of_zero rfl rfl
  have hp' : (𝓕'.pZero N' hB' v₀').1 ∈ glueDom hB' := mem_glueDom_of_zero rfl rfl
  have good : 𝓕'.GoodAt 𝔗.K β' g' (𝓕'.pZero N' hB' v₀') := (𝓕'.eventually_goodAt 𝔗.K g' hβ' hA 𝔗.split (fun z hz => (𝔗.con z hz).2) (fun i υ hυ => (𝔗.anchor_spec i υ hυ).1) 𝔗.center).self_of_nhds
  obtain ⟨htg, htc⟩ := tgt_center (hβ := hβ') (R := 𝔗.R) (𝓕'.center_mem_tgtSet 𝔗.center)
  have htp := (tgt_eq_iff (𝓕'.agrees_parO (𝓕'.pZero N' hB' v₀')) htg.1).1 htc
  let Φ₀ := Φ₁.symm.trans (Φ.trans Φ₂)
  -- the data of the transition
  obtain ⟨Θ, -, hΘ, -, hΘL, -⟩ := exists_contDiff_change (IsProperEmbedding.of_compactSpace L.smooth L.embedding.injective L.immersion : IsProperEmbedding E L.emb)
    (IsProperEmbedding.of_compactSpace L'.smooth L'.embedding.injective L'.immersion : IsProperEmbedding E L'.emb)
  obtain ⟨S, hS⟩ := BuildingFamily.exists_startIso hβ hβ' hΘL hp hp' hO hO' hb₀ hb₀' hv₀ hv₀' Φ₀
  obtain ⟨D⟩ := BuildingFamily.exists_moveData S
  obtain ⟨M, -⟩ := D.exists_movedPoints 𝔗.pts_subset hβ hβ' hΘ (.of_mem hp) hO (.of_mem hp') good hA 𝔗.sat (G := fun _ => True) (Eventually.of_forall fun _ => trivial)
  obtain ⟨T⟩ := M.exists_heights 𝔗.lam hβ hβ' hΘ (.of_mem hp) hO (.of_mem hp') hp'.2 good Φ₀.top.symm hA rfl
  obtain ⟨O₁, o1, o2, o3, f, f0, fs, fa, key⟩ := T.exists_transition hβ hβ' hΘ hΘL hp hO htg.1.1 htp.1 good hA rfl
    (fun c x y hx hy h => by
      have h1 := (mem_dom_iff_member (.of_mem hp) hO).2 hx
      have h2 := (mem_dom_iff_member (.of_mem hp') good.param).2 hy
      have h3 := Φ₀.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar (𝓕.pZero N hB v₀).1) (𝓕.agrees_parO (𝓕.pZero N hB v₀)) ⟨c, x⟩)
      rw [(hS _ _ _ _).2 h] at h3
      exact (glueBuilding_orbit (p := ⟨D.e c, y⟩) h2).symm.trans (h3.trans (glueBuilding_orbit (p := ⟨c, x⟩) h1)))
    (fun c y hI x hJ h0 _ _ ϑ' hN => by
      obtain ⟨j, hj⟩ := M.exists_int_of_iso hp hO hp' good.param (M.par_start hO).symm Φ₀ (fun y q h => (hS _ _ _ _).2 (M.start_inv h.symm)) hI hJ h0 hN
      exact circle_eq_iff.2 ⟨-j, by rw [hj]; push_cast; ring⟩)
  -- the open conditions
  obtain ⟨V, hV, hV'⟩ := (isRelOpen_tgtDom hβ' 𝓕'.𝔅 𝔗.R hB').relOpen
  obtain ⟨V₂, v1, v2, v3⟩ := _root_.mem_nhds_iff.1 𝔗.building
  have hWo : IsOpen {p' : (𝓕'.PSp N' hB') 0 | p' ∈ V₂ ∧ p'.1 ∈ V} := v2.inter (hV.preimage continuous_fst)
  obtain ⟨V₁, hV₁, hVe⟩ := (_root_.continuousOn_iff'.1 fs.isSc1.isSc0.continuousOn_base) _ hWo
  obtain ⟨O₂, h2, o4, o5⟩ := _root_.mem_nhds_iff.1 T.eventually_floor
  have o4' : IsOpen (O₂ ∩ {p : (𝓕.PSp N hB) 0 | p.1 ∈ glueOpen hB}) := o4.inter ((isOpen_glueOpen hB).preimage continuous_fst)
  have h00 : 𝓕.pZero N hB v₀ ∈ f ⁻¹' {p' : (𝓕'.PSp N' hB') 0 | p' ∈ V₂ ∧ p'.1 ∈ V} := by rw [mem_preimage, f0]; exact ⟨v3, (hV'.subset htg).1⟩
  have hp₀V : 𝓕.pZero N hB v₀ ∈ V₁ := by
    have h01 : 𝓕.pZero N hB v₀ ∈ V₁ ∩ (O₁ ∩ {p | ∀ m, 0 ≤ p.1.1 m}) := by rw [← hVe]; exact ⟨h00, o2, hp.2⟩
    exact h01.1
  have hsub : ((O₁ ∩ V₁) ∩ (O₂ ∩ {p : (𝓕.PSp N hB) 0 | p.1 ∈ glueOpen hB})) ∩ {p | ∀ m, 0 ≤ p.1.1 m} ⊆ O₁ ∩ {p | ∀ m, 0 ≤ p.1.1 m} := fun p hp => ⟨hp.1.1.1, hp.2⟩
  refine ⟨(O₁ ∩ V₁) ∩ (O₂ ∩ {p | p.1 ∈ glueOpen hB}), f, (o1.inter hV₁).inter o4', ⟨⟨o2, hp₀V⟩, o5, hp.1⟩, f0,
    IsScSmooth.of_subset (𝓕.isScDomain_inter ((o1.inter hV₁).inter o4')) hsub fs, fun p hpO hr hb hv => ?_⟩
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key p hpO.1.1 hr
  have hfam := MovedPoints.famPar_eq (M := M) k4 k5
  have hpar := MovedPoints.parO_eq hfam
  have hOf := MovedPoints.famPar_mem hfam
  have hpW := o3 hpO.1.1
  have hpU := T.sub hpW
  have hpg : p.1 ∈ glueDom hB := ⟨hpO.2.2, hr⟩
  have hfg : (f p).1 ∈ glueDom hB' := mem_glueDom_of_tauDom k1
  have hfl := h2 hpO.2.1 hpg
  have h02 : p ∈ V₁ ∩ (O₁ ∩ {p | ∀ m, 0 ≤ p.1.1 m}) := ⟨hpO.1.2, hpO.1.1, hr⟩
  rw [← hVe] at h02
  obtain ⟨hU, hVm⟩ := h02.1
  have htf : (f p).1 ∈ tgtDom hβ' 𝓕'.𝔅 𝔗.R hB' := hV'.symm.subset ⟨hVm, hfg.2⟩
  have hval := k6 _ (𝓕'.agrees_parO (f p))
  -- the values
  have hrng : ∀ q ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar (f p).1), q ∉ B'.punct → (glueAt β' 𝓕'.𝔅 L' (𝓕'.agrees_parO (f p)) (f p).1 q).2 ∈ range L'.emb := fun q hq hqp => by
    rw [hval q hq hqp]
    obtain ⟨c', y⟩ := q
    obtain ⟨c, rfl⟩ := D.e.surjective c'
    obtain ⟨x, hx, e⟩ := 𝓕.T.exists_rep (𝓕.parO p) c ((D.g c).inv (D.tau 𝔗.K (p, M.x p) c) (M.tgtPr p c y))
    have hx' : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1) := (mem_dom_iff_member (GlueReg.of_mem hpg) (M.param p hpU)).2 hx
    have h1 := fun h => hqp ((M.punct_iff hpU hpg hfg hOf k3 hpar hfl hx' hq e.symm).2 h)
    obtain ⟨u, hu⟩ := hv (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, x⟩) fun h => h1 ((glueBuilding_mem_punct hpg hx').1 h)
    rw [glueMap_proj 𝓕.𝔅 L (𝓕.agrees_parO p) hβ p.1 hx'] at hu
    have h2 : (M.newMap 𝔗.lam p ⟨D.e c, y⟩).2 = L.emb u := by
      rw [MovedPoints.newMap_mk]
      exact (congrArg Prod.snd (M.oldVal_eq hβ hpU hx e.symm)).trans hu.symm
    exact ⟨u, ((congrArg Θ h2).trans (hΘL u)).symm⟩
  have htgt := tgt_eq_self (R := 𝔗.R) (𝓕'.agrees_parO (f p)) htf.1 k2 hrng
  have hb' := v1 hU hfg.2 htgt
  refine ⟨hfg.2, hb', glueMap_mem_of_tgt_eq (𝓕'.agrees_parO (f p)) htf htgt, ?_⟩
  -- the angles
  have hang : M.AnglesMatch p (f p) := fun c y hI h0 => by
    rw [k3] at h0
    have h1 : (𝓕'.pZero N' hB' v₀').1.1 (ifaceIdx hB' ⟨(_, _), hI⟩) = 0 := rfl
    obtain ⟨x, hJ, -, -, h5⟩ := fa c y hI h1
    exact ⟨x, hJ, h5 p hpO.1.1⟩
  obtain ⟨Ψ, -⟩ := T.exists_buildingIso (β' := β') hβ hΘL hpW hpg hfl (p' := f p) hfg hOf k3 hpar (fun c q hq hqp => (hval _ hq hqp).trans (by rw [M.newMap_mk]; rfl)) hv hang hb hb'
  exact ⟨Ψ⟩

end FamTarget

/-! ## 2. Existence -/

/-- **Constraints at given points**, without a condition on the automorphisms. -/
theorem exists_constraints_at (hB' : B'.IsBuilding 3 (δ.δ 0).δ) (𝔅 : BuildingDisks B') (L' : BaseLoops B' N') (A : Anchors B') {ℛ : RN N' → RN N'} (pts : Finset (NodedSurface.sigma Y').S)
    (hcore : ∀ z ∈ pts, ∀ x ∈ B'.punct ∪ (NodedSurface.sigma Y').nodalPts, z ∉ (𝔅.chart x).symm '' closedBall 0 1) (hanchor : ∀ z ∈ pts, ∀ i, z ∉ A.Υ i) (type : (NodedSurface.sigma Y').S → ConstraintType (E := E) L'.emb ℛ) :
    ∃ K : Constraints (E := E) 𝔅 A L'.emb ℛ, K.pts = pts ∧ K.type = type := by
  obtain ⟨V, hV, hVd⟩ := pts.finite_toSet.t2_separation
  have hfin : (B'.punct ∪ (NodedSurface.sigma Y').nodalPts).Finite := hB'.finite_punct.union (NodedSurface.sigma Y').finite_nodalPts
  have hN : ∀ z ∈ pts, ∀ᶠ y in 𝓝 z, y ∈ V z ∧ (∀ x ∈ B'.punct ∪ (NodedSurface.sigma Y').nodalPts, y ∉ (𝔅.chart x).symm '' closedBall 0 1) ∧ ∀ i, y ∉ A.Υ i := fun z hz => by
    have h2 : ∀ᶠ y in 𝓝 z, ∀ x ∈ B'.punct ∪ (NodedSurface.sigma Y').nodalPts, y ∉ (𝔅.chart x).symm '' closedBall 0 1 :=
      (eventually_all_finite hfin).2 fun x hx => (isClosed_disc (𝔅.isHolChart hx).2).isOpen_compl.mem_nhds (hcore z hz x hx)
    have h3 : ∀ᶠ y in 𝓝 z, ∀ i, y ∉ A.Υ i := eventually_all.2 fun i => (A.Υ i).finite_toSet.isClosed.isOpen_compl.mem_nhds (hanchor z hz i)
    filter_upwards [(hV z).2.mem_nhds (hV z).1, h2, h3] with y b1 b2 b3 using ⟨b1, b2, b3⟩
  have hex : ∀ z, ∃ χ : (NodedSurface.sigma Y').S → ℝ, z ∈ pts → ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ ∧ χ z = 1 ∧ ∀ y ∈ tsupport χ, y ∈ V z ∧
      (∀ x ∈ B'.punct ∪ (NodedSurface.sigma Y').nodalPts, y ∉ (𝔅.chart x).symm '' closedBall 0 1) ∧ ∀ i, y ∉ A.Υ i := fun z => by
    by_cases hz : z ∈ pts
    · obtain ⟨χ, h1, h2, h3⟩ := exists_cutoff_near z (hN z hz)
      exact ⟨χ, fun _ => ⟨h1, h2, fun y hy => h3 hy⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose χ hχ using hex
  exact ⟨{ pts := pts, type := type, χ := χ
           smooth := fun z hz => (hχ z hz).1
           one := fun z hz => (hχ z hz).2.1
           core := fun z hz x hx => Set.disjoint_left.2 fun y hy h => ((hχ z hz).2.2 y hy).2.1 x hx h
           anchor := fun z hz i x hx h => ((hχ z hz).2.2 x h).2.2 i hx
           disj := fun z hz z' hz' hne => Set.disjoint_left.2 fun y hy hy' => Set.disjoint_left.1 (hVd hz hz' hne) ((hχ z hz).2.2 y hy).1 ((hχ z' hz').2.2 y hy').1 }, rfl, rfl⟩

/-- **The data on the right side exist.**  Let `P'` be a finite set of additional points which stabilizes the domain, each of them visible or, on a trivial cylinder, a point at which the building is transversal to a constraint of the second kind.
Then there is a natural family with the additional points `P'` and discs in given neighbourhoods which has data `FamTarget`, for all loops `L'`, cut-off functions and centres.  The set `P'` need not be invariant under the automorphisms. -/
theorem exists_famTarget [CompactSpace Q] (hB' : B'.IsBuilding 3 (δ.δ 0).δ) (A : Anchors B') (hA : ∀ i, ∀ x ∈ A.Υ i, ¬ B'.IsTrivialCyl x ∧ x ∉ B'.special) (P' : Finset (NodedSurface.sigma Y').S)
    (hP : ∀ z ∈ P', (∀ i, z ∉ A.Υ i) ∧ (B'.IsVisible z ∨ B'.IsCylPoint z)) (hst : ∀ c, HasStableComponents (Y' c) (piecePts (B'.special ∪ P') c))
    {U : (NodedSurface.sigma Y').S → Set (NodedSurface.sigma Y').S} (hU : ∀ z, U z ∈ 𝓝 z) :
    ∃ (𝓕' : BuildingFamily B' P' (⋃ i, (A.Υ i : Set (NodedSurface.sigma Y').S))) (ρ : ℝ), 𝓕'.IsNat ρ ∧ (∀ z ∈ B'.punct ∪ (NodedSurface.sigma Y').nodalPts, (𝓕'.𝔅.chart z).symm '' closedBall 0 1 ⊆ U z) ∧
      ∀ {N' : ℕ} (L' : BaseLoops B' N') {β' : ℝ → ℝ} (hβ' : IsCutoff β') {v₀' : (ZSp δ hB' N') 0}, IsCenter 𝓕'.𝔅 L' v₀' → Nonempty (FamTarget 𝓕' L' hβ' v₀') := by
  have hPs : ∀ z ∈ P', z ∉ B'.special := fun z hz => (hP z hz).2.elim (fun h => h.not_special) fun h => h.not_special
  obtain ⟨V, hV, hbd⟩ := exists_isBuilding_model hB'
  obtain ⟨𝓕', ρ, hn, hsm⟩ := exists_nat_buildingFamily hB' P'.finite_toSet (disjoint_left.2 hPs) hst (F := ⋃ i, (A.Υ i : Set (NodedSurface.sigma Y').S)) (finite_iUnion fun i => (A.Υ i).finite_toSet)
    (V := fun z => U z ∩ V z) fun z => inter_mem (hU z) (hV z)
  refine ⟨𝓕', ρ, hn, fun z hz => (hsm z hz).trans inter_subset_left, fun {N'} L' {β'} hβ' {v₀'} h₀ => ?_⟩
  have hφ : IsProperEmbedding E L'.emb := IsProperEmbedding.of_compactSpace L'.smooth L'.embedding.injective L'.immersion
  obtain ⟨ℛ, O₁, r1, r2, r3, r4, r5⟩ := exists_contDiff_retraction hφ
  let R : TargetProj L' := ⟨ℛ, O₁, r1, r2, r3, r4, r5⟩
  obtain ⟨x₀, -⟩ := hB'.nontrivial 0 (Nat.zero_le _)
  obtain ⟨D₀⟩ : Nonempty (ConstraintType (E := E) L'.emb ℛ) := nonempty_constraintType H (B'.u x₀) hφ r1 r2 r3 r4 r5
  have hD : ∀ z, ∃ D : ConstraintType (E := E) L'.emb ℛ, z ∈ P' → ConstraintAt A hB' D z := fun z => by
    by_cases hz : z ∈ P'
    swap
    · exact ⟨D₀, fun h => absurd h hz⟩
    rcases (hP z hz).2 with h | h
    · obtain ⟨T, hT, hb⟩ := h.transversal
      obtain ⟨C⟩ := exists_sliceChart hφ r1 r2 r3 r4 r5 T
      exact ⟨.ofFirst T C, fun _ => ⟨hT, fun _ => ⟨h.not_cyl, hb⟩, fun r hr => absurd hr (by simp [ConstraintType.ofFirst])⟩⟩
    · obtain ⟨T, hT, hb⟩ := h.transversal
      obtain ⟨C⟩ := exists_sliceChart hφ r1 r2 r3 r4 r5 T
      exact ⟨.ofSecond T C (B'.a z - anchorMean A (flo hB' z) (flo hB' z).2), fun _ => ⟨hT, fun hl => absurd hl (by simp [ConstraintType.ofSecond]), fun r hr => ⟨h.cyl, Option.some.inj hr, hb⟩⟩⟩
  choose type htype using hD
  obtain ⟨K, k1, k2⟩ := exists_constraints_at hB' 𝓕'.𝔅 L' A (ℛ := ℛ) P' (fun z hz x hx => 𝓕'.notMem_disc hx (Or.inr hz) (hPs z hz)) (fun z hz => (hP z hz).1) type
  refine ⟨{ center := h₀, split := hn.split, R := R, A := A, anchor_sub := subset_rfl, anchor_spec := hA, K := K, pts_eq := by rw [k1], con := fun z hz => ?_, building := ?_ }⟩
  · rw [k1] at hz; rw [k2]; exact ⟨hPs z hz, htype z hz⟩
  · have key : ∀ (p : (𝓕'.PSp N' hB') 0) (o o' : 𝓕'.T.Par), o = o' → (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_nodal o) p.1).IsBuilding 3 (δ.δ 0).δ → (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_nodal o') p.1).IsBuilding 3 (δ.δ 0).δ := by
      rintro p o _ rfl h; exact h
    filter_upwards [hbd 𝓕' (fun z hz => (hsm z hz).trans inter_subset_right) L' R hβ' h₀] with p h1 hr ht
    obtain ⟨b1, b2⟩ := h1 hr
    exact key p _ _ (funext fun c => (optO_eq _ (b1 c)).symm) (b2 ht)

/-! ## 3. The change of the family -/

/-- **Convergence in the coordinates of another family.** -/
theorem FamConv.change [CompactSpace Q] {𝓕 : BuildingFamily B P F₀} {L : BaseLoops B N} {β : ℝ → ℝ} (hβ : IsCutoff β) {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) {𝓕' : BuildingFamily B' P' F'} {L' : BaseLoops B' N'} {β' : ℝ → ℝ}
    {hβ' : IsCutoff β'} {v₀' : (ZSp δ hB' N') 0} (𝔗 : FamTarget 𝓕' L' hβ' v₀') (Φ : Building.Iso (bld hB) (bld hB')) {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ} (C : FamConv 𝓕 L β v₀ l αs) :
    Nonempty (FamConv 𝓕' L' β' v₀' l αs) := by
  obtain ⟨p, hp, h1⟩ := C.exists_params hβ
  obtain ⟨O, f, o1, o2, f0, fs, key⟩ := 𝔗.exists_transition 𝓕 L hβ h₀ Φ
  have hO : ∀ᶠ i in l, p i ∈ O := hp.eventually (o1.mem_nhds o2)
  refine FamConv.nonempty_of_params hβ' (p := fun i => f (p i)) ?_ ?_
  · have h2 := continuousOn_of_isScSmooth fs _ ⟨o2, fun _ => le_rfl⟩
    rw [ContinuousWithinAt, f0] at h2
    exact h2.comp (tendsto_nhdsWithin_iff.2 ⟨hp, by filter_upwards [hO, h1] with i a b using ⟨a, b.1⟩⟩)
  · filter_upwards [hO, h1] with i a ⟨b1, hb, b2, ⟨Ψ⟩⟩
    obtain ⟨c1, hb', c2, ⟨Ψ'⟩⟩ := key _ a b1 hb b2
    exact ⟨c1, hb', c2, ⟨Ψ'.symm.trans Ψ⟩⟩

end SFT
