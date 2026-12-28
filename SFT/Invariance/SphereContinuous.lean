import SFT.Invariance.SphereGlued
import SFT.Invariance.ChartOffValues
import SFT.Invariance.SphereSolutions
import SFT.Invariance.MarkedOpen

/-!
# The replacement of the marked sphere is continuous

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.2, 9.2, 10 and 11.1.

On the space of stable buildings the operation `[α] ↦ [α']`, where `α'` is `α` with the constant map `q` on the marked sphere, is continuous in the building and in `q`. In the charts it is the map `ρ_q` between the chart `X` and the chart `X_{q₀}`, for `q` near `q₀`.

* `IsFreePart.exists_constLin`: the constant vectors on a free part, linear in the value.
* `ChartData.IsSphereChart.continuous_rep₂`: `(q, p) ↦ ρ_q(p)` is continuous.
* `ChartData.IsSphereChart.exists_iso_glued_val`: the building of `X_{q'}` at `ρ_q(p)` is the building of `X` at `p` with the constant map `q` on the marked sphere.
* `exists_full_sphereChart`: charts adapted to the marked sphere, at every building with a marked sphere.
* **`continuousOn_setSphereClass`**, **`isOpen_viaU`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT
open GWMemoir.Neck (fstSc sndSc)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The value as a parameter -/

section Const

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {C : Set (NodedSurface.sigma Y).S}

open Classical in
/-- The constant vectors on `C`, linear in the value. -/
theorem IsFreePart.exists_constLin (hC : IsFreePart B C) (hB : B.IsBuilding 3 (δ.δ 0).δ) : ∃ κ : (ℝ × RN N) →ₗ[ℝ] ((endSystem δ hB).sp (ℝ × RN N) 3 (Nat.le_succ 2)) 0,
    ∀ w y, (endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y (κ w) = if y ∈ C then w else 0 := by
  have h := fun w : ℝ × RN N => (hC.exists_constVec hB w).choose_spec.2
  refine ⟨{ toFun := fun w => (hC.exists_constVec hB w).choose, map_add' := fun w w' => ?_, map_smul' := fun c w => ?_ }, h⟩
  · refine EndSystem.ev_injective fun y => ?_
    rw [map_add, h, h, h]; split_ifs <;> simp
  · refine EndSystem.ev_injective fun y => ?_
    rw [RingHom.id_apply, map_smul, h, h]; split_ifs <;> simp

/-- `(q, v) ↦ replL q v` is continuous. -/
theorem continuous_replL₂ {hB : B.IsBuilding 3 (δ.δ 0).δ} {A : Anchors B} {i : Fin (B.top + 1)} (hC : IsLevelPart hB A C i) (𝔅 : BuildingDisks B) (L : BaseLoops B N) :
    Continuous fun x : Q × (ZSp δ hB N) 0 => replL hC 𝔅 L x.1 x.2 := by
  classical
  obtain ⟨κ, hκ⟩ := hC.free.exists_constLin (N := N) hB
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have h1 : ∀ x : Q × (ZSp δ hB N) 0, replL hC 𝔅 L x.1 x.2 = replL hC 𝔅 L x₀.1 x.2 + ZSp.mk 0 (κ (0, L.emb x.1 - L.emb x₀.1)) := fun x => by
    refine ZSp.ext ?_ (EndSystem.ev_injective fun y => ?_)
    · exact (add_zero (ZSp.par x.2)).symm
    · refine (ev_replV hC.free hB _ x.2 y).trans (Eq.trans ?_ (map_add ((endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y) (ZSp.rest (replL hC 𝔅 L x₀.1 x.2)) (κ (0, L.emb x.1 - L.emb x₀.1))).symm)
      rw [hκ, show (endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y (ZSp.rest (replL hC 𝔅 L x₀.1 x.2)) = _ from ev_replV hC.free hB _ x.2 y]
      split_ifs
      · exact Prod.ext (add_zero _).symm (add_sub_cancel _ _).symm
      · exact (add_zero _).symm
  have h2 : Continuous fun v => replL hC 𝔅 L x₀.1 v := continuous_of_isScSmooth (isScSmooth_replL hC 𝔅 L x₀.1)
  have h3 : Continuous κ := κ.continuous_of_finiteDimensional
  have h4 : Continuous L.emb := L.embedding.continuous
  have h5 : Continuous fun x : Q × (ZSp δ hB N) 0 => κ (0, L.emb x.1 - L.emb x₀.1) := h3.comp (continuous_const.prodMk ((h4.comp continuous_fst).sub continuous_const))
  have h6 : Continuous fun x : Q × (ZSp δ hB N) 0 => replL hC 𝔅 L x₀.1 x.2 + ZSp.mk 0 (κ (0, L.emb x.1 - L.emb x₀.1)) := (h2.comp continuous_snd).add (continuous_const.prodMk h5)
  exact (h6.congr fun x => (h1 x).symm).continuousAt

end Const

namespace ChartData

variable [T2Space Q] {X : ChartData δ} {i : Fin (X.B.top + 1)} (hX : X.IsSphereChart i)

namespace IsSphereChart

theorem continuous_rep₂ : Continuous fun x : Q × X.Sp 0 => hX.rep x.1 x.2 := by
  have hu := isScDomain_univ X.Sp
  have hr : Continuous fun p : X.Sp 0 => p.1.1 := continuous_of_isScSmooth (((fstSc _ _).comp (fstSc (GSp δ X.hB X.N) _)).isScSmooth hu)
  have ha : Continuous fun p : X.Sp 0 => p.1.2.1 := continuous_of_isScSmooth (((fstSc _ _).comp ((sndSc _ _).comp (fstSc (GSp δ X.hB X.N) _))).isScSmooth hu)
  have hv : Continuous fun p : X.Sp 0 => p.1.2.2 := continuous_of_isScSmooth (((sndSc _ _).comp ((sndSc _ _).comp (fstSc (GSp δ X.hB X.N) _))).isScSmooth hu)
  have hp : Continuous fun p : X.Sp 0 => p.2 := continuous_of_isScSmooth ((sndSc _ _).isScSmooth hu)
  have h0 := continuous_replL₂ hX.levelPart X.𝓕.𝔅 X.L
  have h1 : Continuous fun x : Q × X.Sp 0 => (x.1, x.2.1.2.2) := continuous_fst.prodMk (hv.comp continuous_snd)
  have h := h0.comp h1
  exact ((hr.comp continuous_snd).prodMk ((ha.comp continuous_snd).prodMk h)).prodMk (hp.comp continuous_snd)

variable [CompactSpace Q] {q : Q} (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q)

/-- The points of `X` go to points of `X_q` under the map with any value `q₁`, if they lie in the neighbourhood of the centre of `X_q`. -/
theorem rep_mem_self {q₁ : Q} {p : X.Sp 0} (hp : p ∈ X.O) (h : hX.rep q₁ p ∈ (hX.chart q hq).U) : hX.rep q₁ p ∈ (hX.chart q hq).O := by
  have h7 := r_nonneg hp
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := mem_O_iff.1 hp
  refine hX.mem_chart hq h h7 (Constraints.mem_dom_replL hX.levelPart (hK := hX.pts_notMem) q₁ h3) ?_ ?_ ?_
  · rw [hX.tgt_rep, h4]; rfl
  · exact (Constraints.kap_replL hX.levelPart (hK := hX.pts_notMem) q₁ h3).trans (congrArg _ h5)
  · exact (anchorLevel_replL hX.levelPart X.𝓕.𝔅 X.L q₁ p.1.2.2).trans h6

theorem isBuilding_self {p : X.Sp 0} (hp : p ∈ X.O) : (glueBuilding (hB := X.hB) X.β (X.𝓕.𝔅.withMaps X.B.a X.B.u) (X.L.withMaps X.B.a X.B.u) (X.𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ := isBuilding hp

set_option maxHeartbeats 1000000 in
/-- **The building of `X_q` at `ρ_{q₁}(p)`** is the building of `X` at `p` with the constant map `q₁` on the marked sphere; the isomorphism is the identity on the common surface. -/
theorem exists_iso_glued_val (q₁ : Q) {p : X.Sp 0} (hp : p ∈ X.O) (hp' : hX.rep q₁ p ∈ (hX.chart q hq).O) (hs : (glued p hp).sphereSet = pr p '' X.sph) (h : (glued p hp).IsMarked) :
    ∃ f : Building.Iso ((glued p hp).setSphere h q₁) (glued (X := hX.chart q hq) (hX.rep q₁ p) hp'), ∀ ζ : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S, f.φ.φ ζ = ζ := by
  have h2 : (glueBuilding (hB := hX.hBS q) X.β (X.𝓕.𝔅.withMaps (hX.aS q) (hX.uS q)) (X.L.withMaps (hX.aS q) (hX.uS q)) (X.𝓕.agrees_parO p) ((p.1.1, p.1.2.1, replL hX.levelPart X.𝓕.𝔅 X.L q₁ p.1.2.2) : (GSp δ X.hB X.N) 0)).IsBuilding 3 (δ.δ 0).δ := hX.isBuilding_chart hq hp'
  have h4 := hX.sphereLevel_glued hp hs h
  have h5 := exists_iso_replL (q := q₁) (x := p.1) (a₁ := X.B.a) (u₁ := X.B.u) hX.levelPart X.hβ (X.𝓕.agrees_parO p) X.hB (hX.hBS q) hX.exists_piece.choose_spec (fun y hy => hX.uS_notMem hy) (isBuilding_self hp) h2 h hs h4
  exact h5

end IsSphereChart

end ChartData

/-! ## 2. Charts adapted to the marked sphere -/

variable [T2Space Q] [CompactSpace Q]

/-- **At every building with a marked sphere there is a full chart adapted to the marked sphere**; the values of its additional points of the first kind can be chosen off a finite set. -/
theorem exists_full_sphereChart (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) {Z : Set Q} (hZ : Z.Finite) :
    ∃ X : ChartData δ, X.IsFull ∧ X.AreaNear ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ (∃ i, X.IsSphereChart i) ∧ ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ∉ Z := by
  obtain ⟨x, hx⟩ := h.nonempty_mark
  have hx' := mark_subset_sphereSet hx
  obtain ⟨X, -, ⟨e⟩, ht, hN, hA, -, h1, h2, h3⟩ := Building.exists_nat_chartData_area_anchors_off (fun P => ⟨_, P.1.reps_nonempty.some_mem⟩) δ α hZ {α.data.floor x} (fun _ => α.sphereCentres h) (fun _ _ _ => sphereCentres_nonempty h)
    (fun i hi z hz => by rw [mem_singleton_iff.1 hi]; exact h.centres_spec hx' z hz) (fun _ _ f => sphereCentres_iso h h f) Neck.isCutoff_stdCutoff
  obtain ⟨U, a1, a2, a3, a4, -, -, hF⟩ := X.exists_isFull univ_mem
  have hlt : α.data.floor x < X.B.top + 1 := by rw [ht]; exact Nat.lt_succ_of_le (α.isBuilding.floor_le x)
  exact ⟨X.withU U a1 a2 a3 a4, hF, hA.withU a1 a2 a3 a4, ⟨e⟩, ⟨⟨_, hlt⟩, ChartData.isSphereChart_of (X := X.withU U a1 a2 a3 a4) h hN e (h1 e ⟨_, hlt⟩ rfl) (disjoint_left.2 (forall_mem_image.2 fun z hz => h.notMem_sphereSet (h2 e z hz)))⟩, h3⟩

/-! ## 3. Continuity -/

variable [HasProperEmbedding E Q]

/-- The class of the building of a chart depends continuously on the parameter. -/
theorem ChartData.continuous_buildingClass {X : ChartData δ} (hX : X.IsFull) : Continuous (Y := BldSpace δ) fun x : X.Space => buildingClass δ (ChartData.glued x.down.1 x.down.2) := by
  let D := buildingsData δ
  let _ := orbitTop D.compatible D.cover
  let Ψ : (buildingUniformizers δ fun _ => True).Unif := ⟨X.uniformizer hX, _, ChartData.uniformizer_isAt hX X.centerPt, X, hX, trivial, rfl⟩
  have ho := isOrbitChart_orbitTop D.compatible D.cover Ψ
  refine ho.continuous.congr fun x => ?_
  exact ((buildingClass_eq_iff _).2 ⟨Iso.refl _⟩).symm

/-- The classes of the buildings of a chart near the centre form a neighbourhood. -/
theorem ChartData.nhds_buildingClass_le {X : ChartData δ} (hX : X.IsFull) (x₀ : X.Space) : @nhds (BldSpace δ) _ (buildingClass δ (ChartData.glued x₀.down.1 x₀.down.2)) ≤ map (fun x : X.Space => (buildingClass δ (ChartData.glued x.down.1 x.down.2) : BldSpace δ)) (𝓝 x₀) := by
  let D := buildingsData δ
  let _ := orbitTop D.compatible D.cover
  let Ψ : (buildingUniformizers δ fun _ => True).Unif := ⟨X.uniformizer hX, _, ChartData.uniformizer_isAt hX X.centerPt, X, hX, trivial, rfl⟩
  have ho := isOrbitChart_orbitTop D.compatible D.cover Ψ
  have h1 : (fun x : X.Space => buildingClass δ (ChartData.glued x.down.1 x.down.2)) = fun x => (buildings δ).π ((X.uniformizer hX).obj x) := funext fun x => (buildingClass_eq_iff _).2 ⟨Iso.refl _⟩
  have h2 := ho.isOpenMap.nhds_le x₀
  rw [h1, show buildingClass δ (ChartData.glued x₀.down.1 x₀.down.2) = _ from congrFun h1 x₀]
  exact h2

omit [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] in
theorem tendsto_of_lift {A B Z ι : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z] {π : A → Z} (hπ : Continuous π) {v : A → B} (hv : IsInducing v) {l : Filter ι} {g : ι → B} {a₀ : A} (hg : Tendsto g l (𝓝 (v a₀)))
    {c : ι → Z} (hc : ∀ᶠ j in l, ∃ a, v a = g j ∧ c j = π a) : Tendsto c l (𝓝 (π a₀)) := by
  intro V hV
  have h2 := hπ.continuousAt hV
  rw [hv.nhds_eq_comap] at h2
  obtain ⟨W, hW, hWV⟩ := h2
  have h4 : ∀ᶠ j in l, g j ∈ W := hg hW
  refine (hc.and h4).mono fun j hj => ?_
  obtain ⟨⟨a, h, hj⟩, hjW⟩ := hj
  rw [hj]
  exact hWV (show v a ∈ W from h ▸ hjW)

/-- Convergence in a chart gives convergence of the classes. -/
theorem ChartData.tendsto_buildingClass {X : ChartData δ} (hX : X.IsFull) {ι : Type*} {l : Filter ι} {g : ι → X.Sp 0} {p₀ : X.Sp 0} (hp₀ : p₀ ∈ X.O) (hg : Tendsto g l (𝓝 p₀)) {c : ι → BldSpace δ}
    (hc : ∀ᶠ j in l, ∃ h : g j ∈ X.O, c j = buildingClass δ (ChartData.glued (g j) h)) : Tendsto c l (@nhds (BldSpace δ) _ (buildingClass δ (ChartData.glued p₀ hp₀))) := by
  have h3 : IsInducing fun y : X.Space => y.down.1 := IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
  exact tendsto_of_lift (ChartData.continuous_buildingClass hX) h3 (a₀ := ULift.up ⟨p₀, hp₀⟩) hg (hc.mono fun j ⟨h, hj⟩ => ⟨ULift.up ⟨g j, h⟩, rfl, hj⟩)

set_option maxHeartbeats 1000000 in
/-- **The replacement of the marked sphere is continuous** in the building and in the value `q`. -/
theorem continuousOn_setSphereClass : ContinuousOn (fun p : BldSpace δ × Q => setSphereClass p.1 p.2) (markedSet δ ×ˢ univ) := by
  rintro ⟨z₀, q₀⟩ ⟨hz, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨α, rfl⟩ := exists_buildingClass z₀
  have h := mem_markedSet.1 hz
  obtain ⟨X, hF, hA, ⟨e⟩, ⟨i, hX⟩, hZ⟩ := exists_full_sphereChart α h (finite_singleton q₀)
  have hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q₀ := hZ
  obtain ⟨f, -⟩ := X.exists_isoCenter
  have hc : buildingClass δ (ChartData.glued X.centerPt.down.1 X.centerPt.down.2) = buildingClass δ α := buildingClass_eq.2 ⟨f.symm.trans e⟩
  -- a full chart at the replaced building
  obtain ⟨U, a1, a2, a3, a4, -, hO, hF'⟩ := (hX.chart q₀ hq).exists_isFull univ_mem
  set X' := (hX.chart q₀ hq).withU U a1 a2 a3 a4 with hX'
  have hmem : ∀ {q₁ : Q} {p : X.Sp 0}, p ∈ X.O → hX.rep q₁ p ∈ U → hX.rep q₁ p ∈ X'.O := fun {q₁ p} hp hU => hO ▸ ⟨hX.rep_mem_self hq hp (a4 hU), hU⟩
  have hcl : ∀ {q₁ : Q} {p : X.Sp 0} (hp : p ∈ X.O) (_ : (ChartData.glued p hp).sphereSet = ChartData.pr p '' X.sph) (_ : (ChartData.glued p hp).IsMarked) (hU : hX.rep q₁ p ∈ U), setSphereClass (buildingClass δ (ChartData.glued p hp)) q₁ = buildingClass δ (ChartData.glued (X := X') (hX.rep q₁ p) (hmem hp hU)) := fun {q₁ p} hp hs hm hU => by
    obtain ⟨g, -⟩ := hX.exists_iso_glued_val hq q₁ hp (hX.rep_mem_self hq hp (a4 hU)) hs hm
    exact (setSphereClass_buildingClass hm q₁).trans (buildingClass_eq.2 ⟨g⟩)
  have h0 : hX.rep q₀ X.center ∈ U := a2
  have hm0 : (ChartData.glued X.centerPt.down.1 X.centerPt.down.2).IsMarked := mem_markedSet.1 (hc ▸ hz)
  have h1 : Continuous fun x : X.Space × Q => hX.rep x.2 x.1.down.1 := hX.continuous_rep₂.comp (continuous_snd.prodMk ((continuous_subtype_val.comp continuous_uliftDown).comp continuous_fst))
  have hev : ∀ᶠ x : X.Space × Q in 𝓝 (X.centerPt, q₀), hX.rep x.2 x.1.down.1 ∈ U := h1.continuousAt.eventually (a1.mem_nhds h0)
  have hev' : ∀ᶠ x : X.Space × Q in 𝓝 (X.centerPt, q₀), (ChartData.glued x.1.down.1 x.1.down.2).IsMarked := by
    have h2 : Continuous (Y := BldSpace δ) fun x : X.Space × Q => buildingClass δ (ChartData.glued x.1.down.1 x.1.down.2) := (ChartData.continuous_buildingClass hF).comp continuous_fst
    filter_upwards [h2.continuousAt.eventually ((isClopen_markedSet (δ := δ)).isOpen.mem_nhds (mem_markedSet.2 hm0))] with x hx using mem_markedSet.1 hx
  have hA' : ∀ᶠ x : X.Space × Q in 𝓝 (X.centerPt, q₀), ∀ hp : x.1.down.1 ∈ X.O, SameAreas (X.𝓕.agrees_parO x.1.down.1) H X.B.u (ChartData.glued x.1.down.1 hp).data.u :=
    (show Tendsto (fun x : X.Space × Q => x.1.down.1) (𝓝 (X.centerPt, q₀)) (𝓝 X.center) from ((continuous_subtype_val.comp continuous_uliftDown).comp continuous_fst).tendsto (X.centerPt, q₀)).eventually hA
  have hT : Tendsto (fun x : X.Space × Q => setSphereClass (buildingClass δ (ChartData.glued x.1.down.1 x.1.down.2)) x.2) (𝓝 (X.centerPt, q₀)) (𝓝 (setSphereClass (buildingClass δ α) q₀)) := by
    rw [← hc, show setSphereClass (buildingClass δ (ChartData.glued X.centerPt.down.1 X.centerPt.down.2)) q₀ = _ from hcl X.center_mem (ChartData.IsSphereChart.sphereSet_center X.center_mem rfl) hm0 h0]
    refine ChartData.tendsto_buildingClass (X := X') hF' (g := fun x : X.Space × Q => hX.rep x.2 x.1.down.1) (hmem X.center_mem h0) (h1.tendsto (X.centerPt, q₀)) ?_
    filter_upwards [hev, hev', hA'] with x hx hm ha using ⟨hmem x.1.down.2 hx, hcl x.1.down.2 (hX.sphereSet_glued x.1.down.2 (ha x.1.down.2)) hm hx⟩
  change Tendsto (fun p : BldSpace δ × Q => setSphereClass p.1 p.2) (𝓝 (buildingClass δ α, q₀)) (𝓝 (setSphereClass (buildingClass δ α) q₀))
  have h4 : 𝓝 ((buildingClass δ α, q₀) : BldSpace δ × Q) ≤ map (Prod.map (fun x : X.Space => (buildingClass δ (ChartData.glued x.down.1 x.down.2) : BldSpace δ)) id) (𝓝 (X.centerPt, q₀)) := by
    have h5 := ChartData.nhds_buildingClass_le hF X.centerPt
    rw [hc] at h5
    refine (nhds_prod_eq (X := BldSpace δ) (x := buildingClass δ α) (y := q₀)).le.trans ?_
    rw [nhds_prod_eq, ← prod_map_map_eq', map_id]
    exact prod_mono h5 le_rfl
  exact (tendsto_map'_iff.2 hT).mono_left h4

/-- **The buildings which lie in an open set after the replacement of the sphere form an open set.** -/
theorem isOpen_viaU {𝒰 : Set (BldSpace δ)} (h𝒰 : IsOpen 𝒰) (q : Q) : IsOpen (viaU q 𝒰) := by
  have h := isClopen_markedSet (δ := δ)
  have h1 : ContinuousOn (fun z => setSphereClass z q) (markedSet δ) := continuousOn_setSphereClass.comp (continuous_id.prodMk continuous_const).continuousOn fun z hz => ⟨hz, trivial⟩
  exact h1.isOpen_inter_preimage h.isOpen h𝒰

end SFT
