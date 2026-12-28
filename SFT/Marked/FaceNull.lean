import SFT.Marked.NullVectors
import SFT.Hamiltonian.IndexSolutions
import SFT.Hamiltonian.FaceBlockChart
import SFT.Marked.StokesFaces

/-!
Eliashberg–Givental–Hofer, *Introduction to symplectic field theory* (GAFA 2000, Special volume), 1.7 and 2.3; Fish–Hofer, *Lectures on
Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definition 16.1.8.

# The faces with three or more pieces do not contribute to the integrals of the forms `Ω_w`

On a face of the space of solutions with more pieces than floors the pieces of one floor can be shifted against each other. These shifts are
tangent to the solutions, and they do not change the values at the marked points. So the pull back `Ω_w` of smooth forms by the
values at the marked points vanishes on such a face in the top degree.

* `tangentMapOnCLM_eq_zero_of_read`: the tangent map of `π ∘ l ∘ φ` is zero on the vectors whose coordinates lie in the kernel of `l`;
* **`FaceSetup.isNullVec_sh`**: the shifts are null vectors of the values at the marked points;
* `PartGerm.exists_kernel_vector`: a constant variation gives a reduced tangent vector in the kernels of all operators of the linearization;
* **`ConsistentPerturbation.exists_nullVec`**: at a solution with more pieces than floors there is such a vector which is not zero;
* **`ConsistentPerturbation.evalForm_eq_zero_of_face`**: `Ω_w` vanishes in the top degree on the tangent spaces of the boundary sheets at the
  solutions with two floors whose label is not of the form `({b}, {c})`;
* `TameOrientedOver.boundaryMeasure_eq_zero_of_form`: the boundary measure of a form which vanishes on the boundary sheets over a set;
* **`ConsistentPerturbation.boundaryMeasure_evalClass_face_eq_zero`**: in `stokes_faces` for `Ω_w` these faces have measure zero.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation Polyfold.SBLocalization

noncomputable section

namespace SFT

/-! ## 1. A map which is read through finitely many coordinates -/

section Read

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q]
  {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Let `f = π ∘ l ∘ φ` in a chart `φ`, with a bounded linear map `l` into a space of finite dimension and a smooth map `π`. Then
`Tf(α) = 0` for each tangent vector `α` whose coordinate vector lies in the kernel of `l`. -/
theorem tangentMapOnCLM_eq_zero_of_read {φ : MChart X} (hφ : P.IsChart φ) (l : φ.model.E 0 →L[ℝ] V) {π : V → Q} {O : Set V} (hO : IsOpen O) (hπ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ π O)
    {f : X → ULift.{1} Q} {U : Set X} (hf : P.IsScSmoothOn (QPoly E Q) f U) (hsub : U ⊆ φ.source) (he : ∀ y ∈ U, l (φ y) ∈ O ∧ f y = ULift.up (π (l (φ y)))) {x : P.Level 1} (hx : P.levelVal 1 x ∈ U)
    {y : (QPoly E Q).Level 1} (hy : f (P.levelVal 1 x) = (QPoly E Q).levelVal 1 y) {α : P.tangentFiber x} (hα : l (fiberCoord hφ (hsub hx) α) = 0) : tangentMapOnCLM hf hx hy α = 0 := by
  let e := chartAt E ((QPoly E Q).levelVal 1 y).down
  let ψ : MChart (ULift.{1} Q) := manifoldChart 𝓘(ℝ, E) Homeomorph.ulift.{1} e
  have hψ : (QPoly E Q).IsChart ψ := isChart_manifoldChart Homeomorph.ulift.{1} (IsManifold.subset_maximalAtlas (chart_mem_atlas E _))
  have hyψ : (QPoly E Q).levelVal 1 y ∈ ψ.source := mem_chart_source E _
  refine (tangentFiberEquiv hψ hyψ).injective (Subtype.ext (Eq.trans (b := (0 : E)) ?_ (map_zero (fiberCoord hψ hyψ)).symm))
  change fiberCoord hψ hyψ (tangentMapOnCLM hf hx hy α) = (0 : E)
  have hxV : P.levelVal 1 x ∈ TangentPre.fdomOn U φ f ψ := ⟨⟨hx, hsub hx⟩, by change f _ ∈ ψ.source; rw [hy]; exact hyψ⟩
  have hVo : IsOpen (TangentPre.fdomOn U φ f ψ) := TangentPre.isOpen_fdomOn hf φ ψ
  have hVφ : TangentPre.fdomOn U φ f ψ ⊆ φ.source := TangentPre.fdomOn_subset _ _ _ _
  have hmem : α.1 ∈ P.tangentPreimage (TangentPre.fdomOn U φ f ψ) := by
    rw [mem_tangentPreimage, tangentProj_eq_of_mem_fiber α.2]; exact hxV
  have hαV : tangentChartMap hφ α.1 ∈ retractTangent φ.model.E φ.model.C (φ '' TangentPre.fdomOn U φ f ψ) := by
    refine (TangentPre.mem_retractTangent_image_iff hVφ hVo ?_).2 (tangentChartMap_mem hφ (mem_tangentChartSet_of_mem_fiber (hsub hx) α.2))
    rw [tangentChartMap_fst_of_mem_fiber hφ (hsub hx) α.2, P.toBase_levelLift hφ (hsub hx) (levelVal_mem x)]
    exact ⟨_, hxV, rfl⟩
  rw [fiberCoord_apply, tangentMapOnCLM_apply, tangentChartMap_tangentMapOn hf hφ hψ hmem]
  obtain ⟨R, hR⟩ := φ.isScRetract_image hVφ hVo
  -- the coordinate expression of `π`
  let S : Set V := O ∩ π ⁻¹' e.source
  have hS : IsOpen S := hπ.continuousOn.isOpen_inter_preimage hO e.open_source
  let G : V → E := fun v => e (π v)
  have hG : ContDiffOn ℝ ∞ G S := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas E _))).comp (hπ.mono inter_subset_left) fun v hv => hv.2
  have hGs : IsScSmooth (E := ScBanach.const V) (F := ScBanach.const E) S G := by
    have h1 := isScSmoothRetractMap_const_of_contDiffOn (S' := univ) hS hG (mapsTo_univ _ _)
    exact h1.comp_isScSmooth (ScRetraction.id ⟨isPartialQuadrant_univ _, S, hS, (inter_univ _).symm⟩) (image_id _)
  let T : ScOperator φ.model.E (ScBanach.const V) := clmOp l
  have hTR : IsScSmooth (E := φ.model.E) (F := ScBanach.const V) R.U (T 0 ∘ R) :=
    IsScSmooth.comp R.relOpen.isScDomain (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) R.isScSmooth (mapsTo_univ _ _)
  have hO' : ∀ p ∈ R.U, ∃ z ∈ TangentPre.fdomOn U φ f ψ, φ z = R p := fun p hp => by
    have h1 := R.apply_mem_retract hp
    rw [hR] at h1; exact h1
  have hmaps : MapsTo (T 0 ∘ R) R.U S := fun p hp => by
    obtain ⟨z, hz, h1⟩ := hO' p hp
    have h2 := he z hz.1.1
    change l (R p) ∈ S
    rw [← h1]
    refine ⟨h2.1, ?_⟩
    have h3 : f z ∈ ψ.source := hz.2
    rw [h2.2] at h3
    exact h3
  have hz1 : (tangentChartMap hφ α.1).1 ∈ φ.model.E.lvlSet R.U 1 := by
    rw [← hR, retractTangent_eq] at hαV
    exact R.tangent_subset hαV
  have hw : l (tangentChartMap hφ α.1).2 = 0 := hα
  have hfix : scDeriv R.U R (tangentChartMap hφ α.1).1 (tangentChartMap hφ α.1).2 = (tangentChartMap hφ α.1).2 := by
    rw [← hR, retractTangent_eq] at hαV
    exact congrArg Prod.snd (R.mem_tangent_iff.1 hαV).2
  have h0 : scDeriv (E := φ.model.E) (F := ScBanach.const V) R.U (T 0 ∘ R) (tangentChartMap hφ α.1).1 (tangentChartMap hφ α.1).2 = 0 := by
    have h1 := SFT.scDeriv_comp_apply' R.relOpen (relOpen_univ' isOpen_univ) R.isScSmooth.isSc1 (T.isScSmooth (isScDomain_univ _)).isSc1 (mapsTo_univ _ _) hz1 (tangentChartMap hφ α.1).2
    rw [T.scDeriv_eq (isScDomain_univ _) (mem_univ _), hfix] at h1
    exact h1.symm.trans hw
  have h2 := SFT.scDeriv_comp_apply' R.relOpen (relOpen_univ' hS) hTR.isSc1 hGs.isSc1 hmaps hz1 (tangentChartMap hφ α.1).2
  rw [h0, map_zero] at h2
  have hsm : IsScSmoothRetractMap φ.model.E φ.model.C (φ '' TangentPre.fdomOn U φ f ψ) ψ.model.E ψ.model.C ψ.model.O (ψ ∘ f ∘ φ.symm) :=
    hf.smooth φ ψ hφ hψ _ hVo (fun _ h => h.1) (fun _ h => h.2)
  rw [retractTangentMap_apply hsm R hR hαV]
  refine Eq.trans ?_ h2.symm
  have h3 : EqOn ((ψ ∘ f ∘ φ.symm) ∘ R) (G ∘ T 0 ∘ R) R.U := fun p hp => by
    obtain ⟨z, hz, h1⟩ := hO' p hp
    change ψ (f (φ.symm (R p))) = G (l (R p))
    rw [← h1, φ.symm_apply_apply (hVφ hz), (he z hz.1.1).2]
    rfl
  exact congrArg (fun L : φ.model.E 0 →L[ℝ] E => L (tangentChartMap hφ α.1).2) (Polyfold.scDeriv_congr R.relOpen.isScDomain
    (IsScSmooth.comp (F := ScBanach.const V) (G := ScBanach.const E) R.relOpen.isScDomain (relOpen_univ' hS).isScDomain hGs hTR hmaps).isSc1 h3.symm hz1)

end Read

/-! ## 2. The shifts of the pieces do not change the values at the marked points -/

section Shift

open NodedSurface Building ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] {J : H.CompatibleJ} {δ : WeightSequence J}
  [CompactSpace Q] [HasProperEmbedding E Q]

/-- **The values at the marked points in a chart** are read through the bounded linear maps `p ↦ ũ(z)` at the marked points `z` and one
smooth map `π` to `Q`. -/
theorem ChartData.exists_mark_read (X : ChartData δ) : ∃ (r : ℕ) (z : Fin r → (NodedSurface.sigma X.Y).S) (O : Set (RN X.N)) (π : RN X.N → Q), (∀ j, z j ∈ X.B.mark) ∧ IsOpen O ∧ ContMDiffOn 𝓘(ℝ, RN X.N) 𝓘(ℝ, E) ∞ π O ∧
    (∀ j, ∀ p ∈ X.O, markCLM X (z j) p ∈ O) ∧ ∀ (p : X.Sp 0) (hp : p ∈ X.O), (glued p hp).markMultiset = Finset.univ.val.map fun j => π (markCLM X (z j) p) := by
  have hfin := X.hB.finite_mark
  obtain ⟨x₀, -, -⟩ := X.hB.nontrivial 0 (Nat.zero_le _)
  have : Nonempty Q := ⟨X.B.u x₀⟩
  obtain ⟨O, π, hO, h1, h2, h3⟩ := exists_open_retraction (IsProperEmbedding.of_compactSpace X.L.smooth X.L.embedding.injective X.L.immersion)
  let ν := hfin.toFinset.equivFin.symm
  let z : Fin hfin.toFinset.card → (NodedSurface.sigma X.Y).S := fun j => (ν j).1
  have hz : ∀ j, z j ∈ X.B.mark := fun j => hfin.mem_toFinset.1 (ν j).2
  refine ⟨_, z, O, π, hz, hO, h3, fun j p hp => by rw [← emb_glued_mark hp (hz j)]; exact h1 _, fun p hp => ?_⟩
  have hc := X.𝓕.𝔅.free_subset_core (gluePar p.1)
  have hi : InjOn (pr p) X.B.mark := (MultiDisks.injOn_core (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar p.1) (X.𝓕.agrees_parO p)).mono fun y hy => hc (Or.inl (Or.inr hy))
  rw [Building.markMultiset_eq (α := glued p hp) Finset.univ (fun j => pr p (z j)) (fun i _ j _ h => ν.injective (Subtype.ext (hi (hz i) (hz j) h))) ?_]
  · exact Multiset.map_congr rfl fun j _ => ((congrArg π (emb_glued_mark hp (hz j))).symm.trans (h2 _)).symm
  · refine Eq.trans ?_ (rfl : pr p '' X.B.mark = _)
    ext y
    constructor
    · rintro ⟨j, -, rfl⟩; exact ⟨z j, hz j, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨ν.symm ⟨y, hfin.mem_toFinset.2 hy⟩, Finset.mem_coe.2 (Finset.mem_univ _), congrArg (fun t => pr p t.1) (ν.apply_symm_apply ⟨y, hfin.mem_toFinset.2 hy⟩)⟩

variable {R : CRRep δ} {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup R x 𝒥}

/-- **Along a shift of the pieces the values `ũ(z)` at the marked points `z` do not change.** -/
theorem FaceSetup.markCLM_sh (F : FaceSetup R x 𝒥) (c : F.𝔓.LevelKer (D := F.D)) {z : (NodedSurface.sigma F.Y).S} (hz : z ∈ F.B.mark) : markCLM F.X z (F.X.ins 0 (F.sh 0 c)) = 0 := by
  classical
  have h1 : ∀ v : (ZSp δ F.hB F.N) 0, mapOf δ F.D.𝓕.𝔅 F.L F.hB v z = (endSystem δ F.hB).ev (ℝ × RN F.N) (by norm_num) 0 z (ZSp.rest v) := fun v => by
    have h0 : stdMap F.D.𝓕.𝔅 F.L (ZSp.par v) z = 0 := stdMap_of_notMem _ (mark_notMem_disc (X := F.X) hz)
    rw [mapOf_eq, h0, add_zero]
  have h2 : (mapOf δ F.D.𝓕.𝔅 F.L F.hB (F.D.v₀ + F.𝔓.shOp F.𝔮 0 (c : 𝒥 → ℝ)) z).2 = (mapOf δ F.D.𝓕.𝔅 F.L F.hB F.D.v₀ z).2 := by
    by_cases h : ∃ b, z ∈ range (F.𝔓.e b)
    · obtain ⟨b, y, rfl⟩ := h
      have hy : y ∉ (F.𝔓.C b).punct := fun hy => (Building.notMem_punct_of_mark (α := bld F.hB) hz) (((F.𝔮 b).hR.punct y).2 hy)
      rw [F.𝔓.mapOf_add_shOp F.𝔮 _ _ b hy, Prod.snd_add, add_zero]
    · rw [F.𝔓.mapOf_add_shOp_off F.𝔮 _ _ fun b hb => h ⟨b, hb⟩]
  rw [h1, h1] at h2
  have h3 : (endSystem δ F.hB).ev (ℝ × RN F.N) (by norm_num) 0 z (ZSp.rest (F.D.v₀ + F.𝔓.shOp F.𝔮 0 (c : 𝒥 → ℝ))) =
      (endSystem δ F.hB).ev (ℝ × RN F.N) (by norm_num) 0 z (ZSp.rest F.D.v₀) + (endSystem δ F.hB).ev (ℝ × RN F.N) (by norm_num) 0 z (ZSp.rest (F.𝔓.shOp F.𝔮 0 (c : 𝒥 → ℝ))) := map_add _ _ _
  rw [h3, Prod.snd_add, add_eq_left] at h2
  exact h2

/-- **The shifts are null vectors of the values at the marked points.** -/
theorem FaceSetup.isNullVec_sh (F : FaceSetup R x 𝒥) (c : F.𝔓.LevelKer (D := F.D)) {v : R.S.A.X.PObj.tangentFiber x} (hv : fiberCoord F.T.chart.isChart (F.T.chart_source.symm.subset F.t.mem) v = F.X.ins 0 (F.sh 0 c)) :
    IsNullVec R.S.A.X.PObj (QPoly E Q) (markValues R) x v := by
  obtain ⟨r, z, O, π, hz, hO, hπ, hO', hv'⟩ := F.X.exists_mark_read
  let N₀ : Numbering R.S.A.X.PObj (QPoly E Q) (markValues R) (R.S.A.X.PObj.levelVal 1 x) :=
    { U := F.T.V
      isOpen := F.T.iso.base.isOpen_source
      mem := F.t.mem
      n := r
      e := fun j => (fun p : F.X.Space => ULift.up (π (markCLM F.X (z j) p.down.1))) ∘ F.T.ψ
      smooth := fun j => MPolyfold.IsScSmoothOn.comp (isScSmoothMap_of_clm (I := 𝓘(ℝ, E)) (M := Q) Homeomorph.ulift.{1} F.X.isScRetract ⟨_, F.X.center_mem⟩ (markCLM F.X (z j)) hO hπ fun p hp => hO' j p hp)
        F.T.iso.base.isScSmoothOn (mapsTo_univ _ _)
      values := fun y hy => (markValues_eq R (buildingClass_bld F.T hy).symm).trans ((congrArg (Multiset.map ULift.up) (hv' _ (F.T.ψ y).down.2)).trans (Multiset.map_map _ _ _)) }
  refine IsNullVec.of_numbering N₀ N₀.mem fun j => ⟨(QPoly E Q).levelMk 1 _ ((N₀.smooth j).mapsTo_levelSet 1 ⟨N₀.mem, levelVal_mem x⟩), (levelVal_levelMk _ _ _).symm, ?_⟩
  refine tangentMapOnCLM_eq_zero_of_read F.T.chart.isChart (markCLM F.X (z j)) hO hπ (N₀.smooth j) F.T.chart_source.symm.subset (fun y _ => ⟨hO' j _ (F.T.ψ y).down.2, rfl⟩) N₀.mem _ ?_
  exact (congrArg (markCLM F.X (z j)) hv).trans (F.markCLM_sh c (hz j))

end Shift

/-! ## 3. A constant variation in the kernels, if there are more pieces than floors -/

section Constant

universe u

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach}

/-- **A constant variation gives a tangent vector in the kernels**: if a variation `v₀` of the whole is constant to first order on all parts, its tangent vector `v` lies in the kernels of all operators of the linearization, and it is reduced. -/
theorem _root_.Polyfold.SBLocalization.PartGerm.exists_kernel_vector (𝔤 : PartGerm A f x xb G) (hf : A.E.IsScFredholmSectionFunctor f) {Λ : A.W → ℚ≥0} {Λb : B → A.W → ℚ≥0} (hsupp : 𝔤.Supports Λ Λb) (d : LocalLinData A Λ x)
    (hΛb : ∀ b, Nonempty (LocalLinData A (Λb b) (xb b))) {v₀ : 𝔤.V 0} (h0 : v₀ ∈ 𝔤.constVar) :
    ∃ v : A.X.PObj.tangentFiber x, fiberCoord 𝔤.c.isChart 𝔤.mem v = scDeriv 𝔤.U 𝔤.g 0 v₀ ∧ (∀ L ∈ (linearization f Λ x).support, L v = 0) ∧ A.X.PObj.IsReducedTangent (v : A.X.PObj.TangentSpace) := by
  obtain ⟨h7, h8⟩ := 𝔤.mem_constVar.1 h0
  obtain ⟨v, hv⟩ := exists_fiberCoord_scDeriv 𝔤.isOpen 𝔤.zero_mem 𝔤.mem 𝔤.smooth_g 𝔤.maps_g 𝔤.g_zero v₀
  refine ⟨v, hv, fun L hL => ?_, ?_⟩
  · obtain ⟨Lb, -, h9⟩ := 𝔤.exists_operators hf hsupp d hΛb hL
    obtain ⟨β, hβ, hb, hY⟩ := h9 v₀
    obtain rfl : β = v := fiberCoord_injective _ (hβ.trans hv.symm)
    refine 𝔤.inj _ (fun b => ?_) fun z => (hY z).trans (h8 z)
    obtain ⟨γ, hγ, h10⟩ := hb b
    obtain rfl : γ = 0 := fiberCoord_injective _ ((hγ.trans (h7 b)).trans (map_zero _).symm)
    rw [h10, map_zero, map_zero]
  · obtain ⟨k, W, T, hT⟩ := 𝔤.c.φ.model.isPartialQuadrant
    have hv1 : A.X.PObj.tangentProj (v : A.X.PObj.TangentSpace) = x := v.2
    rw [IsReducedTangent, hv1]
    refine (isReducedVec_iff ⟨𝔤.c.φ, 𝔤.c.isChart, 𝔤.mem, k, W, T, hT⟩ (congrArg _ hv1)).2 ?_
    exact (congrArg (· ∈ minimalSubspaceWith T (𝔤.c.φ (A.X.PObj.levelVal 1 x))) hv).mpr (𝔤.reduced v₀ k W T hT)

end Constant

section Solutions

open NodedSurface ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] {J : H.CompatibleJ} {δ : WeightSequence J}
  [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {a : BClass H}

/-- A building with two floors and at most two pieces has a label `({b}, {c})`. -/
theorem Building.exists_faceLabel_eq {α : Building H 3 (δ.δ 0).δ} (ht : α.data.top = 1) (hc : Fintype.card α.floorPieces ≤ 2) : ∃ b c, α.faceLabel = ({b}, {c}) := by
  classical
  have h1 : ∀ i ≤ 1, 1 ≤ ((Finset.univ : Finset α.floorPieces).filter fun p => pieceFloor p = i).card := fun i hi => by
    obtain ⟨p, hp⟩ := α.exists_pieceFloor (hi.trans ht.ge)
    exact Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩⟩
  have h2 : Disjoint ((Finset.univ : Finset α.floorPieces).filter fun p => pieceFloor p = 0) ((Finset.univ : Finset α.floorPieces).filter fun p => pieceFloor p = 1) :=
    Finset.disjoint_filter.2 fun p _ h3 h4 => zero_ne_one (h3.symm.trans h4)
  have h3 := (Finset.card_union_of_disjoint h2).symm.trans_le (Finset.card_le_univ _)
  have h4 : ∀ i, Multiset.card (α.floorClasses i) = ((Finset.univ : Finset α.floorPieces).filter fun p => pieceFloor p = i).card := fun i => by
    rw [floorClasses_eq (Equiv.refl _) (fl := pieceFloor) (c := fun p => (α.piece p).cls) (fun _ => rfl) fun _ => rfl, Multiset.card_map]
    rfl
  have h5 := h1 0 zero_le_one
  have h6 := h1 1 le_rfl
  obtain ⟨b, hb⟩ := Multiset.card_eq_one.1 (show Multiset.card (α.floorClasses 0) = 1 by rw [h4]; omega)
  obtain ⟨c, hc⟩ := Multiset.card_eq_one.1 (show Multiset.card (α.floorClasses 1) = 1 by rw [h4]; omega)
  exact ⟨b, c, Prod.ext hb hc⟩

/-- The chart at `x` has as many floors as the building over `x`. -/
theorem FaceSetup.top_bld {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] (F : FaceSetup R x 𝒥) : (F.T.bld (R.S.A.X.PObj.levelVal 1 x)).data.top = F.B.top := by
  refine (glued_top (X := F.X) (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).2).trans ?_
  have h1 : (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1 = F.X.var 0 := (congrArg Subtype.val F.pt_center).trans F.X.var_zero.symm
  have h2 : ∀ m, (show F.X.Sp 0 from (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1).1.1 m = 0 := fun m => (congrArg (fun p : F.X.Sp 0 => p.1.1 m) h1).trans (F.X.var_r 0 m)
  refine (congrArg Finset.card (Finset.filter_true_of_mem fun m _ => h2 m)).trans ?_
  exact (Finset.card_univ).trans (Fintype.card_fin _)

section Generic

variable {𝒞 : ChartData δ → Prop} {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞} {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

/-- **The tangent vector of a shift** of the pieces lies in the kernels of all operators of the linearization, and it is reduced. -/
theorem FaceSetup.exists_kernel_sh {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : SFT.Fredholm.Ambient J Φ}
    {Λc : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)} (𝔓 : PieceVariations F.T F.xb F.Tb 𝒜 (F.germ G Λc)) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F)
    (hΛ : F.VanishCond Λc) {Λ₀ Θ : a.S.A.W → ℚ≥0} (hprod : IsProductNear F.T Λ₀ Θ) (d : LocalLinData a.S.A Λ₀ x) (hpos : 0 < Λ₀ (a.F (a.S.A.X.PObj.levelVal 1 x))) (hΘ : ∀ b, Nonempty (LocalLinData a.S.A Θ (F.xb b))) (c : F.𝔓.LevelKer (D := F.D)) :
    ∃ v : a.S.A.X.PObj.tangentFiber x, fiberCoord F.T.chart.isChart (F.T.chart_source.symm.subset F.t.mem) v = F.X.ins 0 (F.sh 0 c) ∧ (∀ L ∈ (linearization a.F Λ₀ x).support, L v = 0) ∧ a.S.A.X.PObj.IsReducedTangent (v : a.S.A.X.PObj.TangentSpace) := by
  have hF1 : IsSection a.S.A.P a.F := hF.1.1.1
  have hw : scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 (F.sh 0 c) = F.X.ins 0 (F.sh 0 c) := F.𝔓.scDeriv_var_kerSh F.𝔮 F.S F.smooth_center G.isOpen G.zero_mem G.var c
  have hmem := FaceSetup.sh_mem G 𝔓 ha hF1 hΛ (FaceSetup.holAt_center G (PieceVariations.vanishes_of_pos ha hF1 hprod hpos)) c
  obtain ⟨v, hv, h1⟩ := (𝔓.toPartGerm ha hF1).exists_kernel_vector hF (𝔓.supports ha hF1 hprod) d hΘ hmem
  exact ⟨v, hv.trans hw, h1⟩

end Generic

/-- **A shift which is not zero**, for a system of charts at `x` with more pieces than floors. -/
theorem FaceSetup.exists_ne_zero {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] (F : FaceSetup R x 𝒥) (hc : F.B.top + 1 < Fintype.card 𝒥) : ∃ c : F.𝔓.LevelKer (D := F.D), F.X.ins 0 (F.sh 0 c) ≠ 0 := by
  have hrank : 0 < Module.finrank ℝ (F.𝔓.LevelKer (D := F.D)) := by
    have h5 := F.𝔓.finrank_levelKer (D := F.D)
    omega
  obtain ⟨c, hc0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hrank
  refine ⟨c, fun h9 => hc0 ?_⟩
  refine F.𝔓.ins_kerSh_injective F.𝔮 F.S (fun b => ?_) (h9.trans ?_)
  · obtain ⟨y, hy⟩ := (F.𝔮 b).D'.A.nonempty 0
    exact ⟨y, (F.𝔮 b).D'.A.off 0 y hy⟩
  · change 0 = F.X.ins 0 (F.sh 0 (0 : F.𝔓.LevelKer (D := F.D)))
    rw [show F.sh 0 (0 : F.𝔓.LevelKer (D := F.D)) = 0 from map_zero (F.sh 0), map_zero]

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F)

include h hR hF in
/-- **The constant variation.** At a solution with more pieces than floors there is a tangent vector `v ≠ 0` of the space of buildings, which shifts the pieces by constants with mean value zero on each floor. It lies in the kernels of all operators of the
linearization, it is tangent to the stratum of the solution, and the values at the marked points do not change along it. -/
theorem exists_nullVec {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (hc : α.data.top + 1 < Fintype.card α.floorPieces) :
    ∃ v : R.S.A.X.PObj.tangentFiber x, v ≠ 0 ∧ IsNullVec R.S.A.X.PObj (QPoly E Q) (markValues R) x v ∧ (∀ L ∈ (linearization R.F (pullΛ R Λ) x).support, L v = 0) ∧ R.S.A.X.PObj.IsReducedTangent (v : R.S.A.X.PObj.TangentSpace) := by
  classical
  by_contra hcon
  obtain ⟨x', hx', hs, hpos, ⟨d⟩, -⟩ := h.exists_level hR hF hα hx
  obtain rfl := R.S.A.X.PObj.levelVal_injective 1 hx'
  obtain ⟨𝒥, h𝒥, F, hP⟩ := exists_faceSetup hs
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (Filler.isProperEmbedding_emC (E := E) F.X.L)
  have := Fintype.ofFinite 𝒥
  have hF1 : IsSection R.S.A.P R.F := hF.1.1.1
  obtain ⟨Λc, h1, h2, h3, h4⟩ := ChartData.exists_cylMaps 𝒜 F.S F.K F.smooth_center (F.T.pt (R.S.A.X.PObj.levelVal 1 x')) F.pt_center
  obtain ⟨U, G, -⟩ := F.exists_germDom (W := univ) univ_mem
  obtain ⟨f⟩ := buildingClass_eq.1 (hx.symm.trans (buildingClass_bld F.T F.T.mem).symm)
  have hcyl : F.CylHol := ((h.solution_iff α).1 hα).1.iso f
  have 𝔓 := FaceSetup.pieceVariations_germ G hP hR hF1 h1 h2 (h3 hcyl) (h4 (F.ontoCyl (ontoCylStatement (𝒜 := 𝒜)) hcyl))
  have hface := FaceSetup.isFaceGerm G Λc hP
  obtain ⟨e, he⟩ := exists_equiv_pieces hface 𝔓.mem_Vb hx
  have hsol : ∀ b, IsSolutionFor 𝒰 Λ (α.piece (e b)) := fun b => h.isSol_piece hα (e b)
  choose y hy hys hyp hyd hyr using fun b => h.exists_level hR hF (hsol b) (he b)
  obtain rfl : y = F.xb := funext fun b => R.S.A.X.PObj.levelVal_injective 1 (hy b)
  have hprod := h.isProductNear hface 𝔓.mem_Vb (hx ▸ hα.1) fun b => (he b) ▸ (hsol b).1
  have htop : F.B.top = α.data.top := F.top_bld.symm.trans f.top
  obtain ⟨c, hc0⟩ := F.exists_ne_zero (by rw [htop, Fintype.card_congr e]; exact hc)
  obtain ⟨v, hv, h5⟩ := FaceSetup.exists_kernel_sh G 𝔓 hR hF h1 hprod d hpos hyd c
  exact hcon ⟨v, fun h0 => hc0 (hv.symm.trans (by rw [h0]; exact map_zero _)), F.isNullVec_sh c hv, h5⟩

end ConsistentPerturbation

end Solutions

/-! ## 4. The boundary measure of a form which vanishes on the boundary sheets -/

section Measure

open MeasureTheory

universe u

/-- `∫_B η|(N, g) = 0` if `η` vanishes on the tangent vectors of `N` at the points of `B ∩ N`. -/
theorem _root_.Polyfold.EpGroupoid.FormEval.msInteg_eq_zero_of_tangent {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
    {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] {m : ℕ} (F : X.FormEval m Ω) (η : Ω) (N : Set Obj) (g : Obj → X.PObj.OrTangent) {B : Set Obj}
    (h : ∀ y ∈ B ∩ N, ∀ α : Fin m → X.PObj.TangentSpace, (∀ i, α i ∈ X.PObj.submanifoldTangent N y) → F.ev η α = 0) : F.msInteg η N g B = 0 := by
  unfold FormEval.msInteg
  split_ifs with hN
  · unfold FormEval.ChartCover.gInteg
    refine (tsum_congr fun k => ?_).trans tsum_zero
    refine F.integ_eq_zero_of_ev_eq_zero η _ _ fun y hy α hα => ?_
    exact h y ⟨hy.1.1, hy.2.1⟩ α fun i => (submanifoldTangent_inter_isOpen (hN.1.1.2.choose.isOpen k) hy.2.2).subset (hα i)
  · rfl

variable (A : EP.{u}) {m : ℕ} {V : Set A.Obj} {Θ : A.Obj → ℚ} {T : A.Obj → A.X.PObj.OrTangent →₀ ℚ} (h : A.X.TameOrientedOver (m + 1) V Θ T) (hm : 0 < m) (hc : IsCompact (A.X.π '' (V ∩ supp Θ)))

/-- **A measurable set at whose points the form vanishes on the boundary sheets has measure zero.** -/
theorem _root_.Polyfold.EpGroupoid.TameOrientedOver.boundaryMeasure_eq_zero_of_tangent (η : A.epFormsInfty m) {D : Set (A.bdOver V Θ)} (hD : MeasurableSet[A.bdSigma m V Θ] D)
    (h0 : ∀ (x : A.Obj) (C : A.X.OrientedTameStructure (m + 1) (V.indicator Θ) x), C.Represents (extT V Θ T) → ∀ i, ∀ y ∈ C.boundarySheet i, A.X.π y ∈ Subtype.val '' D →
      ∀ α : Fin m → A.X.PObj.TangentSpace, (∀ j, α j ∈ A.X.PObj.submanifoldTangent (C.boundarySheet i) y) → (A.epFormsInftyEval m).ev η α = 0) :
    h.boundaryMeasure A hm hc η D = 0 := by
  let _ : MeasurableSpace (A.bdOver V Θ) := A.bdSigma m V Θ
  have : CompactSpace (A.bdOver V Θ) := isCompact_iff_compactSpace.1 (isCompact_orbitSupp_boundaryTheta (h.isBranched hc) (hasIndependentTangentSums _) (h.isCompactBranched hc))
  let J := {j : Σ x, A.X.OrientedTameStructure (m + 1) (V.indicator Θ) x // j.1 ∈ supp (A.X.boundaryTheta (V.indicator Θ)) ∧ j.2.Represents (extT V Θ T)}
  let O : J → Set (A.bdOver V Θ) := fun j => Subtype.val ⁻¹' (A.X.π '' j.1.2.U)
  have hO : ∀ j, IsOpen (O j) := fun j => (A.X.proposition_7_1_8 _ j.1.2.isOpen_U).preimage continuous_subtype_val
  have hcov : ⋃ j, O j = univ := eq_univ_of_forall fun q => by
    obtain ⟨y, hy, hyq⟩ := q.2
    obtain ⟨C, hC⟩ := h.exists_represents y (supp_boundaryTheta_subset _ hy).2
    exact mem_iUnion.2 ⟨⟨⟨y, C⟩, hy, hC⟩, y, C.mem_U, hyq⟩
  have h1 : (h.boundaryMeasure A hm hc η).restrict D = 0 := signedMeasure_eq_zero_of_openCover (borel_le_lebesgueSigmaBoundaryH (m + 1) _) O hO hcov _ fun j K hK hKO => by
    rw [VectorMeasure.restrict_apply _ hD hK, h.boundaryMeasure_eq_sum A hm hc η j.2.1 j.1.2 j.2.2 (hK.inter hD) (by rintro _ ⟨q, hq, rfl⟩; exact hKO hq.1), Finset.sum_eq_zero fun i _ => ?_, mul_zero]
    rw [FormEval.msInteg_eq_zero_of_tangent _ η _ _ fun y hy α hα => ?_, mul_zero]
    exact h0 j.1.1 j.1.2 j.2.2 i y hy.2 (image_mono inter_subset_right hy.1.1) α hα
  simpa using congrArg (fun ν : SignedMeasure (A.bdOver V Θ) => ν univ) h1

variable {A} in
/-- The branches at a point of a sheet: the point lies in `V ∩ supp Θ`, and the oriented tangent space of the sheet is one of the terms of `T`. -/
theorem mem_support_of_mem_sheet {k : ℕ} {x : A.Obj} {C : A.X.OrientedTameStructure k (V.indicator Θ) x} (hC : C.Represents (extT V Θ T)) {i : C.ι} {y : A.Obj} (hyM : y ∈ C.M i) : y ∈ V ∩ supp Θ ∧ (C.orient i).tangent y ∈ (T y).support := by
  classical
  have hyU := C.subset_U i hyM
  have hys := (C.isSmoothSubmanifold i).subset_smoothSet hyM
  have hyS : y ∈ V ∩ supp Θ := by
    rw [← supp_indicator]
    exact (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure hyU).2 ⟨i, hyM⟩
  have hT : T y = ∑ j with y ∈ C.M j, Finsupp.single ((C.orient j).tangent y) (C.σ j) := by
    refine Eq.trans ?_ (hC y hyU hys)
    rw [extT, indicator_of_mem hyS]
  refine ⟨hyS, ?_⟩
  rw [Finsupp.mem_support_iff, hT, Finsupp.finsetSum_apply]
  refine (Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hyM⟩, ?_⟩).ne'
  · rw [Finsupp.single_apply]
    split_ifs
    exacts [(C.σ_pos j).le, le_rfl]
  · rw [Finsupp.single_eq_same]
    exact C.σ_pos i

/-- An oriented tangent set of dimension `k` over `y` lies in a subspace of `T_x` of dimension at most `k`, with no other elements. -/
theorem exists_submodule_of_isOrientedAt {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {k : ℕ} {L : Set P.TangentSpace} {O : Set (Fin k → P.TangentSpace)} {x : P.Level 1} (hO : P.IsOrientedAt (P.levelVal 1 x) ⟨k, L, O⟩) :
    ∃ N : Submodule ℝ (P.tangentFiber x), FiniteDimensional ℝ N ∧ Module.finrank ℝ N ≤ k ∧ ∀ α : P.tangentFiber x, (α : P.TangentSpace) ∈ L → α ∈ N := by
  obtain ⟨c⟩ := P.nonempty_presentedChart (P.levelVal 1 x)
  obtain ⟨N, hN, -, hfin, hrank, -⟩ := hO.chartData c
  let j : P.tangentFiber x →ₗ[ℝ] c.φ.model.E 0 := fiberCoord c.isChart c.mem_source
  have hj : Injective j := fun a b hab => (tangentFiberEquiv c.isChart c.mem_source).injective (Subtype.ext hab)
  let j' : N.comap j →ₗ[ℝ] N := j.restrict fun a ha => ha
  have hj' : Injective j' := fun a b hab => Subtype.ext (hj (show j a.1 = j b.1 from congrArg (fun z : N => (z : c.φ.model.E 0)) hab))
  refine ⟨N.comap j, FiniteDimensional.of_injective j' hj', (LinearMap.finrank_le_finrank_of_injective hj').trans hrank.le, fun α hα => ?_⟩
  exact hN.symm.subset ⟨α, hα, rfl⟩

/-- The terms of the canonical orientation have as carriers the kernels of the operators of the linearization. -/
theorem exists_ker_eq_of_mem_support {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {Λ : A.W → ℚ≥0} (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hF.2 y hy)
    {x₀ : A.Obj} (K : KernelBranching A f Λ x₀) (hyU : A.X.PObj.levelVal 1 x ∈ K.U) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hgp : IsInGeneralPositionAt f Λ (A.X.PObj.levelVal 1 x)) {g : A.X.PObj.OrTangent}
    (hg : g ∈ (canonicalOrientation Λ hF.2 hsec o (A.X.PObj.levelVal 1 x)).support) : ∃ L ∈ (linearization f Λ x).support, g.carrier = Subtype.val '' (LinearMap.ker L : Set (A.X.PObj.tangentFiber x)) := by
  obtain ⟨L, hL, rfl⟩ := exists_linOr_of_mem_support hF hsec o K hyU hys hg
  obtain ⟨p, S, hS, hLS⟩ := exists_reads_of_mem_support hF hsec K hyU hys hL
  obtain ⟨h1, h2⟩ := hgp
  rw [show A.X.PObj.levelMk 1 (A.X.PObj.levelVal 1 x) h1 = x from A.X.PObj.levelVal_injective 1 (A.X.PObj.levelVal_levelMk 1 _ h1)] at h2
  refine ⟨L, hL, linOr_carrier hF.2 hys (o _ hys) hS hLS ?_⟩
  obtain ⟨c⟩ := A.X.PObj.nonempty_presentedChart (A.X.PObj.levelVal 1 x)
  exact fun w => let ⟨b, hb⟩ := h2 L hL c.φ c.isChart c.mem_source c.n c.W c.T c.hT w; ⟨b.1, hb⟩

variable {A} in
/-- The class of an sc-differential form vanishes on the tangent vectors of a submanifold at `y`, if the form does. -/
theorem ev_epFormsInftyOf_eq_zero {k : ℕ} (hk : 0 < k) (η : A.epForms k 0) {N : Set A.Obj} (hN : A.X.PObj.IsSmoothSubmanifold N) {y : A.Obj} (hy : y ∈ N) {β : Fin k → A.X.PObj.TangentSpace} (hβ : ∀ j, β j ∈ A.X.PObj.submanifoldTangent N y)
    (h0 : ∀ (x : A.X.PObj.Level 1), A.X.PObj.levelVal 1 x = y → ∀ b : Fin k → A.X.PObj.tangentFiber x, (∀ j, (b j : A.X.PObj.TangentSpace) ∈ A.X.PObj.submanifoldTangent N y) → η.1 x b = 0) :
    (A.epFormsInftyEval k).ev (A.epFormsInftyOf k 0 η) β = 0 := by
  obtain ⟨x, b, hx, hb⟩ := exists_fiber_lift (fun j => (hβ j).1) hk
  obtain rfl : (fun j => (b j : A.X.PObj.TangentSpace)) = β := funext hb
  exact (EP.epFormsInftyEval_of_zero A k η hN hy hβ).trans ((epFormEval_ev_eq (X := A.X) hk η b).trans (h0 x hx b hβ))

/-- **The boundary measure of the class of a form** is zero on a measurable set, if the form vanishes on the tangent spaces of the boundary sheets at the points of this set. -/
theorem _root_.Polyfold.EpGroupoid.TameOrientedOver.boundaryMeasure_eq_zero_of_form (η : A.epForms m 0) {D : Set (A.bdOver V Θ)} (hD : MeasurableSet[A.bdSigma m V Θ] D)
    (h0 : ∀ (x₀ : A.Obj) (C : A.X.OrientedTameStructure (m + 1) (V.indicator Θ) x₀), C.Represents (extT V Θ T) → ∀ i, ∀ x : A.X.PObj.Level 1, A.X.PObj.levelVal 1 x ∈ C.boundarySheet i → A.X.π (A.X.PObj.levelVal 1 x) ∈ Subtype.val '' D →
      ∀ b : Fin m → A.X.PObj.tangentFiber x, (∀ j, (b j : A.X.PObj.TangentSpace) ∈ A.X.PObj.submanifoldTangent (C.boundarySheet i) (A.X.PObj.levelVal 1 x)) → η.1 x b = 0) :
    h.boundaryMeasure A hm hc (A.epFormsInftyOf m 0 η) D = 0 :=
  h.boundaryMeasure_eq_zero_of_tangent A hm hc _ hD fun x₀ C hC i y hy hyD _ hβ => ev_epFormsInftyOf_eq_zero hm η (C.isSubmanifoldOfDim_boundarySheet i).1 hy hβ fun x hx b hb => by
    subst hx
    exact h0 x₀ C hC i x hy hyD b hb

end Measure

/-! ## 5. The faces with three or more pieces -/

section Faces

open NodedSurface ChartData Building MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] {J : H.CompatibleJ} {δ : WeightSequence J}
  [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {a : BClass H}

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ) {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough}
  {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F hF.2 y hy} {V : Set R.S.A.Obj}
  {ι : Type*} {d : ι → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (w : List ι)

include h hft in
/-- The tangent space of a branch of the solutions is the kernel of an operator of the linearization. -/
theorem exists_ker_eq (hV : V ⊆ classPart R 𝒰 a) {x : R.S.A.X.PObj.Level 1} (hyV : R.S.A.X.PObj.levelVal 1 x ∈ V) (h0 : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet)
    {g : R.S.A.X.PObj.OrTangent} (hg : g ∈ (canonicalOrientation (pullΛ R Λ) hF.2 hsec o (R.S.A.X.PObj.levelVal 1 x)).support) :
    ∃ L ∈ (linearization R.F (pullΛ R Λ) x).support, g.carrier = Subtype.val '' (LinearMap.ker L : Set (R.S.A.X.PObj.tangentFiber x)) := by
  obtain ⟨K⟩ := h.nonempty_kernelBranching hF hft (hV hyV) h0
  exact exists_ker_eq_of_mem_support hF hsec o K K.mem_U hys (h.generalPos_classPart (hV hyV) h0) hg

include h hft in
/-- **`Ω_w` vanishes on the branches of a face with three or more pieces, in the top degree.** Let `y` be a point of the boundary of a sheet of the solutions, of dimension `deg w`, over a building with two floors whose label is not of the form `({b}, {c})`. Then `Ω_w = 0` on the tangent
space of this boundary sheet at `y`. -/
theorem evalForm_eq_zero_of_face (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hV : V ⊆ classPart R 𝒰 a) {x₀ : R.S.A.Obj} {C : R.S.A.X.OrientedTameStructure (wordDeg d w + 1) (V.indicator (modelTheta R Λ)) x₀}
    (hC : C.Represents (extT V (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) hF.2 hsec o))) {i : C.ι} {x : R.S.A.X.PObj.Level 1} (hy : R.S.A.X.PObj.levelVal 1 x ∈ C.boundarySheet i) {α : Building H 3 (δ.δ 0).δ}
    (hα : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (ht : α.data.top = 1) (hl : ¬ ∃ b c, α.faceLabel = ({b}, {c})) (β : Fin (wordDeg d w) → R.S.A.X.PObj.tangentFiber x)
    (hβ : ∀ j, (β j : R.S.A.X.PObj.TangentSpace) ∈ R.S.A.X.PObj.submanifoldTangent (C.boundarySheet i) (R.S.A.X.PObj.levelVal 1 x)) : evalForm R Θ w x β = 0 := by
  have hyM := C.boundarySheet_subset i hy
  have hys := (C.isSmoothSubmanifold i).subset_smoothSet hyM
  obtain ⟨⟨hyV, hpos⟩, hg⟩ := mem_support_of_mem_sheet (A := R.S.A.baseEP) hC hyM
  have h0 : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) := by
    have h1 : (0 : ℚ) < modelTheta R Λ (R.S.A.X.PObj.levelVal 1 x) := hpos
    exact_mod_cast h1
  have hsol : IsSolutionFor 𝒰 Λ α := ⟨hα ▸ (hV hyV).1, by rw [← pullΛ_section hR hF.1.1.1 Λ hα]; exact h0⟩
  have hc : α.data.top + 1 < Fintype.card α.floorPieces := by
    by_contra h2
    exact hl (Building.exists_faceLabel_eq ht (by omega))
  obtain ⟨v, hv0, hvn, hvL, hvr⟩ := h.exists_nullVec hR hF hsol hα hc
  obtain ⟨L, hL, hker⟩ := h.exists_ker_eq (hF := hF) (hft := hft) hV hyV h0 hys hg
  have hvT : (v : R.S.A.X.PObj.TangentSpace) ∈ R.S.A.X.PObj.submanifoldTangent (C.boundarySheet i) (R.S.A.X.PObj.levelVal 1 x) := by
    refine (submanifoldTangent_boundaryStratum (C.isSubmanifoldOfDim i) (C.hasTameInducedStructure i) hy).symm.subset ⟨hker.symm.subset ⟨v, hvL L hL, rfl⟩, hvr⟩
  obtain ⟨N, hN, hrank, hmem⟩ := exists_submodule_of_isOrientedAt ((C.boundaryOrient i).isOrientedAt_tangent hy)
  exact wordForm_eq_zero_of_isNullVec (isFiniteValued_markValues R) _ w N hrank (hmem v hvT) hv0 hvn β fun j => hmem _ (hβ j)

/-- The buildings over the points of a face. -/
theorem exists_building_of_mem_face {l : Multiset (BClass H) × Multiset (BClass H)} {y : R.S.A.Obj} (hy : R.S.A.X.π y ∈ Subtype.val '' R.S.A.baseEP.face V (modelTheta R Λ) (objLabel R) l) : ∃ α : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ α ∧ α.data.top = 1 ∧ α.faceLabel = l := by
  obtain ⟨α, hα⟩ := exists_g_eq R y
  obtain ⟨q, hq, hqy⟩ := hy
  exact ⟨α, hα, (mem_face_iff hqy.symm hα).1 hq⟩

variable (hm : 0 < wordDeg d w) (hV : V ⊆ indexClassPart R 𝒰 a (wordDeg d w + 1 : ℕ)) (ho : IsOrientationOver (isTame_rep R) hF hft hsec V o) (hcpt : IsCompact (R.S.A.X.π '' (V ∩ EpGroupoid.supp (modelTheta R Λ))))

/-- **The boundary measure of `Ω_w` is zero on the faces with three or more pieces.** In Stokes' theorem `stokes_faces` for `Ω_w` on the solutions of dimension `deg w + 1` only the faces `({b}, {c})` contribute: the ones with one piece on each floor which is not a trivial cylinder. -/
theorem boundaryMeasure_evalClass_face_eq_zero (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {l : Multiset (BClass H) × Multiset (BClass H)} (hl : ¬ ∃ b c, l = ({b}, {c})) :
    h.boundaryMeasure hm hV ho hcpt (evalClass R Θ hΘ w) (R.S.A.baseEP.face V (modelTheta R Λ) (objLabel R) l) = 0 := by
  have h1 := h.tameOrientedOver_of_orientation hV ho
  refine h1.boundaryMeasure_eq_zero_of_form R.S.A.baseEP hm hcpt ⟨evalForm R Θ w, evalForm_mem_epForms R Θ hΘ w⟩ ((isFaceLabel_objLabel h1).measurableSet_face h1 hcpt l) fun x₀ C hC i x hx hxD b hb => ?_
  obtain ⟨α, hα, ht, rfl⟩ := exists_building_of_mem_face hxD
  exact h.evalForm_eq_zero_of_face (hF := hF) (hft := hft) (hsec := hsec) (o := o) Θ w hR (hV.trans (indexClassPart_subset _)) hC hx hα ht hl b hb

end ConsistentPerturbation

end Faces

end SFT
