import SFT.Invariance.UnionSetup
import SFT.Invariance.MarkedGermValue
import SFT.Invariance.RegularValue
import SFT.Invariance.FrameSign
import SFT.Invariance.SphereParts

/-!
# The value of the marked sphere at a union of two parts with a common part

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 13 and §18.3–18.4.

`α = W₁ ∪ W₂` is a building in two parts, with the germ of variations of `SFT/Invariance/UnionSetup.lean`.

* `ChartTriv.ncard_mark_bld`: the number of marked points is constant in a chart.
* **`IsCommonGerm.markVal_eq`**: if the marked points of `α` lie in `W₁ ∩ W₂`, then along the germ the mean value at the marked points is the mean value at each of the three parts.
* **`dMark_germ`**: so the derivatives of the value agree, for the vectors at `x` and at `x_b` which belong to the same variation.
* `dMark_eq_zero`: at an object over a building without marked points the derivative of the value is `0`.
* **`mark_subset_common`**: if `α` has a marked sphere and the derivative of the value maps the kernel at `W₁ ∩ W₂` onto `ℝ^m`, `m > 0`, then the marked points lie in `W₁ ∩ W₂`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

/-! ## 1. A locally constant map -/

universe u

/-- **The tangent map of a map which is constant near `y`** is `0` on the vectors at `y`. -/
theorem imageVec_eq_zero_of_eventually {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {f : X → ULift.{u} W}
    (hf : P.IsScSmoothMap (manifoldMPolyfold 𝓘(ℝ, W) W Homeomorph.ulift.{u}) f) {y : X} {q : ULift.{u} W} (h : ∀ᶠ z in 𝓝 y, f z = q) {φ : MChart X} (hφ : P.IsChart φ) (hy : y ∈ φ.source) {α : P.TangentSpace} (hα : P.levelVal 1 (P.tangentProj α) = y) :
    imageVec Homeomorph.ulift.{u} hf α = 0 := by
  obtain ⟨R, hR⟩ := φ.model.isScRetract
  have hs := (isScSmooth_value hf hφ hR).isSc1
  have hyO : φ y ∈ φ.model.O := φ.image_source ▸ mem_image_of_mem φ hy
  have hyR : R (φ y) = φ y := R.apply_eq_self_of_mem_retract (hR ▸ hyO)
  have hyU : φ y ∈ R.U := R.retract_subset (hR ▸ hyO)
  have hc : ContinuousOn (fun e => φ.symm (R e)) R.U := φ.continuousOn_invFun.comp R.isScSmooth.isSc1.isSc0.continuousOn_base fun e he => hR ▸ R.mapsTo_retract he
  have h1 : ∀ᶠ e in 𝓝[R.U] (φ y), f (φ.symm (R e)) = q := by
    have h2 : Tendsto (fun e => φ.symm (R e)) (𝓝[R.U] (φ y)) (𝓝 y) := by
      have h3 := (hc _ hyU).tendsto
      rwa [hyR, φ.symm_apply_apply hy] at h3
    exact h2.eventually h
  obtain ⟨O, hO, hyO', hOs⟩ := mem_nhdsWithin.1 h1
  have hrel := R.relOpen.inter_isOpen hO
  have e0 : φ.model.E.toBase 1 (levelLift φ 1 y) = φ y := P.toBase_levelLift hφ hy (hα ▸ levelVal_mem _)
  have hz : levelLift φ 1 y ∈ φ.model.E.lvlSet (R.U ∩ O) 1 := by rw [ScBanach.mem_lvlSet, e0]; exact ⟨hyU, hyO'⟩
  have h2 : IsSc1 (F := ScBanach.const W) R.U fun _ : φ.model.E 0 => q.down := (isScSmooth_const_of_mem_smooth R.relOpen.isScDomain ((ScBanach.const W).mem_smooth_iff.2 fun _ => ⟨q.down, ScBanach.const_toBase W _ _⟩)).isSc1
  rw [imageVec_eq_retraction hf hφ hR hy hα, scDeriv_eq_of_eqOn_relOpen hrel hs h2 inter_subset_left inter_subset_left (fun e he => congrArg ULift.down (hOs ⟨he.2, he.1⟩)) hz,
    scDeriv_eq_zero_of_eqOn_const h2 R.relOpen.isScDomain (fun _ _ => rfl) (φ.model.E.lvlSet_mono inter_subset_left 1 hz)]
  rfl

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## 2. The number of marked points -/

/-- **A part with as many marked points of the sphere as the building has the same mean value.** -/
theorem BuildingData.Agree.markMean_eq_of_ncard {α β : Building H 3 (δ.δ 0).δ} {ι : β.dom.S → α.dom.S} {s : ℕ} (h : BuildingData.Agree ι β.data α.data s) (hc : β.data.sphereMark.ncard = α.data.sphereMark.ncard) (Φ : Q → V) :
    β.markMean Φ = α.markMean Φ := by
  have hi : Injective ι := h.emb.injective
  have h1 : ι '' β.data.sphereMark = α.data.sphereMark := eq_of_subset_of_ncard_le (image_subset_iff.2 fun y hy => (h.sphereMark y).2 hy) (by rw [ncard_image_of_injective _ hi, hc]) (α.isBuilding.finite_mark.subset BuildingData.sphereMark_subset)
  unfold Building.markMean
  rw [← h1, finsum_mem_image hi.injOn]
  exact congrArg _ (finsum_mem_congr rfl fun y _ => congrArg Φ (h.u y))

/-- The number of marked points of the spheres in a chart. -/
theorem ChartData.ncard_mark_glued {X : ChartData δ} {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (glued p hp).data.u) : (glued p hp).data.sphereMark.ncard = X.B.sphereMark.ncard := by
  have hc := X.𝓕.𝔅.free_subset_core (gluePar p.1)
  rw [sphereMark_glued hp ha]
  exact InjOn.ncard_image ((MultiDisks.injOn_core (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar p.1) (X.𝓕.agrees_parO p)).mono fun y hy => hc (Or.inl (Or.inr hy.1)))

theorem Building.Iso.ncard_mark {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) : β.data.sphereMark.ncard = α.data.sphereMark.ncard := by
  rw [← f.sphereMark]; exact ncard_image_of_injective _ f.φ.φ.injective

/-- The marked points of the sphere in a part. -/
theorem Building.ncard_mark_part {α : Building H 3 (δ.δ 0).δ} {W : Set α.dom.S} (hp : α.data.IsPart W 0 0) : (Building.part hp).data.sphereMark.ncard = (α.data.sphereMark ∩ W).ncard := by
  have h1 : partIncl hp '' (Building.part hp).data.sphereMark = α.data.sphereMark ∩ W := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨((agree_part hp).sphereMark y).2 hy, (α.dom.range_incl hp.clopen).subset ⟨y, rfl⟩⟩
    · rintro ⟨hz, hzW⟩
      obtain ⟨y, rfl⟩ := (α.dom.range_incl hp.clopen).superset hzW
      exact ⟨y, ((agree_part hp).sphereMark y).1 hz, rfl⟩
  rw [← h1, ncard_image_of_injective _ (agree_part hp).emb.injective]

variable [HasProperEmbedding E Q] {R : CRRep δ}

/-- **The number of marked points of the spheres is locally constant.** -/
theorem eventually_ncard_sphereMark (x : R.S.A.Obj) : ∀ᶠ y in 𝓝 x, ∀ α β : Building H 3 (δ.δ 0).δ, buildingClass δ α = R.g y → buildingClass δ β = R.g x → α.data.sphereMark.ncard = β.data.sphereMark.ncard := by
  obtain ⟨T, -, -, V, hV, hVo, hxV, hA⟩ := exists_triv_sameAreas R x
  have key : ∀ y ∈ V, ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = R.g y → α.data.sphereMark.ncard = T.i.X.B.sphereMark.ncard := fun y hy α hα => by
    obtain ⟨f⟩ := buildingClass_eq.1 (hα.trans (buildingClass_bld T (hV hy)).symm)
    exact f.ncard_mark.symm.trans (ChartData.ncard_mark_glued (T.pt y).2 (hA y hy))
  filter_upwards [hVo.mem_nhds hxV] with y hy α β hα hβ
  exact (key y hy α hα).trans (key x hxV β hβ).symm

theorem ChartTriv.eventually_ncard_mark {x : R.S.A.Obj} (T : ChartTriv R x) : ∀ᶠ y in 𝓝 x, (T.bld y).data.sphereMark.ncard = (T.bld x).data.sphereMark.ncard := by
  filter_upwards [eventually_ncard_sphereMark x, T.iso.base.isOpen_source.mem_nhds T.mem] with y h hy
  exact h _ _ (buildingClass_bld T hy) (buildingClass_bld T T.mem)

/-! ## 3. Along the germ -/

/-- The mean value at a part with all marked points of the sphere: `T`, `T'` are charts at an object over `α` and at an object over its part `W`, and the building over `y'` is a part of the building over `y`. -/
theorem markVal_eq_of_restricts {α : Building H 3 (δ.δ 0).δ} {W : Set α.dom.S} (hp : α.data.IsPart W 0 0) (hm : α.data.sphereMark ⊆ W) {x x' : R.S.A.Obj} {T : ChartTriv R x} {T' : ChartTriv R x'} (i : Nonempty (Building.Iso α (T.bld x)))
    (i' : Nonempty (Building.Iso (Building.part hp) (T'.bld x'))) {y y' : R.S.A.Obj} (hy : y ∈ T.V) (hy' : y' ∈ T'.V) (hn : (T.bld y).data.sphereMark.ncard = (T.bld x).data.sphereMark.ncard) (hn' : (T'.bld y').data.sphereMark.ncard = (T'.bld x').data.sphereMark.ncard) {V₀ : Set (T.bld y).dom.S} {Rel : R.S.A.W → R.S.A.W → Prop} (h : RestrictsToPart T T' y y' V₀ Rel) (Φ : Q → V) : markVal R Φ y = markVal R Φ y' := by
  obtain ⟨i⟩ := i
  obtain ⟨i'⟩ := i'
  obtain ⟨hq, f, -⟩ := h
  have h1 : (Building.part hq).data.sphereMark.ncard = (T.bld y).data.sphereMark.ncard := by
    rw [← f.ncard_mark, hn', i'.ncard_mark, Building.ncard_mark_part hp, inter_eq_left.2 hm, ← i.ncard_mark, hn]
  refine congrArg ULift.up ?_
  rw [← buildingClass_bld T hy, ← buildingClass_bld T' hy', markMeanC_buildingClass, markMeanC_buildingClass, f.markMean_eq Φ]
  exact ((agree_part hq).markMean_eq_of_ncard h1 Φ).symm

variable {α : Building H 3 (δ.δ 0).δ} {W₁ W₂ : Set α.dom.S} {h₁ : α.data.IsPart W₁ 0 0} {h₂ : α.data.IsPart W₂ 0 0} {hc : α.data.IsPart (W₁ ∩ W₂) 0 0}
  {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {xb : Fin 3 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Y : Type} {G : Y → ScBanach} {𝔤 : VarGerm R.S.A x xb G}

/-- **The value of the marked sphere along the germ** is its value at each of the three parts, if the marked points of the sphere lie in the common part. -/
theorem IsCommonGerm.markVal_eq (hg : IsCommonGerm h₁ h₂ hc T Tb 𝔤) (hm : α.data.sphereMark ⊆ W₁ ∩ W₂) (Φ : Q → V) (b : Fin 3) : ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), markVal R Φ (𝔤.pt w) = markVal R Φ (𝔤.ptb b w) := by
  have h1 := 𝔤.continuousAt_pt.tendsto
  have h2 : Tendsto (𝔤.ptb b) (𝓝 0) (𝓝 (𝔤.ptb b 0)) := (((𝔤.cb b).φ.continuousOn_invFun.comp (𝔤.smooth_gb b).isSc1.isSc0.continuousOn_base (𝔤.maps_gb b)).continuousAt (𝔤.isOpen.mem_nhds 𝔤.zero_mem)).tendsto
  rw [𝔤.pt_zero] at h1
  rw [𝔤.ptb_zero] at h2
  filter_upwards [hg.near, h1.eventually (T.iso.base.isOpen_source.mem_nhds T.mem), h2.eventually ((Tb b).iso.base.isOpen_source.mem_nhds (Tb b).mem), h1.eventually T.eventually_ncard_mark, h2.eventually (Tb b).eventually_ncard_mark] with w hw m1 m2 m3 m4
  obtain ⟨V₁, V₂, -, r₁, r₂, r₃⟩ := hw
  fin_cases b
  · exact markVal_eq_of_restricts h₁ (hm.trans inter_subset_left) hg.iso hg.iso₁ m1 m2 m3 m4 r₁ Φ
  · exact markVal_eq_of_restricts h₂ (hm.trans inter_subset_right) hg.iso hg.iso₂ m1 m2 m3 m4 r₂ Φ
  · exact markVal_eq_of_restricts hc hm hg.iso hg.isoc m1 m2 m3 m4 r₃ Φ

/-- **The derivative of the value of the marked sphere along the germ.** The vectors `v` at `x` and `v'` at `x_b` which belong to the same variation `w` have the same derivative of the value, if the marked points of the sphere lie in the common part. -/
theorem dMark_germ (hg : IsCommonGerm h₁ h₂ hc T Tb 𝔤) (hm : α.data.sphereMark ⊆ W₁ ∩ W₂) {Φ : Q → V} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet)
    (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) (w : 𝔤.V 0) (b : Fin 3) {v v' : R.S.A.X.PObj.TangentSpace}
    (hv : R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.tangentProj v) = R.S.A.X.PObj.levelVal 1 x) (e : chartVec (𝔤.point hys).c.isChart v = (𝔤.dg hys w).1)
    (hv' : R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.tangentProj v') = R.S.A.X.PObj.levelVal 1 (xb b)) (e' : chartVec (𝔤.pointb hyb b).c.isChart v' = (𝔤.dgb hyb b w).1) :
    dMark R hΦ v = dMark R hΦ v' :=
  imageVec_eq_of_eventually (isScSmoothMap_markVal (R := R) hΦ) 𝔤.isOpen 𝔤.zero_mem (𝔤.point hys).c.isChart (𝔤.pointb hyb b).c.isChart 𝔤.smooth_g (𝔤.smooth_gb b) 𝔤.maps_g (𝔤.maps_gb b) 𝔤.mem (𝔤.memb b) 𝔤.g_zero (𝔤.gb_zero b) hv hv' e e' (hg.markVal_eq hm Φ b)

/-! ## 4. The marked points lie in the common part -/

/-- **At an object over a building without a marked sphere the derivative of the value is `0`.** -/
theorem dMark_eq_zero {y : R.S.A.Obj} (T' : ChartTriv R y) (h : (T'.bld y).data.sphereMark = ∅) {Φ : Q → V} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ) {v : R.S.A.X.PObj.TangentSpace} (hv : R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.tangentProj v) = y) : dMark R hΦ v = 0 := by
  obtain ⟨φ, hφ, hyφ⟩ := R.S.A.X.PObj.exists_isChart_mem_source y
  refine imageVec_eq_zero_of_eventually (isScSmoothMap_markVal (R := R) hΦ) (q := ULift.up 0) ?_ hφ hyφ hv
  filter_upwards [T'.iso.base.isOpen_source.mem_nhds T'.mem, T'.eventually_ncard_mark] with z hz hn
  have h1 : (T'.bld z).data.sphereMark = ∅ := (ncard_eq_zero ((T'.bld z).isBuilding.finite_mark.subset BuildingData.sphereMark_subset)).1 (by rw [hn, h, ncard_empty])
  refine congrArg ULift.up ?_
  rw [← buildingClass_bld T' hz, markMeanC_buildingClass, Building.markMean, h1, _root_.finsum_mem_empty, smul_zero]

/-- The marked points of the sphere lie in a part, or the part has none of them. -/
theorem Building.IsMarked.mark_subset_or {W : Set α.dom.S} (h : α.IsMarked) (hp : α.data.IsPart W 0 0) : α.data.sphereMark ⊆ W ∨ (Building.part hp).data.sphereMark = ∅ := by
  rcases (α.data.sphereMark ∩ W).eq_empty_or_nonempty with h0 | ⟨z, hz, hzW⟩
  · exact Or.inr ((ncard_eq_zero ((Building.part hp).isBuilding.finite_mark.subset BuildingData.sphereMark_subset)).1 (by rw [Building.ncard_mark_part hp, h0, ncard_empty]))
  · refine Or.inl fun y hy => ?_
    have h1 : y ∈ connectedComponent z := connSet_sphereIdx h hz ▸ mark_subset_sphereIdx h hy
    exact hp.clopen.connectedComponent_subset hzW h1

/-- **The marked points of the sphere lie in the common part**, if `α` has a marked sphere and the derivative of the value maps the kernel at the common part onto `ℝ^m`, `m > 0`. -/
theorem mark_subset_common (hg : IsCommonGerm h₁ h₂ hc T Tb 𝔤) (hα : α.IsMarked) {m : ℕ} (hm : 0 < m) {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) {L : Op R (xb 2)} (hL : dMark R hΦ '' kerCarrier L = univ) :
    α.data.sphereMark ⊆ W₁ ∩ W₂ := by
  refine (hα.mark_subset_or hc).resolve_right fun h0 => ?_
  obtain ⟨i⟩ := hg.isoc
  have h1 : ((Tb 2).bld (R.S.A.X.PObj.levelVal 1 (xb 2))).data.sphereMark = ∅ := by rw [← i.sphereMark, h0, image_empty]
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin m))
  obtain ⟨v, ⟨v', -, rfl⟩, e⟩ := hL.superset (mem_univ u)
  exact hu (e.symm.trans (dMark_eq_zero (Tb 2) h1 hΦ (congrArg _ v'.2)))

end SFT
