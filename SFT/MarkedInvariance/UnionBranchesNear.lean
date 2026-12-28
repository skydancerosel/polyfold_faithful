import SFT.MarkedInvariance.UnionNearby
import SFT.MarkedInvariance.UnionFrameRule

/-!
# The branches near a union, without a hypothesis on the signs

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 1.9 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14, 15.2 and 18.3.

* `UnionCuts.hasFrameSign`: the rule `sign(a, b, c) = (-1)^{|N₂||P₁|} sign(a₀, c₀) sign(a₁, b₁) sign(a₂)` for the charts of the cut maps.
* **`UnionPerturbation.hasUnionBranches`**: `HasUnionBranches` for a perturbation which is compatible with unions, if all solutions have a marked sphere.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

universe u

namespace SFT

open NodedSurface Building ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

variable (h : PerturbationOver R 𝒰 Λ) (hP : UnionPerturbation 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

set_option maxHeartbeats 4000000 in
-- the types of the operators in the charts are large
/-- **The sign rule for frames of the kernels**, for the charts of the cut maps. -/
theorem UnionCuts.hasFrameSign_of (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (hb : 𝔉.IsBased bp) {α : Building H 3 (δ.δ 0).δ} {hm : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit hm W₁ W₂} {x : R.S.A.X.PObj.Level 1} (C : UnionCuts R hW x) :
    C.HasFrameSign hR (czParity J) (limDeco hR hX hF hft hsec hn hb) := by
  intro d₁ d₂ dc
  have := paracompactSpace_rn_prod R.S.A.X.PObj
  have := paracompactSpace_rn_pullback R.S.A.B
  have := paracompactSpace_rn_rn_prod R.S.A.X.PObj
  have := paracompactSpace_rn_rn_pullback R.S.A.B
  have hlaw := isLawful_limDeco (centreContinuous_all hR hX hF hft hsec hn hb)
  have hz : (Building.part (hW.isPart_inter C.top)).inv = sphereInv := by
    refine (BuildingData.inv_restrict (hW.isPart_inter C.top) le_rfl (δ.δ 0).pos).trans ?_
    rw [hW.inter]; exact slab_sphereIdx hm C.top
  have K := C.isCommonGerm
  obtain ⟨i⟩ := K.iso
  obtain ⟨i₁⟩ := K.iso₁
  obtain ⟨i₂⟩ := K.iso₂
  obtain ⟨ic⟩ := K.isoc
  let D : ∀ k, Deco bp ((C.F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (C.F.xb k))) := fun k => match k with
    | 0 => d₁.map i₁
    | 1 => d₂.map i₂
    | 2 => dc.map ic
  have he := ic.ends_empty dc (no_ends hz).1 (no_ends hz).2
  obtain ⟨θ, e, eN, eP, key⟩ := UnionSetup.exists_frame_sign_centre hR hX hF hft hsec hn hb (isFrameUnionSetup_limDeco hR hX hF hft hsec hn hb) C.G C.range_inter C.range_union
    (fun z hz => by obtain ⟨z, rfl⟩ := i.φ.φ.surjective z; exact hm.not_isTrivialCyl le_rfl (δ.δ 0).pos C.top z ((Building.isTrivialCyl_iso i z).1 hz)) he.1 he.2 D
  refine ⟨i₁.trans (θ 0), i₂.trans (θ 1), ic.trans (θ 2), e, ?_, ?_, ?_⟩
  · exact eN.trans (congrArg₂ _ (Deco.Along.map i₂ d₂).orbits.1 (Deco.Along.map i₁ d₁).orbits.1)
  · exact eP.trans (congrArg₂ _ (Deco.Along.map i₂ d₂).orbits.2 (Deco.Along.map i₁ d₁).orbits.2)
  intro hys hyb L Lb hrel hL hLb l1 a1 m q p a b c a' b₁ c₀ hfr
  have main := key hys hyb L Lb hrel hL hLb l1 a1 hfr
  have sf := faceSign_empty_congr (par := czParity J) (d := d₁) (d' := d₂) (e := d₁.map i₁) (e' := d₂.map i₂) (Deco.Along.map i₁ d₁).orbits.2 (Deco.Along.map i₂ d₂).orbits.1
  have s0 := hlaw.decoFrameSign_eqv (x := C.F.xb 0) (hyb 0) (T := C.F.Tb 0) (Deco.map_trans_eqv i₁ (θ 0) d₁) (Lb 0) (Fin.append (a' 0) c₀)
  have s1 := hlaw.decoFrameSign_eqv (x := C.F.xb 1) (hyb 1) (T := C.F.Tb 1) (Deco.map_trans_eqv i₂ (θ 1) d₂) (Lb 1) (Fin.append (a' 1) b₁)
  have s2 := hlaw.decoFrameSign_eqv (x := C.F.xb 2) (hyb 2) (T := C.F.Tb 2) (Deco.map_trans_eqv ic (θ 2) dc) (Lb 2) (a' 2)
  rw [s0, s1, s2, ← sf]
  exact main

/-- The same, for the orientations of the representative. -/
theorem UnionCuts.hasFrameSign (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) {α : Building H 3 (δ.δ 0).δ} {hm : α.IsMarked} {W₁ W₂ : Set α.dom.S} {hW : α.IsSplit hm W₁ W₂} {x : R.S.A.X.PObj.Level 1} (C : UnionCuts R hW x) :
    C.HasFrameSign hR 𝔉.orbPar (limDeco hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint) := by
  rw [𝔉.orbPar_eq]
  exact C.hasFrameSign_of hn hR _ _ _ _ _

include h hP in
/-- **The weighted oriented branches at all solutions near an object over a union**, through the same cut maps, for a perturbation which is compatible with unions. -/
theorem UnionPerturbation.hasUnionBranches (hm : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → γ.IsMarked) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) : HasUnionBranches 𝒰 Λ hn hR 𝔉 :=
  SFT.hasUnionBranches h hP hn hR hm 𝔉 fun _ _ _ _ _ _ C _ _ => C.hasFrameSign hn hR 𝔉

end SFT
