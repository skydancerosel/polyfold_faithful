import SFT.Invariance.UnionBlockRule
import SFT.MarkedInvariance.UnionFramesCentre
import SFT.MarkedInvariance.UnionSetupFrames

/-!
# The sign rule of a union for kernels of all dimensions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14, 15.2 and 18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (GAFA 2000), Sections 1.8 and 1.9.

Let `α` be a building with one floor which is the union of two parts `W₁`, `W₂`, and let the common part `W₁ ∩ W₂` have no punctures. The kernels of the linearizations have frames `(a, b, c)` at `α`, `(a₀, c₀)` at `W₁`, `(a₁, b₁)` at `W₂` and `a₂` at `W₁ ∩ W₂`, which are restrictions of each other.

* `HasFrameUnionSign`: the rule `sign(a, b, c) = (-1)^{|N₂||P₁|} sign(a₀, c₀) sign(a₁, b₁) sign(a₂)` at an object over `α`.
* **`hasFrameUnionSign_limDeco`**: the rule holds for the orientations `limDeco` at every smooth object. The building can have nodes.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

section Rule

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {bp : orbits H → Q} {par : orbits H → ZMod 2}

set_option maxHeartbeats 1600000 in
-- the types of the operators in the charts are large
variable (par) in
/-- **The sign rule in frames for one building, its parts and one object**: there are charts, a germ whose parts are the parts, isomorphisms and a decoration of the building with the ends in the order `P₂ P₁`, `N₂ N₁` such that `sign(a, b, c) = (-1)^{|N₂||P₁|} sign(a₀, c₀) sign(a₁, b₁) sign(a₂)` for all linearizations which restrict to each other and are onto, and all frames of the kernels which are restrictions of each other. -/
def HasFrameUnionSign {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} (o : DecoOrientation hF bp) {α : Building H 3 (δ.δ 0).δ} {W₁ W₂ : Set α.dom.S} (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (hc : α.data.IsPart (W₁ ∩ W₂) 0 0) (d₁ : Deco bp (Building.part h₁)) (d₂ : Deco bp (Building.part h₂)) (dc : Deco bp (Building.part hc)) (x : R.S.A.X.PObj.Level 1) : Prop :=
      ∃ (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : Fin 3 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (Y : Type) (G : Y → ScBanach) (𝔤 : PartGerm R.S.A R.F x xb G) (_ : IsCommonGerm h₁ h₂ hc T Tb 𝔤.toVarGerm)
        (f₁ : Building.Iso (Building.part h₁) ((Tb 0).bld (R.S.A.X.PObj.levelVal 1 (xb 0)))) (f₂ : Building.Iso (Building.part h₂) ((Tb 1).bld (R.S.A.X.PObj.levelVal 1 (xb 1)))) (fc : Building.Iso (Building.part hc) ((Tb 2).bld (R.S.A.X.PObj.levelVal 1 (xb 2)))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))),
          e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d₂.N.map (Building.part h₂).data.orbit ++ d₁.N.map (Building.part h₁).data.orbit ∧ e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d₂.P.map (Building.part h₂).data.orbit ++ d₁.P.map (Building.part h₁).data.orbit ∧
            ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) (L : Op R x) (Lb : ∀ b, Op R (xb b)), 𝔤.toVarGerm.Related L Lb →
              (∃ S ∈ (𝔤.point hys).linSet R.F, Polyfold.SBLocalization.Reads (𝔤.point hys) L S) → (∀ b, ∃ S ∈ (𝔤.pointb hyb b).linSet R.F, Polyfold.SBLocalization.Reads (𝔤.pointb hyb b) (Lb b) S) → Surjective L → (∀ b, Surjective (Lb b)) →
                ∀ {m q p : ℕ} {a : Fin m → R.S.A.X.PObj.tangentFiber x} {b : Fin q → R.S.A.X.PObj.tangentFiber x} {c : Fin p → R.S.A.X.PObj.tangentFiber x} {a' : ∀ k, Fin m → R.S.A.X.PObj.tangentFiber (xb k)} {b₁ : Fin q → R.S.A.X.PObj.tangentFiber (xb 1)} {c₀ : Fin p → R.S.A.X.PObj.tangentFiber (xb 0)},
                UnionFrames 𝔤.toVarGerm L Lb a b c a' b₁ c₀ →
                decoFrameSign o x T e L (Fin.append (Fin.append a b) c) = faceSign (emptyMatching _ _) d₁ d₂ par * decoFrameSign o (xb 0) (Tb 0) (d₁.map f₁) (Lb 0) (Fin.append (a' 0) c₀) * decoFrameSign o (xb 1) (Tb 1) (d₂.map f₂) (Lb 1) (Fin.append (a' 1) b₁) * decoFrameSign o (xb 2) (Tb 2) (dc.map fc) (Lb 2) (a' 2)

set_option maxHeartbeats 3200000 in
-- the types of the operators in the charts are large
/-- The sign rule in frames for a given system of compatible charts. -/
theorem UnionSetup.hasFrameUnionSign (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
    {𝔉 : SFT.Orientation.OrbitFrames (δ.δ 0) (2 + 0)} (hn : 2 ≤ n) (hb : 𝔉.IsBased bp)
    {α : Building H 3 (δ.δ 0).δ} (hα : ∀ z, ¬ α.data.IsTrivialCyl z) {W₁ W₂ : Set α.dom.S} (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (hc : α.data.IsPart (W₁ ∩ W₂) 0 0) (hcov : W₁ ∪ W₂ = univ) (hN : (Building.part hc).data.neg = ∅) (hP : (Building.part hc).data.pos = ∅)
    (d₁ : Deco bp (Building.part h₁)) (d₂ : Deco bp (Building.part h₂)) (dc : Deco bp (Building.part hc)) {x : R.S.A.X.PObj.Level 1} (F : UnionSetup R x (Fin 3)) (g : Building.Iso (bld F.hB) α) (hg : ∀ k, g.φ.φ '' range (F.e k) = commonParts W₁ W₂ k) {U : Set (F.X.Var 0)} (G : F.GermDom U) : HasFrameUnionSign (czParity J) (limDeco ha hX hF hft hsec hn hb) h₁ h₂ hc d₁ d₂ dc x := by
  have := paracompactSpace_rn_prod R.S.A.X.PObj
  have := paracompactSpace_rn_pullback R.S.A.B
  have := paracompactSpace_rn_rn_prod R.S.A.X.PObj
  have := paracompactSpace_rn_rn_pullback R.S.A.B
  have hlaw := isLawful_limDeco (centreContinuous_all ha hX hF hft hsec hn hb)
  obtain ⟨c0, c1, C⟩ := F.isCommonGerm h₁ h₂ hc hcov g hg G
  obtain ⟨i⟩ := C.iso
  obtain ⟨i₁⟩ := C.iso₁
  obtain ⟨i₂⟩ := C.iso₂
  obtain ⟨ic⟩ := C.isoc
  let D : ∀ k, Deco bp ((F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (F.xb k))) := fun k => match k with
    | 0 => d₁.map i₁
    | 1 => d₂.map i₂
    | 2 => dc.map ic
  have he := ic.ends_empty dc hN hP
  obtain ⟨θ, e, eN, eP, key⟩ := UnionSetup.exists_frame_sign_centre ha hX hF hft hsec hn hb (isFrameUnionSetup_limDeco ha hX hF hft hsec hn hb) G c1 c0 (fun z hz => by obtain ⟨z, rfl⟩ := i.φ.φ.surjective z; exact hα z ((Building.isTrivialCyl_iso i z).1 hz)) he.1 he.2 D
  refine ⟨F.T, F.xb, F.Tb, _, _, UnionSetup.partGerm G ha hF.2.isScSmooth.1, C, i₁.trans (θ 0), i₂.trans (θ 1), ic.trans (θ 2), e, ?_, ?_, ?_⟩
  · exact eN.trans (congrArg₂ _ (Deco.Along.map i₂ d₂).orbits.1 (Deco.Along.map i₁ d₁).orbits.1)
  · exact eP.trans (congrArg₂ _ (Deco.Along.map i₂ d₂).orbits.2 (Deco.Along.map i₁ d₁).orbits.2)
  intro hys hyb L Lb hrel hL hLb l1 a1 m q p a b c a' b₁ c₀ hfr
  have main := key hys hyb L Lb hrel hL hLb l1 a1 hfr
  have sf := faceSign_empty_congr (par := czParity J) (d := d₁) (d' := d₂) (e := d₁.map i₁) (e' := d₂.map i₂) (Deco.Along.map i₁ d₁).orbits.2 (Deco.Along.map i₂ d₂).orbits.1
  have s0 := hlaw.decoFrameSign_eqv (x := F.xb 0) (hyb 0) (T := F.Tb 0) (Deco.map_trans_eqv i₁ (θ 0) d₁) (Lb 0) (Fin.append (a' 0) c₀)
  have s1 := hlaw.decoFrameSign_eqv (x := F.xb 1) (hyb 1) (T := F.Tb 1) (Deco.map_trans_eqv i₂ (θ 1) d₂) (Lb 1) (Fin.append (a' 1) b₁)
  have s2 := hlaw.decoFrameSign_eqv (x := F.xb 2) (hyb 2) (T := F.Tb 2) (Deco.map_trans_eqv ic (θ 2) dc) (Lb 2) (a' 2)
  rw [s0, s1, s2, ← sf]
  exact main

set_option maxHeartbeats 3200000 in
-- the types of the operators in the charts are large
/-- **The sign rule of a union in frames, at every object**, for the orientations `limDeco`: `α` has one floor and no component which is a trivial cylinder, it is the union of the parts `W₁` and `W₂`, and the common part has no punctures. Nodes are allowed, and the dimensions of the kernels are arbitrary. No marked sphere is needed. -/
theorem hasFrameUnionSign_limDeco (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
    {𝔉 : SFT.Orientation.OrbitFrames (δ.δ 0) (2 + 0)} (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) {α : Building H 3 (δ.δ 0).δ} (h0 : α.data.top = 0) (hcyl : ∀ z, ¬ α.data.IsTrivialCyl z) {W₁ W₂ : Set α.dom.S} (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (hc : α.data.IsPart (W₁ ∩ W₂) 0 0) (hcov : W₁ ∪ W₂ = univ)
    (hN : (Building.part hc).data.neg = ∅) (hP : (Building.part hc).data.pos = ∅) (d₁ : Deco bp (Building.part h₁)) (d₂ : Deco bp (Building.part h₂)) (dc : Deco bp (Building.part hc)) {x : R.S.A.X.PObj.Level 1} (hx : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) {x₀ : R.S.A.Obj} (T₀ : ChartTriv R x₀)
    (hT : R.S.A.X.PObj.levelVal 1 x ∈ T₀.V) (hf : Nonempty (Building.Iso α (T₀.bld (R.S.A.X.PObj.levelVal 1 x)))) : HasFrameUnionSign (czParity J) (limDeco ha hX hF hft hsec hn hb) h₁ h₂ hc d₁ d₂ dc x :=
  Exists.elim (exists_commonSetup hx T₀ hT hf.some h0 hcyl h₁ h₂ hc hcov) fun F K => Exists.elim K fun g K => Exists.elim (F.exists_germDom univ_mem) fun _ G =>
    UnionSetup.hasFrameUnionSign ha hX hF hft hsec hn hb hcyl h₁ h₂ hc hcov hN hP d₁ d₂ dc F g K.1 G.1

end Rule

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["HasFrameUnionSign", "hasFrameUnionSign", "hasFrameUnionSign_limDeco"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
