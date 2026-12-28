import SFT.Invariance.UnionAt
import SFT.Invariance.UnionSetup

/-!
# The sign of a union with a common part, for every system of compatible charts

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

* **`IsBlockUnionSetup`**: the sign formula of `IsBlockUnionAt`, for every system of compatible charts (`UnionSetup`) whose three parts are the parts `W₁`, `W₂`, `W₁ ∩ W₂` of `α`, and every domain of its germ. The isomorphisms of the parts and the decoration of the union are chosen after the charts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {par : orbits H → ZMod 2} {bp : orbits H → Q} {m : ℕ}

variable {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

set_option maxHeartbeats 2000000 in
-- the types of the operators in the charts are large
variable (par) in
/-- **The sign of a union with a common part, for every system of compatible charts** at a smooth object `x` whose centre is `α` and whose parts are `W₁`, `W₂` and `W₁ ∩ W₂`. -/
def IsBlockUnionSetup {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) (Cls : Building H 3 (δ.δ 0).δ → Prop) (o : DecoOrientation hF bp) : Prop :=
  ∀ {α : Building H 3 (δ.δ 0).δ}, α.data.top = 0 → Cls α → (∀ z, ¬ α.data.IsTrivialCyl z) → ∀ {W₁ W₂ : Set α.dom.S} (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (hc : α.data.IsPart (W₁ ∩ W₂) 0 0), W₁ ∪ W₂ = univ → (Building.part hc).data.neg = ∅ → (Building.part hc).data.pos = ∅ →
    ∀ (d₁ : Deco bp (Building.part h₁)) (d₂ : Deco bp (Building.part h₂)) (dc : Deco bp (Building.part hc)),
      ∀ {x : R.S.A.X.PObj.Level 1}, R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet → ∀ (F : UnionSetup R x (Fin 3)) (g : Building.Iso (bld F.hB) α), (∀ k, g.φ.φ '' range (F.e k) = commonParts W₁ W₂ k) → ∀ {U : Set (F.X.Var 0)} (G : F.GermDom U),
      ∃ (f₁ : Building.Iso (Building.part h₁) ((F.Tb 0).bld (R.S.A.X.PObj.levelVal 1 (F.xb 0)))) (f₂ : Building.Iso (Building.part h₂) ((F.Tb 1).bld (R.S.A.X.PObj.levelVal 1 (F.xb 1)))) (fc : Building.Iso (Building.part hc) ((F.Tb 2).bld (R.S.A.X.PObj.levelVal 1 (F.xb 2)))) (e : Deco bp (F.T.bld (R.S.A.X.PObj.levelVal 1 x))),
          e.N.map (F.T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d₂.N.map (Building.part h₂).data.orbit ++ d₁.N.map (Building.part h₁).data.orbit ∧ e.P.map (F.T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d₂.P.map (Building.part h₂).data.orbit ++ d₁.P.map (Building.part h₁).data.orbit ∧
            ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (F.xb b) ∈ R.S.A.X.PObj.smoothSet) (L : Op R x) (Lb : ∀ b, Op R (F.xb b)), (F.germ G).Related L Lb →
              (∃ S ∈ ((F.germ G).point hys).linSet R.F, Reads ((F.germ G).point hys) L S) → (∀ b, ∃ S ∈ ((F.germ G).pointb hyb b).linSet R.F, Reads ((F.germ G).pointb hyb b) (Lb b) S) → (∀ b, Surjective (Lb b)) → (∀ b, Module.finrank ℝ (LinearMap.ker (Lb b)) = m) → (∀ b, dMark R hΦ '' kerCarrier (Lb b) = univ) →
                blockSignOf hΦ o x F.T e L = faceSign (emptyMatching _ _) d₁ d₂ par * blockSignOf hΦ o (F.xb 0) (F.Tb 0) (d₁.map f₁) (Lb 0) * blockSignOf hΦ o (F.xb 1) (F.Tb 1) (d₂.map f₂) (Lb 1) * blockSignOf hΦ o (F.xb 2) (F.Tb 2) (dc.map fc) (Lb 2)

end SFT
