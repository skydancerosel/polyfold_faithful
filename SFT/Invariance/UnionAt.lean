import SFT.Invariance.UnionSign

/-!
# The sign of a union with a common part, at a given object

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 17, §18.3–18.4.

* **`IsBlockUnionAt`**: the statement `IsBlockUnion` at every smooth object `x` over the building `α = b₁ ⊔ b₂ ⊔ c`, for some charts and some germ of variations with the centre `x`.
* `IsBlockUnionAt.isBlockUnion`: it implies `IsBlockUnion` for the classes of buildings which lie under smooth objects.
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

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {par : orbits H → ZMod 2} {bp : orbits H → Q} {m : ℕ}

variable {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

set_option maxHeartbeats 2000000 in
variable (par) in
/-- **The sign of a union with a common part, at a given object.** As `IsBlockUnion`, but for every smooth object `x` over `α` there are charts and a germ of variations with the centre `x`. -/
def IsBlockUnionAt {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) (Cls : Building H 3 (δ.δ 0).δ → Prop) (o : DecoOrientation hF bp) : Prop :=
  ∀ {α : Building H 3 (δ.δ 0).δ}, α.data.top = 0 → Cls α → (∀ z, ¬ α.data.IsTrivialCyl z) → ∀ {W₁ W₂ : Set α.dom.S} (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (hc : α.data.IsPart (W₁ ∩ W₂) 0 0), W₁ ∪ W₂ = univ → (Building.part hc).data.neg = ∅ → (Building.part hc).data.pos = ∅ →
    ∀ (d₁ : Deco bp (Building.part h₁)) (d₂ : Deco bp (Building.part h₂)) (dc : Deco bp (Building.part hc)),
      ∀ (x : R.S.A.X.PObj.Level 1), R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet → ∀ {x₀ : R.S.A.Obj} (T₀ : ChartTriv R x₀), R.S.A.X.PObj.levelVal 1 x ∈ T₀.V → Nonempty (Building.Iso α (T₀.bld (R.S.A.X.PObj.levelVal 1 x))) →
      ∃ (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : Fin 3 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (Y : Type) (G : Y → ScBanach) (𝔤 : PartGerm R.S.A R.F x xb G) (_ : IsCommonGerm h₁ h₂ hc T Tb 𝔤.toVarGerm)
        (f₁ : Building.Iso (Building.part h₁) ((Tb 0).bld (R.S.A.X.PObj.levelVal 1 (xb 0)))) (f₂ : Building.Iso (Building.part h₂) ((Tb 1).bld (R.S.A.X.PObj.levelVal 1 (xb 1)))) (fc : Building.Iso (Building.part hc) ((Tb 2).bld (R.S.A.X.PObj.levelVal 1 (xb 2)))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))),
          e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d₂.N.map (Building.part h₂).data.orbit ++ d₁.N.map (Building.part h₁).data.orbit ∧ e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d₂.P.map (Building.part h₂).data.orbit ++ d₁.P.map (Building.part h₁).data.orbit ∧
            ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) (L : Op R x) (Lb : ∀ b, Op R (xb b)), 𝔤.toVarGerm.Related L Lb →
              (∃ S ∈ (𝔤.point hys).linSet R.F, Reads (𝔤.point hys) L S) → (∀ b, ∃ S ∈ (𝔤.pointb hyb b).linSet R.F, Reads (𝔤.pointb hyb b) (Lb b) S) → (∀ b, Surjective (Lb b)) → (∀ b, Module.finrank ℝ (LinearMap.ker (Lb b)) = m) → (∀ b, dMark R hΦ '' kerCarrier (Lb b) = univ) →
                blockSignOf hΦ o x T e L = faceSign (emptyMatching _ _) d₁ d₂ par * blockSignOf hΦ o (xb 0) (Tb 0) (d₁.map f₁) (Lb 0) * blockSignOf hΦ o (xb 1) (Tb 1) (d₂.map f₂) (Lb 1) * blockSignOf hΦ o (xb 2) (Tb 2) (dc.map fc) (Lb 2)

variable (R) in
/-- **`α` lies under a smooth object**: there is a smooth object `x` in the domain of a trivialization whose building over `x` is isomorphic to `α`. -/
def IsUnderSmooth (α : Building H 3 (δ.δ 0).δ) : Prop :=
  ∃ x : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet ∧ ∃ (x₀ : R.S.A.Obj) (T₀ : ChartTriv R x₀), R.S.A.X.PObj.levelVal 1 x ∈ T₀.V ∧ Nonempty (Building.Iso α (T₀.bld (R.S.A.X.PObj.levelVal 1 x)))

set_option maxHeartbeats 2000000 in
/-- **The statement at every object implies the statement for one object**, if the buildings of the class lie under smooth objects. -/
theorem IsBlockUnionAt.isBlockUnion {Φ : Q → EuclideanSpace ℝ (Fin m)} {hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ} {Cls : Building H 3 (δ.δ 0).δ → Prop} {o : DecoOrientation hF bp} (h : IsBlockUnionAt par hΦ Cls o) (hCls : ∀ β, Cls β → IsUnderSmooth R β) :
    IsBlockUnion par hΦ Cls o := by
  intro α h0 hα hcyl W₁ W₂ h₁ h₂ hc hcov hN hP d₁ d₂ dc
  obtain ⟨x, hx, x₀, T₀, hT, hf⟩ := hCls α hα
  exact ⟨x, h h0 hα hcyl h₁ h₂ hc hcov hN hP d₁ d₂ dc x hx T₀ hT hf⟩

end SFT
