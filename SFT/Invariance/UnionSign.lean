import SFT.Invariance.SphereClass
import SFT.Invariance.ProductCount
import SFT.Invariance.BlockGluing
import SFT.Invariance.UnionSetup

/-!
# The sign of a building which is a union of two parts with a common part: the statements

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 17, §18.3–18.4.

`α = b₁ ⊔ b₂ ⊔ c` is a building with one floor, and `b₁ ⊔ c`, `b₂ ⊔ c`, `c` are three parts of it. The component `c` has no free punctures.

* **`IsBlockUnion`**: the relation between the signs of `α` and of the three parts, for operators which are related along a germ of variations.
* `IsProductOnParts`: the product formula for functions on the space of forms, for the coverings of a building by two parts.
* `CommonGermProduct`: the product along the germ follows from the product formula near `α`.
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
open ConsistentPerturbation (branchSum)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} {par : orbits H → ZMod 2} {bp : orbits H → Q} {q₀ : Q} {m : ℕ}

variable {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

variable (par) in
/-- **The sign of a union with a common part.** At the buildings `α = b₁ ⊔ b₂ ⊔ c` with one floor, where `c` has no free punctures, for related operators `L`, `L₁`, `L₂`, `L_c` which are onto with kernels of dimension `m`, on which the value at the marked points is an isomorphism:
`σ(α) = (-1)^{|N₂||P₁|} σ(b₁ ⊔ c) σ(b₂ ⊔ c) σ(c)`, for the order `P₂ P₁`, `N₂ N₁` of the ends. No perturbation occurs. -/
def IsBlockUnion {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) (Cls : Building H 3 (δ.δ 0).δ → Prop) (o : DecoOrientation hF bp) : Prop :=
  ∀ {α : Building H 3 (δ.δ 0).δ}, α.data.top = 0 → Cls α → (∀ z, ¬ α.data.IsTrivialCyl z) → ∀ {W₁ W₂ : Set α.dom.S} (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (hc : α.data.IsPart (W₁ ∩ W₂) 0 0), W₁ ∪ W₂ = univ → (Building.part hc).data.neg = ∅ → (Building.part hc).data.pos = ∅ →
    ∀ (d₁ : Deco bp (Building.part h₁)) (d₂ : Deco bp (Building.part h₂)) (dc : Deco bp (Building.part hc)),
      ∃ (x : R.S.A.X.PObj.Level 1) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : Fin 3 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (Y : Type) (G : Y → ScBanach) (𝔤 : PartGerm R.S.A R.F x xb G) (_ : IsCommonGerm h₁ h₂ hc T Tb 𝔤.toVarGerm)
        (f₁ : Building.Iso (Building.part h₁) ((Tb 0).bld (R.S.A.X.PObj.levelVal 1 (xb 0)))) (f₂ : Building.Iso (Building.part h₂) ((Tb 1).bld (R.S.A.X.PObj.levelVal 1 (xb 1)))) (fc : Building.Iso (Building.part hc) ((Tb 2).bld (R.S.A.X.PObj.levelVal 1 (xb 2)))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))),
          e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d₂.N.map (Building.part h₂).data.orbit ++ d₁.N.map (Building.part h₁).data.orbit ∧ e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d₂.P.map (Building.part h₂).data.orbit ++ d₁.P.map (Building.part h₁).data.orbit ∧
            ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) (L : Op R x) (Lb : ∀ b, Op R (xb b)), 𝔤.toVarGerm.Related L Lb →
              (∃ S ∈ (𝔤.point hys).linSet R.F, Reads (𝔤.point hys) L S) → (∀ b, ∃ S ∈ (𝔤.pointb hyb b).linSet R.F, Reads (𝔤.pointb hyb b) (Lb b) S) → (∀ b, Surjective (Lb b)) → (∀ b, Module.finrank ℝ (LinearMap.ker (Lb b)) = m) → (∀ b, dMark R hΦ '' kerCarrier (Lb b) = univ) →
                blockSignOf hΦ o x T e L = faceSign (emptyMatching _ _) d₁ d₂ par * blockSignOf hΦ o (xb 0) (Tb 0) (d₁.map f₁) (Lb 0) * blockSignOf hΦ o (xb 1) (Tb 1) (d₂.map f₂) (Lb 1) * blockSignOf hΦ o (xb 2) (Tb 2) (dc.map fc) (Lb 2)

/-- The three multisections at the parts. -/
def partsΛ (Λ₁ Λ₂ Λc : FormSpace δ → ℚ≥0) : Fin 3 → FormSpace δ → ℚ≥0 := ![Λ₁, Λ₂, Λc]

/-- **The product formula near `α`**, for one building `β` and the coverings by two parts isomorphic to `γ₁`, `γ₂` with the common part `γc`. -/
def IsProductOnParts (Λ Λ₁ Λ₂ Λc : FormSpace δ → ℚ≥0) (β γ₁ γ₂ γc : Building H 3 (δ.δ 0).δ) : Prop :=
  ∀ {V₁ V₂ : Set β.dom.S} (h₁ : β.data.IsPart V₁ 0 0) (h₂ : β.data.IsPart V₂ 0 0) (hc : β.data.IsPart (V₁ ∩ V₂) 0 0), V₁ ∪ V₂ = univ → Nonempty (Building.Iso (Building.part h₁) γ₁) → Nonempty (Building.Iso (Building.part h₂) γ₂) → Nonempty (Building.Iso (Building.part hc) γc) → ∀ e : β.Forms,
    Λ (formClass β e) = Λ₁ (formClass (Building.part h₁) (Building.resPart h₁ e)) * Λ₂ (formClass (Building.part h₂) (Building.resPart h₂ e)) * Λc (formClass (Building.part hc) (Building.resPart hc e))

/-- **The product along the germ from the product formula near `α`.** -/
def CommonGermProduct (R : CRRep δ) : Prop :=
  ∀ {α : Building H 3 (δ.δ 0).δ} {W₁ W₂ : Set α.dom.S} (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (hc : α.data.IsPart (W₁ ∩ W₂) 0 0) {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) {xb : Fin 3 → R.S.A.X.PObj.Level 1}
    (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm R.S.A R.F x xb G), IsCommonGerm h₁ h₂ hc T Tb 𝔤.toVarGerm → ∀ {Λ Λ₁ Λ₂ Λc : FormSpace δ → ℚ≥0},
      (∀ᶠ w in 𝓝 (0 : 𝔤.V 0), IsProductOnParts Λ Λ₁ Λ₂ Λc (T.bld (𝔤.pt w)) ((Tb 0).bld (𝔤.ptb 0 w)) ((Tb 1).bld (𝔤.ptb 1 w)) ((Tb 2).bld (𝔤.ptb 2 w))) → 𝔤.toVarGerm.IsProductAlong (pullΛ R Λ) fun b => pullΛ R (partsΛ Λ₁ Λ₂ Λc b)

end SFT
