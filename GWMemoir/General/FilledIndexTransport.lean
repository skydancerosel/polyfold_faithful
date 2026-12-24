import GWMemoir.General.FilledIndexAtPoint
import GWMemoir.General.FredholmCRSection

/-!
# The index of the Cauchy–Riemann section and isomorphisms of stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.39, Theorem 4.6, p. 101.

The transitions of the lifted families are local strong bundle isomorphisms which carry the Cauchy–Riemann section of
one family to that of the other.  Hence the index of the section at a point `q` of one family and at a point `q'` of
another family with `α_q ≅ α_{q'}` are the same.

* **`fillerIndex_of_trans`**: the index is invariant under the transitions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.StrongPolyfoldBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir.General

open GoodData GoodData.UniformizingDomain LiftedChart

/-! ## 1. Local strong bundle isomorphisms over the transitions -/

section LocalData

variable {C : GCT.{1}} {κ : Type} {Ψ : κ → C.LocalUniformizer}
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)}
  {T : G2cCocycle (Φ := fun i => (Ψ i).toUniformizer) D}
  {S : C.PolyfoldConstruction} {hmemS : ∀ i, ∃ α, Ψ i ∈ S.F α}

/-- **The index of a section is invariant** under the transitions, if these are given near `a` by a local strong bundle
isomorphism and carry the values `g_i` to `g_j`. -/
theorem fillerIndex_of_localData {g : ∀ i q, (D i).rep.L q} {i j : κ}
    (hg : ∀ b : S.Tr (mbU S hmemS i) (mbU S hmemS j), T.T i j b (g i b.src) = g j b.tgt)
    {a : S.Tr (mbU S hmemS i) (mbU S hmemS j)} (ha : G2cLocalData T S hmemS i j a) {d : ℤ}
    (hd : Index46FFillerIndex (D j).B (fun q => (D j).lift q (g j q)) a.tgt d) :
    Index46FFillerIndex (D i).B (fun q => (D i).lift q (g i q)) a.src d := by
  obtain ⟨N, V, V', θ, Θ, hNo, haN, hl, hΘ⟩ := ha
  have hsrc : IsOpen ((fun b : S.Tr (mbU S hmemS i) (mbU S hmemS j) => b.src) '' N) :=
    (S.isLocalScDiffeo_trSrc (mbU S hmemS i) (mbU S hmemS j)).isOpenMap N hNo
  have hl' := hl.restrict hsrc (by rintro _ ⟨b, hb, rfl⟩; exact (hΘ b hb).1)
  have hlin : G2cFibLin (D i).p (D j).p θ Θ
      ((fun b : S.Tr (mbU S hmemS i) (mbU S hmemS j) => b.src) '' N) := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hΘ b hb
    have hc : ∀ v : (D i).p ⁻¹' {b.src}, (D j).p (Θ v) = b.tgt := fun v => by
      rw [h3 v.1 v.2]; exact (D j).p_lift _ _
    let L : _ →ₗ[ℝ] (D j).p ⁻¹' {b.tgt} :=
      ((D j).fiber b.tgt).symm.toLinearEquiv.toLinearMap.comp
        ((T.T i j b).toLinearMap.comp ((D i).fiber b.src).toLinearEquiv.toLinearMap)
    have key : ∀ (y : (Ψ j).O) (_ : b.tgt = y),
        ∃ hc : ∀ v : (D i).p ⁻¹' {b.src}, (D j).p (Θ v) = y,
          IsLinearMap ℝ (fiberMapOf (D i).p (D j).p Θ (x := b.src) (x' := y) hc) := by
      rintro _ rfl
      refine ⟨hc, isLinearMap_fiber_of_eq rfl _ L (fun v => ?_) L.isLinear⟩
      exact h3 v.1 v.2
    exact key _ h2
  refine g2c_fillerIndex_iso (f' := fun q => (D j).lift q (g j q)) (hl'.toLocalIso hlin)
    (g2c_eqOn_of_comm _ (fun q => (D i).p_lift q _) ?_) (fun q => (D j).p_lift q _) ⟨a, haN, rfl⟩ ?_
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hΘ b hb
    change Θ ((D i).lift b.src (g i b.src)) = (D j).lift (θ b.src) (g j (θ b.src))
    rw [← h2, h3 _ ((D i).p_lift _ _), gwIsoBun_fiber_lift, hg]
  · change Index46FFillerIndex (D j).B _ (θ a.src) d
    rw [← (hΘ a haN).2.1]
    exact hd

end LocalData

/-! ## 2. The lifted families -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}
  {TD : (goodUniformizers om m δ).TransitionData}
  {hB : (goodUniformizers om m δ).HasClassUniformizers}
  (hm : @MetrizableSpace (stableMaps om m δ).OrbitSpace
    ((basicOf (goodUniformizers om m δ) TD).natTop hB))
  {κ : Type} (A : κ → LiftedChart om m δ J)

include hm in
/-- **The index of the Cauchy–Riemann section is invariant under the transitions** of the lifted families. -/
theorem fillerIndex_of_trans (hs : LiftedTransitionsSmooth TD A) {i j : κ} (h : (A i).unif.Trans (A j).unif) {d : ℤ}
    (hd : Index46FFillerIndex (A j).data.B (fun q => (A j).data.lift q ((A j).crVal q)) h.tgt d) :
    Index46FFillerIndex (A i).data.B (fun q => (A i).data.lift q ((A i).crVal q)) h.src d := by
  exact fillerIndex_of_localData (C := liftedGCT hm) (Ψ := liftedLU hm A) (D := liftedData hm A)
    (T := liftedT hm A) (S := liftedConstruction hm) (hmemS := liftedLU_mem hm A)
    (g := fun i => (A i).crVal) (i := i) (j := j) (fun b => (liftedSecLU hm A).equiv i j b)
    (liftedLocalData hm A hs i j h) (d := d) hd

end GWMemoir.General
