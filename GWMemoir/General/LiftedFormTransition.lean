import GWMemoir.General.LiftedFormRecovery
import GWMemoir.General.LiftedFormPullback

/-!
# The transition between two lifted families, away from the nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.6, the proof of Proposition 3.39,
pp. 96–98.  Let `D`, `D'` be good data, `q(z)` and `q'(z)` sc-smooth families of parameters of the two good
uniformizing families, `Φ_z : α_{q(z)} → α'_{q'(z)}` isomorphisms whose inverses form a core-smooth family, and
`ξ'(z)` the solution of `Ξ'(q'(z), ξ'(z)) ∘ TΦ_z = Ξ(q(z), ξ(z))`, `⊖̂_{a'(z)} ξ'(z) = 0`.

* **`GoodData.surfFormAt_transition`**: if the forms `ξ(z)` are sc-smooth near every point of `S` which is not
  nodal, then so are the forms `ξ'(z)` near every point of `S'` which is not nodal.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Module
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir.General

open HolAtlas GWMemoir.P1soHolChart SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α α' : StableMap om m 3 (δ 0)}

namespace GoodData

variable {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom} {o' : NodeOrder α'.dom} {β β' : ℝ → ℝ}
  {hβ : IsCutoff β} {hβ' : IsCutoff β'} {J : AlmostComplexStructure E Q}

/-- For `ρ_a ξ = ξ` the form `ξ` is the inverse of the hat gluing applied to `⊕̂_a ξ`. -/
lemma hatUnglue_of_mem_hatFibre {q : D.params o hβ} {i : ℕ} {w : D.Fu J 0} (hw : w ∈ hatFibre J q i) :
    D.A.hatUnglue (D.JJ J) β (gl q).1 (D.A.hatTotalGlue β (gl q).1 (D.formOf J w)) = D.formOf J w :=
  (HolAtlas.projForm_eq_self_iff_unglue D.isGluingData.disjointNecks hβ D.deep (smallFor_gl q)
    (D.isForm_formOf J w)).1 (mem_hatFibre.1 hw).1

variable {X : ScBanach} {N : Set (X 0)} (hN : IsOpen N) {x₀ : X 0} (hx₀ : x₀ ∈ N)
  {q : X 0 → D.params o hβ} (hq : IsScSmooth N fun z => (q z).1)
  {q' : X 0 → D'.params o' hβ'} (hq' : IsScSmooth N fun z => (q' z).1)
  {k : ℕ} {ε : ℕ → ℝ} {e0 : 0 ≤ ε 0} {emono : StrictMono ε} (hk2 : 2 ≤ k) (hk3 : k ≤ 3)
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

include hN hx₀ hq hq' hk2 hk3 in
/-- **Proposition 3.39, the solution `ξ'` away from the nodes.** -/
theorem surfFormAt_transition (hT : SmallDiskStructure.TorusConstituents α.dom)
    (hT' : SmallDiskStructure.TorusConstituents α'.dom) (hU : D.IsShort J) (hU' : D'.IsShort J)
    {θ : X 0 → P} (hθ : IsScSmooth (F := ScBanach.const P) N θ)
    {g : ∀ z, D'.𝒟.Glued (gl (q' z)).toPlumbing → D.𝒟.Glued (gl (q z)).toPlumbing}
    (hg : SmoothLiftsAt D'.𝒟 D.𝒟 θ (fun z => (gl (q' z)).toPlumbing) (fun z => (gl (q z)).toPlumbing) g x₀)
    {w : X 0 → D.Fu J 0} {w' : X 0 → D'.Fu J 0} (hw' : ∀ z ∈ N, w' z ∈ hatFibre J (q' z) 0)
    (hiso : ∀ᶠ z in 𝓝 x₀, ∃ Φ : StableMap.Iso (fam hT (q z)) (fam hT' (q' z)), (∀ ζ, Φ.φ.symm.φ ζ = g z ζ) ∧
      Φ.φ.pullbackForm (liftForm hT' (q' z) (w' z)) = liftForm hT (q z) (w z))
    (hw : ∀ y ∉ nodalPts α.dom, SurfFormAt k ε e0 emono (fun _ => α.u) (fun z => D.formOf J (w z)) x₀ y)
    {y₀ : α'.dom.S} (hn : y₀ ∉ nodalPts α'.dom) :
    SurfFormAt k ε e0 emono (fun _ => α'.u) (fun z => D'.formOf J (w' z)) x₀ y₀ := by
  refine surfFormAt_of_glueForm hk2 hk3 D'.isGluingData hβ' J D'.centre.smooth D'.centre.sep hN hx₀
    (isScSmooth_surfPar hN hq') contDiff_plumbOf (fun z _ => plumbOf_eq (q' z))
    (fun z _ => D'.isForm_formOf J (w' z)) (fun z hz => hatUnglue_of_mem_hatFibre (hw' z hz))
    (fun p hp hpn => ?_) hn
  refine surfFormAt_glue_of_lift hN hx₀ hq' hk2 hk3 hp hpn hT' hU' ?_
  -- the derivative of the inverse isomorphisms
  have key : ∀ᶠ z in 𝓝 x₀, ∃ Φ : StableMap.Iso (fam hT (q z)) (fam hT' (q' z)), g z = Φ.φ.symm.φ ∧
      liftForm hT' (q' z) (w' z) = Φ.φ.symm.pullbackForm (liftForm hT (q z) (w z)) := by
    filter_upwards [hiso] with z ⟨Φ, h1, h2⟩
    exact ⟨Φ, (funext h1).symm, (pullbackForm_eq_iff Φ.φ).1 h2⟩
  refine SurfFormAt.pull (𝒟 := D.𝒟) (𝒟' := D'.𝒟) (c := fun z => (gl (q z)).toPlumbing)
    (c' := fun z => (gl (q' z)).toPlumbing) hk2 hk3 hN hx₀ hθ hg ?_ ?_
    (w := fun z ζ => (fam hT (q z)).u ζ) (w' := fun z ζ => (fam hT' (q' z)).u ζ) ?_
    (Z := fun z => liftForm hT (q z) (w z)) (Z' := fun z => liftForm hT' (q' z) (w' z)) ?_ ?_ hp hpn
    (eventually_mem_glueDom hN hx₀ hq' hp hpn)
  · filter_upwards [key] with z ⟨Φ, h1, _⟩ ζ
    rw [h1]
    exact Φ.φ.symm.φ.contMDiff.mdifferentiable (by simp) ζ
  · intro ζ
    obtain ⟨Φ, h1, _⟩ := key.self_of_nhds
    rw [h1]
    exact Function.LeftInverse.injective (Φ.φ.symm.symm_T_T ζ)
  · filter_upwards [key] with z ⟨Φ, h1, _⟩ ζ
    rw [h1, ← Φ.comm (Φ.φ.symm.φ ζ)]
    exact congrArg _ (Φ.φ.φ.apply_symm_apply ζ).symm
  · filter_upwards [key] with z ⟨Φ, h1, h2⟩ ζ
    rw [h1, h2]
    rfl
  · exact fun p hp hpn => surfFormAt_liftForm hN hx₀ hq hk2 hk3 hp hpn hT hU hw

end GoodData

end GWMemoir.General
