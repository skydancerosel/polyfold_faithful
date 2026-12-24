import GWMemoir.General.LiftedTransitionsSmooth
import GWMemoir.General.CoreSmoothGermsClosed
import GWMemoir.General.TopologyPolyfold

/-!
# The transitions of the lifted families are sc-smooth, from Theorem 3.13

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 and Proposition 3.39.

* **`LiftedChart.isSmoothTransitionGerm_of_isSmoothGerm`**: a germ of transitions with the regularity of Theorem 3.13
  (`GoodData.IsSmoothGerm`) has all the properties used in the proof of Proposition 3.39;
* **`liftedTransitionsSmooth_of_transGerm`**: if the maps of the transition data are germs as in Theorem 3.13, then the
  transitions of every family of lifted good uniformizing families are sc-smooth on the fibres;
* **`liftedTransitionsSmooth_of_thm313`**: this holds for the transition data constructed from Theorem 3.13 and the
  metrizability of the orbit space, and `PolyfoldData.liftedTransitionsSmooth`: for those of the polyfold structure.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {J : AlmostComplexStructure E Q}

open GoodData GoodData.UniformizingDomain

/-! ## 1. The germs in the necks -/

section Neck

variable {α α' : StableMap om m 3 (δ 0)} {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom}
  {o' : NodeOrder α'.dom} {β β' : ℝ → ℝ} {hβ : IsCutoff β} {hβ' : IsCutoff β'}

/-- **The inverse maps in the necks**: a smooth family of isomorphisms is, at every nodal point `x'` with
`a'_{x'} = 0`, a smooth family in polar coordinates as in Theorem 5.1. -/
theorem GoodData.exists_isNeckGerm {T : Type*} [TopologicalSpace T] {N : Set (D.ParSp 0)} {r : T → D.ParSp 0}
    {q : T → D.params o hβ} {q' : T → D'.params o' hβ'} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {θ : D.ParSp 0 → P} (hθ : IsScSmooth (F := ScBanach.const P) N θ)
    {φ : ∀ t, D.𝒟.Glued (gl (q t)).toPlumbing → D'.𝒟.Glued (gl (q' t)).toPlumbing}
    {ψ : ∀ t, D'.𝒟.Glued (gl (q' t)).toPlumbing → D.𝒟.Glued (gl (q t)).toPlumbing} {t₀ : T}
    (h : SmoothIsoAt D.𝒟 D'.𝒟 (fun t => θ (r t)) (fun t => gl (q t)) (fun t => gl (q' t)) φ ψ t₀)
    (hc : ContinuousAt (fun t => θ (r t)) t₀) (x' : nodalPts α'.dom) (hx' : (gl (q' t₀)).toPlumbing.at' x' = 0) :
    ∃ x, IsNeckGerm (X := D.ParSp) N r q q' ψ t₀ x' x := by
  obtain ⟨x, h1, h2, -, O, Ψ, M, S₀, -, k2, k3, k4⟩ := h.symm.exists_polar hc hx' (Δ := 2) (by norm_num)
  refine ⟨x, P, _, _, ‹_›, O, θ, Ψ, M, S₀, hθ, k2, k3, h1, h2, k4.mono fun t ht p hp hp' => ?_⟩
  obtain ⟨-, b2, -, b4⟩ := ht p hp hp'
  refine ⟨b2, ?_⟩
  have n1 : D.A.neckPt x (Ψ (θ (r t), p)) = D.𝒟.pos x (Ψ (θ (r t), p)) := D.isGluingData.neckPt_eq _ _
  have n2 : D'.A.neckPt x' p = D'.𝒟.pos x' p := D'.isGluingData.neckPt_eq _ _
  rw [n1, n2]; exact b4

end Neck

/-! ## 2. The transitions of lifted charts -/

namespace LiftedChart

variable {A A' : LiftedChart om m δ J}

/-- **The regularity of Theorem 3.13 is what is used in Proposition 3.39.** -/
theorem isSmoothTransitionGerm_of_isSmoothGerm {h : A.unif.Trans A'.unif} {F : A.V.Space → A.unif.Trans A'.unif}
    {S : Set A.V.Space} (hF : IsSmoothGerm A.V A'.V F S) (hS : IsOpen S) (hh : (show A.V.Space from h.src) ∈ S)
    (hsrc : ∀ q ∈ S, (F q).src = q) : IsSmoothTransitionGerm h F := by
  have hval : Topology.IsInducing fun x : A.V.Space => x.down.1 :=
    Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
  obtain ⟨N₁, hN₁, hN₁S⟩ := hval.isOpen_iff.1 hS
  have hmS : ∀ q : A.V.Space, q.down.1 ∈ N₁ → q ∈ S := fun q hq => by rw [← hN₁S]; exact hq
  obtain ⟨N, hN, hhN, ⟨f, hf, hfe⟩, P, i1, i2, i3, θ, hθ, hiso⟩ := hF _ hh
  have hW : IsOpen (N ∩ N₁) := hN.inter hN₁
  have hθ' : IsScSmooth (F := ScBanach.const P) (N ∩ N₁) θ := IsScSmooth.of_subset (isScDomain_open hW) inter_subset_left hθ
  refine ⟨N ∩ N₁, hW, ⟨hhN, by rw [← hN₁S] at hh; exact hh⟩, fun q hq => hsrc q (hmS q hq.2),
    ⟨f, IsScSmooth.of_subset (isScDomain_open hW) inter_subset_left hf, fun q hq => hfe q (hmS q hq.2) hq.1⟩,
    ⟨P, i1, i2, i3, θ, hθ', fun q hq => (hiso q (hmS q hq.2) hq.1).lifts'⟩, fun q hq x' hx' => ?_⟩
  refine GoodData.exists_isNeckGerm (r := fun q : A.V.Space => q.down.1) (q := fun q => srcPar (F q))
    (q' := fun q => tgtPar (F q)) hθ' (hiso q (hmS q hq.2) hq.1) ?_ x' hx'
  exact ContinuousAt.comp (g := θ) (f := fun q : A.V.Space => q.down.1)
    ((continuousOn_of_isScSmooth hθ).continuousAt (hN.mem_nhds hq.1)) hval.continuous.continuousAt

end LiftedChart

open LiftedChart

/-! ## 3. The hypothesis of Proposition 3.39 -/

/-- **The transitions of the lifted families are sc-smooth on the fibres**, if the maps of the transition data are
germs as in Theorem 3.13. -/
theorem liftedTransitionsSmooth_of_transGerm (TD : (goodUniformizers om m δ).TransitionData)
    (hTD : ∀ (Ψ Ψ' : (goodUniformizers om m δ).Unif) (h : Ψ.1.Trans Ψ'.1),
      ∃ V, TransGerm (goodUniformizers om m δ) (goodCS om m δ) Ψ Ψ' h V (TD.map Ψ Ψ' h))
    {κ : Type} (A : κ → LiftedChart om m δ J) : LiftedTransitionsSmooth TD A := by
  refine liftedTransitionsSmooth_of_germs TD A fun i j b => ?_
  obtain ⟨S, h1, h2, -, h4, -, h6⟩ := hTD (liftedUnif A i) (liftedUnif A j) b
  exact isSmoothTransitionGerm_of_isSmoothGerm ((goodCS_iff (V := (A i).V) (V' := (A j).V) _ _).1 h6) h1 h2 h4

/-- **Theorem 3.13 implies the sc-smoothness of the transitions of the lifted families** (Proposition 3.39), for the
transition data constructed from Theorem 3.13 and the metrizability of the orbit space. -/
theorem liftedTransitionsSmooth_of_thm313 (H : Thm313 (goodUniformizers om m δ) (goodCS om m δ))
    (hB : (goodUniformizers om m δ).HasClassUniformizers)
    (hM : @TopologicalSpace.MetrizableSpace _ (orbitTop H hB)) {κ : Type} (A : κ → LiftedChart om m δ J) :
    LiftedTransitionsSmooth (transitionDataOfMetrizable H csClosed_good hB hM) A :=
  liftedTransitionsSmooth_of_transGerm _ (fun _ _ h =>
    let ⟨V, _, hV⟩ := transitionDataOfMetrizable_germ H csClosed_good hB hM h; ⟨V, hV⟩) A

/-- The same for the transition data of the polyfold structure on the space of stable maps. -/
theorem PolyfoldData.liftedTransitionsSmooth (D : PolyfoldData (goodUniformizers om m δ) (goodCS om m δ)) {κ : Type}
    (A : κ → LiftedChart om m δ J) : LiftedTransitionsSmooth D.T A :=
  liftedTransitionsSmooth_of_transGerm _ (fun _ _ h => let ⟨V, _, hV⟩ := D.T_germ h; ⟨V, hV⟩) A

end GWMemoir.General
