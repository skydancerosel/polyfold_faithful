import GWMemoir.NodeGoodFamily

/-!
# Proposition 3.10 and Theorem 3.13 at the nodal constant map, constant sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definition 3.9,
Propositions 3.10, 3.12, Theorem 3.13, pp. 68–70), Theorems 3.22, 1.6 and 1.10, on the category
`nodeGoodCat` of `GWMemoir.NodeGoodFamily`: the constant stable maps with four marked points on
the glued surfaces `S_a`, `a ∈ B_{1/2}`, of the nodal sphere `twoSpheres`, read against the 2021
book, Definitions 19.1.2–19.1.3, the Properties (19.3), Definition 19.4.1 and Theorems 19.2.2,
19.5.3.

## What is formalized

* **`nodeGood_represents`** (Definition 3.9): for a chart `ψ : Q ≃ V` (`V` complete), every
  cut-off `β` and every `a ∈ B_{1/2}`, the parameter `(a, η ≡ ψ(p) - ψ(q))` lies in the splicing
  core `K` and `nodeGoodObj a p` represents `α_{(a,η)} = (S_a, j(a), M_a, D_a, ⊕_a exp_u(η))`
  (`nodeSa_IsFam`).  So the uniformizer `nodeGoodUnif` is the memoir's good uniformizing family
  centred at the nodal constant map `u ≡ q`, on the constant sections.
* Proved, with no named proposition: **Proposition 3.10** (`nodeGoodU_hasClassUniformizers`),
  **Theorem 3.13** for the core-smoothness `nodeGoodCS` (`nodeGoodU_theorem_3_13`), `CSClosed`,
  `PointFinite`, **Theorem 3.22** and **Theorem 1.6** (second countability) for every transition
  data, tangent-faithfulness and local faithfulness of the actions.
* **`memoir_polyfold_structure_node`**: `memoir_polyfold_structure` applies; the orbit space is
  metrizable, carries (ZHOU), is effective and has its polyfold class.
  `nodeGoodOrbitHomeomorph`: with the natural topology, `Z ≃ₜ B_{1/2} × Q`.
* **`memoir_theorem_1_10_node`**: Theorem 1.10 on this base, the base hypotheses discharged.
* `memoir_polyfold_structure_node_E2`: on `Q = ℝ²` with `ω₀` the category is nonempty and the
  structure holds.

## Readings

* The parameter space is `B_{1/2} × Q`: the gluing parameter of the node and the constant
  sections.  The non-constant sections of the memoir's `O` (3.1) are not in it, so Theorem 3.13
  is proved here for the one family `F(α) = {Ψ}` and the transitions are the units; the
  sc-smoothness of the transition germs between two general good families (Lemma 3.17, smoothness
  part) is not covered.
* Through `a`, the base contains the nodal map (`a = 0`) and the maps from the glued spheres
  `S_a` (`a ≠ 0`).  In the natural topology, which is defined from the uniformizer,
  `|nodeGoodObj a p| → |nodeGoodObj 0 p|` as `a → 0`; this holds by construction and is not a
  convergence statement about glued maps.
* `nodeGood_represents` needs `V` complete: the average `av_a` of the anti-gluing is a Bochner
  integral, which vanishes on an incomplete `V`, and then the constant sections are not in `K`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The family of Definition 3.9 on the constant sections -/

section Represents

variable {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

lemma nodeGood_integral_const (c : V) : ∫ _t : S1, c = c := by
  rw [MeasureTheory.integral_const]
  simp [MeasureTheory.measureReal_def, AddCircle.measure_univ]

/-- **The constant sections lie in the splicing core** `K`: `⊖_a(c, c) = 0`. -/
theorem nodeGood_const_mem_K {β : ℝ → ℝ} {a : ℂ} (ha : ‖a‖ < 1 / 2) (c : V) :
    (a, (fun _ => c : twoSpheres.S → V)) ∈ nodeU_K nodeU_stdDisks β := by
  refine ⟨ha, nodeU_mem_sec_of_continuous _ continuous_const rfl, fun _ => funext fun x => ?_⟩
  have hav : av (glLength a) (nodeU_pair nodeU_stdDisks (fun _ => c : twoSpheres.S → V)) = c := by
    simp only [av, circ, extP, extN, nodeU_pair, Function.comp, nodeGood_integral_const]
    rw [← two_smul ℝ c, smul_smul]
    norm_num
  change -(1 - βa β _ x.1) • (c - av _ _) + βa β _ x.1 • (c - av _ _) = 0
  rw [hav, sub_self, smul_zero, smul_zero, add_zero]

/-- **`nodeGoodObj a p` represents `α_{(a,η)}` for the constant section `η ≡ ψ(p) - ψ(q)`**
(Definition 3.9 at the nodal constant map `u ≡ q`): `(a, η) ∈ K`, and the glued map
`⊕_a exp_u(η)` on `S_a` (or `exp_u(η)` on `twoSpheres` for `a = 0`) is the constant map `p`. -/
theorem nodeGood_represents {β : ℝ → ℝ} (ψ : Q ≃ V) (q : Q) (a : nodeGoodBall) (p : Q) :
    ((a : ℂ), (fun _ => ψ p - ψ q : twoSpheres.S → V)) ∈ nodeU_K nodeU_stdDisks β ∧
      nodeSa_IsFam ψ q β (nodeGoodObj om k δ a p) a (nodeGood_norm_lt a)
        (fun _ => ψ p - ψ q) := by
  refine ⟨nodeGood_const_mem_K (nodeGood_norm_lt a) _, ?_⟩
  unfold nodeSa_IsFam
  split_ifs with h0
  · exact ⟨nodeGoodDom_zero h0, fun _ => (nodeU_exp_log ψ q p).symm⟩
  · refine ⟨nodeGoodDom_ne h0, fun z => ?_⟩
    rcases z with z | z
    · exact (nodeU_exp_log ψ q p).symm
    · rw [memoir_glued_neck_node]
      change p = nodeU_exp ψ q (βa β _ z.1.1 • (ψ p - ψ q) + (1 - βa β _ z.1.1) • (ψ p - ψ q))
      rw [← add_smul, add_sub_cancel, one_smul, nodeU_exp_log]

end Represents

/-! ## 2. Theorem 3.13 -/

section Core

variable [T2Space Q] [ParacompactSpace Q] [SecondCountableTopology Q]
variable {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ}

/-- **`CSClosed` on this family**: core-smoothness is closed under the operations on germs. -/
theorem nodeGoodU_csClosed : CSClosed (nodeGoodU om k δ) (nodeGoodCS om k δ) where
  hat _ _ := nodeGoodCS_iff.2 isOpen_univ
  transl _ _ _ _ _ h := nodeGoodCS_iff.2 (nodeGoodCS_iff.1 h)
  inv _ _ _ _ _ _ _ _ hd := nodeGoodCS_iff.2 hd.isOpen_target
  comp _ _ _ _ _ _ _ _ _ _ h1 h1' _ _ hc := nodeGoodCS_iff.2 (hc.isOpen_inter_preimage h1 h1')

/-- **Memoir Theorem 3.13 on this family** (p. 70): every `h ∈ M(Ψ, Ψ')` extends to a
core-smooth transition germ, unique near `s(h)`. -/
theorem nodeGoodU_theorem_3_13 : Theorem_3_13 (nodeGoodU om k δ) (nodeGoodCS om k δ) := by
  intro Ψ Ψ' h
  have e : Ψ' = Ψ := Subtype.ext ((nodeGoodU_unif_eq Ψ').trans (nodeGoodU_unif_eq Ψ).symm)
  subst e
  refine ⟨⟨univ, fun q => Ψ'.1.hat (1, q), ?_⟩, fun V₁ Φ₁ V₂ Φ₂ g₁ g₂ => ?_⟩
  · have hh : Ψ'.1.hat (1, h.src) = h := nodeGood_trans_eq_of_src rfl
    have := hatGerm nodeGoodU_csClosed Ψ' 1 h.src
    rw [hh] at this
    exact this
  · exact ⟨V₁ ∩ V₂, g₁.1.inter g₂.1, ⟨g₁.2.1, g₂.2.1⟩, subset_rfl, fun q hq =>
      nodeGood_trans_eq_of_src ((g₁.2.2.2.1 q hq.1).trans (g₂.2.2.2.1 q hq.2).symm)⟩

/-- **The family `F(α) = {Ψ}` is point-finite.** -/
theorem nodeGoodU_pointFinite : PointFinite (nodeGoodU om k δ) := fun Ψ _ =>
  (Set.finite_singleton Ψ).subset fun Ψ' _ => mem_singleton_iff.2
    (Subtype.ext ((nodeGoodU_unif_eq Ψ').trans (nodeGoodU_unif_eq Ψ).symm))

end Core

/-! ## 3. Theorems 3.22 and 1.6, and the polyfold structure on `Z` -/

section Structure

variable {om : SymplecticForm E Q} {k : ℕ} {δ : ℝ}
variable [T2Space Q] [ParacompactSpace Q] [SecondCountableTopology Q] [Nonempty Q]
variable (T : (nodeGoodU om k δ).TransitionData)

/-- The natural topology `T` of `Z` (Definition 19.2.1) for the transition data `T`. -/
abbrev nodeGoodTop : TopologicalSpace (nodeGoodCat om k δ).OrbitSpace :=
  (basicOf (nodeGoodU om k δ) T).natTop (nodeGoodU_hasClassUniformizers om k δ)

theorem continuous_nodeGoodπ :
    Continuous[_, nodeGoodTop T] fun x : (nodeGoodUnif om k δ).O =>
      (nodeGoodCat om k δ).π ((nodeGoodUnif om k δ).obj x) :=
  (basicOf (nodeGoodU om k δ) T).continuous_π_obj (nodeGoodU_hasClassUniformizers om k δ)
    (α := nodeGoodObjC nodeGoodBall0 (Classical.arbitrary Q)) (mem_singleton _)

theorem surjective_nodeGoodπ :
    Surjective fun x : (nodeGoodUnif om k δ).O =>
      (nodeGoodCat om k δ).π ((nodeGoodUnif om k δ).obj x) := by
  intro z
  obtain ⟨a, rfl⟩ := (nodeGoodCat om k δ).toGroupoidStr.surjective_π z
  obtain ⟨x, hx⟩ := nodeGoodUnif_surjective a
  exact ⟨x, congrArg (nodeGoodCat om k δ).π hx⟩

theorem injective_nodeGoodπ :
    Injective fun x : (nodeGoodUnif om k δ).O =>
      (nodeGoodCat om k δ).π ((nodeGoodUnif om k δ).obj x) := by
  intro o o' h
  obtain ⟨φ, hs, ht⟩ := (GroupoidStr.π_eq_π_iff _).1 h
  have h1 := nodeGoodCat_src_eq_tgt φ
  rw [hs, ht] at h1
  exact ULift.ext _ _ (nodeGoodObjC_injective h1)

/-- **With the natural topology, `Z ≃ₜ B_{1/2} × Q`**: `(a, p) ↦ |nodeGoodObj a p|` is a
continuous open bijection (Theorem 19.2.2 (2)). -/
def nodeGoodOrbitHomeomorph :
    @Homeomorph (nodeGoodBall × Q) (nodeGoodCat om k δ).OrbitSpace _ (nodeGoodTop T) :=
  let _ := nodeGoodTop T
  Homeomorph.ulift.symm.trans
    ((Equiv.ofBijective _ ⟨injective_nodeGoodπ, surjective_nodeGoodπ⟩).toHomeomorphOfContinuousOpen
      (continuous_nodeGoodπ T) fun _ hV =>
        (basicOf (nodeGoodU om k δ) T).theorem_19_2_2_two (nodeGoodU_hasClassUniformizers om k δ)
          (α := nodeGoodObjC nodeGoodBall0 (Classical.arbitrary Q)) (mem_singleton _) hV)

theorem nodeGoodOrbitHomeomorph_apply (x : nodeGoodBall × Q) :
    nodeGoodOrbitHomeomorph T x = (nodeGoodCat om k δ).π (nodeGoodObjC x.1 x.2) := rfl

/-- `Z` is metrizable: `|Ψ|` is onto (2021 Theorem 19.2.2 (3)). -/
theorem nodeGoodU_metrizable : @TopologicalSpace.MetrizableSpace _ (nodeGoodTop T) :=
  (basicOf (nodeGoodU om k δ) T).metrizableSpace_natTop_of_surjective
    (nodeGoodU_hasClassUniformizers om k δ)
    (α := nodeGoodObjC nodeGoodBall0 (Classical.arbitrary Q))
    (Ψ := nodeGoodUnif om k δ) (mem_singleton _) surjective_nodeGoodπ

/-- **Memoir Theorem 3.22 on this family** (properness (v1) of Definition 19.4.1), for every
transition data: from the metrizability of `Z` (Propositions 19.4.7 and 19.4.2). -/
theorem nodeGoodU_theorem_3_22 : Theorem_3_22 (nodeGoodU om k δ) T :=
  ((basicOf (nodeGoodU om k δ) T).proposition_19_4_2_one_iff_two
      (nodeGoodU_hasClassUniformizers om k δ)).2
    (((basicOf (nodeGoodU om k δ) T).proposition_19_4_7
      (nodeGoodU_hasClassUniformizers om k δ)).1 (nodeGoodU_metrizable T)).1

/-- **Memoir Theorem 1.6, second countability, on this family**, for every transition data:
`Z` is the continuous image of the separable `B_{1/2} × Q`, and metrizable. -/
theorem nodeGoodU_theorem_1_6_sc :
    Theorem_1_6_sc (nodeGoodU om k δ) T (nodeGoodU_hasClassUniformizers om k δ) := by
  let _ := nodeGoodTop T
  have := nodeGoodU_metrizable T
  have : TopologicalSpace.SeparableSpace (nodeGoodUnif om k δ).O :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (ULift.{1} (nodeGoodBall × Q)))
  have : TopologicalSpace.SeparableSpace (nodeGoodCat om k δ).OrbitSpace :=
    surjective_nodeGoodπ.denseRange.separableSpace (continuous_nodeGoodπ T)
  let _ := TopologicalSpace.pseudoMetrizableSpaceUniformity (nodeGoodCat om k δ).OrbitSpace
  have := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated
    (nodeGoodCat om k δ).OrbitSpace
  exact UniformSpace.secondCountable_of_separable _

/-- The actions are tangent-faithful at every smooth point (`G = {1}`). -/
theorem nodeGoodU_tangentFaithful : ∀ (α : (nodeGoodCat om k δ).Obj),
    ∀ Ψ ∈ (nodeGoodU om k δ).F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := by
  intro α Ψ hΨ y g _ _
  obtain rfl := mem_singleton_iff.1 hΨ
  exact Subsingleton.elim (α := PUnit.{2}) _ _

/-- The actions are locally faithful (`G = {1}`). -/
theorem nodeGoodU_locallyFaithful : ∀ (α : (nodeGoodCat om k δ).Obj),
    ∀ Ψ ∈ (nodeGoodU om k δ).F α, IsLocallyFaithful Ψ := by
  intro α Ψ hΨ g _ _
  obtain rfl := mem_singleton_iff.1 hΨ
  exact Subsingleton.elim (α := PUnit.{2}) _ _

variable (om k δ) in
/-- The transition data of Theorem 3.13 on this family (`reduction_3_13`). -/
abbrev nodeGoodT : (nodeGoodU om k δ).TransitionData :=
  gwTransitionData nodeGoodU_theorem_3_13 nodeGoodU_csClosed nodeGoodU_pointFinite

variable (om k δ) in
/-- **The polyfold structure of `Z` on the constant maps from the glued surfaces `S_a` of the
nodal sphere**, with no named proposition (memoir Theorem 1.6 through
`memoir_polyfold_structure`): Proposition 3.10, Theorem 3.13 for the core-smoothness
`nodeGoodCS`, `CSClosed`, `PointFinite`, Theorems 3.22 and 1.6 (second countability), and the
faithfulness of the actions hold, and `Z` is metrizable, with (ZHOU), effective, with its
polyfold class.

The parameter space is `B_{1/2} × Q` (gluing parameter and constant sections): the statement
checks the wiring of the named propositions with a node and a Deligne–Mumford parameter, not the
analysis of the non-constant sections. -/
theorem memoir_polyfold_structure_node :
    ∃ (hm : @TopologicalSpace.MetrizableSpace (nodeGoodCat om k δ).OrbitSpace
        ((basicOf (nodeGoodU om k δ) (nodeGoodT om k δ)).natTop
          (nodeGoodU_hasClassUniformizers om k δ))),
      (basicOf (nodeGoodU om k δ) (nodeGoodT om k δ)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
        Nonempty (PolyfoldClass ((basicOf (nodeGoodU om k δ) (nodeGoodT om k δ)).toGCTOfMetrizable
          (nodeGoodU_hasClassUniformizers om k δ) hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure (nodeGoodU_hasClassUniformizers om k δ) nodeGoodU_theorem_3_13
    nodeGoodU_csClosed nodeGoodU_pointFinite (nodeGoodU_theorem_3_22 _)
    (nodeGoodU_theorem_1_6_sc _) nodeGoodU_tangentFaithful nodeGoodU_locallyFaithful

end Structure

/-! ## 4. Theorem 1.10 -/

section Bundle

open Polyfold.GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable [T2Space Q] [ParacompactSpace Q] [SecondCountableTopology Q] [Nonempty Q]
variable (om : SymplecticForm E Q) (k : ℕ) (δ : ℝ)

/-- The GCT `Z` of this family (Theorem 19.5.3 (1)), from `nodeGoodU`. -/
abbrev nodeGoodGCT : GCT.{1} :=
  gwGCT (nodeGoodU_hasClassUniformizers om k δ) nodeGoodU_theorem_3_13 nodeGoodU_csClosed
    nodeGoodU_pointFinite (nodeGoodU_theorem_3_22 _) (nodeGoodU_theorem_1_6_sc _)

/-- The polyfold construction of `Z` on this family (Theorem 19.5.3 (2)). -/
abbrev nodeGoodPC : (nodeGoodGCT om k δ).PolyfoldConstruction :=
  gwPolyfoldConstruction (nodeGoodU_hasClassUniformizers om k δ) nodeGoodU_theorem_3_13
    nodeGoodU_csClosed nodeGoodU_pointFinite (nodeGoodU_theorem_3_22 _)
    (nodeGoodU_theorem_1_6_sc _)

variable {om k δ}

/-- **Memoir Theorem 1.10 on the constant maps from the glued surfaces of the nodal sphere**
(p. 7; 2021 Definitions 17.7.4, 16.3.1): Proposition 3.10, Theorems 3.13, 3.22, 1.6 and the
faithfulness of the actions hold, so for every vector bundle GCT `V` over `Z` with strong bundle
uniformizers satisfying Proposition 3.39 and `HasBundleUniformizers`, there is the strong
polyfold bundle `W → Z` of the book, the same for every covering family. -/
theorem memoir_theorem_1_10_node {V : (nodeGoodGCT om k δ).VectorBundle}
    (Fb : V.StrongBundleUniformizerConstruction (nodeGoodPC om k δ)) (h339 : Proposition_3_39 Fb)
    (hF : HasBundleUniformizers Fb) :
    ∃ (hZ : (nodeGoodPC om k δ).IsZhou) (W : StrongPolyfoldBundle V.proj.orbitMap),
      W.polyfold = (nodeGoodPC om k δ).polyfoldClass hZ ∧
      ∀ c : (ofProposition_3_39 Fb h339).BundleCoveringFamily,
        W = bundleOf hZ (isEffective_toPolyfoldConstruction _ nodeGoodU_locallyFaithful) _ c :=
  memoir_theorem_1_10 nodeGoodU_tangentFaithful nodeGoodU_locallyFaithful Fb h339 hF.onClasses

end Bundle

/-- **Witness on `Q = ℝ²`** with `ω₀ = dx ∧ dy`: the category of the constant maps on the
`S_a` is nonempty, contains the nodal map (`a = 0`) and a glued one (`a ≠ 0`), and
`memoir_polyfold_structure_node` applies, with no named proposition. -/
theorem memoir_polyfold_structure_node_E2 (k : ℕ) (δ : ℝ) :
    (nodeGoodObjC (om := omE2) (k := k) (δ := δ) nodeGoodBall0 0).1.dom = twoSpheres ∧
    (∃ a : nodeGoodBall, (a : ℂ) ≠ 0) ∧
    ∃ (hm : @TopologicalSpace.MetrizableSpace (nodeGoodCat omE2 k δ).OrbitSpace
        ((basicOf (nodeGoodU omE2 k δ) (nodeGoodT omE2 k δ)).natTop
          (nodeGoodU_hasClassUniformizers omE2 k δ))),
      (basicOf (nodeGoodU omE2 k δ) (nodeGoodT omE2 k δ)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
        Nonempty (PolyfoldClass ((basicOf (nodeGoodU omE2 k δ)
          (nodeGoodT omE2 k δ)).toGCTOfMetrizable (nodeGoodU_hasClassUniformizers omE2 k δ)
            hm).toGroupoidStr.OrbitSpace) :=
  ⟨nodeGoodDom_zero rfl, ⟨⟨1 / 4, by simp [nodeGoodBall]; norm_num⟩, by norm_num⟩,
    memoir_polyfold_structure_node omE2 k δ⟩

end GWMemoir
