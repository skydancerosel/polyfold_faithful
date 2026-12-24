import GWMemoir.General.TransitionParameterMap

/-!
# The isomorphisms of stable maps of a transition germ

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 (existence).  Let `T` be the data of
Lemmas 3.14–3.16 for an isomorphism `Φ₀ : α_{q₀} → α'_{q₀'}`.  By Lemma 3.17 the isomorphism of surfaces
`f_{θ(q)} : S_a → S'_{a'}` intertwines the map of `α_q` and the map of `α'_{q'}`, `q' = (a', v', η')(q)`; so it is an
isomorphism of stable maps `α_q → α'_{q'}`.

* `GoodData.exists_stableMapIso`: an isomorphism of the glued surfaces which respects the marked points and the maps;
* **`DomainTransition.exists_isos`**: near `q₀` there are an sc-smooth map `F` with `F(q₀) = q₀'` and isomorphisms
  `α_q → α'_{F(q)}` which cover `f_{θ(q)}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α α' : StableMap om m 3 (δ 0)}
  {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom} {o' : NodeOrder α'.dom}
  {β β' : ℝ → ℝ} {hβ : IsCutoff β} {hβ' : IsCutoff β'}
  {hT : SmallDiskStructure.TorusConstituents α.dom} {hT' : SmallDiskStructure.TorusConstituents α'.dom}

/-- **An isomorphism `S_a → S'_{a'}` of the surfaces of the families of `D` and `D'` which respects the marked points and
the maps of `α_q` and `α'_{q'}`** is an isomorphism `α_q → α'_{q'}`. -/
theorem GoodData.exists_stableMapIso {a : GluingPar (stabSurface α D.stabSet).X} {j : AlmostComplexStructure E2 α.dom.S}
    {hj : D.family.𝒟.AgreesOn j} {b : D'.family.O} {q : D.params o hβ} {q' : D'.params o' hβ'}
    (φ : (D.family.𝒟.glueC a.toPlumbing j hj).Iso (D'.family.surf .exponential b).X) (ha : a = GoodData.gl q)
    (hjs : j = GoodData.str q) (hb : b = GoodData.base q')
    (hm : ∀ i, φ.φ (D.family.𝒟.proj a.toPlumbing (α.dom.marked i)) =
      D'.family.𝒟.proj (D'.family.a b).toPlumbing (α'.dom.marked i))
    (hu : ∀ y ∈ D.𝒟.dom (GoodData.gl q).toPlumbing, ∀ y' ∈ D'.family.𝒟.dom (D'.family.a b).toPlumbing,
      φ.φ (D.family.𝒟.proj a.toPlumbing y) = D'.family.𝒟.proj (D'.family.a b).toPlumbing y' →
        D'.liftMap β' q'.1 y' = D.liftMap β q.1 y) :
    ∃ Φ : StableMap.Iso (GoodData.fam hT q) (GoodData.fam hT' q'), ∀ y y',
      φ.φ (D.family.𝒟.proj a.toPlumbing y) = D'.family.𝒟.proj (D'.family.a b).toPlumbing y' →
        Φ.φ.φ (GoodData.pr hT q y) = GoodData.pr hT' q' y' := by
  subst ha; subst hjs; subst hb
  refine ⟨⟨⟨φ.φ, φ.holo, hm, φ.nodes⟩, fun ζ => ?_⟩, fun y y' h => h⟩
  obtain ⟨y, hy, rfl⟩ := GoodData.exists_pr hT ζ
  obtain ⟨y', hy', e⟩ := GoodData.exists_pr hT' (φ.φ (GoodData.pr hT q y))
  change (GoodData.fam hT' q').u (φ.φ (GoodData.pr hT q y)) = _
  rw [← e, GoodData.fam_u_pr hT' q' hy', GoodData.fam_u_pr hT q hy]
  exact hu y hy y' hy' e.symm

/-- **Memoir Theorem 3.13, the germ of isomorphisms**: near `q₀` there are an sc-smooth map `F` with `F(q₀) = q₀'` and
isomorphisms `α_q → α'_{F(q)}` which cover the isomorphisms `f_{θ(q)}` of Lemma 3.16. -/
theorem DomainTransition.exists_isos {q₀ : D.params o hβ} {q₀' : D'.params o' hβ'}
    {Φ₀ : StableMap.Iso (GoodData.fam hT q₀) (GoodData.fam hT' q₀')} (hin : D'.IsWithinExpRadius)
    (T : DomainTransition hT hT' Φ₀) :
    ∃ (N : Set (D.ParSp 0)) (F : D.ParSp 0 → D'.ParSp 0), IsOpen N ∧ q₀.1 ∈ N ∧ N ⊆ T.N ∧ IsScSmooth N F ∧
      F q₀.1 = q₀'.1 ∧ ∀ q : D.params o hβ, q.1 ∈ N → ∃ q' : D'.params o' hβ', q'.1 = F q.1 ∧
        T.src (T.θ q.1) = GoodData.gl q ∧ T.tgt (T.θ q.1) = GoodData.gl q' ∧
        ∃ Φ : StableMap.Iso (GoodData.fam hT q) (GoodData.fam hT' q'), ∀ y y',
          T.f (T.θ q.1) (D.family.𝒟.proj (T.src (T.θ q.1)).toPlumbing y) =
            D'.family.𝒟.proj (T.tgt (T.θ q.1)).toPlumbing y' →
              Φ.φ.φ (GoodData.pr hT q y) = GoodData.pr hT' q' y' := by
  obtain ⟨N, F, hN, hqN, hNT, hF, hF0, H⟩ := T.exists_transitionMap hin
  refine ⟨N, F, hN, hqN, hNT, hF, hF0, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H q hq
  have hw := T.mapsTo_θ (hNT hq)
  obtain ⟨φ, hφ⟩ := T.iso _ hw
  have hb : T.μ (T.θ q.1) = GoodData.base (⟨F q.1, h1⟩ : D'.params o' hβ') := Subtype.ext h2.symm
  have ha : T.src (T.θ q.1) = GoodData.gl q := Subtype.ext (T.par_θ _ (hNT hq))
  refine ⟨⟨F q.1, h1⟩, rfl, ha, by rw [DomainTransition.tgt, hb]; rfl, ?_⟩
  have hm : ∀ i, φ.φ (D.family.𝒟.proj (T.src (T.θ q.1)).toPlumbing (α.dom.marked i)) =
      D'.family.𝒟.proj (T.tgt (T.θ q.1)).toPlumbing (α'.dom.marked i) := fun i => by
    have e := T.mark _ hw (Sum.inl i)
    rw [T.mark_τ] at e
    exact (hφ _).trans e
  obtain ⟨Φ, hΦ⟩ := GoodData.exists_stableMapIso (hT := hT) (hT' := hT') (q := q) (q' := ⟨F q.1, h1⟩) φ ha
    (T.str_θ _ (hNT hq)) hb hm fun y hy y' hy' e => h3 y hy y' hy' ((hφ _).symm.trans e)
  exact ⟨Φ, fun y y' e => hΦ y y' ((hφ _).trans e)⟩

end GWMemoir.General
