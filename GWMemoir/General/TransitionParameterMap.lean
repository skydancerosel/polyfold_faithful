import GWMemoir.General.TransitionPullbackNeck

/-!
# The parameters `(a', v', η')(q)` of a transition

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 and the proof of Theorem 3.13.

Let `T` be the data of Lemmas 3.14–3.16 for an isomorphism `Φ₀ : α_{q₀} → α'_{q₀'}`: isomorphisms `f_{θ(q)}` from `S_a` to
the surfaces with the parameters `(a', v')(θ(q))` of the good family at `α'`, for `q = (a, v, η)` near `q₀`.  There is
a section `η'(q)` with `π_{a'} η' = η'` and

  `⊕_{a'} exp_{u'}(η'(q)) ∘ f_{θ(q)} = ⊕_a exp_u(η)`,

and `q ↦ η'(q)` is sc-smooth.

## Main results

* `DomainTransition.exists_isMapFamily`: the maps `V_q = (⊕_a exp_u(η)) ∘ f_{θ(q)}⁻¹` satisfy the hypotheses of the abstract
  form of Lemma 3.17 (`GoodData.exists_params_of_mapFamily`), for every sc-smooth family of parameters `q`;
* `DomainTransition.pullMap_slice`: `V_q(z) ∈ M'_{u'(z)}` for `z ∈ Σ'`;
* `DomainTransition.exists_family_params`: Lemma 3.17 along an sc-smooth family `x ↦ q(x)`;
* **`DomainTransition.exists_transitionMap`** (Lemma 3.17): the sc-smooth map `q ↦ (a', v', η')(q)` near `q₀`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir.General

open HolAtlas SmallDiskStructure NearSec

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α α' : StableMap om m 3 (δ 0)}

namespace DomainTransition

open GoodData

variable {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom} {o' : NodeOrder α'.dom}
  {β β' : ℝ → ℝ} {hβ : IsCutoff β} {hβ' : IsCutoff β'}
  {hT : SmallDiskStructure.TorusConstituents α.dom} {hT' : SmallDiskStructure.TorusConstituents α'.dom}
  {q₀ : D.params o hβ} {q₀' : D'.params o' hβ'}
  {Φ₀ : StableMap.Iso (GoodData.fam hT q₀) (GoodData.fam hT' q₀')} {T : DomainTransition hT hT' Φ₀}
  {g : ∀ w, D'.family.𝒟.Glued (T.tgt w).toPlumbing → D.family.𝒟.Glued (T.src w).toPlumbing}

/-! ## 1. The conditions of Lemma 3.17 -/

section Family

variable {X : ScBanach} {N : Set (X 0)} {x₀ : X 0} {q : X 0 → D.params o hβ}

/-- The parameters `(a', v')` depend sc-smoothly on `q`. -/
lemma isScSmooth_μ (hN : IsOpen N) (hq : IsScSmooth N fun z => (q z).1) (hqN : ∀ z ∈ N, (q z).1 ∈ T.N) :
    IsScSmooth (F := ScBanach.const D'.family.Param) N fun z => (T.μ (T.θ (q z).1)).1 := by
  have hdm := isScDomain_open (X := X) hN
  have : FiniteDimensional ℝ ((ScBanach.const D'.family.Param) 0) :=
    inferInstanceAs (FiniteDimensional ℝ D'.family.Param)
  have h1 : IsScSmooth (E := ScBanach.const T.B) (F := ScBanach.const D'.family.Param) T.W fun w => (T.μ w).1 :=
    isScSmooth_of_contDiffOn_const_finiteDim (F := ScBanach.const D'.family.Param)
      (isScDomain_open (X := ScBanach.const T.B) T.isOpen_W)
      fun w hw => (T.smooth_μ w hw).contDiffWithinAt
  exact IsScSmooth.comp hdm (isScDomain_open (X := ScBanach.const T.B) T.isOpen_W) h1
    (IsScSmooth.comp hdm (isScDomain_open T.isOpen_N) T.smooth_θ hq hqN) fun z hz => T.mapsTo_θ (hqN z hz)

/-- **At the points `z ∈ Σ'`** the maps `V_q` take values in the slices. -/
lemma pullMap_slice (hg : T.IsInverse g) {q : D.params o hβ} (hq : q.1 ∈ T.N) {z : α'.dom.S} (hz : z ∈ D'.stabSet) :
    T.pullMap g q.1 z ∈ D'.T.slice (α'.u z) := by
  have hw := T.mapsTo_θ hq
  have h1 := T.mark _ hw (Sum.inr ⟨z, hz⟩)
  have h2 : g (T.θ q.1) (D'.family.𝒟.proj (T.tgt (T.θ q.1)).toPlumbing z) =
      D.family.𝒟.proj (T.src (T.θ q.1)).toPlumbing ((T.τ (T.θ q.1)).2.2 (Sum.inr ⟨z, hz⟩)) :=
    (congrArg (g (T.θ q.1)) h1.symm).trans ((hg _ hw).1 _)
  have h3 : (T.τ (T.θ q.1)).2.2 (Sum.inr ⟨z, hz⟩) ∈ D.𝒟.dom (gl q).toPlumbing := by
    rw [← src_θ T hq]; exact T.dom_τ _ hw _
  rw [pullMap_eq hq h3 h2]
  exact T.slice_θ _ hq ⟨z, hz⟩

/-- **The maps `V_q` are a family as in Lemma 3.17.** -/
theorem exists_isMapFamily (hg : T.IsInverse g) (hN : IsOpen N) (hx₀ : x₀ ∈ N) (hq : IsScSmooth N fun z => (q z).1)
    (hqN : ∀ z ∈ N, (q z).1 ∈ T.N) (hq₀ : q x₀ = q₀) :
    ∃ N₁ ⊆ N, ∃ γ : X 0 → nodalPts α'.dom → E,
      IsMapFamily D'.𝒟 D'.A D'.centre.pos.le D'.centre.mono N₁ x₀ (fun z => D'.parGl (T.μ (T.θ (q z).1)))
        (fun z => T.pullMap g (q z).1) γ := by
  classical
  have hdN := isScDomain_open (X := X) hN
  set a : X 0 → GluingPar α'.dom := fun z => D'.parGl (T.μ (T.θ (q z).1)) with ha
  have ha₀ : a x₀ = gl q₀' := by
    rw [ha]; change D'.parGl (T.μ (T.θ (q x₀).1)) = _
    rw [hq₀, T.μ_zero]; rfl
  have hu' : ∀ x y, s(x, y) ∈ α'.dom.nodes → α'.u x = α'.u y := D'.centre.matching
  -- the nodal points
  have hnod : ∀ x' : nodalPts α'.dom, (a x₀).toPlumbing.at' x' = 0 → ∃ x : nodalPts α.dom,
      NodeAt g (q x₀) x' x ∧ NodeAt g (q x₀) (partner x') (partner x) := fun x' h => by
    obtain ⟨x, h1, h2, -⟩ := exists_node hg (hqN x₀ hx₀) x' h
    exact ⟨x, h1, h2⟩
  choose ν hν hν' using hnod
  let γ : X 0 → nodalPts α'.dom → E := fun z x' => if h : (a x₀).toPlumbing.at' x' = 0 then
    D'.A.neckQ x' (expMap D.L α.u (D.secOf (q z).1) (ν x' h).1) else 0
  have hγ : ∀ z x' (h : (a x₀).toPlumbing.at' x' = 0), γ z x' =
      D'.A.neckQ x' (expMap D.L α.u (D.secOf (q z).1) (ν x' h).1) := fun z x' h => dif_pos h
  have hγ0 : ∀ z x', (a x₀).toPlumbing.at' x' ≠ 0 → γ z x' = 0 := fun z x' h => dif_neg h
  -- the necks
  have hneck : ∀ x' : nodalPts α'.dom, ∃ N₁ : Set (X 0), IsOpen N₁ ∧ x₀ ∈ N₁ ∧ N₁ ⊆ N ∧
      IsScSmooth (F := ScBanach.const E) N₁ (fun z => γ z x') ∧ ((a x₀).toPlumbing.at' x' = 0 →
      ∃ T₁ : ℝ, 1 ≤ T₁ ∧ ∃ H : X 0 → ℝ × ℝ → E, IsScCyl δ D'.centre.pos.le D'.centre.mono 3 N₁ H ∧ ∀ z ∈ N₁,
        (∀ p : ℝ × ℝ, T₁ < p.1 → ((a z).toPlumbing.at' x' ≠ 0 → p.1 < radius ((a z).toPlumbing.at' x') / 2 + 2) →
          T.pullMap g (q z).1 (D'.A.neckPt x' p) ∈ (D'.A.neckQ x').source ∧
          D'.A.neckQ x' (T.pullMap g (q z).1 (D'.A.neckPt x' p)) = γ z x' + H z p) ∧
        ((a z).toPlumbing.at' x' = 0 → T.pullMap g (q z).1 x' ∈ (D'.A.neckQ x').source ∧
          D'.A.neckQ x' (T.pullMap g (q z).1 x') = γ z x')) := fun x' => by
    by_cases h : (a x₀).toPlumbing.at' x' = 0
    · have hs : expMap D.L α.u (D.secOf (q x₀).1) (ν x' h).1 ∈ (D'.A.neckQ x').source := by
        rw [← (hν x' h).pullMap (hqN x₀ hx₀)]
        have h1 : x'.1 ∈ D'.𝒟.dom (gl q₀').toPlumbing := (nodal_mem_dom_iff x').2 (by rw [← ha₀]; exact h)
        have h2 := pullMap_zero hg (T := T) h1
        have e : T.pullMap g (q x₀).1 x'.1 = T.pullMap g q₀.1 x'.1 :=
          congrArg (fun p : D.params o hβ => T.pullMap g p.1 x'.1) hq₀
        rw [e, h2]
        exact (chart_liftMap q₀' (self_mem_disk x' one_pos) h1).1
      obtain ⟨N₁, h1, h2, h3, h4, h5⟩ := exists_pullMap_neck hg hN hx₀ hq hqN (hν x' h) h hs
      have e : (fun z => γ z x') = fun z => D'.A.neckQ x' (expMap D.L α.u (D.secOf (q z).1) (ν x' h).1) :=
        funext fun z => hγ z x' h
      refine ⟨N₁, h1, h2, h3, by rw [e]; exact h4, fun _ => ?_⟩
      simp only [hγ _ x' h]
      exact h5
    · refine ⟨N, hN, hx₀, Subset.rfl, ?_, fun h1 => absurd h1 h⟩
      have e : (fun z => γ z x') = fun _ => 0 := funext fun z => hγ0 z x' h
      rw [e]; exact isScSmooth_const_val hdN 0
  choose N₁ hN₁ hx₁ hN₁s hγs hN₁n using hneck
  have hfin : Finite (nodalPts α'.dom) := (finite_nodalPts α'.dom).to_subtype
  set N₂ := N ∩ ⋂ x', N₁ x' with hN₂
  have hN₂o : IsOpen N₂ := hN.inter (isOpen_iInter_of_finite hN₁)
  have hd₂ := isScDomain_open (X := X) hN₂o
  have hsub : ∀ x', N₂ ⊆ N₁ x' := fun x' z hz => mem_iInter.1 hz.2 x'
  refine ⟨N₂, inter_subset_left, γ, ?_⟩
  exact {
    isOpen := hN₂o
    mem := ⟨hx₀, mem_iInter.2 hx₁⟩
    smooth_a := isScSmooth_clm_comp hd₂ (ContinuousLinearMap.fst ℝ (α'.dom.nodes → ℂ) D'.family.𝔡.E)
      (IsScSmooth.of_subset hd₂ inter_subset_left (isScSmooth_μ hN hq hqN))
    smooth_γ := fun x' => IsScSmooth.of_subset hd₂ (hsub x') (hγs x')
    cont := fun z hz y hy => continuousAt_pullMap hg (hqN z hz.1) hy
    rel := fun z hz y p p' h =>
      congrArg (fun ζ => T.srcMap (q z).1 (g (T.θ (q z).1) ζ)) (RelAt.proj_eq (𝒟 := D'.𝒟) h)
    node := fun z hz y h => by
      obtain ⟨x, h1, h2, -⟩ := exists_node hg (hqN z hz.1) y h
      rw [h1.pullMap (hqN z hz.1), h2.pullMap (hqN z hz.1), expMap_partner]
    partner := fun z hz y => by
      by_cases h : (a x₀).toPlumbing.at' y = 0
      · have h' : (a x₀).toPlumbing.at' (partner y) = 0 := by rw [PlumbingPar.at_partner]; exact h
        rw [hγ z y h, hγ z _ h', NodeAt.unique (hqN x₀ hx₀) (hν _ h') (hν' y h), expMap_partner,
          (neckQ_partner (A := D'.A) hu' y).2]
      · rw [hγ0 z y h, hγ0 z _ (by rw [PlumbingPar.at_partner]; exact h)]
    loc := fun y hy hn => surfScAt_pullMap hg hN hx₀ hq hqN hy hn
    neck := fun y h => by
      obtain ⟨T₁, h1, H, h2, h3⟩ := hN₁n y h
      exact ⟨T₁, h1, H, h2.restrict hd₂ (hsub y), fun z hz => h3 z (hsub y hz)⟩ }

/-- **Lemma 3.17 along an sc-smooth family** `x ↦ q(x)`. -/
theorem exists_family_params (hin : D'.IsWithinExpRadius) (hg : T.IsInverse g) (hN : IsOpen N) (hx₀ : x₀ ∈ N)
    (hq : IsScSmooth N fun z => (q z).1) (hqN : ∀ z ∈ N, (q z).1 ∈ T.N) (hq₀ : q x₀ = q₀) :
    ∃ (N₁ : Set (X 0)) (F : X 0 → D'.ParSp 0), IsOpen N₁ ∧ x₀ ∈ N₁ ∧ N₁ ⊆ N ∧ IsScSmooth N₁ F ∧ F x₀ = q₀'.1 ∧
      ∀ x ∈ N₁, F x ∈ D'.params o' hβ' ∧ D'.surfPar (F x) = (T.μ (T.θ (q x).1)).1 ∧
        ∀ y ∈ D'.family.𝒟.dom (T.tgt (T.θ (q x).1)).toPlumbing, D'.liftMap β' (F x) y = T.pullMap g (q x).1 y := by
  obtain ⟨N₂, hN₂, γ, hF⟩ := exists_isMapFamily hg hN hx₀ hq hqN hq₀
  have hd₂ := isScDomain_open (X := X) hF.isOpen
  obtain ⟨N₁, F, h1, h2, h3, h4, h5, h6⟩ := D'.exists_params_of_mapFamily o' hβ' hin (q₀ := q₀')
    (by rw [hq₀]; exact T.μ_zero)
    (isScSmooth_clm_comp hd₂ (ContinuousLinearMap.snd ℝ (α'.dom.nodes → ℂ) D'.family.𝔡.E)
      (IsScSmooth.of_subset hd₂ hN₂ (isScSmooth_μ hN hq hqN))) hF
    (fun y hy => by rw [hq₀]; exact (pullMap_zero hg hy).symm)
    (fun x hx z hz => pullMap_slice hg (hqN x (hN₂ hx)) hz)
  exact ⟨N₁, F, h1, h2, h3.trans hN₂, h4, h5, h6⟩

end Family

/-! ## 2. Lemma 3.17 -/

/-- **Memoir Lemma 3.17.**  Near `q₀` there is an sc-smooth map `q ↦ F(q) = (a', v', η')(q)` with `F(q₀) = q₀'`, such that
`(a', v')(q)` are the parameters of the surface `S'_{a'}` on which `f_{θ(q)} : S_a → S'_{a'}` takes values, and the maps
`f_{θ(q)}` intertwine `⊕_a exp_u(η)` and `⊕_{a'} exp_{u'}(η'(q))`. -/
theorem exists_transitionMap (hin : D'.IsWithinExpRadius) (T : DomainTransition hT hT' Φ₀) :
    ∃ (N : Set (D.ParSp 0)) (F : D.ParSp 0 → D'.ParSp 0), IsOpen N ∧ q₀.1 ∈ N ∧ N ⊆ T.N ∧ IsScSmooth N F ∧
      F q₀.1 = q₀'.1 ∧ ∀ q : D.params o hβ, q.1 ∈ N → F q.1 ∈ D'.params o' hβ' ∧
        D'.surfPar (F q.1) = (T.μ (T.θ q.1)).1 ∧ ∀ y ∈ D.𝒟.dom (GoodData.gl q).toPlumbing,
          ∀ y' ∈ D'.family.𝒟.dom (T.tgt (T.θ q.1)).toPlumbing,
            T.f (T.θ q.1) (D.family.𝒟.proj (T.src (T.θ q.1)).toPlumbing y) =
              D'.family.𝒟.proj (T.tgt (T.θ q.1)).toPlumbing y' → D'.liftMap β' (F q.1) y' = D.liftMap β q.1 y := by
  classical
  obtain ⟨g, hg⟩ := T.exists_inverse
  -- the retraction onto the set of parameters
  obtain ⟨R, hR⟩ : IsScRetract D.ParSp (univ ×ˢ univ) (D.params o hβ) :=
    isScRetract_core_inter_prod _ D.isOpen_parOpen
  have hmem : ∀ p ∈ R.U, R p ∈ D.params o hβ := fun p hp => by
    rw [← hR]; exact mem_image_of_mem _ hp
  have hfix : ∀ q : D.params o hβ, q.1 ∈ R.U ∧ R q.1 = q.1 := fun q => by
    obtain ⟨p, hp, e⟩ : q.1 ∈ R.retract := (Set.ext_iff.1 hR q.1).2 q.2
    rw [← e]; exact ⟨R.mapsTo hp, R.idem p hp⟩
  have hU : IsOpen R.U := by
    obtain ⟨O, hO, e⟩ := R.relOpen.relOpen
    rw [e]; exact hO.inter (isOpen_univ.prod isOpen_univ)
  let r : D.ParSp 0 → D.params o hβ := fun p => if h : p ∈ R.U then ⟨R p, hmem p h⟩ else q₀
  have hr : ∀ p ∈ R.U, (r p).1 = R p := fun p hp => by simp only [r, dif_pos hp]
  have hrq : ∀ q : D.params o hβ, r q.1 = q := fun q => Subtype.ext ((hr _ (hfix q).1).trans (hfix q).2)
  have hdU := isScDomain_open (X := D.ParSp) hU
  have hrs : IsScSmooth R.U fun p => (r p).1 := IsScSmooth.congr hdU (fun p hp => (hr p hp).symm) R.isScSmooth
  have hN₀ : IsOpen (R.U ∩ (fun p => (r p).1) ⁻¹' T.N) :=
    (continuousOn_of_isScSmooth hrs).isOpen_inter_preimage hU T.isOpen_N
  obtain ⟨N, F, h1, h2, h3, h4, h5, h6⟩ := exists_family_params (T := T) (x₀ := q₀.1) (q := r) hin hg hN₀
    ⟨(hfix q₀).1, by rw [mem_preimage, hrq]; exact T.mem_N⟩
    (IsScSmooth.of_subset (isScDomain_open hN₀) inter_subset_left hrs) (fun z hz => hz.2) (hrq q₀)
  refine ⟨N ∩ T.N, F, h1.inter T.isOpen_N, ⟨h2, T.mem_N⟩, inter_subset_right,
    IsScSmooth.of_subset (isScDomain_open (h1.inter T.isOpen_N)) inter_subset_left h4, h5, fun q hq => ?_⟩
  obtain ⟨k1, k2, k3⟩ := h6 _ hq.1
  rw [hrq] at k2 k3
  refine ⟨k1, k2, fun y hy y' hy' e => ?_⟩
  rw [k3 y' hy']
  exact pullMap_eq hq.2 hy ((congrArg (g (T.θ q.1)) e.symm).trans ((hg _ (T.mapsTo_θ hq.2)).1 _))

end DomainTransition

end GWMemoir.General
