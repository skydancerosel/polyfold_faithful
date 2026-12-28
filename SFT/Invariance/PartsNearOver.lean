/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Invariance.PartsRange
import SFT.Invariance.SphereCompNear

/-!
# The parts of the solutions near `p`, with the components over which they lie

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 12.3, 13 and §18.1.

Let `X` be a chart at `p`, and let `Ψ(x)`, `x` near the centre, be holomorphic at large depth. By `partsNear_of_holOff` every part `S` of `Ψ(x)` with one floor is near a part `P` of `p`, by an isomorphism which is compatible with the inclusions on compact sets. Here it is shown in addition that `S` consists of the points over `P`.

* `partsNear_points`: the part `S` is near `P`, and finitely many given points of the centre lie over `S` if and only if they lie in `P`.
* **`partsNearOver_of_holOff`**: the part `S` is near `P` and it consists of the points over `P`.
* **`exists_partsNearOver_of_collar`**: this holds for the solutions near a product of solutions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingData NodedSurface BuildingDisks SmallDiskStructure SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Parts and isomorphisms -/

variable [CompactSpace Q] [HasProperEmbedding E Q] {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)}

/-- **The parts of `Ψ(x)` with one floor, and finitely many points of the centre.** As `partsNear_of_holOff`; moreover a given point `s` of a finite set lies over `S` if and only if it lies in `P`. -/
theorem partsNear_points (hn : 2 ≤ n) (hp : p.CylHolomorphic) {a : BClass H} (𝒞 : PartCover Φ a) (ℓ : ℝ) {F : Set (NodedSurface.sigma X.Y).S} (hF : F.Finite) (hF' : ∀ s ∈ F, s ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) :
    ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, ChartData.VanishesOn (p := ⟨x, hx⟩) (discPart X.𝓕.𝔅.chart X.B.punct ℓ ∪ {y | X.B.IsTrivialCyl y}) (X.glued x hx).cr.down →
      ChartData.VanishesOn (p := ⟨x, hx⟩) (discPart X.𝓕.𝔅.chart X.Srf.nodalPts ℓ) (X.glued x hx).cr.down →
      ∀ (S : Set (X.glued x hx).dom.S) (m : ℕ) (hS : (X.glued x hx).data.IsPart S m m), ∃ i, ((X.glued x hx).data.sphereMark ⊆ S → p.data.sphereMark ⊆ (𝒞.P i).W) ∧ (∀ s ∈ F, X.pr x s ∈ S ↔ s ∈ partSet Φ (𝒞.P i)) ∧ (𝒞.partChart i).Near hx hS := by
  have := 𝒞.fin
  have := hF.to_subtype
  let c := 𝒞.partChart
  -- the sets for the tests, and the discs
  choose C' hC using fun i => exists_test_sets Φ (c i).P (c i).Φc (c i).𝒩
  have h1 : ∀ i, ∃ V : (NodedSurface.sigma X.Y).S → Set (NodedSurface.sigma X.Y).S, (∀ z, V z ∈ 𝓝 z) ∧ ((c i).P.h ≤ p.data.top → _) := fun i => by
    by_cases hh : (c i).P.h ≤ p.data.top
    · obtain ⟨V, hV, key⟩ := exists_part_member Φ (c i).P (c i).Φc hn hp hh (c i).mem_U (c i).𝒩 (hC i)
      exact ⟨V, hV, fun _ => @key⟩
    · exact ⟨fun _ => univ, fun _ => univ_mem, fun h => absurd h hh⟩
  choose V hV key using h1
  obtain ⟨V₀, hV₀, area⟩ := exists_areas_near (partBase_isBuilding Φ)
  -- the natural family
  obtain ⟨P', F', 𝓕, ρ, k1, ⟨k2, k3, k4, k5⟩, k6, k7⟩ := exists_one_target (hB := partBase_isBuilding Φ) (U := fun z => V₀ z ∩ ⋂ i, V i z) fun z => inter_mem (hV₀ z) (iInter_mem.2 fun i => hV i z)
  obtain ⟨N, L, hγ⟩ := exists_baseLoops_orbit (partBase_isBuilding Φ)
  obtain ⟨v₀, hv⟩ := exists_center 𝓕.𝔅 L (partBase_isBuilding Φ)
  obtain ⟨𝔗⟩ := k7 L X.hβ hv
  -- the given points
  let A' : Perturbation.CenterFam δ := ⟨X.I, X.Y, partBase Φ, partBase_isBuilding Φ, N, L, P', F', 𝓕, v₀, hv, X.β, X.hβ⟩
  have h5 : ∀ᶠ p' in 𝓝 (𝓕.pZero N (partBase_isBuilding Φ) v₀), ∀ s ∈ F, s ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p'.1) :=
    (Perturbation.CenterFam.visible_center (A := A') (K := F) ⟨hF.isCompact, fun s hs h => hF' s hs (h.imp_left fun h => punct_partBase Φ ▸ h)⟩).mono fun p' h s hs => (h s hs).1
  choose V' _ hV'o hV'm hV' using fun s : F => eventually_link (hF' s.1 s.2) univ_mem
  -- the transition from `X`
  obtain ⟨Θ, hΘ⟩ := exists_baseIso Φ
  obtain ⟨ℓ₁, hℓ₁, tr⟩ := 𝔗.exists_near_holOff X.hβ X.h₀ Θ (le_max_right ℓ 0)
  let KT : (Σ i, Fin ((c i).𝒩.m ())) ⊕ F → Set (NodedSurface.sigma X.Y).S := Sum.elim (fun t => partIncl Φ (c t.1).P (c t.1).Φc '' C' t.1 t.2) fun s => {s.1}
  let VT : (Σ i, Fin ((c i).𝒩.m ())) ⊕ F → Set (NodedSurface.sigma X.Y).S := Sum.elim (fun t => (c t.1).𝒩.V () t.2) V'
  have hT : IsTests Θ KT VT :=
    { isCompact := by
        rintro (t | s)
        exacts [(hC t.1 t.2).1.image (isDrop_partIncl Φ (c t.1).P (c t.1).Φc).emb.emb.continuous, isCompact_singleton]
      off := by
        rintro (t | s)
        · refine disjoint_left.2 ?_
          rintro _ ⟨z, hz, rfl⟩ h
          refine (hC t.1 t.2).2.2.1 z hz ?_
          rw [← mem_punct_partBase (c t.1).Φc]
          exact partIncl_ends Φ (c t.1).P (c t.1).Φc (.inr h)
        · exact disjoint_singleton_left.2 fun h => hF' s.1 s.2 (.inr h)
      isOpen := by rintro (t | s); exacts [(c t.1).𝒩.isOpen () t.2, hV'o s]
      mem := by
        rintro (t | s) y hy
        · exact (hC t.1 t.2).2.2.2 (hΘ y ▸ hy)
        · have h4 : Θ.φ.φ y = s.1 := hy
          rw [hΘ] at h4
          exact h4 ▸ hV'm s }
  have hU := ((area 𝓕 (fun z hz => (k6 z hz).trans inter_subset_left) L X.hβ hv).and (eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hh : (c i).P.h ≤ p.data.top =>
    key i hh 𝓕 k1 k2 k3 k4 k5 (fun z hz => (k6 z hz).trans (inter_subset_right.trans (iInter_subset _ i))) L hγ X.hβ hv ℓ₁ hℓ₁)).and h5
  filter_upwards [tr hU hT, eventually_all.2 hV'] with x h hxF hx van van' S m hS
  have hol := gluedHolOff_of_vanishesOn hx (le_max_right ℓ 0) (van.mono (union_subset_union_left _ (discPart_anti _ _ (le_max_left _ _)))) (van'.mono (discPart_anti _ _ (le_max_left _ _)))
  obtain ⟨p', ⟨⟨u1, u2⟩, u3⟩, hp', e, t1, t2⟩ := h (ChartData.isMember hx)
  obtain ⟨i, i1, hh, hq, hr, Ψ, hΨ⟩ := 𝒞.exists_index hp' (u1 hp') e hS
  have hbij : ∀ ζ, e.φ.φ ζ ∈ MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p'.1) (𝓕.agrees_parO p') '' (partSet Φ (𝒞.P i) ∩ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p'.1)) ↔ ζ ∈ S := fun ζ => by
    have a1 := hp'.bld.dom.range_incl hq.isPart.clopen
    have a2 := (X.glued x hx).dom.range_incl hS.clopen
    constructor
    · intro h
      obtain ⟨y, hy⟩ := a1.superset h
      have a3 := hΨ (Ψ.φ.φ.symm y)
      rw [show Ψ.φ.φ (Ψ.φ.φ.symm y) = y from Ψ.φ.φ.apply_symm_apply y, hy] at a3
      rw [e.φ.φ.injective a3]
      exact a2.subset ⟨_, rfl⟩
    · intro h
      obtain ⟨y, rfl⟩ := a2.superset h
      exact (Iff.of_eq (congrArg (· ∈ _) (hΨ y))).1 (a1.subset ⟨_, rfl⟩)
  refine ⟨i, i1, fun s hs => ?_, ?_⟩
  · obtain ⟨s', b1, b2, b3⟩ := t1 (.inr ⟨s, hs⟩) s rfl
    have a1 : X.pr x s ∈ S ↔ X.pr x s' ∈ S := by
      have a2 := (hxF ⟨s, hs⟩).2 s' b1
      exact ⟨fun h => hS.clopen.connectedComponent_subset h a2, fun h => hS.clopen.connectedComponent_subset h (connectedComponent_eq a2 ▸ mem_connectedComponent)⟩
    refine a1.trans ((hbij (X.pr x s')).symm.trans ?_)
    refine (Iff.of_eq (congrArg (· ∈ _) b3)).trans (mem_image_proj_iff _ (isRange_partSet Φ (𝒞.P i)).clopen hq.isPart.clopen (u3 s hs))
  obtain ⟨r, r1, r2, G, hG⟩ := u2 i hh hp' hq hr ⟨_, t2 _ hol⟩
  refine ⟨r, r2, G.trans Ψ.symm, r1, fun j z hz => ?_⟩
  obtain ⟨y, hy, e1⟩ := hG j z hz
  obtain ⟨s, hs, -, e2⟩ := t1 (.inl ⟨i, j⟩) y hy
  refine ⟨s, hs, e.φ.φ.injective ((hΨ _).symm.trans (Eq.trans ?_ (e1.trans e2.symm)))⟩
  exact congrArg _ (Ψ.φ.φ.apply_symm_apply _)

/-- **All parts of a building near `p` which is holomorphic at large depth**: every part `S` of `Ψ(x)` with one floor is near a part `P` of the cover, in the norm of the chart, and `S` consists of the points over `P`. -/
theorem partsNearOver_of_holOff (hn : 2 ≤ n) (hp : p.CylHolomorphic) {a : BClass H} (𝒞 : PartCover Φ a) (ℓ : ℝ) :
    ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, ChartData.VanishesOn (p := ⟨x, hx⟩) (discPart X.𝓕.𝔅.chart X.B.punct ℓ ∪ {y | X.B.IsTrivialCyl y}) (X.glued x hx).cr.down →
      ChartData.VanishesOn (p := ⟨x, hx⟩) (discPart X.𝓕.𝔅.chart X.Srf.nodalPts ℓ) (X.glued x hx).cr.down →
      ∀ (S : Set (X.glued x hx).dom.S) (m : ℕ) (hS : (X.glued x hx).data.IsPart S m m), ∃ i, ((X.glued x hx).data.sphereMark ⊆ S → p.data.sphereMark ⊆ (𝒞.P i).W) ∧ (∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1), X.pr x y ∈ S ↔ y ∈ partSet Φ (𝒞.P i)) ∧ (𝒞.partChart i).Near hx hS := by
  have hZ : (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts).Finite := X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts
  have : LocallyConnectedSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyConnectedSpace E2 _
  obtain ⟨F, hF, hF', hF2⟩ := exists_finite_meets (NodedSurface.sigma X.Y) hZ
  have hdom : ∀ s ∈ F, ∀ᶠ x in 𝓝 X.center, s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) := fun s hs => by
    obtain ⟨V, -, -, h1, h2⟩ := eventually_link (hF' s hs) univ_mem
    exact h2.mono fun x h => h.1 h1
  filter_upwards [partsNear_points hn hp 𝒞 ℓ hF hF', (eventually_all_finite hF).2 hdom] with x h1 h3 hx van van' S m hS
  obtain ⟨i, a1, a2, a3⟩ := h1 hx van van' S m hS
  obtain ⟨A, hA, hA'⟩ := exists_clopen_lift (X.𝓕.agrees_parO x) hS.clopen
  have h4 : A = partSet Φ (𝒞.P i) := by
    ext y
    obtain ⟨s, hs, hsy⟩ := hF2 y
    have b1 : ∀ {B : Set (NodedSurface.sigma X.Y).S}, IsClopen B → (y ∈ B ↔ s ∈ B) := fun hB => ⟨fun h => hB.connectedComponent_subset h hsy, fun h => hB.connectedComponent_subset h (connectedComponent_eq hsy ▸ mem_connectedComponent)⟩
    exact (b1 hA).trans (((hA' s (h3 s hs)).symm.trans (a2 s hs)).trans (b1 (isRange_partSet Φ (𝒞.P i)).clopen).symm)
  exact ⟨i, a1, fun y hy => h4 ▸ hA' y hy, a3⟩

section Collar

variable {K : Type} [DataKeys δ K] {R : CRRep δ} {𝒟 : K → ClassData δ} {a : K} {t : ℝ} {Λ : FormSpace δ → ℚ≥0}

/-- **All parts of the solutions near `p` are near parts of `p` and lie over them.** Let `p` be a product of solutions, and `Λ` given by the collar formula near `p`. There is a full chart `X` at `p`, such that for every cover by parts of `p` every part `S` with one floor of a solution `Ψ(x)`, `x` near the centre, is near a part `P` of the cover and consists of the points over `P`. -/
theorem exists_partsNearOver_of_collar (hn : 2 ≤ n) (hE : CollarExists K R) (hU : CollarUnique K R) (hc : ModuliCompact δ) (h𝒟 : EarlierGood R stdRho 𝒟 a) (hp : (buildingClass δ p, t) ∈ prodSols 𝒟 a) (hΛ : IsCollar stdRho 𝒟 a p Λ) :
    ∃ (X : ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)), X.IsFull ∧ ∀ 𝒞 : PartCover Φ p.cls, ∀ᶠ r in 𝓝 X.center, ∀ hr : r ∈ X.O,
      (∃ (s : ℝ) (e : (X.glued r hr).Forms), 0 < Λ (formClass (X.glued r hr) e) ∧ (X.glued r hr).cr = s • e) →
      ∀ (S : Set (X.glued r hr).dom.S) (m : ℕ) (hS : (X.glued r hr).data.IsPart S m m), ∃ i, ((X.glued r hr).data.sphereMark ⊆ S → p.data.sphereMark ⊆ (𝒞.P i).W) ∧ (∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar r.1), X.pr r y ∈ S ↔ y ∈ partSet Φ (𝒞.P i)) ∧ (𝒞.partChart i).Near hr hS := by
  obtain ⟨X, Φ, ℓ₀, x1, x2, x3⟩ := exists_vanish_of_collar hE hU hc h𝒟 hp hΛ
  refine ⟨X, Φ, x1, fun 𝒞 => ?_⟩
  filter_upwards [x3, partsNearOver_of_holOff hn (mem_prodSols.1 hp).2.2.1 𝒞 ℓ₀] with r h1 h2 hr ⟨s, e, he, hs⟩
  obtain ⟨h3, h4⟩ := h1 hr e he
  have h5 : ∀ S : Set X.Srf.S, ChartData.VanishesOn (p := ⟨r, hr⟩) S e.down → ChartData.VanishesOn (p := ⟨r, hr⟩) S (X.glued r hr).cr.down := fun S h ζ hζ => by
    have h6 := congrArg (fun e : (X.glued r hr).Forms => e.down.1 ζ) hs
    exact h6.trans ((congrArg (s • ·) (h ζ hζ)).trans (smul_zero _))
  exact h2 hr (h5 _ h3) (h5 _ h4)

end Collar

end SFT
