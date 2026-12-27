import SFT.Building.Fullness

/-!
# The areas of the parts of a glued building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3 and 8.4, Theorem 3.12.

Let `B` be a stable building and `p` a parameter of a chart at `B`, near the centre. The area `∫_{W'} u'*ω` of a part `W'` of the glued building `Ψ(p)` is the area `∫_W u*ω` of the part `W` of `B` from which it is glued.

* `BuildingData.IsBuilding.exists_glue_integral`: for maps `u₁` near `u`, for all discs and gluing parameters with necks near the periodic orbits and the nodal values.
* `exists_integral_glueBuilding`, `exists_integral_model`: for the glued maps of the polyfold charts.
* `ChartData.AreaNear`: this property for a chart. **`Building.exists_full_chartData_area`**: every stable building over a closed manifold is the centre of a full chart with this property; the discs are chosen in small neighbourhoods
  of the nodal points and punctures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. Maps near the map of a building -/

section Glue

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)}

/-- `∫_{C'} v*ω = ∫_C u*ω` for all open and closed sets `C'` of the glued surface and `C` of `S` which belong to each other. -/
def SameAreas {𝒟 : MultiDisks Y} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c)) (H : StableHamiltonian E Q n) (u : (NodedSurface.sigma Y).S → Q)
    (v : (𝒟.glued a hk).S → Q) : Prop :=
  ∀ (C' : Set (𝒟.glued a hk).S) (C : Set (NodedSurface.sigma Y).S), IsClopen C' → IsClopen C → (∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ C' ↔ p ∈ C) →
    (𝒟.glued a hk).surfaceIntegral (C'.indicator (pullOm H.om v)) = (NodedSurface.sigma Y).surfaceIntegral (C.indicator (pullOm H.om u))

/-- **The areas of the parts of a glued building.** For a stable building `B` there are an open set `W ⊆ Q`, which contains the periodic orbits at the punctures and the values at the nodes, and a neighbourhood `𝒰` of the diagonal of
`Q × Q`, such that the following holds for all discs, gluing parameters and maps `u₁` with the ends of `B` and `(u, u₁) ∈ 𝒰`: if `u'` is `u₁` on the core, and the discs and the necks are mapped to `W`, then corresponding parts of
the glued building and of `B` have the same area. -/
theorem BuildingData.IsBuilding.exists_glue_integral {κ : ℕ} {δ : OrbitsStar H → ℝ} [T2Space Q] [CompactSpace Q] (hB : B.IsBuilding κ δ) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o) :
    ∃ (W : Set Q) (𝒰 : Set (Q × Q)), IsOpen W ∧ IsOpen 𝒰 ∧ (∀ q, (q, q) ∈ 𝒰) ∧
      (∀ z ∈ (NodedSurface.sigma Y).nodalPts, z ∉ B.punct → B.u z ∈ W) ∧
      (∀ z ∈ B.punct, ∀ P, B.orbit z = some P → ∀ γ ∈ P.1.reps, range γ.1 ⊆ W) ∧
      ∀ (A : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → Set (E2 × E2)) (_ : { B with angle := A }.IsShape)
        (𝒟 : MultiDisks Y) (a : MultiPar Y) (r : Fin B.top → ℝ)
        {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c)) (_ : ∀ c, PreservesOrientation (Y c) (k c))
        (_ : B.Admissible a r) (_ : B.neg ∪ B.mark ∪ B.pos ⊆ 𝒟.core a) (u₁ : (NodedSurface.sigma Y).S → Q)
        (_ : B.IsEndMapOf κ δ u₁) (_ : ∀ p ∉ B.punct, (B.u p, u₁ p) ∈ 𝒰) (a' : (𝒟.glued a hk).S → ℝ) (u' : (𝒟.glued a hk).S → Q)
        (_ : ({ B with angle := A }.glue 𝒟 a r hk a' u').IsRegular κ δ)
        (_ : GlueMaps 𝒟 a hk W B.punct ({ B with angle := A }.glue 𝒟 a r hk a' u').punct u₁ u'), SameAreas hk H B.u u' := by
  obtain ⟨x₀, -, -⟩ := hB.nontrivial 0 (Nat.zero_le _)
  have hQ : Nonempty Q := ⟨B.u x₀⟩
  have hBs := hB.isShape
  obtain ⟨Γ, hΓf, hΓr, hΓ⟩ := hB.exists_loops
  set F : Set Q := B.u '' (NodedSurface.sigma Y).nodalPts
  have hF : F.Finite := (NodedSurface.sigma Y).finite_nodalPts.image _
  obtain ⟨W, hW, hΓW, harea⟩ := SFT.exists_area_glue (H := H) hΓf hΓr hF
  obtain ⟨𝒰, hU, hdiag, hint⟩ := hB.exists_integral_eq hκ hδ
  refine ⟨W, 𝒰, hW, hU, hdiag, fun z hz _ => hΓW (Or.inr ⟨z, hz, rfl⟩),
    fun z hz P hP γ hγ => (hΓ.range_subset hz hP hγ).trans (Subset.trans (fun q hq => Or.inl (hq.resolve_right fun h => h)) hΓW), ?_⟩
  intro A hA 𝒟 a r k hk ho ha hfree u₁ hu₁ hn a' u' hreg hg C' C hC' hC hCC
  set D := B.glue 𝒟 a r hk a' u' with hD
  have hDs : D.IsShape := hBs.glue hk ha hfree
  have hregD : D.IsRegular κ δ := ⟨hreg.continuousOn_a, hreg.continuousOn_u, hreg.regular, hreg.nodal, hreg.end_pos, hreg.end_neg⟩
  have hDu : D.IsEndMapOf κ δ u' := hregD.isEndMapOf hDs
  have hDP : D.punct = 𝒟.proj a hk '' (B.punct ∩ 𝒟.dom a) := hBs.glue_punct hk ha hfree
  have hDΓ : D.HasLoops Γ := fun ζ hζ P hP => by
    rw [hDP] at hζ
    obtain ⟨p, ⟨hp, hpd⟩, rfl⟩ := hζ
    exact hΓ p hp P ((hBs.glue_orbit hk hfree hpd).symm.trans hP)
  have : LocallyConnectedSpace (𝒟.glued a hk).S := ChartedSpace.locallyConnectedSpace E2 (𝒟.glued a hk).S
  exact ((harea 𝒟 a hk ho hκ (hu₁.isEndMap hBs hκ hδ) (hDu.isEndMap hDs hκ hδ) (hu₁.endsIn hBs hκ hδ hΓ) (hDu.endsIn hDs hκ hδ hDΓ) hg).1 C' C hC' hC hCC).trans
    (hint u₁ hu₁ hn C hC)

end Glue

/-! ## 2. The glued buildings of a chart -/

section Chart

variable {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {δ : WeightSequence J} [CompactSpace Q] [T2Space Q]

/-- **The areas of the parts of the glued data near the centre** (compare `exists_isBuilding_glueBuilding`). The discs have to lie in neighbourhoods which depend on `B` only. -/
theorem exists_integral_glueBuilding (hB : B.IsBuilding 3 (δ.δ 0).δ) :
    ∃ U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S, (∀ z, U z ∈ 𝓝 z) ∧
      ∀ (𝔅 : BuildingDisks B) (_ : ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (𝔅.chart z).symm '' closedBall 0 1 ⊆ U z)
        {N : ℕ} (L : BaseLoops B N) (R : TargetProj L) {β : ℝ → ℝ} (hβ : IsCutoff β) {v₀ : (ZSp δ hB N) 0} (_ : ∀ y ∉ B.punct, (mapOf δ 𝔅 L hB v₀ y).2 = L.emb (B.u y)),
        ∀ᶠ x in 𝓝 ((0, 0, v₀) : (GSp δ hB N) 0), (∀ m, 0 ≤ x.1 m) → tgt hβ 𝔅 R hB x = x →
          ∀ {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)), (∀ c, PreservesOrientation (Y c) (k c)) →
            (∀ z ∈ B.neg ∪ B.pos, ∀ᶠ y : (NodedSurface.sigma Y).S in 𝓝 z, (k y.1).J y.2 = (Y y.1).j.J y.2) →
            SameAreas hk H B.u (glueBuilding β 𝔅 L hk x).u := by
  classical
  have hBs := hB.isShape
  have hδ := (δ.δ 0).pos
  have hBu := hB.isRegular.isEndMapOf hBs
  obtain ⟨W, 𝒰, hW, h𝒰, hdiag, hWn, hWo, key⟩ := hB.exists_glue_integral le_rfl hδ
  have := hB.finite_punct.to_subtype
  choose P hP using fun z : B.punct => hB.exists_orbit z.2
  choose γ hγ using fun z : B.punct => (P z).1.reps_nonempty
  set F : Set Q := B.u '' ((NodedSurface.sigma Y).nodalPts \ B.punct) with hF
  have hK : IsCompact ((⋃ z, range (γ z).1) ∪ F) :=
    (isCompact_iUnion fun z => isCompact_range (γ z).2.continuous).union (((NodedSurface.sigma Y).finite_nodalPts.subset sdiff_subset).image _).isCompact
  have hKW : (⋃ z, range (γ z).1) ∪ F ⊆ W := union_subset (iUnion_subset fun z => hWo z z.2 (P z) (hP z) _ (hγ z)) (by rintro _ ⟨z, hz, rfl⟩; exact hWn z hz.1 hz.2)
  obtain ⟨W₁, hW₁, hKW₁, hWW⟩ := normal_exists_closure_subset hK.isClosed hW hKW
  have hnear : ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, ∀ᶠ y in 𝓝 z, y ∉ B.punct → B.u y ∈ W₁ := fun z hz => by
    by_cases hzP : z ∈ B.punct
    · have h1 := hBu.eventually_mem hBs le_rfl hδ hzP (hP ⟨z, hzP⟩) (hγ ⟨z, hzP⟩) hW₁
        (Subset.trans (subset_iUnion (fun z => range (γ z).1) ⟨z, hzP⟩) (subset_union_left.trans hKW₁))
      filter_upwards [eventually_nhdsWithin_iff.1 h1] with y hy hy'
      exact hy fun h => hy' (h ▸ hzP)
    · exact ((hB.continuousAt hzP).2.eventually (hW₁.mem_nhds (hKW₁ (Or.inr ⟨z, ⟨hz.resolve_left hzP, hzP⟩, rfl⟩)))).mono fun y hy _ => hy
  refine ⟨fun z => {y | z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts → y ∉ B.punct → B.u y ∈ W₁}, fun z => ?_, fun 𝔅 h𝔅 N L R β hβ v₀ hv₀ => ?_⟩
  · by_cases hz : z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts
    · exact (hnear z hz).mono fun y hy _ => hy
    · exact Eventually.of_forall fun y h => absurd h hz
  have hv₀' : v₀ ∈ tgtSet 𝔅 L hB (range L.emb) := fun y hy => ⟨_, (hv₀ y hy).symm⟩
  -- the pairs which are close
  set 𝒰' : Set (Q × Q) := 𝒰 ∩ ((closure W₁)ᶜ ×ˢ univ ∪ univ ×ˢ W) with h𝒰'
  have hO' : IsOpen 𝒰' := h𝒰.inter ((isClosed_closure.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod hW))
  obtain ⟨O, hO, hO𝒰⟩ := (L.embedding.isInducing.prodMap L.embedding.isInducing).isOpen_iff.1 hO'
  have hOd : ∀ q, (L.emb q, L.emb q) ∈ O := fun q => by
    have : (q, q) ∈ Prod.map L.emb L.emb ⁻¹' O := by
      rw [hO𝒰]
      refine ⟨hdiag q, ?_⟩
      by_cases h : q ∈ closure W₁
      · exact Or.inr ⟨mem_univ _, hWW h⟩
      · exact Or.inl ⟨h, mem_univ _⟩
    exact this
  have hc1 : Continuous fun x : (GSp δ hB N) 0 => pushV 𝔅 R hB x.2.2 := (continuous_of_isScSmooth (isScSmooth_pushV 𝔅 R hB)).comp (continuous_snd.comp continuous_snd)
  have h1 : ∀ᶠ x in 𝓝 ((0, 0, v₀) : (GSp δ hB N) 0), ∀ y ∉ B.punct, ((mapOf δ 𝔅 L hB v₀ y).2, (mapOf δ 𝔅 L hB (pushV 𝔅 R hB x.2.2) y).2) ∈ O := by
    have h3 := hc1.tendsto ((0, 0, v₀) : (GSp δ hB N) 0)
    simp only [pushV_eq_self 𝔅 R hB hv₀'] at h3
    exact h3.eventually (eventually_pair hO hOd hv₀')
  filter_upwards [h1, eventually_tgtDom (hβ := hβ) (𝔅 := 𝔅) (R := R) (hB := hB) hv₀' univ_mem] with x hx h2 hr ht k hk ho hkf
  have hxd := (h2 hr).1
  have hw := pushV_mem_tgtSet hxd ht
  have hxg := mem_glueDom_of_tauDom hxd.1.1
  have hcl : ∀ y ∉ B.punct, (B.u y, qOf 𝔅 L hB (pushV 𝔅 R hB x.2.2) y) ∈ 𝒰' := fun y hy => by
    rw [← hO𝒰]
    have h3 := hx y hy
    rw [hv₀ y hy, ← emb_qOf hw hy] at h3
    exact h3
  refine key (angleOf δ 𝔅 hB x.2.2) (isShape_withAngles 𝔅 x.2.2) 𝔅.𝒟 (gluePar x) x.1 hk ho (admissible_gluePar hxg) (𝔅.free_subset_core _)
    (qOf 𝔅 L hB (pushV 𝔅 R hB x.2.2)) (isEndMapOf_qOf hw) (fun y hy => (hcl y hy).1) _ _ (isRegular_glueBuilding hk hxd ht hkf) (glueMaps_glueQ hk hxd ht ?_)
  rintro y hy ⟨z, hz, hyz⟩
  rcases (hcl y hy).2 with h | h
  · exact absurd (subset_closure (h𝔅 z hz hyz hz hy)) h.1
  · exact h.2

variable [Fintype I]

/-- The same for the family of domains of a chart (compare `exists_isBuilding_model`). -/
theorem exists_integral_model (hB : B.IsBuilding 3 (δ.δ 0).δ) :
    ∃ V : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S, (∀ z, V z ∈ 𝓝 z) ∧
      ∀ {P F₀ : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F₀) (_ : ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z)
        {N : ℕ} (L : BaseLoops B N) (R : TargetProj L) {β : ℝ → ℝ} (hβ : IsCutoff β) {v₀ : (ZSp δ hB N) 0} (_ : IsCenter 𝓕.𝔅 L v₀),
        ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), (∀ m, 0 ≤ p.1.1 m) → tgt hβ 𝓕.𝔅 R hB p.1 = p.1 → SameAreas (𝓕.agrees_parO p) H B.u (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).u := by
  obtain ⟨V, hV, h⟩ := exists_integral_glueBuilding hB
  refine ⟨V, hV, fun {P F₀} 𝓕 h𝔅 {N} L R {β} hβ {v₀} h₀ => ?_⟩
  have h1 := h 𝓕.𝔅 h𝔅 L R hβ (v₀ := v₀) fun y hy => congrArg Prod.snd (h₀.1 y hy)
  have hc : ContinuousAt (fun p : (𝓕.PSp N hB) 0 => p.1) (𝓕.pZero N hB v₀) := continuous_fst.continuousAt
  have h2 : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O := eventually_all.2 fun c =>
    (𝓕.tendsto_famPar (hB := hB) v₀ c).eventually ((𝓕.T.F c).isOpen_O.mem_nhds (𝓕.T.F c).zero_mem)
  have h3 : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ c, PreservesOrientation (Y c) ((𝓕.S.G c).𝔡.j (p.2 c)) := eventually_all.2 fun c => by
    have h4 := eventually_preservesOrientation (X := Y c) ((𝓕.S.G c).𝔡.smooth 0 (𝓕.S.G c).𝔡.zero_mem) (𝓕.S.G c).𝔡.j_zero
    have h5 : ContinuousAt (fun p : (𝓕.PSp N hB) 0 => p.2 c) (𝓕.pZero N hB v₀) := ((continuous_apply c).comp continuous_snd).continuousAt
    exact h5.eventually h4
  have key : ∀ (p : (𝓕.PSp N hB) 0) (o o' : 𝓕.T.Par), o = o' → SameAreas (𝓕.agrees_nodal o) H B.u (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_nodal o) p.1).u →
      SameAreas (𝓕.agrees_nodal o') H B.u (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_nodal o') p.1).u := by
    rintro p o _ rfl h; exact h
  filter_upwards [hc.eventually h1, h2, h3] with p a1 a2 a3 hr ht
  exact key p _ _ (funext fun c => (optO_eq _ (a2 c)).symm) (a1 hr ht (𝓕.agrees_nodal fun c => ⟨_, a2 c⟩) a3 fun z hz => 𝓕.agrees_free (fun c => ⟨_, a2 c⟩) hz)

end Chart

/-! ## 3. Charts with this property -/

variable {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- **Near the centre, the parts of the glued buildings have the areas of the parts of the building at the centre.** -/
def ChartData.AreaNear (X : ChartData δ) : Prop :=
  ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, SameAreas (X.𝓕.agrees_parO p) H X.B.u (ChartData.glued p hp).data.u

theorem ChartData.AreaNear.withU {X : ChartData δ} (h : X.AreaNear) {U : Set (X.Sp 0)} (h1 : IsOpen U) (h2 : X.center ∈ U) (h3 : X.𝓕.IsInvariant X.h₀ X.hP U) (h4 : U ⊆ X.U) :
    (X.withU U h1 h2 h3 h4).AreaNear := by
  refine h.mono fun p hp hpO => ?_
  have h5 : p ∈ X.O ∩ U := by rw [← ChartData.withU_O h1 h2 h3 h4]; exact hpO
  exact hp h5.1

/-- Every building over a closed manifold has data for a chart with this property (compare `Building.exists_chartData`). -/
theorem Building.exists_chartData_area [CompactSpace Q] (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ X : ChartData δ, X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧ X.AreaNear := by
  obtain ⟨I, hI, Y, e, hB, hall⟩ := α.exists_goodData δ
  obtain ⟨V₁, hV₁, hbd⟩ := exists_isBuilding_model hB
  obtain ⟨V₂, hV₂, har⟩ := exists_integral_model hB
  obtain ⟨N, L, ℛ, O₁, A, P, 𝓕, K, v₀, h₀, hP, hL, hsm, h1, ⟨r1, r2, r3, r4, r5⟩, h3, h4, h5, hKi, hv, hv', hgood⟩ := hall (fun z => V₁ z ∩ V₂ z) fun z => inter_mem (hV₁ z) (hV₂ z)
  let R : TargetProj L := ⟨ℛ, O₁, r1, r2, r3, r4, r5⟩
  have hA : AnchorsOffAll 𝓕.𝔅 A := fun i y hy x hx => 𝓕.notMem_disc hx (Or.inl (mem_iUnion.2 ⟨i, hy⟩)) (h3 i y hy).2
  let g : ∀ c, MovingGerm (𝓕.T.F c) := 𝓕.T.movingGerm
  obtain ⟨D⟩ := hgood β hβ g univ (mem_univ _) fun _ _ _ => mem_univ _
  have hD : D.O ∈ 𝓝 (𝓕.pZero N hB v₀) := by
    obtain ⟨V', h6, h7⟩ := D.isOpen
    rw [univ_inter] at h7
    exact h7 ▸ h6.mem_nhds (h7 ▸ D.mem)
  obtain ⟨U, u1, u2, u3, u4, u5⟩ := 𝓕.exists_isNear hβ R (K := K) h₀ hP hv (inter_mem hD (hbd 𝓕 (fun z hz => (hsm z hz).trans inter_subset_left) L R hβ h₀))
  have key : ∀ (p : (𝓕.PSp N hB) 0) (o o' : 𝓕.T.Par), o = o' → (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_nodal o) p.1).IsBuilding 3 (δ.δ 0).δ → (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_nodal o') p.1).IsBuilding 3 (δ.δ 0).δ := by
    rintro p o _ rfl h; exact h
  let X : ChartData δ := {
      I := I, fintypeI := hI, Y := Y, B := _, hB := hB, N := N, L := L, R := R, A := A, P := P, 𝓕 := 𝓕, K := K, v₀ := v₀, h₀ := h₀, pts_eq := (by rw [h1]), hP := hP, hL := hL, anchor_spec := h3,
      stable := h4, con := fun z hz => h5 z (h1 ▸ hz), hK := hKi, center_dom := hv, center_kap := hv', β := β, hβ := hβ, g := g, U := U, isOpen_U := u2, center_mem_U := u3, invariant_U := u4, near := u5,
      good := fun p hp => D.good p (u1 hp).1, building := fun p hp hr ht => by
        obtain ⟨b1, b2⟩ := (u1 hp).2 hr
        exact key p _ _ (funext fun c => (optO_eq _ (b1 c)).symm) (b2 ht) }
  refine ⟨X, rfl, ⟨α.transportIso le_rfl (δ.δ 0).pos _ e⟩, rfl, ?_⟩
  refine (har 𝓕 (fun z hz => (hsm z hz).trans inter_subset_right) L R hβ h₀).mono fun p hp hpO => ?_
  exact hp (ChartData.r_nonneg (X := X) hpO) (ChartData.mem_O_iff (X := X) |>.1 hpO).1.2.2.2.1

/-- **Every stable building over a closed manifold is the centre of a full chart** near whose centre the areas of the parts are constant. -/
theorem Building.exists_full_chartData_area [CompactSpace Q] (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) :
    ∃ X : ChartData δ, X.IsFull ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧ X.AreaNear := by
  obtain ⟨X, -, h2, h3, h5⟩ := Building.exists_chartData_area δ α Neck.isCutoff_stdCutoff
  obtain ⟨U, a1, a2, a3, a4, -, -, h4⟩ := X.exists_isFull univ_mem
  exact ⟨X.withU U a1 a2 a3 a4, h4, h2, h3, h5.withU a1 a2 a3 a4⟩

end SFT
