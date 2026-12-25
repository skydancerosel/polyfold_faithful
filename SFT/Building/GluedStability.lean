import SFT.Building.GluedConstituents
import SFT.Building.GluedCylinder

/-!
# Stability of glued buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Definitions 3.1 and 8.4: a stable building `B`, glued at some of the nodes and at all pairs of some
of the interfaces, satisfies the three conditions of a stable building which concern the areas and the trivial cylinders: the areas are `≥ 0`; a component which is
neither stable nor a trivial cylinder has positive area; every floor contains a component which is not a trivial cylinder.

The map `u₁` on `S` which is glued is any map near the map `u` of `B`, with ends at the same orbits.

* `BuildingData.IsEndMapOf`: the maps with the ends of `B`; `BuildingData.IsRegular`: the conditions of a stable building on the regularity of `(a, u)`.
* `BuildingData.IsBuilding.exists_integral_eq`: the areas for `u₁` and for `u` agree if `u₁` is near `u`.
* **`BuildingData.IsBuilding.exists_glue_stable`**: the three conditions; the neighbourhoods depend on `B` only.
* **`BuildingData.IsBuilding.exists_glue_isBuilding`**: the glued data are a stable building if they are regular; the angles at the remaining interfaces are arbitrary.
* `BuildingData.IsBuilding.exists_disks_glue`: discs as in these theorems exist; `BuildingData.IsBuilding.glue_zero`: an example for the hypotheses on the maps.

The argument: if a glued component `C` is not stable and has area `0`, its constituents have area `0`; so the ones which are not stable are trivial cylinders. Then
all constituents are spheres with two special points (`GluedConstituents.lean`), hence trivial cylinders, and `C` is a trivial cylinder (`GluedCylinder.lean`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem IsDeform.mono {Γ : Set (EmbeddedLoop E Q)} {W W' : Set Q} {r : ℝ → Q → Q} (h : IsDeform Γ W r) (hW' : IsOpen W') (h1 : loopSet Γ ∅ ⊆ W')
    (h2 : W' ⊆ W) : IsDeform Γ W' r :=
  ⟨hW', h1, h.cont.mono (prod_mono Subset.rfl h2), h.zero, fun q hq => h.one q (h2 hq), h.fix⟩

namespace BuildingData

/-! ## 1. Maps with the ends of a building -/

section Maps

variable {X : NodedSurface} (B : BuildingData H X) (κ : ℕ) (δ : OrbitsStar H → ℝ)

/-- **Maps with the ends of `B`**: `u₁` is continuous off the punctures, of class `H^κ_loc` off the punctures and nodal points, of class `(κ, δ₀)` at the nodal points, and
asymptotic to the orbits of `B` at the punctures, with any phases. The values at the two points of a node may differ. -/
structure IsEndMapOf (u₁ : X.S → Q) : Prop where
  cont : ContinuousOn u₁ B.punctᶜ
  regular : ∀ x, x ∉ B.punct → x ∉ X.nodalPts → X.IsHlocNear (F := E) κ u₁ x
  nodal : ∀ x, x ∉ B.punct → x ∈ X.nodalPts → X.IsClassNear (F := E) κ (δ none) u₁ x
  ends : ∀ z ∈ B.punct, ∀ P, B.orbit z = some P → ∃ (ε : ℝ) (a₁ : X.S → ℝ), IsEndSign ε ∧ (∀ᶠ y in 𝓝[≠] z, ContinuousAt a₁ y) ∧
    X.HasEnd κ (δ (some P)) ε P.1 a₁ u₁ z

/-- **The conditions on the regularity of `(a, u)`** in the definition of a stable building. -/
structure IsRegular : Prop where
  continuousOn_a : ContinuousOn B.a B.punctᶜ
  continuousOn_u : ContinuousOn B.u B.punctᶜ
  regular : ∀ x, x ∉ B.punct → x ∉ X.nodalPts → X.IsHlocNear (F := ℝ) κ B.a x ∧ X.IsHlocNear (F := E) κ B.u x
  nodal : ∀ x y, B.IsNode x y → X.IsClassNear (F := ℝ) κ (δ none) B.a x ∧ X.IsClassNear (F := E) κ (δ none) B.u x ∧
    B.a x = B.a y ∧ B.u x = B.u y
  end_pos : ∀ z ∈ B.posAll, ∀ P, B.orbit z = some P → X.HasEnd κ (δ (some P)) 1 P.1 B.a B.u z
  end_neg : ∀ z ∈ B.negAll, ∀ P, B.orbit z = some P → X.HasEnd κ (δ (some P)) (-1) P.1 B.a B.u z

variable {B κ δ}

theorem IsBuilding.isRegular (h : B.IsBuilding κ δ) : B.IsRegular κ δ :=
  ⟨h.continuousOn_a, h.continuousOn_u, h.regular, h.nodal, h.end_pos, h.end_neg⟩

theorem IsShape.finite_punct (h : B.IsShape) : B.punct.Finite :=
  (((h.finite_neg.union h.finite_mark).union h.finite_pos).union X.finite_nodalPts).subset punct_subset_special

/-- The map of a regular building is an example. -/
theorem IsRegular.isEndMapOf (h : B.IsRegular κ δ) (hB : B.IsShape) : B.IsEndMapOf κ δ B.u where
  cont := h.continuousOn_u
  regular x hx hn := (h.regular x hx hn).2
  nodal x hx hn := by
    obtain ⟨p, hp, hxp⟩ := hn
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hxp
    rcases hB.floor_node x y hp with h1 | h1 | h1
    · exact (h.nodal x y ⟨hp, h1⟩).2.1
    · exact absurd (Or.inl (Or.inr ⟨y, h1⟩)) hx
    · exact absurd (Or.inr (Or.inr ⟨y, h1⟩)) hx
  ends z hz P hP := by
    have h1 : ∀ᶠ y in 𝓝[≠] z, ContinuousAt B.a y := (eventually_notMem hB.finite_punct z).mono fun y hy =>
      h.continuousOn_a.continuousAt (hB.finite_punct.isClosed.isOpen_compl.mem_nhds hy)
    rcases hz with hz | hz
    · exact ⟨1, B.a, Or.inl rfl, h1, h.end_pos z hz P hP⟩
    · exact ⟨-1, B.a, Or.inr rfl, h1, h.end_neg z hz P hP⟩

theorem IsEndMapOf.isEndMap {u₁ : X.S → Q} (h : B.IsEndMapOf κ δ u₁) (hB : B.IsShape) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o) :
    IsEndMap H X κ B.punct X.nodalPts u₁ := by
  have hP := hB.finite_punct
  have hcu : ∀ x ∉ B.punct, ContinuousAt u₁ x := fun x hx => h.cont.continuousAt (hP.isClosed.isOpen_compl.mem_nhds hx)
  refine ⟨hP, X.finite_nodalPts, fun x hx hn => ?_, fun x hx hn => ⟨hcu x hx, _, hδ none, h.nodal x hx hn⟩, fun x hx => ?_⟩
  · refine NodedSurface.contMDiffAt_of_isHlocNear hκ ?_ (h.regular x hx hn)
    filter_upwards [hP.isClosed.isOpen_compl.mem_nhds hx] with y hy using hcu y hy
  · obtain ⟨R, hR⟩ : ∃ R, B.orbit x = some R := by
      rcases ho : B.orbit x with _ | R
      · exact absurd hx ((hB.orbit_none x).1 ho)
      · exact ⟨R, rfl⟩
    obtain ⟨ε, a₁, hε, ha, h1⟩ := h.ends x hx R hR
    exact ⟨ε, _, R.1, a₁, hε, hδ _, R.2, ha, h1⟩

/-- At a puncture the maps accumulate on the orbit only. -/
theorem IsEndMapOf.eventually_mem [T2Space Q] {u₁ : X.S → Q} (h : B.IsEndMapOf κ δ u₁) (hB : B.IsShape) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o) {z : X.S}
    (hz : z ∈ B.punct) {P : orbits H} (hP : B.orbit z = some P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) {U : Set Q} (hU : IsOpen U)
    (hγU : range γ.1 ⊆ U) : ∀ᶠ y in 𝓝[≠] z, u₁ y ∈ U := by
  obtain ⟨ε, a₁, hε, ha, h1⟩ := h.ends z hz P hP
  obtain ⟨γ', hγ', h2⟩ := eventually_mem_of_hasEnd hε hκ (hδ _) ha ((h.isEndMap hB hκ hδ).eventually_smooth z) h1
  exact h2 U hU (range_eq_of_reps hγ hγ' ▸ hγU)

theorem IsEndMapOf.endsIn [T2Space Q] {u₁ : X.S → Q} (h : B.IsEndMapOf κ δ u₁) (hB : B.IsShape) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o) {Γ : Set (EmbeddedLoop E Q)}
    (hΓ : B.HasLoops Γ) {F : Set Q} : EndsIn (loopSet Γ F) B.punct u₁ := by
  intro z hz U hU hΓU
  obtain ⟨P, hP⟩ : ∃ P, B.orbit z = some P := by
    rcases ho : B.orbit z with _ | R
    · exact absurd hz ((hB.orbit_none z).1 ho)
    · exact ⟨R, rfl⟩
  obtain ⟨γ, -, hγ⟩ := hΓ z hz P hP
  refine h.eventually_mem hB hκ hδ hz hP hγ hU ((hΓ.range_subset hz hP hγ).trans (Subset.trans ?_ hΓU))
  exact fun q hq => Or.inl (hq.resolve_right fun h => h)

/-- **The areas of nearby maps** with the ends of `B` agree, on all open and closed sets. -/
theorem IsBuilding.exists_integral_eq [T2Space Q] [CompactSpace Q] [Nonempty Q] (hB : B.IsBuilding κ δ) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o) :
    ∃ 𝒰 : Set (Q × Q), IsOpen 𝒰 ∧ (∀ q, (q, q) ∈ 𝒰) ∧ ∀ u₁ : X.S → Q, B.IsEndMapOf κ δ u₁ → (∀ p ∉ B.punct, (B.u p, u₁ p) ∈ 𝒰) →
      ∀ C : Set X.S, IsClopen C → X.surfaceIntegral (C.indicator (pullOm H.om u₁)) = X.surfaceIntegral (C.indicator (pullOm H.om B.u)) := by
  obtain ⟨Γ, hΓf, hΓr, hΓ⟩ := hB.exists_loops
  obtain ⟨𝒰, K, hU, hdiag, hK, hK0, hK1, hKγ⟩ := exists_orbitHomotopy hΓf (loopsApart_of_isReebLoop hΓr)
  refine ⟨𝒰, hU, hdiag, fun u₁ hu₁ hn C hC => ?_⟩
  have hu := hB.isRegular.isEndMapOf hB.isShape
  have h0 := hu.isEndMap hB.isShape hκ hδ
  refine (integral_eq_of_orbit_homotopy (h := fun t y => K t.1 (B.u y) (u₁ y)) hκ hC h0 (hu₁.isEndMap hB.isShape hκ hδ) ?_ (fun z hz => ?_)
    (fun z _ => hK0 _ _) fun z _ => hK1 _ _).symm
  · refine hK.comp (f := fun p : unitInterval × X.S => (p.1.1, B.u p.2, u₁ p.2)) ?_ fun p hp => ⟨p.1.2, hn _ hp.2.2⟩
    exact (continuous_subtype_val.comp continuous_fst).continuousOn.prodMk ((hu.cont.comp continuousOn_snd fun p hp => hp.2.2).prodMk
      (hu₁.cont.comp continuousOn_snd fun p hp => hp.2.2))
  · obtain ⟨P, hP⟩ := hB.exists_orbit hz.1
    obtain ⟨γ, hγΓ, hγ⟩ := hΓ z hz.1 P hP
    refine ⟨γ, hΓr γ hγΓ, fun U hU hγU => ?_⟩
    obtain ⟨V, hV, hγV, h1⟩ := hKγ γ hγΓ U hU hγU
    filter_upwards [hu.eventually_mem hB.isShape hκ hδ hz.1 hP hγ hV hγV, hu₁.eventually_mem hB.isShape hκ hδ hz.1 hP hγ hV hγV,
      eventually_notMem h0.finite_P z] with y h2 h3 h4 t using h1 _ _ (hn y h4) h2 h3 _ t.2

/-- A trivial cylinder is not stable: it has two special points. -/
theorem IsTrivialCyl.isUnstable {x : X.S} (h : B.IsTrivialCyl x) : B.IsUnstable x := by
  obtain ⟨hs, z, -, z', -, hne, hsp, -⟩ := h
  exact Or.inl ⟨hs, by rw [hsp, ncard_pair hne]⟩

theorem IsTrivialCyl.mem_punct {x : X.S} (h : B.IsTrivialCyl x) (hx : x ∈ X.nodalPts) : x ∈ B.punct := by
  obtain ⟨z, z', R, γ, f, h1, h2, -, h3, -⟩ := h.exists_homotopy
  have h4 : x ∈ B.special ∩ connectedComponent x := ⟨Or.inr hx, mem_connectedComponent⟩
  rw [h3] at h4
  rcases h4 with rfl | rfl
  exacts [Or.inl h1, Or.inr h2]

end Maps

/-! ## 2. The glued building -/

section Glue

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {κ : ℕ} {δ : OrbitsStar H → ℝ}

omit [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [FiniteDimensional ℝ E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem _root_.SFT.GlueMaps.mono {𝒟 : MultiDisks Y} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} {hk : ∀ c, (𝒟 c).AgreesOn (k c)}
    {W W' : Set Q} (h : W ⊆ W') {P : Set (NodedSurface.sigma Y).S} {P' : Set (𝒟.glued a hk).S} {u : (NodedSurface.sigma Y).S → Q}
    {v : (𝒟.glued a hk).S → Q} (hg : GlueMaps 𝒟 a hk W P P' u v) : GlueMaps 𝒟 a hk W' P P' u v :=
  ⟨hg.core, fun p h1 h2 => h (hg.disc p h1 h2), fun p h1 h2 h3 => h (hg.neck p h1 h2 h3)⟩

/-- **Stability of glued buildings.** For a stable building `B` on a disjoint union `S` of connected surfaces there are an open set `W ⊆ Q`, a neighbourhood `𝒰` of the
diagonal of `Q × Q` and neighbourhoods `N z` of the points of `S`, such that the following holds for all small disk structures with discs in the sets `N z`, all admissible gluing
parameters with necks of length `R > 2`, all `k` which agree with `j` on the discs and have the same orientation, and all maps `u₁` with the ends of `B` and `(u, u₁) ∈ 𝒰`. Let the data
glued from `B` with a map `(a', u')` be regular, let `u'` be `u₁` on the core, and let `u₁` and `u'` map the discs and the necks to `W`. Then all areas are `≥ 0`; every
component which is neither a trivial cylinder nor stable has positive area; and every floor has a component which is not a trivial cylinder. The set `W` contains the
periodic orbits at the punctures of `B`. -/
theorem IsBuilding.exists_glue_stable [T2Space Q] [CompactSpace Q] (hB : B.IsBuilding κ δ) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o) :
    ∃ (W : Set Q) (𝒰 : Set (Q × Q)) (N : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S),
      IsOpen W ∧ IsOpen 𝒰 ∧ (∀ q, (q, q) ∈ 𝒰) ∧ (∀ z, N z ∈ 𝓝 z) ∧
      (∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, ∀ᶠ y in 𝓝[≠] z, B.u y ∈ W) ∧
      (∀ z ∈ (NodedSurface.sigma Y).nodalPts, z ∉ B.punct → B.u z ∈ W) ∧
      (∀ z ∈ B.punct, ∀ P, B.orbit z = some P → ∀ γ ∈ P.1.reps, range γ.1 ⊆ W) ∧
      ∀ (𝒟 : MultiDisks Y) (_ : ∀ c x, Sigma.mk c '' (𝒟 c).cdisk x 1 ⊆ N ⟨c, x.1⟩) (a : MultiPar Y) (r : Fin B.top → ℝ)
        {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c)) (_ : ∀ c, PreservesOrientation (Y c) (k c))
        (_ : B.Admissible a r) (_ : ∀ c, LongNecks (a c)) (_ : B.neg ∪ B.mark ∪ B.pos ⊆ 𝒟.core a) (u₁ : (NodedSurface.sigma Y).S → Q)
        (_ : B.IsEndMapOf κ δ u₁) (_ : ∀ p ∉ B.punct, (B.u p, u₁ p) ∈ 𝒰) (a' : (𝒟.glued a hk).S → ℝ) (u' : (𝒟.glued a hk).S → Q)
        (_ : (B.glue 𝒟 a r hk a' u').IsRegular κ δ) (_ : GlueMaps 𝒟 a hk W B.punct (B.glue 𝒟 a r hk a' u').punct u₁ u'),
        (∀ ζ, 0 ≤ (B.glue 𝒟 a r hk a' u').area ζ) ∧
        (∀ ζ, ¬ (B.glue 𝒟 a r hk a' u').IsTrivialCyl ζ → (B.glue 𝒟 a r hk a' u').IsUnstable ζ → 0 < (B.glue 𝒟 a r hk a' u').area ζ) ∧
        ∀ i ≤ (B.glue 𝒟 a r hk a' u').top, ∃ ζ, (B.glue 𝒟 a r hk a' u').floor ζ = i ∧ ¬ (B.glue 𝒟 a r hk a' u').IsTrivialCyl ζ := by
  classical
  obtain ⟨x₀, -, -⟩ := hB.nontrivial 0 (Nat.zero_le _)
  have hSne : Nonempty (NodedSurface.sigma Y).S := ⟨x₀⟩
  have hQ : Nonempty Q := ⟨B.u x₀⟩
  have hBs := hB.isShape
  have hBu := hB.isRegular.isEndMapOf hBs
  have hPf := hBs.finite_punct
  obtain ⟨Γ, hΓf, hΓr, hΓ⟩ := hB.exists_loops
  have hd := loopsApart_of_isReebLoop hΓr
  set F : Set Q := B.u '' (NodedSurface.sigma Y).nodalPts
  have hF : F.Finite := (NodedSurface.sigma Y).finite_nodalPts.image _
  obtain ⟨Wa, hWa, hΓWa, harea⟩ := SFT.exists_area_glue (H := H) hΓf hΓr hF
  obtain ⟨Wr, ρ, hρ⟩ := exists_deform hΓf hd
  -- the nodal values off the loops are separated from the loops
  obtain ⟨V, O, hV, hO, hΓV, hFO, hVO⟩ := normal_separation (isClosed_loopSet_empty hΓf) (hF.subset (sdiff_subset (t := loopSet Γ ∅))).isClosed
    disjoint_sdiff_right
  set W₀ := Wr ∩ V
  have hW₀ : IsOpen W₀ := hρ.isOpen.inter hV
  have hρ₀ : IsDeform Γ W₀ ρ := hρ.mono hW₀ (subset_inter hρ.subset hΓV) inter_subset_left
  have hWO : Disjoint W₀ O := hVO.mono_left inter_subset_right
  have hΓW : loopSet Γ F ⊆ Wa ∩ (W₀ ∪ O) := fun q hq => ⟨hΓWa hq, by
    by_cases h : q ∈ loopSet Γ ∅
    · exact Or.inl (hρ₀.subset h)
    · exact Or.inr (hFO ⟨hq.resolve_left fun h1 => h (Or.inl h1), h⟩)⟩
  have hW : IsOpen (Wa ∩ (W₀ ∪ O)) := hWa.inter (hW₀.union hO)
  obtain ⟨𝒰₁, A, hU₁, hdiag₁, hA1, hA2, hΦ⟩ := exists_nearTrivialization hΓf hΓ hBu.cont hW₀ hρ₀.subset
  obtain ⟨𝒰₂, hU₂, hdiag₂, hint⟩ := hB.exists_integral_eq hκ hδ
  have hFW : ∀ z ∈ (NodedSurface.sigma Y).nodalPts, B.u z ∈ Wa ∩ (W₀ ∪ O) := fun z hz => hΓW (Or.inr ⟨z, hz, rfl⟩)
  refine ⟨Wa ∩ (W₀ ∪ O), 𝒰₁ ∩ 𝒰₂, fun z => if z ∈ (NodedSurface.sigma Y).nodalPts then interior A else univ, hW, hU₁.inter hU₂,
    fun q => ⟨hdiag₁ q, hdiag₂ q⟩, fun z => ?_, fun z hz => ?_, fun z hz _ => hFW z hz,
    fun z hz P hP γ hγ => (hΓ.range_subset hz hP hγ).trans (Subset.trans (fun q hq => Or.inl (hq.resolve_right fun h => h)) hΓW), ?_⟩
  · by_cases hz : z ∈ (NodedSurface.sigma Y).nodalPts
    · simp only [if_pos hz]
      refine interior_mem_nhds.2 ?_
      by_cases ht : B.IsTrivialCyl z
      · exact hA1 z (ht.mem_punct hz)
      · exact hA2 z ht
    · simp only [if_neg hz]; exact univ_mem
  · by_cases hzP : z ∈ B.punct
    · exact hBu.endsIn hBs hκ hδ hΓ (F := F) z hzP _ hW hΓW
    · exact nhdsWithin_le_nhds ((hBu.cont.continuousAt (hPf.isClosed.isOpen_compl.mem_nhds hzP)).preimage_mem_nhds
        (hW.mem_nhds (hFW z (hz.resolve_left hzP))))
  intro 𝒟 h𝒟 a r k hk ho ha hc hfree u₁ hu₁ hn a' u' hreg hg
  set D := B.glue 𝒟 a r hk a' u' with hD
  have hDs : D.IsShape := hBs.glue hk ha hfree
  have hDu : D.IsEndMapOf κ δ u' := hreg.isEndMapOf hDs
  have hDP : D.punct = 𝒟.proj a hk '' (B.punct ∩ 𝒟.dom a) := hBs.glue_punct hk ha hfree
  have hPc : B.punct ∩ 𝒟.dom a ⊆ 𝒟.core a := hBs.punct_subset_core hfree
  have hDΓ : D.HasLoops Γ := fun ζ hζ P hP => by
    rw [hDP] at hζ
    obtain ⟨p, ⟨hp, hpd⟩, rfl⟩ := hζ
    exact hΓ p hp P ((hBs.glue_orbit hk hfree hpd).symm.trans hP)
  have hdA : (𝒟.core a)ᶜ ⊆ interior A := by
    rintro ⟨c, p⟩ hp
    obtain ⟨x, -, hx⟩ : ∃ x, (a c).at' x ≠ 0 ∧ p ∈ (𝒟 c).cdisk x 1 := by
      by_contra h
      exact hp fun x hx hpx => h ⟨x, hx, hpx⟩
    have hxn : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ (NodedSurface.sigma Y).nodalPts := nodal_piece.2 x.2
    exact (if_pos hxn : (if (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ (NodedSurface.sigma Y).nodalPts then interior A else univ) = interior A) ▸
      h𝒟 c x ⟨p, hx, rfl⟩
  have hPA : B.punct ⊆ interior A := fun z hz => mem_interior_iff_mem_nhds.2 (hA1 z hz)
  have : LocallyConnectedSpace (𝒟.glued a hk).S := ChartedSpace.locallyConnectedSpace E2 (𝒟.glued a hk).S
  have hareaB : ∀ {y p : (NodedSurface.sigma Y).S}, p ∈ connectedComponent y → B.area p = B.area y := fun {y p} h => by
    rw [BuildingData.area, BuildingData.area, connectedComponent_eq h]
  -- the areas
  have key : ∀ (ζ : (𝒟.glued a hk).S) (C : Set (NodedSurface.sigma Y).S), IsClopen C →
      (∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ connectedComponent ζ ↔ p ∈ C) → 0 ≤ D.area ζ ∧ (D.area ζ = 0 → ∀ y ∈ C, B.area y = 0) := fun ζ C hC h => by
    have h1 : D.area ζ = (NodedSurface.sigma Y).surfaceIntegral (C.indicator (pullOm H.om B.u)) :=
      ((harea 𝒟 a hk ho hκ (hu₁.isEndMap hBs hκ hδ) (hDu.isEndMap hDs hκ hδ) (hu₁.endsIn hBs hκ hδ hΓ) (hDu.endsIn hDs hκ hδ hDΓ)
        (hg.mono inter_subset_left)).1 _ C isClopen_connectedComponent hC h).trans (hint u₁ hu₁ (fun p hp => (hn p hp).2) C hC)
    obtain ⟨s, -, s2, s3⟩ := sum_components (hB.integrable hκ hδ hSne) hC
    have h2 : D.area ζ = ∑ y ∈ s, B.area y := h1.trans s3
    refine ⟨h2 ▸ Finset.sum_nonneg fun y _ => hB.area_nonneg y, fun h0 y hy => ?_⟩
    rw [h2, Finset.sum_eq_zero_iff_of_nonneg fun y _ => hB.area_nonneg y] at h0
    obtain ⟨w, ⟨hw, hyw⟩, -⟩ := s2 y hy
    rw [hareaB hyw, h0 w hw]
  have hlift : ∀ ζ : (𝒟.glued a hk).S, ∃ C : Set (NodedSurface.sigma Y).S, IsClopen C ∧
      ∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ connectedComponent ζ ↔ p ∈ C := fun ζ => MultiDisks.exists_lift hk isClopen_connectedComponent
  -- the constituents of an unstable component of area `0` are trivial cylinders
  have hconst : ∀ (ζ : (𝒟.glued a hk).S) (C : Set (NodedSurface.sigma Y).S), IsClopen C →
      (∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ connectedComponent ζ ↔ p ∈ C) → D.IsUnstable ζ → D.area ζ = 0 → ∀ y ∈ C, B.IsTrivialCyl y := fun ζ C hC h hζ h0 y hy => by
    have h1 := (key ζ C hC h).2 h0
    have h2 : ∀ p ∈ C, B.IsUnstable p → B.IsTrivialCyl p := fun p hp hu => by
      by_contra ht
      exact absurd (h1 p hp) (hB.stable p ht hu).ne'
    have hsp : D.special = 𝒟.proj a hk '' (B.neg ∪ B.mark ∪ B.pos) ∪ (𝒟.glued a hk).nodalPts := by
      rw [image_union, image_union]; rfl
    have hζ' : (𝒟.glued a hk).IsUnstableFor (𝒟.proj a hk '' (B.neg ∪ B.mark ∪ B.pos) ∪ (𝒟.glued a hk).nodalPts) ζ := by
      rw [← hsp]; exact hζ
    have h3 := MultiDisks.constituents_of_unstable hk ((hBs.finite_neg.union hBs.finite_mark).union hBs.finite_pos) hfree hc ζ hζ' fun p hp hpζ hu => by
      obtain ⟨hs, z, -, z', -, hne, hsp, -⟩ := h2 p ((h p hp).1 hpζ) hu
      exact ⟨hs, (congrArg ncard hsp).trans (ncard_pair hne)⟩
    obtain ⟨p, hp, hpy⟩ := exists_mem_dom (𝒟 := 𝒟) (a := a) (connectedComponent_isLocallyConstant y) y
    have hpy' : p ∈ connectedComponent y := hpy.mpr mem_connectedComponent
    have hpC : p ∈ C := hC.connectedComponent_subset hy hpy'
    obtain ⟨h4, h5⟩ := h3 p hp ((h p hp).2 hpC)
    exact (h2 p hpC (Or.inl ⟨h4, h5.le⟩)).of_mem (connectedComponent_eq hpy' ▸ mem_connectedComponent)
  -- such a component is a trivial cylinder
  have hcyl : ∀ (ζ : (𝒟.glued a hk).S) (C : Set (NodedSurface.sigma Y).S), IsClopen C →
      (∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ connectedComponent ζ ↔ p ∈ C) → D.IsUnstable ζ → (∀ y ∈ C, B.IsTrivialCyl y) → D.IsTrivialCyl ζ := fun ζ C hC h hζ ht => by
    obtain ⟨z, hz, z', hz', hzc, hzc', hzC, hzC', hne, P, hP, hP'⟩ := hB.exists_ends hk hfree hC h ht
    have hzd := MultiDisks.core_subset_dom hzc
    have hzd' := MultiDisks.core_subset_dom hzc'
    have hZ : 𝒟.proj a hk z ∈ D.posAll := by rw [hD, hBs.glue_posAll hk ha hfree]; exact ⟨z, ⟨hz, hzd⟩, rfl⟩
    have hZ' : 𝒟.proj a hk z' ∈ D.negAll := by rw [hD, hBs.glue_negAll hk ha hfree]; exact ⟨z', ⟨hz', hzd'⟩, rfl⟩
    have hZC := (h z hzd).2 hzC
    have hZC' := (h z' hzd').2 hzC'
    have hZne : 𝒟.proj a hk z ≠ 𝒟.proj a hk z' := fun e => hne (MultiDisks.injOn_core hk hzc hzc' e)
    have hpair : {𝒟.proj a hk z, 𝒟.proj a hk z'} ⊆ D.punct ∩ connectedComponent ζ := by
      rintro _ (rfl | rfl)
      exacts [⟨Or.inl hZ, hZC⟩, ⟨Or.inr hZ', hZC'⟩]
    have hpair' : {𝒟.proj a hk z, 𝒟.proj a hk z'} ⊆ D.special ∩ connectedComponent ζ :=
      hpair.trans (inter_subset_inter_left _ punct_subset_special)
    have hspf : D.special.Finite := ((hDs.finite_neg.union hDs.finite_mark).union hDs.finite_pos).union (𝒟.glued a hk).finite_nodalPts
    obtain ⟨hs, hsp⟩ : SimplyConnectedSpace (connectedComponent ζ) ∧ D.special ∩ connectedComponent ζ = {𝒟.proj a hk z, 𝒟.proj a hk z'} := by
      rcases hζ with ⟨h1, h2⟩ | ⟨-, h2⟩
      · exact ⟨h1, (eq_of_subset_of_ncard_le hpair' (by rw [ncard_pair hZne]; exact h2) (hspf.subset inter_subset_left)).symm⟩
      · exact absurd (h2 ▸ hpair' (mem_insert _ _)) (notMem_empty _)
    have hpunct : D.punct ∩ connectedComponent ζ = {𝒟.proj a hk z, 𝒟.proj a hk z'} :=
      Subset.antisymm ((inter_subset_inter_left _ punct_subset_special).trans hsp.subset) hpair
    have hCP : connectedComponent ζ \ {𝒟.proj a hk z, 𝒟.proj a hk z'} = connectedComponent ζ \ 𝒟.proj a hk '' (B.punct ∩ 𝒟.dom a) := by
      rw [← hpunct, sdiff_inter_self_eq_sdiff, hDP]
    obtain ⟨Φ, Φ1, Φ2, Φ3, Φ4⟩ := hΦ u₁ hu₁.cont fun p hp => (hn p hp).1
    have hcu : ∀ ζ' ∈ connectedComponent ζ, ζ' ∉ 𝒟.proj a hk '' (B.punct ∩ 𝒟.dom a) → ContinuousAt u' ζ' := fun ζ' _ h1 =>
      hDu.cont.continuousAt (hDs.finite_punct.isClosed.isOpen_compl.mem_nhds (by rw [hDP]; exact h1))
    have hnot : ∀ p ∈ 𝒟.dom a, p ∉ 𝒟.core a → 𝒟.proj a hk p ∉ D.punct := fun p hp hpc h1 =>
      hpc (hPc ⟨(hBs.proj_mem_glue_punct hk ha hfree hp).1 h1, hp⟩)
    have hneck : ∀ p ∈ 𝒟.dom a, p ∉ 𝒟.core a → 𝒟.proj a hk p ∈ connectedComponent ζ → u' (𝒟.proj a hk p) ∈ W₀ := by
      refine MultiDisks.neck_mem hk hPf hPc isOpen_interior hdA hW₀ hO hWO hcu (fun p hp hpc _ => (hg.neck p hp hpc (hnot p hp hpc)).2)
        (fun p hpc hpA hpP hpζ => ?_) ⟨z, hzc, hZC⟩
      have h1 := ht p ((h p (MultiDisks.core_subset_dom hpc)).1 hpζ)
      rw [hg.core p hpc hpP, ← Φ2 p h1 hpP]
      exact Φ4 p (interior_subset hpA) h1 hpP 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨f, f1, f2, f3, f4⟩ := MultiDisks.exists_glued_homotopy hk hPf (T := {y | B.IsTrivialCyl y}) isClopen_trivialCyl.isOpen
      (fun p hp hpζ => ht p ((h p hp).1 hpζ)) isOpen_interior hPA hdA hcu hg.core hneck Φ1 Φ2 Φ3
      fun y hy => Φ4 y (interior_subset hy)
    obtain ⟨γ, hγΓ, hγ⟩ := hΓ z (Or.inl hz) P hP
    have ho1 : D.orbit (𝒟.proj a hk z) = some P := (hBs.glue_orbit hk hfree hzd).trans hP
    have ho2 : D.orbit (𝒟.proj a hk z') = some P := (hBs.glue_orbit hk hfree hzd').trans hP'
    have hcont : ∀ w, ∀ᶠ y in 𝓝[≠] w, ContinuousAt D.a y ∧ ContinuousAt D.u y := fun w => (eventually_notMem hDs.finite_punct w).mono fun y hy =>
      ⟨hreg.continuousOn_a.continuousAt (hDs.finite_punct.isClosed.isOpen_compl.mem_nhds hy),
        hreg.continuousOn_u.continuousAt (hDs.finite_punct.isClosed.isOpen_compl.mem_nhds hy)⟩
    exact isTrivialCyl_of_deform hs hZ hZ' hZne hsp ho1 ho2 hκ (hδ (some P)) (hreg.end_pos _ hZ P ho1) (hreg.end_neg _ hZ' P ho2) (hcont _) (hcont _)
      hΓf hd hγ hγΓ hρ₀ (by rw [hCP]; exact f1) (by rw [hCP]; exact f2) (by rw [hCP]; exact f3)
      (f4 _ ⟨hZC, z, ⟨Or.inl hz, hzd⟩, rfl⟩) (f4 _ ⟨hZC', z', ⟨Or.inr hz', hzd'⟩, rfl⟩)
  refine ⟨fun ζ => ?_, fun ζ hnt hu => ?_, fun i hi => ?_⟩
  · obtain ⟨C, hC, h⟩ := hlift ζ
    exact (key ζ C hC h).1
  · obtain ⟨C, hC, h⟩ := hlift ζ
    refine lt_of_le_of_ne (key ζ C hC h).1 fun h0 => hnt (hcyl ζ C hC h hu (hconst ζ C hC h hu h0.symm))
  · obtain ⟨l, hl, hli⟩ := exists_floorIndex_eq (r := r) le_rfl hi
    obtain ⟨x, hx, hxt⟩ := hB.nontrivial l hl
    obtain ⟨p, hp, hpx⟩ := exists_mem_dom (𝒟 := 𝒟) (a := a) (connectedComponent_isLocallyConstant x) x
    have hpx' : p ∈ connectedComponent x := hpx.mpr mem_connectedComponent
    have hpt : ¬ B.IsTrivialCyl p := fun h => hxt (h.of_mem (connectedComponent_eq hpx' ▸ mem_connectedComponent))
    have hpl : B.floor p = l := (hB.floor_const.apply_eq_of_isPreconnected isPreconnected_connectedComponent hpx' mem_connectedComponent).trans hx
    refine ⟨𝒟.proj a hk p, (hBs.glue_floor hk ha hp).trans (by rw [hpl, hli]), fun ht => hpt ?_⟩
    obtain ⟨C, hC, h⟩ := hlift (𝒟.proj a hk p)
    have h0 : D.area (𝒟.proj a hk p) = 0 := SFT.BuildingData.area_eq_zero_of_isTrivialCyl hκ (hDu.isEndMap hDs hκ hδ) ht
    exact hconst _ C hC h ht.isUnstable h0 p ((h p hp).1 mem_connectedComponent)

/-- **The glued data are a stable building** if they are regular. The angles at the interfaces play no role for the neighbourhoods `W`, `𝒰`, `N z`: `B` may be replaced by the
data with other angles `A`, for example the ones which belong to `u₁`. The set `W` contains the periodic orbits at the punctures of `B`. -/
theorem IsBuilding.exists_glue_isBuilding [T2Space Q] [CompactSpace Q] (hB : B.IsBuilding κ δ) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o) :
    ∃ (W : Set Q) (𝒰 : Set (Q × Q)) (N : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S),
      IsOpen W ∧ IsOpen 𝒰 ∧ (∀ q, (q, q) ∈ 𝒰) ∧ (∀ z, N z ∈ 𝓝 z) ∧
      (∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, ∀ᶠ y in 𝓝[≠] z, B.u y ∈ W) ∧
      (∀ z ∈ (NodedSurface.sigma Y).nodalPts, z ∉ B.punct → B.u z ∈ W) ∧
      (∀ z ∈ B.punct, ∀ P, B.orbit z = some P → ∀ γ ∈ P.1.reps, range γ.1 ⊆ W) ∧
      ∀ (A : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → Set (E2 × E2)) (_ : { B with angle := A }.IsShape)
        (𝒟 : MultiDisks Y) (_ : ∀ c x, Sigma.mk c '' (𝒟 c).cdisk x 1 ⊆ N ⟨c, x.1⟩) (a : MultiPar Y) (r : Fin B.top → ℝ)
        {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c)) (_ : ∀ c, PreservesOrientation (Y c) (k c))
        (_ : B.Admissible a r) (_ : ∀ c, LongNecks (a c)) (_ : B.neg ∪ B.mark ∪ B.pos ⊆ 𝒟.core a) (u₁ : (NodedSurface.sigma Y).S → Q)
        (_ : B.IsEndMapOf κ δ u₁) (_ : ∀ p ∉ B.punct, (B.u p, u₁ p) ∈ 𝒰) (a' : (𝒟.glued a hk).S → ℝ) (u' : (𝒟.glued a hk).S → Q)
        (_ : ({ B with angle := A }.glue 𝒟 a r hk a' u').IsRegular κ δ)
        (_ : ∀ z z', ∀ v ∈ ({ B with angle := A }.glue 𝒟 a r hk a' u').angle z z', ∃ q, (𝒟.glued a hk).IsDirLimit u' z v.1 q ∧
          (𝒟.glued a hk).IsDirLimit u' z' v.2 q)
        (_ : GlueMaps 𝒟 a hk W B.punct ({ B with angle := A }.glue 𝒟 a r hk a' u').punct u₁ u'),
        ({ B with angle := A }.glue 𝒟 a r hk a' u').IsBuilding κ δ := by
  obtain ⟨W, 𝒰, N, h1, h2, h3, h4, h5, h6, h7, key⟩ := hB.exists_glue_stable hκ hδ
  refine ⟨W, 𝒰, N, h1, h2, h3, h4, h5, h6, h7, fun A hA 𝒟 h𝒟 a r k hk ho ha hc hfree u₁ hu₁ hn a' u' hreg hang hg => ?_⟩
  obtain ⟨g1, g2, g3⟩ := key 𝒟 h𝒟 a r hk ho ha hc hfree u₁ hu₁ hn a' u'
    ⟨hreg.continuousOn_a, hreg.continuousOn_u, hreg.regular, hreg.nodal, hreg.end_pos, hreg.end_neg⟩ hg
  exact (hA.glue hk ⟨ha.nonneg, ha.iface⟩ hfree).isBuilding hreg.continuousOn_a hreg.continuousOn_u hreg.regular hreg.nodal hreg.end_pos hreg.end_neg
    hang g1 g2 g3

/-- **Discs in given neighbourhoods** `N z` of the nodal points, with the properties of `IsBuilding.exists_disks_mapsTo`. -/
theorem IsBuilding.exists_disks_glue (hB : B.IsBuilding κ δ) {W : Set Q}
    (h1 : ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, ∀ᶠ y in 𝓝[≠] z, B.u y ∈ W)
    (h2 : ∀ z ∈ (NodedSurface.sigma Y).nodalPts, z ∉ B.punct → B.u z ∈ W) {N : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S}
    (hN : ∀ z, N z ∈ 𝓝 z) : ∃ 𝒟 : MultiDisks Y, (∀ c x, Sigma.mk c '' (𝒟 c).cdisk x 1 ⊆ N ⟨c, x.1⟩) ∧
      ∀ a : MultiPar Y, B.neg ∪ B.mark ∪ B.pos ⊆ 𝒟.core a ∧ ∀ p ∉ 𝒟.core a, p ∉ B.punct → B.u p ∈ W := by
  have hn : Disjoint (B.neg ∪ B.mark ∪ B.pos) (NodedSurface.sigma Y).nodalPts := hB.free_nodal
  have hN' : ∀ z, N z ∩ {y : (NodedSurface.sigma Y).S | z ∈ (NodedSurface.sigma Y).nodalPts → y ∉ B.punct → B.u y ∈ W} ∈ 𝓝 z := fun z => by
    refine inter_mem (hN z) ?_
    by_cases hz : z ∈ (NodedSurface.sigma Y).nodalPts
    · filter_upwards [eventually_nhdsWithin_iff.1 (h1 z (Or.inr hz))] with y hy _ hyP
      by_cases hyz : y = z
      · subst hyz; exact h2 y hz hyP
      · exact hy hyz
    · exact Filter.univ_mem' fun y h => absurd h hz
  obtain ⟨𝒟, -, -, -, h3, -, -, -, h4⟩ := exists_disks Y (F := ∅) (M := B.neg ∪ B.mark ∪ B.pos) finite_empty
    ((hB.finite_neg.union hB.finite_mark).union hB.finite_pos) (empty_disjoint _) hn (empty_disjoint _) hN'
  refine ⟨𝒟, fun c x => (h3 c x).trans inter_subset_left, fun a => ⟨MultiDisks.subset_core_of_disjoint fun c x => (h4 c x).symm, fun p hp hpP => ?_⟩⟩
  obtain ⟨c, p⟩ := p
  obtain ⟨x, -, hx⟩ : ∃ x, (a c).at' x ≠ 0 ∧ p ∈ (𝒟 c).cdisk x 1 := by
    by_contra h
    exact hp fun x hx hpx => h ⟨x, hx, hpx⟩
  exact (h3 c x ⟨p, hx, rfl⟩).2 (nodal_piece.2 x.2) hpP

omit [Finite I] in
theorem floorIndex_zero_fun {m i : ℕ} (hi : i ≤ m) : floorIndex (0 : Fin m → ℝ) i = i := by
  induction i with
  | zero => exact floorIndex_zero _
  | succ i ih => exact (floorIndex_succ_of_eq (r := (0 : Fin m → ℝ)) (m := ⟨i, hi⟩) rfl).trans (by rw [ih (by omega)])

/-- **An example** for the hypotheses of the two theorems: nothing is glued, `a = 0` and `r = 0`, with `u₁ = u`, for all discs and all open sets `W`. -/
theorem IsBuilding.glue_zero [T2Space Q] (hB : B.IsBuilding κ δ) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o) (𝒟 : MultiDisks Y) (W : Set Q) :
    ∃ (hk : ∀ c, (𝒟 c).AgreesOn (Y c).j) (a' : (𝒟.glued 0 hk).S → ℝ) (u' : (𝒟.glued 0 hk).S → Q), (∀ c, PreservesOrientation (Y c) (Y c).j) ∧
      B.Admissible 0 0 ∧ (∀ c, LongNecks ((0 : MultiPar Y) c)) ∧ B.neg ∪ B.mark ∪ B.pos ⊆ 𝒟.core 0 ∧ B.IsEndMapOf κ δ B.u ∧
      (B.glue 𝒟 0 0 hk a' u').IsRegular κ δ ∧ GlueMaps 𝒟 0 hk W B.punct (B.glue 𝒟 0 0 hk a' u').punct B.u u' := by
  let hk : ∀ c, (𝒟 c).AgreesOn (Y c).j := fun c => SmallDiskStructure.agreesOn_j
  have hc : 𝒟.core 0 = univ := eq_univ_of_forall fun p x hx => absurd rfl hx
  have hd : 𝒟.dom 0 = univ := eq_univ_of_forall fun p => MultiDisks.core_subset_dom (hc ▸ mem_univ p)
  have hBs := hB.isShape
  have hfree : B.neg ∪ B.mark ∪ B.pos ⊆ 𝒟.core 0 := hc ▸ subset_univ _
  have ha : B.Admissible (0 : MultiPar Y) (0 : Fin B.top → ℝ) := ⟨fun _ => le_rfl, fun z z' h m _ => by
    obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 h.1
    rw [MultiPar.at_mk]
    exact ⟨fun _ => rfl, fun _ => rfl⟩⟩
  let e : (𝒟.glued 0 hk).Iso (NodedSurface.sigma Y) := (𝒟.gluedZeroIso hk).symm
  have he : ∀ p, e.φ (𝒟.proj 0 hk p) = p := fun p => (𝒟.gluedZeroIso hk).symm_φ_apply p
  have he' : ∀ ζ, 𝒟.proj 0 hk (e.φ ζ) = ζ := fun ζ => (𝒟.gluedZeroIso hk).φ_symm_apply ζ
  have hP := (hB.pull e hκ hδ).isRegular
  refine ⟨hk, fun ζ => B.a (e.φ ζ), fun ζ => B.u (e.φ ζ), fun c i y _ => rfl, ha, fun c x hx => absurd rfl hx, hfree, hB.isRegular.isEndMapOf hBs, ?_, ?_⟩
  · set D := B.glue 𝒟 0 0 hk (fun ζ => B.a (e.φ ζ)) fun ζ => B.u (e.φ ζ) with hD
    have himg : ∀ A : Set (NodedSurface.sigma Y).S, 𝒟.proj 0 hk '' (A ∩ 𝒟.dom 0) = e.φ ⁻¹' A := fun A => by
      rw [hd, inter_univ]
      ext ζ
      exact ⟨fun ⟨p, hp, h⟩ => (show e.φ ζ ∈ A by rw [← h, he p]; exact hp), fun h => ⟨_, h, he' ζ⟩⟩
    have h1 : D.posAll = (B.pull e).posAll := by rw [hD, hBs.glue_posAll hk ha hfree, posAll_pull, himg]
    have h2 : D.negAll = (B.pull e).negAll := by rw [hD, hBs.glue_negAll hk ha hfree, negAll_pull, himg]
    have h3 : D.punct = (B.pull e).punct := by rw [punct, punct, h1, h2]
    have h4 : D.orbit = (B.pull e).orbit := funext fun ζ => by
      obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep hk ζ
      exact (hBs.glue_orbit hk hfree hp).trans (congrArg B.orbit (he p).symm)
    have h5 : D.floor = (B.pull e).floor := funext fun ζ => by
      obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep hk ζ
      exact (hBs.glue_floor hk ha hp).trans ((floorIndex_zero_fun (hB.floor_le p)).trans (congrArg B.floor (he p).symm))
    refine ⟨h3 ▸ hP.continuousOn_a, h3 ▸ hP.continuousOn_u, fun x hx => hP.regular x (h3 ▸ hx), fun x y h => hP.nodal x y ⟨h.1, h5 ▸ h.2⟩,
      fun z hz P hzP => hP.end_pos z (h1 ▸ hz) P (h4 ▸ hzP), fun z hz P hzP => hP.end_neg z (h2 ▸ hz) P (h4 ▸ hzP)⟩
  · exact ⟨fun p _ _ => congrArg B.u (he p), fun p hp => absurd (hc ▸ mem_univ p) hp, fun p _ hp => absurd (hc ▸ mem_univ p) hp⟩

end Glue

end BuildingData

end SFT
