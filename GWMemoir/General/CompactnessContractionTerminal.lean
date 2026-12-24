import GWMemoir.General.CompactnessContractionTransport
import GWMemoir.General.GenusTorus
import GWMemoir.General.Degeneration

/-!
# Components of the limit whose nodes are not resolved

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Remark 4.10.  Let the maps `U_n` on the glued surfaces
`Y_n` converge to `V`, and let `Z` be an open and closed part of the limit surface on which `V` is constant.  If no node between
`Z` and its complement is resolved in `Y_n`, then the points of `Z` give an open and closed part of `Y_n`, and for large `n` the
map `U_n` is constant on every component of this part: it takes its values in a ball of a chart of `Q`.  If no node on a
component `Z` is resolved, then `Z` is a component of `Y_n`, with the same special points.

## Main results

* `GluedPresentation.Unresolved`, `GluedPresentation.isClopen_image`: the part of `Y_n` which comes from `Z`.
* `GluedPresentation.isUnstable_of_unglued`: a component of the limit as a component of `Y_n`.
* `BubbleLimit.eventually_mem`: the values of `U_n` on the part which comes from `Z`.
* **`BubbleLimit.eventually_constant`**: the maps `U_n` are constant on the components of this part.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter Metric Function Module

noncomputable section

namespace GWMemoir.General

variable {m : ℕ}

/-! ## 1. The part of the glued surface which comes from a union of components -/

namespace GluedPresentation

variable {X : NodalSurface m} {Y : ℕ → NodalSurface m} (P : GluedPresentation X Y)

/-- The discs are contained in the components. -/
lemma cdisk_subset {𝒟 : SmallDiskStructure X} {Z : Set X.S} (hZ : IsClopen Z) (x : nodalPts X) {p : X.S}
    (hp : p ∈ 𝒟.cdisk x 1) : p ∈ Z ↔ x.1 ∈ Z := by
  have h1 := (SmallDiskStructure.isPreconnected_cdisk (𝒟 := 𝒟) x)
  have h2 := SmallDiskStructure.self_mem_cdisk (𝒟 := 𝒟) x zero_le_one
  exact ⟨fun h => h1.subset_isClopen hZ ⟨p, hp, h⟩ h2, fun h => h1.subset_isClopen hZ ⟨_, h2, h⟩ hp⟩

/-- No node between `Z` and its complement is resolved in `Y_n`. -/
def Unresolved (Z : Set X.S) (n : ℕ) : Prop :=
  ∀ x : nodalPts X, x.1 ∈ Z → (partner x).1 ∈ Z ∨ (P.c n).at' x = 0

variable {P}

lemma Unresolved.compl {Z : Set X.S} {n : ℕ} (h : P.Unresolved Z n) : P.Unresolved Zᶜ n := fun x hx => by
  by_cases h1 : (partner x).1 ∈ Z
  · right
    rcases h _ h1 with h2 | h2
    · rw [partner_partner] at h2; exact absurd h2 hx
    · rwa [PlumbingPar.at_partner] at h2
  · exact Or.inl h1

lemma Unresolved.mem_of_toY_eq {Z : Set X.S} (hZ : IsClopen Z) {n : ℕ} (h : P.Unresolved Z n) {p q : X.S}
    (hp : p ∈ P.𝒟.dom (P.c n)) (hq : q ∈ P.𝒟.dom (P.c n)) (he : P.toY n p = P.toY n q) (hpZ : p ∈ Z) : q ∈ Z := by
  rcases (toY_eq_iff hp hq).1 he with rfl | ⟨x, hx⟩
  · exact hpZ
  · have h1 := (cdisk_subset hZ x (SmallDiskStructure.disk_subset_cdisk _ _ hx.2.1)).1 hpZ
    exact (cdisk_subset hZ _ (SmallDiskStructure.disk_subset_cdisk _ _ hx.2.2.1)).2 ((h x h1).resolve_right hx.1)

lemma isOpen_image_toY {Z : Set X.S} (hZ : IsOpen Z) (n : ℕ) : IsOpen (P.toY n '' (Z ∩ P.𝒟.dom (P.c n))) := by
  have h1 : IsOpen (P.𝒟.proj (P.c n) '' (Z ∩ P.𝒟.dom (P.c n))) :=
    GluingRel.isOpen_image (G := P.𝒟.plumb (P.c n)) (hZ.inter (P.𝒟.plumb (P.c n)).isOpen_dom) inter_subset_right
  have h2 := (P.iso n).φ.toHomeomorph.isOpenMap _ h1
  rw [← image_comp] at h2
  exact h2

/-- **The part of `Y_n` which comes from `Z`** is open and closed. -/
theorem isClopen_image {Z : Set X.S} (hZ : IsClopen Z) {n : ℕ} (h : P.Unresolved Z n) :
    IsClopen (P.toY n '' (Z ∩ P.𝒟.dom (P.c n))) := by
  have h1 : (P.toY n '' (Z ∩ P.𝒟.dom (P.c n)))ᶜ = P.toY n '' (Zᶜ ∩ P.𝒟.dom (P.c n)) := by
    ext ζ
    constructor
    · intro hζ
      obtain ⟨p, hp, rfl⟩ := P.exists_toY n ζ
      exact ⟨p, ⟨fun hpZ => hζ ⟨p, ⟨hpZ, hp⟩, rfl⟩, hp⟩, rfl⟩
    · rintro ⟨p, ⟨hpZ, hp⟩, rfl⟩ ⟨q, ⟨hqZ, hq⟩, hqp⟩
      exact hpZ (h.mem_of_toY_eq hZ hq hp hqp hqZ)
  refine ⟨?_, isOpen_image_toY hZ.isOpen n⟩
  rw [← isOpen_compl_iff, h1]
  exact isOpen_image_toY hZ.compl.isOpen n

lemma toY_marked (n : ℕ) (i : Fin m) : P.toY n (X.marked i) = (Y n).marked i := (P.iso n).marked i

lemma continuousAt_toY {n : ℕ} {p : X.S} (hp : p ∈ P.𝒟.dom (P.c n)) : ContinuousAt (P.toY n) p :=
  (P.iso n).φ.continuous.continuousAt.comp (GluingRel.continuousAt_proj (G := P.𝒟.plumb (P.c n)) hp)

/-- **A component whose nodes are not resolved is a component of `Y_n`**, with the same special points. -/
theorem isUnstable_of_unglued {n : ℕ} {x₀ : X.S} (h : ∀ x : nodalPts X, x.1 ∈ connectedComponent x₀ → (P.c n).at' x = 0)
    (hun : X.IsUnstableComponent x₀) : (Y n).IsUnstableComponent (P.toY n x₀) := by
  have hZ : IsClopen (connectedComponent x₀) := isClopen_component x₀
  have hr : P.Unresolved (connectedComponent x₀) n := fun x hx => Or.inr (h x hx)
  have hd : ∀ p ∈ connectedComponent x₀, p ∈ P.𝒟.dom (P.c n) := fun p hp x h0 hpx =>
    h0 (h x ((cdisk_subset hZ x (SmallDiskStructure.cdisk_mono ((P.c n).norm_lt x).le hpx)).1 hp))
  have hinj : InjOn (P.toY n) (connectedComponent x₀) := fun p hp q hq he => by
    rcases (toY_eq_iff (hd p hp) (hd q hq)).1 he with h1 | ⟨x, hx⟩
    · exact h1
    · exact absurd (h x ((cdisk_subset hZ x (SmallDiskStructure.disk_subset_cdisk _ _ hx.2.1)).1 hp)) hx.1
  have hZd : connectedComponent x₀ ∩ P.𝒟.dom (P.c n) = connectedComponent x₀ := inter_eq_left.2 hd
  have hcl := isClopen_image hZ hr
  rw [hZd] at hcl
  have hcont : ContinuousOn (P.toY n) (connectedComponent x₀) := fun p hp => (continuousAt_toY (hd p hp)).continuousWithinAt
  have himg : P.toY n '' connectedComponent x₀ = connectedComponent (P.toY n x₀) := by
    refine Subset.antisymm ?_ (hcl.connectedComponent_subset ⟨x₀, mem_connectedComponent, rfl⟩)
    exact (isPreconnected_connectedComponent.image _ hcont).subset_connectedComponent ⟨x₀, mem_connectedComponent, rfl⟩
  -- the homeomorphism
  let f : connectedComponent x₀ → (Y n).S := fun p => P.toY n p.1
  have hf : Continuous f := hcont.restrict
  have hfi : Injective f := fun p q hpq => Subtype.ext (hinj p.2 q.2 hpq)
  haveI : CompactSpace (connectedComponent x₀) := isCompact_iff_compactSpace.1 hZ.isClosed.isCompact
  have hrange : range f = connectedComponent (P.toY n x₀) := by rw [← himg, image_eq_range]
  let e : connectedComponent x₀ ≃ₜ connectedComponent (P.toY n x₀) :=
    (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have hsp : (Y n).special ∩ connectedComponent (P.toY n x₀) = P.toY n '' (X.special ∩ connectedComponent x₀) := by
    rw [← himg]
    ext ζ
    constructor
    · rintro ⟨hs, p, hp, rfl⟩
      refine ⟨p, ⟨?_, hp⟩, rfl⟩
      rcases hs with ⟨i, hi⟩ | hs
      · rw [← toY_marked (P := P)] at hi
        have h1 := hr.mem_of_toY_eq hZ (hd p hp) (SmallDiskStructure.marked_mem_dom i) hi.symm hp
        exact Or.inl ⟨i, hinj h1 hp hi⟩
      · exact Or.inr ((toY_mem_nodalPts_iff (hd p hp)).1 hs)
    · rintro ⟨p, ⟨hs, hp⟩, rfl⟩
      refine ⟨?_, p, hp, rfl⟩
      rcases hs with ⟨i, rfl⟩ | hs
      · exact Or.inl ⟨i, (toY_marked n i).symm⟩
      · exact Or.inr ((toY_mem_nodalPts_iff (hd p hp)).2 hs)
  rcases hun with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨?_, ?_⟩
    · haveI := h1
      exact e.symm.toHomotopyEquiv.simplyConnectedSpace
    · rw [hsp, ncard_image_of_injOn (hinj.mono inter_subset_right)]; exact h2
  · refine Or.inr ⟨fun y a b => commute_of_homeomorph e.symm h1 y a b, ?_⟩
    rw [hsp, h2, image_empty]

end GluedPresentation

/-! ## 2. The maps on this part -/

section Maps

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}
variable {Y : ℕ → NodalSurface m} {D : GluedSeq Y} {U : ∀ n, (Y n).S → Q} {V : D.X.S → Q} {C : ℝ≥0∞}

/-- Holomorphic maps are continuous. -/
lemma IsHolSeq.continuous (hU : IsHolSeq om J U C) (n : ℕ) : Continuous (U n) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨φ, hφ, hp, -⟩ := p1so_exists_holChart (Y n) p
  have h1 := ((hU.hol n φ hφ).smooth.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hp))).continuousAt
  have h2 : ContinuousAt (fun q => U n (φ.symm (φ q))) p := ContinuousAt.comp (f := φ) h1 (φ.continuousAt hp)
  refine h2.congr ?_
  filter_upwards [φ.open_source.mem_nhds hp] with q hq
  rw [φ.left_inv hq]

/-- **The values of the maps** on the part which comes from `Z`. -/
theorem BubbleLimit.eventually_mem [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) (hU : IsHolSeq om J U C)
    (hB : BubbleLimit om J U D V) {Z : Set D.X.S} (hZ : IsClopen Z) {q : Q} (hV : ∀ p ∈ Z, V p = q)
    (hr : ∀ᶠ n in atTop, D.presentation.Unresolved Z n) {O : Set Q} (hO : O ∈ 𝓝 q) :
    ∀ᶠ n in atTop, ∀ p ∈ Z, p ∈ D.𝒟.dom (D.c n) → U n (D.presentation.toY n p) ∈ O := by
  classical
  obtain ⟨ε, hε0, hε'⟩ := exists_isSmallEnergy (om := om) hJ
  have hε := hε' ε hε0 le_rfl
  obtain ⟨O', hO'q, hO'c, hO'O⟩ := exists_mem_nhds_isClosed_subset hO
  haveI : Finite (nodalPts D.X) := (finite_nodalPts D.X).to_subtype
  -- the necks
  have hn : ∀ x : nodalPts D.X, ∃ ρ : ℝ, 0 < ρ ∧ (x.1 ∈ Z → ∀ᶠ n in atTop, ∀ z : ℂ, z ≠ 0 → ‖(D.c n).at' x‖ < ρ * ‖z‖ →
      ‖z‖ < ρ → U n (D.presentation.toY n ((D.𝒟.chart x).symm z)) ∈ O') := fun x => by
    by_cases hx : x.1 ∈ Z
    · have h0 : V ((D.𝒟.chart x).symm 0) = q := by
        rw [(attachDisk_nodal (𝒟 := D.𝒟) x).symm_zero]; exact hV _ hx
      obtain ⟨ρ, hρ, h1⟩ := (hB.neckData hU x).eventually_mem hε (O := O') (by
        change O' ∈ 𝓝 (V ((D.𝒟.chart x).symm 0)); rw [h0]; exact hO'q)
      exact ⟨ρ, hρ, fun _ => h1⟩
    · exact ⟨1, one_pos, fun h => absurd h hx⟩
  choose r hr0 hrn using hn
  obtain ⟨ρ, hρ, hρ1, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ x, ρ ≤ r x := by
    by_cases hne : Nonempty (nodalPts D.X)
    · obtain ⟨z₀, hz₀⟩ := Finite.exists_min r
      exact ⟨min 1 (r z₀), lt_min one_pos (hr0 z₀), min_le_left _ _, fun z => (min_le_right _ _).trans (hz₀ z)⟩
    · exact ⟨1, one_pos, le_rfl, fun x => absurd ⟨x⟩ hne⟩
  -- the compact part
  set K : Set D.X.S := Z ∩ Degeneration.compactPart D.𝒟 ρ with hK
  have hKc : IsCompact K := (Degeneration.isCompact_compactPart ρ).inter_left hZ.isClosed
  have hKe : ∀ᶠ n in atTop, ∀ p ∈ K, U n (D.presentation.toY n p) ∈ O' := by
    refine eventually_forall_of_prod hKc fun p hp => ?_
    have h1 := (hB.conv p (Degeneration.compactPart_notMem hρ hp.2)).tendsto
    rw [hV p hp.1] at h1
    exact h1.eventually hO'q
  have hnn : ∀ᶠ n in atTop, ∀ x : nodalPts D.X, x.1 ∈ Z → ∀ z : ℂ, z ≠ 0 → ‖(D.c n).at' x‖ < r x * ‖z‖ →
      ‖z‖ < r x → U n (D.presentation.toY n ((D.𝒟.chart x).symm z)) ∈ O' := by
    refine eventually_all.2 fun x => ?_
    by_cases hx : x.1 ∈ Z
    · exact (hrn x hx).mono fun n h _ => h
    · exact Eventually.of_forall fun n h => absurd h hx
  filter_upwards [hKe, hnn, hr] with n h1 h2 h3 p hp hpd
  refine hO'O ?_
  by_cases hpK : p ∈ Degeneration.compactPart D.𝒟 ρ
  · exact h1 p ⟨hp, hpK⟩
  have h4 : ∃ x, p ∈ D.𝒟.disk x ρ := by
    by_contra h; push Not at h; exact hpK h
  obtain ⟨x, hx⟩ := h4
  have hx1 : p ∈ D.𝒟.disk x 1 := SmallDiskStructure.disk_mono hρ1 hx
  have hxZ : x.1 ∈ Z := (GluedPresentation.cdisk_subset hZ x (SmallDiskStructure.disk_subset_cdisk _ _ hx1)).1 hp
  have hpz : (D.𝒟.chart x).symm (D.𝒟.chart x p) = p := (D.𝒟.chart x).left_inv hx.1
  by_cases hc : (D.c n).at' x = 0
  · -- the node is not resolved
    have h5 : ∀ z : ℂ, z ≠ 0 → ‖z‖ < r x → U n (D.presentation.toY n ((D.𝒟.chart x).symm z)) ∈ O' := fun z hz hzr =>
      h2 x hxZ z hz (by rw [hc, norm_zero]; exact mul_pos (hr0 x) (norm_pos_iff.2 hz)) hzr
    by_cases hz0 : D.𝒟.chart x p = 0
    · have hpx : p = x.1 := by rw [← hpz, hz0]; exact (attachDisk_nodal (𝒟 := D.𝒟) x).symm_zero
      have h6 : ContinuousAt (fun z => U n (D.presentation.toY n ((D.𝒟.chart x).symm z))) 0 := by
        have a1 : ContinuousAt (D.𝒟.chart x).symm 0 :=
          (D.𝒟.chart x).continuousAt_symm (D.𝒟.target x (mem_closedBall_self zero_le_one))
        have a2 : ContinuousAt (D.presentation.toY n) ((D.𝒟.chart x).symm 0) := by
          rw [(attachDisk_nodal (𝒟 := D.𝒟) x).symm_zero, ← hpx]
          exact GluedPresentation.continuousAt_toY hpd
        exact (hU.continuous n).continuousAt.comp (ContinuousAt.comp (f := (D.𝒟.chart x).symm) a2 a1)
      have h7 : Tendsto (fun z => U n (D.presentation.toY n ((D.𝒟.chart x).symm z))) (𝓝[≠] (0 : ℂ))
          (𝓝 (U n (D.presentation.toY n p))) := by
        rw [← hpz, hz0]; exact h6.tendsto.mono_left nhdsWithin_le_nhds
      refine hO'c.mem_of_tendsto h7 ?_
      have h8 : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖z‖ < r x := by
        have : ball (0 : ℂ) (r x) ∈ 𝓝 0 := ball_mem_nhds _ (hr0 x)
        exact eventually_nhdsWithin_of_eventually_nhds (mem_of_superset this fun z hz => by simpa using hz)
      filter_upwards [h8, self_mem_nhdsWithin] with z hz hz0' using h5 z hz0' hz
    · have := h5 _ hz0 (hx.2.trans_le (hρr x))
      rwa [hpz] at this
  · -- the node is resolved
    have hcz := (SmallDiskStructure.mem_dom_iff (SmallDiskStructure.disk_subset_cdisk _ _ hx1)).1 hpd hc
    have hz0 : D.𝒟.chart x p ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hcz)
    by_cases hcρ : ‖(D.c n).at' x‖ < ρ * ‖D.𝒟.chart x p‖
    · have := h2 x hxZ _ hz0 (hcρ.trans_le (mul_le_mul_of_nonneg_right (hρr x) (norm_nonneg _))) (hx.2.trans_le (hρr x))
      rwa [hpz] at this
    · have hrel := SmallDiskStructure.relAt_trans hc hx1 hcz
      have hpart : (partner x).1 ∈ Z := (h3 x hxZ).resolve_right hc
      set p' := D.𝒟.trans (D.c n) x p with hp'
      have hp'd : p' ∈ D.𝒟.cdisk (partner x) 1 := SmallDiskStructure.disk_subset_cdisk _ _ hrel.2.2.1
      have h5 : D.presentation.toY n p = D.presentation.toY n p' :=
        (GluedPresentation.toY_eq_iff (P := D.presentation) hrel.mem_dom hrel.symm.mem_dom).2 (Or.inr ⟨x, hrel⟩)
      rw [h5]
      refine h1 p' ⟨(GluedPresentation.cdisk_subset hZ _ hp'd).2 hpart, fun y hy => ?_⟩
      obtain rfl : y = partner x := SmallDiskStructure.eq_of_mem (SmallDiskStructure.disk_subset_cdisk _ _
        (SmallDiskStructure.disk_mono hρ1 hy)) hp'd
      have h6 := hrel.2.2.2
      have h7 : ‖(D.c n).at' x‖ < ‖D.𝒟.chart x p‖ * ρ := by
        rw [← h6, norm_mul]; exact mul_lt_mul_of_pos_left hy.2 (norm_pos_iff.2 hz0)
      exact hcρ (by rw [mul_comm]; exact h7)

/-- **The maps are constant on the components of the part which comes from `Z`**, for large `n`. -/
theorem BubbleLimit.eventually_constant [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) (hU : IsHolSeq om J U C)
    (hB : BubbleLimit om J U D V) {Z : Set D.X.S} (hZ : IsClopen Z) {q : Q} (hV : ∀ p ∈ Z, V p = q)
    (hr : ∀ᶠ n in atTop, D.presentation.Unresolved Z n) :
    ∀ᶠ n in atTop, ∀ p ∈ Z, p ∈ D.𝒟.dom (D.c n) →
      ∀ ζ ∈ connectedComponent (D.presentation.toY n p), U n ζ = U n (D.presentation.toY n p) := by
  filter_upwards [hB.eventually_mem hJ hU hZ hV hr (centredBall_mem_nhds (E := E) q), hr] with n h1 h2 p hp hpd
  refine IsJHolMap.eq_of_mem_coordBall hJ.isTame (hU.hol n) (ball_chartRadius q) fun ζ hζ => ?_
  obtain ⟨p', ⟨hp', hpd'⟩, rfl⟩ := (GluedPresentation.isClopen_image hZ h2).connectedComponent_subset ⟨p, ⟨hp, hpd⟩, rfl⟩ hζ
  exact h1 p' hp' hpd'

end Maps

end GWMemoir.General
