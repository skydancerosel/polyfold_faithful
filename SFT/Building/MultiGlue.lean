import SFT.Building.EndSpaces
import SFT.Building.Building
import GWMemoir.General.GluedCharts
import GWMemoir.General.DiskStructureExists

/-!
# Gluing of noded surfaces which need not be connected

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 2.4 (the domains of buildings)
and Lecture 8.3 (the glued domains): the nodal pairs inside the floors and the pairs `{z, z'}` at the interfaces are all
glued by the same rule, with one parameter for each pair; the discs at the free punctures are not touched.

A noded surface is isomorphic to a finite disjoint union `NodedSurface.sigma Y` of surfaces which are connected after the
identification of the nodal pairs (`NodedSurface.exists_iso_sigma`).  Small disk structures, parameters and the gluing are
defined for each `Y c` as in `GWMemoir/General`, and put together here.

## Main definitions

* `MultiDisks Y`, `MultiPar Y`: a small disk structure and plumbing parameters for each `Y c`; `MultiPar.at' a z`: the parameter
  of the pair of the nodal point `z` of `sigma Y`.
* **`MultiDisks.glued 𝒟 a k hk`**: the glued surface with the almost complex structure induced by `k`.
* `MultiDisks.dom`, `MultiDisks.proj`: the part `S°` of `S` which remains, and the projection of `S°` onto the glued surface.
* `MultiDisks.Rel`: the gluing relation `z_x(p) z_y(q) = a_{x,y}`.
* `MultiDisks.core`: the complement of the closed discs at the glued nodal points.
* `MultiDisks.pushChart`: a chart of `S` in the core, as a chart of the glued surface.

## Main results

* `proj_eq_iff`, `exists_rep`: the glued surface is `S°` modulo `Rel`; `map_nhds_proj`,
  **`contMDiffAt_iff_comp_proj`**, `D_bijective`, **`D_J`**: the projection is a holomorphic local diffeomorphism.
* **`rel_polar_iff`**: in polar coordinates the relation is `s = s' + R`, `t = t' + ϑ`.
* **`mem_nodes_glued`**, `mem_nodalPts_glued`: the nodal pairs of the glued surface are the images of the pairs with parameter `0`.
* **`injOn_core`**, `core_subset_dom`, `disc_subset_core`: the projection embeds the core, which contains the discs at the
  remaining nodal pairs and all points and discs disjoint from the nodal discs (free punctures, marked points).
* **`pushChart_isHolChart`**: holomorphic coordinates at points of the core are holomorphic coordinates of the glued surface.
* `NodedSurface.sigmaIso`: isomorphisms of disjoint unions; `gluedZeroIso`: for `a = 0` the glued surface is `(S, k)`.
* `exists_descend`: locally constant functions with equal values at the glued pairs descend to the glued surface.
* **`exists_disks`**: small disk structures, and coordinates at finitely many free points, with disjoint discs which avoid
  finitely many marked points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {I : Type} [Finite I]

/-! ## 1. Definitions -/

section SigmaIso

variable {I' : Type} [Finite I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}

/-- The map of disjoint unions of a bijection `f` of the index sets and isomorphisms `Y c → Y' (f c)`. -/
def sigmaIsoEquiv (f : I ≃ I') (e : ∀ c, (Y c).Iso (Y' (f c))) : (Σ c, (Y c).S) ≃ Σ c, (Y' c).S :=
  Equiv.ofBijective (fun p => ⟨f p.1, (e p.1).φ p.2⟩) <| by
    constructor
    · rintro ⟨c, p⟩ ⟨c', q⟩ h
      obtain rfl : c = c' := f.injective (congrArg Sigma.fst h)
      exact congrArg (Sigma.mk c) ((e c).φ.injective (sigma_mk_injective (β := fun c => (Y' c).S) h))
    · rintro ⟨c, q⟩
      obtain ⟨c, rfl⟩ := f.surjective c
      exact ⟨⟨c, (e c).φ.symm q⟩, congrArg (Sigma.mk (f c)) ((e c).φ.apply_symm_apply q)⟩

theorem sigmaIsoEquiv_symm (f : I ≃ I') (e : ∀ c, (Y c).Iso (Y' (f c))) (c : I) (q : (Y' (f c)).S) :
    (sigmaIsoEquiv f e).symm ⟨f c, q⟩ = ⟨c, (e c).φ.symm q⟩ :=
  (Equiv.symm_apply_eq _).2 (congrArg (Sigma.mk (f c)) ((e c).φ.apply_symm_apply q).symm)

/-- **Isomorphisms of disjoint unions**: a bijection `f` of the index sets and isomorphisms `Y c → Y' (f c)`. -/
def NodedSurface.sigmaIso (f : I ≃ I') (e : ∀ c, (Y c).Iso (Y' (f c))) :
    NodedSurface.Iso (NodedSurface.sigma Y) (NodedSurface.sigma Y') where
  φ :=
    { toEquiv := sigmaIsoEquiv f e
      contMDiff_toFun := contMDiff_sigma_iff.2 fun c =>
        (contMDiff_sigmaMk (M := fun c => (Y' c).S) (J₀ := 𝓘(ℝ, E2)) (f c)).comp (e c).φ.contMDiff
      contMDiff_invFun := contMDiff_sigma_iff.2 fun c' => by
        obtain ⟨c, rfl⟩ := f.surjective c'
        exact ((contMDiff_sigmaMk (M := fun c => (Y c).S) (J₀ := 𝓘(ℝ, E2)) c).comp (e c).φ.symm.contMDiff).congr
          fun q => sigmaIsoEquiv_symm f e c q }
  holo x := by
    obtain ⟨c, x⟩ := x
    have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e c).φ x := ((e c).φ.contMDiff x).mdifferentiableAt (by simp)
    have h2 :=
      (contMDiff_sigmaMk (M := fun c => (Y' c).S) (J₀ := 𝓘(ℝ, E2)) (n := ∞) (f c) ((e c).φ x)).mdifferentiableAt (by simp)
    have h3 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sigmaIsoEquiv f e) (⟨c, x⟩ : Σ c, (Y c).S) : E2 →L[ℝ] E2) =
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e c).φ x := by
      refine (mfderiv_sigma (M := fun c => (Y c).S) (J₀ := 𝓘(ℝ, E2)) (J₁ := 𝓘(ℝ, E2)) (sigmaIsoEquiv f e) c x).trans ?_
      refine (mfderiv_comp x h2 h1).trans (ContinuousLinearMap.ext fun v => ?_)
      exact congrArg (fun T : E2 →L[ℝ] E2 => T ((show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e c).φ x) v))
        (mfderiv_sigmaMk (M := fun c => (Y' c).S) (J₀ := 𝓘(ℝ, E2)) (f c) ((e c).φ x))
    exact (congrArg (fun L : E2 →L[ℝ] E2 => L.comp ((Y c).j.J x)) h3).trans
      (((e c).holo x).trans (congrArg (fun L : E2 →L[ℝ] E2 => ((Y' (f c)).j.J ((e c).φ x)).comp L) h3).symm)
  nodes := by
    have h : ∀ c (q : Sym2 (Y c).S), Sym2.map (sigmaIsoEquiv f e) (Sym2.map (Sigma.mk c) q) =
        Sym2.map (Sigma.mk (f c)) (Sym2.map (e c).φ q) := fun c q => by
      rw [Sym2.map_map, Sym2.map_map]; rfl
    ext p
    constructor
    · rintro ⟨_, ⟨c, q, hq, rfl⟩, rfl⟩
      refine ⟨f c, Sym2.map (e c).φ q, ?_, h c q⟩
      rw [← (e c).nodes]; exact ⟨q, hq, rfl⟩
    · rintro ⟨c', q, hq, rfl⟩
      obtain ⟨c, rfl⟩ := f.surjective c'
      rw [← (e c).nodes] at hq
      obtain ⟨q, hq, rfl⟩ := hq
      exact ⟨_, ⟨c, q, hq, rfl⟩, h c q⟩

theorem NodedSurface.sigmaIso_apply (f : I ≃ I') (e : ∀ c, (Y c).Iso (Y' (f c))) (c : I) (p : (Y c).S) :
    (NodedSurface.sigmaIso f e).φ ⟨c, p⟩ = ⟨f c, (e c).φ p⟩ := rfl

end SigmaIso

/-- Small disk structures on all pieces. -/
abbrev MultiDisks (Y : I → NodalSurface 0) := ∀ c, SmallDiskStructure (Y c)

/-- Plumbing parameters `|a| < 1` for all nodal pairs. -/
abbrev MultiPar (Y : I → NodalSurface 0) := ∀ c, PlumbingPar (Y c)

variable {Y : I → NodalSurface 0}

theorem nodal_piece {z : (NodedSurface.sigma Y).S} : z ∈ (NodedSurface.sigma Y).nodalPts ↔ z.2 ∈ nodalPts (Y z.1) := by
  constructor
  · rintro ⟨_, ⟨c, q, hq, rfl⟩, hx⟩
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hx
    exact ⟨q, hq, ha⟩
  · rintro ⟨q, hq, hx⟩
    exact ⟨_, ⟨z.1, q, hq, rfl⟩, Sym2.mem_map.2 ⟨z.2, hx, rfl⟩⟩

/-- The nodal pairs of a disjoint union. -/
theorem mem_nodes_sigma {z z' : (NodedSurface.sigma Y).S} : s(z, z') ∈ (NodedSurface.sigma Y).nodes ↔
    ∃ c, ∃ x : nodalPts (Y c), z = ⟨c, x.1⟩ ∧ z' = ⟨c, (partner x).1⟩ := by
  constructor
  · rintro ⟨c, q, hq, h⟩
    induction q using Sym2.inductionOn with
    | _ p p' =>
      have h1 := mem_nodalPts_of_mem_nodes hq
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨c, ⟨p, h1.1⟩, rfl, congrArg (Sigma.mk c) (congrArg Subtype.val (mem_nodes_iff (x := ⟨p, h1.1⟩) (y := ⟨p', h1.2⟩).1 hq))⟩
      · refine ⟨c, ⟨p', h1.2⟩, rfl, congrArg (Sigma.mk c) (congrArg Subtype.val (mem_nodes_iff (x := ⟨p', h1.2⟩) (y := ⟨p, h1.1⟩).1 ?_))⟩
        rwa [Sym2.eq_swap]
  · rintro ⟨c, x, rfl, rfl⟩
    exact ⟨c, _, pair_mem x, rfl⟩

open Classical in
/-- The parameter of the pair of the nodal point `z`; `0` at the other points. -/
def MultiPar.at' (a : MultiPar Y) (z : (NodedSurface.sigma Y).S) : ℂ :=
  if h : z.2 ∈ nodalPts (Y z.1) then (a z.1).at' ⟨z.2, h⟩ else 0

theorem MultiPar.at_mk (a : MultiPar Y) {c : I} (x : nodalPts (Y c)) : a.at' ⟨c, x.1⟩ = (a c).at' x := dif_pos x.2

theorem MultiPar.at_eq_of_mem_nodes (a : MultiPar Y) {z z' : (NodedSurface.sigma Y).S}
    (h : s(z, z') ∈ (NodedSurface.sigma Y).nodes) : a.at' z = a.at' z' := by
  obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 h
  rw [a.at_mk, a.at_mk, PlumbingPar.at_partner]

/-- Parameters are the functions on the nodal pairs with values in the unit disc. -/
theorem MultiPar.exists_of_fun (f : (NodedSurface.sigma Y).S → ℂ) (h1 : ∀ z, ‖f z‖ < 1)
    (h2 : ∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → f z = f z') :
    ∃ a : MultiPar Y, ∀ z ∈ (NodedSurface.sigma Y).nodalPts, a.at' z = f z := by
  classical
  choose x hx using fun (c : I) (p : (Y c).nodes) => exists_nodeOf p
  refine ⟨fun c => ⟨fun p => f ⟨c, (x c p).1⟩, fun p => h1 _⟩, fun z hz => ?_⟩
  obtain ⟨c, z⟩ := z
  have hz' : z ∈ nodalPts (Y c) := nodal_piece.1 hz
  refine (MultiPar.at_mk _ (⟨z, hz'⟩ : nodalPts (Y c))).trans ?_
  change f ⟨c, (x c (nodeOf ⟨z, hz'⟩)).1⟩ = f ⟨c, z⟩
  have h3 := hx c (nodeOf ⟨z, hz'⟩)
  have h4 : (⟨z, hz'⟩ : nodalPts (Y c)) = x c (nodeOf ⟨z, hz'⟩) ∨ (⟨z, hz'⟩ : nodalPts (Y c)) = partner (x c (nodeOf ⟨z, hz'⟩)) := by
    have h5 : z ∈ (nodeOf (x c (nodeOf ⟨z, hz'⟩))).1 := by
      rw [h3, nodeOf_eq]; exact Sym2.mem_mk_left _ _
    rw [nodeOf_eq] at h5
    rcases Sym2.mem_iff.1 h5 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  rcases h4 with h | h
  · exact congrArg (fun y : nodalPts (Y c) => f ⟨c, y.1⟩) h.symm
  · have h6 : f ⟨c, z⟩ = f ⟨c, (partner (x c (nodeOf ⟨z, hz'⟩))).1⟩ := congrArg (fun y : nodalPts (Y c) => f ⟨c, y.1⟩) h
    rw [h6]
    exact h2 _ _ (mem_nodes_sigma.2 ⟨c, _, rfl, rfl⟩)

namespace MultiDisks

variable (𝒟 : MultiDisks Y) (a : MultiPar Y)

/-- `S°`: the discs `|z_x| ≤ |a_x|` at the glued nodal points are removed. -/
def dom : Set (NodedSurface.sigma Y).S := {p | p.2 ∈ (𝒟 p.1).dom (a p.1)}

/-- The relation `z_x(p) z_y(q) = a_{x,y}`. -/
def Rel (p q : (NodedSurface.sigma Y).S) : Prop :=
  ∃ c, ∃ x : nodalPts (Y c), ∃ p' q', p = ⟨c, p'⟩ ∧ q = ⟨c, q'⟩ ∧ (𝒟 c).RelAt (a c) x p' q'

variable {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c))

/-- **The glued surface.** -/
abbrev glued : NodedSurface := NodedSurface.sigma fun c => (𝒟 c).glueC (a c) (k c) (hk c)

/-- **The projection** `S° → S_a`, as a map on `S`. -/
def proj (p : (NodedSurface.sigma Y).S) : (𝒟.glued a hk).S := ⟨p.1, (𝒟 p.1).proj (a p.1) p.2⟩

/-- The complement of the closed discs at the glued nodal points. -/
def core : Set (NodedSurface.sigma Y).S := {p | ∀ x, (a p.1).at' x ≠ 0 → p.2 ∉ (𝒟 p.1).cdisk x 1}

variable {𝒟 a} {p q : (NodedSurface.sigma Y).S}

theorem proj_mk (c : I) (p : (Y c).S) : 𝒟.proj a hk ⟨c, p⟩ = ⟨c, (𝒟 c).proj (a c) p⟩ := rfl

theorem isOpen_dom : IsOpen (𝒟.dom a) := isOpen_sigma_iff.2 fun c => SmallDiskStructure.isOpen_dom (𝒟 := 𝒟 c) (c := a c)

theorem isOpen_core : IsOpen (𝒟.core a) := by
  refine isOpen_sigma_iff.2 fun c => ?_
  have : Sigma.mk c ⁻¹' (𝒟.core a) = ⋂ x : {x : nodalPts (Y c) // (a c).at' x ≠ 0}, ((𝒟 c).cdisk x.1 1)ᶜ := by
    ext p
    simp only [mem_iInter, Subtype.forall]
    exact ⟨fun h x hx h0 => h ⟨x, hx⟩ h0, fun h x h0 => h x.1 x.2 h0⟩
  rw [this]
  exact isOpen_iInter_of_finite fun x => (SmallDiskStructure.isClosed_cdisk _ le_rfl).isOpen_compl

theorem core_subset_dom : 𝒟.core a ⊆ 𝒟.dom a := fun _ hp x hx h =>
  hp x hx (SmallDiskStructure.cdisk_mono ((a _).norm_lt x).le h)

theorem Rel.symm (h : 𝒟.Rel a p q) : 𝒟.Rel a q p := by
  obtain ⟨c, x, p', q', rfl, rfl, h⟩ := h
  exact ⟨c, _, q', p', rfl, rfl, h.symm⟩

theorem Rel.not_mem_core (h : 𝒟.Rel a p q) : p ∉ 𝒟.core a := by
  obtain ⟨c, x, p', q', rfl, rfl, h⟩ := h
  exact fun h' => h' x h.1 (SmallDiskStructure.disk_subset_cdisk _ _ h.2.1)

theorem Rel.mem_dom (h : 𝒟.Rel a p q) : p ∈ 𝒟.dom a := by
  obtain ⟨c, x, p', q', rfl, rfl, h⟩ := h
  exact h.mem_dom

theorem Rel.proj_eq (h : 𝒟.Rel a p q) : 𝒟.proj a hk p = 𝒟.proj a hk q := by
  obtain ⟨c, x, p', q', rfl, rfl, h⟩ := h
  exact congrArg (Sigma.mk c) h.proj_eq

/-! ## 2. The projection -/

theorem proj_eq_iff (hp : p ∈ 𝒟.dom a) (hq : q ∈ 𝒟.dom a) : 𝒟.proj a hk p = 𝒟.proj a hk q ↔ p = q ∨ 𝒟.Rel a p q := by
  constructor
  · intro h
    obtain ⟨c, p⟩ := p
    obtain ⟨c', q⟩ := q
    obtain rfl : c = c' := congrArg Sigma.fst h
    have h1 : (𝒟 c).proj (a c) p = (𝒟 c).proj (a c) q := sigma_mk_injective (β := fun c => (𝒟 c).Glued (a c)) h
    rcases (SmallDiskStructure.proj_eq_iff hp hq).1 h1 with rfl | ⟨x, h2⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨c, x, p, q, rfl, rfl, h2⟩
  · rintro (rfl | h)
    · rfl
    · exact h.proj_eq hk

/-- Each point of the glued surface comes from `S°`. -/
theorem exists_rep (ζ : (𝒟.glued a hk).S) : ∃ p ∈ 𝒟.dom a, 𝒟.proj a hk p = ζ := by
  obtain ⟨c, ζ⟩ := ζ
  obtain ⟨p, hp, h⟩ := GluingRel.exists_rep (G := (𝒟 c).plumb (a c)) ζ
  exact ⟨⟨c, p⟩, hp, congrArg (Sigma.mk c) h⟩

/-- **The projection embeds the core.** -/
theorem injOn_core : InjOn (𝒟.proj a hk) (𝒟.core a) := fun _ hp _ hq h =>
  ((proj_eq_iff hk (core_subset_dom hp) (core_subset_dom hq)).1 h).resolve_right fun h => h.not_mem_core hp

/-- A point of the core is identified with no other point. -/
theorem eq_of_proj_eq (hp : p ∈ 𝒟.core a) (hq : q ∈ 𝒟.dom a) (h : 𝒟.proj a hk p = 𝒟.proj a hk q) : p = q :=
  ((proj_eq_iff hk (core_subset_dom hp) hq).1 h).resolve_right fun h => h.not_mem_core hp

theorem nhds_mk (c : I) (p : (Y c).S) :
    𝓝 (⟨c, p⟩ : (NodedSurface.sigma Y).S) = (𝓝 p).map fun q => (⟨c, q⟩ : (NodedSurface.sigma Y).S) :=
  ((IsOpenEmbedding.sigmaMk (σ := fun c => (Y c).S) (i := c)).map_nhds_eq p).symm

theorem map_nhds_proj (hp : p ∈ 𝒟.dom a) : (𝓝 p).map (𝒟.proj a hk) = 𝓝 (𝒟.proj a hk p) := by
  obtain ⟨c, p⟩ := p
  have h1 : (𝓝 p).map ((𝒟 c).proj (a c)) = 𝓝 ((𝒟 c).proj (a c) p) := GluingRel.map_nhds_proj (G := (𝒟 c).plumb (a c)) hp
  have h2 : 𝓝 (𝒟.proj a hk ⟨c, p⟩) = (𝓝 ((𝒟 c).proj (a c) p)).map fun q => (⟨c, q⟩ : (𝒟.glued a hk).S) :=
    ((IsOpenEmbedding.sigmaMk (σ := fun c => (𝒟 c).Glued (a c)) (i := c)).map_nhds_eq _).symm
  rw [h2, ← h1, Filter.map_map]
  exact (congrArg (Filter.map (𝒟.proj a hk)) (nhds_mk c p)).trans Filter.map_map

theorem eventually_nhds_proj (hp : p ∈ 𝒟.dom a) {P : (𝒟.glued a hk).S → Prop} :
    (∀ᶠ ζ in 𝓝 (𝒟.proj a hk p), P ζ) ↔ ∀ᶠ q in 𝓝 p, P (𝒟.proj a hk q) := by
  rw [← map_nhds_proj hk hp, eventually_map]

theorem continuousAt_proj (hp : p ∈ 𝒟.dom a) : ContinuousAt (𝒟.proj a hk) p := (map_nhds_proj hk hp).le

/-- Continuity of maps on the glued surface. -/
theorem continuousAt_iff_comp_proj {N : Type*} [TopologicalSpace N] {f : (𝒟.glued a hk).S → N} (hp : p ∈ 𝒟.dom a) :
    ContinuousAt f (𝒟.proj a hk p) ↔ ContinuousAt (f ∘ 𝒟.proj a hk) p := by
  rw [ContinuousAt, ContinuousAt, ← map_nhds_proj hk hp, tendsto_map'_iff]; rfl

theorem isOpen_image {U : Set (NodedSurface.sigma Y).S} (hU : IsOpen U) (h : U ⊆ 𝒟.dom a) : IsOpen (𝒟.proj a hk '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  rw [← map_nhds_proj hk (h hp)]
  exact image_mem_map (hU.mem_nhds hp)

section Smooth

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : Type} [TopologicalSpace N] [ChartedSpace F N]

/-- **Smoothness of a map on the glued surface is tested on `S`.** -/
theorem contMDiffAt_iff_comp_proj {f : (𝒟.glued a hk).S → N} {n : ℕ∞} (hp : p ∈ 𝒟.dom a) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) n f (𝒟.proj a hk p) ↔ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) n (f ∘ 𝒟.proj a hk) p := by
  obtain ⟨c, p⟩ := p
  refine (contMDiffAt_sigma_iff (M := fun c => (𝒟 c).Glued (a c)) (i := c)).trans ?_
  refine (GluingRel.contMDiffAt_iff_comp_proj (G := (𝒟 c).plumb (a c)) hp).trans ?_
  exact (contMDiffAt_sigma_iff (M := fun c => (Y c).S) (i := c) (f := f ∘ 𝒟.proj a hk)).symm

theorem contMDiffAt_proj (hp : p ∈ 𝒟.dom a) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (𝒟.proj a hk) p :=
  (contMDiffAt_iff_comp_proj hk (f := id) (n := ⊤) hp).1 contMDiffAt_id

theorem mdifferentiableAt_proj (hp : p ∈ 𝒟.dom a) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.proj a hk) p :=
  (contMDiffAt_proj hk hp).mdifferentiableAt (by simp)

variable (𝒟 a) in
/-- The differential of the projection. -/
def D (p : (NodedSurface.sigma Y).S) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟.proj a hk) p

theorem D_mk {c : I} {p : (Y c).S} (hp : p ∈ (𝒟 c).dom (a c)) : 𝒟.D a hk ⟨c, p⟩ = ((𝒟 c).plumb (a c)).dproj p := by
  refine (mfderiv_sigma (M := fun c => (Y c).S) (J₀ := 𝓘(ℝ, E2)) (J₁ := 𝓘(ℝ, E2)) (𝒟.proj a hk) c p).trans ?_
  have h1 := GluingRel.mdifferentiableAt_proj (G := (𝒟 c).plumb (a c)) hp
  have h2 := (contMDiff_sigmaMk (M := fun c => (𝒟 c).Glued (a c)) (J₀ := 𝓘(ℝ, E2)) (n := ∞) c
        ((𝒟 c).proj (a c) p)).mdifferentiableAt (by simp)
  refine (mfderiv_comp p h2 h1).trans ?_
  refine ContinuousLinearMap.ext fun v => ?_
  exact congrArg (fun T : E2 →L[ℝ] E2 => T (((𝒟 c).plumb (a c)).dproj p v))
    (mfderiv_sigmaMk (M := fun c => (𝒟 c).Glued (a c)) (J₀ := 𝓘(ℝ, E2)) c ((𝒟 c).proj (a c) p))

/-- **The projection is a local diffeomorphism.** -/
theorem D_bijective (hp : p ∈ 𝒟.dom a) : Bijective (𝒟.D a hk p) := by
  obtain ⟨c, p⟩ := p
  rw [D_mk hk hp]
  exact GluingRel.mfderiv_proj_bijective hp

/-- The surface `S` with the almost complex structure `k`. -/
abbrev withK (k : ∀ c, AlmostComplexStructure E2 (Y c).S) : NodedSurface := NodedSurface.sigma fun c => withJ (Y c) (k c)

/-- **The projection is holomorphic.** -/
theorem D_J (hp : p ∈ 𝒟.dom a) (v : E2) :
    𝒟.D a hk p ((withK k).j.J p v) = (𝒟.glued a hk).j.J (𝒟.proj a hk p) (𝒟.D a hk p v) := by
  obtain ⟨c, p⟩ := p
  rw [D_mk hk hp]
  exact SmallDiskStructure.proj_holo (hk c) hp v

/-- A local inverse of the projection. -/
theorem exists_local_inverse (hp : p ∈ 𝒟.dom a) : ∃ g : (𝒟.glued a hk).S → (NodedSurface.sigma Y).S,
    g (𝒟.proj a hk p) = p ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g (𝒟.proj a hk p) ∧
      (∀ᶠ q in 𝓝 p, g (𝒟.proj a hk q) = q) ∧ ∀ᶠ ζ in 𝓝 (𝒟.proj a hk p), g ζ ∈ 𝒟.dom a ∧ 𝒟.proj a hk (g ζ) = ζ := by
  classical
  obtain ⟨c, p⟩ := p
  let e := GluingRel.loc (G := (𝒟 c).plumb (a c)) hp
  let g : (𝒟.glued a hk).S → (NodedSurface.sigma Y).S := fun ζ => if h : ζ.1 = c then ⟨c, e.symm (h ▸ ζ.2)⟩ else ⟨c, p⟩
  have hg : ∀ ζ : (𝒟 c).Glued (a c), g ⟨c, ζ⟩ = ⟨c, e.symm ζ⟩ := fun ζ => dif_pos rfl
  have h1 : ∀ᶠ q in 𝓝 (⟨c, p⟩ : (NodedSurface.sigma Y).S), g (𝒟.proj a hk q) = q := by
    refine (congrArg (fun F => ∀ᶠ q in F, g (𝒟.proj a hk q) = q) (nhds_mk c p)).mpr (eventually_map.2 ?_)
    filter_upwards [e.open_source.mem_nhds (GluingRel.mem_loc_source hp)] with q hq
    exact (hg _).trans (congrArg (Sigma.mk c) (e.left_inv hq))
  refine ⟨g, h1.self_of_nhds, ?_, h1, ?_⟩
  · refine (contMDiffAt_iff_comp_proj hk (n := ⊤) hp).2 (contMDiffAt_id.congr_of_eventuallyEq ?_)
    filter_upwards [h1] with q hq using hq
  · rw [eventually_nhds_proj hk hp]
    filter_upwards [h1, isOpen_dom.mem_nhds hp] with q hq hq'
    rw [hq]; exact ⟨hq', rfl⟩

/-- Differentiability on the glued surface is tested on `S`. -/
theorem mdifferentiableAt_iff_comp_proj {f : (𝒟.glued a hk).S → N} (hp : p ∈ 𝒟.dom a) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) f (𝒟.proj a hk p) ↔ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) (f ∘ 𝒟.proj a hk) p := by
  refine ⟨fun h => h.comp p (mdifferentiableAt_proj hk hp), fun h => ?_⟩
  obtain ⟨g, h1, h2, -, h4⟩ := exists_local_inverse hk hp
  have h5 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) (f ∘ 𝒟.proj a hk) (g (𝒟.proj a hk p)) := by rw [h1]; exact h
  refine (h5.comp _ (h2.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [h4] with ζ hζ
  simp only [comp_apply, hζ.2]

/-- The chain rule. -/
theorem mfderiv_comp_proj {f : (𝒟.glued a hk).S → N} (hp : p ∈ 𝒟.dom a)
    (hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) f (𝒟.proj a hk p)) (v : E2) :
    (show E2 →L[ℝ] F from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, F) (f ∘ 𝒟.proj a hk) p) v =
      (show E2 →L[ℝ] F from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, F) f (𝒟.proj a hk p)) (𝒟.D a hk p v) :=
  congrArg (fun T : E2 →L[ℝ] F => T v) (mfderiv_comp p hf (mdifferentiableAt_proj hk hp))

end Smooth

/-! ## 3. The gluing relation in polar coordinates -/

/-- **The gluing rule**: with `a_{x,y} = e^{-2π(R + iϑ)}`, the point with the positive polar coordinates `(s, t)` at `x`
and the point with the negative polar coordinates `(s', t')` at the partner `y` are identified if and only if
`s = s' + R` and `t = t' + ϑ` modulo `1`. -/
theorem rel_polar_iff {c : I} (x : nodalPts (Y c)) {R ϑ s t s' t' : ℝ} (ha : (a c).at' x = expPolar (R, ϑ)) (hs : 0 < s) (hs' : s' < 0) :
    𝒟.Rel a ⟨c, (𝒟 c).pt x (expPolar (s, t))⟩ ⟨c, (𝒟 c).pt (partner x) (expPolar (-(s', t')))⟩ ↔
      s = s' + R ∧ ∃ m : ℤ, t = t' + ϑ + m := by
  have hpi := Real.pi_pos
  have h1 : ‖expPolar (s, t)‖ < 1 := by
    rw [General.norm_expPolar', Real.exp_lt_one_iff]; nlinarith
  have h2 : ‖expPolar (-(s', t'))‖ < 1 := by
    rw [General.norm_expPolar', Real.exp_lt_one_iff]; simp only [Prod.fst_neg]; nlinarith
  have h3 := SmallDiskStructure.pt_mem_disk (𝒟 := 𝒟 c) (x := x) h1.le h1
  have h4 := SmallDiskStructure.pt_mem_disk (𝒟 := 𝒟 c) (x := partner x) h2.le h2
  rw [← gluing_rule_iff, ← ha]
  constructor
  · rintro ⟨c', x', p', q', h5, h6, h7⟩
    obtain rfl : c = c' := congrArg Sigma.fst h5
    obtain rfl := sigma_mk_injective h5
    obtain rfl := sigma_mk_injective h6
    obtain rfl := SmallDiskStructure.eq_of_mem (SmallDiskStructure.disk_subset_cdisk _ _ h3) (SmallDiskStructure.disk_subset_cdisk _ _ h7.2.1)
    have h8 := h7.2.2.2
    rwa [SmallDiskStructure.chart_pt h1.le, SmallDiskStructure.chart_pt h2.le] at h8
  · intro h
    refine ⟨c, x, _, _, rfl, rfl, by rw [ha]; exact expPolar_ne_zero _, h3, h4, ?_⟩
    rwa [SmallDiskStructure.chart_pt h1.le, SmallDiskStructure.chart_pt h2.le]

/-! ## 4. The nodal pairs of the glued surface -/

theorem nodal_mem_core {c : I} {x : nodalPts (Y c)} (h : (a c).at' x = 0) : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ 𝒟.core a := by
  intro y hy h1
  obtain rfl := SmallDiskStructure.eq_of_mem (SmallDiskStructure.self_mem_cdisk (𝒟 := 𝒟 c) x zero_le_one) h1
  exact hy h

theorem mem_core_of_at {z : (NodedSurface.sigma Y).S} (hz : z ∈ (NodedSurface.sigma Y).nodalPts) (h : a.at' z = 0) : z ∈ 𝒟.core a := by
  obtain ⟨c, z⟩ := z
  exact nodal_mem_core (x := ⟨z, nodal_piece.1 hz⟩) ((a.at_mk ⟨z, nodal_piece.1 hz⟩).symm.trans h)

/-- A nodal point lies in `S°` if and only if its pair is not glued. -/
theorem nodal_mem_dom_iff {z : (NodedSurface.sigma Y).S} (hz : z ∈ (NodedSurface.sigma Y).nodalPts) : z ∈ 𝒟.dom a ↔ a.at' z = 0 := by
  obtain ⟨c, z⟩ := z
  exact (SmallDiskStructure.nodal_mem_dom_iff (𝒟 := 𝒟 c) (c := a c) ⟨z, nodal_piece.1 hz⟩).trans
    (by rw [← a.at_mk ⟨z, nodal_piece.1 hz⟩])

/-- **The nodal pairs of the glued surface** are the images of the pairs with parameter `0`. -/
theorem mem_nodes_glued {ζ ζ' : (𝒟.glued a hk).S} : s(ζ, ζ') ∈ (𝒟.glued a hk).nodes ↔
    ∃ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes ∧ a.at' z = 0 ∧ 𝒟.proj a hk z = ζ ∧ 𝒟.proj a hk z' = ζ' := by
  constructor
  · rintro ⟨c, q, ⟨x, h0, rfl⟩, h⟩
    have h0' : a.at' ⟨c, (partner x).1⟩ = 0 := by rw [a.at_mk, PlumbingPar.at_partner]; exact h0
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨c, x.1⟩, ⟨c, (partner x).1⟩, mem_nodes_sigma.2 ⟨c, x, rfl, rfl⟩, (a.at_mk x).trans h0, rfl, rfl⟩
    · refine ⟨⟨c, (partner x).1⟩, ⟨c, x.1⟩, ?_, h0', rfl, rfl⟩
      exact mem_nodes_sigma.2 ⟨c, partner x, rfl, by rw [partner_partner]⟩
  · rintro ⟨z, z', hz, h0, rfl, rfl⟩
    obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 hz
    exact ⟨c, _, ⟨x, (a.at_mk x).symm.trans h0, rfl⟩, rfl⟩

theorem mem_nodalPts_glued {ζ : (𝒟.glued a hk).S} : ζ ∈ (𝒟.glued a hk).nodalPts ↔
    ∃ z ∈ (NodedSurface.sigma Y).nodalPts, a.at' z = 0 ∧ 𝒟.proj a hk z = ζ := by
  constructor
  · rintro ⟨e, he, hζ⟩
    obtain ⟨ζ', rfl⟩ := Sym2.mem_iff_exists.1 hζ
    obtain ⟨z, z', h1, h2, h3, -⟩ := (mem_nodes_glued hk).1 he
    exact ⟨z, ⟨_, h1, Sym2.mem_mk_left _ _⟩, h2, h3⟩
  · rintro ⟨z, ⟨e, he, hz⟩, h0, rfl⟩
    obtain ⟨z', rfl⟩ := Sym2.mem_iff_exists.1 hz
    exact ⟨_, (mem_nodes_glued hk).2 ⟨z, z', he, h0, rfl, rfl⟩, Sym2.mem_mk_left _ _⟩

/-- The disc at an unglued nodal point lies in the core. -/
theorem disc_subset_core {c : I} {x : nodalPts (Y c)} (h : (a c).at' x = 0) : Sigma.mk c '' (𝒟 c).cdisk x 1 ⊆ 𝒟.core a := by
  rintro _ ⟨p, hp, rfl⟩ y hy h1
  obtain rfl := SmallDiskStructure.eq_of_mem hp h1
  exact hy h

/-- A set disjoint from the nodal discs lies in the core. -/
theorem subset_core_of_disjoint {A : Set (NodedSurface.sigma Y).S} (h : ∀ c x, Disjoint A (Sigma.mk c '' (𝒟 c).cdisk x 1)) :
    A ⊆ 𝒟.core a := by
  rintro ⟨c, p⟩ hp x - h1
  exact Set.disjoint_left.1 (h c x) hp ⟨p, h1, rfl⟩

/-- The two points of a relation lie in the discs of the two points of a nodal pair. -/
theorem Rel.exists_discs (h : 𝒟.Rel a p q) : ∃ c, ∃ x : nodalPts (Y c), (a c).at' x ≠ 0 ∧
    p ∈ Sigma.mk c '' (𝒟 c).cdisk x 1 ∧ q ∈ Sigma.mk c '' (𝒟 c).cdisk (partner x) 1 := by
  obtain ⟨c, x, p', q', rfl, rfl, h⟩ := h
  exact ⟨c, x, h.1, ⟨p', SmallDiskStructure.disk_subset_cdisk _ _ h.2.1, rfl⟩,
    ⟨q', SmallDiskStructure.disk_subset_cdisk _ _ h.2.2.1, rfl⟩⟩

theorem isPreconnected_disc (c : I) (x : nodalPts (Y c)) :
    IsPreconnected (Sigma.mk c '' (𝒟 c).cdisk x 1 : Set (NodedSurface.sigma Y).S) := by
  rw [SmallDiskStructure.cdisk_eq_image le_rfl]
  refine IsPreconnected.image ?_ _ continuous_sigmaMk.continuousOn
  exact (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (SmallDiskStructure.continuousOn_pt x)

/-- **Functions on the glued surface.** A locally constant function `f` on `S` which has equal values at the two points of
each glued pair descends to the glued surface. -/
theorem exists_descend {R : Type*} {f : (NodedSurface.sigma Y).S → R} (hf : IsLocallyConstant f)
    (h : ∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → a.at' z ≠ 0 → f z = f z') :
    ∃ g : (𝒟.glued a hk).S → R, IsLocallyConstant g ∧ ∀ p ∈ 𝒟.dom a, g (𝒟.proj a hk p) = f p := by
  have h1 : ∀ p q, 𝒟.Rel a p q → f p = f q := by
    intro p q hpq
    obtain ⟨c, x, h0, hp, hq⟩ := hpq.exists_discs
    have h2 := hf.apply_eq_of_isPreconnected (isPreconnected_disc c x) hp
      ⟨x.1, SmallDiskStructure.self_mem_cdisk x zero_le_one, rfl⟩
    have h3 := hf.apply_eq_of_isPreconnected (isPreconnected_disc c (partner x)) hq
      ⟨_, SmallDiskStructure.self_mem_cdisk (partner x) zero_le_one, rfl⟩
    rw [h2, h3]
    exact h _ _ (mem_nodes_sigma.2 ⟨c, x, rfl, rfl⟩) (by rw [a.at_mk]; exact h0)
  choose rep hrep hrep' using exists_rep (𝒟 := 𝒟) (a := a) hk
  have key : ∀ p ∈ 𝒟.dom a, f (rep (𝒟.proj a hk p)) = f p := fun p hp => by
    rcases (proj_eq_iff hk (hrep _) hp).1 (hrep' _) with h2 | h2
    · rw [h2]
    · exact h1 _ _ h2
  refine ⟨fun ζ => f (rep ζ), (IsLocallyConstant.iff_eventually_eq _).2 fun ζ => ?_, key⟩
  obtain ⟨p, hp, rfl⟩ := exists_rep hk ζ
  rw [eventually_nhds_proj hk hp]
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 hf p, isOpen_dom.mem_nhds hp] with q hq hq'
  rw [key q hq', key p hp, hq]

/-! ## 5. Charts -/

section Charts

variable (𝒟 a) in
/-- The projection on the core as a partial homeomorphism. -/
def coreHomeo [Nonempty (NodedSurface.sigma Y).S] : OpenPartialHomeomorph (NodedSurface.sigma Y).S (𝒟.glued a hk).S :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict ((injOn_core hk).toPartialEquiv (𝒟.proj a hk) (𝒟.core a))
    (fun p hp => (continuousAt_proj hk (core_subset_dom hp)).continuousWithinAt)
    (by
      intro V hV
      obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
      have : ((injOn_core hk).toPartialEquiv (𝒟.proj a hk) (𝒟.core a)).source.domRestrict
          ((injOn_core hk).toPartialEquiv (𝒟.proj a hk) (𝒟.core a)) '' (Subtype.val ⁻¹' W) = 𝒟.proj a hk '' (𝒟.core a ∩ W) := by
        ext x
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨q, ⟨q.2, hq⟩, rfl⟩
        · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
          exact ⟨⟨q, h1⟩, h2, rfl⟩
      rw [this]
      exact isOpen_image hk (isOpen_core.inter hW) (inter_subset_left.trans core_subset_dom))
    isOpen_core

variable (𝒟 a) in
/-- **A chart `φ` of `S`, restricted to the core, as a chart of the glued surface.** -/
def pushChart [Nonempty (NodedSurface.sigma Y).S] (φ : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) :
    OpenPartialHomeomorph (𝒟.glued a hk).S ℂ := (𝒟.coreHomeo a hk).symm ≫ₕ φ

variable [Nonempty (NodedSurface.sigma Y).S] {φ : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ}

theorem coreHomeo_apply (p : (NodedSurface.sigma Y).S) : 𝒟.coreHomeo a hk p = 𝒟.proj a hk p := rfl

theorem coreHomeo_source : (𝒟.coreHomeo a hk).source = 𝒟.core a := rfl

theorem pushChart_proj (hp : p ∈ 𝒟.core a) : 𝒟.pushChart a hk φ (𝒟.proj a hk p) = φ p :=
  congrArg φ ((𝒟.coreHomeo a hk).left_inv hp)

theorem pushChart_symm (w : ℂ) : (𝒟.pushChart a hk φ).symm w = 𝒟.proj a hk (φ.symm w) := rfl

theorem pushChart_source : (𝒟.pushChart a hk φ).source = 𝒟.proj a hk '' (φ.source ∩ 𝒟.core a) := by
  ext ζ
  rw [pushChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(𝒟.coreHomeo a hk).symm ζ, ⟨h2, (𝒟.coreHomeo a hk).map_target h1⟩, (𝒟.coreHomeo a hk).right_inv h1⟩
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    refine ⟨(𝒟.coreHomeo a hk).map_source h2, ?_⟩
    change (𝒟.coreHomeo a hk).symm (𝒟.coreHomeo a hk p) ∈ φ.source
    rwa [(𝒟.coreHomeo a hk).left_inv h2]

theorem pushChart_target : (𝒟.pushChart a hk φ).target = {w ∈ φ.target | φ.symm w ∈ 𝒟.core a} := by
  rw [pushChart, OpenPartialHomeomorph.trans_target]; rfl

/-- If the closed disc of `φ` lies in the core, it is a disc of the chart of the glued surface. -/
theorem closedBall_subset_pushChart_target (h : closedBall 0 1 ⊆ φ.target) (h' : φ.symm '' closedBall 0 1 ⊆ 𝒟.core a) :
    closedBall 0 1 ⊆ (𝒟.pushChart a hk φ).target := fun w hw => by
  rw [pushChart_target]; exact ⟨h hw, h' ⟨w, hw, rfl⟩⟩

theorem pushChart_image (A : Set ℂ) : (𝒟.pushChart a hk φ).symm '' A = 𝒟.proj a hk '' (φ.symm '' A) := by
  rw [image_image]; rfl

theorem pushChart_polar (s : ℝ × ℝ) : (𝒟.glued a hk).polar (𝒟.pushChart a hk φ) s =
    𝒟.proj a hk ((NodedSurface.sigma Y).polar φ s) := rfl

theorem pushChart_mdifferentiableAt (hp : p ∈ 𝒟.core a) (h : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ p) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (𝒟.pushChart a hk φ) (𝒟.proj a hk p) := by
  refine (mdifferentiableAt_iff_comp_proj hk (core_subset_dom hp)).2 (h.congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_core.mem_nhds hp] with q hq using pushChart_proj hk hq

theorem mfderiv_pushChart (hp : p ∈ 𝒟.core a) (h : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ p) (v : E2) :
    (show E2 →L[ℝ] ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (𝒟.pushChart a hk φ) (𝒟.proj a hk p)) (𝒟.D a hk p v) =
      (show E2 →L[ℝ] ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ p) v := by
  rw [← mfderiv_comp_proj hk (core_subset_dom hp) (pushChart_mdifferentiableAt hk hp h)]
  have h1 : (𝒟.pushChart a hk φ ∘ 𝒟.proj a hk) =ᶠ[𝓝 p] φ := by
    filter_upwards [isOpen_core.mem_nhds hp] with q hq using pushChart_proj hk hq
  exact congrArg (fun T : E2 →L[ℝ] ℂ => T v) h1.mfderiv_eq

/-- **Holomorphic coordinates at the points of the core** are holomorphic coordinates of the glued surface. -/
theorem pushChart_isHolChart (hp : p ∈ 𝒟.core a) (h : (withK k).IsHolChart φ p) :
    (𝒟.glued a hk).IsHolChart (𝒟.pushChart a hk φ) (𝒟.proj a hk p) := by
  refine ⟨?_, (pushChart_proj hk hp).trans h.2.1, fun ζ hζ => ?_⟩
  · rw [pushChart_source]; exact ⟨p, ⟨h.1, hp⟩, rfl⟩
  · rw [pushChart_source] at hζ
    obtain ⟨q, ⟨hq, hq'⟩, rfl⟩ := hζ
    have h1 := h.2.2 q hq
    refine ⟨pushChart_mdifferentiableAt hk hq' h1.1, fun v => ?_⟩
    obtain ⟨w, rfl⟩ := (D_bijective hk (core_subset_dom hq')).2 v
    rw [← D_J hk (core_subset_dom hq')]
    exact (mfderiv_pushChart hk hq' h1.1 _).trans ((h1.2 w).trans
      (congrArg (fun z : ℂ => Complex.I * z) (mfderiv_pushChart hk hq' h1.1 w).symm))

/-- A holomorphic coordinate for `j` is one for `k` if `k = j` on its domain. -/
theorem isHolChart_withK {z : (NodedSurface.sigma Y).S} (h : (NodedSurface.sigma Y).IsHolChart φ z)
    (hφ : ∀ p ∈ φ.source, (k p.1).J p.2 = (Y p.1).j.J p.2) : (withK k).IsHolChart φ z :=
  ⟨h.1, h.2.1, fun y hy => ⟨(h.2.2 y hy).1, fun v => by
    have h1 : (withK k).j.J y = (NodedSurface.sigma Y).j.J y := hφ y hy
    rw [h1]; exact (h.2.2 y hy).2 v⟩⟩

end Charts

/-! ## 6. The parameter zero -/

/-- **For `a = 0`** the glued surface is `(S, k)`. -/
def gluedZeroIso (𝒟 : MultiDisks Y) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c)) :
    NodedSurface.Iso (withK k) (𝒟.glued 0 hk) :=
  NodedSurface.sigmaIso (Equiv.refl I) fun c => SmallDiskStructure.glueZeroIso (hk c)

theorem gluedZeroIso_apply (𝒟 : MultiDisks Y) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c))
    (p : (NodedSurface.sigma Y).S) : (𝒟.gluedZeroIso hk).φ p = 𝒟.proj 0 hk p := rfl

end MultiDisks

/-! ## 7. Existence of discs -/

/-- **Discs at the nodal points and at finitely many free points.** Let `N z` be neighbourhoods of the nodal points and of the
points `z` of a finite set `F` without nodal points, and `M` a finite set disjoint from both.  There are small disk structures and
holomorphic coordinates at the points of `F` with closed unit discs in `N z`, which are pairwise disjoint and disjoint from `M`. -/
theorem exists_disks (Y : I → NodalSurface 0) {F M : Set (NodedSurface.sigma Y).S} (hF : F.Finite) (hM : M.Finite)
    (hFn : Disjoint F (NodedSurface.sigma Y).nodalPts) (hMn : Disjoint M (NodedSurface.sigma Y).nodalPts) (hFM : Disjoint F M)
    {N : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S} (hN : ∀ z, N z ∈ 𝓝 z) :
    ∃ (𝒟 : MultiDisks Y) (free : (NodedSurface.sigma Y).S → OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ),
      (∀ z, (NodedSurface.sigma Y).IsHolChart (free z) z ∧ closedBall 0 2 ⊆ (free z).target) ∧
      (∀ z ∈ F, (free z).source ⊆ N z) ∧ (∀ c x, Sigma.mk c '' (𝒟 c).cdisk x 1 ⊆ N ⟨c, x.1⟩) ∧
      (∀ z ∈ F, ∀ z' ∈ F, z ≠ z' → Disjoint (free z).source (free z').source) ∧
      (∀ z ∈ F, ∀ c x, Disjoint (free z).source (Sigma.mk c '' (𝒟 c).cdisk x 1)) ∧
      (∀ z ∈ F, Disjoint (free z).source M) ∧ ∀ c x, Disjoint (Sigma.mk c '' (𝒟 c).cdisk x 1) M := by
  obtain ⟨V, hV, hVd⟩ := (hF.union (NodedSurface.sigma Y).finite_nodalPts).t2_separation
  have hW : ∀ z, z ∈ F ∪ (NodedSurface.sigma Y).nodalPts → N z ∩ V z ∩ Mᶜ ∈ 𝓝 z := fun z hz =>
    inter_mem (inter_mem (hN z) ((hV z).2.mem_nhds (hV z).1)) (hM.isClosed.isOpen_compl.mem_nhds fun h =>
      hz.elim (fun h' => Set.disjoint_left.1 hFM h' h) fun h' => Set.disjoint_left.1 hMn h h')
  have h1 : ∀ c, ∃ 𝒟 : SmallDiskStructure (Y c), ∀ x : nodalPts (Y c), 𝒟.cdisk x 1 ⊆ (fun p : (Y c).S => (⟨c, p⟩ : (NodedSurface.sigma Y).S)) ⁻¹' (N ⟨c, x.1⟩ ∩ V ⟨c, x.1⟩ ∩ Mᶜ) := by
    intro c
    obtain ⟨𝒟, h⟩ := exists_smallDiskStructure (Y c)
      (N := fun x => (fun p : (Y c).S => (⟨c, p⟩ : (NodedSurface.sigma Y).S)) ⁻¹' (N ⟨c, x.1⟩ ∩ V ⟨c, x.1⟩ ∩ Mᶜ)) fun x =>
        (continuous_sigmaMk (σ := fun c => (Y c).S) (i := c)).continuousAt.preimage_mem_nhds
          (hW ⟨c, x.1⟩ (Or.inr (nodal_piece.2 x.2)))
    exact ⟨𝒟, fun x p hp => h x hp.1⟩
  choose 𝒟 h𝒟 using h1
  have h2 : ∀ z, ∃ φ, (NodedSurface.sigma Y).IsHolChart φ z ∧ closedBall 0 2 ⊆ φ.target ∧ (z ∈ F → φ.source ⊆ N z ∩ V z ∩ Mᶜ) := by
    intro z
    by_cases hz : z ∈ F
    · obtain ⟨φ, h, h', h''⟩ := (NodedSurface.sigma Y).exists_small_chart z (hW z (Or.inl hz))
      exact ⟨φ, h, h', fun _ => h''⟩
    · obtain ⟨φ, h, h', -⟩ := (NodedSurface.sigma Y).exists_small_chart z univ_mem
      exact ⟨φ, h, h', fun h => absurd h hz⟩
  choose free h3 h4 h5 using h2
  refine ⟨𝒟, free, fun z => ⟨h3 z, h4 z⟩, fun z hz p hp => (h5 z hz hp).1.1, ?_, fun z hz z' hz' h => ?_, fun z hz c x => ?_,
    fun z hz => Set.disjoint_left.2 fun p hp => (h5 z hz hp).2, fun c x => ?_⟩
  · rintro c x _ ⟨p, hp, rfl⟩; exact (h𝒟 c x hp).1.1
  · exact (hVd (Or.inl hz) (Or.inl hz') h).mono (fun p hp => (h5 z hz hp).1.2) fun p hp => (h5 z' hz' hp).1.2
  · have hx : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ (NodedSurface.sigma Y).nodalPts := nodal_piece.2 x.2
    refine (hVd (Or.inl hz) (Or.inr hx) fun h => Set.disjoint_left.1 hFn hz (h ▸ hx)).mono (fun p hp => (h5 z hz hp).1.2) ?_
    rintro _ ⟨p, hp, rfl⟩; exact (h𝒟 c x hp).1.2
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩; exact (h𝒟 c x hp).2

end SFT
