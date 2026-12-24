import SFT.Building.EndReading
import SFT.Building.GluedFloors
import SFT.Building.MapSpaceExample
import SFT.Building.BuildingTower

/-!
# Gluing a building with maps

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.2 and 8.3, Definition 8.4; *Polyfold constructions for SFT*,
Definitions 3.12 and 3.19 for one interface; HWZ, *Applications of Polyfold Theory I*, (2.10) for the nodes.

A building with the floors `0, …, k` on a noded surface `S` has the gluing parameters `r = (r_m) ∈ [0, 1)^k` at the interfaces, `a_e`, `|a_e| < 1/2`, at the nodal
pairs `e` inside the floors, and a map `ũ = q_n + h` with the asymptotic constants `c_z`.  The interfaces have the index `m : Fin k`; the interface `m` lies between
the floors `m` and `m + 1`.

## Main definitions

* `FloorNode B`, `GSp δ hB N`: the nodal pairs inside the floors; the space of the triples `(r, a, ũ)`.
* **`glueDom`**: the `(r, a, ũ)` with `r_m = 0` or `φ(r_m) + c_{z'} - c_z > T_z (e⁴ - e)` for all pairs `(z, z')` at the interface `m` (`mem_glueDom_iff`).
* **`glPar x p`**: the gluing parameter of the nodal pair `p`; at an interface pair it is `a_z = ρ_T(r_m, c_{z'} - c_z) e^{-2πiϑ}`.  `gluePar x`: the plumbing parameters.
* `vecGlue`: the glued map `β(s - R/2) u + β(-(s - R/2)) u'` on the necks, `u` on the core, for maps into a vector space.
* **`glueMap`**: the glued map `w = ⊕̄(r, a, ũ)`, with the shift `s_i = φ(r_{b+1}) + ⋯ + φ(r_i)` on the floor `i`.
* **`glueBuilding`**: the glued building: the surface, the map, the floors and the angles.
* `IsIfaceRead`: a map on the glued surface has the coordinates `(r, c^x, c^y, m, ϑ, h)` on the discs of an interface pair.
* `glueLevel A w i`: the average `ℓ_i(w)` over the anchor set of the floor `i`.

## Main results

* **`isRelOpen_glueDom`**, `mem_glueDom_zero`, `exists_glueDom_of_small`: the domain is relatively open in the partial quadrant and contains `{r = 0}`.
* **`isScSmooth_glPar`**: the gluing parameters are sc-smooth functions of `(r, a, ũ)`; `glPar_iface_eq_zero_iff`, `admissible_gluePar`.
* `glueMap_core`, **`glueMap_neck`**: the formulas on the core and on the necks; `glueMap_proj_eq`: they agree at identified points.
* **`isNodeRead_glueMap`**, **`isIfaceRead_glueMap`**: the coordinates of the glued map on the discs at the nodes and at the interfaces; `ifNeck_eq_gluedFun`: on one neck
  it is the glued map of the orbit chapter.
* **`isShape_glueBuilding`**, **`isBuilding_glueBuilding`**: the glued building satisfies all conditions which do not concern the map; the conditions which remain.
* **`glueLevel_glueMap`**, **`glueMap_levels`**, **`r_eq_of_levels`**: `ℓ_i(w) = s_i + ℓ_i(ũ)`, and on the slice `ℓ(ũ) = 0` the parameters `r` are functions of the levels of `w`.
* **`exists_glueBuilding`**: for every building over a closed manifold there are such data with `0 < r_m` for all `m`; `exists_glue_ellipsoid`: an example with one
  interface pair.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General
open GWMemoir.Neck (fstSc sndSc expProfile glLength glTwist IsCutoff)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

/-! ## 1. The parameters and the domain -/

section Domain

variable (B) in
/-- The nodal pairs inside the floors. -/
abbrev FloorNode := {p : Sym2 (NodedSurface.sigma Y).S // p ∈ (NodedSurface.sigma Y).nodes ∧ ∀ y ∈ p, y ∉ B.punct}

instance : Finite (FloorNode B) :=
  ((NodedSurface.sigma Y).finite_nodes.subset fun _ h => h.1 : {p | p ∈ (NodedSurface.sigma Y).nodes ∧ ∀ y ∈ p, y ∉ B.punct}.Finite).to_subtype

instance : Fintype (FloorNode B) := Fintype.ofFinite _

/-- The interface of an interface pair. -/
def ifaceIdx {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀) (z : IfacePair B) : Fin B.top :=
  ⟨B.floor z.1.1, by have h1 := hB.floor_le z.1.2; have h2 := z.2.2; omega⟩

variable (δ) in
/-- **The space of the triples `(r, a, ũ)`**: the parameters of the interfaces, the gluing parameters of the nodal pairs inside the floors, and the map. -/
abbrev GSp (hB : B.IsBuilding 3 (δ.δ 0).δ) (N : ℕ) : ScBanach :=
  (ScBanach.const (Fin B.top → ℝ)).prod ((ScBanach.const (FloorNode B → ℂ)).prod (ZSp δ hB N))

variable (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-- The parameters `(c^x, c^y, m, ϑ)` of the map at an interface pair. -/
def ifPar (z : IfacePair B) (v : (ZSp δ hB N) 0) : W4 := (ZSp.par v).1 z

/-- The open set which cuts out the domain. -/
def glueOpen : Set ((GSp δ hB N) 0) :=
  {x | (∀ e, ‖x.2.1 e‖ < 1 / 2) ∧ (∀ m, x.1 m < 1) ∧ ∀ z : IfacePair B, (x.1 (ifaceIdx hB z), ifPar hB z x.2.2) ∈ parOpen (perOf B z.1.1)}

/-- **The domain `𝒱`.** -/
def glueDom : Set ((GSp δ hB N) 0) := glueOpen hB ∩ {x | ∀ m, 0 ≤ x.1 m}

variable {hB}

/-- **The conditions of the domain**: `|a_e| < 1/2`, `0 ≤ r_m < 1`, and `r_m = 0` or `φ(r_m) + c_{z'} - c_z > T_z(e⁴ - e)` for every pair at the interface `m`. -/
theorem mem_glueDom_iff {x : (GSp δ hB N) 0} : x ∈ glueDom hB ↔ (∀ e, ‖x.2.1 e‖ < 1 / 2) ∧ (∀ m, 0 ≤ x.1 m ∧ x.1 m < 1) ∧
    ∀ z : IfacePair B, x.1 (ifaceIdx hB z) = 0 ∨ perOf B z.1.1 * (Real.exp 4 - Real.exp 1) <
      expProfile (x.1 (ifaceIdx hB z)) + (((ZSp.par x.2.2).1 z).2.1 - ((ZSp.par x.2.2).1 z).1) := by
  have key : ∀ z : IfacePair B, 0 ≤ x.1 (ifaceIdx hB z) → x.1 (ifaceIdx hB z) < 1 →
      ((x.1 (ifaceIdx hB z), ifPar hB z x.2.2) ∈ parOpen (perOf B z.1.1) ↔ x.1 (ifaceIdx hB z) = 0 ∨
        perOf B z.1.1 * (Real.exp 4 - Real.exp 1) < expProfile (x.1 (ifaceIdx hB z)) + (((ZSp.par x.2.2).1 z).2.1 - ((ZSp.par x.2.2).1 z).1)) :=
    fun z h0 h1 => by
      have h2 := Set.ext_iff.1 (lengthDomain_eq (perOf_pos (B := B) z.1.1)) (x.1 (ifaceIdx hB z), ((ZSp.par x.2.2).1 z).2.1 - ((ZSp.par x.2.2).1 z).1)
      exact ⟨fun h => (h2.2 ⟨h, h0, h1⟩).2.2, fun h => (h2.1 ⟨h0, h1, h⟩).1⟩
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨h1, fun m => ⟨h4 m, h2 m⟩, fun z => (key z (h4 _) (h2 _)).1 (h3 z)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, fun m => (h2 m).2, fun z => (key z (h2 _).1 (h2 _).2).2 (h3 z)⟩, fun m => (h2 m).1⟩

theorem lengthDomain_of_mem {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) (z : IfacePair B) :
    (x.1 (ifaceIdx hB z), (ifPar hB z x.2.2).2.1 - (ifPar hB z x.2.2).1) ∈ lengthDomain (perOf B z.1.1) := by
  rw [lengthDomain_eq (perOf_pos z.1.1)]
  exact ⟨hx.1.2.2 z, hx.2 _, hx.1.2.1 _⟩

/-- The domain contains `{r = 0}`. -/
theorem mem_glueDom_zero {a : FloorNode B → ℂ} (ha : ∀ e, ‖a e‖ < 1 / 2) (v : (ZSp δ hB N) 0) : (((0 : Fin B.top → ℝ), a, v) : (GSp δ hB N) 0) ∈ glueDom hB :=
  mem_glueDom_iff.2 ⟨ha, fun _ => ⟨le_rfl, one_pos⟩, fun _ => Or.inl rfl⟩

lemma isScSmooth_gR : IsScSmooth (E := GSp δ hB N) (F := ScBanach.const (Fin B.top → ℝ)) univ fun x => x.1 := (fstSc _ _).isScSmooth (isScDomain_univ _)

lemma isScSmooth_gA : IsScSmooth (E := GSp δ hB N) (F := ScBanach.const (FloorNode B → ℂ)) univ fun x => x.2.1 :=
  ((fstSc _ _).comp (sndSc _ _)).isScSmooth (isScDomain_univ _)

lemma isScSmooth_gV : IsScSmooth (E := GSp δ hB N) (F := ZSp δ hB N) univ fun x => x.2.2 :=
  ((sndSc _ _).comp (sndSc _ _)).isScSmooth (isScDomain_univ _)

variable (hB) in
theorem isScSmooth_ifPar (z : IfacePair B) : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const W4) univ (ifPar hB z) := by
  let _ := hB.fintypeFree
  have h1 : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (NPar B)) univ fun v => ZSp.par v := (fstSc _ _).isScSmooth (isScDomain_univ _)
  exact isScSmooth_smooth_comp h1 (g := fun n : NPar B => n.1 z) ((contDiff_apply _ _ z).comp contDiff_fst)

/-- `(r_m, c^x, c^y, m, ϑ)` at an interface pair. -/
theorem isScSmooth_ifQ (z : IfacePair B) : IsScSmooth (E := GSp δ hB N) (F := ScBanach.const (ℝ × W4)) univ
    fun x => ((x.1 (ifaceIdx hB z), ifPar hB z x.2.2) : ℝ × W4) := by
  have hu := isScDomain_univ (GSp δ hB N)
  have h1 : IsScSmooth (E := GSp δ hB N) (F := ScBanach.const ℝ) univ fun x => x.1 (ifaceIdx hB z) :=
    isScSmooth_smooth_comp isScSmooth_gR (g := fun r : Fin B.top → ℝ => r (ifaceIdx hB z)) (contDiff_apply _ _ _)
  exact isScSmooth_pairConst hu h1 (IsScSmooth.comp hu (isScDomain_univ _) (isScSmooth_ifPar hB z) isScSmooth_gV (mapsTo_univ _ _))

variable (hB) in
theorem isOpen_glueOpen : IsOpen (glueOpen (N := N) hB) := by
  have h1 : Continuous fun x : (GSp δ hB N) 0 => x.2.1 := continuous_fst.comp continuous_snd
  have h2 : Continuous fun x : (GSp δ hB N) 0 => x.1 := continuous_fst
  refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
  · have : {x : (GSp δ hB N) 0 | ∀ e, ‖x.2.1 e‖ < 1 / 2} = ⋂ e, {x | ‖x.2.1 e‖ < 1 / 2} := by ext; simp
    refine this.symm.subst (motive := IsOpen) (isOpen_iInter_of_finite fun e => isOpen_lt ((continuous_apply e).comp h1).norm continuous_const)
  · have : {x : (GSp δ hB N) 0 | ∀ m, x.1 m < 1} = ⋂ m, {x | x.1 m < 1} := by ext; simp
    refine this.symm.subst (motive := IsOpen) (isOpen_iInter_of_finite fun m => isOpen_lt ((continuous_apply m).comp h2) continuous_const)
  · have : {x : (GSp δ hB N) 0 | ∀ z : IfacePair B, (x.1 (ifaceIdx hB z), ifPar hB z x.2.2) ∈ parOpen (perOf B z.1.1)} =
        ⋂ z : IfacePair B, (fun x : (GSp δ hB N) 0 => ((x.1 (ifaceIdx hB z), ifPar hB z x.2.2) : ℝ × W4)) ⁻¹' parOpen (perOf B z.1.1) := by ext; simp
    refine this.symm.subst (motive := IsOpen) (isOpen_iInter_of_finite fun z => (isOpen_parOpen _).preimage (continuous_of_isScSmooth (isScSmooth_ifQ z)))

variable (hB) in
/-- **The domain is relatively open in the partial quadrant `{r ≥ 0}`.** -/
theorem isRelOpen_glueDom : IsRelOpenInQuadrant (GSp δ hB N) {x | ∀ m, 0 ≤ x.1 m} (glueDom hB) :=
  ⟨(MPolyfold.isRelOpenInQuadrant_quadrant B.top ((ScBanach.const (FloorNode B → ℂ)).prod (ZSp δ hB N))).isPartialQuadrant, glueOpen hB, isOpen_glueOpen hB, rfl⟩

variable (hB) in
theorem isScDomain_glueDom : IsScDomain (GSp δ hB N) (glueDom hB) := (isRelOpen_glueDom hB).isScDomain

/-- For given `a` and `ũ` the domain contains all small `r ≥ 0`. -/
theorem exists_glueDom_of_small {a : FloorNode B → ℂ} (ha : ∀ e, ‖a e‖ < 1 / 2) (v : (ZSp δ hB N) 0) : ∃ ε > 0, ∀ r : Fin B.top → ℝ, (∀ m, 0 ≤ r m) →
    (∀ m, r m < ε) → ((r, a, v) : (GSp δ hB N) 0) ∈ glueDom hB := by
  have h1 : ∀ᶠ r : Fin B.top → ℝ in 𝓝 0, ((r, a, v) : (GSp δ hB N) 0) ∈ glueOpen hB :=
    (Continuous.prodMk_left (a, v) : Continuous fun r : Fin B.top → ℝ => (r, a, v)).continuousAt.eventually
      ((isOpen_glueOpen hB).mem_nhds (mem_glueDom_zero ha v).1)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε, hε, fun r h0 hr => ⟨h2 ?_, h0⟩⟩
  rw [dist_zero_right, pi_norm_lt_iff hε]
  exact fun m => by rw [Real.norm_of_nonneg (h0 m)]; exact hr m

end Domain

/-! ## 2. The gluing parameters -/

section Params

variable {hB : B.IsBuilding 3 (δ.δ 0).δ}

/-- An interface pair is determined by its two points. -/
theorem IfacePair.ext_sym {z z' : IfacePair B} (h : s(z.1.1, z.1.2) = s(z'.1.1, z'.1.2)) : z = z' := by
  rcases Sym2.eq_iff.1 h with h | h
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · have h1 := z.2.2
    have h2 := z'.2.2
    rw [h.1, h.2] at h1
    omega

open Classical in
/-- **The gluing parameters** `(a_p)` of all nodal pairs `p`: `a_z = ρ_T(r_m, c_{z'} - c_z) e^{-2πiϑ}` at an interface pair, `a_e` at a nodal pair inside a floor. -/
def glPar (x : (GSp δ hB N) 0) (p : Sym2 (NodedSurface.sigma Y).S) : ℂ :=
  if h : ∃ z : IfacePair B, s(z.1.1, z.1.2) = p then parGl (perOf B h.choose.1.1) (x.1 (ifaceIdx hB h.choose), ifPar hB h.choose x.2.2)
  else if h : p ∈ (NodedSurface.sigma Y).nodes ∧ ∀ y ∈ p, y ∉ B.punct then x.2.1 ⟨p, h⟩ else 0

variable (x : (GSp δ hB N) 0)

theorem glPar_iface (z : IfacePair B) : glPar x s(z.1.1, z.1.2) = parGl (perOf B z.1.1) (x.1 (ifaceIdx hB z), ifPar hB z x.2.2) := by
  have h : ∃ z' : IfacePair B, s(z'.1.1, z'.1.2) = s(z.1.1, z.1.2) := ⟨z, rfl⟩
  rw [glPar, dif_pos h, IfacePair.ext_sym h.choose_spec]

theorem glPar_node (e : FloorNode B) : glPar x e.1 = x.2.1 e := by
  have h : ¬ ∃ z : IfacePair B, s(z.1.1, z.1.2) = e.1 := by
    rintro ⟨z, hz⟩
    exact e.2.2 z.1.1 (hz ▸ Sym2.mem_mk_left _ _) (Or.inl (Or.inr ⟨_, z.2⟩))
  rw [glPar, dif_neg h, dif_pos e.2]

/-- **The gluing parameters are sc-smooth** in `(r, a, ũ)`, also at `r = 0`. -/
theorem isScSmooth_glPar (p : Sym2 (NodedSurface.sigma Y).S) :
    IsScSmooth (E := GSp δ hB N) (F := ScBanach.const ℂ) (glueOpen hB) fun x => glPar x p := by
  have hd : IsScDomain (GSp δ hB N) (glueOpen hB) := isScDomain_open (isOpen_glueOpen hB)
  by_cases h : ∃ z : IfacePair B, s(z.1.1, z.1.2) = p
  · obtain ⟨z, rfl⟩ := h
    simp only [glPar_iface]
    exact isScSmooth_contDiffOn_comp hd (IsScSmooth.of_subset hd (subset_univ _) (isScSmooth_ifQ z)) (isOpen_parOpen _) (contDiffOn_parGl _) fun x hx => hx.2.2 z
  · by_cases h' : p ∈ (NodedSurface.sigma Y).nodes ∧ ∀ y ∈ p, y ∉ B.punct
    · have e : (fun x : (GSp δ hB N) 0 => glPar x p) = fun x => x.2.1 ⟨p, h'⟩ := funext fun x => glPar_node x ⟨p, h'⟩
      rw [e]
      exact IsScSmooth.of_subset hd (subset_univ _) (isScSmooth_smooth_comp isScSmooth_gA (g := fun a : FloorNode B → ℂ => a ⟨p, h'⟩) (contDiff_apply _ _ _))
    · have e : (fun x : (GSp δ hB N) 0 => glPar x p) = fun _ => 0 := funext fun x => by rw [glPar, dif_neg h, dif_neg h']
      rw [e]
      exact IsScSmooth.of_subset hd (subset_univ _) (isScSmooth_smooth_comp isScSmooth_gA (g := fun _ : FloorNode B → ℂ => (0 : ℂ)) contDiff_const)

open Classical in
/-- **The plumbing parameters** `e^{-2π(R + iϑ)}`. -/
def gluePar : MultiPar Y := fun c =>
  ⟨fun p => if ‖glPar x (Sym2.map (Sigma.mk c) p.1)‖ < 1 then gluingConst (glPar x (Sym2.map (Sigma.mk c) p.1)) else 0, fun p => by
    beta_reduce
    split_ifs with h
    · exact norm_gluingConst_lt h
    · rw [norm_zero]; exact one_pos⟩

variable {x} (hx : x ∈ glueDom hB)
include hx

theorem norm_glPar_lt (p : Sym2 (NodedSurface.sigma Y).S) : ‖glPar x p‖ < 1 / 2 := by
  rw [glPar]
  split_ifs with h h'
  · exact (norm_orbitGluing_lt (perOf_pos _) (lengthDomain_of_mem hx _) _).trans (by norm_num)
  · exact hx.1.1 _
  · rw [norm_zero]; norm_num

/-- At an interface pair the gluing parameter is zero if and only if `r_m = 0`. -/
theorem glPar_iface_eq_zero_iff (z : IfacePair B) : glPar x s(z.1.1, z.1.2) = 0 ↔ x.1 (ifaceIdx hB z) = 0 := by
  rw [glPar_iface]
  exact orbitGluing_eq_zero_iff (lengthDomain_subset_rhoDomain (perOf_pos _) (lengthDomain_of_mem hx z)) _

/-- The parameter at the pair of `y`, on the piece `c`. -/
theorem gluePar_at (c : I) (y : nodalPts (Y c)) :
    (gluePar x c).at' y = gluingConst (glPar x s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩)) := by
  have h1 : (gluePar x c).at' y = if ‖glPar x (Sym2.map (Sigma.mk c) (nodeOf y).1)‖ < 1 then gluingConst (glPar x (Sym2.map (Sigma.mk c) (nodeOf y).1)) else 0 := rfl
  rw [h1, if_pos ((norm_glPar_lt hx _).trans (by norm_num)), nodeOf_eq]
  rfl

theorem gluePar_at_nodes {z z' : (NodedSurface.sigma Y).S} (h : s(z, z') ∈ (NodedSurface.sigma Y).nodes) :
    (gluePar x).at' z = gluingConst (glPar x s(z, z')) := by
  obtain ⟨c, y, rfl, rfl⟩ := mem_nodes_sigma.1 h
  rw [MultiPar.at_mk, gluePar_at hx]

/-- **The gluing parameters are admissible.** -/
theorem admissible_gluePar : B.Admissible (gluePar x) x.1 where
  nonneg := hx.2
  iface z z' h m hm := by
    rw [gluePar_at_nodes hx h.1, gluingConst_eq_zero_iff, glPar_iface_eq_zero_iff hx ⟨(z, z'), h⟩]
    rw [show ifaceIdx hB ⟨(z, z'), h⟩ = m from Fin.ext hm.symm]

/-- The necks are long. -/
theorem longNecks_gluePar (c : I) : LongNecks (gluePar x c) := fun y h0 => by
  rw [gluePar_at hx] at h0 ⊢
  have h1 := fun h => h0 (gluingConst_eq_zero_iff.2 h)
  rw [gluingConst_eq h1, radius_expPolar]
  exact (by norm_num : (2 : ℝ) < 4).trans (Neck.four_lt_glLength h1 (norm_glPar_lt hx _))

end Params

/-! ## 3. Gluing maps into a vector space -/

section VecGlue

open GWMemoir.General.SmallDiskStructure

variable {m : ℕ} {X : NodalSurface m} (𝒟 : SmallDiskStructure X) (c : PlumbingPar X) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
/-- The glued map on `S°`: `β(s - R/2) U(p) + (1 - β(s - R/2)) U(p')` on the necks, with the point `p'` identified with `p`, and `U` elsewhere. -/
def preVec (β : ℝ → ℝ) (U : X.S → F) (p : X.S) : F :=
  if h : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1 then
    weight β (c.at' h.choose) (𝒟.chart h.choose p) • U p + (1 - weight β (c.at' h.choose) (𝒟.chart h.choose p)) • U (𝒟.trans c h.choose p)
  else U p

/-- **The glued map** on the glued surface, for maps into a vector space. -/
def vecGlue (β : ℝ → ℝ) (U : X.S → F) : 𝒟.Glued c → F := (𝒟.plumb c).lift (preVec 𝒟 c β U)

variable {𝒟 c} {β : ℝ → ℝ} {U : X.S → F} {x : nodalPts X} {p q : X.S}

lemma preVec_of_mem (h0 : c.at' x ≠ 0) (hp : p ∈ 𝒟.disk x 1) : preVec 𝒟 c β U p =
    weight β (c.at' x) (𝒟.chart x p) • U p + (1 - weight β (c.at' x) (𝒟.chart x p)) • U (𝒟.trans c x p) := by
  have h : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1 := ⟨x, h0, hp⟩
  have hx : h.choose = x := eq_of_mem (disk_subset_cdisk _ _ h.choose_spec.2) (disk_subset_cdisk _ _ hp)
  rw [preVec, dif_pos h, hx]

lemma preVec_of_notMem (h : ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.disk x 1) : preVec 𝒟 c β U p = U p := dif_neg fun ⟨x, h0, hp⟩ => h x h0 hp

/-- **The formula is symmetric** in the two points of the nodal pair. -/
theorem preVec_relAt (hβ : IsCutoff β) (h : 𝒟.RelAt c x p q) : preVec 𝒟 c β U p = preVec 𝒟 c β U q := by
  have h' := h.symm
  rw [preVec_of_mem h.1 h.2.1, preVec_of_mem h'.1 h'.2.1, c.at_partner, ← h.eq_trans, ← h'.eq_trans, weight_partner hβ h.1 h.2.2.2, sub_sub_cancel, add_comm]

lemma vecGlue_proj (hβ : IsCutoff β) (hp : p ∈ 𝒟.dom c) : vecGlue 𝒟 c β U (𝒟.proj c p) = preVec 𝒟 c β U p :=
  GluingRel.lift_proj (G := 𝒟.plumb c) (fun _ _ ⟨_, h⟩ => preVec_relAt hβ h) hp

/-- Off the open discs of the glued nodal points the glued map is `U`. -/
theorem vecGlue_core (hβ : IsCutoff β) (h : ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.disk x 1) : vecGlue 𝒟 c β U (𝒟.proj c p) = U p := by
  rw [vecGlue_proj hβ fun x h0 hx => h x h0 (cdisk_subset_disk (c.norm_lt x) hx), preVec_of_notMem h]

/-- The same in a neighbourhood. -/
theorem preVec_eventuallyEq (hβ : IsCutoff β) (hc : LongNecks c) (h : ∀ x, c.at' x ≠ 0 → p ∉ 𝒟.disk x 1) : preVec 𝒟 c β U =ᶠ[𝓝 p] U := by
  refine (eventually_radius_le hc h).mono fun p' hp' => ?_
  by_cases hx : ∃ x, c.at' x ≠ 0 ∧ p' ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hx⟩ := hx
    rw [preVec_of_mem h0 hx, weight_eq_one hβ (hp' x h0 hx), sub_self, zero_smul, add_zero, one_smul]
  · exact preVec_of_notMem fun x h0 hp => hx ⟨x, h0, hp⟩

/-- **The formula on the neck** in the polar coordinates of the disc of `x`, `0 ≤ s < R`. -/
theorem vecGlue_polar (hβ : IsCutoff β) {a : ℂ} (ha : c.at' x = gluingConst a) (h0 : a ≠ 0) (h1 : ‖a‖ < 1 / 2) {p : ℝ × ℝ} (hp : 0 ≤ p.1)
    (hp' : p.1 < glLength a) : vecGlue 𝒟 c β U (𝒟.proj c (𝒟.pt x (expPolar p))) = β (p.1 - glLength a / 2) • U (𝒟.pt x (expPolar p)) +
      β (-(p.1 - glLength a / 2)) • U (𝒟.pt (partner x) (expPolar (glLength a - p.1, glTwist a - p.2))) := by
  have hpi := Real.pi_pos
  have hR := Neck.four_lt_glLength h0 h1
  have hc : c.at' x = expPolar (glLength a, glTwist a) := ha.trans (gluingConst_eq h0)
  have hc0 : c.at' x ≠ 0 := by rw [hc]; exact expPolar_ne_zero' _
  have hz1 : ‖expPolar p‖ ≤ 1 := by rw [norm_expPolar', Real.exp_le_one_iff]; nlinarith
  have hs : 1 - β (p.1 - glLength a / 2) = β (-(p.1 - glLength a / 2)) := by have := hβ.symm (p.1 - glLength a / 2); linarith
  rcases hp.eq_or_lt with h | h
  · rw [vecGlue_core hβ, ← hs, hβ.one_of_le _ (by rw [← h]; linarith), sub_self, one_smul, zero_smul, add_zero]
    intro y _ hy
    obtain rfl := eq_of_mem (disk_subset_cdisk _ _ hy) (pt_mem_cdisk hz1 hz1)
    have h2 := hy.2
    rw [chart_pt hz1, norm_expPolar', ← h, mul_zero, Real.exp_zero] at h2
    exact lt_irrefl _ h2
  · have hz2 : ‖expPolar p‖ < 1 := by rw [norm_expPolar', Real.exp_lt_one_iff]; nlinarith
    have hz3 : ‖c.at' x‖ < ‖expPolar p‖ := by rw [hc, norm_expPolar', norm_expPolar', Real.exp_lt_exp]; nlinarith
    rw [vecGlue_proj hβ ((mem_dom_iff (pt_mem_cdisk hz1 hz1)).2 fun _ => by rwa [chart_pt hz1]), preVec_of_mem hc0 (pt_mem_disk hz1 hz2),
      chart_pt hz1, SmallDiskStructure.trans, chart_pt hz1, hc, weight, radius_expPolar, radius_expPolar, hs, ← expPolar_sub (glLength a, glTwist a) p]

end VecGlue

/-! ## 4. The glued map -/

section Map

variable (β : ℝ → ℝ) (𝔅 : BuildingDisks B) (L : BaseLoops B N) {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))

/-- The map `ũ*`, `ũ*_i = s_i ∗ ũ_i` on the floor `i`, `s_i = φ(r_{b+1}) + ⋯ + φ(r_i)`, before gluing. -/
def shiftedMap (x : (GSp δ hB N) 0) : (NodedSurface.sigma Y).S → Tgt N := mapOf δ 𝔅 L hB (zShift 𝔅 L hB (gluedShift x.1) x.2.2)

theorem shiftedMap_apply (x : (GSp δ hB N) 0) {p : (NodedSurface.sigma Y).S} (hp : p ∉ B.punct) :
    shiftedMap 𝔅 L x p = tShift (gluedShift x.1 (flo hB p)) (mapOf δ 𝔅 L hB x.2.2 p) := by
  rw [shiftedMap, mapOf_zShift 𝔅 L hB _ _ hp]
  exact Prod.ext rfl (add_zero _)

/-- **The glued map** `w = ⊕̄(r, a, ũ)`. -/
def glueMap (x : (GSp δ hB N) 0) (ζ : (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S) : Tgt N :=
  vecGlue (𝔅.𝒟 ζ.1) (gluePar x ζ.1) β (fun p => shiftedMap 𝔅 L x ⟨ζ.1, p⟩) ζ.2

variable {β} (hβ : IsCutoff β) (x : (GSp δ hB N) 0)

include hβ in
/-- **On the core** the glued map is `s_i ∗ ũ_i`. -/
theorem glueMap_core {p : (NodedSurface.sigma Y).S} (hp : p ∈ MultiDisks.core 𝔅.𝒟 (gluePar x)) :
    glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk p) = shiftedMap 𝔅 L x p :=
  vecGlue_core hβ fun y h0 h => hp y h0 (SmallDiskStructure.disk_subset_cdisk _ _ h)

include hβ in
/-- On `S°` the glued map is given by the formula `preVec` with the values of `ũ*`; so it is well defined on the overlaps of the core and the discs, and
takes equal values at identified points. -/
theorem glueMap_proj {c : I} {p : (Y c).S} (hp : p ∈ (𝔅.𝒟 c).dom (gluePar x c)) :
    glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk ⟨c, p⟩) = preVec (𝔅.𝒟 c) (gluePar x c) β (fun p => shiftedMap 𝔅 L x ⟨c, p⟩) p := vecGlue_proj hβ hp

include hβ in
/-- **On the necks** the glued map is `β(s - R/2) ũ*(s, t) + β(-(s - R/2)) ũ*(R - s, ϑ - t)`, in the polar coordinates of the discs of `y` and of its partner. -/
theorem glueMap_neck {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) {c : I} (y : nodalPts (Y c)) {a : ℂ}
    (ha : a = glPar x s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩)) (h0 : a ≠ 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 < glLength a) :
    glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk ⟨c, (𝔅.𝒟 c).pt y (expPolar p)⟩) =
      β (p.1 - glLength a / 2) • shiftedMap 𝔅 L x ⟨c, (𝔅.𝒟 c).pt y (expPolar p)⟩ +
        β (-(p.1 - glLength a / 2)) • shiftedMap 𝔅 L x ⟨c, (𝔅.𝒟 c).pt (partner y) (expPolar (glLength a - p.1, glTwist a - p.2))⟩ :=
  vecGlue_polar (U := fun p => shiftedMap 𝔅 L x ⟨c, p⟩) hβ ((gluePar_at hx c y).trans (congrArg gluingConst ha.symm)) h0 (ha ▸ norm_glPar_lt hx _) hp hp'

/-- At an unglued pair the glued map is `ũ*` on the closed discs. -/
theorem glueMap_unglued (hβ : IsCutoff β) {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) {c : I} (y : nodalPts (Y c))
    (h0 : glPar x s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩) = 0) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk ⟨c, (𝔅.𝒟 c).pt y z⟩) = shiftedMap 𝔅 L x ⟨c, (𝔅.𝒟 c).pt y z⟩ :=
  glueMap_core 𝔅 L hk hβ x (MultiDisks.disc_subset_core (x := y) (by rw [gluePar_at hx, h0, gluingConst_zero])
    ⟨_, SmallDiskStructure.pt_mem_cdisk hz hz, rfl⟩)

/-! ## 5. The coordinates of the glued map on the discs -/

/-- The discs at the nodal points have no punctures besides the centre. -/
theorem pt_notMem_punct {c : I} (y : nodalPts (Y c)) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hB : B.IsBuilding 3 (δ.δ 0).δ) :
    (⟨c, (𝔅.𝒟 c).pt y (expPolar p)⟩ : (NodedSurface.sigma Y).S) ∉ B.punct := fun h => by
  have ny : (⟨c, y.1⟩ : (NodedSurface.sigma Y).S) ∈ (NodedSurface.sigma Y).nodalPts := mem_nodalPts_sigma.2 y.2
  have hz : ‖expPolar p‖ ≤ 1 := by rw [norm_expPolar', Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
  have hf : (⟨c, y.1⟩ : (NodedSurface.sigma Y).S) ∉ B.neg ∪ B.pos := fun h =>
    Set.disjoint_left.1 hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) ny
  have h1 : (⟨c, (𝔅.𝒟 c).pt y (expPolar p)⟩ : (NodedSurface.sigma Y).S) ∈ (𝔅.chart ⟨c, y.1⟩).symm '' closedBall 0 1 :=
    ⟨expPolar p, mem_closedBall_zero_iff.2 hz, by rw [chart_nodal' y hf, sigmaChart_symm]; rfl⟩
  have h2 : (⟨c, (𝔅.𝒟 c).pt y (expPolar p)⟩ : (NodedSurface.sigma Y).S) = ⟨c, y.1⟩ := by
    by_contra hne
    exact Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inl h) (Or.inr ny) hne) (𝔅.mem_disc (Or.inl h)) h1
  have h3 : (𝔅.𝒟 c).pt y (expPolar p) = y.1 := sigma_mk_injective (β := fun c => (Y c).S) h2
  have h4 := SmallDiskStructure.chart_pt (𝒟 := 𝔅.𝒟 c) (x := y) hz
  rw [h3, (𝔅.𝒟 c).zero] at h4
  exact expPolar_ne_zero' p h4.symm

/-- The polar coordinates at a nodal point. -/
theorem polar_chart {c : I} (y : nodalPts (Y c)) (p : ℝ × ℝ) (hB : B.IsBuilding 3 (δ.δ 0).δ) :
    (NodedSurface.sigma Y).polar (𝔅.chart ⟨c, y.1⟩) p = ⟨c, (𝔅.𝒟 c).pt y (expPolar p)⟩ := by
  have hf : (⟨c, y.1⟩ : (NodedSurface.sigma Y).S) ∉ B.neg ∪ B.pos := fun h =>
    Set.disjoint_left.1 hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 y.2)
  rw [NodedSurface.polar, chart_nodal' y hf, sigmaChart_symm]; rfl

/-- The floor is constant on the discs. -/
theorem flo_pt {c : I} (y : nodalPts (Y c)) {z : ℂ} (hz : ‖z‖ ≤ 1) (hB : B.IsBuilding 3 (δ.δ 0).δ) :
    flo hB ⟨c, (𝔅.𝒟 c).pt y z⟩ = flo hB ⟨c, y.1⟩ :=
  Fin.ext (hB.floor_const.apply_eq_of_isPreconnected (MultiDisks.isPreconnected_disc (𝒟 := 𝔅.𝒟) c y)
    ⟨_, SmallDiskStructure.pt_mem_cdisk hz hz, rfl⟩ ⟨_, SmallDiskStructure.self_mem_cdisk y zero_le_one, rfl⟩)

lemma tShift_tShift (a b : ℝ) (v : Tgt N) : tShift a (tShift b v) = tShift (a + b) v := Prod.ext (by simp only [tShift]; ring) rfl

lemma tShift_convex {s t : ℝ} (h : s + t = 1) (a : ℝ) (v w : Tgt N) : tShift a (s • v + t • w) = s • tShift a v + t • tShift a w :=
  Prod.ext (by simp only [tShift, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination -a * h) rfl

/-- **The glued map on the discs of a node inside a floor** has the coordinates `(a_e, s_i ∗ b, h)`, with the value `b` of `ũ` at the node and its remainder `h`. -/
theorem isNodeRead_glueMap (hβ : IsCutoff β) {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) {c : I} (y : nodalPts (Y c))
    (hy : (⟨c, y.1⟩ : (NodedSurface.sigma Y).S) ∉ B.punct) :
    IsNodeRead β y (glPar x s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩))
      (tShift (gluedShift x.1 (flo hB ⟨c, y.1⟩)) (mapOf δ 𝔅 L hB x.2.2 ⟨c, y.1⟩))
      (nodeH 𝔅 L hB (mem_nodes_sigma.2 ⟨c, y, rfl, rfl⟩) hy x.2.2) fun ζ => glueMap β 𝔅 L hk x ⟨c, ζ⟩ := by
  set a := glPar x s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩) with ha
  set h := nodeH 𝔅 L hB (mem_nodes_sigma.2 ⟨c, y, rfl, rfl⟩) hy x.2.2
  have ha' : a = glPar x s((⟨c, (partner y).1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner (partner y)).1⟩) := by
    rw [partner_partner]; exact ha.trans (congrArg (glPar x) Sym2.eq_swap)
  have hn : s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩) ∈ (NodedSurface.sigma Y).nodes := mem_nodes_sigma.2 ⟨c, y, rfl, rfl⟩
  have hfl : flo hB ⟨c, (partner y).1⟩ = flo hB ⟨c, y.1⟩ := Fin.ext (notMem_punct_of_node hB hn hy).2.symm
  have hz : ∀ {p : ℝ × ℝ}, 0 ≤ p.1 → ‖expPolar p‖ ≤ 1 := fun {p} hp => by rw [norm_expPolar', Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
  have hX : ∀ p : ℝ × ℝ, 0 ≤ p.1 → shiftedMap 𝔅 L x ⟨c, (𝔅.𝒟 c).pt y (expPolar p)⟩ =
      nodeX (tShift (gluedShift x.1 (flo hB ⟨c, y.1⟩)) (mapOf δ 𝔅 L hB x.2.2 ⟨c, y.1⟩)) h p := fun p hp => by
    rw [shiftedMap_apply 𝔅 L x (pt_notMem_punct 𝔅 y hp hB), flo_pt 𝔅 y (hz hp) hB, ← polar_chart 𝔅 y p hB, mapOf_nodeX 𝔅 L hn hy x.2.2 hp]
    exact Prod.ext (by simp only [tShift, nodeX, Prod.fst_add]; ring) rfl
  have hY : ∀ p : ℝ × ℝ, 0 ≤ p.1 → shiftedMap 𝔅 L x ⟨c, (𝔅.𝒟 c).pt (partner y) (expPolar p)⟩ =
      nodeY (tShift (gluedShift x.1 (flo hB ⟨c, y.1⟩)) (mapOf δ 𝔅 L hB x.2.2 ⟨c, y.1⟩)) h p := fun p hp => by
    rw [shiftedMap_apply 𝔅 L x (pt_notMem_punct 𝔅 _ hp hB), flo_pt 𝔅 _ (hz hp) hB, hfl, ← polar_chart 𝔅 _ p hB, mapOf_nodeY 𝔅 L hn hy x.2.2 hp]
    exact Prod.ext (by simp only [tShift, nodeY, Prod.fst_add]; ring) rfl
  intro p hp hp'
  by_cases h0 : a = 0
  · rw [nodeLow, nodeUp, if_pos h0, if_pos h0, ← hX p hp, ← hY p hp]
    exact ⟨glueMap_unglued 𝔅 L hk hβ hx y (ha.symm.trans h0) (hz hp), glueMap_unglued 𝔅 L hk hβ hx (partner y) (ha'.symm.trans h0) (hz hp)⟩
  · have h1 := hp' h0
    have h2 : 0 ≤ (glLength a - p.1, glTwist a - p.2).1 := by simp only; linarith
    rw [nodeLow, nodeUp, if_neg h0, if_neg h0, nodeZ, nodeZ, ← hX p hp, ← hY _ h2, ← hX _ h2]
    refine ⟨glueMap_neck 𝔅 L hk hβ hx y ha h0 hp h1, (glueMap_neck 𝔅 L hk hβ hx (partner y) ha' h0 hp h1).trans ?_⟩
    simp only [sub_sub_cancel]
    rw [← hY p hp, partner_partner, add_comm]
    congr 2 <;> congr 1 <;> ring

/-- The element `ũ^x = (T s + c^x, γ(k t + m)) + h^x` at the lower end of an interface pair. -/
def ifX (o : WOrbitRN N) (γ₀ : S¹ → RN N) (P : W4) (h : (WeightedOrbit.sc o) 0) (p : ℝ × ℝ) : Tgt N :=
  stdEnd (loopR γ₀) o.T o.k P.1 P.2.2.1 p + valP h (upP p)

/-- The element `ũ^y` at the upper end, in the coordinates `(-s', -t')`: `(-T s + c^y, γ(-k t + m + kϑ)) + h^y(-s, -t)`. -/
def ifY (o : WOrbitRN N) (γ₀ : S¹ → RN N) (P : W4) (h : (WeightedOrbit.sc o) 0) (p : ℝ × ℝ) : Tgt N :=
  stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) P.2.1 (P.2.2.1 + o.k * P.2.2.2) p + valN h (dnP p)

/-- **The element on the neck**: `β(s - R/2) ũ^x(s, t) + β(-(s - R/2)) (φ(r) ∗ ũ^y)(R - s, ϑ - t)`. -/
def ifNeck (β : ℝ → ℝ) (o : WOrbitRN N) (γ₀ : S¹ → RN N) (r : ℝ) (P : W4) (h : (WeightedOrbit.sc o) 0) (p : ℝ × ℝ) : Tgt N :=
  β (p.1 - glLength (parGl o.T (r, P)) / 2) • ifX o γ₀ P h p + β (-(p.1 - glLength (parGl o.T (r, P)) / 2)) •
    tShift (expProfile r) (ifY o γ₀ P h (glLength (parGl o.T (r, P)) - p.1, glTwist (parGl o.T (r, P)) - p.2))

open Classical in
/-- **The map `w` on the glued surface has the coordinates `(r, c^x, c^y, m, ϑ, h)`** on the discs of the interface pair of `x`, where the floors below and above are
shifted by `σ₋` and `σ₊`: for `r = 0` it is `σ₋ ∗ ũ^x` and `σ₊ ∗ ũ^y`; for `r ≠ 0` it is `σ₋ ∗ ⊕(ũ^x, ũ^y)`, and `σ₊ = σ₋ + φ(r)`. -/
structure IsIfaceRead (β : ℝ → ℝ) {m : ℕ} {F : NodalSurface m} {𝒟 : SmallDiskStructure F} {c : PlumbingPar F} (o : WOrbitRN N) (γ₀ : S¹ → RN N) (x : nodalPts F) (r : ℝ)
    (P : W4) (h : (WeightedOrbit.sc o) 0) (σm σp : ℝ) (w : 𝒟.Glued c → Tgt N) : Prop where
  shift : r ≠ 0 → σp = σm + expProfile r
  low : ∀ p : ℝ × ℝ, 0 ≤ p.1 → (r ≠ 0 → p.1 < glLength (parGl o.T (r, P))) →
    w (𝒟.proj c (𝒟.pt x (expPolar p))) = tShift σm (if r = 0 then ifX o γ₀ P h p else ifNeck β o γ₀ r P h p)
  up : ∀ p : ℝ × ℝ, 0 ≤ p.1 → (r ≠ 0 → p.1 < glLength (parGl o.T (r, P))) →
    w (𝒟.proj c (𝒟.pt (partner x) (expPolar p))) = if r = 0 then tShift σp (ifY o γ₀ P h p) else
      tShift σm (ifNeck β o γ₀ r P h (glLength (parGl o.T (r, P)) - p.1, glTwist (parGl o.T (r, P)) - p.2))

/-- **The element on the neck** is `(T s + c^x, γ(k t + m)) + β(s - R/2) h^x(s, t) + β(-(s - R/2)) h^y(s - R, t - ϑ)`: the standard maps at both ends fit together. -/
theorem ifNeck_eq (hβ : IsCutoff β) (o : WOrbitRN N) (γ₀ : S¹ → RN N) {r : ℝ} {P : W4} (h : (WeightedOrbit.sc o) 0) (hr : 0 < r)
    (hd : (r, P.2.1 - P.1) ∈ rhoDomain o.T) (p : ℝ × ℝ) : ifNeck β o γ₀ r P h p = stdEnd (loopR γ₀) o.T o.k P.1 P.2.2.1 p +
      (β (p.1 - glLength (parGl o.T (r, P)) / 2) • valP h (upP p) + β (-(p.1 - glLength (parGl o.T (r, P)) / 2)) •
        valN h (dnP (glLength (parGl o.T (r, P)) - p.1, glTwist (parGl o.T (r, P)) - p.2))) := by
  have h1 := stdEnd_rev (γ := loopR γ₀) (k := o.k) (loopR_per γ₀) o.T_pos hr hd 0 p
  rw [Int.cast_zero, add_zero] at h1
  have h2 : tShift (expProfile r) (ifY o γ₀ P h (glLength (parGl o.T (r, P)) - p.1, glTwist (parGl o.T (r, P)) - p.2)) =
      stdEnd (loopR γ₀) o.T o.k P.1 P.2.2.1 p + valN h (dnP (glLength (parGl o.T (r, P)) - p.1, glTwist (parGl o.T (r, P)) - p.2)) := by
    rw [ifY, h1]
    exact Prod.ext (by simp only [tShift, Prod.fst_add, Prod.fst_sub]; ring) (by simp only [tShift, Prod.snd_add, Prod.snd_sub, sub_zero])
  have hs := hβ.symm (p.1 - glLength (parGl o.T (r, P)) / 2)
  rw [ifNeck, h2, ifX, smul_add, smul_add]
  have e : ∀ v : Tgt N, v = β (p.1 - glLength (parGl o.T (r, P)) / 2) • v + β (-(p.1 - glLength (parGl o.T (r, P)) / 2)) • v := fun v => by
    rw [← add_smul, add_comm (β _), hs, one_smul]
  conv_rhs => rw [e (stdEnd (loopR γ₀) o.T o.k P.1 P.2.2.1 p)]
  abel

/-- **On one neck the glued map is the one of the orbit chapter**: `ifNeck` is `⊕̄(r, Ξ(c^x, c^y, m, ϑ) + h)`, for every pair of discs. -/
theorem ifNeck_eq_gluedFun (hβ : IsCutoff β) {o : WOrbitRN N} {γ₀ : S¹ → RN N} (hγ₀ : γ₀ ∈ o.cls) {D : DiskPair} (x₀ : D.X.Dec) (y₀ : D.Y.Dec) {r : ℝ} {P : W4}
    (h : (WeightedOrbit.sc o) 0) (hr : 0 < r) (hd : (r, P.2.1 - P.1) ∈ lengthDomain o.T) {p : ℝ × ℝ} (h0 : 0 ≤ p.1) (h1 : p.1 ≤ glLength (parGl o.T (r, P))) :
    ifNeck β o γ₀ r P h p = gluedFun β ((toI r, zdLift hγ₀ x₀ y₀ ((P, h) : (zdSc o) 0)) : Ico (0 : ℝ) 1 × ZD D o) (neckPt x₀ y₀ (parGl o.T (r, P)) p) := by
  rw [ifNeck_eq hβ o γ₀ h hr (lengthDomain_subset_rhoDomain o.T_pos hd)]
  have hc := coe_toI hd.1 hd.2.1
  have hv : ((toI r, zdLift hγ₀ x₀ y₀ ((P, h) : (zdSc o) 0)) : Ico (0 : ℝ) 1 × ZD D o) ∈ vPos D o := by
    refine ⟨toI_mem_vSet hγ₀ x₀ y₀ hd.1 hd.2.1 ?_, by change 0 < ((toI r : Ico (0 : ℝ) 1) : ℝ); rw [hc]; exact hr⟩
    have h2 := hd
    rw [lengthDomain_eq o.T_pos] at h2
    exact h2.1
  exact (gluedFun_neckPt hγ₀ x₀ y₀ hv hβ (by rw [hc]) h0 h1).symm

/-- **The glued map on the discs of an interface pair** has the coordinates `(r_m, c^x, c^y, m, ϑ, h)` of `(r, ũ)`, with the shifts `s_m`, `s_{m+1}` of the floors. -/
theorem isIfaceRead_glueMap (hβ : IsCutoff β) {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) {c : I} (y : nodalPts (Y c))
    (hy : B.IsIface ⟨c, y.1⟩ ⟨c, (partner y).1⟩) : let z : IfacePair B := ⟨(⟨c, y.1⟩, ⟨c, (partner y).1⟩), hy⟩
    IsIfaceRead β (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) y (x.1 (ifaceIdx hB z)) (ifPar hB z x.2.2) (ifaceH 𝔅 L hB z x.2.2)
      (gluedShift x.1 (ifaceIdx hB z).castSucc) (gluedShift x.1 (ifaceIdx hB z).succ) fun ζ => glueMap β 𝔅 L hk x ⟨c, ζ⟩ := by
  intro z
  set r := x.1 (ifaceIdx hB z) with hr
  set P := ifPar hB z x.2.2 with hP
  set o := ifaceOrb δ L hB z with ho
  set h : (WeightedOrbit.sc o) 0 := ifaceH 𝔅 L hB z x.2.2 with hh
  set γ₀ := L.emb ∘ L.γ z.1.1 with hγ₀
  have ha : parGl o.T (r, P) = glPar x s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩) := (glPar_iface x z).symm
  have ha' : parGl o.T (r, P) = glPar x s((⟨c, (partner y).1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner (partner y)).1⟩) := by
    rw [partner_partner]; exact ha.trans (congrArg (glPar x) Sym2.eq_swap)
  have h00 : parGl o.T (r, P) = 0 ↔ r = 0 := by rw [ha]; exact glPar_iface_eq_zero_iff hx z
  have hf1 : flo hB ⟨c, y.1⟩ = (ifaceIdx hB z).castSucc := Fin.ext rfl
  have hf2 : flo hB ⟨c, (partner y).1⟩ = (ifaceIdx hB z).succ := Fin.ext (by rw [Fin.val_succ]; exact hy.2)
  have hsh : r ≠ 0 → gluedShift x.1 (ifaceIdx hB z).succ = gluedShift x.1 (ifaceIdx hB z).castSucc + expProfile r := (gluedShift_succ _).2
  have hz : ∀ {p : ℝ × ℝ}, 0 ≤ p.1 → ‖expPolar p‖ ≤ 1 := fun {p} hp => by rw [norm_expPolar', Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
  have hX : ∀ p : ℝ × ℝ, 0 ≤ p.1 → shiftedMap 𝔅 L x ⟨c, (𝔅.𝒟 c).pt y (expPolar p)⟩ = tShift (gluedShift x.1 (ifaceIdx hB z).castSucc) (ifX o γ₀ P h p) :=
    fun p hp => by
      rw [shiftedMap_apply 𝔅 L x (pt_notMem_punct 𝔅 y hp hB), flo_pt 𝔅 y (hz hp) hB, ← polar_chart 𝔅 y p hB, hf1]
      exact congrArg _ (mapOf_lower 𝔅 L z x.2.2 hp)
  have hY : ∀ p : ℝ × ℝ, 0 ≤ p.1 → shiftedMap 𝔅 L x ⟨c, (𝔅.𝒟 c).pt (partner y) (expPolar p)⟩ =
      tShift (gluedShift x.1 (ifaceIdx hB z).succ) (ifY o γ₀ P h p) := fun p hp => by
    rw [shiftedMap_apply 𝔅 L x (pt_notMem_punct 𝔅 _ hp hB), flo_pt 𝔅 _ (hz hp) hB, ← polar_chart 𝔅 _ p hB, hf2]
    exact congrArg _ (mapOf_upper 𝔅 L z x.2.2 hp)
  have hβs := fun s => (add_comm _ _).trans (hβ.symm s)
  refine ⟨hsh, fun p hp hp' => ?_, fun p hp hp' => ?_⟩
  · by_cases h0 : r = 0
    · rw [if_pos h0, ← hX p hp]
      exact glueMap_unglued 𝔅 L hk hβ hx y (ha.symm.trans (h00.2 h0)) (hz hp)
    · have h2 : 0 ≤ (glLength (parGl o.T (r, P)) - p.1, glTwist (parGl o.T (r, P)) - p.2).1 := by have := hp' h0; simp only; linarith
      rw [if_neg h0, ifNeck, tShift_convex (hβs _), tShift_tShift, ← hsh h0, ← hX p hp, ← hY _ h2]
      exact glueMap_neck 𝔅 L hk hβ hx y ha (fun h => h0 (h00.1 h)) hp (hp' h0)
  · by_cases h0 : r = 0
    · rw [if_pos h0, ← hY p hp]
      exact glueMap_unglued 𝔅 L hk hβ hx (partner y) (ha'.symm.trans (h00.2 h0)) (hz hp)
    · have h2 : 0 ≤ (glLength (parGl o.T (r, P)) - p.1, glTwist (parGl o.T (r, P)) - p.2).1 := by have := hp' h0; simp only; linarith
      rw [if_neg h0, ifNeck, tShift_convex (hβs _), tShift_tShift, ← hsh h0, ← hX _ h2]
      refine (glueMap_neck 𝔅 L hk hβ hx (partner y) ha' (fun h => h0 (h00.1 h)) hp (hp' h0)).trans ?_
      simp only [sub_sub_cancel]
      rw [← hY p hp, partner_partner, add_comm]
      congr 2 <;> congr 1 <;> ring

end Map

/-! ## 6. The glued building -/

section Build

/-- The angles of a map form an angle at every interface pair. -/
theorem isAngle_angleOf (𝔅 : BuildingDisks B) {hB : B.IsBuilding 3 (δ.δ 0).δ} (v : (ZSp δ hB N) 0) (z : IfacePair B) :
    (NodedSurface.sigma Y).IsAngle z.1.1 z.1.2 (angleOf δ 𝔅 hB v z.1.1 z.1.2) := by
  have h1 := chart_hol (𝔅 := 𝔅) z.1.1
  have h2 := chart_hol (𝔅 := 𝔅) z.1.2
  set θ := ((ZSp.par v).1 z).2.2.2 with hθ
  obtain ⟨w₁, hw₁⟩ := h1.dφ_surjective ((1 : ℝ) * Complex.exp (-2 * Real.pi * ((0 : ℝ) : ℂ) * Complex.I))
  obtain ⟨w₂, hw₂⟩ := h2.dφ_surjective ((1 : ℝ) * Complex.exp (-2 * Real.pi * (θ : ℂ) * Complex.I))
  have hne : ∀ t : ℝ, ((1 : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * (t : ℂ) * Complex.I) ≠ 0 := fun t =>
    mul_ne_zero (by rw [Complex.ofReal_one]; exact one_ne_zero) (Complex.exp_ne_zero _)
  refine ⟨w₁, w₂, fun h => hne 0 ?_, fun h => hne θ ?_, Set.ext fun w => ?_⟩
  · rw [← hw₁, h, map_zero]
  · rw [← hw₂, h, map_zero]
  · refine Iff.trans ?_ (mem_angleClass_iff h1 h2 one_pos one_pos hw₁ hw₂ w).symm
    rw [zero_add]
    exact ⟨fun h => ((mem_angleOf _).1 h).2, fun h => (mem_angleOf _).2 ⟨z.2, h⟩⟩

variable (δ) in
/-- The data `B` with the angles of the map `v`. -/
def withAngles (B : BuildingData H (NodedSurface.sigma Y)) (𝔅 : BuildingDisks B) (hB : B.IsBuilding 3 (δ.δ 0).δ) (v : (ZSp δ hB N) 0) :
    BuildingData H (NodedSurface.sigma Y) := { B with angle := angleOf δ 𝔅 hB v }

theorem isShape_withAngles (𝔅 : BuildingDisks B) {hB : B.IsBuilding 3 (δ.δ 0).δ} (v : (ZSp δ hB N) 0) : (withAngles δ B 𝔅 hB v).IsShape :=
  have h := hB.isShape
  { finite_neg := h.finite_neg, finite_mark := h.finite_mark, finite_pos := h.finite_pos, neg_mark := h.neg_mark, neg_pos := h.neg_pos
    mark_pos := h.mark_pos, free_nodal := h.free_nodal, floor_const := h.floor_const, floor_le := h.floor_le, floor_surj := h.floor_surj
    floor_node := h.floor_node, floor_neg := h.floor_neg, floor_pos := h.floor_pos, orbit_none := h.orbit_none, orbit_iface := h.orbit_iface
    angle_iface := fun z z' hz => isAngle_angleOf 𝔅 v ⟨(z, z'), hz⟩
    angle_empty := fun _ _ hz => eq_empty_of_forall_notMem fun _ hw => hz ((mem_angleOf _).1 hw).1 }

/-- The free punctures and the marked points lie outside the discs at the nodal points. -/
theorem BuildingDisks.free_subset_core (𝔅 : BuildingDisks B) (a : MultiPar Y) : B.neg ∪ B.mark ∪ B.pos ⊆ MultiDisks.core 𝔅.𝒟 a := by
  have h1 : ∀ z, z ∈ B.neg ∪ B.pos → z ∈ MultiDisks.core 𝔅.𝒟 a := fun z hz =>
    MultiDisks.subset_core_of_disjoint (𝔅.free_nodal z hz) ⟨0, mem_closedBall_self zero_le_one, (𝔅.free_hol z hz).2.1 ▸ (𝔅.free z hz).left_inv (𝔅.free_hol z hz).1⟩
  rintro z ((hz | hz) | hz)
  · exact h1 z (Or.inl hz)
  · exact MultiDisks.subset_core_of_disjoint (fun c x => (𝔅.node_mark c x).symm) hz
  · exact h1 z (Or.inr hz)

variable (β : ℝ → ℝ) (𝔅 : BuildingDisks B) (L : BaseLoops B N) {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))

open Classical in
/-- The `Q`-component of the glued map: the point `q` with `φ(q) = w(ζ)` in `ℝ^N`, if there is one. -/
def glueQ (x : (GSp δ hB N) 0) (ζ : (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S) : Q :=
  if h : ∃ q, L.emb q = (glueMap β 𝔅 L hk x ζ).2 then h.choose else B.u (BuildingData.rep hk ζ)

variable {β 𝔅 L}

theorem glueQ_eq {x : (GSp δ hB N) 0} {ζ : (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S} {q : Q} (h : (glueMap β 𝔅 L hk x ζ).2 = L.emb q) :
    glueQ β 𝔅 L hk x ζ = q := by
  have h1 : ∃ q, L.emb q = (glueMap β 𝔅 L hk x ζ).2 := ⟨q, h.symm⟩
  rw [glueQ, dif_pos h1]
  exact L.embedding.injective (h1.choose_spec.trans h)

/-- **Where the glued map has values in `φ(Q)`** it is `(a, φ ∘ u)`. -/
theorem emb_glueQ {x : (GSp δ hB N) 0} {ζ : (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S} (h : (glueMap β 𝔅 L hk x ζ).2 ∈ range L.emb) :
    L.emb (glueQ β 𝔅 L hk x ζ) = (glueMap β 𝔅 L hk x ζ).2 := by
  obtain ⟨q, hq⟩ := h
  rw [glueQ_eq hk hq.symm, hq]

/-- On the core the `Q`-component is the one of `ũ`; the `ℝ`-component is shifted by `s_i`. -/
theorem glueQ_core (hβ : IsCutoff β) {x : (GSp δ hB N) 0} {p : (NodedSurface.sigma Y).S} (hp : p ∈ MultiDisks.core 𝔅.𝒟 (gluePar x)) (hp' : p ∉ B.punct) {q : Q}
    (h : (mapOf δ 𝔅 L hB x.2.2 p).2 = L.emb q) : glueQ β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk p) = q ∧
      (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk p)).1 = (mapOf δ 𝔅 L hB x.2.2 p).1 + gluedShift x.1 (flo hB p) := by
  have h1 := (glueMap_core 𝔅 L hk hβ x hp).trans (shiftedMap_apply 𝔅 L x hp')
  exact ⟨glueQ_eq hk ((congrArg Prod.snd h1).trans h), congrArg Prod.fst h1⟩

/-- At the centre `v₀` the glued map is `s_i ∗ (a, u)` on the core, with the maps `a`, `u` of `B`. -/
theorem glueQ_center (hβ : IsCutoff β) {x : (GSp δ hB N) 0} (hv : IsCenter 𝔅 L x.2.2) {p : (NodedSurface.sigma Y).S}
    (hp : p ∈ MultiDisks.core 𝔅.𝒟 (gluePar x)) (hp' : p ∉ B.punct) : glueQ β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk p) = B.u p ∧
      (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk p)).1 = B.a p + gluedShift x.1 (flo hB p) := by
  have h1 := glueQ_core hk hβ hp hp' (congrArg Prod.snd (hv.1 p hp'))
  rw [hv.1 p hp'] at h1
  exact h1

lemma gluedShift_zero_fun {m : ℕ} : gluedShift (0 : Fin m → ℝ) = 0 := by
  funext i
  refine Fin.cases gluedShift_zero (fun j => (gluedShift_succ j).1 rfl) i

/-- **For `r = 0`, `a = 0` the glued map is `ũ`.** -/
theorem glueMap_zero (hβ : IsCutoff β) (v : (ZSp δ hB N) 0) {p : (NodedSurface.sigma Y).S} (hp : p ∉ B.punct) :
    glueMap β 𝔅 L hk (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v) : (GSp δ hB N) 0)
      (MultiDisks.proj 𝔅.𝒟 (gluePar (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v) : (GSp δ hB N) 0)) hk p) = mapOf δ 𝔅 L hB v p := by
  set x : (GSp δ hB N) 0 := ((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v) with hx
  have hx' : x ∈ glueDom hB := mem_glueDom_zero (a := 0) (fun e => by rw [Pi.zero_apply, norm_zero]; norm_num) v
  have h0 : ∀ q : Sym2 (NodedSurface.sigma Y).S, glPar x q = 0 := fun q => by
    by_cases h : ∃ z : IfacePair B, s(z.1.1, z.1.2) = q
    · obtain ⟨z, rfl⟩ := h
      exact (glPar_iface_eq_zero_iff hx' z).2 rfl
    · by_cases h' : q ∈ (NodedSurface.sigma Y).nodes ∧ ∀ y ∈ q, y ∉ B.punct
      · exact glPar_node x ⟨q, h'⟩
      · rw [glPar, dif_neg h, dif_neg h']
  rw [glueMap_core 𝔅 L hk hβ x fun y h1 => absurd (by rw [gluePar_at hx', h0, gluingConst_zero]) h1, shiftedMap_apply 𝔅 L x hp]
  refine Prod.ext ?_ rfl
  change _ + gluedShift (0 : Fin B.top → ℝ) _ = _
  rw [gluedShift_zero_fun]
  exact add_zero _

variable (β 𝔅 L) in
/-- **The glued building** `⊕̄(r, a, ũ)`: the glued surface; the map `w = (a', u')`; the free punctures and marked points; the floors, where the floors `m` and `m+1`
become one floor if `r_m ≠ 0`; the orbits; the angles of `ũ` at the interfaces with `r_m = 0`. -/
def glueBuilding (x : (GSp δ hB N) 0) : BuildingData H (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk) :=
  (withAngles δ B 𝔅 hB x.2.2).glue 𝔅.𝒟 (gluePar x) x.1 hk (fun ζ => (glueMap β 𝔅 L hk x ζ).1) (glueQ β 𝔅 L hk x)

theorem admissible_withAngles {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) : (withAngles δ B 𝔅 hB x.2.2).Admissible (gluePar x) x.1 where
  nonneg := (admissible_gluePar hx).nonneg
  iface := (admissible_gluePar hx).iface

variable {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB)
include hx

/-- **The glued building satisfies all conditions which do not concern the map.** -/
theorem isShape_glueBuilding : (glueBuilding β 𝔅 L hk x).IsShape :=
  (isShape_withAngles 𝔅 x.2.2).glue hk (admissible_withAngles hx) (𝔅.free_subset_core _)

/-- The floors of the glued building: `floorIndex x.1 i` is the number of the interfaces `m < i` with `r_m = 0`. -/
theorem glueBuilding_floor {p : (NodedSurface.sigma Y).S} (hp : p ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x)) :
    (glueBuilding β 𝔅 L hk x).floor (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk p) = floorIndex x.1 (B.floor p) :=
  (isShape_withAngles 𝔅 x.2.2).glue_floor hk (admissible_withAngles hx) hp

omit hx in
/-- The height: the number of the interfaces with `r_m = 0`. -/
theorem glueBuilding_top : (glueBuilding β 𝔅 L hk x).top = floorIndex x.1 B.top := rfl

theorem glueBuilding_punct : (glueBuilding β 𝔅 L hk x).punct = MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' (B.punct ∩ MultiDisks.dom 𝔅.𝒟 (gluePar x)) :=
  (isShape_withAngles 𝔅 x.2.2).glue_punct hk (admissible_withAngles hx) (𝔅.free_subset_core _)

/-- **What remains for a stable building** (3.5): the regularity of the two components `a'`, `u'` of `w` and their classes at the nodes and ends, the limits along the
directions of the angles, and the three conditions on the areas. -/
theorem isBuilding_glueBuilding {κ : ℕ} {δ' : OrbitsStar H → ℝ} (D : BuildingData H (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk)) (hD : D = glueBuilding β 𝔅 L hk x)
    (ha : ContinuousOn D.a D.punctᶜ) (hu : ContinuousOn D.u D.punctᶜ)
    (regular : ∀ y, y ∉ D.punct → y ∉ (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).nodalPts → (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).IsHlocNear (F := ℝ) κ D.a y ∧
      (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).IsHlocNear (F := E) κ D.u y)
    (nodal : ∀ y y', D.IsNode y y' → (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).IsClassNear (F := ℝ) κ (δ' none) D.a y ∧
      (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).IsClassNear (F := E) κ (δ' none) D.u y ∧ D.a y = D.a y' ∧ D.u y = D.u y')
    (end_pos : ∀ z ∈ D.posAll, ∀ P, D.orbit z = some P → (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).HasEnd κ (δ' (some P)) 1 P.1 D.a D.u z)
    (end_neg : ∀ z ∈ D.negAll, ∀ P, D.orbit z = some P → (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).HasEnd κ (δ' (some P)) (-1) P.1 D.a D.u z)
    (angle_match : ∀ z z', ∀ v ∈ D.angle z z', ∃ q, (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).IsDirLimit D.u z v.1 q ∧
      (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).IsDirLimit D.u z' v.2 q)
    (area_nonneg : ∀ y, 0 ≤ D.area y) (stable : ∀ y, ¬ D.IsTrivialCyl y → D.IsUnstable y → 0 < D.area y)
    (nontrivial : ∀ i ≤ D.top, ∃ y, D.floor y = i ∧ ¬ D.IsTrivialCyl y) : D.IsBuilding κ δ' :=
  BuildingData.IsShape.isBuilding (hD ▸ isShape_glueBuilding hk hx) ha hu regular nodal end_pos end_neg angle_match area_nonneg stable nontrivial

end Build

/-! ## 7. The parameters `r` are functions of the glued map -/

section Levels

/-- The anchor points lie outside the discs at the nodal points. -/
def AnchorsOff (𝔅 : BuildingDisks B) (A : Anchors B) : Prop := ∀ i, ∀ p ∈ A.Υ i, ∀ c y, p ∉ Sigma.mk c '' (𝔅.𝒟 c).cdisk y 1

variable {β : ℝ → ℝ} {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {A : Anchors B}

/-- **The levels at the anchors** of a map on the glued surface: the average `ℓ_i(w)` of the `ℝ`-component over the images of the points of `Υ_i`. -/
def glueLevel (A : Anchors B) (𝒟 : MultiDisks Y) (a : MultiPar Y) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c))
    (w : (MultiDisks.glued 𝒟 a hk).S → Tgt N) (i : Fin (B.top + 1)) : ℝ :=
  ((A.Υ i).card : ℝ)⁻¹ * ∑ p ∈ A.Υ i, (w (MultiDisks.proj 𝒟 a hk p)).1

/-- **`ℓ_i(w) = s_i + ℓ_i(ũ)`.** -/
theorem glueLevel_glueMap (hβ : IsCutoff β) (hA : AnchorsOff 𝔅 A) (x : (GSp δ hB N) 0) (i : Fin (B.top + 1)) :
    glueLevel A 𝔅.𝒟 (gluePar x) hk (glueMap β 𝔅 L hk x) i = gluedShift x.1 i + anchorLevel 𝔅 L hB A x.2.2 i := by
  have h1 := congrFun (anchorLevel_zShift 𝔅 L hB A (gluedShift x.1) x.2.2) i
  rw [Pi.add_apply, add_comm] at h1
  rw [← h1, glueLevel, anchorLevel]
  refine congrArg _ (Finset.sum_congr rfl fun p hp => ?_)
  rw [glueMap_core 𝔅 L hk hβ x fun y _ h => hA i p hp p.1 y ⟨p.2, h, rfl⟩]
  rfl

theorem expProfile_pos' {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : 0 < expProfile r := by
  rw [expProfile, sub_pos, Real.exp_lt_exp]
  exact (one_lt_inv₀ h0).2 h1

theorem gluedShift_nonneg {m : ℕ} {r : Fin m → ℝ} (h : ∀ l, 0 ≤ r l ∧ r l < 1) (i : Fin (m + 1)) : 0 ≤ gluedShift r i := by
  induction i using Fin.induction with
  | zero => rw [gluedShift_zero]
  | succ l ih =>
    by_cases h0 : r l = 0
    · rw [(gluedShift_succ l).1 h0]
    · rw [(gluedShift_succ l).2 h0]
      exact add_nonneg ih (expProfile_pos' ((h l).1.lt_of_ne' h0) (h l).2).le

/-- **(5.b): the levels of the glued map**, for `ũ` in the slice `ℓ(ũ) = 0`: the lowest floor of every new floor has the level `0`; `r_m = 0` if and only if
`ℓ_{m+1}(w) = 0`; and `φ(r_m) = ℓ_{m+1}(w) - ℓ_m(w)` if `r_m > 0`. -/
theorem glueMap_levels (hβ : IsCutoff β) (hA : AnchorsOff 𝔅 A) {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) (hv : anchorLevel 𝔅 L hB A x.2.2 = 0) :
    (∀ i, glueLevel A 𝔅.𝒟 (gluePar x) hk (glueMap β 𝔅 L hk x) (floorBottom x.1 i) = 0) ∧
      (∀ m, x.1 m = 0 ↔ glueLevel A 𝔅.𝒟 (gluePar x) hk (glueMap β 𝔅 L hk x) m.succ = 0) ∧
      ∀ m, x.1 m ≠ 0 → expProfile (x.1 m) = glueLevel A 𝔅.𝒟 (gluePar x) hk (glueMap β 𝔅 L hk x) m.succ -
        glueLevel A 𝔅.𝒟 (gluePar x) hk (glueMap β 𝔅 L hk x) m.castSucc := by
  have hr : ∀ m, 0 ≤ x.1 m ∧ x.1 m < 1 := fun m => ⟨hx.2 m, hx.1.2.1 m⟩
  have e : ∀ i, glueLevel A 𝔅.𝒟 (gluePar x) hk (glueMap β 𝔅 L hk x) i = gluedShift x.1 i := fun i => by
    rw [glueLevel_glueMap hk hβ hA, hv, Pi.zero_apply, add_zero]
  refine ⟨fun i => by rw [e, gluedShift_bottom], fun m => ?_, fun m h0 => by rw [e, e, (gluedShift_succ m).2 h0]; ring⟩
  rw [e]
  refine ⟨(gluedShift_succ m).1, fun h => ?_⟩
  by_contra h0
  rw [(gluedShift_succ m).2 h0] at h
  have h1 := gluedShift_nonneg hr m.castSucc
  have h2 := expProfile_pos' ((hr m).1.lt_of_ne' h0) (hr m).2
  linarith

open Classical in
/-- The parameters which belong to the levels `l`: `0` if `l_{m+1} = 0`, and `φ⁻¹(l_{m+1} - l_m) = 1 / log(e + l_{m+1} - l_m)` otherwise. -/
def parOfLevels {m : ℕ} (l : Fin (m + 1) → ℝ) (j : Fin m) : ℝ := if l j.succ = 0 then 0 else (Real.log (Real.exp 1 + (l j.succ - l j.castSucc)))⁻¹

/-- **The parameters `r` are recovered from `w`** by the levels at the anchors, on the slice `ℓ(ũ) = 0`. -/
theorem r_eq_parOfLevels (hβ : IsCutoff β) (hA : AnchorsOff 𝔅 A) {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) (hv : anchorLevel 𝔅 L hB A x.2.2 = 0) :
    x.1 = parOfLevels (glueLevel A 𝔅.𝒟 (gluePar x) hk (glueMap β 𝔅 L hk x)) := by
  obtain ⟨-, h1, h2⟩ := glueMap_levels hk hβ hA hx hv
  funext m
  rw [parOfLevels]
  split_ifs with h
  · exact (h1 m).2 h
  · rw [← h2 m fun h0 => h ((h1 m).1 h0), expProfile, add_sub_cancel, Real.log_exp, inv_inv]

/-- Two elements of the slice whose glued maps have the same levels have the same `r`. -/
theorem r_eq_of_levels (hβ : IsCutoff β) (hA : AnchorsOff 𝔅 A) {x x' : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) (hx' : x' ∈ glueDom hB)
    (hv : anchorLevel 𝔅 L hB A x.2.2 = 0) (hv' : anchorLevel 𝔅 L hB A x'.2.2 = 0) (h : glueLevel A 𝔅.𝒟 (gluePar x) hk (glueMap β 𝔅 L hk x) =
      glueLevel A 𝔅.𝒟 (gluePar x') hk (glueMap β 𝔅 L hk x')) : x.1 = x'.1 := by
  rw [r_eq_parOfLevels hk hβ hA hx hv, h, ← r_eq_parOfLevels hk hβ hA hx' hv']

end Levels

/-! ## 8. Examples -/

/-- Discs which avoid the points of the anchor sets, if these are not special points. -/
theorem exists_buildingDisks_off [T2Space Q] {κ : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding κ δ₀) {A : Anchors B} (hA : ∀ i, ∀ p ∈ A.Υ i, p ∉ B.special) :
    ∃ 𝔅 : BuildingDisks B, AnchorsOff 𝔅 A := by
  classical
  set F : Set (NodedSurface.sigma Y).S := ⋃ i, (A.Υ i : Set (NodedSurface.sigma Y).S) with hF
  have hFf : F.Finite := finite_iUnion fun i => (A.Υ i).finite_toSet
  obtain ⟨𝔅, h𝔅⟩ := exists_buildingDisks hB (U := fun x => (F \ {x})ᶜ) fun x =>
    (hFf.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  refine ⟨𝔅, fun i p hp c y hpy => ?_⟩
  have ny : (⟨c, y.1⟩ : (NodedSurface.sigma Y).S) ∈ (NodedSurface.sigma Y).nodalPts := mem_nodalPts_sigma.2 y.2
  have hf : (⟨c, y.1⟩ : (NodedSurface.sigma Y).S) ∉ B.neg ∪ B.pos := fun h =>
    Set.disjoint_left.1 hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) ny
  obtain ⟨p', hp', rfl⟩ := hpy
  have h1 : (⟨c, p'⟩ : (NodedSurface.sigma Y).S) ∈ (𝔅.chart ⟨c, y.1⟩).symm '' closedBall 0 1 := by
    refine ⟨(𝔅.𝒟 c).chart y p', mem_closedBall_zero_iff.2 hp'.2, ?_⟩
    rw [chart_nodal' y hf, sigmaChart_symm, ((𝔅.𝒟 c).chart y).left_inv hp'.1]
  refine h𝔅 _ (Or.inr ny) h1 ⟨mem_iUnion.2 ⟨i, hp⟩, fun h => hA i _ hp ?_⟩
  rw [mem_singleton_iff.1 h]
  exact Or.inr ny

/-- **Every building over a closed manifold can be glued at all interfaces**: there are discs, anchor sets, a map `ũ` in the slice `ℓ = 0` and `0 < r < 1` with
`(r, 0, ũ)` in the domain. The glued building has one floor, and `r` is recovered from the glued map. -/
theorem exists_glueBuilding [T2Space Q] [CompactSpace Q] (hB : B.IsBuilding 3 (δ.δ 0).δ) :
    ∃ (N : ℕ) (𝔅 : BuildingDisks B) (L : BaseLoops B N) (A : Anchors B) (x : (GSp δ hB N) 0) (β : ℝ → ℝ) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (Y c).j),
      IsCutoff β ∧ AnchorsOff 𝔅 A ∧ anchorLevel 𝔅 L hB A x.2.2 = 0 ∧ x ∈ glueDom hB ∧ (∀ m, 0 < x.1 m) ∧
        (glueBuilding β 𝔅 L hk x).IsShape ∧ (glueBuilding β 𝔅 L hk x).top = 0 ∧
        x.1 = parOfLevels (glueLevel A 𝔅.𝒟 (gluePar x) hk (glueMap β 𝔅 L hk x)) := by
  obtain ⟨N, ⟨L⟩⟩ := exists_baseLoops_compact hB
  obtain ⟨A, -, hA⟩ := exists_anchors hB
  obtain ⟨𝔅, h𝔅⟩ := exists_buildingDisks_off hB fun i p hp => (hA i p hp).2
  obtain ⟨v₀, -⟩ := exists_center 𝔅 L hB
  have hv := (anchorRetr_spec 𝔅 L hB A).2.1 v₀
  obtain ⟨ε, hε, h1⟩ := exists_glueDom_of_small (hB := hB) (a := 0) (fun e => by rw [Pi.zero_apply, norm_zero]; norm_num) (anchorRetr 𝔅 L hB A v₀)
  have hx := h1 (fun _ => ε / 2) (fun _ => (half_pos hε).le) fun _ => half_lt_self hε
  set x : (GSp δ hB N) 0 := ((fun _ => ε / 2 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), anchorRetr 𝔅 L hB A v₀) with hxd
  have hk : ∀ c, (𝔅.𝒟 c).AgreesOn (Y c).j := fun _ => SmallDiskStructure.agreesOn_j
  have hβ := Neck.isCutoff_stdCutoff
  have h2 := isShape_glueBuilding (β := Neck.stdCutoff) (L := L) hk hx
  have h3 := r_eq_parOfLevels (L := L) hk hβ h𝔅 hx hv
  have h4 : (glueBuilding Neck.stdCutoff 𝔅 L hk x).top = 0 := by
    rw [glueBuilding_top, floorIndex_last]
    exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun m _ h => (half_pos hε).ne' h)
  exact ⟨N, 𝔅, L, A, x, Neck.stdCutoff, hk, hβ, h𝔅, hv, hx, fun _ => half_pos hε, h2, h4, h3⟩

open Ellipsoid in
/-- **An example with one interface**: a building of height two over the ellipsoid `S³` with an interface pair, and `0 < r` with `(r, 0, ũ)` in the domain. -/
theorem exists_glue_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (B : BuildingData (ellSH hb) (NodedSurface.sigma Y))
      (hB : B.IsBuilding 3 (δ.δ 0).δ) (N : ℕ) (x : (GSp δ hB N) 0), B.top = 1 ∧ Nonempty (IfacePair B) ∧ x ∈ glueDom hB ∧ ∀ m, 0 < x.1 m := by
  obtain ⟨δ, I, hI, Y, B, hB, -, -, -, -, -, h1, h2, -⟩ := exists_mapSpace_ellipsoid hb hirr
  obtain ⟨N, _, _, _, x, _, _, -, -, -, hx, h3, -⟩ := exists_glueBuilding hB
  exact ⟨δ, I, hI, Y, B, hB, N, x, h1, h2, hx, h3⟩

end SFT
