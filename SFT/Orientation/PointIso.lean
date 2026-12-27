import SFT.Orientation.CentreRelated
import SFT.Perturbation.PieceLimitsTrivial

/-!
# The building at a point of a chart, on the surface of the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §2.3, Lecture 8.4 and §18.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179 (2017), §2.1.

Let the surface `S` of the centre of a chart `X` have no nodal points. Then nothing is glued, and the building `Ψ(p)` of a point `p = (·, v)` lives on `S` with the complex structure `j(v)`.

* `ChartData.srfIso`: the isomorphism `y ↦ [y]` of `(S, j(v))` with the surface of `Ψ(p)`.
* `ChartData.isoPt Φ₀`: an isomorphism `Φ₀` of the building at the centre of `X` with the building of `X'` at `p₀'`, read as an isomorphism `(S, j) → (S', j'(v₀'))`; its effect on punctures, special points, end systems, floors, maps and trivial cylinders.
* `ChartData.visible_point`: near every point of the chart the glued maps are `ũ`, off the punctures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.ChartData

open SFT SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingFamily Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

variable {X X' : ChartData δ}

/-! ## 1. The surface -/

section Srf

variable (hN : (NodedSurface.sigma X.Y).nodalPts = ∅) {p : X.Sp 0} (hp : p ∈ X.O)

include hN hp in
theorem mem_dom_all (y : X.Srf.S) : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) :=
  (mem_dom_iff_member (.of_mem (mem_glueDom hp)) (goodAt hp).param).2 (mem_dom_of_noNode hN y.1 _ y.2)

include hN hp in
theorem pr_injective : Injective (ChartData.pr p) := fun y y' h => by
  rcases (MultiDisks.proj_eq_iff (X.𝓕.agrees_parO p) (mem_dom_all hN hp y) (mem_dom_all hN hp y')).1 h with h1 | ⟨c, x, -⟩
  · exact h1
  · exact absurd (mem_nodalPts_sigma.2 x.2 : (⟨c, x.1⟩ : (NodedSurface.sigma X.Y).S) ∈ (NodedSurface.sigma X.Y).nodalPts) (by rw [hN]; exact notMem_empty _)

include hN hp in
theorem pr_bijective : Bijective (ChartData.pr p) :=
  ⟨pr_injective hN hp, fun ζ => (X.exists_pr p ζ).imp fun _ h => h.2⟩

/-- **The building at `p` lives on the surface of the centre**: `y ↦ [y]` is an isomorphism of `(S, j(v))` with the surface of `Ψ(p)`. -/
def srfIso : (X.Srf.withJ (X.strJ p.2)).Iso (X.glued p hp).dom where
  φ :=
    { toEquiv := Equiv.ofBijective (ChartData.pr p) (pr_bijective hN hp)
      contMDiff_toFun := fun y => MultiDisks.contMDiffAt_proj (X.𝓕.agrees_parO p) (mem_dom_all hN hp y)
      contMDiff_invFun := fun ζ => by
        obtain ⟨y, hy, rfl⟩ := X.exists_pr p ζ
        refine (MultiDisks.contMDiffAt_iff_comp_proj (X.𝓕.agrees_parO p) (n := ⊤) hy).2 ?_
        refine contMDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
        exact (Equiv.ofBijective (ChartData.pr p) (pr_bijective hN hp)).symm_apply_apply z }
  holo y := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := MultiDisks.D_J (X.𝓕.agrees_parO p) (mem_dom_all hN hp y) v
    have h2 : (MultiDisks.withK (X.str p)).j = X.strJ p.2 := withK_str hp
    exact (congrArg (fun j : AlmostComplexStructure E2 X.Srf.S => MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y (j.J y v)) h2).symm.trans h1
  nodes := by
    have h0 : ∀ q : Sym2 X.Srf.S, q ∉ X.Srf.nodes := fun q hq => by
      induction q with
      | _ x y => exact notMem_empty x (hN ▸ (⟨_, hq, Sym2.mem_mk_left _ _⟩ : x ∈ (NodedSurface.sigma X.Y).nodalPts))
    ext q
    constructor
    · rintro ⟨q', hq, -⟩; exact absurd hq (h0 q')
    · intro hq
      induction q with
      | _ x y =>
        obtain ⟨z, z', h1, -⟩ := (MultiDisks.mem_nodes_glued (X.𝓕.agrees_parO p)).1 hq
        exact absurd h1 (h0 _)

theorem srfIso_apply (y : X.Srf.S) : (srfIso hN hp).φ y = ChartData.pr p y := rfl

theorem srfIso_D (y : X.Srf.S) : (srfIso hN hp).D y = MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y := rfl

end Srf

/-! ## 2. The glued maps near a point -/

/-- **Near every point of the chart the glued maps are `ũ`**, off the punctures, if there are no nodal points. -/
theorem visible_point (hN : (NodedSurface.sigma X.Y).nodalPts = ∅) (p₀ : X.Sp 0) {K : Set (NodedSurface.sigma X.Y).S} (hK : Core X K) : Visible X K p₀ :=
  Eventually.of_forall fun p hp y hy => ⟨mem_dom_all hN hp y, repVal_core X.hβ (.of_mem (mem_glueDom hp)) (goodAt hp).param (fun h => by
    obtain ⟨x, -⟩ := mem_union.1 h
    exact absurd (mem_nodalPts_sigma.2 x.2 : (⟨y.1, x.1⟩ : (NodedSurface.sigma X.Y).S) ∈ (NodedSurface.sigma X.Y).nodalPts) (by rw [hN]; exact notMem_empty _)) fun h => hK.2 y hy (Or.inl h)⟩

/-- **The trivial cylinders of the building at `p`** are those of the building at the centre, if the areas of the parts agree. -/
theorem trivialCyl_point [CompactSpace Q] (hN : (NodedSurface.sigma X.Y).nodalPts = ∅) {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (X.glued p hp).data.u) (y : X.Srf.S) :
    (X.glued p hp).data.IsTrivialCyl (ChartData.pr p y) ↔ X.B.IsTrivialCyl y := by
  let e := (srfIso hN hp).φ.toHomeomorph
  constructor
  · intro h
    let W' : Set (X.glued p hp).dom.S := {ζ | (X.glued p hp).data.IsTrivialCyl ζ}
    have h1 : IsClopen W' := BuildingData.isClopen_trivialCyl
    exact (trivial_iff_glued hp ha (W := e ⁻¹' W') (h1.preimage e.continuous) h1 fun y _ => Iff.rfl).1 (fun ζ h => h) y h
  · intro h
    let W : Set X.Srf.S := {y | X.B.IsTrivialCyl y}
    have h1 : IsClopen W := BuildingData.isClopen_trivialCyl
    exact (trivial_iff_glued hp ha (W' := e '' W) h1 ⟨e.isClosedMap _ h1.1, e.isOpenMap _ h1.2⟩ fun y _ => (e.injective.mem_set_image (a := y))).2 (fun y h => h) _ ⟨y, h, rfl⟩

/-! ## 3. An isomorphism of the centre with the building at a point -/

section Pt

variable {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} (hN : (NodedSurface.sigma X.Y).nodalPts = ∅) (hN' : (NodedSurface.sigma X'.Y).nodalPts = ∅) (Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp'))

/-- `Φ₀`, on the building at the centre itself. -/
def toPt : Building.Iso (bld X.hB) (X'.glued p₀' hp') := X.exists_isoCenter.choose.trans Φ₀

theorem toPt_apply (y : X.Srf.S) : (toPt Φ₀).φ.φ y = Φ₀.φ.φ (ChartData.pr X.center y) :=
  congrArg Φ₀.φ.φ (X.exists_isoCenter.choose_spec y)

/-- **An isomorphism of the building at the centre of `X` with the building at `p₀'`, read on the surfaces of the centres**: an isomorphism `(S, j) → (S', j'(v₀'))`. -/
def isoPt : X.Srf.Iso (X'.Srf.withJ (X'.strJ p₀'.2)) := (toPt Φ₀).φ.trans (srfIso hN' hp').symm

theorem pr_isoPt (y : X.Srf.S) : ChartData.pr p₀' ((isoPt hN' Φ₀).φ y) = (toPt Φ₀).φ.φ y := (srfIso hN' hp').φ_symm_apply _

theorem isoPt_eq_iff {s : X.Srf.S} {x : X'.Srf.S} : (isoPt hN' Φ₀).φ s = x ↔ Φ₀.φ.φ (ChartData.pr X.center s) = ChartData.pr p₀' x := by
  rw [← toPt_apply, ← pr_isoPt hN' Φ₀]
  exact (pr_injective hN' hp').eq_iff.symm

/-- The derivatives of the projections and of the isomorphism. -/
theorem D_isoPt (y : X.Srf.S) (v : E2) : MultiDisks.D X'.𝓕.𝔅.𝒟 (gluePar p₀'.1) (X'.𝓕.agrees_parO p₀') ((isoPt hN' Φ₀).φ y) ((isoPt hN' Φ₀).D y v) = (toPt Φ₀).φ.D y v := by
  have h1 : (isoPt hN' Φ₀).trans (srfIso hN' hp') = (toPt Φ₀).φ := NodedSurface.Iso.ext fun z => (srfIso hN' hp').φ_symm_apply _
  have h2 := NodedSurface.Iso.D_trans (isoPt hN' Φ₀) (srfIso hN' hp') y
  rw [h1] at h2
  exact (congrArg (fun L : E2 →L[ℝ] E2 => L v) h2).symm

theorem image_iff {A : Set X.Srf.S} {A' : Set X'.Srf.S} (h : (toPt Φ₀).φ.φ '' A = ChartData.pr p₀' '' A') (x : X.Srf.S) : x ∈ A ↔ (isoPt hN' Φ₀).φ x ∈ A' := by
  have h1 : x ∈ A ↔ (toPt Φ₀).φ.φ x ∈ (toPt Φ₀).φ.φ '' A := (toPt Φ₀).φ.φ.injective.mem_set_image.symm
  have h2 : (toPt Φ₀).φ.φ x ∈ (toPt Φ₀).φ.φ '' A ↔ ChartData.pr p₀' ((isoPt hN' Φ₀).φ x) ∈ ChartData.pr p₀' '' A' := iff_of_eq (congrArg₂ (fun z (B : Set (X'.glued p₀' hp').dom.S) => z ∈ B) (pr_isoPt hN' Φ₀ x).symm h)
  exact h1.trans (h2.trans (pr_injective hN' hp').mem_set_image)

theorem mem_punct_isoPt (x : X.Srf.S) : x ∈ X.B.punct ↔ (isoPt hN' Φ₀).φ x ∈ X'.B.punct := by
  have h1 : x ∈ X.B.punct ↔ (toPt Φ₀).φ.φ x ∈ (X'.glued p₀' hp').data.punct :=
    Set.ext_iff.1 ((toPt Φ₀).rel.punct.symm.trans (BuildingData.punct_pull (B := (X'.glued p₀' hp').data) (e := (toPt Φ₀).φ))) x
  rw [h1, ← pr_isoPt hN' Φ₀]
  exact glueBuilding_mem_punct (mem_glueDom hp') (mem_dom_all hN' hp' _)

theorem mem_neg_isoPt (x : X.Srf.S) : x ∈ X.B.neg ↔ (isoPt hN' Φ₀).φ x ∈ X'.B.neg := image_iff hN' Φ₀ (toPt Φ₀).neg x

theorem mem_pos_isoPt (x : X.Srf.S) : x ∈ X.B.pos ↔ (isoPt hN' Φ₀).φ x ∈ X'.B.pos := image_iff hN' Φ₀ (toPt Φ₀).pos x

theorem mem_mark_isoPt (x : X.Srf.S) : x ∈ X.B.mark ↔ (isoPt hN' Φ₀).φ x ∈ X'.B.mark := image_iff hN' Φ₀ (toPt Φ₀).mark x

include hN in
theorem mem_special_isoPt (x : X.Srf.S) : x ∈ X.B.special ↔ (isoPt hN' Φ₀).φ x ∈ X'.B.special := by
  have h0 : ∀ y, y ∉ (NodedSurface.sigma X.Y).nodalPts := fun y => by rw [hN]; exact notMem_empty _
  have h0' : ∀ y, y ∉ (NodedSurface.sigma X'.Y).nodalPts := fun y => by rw [hN']; exact notMem_empty _
  exact or_congr (or_congr (or_congr (mem_neg_isoPt hN' Φ₀ x) (mem_mark_isoPt hN' Φ₀ x)) (mem_pos_isoPt hN' Φ₀ x)) (iff_of_false (h0 _) (h0' _))

theorem orbit_isoPt (x : X.Srf.S) : X'.B.orbit ((isoPt hN' Φ₀).φ x) = X.B.orbit x := by
  have h1 := (toPt Φ₀).orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt x
  have h2 : (X'.glued p₀' hp').data.orbit (ChartData.pr p₀' ((isoPt hN' Φ₀).φ x)) = X'.B.orbit ((isoPt hN' Φ₀).φ x) := glued_orbit hp' (mem_dom_all hN' hp' _)
  exact h2.symm.trans ((congrArg (X'.glued p₀' hp').data.orbit (pr_isoPt hN' Φ₀ x)).trans h1)

include hN in
/-- **The end systems** correspond to each other. -/
theorem compatOn_isoPt : CompatOn (isoPt hN' Φ₀) (endSystem δ X.hB) ((endSystem δ X'.hB).withJ (X'.strJ p₀'.2)) where
  Γ x := mem_punct_isoPt hN' Φ₀ x
  D x y := iff_of_false (fun h => notMem_empty x (hN ▸ (⟨_, h.1, Sym2.mem_mk_left _ _⟩ : x ∈ (NodedSurface.sigma X.Y).nodalPts)))
    fun h => notMem_empty ((isoPt hN' Φ₀).φ x) (hN' ▸ (⟨_, h.1, Sym2.mem_mk_left _ _⟩ : (isoPt hN' Φ₀).φ x ∈ (NodedSurface.sigma X'.Y).nodalPts))
  w m x _ := congrArg (δ.δ m).δ (orbit_isoPt hN' Φ₀ x).symm

/-- **The maps to `Q`** correspond to each other. -/
theorem u_isoPt {y : X.Srf.S} (hy : y ∉ X.B.punct) : X.B.u y = (X'.glued p₀' hp').data.u (ChartData.pr p₀' ((isoPt hN' Φ₀).φ y)) := by
  rw [pr_isoPt]; exact ((toPt Φ₀).comm_u y hy).symm

/-- **The `ℝ`-components** differ by a constant, if the building has one floor. -/
theorem exists_shiftPt (hT : X.B.top = 0) : ∃ c : ℝ, ∀ y ∉ X.B.punct, X.B.a y = (X'.glued p₀' hp').data.a (ChartData.pr p₀' ((isoPt hN' Φ₀).φ y)) + c := by
  obtain ⟨c, hc⟩ := (toPt Φ₀).comm_a
  refine ⟨-c 0, fun y hy => ?_⟩
  have h1 : (X'.glued p₀' hp').data.a ((toPt Φ₀).φ.φ y) = X.B.a y + c (X.B.floor y) := hc y hy
  have h2 : X.B.floor y = 0 := Nat.le_zero.1 (hT ▸ X.hB.floor_le y)
  rw [pr_isoPt, h1, h2]; ring

/-- **The trivial cylinders** correspond to each other. -/
theorem cyl_isoPt [CompactSpace Q] (ha : SameAreas (X'.𝓕.agrees_parO p₀') H X'.B.u (X'.glued p₀' hp').data.u) (y : X.Srf.S) : X'.B.IsTrivialCyl ((isoPt hN' Φ₀).φ y) ↔ X.B.IsTrivialCyl y := by
  have h1 := trivialCyl_point hN' hp' ha ((isoPt hN' Φ₀).φ y)
  have h2 := iff_of_eq (congrArg (X'.glued p₀' hp').data.IsTrivialCyl (pr_isoPt hN' Φ₀ y))
  exact h1.symm.trans (h2.trans (Building.isTrivialCyl_iso (toPt Φ₀) y))

end Pt

end SFT.ChartData
