/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Building.GivenFamilies
import SFT.Building.HalvesIso
import SFT.Perturbation.ProductPositionPiece

/-!
# The lower and the upper part of a glued building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 8.4.

Let `B` be a building with lower part `C₁` and upper part `C₂`, and let `r = 0` at the interface between them.

* **`Halved.exists_halvesUpTo`**: the glued building of `B` consists of the glued buildings of `C₁` and `C₂`, by the maps `[y] ↦ [e₁(y)]` and `[y] ↦ [e₂(y)]`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface BuildingData SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I₁ I₂ : Type} [Finite I] [Finite I₁] [Finite I₂] {Y : I → NodalSurface 0} {Y₁ : I₁ → NodalSurface 0} {Y₂ : I₂ → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C₁ : BuildingData H (NodedSurface.sigma Y₁)} {C₂ : BuildingData H (NodedSurface.sigma Y₂)}
  {e₁ : (NodedSurface.sigma Y₁).S → (NodedSurface.sigma Y).S} {e₂ : (NodedSurface.sigma Y₂).S → (NodedSurface.sigma Y).S}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {hC₁ : C₁.IsBuilding 3 (δ.δ 0).δ} {hC₂ : C₂.IsBuilding 3 (δ.δ 0).δ} {N : ℕ}
  {𝔅 : BuildingDisks B} {𝔅₁ : BuildingDisks C₁} {𝔅₂ : BuildingDisks C₂} {L : BaseLoops B N} {L₁ : BaseLoops C₁ N} {L₂ : BaseLoops C₂ N}
  {k : ∀ c, AlmostComplexStructure E2 (Y c).S} {k₁ : ∀ c, AlmostComplexStructure E2 (Y₁ c).S} {k₂ : ∀ c, AlmostComplexStructure E2 (Y₂ c).S} {β : ℝ → ℝ}

/-- The rays in the coordinates of the glued surfaces. -/
theorem image_crossRays {m₁ : MultiPar Y₁} {m₂ : MultiPar Y₂} (hk₁ : ∀ c, (𝔅₁.𝒟 c).AgreesOn (k₁ c)) (hk₂ : ∀ c, (𝔅₂.𝒟 c).AgreesOn (k₂ c))
    {y : (NodedSurface.sigma Y₁).S} {y' : (NodedSurface.sigma Y₂).S} (hd : y ∈ MultiDisks.dom 𝔅₁.𝒟 m₁) (hd' : y' ∈ MultiDisks.dom 𝔅₂.𝒟 m₂)
    {χ₁ : OpenPartialHomeomorph (NodedSurface.sigma Y₁).S ℂ} {χ₂ : OpenPartialHomeomorph (NodedSurface.sigma Y₂).S ℂ}
    {φ₁ : OpenPartialHomeomorph (MultiDisks.glued 𝔅₁.𝒟 m₁ hk₁).S ℂ} {φ₂ : OpenPartialHomeomorph (MultiDisks.glued 𝔅₂.𝒟 m₂ hk₂).S ℂ}
    (h₁ : ∀ v, (MultiDisks.glued 𝔅₁.𝒟 m₁ hk₁).dφ φ₁ (MultiDisks.proj 𝔅₁.𝒟 m₁ hk₁ y) (MultiDisks.D 𝔅₁.𝒟 m₁ hk₁ y v) = (NodedSurface.sigma Y₁).dφ χ₁ y v)
    (h₂ : ∀ v, (MultiDisks.glued 𝔅₂.𝒟 m₂ hk₂).dφ φ₂ (MultiDisks.proj 𝔅₂.𝒟 m₂ hk₂ y') (MultiDisks.D 𝔅₂.𝒟 m₂ hk₂ y' v) = (NodedSurface.sigma Y₂).dφ χ₂ y' v) (θ : ℝ) :
    Prod.map (MultiDisks.D 𝔅₁.𝒟 m₁ hk₁ y) (MultiDisks.D 𝔅₂.𝒟 m₂ hk₂ y') '' crossRays χ₁ χ₂ y y' θ = crossRays φ₁ φ₂ (MultiDisks.proj 𝔅₁.𝒟 m₁ hk₁ y) (MultiDisks.proj 𝔅₂.𝒟 m₂ hk₂ y') θ := by
  ext ⟨w₁, w₂⟩
  constructor
  · rintro ⟨⟨v₁, v₂⟩, ⟨r, hr, h3⟩, h4⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
    exact ⟨r, hr, by simp only [h₁, h₂]; exact h3⟩
  · rintro ⟨r, hr, h3⟩
    obtain ⟨w₁, rfl⟩ := (MultiDisks.D_bijective hk₁ hd).2 w₁
    obtain ⟨w₂, rfl⟩ := (MultiDisks.D_bijective hk₂ hd').2 w₂
    simp only [h₁, h₂] at h3
    exact ⟨(w₁, w₂), ⟨r, hr, h3⟩, rfl⟩

namespace Halved

variable (h : Halved B C₁ C₂ e₁ e₂)
include h

/-- **The glued building of `B` consists of the glued buildings of the two parts.** -/
theorem exists_halvesUpTo [T2Space Q] (hβ : IsCutoff β) (hD₁ : DiscRestr 𝔅₁ 𝔅 e₁) (hD₂ : DiscRestr 𝔅₂ 𝔅 e₂) (hL₁ : LoopRestr L₁ L e₁) (hL₂ : LoopRestr L₂ L e₂)
    (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) (hk₁ : ∀ c, (𝔅₁.𝒟 c).AgreesOn (k₁ c)) (hk₂ : ∀ c, (𝔅₂.𝒟 c).AgreesOn (k₂ c)) {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB)
    (g₁ : GlueEmb e₁ 𝔅₁.𝒟 𝔅.𝒟 (gluePar (h.low.resG hC₁ hB h.topL h.resL x)) (gluePar x) k₁ k) (g₂ : GlueEmb e₂ 𝔅₂.𝒟 𝔅.𝒟 (gluePar (h.upp.resG hC₂ hB h.topU h.resU x)) (gluePar x) k₂ k)
    (u₁ : Agree.Uncut C₁ 0 x.1) (u₂ : Agree.Uncut C₂ (C₁.top + 1) x.1) (hb : (glueBuilding β 𝔅 L hk x).IsBuilding 3 (δ.δ 0).δ)
    (hb₁ : (glueBuilding β 𝔅₁ L₁ hk₁ (h.low.resG hC₁ hB h.topL h.resL x)).IsBuilding 3 (δ.δ 0).δ) (hb₂ : (glueBuilding β 𝔅₂ L₂ hk₂ (h.upp.resG hC₂ hB h.topU h.resU x)).IsBuilding 3 (δ.δ 0).δ)
    (hv : ∀ ζ ∉ (glueBuilding β 𝔅 L hk x).punct, (glueMap β 𝔅 L hk x ζ).2 ∈ range L.emb) :
    ∃ a b, Nonempty (Building.HalvesUpTo (α := ⟨_, _, hb₁⟩) (β := ⟨_, _, hb₂⟩) (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) a b) ∧
      (∀ y ∈ MultiDisks.dom 𝔅₁.𝒟 (gluePar (h.low.resG hC₁ hB h.topL h.resL x)), a (MultiDisks.proj 𝔅₁.𝒟 _ hk₁ y) = MultiDisks.proj 𝔅.𝒟 (gluePar x) hk (e₁ y)) ∧
      ∀ y ∈ MultiDisks.dom 𝔅₂.𝒟 (gluePar (h.upp.resG hC₂ hB h.topU h.resU x)), b (MultiDisks.proj 𝔅₂.𝒟 _ hk₂ y) = MultiDisks.proj 𝔅.𝒟 (gluePar x) hk (e₂ y) := by
  obtain ⟨p₁, Φ₁, hΦ₁⟩ := h.low.exists_glued_part_proj h.topL h.resL hβ hD₁ hL₁ hk₁ hk hx g₁ u₁ hb hb₁ hv rfl
  obtain ⟨p₂, Φ₂, hΦ₂⟩ := h.upp.exists_glued_part_proj h.topU h.resU hβ hD₂ hL₂ hk₂ hk hx g₂ u₂ hb hb₂ hv rfl
  have f0 : floorIndex x.1 0 = 0 := floorIndex_zero _
  have hm : C₁.top < B.top := by have := h.top; omega
  have f1 : floorIndex x.1 (C₁.top + 1) = floorIndex x.1 C₁.top + 1 := floorIndex_succ_of_eq (m := ⟨C₁.top, hm⟩) (u₂ _ (Or.inl rfl))
  have hs₁ : ∀ y ∈ MultiDisks.dom 𝔅₁.𝒟 (gluePar (h.low.resG hC₁ hB h.topL h.resL x)), e₁ y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) := fun y hy => (g₁.mem_dom_iff y).2 hy
  have hs₂ : ∀ y ∈ MultiDisks.dom 𝔅₂.𝒟 (gluePar (h.upp.resG hC₂ hB h.topU h.resU x)), e₂ y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) := fun y hy => (g₂.mem_dom_iff y).2 hy
  have r₁ := (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).range_incl p₁.clopen
  have r₂ := (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).range_incl p₂.clopen
  refine ⟨fun ζ => (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).incl p₁.clopen (Φ₁.φ.symm.φ ζ), fun ζ => (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).incl p₂.clopen (Φ₂.φ.symm.φ ζ),
    ⟨{ α' := _, β' := _, a' := _, b' := _, f := Φ₁, g := Φ₂
       halves := ⟨(congrArg (fun s => BuildingData.Agree _ _ _ s) f0).mp p₁.agree, (congrArg (fun s => BuildingData.Agree _ _ _ s) ?_).mp p₂.agree, ?_, fun ζ => ?_⟩
       eqa := fun ζ => congrArg _ (Φ₁.φ.φ.symm_apply_apply ζ)
       eqb := fun ζ => congrArg _ (Φ₂.φ.φ.symm_apply_apply ζ) }⟩, fun y hy => ?_, fun y hy => ?_⟩
  · change floorIndex x.1 (C₁.top + 1) = floorIndex x.1 (0 + C₁.top) - floorIndex x.1 0 + 1
    rw [f1, f0, zero_add]; rfl
  · change floorIndex x.1 B.top = floorIndex x.1 (0 + C₁.top) - floorIndex x.1 0 + (floorIndex x.1 (C₁.top + 1 + C₂.top) - floorIndex x.1 (C₁.top + 1)) + 1
    have h2 : C₁.top + 1 + C₂.top = B.top := by have := h.top; omega
    have h3 : floorIndex x.1 (C₁.top + 1) ≤ floorIndex x.1 B.top := floorIndex_mono _ (by omega)
    rw [h2, f0, zero_add]
    omega
  · obtain ⟨q, hq, rfl⟩ := MultiDisks.exists_rep hk ζ
    exact (h.cover q).imp (fun h1 => r₁.superset ⟨q, ⟨h1, hq⟩, rfl⟩) fun h1 => r₂.superset ⟨q, ⟨h1, hq⟩, rfl⟩
  · obtain ⟨ζ, hζ⟩ := r₁.superset ⟨e₁ y, ⟨⟨y, rfl⟩, hs₁ y hy⟩, rfl⟩
    exact (congrArg (fun t => (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).incl p₁.clopen (Φ₁.φ.symm.φ t)) (hΦ₁ y hy ζ hζ)).symm.trans ((congrArg _ (Φ₁.φ.φ.symm_apply_apply ζ)).trans hζ)
  · obtain ⟨ζ, hζ⟩ := r₂.superset ⟨e₂ y, ⟨⟨y, rfl⟩, hs₂ y hy⟩, rfl⟩
    exact (congrArg (fun t => (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).incl p₂.clopen (Φ₂.φ.symm.φ t)) (hΦ₂ y hy ζ hζ)).symm.trans ((congrArg _ (Φ₂.φ.φ.symm_apply_apply ζ)).trans hζ)

/-- **The angles at the interface between the two parts**, in the coordinates of the glued buildings of the parts. -/
theorem angle_eq_crossRays (hC₁ : C₁.IsBuilding 3 (δ.δ 0).δ) (hC₂ : C₂.IsBuilding 3 (δ.δ 0).δ) (hD₁ : DiscRestr 𝔅₁ 𝔅 e₁) (hD₂ : DiscRestr 𝔅₂ 𝔅 e₂)
    (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) {m₁ : MultiPar Y₁} {m₂ : MultiPar Y₂}
    (hk₁ : ∀ c, (𝔅₁.𝒟 c).AgreesOn (k₁ c)) (hk₂ : ∀ c, (𝔅₂.𝒟 c).AgreesOn (k₂ c)) (g₁ : GlueEmb e₁ 𝔅₁.𝒟 𝔅.𝒟 m₁ (gluePar x) k₁ k) (g₂ : GlueEmb e₂ 𝔅₂.𝒟 𝔅.𝒟 m₂ (gluePar x) k₂ k) (u₁ : Agree.Uncut C₁ 0 x.1)
    {a : (MultiDisks.glued 𝔅₁.𝒟 m₁ hk₁).S → (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S} {b : (MultiDisks.glued 𝔅₂.𝒟 m₂ hk₂).S → (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S}
    (ha : ∀ y ∈ MultiDisks.dom 𝔅₁.𝒟 m₁, a (MultiDisks.proj 𝔅₁.𝒟 m₁ hk₁ y) = MultiDisks.proj 𝔅.𝒟 (gluePar x) hk (e₁ y))
    (hb : ∀ y ∈ MultiDisks.dom 𝔅₂.𝒟 m₂, b (MultiDisks.proj 𝔅₂.𝒟 m₂ hk₂ y) = MultiDisks.proj 𝔅.𝒟 (gluePar x) hk (e₂ y))
    {y : (NodedSurface.sigma Y₁).S} {y' : (NodedSurface.sigma Y₂).S} (hy : y ∈ C₁.punct) (hy' : y' ∈ C₂.punct) (hi : B.IsIface (e₁ y) (e₂ y')) (hd : y ∈ MultiDisks.dom 𝔅₁.𝒟 m₁) (hd' : y' ∈ MultiDisks.dom 𝔅₂.𝒟 m₂) :
    Prod.map (tm _ _ a (MultiDisks.proj 𝔅₁.𝒟 m₁ hk₁ y)) (tm _ _ b (MultiDisks.proj 𝔅₂.𝒟 m₂ hk₂ y')) ⁻¹' (glueBuilding β 𝔅 L hk x).angle (a (MultiDisks.proj 𝔅₁.𝒟 m₁ hk₁ y)) (b (MultiDisks.proj 𝔅₂.𝒟 m₂ hk₂ y')) =
      Prod.map (MultiDisks.D 𝔅₁.𝒟 m₁ hk₁ y) (MultiDisks.D 𝔅₂.𝒟 m₂ hk₂ y') '' crossRays (𝔅₁.chart y) (𝔅₂.chart y') y y' ((ZSp.par x.2.2).1 ⟨(e₁ y, e₂ y'), hi⟩).2.2.2 := by
  obtain ⟨ψ₁, -, i2, -, -, i5⟩ := g₁.exists_emb hk₁ hk
  obtain ⟨ψ₂, -, j2, -, -, j5⟩ := g₂.exists_emb hk₂ hk
  obtain rfl : a = ψ₁ := funext fun ζ => by obtain ⟨q, hq, rfl⟩ := MultiDisks.exists_rep hk₁ ζ; rw [ha q hq, i2 q hq]
  obtain rfl : b = ψ₂ := funext fun ζ => by obtain ⟨q, hq, rfl⟩ := MultiDisks.exists_rep hk₂ ζ; rw [hb q hq, j2 q hq]
  have h0 : (gluePar x).at' (e₁ y) = 0 := h.low.at_eq_zero (h.low.isPart hC₁ hB) hx u₁ hi.1 (disjoint_right.1 h.disj ⟨y', rfl⟩)
  have hz : e₁ y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) := (g₁.mem_dom_iff y).2 hd
  have hz' : e₂ y' ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) := (g₂.mem_dom_iff y').2 hd'
  rw [ha y hd, hb y' hd']
  ext ⟨w₁, w₂⟩
  obtain ⟨w₁, rfl⟩ := (MultiDisks.D_bijective hk₁ hd).2 w₁
  obtain ⟨w₂, rfl⟩ := (MultiDisks.D_bijective hk₂ hd').2 w₂
  have key : (w₁, w₂) ∈ crossRays (𝔅₁.chart y) (𝔅₂.chart y') y y' ((ZSp.par x.2.2).1 ⟨(e₁ y, e₂ y'), hi⟩).2.2.2 ↔ (tm (NodedSurface.sigma Y₁) (NodedSurface.sigma Y) e₁ y w₁, tm (NodedSurface.sigma Y₂) (NodedSurface.sigma Y) e₂ y' w₂) ∈ angleOf δ 𝔅 hB x.2.2 (e₁ y) (e₂ y') := by
    rw [mem_angleOf]
    constructor
    · rintro ⟨r, hr, h3⟩
      refine ⟨hi, r, hr, ?_⟩
      rw [← h.resL.dφ_chart hD₁ hC₁ (Or.inl hy), ← h.resU.dφ_chart hD₂ hC₂ (Or.inl hy')]
      exact h3
    · rintro ⟨_, r, hr, h3⟩
      rw [← h.resL.dφ_chart hD₁ hC₁ (Or.inl hy), ← h.resU.dφ_chart hD₂ hC₂ (Or.inl hy')] at h3
      exact ⟨r, hr, h3⟩
  have key2 : (MultiDisks.D 𝔅₁.𝒟 m₁ hk₁ y w₁, MultiDisks.D 𝔅₂.𝒟 m₂ hk₂ y' w₂) ∈ Prod.map (MultiDisks.D 𝔅₁.𝒟 m₁ hk₁ y) (MultiDisks.D 𝔅₂.𝒟 m₂ hk₂ y') '' crossRays (𝔅₁.chart y) (𝔅₂.chart y') y y' ((ZSp.par x.2.2).1 ⟨(e₁ y, e₂ y'), hi⟩).2.2.2 ↔
      (w₁, w₂) ∈ crossRays (𝔅₁.chart y) (𝔅₂.chart y') y y' ((ZSp.par x.2.2).1 ⟨(e₁ y, e₂ y'), hi⟩).2.2.2 := by
    refine ⟨fun ⟨⟨v₁, v₂⟩, h3, h4⟩ => ?_, fun h3 => ⟨_, h3, rfl⟩⟩
    obtain ⟨h5, h6⟩ := Prod.mk.inj h4
    obtain rfl := (MultiDisks.D_bijective hk₁ hd).1 h5
    obtain rfl := (MultiDisks.D_bijective hk₂ hd').1 h6
    exact h3
  refine Iff.trans ?_ (key.symm.trans key2.symm)
  refine (iff_of_eq (congrArg (· ∈ (glueBuilding β 𝔅 L hk x).angle (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk (e₁ y)) (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk (e₂ y'))) (congrArg₂ Prod.mk (i5 y hd w₁) (j5 y' hd' w₂)))).trans ?_
  constructor
  · rintro ⟨p, p', h6, h7, h8, h9, ⟨v₁, v₂⟩, h10, h11⟩
    obtain ⟨hp, hp'⟩ := mem_core_of_nodes (𝒟 := 𝔅.𝒟) h6.1 h7
    obtain rfl := MultiDisks.eq_of_proj_eq hk hp hz h8
    obtain rfl := MultiDisks.eq_of_proj_eq hk hp' hz' h9
    obtain ⟨h12, h13⟩ := Prod.mk.inj h11
    obtain rfl := (MultiDisks.D_bijective hk hz).1 h12
    obtain rfl := (MultiDisks.D_bijective hk hz').1 h13
    exact h10
  · intro h3
    exact ⟨e₁ y, e₂ y', hi, h0, rfl, rfl, _, h3, rfl⟩

/-- **The glued data of `B` and of its two parts**: the map of `B` has values in `ℝ × Q` if this is so for the two parts, and the glued building consists of the two glued buildings, with the angles given by the parameters `ϑ` of `B`. -/
theorem member [T2Space Q] (hC₁ : C₁.IsBuilding 3 (δ.δ 0).δ) (hC₂ : C₂.IsBuilding 3 (δ.δ 0).δ) (hβ : IsCutoff β) (hD₁ : DiscRestr 𝔅₁ 𝔅 e₁) (hD₂ : DiscRestr 𝔅₂ 𝔅 e₂) (hL₁ : LoopRestr L₁ L e₁) (hL₂ : LoopRestr L₂ L e₂)
    (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) (hk₁ : ∀ c, (𝔅₁.𝒟 c).AgreesOn (k₁ c)) (hk₂ : ∀ c, (𝔅₂.𝒟 c).AgreesOn (k₂ c)) {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB)
    {x₁ : (GSp δ hC₁ N) 0} {x₂ : (GSp δ hC₂ N) 0} (E₁ : h.low.resG hC₁ hB h.topL h.resL x = x₁) (E₂ : h.upp.resG hC₂ hB h.topU h.resU x = x₂)
    (hho₁ : ∀ (y : (NodedSurface.sigma Y₁).S) (v : E2), tm (NodedSurface.sigma Y₁) (NodedSurface.sigma Y) e₁ y ((k₁ y.1).J y.2 v) = (k (e₁ y).1).J (e₁ y).2 (tm (NodedSurface.sigma Y₁) (NodedSurface.sigma Y) e₁ y v))
    (hho₂ : ∀ (y : (NodedSurface.sigma Y₂).S) (v : E2), tm (NodedSurface.sigma Y₂) (NodedSurface.sigma Y) e₂ y ((k₂ y.1).J y.2 v) = (k (e₂ y).1).J (e₂ y).2 (tm (NodedSurface.sigma Y₂) (NodedSurface.sigma Y) e₂ y v))
    (u₁ : Agree.Uncut C₁ 0 x.1) (u₂ : Agree.Uncut C₂ (C₁.top + 1) x.1)
    (val₁ : ∀ ζ ∉ (glueBuilding β 𝔅₁ L₁ hk₁ x₁).punct, (glueMap β 𝔅₁ L₁ hk₁ x₁ ζ).2 ∈ range L₁.emb) (val₂ : ∀ ζ ∉ (glueBuilding β 𝔅₂ L₂ hk₂ x₂).punct, (glueMap β 𝔅₂ L₂ hk₂ x₂ ζ).2 ∈ range L₂.emb) :
    (∀ q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), q ∉ B.punct → (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk q)).2 ∈ range L.emb) ∧
    ∀ (hb : (glueBuilding β 𝔅 L hk x).IsBuilding 3 (δ.δ 0).δ) (hb₁ : (glueBuilding β 𝔅₁ L₁ hk₁ x₁).IsBuilding 3 (δ.δ 0).δ) (hb₂ : (glueBuilding β 𝔅₂ L₂ hk₂ x₂).IsBuilding 3 (δ.δ 0).δ),
    ∃ a b, Nonempty (Building.HalvesUpTo (α := ⟨_, _, hb₁⟩) (β := ⟨_, _, hb₂⟩) (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) a b) ∧
      (∀ y ∈ MultiDisks.dom 𝔅₁.𝒟 (gluePar x₁), a (MultiDisks.proj 𝔅₁.𝒟 _ hk₁ y) = MultiDisks.proj 𝔅.𝒟 (gluePar x) hk (e₁ y)) ∧
      (∀ y ∈ MultiDisks.dom 𝔅₂.𝒟 (gluePar x₂), b (MultiDisks.proj 𝔅₂.𝒟 _ hk₂ y) = MultiDisks.proj 𝔅.𝒟 (gluePar x) hk (e₂ y)) ∧
      ∀ y y' (_ : y ∈ C₁.punct) (_ : y' ∈ C₂.punct) (hi : B.IsIface (e₁ y) (e₂ y')) (_ : y ∈ MultiDisks.dom 𝔅₁.𝒟 (gluePar x₁)) (_ : y' ∈ MultiDisks.dom 𝔅₂.𝒟 (gluePar x₂)),
        (glueBuilding β 𝔅 L hk x).IsIface (a (MultiDisks.proj 𝔅₁.𝒟 _ hk₁ y)) (b (MultiDisks.proj 𝔅₂.𝒟 _ hk₂ y')) ∧
        Prod.map (tm _ _ a (MultiDisks.proj 𝔅₁.𝒟 _ hk₁ y)) (tm _ _ b (MultiDisks.proj 𝔅₂.𝒟 _ hk₂ y')) ⁻¹' (glueBuilding β 𝔅 L hk x).angle (a (MultiDisks.proj 𝔅₁.𝒟 _ hk₁ y)) (b (MultiDisks.proj 𝔅₂.𝒟 _ hk₂ y')) =
          Prod.map (MultiDisks.D 𝔅₁.𝒟 (gluePar x₁) hk₁ y) (MultiDisks.D 𝔅₂.𝒟 (gluePar x₂) hk₂ y') '' crossRays (𝔅₁.chart y) (𝔅₂.chart y') y y' ((ZSp.par x.2.2).1 ⟨(e₁ y, e₂ y'), hi⟩).2.2.2 := by
  subst E₁ E₂
  have g₁ := h.low.glueEmb (hC := hC₁) h.topL h.resL (h.low.isPart hC₁ hB) hD₁ hho₁ hx u₁
  have g₂ := h.upp.glueEmb (hC := hC₂) h.topU h.resU (h.upp.isPart hC₂ hB) hD₂ hho₂ hx u₂
  have hx₁ := h.low.resG_mem_glueDom (hC := hC₁) h.topL h.resL hx
  have hx₂ := h.upp.resG_mem_glueDom (hC := hC₂) h.topU h.resU hx
  have hval : ∀ q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), q ∉ B.punct → (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk q)).2 ∈ range L.emb := fun q hq hqp => by
    rcases h.cover q with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · have hy := (g₁.mem_dom_iff y).1 hq
      have hyp : y ∉ C₁.punct := fun h1 => hqp ((h.resL.punct y).2 h1)
      rw [← h.low.glueMap_resG (hC := hC₁) h.topL h.resL hβ hD₁ hL₁ hk₁ hk g₁ u₁ hy hyp, ← hL₁.emb]
      exact val₁ _ fun h1 => hyp ((glueBuilding_mem_punct hx₁ hy).1 h1)
    · have hy := (g₂.mem_dom_iff y).1 hq
      have hyp : y ∉ C₂.punct := fun h1 => hqp ((h.resU.punct y).2 h1)
      rw [← h.upp.glueMap_resG (hC := hC₂) h.topU h.resU hβ hD₂ hL₂ hk₂ hk g₂ u₂ hy hyp, ← hL₂.emb]
      exact val₂ _ fun h1 => hyp ((glueBuilding_mem_punct hx₂ hy).1 h1)
  refine ⟨hval, fun hb hb₁ hb₂ => ?_⟩
  obtain ⟨a, b, h1, h2, h3⟩ := h.exists_halvesUpTo hβ hD₁ hD₂ hL₁ hL₂ hk hk₁ hk₂ hx g₁ g₂ u₁ u₂ hb hb₁ hb₂ fun ζ hζ => by
    obtain ⟨q, hq, rfl⟩ := MultiDisks.exists_rep hk ζ
    exact hval q hq fun h1 => hζ ((glueBuilding_mem_punct hx hq).2 h1)
  refine ⟨a, b, h1, h2, h3, fun y y' hy hy' hi hd hd' => ⟨?_, h.angle_eq_crossRays hC₁ hC₂ hD₁ hD₂ hk hx hk₁ hk₂ g₁ g₂ u₁ h2 h3 hy hy' hi hd hd'⟩⟩
  have h0 : (gluePar x).at' (e₁ y) = 0 := h.low.at_eq_zero (h.low.isPart hC₁ hB) hx u₁ hi.1 (disjoint_right.1 h.disj ⟨y', rfl⟩)
  rw [h2 y hd, h3 y' hd']
  exact (isShape_withAngles 𝔅 x.2.2).glue_isIface hk (admissible_withAngles hx) |>.2 ⟨_, _, hi, h0, rfl, rfl⟩

end Halved

end SFT
