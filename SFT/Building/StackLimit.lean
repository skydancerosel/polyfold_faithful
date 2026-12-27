/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Building.StackMember

/-!
# Limits of stacked buildings, in the coordinates of a family

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.4, 10 and 12.1.

* `JoinFam.halves_setAngle`: the building `B` with the angles of the limit `v_∞` consists of `C₁` and `C₂`.
* **`JoinFam.exists_tendsto_stack`**: if the parameters of the two parts converge to the centres, then the stacked buildings converge to a building which is stacked from `C₁` and `C₂`.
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
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I₁ I₂ : Type} [Fintype I] [Fintype I₁] [Fintype I₂] {Y : I → NodalSurface 0} {Y₁ : I₁ → NodalSurface 0} {Y₂ : I₂ → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C₁ : BuildingData H (NodedSurface.sigma Y₁)} {C₂ : BuildingData H (NodedSurface.sigma Y₂)}
  {e₁ : (NodedSurface.sigma Y₁).S → (NodedSurface.sigma Y).S} {e₂ : (NodedSurface.sigma Y₂).S → (NodedSurface.sigma Y).S}
  {h : Halved B C₁ C₂ e₁ e₂} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hC₁ : C₁.IsBuilding 3 (δ.δ 0).δ} {hC₂ : C₂.IsBuilding 3 (δ.δ 0).δ} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- A part of `B`, for changed angles. -/
theorem BuildingData.Agree.setAngle {Z : NodedSurface} {C : BuildingData H Z} {ι : Z.S → (NodedSurface.sigma Y).S} {s : ℕ} (h : BuildingData.Agree ι C B s) {A : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → Set (E2 × E2)}
    (hA : ∀ y y', C.angle y y' = Prod.map (tm Z (NodedSurface.sigma Y) ι y) (tm Z (NodedSurface.sigma Y) ι y') ⁻¹' A (ι y) (ι y')) : BuildingData.Agree ι C (B.setAngle A) s :=
  ⟨h.emb, h.floor, h.nodes, h.node_mem, h.mark, h.pos, h.neg, h.orbit, h.a, h.u, hA⟩

/-- The angles on a part, for a centre of the part which is the restriction of `v`. -/
theorem BuildingData.Agree.angle_center {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y')} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} {s N : ℕ} (hA : BuildingData.Agree e C B s) (hR : C.IsRestr B e)
    (hC : C.IsBuilding 3 (δ.δ 0).δ) {𝔅 : BuildingDisks B} {𝔅' : BuildingDisks C} {L' : BaseLoops C N} (hD : DiscRestr 𝔅' 𝔅 e) {v : (ZSp δ hB N) 0} {v' : (ZSp δ hC N) 0} (hv : hR.resZ hC hB 0 v = v') (h0 : ∀ z z', angleOf δ 𝔅' hC v' z z' = C.angle z z') (y y' : (NodedSurface.sigma Y').S) :
    C.angle y y' = Prod.map (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y) (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y') ⁻¹' angleOf δ 𝔅 hB v (e y) (e y') := by
  subst hv
  rw [← h0]
  by_cases hi : C.IsIface y y'
  · exact hR.angleOf_resZ hC hB hD 0 v ⟨(y, y'), hi⟩ ((hA.isIface_iff y y').2 hi) rfl
  · ext w
    exact ⟨fun ⟨h1, _⟩ => absurd h1 hi, fun ⟨h1, _⟩ => absurd ((hA.isIface_iff y y').1 h1) hi⟩

namespace JoinFam

variable (D : JoinFam h hB hC₁ hC₂ hβ)

/-- The angles of the limit. -/
def angInf (κ : FreePunct C₂ → ℤ) : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → Set (E2 × E2) := angleOf δ D.𝓕.𝔅 hB (D.vInf κ)

theorem isBuilding_angInf (κ : FreePunct C₂ → ℤ) : (B.setAngle (D.angInf κ)).IsBuilding 3 (δ.δ 0).δ := isBuilding_setAngle hB D.𝓕.𝔅 D.L (D.mapOf_vInf κ)

/-- **`B` with the angles of the limit consists of `C₁` and `C₂`.** -/
theorem halves_setAngle (κ : FreePunct C₂ → ℤ) : Building.Halves (α := bld hC₁) (β := bld hC₂) (bld (D.isBuilding_angInf κ)) e₁ e₂ where
  low := h.low.setAngle (h.low.angle_center (L' := D.L₁) h.resL hC₁ D.disc₁ (v := D.vInf κ) (h.low.resZ_ext_add h.upp hC₁ hC₂ hB h.resL h.resU h.disj D.v₁ (shiftZ hC₂ κ D.v₂)) D.T₁.center.2)
  upp := h.upp.setAngle (h.upp.angle_center (L' := D.L₂) h.resU hC₂ D.disc₂ (v := D.vInf κ) (v' := shiftZ hC₂ κ D.v₂) (by rw [vInf, add_comm]; exact h.upp.resZ_ext_add h.low hC₂ hC₁ hB h.resU h.resL h.disj.symm (shiftZ hC₂ κ D.v₂) D.v₁) D.T₂.center.2)
  top := h.top
  cover := h.cover

/-- **The stacked buildings converge.** -/
theorem exists_tendsto_stack {ε : C₁.pos ≃ C₂.neg} (hε : ∀ z, B.IsIface (e₁ z.1) (e₂ (ε z).1)) {ι : Type*} {𝒰 : Ultrafilter ι} {q : ι → (D.𝓕₁.PSp D.N hC₁) 0 × (D.𝓕₂.PSp D.N hC₂) 0} (hq : Tendsto q 𝒰 (𝓝 (D.𝓕₁.pZero D.N hC₁ D.v₁, D.𝓕₂.pZero D.N hC₂ D.v₂)))
    {γ : ι → Building H 3 (δ.δ 0).δ} (hγ : ∀ᶠ i in 𝒰, (∀ m, 0 ≤ (q i).1.1.1 m) ∧ (∀ m, 0 ≤ (q i).2.1.1 m) ∧
      (∀ ζ ∉ (glueBuilding β D.𝓕₁.𝔅 D.L₁ (D.𝓕₁.agrees_parO (hB := hC₁) (q i).1) (q i).1.1).punct, (glueMap β D.𝓕₁.𝔅 D.L₁ (D.𝓕₁.agrees_parO (hB := hC₁) (q i).1) (q i).1.1 ζ).2 ∈ range D.L₁.emb) ∧
      (∀ ζ ∉ (glueBuilding β D.𝓕₂.𝔅 D.L₂ (D.𝓕₂.agrees_parO (hB := hC₂) (q i).2) (q i).2.1).punct, (glueMap β D.𝓕₂.𝔅 D.L₂ (D.𝓕₂.agrees_parO (hB := hC₂) (q i).2) (q i).2.1 ζ).2 ∈ range D.L₂.emb) ∧
      ∃ (hb₁ : (glueBuilding β D.𝓕₁.𝔅 D.L₁ (D.𝓕₁.agrees_parO (hB := hC₁) (q i).1) (q i).1.1).IsBuilding 3 (δ.δ 0).δ) (hb₂ : (glueBuilding β D.𝓕₂.𝔅 D.L₂ (D.𝓕₂.agrees_parO (hB := hC₂) (q i).2) (q i).2.1).IsBuilding 3 (δ.δ 0).δ)
        (M : Building.Matching (D.low (q i).1 hb₁) (⟨_, _, hb₂⟩ : Building H 3 (δ.δ 0).δ)),
        (∀ (z₁ : C₁.pos) (z : (D.low (q i).1 hb₁).data.pos), z.1 = MultiDisks.proj D.𝓕₁.𝔅.𝒟 _ (D.𝓕₁.agrees_parO (hB := hC₁) (q i).1) z₁.1 → (M.e z).1 = MultiDisks.proj D.𝓕₂.𝔅.𝒟 _ (D.𝓕₂.agrees_parO (hB := hC₂) (q i).2) (ε z₁).1) ∧
        Nonempty (Building.Iso (Building.stack le_rfl (δ.δ 0).pos M) (γ i)))
    {𝒞 : ChartData δ → Prop} {CS : CSPred (buildingUniformizers δ 𝒞)} (P : PolyfoldData (buildingUniformizers δ 𝒞) CS) :
    ∃ M₀ : Building.Matching (bld hC₁) (bld hC₂), Tendsto (fun i => buildingClass δ (γ i)) 𝒰 (@nhds _ (orbitTop P.compatible P.cover) (buildingClass δ (Building.stack le_rfl (δ.δ 0).pos M₀))) := by
  obtain ⟨𝒦, h𝒦, h1⟩ := D.exists_stack_iso hε
  have h2 : ∀ᶠ i in (𝒰 : Filter ι), ∃ κ ∈ 𝒦, (∀ m, 0 ≤ (D.join κ (q i)).1.1 m) ∧ ∃ hb : (glueBuilding β D.𝓕.𝔅 D.L (D.𝓕.agrees_parO (D.join κ (q i))) (D.join κ (q i)).1).IsBuilding 3 (δ.δ 0).δ,
      (∀ ζ ∉ (glueBuilding β D.𝓕.𝔅 D.L (D.𝓕.agrees_parO (D.join κ (q i))) (D.join κ (q i)).1).punct, (glueMap β D.𝓕.𝔅 D.L (D.𝓕.agrees_parO (D.join κ (q i))) (D.join κ (q i)).1 ζ).2 ∈ range D.L.emb) ∧
      Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (γ i)) := by
    filter_upwards [hq.eventually h1, hγ] with i a1 ⟨r₁, r₂, val₁, val₂, hb₁, hb₂, M, hM, ⟨Θ⟩⟩
    obtain ⟨κ, hκ, hr, hb, hv, ⟨Θ'⟩⟩ := a1 r₁ r₂ val₁ val₂ hb₁ hb₂ M hM
    exact ⟨κ, hκ, hr, hb, hv, ⟨Θ'.symm.trans Θ⟩⟩
  obtain ⟨κ, -, h3⟩ := (Ultrafilter.eventually_exists_mem_iff h𝒦).1 h2
  have hj : Tendsto (fun i => D.join κ (q i)) 𝒰 (𝓝 (D.𝓕.pZero D.N hB (D.vInf κ))) := (D.join_zero κ ▸ (D.continuous_join κ).tendsto _).comp hq
  -- the limit
  set A := D.angInf κ with hA
  have hB' := D.isBuilding_angInf κ
  have hv : IsCenter (hB := hB') (D.𝓕.setAngle A).𝔅 (D.L.setAngle A) (D.vInf κ) := isCenter_setAngle (D.mapOf_vInf κ) hB'
  obtain ⟨C⟩ : Nonempty (FamConv (hB := hB') (D.𝓕.setAngle A) (D.L.setAngle A) β (D.vInf κ) 𝒰 γ) := by
    refine FamConv.nonempty_of_params hβ (p := fun i => D.join κ (q i)) hj ?_
    filter_upwards [h3] with i ⟨hr, hb, hval, hΘ⟩
    refine ⟨hr, ?_⟩
    have e := glueTuple_setAngle hB hB' D.𝓕.𝔅 D.L β (D.𝓕.agrees_parO (D.join κ (q i))) (D.join κ (q i)).1
    have key : ∀ t : GlueTuple H Y D.N, t = glueTuple hB D.𝓕.𝔅 D.L β (D.𝓕.agrees_parO (D.join κ (q i))) (D.join κ (q i)).1 →
        ∃ hb : t.2.1.IsBuilding 3 (δ.δ 0).δ, (∀ ζ ∉ t.2.1.punct, (t.2.2.1 ζ).2 ∈ range D.L.emb) ∧ Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (γ i)) := by
      rintro _ rfl; exact ⟨hb, hval, hΘ⟩
    exact key _ e
  have hK := D.halves_setAngle κ
  obtain ⟨M₀, m1, m2⟩ := hK.exists_matching
  obtain ⟨Ψ⟩ := hK.nonempty_iso m1 m2 le_rfl (δ.δ 0).pos
  refine ⟨M₀, ?_⟩
  rw [(buildingClass_eq_iff _).2 ⟨Ψ⟩]
  exact C.tendsto_orbitTop hβ hv P

end JoinFam

end SFT
