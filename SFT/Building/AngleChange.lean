/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Building.FamConvParams

/-!
# Families and parameters, when the angles of the building change

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1, 8 and Section 17.

* `BuildingFamily.setAngle`, `BaseLoops.setAngle`: families and coordinates for `B`, read for the building with other angles.
* **`glueTuple_setAngle`**: the glued building does not depend on the angles of `B`.
* **`isBuilding_setAngle`**: the data with the angles of a parameter `v` are a building, if the map of `v` is the one of `B`; `isCenter_setAngle`: `v` is its centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface BuildingDisks BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ}

/-- The data `B` with other angles. -/
def BuildingData.setAngle (B : BuildingData H (NodedSurface.sigma Y)) (A : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → Set (E2 × E2)) : BuildingData H (NodedSurface.sigma Y) := { B with angle := A }

variable (A : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → Set (E2 × E2))

/-- The discs, for the data with other angles. -/
def BuildingDisks.setAngle (𝔅 : BuildingDisks B) : BuildingDisks (B.setAngle A) where
  𝒟 := 𝔅.𝒟
  free := 𝔅.free
  free_hol := 𝔅.free_hol
  free_target := 𝔅.free_target
  free_disjoint := 𝔅.free_disjoint
  free_nodal := 𝔅.free_nodal
  free_mark := 𝔅.free_mark
  node_mark := 𝔅.node_mark

theorem chart_setAngle (𝔅 : BuildingDisks B) (z : (NodedSurface.sigma Y).S) : (𝔅.setAngle A).chart z = 𝔅.chart z := rfl

/-- The family, for the data with other angles. -/
def BuildingFamily.setAngle {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F) : BuildingFamily (B.setAngle A) P F where
  S := 𝓕.S
  T := 𝓕.T
  𝔅 := 𝓕.𝔅.setAngle A
  complex := 𝓕.complex
  discs := 𝓕.discs
  free_agrees := 𝓕.free_agrees
  off := 𝓕.off

/-- The base parametrizations, for the data with other angles. -/
def BaseLoops.setAngle (L : BaseLoops B N) : BaseLoops (B.setAngle A) N := ⟨L.emb, L.smooth, L.embedding, L.immersion, L.γ, L.mem, L.iface⟩

section

variable {A} (hB : B.IsBuilding 3 (δ.δ 0).δ) (hB' : (B.setAngle A).IsBuilding 3 (δ.δ 0).δ)

theorem mapOf_setAngle (𝔅 : BuildingDisks B) (L : BaseLoops B N) (v : (ZSp δ hB N) 0) (y : (NodedSurface.sigma Y).S) :
    mapOf δ (𝔅.setAngle A) (L.setAngle A) hB' v y = mapOf δ 𝔅 L hB v y := rfl

theorem angleOf_setAngle (𝔅 : BuildingDisks B) (v : (ZSp δ hB N) 0) (z z' : (NodedSurface.sigma Y).S) :
    angleOf δ (𝔅.setAngle A) hB' v z z' = angleOf δ 𝔅 hB v z z' := rfl

theorem withAngles_setAngle (𝔅 : BuildingDisks B) (v : (ZSp δ hB N) 0) : withAngles δ (B.setAngle A) (𝔅.setAngle A) hB' v = withAngles δ B 𝔅 hB v := rfl

theorem ifPar_setAngle (z : IfacePair B) (v : (ZSp δ hB N) 0) : ifPar (N := N) hB' z v = ifPar hB z v := rfl

theorem perOf_setAngle (z : (NodedSurface.sigma Y).S) : perOf (B.setAngle A) z = perOf B z := rfl

theorem ifaceIdx_setAngle (z : IfacePair B) : ifaceIdx hB' z = ifaceIdx hB z := rfl

theorem glPar_setAngle (x : (GSp δ hB N) 0) (p : Sym2 (NodedSurface.sigma Y).S) : glPar (hB := hB') x p = glPar (hB := hB) x p := by
  unfold glPar
  rfl

theorem endPart_setAngle (𝔅 : BuildingDisks B) (L : BaseLoops B N) (e : PEnd B) (m : NPar B) (y : (NodedSurface.sigma Y).S) :
    endPart (B := B.setAngle A) (𝔅.setAngle A) (L.setAngle A) e m y = endPart 𝔅 L e m y := by
  rcases e with z | z | z <;> rfl

include hB hB' in
theorem stdMap_setAngle (𝔅 : BuildingDisks B) (L : BaseLoops B N) (m : NPar B) {y : (NodedSurface.sigma Y).S} (hy : y ∈ B.punct) :
    stdMap (B := B.setAngle A) (𝔅.setAngle A) (L.setAngle A) m y = stdMap 𝔅 L m y := by
  obtain ⟨e, rfl⟩ := PEnd.exists_pt hy
  have h1 := 𝔅.mem_disc (Or.inl hy)
  have h2 : e.pt ∈ ((𝔅.setAngle A).chart (PEnd.pt (B := B.setAngle A) e)).symm '' closedBall 0 1 := by rcases e with z | z | z <;> exact h1
  exact (stdMap_of_mem (B := B.setAngle A) (𝔅 := 𝔅.setAngle A) (L := L.setAngle A) hB' m (e := e) h2).trans ((endPart_setAngle 𝔅 L e m _).trans (stdMap_of_mem hB m h1).symm)

theorem shiftedMap_punct (hB : B.IsBuilding 3 (δ.δ 0).δ) (𝔅 : BuildingDisks B) (L : BaseLoops B N) (x : (GSp δ hB N) 0) {y : (NodedSurface.sigma Y).S} (hy : y ∈ B.punct) :
    shiftedMap 𝔅 L x y = (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 y (ZSp.rest x.2.2) + stdMap 𝔅 L (shiftPar hB (gluedShift x.1) (ZSp.par x.2.2)) y := by
  let _ := hB.fintypeFree
  rw [shiftedMap, mapOf_eq, zShift, ZSp.par_mk, ZSp.rest_mk, map_add, (exists_shiftOp 𝔅 L hB).choose_spec 0 _ y, show shiftCorr hB 𝔅 N y = 0 from if_pos hy, ContinuousLinearMap.zero_apply, add_zero]

theorem shiftedMap_setAngle (𝔅 : BuildingDisks B) (L : BaseLoops B N) (x : (GSp δ hB N) 0) (y : (NodedSurface.sigma Y).S) : shiftedMap (hB := hB') (𝔅.setAngle A) (L.setAngle A) x y = shiftedMap 𝔅 L x y := by
  by_cases hy : y ∈ B.punct
  · refine (shiftedMap_punct hB' _ _ x hy).trans (Eq.trans ?_ (shiftedMap_punct hB 𝔅 L x hy).symm)
    exact congrArg₂ (· + ·) rfl (stdMap_setAngle hB hB' 𝔅 L (shiftPar hB (gluedShift x.1) (ZSp.par x.2.2)) hy)
  · exact (shiftedMap_apply _ _ (hB := hB') x hy).trans (Eq.trans rfl (shiftedMap_apply 𝔅 L (hB := hB) x hy).symm)

/-- The gluing constants of a function of the pairs. -/
def parOf (g : Sym2 (NodedSurface.sigma Y).S → ℂ) : MultiPar Y := fun c =>
  ⟨fun p => if ‖g (Sym2.map (Sigma.mk c) p.1)‖ < 1 then gluingConst (g (Sym2.map (Sigma.mk c) p.1)) else 0, fun p => by
    beta_reduce
    split_ifs with h
    · exact norm_gluingConst_lt h
    · rw [norm_zero]; exact one_pos⟩

theorem gluePar_eq_parOf (hB : B.IsBuilding 3 (δ.δ 0).δ) (x : (GSp δ hB N) 0) : gluePar x = parOf (glPar x) := rfl

theorem gluePar_setAngle (x : (GSp δ hB N) 0) : gluePar (hB := hB') x = gluePar (hB := hB) x :=
  (gluePar_eq_parOf hB' x).trans ((congrArg parOf (funext fun p => glPar_setAngle hB hB' x p)).trans (gluePar_eq_parOf hB x).symm)

variable (H N Y) in
/-- Building data with a map into `ℝ × ℝᴺ`, and a projection from `⨆ Y` with its differentials. -/
abbrev GlueTuple : Type 1 := Σ X : NodedSurface, BuildingData H X × (X.S → Tgt N) × ((NodedSurface.sigma Y).S → X.S) × ((NodedSurface.sigma Y).S → E2 →L[ℝ] E2)

/-- The glued building with the glued map and the projection. -/
def glueTuple (hB : B.IsBuilding 3 (δ.δ 0).δ) (𝔅 : BuildingDisks B) (L : BaseLoops B N) (β : ℝ → ℝ) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) (x : (GSp δ hB N) 0) : GlueTuple H Y N :=
  ⟨_, glueBuilding β 𝔅 L hk x, glueMap β 𝔅 L hk x, MultiDisks.proj 𝔅.𝒟 (gluePar x) hk, MultiDisks.D 𝔅.𝒟 (gluePar x) hk⟩

open Classical in
/-- The glued data and the glued map, as a function of the gluing constants and of the map on `⨆ Y`. -/
def glueWith (β : ℝ → ℝ) (𝒟 : ∀ c, SmallDiskStructure (Y c)) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c)) (D : BuildingData H (NodedSurface.sigma Y)) (emb : Q → RN N) (r : Fin D.top → ℝ)
    (a : MultiPar Y) (s : (NodedSurface.sigma Y).S → Tgt N) : GlueTuple H Y N :=
  let f : (MultiDisks.glued 𝒟 a hk).S → Tgt N := fun ζ => vecGlue (𝒟 ζ.1) (a ζ.1) β (fun p => s ⟨ζ.1, p⟩) ζ.2
  ⟨MultiDisks.glued 𝒟 a hk, D.glue 𝒟 a r hk (fun ζ => (f ζ).1) (fun ζ => if h : ∃ q, emb q = (f ζ).2 then h.choose else D.u (BuildingData.rep hk ζ)), f, MultiDisks.proj 𝒟 a hk, MultiDisks.D 𝒟 a hk⟩

theorem glueTuple_eq_glueWith (hB : B.IsBuilding 3 (δ.δ 0).δ) (𝔅 : BuildingDisks B) (L : BaseLoops B N) (β : ℝ → ℝ) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) (x : (GSp δ hB N) 0) :
    glueTuple hB 𝔅 L β hk x = glueWith β 𝔅.𝒟 hk (withAngles δ B 𝔅 hB x.2.2) L.emb x.1 (gluePar x) (shiftedMap 𝔅 L x) := rfl

/-- **The glued building does not depend on the angles of `B`**: its angles are those of the parameter. -/
theorem glueTuple_setAngle (𝔅 : BuildingDisks B) (L : BaseLoops B N) (β : ℝ → ℝ) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) (x : (GSp δ hB N) 0) :
    glueTuple hB' (𝔅.setAngle A) (L.setAngle A) β hk x = glueTuple hB 𝔅 L β hk x := by
  refine (glueTuple_eq_glueWith hB' (𝔅.setAngle A) (L.setAngle A) β hk x).trans (Eq.trans ?_ (glueTuple_eq_glueWith hB 𝔅 L β hk x).symm)
  exact congrArg₂ (glueWith β 𝔅.𝒟 hk (withAngles δ B 𝔅 hB x.2.2) L.emb x.1) (gluePar_setAngle hB hB' x) (funext fun y => shiftedMap_setAngle hB hB' 𝔅 L x y)

end

/-! ## 2. The angles of a parameter -/

section Param

local notation "S¹" => AddCircle (1 : ℝ)

variable [CompactSpace Q] [T2Space Q]

/-- **The data with the angles of a parameter `v` are a building**, if the map of `v` is the one of `B`. -/
theorem isBuilding_setAngle (hB : B.IsBuilding 3 (δ.δ 0).δ) (𝔅 : BuildingDisks B) (L : BaseLoops B N) {v : (ZSp δ hB N) 0} (hv : ∀ y ∉ B.punct, mapOf δ 𝔅 L hB v y = (B.a y, L.emb (B.u y))) :
    (B.setAngle (angleOf δ 𝔅 hB v)).IsBuilding 3 (δ.δ 0).δ := by
  refine { hB with angle_iface := fun z z' h => isAngle_angleOf 𝔅 v ⟨(z, z'), h⟩, angle_empty := fun _ _ hz => eq_empty_of_forall_notMem fun _ hw => hz ((mem_angleOf _).1 hw).1, angle_match := fun z z' w hw => ?_ }
  obtain ⟨h, R, hR, h1⟩ := (mem_angleOf _).1 hw
  set ϑ := ((ZSp.par v).1 ⟨(z, z'), h⟩).2.2.2 with hϑ
  let a : PEnd B := .inl ⟨(z, z'), h⟩
  let b : PEnd B := .inr (.inl ⟨(z, z'), h⟩)
  obtain ⟨P, hP⟩ := hB.exists_orbit (z := z) a.pt_mem
  have hP' : B.orbit z' = some P := (hB.orbit_iface _ _ h).symm.trans hP
  have hu : ∀ y ∉ B.punct, L.emb (B.u y) = (mapOf δ 𝔅 L hB v y).2 := fun y hy => by rw [hv y hy]
  obtain ⟨γ, -, g1, e1⟩ := (isMapWith_self (𝔅 := 𝔅) (L := L) v).endRep_u (hB := hB) hu a hP
  obtain ⟨γ', -, g2, e2⟩ := (isMapWith_self (𝔅 := 𝔅) (L := L) v).endRep_u (hB := hB) hu b hP'
  obtain rfl : γ = γ' := Subtype.ext (g1.symm.trans ((L.iface _ _ h).trans g2))
  have hφ := chart_hol (𝔅 := 𝔅) z
  have hφ' := chart_hol (𝔅 := 𝔅) z'
  have h0 : w.1 ≠ 0 := fun h0 => by
    rw [h0, map_zero, zero_mul] at h1
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hR.ne') (Complex.exp_ne_zero _) h1.symm
  obtain ⟨ρ, hρ, θ₀, h2⟩ := hφ.exists_dir h0
  have hr' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have h3 : (NodedSurface.sigma Y).dφ (𝔅.chart z') z' w.2 = (R / ρ : ℝ) * Complex.exp (-2 * Real.pi * ((ϑ - θ₀ : ℝ) : ℂ) * Complex.I) := by
    refine mul_left_cancel₀ (mul_ne_zero hr' (Complex.exp_ne_zero (-2 * Real.pi * θ₀ * Complex.I))) ?_
    rw [← h2, h1, h2, show Complex.exp (-2 * Real.pi * ϑ * Complex.I) = Complex.exp (-2 * Real.pi * θ₀ * Complex.I) * Complex.exp (-2 * Real.pi * ((ϑ - θ₀ : ℝ) : ℂ) * Complex.I) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
    push_cast; field_simp
  refine ⟨_, (e1.isDirLimit_iff (Or.inl rfl) le_rfl ((δ.δ 0).lt _) hφ hρ h2).2 rfl, (e2.isDirLimit_iff (Or.inr rfl) le_rfl ((δ.δ 0).lt _) hφ' (div_pos hR hρ) h3).2 ?_⟩
  have hk : covOf B z = P.1.k := by rw [covOf, hP]; rfl
  change γ.1 (((1 * P.1.k * θ₀ : ℝ) : S¹) + (((ZSp.par v).1 ⟨(z, z'), h⟩).2.2.1 : ℝ)) = γ.1 (((-1 * P.1.k * (ϑ - θ₀) : ℝ) : S¹) + ((((ZSp.par v).1 ⟨(z, z'), h⟩).2.2.1 + covOf B z * ϑ : ℝ) : S¹))
  rw [← AddCircle.coe_add, ← AddCircle.coe_add, hk]
  congr 2; ring

/-- `v` is then the centre for these data. -/
theorem isCenter_setAngle {hB : B.IsBuilding 3 (δ.δ 0).δ} {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v : (ZSp δ hB N) 0} (hv : ∀ y ∉ B.punct, mapOf δ 𝔅 L hB v y = (B.a y, L.emb (B.u y)))
    (hB' : (B.setAngle (angleOf δ 𝔅 hB v)).IsBuilding 3 (δ.δ 0).δ) : IsCenter (hB := hB') (𝔅.setAngle _) (L.setAngle _) v :=
  ⟨fun x hx => hv x hx, fun _ _ => rfl⟩

end Param

end SFT
