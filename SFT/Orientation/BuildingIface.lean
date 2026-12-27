import SFT.Orientation.FloorEnds
import SFT.Building.IndexAddFloor

/-!
# The interface between two floors of a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §6.3, Definitions 3.1 and 3.2, §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.7 and §1.8.

* `IfaceAt α i`: the interface pairs between the floors `i` and `i + 1` of a building `α`; `exists_ifacePairs`: there are trivializations at all punctures of `α` for which these pairs are matched in the sense of `IfacePairs`.
* `ifaceSplit`: the constants at all punctures of a floor, `(b_x, λ_x) ∈ ℝ²` for each `x`, split into those at the interface and the others.
* **`exists_ends_building`**: for two consecutive floors of a building of all classes, with all asymptotic constants, those at the interface the same for both floors, the matched linearized operator has the ends of the cylinders over the periodic orbits. At a negative puncture the coordinate runs against the orbit, so the shift `λ` in the direction of the orbit has the opposite sign.
* `exists_iface_ellipsoid`: buildings of height two with an interface pair exist.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient SumV sumCS SmLoop sumSmLoop kerLoops)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

/-! ## 1. The constants -/

section Constants

variable {Γ 𝒩 : Type*} (x : 𝒩 → Γ) (E : Type*) [AddCommGroup E] [Module ℝ E]

open Classical in
/-- **The constants at the interface and the other constants**: `x` are the punctures at the interface, `s` is a change of the parameters there. -/
def ifaceSplit (hx : Injective x) (s : E ≃ₗ[ℝ] E) : (({y : Γ // y ∉ range x} → E) × (𝒩 → E)) ≃ₗ[ℝ] (Γ → E) where
  toFun c y := if h : y ∈ range x then s (c.2 h.choose) else c.1 ⟨y, h⟩
  map_add' c c' := funext fun y => by
    by_cases h : y ∈ range x
    · simp only [Pi.add_apply, dif_pos h, Prod.snd_add, map_add]
    · simp only [Pi.add_apply, dif_neg h, Prod.fst_add]
  map_smul' a c := funext fun y => by
    by_cases h : y ∈ range x
    · simp only [Pi.smul_apply, dif_pos h, Prod.smul_snd, map_smul, RingHom.id_apply]
    · simp only [Pi.smul_apply, dif_neg h, Prod.smul_fst, RingHom.id_apply]
  invFun d := (fun y => d y.1, fun p => s.symm (d (x p)))
  left_inv c := Prod.ext (funext fun y => dif_neg y.2) (funext fun p => by
    have h : x p ∈ range x := ⟨p, rfl⟩
    change s.symm (if h : x p ∈ range x then s (c.2 h.choose) else c.1 ⟨x p, h⟩) = c.2 p
    rw [dif_pos h, s.symm_apply_apply, hx h.choose_spec])
  right_inv d := funext fun y => by
    by_cases h : y ∈ range x
    · change (if h : y ∈ range x then s (s.symm (d (x h.choose))) else d y) = d y
      rw [dif_pos h, s.apply_symm_apply, h.choose_spec]
    · change (if h : y ∈ range x then s (s.symm (d (x h.choose))) else d y) = d y
      rw [dif_neg h]

theorem ifaceSplit_iface (hx : Injective x) (s : E ≃ₗ[ℝ] E) (c) (p : 𝒩) : ifaceSplit x E hx s c (x p) = s (c.2 p) := by
  classical
  have h : x p ∈ range x := ⟨p, rfl⟩
  change (if h : x p ∈ range x then s (c.2 h.choose) else c.1 ⟨x p, h⟩) = _
  rw [dif_pos h, hx h.choose_spec]

theorem ifaceSplit_other (hx : Injective x) (s : E ≃ₗ[ℝ] E) (c) (y : {y : Γ // y ∉ range x}) : ifaceSplit x E hx s c y.1 = c.1 y := dif_neg y.2

/-- `(b, λ) ↦ (b, -λ)`. -/
def revShift : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := (LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.neg ℝ)

theorem revShift_apply (z : ℝ × ℝ) : revShift z = (z.1, -z.2) := rfl

end Constants

/-! ## 2. The interface pairs -/

section Iface

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {ℋ : StableHamiltonian E Q n} {J : ℋ.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {d : WeightSequence J} {α : Building ℋ 3 (d.δ 0).δ}

/-- **The interface pairs `(z, z')` between the floors `i` and `i + 1`.** -/
def IfaceAt (α : Building ℋ 3 (d.δ 0).δ) (i : ℕ) : Type := {z : α.dom.S × α.dom.S // α.data.IsIface z.1 z.2 ∧ α.data.floor z.1 = i}

instance (i : ℕ) : Finite (IfaceAt α i) := by
  have := (finite_low (α := α)).to_subtype
  refine Finite.of_injective (fun p : IfaceAt α i => (⟨p.1.1, p.1.2, p.2.1⟩ : ↥(low α))) fun p q h => ?_
  have h3 : p.1.1 = q.1.1 := congrArg Subtype.val h
  exact Subtype.ext (Prod.ext h3 (iface_unique p.2.1 (h3 ▸ q.2.1)))

variable (hl : ∀ m, α.IsLevel d m)

include hl in
/-- **The interface pairs between two consecutive floors are matched**, for trivializations at all punctures of the building which depend only on the orbit. -/
theorem exists_ifacePairs : ∃ 𝒪 : OrbitData (α.ends d) J α.data.a α.data.u, ∀ i j : Fin (α.data.top + 1), j.1 = i.1 + 1 →
    ∃ I : IfacePairs ((floors α).orbits 𝒪 i) ((floors α).orbits 𝒪 j) (IfaceAt α i), ∀ p, (floors α).val i (I.x₁ p).1 = p.1.1 ∧ (floors α).val j (I.x₂ p).1 = p.1.2 := by
  obtain ⟨𝒪, h⟩ := OrbitData.exists_matched (hasOrbitEnds hl)
  refine ⟨𝒪, fun i j hij => ?_⟩
  have h1 : ∀ p : IfaceAt α i, p.1.1 ∈ (floors α).U i := fun p => mem_floors.2 p.2.2
  have h2 : ∀ p : IfaceAt α i, p.1.2 ∈ (floors α).U j := fun p => mem_floors.2 (by rw [p.2.1.2, p.2.2, hij])
  have m1 : ∀ p : IfaceAt α i, p.1.1 ∈ (α.ends d).Γ := fun p => Or.inl (Or.inr ⟨_, p.2.1⟩)
  have m2 : ∀ p : IfaceAt α i, p.1.2 ∈ (α.ends d).Γ := fun p => Or.inr (Or.inr ⟨_, p.2.1⟩)
  choose y₁ e₁ using fun p => NodedSurface.exists_pval (hU := (floors α).closed i) (h1 p)
  choose y₂ e₂ using fun p => NodedSurface.exists_pval (hU := (floors α).closed j) (h2 p)
  have g₁ : ∀ p, y₁ p ∈ ((floors α).sys i).Γ := fun p => (congrArg (· ∈ (α.ends d).Γ) (e₁ p)).mpr (m1 p)
  have g₂ : ∀ p, y₂ p ∈ ((floors α).sys j).Γ := fun p => (congrArg (· ∈ (α.ends d).Γ) (e₂ p)).mpr (m2 p)
  have f₁ : ∀ p, (⟨(floors α).val i (y₁ p), g₁ p⟩ : (α.ends d).Γ) = ⟨p.1.1, m1 p⟩ := fun p => Subtype.ext (e₁ p)
  have f₂ : ∀ p, (⟨(floors α).val j (y₂ p), g₂ p⟩ : (α.ends d).Γ) = ⟨p.1.2, m2 p⟩ := fun p => Subtype.ext (e₂ p)
  have hP : ∀ p, 𝒪.P ⟨p.1.1, m1 p⟩ = 𝒪.P ⟨p.1.2, m2 p⟩ := fun p => by
    obtain ⟨P, hP⟩ := α.isBuilding.exists_orbit (m1 p)
    exact (orbit_eq 𝒪 _ hP).trans (orbit_eq 𝒪 _ ((α.isBuilding.orbit_iface _ _ p.2.1).symm.trans hP)).symm
  refine ⟨⟨fun p => ⟨y₁ p, g₁ p⟩, fun p => ⟨y₂ p, g₂ p⟩, fun p q hpq => ?_, fun p q hpq => ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun p m => ?_⟩, fun p => ⟨e₁ p, e₂ p⟩⟩
  · have h3 : p.1.1 = q.1.1 := by rw [← e₁ p, ← e₁ q]; exact congrArg (fun y => (floors α).val i y.1) hpq
    exact Subtype.ext (Prod.ext h3 (iface_unique p.2.1 (h3 ▸ q.2.1)))
  · have h3 : p.1.2 = q.1.2 := by rw [← e₂ p, ← e₂ q]; exact congrArg (fun y => (floors α).val j y.1) hpq
    exact Subtype.ext (Prod.ext (iface_unique' p.2.1 (h3 ▸ q.2.1)) h3)
  · exact (congrArg 𝒪.ε (f₁ p)).trans (eps_pos 𝒪 _ (Or.inr ⟨_, p.2.1⟩))
  · exact (congrArg 𝒪.ε (f₂ p)).trans (eps_neg 𝒪 _ (Or.inr ⟨_, p.2.1⟩))
  · exact (congrArg 𝒪.P (f₁ p)).trans ((hP p).trans (congrArg 𝒪.P (f₂ p)).symm)
  · exact (congrArg 𝒪.ψ (f₁ p)).trans ((h _ _ (hP p)).trans (congrArg 𝒪.ψ (f₂ p)).symm)
  · change (d.δ m).δ (α.data.orbit ((floors α).val i (y₁ p))) = (d.δ m).δ (α.data.orbit ((floors α).val j (y₂ p)))
    rw [show (floors α).val i (y₁ p) = p.1.1 from e₁ p, show (floors α).val j (y₂ p) = p.1.2 from e₂ p, α.isBuilding.orbit_iface _ _ p.2.1]

/-- **The linearized operator on a floor of a building**, with the asymptotic constants at all punctures of the floor, those at the punctures `x p` of the interface in the last variable. -/
def buildingFloorOp (𝒪 : OrbitData (α.ends d) J α.data.a α.data.u) (i : Fin (α.data.top + 1)) [Fintype ((floors α).sys i).Γ] (D : PunctChoice ((floors α).sys i) J (fun y => α.data.a ((floors α).val i y)) (fun y => α.data.u ((floors α).val i y)))
    {𝒩 : Type} [Fintype 𝒩] {x : 𝒩 → ((floors α).sys i).Γ} (hx : Injective x) (s : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) [Fintype {y // y ∉ range x}] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :=
  mapFloorOp 𝒜 ((floors α).orbits 𝒪 i) (isSmoothCylMap_floor hl i) ((D.fields 𝒜 (isSmoothCylMap_floor hl i)).compLin (ifaceSplit x (ℝ × ℝ) hx s).toLinearMap) hℓ m

/-- **Two consecutive floors of a building.** The operators of the floors `i` and `j = i + 1` have all asymptotic constants; at the interface the constants are the same, `(b_p, λ_p)` at the positive and `(b_p, -λ_p)` at the negative puncture of the pair `p`. The matched operator has the ends `SurfaceEnds`, with the
cylinders over the periodic orbits as models; so `floors_transport` applies to it. -/
theorem exists_ends_building (𝒪 : OrbitData (α.ends d) J α.data.a α.data.u) (i j : Fin (α.data.top + 1)) {𝒩 : Type} [Fintype 𝒩] (I : IfacePairs ((floors α).orbits 𝒪 i) ((floors α).orbits 𝒪 j) 𝒩)
    [Fintype ((floors α).sys i).Γ] [Fintype ((floors α).sys j).Γ] [Fintype {y // y ∉ range I.x₁}] [Fintype {y // y ∉ range I.x₂}] [∀ p, FiniteDimensional ℝ (kerLoops (sumCS (stdCS (n - 1))) (I.loop p).1)]
    (D₁ : PunctChoice ((floors α).sys i) J (fun y => α.data.a ((floors α).val i y)) (fun y => α.data.u ((floors α).val i y))) (D₂ : PunctChoice ((floors α).sys j) J (fun y => α.data.a ((floors α).val j y)) (fun y => α.data.u ((floors α).val j y))) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∃ e e' r, SurfaceEnds (matchL (buildingFloorOp 𝒜 hl 𝒪 i D₁ I.inj₁ (LinearEquiv.refl ℝ _) hℓ m).1 (buildingFloorOp 𝒜 hl 𝒪 j D₂ I.inj₂ revShift hℓ m).1)
      (fun p : 𝒩 => modL (J := sumCS (stdCS (n - 1))) (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (ℓ + m) (((floors α).sys i).w_pos m (I.x₁ p).1).le (I.loop p).2.1 (I.loop p).2.2) (fun p => psiR (finrank ℝ (SumV (GWMemoir.StdE (n - 1)))) (ℓ + m + 1) (((floors α).sys i).w_pos m (I.x₁ p).1).le) e e' r :=
  exists_ends_maps 𝒜 I (isSmoothCylMap_floor hl i) (isSmoothCylMap_floor hl j) _ _ hℓ

end Iface

/-! ## 3. An example -/

/-- **Buildings of height two with an interface pair**: on the ellipsoids with irrational quotient of the axes there is a building with floors `0`, `1` and an interface pair between them, of all classes. -/
theorem exists_iface_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (d : WeightSequence (ellCJ hb)) (α : Building (ellSH hb) 3 (d.δ 0).δ), α.data.top = 1 ∧ (∀ m, α.IsLevel d m) ∧ Nonempty (IfaceAt α 0) := by
  obtain ⟨d, α, P, z, z', -, -, -, -, -, -, h1, h2, -, -, -, hl, -⟩ := exists_linearized_height_two hb hirr
  refine ⟨d, α, h1, hl, ⟨⟨(z, z'), h2, ?_⟩⟩⟩
  have h3 := α.isBuilding.floor_le z'
  have h4 : α.data.floor z' = α.data.floor z + 1 := h2.2
  change α.data.floor z = 0
  omega

end SFT.Orientation
