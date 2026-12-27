import SFT.Orientation.VariationsSum
import SFT.Orientation.VariationsOr
import SFT.Orientation.CentreNear
import SFT.Building.SphereSurface
import GWMemoir.General.DeformationFlow

/-!
# Examples for the transition of the variations and for the sum over two floors

Sources: H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 2.1 (Definition 2.6, Proposition 2.7); J. Fish, H. Hofer, *Lectures on Polyfold Theory and Symplectic Field Theory*, arXiv 1808.07147, Section 18.4.

* `exists_sphere_four`: the sphere with four marked points is stable, and its space `H¹` is not zero.
* **`cls_transition_aut`**: all hypotheses of `cls_transition` hold for a good deformation `j(v)` of a marked surface, the linear map `ν = ρ(g)` of an automorphism `g`, and the isomorphisms `g_w = g`.
* **`exists_nonzero_transition`**: an instance in which both sides of the equation are not zero.
* `floorSum`, **`conjOr_floorSum`**: all hypotheses of `conjOr_floors` hold for two floors with any variations and constants and any interface, with the scaling of the constants to the parameters of the necks; `exists_nonzero_floors`: an instance with variations which are not zero on both floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT.Orientation

/-! ## 1. The sphere with four marked points -/

/-- **The sphere with four marked points is stable and has variations which are not zero.** -/
theorem exists_sphere_four : ∃ α : MarkedSurface Unit, α.X = sph ∧ α.marks.ncard = 4 ∧ α.Admissible ∧ α.IsStable ∧ Nontrivial α.H1 := by
  have hS : Infinite S2 := Infinite.of_injective zetaS.symm fun z w h => by
    have h1 := congrArg zetaS h
    rwa [zetaS.right_inv (by trivial), zetaS.right_inv (by trivial)] at h1
  have hinf : (univ : Set S2).Infinite := infinite_univ
  obtain ⟨P, -, hP⟩ := hinf.exists_subset_card_eq 4
  let α : MarkedSurface Unit := ⟨sph, fun _ => (P : Set S2)⟩
  have hm : α.marks = (P : Set S2) := iUnion_const _
  have hn : nodalPts sph = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro x ⟨p, hp, -⟩
    exact hp
  have hZ : α.Z = (P : Set S2) := by
    exact (congrArg₂ (fun A B : Set S2 => A ∪ B) hm hn).trans (union_empty _)
  have hP' : (P : Set S2).ncard = 4 := by rw [ncard_coe_finset, hP]
  have hc : α.marks.ncard = 4 := (congrArg (fun A : Set S2 => A.ncard) hm).trans hP'
  have hadm : α.Admissible :=
    { finite := by rw [hm]; exact P.finite_toSet
      disjoint := fun l l' h => (h (Subsingleton.elim l l')).elim
      off_nodes := by
        change Disjoint α.marks (nodalPts sph)
        rw [hn]; exact disjoint_empty _ }
  have hst : HasStableComponents α.X α.marks := by
    intro x h
    have hconn : ConnectedSpace S2 := by
      have := p1so_simplyConnected
      infer_instance
    have h1 : (α.marks ∪ α.X.nodalPts) ∩ connectedComponent x = α.marks := by
      have e : connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ (X := S2) x
      have e' : α.X.nodalPts = ∅ := hn
      rw [e, e', union_empty, inter_univ]
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h1, hc] at h; omega
    · rw [h1] at h; rw [h, ncard_empty] at hc; omega
  refine ⟨α, rfl, hc, hadm, α.isStable_of_components hadm hst, ?_⟩
  obtain ⟨h1, h2, h3⟩ := finrank_H1_sub_holFields (X := sph) (Z := α.Z) (by rw [hZ]; exact P.finite_toSet)
  have h4 : α.Z.ncard = 4 := (congrArg (fun A : Set S2 => A.ncard) hZ).trans hP'
  have h5 : (0 : ℤ) ≤ sph.arithGenus := by
    have hconn : ConnectedSpace S2 := by
      have := p1so_simplyConnected
      infer_instance
    have hC : ∀ C : ConnectedComponents S2, C = ConnectedComponents.mk zeroS := fun C => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
      exact ConnectedComponents.coe_eq_coe'.2 (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ x)
    let C₀ : ConnectedComponents sph.S := ConnectedComponents.mk (zeroS : S2)
    have h8 : sph.arithGenus = 1 + (sph.nodes.ncard : ℤ) + ((NodalSurface.genusOf (connectedComponent C₀.out) ⟨C₀.out, mem_connectedComponent⟩ : ℤ) - 1) :=
      congrArg (fun t : ℤ => 1 + (sph.nodes.ncard : ℤ) + t) (finsum_eq_single _ C₀ fun C h => (h (hC C)).elim)
    rw [h8]; omega
  have h6 : sph.nodes.ncard = 0 := ncard_empty _
  rw [h4, h6] at h3
  have h7 : 0 < finrank ℝ (General.H1 sph.j α.Z) := by
    push_cast at h3
    omega
  exact (finrank_pos_iff (R := ℝ)).1 h7

/-! ## 2. The transition of an automorphism -/

section Transition

variable {L : Type} {α : MarkedSurface L} (𝔡 : GoodDeformation α)

/-- The variations of a good deformation at the center, for the structure of the surface. -/
def goodVar : DomainVar α.X.j α.Z 𝔡.E := (DomainVar.ofGoodAt 𝔡 𝔡.zero_mem).castJ 𝔡.j_zero

/-- **The transition of an automorphism**: `ν = ρ(g)`, `g_w = g` and `ψ = g`. -/
theorem cls_transition_aut (h : α.Admissible) (g : α.Aut) (e : 𝔡.E) :
    (goodVar 𝔡).cls (𝔡.ρ g e) = α.act g ((goodVar 𝔡).cls e) := by
  have hf : α.Z.Finite := h.finite.union (finite_nodalPts α.X)
  have hsm : SmoothJ 𝔡.j 0 := 𝔡.smooth 0 𝔡.zero_mem
  have hval : ∀ v x, ((goodVar 𝔡).A v).val x = fderiv ℝ (fun w => (𝔡.j w).J x) 0 v := fun v x => by
    rw [goodVar, DomainVar.castJ_val, DomainVar.ofGoodAt_val]
  let ν : 𝔡.E →L[ℝ] 𝔡.E := (𝔡.ρ g).restrictScalars ℝ
  have h1 := cls_transition (goodVar 𝔡) (goodVar 𝔡) hf hsm hsm 𝔡.j_zero 𝔡.j_zero hval hval (ν := ν) ν.contDiff.contDiffAt (map_zero ν)
    (MarkedSurface.autIso g).1 (MarkedSurface.autIso g).symm.mapsTo_Z (g := fun _ p => (MarkedSurface.autIso g).φ p)
    (by
      filter_upwards [𝔡.isOpen_V.mem_nhds 𝔡.zero_mem] with w hw
      exact ⟨{ (MarkedSurface.autIso g).1 with holo := 𝔡.symmetric g w hw }, fun _ => rfl⟩)
    (fun _ => rfl) (Eventually.of_forall fun _ _ _ _ => rfl)
    (fun p _ => (MarkedSurface.autIso g).φ.contMDiffAt.comp _ contMDiffAt_snd) e
  rw [ν.fderiv] at h1
  exact h1

end Transition

/-- **An instance of `cls_transition` in which both sides are not zero.** -/
theorem exists_nonzero_transition : ∃ (α : MarkedSurface Unit) (𝔡 : GoodDeformation α), α.Admissible ∧ α.IsStable ∧ ∃ e : 𝔡.E, e ≠ 0 ∧
    ∀ g : α.Aut, (goodVar 𝔡).cls (𝔡.ρ g e) = α.act g ((goodVar 𝔡).cls e) ∧ (goodVar 𝔡).cls (𝔡.ρ g e) ≠ 0 := by
  obtain ⟨α, -, -, h, hst, hne⟩ := exists_sphere_four
  obtain ⟨𝔡, -⟩ := exists_goodDeformation_of_stable α h hst
  obtain ⟨a, ha⟩ := exists_ne (0 : α.H1)
  obtain ⟨e, he⟩ := (goodVar 𝔡).cls.surjective a
  refine ⟨α, 𝔡, h, hst, e, fun h0 => ha (by rw [← he, h0, map_zero]), fun g => ⟨cls_transition_aut 𝔡 h g e, fun h0 => ha ?_⟩⟩
  rw [cls_transition_aut 𝔡 h g e, he] at h0
  have h1 : α.act g⁻¹ (α.act g a) = a := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  rw [← h1, h0, map_zero]

/-! ## 3. Two floors -/

section Floors

variable {V₁ V₂ C₁ C₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [CompleteSpace V₂]
  [NormedAddCommGroup C₁] [NormedSpace ℝ C₁] [FiniteDimensional ℝ C₁] [CompleteSpace C₁] [NormedAddCommGroup C₂] [NormedSpace ℝ C₂] [FiniteDimensional ℝ C₂] [CompleteSpace C₂]
  {ι : Type} [Fintype ι] {T k : ι → ℝ} (hT : ∀ z, 0 < T z) (hk : ∀ z, 0 < k z)

variable (V₁ V₂ C₁ C₂) in
/-- `(((v, e), (w, f)), x) ↦ (((v, w), (x_z.1 / T_z, x_z.2 / k_z)), (e, f))`. -/
def floorSum : (((V₁ × C₁) × (V₂ × C₂)) × (ι → ℝ × ℝ)) ≃L[ℝ] ((V₁ × V₂) × (ι → ℝ × ℝ)) × (C₁ × C₂) :=
  ((ContinuousLinearEquiv.prodProdProdComm ℝ V₁ C₁ V₂ C₂).prodCongr (neckScale T k hT hk)).trans
    { toFun := fun x => ((x.1.1, x.2), x.1.2)
      invFun := fun y => ((y.1.1, y.2), y.1.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

theorem floorSum_apply (v : V₁) (e : C₁) (w : V₂) (f : C₂) (x : ι → ℝ × ℝ) : floorSum V₁ V₂ C₁ C₂ hT hk (((v, e), (w, f)), x) = (((v, w), neckScale T k hT hk x), (e, f)) := rfl

variable {J₁ : V₁ →L[ℝ] V₁} {J₂ : V₂ →L[ℝ] V₂} {I₁ : C₁ →L[ℝ] C₁} {I₂ : C₂ →L[ℝ] C₂}

/-- **All hypotheses of `conjOr_floors` hold for `floorSum`.** -/
theorem conjOr_floorSum (h₁ : ∀ v, J₁ (J₁ v) = -v) (h₂ : ∀ v, J₂ (J₂ v) = -v) (i₁ : ∀ v, I₁ (I₁ v) = -v) (i₂ : ∀ v, I₂ (I₂ v) = -v) :
    conjOr (floorSum V₁ V₂ C₁ C₂ hT hk) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (sumK (sumK (sumK (vcx h₁) (vcx i₁)) (sumK (vcx h₂) (vcx i₂))) (vcx (rotK_sq ι))) = sumK (vcx (prodJ_sq' (prodJ_sq' h₁ h₂) (rotK_sq ι))) (vcx (prodJ_sq' i₁ i₂)) :=
  conjOr_floors hT hk h₁ h₂ _ i₁ i₂ _ (ContinuousLinearEquiv.refl ℝ _) (fun _ _ _ => rfl) (ContinuousLinearEquiv.refl ℝ _) (fun _ _ => rfl) _ fun _ _ _ _ _ => rfl

end Floors

/-- **An instance of `conjOr_floors` with variations which are not zero on both floors**: two spheres with four marked points, one free end on each floor and one end at the interface, with `T = 2` and `k = 3`. -/
theorem exists_nonzero_floors : ∃ (α : MarkedSurface Unit) (𝔡 : GoodDeformation α), Nontrivial 𝔡.E ∧
      conjOr (floorSum 𝔡.E 𝔡.E (Unit → ℝ × ℝ) (Unit → ℝ × ℝ) (ι := Unit) (T := fun _ => 2) (k := fun _ => 3) (fun _ => two_pos) (fun _ => three_pos)) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _)
        (sumK (sumK (sumK (vcx (goodVar 𝔡).rot_rot) (vcx (rotK_sq Unit))) (sumK (vcx (goodVar 𝔡).rot_rot) (vcx (rotK_sq Unit)))) (vcx (rotK_sq Unit))) = sumK (vcx (prodJ_sq' (prodJ_sq' (goodVar 𝔡).rot_rot (goodVar 𝔡).rot_rot) (rotK_sq Unit))) (vcx (prodJ_sq' (rotK_sq Unit) (rotK_sq Unit))) := by
  obtain ⟨α, 𝔡, -, -, e, he, -⟩ := exists_nonzero_transition
  exact ⟨α, 𝔡, ⟨e, 0, he⟩, conjOr_floorSum _ _ _ _ _ _⟩

end SFT.Orientation
