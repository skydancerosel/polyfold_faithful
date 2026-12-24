import SFT.Building.EndLocalization
import SFT.Building.SphereSurface

/-!
# An example of a system of points with weights

Two spheres, one above the other, as in Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147),
Lecture 8.1: one interface pair `{0₀, ∞₁}`, one nodal pair `{1₀, 1₁}` and one free puncture `∞₀`, with different weights at the
nodal pair and at the punctures.

* `twoSpheres`, `twoSystem`: the surface and the system of points; `twoSystem_pts`: it has five points with weights.
* `exists_twoOps`: disjoint discs and the operators of the ends, for the interface pair with the half-cylinders
  `[0,∞) × S¹` and `(-∞,0] × S¹`, for the nodal pair with the constant; they satisfy the hypotheses of the localization lemma.
* `twoSystem_nontrivial`: for `F ≠ 0` the space of maps is not `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-- The point `1` of the sphere. -/
def oneS : S2 := zetaS.symm 1

theorem oneS_ne_inftyS : oneS ≠ inftyS :=
  mem_zetaS_source.1 (zetaS.map_target (by rw [zetaS_target]; exact mem_univ _))

theorem oneS_ne_zeroS : oneS ≠ zeroS := fun h =>
  one_ne_zero (zetaS.symm.injOn (by simp) (by simp) h : (1 : ℂ) = 0)

theorem sp_false_ne_true (p q : S2) : (sp false p : (spheres Bool).S) ≠ sp true q := fun h =>
  Bool.false_ne_true (sp_inj.1 h).1

/-- Two spheres with the pairs `{0₀, ∞₁}` and `{1₀, 1₁}`. -/
def twoSpheres : NodedSurface :=
  { spheres Bool with
    nodes := {s(sp false zeroS, sp true inftyS), s(sp false oneS, sp true oneS)}
    finite_nodes := Set.toFinite _
    not_diag := by
      rintro p (rfl | rfl) h
      · exact sp_false_ne_true _ _ (Sym2.mk_isDiag_iff.1 h)
      · exact sp_false_ne_true _ _ (Sym2.mk_isDiag_iff.1 h)
    disjoint := by
      have h1 := oneS_ne_inftyS
      have h2 := oneS_ne_zeroS
      rintro p (rfl | rfl) q (rfl | rfl) x hp hq
      · rfl
      · rcases Sym2.mem_iff.1 hp with rfl | rfl <;> rcases Sym2.mem_iff.1 hq with h | h <;> simp_all [sp_inj, eq_comm]
      · rcases Sym2.mem_iff.1 hp with rfl | rfl <;> rcases Sym2.mem_iff.1 hq with h | h <;> simp_all [sp_inj, eq_comm]
      · rfl }

/-- The points of the two spheres. -/
def tp (i : Bool) (p : S2) : twoSpheres.S := sp (I := Bool) i p

theorem tp_inj {i j : Bool} {p q : S2} : tp i p = tp j q ↔ i = j ∧ p = q := sp_inj

theorem mem_nodes_twoSpheres {z : Sym2 twoSpheres.S} :
    z ∈ twoSpheres.nodes ↔ z = s(tp false zeroS, tp true inftyS) ∨ z = s(tp false oneS, tp true oneS) := Iff.rfl

/-- The increasing sequence `d (1 - 1/(m+2))`. -/
theorem strictMono_weight {d : ℝ} (hd : 0 < d) : StrictMono fun m : ℕ => d * (1 - 1 / ((m : ℝ) + 2)) := fun m n h => by
  have h1 : (m : ℝ) < n := Nat.cast_lt.2 h
  have h2 : 1 / ((n : ℝ) + 2) < 1 / ((m : ℝ) + 2) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  exact mul_lt_mul_of_pos_left (by linarith) hd

open Classical in
/-- **The system of points with weights**: punctures `0₀`, `∞₁`, `∞₀`, node `{1₀, 1₁}`; the weights are `π (1 - 1/(m+2))` at the
punctures and `1 - 1/(m+2)` at the other points. -/
def twoSystem : EndSystem twoSpheres where
  Γ := {tp false zeroS, tp true inftyS, tp false inftyS}
  D := {s(tp false oneS, tp true oneS)}
  finite := Set.toFinite _
  sub := by rintro p rfl; exact Or.inr rfl
  disj := by
    have h1 := oneS_ne_inftyS
    have h2 := oneS_ne_zeroS
    rintro p rfl x hx hx'
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases hx' with h | h | h <;> have h3 := tp_inj.1 h <;> simp_all
  w m x := (if x ∈ ({tp false oneS, tp true oneS} : Set twoSpheres.S) then 1 else Real.pi) * (1 - 1 / ((m : ℝ) + 2))
  pos x := by
    refine mul_pos ?_ (by norm_num)
    split_ifs
    · exact one_pos
    · exact Real.pi_pos
  mono x := by
    refine strictMono_weight ?_
    split_ifs
    · exact one_pos
    · exact Real.pi_pos
  lt m x := by
    have h1 : 0 < 1 / ((m : ℝ) + 2) := by positivity
    have h2 : 1 / ((m : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h3 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    refine (mul_le_mul_of_nonneg_right (?_ : _ ≤ Real.pi) (by linarith)).trans_lt (by nlinarith [Real.pi_pos])
    split_ifs
    · exact h3
    · exact le_rfl

theorem twoSystem_pts : twoSystem.pts =
    {tp false zeroS, tp true inftyS, tp false inftyS, tp false oneS, tp true oneS} := by
  ext x
  simp [EndSystem.pts, twoSystem, or_assoc]

theorem twoSystem_mem : s(tp false oneS, tp true oneS) ∈ twoSystem.D := rfl

/-- The scale `H^{ℓ+m, w_m(x)}(I × S¹)` with the weights of the point `x`. -/
def twoModel (ℓ : ℕ) (x : twoSpheres.S) (I : Set ℝ) (hI : MeasurableSet I) :
    SFT.Orbit.SobModel I (Neck.scRestrOff ℓ (fun m => twoSystem.w m x) (twoSystem.pos x).le (twoSystem.mono x) I hI) :=
  SFT.Orbit.SobModel.restr ℓ _ (twoSystem.pos x).le (twoSystem.mono x) I hI

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ι : Type} [Fintype ι]

/-- **The hypotheses of the localization lemma are satisfied** at the interface pair and at the nodal pair. -/
theorem exists_twoOps {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (e : F ≃L[ℝ] (ι → ℝ)) :
    (∃ (φ φ' : OpenPartialHomeomorph twoSpheres.S ℂ)
      (A : EndSystem.EndOps twoSystem F hℓ φ (tp false zeroS) neckCut isSide_pos
        (twoModel ℓ (tp false zeroS) _ measurableSet_Ioi) (fun _ => hℓ.trans (Nat.le_add_right _ _)) e)
      (A' : EndSystem.EndOps twoSystem F hℓ φ' (tp true inftyS) neckCut isSide_neg
        (twoModel ℓ (tp true inftyS) _ measurableSet_Iio) (fun _ => hℓ.trans (Nat.le_add_right _ _)) e),
      ∀ v, v.1 ∈ A.fixSet → v.2 ∈ A'.fixSet → A.pairRho A' 0 (A.pairEta A' 0 v) = v) ∧
    ∃ (φ φ' : OpenPartialHomeomorph twoSpheres.S ℂ)
      (A : EndSystem.EndOps twoSystem F hℓ φ (tp false oneS) neckCut isSide_pos
        (twoModel ℓ (tp false oneS) _ measurableSet_Ioi) (fun _ => hℓ.trans (Nat.le_add_right _ _)) e)
      (A' : EndSystem.EndOps twoSystem F hℓ φ' (tp true oneS) neckCut isSide_neg
        (twoModel ℓ (tp true oneS) _ measurableSet_Iio) (fun _ => hℓ.trans (Nat.le_add_right _ _)) e)
      (C : ScOperator (ScBanach.const (ι → ℝ)) (twoSystem.sp F ℓ hℓ)),
      (∀ (b : ι → ℝ), e (twoSystem.ev F hℓ 0 (tp false oneS) (C 0 b)) = b) ∧
      ∀ v ∈ A.nodeFix A', A.nodeRho A' 0 (A.nodeEta A' C 0 v) = v := by
  obtain ⟨φ, h1, h2⟩ := twoSystem.exists_disks twoSystem.finite_pts (U := fun _ => univ) fun x _ => univ_mem
  have m1 : tp false zeroS ∈ twoSystem.pts := by rw [twoSystem_pts]; simp
  have m2 : tp true inftyS ∈ twoSystem.pts := by rw [twoSystem_pts]; simp
  have m3 : tp false oneS ∈ twoSystem.pts := by rw [twoSystem_pts]; simp
  have m4 : tp true oneS ∈ twoSystem.pts := by rw [twoSystem_pts]; simp
  have hne : ∀ p q, tp false p ≠ tp true q := fun p q h => Bool.false_ne_true (tp_inj.1 h).1
  have c : ∀ {x}, x ∈ twoSystem.pts → twoSystem.IsCut x neckCut := fun hx => EndSystem.isCut_neckCut hx
  have hc1 : neckCut 0 = 1 := by simp [neckCut]
  constructor
  · obtain ⟨A⟩ := EndSystem.exists_endOps (h1 _ m1).1 m1 (c m1) isSide_pos (M := twoModel ℓ _ _ measurableSet_Ioi)
      (fun _ => hℓ.trans (Nat.le_add_right _ _)) e hℓ (fun _ => rfl) fun _ => rfl
    obtain ⟨A'⟩ := EndSystem.exists_endOps (h1 _ m2).1 m2 (c m2) isSide_neg (M := twoModel ℓ _ _ measurableSet_Iio)
      (fun _ => hℓ.trans (Nat.le_add_right _ _)) e hℓ (fun _ => rfl) fun _ => rfl
    exact ⟨_, _, A, A', fun v hv hv' => A.pairRho_pairEta A' (h1 _ m1).1 (h1 _ m2).1 (h2 _ m1 _ m2 (hne _ _)) hv hv'⟩
  · obtain ⟨A⟩ := EndSystem.exists_endOps (h1 _ m3).1 m3 (c m3) isSide_pos (M := twoModel ℓ _ _ measurableSet_Ioi)
      (fun _ => hℓ.trans (Nat.le_add_right _ _)) e hℓ (fun _ => rfl) fun _ => rfl
    obtain ⟨A'⟩ := EndSystem.exists_endOps (h1 _ m4).1 m4 (c m4) isSide_neg (M := twoModel ℓ _ _ measurableSet_Iio)
      (fun _ => hℓ.trans (Nat.le_add_right _ _)) e hℓ (fun _ => rfl) fun _ => rfl
    have hd := h2 _ m3 _ m4 (hne _ _)
    obtain ⟨C, hC⟩ := EndSystem.exists_nodeConst (h1 _ m3).1 (h1 _ m4).1 (c m3) (c m4) hℓ e twoSystem_mem rfl
    refine ⟨_, _, A, A', C, fun b => ?_, fun v hv => A.nodeRho_nodeEta A' (h1 _ m3).1 (h1 _ m4).1 (c m3) (c m4) hd hc1 hc1 hC hv⟩
    rw [hC, (h1 _ m4).1.extFn_other (c m4) m3 (hne _ _), EndSystem.extFn_mem (h1 _ m3).1.hol.1, (h1 _ m3).1.hol.2.1, hc1,
      mul_one, add_zero, one_smul]

/-- The space of maps is not trivial: every vector is the value of a map at the node. -/
theorem twoSystem_nontrivial {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (b : F) :
    ∃ v : (twoSystem.sp F ℓ hℓ) 0, twoSystem.ev F hℓ 0 (tp false oneS) v = b := by
  let e : F ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℝ) := (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  obtain ⟨-, φ, φ', A, A', C, hC, -⟩ := exists_twoOps hℓ e
  exact ⟨C 0 (e b), e.injective (hC (e b))⟩

end SFT
