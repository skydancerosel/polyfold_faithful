import SFT.Hamiltonian.FaceBlockBranches
import SFT.Orientation.FaceReference

/-!
# Coordinates of the floors and coordinates at a face

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4.

At a building with two floors there are two kinds of coordinates of the tangent space: those of the floors, `T ≅ ℝ × ((T_u × T_v) × C)`, where `C` belongs to the trivial cylinders in both floors, and the coordinates `FaceBlock.a₂`, which are made from the variations. The floors need not be connected, and there may be any number of trivial cylinders.

* `exists_triangular`: an isomorphism which keeps the first coordinate up to a factor and the part on the pieces is triangular.
* `BlockData.IsFloorCoord`: the coordinates of the floors have the parameter of the gluing as first coordinate, up to a positive factor, the parts of the variations on the pieces and the restrictions of the forms to the pieces, and over the cylinders they take one related operator to `C_u ⊕ C_v`.
* **`FaceBlock.exists_floor_change`**: then the two kinds of coordinates agree up to the factor, a column, isomorphisms over the cylinders which take `C_u ⊕ C_v` to `L_C`, and terms from the pieces to the cylinders. These are the conditions in `Orientation.IsFaceGluing`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Function Module Topology

noncomputable section

namespace SFT

section Triangular

variable {P C C₁ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup C₁] [NormedSpace ℝ C₁]

/-- **Triangular isomorphisms**: if the first coordinate is multiplied by `c ≠ 0` and the part in `P` is kept on the hyperplane, then `R (r, (p, x)) = (c r, (p, a x + N p) + r x₀)` with an isomorphism `a`. -/
theorem exists_triangular (R : (ℝ × (P × C)) ≃L[ℝ] (ℝ × (P × C₁))) {c : ℝ} (hc : c ≠ 0) (h1 : ∀ y, (R y).1 = c * y.1) (h2 : ∀ q : P × C, (R (0, q)).2.1 = q.1) :
    ∃ (a : C ≃L[ℝ] C₁) (N : P →L[ℝ] C₁) (x₀ : P × C₁), (∀ y, R y = (c * y.1, (y.2.1, a y.2.2 + N y.2.1) + y.1 • x₀)) ∧ ∀ x, R (0, (0, x)) = (0, (0, a x)) := by
  have h3 : ∀ q : P × C₁, (R.symm (0, q)).1 = 0 := fun q => by
    have h := h1 (R.symm (0, q))
    rw [R.apply_symm_apply] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hc
  have h4 : ∀ q : P × C₁, (R.symm (0, q)).2.1 = q.1 := fun q => by
    have h := h2 (R.symm (0, q)).2
    have e : ((0 : ℝ), (R.symm (0, q)).2) = R.symm (0, q) := Prod.ext (h3 q).symm rfl
    rw [e, R.apply_symm_apply] at h
    exact h.symm
  let i : C →L[ℝ] (ℝ × (P × C)) := ContinuousLinearMap.inr ℝ ℝ (P × C) ∘L ContinuousLinearMap.inr ℝ P C
  let i₁ : C₁ →L[ℝ] (ℝ × (P × C₁)) := ContinuousLinearMap.inr ℝ ℝ (P × C₁) ∘L ContinuousLinearMap.inr ℝ P C₁
  let p : (ℝ × (P × C)) →L[ℝ] C := ContinuousLinearMap.snd ℝ P C ∘L ContinuousLinearMap.snd ℝ ℝ (P × C)
  let p₁ : (ℝ × (P × C₁)) →L[ℝ] C₁ := ContinuousLinearMap.snd ℝ P C₁ ∘L ContinuousLinearMap.snd ℝ ℝ (P × C₁)
  have e1 : ∀ x, R (i x) = i₁ (p₁ (R (i x))) := fun x => Prod.ext ((h1 _).trans (mul_zero c)) (Prod.ext (h2 (0, x)) rfl)
  have e2 : ∀ x, R.symm (i₁ x) = i (p (R.symm (i₁ x))) := fun x => Prod.ext (h3 (0, x)) (Prod.ext (h4 (0, x)) rfl)
  let a : C ≃L[ℝ] C₁ := ContinuousLinearEquiv.equivOfInverse (p₁ ∘L (R : _ →L[ℝ] _) ∘L i) (p ∘L (R.symm : _ →L[ℝ] _) ∘L i₁)
    (fun x => by change p (R.symm (i₁ (p₁ (R (i x))))) = x; rw [← e1, R.symm_apply_apply]; rfl) fun x => by change p₁ (R (i (p (R.symm (i₁ x))))) = x; rw [← e2, R.apply_symm_apply]; rfl
  let j : P →L[ℝ] (ℝ × (P × C)) := ContinuousLinearMap.inr ℝ ℝ (P × C) ∘L ContinuousLinearMap.inl ℝ P C
  refine ⟨a, p₁ ∘L (R : _ →L[ℝ] _) ∘L j, (R (1, 0)).2, fun y => ?_, e1⟩
  obtain ⟨r, q, x⟩ := y
  have e3 : ((r, (q, x)) : ℝ × (P × C)) = r • ((1 : ℝ), (0 : P × C)) + (i x + j q) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change r = r • (1 : ℝ) + (0 + 0); rw [smul_eq_mul, mul_one, add_zero, add_zero]
    · change q = r • (0 : P) + (0 + q); rw [smul_zero, zero_add, zero_add]
    · change x = r • (0 : C) + (x + 0); rw [smul_zero, zero_add, add_zero]
  have e4 : (R (r, (q, x))).2 = r • (R (1, 0)).2 + ((R (i x)).2 + (R (j q)).2) := by rw [e3, map_add, map_add, map_smul]; rfl
  refine Prod.ext (h1 _) (e4.trans ?_)
  change _ = (q, p₁ (R (i x)) + p₁ (R (j q))) + r • (R (1, 0)).2
  rw [add_comm]
  congr 1
  refine Prod.ext ?_ rfl
  change (R (i x)).2.1 + (R (j q)).2.1 = q
  rw [show (R (i x)).2.1 = 0 from h2 (0, x), show (R (j q)).2.1 = q from h2 (q, 0), zero_add]

end Triangular

section Floors

open SFT.Orientation

variable {V T K Z : Type*} {B : Type} [Fintype B] {X W : B → Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
  [∀ b, NormedAddCommGroup (X b)] [∀ b, NormedSpace ℝ (X b)] [∀ b, CompleteSpace (X b)] [∀ b, NormedAddCommGroup (W b)] [∀ b, NormedSpace ℝ (W b)] [∀ b, CompleteSpace (W b)] [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [T1Space Z]
  {C D : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

/-- **The coordinates of the floors and the data of the variations.** `E` and `G` are coordinates of the vectors and of the forms in which the parameter of the gluing is first, then the two pieces, then the trivial cylinders of both floors. `C_c` is the operator over the cylinders in these coordinates and `S` an operator at the building. -/
structure BlockData.IsFloorCoord (𝔅 : BlockData V T K (∀ b, X b) (∀ b, W b) Z) (u v : B) (E : T ≃L[ℝ] (ℝ × ((X u × X v) × C))) (G : K ≃L[ℝ] ((W u × W v) × D)) (S : T →L[ℝ] K) (Cc : C →L[ℝ] D) (r : ℝ) : Prop where
  /-- The first coordinate is `ρ`, up to a factor. -/
  fst : ∀ t, 𝔅.ρ t = r * (E t).1
  /-- The parts of the variations. -/
  part : ∀ w, (E (𝔅.D w)).2.1 = (𝔅.Dp w u, 𝔅.Dp w v)
  /-- The restrictions of the forms. -/
  val : ∀ w, (G w).1 = (𝔅.np w u, 𝔅.np w v)
  /-- For the variations which are constant on the pieces, the values over the cylinders. -/
  op : ∀ w, 𝔅.Dp w = 0 → (G (S (𝔅.D w))).2 = Cc (E (𝔅.D w)).2.2

namespace FaceBlock

variable {𝔅 : BlockData V T K (∀ b, X b) (∀ b, W b) Z} {h : T} (𝔉 : FaceBlock 𝔅 h) {u v : B} (huv : u ≠ v) (hall : ∀ b, b = u ∨ b = v)

/-- **The coordinates of the floors and the coordinates at the face** agree up to the factor `r`, a column `x₀`, isomorphisms `ac`, `gc` over the cylinders with `L_C ac = gc C_c`, and terms `N`, `N'` from the pieces to the cylinders. -/
theorem exists_floor_change (hc : 𝔅.constVec = ⊥) {E : T ≃L[ℝ] (ℝ × ((X u × X v) × C))} {G : K ≃L[ℝ] ((W u × W v) × D)} {S : T →L[ℝ] K} {Sp : (∀ b, X b) →L[ℝ] ∀ b, W b} (hS : 𝔅.Related S Sp) {Cc : C →L[ℝ] D} {r : ℝ} (hr : r ≠ 0) (H : 𝔅.IsFloorCoord u v E G S Cc r) :
    ∃ (ac : C ≃L[ℝ] 𝔅.TC) (gc : D ≃L[ℝ] 𝔅.KC) (N : (X u × X v) →L[ℝ] 𝔅.TC) (N' : (W u × W v) →L[ℝ] 𝔅.KC) (x₀ : (X u × X v) × 𝔅.TC), (∀ x, (𝔉.opC hc).1 (ac x) = gc (Cc x)) ∧
      (∀ t, 𝔉.a₂ huv hall t = (r * (E t).1, ((E t).2.1, ac (E t).2.2 + N (E t).2.1) + (E t).1 • x₀)) ∧ ∀ w, 𝔉.g₂ huv hall w = ((G w).1, gc (G w).2 + N' (G w).1) := by
  have hD : ∀ q : (X u × X v) × C, ∃ w, 𝔅.D w = E.symm (0, q) := fun q => (𝔅.range_D _).1 (by rw [H.fst, E.apply_symm_apply, mul_zero])
  have hpart : ∀ (q : (X u × X v) × C) w, 𝔅.D w = E.symm (0, q) → (𝔅.Dp w u, 𝔅.Dp w v) = q.1 := fun q w hw => by rw [← H.part, hw, E.apply_symm_apply]
  have ha₂ : ∀ w, (𝔉.a₂ huv hall (𝔅.D w)).2.1 = (𝔅.Dp w u, 𝔅.Dp w v) := fun w => congrArg (fun p : ∀ b, X b => (p u, p v)) (𝔉.a_part w)
  have hg₂ : ∀ w, (𝔉.g₂ huv hall w).1 = (𝔅.np w u, 𝔅.np w v) := fun w => congrArg (fun p : ∀ b, W b => (p u, p v)) (𝔉.g_part w)
  obtain ⟨ac, N, x₀, h1, h1'⟩ := exists_triangular (E.symm.trans (𝔉.a₂ huv hall)) hr (fun y => (𝔉.a₂_fst huv hall _).trans ((H.fst _).trans (congrArg (fun z : ℝ × ((X u × X v) × C) => r * z.1) (E.apply_symm_apply y)))) fun q => by
    obtain ⟨w, hw⟩ := hD q
    change (𝔉.a₂ huv hall (E.symm (0, q))).2.1 = q.1
    rw [← hw, ha₂, hpart q w hw]
  have hG : ∀ q, (𝔉.g₂ huv hall (G.symm q)).1 = q.1 := fun q => by rw [hg₂, ← H.val, G.apply_symm_apply]
  obtain ⟨gc, N', y₀, h2, h2'⟩ := exists_triangular ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (G.symm.trans (𝔉.g₂ huv hall))) one_ne_zero (fun y => (one_mul _).symm) hG
  have h3 : ∀ w, 𝔉.g₂ huv hall w = ((G w).1, gc (G w).2 + N' (G w).1) := fun w => by
    have h4 := congrArg Prod.snd (h2 (0, G w))
    rw [zero_smul, add_zero] at h4
    refine Eq.trans ?_ h4
    change _ = 𝔉.g₂ huv hall (G.symm (G w))
    rw [G.symm_apply_apply]
  refine ⟨ac, gc, N, N', x₀, fun x => ?_, fun t => ?_, h3⟩
  · obtain ⟨w, hw⟩ := hD (0, x)
    have hw0 : 𝔅.Dp w = 0 := by
      have h5 := hpart (0, x) w hw
      funext b
      rcases hall b with rfl | rfl
      exacts [congrArg Prod.fst h5, congrArg Prod.snd h5]
    have h5 : (𝔉.a (𝔅.D w)).2.2 = ac x := (congrArg (fun y => (𝔉.a₂ huv hall y).2.2) hw).trans (congrArg (fun y => y.2.2) (h1' x))
    have h6 : (𝔉.a (𝔅.D w)).1 = 0 := (𝔉.a_fst _).trans (𝔅.ρ_D w)
    have h7 : (𝔉.g (S (𝔅.D w))).2 = 𝔉.LC (ac x) := by rw [𝔉.apply hS, h6, zero_smul, zero_add, h5]
    have h8 : (G (S (𝔅.D w))).1 = 0 := by
      rw [H.val, (hS w).1, hw0, map_zero]; rfl
    have h9 := congrArg Prod.snd (h3 (S (𝔅.D w)))
    rw [h8, map_zero, add_zero, H.op w hw0, hw, E.apply_symm_apply] at h9
    refine h7.symm.trans (Eq.trans ?_ h9)
    rw [hw]; rfl
  · refine Eq.trans ?_ (h1 (E t))
    change _ = 𝔉.a₂ huv hall (E.symm (E t))
    rw [E.symm_apply_apply]

end FaceBlock

end Floors

end SFT
