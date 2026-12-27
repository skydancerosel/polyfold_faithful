import SFT.Orientation.NeckConstGlue
import SFT.Building.IndexGlueSum
import SFT.Building.IndexNormalExample

/-!
# An example of the gluing maps

Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*, §2 and §3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §10.1 and §15.

Let `Y` be a finite family of noded surfaces. All nodal points are taken as punctures, and all pairs are glued with a neck of length `18`. For the operator `∂̄` on the trivial bundle, the conditions of the gluing theorem are satisfied:

* **`exists_example`**: there are the glued surface, the frames and the necks, and the gluing maps which compare `∂̄` on the surface with `∂̄` on the glued surface and invertible operators on the necks.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev SFT.Fredholm

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

variable {I : Type} [Finite I] (Y : I → NodalSurface 0) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (J : ComplexStr V)

/-- **An example of a surface with necks**: all nodal pairs of `Y` are glued, and `e` numbers them. -/
theorem exists_example_surf [Nonempty (NodedSurface.sigma Y).S] {n : ℕ} (e : Fin n ≃ Σ c, (Y c).nodes) :
    ∃ (𝒟 : MultiDisks Y) (a : MultiPar Y) (W : EndSystem (srcK fun c => (Y c).j)) (W' : EndSystem (𝒟.glued a fun _ _ _ _ => rfl)) (Φ : Bool → ∀ _ : Fin n, (EndBundle.const W J.J J.sq).Frame V 0)
      (s : SurfLoc (EndBundle.const W J.J J.sq) (EndBundle.const W' J.J J.sq) 0 0) (N : NeckSurf s Φ (fun _ => J) fun _ => 9), N.Wide ∧ (∀ b i, (Φ b i).loop = Mdl.zeroLoop V) ∧ ∀ m y z, W.w m y = W.w m z := by
  have : Nonempty (srcK fun c => (Y c).j).S := ‹Nonempty (NodedSurface.sigma Y).S›
  obtain ⟨𝒟, -⟩ := exists_disks Y (F := ∅) (M := ∅) finite_empty finite_empty (empty_disjoint _) (empty_disjoint _) (empty_disjoint _) (N := fun _ => univ) fun _ => univ_mem
  obtain ⟨a, ha⟩ := MultiPar.exists_of_fun (Y := Y) (fun _ => expPolar (2 * 9, 0)) (fun _ => by rw [GWMemoir.norm_expPolar, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]) fun _ _ _ => rfl
  have hat : ∀ c (y : nodalPts (Y c)), (a c).at' y = expPolar (2 * 9, 0) := fun c y => (a.at_mk y).symm.trans (ha ⟨c, y.1⟩ (nodal_piece.2 y.2))
  let W : EndSystem (srcK fun c => (Y c).j) := Glue.ptSys (NodedSurface.sigma Y).nodalPts (NodedSurface.sigma Y).finite_nodalPts
  have hW : W.pts = (NodedSurface.sigma Y).nodalPts := Glue.ptSys_pts _ _
  let c : Fin n → I := fun i => (e i).1
  let x : ∀ i, nodalPts (Y (c i)) := fun i => (exists_nodeOf (e i).2).choose
  have hx : ∀ i, nodeOf (x i) = (e i).2 := fun i => (exists_nodeOf (e i).2).choose_spec
  have hn : ∀ b i, nodeOf (pairNode x b i) = (e i).2 := fun b i => by
    cases b
    · exact (nodeOf_eq_iff.2 (Or.inr (partner_partner _).symm)).trans (hx i)
    · exact hx i
  obtain ⟨W', Φ, s, N, -, w, l, -⟩ := exists_neckSurf_const (𝒟 := 𝒟) (a := a) (k := fun c => (Y c).j) (fun _ _ _ _ => rfl) (W := W) J (c := c) (x := x) (R := fun _ => 9) (ϑ := fun _ => 0) (fun _ _ _ _ => rfl)
    (fun b i => nodal_piece.2 (pairNode x b i).2) (fun y hy z _ hz => by
      have h1 : y.2 ∈ nodalPts (Y y.1) := nodal_piece.1 (hW ▸ hy)
      exact congrArg Subtype.val (SmallDiskStructure.eq_of_mem (SmallDiskStructure.self_mem_cdisk (𝒟 := 𝒟 y.1) ⟨y.2, h1⟩ zero_le_one) hz))
    (fun i => hat _ _) (fun _ => le_rfl) (fun c' y _ => by
      obtain ⟨i, hi⟩ := e.surjective ⟨c', nodeOf y⟩
      have h1 : c' = c i := (congrArg Sigma.fst hi).symm
      subst h1
      have h2 : (e i).2 = nodeOf y := eq_of_heq (Sigma.mk.inj_iff.1 (show (⟨(e i).1, (e i).2⟩ : Σ c, (Y c).nodes) = ⟨c i, nodeOf y⟩ from hi)).2
      rcases nodeOf_eq_iff.1 ((hx i).trans h2) with h | h
      · exact ⟨true, i, by rw [h]; rfl⟩
      · exact ⟨false, i, by rw [h]; rfl⟩)
    (fun b i b' i' h => by
      have key : ∀ (p q : Σ c, nodalPts (Y c)), p = q → (⟨p.1, nodeOf p.2⟩ : Σ c, (Y c).nodes) = ⟨q.1, nodeOf q.2⟩ := by rintro p _ rfl; rfl
      have h1 := key _ _ h
      simp only [hn] at h1
      obtain rfl : i = i' := e.injective h1
      have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
      cases b <;> cases b'
      · rfl
      · exact absurd h2 (partner_ne _)
      · exact absurd h2.symm (partner_ne _)
      · rfl)
  exact ⟨𝒟, a, W, W', Φ, s, N, w, l, fun _ _ _ => rfl⟩

/-- **An example of the gluing maps**: for `∂̄` on the trivial bundle, all conditions of `NeckSurf.exists_gluing` hold, and there are gluing maps which compare `∂̄` on the surface with the constants, with `∂̄` on the glued surface and invertible operators on the necks. -/
theorem exists_example [Nonempty (NodedSurface.sigma Y).S] {n : ℕ} (e : Fin n ≃ Σ c, (Y c).nodes) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∃ (𝒟 : MultiDisks Y) (a : MultiPar Y) (W : EndSystem (srcK fun c => (Y c).j)) (W' : EndSystem (𝒟.glued a fun _ _ _ _ => rfl)) (Φ : Bool → ∀ _ : Fin n, (EndBundle.const W J.J J.sq).Frame V 0)
      (s : SurfLoc (EndBundle.const W J.J J.sq) (EndBundle.const W' J.J J.sq) 0 0) (N : NeckSurf s Φ (fun _ => J) fun _ => 9) (δ : Fin n → ℝ) (hδ : ∀ i, 0 ≤ δ i) (eδ : ∀ b i, W.w m (Φ b i).x = δ i)
      (_ : FiniteDimensional ℝ (kerLoops J (Mdl.zeroLoop V).1)) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame (EndBundle.const W J.J J.sq) 0 U) (hE' : ∀ x ∈ W'.pts, ∃ U, x ∈ U ∧ HasFrame (EndBundle.const W' J.J J.sq) 0 U)
      (ρ θ : ℝ → ℝ) (hM : NeckMatrix ρ θ) (lam : ∀ i, Mdl.Sp V (ℓ + m + 1) (hδ i) →L[ℝ] kerLoops J (Mdl.zeroLoop V).1)
      (β : NeckSurf.Csts (fun _ : Fin n => J) (fun _ => Mdl.zeroLoop V) →L[ℝ] (sec (isMatched_const W J.J J.sq) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (T : _) (T' : _) (S₀ : FredholmOp _ _),
      N.Wide ∧ N.GlueS hδ (isMatched_const W J.J J.sq) (isMatched_const W' J.J J.sq) hℓ eδ hM lam β T ∧ N.GlueF hδ hℓ eδ hM T' ∧ IsIso S₀ ∧
      Near T T' (colsOp 0 (crF m (isMatched_const W J.J J.sq) hℓ (isZeroOrder_zero _) hE)) (prodOp (crF m (isMatched_const W' J.J J.sq) hℓ (isZeroOrder_zero _) hE') S₀) := by
  obtain ⟨𝒟, a, W, W', Φ, s, N, w, l, hw⟩ := exists_example_surf Y J e
  obtain ⟨y⟩ : Nonempty (srcK fun c => (Y c).j).S := ‹Nonempty (NodedSurface.sigma Y).S›
  have fd : FiniteDimensional ℝ (kerLoops J (Mdl.zeroLoop V).1) := SFT.Fredholm.finiteDimensional_kerLoops (Mdl.zeroLoop V).2.1
  have hE := (isAsymptotic_const W J.J J.sq).exists_frame (isMatched_const W J.J J.sq) (isZeroOrder_zero _)
  have hE' := (isAsymptotic_const W' J.J J.sq).exists_frame (isMatched_const W' J.J J.sq) (isZeroOrder_zero _)
  have gap : ∀ _ : Fin n, ∀ ν ∈ specSet (SFT.Fredholm.asymOp J (Mdl.zeroLoop V).1), |ν| ≤ W.w m y → ν = 0 := fun _ ν hν h => Node.eq_zero_of_mem_specSet hν (h.trans_lt (W.lt m y))
  have l2 : (Mdl.zeroLoop V).neg = Mdl.zeroLoop V := Subtype.ext (ContinuousMap.ext fun t => neg_zero)
  have hδ : ∀ _ : Fin n, 0 ≤ W.w m y := fun _ => (W.w_pos m y).le
  have eδ : ∀ b i, W.w m (Φ b i).x = W.w m y := fun b i => hw m _ _
  obtain ⟨β, b, T, T', -, -, h1, h2, -, -, -, h3⟩ := N.exists_gluing w hδ (isMatched_const W J.J J.sq) (isMatched_const W' J.J J.sq) hℓ eδ (neckMatrix_cut GWMemoir.Neck.isCutoff_stdCutoff) (S := fun _ => Mdl.zeroLoop V)
    (fun _ => isAverage_avgL _) (fun _ => by norm_num) (isZeroOrder_zero _) (isZeroOrder_zero _) (fun i => l true i) (fun i => (l false i).trans l2.symm) hE hE' (fun _ => W.w_pos m y) gap
  exact ⟨𝒟, a, W, W', Φ, s, N, fun _ => W.w m y, hδ, eδ, fd, hE, hE', _, _, _, _, β, T, T', _, w, h1, h2, NeckSurf.isIso_antiAll, h3 0⟩

end SFT.Orientation
