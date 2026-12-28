import SFT.Examples.HamiltonianNonzero
import SFT.Examples.MappingTorusHomology

/-!
# The differential and the homology for mapping tori

Let `H` be the Hamiltonian of Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2, for the perturbations of Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), and let `W₊ = Weyl.WPPos V pol` be the algebra with the powers `ħ^g`, `g ≥ 0`, without a common bound; for mapping tori `pol = False`, so the coefficients lie in the completed group ring of `ℝ`. The differential is `D = [H, ·]`. The Hamiltonian over `ħ` and its homology `HbarHam.hbarHomology` are those of `exists_paperHomologyEquiv_perturbation`.

**The homology is not zero**, for every closed `Q` with `dλ = 0` and non-degenerate periodic orbits, so for the mapping torus of every matrix `A ∈ SL(2, ℤ)` with `tr A > 2` (`dForm_lam`, `EigenBasis.isNondegenerate`).

* `Building.totalPeriod_neg_eq`: if `dλ = 0`, the sums of the periods at the lower and at the upper ends of a building are equal.
* `hamiltonian_letters`: so each monomial of `H` contains a letter `q` and a letter `p`; a monomial without letters is even, and `H` is odd.
* **`injective_algebraMap_hbarHomology`**, **`nontrivial_hbarHomology`**: hence no `D g` has a term without letters. The scalars `HbarT`, the polynomials in `ħ` with real powers of `T`, embed into the homology, and `1` is not exact.

**The differential is not zero** for the mapping torus of `(1 1; 3 4)`. Let `P₀`, `P₁`, `P₂` be the orbits through `(0, 0)`, `(1/3, 0)`, `(2/21, 1/7)`.

* **`D_q_apply_ne_zero`**, **`D_q_ne_zero`**: `D q_{P₂} ≠ 0`; the coefficient at `q_{P₀} q_{P₁} T^{1/21}` is not `0`.
* `exists_ne_zero_cls_eq_zero`: so `D q_{P₂}` is an element of `W₊` which is not `0` and whose class in the homology is `0`.
* **`exists_hamiltonian_homology`**: both statements for each perturbation, with the signs, the boundary identity and the condition on the support, which exist.

It is not shown whether the homology ring is isomorphic to `W₊` by some other map.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

noncomputable section

/-! ## 1. Two statements on the Weyl algebra -/

namespace SFT.Weyl

open Function

variable {O : Type*} {V : Vars O} {pol : Prop} {b : O} {N : O →₀ ℕ} {A : ℝ}

/-- **The product `H q_b - s q_b H` is not `0`** if the coefficient of `H` at `ħ⁻¹ q^N p_b T^A` is not `0` and `N` does not contain `b`: the coefficient at `q^N T^A` is not `0`. -/
theorem mul_q_sub_ne (H : W V) (hb : N b = 0) (hH : H.1 ⟨N, Finsupp.single b 1, -1, A⟩ ≠ 0) (s : ℚ) :
    (H * W.q V b - s • (W.q V b * H)).1 ⟨N, 0, 0, A⟩ ≠ 0 := by
  classical
  set m₀ : Mon O := ⟨N, Finsupp.single b 1, -1, A⟩ with hm₀
  set n : Mon O := ⟨N, 0, 0, A⟩ with hn
  have rq : (⟨Finsupp.single b 1, 0, 0, 0⟩ : Mon O) ∈ V.data.red := isReduced_single_q b
  have r0 : m₀.IsReduced V := W.isReduced H hH
  have rn : n.IsReduced V := fun o ho => ⟨(r0 o ho).1, zero_le_one⟩
  have h1 : (W.q V b * H).1 n = 0 := by
    refine (ProductData.basis_mul_apply rq H n).trans (finsum_eq_zero_of_forall_eq_zero fun m => ?_)
    by_contra h
    obtain ⟨Z, e1, e2, e3, -⟩ := Vars.exists_contraction (right_ne_zero_of_mul h)
    have a1 := DFunLike.congr_fun e1 b
    have a2 := e3 b
    simp [hn, hb] at a1 a2
    omega
  have h2 : (H * W.q V b).1 n = H.1 m₀ * V.c m₀ ⟨Finsupp.single b 1, 0, 0, 0⟩ n := by
    refine (ProductData.mul_basis_apply rq H n).trans (finsum_eq_single _ _ fun m hm => ?_)
    by_contra h
    apply hm
    obtain ⟨Z, e1, e2, e3, e4, e5, e6⟩ := Vars.exists_contraction (right_ne_zero_of_mul h)
    have a : Z = m.p := by simpa [hn] using e2
    subst a
    have b1 := DFunLike.congr_fun e1 b
    have b2 := e4 b
    simp [hn, hb] at b1 b2
    have hp : m.p = Finsupp.single b 1 := by
      ext o
      by_cases ho : o = b
      · subst ho; simp; omega
      · have := e4 o
        simp [Finsupp.single_eq_of_ne ho] at this ⊢; exact this
    refine Mon.ext ?_ hp ?_ ?_
    · rw [hp] at e1; exact (add_right_cancel e1).symm
    · rw [hp] at e5; simp [hn] at e5; simp [hm₀]; omega
    · simpa [hn] using e6.symm
  have h3 : V.c m₀ ⟨Finsupp.single b 1, 0, 0, 0⟩ n ≠ 0 := by
    let a : Mon O := ⟨N, 0, -1, A⟩
    have ea : a + ⟨0, Finsupp.single b 1, 0, 0⟩ = m₀ := by ext <;> simp [a, hm₀]
    have e1 := mon_mul_mon (V := V) (m := a) (m' := ⟨0, Finsupp.single b 1, 0, 0⟩) fun o => Or.inl rfl
    rw [ea] at e1
    have e2 := mon_mul_mon (V := V) (m := a) (m' := ⟨0, 0, 1, 0⟩) fun o => Or.inl rfl
    have en : a + ⟨0, 0, 1, 0⟩ = n := by ext <;> simp [a, hn]
    rw [en] at e2
    intro h0
    rw [← mon_mul_mon_apply] at h0
    have e3 : (mon V a * (W.p V b * W.q V b)).1 n = 0 := by
      rw [← mul_assoc, show mon V a * W.p V b = _ from e1, smul_mul_assoc]
      change _ * (mon V m₀ * W.q V b).1 n = 0
      rw [show (mon V m₀ * W.q V b).1 n = 0 from h0, mul_zero]
    have e4 : (mon V a * W.q V b * W.p V b).1 n = 0 := by
      by_contra h
      obtain ⟨p, hp⟩ := not_forall.1 fun h' => h (finsum_eq_zero_of_forall_eq_zero h')
      obtain ⟨Z, -, f2, -, f4, -⟩ := Vars.exists_contraction (right_ne_zero_of_mul hp)
      have f5 : p.2 = ⟨0, Finsupp.single b 1, 0, 0⟩ := by
        by_contra h'
        exact right_ne_zero_of_mul (left_ne_zero_of_mul hp) (by rw [W.p, mon_apply, if_neg fun h => h' h.1])
      rw [f5] at f2 f4
      have g1 := DFunLike.congr_fun f2 b
      have g2 := f4 b
      simp [hn] at g1 g2
      omega
    rw [W.p_mul_q_self, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc, show mon V a * W.ħ V = _ from e2] at e3
    change sgn V b b * (mon V a * W.q V b * W.p V b).1 n + (V.κ b : ℚ) * (_ * (mon V n).1 n) = 0 at e3
    rw [e4, mul_zero, zero_add, mon_apply, if_pos ⟨rfl, rn⟩, mul_one] at e3
    exact mul_ne_zero (Nat.cast_ne_zero.2 (V.κ_pos b).ne') (χ_ne_zero _) e3
  change (H * W.q V b).1 n - s * (W.q V b * H).1 n ≠ 0
  rw [h1, mul_zero, sub_zero, h2]
  exact mul_ne_zero hH h3

/-- The letter `q_o` as an element of `W₊`. -/
def WPPos.q (V : Vars O) (pol : Prop) (o : O) : WPPos V pol :=
  ⟨(V.dataP pol).basis ⟨Finsupp.single o 1, 0, 0, 0⟩, fun m hm => by
    classical
    rw [ProductData.basis_apply (D := V.dataP pol) (isReduced_single_q o)] at hm
    rw [(ite_ne_right_iff.1 hm).1]⟩

theorem WPPos.q_val (o : O) : (WPPos.q V pol o : WP V pol).1 = (W.q V o).1 := by
  classical
  funext n
  exact ((V.dataP pol).basis_apply (isReduced_single_q o) n).trans (V.data.basis_apply (isReduced_single_q o) n).symm

theorem WPPos.grade_q (o : O) : (WP.grade (WPPos.q V pol o : WP V pol)).1 = χ (V.mpar ⟨Finsupp.single o 1, 0, 0, 0⟩) • (W.q V o).1 := by
  classical
  funext n
  change χ (V.mpar n) * (WPPos.q V pol o : WP V pol).1 n = χ _ * (W.q V o).1 n
  rw [WPPos.q_val, W.q, mon_apply]
  split_ifs with h
  · rw [h.1]
  · rw [mul_zero, mul_zero]

/-- **`D q_b ≠ 0`** if the coefficient of `H` at a monomial `ħ⁻¹ q^N p_b T^A` is not `0` and `N` does not contain `b`. -/
theorem HbarHam.D_q_ne_zero (h : HbarHam (hbarPartW V)) (hs : V.AdmP pol (support h.H.1)) (hb : N b = 0) (hH : h.H.1 ⟨N, Finsupp.single b 1, -1, A⟩ ≠ 0) :
    ((h.toWP hs).D (WPPos.q V pol b)).1.1 ⟨N, 0, 0, A⟩ ≠ 0 := by
  have h1 := mul_q_sub_ne h.H hb hH (χ (V.mpar ⟨Finsupp.single b 1, 0, 0, 0⟩))
  have h2 : ((h.toWP hs).H * (WPPos.q V pol b : WP V pol)).1 = (h.H * W.q V b).1 := mul_val_congr (V.dataP pol) V.data rfl rfl (WPPos.q_val b)
  have h3 : (WP.grade (WPPos.q V pol b : WP V pol) * (h.toWP hs).H).1 = (χ (V.mpar ⟨Finsupp.single b 1, 0, 0, 0⟩) • W.q V b * h.H).1 := mul_val_congr (V.dataP pol) V.data rfl (WPPos.grade_q b) rfl
  rw [smul_mul_assoc] at h3
  have h4 : ((h.toWP hs).D (WPPos.q V pol b)).1.1 = (h.H * W.q V b - χ (V.mpar ⟨Finsupp.single b 1, 0, 0, 0⟩) • (W.q V b * h.H)).1 := by
    change ((h.toWP hs).H * (WPPos.q V pol b : WP V pol)).1 - (WP.grade (WPPos.q V pol b : WP V pol) * (h.toWP hs).H).1 = _
    rw [h2, h3]; rfl
  rw [h4]; exact h1

/-- An odd element has no monomials without letters. -/
theorem W.IsOdd.letters {H : W V} (h : W.IsOdd H) {m : Mon O} (hm : H.1 m ≠ 0) : m.q ≠ 0 ∨ m.p ≠ 0 := by
  by_contra h1
  rw [not_or, not_not, not_not] at h1
  have h2 : χ (V.mpar m) * H.1 m = -H.1 m := congrArg (fun f : W V => f.1 m) h
  rw [show V.mpar m = 0 by simp [Vars.mpar, h1.1, h1.2], χ_zero, one_mul] at h2
  exact hm (self_eq_neg.1 h2)

namespace HbarHam

variable (h : HbarHam (hbarPartWP V pol)) (hl : ∀ m, h.H.1 m ≠ 0 → m.q ≠ 0 ∧ m.p ≠ 0)
include hl

/-- **If each monomial of `H` contains a `q` and a `p`, then `D g` has no terms without letters.** -/
theorem D_apply_const (g : WPPos V pol) (k : ℤ) (A : ℝ) : (h.D g).1.1 ⟨0, 0, k, A⟩ = 0 := by
  have h1 : (h.H * g.1).1 ⟨0, 0, k, A⟩ = 0 := by
    by_contra hne
    obtain ⟨m, m', hm, -, hc⟩ := WP.exists_of_mul_ne hne
    obtain ⟨Z, e1, -, -, e4, -⟩ := Vars.exists_contraction hc
    refine (hl m hm).1 (Finsupp.ext fun o => ?_)
    have a1 := DFunLike.congr_fun e1 o
    have a2 := e4 o
    simp at a1 a2 ⊢
    omega
  have h2 : (WP.grade g.1 * h.H).1 ⟨0, 0, k, A⟩ = 0 := by
    by_contra hne
    obtain ⟨m, m', -, hm, hc⟩ := WP.exists_of_mul_ne hne
    obtain ⟨Z, -, e2, e3, -⟩ := Vars.exists_contraction hc
    refine (hl m' hm).2 (Finsupp.ext fun o => ?_)
    have a1 := DFunLike.congr_fun e2 o
    have a2 := e3 o
    simp at a1 a2 ⊢
    omega
  change (h.H * g.1).1 _ - (WP.grade g.1 * h.H).1 _ = 0
  rw [h1, h2, sub_zero]

omit hl in
/-- The coefficients of the scalars. -/
theorem _root_.SFT.Weyl.scalar_apply (r : HbarT) (g : ℕ) (A : ℝ) : ((hbarPartWP V pol).scalar r).1.1 ⟨0, 0, g, A⟩ = r.coeff (g, A) := by
  classical
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; rfl
  | add r s hr hs =>
    rw [map_add]
    change ((hbarPartWP V pol).scalar r).1.1 _ + ((hbarPartWP V pol).scalar s).1.1 _ = _
    rw [hr, hs]; rfl
  | single x a =>
    rw [HbarPart.scalar_single]
    change a * ((V.dataP pol).basis ⟨0, 0, (x.1 : ℤ), x.2⟩).1 ⟨0, 0, g, A⟩ = _
    rw [ProductData.basis_apply (D := V.dataP pol) (red_hT _ _), AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hx : x = (g, A)
    · subst hx; simp
    · rw [if_neg hx, if_neg, mul_zero]
      intro h'
      apply hx
      have h1 := congrArg Mon.h h'
      have h2 := congrArg Mon.A h'
      exact Prod.ext (Int.ofNat.inj h1.symm) h2.symm

/-- **If each monomial of `H` contains a `q` and a `p`, then the polynomials in `ħ` with real powers of `T` embed into the homology.** -/
theorem injective_algebraMap : Injective (algebraMap HbarT h.hbarHomology) := (injective_iff_map_eq_zero _).2 fun r hr => by
  obtain ⟨g, hg⟩ := h.cls_eq_zero.1 (show h.cls ⟨(hbarPartWP V pol).scalar r, h.D_scalar r⟩ = 0 from hr)
  refine AddMonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  rw [← scalar_apply (V := V) (pol := pol) r x.1 x.2, ← show h.D g = (hbarPartWP V pol).scalar r from hg]
  exact h.D_apply_const hl g _ _

/-- **`1` is not exact** if each monomial of `H` contains a `q` and a `p`. -/
theorem nontrivial_homology : Nontrivial h.hbarHomology := (h.injective_algebraMap hl).nontrivial

end HbarHam

end SFT.Weyl

/-! ## 2. The case `dλ = 0` -/

open Set Function
open scoped Manifold ContDiff MatrixGroups
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

namespace SFT

open Building ChartData NodedSurface SFT.Perturbation SFT.Orientation StrongPolyfoldBundle Polyfold.SBLocalization

section Closed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

/-- **The sums of the periods at the lower and at the upper ends of a building are equal**, if `dλ = 0`. -/
theorem Building.totalPeriod_neg_eq (hl : dForm H.lam = 0) (α : Building H 3 (δ.δ 0).δ) : totalPeriod α.inv.2.1 = totalPeriod α.inv.2.2 := by
  have h1 := α.isBuilding.integral_dlam_eq le_rfl (δ.δ 0).pos isClopen_univ
  rw [inter_univ, inter_univ, α.isBuilding.totalPeriod_posAll_sub] at h1
  have h2 : (univ : Set α.dom.S).indicator (pullOm (dForm H.lam) α.data.u) = fun _ => 0 := by
    funext x
    rw [indicator_univ, hl]
    ext a b
    exact (pullOm_apply _ _).trans rfl
  rw [h2] at h1
  exact (sub_eq_zero.1 (h1.symm.trans (surfaceIntegral_zero (X := α.dom.conn)))).symm

/-- The monomials of the holomorphic buildings satisfy `T(N) = T(P)`, if `dλ = 0`. -/
theorem act_eq_of_mem_holMons (hl : dForm H.lam = 0) (hN : H.IsNondegenerate) (par : orbits H → ZMod 2) {m : Weyl.Mon (Good H)} (hm : m ∈ holMons δ) : (vars hN par).act m.q = (vars hN par).act m.p := by
  obtain ⟨γ, -, h⟩ := maxHeight_ne_zero_iff.1 hm
  have h1 := γ.totalPeriod_neg_eq hl
  rw [h] at h1
  change totalPeriod (ends m.q) = totalPeriod (ends m.p) at h1
  rwa [totalPeriod_ends hN par, totalPeriod_ends hN par] at h1

variable [Nonempty Q] (hl : dForm H.lam = 0) (hn : 2 ≤ n) (hN : H.IsNondegenerate) {R : CRRep δ} (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
  {𝒟 : BClass H → ClassData δ} (h : PerturbationData R 𝒟) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α)
  (S : CountSigns R (unionU 𝒟) (unionΛ 𝒟) (czParity J) 𝔉.basePoint)
include hl

/-- **Each monomial of the Hamiltonian contains a `q` and a `p`**, if `dλ = 0`. -/
theorem hamiltonian_letters {m : Weyl.Mon (Good H)}
    (hm : ((S.rigidCount (h.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec).1 m ≠ 0) : m.q ≠ 0 ∧ m.p ≠ 0 := by
  have h1 : m ∈ holMons δ := RigidCount.mem_holMons_of_ne _ hN dec (fun α d hd => by
    classical
    have h2 : IsRigid R (unionU 𝒟) (unionΛ 𝒟) α := by_contra fun h2 => hd (if_neg h2)
    exact (h.consistent hn hR).maxHeight_ne_zero α h2.1.1.1 h2.1.1.2) hm
  have h2 := act_eq_of_mem_holMons hl hN (czParity J) h1
  have h0 : (vars hN (czParity J)).act 0 = 0 := by simp [Weyl.Vars.act]
  have h3 := (RigidCount.isOdd_hamiltonian _ hN dec).letters hm
  constructor
  · intro hq
    rw [hq, h0] at h2
    exact (Weyl.Vars.act_pos (h3.resolve_left (not_not.2 hq))).ne h2
  · intro hp
    rw [hp, h0] at h2
    exact (Weyl.Vars.act_pos (h3.resolve_right (not_not.2 hp))).ne' h2

variable {pol : Prop} (b : BoundaryIdentity hN (S.rigidCount (h.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)))
  (k : (vars hN (czParity J)).AdmP pol (support ((S.rigidCount (h.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec).1))

/-- **The scalars embed into the homology**, if `dλ = 0`: the polynomials in `ħ` with real powers of `T`, for every perturbation which comes from the induction. -/
theorem injective_algebraMap_hbarHomology :
    Injective (algebraMap Weyl.HbarT (((S.rigidCount (h.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hbarHam hN dec (RigidCount.hamiltonian_mul_self _ hN b dec)).toWP k).hbarHomology) :=
  Weyl.HbarHam.injective_algebraMap _ fun _ hm => hamiltonian_letters hl hn hN hR h dec S hm

/-- **The homology is not zero**, if `dλ = 0`: the element `1` is not exact. -/
theorem nontrivial_hbarHomology :
    Nontrivial (((S.rigidCount (h.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hbarHam hN dec (RigidCount.hamiltonian_mul_self _ hN b dec)).toWP k).hbarHomology :=
  Weyl.HbarHam.nontrivial_homology _ fun _ hm => hamiltonian_letters hl hn hN hR h dec S hm

end Closed

/-! ## 3. The mapping torus of `(1 1; 3 4)` -/

section Example

variable (e : EigenBasis mat1134) {P₀ P₁ P₂ : orbits (mappingTorusSH mat1134)} {δ : WeightSequence e.mappingTorusJ} {R : CRRep δ} (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
  {𝒟 : BClass (mappingTorusSH mat1134) → ClassData δ} (h : PerturbationData R 𝒟) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (dec : ∀ α : Building (mappingTorusSH mat1134) 3 (δ.δ 0).δ, Deco 𝔉.basePoint α)
  (S : CountSigns R (unionU 𝒟) (unionΛ 𝒟) (czParity e.mappingTorusJ) 𝔉.basePoint) (hS : S.sgn = signOf (repOr le_rfl hR 𝔉)) {pol : Prop}
  (b : BoundaryIdentity e.isNondegenerate (S.rigidCount (h.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)))
  (k : (vars e.isNondegenerate (czParity e.mappingTorusJ)).AdmP pol (support ((S.rigidCount (h.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)).hamiltonian e.isNondegenerate dec).1))
include hS

omit hS in
/-- The monomial `ħ⁻¹ q_{P₀} q_{P₁} p_{P₂} T^{1/21}` does not contain `q_{P₂}`, since `P₂` has another period. -/
theorem pantsMon_q_apply (h₀ : IsLineOrbit P₀ 1 0 0) (h₁ : IsLineOrbit P₁ 1 (1 / 3) 0) (h₂ : IsLineOrbit P₂ 2 (2 / 21) (1 / 7)) : (pantsMon e P₀ P₁ P₂).q (e.good P₂) = 0 := by
  classical
  have ne : ∀ {P : orbits (mappingTorusSH mat1134)} {x y : ℝ}, IsLineOrbit P 1 x y → e.good P ≠ e.good P₂ := fun {P x y} hP h' => by
    have h3 : P = P₂ := congrArg (fun g : Good _ => g.1) h'
    have h4 : P.1.T = P₂.1.T := by rw [h3]
    rw [hP.1, h₂.1] at h4; norm_num at h4
  simp [pantsMon, Finsupp.single_eq_of_ne (ne h₀).symm, Finsupp.single_eq_of_ne (ne h₁).symm]

/-- The coefficient of the Hamiltonian at `ħ⁻¹ q_{P₀} q_{P₁} p_{P₂} T^{1/21}` is not `0`. -/
theorem hamiltonian_pantsMon_ne_zero (h₀ : IsLineOrbit P₀ 1 0 0) (h₁ : IsLineOrbit P₁ 1 (1 / 3) 0) (h₂ : IsLineOrbit P₂ 2 (2 / 21) (1 / 7)) :
    ((S.rigidCount (h.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)).hamiltonian e.isNondegenerate dec).1 (pantsMon e P₀ P₁ P₂) ≠ 0 := fun h' =>
  (hamiltonian_pantsMon e h₀ h₁ h₂ R hR 𝒟 h 𝔉 dec S hS).elim (fun h => one_ne_zero (h.symm.trans h')) fun h => neg_ne_zero.2 one_ne_zero (h.symm.trans h')

/-- **The coefficient of `D q_{P₂}` at `q_{P₀} q_{P₁} T^{1/21}` is not `0`**, for every weight sequence, every representative of `∂̄_J̃`, all frames and every perturbation which comes from the induction. -/
theorem D_q_apply_ne_zero (h₀ : IsLineOrbit P₀ 1 0 0) (h₁ : IsLineOrbit P₁ 1 (1 / 3) 0) (h₂ : IsLineOrbit P₂ 2 (2 / 21) (1 / 7)) :
    ((((S.rigidCount (h.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)).hbarHam e.isNondegenerate dec (RigidCount.hamiltonian_mul_self _ e.isNondegenerate b dec)).toWP k).D (Weyl.WPPos.q _ pol (e.good P₂))).1.1 ⟨(pantsMon e P₀ P₁ P₂).q, 0, 0, 1 / 21⟩ ≠ 0 :=
  Weyl.HbarHam.D_q_ne_zero _ k (pantsMon_q_apply e h₀ h₁ h₂) (hamiltonian_pantsMon_ne_zero e hR h dec S hS h₀ h₁ h₂)

/-- **`D q_{P₂} ≠ 0`** for the orbit `P₂` of period `2` through `(2/21, 1/7)`. -/
theorem D_q_ne_zero (h₂ : IsLineOrbit P₂ 2 (2 / 21) (1 / 7)) :
    (((S.rigidCount (h.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)).hbarHam e.isNondegenerate dec (RigidCount.hamiltonian_mul_self _ e.isNondegenerate b dec)).toWP k).D (Weyl.WPPos.q _ pol (e.good P₂)) ≠ 0 := fun h0 =>
  lineOrbits_mat1134.1.exists.elim fun _ h₀ => lineOrbits_mat1134.2.1.exists.elim fun _ h₁ =>
    D_q_apply_ne_zero e hR h dec S hS b k h₀ h₁ h₂ (congrArg (fun f : Weyl.WPPos _ pol => f.1.1 _) h0)

/-- **There is a cocycle in `W₊` which is not `0` and whose class is `0`**: the element `D q_{P₂}`. -/
theorem exists_ne_zero_cls_eq_zero :
    ∃ z : (((S.rigidCount (h.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)).hbarHam e.isNondegenerate dec (RigidCount.hamiltonian_mul_self _ e.isNondegenerate b dec)).toWP k).oddDer.cocycles, z ≠ 0 ∧ (((S.rigidCount (h.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)).hbarHam e.isNondegenerate dec (RigidCount.hamiltonian_mul_self _ e.isNondegenerate b dec)).toWP k).cls z = 0 :=
  lineOrbits_mat1134.2.2.1.exists.elim fun P₂ h₂ =>
    ⟨⟨_, Weyl.HbarHam.D_D _ (Weyl.WPPos.q _ pol (e.good P₂))⟩, fun h0 => D_q_ne_zero e hR h dec S hS b k h₂ (congrArg Subtype.val h0), (Weyl.HbarHam.cls_eq_zero _).2 ⟨_, rfl⟩⟩

omit hS in
/-- **The homology for the mapping torus of `(1 1; 3 4)`.** For every weight sequence, every representative of `∂̄_J̃`, all frames and every perturbation which comes from the induction, the signs `S` of the orientations `repOr`, the boundary identity and the condition on the support exist. The differential on `W₊ = WPPos V False` is not zero, and the homology ring is not zero; it contains the polynomials in `ħ` with real powers of `T`. -/
theorem exists_hamiltonian_homology :
    ∃ S : CountSigns R (unionU 𝒟) (unionΛ 𝒟) (czParity e.mappingTorusJ) 𝔉.basePoint, S.sgn = signOf (repOr le_rfl hR 𝔉) ∧
      ∃ (b : BoundaryIdentity e.isNondegenerate (S.rigidCount (h.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)))
        (k : (vars e.isNondegenerate (czParity e.mappingTorusJ)).AdmP False (support ((S.rigidCount (h.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)).hamiltonian e.isNondegenerate dec).1)),
        (((S.rigidCount (h.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)).hbarHam e.isNondegenerate dec (RigidCount.hamiltonian_mul_self _ e.isNondegenerate b dec)).toWP k).D ≠ 0 ∧ Injective (algebraMap Weyl.HbarT (((S.rigidCount (h.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)).hbarHam e.isNondegenerate dec (RigidCount.hamiltonian_mul_self _ e.isNondegenerate b dec)).toWP k).hbarHomology) ∧ Nontrivial (((S.rigidCount (h.consistent le_rfl hR) le_rfl hR (isTameFredholm_rep le_rfl hR).1 (moduliCompact le_rfl δ) e.isNondegenerate (indOdd_czParity le_rfl hR)).hbarHam e.isNondegenerate dec (RigidCount.hamiltonian_mul_self _ e.isNondegenerate b dec)).toWP k).hbarHomology :=
  (e.exists_paperHomologyEquiv δ R hR 𝒟 𝒟 h h 𝔉 dec).elim fun S h₁ => h₁.elim fun _ h₂ => h₂.2.2.elim fun b h₃ => h₃.elim fun _ h₄ => h₄.elim fun k _ =>
    ⟨S, h₂.1, b, k, fun h0 => lineOrbits_mat1134.2.2.1.exists.elim fun _ h₅ => D_q_ne_zero e hR h dec S h₂.1 b k h₅ (DFunLike.congr_fun h0 _),
      injective_algebraMap_hbarHomology (dForm_lam _) le_rfl e.isNondegenerate hR h dec S b k, nontrivial_hbarHomology (dForm_lam _) le_rfl e.isNondegenerate hR h dec S b k⟩

end Example

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["hamiltonian_letters", "injective_algebraMap_hbarHomology", "nontrivial_hbarHomology", "hamiltonian_pantsMon_ne_zero", "D_q_apply_ne_zero", "D_q_ne_zero", "exists_ne_zero_cls_eq_zero", "exists_hamiltonian_homology"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
