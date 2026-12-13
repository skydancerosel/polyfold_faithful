import GWMemoir.NTFormDef
import GWMemoir.P1NCLRep

/-!
# The linearized Cauchy–Riemann operator along the centre of a nodal chart on a tree, on blocks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.23 (p. 118), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, at a normalized centre
`c : NTCentre T` on a tree of round spheres with the data `C : NTChart T c`; the generalization of
`GWMemoir.P1NCLOp` and `GWMemoir.P1NCLRep` §§1–4 from `twoSpheres` to trees.

## The rows

The cut-off is `χ = ∑ⱼ χ₄ⱼ` (`ntSumCut T (21/25) (43/50)`, adapted to all necks by `ntSum4_for`,
`1 − χ = κ`).

* **Disc rows.**  `(R v)_{i,d,k} = ε_i⁻¹ (∂_d v_{i,k} − (Z v)_{i,d,k})`, `D v = ½ (R v + P R v)`,
  `P` the twist by `J_{c(z_i)}` and `j` (`aP`).  The zeroth-order term `∂_d β · c_{i,k}` is
  `χ² ∂_d β · c + (1 − χ²) ∂_d β · c`: the first piece is the zeroth-order term `zBlockNL` of the
  constant map applied to `Θ⁻ v = ntThDown` (the blocks of `χ Γ⁻¹ η`) and multiplied by the
  matrix `ntCoefUp` of `χ Γ`; the second is read from the disc blocks with functions `ρ_j`,
  `∑ ρ_j = 1 − χ²`, supported in the discs (`NTLData`).
* **Neck rows.**  The neck rows `neckRowNL` of the constant map with `J₀ = p1ncJ0`, applied to
  `Θ⁻ v`.

## Main results

* `NTLData C`, **`nt_nonempty_ldata`**; **`ntOp C N n`**, **`toBase_ntOp`**;
* `ntDB C N`: the operator as an sc-operator from the blocks to the fibre blocks;
* `ntZu_rep`, `ntZp_rep`, **`ntR_rep`**: `(R v)_{i,d,k} = β · ε_i⁻¹ ∂_d c_{i,k}` on the blocks
  `v` of a continuous section `η` along `c.fold`;
* **`ntOp_disc_rep`**, **`ntOp_neck_rep`**: the disc and neck rows on the blocks of a section.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The data -/

section Data

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- `1 − χ² = κ (1 + χ)` for `χ = ∑ⱼ χ₄ⱼ`. -/
lemma nt_one_sub_sq (y : T.X.S) :
    1 - ntSumCut T (21 / 25) (43 / 50) y ^ 2 =
      ntKap T y * (1 + ntSumCut T (21 / 25) (43 / 50) y) := by
  rw [ntKap]; ring

/-- The support of `1 − χ²` lies in the discs of `A`. -/
lemma nt_tsupport_one_sub_sq {x : T.X.S}
    (hx : x ∈ tsupport fun y => 1 - ntSumCut T (21 / 25) (43 / 50) y ^ 2) :
    ∃ i, x ∈ discSet (C.A.center i) (C.A.ε i) := by
  have e : (fun y => 1 - ntSumCut T (21 / 25) (43 / 50) y ^ 2) =
      fun y => ntKap T y * (1 + ntSumCut T (21 / 25) (43 / 50) y) := funext nt_one_sub_sq
  rw [e] at hx
  exact ntKap_tsupport C (tsupport_mul_subset_left hx)

/-- **The data of the operator along `c.fold`**: functions `ρ_j` supported in the discs with
`∑ ρ_j = 1 − χ²`, `χ = ∑ⱼ χ₄ⱼ`, and the changes of disc charts on their pieces. -/
structure NTLData where
  ρ : Fin C.A.nd → C^∞⟮𝓘(ℝ, E2), T.X.S; 𝓘(ℝ), ℝ⟯
  hρ : ∀ j, tsupport (ρ j) ⊆ discSet (C.A.center j) (C.A.ε j)
  sum_ρ : ∀ y, ∑ j, ρ j y = 1 - ntSumCut T (21 / 25) (43 / 50) y ^ 2
  D : Fin C.A.nd → Fin C.A.nd → ChartChange
  hDK : ∀ i j, (D i j).K = pieceK (ρ j) (C.A.center i) (C.A.ε i)
  hDψ : ∀ i j, ∀ p ∈ (D i j).K,
    (D i j).ψ p = dtrans (C.A.center i) (C.A.ε i) (C.A.center j) (C.A.ε j) p

/-- **The data exist.** -/
theorem nt_nonempty_ldata : Nonempty (NTLData C) := by
  set χ := ntSumCut T (21 / 25) (43 / 50) with hχ
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2)
    (isClosed_tsupport fun x => 1 - χ x ^ 2)
    (fun j : Fin C.A.nd => discSet (C.A.center j) (C.A.ε j)) (fun j => isOpen_discSet _ _)
    (fun x hx => mem_iUnion.2 (nt_tsupport_one_sub_sq C hx))
  have hcut : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (fun x => 1 - χ x ^ 2) := by
    have h : ContDiff ℝ ∞ fun t : ℝ => 1 - t ^ 2 := by fun_prop
    exact h.contMDiff.comp (ntSumCut_contMDiff _ _)
  set ρf : Fin C.A.nd → T.X.S → ℝ := fun j x => (1 - χ x ^ 2) * ρ j x with hρfdef
  have hsm : ∀ j, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (ρf j) := fun j => hcut.mul (ρ j).contMDiff
  have hρf : ∀ j, tsupport (ρf j) ⊆ discSet (C.A.center j) (C.A.ε j) := fun j =>
    (tsupport_mul_subset_right).trans (hρ j)
  have hsum : ∀ x, ∑ j, ρf j x = 1 - χ x ^ 2 := fun x => by
    simp only [hρfdef]
    rw [← Finset.mul_sum]
    by_cases hx : x ∈ tsupport fun x => 1 - χ x ^ 2
    · have h := ρ.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at h
      rw [h, mul_one]
    · have h : 1 - χ x ^ 2 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun x => 1 - χ x ^ 2) hx
      rw [h, zero_mul]
  choose D hDK hDψ using fun (i j : Fin C.A.nd) =>
    exists_chartChange T.chartsOnto (ρ := ρf j) (z := C.A.center i) (C.A.ε_pos i).ne'
      (C.A.ε_pos j).ne' (hρf j)
  exact ⟨⟨fun j => ⟨ρf j, hsm j⟩, hρf, hsum, D, hDK, hDψ⟩⟩

end Data

/-! ## 2. The operator on level `n` -/

section Op

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (N : NTLData C)

/-- The coefficient `∂_d β · (ρ_j ∘ z_i)/(β ∘ ψ_{ij}) · e_k*(Γ_{c(z_j) → c(z_i)} e_l)` of the
piece of the zeroth-order term carried by the discs. -/
def ntZCoef (o : Ix C.A) (t : SIx C.A) (p : ℝ × ℝ) : ℝ :=
  coefZ o.2.1 (N.ρ t.1) (C.A.center o.1) (C.A.ε o.1) (C.A.center t.1) (C.A.ε t.1) p *
    qMat c.fold (C.A.center o.1) (C.A.ε o.1) (C.A.center t.1) o.2.2 t.2 p

lemma tsupport_ntZCoef (o : Ix C.A) (t : SIx C.A) :
    tsupport (ntZCoef C N o t) ⊆ (N.D o.1 t.1).K := by
  rw [N.hDK]
  exact tsupport_mul_subset_left.trans (tsupport_coefZ_sub T.chartsOnto _ _ _ _ _ _)

lemma contDiff_ntZCoef (o : Ix C.A) (t : SIx C.A) : ContDiff ℝ ∞ (ntZCoef C N o t) := by
  refine contDiff_mul_of_compact
    (contDiff_coefZ T.chartsOnto o.2.1 (N.ρ t.1) _ _ _ _ (N.hρ t.1))
    (fun p hp => image_eq_zero_of_notMem_tsupport fun h =>
      hp (tsupport_coefZ_sub T.chartsOnto _ _ _ _ _ _ h))
    (isCompact_pieceK T.chartsOnto _ _ _).isClosed
    (isOpen_qDom T.chartsOnto c.contMDiff_fold _ _ _) (fun p hp => ?_)
    (contDiffOn_qMat T.chartsOnto c.contMDiff_fold _ _ _ _ _)
  exact ⟨nt_discsInCharts C o.1 p (closedDisc_sub_KP hp.1),
    mem_source_of_mem_discSet C.ntAtlas t.1 (N.hρ t.1 hp.2)⟩

/-- The piece `(1 − χ²) ∂_d β · c_{i,k}` of the zeroth-order term, read from the disc blocks. -/
def ntZp (n : ℕ) (o : Ix C.A) :
    (blocks C.A C.δ C.h0 C.hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg C.δ C.h0 C.hmono n) :=
  ∑ t : SIx C.A, ((N.D o.1 t.1).op (2 + n) (Neck.δ_nonneg C.δ C.h0 C.hmono n)
      (contDiff_ntZCoef C N o t) (tsupport_ntZCoef C N o t)
      (Neck.δ_nonneg C.δ C.h0 C.hmono n)).comp
        ((incl32L C.δ C.h0 C.hmono n).comp (secProjL C.δ C.h0 C.hmono n t))

/-- The piece `χ² ∂_d β · c_{i,k}` of the zeroth-order term: the zeroth-order term of the
constant map applied to `Θ⁻ v`, multiplied by the matrix of `χ Γ` along the disc. -/
def ntZu (n : ℕ) (o : Ix C.A) :
    (blocks C.A C.δ C.h0 C.hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg C.δ C.h0 C.hmono n) :=
  (∑ l, (idCC.op (2 + n) (Neck.δ_nonneg C.δ C.h0 C.hmono n)
      (contDiff_ntCoefUp (ntSum4_for C) o.1 o.2.2 l)
      (tsupport_ntCoefUp (C := C) (χ := ntSumCut T (21 / 25) (43 / 50)) o.1 o.2.2 l)
      (Neck.δ_nonneg C.δ C.h0 C.hmono n)).comp
        (zBlockNL T.chartsOnto C.G C.δ C.h0 C.hmono n (o.1, o.2.1, l))).comp
    (ntThDown C (ntSum4_for C) n)

/-- **The disc block `(i, d, k)` of `R`**: `ε_i⁻¹ (∂_d v_{i,k} − (Z v)_{i,d,k})`. -/
def ntR (n : ℕ) (o : Ix C.A) :
    (blocks C.A C.δ C.h0 C.hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg C.δ C.h0 C.hmono n) :=
  (C.A.ε o.1)⁻¹ • ((dHL C.δ C.h0 C.hmono n o.2.1).comp (secProjL C.δ C.h0 C.hmono n (o.1, o.2.2)) -
    (ntZu C n o + ntZp C N n o))

/-- `R` on the disc blocks, `0` on the neck blocks. -/
def ntROp (n : ℕ) : (blocks C.A C.δ C.h0 C.hmono) n →L[ℝ] (fibreBlocks C.A C.δ C.h0 C.hmono) n :=
  (ContinuousLinearMap.pi fun o => ntR C N n o).prod 0

/-- `jStd` in the chart of `S²` at `c` of the centre of the disc `i` (a constant). -/
def ntJd (i : Fin C.A.nd) : E2 →L[ℝ] E2 := s2J jStd (c.fold (C.A.center i)) 0

/-- The coefficients of the twist by `J_{c(z_i)}` and `j` in the disc `i`. -/
def ntPCoef (o : Ix C.A) (t : Fin 2 × Fin (Module.finrank ℝ E2)) : ℝ × ℝ → ℝ :=
  aP (ntJd C o.1) (C.A.center o.1) (C.A.ε o.1) o.2.1 t.1 o.2.2 t.2

lemma contDiff_ntPCoef (o : Ix C.A) (t : Fin 2 × Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (ntPCoef C o t) := contDiff_aP T.chartsOnto _ _ _ _ _ _ _

lemma tsupport_ntPCoef (o : Ix C.A) (t : Fin 2 × Fin (Module.finrank ℝ E2)) :
    tsupport (ntPCoef C o t) ⊆ idCC.K := tsupport_aP _ _ _ _ _ _ _

/-- The twist `P` on the fibre blocks of level `n`. -/
def ntP (n : ℕ) :
    (fibreBlocks C.A C.δ C.h0 C.hmono) n →L[ℝ] (fibreBlocks C.A C.δ C.h0 C.hmono) n :=
  fOp C.δ C.h0 C.hmono (fun _ _ => idCC) (ntPCoef C) (contDiff_ntPCoef C) (tsupport_ntPCoef C)
    (srcP C.A) n

/-- `½ (R + P R)`, whose disc blocks are the disc rows of the operator. -/
def ntDisc (n : ℕ) : (blocks C.A C.δ C.h0 C.hmono) n →L[ℝ] (fibreBlocks C.A C.δ C.h0 C.hmono) n :=
  (1 / 2 : ℝ) • (ntROp C N n + (ntP C n).comp (ntROp C N n))

/-- **The neck row `(j, k)`**: the neck row of the constant map `e₂` applied to `Θ⁻ v`. -/
def ntNeck (n : ℕ) (jk : Fin C.A.nn × Fin (Module.finrank ℝ E2)) :
    (blocks C.A C.δ C.h0 C.hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg C.δ C.h0 C.hmono n) :=
  (neckRowNL C.G C.δ C.h0 C.hmono n p1ncJ0 jk).comp (ntThDown C (ntSum4_for C) n)

/-- **The linearized Cauchy–Riemann operator along `c.fold` on the blocks of level `n`**,
`H^{3+n,δ_n} → H^{2+n,δ_n}`: the disc rows `½ (R + P R)` and the neck rows `ntNeck`. -/
def ntOp (n : ℕ) : (blocks C.A C.δ C.h0 C.hmono) n →L[ℝ] (fibreBlocks C.A C.δ C.h0 C.hmono) n :=
  ((ContinuousLinearMap.fst ℝ _ _).comp (ntDisc C N n)).prod
    (ContinuousLinearMap.pi fun jk => ntNeck C n jk)

/-! ### Agreement of the levels -/

variable (n : ℕ)

lemma nt_valEqB_comp_down {k l : ℕ} {d e : ℝ} {hd : 0 ≤ d} {he : 0 ≤ e}
    {S : (blocks C.A C.δ C.h0 C.hmono) n →L[ℝ] H k hd}
    {S0 : (blocks C.A C.δ C.h0 C.hmono) 0 →L[ℝ] H l he} (h : ValEqB n S S0) :
    ValEqB n (S.comp (ntThDown C (ntSum4_for C) n)) (S0.comp (ntThDown C (ntSum4_for C) 0)) :=
  fun v => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h, toBase_ntThDown]

lemma nt_valEqB_of {k l l' : ℕ} {d e e' : ℝ} {hd : 0 ≤ d} {he : 0 ≤ e} {he' : 0 ≤ e'}
    {S : (blocks C.A C.δ C.h0 C.hmono) n →L[ℝ] H k hd}
    {S0 : (blocks C.A C.δ C.h0 C.hmono) 0 →L[ℝ] H l he}
    {S0' : (blocks C.A C.δ C.h0 C.hmono) 0 →L[ℝ] H l' he'}
    (h : ValEqB n S S0') (h' : ValEqB 0 S0 S0') : ValEqB n S S0 :=
  fun v => (h v).trans (h' ((blocks C.A C.δ C.h0 C.hmono).toBase n v)).symm

lemma nt_valEqB_secProj (ik : Fin C.A.nd × Fin (Module.finrank ℝ E2)) :
    ValEqB n (secProjL C.δ C.h0 C.hmono n ik) (secProjL (A := C.A) C.δ C.h0 C.hmono 0 ik) :=
  nt_valEqB_of C n (valEqB_secProjL C.δ C.h0 C.hmono n ik)
    (valEqB_secProjL C.δ C.h0 C.hmono 0 ik)

lemma nt_valEqB_Zp (o : Ix C.A) : ValEqB n (ntZp C N n o) (ntZp C N 0 o) :=
  ValEqB.sum _ fun t => (valEq_op _ _ _).compB
    ((p1ncl_valEq_of (valEq_incl32L C.δ C.h0 C.hmono n) (valEq_incl32L C.δ C.h0 C.hmono 0)).compB
      (nt_valEqB_secProj C n t))

lemma nt_valEqB_Zu (o : Ix C.A) : ValEqB n (ntZu C n o) (ntZu C 0 o) :=
  nt_valEqB_comp_down C n (ValEqB.sum _ fun _ => (valEq_op _ _ _).compB
    (nt_valEqB_of C n
      (valEqB_zBlockNL T.chartsOnto C.G C.δ C.h0 C.hmono n _)
      (valEqB_zBlockNL T.chartsOnto C.G C.δ C.h0 C.hmono 0 _)))

lemma nt_valEqB_R (o : Ix C.A) : ValEqB n (ntR C N n o) (ntR C N 0 o) :=
  (((p1ncl_valEq_of (valEq_dHL C.δ C.h0 C.hmono n o.2.1)
    (valEq_dHL C.δ C.h0 C.hmono 0 o.2.1)).compB (nt_valEqB_secProj C n _)).sub
      ((nt_valEqB_Zu C n o).add (nt_valEqB_Zp C N n o))).smul _

lemma toBase_ntROp (v : (blocks C.A C.δ C.h0 C.hmono) n) :
    (fibreBlocks C.A C.δ C.h0 C.hmono).toBase n (ntROp C N n v) =
      ntROp C N 0 ((blocks C.A C.δ C.h0 C.hmono).toBase n v) := by
  refine fibre_ext_val C.δ C.h0 C.hmono (fun o => ?_) (fun jk => ?_)
  · rw [fibre_toBase_fst]
    exact nt_valEqB_R C N n o v
  · rw [val_fibreNeck_toBase]
    exact (map_zero (valCLM (2 + n) (Neck.δ_nonneg C.δ C.h0 C.hmono n))).trans
      (map_zero (valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0))).symm

lemma toBase_ntDisc (v : (blocks C.A C.δ C.h0 C.hmono) n) :
    (fibreBlocks C.A C.δ C.h0 C.hmono).toBase n (ntDisc C N n v) =
      ntDisc C N 0 ((blocks C.A C.δ C.h0 C.hmono).toBase n v) := by
  have e : ntDisc C N n v = (1 / 2 : ℝ) • (ntROp C N n v + ntP C n (ntROp C N n v)) := rfl
  have e0 : ntDisc C N 0 ((blocks C.A C.δ C.h0 C.hmono).toBase n v) =
      (1 / 2 : ℝ) • (ntROp C N 0 ((blocks C.A C.δ C.h0 C.hmono).toBase n v) +
      ntP C 0 (ntROp C N 0 ((blocks C.A C.δ C.h0 C.hmono).toBase n v))) := rfl
  have h1 := toBase_fOpN C.δ C.h0 C.hmono n (D := fun _ _ => idCC) (a := ntPCoef C)
    (contDiff_ntPCoef C) (tsupport_ntPCoef C) (srcP C.A) (ntROp C N n v)
  rw [e, e0, map_smul, map_add, ← toBase_ntROp]
  exact congrArg (fun y => (1 / 2 : ℝ) • (_ + y)) h1

lemma nt_valEqB_neck (jk : Fin C.A.nn × Fin (Module.finrank ℝ E2)) :
    ValEqB n (ntNeck C n jk) (ntNeck C 0 jk) :=
  nt_valEqB_comp_down C n
    (nt_valEqB_of C n (valEqB_neckRowNL C.G C.δ C.h0 C.hmono n p1ncJ0 jk)
      (valEqB_neckRowNL C.G C.δ C.h0 C.hmono 0 p1ncJ0 jk))

/-- **The operator on level `n` agrees with the operator on level `0` along the inclusions.** -/
theorem toBase_ntOp (v : (blocks C.A C.δ C.h0 C.hmono) n) :
    (fibreBlocks C.A C.δ C.h0 C.hmono).toBase n (ntOp C N n v) =
      ntOp C N 0 ((blocks C.A C.δ C.h0 C.hmono).toBase n v) := by
  refine fibre_ext_val C.δ C.h0 C.hmono (fun o => ?_) (fun jk => ?_)
  · rw [fibre_toBase_fst]
    have h := congrArg (fun y : (fibreBlocks C.A C.δ C.h0 C.hmono) 0 => H.val (y.1 o))
      (toBase_ntDisc C N n v)
    rw [fibre_toBase_fst] at h
    exact h
  · rw [val_fibreNeck_toBase]
    exact nt_valEqB_neck C n jk v

/-- **The operator as an sc-operator** from the blocks of the sections to the fibre blocks at
`c.fold`. -/
def ntDB : ScOperator (blocks C.A C.δ C.h0 C.hmono) (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) where
  lvl m := ntOp C N m
  incl_comm m x := by
    apply (fibreBlocks C.A C.δ C.h0 C.hmono).toBase_injective m
    have h1 := toBase_ntOp C N (m + 1) x
    have h2 := toBase_ntOp C N m ((blocks C.A C.δ C.h0 C.hmono).incl m x)
    exact h1.trans h2.symm

end Op

/-! ## 3. The rows on the blocks of a section -/

section Rep

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (N : NTLData C)
  {η : Section E2 T.X} {v : (blocks C.A C.δ C.h0 C.hmono) 0}

local notation "χ₄" => ntSumCut T (21 / 25) (43 / 50)

/-- The matrix of `χ Γ` along the disc `i` applied to the coordinates of `ζ`. -/
lemma nt_up_sum (ζ : Section E2 T.X) (i : Fin C.A.nd) (k : Fin (Module.finrank ℝ E2))
    (p : ℝ × ℝ) :
    ∑ l, ntCoefUp C χ₄ i k l p * crd l (ζ (T.X.discPt (C.A.center i) (C.A.ε i) p)) =
      chiP p * cU C.ntAtlas i k (ntUp c χ₄ ζ) p := by
  have hB : cU C.ntAtlas i k (ntUp c χ₄ ζ) p =
      crd k (tangentCoordChange 𝓘(ℝ, E2) (c.fold (T.X.discPt (C.A.center i) (C.A.ε i) p))
        (c.fold (C.A.center i)) (c.fold (T.X.discPt (C.A.center i) (C.A.ε i) p))
        (χ₄ (T.X.discPt (C.A.center i) (C.A.ε i) p) •
          ntGam c (T.X.discPt (C.A.center i) (C.A.ε i) p)
            (ζ (T.X.discPt (C.A.center i) (C.A.ε i) p)))) := rfl
  rw [hB]
  simp only [ntCoefUp, ntEntry]
  set z := T.X.discPt (C.A.center i) (C.A.ε i) p with hz
  by_cases hχz : χ₄ z = 0
  · simp [hχz]
  by_cases hcp : chiP p = 0
  · simp [hcp]
  have h2 : c.fold z ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
    (ntSum4_for C).supp z (subset_tsupport _ hχz)
  have hx : c.fold z ∈ (extChartAt 𝓘(ℝ, E2) (c.fold (C.A.center i))).source :=
    nt_discsInCharts C i p (tsupport_chiP (subset_tsupport _ hcp))
  rw [map_smul, nt_tcc_gam h2 hx, map_smul, smul_eq_mul,
    ← sum_crd_basis (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (c.fold (C.A.center i))
      (c.fold z)) k (ζ z), Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- **The piece `χ² ∂_d β · c_{i,k}` of the zeroth-order term on the blocks of a section.** -/
lemma ntZu_rep (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v)
    (o : Ix C.A) :
    (H.val (ntZu C 0 o v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      dCut o.2.1 x * (chiP x * cU C.ntAtlas o.1 o.2.2 (ntUp c χ₄ (ntDown c χ₄ η)) x) := by
  obtain ⟨i, d, k⟩ := o
  set w := ntThDown C (ntSum4_for C) 0 v with hw
  have hrw : IsRep (A := C.A) (ntDown c χ₄ η) w := ntDown_isRep C (ntSum4_for C) hr
  have e : ntZu C 0 (i, d, k) v =
      ∑ l, idCC.op (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
        (contDiff_ntCoefUp (ntSum4_for C) i k l)
        (tsupport_ntCoefUp (C := C) (χ := χ₄) i k l) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
          (zBlockNL T.chartsOnto C.G C.δ C.h0 C.hmono 0 (i, d, l) w) := by
    simp only [ntZu, ContinuousLinearMap.comp_apply, sum_apply, hw]
  have hz : ∀ l, (H.val (zBlockNL T.chartsOnto C.G C.δ C.h0 C.hmono 0 (i, d, l) w) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
        dCut d x * crd l (ntDown c χ₄ η (T.X.discPt (C.A.center i) (C.A.ε i) x)) := by
    intro l
    have h1 := valEqB_zBlockNL T.chartsOnto C.G C.δ C.h0 C.hmono 0 (i, d, l) w
    have h2 := coeFn_zBlockN T.chartsOnto C.G hrw (i, d, l)
    have h3 : (H.val (zBlockNL T.chartsOnto C.G C.δ C.h0 C.hmono 0 (i, d, l) w)) =
        H.val (zBlockN T.chartsOnto C.G C.δ C.h0 C.hmono (i, d, l) w) := h1
    rw [h3]
    exact h2
  rw [e]
  refine (coeFn_sumH _ _).trans ?_
  filter_upwards [ae_all_iff.2 fun l => ChartChange.coeFn_op (D := idCC)
      (contDiff_ntCoefUp (ntSum4_for C) i k l)
      (tsupport_ntCoefUp (C := C) (χ := χ₄) i k l) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (zBlockNL T.chartsOnto C.G C.δ C.h0 C.hmono 0 (i, d, l) w),
    ae_all_iff.2 hz] with x hx1 hx2
  rw [Finset.sum_congr rfl fun l _ => hx1 l]
  have hid : idCC.ψ x = x := rfl
  simp only [hid, hx2]
  rw [← nt_up_sum C (ntDown c χ₄ η) i k x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- One piece of `(1 − χ²) ∂_d β · c_{i,k}` on the representative of a section. -/
lemma nt_Zp_piece (d : Fin 2) (i j : Fin C.A.nd) (k : Fin (Module.finrank ℝ E2))
    (η : Section E2 T.X) (p : ℝ × ℝ) :
    ∑ l, ntZCoef C N (i, d, k) (j, l) p * discRep C.ntAtlas j l η ((N.D i j).ψ p) =
      dCut d p * N.ρ j (T.X.discPt (C.A.center i) (C.A.ε i) p) * cU C.ntAtlas i k η p := by
  set z := T.X.discPt (C.A.center i) (C.A.ε i) p with hz
  by_cases hp : p ∈ pieceK (N.ρ j) (C.A.center i) (C.A.ε i)
  · have hpD := pieceK_sub (N.hρ j) hp
    have hy := discPt_trans (C.A.ε_pos j).ne' (pieceDom_sub hpD).1
    have hne := (discCut_pos (pieceDom_sub hpD).2).ne'
    rw [N.hDψ i j p (N.hDK i j ▸ hp)]
    have hzi : c.fold z ∈ (extChartAt 𝓘(ℝ, E2) (c.fold (C.A.center i))).source :=
      nt_discsInCharts C i p (closedDisc_sub_KP hp.1)
    have hzj : c.fold z ∈ (extChartAt 𝓘(ℝ, E2) (c.fold (C.A.center j))).source :=
      mem_source_of_mem_discSet C.ntAtlas j (N.hρ j hp.2)
    have e1 : ∀ l, ntZCoef C N (i, d, k) (j, l) p *
        discRep C.ntAtlas j l η (dtrans (C.A.center i) (C.A.ε i) (C.A.center j) (C.A.ε j) p) =
        dCut d p * N.ρ j z * (qMat c.fold (C.A.center i) (C.A.ε i) (C.A.center j) k l p *
          crd l (tangentCoordChange 𝓘(ℝ, E2) (c.fold z) (c.fold (C.A.center j)) (c.fold z)
            (η z))) := by
      intro l
      have hd : discRep C.ntAtlas j l η
          (dtrans (C.A.center i) (C.A.ε i) (C.A.center j) (C.A.ε j) p) =
          discCut (dtrans (C.A.center i) (C.A.ε i) (C.A.center j) (C.A.ε j) p) *
            crd l (tangentCoordChange 𝓘(ℝ, E2) (c.fold z) (c.fold (C.A.center j)) (c.fold z)
              (η z)) := by
        change discCut _ * crd l (secAt c.fold (C.A.center j) η
          (T.X.discPt (C.A.center j) (C.A.ε j) _)) = _
        rw [hy]
      rw [hd]
      simp only [ntZCoef, coefZ]
      rw [← hz]
      field_simp
    rw [Finset.sum_congr rfl fun l _ => e1 l, ← Finset.mul_sum]
    simp only [qMat]
    rw [← hz, sum_crd_basis,
      tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hzj⟩, hzi⟩]
    rfl
  · have h0' : ∀ l, ntZCoef C N (i, d, k) (j, l) p = 0 := fun l =>
      image_eq_zero_of_notMem_tsupport fun h => hp (by
        have := tsupport_ntZCoef C N (i, d, k) (j, l) h
        rwa [N.hDK] at this)
    simp only [h0', zero_mul, Finset.sum_const_zero]
    rw [pieceZ_zero d hp, zero_mul]

/-- **The piece `(1 − χ²) ∂_d β · c_{i,k}` of the zeroth-order term on the blocks of a
section.** -/
lemma ntZp_rep (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v)
    (o : Ix C.A) :
    (H.val (ntZp C N 0 o v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      dCut o.2.1 x * ((1 - χ₄ (T.X.discPt (C.A.center o.1) (C.A.ε o.1) x) ^ 2) *
        cU C.ntAtlas o.1 o.2.2 η x) := by
  obtain ⟨i, d, k⟩ := o
  have e : ntZp C N 0 (i, d, k) v =
      ∑ t : SIx C.A, (N.D i t.1).op (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
        (contDiff_ntZCoef C N (i, d, k) t) (tsupport_ntZCoef C N (i, d, k) t)
        (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
          (incl32L C.δ C.h0 C.hmono 0 (secProjL C.δ C.h0 C.hmono 0 t v)) := by
    simp only [ntZp, ContinuousLinearMap.comp_apply, sum_apply]
  have hval : ∀ t : SIx C.A, H.val (incl32L C.δ C.h0 C.hmono 0
      (secProjL C.δ C.h0 C.hmono 0 t v)) = H.val (v.1 t) := fun t =>
    valEq_incl32L C.δ C.h0 C.hmono 0 _ _ (valEqB_secProjL C.δ C.h0 C.hmono 0 t v)
  rw [e]
  refine (coeFn_sumH _ _).trans ?_
  have h1 : ∀ᵐ x ∂cyl, ∀ t : SIx C.A, ntZCoef C N (i, d, k) t x *
      H.val (v.1 t) ((N.D i t.1).ψ x) =
        ntZCoef C N (i, d, k) t x * discRep C.ntAtlas t.1 t.2 η ((N.D i t.1).ψ x) :=
    ae_all_iff.2 fun t => ChartChange.comp_congr (tsupport_ntZCoef C N (i, d, k) t)
      (hr.1 t.1 t.2)
  filter_upwards [ae_all_iff.2 fun t : SIx C.A => ChartChange.coeFn_op
      (contDiff_ntZCoef C N (i, d, k) t) (tsupport_ntZCoef C N (i, d, k) t)
      (Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (incl32L C.δ C.h0 C.hmono 0 (secProjL C.δ C.h0 C.hmono 0 t v)), h1] with x hx1 hx2
  rw [Finset.sum_congr rfl fun t _ => hx1 t]
  simp only [hval, hx2]
  rw [Fintype.sum_prod_type,
    Finset.sum_congr rfl fun j _ => nt_Zp_piece C N d i j k η x, ← Finset.sum_mul,
    ← Finset.mul_sum, N.sum_ρ]
  ring

/-- The two pieces of the zeroth-order term recompose the reading of `η`. -/
lemma nt_cU_recompose (η : Section E2 T.X) (i : Fin C.A.nd) (k : Fin (Module.finrank ℝ E2))
    (p : ℝ × ℝ) :
    cU C.ntAtlas i k (ntUp c χ₄ (ntDown c χ₄ η)) p +
        (1 - χ₄ (T.X.discPt (C.A.center i) (C.A.ε i) p) ^ 2) * cU C.ntAtlas i k η p =
      cU C.ntAtlas i k η p := by
  set y := T.X.discPt (C.A.center i) (C.A.ε i) p with hy
  have h : ntUp c χ₄ (ntDown c χ₄ η) y = χ₄ y ^ 2 • η y := by
    change χ₄ y • ntGam c y (χ₄ y • tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (pt 2 : S2)
      (c.fold y) (η y)) = _
    by_cases hχ : χ₄ y = 0
    · simp [hχ]
    have h2 := (ntSum4_for C).supp y (subset_tsupport _ hχ)
    rw [map_smul, ntGam, tangentCoordChange_comp
      ⟨⟨mem_extChartAt_source (c.fold y), h2⟩, mem_extChartAt_source _⟩,
      tangentCoordChange_self (mem_extChartAt_source _), smul_smul, sq]
  change crd k (secAt c.fold (C.A.center i) (ntUp c χ₄ (ntDown c χ₄ η)) y) +
    (1 - χ₄ y ^ 2) * crd k (secAt c.fold (C.A.center i) η y) =
      crd k (secAt c.fold (C.A.center i) η y)
  simp only [secAt]
  rw [h, map_smul, map_smul, smul_eq_mul]
  ring

/-- **`R v` on the blocks of a section**: `(R v)_{i,d,k} = β · ε_i⁻¹ ∂_d c_{i,k}`. -/
theorem ntR_rep (hc : IsContSection c.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v)
    (i : Fin C.A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E2)) :
    (H.val (ntR C N 0 (i, d, k) v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      discCut x * ((C.A.ε i)⁻¹ * fderiv ℝ (cU C.ntAtlas i k η) x (dir2 d)) := by
  have D := (exists_discC1U T.chartsOnto c.contMDiff_fold (nt_discsInCharts C)
    C.δ C.h0 C.hmono hc hr i k).some
  have e : ntR C N 0 (i, d, k) v = (C.A.ε i)⁻¹ •
      (dHL C.δ C.h0 C.hmono 0 d (secProjL C.δ C.h0 C.hmono 0 (i, k) v) -
        (ntZu C 0 (i, d, k) v + ntZp C N 0 (i, d, k) v)) := rfl
  have hval : H.val (dHL C.δ C.h0 C.hmono 0 d (secProjL C.δ C.h0 C.hmono 0 (i, k) v)) =
      H.val (dH C.δ C.h0 C.hmono d (v.1 (i, k))) :=
    valEq_dHL C.δ C.h0 C.hmono 0 d _ _ (valEqB_secProjL C.δ C.h0 C.hmono 0 (i, k) v)
  rw [e]
  filter_upwards [val_smul_ae (k := 2 + 0) (C.A.ε i)⁻¹ (dHL C.δ C.h0 C.hmono 0 d
      (secProjL C.δ C.h0 C.hmono 0 (i, k) v) -
        (ntZu C 0 (i, d, k) v + ntZp C N 0 (i, d, k) v)),
    val_sub_ae (k := 2 + 0) (dHL C.δ C.h0 C.hmono 0 d (secProjL C.δ C.h0 C.hmono 0 (i, k) v))
      (ntZu C 0 (i, d, k) v + ntZp C N 0 (i, d, k) v),
    val_add_ae (k := 2 + 0) (ntZu C 0 (i, d, k) v) (ntZp C N 0 (i, d, k) v),
    D.ae_gd d, ntZu_rep C hr (i, d, k), ntZp_rep C N hr (i, d, k), ae_disc_or_ext]
    with x h1 h2 h3 h4 h5 h6 h7
  have h4' : (H.val (dHL C.δ C.h0 C.hmono 0 d (secProjL C.δ C.h0 C.hmono 0 (i, k) v)) :
      ℝ × ℝ → ℝ) x = D.gd d x :=
    (congrArg (fun f : Lp ℝ 2 cyl => (f : ℝ × ℝ → ℝ) x) hval).trans h4
  rw [h1, h2, h3, h4', h5, h6, smul_eq_mul]
  rcases h7 with ⟨hxS, hxD | hxE⟩
  · rw [(D.cU_deriv hxD).2 d, chiP_eq_one (discD_sub_closedDisc hxD), one_mul]
    have hrec := nt_cU_recompose C η i k x
    linear_combination (-(C.A.ε i)⁻¹ * dCut d x) * hrec
  · have hcl := not_mem_closedDisc_of_extD hxE
    rw [D.gd_eq_zero T.chartsOnto hxS hxE d, dCut_eq_zero d hcl, discCut_eq_zero hcl]
    ring

/-- **The disc rows on the blocks of a section**: the row `(i, d, k)` is
`½ (r_{d,k} + ∑_{d',k'} a^P_{(d,k),(d',k')} r_{d',k'})` with `r_{d,k} = β · ε_i⁻¹ ∂_d c_{i,k}`. -/
theorem ntOp_disc_rep (hc : IsContSection c.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v)
    (i : Fin C.A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E2)) :
    (H.val ((ntOp C N 0 v).1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      (1 / 2 : ℝ) * (discCut x * ((C.A.ε i)⁻¹ * fderiv ℝ (cU C.ntAtlas i k η) x (dir2 d)) +
        ∑ t : Fin 2 × Fin (Module.finrank ℝ E2), ntPCoef C (i, d, k) t x *
          (discCut x * ((C.A.ε i)⁻¹ * fderiv ℝ (cU C.ntAtlas i t.2 η) x (dir2 t.1)))) := by
  have e : (ntOp C N 0 v).1 (i, d, k) = (1 / 2 : ℝ) •
      (ntR C N 0 (i, d, k) v + fDiscBlock (ntP C 0 (ntROp C N 0 v)) i d k) := rfl
  have hP := coeFn_fOp (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (fun _ _ => idCC) (ntPCoef C)
    (contDiff_ntPCoef C) (tsupport_ntPCoef C) (srcP C.A) (ntROp C N 0 v) (i, d, k)
  rw [e]
  filter_upwards [val_smul_ae (k := 2 + 0) (1 / 2 : ℝ) (ntR C N 0 (i, d, k) v +
      fDiscBlock (ntP C 0 (ntROp C N 0 v)) i d k),
    val_add_ae (k := 2 + 0) (ntR C N 0 (i, d, k) v)
      (fDiscBlock (ntP C 0 (ntROp C N 0 v)) i d k),
    ntR_rep C N hc hr i d k, hP,
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) =>
      ntR_rep C N hc hr i t.1 t.2] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, smul_eq_mul]
  erw [h4]
  congr 2
  exact Finset.sum_congr rfl fun t _ => congrArg (ntPCoef C (i, d, k) t x * ·) (h5 t)

/-- **The neck rows on the blocks of a section**: the row `(j, k)` is the neck representative
of `½ (dζ + J₀ dζ j)`, `ζ = χ Γ⁻¹ η` the reading of `η` in the chart of `S²` at `e₂` near the
nodes. -/
theorem ntOp_neck_rep (hc : IsContSection c.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v)
    (j : Fin C.A.nn) (k : Fin (Module.finrank ℝ E2)) :
    (H.val ((ntOp C N 0 v).2 (j, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      formNeckRep C.A j k (projF p1ncJ0 (dForm (ntDown c χ₄ η))) := by
  have hrw : IsRep (A := C.A) (ntDown c χ₄ η) (ntThDown C (ntSum4_for C) 0 v) :=
    ntDown_isRep C (ntSum4_for C) hr
  have hcw : IsContSection (fun _ : T.X.S => (pt 2 : S2)) (ntDown c χ₄ η) :=
    nt_isCont_const (ntDown_cont (ntSum4_for C).supp (ntSum4_for C).smooth.continuous hc)
  have h1 : H.val ((ntOp C N 0 v).2 (j, k)) =
      H.val (neckRowN C.G C.δ C.h0 C.hmono p1ncJ0 (j, k)
        (ntThDown C (ntSum4_for C) 0 v)) :=
    valEqB_neckRowNL C.G C.δ C.h0 C.hmono 0 p1ncJ0 (j, k) _
  rw [h1]
  exact neckRowN_rep C.G (T.neckSmooth_of_isStdNeck C.hA) hcw hrw p1ncJ0 j k

end Rep

end GWMemoir
