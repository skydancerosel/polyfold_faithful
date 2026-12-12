import GWMemoir.P1NCFCore
import GWMemoir.LevelsNodesFredholm
import GWMemoir.P1KerOnto

/-!
# The Cauchy–Riemann operator along the centre of a ghost-bubble chart, on the blocks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.23 (p. 118), for genus `0`, three marked points, `Q = ℙ¹ = S²`, `J = jStd`, at the
centre `u₀ = p1NFold` of the chart of a stratum `D_{ij}` (the identity on the main sphere, the
constant `e₂` on the ghost sphere).

The map `u₀` is holomorphic and `jStd` is integrable, so the linearized Cauchy–Riemann operator
along `u₀` is `∂̄` on the sections of `u₀*TS²`: in a chart of `S²` at `z`, where `jStd` is a
constant `J_z` (`S2DegLin.s2J_rot_const`), a section `η` with reading `c` is sent to
`½ (dc + J_z dc j)`.  This file writes the operator on the blocks of `p1NAtlas A hA`, on every
level.

## The rows

* **Disc rows.**  For the disc `i` with centre `z_i`, direction `d` and coordinate `k`,

    `(R v)_{i,d,k} = ε_i⁻¹ (∂_d v_{i,k} − (Z v)_{i,d,k})`,   `D v = ½ (R v + P R v)`,

  with `P` the twist by `J_{u₀(z_i)}` and `j` (`p1nclPCoef`, the coefficients `aP` of
  `GWMemoir.FormsDensity`), and `Z v` the zeroth-order term `∂_d β · c_{i,k}`.  The term `Z` is
  read from the other blocks in two pieces, with a cut-off `χ` at the node
  (`GWMemoir.IsP1NDCut`):

    `∂_d β · c = χ² ∂_d β · c + (1 − χ²) ∂_d β · c`.

  The first piece is the zeroth-order term `zBlockN` of the constant map `e₂`
  (`GWMemoir.LinearCRNodesOp`) applied to `Θ⁻ v` (the blocks of `χ Γ⁻¹ η`,
  `GWMemoir.p1ndThDown`), multiplied by the matrix of `χ Γ` along the disc (`p1ndCoefUp`); it
  uses the disc and the neck blocks (`p1nclZu`).  The second piece is read from the disc blocks
  with functions `ρ_j` supported in the discs, `∑ ρ_j = 1 − χ²`, and the changes of the charts of
  `S²` between the centres (`p1nclZCoef`, `p1nclZp`).
* **Neck rows.**  On the necks `χ = 1` and the sections are read in the chart of `S²` at `e₂`,
  where the operator is the one of the constant map: the neck rows are those of
  `GWMemoir.neckRowNL` applied to `Θ⁻ v` (`p1nclNeck`).

## Main definitions and results

* `P1NCLData A`: the gluing data of the constant map, the cut-off `χ` (equal to `1` on the ghost
  sphere), the functions `ρ_j` and the changes of disc charts; **`p1ncl_nonempty_data`**: they
  exist on every atlas with the standard neck charts and gluing data;
* **`p1nclOp N hA δ h0 hmono n`**: the operator on the blocks of level `n`,
  `H^{3+n,δ_n} → H^{2+n,δ_n}`;
* **`toBase_p1nclOp`**: it commutes with the inclusions of the levels.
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

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}

/-- **A cut-off at the node which is `1` on the ghost sphere**: every atlas with the standard
neck charts has a smooth cut-off `χ` as in `GWMemoir.p1nd_exists_cut` with `χ = 1` on the ghost
sphere. -/
theorem p1ncl_exists_cut (hA : IsStdNeck A) :
    ∃ χ : twoSpheres.S → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χ ∧ IsP1NDCut A χ ∧
      ∀ y : S2, χ (Sum.inr y) = 1 := by
  obtain ⟨c, hc, hc1, hneck⟩ := p1nd_neck_ht hA
  set c1 : ℝ := (c - 1) / 2 with hc1def
  set c0 : ℝ := (c1 - 1) / 2 with hc0def
  have h01 : c0 < c1 := by rw [hc0def, hc1def]; linarith
  have h0 : -1 < c0 := by rw [hc0def, hc1def]; linarith
  have h1c : c1 < c := by rw [hc1def]; linarith
  have h11 : c1 < 1 := by rw [hc1def]; linarith
  set χ : twoSpheres.S → ℝ := fun x => Real.smoothTransition ((p1ndHt x - c0) / (c1 - c0))
    with hχdef
  have hsm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χ := by
    have h : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((t - c0) / (c1 - c0)) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    exact h.contMDiff.comp contMDiff_p1ndHt
  have hone : ∀ x, c1 ≤ p1ndHt x → χ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hzero : ∀ x, χ x ≠ 0 → c0 < p1ndHt x := fun x hx => by
    by_contra h
    exact hx (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  have hnode : ∀ j, p1ndHt (A.node j) = 1 := fun j => by
    rcases twoSpheres_nodal_cases (p1n_node_nodal j) with h | h
    · rw [h]; exact p1ndHt_node
    · rw [h]; rfl
  refine ⟨χ, hsm, ⟨fun j => hone _ (by rw [hnode j]; exact h11.le),
    fun j p hp => hone _ (h1c.le.trans (hneck j p hp)), fun x hx => ?_, fun x hx => ?_⟩,
    fun y => hone _ h11.le⟩
  · have hx' : c0 ≤ p1ndHt x :=
      closure_minimal (s := Function.support χ) (t := {x | c0 ≤ p1ndHt x})
        (fun x hx => (hzero x hx).le)
        (isClosed_le continuous_const contMDiff_p1ndHt.continuous) hx
    exact p1ndHt_source (lt_of_lt_of_le h0 hx')
  · have hx' : p1ndHt x ≤ c1 :=
      closure_minimal (s := Function.support fun x => 1 - χ x ^ 2) (t := {x | p1ndHt x ≤ c1})
        (fun x hx => by
          by_contra h
          have h' : c1 ≤ p1ndHt x := by
            have : ¬ p1ndHt x ≤ c1 := h
            linarith
          exact hx (by simp [hone x h']))
        (isClosed_le contMDiff_p1ndHt.continuous continuous_const) hx
    rcases A.cover x with ⟨i, p, hp, hxp⟩ | ⟨j, hj | ⟨p, hp, hxp⟩⟩
    · refine ⟨i, ?_⟩
      rw [hxp]
      refine ⟨discPt_mem_source twoSpheres_target _ _ p, ?_⟩
      change placeInv _ _ (extChartAt 𝓘(ℝ, E2) _ (twoSpheres.discPt _ _ p)) ∈ discD
      rw [extChartAt_discPt twoSpheres_target, placeInv_place _ (A.ε_pos i).ne']
      exact mem_discD_of_core hp
    · exfalso
      rw [hj, hnode j] at hx'
      linarith
    · exfalso
      have := hneck j p (by linarith)
      rw [← hxp] at this
      linarith

variable (A) in
/-- **The data of the operator along `u₀`**: gluing data of the constant map `e₂`, a cut-off
`χ` at the node which is `1` on the ghost sphere, functions `ρ_j` supported in the discs with
`∑ ρ_j = 1 − χ²`, and the changes of disc charts on their pieces. -/
structure P1NCLData where
  /-- The gluing data of the constant map `e₂`. -/
  G : GlueDataN A
  /-- The cut-off at the node. -/
  χ : twoSpheres.S → ℝ
  χ_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χ
  cut : IsP1NDCut A χ
  ghost : ∀ y : S2, χ (Sum.inr y) = 1
  /-- The functions carrying `1 − χ²`. -/
  ρ : Fin A.nd → C^∞⟮𝓘(ℝ, E2), twoSpheres.S; 𝓘(ℝ), ℝ⟯
  hρ : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j)
  sum_ρ : ∀ y, ∑ j, ρ j y = 1 - χ y ^ 2
  /-- The changes of disc charts. -/
  D : Fin A.nd → Fin A.nd → ChartChange
  hDK : ∀ i j, (D i j).K = pieceK (ρ j) (A.center i) (A.ε i)
  hDψ : ∀ i j, ∀ p ∈ (D i j).K,
    (D i j).ψ p = dtrans (A.center i) (A.ε i) (A.center j) (A.ε j) p

/-- **The data exist** on every atlas with the standard neck charts and gluing data. -/
theorem p1ncl_nonempty_data (hA : IsStdNeck A) (hG : Nonempty (GlueDataN A)) :
    Nonempty (P1NCLData A) := by
  obtain ⟨G⟩ := hG
  obtain ⟨χ, hχs, hχ, hg⟩ := p1ncl_exists_cut hA
  have hT : ChartsOnto twoSpheres := twoSpheres_target
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2)
    (isClosed_tsupport fun x => 1 - χ x ^ 2)
    (fun j : Fin A.nd => discSet (A.center j) (A.ε j)) (fun j => isOpen_discSet _ _)
    (fun x hx => mem_iUnion.2 (hχ.disc x hx))
  have hcut : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (fun x => 1 - χ x ^ 2) := by
    have h : ContDiff ℝ ∞ fun t : ℝ => 1 - t ^ 2 := by fun_prop
    exact h.contMDiff.comp hχs
  set ρf : Fin A.nd → twoSpheres.S → ℝ := fun j x => (1 - χ x ^ 2) * ρ j x with hρfdef
  have hsm : ∀ j, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (ρf j) := fun j => hcut.mul (ρ j).contMDiff
  have hρf : ∀ j, tsupport (ρf j) ⊆ discSet (A.center j) (A.ε j) := fun j =>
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
  choose D hDK hDψ using fun (i j : Fin A.nd) =>
    exists_chartChange hT (ρ := ρf j) (z := A.center i) (A.ε_pos i).ne' (A.ε_pos j).ne' (hρf j)
  exact ⟨⟨G, χ, hχs, hχ, hg, fun j => ⟨ρf j, hsm j⟩, hρf, hsum, D, hDK, hDψ⟩⟩

end Data

/-! ## 2. The operator on level `n` -/

section Op

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (N : P1NCLData A)
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The coefficient `∂_d β · (ρ_j ∘ z_i)/(β ∘ ψ_{ij}) · e_k*(Γ_{u₀(z_j) → u₀(z_i)} e_l)` of the
piece of the zeroth-order term carried by the discs. -/
def p1nclZCoef (o : Ix A) (t : SIx A) (p : ℝ × ℝ) : ℝ :=
  coefZ o.2.1 (N.ρ t.1) (A.center o.1) (A.ε o.1) (A.center t.1) (A.ε t.1) p *
    qMat p1NFold (A.center o.1) (A.ε o.1) (A.center t.1) o.2.2 t.2 p

lemma tsupport_p1nclZCoef (o : Ix A) (t : SIx A) :
    tsupport (p1nclZCoef N o t) ⊆ (N.D o.1 t.1).K := by
  rw [N.hDK]
  exact tsupport_mul_subset_left.trans (tsupport_coefZ_sub twoSpheres_target _ _ _ _ _ _)

include hA in
lemma contDiff_p1nclZCoef (o : Ix A) (t : SIx A) : ContDiff ℝ ∞ (p1nclZCoef N o t) := by
  refine contDiff_mul_of_compact
    (contDiff_coefZ twoSpheres_target o.2.1 (N.ρ t.1) _ _ _ _ (N.hρ t.1))
    (fun p hp => image_eq_zero_of_notMem_tsupport fun h =>
      hp (tsupport_coefZ_sub twoSpheres_target _ _ _ _ _ _ h))
    (isCompact_pieceK twoSpheres_target _ _ _).isClosed
    (isOpen_qDom twoSpheres_target contMDiff_p1NFold _ _ _) (fun p hp => ?_)
    (contDiffOn_qMat twoSpheres_target contMDiff_p1NFold _ _ _ _ _)
  exact ⟨p1nd_discsInCharts hA o.1 p (closedDisc_sub_KP hp.1),
    mem_source_of_mem_discSet (p1NAtlas A hA) t.1 (N.hρ t.1 hp.2)⟩

/-- The piece `(1 − χ²) ∂_d β · c_{i,k}` of the zeroth-order term, read from the disc blocks. -/
def p1nclZp (n : ℕ) (o : Ix A) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ t : SIx A, ((N.D o.1 t.1).op (2 + n) (Neck.δ_nonneg δ h0 hmono n)
      (contDiff_p1nclZCoef N hA o t) (tsupport_p1nclZCoef N o t)
      (Neck.δ_nonneg δ h0 hmono n)).comp
        ((incl32L δ h0 hmono n).comp (secProjL δ h0 hmono n t))

/-- The piece `χ² ∂_d β · c_{i,k}` of the zeroth-order term: the zeroth-order term of the
constant map applied to `Θ⁻ v`, multiplied by the matrix of `χ Γ` along the disc. -/
def p1nclZu (n : ℕ) (o : Ix A) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (∑ l, (idCC.op (2 + n) (Neck.δ_nonneg δ h0 hmono n)
      (contDiff_p1ndCoefUp N.cut N.χ_smooth o.1 o.2.2 l)
      (tsupport_p1ndCoefUp (A := A) (χ := N.χ) o.1 o.2.2 l) (Neck.δ_nonneg δ h0 hmono n)).comp
        (zBlockNL twoSpheres_target N.G δ h0 hmono n (o.1, o.2.1, l))).comp
    (p1ndThDown N.cut δ h0 hmono N.χ_smooth n)

/-- **The disc block `(i, d, k)` of `R`**: `ε_i⁻¹ (∂_d v_{i,k} − (Z v)_{i,d,k})`. -/
def p1nclR (n : ℕ) (o : Ix A) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (A.ε o.1)⁻¹ • ((dHL δ h0 hmono n o.2.1).comp (secProjL δ h0 hmono n (o.1, o.2.2)) -
    (p1nclZu N δ h0 hmono n o + p1nclZp N hA δ h0 hmono n o))

/-- `R` on the disc blocks, `0` on the neck blocks. -/
def p1nclROp (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => p1nclR N hA δ h0 hmono n o).prod 0

variable (A) in
/-- `jStd` in the chart of `S²` at `u₀` of the centre of the disc `i` (a constant,
`S2DegLin.s2J_rot_const`). -/
def p1nclJd (i : Fin A.nd) : E2 →L[ℝ] E2 := s2J jStd (p1NFold (A.center i)) 0

variable (A) in
/-- The coefficients of the twist by `J_{u₀(z_i)}` and `j` in the disc `i`. -/
def p1nclPCoef (o : Ix A) (t : Fin 2 × Fin (Module.finrank ℝ E2)) : ℝ × ℝ → ℝ :=
  aP (p1nclJd A o.1) (A.center o.1) (A.ε o.1) o.2.1 t.1 o.2.2 t.2

lemma contDiff_p1nclPCoef (o : Ix A) (t : Fin 2 × Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (p1nclPCoef A o t) := contDiff_aP twoSpheres_target _ _ _ _ _ _ _

lemma tsupport_p1nclPCoef (o : Ix A) (t : Fin 2 × Fin (Module.finrank ℝ E2)) :
    tsupport (p1nclPCoef A o t) ⊆ idCC.K := tsupport_aP _ _ _ _ _ _ _

variable (A) in
/-- The twist `P` on the fibre blocks of level `n`. -/
def p1nclP (n : ℕ) : (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  fOp δ h0 hmono (fun _ _ => idCC) (p1nclPCoef A) contDiff_p1nclPCoef tsupport_p1nclPCoef
    (srcP A) n

/-- `½ (R + P R)`, whose disc blocks are the disc rows of the operator. -/
def p1nclDisc (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (1 / 2 : ℝ) • (p1nclROp N hA δ h0 hmono n +
    (p1nclP A δ h0 hmono n).comp (p1nclROp N hA δ h0 hmono n))

/-- **The neck row `(j, k)`**: the neck row of the constant map `e₂` applied to `Θ⁻ v`. -/
def p1nclNeck (n : ℕ) (jk : Fin A.nn × Fin (Module.finrank ℝ E2)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (neckRowNL N.G δ h0 hmono n p1ncJ0 jk).comp (p1ndThDown N.cut δ h0 hmono N.χ_smooth n)

/-- **The Cauchy–Riemann operator along `u₀` on the blocks of level `n`**,
`H^{3+n,δ_n} → H^{2+n,δ_n}`: the disc rows `½ (R + P R)` and the neck rows `p1nclNeck`. -/
def p1nclOp (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  ((ContinuousLinearMap.fst ℝ _ _).comp (p1nclDisc N hA δ h0 hmono n)).prod
    (ContinuousLinearMap.pi fun jk => p1nclNeck N δ h0 hmono n jk)

/-! ### Agreement of the levels -/

section ValEq

variable {k k' l l' l'' : ℕ} {d d' e e' e'' : ℝ} {hd : 0 ≤ d} {hd' : 0 ≤ d'} {he : 0 ≤ e}
  {he' : 0 ≤ e'} {he'' : 0 ≤ e''}

/-- Two operators which agree with a third one on the `L²` classes agree with each other. -/
lemma p1ncl_valEq_of {T : H k hd →L[ℝ] H k' hd'} {T0 : H l he →L[ℝ] H l' he'}
    {T0' : H l he →L[ℝ] H l'' he''} (h : ValEq T T0') (h' : ValEq T0 T0') : ValEq T T0 :=
  fun u u0 e => (h u u0 e).trans (h' u0 u0 rfl).symm

/-- The same on the section blocks. -/
lemma p1ncl_valEqB_of {n : ℕ} {T : (blocks A δ h0 hmono) n →L[ℝ] H k hd}
    {T0 : (blocks A δ h0 hmono) 0 →L[ℝ] H l he} {T0' : (blocks A δ h0 hmono) 0 →L[ℝ] H l' he'}
    (h : ValEqB n T T0') (h' : ValEqB 0 T0 T0') : ValEqB n T T0 :=
  fun v => (h v).trans (h' ((blocks A δ h0 hmono).toBase n v)).symm

/-- Composition with `Θ⁻` preserves the agreement of the levels. -/
lemma p1ncl_valEqB_comp_down {n : ℕ} {T : (blocks A δ h0 hmono) n →L[ℝ] H k hd}
    {T0 : (blocks A δ h0 hmono) 0 →L[ℝ] H l he} (h : ValEqB n T T0) :
    ValEqB n (T.comp (p1ndThDown N.cut δ h0 hmono N.χ_smooth n))
      (T0.comp (p1ndThDown N.cut δ h0 hmono N.χ_smooth 0)) := fun v => by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h,
    toBase_p1ndThDown]

end ValEq

variable (n : ℕ)

lemma p1ncl_valEqB_secProj (ik : Fin A.nd × Fin (Module.finrank ℝ E2)) :
    ValEqB n (secProjL δ h0 hmono n ik) (secProjL (A := A) δ h0 hmono 0 ik) :=
  p1ncl_valEqB_of δ h0 hmono (valEqB_secProjL δ h0 hmono n ik) (valEqB_secProjL δ h0 hmono 0 ik)

lemma p1ncl_valEqB_Zp (o : Ix A) :
    ValEqB n (p1nclZp N hA δ h0 hmono n o) (p1nclZp N hA δ h0 hmono 0 o) :=
  ValEqB.sum _ fun t => (valEq_op _ _ _).compB
    ((p1ncl_valEq_of (valEq_incl32L δ h0 hmono n) (valEq_incl32L δ h0 hmono 0)).compB
      (p1ncl_valEqB_secProj δ h0 hmono n t))

lemma p1ncl_valEqB_Zu (o : Ix A) :
    ValEqB n (p1nclZu N δ h0 hmono n o) (p1nclZu N δ h0 hmono 0 o) :=
  p1ncl_valEqB_comp_down N δ h0 hmono (ValEqB.sum _ fun _ => (valEq_op _ _ _).compB
    (p1ncl_valEqB_of δ h0 hmono (valEqB_zBlockNL twoSpheres_target N.G δ h0 hmono n _)
      (valEqB_zBlockNL twoSpheres_target N.G δ h0 hmono 0 _)))

lemma p1ncl_valEqB_R (o : Ix A) :
    ValEqB n (p1nclR N hA δ h0 hmono n o) (p1nclR N hA δ h0 hmono 0 o) :=
  (((p1ncl_valEq_of (valEq_dHL δ h0 hmono n o.2.1) (valEq_dHL δ h0 hmono 0 o.2.1)).compB
    (p1ncl_valEqB_secProj δ h0 hmono n _)).sub
      ((p1ncl_valEqB_Zu N δ h0 hmono n o).add (p1ncl_valEqB_Zp N hA δ h0 hmono n o))).smul _

lemma toBase_p1nclROp (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (p1nclROp N hA δ h0 hmono n v) =
      p1nclROp N hA δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) := by
  refine fibre_ext_val δ h0 hmono (fun o => ?_) (fun jk => ?_)
  · rw [fibre_toBase_fst]
    exact p1ncl_valEqB_R N hA δ h0 hmono n o v
  · rw [val_fibreNeck_toBase]
    exact (map_zero (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n))).trans
      (map_zero (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0))).symm

lemma toBase_p1nclDisc (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (p1nclDisc N hA δ h0 hmono n v) =
      p1nclDisc N hA δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) := by
  have e : p1nclDisc N hA δ h0 hmono n v = (1 / 2 : ℝ) • (p1nclROp N hA δ h0 hmono n v +
      p1nclP A δ h0 hmono n (p1nclROp N hA δ h0 hmono n v)) := rfl
  have e0 : p1nclDisc N hA δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) =
      (1 / 2 : ℝ) • (p1nclROp N hA δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) +
      p1nclP A δ h0 hmono 0
        (p1nclROp N hA δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v))) := rfl
  have h1 := toBase_fOpN δ h0 hmono n (D := fun _ _ => idCC) (a := p1nclPCoef A)
    contDiff_p1nclPCoef tsupport_p1nclPCoef (srcP A) (p1nclROp N hA δ h0 hmono n v)
  rw [e, e0, map_smul, map_add, ← toBase_p1nclROp]
  exact congrArg (fun y => (1 / 2 : ℝ) • (_ + y)) h1

lemma p1ncl_valEqB_neck (jk : Fin A.nn × Fin (Module.finrank ℝ E2)) :
    ValEqB n (p1nclNeck N δ h0 hmono n jk) (p1nclNeck N δ h0 hmono 0 jk) :=
  p1ncl_valEqB_comp_down N δ h0 hmono
    (p1ncl_valEqB_of δ h0 hmono (valEqB_neckRowNL N.G δ h0 hmono n p1ncJ0 jk)
      (valEqB_neckRowNL N.G δ h0 hmono 0 p1ncJ0 jk))

/-- **The operator on level `n` agrees with the operator on level `0` along the inclusions.** -/
theorem toBase_p1nclOp (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (p1nclOp N hA δ h0 hmono n v) =
      p1nclOp N hA δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) := by
  refine fibre_ext_val δ h0 hmono (fun o => ?_) (fun jk => ?_)
  · rw [fibre_toBase_fst]
    have h := congrArg (fun y : (fibreBlocks A δ h0 hmono) 0 => H.val (y.1 o))
      (toBase_p1nclDisc N hA δ h0 hmono n v)
    rw [fibre_toBase_fst] at h
    exact h
  · rw [val_fibreNeck_toBase]
    exact p1ncl_valEqB_neck N δ h0 hmono n jk v

end Op

end GWMemoir
