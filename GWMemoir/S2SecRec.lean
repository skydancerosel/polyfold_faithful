import GWMemoir.AtlasIndSec
import GWMemoir.NonconstBlockRec

/-!
# Rebuilding a section in a disc from its blocks, at a nonconstant centre in a manifold

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), §3.1
(p. 66).  The coefficients of the nonlinear section `f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))`
depend on the values `η(y)` on the support of the cut-off of each disc, where the disc block
`β · η_k` does not determine them.  `GWMemoir.NonconstBlockRec` rebuilds them for a constant
centre in `Q = E`.  Here the centre `u : S → Q` is smooth and `Q` is any manifold: the disc `j`
reads `η` in the chart of `Q` at `u(z_j)`, so the pieces are read back in the chart at `u(z_i)`
by the tangent coordinate changes of `Q` (`qMat`, `GWMemoir.AtlasIndBase`):

  `rec_{i,k} v = ∑_{j,l} χ · (ρ_j ∘ z_i)/(β ∘ ψ_{ij}) · e_k*(Γ_{u(z_j) → u(z_i)} e_l) ·
    (v_{j,l} ∘ ψ_{ij})`,

with `χ = chiP` (`1` on `r² ≤ 1/8`, supported in `r² ≤ 3/16`), `ρ`, `ψ_{ij}` of the gluing data,
for an atlas whose discs `r² ≤ 3/16` lie in the charts of `Q` (`DiscsInCharts`).

* `aRec`, `contDiff_aRec`, `tsupport_aRec`: the coefficients;
* `recOp n`: the operator on level `n` (the block maps `tOp` of `GWMemoir.AtlasIndSec`),
  `toBase_recOp`: it commutes with the inclusions;
* **`recOp_rep`**: on the blocks of a section `η`, the disc block `(i, k)` of `rec v` is
  `χ · e_k*(Γ_{u(y) → u(z_i)} η(y))`, `y = z_i(p)`: the coordinates of `η` in the chart of `Q` at
  `u(z_i)`, on the support of the disc cut-off.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Rec

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {A : SectionAtlas (E := E) X u}
  (hA : DiscsInCharts A) (G : GlueData A)

variable (A) in
/-- The coefficient `χ · (ρ_j ∘ z_i)/(β ∘ ψ_{ij}) · e_k*(Γ_{u(z_j) → u(z_i)} e_l)`. -/
def aRec (ρ : Fin A.nd → X.S → ℝ) (o t : SIx A) (p : ℝ × ℝ) : ℝ :=
  ncBlock_coefR (ρ t.1) (A.center o.1) (A.ε o.1) (A.center t.1) (A.ε t.1) p *
    qMat u (A.center o.1) (A.ε o.1) (A.center t.1) o.2 t.2 p

include hT in
lemma tsupport_aRec (o t : SIx A) :
    tsupport (aRec A (fun j => G.ρ j) o t) ⊆ (ncBlock_D hT G o.1 t.1).K := by
  rw [ncBlock_D_K]
  exact (tsupport_mul_subset_left).trans (tsupport_ncBlock_coefR hT _ _ _ _ _)

include hT hu hA in
lemma contDiff_aRec (o t : SIx A) : ContDiff ℝ ∞ (aRec A (fun j => G.ρ j) o t) := by
  refine contDiff_mul_of_compact (ncBlock_hc hT G o.1 t.1)
    (fun p hp => image_eq_zero_of_notMem_tsupport fun h =>
      hp (tsupport_ncBlock_coefR hT _ _ _ _ _ h))
    (isCompact_ncBlock_pK hT _ _ _).isClosed (isOpen_qDom hT hu _ _ _) (fun p hp => ?_)
    (contDiffOn_qMat hT hu _ _ _ _ _)
  exact ⟨hA o.1 p hp.1, mem_source_of_mem_discSet A t.1 (G.hρ t.1 hp.2)⟩

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The section rebuilt in the discs, on level `n`.** -/
def recOp (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n :=
  tOp δ h0 hmono (fun i j => ncBlock_D hT G i j) (aRec A fun j => G.ρ j)
    (contDiff_aRec hT hu hA G) (tsupport_aRec hT G) n

/-- The reconstruction commutes with the inclusions of the levels. -/
lemma toBase_recOp (hnn : IsEmpty (Fin A.nn)) (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (recOp hT hu hA G δ h0 hmono n v) =
      recOp hT hu hA G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) :=
  toBase_tOp _ _ _ _ hnn n v

include hT hA in
/-- One piece of the reconstruction on the representative of a section. -/
lemma rec_piece_eq (i j : Fin A.nd) (k : Fin (Module.finrank ℝ E)) (η : Section E X)
    (p : ℝ × ℝ) :
    ∑ l, aRec A (fun j => G.ρ j) (i, k) (j, l) p *
        discRep A j l η ((ncBlock_D hT G i j).ψ p) =
      chiP p * G.ρ j (X.discPt (A.center i) (A.ε i) p) *
        crd k (secAt u (A.center i) η (X.discPt (A.center i) (A.ε i) p)) := by
  set z := X.discPt (A.center i) (A.ε i) p with hz
  by_cases hp : p ∈ ncBlock_pK (G.ρ j) (A.center i) (A.ε i)
  · have hpD := ncBlock_pK_sub (G.hρ j) hp
    have hy := discPt_trans (A.ε_pos j).ne' (pieceDom_sub hpD).1
    have hne := (discCut_pos (pieceDom_sub hpD).2).ne'
    rw [ncBlock_D_ψ hT G i j p ((ncBlock_D_K hT G i j) ▸ hp)]
    have hzi : u z ∈ (extChartAt 𝓘(ℝ, E) (u (A.center i))).source := hA i p hp.1
    have hzj : u z ∈ (extChartAt 𝓘(ℝ, E) (u (A.center j))).source :=
      mem_source_of_mem_discSet A j (G.hρ j hp.2)
    have e1 : ∀ l, aRec A (fun j => G.ρ j) (i, k) (j, l) p *
        discRep A j l η (dtrans (A.center i) (A.ε i) (A.center j) (A.ε j) p) =
        chiP p * G.ρ j z * (qMat u (A.center i) (A.ε i) (A.center j) k l p *
          crd l (tangentCoordChange 𝓘(ℝ, E) (u z) (u (A.center j)) (u z) (η z))) := by
      intro l
      simp only [aRec, ncBlock_coefR, discRep, hy]
      rw [hz]
      field_simp
    rw [Finset.sum_congr rfl fun l _ => e1 l, ← Finset.mul_sum]
    simp only [qMat]
    rw [sum_crd_basis, tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hzj⟩, hzi⟩]
  · have h0' : ∀ l, aRec A (fun j => G.ρ j) (i, k) (j, l) p = 0 := fun l =>
      image_eq_zero_of_notMem_tsupport fun h => hp (by
        have := (tsupport_mul_subset_left (f := ncBlock_coefR (G.ρ j) (A.center i) (A.ε i)
          (A.center j) (A.ε j))) h
        exact tsupport_ncBlock_coefR hT _ _ _ _ _ this)
    simp only [h0', zero_mul, Finset.sum_const_zero]
    rw [ncBlock_pieceR_zero hp, zero_mul]

include hT hA in
/-- The pieces summed over the discs: `χ · e_k*(Γ_{u(y) → u(z_i)} η(y))`. -/
lemma rec_piece_sum (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) (η : Section E X)
    (p : ℝ × ℝ) :
    ∑ t : SIx A, aRec A (fun j => G.ρ j) (i, k) t p *
        discRep A t.1 t.2 η ((ncBlock_D hT G i t.1).ψ p) =
      chiP p * crd k (secAt u (A.center i) η (X.discPt (A.center i) (A.ε i) p)) := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun j _ => rec_piece_eq hT hA G i j k η p, ← Finset.sum_mul,
    ← Finset.mul_sum]
  have h := G.ρ.sum_eq_one (x := X.discPt (A.center i) (A.ε i) p) (mem_univ _)
  rw [finsum_eq_sum_of_fintype] at h
  rw [h, mul_one]

/-- **On the blocks of a section, the reconstruction gives its coordinates in the chart of `Q`
at the centre of each disc**, times `χ`. -/
theorem recOp_rep {η : Section E X} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) :
    (H.val ((recOp hT hu hA G δ h0 hmono 0 v).1 (i, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      chiP p * crd k (secAt u (A.center i) η (X.discPt (A.center i) (A.ε i) p)) := by
  have h1 : ∀ᵐ x ∂cyl, ∀ t : SIx A, aRec A (fun j => G.ρ j) (i, k) t x *
      H.val (v.1 t) ((ncBlock_D hT G i t.1).ψ x) =
        aRec A (fun j => G.ρ j) (i, k) t x * discRep A t.1 t.2 η ((ncBlock_D hT G i t.1).ψ x) :=
    ae_all_iff.2 fun t => ChartChange.comp_congr (tsupport_aRec hT G (i, k) t) (hr.1 t.1 t.2)
  filter_upwards [coeFn_tOp (fun i j => ncBlock_D hT G i j) _ (contDiff_aRec hT hu hA G)
    (tsupport_aRec hT G) v (i, k), h1] with x hx1 hx2
  refine hx1.trans ?_
  simp only [hx2]
  exact rec_piece_sum hT hA G i k η x

end Rec

end GWMemoir
