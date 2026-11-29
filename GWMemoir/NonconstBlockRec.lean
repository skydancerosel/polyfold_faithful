import GWMemoir.NonconstProps
import GWMemoir.SobolevAlgebraCompH
import GWMemoir.GlueDataNodes

/-!
# Rebuilding a section on the fibre cut-off from its blocks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and (4.28)
(p. 124).  The nonlinear section `f(η) = Γ(η, 0)⁻¹ ∂̄_J(η)` has coefficients depending on the
values `η(y)` themselves.  On the blocks of `GWMemoir.SectionSpaces` the disc block of `η` is the
cut-off `β · η_k` (`discRep`), which does not determine `η` where `β` vanishes.  The fibre block
of a form is again cut off by `β` (`formDiscRep`), so the coefficients are needed on the support
of `β`, the closed disc `r² ≤ 1/8`; they are rebuilt there from the blocks of the other discs,
by the changes of disc charts, as the chart changes of `GWMemoir.LinearCR` do for the
zeroth-order term of `linOp`:

  `rec_{i,l} v = ∑_j χ · (ρ_j ∘ z_i)/(β ∘ ψ_{ij}) · (v_{j,l} ∘ ψ_{ij})`,

with `χ = chiP` equal to `1` on `r² ≤ 1/8` and supported in `r² ≤ 3/16`, `ρ` the partition of
unity of the gluing data and `ψ_{ij}` a change of charts on the piece
`{r² ≤ 3/16} ∩ z_i⁻¹(supp ρ_j)` (`ncBlock_exists_cc`; the pieces of `GlueData` stop at
`r² ≤ 1/8`).  On the representative of a section, `rec_{i,l} v = χ · η_l ∘ z_i`
(`ncBlock_recL_rep`), so it is `η_l ∘ z_i` on the support of the fibre cut-off.

* `ncBlock_recL n`: the operator on level `n`, `H^{3+n,δ_n}` blocks to `H^{3+n,δ_n}`, continuous
  linear; `ncBlock_val_recL_toBase`: it agrees with level `0` along the inclusions.
* `ncBlock_evalL n λ i = ∑_l λ(e_l) rec_{i,l}`: a coordinate `λ ∘ η` of the section rebuilt in
  the disc `i`; `ncBlock_evalL_rep`: on the representative of `η` it is `χ · λ(η ∘ z_i)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The pieces of `r² ≤ 3/16` and their changes of charts -/

section Pieces

variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X)

/-- The piece `{r² ≤ 3/16} ∩ z⁻¹(supp ρ)` of the strip of the disc `(z, ε)`. -/
def ncBlock_pK (ρ : X.S → ℝ) (z : X.S) (ε : ℝ) : Set (ℝ × ℝ) :=
  KP ∩ X.discPt z ε ⁻¹' tsupport ρ

include hT in
lemma isCompact_ncBlock_pK (ρ : X.S → ℝ) (z : X.S) (ε : ℝ) : IsCompact (ncBlock_pK ρ z ε) :=
  isCompact_KP.inter_right ((isClosed_tsupport ρ).preimage (continuous_discPt hT z ε))

lemma ncBlock_pK_sub {ρ : X.S → ℝ} {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ}
    (hρ : tsupport ρ ⊆ discSet z' ε') : ncBlock_pK ρ z ε ⊆ pieceDom z ε z' ε' :=
  fun _ hp => hρ hp.2

include hT in
/-- **A change of charts on the larger piece**: `dtrans` agrees on `ncBlock_pK` with a globally
smooth map (`exists_chartChange_of_leftInv`). -/
theorem ncBlock_exists_cc {ρ : X.S → ℝ} {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} (hε : ε ≠ 0)
    (hε' : ε' ≠ 0) (hρ : tsupport ρ ⊆ discSet z' ε') :
    ∃ D : ChartChange, D.K = ncBlock_pK ρ z ε ∧ ∀ p ∈ D.K, D.ψ p = dtrans z ε z' ε' p := by
  suffices h : ∃ D : ChartChange, D.K = ncBlock_pK ρ z ε ∧
      ∀ p ∈ ncBlock_pK ρ z ε, D.ψ p = dtrans z ε z' ε' p by
    obtain ⟨D, h1, h2⟩ := h
    exact ⟨D, h1, h1 ▸ h2⟩
  refine exists_chartChange_of_leftInv (isCompact_ncBlock_pK hT ρ z ε)
    (fun p hp => KP_sub hp.1) (isOpen_pieceDom hT z ε z' ε') (ncBlock_pK_sub hρ)
    ((contDiffOn_trans hT z ε z' ε').mono fun p hp => (pieceDom_sub hp).1)
    (g := dtrans z' ε' z ε) (fun p hp => trans_trans hT hε hε' (pieceDom_sub hp).1)
    (fun p hp => ?_) (fun p hp => discD_sub (pieceDom_sub (ncBlock_pK_sub hρ hp)).2)
  have hq := trans_mem_tDom hT hε' (pieceDom_sub (ncBlock_pK_sub hρ hp)).1
  exact ((contDiffOn_trans hT z' ε' z ε).contDiffAt
    ((isOpen_dtDom hT z' ε' z).mem_nhds hq)).differentiableAt (by simp)

/-- The coefficient of the reconstruction: `χ · (ρ ∘ z) / (β ∘ dtrans)`. -/
def ncBlock_coefR (ρ : X.S → ℝ) (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) (p : ℝ × ℝ) : ℝ :=
  chiP p * ρ (X.discPt z ε p) / discCut (dtrans z ε z' ε' p)

lemma ncBlock_pieceR_zero {ρ : X.S → ℝ} {z : X.S} {ε : ℝ} {p : ℝ × ℝ}
    (hp : p ∉ ncBlock_pK ρ z ε) : chiP p * ρ (X.discPt z ε p) = 0 := by
  by_cases hc : p ∈ KP
  · rw [image_eq_zero_of_notMem_tsupport fun h => hp ⟨hc, h⟩, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hc (tsupport_chiP h), zero_mul]

include hT in
lemma tsupport_ncBlock_coefR (ρ : X.S → ℝ) (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) :
    tsupport (ncBlock_coefR ρ z ε z' ε') ⊆ ncBlock_pK ρ z ε :=
  closure_minimal (fun p hp => by_contra fun h => hp (by
    rw [ncBlock_coefR, ncBlock_pieceR_zero h, zero_div]))
    (isCompact_ncBlock_pK hT ρ z ε).isClosed

include hT in
lemma contDiff_ncBlock_coefR (ρ : C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯) (z : X.S) (ε : ℝ)
    (z' : X.S) (ε' : ℝ) (hρ : tsupport ρ ⊆ discSet z' ε') :
    ContDiff ℝ ∞ (ncBlock_coefR ρ z ε z' ε') := by
  set V := pieceDom z ε z' ε'
  have hVo : IsOpen V := isOpen_pieceDom hT z ε z' ε'
  have hW : IsOpen (X.discPt z ε ⁻¹' tsupport ρ)ᶜ :=
    ((isClosed_tsupport ρ).preimage (continuous_discPt hT z ε)).isOpen_compl
  refine contDiff_of_open_cover hVo hW (fun p => ?_) ?_ ?_
  · by_cases h : X.discPt z ε p ∈ tsupport ρ
    · exact Or.inl (hρ h)
    · exact Or.inr h
  · have hdt : ContDiffOn ℝ ∞ (dtrans z ε z' ε') V :=
      (contDiffOn_trans hT z ε z' ε').mono fun p hp => (pieceDom_sub hp).1
    have hcut : ContDiffOn ℝ ∞ (fun p => discCut (dtrans z ε z' ε' p)) V :=
      contDiff_discCut.comp_contDiffOn hdt
    have hne : ∀ p ∈ V, discCut (dtrans z ε z' ε' p) ≠ 0 := fun p hp =>
      (discCut_pos (pieceDom_sub hp).2).ne'
    exact (contDiff_chiP.contDiffOn.mul (contDiff_comp_discPt hT ρ z ε).contDiffOn).div
      hcut hne
  · intro p hp
    simp [ncBlock_coefR, image_eq_zero_of_notMem_tsupport hp]

end Pieces

/-! ## 2. The reconstruction operator -/

section Rec

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
  {A : SectionAtlas (E := E) X u} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hT in
/-- The changes of charts of the reconstruction, on the pieces `ncBlock_pK (ρ_j) z_i ε_i`. -/
def ncBlock_D (i j : Fin A.nd) : ChartChange :=
  (ncBlock_exists_cc hT (z := A.center i) (A.ε_pos i).ne' (A.ε_pos j).ne' (G.hρ j)).choose

lemma ncBlock_D_K (i j : Fin A.nd) :
    (ncBlock_D hT G i j).K = ncBlock_pK (G.ρ j) (A.center i) (A.ε i) :=
  (ncBlock_exists_cc hT (z := A.center i) (A.ε_pos i).ne' (A.ε_pos j).ne' (G.hρ j)).choose_spec.1

lemma ncBlock_D_ψ (i j : Fin A.nd) : ∀ p ∈ (ncBlock_D hT G i j).K,
    (ncBlock_D hT G i j).ψ p = dtrans (A.center i) (A.ε i) (A.center j) (A.ε j) p :=
  (ncBlock_exists_cc hT (z := A.center i) (A.ε_pos i).ne' (A.ε_pos j).ne' (G.hρ j)).choose_spec.2

include hT in
lemma ncBlock_hc (i j : Fin A.nd) :
    ContDiff ℝ ∞ (ncBlock_coefR (G.ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j)) :=
  contDiff_ncBlock_coefR hT (G.ρ j) _ _ _ _ (G.hρ j)

lemma ncBlock_hs (i j : Fin A.nd) :
    tsupport (ncBlock_coefR (G.ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j)) ⊆
      (ncBlock_D hT G i j).K :=
  (ncBlock_D_K hT G i j).symm ▸ tsupport_ncBlock_coefR hT _ _ _ _ _

/-- **The section rebuilt in the disc `i`, coordinate `l`, on level `n`**:
`∑_j χ · (ρ_j ∘ z_i)/(β ∘ ψ_{ij}) · (v_{j,l} ∘ ψ_{ij})`, from `H^{3+n,δ_n}` to `H^{3+n,δ_n}`. -/
def ncBlock_recL (n : ℕ) (il : Fin A.nd × Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ j, ((ncBlock_D hT G il.1 j).op (3 + n) (Neck.δ_nonneg δ h0 hmono n) (ncBlock_hc hT G il.1 j)
      (ncBlock_hs hT G il.1 j) (Neck.δ_nonneg δ h0 hmono n)).comp
        (secProjL δ h0 hmono n (j, il.2))

lemma ncBlock_val_recL (n : ℕ) (il : Fin A.nd × Fin (Module.finrank ℝ E))
    (v : (blocks A δ h0 hmono) n) :
    H.val (ncBlock_recL hT G δ h0 hmono n il v) = ∑ j, (ncBlock_D hT G il.1 j).compMul
      (ncBlock_coefR (G.ρ j) (A.center il.1) (A.ε il.1) (A.center j) (A.ε j))
        (H.val (v.1 (j, il.2))) := by
  rw [ncBlock_recL, _root_.sum_apply]
  refine (map_sum (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun j _ => ?_)
  exact ChartChange.val_op (ncBlock_hc hT G il.1 j) (ncBlock_hs hT G il.1 j)
    (Neck.δ_nonneg δ h0 hmono n) _

/-- **The reconstruction on level `n` agrees with level `0` along the inclusions.** -/
lemma ncBlock_val_recL_toBase (n : ℕ) (il : Fin A.nd × Fin (Module.finrank ℝ E))
    (v : (blocks A δ h0 hmono) n) :
    H.val (ncBlock_recL hT G δ h0 hmono n il v) =
      H.val (ncBlock_recL hT G δ h0 hmono 0 il ((blocks A δ h0 hmono).toBase n v)) := by
  rw [ncBlock_val_recL, ncBlock_val_recL]
  exact Finset.sum_congr rfl fun j _ => by rw [val_blocks_toBase]

lemma ncBlock_coeFn_recL (il : Fin A.nd × Fin (Module.finrank ℝ E))
    (v : (blocks A δ h0 hmono) 0) :
    (H.val (ncBlock_recL hT G δ h0 hmono 0 il v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ∑ j, ncBlock_coefR (G.ρ j) (A.center il.1) (A.ε il.1) (A.center j) (A.ε j) x *
        H.val (v.1 (j, il.2)) ((ncBlock_D hT G il.1 j).ψ x) := by
  rw [ncBlock_val_recL]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun j => (ncBlock_D hT G il.1 j).compMul
      (ncBlock_coefR (G.ρ j) (A.center il.1) (A.ε il.1) (A.center j) (A.ε j))
        (H.val (v.1 (j, il.2))),
    ae_all_iff.2 fun j => (ncBlock_D hT G il.1 j).coeFn_compMul
      (ncBlock_hc hT G il.1 j).continuous (ncBlock_hs hT G il.1 j) (H.val (v.1 (j, il.2)))]
    with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun j _ => h2 j

variable {q : Q} (hu : ∀ x, u x = q)

include hu in
/-- One piece of the reconstruction, on the representative of a section. -/
lemma ncBlock_termR_eq {i j : Fin A.nd} (l : Fin (Module.finrank ℝ E)) (η : Section E X)
    (p : ℝ × ℝ) :
    ncBlock_coefR (G.ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j) p *
        discRep A j l η ((ncBlock_D hT G i j).ψ p) =
      chiP p * G.ρ j (X.discPt (A.center i) (A.ε i) p) *
        crd l (η (X.discPt (A.center i) (A.ε i) p)) := by
  by_cases hp : p ∈ ncBlock_pK (G.ρ j) (A.center i) (A.ε i)
  · have hpD := ncBlock_pK_sub (G.hρ j) hp
    rw [ncBlock_D_ψ hT G i j p ((ncBlock_D_K hT G i j) ▸ hp), discRep_const hu,
      discPt_trans (A.ε_pos j).ne' (pieceDom_sub hpD).1]
    have hne := (discCut_pos (pieceDom_sub hpD).2).ne'
    rw [ncBlock_coefR]
    field_simp
  · have h0' : ncBlock_coefR (G.ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j) p = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_ncBlock_coefR hT _ _ _ _ _ h)
    rw [h0', zero_mul, ncBlock_pieceR_zero hp, zero_mul]

include hu in
/-- The pieces summed: `∑_j coef_{ij} · (rep_j ∘ ψ_{ij}) = χ · η_l` in the disc `i`. -/
lemma ncBlock_sumR_eq (i : Fin A.nd) (l : Fin (Module.finrank ℝ E)) (η : Section E X)
    (p : ℝ × ℝ) :
    ∑ j, ncBlock_coefR (G.ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j) p *
        discRep A j l η ((ncBlock_D hT G i j).ψ p) =
      chiP p * crd l (η (X.discPt (A.center i) (A.ε i) p)) := by
  rw [Finset.sum_congr rfl fun j _ => ncBlock_termR_eq hT G hu l η p, ← Finset.sum_mul,
    ← Finset.mul_sum]
  have h := G.ρ.sum_eq_one (x := X.discPt (A.center i) (A.ε i) p) (mem_univ _)
  rw [finsum_eq_sum_of_fintype] at h
  rw [h, mul_one]

include hu in
/-- **On the representative of a section, the reconstruction is `χ · η_l ∘ z_i`.** -/
theorem ncBlock_recL_rep {η : Section E X} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (i : Fin A.nd) (l : Fin (Module.finrank ℝ E)) :
    (H.val (ncBlock_recL hT G δ h0 hmono 0 (i, l) v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      chiP x * crd l (η (X.discPt (A.center i) (A.ε i) x)) := by
  have hZ : ∀ᵐ x ∂cyl, ∀ j, ncBlock_coefR (G.ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j) x *
      H.val (v.1 (j, l)) ((ncBlock_D hT G i j).ψ x) =
        ncBlock_coefR (G.ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j) x *
          discRep A j l η ((ncBlock_D hT G i j).ψ x) :=
    ae_all_iff.2 fun j => ChartChange.comp_congr (ncBlock_hs hT G i j) (hr.1 j l)
  filter_upwards [ncBlock_coeFn_recL hT G δ h0 hmono (i, l) v, hZ] with x h1 h2
  rw [h1, Finset.sum_congr rfl fun j _ => h2 j, ncBlock_sumR_eq hT G hu i l η x]

/-! ## 3. A coordinate of the rebuilt section -/

/-- **A coordinate `λ ∘ η` rebuilt in the disc `i`, on level `n`**: `∑_l λ(e_l) rec_{i,l}`. -/
def ncBlock_evalL (n : ℕ) (lam : E →L[ℝ] ℝ) (i : Fin A.nd) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ l, lam (Module.finBasis ℝ E l) • ncBlock_recL hT G δ h0 hmono n (i, l)

lemma ncBlock_val_evalL (n : ℕ) (lam : E →L[ℝ] ℝ) (i : Fin A.nd) (v : (blocks A δ h0 hmono) n) :
    H.val (ncBlock_evalL hT G δ h0 hmono n lam i v) =
      ∑ l, lam (Module.finBasis ℝ E l) • H.val (ncBlock_recL hT G δ h0 hmono n (i, l) v) := by
  rw [ncBlock_evalL, _root_.sum_apply]
  refine (map_sum (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  rw [smul_apply, map_smul]; rfl

/-- **The rebuilt coordinate on level `n` agrees with level `0` along the inclusions.** -/
lemma ncBlock_val_evalL_toBase (n : ℕ) (lam : E →L[ℝ] ℝ) (i : Fin A.nd)
    (v : (blocks A δ h0 hmono) n) :
    H.val (ncBlock_evalL hT G δ h0 hmono n lam i v) =
      H.val (ncBlock_evalL hT G δ h0 hmono 0 lam i ((blocks A δ h0 hmono).toBase n v)) := by
  rw [ncBlock_val_evalL, ncBlock_val_evalL]
  exact Finset.sum_congr rfl fun l _ => by rw [ncBlock_val_recL_toBase]

lemma ncBlock_sum_crd (lam : E →L[ℝ] ℝ) (w : E) :
    ∑ l, lam (Module.finBasis ℝ E l) * crd l w = lam w := by
  conv_rhs => rw [← (Module.finBasis ℝ E).sum_repr w]
  simp only [map_sum, map_smul, smul_eq_mul, crd, Module.Basis.coord_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

include hu in
/-- **On the representative of a section, the rebuilt coordinate is `χ · λ(η ∘ z_i)`.** -/
theorem ncBlock_evalL_rep {η : Section E X} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (lam : E →L[ℝ] ℝ) (i : Fin A.nd) :
    (H.val (ncBlock_evalL hT G δ h0 hmono 0 lam i v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      chiP x * lam (η (X.discPt (A.center i) (A.ε i) x)) := by
  rw [ncBlock_val_evalL]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun l => lam (Module.finBasis ℝ E l) •
      H.val (ncBlock_recL hT G δ h0 hmono 0 (i, l) v),
    ae_all_iff.2 fun l => Lp.coeFn_smul (lam (Module.finBasis ℝ E l))
      (H.val (ncBlock_recL hT G δ h0 hmono 0 (i, l) v)),
    ae_all_iff.2 fun l => ncBlock_recL_rep hT G δ h0 hmono hu hr i l] with x h1 h2 h3
  rw [h1]
  simp only [fun l => h2 l, Pi.smul_apply, smul_eq_mul, fun l => h3 l]
  rw [← ncBlock_sum_crd lam (η (X.discPt (A.center i) (A.ε i) x)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

end Rec

end GWMemoir
