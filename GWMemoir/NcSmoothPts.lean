import GWMemoir.NonconstFullWitness
import GWMemoir.NcSmoothPtsChart

/-!
# The smooth points of `H^{3,δ₀}_c(S², u*TQ)` are smooth sections; Propositions 4.23 and 4.8

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.23 (p. 118)
and 4.8 (p. 104), for `f = Γ(η, 0)⁻¹ ∂̄_J(η)` on `sphere3`, `Q = ℝ⁴`, `J = jR4`, `u ≡ 0`
(`GWMemoir.NonconstFullCond`).

* `ncSP_block_rep`: every disc block of a smooth point `x` has a continuous representative
  which is `C^∞` on the open strip (`ncSP_exists_smooth_rep`, the Sobolev embedding
  `⋂_m H^{3+m,δ_m} ⊂ C^∞` of `GWMemoir.NcSmoothPtsChart`).
* `ncSP_contMDiff_secTerm`, `ncSP_contMDiff_secOf`: the section
  `secOf ρ φ = ∑_j ρ_j / discCut(p_j) · φ_j(p_j)` built from a partition of unity subordinate to
  the discs is smooth as soon as each `φ_j` is smooth on the open strip.
* `ncSP_isRep_secOp`: the operator `Φ` of `GWMemoir.ChartChangeDensity` sends a tuple of blocks
  with representatives `φ` to the tuple of blocks of `secOf ρ φ`.
* **`ncFull_smoothPts`**: `NcFullSmoothPts`.  `Φ` is the identity on the section space, so
  `x = Φ x` is the tuple of blocks of the smooth section `secOf ρ φ`.
* **`memoir_proposition_4_23_nonconst_full`**: Proposition 4.23 in memoir form, unconditional.
  (`memoir_proposition_4_23_nonconst` of `GWMemoir.NonconstFullProps` is the earlier form at the
  smooth points over the blocks of smooth sections.)
* **`memoir_proposition_4_8_nonconst`**: Proposition 4.8 in memoir form, unconditional.
* `ncSP_witness`: the data exist (weights `δ_n = n + 1`), and for them both propositions hold.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The section built from functions smooth on the strip is smooth -/

section SmoothSec

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m}

/-- **One term of `secOf` is smooth** when `φ` is smooth on the open strip. -/
lemma ncSP_contMDiff_secTerm {ρ : X.S → ℝ} (hρs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ ρ) {z : X.S}
    {ε : ℝ} (hρ : tsupport ρ ⊆ discSet z ε) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ openStrip) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (secTerm ρ z ε φ) := by
  intro y
  by_cases hy : y ∈ discSet z ε
  · have hst : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) ∞ (stripPt z ε) y := by
      have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z) y :=
        contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hy.1)
      exact (contDiff_placeInv z ε).contMDiff.contMDiffAt.comp y h1
    have hne : discCut (stripPt z ε y) ≠ 0 := (discCut_pos hy.2).ne'
    have hS : stripPt z ε y ∈ openStrip := discD_sub hy.2
    have hh : ContDiffAt ℝ ∞ (fun p => (discCut p)⁻¹ * φ p) (stripPt z ε y) :=
      (contDiff_discCut.contDiffAt.inv hne).mul
        (hφ.contDiffAt (isOpen_openStrip.mem_nhds hS))
    have e : secTerm ρ z ε φ = fun y' => ρ y' * ((discCut (stripPt z ε y'))⁻¹ *
        φ (stripPt z ε y')) := by
      funext y'
      simp only [secTerm, div_eq_mul_inv, mul_assoc]
    rw [e]
    exact (hρs y).mul (hh.comp_contMDiffAt hst)
  · have h0 : ρ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hρ h)
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h0] with y' hy'
    simp [secTerm, hy']

variable {u : X.S → Q} (A : SectionAtlas (E := E) X u)

/-- **The section `secOf ρ φ` is smooth** when every `φ_{j,k}` is smooth on the open strip. -/
lemma ncSP_contMDiff_secOf {ρ : Fin A.nd → X.S → ℝ}
    (hρs : ∀ j, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (ρ j))
    (hρ : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j))
    {φ : Fin A.nd × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ}
    (hφ : ∀ jk, ContDiffOn ℝ ∞ (φ jk) openStrip) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (secOf A ρ φ) := by
  set L : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (Module.finBasis ℝ E).equivFun.symm.toLinearMap
  have hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞ fun y kk =>
      ∑ j, secTerm (ρ j) (A.center j) (A.ε j) (φ (j, kk)) y :=
    contMDiff_pi_space.2 fun kk => contMDiff_finsetSum fun j _ =>
      ncSP_contMDiff_secTerm (hρs j) (hρ j) (hφ (j, kk))
  exact L.contDiff.comp_contMDiff hs

end SmoothSec

/-! ## 2. `Φ` of a tuple of blocks with representatives `φ` represents `secOf ρ φ` -/

section Rep

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X)
  {q : Q} {u : X.S → Q} (hu : ∀ x, u x = q) {A : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {ρ : SmoothPartitionOfUnity (Fin A.nd) 𝓘(ℝ, E2) X.S univ}
  {D : Fin A.nd → Fin A.nd → ChartChange}
  (hDK : ∀ i j, (D i j).K = pieceK (ρ j) (A.center i) (A.ε i))
  (hDψ : ∀ i j, ∀ p ∈ (D i j).K,
    (D i j).ψ p = dtrans (A.center i) (A.ε i) (A.center j) (A.ε j) p)
  (hc : ∀ i j, ContDiff ℝ ∞ (coefS (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j)))
  (hs : ∀ i j, tsupport (coefS (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j)) ⊆ (D i j).K)

include hT hu hDK hDψ in
/-- **`Φ w` is the tuple of representatives of `secOf ρ φ`** whenever `φ_{j,k}` represents the
disc block `w_{j,k}`. -/
lemma ncSP_isRep_secOp (hnn : IsEmpty (Fin A.nn)) (w : (blocks A δ h0 hmono) 0)
    (φ : Fin A.nd × Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ)
    (hφ : ∀ ik, (H.val (w.1 ik) : ℝ × ℝ → ℝ) =ᵐ[cyl] φ ik) :
    IsRep (secOf A (fun j => ρ j) φ)
      (secOp δ h0 hmono D (fun i j => coefS (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j))
        hc hs 0 w) := by
  refine ⟨fun i kk => ?_, fun j => isEmptyElim j⟩
  have h1 : ∀ᵐ x ∂cyl, ∀ j, coefS (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j) x *
      H.val (w.1 (j, kk)) ((D i j).ψ x) =
        coefS (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j) x * φ (j, kk) ((D i j).ψ x) :=
    ae_all_iff.2 fun j => ChartChange.comp_congr (hs i j) (hφ (j, kk))
  filter_upwards [coeFn_secOp D _ hc hs w (i, kk), h1] with x hx1 hx2
  refine hx1.trans ?_
  simp only [hx2]
  rw [Finset.sum_congr rfl fun j _ => term_eq hT (hDK i j) (hDψ i j) (φ (j, kk)) x,
    ← Finset.mul_sum, discRep_const hu, crd_secOf]

end Rep

/-! ## 3. The smooth points -/

section Main

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Every disc block of a smooth point is smooth on the open strip**: it has a continuous
representative which is `C^∞` on `ℝ × (0,1)`. -/
lemma ncSP_block_rep (x : (secSc A δ h0 hmono) 0) (hx : x ∈ (secSc A δ h0 hmono).smooth)
    (ik : Fin A.nd × Fin (Module.finrank ℝ Euc4)) :
    ∃ φ : ℝ × ℝ → ℝ, Continuous φ ∧ ContDiffOn ℝ ∞ φ openStrip ∧
      (H.val (x.1.1 ik) : ℝ × ℝ → ℝ) =ᵐ[cyl] φ := by
  refine ncSP_exists_smooth_rep (Neck.δ_nonneg δ h0 hmono) (x.1.1 ik) fun m => ?_
  obtain ⟨y, hy⟩ := (ScScale.mem_smooth_iff _).1 hx m
  refine ⟨y.1.1 ik, ?_⟩
  have e : x.1 = (blocks A δ h0 hmono).toBase m y.1 := by
    rw [← hy]
    exact ScBanach.ofSubspaceScale_coe_toBase _ (isClosed_sectionSpace A δ h0 hmono) m y
  rw [e, val_blocks_toBase]

/-- **`NcFullSmoothPts`: every smooth point of `H^{3,δ₀}_c(S², u*TQ)` is the tuple of blocks of
a smooth section.** -/
theorem ncFull_smoothPts : NcFullSmoothPts A δ h0 hmono := by
  intro x hx
  have hT := sphere3_chartsOnto
  have hu : ∀ y : sphere3.S, (fun _ : sphere3.S => (0 : Euc4)) y = 0 := fun _ => rfl
  obtain ⟨ρ, hρ⟩ := exists_partition (rfl : sphere3.nodes = ∅) hT A
  have hρ' : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j) := hρ
  choose D hDK hDψ using fun i j : Fin A.nd =>
    exists_chartChange hT (ρ := ρ j) (A.ε_pos i).ne' (A.ε_pos j).ne' (hρ' j)
  have hc : ∀ i j, ContDiff ℝ ∞ (coefS (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j)) :=
    fun i j => contDiff_coefS hT (ρ j) _ _ _ _ (hρ' j)
  have hs : ∀ i j, tsupport (coefS (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j)) ⊆
      (D i j).K := fun i j => (hDK i j).symm ▸ tsupport_coefS_sub hT _ _ _ _ _
  have hnn := isEmpty_neck_of_nodes_empty (rfl : sphere3.nodes = ∅) A
  have hS := sectionSpace_eq_of_nodes_empty continuous_const rfl A δ h0 hmono
  choose φ _ hφs hφae using ncSP_block_rep δ h0 hmono x hx
  have hsm := ncSP_contMDiff_secOf A (fun j => (ρ j).contMDiff) hρ' hφs
  refine ⟨secOf A (fun j => ρ j) φ, hsm, Subtype.ext ?_⟩
  have hx' : x.1 ∈ sectionsSub A δ h0 hmono := by rw [← hS]; exact x.2
  have hr := ncSP_isRep_secOp hT hu hDK hDψ hc hs hnn x.1 φ hφae
  rw [secOp_fix hT hu hρ' hDK hDψ hc hs hnn hx'] at hr
  exact ncFull_isRep_unique hnn hr (isRep_smoothBlocks A δ h0 hmono hsm)

/-! ## 4. Propositions 4.23 and 4.8 -/

/-- **Memoir Proposition 4.23, p. 118, for the nonlinear `f`, in memoir form** (`A = 0`, `H` the
section space), unconditional. -/
theorem memoir_proposition_4_23_nonconst_full (hδ : 0 < δ 0) :
    Prop_4_23 univ (ncBlock_F G δ h0 hmono) ⊥ ⊤ (ncFull_isScSmooth G δ h0 hmono) :=
  memoir_proposition_4_23_nonconst_of G δ h0 hmono (ncFull_smoothPts δ h0 hmono) hδ

/-- **Memoir Proposition 4.8, p. 104, for the nonlinear `f`, in memoir form**, unconditional:
`f` is sc-smooth and `f − f(0)` is conjugated near `0` to a basic germ. -/
theorem memoir_proposition_4_8_nonconst (hδ : 0 < δ 0) :
    Prop_4_8 univ (ncBlock_F G δ h0 hmono) :=
  memoir_proposition_4_8_nonconst_of G δ h0 hmono (ncFull_smoothPts δ h0 hmono) hδ

end Main

/-- **Witness**: an atlas and gluing data exist, and for them and the weights `δ_n = n + 1`,
Propositions 4.23 and 4.8 hold for the nonlinear `f` in memoir form. -/
theorem ncSP_witness :
    ∃ (A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))) (G : GlueData A),
      Prop_4_23 univ (ncBlock_F G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono) ⊥ ⊤
          (ncFull_isScSmooth G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono) ∧
        Prop_4_8 univ (ncBlock_F G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono) := by
  obtain ⟨A⟩ := sphere3_sectionAtlas (E := Euc4) (0 : Euc4)
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  exact ⟨A, G, memoir_proposition_4_23_nonconst_full G _ _ _ ncFull_δ_pos,
    memoir_proposition_4_8_nonconst G _ _ _ ncFull_δ_pos⟩

end GWMemoir
