import GWMemoir.AtlasIndSec

/-!
# The fibre spaces at a nonconstant centre: change of atlas and density

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7) and §2.4
(p. 51): the fibre of `W` over `u`, the `(0,1)`-forms of class `(2, δ₀)` anti-linear off the
nodes, normed by finitely many semi-norms in disc charts, for a smooth `u` which need not lie in
one chart of `Q`.

For two atlases `A`, `B` of one smooth `u` on a surface without nodes whose charts are onto `ℝ²`:

* `aForm`: the coefficients of the change of atlas on the forms, `coef` (the change of disc
  charts, with the derivative of the transition) times `qMat` (the change of charts of `Q`);
  smooth when the discs of `A` lie in the charts (`contDiff_aForm`).
* `fTOp`: `(Tv)_{i,d,k} = ∑_{j,d',l} a · (v_{j,d',l} ∘ trans_{ij})` from the fibre blocks of `B` to
  those of `A`, at every level, an sc-operator (`fTSc`); **`fTOp_isFormRep`**: it maps the
  representatives of a form `ξ` in `B` to the representatives of the same `ξ` in `A`.
* `twistU J ξ = J(u) ∘ ξ ∘ j`, `projU J ξ = ½ (ξ + twistU J ξ)`: the projection to the forms
  anti-linear for the varying `J(u(y))`.  In a disc chart it acts by the coefficients `aPU`,
  `χ · e_k*(J_c e_{k'}) · j_{d'd}`, with `J_c` the matrix of `J` along `u` in the chart at `u(z_i)`
  (`qJMat`, smooth by `contMDiffAt_qJMat`); `formDiscRep_twistU`.
* `testFormU`: the form of a tuple of test functions in one disc chart, moved from the chart of
  `Q` at `u(z_j)` to the tangent space at `u(y)`.
* **`formsDense_of_discsInCharts`**: `FormsDense J A` for every atlas `A` of a smooth `u` whose
  discs lie in the charts, and every almost complex structure `J`.  The operator is
  `Φ = ½ (G + P G)`, `G` the change of charts (`fTOp` with `B = A`) and `P` the projection.
* **`exists_fibreIso`**: two such atlases give sc-isomorphic fibres, `fibreSc J A ≅ fibreSc J B`,
  by an isomorphism that maps the representatives of each form in `A` to the representatives of
  the same form in `B`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The coefficients of the change of atlas -/

section Coef

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

variable (A B : SectionAtlas (E := E) X u)

/-- The coefficient `coef · e_k*(Γ_{u(z_j)→u(z_i)} e_l)` of the change of atlas on the forms. -/
def aForm (ρ : Fin B.nd → X.S → ℝ) (o : Ix A) (t : Ix B) (p : ℝ × ℝ) : ℝ :=
  coef (ρ t.1) (A.center o.1) (A.ε o.1) (B.center t.1) (B.ε t.1) o.2.1 t.2.1 p *
    qMat u (A.center o.1) (A.ε o.1) (B.center t.1) o.2.2 t.2.2 p

variable {A B}

include hT in
lemma tsupport_aForm (ρ : Fin B.nd → X.S → ℝ) (o : Ix A) (t : Ix B) :
    tsupport (aForm A B ρ o t) ⊆ pieceK (ρ t.1) (A.center o.1) (A.ε o.1) :=
  (tsupport_mul_subset_left).trans (tsupport_coef_sub hT _ _ _ _ _ _ _)

include hT hu in
lemma contDiff_aForm (hA : DiscsInCharts A) (ρ : Fin B.nd → C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯)
    (hρ : ∀ j, tsupport (ρ j) ⊆ discSet (B.center j) (B.ε j)) (o : Ix A) (t : Ix B) :
    ContDiff ℝ ∞ (aForm A B (fun j => ρ j) o t) := by
  refine contDiff_mul_of_compact (contDiff_coef hT (ρ t.1) _ _ _ _ (hρ t.1) _ _)
    (fun p hp => image_eq_zero_of_notMem_tsupport fun h =>
      hp (tsupport_coef_sub hT _ _ _ _ _ _ _ h))
    (isCompact_pieceK hT _ _ _).isClosed (isOpen_qDom hT hu _ _ _) (fun p hp => ?_)
    (contDiffOn_qMat hT hu _ _ _ _ _)
  exact ⟨hA o.1 p (closedDisc_sub_KP hp.1), mem_source_of_mem_discSet B t.1 (hρ t.1 hp.2)⟩

end Coef

/-! ## 2. One piece of the change of atlas -/

section Piece

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
  {A B : SectionAtlas (E := E) X u}

include hT in
/-- One piece of the change of atlas on the forms, summed over the directions and coordinates of
`B`. -/
lemma fpiece_eq {i : Fin A.nd} {j : Fin B.nd} {ρ : Fin B.nd → X.S → ℝ}
    (hρ : tsupport (ρ j) ⊆ discSet (B.center j) (B.ε j)) {D : ChartChange}
    (hDK : D.K = pieceK (ρ j) (A.center i) (A.ε i))
    (hDψ : ∀ p ∈ D.K, D.ψ p = dtrans (A.center i) (A.ε i) (B.center j) (B.ε j) p)
    (d : Fin 2) (k : Fin (Module.finrank ℝ E)) (ξ : Form E X) (p : ℝ × ℝ) :
    ∑ s : Fin 2 × Fin (Module.finrank ℝ E), aForm A B ρ (i, d, k) (j, s.1, s.2) p *
        formDiscRep B j s.1 s.2 ξ (D.ψ p) =
      ρ j (X.discPt (A.center i) (A.ε i) p) * formDiscRep A i d k ξ p := by
  set z := X.discPt (A.center i) (A.ε i) p with hz
  by_cases hp : p ∈ pieceK (ρ j) (A.center i) (A.ε i)
  · have hpD := pieceK_sub hρ hp
    have hy := discPt_trans (B.ε_pos j).ne' (pieceDom_sub hpD).1
    have hne := (discCut_pos (pieceDom_sub hpD).2).ne'
    rw [hDψ p (hDK ▸ hp)]
    by_cases hc : discCut p = 0
    · simp [aForm, coef, formDiscRep, hc]
    have hzi : u z ∈ (extChartAt 𝓘(ℝ, E) (u (A.center i))).source :=
      (A.disc_chart i p (discD_of_discCut_ne hc)).2
    have hzj : u z ∈ (extChartAt 𝓘(ℝ, E) (u (B.center j))).source :=
      mem_source_of_mem_discSet B j (hρ hp.2)
    have hzjS : z ∈ (extChartAt 𝓘(ℝ, E2) (B.center j)).source := (hρ hp.2).1
    -- the vectors of `S` and the linear form on them
    set w := tangentCoordChange 𝓘(ℝ, E2) (A.center i) (B.center j) z (EuclideanSpace.single d 1)
    set L : E2 →L[ℝ] E := (tangentCoordChange 𝓘(ℝ, E) (u z) (u (A.center i)) (u z)).comp
      ((ξ z).comp (tangentCoordChange 𝓘(ℝ, E2) (B.center j) z z))
    have e1 : ∀ s : Fin 2 × Fin (Module.finrank ℝ E), aForm A B ρ (i, d, k) (j, s.1, s.2) p *
        formDiscRep B j s.1 s.2 ξ (dtrans (A.center i) (A.ε i) (B.center j) (B.ε j) p) =
        discCut p * ρ j z * (w s.1 * (qMat u (A.center i) (A.ε i) (B.center j) k s.2 p *
          crd s.2 (formAt u (B.center j) ξ z (EuclideanSpace.single s.1 1)))) := by
      intro s
      simp only [aForm, coef, formDiscRep, hy, w]
      rw [tcc_eq hT (A.center i) (B.center j) (A.ε i) p]
      field_simp
      rw [hz]; ring
    rw [Finset.sum_congr rfl fun s _ => e1 s, ← Finset.mul_sum, Fintype.sum_prod_type]
    have e2 : ∀ d' : Fin 2, ∑ l, w d' * (qMat u (A.center i) (A.ε i) (B.center j) k l p *
        crd l (formAt u (B.center j) ξ z (EuclideanSpace.single d' 1))) =
        w d' * crd k (L (EuclideanSpace.single d' 1)) := by
      intro d'
      rw [← Finset.mul_sum]
      simp only [qMat, formAt, L, ContinuousLinearMap.comp_apply]
      rw [sum_crd_basis, tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hzj⟩, hzi⟩]
    rw [Finset.sum_congr rfl fun d' _ => e2 d']
    have e3 := sum_fin2_coord w ((crd k).toContinuousLinearMap.comp L)
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap'] at e3
    rw [e3]
    simp only [L, w, ContinuousLinearMap.comp_apply]
    rw [tangentCoordChange_comp ⟨⟨discPt_mem_source hT (A.center i) (A.ε i) p, hzjS⟩,
      mem_extChartAt_source _⟩]
    simp only [formDiscRep, formAt, ContinuousLinearMap.comp_apply, hz]
    ring
  · have h0 : ∀ s : Fin 2 × Fin (Module.finrank ℝ E), aForm A B ρ (i, d, k) (j, s.1, s.2) p = 0 :=
      fun s => image_eq_zero_of_notMem_tsupport fun h =>
        hp (tsupport_aForm hT ρ (i, d, k) (j, s.1, s.2) h)
    simp only [h0, zero_mul, Finset.sum_const_zero]
    by_cases hcd : p ∈ closedDisc
    · have : ρ j z = 0 := image_eq_zero_of_notMem_tsupport fun h => hp ⟨hcd, h⟩
      rw [this, zero_mul]
    · simp [formDiscRep, discCut_eq_zero hcd]

end Piece

/-! ## 3. The operator between the fibre blocks of two atlases -/

section Operator

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A B : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable (D : Fin A.nd → Fin B.nd → ChartChange) (a : Ix A → Ix B → ℝ × ℝ → ℝ)
  (hc : ∀ o t, ContDiff ℝ ∞ (a o t)) (hs : ∀ o t, tsupport (a o t) ⊆ (D o.1 t.1).K)

variable (δ h0 hmono) in
/-- The disc block `o` of `T`: `v ↦ ∑_t a_{o,t} · (v_t ∘ ψ_{o,t})`. -/
def fTBlock (n : ℕ) (o : Ix A) :
    (fibreBlocks B δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ t, ((D o.1 t.1).op (2 + n) (Neck.δ_nonneg δ h0 hmono n) (hc o t) (hs o t)
      (Neck.δ_nonneg δ h0 hmono n)).comp
        ((ContinuousLinearMap.proj t).comp (ContinuousLinearMap.fst ℝ _ _))

variable (δ h0 hmono) in
/-- `T`: from the fibre blocks of `B` to those of `A`, `0` on the neck blocks. -/
def fTOp (n : ℕ) : (fibreBlocks B δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => fTBlock δ h0 hmono D a hc hs n o).prod 0

lemma val_fTOp (n : ℕ) (v : (fibreBlocks B δ h0 hmono) n) (o : Ix A) :
    H.val ((fTOp δ h0 hmono D a hc hs n v).1 o) =
      ∑ t, (D o.1 t.1).compMul (a o t) (H.val (v.1 t)) := by
  have e1 : (fTOp δ h0 hmono D a hc hs n v).1 o = ∑ t, (D o.1 t.1).op (2 + n)
      (Neck.δ_nonneg δ h0 hmono n) (hc o t) (hs o t) (Neck.δ_nonneg δ h0 hmono n) (v.1 t) := by
    change fTBlock δ h0 hmono D a hc hs n o v = _
    rw [fTBlock, _root_.sum_apply]
    rfl
  rw [e1]
  refine (map_sum (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun t _ => ?_)
  exact ChartChange.val_op (hc o t) (hs o t) (Neck.δ_nonneg δ h0 hmono n) _

lemma toBase_fTOp (hnn : IsEmpty (Fin A.nn)) (n : ℕ) (v : (fibreBlocks B δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (fTOp δ h0 hmono D a hc hs n v) =
      fTOp δ h0 hmono D a hc hs 0 ((fibreBlocks B δ h0 hmono).toBase n v) := by
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_fibre_toBase n _ o).trans ?_).trans (val_fTOp D a hc hs 0 _ o).symm
  rw [val_fTOp]
  exact Finset.sum_congr rfl fun t _ => by rw [val_fibre_toBase]

lemma coeFn_fTOp (v : (fibreBlocks B δ h0 hmono) 0) (o : Ix A) :
    (H.val ((fTOp δ h0 hmono D a hc hs 0 v).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ t, a o t x * H.val (v.1 t) ((D o.1 t.1).ψ x) := by
  rw [val_fTOp]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun t => (D o.1 t.1).compMul (a o t) (H.val (v.1 t)),
    ae_all_iff.2 fun t : Ix B => (D o.1 t.1).coeFn_compMul (hc o t).continuous (hs o t)
      (H.val (v.1 t))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun t _ => h2 t

variable (δ h0 hmono) in
/-- `T` as an sc-operator. -/
def fTSc (hnn : IsEmpty (Fin A.nn)) :
    ScOperator (fibreBlocks B δ h0 hmono) (fibreBlocks A δ h0 hmono) :=
  IsScOperator.toScOperator (T₀ := fTOp δ h0 hmono D a hc hs 0)
    fun n => ⟨fTOp δ h0 hmono D a hc hs n, toBase_fTOp D a hc hs hnn n⟩

lemma fTSc_zero (hnn : IsEmpty (Fin A.nn)) :
    fTSc δ h0 hmono D a hc hs hnn 0 = fTOp δ h0 hmono D a hc hs 0 :=
  IsScOperator.toScOperator_zero _

end Operator

/-! ## 4. The change of atlas on representatives -/

section Rep

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
  {A B : SectionAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {ρ : SmoothPartitionOfUnity (Fin B.nd) 𝓘(ℝ, E2) X.S univ}
  (hρ : ∀ j, tsupport (ρ j) ⊆ discSet (B.center j) (B.ε j))
  {D : Fin A.nd → Fin B.nd → ChartChange}
  (hDK : ∀ i j, (D i j).K = pieceK (ρ j) (A.center i) (A.ε i))
  (hDψ : ∀ i j, ∀ p ∈ (D i j).K,
    (D i j).ψ p = dtrans (A.center i) (A.ε i) (B.center j) (B.ε j) p)
  (hc : ∀ o t, ContDiff ℝ ∞ (aForm A B (fun j => ρ j) o t))
  (hs : ∀ o t, tsupport (aForm A B (fun j => ρ j) o t) ⊆ (D o.1 t.1).K)

include hT hρ hDK hDψ in
/-- The change of atlas applied to a tuple agreeing, on each piece, with the representatives in
`B` of forms `ξ_j`: the result is `∑_j ρ_j · ` (the representative in `A` of `ξ_j`). -/
lemma fT_ae {v : (fibreBlocks B δ h0 hmono) 0} (ξs : Fin B.nd → Form E X)
    (hv : ∀ o t, (fun x => aForm A B (fun j => ρ j) o t x * H.val (v.1 t) ((D o.1 t.1).ψ x))
      =ᵐ[cyl] fun x => aForm A B (fun j => ρ j) o t x *
        formDiscRep B t.1 t.2.1 t.2.2 (ξs t.1) ((D o.1 t.1).ψ x))
    (o : Ix A) :
    (H.val ((fTOp δ h0 hmono D (aForm A B fun j => ρ j) hc hs 0 v).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ j, ρ j (X.discPt (A.center o.1) (A.ε o.1) x) *
        formDiscRep A o.1 o.2.1 o.2.2 (ξs j) x := by
  filter_upwards [coeFn_fTOp D _ hc hs v o, ae_all_iff.2 (hv o)] with x h1 h2
  rw [h1, Finset.sum_congr rfl fun t _ => h2 t, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ =>
    fpiece_eq (ρ := fun j => ρ j) hT (hρ j) (hDK o.1 j) (hDψ o.1 j) o.2.1 o.2.2 (ξs j) x

include hT hρ hDK hDψ in
/-- **`T` maps the representatives of `ξ` in `B` to the representatives of `ξ` in `A`.** -/
theorem fTOp_isFormRep (hnn : IsEmpty (Fin A.nn)) {ξ : Form E X}
    {v : (fibreBlocks B δ h0 hmono) 0} (hv : IsFormRep ξ v) :
    IsFormRep (A := A) ξ (fTOp δ h0 hmono D (aForm A B fun j => ρ j) hc hs 0 v) := by
  refine ⟨fun i d k => ?_, fun j => isEmptyElim j⟩
  refine (fT_ae hT hρ hDK hDψ hc hs (fun _ => ξ)
    (fun o t => ChartChange.comp_congr (hs o t) (hv.1 t.1 t.2.1 t.2.2)) (i, d, k)).trans
    (Eventually.of_forall fun x => ?_)
  change ∑ j, ρ j _ * _ = _
  rw [← Finset.sum_mul]
  have h := ρ.sum_eq_one (x := X.discPt (A.center i) (A.ε i) x) (mem_univ _)
  rw [finsum_eq_sum_of_fintype] at h
  rw [h, one_mul]

end Rep

/-! ## 5. The projection to the anti-linear forms along `u` -/

section Projection

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  (J : AlmostComplexStructure E Q)
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

variable (u) in
/-- `ξ ↦ J(u) ∘ ξ ∘ j`. -/
def twistU (ξ : Form E X) : Form E X := fun y => (J.J (u y)).comp ((ξ y).comp (X.j.J y))

variable (u) in
/-- The projection `ξ ↦ ½ (ξ + J(u) ∘ ξ ∘ j)` to the forms anti-linear along `u`. -/
def projU (ξ : Form E X) : Form E X := (1 / 2 : ℝ) • (ξ + twistU J u ξ)

lemma projU_apply (ξ : Form E X) (y : X.S) : projU J u ξ y = projF (J.J (u y)) ξ y := rfl

lemma projU_mem (ξ : Form E X) (y : X.S) : projU J u ξ y ∈ X.antiLinearForms J (u y) y := by
  rw [projU_apply]; exact projF_mem J (u y) ξ y

lemma projU_of_mem {ξ : Form E X} {y : X.S} (h : ξ y ∈ X.antiLinearForms J (u y) y) :
    projU J u ξ y = ξ y := by
  rw [projU_apply]; exact projF_of_mem h

variable (A : SectionAtlas (E := E) X u)

/-- The coefficient of the projection in the disc chart `i`: `χ · e_k*(J_c e_{k'}) · j_{d'd}`,
`J_c` the matrix of `J(u)` in the chart at `u(z_i)`. -/
def aPU (o : Ix A) (t : Fin 2 × Fin (Module.finrank ℝ E)) (p : ℝ × ℝ) : ℝ :=
  chiP p * (crd o.2.2 (qJMat J (u (A.center o.1)) (u (X.discPt (A.center o.1) (A.ε o.1) p))
    (Module.finBasis ℝ E t.2)) *
      (jMat (A.center o.1) (X.discPt (A.center o.1) (A.ε o.1) p) (EuclideanSpace.single o.2.1 1))
        t.1)

variable {A}

include hT hu in
lemma contDiff_aPU (hA : DiscsInCharts A) (o : Ix A) (t : Fin 2 × Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞ (aPU J A o t) := by
  refine contDiff_mul_of_compact contDiff_chiP (fun p hp => image_eq_zero_of_notMem_tsupport hp)
    (isClosed_tsupport _) ((isOpen_extChartAt_source _).preimage
      (hu.continuous.comp (continuous_discPt hT _ _)))
    (fun p hp => hA o.1 p (tsupport_chiP hp)) ?_
  refine ContDiffOn.mul ?_ ?_
  · exact (contDiff_crd _).comp_contDiffOn
      ((contDiffOn_qJMat_disc J hT hu _ _).clm_apply contDiffOn_const)
  · exact ((EuclideanSpace.proj t.1 : E2 →L[ℝ] ℝ).contDiff.comp
      ((contDiff_jMat hT _ _).clm_apply contDiff_const)).contDiffOn

lemma tsupport_aPU (o : Ix A) (t : Fin 2 × Fin (Module.finrank ℝ E)) :
    tsupport (aPU J A o t) ⊆ idCC.K :=
  (tsupport_mul_subset_left).trans tsupport_chiP

include hT in
/-- The representative of `J(u) ∘ ξ ∘ j` is `∑ aPU ·` the representative of `ξ`. -/
lemma formDiscRep_twistU (ξ : Form E X) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E)) (x : ℝ × ℝ) :
    formDiscRep A i d k (twistU J u ξ) x = ∑ t : Fin 2 × Fin (Module.finrank ℝ E),
      aPU J A (i, d, k) t x * formDiscRep A i t.1 t.2 ξ x := by
  set z := X.discPt (A.center i) (A.ε i) x with hz
  by_cases hc : discCut x = 0
  · simp [formDiscRep, hc]
  have hD := discD_of_discCut_ne hc
  have hzi : u z ∈ (extChartAt 𝓘(ℝ, E) (u (A.center i))).source := (A.disc_chart i x hD).2
  have hy := discPt_mem_source hT (A.center i) (A.ε i) x
  have hchi : chiP x = 1 := Real.smoothTransition.one_of_one_le (by
    simp only [discD, mem_ofPred_eq] at hD; linarith)
  set Γ := tangentCoordChange 𝓘(ℝ, E) (u z) (u (A.center i)) (u z)
  set T := tangentCoordChange 𝓘(ℝ, E2) (A.center i) z z
  -- the vectors of `S`
  have e1 : T (jMat (A.center i) z (EuclideanSpace.single d 1)) =
      X.j.J z (T (EuclideanSpace.single d 1)) := tcc_jMat hy _
  have e2 : ∀ k', crd k' (Γ (ξ z (X.j.J z (T (EuclideanSpace.single d 1))))) =
      ∑ d' : Fin 2, (jMat (A.center i) z (EuclideanSpace.single d 1)) d' *
        crd k' (Γ (ξ z (T (EuclideanSpace.single d' 1)))) := by
    intro k'
    have := sum_fin2_coord (jMat (A.center i) z (EuclideanSpace.single d 1))
      ((crd k').toContinuousLinearMap.comp (Γ.comp ((ξ z).comp T)))
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap'] at this
    rw [this, e1]
  have e3 : crd k (Γ (J.J (u z) (ξ z (X.j.J z (T (EuclideanSpace.single d 1)))))) =
      ∑ k', crd k (qJMat J (u (A.center i)) (u z) (Module.finBasis ℝ E k')) *
        crd k' (Γ (ξ z (X.j.J z (T (EuclideanSpace.single d 1))))) := by
    rw [sum_crd_basis, tcc_qJMat J hzi]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [formDiscRep, twistU, formAt, ContinuousLinearMap.comp_apply, aPU, hchi, one_mul]
  change discCut x * crd k (Γ (J.J (u z) (ξ z (X.j.J z (T (EuclideanSpace.single d 1)))))) = _
  rw [e3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [e2 k', Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d' _ => ?_
  ring

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

include hT in
/-- The projection operator applied to a representative of `ξ` is the representative of
`J(u) ∘ ξ ∘ j`. -/
lemma PU_rep (hnn : IsEmpty (Fin A.nn)) (hcP : ∀ o t, ContDiff ℝ ∞ (aPU J A o t))
    (hsP : ∀ o t, tsupport (aPU J A o t) ⊆ ((fun _ _ => idCC) o t : ChartChange).K)
    {ξ : Form E X} {v : (fibreBlocks A δ h0 hmono) 0} (hv : IsFormRep ξ v) :
    IsFormRep (twistU J u ξ) (fOp δ h0 hmono (fun _ _ => idCC) (aPU J A) hcP hsP (srcP A) 0 v) := by
  refine ⟨fun i d k => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_fOp _ _ hcP hsP _ v (i, d, k),
    ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E) => hv.1 i t.1 t.2] with x h1 h2
  refine h1.trans ?_
  rw [formDiscRep_twistU J hT]
  exact Finset.sum_congr rfl fun t _ => congrArg (aPU J A (i, d, k) t x * ·) (h2 t)

end Projection

/-! ## 6. Forms from test functions -/

section TestForms

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
  (A : SectionAtlas (E := E) X u)

/-- The form of the test functions `φ_{j,·,·}` in the disc chart `j`, moved from the chart of `Q`
at `u(z_j)` to the tangent space at `u(y)`. -/
def testFormU (φ : Ix A → ℝ × ℝ → ℝ) (j : Fin A.nd) : Form E X := fun y =>
  (tangentCoordChange 𝓘(ℝ, E) (u (A.center j)) (u y) (u y)).comp (testForm A φ j y)

variable {A}

include hT in
/-- Where the cut-off does not vanish, the representative of `testFormU` is the test function. -/
lemma formDiscRep_testFormU (φ : Ix A → ℝ × ℝ → ℝ) (j : Fin A.nd) (d' : Fin 2)
    (k : Fin (Module.finrank ℝ E)) {x : ℝ × ℝ} (hx : discCut x ≠ 0) :
    formDiscRep A j d' k (testFormU A φ j) x = φ (j, d', k) x := by
  have hy := discPt_mem_source hT (A.center j) (A.ε j) x
  have hzj := (A.disc_chart j x (discD_of_discCut_ne hx)).2
  have hs : stripPt (A.center j) (A.ε j) (X.discPt (A.center j) (A.ε j) x) = x := by
    rw [stripPt, extChartAt_discPt hT, placeInv_place _ (A.ε_pos j).ne']
  have hT2 : ∀ w, tangentCoordChange 𝓘(ℝ, E2) (X.discPt (A.center j) (A.ε j) x) (A.center j)
      (X.discPt (A.center j) (A.ε j) x) (tangentCoordChange 𝓘(ℝ, E2) (A.center j)
        (X.discPt (A.center j) (A.ε j) x) (X.discPt (A.center j) (A.ε j) x) w) = w := fun w => by
    rw [tangentCoordChange_comp ⟨⟨hy, mem_extChartAt_source _⟩, hy⟩, tangentCoordChange_self hy]
  have hQ : ∀ w, tangentCoordChange 𝓘(ℝ, E) (u (X.discPt (A.center j) (A.ε j) x))
      (u (A.center j)) (u (X.discPt (A.center j) (A.ε j) x))
      (tangentCoordChange 𝓘(ℝ, E) (u (A.center j)) (u (X.discPt (A.center j) (A.ε j) x))
        (u (X.discPt (A.center j) (A.ε j) x)) w) = w := fun w => by
    rw [tangentCoordChange_comp ⟨⟨hzj, mem_extChartAt_source _⟩, hzj⟩,
      tangentCoordChange_self hzj]
  simp only [formDiscRep, formAt, testFormU, ContinuousLinearMap.comp_apply, hQ, testForm, hs,
    smul_apply, LinearMap.coe_toContinuousLinearMap', map_smul,
    LinearEquiv.coe_coe, crd_symm, ContinuousLinearMap.pi_apply, FunLike.coe_sum,
    Finset.sum_apply, hT2, smul_eq_mul]
  simp
  field_simp

lemma formDiscRep_sumU (ρ : Fin A.nd → X.S → ℝ) (ξs : Fin A.nd → Form E X) (i : Fin A.nd)
    (d : Fin 2) (k : Fin (Module.finrank ℝ E)) (x : ℝ × ℝ) :
    formDiscRep A i d k (fun y => ∑ j, ρ j y • ξs j y) x =
      ∑ j, ρ j (X.discPt (A.center i) (A.ε i) x) * formDiscRep A i d k (ξs j) x := by
  simp only [formDiscRep, formAt, ContinuousLinearMap.comp_apply,
    FunLike.coe_sum, Finset.sum_apply, smul_apply, map_sum,
    map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end TestForms

/-! ## 7. Density and the change of atlas -/

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q}
variable (hX : X.nodes = ∅) (hT : ChartsOnto X) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

include hX hT hu in
/-- **The change of atlas for the forms** (Memoir pp. 7, 51): for two atlases `A`, `B` of a
smooth `u` on a surface without nodes whose charts are onto `ℝ²`, with the discs of `A` in the
charts, there is an sc-operator from the fibre blocks of `B` to those of `A` mapping the
representatives of each form in `B` to the representatives of the same form in `A`. -/
theorem exists_fibreTransfer (A B : SectionAtlas (E := E) X u) (hA : DiscsInCharts A)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ∃ T : ScOperator (fibreBlocks B δ h0 hmono) (fibreBlocks A δ h0 hmono),
      ∀ (ξ : Form E X) (v : (fibreBlocks B δ h0 hmono) 0), IsFormRep ξ v →
        IsFormRep (A := A) ξ (T 0 v) := by
  obtain ⟨ρ, hρ⟩ := exists_partition hX hT B
  have hρ' : ∀ j, tsupport (ρ j) ⊆ discSet (B.center j) (B.ε j) := hρ
  choose D hDK hDψ using fun (i : Fin A.nd) (j : Fin B.nd) =>
    exists_chartChange hT (ρ := ρ j) (z := A.center i) (A.ε_pos i).ne' (B.ε_pos j).ne' (hρ' j)
  have hc : ∀ o t, ContDiff ℝ ∞ (aForm A B (fun j => ρ j) o t) :=
    fun o t => contDiff_aForm hT hu hA (fun j => ρ j) hρ' o t
  have hs : ∀ o t, tsupport (aForm A B (fun j => ρ j) o t) ⊆ (D o.1 t.1).K :=
    fun o t => (tsupport_aForm hT (fun j => ρ j) o t).trans (hDK o.1 t.1).symm.subset
  have hnn := isEmpty_neck_of_nodes_empty hX A
  refine ⟨fTSc δ h0 hmono D _ hc hs hnn, fun ξ v hv => ?_⟩
  rw [fTSc_zero]
  exact fTOp_isFormRep hT hρ' hDK hDψ hc hs hnn hv

include hX hT hu in
/-- **The smooth forms are dense at a nonconstant centre** (Memoir p. 51, the fibre `H^{2,δ₀}` of
`W` over `u` is an sc-subspace of the block space): on a surface without nodes whose charts are
onto `ℝ²`, for a smooth `u`, any almost complex structure and any atlas whose discs lie in the
charts of `Q`, `FormsDense`. -/
theorem formsDense_of_discsInCharts (J : AlmostComplexStructure E Q)
    (A : SectionAtlas (E := E) X u) (hA : DiscsInCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) : FormsDense J A δ h0 hmono := by
  obtain ⟨ρ, hρ⟩ := exists_partition hX hT A
  have hρ' : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j) := hρ
  choose D hDK hDψ using fun (i j : Fin A.nd) =>
    exists_chartChange hT (ρ := ρ j) (z := A.center i) (A.ε_pos i).ne' (A.ε_pos j).ne' (hρ' j)
  have hcG : ∀ o t, ContDiff ℝ ∞ (aForm A A (fun j => ρ j) o t) :=
    fun o t => contDiff_aForm hT hu hA (fun j => ρ j) hρ' o t
  have hsG : ∀ o t, tsupport (aForm A A (fun j => ρ j) o t) ⊆ (D o.1 t.1).K :=
    fun o t => (tsupport_aForm hT (fun j => ρ j) o t).trans (hDK o.1 t.1).symm.subset
  have hcP : ∀ o t, ContDiff ℝ ∞ (aPU J A o t) := fun o t => contDiff_aPU J hT hu hA o t
  have hsP : ∀ o t, tsupport (aPU J A o t) ⊆ ((fun _ _ => idCC) o t : ChartChange).K :=
    fun o t => tsupport_aPU J o t
  have hnn := isEmpty_neck_of_nodes_empty hX A
  set G := fTOp δ h0 hmono D (aForm A A fun j => ρ j) hcG hsG with hG
  set P := fOp δ h0 hmono (fun _ _ => idCC) (aPU J A) hcP hsP (srcP A) with hP
  set Φ : ∀ n, (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
    fun n => (1 / 2 : ℝ) • (G n + (P n).comp (G n)) with hΦ
  have hΦb : ∀ n v, (fibreBlocks A δ h0 hmono).toBase n (Φ n v) =
      Φ 0 ((fibreBlocks A δ h0 hmono).toBase n v) := by
    intro n v
    simp only [hΦ, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      ContinuousLinearMap.comp_apply, map_smul, map_add, hG, hP, toBase_fOp _ _ _ _ _ hnn,
      toBase_fTOp _ _ _ _ hnn]
  have hrep : ∀ ξ v, IsFormRep ξ (G 0 v) → IsFormRep (projU J u ξ) (Φ 0 v) := fun ξ v hv =>
    (hv.add (PU_rep J hT hnn hcP hsP hv)).smul (1 / 2 : ℝ)
  have hfix : ∀ v ∈ formsSub J A δ h0 hmono, Φ 0 v = v := by
    rintro v ⟨ξ, ha, hv⟩
    have hp : projU J u ξ = ξ := funext fun y => projU_of_mem J (ha y (by rw [hX]; simp))
    have h := hrep ξ v (fTOp_isFormRep hT hρ' hDK hDψ hcG hsG hnn hv)
    rw [hp] at h
    exact h.unique hv
  have htest : ∀ w : (fibreBlocks A δ h0 hmono) 0,
      (∀ o, ∃ φ, ∃ hφ : IsTest φ, w.1 o = toH (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ) →
        Φ 0 w ∈ formsSub J A δ h0 hmono := by
    intro w hw
    choose φ hφ hwφ using hw
    have hG' : IsFormRep (fun y => ∑ j, ρ j y • testFormU A φ j y) (G 0 w) := by
      refine ⟨fun i d k => ?_, fun j => isEmptyElim j⟩
      refine (fT_ae hT hρ' hDK hDψ hcG hsG (fun j => testFormU A φ j) (fun o t => ?_)
        (i, d, k)).trans (Eventually.of_forall fun x =>
          (formDiscRep_sumU (fun j => ρ j) _ i d k x).symm)
      refine (ChartChange.comp_congr (hsG o t) (f' := φ t) (by
        rw [hwφ t]; exact MemLp.coeFn_toLp ((hφ _).memLp 2))).trans
        (Eventually.of_forall fun x => ?_)
      change aForm A A (fun j => ρ j) o t x * φ t ((D o.1 t.1).ψ x) =
        aForm A A (fun j => ρ j) o t x *
          formDiscRep A t.1 t.2.1 t.2.2 (testFormU A φ t.1) ((D o.1 t.1).ψ x)
      by_cases hx : aForm A A (fun j => ρ j) o t x = 0
      · rw [hx, zero_mul, zero_mul]
      have hxK : x ∈ pieceK (ρ t.1) (A.center o.1) (A.ε o.1) :=
        tsupport_aForm hT _ o t (subset_tsupport _ hx)
      have hxD := pieceK_sub (hρ' t.1) hxK
      rw [hDψ o.1 t.1 x ((hDK o.1 t.1).symm ▸ hxK),
        formDiscRep_testFormU hT φ t.1 t.2.1 t.2.2 (discCut_pos (pieceDom_sub hxD).2).ne']
    exact ⟨projU J u _, fun y _ => projU_mem J _ y, hrep _ w hG'⟩
  let T : Set ((fibreBlocks A δ h0 hmono) 0) :=
    (univ.pi fun _ => {g : (Neck.scCylOff 2 δ h0 hmono) 0 |
      ∃ φ, ∃ hφ : IsTest φ, g = toH (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ}) ×ˢ univ
  have hd : Dense T :=
    (dense_pi univ fun _ _ => dense_test (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)).prod dense_univ
  have hmem : ∀ w, Φ 0 w ∈ fibreSpace J A δ h0 hmono := by
    intro w
    have h1 : Φ 0 w ∈ closure (Φ 0 '' T) :=
      image_closure_subset_closure_image (Φ 0).continuous ⟨w, hd w, rfl⟩
    refine closure_minimal (image_subset_iff.2 fun w hw => ?_)
      (isClosed_fibreSpace J A δ h0 hmono) h1
    exact formsSub_le J A δ h0 hmono (htest w fun o => hw.1 o (mem_univ _))
  have hfixF : ∀ v ∈ (fibreSpace J A δ h0 hmono : Set ((fibreBlocks A δ h0 hmono) 0)),
      Φ 0 v = v := by
    intro v hv
    rw [fibreSpace, Submodule.topologicalClosure_coe] at hv
    exact (show EqOn (Φ 0) id (formsSub J A δ h0 hmono : Set _) from fun v hv => hfix v hv).closure
      (Φ 0).continuous continuous_id hv
  refine (formsDense_iff A δ h0 hmono J).2 fun k x hx => ?_
  have hx' : (fibreBlocks A δ h0 hmono).toBase k x ∈ fibreSpace J A δ h0 hmono := hx
  have hfx : Φ k x = x :=
    (fibreBlocks A δ h0 hmono).toBase_injective k (by rw [hΦb, hfixF _ hx'])
  have hsm : (fibreBlocks A δ h0 hmono).smoothLvl k ⊆ Φ k ⁻¹'
      ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) k ∩
        (fibreBlocks A δ h0 hmono).smoothLvl k) := fun y hy => by
    refine ⟨?_, (fibreBlocks A δ h0 hmono).mem_smoothLvl_iff.2 fun j => ?_⟩
    · change (fibreBlocks A δ h0 hmono).toBase k (Φ k y) ∈ fibreSpace J A δ h0 hmono
      rw [hΦb]; exact hmem _
    · obtain ⟨y', hy'⟩ := (fibreBlocks A δ h0 hmono).mem_smoothLvl_iff.1 hy j
      exact ⟨Φ j y', by rw [hΦb, hΦb, hy']⟩
  rw [← hfx]
  exact closure_mono (image_subset_iff.2 hsm) (image_closure_subset_closure_image
    (Φ k).continuous ⟨x, (fibreBlocks A δ h0 hmono).dense_smooth k x, rfl⟩)

variable {hX hT hu}

/-- A transfer maps `fibreSpace B` into `fibreSpace A`. -/
lemma fibreTransfer_mem (J : AlmostComplexStructure E Q) {A B : SectionAtlas (E := E) X u}
    {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    {T : ScOperator (fibreBlocks B δ h0 hmono) (fibreBlocks A δ h0 hmono)}
    (hT' : ∀ (ξ : Form E X) (v : (fibreBlocks B δ h0 hmono) 0), IsFormRep ξ v →
      IsFormRep (A := A) ξ (T 0 v)) :
    ∀ v ∈ fibreSpace J B δ h0 hmono, T 0 v ∈ fibreSpace J A δ h0 hmono := by
  have h0' : ∀ v ∈ formsSub J B δ h0 hmono, T 0 v ∈ formsSub J A δ h0 hmono := by
    rintro v ⟨ξ, ha, hr⟩
    exact ⟨ξ, ha, hT' ξ v hr⟩
  intro v hv
  have hv' : v ∈ closure (formsSub J B δ h0 hmono : Set ((fibreBlocks B δ h0 hmono) 0)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  exact closure_minimal (s := T 0 '' (formsSub J B δ h0 hmono : Set _))
    (t := (fibreSpace J A δ h0 hmono : Set _))
    (by rintro _ ⟨w, hw, rfl⟩; exact formsSub_le J A δ h0 hmono (h0' w hw))
    (isClosed_fibreSpace J A δ h0 hmono)
    (image_closure_subset_closure_image (T 0).continuous ⟨v, hv', rfl⟩)

/-- Two transfers in opposite directions are inverse on `fibreSpace`. -/
lemma fibreTransfer_inv (J : AlmostComplexStructure E Q) {A B : SectionAtlas (E := E) X u}
    {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    {T : ScOperator (fibreBlocks B δ h0 hmono) (fibreBlocks A δ h0 hmono)}
    {S : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks B δ h0 hmono)}
    (hT' : ∀ (ξ : Form E X) (v : (fibreBlocks B δ h0 hmono) 0), IsFormRep ξ v →
      IsFormRep (A := A) ξ (T 0 v))
    (hS' : ∀ (ξ : Form E X) (v : (fibreBlocks A δ h0 hmono) 0), IsFormRep ξ v →
      IsFormRep (A := B) ξ (S 0 v)) :
    ∀ v ∈ fibreSpace J A δ h0 hmono, T 0 (S 0 v) = v := by
  intro v hv
  have hv' : v ∈ closure (formsSub J A δ h0 hmono : Set ((fibreBlocks A δ h0 hmono) 0)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  refine (show EqOn (fun w => T 0 (S 0 w)) id (formsSub J A δ h0 hmono : Set _) from ?_).closure
    ((T 0).continuous.comp (S 0).continuous) continuous_id hv'
  rintro w ⟨ξ, -, hr⟩
  exact (hT' ξ _ (hS' ξ w hr)).unique hr

variable (hX hT hu)

include hX hT hu in
/-- **Atlas independence of the fibres** (Memoir pp. 7, 51): for two atlases `A`, `B` of a
smooth `u` on a surface without nodes whose charts are onto `ℝ²`, both with discs in the charts,
and any almost complex structure `J`, the fibres of `W` over `u` built with `A` and with `B` are
sc-isomorphic, by an isomorphism which maps the representatives of each form in `A` to those of
the same form in `B`. -/
theorem exists_fibreIso (J : AlmostComplexStructure E Q) (A B : SectionAtlas (E := E) X u)
    (hA : DiscsInCharts A) (hB : DiscsInCharts B) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) :
    ∃ I : ScIso (fibreSc J A δ h0 hmono
        (formsDense_of_discsInCharts hX hT hu J A hA δ h0 hmono))
      (fibreSc J B δ h0 hmono (formsDense_of_discsInCharts hX hT hu J B hB δ h0 hmono)),
      ∀ (ξ : Form E X) (v : (fibreSc J A δ h0 hmono
        (formsDense_of_discsInCharts hX hT hu J A hA δ h0 hmono)) 0),
        IsFormRep ξ v.1 → IsFormRep (A := B) ξ (I 0 v).1 := by
  obtain ⟨T, hT'⟩ := exists_fibreTransfer hX hT hu B A hB δ h0 hmono
  obtain ⟨S, hS'⟩ := exists_fibreTransfer hX hT hu A B hA δ h0 hmono
  exact ⟨ScIso.ofInverse _ _ T S (fibreTransfer_mem J hT') (fibreTransfer_mem J hS')
    (fibreTransfer_inv J hS' hT') (fibreTransfer_inv J hT' hS'), fun ξ v hv => hT' ξ v.1 hv⟩

end Main

end GWMemoir
