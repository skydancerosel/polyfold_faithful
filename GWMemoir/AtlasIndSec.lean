import GWMemoir.AtlasIndBase

/-!
# The section spaces at a nonconstant centre: change of atlas and density

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66): the space
`H^{3,δ₀}_c(S, u*TQ)`, normed by finitely many semi-norms in disc charts, for a smooth `u` which
need not lie in one chart of `Q`.

For two atlases `A`, `B` of one smooth `u` on a surface without nodes whose charts are onto
`ℝ²`, and a smooth partition of unity `ρ_j` subordinate to the discs of `B`:

* `aSec`: the coefficients `a_{(i,k),(j,l)} = discCut · (ρ_j ∘ discPt_i) / (discCut ∘ trans_{ij})
  · e_k*(Γ_{u(z_j) → u(z_i)} e_l)` (`coefS` times `qMat`).  They are smooth with support in the
  piece `pieceK` when the discs of `A` lie in the charts (`contDiff_aSec`, `DiscsInCharts A`).
* `tOp`: `(Tv)_{i,k} = ∑_{j,l} a_{(i,k),(j,l)} · (v_{j,l} ∘ trans_{ij})` from the blocks of `B` to
  the blocks of `A`, at every level (`ChartChange.op`), an sc-operator (`tSc`).
* **`tOp_isRep`**: `T` maps the representatives of a section `η` in `B` to the representatives of
  the same `η` in `A` (`sec_piece_sum`: the change of trivialization of `Q` is absorbed by the
  chain rule `Γ_{u(z_j)→u(z_i)} ∘ Γ_{u(y)→u(z_j)} = Γ_{u(y)→u(z_i)}`).
* `testSec`: the section
  `y ↦ ∑_j ρ_j(y) / discCut(p_j y) · Γ_{u(z_j)→u(y)} (∑_l φ_{j,l}(p_j y) e_l)`
  of a tuple of test functions; it is continuous (`isContSection_testSec`) and `T` (with `B = A`)
  maps the test tuple to its representatives (`tOp_test_isRep`).
* **`sectionsDense_of_discsInCharts`**: `SectionsDense A` for every atlas `A` of a smooth `u`
  whose discs lie in the charts.
* **`exists_secTransfer`**: for two atlases `A`, `B` with the discs of `A` in the charts, an
  sc-operator from the blocks of `B` to those of `A` which is the identity on the underlying
  sections (it maps the representatives of each `η` in `B` to those of `η` in `A`).
* **`exists_secIso`**: two atlases with discs in the charts give sc-isomorphic section spaces,
  `sectionSc A ≅ sectionSc B`, by an isomorphism that maps the representatives of each section
  in `A` to the representatives of the same section in `B`.
* `ScIso.ofInverse`: two sc-operators which are inverse to each other on sc-subspaces restrict
  to an sc-isomorphism.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Sc-isomorphisms from operators inverse on sc-subspaces -/

section Iso

variable {E F : ScBanach} {A : Submodule ℝ (E 0)} {B : Submodule ℝ (F 0)}
  (hA : E.IsScSubspace A) (hB : F.IsScSubspace B) (T : ScOperator E F) (S : ScOperator F E)
  (hT : ∀ x ∈ A, T 0 x ∈ B) (hS : ∀ y ∈ B, S 0 y ∈ A) (hST : ∀ x ∈ A, S 0 (T 0 x) = x)
  (hTS : ∀ y ∈ B, T 0 (S 0 y) = y)

/-- **Two sc-operators inverse to each other on sc-subspaces restrict to an sc-isomorphism**
of the induced sc-Banach spaces. -/
def ScIso.ofInverse : ScIso (E.ofSubspace hA) (F.ofSubspace hB) where
  lvl m := ContinuousLinearEquiv.equivOfInverse (T.restrict hA hB hT m) (S.restrict hB hA hS m)
    (fun x => Subtype.ext (E.toBase_injective m (by
      change E.toBase m (S m (T m x.1)) = E.toBase m x.1
      rw [S.toBase_comm, T.toBase_comm]
      exact hST _ x.2)))
    (fun y => Subtype.ext (F.toBase_injective m (by
      change F.toBase m (T m (S m y.1)) = F.toBase m y.1
      rw [T.toBase_comm, S.toBase_comm]
      exact hTS _ y.2)))
  incl_comm m x := (T.restrict hA hB hT).incl_comm m x

@[simp] lemma ScIso.ofInverse_apply (m : ℕ) (x : (E.ofSubspace hA) m) :
    ((ScIso.ofInverse hA hB T S hT hS hST hTS m x).1 : F m) = T m x.1 := rfl

end Iso

/-! ## 2. The coefficients -/

section Coef

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

/-- The indices `(disc, coordinate)` of the disc blocks of the sections. -/
abbrev SIx (A : SectionAtlas (E := E) X u) := Fin A.nd × Fin (Module.finrank ℝ E)

variable (A B : SectionAtlas (E := E) X u)

/-- The coefficient `discCut · (ρ_j ∘ discPt_i) / (discCut ∘ trans_{ij}) · e_k*(Γ e_l)`. -/
def aSec (ρ : Fin B.nd → X.S → ℝ) (o : SIx A) (t : SIx B) (p : ℝ × ℝ) : ℝ :=
  coefS (ρ t.1) (A.center o.1) (A.ε o.1) (B.center t.1) (B.ε t.1) p *
    qMat u (A.center o.1) (A.ε o.1) (B.center t.1) o.2 t.2 p

variable {A B}

include hT in
lemma tsupport_aSec (ρ : Fin B.nd → X.S → ℝ) (o : SIx A) (t : SIx B) :
    tsupport (aSec A B ρ o t) ⊆ pieceK (ρ t.1) (A.center o.1) (A.ε o.1) :=
  (tsupport_mul_subset_left).trans (tsupport_coefS_sub hT _ _ _ _ _)

include hT hu in
lemma contDiff_aSec (hA : DiscsInCharts A) (ρ : Fin B.nd → C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯)
    (hρ : ∀ j, tsupport (ρ j) ⊆ discSet (B.center j) (B.ε j)) (o : SIx A) (t : SIx B) :
    ContDiff ℝ ∞ (aSec A B (fun j => ρ j) o t) := by
  refine contDiff_mul_of_compact (contDiff_coefS hT (ρ t.1) _ _ _ _ (hρ t.1))
    (fun p hp => image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_coefS_sub hT _ _ _ _ _ h))
    (isCompact_pieceK hT _ _ _).isClosed (isOpen_qDom hT hu _ _ _) (fun p hp => ?_)
    (contDiffOn_qMat hT hu _ _ _ _ _)
  exact ⟨hA o.1 p (closedDisc_sub_KP hp.1), mem_source_of_mem_discSet B t.1 (hρ t.1 hp.2)⟩

end Coef

/-! ## 3. One piece of the change of atlas -/

section Piece

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
  {A B : SectionAtlas (E := E) X u}

/-- The vector `Γ_{u(y)→u(z)} η(y)`: `η(y)` read in the chart at `u(z)`. -/
abbrev secAt (u : X.S → Q) (z : X.S) (η : Section E X) (y : X.S) : E :=
  tangentCoordChange 𝓘(ℝ, E) (u y) (u z) (u y) (η y)

include hT in
/-- One piece of the change of atlas, summed over the coordinates `l` of `B`. -/
lemma sec_piece_eq {i : Fin A.nd} {j : Fin B.nd} {ρ : Fin B.nd → X.S → ℝ}
    (hρ : tsupport (ρ j) ⊆ discSet (B.center j) (B.ε j)) {D : ChartChange}
    (hDK : D.K = pieceK (ρ j) (A.center i) (A.ε i))
    (hDψ : ∀ p ∈ D.K, D.ψ p = dtrans (A.center i) (A.ε i) (B.center j) (B.ε j) p)
    (k : Fin (Module.finrank ℝ E)) (η : Section E X) (p : ℝ × ℝ) :
    ∑ l, aSec A B ρ (i, k) (j, l) p * discRep B j l η (D.ψ p) =
      discCut p * ρ j (X.discPt (A.center i) (A.ε i) p) *
        crd k (secAt u (A.center i) η (X.discPt (A.center i) (A.ε i) p)) := by
  set z := X.discPt (A.center i) (A.ε i) p with hz
  by_cases hp : p ∈ pieceK (ρ j) (A.center i) (A.ε i)
  · have hpD := pieceK_sub hρ hp
    have hy := discPt_trans (B.ε_pos j).ne' (pieceDom_sub hpD).1
    have hne := (discCut_pos (pieceDom_sub hpD).2).ne'
    rw [hDψ p (hDK ▸ hp)]
    by_cases hc : discCut p = 0
    · simp [aSec, coefS, hc]
    have hzi : u z ∈ (extChartAt 𝓘(ℝ, E) (u (A.center i))).source :=
      (A.disc_chart i p (discD_of_discCut_ne hc)).2
    have hzj : u z ∈ (extChartAt 𝓘(ℝ, E) (u (B.center j))).source :=
      mem_source_of_mem_discSet B j (hρ hp.2)
    have e1 : ∀ l, aSec A B ρ (i, k) (j, l) p *
        discRep B j l η (dtrans (A.center i) (A.ε i) (B.center j) (B.ε j) p) =
        discCut p * ρ j z * (qMat u (A.center i) (A.ε i) (B.center j) k l p *
          crd l (tangentCoordChange 𝓘(ℝ, E) (u z) (u (B.center j)) (u z) (η z))) := by
      intro l
      simp only [aSec, coefS, discRep, hy]
      rw [hz]
      field_simp
    rw [Finset.sum_congr rfl fun l _ => e1 l, ← Finset.mul_sum]
    simp only [qMat]
    rw [sum_crd_basis, tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hzj⟩, hzi⟩]
  · have h0 : ∀ l, aSec A B ρ (i, k) (j, l) p = 0 := fun l =>
      image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_aSec hT ρ (i, k) (j, l) h)
    simp only [h0, zero_mul, Finset.sum_const_zero]
    rw [piece_zero hp, zero_mul]

end Piece

/-! ## 4. The operator at every level -/

section Operator

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A B : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
variable (D : Fin A.nd → Fin B.nd → ChartChange) (a : SIx A → SIx B → ℝ × ℝ → ℝ)
  (hc : ∀ o t, ContDiff ℝ ∞ (a o t)) (hs : ∀ o t, tsupport (a o t) ⊆ (D o.1 t.1).K)

variable (δ h0 hmono) in
/-- The disc block `o` of `T`: `v ↦ ∑_t a_{o,t} · (v_t ∘ ψ_{o,t})`. -/
def tBlock (n : ℕ) (o : SIx A) :
    (blocks B δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ t, ((D o.1 t.1).op (3 + n) (Neck.δ_nonneg δ h0 hmono n) (hc o t) (hs o t)
      (Neck.δ_nonneg δ h0 hmono n)).comp
        ((ContinuousLinearMap.proj t).comp (ContinuousLinearMap.fst ℝ _ _))

variable (δ h0 hmono) in
/-- `T`: from the blocks of `B` to the blocks of `A`, `0` on the neck blocks. -/
def tOp (n : ℕ) : (blocks B δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => tBlock δ h0 hmono D a hc hs n o).prod 0

lemma val_tOp (n : ℕ) (v : (blocks B δ h0 hmono) n) (o : SIx A) :
    H.val ((tOp δ h0 hmono D a hc hs n v).1 o) =
      ∑ t, (D o.1 t.1).compMul (a o t) (H.val (v.1 t)) := by
  have e1 : (tOp δ h0 hmono D a hc hs n v).1 o = ∑ t, (D o.1 t.1).op (3 + n)
      (Neck.δ_nonneg δ h0 hmono n) (hc o t) (hs o t) (Neck.δ_nonneg δ h0 hmono n) (v.1 t) := by
    change tBlock δ h0 hmono D a hc hs n o v = _
    rw [tBlock, _root_.sum_apply]
    rfl
  rw [e1]
  refine (map_sum (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun t _ => ?_)
  exact ChartChange.val_op (hc o t) (hs o t) (Neck.δ_nonneg δ h0 hmono n) _

lemma toBase_tOp (hnn : IsEmpty (Fin A.nn)) (n : ℕ) (v : (blocks B δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (tOp δ h0 hmono D a hc hs n v) =
      tOp δ h0 hmono D a hc hs 0 ((blocks B δ h0 hmono).toBase n v) := by
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_blocks_toBase n _ o).trans ?_).trans (val_tOp D a hc hs 0 _ o).symm
  rw [val_tOp]
  exact Finset.sum_congr rfl fun t _ => by rw [val_blocks_toBase]

lemma coeFn_tOp (v : (blocks B δ h0 hmono) 0) (o : SIx A) :
    (H.val ((tOp δ h0 hmono D a hc hs 0 v).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ t, a o t x * H.val (v.1 t) ((D o.1 t.1).ψ x) := by
  rw [val_tOp]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun t => (D o.1 t.1).compMul (a o t) (H.val (v.1 t)),
    ae_all_iff.2 fun t : SIx B => (D o.1 t.1).coeFn_compMul (hc o t).continuous (hs o t)
      (H.val (v.1 t))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun t _ => h2 t

variable (δ h0 hmono) in
/-- `T` as an sc-operator. -/
def tSc (hnn : IsEmpty (Fin A.nn)) : ScOperator (blocks B δ h0 hmono) (blocks A δ h0 hmono) :=
  IsScOperator.toScOperator (T₀ := tOp δ h0 hmono D a hc hs 0)
    fun n => ⟨tOp δ h0 hmono D a hc hs n, toBase_tOp D a hc hs hnn n⟩

lemma tSc_zero (hnn : IsEmpty (Fin A.nn)) :
    tSc δ h0 hmono D a hc hs hnn 0 = tOp δ h0 hmono D a hc hs 0 :=
  IsScOperator.toScOperator_zero _

end Operator

/-! ## 5. The change of atlas on representatives -/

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
  (hc : ∀ o t, ContDiff ℝ ∞ (aSec A B (fun j => ρ j) o t))
  (hs : ∀ o t, tsupport (aSec A B (fun j => ρ j) o t) ⊆ (D o.1 t.1).K)

include hT hρ hDK hDψ in
/-- The pieces summed over `j`: the partition of unity gives back the representative in `A`. -/
lemma sec_piece_sum (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) (η : Section E X)
    (p : ℝ × ℝ) :
    ∑ t : SIx B, aSec A B (fun j => ρ j) (i, k) t p * discRep B t.1 t.2 η ((D i t.1).ψ p) =
      discRep A i k η p := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun j _ =>
      sec_piece_eq (ρ := fun j => ρ j) hT (hρ j) (hDK i j) (hDψ i j) k η p,
    ← Finset.sum_mul, ← Finset.mul_sum]
  have h := ρ.sum_eq_one (x := X.discPt (A.center i) (A.ε i) p) (mem_univ _)
  rw [finsum_eq_sum_of_fintype] at h
  rw [h, mul_one]
  rfl

include hT hρ hDK hDψ in
/-- **`T` maps the representatives of `η` in `B` to the representatives of `η` in `A`.** -/
theorem tOp_isRep (hnn : IsEmpty (Fin A.nn)) {η : Section E X} {v : (blocks B δ h0 hmono) 0}
    (hv : IsRep η v) :
    IsRep (A := A) η (tOp δ h0 hmono D (aSec A B fun j => ρ j) hc hs 0 v) := by
  refine ⟨fun i k => ?_, fun j => isEmptyElim j⟩
  have h1 : ∀ᵐ x ∂cyl, ∀ t : SIx B, aSec A B (fun j => ρ j) (i, k) t x *
      H.val (v.1 t) ((D i t.1).ψ x) =
        aSec A B (fun j => ρ j) (i, k) t x * discRep B t.1 t.2 η ((D i t.1).ψ x) :=
    ae_all_iff.2 fun t => ChartChange.comp_congr (hs (i, k) t) (hv.1 t.1 t.2)
  filter_upwards [coeFn_tOp D _ hc hs v (i, k), h1] with x hx1 hx2
  refine hx1.trans ?_
  simp only [hx2]
  exact sec_piece_sum hT hρ hDK hDψ i k η x

end Rep

/-! ## 6. Sections from test functions -/

section Test

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
  (A : SectionAtlas (E := E) X u)

/-- The section of a tuple of test functions: `y ↦ ∑_j ρ_j(y) / discCut(p_j y) ·
Γ_{u(z_j)→u(y)} (∑_l φ_{j,l}(p_j y) e_l)`. -/
def testSec (ρ : Fin A.nd → X.S → ℝ) (φ : SIx A → ℝ × ℝ → ℝ) : Section E X := fun y =>
  ∑ j, (ρ j y / discCut (stripPt (A.center j) (A.ε j) y)) •
    tangentCoordChange 𝓘(ℝ, E) (u (A.center j)) (u y) (u y)
      ((Module.finBasis ℝ E).equivFun.symm fun l => φ (j, l) (stripPt (A.center j) (A.ε j) y))

variable {A}

lemma continuousOn_stripPt (z : X.S) (ε : ℝ) : ContinuousOn (stripPt z ε) (discSet z ε) :=
  ((continuous_placeInv z ε).comp_continuousOn (continuousOn_extChartAt z)).mono
    fun _ h => h.1

lemma tsupport_mem_source (ρ : X.S → ℝ) {j : Fin A.nd}
    (hρ : tsupport ρ ⊆ discSet (A.center j) (A.ε j)) {y : X.S} (hy : ρ y ≠ 0) :
    u y ∈ (extChartAt 𝓘(ℝ, E) (u (A.center j))).source :=
  mem_source_of_mem_discSet A j (hρ (subset_tsupport ρ hy))

/-- **The section of a tuple of test functions is continuous.** -/
theorem isContSection_testSec (hu : Continuous u) {ρ : Fin A.nd → X.S → ℝ}
    (hρc : ∀ j, Continuous (ρ j)) (hρ : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j))
    {φ : SIx A → ℝ × ℝ → ℝ} (hφ : ∀ t, Continuous (φ t)) :
    IsContSection u (testSec A ρ φ) := by
  intro x
  simp only [testSec, map_sum, map_smul]
  refine tendsto_finsetSum _ fun j _ => ?_
  by_cases hx : x ∈ tsupport (ρ j)
  · have hxD := hρ j hx
    have hxj := mem_source_of_mem_discSet A j hxD
    have hN : ∀ᶠ y in 𝓝 x, y ∈ discSet (A.center j) (A.ε j) ∧
        u y ∈ (extChartAt 𝓘(ℝ, E) (u x)).source := by
      refine Filter.Eventually.and ((isOpen_discSet _ _).mem_nhds hxD) ?_
      exact hu.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (u x)).mem_nhds (mem_extChartAt_source _))
    have hstrip : ContinuousAt (stripPt (A.center j) (A.ε j)) x :=
      (continuousOn_stripPt _ _).continuousAt ((isOpen_discSet _ _).mem_nhds hxD)
    have hcoef : ContinuousAt (fun y => ρ j y / discCut (stripPt (A.center j) (A.ε j) y)) x :=
      (hρc j).continuousAt.div (continuous_discCut.continuousAt.comp hstrip)
        (discCut_pos hxD.2).ne'
    have hW : ContinuousAt (fun y => (Module.finBasis ℝ E).equivFun.symm
        fun l => φ (j, l) (stripPt (A.center j) (A.ε j) y)) x :=
      ((Module.finBasis ℝ E).equivFun.symm.toLinearMap.continuous_of_finiteDimensional
        ).continuousAt.comp (continuousAt_pi.2 fun l => (hφ (j, l)).continuousAt.comp hstrip)
    have hM : ContinuousAt (fun y => tangentCoordChange 𝓘(ℝ, E) (u (A.center j)) (u x) (u y)) x :=
      ((continuousOn_tangentCoordChange (I := 𝓘(ℝ, E)) (u (A.center j)) (u x)).continuousAt
        (inter_mem ((isOpen_extChartAt_source _).mem_nhds hxj)
          ((isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _)))).comp
        hu.continuousAt
    refine (hcoef.smul (hM.clm_apply hW)).congr ?_
    filter_upwards [hN] with y hy
    by_cases h0 : ρ j y = 0
    · simp [h0]
    have hyj : u y ∈ (extChartAt 𝓘(ℝ, E) (u (A.center j))).source :=
      tsupport_mem_source (ρ j) (hρ j) h0
    rw [tangentCoordChange_comp ⟨⟨hyj, mem_extChartAt_source _⟩, hy.2⟩]
    rfl
  · have h0 : ρ j =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    refine continuousAt_const.congr (f := fun _ => (0 : E)) ?_
    filter_upwards [h0] with y hy
    simp [hy]

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {ρ : SmoothPartitionOfUnity (Fin A.nd) 𝓘(ℝ, E2) X.S univ}
  (hρ : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j))
  {D : Fin A.nd → Fin A.nd → ChartChange}
  (hDK : ∀ i j, (D i j).K = pieceK (ρ j) (A.center i) (A.ε i))
  (hDψ : ∀ i j, ∀ p ∈ (D i j).K,
    (D i j).ψ p = dtrans (A.center i) (A.ε i) (A.center j) (A.ε j) p)
  (hc : ∀ o t, ContDiff ℝ ∞ (aSec A A (fun j => ρ j) o t))
  (hs : ∀ o t, tsupport (aSec A A (fun j => ρ j) o t) ⊆ (D o.1 t.1).K)

include hT hρ hDK hDψ in
/-- **`T` maps a tuple of test functions to the representatives of `testSec`.** -/
theorem tOp_test_isRep (hnn : IsEmpty (Fin A.nn)) {w : (blocks A δ h0 hmono) 0}
    {φ : SIx A → ℝ × ℝ → ℝ} (hφ : ∀ t, IsTest (φ t))
    (hw : ∀ t, w.1 t = toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hφ t)) :
    IsRep (A := A) (testSec A (fun j => ρ j) φ)
      (tOp δ h0 hmono D (aSec A A fun j => ρ j) hc hs 0 w) := by
  refine ⟨fun i k => ?_, fun j => isEmptyElim j⟩
  have h1 : ∀ᵐ x ∂cyl, ∀ t : SIx A, aSec A A (fun j => ρ j) (i, k) t x *
      H.val (w.1 t) ((D i t.1).ψ x) = aSec A A (fun j => ρ j) (i, k) t x * φ t ((D i t.1).ψ x) :=
    ae_all_iff.2 fun t => ChartChange.comp_congr (hs (i, k) t) (by
      rw [hw t]; exact MemLp.coeFn_toLp ((hφ t).memLp 2))
  filter_upwards [coeFn_tOp D _ hc hs w (i, k), h1] with x hx1 hx2
  refine hx1.trans ?_
  simp only [hx2]
  set z := X.discPt (A.center i) (A.ε i) x
  -- the representative of `testSec`, term by term
  have hterm : ∀ j : Fin A.nd, ∑ l, aSec A A (fun j => ρ j) (i, k) (j, l) x *
      φ (j, l) ((D i j).ψ x) = discCut x * crd k (tangentCoordChange 𝓘(ℝ, E) (u z)
        (u (A.center i)) (u z) ((ρ j z / discCut (stripPt (A.center j) (A.ε j) z)) •
          tangentCoordChange 𝓘(ℝ, E) (u (A.center j)) (u z) (u z)
            ((Module.finBasis ℝ E).equivFun.symm
              fun l => φ (j, l) (stripPt (A.center j) (A.ε j) z)))) := by
    intro j
    by_cases hp : x ∈ pieceK (ρ j) (A.center i) (A.ε i)
    · have hpD := pieceK_sub (hρ j) hp
      have hne := (discCut_pos (pieceDom_sub hpD).2).ne'
      rw [hDψ i j x ((hDK i j) ▸ hp)]
      by_cases hcx : discCut x = 0
      · simp [aSec, coefS, hcx]
      have hzi : u z ∈ (extChartAt 𝓘(ℝ, E) (u (A.center i))).source :=
        (A.disc_chart i x (discD_of_discCut_ne hcx)).2
      have hzj : u z ∈ (extChartAt 𝓘(ℝ, E) (u (A.center j))).source :=
        mem_source_of_mem_discSet A j (hρ j hp.2)
      rw [map_smul, tangentCoordChange_comp ⟨⟨hzj, mem_extChartAt_source _⟩, hzi⟩, map_smul,
        smul_eq_mul, ← sum_crd_basis]
      simp only [crd_symm, aSec, coefS, qMat, dtrans_eq_stripPt]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      field_simp
      rfl
    · have h0 : ∀ l, aSec A A (fun j => ρ j) (i, k) (j, l) x = 0 := fun l =>
        image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_aSec hT _ (i, k) (j, l) h)
      simp only [h0, zero_mul, Finset.sum_const_zero]
      have h1 := piece_zero hp
      rw [map_smul, map_smul, smul_eq_mul]
      rw [show discCut x * (ρ j z / discCut (stripPt (A.center j) (A.ε j) z) * _) =
        (discCut x * ρ j z) / discCut (stripPt (A.center j) (A.ε j) z) * crd k
          (tangentCoordChange 𝓘(ℝ, E) (u z) (u (A.center i)) (u z)
            (tangentCoordChange 𝓘(ℝ, E) (u (A.center j)) (u z) (u z)
              ((Module.finBasis ℝ E).equivFun.symm
                fun l => φ (j, l) (stripPt (A.center j) (A.ε j) z)))) by ring, h1]
      simp
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum,
    ← map_sum, ← map_sum]
  rfl

end Test

/-! ## 7. Density and the change of atlas -/

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

lemma secRep_unique {A : SectionAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
    {hmono : StrictMono δ} {η : Section E X} {v w : (blocks A δ h0 hmono) 0} (h : IsRep η v)
    (h' : IsRep η w) : v = w := by
  refine Prod.ext (funext fun ⟨i, k⟩ => ?_) (funext fun ⟨j, k⟩ => Prod.ext ?_ ?_)
  · exact H_ext_ae ((h.1 i k).trans (h'.1 i k).symm)
  · exact (h.2 j k).1.trans (h'.2 j k).1.symm
  · exact H_ext_ae ((h.2 j k).2.trans (h'.2 j k).2.symm)

variable (hX : X.nodes = ∅) (hT : ChartsOnto X) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

include hX hT hu in
/-- **The change of atlas for the sections** (Memoir p. 66): for two atlases `A`, `B` of a smooth
`u` on a surface without nodes whose charts are onto `ℝ²`, with the discs of `A` in the charts,
there is an sc-operator from the blocks of `B` to the blocks of `A` mapping the representatives
of each section in `B` to the representatives of the same section in `A`. -/
theorem exists_secTransfer (A B : SectionAtlas (E := E) X u) (hA : DiscsInCharts A)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ∃ T : ScOperator (blocks B δ h0 hmono) (blocks A δ h0 hmono),
      ∀ (η : Section E X) (v : (blocks B δ h0 hmono) 0), IsRep η v → IsRep (A := A) η (T 0 v) := by
  obtain ⟨ρ, hρ⟩ := exists_partition hX hT B
  have hρ' : ∀ j, tsupport (ρ j) ⊆ discSet (B.center j) (B.ε j) := hρ
  choose D hDK hDψ using fun (i : Fin A.nd) (j : Fin B.nd) =>
    exists_chartChange hT (ρ := ρ j) (z := A.center i) (A.ε_pos i).ne' (B.ε_pos j).ne' (hρ' j)
  have hc : ∀ o t, ContDiff ℝ ∞ (aSec A B (fun j => ρ j) o t) :=
    fun o t => contDiff_aSec hT hu hA (fun j => ρ j) hρ' o t
  have hs : ∀ o t, tsupport (aSec A B (fun j => ρ j) o t) ⊆ (D o.1 t.1).K :=
    fun o t => (tsupport_aSec hT (fun j => ρ j) o t).trans (hDK o.1 t.1).symm.subset
  have hnn := isEmpty_neck_of_nodes_empty hX A
  refine ⟨tSc δ h0 hmono D _ hc hs hnn, fun η v hv => ?_⟩
  rw [tSc_zero]
  exact tOp_isRep hT hρ' hDK hDψ hc hs hnn hv

include hX hT hu in
/-- **The smooth sections are dense at a nonconstant centre** (Memoir p. 66,
`H^{3,δ₀}_c(S, u*TQ)` is an sc-subspace): on a surface without nodes whose charts are onto `ℝ²`,
for a smooth `u` and any atlas whose discs lie in the charts of `Q`, `SectionsDense`. -/
theorem sectionsDense_of_discsInCharts (A : SectionAtlas (E := E) X u) (hA : DiscsInCharts A)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) : SectionsDense A δ h0 hmono := by
  obtain ⟨ρ, hρ⟩ := exists_partition hX hT A
  have hρ' : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j) := hρ
  choose D hDK hDψ using fun (i j : Fin A.nd) =>
    exists_chartChange hT (ρ := ρ j) (z := A.center i) (A.ε_pos i).ne' (A.ε_pos j).ne' (hρ' j)
  have hc : ∀ o t, ContDiff ℝ ∞ (aSec A A (fun j => ρ j) o t) :=
    fun o t => contDiff_aSec hT hu hA (fun j => ρ j) hρ' o t
  have hs : ∀ o t, tsupport (aSec A A (fun j => ρ j) o t) ⊆ (D o.1 t.1).K :=
    fun o t => (tsupport_aSec hT (fun j => ρ j) o t).trans (hDK o.1 t.1).symm.subset
  have hnn := isEmpty_neck_of_nodes_empty hX A
  set Φ := tOp δ h0 hmono D (aSec A A fun j => ρ j) hc hs with hΦ
  have hfix0 : ∀ v ∈ sectionsSub A δ h0 hmono, Φ 0 v = v := by
    rintro v ⟨η, -, -, hr⟩
    exact secRep_unique (tOp_isRep hT hρ' hDK hDψ hc hs hnn hr) hr
  have hfix : ∀ v ∈ (sectionSpace A δ h0 hmono : Set ((blocks A δ h0 hmono) 0)), Φ 0 v = v := by
    intro v hv
    rw [sectionSpace, Submodule.topologicalClosure_coe] at hv
    exact (show EqOn (Φ 0) id (sectionsSub A δ h0 hmono : Set _) from fun v hv => hfix0 v hv
      ).closure (Φ 0).continuous continuous_id hv
  let T : Set ((blocks A δ h0 hmono) 0) :=
    (univ.pi fun _ => {g : (Neck.scCyl δ h0 hmono) 0 |
      ∃ φ, ∃ hφ : IsTest φ, g = toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ}) ×ˢ univ
  have hd : Dense T :=
    (dense_pi univ fun _ _ => dense_test (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)).prod dense_univ
  have hmem : ∀ w, Φ 0 w ∈ sectionSpace A δ h0 hmono := by
    intro w
    have h1 : Φ 0 w ∈ closure (Φ 0 '' T) :=
      image_closure_subset_closure_image (Φ 0).continuous ⟨w, hd w, rfl⟩
    refine closure_minimal (image_subset_iff.2 fun w hw => ?_)
      (isClosed_sectionSpace A δ h0 hmono) h1
    choose φ hφ hwφ using fun t => hw.1 t (mem_univ _)
    refine Submodule.le_topologicalClosure _ ⟨testSec A (fun j => ρ j) φ,
      isContSection_testSec hu.continuous (fun j => (ρ j).2.continuous) hρ'
        (fun t => (hφ t).smooth.continuous), fun x y hxy => ?_,
      tOp_test_isRep hT hρ' hDK hDψ hc hs hnn hφ hwφ⟩
    rw [hX] at hxy; exact absurd hxy (notMem_empty _)
  refine (sectionsDense_iff A δ h0 hmono).2 fun k x hx => ?_
  have hx' : (blocks A δ h0 hmono).toBase k x ∈ sectionSpace A δ h0 hmono := hx
  have hfx : Φ k x = x := (blocks A δ h0 hmono).toBase_injective k (by
    rw [hΦ, toBase_tOp _ _ _ _ hnn, hfix _ hx'])
  have hsm : (blocks A δ h0 hmono).smoothLvl k ⊆ Φ k ⁻¹'
      ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) k ∩
        (blocks A δ h0 hmono).smoothLvl k) := fun y hy => by
    refine ⟨?_, (blocks A δ h0 hmono).mem_smoothLvl_iff.2 fun j => ?_⟩
    · change (blocks A δ h0 hmono).toBase k (Φ k y) ∈ sectionSpace A δ h0 hmono
      rw [hΦ, toBase_tOp _ _ _ _ hnn]; exact hmem _
    · obtain ⟨y', hy'⟩ := (blocks A δ h0 hmono).mem_smoothLvl_iff.1 hy j
      exact ⟨Φ j y', by rw [hΦ, toBase_tOp _ _ _ _ hnn, toBase_tOp _ _ _ _ hnn, hy']⟩
  rw [← hfx]
  exact closure_mono (image_subset_iff.2 hsm) (image_closure_subset_closure_image
    (Φ k).continuous ⟨x, (blocks A δ h0 hmono).dense_smooth k x, rfl⟩)

variable {hX hT hu}

/-- A transfer maps `sectionSpace B` into `sectionSpace A`. -/
lemma transfer_mem {A B : SectionAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
    {hmono : StrictMono δ} {T : ScOperator (blocks B δ h0 hmono) (blocks A δ h0 hmono)}
    (hT' : ∀ (η : Section E X) (v : (blocks B δ h0 hmono) 0), IsRep η v →
      IsRep (A := A) η (T 0 v)) :
    ∀ v ∈ sectionSpace B δ h0 hmono, T 0 v ∈ sectionSpace A δ h0 hmono := by
  have h0' : ∀ v ∈ sectionsSub B δ h0 hmono, T 0 v ∈ sectionsSub A δ h0 hmono := by
    rintro v ⟨η, hc, hm, hr⟩
    exact ⟨η, hc, hm, hT' η v hr⟩
  intro v hv
  have hv' : v ∈ closure (sectionsSub B δ h0 hmono : Set ((blocks B δ h0 hmono) 0)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  exact closure_minimal (s := T 0 '' (sectionsSub B δ h0 hmono : Set _))
    (t := (sectionSpace A δ h0 hmono : Set _))
    (by rintro _ ⟨w, hw, rfl⟩; exact Submodule.le_topologicalClosure _ (h0' w hw))
    (isClosed_sectionSpace A δ h0 hmono)
    (image_closure_subset_closure_image (T 0).continuous ⟨v, hv', rfl⟩)

/-- Two transfers in opposite directions are inverse on `sectionSpace`. -/
lemma transfer_inv {A B : SectionAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
    {hmono : StrictMono δ} {T : ScOperator (blocks B δ h0 hmono) (blocks A δ h0 hmono)}
    {S : ScOperator (blocks A δ h0 hmono) (blocks B δ h0 hmono)}
    (hT' : ∀ (η : Section E X) (v : (blocks B δ h0 hmono) 0), IsRep η v →
      IsRep (A := A) η (T 0 v))
    (hS' : ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0), IsRep η v →
      IsRep (A := B) η (S 0 v)) :
    ∀ v ∈ sectionSpace A δ h0 hmono, T 0 (S 0 v) = v := by
  intro v hv
  have hv' : v ∈ closure (sectionsSub A δ h0 hmono : Set ((blocks A δ h0 hmono) 0)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  refine (show EqOn (fun w => T 0 (S 0 w)) id (sectionsSub A δ h0 hmono : Set _) from ?_).closure
    ((T 0).continuous.comp (S 0).continuous) continuous_id hv'
  rintro w ⟨η, -, -, hr⟩
  exact secRep_unique (hT' η _ (hS' η w hr)) hr

variable (hX hT hu)

include hX hT hu in
/-- **Atlas independence of the section spaces** (Memoir p. 66): for two atlases `A`, `B` of a
smooth `u` on a surface without nodes whose charts are onto `ℝ²`, both with discs in the charts,
`H^{3,δ₀}_c(S, u*TQ)` built with `A` and with `B` are sc-isomorphic, by an isomorphism which maps
the representatives of each section in `A` to those of the same section in `B`. -/
theorem exists_secIso (A B : SectionAtlas (E := E) X u) (hA : DiscsInCharts A)
    (hB : DiscsInCharts B) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ∃ I : ScIso (sectionSc A δ h0 hmono (sectionsDense_of_discsInCharts hX hT hu A hA δ h0 hmono))
      (sectionSc B δ h0 hmono (sectionsDense_of_discsInCharts hX hT hu B hB δ h0 hmono)),
      ∀ (η : Section E X) (v : (sectionSc A δ h0 hmono
        (sectionsDense_of_discsInCharts hX hT hu A hA δ h0 hmono)) 0),
        IsRep η v.1 → IsRep (A := B) η (I 0 v).1 := by
  obtain ⟨T, hT'⟩ := exists_secTransfer hX hT hu B A hB δ h0 hmono
  obtain ⟨S, hS'⟩ := exists_secTransfer hX hT hu A B hA δ h0 hmono
  exact ⟨ScIso.ofInverse _ _ T S (transfer_mem hT') (transfer_mem hS') (transfer_inv hS' hT')
    (transfer_inv hT' hS'), fun η v hv => hT' η v.1 hv⟩

end Main

end GWMemoir
