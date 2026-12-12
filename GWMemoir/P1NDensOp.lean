import GWMemoir.AtlasIndSec

/-!
# Block operators for an atlas with necks: the change of atlas and the frame multipliers

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66): the space
`H^{3,δ₀}_c(S, u*TQ)`, normed by finitely many semi-norms in disc charts and in the polar
coordinates at the nodal points.  The operators of `GWMemoir.AtlasIndSec` act on the disc blocks;
here they are used on a surface with nodes.

* `toBase_tOp_neck`: the change of atlas `tOp` (`0` on the neck blocks) commutes with the
  inclusions of the levels, for an atlas with necks.
* `tOp_disc_ae`: on the representatives of a section `η`, the disc block `(i, k)` of `tOp` built
  with functions `ρ_j` supported in the discs is `discCut · (∑_j ρ_j) · e_k*(Γ η)`.
* `tOp_test_disc`: on a tuple of test functions the disc blocks of `tOp` are the disc
  representatives of `testSec`.
* `mOp a`: the multiplier `(Mv)_{i,k} = ∑_l a_{i,k,l} · v_{i,l}` on the disc blocks, the identity
  on the neck blocks, at every level; `toBase_mOp`, `coeFn_mOp`, `mOp_snd`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Operator

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A B : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The inclusion of the levels of the block space, by components. -/
lemma blocks_toBase (n : ℕ) (w : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n w =
      (((finPiSc fun _ : Fin A.nd × Fin (Module.finrank ℝ E) => Neck.scCyl δ h0 hmono).toBase n
        w.1, (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) =>
          Neck.scCylC δ h0 hmono).toBase n w.2) : (blocks A δ h0 hmono) 0) :=
  ScBanach.prod_toBase _ _ n w

variable (D : Fin A.nd → Fin B.nd → ChartChange) (a : SIx A → SIx B → ℝ × ℝ → ℝ)
  (hc : ∀ o t, ContDiff ℝ ∞ (a o t)) (hs : ∀ o t, tsupport (a o t) ⊆ (D o.1 t.1).K)

/-- **The change of atlas commutes with the inclusions of the levels**, for atlases with
necks. -/
lemma toBase_tOp_neck (n : ℕ) (v : (blocks B δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (tOp δ h0 hmono D a hc hs n v) =
      tOp δ h0 hmono D a hc hs 0 ((blocks B δ h0 hmono).toBase n v) := by
  refine Prod.ext (funext fun o => ?_) ?_
  · apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    refine ((val_blocks_toBase n _ o).trans ?_).trans (val_tOp D a hc hs 0 _ o).symm
    rw [val_tOp]
    exact Finset.sum_congr rfl fun t _ => by rw [val_blocks_toBase]
  · rw [blocks_toBase]
    exact map_zero _

end Operator

/-! ## The disc blocks of the change of atlas -/

section Disc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
  {A : SectionAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {ρ : Fin A.nd → X.S → ℝ}
  (hρ : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j))
  {D : Fin A.nd → Fin A.nd → ChartChange}
  (hDK : ∀ i j, (D i j).K = pieceK (ρ j) (A.center i) (A.ε i))
  (hDψ : ∀ i j, ∀ p ∈ (D i j).K,
    (D i j).ψ p = dtrans (A.center i) (A.ε i) (A.center j) (A.ε j) p)
  (hc : ∀ o t, ContDiff ℝ ∞ (aSec A A ρ o t))
  (hs : ∀ o t, tsupport (aSec A A ρ o t) ⊆ (D o.1 t.1).K)

include hT hρ hDK hDψ in
/-- On the representatives of `η`, the disc block `(i, k)` of the change of atlas built with
`ρ_j` is `discCut · (∑_j ρ_j) · e_k*(Γ η)`. -/
lemma tOp_disc_ae {η : Section E X} {v : (blocks A δ h0 hmono) 0}
    (hv : ∀ i k, (H.val (discBlock v i k) : ℝ × ℝ → ℝ) =ᵐ[cyl] discRep A i k η)
    (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) :
    (H.val ((tOp δ h0 hmono D (aSec A A ρ) hc hs 0 v).1 (i, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => discCut x * (∑ j, ρ j (X.discPt (A.center i) (A.ε i) x)) *
        crd k (secAt u (A.center i) η (X.discPt (A.center i) (A.ε i) x)) := by
  have h1 : ∀ᵐ x ∂cyl, ∀ t : SIx A, aSec A A ρ (i, k) t x *
      H.val (v.1 t) ((D i t.1).ψ x) =
        aSec A A ρ (i, k) t x * discRep A t.1 t.2 η ((D i t.1).ψ x) :=
    ae_all_iff.2 fun t => ChartChange.comp_congr (hs (i, k) t) (hv t.1 t.2)
  filter_upwards [coeFn_tOp D _ hc hs v (i, k), h1] with x hx1 hx2
  refine hx1.trans ?_
  simp only [hx2]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun j _ =>
      sec_piece_eq (ρ := ρ) hT (hρ j) (hDK i j) (hDψ i j) k η x,
    ← Finset.sum_mul, ← Finset.mul_sum]

include hT hρ hDK hDψ in
/-- On a tuple of test functions, the disc blocks of the change of atlas built with `ρ_j` are
the disc representatives of `testSec`. -/
lemma tOp_test_disc {w : (blocks A δ h0 hmono) 0}
    {φ : SIx A → ℝ × ℝ → ℝ} (hφ : ∀ t, IsTest (φ t))
    (hw : ∀ t, w.1 t = toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hφ t))
    (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) :
    (H.val ((tOp δ h0 hmono D (aSec A A ρ) hc hs 0 w).1 (i, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      discRep A i k (testSec A ρ φ) := by
  have h1 : ∀ᵐ x ∂cyl, ∀ t : SIx A, aSec A A ρ (i, k) t x *
      H.val (w.1 t) ((D i t.1).ψ x) = aSec A A ρ (i, k) t x * φ t ((D i t.1).ψ x) :=
    ae_all_iff.2 fun t => ChartChange.comp_congr (hs (i, k) t) (by
      rw [hw t]; exact MemLp.coeFn_toLp ((hφ t).memLp 2))
  filter_upwards [coeFn_tOp D _ hc hs w (i, k), h1] with x hx1 hx2
  refine hx1.trans ?_
  simp only [hx2]
  set z := X.discPt (A.center i) (A.ε i) x
  have hterm : ∀ j : Fin A.nd, ∑ l, aSec A A ρ (i, k) (j, l) x *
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
    · have h0 : ∀ l, aSec A A ρ (i, k) (j, l) x = 0 := fun l =>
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

end Disc

/-! ## The multipliers on the disc blocks -/

section Mul

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

variable (A) in
/-- The coefficients of a multiplier as coefficients of a change of atlas: `a_{i,k,l}` between
the blocks `(i, k)` and `(i, l)`, `0` between different discs. -/
def p1ndMCoef (a : Fin A.nd → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ)
    (o t : SIx A) : ℝ × ℝ → ℝ := if o.1 = t.1 then a o.1 o.2 t.2 else 0

variable {a : Fin A.nd → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × ℝ → ℝ}
  (hc : ∀ i k l, ContDiff ℝ ∞ (a i k l)) (hs : ∀ i k l, tsupport (a i k l) ⊆ KP)

include hc in
lemma contDiff_p1ndMCoef (o t : SIx A) : ContDiff ℝ ∞ (p1ndMCoef A a o t) := by
  unfold p1ndMCoef
  split_ifs
  · exact hc _ _ _
  · exact contDiff_const

include hs in
lemma tsupport_p1ndMCoef (o t : SIx A) :
    tsupport (p1ndMCoef A a o t) ⊆
      ((fun _ _ => idCC : Fin A.nd → Fin A.nd → ChartChange) o.1 t.1).K := by
  unfold p1ndMCoef
  split_ifs
  · exact hs _ _ _
  · rw [tsupport, Function.support_zero, closure_empty]
    exact empty_subset _

variable (δ h0 hmono) in
/-- **The multiplier** `(Mv)_{i,k} = ∑_l a_{i,k,l} · v_{i,l}` on the disc blocks, the identity on
the neck blocks. -/
def mOp (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => tBlock δ h0 hmono (fun _ _ => idCC) (p1ndMCoef A a)
    (contDiff_p1ndMCoef hc) (tsupport_p1ndMCoef hs) n o).prod (ContinuousLinearMap.snd ℝ _ _)

lemma mOp_fst (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (mOp δ h0 hmono hc hs n v).1 =
      (tOp δ h0 hmono (fun _ _ => idCC) (p1ndMCoef A a) (contDiff_p1ndMCoef hc)
        (tsupport_p1ndMCoef hs) n v).1 := rfl

/-- The multiplier is the identity on the neck blocks. -/
lemma mOp_snd (n : ℕ) (v : (blocks A δ h0 hmono) n) : (mOp δ h0 hmono hc hs n v).2 = v.2 := rfl

/-- **The multiplier commutes with the inclusions of the levels.** -/
lemma toBase_mOp (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (mOp δ h0 hmono hc hs n v) =
      mOp δ h0 hmono hc hs 0 ((blocks A δ h0 hmono).toBase n v) := by
  have h := congrArg Prod.fst (toBase_tOp_neck (δ := δ) (h0 := h0) (hmono := hmono)
    (fun _ _ => idCC) (p1ndMCoef A a) (contDiff_p1ndMCoef hc) (tsupport_p1ndMCoef hs) n v)
  rw [blocks_toBase n (tOp δ h0 hmono (fun _ _ => idCC) (p1ndMCoef A a) (contDiff_p1ndMCoef hc)
    (tsupport_p1ndMCoef hs) n v)] at h
  rw [blocks_toBase n (mOp δ h0 hmono hc hs n v)]
  refine Prod.ext h ?_
  rw [mOp_snd, mOp_snd, blocks_toBase n v]

/-- The multiplier on representatives. -/
lemma coeFn_mOp (v : (blocks A δ h0 hmono) 0) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) :
    (H.val ((mOp δ h0 hmono hc hs 0 v).1 (i, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, a i k l x * H.val (v.1 (i, l)) x := by
  rw [mOp_fst]
  filter_upwards [coeFn_tOp (fun _ _ => idCC) (p1ndMCoef A a) (contDiff_p1ndMCoef hc)
    (tsupport_p1ndMCoef hs) v (i, k)] with x hx
  rw [hx, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [p1ndMCoef, idCC]
  · intro j _ hj
    simp [p1ndMCoef, Ne.symm hj]
  · simp

end Mul

end GWMemoir
