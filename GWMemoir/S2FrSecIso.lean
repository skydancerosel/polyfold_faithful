import GWMemoir.S2FrPsiSmooth

/-!
# `H^{3,δ₀}_c(S², TS²) ≅ H^{3,δ₀}_c(S², O(2))` at `u = id`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118)
at `u = id` on `sphere3`.  The bundle map `Ψ : TS² → ker P₂ ⊂ S² × ℂ²` of `GWMemoir.S2FrPsi`
(`P₂ = projK 2`, `ker P₂ ≅ O(2)`) acts on the sections by `η ↦ Ψ η`, with inverse `ζ ↦ Ψ⁻¹ ζ`
on the sections with values in `ker P₂`.

* `s2AtlasC A`: the atlas of the constant map `S² → ℂ²`, `y ↦ 0`, with the disc charts and neck
  charts of an atlas `A` of `u = id`.
* `s2TL n`, `s2SL n`: the block operators
  `(T v)_{i,k} = ∑_l χ · e_k*(Ψ_{zᵢ}(z_p) e_l) · v_{i,l}`, `Ψ_z(x) = Ψ(φ_z⁻¹ x) ∘ T_{z → φ_z⁻¹ x}`,
  and `(S w)_{i,l} = ∑_k χ · e_l*(Ψ⁻¹_{zᵢ}(z_p) e_k) · w_{i,k}`, on every level;
* **`s2T_isRep`**, **`s2S_isRep`**: they represent `η ↦ Ψ η` and `ζ ↦ Ψ⁻¹ ζ`;
* **`s2SecIso`**: an sc-isomorphism from the section space at `u = id` onto the sections of
  `ker P₂` of `GWMemoir.iokSec` (the domain of `okOp 2`), which maps the representatives of `η`
  to the representatives of `Ψ η` (`s2SecIso_isRep`).
* `s2IsoOf`: two sc-operators `T : E → F`, `S : F → E` with `T(E) ⊆ B`, `S T = 1`, `T S = 1` on
  an sc-subspace `B` give an sc-isomorphism `E ≅ B`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Sc-isomorphisms onto an sc-subspace -/

section Iso

variable {E F : ScBanach} {B : Submodule ℝ (F 0)} (hB : F.IsScSubspace B) (T : ScOperator E F)
  (S : ScOperator F E) (hT : ∀ x, T 0 x ∈ B) (hST : ∀ x, S 0 (T 0 x) = x)
  (hTS : ∀ y ∈ B, T 0 (S 0 y) = y)

/-- **Two sc-operators `T : E → F`, `S : F → E` with `T(E) ⊆ B`, `S T = 1` and `T S = 1` on the
sc-subspace `B` give an sc-isomorphism `E ≅ B`.** -/
def s2IsoOf : ScIso E (F.ofSubspace hB) where
  lvl m := ContinuousLinearEquiv.equivOfInverse
    ((T m).codRestrict (F.levelSub B m) fun x => by
      rw [ScBanach.mem_levelSub, T.toBase_comm]; exact hT _)
    ((S m).comp (F.levelSub B m).subtypeL)
    (fun x => E.toBase_injective m (by
      change E.toBase m (S m (T m x)) = E.toBase m x
      rw [S.toBase_comm, T.toBase_comm]
      exact hST _))
    (fun y => Subtype.ext (F.toBase_injective m (by
      change F.toBase m (T m (S m y.1)) = F.toBase m y.1
      rw [T.toBase_comm, S.toBase_comm]
      exact hTS _ y.2)))
  incl_comm m x := Subtype.ext (T.incl_comm m x)

@[simp] lemma s2IsoOf_apply (m : ℕ) (x : E m) :
    ((s2IsoOf hB T S hT hST hTS m x).1 : F m) = T m x := rfl

end Iso

/-! ## 2. The atlas of the constant map to `ℂ²` -/

section Atlas

variable (A : SectionAtlas (E := E2) sphere3 ncMU)

/-- The atlas of the constant map `S² → ℂ²`, `y ↦ 0`, with the charts of `A`. -/
abbrev s2AtlasC : SectionAtlas (E := C2) sphere3 (fun _ => (0 : C2)) where
  nd := A.nd
  center := A.center
  ε := A.ε
  ε_pos := A.ε_pos
  disc_chart i p hp := ⟨(A.disc_chart i p hp).1, mem_extChartAt_source _⟩
  disc_avoid := A.disc_avoid
  nn := A.nn
  node := A.node
  hol := A.hol
  s0 := A.s0
  isHol := A.isHol
  neck_chart j p hp := ⟨(A.neck_chart j p hp).1, mem_extChartAt_source _⟩
  node_nodal := A.node_nodal
  nodal_node := A.nodal_node
  cover := A.cover

end Atlas

/-! ## 3. `Ψ` in the charts -/

section Chart

lemma s2_sum_crd {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (L : V →L[ℝ] W) (k : Fin (Module.finrank ℝ W)) (w : V) :
    ∑ l, crd k (L (Module.finBasis ℝ V l)) * crd l w = crd k (L w) := by
  conv_rhs => rw [← (Module.finBasis ℝ V).sum_repr w]
  simp only [map_sum, map_smul, smul_eq_mul, crd, Module.Basis.coord_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- `Ψ_z(x) ∘ T_{φ_z⁻¹ x → z} = Ψ(φ_z⁻¹ x)`. -/
lemma s2PsiC_tcc (z : S2) (x : E2) (v : E2) :
    s2PsiC z x (tangentCoordChange 𝓘(ℝ, E2) ((chartAt E2 z).symm x) z
      ((chartAt E2 z).symm x) v) = s2Psi ((chartAt E2 z).symm x) v := by
  have hy := s2_mem_ext_source z (s2ci_mem z x)
  simp only [s2PsiC, ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_comp (I := 𝓘(ℝ, E2)) ⟨⟨mem_extChartAt_source _, hy⟩,
    mem_extChartAt_source _⟩, tangentCoordChange_self (mem_extChartAt_source _)]

lemma s2PsiC_chart (z : S2) {y : S2} (hy : y ∈ (chartAt E2 z).source) (v : E2) :
    s2PsiC z (chartAt E2 z y) (tangentCoordChange 𝓘(ℝ, E2) y z y v) = s2Psi y v := by
  have h := s2PsiC_tcc z (chartAt E2 z y) v
  rwa [(chartAt E2 z).left_inv hy] at h

lemma s2PsiInvC_chart (z : S2) {y : S2} (hy : y ∈ (chartAt E2 z).source) (w : C2) :
    s2PsiInvC z (chartAt E2 z y) w = tangentCoordChange 𝓘(ℝ, E2) y z y (s2PsiInv y w) := by
  simp only [s2PsiInvC, ContinuousLinearMap.comp_apply, (chartAt E2 z).left_inv hy]

lemma s2_discPt_eq (c : sphere3.S) (ε : ℝ) (p : ℝ × ℝ) :
    sphere3.discPt c ε p = (chartAt E2 (c : S2)).symm (sphere3.place c ε p) := rfl

/-- **`y ↦ Ψ(y) η(y)` is continuous** for `η` continuous. -/
lemma s2_isCont_T {η : Section E2 sphere3} (hc : IsContSection ncMU η) :
    IsContSection (X := sphere3) (fun _ => (0 : C2)) fun y => s2Psi y (η y) := fun x => by
  simp only [tangentCoordChange_self (mem_extChartAt_source (I := 𝓘(ℝ, C2)) (0 : C2))]
  have hev : (fun y : sphere3.S => s2Psi y (η y)) =ᶠ[𝓝 x] fun y =>
      s2PsiC x (chartAt E2 (x : S2) y)
        (tangentCoordChange 𝓘(ℝ, E2) (ncMU y) (ncMU x) (ncMU y) (η y)) := by
    filter_upwards [(chartAt E2 (x : S2)).open_source.mem_nhds (mem_chart_source E2 (x : S2))]
      with y hy
    exact (s2PsiC_chart x hy (η y)).symm
  refine ContinuousAt.congr ?_ hev.symm
  have h1 : ContinuousAt (fun y : sphere3.S => s2PsiC x (chartAt E2 (x : S2) y)) x :=
    (contDiff_s2PsiC x).continuous.continuousAt.comp
      ((chartAt E2 (x : S2)).continuousAt (mem_chart_source E2 (x : S2)))
  exact h1.clm_apply (hc x)

/-- **`y ↦ Ψ⁻¹(y) ζ(y)` is continuous** for `ζ` continuous. -/
lemma s2_isCont_S {ζ : Section C2 sphere3}
    (hc : IsContSection (X := sphere3) (fun _ => (0 : C2)) ζ) :
    IsContSection ncMU fun y => s2PsiInv y (ζ y) := fun x => by
  have hζ := continuous_of_isContSection (X := sphere3) (fun _ => rfl) hc
  have hev : (fun y : sphere3.S =>
      tangentCoordChange 𝓘(ℝ, E2) (ncMU y) (ncMU x) (ncMU y) (s2PsiInv y (ζ y))) =ᶠ[𝓝 x]
        fun y => s2PsiInvC x (chartAt E2 (x : S2) y) (ζ y) := by
    filter_upwards [(chartAt E2 (x : S2)).open_source.mem_nhds (mem_chart_source E2 (x : S2))]
      with y hy
    exact (s2PsiInvC_chart x hy (ζ y)).symm
  refine ContinuousAt.congr ?_ hev.symm
  have h1 : ContinuousAt (fun y : sphere3.S => s2PsiInvC x (chartAt E2 (x : S2) y)) x :=
    (contDiff_s2PsiInvC x).continuous.continuousAt.comp
      ((chartAt E2 (x : S2)).continuousAt (mem_chart_source E2 (x : S2)))
  exact h1.clm_apply hζ.continuousAt

end Chart

/-! ## 4. The block operators -/

section Blocks

variable (A : SectionAtlas (E := E2) sphere3 ncMU) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- The coefficient of `T` in the disc chart `i`: `χ · e_k*(Ψ_{zᵢ}(z_p) e_l)`. -/
def s2cT (i : Fin A.nd) (k : Fin (Module.finrank ℝ C2)) (l : Fin (Module.finrank ℝ E2))
    (p : ℝ × ℝ) : ℝ :=
  chiP p * crd k (s2PsiC (A.center i) (sphere3.place (A.center i) (A.ε i) p)
    (Module.finBasis ℝ E2 l))

/-- The coefficient of `S` in the disc chart `i`: `χ · e_l*(Ψ⁻¹_{zᵢ}(z_p) e_k)`. -/
def s2cS (i : Fin A.nd) (l : Fin (Module.finrank ℝ E2)) (k : Fin (Module.finrank ℝ C2))
    (p : ℝ × ℝ) : ℝ :=
  chiP p * crd l (s2PsiInvC (A.center i) (sphere3.place (A.center i) (A.ε i) p)
    (Module.finBasis ℝ C2 k))

lemma contDiff_s2cT (i : Fin A.nd) (k : Fin (Module.finrank ℝ C2))
    (l : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (s2cT A i k l) :=
  contDiff_chiP.mul ((crdL k).contDiff.comp
    (((contDiff_s2PsiC _).comp (contDiff_place (X := sphere3) _ _)).clm_apply contDiff_const))

lemma contDiff_s2cS (i : Fin A.nd) (l : Fin (Module.finrank ℝ E2))
    (k : Fin (Module.finrank ℝ C2)) : ContDiff ℝ ∞ (s2cS A i l k) :=
  contDiff_chiP.mul ((crdL l).contDiff.comp
    (((contDiff_s2PsiInvC _).comp (contDiff_place (X := sphere3) _ _)).clm_apply contDiff_const))

lemma tsupport_s2cT (i : Fin A.nd) (k : Fin (Module.finrank ℝ C2))
    (l : Fin (Module.finrank ℝ E2)) : tsupport (s2cT A i k l) ⊆ idCC.K :=
  (tsupport_mul_subset_left).trans tsupport_chiP

lemma tsupport_s2cS (i : Fin A.nd) (l : Fin (Module.finrank ℝ E2))
    (k : Fin (Module.finrank ℝ C2)) : tsupport (s2cS A i l k) ⊆ idCC.K :=
  (tsupport_mul_subset_left).trans tsupport_chiP

/-- The block `(i, k)` of `T` on level `n`. -/
def s2TBlk (n : ℕ) (ik : Fin A.nd × Fin (Module.finrank ℝ C2)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ l, (idCC.op (3 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_s2cT A ik.1 ik.2 l)
      (tsupport_s2cT A ik.1 ik.2 l) (Neck.δ_nonneg δ h0 hmono n)).comp
        (secProjL δ h0 hmono n (ik.1, l))

/-- The block `(i, l)` of `S` on level `n`. -/
def s2SBlk (n : ℕ) (il : Fin A.nd × Fin (Module.finrank ℝ E2)) :
    (blocks (s2AtlasC A) δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ k, (idCC.op (3 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_s2cS A il.1 il.2 k)
      (tsupport_s2cS A il.1 il.2 k) (Neck.δ_nonneg δ h0 hmono n)).comp
        (secProjL (A := s2AtlasC A) δ h0 hmono n (il.1, k))

/-- **`T` on the blocks of level `n`**, `0` on the neck blocks. -/
def s2TL (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (blocks (s2AtlasC A) δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun ik => s2TBlk A δ h0 hmono n ik).prod 0

/-- **`S` on the blocks of level `n`**, `0` on the neck blocks. -/
def s2SL (n : ℕ) : (blocks (s2AtlasC A) δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun il => s2SBlk A δ h0 hmono n il).prod 0

lemma val_s2TL (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (ik : Fin A.nd × Fin (Module.finrank ℝ C2)) :
    H.val ((s2TL A δ h0 hmono n v).1 ik) =
      ∑ l, idCC.compMul (s2cT A ik.1 ik.2 l) (H.val (v.1 (ik.1, l))) := by
  change H.val (s2TBlk A δ h0 hmono n ik v) = _
  rw [s2TBlk, _root_.sum_apply]
  refine (map_sum (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  exact ChartChange.val_op (contDiff_s2cT A ik.1 ik.2 l) (tsupport_s2cT A ik.1 ik.2 l)
    (Neck.δ_nonneg δ h0 hmono n) _

lemma val_s2SL (n : ℕ) (w : (blocks (s2AtlasC A) δ h0 hmono) n)
    (il : Fin A.nd × Fin (Module.finrank ℝ E2)) :
    H.val ((s2SL A δ h0 hmono n w).1 il) =
      ∑ k, idCC.compMul (s2cS A il.1 il.2 k) (H.val (w.1 (il.1, k))) := by
  change H.val (s2SBlk A δ h0 hmono n il w) = _
  rw [s2SBlk, _root_.sum_apply]
  refine (map_sum (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun k _ => ?_)
  exact ChartChange.val_op (contDiff_s2cS A il.1 il.2 k) (tsupport_s2cS A il.1 il.2 k)
    (Neck.δ_nonneg δ h0 hmono n) _

lemma toBase_s2TL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks (s2AtlasC A) δ h0 hmono).toBase n (s2TL A δ h0 hmono n v) =
      s2TL A δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin (s2AtlasC A).nn) := isEmpty_neck_of_nodes_empty rfl (s2AtlasC A)
  refine Prod.ext (funext fun ik => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_blocks_toBase n _ ik).trans ?_).trans (val_s2TL A δ h0 hmono 0 _ ik).symm
  rw [val_s2TL]
  exact Finset.sum_congr rfl fun l _ => by rw [val_blocks_toBase]

lemma toBase_s2SL (n : ℕ) (w : (blocks (s2AtlasC A) δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (s2SL A δ h0 hmono n w) =
      s2SL A δ h0 hmono 0 ((blocks (s2AtlasC A) δ h0 hmono).toBase n w) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun il => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_blocks_toBase n _ il).trans ?_).trans (val_s2SL A δ h0 hmono 0 _ il).symm
  rw [val_s2SL]
  exact Finset.sum_congr rfl fun k _ => by rw [val_blocks_toBase]

lemma coeFn_s2T (v : (blocks A δ h0 hmono) 0) (ik : Fin A.nd × Fin (Module.finrank ℝ C2)) :
    (H.val ((s2TL A δ h0 hmono 0 v).1 ik) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, s2cT A ik.1 ik.2 l x * H.val (v.1 (ik.1, l)) x := by
  rw [val_s2TL]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun l => idCC.compMul (s2cT A ik.1 ik.2 l) (H.val (v.1 (ik.1, l))),
    ae_all_iff.2 fun l => idCC.coeFn_compMul (contDiff_s2cT A ik.1 ik.2 l).continuous
      (tsupport_s2cT A ik.1 ik.2 l) (H.val (v.1 (ik.1, l)))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => h2 l

lemma coeFn_s2S (w : (blocks (s2AtlasC A) δ h0 hmono) 0)
    (il : Fin A.nd × Fin (Module.finrank ℝ E2)) :
    (H.val ((s2SL A δ h0 hmono 0 w).1 il) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ k, s2cS A il.1 il.2 k x * H.val (w.1 (il.1, k)) x := by
  rw [val_s2SL]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun k => idCC.compMul (s2cS A il.1 il.2 k) (H.val (w.1 (il.1, k))),
    ae_all_iff.2 fun k => idCC.coeFn_compMul (contDiff_s2cS A il.1 il.2 k).continuous
      (tsupport_s2cS A il.1 il.2 k) (H.val (w.1 (il.1, k)))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun k _ => h2 k

lemma s2_ncMU_tcc (y c : sphere3.S) (v : E2) :
    tangentCoordChange 𝓘(ℝ, E2) (ncMU y) (ncMU c) (ncMU y) v =
      tangentCoordChange 𝓘(ℝ, E2) (y : S2) (c : S2) (y : S2) v := rfl

lemma sum_s2cT_rep (η : Section E2 sphere3) (i : Fin A.nd) (k : Fin (Module.finrank ℝ C2))
    (x : ℝ × ℝ) :
    ∑ l, s2cT A i k l x * discRep A i l η x =
      discRep (s2AtlasC A) i k (fun y => s2Psi y (η y)) x := by
  rw [discRep_const (X := sphere3) (A := s2AtlasC A) (fun _ => rfl)]
  have e : s2PsiC (A.center i) (sphere3.place (A.center i) (A.ε i) x)
      (tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt (A.center i) (A.ε i) x) (A.center i)
        (sphere3.discPt (A.center i) (A.ε i) x) (η (sphere3.discPt (A.center i) (A.ε i) x))) =
      s2Psi (sphere3.discPt (A.center i) (A.ε i) x)
        (η (sphere3.discPt (A.center i) (A.ε i) x)) :=
    s2PsiC_tcc (A.center i) (sphere3.place (A.center i) (A.ε i) x)
      (η (sphere3.discPt (A.center i) (A.ε i) x))
  change _ = discCut x * crd k (s2Psi (sphere3.discPt (A.center i) (A.ε i) x)
    (η (sphere3.discPt (A.center i) (A.ε i) x)))
  rw [← e, ← s2_sum_crd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [s2cT, discRep, s2_ncMU_tcc]
  have := discCut_mul_chiP x
  linear_combination (crd k (s2PsiC (A.center i) (sphere3.place (A.center i) (A.ε i) x)
    (Module.finBasis ℝ E2 l)) * crd l (tangentCoordChange 𝓘(ℝ, E2)
      (sphere3.discPt (A.center i) (A.ε i) x) (A.center i)
      (sphere3.discPt (A.center i) (A.ε i) x)
      (η (sphere3.discPt (A.center i) (A.ε i) x)))) * this

lemma sum_s2cS_rep (ζ : Section C2 sphere3) (i : Fin A.nd) (l : Fin (Module.finrank ℝ E2))
    (x : ℝ × ℝ) :
    ∑ k, s2cS A i l k x * discRep (s2AtlasC A) i k ζ x =
      discRep A i l (fun y => s2PsiInv y (ζ y)) x := by
  rw [Finset.sum_congr rfl fun k _ => by
    rw [discRep_const (X := sphere3) (A := s2AtlasC A) (fun _ => rfl)]]
  change _ = discCut x * crd l (s2PsiInvC (A.center i) (sphere3.place (A.center i) (A.ε i) x)
    (ζ (sphere3.discPt (A.center i) (A.ε i) x)))
  rw [← s2_sum_crd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [s2cS]
  have := discCut_mul_chiP x
  linear_combination (crd l (s2PsiInvC (A.center i) (sphere3.place (A.center i) (A.ε i) x)
    (Module.finBasis ℝ C2 k)) * crd k (ζ (sphere3.discPt (A.center i) (A.ε i) x))) * this

/-- **`T` represents `η ↦ Ψ η`.** -/
theorem s2T_isRep {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) :
    IsRep (A := s2AtlasC A) (fun y => s2Psi y (η y)) (s2TL A δ h0 hmono 0 v) := by
  have hnn : IsEmpty (Fin (s2AtlasC A).nn) := isEmpty_neck_of_nodes_empty rfl (s2AtlasC A)
  refine ⟨fun i k => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_s2T A δ h0 hmono v (i, k),
    ae_all_iff.2 fun l => hr.1 i l] with x h1 h2
  change H.val ((s2TL A δ h0 hmono 0 v).1 (i, k)) x = _
  rw [h1, ← sum_s2cT_rep A]
  exact Finset.sum_congr rfl fun l _ => by rw [← h2 l]; rfl

/-- **`S` represents `ζ ↦ Ψ⁻¹ ζ`.** -/
theorem s2S_isRep {ζ : Section C2 sphere3} {w : (blocks (s2AtlasC A) δ h0 hmono) 0}
    (hr : IsRep ζ w) : IsRep (fun y => s2PsiInv y (ζ y)) (s2SL A δ h0 hmono 0 w) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine ⟨fun i l => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_s2S A δ h0 hmono w (i, l),
    ae_all_iff.2 fun k => hr.1 i k] with x h1 h2
  change H.val ((s2SL A δ h0 hmono 0 w).1 (i, l)) x = _
  rw [h1, ← sum_s2cS_rep A]
  exact Finset.sum_congr rfl fun k _ => by rw [← h2 k]; rfl

lemma s2T_mem {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    s2TL A δ h0 hmono 0 v ∈ sectionSpace (s2AtlasC A) δ h0 hmono := by
  rw [s2_sectionSpace_eq A δ h0 hmono] at hv
  rw [sectionSpace_eq_of_nodes_empty continuous_const rfl (s2AtlasC A) δ h0 hmono]
  obtain ⟨η, hc, -, hr⟩ := hv
  exact ⟨_, s2_isCont_T hc, fun x y h => absurd h (notMem_empty _), s2T_isRep A δ h0 hmono hr⟩

lemma s2S_mem {w : (blocks (s2AtlasC A) δ h0 hmono) 0}
    (hw : w ∈ sectionSpace (s2AtlasC A) δ h0 hmono) :
    s2SL A δ h0 hmono 0 w ∈ sectionSpace A δ h0 hmono := by
  rw [sectionSpace_eq_of_nodes_empty continuous_const rfl (s2AtlasC A) δ h0 hmono] at hw
  rw [s2_sectionSpace_eq A δ h0 hmono]
  obtain ⟨ζ, hc, -, hr⟩ := hw
  exact ⟨_, s2_isCont_S hc, fun x y h => absurd h (notMem_empty _), s2S_isRep A δ h0 hmono hr⟩

end Blocks

/-! ## 5. The sc-isomorphism -/

section Sc

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `T` on level `m` of the section spaces. -/
def s2TLvl (m : ℕ) : (s2SecSc hA δ h0 hmono) m →L[ℝ] (secSc (s2AtlasC A) δ h0 hmono) m :=
  ((s2TL A δ h0 hmono m).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (blocks (s2AtlasC A) δ h0 hmono).toBase m (s2TL A δ h0 hmono m x.1) ∈
        sectionSpace (s2AtlasC A) δ h0 hmono
      rw [toBase_s2TL]
      exact s2T_mem A δ h0 hmono x.2

/-- `S` on level `m` of the section spaces. -/
def s2SLvl (m : ℕ) : (secSc (s2AtlasC A) δ h0 hmono) m →L[ℝ] (s2SecSc hA δ h0 hmono) m :=
  ((s2SL A δ h0 hmono m).comp ((blocks (s2AtlasC A) δ h0 hmono).levelSub
    (sectionSpace (s2AtlasC A) δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (blocks A δ h0 hmono).toBase m (s2SL A δ h0 hmono m x.1) ∈ sectionSpace A δ h0 hmono
      rw [toBase_s2SL]
      exact s2S_mem A δ h0 hmono x.2

/-- **`η ↦ Ψ η` as an sc-operator** `H^{3,δ₀}_c(S², TS²) → H^{3,δ₀}_c(S², ℂ²)`. -/
def s2TSc : ScOperator (s2SecSc hA δ h0 hmono) (secSc (s2AtlasC A) δ h0 hmono) where
  lvl m := s2TLvl hA δ h0 hmono m
  incl_comm m x := Subtype.ext ((blocks (s2AtlasC A) δ h0 hmono).toBase_injective m (by
    change (blocks (s2AtlasC A) δ h0 hmono).toBase (m + 1) (s2TL A δ h0 hmono (m + 1) x.1) =
      (blocks (s2AtlasC A) δ h0 hmono).toBase m
        (s2TL A δ h0 hmono m ((blocks A δ h0 hmono).incl m x.1))
    rw [toBase_s2TL, toBase_s2TL]
    rfl))

/-- **`ζ ↦ Ψ⁻¹ ζ` as an sc-operator** `H^{3,δ₀}_c(S², ℂ²) → H^{3,δ₀}_c(S², TS²)`. -/
def s2SSc : ScOperator (secSc (s2AtlasC A) δ h0 hmono) (s2SecSc hA δ h0 hmono) where
  lvl m := s2SLvl hA δ h0 hmono m
  incl_comm m x := Subtype.ext ((blocks A δ h0 hmono).toBase_injective m (by
    change (blocks A δ h0 hmono).toBase (m + 1) (s2SL A δ h0 hmono (m + 1) x.1) =
      (blocks A δ h0 hmono).toBase m
        (s2SL A δ h0 hmono m ((blocks (s2AtlasC A) δ h0 hmono).incl m x.1))
    rw [toBase_s2SL, toBase_s2SL]
    rfl))

lemma s2_exists_repC (y : (secSc (s2AtlasC A) δ h0 hmono) 0) :
    ∃ ζ : Section C2 sphere3, IsContSection (X := sphere3) (fun _ => (0 : C2)) ζ ∧
      IsRep ζ y.1 := by
  have hy : y.1 ∈ sectionsSub (s2AtlasC A) δ h0 hmono := by
    rw [← sectionSpace_eq_of_nodes_empty continuous_const rfl (s2AtlasC A) δ h0 hmono]; exact y.2
  obtain ⟨ζ, hc, -, hr⟩ := hy
  exact ⟨ζ, hc, hr⟩

lemma s2T_mem_ker (x : (s2SecSc hA δ h0 hmono) 0) :
    s2TSc hA δ h0 hmono 0 x ∈ iokSec0 jC2 (s2AtlasC A) δ h0 hmono (isHoloProj_projK 2) := by
  obtain ⟨η, -, hr⟩ := s2_exists_rep hA δ h0 hmono x
  refine LinearMap.mem_ker.2 (Subtype.ext ?_)
  change mulSecL (s2AtlasC A) δ h0 hmono (isHoloProj_projK 2).smooth 0
    (s2TL A δ h0 hmono 0 x.1) = 0
  have h1 := isRep_mulSec (s2AtlasC A) δ h0 hmono (isHoloProj_projK 2).smooth
    (s2T_isRep A δ h0 hmono hr)
  have e : (fun y : sphere3.S => projK 2 y (s2Psi y (η y))) = 0 :=
    funext fun y => P2_s2Psi y (η y)
  rw [e] at h1
  exact isRep_unique rfl h1 isRep_zero

lemma s2ST (x : (s2SecSc hA δ h0 hmono) 0) :
    s2SSc hA δ h0 hmono 0 (s2TSc hA δ h0 hmono 0 x) = x := by
  obtain ⟨η, -, hr⟩ := s2_exists_rep hA δ h0 hmono x
  apply Subtype.ext
  change s2SL A δ h0 hmono 0 (s2TL A δ h0 hmono 0 x.1) = x.1
  have h1 := s2S_isRep A δ h0 hmono (s2T_isRep A δ h0 hmono hr)
  have e : (fun y : sphere3.S => s2PsiInv y (s2Psi y (η y))) = η :=
    funext fun y => s2PsiInv_s2Psi y (η y)
  rw [e] at h1
  exact isRep_unique rfl h1 hr

lemma s2TS (y : (secSc (s2AtlasC A) δ h0 hmono) 0)
    (hy : y ∈ iokSec0 jC2 (s2AtlasC A) δ h0 hmono (isHoloProj_projK 2)) :
    s2TSc hA δ h0 hmono 0 (s2SSc hA δ h0 hmono 0 y) = y := by
  obtain ⟨ζ, hc, hr⟩ := s2_exists_repC δ h0 hmono y
  have hP : (fun y : sphere3.S => projK 2 y (ζ y)) = 0 := by
    have h1 := isRep_mulSec (s2AtlasC A) δ h0 hmono (isHoloProj_projK 2).smooth hr
    have hy' : mulLvl (s2AtlasC A) δ h0 hmono (isHoloProj_projK 2).smooth 0 y = 0 := hy
    have h2 : mulSecL (s2AtlasC A) δ h0 hmono (isHoloProj_projK 2).smooth 0 y.1 = 0 :=
      congrArg Subtype.val hy'
    rw [h2] at h1
    exact iok_eq_zero_of_isRep (isContSection_mul (isHoloProj_projK 2).smooth hc) h1
  apply Subtype.ext
  change s2TL A δ h0 hmono 0 (s2SL A δ h0 hmono 0 y.1) = y.1
  have h1 := s2T_isRep A δ h0 hmono (s2S_isRep A δ h0 hmono hr)
  have e : (fun y : sphere3.S => s2Psi y (s2PsiInv y (ζ y))) = ζ := funext fun y =>
    s2Psi_s2PsiInv y (congrFun hP y)
  rw [e] at h1
  exact isRep_unique rfl h1 hr

/-- **`H^{3,δ₀}_c(S², TS²) ≅ H^{3,δ₀}_c(S², O(2))`**: `η ↦ Ψ η` is an sc-isomorphism from the
section space at `u = id` onto the sections of `ker P₂` (`GWMemoir.iokSec`, the domain of
`okOp 2`). -/
def s2SecIso : ScIso (s2SecSc hA δ h0 hmono)
    (iokSec jC2 (s2AtlasC A) δ h0 hmono (isHoloProj_projK 2)) :=
  s2IsoOf (iok_isScSubspace_sec jC2 (s2AtlasC A) δ h0 hmono (isHoloProj_projK 2))
    (s2TSc hA δ h0 hmono) (s2SSc hA δ h0 hmono) (s2T_mem_ker hA δ h0 hmono)
    (s2ST hA δ h0 hmono) (s2TS hA δ h0 hmono)

/-- **`s2SecIso` maps the representatives of `η` to the representatives of `Ψ η`.** -/
theorem s2SecIso_isRep {η : Section E2 sphere3} {v : (s2SecSc hA δ h0 hmono) 0}
    (hr : IsRep η v.1) :
    IsRep (A := s2AtlasC A) (fun y => s2Psi y (η y)) (s2SecIso hA δ h0 hmono 0 v).1.1 :=
  s2T_isRep A δ h0 hmono hr

end Sc

end GWMemoir
