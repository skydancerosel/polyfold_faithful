import GWMemoir.S2DegMap
import GWMemoir.S2FrSecIso
import GWMemoir.LocAddMobIso

/-!
# `H^{3,δ₀}_c(S², u*TS²) ≅ H^{3,δ₀}_c(S², O(k))` for a smooth centre with `P_k = P₂ ∘ u`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118)
and Theorem 4.6 (p. 101), on `sphere3`, `Q = S²`.  For a smooth centre `u : S² → S²` the bundle
map `Ψ_u(y) = Ψ(u y) : T_{u y}S² → ker P₂(u y) ⊂ ℂ²` (`GWMemoir.s2Psi`) acts on the sections of
`u*TS²` by `η ↦ Ψ_u η`, with inverse `ζ ↦ Ψ_u⁻¹ ζ`.  If `projK k y = P₂(u y)` for all `y` (for
`u = u_d`, `k = 2d`: `GWMemoir.S2Deg.projK_powS`), these are the sections of `ker P_k ≅ O(k)`.

* `cAtlas A`: the atlas of the constant map `S² → ℂ²` with the disc charts of an atlas `A` of `u`;
* `psiM`, `psiInvM`: `Ψ_u` and `Ψ_u⁻¹` read in the chart at `u(c)`, smooth where `u(y)` lies in
  that chart (`contMDiffAt_psiM`, `contMDiffAt_psiInvM`);
* `isCont_T`, `isCont_S`: `Ψ_u η` and `Ψ_u⁻¹ ζ` are continuous;
* `degTL n`, `degSL n`: the block operators on every level; **`degT_isRep`**, **`degS_isRep`**;
* **`degSecIso`**: an sc-isomorphism from the section space at `u` (atlas `A` with discs in the
  charts) onto the sections of `ker P_k` of `GWMemoir.iokSec`, the domain of `okOp k`
  (`degSecIso_isRep`: it maps the representatives of `η` to those of `Ψ_u η`);
* **`powSecIso`**: the case `u = u_d`, `k = 2d`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Deg

/-! ## 1. The atlas of the constant map to `ℂ²` -/

section Atlas

variable {u : sphere3.S → S2} (A : SectionAtlas (E := E2) sphere3 u)

/-- The atlas of the constant map `S² → ℂ²`, `y ↦ 0`, with the charts of `A`. -/
abbrev cAtlas : SectionAtlas (E := C2) sphere3 (fun _ => (0 : C2)) where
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

/-! ## 2. `Ψ_u` in the charts -/

section Chart

variable {u : sphere3.S → S2}

variable (u) in
/-- `Ψ(u y) ∘ T_{u c → u y}`, read through the chart at `u c`. -/
def psiM (c y : sphere3.S) : E2 →L[ℝ] C2 := s2PsiC (u c) (chartAt E2 (u c) (u y))

variable (u) in
/-- `T_{u y → u c} ∘ Ψ(u y)⁻¹`, read through the chart at `u c`. -/
def psiInvM (c y : sphere3.S) : C2 →L[ℝ] E2 := s2PsiInvC (u c) (chartAt E2 (u c) (u y))

lemma psiM_tcc {c y : sphere3.S} (hy : u y ∈ (chartAt E2 (u c)).source) (v : E2) :
    psiM u c y (tangentCoordChange 𝓘(ℝ, E2) (u y) (u c) (u y) v) = s2Psi (u y) v :=
  s2PsiC_chart (u c) hy v

lemma psiInvM_eq {c y : sphere3.S} (hy : u y ∈ (chartAt E2 (u c)).source) (w : C2) :
    psiInvM u c y w = tangentCoordChange 𝓘(ℝ, E2) (u y) (u c) (u y) (s2PsiInv (u y) w) :=
  s2PsiInvC_chart (u c) hy w

lemma contMDiffAt_chart_comp (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (c : sphere3.S)
    {y : sphere3.S} (hy : u y ∈ (chartAt E2 (u c)).source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y => chartAt E2 (u c) (u y)) y :=
  (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E2)) hy).comp y (hu y)

lemma contMDiffAt_psiM (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (c : sphere3.S) {y : sphere3.S}
    (hy : u y ∈ (chartAt E2 (u c)).source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] C2) ∞ (psiM u c) y :=
  (contDiff_s2PsiC (u c)).contMDiff.contMDiffAt.comp y (contMDiffAt_chart_comp hu c hy)

lemma contMDiffAt_psiInvM (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (c : sphere3.S)
    {y : sphere3.S} (hy : u y ∈ (chartAt E2 (u c)).source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, C2 →L[ℝ] E2) ∞ (psiInvM u c) y :=
  (contDiff_s2PsiInvC (u c)).contMDiff.contMDiffAt.comp y (contMDiffAt_chart_comp hu c hy)

/-- **`y ↦ Ψ(u y) η(y)` is continuous** for `η` continuous along `u`. -/
lemma isCont_T (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {η : Section E2 sphere3}
    (hc : IsContSection u η) :
    IsContSection (X := sphere3) (fun _ => (0 : C2)) fun y => s2Psi (u y) (η y) := fun x => by
  simp only [tangentCoordChange_self (mem_extChartAt_source (I := 𝓘(ℝ, C2)) (0 : C2))]
  have hev : (fun y : sphere3.S => s2Psi (u y) (η y)) =ᶠ[𝓝 x] fun y =>
      psiM u x y (tangentCoordChange 𝓘(ℝ, E2) (u y) (u x) (u y) (η y)) := by
    filter_upwards [((chartAt E2 (u x)).open_source.preimage hu.continuous).mem_nhds
      (mem_chart_source E2 (u x))] with y hy
    exact (psiM_tcc hy (η y)).symm
  refine ContinuousAt.congr ?_ hev.symm
  exact (contMDiffAt_psiM hu x (mem_chart_source E2 (u x))).continuousAt.clm_apply (hc x)

/-- **`y ↦ Ψ(u y)⁻¹ ζ(y)` is continuous** for `ζ` continuous. -/
lemma isCont_S (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {ζ : Section C2 sphere3}
    (hc : IsContSection (X := sphere3) (fun _ => (0 : C2)) ζ) :
    IsContSection u fun y => s2PsiInv (u y) (ζ y) := fun x => by
  have hζ := continuous_of_isContSection (X := sphere3) (fun _ => rfl) hc
  have hev : (fun y : sphere3.S =>
      tangentCoordChange 𝓘(ℝ, E2) (u y) (u x) (u y) (s2PsiInv (u y) (ζ y))) =ᶠ[𝓝 x]
        fun y => psiInvM u x y (ζ y) := by
    filter_upwards [((chartAt E2 (u x)).open_source.preimage hu.continuous).mem_nhds
      (mem_chart_source E2 (u x))] with y hy
    exact (psiInvM_eq hy (ζ y)).symm
  refine ContinuousAt.congr ?_ hev.symm
  exact (contMDiffAt_psiInvM hu x (mem_chart_source E2 (u x))).continuousAt.clm_apply
    hζ.continuousAt

end Chart

/-! ## 3. The block operators -/

section Blocks

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  (A : SectionAtlas (E := E2) sphere3 u) (hA : DiscsInCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

include hu hA

/-- The coefficient of `T` in the disc chart `i`: `χ · e_k*(Ψ_u(z_p) e_l)` in the charts. -/
def degCT (i : Fin A.nd) (k : Fin (Module.finrank ℝ C2)) (l : Fin (Module.finrank ℝ E2))
    (p : ℝ × ℝ) : ℝ :=
  chiP p * crd k (psiM u (A.center i) (sphere3.discPt (A.center i) (A.ε i) p)
    (Module.finBasis ℝ E2 l))

/-- The coefficient of `S` in the disc chart `i`: `χ · e_l*(Ψ_u⁻¹(z_p) e_k)` in the charts. -/
def degCS (i : Fin A.nd) (l : Fin (Module.finrank ℝ E2)) (k : Fin (Module.finrank ℝ C2))
    (p : ℝ × ℝ) : ℝ :=
  chiP p * crd l (psiInvM u (A.center i) (sphere3.discPt (A.center i) (A.ε i) p)
    (Module.finBasis ℝ C2 k))

lemma deg_isOpen_U (i : Fin A.nd) : IsOpen {p : ℝ × ℝ |
    u (sphere3.discPt (A.center i) (A.ε i) p) ∈ (chartAt E2 (u (A.center i))).source} :=
  (chartAt E2 (u (A.center i))).open_source.preimage
    (hu.continuous.comp (continuous_discPt sphere3_chartsOnto _ _))

lemma deg_KP_sub_U (i : Fin A.nd) : KP ⊆ {p : ℝ × ℝ |
    u (sphere3.discPt (A.center i) (A.ε i) p) ∈ (chartAt E2 (u (A.center i))).source} :=
  fun p hp => by have h := hA i p hp; rwa [extChartAt_source] at h

lemma contDiff_degCT (i : Fin A.nd) (k : Fin (Module.finrank ℝ C2))
    (l : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (degCT A i k l) := by
  refine contDiff_mul_of_compact contDiff_chiP
    (fun p hp => image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_chiP h)) isClosed_KP
    (deg_isOpen_U hu A hA i) (deg_KP_sub_U hu A hA i) fun p hp => ?_
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2 →L[ℝ] C2) ∞ (fun p => psiM u (A.center i)
      (sphere3.discPt (A.center i) (A.ε i) p)) p :=
    (contMDiffAt_psiM hu _ hp).comp p (contMDiff_discPt sphere3_chartsOnto _ _ p)
  exact ((crdL k).contDiff.contDiffAt.comp p
    ((contMDiffAt_iff_contDiffAt.1 h1).clm_apply contDiffAt_const)).contDiffWithinAt

lemma contDiff_degCS (i : Fin A.nd) (l : Fin (Module.finrank ℝ E2))
    (k : Fin (Module.finrank ℝ C2)) : ContDiff ℝ ∞ (degCS A i l k) := by
  refine contDiff_mul_of_compact contDiff_chiP
    (fun p hp => image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_chiP h)) isClosed_KP
    (deg_isOpen_U hu A hA i) (deg_KP_sub_U hu A hA i) fun p hp => ?_
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, C2 →L[ℝ] E2) ∞ (fun p => psiInvM u (A.center i)
      (sphere3.discPt (A.center i) (A.ε i) p)) p :=
    (contMDiffAt_psiInvM hu _ hp).comp p (contMDiff_discPt sphere3_chartsOnto _ _ p)
  exact ((crdL l).contDiff.contDiffAt.comp p
    ((contMDiffAt_iff_contDiffAt.1 h1).clm_apply contDiffAt_const)).contDiffWithinAt

lemma tsupport_degCT (i : Fin A.nd) (k : Fin (Module.finrank ℝ C2))
    (l : Fin (Module.finrank ℝ E2)) : tsupport (degCT A i k l) ⊆ idCC.K :=
  (tsupport_mul_subset_left).trans tsupport_chiP

lemma tsupport_degCS (i : Fin A.nd) (l : Fin (Module.finrank ℝ E2))
    (k : Fin (Module.finrank ℝ C2)) : tsupport (degCS A i l k) ⊆ idCC.K :=
  (tsupport_mul_subset_left).trans tsupport_chiP

/-- The block `(i, k)` of `T` on level `n`. -/
def degTBlk (n : ℕ) (ik : Fin A.nd × Fin (Module.finrank ℝ C2)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ l, (idCC.op (3 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_degCT hu A hA ik.1 ik.2 l)
      (tsupport_degCT hu A hA ik.1 ik.2 l) (Neck.δ_nonneg δ h0 hmono n)).comp
        (secProjL δ h0 hmono n (ik.1, l))

/-- The block `(i, l)` of `S` on level `n`. -/
def degSBlk (n : ℕ) (il : Fin A.nd × Fin (Module.finrank ℝ E2)) :
    (blocks (cAtlas A) δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ k, (idCC.op (3 + n) (Neck.δ_nonneg δ h0 hmono n) (contDiff_degCS hu A hA il.1 il.2 k)
      (tsupport_degCS hu A hA il.1 il.2 k) (Neck.δ_nonneg δ h0 hmono n)).comp
        (secProjL (A := cAtlas A) δ h0 hmono n (il.1, k))

/-- **`T` on the blocks of level `n`**, `0` on the neck blocks. -/
def degTL (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (blocks (cAtlas A) δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun ik => degTBlk hu A hA δ h0 hmono n ik).prod 0

/-- **`S` on the blocks of level `n`**, `0` on the neck blocks. -/
def degSL (n : ℕ) : (blocks (cAtlas A) δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun il => degSBlk hu A hA δ h0 hmono n il).prod 0

lemma val_degTL (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (ik : Fin A.nd × Fin (Module.finrank ℝ C2)) :
    H.val ((degTL hu A hA δ h0 hmono n v).1 ik) =
      ∑ l, idCC.compMul (degCT A ik.1 ik.2 l) (H.val (v.1 (ik.1, l))) := by
  change H.val (degTBlk hu A hA δ h0 hmono n ik v) = _
  rw [degTBlk, _root_.sum_apply]
  refine (map_sum (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun l _ => ?_)
  exact ChartChange.val_op (contDiff_degCT hu A hA ik.1 ik.2 l) (tsupport_degCT hu A hA ik.1 ik.2 l)
    (Neck.δ_nonneg δ h0 hmono n) _

lemma val_degSL (n : ℕ) (w : (blocks (cAtlas A) δ h0 hmono) n)
    (il : Fin A.nd × Fin (Module.finrank ℝ E2)) :
    H.val ((degSL hu A hA δ h0 hmono n w).1 il) =
      ∑ k, idCC.compMul (degCS A il.1 il.2 k) (H.val (w.1 (il.1, k))) := by
  change H.val (degSBlk hu A hA δ h0 hmono n il w) = _
  rw [degSBlk, _root_.sum_apply]
  refine (map_sum (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun k _ => ?_)
  exact ChartChange.val_op (contDiff_degCS hu A hA il.1 il.2 k) (tsupport_degCS hu A hA il.1 il.2 k)
    (Neck.δ_nonneg δ h0 hmono n) _

lemma toBase_degTL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (blocks (cAtlas A) δ h0 hmono).toBase n (degTL hu A hA δ h0 hmono n v) =
      degTL hu A hA δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) := by
  have hnn : IsEmpty (Fin (cAtlas A).nn) := isEmpty_neck_of_nodes_empty rfl (cAtlas A)
  refine Prod.ext (funext fun ik => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_blocks_toBase n _ ik).trans ?_).trans (val_degTL hu A hA δ h0 hmono 0 _ ik).symm
  rw [val_degTL]
  exact Finset.sum_congr rfl fun l _ => by rw [val_blocks_toBase]

lemma toBase_degSL (n : ℕ) (w : (blocks (cAtlas A) δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (degSL hu A hA δ h0 hmono n w) =
      degSL hu A hA δ h0 hmono 0 ((blocks (cAtlas A) δ h0 hmono).toBase n w) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun il => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine ((val_blocks_toBase n _ il).trans ?_).trans (val_degSL hu A hA δ h0 hmono 0 _ il).symm
  rw [val_degSL]
  exact Finset.sum_congr rfl fun k _ => by rw [val_blocks_toBase]

lemma coeFn_degT (v : (blocks A δ h0 hmono) 0) (ik : Fin A.nd × Fin (Module.finrank ℝ C2)) :
    (H.val ((degTL hu A hA δ h0 hmono 0 v).1 ik) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, degCT A ik.1 ik.2 l x * H.val (v.1 (ik.1, l)) x := by
  rw [val_degTL]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun l => idCC.compMul (degCT A ik.1 ik.2 l) (H.val (v.1 (ik.1, l))),
    ae_all_iff.2 fun l => idCC.coeFn_compMul (contDiff_degCT hu A hA ik.1 ik.2 l).continuous
      (tsupport_degCT hu A hA ik.1 ik.2 l) (H.val (v.1 (ik.1, l)))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => h2 l

lemma coeFn_degS (w : (blocks (cAtlas A) δ h0 hmono) 0)
    (il : Fin A.nd × Fin (Module.finrank ℝ E2)) :
    (H.val ((degSL hu A hA δ h0 hmono 0 w).1 il) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ k, degCS A il.1 il.2 k x * H.val (w.1 (il.1, k)) x := by
  rw [val_degSL]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun k => idCC.compMul (degCS A il.1 il.2 k) (H.val (w.1 (il.1, k))),
    ae_all_iff.2 fun k => idCC.coeFn_compMul (contDiff_degCS hu A hA il.1 il.2 k).continuous
      (tsupport_degCS hu A hA il.1 il.2 k) (H.val (w.1 (il.1, k)))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun k _ => h2 k

lemma sum_degCT_rep (η : Section E2 sphere3) (i : Fin A.nd) (k : Fin (Module.finrank ℝ C2))
    (x : ℝ × ℝ) :
    ∑ l, degCT A i k l x * discRep A i l η x =
      discRep (cAtlas A) i k (fun y => s2Psi (u y) (η y)) x := by
  rw [discRep_const (X := sphere3) (A := cAtlas A) (fun _ => rfl)]
  set y := sphere3.discPt (A.center i) (A.ε i) x
  set w := tangentCoordChange 𝓘(ℝ, E2) (u y) (u (A.center i)) (u y) (η y)
  have hsum : ∑ l, degCT A i k l x * discRep A i l η x =
      discCut x * crd k (psiM u (A.center i) y w) := by
    rw [← s2_sum_crd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [degCT, discRep]
    have := discCut_mul_chiP x
    linear_combination (crd k (psiM u (A.center i) y (Module.finBasis ℝ E2 l)) * crd l w) * this
  rw [hsum]
  by_cases hc : discCut x = 0
  · simp [hc]
  · have hy := (A.disc_chart i x (discD_of_discCut_ne hc)).2
    rw [extChartAt_source] at hy
    rw [psiM_tcc hy]

lemma sum_degCS_rep (ζ : Section C2 sphere3) (i : Fin A.nd) (l : Fin (Module.finrank ℝ E2))
    (x : ℝ × ℝ) :
    ∑ k, degCS A i l k x * discRep (cAtlas A) i k ζ x =
      discRep A i l (fun y => s2PsiInv (u y) (ζ y)) x := by
  rw [Finset.sum_congr rfl fun k _ => by
    rw [discRep_const (X := sphere3) (A := cAtlas A) (fun _ => rfl)]]
  set y := sphere3.discPt (A.center i) (A.ε i) x
  have hsum : ∑ k, degCS A i l k x * (discCut x * crd k (ζ y)) =
      discCut x * crd l (psiInvM u (A.center i) y (ζ y)) := by
    rw [← s2_sum_crd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [degCS]
    have := discCut_mul_chiP x
    linear_combination (crd l (psiInvM u (A.center i) y (Module.finBasis ℝ C2 k)) *
      crd k (ζ y)) * this
  rw [hsum]
  simp only [discRep]
  by_cases hc : discCut x = 0
  · simp [hc]
  · have hy := (A.disc_chart i x (discD_of_discCut_ne hc)).2
    rw [extChartAt_source] at hy
    rw [psiInvM_eq hy]

/-- **`T` represents `η ↦ Ψ_u η`.** -/
theorem degT_isRep {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) :
    IsRep (A := cAtlas A) (fun y => s2Psi (u y) (η y)) (degTL hu A hA δ h0 hmono 0 v) := by
  have hnn : IsEmpty (Fin (cAtlas A).nn) := isEmpty_neck_of_nodes_empty rfl (cAtlas A)
  refine ⟨fun i k => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_degT hu A hA δ h0 hmono v (i, k),
    ae_all_iff.2 fun l => hr.1 i l] with x h1 h2
  change H.val ((degTL hu A hA δ h0 hmono 0 v).1 (i, k)) x = _
  rw [h1, ← sum_degCT_rep hu A hA]
  exact Finset.sum_congr rfl fun l _ => by rw [← h2 l]; rfl

/-- **`S` represents `ζ ↦ Ψ_u⁻¹ ζ`.** -/
theorem degS_isRep {ζ : Section C2 sphere3} {w : (blocks (cAtlas A) δ h0 hmono) 0}
    (hr : IsRep ζ w) :
    IsRep (fun y => s2PsiInv (u y) (ζ y)) (degSL hu A hA δ h0 hmono 0 w) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine ⟨fun i l => ?_, fun j => isEmptyElim j⟩
  filter_upwards [coeFn_degS hu A hA δ h0 hmono w (i, l),
    ae_all_iff.2 fun k => hr.1 i k] with x h1 h2
  change H.val ((degSL hu A hA δ h0 hmono 0 w).1 (i, l)) x = _
  rw [h1, ← sum_degCS_rep hu A hA]
  exact Finset.sum_congr rfl fun k _ => by rw [← h2 k]; rfl

lemma degT_mem {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    degTL hu A hA δ h0 hmono 0 v ∈ sectionSpace (cAtlas A) δ h0 hmono := by
  rw [sectionSpace_eq_of_nodes_empty hu.continuous rfl A δ h0 hmono] at hv
  rw [sectionSpace_eq_of_nodes_empty continuous_const rfl (cAtlas A) δ h0 hmono]
  obtain ⟨η, hc, -, hr⟩ := hv
  exact ⟨_, isCont_T hu hc, fun x y h => absurd h (notMem_empty _),
    degT_isRep hu A hA δ h0 hmono hr⟩

lemma degS_mem {w : (blocks (cAtlas A) δ h0 hmono) 0}
    (hw : w ∈ sectionSpace (cAtlas A) δ h0 hmono) :
    degSL hu A hA δ h0 hmono 0 w ∈ sectionSpace A δ h0 hmono := by
  rw [sectionSpace_eq_of_nodes_empty continuous_const rfl (cAtlas A) δ h0 hmono] at hw
  rw [sectionSpace_eq_of_nodes_empty hu.continuous rfl A δ h0 hmono]
  obtain ⟨ζ, hc, -, hr⟩ := hw
  exact ⟨_, isCont_S hu hc, fun x y h => absurd h (notMem_empty _),
    degS_isRep hu A hA δ h0 hmono hr⟩

end Blocks

/-! ## 4. The sc-isomorphism -/

section Sc

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- **The section space at `u`**: `H^{3,δ₀}_c(S², u*TS²)` with its sc-structure. -/
abbrev degSecSc : ScBanach :=
  sectionSc A δ h0 hmono (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto hu A hA δ h0 hmono)

/-- **The fibre at `u`** for `J = jStd`. -/
abbrev degFibSc : ScBanach :=
  fibreSc jStd A δ h0 hmono
    (formsDense_of_discsInCharts rfl sphere3_chartsOnto hu jStd A hA δ h0 hmono)

lemma deg_exists_rep (x : (degSecSc hu hA δ h0 hmono) 0) :
    ∃ η : Section E2 sphere3, IsContSection u η ∧ IsRep η x.1 := by
  have hx : x.1 ∈ sectionsSub A δ h0 hmono := by
    rw [← sectionSpace_eq_of_nodes_empty hu.continuous rfl A δ h0 hmono]; exact x.2
  obtain ⟨η, hc, -, hr⟩ := hx
  exact ⟨η, hc, hr⟩

lemma deg_exists_repC (y : (secSc (cAtlas A) δ h0 hmono) 0) :
    ∃ ζ : Section C2 sphere3, IsContSection (X := sphere3) (fun _ => (0 : C2)) ζ ∧
      IsRep ζ y.1 := by
  have hy : y.1 ∈ sectionsSub (cAtlas A) δ h0 hmono := by
    rw [← sectionSpace_eq_of_nodes_empty continuous_const rfl (cAtlas A) δ h0 hmono]; exact y.2
  obtain ⟨ζ, hc, -, hr⟩ := hy
  exact ⟨ζ, hc, hr⟩

/-- `T` on level `m` of the section spaces. -/
def degTLvl (m : ℕ) : (degSecSc hu hA δ h0 hmono) m →L[ℝ] (secSc (cAtlas A) δ h0 hmono) m :=
  ((degTL hu A hA δ h0 hmono m).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (blocks (cAtlas A) δ h0 hmono).toBase m (degTL hu A hA δ h0 hmono m x.1) ∈
        sectionSpace (cAtlas A) δ h0 hmono
      rw [toBase_degTL]
      exact degT_mem hu A hA δ h0 hmono x.2

/-- `S` on level `m` of the section spaces. -/
def degSLvl (m : ℕ) : (secSc (cAtlas A) δ h0 hmono) m →L[ℝ] (degSecSc hu hA δ h0 hmono) m :=
  ((degSL hu A hA δ h0 hmono m).comp ((blocks (cAtlas A) δ h0 hmono).levelSub
    (sectionSpace (cAtlas A) δ h0 hmono) m).subtypeL).codRestrict _
    fun x => by
      change (blocks A δ h0 hmono).toBase m (degSL hu A hA δ h0 hmono m x.1) ∈
        sectionSpace A δ h0 hmono
      rw [toBase_degSL]
      exact degS_mem hu A hA δ h0 hmono x.2

/-- **`η ↦ Ψ_u η` as an sc-operator** `H^{3,δ₀}_c(S², u*TS²) → H^{3,δ₀}_c(S², ℂ²)`. -/
def degTSc : ScOperator (degSecSc hu hA δ h0 hmono) (secSc (cAtlas A) δ h0 hmono) where
  lvl m := degTLvl hu hA δ h0 hmono m
  incl_comm m x := Subtype.ext ((blocks (cAtlas A) δ h0 hmono).toBase_injective m (by
    change (blocks (cAtlas A) δ h0 hmono).toBase (m + 1)
        (degTL hu A hA δ h0 hmono (m + 1) x.1) =
      (blocks (cAtlas A) δ h0 hmono).toBase m
        (degTL hu A hA δ h0 hmono m ((blocks A δ h0 hmono).incl m x.1))
    rw [toBase_degTL, toBase_degTL]
    rfl))

/-- **`ζ ↦ Ψ_u⁻¹ ζ` as an sc-operator** `H^{3,δ₀}_c(S², ℂ²) → H^{3,δ₀}_c(S², u*TS²)`. -/
def degSSc : ScOperator (secSc (cAtlas A) δ h0 hmono) (degSecSc hu hA δ h0 hmono) where
  lvl m := degSLvl hu hA δ h0 hmono m
  incl_comm m x := Subtype.ext ((blocks A δ h0 hmono).toBase_injective m (by
    change (blocks A δ h0 hmono).toBase (m + 1) (degSL hu A hA δ h0 hmono (m + 1) x.1) =
      (blocks A δ h0 hmono).toBase m
        (degSL hu A hA δ h0 hmono m ((blocks (cAtlas A) δ h0 hmono).incl m x.1))
    rw [toBase_degSL, toBase_degSL]
    rfl))

variable {k : ℕ} (hk : ∀ y : sphere3.S, projK k y = P2 (u y))

include hk in
lemma degT_mem_ker (x : (degSecSc hu hA δ h0 hmono) 0) :
    degTSc hu hA δ h0 hmono 0 x ∈ iokSec0 jC2 (cAtlas A) δ h0 hmono (isHoloProj_projK k) := by
  obtain ⟨η, -, hr⟩ := deg_exists_rep hu hA δ h0 hmono x
  refine LinearMap.mem_ker.2 (Subtype.ext ?_)
  change mulSecL (cAtlas A) δ h0 hmono (isHoloProj_projK k).smooth 0
    (degTL hu A hA δ h0 hmono 0 x.1) = 0
  have h1 := isRep_mulSec (cAtlas A) δ h0 hmono (isHoloProj_projK k).smooth
    (degT_isRep hu A hA δ h0 hmono hr)
  have e : (fun y : sphere3.S => projK k y (s2Psi (u y) (η y))) = 0 :=
    funext fun y => by rw [hk]; exact P2_s2Psi _ (η y)
  rw [e] at h1
  exact isRep_unique rfl h1 isRep_zero

lemma degST (x : (degSecSc hu hA δ h0 hmono) 0) :
    degSSc hu hA δ h0 hmono 0 (degTSc hu hA δ h0 hmono 0 x) = x := by
  obtain ⟨η, -, hr⟩ := deg_exists_rep hu hA δ h0 hmono x
  apply Subtype.ext
  change degSL hu A hA δ h0 hmono 0 (degTL hu A hA δ h0 hmono 0 x.1) = x.1
  have h1 := degS_isRep hu A hA δ h0 hmono (degT_isRep hu A hA δ h0 hmono hr)
  have e : (fun y : sphere3.S => s2PsiInv (u y) (s2Psi (u y) (η y))) = η :=
    funext fun y => s2PsiInv_s2Psi _ (η y)
  rw [e] at h1
  exact isRep_unique rfl h1 hr

include hk in
lemma degTS (y : (secSc (cAtlas A) δ h0 hmono) 0)
    (hy : y ∈ iokSec0 jC2 (cAtlas A) δ h0 hmono (isHoloProj_projK k)) :
    degTSc hu hA δ h0 hmono 0 (degSSc hu hA δ h0 hmono 0 y) = y := by
  obtain ⟨ζ, hc, hr⟩ := deg_exists_repC δ h0 hmono y
  have hP : (fun y : sphere3.S => projK k y (ζ y)) = 0 := by
    have h1 := isRep_mulSec (cAtlas A) δ h0 hmono (isHoloProj_projK k).smooth hr
    have hy' : mulLvl (cAtlas A) δ h0 hmono (isHoloProj_projK k).smooth 0 y = 0 := hy
    have h2 : mulSecL (cAtlas A) δ h0 hmono (isHoloProj_projK k).smooth 0 y.1 = 0 :=
      congrArg Subtype.val hy'
    rw [h2] at h1
    exact iok_eq_zero_of_isRep (isContSection_mul (isHoloProj_projK k).smooth hc) h1
  apply Subtype.ext
  change degTL hu A hA δ h0 hmono 0 (degSL hu A hA δ h0 hmono 0 y.1) = y.1
  have h1 := degT_isRep hu A hA δ h0 hmono (degS_isRep hu A hA δ h0 hmono hr)
  have e : (fun y : sphere3.S => s2Psi (u y) (s2PsiInv (u y) (ζ y))) = ζ := funext fun y =>
    s2Psi_s2PsiInv _ (by rw [← hk]; exact congrFun hP y)
  rw [e] at h1
  exact isRep_unique rfl h1 hr

/-- **`H^{3,δ₀}_c(S², u*TS²) ≅ H^{3,δ₀}_c(S², O(k))`**: `η ↦ Ψ_u η` is an sc-isomorphism from
the section space at `u` onto the sections of `ker P_k` (`GWMemoir.iokSec`, the domain of
`okOp k`), when `P_k = P₂ ∘ u`. -/
def degSecIso : ScIso (degSecSc hu hA δ h0 hmono)
    (iokSec jC2 (cAtlas A) δ h0 hmono (isHoloProj_projK k)) :=
  s2IsoOf (iok_isScSubspace_sec jC2 (cAtlas A) δ h0 hmono (isHoloProj_projK k))
    (degTSc hu hA δ h0 hmono) (degSSc hu hA δ h0 hmono) (degT_mem_ker hu hA δ h0 hmono hk)
    (degST hu hA δ h0 hmono) (degTS hu hA δ h0 hmono hk)

/-- **`degSecIso` maps the representatives of `η` to the representatives of `Ψ_u η`.** -/
theorem degSecIso_isRep {η : Section E2 sphere3} {v : (degSecSc hu hA δ h0 hmono) 0}
    (hr : IsRep η v.1) :
    IsRep (A := cAtlas A) (fun y => s2Psi (u y) (η y))
      (degSecIso hu hA δ h0 hmono hk 0 v).1.1 :=
  degT_isRep hu A hA δ h0 hmono hr

end Sc

/-! ## 5. At `u_d` -/

section Pow

variable {d : ℕ} (hd : d ≠ 0) {A : SectionAtlas (E := E2) sphere3 (powS d)}
  (hA : DiscsInCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **`H^{3,δ₀}_c(S², u_d*TS²) ≅ H^{3,δ₀}_c(S², O(2d))`**, the domain of `okOp (2d)`. -/
def powSecIso : ScIso (degSecSc (contMDiff_powS d hd) hA δ h0 hmono)
    (iokSec jC2 (cAtlas A) δ h0 hmono (isHoloProj_projK (2 * d))) :=
  degSecIso (contMDiff_powS d hd) hA δ h0 hmono (projK_powS d hd)

theorem powSecIso_isRep {η : Section E2 sphere3}
    {v : (degSecSc (contMDiff_powS d hd) hA δ h0 hmono) 0} (hr : IsRep η v.1) :
    IsRep (A := cAtlas A) (fun y => degPsi d y (η y)) (powSecIso hd hA δ h0 hmono 0 v).1.1 :=
  degSecIso_isRep (contMDiff_powS d hd) hA δ h0 hmono (projK_powS d hd) hr

/-- **An atlas of `u_d` with discs in the charts exists.** -/
theorem exists_powAtlas (hd : d ≠ 0) :
    ∃ A : SectionAtlas (E := E2) sphere3 (powS d), DiscsInCharts A := by
  obtain ⟨A, hA, -⟩ := exists_atlas_two (contMDiff_powS d hd).continuous
    (contMDiff_powS d hd).continuous
  exact ⟨A, hA⟩

end Pow

end S2Deg

end GWMemoir
