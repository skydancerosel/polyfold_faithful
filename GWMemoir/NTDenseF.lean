import GWMemoir.NTDense
import GWMemoir.NTChartEx

/-!
# The smooth forms are dense along the centre of a nodal chart on a tree of spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7: the fibre of
`W` over `u`, the `(0,1)`-forms of class `(2, δ₀)`) and §2.4 (p. 51), for genus `0`,
`Q = ℙ¹ = S²`, `J = jStd`, at a normalized centre `c : NTCentre T` on a tree of round spheres
with the data `C : NTChart T c`; the generalization of `GWMemoir.P1NCGDens` from `twoSpheres` to
trees.

## The decomposition

A form `ξ` along `c.fold` is `ξ = κ ξ + (∑ⱼ χ₃ⱼ) Γ ((∑ⱼ χ₄ⱼ) Γ⁻¹ ξ)` (`nt_decomp_form`), with
`κ = ntKap T` of `GWMemoir.NTDense`.  The structure `jStd` is constant in the chart at `e₂`, so
`Γ` and `Γ⁻¹` preserve anti-linearity where the cut-off is nonzero (`ntUpF_anti`,
`ntDownF_anti`).

* **`nt_exists_partF`**: the operator of `ξ ↦ κ ξ`, `½ (G + P G)` with `G` the change of atlas
  with the functions `κ ρ_i` and `P` the projection to the forms anti-linear along `c.fold`.  It
  commutes with the inclusions of the levels, maps every tuple of blocks into the fibre, and maps
  the representatives of an anti-linear `ξ` to those of `κ ξ`.

## Results

* **`nt_formsDense`**: `FormsDense jStd C.ntAtlas C.δ C.h0 C.hmono`, from the density along the
  constant map on every tree (`SphTree.ntLevelsStd`);
* `ntFib C`: the fibre along `c.fold` as an sc-Banach space, levels the forms of class
  `(2 + m, δ_m)` (`ntFib_mem_iff`);
* **`nt_exists_dense_sphTree2`**, **`nt_exists_dense_chain3`**: on `sphTree2` at `ntCentre2`
  (`= p1NFold`, `σ = inl e₁`) and on `chain3` at `ntCentre3` (`σ = (e₀, e₁)` on the first
  sphere) there are chart data for which the sections and the forms along the centre are dense
  and `E_c` is an sc-subspace of the block space.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The changes of frame preserve anti-linearity -/

section Anti

variable {m : ℕ} {T : SphTree m} {c : NTCentre T}

/-- **`Γ` intertwines `jStd` at `e₂` and at `c(y)`**, where `c(y)` lies in the chart at `e₂`. -/
lemma ntGam_j {y : T.X.S} (h2 : c.fold y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source)
    (w : E2) : jStdMap (c.fold y) (ntGam c y w) = ntGam c y (jStdMap (pt 2 : S2) w) := by
  unfold ntGam
  have h := p1nc_tcc_j h2 (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (c.fold y) (c.fold y) w)
  rw [tangentCoordChange_comp ⟨⟨h2, mem_extChartAt_source _⟩, h2⟩,
    tangentCoordChange_self h2] at h
  have h' := congrArg (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (c.fold y) (c.fold y)) h
  rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, h2⟩, mem_extChartAt_source _⟩,
    tangentCoordChange_self (mem_extChartAt_source _)] at h'
  rw [p1ncg_j_pt]
  exact h'

variable {χ : T.X.S → ℝ}
  (hsupp : ∀ x ∈ tsupport χ, c.fold x ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source)

include hsupp in
/-- `χ Γ ξ` is anti-linear along `c.fold` when `ξ` is anti-linear along the constant map. -/
lemma ntUpF_anti {ξ : Form E2 T.X} (h : IsAntiOff jStd T.X (fun _ => (pt 2 : S2)) ξ) :
    IsAntiOff jStd T.X c.fold (ntUpF c χ ξ) := by
  intro y hy
  by_cases hχy : χ y = 0
  · have e : ntUpF c χ ξ y = 0 := by simp [ntUpF, hχy]
    rw [e]; exact Submodule.zero_mem _
  have h2 := hsupp y (subset_tsupport _ hχy)
  refine Submodule.smul_mem _ _ ?_
  have ha : (jStd.J (pt 2 : S2)).comp (ξ y) = -((ξ y).comp (T.X.j.J y)) := h y hy
  change (jStd.J (c.fold y)).comp ((ntGam c y).comp (ξ y)) =
    -(((ntGam c y).comp (ξ y)).comp (T.X.j.J y))
  ext1 v
  have ha' := congrArg (fun L : E2 →L[ℝ] E2 => ntGam c y (L v)) ha
  simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg] at ha' ⊢
  rw [← ha']
  exact ntGam_j h2 _

include hsupp in
/-- `χ Γ⁻¹ ξ` is anti-linear along the constant map when `ξ` is anti-linear along `c.fold`. -/
lemma ntDownF_anti {ξ : Form E2 T.X} (h : IsAntiOff jStd T.X c.fold ξ) :
    IsAntiOff jStd T.X (fun _ => (pt 2 : S2)) (ntDownF c χ ξ) := by
  intro y hy
  by_cases hχy : χ y = 0
  · have e : ntDownF c χ ξ y = 0 := by simp [ntDownF, hχy]
    rw [e]; exact Submodule.zero_mem _
  have h2 := hsupp y (subset_tsupport _ hχy)
  refine Submodule.smul_mem _ _ ?_
  have ha : (jStd.J (c.fold y)).comp (ξ y) = -((ξ y).comp (T.X.j.J y)) := h y hy
  change (jStd.J (pt 2 : S2)).comp
      ((tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (pt 2 : S2) (c.fold y)).comp (ξ y)) =
    -(((tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (pt 2 : S2) (c.fold y)).comp (ξ y)).comp
      (T.X.j.J y))
  ext1 v
  have ha' := congrArg (fun L : E2 →L[ℝ] E2 =>
    tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (pt 2 : S2) (c.fold y) (L v)) ha
  simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg] at ha' ⊢
  rw [← ha']
  change jStdMap (pt 2 : S2) _ = _
  rw [p1ncg_j_pt]
  exact (p1nc_tcc_j h2 _).symm

include hsupp in
/-- **`χ' Γ (χ Γ⁻¹ ξ) = χ ξ`** when `χ' = 1` where `χ ≠ 0`. -/
lemma nt_recomposeF {χ' : T.X.S → ℝ} (h1 : ∀ y, χ y ≠ 0 → χ' y = 1) (ξ : Form E2 T.X) :
    ntUpF c χ' (ntDownF c χ ξ) = fun y => χ y • ξ y := by
  funext y
  ext1 v
  have h := congrFun (nt_recompose hsupp h1 (fun y => ξ y v)) y
  simpa [ntUpF, ntDownF, ntUp, ntDown] using h

variable (C : NTChart T c)

include C in
/-- **`∑ⱼ χ₃ⱼ Γ ((∑ⱼ χ₄ⱼ) Γ⁻¹ ξ) + κ ξ = ξ`.** -/
theorem nt_decomp_form (ξ : Form E2 T.X) :
    ntUpF c (ntSumCut T (19 / 25) (39 / 50)) (ntDownF c (ntSumCut T (21 / 25) (43 / 50)) ξ) +
      (fun y => ntKap T y • ξ y) = ξ := by
  rw [nt_recomposeF (ntSum4_for C).supp (fun y h => ntSumCut3_eq_one h) ξ]
  funext y
  simp only [Pi.add_apply]
  rw [← add_smul, add_comm, ntKap_add, one_smul]

/-- A form which vanishes where `κ = 0` has the neck representatives `0`, in the atlas at
`c.fold`. -/
lemma nt_formNeckRep_zero {ξ : Form E2 T.X} (hξ : ∀ y, ntKap T y = 0 → ξ y = 0)
    (j : Fin C.A.nn) (k : Fin (Module.finrank ℝ E2)) :
    formNeckRep C.ntAtlas j k ξ = 0 := by
  funext p
  by_cases hp : 0 < p.1 - C.A.s0 j
  · have hκ : ntKap T (T.X.polar (C.A.hol j) p) = 0 := ntKap_neck C j _ (by linarith)
    have e : T.X.formInPolar c.fold ξ (C.A.hol j) (C.A.node j) p = 0 := by
      unfold NodalSurface.formInPolar
      rw [hξ _ hκ]
      exact map_zero _
    change Real.smoothTransition (p.1 - C.A.s0 j) *
      crd k (T.X.formInPolar c.fold ξ (C.A.hol j) (C.A.node j) p) = 0
    rw [e, map_zero, mul_zero]
  · have h0 : Real.smoothTransition (p.1 - C.A.s0 j) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    change Real.smoothTransition (p.1 - C.A.s0 j) * _ = 0
    rw [h0, zero_mul]

end Anti

/-! ## 2. The operator of `ξ ↦ κ ξ` -/

section Part

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **The operator of `ξ ↦ κ ξ` on the forms**: at every level, commuting with the inclusions
of the levels, with values in the fibre at `c.fold`, mapping the representatives of a form `ξ`
anti-linear along `c.fold` to the representatives of `κ ξ`. -/
theorem nt_exists_partF :
    ∃ T' : ∀ n, (fibreBlocks C.A C.δ C.h0 C.hmono) n →L[ℝ] (fibreBlocks C.A C.δ C.h0 C.hmono) n,
      (∀ n v, (fibreBlocks C.A C.δ C.h0 C.hmono).toBase n (T' n v) =
        T' 0 ((fibreBlocks C.A C.δ C.h0 C.hmono).toBase n v)) ∧
      (∀ w, T' 0 w ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono) ∧
      ∀ (ξ : Form E2 T.X) (v : (fibreBlocks C.A C.δ C.h0 C.hmono) 0),
        IsAntiOff jStd T.X c.fold ξ →
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ v →
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (fun y => ntKap T y • ξ y) (T' 0 v) := by
  set B := C.ntAtlas with hB
  set δ := C.δ
  set h0 := C.h0
  set hmono := C.hmono
  have hT : ChartsOnto T.X := T.chartsOnto
  have hu := c.contMDiff_fold
  have hBd : DiscsInCharts B := nt_discsInCharts C
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2)
    (isClosed_tsupport (ntKap T))
    (fun j : Fin B.nd => discSet (B.center j) (B.ε j)) (fun j => isOpen_discSet _ _)
    (fun x hx => mem_iUnion.2 (ntKap_tsupport C hx))
  set ρf : Fin B.nd → T.X.S → ℝ := fun j x => ntKap T x * ρ j x with hρfdef
  have hsm : ∀ j, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (ρf j) := fun j =>
    ntKap_contMDiff.mul (ρ j).contMDiff
  have hρf : ∀ j, tsupport (ρf j) ⊆ discSet (B.center j) (B.ε j) := fun j =>
    (tsupport_mul_subset_right).trans (hρ j)
  have hsum : ∀ x, ∑ j, ρf j x = ntKap T x := fun x => by
    simp only [hρfdef]
    rw [← Finset.mul_sum]
    by_cases hx : x ∈ tsupport (ntKap T)
    · have h := ρ.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at h
      rw [h, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hρ0 : ∀ j y, ntKap T y = 0 → ρf j y = 0 := fun j y hy => by
    simp only [hρfdef, hy, zero_mul]
  choose D hDK hDψ using fun (i j : Fin B.nd) =>
    exists_chartChange hT (ρ := ρf j) (z := B.center i) (B.ε_pos i).ne' (B.ε_pos j).ne' (hρf j)
  have hcG : ∀ o t, ContDiff ℝ ∞ (aForm B B ρf o t) := fun o t =>
    contDiff_aForm hT hu hBd (fun j => ⟨ρf j, hsm j⟩) hρf o t
  have hsG : ∀ o t, tsupport (aForm B B ρf o t) ⊆ (D o.1 t.1).K := fun o t =>
    (tsupport_aForm hT ρf o t).trans (hDK o.1 t.1).symm.subset
  have hcP : ∀ o t, ContDiff ℝ ∞ (aPU jStd B o t) := fun o t => contDiff_aPU jStd hT hu hBd o t
  have hsP : ∀ o t, tsupport (aPU jStd B o t) ⊆ ((fun _ _ => idCC) o t : ChartChange).K :=
    fun o t => tsupport_aPU jStd o t
  set G : ∀ n, (fibreBlocks B δ h0 hmono) n →L[ℝ] (fibreBlocks B δ h0 hmono) n :=
    fun n => fTOp δ h0 hmono D (aForm B B ρf) hcG hsG n with hG
  set P : ∀ n, (fibreBlocks B δ h0 hmono) n →L[ℝ] (fibreBlocks B δ h0 hmono) n :=
    fun n => fOp δ h0 hmono (fun _ _ => idCC) (aPU jStd B) hcP hsP (srcP B) n with hP
  set Φ : ∀ n, (fibreBlocks B δ h0 hmono) n →L[ℝ] (fibreBlocks B δ h0 hmono) n :=
    fun n => (1 / 2 : ℝ) • (G n + (P n).comp (G n)) with hΦ
  have hΦb : ∀ n v, (fibreBlocks B δ h0 hmono).toBase n (Φ n v) =
      Φ 0 ((fibreBlocks B δ h0 hmono).toBase n v) := by
    intro n v
    have e1 : (fibreBlocks B δ h0 hmono).toBase n (G n v) =
        G 0 ((fibreBlocks B δ h0 hmono).toBase n v) := p1ncg_toBase_fTOp D _ hcG hsG n v
    have e2 : (fibreBlocks B δ h0 hmono).toBase n (P n (G n v)) =
        P 0 ((fibreBlocks B δ h0 hmono).toBase n (G n v)) :=
      p1ncg_toBase_fOp _ _ hcP hsP _ n _
    change (fibreBlocks B δ h0 hmono).toBase n ((1 / 2 : ℝ) • (G n v + P n (G n v))) =
      (1 / 2 : ℝ) • (G 0 ((fibreBlocks B δ h0 hmono).toBase n v) +
        P 0 (G 0 ((fibreBlocks B δ h0 hmono).toBase n v)))
    rw [map_smul, map_add, e2, e1]
  -- `G` on a tuple agreeing piecewise with the representatives of forms `ξ_j`
  have hGae : ∀ (v : (fibreBlocks B δ h0 hmono) 0) (ξs : Fin B.nd → Form E2 T.X),
      (∀ o t, (fun x => aForm B B ρf o t x * H.val (v.1 t) ((D o.1 t.1).ψ x)) =ᵐ[cyl]
        fun x => aForm B B ρf o t x *
          formDiscRep B t.1 t.2.1 t.2.2 (ξs t.1) ((D o.1 t.1).ψ x)) →
      ∀ o : Ix B, (H.val ((G 0 v).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun x => ∑ j, ρf j (T.X.discPt (B.center o.1) (B.ε o.1) x) *
          formDiscRep B o.1 o.2.1 o.2.2 (ξs j) x := by
    intro v ξs hv o
    filter_upwards [coeFn_fTOp D _ hcG hsG v o, ae_all_iff.2 (hv o)] with x h1 h2
    rw [h1, Finset.sum_congr rfl fun t _ => h2 t, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ =>
      fpiece_eq (ρ := ρf) hT (hρf j) (hDK o.1 j) (hDψ o.1 j) o.2.1 o.2.2 (ξs j) x
  have hneck0 : ∀ (v : (fibreBlocks B δ h0 hmono) 0) (jk : Fin B.nn × Fin (Module.finrank ℝ E2)),
      (H.val ((G 0 v).2 jk) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0 := fun v jk =>
    val_zero_ae (k := 2) (hd := Neck.δ_nonneg δ h0 hmono 0)
  have hneckP : ∀ (v : (fibreBlocks B δ h0 hmono) 0)
      (jk : Fin B.nn × Fin (Module.finrank ℝ E2)),
      (H.val ((P 0 v).2 jk) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0 := fun v jk =>
    val_zero_ae (k := 2) (hd := Neck.δ_nonneg δ h0 hmono 0)
  -- `G` on the representatives of a form
  have hGrep : ∀ (ξ : Form E2 T.X) (v : (fibreBlocks B δ h0 hmono) 0),
      IsFormRep (A := B) ξ v → IsFormRep (A := B) (fun y => ntKap T y • ξ y) (G 0 v) := by
    intro ξ v hv
    refine ⟨fun i d k => ?_, fun j k => ?_⟩
    · refine (hGae v (fun _ => ξ)
        (fun o t => ChartChange.comp_congr (hsG o t) (hv.1 t.1 t.2.1 t.2.2)) (i, d, k)).trans
        (Eventually.of_forall fun x => ?_)
      change ∑ j, ρf j _ * _ = _
      rw [← Finset.sum_mul, hsum]
      exact (p1ncg_formDiscRep_smul (fun y => ntKap T y) ξ i d k x).symm
    · refine (hneck0 v (j, k)).trans (EventuallyEq.of_eq ?_)
      exact (nt_formNeckRep_zero C (ξ := fun y => ntKap T y • ξ y)
        (fun y hy => by simp [hy]) j k).symm
  -- `P` on the representatives of a form which vanishes where `κ = 0`
  have hPrep : ∀ (ξ : Form E2 T.X) (v : (fibreBlocks B δ h0 hmono) 0),
      (∀ y, ntKap T y = 0 → ξ y = 0) → IsFormRep (A := B) ξ v →
      IsFormRep (A := B) (twistU jStd c.fold ξ) (P 0 v) := by
    intro ξ v hξ hv
    refine ⟨fun i d k => ?_, fun j k => ?_⟩
    · filter_upwards [coeFn_fOp _ _ hcP hsP _ v (i, d, k),
        ae_all_iff.2 fun t : Fin 2 × Fin (Module.finrank ℝ E2) => hv.1 i t.1 t.2] with x h1 h2
      refine h1.trans (Eq.trans ?_ (formDiscRep_twistU jStd hT ξ i d k x).symm)
      exact Finset.sum_congr rfl fun t _ => congrArg (aPU jStd B (i, d, k) t x * ·) (h2 t)
    · refine (hneckP v (j, k)).trans (EventuallyEq.of_eq ?_)
      exact (nt_formNeckRep_zero C (ξ := twistU jStd c.fold ξ)
        (fun y hy => by simp [twistU, hξ y hy]) j k).symm
  have hrep : ∀ (ξ : Form E2 T.X) (v : (fibreBlocks B δ h0 hmono) 0),
      (∀ y, ntKap T y = 0 → ξ y = 0) → IsFormRep (A := B) ξ (G 0 v) →
      IsFormRep (A := B) (projU jStd c.fold ξ) (Φ 0 v) := fun ξ v hξ hv =>
    (hv.add (hPrep ξ _ hξ hv)).smul (1 / 2 : ℝ)
  refine ⟨Φ, hΦb, fun w => ?_, fun ξ v ha hv => ?_⟩
  · -- every tuple of blocks is mapped into the fibre
    have htest : ∀ w : (fibreBlocks B δ h0 hmono) 0,
        (∀ o, ∃ φ, ∃ hφ : IsTest φ, w.1 o = toH (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ) →
          Φ 0 w ∈ formsSub jStd B δ h0 hmono := by
      intro w hw
      choose φ hφ hwφ using hw
      have hz : ∀ y, ntKap T y = 0 →
          (fun y => ∑ j, ρf j y • testFormU B φ j y) y = 0 := fun y hy => by
        simp only [hρ0 _ y hy, zero_smul, Finset.sum_const_zero]
      have hG' : IsFormRep (A := B) (fun y => ∑ j, ρf j y • testFormU B φ j y) (G 0 w) := by
        refine ⟨fun i d k => ?_, fun j k => ?_⟩
        · refine (hGae w (fun j => testFormU B φ j) (fun o t => ?_) (i, d, k)).trans
            (Eventually.of_forall fun x => (formDiscRep_sumU ρf _ i d k x).symm)
          refine (ChartChange.comp_congr (hsG o t) (f' := φ t) (by
            rw [hwφ t]; exact MemLp.coeFn_toLp ((hφ _).memLp 2))).trans
            (Eventually.of_forall fun x => ?_)
          change aForm B B ρf o t x * φ t ((D o.1 t.1).ψ x) =
            aForm B B ρf o t x *
              formDiscRep B t.1 t.2.1 t.2.2 (testFormU B φ t.1) ((D o.1 t.1).ψ x)
          by_cases hx : aForm B B ρf o t x = 0
          · rw [hx, zero_mul, zero_mul]
          have hxK : x ∈ pieceK (ρf t.1) (B.center o.1) (B.ε o.1) :=
            tsupport_aForm hT _ o t (subset_tsupport _ hx)
          have hxD := pieceK_sub (hρf t.1) hxK
          rw [hDψ o.1 t.1 x ((hDK o.1 t.1).symm ▸ hxK),
            formDiscRep_testFormU hT φ t.1 t.2.1 t.2.2 (discCut_pos (pieceDom_sub hxD).2).ne']
        · refine (hneck0 w (j, k)).trans (EventuallyEq.of_eq ?_)
          exact (nt_formNeckRep_zero C hz j k).symm
      exact ⟨projU jStd c.fold _, fun y _ => projU_mem jStd _ y, hrep _ w hz hG'⟩
    let Tset : Set ((fibreBlocks B δ h0 hmono) 0) :=
      (univ.pi fun _ => {g : (Neck.scCylOff 2 δ h0 hmono) 0 |
        ∃ φ, ∃ hφ : IsTest φ, g = toH (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ}) ×ˢ univ
    have hd : Dense Tset :=
      (dense_pi univ fun _ _ => dense_test (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)).prod dense_univ
    have h1 : Φ 0 w ∈ closure (Φ 0 '' Tset) :=
      image_closure_subset_closure_image (Φ 0).continuous ⟨w, hd w, rfl⟩
    refine closure_minimal (image_subset_iff.2 fun w hw => ?_)
      (isClosed_fibreSpace jStd B δ h0 hmono) h1
    exact formsSub_le jStd B δ h0 hmono (htest w fun o => hw.1 o (mem_univ _))
  · -- the representatives of `κ ξ`
    have h := hrep _ v (fun y hy => by simp [hy]) (hGrep ξ v hv)
    have hp : projU jStd c.fold (fun y => ntKap T y • ξ y) = fun y => ntKap T y • ξ y := by
      funext y
      by_cases hy : y ∈ T.X.nodalPts
      · have hκy := ntKap_nodal hy
        ext1 v
        simp [projU, twistU, hκy]
      · exact projU_of_mem jStd (Submodule.smul_mem _ _ (ha y fun p hp hyp => hy ⟨p, hp, hyp⟩))
    rw [hp] at h
    exact h

end Part

/-! ## 3. The density -/

section Dense

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **The smooth forms are dense in every level of the fibre at `c.fold`** (Memoir p. 51;
Definition 1.1.6 of the book), for the data of a nodal chart on a tree of spheres. -/
theorem nt_formsDense : FormsDense jStd C.ntAtlas C.δ C.h0 C.hmono := by
  obtain ⟨-, -, hD0, -⟩ :=
    T.ntLevelsStd jStd C.G C.δ C.h0 C.hmono C.hA C.hG C.hδ0 C.hδ
  obtain ⟨T', hTb, hTm, hTr⟩ := nt_exists_partF C
  set h3 := ntSum3_for C
  set h4 := ntSum4_for C
  have hF0 : fibreSpace jStd C.A C.δ C.h0 C.hmono = formsSub jStd C.A C.δ C.h0 C.hmono :=
    fibreSpace_eq_formsSub jStd C.A C.δ C.h0 C.hmono
  have hFu : fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono =
      formsSub jStd C.ntAtlas C.δ C.h0 C.hmono :=
    fibreSpace_eq_formsSub jStd C.ntAtlas C.δ C.h0 C.hmono
  -- `Θ⁺` maps the fibre at the constant map to the fibre at `c.fold`
  have hUp : ∀ w ∈ fibreSpace jStd C.A C.δ C.h0 C.hmono,
      ntThUpF C h3 0 w ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono := by
    intro w hw
    rw [hF0] at hw
    obtain ⟨ζ, ha, hr⟩ := hw
    rw [hFu]
    exact ⟨ntUpF c _ ζ, ntUpF_anti h3.supp ha, ntUpF_isFormRep C h3 hr⟩
  -- `Θ⁻` maps the fibre at `c.fold` to the fibre at the constant map
  have hDn : ∀ v ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono,
      ntThDownF C h4 0 v ∈ fibreSpace jStd C.A C.δ C.h0 C.hmono := by
    intro v hv
    rw [hFu] at hv
    obtain ⟨ξ, ha, hr⟩ := hv
    rw [hF0]
    exact ⟨ntDownF c _ ξ, ntDownF_anti h4.supp ha, ntDownF_isFormRep C h4 hr⟩
  -- the decomposition on representatives
  have hsum : ∀ v ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono,
      T' 0 v + ntThUpF C h3 0 (ntThDownF C h4 0 v) = v := by
    intro v hv
    rw [hFu] at hv
    obtain ⟨ξ, ha, hr⟩ := hv
    have h1 := IsFormRep.add (ntUpF_isFormRep C h3 (ntDownF_isFormRep C h4 hr)) (hTr ξ v ha hr)
    rw [nt_decomp_form C ξ] at h1
    rw [add_comm]
    exact IsFormRep.unique (A := C.ntAtlas) h1 hr
  have key : ∀ (k : ℕ) (x : (fibreBlocks C.A C.δ C.h0 C.hmono) k),
      (fibreBlocks C.A C.δ C.h0 C.hmono).toBase k x ∈
        fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono →
      x ∈ closure ((((fibreBlocks C.A C.δ C.h0 C.hmono).levelSub
          (fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono) k : Set _) ∩
        (fibreBlocks C.A C.δ C.h0 C.hmono).smoothLvl k)) := by
    intro k x hx'
    have hw : ntThDownF C h4 k x ∈
        (fibreBlocks C.A C.δ C.h0 C.hmono).levelSub (fibreSpace jStd C.A C.δ C.h0 C.hmono) k := by
      rw [ScBanach.mem_levelSub, toBase_ntThDownF]
      exact hDn _ hx'
    have hwc := hD0.2 k hw
    have hxc : x ∈ closure ((fibreBlocks C.A C.δ C.h0 C.hmono).smoothLvl k) :=
      (fibreBlocks C.A C.δ C.h0 C.hmono).dense_smooth k x
    let Φ : (fibreBlocks C.A C.δ C.h0 C.hmono) k × (fibreBlocks C.A C.δ C.h0 C.hmono) k →
        (fibreBlocks C.A C.δ C.h0 C.hmono) k :=
      fun p => T' k p.1 + ntThUpF C h3 k p.2
    have hΦc : Continuous Φ := ((T' k).continuous.comp continuous_fst).add
      ((ntThUpF C h3 k).continuous.comp continuous_snd)
    have hΦx : Φ (x, ntThDownF C h4 k x) = x :=
      (fibreBlocks C.A C.δ C.h0 C.hmono).toBase_injective k (by
        change (fibreBlocks C.A C.δ C.h0 C.hmono).toBase k
          (T' k x + ntThUpF C h3 k (ntThDownF C h4 k x)) = _
        rw [map_add, hTb, toBase_ntThUpF, toBase_ntThDownF]
        exact hsum _ hx')
    have hmem : (x, ntThDownF C h4 k x) ∈
        closure ((fibreBlocks C.A C.δ C.h0 C.hmono).smoothLvl k ×ˢ
          (((fibreBlocks C.A C.δ C.h0 C.hmono).levelSub
              (fibreSpace jStd C.A C.δ C.h0 C.hmono) k : Set _) ∩
            (fibreBlocks C.A C.δ C.h0 C.hmono).smoothLvl k)) := by
      rw [closure_prod_eq]
      exact ⟨hxc, hwc⟩
    have hmaps : MapsTo Φ ((fibreBlocks C.A C.δ C.h0 C.hmono).smoothLvl k ×ˢ
        (((fibreBlocks C.A C.δ C.h0 C.hmono).levelSub
            (fibreSpace jStd C.A C.δ C.h0 C.hmono) k : Set _) ∩
          (fibreBlocks C.A C.δ C.h0 C.hmono).smoothLvl k))
        (((fibreBlocks C.A C.δ C.h0 C.hmono).levelSub
            (fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono) k : Set _) ∩
          (fibreBlocks C.A C.δ C.h0 C.hmono).smoothLvl k) := by
      rintro ⟨y, w'⟩ ⟨hy, hw1, hw2⟩
      refine ⟨?_, (fibreBlocks C.A C.δ C.h0 C.hmono).mem_smoothLvl_iff.2 fun j => ?_⟩
      · change (fibreBlocks C.A C.δ C.h0 C.hmono).toBase k (T' k y + ntThUpF C h3 k w') ∈
          fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono
        rw [map_add, hTb, toBase_ntThUpF]
        exact Submodule.add_mem _ (hTm _) (hUp _ hw1)
      · obtain ⟨y', hy'⟩ := (fibreBlocks C.A C.δ C.h0 C.hmono).mem_smoothLvl_iff.1 hy j
        obtain ⟨w'', hw''⟩ := (fibreBlocks C.A C.δ C.h0 C.hmono).mem_smoothLvl_iff.1 hw2 j
        refine ⟨T' j y' + ntThUpF C h3 j w'', ?_⟩
        change _ = (fibreBlocks C.A C.δ C.h0 C.hmono).toBase k (T' k y + ntThUpF C h3 k w')
        rw [map_add, map_add, hTb, hTb, toBase_ntThUpF, toBase_ntThUpF, hy', hw'']
    have h := map_mem_closure hΦc hmem hmaps
    rw [hΦx] at h
    exact h
  exact (formsDense_iff C.ntAtlas C.δ C.h0 C.hmono jStd).2 fun k x hx => key k x hx

/-- **The fibre at `c.fold` as an sc-Banach space**: the `(0,1)`-forms along `c.fold` of class
`(2 + m, δ_m)` on level `m`. -/
abbrev ntFib : ScBanach := fibreSc jStd C.ntAtlas C.δ C.h0 C.hmono (nt_formsDense C)

/-- Level `k` of the fibre at `c.fold`: the tuples of level-`k` blocks which represent a form
anti-linear off the nodes. -/
theorem ntFib_mem_iff (k : ℕ) (v : (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) k) :
    v ∈ (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono).levelSub
        (fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono) k ↔
      ∃ ξ : Form E2 T.X, IsAntiOff jStd T.X c.fold ξ ∧
        IsFormRep ξ ((fibreBlocks C.ntAtlas C.δ C.h0 C.hmono).toBase k v) :=
  mem_fibreScale_iff_rep jStd C.ntAtlas C.δ C.h0 C.hmono k v

end Dense

/-! ## 4. Witnesses -/

/-- **Witness on `sphTree2`** at the centre `ntCentre2` (`= p1NFold`) with the stabilization
point `inl e₁`: chart data with the weights `nodeWeights` for which the sections and the forms
along the centre are dense and `E_c` is an sc-subspace of the block space. -/
theorem nt_exists_dense_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, C.δ = nodeWeights ∧
      (∃ e : C.s = 1, C.σ = ntSig2 ∘ Fin.cast e) ∧
      SectionsDense C.ntAtlas C.δ C.h0 C.hmono ∧ FormsDense jStd C.ntAtlas C.δ C.h0 C.hmono ∧
      (blocks C.A C.δ C.h0 C.hmono).IsScSubspace (ntEu C) := by
  obtain ⟨C, -, -, -, hδ, hσ⟩ := nt_exists_chart_sphTree2
  exact ⟨C, hδ, hσ, nt_dense C, nt_formsDense C, nt_isScSubspace_Eu C⟩

/-- **Witness on `chain3`** at the centre `ntCentre3` (the identity on the first sphere) with the
stabilization points `e₀, e₁` of the first sphere. -/
theorem nt_exists_dense_chain3 :
    ∃ C : NTChart chain3 ntCentre3, C.δ = nodeWeights ∧
      (∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) ∧
      SectionsDense C.ntAtlas C.δ C.h0 C.hmono ∧ FormsDense jStd C.ntAtlas C.δ C.h0 C.hmono ∧
      (blocks C.A C.δ C.h0 C.hmono).IsScSubspace (ntEu C) := by
  obtain ⟨C, -, -, -, hδ, hσ⟩ := nt_exists_chart_chain3
  exact ⟨C, hδ, hσ, nt_dense C, nt_formsDense C, nt_isScSubspace_Eu C⟩

end GWMemoir
