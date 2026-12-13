import GWMemoir.NTPart

/-!
# The partition of the identity on the forms of a tree chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.23 (p. 118), for genus `0`, `Q = ℙ¹ = S²`, at a normalized centre `c : NTCentre T`
on a tree of round spheres, with the data `C : NTChart T c` (`GWMemoir.NTSec`).

On the forms the two kinds of pieces carry the squared multipliers, as in the section of step 7
(`GWMemoir.P1NCSDisc`, `GWMemoir.P1NCBBlk`): on each component `v` the form is multiplied by
`1 − Σ_{ends at v} χ₄²` (`GWMemoir.ntRFB`), at each node `j` by `χ₄ⱼ² = (χ₄ⱼ Γ)(χ₄ⱼ Γ⁻¹)`.

## Main results

* `ntPFB`: the disc blocks of `A` centred on `v` as disc blocks of the atlas of the component `v`
  (no multiplier, `0` on the discs at the nodal points); **`ntRFP_rep`**: `R_{F,v} ∘ ntPFB`
  maps the representatives of `ξ` to those of `(1 − Σ χ₄²) ξ` on `v`, `0` off `v`.
* `ntU4B C j = χ₄ⱼ Γ` on the fibre blocks; **`nt_recomposeF_sq`**: `χ Γ (χ Γ⁻¹ ξ) = χ² ξ`;
  **`ntU4Q₂_rep`**.
* **`nt_form_partition`**: `Σ_v (1 − Σ χ₄²) ξ|_v + (Σⱼ χ₄ⱼ²) ξ = ξ`.
* **`nt_partitionF_rep`**: `Σ_v R_{F,v} P_v w + Σⱼ U⁴ⱼ Q₂ⱼ w = w` for a representative `w` of a
  form; **`nt_partitionF`** on the fibre `fibreSpace jStd C.ntAtlas` (by continuity from the
  representatives), **`nt_partitionF_lvl`** on every level, **`nt_partitionF_sc`** on every
  sc-subspace of the fibre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The forms of a component -/

section Comp

variable {m : ℕ} {T : SphTree m} (c : NTCentre T)

/-- A form of the tree read on the component `v`, in the charts of `S²`. -/
lemma ntFormAt_comp (v : Fin (T.k + 1)) (ξ : Form E2 T.X) (z w : S2) :
    formAt (X := sphere3) (c.u v) z ((fun z => ξ (NTSph.comp T.k v z)) : Form E2 sphere3) w =
      formAt c.fold (NTSph.comp T.k v z) ξ (NTSph.comp T.k v w) := by
  change (tangentCoordChange 𝓘(ℝ, E2) (c.u v w) (c.u v z) (c.u v w)).comp
      ((ξ (NTSph.comp T.k v w)).comp (tangentCoordChange 𝓘(ℝ, E2) z w w)) =
    (tangentCoordChange 𝓘(ℝ, E2) (c.fold (NTSph.comp T.k v w))
      (c.fold (NTSph.comp T.k v z)) (c.fold (NTSph.comp T.k v w))).comp
      ((ξ (NTSph.comp T.k v w)).comp (tangentCoordChange 𝓘(ℝ, E2) (NTSph.comp T.k v z)
        (NTSph.comp T.k v w) (NTSph.comp T.k v w)))
  rw [ntTcc_comp, c.fold_comp_apply, c.fold_comp_apply]

variable {c} {A : SectionAtlas (E := E2) T.X c.fold}
  (hA : ∀ j, A.hol j = T.nodeChart (A.node j)) (hs0 : ∀ j, 1 ≤ A.s0 j) (hcap : NTNodeDiscs c)
  (v : Fin (T.k + 1)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "CA" => ntCompAtlas hA hs0 hcap v

/-- **The forms of `A` read on the component `v`**: the disc blocks of `A` centred on `v` as disc
blocks of the atlas of `v`, `0` on the discs at the nodal points. -/
def ntPFB : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks CA δ h0 hmono) :=
  (p1ncbPull (Neck.scCylOff 2 δ h0 hmono) (ntIxQ A v)).prodMap (ScOperator.zero _ _)

/-- **`R_{F,v} ∘ ntPFB` on the representatives**: a representative of `ξ` along `c.fold` goes to
a representative of `(1 − Σ χ₄²) ξ` on `v`, extended by `0`. -/
theorem ntRFP_rep {ξ : Form E2 T.X} {w : (fibreBlocks A δ h0 hmono) 0}
    (hr : IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) ξ w) :
    IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono)
      (ntExtForm T v (ntCompMulSq T v) (fun z => ξ (NTSph.comp T.k v z)))
      (ntRFB hA hs0 hcap v δ h0 hmono 0 (ntPFB hA hs0 hcap v δ h0 hmono 0 w)) := by
  set ζ : Form E2 sphere3 := fun z => ξ (NTSph.comp T.k v z) with hζ
  set w' : (fibreBlocks A δ h0 hmono) 0 :=
    (p1ncbPull (Neck.scCylOff 2 δ h0 hmono) (ntIxF A v) 0
      (ntPFB hA hs0 hcap v δ h0 hmono 0 w).1, 0) with hw'
  have eR : ntRFB hA hs0 hcap v δ h0 hmono 0 (ntPFB hA hs0 hcap v δ h0 hmono 0 w) =
      ntMFSq v δ h0 hmono 0 w' := rfl
  rw [eR]
  refine ⟨fun i d k => ?_, fun j k => ?_⟩
  · by_cases hi : (NTSph.proj T.k (A.center i)).1 = v
    · obtain ⟨i', rfl⟩ : ∃ i' : {i : Fin A.nd // (NTSph.proj T.k (A.center i)).1 = v},
          i'.1 = i := ⟨⟨i, hi⟩, rfl⟩
      have hQ : ntIxQ A v (ntCompEquiv A v (Sum.inl i'), d, k) = some (i'.1, d, k) := by
        simp [ntIxQ]
      have e : w'.1 (i'.1, d, k) = fDiscBlock (A := A) w i'.1 d k :=
        (p1ncbPull_some _ (f := ntIxF A v) (k := (i'.1, d, k))
          (i := (ntCompEquiv A v (Sum.inl i'), d, k)) (dif_pos i'.2) 0 _).trans
          (p1ncbPull_some _ (f := ntIxQ A v) (k := (ntCompEquiv A v (Sum.inl i'), d, k))
            (i := (i'.1, d, k)) hQ 0 w.1)
      filter_upwards [coeFn_p1ncbMulF δ h0 hmono
        (fun i => contDiff_p1ncbC (A := A) T.chartsOnto (ntCompMulSq_smooth v) i)
        (fun i => tsupport_p1ncbC (A := A) _ i) w' i'.1 d k, hr.1 i'.1 d k] with p hp1 hp2
      refine hp1.trans ?_
      rw [e, hp2]
      have e1 : p1ncbC A (ntCompMulSq T v) i'.1 p = chiP p * ntCompMulSq T v (NTSph.comp T.k v
          (sphere3.discPt (ntCompCen (Sum.inl i')) (ntCompSc (Sum.inl i')) p)) := by
        unfold p1ncbC
        rw [ntDiscPt_inl i']
      have e2 : formDiscRep A i'.1 d k ξ p =
          discCut p * crd k (formAt c.fold (NTSph.comp T.k v (ntCompCen (Sum.inl i'))) ξ
            (NTSph.comp T.k v (sphere3.discPt (ntCompCen (Sum.inl i')) (ntCompSc (Sum.inl i')) p))
            (EuclideanSpace.single d 1)) := by
        unfold formDiscRep
        rw [ntDiscPt_inl i', ← ntCompCen_inl i']
      have e3 : formDiscRep A i'.1 d k (ntExtForm T v (ntCompMulSq T v) ζ) p =
          discCut p * crd k (formAt c.fold (NTSph.comp T.k v (ntCompCen (Sum.inl i')))
            (ntExtForm T v (ntCompMulSq T v) ζ) (NTSph.comp T.k v
              (sphere3.discPt (ntCompCen (Sum.inl i')) (ntCompSc (Sum.inl i')) p))
            (EuclideanSpace.single d 1)) := by
        unfold formDiscRep
        rw [ntDiscPt_inl i', ← ntCompCen_inl i']
      rw [e1, e2, e3]
      convert ntExt_core c v ζ (ntCompCen (Sum.inl i'))
        (sphere3.discPt (ntCompCen (Sum.inl i')) (ntCompSc (Sum.inl i')) p) d k p using 5
      exact (ntFormAt_comp c v ξ _ _).symm
    · have e : w'.1 (i, d, k) = 0 :=
        p1ncbPull_none _ (f := ntIxF A v) (k := (i, d, k)) (dif_neg hi) 0 _
      filter_upwards [coeFn_p1ncbMulF δ h0 hmono
        (fun i => contDiff_p1ncbC (A := A) T.chartsOnto (ntCompMulSq_smooth v) i)
        (fun i => tsupport_p1ncbC (A := A) _ i) w' i d k,
        val_zero_ae (k := 2) (hd := Neck.δ_nonneg δ h0 hmono 0)] with p hp1 hp2
      refine hp1.trans ?_
      rw [e]
      erw [hp2]
      rw [Pi.zero_apply, mul_zero]
      have h1 := ntDiscPt_comp T (NTSph.proj T.k (A.center i)).1 (NTSph.proj T.k (A.center i)).2
        (A.ε i) p
      rw [NTSph.comp_proj] at h1
      change (0 : ℝ) = discCut p * crd k (formAt c.fold (A.center i)
        (ntExtForm T v (ntCompMulSq T v) ζ) (T.X.discPt (A.center i) (A.ε i) p)
        (EuclideanSpace.single d 1))
      rw [h1, ntExtForm_formAt_ne c hi _ ζ (A.center i)
        (sphere3.discPt (NTSph.proj T.k (A.center i)).2 (A.ε i) p)]
      simp
  · have e : fNeckBlock (A := A) (ntMFSq v δ h0 hmono 0 w') j k = 0 :=
      congrFun (p1ncbMulF_snd δ h0 hmono _ _ w') (j, k)
    rw [e]
    have hz : formNeckRep A j k (ntExtForm T v (ntCompMulSq T v) ζ) = 0 := by
      obtain ⟨q, hq, hj⟩ := A.node_nodal j
      obtain ⟨vb, hvb⟩ := T.exists_endPt_of_nodal ⟨q, hq, hj⟩
      have hend : ntIsEnd T vb.1 vb.2 := ntIsEnd_iff.2 (hvb ▸ ⟨q, hq, hj⟩)
      funext p
      by_cases hp : 0 < p.1 - A.s0 j
      · obtain ⟨z, hz, hh⟩ := ntNeck_ht hA hs0 j hvb p (by linarith)
        have e : T.X.formInPolar c.fold (ntExtForm T v (ntCompMulSq T v) ζ) (A.hol j)
            (A.node j) p = 0 := by
          unfold NodalSurface.formInPolar
          rw [hz, ntExtForm_of_ht v ζ hend (le_trans (by norm_num) hh)]
          exact map_zero _
        change Real.smoothTransition (p.1 - A.s0 j) *
          crd k (T.X.formInPolar c.fold (ntExtForm T v (ntCompMulSq T v) ζ) (A.hol j)
            (A.node j) p) = 0
        rw [e, map_zero, mul_zero]
      · have h0' : Real.smoothTransition (p.1 - A.s0 j) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith)
        change Real.smoothTransition (p.1 - A.s0 j) * _ = 0
        rw [h0', zero_mul]
    rw [hz]
    exact val_zero_ae

end Comp

/-! ## 2. The pointwise partition on forms -/

section Point

variable {m : ℕ} {T : SphTree m}

/-- **`Σ_v (1 − Σ χ₄²) ξ|_v + (Σⱼ χ₄ⱼ²) ξ = ξ`.** -/
theorem nt_form_partition (ξ : Form E2 T.X) :
    (∑ v, ntExtForm T v (ntCompMulSq T v) (fun z => ξ (NTSph.comp T.k v z))) +
      (fun y => (∑ j, ntNChi4 T j y ^ 2) • ξ y) = ξ := by
  funext y
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
  simp only [Pi.add_apply, Finset.sum_apply]
  rw [Fintype.sum_eq_single v (fun v' hv' => ntExtForm_comp_ne (Ne.symm hv') _ _ z),
    ntExtForm_comp, ntCompMulSq_comp, ntNChi4_sq_sum_comp, ← add_smul, sub_add_cancel, one_smul]

variable {c : NTCentre T} {χ : T.X.S → ℝ}

/-- **`χ Γ (χ Γ⁻¹ ξ) = χ² ξ`** on forms. -/
theorem nt_recomposeF_sq
    (hsupp : ∀ x ∈ tsupport χ, c.fold x ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source)
    (ξ : Form E2 T.X) : ntUpF c χ (ntDownF c χ ξ) = fun y => χ y ^ 2 • ξ y := by
  funext y
  change χ y • (ntGam c y).comp (χ y • (tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (pt 2 : S2)
    (c.fold y)).comp (ξ y)) = χ y ^ 2 • ξ y
  by_cases h : χ y = 0
  · simp [h]
  have h2 := hsupp y (subset_tsupport _ h)
  refine ContinuousLinearMap.ext fun e => ?_
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, map_smul]
  rw [ntGam, tangentCoordChange_comp ⟨⟨mem_extChartAt_source (c.fold y), h2⟩,
    mem_extChartAt_source _⟩, tangentCoordChange_self (mem_extChartAt_source _), smul_smul, sq]

end Point

/-! ## 3. Sums of representatives of forms -/

section Sum

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- A finite sum of representatives of forms represents the sum. -/
lemma ntIsFormRep_finsetSum {ι : Type*} (s : Finset ι) {f : ι → Form E X}
    {g : ι → (fibreBlocks A δ h0 hmono) 0}
    (h : ∀ i ∈ s, IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (f i) (g i)) :
    IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isFormRep_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun i' hi' => h i' (Finset.mem_insert_of_mem hi'))

end Sum

/-! ## 4. The partition of the identity on the forms -/

section Part

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hcap : NTNodeDiscs c)

/-- **`U⁴ⱼ = χ₄ⱼ Γ`** on the fibre blocks at the node `j`. -/
def ntU4B (j : Fin T.k) :
    ScOperator (fibreBlocks C.A C.δ C.h0 C.hmono) (fibreBlocks C.A C.δ C.h0 C.hmono) :=
  ntUpFB C (ntNChi4_for C j)

/-- **`U⁴ⱼ Q₂ⱼ` maps the representatives of `ξ` to those of `χ₄ⱼ² ξ`.** -/
theorem ntU4Q₂_rep (j : Fin T.k) {ξ : Form E2 T.X} {w : (fibreBlocks C.A C.δ C.h0 C.hmono) 0}
    (hr : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ w) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (fun y => ntNChi4 T j y ^ 2 • ξ y) (ntU4B C j 0 (ntQ₂B C j 0 w)) := by
  have h := ntUpF_isFormRep C (ntNChi4_for C j) (ntDownF_isFormRep C (ntNChi4_for C j) hr)
  rw [nt_recomposeF_sq (ntNChi4_for C j).supp] at h
  rw [ntU4B, ntQ₂B, ntUpFB_zero, ntDnFB_zero]
  exact h

/-- `R_{F,v} P_v` on the fibre blocks of the tree chart, on every level. -/
def ntPartRFP (v : Fin (T.k + 1)) (n : ℕ) :
    (fibreBlocks C.A C.δ C.h0 C.hmono) n →L[ℝ] (fibreBlocks C.A C.δ C.h0 C.hmono) n :=
  (ntRFB (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono n).comp
    (ntPFB (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono n)

/-- `U⁴ⱼ Q₂ⱼ` on the fibre blocks of the tree chart, on every level. -/
def ntPartUQ (j : Fin T.k) (n : ℕ) :
    (fibreBlocks C.A C.δ C.h0 C.hmono) n →L[ℝ] (fibreBlocks C.A C.δ C.h0 C.hmono) n :=
  (ntU4B C j n).comp (ntQ₂B C j n)

/-- **The partition of the identity on the representatives of forms**: when `w` represents `ξ`
in the atlas at `c`, `Σ_v R_{F,v} P_v w + Σⱼ U⁴ⱼ Q₂ⱼ w = w`. -/
theorem nt_partitionF_rep {ξ : Form E2 T.X} {w : (fibreBlocks C.A C.δ C.h0 C.hmono) 0}
    (hr : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ w) :
    (∑ v, ntPartRFP C hcap v 0 w) + ∑ j, ntPartUQ C j 0 w = w := by
  have h1 : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (∑ v, ntExtForm T v (ntCompMulSq T v) (fun z => ξ (NTSph.comp T.k v z)))
      (∑ v, ntPartRFP C hcap v 0 w) :=
    ntIsFormRep_finsetSum _ fun v _ =>
      ntRFP_rep (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono hr
  have h2 : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (∑ j, fun y => ntNChi4 T j y ^ 2 • ξ y) (∑ j, ntPartUQ C j 0 w) :=
    ntIsFormRep_finsetSum _ fun j _ => ntU4Q₂_rep C j hr
  have e : (∑ j, fun y => ntNChi4 T j y ^ 2 • ξ y) =
      fun y => (∑ j, ntNChi4 T j y ^ 2) • ξ y := by
    funext y
    rw [Finset.sum_apply, Finset.sum_smul]
  rw [e] at h2
  have h3 := h1.add h2
  rw [nt_form_partition] at h3
  have h4 := h3.unique hr
  exact h4

/-- **The partition of the identity on the fibre**: `Σ_v R_{F,v} P_v + Σⱼ U⁴ⱼ Q₂ⱼ = id` on
`fibreSpace jStd C.ntAtlas`. -/
theorem nt_partitionF {w : (fibreBlocks C.A C.δ C.h0 C.hmono) 0}
    (hw : w ∈ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono) :
    (∑ v, ntPartRFP C hcap v 0 w) + ∑ j, ntPartUQ C j 0 w = w := by
  have hcl : IsClosed {y : (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0 |
      (∑ v, ntPartRFP C hcap v 0 y) + ∑ j, ntPartUQ C j 0 y = y} :=
    isClosed_eq ((continuous_finsetSum _ fun v _ => (ntPartRFP C hcap v 0).continuous).add
      (continuous_finsetSum _ fun j _ => (ntPartUQ C j 0).continuous)) continuous_id
  have hsub : ∀ y ∈ formsSub jStd C.ntAtlas C.δ C.h0 C.hmono,
      (∑ v, ntPartRFP C hcap v 0 y) + ∑ j, ntPartUQ C j 0 y = y := by
    rintro y ⟨ξ, -, hy⟩
    exact nt_partitionF_rep C hcap hy
  have hw' : w ∈ closure (formsSub jStd C.ntAtlas C.δ C.h0 C.hmono :
      Set ((fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hw
  exact closure_minimal hsub hcl hw'

lemma ntPartRFP_toBase (v : Fin (T.k + 1)) (n : ℕ) (w : (fibreBlocks C.A C.δ C.h0 C.hmono) n) :
    (fibreBlocks C.A C.δ C.h0 C.hmono).toBase n (ntPartRFP C hcap v n w) =
      ntPartRFP C hcap v 0 ((fibreBlocks C.A C.δ C.h0 C.hmono).toBase n w) := by
  have h1 := ScOperator.toBase_comm (ntRFB (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono) n
    (ntPFB (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono n w)
  have h2 := ScOperator.toBase_comm (ntPFB (ntPart_hA C) (ntPart_hs0 C) hcap v C.δ C.h0 C.hmono) n w
  rw [h2] at h1
  exact h1

lemma ntPartUQ_toBase (j : Fin T.k) (n : ℕ) (w : (fibreBlocks C.A C.δ C.h0 C.hmono) n) :
    (fibreBlocks C.A C.δ C.h0 C.hmono).toBase n (ntPartUQ C j n w) =
      ntPartUQ C j 0 ((fibreBlocks C.A C.δ C.h0 C.hmono).toBase n w) := by
  rw [ntPartUQ, ntPartUQ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ScOperator.toBase_comm, ScOperator.toBase_comm]

/-- **The partition of the identity on the forms, on every level.** -/
theorem nt_partitionF_lvl (n : ℕ) {w : (fibreBlocks C.A C.δ C.h0 C.hmono) n}
    (hw : (fibreBlocks C.A C.δ C.h0 C.hmono).toBase n w ∈
      fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono) :
    (∑ v, ntPartRFP C hcap v n w) + ∑ j, ntPartUQ C j n w = w := by
  apply (fibreBlocks C.A C.δ C.h0 C.hmono).toBase_injective n
  rw [map_add, map_sum, map_sum]
  simp only [ntPartRFP_toBase, ntPartUQ_toBase]
  exact nt_partitionF C hcap hw

/-- **The partition of the identity on the forms as sc-operators**: on an sc-subspace
`F ≤ fibreSpace jStd C.ntAtlas` with inclusion `ι`, `Σ_v R_{F,v} P_v ι + Σⱼ U⁴ⱼ Q₂ⱼ ι = ι` on every
level. -/
theorem nt_partitionF_sc {F : Submodule ℝ ((fibreBlocks C.A C.δ C.h0 C.hmono) 0)}
    (hF : (fibreBlocks C.A C.δ C.h0 C.hmono).IsScSubspace F)
    (hFF : F ≤ fibreSpace jStd C.ntAtlas C.δ C.h0 C.hmono) (n : ℕ)
    (w : ((fibreBlocks C.A C.δ C.h0 C.hmono).ofSubspace hF) n) :
    (∑ v, ntPartRFP C hcap v n (p1ncbIncl hF n w)) + ∑ j, ntPartUQ C j n (p1ncbIncl hF n w) =
      p1ncbIncl hF n w :=
  nt_partitionF_lvl C hcap n (hFF w.2)

end Part

end GWMemoir
