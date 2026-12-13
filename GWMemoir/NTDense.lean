import GWMemoir.NTNodeTr
import GWMemoir.NTTreeCR
import GWMemoir.P1NDens

/-!
# The smooth sections are dense along the centre of a nodal chart on a tree of spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68: the space
`H^{3,δ₀}_c(u*TQ)` and `E_u`) and Definition 1.1.6 of the book, for genus `0` and `Q = ℙ¹ = S²`,
at a normalized centre `c : NTCentre T` on a tree of round spheres with the data
`C : NTChart T c`; the generalization of `GWMemoir.P1NDens` from `twoSpheres` to trees.

## The cut-offs at all nodes

`ntSumCut T a c = ∑ⱼ ntNodeCut T a c j`.  On a cap of height `h ≥ c` at a nodal end it is `1`
(`ntSumCut_of_cap`; every nodal end is an end of exactly one node).  `ntSumCut_for`: for
`3/4 ≤ a < c ≤ 9/10` it is a cut-off adapted to all necks of `A` (`NTCutFor C _ (fun _ => True)`).
`ntSumCut3_eq_one`: `∑ⱼ χ₃ⱼ = 1` where `∑ⱼ χ₄ⱼ ≠ 0`.

`ntKap T = 1 - ∑ⱼ χ₄ⱼ` vanishes near the nodal points and on the necks, and its support lies in
the discs of `A` (`ntKap_tsupport`).

## The decomposition

A section `η` along `c.fold` is `η = κ η + (∑ⱼ χ₃ⱼ) Γ ((∑ⱼ χ₄ⱼ) Γ⁻¹ η)` (`nt_recompose`).

* **`nt_exists_part`**: the operator `T'` of `η ↦ κ η`, a change of atlas `tOp` with the
  functions `κ ρ_i` (`ρ_i` a partition of unity on the support of `κ` subordinate to the discs).
  It commutes with the inclusions of the levels, maps the representatives of `η` to those of
  `κ η`, and maps every tuple of blocks into `H^{3,δ₀}_c(c*TS²)`.
* The second summand is `Θ⁺ Θ⁻` (`ntThUp`, `ntThDown` of `GWMemoir.NTNodeTr`), `Θ⁻` into the
  sections along the constant map and `Θ⁺` back.

## Results

* **`nt_dense`**: `SectionsDense C.ntAtlas C.δ C.h0 C.hmono`, from the density along the
  constant map on every tree (`SphTree.ntLevelsStd`);
* `ntFuSc C`: `H^{3,δ₀}_c(c*TS²)` as an sc-Banach space; `ntSecOf`, `ntStabEv` (the evaluation
  at the stabilization points, `ker ntStabEv = E_c`, `ntStabEv_eq_zero_iff`);
* **`nt_isScSubspace_Eu`**: `E_c` is an sc-subspace of the block space; `ntEuSc C`: `E_c` as an
  sc-Banach space.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The cut-offs at all nodes -/

section Cut

variable {m : ℕ} (T : SphTree m)

/-- **The sum over the nodes of the cut-offs** `ntNodeCut T a c j`. -/
def ntSumCut (a c : ℝ) : T.X.S → ℝ := fun y => ∑ j, ntNodeCut T a c j y

/-- `κ = 1 - ∑ⱼ χ₄ⱼ`. -/
def ntKap : T.X.S → ℝ := fun y => 1 - ntSumCut T (21 / 25) (43 / 50) y

variable {T} {a c : ℝ}

theorem ntSumCut_contMDiff (a c : ℝ) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (ntSumCut T a c) :=
  contMDiff_finsetSum fun j _ => contMDiff_ntNodeCut a c j

theorem ntKap_contMDiff : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (ntKap T) :=
  contMDiff_const.sub (ntSumCut_contMDiff _ _)

lemma nt_endPt_mem_cap (vb : Fin (T.k + 1) × Bool) : T.endPt vb ∈ ntCap T 1 vb :=
  mem_ntCap_comp.2 ⟨rfl, by rw [ntHt_signPt]⟩

/-- **On a cap of height `h ≥ c` at a nodal end, the sum of the cut-offs is `1`.** -/
theorem ntSumCut_of_cap {h : ℝ} (hac : a < c) (hch : c ≤ h) (hpos : 0 < a + h)
    {vb : Fin (T.k + 1) × Bool} (hn : T.endPt vb ∈ T.X.nodalPts) {y : T.X.S}
    (hy : y ∈ ntCap T h vb) : ntSumCut T a c y = 1 := by
  obtain ⟨j0, b, hj0⟩ := T.mem_nodalPts_iff.1 hn
  rw [SphTree.endPt_inj] at hj0
  subst hj0
  have e : ∀ j, ntNodeCut T a c j y = if j0 = j then 1 else 0 := fun j => by
    rw [ntNodeCut_of_cap hac hch hpos j hy]
    exact if_congr (ntIsEnd_ends_iff j j0 b) rfl rfl
  simp only [ntSumCut, e, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- `κ = 0` on a cap of height `h ≥ 43/50` at a nodal end. -/
theorem ntKap_of_cap {h : ℝ} (hh : 43 / 50 ≤ h) {vb : Fin (T.k + 1) × Bool}
    (hn : T.endPt vb ∈ T.X.nodalPts) {y : T.X.S} (hy : y ∈ ntCap T h vb) : ntKap T y = 0 := by
  rw [ntKap, ntSumCut_of_cap (by norm_num) hh (by linarith) hn hy, sub_self]

/-- `κ = 0` at the nodal points. -/
theorem ntKap_nodal {x : T.X.S} (hx : x ∈ T.X.nodalPts) : ntKap T x = 0 := by
  obtain ⟨j, b, rfl⟩ := T.mem_nodalPts_iff.1 hx
  exact ntKap_of_cap (by norm_num) hx (nt_endPt_mem_cap _)

/-- `κ` vanishes near the points of height `> 43/50` from a nodal point. -/
theorem ntKap_eventually_zero {vb : Fin (T.k + 1) × Bool} (hn : T.endPt vb ∈ T.X.nodalPts)
    {z : S2} (hz : 43 / 50 < ntHt vb.2 z) : ntKap T =ᶠ[𝓝 (NTSph.comp T.k vb.1 z)] 0 := by
  have hU : IsOpen (NTSph.comp T.k vb.1 '' {z | 43 / 50 < ntHt vb.2 z}) :=
    (NTSph.isOpenEmbedding_comp T.k vb.1).isOpenMap _
      (isOpen_lt continuous_const (contMDiff_ntHt vb.2).continuous)
  filter_upwards [hU.mem_nhds ⟨z, hz, rfl⟩]
  rintro _ ⟨z', hz', rfl⟩
  exact ntKap_of_cap le_rfl hn (mem_ntCap_comp.2 ⟨rfl, le_of_lt hz'⟩)

/-- **`∑ⱼ χ₃ⱼ = 1` where `∑ⱼ χ₄ⱼ ≠ 0`.** -/
theorem ntSumCut3_eq_one {y : T.X.S} (h : ntSumCut T (21 / 25) (43 / 50) y ≠ 0) :
    ntSumCut T (19 / 25) (39 / 50) y = 1 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rcases tsupport_ntNodeCut (by norm_num) j (subset_tsupport _ hj) with h1 | h1
  · exact ntSumCut_of_cap (by norm_num) (by norm_num) (by norm_num)
      (nt_endPt_ends_nodal j false) h1
  · exact ntSumCut_of_cap (by norm_num) (by norm_num) (by norm_num)
      (nt_endPt_ends_nodal j true) h1

end Cut

section For

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **The sum of the cut-offs of the nodes** of heights `3/4 ≤ a < c ≤ 9/10` is adapted to all
necks of `A`. -/
theorem ntSumCut_for {a c' : ℝ} (ha : 3 / 4 ≤ a) (hac : a < c') (hc : c' ≤ 9 / 10) :
    NTCutFor C (ntSumCut T a c') (fun _ => True) where
  smooth := ntSumCut_contMDiff a c'
  supp x hx := by
    have h1 : tsupport (ntSumCut T a c') ⊆ ⋃ j, tsupport (ntNodeCut T a c' j) := by
      refine closure_minimal (fun y hy => ?_)
        (isClosed_iUnion_of_finite fun j => isClosed_tsupport _)
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show
        ∑ j, ntNodeCut T a c' j y ≠ 0 from hy)
      exact mem_iUnion.2 ⟨j, subset_tsupport _ hj⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h1 hx)
    exact (ntNodeCut_for C ha hac hc j).supp x hj
  node j' := by
    obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j'
    rw [if_pos trivial, hvb]
    exact ntSumCut_of_cap hac (hc.trans (by norm_num)) (by linarith)
      (hvb ▸ C.node_nodal j') (nt_endPt_mem_cap vb)
  neck j' p hp := by
    obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j'
    obtain ⟨z, hz, hh⟩ := nt_neck_ht C.hA C.hs0 j' hvb p hp
    rw [if_pos trivial, hz]
    exact ntSumCut_of_cap (h := 9 / 10) hac hc (by linarith) (hvb ▸ C.node_nodal j')
      (mem_ntCap_comp.2 ⟨rfl, hh⟩)
  matching x y h := Finset.sum_congr rfl fun j _ =>
    ntNodeCut_matching hac (by linarith) (by linarith) j h

/-- `∑ⱼ χ₃ⱼ` is adapted to all necks. -/
theorem ntSum3_for : NTCutFor C (ntSumCut T (19 / 25) (39 / 50)) (fun _ => True) :=
  ntSumCut_for C (by norm_num) (by norm_num) (by norm_num)

/-- `∑ⱼ χ₄ⱼ` is adapted to all necks. -/
theorem ntSum4_for : NTCutFor C (ntSumCut T (21 / 25) (43 / 50)) (fun _ => True) :=
  ntSumCut_for C (by norm_num) (by norm_num) (by norm_num)

/-- `κ = 0` at the nodal points of the necks. -/
theorem ntKap_node (j : Fin C.A.nn) : ntKap T (C.A.node j) = 0 :=
  ntKap_nodal (C.node_nodal j)

/-- `κ = 0` on the necks. -/
theorem ntKap_neck (j : Fin C.A.nn) (p : ℝ × ℝ) (hp : C.A.s0 j ≤ p.1) :
    ntKap T (T.X.polar (C.A.hol j) p) = 0 := by
  rw [ntKap, (ntSum4_for C).neck j p hp, if_pos trivial, sub_self]

/-- **The support of `κ` lies in the discs of `A`.** -/
theorem ntKap_tsupport {x : T.X.S} (hx : x ∈ tsupport (ntKap T)) :
    ∃ i, x ∈ discSet (C.A.center i) (C.A.ε i) := by
  rcases C.A.cover x with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · exact ⟨i, nt_discPt_mem_discSet i hp⟩
  · obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j
    refine absurd hx (notMem_tsupport_iff_eventuallyEq.2 ?_)
    rw [hvb]
    exact ntKap_eventually_zero (hvb ▸ C.node_nodal j) (by rw [ntHt_signPt]; norm_num)
  · obtain ⟨vb, hvb⟩ := nt_node_endPt (A := C.A) j
    obtain ⟨z, hz, hh⟩ := nt_neck_ht C.hA C.hs0 j hvb p (by linarith)
    refine absurd hx (notMem_tsupport_iff_eventuallyEq.2 ?_)
    rw [hz]
    exact ntKap_eventually_zero (hvb ▸ C.node_nodal j) (by linarith)

/-- **The partition**: `κ + ∑ⱼ χ₄ⱼ = 1`. -/
lemma ntKap_add (y : T.X.S) : ntKap T y + ntSumCut T (21 / 25) (43 / 50) y = 1 := by
  rw [ntKap]; ring

end For

/-! ## 2. The operator of `η ↦ κ η` -/

section Part

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- The discs of the atlas at `c.fold` lie in the charts of `S²` with a margin. -/
lemma nt_discsInCharts : DiscsInCharts C.ntAtlas := fun i p hp => C.hdisc i p hp

/-- **The operator of `η ↦ κ η`**: a change of atlas at every level, commuting with the
inclusions of the levels, with values in `H^{3,δ₀}_c(c*TS²)`, mapping the representatives of a
section `η` along `c.fold` to the representatives of `κ η`. -/
theorem nt_exists_part :
    ∃ T' : ∀ n, (blocks C.A C.δ C.h0 C.hmono) n →L[ℝ] (blocks C.A C.δ C.h0 C.hmono) n,
      (∀ n v, (blocks C.A C.δ C.h0 C.hmono).toBase n (T' n v) =
        T' 0 ((blocks C.A C.δ C.h0 C.hmono).toBase n v)) ∧
      (∀ w, T' 0 w ∈ ntFu C) ∧
      ∀ (η : Section E2 T.X) (v : (blocks C.A C.δ C.h0 C.hmono) 0),
        IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v →
        IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (fun y => ntKap T y • η y) (T' 0 v) := by
  set B := C.ntAtlas with hB
  have hT : ChartsOnto T.X := T.chartsOnto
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
  have hc : ∀ o t, ContDiff ℝ ∞ (aSec B B ρf o t) := fun o t =>
    contDiff_aSec hT c.contMDiff_fold (nt_discsInCharts C) (fun j => ⟨ρf j, hsm j⟩) hρf o t
  have hs : ∀ o t, tsupport (aSec B B ρf o t) ⊆ (D o.1 t.1).K := fun o t =>
    (tsupport_aSec hT ρf o t).trans (hDK o.1 t.1).symm.subset
  refine ⟨fun n => tOp C.δ C.h0 C.hmono D (aSec B B ρf) hc hs n,
    fun n v => toBase_tOp_neck D _ hc hs n v, fun w => ?_, fun η v hv => ?_⟩
  · -- every tuple of blocks is mapped into the section space
    have hzero : ∀ (φ : SIx B → ℝ × ℝ → ℝ) (y : T.X.S), ntKap T y = 0 →
        testSec B ρf φ y = 0 := fun φ y hy => by
      simp only [testSec, hρ0 _ y hy, zero_div, zero_smul, Finset.sum_const_zero]
    let Tset : Set ((blocks B C.δ C.h0 C.hmono) 0) :=
      (univ.pi fun _ => {g : (Neck.scCyl C.δ C.h0 C.hmono) 0 |
        ∃ φ, ∃ hφ : IsTest φ, g = toH (3 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0) hφ}) ×ˢ univ
    have hd : Dense Tset :=
      (dense_pi univ fun _ _ => dense_test (3 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)).prod
        dense_univ
    have h1 : tOp C.δ C.h0 C.hmono D (aSec B B ρf) hc hs 0 w ∈
        closure (tOp C.δ C.h0 C.hmono D (aSec B B ρf) hc hs 0 '' Tset) :=
      image_closure_subset_closure_image (tOp C.δ C.h0 C.hmono D (aSec B B ρf) hc hs 0).continuous
        ⟨w, hd w, rfl⟩
    refine closure_minimal (image_subset_iff.2 fun w hw => ?_)
      (isClosed_sectionSpace B C.δ C.h0 C.hmono) h1
    choose φ hφ hwφ using fun t => hw.1 t (mem_univ _)
    have hz : ∀ y, ntKap T y = 0 → testSec B ρf φ y = 0 := hzero φ
    refine Submodule.le_topologicalClosure _ ⟨testSec B ρf φ,
      isContSection_testSec c.contMDiff_fold.continuous (fun j => (hsm j).continuous) hρf
        (fun t => (hφ t).smooth.continuous), fun x y hxy => ?_,
      ⟨fun i k => tOp_test_disc hT hρf hDK hDψ hc hs hφ hwφ i k, fun j k => ⟨?_, ?_⟩⟩⟩
    · rw [hz x (ntKap_nodal ⟨_, hxy, Sym2.mem_mk_left x y⟩),
        hz y (ntKap_nodal ⟨_, hxy, Sym2.mem_mk_right x y⟩)]
    · change (0 : ℝ) = crd k (testSec B ρf φ (C.A.node j))
      rw [hz _ (ntKap_node C j), map_zero]
    · have e : neckRep B j k (testSec B ρf φ) = 0 := by
        funext p
        by_cases hp : 0 ≤ p.1
        · have hκy : ntKap T (T.X.polar (C.A.hol j) (p.1 + C.A.s0 j, p.2)) = 0 :=
            ntKap_neck C j _ (by change C.A.s0 j ≤ p.1 + C.A.s0 j; linarith)
          change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) _ _ _
            (testSec B ρf φ (T.X.polar (C.A.hol j) (p.1 + C.A.s0 j, p.2)))) -
            crd k (testSec B ρf φ (C.A.node j))) = 0
          rw [hz _ hκy, hz _ (ntKap_node C j)]
          simp
        · have h0' : Real.smoothTransition p.1 = 0 :=
            Real.smoothTransition.zero_of_nonpos (by linarith)
          simp [neckRep, h0']
      change (H.val (0 : H 3 (Neck.δ_nonneg C.δ C.h0 C.hmono 0)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
      exact val_zero_ae.trans (EventuallyEq.of_eq e.symm)
  · -- the representatives of `κ η`
    refine ⟨fun i k => ?_, fun j k => ⟨?_, ?_⟩⟩
    · filter_upwards [tOp_disc_ae hT hρf hDK hDψ hc hs hv.1 i k] with x hx
      refine hx.trans ?_
      rw [hsum]
      change _ = discCut x * crd k (tangentCoordChange 𝓘(ℝ, E2) _ _ _
        (ntKap T (T.X.discPt (B.center i) (B.ε i) x) •
          η (T.X.discPt (B.center i) (B.ε i) x)))
      rw [map_smul, map_smul, smul_eq_mul]
      ring
    · change (0 : ℝ) = crd k (ntKap T (C.A.node j) • η (C.A.node j))
      rw [ntKap_node C j, zero_smul, map_zero]
    · have e : neckRep B j k (fun y => ntKap T y • η y) = 0 := by
        funext p
        by_cases hp : 0 ≤ p.1
        · have hκy : ntKap T (T.X.polar (C.A.hol j) (p.1 + C.A.s0 j, p.2)) = 0 :=
            ntKap_neck C j _ (by change C.A.s0 j ≤ p.1 + C.A.s0 j; linarith)
          change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) _ _ _
            (ntKap T (T.X.polar (C.A.hol j) (p.1 + C.A.s0 j, p.2)) •
              η (T.X.polar (C.A.hol j) (p.1 + C.A.s0 j, p.2)))) -
            crd k (ntKap T (C.A.node j) • η (C.A.node j))) = 0
          rw [hκy, ntKap_node C j]
          simp
        · have h0' : Real.smoothTransition p.1 = 0 :=
            Real.smoothTransition.zero_of_nonpos (by linarith)
          simp [neckRep, h0']
      change (H.val (0 : H 3 (Neck.δ_nonneg C.δ C.h0 C.hmono 0)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
      exact val_zero_ae.trans (EventuallyEq.of_eq e.symm)

end Part

/-! ## 3. The density -/

section Dense

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "BB" => blocks C.A C.δ C.h0 C.hmono

include C in
/-- **`∑ⱼ χ₃ⱼ Γ ((∑ⱼ χ₄ⱼ) Γ⁻¹ η) + κ η = η`.** -/
theorem nt_decomp_sec (η : Section E2 T.X) :
    ntUp c (ntSumCut T (19 / 25) (39 / 50)) (ntDown c (ntSumCut T (21 / 25) (43 / 50)) η) +
      (fun y => ntKap T y • η y) = η := by
  rw [nt_recompose (ntSum4_for C).supp (fun y h => ntSumCut3_eq_one h) η]
  funext y
  simp only [Pi.add_apply]
  rw [← add_smul, add_comm, ntKap_add, one_smul]

/-- **The smooth sections are dense in every level of `H^{3,δ₀}_c(c*TS²)`** (Definition 1.1.6
of the book), for the data of a nodal chart on a tree of spheres. -/
theorem nt_dense : SectionsDense C.ntAtlas C.δ C.h0 C.hmono := by
  obtain ⟨-, hD0, -, -⟩ :=
    T.ntLevelsStd jStd C.G C.δ C.h0 C.hmono C.hA C.hG C.hδ0 C.hδ
  obtain ⟨T', hTb, hTm, hTr⟩ := nt_exists_part C
  set h3 := ntSum3_for C
  set h4 := ntSum4_for C
  -- the decomposition on representatives
  have hsum : ∀ v ∈ ntFu C, T' 0 v + ntThUp C h3 0 (ntThDown C h4 0 v) = v := by
    intro v hv
    obtain ⟨η, hc, hm, hr⟩ := (mem_ntFu_iff C).1 hv
    have h1 := IsRep.add (ntUp_isRep C h3 (ntDown_isRep C h4 hr)) (hTr η v hr)
    rw [nt_decomp_sec C η] at h1
    rw [add_comm]
    exact secRep_unique (A := C.ntAtlas) h1 hr
  have key : ∀ (k : ℕ) (x : BB k), (BB).toBase k x ∈ ntFu C →
      x ∈ closure ((((BB).levelSub (ntFu C) k : Set _) ∩ (BB).smoothLvl k)) := by
    intro k x hx'
    have hw : ntThDown C h4 k x ∈ (BB).levelSub (sectionSpace C.A C.δ C.h0 C.hmono) k := by
      rw [ScBanach.mem_levelSub, toBase_ntThDown]
      exact ntDown_mem C h4 hx'
    have hwc := hD0.2 k hw
    have hxc : x ∈ closure ((BB).smoothLvl k) := (BB).dense_smooth k x
    let Φ : BB k × BB k → BB k := fun p => T' k p.1 + ntThUp C h3 k p.2
    have hΦc : Continuous Φ := ((T' k).continuous.comp continuous_fst).add
      ((ntThUp C h3 k).continuous.comp continuous_snd)
    have hΦx : Φ (x, ntThDown C h4 k x) = x :=
      (BB).toBase_injective k (by
        change (BB).toBase k (T' k x + ntThUp C h3 k (ntThDown C h4 k x)) = _
        rw [map_add, hTb, toBase_ntThUp, toBase_ntThDown]
        exact hsum _ hx')
    have hmem : (x, ntThDown C h4 k x) ∈ closure ((BB).smoothLvl k ×ˢ
        (((BB).levelSub (sectionSpace C.A C.δ C.h0 C.hmono) k : Set _) ∩ (BB).smoothLvl k)) := by
      rw [closure_prod_eq]
      exact ⟨hxc, hwc⟩
    have hmaps : MapsTo Φ ((BB).smoothLvl k ×ˢ
        (((BB).levelSub (sectionSpace C.A C.δ C.h0 C.hmono) k : Set _) ∩ (BB).smoothLvl k))
        (((BB).levelSub (ntFu C) k : Set _) ∩ (BB).smoothLvl k) := by
      rintro ⟨y, w'⟩ ⟨hy, hw1, hw2⟩
      refine ⟨?_, (BB).mem_smoothLvl_iff.2 fun j => ?_⟩
      · change (BB).toBase k (T' k y + ntThUp C h3 k w') ∈ ntFu C
        rw [map_add, hTb, toBase_ntThUp]
        exact Submodule.add_mem _ (hTm _) (ntUp_mem C h3 hw1)
      · obtain ⟨y', hy'⟩ := (BB).mem_smoothLvl_iff.1 hy j
        obtain ⟨w'', hw''⟩ := (BB).mem_smoothLvl_iff.1 hw2 j
        refine ⟨T' j y' + ntThUp C h3 j w'', ?_⟩
        change _ = (BB).toBase k (T' k y + ntThUp C h3 k w')
        rw [map_add, map_add, hTb, hTb, toBase_ntThUp, toBase_ntThUp, hy', hw'']
    have h := map_mem_closure hΦc hmem hmaps
    rw [hΦx] at h
    exact h
  exact (sectionsDense_iff C.ntAtlas C.δ C.h0 C.hmono).2 fun k x hx => key k x hx

end Dense

/-! ## 4. `E_c` as an sc-Banach space -/

section Eu

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **`H^{3,δ₀}_c(c*TS²)` as an sc-Banach space.** -/
abbrev ntFuSc : ScBanach := sectionSc C.ntAtlas C.δ C.h0 C.hmono (nt_dense C)

lemma ntFuSc_mem (x : (ntFuSc C) 0) : x.1 ∈ ntFu C := x.2

/-- The continuous section along `c.fold` represented by `x`. -/
def ntSecOf (x : (ntFuSc C) 0) : Section E2 T.X :=
  ((mem_ntFu_iff C).1 (ntFuSc_mem C x)).choose

lemma ntSecOf_spec (x : (ntFuSc C) 0) :
    IsContSection c.fold (ntSecOf C x) ∧ IsMatchingSection T.X (ntSecOf C x) ∧
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (ntSecOf C x) x.1 :=
  ((mem_ntFu_iff C).1 (ntFuSc_mem C x)).choose_spec

lemma ntSecOf_eq {x : (ntFuSc C) 0} {η : Section E2 T.X} (hc : IsContSection c.fold η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1) :
    ntSecOf C x = η :=
  p1n_rep_unique C.δ C.h0 C.hmono c.contMDiff_fold.continuous C.ntAtlas
    (ntSecOf_spec C x).1 (ntSecOf_spec C x).2.2 hc hr

/-- **The evaluation at the stabilization points**, `x ↦ (η_x(σ_l))_l`. -/
def ntStabEv : (ntFuSc C) 0 →L[ℝ] (Fin C.s → E2) where
  toFun x l := ntSecOf C x (C.σ l)
  map_add' x x' := by
    have h := ntSecOf_spec C x
    have h' := ntSecOf_spec C x'
    rw [ntSecOf_eq C (x := x + x') (h.1.add h'.1) (h.2.2.add h'.2.2)]
    rfl
  map_smul' r x := by
    have h := ntSecOf_spec C x
    rw [ntSecOf_eq C (x := r • x) (h.1.smul r) (h.2.2.smul r)]
    rfl
  cont := by
    refine continuous_iff_seqContinuous.2 fun xs x hx => ?_
    have hv : Tendsto (fun n => (xs n).1) atTop (𝓝 x.1) :=
      (continuous_subtype_val.tendsto x).comp hx
    obtain ⟨η', hc', hr', hlim⟩ := exists_limit_section_nodal C.ntAtlas
      c.contMDiff_fold.continuous hv (fun n => (ntSecOf_spec C (xs n)).1)
      (fun n => (ntSecOf_spec C (xs n)).2.2)
    have e := ntSecOf_eq C hc' hr'
    refine tendsto_pi_nhds.2 fun l => ?_
    change Tendsto (fun n => ntSecOf C (xs n) (C.σ l)) atTop (𝓝 (ntSecOf C x (C.σ l)))
    rw [e]
    exact hlim _

lemma ntStabEv_apply (x : (ntFuSc C) 0) (l : Fin C.s) : ntStabEv C x l = ntSecOf C x (C.σ l) := rfl

/-- `ker ev = E_c`. -/
theorem ntStabEv_eq_zero_iff (x : (ntFuSc C) 0) : ntStabEv C x = 0 ↔ x.1 ∈ ntEu C := by
  refine Iff.trans ?_ (mem_ntEu_iff C).symm
  constructor
  · intro h
    have hs := ntSecOf_spec C x
    exact ⟨_, hs.1, hs.2.1, hs.2.2, fun l => congrFun h l⟩
  · rintro ⟨η, hc, -, hr, h⟩
    funext l
    rw [ntStabEv_apply, ntSecOf_eq C hc hr]
    exact h l

/-- **`E_c` is an sc-subspace of the block space.** -/
theorem nt_isScSubspace_Eu : (blocks C.A C.δ C.h0 C.hmono).IsScSubspace (ntEu C) :=
  p1n_isScSubspace_ker (blocks C.A C.δ C.h0 C.hmono) (B := ntFu C) (nt_dense C) (ntStabEv C)
    (isClosed_ntEu C) (ntEu_le C) (ntStabEv_eq_zero_iff C)

/-- **`E_c` as an sc-Banach space**, with the levels `E_c ∩ (blocks)_m`. -/
abbrev ntEuSc : ScBanach := (blocks C.A C.δ C.h0 C.hmono).ofSubspace (nt_isScSubspace_Eu C)

end Eu

end GWMemoir
