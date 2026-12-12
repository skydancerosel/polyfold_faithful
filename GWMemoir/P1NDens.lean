import GWMemoir.P1NDensCut
import GWMemoir.LevelsNodesFredholm

/-!
# The smooth sections are dense along the centre of a ghost-bubble chart of `Z_{0,3}(ℙ¹)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68: the space
`H^{3,δ₀}_c(u*TQ)` and `E_u`) and Definition 1.1.6 of the book, for Theorem 1.12 with genus `0`,
three marked points and `Q = ℙ¹ = S²`, at the map `u₀ = (id, e₂)` of `twoSpheres` (`p1NFold`).

Let `A` be an atlas of the constant map `e₂` with the standard neck charts and gluing charts
(`IsStdNeck`, `GlueCharts`), and let the weights satisfy `0 < δ₀` and `δ_m < 2π`.

## The decomposition

With a cut-off `χ` at the node (`IsP1NDCut`, `p1nd_exists_cut`), a section `η` along `u₀` is

  `η = (1 - χ²) η + χ Γ (χ Γ⁻¹ η)`,

`Γ` the change of the charts of `S²` from `e₂` to `u₀` (`p1nd_recompose`).

* `p1nd_exists_part`: the operator `T'` of the first summand, a change of atlas `tOp` with the
  functions `(1 - χ²) ρ_j`, `ρ_j` a partition of unity on the support of `1 - χ²` subordinate to
  the discs.  It commutes with the inclusions of the levels, maps the representatives of `η` to
  those of `(1 - χ²) η`, and maps every tuple of blocks into `H^{3,δ₀}_c(u₀*TS²)` (the tuples of
  test functions are mapped to the representatives of `testSec`, which vanishes near the node).
* The second summand is `Θ⁺ Θ⁻` on representatives (`p1ndThUp`, `p1ndThDown`), with `Θ⁻` into
  the sections along the constant map and `Θ⁺` back.

## The density

`Φ(y, w) = T' y + Θ⁺ w` maps the pairs of a tuple of blocks and a section along the constant map
onto every level of `H^{3,δ₀}_c(u₀*TS²)`, with `x = Φ(x, Θ⁻ x)`; it maps the pairs of smooth
points to smooth points.  The smooth points are dense in the levels of the block space and of
the sections along the constant map (`sectionsDense_twoSpheres`), so

* **`p1n_dense`**: `P1NDense hA δ h0 hmono`, the hypothesis of `GWMemoir.P1NodeSplice`.

## The chart without hypotheses on the density

* **`p1n_isScSubspace_Eu_uncond`**: `E_{u₀}` is an sc-subspace of the block space;
  `p1NEuScU`: `E_{u₀}` as an sc-Banach space;
* **`p1NSplicingU`**, **`p1n_theorem_2_49_uncond`**: the splicing `(π, E_{u₀}, {|a| < a₁})` and
  its core;
* **`p1NOU`**, **`p1n_isScRetract_uncond`**, **`p1NPolyU`**: the set `O` as an sc-smooth retract
  and as an M-polyfold;
* **`p1n_exists_chart`**: an atlas, with the weights `δ_m = π - 1/(m+2)`, satisfying all the
  hypotheses.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {χ : twoSpheres.S → ℝ} (hχ : IsP1NDCut A χ)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-! ## 1. The part carried by the discs -/

/-- The discs of the atlas at `u₀` lie in the charts of `S²` with a margin. -/
lemma p1nd_discsInCharts : DiscsInCharts (p1NAtlas A hA) := fun _ p _ =>
  p1NFold_mem_source (discPt_mem_source twoSpheres_target _ _ p)

include hχ in
/-- **The operator of `η ↦ (1 - χ²) η`**: a change of atlas at every level, commuting with the
inclusions of the levels, with values in `H^{3,δ₀}_c(u₀*TS²)`, mapping the representatives of a
section `η` along `u₀` to the representatives of `(1 - χ²) η`. -/
theorem p1nd_exists_part (hχs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χ) :
    ∃ T : ∀ n, (blocks A δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n,
      (∀ n v, (blocks A δ h0 hmono).toBase n (T n v) =
        T 0 ((blocks A δ h0 hmono).toBase n v)) ∧
      (∀ w, T 0 w ∈ p1NFu hA δ h0 hmono) ∧
      ∀ (η : Section E2 twoSpheres) (v : (blocks A δ h0 hmono) 0),
        IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v →
        IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
          (fun y => (1 - χ y ^ 2) • η y) (T 0 v) := by
  set B := p1NAtlas A hA with hB
  have hT : ChartsOnto twoSpheres := twoSpheres_target
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2)
    (isClosed_tsupport fun x => 1 - χ x ^ 2)
    (fun j : Fin B.nd => discSet (B.center j) (B.ε j)) (fun j => isOpen_discSet _ _)
    (fun x hx => mem_iUnion.2 (hχ.disc x hx))
  have hcut : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (fun x => 1 - χ x ^ 2) := by
    have h : ContDiff ℝ ∞ fun t : ℝ => 1 - t ^ 2 := by fun_prop
    exact h.contMDiff.comp hχs
  set ρf : Fin B.nd → twoSpheres.S → ℝ := fun j x => (1 - χ x ^ 2) * ρ j x with hρfdef
  have hsm : ∀ j, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (ρf j) := fun j => hcut.mul (ρ j).contMDiff
  have hρf : ∀ j, tsupport (ρf j) ⊆ discSet (B.center j) (B.ε j) := fun j =>
    (tsupport_mul_subset_right).trans (hρ j)
  have hsum : ∀ x, ∑ j, ρf j x = 1 - χ x ^ 2 := fun x => by
    simp only [hρfdef]
    rw [← Finset.mul_sum]
    by_cases hx : x ∈ tsupport fun x => 1 - χ x ^ 2
    · have h := ρ.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at h
      rw [h, mul_one]
    · have h : 1 - χ x ^ 2 = 0 := 
        image_eq_zero_of_notMem_tsupport (f := fun x => 1 - χ x ^ 2) hx
      rw [h, zero_mul]
  have hρ0 : ∀ j y, χ y = 1 → ρf j y = 0 := fun j y hy => by
    simp only [hρfdef, hy]; ring
  choose D hDK hDψ using fun (i j : Fin B.nd) =>
    exists_chartChange hT (ρ := ρf j) (z := B.center i) (B.ε_pos i).ne' (B.ε_pos j).ne' (hρf j)
  have hc : ∀ o t, ContDiff ℝ ∞ (aSec B B ρf o t) := fun o t =>
    contDiff_aSec hT contMDiff_p1NFold (p1nd_discsInCharts hA) (fun j => ⟨ρf j, hsm j⟩) hρf o t
  have hs : ∀ o t, tsupport (aSec B B ρf o t) ⊆ (D o.1 t.1).K := fun o t =>
    (tsupport_aSec hT ρf o t).trans (hDK o.1 t.1).symm.subset
  refine ⟨fun n => tOp δ h0 hmono D (aSec B B ρf) hc hs n,
    fun n v => toBase_tOp_neck D _ hc hs n v, fun w => ?_, fun η v hv => ?_⟩
  · -- every tuple of blocks is mapped into the section space
    have hzero : ∀ (φ : SIx B → ℝ × ℝ → ℝ) (y : twoSpheres.S), χ y = 1 →
        testSec B ρf φ y = 0 := fun φ y hy => by
      simp only [testSec, hρ0 _ y hy, zero_div, zero_smul, Finset.sum_const_zero]
    let Tset : Set ((blocks B δ h0 hmono) 0) :=
      (univ.pi fun _ => {g : (Neck.scCyl δ h0 hmono) 0 |
        ∃ φ, ∃ hφ : IsTest φ, g = toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ}) ×ˢ univ
    have hd : Dense Tset :=
      (dense_pi univ fun _ _ => dense_test (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)).prod dense_univ
    have h1 : tOp δ h0 hmono D (aSec B B ρf) hc hs 0 w ∈
        closure (tOp δ h0 hmono D (aSec B B ρf) hc hs 0 '' Tset) :=
      image_closure_subset_closure_image (tOp δ h0 hmono D (aSec B B ρf) hc hs 0).continuous
        ⟨w, hd w, rfl⟩
    refine closure_minimal (image_subset_iff.2 fun w hw => ?_)
      (isClosed_sectionSpace B δ h0 hmono) h1
    choose φ hφ hwφ using fun t => hw.1 t (mem_univ _)
    have hz : ∀ y, χ y = 1 → testSec B ρf φ y = 0 := hzero φ
    refine Submodule.le_topologicalClosure _ ⟨testSec B ρf φ,
      isContSection_testSec contMDiff_p1NFold.continuous (fun j => (hsm j).continuous) hρf
        (fun t => (hφ t).smooth.continuous), fun x y hxy => ?_,
      ⟨fun i k => tOp_test_disc hT hρf hDK hDψ hc hs hφ hwφ i k, fun j k => ⟨?_, ?_⟩⟩⟩
    · rw [hz x (hχ.nodal ⟨_, hxy, Sym2.mem_mk_left x y⟩),
        hz y (hχ.nodal ⟨_, hxy, Sym2.mem_mk_right x y⟩)]
    · change (0 : ℝ) = crd k (testSec B ρf φ (A.node j))
      rw [hz _ (hχ.node j), map_zero]
    · have e : neckRep B j k (testSec B ρf φ) = 0 := by
        funext p
        by_cases hp : 0 ≤ p.1
        · have hχy : χ (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)) = 1 :=
            hχ.neck j _ (by change A.s0 j ≤ p.1 + A.s0 j; linarith)
          change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) _ _ _
            (testSec B ρf φ (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)))) -
            crd k (testSec B ρf φ (A.node j))) = 0
          rw [hz _ hχy, hz _ (hχ.node j)]
          simp
        · have h0' : Real.smoothTransition p.1 = 0 :=
            Real.smoothTransition.zero_of_nonpos (by linarith)
          simp [neckRep, h0']
      change (H.val (0 : H 3 (Neck.δ_nonneg δ h0 hmono 0)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
      exact val_zero_ae.trans (EventuallyEq.of_eq e.symm)
  · -- the representatives of `(1 - χ²) η`
    refine ⟨fun i k => ?_, fun j k => ⟨?_, ?_⟩⟩
    · filter_upwards [tOp_disc_ae hT hρf hDK hDψ hc hs hv.1 i k] with x hx
      refine hx.trans ?_
      rw [hsum]
      change _ = discCut x * crd k (tangentCoordChange 𝓘(ℝ, E2) _ _ _
        ((1 - χ (twoSpheres.discPt (B.center i) (B.ε i) x) ^ 2) •
          η (twoSpheres.discPt (B.center i) (B.ε i) x)))
      rw [map_smul, map_smul, smul_eq_mul]
      ring
    · change (0 : ℝ) = crd k ((1 - χ (A.node j) ^ 2) • η (A.node j))
      rw [hχ.node j]
      simp
    · have e : neckRep B j k (fun y => (1 - χ y ^ 2) • η y) = 0 := by
        funext p
        by_cases hp : 0 ≤ p.1
        · have hχy : χ (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)) = 1 :=
            hχ.neck j _ (by change A.s0 j ≤ p.1 + A.s0 j; linarith)
          change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) _ _ _
            ((1 - χ (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)) ^ 2) •
              η (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)))) -
            crd k ((1 - χ (A.node j) ^ 2) • η (A.node j))) = 0
          rw [hχy, hχ.node j]
          simp
        · have h0' : Real.smoothTransition p.1 = 0 :=
            Real.smoothTransition.zero_of_nonpos (by linarith)
          simp [neckRep, h0']
      change (H.val (0 : H 3 (Neck.δ_nonneg δ h0 hmono 0)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
      exact val_zero_ae.trans (EventuallyEq.of_eq e.symm)

/-! ## 2. The density -/

/-- **The smooth sections are dense in every level of `H^{3,δ₀}_c(u₀*TS²)`** (Definition 1.1.6
of the book), for an atlas with the standard neck charts and gluing charts and weights
`0 < δ₀`, `δ_m < 2π`. -/
theorem p1n_dense (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) :
    P1NDense hA δ h0 hmono := by
  obtain ⟨G⟩ := nonempty_glueDataN hG twoSpheres_chartsOnto
  have hD0 : SectionsDense A δ h0 hmono :=
    sectionsDense_twoSpheres jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
  obtain ⟨χ, hχs, hχ⟩ := p1nd_exists_cut hA
  obtain ⟨T, hTb, hTm, hTr⟩ := p1nd_exists_part hA hχ δ h0 hmono hχs
  have hF0 : sectionSpace A δ h0 hmono = sectionsSub A δ h0 hmono :=
    sectionSpace_eq_sectionsSub continuous_const A δ h0 hmono
  have hFu : p1NFu hA δ h0 hmono = sectionsSub (p1NAtlas A hA) δ h0 hmono :=
    sectionSpace_eq_sectionsSub contMDiff_p1NFold.continuous (p1NAtlas A hA) δ h0 hmono
  -- `Θ⁺` maps the sections along the constant map to the sections along `u₀`
  have hUp : ∀ w ∈ sectionSpace A δ h0 hmono,
      p1ndThUp hχ δ h0 hmono hχs 0 w ∈ p1NFu hA δ h0 hmono := by
    intro w hw
    rw [hF0] at hw
    obtain ⟨ζ, hc, hm, hr⟩ := hw
    rw [hFu]
    refine ⟨p1ndUp χ ζ, p1ndUp_cont hχs.continuous hχ hc, fun x y hxy => ?_,
      p1ndUp_isRep hχ hA δ h0 hmono hχs hr⟩
    rw [p1ndUp_nodal hχ ζ ⟨_, hxy, Sym2.mem_mk_left x y⟩,
      p1ndUp_nodal hχ ζ ⟨_, hxy, Sym2.mem_mk_right x y⟩]
    exact hm x y hxy
  -- `Θ⁻` maps the sections along `u₀` to the sections along the constant map
  have hDn : ∀ v ∈ p1NFu hA δ h0 hmono,
      p1ndThDown hχ δ h0 hmono hχs 0 v ∈ sectionSpace A δ h0 hmono := by
    intro v hv
    rw [hFu] at hv
    obtain ⟨η, hc, hm, hr⟩ := hv
    rw [hF0]
    refine ⟨p1ndDown χ η, isContSection_of_const (q := (pt 2 : S2)) (fun _ => rfl)
      (p1ndDown_cont hχs.continuous hχ hc), fun x y hxy => ?_,
      p1ndDown_isRep hχ hA δ h0 hmono hχs hr⟩
    rw [p1ndDown_nodal hχ η ⟨_, hxy, Sym2.mem_mk_left x y⟩,
      p1ndDown_nodal hχ η ⟨_, hxy, Sym2.mem_mk_right x y⟩]
    exact hm x y hxy
  -- the decomposition on representatives
  have hsum : ∀ v ∈ p1NFu hA δ h0 hmono,
      T 0 v + p1ndThUp hχ δ h0 hmono hχs 0 (p1ndThDown hχ δ h0 hmono hχs 0 v) = v := by
    intro v hv
    rw [hFu] at hv
    obtain ⟨η, hc, hm, hr⟩ := hv
    have h1 : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
        (p1ndUp χ (p1ndDown χ η) + fun y => (1 - χ y ^ 2) • η y)
        (p1ndThUp hχ δ h0 hmono hχs 0 (p1ndThDown hχ δ h0 hmono hχs 0 v) + T 0 v) :=
      IsRep.add (p1ndUp_isRep hχ hA δ h0 hmono hχs (p1ndDown_isRep hχ hA δ h0 hmono hχs hr))
        (hTr η v hr)
    rw [p1nd_recompose hχ η] at h1
    have h2 := secRep_unique (A := p1NAtlas A hA) h1 hr
    rw [add_comm]
    exact h2
  have key : ∀ (k : ℕ) (x : (blocks A δ h0 hmono) k),
      (blocks A δ h0 hmono).toBase k x ∈ p1NFu hA δ h0 hmono →
      x ∈ closure ((((blocks A δ h0 hmono).levelSub (p1NFu hA δ h0 hmono) k : Set _) ∩
        (blocks A δ h0 hmono).smoothLvl k)) := by
    intro k x hx'
    have hw : p1ndThDown hχ δ h0 hmono hχs k x ∈
        (blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) k := by
      rw [ScBanach.mem_levelSub, toBase_p1ndThDown]
      exact hDn _ hx'
    have hwc := hD0.2 k hw
    have hxc : x ∈ closure ((blocks A δ h0 hmono).smoothLvl k) :=
      (blocks A δ h0 hmono).dense_smooth k x
    let Φ : (blocks A δ h0 hmono) k × (blocks A δ h0 hmono) k → (blocks A δ h0 hmono) k :=
      fun p => T k p.1 + p1ndThUp hχ δ h0 hmono hχs k p.2
    have hΦc : Continuous Φ := ((T k).continuous.comp continuous_fst).add
      ((p1ndThUp hχ δ h0 hmono hχs k).continuous.comp continuous_snd)
    have hΦx : Φ (x, p1ndThDown hχ δ h0 hmono hχs k x) = x :=
      (blocks A δ h0 hmono).toBase_injective k (by
        change (blocks A δ h0 hmono).toBase k (T k x + p1ndThUp hχ δ h0 hmono hχs k
          (p1ndThDown hχ δ h0 hmono hχs k x)) = _
        rw [map_add, hTb, toBase_p1ndThUp, toBase_p1ndThDown]
        exact hsum _ hx')
    have hmem : (x, p1ndThDown hχ δ h0 hmono hχs k x) ∈
        closure ((blocks A δ h0 hmono).smoothLvl k ×ˢ
          (((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) k : Set _) ∩
            (blocks A δ h0 hmono).smoothLvl k)) := by
      rw [closure_prod_eq]
      exact ⟨hxc, hwc⟩
    have hmaps : MapsTo Φ ((blocks A δ h0 hmono).smoothLvl k ×ˢ
        (((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) k : Set _) ∩
          (blocks A δ h0 hmono).smoothLvl k))
        (((blocks A δ h0 hmono).levelSub (p1NFu hA δ h0 hmono) k : Set _) ∩
          (blocks A δ h0 hmono).smoothLvl k) := by
      rintro ⟨y, w'⟩ ⟨hy, hw1, hw2⟩
      refine ⟨?_, (blocks A δ h0 hmono).mem_smoothLvl_iff.2 fun j => ?_⟩
      · change (blocks A δ h0 hmono).toBase k (T k y + p1ndThUp hχ δ h0 hmono hχs k w') ∈
          p1NFu hA δ h0 hmono
        rw [map_add, hTb, toBase_p1ndThUp]
        exact Submodule.add_mem _ (hTm _) (hUp _ hw1)
      · obtain ⟨y', hy'⟩ := (blocks A δ h0 hmono).mem_smoothLvl_iff.1 hy j
        obtain ⟨w'', hw''⟩ := (blocks A δ h0 hmono).mem_smoothLvl_iff.1 hw2 j
        refine ⟨T j y' + p1ndThUp hχ δ h0 hmono hχs j w'', ?_⟩
        change _ = (blocks A δ h0 hmono).toBase k (T k y + p1ndThUp hχ δ h0 hmono hχs k w')
        rw [map_add, map_add, hTb, hTb, toBase_p1ndThUp, toBase_p1ndThUp, hy', hw'']
    have h := map_mem_closure hΦc hmem hmaps
    rw [hΦx] at h
    exact h
  exact (sectionsDense_iff (p1NAtlas A hA) δ h0 hmono).2 fun k x hx => key k x hx

/-! ## 3. The chart without hypotheses on the density -/

section Chart

variable (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0)

include hG hδ hδ0 in
/-- **`E_{u₀}` is an sc-subspace of the block space.** -/
theorem p1n_isScSubspace_Eu_uncond :
    (blocks A δ h0 hmono).IsScSubspace (p1NEu hA δ h0 hmono) :=
  p1n_isScSubspace_Eu hA δ h0 hmono (p1n_dense hA δ h0 hmono hG hδ hδ0)

/-- **`E_{u₀}` as an sc-Banach space**, with the levels `E_{u₀} ∩ (blocks)_m`. -/
abbrev p1NEuScU : ScBanach :=
  p1NEuSc hA δ h0 hmono (p1n_dense hA δ h0 hmono hG hδ hδ0)

variable (hσ : P1NSigDisc A) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **Theorem 2.49 on `E_{u₀}`**: the splicing `S = (π, E_{u₀}, {|a| < a₁})`. -/
def p1NSplicingU :
    ScSplicing (ScBanach.const ℂ) (p1NEuScU hA δ h0 hmono hG hδ hδ0) univ :=
  p1NSplicing hA δ h0 hmono (p1n_dense hA δ h0 hmono hG hδ hδ0) hG hσ hδ0 hβ

/-- **The splicing core is an sc-smooth retract** of `ℂ ⊕ E_{u₀}`, `π_0 = id`, and over
`0 < |a| < a₁` the core consists of the `v` whose node pairs have anti-gluing part `0`. -/
theorem p1n_theorem_2_49_uncond :
    0 < saA1 hG ∧
    IsScRetract ((ScBanach.const ℂ).prod (p1NEuScU hA δ h0 hmono hG hδ hδ0)) (univ ×ˢ univ)
      (p1NSplicingU hA δ h0 hmono hG hδ hδ0 hσ hβ).core ∧
    (∀ v, p1NProj hA δ h0 hmono (p1n_dense hA δ h0 hmono hG hδ hδ0) hG hσ hβ 0 v = v) ∧
    ∀ (a : ℂ) (v : (p1NEuScU hA δ h0 hmono hG hδ hδ0) 0) (ha : a ≠ 0) (h : ‖a‖ < saA1 hG),
      ((a, v) ∈ (p1NSplicingU hA δ h0 hmono hG hδ hδ0 hσ hβ).core ↔
        ∀ k, saAntiL δ h0 hmono hβ ha (saA1_half hG h)
          (p1NPairOp hA δ h0 hmono (p1n_dense hA δ h0 hmono hG hδ hδ0) k 0 v) = 0) :=
  p1n_theorem_2_49 hA δ h0 hmono (p1n_dense hA δ h0 hmono hG hδ hδ0) hG hσ hδ0 hβ

/-- **The set `O`** of the chart: `{(a, η) ∈ ℂ ⊕ E_{u₀} | |a| < a₁, π_a η = η, ‖η‖ < r}`. -/
def p1NOU (r : ℝ) :
    Set (((ScBanach.const ℂ).prod (p1NEuScU hA δ h0 hmono hG hδ hδ0)) 0) :=
  p1NO hA δ h0 hmono (p1n_dense hA δ h0 hmono hG hδ hδ0) hG hσ hδ0 hβ r

/-- **`O` is an sc-smooth retract** of `ℂ ⊕ E_{u₀}`. -/
theorem p1n_isScRetract_uncond (r : ℝ) :
    IsScRetract ((ScBanach.const ℂ).prod (p1NEuScU hA δ h0 hmono hG hδ hδ0)) (univ ×ˢ univ)
      (p1NOU hA δ h0 hmono hG hδ hδ0 hσ hβ r) :=
  p1n_isScRetract hA δ h0 hmono (p1n_dense hA δ h0 hmono hG hδ hδ0) hG hσ hδ0 hβ r

/-- **`O` as an M-polyfold**: the sc-smooth retract with its single chart, on `ULift O`. -/
abbrev p1NPolyU {r : ℝ} (hr : 0 < r) :
    MPolyfold (ULift.{1} (p1NOU hA δ h0 hmono hG hδ hδ0 hσ hβ r)) :=
  p1NPoly hA δ h0 hmono (p1n_dense hA δ h0 hmono hG hδ hδ0) hG hσ hδ0 hβ hr

end Chart

/-- **Witness**: an atlas of the constant map `e₂` with the standard neck charts, gluing charts
and the stabilization point in a disc; with the weights `δ_m = π - 1/(m+2)` the smooth sections
are dense in every level of `H^{3,δ₀}_c(u₀*TS²)` and `E_{u₀}` is an sc-subspace of the block
space. -/
theorem p1n_exists_chart :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A),
      GlueCharts A ∧ P1NSigDisc A ∧
      P1NDense hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 ∧
      (blocks A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1).IsScSubspace
        (p1NEu hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1) := by
  obtain ⟨A, hA, -, hG, -, -, hσ⟩ := p1n_exists_atlas
  exact ⟨A, hA, hG, hσ,
    p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1,
    p1n_isScSubspace_Eu_uncond hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1⟩

end GWMemoir
