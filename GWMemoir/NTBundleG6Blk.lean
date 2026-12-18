import GWMemoir.NTBundleG6Sec

/-!
# The section `Γ ζ` as a smooth point of `E_c` on `sphTree2`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68: the
spaces `H^{3,δ₀}_c` and `E_c`), (4.18) and Propositions 4.7, 4.23, for Theorem 1.12 on
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

On a chart `C` on `sphTree2` (centre `ntCentre2`):

* `g6_transfer`: a continuous section `ζ` along the constant map `e₂`, with matching values,
  represented by `w` in the atlas `A`, vanishing on the discs of the main sphere and near the
  point `-e₂` of the main sphere, gives the section `Γ ζ` along `c.fold`, represented by the same
  `w` in the atlas at `c.fold` (the discs of the ghost sphere are read at `e₂` by both atlases);
* `g6W`: the blocks of the section `ζ = g6Zeta β R c` (`ntSmoothBlocksL`);
* **`g6W_mem`**: for `2 e^{-πR}` below the distance of the discs to `e₂` (`G6Far`), `g6W` lies in
  `E_c`; `g6X` is this point of `E_c`;
* **`g6X_smooth`**: it is a smooth point of `E_c`;
* **`g6_kEta`**: its section `η_x` is `Γ ζ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Disc points of `sphTree2` -/

lemma g6_discPt_inl (z : S2) (ε : ℝ) (p : ℝ × ℝ) :
    sphTree2.X.discPt (Sum.inl z) ε p = Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm
      (sphTree2.X.place (Sum.inl z) ε p)) :=
  congrFun (extChartAt_inl_symm (I := 𝓘(ℝ, E2)) (M := S2) (M' := NTSph 0) z) _

lemma g6_discPt_inr (z : NTSph 0) (ε : ℝ) (p : ℝ × ℝ) :
    sphTree2.X.discPt (Sum.inr z) ε p = Sum.inr ((extChartAt 𝓘(ℝ, E2) z).symm
      (sphTree2.X.place (Sum.inr z) ε p)) :=
  congrFun (extChartAt_inr_symm (I := 𝓘(ℝ, E2)) (M := S2) (M' := NTSph 0) z) _

/-! ## 2. The transfer -/

section Transfer

variable (C : NTChart sphTree2 ntCentre2)

/-- **The transfer to the centre `ntCentre2`** for a section along `e₂` vanishing on the discs of
the main sphere and near `-e₂` on the main sphere. -/
theorem g6_transfer {ζ : Section E2 sphTree2.X} {w : (blocks C.A C.δ C.h0 C.hmono) 0}
    (hc : IsContSection (fun _ : sphTree2.X.S => (pt 2 : S2)) ζ)
    (hm : IsMatchingSection sphTree2.X ζ) (hr : IsRep (A := C.A) ζ w)
    (hmain : ∀ i z₀ (p : ℝ × ℝ), C.A.center i = Sum.inl z₀ → p ∈ discD →
      ζ (sphTree2.X.discPt (C.A.center i) (C.A.ε i) p) = 0)
    (hneg : ∀ᶠ y in 𝓝 (-pt 2 : S2), ζ (Sum.inl y : sphTree2.X.S) = 0) :
    IsContSection ntCentre2.fold (ntLift ntCentre2 ζ) ∧
      IsMatchingSection sphTree2.X (ntLift ntCentre2 ζ) ∧
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (ntLift ntCentre2 ζ) w ∧
      ∀ l, ntLift ntCentre2 ζ (C.σ l) = 0 := by
  have hζ := nt_cont_of_const hc
  have hlift0 : ∀ y, ζ y = 0 → ntLift ntCentre2 ζ y = 0 := fun y h => by
    rw [ntLift, h, map_zero]
  refine ⟨fun x => ?_, fun x y hxy => ?_, ⟨fun i k => ?_, fun j k => ⟨?_, ?_⟩⟩, fun l => ?_⟩
  · -- continuity
    by_cases hx : ntCentre2.fold x ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source
    · have hev : ∀ᶠ y in 𝓝 x, ntCentre2.fold y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source ∩
          (extChartAt 𝓘(ℝ, E2) (ntCentre2.fold x)).source :=
        ntCentre2.contMDiff_fold.continuous.continuousAt.preimage_mem_nhds
          (((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).mem_nhds
            ⟨hx, mem_extChartAt_source _⟩)
      have hM : ContinuousAt (fun y => tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
          (ntCentre2.fold x) (ntCentre2.fold y)) x :=
        ((continuousOn_tangentCoordChange (I := 𝓘(ℝ, E2)) (pt 2 : S2)
          (ntCentre2.fold x)).continuousAt
          (((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).mem_nhds
            ⟨hx, mem_extChartAt_source _⟩)).comp ntCentre2.contMDiff_fold.continuous.continuousAt
      refine (hM.clm_apply hζ.continuousAt).congr ?_
      filter_upwards [hev] with y hy
      exact (nt_tcc_gam hy.1 hy.2 _).symm
    · rcases ntg4_cases x with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · rw [ntg4_fold_inl] at hx
        have hz : z = -pt 2 := by
          by_contra h
          exact hx (p1n_mem_source_pt2 ((nodeSa_mem_chi_source_iff z).2 h))
        subst hz
        refine (continuousAt_const (y := (0 : E2))).congr ?_
        obtain ⟨V, hVsub, hVo, hVm⟩ := mem_nhds_iff.1 hneg
        have hS : (Sum.inl '' V : Set (S2 ⊕ NTSph 0)) ∈ 𝓝 (Sum.inl (-pt 2 : S2) : S2 ⊕ NTSph 0) :=
          (isOpenMap_inl (X := S2) (Y := NTSph 0) V hVo).mem_nhds ⟨_, hVm, rfl⟩
        filter_upwards [hS] with x hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [hlift0 _ (hVsub hy), map_zero]
      · erw [ntg4_fold_inr] at hx
        exact absurd (mem_extChartAt_source _) hx
  · -- matching
    have hx : x ∈ sphTree2.X.nodalPts := ⟨_, hxy, Sym2.mem_mk_left x y⟩
    have hy : y ∈ sphTree2.X.nodalPts := ⟨_, hxy, Sym2.mem_mk_right x y⟩
    change ntGam ntCentre2 x (ζ x) = ntGam ntCentre2 y (ζ y)
    rw [ntGam_of_eq ntCentre2 (ntCentre2.fold_nodal hx),
      ntGam_of_eq ntCentre2 (ntCentre2.fold_nodal hy)]
    exact hm x y hxy
  · -- the disc blocks
    refine (hr.1 i k).trans (EventuallyEq.of_eq (funext fun p => ?_))
    change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2)
        (ζ (sphTree2.X.discPt (C.A.center i) (C.A.ε i) p))) =
      discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2)
        (ntCentre2.fold (sphTree2.X.discPt (C.A.center i) (C.A.ε i) p))
        (ntCentre2.fold (C.A.center i))
        (ntCentre2.fold (sphTree2.X.discPt (C.A.center i) (C.A.ε i) p))
        (ntLift ntCentre2 ζ (sphTree2.X.discPt (C.A.center i) (C.A.ε i) p)))
    by_cases hp : discCut p = 0
    · rw [hp, zero_mul, zero_mul]
    have hpD : p ∈ discD := discD_of_discCut_ne hp
    rcases hcen : C.A.center i with z₀ | z₀
    · have h0 := hmain i z₀ p hcen hpD
      rw [hcen] at h0
      simp only [h0, hlift0 _ h0, map_zero]
    · have e : ∀ y, ntLift ntCentre2 ζ y = ntGam ntCentre2 y (ζ y) := fun y => rfl
      rw [g6_discPt_inr]
      erw [e, ntGam_of_eq ntCentre2 (ntg4_fold_inr _), ntg4_fold_inr]
      rw [tangentCoordChange_self (mem_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2))]
  · -- the constants
    change (neckBlock (A := C.A) w j k).1 =
      crd k (ntGam ntCentre2 (C.A.node j) (ζ (C.A.node j)))
    rw [ntGam_of_eq ntCentre2 (C.fold_node j)]
    exact (hr.2 j k).1
  · -- the neck blocks
    refine (hr.2 j k).2.trans (EventuallyEq.of_eq (funext fun p => ?_))
    set y := sphTree2.X.polar (C.A.hol j) (p.1 + C.A.s0 j, p.2) with hy
    change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
        (pt 2 : S2) (pt 2 : S2) (ζ y)) - crd k (ζ (C.A.node j))) =
      Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2)
        (ntCentre2.fold y) (ntCentre2.fold (C.A.node j)) (ntCentre2.fold y)
        (ntGam ntCentre2 y (ζ y))) -
        crd k (ntGam ntCentre2 (C.A.node j) (ζ (C.A.node j))))
    by_cases hp : 0 ≤ p.1
    · have hy2 : ntCentre2.fold y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
        C.fold_polar j _ (by change C.A.s0 j ≤ p.1 + C.A.s0 j; linarith)
      rw [ntGam_of_eq ntCentre2 (C.fold_node j), C.fold_node j, nt_tcc_gam hy2 hy2,
        tangentCoordChange_self (mem_extChartAt_source _), tangentCoordChange_self hy2]
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · -- the stabilization points
    obtain ⟨i, hi⟩ := C.hσdisc l
    obtain ⟨p, hp, hpe⟩ := nt_discSet_eq (C.A.ε_pos i).ne' hi
    refine hlift0 _ ?_
    have hσ := C.hσmain l
    rcases hcen : C.A.center i with z₀ | z₀
    · rw [hpe]; exact hmain i z₀ p hcen hp
    · exfalso
      rw [hpe, hcen, g6_discPt_inr] at hσ
      have h1 : ∀ v : NTSph 0, (NTSph.proj sphTree2.k (Sum.inr v : NTSph 1)).1 = 1 :=
        fun v => rfl
      have hm : ntCentre2.main = {0} := rfl
      rw [h1, hm] at hσ
      exact absurd (Finset.mem_singleton.1 hσ) (by decide)

end Transfer

/-! ## 3. The blocks of `ζ` and the point of `E_c` -/

section Point

variable (C : NTChart sphTree2 ntCentre2) {β : ℝ → ℝ}

/-- The section `ζ` vanishes on the discs of the main sphere and near `-e₂` there when
`2 e^{-πR}` is below the distance `δ` of the disc points to `e₂` (`g3t_disc_bound`). -/
def G6Far (R : ℝ) : Prop :=
  ∀ i, ∀ q ∈ closedDisc, 2 * Real.exp (-Real.pi * R) <
    g3tDist (sphTree2.X.discPt (C.A.center i) (C.A.ε i) q)

/-- **Witness**: `G6Far` holds for every `R` beyond some `R₁`. -/
theorem exists_g6Far : ∃ R₁ : ℝ, ∀ R, R₁ ≤ R → G6Far C R := by
  obtain ⟨δ, hδ, hd⟩ := g3t_disc_bound C
  have hπ := Real.pi_pos
  refine ⟨-Real.log (δ / 4) / Real.pi, fun R hR i q hq => lt_of_lt_of_le ?_ (hd i q hq)⟩
  have h2 : -Real.pi * R ≤ Real.log (δ / 4) := by
    rw [div_le_iff₀ hπ] at hR; linarith
  have h3 := Real.exp_le_exp.2 h2
  rw [Real.exp_log (by positivity)] at h3
  linarith

lemma g6_main_disc (hβ : IsCutoff β) {R : ℝ} (hR : G6Far C R) (c : ℂ) (i : Fin C.A.nd)
    (z₀ : S2) (p : ℝ × ℝ) (hcen : C.A.center i = Sum.inl z₀) (hp : p ∈ discD) :
    g6Zeta β R c (sphTree2.X.discPt (C.A.center i) (C.A.ε i) p) = 0 := by
  have hd := hR i p (show p ∈ closedDisc from
    le_of_lt (show p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8 from hp))
  rw [hcen, g6_discPt_inl] at hd ⊢
  exact g6Kp_far hβ (g3t_far_of_dist (le_refl _) hd)

lemma g6_neg_zero (hβ : IsCutoff β) (R : ℝ) (c : ℂ) :
    ∀ᶠ y in 𝓝 (-pt 2 : S2), g6Zeta β R c (Sum.inl y : sphTree2.X.S) = 0 := by
  filter_upwards [(g3_isOpen_far (2 * Real.exp (-Real.pi * R))).mem_nhds
    (Or.inl rfl : (-pt 2 : S2) = -pt 2 ∨ _)] with y hy
  exact g6Kp_far hβ hy

variable (hβ : IsCutoff β)

/-- **The blocks of `ζ = g6Zeta β R c`** at the level `M`. -/
def g6WL (R : ℝ) {c : ℂ} (hc : c ≠ 0) (M : ℕ) : (blocks C.A C.δ C.h0 C.hmono) M :=
  ntSmoothBlocksL sphTree2.chartsOnto (contMDiff_g6Zeta hβ R hc)
    (sphTree2.ntNeckSymmSmooth C.hA) C.δ C.h0 C.hmono M (C.hδ M)

/-- The blocks at the level `0`. -/
abbrev g6W (R : ℝ) {c : ℂ} (hc : c ≠ 0) : (blocks C.A C.δ C.h0 C.hmono) 0 := g6WL C hβ R hc 0

lemma g6W_isRep (R : ℝ) {c : ℂ} (hc : c ≠ 0) :
    IsRep (A := C.A) (g6Zeta β R c) (g6W C hβ R hc) :=
  ntIsRep_smoothBlocksL sphTree2.chartsOnto (contMDiff_g6Zeta hβ R hc)
    (sphTree2.ntNeckSymmSmooth C.hA) C.δ C.h0 C.hmono (C.hδ 0)

/-- **The transfer of `ζ`.** -/
theorem g6_transfer_zeta {R : ℝ} (hR : G6Far C R) {c : ℂ} (hc : c ≠ 0) :
    IsContSection ntCentre2.fold (ntLift ntCentre2 (g6Zeta β R c)) ∧
      IsMatchingSection sphTree2.X (ntLift ntCentre2 (g6Zeta β R c)) ∧
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (ntLift ntCentre2 (g6Zeta β R c)) (g6W C hβ R hc) ∧
      ∀ l, ntLift ntCentre2 (g6Zeta β R c) (C.σ l) = 0 :=
  g6_transfer C (isContSection_of_const (fun _ => rfl) (contMDiff_g6Zeta hβ R hc).continuous)
    (isMatchingSection_g6Zeta R c) (g6W_isRep C hβ R hc)
    (fun i z₀ p hcen hp => g6_main_disc C hβ hR c i z₀ p hcen hp) (g6_neg_zero hβ R c)

/-- **`ζ` gives a point of `E_c`.** -/
theorem g6W_mem {R : ℝ} (hR : G6Far C R) {c : ℂ} (hc : c ≠ 0) : g6W C hβ R hc ∈ ntEu C := by
  obtain ⟨h1, h2, h3, h4⟩ := g6_transfer_zeta C hβ hR hc
  exact (mem_ntEu_iff C).2 ⟨_, h1, h2, h3, h4⟩

/-- **The point `x` of `E_c`** of the section `ζ`. -/
def g6X {R : ℝ} (hR : G6Far C R) {c : ℂ} (hc : c ≠ 0) : (ntEuSc C) 0 :=
  ⟨g6W C hβ R hc, g6W_mem C hβ hR hc⟩

lemma g6X_val {R : ℝ} (hR : G6Far C R) {c : ℂ} (hc : c ≠ 0) :
    (g6X C hβ hR hc).1 = g6W C hβ R hc := rfl

/-- **`x` is a smooth point of `E_c`.** -/
theorem g6X_smooth {R : ℝ} (hR : G6Far C R) {c : ℂ} (hc : c ≠ 0) :
    g6X C hβ hR hc ∈ (ntEuSc C).smooth := by
  refine (ScScale.mem_smooth_iff _).2 fun M => ?_
  refine (ScBanach.ofSubspace_mem_range_toBase_iff (nt_isScSubspace_Eu C)).2
    ⟨g6WL C hβ R hc M, ?_⟩
  exact ntToBase_smoothBlocksL sphTree2.chartsOnto (contMDiff_g6Zeta hβ R hc)
    (sphTree2.ntNeckSymmSmooth C.hA) C.δ C.h0 C.hmono M (C.hδ M) (C.hδ 0)

/-- **The section of `x` is `Γ ζ`.** -/
theorem g6_kEta {R : ℝ} (hR : G6Far C R) {c : ℂ} (hc : c ≠ 0) :
    ntKEta C (g6X C hβ hR hc) = ntLift ntCentre2 (g6Zeta β R c) := by
  obtain ⟨h1, -, h3, -⟩ := g6_transfer_zeta C hβ hR hc
  exact ntKEta_eq C h1 h3

end Point

end GWMemoir
