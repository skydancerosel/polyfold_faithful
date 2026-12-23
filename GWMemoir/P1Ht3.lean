import GWMemoir.P1Ht2
import GWMemoir.P1OrjL2
import GWMemoir.P1BunT33
import GWMemoir.Torus4GlobK6

/-!
# The twist term over one sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 49–52), Theorem 5.7
(p. 164) and §4.3 (pp. 83–84), for genus `0`, `Q = ℙ¹ = S²`.

For a smooth family `c : S² → {Möbius maps}` and a smooth map `u : S² → S²`, the term
`s_c(η) = Γ(u, η)⁻¹ z_c(·, ex(u, η))` of `GWMemoir.P1Ht1` is of order zero.

* `P1hoLvl.cod`: a map of order zero with values in a closed subspace of the target;
* **`p1ht_exists_side`**: `η ↦ s_c(η)` along `u`, over an atlas of `u`;
* `p1htG`: the same term in the coordinates of `T_{e₂}S²`, where `u(y)` lies in the chart at `e₂`:
  `ζ ↦ κ(y) Γ_{u(y) → e₂} s_c(Γ_{e₂ → u} ζ)(y)`; **`p1ht_exists_flat`**: it is of order zero over
  an atlas of the constant map `e₂`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Maps with values in a closed subspace -/

/-- **A map of order zero with values in a closed subspace.** -/
theorem P1hoLvl.cod {E F : ScBanach} {s : E 0 → F 0} (hs : P1hoLvl (E := E) (F := F) univ s)
    {B : Submodule ℝ (F 0)} (hB : F.IsScSubspace B) (hm : ∀ x, s x ∈ B) :
    P1hoLvl (E := E) (F := F.ofSubspace hB) univ
      (fun x => (⟨s x, hm x⟩ : (F.ofSubspace hB) 0)) := by
  intro m
  obtain ⟨S, hS, hSb⟩ := hs m
  have hu : E.lvlSet univ m = univ := eq_univ_of_forall fun x => mem_univ _
  have hmem : ∀ x, S x ∈ F.levelSub B (m + 1) := fun x => by
    change F.toBase (m + 1) (S x) ∈ B
    rw [hSb x (hu ▸ mem_univ x)]
    exact hm _
  have : CompleteSpace (F.levelSub B (m + 1)) :=
    (F.isClosed_levelSub hB.isClosed (m + 1)).completeSpace_coe
  refine ⟨fun x => (⟨S x, hmem x⟩ : F.levelSub B (m + 1)), ?_, fun x hx => ?_⟩
  · rw [hu, contDiffOn_univ] at hS
    exact (ncFull_contDiff_infty_of_isometry (φ := fun x => (⟨S x, hmem x⟩ : F.levelSub B (m + 1)))
      (F.levelSub B (m + 1)).subtypeₗᵢ hS).contDiffOn
  · refine Subtype.ext ?_
    exact (F.ofSubspace_toBase_coe hB _ _).trans (hSb x hx)

/-! ## 2. The term along `u` -/

section Side

variable {u : S2 → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) {c : S2 → p1Conf3} (hc : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c)

include hc in
/-- `p1htF` of the coefficient of `s_c` is `Tι ∘ s_c`. -/
lemma p1ht_ret_F (u : S2 → S2) (η : Section E2 sphere3) :
    p1bvMl (fun y => retrD (u y)) (p1htF (p1htN c) u η) =
      p1htS (X := sphere3) p1NLoc c u η := by
  funext y
  refine ContinuousLinearMap.ext fun v => ?_
  refine (congrArg (retrD (u y)) (p1htN_eq hc u η y v)).trans ?_
  exact retrD_incD (u y) _

include hu hA hc in
/-- **The term `s_c` along `u` is of order zero.** -/
theorem p1ht_exists_side :
    ∃ s : (blocks A δ h0 hmono) 0 → (fibreBlocks A δ h0 hmono) 0,
      P1hoLvl (E := blocks A δ h0 hmono) (F := fibreBlocks A δ h0 hmono) univ s ∧
      ∀ (η : Section E2 sphere3) (v : (blocks A δ h0 hmono) 0), IsRep η v →
        IsFormRep (A := A) (p1htS (X := sphere3) p1NLoc c u η) (s v) := by
  obtain ⟨s, hs, hsr⟩ := p1ht_exists_sup hu hA δ h0 hmono (N := p1htN c)
    (fun y x w => p1htN_smooth hc y x w)
  obtain ⟨As, -⟩ := p1brc14_exists_atlas
  obtain ⟨T, hT⟩ := p1bv_exists_transfer (p1nsCst E3 A) δ h0 hmono (p1nsCst E3 As) δ h0 hmono
  obtain ⟨R, hR⟩ := p1oll_ret_op hu A hA δ h0 hmono As δ h0 hmono
  refine ⟨fun v => (R.comp T) 0 (s v), hs.comp_op (ScOperator.id _) (R.comp T),
    fun η v hr => ?_⟩
  rw [← p1ht_ret_F hc u η]
  exact hR _ _ (hT _ _ (hsr η v hr))

end Side

/-! ## 3. The term in the coordinates of `T_{e₂}S²` -/

section Flat

local notation "e2" => (pt 2 : S2)

/-- **The term `κ Γ_{u → e₂} s_c(Γ_{e₂ → u} ζ)`.** -/
def p1htG (κ : S2 → ℝ) (c : S2 → p1Conf3) (u : S2 → S2) (ζ : Section E2 sphere3) :
    Form E2 sphere3 := fun y : S2 =>
  κ y • (tangentCoordChange 𝓘(ℝ, E2) (u y) e2 (u y)).comp
    (p1htS (X := sphere3) p1NLoc c u
      (fun y' : S2 => tangentCoordChange 𝓘(ℝ, E2) e2 (u y') (u y') (ζ y')) y)

/-- The coefficient of this term. -/
def p1htGN (κ : S2 → ℝ) (c : S2 → p1Conf3) (u : S2 → S2) (r : E3 × E3 × E3) : E3 →L[ℝ] E2 :=
  κ (retr r.1) • (fderiv ℝ (p1bt9fR e2) (u (retr r.1) : E3)).comp
    (p1htN c (r.1, ((u (retr r.1) : S2) : E3),
      fderiv ℝ (s2Inc e2) (extChartAt 𝓘(ℝ, E2) e2 (u (retr r.1))) (retrD e2 r.2.2)))

variable {κ : S2 → ℝ} (hκ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ κ)
  {u : S2 → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  (hs : ∀ y ∈ tsupport κ, u y ∈ (extChartAt 𝓘(ℝ, E2) e2).source)
  {c : S2 → p1Conf3} (hc : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c)

include hκ hu hs hc in
/-- The coefficient is smooth. -/
theorem p1htGN_smooth : P1htSm (p1htGN κ c u) := by
  intro y x w
  have hr : ContMDiffAt 𝓘(ℝ, E3 × E3 × E3) 𝓘(ℝ, E2) ∞ (fun r : E3 × E3 × E3 => retr r.1)
      ((y : E3), (x : E3), w) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E3)) (g := retr) ((y : E3), (x : E3), w) (contMDiffAt_retr y)
      contDiff_fst.contMDiff.contMDiffAt
  by_cases hy : y ∈ tsupport κ
  · have hsy := hs y hy
    have h1 : ContDiffAt ℝ ∞ (fun r : E3 × E3 × E3 => κ (retr r.1)) ((y : E3), (x : E3), w) :=
      contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) ((y : E3), (x : E3), w)
        (hκ _) hr)
    have h2 : ContMDiffAt 𝓘(ℝ, E3 × E3 × E3) 𝓘(ℝ, E2) ∞ (fun r : E3 × E3 × E3 => u (retr r.1))
        ((y : E3), (x : E3), w) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) ((y : E3), (x : E3), w) (hu _) hr
    have h3 : ContDiffAt ℝ ∞ (fun r : E3 × E3 × E3 => ((u (retr r.1) : S2) : E3))
        ((y : E3), (x : E3), w) :=
      contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) ((y : E3), (x : E3), w)
        ((contMDiff_coe_sphere (m := ∞) (n := 2)) _) h2)
    have h4 : ContDiffAt ℝ ∞ (fun r : E3 × E3 × E3 => fderiv ℝ (p1bt9fR e2) (u (retr r.1) : E3))
        ((y : E3), (x : E3), w) := by
      refine ContDiffAt.comp (g := fderiv ℝ (p1bt9fR e2)) _ ?_ h3
      have h := p1bt9_contDiffAt_fR e2 (u (retr (y : E3))) (by rw [retr_coe]; exact hsy)
      exact h.fderiv_right (m := ∞) (by simp)
    have h5 : ContDiffAt ℝ ∞ (fun r : E3 × E3 × E3 => extChartAt 𝓘(ℝ, E2) e2 (u (retr r.1)))
        ((y : E3), (x : E3), w) := by
      refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓘(ℝ, E2))
        ((y : E3), (x : E3), w) ?_ h2)
      exact contMDiffAt_extChartAt' (by
        rw [← extChartAt_source 𝓘(ℝ, E2), retr_coe]; exact hsy)
    have h6 : ContDiffAt ℝ ∞ (fun r : E3 × E3 × E3 =>
        fderiv ℝ (s2Inc e2) (extChartAt 𝓘(ℝ, E2) e2 (u (retr r.1))) (retrD e2 r.2.2))
        ((y : E3), (x : E3), w) := by
      refine ContDiffAt.clm_apply ?_ ?_
      · exact ContDiffAt.comp (g := fderiv ℝ (s2Inc e2)) _
          (((contDiff_s2Inc e2).fderiv_right (m := ∞) (by simp)).contDiffAt) h5
      · exact ((retrD e2 : E3 →L[ℝ] E2).contDiff.comp
          (contDiff_snd.comp contDiff_snd)).contDiffAt
    have h7 : ContDiffAt ℝ ∞ (fun r : E3 × E3 × E3 => p1htN c (r.1, ((u (retr r.1) : S2) : E3),
        fderiv ℝ (s2Inc e2) (extChartAt 𝓘(ℝ, E2) e2 (u (retr r.1))) (retrD e2 r.2.2)))
        ((y : E3), (x : E3), w) :=
      ContDiffAt.comp (g := p1htN c) (f := fun r : E3 × E3 × E3 => (r.1, ((u (retr r.1) : S2) : E3),
        fderiv ℝ (s2Inc e2) (extChartAt 𝓘(ℝ, E2) e2 (u (retr r.1))) (retrD e2 r.2.2))) _
        (p1htN_smooth hc y _ _) (contDiffAt_fst.prodMk (h3.prodMk h6))
    exact h1.smul (h4.clm_comp h7)
  · refine (contDiffAt_const (c := (0 : E3 →L[ℝ] E2))).congr_of_eventuallyEq ?_
    have h1 : κ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy
    have h2 : Tendsto (fun r : E3 × E3 × E3 => retr r.1) (𝓝 ((y : E3), (x : E3), w)) (𝓝 y) := by
      have h := hr.continuousAt.tendsto
      rwa [show retr ((y : E3), (x : E3), w).1 = y from retr_coe y] at h
    filter_upwards [h2.eventually h1] with r hr'
    rw [p1htGN, hr', Pi.zero_apply, zero_smul]

include hs hc in
/-- The coefficient gives the term. -/
theorem p1htF_GN (ζ : Section E2 sphere3) :
    p1htF (p1htGN κ c u) (fun _ => e2) ζ = p1htG κ c u ζ := by
  refine funext fun y : S2 => ContinuousLinearMap.ext fun v => ?_
  by_cases hy : κ y = 0
  · change κ (retr (y : E3)) • (_ : E2) = κ y • (_ : E2)
    rw [retr_coe, hy, zero_smul, zero_smul]
  have hsy := hs y (subset_tsupport κ hy)
  set ζ' : Section E2 sphere3 := fun y' : S2 =>
    tangentCoordChange 𝓘(ℝ, E2) e2 (u y') (u y') (ζ y') with hζ'
  have e : fderiv ℝ (s2Inc e2) (extChartAt 𝓘(ℝ, E2) e2 (u y)) (ζ y) = incD (u y) (ζ' y) := by
    rw [p1ns_incD_chart e2 (u y) hsy]
    exact congrArg _ (s2_tcc_inv' e2 (u y) hsy (ζ y)).symm
  change κ (retr (y : E3)) • fderiv ℝ (p1bt9fR e2) (u (retr (y : E3)) : E3)
    (p1htN c ((y : E3), ((u (retr (y : E3)) : S2) : E3),
      fderiv ℝ (s2Inc e2) (extChartAt 𝓘(ℝ, E2) e2 (u (retr (y : E3))))
        (retrD e2 (incD e2 (ζ y)))) (incD y v)) = κ y • (_ : E2)
  rw [retr_coe, retrD_incD, e]
  refine congrArg (fun z : E2 => κ y • z) ?_
  refine (congrArg (fderiv ℝ (p1bt9fR e2) (u y : E3)) (p1htN_eq hc u ζ' y v)).trans ?_
  refine (p1bt9_fderiv_fR e2 (u y) hsy _).trans ?_
  exact congrArg _ (retrD_incD (u y) _)

include hκ hu hs hc in
/-- **The term in the coordinates of `T_{e₂}S²` is of order zero.** -/
theorem p1ht_exists_flat (As : SectionAtlas (E := E2) sphere3 (fun _ => e2)) (δ : ℕ → ℝ)
    (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ∃ s : (blocks As δ h0 hmono) 0 → (fibreBlocks (p1nsCst E2 As) δ h0 hmono) 0,
      P1hoLvl (E := blocks As δ h0 hmono) (F := fibreBlocks (p1nsCst E2 As) δ h0 hmono) univ s ∧
      ∀ (ζ : Section E2 sphere3) (v : (blocks As δ h0 hmono) 0), IsRep ζ v →
        IsFormRep (A := p1nsCst E2 As) (p1htG κ c u ζ) (s v) := by
  obtain ⟨s, h1, h2⟩ := p1ht_exists_sup (u := fun _ => e2) contMDiff_const (A := As)
    (fun _ _ _ => mem_extChartAt_source _) δ h0 hmono (N := p1htGN κ c u)
    (p1htGN_smooth hκ hu hs hc)
  refine ⟨s, h1, fun ζ v hr => ?_⟩
  rw [← p1htF_GN hs hc ζ]
  exact h2 ζ v hr

end Flat

end GWMemoir
