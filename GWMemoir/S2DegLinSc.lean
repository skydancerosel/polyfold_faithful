import GWMemoir.S2DegLinBlk
import GWMemoir.S2DegSec

/-!
# The section at a smooth centre `u : S² → S²` as an sc-smooth map: Propositions 4.25, 4.23 (2)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), §3.1
(p. 66), Propositions 4.23 (2) (p. 118) and 4.25 (p. 121), on `sphere3`, `Q = S²` with the radial
local addition and an almost complex structure `J`, at a smooth centre `u`, for an atlas of `u`
whose discs lie in the charts of `S²`:

  `f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))`

from `H^{3,δ₀}_c(S², u*TS²)` (`s2SecSc`, the section space `GWMemoir.S2Deg.degSecSc`) to the
fibre of `W` over `u` (`s2FibSc`; for `J = jStd` it is `GWMemoir.S2Deg.degFibSc`).

## The sup bound

The norm of the section space controls the coordinates `c̃_i(place p) = Γ_{u(y) → u(z_i)} η(y)`
on the whole of `KP` (`s2_sup_bound`): a point `y = z_i(p)` lies in the core of a disc `j`, where
`c̃_j` is bounded by `3 ‖v‖`, and `c̃_i = Γ_{u(z_j) → u(z_i)}(u y) c̃_j`, with the coordinate
changes bounded on the compact overlaps.  On the ball of radius `s2Rad` the sections are small
(`s2_small_of_norm_lt`).

## The map

`s2F x = Φ (s2BlkL x)` with a projection `Φ` of the fibre blocks onto the fibre that fixes the
fibre (`GWMemoir.exists_fibreProj`); on the ball `s2BlkL x` already lies in the fibre.

* **`s2F_rep_ball`**, **`s2F_exists_rep_ball`**: on the ball, `s2F` represents `f_u`;
* **`isScSmooth_s2F`**, **`isScSmooth_s2F_ball`**, **`prop_4_25_s2F_ball`**,
  **`prop_4_23_2_s2F_ball`**;
* `s2F_zero`: for `J = jStd` and a holomorphic `u`, `s2F 0 = 0`;
* **`s2_section_memoir`**: the statement in memoir form, for an atlas and glue data that exist.

At `u = id` this is `GWMemoir.S2BlkSup` and `GWMemoir.S2BlkSc`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2DegLin

/-! ## 1. A sup bound for the disc coordinates -/

section Sup

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  (A : SectionAtlas (E := E2) sphere3 u) (hA : DiscsInCharts A)

/-- The overlap of the disc `i` (on `KP`) with the closed disc `j`. -/
def s2Ov (i j : Fin A.nd) : Set sphere3.S :=
  sphere3.discPt (A.center i) (A.ε i) '' KP ∩ sphere3.discPt (A.center j) (A.ε j) '' closedDisc

lemma isCompact_s2Ov (i j : Fin A.nd) : IsCompact (s2Ov A i j) :=
  (isCompact_KP.image (continuous_discPt sphere3_chartsOnto _ _)).inter
    (isCompact_closedDisc.image (continuous_discPt sphere3_chartsOnto _ _))

include hu hA in
lemma s2_exists_tccBound (i j : Fin A.nd) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ s2Ov A i j,
    ‖tangentCoordChange 𝓘(ℝ, E2) (u (A.center j)) (u (A.center i)) (u y)‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_s2Ov A i j).exists_bound_of_continuousOn
    (f := fun y => tangentCoordChange 𝓘(ℝ, E2) (u (A.center j)) (u (A.center i)) (u y))
    (fun y hy => by
      obtain ⟨⟨p, hpK, hp⟩, ⟨q, hqD, hq⟩⟩ := hy
      have hyi : u y ∈ (extChartAt 𝓘(ℝ, E2) (u (A.center i))).source := by
        rw [← hp]; exact hA i p hpK
      have hyj : u y ∈ (extChartAt 𝓘(ℝ, E2) (u (A.center j))).source := by
        rw [← hq]; exact hA j q (closedDisc_sub_KP hqD)
      exact ((continuousAt_tcc hyj hyi).comp hu.continuous.continuousAt).continuousWithinAt)
  exact ⟨max C 0, le_max_right _ _, fun y hy => (hC y hy).trans (le_max_left _ _)⟩

/-- The constant of the sup bound. -/
def s2SupK : ℝ :=
  (∑ i, ∑ j, (s2_exists_tccBound hu A hA i j).choose) * ncLocK E2

lemma s2SupK_nonneg : 0 ≤ s2SupK hu A hA :=
  mul_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    (s2_exists_tccBound hu A hA i j).choose_spec.1) ncLocK_nonneg

variable {A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The sup bound on `KP`**: if `v` represents a continuous section `η` at `u`, then
`‖c̃_i(place p)‖ ≤ K ‖v‖` for every disc `i` and `p ∈ KP`. -/
theorem s2_sup_bound {η : Section E2 sphere3} (hc : IsContSection u η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ KP) :
    ‖s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ s2SupK hu A hA * ‖v‖ := by
  rcases A.cover (sphere3.discPt (A.center i) (A.ε i) p) with ⟨j, q, hq, hyq⟩ | ⟨j, -⟩
  swap
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j
  have hqD : q ∈ discD := mem_discD_of_core hq
  have hk : ∀ k, |crd k (s2C u (A.center j) η (sphere3.place (A.center j) (A.ε j) q))| ≤
      3 * ‖v‖ := by
    intro k
    have h1 := abs_le_of_ae_eq_three (discBlock v j k) isOpen_discD discD_sub
      (continuousOn_discRep A hu.continuous hc j k) (hr.1 j k) q hqD
    have e : discRep A j k η q =
        crd k (s2C u (A.center j) η (sphere3.place (A.center j) (A.ε j) q)) := by
      change discCut q * cU A j k η q = _
      rw [discCut_eq_one hq, one_mul]; rfl
    rw [e] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact (norm_le_pi_norm (v.1) (j, k)).trans (norm_fst_le v)
  have hj : ‖s2C u (A.center j) η (sphere3.place (A.center j) (A.ε j) q)‖ ≤
      ncLocK E2 * ‖v‖ := by
    refine (ncLoc_norm_le_crd _).trans ?_
    rw [ncLocK, mul_comm 3, mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_comm (‖Module.finBasis ℝ E2 k‖)]
    exact mul_le_mul_of_nonneg_right ((hk k).trans (le_of_eq (by ring))) (norm_nonneg _)
  -- the change of chart
  set y := sphere3.discPt (A.center i) (A.ε i) p with hy
  have hyi : u y ∈ (extChartAt 𝓘(ℝ, E2) (u (A.center i))).source := hA i p hp
  have hyj : u y ∈ (extChartAt 𝓘(ℝ, E2) (u (A.center j))).source := by
    rw [hyq]; exact hA j q (discD_sub_KP hqD)
  have hsi : s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p) =
      tangentCoordChange 𝓘(ℝ, E2) (u y) (u (A.center i)) (u y) (η y) := rfl
  have hsj : s2C u (A.center j) η (sphere3.place (A.center j) (A.ε j) q) =
      tangentCoordChange 𝓘(ℝ, E2) (u y) (u (A.center j)) (u y) (η y) := by
    rw [hyq]; rfl
  have hcomp := tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := u y)
    (x := u (A.center j)) (y := u (A.center i)) (z := u y) (v := η y)
    ⟨⟨mem_extChartAt_source _, hyj⟩, hyi⟩
  have he : s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p) =
      tangentCoordChange 𝓘(ℝ, E2) (u (A.center j)) (u (A.center i)) (u y)
        (s2C u (A.center j) η (sphere3.place (A.center j) (A.ε j) q)) := by
    rw [hsi, hsj, hcomp]
  have hov : y ∈ s2Ov A i j :=
    ⟨⟨p, hp, rfl⟩, ⟨q, by simp only [closedDisc, mem_ofPred_eq]; linarith, hyq.symm⟩⟩
  obtain ⟨hM0, hM⟩ := (s2_exists_tccBound hu A hA i j).choose_spec
  have hMle : (s2_exists_tccBound hu A hA i j).choose ≤
      ∑ i, ∑ j, (s2_exists_tccBound hu A hA i j).choose := by
    refine (Finset.single_le_sum (f := fun j => (s2_exists_tccBound hu A hA i j).choose)
      (fun j _ => (s2_exists_tccBound hu A hA i j).choose_spec.1) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, (s2_exists_tccBound hu A hA i j).choose)
      (fun i _ => Finset.sum_nonneg fun j _ => (s2_exists_tccBound hu A hA i j).choose_spec.1)
      (Finset.mem_univ i)
  rw [he]
  refine ((tangentCoordChange 𝓘(ℝ, E2) (u (A.center j)) (u (A.center i))
    (u y)).le_opNorm _).trans ?_
  have hK := ncLocK_nonneg (E := E2)
  calc _ ≤ (s2_exists_tccBound hu A hA i j).choose * (ncLocK E2 * ‖v‖) :=
        mul_le_mul (hM y hov) hj (norm_nonneg _) hM0
    _ ≤ (∑ i, ∑ j, (s2_exists_tccBound hu A hA i j).choose) * (ncLocK E2 * ‖v‖) :=
        mul_le_mul_of_nonneg_right hMle (mul_nonneg hK (norm_nonneg _))
    _ = s2SupK hu A hA * ‖v‖ := by rw [s2SupK, mul_assoc]

/-- The radius of the ball on which the block map represents the section. -/
def s2Rad (J : AlmostComplexStructure E2 S2) : ℝ :=
  (s2BlkEps J hu hA / 2) / (s2SupK hu A hA + 1)

lemma s2Rad_pos (J : AlmostComplexStructure E2 S2) :
    0 < s2Rad hu hA J :=
  div_pos (half_pos (s2BlkEps_pos J hu hA)) (by linarith [s2SupK_nonneg hu A hA])

/-- **Sections in the ball are small in the disc charts**: if `‖v‖ < s2Rad hu hA J` and `v`
represents a continuous `η`, then `‖c̃_i(place p)‖ ≤ ε₀/2` on `KP`. -/
theorem s2_small_of_norm_lt (J : AlmostComplexStructure E2 S2) {η : Section E2 sphere3}
    (hc : IsContSection u η) {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hv : ‖v‖ < s2Rad hu hA J) :
    ∀ i, ∀ p ∈ KP,
      ‖s2C u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ s2BlkEps J hu hA / 2 := by
  intro i p hp
  have hK := s2SupK_nonneg hu A hA
  have hK1 : 0 < s2SupK hu A hA + 1 := by linarith
  have h1 := s2_sup_bound hu hA hc hr i hp
  rw [s2Rad, lt_div_iff₀ hK1] at hv
  refine h1.trans ?_
  nlinarith [norm_nonneg v]



end Sup

section Sc

variable (J : AlmostComplexStructure E2 S2) {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) {A : SectionAtlas (E := E2) sphere3 u}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-! ## 1. The spaces and the projection -/

/-- `H^{3,δ₀}_c(S², u*TS²)` at `u`. -/
abbrev s2SecSc : ScBanach := S2Deg.degSecSc hu hA δ h0 hmono

/-- The fibre of `W` over `u`. -/
abbrev s2FibSc : ScBanach :=
  fibreSc J A δ h0 hmono (formsDense_of_discsInCharts rfl sphere3_chartsOnto hu J A hA δ h0 hmono)

lemma s2Sec_coe_toBase (m : ℕ) (x : (s2SecSc hu hA δ h0 hmono) m) :
    ((s2SecSc hu hA δ h0 hmono).toBase m x).1 = (blocks A δ h0 hmono).toBase m x.1 :=
  ScBanach.ofSubspace_toBase_coe _ m x

lemma s2Fib_coe_toBase (m : ℕ) (x : (s2FibSc J hu hA δ h0 hmono) m) :
    ((s2FibSc J hu hA δ h0 hmono).toBase m x).1 = (fibreBlocks A δ h0 hmono).toBase m x.1 :=
  ScBanach.ofSubspace_toBase_coe _ m x

include hu in
variable (A) in
/-- Without nodes every element of the section space represents a continuous section. -/
lemma s2_sectionSpace_eq : sectionSpace A δ h0 hmono = sectionsSub A δ h0 hmono :=
  sectionSpace_eq_of_nodes_empty hu.continuous rfl A δ h0 hmono

lemma s2_exists_rep (x : (s2SecSc hu hA δ h0 hmono) 0) :
    ∃ η : Section E2 sphere3, IsContSection u η ∧ IsRep η x.1 := by
  have hx : x.1 ∈ sectionsSub A δ h0 hmono := by
    rw [← s2_sectionSpace_eq hu A δ h0 hmono]; exact x.2
  obtain ⟨η, hc, -, hr⟩ := hx
  exact ⟨η, hc, hr⟩

/-- The projection of the fibre blocks onto the fibre (`GWMemoir.exists_fibreProj`). -/
def s2Phi (n : ℕ) : (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (exists_fibreProj rfl sphere3_chartsOnto hu J A hA δ h0 hmono).choose n

lemma toBase_s2Phi (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (s2Phi J hu hA δ h0 hmono n v) =
      s2Phi J hu hA δ h0 hmono 0 ((fibreBlocks A δ h0 hmono).toBase n v) :=
  (exists_fibreProj rfl sphere3_chartsOnto hu J A hA δ h0 hmono).choose_spec.1 n v

lemma s2Phi_mem (w : (fibreBlocks A δ h0 hmono) 0) :
    s2Phi J hu hA δ h0 hmono 0 w ∈ fibreSpace J A δ h0 hmono :=
  (exists_fibreProj rfl sphere3_chartsOnto hu J A hA δ h0 hmono).choose_spec.2.1 w

lemma s2Phi_fix {v : (fibreBlocks A δ h0 hmono) 0} (hv : v ∈ fibreSpace J A δ h0 hmono) :
    s2Phi J hu hA δ h0 hmono 0 v = v :=
  (exists_fibreProj rfl sphere3_chartsOnto hu J A hA δ h0 hmono).choose_spec.2.2 v hv

/-! ## 2. The map -/

/-- Level `n` of the map on the blocks: `Φ ∘ s2BlkL`. -/
def s2FL (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  s2Phi J hu hA δ h0 hmono n (s2BlkL J hu hA G δ h0 hmono n v)

lemma toBase_s2FL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (s2FL J hu hA G δ h0 hmono n v) =
      s2FL J hu hA G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) := by
  rw [s2FL, toBase_s2Phi, toBase_s2BlkL]; rfl

lemma s2FL_mem_level (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    s2FL J hu hA G δ h0 hmono n v ∈
      (fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) n := by
  rw [ScBanach.mem_levelSub, toBase_s2FL]
  exact s2Phi_mem J hu hA δ h0 hmono _

/-- `f_u` on level `n`. -/
def s2Fn (n : ℕ) (x : (s2SecSc hu hA δ h0 hmono) n) : (s2FibSc J hu hA δ h0 hmono) n :=
  ⟨s2FL J hu hA G δ h0 hmono n x.1, s2FL_mem_level J hu hA G δ h0 hmono n x.1⟩

/-- **The section `f_u` at `u`**, from `H^{3,δ₀}_c(S², u*TS²)` to the fibre over `u`. -/
def s2F : (s2SecSc hu hA δ h0 hmono) 0 → (s2FibSc J hu hA δ h0 hmono) 0 :=
  s2Fn J hu hA G δ h0 hmono 0

lemma toBase_s2Fn (n : ℕ) (x : (s2SecSc hu hA δ h0 hmono) n) :
    (s2FibSc J hu hA δ h0 hmono).toBase n (s2Fn J hu hA G δ h0 hmono n x) =
      s2F J hu hA G δ h0 hmono ((s2SecSc hu hA δ h0 hmono).toBase n x) := by
  apply Subtype.ext
  rw [s2Fib_coe_toBase]
  change (fibreBlocks A δ h0 hmono).toBase n (s2FL J hu hA G δ h0 hmono n x.1) =
    s2FL J hu hA G δ h0 hmono 0 ((s2SecSc hu hA δ h0 hmono).toBase n x).1
  rw [toBase_s2FL, s2Sec_coe_toBase]

lemma levelMap_eq_s2F (n : ℕ) (x : (s2SecSc hu hA δ h0 hmono) n) :
    levelMap (s2F J hu hA G δ h0 hmono) n x = s2Fn J hu hA G δ h0 hmono n x :=
  levelMap_eq_of_toBase_eq (toBase_s2Fn J hu hA G δ h0 hmono n x)

/-- **`f_u` maps level `m` to level `m`**: sections of class `(3+m, δ_m)` to forms of class
`(2+m, δ_m)`. -/
theorem mapsTo_level_s2F (m : ℕ) (x : (s2SecSc hu hA δ h0 hmono) m) :
    s2F J hu hA G δ h0 hmono ((s2SecSc hu hA δ h0 hmono).toBase m x) ∈
      range ((s2FibSc J hu hA δ h0 hmono).toBase m) :=
  ⟨s2Fn J hu hA G δ h0 hmono m x, toBase_s2Fn J hu hA G δ h0 hmono m x⟩

theorem contDiff_s2Fn (n : ℕ) : ContDiff ℝ ∞ (s2Fn J hu hA G δ h0 hmono n) := by
  have : CompleteSpace ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) n) :=
    ((fibreBlocks A δ h0 hmono).isClosed_levelSub (isClosed_fibreSpace J A δ h0 hmono)
      n).completeSpace_coe
  refine ncFull_contDiff_infty_of_isometry
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) n).subtypeₗᵢ ?_
  exact ((s2Phi J hu hA δ h0 hmono n).contDiff.comp (contDiff_s2BlkL J hu hA G δ h0 hmono n)).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n).subtypeL.contDiff

/-- **Every level map of `f_u` is `C^∞`.** -/
theorem contDiff_levelMap_s2F (m : ℕ) :
    ContDiff ℝ ∞ (levelMap (s2F J hu hA G δ h0 hmono) m) := by
  rw [funext (levelMap_eq_s2F J hu hA G δ h0 hmono m)]
  exact contDiff_s2Fn J hu hA G δ h0 hmono m

/-- **`s2F` is sc-smooth** on the whole section space. -/
theorem isScSmooth_s2F : IsScSmooth univ (s2F J hu hA G δ h0 hmono) :=
  ncMap_isScSmooth_of (mapsTo_level_s2F J hu hA G δ h0 hmono)
    (contDiff_levelMap_s2F J hu hA G δ h0 hmono)

/-- Proposition 4.25 for `s2F` on the whole section space. -/
theorem prop_4_25_s2F : Prop_4_25 univ (s2F J hu hA G δ h0 hmono) ⊥ ⊤ := by
  have h := ncMap_prop_4_25_shift (s2SecSc hu hA δ h0 hmono).smooth.zero_mem
    (mapsTo_level_s2F J hu hA G δ h0 hmono)
    (contDiff_levelMap_s2F J hu hA G δ h0 hmono)
  have e : ncMap_shift (s2F J hu hA G δ h0 hmono) 0 = s2F J hu hA G δ h0 hmono :=
    funext fun x => by simp only [ncMap_shift, add_zero]
  rwa [e] at h

/-! ## 3. On the ball `s2F` is the memoir's section -/

/-- On the ball, `s2F x` is the block map itself. -/
theorem s2F_eq_ball {x : (s2SecSc hu hA δ h0 hmono) 0} (hx : x ∈ ball 0 (s2Rad hu hA J)) :
    (s2F J hu hA G δ h0 hmono x).1 = s2BlkL J hu hA G δ h0 hmono 0 x.1 := by
  obtain ⟨η, hc, hr⟩ := s2_exists_rep hu hA δ h0 hmono x
  rw [mem_ball, dist_zero_right] at hx
  have hsm := s2_small_of_norm_lt hu hA J hc hr hx
  exact s2Phi_fix J hu hA δ h0 hmono
    (formsSub_le J A δ h0 hmono (s2BlkL_mem_formsSub (hA := hA) (G := G) hc hr hsm))

/-- **On the ball `s2F` represents the memoir's section**: if `‖x‖ < s2Rad hu hA J` and `x`
represents a continuous section `η`, then `s2F x` is the representative of
`f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))`. -/
theorem s2F_rep_ball {η : Section E2 sphere3} (hc : IsContSection u η)
    {x : (s2SecSc hu hA δ h0 hmono) 0} (hx : x ∈ ball 0 (s2Rad hu hA J)) (hr : IsRep η x.1) :
    IsFormRep (s2Fu J u η) (s2F J hu hA G δ h0 hmono x).1 := by
  rw [s2F_eq_ball J hu hA G δ h0 hmono hx]
  have hx' := hx
  rw [mem_ball, dist_zero_right] at hx'
  have hsm := s2_small_of_norm_lt hu hA J hc hr hx'
  exact isFormRep_s2BlkL hc hr fun i p hp => hsm i p (closedDisc_sub_KP hp)

/-- **Every point of the ball represents a section, and `s2F` represents `f_u` of it.** -/
theorem s2F_exists_rep_ball {x : (s2SecSc hu hA δ h0 hmono) 0} (hx : x ∈ ball 0 (s2Rad hu hA J)) :
    ∃ η : Section E2 sphere3, IsContSection u η ∧ IsRep η x.1 ∧
      IsFormRep (s2Fu J u η) (s2F J hu hA G δ h0 hmono x).1 := by
  obtain ⟨η, hc, hr⟩ := s2_exists_rep hu hA δ h0 hmono x
  exact ⟨η, hc, hr, s2F_rep_ball J hu hA G δ h0 hmono hc hx hr⟩

/-- **`f_u` is sc-smooth on the ball.** -/
theorem isScSmooth_s2F_ball : IsScSmooth (ball 0 (s2Rad hu hA J)) (s2F J hu hA G δ h0 hmono) :=
  ncLoc_isScSmooth (mapsTo_level_s2F J hu hA G δ h0 hmono)
    (contDiff_levelMap_s2F J hu hA G δ h0 hmono)
    isOpen_ball

/-- **Memoir Proposition 4.25, p. 121, on the ball** (`A = 0`, `H` the section space). -/
theorem prop_4_25_s2F_ball : Prop_4_25 (ball 0 (s2Rad hu hA J)) (s2F J hu hA G δ h0 hmono) ⊥ ⊤ :=
  ncLoc_prop_4_25 (mapsTo_level_s2F J hu hA G δ h0 hmono)
    (contDiff_levelMap_s2F J hu hA G δ h0 hmono)
    isOpen_ball (prop_4_25_s2F J hu hA G δ h0 hmono)

/-- **Bullet (2) of Proposition 4.23, p. 118, on the ball**: `η ↦ f_u(a + η)` is `C¹` on every
level (indeed `C^∞`). -/
theorem prop_4_23_2_s2F_ball : ∀ m : ℕ, ∃ r > 0, ∀ a : (s2SecSc hu hA δ h0 hmono) m,
    (s2SecSc hu hA δ h0 hmono).toBase m a ∈ (⊥ : Submodule ℝ ((s2SecSc hu hA δ h0 hmono) 0)) →
    ‖(s2SecSc hu hA δ h0 hmono).toBase m a‖ < r →
    ContDiffOn ℝ 1 (fun η : (s2SecSc hu hA δ h0 hmono).levelSub ⊤ m =>
      levelMap (s2F J hu hA G δ h0 hmono) m (a + η))
      {η | a + (η : (s2SecSc hu hA δ h0 hmono) m) ∈
        (s2SecSc hu hA δ h0 hmono).lvlSet (ball 0 (s2Rad hu hA J)) m} :=
  ncLoc_prop_4_23_2 (contDiff_levelMap_s2F J hu hA G δ h0 hmono)

/-- **A holomorphic centre is a zero**: if `∂̄_{jStd} u = 0`, then `s2F 0 = 0` for `J = jStd`. -/
theorem s2F_zero (hz : sphere3.dbar jStd u = 0) : s2F jStd hu hA G δ h0 hmono 0 = 0 := by
  have h0b : (0 : (s2SecSc hu hA δ h0 hmono) 0) ∈ ball 0 (s2Rad hu hA jStd) :=
    mem_ball_self (s2Rad_pos hu hA jStd)
  have h := s2F_rep_ball jStd hu hA G δ h0 hmono (η := 0) isContSection_zero h0b isRep_zero
  rw [s2Fu_zero, hz] at h
  apply Subtype.ext
  exact h.unique (isFormRep_zero (A := A))

/-! ## 4. The statement in memoir form -/

/-- **The section at `u` on `S²`, memoir (4.2) with Propositions 4.25 and 4.23 (2)**: for
every almost complex structure `J` of `S²` there are an atlas at `u` with discs in the charts
and glue data such that, for every weight sequence, on a ball of `H^{3,δ₀}_c(S², u*TS²)`:
every point represents a continuous section `η` and the map takes it to the representative of
`f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))` in the fibre over `u`; the map is sc-smooth and satisfies
Proposition 4.25 and bullet (2) of Proposition 4.23 there. -/
theorem s2_section_memoir (J : AlmostComplexStructure E2 S2) :
    ∃ (A : SectionAtlas (E := E2) sphere3 u) (hA : DiscsInCharts A) (_ : GlueData A),
      ∃ r > 0, ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ),
        ∃ F : (s2SecSc hu hA δ h0 hmono) 0 → (s2FibSc J hu hA δ h0 hmono) 0,
          (∀ x ∈ ball (0 : (s2SecSc hu hA δ h0 hmono) 0) r, ∃ η : Section E2 sphere3,
            IsContSection u η ∧ IsRep η x.1 ∧ IsFormRep (s2Fu J u η) (F x).1) ∧
          IsScSmooth (ball 0 r) F ∧ Prop_4_25 (ball 0 r) F ⊥ ⊤ ∧
          ∀ m : ℕ, ∃ r' > 0, ∀ a : (s2SecSc hu hA δ h0 hmono) m,
            (s2SecSc hu hA δ h0 hmono).toBase m a ∈
              (⊥ : Submodule ℝ ((s2SecSc hu hA δ h0 hmono) 0)) →
            ‖(s2SecSc hu hA δ h0 hmono).toBase m a‖ < r' →
            ContDiffOn ℝ 1 (fun η : (s2SecSc hu hA δ h0 hmono).levelSub ⊤ m =>
              levelMap F m (a + η))
              {η | a + (η : (s2SecSc hu hA δ h0 hmono) m) ∈
                (s2SecSc hu hA δ h0 hmono).lvlSet (ball 0 r) m} := by
  obtain ⟨A, hA⟩ := exists_sectionAtlas_discsInCharts (E := E2) sphere3 u hu.continuous rfl
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  refine ⟨A, hA, G, s2Rad hu hA J, s2Rad_pos hu hA J, fun δ h0 hmono =>
    ⟨s2F J hu hA G δ h0 hmono, fun x hx => s2F_exists_rep_ball J hu hA G δ h0 hmono hx,
      isScSmooth_s2F_ball J hu hA G δ h0 hmono, prop_4_25_s2F_ball J hu hA G δ h0 hmono,
      prop_4_23_2_s2F_ball J hu hA G δ h0 hmono⟩⟩


end Sc

end S2DegLin

end GWMemoir
