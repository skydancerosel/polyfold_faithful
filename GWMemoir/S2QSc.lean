import GWMemoir.S2QBlk
import GWMemoir.S2DegLinSc

/-!
# The section at a smooth centre `u : S² → Q` as an sc-smooth map: Propositions 4.25, 4.23 (2)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), §3.1
(p. 66), Propositions 4.23 (2) (p. 118) and 4.25 (p. 121), on `sphere3`, a finite-dimensional
target manifold `Q` (not necessarily covered by one chart) with a local addition `L` and an almost
complex structure `J`, at a smooth centre `u : S² → Q`, for an atlas of `u` whose discs lie in the
charts of `Q`:

  `f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))`

from `H^{3,δ₀}_c(S², u*TQ)` (`qSecSc`) to the fibre of `W` over `u` (`qFibSc`).

## The sup bound

The norm of the section space controls the coordinates `c̃_i(place p) = Γ_{u(y) → u(z_i)} η(y)`
on the whole of `KP` (`q_sup_bound`): a point `y = z_i(p)` lies in the core of a disc `j`, where
`c̃_j` is bounded by `3 ‖v‖`, and `c̃_i = Γ_{u(z_j) → u(z_i)}(u y) c̃_j`, with the coordinate
changes of `Q` bounded on the compact overlaps.  On the ball of radius `qRad` the sections are
small (`q_small_of_norm_lt`).

## The map

`qF x = Φ (qBlkL x)` with a projection `Φ` of the fibre blocks onto the fibre that is the
identity on the fibre (`GWMemoir.exists_fibreProj`); on the ball `qBlkL x` already lies in the
fibre.

* **`qF_rep_ball`**, **`qF_exists_rep_ball`**: on the ball, `qF` represents `f_u`;
* **`isScSmooth_qF`**, **`isScSmooth_qF_ball`**, **`prop_4_25_qF_ball`**,
  **`prop_4_23_2_qF_ball`**;
* `qF_zero`: for a `J`-holomorphic `u`, `qF 0 = 0`;
* **`q_section_memoir`**: the statement in memoir form, for an atlas and glue data that exist.

For `Q = S²` with the radial local addition this is `GWMemoir.S2DegLinSc`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace S2Q

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. A sup bound for the disc coordinates -/

section Sup

variable {u : sphere3.S → Q} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
  (A : SectionAtlas (E := E) sphere3 u) (hA : DiscsInCharts A)

/-- The overlap of the disc `i` (on `KP`) with the closed disc `j`. -/
def qOv (i j : Fin A.nd) : Set sphere3.S :=
  sphere3.discPt (A.center i) (A.ε i) '' KP ∩ sphere3.discPt (A.center j) (A.ε j) '' closedDisc

lemma isCompact_qOv (i j : Fin A.nd) : IsCompact (qOv A i j) :=
  (isCompact_KP.image (continuous_discPt sphere3_chartsOnto _ _)).inter
    (isCompact_closedDisc.image (continuous_discPt sphere3_chartsOnto _ _))

include hu hA in
lemma q_exists_tccBound (i j : Fin A.nd) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ qOv A i j,
    ‖tangentCoordChange 𝓘(ℝ, E) (u (A.center j)) (u (A.center i)) (u y)‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_qOv A i j).exists_bound_of_continuousOn
    (f := fun y => tangentCoordChange 𝓘(ℝ, E) (u (A.center j)) (u (A.center i)) (u y))
    (fun y hy => by
      obtain ⟨⟨p, hpK, hp⟩, ⟨q, hqD, hq⟩⟩ := hy
      have hyi : u y ∈ (extChartAt 𝓘(ℝ, E) (u (A.center i))).source := by
        rw [← hp]; exact hA i p hpK
      have hyj : u y ∈ (extChartAt 𝓘(ℝ, E) (u (A.center j))).source := by
        rw [← hq]; exact hA j q (closedDisc_sub_KP hqD)
      exact ((continuousAt_tcc hyj hyi).comp hu.continuous.continuousAt).continuousWithinAt)
  exact ⟨max C 0, le_max_right _ _, fun y hy => (hC y hy).trans (le_max_left _ _)⟩

/-- The constant of the sup bound. -/
def qSupK : ℝ :=
  (∑ i, ∑ j, (q_exists_tccBound hu A hA i j).choose) * ncLocK E

lemma qSupK_nonneg : 0 ≤ qSupK hu A hA :=
  mul_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    (q_exists_tccBound hu A hA i j).choose_spec.1) ncLocK_nonneg

variable {A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The sup bound on `KP`**: if `v` represents a continuous section `η` at `u`, then
`‖c̃_i(place p)‖ ≤ K ‖v‖` for every disc `i` and `p ∈ KP`. -/
theorem q_sup_bound {η : Section E sphere3} (hc : IsContSection u η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) (i : Fin A.nd) {p : ℝ × ℝ} (hp : p ∈ KP) :
    ‖qC u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ qSupK hu A hA * ‖v‖ := by
  rcases A.cover (sphere3.discPt (A.center i) (A.ε i) p) with ⟨j, q, hq, hyq⟩ | ⟨j, -⟩
  swap
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j
  have hqD : q ∈ discD := mem_discD_of_core hq
  have hk : ∀ k, |crd k (qC u (A.center j) η (sphere3.place (A.center j) (A.ε j) q))| ≤
      3 * ‖v‖ := by
    intro k
    have h1 := abs_le_of_ae_eq_three (discBlock v j k) isOpen_discD discD_sub
      (continuousOn_discRep A hu.continuous hc j k) (hr.1 j k) q hqD
    have e : discRep A j k η q =
        crd k (qC u (A.center j) η (sphere3.place (A.center j) (A.ε j) q)) := by
      change discCut q * cU A j k η q = _
      rw [discCut_eq_one hq, one_mul]; rfl
    rw [e] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact (norm_le_pi_norm (v.1) (j, k)).trans (norm_fst_le v)
  have hj : ‖qC u (A.center j) η (sphere3.place (A.center j) (A.ε j) q)‖ ≤
      ncLocK E * ‖v‖ := by
    refine (ncLoc_norm_le_crd _).trans ?_
    rw [ncLocK, mul_comm 3, mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_comm (‖Module.finBasis ℝ E k‖)]
    exact mul_le_mul_of_nonneg_right ((hk k).trans (le_of_eq (by ring))) (norm_nonneg _)
  -- the change of chart
  set y := sphere3.discPt (A.center i) (A.ε i) p with hy
  have hyi : u y ∈ (extChartAt 𝓘(ℝ, E) (u (A.center i))).source := hA i p hp
  have hyj : u y ∈ (extChartAt 𝓘(ℝ, E) (u (A.center j))).source := by
    rw [hyq]; exact hA j q (discD_sub_KP hqD)
  have hsi : qC u (A.center i) η (sphere3.place (A.center i) (A.ε i) p) =
      tangentCoordChange 𝓘(ℝ, E) (u y) (u (A.center i)) (u y) (η y) := rfl
  have hsj : qC u (A.center j) η (sphere3.place (A.center j) (A.ε j) q) =
      tangentCoordChange 𝓘(ℝ, E) (u y) (u (A.center j)) (u y) (η y) := by
    rw [hyq]; rfl
  have hcomp := tangentCoordChange_comp (I := 𝓘(ℝ, E)) (w := u y)
    (x := u (A.center j)) (y := u (A.center i)) (z := u y) (v := η y)
    ⟨⟨mem_extChartAt_source _, hyj⟩, hyi⟩
  have he : qC u (A.center i) η (sphere3.place (A.center i) (A.ε i) p) =
      tangentCoordChange 𝓘(ℝ, E) (u (A.center j)) (u (A.center i)) (u y)
        (qC u (A.center j) η (sphere3.place (A.center j) (A.ε j) q)) := by
    rw [hsi, hsj, hcomp]
  have hov : y ∈ qOv A i j :=
    ⟨⟨p, hp, rfl⟩, ⟨q, by simp only [closedDisc, mem_ofPred_eq]; linarith, hyq.symm⟩⟩
  obtain ⟨hM0, hM⟩ := (q_exists_tccBound hu A hA i j).choose_spec
  have hMle : (q_exists_tccBound hu A hA i j).choose ≤
      ∑ i, ∑ j, (q_exists_tccBound hu A hA i j).choose := by
    refine (Finset.single_le_sum (f := fun j => (q_exists_tccBound hu A hA i j).choose)
      (fun j _ => (q_exists_tccBound hu A hA i j).choose_spec.1) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, (q_exists_tccBound hu A hA i j).choose)
      (fun i _ => Finset.sum_nonneg fun j _ => (q_exists_tccBound hu A hA i j).choose_spec.1)
      (Finset.mem_univ i)
  rw [he]
  refine ((tangentCoordChange 𝓘(ℝ, E) (u (A.center j)) (u (A.center i))
    (u y)).le_opNorm _).trans ?_
  have hK := ncLocK_nonneg (E := E)
  calc _ ≤ (q_exists_tccBound hu A hA i j).choose * (ncLocK E * ‖v‖) :=
        mul_le_mul (hM y hov) hj (norm_nonneg _) hM0
    _ ≤ (∑ i, ∑ j, (q_exists_tccBound hu A hA i j).choose) * (ncLocK E * ‖v‖) :=
        mul_le_mul_of_nonneg_right hMle (mul_nonneg hK (norm_nonneg _))
    _ = qSupK hu A hA * ‖v‖ := by rw [qSupK, mul_assoc]

/-- The radius of the ball on which the block map represents the section. -/
def qRad (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) : ℝ :=
  (qBlkEps J L hu hA / 2) / (qSupK hu A hA + 1)

lemma qRad_pos (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) :
    0 < qRad hu hA J L :=
  div_pos (half_pos (qBlkEps_pos J L hu hA)) (by linarith [qSupK_nonneg hu A hA])

/-- **Sections in the ball are small in the disc charts**: if `‖v‖ < qRad hu hA J L` and `v`
represents a continuous `η`, then `‖c̃_i(place p)‖ ≤ ε₀/2` on `KP`. -/
theorem q_small_of_norm_lt (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)
    {η : Section E sphere3}
    (hc : IsContSection u η) {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hv : ‖v‖ < qRad hu hA J L) :
    ∀ i, ∀ p ∈ KP,
      ‖qC u (A.center i) η (sphere3.place (A.center i) (A.ε i) p)‖ ≤ qBlkEps J L hu hA / 2 := by
  intro i p hp
  have hK := qSupK_nonneg hu A hA
  have hK1 : 0 < qSupK hu A hA + 1 := by linarith
  have h1 := q_sup_bound hu hA hc hr i hp
  rw [qRad, lt_div_iff₀ hK1] at hv
  refine h1.trans ?_
  nlinarith [norm_nonneg v]



end Sup

section Sc

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) {u : sphere3.S → Q}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {A : SectionAtlas (E := E) sphere3 u}
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-! ## 1. The spaces and the projection -/

/-- `H^{3,δ₀}_c(S², u*TQ)` at `u`. -/
abbrev qSecSc : ScBanach :=
  sectionSc A δ h0 hmono (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto hu A hA δ h0 hmono)

/-- The fibre of `W` over `u`. -/
abbrev qFibSc : ScBanach :=
  fibreSc J A δ h0 hmono (formsDense_of_discsInCharts rfl sphere3_chartsOnto hu J A hA δ h0 hmono)

lemma qSec_coe_toBase (m : ℕ) (x : (qSecSc hu hA δ h0 hmono) m) :
    ((qSecSc hu hA δ h0 hmono).toBase m x).1 = (blocks A δ h0 hmono).toBase m x.1 :=
  ScBanach.ofSubspace_toBase_coe _ m x

lemma qFib_coe_toBase (m : ℕ) (x : (qFibSc J hu hA δ h0 hmono) m) :
    ((qFibSc J hu hA δ h0 hmono).toBase m x).1 = (fibreBlocks A δ h0 hmono).toBase m x.1 :=
  ScBanach.ofSubspace_toBase_coe _ m x

include hu in
variable (A) in
/-- Without nodes every element of the section space represents a continuous section. -/
lemma q_sectionSpace_eq : sectionSpace A δ h0 hmono = sectionsSub A δ h0 hmono :=
  sectionSpace_eq_of_nodes_empty hu.continuous rfl A δ h0 hmono

lemma q_exists_rep (x : (qSecSc hu hA δ h0 hmono) 0) :
    ∃ η : Section E sphere3, IsContSection u η ∧ IsRep η x.1 := by
  have hx : x.1 ∈ sectionsSub A δ h0 hmono := by
    rw [← q_sectionSpace_eq hu A δ h0 hmono]; exact x.2
  obtain ⟨η, hc, -, hr⟩ := hx
  exact ⟨η, hc, hr⟩

/-- The projection of the fibre blocks onto the fibre (`GWMemoir.exists_fibreProj`). -/
def qPhi (n : ℕ) : (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
  (exists_fibreProj rfl sphere3_chartsOnto hu J A hA δ h0 hmono).choose n

lemma toBase_qPhi (n : ℕ) (v : (fibreBlocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (qPhi J hu hA δ h0 hmono n v) =
      qPhi J hu hA δ h0 hmono 0 ((fibreBlocks A δ h0 hmono).toBase n v) :=
  (exists_fibreProj rfl sphere3_chartsOnto hu J A hA δ h0 hmono).choose_spec.1 n v

lemma qPhi_mem (w : (fibreBlocks A δ h0 hmono) 0) :
    qPhi J hu hA δ h0 hmono 0 w ∈ fibreSpace J A δ h0 hmono :=
  (exists_fibreProj rfl sphere3_chartsOnto hu J A hA δ h0 hmono).choose_spec.2.1 w

lemma qPhi_of_mem {v : (fibreBlocks A δ h0 hmono) 0} (hv : v ∈ fibreSpace J A δ h0 hmono) :
    qPhi J hu hA δ h0 hmono 0 v = v :=
  (exists_fibreProj rfl sphere3_chartsOnto hu J A hA δ h0 hmono).choose_spec.2.2 v hv

/-! ## 2. The map -/

/-- Level `n` of the map on the blocks: `Φ ∘ qBlkL`. -/
def qFL (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  qPhi J hu hA δ h0 hmono n (qBlkL J L hu hA G δ h0 hmono n v)

lemma toBase_qFL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase n (qFL J L hu hA G δ h0 hmono n v) =
      qFL J L hu hA G δ h0 hmono 0 ((blocks A δ h0 hmono).toBase n v) := by
  rw [qFL, toBase_qPhi, toBase_qBlkL]; rfl

lemma qFL_mem_level (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    qFL J L hu hA G δ h0 hmono n v ∈
      (fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) n := by
  rw [ScBanach.mem_levelSub, toBase_qFL]
  exact qPhi_mem J hu hA δ h0 hmono _

/-- `f_u` on level `n`. -/
def qFn (n : ℕ) (x : (qSecSc hu hA δ h0 hmono) n) : (qFibSc J hu hA δ h0 hmono) n :=
  ⟨qFL J L hu hA G δ h0 hmono n x.1, qFL_mem_level J L hu hA G δ h0 hmono n x.1⟩

/-- **The section `f_u` at `u`**, from `H^{3,δ₀}_c(S², u*TQ)` to the fibre over `u`. -/
def qF : (qSecSc hu hA δ h0 hmono) 0 → (qFibSc J hu hA δ h0 hmono) 0 :=
  qFn J L hu hA G δ h0 hmono 0

lemma toBase_qFn (n : ℕ) (x : (qSecSc hu hA δ h0 hmono) n) :
    (qFibSc J hu hA δ h0 hmono).toBase n (qFn J L hu hA G δ h0 hmono n x) =
      qF J L hu hA G δ h0 hmono ((qSecSc hu hA δ h0 hmono).toBase n x) := by
  apply Subtype.ext
  rw [qFib_coe_toBase]
  change (fibreBlocks A δ h0 hmono).toBase n (qFL J L hu hA G δ h0 hmono n x.1) =
    qFL J L hu hA G δ h0 hmono 0 ((qSecSc hu hA δ h0 hmono).toBase n x).1
  rw [toBase_qFL, qSec_coe_toBase]

lemma levelMap_eq_qF (n : ℕ) (x : (qSecSc hu hA δ h0 hmono) n) :
    levelMap (qF J L hu hA G δ h0 hmono) n x = qFn J L hu hA G δ h0 hmono n x :=
  levelMap_eq_of_toBase_eq (toBase_qFn J L hu hA G δ h0 hmono n x)

/-- **`f_u` maps level `m` to level `m`**: sections of class `(3+m, δ_m)` to forms of class
`(2+m, δ_m)`. -/
theorem mapsTo_level_qF (m : ℕ) (x : (qSecSc hu hA δ h0 hmono) m) :
    qF J L hu hA G δ h0 hmono ((qSecSc hu hA δ h0 hmono).toBase m x) ∈
      range ((qFibSc J hu hA δ h0 hmono).toBase m) :=
  ⟨qFn J L hu hA G δ h0 hmono m x, toBase_qFn J L hu hA G δ h0 hmono m x⟩

theorem contDiff_qFn (n : ℕ) : ContDiff ℝ ∞ (qFn J L hu hA G δ h0 hmono n) := by
  have : CompleteSpace ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) n) :=
    ((fibreBlocks A δ h0 hmono).isClosed_levelSub (isClosed_fibreSpace J A δ h0 hmono)
      n).completeSpace_coe
  refine ncFull_contDiff_infty_of_isometry
    ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) n).subtypeₗᵢ ?_
  exact ((qPhi J hu hA δ h0 hmono n).contDiff.comp (contDiff_qBlkL J L hu hA G δ h0 hmono n)).comp
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n).subtypeL.contDiff

/-- **Every level map of `f_u` is `C^∞`.** -/
theorem contDiff_levelMap_qF (m : ℕ) :
    ContDiff ℝ ∞ (levelMap (qF J L hu hA G δ h0 hmono) m) := by
  rw [funext (levelMap_eq_qF J L hu hA G δ h0 hmono m)]
  exact contDiff_qFn J L hu hA G δ h0 hmono m

/-- **`qF` is sc-smooth** on the whole section space. -/
theorem isScSmooth_qF : IsScSmooth univ (qF J L hu hA G δ h0 hmono) :=
  ncMap_isScSmooth_of (mapsTo_level_qF J L hu hA G δ h0 hmono)
    (contDiff_levelMap_qF J L hu hA G δ h0 hmono)

/-- Proposition 4.25 for `qF` on the whole section space. -/
theorem prop_4_25_qF : Prop_4_25 univ (qF J L hu hA G δ h0 hmono) ⊥ ⊤ := by
  have h := ncMap_prop_4_25_shift (qSecSc hu hA δ h0 hmono).smooth.zero_mem
    (mapsTo_level_qF J L hu hA G δ h0 hmono)
    (contDiff_levelMap_qF J L hu hA G δ h0 hmono)
  have e : ncMap_shift (qF J L hu hA G δ h0 hmono) 0 = qF J L hu hA G δ h0 hmono :=
    funext fun x => by simp only [ncMap_shift, add_zero]
  rwa [e] at h

/-! ## 3. On the ball `qF` is the memoir's section -/

/-- On the ball, `qF x` is the block map itself. -/
theorem qF_eq_ball {x : (qSecSc hu hA δ h0 hmono) 0} (hx : x ∈ ball 0 (qRad hu hA J L)) :
    (qF J L hu hA G δ h0 hmono x).1 = qBlkL J L hu hA G δ h0 hmono 0 x.1 := by
  obtain ⟨η, hc, hr⟩ := q_exists_rep hu hA δ h0 hmono x
  rw [mem_ball, dist_zero_right] at hx
  have hsm := q_small_of_norm_lt hu hA J L hc hr hx
  exact qPhi_of_mem J hu hA δ h0 hmono
    (formsSub_le J A δ h0 hmono (qBlkL_mem_formsSub (hA := hA) (G := G) hc hr hsm))

/-- **On the ball `qF` represents the memoir's section**: if `‖x‖ < qRad hu hA J L` and `x`
represents a continuous section `η`, then `qF x` is the representative of
`f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))`. -/
theorem qF_rep_ball {η : Section E sphere3} (hc : IsContSection u η)
    {x : (qSecSc hu hA δ h0 hmono) 0} (hx : x ∈ ball 0 (qRad hu hA J L)) (hr : IsRep η x.1) :
    IsFormRep (qFu J L u η) (qF J L hu hA G δ h0 hmono x).1 := by
  rw [qF_eq_ball J L hu hA G δ h0 hmono hx]
  have hx' := hx
  rw [mem_ball, dist_zero_right] at hx'
  have hsm := q_small_of_norm_lt hu hA J L hc hr hx'
  exact isFormRep_qBlkL hc hr fun i p hp => hsm i p (closedDisc_sub_KP hp)

/-- **Every point of the ball represents a section, and `qF` represents `f_u` of it.** -/
theorem qF_exists_rep_ball {x : (qSecSc hu hA δ h0 hmono) 0} (hx : x ∈ ball 0 (qRad hu hA J L)) :
    ∃ η : Section E sphere3, IsContSection u η ∧ IsRep η x.1 ∧
      IsFormRep (qFu J L u η) (qF J L hu hA G δ h0 hmono x).1 := by
  obtain ⟨η, hc, hr⟩ := q_exists_rep hu hA δ h0 hmono x
  exact ⟨η, hc, hr, qF_rep_ball J L hu hA G δ h0 hmono hc hx hr⟩

/-- **`f_u` is sc-smooth on the ball.** -/
theorem isScSmooth_qF_ball : IsScSmooth (ball 0 (qRad hu hA J L)) (qF J L hu hA G δ h0 hmono) :=
  ncLoc_isScSmooth (mapsTo_level_qF J L hu hA G δ h0 hmono)
    (contDiff_levelMap_qF J L hu hA G δ h0 hmono)
    isOpen_ball

/-- **Memoir Proposition 4.25, p. 121, on the ball** (`A = 0`, `H` the section space). -/
theorem prop_4_25_qF_ball : Prop_4_25 (ball 0 (qRad hu hA J L)) (qF J L hu hA G δ h0 hmono) ⊥ ⊤ :=
  ncLoc_prop_4_25 (mapsTo_level_qF J L hu hA G δ h0 hmono)
    (contDiff_levelMap_qF J L hu hA G δ h0 hmono)
    isOpen_ball (prop_4_25_qF J L hu hA G δ h0 hmono)

/-- **Bullet (2) of Proposition 4.23, p. 118, on the ball**: `η ↦ f_u(a + η)` is `C¹` on every
level (indeed `C^∞`). -/
theorem prop_4_23_2_qF_ball : ∀ m : ℕ, ∃ r > 0, ∀ a : (qSecSc hu hA δ h0 hmono) m,
    (qSecSc hu hA δ h0 hmono).toBase m a ∈ (⊥ : Submodule ℝ ((qSecSc hu hA δ h0 hmono) 0)) →
    ‖(qSecSc hu hA δ h0 hmono).toBase m a‖ < r →
    ContDiffOn ℝ 1 (fun η : (qSecSc hu hA δ h0 hmono).levelSub ⊤ m =>
      levelMap (qF J L hu hA G δ h0 hmono) m (a + η))
      {η | a + (η : (qSecSc hu hA δ h0 hmono) m) ∈
        (qSecSc hu hA δ h0 hmono).lvlSet (ball 0 (qRad hu hA J L)) m} :=
  ncLoc_prop_4_23_2 (contDiff_levelMap_qF J L hu hA G δ h0 hmono)

/-- **A `J`-holomorphic centre is a zero**: if `∂̄_J u = 0`, then `qF 0 = 0`. -/
theorem qF_zero (hz : sphere3.dbar J u = 0) : qF J L hu hA G δ h0 hmono 0 = 0 := by
  have h0b : (0 : (qSecSc hu hA δ h0 hmono) 0) ∈ ball 0 (qRad hu hA J L) :=
    mem_ball_self (qRad_pos hu hA J L)
  have h := qF_rep_ball J L hu hA G δ h0 hmono (η := 0) isContSection_zero h0b isRep_zero
  rw [qFu_zero J L, hz] at h
  apply Subtype.ext
  exact h.unique (isFormRep_zero (A := A))

/-! ## 4. The statement in memoir form -/

/-- **The section at a smooth centre `u : S² → Q`, memoir (4.2) with Propositions 4.25 and
4.23 (2)**: for every almost complex structure `J` and every local addition `L` of `Q` there are
an atlas at `u` with discs in the charts of `Q` and glue data such that, for every weight
sequence, on a ball of `H^{3,δ₀}_c(S², u*TQ)`:
every point represents a continuous section `η` and the map takes it to the representative of
`f_u(η) = Γ(ex(u, η), u)⁻¹ ∂̄_J(ex(u, η))` in the fibre over `u`; the map is sc-smooth and satisfies
Proposition 4.25 and bullet (2) of Proposition 4.23 there. -/
theorem q_section_memoir (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) :
    ∃ (A : SectionAtlas (E := E) sphere3 u) (hA : DiscsInCharts A) (_ : GlueData A),
      ∃ r > 0, ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ),
        ∃ F : (qSecSc hu hA δ h0 hmono) 0 → (qFibSc J hu hA δ h0 hmono) 0,
          (∀ x ∈ ball (0 : (qSecSc hu hA δ h0 hmono) 0) r, ∃ η : Section E sphere3,
            IsContSection u η ∧ IsRep η x.1 ∧ IsFormRep (qFu J L u η) (F x).1) ∧
          IsScSmooth (ball 0 r) F ∧ Prop_4_25 (ball 0 r) F ⊥ ⊤ ∧
          ∀ m : ℕ, ∃ r' > 0, ∀ a : (qSecSc hu hA δ h0 hmono) m,
            (qSecSc hu hA δ h0 hmono).toBase m a ∈
              (⊥ : Submodule ℝ ((qSecSc hu hA δ h0 hmono) 0)) →
            ‖(qSecSc hu hA δ h0 hmono).toBase m a‖ < r' →
            ContDiffOn ℝ 1 (fun η : (qSecSc hu hA δ h0 hmono).levelSub ⊤ m =>
              levelMap F m (a + η))
              {η | a + (η : (qSecSc hu hA δ h0 hmono) m) ∈
                (qSecSc hu hA δ h0 hmono).lvlSet (ball 0 r) m} := by
  obtain ⟨A, hA⟩ := exists_sectionAtlas_discsInCharts (E := E) sphere3 u hu.continuous rfl
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  refine ⟨A, hA, G, qRad hu hA J L, qRad_pos hu hA J L, fun δ h0 hmono =>
    ⟨qF J L hu hA G δ h0 hmono, fun x hx => qF_exists_rep_ball J L hu hA G δ h0 hmono hx,
      isScSmooth_qF_ball J L hu hA G δ h0 hmono, prop_4_25_qF_ball J L hu hA G δ h0 hmono,
      prop_4_23_2_qF_ball J L hu hA G δ h0 hmono⟩⟩


end Sc

end S2Q

end GWMemoir
