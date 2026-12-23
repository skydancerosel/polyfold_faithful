import GWMemoir.P1Kj20
import GWMemoir.P1GlGl11

/-!
# Fibrewise maps along a smooth map of the sphere

Let `u : S² → S²` be smooth and `G : S² × S² → S²` smooth.  For a section `η` of `u^*TS²` put

  `η'(y) = ex_{u(y)}⁻¹(G(y, ex(u(y), η(y))))`,

`ex(q, v) = (q + v)/|q + v|`.  The map `η ↦ η'` is sc-smooth where `G(y, ex(u(y), η(y)))` stays in
the open hemisphere around `u(y)`, with a margin `m > 0`: it is a composition operator in the blocks
of `H^{3,δ₀}(S², u^*TS²)`, as the change of centre in `GWMemoir.P1GlGl9`, `GWMemoir.P1GlGl11`.

* `p1kjsG`: the coefficient of a block, a smooth function of the point of the disc and the
  coordinates of `η` (`contDiff_p1kjsG`), with the value `p1kjsG_eq` at the data of a section;
* `p1kjsSB_isRep`: the output blocks represent `η'`;
* **`p1kjsF`**, **`isScSmooth_p1kjsF`**, **`p1kjsF_isRep`**: the operator on the section space.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "𝐘" => Fin 2 ⊕ Fin (Module.finrank ℝ E2) → ℝ

/-- **The fibrewise map of a section**: `η'(y) = ex_{u(y)}⁻¹(G(y, ex(u(y), η(y))))`. -/
def p1kjsSec (G : S2 → S2 → S2) (u : sphere3.S → S2) (η : Section E2 sphere3) :
    Section E2 sphere3 :=
  fun y => ncM_exInv (u y) (G y (ncM_localAddition.ex ⟨u y, η y⟩))

/-! ## 1. The coefficients -/

section Coef

variable (G : S2 → S2 → S2) (u : sphere3.S → S2) (c : sphere3.S) (ε m : ℝ)

/-- The point `G(y, ex(u(y), η(y)))`, read from the chart coordinate of `η(y)` at `u(c)`. -/
def p1kjsP (y : 𝐘) : S2 := G (p1g9Y c ε y) (s2Ex (u c) (p1g9Xu u c ε y, s2cv y))

/-- The inner product `⟪u(y), G(y, ex(u(y), η(y)))⟫`. -/
def p1kjsIn (y : 𝐘) : ℝ :=
  inner ℝ (s2Inc (u c) (p1g9Xu u c ε y)) ((p1kjsP G u c ε y : S2) : E3)

/-- **The coefficient of the block `(i, k)`**. -/
def p1kjsG (k : Fin (Module.finrank ℝ E2)) (y : 𝐘) : ℝ :=
  chiP (s2pt y) * (p1g9Sig m (p1kjsIn G u c ε y) *
    crd k (p1g6T (u c) (p1g9Xu u c ε y, ((p1kjsP G u c ε y : S2) : E3))))

lemma p1kjsG_zero (k : Fin (Module.finrank ℝ E2)) : p1kjsG G u c ε m k 0 = 0 := by
  simp only [p1kjsG, s2pt_zero, chiP_zero, zero_mul]

variable {G u c ε}

lemma contMDiffAt_p1kjsP (hG : ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ fun p : S2 × S2 => G p.1 p.2)
    (hu : ContMDiff 𝐈 𝐈 ∞ u) {y : 𝐘} (hy : y ∈ p1g9O u u c ε) :
    ContMDiffAt 𝓘(ℝ, 𝐘) 𝓘(ℝ, E3) ∞ (fun y => ((p1kjsP G u c ε y : S2) : E3)) y := by
  have hY : ContMDiffAt 𝓘(ℝ, 𝐘) 𝐈 ∞ (p1g9Y c ε) y :=
    ((contMDiff_discPt sphere3_chartsOnto c ε).comp
      (contMDiff_iff_contDiff.2 contDiff_s2pt)) y
  have hX := contDiffAt_p1g9Xu hu hy.1
  have hp : ContDiffAt ℝ ∞ (fun y : 𝐘 => (p1g9Xu u c ε y, s2cv y)) y :=
    hX.prodMk contDiff_s2cv.contDiffAt
  have hE : ContMDiffAt 𝓘(ℝ, 𝐘) 𝐈 ∞ (fun y : 𝐘 => s2Ex (u c) (p1g9Xu u c ε y, s2cv y)) y :=
    ContMDiffAt.comp (g := s2Ex (u c)) y (contMDiff_s2Ex (u c) _) hp.contMDiffAt
  have h1 : ContMDiffAt 𝓘(ℝ, 𝐘) 𝐈 ∞ (p1kjsP G u c ε) y :=
    ContMDiffAt.comp (g := fun p : S2 × S2 => G p.1 p.2)
      (f := fun y : 𝐘 => (p1g9Y c ε y, s2Ex (u c) (p1g9Xu u c ε y, s2cv y))) y (hG _)
      (hY.prodMk hE)
  exact (contMDiff_coe_sphere (m := ∞) (n := 2) _).comp y h1

lemma contDiffAt_p1kjsIn (hG : ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ fun p : S2 × S2 => G p.1 p.2)
    (hu : ContMDiff 𝐈 𝐈 ∞ u) {y : 𝐘} (hy : y ∈ p1g9O u u c ε) :
    ContDiffAt ℝ ∞ (p1kjsIn G u c ε) y :=
  ((contDiff_s2Inc (u c)).contDiffAt.comp y (contDiffAt_p1g9Xu hu hy.1)).inner ℝ
    (contMDiffAt_p1kjsP hG hu hy).contDiffAt

/-- The function multiplied by `χ(p)`. -/
lemma contDiffOn_p1kjsH (hG : ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ fun p : S2 × S2 => G p.1 p.2)
    (hu : ContMDiff 𝐈 𝐈 ∞ u) (hm : 0 < m) (k : Fin (Module.finrank ℝ E2)) :
    ContDiffOn ℝ ∞ (fun y => p1g9Sig m (p1kjsIn G u c ε y) *
      crd k (p1g6T (u c) (p1g9Xu u c ε y, ((p1kjsP G u c ε y : S2) : E3)))) (p1g9O u u c ε) := by
  have hO := isOpen_p1g9O (c := c) (ε := ε) hu.continuous hu.continuous
  refine fun y hy => ContDiffAt.contDiffWithinAt ?_
  have hIn := contDiffAt_p1kjsIn (c := c) (ε := ε) hG hu hy
  rcases lt_or_ge (m / 4) (p1kjsIn G u c ε y) with h | h
  · have hX := contDiffAt_p1g9Xu hu hy.1
    have hT : ContDiffAt ℝ ∞ (p1g6T (u c)) (p1g9Xu u c ε y, ((p1kjsP G u c ε y : S2) : E3)) :=
      contDiffAt_p1g6T (u c) (by
        change p1kjsIn G u c ε y ≠ 0
        linarith)
    have hT' : ContDiffAt ℝ ∞
        (fun y => p1g6T (u c) (p1g9Xu u c ε y, ((p1kjsP G u c ε y : S2) : E3))) y :=
      hT.comp (f := fun y => (p1g9Xu u c ε y, ((p1kjsP G u c ε y : S2) : E3))) y
        (hX.prodMk (contMDiffAt_p1kjsP hG hu hy).contDiffAt)
    exact ((contDiff_p1g9Sig m).contDiffAt.comp y hIn).mul
      ((crdL k).contDiff.contDiffAt.comp y hT')
  · have hev : (fun _ => (0 : ℝ)) =ᶠ[𝓝 y] fun y => p1g9Sig m (p1kjsIn G u c ε y) *
        crd k (p1g6T (u c) (p1g9Xu u c ε y, ((p1kjsP G u c ε y : S2) : E3))) := by
      have hlt : p1kjsIn G u c ε y < m / 2 := by linarith
      filter_upwards [hIn.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt)] with y' hy'
      rw [p1g9Sig_eq_zero m hm (le_of_lt hy'), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev.symm

/-- **The coefficient is `C^∞`** when the discs of `c` lie in the charts for `u`. -/
theorem contDiff_p1kjsG (hG : ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ fun p : S2 × S2 => G p.1 p.2)
    (hu : ContMDiff 𝐈 𝐈 ∞ u) (hm : 0 < m)
    (hD : ∀ p ∈ KP, u (sphere3.discPt c ε p) ∈ (extChartAt 𝐈 (u c)).source)
    (k : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1kjsG G u c ε m k) := by
  refine s2_contDiff_mul_of_closed (K := s2pt ⁻¹' KP) (contDiff_chiP.comp contDiff_s2pt)
    (fun y hy => chiP_eq_zero hy) (isClosed_KP.preimage contDiff_s2pt.continuous)
    (isOpen_p1g9O hu.continuous hu.continuous) (fun y hy => ⟨hD _ hy, hD _ hy⟩)
    (contDiffOn_p1kjsH m hG hu hm k)

/-- **The coefficient at the data of a section.** -/
theorem p1kjsG_eq (hm : 0 < m) {p : ℝ × ℝ} (hp : p ∈ closedDisc) (v : E2)
    (hD : u (sphere3.discPt c ε p) ∈ (extChartAt 𝐈 (u c)).source)
    (hin : m ≤ inner ℝ ((u (sphere3.discPt c ε p) : S2) : E3)
      ((G (sphere3.discPt c ε p)
        (ncM_localAddition.ex ⟨u (sphere3.discPt c ε p), v⟩) : S2) : E3))
    (k : Fin (Module.finrank ℝ E2)) :
    p1kjsG G u c ε m k (Sum.elim (fun j => s2aPt j p) fun l =>
        crd l (tangentCoordChange 𝐈 (u (sphere3.discPt c ε p)) (u c)
          (u (sphere3.discPt c ε p)) v)) =
      crd k (tangentCoordChange 𝐈 (u (sphere3.discPt c ε p)) (u c)
        (u (sphere3.discPt c ε p))
        (ncM_exInv (u (sphere3.discPt c ε p)) (G (sphere3.discPt c ε p)
          (ncM_localAddition.ex ⟨u (sphere3.discPt c ε p), v⟩)))) := by
  set y := sphere3.discPt c ε p
  set Y : 𝐘 := Sum.elim (fun j => s2aPt j p) fun l =>
    crd l (tangentCoordChange 𝐈 (u y) (u c) (u y) v)
  have hpt : s2pt Y = p := s2pt_aPt hp _
  have hY : p1g9Y c ε Y = y := by rw [p1g9Y, hpt]
  have hcv : s2cv Y = tangentCoordChange 𝐈 (u y) (u c) (u y) v := by
    rw [s2cv_elim]; exact ncAny_vec_crd _
  have hW : s2Lift (u c) (p1g9Xu u c ε Y, s2cv Y) = (u y : E3) + incD (u y) v := by
    rw [s2Lift, p1g9Xu, hY, hcv, p1g6_s2Inc_chart hD, ← p1g9_incD_eq hD]
  have hP : p1kjsP G u c ε Y = G y (ncM_localAddition.ex ⟨u y, v⟩) := by
    rw [p1kjsP, hY, s2Ex, hW]; rfl
  have hIn : p1kjsIn G u c ε Y = inner ℝ ((u y : S2) : E3)
      ((G y (ncM_localAddition.ex ⟨u y, v⟩) : S2) : E3) := by
    rw [p1kjsIn, hP, p1g9Xu, hY, p1g6_s2Inc_chart hD]
  have hh : G y (ncM_localAddition.ex ⟨u y, v⟩) ∈ ncM_hemi (u y) := lt_of_lt_of_le hm hin
  rw [p1kjsG, hpt, chiP_eq_one hp, one_mul, hIn, p1g9Sig_eq_one m hm hin, one_mul,
    p1g6T_eq hD hh, hP, p1g9Xu, hY]

end Coef

/-! ## 2. The output blocks -/

section Rep

variable {G : S2 → S2 → S2} (hG : ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ fun p : S2 × S2 => G p.1 p.2)
  {u : sphere3.S → S2} (hu : ContMDiff 𝐈 𝐈 ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A)
  (Gd : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {m : ℝ} (hm : 0 < m)

/-- **The coefficients of the fibrewise map** with margin `m`. -/
def p1kjsCoef : P1g9Coef A.nd where
  g i k := p1kjsG G u (A.center i) (A.ε i) m k
  cd i k := contDiff_p1kjsG m hG hu hm (hA i) k
  g0 i k := p1kjsG_zero G u (A.center i) (A.ε i) m k

/-- **The output blocks represent the fibrewise map of the section.** -/
theorem p1kjsSB_isRep {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v)
    (hin : ∀ y, m ≤ inner ℝ ((u y : S2) : E3)
      ((G y (ncM_localAddition.ex ⟨u y, η y⟩) : S2) : E3)) :
    IsRep (A := A) (p1kjsSec G u η)
      (p1g9SB hu hA Gd δ h0 hmono (p1kjsCoef hG hu hA hm) 0 v) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl A).elim j⟩
  filter_upwards [coeFn_p1g9SB hu hA Gd δ h0 hmono (p1kjsCoef hG hu hA hm) 0 v (i, k),
    ae_all_iff.2 fun l => recOp_rep sphere3_chartsOnto hu hA Gd δ h0 hmono hr i l,
    ae_disc_or_ext] with x h1 h2 h4
  change (H.val ((p1g9SB hu hA Gd δ h0 hmono (p1kjsCoef hG hu hA hm) 0 v).1 (i, k)) :
    ℝ × ℝ → ℝ) x = _
  rw [h1]
  rcases h4 with ⟨-, hxD | hxE⟩
  · have hxc : x ∈ closedDisc := discD_sub_closedDisc hxD
    have hy : S2DegLin.s2yPt hu hA Gd δ h0 hmono 0 v i x =
        Sum.elim (fun j => s2aPt j x) fun l =>
          crd l (tangentCoordChange 𝐈 (u (sphere3.discPt (A.center i) (A.ε i) x))
            (u (A.center i)) (u (sphere3.discPt (A.center i) (A.ε i) x))
            (η (sphere3.discPt (A.center i) (A.ε i) x))) := by
      simp only [S2DegLin.s2yPt, h2, chiP_eq_one hxc, one_mul]
    change discCut x * p1kjsG G u (A.center i) (A.ε i) m k _ = _
    rw [hy, p1kjsG_eq m hm hxc _ (hA i x (closedDisc_sub_KP hxc)) (hin _) k]
    rfl
  · have hcl := not_mem_closedDisc_of_extD hxE
    change discCut x * _ = discCut x * _
    rw [discCut_eq_zero hcl, zero_mul, zero_mul]

end Rep

/-! ## 3. The operator on the section space -/

section Op

variable (C : P1ggCentre) {G : S2 → S2 → S2}
  (hG : ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ fun p : S2 × S2 => G p.1 p.2) {m : ℝ} (hm : 0 < m)

/-- Gluing data of the atlas of the centre. -/
def p1kjsGd : GlueData C.A := (exists_glueData sphere3_chartsOnto C.A rfl).some

/-- The operator on level `n` of the blocks. -/
def p1kjsL (n : ℕ) (v : (blocks C.A C.δ C.h0 C.hmono) n) : (blocks C.A C.δ C.h0 C.hmono) n :=
  p1g10Pr C n (p1g9SB C.hu C.hA (p1kjsGd C) C.δ C.h0 C.hmono (p1kjsCoef hG C.hu C.hA hm) n v)

lemma toBase_p1kjsL (n : ℕ) (v : (blocks C.A C.δ C.h0 C.hmono) n) :
    (blocks C.A C.δ C.h0 C.hmono).toBase n (p1kjsL C hG hm n v) =
      p1kjsL C hG hm 0 ((blocks C.A C.δ C.h0 C.hmono).toBase n v) := by
  rw [p1kjsL, toBase_p1g10Pr, toBase_p1g9SB]
  rfl

lemma contDiff_p1kjsL (n : ℕ) : ContDiff ℝ ∞ (p1kjsL C hG hm n) :=
  (p1g10Pr C n).contDiff.comp (contDiff_p1g9SB C.hu C.hA (p1kjsGd C) C.δ C.h0 C.hmono _ n)

lemma p1kjsL_mem_level (n : ℕ) (v : (blocks C.A C.δ C.h0 C.hmono) n) :
    p1kjsL C hG hm n v ∈
      (blocks C.A C.δ C.h0 C.hmono).levelSub (sectionSpace C.A C.δ C.h0 C.hmono) n := by
  rw [ScBanach.mem_levelSub, toBase_p1kjsL, p1kjsL]
  exact p1g10Pr_mem C _

/-- The operator on level `n` of the section space. -/
def p1kjsFn (n : ℕ) (x : C.W n) : C.W n := ⟨p1kjsL C hG hm n x.1, p1kjsL_mem_level C hG hm n x.1⟩

/-- **The fibrewise map on the section space** `H^{3,δ₀}(S², u^*TS²)`, with margin `m`. -/
def p1kjsF : C.W 0 → C.W 0 := p1kjsFn C hG hm 0

lemma toBase_p1kjsFn (n : ℕ) (x : C.W n) :
    C.W.toBase n (p1kjsFn C hG hm n x) = p1kjsF C hG hm (C.W.toBase n x) := by
  apply Subtype.ext
  rw [S2DegLin.s2Sec_coe_toBase]
  change (blocks C.A C.δ C.h0 C.hmono).toBase n (p1kjsL C hG hm n x.1) =
    p1kjsL C hG hm 0 (C.W.toBase n x).1
  rw [toBase_p1kjsL, S2DegLin.s2Sec_coe_toBase]

theorem contDiff_p1kjsFn (n : ℕ) : ContDiff ℝ ∞ (p1kjsFn C hG hm n) := by
  have : CompleteSpace ((blocks C.A C.δ C.h0 C.hmono).levelSub
      (sectionSpace C.A C.δ C.h0 C.hmono) n) :=
    ((blocks C.A C.δ C.h0 C.hmono).isClosed_levelSub
      (isClosed_sectionSpace C.A C.δ C.h0 C.hmono) n).completeSpace_coe
  refine ncFull_contDiff_infty_of_isometry
    ((blocks C.A C.δ C.h0 C.hmono).levelSub (sectionSpace C.A C.δ C.h0 C.hmono) n).subtypeₗᵢ ?_
  exact (contDiff_p1kjsL C hG hm n).comp
    ((blocks C.A C.δ C.h0 C.hmono).levelSub (sectionSpace C.A C.δ C.h0 C.hmono) n).subtypeL.contDiff

/-- **The fibrewise map is sc-smooth** on the whole section space. -/
theorem isScSmooth_p1kjsF : IsScSmooth univ (p1kjsF C hG hm) := by
  refine ncMap_isScSmooth_of (fun n x => ⟨p1kjsFn C hG hm n x, toBase_p1kjsFn C hG hm n x⟩)
    fun n => ?_
  have e : levelMap (p1kjsF C hG hm) n = p1kjsFn C hG hm n :=
    funext fun x => levelMap_eq_of_toBase_eq (toBase_p1kjsFn C hG hm n x)
  rw [e]
  exact contDiff_p1kjsFn C hG hm n

/-- **The operator represents the fibrewise map** when the margin holds. -/
theorem p1kjsF_isRep {x : C.W 0} {η : Section E2 sphere3} (hc : IsContSection C.u η)
    (hr : IsRep η x.1)
    (hin : ∀ y, m ≤ inner ℝ ((C.u y : S2) : E3)
      ((G y (ncM_localAddition.ex ⟨C.u y, η y⟩) : S2) : E3)) :
    IsContSection (X := sphere3) C.u (p1kjsSec G C.u η) ∧
      IsRep (A := C.A) (p1kjsSec G C.u η) (p1kjsF C hG hm x).1 := by
  have hh : ∀ y, G y (ncM_localAddition.ex ⟨C.u y, η y⟩) ∈ ncM_hemi (C.u y) := fun y =>
    lt_of_lt_of_le hm (hin y)
  have hcG : Continuous fun y : S2 => G y (ncM_localAddition.ex ⟨C.u y, η y⟩) :=
    hG.continuous.comp (continuous_id.prodMk (p1g10_continuous_ex C.hu.continuous hc))
  have hc' : IsContSection (X := sphere3) C.u (p1kjsSec G C.u η) :=
    p1g6_isContSection C.hu.continuous hcG hh
  have h2 := p1kjsSB_isRep hG C.hu C.hA (p1kjsGd C) C.δ C.h0 C.hmono hm hr hin
  have hmem : p1g9SB C.hu C.hA (p1kjsGd C) C.δ C.h0 C.hmono (p1kjsCoef hG C.hu C.hA hm) 0 x.1 ∈
      sectionSpace C.A C.δ C.h0 C.hmono :=
    Submodule.le_topologicalClosure _ ⟨_, hc', fun _ _ hxy => absurd hxy (notMem_empty _), h2⟩
  refine ⟨hc', ?_⟩
  change IsRep (A := C.A) _ (p1kjsL C hG hm 0 x.1)
  rw [p1kjsL, p1g10Pr_fix C hmem]
  exact h2

end Op

end GWMemoir
