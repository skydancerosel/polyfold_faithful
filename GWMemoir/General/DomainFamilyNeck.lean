import GWMemoir.General.DomainFamilyCompactRead
import GWMemoir.General.DomainFamilyKernel

/-!
# The perturbation in a neck

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorems 2.13 and 2.19: the change of the plumbing coordinates.

Let `w` and `z` be holomorphic coordinates near a nodal point `x`, and `w'`, `z'` near its partner `y`.  For a
map `ψ` near the identity let `ψ_x` and `ψ_y` be its expressions from `w` to `z` and from `w'` to `z'`, and
`Q(ξ) = (1/2πi) ∮ ψ_y(ζ) / (ζ (ζ - ξ)) dζ`.  With a cut-off function `β` and `μ(w) = Q(0) / Q(c / w) - 1` put

  `ψ^c_x(w) = ψ_x(w) (1 + β(w) μ(w))`.

It is holomorphic in the neck exactly if `∂̄ψ_x = - ψ_x μ ∂̄β / (1 + β μ)`, and this is the equation
`Tψ ∘ (k - N) = j ∘ Tψ` for a field `N = N(c, ψ)` of endomorphisms with support in the region where `β` is not
constant.  This file constructs `N(c, u)` for `ψ = ψ_u` as a smooth map between the Banach spaces.

## Main results

* `Neck`: the coordinates and cut-off functions; `Neck.nf`: the formula for `N` in a disc of the atlas.
* `contDiffAt_nf`: its smoothness; `Neck.field`: `N` as a field on the surface, `smoothField_field`.
* **`Neck.exists_neckMap`**: `N(c, u)` as a smooth map near `(0, 0)` with values in the space of fields of
  endomorphisms, with `N(0, u) = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface

variable {m : ℕ} {X : NodalSurface m} {Z : Set X.S} {k : AlmostComplexStructure E2 X.S}

/-! ## 1. The data -/

/-- The coefficient `∂f/∂w̄` of a real function. -/
def dbarCut (β : ℂ → ℝ) (w : ℂ) : ℂ := (2⁻¹ : ℂ) * (fderiv ℝ β w 1 + Complex.I * fderiv ℝ β w Complex.I)

/-- **The coordinates and cut-off functions in a neck.**  `φ = w`, `φ₁ = z` at the nodal point `x`, and
`φ' = w'`, `φ₁' = z'` at its partner. -/
structure Neck (k : AlmostComplexStructure E2 X.S) where
  /-- the radius -/
  R : ℝ
  pos : 0 < R
  φ : OpenPartialHomeomorph X.S ℂ
  φ₁ : OpenPartialHomeomorph X.S ℂ
  φ' : OpenPartialHomeomorph X.S ℂ
  φ₁' : OpenPartialHomeomorph X.S ℂ
  hol : HolChart k φ
  hol₁ : HolChart k φ₁
  hol' : HolChart k φ'
  hol₁' : HolChart k φ₁'
  target : closedBall 0 (4 * R) ⊆ φ.target
  target' : closedBall 0 (4 * R) ⊆ φ'.target
  maps : ∀ w ∈ closedBall (0 : ℂ) (4 * R), φ.symm w ∈ φ₁.source
  maps' : ∀ w ∈ closedBall (0 : ℂ) (4 * R), φ'.symm w ∈ φ₁'.source
  zero' : φ₁' (φ'.symm 0) = 0
  β : ℂ → ℝ
  smooth_β : ContDiff ℝ ∞ β
  β_one : ∀ w, ‖w‖ ≤ 2 * R → β w = 1
  β_supp : ∀ w ∈ tsupport β, ‖w‖ ≤ 3 * R
  β_mem : ∀ w, β w ∈ Icc (0 : ℝ) 1
  F : ℂ × ℂ → C(Ang, ℂ)
  smooth_F : ContDiff ℝ ∞ F
  F_zero : ∀ w, F (0, w) = 0
  F_supp : ∀ c w, F (c, w) ≠ 0 → R ≤ ‖w‖ ∧ ‖w‖ ≤ 4 * R
  F_eq : ∀ c w, ‖c‖ ≤ R ^ 2 / 4 → 2 * R ≤ ‖w‖ → ‖w‖ ≤ 3 * R → F (c, w) = circK R (c / w) - circK R 0

namespace Neck

variable (n : Neck k)

lemma dbarCut_ne {w : ℂ} (h : dbarCut n.β w ≠ 0) : 2 * n.R ≤ ‖w‖ ∧ ‖w‖ ≤ 3 * n.R := by
  constructor
  · by_contra h1
    have h2 : n.β =ᶠ[𝓝 w] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (not_le.1 h1)] with y hy
      exact n.β_one y (le_of_lt hy)
    refine h ?_
    rw [dbarCut, h2.fderiv_eq]; simp
  · by_contra h1
    have h2 : w ∉ tsupport n.β := fun h3 => h1 (n.β_supp w h3)
    refine h ?_
    rw [dbarCut, (notMem_tsupport_iff_eventuallyEq.1 h2).fderiv_eq]
    simp

lemma contDiff_dbarCut : ContDiff ℝ ∞ (dbarCut n.β) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ n.β) := n.smooth_β.fderiv_right (by simp)
  have h2 : ∀ v : ℂ, ContDiff ℝ ∞ fun w => (fderiv ℝ n.β w v : ℂ) := fun v =>
    Complex.ofRealCLM.contDiff.comp (h1.clm_apply contDiff_const)
  exact contDiff_const.mul ((h2 1).add (contDiff_const.mul (h2 Complex.I)))

open Classical in
/-- A function in the coordinate `w`, extended by zero. -/
def ext0 {V : Type} [Zero V] (h : ℂ → V) (p : X.S) : V := if p ∈ n.φ.source then h (n.φ p) else 0

/-- The region of the neck used in the constructions. -/
def reg : Set X.S := n.φ.symm '' closedBall 0 (3 * n.R)

lemma isClosed_reg : IsClosed n.reg := ((isCompact_closedBall (0 : ℂ) (3 * n.R)).image_of_continuousOn
  (n.φ.continuousOn_symm.mono ((closedBall_subset_closedBall (by linarith [n.pos])).trans n.target))).isClosed

/-- The larger region. -/
def reg4 : Set X.S := n.φ.symm '' closedBall 0 (4 * n.R)

lemma isClosed_reg4 : IsClosed n.reg4 := ((isCompact_closedBall (0 : ℂ) (4 * n.R)).image_of_continuousOn
  (n.φ.continuousOn_symm.mono n.target)).isClosed

lemma reg4_mem {p : X.S} (hp : p ∈ n.reg4) : p ∈ n.φ.source ∧ p ∈ n.φ₁.source ∧ ‖n.φ p‖ ≤ 4 * n.R := by
  obtain ⟨w, hw, rfl⟩ := hp
  refine ⟨n.φ.map_target (n.target hw), n.maps w hw, ?_⟩
  rw [n.φ.right_inv (n.target hw)]; exact mem_closedBall_zero_iff.1 hw

lemma reg_subset : n.reg ⊆ n.reg4 := image_mono (closedBall_subset_closedBall (by linarith [n.pos]))

lemma mem_reg4_iff {p : X.S} (hp : p ∈ n.φ.source) : p ∈ n.reg4 ↔ ‖n.φ p‖ ≤ 4 * n.R :=
  ⟨fun h => (n.reg4_mem h).2.2, fun h => ⟨n.φ p, mem_closedBall_zero_iff.2 h, n.φ.left_inv hp⟩⟩

lemma ext0_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Type} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {h : A × ℂ → V} (hh : ContDiff ℝ ∞ h) (h0 : ∀ a w, h (a, w) ≠ 0 → ‖w‖ ≤ 4 * n.R)
    {ψ : OpenPartialHomeomorph X.S ℂ} (hψ : SmoothChart ψ) {a : A} {z : ℂ} (hz : z ∈ ψ.target) :
    ContDiffAt ℝ ∞ (fun q : A × ℂ => n.ext0 (fun w => h (q.1, w)) (ψ.symm q.2)) (a, z) := by
  have hc : ContinuousAt (fun q : A × ℂ => ψ.symm q.2) (a, z) :=
    ContinuousAt.comp (g := ψ.symm) (f := Prod.snd) (ψ.continuousAt_symm hz) continuousAt_snd
  by_cases hp : ψ.symm z ∈ n.φ.source
  · have h1 : ContDiffAt ℝ ∞ (fun z => n.φ (ψ.symm z)) z := by
      have := hψ.contDiffAt_change n.hol.smoothChart (ψ.map_target hz) hp
      rwa [ψ.right_inv hz] at this
    have h2 : ContDiffAt ℝ ∞ (fun q : A × ℂ => h (q.1, n.φ (ψ.symm q.2))) (a, z) :=
      hh.contDiffAt.comp (a, z) (contDiffAt_fst.prodMk (ContDiffAt.comp (a, z)
        (g := fun z => n.φ (ψ.symm z)) h1 contDiffAt_snd))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hc.preimage_mem_nhds (n.φ.open_source.mem_nhds hp)] with q hq
    exact if_pos hq
  · have hp' : ψ.symm z ∈ n.reg4ᶜ := fun h => hp (n.reg4_mem h).1
    refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [hc.preimage_mem_nhds (n.isClosed_reg4.isOpen_compl.mem_nhds hp')] with q hq
    by_cases hs : ψ.symm q.2 ∈ n.φ.source
    · refine (if_pos hs).trans ?_
      by_contra hne
      exact hq ((n.mem_reg4_iff hs).2 (h0 _ _ hne))
    · exact if_neg hs

/-! ## 2. The formula in a disc -/

/-- `v ↦ r · 2 i v̄`. -/
def rhoMap : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip (((2 * Complex.I) • (1 : ℂ →L[ℝ] ℂ)).comp
    (Complex.conjCLE : ℂ →L[ℝ] ℂ)) |>.comp (ContinuousLinearMap.mul ℝ ℂ)

lemma rhoMap_apply (r v : ℂ) : rhoMap r v = r * (2 * Complex.I * (starRingEnd ℂ) v) := rfl

/-- `μ = Q(0) / Q - 1`, with `Q(0) = q` and `Q = q + δ`. -/
def muN (q δ : ℂ) : ℂ := -δ / (q + δ)

/-- The coefficient `ψ μ ∂̄β / (1 + β μ)` for the value `ζ` of `ψ`, at the point `p`. -/
def coefN (ζ q δ : ℂ) (p : X.S) : ℂ :=
  ζ * muN q δ * n.ext0 (dbarCut n.β) p / (1 + n.ext0 (fun w => (n.β w : ℂ)) p * muN q δ)

/-- `dψ ∘ dχ⁻¹` at `ψ⁻¹(y)`, for two charts. -/
def chg (χ ψ : OpenPartialHomeomorph X.S ℂ) (y : ℂ) : ℂ →L[ℝ] ℂ :=
  (dc ψ (ψ.symm y)).comp (dci χ (ψ.symm y))

lemma contDiffAt_chg {χ ψ : OpenPartialHomeomorph X.S ℂ} (hχ : SmoothChart χ) (hψ : SmoothChart ψ) {y : ℂ}
    (hy : y ∈ ψ.target) (hy' : ψ.symm y ∈ χ.source) : ContDiffAt ℝ ∞ (chg χ ψ) y := by
  have hs := ψ.map_target hy
  have h1 : ContDiffAt ℝ ∞ (fun z => χ (ψ.symm z)) y := by
    have := hψ.contDiffAt_change hχ hs hy'
    rwa [ψ.right_inv hy] at this
  have h2 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (fun w => ψ (χ.symm w)) (χ (ψ.symm z))) y :=
    ContDiffAt.comp y (g := fderiv ℝ (fun w => ψ (χ.symm w)))
      ((hχ.contDiffAt_change hψ hy' hs).fderiv_right (m := ∞) (by simp)) h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [ψ.open_target.mem_nhds hy, (ψ.continuousAt_symm hy).preimage_mem_nhds
    (χ.open_source.mem_nhds hy')] with z hz hz'
  exact (hχ.hasFDerivAt_change hψ hz' (ψ.map_target hz)).fderiv.symm

lemma contDiffAt_chg' {χ ψ : OpenPartialHomeomorph X.S ℂ} (hχ : SmoothChart χ) (hψ : SmoothChart ψ) {y : ℂ}
    (hy : y ∈ ψ.target) (hy' : ψ.symm y ∈ χ.source) :
    ContDiffAt ℝ ∞ (fun y => (dc χ (ψ.symm y)).comp (dci ψ (ψ.symm y))) y := by
  have hs := ψ.map_target hy
  have h1 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (fun w => χ (ψ.symm w)) z) y := by
    have := hψ.contDiffAt_change hχ hs hy'
    rw [ψ.right_inv hy] at this
    exact this.fderiv_right (m := ∞) (by simp)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [ψ.open_target.mem_nhds hy, (ψ.continuousAt_symm hy).preimage_mem_nhds
    (χ.open_source.mem_nhds hy')] with z hz hz'
  have := (hψ.hasFDerivAt_change hχ (ψ.map_target hz) hz').fderiv
  rw [ψ.right_inv hz] at this
  exact this.symm

variable (𝒜 : DiscAtlas k Z) (L : LocalAddition E2 X.S)

/-- The data `(z, u, Du, Q(0), Q - Q(0))`. -/
abbrev NData : Type := ℂ × ℂ × (ℂ →L[ℝ] ℂ) × ℂ × ℂ

/-- The image point. -/
def imgPt (i : 𝒜.ι) (a : NData) : X.S := (𝒜.ψ i).symm (exR L (𝒜.ψ i) (a.1, a.2.1))

/-- The derivative of the reading. -/
def tanN (i : 𝒜.ι) (a : NData) : ℂ →L[ℝ] ℂ := 𝒜.tanR L i (a.1, a.2.1, a.2.2.1)

/-- `S' = dψ_i ∘ dz⁻¹ ∘ (r · 2 i conj) ∘ dw ∘ dψ_i⁻¹`. -/
def srcN (i : 𝒜.ι) (a : NData) : ℂ →L[ℝ] ℂ :=
  (chg n.φ₁ (𝒜.ψ i) (exR L (𝒜.ψ i) (a.1, a.2.1))).comp
    ((rhoMap (n.coefN (n.φ₁ (imgPt 𝒜 L i a)) a.2.2.2.1 a.2.2.2.2 ((𝒜.ψ i).symm a.1))).comp
      ((dc n.φ ((𝒜.ψ i).symm a.1)).comp (dci (𝒜.ψ i) ((𝒜.ψ i).symm a.1))))

/-- **The formula for `N`** in the disc `i`. -/
def nf (i : 𝒜.ι) (a : NData) : ℂ →L[ℝ] ℂ := Ring.inverse (tanN 𝒜 L i a) * n.srcN 𝒜 L i a

/-- The set on which the formula is smooth. -/
def dom (i : 𝒜.ι) : Set NData :=
  {a | (a.1, a.2.1) ∈ addDom L (𝒜.ψ i) ∧ IsUnit (tanN 𝒜 L i a) ∧ a.2.2.2.1 + a.2.2.2.2 ≠ 0 ∧
    1 + n.ext0 (fun w => (n.β w : ℂ)) ((𝒜.ψ i).symm a.1) * muN a.2.2.2.1 a.2.2.2.2 ≠ 0 ∧
    ((𝒜.ψ i).symm a.1 ∈ n.reg → imgPt 𝒜 L i a ∈ n.φ₁.source)}

variable {𝒜 L}

lemma dbarCut_zero_off {p : X.S} (hp : p ∉ n.reg) : n.ext0 (dbarCut n.β) p = 0 := by
  by_cases hs : p ∈ n.φ.source
  · refine (if_pos hs).trans ?_
    by_contra h
    exact hp ⟨n.φ p, mem_closedBall_zero_iff.2 (n.dbarCut_ne h).2, n.φ.left_inv hs⟩
  · exact if_neg hs

lemma srcN_zero_off {i : 𝒜.ι} {a : NData} (hp : (𝒜.ψ i).symm a.1 ∉ n.reg) : n.srcN 𝒜 L i a = 0 := by
  rw [srcN, coefN, n.dbarCut_zero_off hp, mul_zero, zero_div, map_zero, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero]

lemma contDiffAt_beta {i : 𝒜.ι} {z : ℂ} (hz : z ∈ (𝒜.ψ i).target) :
    ContDiffAt ℝ ∞ (fun z => n.ext0 (fun w => (n.β w : ℂ)) ((𝒜.ψ i).symm z)) z := by
  have h1 := n.ext0_smooth (A := ℝ) (h := fun q : ℝ × ℂ => (n.β q.2 : ℂ))
    (Complex.ofRealCLM.contDiff.comp (n.smooth_β.comp contDiff_snd)) (fun a w h => by
      have := n.β_supp w (subset_tsupport _ (by
        rw [mem_support]; intro h1; apply h; dsimp only; rw [h1]; rfl))
      linarith [n.pos]) (𝒜.smooth i) (a := 0) hz
  exact h1.comp z (contDiffAt_const.prodMk contDiffAt_id)

lemma contDiffAt_dbeta {i : 𝒜.ι} {z : ℂ} (hz : z ∈ (𝒜.ψ i).target) :
    ContDiffAt ℝ ∞ (fun z => n.ext0 (dbarCut n.β) ((𝒜.ψ i).symm z)) z := by
  have h1 := n.ext0_smooth (A := ℝ) (h := fun q : ℝ × ℂ => dbarCut n.β q.2)
    (n.contDiff_dbarCut.comp contDiff_snd) (fun a w h => by linarith [(n.dbarCut_ne h).2, n.pos])
    (𝒜.smooth i) (a := 0) hz
  exact h1.comp z (contDiffAt_const.prodMk contDiffAt_id)

lemma contDiffAt_tanN {i : 𝒜.ι} {a : NData} (ha : (a.1, a.2.1) ∈ addDom L (𝒜.ψ i)) :
    ContDiffAt ℝ ∞ (tanN 𝒜 L i) a :=
  ContDiffAt.comp a (g := 𝒜.tanR L i) (f := fun a : NData => (a.1, a.2.1, a.2.2.1))
    (𝒜.contDiffAt_tanR L i ha) (by fun_prop)

lemma contDiffAt_exN {i : 𝒜.ι} {a : NData} (ha : (a.1, a.2.1) ∈ addDom L (𝒜.ψ i)) :
    ContDiffAt ℝ ∞ (fun a : NData => exR L (𝒜.ψ i) (a.1, a.2.1)) a :=
  ContDiffAt.comp a (g := exR L (𝒜.ψ i)) (f := fun a : NData => (a.1, a.2.1))
    (contDiffAt_exR (𝒜.smooth i) ha) (by fun_prop)

lemma contDiffAt_muN {a : NData} (h : a.2.2.2.1 + a.2.2.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun a : NData => muN a.2.2.2.1 a.2.2.2.2) a := by
  simp only [muN, div_eq_mul_inv]
  have h1 : ContDiffAt ℝ ∞ (fun a : NData => a.2.2.2.1 + a.2.2.2.2) a := by fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun a : NData => -a.2.2.2.2) a := by fun_prop
  exact h2.mul (h1.inv h)

lemma isOpen_dom (i : 𝒜.ι) : IsOpen (n.dom 𝒜 L i) := isOpen_iff_mem_nhds.2 fun a ha => by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  have hz : a.1 ∈ (𝒜.ψ i).target := h1.1
  have c1 : ContinuousAt (fun a : NData => (a.1, a.2.1)) a := by fun_prop
  have c3 : ContinuousAt (fun a : NData => a.2.2.2.1 + a.2.2.2.2) a := by fun_prop
  have cp : ContinuousAt (fun a : NData => (𝒜.ψ i).symm a.1) a :=
    ContinuousAt.comp (g := (𝒜.ψ i).symm) (f := Prod.fst) ((𝒜.ψ i).continuousAt_symm hz) continuousAt_fst
  have cb : ContinuousAt (fun a : NData => n.ext0 (fun w => (n.β w : ℂ)) ((𝒜.ψ i).symm a.1)) a :=
    ContinuousAt.comp (g := fun z => n.ext0 (fun w => (n.β w : ℂ)) ((𝒜.ψ i).symm z)) (f := Prod.fst)
      (n.contDiffAt_beta hz).continuousAt continuousAt_fst
  have c4 : ContinuousAt (fun a : NData => 1 + n.ext0 (fun w => (n.β w : ℂ)) ((𝒜.ψ i).symm a.1) *
      muN a.2.2.2.1 a.2.2.2.2) a :=
    continuousAt_const.add (cb.mul (contDiffAt_muN h3).continuousAt)
  have ci : ContinuousAt (imgPt 𝒜 L i) a :=
    ContinuousAt.comp (g := (𝒜.ψ i).symm) (f := fun a : NData => exR L (𝒜.ψ i) (a.1, a.2.1))
      ((𝒜.ψ i).continuousAt_symm (exR_mem_target h1)) (contDiffAt_exN h1).continuousAt
  have h6 : ∀ᶠ b in 𝓝 a, (𝒜.ψ i).symm b.1 ∈ n.reg → imgPt 𝒜 L i b ∈ n.φ₁.source := by
    by_cases hp : (𝒜.ψ i).symm a.1 ∈ n.reg
    · filter_upwards [ci.preimage_mem_nhds (n.φ₁.open_source.mem_nhds (h5 hp))] with b hb _ using hb
    · filter_upwards [cp.preimage_mem_nhds (n.isClosed_reg.isOpen_compl.mem_nhds hp)] with b hb h
      exact absurd h hb
  filter_upwards [c1.preimage_mem_nhds ((isOpen_addDom (𝒜.smooth i)).mem_nhds h1),
    (contDiffAt_tanN h1).continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds h2),
    c3.eventually_ne h3, c4.eventually_ne h4, h6] with b b1 b2 b3 b4 b5 using ⟨b1, b2, b3, b4, b5⟩

/-- **The formula is smooth.** -/
theorem contDiffAt_nf {i : 𝒜.ι} {a : NData} (ha : a ∈ n.dom 𝒜 L i) : ContDiffAt ℝ ∞ (n.nf 𝒜 L i) a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  have hz : a.1 ∈ (𝒜.ψ i).target := h1.1
  have hinv : ContDiffAt ℝ ∞ (fun a : NData => Ring.inverse (tanN 𝒜 L i a)) a := by
    obtain ⟨U, hU⟩ := h2
    exact ContDiffAt.comp a (g := Ring.inverse) (by rw [← hU]; exact contDiffAt_ringInverse ℝ U)
      (contDiffAt_tanN h1)
  refine hinv.mul ?_
  have cfst : ContDiffAt ℝ ∞ (fun a : NData => a.1) a := contDiffAt_fst
  by_cases hp : (𝒜.ψ i).symm a.1 ∈ n.reg
  · have hps := n.reg4_mem (n.reg_subset hp)
    have him := h5 hp
    have hy := exR_mem_target h1
    have e1 : ContDiffAt ℝ ∞ (fun a : NData => chg n.φ₁ (𝒜.ψ i) (exR L (𝒜.ψ i) (a.1, a.2.1))) a :=
      ContDiffAt.comp a (g := chg n.φ₁ (𝒜.ψ i)) (contDiffAt_chg n.hol₁.smoothChart (𝒜.smooth i) hy him)
        (contDiffAt_exN h1)
    have e2 : ContDiffAt ℝ ∞ (fun a : NData => (dc n.φ ((𝒜.ψ i).symm a.1)).comp
        (dci (𝒜.ψ i) ((𝒜.ψ i).symm a.1))) a :=
      ContDiffAt.comp a (g := fun z => (dc n.φ ((𝒜.ψ i).symm z)).comp (dci (𝒜.ψ i) ((𝒜.ψ i).symm z)))
        (contDiffAt_chg' n.hol.smoothChart (𝒜.smooth i) hz hps.1) cfst
    have e3 : ContDiffAt ℝ ∞ (fun a : NData => n.φ₁ (imgPt 𝒜 L i a)) a := by
      refine ContDiffAt.comp a (g := fun y => n.φ₁ ((𝒜.ψ i).symm y)) ?_ (contDiffAt_exN h1)
      have := (𝒜.smooth i).contDiffAt_change n.hol₁.smoothChart ((𝒜.ψ i).map_target hy) him
      rwa [(𝒜.ψ i).right_inv hy] at this
    have e4 := ContDiffAt.comp a (g := fun z => n.ext0 (dbarCut n.β) ((𝒜.ψ i).symm z))
      (n.contDiffAt_dbeta hz) cfst
    have e5 := ContDiffAt.comp a (g := fun z => n.ext0 (fun w => (n.β w : ℂ)) ((𝒜.ψ i).symm z))
      (n.contDiffAt_beta hz) cfst
    have e6 : ContDiffAt ℝ ∞ (fun a : NData => n.coefN (n.φ₁ (imgPt 𝒜 L i a)) a.2.2.2.1 a.2.2.2.2
        ((𝒜.ψ i).symm a.1)) a := by
      simp only [coefN, div_eq_mul_inv]
      exact ((e3.mul (contDiffAt_muN h3)).mul e4).mul
        ((contDiffAt_const.add (e5.mul (contDiffAt_muN h3))).inv h4)
    exact e1.clm_comp ((rhoMap.contDiff.contDiffAt.comp a e6).clm_comp e2)
  · refine (contDiffAt_const (c := (0 : ℂ →L[ℝ] ℂ))).congr_of_eventuallyEq ?_
    have cp : ContinuousAt (fun a : NData => (𝒜.ψ i).symm a.1) a :=
      ContinuousAt.comp (g := (𝒜.ψ i).symm) (f := Prod.fst) ((𝒜.ψ i).continuousAt_symm hz) continuousAt_fst
    filter_upwards [cp.preimage_mem_nhds (n.isClosed_reg.isOpen_compl.mem_nhds hp)] with b hb
    exact n.srcN_zero_off hb

/-- The data of the identity. -/
def baseN (q z : ℂ) : NData := (z, 0, 0, q, 0)

lemma muN_zero (q : ℂ) : muN q 0 = 0 := by rw [muN, neg_zero, zero_div]

lemma baseN_mem {i : 𝒜.ι} {q z : ℂ} (hq : q ≠ 0) (hz : z ∈ (𝒜.ψ i).target) :
    baseN q z ∈ n.dom 𝒜 L i := by
  refine ⟨zero_mem_addDom hz, ?_, ?_, ?_, fun h => ?_⟩
  · change IsUnit (𝒜.tanR L i (z, 0, 0))
    rw [DiscAtlas.tanR, crT_base (𝒜.smooth i) hz, add_zero]; exact isUnit_one
  · change q + 0 ≠ 0; rwa [add_zero]
  · change 1 + _ * muN q 0 ≠ 0; rw [muN_zero, mul_zero, add_zero]; exact one_ne_zero
  · change (𝒜.ψ i).symm (exR L (𝒜.ψ i) (z, 0)) ∈ _
    rw [exR_zero hz]; exact (n.reg4_mem (n.reg_subset h)).2.1

/-- For `Q = Q(0)` the formula gives zero. -/
lemma nf_zero (i : 𝒜.ι) {a : NData} (h : a.2.2.2.2 = 0) : n.nf 𝒜 L i a = 0 := by
  rw [nf, srcN, coefN, h, muN_zero, mul_zero, zero_mul, zero_div, map_zero, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero, mul_zero]

end Neck

end GWMemoir.General
