import GWMemoir.General.GluedLinearAdditive
import GWMemoir.General.GluedLinearPatching
import GWMemoir.General.CRSectionLocalCharts

/-!
# Readings on all the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3: sections of `u^*TQ` and
forms, their readings on the necks at all the nodal points, and sections and forms with given readings.

* `cutAt a`: a function of `s`, `0` for `s ≤ a` and `1` for `s ≥ a + 1`; `UniHalf.raise`: cut-off
  functions with compact support raise the weight.
* `HolAtlas.OffNecks`, `HolAtlas.cases_neck`: the points of `S`; `HolAtlas.form_ext`,
  `HolAtlas.section_ext`: equality on the necks and off the necks.
* `HolAtlas.sumForm`, `HolAtlas.sumSec`: forms and sections with given readings; `HolAtlas.formReads`: the
  readings; **`HolAtlas.parSec`**: the parametrix as a section over `S`.
* **`IsCentre.uniCyl_formReads`**, **`IsCentre.uniCyl_secReads`**, **`IsCentre.exists_sumForm`**,
  **`IsCentre.exists_sumSec`**: the bounds for families.
* `IsCentre.exists_secOp`, `IsCentre.exists_formOp`: families of linear maps.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas P1soHolChart

/-! ## 1. Cut-off functions of `s` -/

/-- A function of `s`, `0` for `s ≤ a` and `1` for `s ≥ a + 1`. -/
def cutAt (a s : ℝ) : ℝ := Real.smoothTransition (s - a)

lemma contDiff_cutAt (a : ℝ) : ContDiff ℝ ∞ (cutAt a) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma cutAt_zero {a s : ℝ} (hs : s ≤ a) : cutAt a s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cutAt_one {a s : ℝ} (hs : a + 1 ≤ s) : cutAt a s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma neckTheta_cutAt {a : ℝ} (h2 : 2 ≤ a) (h5 : a ≤ 5) : NeckTheta (cutAt a) :=
  ⟨contDiff_cutAt a, fun _ hs => cutAt_zero (hs.trans h2), fun _ hs => cutAt_one (by linarith)⟩

lemma deriv_cutAt_zero {a s : ℝ} (hs : s < a ∨ a + 1 < s) : deriv (cutAt a) s = 0 := by
  rcases hs with hs | hs
  · have : cutAt a =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hs] with r hr using cutAt_zero (le_of_lt hr)
    rw [this.deriv_eq, deriv_const]
  · have : cutAt a =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [lt_mem_nhds hs] with r hr using cutAt_one (le_of_lt hr)
    rw [this.deriv_eq, deriv_const]

lemma contDiff_deriv_cutAt (a : ℝ) : ContDiff ℝ ∞ (deriv (cutAt a)) :=
  (contDiff_infty_iff_deriv.1 (contDiff_cutAt a)).2

section Raise

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type*}
  {k : ℕ} {δ δ' : ℝ} {q : ι → ℝ × ℝ → V}

/-- Cut-off functions with compact support raise the weight. -/
lemma UniHalf.raise (h : UniHalf k δ q) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (h0 : ∀ s, s < 2 ∨ 6 < s → θ s = 0) : UniCyl k δ' fun i x => θ x.1 • q i x := by
  have h1 : UniSmooth (fun (_ : ι) x => (Icc (2 : ℝ) 6).indicator (fun _ => (1 : ℝ)) x.1)
      fun _ (x : ℝ × ℝ) => θ x.1 := by
    have := uniSmooth_cut (ι := ι) hθ (S := Icc (2 : ℝ) 6) isClosed_Icc (fun s hs => h0 s (by
      by_contra h'; push Not at h'; exact hs h')) (a₁ := 1) (a₂ := 7) (c₁ := 0) (c₂ := 0)
      (fun s hs => h0 s (Or.inl (by linarith))) (fun s hs => h0 s (Or.inr (by linarith))) fun _ => 0
    simpa only [sub_zero] using this
  refine ((h _ uniSmooth_halfCut).smul hδ' h1 (fun _ _ => indicator_one_nonneg _ _)
    (K := Real.exp (δ' * 6)) fun i x => ?_).congr fun i x => ?_
  · by_cases hx : x.1 ∈ Icc (2 : ℝ) 6
    · rw [indicator_of_mem hx, one_mul]
      have e1 : wt δ' x ≤ Real.exp (δ' * 6) := by
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hδ')
        rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.2
      have e2 : 1 ≤ wt δ x := Real.one_le_exp (mul_nonneg hδ (abs_nonneg _))
      nlinarith [Real.exp_pos (δ' * 6)]
    · rw [indicator_of_notMem hx, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le (wt_pos _ _).le
  · by_cases hx : 2 ≤ x.1
    · rw [halfCut_one hx, one_smul]
    · rw [h0 _ (Or.inl (not_le.1 hx)), zero_smul, zero_smul]

/-- Functions `θ(s)` which vanish for `s ≤ 2` and are `1` for `s ≥ 6`. -/
lemma UniHalf.cut (h : UniHalf k δ q) (hδ : 0 ≤ δ) {θ : ℝ → ℝ} (hθ : NeckTheta θ) :
    UniCyl k δ fun i x => θ x.1 • q i x := by
  refine h _ ?_
  have := uniSmooth_cut (ι := ι) hθ.smooth (S := Ici (1 : ℝ)) isClosed_Ici
    (fun s hs => hθ.zero s (by rw [mem_Ici, not_le] at hs; linarith)) (a₁ := 2) (a₂ := 6) (c₁ := 0) (c₂ := 1)
    hθ.zero hθ.one fun _ => 0
  simpa only [sub_zero] using this

end Raise

/-! ## 2. The points of the necks -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {JJ : ComplexAlong (E := E) u}

namespace HolAtlas

variable {A : HolAtlas (E := E) X u} {hA : A.IsSeparated} {x x' : nodalPts X} {θ : ℝ → ℝ}

variable (A) in
/-- The points which are not on the open necks `s > 0`. -/
def OffNecks (y : X.S) : Prop := y ∉ nodalPts X ∧ ∀ x p, 0 < p.1 → y ≠ A.neckPt x p

lemma OffNecks.not_mem_farDisc {y : X.S} (hy : A.OffNecks y) : y ∉ farDisc A x := fun h => by
  obtain ⟨h1, h2⟩ := mem_farDisc.1 h
  obtain ⟨p, hp, he, -⟩ := A.eq_neckPt h1 fun h => hy.1 (by rw [h]; exact x.2)
  refine hy.2 x p (lt_of_lt_of_le two_pos (le_of_norm_expPolar_le (T := 2) (he ▸ h2))) hp.symm

lemma OffNecks.eventually {y : X.S} (hy : A.OffNecks y) (hθ : NeckTheta θ) :
    ∀ᶠ z in 𝓝 y, ∀ x, A.neckFn θ x z = 0 :=
  eventually_all.2 fun x => (isCompact_farDisc (A := A) (x := x)).isClosed.isOpen_compl.eventually_mem
    hy.not_mem_farDisc |>.mono fun _ hz => neckFn_off hθ hz

lemma cases_neck (A : HolAtlas (E := E) X u) (y : X.S) : (∃ x : nodalPts X, y = x.1) ∨
    (∃ x p, 0 < p.1 ∧ y = A.neckPt x p) ∨ A.OffNecks y := by
  by_cases h1 : y ∈ nodalPts X
  · exact Or.inl ⟨⟨y, h1⟩, rfl⟩
  by_cases h2 : ∃ x p, 0 < p.1 ∧ y = A.neckPt x p
  · exact Or.inr (Or.inl h2)
  · push Not at h2
    exact Or.inr (Or.inr ⟨h1, h2⟩)

lemma neckFn_pt_ne (hD : A.DisjointNecks) (hθ : NeckTheta θ) (hx : x' ≠ x) {p : ℝ × ℝ} (hp : 0 < p.1) :
    A.neckFn θ x' (A.neckPt x p) = 0 :=
  neckFn_off hθ fun h => hx (hD.eq_of_mem (mem_deep_zero.2
    ⟨(mem_farDisc.1 h).1, (mem_farDisc.1 h).2.trans exp_lt_one'.le⟩) ((neckPt_mem_deep hp.le).2 hp.le))

lemma neckFn_node_self (hθ : NeckTheta θ) : A.neckFn θ x x.1 = 1 := (neckFn_node hθ).self_of_nhds

lemma neckSum_pt (hD : A.DisjointNecks) (hθ : NeckTheta θ) {p : ℝ × ℝ} (hp : 0 < p.1) :
    A.neckSum θ (A.neckPt x p) = θ p.1 := by
  rw [neckSum_eq hθ hD ((neckPt_mem_deep hp.le).2 hp.le), neckFn_pt hp]

lemma neckSum_node (hD : A.DisjointNecks) (hθ : NeckTheta θ) : A.neckSum θ x.1 = 1 := by
  rw [neckSum_eq hθ hD (A.self_mem_deep x 0), neckFn_node_self hθ]

/-! ## 3. Sections and forms placed on the necks -/

variable (A hA JJ) in
/-- The form with the readings `θ g_x` on the necks. -/
def sumForm (θ : ℝ → ℝ) (g : nodalPts X → ℝ × ℝ → E) : Form E X :=
  ∑ x, (A.neckPatch hA x).extForm JJ (A.neckFn θ x) (g x)

variable (A hA) in
/-- The section with the readings `θ (c_x + g_x)` on the necks. -/
def sumSec (θ : ℝ → ℝ) (c : nodalPts X → E) (g : nodalPts X → ℝ × ℝ → E) : Section E X :=
  ∑ x, (A.neckPatch hA x).extSec (A.neckFn θ x) (c x) (g x)

variable {g : nodalPts X → ℝ × ℝ → E} {c : nodalPts X → E}

lemma extForm_of_zero {a : Patch E u} {χ : X.S → ℝ} {G : ℝ × ℝ → E} {y : X.S} (h : χ y = 0) :
    a.extForm JJ χ G y = 0 := Patch.formOf_zero (by rw [h, zero_smul])

lemma extSec_of_zero {a : Patch E u} {χ : X.S → ℝ} {G : ℝ × ℝ → E} {v : E} {y : X.S} (h : χ y = 0) :
    (a.extSec χ v G y : E) = 0 := by
  rw [Patch.extSec, Patch.secOf]
  split_ifs
  · rw [h, zero_smul, map_zero]
  · rfl

lemma formFun_sumForm (hD : A.DisjointNecks) (hθ : NeckTheta θ)
    (hg : ∀ x s t, g x (s, t + 1) = g x (s, t)) {p : ℝ × ℝ} (hp : 0 < p.1) :
    (A.neckPatch hA x).formFun (A.sumForm JJ hA θ g) (A.neckPt x p) = θ p.1 • g x p := by
  have h0 := mem_dom_neckPatch (hA := hA) (x := x) hp.le
  have h1 : A.sumForm JJ hA θ g (A.neckPt x p) =
      (A.neckPatch hA x).extForm JJ (A.neckFn θ x) (g x) (A.neckPt x p) := by
    rw [sumForm, Finset.sum_apply, Finset.sum_eq_single x]
    · exact fun x' _ hne => extForm_of_zero (neckFn_pt_ne hD hθ hne hp)
    · exact fun h => (h (Finset.mem_univ x)).elim
  have h2 : (A.neckPatch hA x).formFun (A.sumForm JJ hA θ g) (A.neckPt x p) =
      (A.neckPatch hA x).formFun ((A.neckPatch hA x).extForm JJ (A.neckFn θ x) (g x)) (A.neckPt x p) := by
    rw [Patch.formFun, h1]; rfl
  rw [h2]
  refine (Patch.formFun_formOf (Patch.pt_mem h0) (Patch.pt_off h0)).trans ?_
  change A.neckFn θ x (A.neckPt x p) • (A.neckPatch hA x).push (g x) ((A.neckPatch hA x).pt p) = _
  rw [neckFn_pt hp, Patch.push_pt (hg x) h0]

lemma sumForm_off (hθ : NeckTheta θ) {y : X.S} (hy : A.OffNecks y) : A.sumForm JJ hA θ g y = 0 := by
  rw [sumForm, Finset.sum_apply]
  exact Finset.sum_eq_zero fun x _ => extForm_of_zero ((hy.eventually hθ).self_of_nhds x)

lemma nv_sumSec (hD : A.DisjointNecks) (hθ : NeckTheta θ)
    (hg : ∀ x s t, g x (s, t + 1) = g x (s, t)) {p : ℝ × ℝ} (hp : 0 < p.1) :
    A.nv (A.sumSec hA θ c g) x p = θ p.1 • (c x + g x p) := by
  have h0 := mem_dom_neckPatch (hA := hA) (x := x) hp.le
  have h1 : (A.sumSec hA θ c g (A.neckPt x p) : E) =
      (A.neckPatch hA x).extSec (A.neckFn θ x) (c x) (g x) (A.neckPt x p) := by
    refine (Finset.sum_apply _ _ _).trans (Finset.sum_eq_single x (fun x' _ hne => ?_) fun h =>
      (h (Finset.mem_univ x)).elim)
    exact extSec_of_zero (neckFn_pt_ne hD hθ hne hp)
  rw [nv, h1]
  refine (Patch.secRead_secOf (a := A.neckPatch hA x) (Patch.pt_mem h0)).trans ?_
  change A.neckFn θ x (A.neckPt x p) • (c x + (A.neckPatch hA x).push (g x) ((A.neckPatch hA x).pt p)) = _
  rw [neckFn_pt hp, Patch.push_pt (hg x) h0]

lemma sumSec_zero {y : X.S} (hy : ∀ x, A.neckFn θ x y = 0) : (A.sumSec hA θ c g y : E) = 0 :=
  (Finset.sum_apply _ _ _).trans (Finset.sum_eq_zero fun x _ => extSec_of_zero (hy x))

lemma sumSec_off (hθ : NeckTheta θ) {y : X.S} (hy : A.OffNecks y) : (A.sumSec hA θ c g y : E) = 0 :=
  sumSec_zero (hy.eventually hθ).self_of_nhds

lemma sumSec_node (hθ : NeckTheta θ) :
    (A.sumSec hA θ c g x.1 : E) = rdInv (A.neckQ x) (u x.1) (c x) := by
  refine (Finset.sum_apply _ _ _).trans ((Finset.sum_eq_single x (fun x' _ hne => ?_) fun h =>
    (h (Finset.mem_univ x)).elim).trans ?_)
  · rw [Patch.extSec, Patch.secOf, if_neg fun hx => hne ?_]
    exact Subtype.ext (Patch.nodal_unique (a := A.neckPatch hA x') (A.neck_mem x') x'.2 hx x.2)
  · refine (if_pos (A.neck_mem x : x.1 ∈ (A.neckPatch hA x).κ.source)).trans ?_
    dsimp only
    rw [neckFn_node_self hθ, Patch.push_node x.2, add_zero, one_smul]
    rfl

/-- Forms are equal if their readings on the necks and their values elsewhere are equal. -/
lemma form_ext {ξ ξ' : Form E X} (hξ : IsForm JJ ξ) (hξ' : IsForm JJ ξ')
    (h1 : ∀ x p, 0 < p.1 → (A.neckPatch hA x).formFun ξ (A.neckPt x p) =
      (A.neckPatch hA x).formFun ξ' (A.neckPt x p)) (h2 : ∀ y, A.OffNecks y → ξ y = ξ' y) : ξ = ξ' := by
  funext y
  rcases A.cases_neck y with ⟨x, rfl⟩ | ⟨x, p, hp, rfl⟩ | hy
  · rw [hξ.node _ x.2, hξ'.node _ x.2]
  · have h0 := mem_dom_neckPatch (hA := hA) (x := x) hp.le
    have hy : A.neckPt x p ∈ (A.neckPatch hA x).κ.source := Patch.pt_mem h0
    have hyn : A.neckPt x p ∉ nodalPts X := Patch.pt_off h0
    have e : ∀ {ζ : Form E X}, IsForm JJ ζ → ζ (A.neckPt x p) = recon (A.neckPatch hA x).κ (A.neckPt x p)
        (-2 * π * (A.neckPatch hA x).κ (A.neckPt x p)) (JJ.J (A.neckPt x p))
        (rdInv (A.neckPatch hA x).ψ (u (A.neckPt x p)) ((A.neckPatch hA x).formFun ζ (A.neckPt x p))) := by
      intro ζ hζ
      rw [Patch.formFun, rdInv_rd (A.neckPatch hA x).mem ((A.neckPatch hA x).image _ hy),
        recon_eq (A.neckPatch hA x).hol hy (Patch.factor_ne hy hyn) (hζ.anti _ hyn)]
    rw [e hξ, e hξ', h1 x p hp]
  · exact h2 y hy

/-- Sections are equal if their readings and their values off the necks are equal. -/
lemma section_ext {η η' : Section E X}
    (h0 : ∀ x : nodalPts X, (η x.1 : E) = η' x.1)
    (h1 : ∀ x p, 0 < p.1 → A.nv η x p = A.nv η' x p) (h2 : ∀ y, A.OffNecks y → (η y : E) = η' y) :
    η = η' := by
  funext y
  rcases A.cases_neck y with ⟨x, rfl⟩ | ⟨x, p, hp, rfl⟩ | hy
  · exact h0 x
  · have hy := A.neck_image x _ (A.neckPt_mem (x := x) hp.le)
    have h3 := congrArg (rdInv (A.neckQ x) (u (A.neckPt x p))) (h1 x p hp)
    rwa [nv, nv, rdInv_rd (A.neckQ_mem x) hy, rdInv_rd (A.neckQ_mem x) hy] at h3
  · exact h2 y hy

/-! ## 4. Readings on the necks -/

variable (A hA) in
/-- The readings of a form on the necks, cut off at `s = 2`. -/
def formReads (ξ : Form E X) (x : nodalPts X) : ℝ × ℝ → E :=
  (A.neckPatch hA x).pull fun y => A.neckFn capCut x y • (A.neckPatch hA x).formFun ξ y

lemma neckTheta_capCut : NeckTheta capCut :=
  ⟨contDiff_capCut, fun _ hs => capCut_zero hs, fun _ hs => capCut_one (by linarith)⟩

lemma neckFn_pt_neg {p : ℝ × ℝ} (h0 : p ∈ (A.neckPatch hA x).dom) (hp : p.1 ≤ 0) :
    A.neckFn θ x ((A.neckPatch hA x).pt p) = 0 := by
  have h2 : A.neck x ((A.neckPatch hA x).pt p) = expPolar p := (A.neckPatch hA x).κ_pt h0
  rw [neckFn, if_neg]
  rintro ⟨-, h3⟩
  rw [h2, norm_expPolar, Real.exp_lt_one_iff] at h3
  nlinarith [Real.pi_pos]

lemma pull_neck_pos {f : X.S → E} {p : ℝ × ℝ} (hp : 0 < p.1) :
    (A.neckPatch hA x).pull (fun y => A.neckFn θ x y • f y) p = θ p.1 • f (A.neckPt x p) := by
  rw [Patch.pull_of_mem (mem_dom_neckPatch hp.le)]
  change A.neckFn θ x (A.neckPt x p) • _ = _
  rw [neckFn_pt hp]; rfl

lemma pull_neck_neg {f : X.S → E} {p : ℝ × ℝ} (hp : p.1 ≤ 0) :
    (A.neckPatch hA x).pull (fun y => A.neckFn θ x y • f y) p = 0 := by
  by_cases h0 : p ∈ (A.neckPatch hA x).dom
  · rw [Patch.pull_of_mem h0, neckFn_pt_neg h0 hp, zero_smul]
  · exact Patch.pull_of_notMem h0

lemma formReads_pos {ξ : Form E X} {p : ℝ × ℝ} (hp : 0 < p.1) :
    A.formReads hA ξ x p = capCut p.1 • (A.neckPatch hA x).formFun ξ (A.neckPt x p) := pull_neck_pos hp

lemma formReads_neg {ξ : Form E X} {p : ℝ × ℝ} (hp : p.1 ≤ 0) : A.formReads hA ξ x p = 0 :=
  pull_neck_neg hp

lemma formReads_lin (r : ℝ) (ξ ξ' : Form E X) :
    A.formReads hA (r • ξ + ξ') = fun x p => r • A.formReads hA ξ x p + A.formReads hA ξ' x p := by
  funext x p
  rcases lt_or_ge 0 p.1 with hp | hp
  · rw [formReads_pos hp, formReads_pos hp, formReads_pos hp]
    simp only [Patch.formFun, Pi.add_apply, Pi.smul_apply, add_apply, smul_apply, map_add, map_smul]
    module
  · rw [formReads_neg hp, formReads_neg hp, formReads_neg hp, smul_zero, add_zero]

variable (A hA) in
/-- **The parametrix on the necks**, as a section over `S`. -/
def parSec {B : Type*} (Z : NeckFamily X E B) (b : B) (ξ : Form E X) : Section E X :=
  A.sumSec hA (cutAt 3) (Z.cst b (A.formReads hA ξ)) fun x p =>
    halfCut p.1 • (Z.par b (A.formReads hA ξ) x p - Z.cst b (A.formReads hA ξ) x)

lemma sumSec_lin (r : ℝ) (c c' : nodalPts X → E) (g g' : nodalPts X → ℝ × ℝ → E) :
    A.sumSec hA θ (r • c + c') (r • g + g') = r • A.sumSec hA θ c g + A.sumSec hA θ c' g' := by
  rw [sumSec, sumSec, sumSec, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Patch.extSec_smul, ← Patch.extSec_add]; rfl

end HolAtlas

/-! ## 5. Bounded families -/

namespace IsCentre

variable {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ) (n : ℕ) {ι : Type*}

/-- **Linear maps into the sections from bounds on the unit ball.** -/
theorem exists_secOp {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Φ : P → V → Section E X} (hl : ∀ p (r : ℝ) v w, Φ p (r • v + w) = r • Φ p v + Φ p w)
    (hb : ∃ (w : P × {v : V // ‖v‖ ≤ 1} → h.sections n) (C : ℝ), (∀ i, ‖w i‖ ≤ C) ∧
      ∀ i, h.secL n (w i) = Φ i.1 i.2) :
    ∃ G : P → V →L[ℝ] h.sections n, (∃ C, ∀ p, ‖G p‖ ≤ C) ∧ ∀ p v, h.secL n (G p v) = Φ p v := by
  obtain ⟨w, C, h1, h2⟩ := hb
  have h0 : ∀ p, Φ p 0 = 0 := fun p => by
    have := hl p 1 0 0
    rw [smul_zero, add_zero, one_smul] at this
    exact left_eq_add.1 this
  obtain ⟨G, h3, h4⟩ := exists_clm_family (h.secL_injective n) (Φ := Φ) (C := C)
    (fun p v w => by have := hl p 1 v w; rwa [one_smul, one_smul] at this)
    (fun p r v => by have := hl p r v 0; rwa [add_zero, h0, add_zero] at this)
    fun p v hv => ⟨w (p, ⟨v, hv⟩), h2 _, h1 _⟩
  exact ⟨G, ⟨_, h3⟩, h4⟩

/-- **Linear maps into the forms from bounds on the unit ball.** -/
theorem exists_formOp {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Φ : P → V → Form E X} (hl : ∀ p (r : ℝ) v w, Φ p (r • v + w) = r • Φ p v + Φ p w)
    (hb : ∃ (w : P × {v : V // ‖v‖ ≤ 1} → h.forms JJ n) (C : ℝ), (∀ i, ‖w i‖ ≤ C) ∧
      ∀ i, h.formL JJ n (w i) = Φ i.1 i.2) :
    ∃ G : P → V →L[ℝ] h.forms JJ n, (∃ C, ∀ p, ‖G p‖ ≤ C) ∧ ∀ p v, h.formL JJ n (G p v) = Φ p v := by
  obtain ⟨w, C, h1, h2⟩ := hb
  have h0 : ∀ p, Φ p 0 = 0 := fun p => by
    have := hl p 1 0 0
    rw [smul_zero, add_zero, one_smul] at this
    exact left_eq_add.1 this
  obtain ⟨G, h3, h4⟩ := exists_clm_family (h.formL_injective (JJ := JJ) n) (Φ := Φ) (C := C)
    (fun p v w => by have := hl p 1 v w; rwa [one_smul, one_smul] at this)
    (fun p r v => by have := hl p r v 0; rwa [add_zero, h0, add_zero] at this)
    fun p v hv => ⟨w (p, ⟨v, hv⟩), h2 _, h1 _⟩
  exact ⟨G, ⟨_, h3⟩, h4⟩

variable {h n}

/-- The readings of a bounded family of forms on all the necks. -/
theorem uniCyl_formReads {w : ι → h.forms JJ n} {C : ℝ} (hw : ∀ i, ‖w i‖ ≤ C) :
    UniCyl (2 + n) (δ n) fun q : ι × nodalPts X => A.formReads h.sep (h.formL JJ n (w q.1)) q.2 :=
  UniCyl.of_cover (κ := nodalPts X) (I := fun _ => ι) (fun x i => (i, x)) (fun q => ⟨q.2, q.1, rfl⟩)
    fun x => h.uniCyl_readForm (a := A.neckPatch h.sep x) (contMDiff_neckFn neckTheta_capCut)
      ((tsupport_neckFn neckTheta_capCut).trans farDisc_sub) n hw

/-- The value of a section at a nodal point, in the chart. -/
def nodeVal (h : IsCentre A δ) (n : ℕ) (v : h.sections n) (x : nodalPts X) : E :=
  secRead u (A.neckQ x) (h.secL n v) x.1

lemma nodeVal_partner (v : h.sections n) (x : nodalPts X) :
    h.nodeVal n v (partner x) = h.nodeVal n v x := by
  have e1 := A.neckQ_pair x (partner x) (pair_mem x)
  have e2 := h.matching _ _ (pair_mem x)
  have e3 : (h.secL n v x.1 : E) = h.secL n v (partner x).1 := h.isMatching_sec _ _ _ (pair_mem x)
  rw [nodeVal, nodeVal, secRead, secRead, ← e1, ← e2, e3]

/-- The readings of a bounded family of sections on all the necks, cut off at `s = 2`. -/
theorem uniCyl_secReads {w : ι → h.sections n} {C : ℝ} (hw : ∀ i, ‖w i‖ ≤ C) :
    UniCyl (3 + n) (δ n) fun (q : ι × nodalPts X) p =>
      capCut p.1 • (A.nv (h.secL n (w q.1)) q.2 p - h.nodeVal n (w q.1) q.2) := by
  refine (UniCyl.of_cover (κ := nodalPts X) (I := fun _ => ι) (fun x i => (i, x))
    (fun q => ⟨q.2, q.1, rfl⟩) (F := fun q => (A.neckPatch h.sep q.2).pull fun y =>
      A.neckFn capCut q.2 y • (secRead u (A.neckQ q.2) (h.secL n (w q.1)) y -
        h.nodeVal n (w q.1) q.2)) fun x => h.uniCyl_read (a := A.neckPatch h.sep x)
        (contMDiff_neckFn neckTheta_capCut) ((tsupport_neckFn neckTheta_capCut).trans farDisc_sub) n hw
        (y₀ := x.1) fun y hy hyn => (Patch.nodal_unique (a := A.neckPatch h.sep x) (A.neck_mem x) x.2 hy
          hyn).symm).congr fun q p => ?_
  rcases lt_or_ge 0 p.1 with hp | hp
  · rw [pull_neck_pos hp]; rfl
  · rw [pull_neck_neg hp, capCut_zero (by linarith), zero_smul]

theorem exists_nodeVal_le {w : ι → h.sections n} {C : ℝ} (hw : ∀ i, ‖w i‖ ≤ C) :
    ∃ C', ∀ i x, ‖h.nodeVal n (w i) x‖ ≤ C' := by
  choose D hD using fun x : nodalPts X => h.exists_value_le n hw x.1
  refine ⟨∑ x : nodalPts X, ‖rd (A.neckQ x) (u x.1)‖ * |D x|, fun i x => ?_⟩
  refine (((rd (A.neckQ x) (u x.1)).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((hD x i).trans (le_abs_self _)) (norm_nonneg _))).trans ?_
  exact Finset.single_le_sum (f := fun x : nodalPts X => ‖rd (A.neckQ x) (u x.1)‖ * |D x|)
    (fun _ _ => mul_nonneg (norm_nonneg _) (abs_nonneg _)) (Finset.mem_univ x)

/-- The readings on the necks are differentiable. -/
lemma differentiableAt_nv (v : h.sections n) (x : nodalPts X) {p : ℝ × ℝ} (hp : 0 < p.1) :
    DifferentiableAt ℝ (A.nv (h.secL n v) x) p :=
  (HolAtlas.hasFDerivAt_nv h.smooth (h.nonneg n) (h.lt n) ((h.secClass_secL n v).mono
    (Nat.le_add_right 3 n) (h.nonneg n) le_rfl) h.sep x hp.le).1.differentiableAt (by simp)

/-- **Forms with given readings on all the necks.** -/
theorem exists_sumForm {g : ι → nodalPts X → ℝ × ℝ → E}
    (hg : UniCyl (2 + n) (δ n) fun q : ι × nodalPts X => g q.1 q.2) :
    ∃ (w : ι → h.forms JJ n) (C : ℝ), (∀ i, ‖w i‖ ≤ C) ∧
      ∀ i, h.formL JJ n (w i) = A.sumForm JJ h.sep capCut (g i) := by
  choose w C h1 h2 using fun x : nodalPts X => h.exists_placeForm JJ (a := A.neckPatch h.sep x)
    (contMDiff_neckFn (A := A) (x := x) neckTheta_capCut)
    ((tsupport_neckFn neckTheta_capCut).trans farDisc_sub) n (hg.reindex fun i : ι => (i, x))
  refine ⟨fun i => ∑ x, w x i, ∑ x, C x, fun i => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun x _ => h1 x i), fun i => ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => h2 x i

/-- **Sections with given readings on all the necks.** -/
theorem exists_sumSec {θ : ℝ → ℝ} (hθ : NeckTheta θ) {g : ι → nodalPts X → ℝ × ℝ → E}
    (hg : UniCyl (3 + n) (δ n) fun q : ι × nodalPts X => g q.1 q.2) {c : ι → nodalPts X → E}
    (hc : ∀ i x, c i (partner x) = c i x) {B : ℝ} (hB : ∀ i x, ‖c i x‖ ≤ B) :
    ∃ (w : ι → h.sections n) (C : ℝ), (∀ i, ‖w i‖ ≤ C) ∧
      ∀ i, h.secL n (w i) = A.sumSec h.sep θ (c i) (g i) :=
  h.exists_place n (P := A.neckPatch h.sep) (fun x => A.neck_mem x) (fun x y hxy => A.neckQ_pair x y hxy)
    (fun x => contMDiff_neckFn hθ) (fun x => (tsupport_neckFn hθ).trans farDisc_sub)
    (fun x => neckFn_node hθ) (fun x => hg.reindex fun i : ι => (i, x))
    (fun i x y hxy => by rw [mem_nodes_iff.1 hxy, hc]) hB

end IsCentre

end GWMemoir.General
