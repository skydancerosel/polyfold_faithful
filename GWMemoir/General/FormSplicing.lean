import GWMemoir.General.SectionSplicing
import GWMemoir.General.HatSplicing
import GWMemoir.General.FormSpaceDense

/-!
# The hat splicing on the `(0,1)`-forms along a map of a nodal surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.5, p. 54 (the hat gluing of
a complex anti-linear form along `u`, through its value on `∂_s` in holomorphic polar coordinates),
and §3.6, p. 92: the projection `ρ_a` on the space `F` of the forms of class `(2, δ₀)`.

`X` is an arbitrary nodal surface, `u : S → Q` a continuous map, `𝒥` a complex structure along `u`
(in the memoir `𝒥 = J ∘ u`), `A` a holomorphic atlas along `u`.

* `HolAtlas.formVal ξ x`: the value `Tψ ξ(∂_s)` in polar coordinates at the nodal point `x`.
* `antiExt`: the complex anti-linear map with a given value on a tangent vector.
* **`HolAtlas.projForm`**, the form `ρ_a ξ`: on the part `s ≥ R/2 - 1` of the neck at a nodal point
  with `a ≠ 0` it is the anti-linear form whose value on `∂_s` is given by formula (2.12); elsewhere
  it is `ξ`.  No order of the nodal pairs enters.
* `projForm_eq_self_of_near`; `formVal_projForm`, `formVal_projForm_zero`;
  **`isAnti_projForm`**: `ρ_a ξ` is complex anti-linear.
* **`isFormRep_projForm`**: the local representatives of `ρ_a ξ` (`IsFormRep`) are `ρ_a` of those of
  `ξ`.
* **`isForm_projForm`**: `ρ_a ξ` is again continuous and anti-linear off the nodes.
* **`formSpace_invariant`**: the space `F = H^{2,δ₀}(S, Λ^{0,1} ⊗ u^*TQ)` (`HolAtlas.formSpace`) is
  invariant under `ρ_a`, `|a| < r`; `formProj_order`: `ρ_a` does not depend on the order of the
  nodal pairs.
* `HolAtlas.FormsDense`: the density of the smooth points, by which `F` is an sc-Banach space;
  `formsDense_of_isSeparated`: it holds for every separated atlas.
* **`HolAtlas.formSplicing`**: the sc-smooth splicing `(ρ, F, {|a| < r})`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory Module Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa glLength glTwist)
open P1soHolChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-! ## 1. The anti-linear map with a given value -/

/-- **The complex anti-linear map** `T_yS → T_{u(y)}Q` with the value `e` on the tangent vector
whose coordinate is `c`: `h ↦ Re(κ_* h / c) e - Im(κ_* h / c) K e`. -/
def antiExt (X : NodalSurface m) (κ : OpenPartialHomeomorph X.S ℂ) (y : X.S) (c : ℂ)
    (K : E →L[ℝ] E) (e : E) : E2 →L[ℝ] E :=
  (Complex.reCLM.smulRight e - Complex.imCLM.smulRight (K e)).comp
    (((ContinuousLinearMap.mul ℝ ℂ) c⁻¹).comp (X.areaMD κ y))

lemma antiExt_apply (κ : OpenPartialHomeomorph X.S ℂ) (y : X.S) (c : ℂ) (K : E →L[ℝ] E) (e : E)
    (h : E2) : antiExt X κ y c K e h = cmat (c⁻¹ * X.areaMD κ y h) K e := rfl

lemma antiExt_Dsymm {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) {z : ℂ}
    (hz : z ∈ κ.target) {c : ℂ} (hc : c ≠ 0) (K : E →L[ℝ] E) (e : E) :
    antiExt X κ (κ.symm z) c K e (Dsymm κ z c) = e := by
  rw [antiExt_apply, hκ.D_Dsymm hz, inv_mul_cancel₀ hc, cmat_one]; rfl

lemma antiExt_anti {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) {y : X.S}
    (hy : y ∈ κ.source) (c : ℂ) {K : E →L[ℝ] E} (hK : ∀ v, K (K v) = -v) (e : E) (v : E2) :
    antiExt X κ y c K e (X.j.J y v) = -K (antiExt X κ y c K e v) := by
  rw [antiExt_apply, antiExt_apply, hκ.holo y hy]
  have h : ∀ d : ℂ, cmat (c⁻¹ * (Complex.I * d)) K e = -K (cmat (c⁻¹ * d) K e) := fun d => by
    rw [show c⁻¹ * (Complex.I * d) = Complex.I * (c⁻¹ * d) by ring, ← cmat_mul hK, cmat_apply]
    simp
  exact h _

namespace HolAtlas

variable (A : HolAtlas (E := E) X u) (JJ : ComplexAlong (E := E) u)

/-! ## 2. The form `ρ_a ξ` -/

/-- **The value of `ξ` on `∂_s`** in polar coordinates at the nodal point `x`, read in the chart of
`Q`. -/
def formVal (ξ : Form E X) (x : nodalPts X) : ℝ × ℝ → E := polarRead u (A.neck x) (A.neckQ x) ξ

lemma formVal_apply (ξ : Form E X) (x : nodalPts X) (p : ℝ × ℝ) :
    A.formVal ξ x p = rd (A.neckQ x) (u (A.neckPt x p))
      (ξ (A.neckPt x p) (Dsymm (A.neck x) (expPolar p) (dPolar p))) := rfl

lemma formVal_periodic (ξ : Form E X) (x : nodalPts X) (s t : ℝ) :
    A.formVal ξ x (s, t + 1) = A.formVal ξ x (s, t) := by
  simp only [formVal_apply, neckPt, dPolar, expPolar_add_one]

lemma formVal_add (ξ ζ : Form E X) (x : nodalPts X) (p : ℝ × ℝ) :
    A.formVal (ξ + ζ) x p = A.formVal ξ x p + A.formVal ζ x p := by
  simp only [formVal_apply, Pi.add_apply, add_apply, map_add]

lemma formVal_smul (c : ℝ) (ξ : Form E X) (x : nodalPts X) (p : ℝ × ℝ) :
    A.formVal (c • ξ) x p = c • A.formVal ξ x p := by
  simp only [formVal_apply, Pi.smul_apply, smul_apply, map_smul]

variable (β : ℝ → ℝ) (a : X.nodes → ℂ) (ξ : Form E X)

/-- The value of `ρ_a ξ` on `∂_s` on the neck at `x`: formula (2.12). -/
def formFormula (x : nodalPts X) : ℝ × ℝ → E :=
  hatFormula β (lenAt a x) (glTwist (a (nodeOf x))) (A.formVal ξ x) (A.formVal ξ (partner x))

/-- The anti-linear form on the coordinate disc at `x` with these values. -/
def formCap (x : nodalPts X) (z : X.S) : E2 →L[ℝ] E :=
  antiExt X (A.neck x) z (-2 * Real.pi * A.neck x z) (JJ.J z)
    (rdInv (A.neckQ x) (u z) (A.formFormula β a ξ x (logE (A.neck x z))))

open Classical in
/-- **The form `ρ_a ξ`.** -/
def projForm : Form E X := fun z =>
  if h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.deep x (lenAt a x / 2 - 1) ∧ z ≠ x.1 then
    A.formCap JJ β a ξ h.choose z else ξ z

variable {A JJ β a ξ}

lemma formFormula_periodic (x : nodalPts X) (s t : ℝ) :
    A.formFormula β a ξ x (s, t + 1) = A.formFormula β a ξ x (s, t) :=
  hatFormula_periodic (A.formVal_periodic ξ x) (A.formVal_periodic ξ (partner x)) s t

lemma projForm_of_not {z : X.S}
    (hz : ∀ x, a (nodeOf x) ≠ 0 → z ∉ A.deep x (lenAt a x / 2 - 1)) :
    A.projForm JJ β a ξ z = ξ z := dif_neg fun ⟨x, h1, h2, _⟩ => hz x h1 h2

section Small

variable {σ : ℝ} {T : Set X.S} (hD : A.DeepNecks σ T) (hs : SmallFor σ a) (hβ : IsCutoff β)

include hD hs in
lemma projForm_of_mem {x : nodalPts X} (ha : a (nodeOf x) ≠ 0) {z : X.S}
    (hz : z ∈ A.deep x (lenAt a x / 2 - 1)) (hzx : z ≠ x.1) :
    A.projForm JJ β a ξ z = A.formCap JJ β a ξ x z := by
  have h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.deep x (lenAt a x / 2 - 1) ∧ z ≠ x.1 := ⟨x, ha, hz, hzx⟩
  have hx : h.choose = x := by
    have h1 := h.choose_spec
    exact hD.eq_of_mem (deep_mono (hD.nonneg.trans (hs.le_len h1.1)) h1.2.1)
      (deep_mono (hs.le_len ha) hz)
  rw [projForm, dif_pos h, hx]

include hs in
/-- `ρ_a ξ = ξ` outside the parts `s ≥ σ` of the necks. -/
theorem projForm_eq_self_of_near {z : X.S} (hz : ∀ x, z ∉ A.deep x σ) :
    A.projForm JJ β a ξ z = ξ z := projForm_of_not fun x ha h =>
  hz x (deep_mono (hs.le_len ha) h)

include hD hs in
/-- `ρ_a ξ = ξ` on the coordinate disc of a nodal point with `a = 0`. -/
lemma projForm_of_zero {x : nodalPts X} (ha : a (nodeOf x) = 0) {z : X.S} (hz : z ∈ A.deep x 0) :
    A.projForm JJ β a ξ z = ξ z := projForm_of_not fun x' ha' h => by
  have := hD.eq_of_mem hz (deep_mono (hs.le_len ha') h)
  subst this; exact ha' ha

include hD hs hβ in
/-- **The value of `ρ_a ξ` on `∂_s`** at a nodal point with `a ≠ 0`: formula (2.12). -/
theorem formVal_projForm {x : nodalPts X} (ha : a (nodeOf x) ≠ 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    A.formVal (A.projForm JJ β a ξ) x p = A.formFormula β a ξ x p := by
  have hw : expPolar p ∈ (A.neck x).target := A.mem_neck_target hp
  have hn : A.neck x (A.neckPt x p) = expPolar p := (A.neck x).right_inv hw
  by_cases h : A.neckPt x p ∈ A.deep x (lenAt a x / 2 - 1)
  · rw [formVal_apply, projForm_of_mem hD hs ha h (A.neckPt_ne hp), formCap, hn]
    have h2 : (-2 * Real.pi * expPolar p : ℂ) = dPolar p := rfl
    have h3 : dPolar p ≠ 0 := by
      rw [dPolar]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        (expPolar_ne_zero p)
    rw [h2]
    have h4 := antiExt_Dsymm (A.neck_hol x) hw h3 (JJ.J (A.neckPt x p))
      (rdInv (A.neckQ x) (u (A.neckPt x p)) (A.formFormula β a ξ x (logE (expPolar p))))
    refine (congrArg (rd (A.neckQ x) (u (A.neckPt x p))) h4).trans ?_
    rw [rd_rdInv (A.neckQ_mem x) (A.neck_image x _ (A.neckPt_mem hp)),
      comp_logE_expPolar (formFormula_periodic x)]
  · have h1 : p.1 ≤ lenAt a x / 2 - 1 := by
      by_contra hc; exact h ((neckPt_mem_deep hp).2 (not_le.1 hc).le)
    rw [formVal_apply, projForm_of_not, formFormula, hatFormula_near hβ h1]
    · rfl
    · intro x' ha' h'
      have := hD.eq_of_mem ((neckPt_mem_deep hp).2 hp) (deep_mono (hs.le_len ha') h')
      subst this; exact h h'

include hD hs in
lemma formVal_projForm_zero {x : nodalPts X} (ha : a (nodeOf x) = 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    A.formVal (A.projForm JJ β a ξ) x p = A.formVal ξ x p := by
  rw [formVal_apply, projForm_of_zero hD hs ha ((neckPt_mem_deep hp).2 hp)]; rfl

/-- **`ρ_a ξ` is complex anti-linear** where `ξ` is. -/
theorem isAnti_projForm {z : X.S} (h : JJ.IsAnti ξ z) : JJ.IsAnti (A.projForm JJ β a ξ) z := by
  intro v
  by_cases hz : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.deep x (lenAt a x / 2 - 1) ∧ z ≠ x.1
  · have e : A.projForm JJ β a ξ z = A.formCap JJ β a ξ hz.choose z := dif_pos hz
    rw [e]
    exact antiExt_anti (A.neck_hol _) hz.choose_spec.2.1.1 _ (JJ.sq z) _ v
  · have e : A.projForm JJ β a ξ z = ξ z := dif_neg hz
    rw [e]; exact h v

end Small

/-! ## 3. The representatives -/

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

variable (A δ h0 hmono) in
/-- The blocks of the forms for the atlas `A`. -/
abbrev formBlockSpace : ScBanach :=
  FormBlocks (A.ι × Fin (finrank ℝ E)) (Fin (finrank ℝ E)) X δ h0 hmono

/-- This is the block space of `GWMemoir.General.FormSpace`. -/
lemma formBlockSpace_eq : A.formBlockSpace δ h0 hmono = A.formBlocks δ h0 hmono := rfl

variable (A δ h0 hmono) in
/-- **The projection `ρ_a`** on the tuples of representatives of the forms. -/
def formProj (o : NodeOrder X) (hβ : IsCutoff β) (a : X.nodes → ℂ) :
    (A.formBlocks δ h0 hmono) 0 →L[ℝ] (A.formBlocks δ h0 hmono) 0 :=
  hatProj (D := A.ι × Fin (finrank ℝ E)) (K := Fin (finrank ℝ E)) δ h0 hmono o hβ a

variable {o : NodeOrder X} {hβ : IsCutoff β} {σ : ℝ} {T : Set X.S}

/-- **The local representatives of `ρ_a ξ`** are `ρ_a` of those of `ξ`. -/
theorem isFormRep_projForm (hD : A.DeepNecks σ T) (hs : SmallFor σ a)
    {v : (A.formBlocks δ h0 hmono) 0} (hv' : IsFormRep ξ v) :
    IsFormRep (A.projForm JJ β a ξ) (A.formProj δ h0 hmono o hβ a v) := by
  -- the relation in terms of the blocks of `hatProj`
  have key : ∀ (ζ : Form E X) (w : (A.formBlockSpace δ h0 hmono) 0),
      IsFormRep ζ (show (A.formBlocks δ h0 hmono) 0 from w) ↔
      (∀ i k, (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) (w.1 (i, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        A.discForm i k ζ) ∧
      ∀ x k, IsFormNeckBlock (fun p => crd k (A.formVal ζ x p)) (formNeck w x k) :=
    fun _ _ => Iff.rfl
  have hv := (key ξ v).1 hv'
  refine (key _ (hatProj δ h0 hmono o hβ a v)).2 ?_
  clear key
  constructor
  · intro i k
    have e1 : (hatProj δ h0 hmono o hβ a v).1 (i, k) = v.1 (i, k) :=
      congrFun (hatProj_fst δ h0 hmono o hβ a v) (i, k)
    have e2 : A.discForm i k (A.projForm JJ β a ξ) = A.discForm i k ξ := by
      funext p
      by_cases hp : discCut p = 0
      · simp only [discForm, hp, zero_mul]
      · simp only [discForm, paramRead]
        have e3 : A.projForm JJ β a ξ ((A.disc i).symm (stripDisc p)) =
            ξ ((A.disc i).symm (stripDisc p)) :=
          projForm_eq_self_of_near hs fun x => hD.disc i p x hp
        rw [e3]
    rw [e1, e2]; exact hv.1 i k
  · intro x k
    have hper : ∀ (y : nodalPts X) (s t : ℝ),
        crd k (A.formVal ξ y (s, t + 1)) = crd k (A.formVal ξ y (s, t)) := fun y s t => by
      rw [A.formVal_periodic]
    have key : ∀ w : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0), a (nodeOf x) ≠ 0 →
        IsFormNeckBlock (hatFormula β (lenAt a x) (glTwist (a (nodeOf x)))
          (fun p => crd k (A.formVal ξ x p)) fun p => crd k (A.formVal ξ (partner x) p)) w →
        IsFormNeckBlock (fun p => crd k (A.formVal (A.projForm JJ β a ξ) x p)) w := by
      intro w ha hw
      refine hw.trans (Eventually.of_forall fun p => ?_)
      change _ = Real.smoothTransition p.1 * _
      rcases le_or_gt p.1 0 with hp | hp
      · simp only [Real.smoothTransition.zero_of_nonpos hp, zero_mul]
      · refine congrArg (Real.smoothTransition p.1 * ·) ?_
        change _ = crd k (A.formVal (A.projForm JJ β a ξ) x p)
        rw [formVal_projForm hD hs hβ ha hp.le, formFormula]
        exact (hatFormula_map (crd k : E →ₗ[ℝ] ℝ) p).symm
    have key0 : a (nodeOf x) = 0 →
        formNeck (hatProj δ h0 hmono o hβ a v) x k = formNeck v x k →
        IsFormNeckBlock (fun p => crd k (A.formVal (A.projForm JJ β a ξ) x p))
          (formNeck (hatProj δ h0 hmono o hβ a v) x k) := by
      intro ha h
      rw [h]
      refine (hv.2 x k).trans (Eventually.of_forall fun p => ?_)
      change Real.smoothTransition p.1 * _ = Real.smoothTransition p.1 * _
      rcases le_or_gt p.1 0 with hp | hp
      · rw [Real.smoothTransition.zero_of_nonpos hp, zero_mul, zero_mul]
      · simp only [formVal_projForm_zero hD hs ha hp.le]
    obtain ⟨n, hn⟩ := o.exists_eq x
    rcases hn with rfl | rfl
    · by_cases ha : a (nodeOf (o.fst n)) = 0
      · exact key0 ha (hatProj_neck_zero (by rwa [o.nodeOf_fst] at ha) v k).1
      · refine key _ ha ?_
        have ha' : a n ≠ 0 := by rwa [o.nodeOf_fst] at ha
        have h := (hatProj_neck (o := o) (hβ := hβ) ha' (hs n).1 (hper (o.fst n)) (hper (o.snd n))
          (hv.2 (o.fst n) k) (hv.2 (o.snd n) k)).1
        rw [lenAt, o.nodeOf_fst, o.partner_fst]
        exact h
    · by_cases ha : a (nodeOf (o.snd n)) = 0
      · exact key0 ha (hatProj_neck_zero (by rwa [o.nodeOf_snd] at ha) v k).2
      · refine key _ ha ?_
        have ha' : a n ≠ 0 := by rwa [o.nodeOf_snd] at ha
        have h := (hatProj_neck (o := o) (hβ := hβ) ha' (hs n).1 (hper (o.fst n)) (hper (o.snd n))
          (hv.2 (o.fst n) k) (hv.2 (o.snd n) k)).2
        rw [lenAt, o.nodeOf_snd, o.partner_snd]
        exact h

/-! ## 4. Continuity -/

/-- The value on `∂_s` of a continuous form is continuous on the neck. -/
lemma isNeckFun_formVal (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hA : A.IsSeparated)
    (hξ : IsForm JJ ξ) (x : nodalPts X) : IsNeckFun (A.formVal ξ x) :=
  ⟨A.formVal_periodic ξ x, fun _ hp =>
    (continuousAt_neck_read hu hA hξ x (le_of_lt hp.1)).continuousWithinAt⟩

include hβ in
lemma isNeckFun_formFormula (hs : SmallFor σ a) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hA : A.IsSeparated) (hξ : IsForm JJ ξ) {x : nodalPts X} (ha : a (nodeOf x) ≠ 0) :
    IsNeckFun (A.formFormula β a ξ x) := by
  have h := isNeckFun_formVal hu hA hξ (partner x)
  exact isNeckFun_neckFormula hβ (hs.four_le ha) 0 (isNeckFun_formVal hu hA hξ x)
    ⟨fun s t => congrArg Neg.neg (h.periodic s t), h.cont.neg⟩

include hβ in
/-- **`ρ_a ξ` is a `(0,1)`-form along `u`**: anti-linear and continuous off the nodes. -/
theorem isForm_projForm (hD : A.DeepNecks σ T) (hs : SmallFor σ a)
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hA : A.IsSeparated) (hξ : IsForm JJ ξ) :
    IsForm JJ (A.projForm JJ β a ξ) where
  anti y hy := isAnti_projForm (hξ.anti y hy)
  node y hy := by
    have h : A.projForm JJ β a ξ y = ξ y := dif_neg (by
      rintro ⟨x, -, hz, hne⟩
      exact hne (congrArg Subtype.val (hA x ⟨y, hy⟩ hz.1)))
    rw [h, hξ.node y hy]
  cont y hy := by
    by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ y ∈ (A.neck x).source ∧ ‖A.neck x y‖ < 1
    · obtain ⟨x, ha, hys, hy1⟩ := h
      have hyQ := A.neck_image x y hys
      have hw0 : ∀ z ∈ (A.neck x).source, z ≠ x.1 → A.neck x z ≠ 0 := fun z hz hzx e =>
        hzx ((A.neck x).injOn hz (A.neck_mem x) (e.trans (A.neck_zero x).symm))
      have hyx : y ≠ x.1 := fun e => hy (e ▸ x.2)
      have hc : ContinuousAt (A.neck x) y := (A.neck x).continuousAt hys
      refine ⟨A.neck x, A.neck_hol x, hys, A.neckQ x, A.neckQ_mem x, hyQ, ?_⟩
      have hF := (isNeckFun_formFormula (hβ := hβ) hs hu hA hξ ha).continuousAt_logE
        (hw0 y hys hyx) hy1
      have h1 : ContinuousAt (fun z => A.formFormula β a ξ x (logE (A.neck x z))) y :=
        ContinuousAt.comp (g := fun w => A.formFormula β a ξ x (logE w)) hF hc
      have h2 : ContinuousAt (JJ.mat (A.neckQ x)) y :=
        (JJ.smooth y _ (A.neckQ_mem x) hyQ).continuousAt
      have hpi : (-2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
      have h3 : ContinuousAt (fun z => (-2 * Real.pi * A.neck x z : ℂ)⁻¹) y :=
        (continuousAt_const.mul hc).inv₀ (mul_ne_zero hpi (hw0 y hys hyx))
      have h4 : ContinuousAt (fun z => cmat (-2 * Real.pi * A.neck x z : ℂ)⁻¹
          (JJ.mat (A.neckQ x) z) (A.formFormula β a ξ x (logE (A.neck x z)))) y :=
        (ContinuousAt.comp (f := fun z => ((-2 * Real.pi * A.neck x z : ℂ)⁻¹, JJ.mat (A.neckQ x) z))
          (g := fun q : ℂ × (E →L[ℝ] E) => cmat q.1 q.2) contDiff_cmat.continuous.continuousAt
          (h3.prodMk h2)).clm_apply h1
      refine h4.congr ?_
      filter_upwards [(A.neck x).open_source.mem_nhds hys, hc.norm.eventually (gt_mem_nhds hy1),
        eventually_off hy] with z hz hz1 hzn
      have hzx : z ≠ x.1 := fun e => hzn (e ▸ x.2)
      have hw := hw0 z hz hzx
      have e1 : expPolar (logE (A.neck x z)) = A.neck x z := expPolar_logE hw
      have e2 : (A.neck x).symm (expPolar (logE (A.neck x z))) = z := by
        rw [e1, (A.neck x).left_inv hz]
      have hp : 0 ≤ (logE (A.neck x z)).1 := (logE_fst_pos hw hz1).le
      have h5 := formRead_eq (JJ := JJ) (e := expPolar) (e' := dPolar)
        (p := logE (A.neck x z)) (ξ := A.projForm JJ β a ξ) (A.neck_hol x) (A.neckQ_mem x)
        (by rw [e1]; exact (A.neck x).map_source hz) (by rw [e2]; exact A.neck_image x z hz)
        (by rw [dPolar, e1]; exact mul_ne_zero hpi hw)
        (by rw [e2]; exact isAnti_projForm (hξ.anti z hzn))
      have h6 : paramRead u (A.neck x) (A.neckQ x) expPolar dPolar (A.projForm JJ β a ξ)
          (logE (A.neck x z)) = A.formFormula β a ξ x (logE (A.neck x z)) :=
        formVal_projForm hD hs hβ ha hp
      rw [e2, h6, dPolar, e1] at h5
      exact h5.symm
    · obtain ⟨κ, hκ, hyκ, ψ, hψ, hyψ, h1⟩ := hξ.cont y hy
      refine ⟨κ, hκ, hyκ, ψ, hψ, hyψ, h1.congr ?_⟩
      have h2 : ∀ᶠ z in 𝓝 y, ∀ x, a (nodeOf x) ≠ 0 → z ∉ A.deep x (lenAt a x / 2 - 1) := by
        refine eventually_all.2 fun x => ?_
        by_cases ha : a (nodeOf x) = 0
        · exact Eventually.of_forall fun _ h' => absurd ha h'
        · have hR := hs.four_le ha
          have hy' : y ∉ A.deep x (lenAt a x / 2 - 1) := fun h' => h ⟨x, ha, h'.1,
            h'.2.trans_lt (Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos]))⟩
          filter_upwards [(isCompact_deep (A := A) (x := x) (σ := lenAt a x / 2 - 1)
            (by linarith)).isClosed.isOpen_compl.mem_nhds hy'] with z hz _ using hz
      filter_upwards [h2] with z hz
      rw [formRead, formRead, projForm_of_not hz]

/-! ## 5. The splicing on the space of the forms -/

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

variable (A JJ δ h0 hmono) in
/-- The space `H^{2,δ₀}(S, Λ^{0,1} ⊗ u^*TQ)` of the forms, `HolAtlas.formSpace`, in the space of the
blocks. -/
abbrev formSub : Submodule ℝ ((A.formBlockSpace δ h0 hmono) 0) := A.formSpace JJ δ h0 hmono hu

/-- **The space `F` of the forms is invariant under `ρ_a`, `|a| < r`.** -/
theorem formSpace_invariant (hA : A.IsSeparated) (hD : A.DeepNecks σ T) :
    HatInvariant δ h0 hmono o hβ (A.formSub JJ δ h0 hmono hu) (neckRadius σ) := by
  rintro a ha v ⟨ξ, hξ, hv⟩
  have hs := smallFor_of_lt ha
  exact ⟨A.projForm JJ β a ξ, isForm_projForm (hβ := hβ) hD hs hu hA hξ,
    isFormRep_projForm hD hs hv⟩

/-- **`ρ_a` does not depend on the order of the nodal pairs** on the space of the forms. -/
theorem formProj_order (hD : A.DeepNecks σ T) (o' : NodeOrder X) {a : X.nodes → ℂ}
    (ha : ‖a‖ < neckRadius σ) {v : (A.formBlocks δ h0 hmono) 0}
    (hv : v ∈ A.formSpace JJ δ h0 hmono hu) :
    A.formProj δ h0 hmono o hβ a v = A.formProj δ h0 hmono o' hβ a v := by
  obtain ⟨ξ, -, hr⟩ := hv
  have hs := smallFor_of_lt ha
  exact (isFormRep_projForm (JJ := JJ) (o := o) hD hs hr).unique
    (isFormRep_projForm (JJ := JJ) (o := o') hD hs hr)

variable (JJ δ h0 hmono) in
/-- **The smooth points are dense in the space of the forms**, on every level: the levels
`H^{2+m,δ_m}` form an sc-structure. -/
def FormsDense (A : HolAtlas (E := E) X u) : Prop :=
  (A.formBlockSpace δ h0 hmono).IsScSubspace (A.formSub JJ δ h0 hmono hu)

/-- The density holds for every separated atlas (`HolAtlas.formsDense`). -/
theorem formsDense_of_isSeparated (hA : A.IsSeparated) : FormsDense JJ δ h0 hmono hu A :=
  formsDense hu hA JJ

variable (JJ o hβ) in
/-- **The sc-smooth splicing `(ρ, F, {|a| < r})`** of all the nodes on the space of the forms, for
`r ≤ neckRadius σ`. -/
def formSplicing (hd : FormsDense JJ δ h0 hmono hu A) (hA : A.IsSeparated)
    (hD : A.DeepNecks σ T) {r : ℝ} (hr : r ≤ neckRadius σ) :
    ScSplicing (ScBanach.const (X.nodes → ℂ))
      ((A.formBlockSpace δ h0 hmono).ofSubspace hd) univ :=
  hatSubspaceSplicing (o := o) (hβ := hβ) hd (hr.trans (neckRadius_le σ))
    ((formSpace_invariant hu hA hD).mono hr)

lemma formSplicing_proj_val (hd : FormsDense JJ δ h0 hmono hu A) (hA : A.IsSeparated)
    (hD : A.DeepNecks σ T) {r : ℝ} (hr : r ≤ neckRadius σ) {a : X.nodes → ℂ} (ha : ‖a‖ < r)
    (v : ((A.formBlockSpace δ h0 hmono).ofSubspace hd) 0) :
    ((formSplicing JJ o hβ hu hd hA hD hr).proj a v).1 = hatProj δ h0 hmono o hβ a v.1 :=
  hatSubspaceSplicing_proj_val hd _ _ ha v

end HolAtlas

end GWMemoir.General
