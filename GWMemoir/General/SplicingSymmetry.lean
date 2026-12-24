import GWMemoir.General.TotalGluing
import GWMemoir.General.FormSplicing
import GWMemoir.General.DiskSymmetry

/-!
# The splicings and the automorphisms of the domain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, pp. 17–18 (the numbers
`σ_{x,y}(g)` and the action `g ∗ a` on the gluing parameters), §3.3, p. 68, and §3.6, p. 93: the
action `g ∗ (a, v, η, ξ) = (g ∗ a, g ∗ v, η ∘ g⁻¹, ξ ∘ Tg⁻¹)`, for which the splicing cores are
invariant.

Here `g : X.Iso Y` is an isomorphism between two noded Riemann surfaces with `u' ∘ g = u`; an
automorphism of a stable map is the case `X = Y`, `u = u'`, `A = A'`.

## Main results

* `NeckMap g A A' ρ`: `g` maps the coordinate disc at `x` onto the one at `g(x)` as the rotation by
  `ρ_x`, `|ρ_x| = 1`, and the charts of `Q` at `x` and `g(x)` agree.  `NeckMap.of_mapsDisks`: this
  holds for the disc coordinates of small disc structures and `g` mapping discs to discs, with
  `ρ_x = rot g x`.
* `Twisted ρ a b`: `b_{g(x),g(y)} = ρ_x ρ_y a_{x,y}`, that is `b = g ∗ a`; `twisted_mapN`.
* `pushSec g η = η ∘ g⁻¹`, `pushForm g ξ = ξ ∘ Tg⁻¹`.
* **`projSec_pushSec`**: `π_{g ∗ a}(η ∘ g⁻¹) = (π_a η) ∘ g⁻¹`; `isRep_projSec_pushSec`: the same for
  the representatives.
* **`totalGlue_pushSec_neck`**, `totalGlue_pushSec_core`: the gluing `⊕_a` is equivariant.
* **`projForm_pushForm`**: `ρ_{g ∗ a}(ξ ∘ Tg⁻¹) = (ρ_a ξ) ∘ Tg⁻¹`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa F3 glLength glTwist)
open P1soHolChart

/-! ## 1. The formulas under rotations -/

section Rotations

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {β : ℝ → ℝ} {R ϑ ϑ' τ τ' : ℝ} {n : ℤ}
  {Gx Gy Gx' Gy' : ℝ × ℝ → V} {M : V}

lemma reflect_shift (hy' : ∀ s t, Gy' (s, t + 1) = Gy' (s, t)) (hϑ : ϑ' = ϑ + τ + τ' + n)
    (s t : ℝ) : Gy' (s, ϑ' - (t + τ)) = Gy' (s, (ϑ - t) + τ') := by
  have h : Function.Periodic (fun t => Gy' (s, t)) 1 := hy' s
  have h1 := h.int_mul n ((ϑ - t) + τ')
  rw [show ϑ' - (t + τ) = (ϑ - t) + τ' + (n : ℝ) * 1 by rw [hϑ]; ring]
  simpa using h1

/-- **The formula (2.10) under rotations** of the two discs. -/
lemma neckFormula_shift (hβ : IsCutoff β) (hR : 4 ≤ R)
    (hx : ∀ p : ℝ × ℝ, 0 < p.1 → Gx' (p.1, p.2 + τ) = Gx p)
    (hy : ∀ p : ℝ × ℝ, 0 < p.1 → Gy' (p.1, p.2 + τ') = Gy p)
    (hy' : ∀ s t, Gy' (s, t + 1) = Gy' (s, t)) (hϑ : ϑ' = ϑ + τ + τ' + n) {p : ℝ × ℝ}
    (hp : 0 < p.1) :
    neckFormula β R ϑ' M Gx' Gy' (p.1, p.2 + τ) = neckFormula β R ϑ M Gx Gy p := by
  rcases le_or_gt (R / 2 + 1) p.1 with h | h
  · rw [neckFormula_far hβ (p := (p.1, p.2 + τ)) h, neckFormula_far hβ h]
  · simp only [neckFormula]
    rw [hx p hp, reflect_shift hy' hϑ, hy (R - p.1, ϑ - p.2) (by simp only; linarith)]

/-- The gluing under rotations of the two discs. -/
lemma glueVal_shift (hx : ∀ p : ℝ × ℝ, 0 ≤ p.1 → Gx' (p.1, p.2 + τ) = Gx p)
    (hy : ∀ p : ℝ × ℝ, 0 ≤ p.1 → Gy' (p.1, p.2 + τ') = Gy p)
    (hy' : ∀ s t, Gy' (s, t + 1) = Gy' (s, t)) (hϑ : ϑ' = ϑ + τ + τ' + n) {p : ℝ × ℝ}
    (hp : p.1 ∈ Icc 0 R) :
    glueVal β R ϑ' Gx' Gy' (p.1, p.2 + τ) = glueVal β R ϑ Gx Gy p := by
  simp only [glueVal]
  rw [hx p hp.1, reflect_shift hy' hϑ, hy (R - p.1, ϑ - p.2) (sub_nonneg.2 hp.2)]

end Rotations

/-- The angle `τ` of a number `ρ = e^{-2πiτ}` of modulus `1`. -/
def turn (ρ : ℂ) : ℝ := (logE ρ).2

lemma expPolar_turn {ρ : ℂ} (h : ‖ρ‖ = 1) : expPolar (0, turn ρ) = ρ := by
  have h0 : ρ ≠ 0 := norm_ne_zero_iff.1 (by rw [h]; exact one_ne_zero)
  have h1 : (logE ρ).1 = 0 := by rw [gwIsoKD_logE_fst, h, Real.log_one]; simp
  have : ((0 : ℝ), turn ρ) = logE ρ := Prod.ext h1.symm rfl
  rw [this, expPolar_logE h0]

lemma expPolar_shift {ρ : ℂ} (h : ‖ρ‖ = 1) (p : ℝ × ℝ) :
    expPolar (p.1, p.2 + turn ρ) = ρ * expPolar p := by
  conv_rhs => rw [← expPolar_turn h, ← expPolar_add]
  congr 1
  ext <;> simp [add_comm]

lemma eq_norm_mul_expPolar (a : ℂ) : a = (‖a‖ : ℂ) * expPolar (0, glTwist a) := by
  have h := Neck.glTwist_spec a
  refine h.trans (congrArg _ ?_)
  rw [expPolar]
  congr 1
  push_cast; ring

/-- **The twist of `ρ ρ' a`** is `ϑ + τ + τ'` modulo `1`. -/
lemma exists_glTwist_mul {ρ ρ' a : ℂ} (h : ‖ρ‖ = 1) (h' : ‖ρ'‖ = 1) (ha : a ≠ 0) :
    ∃ n : ℤ, glTwist (ρ * ρ' * a) = glTwist a + turn ρ + turn ρ' + n := by
  have hn : ‖ρ * ρ' * a‖ = ‖a‖ := by rw [norm_mul, norm_mul, h, h', one_mul, one_mul]
  have h1 := eq_norm_mul_expPolar (ρ * ρ' * a)
  rw [hn] at h1
  have h2 : ρ * ρ' * a = (‖a‖ : ℂ) * expPolar (0, glTwist a + turn ρ + turn ρ') := by
    have e : ((0 : ℝ), glTwist a + turn ρ + turn ρ') =
        (0, turn ρ) + (0, turn ρ') + (0, glTwist a) := by
      ext
      · simp
      · simp only [Prod.snd_add]; ring
    rw [e, expPolar_add, expPolar_add, expPolar_turn h, expPolar_turn h']
    conv_lhs => rw [eq_norm_mul_expPolar a]
    ring
  have h3 : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha
  exact (expPolar_injOn (mul_left_cancel₀ h3 (h1.symm.trans h2))).2

lemma glLength_mul {ρ ρ' a : ℂ} (h : ‖ρ‖ = 1) (h' : ‖ρ'‖ = 1) :
    glLength (ρ * ρ' * a) = glLength a := by
  rw [glLength, glLength, norm_mul, norm_mul, h, h', one_mul, one_mul]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X Y : NodalSurface m} {u : X.S → Q} {u' : Y.S → Q}

/-! ## 2. Isomorphisms which respect the neck coordinates -/

/-- **`g` respects the neck coordinates**: `u' ∘ g = u`, and `g` maps the closed coordinate disc at
`x` onto the one at `g(x)`, where it is the rotation by `ρ_x`; the charts of `Q` agree. -/
structure NeckMap (g : X.Iso Y) (A : HolAtlas (E := E) X u) (A' : HolAtlas (E := E) Y u')
    (ρ : nodalPts X → ℂ) : Prop where
  map_u : ∀ z, u' (g.φ z) = u z
  norm : ∀ x, ‖ρ x‖ = 1
  neckQ : ∀ x, A'.neckQ (nodalMap g x) = A.neckQ x
  mem : ∀ x z, g.φ z ∈ A'.deep (nodalMap g x) 0 ↔ z ∈ A.deep x 0
  chart : ∀ x, ∀ z ∈ A.deep x 0, A'.neck (nodalMap g x) (g.φ z) = ρ x * A.neck x z

/-- **`b = g ∗ a`**: `b_{g(x),g(y)} = ρ_x ρ_y a_{x,y}`. -/
def Twisted (g : X.Iso Y) (ρ : nodalPts X → ℂ) (a : X.nodes → ℂ) (b : Y.nodes → ℂ) : Prop :=
  ∀ x, b (nodeOf (nodalMap g x)) = ρ x * ρ (partner x) * a (nodeOf x)

/-- For the coordinates of small disc structures, and `g` mapping discs to discs. -/
theorem NeckMap.of_mapsDisks {g : X.Iso Y} {A : HolAtlas (E := E) X u}
    {A' : HolAtlas (E := E) Y u'} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y}
    (hg : MapsDisks g 𝒟 𝒟') (hu : ∀ z, u' (g.φ z) = u z) (hA : ∀ x, A.neck x = 𝒟.chart x)
    (hA' : ∀ x, A'.neck x = 𝒟'.chart x) (hQ : ∀ x, A'.neckQ (nodalMap g x) = A.neckQ x) :
    NeckMap g A A' (rot g 𝒟 𝒟') where
  map_u := hu
  norm := hg.norm_rot
  neckQ := hQ
  mem x z := by
    rw [HolAtlas.mem_deep_zero, HolAtlas.mem_deep_zero, hA, hA']
    exact hg.apply_mem_iff x
  chart x z hz := by
    rw [HolAtlas.mem_deep_zero, hA] at hz
    rw [hA, hA']; exact hg.chart_apply x hz

lemma twisted_mapN (g : X.Iso Y) (𝒟 : SmallDiskStructure X) (𝒟' : SmallDiskStructure Y)
    (a : X.nodes → ℂ) : Twisted g (rot g 𝒟 𝒟') a (mapN g 𝒟 𝒟' a) := fun _ => mapN_apply ..

/-- The section `η ∘ g⁻¹`. -/
def pushSec (g : X.Iso Y) (η : Section E X) : Section E Y := fun y => η (g.symm.φ y)

/-- The form `ξ ∘ Tg⁻¹`. -/
def pushForm (g : X.Iso Y) (ξ : Form E X) : Form E Y := fun y =>
  (ξ (g.symm.φ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm.φ y : E2 →L[ℝ] E2)

lemma pushSec_apply (g : X.Iso Y) (η : Section E X) (z : X.S) : pushSec g η (g.φ z) = η z :=
  congrArg η (g.symm_apply_apply z)

lemma pushForm_apply (g : X.Iso Y) (ξ : Form E X) (z : X.S) (h : E2) :
    pushForm g ξ (g.φ z) (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ z h) = ξ z h := by
  change ξ (g.symm.φ (g.φ z)) (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ.symm (g.φ z)
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ z h)) = _
  rw [g.mfderiv_symm_comp z h]
  exact congrArg (fun w => ξ w h) (g.symm_apply_apply z)

namespace NeckMap

variable {g : X.Iso Y} {A : HolAtlas (E := E) X u} {A' : HolAtlas (E := E) Y u'}
  {ρ : nodalPts X → ℂ} (hg : NeckMap g A A' ρ) {a : X.nodes → ℂ} {b : Y.nodes → ℂ}
  (hab : Twisted g ρ a b)

include hg

lemma ρ_ne_zero (x : nodalPts X) : ρ x ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [hg.norm]; exact one_ne_zero)

lemma mem_deep_iff {x : nodalPts X} {z : X.S} {s : ℝ} (hs : 0 ≤ s) :
    g.φ z ∈ A'.deep (nodalMap g x) s ↔ z ∈ A.deep x s := by
  have key : z ∈ A.deep x 0 →
      ‖A'.neck (nodalMap g x) (g.φ z)‖ = ‖A.neck x z‖ := fun h => by
    rw [hg.chart x z h, norm_mul, hg.norm, one_mul]
  constructor
  · intro h
    have h1 := (hg.mem x z).1 (HolAtlas.deep_mono hs h)
    exact ⟨h1.1, by rw [← key h1]; exact h.2⟩
  · intro h
    have h1 := HolAtlas.deep_mono hs h
    exact ⟨((hg.mem x z).2 h1).1, by rw [key h1]; exact h.2⟩

/-- `g` in polar coordinates: `(s, t) ↦ (s, t + τ_x)`. -/
lemma neckPt_shift (x : nodalPts X) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    A'.neckPt (nodalMap g x) (p.1, p.2 + turn (ρ x)) = g.φ (A.neckPt x p) := by
  have h0 : A.neckPt x p ∈ A.deep x 0 := (HolAtlas.neckPt_mem_deep hp).2 hp
  have h1 := hg.chart x _ h0
  have h2 : A.neck x (A.neckPt x p) = expPolar p := (A.neck x).right_inv (A.mem_neck_target hp)
  rw [HolAtlas.neckPt, expPolar_shift (hg.norm x), ← h2, ← h1,
    (A'.neck _).left_inv ((hg.mem x _).2 h0).1]

lemma nv_pushSec (η : Section E X) (x : nodalPts X) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    A'.nv (pushSec g η) (nodalMap g x) (p.1, p.2 + turn (ρ x)) = A.nv η x p := by
  rw [HolAtlas.nv, hg.neckPt_shift x hp, hg.map_u, hg.neckQ, pushSec_apply]; rfl

include hab

lemma b_ne_zero_iff (x : nodalPts X) : b (nodeOf (nodalMap g x)) ≠ 0 ↔ a (nodeOf x) ≠ 0 := by
  rw [hab x]
  simp [hg.ρ_ne_zero]

lemma lenAt_map (x : nodalPts X) : HolAtlas.lenAt b (nodalMap g x) = HolAtlas.lenAt a x := by
  rw [HolAtlas.lenAt, HolAtlas.lenAt, hab x, glLength_mul (hg.norm _) (hg.norm _)]

lemma exists_twist (x : nodalPts X) (ha : a (nodeOf x) ≠ 0) :
    ∃ n : ℤ, glTwist (b (nodeOf (nodalMap g x))) =
      glTwist (a (nodeOf x)) + turn (ρ x) + turn (ρ (partner x)) + n := by
  rw [hab x]; exact exists_glTwist_mul (hg.norm _) (hg.norm _) ha

/-- **`g ∗ a` is as small as `a`.** -/
lemma smallFor {σ : ℝ} (hs : HolAtlas.SmallFor σ a) : HolAtlas.SmallFor σ b := by
  intro n
  obtain ⟨y, hy⟩ : ∃ y : nodalPts Y, nodeOf y = n :=
    ⟨(NodeOrder.default Y).fst n, NodeOrder.nodeOf_fst _ n⟩
  obtain ⟨x, rfl⟩ := nodalMap_surjective g y
  subst hy
  refine ⟨?_, fun h => ?_⟩
  · rw [hab x, norm_mul, norm_mul, hg.norm, hg.norm, one_mul, one_mul]; exact (hs _).1
  · have h1 := (hs _).2 ((hg.b_ne_zero_iff hab x).1 h)
    rwa [hab x, glLength_mul (hg.norm _) (hg.norm _)]

/-- The circle averages do not change under rotations. -/
lemma meanAt_map (η : Section E X) {x : nodalPts X} (hR : 0 ≤ HolAtlas.lenAt a x) :
    A'.meanAt b (pushSec g η) (nodalMap g x) = A.meanAt a η x := by
  have key : ∀ y : nodalPts X,
      ∫ t in Ioc (0 : ℝ) 1, A'.nv (pushSec g η) (nodalMap g y) (HolAtlas.lenAt a x / 2, t) =
        ∫ t in Ioc (0 : ℝ) 1, A.nv η y (HolAtlas.lenAt a x / 2, t) := by
    intro y
    set f : ℝ → E := fun t => A'.nv (pushSec g η) (nodalMap g y) (HolAtlas.lenAt a x / 2, t)
      with hf
    have hp : Function.Periodic f 1 := fun t => HolAtlas.nv_periodic _ _ _ t
    have h1 : ∀ t, A.nv η y (HolAtlas.lenAt a x / 2, t) = f (t + turn (ρ y)) := fun t =>
      (hg.nv_pushSec η y (p := (HolAtlas.lenAt a x / 2, t)) (by simp only; linarith)).symm
    simp only [h1]
    rw [← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_add_right]
    have h2 := hp.intervalIntegral_add_eq 0 (turn (ρ y))
    rw [zero_add] at h2
    rw [zero_add, add_comm (1 : ℝ)]; exact h2
  rw [HolAtlas.meanAt, HolAtlas.meanAt, hg.lenAt_map hab, ← nodalMap_partner,
    HolAtlas.vecMean, HolAtlas.vecMean, key, key]

/-- The polar coordinates of `g(z)`. -/
lemma logE_map {x : nodalPts X} {w : ℂ} (hw : w ≠ 0) :
    ∃ n : ℤ, logE (ρ x * w) = ((logE w).1, (logE w).2 + turn (ρ x) + n) := by
  have h : expPolar (logE (ρ x * w)) = expPolar ((logE w).1, (logE w).2 + turn (ρ x)) := by
    rw [expPolar_logE (mul_ne_zero (hg.ρ_ne_zero x) hw), expPolar_shift (hg.norm x),
      expPolar_logE hw]
  obtain ⟨h1, n, h2⟩ := expPolar_injOn h
  exact ⟨n, Prod.ext h1 h2⟩

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {σ σ' : ℝ} {T : Set X.S} {T' : Set Y.S}
  (hD : A.DeepNecks σ T) (hD' : A'.DeepNecks σ' T') (hs : HolAtlas.SmallFor σ a)
  (hs' : HolAtlas.SmallFor σ' a)

include hβ hs in
/-- **The formula (2.10) for `η ∘ g⁻¹` and `g ∗ a`.** -/
lemma formulaAt_map (η : Section E X) {x : nodalPts X} (ha : a (nodeOf x) ≠ 0) {p : ℝ × ℝ}
    (hp : 0 < p.1) :
    A'.formulaAt β b (pushSec g η) (nodalMap g x) (p.1, p.2 + turn (ρ x)) =
      A.formulaAt β a η x p := by
  have hR := hs.four_le ha
  obtain ⟨n, hn⟩ := hg.exists_twist hab x ha
  rw [HolAtlas.formulaAt, HolAtlas.formulaAt, hg.meanAt_map hab η (by linarith), hg.lenAt_map hab,
    ← nodalMap_partner]
  exact neckFormula_shift hβ hR (fun p hp => hg.nv_pushSec η x hp.le)
    (fun p hp => hg.nv_pushSec η (partner x) hp.le) (HolAtlas.nv_periodic _ _) hn hp

include hβ hD hD' hs hs' in
/-- **`π_{g ∗ a}(η ∘ g⁻¹) = (π_a η) ∘ g⁻¹`.** -/
theorem projSec_pushSec (η : Section E X) :
    HolAtlas.projSec A' β b (pushSec g η) = pushSec g (HolAtlas.projSec A β a η) := by
  have hsb : HolAtlas.SmallFor σ' b := hg.smallFor hab hs'
  funext y
  obtain ⟨z, rfl⟩ : ∃ z, g.φ z = y := ⟨g.symm.φ y, g.apply_symm_apply y⟩
  rw [pushSec_apply]
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.deep x (HolAtlas.lenAt a x / 2 - 1)
  · obtain ⟨x, ha, hz⟩ := h
    have hR := hs.four_le ha
    have hb := (hg.b_ne_zero_iff hab x).2 ha
    have hz' : g.φ z ∈ A'.deep (nodalMap g x) (HolAtlas.lenAt b (nodalMap g x) / 2 - 1) := by
      rw [hg.lenAt_map hab]; exact (hg.mem_deep_iff (by linarith)).2 hz
    have hz0 : z ∈ A.deep x 0 := HolAtlas.deep_mono (by linarith) hz
    rw [HolAtlas.projSec_of_mem hD hs ha hz, HolAtlas.projSec_of_mem hD' hsb hb hz', hg.map_u,
      hg.neckQ]
    congr 1
    rw [HolAtlas.capAt, HolAtlas.capAt]
    by_cases hzx : z = x.1
    · rw [if_pos hzx, if_pos (by rw [hzx]; rfl), hg.meanAt_map hab η (by linarith)]
    · have hzx' : g.φ z ≠ (nodalMap g x).1 := fun e => hzx (g.φ.injective e)
      obtain ⟨hw, -, hpt⟩ := HolAtlas.polar_of_mem_deep hz0 hzx
      have hp : 0 < (logE (A.neck x z)).1 := by
        have := HolAtlas.le_of_norm_expPolar_le (T := HolAtlas.lenAt a x / 2 - 1)
          (p := logE (A.neck x z)) (by rw [expPolar_logE hw]; exact hz.2)
        linarith
      obtain ⟨n, hn⟩ := hg.logE_map hab (x := x) hw
      rw [if_neg hzx, if_neg hzx', hg.chart x z hz0, hn, ← hg.formulaAt_map hab hβ hs η ha hp]
      have hper : Function.Periodic (fun t => A'.formulaAt β b (pushSec g η) (nodalMap g x)
          ((logE (A.neck x z)).1, t)) 1 := fun t =>
        neckFormula_periodic (HolAtlas.nv_periodic _ _) (HolAtlas.nv_periodic _ _) _ t
      simpa using hper.int_mul n ((logE (A.neck x z)).2 + turn (ρ x))
  · simp only [not_exists, not_and] at h
    rw [HolAtlas.projSec_of_not h, HolAtlas.projSec_of_not, pushSec_apply]
    intro x' hb hz'
    obtain ⟨x, rfl⟩ := nodalMap_surjective g x'
    have ha := (hg.b_ne_zero_iff hab x).1 hb
    have hR := hs.four_le ha
    rw [hg.lenAt_map hab] at hz'
    exact h x ha ((hg.mem_deep_iff (by linarith)).1 hz')

include hD hD' hs hs' in
/-- **The equivariance for the representatives**: if `w` represents `η ∘ g⁻¹`, then `π_{g ∗ a} w`
represents `(π_a η) ∘ g⁻¹`. -/
theorem isRep_projSec_pushSec {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    {o' : NodeOrder Y} {hδ : 0 < δ 0} (hu : Continuous u')
    (hun : ∀ x y, s(x, y) ∈ Y.nodes → u' x = u' y) {η : Section E X}
    (hη : IsContSection u' (pushSec g η)) (hm : IsMatchingSection Y (pushSec g η))
    {w : (A'.blocks δ h0 hmono) 0} (hw : HolAtlas.IsRep (pushSec g η) w) :
    HolAtlas.IsRep (pushSec g (HolAtlas.projSec A β a η))
      (A'.splicingProj δ h0 hmono o' hβ hδ b w) := by
  rw [← hg.projSec_pushSec hab hβ hD hD' hs hs' η]
  exact HolAtlas.isRep_projSec hD' (hg.smallFor hab hs') hβ hu hun hη hm hw

/-- **The gluing `⊕_a` on the necks is equivariant.** -/
theorem totalGlue_pushSec_neck (η : Section E X) (x : nodalPts X) (p : ℝ × ℝ) :
    (A'.totalGlue β b (pushSec g η)).2 (nodalMap g x) (p.1, p.2 + turn (ρ x)) =
      (A.totalGlue β a η).2 x p := by
  by_cases h : a (nodeOf x) ≠ 0 ∧ p.1 ∈ Icc 0 (HolAtlas.lenAt a x)
  · obtain ⟨ha, hp⟩ := h
    obtain ⟨n, hn⟩ := hg.exists_twist hab x ha
    rw [HolAtlas.totalGlue_neck ha hp, HolAtlas.totalGlue_neck ((hg.b_ne_zero_iff hab x).2 ha)
      (by rw [hg.lenAt_map hab]; exact hp), hg.lenAt_map hab, ← nodalMap_partner]
    exact glueVal_shift (fun p hp => hg.nv_pushSec η x hp)
      (fun p hp => hg.nv_pushSec η (partner x) hp) (HolAtlas.nv_periodic _ _) hn hp
  · refine (if_neg ?_).trans (if_neg h).symm
    rw [hg.b_ne_zero_iff hab, hg.lenAt_map hab]; exact h

/-- `g` maps the core of `S_a` onto the core of `S_{g ∗ a}`. -/
lemma mem_glueCore_iff {z : X.S} : g.φ z ∈ A'.glueCore b ↔ z ∈ A.glueCore a := by
  have key : ∀ x, g.φ z ∈ A'.openDisc (nodalMap g x) ↔ z ∈ A.openDisc x := by
    intro x
    have e : z ∈ A.deep x 0 → ‖A'.neck (nodalMap g x) (g.φ z)‖ = ‖A.neck x z‖ := fun h => by
      rw [hg.chart x z h, norm_mul, hg.norm, one_mul]
    constructor
    · intro h
      have h1 := (hg.mem x z).1 (HolAtlas.openDisc_subset _ h)
      exact ⟨h1.1, by rw [← e h1]; exact h.2⟩
    · intro h
      have h1 := HolAtlas.openDisc_subset _ h
      exact ⟨((hg.mem x z).2 h1).1, by rw [e h1]; exact h.2⟩
  constructor
  · intro h x ha hz
    exact h _ ((hg.b_ne_zero_iff hab x).2 ha) ((key x).2 hz)
  · intro h x' hb hz
    obtain ⟨x, rfl⟩ := nodalMap_surjective g x'
    exact h x ((hg.b_ne_zero_iff hab x).1 hb) ((key x).1 hz)

/-- **The gluing `⊕_a` on the core is equivariant.** -/
theorem totalGlue_pushSec_core (η : Section E X) (z : X.S) :
    (A'.totalGlue β b (pushSec g η)).1 (g.φ z) = (A.totalGlue β a η).1 z := by
  by_cases h : z ∈ A.glueCore a
  · rw [HolAtlas.totalGlue_core h, HolAtlas.totalGlue_core ((hg.mem_glueCore_iff hab).2 h),
      pushSec_apply]
  · exact (if_neg fun h' => h ((hg.mem_glueCore_iff hab).1 h')).trans (if_neg h).symm

/-! ## 3. The forms -/

omit hab in
/-- The differential of `g` in the neck coordinates is the multiplication by `ρ_x`. -/
lemma areaMD_map {x : nodalPts X} {z : X.S} (hz : z ∈ A.openDisc x) (h : E2) :
    Y.areaMD (A'.neck (nodalMap g x)) (g.φ z)
        (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ z h) =
      ρ x * X.areaMD (A.neck x) z h := by
  have hz0 := HolAtlas.openDisc_subset x hz
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (A'.neck (nodalMap g x)) (g.φ z) :=
    (A'.neck_hol _).mdiff ((hg.mem x z).2 hz0).1
  have a1 := mfderiv_comp z h1 (g.mdifferentiableAt z)
  let L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ (ρ x)).restrictScalars ℝ
  have d1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => w * ρ x) (A.neck x z) L := by
    have : HasDerivAt (fun w : ℂ => w * ρ x) (ρ x) (A.neck x z) := by
      simpa using (hasDerivAt_id (A.neck x z)).mul_const (ρ x)
    exact (this.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
  have a2 := d1.comp z ((A.neck_hol x).mdiff hz.1).hasMFDerivAt
  have a3 : (A'.neck (nodalMap g x) ∘ g.φ) =ᶠ[𝓝 z] ((fun w : ℂ => w * ρ x) ∘ A.neck x) := by
    filter_upwards [(HolAtlas.isOpen_openDisc x).mem_nhds hz] with p hp
    rw [comp_apply, comp_apply, hg.chart x p (HolAtlas.openDisc_subset x hp), mul_comm]
  rw [a3.mfderiv_eq, a2.mfderiv] at a1
  refine (congrArg (fun T : E2 →L[ℝ] ℂ => T h) a1).symm.trans ?_
  change X.areaMD (A.neck x) z h • ρ x = _
  rw [smul_eq_mul, mul_comm]

omit hab in
/-- **The value of `ξ ∘ Tg⁻¹` on `∂_s`.** -/
lemma formVal_pushForm (ξ : Form E X) (x : nodalPts X) {p : ℝ × ℝ} (hp : 0 < p.1) :
    A'.formVal (pushForm g ξ) (nodalMap g x) (p.1, p.2 + turn (ρ x)) = A.formVal ξ x p := by
  have hpt := hg.neckPt_shift x hp.le
  have ht' : expPolar (p.1, p.2 + turn (ρ x)) ∈ (A'.neck (nodalMap g x)).target :=
    A'.mem_neck_target hp.le
  have ht : expPolar p ∈ (A.neck x).target := A.mem_neck_target hp.le
  have hd : Dsymm (A'.neck (nodalMap g x)) (expPolar (p.1, p.2 + turn (ρ x)))
      (dPolar (p.1, p.2 + turn (ρ x))) =
      (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ (A.neckPt x p)
        (Dsymm (A.neck x) (expPolar p) (dPolar p))) := by
    have h1 := hg.areaMD_map (HolAtlas.neckPt_mem_openDisc (A := A) (x := x) hp)
      (Dsymm (A.neck x) (expPolar p) (dPolar p))
    have h2 : X.areaMD (A.neck x) (A.neckPt x p) (Dsymm (A.neck x) (expPolar p) (dPolar p)) =
      dPolar p := (A.neck_hol x).D_Dsymm ht _
    have h3 : ρ x * dPolar p = dPolar (p.1, p.2 + turn (ρ x)) := by
      rw [dPolar, dPolar, expPolar_shift (hg.norm x)]; ring
    rw [h2, h3] at h1
    rw [← h1]
    have h4 := (A'.neck_hol (nodalMap g x)).Dsymm_D ht'
      (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ (A.neckPt x p)
        (Dsymm (A.neck x) (expPolar p) (dPolar p)))
    have h5 : (A'.neck (nodalMap g x)).symm (expPolar (p.1, p.2 + turn (ρ x))) =
      g.φ (A.neckPt x p) := hpt
    rw [h5] at h4
    exact h4
  rw [HolAtlas.formVal_apply, hd, hpt, pushForm_apply, hg.map_u, hg.neckQ]; rfl

include hβ hs in
/-- **The formula (2.12) for `ξ ∘ Tg⁻¹` and `g ∗ a`.** -/
lemma formFormula_map (ξ : Form E X) {x : nodalPts X} (ha : a (nodeOf x) ≠ 0) {p : ℝ × ℝ}
    (hp : 0 < p.1) :
    A'.formFormula β b (pushForm g ξ) (nodalMap g x) (p.1, p.2 + turn (ρ x)) =
      A.formFormula β a ξ x p := by
  have hR := hs.four_le ha
  obtain ⟨n, hn⟩ := hg.exists_twist hab x ha
  rw [HolAtlas.formFormula, HolAtlas.formFormula, hg.lenAt_map hab, ← nodalMap_partner]
  exact neckFormula_shift hβ hR (fun p hp => hg.formVal_pushForm ξ x hp)
    (fun p hp => congrArg Neg.neg (hg.formVal_pushForm ξ (partner x) hp))
    (fun s t => congrArg Neg.neg (HolAtlas.formVal_periodic _ _ _ s t)) hn hp

variable {JJ : ComplexAlong (E := E) u} {JJ' : ComplexAlong (E := E) u'}

include hβ hD hD' hs hs' in
/-- **`ρ_{g ∗ a}(ξ ∘ Tg⁻¹) = (ρ_a ξ) ∘ Tg⁻¹`**, for complex structures with
`𝒥'(g(z)) = 𝒥(z)`, for instance `𝒥 = J ∘ u`, `𝒥' = J ∘ u'`. -/
theorem projForm_pushForm (hJ : ∀ z, JJ'.J (g.φ z) = JJ.J z) (ξ : Form E X) :
    A'.projForm JJ' β b (pushForm g ξ) = pushForm g (A.projForm JJ β a ξ) := by
  have hsb : HolAtlas.SmallFor σ' b := hg.smallFor hab hs'
  funext y
  obtain ⟨z, rfl⟩ : ∃ z, g.φ z = y := ⟨g.symm.φ y, g.apply_symm_apply y⟩
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.deep x (HolAtlas.lenAt a x / 2 - 1) ∧ z ≠ x.1
  · obtain ⟨x, ha, hz, hzx⟩ := h
    have hR := hs.four_le ha
    have hb := (hg.b_ne_zero_iff hab x).2 ha
    have hz' : g.φ z ∈ A'.deep (nodalMap g x) (HolAtlas.lenAt b (nodalMap g x) / 2 - 1) := by
      rw [hg.lenAt_map hab]; exact (hg.mem_deep_iff (by linarith)).2 hz
    have hz0 : z ∈ A.deep x 0 := HolAtlas.deep_mono (by linarith) hz
    have hzx' : g.φ z ≠ (nodalMap g x).1 := fun e => hzx (g.φ.injective e)
    obtain ⟨hw, -, hpt⟩ := HolAtlas.polar_of_mem_deep hz0 hzx
    have hp : 0 < (logE (A.neck x z)).1 := by
      have := HolAtlas.le_of_norm_expPolar_le (T := HolAtlas.lenAt a x / 2 - 1)
        (p := logE (A.neck x z)) (by rw [expPolar_logE hw]; exact hz.2)
      linarith
    have hzo : z ∈ A.openDisc x := hpt ▸ HolAtlas.neckPt_mem_openDisc hp
    obtain ⟨n, hn⟩ := hg.logE_map hab (x := x) hw
    have hF : A'.formFormula β b (pushForm g ξ) (nodalMap g x)
        (logE (A'.neck (nodalMap g x) (g.φ z))) = A.formFormula β a ξ x (logE (A.neck x z)) := by
      rw [hg.chart x z hz0, hn, ← hg.formFormula_map hab hβ hs ξ ha hp]
      have hper : Function.Periodic (fun t => A'.formFormula β b (pushForm g ξ) (nodalMap g x)
          ((logE (A.neck x z)).1, t)) 1 := fun t => HolAtlas.formFormula_periodic _ _ t
      simpa using hper.int_mul n ((logE (A.neck x z)).2 + turn (ρ x))
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨h, rfl⟩ : ∃ h : E2, (show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ z h) = v := by
      refine ⟨(show E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ.symm (g.φ z) v), ?_⟩
      have h1 := g.symm.mfderiv_symm_comp (g.φ z) v
      have h2 : g.symm.φ (g.φ z) = z := g.symm_apply_apply z
      change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ (g.symm.φ (g.φ z)) _ = v at h1
      rw [h2] at h1
      exact h1
    rw [pushForm_apply, HolAtlas.projForm_of_mem hD' hsb hb hz' hzx',
      HolAtlas.projForm_of_mem hD hs ha hz hzx, HolAtlas.formCap, HolAtlas.formCap, hF,
      antiExt_apply, antiExt_apply, hg.areaMD_map hzo, hJ, hg.map_u, hg.neckQ, hg.chart x z hz0]
    congr 1
    have hρ := hg.ρ_ne_zero x
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  · have h' : ∀ x, a (nodeOf x) ≠ 0 → z ∈ A.deep x (HolAtlas.lenAt a x / 2 - 1) → z = x.1 := by
      intro x hx hz; by_contra hne; exact h ⟨x, hx, hz, hne⟩
    have e1 : A.projForm JJ β a ξ z = ξ z := dif_neg h
    have e2 : A'.projForm JJ' β b (pushForm g ξ) (g.φ z) = pushForm g ξ (g.φ z) := by
      refine dif_neg ?_
      rintro ⟨x', hb, hz', hne⟩
      obtain ⟨x, rfl⟩ := nodalMap_surjective g x'
      have ha := (hg.b_ne_zero_iff hab x).1 hb
      have hR := hs.four_le ha
      rw [hg.lenAt_map hab] at hz'
      exact hne (congrArg g.φ (h' x ha ((hg.mem_deep_iff (by linarith)).1 hz')))
    rw [e2]
    have e3 : A.projForm JJ β a ξ (g.symm.φ (g.φ z)) = ξ (g.symm.φ (g.φ z)) := by
      have h2 : g.symm.φ (g.φ z) = z := g.symm_apply_apply z
      rw [h2, e1]
    rw [pushForm, pushForm, e3]

end NeckMap

end GWMemoir.General
