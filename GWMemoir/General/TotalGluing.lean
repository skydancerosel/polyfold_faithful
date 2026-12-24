import GWMemoir.General.SectionSplicing
import GWMemoir.General.SectionClassRep

/-!
# The gluing and the anti-gluing of the sections at all the nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, pp. 45–49 (the gluing
`⊕_a`, the anti-gluing `⊖_a`, the total gluing), used at all the nodes in §3.3, p. 68.

`X` is an arbitrary nodal surface with coordinate discs `D_x = {|z_x| ≤ 1}` at the nodal points,
pairwise disjoint (`HolAtlas.DisjointNecks`, which holds for a small disc structure;
`HolAtlas.exists_disjointNecks`).  Let `a` be a
gluing parameter and `R = φ(|a_n|)`, `ϑ` the length and the twist at the node of `x`.  The surface
`S_a` consists of the core `S \ ⋃ int D_x`, the union over the nodal points `x` with `a ≠ 0`, and of
the necks `[0, R] × S¹`, with the coordinates `(s, t)` at `x` and `(R - s, ϑ - t)` at the partner
`y` of `x`.  A section over `S_a` is described by a section over the core and by its readings on the
necks, in the chart of `Q` at the nodal value.  This description does not use the surface `S_a` as
a manifold; `IsGluedSection.neck_eq` is the compatibility which lets the readings descend along the
identification `z_x z_y = e^{-2π(R + iϑ)}`.

## Main results

* `glueVal`: `β_a Gx(s, t) + (1 - β_a) Gy(R - s, ϑ - t)`; `antiVal`: the anti-gluing
  `β_a (Gy(R - s, ϑ - t) - M) - (1 - β_a)(Gx(s, t) - M)`, `M` the mean of the averages;
  `unglueVal`: the inverse of the gluing with vanishing anti-glued part.
* `HolAtlas.IsGluedSection`, `HolAtlas.gluedSections`: the continuous sections over `S_a`.
* **`HolAtlas.totalGlue`**: the gluing `⊕_a`, equal to `η` on the core and to the formula of the
  memoir on the necks; `isGluedSection_totalGlue`.
* **`HolAtlas.projSec_eq_unglue`**: `π_a η` is obtained from `⊕_a η`;
  **`totalGlue_projSec`**: `⊕_a (π_a η) = ⊕_a η`.
* **`HolAtlas.totalGlueEquiv`**: `⊕_a` is a linear bijection from
  `{η continuous, equal at the nodal pairs | π_a η = η}` onto the continuous sections over `S_a`.
* **`HolAtlas.projSec_eq_self_iff_antiGlue`**: `π_a η = η` if and only if `⊖_a η = 0` on all the
  necks; `antiGlue_partner`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa F3 glLength glTwist)

/-! ## 1. The formulas -/

section Formulas

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The gluing** `β_a Gx(s, t) + (1 - β_a) Gy(R - s, ϑ - t)`, in positive polar coordinates at
both points. -/
def glueVal (β : ℝ → ℝ) (R ϑ : ℝ) (Gx Gy : ℝ × ℝ → V) (p : ℝ × ℝ) : V :=
  βa β R p.1 • Gx p + (1 - βa β R p.1) • Gy (R - p.1, ϑ - p.2)

/-- **The anti-gluing** `-(1 - β_a)(Gx(s, t) - M) + β_a (Gy(R - s, ϑ - t) - M)`. -/
def antiVal (β : ℝ → ℝ) (R ϑ : ℝ) (M : V) (Gx Gy : ℝ × ℝ → V) (p : ℝ × ℝ) : V :=
  βa β R p.1 • (Gy (R - p.1, ϑ - p.2) - M) - (1 - βa β R p.1) • (Gx p - M)

/-- **The inverse of the gluing** with vanishing anti-glued part and mean `M`. -/
def unglueVal (β : ℝ → ℝ) (R : ℝ) (M : V) (G : ℝ × ℝ → V) (p : ℝ × ℝ) : V :=
  (1 - F3 (βa β R p.1)) • M + F3 (βa β R p.1) • G p

variable {β : ℝ → ℝ} {R ϑ : ℝ} {M : V} {Gx Gy : ℝ × ℝ → V}

/-- The formula (2.10) is the composition of the gluing and of `unglueVal`. -/
lemma neckFormula_eq_unglueVal (p : ℝ × ℝ) :
    neckFormula β R ϑ M Gx Gy p = unglueVal β R M (glueVal β R ϑ Gx Gy) p := rfl

lemma βa_refl (hβ : IsCutoff β) (R s : ℝ) : βa β R (R - s) = 1 - βa β R s := by
  have h := hβ.symm (s - R / 2)
  have e : R - s - R / 2 = -(s - R / 2) := by ring
  rw [βa, βa, e]; linarith

lemma F3_mul_add (b : ℝ) : F3 b * b + F3 (1 - b) * (1 - b) = 1 := by
  have h : b ^ 2 + (1 - b) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (2 * b - 1)]
  have h' : (1 - b) ^ 2 + (1 - (1 - b)) ^ 2 ≠ 0 := by
    rw [sub_sub_cancel, add_comm]; exact h
  rw [F3, F3, sub_sub_cancel, add_comm ((1 - b) ^ 2) (b ^ 2)]
  field_simp

/-- **The gluing is symmetric** in the two points of the pair. -/
lemma glueVal_symm (hβ : IsCutoff β) (p : ℝ × ℝ) :
    glueVal β R ϑ Gy Gx (R - p.1, ϑ - p.2) = glueVal β R ϑ Gx Gy p := by
  simp only [glueVal, βa_refl hβ, sub_sub_cancel]
  exact add_comm _ _

/-- The anti-gluing changes the sign. -/
lemma antiVal_symm (hβ : IsCutoff β) (p : ℝ × ℝ) :
    antiVal β R ϑ M Gy Gx (R - p.1, ϑ - p.2) = -antiVal β R ϑ M Gx Gy p := by
  simp only [antiVal, βa_refl hβ, sub_sub_cancel]
  exact (neg_sub _ _).symm

/-- **`⊕_a` of the inverse**: for `G`, `G'` with `G'(R - s, ϑ - t) = G(s, t)`. -/
lemma glueVal_unglueVal (hβ : IsCutoff β) {G G' : ℝ × ℝ → V} {p : ℝ × ℝ}
    (h : G' (R - p.1, ϑ - p.2) = G p) :
    glueVal β R ϑ (unglueVal β R M G) (unglueVal β R M G') p = G p := by
  simp only [glueVal, unglueVal, βa_refl hβ, h]
  set b := βa β R p.1
  have h1 := F3_mul_add b
  have e : b • ((1 - F3 b) • M + F3 b • G p) + (1 - b) • ((1 - F3 (1 - b)) • M + F3 (1 - b) • G p) =
      (1 - (F3 b * b + F3 (1 - b) * (1 - b))) • M +
        (F3 b * b + F3 (1 - b) * (1 - b)) • G p := by module
  rw [e, h1]; simp

/-- `π_a Gx - Gx = ((1 - β_a)/γ_a) ⊖_a`. -/
lemma neckFormula_sub (p : ℝ × ℝ) :
    neckFormula β R ϑ M Gx Gy p - Gx p =
      ((1 - βa β R p.1) / Neck.γa β R p.1) • antiVal β R ϑ M Gx Gy p := by
  have h : Neck.γa β R p.1 ≠ 0 := Neck.γa_ne _
  have h1 : F3 (βa β R p.1) = βa β R p.1 / Neck.γa β R p.1 := rfl
  have h2 : βa β R p.1 ^ 2 + (1 - βa β R p.1) ^ 2 = Neck.γa β R p.1 := rfl
  rw [neckFormula, antiVal, h1]
  set b := βa β R p.1
  set g := Neck.γa β R p.1
  set y := Gy (R - p.1, ϑ - p.2)
  have a1 : 1 - b / g = (1 - b) / g * (1 - 2 * b) := by field_simp; rw [← h2]; ring
  have a2 : b / g * b - 1 = -((1 - b) / g * (1 - b)) := by field_simp; rw [← h2]; ring
  have a3 : b / g * (1 - b) = (1 - b) / g * b := by ring
  have e : (1 - b / g) • M + (b / g) • (b • Gx p + (1 - b) • y) - Gx p =
      (1 - b / g) • M + (b / g * b - 1) • Gx p + (b / g * (1 - b)) • y := by module
  rw [e, a1, a2, a3]
  module

/-- **The anti-gluing vanishes** when `Gx`, `Gy` are given by (2.10), at `p` and at the reflected
point. -/
lemma antiVal_eq_zero (hβ : IsCutoff β) {p : ℝ × ℝ}
    (hx : βa β R p.1 ≠ 1 → neckFormula β R ϑ M Gx Gy p = Gx p)
    (hy : βa β R p.1 ≠ 0 → neckFormula β R ϑ M Gy Gx (R - p.1, ϑ - p.2) =
      Gy (R - p.1, ϑ - p.2)) : antiVal β R ϑ M Gx Gy p = 0 := by
  by_cases h : βa β R p.1 = 1
  · have h1 := neckFormula_sub (β := β) (R := R) (ϑ := ϑ) (M := M) (Gx := Gy) (Gy := Gx)
      (R - p.1, ϑ - p.2)
    rw [hy (by rw [h]; exact one_ne_zero), sub_self, antiVal_symm hβ] at h1
    simp only [βa_refl hβ, h, sub_self, sub_zero] at h1
    have h2 := (smul_eq_zero.1 h1.symm).resolve_left
      (div_ne_zero one_ne_zero (Neck.γa_ne _))
    exact neg_eq_zero.1 h2
  · have h1 := neckFormula_sub (β := β) (R := R) (ϑ := ϑ) (M := M) (Gx := Gx) (Gy := Gy) p
    rw [hx h, sub_self] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left
      (div_ne_zero (sub_ne_zero.2 (Ne.symm h)) (Neck.γa_ne _))

end Formulas

/-! ## 2. Averages over circles -/

section Mean

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The average over a circle does not change under `t ↦ ϑ - t`. -/
lemma integral_circle_reflect {f : ℝ → V} (hf : Function.Periodic f 1) (ϑ : ℝ) :
    ∫ t in Ioc (0 : ℝ) 1, f (ϑ - t) = ∫ t in Ioc (0 : ℝ) 1, f t := by
  rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun t => f t) ϑ]
  have h := hf.intervalIntegral_add_eq (ϑ - 1) 0
  rw [sub_add_cancel, zero_add] at h
  rw [sub_zero]; exact h

end Mean

/-- The function `G` on `[0, R] × ℝ`, extended to `ℝ × ℝ` as a constant in `s`. -/
def stripExt {V : Type*} (R : ℝ) (G : ℝ × ℝ → V) (p : ℝ × ℝ) : V := G (max 0 (min p.1 R), p.2)

lemma stripExt_of_mem {V : Type*} {R : ℝ} {G : ℝ × ℝ → V} {p : ℝ × ℝ} (hp : p.1 ∈ Icc 0 R) :
    stripExt R G p = G p := by
  rw [stripExt, min_eq_left hp.2, max_eq_right hp.1]

lemma continuous_stripExt {V : Type*} [TopologicalSpace V] {R : ℝ} (hR : 0 ≤ R) {G : ℝ × ℝ → V}
    (hG : ContinuousOn G (Icc 0 R ×ˢ univ)) : Continuous (stripExt R G) :=
  hG.comp_continuous (f := fun p : ℝ × ℝ => (max 0 (min p.1 R), p.2)) (by fun_prop)
    fun p => ⟨⟨le_max_left _ _, max_le hR (min_le_right _ _)⟩, mem_univ _⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

namespace HolAtlas

variable (A : HolAtlas (E := E) X u)

/-! ## 3. Sections over the glued surface -/

/-- **The closed coordinate discs at the nodal points are pairwise disjoint.** -/
def DisjointNecks : Prop := ∀ x x', x ≠ x' → Disjoint (A.deep x 0) (A.deep x' 0)

/-- The open coordinate disc `{|z_x| < 1}` at the nodal point `x`. -/
def openDisc (x : nodalPts X) : Set X.S := {z | z ∈ (A.neck x).source ∧ ‖A.neck x z‖ < 1}

/-- **The core** of `S_a`: the complement of the open discs at the nodal points with `a ≠ 0`. -/
def glueCore (a : X.nodes → ℂ) : Set X.S := {z | ∀ x, a (nodeOf x) ≠ 0 → z ∉ A.openDisc x}

variable {A}

lemma mem_deep_zero {x : nodalPts X} {z : X.S} :
    z ∈ A.deep x 0 ↔ z ∈ (A.neck x).source ∧ ‖A.neck x z‖ ≤ 1 := by
  simp [deep]

lemma openDisc_subset (x : nodalPts X) : A.openDisc x ⊆ A.deep x 0 :=
  fun _ hz => mem_deep_zero.2 ⟨hz.1, hz.2.le⟩

lemma self_mem_openDisc (x : nodalPts X) : x.1 ∈ A.openDisc x :=
  ⟨A.neck_mem x, by rw [A.neck_zero, norm_zero]; exact one_pos⟩

lemma isOpen_openDisc (x : nodalPts X) : IsOpen (A.openDisc x) := by
  have h := (A.neck x).isOpen_inter_preimage (isOpen_ball (x := (0 : ℂ)) (ε := 1))
  convert h using 1
  ext z; simp [openDisc]

lemma DisjointNecks.eq_of_mem (hA : A.DisjointNecks) {x x' : nodalPts X} {z : X.S}
    (hz : z ∈ A.deep x 0) (hz' : z ∈ A.deep x' 0) : x = x' := by
  by_contra hne; exact (hA x x' hne).le_bot ⟨hz, hz'⟩

/-- For a separated atlas and a closed set `T` without nodal points, for instance `Σ`, the parts
`s ≥ σ` of the necks meet no other block and no point of `T`, for some `σ`. -/
theorem exists_deepNecks_of_isSeparated (hA : A.IsSeparated) {T : Set X.S} (hT : IsClosed T)
    (hTn : Disjoint T (nodalPts X)) : ∃ σ, A.DeepNecks σ T :=
  A.exists_deepNecks (fun x x' hne h => hne (hA x x' h.1).symm) hT hTn

/-- **There are atlases with pairwise disjoint coordinate discs** at the nodal points, for every
continuous map with equal values at the nodal pairs. -/
theorem exists_disjointNecks (hu : Continuous u) (hn : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) :
    ∃ A : HolAtlas (E := E) X u, A.IsSeparated ∧ A.DisjointNecks := by
  obtain ⟨W, hW, hd⟩ := (finite_nodalPts X).t2_separation
  obtain ⟨A, hA, h, -⟩ := exists_separated (E := E) hu hn W
    fun y => (hW y).2.mem_nhds (hW y).1
  exact ⟨A, hA, fun x x' hne => (hd x.2 x'.2 fun e => hne (Subtype.ext e)).mono
    (fun _ hz => (h x).2 hz.1) fun _ hz => (h x').2 hz.1⟩

lemma neckPt_mem_openDisc {x : nodalPts X} {p : ℝ × ℝ} (hp : 0 < p.1) :
    A.neckPt x p ∈ A.openDisc x := by
  refine ⟨A.neckPt_mem hp.le, ?_⟩
  have h : A.neck x (A.neckPt x p) = expPolar p := (A.neck x).right_inv (A.mem_neck_target hp.le)
  rw [h, norm_expPolar, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

/-- The boundary circle `s = 0` of a glued disc belongs to the core. -/
lemma neckPt_zero_mem_glueCore (hA : A.DisjointNecks) {a : X.nodes → ℂ} (x : nodalPts X) (t : ℝ) :
    A.neckPt x (0, t) ∈ A.glueCore a := by
  intro x' _ h
  have h1 : A.neckPt x (0, t) ∈ A.deep x 0 := (neckPt_mem_deep le_rfl).2 le_rfl
  have := hA.eq_of_mem h1 (openDisc_subset x' h)
  subst this
  have h2 : A.neck x (A.neckPt x (0, t)) = expPolar (0, t) :=
    (A.neck x).right_inv (A.mem_neck_target le_rfl)
  have h3 := h.2
  rw [h2, norm_expPolar] at h3
  simp at h3

/-- The points of a coordinate disc in polar coordinates. -/
lemma polar_of_mem_deep {x : nodalPts X} {z : X.S} (hz : z ∈ A.deep x 0) (hzx : z ≠ x.1) :
    A.neck x z ≠ 0 ∧ 0 ≤ (logE (A.neck x z)).1 ∧ A.neckPt x (logE (A.neck x z)) = z := by
  have hw : A.neck x z ≠ 0 := fun e => hzx ((A.neck x).injOn hz.1 (A.neck_mem x)
    (e.trans (A.neck_zero x).symm))
  have hp' : expPolar (logE (A.neck x z)) = A.neck x z := expPolar_logE hw
  refine ⟨hw, le_of_norm_expPolar_le (T := 0) (by rw [hp']; exact hz.2), ?_⟩
  rw [neckPt, hp', (A.neck x).left_inv hz.1]

/-- The readings of a continuous section are continuous on `s ≥ 0`. -/
lemma continuousOn_nv (hu : Continuous u) {η : Section E X} (hη : IsContSection u η)
    (x : nodalPts X) : ContinuousOn (A.nv η x) (Ici 0 ×ˢ univ) := by
  rintro p ⟨hp, -⟩
  have hp0 : 0 ≤ p.1 := hp
  have h1 := hη.continuousAt_rd hu (A.neckQ_mem x) (A.neck_image x _ (A.neckPt_mem hp0))
  exact (ContinuousAt.comp (f := A.neckPt x) (x := p) h1
    (A.continuousAt_neckPt hp0)).continuousWithinAt

lemma nv_periodic (η : Section E X) (x : nodalPts X) (s t : ℝ) :
    A.nv η x (s, t + 1) = A.nv η x (s, t) := by simp only [nv, A.neckPt_add_one]

lemma nv_add (η ζ : Section E X) (x : nodalPts X) (p : ℝ × ℝ) :
    A.nv (η + ζ) x p = A.nv η x p + A.nv ζ x p := by simp only [nv, Pi.add_apply, map_add]

lemma nv_smul (c : ℝ) (η : Section E X) (x : nodalPts X) (p : ℝ × ℝ) :
    A.nv (c • η) x p = c • A.nv η x p := by simp only [nv, Pi.smul_apply, map_smul]

variable (A) in
/-- **Continuous sections over `S_a`**: a section `ζ.1` over the core and the readings
`ζ.2 x : [0, R] × S¹ → E` on the necks, in the coordinates `(s, t)` at `x`.  Outside of their
domains both are `0`. -/
structure IsGluedSection (a : X.nodes → ℂ) (ζ : Section E X × (nodalPts X → ℝ × ℝ → E)) :
    Prop where
  core_cont : ∀ z ∈ A.glueCore a, ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, u z ∈ ψ.source →
    ContinuousWithinAt (fun y => rd ψ (u y) (ζ.1 y)) (A.glueCore a) z
  /-- Equal values at the nodal pairs which are not glued. -/
  nodal : ∀ x, a (nodeOf x) = 0 → ζ.1 x.1 = ζ.1 (partner x).1
  periodic : ∀ x s t, ζ.2 x (s, t + 1) = ζ.2 x (s, t)
  neck_cont : ∀ x, a (nodeOf x) ≠ 0 → ContinuousOn (ζ.2 x) (Icc 0 (lenAt a x) ×ˢ univ)
  /-- The two coordinates of a neck. -/
  symm : ∀ x, a (nodeOf x) ≠ 0 → ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 (lenAt a x) →
    ζ.2 (partner x) (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2) = ζ.2 x p
  /-- The neck and the core agree on the boundary circle. -/
  boundary : ∀ x, a (nodeOf x) ≠ 0 → ∀ t, ζ.2 x (0, t) = A.nv ζ.1 x (0, t)
  core_supp : ∀ z ∉ A.glueCore a, ζ.1 z = 0
  neck_supp : ∀ x p, ¬ (a (nodeOf x) ≠ 0 ∧ p.1 ∈ Icc 0 (lenAt a x)) → ζ.2 x p = 0

/-- **The readings on a neck descend** along the identification `z_x z_y = e^{-2π(R + iϑ)}` of the
annuli at `x` and at its partner. -/
theorem IsGluedSection.neck_eq {a : X.nodes → ℂ} {ζ : Section E X × (nodalPts X → ℝ × ℝ → E)}
    (hζ : A.IsGluedSection a ζ) {x : nodalPts X} (ha : a (nodeOf x) ≠ 0) {z w : ℂ}
    (hz : 0 ≤ (logE z).1) (hw : 0 ≤ (logE w).1)
    (h : z * w = expPolar (lenAt a x, glTwist (a (nodeOf x)))) :
    ζ.2 (partner x) (logE w) = ζ.2 x (logE z) := by
  have hzw : z * w ≠ 0 := by rw [h]; exact expPolar_ne_zero _
  have e1 : expPolar (logE z + logE w) = expPolar (lenAt a x, glTwist (a (nodeOf x))) := by
    rw [expPolar_add, expPolar_logE (left_ne_zero_of_mul hzw),
      expPolar_logE (right_ne_zero_of_mul hzw), h]
  obtain ⟨h1, n, h2⟩ := expPolar_injOn e1
  simp only [Prod.fst_add, Prod.snd_add] at h1 h2
  rw [← hζ.symm x ha (logE z) ⟨hz, by linarith⟩]
  have hp : Function.Periodic (fun t => ζ.2 (partner x) ((logE w).1, t)) 1 :=
    fun t => hζ.periodic _ _ t
  have h3 : logE w = ((logE w).1, glTwist (a (nodeOf x)) - (logE z).2 + (n : ℝ)) :=
    Prod.ext rfl (by simp only; linarith)
  have h4 : lenAt a x - (logE z).1 = (logE w).1 := by linarith
  rw [h4]
  conv_lhs => rw [h3]
  simpa using hp.int_mul n (glTwist (a (nodeOf x)) - (logE z).2)

variable (A) in
/-- **The space of the continuous sections over `S_a`.** -/
def gluedSections (a : X.nodes → ℂ) :
    Submodule ℝ (Section E X × (nodalPts X → ℝ × ℝ → E)) where
  carrier := {ζ | A.IsGluedSection a ζ}
  zero_mem' :=
    { core_cont := fun z _ ψ _ _ => by
        simpa using (continuousWithinAt_const (b := (0 : E)))
      nodal := fun _ _ => rfl
      periodic := fun _ _ _ => rfl
      neck_cont := fun _ _ => continuousOn_const
      symm := fun _ _ _ _ => rfl
      boundary := fun x _ t => by simp [nv]
      core_supp := fun _ _ => rfl
      neck_supp := fun _ _ _ => rfl }
  add_mem' := fun {ζ ξ} h h' =>
    { core_cont := fun z hz ψ hψ hs => by
        refine ((h.core_cont z hz ψ hψ hs).add (h'.core_cont z hz ψ hψ hs)).congr
          (fun y _ => ?_) ?_ <;> exact map_add _ _ _
      nodal := fun x hx => congrArg₂ (· + ·) (h.nodal x hx) (h'.nodal x hx)
      periodic := fun x s t => congrArg₂ (· + ·) (h.periodic x s t) (h'.periodic x s t)
      neck_cont := fun x hx => (h.neck_cont x hx).add (h'.neck_cont x hx)
      symm := fun x hx p hp => congrArg₂ (· + ·) (h.symm x hx p hp) (h'.symm x hx p hp)
      boundary := fun x hx t => by
        rw [Prod.fst_add, nv_add, ← h.boundary x hx, ← h'.boundary x hx]; rfl
      core_supp := fun z hz => by
        rw [Prod.fst_add, Pi.add_apply, h.core_supp z hz, h'.core_supp z hz, add_zero]
      neck_supp := fun x p hp => by
        rw [Prod.snd_add, Pi.add_apply, Pi.add_apply, h.neck_supp x p hp, h'.neck_supp x p hp,
          add_zero] }
  smul_mem' := fun c ζ h =>
    { core_cont := fun z hz ψ hψ hs => by
        refine ((h.core_cont z hz ψ hψ hs).const_smul c).congr
          (fun y _ => ?_) ?_ <;> exact map_smul _ _ _
      nodal := fun x hx => congrArg (c • ·) (h.nodal x hx)
      periodic := fun x s t => congrArg (c • ·) (h.periodic x s t)
      neck_cont := fun x hx => (h.neck_cont x hx).const_smul c
      symm := fun x hx p hp => congrArg (c • ·) (h.symm x hx p hp)
      boundary := fun x hx t => by
        rw [Prod.smul_fst, nv_smul, ← h.boundary x hx]; rfl
      core_supp := fun z hz => by
        rw [Prod.smul_fst, Pi.smul_apply, h.core_supp z hz, smul_zero]
      neck_supp := fun x p hp => by
        rw [Prod.smul_snd, Pi.smul_apply, Pi.smul_apply, h.neck_supp x p hp, smul_zero] }

/-! ## 4. The gluing and its inverse -/

variable (A) (β : ℝ → ℝ) (a : X.nodes → ℂ)

open Classical in
/-- **The gluing `⊕_a`** at all the nodes: `η` on the core, and
`β_a η_x(s, t) + (1 - β_a) η_y(R - s, ϑ - t)` on the necks. -/
def totalGlue : Section E X →ₗ[ℝ] Section E X × (nodalPts X → ℝ × ℝ → E) where
  toFun η := (fun z => if z ∈ A.glueCore a then η z else 0,
    fun x p => if a (nodeOf x) ≠ 0 ∧ p.1 ∈ Icc 0 (lenAt a x) then
      glueVal β (lenAt a x) (glTwist (a (nodeOf x))) (A.nv η x) (A.nv η (partner x)) p else 0)
  map_add' η ζ := by
    refine Prod.ext (funext fun z => ?_) (funext fun x => funext fun p => ?_)
    · simp only [Prod.fst_add, Pi.add_apply]; split_ifs <;> simp
    · simp only [Prod.snd_add, Pi.add_apply]
      split_ifs
      · simp only [glueVal, nv_add]; module
      · simp
  map_smul' c η := by
    refine Prod.ext (funext fun z => ?_) (funext fun x => funext fun p => ?_)
    · simp only [Prod.smul_fst, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
    · simp only [Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
      split_ifs
      · simp only [glueVal, nv_smul]; module
      · simp

/-- **The anti-gluing `⊖_a`** on the cylinder of the nodal point `x`. -/
def antiGlue (η : Section E X) (x : nodalPts X) : ℝ × ℝ → E :=
  antiVal β (lenAt a x) (glTwist (a (nodeOf x))) (A.meanAt a η x) (A.nv η x) (A.nv η (partner x))

/-- The mean of a section over `S_a` over the middle circle of the neck at `x`. -/
def glueMean (ζ : Section E X × (nodalPts X → ℝ × ℝ → E)) (x : nodalPts X) : E :=
  ∫ t in Ioc (0 : ℝ) 1, ζ.2 x (lenAt a x / 2, t)

/-- The reading of the inverse of the gluing on the neck at `x`. -/
def unglueNeck (ζ : Section E X × (nodalPts X → ℝ × ℝ → E)) (x : nodalPts X) : ℝ × ℝ → E :=
  unglueVal β (lenAt a x) (glueMean a ζ x) (stripExt (lenAt a x) (ζ.2 x))

open Classical in
/-- The reading of the inverse of the gluing on the coordinate disc at `x`. -/
def unglueCap (ζ : Section E X × (nodalPts X → ℝ × ℝ → E)) (x : nodalPts X) (z : X.S) : E :=
  if z = x.1 then glueMean a ζ x else unglueNeck β a ζ x (logE (A.neck x z))

open Classical in
/-- **The inverse of the gluing**, with vanishing anti-glued part. -/
def unglueSec (ζ : Section E X × (nodalPts X → ℝ × ℝ → E)) : Section E X := fun z =>
  if h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x then
    rdInv (A.neckQ h.choose) (u z) (A.unglueCap β a ζ h.choose z) else ζ.1 z

variable {A β a}

lemma totalGlue_core {η : Section E X} {z : X.S} (hz : z ∈ A.glueCore a) :
    (A.totalGlue β a η).1 z = η z := if_pos hz

lemma totalGlue_neck {η : Section E X} {x : nodalPts X} (ha : a (nodeOf x) ≠ 0) {p : ℝ × ℝ}
    (hp : p.1 ∈ Icc 0 (lenAt a x)) : (A.totalGlue β a η).2 x p =
      glueVal β (lenAt a x) (glTwist (a (nodeOf x))) (A.nv η x) (A.nv η (partner x)) p :=
  if_pos ⟨ha, hp⟩

lemma unglueSec_of_mem (hA : A.DisjointNecks) (ζ : Section E X × (nodalPts X → ℝ × ℝ → E))
    {x : nodalPts X} (ha : a (nodeOf x) ≠ 0) {z : X.S} (hz : z ∈ A.openDisc x) :
    A.unglueSec β a ζ z = rdInv (A.neckQ x) (u z) (A.unglueCap β a ζ x z) := by
  have h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x := ⟨x, ha, hz⟩
  have hx : h.choose = x :=
    hA.eq_of_mem (openDisc_subset _ h.choose_spec.2) (openDisc_subset _ hz)
  rw [unglueSec, dif_pos h, hx]

lemma unglueSec_core (ζ : Section E X × (nodalPts X → ℝ × ℝ → E)) {z : X.S}
    (hz : z ∈ A.glueCore a) : A.unglueSec β a ζ z = ζ.1 z :=
  dif_neg fun ⟨x, h1, h2⟩ => hz x h1 h2

lemma lenAt_partner (x : nodalPts X) : lenAt a (partner x) = lenAt a x := by
  rw [lenAt, lenAt, nodeOf_partner]

section Small

variable (hA : A.DisjointNecks) (ha : ∀ n, ‖a n‖ < 1 / 2) (hβ : IsCutoff β)

include ha in
lemma four_lt_lenAt {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) : 4 < lenAt a x :=
  Neck.four_lt_glLength hx (ha _)

/-! ### The gluing of a continuous section -/

include ha hβ in
/-- The mean of `⊕_a η` is the mean of the averages of `η`. -/
lemma glueMean_totalGlue (hu : Continuous u) {η : Section E X} (hη : IsContSection u η)
    {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) :
    glueMean a (A.totalGlue β a η) x = A.meanAt a η x := by
  have hR := four_lt_lenAt ha hx
  set R := lenAt a x with hRd
  have hb : βa β R (R / 2) = 1 / 2 := by
    have h := βa_refl hβ R (R / 2)
    rw [sub_half] at h; linarith
  have hr : R - R / 2 = R / 2 := sub_half R
  have hfx := (isNeckFun_nv (A := A) hu hη x).integrableOn (s := R / 2) (by linarith)
  have hfy : IntegrableOn (fun t => A.nv η (partner x) (R / 2, glTwist (a (nodeOf x)) - t))
      (Ioc 0 1) := by
    have h1 : Continuous fun t => A.nv η (partner x) (R / 2, glTwist (a (nodeOf x)) - t) :=
      (isNeckFun_nv hu hη (partner x)).cont.comp_continuous (by fun_prop)
        fun t => ⟨show (0 : ℝ) < R / 2 by linarith, mem_univ _⟩
    exact (h1.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  have e : ∀ t, (A.totalGlue β a η).2 x (R / 2, t) = (1 / 2 : ℝ) • A.nv η x (R / 2, t) +
      (1 / 2 : ℝ) • A.nv η (partner x) (R / 2, glTwist (a (nodeOf x)) - t) := fun t => by
    rw [totalGlue_neck hx (p := (R / 2, t)) ⟨by simp only; linarith, by simp only; linarith⟩]
    simp only [glueVal, ← hRd, hb, hr]
    norm_num
  rw [glueMean, meanAt, vecMean, ← hRd]
  simp only [e]
  refine (integral_add (hfx.smul (1 / 2 : ℝ)) (hfy.smul (1 / 2 : ℝ))).trans ?_
  simp only [Pi.smul_apply]
  rw [integral_smul, integral_smul,
    integral_circle_reflect (f := fun t => A.nv η (partner x) (R / 2, t))
      (fun t => nv_periodic η _ _ t)]

include hβ in
/-- **`⊕_a η` is a continuous section over `S_a`**, for a continuous section `η` with equal values
at the nodal pairs. -/
theorem isGluedSection_totalGlue (hA : A.DisjointNecks) (ha : ∀ n, ‖a n‖ < 1 / 2)
    (hu : Continuous u) {η : Section E X} (hη : IsContSection u η) (hm : IsMatchingSection X η) :
    A.IsGluedSection a (A.totalGlue β a η) where
  core_cont z hz ψ hψ hs :=
    (hη.continuousAt_rd hu hψ hs).continuousWithinAt.congr
      (fun y hy => by rw [totalGlue_core hy]) (by rw [totalGlue_core hz])
  nodal x hx := by
    have hc : ∀ y : nodalPts X, a (nodeOf y) = 0 → y.1 ∈ A.glueCore a := fun y hy x' hx' h => by
      have := hA.eq_of_mem (self_mem_deep y 0) (openDisc_subset x' h)
      subst this; exact hx' hy
    rw [totalGlue_core (hc x hx), totalGlue_core (hc _ (by rwa [nodeOf_partner]))]
    exact hm _ _ (mem_nodes_iff.2 rfl)
  periodic x s t := by
    by_cases h : a (nodeOf x) ≠ 0 ∧ s ∈ Icc 0 (lenAt a x)
    · rw [totalGlue_neck h.1 (p := (s, t + 1)) h.2, totalGlue_neck h.1 (p := (s, t)) h.2]
      have e : A.nv η (partner x) (lenAt a x - s, glTwist (a (nodeOf x)) - (t + 1)) =
          A.nv η (partner x) (lenAt a x - s, glTwist (a (nodeOf x)) - t) := by
        rw [← nv_periodic η (partner x) (lenAt a x - s) (glTwist (a (nodeOf x)) - (t + 1))]
        congr 2; ring
      simp only [glueVal, nv_periodic, e]
    · exact (if_neg h).trans (if_neg h).symm
  neck_cont x hx := by
    have hb : Continuous fun q : ℝ × ℝ => βa β (lenAt a x) q.1 :=
      (Neck.continuous_βa hβ).comp continuous_fst
    have h1 : ContinuousOn (A.nv η x) (Icc 0 (lenAt a x) ×ˢ univ) :=
      (continuousOn_nv hu hη x).mono fun p hp => ⟨hp.1.1, mem_univ _⟩
    have h2 : ContinuousOn (fun q : ℝ × ℝ => A.nv η (partner x)
        (lenAt a x - q.1, glTwist (a (nodeOf x)) - q.2)) (Icc 0 (lenAt a x) ×ˢ univ) :=
      (continuousOn_nv hu hη (partner x)).comp (by fun_prop)
        fun p hp => ⟨sub_nonneg.2 hp.1.2, mem_univ _⟩
    exact ((hb.continuousOn.smul h1).add ((continuous_const.sub hb).continuousOn.smul h2)).congr
      fun p hp => totalGlue_neck hx hp.1
  symm x hx p hp := by
    have hx' : a (nodeOf (partner x)) ≠ 0 := by rwa [nodeOf_partner]
    rw [totalGlue_neck hx hp, totalGlue_neck hx' (by
      rw [lenAt_partner]; exact ⟨sub_nonneg.2 hp.2, sub_le_self _ hp.1⟩)]
    simp only [lenAt_partner, nodeOf_partner, partner_partner]
    exact glueVal_symm hβ p
  boundary x hx t := by
    have hR := four_lt_lenAt ha hx
    rw [totalGlue_neck hx (p := (0, t)) ⟨le_rfl, by linarith⟩, glueVal,
      Neck.βa_one hβ (by simp only; linarith)]
    simp only [one_smul, sub_self, zero_smul, add_zero]
    rw [nv, nv, totalGlue_core (neckPt_zero_mem_glueCore hA x t)]
  core_supp z hz := if_neg hz
  neck_supp x p hp := if_neg hp

include hA ha hβ in
/-- **`π_a η` is the inverse of the gluing applied to `⊕_a η`.** -/
theorem projSec_eq_unglue {σ : ℝ} {T : Set X.S} (hD : A.DeepNecks σ T) (hs : SmallFor σ a)
    (hu : Continuous u) {η : Section E X} (hη : IsContSection u η) :
    projSec A β a η = A.unglueSec β a (A.totalGlue β a η) := by
  funext z
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x
  · obtain ⟨x, hx, hz⟩ := h
    have hR := four_lt_lenAt ha hx
    refine rd_injective (A.neckQ_mem x) (A.neck_image x z hz.1) ?_
    rw [projSec_eq_formula hD hs hβ hx (openDisc_subset x hz), unglueSec_of_mem hA _ hx hz,
      rd_rdInv (A.neckQ_mem x) (A.neck_image x z hz.1), capAt, unglueCap]
    by_cases hzx : z = x.1
    · rw [if_pos hzx, if_pos hzx, glueMean_totalGlue ha hβ hu hη hx]
    · rw [if_neg hzx, if_neg hzx, formulaAt, neckFormula_eq_unglueVal, unglueNeck,
        glueMean_totalGlue ha hβ hu hη hx]
      obtain ⟨-, hp, -⟩ := polar_of_mem_deep (openDisc_subset x hz) hzx
      set p := logE (A.neck x z)
      rcases le_or_gt p.1 (lenAt a x) with h1 | h1
      · rw [unglueVal, unglueVal, stripExt_of_mem ⟨hp, h1⟩, totalGlue_neck hx ⟨hp, h1⟩]
      · rw [unglueVal, unglueVal, Neck.βa_zero hβ (by linarith), Neck.F3_zero]; simp
  · have hz : z ∈ A.glueCore a := fun x hx h' => h ⟨x, hx, h'⟩
    rw [unglueSec_core _ hz, totalGlue_core hz]
    refine projSec_of_not fun x hx h' => hz x hx ⟨h'.1, h'.2.trans_lt ?_⟩
    have hR := four_lt_lenAt ha hx
    rw [Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]

/-! ### The inverse -/

variable {ζ : Section E X × (nodalPts X → ℝ × ℝ → E)} (hζ : A.IsGluedSection a ζ)

include hζ in
lemma unglueNeck_periodic (x : nodalPts X) (s t : ℝ) :
    unglueNeck β a ζ x (s, t + 1) = unglueNeck β a ζ x (s, t) := by
  simp only [unglueNeck, unglueVal, stripExt, hζ.periodic]

include hζ ha hβ in
lemma continuous_unglueNeck {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) :
    Continuous (unglueNeck β a ζ x) := by
  have hR := four_lt_lenAt ha hx
  have hF3 : Continuous fun q : ℝ × ℝ => F3 (βa β (lenAt a x) q.1) :=
    Neck.contDiff_F3.continuous.comp ((Neck.continuous_βa hβ).comp continuous_fst)
  exact ((continuous_const.sub hF3).smul continuous_const).add
    (hF3.smul (continuous_stripExt (by linarith) (hζ.neck_cont x hx)))

include hζ in
/-- The mean does not depend on the point of the pair. -/
lemma glueMean_partner {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) (hR : 0 ≤ lenAt a x) :
    glueMean a ζ (partner x) = glueMean a ζ x := by
  have e : ∀ t, ζ.2 (partner x) (lenAt a x / 2, glTwist (a (nodeOf x)) - t) =
      ζ.2 x (lenAt a x / 2, t) := fun t => by
    have h := hζ.symm x hx (lenAt a x / 2, t) ⟨by simp only; linarith, by simp only; linarith⟩
    simpa only [sub_half] using h
  rw [glueMean, glueMean, lenAt_partner]
  simp only [← e]
  exact (integral_circle_reflect (f := fun t => ζ.2 (partner x) (lenAt a x / 2, t))
    (fun t => hζ.periodic _ _ t) _).symm

include hA hζ ha hβ in
/-- **The reading of the inverse** on the coordinate disc at `x`. -/
lemma rd_unglueSec {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) {z : X.S} (hz : z ∈ A.deep x 0) :
    rd (A.neckQ x) (u z) (A.unglueSec β a ζ z) = A.unglueCap β a ζ x z := by
  have hR := four_lt_lenAt ha hx
  by_cases h : z ∈ A.openDisc x
  · rw [unglueSec_of_mem hA ζ hx h, rd_rdInv (A.neckQ_mem x) (A.neck_image x z hz.1)]
  · have hzx : z ≠ x.1 := fun e => h (e ▸ self_mem_openDisc x)
    have hc : z ∈ A.glueCore a := fun x' _ h' => h (by
      have := hA.eq_of_mem hz (openDisc_subset x' h')
      subst this; exact h')
    obtain ⟨hw, hp, hpt⟩ := polar_of_mem_deep hz hzx
    set p := logE (A.neck x z) with hpd
    have hp0 : p = (0, p.2) := by
      refine Prod.ext (le_antisymm ?_ hp) rfl
      by_contra hc'
      exact h (hpt ▸ neckPt_mem_openDisc (not_le.1 hc'))
    have h1 : F3 1 = 1 := by norm_num [F3]
    rw [unglueSec_core _ hc, unglueCap, if_neg hzx, ← hpd, unglueNeck, unglueVal,
      Neck.βa_one hβ (by rw [hp0]; simp only; linarith), h1, sub_self, zero_smul, zero_add,
      one_smul, stripExt_of_mem ⟨hp, by rw [hp0]; simp only; linarith⟩, hp0, hζ.boundary x hx, nv,
      ← hp0, hpt]

include hA hζ ha hβ in
lemma nv_unglueSec {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    A.nv (A.unglueSec β a ζ) x p = unglueNeck β a ζ x p := by
  have h : A.neck x (A.neckPt x p) = expPolar p := (A.neck x).right_inv (A.mem_neck_target hp)
  rw [nv, rd_unglueSec hA ha hβ hζ hx ((neckPt_mem_deep hp).2 hp), unglueCap,
    if_neg (A.neckPt_ne hp), h]
  obtain ⟨n, hn⟩ := gwIsoKD_logE_expPolar p
  have h1 : Function.Periodic (fun t => unglueNeck β a ζ x (p.1, t)) 1 :=
    fun t => unglueNeck_periodic hζ x _ t
  rw [hn]
  simpa using h1.int_mul n p.2

include hA hζ ha hβ in
/-- **`⊕_a` of the inverse is the identity.** -/
theorem totalGlue_unglueSec : A.totalGlue β a (A.unglueSec β a ζ) = ζ := by
  refine Prod.ext (funext fun z => ?_) (funext fun x => funext fun p => ?_)
  · by_cases hz : z ∈ A.glueCore a
    · rw [totalGlue_core hz, unglueSec_core _ hz]
    · rw [hζ.core_supp z hz]; exact if_neg hz
  · by_cases h : a (nodeOf x) ≠ 0 ∧ p.1 ∈ Icc 0 (lenAt a x)
    · obtain ⟨hx, hp⟩ := h
      have hx' : a (nodeOf (partner x)) ≠ 0 := by rwa [nodeOf_partner]
      have hq : (lenAt a x - p.1) ∈ Icc 0 (lenAt a x) :=
        ⟨sub_nonneg.2 hp.2, sub_le_self _ hp.1⟩
      have e1 := nv_unglueSec hA ha hβ hζ hx hp.1
      have e2 := nv_unglueSec hA ha hβ hζ hx'
        (p := (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2)) hq.1
      have e3 := glueVal_unglueVal (R := lenAt a x) (ϑ := glTwist (a (nodeOf x)))
        (M := glueMean a ζ x) hβ (G := stripExt (lenAt a x) (ζ.2 x))
        (G' := stripExt (lenAt a x) (ζ.2 (partner x))) (p := p) (by
          rw [stripExt_of_mem hq, stripExt_of_mem hp]; exact hζ.symm x hx p hp)
      rw [totalGlue_neck hx hp]
      rw [stripExt_of_mem hp] at e3
      refine Eq.trans ?_ e3
      rw [glueVal, glueVal, e1, e2, unglueNeck, unglueNeck, lenAt_partner,
        glueMean_partner hζ hx (hp.1.trans hp.2)]
    · rw [hζ.neck_supp x p h]; exact if_neg h

include hζ ha hβ in
lemma continuousAt_unglueCap {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) {z : X.S}
    (hz : z ∈ (A.neck x).source) : ContinuousAt (A.unglueCap β a ζ x) z := by
  have hc : ContinuousAt (A.neck x) z := (A.neck x).continuousAt hz
  by_cases hzx : z = x.1
  · subst hzx
    refine (continuousAt_const (y := glueMean a ζ x)).congr ?_
    have h1 : ∀ᶠ z in 𝓝 x.1, ‖A.neck x z‖ < Real.exp (-2 * Real.pi * (lenAt a x / 2 + 1)) := by
      have h0 : ‖A.neck x x.1‖ < Real.exp (-2 * Real.pi * (lenAt a x / 2 + 1)) := by
        rw [A.neck_zero, norm_zero]; exact Real.exp_pos _
      exact hc.norm.eventually (gt_mem_nhds h0)
    filter_upwards [h1, (A.neck x).open_source.mem_nhds hz] with z h2 h3
    by_cases h4 : z = x.1
    · rw [unglueCap, if_pos h4]
    · have hw : A.neck x z ≠ 0 := fun e => h4 ((A.neck x).injOn h3 (A.neck_mem x)
        (e.trans (A.neck_zero x).symm))
      rw [unglueCap, if_neg h4, unglueNeck, unglueVal, Neck.βa_zero hβ
        (lt_of_norm_expPolar_lt (by rw [expPolar_logE hw]; exact h2)).le, Neck.F3_zero]
      simp
  · have hw : A.neck x z ≠ 0 := fun e => hzx ((A.neck x).injOn hz (A.neck_mem x)
      (e.trans (A.neck_zero x).symm))
    refine (ContinuousAt.comp (g := fun w => unglueNeck β a ζ x (logE w))
      (continuousAt_comp_logE (unglueNeck_periodic hζ x) hw fun _ =>
        (continuous_unglueNeck ha hβ hζ hx).continuousAt) hc).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hzx] with z' h' using (if_neg h').symm

include hA hζ ha hβ in
/-- **The inverse is a continuous section.** -/
theorem isContSection_unglueSec (hu : Continuous u) : IsContSection u (A.unglueSec β a ζ) := by
  refine isContSection_of_rd hu fun z => ?_
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.deep x 0
  · obtain ⟨x, hx, hz⟩ := h
    refine ⟨A.neckQ x, A.neckQ_mem x, A.neck_image x z hz.1, ?_⟩
    have hcap := continuousAt_unglueCap (β := β) ha hβ hζ hx hz.1
    have h1 : ContinuousWithinAt
        (fun y => rd (A.neckQ x) (u y) (A.unglueSec β a ζ y)) (A.deep x 0) z :=
      hcap.continuousWithinAt.congr (fun y hy => rd_unglueSec hA ha hβ hζ hx hy)
        (rd_unglueSec hA ha hβ hζ hx hz)
    by_cases hz1 : z ∈ A.openDisc x
    · exact h1.continuousAt (Filter.mem_of_superset ((isOpen_openDisc x).mem_nhds hz1)
        (openDisc_subset x))
    · have hzc : z ∈ A.glueCore a := fun x' _ h' => hz1 (by
        have := hA.eq_of_mem hz (openDisc_subset x' h')
        subst this; exact h')
      have h2 : ContinuousWithinAt
          (fun y => rd (A.neckQ x) (u y) (A.unglueSec β a ζ y)) (A.glueCore a) z :=
        (hζ.core_cont z hzc _ (A.neckQ_mem x) (A.neck_image x z hz.1)).congr
          (fun y hy => by rw [unglueSec_core _ hy]) (by rw [unglueSec_core _ hzc])
      refine (h1.union h2).continuousAt ?_
      have h3 : ∀ᶠ y in 𝓝 z, ∀ x', x' ≠ x → y ∉ A.deep x' 0 := by
        refine eventually_all.2 fun x' => ?_
        by_cases hx' : x' = x
        · exact Eventually.of_forall fun _ h' => absurd hx' h'
        · have hz' : z ∉ A.deep x' 0 := fun h' => hx' (hA.eq_of_mem h' hz)
          filter_upwards [(isCompact_deep (A := A) (x := x') le_rfl).isClosed.isOpen_compl.mem_nhds
            hz'] with y hy _ using hy
      filter_upwards [h3] with y hy
      by_cases hyx : y ∈ A.deep x 0
      · exact Or.inl hyx
      · refine Or.inr fun x' _ h' => ?_
        by_cases hx' : x' = x
        · subst hx'; exact hyx (openDisc_subset _ h')
        · exact hy x' hx' (openDisc_subset _ h')
  · simp only [not_exists, not_and] at h
    refine ⟨chartAt E (u z), chartAt_mem (u z), mem_chart_source E (u z), ?_⟩
    have h1 : ∀ᶠ y in 𝓝 z, ∀ x, a (nodeOf x) ≠ 0 → y ∉ A.deep x 0 := by
      refine eventually_all.2 fun x => ?_
      by_cases hx : a (nodeOf x) = 0
      · exact Eventually.of_forall fun _ h' => absurd hx h'
      · filter_upwards [(isCompact_deep (A := A) (x := x) le_rfl).isClosed.isOpen_compl.mem_nhds
          (h x hx)] with y hy _ using hy
    have h2 : A.glueCore a ∈ 𝓝 z := by
      filter_upwards [h1] with y hy x hx h' using hy x hx (openDisc_subset x h')
    refine ((hζ.core_cont z (mem_of_mem_nhds h2) _ (chartAt_mem (u z))
      (mem_chart_source E (u z))).continuousAt h2).congr ?_
    filter_upwards [h2] with y hy
    rw [unglueSec_core _ hy]

include hA hζ ha in
/-- **The inverse has equal values at the nodal pairs.** -/
theorem isMatchingSection_unglueSec (hun : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) :
    IsMatchingSection X (A.unglueSec β a ζ) := by
  intro x y hxy
  let x' : nodalPts X := ⟨x, _, hxy, Sym2.mem_mk_left _ _⟩
  let y' : nodalPts X := ⟨y, _, hxy, Sym2.mem_mk_right _ _⟩
  have hy : y' = partner x' := mem_nodes_iff.1 hxy
  have hn : nodeOf y' = nodeOf x' := by rw [hy, nodeOf_partner]
  change A.unglueSec β a ζ x'.1 = A.unglueSec β a ζ y'.1
  by_cases hx : a (nodeOf x') = 0
  · have hc : ∀ y : nodalPts X, a (nodeOf y) = 0 → y.1 ∈ A.glueCore a := fun y hy x hx h => by
      have := hA.eq_of_mem (self_mem_deep y 0) (openDisc_subset x h)
      subst this; exact hx hy
    rw [unglueSec_core _ (hc x' hx), unglueSec_core _ (hc y' (hn ▸ hx)), hy]
    exact hζ.nodal x' hx
  · have hR := four_lt_lenAt ha hx
    rw [unglueSec_of_mem hA _ hx (self_mem_openDisc x'),
      unglueSec_of_mem hA _ (hn ▸ hx) (self_mem_openDisc y'), unglueCap, unglueCap, if_pos rfl,
      if_pos rfl, show u y'.1 = u x'.1 from (hun x y hxy).symm, A.neckQ_pair x' y' hxy, hy,
      glueMean_partner hζ hx (by linarith)]

/-! ## 5. The bijection -/

variable {σ : ℝ} {T : Set X.S} (hD : A.DeepNecks σ T) (hs : SmallFor σ a)

include hA hD hs hβ in
/-- **`⊕_a (π_a η) = ⊕_a η`.** -/
theorem totalGlue_projSec (hu : Continuous u) {η : Section E X} (hη : IsContSection u η)
    (hm : IsMatchingSection X η) :
    A.totalGlue β a (projSec A β a η) = A.totalGlue β a η := by
  have ha : ∀ n, ‖a n‖ < 1 / 2 := fun n => (hs n).1
  rw [projSec_eq_unglue hA ha hβ hD hs hu hη]
  exact totalGlue_unglueSec hA ha hβ (isGluedSection_totalGlue hβ hA ha hu hη hm)

include hA hD hs hβ hζ in
/-- **`π_a` fixes the inverse.** -/
theorem projSec_unglueSec (hu : Continuous u) :
    projSec A β a (A.unglueSec β a ζ) = A.unglueSec β a ζ := by
  have ha : ∀ n, ‖a n‖ < 1 / 2 := fun n => (hs n).1
  rw [projSec_eq_unglue hA ha hβ hD hs hu (isContSection_unglueSec hA ha hβ hζ hu),
    totalGlue_unglueSec hA ha hβ hζ]

include hD hs hβ in
/-- `π_a` is additive on the continuous sections. -/
lemma projSec_add (hu : Continuous u) {η ξ : Section E X} (hη : IsContSection u η)
    (hξ : IsContSection u ξ) :
    projSec A β a (η + ξ) = projSec A β a η + projSec A β a ξ := by
  funext z
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.deep x (lenAt a x / 2 - 1)
  · obtain ⟨x, hx, hz⟩ := h
    have hR := hs.four_le hx
    have hM : A.meanAt a (η + ξ) x = A.meanAt a η x + A.meanAt a ξ x := by
      have h1 : ∀ y : nodalPts X, ∫ t in Ioc (0 : ℝ) 1, A.nv (η + ξ) y (lenAt a x / 2, t) =
          (∫ t in Ioc (0 : ℝ) 1, A.nv η y (lenAt a x / 2, t)) +
            ∫ t in Ioc (0 : ℝ) 1, A.nv ξ y (lenAt a x / 2, t) := fun y => by
        simp only [nv_add]
        exact integral_add ((isNeckFun_nv hu hη y).integrableOn (by linarith))
          ((isNeckFun_nv hu hξ y).integrableOn (by linarith))
      rw [meanAt, meanAt, meanAt, vecMean, vecMean, vecMean, h1, h1]; module
    rw [Pi.add_apply, projSec_of_mem hD hs hx hz, projSec_of_mem hD hs hx hz,
      projSec_of_mem hD hs hx hz, ← map_add]
    congr 1
    simp only [capAt]
    split_ifs
    · exact hM
    · simp only [formulaAt, neckFormula, hM, nv_add]; module
  · simp only [not_exists, not_and] at h
    rw [Pi.add_apply, projSec_of_not h, projSec_of_not h, projSec_of_not h]; rfl

include hD hs in
lemma projSec_smul (c : ℝ) (η : Section E X) :
    projSec A β a (c • η) = c • projSec A β a η := by
  funext z
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.deep x (lenAt a x / 2 - 1)
  · obtain ⟨x, hx, hz⟩ := h
    have hM : A.meanAt a (c • η) x = c • A.meanAt a η x := by
      simp only [meanAt, vecMean, nv_smul, integral_smul]; module
    rw [Pi.smul_apply, projSec_of_mem hD hs hx hz, projSec_of_mem hD hs hx hz, ← map_smul]
    congr 1
    simp only [capAt]
    split_ifs
    · exact hM
    · simp only [formulaAt, neckFormula, hM, nv_smul]; module
  · simp only [not_exists, not_and] at h
    rw [Pi.smul_apply, projSec_of_not h, projSec_of_not h]; rfl

/-- **The continuous sections with equal values at the nodal pairs and `π_a η = η`.** -/
def fixedSections (hD : A.DeepNecks σ T) (hs : SmallFor σ a) (hβ : IsCutoff β)
    (hu : Continuous u) : Submodule ℝ (Section E X) where
  carrier := {η | IsContSection u η ∧ IsMatchingSection X η ∧ projSec A β a η = η}
  zero_mem' := by
    refine ⟨fun x => by simpa using continuousAt_const, fun _ _ _ => rfl, ?_⟩
    have h := projSec_smul (β := β) hD hs 0 (0 : Section E X)
    rwa [zero_smul, zero_smul] at h
  add_mem' := by
    rintro η ξ ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨fun x => ?_, fun x y h => ?_, ?_⟩
    · exact ((h1 x).add (h1' x)).congr (Eventually.of_forall fun y => (map_add _ _ _).symm)
    · exact congrArg₂ (· + ·) (h2 x y h) (h2' x y h)
    · rw [projSec_add hβ hD hs hu h1 h1', h3, h3']
  smul_mem' := by
    rintro c η ⟨h1, h2, h3⟩
    refine ⟨fun x => ?_, fun x y h => ?_, ?_⟩
    · exact ((h1 x).const_smul c).congr (Eventually.of_forall fun y => (map_smul _ _ _).symm)
    · exact congrArg (c • ·) (h2 x y h)
    · rw [projSec_smul hD hs, h3]

/-- **The gluing `⊕_a` is a linear bijection** from the continuous sections `η` with equal values at
the nodal pairs and `π_a η = η` onto the continuous sections over `S_a`, for all the nodes of an
arbitrary nodal surface. -/
def totalGlueEquiv (hA : A.DisjointNecks) (hD : A.DeepNecks σ T) (hs : SmallFor σ a)
    (hβ : IsCutoff β) (hu : Continuous u) (hun : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) :
    fixedSections hD hs hβ hu ≃ₗ[ℝ] A.gluedSections a where
  toFun η := ⟨A.totalGlue β a η.1,
    isGluedSection_totalGlue hβ hA (fun n => (hs n).1) hu η.2.1 η.2.2.1⟩
  map_add' η ξ := Subtype.ext (map_add (A.totalGlue β a) η.1 ξ.1)
  map_smul' c η := Subtype.ext (map_smul (A.totalGlue β a) c η.1)
  invFun ζ := ⟨A.unglueSec β a ζ.1, isContSection_unglueSec hA (fun n => (hs n).1) hβ ζ.2 hu,
    isMatchingSection_unglueSec hA (fun n => (hs n).1) ζ.2 hun,
    projSec_unglueSec hA hβ ζ.2 hD hs hu⟩
  left_inv η := Subtype.ext
    ((projSec_eq_unglue hA (fun n => (hs n).1) hβ hD hs hu η.2.1).symm.trans η.2.2.2)
  right_inv ζ := Subtype.ext (totalGlue_unglueSec hA (fun n => (hs n).1) hβ ζ.2)

lemma totalGlueEquiv_apply (hu : Continuous u) (hun : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
    (η : fixedSections hD hs hβ hu) :
    (totalGlueEquiv hA hD hs hβ hu hun η).1 = A.totalGlue β a η.1 := rfl

/-! ## 6. The anti-gluing -/

include hβ in
/-- The anti-gluings at the two points of a pair differ by the sign. -/
lemma antiGlue_partner (η : Section E X) (x : nodalPts X) (p : ℝ × ℝ) :
    A.antiGlue β a η (partner x) (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2) =
      -A.antiGlue β a η x p := by
  simp only [antiGlue, lenAt_partner, nodeOf_partner, partner_partner, meanAt_partner]
  exact antiVal_symm hβ p

include hD hs hβ in
/-- **`π_a η = η` if and only if `⊖_a η = 0`** on the cylinders of all the nodal points with
`a ≠ 0`. -/
theorem projSec_eq_self_iff_antiGlue (hu : Continuous u) {η : Section E X}
    (hη : IsContSection u η) :
    projSec A β a η = η ↔ ∀ x, a (nodeOf x) ≠ 0 → ∀ p, A.antiGlue β a η x p = 0 := by
  constructor
  · intro h x hx p
    have hR := hs.four_le hx
    have hx' : a (nodeOf (partner x)) ≠ 0 := by rwa [nodeOf_partner]
    have key : ∀ y, a (nodeOf y) ≠ 0 → ∀ q : ℝ × ℝ, 0 ≤ q.1 →
        A.formulaAt β a η y q = A.nv η y q := fun y hy q hq => by
      rw [← nv_projSec hD hs hβ hu hη hy hq, h]
    refine antiVal_eq_zero hβ (fun hb => key x hx p ?_) fun hb => ?_
    · by_contra hc
      exact hb (Neck.βa_one hβ (by linarith))
    · have h1 := key _ hx' (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2) (by
        by_contra hc
        exact hb (Neck.βa_zero hβ (by simp only at hc; linarith)))
      simpa only [formulaAt, lenAt_partner, nodeOf_partner, partner_partner, meanAt_partner]
        using h1
  · intro h
    funext z
    by_cases hz : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.deep x (lenAt a x / 2 - 1)
    · obtain ⟨x, hx, hz⟩ := hz
      have hR := hs.four_le hx
      have hz0 : z ∈ A.deep x 0 := deep_mono (by linarith) hz
      have hf : ∀ p, A.formulaAt β a η x p = A.nv η x p := fun p => by
        have h1 := neckFormula_sub (β := β) (R := lenAt a x) (ϑ := glTwist (a (nodeOf x)))
          (M := A.meanAt a η x) (Gx := A.nv η x) (Gy := A.nv η (partner x)) p
        have h2 : antiVal β (lenAt a x) (glTwist (a (nodeOf x))) (A.meanAt a η x) (A.nv η x)
          (A.nv η (partner x)) p = 0 := h x hx p
        rw [h2, smul_zero] at h1
        exact sub_eq_zero.1 h1
      refine rd_injective (A.neckQ_mem x) (A.neck_image x z hz.1) ?_
      rw [projSec_eq_formula hD hs hβ hx hz0, capAt]
      split_ifs with hzx
      · -- at the nodal point, by continuity along the neck
        subst hzx
        have hc := hη.continuousAt_rd hu (A.neckQ_mem x) (A.neck_image x x.1 (A.neck_mem x))
        have ht : Tendsto (fun s : ℝ => A.neckPt x (s, 0)) atTop (𝓝 x.1) := by
          have h1 : Tendsto (fun s : ℝ => expPolar (s, 0)) atTop (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            simp only [norm_expPolar]
            refine Real.tendsto_exp_atBot.comp ?_
            exact tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos])
          have h2 : ContinuousAt (A.neck x).symm 0 :=
            (A.neck x).continuousAt_symm (A.neck_target x (mem_closedBall_self zero_le_one))
          have h3 : (A.neck x).symm 0 = x.1 := by
            rw [← A.neck_zero x, (A.neck x).left_inv (A.neck_mem x)]
          rw [← h3]; exact h2.tendsto.comp h1
        have h4 : Tendsto (fun s : ℝ => A.nv η x (s, 0)) atTop
            (𝓝 (rd (A.neckQ x) (u x.1) (η x.1))) := hc.tendsto.comp ht
        refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h4
        filter_upwards [eventually_ge_atTop (lenAt a x / 2 + 1)] with s hs'
        rw [← hf, formulaAt, neckFormula_far hβ (by simpa using hs')]
      · obtain ⟨-, -, hpt⟩ := polar_of_mem_deep hz0 hzx
        rw [hf, nv, hpt]
    · simp only [not_exists, not_and] at hz
      exact projSec_of_not hz

end Small

end HolAtlas

end GWMemoir.General
