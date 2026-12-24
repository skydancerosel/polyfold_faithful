import GWMemoir.General.LinearCRLinearization
import GWMemoir.General.HatTotalGluing
import GWMemoir.General.ExponentialSection

/-!
# The Cauchy–Riemann section in local coordinates and the filled section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.2–§4.5: the local form
(4.2) of the Cauchy–Riemann section, the filled section (4.4)–(4.6), the formula (4.17) on the
necks, and the bundle maps `δ(v)`, `δ(a, v)` of (3.7), (3.8).

`X` is an arbitrary nodal surface, `u : S → Q` a smooth map, `A` holomorphic coordinates along `u`,
`L` a local addition of `Q` (the map `exp`), `Γ` the complex transport, `a` the gluing parameters at
all the nodes, `j'` a second almost complex structure on `S` (the value `j(v)` of a deformation of
the structure `j` of `X`) and `η` a section of `u^*TQ`.  As in `GWMemoir.General.HatTotalGluing`
forms over the glued surface `S_a` are pairs: a form over the core and the values on `∂_s` on the
necks.

## Definitions

* `deltaMap X j'`: `δ = ½ (id - j ∘ j') : (TS, j') → (TS, j)`; `dbarStr`: `½ (Tw + J(w) Tw j')`.
* `crSection u J L j' η`: `Γ(exp_u η, u)⁻¹ ∘ ∂̄_{J, j'}(exp_u η) ∘ δ⁻¹`, a `(0,1)`-form for `j`.
* `HolAtlas.glueU`, `HolAtlas.glueH`: `⊕_a u` and `⊕_a η` on the necks, in the charts of `Q`;
  `HolAtlas.crNeck`: `Γ(exp_{⊕u} ⊕η, ⊕u)⁻¹ ∂̄_J(exp_{⊕u} ⊕η)` on `∂_s`, on the necks.
* `HolAtlas.gluedCR`: the form over `S_a` with these two parts.
* `HolAtlas.antiCR`: `(∂_s + J(u(x)) ∂_t) ⊖_a η`, the right-hand side of the second equation (4.4).
* `HolAtlas.hatCap`: the form with vanishing hat gluing and given hat anti-gluing.
* **`HolAtlas.localCR`**: the principal part `f(a, v, η)` of (4.2).
* **`HolAtlas.filledCR`**: the principal part `f̂(a, v, η)` of the filled section (4.5).

## Main results

* `deltaMap_comp`: `δ ∘ j' = j ∘ δ`; `crSection_anti`; `crSection_eq_crCurve`: for `j' = j` it is
  the section of `GWMemoir.General.LinearCRLinearization`.
* `HolAtlas.crNeck_partner`, `HolAtlas.antiCR_partner`: the values in the two coordinates of a neck.
* `HolAtlas.filledCR_of_mem`, `HolAtlas.filledCR_core`: the formulas for `f̂`.
* `HolAtlas.hatTotalGlue_hatCap`, `HolAtlas.hatAntiGlue_hatCap`.
* **`HolAtlas.hatTotalGlue_filledCR_of`**, **`HolAtlas.hatAntiGlue_filledCR_of`**: the equations
  (4.4), if the form over `S_a` is continuous.
* `HolAtlas.filledCR_eq_localCR`: `f̂ = f` where `⊖_a η = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa F3 glLength glTwist)
open HolAtlas (rd rdInv)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-! ## 1. The section over `S` -/

lemma str_sq (j' : AlmostComplexStructure E2 X.S) (y : X.S) (v : E2) :
    j'.J y (j'.J y v) = -v := by
  have := congrArg (fun L : E2 →L[ℝ] E2 => L v) (j'.sq y)
  simpa using this

variable (X) in
/-- **The bundle map** `δ = ½ (id - j ∘ j') : (TS, j') → (TS, j)` of (3.7). -/
def deltaMap (j' : AlmostComplexStructure E2 X.S) (y : X.S) : E2 →L[ℝ] E2 :=
  (1 / 2 : ℝ) • (1 - (X.j.J y).comp (j'.J y))

lemma deltaMap_apply (j' : AlmostComplexStructure E2 X.S) (y : X.S) (v : E2) :
    deltaMap X j' y v = (1 / 2 : ℝ) • (v - X.j.J y (j'.J y v)) := rfl

/-- `δ` is complex linear. -/
lemma deltaMap_comp (j' : AlmostComplexStructure E2 X.S) (y : X.S) (v : E2) :
    deltaMap X j' y (j'.J y v) = X.j.J y (deltaMap X j' y v) := by
  rw [deltaMap_apply, deltaMap_apply, str_sq, map_smul, map_sub, str_sq, map_neg, sub_neg_eq_add,
    sub_neg_eq_add, add_comm]

/-- `δ = id` at the points where `j' = j`. -/
lemma deltaMap_eq_one {j' : AlmostComplexStructure E2 X.S} {y : X.S} (h : j'.J y = X.j.J y) :
    deltaMap X j' y = 1 := by
  ext1 v
  rw [deltaMap_apply, h, str_sq, sub_neg_eq_add, ← two_smul ℝ v, smul_smul]
  norm_num

lemma deltaMap_inverse_comp (j' : AlmostComplexStructure E2 X.S) (y : X.S) (v : E2) :
    Ring.inverse (deltaMap X j' y) (X.j.J y v) = j'.J y (Ring.inverse (deltaMap X j' y) v) := by
  by_cases hu : IsUnit (deltaMap X j' y)
  · have h1 : ∀ b, deltaMap X j' y (Ring.inverse (deltaMap X j' y) b) = b := fun b =>
      congrArg (fun T : E2 →L[ℝ] E2 => T b) (Ring.mul_inverse_cancel _ hu)
    have h2 : ∀ b, Ring.inverse (deltaMap X j' y) (deltaMap X j' y b) = b := fun b =>
      congrArg (fun T : E2 →L[ℝ] E2 => T b) (Ring.inverse_mul_cancel _ hu)
    have h3 := deltaMap_comp j' y (Ring.inverse (deltaMap X j' y) v)
    rw [h1] at h3
    rw [← h3, h2]
  · rw [Ring.inverse_non_unit _ hu]; simp

/-- `∂̄_{J, j'}(w) = ½ (Tw + J(w) ∘ Tw ∘ j')` at the point `y`. -/
def dbarStr (J : AlmostComplexStructure E Q) (j' : AlmostComplexStructure E2 X.S) (w : X.S → Q)
    (y : X.S) : E2 →L[ℝ] E :=
  (1 / 2 : ℝ) • ((dAt w y : E2 →L[ℝ] E) + (J.J (w y)).comp ((dAt w y : E2 →L[ℝ] E).comp (j'.J y)))

lemma dbarStr_anti (J : AlmostComplexStructure E Q) (j' : AlmostComplexStructure E2 X.S)
    (w : X.S → Q) (y : X.S) (v : E2) :
    dbarStr J j' w y (j'.J y v) = -(J.J (w y) (dbarStr J j' w y v)) := by
  have h : ∀ v, dbarStr J j' w y v = (1 / 2 : ℝ) • ((dAt w y : E2 →L[ℝ] E) v +
    J.J (w y) ((dAt w y : E2 →L[ℝ] E) (j'.J y v))) := fun v => rfl
  rw [h, h, str_sq, map_neg, map_neg, map_smul, map_add, target_sq]
  module

section Section

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) (u)

/-- `Γ⁻¹` is complex linear. -/
lemma transport_inverse_comp (q : Q) (v b : E) :
    J.J q (Ring.inverse (L.transport J q v) b) =
      Ring.inverse (L.transport J q v) (J.J (L.ex ⟨q, v⟩) b) := by
  set Γ : E →L[ℝ] E := L.transport J q v
  have hΓ : ∀ a, Γ (J.J q a) = J.J (L.ex ⟨q, v⟩) (Γ a) := fun a =>
    congrArg (fun T : E →L[ℝ] E => T a) (L.transport_comp_J J q v)
  by_cases hu : IsUnit Γ
  · have h1 : ∀ b, Γ (Ring.inverse Γ b) = b := fun b =>
      congrArg (fun T : E →L[ℝ] E => T b) (Ring.mul_inverse_cancel _ hu)
    have h2 : ∀ b, Ring.inverse Γ (Γ b) = b := fun b =>
      congrArg (fun T : E →L[ℝ] E => T b) (Ring.inverse_mul_cancel _ hu)
    have h3 := hΓ (Ring.inverse Γ b)
    rw [h1] at h3
    rw [← h3, h2]
  · rw [Ring.inverse_non_unit _ hu, zero_apply, zero_apply, map_zero]

open Classical in
/-- **The Cauchy–Riemann section near `u`** over `S`:
`Γ(exp_u η, u)⁻¹ ∘ ½ [T(exp_u η) + J(exp_u η) ∘ T(exp_u η) ∘ j'] ∘ δ⁻¹`, and `0` at the nodal
points. -/
def crSection (j' : AlmostComplexStructure E2 X.S) (η : Section E X) : Form E X := fun y =>
  if y ∈ nodalPts X then 0 else
    ((Ring.inverse (L.transport J (u y) (η y))).comp (dbarStr J j' (expMap L u η) y)).comp
      (Ring.inverse (deltaMap X j' y))

variable {J L u}

lemma crSection_node {j' : AlmostComplexStructure E2 X.S} {η : Section E X} {y : X.S}
    (hy : y ∈ nodalPts X) : crSection u J L j' η y = 0 := if_pos hy

lemma crSection_off {j' : AlmostComplexStructure E2 X.S} {η : Section E X} {y : X.S}
    (hy : y ∉ nodalPts X) : crSection u J L j' η y =
      ((Ring.inverse (L.transport J (u y) (η y))).comp (dbarStr J j' (expMap L u η) y)).comp
        (Ring.inverse (deltaMap X j' y)) := if_neg hy

/-- **The section takes values in the `(0,1)`-forms** for the structure `j` of `X`. -/
theorem crSection_anti (j' : AlmostComplexStructure E2 X.S) (η : Section E X) (y : X.S) (v : E2) :
    crSection u J L j' η y (X.j.J y v) = -(J.J (u y) (crSection u J L j' η y v)) := by
  by_cases hy : y ∈ nodalPts X
  · rw [crSection_node hy]; simp
  · have h : ∀ v, crSection u J L j' η y v = Ring.inverse (L.transport J (u y) (η y))
        (dbarStr J j' (expMap L u η) y (Ring.inverse (deltaMap X j' y) v)) := fun v => by
      rw [crSection_off hy]; rfl
    rw [h, h, deltaMap_inverse_comp, dbarStr_anti, map_neg]
    exact congrArg Neg.neg (transport_inverse_comp J L (u y) (η y) _).symm

/-- Where `j' = j` the section is that of `GWMemoir.General.LinearCRLinearization`. -/
lemma crSection_eq_crCurve {j' : AlmostComplexStructure E2 X.S} {η : Section E X} {y : X.S}
    (hy : y ∉ nodalPts X) (h : j'.J y = X.j.J y) (ε : ℝ) :
    crSection u J L j' (ε • η) y = crCurve u J L η y ε := by
  rw [crSection_off hy, deltaMap_eq_one h, Ring.inverse_one]
  have : dbarStr J j' (expMap L u (ε • η)) y = dbarAt J (expMap L u (ε • η)) y := by
    rw [dbarStr, dbarAt, h]
  rw [this]; rfl

end Section

/-! ## 2. The necks -/

/-- The derivative of a function composed with a point reflection. -/
lemma fderiv_comp_reflect {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V → W) (c p v : V) :
    fderiv ℝ (fun q => f (c - q)) p v = -fderiv ℝ f (c - p) v := by
  have h1 : (fun q => f (c - q)) = (fun r => f (c + r)) ∘ (ContinuousLinearEquiv.neg ℝ : V ≃L[ℝ] V) :=
    funext fun q => by simp [sub_eq_add_neg]
  rw [h1, ContinuousLinearEquiv.comp_right_fderiv, fderiv_comp_add_left]
  simp [sub_eq_add_neg]

namespace HolAtlas

variable (A : HolAtlas (E := E) X u) (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)
  (β : ℝ → ℝ) (a : X.nodes → ℂ)

/-- The map `u` on the coordinate disc at `x`, in the chart of `Q`. -/
def neckU (x : nodalPts X) (p : ℝ × ℝ) : E := A.neckQ x (u (A.neckPt x p))

/-- `⊕_a u` on the neck at `x`, in the chart of `Q`. -/
def glueU (x : nodalPts X) : ℝ × ℝ → E :=
  glueVal β (lenAt a x) (glTwist (a (nodeOf x))) (A.neckU x) (A.neckU (partner x))

/-- `⊕_a η` on the neck at `x`, in the chart of `Q`. -/
def glueH (η : Section E X) (x : nodalPts X) : ℝ × ℝ → E :=
  glueVal β (lenAt a x) (glTwist (a (nodeOf x))) (A.nv η x) (A.nv η (partner x))

/-- **The Cauchy–Riemann section on the neck at `x`**: the value on `∂_s` of
`Γ(exp_{⊕u} ⊕η, ⊕u)⁻¹ ∘ ∂̄_J(exp_{⊕u} ⊕η)`, in the chart of `Q`. -/
def crNeck (η : Section E X) (x : nodalPts X) (p : ℝ × ℝ) : E :=
  crModel J L (A.neckQ x) ((A.glueU β a x p, A.glueH β a η x p),
    (fderiv ℝ (A.glueU β a x) p (1, 0), fderiv ℝ (A.glueH β a η x) p (1, 0)),
    (fderiv ℝ (A.glueU β a x) p (0, 1), fderiv ℝ (A.glueH β a η x) p (0, 1)))

/-- **The second equation of (4.4)**: `(∂_s + J(u(x)) ∂_t) ⊖_a η` on the cylinder of `x`. -/
def antiCR (η : Section E X) (x : nodalPts X) (p : ℝ × ℝ) : E :=
  fderiv ℝ (A.antiGlue β a η x) p (1, 0) +
    readJ J (A.neckQ x) (A.neckQ x (u x.1)) (fderiv ℝ (A.antiGlue β a η x) p (0, 1))

open Classical in
/-- **The Cauchy–Riemann section over `S_a`**, as a form over the core and the values on `∂_s` on
the necks. -/
def gluedCR (j' : AlmostComplexStructure E2 X.S) (η : Section E X) :
    Form E X × (nodalPts X → ℝ × ℝ → E) :=
  (fun z => if z ∈ A.glueCore a then crSection u J L j' η z else 0,
    fun x p => if a (nodeOf x) ≠ 0 ∧ p.1 ∈ Icc 0 (lenAt a x) then A.crNeck J L β a η x p else 0)

variable (JJ : ComplexAlong (E := E) u)

/-- The factor `(1 - β)/(β² + (1 - β)²)`. -/
def F4 (b : ℝ) : ℝ := (1 - b) / (b ^ 2 + (1 - b) ^ 2)

open Classical in
/-- **The form with hat gluing `0` and hat anti-gluing `K`.** -/
def hatCap (K : nodalPts X → ℝ × ℝ → E) : Form E X := fun z =>
  if h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x ∧ z ≠ x.1 then
    A.capForm JJ (fun p => -(F4 (βa β (lenAt a h.choose) p.1) • K h.choose p)) h.choose z else 0

/-- **The principal part `f(a, v, η)` of the Cauchy–Riemann section**, (4.2) and (4.3): the form with
`⊕̂_a f = Γ(⊕ exp_u η, ⊕ u)⁻¹ ∘ ∂̄_J(⊕ exp_u η) ∘ δ⁻¹` and `⊖̂_a f = 0`. -/
def localCR (j' : AlmostComplexStructure E2 X.S) (η : Section E X) : Form E X :=
  A.hatUnglue JJ β a (A.gluedCR J L β a j' η)

/-- **The principal part `f̂(a, v, η)` of the filled section**, (4.4) and (4.5): the form with
`⊕̂_a f̂ = Γ(⊕ exp_u η, ⊕ u)⁻¹ ∘ ∂̄_J(⊕ exp_u η) ∘ δ⁻¹` and
`⊖̂_a f̂ (∂_s) = (∂_s + J(u(x)) ∂_t) ⊖_a η`. -/
def filledCR (j' : AlmostComplexStructure E2 X.S) (η : Section E X) : Form E X :=
  A.localCR J L β a JJ j' η + A.hatCap β a JJ (A.antiCR J β a η)

variable {A J L β a JJ}

/-! ### The two coordinates of a neck -/

lemma F4_symm (b : ℝ) : F4 (1 - b) = F3 b := by
  rw [F4, F3, sub_sub_cancel, add_comm]

lemma glueU_partner (hβ : IsCutoff β) (x : nodalPts X) (q : ℝ × ℝ) :
    A.glueU β a (partner x) q = A.glueU β a x ((lenAt a x, glTwist (a (nodeOf x))) - q) := by
  have h := glueVal_symm (R := lenAt a x) (ϑ := glTwist (a (nodeOf x))) (Gx := A.neckU x)
    (Gy := A.neckU (partner x)) hβ ((lenAt a x, glTwist (a (nodeOf x))) - q)
  simp only [Prod.fst_sub, Prod.snd_sub, sub_sub_cancel] at h
  rw [glueU, glueU, lenAt_partner, nodeOf_partner, partner_partner]
  exact h

lemma glueH_partner (hβ : IsCutoff β) (η : Section E X) (x : nodalPts X) (q : ℝ × ℝ) :
    A.glueH β a η (partner x) q = A.glueH β a η x ((lenAt a x, glTwist (a (nodeOf x))) - q) := by
  have h := glueVal_symm (R := lenAt a x) (ϑ := glTwist (a (nodeOf x))) (Gx := A.nv η x)
    (Gy := A.nv η (partner x)) hβ ((lenAt a x, glTwist (a (nodeOf x))) - q)
  simp only [Prod.fst_sub, Prod.snd_sub, sub_sub_cancel] at h
  rw [glueH, glueH, lenAt_partner, nodeOf_partner, partner_partner]
  exact h

lemma antiGlue_reflect (hβ : IsCutoff β) (η : Section E X) (x : nodalPts X) (q : ℝ × ℝ) :
    A.antiGlue β a η (partner x) q =
      -A.antiGlue β a η x ((lenAt a x, glTwist (a (nodeOf x))) - q) := by
  have h := antiVal_symm (R := lenAt a x) (ϑ := glTwist (a (nodeOf x))) (M := A.meanAt a η x)
    (Gx := A.nv η x) (Gy := A.nv η (partner x)) hβ ((lenAt a x, glTwist (a (nodeOf x))) - q)
  simp only [Prod.fst_sub, Prod.snd_sub, sub_sub_cancel] at h
  rw [antiGlue, antiGlue, lenAt_partner, nodeOf_partner, partner_partner, meanAt_partner]
  exact h

lemma crModel_neg (ψ : OpenPartialHomeomorph Q E) (z : E × E) (p q : E × E) :
    crModel J L ψ (z, -p, -q) = -crModel J L ψ (z, p, q) := by
  simp only [crModel, map_neg, ← neg_add, smul_neg]

/-- `u` is equal at the points of a nodal pair. -/
lemma neckQ_partner (hu : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) (x : nodalPts X) :
    u (partner x).1 = u x.1 ∧ A.neckQ (partner x) = A.neckQ x :=
  ⟨(hu _ _ (pair_mem x)).symm, (A.neckQ_pair x (partner x) (pair_mem x)).symm⟩

/-- **The section in the two coordinates of a neck**: `∂_s` changes the sign. -/
lemma crNeck_partner (hβ : IsCutoff β) (hu : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
    (η : Section E X) (x : nodalPts X) (p : ℝ × ℝ) :
    A.crNeck J L β a η (partner x) ((lenAt a x, glTwist (a (nodeOf x))) - p) =
      -A.crNeck J L β a η x p := by
  have e1 : A.glueU β a (partner x) = fun q => A.glueU β a x
      ((lenAt a x, glTwist (a (nodeOf x))) - q) := funext (glueU_partner hβ x)
  have e2 : A.glueH β a η (partner x) = fun q => A.glueH β a η x
      ((lenAt a x, glTwist (a (nodeOf x))) - q) := funext (glueH_partner hβ η x)
  rw [crNeck, crNeck, (neckQ_partner (A := A) hu x).2, e1, e2]
  simp only [fderiv_comp_reflect, sub_sub_cancel]
  exact crModel_neg _ _ (_, _) (_, _)

lemma antiCR_partner (hβ : IsCutoff β) (hu : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
    (η : Section E X) (x : nodalPts X) (p : ℝ × ℝ) :
    A.antiCR J β a η (partner x) ((lenAt a x, glTwist (a (nodeOf x))) - p) =
      A.antiCR J β a η x p := by
  have e1 : A.antiGlue β a η (partner x) = fun q => -A.antiGlue β a η x
      ((lenAt a x, glTwist (a (nodeOf x))) - q) := funext (antiGlue_reflect hβ η x)
  rw [antiCR, antiCR, (neckQ_partner (A := A) hu x).1, (neckQ_partner (A := A) hu x).2, e1]
  simp only [fderiv_fun_neg, neg_apply, fderiv_comp_reflect, sub_sub_cancel, neg_neg]

lemma fderiv_periodic {f : ℝ × ℝ → E} (hf : ∀ s t, f (s, t + 1) = f (s, t)) (s t : ℝ) :
    fderiv ℝ f (s, t + 1) = fderiv ℝ f (s, t) := by
  have h : (fun q => f (q + ((0 : ℝ), (1 : ℝ)))) = f := funext fun q => by
    rw [← hf q.1 q.2]; congr 1; ext <;> simp
  have := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (s, t)) ((0 : ℝ), (1 : ℝ))
  rw [h] at this
  rw [this]; simp

lemma glueVal_periodic {R ϑ : ℝ} {f g : ℝ × ℝ → E} (hf : ∀ s t, f (s, t + 1) = f (s, t))
    (hg : ∀ s t, g (s, t + 1) = g (s, t)) (s t : ℝ) :
    glueVal β R ϑ f g (s, t + 1) = glueVal β R ϑ f g (s, t) := by
  have h : g (R - s, ϑ - (t + 1)) = g (R - s, ϑ - t) := by
    rw [← hg (R - s) (ϑ - (t + 1))]; congr 2; ring
  simp only [glueVal, hf, h]

lemma antiGlue_add_one (η : Section E X) (x : nodalPts X) (s t : ℝ) :
    A.antiGlue β a η x (s, t + 1) = A.antiGlue β a η x (s, t) := by
  have h : A.nv η (partner x) (lenAt a x - s, glTwist (a (nodeOf x)) - (t + 1)) =
      A.nv η (partner x) (lenAt a x - s, glTwist (a (nodeOf x)) - t) := by
    rw [← nv_periodic η (partner x) (lenAt a x - s) (glTwist (a (nodeOf x)) - (t + 1))]
    congr 2; ring
  simp only [antiGlue, antiVal, nv_periodic, h]

lemma neckU_periodic (x : nodalPts X) (s t : ℝ) :
    A.neckU x (s, t + 1) = A.neckU x (s, t) := by simp only [neckU, A.neckPt_add_one]

lemma glueU_periodic (x : nodalPts X) (s t : ℝ) :
    A.glueU β a x (s, t + 1) = A.glueU β a x (s, t) :=
  glueVal_periodic (neckU_periodic x) (neckU_periodic _) s t

lemma glueH_periodic (η : Section E X) (x : nodalPts X) (s t : ℝ) :
    A.glueH β a η x (s, t + 1) = A.glueH β a η x (s, t) :=
  glueVal_periodic (nv_periodic η x) (nv_periodic η _) s t

lemma crNeck_periodic (η : Section E X) (x : nodalPts X) (s t : ℝ) :
    A.crNeck J L β a η x (s, t + 1) = A.crNeck J L β a η x (s, t) := by
  simp only [crNeck, glueU_periodic, glueH_periodic, fderiv_periodic (glueU_periodic x),
    fderiv_periodic (glueH_periodic η x)]

lemma antiCR_periodic (η : Section E X) (x : nodalPts X) (s t : ℝ) :
    A.antiCR J β a η x (s, t + 1) = A.antiCR J β a η x (s, t) := by
  simp only [antiCR, fderiv_periodic (antiGlue_add_one η x)]

/-! ### The form with given hat anti-gluing -/

section Cap

variable {K : nodalPts X → ℝ × ℝ → E}

lemma hatCap_of_mem (hA : A.DisjointNecks) (K : nodalPts X → ℝ × ℝ → E) {x : nodalPts X}
    (ha : a (nodeOf x) ≠ 0) {z : X.S} (hz : z ∈ A.openDisc x) (hzx : z ≠ x.1) :
    A.hatCap β a JJ K z =
      A.capForm JJ (fun p => -(F4 (βa β (lenAt a x) p.1) • K x p)) x z := by
  have h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x ∧ z ≠ x.1 := ⟨x, ha, hz, hzx⟩
  have hx : h.choose = x :=
    hA.eq_of_mem (openDisc_subset _ h.choose_spec.2.1) (openDisc_subset _ hz)
  rw [hatCap, dif_pos h, hx]

lemma hatCap_core (K : nodalPts X → ℝ × ℝ → E) {z : X.S} (hz : z ∈ A.glueCore a) :
    A.hatCap β a JJ K z = 0 := dif_neg fun ⟨x, h1, h2, _⟩ => hz x h1 h2

lemma hatCap_node (hA : A.DisjointNecks) (K : nodalPts X → ℝ × ℝ → E) (x : nodalPts X) :
    A.hatCap β a JJ K x.1 = 0 :=
  dif_neg fun ⟨x', _, h2, h3⟩ => h3 (congrArg Subtype.val
    (hA.eq_of_mem (self_mem_deep x 0) (openDisc_subset _ h2)))

lemma isAnti_hatCap (hA : A.DisjointNecks) (K : nodalPts X → ℝ × ℝ → E) (z : X.S) :
    JJ.IsAnti (A.hatCap β a JJ K) z := by
  intro v
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x ∧ z ≠ x.1
  · obtain ⟨x, hx, hz, hzx⟩ := h
    rw [hatCap_of_mem hA K hx hz hzx]; exact capForm_anti hz.1 v
  · rw [hatCap, dif_neg h]; simp

variable (hA : A.DisjointNecks) (ha : ∀ n, ‖a n‖ < 1 / 2) (hβ : IsCutoff β)
  (hper : ∀ x s t, K x (s, t + 1) = K x (s, t))
  (hsymm : ∀ x p, K (partner x) ((lenAt a x, glTwist (a (nodeOf x))) - p) = K x p)

include hA ha hβ hper in
/-- The value of the form on `∂_s`. -/
lemma formVal_hatCap {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    A.formVal (A.hatCap β a JJ K) x p = -(F4 (βa β (lenAt a x) p.1) • K x p) := by
  have hR := four_lt_lenAt ha hx
  rcases hp.eq_or_lt with h0 | h0
  · have hc : A.neckPt x p ∈ A.glueCore a := by
      have := neckPt_zero_mem_glueCore (a := a) hA x p.2
      rwa [show ((0 : ℝ), p.2) = p from Prod.ext h0 rfl] at this
    rw [formVal_apply, hatCap_core K hc, Neck.βa_one hβ (by rw [← h0]; linarith)]
    simp [F4]
  · have h : A.neck x (A.neckPt x p) = expPolar p := (A.neck x).right_inv (A.mem_neck_target hp)
    rw [← nval_neckPt _ x hp, nval_of_cap (JJ := JJ) (A.neckPt_mem hp) (A.neckPt_ne hp)
      (hatCap_of_mem hA K hx (neckPt_mem_openDisc h0) (A.neckPt_ne hp)), h]
    have hq : (logE (expPolar p)).1 = p.1 := (expPolar_injOn (expPolar_logE (expPolar_ne_zero p))).1
    simp only [hq, comp_logE_expPolar (hper x)]

include hA ha hβ hper hsymm in
/-- The values at the two points of a pair. -/
lemma formVal_hatCap_partner {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) {p : ℝ × ℝ}
    (hp : p.1 ≤ lenAt a x) : A.formVal (A.hatCap β a JJ K) (partner x)
      (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2) = -(F3 (βa β (lenAt a x) p.1) • K x p) := by
  rw [formVal_hatCap hA ha hβ hper (by rwa [nodeOf_partner]) (sub_nonneg.2 hp), lenAt_partner,
    βa_refl hβ, F4_symm]
  exact congrArg (fun k => -(F3 (βa β (lenAt a x) p.1) • k)) (hsymm x p)

include hA ha hβ hper hsymm in
/-- **`⊕̂_a` of the form is `0`.** -/
theorem hatTotalGlue_hatCap : A.hatTotalGlue β a (A.hatCap β a JJ K) = 0 := by
  refine Prod.ext (funext fun z => ?_) (funext fun x => funext fun p => ?_)
  · by_cases hz : z ∈ A.glueCore a
    · rw [hatTotalGlue_core hz, hatCap_core K hz]; rfl
    · exact if_neg hz
  · by_cases h : a (nodeOf x) ≠ 0 ∧ p.1 ∈ Icc 0 (lenAt a x)
    · rw [hatTotalGlue_neck h.1 h.2, glueVal, formVal_hatCap hA ha hβ hper h.1 h.2.1,
        formVal_hatCap_partner hA ha hβ hper hsymm h.1 h.2.2, F3, F4]
      change _ = (0 : E)
      module
    · exact if_neg h

include hA ha hβ hper hsymm in
/-- **`⊖̂_a` of the form is `K`.** -/
theorem hatAntiGlue_hatCap {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) (p : ℝ × ℝ) :
    A.hatAntiGlue β a (A.hatCap β a JJ K) x p = K x p := by
  have hR := four_lt_lenAt ha hx
  set b := βa β (lenAt a x) p.1 with hb
  have hγ : b ^ 2 + (1 - b) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (2 * b - 1)]
  have h1 : (1 - b) • A.formVal (A.hatCap β a JJ K) x p = -(((1 - b) * F4 b) • K x p) := by
    by_cases hp : 0 ≤ p.1
    · rw [formVal_hatCap hA ha hβ hper hx hp, smul_neg, smul_smul]
    · have : b = 1 := Neck.βa_one hβ (by linarith)
      rw [this]; simp
  have h2 : b • A.formVal (A.hatCap β a JJ K) (partner x)
      (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2) = -((b * F3 b) • K x p) := by
    by_cases hp : p.1 ≤ lenAt a x
    · rw [formVal_hatCap_partner hA ha hβ hper hsymm hx hp, smul_neg, smul_smul]
    · have : b = 0 := Neck.βa_zero hβ (by linarith)
      rw [this]; simp
  rw [hatAntiGlue, antiVal, ← hb, sub_zero, sub_zero, smul_neg, h1, h2, F3, F4, neg_neg,
    sub_neg_eq_add, ← add_smul]
  have : b * (b / (b ^ 2 + (1 - b) ^ 2)) + (1 - b) * ((1 - b) / (b ^ 2 + (1 - b) ^ 2)) = 1 := by
    field_simp
  rw [this, one_smul]

end Cap

/-! ## 3. The formulas for the filled section -/

section Filled

variable {j' : AlmostComplexStructure E2 X.S} {η : Section E X}

/-- On the core `f̂` is the section over `S`. -/
lemma filledCR_core {z : X.S} (hz : z ∈ A.glueCore a) :
    A.filledCR J L β a JJ j' η z = crSection u J L j' η z := by
  rw [filledCR, Pi.add_apply, hatCap_core _ hz, add_zero, localCR, hatUnglue_core _ hz]
  exact if_pos hz

lemma filledCR_node (hA : A.DisjointNecks) (x : nodalPts X) :
    A.filledCR J L β a JJ j' η x.1 = 0 := by
  rw [filledCR, Pi.add_apply, hatCap_node hA, add_zero, localCR, hatUnglue_node hA]
  have h : crSection u J L j' η x.1 = 0 := crSection_node x.2
  simp only [gluedCR, h, ite_self]

variable (A J L β a η) in
/-- The value of `f̂` on `∂_s` on the disc at `x`:
`(β_a/γ_a) Γ⁻¹ ∂̄_J(⊕ exp_u η)(∂_s) - ((1 - β_a)/γ_a) (∂_s + J(u(x)) ∂_t) ⊖_a η`. -/
def fillVal (x : nodalPts X) (p : ℝ × ℝ) : E :=
  F3 (βa β (lenAt a x) p.1) • A.crNeck J L β a η x p -
    F4 (βa β (lenAt a x) p.1) • A.antiCR J β a η x p

lemma hatUnglueNeck_gluedCR (ha : ∀ n, ‖a n‖ < 1 / 2) (hβ : IsCutoff β) {x : nodalPts X}
    (hx : a (nodeOf x) ≠ 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    hatUnglueNeck β a (A.gluedCR J L β a j' η) x p =
      F3 (βa β (lenAt a x) p.1) • A.crNeck J L β a η x p := by
  have hR := four_lt_lenAt ha hx
  rw [hatUnglueNeck, unglueVal, smul_zero, zero_add]
  rcases le_or_gt p.1 (lenAt a x) with h | h
  · rw [stripExt_of_mem ⟨hp, h⟩]
    exact congrArg _ (if_pos ⟨hx, hp, h⟩)
  · rw [Neck.βa_zero hβ (by linarith), Neck.F3_zero, zero_smul, zero_smul]

/-- **The formula for `f̂` on the disc at a nodal point with `a ≠ 0`.** -/
theorem filledCR_of_mem (hA : A.DisjointNecks) (ha : ∀ n, ‖a n‖ < 1 / 2) (hβ : IsCutoff β)
    {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) {z : X.S} (hz : z ∈ A.openDisc x) (hzx : z ≠ x.1) :
    A.filledCR J L β a JJ j' η z = A.capForm JJ (A.fillVal J L β a η x) x z := by
  have hp := (polar_of_mem_deep (openDisc_subset x hz) hzx).2.1
  rw [filledCR, Pi.add_apply, localCR, hatUnglue_of_mem hA _ hx hz hzx, hatCap_of_mem hA _ hx hz hzx]
  ext v
  simp only [capForm, hatUnglueNeck_gluedCR ha hβ hx hp, fillVal, map_sub, map_neg, antiExt_apply,
    cmat_apply, add_apply]
  module

/-- The value of `f̂` on `∂_s` in positive polar coordinates. -/
theorem formVal_filledCR (hA : A.DisjointNecks) (ha : ∀ n, ‖a n‖ < 1 / 2) (hβ : IsCutoff β)
    {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) {p : ℝ × ℝ} (hp : 0 < p.1) :
    A.formVal (A.filledCR J L β a JJ j' η) x p = A.fillVal J L β a η x p := by
  have h : A.neck x (A.neckPt x p) = expPolar p := (A.neck x).right_inv (A.mem_neck_target hp.le)
  rw [← nval_neckPt _ x hp.le, nval_of_cap (JJ := JJ) (A.neckPt_mem hp.le) (A.neckPt_ne hp.le)
    (filledCR_of_mem hA ha hβ hx (neckPt_mem_openDisc hp) (A.neckPt_ne hp.le)), h]
  have hq : (logE (expPolar p)).1 = p.1 := (expPolar_injOn (expPolar_logE (expPolar_ne_zero p))).1
  have h1 := comp_logE_expPolar (crNeck_periodic (A := A) (J := J) (L := L) (β := β) (a := a) η x) p
  have h2 := comp_logE_expPolar (antiCR_periodic (A := A) (J := J) (β := β) (a := a) η x) p
  simp only [fillVal, hq, h1, h2]

/-- `f̂` is a `(0,1)`-form. -/
lemma isAnti_filledCR (hA : A.DisjointNecks) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {z : X.S}
    (hz : z ∉ nodalPts X) : (ComplexAlong.of J hu).IsAnti
      (A.filledCR J L β a (ComplexAlong.of J hu) j' η) z := by
  refine (isAnti_hatUnglue hA (fun y hy _ v => ?_) hz).add (isAnti_hatCap hA _ z)
  have : (A.gluedCR J L β a j' η).1 y = crSection u J L j' η y := if_pos hy
  rw [this]; exact crSection_anti j' η y v

/-- **The first equation of (4.4)**: `⊕̂_a f̂` is the Cauchy–Riemann section over `S_a`, if this is a
continuous form over `S_a`. -/
theorem hatTotalGlue_filledCR_of (hA : A.DisjointNecks) (ha : ∀ n, ‖a n‖ < 1 / 2)
    (hβ : IsCutoff β) (hu : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
    (h : A.IsGluedForm JJ a (A.gluedCR J L β a j' η)) :
    A.hatTotalGlue β a (A.filledCR J L β a JJ j' η) = A.gluedCR J L β a j' η := by
  rw [filledCR, map_add, localCR, hatTotalGlue_hatUnglue hA ha hβ h,
    hatTotalGlue_hatCap hA ha hβ (antiCR_periodic η) (antiCR_partner hβ hu η), add_zero]

lemma hatAntiGlue_add (ξ ζ : Form E X) (x : nodalPts X) (p : ℝ × ℝ) :
    A.hatAntiGlue β a (ξ + ζ) x p = A.hatAntiGlue β a ξ x p + A.hatAntiGlue β a ζ x p := by
  simp only [hatAntiGlue, antiVal, formVal_add]; module

/-- **The second equation of (4.4)**: `⊖̂_a f̂ (∂_s) = (∂_s + J(u(x)) ∂_t) ⊖_a η`. -/
theorem hatAntiGlue_filledCR_of {σ : ℝ} {T : Set X.S} (hD : A.DeepNecks σ T) (hs : SmallFor σ a)
    (hA : A.DisjointNecks) (hβ : IsCutoff β) (huc : Continuous u)
    (hu : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
    (h : A.IsGluedForm JJ a (A.gluedCR J L β a j' η)) {x : nodalPts X} (hx : a (nodeOf x) ≠ 0)
    (p : ℝ × ℝ) :
    A.hatAntiGlue β a (A.filledCR J L β a JJ j' η) x p = A.antiCR J β a η x p := by
  have ha : ∀ n, ‖a n‖ < 1 / 2 := fun n => (hs n).1
  have h1 := (projForm_eq_self_iff_antiGlue hA hβ hD hs (isForm_hatUnglue hA ha hβ h huc)).1
    (projForm_hatUnglue hA hβ h hD hs huc) x hx p
  rw [filledCR, hatAntiGlue_add, localCR, h1, zero_add,
    hatAntiGlue_hatCap hA ha hβ (antiCR_periodic η) (antiCR_partner hβ hu η) hx]

/-- **`f̂ = f` where the anti-gluing of `η` vanishes**, that is on the splicing core. -/
theorem filledCR_eq_localCR (h : ∀ x, a (nodeOf x) ≠ 0 → ∀ p, A.antiGlue β a η x p = 0) :
    A.filledCR J L β a JJ j' η = A.localCR J L β a JJ j' η := by
  have h0 : A.hatCap β a JJ (A.antiCR J β a η) = 0 := by
    funext z
    by_cases hz : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x ∧ z ≠ x.1
    · rw [hatCap, dif_pos hz]
      have h1 : A.antiGlue β a η hz.choose = fun _ => 0 := funext (h _ hz.choose_spec.1)
      ext v
      simp [antiCR, h1, capForm, antiExt_apply, cmat_apply]
    · exact dif_neg hz
  rw [filledCR, h0, add_zero]

end Filled

end HolAtlas

end GWMemoir.General
