import GWMemoir.NcAnyBase
import GWMemoir.LevelsNodesFredholm

/-!
# A nonconstant map from two spheres joined at a node: the data and the pointwise section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.2–§4.3 ((4.2) p. 102,
(4.4)–(4.6) pp. 103–104, (4.28) p. 124), for a stable map `u : twoSpheres → E` from two spheres
joined at a node, the target the model space `Q = E` (identity chart, local addition `ex = +`,
complex transport `Γ(w, u) = ½ (1 − J(w) J(u))`, `gammaFlat`).

## The case treated

* `J` is an arbitrary smooth almost complex structure on `E` with `Γ(w, u)` invertible for all
  `w, u` (`NcAnyData`).  For the comparison with the memoir's section on a neighbourhood of
  `u` we ask in addition that `J` be constant near `u(node) = 0` (`IsConstNear`).
* `u` is smooth and **constant near the node**: there is a smooth cut-off `χ : S → [0, 1]`,
  supported in one disc of the atlas and vanishing on the polar regions of the necks, with
  `u = 0` wherever `χ ≠ 1` (`NcNodeData`).  So `u(node) = 0`, the necks see the constant map, and
  `u` may be nonconstant on the core `{χ = 1}`.

## The section

With `w = u + η`, the memoir's section at `u` is `Γ(w, u)⁻¹ ∂̄_J(w)` (`NcNodeData.secU`), with
values anti-linear for `J(u(y))`.  Read in the frame `Ψ(y)⁻¹ = Γ(u(y), 0)⁻¹`, which is the
identity near the node, it takes values anti-linear for `J₀ = J(0)`.  We use the almost complex
structure `J^χ_y(w) = J(u(y) + χ(y) (w − u(y)))`, which depends on the point `y` of the domain
only through `χ`: it is `J` on the core and the constant `J₀` near the nodes.  Its section in the
frame is

  `G(η)(y) = 𝒞(y) ∘ ½ (dw + J(u + χη) dw j)`,   `𝒞(y) = Γ(u, 0)⁻¹ Γ(u + χη, u)⁻¹`

(`NcNodeData.G`), and `𝒞 J(u + χη) = J₀ 𝒞` (`NcNodeData.frm_conj`), so `G(η)` is anti-linear
for `J₀` (`NcNodeData.G_mem`).  With `M₁(a, b) = 𝒞(a, b) − 1`,
`M₂(a, b) = 𝒞(a, b) J(a + b) − J₀` (both vanish at `(0, 0)`):

  `G(η) = ½ (dw + J₀ dw j) + ½ (M₁(u, χη) dw + M₂(u, χη) dw j)`   (`NcNodeData.G_decomp`).

* **`NcNodeData.G_eq_secU`**: at every `y` with `χ(y) = 1`, and at every `y` with `‖η(y)‖ < r` when
  `J = J₀` on the ball of radius `r`, `G(η)(y) = Ψ(y)⁻¹ Γ(w, u)⁻¹ ∂̄_J(w)(y)`: on the sections
  with `‖η‖ < r` off the core, `G` is the memoir's section at `u`, read in the frame.
* `NcNodeData.M_zero_of`: where `χ(y) = 0`, `M₁ = M₂ = 0`; in particular on the polar regions of the
  necks the section is `½ (dw + J₀ dw j)`, linear in `η`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

/-- **A stable map from two spheres joined at a node into `E`, constant near the node**, with an
almost complex structure `J` with `Γ` invertible, relative to an atlas `A` of the constant map
`0`: the cut-off `χ` (values in `[0, 1]`) is supported in the disc `i₀` of `A` and vanishes on
the polar regions `s ≥ s₀` of the necks, and `u = 0` wherever `χ ≠ 1`. -/
structure NcNodeData (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) where
  /-- The almost complex structure, with `Γ(w, u)` invertible. -/
  D : NcAnyData E
  /-- The map. -/
  u : Section E twoSpheres
  u_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u
  /-- The cut-off of the core. -/
  chi : C^∞⟮𝓘(ℝ, E2), twoSpheres.S; 𝓘(ℝ), ℝ⟯
  chi_nonneg : ∀ y, 0 ≤ chi y
  chi_le_one : ∀ y, chi y ≤ 1
  /-- `u` is constant (`= 0`) off the core. -/
  u_zero : ∀ y, chi y ≠ 1 → u y = 0
  /-- The disc carrying the core. -/
  i0 : Fin A.nd
  chi_disc : tsupport chi ⊆ discSet (A.center i0) (A.ε i0)
  /-- The core avoids the polar regions of the necks. -/
  chi_polar : ∀ j (p : ℝ × ℝ), A.s0 j ≤ p.1 → chi (twoSpheres.polar (A.hol j) p) = 0

/-- `J` is constant, equal to `J(0)`, on the ball of radius `r`. -/
def IsConstNear {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (J : AlmostComplexStructure E E) (r : ℝ) : Prop :=
  ∀ w : E, ‖w‖ < r → J.J w = J.J 0

namespace NcNodeData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (N : NcNodeData E A)

/-! ## 1. The coefficients -/

section Coef

variable (D : NcAnyData E)

/-- The frame `𝒞(a, b) = Γ(a, 0)⁻¹ Γ(a + b, a)⁻¹`. -/
def frm (a b : E) : E →L[ℝ] E := D.C a 0 ∘L D.C (a + b) a

/-- `M₁(a, b) = 𝒞(a, b) − 1`. -/
def M1 (a b : E) : E →L[ℝ] E := frm D a b - ContinuousLinearMap.id ℝ E

/-- `M₂(a, b) = 𝒞(a, b) J(a + b) − J₀`. -/
def M2 (a b : E) : E →L[ℝ] E := frm D a b ∘L D.acs.J (a + b) - D.J0

lemma frm_zero : frm D 0 0 = ContinuousLinearMap.id ℝ E := by
  rw [frm, add_zero, D.C_self, ContinuousLinearMap.id_comp]

lemma M1_zero : M1 D 0 0 = 0 := by rw [M1, frm_zero, sub_self]

lemma M2_zero : M2 D 0 0 = 0 := by
  rw [M2, frm_zero, ContinuousLinearMap.id_comp, add_zero, NcAnyData.J0, sub_self]

lemma contDiff_frm : ContDiff ℝ ∞ (Function.uncurry (frm D)) := by
  have g1 : ContDiff ℝ ∞ fun p : E × E => (p.1, (0 : E)) := contDiff_fst.prodMk contDiff_const
  have g2 : ContDiff ℝ ∞ fun p : E × E => (p.1 + p.2, p.1) :=
    (contDiff_fst.add contDiff_snd).prodMk contDiff_fst
  have e1 : (fun p : E × E => D.C p.1 0) = Function.uncurry D.C ∘ fun p : E × E => (p.1, 0) := rfl
  have e2 : (fun p : E × E => D.C (p.1 + p.2) p.1) =
      Function.uncurry D.C ∘ fun p : E × E => (p.1 + p.2, p.1) := rfl
  have h1 : ContDiff ℝ ∞ fun p : E × E => D.C p.1 0 := by rw [e1]; exact D.contDiff_C.comp g1
  have h2 : ContDiff ℝ ∞ fun p : E × E => D.C (p.1 + p.2) p.1 := by
    rw [e2]; exact D.contDiff_C.comp g2
  have e : Function.uncurry (frm D) = fun p : E × E => (D.C p.1 0).comp (D.C (p.1 + p.2) p.1) :=
    rfl
  rw [e]
  exact h1.clm_comp h2

lemma contDiff_M1 : ContDiff ℝ ∞ (Function.uncurry (M1 D)) := by
  have e : Function.uncurry (M1 D) = fun p : E × E =>
      Function.uncurry (frm D) p - ContinuousLinearMap.id ℝ E := rfl
  rw [e]
  exact (contDiff_frm D).sub contDiff_const

lemma contDiff_M2 : ContDiff ℝ ∞ (Function.uncurry (M2 D)) := by
  have g : ContDiff ℝ ∞ fun p : E × E => p.1 + p.2 := contDiff_fst.add contDiff_snd
  have hJ : ContDiff ℝ ∞ fun p : E × E => D.acs.J (p.1 + p.2) := by
    have e : (fun p : E × E => D.acs.J (p.1 + p.2)) = D.acs.J ∘ fun p : E × E => p.1 + p.2 := rfl
    rw [e]; exact D.contDiff_J.comp g
  have e : Function.uncurry (M2 D) = fun p : E × E =>
      (Function.uncurry (frm D) p).comp (D.acs.J (p.1 + p.2)) - D.J0 := rfl
  rw [e]
  exact ((contDiff_frm D).clm_comp hJ).sub contDiff_const

/-- **`𝒞(a, b) J(a + b) = J₀ 𝒞(a, b)`**: the frame carries `J(a + b)` to `J₀`. -/
theorem frm_conj (a b : E) : frm D a b ∘L D.acs.J (a + b) = D.J0 ∘L frm D a b := by
  rw [frm, ContinuousLinearMap.comp_assoc, D.C_conj, ← ContinuousLinearMap.comp_assoc,
    D.C_conj, NcAnyData.J0, ContinuousLinearMap.comp_assoc]

/-- The frame is invertible, with inverse `Γ(a + b, a) Γ(a, 0)`. -/
def frmInv (a b : E) : E →L[ℝ] E := gammaFlat D.acs (a + b) a ∘L gammaFlat D.acs a 0

lemma frmInv_frm (a b : E) : frmInv D a b ∘L frm D a b = ContinuousLinearMap.id ℝ E := by
  rw [frmInv, frm, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc
    (gammaFlat D.acs a 0), D.gam_C, ContinuousLinearMap.id_comp, D.gam_C]

lemma frm_frmInv (a b : E) : frm D a b ∘L frmInv D a b = ContinuousLinearMap.id ℝ E := by
  rw [frmInv, frm, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc
    (D.C (a + b) a), D.C_gam, ContinuousLinearMap.id_comp, D.C_gam]

/-- `M₁(0, 0) = M₂(0, 0) = 0`, and more: with `a = 0`, `b = 0` the frame is the identity. -/
lemma M_zero_zero : M1 D 0 0 = 0 ∧ M2 D 0 0 = 0 := ⟨M1_zero D, M2_zero D⟩

end Coef

/-! ## 2. The section at `u` -/

section Sec

/-- `J₀ = J(0)`. -/
abbrev J0 : E →L[ℝ] E := N.D.J0

/-- `w = u + η`, written `η + u` as in `GWMemoir.NcAnyBase`. -/
abbrev wv (η : Section E twoSpheres) : Section E twoSpheres := η + N.u

/-- The second argument `χ η` of the coefficients. -/
def chiEta (η : Section E twoSpheres) : Section E twoSpheres := fun y => N.chi y • η y

/-- **The memoir's section at the centre `u`** ((4.2), p. 102; (4.28), p. 124):
`Γ(w, u)⁻¹ ∂̄_J(w)`, `w = u + η`. -/
def secU (η : Section E twoSpheres) : Form E twoSpheres :=
  fun y => N.D.C (N.wv η y) (N.u y) ∘L twoSpheres.dbar N.D.acs (N.wv η) y

/-- `Γ(w, u)⁻¹ ∂̄_J(w)` takes values anti-linear for `J(u(y))`. -/
theorem secU_mem (η : Section E twoSpheres) (y : twoSpheres.S) :
    N.secU η y ∈ twoSpheres.antiLinearForms N.D.acs (N.u y) y := by
  have h := (NodalSurface.mem_antiLinearForms N.D.acs twoSpheres).1
    (NodalSurface.dbar_mem_antiLinearForms N.D.acs twoSpheres (N.wv η) y)
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  simp only [secU, ContinuousLinearMap.comp_apply]
  rw [← N.D.C_conj_apply, h v, map_neg]

/-- **The section in the frame, with the structure `J^χ`**:
`G(η)(y) = 𝒞(u, χη) ∘ ½ (dw + J(u + χη) dw j)`. -/
def G (η : Section E twoSpheres) : Form E twoSpheres :=
  fun y => frm N.D (N.u y) (N.chiEta η y) ∘L ((1 / 2 : ℝ) • (dForm (N.wv η) y +
    (N.D.acs.J (N.u y + N.chiEta η y)).comp ((dForm (N.wv η) y).comp (twoSpheres.j.J y))))

/-- **`G(η)` is anti-linear for `J₀`.** -/
theorem G_mem (η : Section E twoSpheres) (y : twoSpheres.S) :
    N.G η y ∈ twoSpheres.antiLinearForms N.D.acs 0 y := by
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  set L := dForm (N.wv η) y
  set J' := N.D.acs.J (N.u y + N.chiEta η y)
  set F := frm N.D (N.u y) (N.chiEta η y)
  have hc : ∀ x, N.D.acs.J 0 (F x) = F (J' x) := fun x =>
    (congrArg (fun T : E →L[ℝ] E => T x) (frm_conj N.D (N.u y) (N.chiEta η y))).symm
  have hsq : ∀ x, J' (J' x) = -x := fun x => N.D.acs.J_J _ x
  have hj : twoSpheres.j.J y (twoSpheres.j.J y v) = -v := twoSpheres.j.J_J y v
  change N.D.acs.J 0 (F (((1 / 2 : ℝ) • (L + J'.comp (L.comp (twoSpheres.j.J y)))) v)) =
    -(F (((1 / 2 : ℝ) • (L + J'.comp (L.comp (twoSpheres.j.J y)))) (twoSpheres.j.J y v)))
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, hj, map_neg, hc, map_smul,
    map_add, hsq]
  module

/-- **The decomposition**: `G(η) = ½ (dw + J₀ dw j) + ½ (M₁(u, χη) dw + M₂(u, χη) dw j)`. -/
theorem G_decomp (η : Section E twoSpheres) :
    N.G η = projF N.J0 (dForm (N.wv η)) + (1 / 2 : ℝ) •
      ((fun y => (M1 N.D (N.u y) (N.chiEta η y)).comp (dForm (N.wv η) y)) +
        fun y => (M2 N.D (N.u y) (N.chiEta η y)).comp
          (twist (ContinuousLinearMap.id ℝ E) (dForm (N.wv η)) y)) := by
  funext y
  ext v : 1
  simp only [G, projF, twist, M1, M2, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
    ContinuousLinearMap.id_comp]
  module

/-- The frame `Ψ(y)⁻¹ = Γ(u(y), 0)⁻¹`. -/
def psiInv (y : twoSpheres.S) : E →L[ℝ] E := N.D.C (N.u y) 0

lemma chiEta_of_one {η : Section E twoSpheres} {y : twoSpheres.S} (h : N.chi y = 1) :
    N.chiEta η y = η y := by rw [chiEta, h, one_smul]

lemma norm_chiEta_le (η : Section E twoSpheres) (y : twoSpheres.S) :
    ‖N.chiEta η y‖ ≤ ‖η y‖ := by
  rw [chiEta, norm_smul, Real.norm_of_nonneg (N.chi_nonneg y)]
  exact mul_le_of_le_one_left (norm_nonneg _) (N.chi_le_one y)

/-- **On the core, and near the nodes for small `η` when `J` is constant near `0`, the section in
the frame is the memoir's section read in the frame `Ψ⁻¹`**:
`G(η)(y) = Ψ(y)⁻¹ Γ(w, u)⁻¹ ∂̄_J(w)(y)`. -/
theorem G_eq_secU {r : ℝ} (hJ : IsConstNear N.D.acs r) (η : Section E twoSpheres)
    (y : twoSpheres.S) (hy : N.chi y = 1 ∨ ‖η y‖ < r) :
    N.G η y = N.psiInv y ∘L N.secU η y := by
  by_cases h1 : N.chi y = 1
  · have hc := N.chiEta_of_one (η := η) h1
    simp only [G, secU, psiInv, frm, hc, NodalSurface.dbar, ContinuousLinearMap.comp_assoc]
    rw [show N.u y + η y = N.wv η y by rw [add_comm]; rfl]
    rfl
  · have hr : ‖η y‖ < r := hy.resolve_left h1
    have hu : N.u y = 0 := N.u_zero y h1
    have hr' : ‖N.chiEta η y‖ < r := lt_of_le_of_lt (N.norm_chiEta_le η y) hr
    have hJ1 : N.D.acs.J (N.chiEta η y) = N.D.acs.J 0 := hJ _ hr'
    have hJ2 : N.D.acs.J (η y) = N.D.acs.J 0 := hJ _ hr
    have hw : N.wv η y = η y := by simp [wv, hu]
    have hg : ∀ x : E, N.D.acs.J x = N.D.acs.J 0 → N.D.C x 0 = ContinuousLinearMap.id ℝ E := by
      intro x hx
      rw [NcAnyData.C, show gammaFlat N.D.acs x 0 = gammaFlat N.D.acs 0 0 by
        simp only [gammaFlat, hx], gammaFlat_self]
      exact Ring.inverse_one _
    simp only [G, secU, psiInv, frm, hu, zero_add, NodalSurface.dbar, hw, hJ1, hJ2,
      hg _ hJ1, hg _ hJ2, N.D.C_self, ContinuousLinearMap.id_comp]
    rfl

/-- **Where `χ(y) = 0`, the coefficients vanish**: `M₁ = M₂ = 0`, so
`G(η)(y) = ½ (dw + J₀ dw j)`. -/
theorem M_zero_of {η : Section E twoSpheres} {y : twoSpheres.S} (h : N.chi y = 0) :
    M1 N.D (N.u y) (N.chiEta η y) = 0 ∧ M2 N.D (N.u y) (N.chiEta η y) = 0 := by
  have hu : N.u y = 0 := N.u_zero y (by rw [h]; norm_num)
  have hc : N.chiEta η y = 0 := by rw [chiEta, h, zero_smul]
  rw [hu, hc]
  exact M_zero_zero N.D

/-- `u = χ u`. -/
lemma chi_smul_u (y : twoSpheres.S) : N.chi y • N.u y = N.u y := by
  by_cases h : N.chi y = 1
  · rw [h, one_smul]
  · rw [N.u_zero y h, smul_zero]

end Sec

end NcNodeData

end GWMemoir
