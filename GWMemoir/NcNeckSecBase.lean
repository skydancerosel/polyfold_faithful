import GWMemoir.NcNeckLin

/-!
# A nodal map nonconstant near the node: the data and the pointwise section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.2–§4.3 ((4.2) p. 102,
(4.28) p. 124), on two spheres joined at a node, `Q = E` (identity chart, `ex = +`), with the
atlas of the constant map `0`.

## The case treated

The centre is `u = u_c + u_n`:

* `u_c` and the cut-off `χ` of the core form the data `N : NcNodeData` (`u_c = 0` wherever
  `χ ≠ 1`, `χ` supported in one disc and `0` on the polar regions of the necks);
* `u_n` is smooth, `0` at the nodal points and `0` wherever `χ ≠ 0` (`NcNeckSecData`).  It may be
  nonconstant on every neck, arbitrarily close to the node.

As in `GWMemoir.NcNodeBase` the section is read through `J^χ_y(w) = J(u(y) + χ(y)(w − u(y)))` and
the frame `Ψ(y)⁻¹ = Γ(u(y), 0)⁻¹`:

  `G(η)(y) = 𝒞(u(y), χη(y)) ∘ ½ (dw + J(u + χη) dw j)`,   `w = u + η`   (`NcNeckSecData.Gs`).

## Main results

* **`Gs_eq_secU`**: where `χ(y) = 1`, and wherever `J(w(y)) = J(u(y))` with `χ(y) = 0`,
  `G(η)(y) = Ψ(y)⁻¹ Γ(w, u)⁻¹ ∂̄_J(w)(y)`, the memoir's section at `u` read in the frame;
* `Gs_mem`: `G(η)` is anti-linear for `J₀ = J(0)`;
* **`Gs_eq`**: with `c = Γ(u_n, 0)⁻¹ − 1` (the frame coefficient of `GWMemoir.NcNeckWitness`,
  `NcNeckMat`),

    `G(η) = G_c(η) + ½ ((1 + c) d(η + u_n) + J₀ (1 + c) d(η + u_n) j) − ½ (dη + J₀ dη j)`,

  with `G_c` the section of `GWMemoir.NcNodeBase` for the data `N`: the core carries the
  nonlinear part, the necks the frame `1 + c`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

/-- **A nodal map from two spheres into `E`, nonconstant near the node**: the core data `N`
(the map `u_c`, the cut-off `χ`, the almost complex structure) and a smooth map `u_n`, `0` at the
nodal points and wherever `χ ≠ 0`.  The centre is `u = u_c + u_n`. -/
structure NcNeckSecData (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))) where
  /-- The data on the core. -/
  N : NcNodeData E A
  /-- The map near the node. -/
  un : Section E twoSpheres
  un_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ un
  un_nodal : ∀ x ∈ twoSpheres.nodalPts, un x = 0
  un_core : ∀ y, N.chi y ≠ 0 → un y = 0

namespace NcNeckSecData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (S : NcNeckSecData E A)

/-! ## 1. The centre and the frame coefficient -/

/-- The centre `u = u_c + u_n`. -/
def u : Section E twoSpheres := S.N.u + S.un

lemma u_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ S.u := S.N.u_smooth.add S.un_smooth

/-- `J₀ = J(0)`. -/
abbrev J0 : E →L[ℝ] E := S.N.D.J0

/-- The frame coefficient `c = Γ(u_n, 0)⁻¹ − 1` near the node. -/
abbrev c : twoSpheres.S → E →L[ℝ] E := ncNeckFrame S.N.D S.un

/-- The coefficient `c' = Γ(u_n, 0) − 1` of the inverse frame. -/
abbrev c' : twoSpheres.S → E →L[ℝ] E := ncNeckFrameInv S.N.D S.un

lemma c_mat : NcNeckMat S.c := ncNeckFrame_mat S.N.D S.un_smooth S.un_nodal

lemma c'_mat : NcNeckMat S.c' := ncNeckFrameInv_mat S.N.D S.un_smooth S.un_nodal

lemma isOpen_chi_ne : IsOpen {y : twoSpheres.S | S.N.chi y ≠ 0} :=
  isOpen_ne_fun S.N.chi.contMDiff.continuous continuous_const

lemma un_eventually {y : twoSpheres.S} (hy : S.N.chi y ≠ 0) : S.un =ᶠ[𝓝 y] fun _ => (0 : E) := by
  filter_upwards [S.isOpen_chi_ne.mem_nhds hy] with y' h'
  exact S.un_core y' h'

lemma dForm_un_core {y : twoSpheres.S} (hy : S.N.chi y ≠ 0) : dForm S.un y = 0 := by
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) S.un y = 0
  rw [(S.un_eventually hy).mfderiv_eq]
  exact mfderiv_const

lemma c_core {y : twoSpheres.S} (hy : S.N.chi y ≠ 0) : S.c y = 0 := by
  simp [c, ncNeckFrame, S.un_core y hy, ncNeck_C_zero]

lemma dForm_u_zero {y : twoSpheres.S} (hy : S.N.chi y = 0) : dForm S.N.u y = 0 := by
  have hev : S.N.u =ᶠ[𝓝 y] fun _ => (0 : E) := by
    have hlt : ∀ᶠ y' in 𝓝 y, S.N.chi y' < 1 :=
      S.N.chi.contMDiff.continuous.continuousAt.eventually (gt_mem_nhds (by rw [hy]; exact one_pos))
    filter_upwards [hlt] with y' h'
    exact S.N.u_zero y' h'.ne
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) S.N.u y = 0
  rw [hev.mfderiv_eq]
  exact mfderiv_const

/-! ## 2. The section -/

/-- **The memoir's section at the centre `u`** ((4.2), p. 102; (4.28), p. 124):
`Γ(w, u)⁻¹ ∂̄_J(w)`, `w = u + η`. -/
def secU (η : Section E twoSpheres) : Form E twoSpheres :=
  fun y => S.N.D.C ((η + S.u) y) (S.u y) ∘L twoSpheres.dbar S.N.D.acs (η + S.u) y

/-- The frame `Ψ(y)⁻¹ = Γ(u(y), 0)⁻¹`. -/
def psiInv (y : twoSpheres.S) : E →L[ℝ] E := S.N.D.C (S.u y) 0

/-- **The section in the frame, with the structure `J^χ`**:
`G(η)(y) = 𝒞(u, χη) ∘ ½ (dw + J(u + χη) dw j)`, `w = u + η`. -/
def Gs (η : Section E twoSpheres) : Form E twoSpheres :=
  fun y => NcNodeData.frm S.N.D (S.u y) (S.N.chiEta η y) ∘L ((1 / 2 : ℝ) •
    (dForm (η + S.u) y + (S.N.D.acs.J (S.u y + S.N.chiEta η y)).comp
      ((dForm (η + S.u) y).comp (twoSpheres.j.J y))))

/-- **`G(η)` is anti-linear for `J₀`.** -/
theorem Gs_mem (η : Section E twoSpheres) (y : twoSpheres.S) :
    S.Gs η y ∈ twoSpheres.antiLinearForms S.N.D.acs 0 y := by
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  set L := dForm (η + S.u) y
  set J' := S.N.D.acs.J (S.u y + S.N.chiEta η y)
  set F := NcNodeData.frm S.N.D (S.u y) (S.N.chiEta η y)
  have hc : ∀ x, S.N.D.acs.J 0 (F x) = F (J' x) := fun x =>
    (congrArg (fun T : E →L[ℝ] E => T x) (NcNodeData.frm_conj S.N.D (S.u y)
      (S.N.chiEta η y))).symm
  have hsq : ∀ x, J' (J' x) = -x := fun x => S.N.D.acs.J_J _ x
  have hj : twoSpheres.j.J y (twoSpheres.j.J y v) = -v := twoSpheres.j.J_J y v
  change S.N.D.acs.J 0 (F (((1 / 2 : ℝ) • (L + J'.comp (L.comp (twoSpheres.j.J y)))) v)) =
    -(F (((1 / 2 : ℝ) • (L + J'.comp (L.comp (twoSpheres.j.J y)))) (twoSpheres.j.J y v)))
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, hj, map_neg, hc, map_smul,
    map_add, hsq]
  module

lemma C_of_eq {x x' : E} (h : S.N.D.acs.J x = S.N.D.acs.J x') :
    S.N.D.C x x' = ContinuousLinearMap.id ℝ E := by
  rw [NcAnyData.C, show gammaFlat S.N.D.acs x x' = gammaFlat S.N.D.acs x' x' by
    simp only [gammaFlat, h], gammaFlat_self]
  exact Ring.inverse_one _

/-- **The section is the memoir's section read in the frame** where `χ(y) = 1` (on the core),
and where `χ(y) = 0` and `J(w(y)) = J(u(y))`: `G(η)(y) = Ψ(y)⁻¹ Γ(w, u)⁻¹ ∂̄_J(w)(y)`. -/
theorem Gs_eq_secU (η : Section E twoSpheres) (y : twoSpheres.S)
    (hy : S.N.chi y = 1 ∨ (S.N.chi y = 0 ∧ S.N.D.acs.J ((η + S.u) y) = S.N.D.acs.J (S.u y))) :
    S.Gs η y = S.psiInv y ∘L S.secU η y := by
  rcases hy with h1 | ⟨h0, hJ⟩
  · have hc := S.N.chiEta_of_one (η := η) h1
    simp only [Gs, secU, psiInv, NcNodeData.frm, hc, NodalSurface.dbar,
      ContinuousLinearMap.comp_assoc]
    rw [show S.u y + η y = (η + S.u) y by rw [add_comm]; rfl]
    rfl
  · have hc : S.N.chiEta η y = 0 := by rw [NcNodeData.chiEta, h0, zero_smul]
    simp only [Gs, secU, psiInv, NcNodeData.frm, hc, add_zero, NodalSurface.dbar, hJ,
      S.C_of_eq hJ, S.N.D.C_self, ContinuousLinearMap.comp_id]
    rfl

/-! ## 3. The decomposition -/

lemma frm_zero_right (a : E) : NcNodeData.frm S.N.D a 0 = S.N.D.C a 0 := by
  rw [NcNodeData.frm, add_zero, S.N.D.C_self, ContinuousLinearMap.comp_id]

lemma one_add_c (y : twoSpheres.S) :
    ContinuousLinearMap.id ℝ E + S.c y = S.N.D.C (S.un y) 0 := by
  simp [c, ncNeckFrame]

/-- **The decomposition**: `G(η) = G_c(η) + ½ ((1 + c) dη' + J₀ (1 + c) dη' j) − ½ (dη + J₀ dη j)`
with `η' = η + u_n`, `G_c` the section of `GWMemoir.NcNodeBase` for the core data. -/
theorem Gs_eq (η : Section E twoSpheres) :
    S.Gs η = S.N.G η + projF S.J0 (fun y => (ContinuousLinearMap.id ℝ E + S.c y).comp
      (dForm (η + S.un) y)) - projF S.J0 (dForm η) := by
  funext y
  have hun : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) S.un y :=
    (S.un_smooth y).mdifferentiableAt (by simp)
  have huc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) S.N.u y :=
    (S.N.u_smooth y).mdifferentiableAt (by simp)
  by_cases hχ : S.N.chi y = 0
  · have hu0 : S.N.u y = 0 := S.N.u_zero y (by rw [hχ]; norm_num)
    have hce : S.N.chiEta η y = 0 := by rw [NcNodeData.chiEta, hχ, zero_smul]
    have e1 : dForm (η + S.u) y = dForm (η + S.un) y := by
      rw [show η + S.u = (η + S.un) + S.N.u by rw [u]; abel]
      exact NcNodeData.ncDer_dForm_add_of huc (S.dForm_u_zero hχ)
    have e2 : dForm (η + S.N.u) y = dForm η y :=
      NcNodeData.ncDer_dForm_add_of huc (S.dForm_u_zero hχ)
    have eu : S.u y = S.un y := by simp [u, hu0]
    have hconj := NcNodeData.frm_conj S.N.D (S.un y) 0
    rw [add_zero, S.frm_zero_right] at hconj
    have hconj' : ∀ x, S.N.D.C (S.un y) 0 (S.N.D.acs.J (S.un y) x) =
        S.N.D.J0 (S.N.D.C (S.un y) 0 x) := fun x => congrArg (fun T : E →L[ℝ] E => T x) hconj
    ext v : 1
    simp only [Gs, NcNodeData.G, NcNodeData.wv, hce, add_zero, eu, e1, e2, S.frm_zero_right,
      hu0, Pi.add_apply, Pi.sub_apply, projF, twist, Pi.smul_apply,
      S.one_add_c, ContinuousLinearMap.comp_apply, smul_apply, add_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_add, map_smul, hconj', NcAnyData.J0, ncNeck_C_zero]
    abel
  · have hun0 := S.dForm_un_core hχ
    have e1 : dForm (η + S.u) y = dForm (η + S.N.u) y := by
      rw [show η + S.u = (η + S.N.u) + S.un by rw [u]; abel]
      exact NcNodeData.ncDer_dForm_add_of hun hun0
    have e2 : dForm (η + S.un) y = dForm η y := NcNodeData.ncDer_dForm_add_of hun hun0
    have eu : S.u y = S.N.u y := by simp [u, S.un_core y hχ]
    have hc0 := S.c_core hχ
    ext v : 1
    simp only [Gs, NcNodeData.G, NcNodeData.wv, eu, e1, e2, hc0, add_zero, Pi.add_apply,
      Pi.sub_apply, projF, twist, Pi.smul_apply,
      ContinuousLinearMap.id_comp, add_sub_cancel_right]

end NcNeckSecData

end GWMemoir
