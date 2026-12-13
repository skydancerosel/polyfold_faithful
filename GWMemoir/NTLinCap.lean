import GWMemoir.NTFormDef
import GWMemoir.P1NCSPt

/-!
# The section of a nodal chart on a tree on the caps at the nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.23 (p. 118), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`, at a normalized centre
`c : NTCentre T` on a tree of round spheres; the generalization of `GWMemoir.P1NCRNeck` §§2–4
and `GWMemoir.P1NCSPt` §§2–3 from `twoSpheres` and `p1NLoc` to trees and to a local addition
`L` of `S²`.

Let `φ` be the chart of `S²` at `e₂` and `J₀ = p1ncJ0` the (constant) reading of `jStd` in `φ`.

* `ntExp c L η = exp_{c.fold}(η)`, `y ↦ L.ex(c(y), η(y))`;
* **`ntSecF c L η`**, the section of the chart (Memoir (4.2)):
  `f_c(η)(y) = Γ(ex(c(y), η(y)), c(y))⁻¹ ∂̄(exp_{c.fold}(η))(y)`;
* `NTChartAdd L x v`: `x` lies in the source of `φ` and `L.ex(x, v) = φ⁻¹(φ x + Γ_{x → e₂} v)`;
  `NTCapAt c L η y`: this holds at `(c(y'), η(y'))` for `y'` near `y`, and at `(c(y), v)` for `v`
  near `η(y)`.  It holds where `L` is affine (`P1NAffine L ρ`) and `|φ ∘ c|`, `|Γ⁻¹ η|` are
  `< ρ` (`ntCapAt_of_affine`), and for `L = p1NLoc` wherever `|φ ∘ c| < 1`
  (`ntCapAt_p1NLoc`).

Where `NTCapAt c L η y` holds, `exp_{c.fold}(η) = φ⁻¹(φ ∘ c + ζ)` near `y` with `ζ = Γ⁻¹ η` the
transferred section (`ntDown c 1 η`), and `φ ∘ c` is holomorphic, so:

* **`nt_dbar_cap`**: `Γ_{w → e₂} ∂̄ w (y) = ½ (dζ + J₀ dζ j)(y)`, `w = exp_{c.fold}(η)`, at a
  point where `ζ` is differentiable (generalizing `p1nc_dbar_main` and `p1nc_dbar_ghost`);
* **`nt_secF_cap`**: `f_c(η)(y) = Γ(y) ∘ ½ (dζ + J₀ dζ j)(y)` at every such point, the linear
  Cauchy–Riemann operator of the constant map `e₂` applied to `ζ` and moved back by `Γ`
  (generalizing `p1ncs_fu_main` and `p1ncs_fu_ghost`);
* **`nt_secF_eq_form`**: there `f_c(η)(y) = ntForm c η (y)` (generalizing `p1ncy_fu_form`);
* **`nt_secF_add`**, **`nt_hasDerivAt_secF`**: on the caps the section is additive, and the
  derivative of `t ↦ f_c(η + t ξ)(y)` at `t = 0` is `ntForm c ξ (y)`: the linearization of the
  section at `η` is the form `ntForm` there.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The chart computation on a nodal surface -/

section Chart

variable {m : ℕ} {X : NodalSurface m}

/-- **`∂̄` of a map which reads `F` in the chart at `e₂`**, on a nodal surface: if `h = φ⁻¹ ∘ F`
near `x` and `F` is differentiable at `x`, then `Γ_{h(x) → e₂} ∂̄h(x) = ½ (dF + J₀ dF j)(x)`. -/
theorem nt_dbar_chart {h : X.S → S2} {F : X.S → E2} {x : X.S}
    (hev : h =ᶠ[𝓝 x] (φp).symm ∘ F) (hF : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x) (v : E2) :
    tangentCoordChange 𝓘(ℝ, E2) (h x) (pt 2 : S2) (h x) (X.dbar jStd h x v) =
      (1 / 2 : ℝ) • (dForm F x v + p1ncJ0 (dForm F x (X.j.J x v))) := by
  have hhx : h x = (φp).symm (F x) := hev.self_of_nhds
  have hsrc : h x ∈ (φp).source := by rw [hhx]; exact s2_symm_mem_source _ _
  have hsymm : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φp).symm (F x) :=
    s2_mdifferentiableAt_symm _ _
  have hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h x :=
    (hsymm.comp x hF).congr_of_eventuallyEq hev
  have hev2 : (φp : S2 → E2) ∘ h =ᶠ[𝓝 x] F := by
    filter_upwards [hev] with y hy
    change φp (h y) = F y
    rw [hy]
    exact (φp).right_inv (s2_mem_target _ _)
  have hφd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φp) (h x) :=
    s2_mdifferentiableAt_chart _ _ hsrc
  set Tm : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) h x with hT
  set Cm : E2 →L[ℝ] E2 := tangentCoordChange 𝓘(ℝ, E2) (h x) (pt 2 : S2) (h x) with hC
  have hchain : dForm F x = Cm.comp Tm := by
    have e1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ((φp : S2 → E2) ∘ h) x =
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x := hev2.mfderiv_eq
    have e2 := mfderiv_comp x hφd hh
    rw [mfderiv_extChartAt_eq_tcc (pt 2 : S2) hsrc] at e2
    exact e1.symm.trans e2
  have hF1 : ∀ u : E2, dForm F x u = Cm (Tm u) := fun u => by
    rw [hchain]; rfl
  change Cm ((1 / 2 : ℝ) • (Tm v + jStdMap (h x) (Tm (X.j.J x v)))) = _
  rw [map_smul, map_add, hF1, hF1]
  congr 2
  exact p1nc_tcc_j hsrc _

/-- `∂̄` vanishes at a point where the map is not differentiable. -/
lemma nt_dbar_of_not {u : X.S → S2} {x : X.S}
    (h : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u x) : X.dbar jStd u x = 0 := by
  have hTu : X.Tu u x = 0 := mfderiv_zero_of_not_mdifferentiableAt h
  unfold NodalSurface.dbar
  rw [hTu]
  simp

end Chart

/-! ## 2. The section of the chart and the affine region of the local addition -/

section Defs

variable {m : ℕ} {T : SphTree m} (c : NTCentre T) (L : LocalAddition E2 S2)

/-- **`exp_{c.fold}(η)`**: `y ↦ ex(c(y), η(y))`. -/
def ntExp (η : Section E2 T.X) : T.X.S → S2 := fun y => L.ex ⟨c.fold y, η y⟩

/-- **The section of the chart at `c.fold`** (Memoir (4.2), p. 102) for the local addition `L`:
`f_c(η)(y) = Γ(ex(c(y), η(y)), c(y))⁻¹ ∂̄(exp_{c.fold}(η))(y)`. -/
def ntSecF (η : Section E2 T.X) : Form E2 T.X := fun y =>
  Ring.inverse (L.transport jStd (c.fold y) (η y)) ∘L T.X.dbar jStd (ntExp c L η) y

/-- **`L` is the addition of the chart `φ` at `e₂` at `(x, v)`**:
`L.ex(x, v) = φ⁻¹(φ x + Γ_{x → e₂} v)`. -/
def NTChartAdd (x : S2) (v : E2) : Prop :=
  x ∈ (φp).source ∧
    L.ex ⟨x, v⟩ = (φp).symm (φp x + tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x v)

/-- **The point `y` lies in the affine region of the chart for `η`**: `NTChartAdd` holds at
`(c(y'), η(y'))` for `y'` near `y` and at `(c(y), v)` for `v` near `η(y)`. -/
def NTCapAt (η : Section E2 T.X) (y : T.X.S) : Prop :=
  (∀ᶠ y' in 𝓝 y, NTChartAdd L (c.fold y') (η y')) ∧
    ∀ᶠ v in 𝓝 (η y), NTChartAdd L (c.fold y) v

variable {c}

/-- `ntDown c 1 η = Γ⁻¹ η`. -/
lemma ntDown_one_apply (η : Section E2 T.X) (y : T.X.S) :
    ntDown c 1 η y = tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (pt 2 : S2) (c.fold y) (η y) := by
  change (1 : ℝ) • _ = _
  rw [one_smul]

/-- `ntDown c 1` is additive and homogeneous. -/
lemma ntDown_one_add_smul (η ξ : Section E2 T.X) (t : ℝ) :
    ntDown c 1 (η + t • ξ) = ntDown c 1 η + t • ntDown c 1 ξ := by
  funext y
  simp only [Pi.add_apply, Pi.smul_apply, ntDown_one_apply, map_add, map_smul]

/-- Where `NTChartAdd` holds, `exp_{c.fold}(η) = φ⁻¹(φ ∘ c + Γ⁻¹ η)`. -/
lemma nt_exp_eq {η : Section E2 T.X} {y : T.X.S} (h : NTChartAdd L (c.fold y) (η y)) :
    ntExp c L η y = (φp).symm (φp (c.fold y) + ntDown c 1 η y) := by
  rw [ntDown_one_apply]
  exact h.2

/-- **`P1NAffine L ρ` gives `NTChartAdd`** where `|φ x| < ρ` and `|Γ_{x → e₂} v| < ρ`. -/
lemma ntChartAdd_of_affine {ρ : ℝ} (hL : P1NAffine L ρ) {x : S2} {v : E2}
    (hx : x ∈ (φp).source) (h1 : ‖φp x‖ < ρ)
    (h2 : ‖tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x v‖ < ρ) : NTChartAdd L x v := by
  obtain ⟨-, hs, he⟩ := hL.2 x v hx h1 h2
  refine ⟨hx, ?_⟩
  rw [← he]
  exact ((φp).left_inv hs).symm

/-- **`p1NLoc` is the addition of the chart** at every `(x, v)` with `|φ x| < 1`. -/
lemma ntChartAdd_p1NLoc {x : S2} (hx : x ∈ (φp).source) (h1 : ‖φp x‖ < 1) (v : E2) :
    NTChartAdd p1NLoc x v :=
  ⟨hx, p1NLoc_chart hx (p1lCen_of_chart_lt hx h1) v⟩

/-- **The affine region for `P1NAffine L ρ`**: on an open set `U ∋ y` where `c` maps into the
chart at `e₂` with `|φ ∘ c| < ρ` and `|Γ⁻¹ η| < ρ`, `NTCapAt c L η y` holds. -/
theorem ntCapAt_of_affine {ρ : ℝ} (hL : P1NAffine L ρ) {η : Section E2 T.X} {U : Set T.X.S}
    (hU : IsOpen U) {y : T.X.S} (hy : y ∈ U)
    (h : ∀ y' ∈ U, c.fold y' ∈ (φp).source ∧ ‖φp (c.fold y')‖ < ρ ∧ ‖ntDown c 1 η y'‖ < ρ) :
    NTCapAt c L η y := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hU.mem_nhds hy] with y' hy'
    obtain ⟨h1, h2, h3⟩ := h y' hy'
    rw [ntDown_one_apply] at h3
    exact ntChartAdd_of_affine L hL h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := h y hy
    rw [ntDown_one_apply] at h3
    set Cy : E2 →L[ℝ] E2 := tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (pt 2 : S2) (c.fold y)
    have ho : IsOpen {v : E2 | ‖Cy v‖ < ρ} :=
      isOpen_lt (continuous_norm.comp Cy.continuous) continuous_const
    filter_upwards [ho.mem_nhds h3] with v hv
    exact ntChartAdd_of_affine L hL h1 h2 hv

/-- **The affine region for `p1NLoc`**: where `|φ ∘ c| < 1` near `y`, `NTCapAt c p1NLoc η y`
holds for every `η`. -/
theorem ntCapAt_p1NLoc (η : Section E2 T.X) {y : T.X.S}
    (h : ∀ᶠ y' in 𝓝 y, c.fold y' ∈ (φp).source ∧ ‖φp (c.fold y')‖ < 1) :
    NTCapAt c p1NLoc η y :=
  ⟨h.mono fun _ hy' => ntChartAdd_p1NLoc hy'.1 hy'.2 _,
    Eventually.of_forall fun _ => ntChartAdd_p1NLoc h.self_of_nhds.1 h.self_of_nhds.2 _⟩

end Defs

/-! ## 3. The transport in the chart at `e₂` -/

section Transport

variable {L : LocalAddition E2 S2}

/-- **The transport where `L` is the addition of the chart at `e₂`**:
`Γ(ex(x, v), x) = Γ_{e₂ → ex(x, v)} ∘ Γ_{x → e₂}` (generalizing `p1ncs_transport`). -/
theorem nt_transport_chart {x : S2} {v : E2} (hv : ∀ᶠ v' in 𝓝 v, NTChartAdd L x v') :
    L.transport jStd x v =
      (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (L.ex ⟨x, v⟩) (L.ex ⟨x, v⟩)).comp
        (tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x) := by
  have hx : x ∈ (φp).source := hv.self_of_nhds.1
  set Cx : E2 →L[ℝ] E2 := tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x with hCx
  have hw : L.ex ⟨x, v⟩ = (φp).symm (φp x + Cx v) := hv.self_of_nhds.2
  have hws : L.ex ⟨x, v⟩ ∈ (φp).source := by rw [hw]; exact s2_symm_mem_source _ _
  set w := L.ex ⟨x, v⟩ with hwdef
  have hdex : L.dex x v = (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) w w).comp Cx := by
    have e : (fun v' : E2 => L.ex ⟨x, v'⟩) =ᶠ[𝓝 v]
        (φp).symm ∘ fun v' : E2 => φp x + Cx v' := hv.mono fun v' h => h.2
    have h1 : HasFDerivAt (fun v' : E2 => φp x + Cx v') Cx v := Cx.hasFDerivAt.const_add _
    have h2 := mfderiv_comp (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (I'' := 𝓘(ℝ, E2)) v
      (s2_mdifferentiableAt_symm (pt 2 : S2) (φp x + Cx v))
      h1.differentiableAt.mdifferentiableAt
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun v' : E2 => L.ex ⟨x, v'⟩) v = _
    rw [e.mfderiv_eq, h2, s2_mfderiv_symm, mfderiv_eq_fderiv, h1.fderiv, ← hw]
    rfl
  have hJx : ∀ u : E2, Cx (jStd.J x u) = p1ncJ0 (Cx u) := fun u => p1nc_tcc_j hx u
  have hJw : ∀ a : E2, jStd.J w (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) w w a) =
      tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) w w (p1ncJ0 a) := fun a => by
    have h := p1nc_tcc_j hws (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) w w a)
    rw [s2_tcc_inv' (pt 2 : S2) w hws] at h
    have h' := congrArg (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) w w) h
    rw [s2_tcc_inv (pt 2 : S2) w hws] at h'
    exact h'
  change complexPart (jStd.J x) (jStd.J w) (L.dex x v) = _
  rw [hdex]
  refine ContinuousLinearMap.ext fun u => ?_
  simp only [complexPart, ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.sub_apply]
  rw [hJx, hJw, p1ncJ0_sq, map_neg, sub_neg_eq_add]
  module

/-- The inverse of the transport there: `Γ_{e₂ → x} ∘ Γ_{ex(x, v) → e₂}`. -/
theorem nt_transport_inv {x : S2} {v : E2} (hv : ∀ᶠ v' in 𝓝 v, NTChartAdd L x v') :
    Ring.inverse (L.transport jStd x v) =
      (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) x x).comp
        (tangentCoordChange 𝓘(ℝ, E2) (L.ex ⟨x, v⟩) (pt 2 : S2) (L.ex ⟨x, v⟩)) := by
  have hx : x ∈ (φp).source := hv.self_of_nhds.1
  have hws : L.ex ⟨x, v⟩ ∈ (φp).source := by
    rw [hv.self_of_nhds.2]; exact s2_symm_mem_source _ _
  have e : L.transport jStd x v =
      (((s2TccUnit (pt 2) _ hws)⁻¹ * s2TccUnit (pt 2) x hx : (E2 →L[ℝ] E2)ˣ) :
        E2 →L[ℝ] E2) := by
    rw [nt_transport_chart hv]; rfl
  rw [e, Ring.inverse_unit, mul_inv_rev, inv_inv]
  rfl

end Transport

/-! ## 4. The section on the caps -/

section Cap

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} {L : LocalAddition E2 S2}

/-- `d(φ ∘ c)` intertwines `j` and `J₀`: `φ ∘ c.fold` is holomorphic where `c` maps into the
chart at `e₂`. -/
lemma nt_phi_fold_holo {y : T.X.S} (h2 : c.fold y ∈ (φp).source) (v : E2) :
    dForm ((φp : S2 → E2) ∘ c.fold) y (T.X.j.J y v) =
      p1ncJ0 (dForm ((φp : S2 → E2) ∘ c.fold) y v) := by
  have hφd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φp) (c.fold y) :=
    s2_mdifferentiableAt_chart _ _ h2
  have hc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) c.fold y :=
    (c.contMDiff_fold y).mdifferentiableAt (by simp)
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ((φp : S2 → E2) ∘ c.fold) y (T.X.j.J y v) =
    p1ncJ0 (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ((φp : S2 → E2) ∘ c.fold) y v)
  rw [mfderiv_comp y hφd hc, mfderiv_extChartAt_eq_tcc (pt 2 : S2) h2]
  change tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (pt 2 : S2) (c.fold y)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) c.fold y (T.X.j.J y v)) = p1ncJ0
      (tangentCoordChange 𝓘(ℝ, E2) (c.fold y) (pt 2 : S2) (c.fold y)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) c.fold y v))
  rw [c.fold_holo]
  exact p1nc_tcc_j h2 _

/-- **`∂̄` of `exp_{c.fold}(η)` on a cap** (generalizing `p1nc_dbar_main` and
`p1nc_dbar_ghost`): where `NTChartAdd` holds near `y` and `ζ = Γ⁻¹ η` is differentiable at `y`,
`Γ_{w → e₂} ∂̄w(y) = ½ (dζ + J₀ dζ j)(y)`, `w = exp_{c.fold}(η)`. -/
theorem nt_dbar_cap {η : Section E2 T.X} {y : T.X.S}
    (h : ∀ᶠ y' in 𝓝 y, NTChartAdd L (c.fold y') (η y'))
    (hζ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ntDown c 1 η) y) (v : E2) :
    tangentCoordChange 𝓘(ℝ, E2) (ntExp c L η y) (pt 2 : S2) (ntExp c L η y)
        (T.X.dbar jStd (ntExp c L η) y v) =
      (1 / 2 : ℝ) • (dForm (ntDown c 1 η) y v + p1ncJ0 (dForm (ntDown c 1 η) y (T.X.j.J y v))) := by
  set ζ := ntDown c 1 η with hζdef
  set F : T.X.S → E2 := (φp : S2 → E2) ∘ c.fold + ζ with hFdef
  have h2 : c.fold y ∈ (φp).source := h.self_of_nhds.1
  have hev : ntExp c L η =ᶠ[𝓝 y] (φp).symm ∘ F := h.mono fun y' hy' => nt_exp_eq L hy'
  have hφc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ((φp : S2 → E2) ∘ c.fold) y :=
    (s2_mdifferentiableAt_chart _ _ h2).comp y ((c.contMDiff_fold y).mdifferentiableAt (by simp))
  have hF : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) F y := hφc.add hζ
  have hdF : ∀ u : E2, dForm F y u =
      dForm ((φp : S2 → E2) ∘ c.fold) y u + dForm ζ y u := fun u => by
    have e : dForm F y = dForm ((φp : S2 → E2) ∘ c.fold) y + dForm ζ y := mfderiv_add hφc hζ
    rw [e]; rfl
  refine (nt_dbar_chart hev hF v).trans ?_
  rw [hdF, hdF, nt_phi_fold_holo h2, map_add, p1ncJ0_sq]
  congr 1
  abel

/-- **The section on a cap is the linear operator of the constant map `e₂`** (generalizing
`p1ncs_fu_main` and `p1ncs_fu_ghost`): where `NTCapAt c L η y` holds,
`f_c(η)(y) = Γ(y) ∘ ½ (dζ + J₀ dζ j)(y)`, `ζ = Γ⁻¹ η`, at every point. -/
theorem nt_secF_cap {η : Section E2 T.X} {y : T.X.S} (h : NTCapAt c L η y) :
    ntSecF c L η y = (ntGam c y).comp (projF p1ncJ0 (dForm (ntDown c 1 η)) y) := by
  have h2 : c.fold y ∈ (φp).source := h.1.self_of_nhds.1
  have hws : ntExp c L η y ∈ (φp).source := by
    rw [nt_exp_eq L h.1.self_of_nhds]; exact s2_symm_mem_source _ _
  change Ring.inverse (L.transport jStd (c.fold y) (η y)) ∘L
    T.X.dbar jStd (ntExp c L η) y = _
  rw [nt_transport_inv h.2]
  by_cases hζ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ntDown c 1 η) y
  · refine ContinuousLinearMap.ext fun v => ?_
    have key := nt_dbar_cap h.1 hζ v
    simp only [ContinuousLinearMap.comp_apply]
    change tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (c.fold y) (c.fold y)
      (tangentCoordChange 𝓘(ℝ, E2) (ntExp c L η y) (pt 2 : S2) (ntExp c L η y)
        (T.X.dbar jStd (ntExp c L η) y v)) = _
    rw [key]
    rfl
  · have hD : dForm (ntDown c 1 η) y = 0 := mfderiv_zero_of_not_mdifferentiableAt hζ
    have hdb : T.X.dbar jStd (ntExp c L η) y = 0 := by
      refine nt_dbar_of_not fun hd => hζ ?_
      have hφd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φp) (ntExp c L η y) :=
        s2_mdifferentiableAt_chart _ _ hws
      have hφc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ((φp : S2 → E2) ∘ c.fold) y :=
        (s2_mdifferentiableAt_chart _ _ h2).comp y
          ((c.contMDiff_fold y).mdifferentiableAt (by simp))
      refine ((hφd.comp y hd).sub hφc).congr_of_eventuallyEq ?_
      filter_upwards [h.1] with y' hy'
      change ntDown c 1 η y' = φp (ntExp c L η y') - φp (c.fold y')
      rw [nt_exp_eq L hy', (φp).right_inv (s2_mem_target _ _)]
      exact (add_sub_cancel_left _ _).symm
    rw [hdb]
    ext1 v
    change _ = ntGam c y ((1 / 2 : ℝ) • (dForm (ntDown c 1 η) y v +
      p1ncJ0 (dForm (ntDown c 1 η) y (T.X.j.J y v))))
    rw [hD]
    simp

/-- **The form `ntForm` read at `e₂`** where `c(y)` lies in the chart at `e₂`. -/
lemma ntForm_eq_gam {η : Section E2 T.X} {y : T.X.S} (h2 : c.fold y ∈ (φp).source) :
    ntForm c η y = (ntGam c y).comp (projF p1ncJ0 (dForm (ntDown c 1 η)) y) := by
  rw [ntForm_up c η (χ := 1) (Eventually.of_forall fun _ => rfl) h2]
  ext1 v
  simp [ntUpF]

/-- **On a cap the section is the form `ntForm`** of the linearized operator (generalizing
`p1ncy_fu_form`): `f_c(η)(y) = ntForm c η (y)` where `NTCapAt c L η y` holds. -/
theorem nt_secF_eq_form {η : Section E2 T.X} {y : T.X.S} (h : NTCapAt c L η y) :
    ntSecF c L η y = ntForm c η y := by
  rw [nt_secF_cap h, ntForm_eq_gam h.1.self_of_nhds.1]

/-- **On a cap the section is additive and homogeneous**: where `NTCapAt` holds for `η + t ξ`
and `Γ⁻¹ η`, `Γ⁻¹ ξ` are differentiable at `y`,
`f_c(η + t ξ)(y) = f_c(η)(y) + t · ntForm c ξ (y)` (with `NTCapAt c L η y`). -/
theorem nt_secF_add {η ξ : Section E2 T.X} {y : T.X.S} {t : ℝ}
    (hη : NTCapAt c L η y) (ht : NTCapAt c L (η + t • ξ) y)
    (dη : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ntDown c 1 η) y)
    (dξ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ntDown c 1 ξ) y) :
    ntSecF c L (η + t • ξ) y = ntSecF c L η y + t • ntForm c ξ y := by
  have h2 : c.fold y ∈ (φp).source := hη.1.self_of_nhds.1
  rw [nt_secF_cap ht, nt_secF_cap hη, ntForm_eq_gam h2, ntDown_one_add_smul]
  have hd : dForm (ntDown c 1 η + t • ntDown c 1 ξ) y =
      dForm (ntDown c 1 η) y + t • dForm (ntDown c 1 ξ) y := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ntDown c 1 η + t • ntDown c 1 ξ) y = _
    rw [mfderiv_add dη (dξ.const_smul t), const_smul_mfderiv dξ]
    rfl
  ext1 v
  simp only [projF, twist, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    _root_.add_apply, _root_.smul_apply, hd, map_add, map_smul]
  module

/-- **The linearization of the section on a cap is `ntForm`**: if `NTCapAt` holds for
`η + t ξ` for all small `t` and `Γ⁻¹ η`, `Γ⁻¹ ξ` are differentiable at `y`, then
`d/dt|_{t=0} f_c(η + t ξ)(y) = ntForm c ξ (y)`. -/
theorem nt_hasDerivAt_secF {η ξ : Section E2 T.X} {y : T.X.S}
    (ht : ∀ᶠ t in 𝓝 (0 : ℝ), NTCapAt c L (η + t • ξ) y)
    (dη : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ntDown c 1 η) y)
    (dξ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (ntDown c 1 ξ) y) :
    HasDerivAt (fun t : ℝ => ntSecF c L (η + t • ξ) y) (ntForm c ξ y) 0 := by
  have hη : NTCapAt c L η y := by
    have h0 := ht.self_of_nhds
    rwa [zero_smul, add_zero] at h0
  have hlin : HasDerivAt (fun t : ℝ => ntSecF c L η y + t • ntForm c ξ y) (ntForm c ξ y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ntForm c ξ y)).const_add (ntSecF c L η y)
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [ht] with t h
  exact nt_secF_add hη h dη dξ

end Cap

end GWMemoir
