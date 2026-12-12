import GWMemoir.P1NCR

/-!
# The Cauchy–Riemann section of a ghost-bubble chart near the node and on the ghost sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), (4.18)
(p. 116) and Definition 3.6 (3) (p. 65), for genus `0`, three marked points, `Q = ℙ¹ = S²`,
`J = jStd`, in the chart `(a, η) ↦ (S_a, M_c ∘ ⊕_a exp_{u₀}(η))` of a stratum `D_{ij}` with the
local addition `p1NLoc` (`GWMemoir.P1NLocAdd`), which is the addition of the chart `φ` of `S²` at
`e₂` on the disc `‖φ‖ < 1`.

Let `w = exp_{u₀}(η)`, and let `J₀` be the structure `jStd` read in the chart `φ`; it is
constant (`p1ncJ0`, `p1ncJ0_eq`, `p1ncJ0_sq`).  Write `Tφ(q)` for the tangent map of `φ` at `q`
(the coordinate change of the tangent bundle to the chart at `e₂`).

* On the disc `‖φ‖ < 1` of the main sphere, `φ ∘ w = φ + ζ` with `ζ = Tφ(u₀) η` the reading of
  `η` in the chart at `e₂` (`p1ncZeta`, `p1nc_main_chart`), and `φ` is holomorphic, so

    `Tφ(w) ∘ ∂̄ w = ½ (dζ + J₀ dζ j)`   (**`p1nc_dbar_main`**; `dζ = p1ncD ζ`).

* On the ghost sphere `φ ∘ w = η` (`GWMemoir.p1nc_pre_inr`), so

    `Tφ(w) ∘ ∂̄ w = ½ (dη + J₀ dη j)`   (**`p1nc_dbar_ghost`**).

So on these two regions, which contain both nodal points and the necks of the gluing, the
section of the chart read in the chart `φ` is the linear Cauchy–Riemann operator of the constant
map `e₂` (`Q = E`, identity chart) applied to `ζ`; in particular it is linear in `η` there, and
the nonlinear part of the section is carried by the part `‖φ‖ ≥ 1` of the main sphere, away from
the node.  Both statements are pointwise, at a point where `ζ` is differentiable.

* `p1nc_dbar_chart`: the common computation, for `h = φ⁻¹ ∘ F` near a point;
* `p1nc_dbar_main_zero`, `p1nc_dbar_ghost_zero`: at `η = 0` both sides vanish.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The structure in the chart at `e₂` -/

/-- **`jStd` read in the chart of `S²` at `e₂`**, at the origin of the chart. -/
def p1ncJ0 : E2 →L[ℝ] E2 := s2J jStd (pt 2 : S2) 0

/-- `jStd` read in the chart at `e₂` is constant. -/
theorem p1ncJ0_eq (x : E2) : s2J jStd (pt 2 : S2) x = p1ncJ0 := by
  obtain ⟨b, -, hJ⟩ := S2DegLin.s2J_rot_const (pt 2 : S2)
  rw [p1ncJ0, hJ x, hJ 0]

theorem p1ncJ0_sq (v : E2) : p1ncJ0 (p1ncJ0 v) = -v := by
  obtain ⟨b, hb, hJ⟩ := S2DegLin.s2J_rot_const (pt 2 : S2)
  have h := congrArg (fun L : E2 →L[ℝ] E2 => L v) s2Rot_sq
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply] at h
  rw [p1ncJ0, hJ 0]
  simp only [smul_apply, map_smul, smul_smul, h]
  rw [← sq, hb, one_smul]

/-- **The tangent map of `φ` intertwines `jStd` and `J₀`.** -/
theorem p1nc_tcc_j {q : S2} (hq : q ∈ (φp).source) (u : E2) :
    tangentCoordChange 𝓘(ℝ, E2) q (pt 2 : S2) q (jStdMap q u) =
      p1ncJ0 (tangentCoordChange 𝓘(ℝ, E2) q (pt 2 : S2) q u) := by
  rw [p1k_tcc_j hq, p1ncJ0_eq]

/-! ## 2. The computation in the chart -/

/-- The differential of an `E2`-valued function on `S²`, as a linear map `E2 → E2`. -/
def p1ncD (F : S2 → E2) (x : S2) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x

/-- **`∂̄` of a map which reads `F` in the chart at `e₂`**: if `h = φ⁻¹ ∘ F` near `x` and `F` is
differentiable at `x`, then `Tφ(h x) ∂̄h(x) = ½ (dF + J₀ dF j)(x)`. -/
theorem p1nc_dbar_chart {h : S2 → S2} {F : S2 → E2} {x : S2}
    (hev : h =ᶠ[𝓝 x] (φp).symm ∘ F) (hF : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x) (v : E2) :
    tangentCoordChange 𝓘(ℝ, E2) (h x) (pt 2 : S2) (h x) (sphere3.dbar jStd h x v) =
      (1 / 2 : ℝ) • (p1ncD F x v + p1ncJ0 (p1ncD F x (jStdMap x v))) := by
  have htar : ∀ e : E2, e ∈ (φp).target := fun e => by rw [S2_target]; trivial
  have hhx : h x = (φp).symm (F x) := hev.self_of_nhds
  have hsrc : h x ∈ (φp).source := by rw [hhx]; exact (φp).map_target (htar _)
  -- `h` is differentiable at `x`
  have hsymm : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φp).symm (F x) :=
    (contMDiff_s2_symm (pt 2 : S2) (F x)).mdifferentiableAt (by simp)
  have hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h x :=
    (hsymm.comp x hF).congr_of_eventuallyEq hev
  -- `φ ∘ h = F` near `x`
  have hev2 : (φp : S2 → E2) ∘ h =ᶠ[𝓝 x] F := by
    filter_upwards [hev] with y hy
    change φp (h y) = F y
    rw [hy]
    exact (φp).right_inv (htar _)
  have hφd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φp) (h x) :=
    (contMDiffAt_extChartAt' (n := ∞) (by rwa [extChartAt_source] at hsrc)).mdifferentiableAt
      (by simp)
  set T : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) h x with hT
  set C : E2 →L[ℝ] E2 := tangentCoordChange 𝓘(ℝ, E2) (h x) (pt 2 : S2) (h x) with hC
  have hchain : p1ncD F x = C.comp T := by
    have e1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ((φp : S2 → E2) ∘ h) x =
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x := hev2.mfderiv_eq
    have e2 := mfderiv_comp x hφd hh
    rw [mfderiv_extChartAt_eq_tcc (pt 2 : S2) hsrc] at e2
    exact e1.symm.trans e2
  have hF1 : ∀ u : E2, p1ncD F x u = C (T u) := fun u => by
    rw [hchain]; rfl
  change C ((1 / 2 : ℝ) • (T v + jStdMap (h x) (T (jStdMap x v)))) =
    (1 / 2 : ℝ) • (p1ncD F x v + p1ncJ0 (p1ncD F x (jStdMap x v)))
  rw [map_smul, map_add, hF1, hF1]
  congr 2
  exact p1nc_tcc_j hsrc _

/-! ## 3. The main sphere near the node -/

/-- **The reading of `η` in the chart at `e₂`** on the main sphere: `ζ(x) = Tφ(x) η(x)`. -/
def p1ncZeta (η : Section E2 twoSpheres) (x : S2) : E2 :=
  tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x (η (Sum.inl x))

/-- **On the disc `‖φ‖ < 1` of the main sphere, `exp_{u₀}(η) = φ⁻¹(φ + ζ)`.** -/
theorem p1nc_main_chart (η : Section E2 twoSpheres) {x : S2} (hx : x ∈ (φp).source)
    (h1 : ‖φp x‖ < 1) :
    p1NPre p1NLoc η (Sum.inl x) = (φp).symm (φp x + p1ncZeta η x) :=
  p1NLoc_chart hx (p1lCen_of_chart_lt hx h1) _

/-- The disc `‖φ‖ < 1` is open. -/
theorem p1nc_isOpen_disc : IsOpen {x : S2 | x ∈ (φp).source ∧ ‖φp x‖ < 1} := by
  have h : {x : S2 | x ∈ (φp).source ∧ ‖φp x‖ < 1} = (φp).source ∩ φp ⁻¹' ball 0 1 := by
    ext x; simp
  rw [h]
  exact (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) (pt 2 : S2)).isOpen_inter_preimage
    (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (pt 2 : S2)) isOpen_ball

/-- **The section near the node, on the main sphere**: at a point `x` of the disc `‖φ‖ < 1`
where `ζ = Tφ η` is differentiable, `Tφ(w) ∂̄w = ½ (dζ + J₀ dζ j)`, `w = exp_{u₀}(η)`. -/
theorem p1nc_dbar_main (η : Section E2 twoSpheres) {x : S2} (hx : x ∈ (φp).source)
    (h1 : ‖φp x‖ < 1) (hζ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ncZeta η) x) (v : E2) :
    tangentCoordChange 𝓘(ℝ, E2) (p1NPre p1NLoc η (Sum.inl x)) (pt 2 : S2)
        (p1NPre p1NLoc η (Sum.inl x))
        (twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inl x : S22) v) =
      (1 / 2 : ℝ) • (p1ncD (p1ncZeta η) x v + p1ncJ0 (p1ncD (p1ncZeta η) x (jStdMap x v))) := by
  set h : S2 → S2 := p1NPre p1NLoc η ∘ Sum.inl with hh
  set F : S2 → E2 := (φp : S2 → E2) + p1ncZeta η with hFdef
  have hev : h =ᶠ[𝓝 x] (φp).symm ∘ F := by
    filter_upwards [p1nc_isOpen_disc.mem_nhds (show x ∈ {x : S2 | x ∈ (φp).source ∧ ‖φp x‖ < 1}
      from ⟨hx, h1⟩)] with y hy
    exact p1nc_main_chart η hy.1 hy.2
  have hφd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φp) x :=
    (contMDiffAt_extChartAt' (n := ∞) (by rwa [extChartAt_source] at hx)).mdifferentiableAt
      (by simp)
  have hF : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x := hφd.add hζ
  have hdF : ∀ u : E2, p1ncD F x u =
      tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x u + p1ncD (p1ncZeta η) x u := fun u => by
    have e : p1ncD F x = p1ncD (φp) x + p1ncD (p1ncZeta η) x := mfderiv_add hφd hζ
    have e' : p1ncD (φp) x = tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x :=
      mfderiv_extChartAt_eq_tcc (pt 2 : S2) hx
    rw [e, e']; rfl
  have key := p1nc_dbar_chart hev hF v
  rw [p1nc_dbar_inl (p1NPre p1NLoc η) x]
  refine key.trans ?_
  rw [hdF, hdF, p1nc_tcc_j hx, map_add, p1ncJ0_sq]
  congr 1
  abel

/-! ## 4. The ghost sphere -/

/-- **The section on the ghost sphere**: at a point `y` where `η` is differentiable on the ghost
sphere, `Tφ(w) ∂̄w = ½ (dη + J₀ dη j)`, `w = exp_{u₀}(η) = φ⁻¹ ∘ η`. -/
theorem p1nc_dbar_ghost (η : Section E2 twoSpheres) {y : S2}
    (hζ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y : S2 => η (Sum.inr y)) y) (v : E2) :
    tangentCoordChange 𝓘(ℝ, E2) (p1NPre p1NLoc η (Sum.inr y)) (pt 2 : S2)
        (p1NPre p1NLoc η (Sum.inr y))
        (twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inr y : S22) v) =
      (1 / 2 : ℝ) • (p1ncD (fun y : S2 => η (Sum.inr y)) y v +
        p1ncJ0 (p1ncD (fun y : S2 => η (Sum.inr y)) y (jStdMap y v))) := by
  set h : S2 → S2 := p1NPre p1NLoc η ∘ Sum.inr with hh
  have hev : h =ᶠ[𝓝 y] (φp).symm ∘ fun y : S2 => η (Sum.inr y) :=
    Eventually.of_forall fun z => p1nc_pre_inr η z
  have key := p1nc_dbar_chart hev hζ v
  rw [p1nc_dbar_inr (p1NPre p1NLoc η) y]
  exact key

/-! ## 5. The hypotheses at `η = 0` -/

/-- At `η = 0` the reading `ζ` vanishes, is differentiable, and both sides of
`p1nc_dbar_main` are `0`. -/
theorem p1nc_dbar_main_zero (x : S2) (v : E2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ncZeta 0) x ∧
      twoSpheres.dbar jStd (p1NPre p1NLoc 0) (Sum.inl x : S22) v = 0 := by
  have e : p1ncZeta 0 = fun _ : S2 => (0 : E2) := funext fun x => by
    change tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x (0 : E2) = 0
    exact map_zero _
  refine ⟨by rw [e]; exact mdifferentiableAt_const, ?_⟩
  rw [p1NPre_zero, p1nc_dbar_fold]
  rfl

/-- At `η = 0` the hypothesis of `p1nc_dbar_ghost` holds and `∂̄ w = 0`. -/
theorem p1nc_dbar_ghost_zero (y : S2) (v : E2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
        (fun y : S2 => (0 : Section E2 twoSpheres) (Sum.inr y)) y ∧
      twoSpheres.dbar jStd (p1NPre p1NLoc 0) (Sum.inr y : S22) v = 0 := by
  refine ⟨mdifferentiableAt_const, ?_⟩
  rw [p1NPre_zero, p1nc_dbar_fold]
  rfl

end GWMemoir
