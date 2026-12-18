import GWMemoir.NTFillGMain
import GWMemoir.P1NSmTo3

/-!
# ℙ¹, degree 1: `d ev` on the kernel at the zeros with `a = 0` of a nodal chart

HWZ, *Applications of Polyfold Theory I* (Mem. AMS 248, no. 1179), Theorem 1.12 (p. 9: the
evaluation maps), §2.4 (the gluing parameters) and Propositions 4.7, 4.23, 4.25 (the
linearization at the centre of a nodal chart), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

On the smooth chart the orientation of the section at a zero is the pull-back by `d ev` of the
complex orientation of `(S²)³` (`GWMemoir.p1OrEv`, `GWMemoir.p1OrMz`): there `d ev` maps the
kernel of the linearization isomorphically onto `T(S²)³` (`GWMemoir.p1_ev_ker_iso`).  On a nodal
chart this does not carry over to the zeros with gluing parameter `a = 0`:

* the evaluation at the three marked points of the chart `N_s` at a ghost bubble reads
  `(a, η) ↦ (M_c(ex(u₀(zᵢ), η(zᵢ))))ᵢ` (`GWMemoir.p1nfEv`, `GWMemoir.p1nst_ev_isScSmooth`): it does
  not depend on `a`, since the marked points lie off the neck (`p1onk_evLin_par`,
  `p1onk_evLin_fst`);
* at the centre of the tree chart on `sphTree2` (the chart of `GWMemoir.nt_mainG_sphTree2`, index
  `6`), the linearization of the filled section is `(a, v) ↦ D′v`, so its kernel is
  `ℂ ⊕ ker D′` (`GWMemoir.NTFinMainOf`) and contains every `(a, 0)`.

So every map of the form `(a, x) ↦ g(x)` — in particular every chart reading of `ev` — has a
derivative at the centre which vanishes on the gluing directions `ℂ × {0}` of the kernel, and is
therefore not injective on the kernel (`p1onk_not_injective`, `p1onk_centre_sphTree2`).  With the
exponential gluing profile, `ev` restricted to the solutions is a homeomorphism near the stratum
`a = 0` but not an immersion there.  The orientation of the section at the zeros with `a = 0` is
therefore not defined through `d ev`; it is the value at these points of the continuous
orientation of the chart (`GWMemoir.P1OrNChart`: existence and uniqueness by the contraction of
the chart, and agreement with the orientation carried from the smooth chart on an overlap, which
lies in `a ≠ 0`).

## Main results

* **`p1onk_deriv_fst`**: if `p ↦ g(p.2)` has derivative `E'` at a point, then `E'(a, 0) = 0`.
* **`p1onk_not_injective`**: for a subspace `K ⊆ V × E` containing `V × {0}`, `V ≠ 0`, the
  restriction of `E'` to `K` is not injective.
* `p1onk_evLin_fst`, **`p1onk_evLin_par`**, **`p1onk_N_ev_deriv`**: on `N_s` the linear part
  `p1nstEvLin` of the evaluation kills `(a, 0)`; every map `g ∘ p1nstEvLin` (a chart reading of
  `ev` composed with a chart of `(S²)³`) has derivative vanishing on `(a, 0)`.
* **`p1onk_centre_sphTree2`**: on the chart of `nt_mainG_sphTree2`, at the centre the kernel of
  the linearization has dimension `6`, contains `(a, 0)` for every `a`, and no map of the form
  `(a, x) ↦ g(x)` has a derivative at the centre which is injective on it.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Module

noncomputable section

namespace GWMemoir

open Polyfold

/-! ## 1. Maps of the second component (generic) -/

section Gen

variable {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A map of the second component has derivative `0` on `V × {0}`.** -/
theorem p1onk_deriv_fst {g : E → F} {E' : V × E →L[ℝ] F} {q : V × E}
    (hE : HasFDerivAt (fun p : V × E => g p.2) E' q) (a : V) : E' (a, 0) = 0 := by
  have hl : HasDerivAt (fun t : ℝ => q + t • ((a, 0) : V × E)) ((1 : ℝ) • ((a, 0) : V × E)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const ((a, 0) : V × E)).const_add q
  have hq : q + (0 : ℝ) • ((a, 0) : V × E) = q := by rw [zero_smul, add_zero]
  have h1 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hE hl hq.symm
  have hc : ((fun p : V × E => g p.2) ∘ fun t : ℝ => q + t • ((a, 0) : V × E)) =
      fun _ => g q.2 := by
    funext t
    simp
  rw [hc] at h1
  have h2 := h1.unique (hasDerivAt_const (0 : ℝ) (g q.2))
  rwa [one_smul] at h2

/-- **Not injective on a kernel containing the gluing directions**: if `K ⊆ V × E` contains
`V × {0}` and `V ≠ 0`, the derivative of a map `p ↦ g(p.2)` restricted to `K` is not
injective. -/
theorem p1onk_not_injective [Nontrivial V] (K : Submodule ℝ (V × E))
    (hK : ∀ a : V, ((a, 0) : V × E) ∈ K) {g : E → F} {E' : V × E →L[ℝ] F} {q : V × E}
    (hE : HasFDerivAt (fun p : V × E => g p.2) E' q) :
    ¬ Injective ((E' : V × E →ₗ[ℝ] F).domRestrict K) := by
  intro hinj
  obtain ⟨a, ha⟩ := exists_ne (0 : V)
  have h := @hinj ⟨(a, 0), hK a⟩ 0 (by
    change E' (a, 0) = E' 0
    rw [p1onk_deriv_fst hE a, map_zero])
  exact ha (congrArg (fun y : K => (y : V × E).1) h)

end Gen

/-! ## 2. The evaluation on the chart `N_s` does not depend on `a` -/

section N

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- The linear part of the evaluation reads the section only. -/
theorem p1onk_evLin_par (s : Fin 3)
    (q : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) :
    p1nstEvLin hA δ h0 hmono hD s q =
      p1nstEvLin hA δ h0 hmono hD s (((0 : ℂ), q.2) :
        ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) := rfl

/-- **The linear part of the evaluation on `N_s` kills the gluing directions** `(a, 0)`. -/
theorem p1onk_evLin_fst (s : Fin 3) (a : ℂ) :
    p1nstEvLin hA δ h0 hmono hD s ((a, 0) : ((ScBanach.const ℂ).prod
      (p1NEuSc hA δ h0 hmono hD)) 0) = 0 := by
  rw [p1onk_evLin_par]
  change p1nstEvLin hA δ h0 hmono hD s 0 = 0
  exact map_zero _

/-- **Every reading `g ∘ p1nstEvLin` of the evaluation on `N_s`** (`g` a chart of `(S²)³` composed
with `p1nstEvG`, `p1nfEv_eq_G`) has derivative `0` on the gluing directions, at every point. -/
theorem p1onk_N_ev_deriv (s : Fin 3) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : (Fin 3 → E2) → F} {E' : (ℂ × (p1NEuSc hA δ h0 hmono hD) 0) →L[ℝ] F}
    {q : ℂ × (p1NEuSc hA δ h0 hmono hD) 0}
    (hE : HasFDerivAt (fun p => g (p1nstEvLin hA δ h0 hmono hD s p)) E' q) (a : ℂ) :
    E' (a, 0) = 0 :=
  p1onk_deriv_fst (g := fun x => g (p1nstEvLin hA δ h0 hmono hD s ((0 : ℂ), x))) hE a

end N

/-! ## 3. The kernel at the centre of the tree chart on `sphTree2` -/

/-- **At the centre of the chart on `sphTree2`, `d ev` is not injective on the kernel**: on the
chart of `nt_mainG_sphTree2` (one node, one stabilization point, index `6`), for every smooth
`e`, the filled section is sc-smooth near the centre, the kernel of its linearization at the
centre has dimension `6` and contains `(a, 0)` for every `a`, and for every map `g` of the
section component, the derivative at the centre of `(a, x) ↦ g(x)` is not injective on this
kernel. -/
theorem p1onk_centre_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, C.L = p1NLoc ∧ (∃ e : C.s = 1, C.σ = ntSig2 ∘ Fin.cast e) ∧
      ∀ {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        ∃ hgs : IsScSmooth (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) (ntA0 C)
            {x | ‖x‖ < ntIdxRad C ntNodeDiscs_centre2}) (ntFillG C ntNodeDiscs_centre2 e),
          finrank ℝ (LinearMap.ker (derivOpAt hgs (ntFin_zero_mem_lvl C ntNodeDiscs_centre2)
            (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one 0 :
              (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0 →ₗ[ℝ] (ntFib C) 0)) = 6 ∧
          (∀ a : Fin sphTree2.k → ℂ, ((a, 0) : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0) ∈
            LinearMap.ker (derivOpAt hgs (ntFin_zero_mem_lvl C ntNodeDiscs_centre2)
              (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one 0 :
                (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0 →ₗ[ℝ] (ntFib C) 0)) ∧
          ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : (ntEuSc C) 0 → F)
            (E' : ((Fin sphTree2.k → ℂ) × (ntEuSc C) 0) →L[ℝ] F),
            HasFDerivAt (fun p : (Fin sphTree2.k → ℂ) × (ntEuSc C) 0 => g p.2) E' 0 →
            ¬ Injective ((E' : _ →ₗ[ℝ] F).domRestrict
              (LinearMap.ker (derivOpAt hgs (ntFin_zero_mem_lvl C ntNodeDiscs_centre2)
                (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one 0 :
                  (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0 →ₗ[ℝ] (ntFib C) 0))) := by
  obtain ⟨C, -, hL, -, -, hσ, hmain⟩ := nt_mainG_sphTree2
  refine ⟨C, hL, hσ, fun he => ?_⟩
  obtain ⟨-, -, hgs, -, -, ⟨-, hker, hdk, -, -, -⟩, -⟩ := hmain he
  have hK : ∀ a : Fin sphTree2.k → ℂ,
      ((a, 0) : (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0) ∈
        LinearMap.ker (derivOpAt hgs (ntFin_zero_mem_lvl C ntNodeDiscs_centre2)
          (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)).zero_mem_smoothLvl_one 0 :
            (parDom (Fin sphTree2.k → ℂ) (ntEuSc C)) 0 →ₗ[ℝ] (ntFib C) 0) := fun a => by
    rw [hker]
    exact ⟨Submodule.mem_top, Submodule.zero_mem _⟩
  refine ⟨hgs, hdk, hK, fun g E' hE => ?_⟩
  have : Nontrivial (Fin sphTree2.k → ℂ) := by
    have : Nonempty (Fin sphTree2.k) := ⟨⟨0, by decide⟩⟩
    infer_instance
  exact p1onk_not_injective _ hK hE

end GWMemoir
