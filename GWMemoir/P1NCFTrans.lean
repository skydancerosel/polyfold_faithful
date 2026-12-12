import GWMemoir.P1NCRProps
import GWMemoir.P1NCRKer

/-!
# Transversality over `a = 0` near the centre of a ghost-bubble chart of `Z_{0,3}(ℙ¹)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9),
Theorem 4.6 (p. 101) and Proposition 4.25 (p. 121), for genus `0`, three marked points,
`Q = ℙ¹ = S²`, `J = jStd`, in the chart `(a, η) ↦ (S_a, M_c ∘ ⊕_a exp_{u₀}(η))` of a stratum
`D_{ij}`, `(a, η) ∈ ℂ ⊕ E_{u₀}`.

`GWMemoir.P1NCProps.transversal` gives transversality at the centre `(0, 0)` from the four
propositions with index `6` and the description of the kernel.  Here the statement is carried
to the other points over `a = 0` near the centre, in particular to the zeros of the section
there (the centres `u_{c'}` of the stratum, `GWMemoir.p1nc_zero_eq_centre`).

## The perturbation

* **`p1ncf_surjective_of_close`**: a bounded operator between Banach spaces which is onto stays
  onto under perturbations of small operator norm.
* At the centre the linearization `D f(0, 0)` restricted to `0 ⊕ E_{u₀}` is onto: `D f(0, 0)` is
  onto and every `a ∈ ℂ` is the first component of an element of the kernel
  (`p1ncf_snd_surjective`).
* By Proposition 4.25 on level `0`, `D₂ f(0, η)` is close to `D₂ f(0, 0)` in the operator norm
  for `η` small on level `0`.  So `D₂ f(0, η)`, hence `D f(0, η)`, is onto; the index `6` gives
  the dimension of the kernel.

## Main results

* **`P1NCProps.transversal_near`**: let `f` on `ℂ ⊕ E_{u₀}` satisfy
  `P1NCProps U f (linFamA E_{u₀}) (linFamH E_{u₀}) 6`, with `0 ∈ U` and `P1NCKerHol` for the
  linearization at `0`.  Then there is `ρ > 0` such that at every smooth point `(0, η)` of `U`
  with `‖η‖₀ < ρ` the linearization is onto with kernel of dimension `6`.
* **`P1NCProps.smooth_of_zero`**: a zero of `f` in `U` is a smooth point (Proposition 4.7).
* **`P1NCProps.transversal_zeros`**: the section is transversal at every zero `(0, η)` with
  `‖η‖₀ < ρ`.
* **`p1ncf_transversal`**: the statement at the centre and at the zeros near it together.
* `p1ncf_model_props`, `p1ncf_transversal_witness`: the hypotheses can be met jointly on
  `ℂ ⊕ E_{u₀}` (the linear model `(a, v) ↦ P_G v` of `GWMemoir.p1nc_transversal_op`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Onto operators under small perturbations -/

section Banach

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **An onto operator stays onto under small perturbations**: for `T : X → Y` bounded and onto
there is `c > 0` such that every bounded `S` with `‖S x - T x‖ ≤ c ‖x‖` for all `x` is onto. -/
theorem p1ncf_surjective_of_close (T : X →L[ℝ] Y) (hT : Surjective T) :
    ∃ c > 0, ∀ S : X →L[ℝ] Y, (∀ x, ‖S x - T x‖ ≤ c * ‖x‖) → Surjective S := by
  have hr : T.range = ⊤ := LinearMap.range_eq_top.2 hT
  set g := T.nonlinearRightInverseOfSurjective hr with hg
  have hg0 : (0 : ℝ) < g.nnnorm := T.nonlinearRightInverseOfSurjective_nnnorm_pos hr
  set c : ℝ := (g.nnnorm : ℝ)⁻¹ / 2 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c, hc0, fun S hS y => ?_⟩
  have happ : ApproximatesLinearOn S T univ ⟨c, hc0.le⟩ := fun a _ b _ => by
    change ‖S a - S b - T (a - b)‖ ≤ c * ‖a - b‖
    have h := hS (a - b)
    rw [map_sub, map_sub] at h
    rw [map_sub]
    exact h
  have hk : (g.nnnorm : ℝ)⁻¹ - c = c := by rw [hc]; ring
  have hsurj := happ.surjOn_closedBall_of_nonlinearRightInverse g (ε := ‖y‖ / c) (b := 0)
    (by positivity) (subset_univ _)
  have hy : y ∈ closedBall (S 0) (((g.nnnorm : ℝ)⁻¹ - (⟨c, hc0.le⟩ : NNReal)) * (‖y‖ / c)) := by
    rw [map_zero, mem_closedBall, dist_zero_right]
    change ‖y‖ ≤ ((g.nnnorm : ℝ)⁻¹ - c) * (‖y‖ / c)
    rw [hk, mul_div_cancel₀ _ hc0.ne']
  obtain ⟨x, -, hx⟩ := hsurj hy
  exact ⟨x, hx⟩

end Banach

/-! ## 2. The points over `a = 0` near a point with `D₂ f` onto -/

section Near

variable {E F : ScBanach}

/-- If `T` on `ℂ ⊕ E` is onto and every `a ∈ ℂ` is the first component of an element of the
kernel, then the restriction of `T` to `0 ⊕ E` is onto. -/
theorem p1ncf_snd_surjective (T : (linFamDom E) 0 →L[ℝ] F 0) (hs : Surjective T)
    (ha : ∀ a : ℂ, ∃ v : E 0, T (a, v) = 0) :
    Surjective (T.comp (ContinuousLinearMap.inr ℝ ℂ (E 0))) := by
  intro y
  obtain ⟨⟨a, v⟩, hav⟩ := hs y
  obtain ⟨w, hw⟩ := ha a
  refine ⟨v - w, ?_⟩
  change T ((0 : ℂ), v - w) = y
  have e : (((0 : ℂ), v - w) : (linFamDom E) 0) = (a, v) - (a, w) := by
    ext <;> simp
  rw [e, map_sub, hav, hw, sub_zero]

/-- **Transversality over `a = 0` near the centre, from Proposition 4.25**: let `f` be sc-smooth
on `U ⊂ ℂ ⊕ E` with Proposition 4.25 (`A = ℂ ⊕ 0`, `H = 0 ⊕ E`) and linearizations sc-Fredholm
of index `n` at the smooth points.  If `D f(0)` restricted to `0 ⊕ E` is onto, there is `ρ > 0`
such that at every smooth point `(0, η)` of `U` with `‖η‖₀ < ρ` the linearization is onto and
its kernel has dimension `n`. -/
theorem p1ncf_near_of_props {U : Set ((linFamDom E) 0)} {f : (linFamDom E) 0 → F 0} {n : ℤ}
    (hgs : IsScSmooth U f) (h25 : Prop_4_25 U f (linFamA E) (linFamH E))
    (hidx : ∀ (x : (linFamDom E) 1) (hx : x ∈ (linFamDom E).lvlSet U 1)
      (hs : x ∈ (linFamDom E).smoothLvl 1),
      IsScFredholm (derivOpAt hgs hx hs) ∧ scIndex (derivOpAt hgs hx hs) = n)
    (hx0 : (0 : (linFamDom E) 1) ∈ (linFamDom E).lvlSet U 1)
    (hsurj : Surjective ((derivOpAt hgs hx0 (linFamDom E).zero_mem_smoothLvl_one 0).comp
      (ContinuousLinearMap.inr ℝ ℂ (E 0)))) :
    ∃ ρ > 0, ∀ (x : (linFamDom E) 1) (hx : x ∈ (linFamDom E).lvlSet U 1)
      (hs : x ∈ (linFamDom E).smoothLvl 1),
      (linFamDom E).toBase 1 x ∈ linFamH E → ‖(linFamDom E).toBase 1 x‖ < ρ →
      Surjective (derivOpAt hgs hx hs 0) ∧
        (finrank ℝ (LinearMap.ker
          (derivOpAt hgs hx hs 0 : (linFamDom E) 0 →ₗ[ℝ] F 0)) : ℤ) = n := by
  obtain ⟨c, hc, H⟩ := p1ncf_surjective_of_close _ hsurj
  obtain ⟨r, hr, H25⟩ := h25 0 c hc
  refine ⟨r, hr, fun x hx hs hxH hxr => ?_⟩
  have h0A : (linFamDom E).toBase (0 + 1) (0 : (linFamDom E) (0 + 1)) ∈ linFamA E := by
    rw [map_zero]; exact Submodule.zero_mem _
  have e0 : (0 : (linFamDom E) (0 + 1)) + x = x := zero_add x
  have key := H25 0 h0A (by rw [map_zero, norm_zero]; exact hr) hx0 x
    ((linFamDom E).mem_levelSub.2 hxH) hxr (by rw [e0]; exact hx)
  rw [e0] at key
  have hS : Surjective ((derivOpAt hgs hx hs 0).comp (ContinuousLinearMap.inr ℝ ℂ (E 0))) := by
    refine H _ fun v => ?_
    have hv : (((0 : ℂ), v) : (linFamDom E) 0) ∈ (linFamDom E).levelSub (linFamH E) 0 := by
      rw [(linFamDom E).mem_levelSub]
      exact ⟨Submodule.zero_mem _, Submodule.mem_top⟩
    have h1 := key ((0 : ℂ), v) hv
    rw [levelDeriv_zero, levelDeriv_zero, norm_sub_rev] at h1
    have e : ‖(((0 : ℂ), v) : (linFamDom E) 0)‖ = ‖v‖ := by
      rw [Prod.norm_def, norm_zero]
      exact max_eq_right (norm_nonneg v)
    rw [e] at h1
    change ‖derivOpAt hgs hx hs 0 ((0 : ℂ), v) -
      derivOpAt hgs hx0 (linFamDom E).zero_mem_smoothLvl_one 0 ((0 : ℂ), v)‖ ≤ c * ‖v‖
    rw [derivOpAt_zero, derivOpAt_zero]
    exact h1
  have hsur : Surjective (derivOpAt hgs hx hs 0) := fun y => by
    obtain ⟨v, hv⟩ := hS y
    exact ⟨((0 : ℂ), v), hv⟩
  refine ⟨hsur, ?_⟩
  have hi := (hidx x hx hs).2
  unfold scIndex at hi
  have hr' : LinearMap.range (derivOpAt hgs hx hs 0 : (linFamDom E) 0 →ₗ[ℝ] F 0) = ⊤ :=
    LinearMap.range_eq_top.2 hsur
  have hq : finrank ℝ (F 0 ⧸ LinearMap.range
      (derivOpAt hgs hx hs 0 : (linFamDom E) 0 →ₗ[ℝ] F 0)) = 0 := by
    rw [hr']
    exact finrank_zero_of_subsingleton
  rw [hq] at hi
  simpa using hi

end Near

/-! ## 3. Zeros are smooth points -/

/-- **A zero of a map with Proposition 4.7 is a smooth point.** -/
theorem p1ncf_smooth_of_zero {E F : ScBanach} {U : Set (E 0)} {f : E 0 → F 0}
    (h47 : Prop_4_7 U f) {x : E 0} (hx : x ∈ U) (hf : f x = 0) : x ∈ E.smooth := by
  rw [ScScale.mem_smooth_iff]
  intro m
  induction m with
  | zero => exact ⟨x, rfl⟩
  | succ m ih =>
    obtain ⟨y, rfl⟩ := ih
    exact h47.2 m y hx (by rw [hf]; exact ⟨0, map_zero _⟩)

/-! ## 4. The chart -/

section Chart

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **Transversality over `a = 0` near the centre of the chart**: let `f` on `ℂ ⊕ E_{u₀}`
satisfy `P1NCProps U f A H 6` (`A = ℂ ⊕ 0`, `H = 0 ⊕ E_{u₀}`) with `0 ∈ U`, and let the elements
`(0, v)` of the kernel of `D f(0)` be holomorphic fields along `u₀`.  Then there is `ρ > 0` such
that at every smooth point `(0, η)` of `U` with `‖η‖₀ < ρ` the linearization is onto and its
kernel has dimension `6`. -/
theorem P1NCProps.transversal_near {F : ScBanach} {U : Set ((linFamDom EU) 0)}
    {f : (linFamDom EU) 0 → F 0}
    (h : P1NCProps U f (linFamA EU) (linFamH EU) 6)
    (hx0 : (0 : (linFamDom EU) 1) ∈ (linFamDom EU).lvlSet U 1)
    (hker : ∀ hgs : IsScSmooth U f, P1NCKerHol hA δ h0 hmono hD
      (derivOpAt hgs hx0 (linFamDom EU).zero_mem_smoothLvl_one)) :
    ∃ hgs : IsScSmooth U f, ∃ ρ > 0, ∀ (x : (linFamDom EU) 1)
      (hx : x ∈ (linFamDom EU).lvlSet U 1) (hs : x ∈ (linFamDom EU).smoothLvl 1),
      (linFamDom EU).toBase 1 x ∈ linFamH EU → ‖(linFamDom EU).toBase 1 x‖ < ρ →
      Surjective (derivOpAt hgs hx hs 0) ∧
        finrank ℝ (LinearMap.ker
          (derivOpAt hgs hx hs 0 : (linFamDom EU) 0 →ₗ[ℝ] F 0)) = 6 := by
  obtain ⟨hgs, -, -, h25, -, hidx⟩ := h
  have ht := p1nc_transversal hA δ h0 hmono hD _
    (hidx 0 hx0 (linFamDom EU).zero_mem_smoothLvl_one).1
    (hidx 0 hx0 (linFamDom EU).zero_mem_smoothLvl_one).2 (hker hgs)
  obtain ⟨ρ, hρ, H⟩ := p1ncf_near_of_props hgs h25 hidx hx0
    (p1ncf_snd_surjective _ ht.1 ht.2.2.2.2)
  exact ⟨hgs, ρ, hρ, fun x hx hs h1 h2 =>
    ⟨(H x hx hs h1 h2).1, by exact_mod_cast (H x hx hs h1 h2).2⟩⟩

/-- **Transversality at the zeros over `a = 0` near the centre**: under the hypotheses of
`P1NCProps.transversal_near`, every zero `(0, η)` of `f` in `U` with `‖η‖₀ < ρ` is a smooth
point, the linearization there is onto, and its kernel has dimension `6`. -/
theorem P1NCProps.transversal_zeros {F : ScBanach} {U : Set ((linFamDom EU) 0)}
    {f : (linFamDom EU) 0 → F 0}
    (h : P1NCProps U f (linFamA EU) (linFamH EU) 6)
    (hx0 : (0 : (linFamDom EU) 1) ∈ (linFamDom EU).lvlSet U 1)
    (hker : ∀ hgs : IsScSmooth U f, P1NCKerHol hA δ h0 hmono hD
      (derivOpAt hgs hx0 (linFamDom EU).zero_mem_smoothLvl_one)) :
    ∃ hgs : IsScSmooth U f, ∃ ρ > 0, ∀ z : (linFamDom EU) 0, z ∈ U → z ∈ linFamH EU →
      ‖z‖ < ρ → f z = 0 →
      ∃ (x : (linFamDom EU) 1) (hx : x ∈ (linFamDom EU).lvlSet U 1)
        (hs : x ∈ (linFamDom EU).smoothLvl 1), (linFamDom EU).toBase 1 x = z ∧
        Surjective (derivOpAt hgs hx hs 0) ∧
        finrank ℝ (LinearMap.ker
          (derivOpAt hgs hx hs 0 : (linFamDom EU) 0 →ₗ[ℝ] F 0)) = 6 := by
  obtain ⟨hgs, ρ, hρ, H⟩ := P1NCProps.transversal_near hA δ h0 hmono hD h hx0 hker
  have h47 : Prop_4_7 U f := by
    obtain ⟨-, h47, -⟩ := h
    exact h47
  refine ⟨hgs, ρ, hρ, fun z hzU hzH hzρ hfz => ?_⟩
  have hsm := p1ncf_smooth_of_zero h47 hzU hfz
  obtain ⟨x, rfl⟩ := (ScScale.mem_smooth_iff _).1 hsm 1
  exact ⟨x, hzU, hsm, rfl, H x hzU hsm hzH hzρ⟩

/-- **Transversality of the section of the chart over `a = 0`**, at the centre and at the zeros
near it: let `f` on `ℂ ⊕ E_{u₀}` satisfy `P1NCProps U f A H 6` with `0 ∈ U` and `P1NCKerHol` for
`D f(0)`.  Then

* `D f(0)` is onto, `dim ker D f(0) = 6`, the holomorphic fields of `E_{u₀}` form a space of
  dimension `4` contained in the kernel, and every `a ∈ ℂ` is the first component of an element
  of the kernel;
* there is `ρ > 0` such that every zero `(0, η)` of `f` in `U` with `‖η‖₀ < ρ` is a smooth point
  at which the linearization is onto with kernel of dimension `6`. -/
theorem p1ncf_transversal {F : ScBanach} {U : Set ((linFamDom EU) 0)}
    {f : (linFamDom EU) 0 → F 0}
    (h : P1NCProps U f (linFamA EU) (linFamH EU) 6)
    (hx0 : (0 : (linFamDom EU) 1) ∈ (linFamDom EU).lvlSet U 1)
    (hker : ∀ hgs : IsScSmooth U f, P1NCKerHol hA δ h0 hmono hD
      (derivOpAt hgs hx0 (linFamDom EU).zero_mem_smoothLvl_one)) :
    ∃ hgs : IsScSmooth U f,
      (Surjective (derivOpAt hgs hx0 (linFamDom EU).zero_mem_smoothLvl_one 0) ∧
        finrank ℝ (LinearMap.ker
          (derivOpAt hgs hx0 (linFamDom EU).zero_mem_smoothLvl_one 0 :
            (linFamDom EU) 0 →ₗ[ℝ] F 0)) = 6 ∧
        finrank ℝ (p1ncK hA δ h0 hmono hD) = 4 ∧
        (∀ v ∈ p1ncK hA δ h0 hmono hD,
          derivOpAt hgs hx0 (linFamDom EU).zero_mem_smoothLvl_one 0 ((0 : ℂ), v) = 0) ∧
        ∀ a : ℂ, ∃ v : EU 0,
          derivOpAt hgs hx0 (linFamDom EU).zero_mem_smoothLvl_one 0 (a, v) = 0) ∧
      ∃ ρ > 0, ∀ z : (linFamDom EU) 0, z ∈ U → z ∈ linFamH EU → ‖z‖ < ρ → f z = 0 →
        ∃ (x : (linFamDom EU) 1) (hx : x ∈ (linFamDom EU).lvlSet U 1)
          (hs : x ∈ (linFamDom EU).smoothLvl 1), (linFamDom EU).toBase 1 x = z ∧
          Surjective (derivOpAt hgs hx hs 0) ∧
          finrank ℝ (LinearMap.ker
            (derivOpAt hgs hx hs 0 : (linFamDom EU) 0 →ₗ[ℝ] F 0)) = 6 := by
  obtain ⟨hgs, ρ, hρ, H⟩ := P1NCProps.transversal_zeros hA δ h0 hmono hD h hx0 hker
  have hidx : ∀ (x : (linFamDom EU) 1) (hx : x ∈ (linFamDom EU).lvlSet U 1)
      (hs : x ∈ (linFamDom EU).smoothLvl 1),
      IsScFredholm (derivOpAt hgs hx hs) ∧ scIndex (derivOpAt hgs hx hs) = 6 := by
    obtain ⟨hgs', -, -, -, -, hidx⟩ := h
    exact hidx
  exact ⟨hgs, p1nc_transversal hA δ h0 hmono hD _
    (hidx 0 hx0 (linFamDom EU).zero_mem_smoothLvl_one).1
    (hidx 0 hx0 (linFamDom EU).zero_mem_smoothLvl_one).2 (hker hgs), ρ, hρ, H⟩

end Chart

/-! ## 5. The linear model -/

section Model

variable {E : ScBanach} {G K : Submodule ℝ (E 0)} (h : E.IsScSplitting G K)

/-- The projection `P_G : E → G` of an sc-splitting `E = G ⊕ K`, as an sc-operator. -/
def p1ncfProj : ScOperator E h.left where
  lvl m := h.proj m
  incl_comm m x := Subtype.ext (h.incl_proj m x)

lemma p1ncfProj_eq (p : (linFamDom E) 0) :
    linFamMap (fun _ : ℂ => p1ncfProj h) p = p1ncT ℂ h 0 p := rfl

lemma p1ncfProj_eq_zero_iff (v : E 0) : p1ncfProj h 0 v = 0 ↔ v ∈ K := by
  have := p1ncT_eq_zero_iff ℂ h ((0 : ℂ), v)
  exact this

variable [FiniteDimensional ℝ K]

/-- **`P_G` is sc-Fredholm of index `dim K`.** -/
theorem p1ncfProj_isScFredholm :
    IsScFredholm (p1ncfProj h) ∧ scIndex (p1ncfProj h) = finrank ℝ K := by
  have hsur : Surjective (p1ncfProj h 0) := fun y => ⟨(y.1 : E 0), h.proj_apply_left 0 y.2⟩
  have hr : LinearMap.range (p1ncfProj h 0 : E 0 →ₗ[ℝ] h.left 0) = ⊤ :=
    LinearMap.range_eq_top.2 hsur
  have hsub : Subsingleton (h.left 0 ⧸ LinearMap.range
      (p1ncfProj h 0 : E 0 →ₗ[ℝ] h.left 0)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact (Submodule.Quotient.eq _).2 (hr ▸ Submodule.mem_top)
  have hkerK : LinearMap.ker (p1ncfProj h 0 : E 0 →ₗ[ℝ] h.left 0) = K := by
    ext v
    exact p1ncfProj_eq_zero_iff h v
  have hker : FiniteDimensional ℝ (LinearMap.ker (p1ncfProj h 0 : E 0 →ₗ[ℝ] h.left 0)) := by
    rw [hkerK]; infer_instance
  have hF : (p1ncfProj h 0).IsFredholm := by
    refine isFredholm_of_banach _ hker ?_ inferInstance
    have hc : IsClosed ((⊤ : Submodule ℝ (h.left 0)) : Set (h.left 0)) := isClosed_univ
    rw [← hr] at hc
    exact hc
  have hK : K ≤ E.smooth := (E.proposition_1_1_7_iff K).1 h.2.1
  refine ⟨isScFredholm_iff.2 ⟨hF, fun m e he => ?_⟩, ?_⟩
  · have h1 : ((h.proj 0 e : E.levelSub G 0) : E 0) ∈ LinearMap.range
        (E.toBase m : E m →ₗ[ℝ] E 0) :=
      (ScBanach.ofSubspace_mem_range_toBase_iff h.1).1 he
    have h2 : e - ((h.proj 0 e : E.levelSub G 0) : E 0) ∈ LinearMap.range
        (E.toBase m : E m →ₗ[ℝ] E 0) := by
      obtain ⟨y, hy⟩ := (ScScale.mem_smooth_iff _).1 (hK (h.sub_proj_mem 0 e)) m
      exact ⟨y, hy⟩
    have h3 := Submodule.add_mem _ h2 h1
    rw [sub_add_cancel] at h3
    obtain ⟨y, hy⟩ := h3
    exact ⟨y, hy⟩
  · unfold scIndex
    have hc : finrank ℝ (h.left 0 ⧸ LinearMap.range
        (p1ncfProj h 0 : E 0 →ₗ[ℝ] h.left 0)) = 0 :=
      finrank_zero_of_subsingleton
    rw [hkerK, hc]
    push_cast; ring

/-- **The four propositions for the linear model**: `(a, v) ↦ P_G v` on `{|a| < 1} ⊂ ℂ ⊕ E`
satisfies Propositions 4.7, 4.23, 4.25 and 4.8, and its linearizations at the smooth points are
sc-Fredholm of index `2 + dim K`. -/
theorem p1ncf_model_props :
    P1NCProps (linFamU E 1) (linFamMap fun _ : ℂ => p1ncfProj h) (linFamA E) (linFamH E)
      ((finrank ℝ K : ℤ) + 2) := by
  obtain ⟨hP, hidx⟩ := p1ncfProj_isScFredholm h
  have hf : IsScSmooth (linFamU E 1) (linFamMap fun _ : ℂ => p1ncfProj h) :=
    (p1ncT ℂ h).isScSmooth isScDomain_linFamU
  have hc : LinFamCompact (fun _ : ℂ => p1ncfProj h) 1 :=
    fun a₀ _ m a hh y z _ _ hb hD hy hz => exists_subseq_of_isScFredholm hP hb hD hy hz
  refine ⟨hf, prop_4_7_linFam hf fun _ _ => hP,
    prop_4_23_linFam hf (fun _ _ => hP) (fun _ _ => hidx) hc, prop_4_25_linFam hf,
    prop_4_8_linFam one_pos hf (fun _ _ => hP) (fun _ _ => hidx) hc, fun x hx hs => ?_⟩
  obtain ⟨h1, h2⟩ := isScFredholm_derivOpAt_linFam hf hx hs hP
  exact ⟨h1, by rw [h2, hidx]⟩

end Model

/-! ## 6. The hypotheses can be met -/

/-- **The hypotheses of `p1ncf_transversal` can be met jointly**: an atlas with the standard
neck charts, the weights `δ_m = π - 1/(m+2)`, the density of the smooth sections, and a map `f`
on `ℂ ⊕ E_{u₀}` with `P1NCProps U f A H 6`, `0 ∈ U`, whose linearization at `0` satisfies
`P1NCKerHol`: the linear model `(a, v) ↦ P_G v`, `G` an sc-complement of the holomorphic fields
`p1ncK` in `E_{u₀}`. -/
theorem p1ncf_transversal_witness :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
      (F : ScBanach) (U : Set ((linFamDom (p1NEuSc hA δ h0 hmono hD)) 0))
      (f : (linFamDom (p1NEuSc hA δ h0 hmono hD)) 0 → F 0)
      (hx0 : (0 : (linFamDom (p1NEuSc hA δ h0 hmono hD)) 1) ∈
        (linFamDom (p1NEuSc hA δ h0 hmono hD)).lvlSet U 1),
      P1NCProps U f (linFamA (p1NEuSc hA δ h0 hmono hD)) (linFamH (p1NEuSc hA δ h0 hmono hD)) 6 ∧
      ∀ hgs : IsScSmooth U f, P1NCKerHol hA δ h0 hmono hD
        (derivOpAt hgs hx0 (linFamDom (p1NEuSc hA δ h0 hmono hD)).zero_mem_smoothLvl_one) := by
  obtain ⟨A, hA, -, -, hD, -⟩ := p1n_exists_chart
  set δ := nodeWeights
  have hδ : ∀ m, δ m < 2 * Real.pi := nodeWeights_spec.2.2
  obtain ⟨G, hG⟩ := (p1NEuSc hA δ nodeWeights_spec.1.le nodeWeights_spec.2.1 hD).proposition_1_1_7
    (p1ncK hA δ nodeWeights_spec.1.le nodeWeights_spec.2.1 hD)
    (p1ncK_le_smooth hA δ nodeWeights_spec.1.le nodeWeights_spec.2.1 hD hδ)
  have h := hG.symm
  have hx0 : (0 : (linFamDom (p1NEuSc hA δ nodeWeights_spec.1.le nodeWeights_spec.2.1 hD)) 1) ∈
      (linFamDom (p1NEuSc hA δ nodeWeights_spec.1.le nodeWeights_spec.2.1 hD)).lvlSet
        (linFamU (p1NEuSc hA δ nodeWeights_spec.1.le nodeWeights_spec.2.1 hD) 1) 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]
    simp [linFamU]
  refine ⟨A, hA, δ, nodeWeights_spec.1.le, nodeWeights_spec.2.1, hD, h.left, _,
    linFamMap fun _ : ℂ => p1ncfProj h, hx0, ?_, fun hgs v hv => ?_⟩
  · have hp := p1ncf_model_props h
    rw [p1ncK_finrank hA δ nodeWeights_spec.1.le nodeWeights_spec.2.1 hD (hδ 0)] at hp
    exact hp
  · rw [derivOpAt_zero, scDeriv_linFam_snd hgs hx0] at hv
    exact (mem_p1ncK hA δ nodeWeights_spec.1.le nodeWeights_spec.2.1 hD).1
      ((p1ncfProj_eq_zero_iff h v).1 hv)

end GWMemoir
