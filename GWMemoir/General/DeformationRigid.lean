import GWMemoir.General.DeformationReading
import GWMemoir.General.FiniteAut

/-!
# Holomorphic vector fields on stable components vanish

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, pp. 15–16: for a stable noded surface the operator `∂̄` on the vector fields which
vanish at the marked points and at the nodal points is injective.

A holomorphic vector field `V` pairs with the holomorphic differential of a function `f` to the
holomorphic function `df(V)`.

* If the component carries a holomorphic `1`-form `α ≠ 0`, then `α(V)` is constant.  It is zero if `V` or
  `α` has a zero, and then `V = 0`.  Otherwise the component has no special point and an abelian
  fundamental group.
* If the component is a sphere with three special points `a, b, c`, let `f` be the injective meromorphic
  function with a simple pole at `a`.  As `V(a) = 0`, `df(V) + κf` is holomorphic for a constant `κ`, hence
  constant; its values at `b, c` are `κf(b)`, `κf(c)`, so `κ = 0` and `df(V) = 0`.

## Main results

* `holPair`: `df(V)` is holomorphic; `eq_zero_of_eventually`: the identity theorem for `V`.
* **`holomorphic_field_eq_zero`**: on a surface with stable components a holomorphic vector field which
  vanishes at the special points is zero.
* **`gamma0_isDbar_injective`**: `∂̄` is injective on `Γ₀`, for every complex structure.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter Complex

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. Holomorphic vector fields -/

lemma holChart_of (X : NodalSurface m) {φ : OpenPartialHomeomorph X.S ℂ} (h : P1soHolChart X φ) :
    HolChart X.j φ := ⟨h.smooth, h.smooth_symm, h.holo⟩

/-- **A holomorphic vector field**: smooth with `∂̄V = 0`. -/
structure IsHolField (X : NodalSurface m) (V : X.S → E2) : Prop where
  smooth : SmoothVectorField V
  dbar : IsDbar X.j V (0 : Omega01 X.j).val

variable {V : X.S → E2} {φ : OpenPartialHomeomorph X.S ℂ}

/-- The readings of a holomorphic vector field are holomorphic. -/
theorem IsHolField.analytic (h : IsHolField X V) (hφ : P1soHolChart X φ) {x : X.S}
    (hx : x ∈ φ.source) : AnalyticAt ℂ (readV φ V) (φ x) := by
  have hφ' := holChart_of X hφ
  refine DifferentiableOn.analyticAt (s := φ.target) (fun z hz => ?_)
    (φ.open_target.mem_nhds (φ.map_source hx))
  have h1 := (isDbar_iff_coeff h.smooth 0).1 h.dbar φ hφ' _ (φ.map_target hz)
  have h2 := h.smooth.read hφ'.smoothChart (φ.map_target hz)
  rw [φ.right_inv hz] at h1 h2
  refine (nodeKS_differentiableAt_of_dbar (h2.differentiableAt (by simp))
    (h1.trans ?_)).differentiableWithinAt
  exact map_zero (dc φ (φ.symm z))

/-- `df(V)` in a chart, for a holomorphic `f`. -/
lemma dC_holo {f : X.S → ℂ} (hφ : P1soHolChart X φ) {x : X.S} (hx : x ∈ φ.source)
    (hf : P1uaHolAt X f x) (V : X.S → E2) :
    dC f x (V x) = deriv (fun z => f (φ.symm z)) (φ x) * readV φ V (φ x) := by
  have ha := hf.read hφ hx
  have hs := (holChart_of X hφ).smoothChart
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => f (φ.symm z)) (φ x)
      (fderiv ℝ (fun z => f (φ.symm z)) (φ x)) :=
    (ha.differentiableAt.restrictScalars ℝ).hasFDerivAt.hasMFDerivAt
  have h2 := HasMFDerivAt.comp x (g := fun z => f (φ.symm z)) (f := φ) h1 (hs.hasMFDerivAt hx)
  have h3 : (fun z => f (φ.symm z)) ∘ φ =ᶠ[𝓝 x] f := by
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    rw [comp_apply, φ.left_inv hy]
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) f x :=
    (h2.congr_of_eventuallyEq h3.symm).mdifferentiableAt
  rw [dC_eq_fderiv hs hx hd, readV_apply hx, ha.differentiableAt.fderiv_restrictScalars ℝ]
  change (fderiv ℂ (fun z => f (φ.symm z)) (φ x)) (dc φ x (V x)) = _
  rw [ha.differentiableAt.hasDerivAt.hasFDerivAt.fderiv]
  simp [mul_comm]

/-- **`df(V)` is holomorphic.** -/
theorem holPair (h : IsHolField X V) {f : X.S → ℂ} {y : X.S} (hf : P1uaHolAt X f y) :
    P1uaHolAt X (fun x => dC f x (V x)) y := by
  obtain ⟨φ, hφ, hy, ha⟩ := id hf
  refine ⟨φ, hφ, hy, (ha.deriv.mul (h.analytic hφ hy)).congr ?_⟩
  have h1 : ∀ᶠ z in 𝓝 (φ y), P1uaHolAt X f (φ.symm z) := by
    have := φ.continuousAt_symm (φ.map_source hy)
    rw [ContinuousAt, φ.left_inv hy] at this
    exact this.eventually hf.eventually
  filter_upwards [h1, φ.open_target.mem_nhds (φ.map_source hy)] with z h2 hz
  rw [dC_holo hφ (φ.map_target hz) h2, φ.right_inv hz]
  rfl

/-- A holomorphic vector field with zeros accumulating at `y` is zero near `y`. -/
theorem IsHolField.eventually_zero (h : IsHolField X V) {y : X.S}
    (hf : ∃ᶠ x in 𝓝[≠] y, V x = 0) : ∀ᶠ x in 𝓝 y, V x = 0 := by
  obtain ⟨φ, hφ, hy, -⟩ := p1so_exists_holChart X y
  have hs := (holChart_of X hφ).smoothChart
  have h1 : ∃ᶠ z in 𝓝[≠] (φ y), readV φ V z = 0 := by
    refine (tendsto_punctured hy).frequently ((hf.and_eventually
      (mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hy))).mono fun x hx => ?_)
    rw [readV_apply hx.2, hx.1]; exact map_zero _
  have h2 := (h.analytic hφ hy).frequently_zero_iff_eventually_zero.1 h1
  filter_upwards [(φ.continuousAt hy).eventually h2, φ.open_source.mem_nhds hy] with x h3 hx
  rw [readV_apply hx] at h3
  rw [← hs.dci_dc hx (V x), h3, map_zero]

/-- If `df(V) = 0` near `y` and `f` is not constant near `y`, then `V = 0` near `y`. -/
theorem IsHolField.zero_of_pair (h : IsHolField X V) {f : X.S → ℂ} {y : X.S}
    (hf : P1uaHolAt X f y) (hc : ¬ LocConst f y) (h0 : ∀ᶠ x in 𝓝 y, dC f x (V x) = 0) :
    ∀ᶠ x in 𝓝 y, V x = 0 := by
  obtain ⟨φ, hφ, hy, ha⟩ := id hf
  have hs := (holChart_of X hφ).smoothChart
  have h1 := (hol_const_or_locInj hf).resolve_left hc
  refine h.eventually_zero (Eventually.frequently ?_)
  rcases ha.deriv.eventually_eq_zero_or_eventually_ne_zero with h2 | h2
  · -- the derivative is zero near `y`: `f` is locally injective off `y`, so `f` is not constant
    exfalso
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and ha.eventually_analyticAt)
    refine hc ?_
    have h3 : ∀ z ∈ Metric.ball (φ y) r, f (φ.symm z) = f (φ.symm (φ y)) := fun z hz =>
      (convex_ball (φ y) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
        (f := fun z => f (φ.symm z))
        (fun w hw => (hb w hw).2.differentiableAt.differentiableWithinAt)
        (fun w hw => by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]
          ext
          simpa using (hb w hw).1) hz (Metric.mem_ball_self hr)
    filter_upwards [(φ.continuousAt hy).eventually (Metric.ball_mem_nhds _ hr),
      φ.open_source.mem_nhds hy] with x hx hxs
    have := h3 _ hx
    rwa [φ.left_inv hxs, φ.left_inv hy] at this
  · filter_upwards [(tendsto_punctured hy).eventually h2, mem_nhdsWithin_of_mem_nhds h0,
      mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hy),
      mem_nhdsWithin_of_mem_nhds hf.eventually] with x h3 h4 hx h5
    rw [dC_holo hφ hx h5] at h4
    have h6 := (mul_eq_zero.1 h4).resolve_left h3
    rw [readV_apply hx] at h6
    rw [← hs.dci_dc hx (V x), h6, map_zero]

/-- **The identity theorem** for holomorphic vector fields. -/
theorem IsHolField.eq_zero_of_eventually (h : IsHolField X V) {p x₀ : X.S}
    (hx₀ : x₀ ∈ connectedComponent p) (h0 : ∀ᶠ x in 𝓝 x₀, V x = 0) :
    ∀ y ∈ connectedComponent p, V y = 0 := fun y hy =>
  (component_induction (P := fun y => ∀ᶠ x in 𝓝 y, V x = 0) hx₀ h0
    (fun y _ h => eventually_eventually_nhds.2 h)
    (fun y _ hf => by
      by_contra hcon
      have h1 : ¬ ∃ᶠ x in 𝓝[≠] y, V x = 0 := fun h' => hcon (h.eventually_zero h')
      rw [not_frequently, eventually_nhdsWithin_iff] at h1
      obtain ⟨z, hz, hz'⟩ := (hf.and_eventually (eventually_eventually_nhds.2 h1)).exists
      have h2 : ∀ᶠ w in 𝓝[≠] z, V w = 0 := mem_nhdsWithin_of_mem_nhds hz
      by_cases hzy : z = y
      · subst hzy
        exact hcon (h.eventually_zero h2.frequently)
      · exact hz'.self_of_nhds hzy hz.self_of_nhds) y hy).self_of_nhds

lemma dC_add_const {f g : X.S → ℂ} {x : X.S} {c : ℂ} (h : ∀ᶠ w in 𝓝 x, g w = f w + c)
    (hf : P1uaHolAt X f x) (v : E2) : dC g x v = dC f x v := by
  obtain ⟨φ, hφ, hx, -⟩ := id hf
  have hg : P1uaHolAt X g x := (hf.add (P1uaHolAt.const c x)).congr
    (h.mono fun w hw => hw.symm)
  have h1 := dC_holo hφ hx hf (fun _ => v)
  have h2 := dC_holo hφ hx hg (fun _ => v)
  rw [h1, h2]
  congr 1
  have e : (fun z => g (φ.symm z)) =ᶠ[𝓝 (φ x)] fun z => f (φ.symm z) + c := p1ua_comp_symm hx h
  rw [e.deriv_eq, deriv_add_const]

/-! ## 2. Components with a holomorphic form -/

/-- **A holomorphic form pairs to a constant**; so `V = 0` if `V` or the form has a zero. -/
theorem IsHolField.zero_of_form (h : IsHolField X V) {p : X.S} {P : X.S → X.S → ℂ}
    (hP : LocalForm X p P) (hne : ∀ y ∈ connectedComponent p, ¬ LocConst (P y) y)
    {z₀ : X.S} (hz₀ : z₀ ∈ connectedComponent p) (hz : V z₀ = 0 ∨ ¬ LocInj (P z₀) z₀) :
    ∀ y ∈ connectedComponent p, V y = 0 := by
  have hev : ∀ y ∈ connectedComponent p, ∀ᶠ x in 𝓝 y, dC (P y) x (V x) = dC (P x) x (V x) := by
    intro y hy
    have hyc : connectedComponent p ∈ 𝓝 y := by
      have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
      exact isOpen_connectedComponent.mem_nhds hy
    filter_upwards [hP.co y hy, hyc] with x ⟨c, hc⟩ hx
    exact dC_add_const hc (hP.hol x hx) _
  have hhol : ∀ y ∈ connectedComponent p, P1uaHolAt X (fun x => dC (P x) x (V x)) y :=
    fun y hy => (holPair h (hP.hol y hy)).congr (hev y hy)
  have hconst := hol_const_on_component hhol
  have h0 : dC (P z₀) z₀ (V z₀) = 0 := by
    rcases hz with hz | hz
    · rw [hz, map_zero]
    · obtain ⟨φ, hφ, hx, ha⟩ := id (hP.hol z₀ hz₀)
      rw [dC_holo hφ hx (hP.hol z₀ hz₀)]
      have : deriv (fun z => P z₀ (φ.symm z)) (φ z₀) = 0 := by
        by_contra hd
        exact hz (locInj_of_deriv hx ha hd)
      rw [this, zero_mul]
  have hall : ∀ y ∈ connectedComponent p, dC (P y) y (V y) = 0 := fun y hy => by
    rw [hconst y hy, ← hconst z₀ hz₀, h0]
  refine h.eq_zero_of_eventually hz₀ (h.zero_of_pair (hP.hol z₀ hz₀) (hne z₀ hz₀) ?_)
  have hyc : connectedComponent p ∈ 𝓝 z₀ := by
    have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
    exact isOpen_connectedComponent.mem_nhds hz₀
  filter_upwards [hev z₀ hz₀, hyc] with x h1 hx
  rw [h1, hall x hx]

/-! ## 3. Spheres with three zeros -/

/-- **A holomorphic vector field on a sphere with three zeros is zero.** -/
theorem IsHolField.zero_of_sphere (h : IsHolField X V) {p : X.S}
    (hsc : SimplyConnectedSpace (connectedComponent p)) (hVp : V p = 0) {a b : X.S}
    (ha : a ∈ connectedComponent p) (hb : b ∈ connectedComponent p) (hap : a ≠ p) (hbp : b ≠ p)
    (hab : a ≠ b) (hVa : V a = 0) (hVb : V b = 0) : ∀ y ∈ connectedComponent p, V y = 0 := by
  classical
  obtain ⟨φ, hφ, hp, hp0⟩ := p1so_exists_holChart X p
  obtain ⟨u₁, h₁⟩ := p1ua_main m X p φ hφ hp hp0 1
  obtain ⟨u₂, h₂⟩ := p1ua_main m X p φ hφ hp hp0 I
  obtain ⟨f, c, G, hc, hf, hG, hfp⟩ := p1ut_mero hφ hp hp0 (p1so_genus_sc _) h₁ h₂
  have hinj := p1ut_map_inj hφ hp hp0 hc hf hG hfp
  have hfinj : ∀ x ∈ connectedComponent p, ∀ y ∈ connectedComponent p, x ≠ p → y ≠ p →
      f x = f y → x = y := fun x hx y hy hxp hyp hxy => hinj hx hy (by
    rw [p1utMap, p1utMap, if_pos ⟨hx, hxp⟩, if_pos ⟨hy, hyp⟩, hxy])
  -- the reading of `V` near `p`
  set r := readV φ V with hr
  have hra : AnalyticAt ℂ r 0 := hp0 ▸ h.analytic hφ hp
  have hr0 : r 0 = 0 := by
    have := readV_apply (V := V) hp
    rw [hVp, hp0] at this
    exact this.trans (dc φ p).map_zero
  obtain ⟨r₁, hr₁, hr₁e⟩ : ∃ r₁, AnalyticAt ℂ r₁ 0 ∧ ∀ᶠ z in 𝓝 0, r z = z * r₁ z := by
    obtain ⟨q, hq⟩ := hra
    refine ⟨dslope r 0, ⟨_, hq.has_fpower_series_dslope_fslope⟩, Eventually.of_forall fun z => ?_⟩
    have := sub_smul_dslope r 0 z
    rw [hr0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  obtain ⟨r₂, hr₂, hr₂e⟩ : ∃ r₂, AnalyticAt ℂ r₂ 0 ∧ ∀ᶠ z in 𝓝 0, r₁ z = r₁ 0 + z * r₂ z := by
    obtain ⟨q, hq⟩ := hr₁
    refine ⟨dslope r₁ 0, ⟨_, hq.has_fpower_series_dslope_fslope⟩, Eventually.of_forall fun z => ?_⟩
    have := sub_smul_dslope r₁ 0 z
    rw [sub_zero, smul_eq_mul] at this
    rw [this]; ring
  set κ := r₁ 0
  let R : X.S → ℂ := fun x => -c * r₂ (φ x) + dC G x (V x) + κ * G x
  have hRp : P1uaHolAt X R p := by
    refine P1uaHolAt.add (P1uaHolAt.add (P1uaHolAt.mul (P1uaHolAt.const _ _) ?_) (holPair h hG))
      (P1uaHolAt.mul (P1uaHolAt.const _ _) hG)
    refine ⟨φ, hφ, hp, ?_⟩
    rw [hp0]
    refine hr₂.congr ?_
    filter_upwards [φ.open_target.mem_nhds (hp0 ▸ φ.map_source hp)] with z hz
    rw [φ.right_inv hz]
  let H : X.S → ℂ := fun x => if x = p then R p else dC f x (V x) + κ * f x
  have hHR : H =ᶠ[𝓝 p] R := by
    have h0 : Tendsto φ (𝓝 p) (𝓝 0) := by
      have := φ.continuousAt hp
      rwa [ContinuousAt, hp0] at this
    have hco : connectedComponent p ∈ 𝓝 p := by
      have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
      exact isOpen_connectedComponent.mem_nhds mem_connectedComponent
    filter_upwards [h0.eventually hr₁e, h0.eventually hr₂e, hG.eventually, hco,
      φ.open_source.mem_nhds hp, eventually_eventually_nhds.2 (eventually_nhdsWithin_iff.1 hfp)]
      with x e1 e2 e3 hx hxs e4
    by_cases hxp : x = p
    · simp only [H, hxp, if_pos]
    · have hφx : φ x ≠ 0 := fun h' => hxp (φ.injOn hxs hp (h'.trans hp0.symm))
      have e5 := e4.self_of_nhds hxp
      have e6 : ∀ᶠ w in 𝓝 x, f w = c / φ w + G w := by
        filter_upwards [e4, isOpen_ne.mem_nhds hxp] with w hw hw' using hw hw'
      have d1 : deriv (fun z => f (φ.symm z)) (φ x) =
          -c / (φ x) ^ 2 + deriv (fun z => G (φ.symm z)) (φ x) := by
        have e7 : (fun z => f (φ.symm z)) =ᶠ[𝓝 (φ x)] fun z => c / z + G (φ.symm z) := by
          filter_upwards [p1ua_comp_symm hxs e6, φ.open_target.mem_nhds (φ.map_source hxs)]
            with z hz hzt
          rw [hz, φ.right_inv hzt]
        have e8 : HasDerivAt (fun z : ℂ => c / z) (-c / (φ x) ^ 2) (φ x) := by
          have := (hasDerivAt_inv hφx).const_mul c
          simp only [div_eq_mul_inv]
          exact this.congr_deriv (by ring)
        rw [e7.deriv_eq]
        exact (e8.add (e3.read hφ hxs).differentiableAt.hasDerivAt).deriv
      simp only [H, hxp, if_false, R]
      rw [dC_holo hφ hxs (hf x hx hxp), dC_holo hφ hxs e3, d1, e5, ← hr, e1, e2]
      field_simp
      ring
  have hHol : ∀ y ∈ connectedComponent p, P1uaHolAt X H y := by
    intro y hy
    by_cases hyp : y = p
    · rw [hyp]; exact hRp.congr hHR.symm
    · refine ((holPair h (hf y hy hyp)).add ((P1uaHolAt.const κ y).mul (hf y hy hyp))).congr ?_
      filter_upwards [isOpen_ne.mem_nhds hyp] with x hx
      exact (if_neg hx).symm
  have hconst := hol_const_on_component hHol
  have hHa : H a = κ * f a := by simp only [H, if_neg hap, hVa, map_zero, zero_add]
  have hHb : H b = κ * f b := by simp only [H, if_neg hbp, hVb, map_zero, zero_add]
  have hκ : κ = 0 := by
    by_contra hκ
    have : κ * f a = κ * f b := by rw [← hHa, ← hHb, hconst a ha, hconst b hb]
    exact hab (hfinj a ha b hb hap hbp (mul_left_cancel₀ hκ this))
  have hco : connectedComponent p ∈ 𝓝 a := by
    have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
    exact isOpen_connectedComponent.mem_nhds ha
  have hLI : LocInj f a := ⟨connectedComponent p ∩ {p}ᶜ, inter_mem hco (isOpen_ne.mem_nhds hap),
    fun x hx y hy hxy => hfinj x hx.1 y hy.1 hx.2 hy.2 hxy⟩
  refine h.eq_zero_of_eventually ha (h.zero_of_pair (hf a ha hap) hLI.not_locConst ?_)
  filter_upwards [hco, isOpen_ne.mem_nhds hap] with x hx hxp
  have h1 : H x = 0 := by rw [hconst x hx, ← hconst a ha, hHa, hκ, zero_mul]
  simpa only [H, if_neg hxp, hκ, zero_mul, add_zero] using h1

/-! ## 4. The theorem -/

/-- **On a surface with stable components a holomorphic vector field which vanishes at the marked and
the nodal points is zero.** -/
theorem holomorphic_field_eq_zero {P : Set X.S} (hPf : P.Finite) (hst : HasStableComponents X P)
    (h : IsHolField X V) (h0 : ∀ x ∈ P ∪ nodalPts X, V x = 0) : V = 0 := by
  have hfin : (P ∪ X.nodalPts).Finite := hPf.union (finite_nodalPts X)
  funext p
  have key : ∀ y ∈ connectedComponent p, V y = 0 := by
    rcases form_or_sphere X p with ⟨Q, hQ, hne⟩ | ⟨g, hg⟩
    · obtain ⟨z₀, hz₀, hz⟩ : ∃ z₀ ∈ connectedComponent p, V z₀ = 0 ∨ ¬ LocInj (Q z₀) z₀ := by
        by_contra hcon
        push Not at hcon
        refine hst p (Or.inr ⟨comm_of_no_zeros hQ fun y hy => (hcon y hy).2, ?_⟩)
        exact eq_empty_iff_forall_notMem.2 fun x hx => (hcon x hx.2).1 (h0 x hx.1)
      exact h.zero_of_form hQ hne hz₀ hz
    · have hsc := simplyConnected_of_par hg
      have h3 : 2 < ((P ∪ X.nodalPts) ∩ connectedComponent p).ncard := by
        by_contra hcon
        exact hst p (Or.inl ⟨hsc, not_lt.1 hcon⟩)
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
        (two_lt_ncard_iff (hfin.subset inter_subset_left)).1 h3
      have hCa : connectedComponent p = connectedComponent a := connectedComponent_eq ha.2
      intro y hy
      refine h.zero_of_sphere (p := a) (a := b) (b := c) ?_ (h0 a ha.1) (hCa ▸ hb.2) (hCa ▸ hc.2)
        hab.symm hac.symm hbc (h0 b hb.1) (h0 c hc.1) y (hCa ▸ hy)
      rw [← hCa]; exact hsc
  exact key p mem_connectedComponent

/-- **`∂̄` is injective on `Γ₀`**, for every complex structure `k` on the surface. -/
theorem gamma0_isDbar_injective {P : Set X.S} (hPf : P.Finite) (hst : HasStableComponents X P)
    (k : AlmostComplexStructure E2 X.S) {V : X.S → E2} (hV : V ∈ Gamma0 (P ∪ nodalPts X))
    (h : IsDbar k V (0 : Omega01 k).val) : V = 0 :=
  holomorphic_field_eq_zero (X := withJ X k) (P := P) hPf hst ⟨hV.1, h⟩ hV.2

end GWMemoir.General
