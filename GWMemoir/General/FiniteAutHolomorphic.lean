import GWMemoir.P1UnA8
import GWMemoir.General.UnorderedMarkedPoints

/-!
# Holomorphic functions on a component, and holomorphic self-maps

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Definitions 1.2, 1.3 (p. 3): the automorphisms of a noded Riemann surface.  The first of
the files on the finiteness of the automorphism group of a stable noded surface.

* `iso_holChart`: a holomorphic chart composed with an automorphism is a holomorphic chart;
  **`iso_comp_hol`**: holomorphic functions pull back to holomorphic functions.
* `IsHolSelfMap X f`: a continuous injective map `S → S` which pulls back holomorphic functions to
  holomorphic functions; `isHolSelfMap_iso`.
* `component_induction`: a property which is open and closed on a component.
* `hol_const_or_locInj`: a holomorphic function is constant near `y`, or locally injective at the
  points near `y` other than `y`.
* **`hol_const_on_component`**: a function which is holomorphic at all points of a component is
  constant there (maximum principle).
* **`holSelfMap_eqOn`**: the identity theorem for holomorphic self-maps.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter
open Complex (I)

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. Automorphisms and holomorphic functions -/

/-- **A holomorphic chart composed with an automorphism is a holomorphic chart.** -/
theorem iso_holChart (f : X.Iso X) {ψ : OpenPartialHomeomorph X.S ℂ} (hψ : P1soHolChart X ψ) :
    P1soHolChart X (f.φ.toHomeomorph.toOpenPartialHomeomorph.trans ψ) := by
  have hsrc : ∀ y, y ∈ (f.φ.toHomeomorph.toOpenPartialHomeomorph.trans ψ).source ↔
      f.φ y ∈ ψ.source := fun y => by
    rw [OpenPartialHomeomorph.trans_source]
    simp
  have htgt : ∀ z, z ∈ (f.φ.toHomeomorph.toOpenPartialHomeomorph.trans ψ).target ↔
      z ∈ ψ.target := fun z => by
    rw [OpenPartialHomeomorph.trans_target]
    simp
  refine ⟨fun y hy => ?_, fun z hz => ?_, fun y hy v => ?_⟩
  · exact (hψ.smooth _ ((hsrc y).1 hy)).comp y (f.φ.contMDiff y)
  · exact (f.φ.symm.contMDiff _).comp z (hψ.smooth_symm z ((htgt z).1 hz))
  · have hy' := (hsrc y).1 hy
    have hc : ∀ w : E2, X.areaMD (f.φ.toHomeomorph.toOpenPartialHomeomorph.trans ψ) y w =
        X.areaMD ψ (f.φ y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ y : E2 →L[ℝ] E2) w) := fun w => by
      have h1 := mfderiv_comp y (hψ.mdiff hy') (f.φ.contMDiff.mdifferentiable (by simp) y)
      exact congrArg (fun T : E2 →L[ℝ] ℂ => T w) h1
    have hj : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ y : E2 →L[ℝ] E2) (X.j.J y v) =
        X.j.J (f.φ y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ y : E2 →L[ℝ] E2) v) :=
      congrArg (fun T : E2 →L[ℝ] E2 => T v) (f.holo y)
    rw [hc, hc, hj]
    exact hψ.holo _ hy' _

/-- **Holomorphic functions pull back to holomorphic functions.** -/
theorem iso_comp_hol (f : X.Iso X) {h : X.S → ℂ} {y : X.S} (hh : P1uaHolAt X h (f.φ y)) :
    P1uaHolAt X (fun x => h (f.φ x)) y := by
  obtain ⟨ψ, hψ, hy, ha⟩ := hh
  refine ⟨_, iso_holChart f hψ, by rw [OpenPartialHomeomorph.trans_source]; simpa using hy, ?_⟩
  refine ha.congr (Eventually.of_forall fun z => ?_)
  change h (ψ.symm z) = h (f.φ (f.φ.symm (ψ.symm z)))
  rw [f.φ.apply_symm_apply]

/-- A continuous injective map `S → S` which pulls back holomorphic functions to holomorphic
functions. -/
structure IsHolSelfMap (X : NodalSurface m) (f : X.S → X.S) : Prop where
  cont : Continuous f
  inj : Injective f
  hol : ∀ (h : X.S → ℂ) (y : X.S), P1uaHolAt X h (f y) → P1uaHolAt X (fun x => h (f x)) y

theorem isHolSelfMap_iso (f : X.Iso X) : IsHolSelfMap X f.φ :=
  ⟨f.φ.continuous, f.φ.injective, fun _ _ => iso_comp_hol f⟩

theorem isHolSelfMap_id : IsHolSelfMap X id := ⟨continuous_id, injective_id, fun _ _ h => h⟩

/-! ## 2. Local behaviour of holomorphic functions -/

/-- No point of `S` is isolated. -/
instance neBot_punctured (y : X.S) : (𝓝[≠] y).NeBot := by
  obtain ⟨φ, -, hy, -⟩ := p1so_exists_holChart X y
  refine neBot_iff.2 fun h0 => ?_
  have h1 : IsOpen ({y} : Set X.S) := (isOpen_singleton_iff_punctured_nhds y).2 h0
  have h2 := φ.isOpen_image_of_subset_source h1 (singleton_subset_iff.2 hy)
  rw [image_singleton] at h2
  exact not_isOpen_singleton _ h2

/-- **Open and closed properties on a component.** -/
theorem component_induction {p : X.S} {P : X.S → Prop} {x₀ : X.S}
    (hx₀ : x₀ ∈ connectedComponent p) (h0 : P x₀)
    (ho : ∀ y ∈ connectedComponent p, P y → ∀ᶠ z in 𝓝 y, P z)
    (hc : ∀ y ∈ connectedComponent p, (∃ᶠ z in 𝓝 y, P z) → P y) :
    ∀ y ∈ connectedComponent p, P y := by
  have h1 : connectedComponent p ⊆ interior {y | P y} := by
    refine isPreconnected_connectedComponent.subset_of_closure_inter_subset isOpen_interior
      ⟨x₀, hx₀, mem_interior_iff_mem_nhds.2 (ho x₀ hx₀ h0)⟩ fun y hy => ?_
    refine mem_interior_iff_mem_nhds.2 (ho y hy.2 (hc y hy.2 ?_))
    exact (mem_closure_iff_frequently.1 hy.1).mono fun z hz => interior_subset hz
  exact fun y hy => interior_subset (h1 hy)

/-- `f` is injective near `y`. -/
def LocInj (f : X.S → ℂ) (y : X.S) : Prop := ∃ U ∈ 𝓝 y, InjOn f U

/-- `f` is constant near `y`. -/
def LocConst (f : X.S → ℂ) (y : X.S) : Prop := ∀ᶠ x in 𝓝 y, f x = f y

theorem LocInj.not_locConst {f : X.S → ℂ} {y : X.S} (h : LocInj f y) : ¬ LocConst f y := by
  obtain ⟨U, hU, hi⟩ := h
  intro hc
  have h1 : ∀ᶠ x in 𝓝[≠] y, False := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU, mem_nhdsWithin_of_mem_nhds hc,
      self_mem_nhdsWithin] with x a b c
    exact c (hi a (mem_of_mem_nhds hU) b)
  exact (neBot_punctured y).ne (eventually_false_iff_eq_bot.1 h1)

theorem LocInj.congr_add {f g : X.S → ℂ} {y : X.S} (h : LocInj f y) {c : ℂ}
    (hg : ∀ᶠ x in 𝓝 y, g x = f x + c) : LocInj g y := by
  obtain ⟨U, hU, hi⟩ := h
  refine ⟨_, inter_mem hU hg, fun a ha b hb hab => hi ha.1 hb.1 ?_⟩
  rw [show g a = f a + c from ha.2, show g b = f b + c from hb.2] at hab
  exact add_right_cancel hab

theorem LocInj.eventually {f : X.S → ℂ} {y : X.S} (h : LocInj f y) : ∀ᶠ z in 𝓝 y, LocInj f z := by
  obtain ⟨U, hU, hi⟩ := h
  filter_upwards [eventually_mem_nhds_iff.2 hU] with z hz
  exact ⟨U, hz, hi⟩

theorem LocConst.eventually {f : X.S → ℂ} {y : X.S} (h : LocConst f y) :
    ∀ᶠ z in 𝓝 y, LocConst f z := by
  filter_upwards [eventually_eventually_nhds.2 h] with z hz
  have h1 : f z = f y := hz.self_of_nhds
  filter_upwards [hz] with x hx
  rw [hx, h1]

theorem LocConst.congr_add {f g : X.S → ℂ} {y : X.S} (h : LocConst f y) {c : ℂ}
    (hg : ∀ᶠ x in 𝓝 y, g x = f x + c) : LocConst g y := by
  have h1 := hg.self_of_nhds
  filter_upwards [h, hg] with x a b
  rw [b, a, h1]

lemma tendsto_punctured {φ : OpenPartialHomeomorph X.S ℂ} {y : X.S} (hy : y ∈ φ.source) :
    Tendsto φ (𝓝[≠] y) (𝓝[≠] (φ y)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(φ.continuousAt hy).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hy), self_mem_nhdsWithin]
    with x hx hne h
  exact hne (φ.injOn hx hy h)

/-- A holomorphic function whose reading has a non-zero derivative is locally injective. -/
theorem locInj_of_deriv {f : X.S → ℂ} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S}
    (hx : x ∈ φ.source) (ha : AnalyticAt ℂ (fun z => f (φ.symm z)) (φ x))
    (hd : deriv (fun z => f (φ.symm z)) (φ x) ≠ 0) : LocInj f x := by
  have h1 := ha.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  have h2 := h1.eventually_left_inverse
  refine ⟨_, inter_mem (φ.open_source.mem_nhds hx) ((φ.continuousAt hx).eventually h2), ?_⟩
  rintro a ⟨ha1, ha2⟩ b ⟨hb1, hb2⟩ hab
  refine φ.injOn ha1 hb1 ?_
  rw [← show _ = φ a from ha2, ← show _ = φ b from hb2, φ.left_inv ha1, φ.left_inv hb1, hab]

/-- **A holomorphic function is constant near `y`, or locally injective at the points near `y`
other than `y`.** -/
theorem hol_const_or_locInj {f : X.S → ℂ} {y : X.S} (hf : P1uaHolAt X f y) :
    LocConst f y ∨ ∀ᶠ x in 𝓝[≠] y, LocInj f x := by
  obtain ⟨φ, hφ, hy, ha⟩ := hf
  rcases ha.deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    have h1 : ∀ᶠ z in 𝓝 (φ y), f (φ.symm z) = f (φ.symm (φ y)) := by
      obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h.and ha.eventually_analyticAt)
      filter_upwards [Metric.ball_mem_nhds _ hr] with z hz
      exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
        (fun w hw => (hb w hw).2.differentiableAt.differentiableWithinAt) (fun w hw => (hb w hw).1)
        hz (Metric.mem_ball_self hr)
    filter_upwards [φ.open_source.mem_nhds hy, (φ.continuousAt hy).eventually h1] with x hx hx1
    rwa [φ.left_inv hx, φ.left_inv hy] at hx1
  · right
    filter_upwards [(tendsto_punctured hy).eventually h,
      mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hy),
      mem_nhdsWithin_of_mem_nhds ((φ.continuousAt hy).eventually ha.eventually_analyticAt)]
      with x h1 h2 h3
    exact locInj_of_deriv h2 h3 h1

/-- A holomorphic function which is constant near points arbitrarily close to `y` is constant near
`y`. -/
theorem locConst_of_frequently {f : X.S → ℂ} {y : X.S} (hf : P1uaHolAt X f y)
    (h : ∃ᶠ z in 𝓝 y, LocConst f z) : LocConst f y := by
  rcases hol_const_or_locInj hf with h1 | h1
  · exact h1
  · obtain ⟨z, hz, hz'⟩ := (h.and_eventually (eventually_nhdsWithin_iff.1 h1)).exists
    by_cases hzy : z = y
    · exact hzy ▸ hz
    · exact absurd hz (hz' hzy).not_locConst

/-! ## 3. Holomorphic functions on a component -/

/-- At a local maximum of the modulus a holomorphic function is constant. -/
theorem locConst_of_isLocalMax {f : X.S → ℂ} {y : X.S} (hf : P1uaHolAt X f y)
    (h : ∀ᶠ x in 𝓝 y, ‖f x‖ ≤ ‖f y‖) : LocConst f y := by
  obtain ⟨φ, hφ, hy, ha⟩ := hf
  have h1 : ∀ᶠ z in 𝓝 (φ y), f (φ.symm z) = f (φ.symm (φ y)) := by
    refine Complex.eventually_eq_of_isLocalMax_norm (f := fun z => f (φ.symm z))
      (ha.eventually_analyticAt.mono fun z hz => hz.differentiableAt) ?_
    have := φ.continuousAt_symm (φ.map_source hy)
    rw [ContinuousAt, φ.left_inv hy] at this
    filter_upwards [this.eventually h] with z hz
    simpa only [comp_apply, φ.left_inv hy] using hz
  filter_upwards [φ.open_source.mem_nhds hy, (φ.continuousAt hy).eventually h1] with x hx hx1
  rwa [φ.left_inv hx, φ.left_inv hy] at hx1

/-- **A function which is holomorphic at all points of a component is constant there.** -/
theorem hol_const_on_component {f : X.S → ℂ} {p : X.S}
    (hf : ∀ y ∈ connectedComponent p, P1uaHolAt X f y) :
    ∀ y ∈ connectedComponent p, f y = f p := by
  have hC : IsCompact (connectedComponent p) := isClosed_connectedComponent.isCompact
  have hcont : ContinuousOn f (connectedComponent p) := fun y hy =>
    (hf y hy).continuousAt.continuousWithinAt
  obtain ⟨y₀, hy₀, hmax⟩ := hC.exists_isMaxOn ⟨p, mem_connectedComponent⟩ hcont.norm
  have hCo := p1ut_isOpen_comp X p
  have key := component_induction (P := fun y => f y = f y₀) hy₀ rfl
    (fun y hy h => by
      have h1 : LocConst f y := locConst_of_isLocalMax (hf y hy) (by
        filter_upwards [hCo.mem_nhds hy] with x hx
        rw [h]; exact hmax hx)
      filter_upwards [h1] with x hx
      rw [hx, h])
    (fun y hy h => by
      have h1 := (hf y hy).continuousAt
      exact (isClosed_singleton (x := f y₀)).mem_of_frequently_of_tendsto h h1)
  exact fun y hy => (key y hy).trans (key p mem_connectedComponent).symm

/-! ## 4. The identity theorem for self-maps -/

/-- **The identity theorem**: two holomorphic self-maps which agree near a point of a component
agree on the component. -/
theorem holSelfMap_eqOn {f g : X.S → X.S} (hf : IsHolSelfMap X f) (hg : IsHolSelfMap X g)
    {p x₀ : X.S} (hx₀ : x₀ ∈ connectedComponent p) (h0 : ∀ᶠ x in 𝓝 x₀, f x = g x) :
    ∀ y ∈ connectedComponent p, f y = g y := by
  have key := component_induction (P := fun y => ∀ᶠ x in 𝓝 y, f x = g x) hx₀ h0
    (fun y _ h => eventually_eventually_nhds.2 h)
    (fun y _ h => by
      have hy : f y = g y := (isClosed_eq hf.cont hg.cont).mem_of_frequently_of_tendsto
        (h.mono fun z hz => hz.self_of_nhds) tendsto_id
      obtain ⟨ψ, hψ, hyψ, -⟩ := p1so_exists_holChart X (f y)
      have h1 : P1uaHolAt X (fun x => ψ (f x) - ψ (g x)) y :=
        (hf.hol _ _ (p1ua_hol_chart hψ hyψ)).sub (hg.hol _ _ (p1ua_hol_chart hψ (hy ▸ hyψ)))
      have h2 : LocConst (fun x => ψ (f x) - ψ (g x)) y := by
        refine locConst_of_frequently h1 (h.mono fun z hz => ?_)
        have hz0 := hz.self_of_nhds
        filter_upwards [hz] with x hx
        rw [hx, hz0]; simp
      filter_upwards [h2, hf.cont.continuousAt.eventually (ψ.open_source.mem_nhds hyψ),
        hg.cont.continuousAt.eventually (ψ.open_source.mem_nhds (hy ▸ hyψ))] with x a b c
      refine ψ.injOn b c ?_
      rw [hy, sub_self] at a
      exact sub_eq_zero.1 a)
  exact fun y hy => (key y hy).self_of_nhds

end GWMemoir.General
