import GWMemoir.General.FiniteAutHolomorphic

/-!
# A holomorphic 1-form on every component which is not a sphere

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Definitions 1.2, 1.3 (p. 3).

A holomorphic `1`-form `α` on a component `C` is given by its local primitives: functions `P_y`,
`y ∈ C`, holomorphic near `y`, such that `P_y - P_z` is constant near `z` for `z` near `y`; then
`α = dP_y` near `y`.  If `u₁`, `u₂` are the harmonic functions on `C \ {p}` with the singularities
`Re(1/z)` and `Re(i/z)` at `p`, and `H_y`, `H'_y` are local holomorphic functions with these real
parts, then `i H_y - H'_y` is such a family: the poles at `p` cancel.  If its form vanishes,
`u₁ - i u₂` is a meromorphic function on `C` with one simple pole, and `C` is a sphere.

* `LocalForm X p P`: the local primitives of a holomorphic form on the component of `p`;
  `LocalForm.dichotomy`: the form is zero, or it does not vanish near any point.
* `LocalForm.sub_const`: two of the primitives differ by a constant on a connected set on which both
  are primitives.
* **`form_or_sphere`**: on a component there is a holomorphic form which does not vanish near any
  point, or the component is a standard sphere.
* **`eqOn_id_of_three_fixed`**: on a component which is a standard sphere an automorphism with
  three fixed points is the identity.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter
open Complex (I)

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m} {p : X.S}

/-! ## 1. Holomorphic forms by their local primitives -/

/-- `P_y` is a primitive near `z`: it differs from `P_z` by a constant near `z`. -/
def IsPrimAt (P : X.S → X.S → ℂ) (y z : X.S) : Prop := ∃ c, ∀ᶠ w in 𝓝 z, P y w = P z w + c

/-- **The local primitives `P_y` of a holomorphic `1`-form** on the component of `p`. -/
structure LocalForm (X : NodalSurface m) (p : X.S) (P : X.S → X.S → ℂ) : Prop where
  hol : ∀ y ∈ connectedComponent p, P1uaHolAt X (P y) y
  co : ∀ y ∈ connectedComponent p, ∀ᶠ z in 𝓝 y, IsPrimAt P y z

variable {P : X.S → X.S → ℂ}

theorem IsPrimAt.hol (hP : LocalForm X p P) {y z : X.S} (hz : z ∈ connectedComponent p)
    (h : IsPrimAt P y z) : P1uaHolAt X (P y) z := by
  obtain ⟨c, hc⟩ := h
  refine ((hP.hol z hz).add (P1uaHolAt.const c z)).congr ?_
  filter_upwards [hc] with w hw using hw.symm

theorem IsPrimAt.symm {y z : X.S} (h : IsPrimAt P y z) :
    ∃ c, ∀ᶠ w in 𝓝 z, P z w = P y w + c := by
  obtain ⟨c, hc⟩ := h
  refine ⟨-c, ?_⟩
  filter_upwards [hc] with w hw
  rw [hw]; ring

/-- **The form is zero, or it does not vanish near any point of the component.** -/
theorem LocalForm.dichotomy (hP : LocalForm X p P) :
    (∀ y ∈ connectedComponent p, LocConst (P y) y) ∨
      ∀ y ∈ connectedComponent p, ¬ LocConst (P y) y := by
  by_cases h : ∃ y ∈ connectedComponent p, LocConst (P y) y
  · obtain ⟨y₀, hy₀, h0⟩ := h
    refine Or.inl (component_induction hy₀ h0 (fun y hy h => ?_) (fun y hy h => ?_))
    · filter_upwards [h.eventually, hP.co y hy] with z h1 h2
      obtain ⟨c, hc⟩ := h2.symm
      exact h1.congr_add hc
    · refine locConst_of_frequently (hP.hol y hy) ((h.and_eventually (hP.co y hy)).mono ?_)
      rintro z ⟨h1, c, hc⟩
      exact h1.congr_add hc
  · push Not at h
    exact Or.inr h

/-- A function which is locally constant on a preconnected set is constant on it. -/
theorem const_of_locally_const {D : Set X.S} (hD : IsPreconnected D) {g : X.S → ℂ}
    (h : ∀ z ∈ D, ∀ᶠ w in 𝓝 z, g w = g z) {z z' : X.S} (hz : z ∈ D) (hz' : z' ∈ D) :
    g z = g z' := by
  have := isPreconnected_iff_preconnectedSpace.1 hD
  have hl : IsLocallyConstant fun t : D => g t :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
      continuous_subtype_val.continuousAt.eventually (h t.1 t.2)
  exact hl.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (⟨z, hz⟩ : D))
    (mem_univ (⟨z', hz'⟩ : D))

/-- **Two primitives on a connected set differ by a constant.** -/
theorem IsPrimAt.sub_const {D : Set X.S} (hD : IsPreconnected D) {y y' : X.S}
    (h : ∀ z ∈ D, IsPrimAt P y z) (h' : ∀ z ∈ D, IsPrimAt P y' z) {z z' : X.S} (hz : z ∈ D)
    (hz' : z' ∈ D) : P y z - P y z' = P y' z - P y' z' := by
  have := const_of_locally_const hD (g := fun w => P y w - P y' w) (fun w hw => by
    obtain ⟨c, hc⟩ := h w hw
    obtain ⟨c', hc'⟩ := h' w hw
    have e1 := hc.self_of_nhds
    have e2 := hc'.self_of_nhds
    filter_upwards [hc, hc'] with v a b
    rw [a, b, e1, e2]; ring) hz hz'
  linear_combination this

/-! ## 2. The form of two dipoles -/

/-- The holomorphic functions with the real part `u` differ by constants. -/
theorem pot_co {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) (hp : p ∈ φ.source)
    (hp0 : φ p = 0) {c : ℂ} {u : X.S → ℝ} {H : X.S → X.S → ℂ} {G : X.S → ℂ}
    (h1 : ∀ y ∈ connectedComponent p, y ≠ p →
      P1uaHolAt X (H y) y ∧ ∀ᶠ x in 𝓝 y, u x = (H y x).re)
    (hG : P1uaHolAt X G p) (h2 : ∀ᶠ x in 𝓝[≠] p, u x = (H p x).re)
    (h3 : ∀ x, H p x = c / φ x + G x) :
    ∀ y ∈ connectedComponent p, ∀ᶠ z in 𝓝 y, IsPrimAt H y z := by
  have key : ∀ y ∈ connectedComponent p, ∀ᶠ z in 𝓝 y, z = y ∨ (z ≠ p ∧
      P1uaHolAt X (H y) z ∧ ∀ᶠ x in 𝓝 z, u x = (H y x).re) := by
    intro y hy
    rcases eq_or_ne y p with rfl | hne
    · have h4 := eventually_eventually_nhdsWithin.2 h2
      rw [eventually_nhdsWithin_iff] at h4
      filter_upwards [h4, φ.open_source.mem_nhds hp, hG.eventually] with z hz hzs hzG
      rcases eq_or_ne z y with h5 | h5
      · exact Or.inl h5
      · refine Or.inr ⟨h5, ?_, ?_⟩
        · have h6 : φ z ≠ 0 := fun h6 => h5 (φ.injOn hzs hp (h6.trans hp0.symm))
          exact ((p1ut_hol_div hφ hzs h6 c).add hzG).congr
            (Eventually.of_forall fun x => (h3 x).symm)
        · have h7 := hz h5
          rwa [isOpen_compl_singleton.nhdsWithin_eq h5] at h7
    · obtain ⟨h4, h5⟩ := h1 y hy hne
      filter_upwards [h4.eventually, eventually_eventually_nhds.2 h5, isOpen_ne.mem_nhds hne]
        with z a b c
      exact Or.inr ⟨c, a, b⟩
  intro y hy
  filter_upwards [key y hy, (p1ut_isOpen_comp X p).mem_nhds hy] with z hz hzC
  rcases hz with rfl | ⟨hzp, h4, h5⟩
  · exact ⟨0, Eventually.of_forall fun w => (add_zero _).symm⟩
  · obtain ⟨h6, h7⟩ := h1 z hzC hzp
    refine ⟨H y z - H z z, ?_⟩
    filter_upwards [p1ut_const_of_re (h4.sub h6) (by
      filter_upwards [h5, h7] with x a b
      rw [Complex.sub_re, ← a, ← b, sub_self])] with w hw
    linear_combination hw

/-- **A component carries a holomorphic `1`-form which does not vanish near any point, or it is a
standard sphere.** -/
theorem form_or_sphere (X : NodalSurface m) (p : X.S) :
    (∃ P, LocalForm X p P ∧ ∀ y ∈ connectedComponent p, ¬ LocConst (P y) y) ∨
      ∃ g, P1soPar X p g := by
  obtain ⟨φ, hφ, hp, hp0⟩ := p1so_exists_holChart X p
  obtain ⟨u₁, h₁⟩ := p1ua_main m X p φ hφ hp hp0 1
  obtain ⟨u₂, h₂⟩ := p1ua_main m X p φ hφ hp hp0 I
  obtain ⟨H, G, a1, aG, a2, a3⟩ := h₁.exists_loc
  obtain ⟨H', G', b1, bG, b2, b3⟩ := h₂.exists_loc
  have ha := pot_co hφ hp hp0 a1 aG a2 a3
  have hb := pot_co hφ hp hp0 b1 bG b2 b3
  have hP : LocalForm X p fun y w => I * H y w - H' y w := by
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rcases eq_or_ne y p with rfl | hne
      · refine (((P1uaHolAt.const I y).mul aG).sub bG).congr (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [a3, b3]; ring
      · exact ((P1uaHolAt.const I y).mul (a1 y hy hne).1).sub (b1 y hy hne).1
    · filter_upwards [ha y hy, hb y hy] with z ⟨c, hc⟩ ⟨c', hc'⟩
      refine ⟨I * c - c', ?_⟩
      filter_upwards [hc, hc'] with w e1 e2
      rw [e1, e2]; ring
  rcases hP.dichotomy with h0 | h0
  · right
    -- `f = u₁ - i u₂` is meromorphic
    have hf : ∀ y ∈ connectedComponent p, ∃ k : ℂ, ∀ᶠ x in 𝓝 y,
        ∀ (r s : ℝ), r = (H y x).re → s = (H' y x).re → (r : ℂ) - I * s = H y x + k := by
      intro y hy
      refine ⟨I * ((I * H y y - H' y y).re : ℂ), ?_⟩
      filter_upwards [h0 y hy] with x hx r s hr hs
      have h1 : H' y x = I * H y x - (I * H y y - H' y y) := by linear_combination -hx
      have h2 : s = -(H y x).im - (I * H y y - H' y y).re := by
        rw [hs, h1, Complex.sub_re, Complex.I_mul_re]
      rw [hr, h2]
      apply Complex.ext <;> simp
      ring
    obtain ⟨k, hk⟩ := hf p mem_connectedComponent
    refine p1ut_par_of_mero (c := 1) (f := fun x => (u₁ x : ℂ) - I * u₂ x)
      (G := fun x => G x + k) hφ hp hp0 one_ne_zero (fun y hy hne => ?_)
      (aG.add (P1uaHolAt.const k p)) ?_
    · obtain ⟨k', hk'⟩ := hf y hy
      refine ((a1 y hy hne).1.add (P1uaHolAt.const k' y)).congr ?_
      filter_upwards [hk', (a1 y hy hne).2, (b1 y hy hne).2] with x e1 e2 e3
      exact (e1 _ _ e2 e3).symm
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hk, a2, b2] with x e1 e2 e3
      rw [e1 _ _ e2 e3, a3]; ring
  · exact Or.inl ⟨_, hP, h0⟩

/-! ## 3. The sphere -/

/-- A component which is a standard sphere is simply connected. -/
theorem simplyConnected_of_par {g : S2 → X.S} (hg : P1soPar X p g) :
    SimplyConnectedSpace (connectedComponent p) := by
  have h1 : SimplyConnectedSpace S2 := p1so_simplyConnected
  have hb : Bijective (fun q : S2 => (⟨g q, hg.mem q⟩ : connectedComponent p)) :=
    ⟨fun a b h => hg.inj (congrArg Subtype.val h), fun y => by
      have h2 : y.1 ∈ range g := by rw [hg.range_eq]; exact y.2
      obtain ⟨q, hq⟩ := h2
      exact ⟨q, Subtype.ext hq⟩⟩
  have hc : Continuous (fun q : S2 => (⟨g q, hg.mem q⟩ : connectedComponent p)) :=
    hg.smooth.continuous.subtype_mk _
  exact (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb)
    hc).symm.toHomotopyEquiv.simplyConnectedSpace

/-- An automorphism which fixes a point maps the component of the point into itself. -/
theorem mapsTo_component {f : X.S → X.S} (hf : Continuous f) (h : f p ∈ connectedComponent p) :
    MapsTo f (connectedComponent p) (connectedComponent p) := by
  have h1 := hf.mapsTo_connectedComponent p
  rwa [← connectedComponent_eq h] at h1

/-- **On a simply connected component an automorphism with three fixed points is the identity**: the
component is a standard sphere, and a holomorphic diffeomorphism of the sphere with three fixed
points is the identity. -/
theorem eqOn_id_of_three_fixed (hsc : SimplyConnectedSpace (connectedComponent p)) (f : X.Iso X)
    (hfp : f.φ p = p) {a b : X.S} (ha : a ∈ connectedComponent p) (hb : b ∈ connectedComponent p)
    (hap : a ≠ p) (hbp : b ≠ p) (hab : a ≠ b) (hfa : f.φ a = a) (hfb : f.φ b = b) :
    ∀ y ∈ connectedComponent p, f.φ y = y := by
  obtain ⟨φ, hφ, hp, hp0⟩ := p1so_exists_holChart X p
  obtain ⟨u₁, h₁⟩ := p1ua_main m X p φ hφ hp hp0 1
  obtain ⟨u₂, h₂⟩ := p1ua_main m X p φ hφ hp hp0 I
  obtain ⟨h, c, G, hc, hh, hG, hhp⟩ := p1ut_mero hφ hp hp0 (p1so_genus_sc _) h₁ h₂
  set u := p1utMap X p h with hu
  have hol : P1soHol X u := p1ut_map_hol hφ hp hp0 hc hh hG hhp
  have hinj : InjOn u (connectedComponent p) := p1ut_map_inj hφ hp hp0 hc hh hG hhp
  obtain ⟨g, hg, hug⟩ := p1so_par_of_injOn hol p (p1ut_map_NC hφ hp hp0 hc hh hG hhp) hinj
  have hup : u p = pt 2 := p1ut_map_p
  have hgu : ∀ y ∈ connectedComponent p, g (u y) = y := fun y hy => hinj (hg.mem _) hy (hug _)
  have hfC : MapsTo f.φ (connectedComponent p) (connectedComponent p) :=
    mapsTo_component f.φ.continuous (by rw [hfp]; exact mem_connectedComponent)
  have hfp' : f.φ.symm p = p := by
    conv_lhs => rw [← hfp]
    exact f.φ.symm_apply_apply p
  have hfC' : MapsTo f.φ.symm (connectedComponent p) (connectedComponent p) :=
    mapsTo_component f.φ.symm.continuous (by rw [hfp']; exact mem_connectedComponent)
  have hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u := hol.smooth
  let ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
    { toFun := fun q => u (f.φ (g q))
      invFun := fun q => u (f.φ.symm (g q))
      left_inv := fun q => by
        dsimp only
        rw [hgu _ (hfC (hg.mem q)), f.φ.symm_apply_apply, hug]
      right_inv := fun q => by
        dsimp only
        rw [hgu _ (hfC' (hg.mem q)), f.φ.apply_symm_apply, hug]
      contMDiff_toFun := hus.comp (f.φ.contMDiff.comp hg.smooth)
      contMDiff_invFun := hus.comp (f.φ.symm.contMDiff.comp hg.smooth) }
  have hψ : ∀ q, ψ q = u (f.φ (g q)) := fun q => rfl
  have hfix : ∀ y ∈ connectedComponent p, f.φ y = y → ψ (u y) = u y := fun y hy h => by
    rw [hψ, hgu y hy, h]
  have hne : ∀ y ∈ connectedComponent p, y ≠ p → u y ≠ pt 2 := fun y hy h h' =>
    h (hinj hy mem_connectedComponent (h'.trans hup.symm))
  have hholo : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x).comp (jStdMap x) =
      (jStdMap (ψ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x) := by
    intro x
    let Df : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ (g x)
    have hd : ∀ w : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x : E2 →L[ℝ] E2) w =
        p1soDu X u (f.φ (g x)) (Df (p1soDg X g x w)) := fun w => by
      have e1 := hg.smooth.mdifferentiable (by simp) x
      have e2 := f.φ.contMDiff.mdifferentiable (by simp) (g x)
      have e3 := hus.mdifferentiable (by simp) (f.φ (g x))
      have h1 := (e3.hasMFDerivAt.comp x (e2.hasMFDerivAt.comp x e1.hasMFDerivAt)).mfderiv
      exact congrArg (fun T : E2 →L[ℝ] E2 => T w) h1
    have hj : ∀ w : E2, Df (X.j.J (g x) w) = X.j.J (f.φ (g x)) (Df w) := fun w =>
      congrArg (fun T : E2 →L[ℝ] E2 => T w) (f.holo (g x))
    refine ContinuousLinearMap.ext fun v => ?_
    refine (hd (jStdMap x v)).trans ?_
    rw [hg.holo, hj, hol.holo]
    exact congrArg (jStdMap (ψ x)) (hd v).symm
  have h2 : ψ (pt 2) = pt 2 := by
    have := hfix p mem_connectedComponent hfp
    rwa [hup] at this
  have key := gwIso_eq_id_of_fix3 (ψ := ψ) h2 (hne a ha hap) (hne b hb hbp)
    (fun h => hab (hinj ha hb h)) (hfix a ha hfa) (hfix b hb hfb) hholo
  intro y hy
  have := key (u y)
  rw [hψ, hgu y hy] at this
  exact hinj (hfC hy) hy this

end GWMemoir.General
