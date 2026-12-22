import GWMemoir.P1UnT2
import GWMemoir.P1UnA1

/-!
# Two dipole potentials on a component of genus zero give a meromorphic function

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12: the
uniformization theorem in genus zero for the domain components.  Let `C` be a component of `S`, and
let `u₁`, `u₂` be harmonic on `C \ {p}` with the singularities `Re(c₁/z)`, `Re(c₂/z)` at `p`.

* `p1ut_comp_fg`: `π₁(C)` is finitely generated;
* `p1utH`: the holomorphic functions near the points of `C` with the real part `u`, with `c/z + G`
  at `p`; their imaginary parts are local primitives of the conjugate differential of `u`
  (`p1ut_co`), also at `p`, since `c/z + G` is single valued near `p`;
* **`p1ut_mero`**: if `C` has genus zero, the periods of the conjugate differentials of `u₁` and
  `u₂` are linearly dependent.  For `c₁ = 1`, `c₂ = i` a combination `s u₁ + t u₂` with
  `(s, t) ≠ 0` is the real part of a holomorphic function `f` on `C \ {p}` with
  `f = (s + i t)/z + G` near `p`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Complex (I)

noncomputable section

namespace GWMemoir

/-! ## 1. The topology of a component -/

/-- Paths inside a simply connected subset with the same end points are homotopic. -/
lemma p1ut_homotopic_of_sc {C : Type*} [TopologicalSpace C] {U : Set C} [SimplyConnectedSpace U]
    {a b : C} (γ γ' : Path a b) (h : range γ ⊆ U) (h' : range γ' ⊆ U) : γ.Homotopic γ' := by
  have ha : a ∈ U := h ⟨0, γ.source⟩
  have hb : b ∈ U := h ⟨1, γ.target⟩
  let δ : Path (⟨a, ha⟩ : U) ⟨b, hb⟩ :=
    ⟨⟨fun t => ⟨γ t, h ⟨t, rfl⟩⟩, by fun_prop⟩, Subtype.ext γ.source, Subtype.ext γ.target⟩
  let δ' : Path (⟨a, ha⟩ : U) ⟨b, hb⟩ :=
    ⟨⟨fun t => ⟨γ' t, h' ⟨t, rfl⟩⟩, by fun_prop⟩, Subtype.ext γ'.source, Subtype.ext γ'.target⟩
  have h1 : δ.Homotopic δ' := SimplyConnectedSpace.paths_homotopic δ δ'
  have h2 := h1.map ⟨(Subtype.val : U → C), continuous_subtype_val⟩
  exact h2

section Comp

variable {m : ℕ} (X : NodalSurface m) (p : X.S)

lemma p1ut_isOpen_comp : IsOpen (connectedComponent p) := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  exact isOpen_connectedComponent

instance p1ut_lpc : LocallyPathConnectedSpace (connectedComponent p) := by
  have : LocallyPathConnectedSpace X.S := ChartedSpace.locallyPathConnectedSpace E2 X.S
  exact (p1ut_isOpen_comp X p).locallyPathConnectedSpace

instance p1ut_conn : ConnectedSpace (connectedComponent p) :=
  isConnected_iff_connectedSpace.1 isConnected_connectedComponent

instance p1ut_pc : PathConnectedSpace (connectedComponent p) :=
  PathConnectedSpace.of_locallyPathConnectedSpace

instance p1ut_cpt : CompactSpace (connectedComponent p) :=
  isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact

/-- Small discs in a component are simply connected. -/
theorem p1ut_ls : P1utLS (connectedComponent p) := by
  intro x
  obtain ⟨φ, -, hx, -⟩ := p1so_exists_holChart X x.1
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hx)
  have hBC : ∀ z ∈ ball (φ x.1) r, φ.symm z ∈ connectedComponent p := by
    have h1 : IsPreconnected (φ.symm '' ball (φ x.1) r) :=
      (convex_ball _ _).isPreconnected.image _ (φ.continuousOn_symm.mono hrt)
    have h2 : φ.symm '' ball (φ x.1) r ⊆ connectedComponent x.1 :=
      h1.subset_connectedComponent ⟨_, mem_ball_self hr, φ.left_inv hx⟩
    rw [← connectedComponent_eq x.2] at h2
    exact fun z hz => h2 ⟨z, hz, rfl⟩
  set U : Set (connectedComponent p) := {c | c.1 ∈ φ.source ∩ φ ⁻¹' ball (φ x.1) r} with hU
  have hUo : IsOpen U :=
    (φ.isOpen_inter_preimage isOpen_ball).preimage continuous_subtype_val
  let e : U ≃ₜ ball (φ x.1) r :=
    { toFun := fun c => ⟨φ c.1.1, c.2.2⟩
      invFun := fun z => ⟨⟨φ.symm z.1, hBC _ z.2⟩, φ.map_target (hrt z.2), by
        rw [mem_preimage, φ.right_inv (hrt z.2)]; exact z.2⟩
      left_inv := fun c => Subtype.ext (Subtype.ext (φ.left_inv c.2.1))
      right_inv := fun z => Subtype.ext (φ.right_inv (hrt z.2))
      continuous_toFun := Continuous.subtype_mk
        (φ.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
          fun c => c.2.1) _
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
        (φ.continuousOn_symm.comp_continuous continuous_subtype_val fun z => hrt z.2) _) _ }
  have h1 : ContractibleSpace (ball (φ x.1) r) := contractibleSpace_ball hr
  have h2 : ContractibleSpace U := e.contractibleSpace
  exact ⟨U, hUo, ⟨hx, mem_ball_self hr⟩, fun a b γ γ' h h' => p1ut_homotopic_of_sc γ γ' h h'⟩

/-- **The fundamental group of a component is finitely generated.** -/
theorem p1ut_comp_fg (b : connectedComponent p) :
    Group.FG (FundamentalGroup (connectedComponent p) b) := by
  have h1 : SecondCountableTopology X.S := ChartedSpace.secondCountable_of_sigmaCompact E2 X.S
  let _ : MetricSpace (connectedComponent p) :=
    TopologicalSpace.metrizableSpaceMetric (connectedComponent p)
  exact p1ut_fg (p1ut_ls X p) b

end Comp

/-! ## 2. The conjugate differential of a potential -/

section Conj

variable {m : ℕ} {X : NodalSurface m}

/-- A holomorphic function with real part zero near `y` is constant near `y`. -/
theorem p1ut_const_of_re {f : X.S → ℂ} {y : X.S} (hf : P1uaHolAt X f y)
    (h : ∀ᶠ x in 𝓝 y, (f x).re = 0) : ∀ᶠ x in 𝓝 y, f x = f y := by
  obtain ⟨φ, -, hy, hg⟩ := hf
  have hyy := φ.left_inv hy
  have h1 : ∀ᶠ z in 𝓝 (φ y), (f (φ.symm z)).re = 0 := by
    have := φ.continuousAt_symm (φ.map_source hy)
    rw [ContinuousAt, hyy] at this
    exact this.eventually h
  rcases hg.eventually_constant_or_nhds_le_map_nhds with h2 | h2
  · filter_upwards [φ.open_source.mem_nhds hy, (φ.continuousAt hy).eventually h2] with x hx hx2
    rwa [φ.left_inv hx, hyy] at hx2
  · exfalso
    have h3 : ∀ᶠ w in 𝓝 (f (φ.symm (φ y))), w.re = 0 := h2 (mem_map.2 h1)
    obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
    have h5 := h4 (f (φ.symm (φ y))) (mem_ball_self hr)
    have h6 := h4 (f (φ.symm (φ y)) + (r / 2 : ℝ)) (by
      rw [mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos] <;>
        linarith)
    rw [Complex.add_re, h5, Complex.ofReal_re] at h6
    linarith

/-- Holomorphic functions with the same real part near `y` have the same imaginary part up to a
constant. -/
theorem p1ut_im_const {f g : X.S → ℂ} {y : X.S} (hf : P1uaHolAt X f y) (hg : P1uaHolAt X g y)
    (h : ∀ᶠ x in 𝓝 y, (f x).re = (g x).re) :
    ∀ᶠ x in 𝓝 y, (f x).im - (g x).im = (f y).im - (g y).im := by
  have h1 := p1ut_const_of_re (hf.sub hg) (by
    filter_upwards [h] with x hx
    rw [Complex.sub_re, hx, sub_self])
  filter_upwards [h1] with x hx
  simpa only [Complex.sub_im] using congrArg Complex.im hx

/-- The quotient `c/φ` is holomorphic off the zero of `φ`. -/
theorem p1ut_hol_div {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) {y : X.S}
    (hy : y ∈ φ.source) (h0 : φ y ≠ 0) (c : ℂ) : P1uaHolAt X (fun x => c / φ x) y := by
  refine ⟨φ, hφ, hy, ((analyticAt_const (v := c)).div (analyticAt_id (z := φ y)) h0).congr ?_⟩
  filter_upwards [φ.open_target.mem_nhds (φ.map_source hy)] with z hz
  change c / z = c / φ (φ.symm z)
  rw [φ.right_inv hz]

variable {p : X.S} {φ : OpenPartialHomeomorph X.S ℂ} {c : ℂ} {u : X.S → ℝ}

/-- **The local holomorphic functions with real part `u`**: at `y ≠ p` one near `y`, at `p` the
function `c/φ + G`. -/
theorem P1uaPot.exists_loc (h : P1uaPot X p φ c u) :
    ∃ (H : X.S → X.S → ℂ) (G : X.S → ℂ),
      (∀ y ∈ connectedComponent p, y ≠ p →
        P1uaHolAt X (H y) y ∧ ∀ᶠ x in 𝓝 y, u x = (H y x).re) ∧
      P1uaHolAt X G p ∧ (∀ᶠ x in 𝓝[≠] p, u x = (H p x).re) ∧ ∀ x, H p x = c / φ x + G x := by
  classical
  obtain ⟨G, hG, hGe⟩ := h.pole
  have h1 : ∀ y, ∃ F : X.S → ℂ, y ∈ connectedComponent p → y ≠ p →
      P1uaHolAt X F y ∧ ∀ᶠ x in 𝓝 y, u x = (F x).re := fun y => by
    by_cases hy : y ∈ connectedComponent p ∧ y ≠ p
    · obtain ⟨F, hF⟩ := h.harm y hy.1 hy.2
      exact ⟨F, fun _ _ => hF⟩
    · exact ⟨0, fun h2 h3 => absurd ⟨h2, h3⟩ hy⟩
  choose F hF using h1
  refine ⟨fun y => if y = p then fun x => c / φ x + G x else F y, G, fun y hy hne => ?_, hG, ?_,
    fun x => by simp only [if_pos]⟩
  · simp only [if_neg hne]; exact hF y hy hne
  · simp only [if_pos]; exact hGe

/-- **The imaginary parts are local primitives** of the conjugate differential of `u` on the
component. -/
theorem p1ut_co (hφ : P1soHolChart X φ) (hp : p ∈ φ.source) (hp0 : φ p = 0)
    {H : X.S → X.S → ℂ} {G : X.S → ℂ}
    (h1 : ∀ y ∈ connectedComponent p, y ≠ p →
      P1uaHolAt X (H y) y ∧ ∀ᶠ x in 𝓝 y, u x = (H y x).re)
    (hG : P1uaHolAt X G p) (h2 : ∀ᶠ x in 𝓝[≠] p, u x = (H p x).re)
    (h3 : ∀ x, H p x = c / φ x + G x) :
    P1utCo fun y w : connectedComponent p => (H y.1 w.1).im := by
  -- near `y` the function `H_y` is holomorphic with real part `u`, at `p` off `p`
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
  intro y
  filter_upwards [continuous_subtype_val.continuousAt.eventually (key y.1 y.2)] with z hz
  rcases hz with hz | ⟨hzp, h4, h5⟩
  · obtain rfl : z = y := Subtype.ext hz
    exact Eventually.of_forall fun w => by rw [sub_self, sub_self]
  · obtain ⟨h6, h7⟩ := h1 z.1 z.2 hzp
    exact continuous_subtype_val.continuousAt.eventually (p1ut_im_const h4 h6 (by
      filter_upwards [h5, h7] with x a b
      rw [← a, ← b]))

/-! ## 3. The meromorphic function -/

/-- **A meromorphic function with one simple pole** on a component of genus zero, from two
potentials with the singularities `Re(1/φ)` and `Re(i/φ)` at `p`. -/
theorem p1ut_mero (hφ : P1soHolChart X φ) (hp : p ∈ φ.source) (hp0 : φ p = 0)
    (hg : NodalSurface.genusOf (connectedComponent p) ⟨p, mem_connectedComponent⟩ = 0)
    {u₁ u₂ : X.S → ℝ} (h₁ : P1uaPot X p φ 1 u₁) (h₂ : P1uaPot X p φ I u₂) :
    ∃ (f : X.S → ℂ) (c : ℂ) (G : X.S → ℂ), c ≠ 0 ∧
      (∀ y ∈ connectedComponent p, y ≠ p → P1uaHolAt X f y) ∧ P1uaHolAt X G p ∧
      ∀ᶠ x in 𝓝[≠] p, f x = c / φ x + G x := by
  classical
  obtain ⟨H, G, a1, aG, a2, a3⟩ := h₁.exists_loc
  obtain ⟨H', G', b1, bG, b2, b3⟩ := h₂.exists_loc
  have ha := p1ut_co hφ hp hp0 a1 aG a2 a3
  have hb := p1ut_co hφ hp hp0 b1 bG b2 b3
  set q₀ : connectedComponent p := ⟨p, mem_connectedComponent⟩ with hq₀
  obtain ⟨s, t, hst, hper⟩ := p1ut_dep q₀ (p1ut_comp_fg X p q₀) hg (p1utPer ha q₀) (p1utPer hb q₀)
  obtain ⟨g, hgl⟩ := p1ut_primitive (ha.comb hb s t) q₀ fun q => by
    rw [p1ut_per_comb]; exact hper q
  -- the imaginary part extended by zero
  let v : X.S → ℝ := fun x => if hx : x ∈ connectedComponent p then g ⟨x, hx⟩ else 0
  have hCo := p1ut_isOpen_comp X p
  have hv : ∀ y ∈ connectedComponent p, ∃ k : ℝ, ∀ᶠ x in 𝓝 y,
      v x = s * (H y x).im + t * (H' y x).im + k := by
    intro y hy
    refine ⟨g ⟨y, hy⟩ - (s * (H y y).im + t * (H' y y).im), ?_⟩
    have h3 := hgl ⟨y, hy⟩
    rw [nhds_subtype_eq_comap, eventually_comap] at h3
    filter_upwards [h3, hCo.mem_nhds hy] with x hx hxC
    have h4 := hx ⟨x, hxC⟩ rfl
    dsimp only [id] at h4
    simp only [v, dif_pos hxC]
    linear_combination h4
  let f : X.S → ℂ := fun x => ((s * u₁ x + t * u₂ x : ℝ) : ℂ) + (v x : ℂ) * I
  have hfe : ∀ (A B : ℂ) (k : ℝ), (((s * A.re + t * B.re : ℝ) : ℂ) +
      ((s * A.im + t * B.im + k : ℝ) : ℂ) * I) = s * A + t * B + k * I := fun A B k => by
    apply Complex.ext <;> simp
  obtain ⟨k₀, hk₀⟩ := hv p mem_connectedComponent
  refine ⟨f, s + t * I, fun x => (s * G x + t * G' x) + k₀ * I, ?_, fun y hy hne => ?_, ?_, ?_⟩
  · intro h
    have e1 : s = 0 := by simpa using congrArg Complex.re h
    have e2 : t = 0 := by simpa using congrArg Complex.im h
    exact hst (by rw [e1, e2])
  · obtain ⟨k, hk⟩ := hv y hy
    obtain ⟨c1, c2⟩ := a1 y hy hne
    obtain ⟨d1, d2⟩ := b1 y hy hne
    refine ((((P1uaHolAt.const (s : ℂ) y).mul c1).add ((P1uaHolAt.const (t : ℂ) y).mul d1)).add
      (P1uaHolAt.const ((k : ℂ) * I) y)).congr ?_
    filter_upwards [hk, c2, d2] with x e1 e2 e3
    simp only [f]
    rw [e1, e2, e3, hfe]
  · exact (((P1uaHolAt.const (s : ℂ) p).mul aG).add ((P1uaHolAt.const (t : ℂ) p).mul bG)).add
      (P1uaHolAt.const ((k₀ : ℂ) * I) p)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hk₀, a2, b2] with x e1 e2 e3
    simp only [f]
    rw [e1, e2, e3, hfe, a3, b3]
    ring

end Conj

end GWMemoir
