import GWMemoir.General.DomainFamilyVectorField

/-!
# Small vector fields give homeomorphisms

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1: tools for Theorems 2.13 and 2.19.

For a small vector field `V` of class `C^{1,1/2}` which vanishes on the special points the map
`ψ_V(x) = exp_x(V(x))` of the surface to itself is a homeomorphism with invertible derivatives; it fixes
the special points, preserves the components, and is uniformly close to the identity.

## Main results

* `DiscAtlas.psi`, `DiscAtlas.tendsto_psi`: the map, jointly continuous at `V = 0`.
* `DiscAtlas.eventually_forall_mem`: it is uniformly close to the identity.
* **`DiscAtlas.eventually_isHomeomorph_psi`**: it is a homeomorphism.
* `DiscAtlas.eventually_mfderiv_psi`: the derivative and its invertibility.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface

variable {m : ℕ} {X : NodalSurface m} {k : AlmostComplexStructure E2 X.S} {Z : Set X.S}

/-- A condition which holds near the points of a compact set holds uniformly. -/
lemma domainFamily_eventually_forall_compact {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y] {K : Set Y}
    (hK : IsCompact K) {p₀ : P} {Q : P → Y → Prop} (h : ∀ y ∈ K, ∀ᶠ q : P × Y in 𝓝 (p₀, y), Q q.1 q.2) :
    ∀ᶠ p in 𝓝 p₀, ∀ y ∈ K, Q p y := hK.eventually_forall_of_forall_eventually h

namespace DiscAtlas

variable (𝒜 : DiscAtlas k Z) (L : LocalAddition E2 X.S)

/-- **The map `ψ_V`** for an element `V` of the space of fields of class `C^{1,1/2}`. -/
def psi (u : 𝒜.FieldSpace) (x : X.S) : X.S := expId L (𝒜.toVec u) x

lemma norm_value_le (i : 𝒜.ι) (u : 𝒜.FieldSpace) (w : ℂ) : ‖(u.1 i).1.fn w‖ ≤ ‖u‖ :=
  ((u.1 i).1.norm_fn_le w).trans ((norm_fst_le _).trans (norm_le_pi_norm u.1 i))

lemma norm_deriv_le (i : 𝒜.ι) (u : 𝒜.FieldSpace) (w : ℂ) : ‖(u.1 i).2.fn w‖ ≤ ‖u‖ :=
  ((u.1 i).2.norm_fn_le w).trans ((norm_snd_le _).trans (norm_le_pi_norm u.1 i))

lemma tendsto_norm_fst {Y : Type*} [TopologicalSpace Y] (y : Y) :
    Tendsto (fun p : 𝒜.FieldSpace × Y => ‖p.1‖) (𝓝 (0, y)) (𝓝 0) := by
  have h : Tendsto (fun p : 𝒜.FieldSpace × Y => ‖p.1‖) (𝓝 (0, y)) (𝓝 ‖(0 : 𝒜.FieldSpace)‖) :=
    (continuous_norm.comp continuous_fst).tendsto _
  rwa [norm_zero] at h

/-- The data `(z, V_i(z), DV_i(z))` are continuous in `(V, z)` at `V = 0`. -/
lemma tendsto_data (i : 𝒜.ι) (z : ℂ) :
    Tendsto (fun p : 𝒜.FieldSpace × ℂ => (p.2, (p.1.1 i).1.fn p.2, (p.1.1 i).2.fn p.2))
      (𝓝 (0, z)) (𝓝 (z, 0, 0)) := by
  have h1 : Tendsto (fun p : 𝒜.FieldSpace × ℂ => p.2) (𝓝 (0, z)) (𝓝 z) := continuous_snd.tendsto _
  have h2 : Tendsto (fun p : 𝒜.FieldSpace × ℂ => (p.1.1 i).1.fn p.2) (𝓝 (0, z)) (𝓝 0) :=
    squeeze_zero_norm (fun p => 𝒜.norm_value_le i p.1 p.2) (𝒜.tendsto_norm_fst z)
  have h3 : Tendsto (fun p : 𝒜.FieldSpace × ℂ => (p.1.1 i).2.fn p.2) (𝓝 (0, z)) (𝓝 0) :=
    squeeze_zero_norm (fun p => 𝒜.norm_deriv_le i p.1 p.2) (𝒜.tendsto_norm_fst z)
  exact h1.prodMk_nhds (h2.prodMk_nhds h3)

/-- An open condition on the data `(z, V_i(z), DV_i(z))` holds for all small fields. -/
theorem eventually_data (i : 𝒜.ι) {O : Set (ℂ × ℂ × (ℂ →L[ℝ] ℂ))} (hO : ∀ z ∈ Disc, O ∈ 𝓝 (z, 0, 0)) :
    ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0, ∀ z ∈ Disc, (z, (u.1 i).1.fn z, (u.1 i).2.fn z) ∈ O := by
  have h := fun z hz => (𝒜.tendsto_data i z).eventually (hO z hz)
  exact domainFamily_eventually_forall_compact (isCompact_closedBall (0 : ℂ) 1) h

/-- The derivative of the reading of `ψ_V`. -/
def tanR (i : 𝒜.ι) (p : ℂ × ℂ × (ℂ →L[ℝ] ℂ)) : ℂ →L[ℝ] ℂ :=
  crT L (𝒜.ψ i) ((p.1, 0, 0, p.2.1, p.2.2) : CRData ℝ)

lemma contDiffAt_tanR (i : 𝒜.ι) {p : ℂ × ℂ × (ℂ →L[ℝ] ℂ)} (hp : (p.1, p.2.1) ∈ addDom L (𝒜.ψ i)) :
    ContDiffAt ℝ ∞ (𝒜.tanR L i) p :=
  ContDiffAt.comp p (g := crT L (𝒜.ψ i)) (f := fun p : ℂ × ℂ × (ℂ →L[ℝ] ℂ) =>
    ((p.1, 0, 0, p.2.1, p.2.2) : CRData ℝ)) (contDiffAt_crT (𝒜.smooth i) hp) (by fun_prop)

/-- The data of a small field: the exponential map is defined, and the derivative is near `1`. -/
def GoodData (u : 𝒜.FieldSpace) : Prop := ∀ i, ∀ z ∈ Disc, (z, (u.1 i).1.fn z) ∈ addDom L (𝒜.ψ i) ∧
  ‖𝒜.tanR L i (z, (u.1 i).1.fn z, (u.1 i).2.fn z) - 1‖ < 1 / 2

theorem eventually_goodData : ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0, 𝒜.GoodData L u := by
  refine eventually_all.2 fun i => 𝒜.eventually_data i (O := {p | (p.1, p.2.1) ∈ addDom L (𝒜.ψ i) ∧
    ‖𝒜.tanR L i p - 1‖ < 1 / 2}) fun z hz => ?_
  have ht := 𝒜.closedBall_subset_target i hz
  have h0 : ((z, 0, 0) : ℂ × ℂ × (ℂ →L[ℝ] ℂ)).1 ∈ (𝒜.ψ i).target := ht
  have hd : (z, (0 : ℂ)) ∈ addDom L (𝒜.ψ i) := zero_mem_addDom ht
  have h1 : ContinuousAt (fun p : ℂ × ℂ × (ℂ →L[ℝ] ℂ) => (p.1, p.2.1)) (z, 0, 0) := by fun_prop
  have h2 : ContinuousAt (fun p => ‖𝒜.tanR L i p - 1‖) (z, 0, 0) :=
    ((𝒜.contDiffAt_tanR L i (p := (z, 0, 0)) hd).continuousAt.sub continuousAt_const).norm
  refine (h1.eventually ((isOpen_addDom (𝒜.smooth i)).mem_nhds hd)).and
    (h2.eventually_lt continuousAt_const ?_)
  rw [tanR, crT_base (𝒜.smooth i) ht]
  simp

variable {L}

namespace GoodData

variable {𝒜} {u : 𝒜.FieldSpace} (h : 𝒜.GoodData L u) {i : 𝒜.ι}

include h

lemma dom_read {z : ℂ} (hz : z ∈ Disc) : (z, readV (𝒜.ψ i) (𝒜.toVec u) z) ∈ addDom L (𝒜.ψ i) := by
  rw [𝒜.readV_toVec u i hz]; exact (h i z hz).1

/-- The reading of `ψ_V`. -/
lemma read {x : X.S} (hx : x ∈ (𝒜.ψ i).source) (hd : 𝒜.ψ i x ∈ Disc) :
    𝒜.psi L u x ∈ (𝒜.ψ i).source ∧ 𝒜.ψ i (𝒜.psi L u x) = exR L (𝒜.ψ i) (𝒜.ψ i x, (u.1 i).1.fn (𝒜.ψ i x)) :=
  ⟨expId_mem_source (𝒜.smooth i) hx (h.dom_read hd), by
    rw [psi, expId_read (𝒜.smooth i) _ hx, 𝒜.readV_toVec u i hd]⟩

lemma hasFDerivAt_read {z : ℂ} (hz : ‖z‖ < 1) :
    HasFDerivAt (fun z => exR L (𝒜.ψ i) (z, (u.1 i).1.fn z))
      (𝒜.tanR L i (z, (u.1 i).1.fn z, (u.1 i).2.fn z)) z := by
  have hz' : z ∈ Disc := mem_closedBall_zero_iff.2 hz.le
  have h1 : HasFDerivAt (fun w => (u.1 i).1.fn w) ((u.1 i).2.fn z) z := by
    refine (𝒜.hasFDerivAt_toVec u i hz).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw using
      (𝒜.readV_toVec u i (ball_subset_closedBall hw)).symm
  exact HasFDerivAt.comp z (g := exR L (𝒜.ψ i)) (f := fun z => (z, (u.1 i).1.fn z))
    ((contDiffAt_exR (𝒜.smooth i) (h i z hz').1).differentiableAt (by simp)).hasFDerivAt
    ((hasFDerivAt_id z).prodMk h1)

lemma hasStrictFDerivAt_read {z : ℂ} (hz : ‖z‖ < 1) :
    HasStrictFDerivAt (fun z => exR L (𝒜.ψ i) (z, (u.1 i).1.fn z))
      (𝒜.tanR L i (z, (u.1 i).1.fn z, (u.1 i).2.fn z)) z := by
  have hz' : z ∈ Disc := mem_closedBall_zero_iff.2 hz.le
  have hn : ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)
  have hn' : Disc ∈ 𝓝 z := mem_of_superset hn ball_subset_closedBall
  refine hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (𝕜 := ℝ)
    (f' := fun z => 𝒜.tanR L i (z, (u.1 i).1.fn z, (u.1 i).2.fn z)) ?_ ?_
  · filter_upwards [hn] with w hw using h.hasFDerivAt_read (mem_ball_zero_iff.1 hw)
  · exact ContinuousAt.comp (g := 𝒜.tanR L i) (f := fun z => (z, (u.1 i).1.fn z, (u.1 i).2.fn z))
      (𝒜.contDiffAt_tanR L i (h i z hz').1).continuousAt
      (continuousAt_id.prodMk (((u.1 i).1.continuousOn_fn.continuousAt hn').prodMk
        ((u.1 i).2.continuousOn_fn.continuousAt hn')))

lemma isUnit_tanR {z : ℂ} (hz : z ∈ Disc) :
    IsUnit (𝒜.tanR L i (z, (u.1 i).1.fn z, (u.1 i).2.fn z)) := by
  have h1 := (h i z hz).2
  have h2 := isUnit_one_sub_of_norm_lt_one (x := 1 - 𝒜.tanR L i (z, (u.1 i).1.fn z, (u.1 i).2.fn z))
    (by rw [norm_sub_rev]; linarith)
  rwa [sub_sub_cancel] at h2

/-- The reading is injective in each disc. -/
lemma injOn_read : InjOn (fun z => exR L (𝒜.ψ i) (z, (u.1 i).1.fn z)) (ball 0 1) := by
  intro z hz w hw hzw
  have h1 := (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ)
    (f := fun z => exR L (𝒜.ψ i) (z, (u.1 i).1.fn z)) (φ := 1) (C := 1 / 2)
    (fun y hy => (h.hasFDerivAt_read (mem_ball_zero_iff.1 hy)).hasFDerivWithinAt)
    (fun y hy => (h i y (ball_subset_closedBall hy)).2.le) hz hw
  dsimp only at hzw h1
  rw [hzw, sub_self, zero_sub, norm_neg] at h1
  change ‖w - z‖ ≤ _ at h1
  have h2 : ‖w - z‖ = 0 := le_antisymm (by linarith [norm_nonneg (w - z)]) (norm_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 h2)).symm

lemma map_nhds (x : X.S) : Filter.map (𝒜.psi L u) (𝓝 x) = 𝓝 (𝒜.psi L u x) := by
  obtain ⟨i, hx, hd⟩ := 𝒜.cover x
  have hd' : 𝒜.ψ i x ∈ Disc := mem_closedBall_zero_iff.2 hd.le
  obtain ⟨U, hU⟩ := h.isUnit_tanR (i := i) hd'
  have h1 : HasStrictFDerivAt (fun z => exR L (𝒜.ψ i) (z, (u.1 i).1.fn z))
      ((ContinuousLinearEquiv.ofUnit U : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (𝒜.ψ i x) := by
    have := h.hasStrictFDerivAt_read (i := i) hd
    rw [← hU] at this; exact this
  have h2 := h1.map_nhds_eq_of_equiv
  obtain ⟨h3, h4⟩ := h.read hx hd'
  have h5 : 𝒜.psi L u =ᶠ[𝓝 x] (𝒜.ψ i).symm ∘ (fun z => exR L (𝒜.ψ i) (z, (u.1 i).1.fn z)) ∘ (𝒜.ψ i) := by
    filter_upwards [(𝒜.ψ i).open_source.mem_nhds hx, ((𝒜.ψ i).continuousAt hx).preimage_mem_nhds
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hd))] with y hy hyd
    obtain ⟨h6, h7⟩ := h.read hy (ball_subset_closedBall hyd)
    change _ = (𝒜.ψ i).symm (exR L (𝒜.ψ i) (𝒜.ψ i y, (u.1 i).1.fn (𝒜.ψ i y)))
    rw [← h7, (𝒜.ψ i).left_inv h6]
  rw [Filter.map_congr h5, ← Filter.map_map, ← Filter.map_map, (𝒜.ψ i).map_nhds_eq hx, h2, ← h4,
    (𝒜.ψ i).symm_map_nhds_eq h3]

lemma isOpenMap : IsOpenMap (𝒜.psi L u) := isOpenMap_iff_nhds_le.2 fun x => (h.map_nhds x).ge

lemma continuous : Continuous (𝒜.psi L u) := continuous_iff_continuousAt.2 fun x => (h.map_nhds x).le

/-- **The derivative of `ψ_V`**, in terms of the reading. -/
lemma hasMFDerivAt {x : X.S} (hx : x ∈ (𝒜.ψ i).source) (hd : ‖𝒜.ψ i x‖ < 1) :
    HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒜.psi L u) x ((dci (𝒜.ψ i) (𝒜.psi L u x)).comp
      ((𝒜.tanR L i (𝒜.ψ i x, (u.1 i).1.fn (𝒜.ψ i x), (u.1 i).2.fn (𝒜.ψ i x))).comp (dc (𝒜.ψ i) x))) := by
  have hd' : 𝒜.ψ i x ∈ Disc := mem_closedBall_zero_iff.2 hd.le
  have h1 := hasMFDerivAt_expId (L := L) (E := ℝ) (K := fun _ => 0) (v := 0) (V := 𝒜.toVec u) (𝒜.smooth i) hx
    (𝒜.hasFDerivAt_toVec u i hd).differentiableAt (h.dom_read hd')
  have h2 : crT L (𝒜.ψ i) (dataAt (𝒜.ψ i) (fun _ => 0) (0 : ℝ) (𝒜.toVec u) (𝒜.ψ i x)) =
      𝒜.tanR L i (𝒜.ψ i x, (u.1 i).1.fn (𝒜.ψ i x), (u.1 i).2.fn (𝒜.ψ i x)) := by
    rw [tanR, crT, crT, dataAt, 𝒜.readV_toVec u i hd', (𝒜.hasFDerivAt_toVec u i hd).fderiv]
  rw [h2] at h1
  exact h1

lemma injective_mfderiv (x : X.S) : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒜.psi L u) x) := by
  obtain ⟨i, hx, hd⟩ := 𝒜.cover x
  have hd' : 𝒜.ψ i x ∈ Disc := mem_closedBall_zero_iff.2 hd.le
  rw [(h.hasMFDerivAt hx hd).mfderiv]
  obtain ⟨U, hU⟩ := h.isUnit_tanR (i := i) hd'
  have h3 := (h.read hx hd').1
  have i1 : Injective (dci (𝒜.ψ i) (𝒜.psi L u x)) := fun a b hab => by
    rw [← (𝒜.smooth i).dc_dci h3 a, ← (𝒜.smooth i).dc_dci h3 b, hab]
  have i2 : Injective (dc (𝒜.ψ i) x) := fun a b hab => by
    rw [← (𝒜.smooth i).dci_dc hx a, ← (𝒜.smooth i).dci_dc hx b, hab]
  rw [← hU]
  exact i1.comp ((ContinuousLinearEquiv.ofUnit U).injective.comp i2)

end GoodData

variable (L) in
/-- **`ψ_V(x)` is continuous in `(x, V)` at `V = 0`.** -/
theorem tendsto_psi (x : X.S) :
    Tendsto (fun p : 𝒜.FieldSpace × X.S => 𝒜.psi L p.1 p.2) (𝓝 (0, x)) (𝓝 x) := by
  obtain ⟨i, hx, hd⟩ := 𝒜.cover x
  have ht := (𝒜.ψ i).map_source hx
  have hsnd : Tendsto (fun p : 𝒜.FieldSpace × X.S => p.2) (𝓝 (0, x)) (𝓝 x) := continuous_snd.tendsto _
  have h0 : Tendsto (fun p : 𝒜.FieldSpace × X.S => ‖p.1‖) (𝓝 (0, x)) (𝓝 0) := by
    have : Continuous fun p : 𝒜.FieldSpace × X.S => ‖p.1‖ := by fun_prop
    simpa using this.tendsto (0, x)
  have h1 : Tendsto (fun p : 𝒜.FieldSpace × X.S => (𝒜.ψ i p.2, (p.1.1 i).1.fn (𝒜.ψ i p.2)))
      (𝓝 (0, x)) (𝓝 (𝒜.ψ i x, 0)) :=
    (((𝒜.ψ i).continuousAt hx).tendsto.comp hsnd).prodMk_nhds (squeeze_zero_norm (fun p =>
      ((p.1.1 i).1.norm_fn_le _).trans ((norm_fst_le _).trans (norm_le_pi_norm p.1.1 i))) h0)
  have h2 := (contDiffAt_exR (L := L) (𝒜.smooth i) (zero_mem_addDom ht)).continuousAt.tendsto.comp h1
  rw [exR_zero ht] at h2
  have h3 := ((𝒜.ψ i).continuousAt_symm ht).tendsto.comp h2
  rw [(𝒜.ψ i).left_inv hx] at h3
  refine h3.congr' ?_
  have hfst : Tendsto (fun p : 𝒜.FieldSpace × X.S => p.1) (𝓝 (0, x)) (𝓝 0) := continuous_fst.tendsto _
  filter_upwards [hfst.eventually (𝒜.eventually_goodData L), hsnd.eventually
    ((𝒜.ψ i).open_source.mem_nhds hx), hsnd.eventually (((𝒜.ψ i).continuousAt hx).preimage_mem_nhds
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hd)))] with p hp hy hyd
  obtain ⟨h6, h7⟩ := hp.read hy (ball_subset_closedBall hyd)
  change (𝒜.ψ i).symm (exR L (𝒜.ψ i) (𝒜.ψ i p.2, (p.1.1 i).1.fn (𝒜.ψ i p.2))) = _
  rw [← h7, (𝒜.ψ i).left_inv h6]

variable (L) in
/-- **`ψ_V` is uniformly close to the identity.** -/
theorem eventually_forall_mem {N : Set (X.S × X.S)} (hN : ∀ x, N ∈ 𝓝 (x, x)) :
    ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0, ∀ x, (x, 𝒜.psi L u x) ∈ N := by
  have h1 := domainFamily_eventually_forall_compact (p₀ := (0 : 𝒜.FieldSpace)) (isCompact_univ (X := X.S))
    (Q := fun u x => (x, 𝒜.psi L u x) ∈ N) fun x _ =>
      ((continuous_snd.tendsto (0, x)).prodMk_nhds (𝒜.tendsto_psi L x)) (hN x)
  filter_upwards [h1] with u hu x using hu x (mem_univ x)

variable (L) in
theorem eventually_injective : ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0, Injective (𝒜.psi L u) := by
  let O : Set (X.S × X.S) := {p | ∃ i, (p.1 ∈ (𝒜.ψ i).source ∧ ‖𝒜.ψ i p.1‖ < 1) ∧
    (p.2 ∈ (𝒜.ψ i).source ∧ ‖𝒜.ψ i p.2‖ < 1)}
  have hD : ∀ i, IsOpen {x | x ∈ (𝒜.ψ i).source ∧ ‖𝒜.ψ i x‖ < 1} := fun i => by
    have h1 := (𝒜.ψ i).isOpen_inter_preimage (isOpen_ball (x := (0 : ℂ)) (ε := 1))
    have h2 : {x | x ∈ (𝒜.ψ i).source ∧ ‖𝒜.ψ i x‖ < 1} = (𝒜.ψ i).source ∩ 𝒜.ψ i ⁻¹' ball 0 1 := by
      ext x; simp
    rw [h2]; exact h1
  have hO : IsOpen O := by
    have : O = ⋃ i, {x | x ∈ (𝒜.ψ i).source ∧ ‖𝒜.ψ i x‖ < 1} ×ˢ {x | x ∈ (𝒜.ψ i).source ∧ ‖𝒜.ψ i x‖ < 1} := by
      ext p; simp [O]
    rw [this]; exact isOpen_iUnion fun i => (hD i).prod (hD i)
  have h1 := domainFamily_eventually_forall_compact (p₀ := (0 : 𝒜.FieldSpace)) hO.isClosed_compl.isCompact
    (Q := fun u p => 𝒜.psi L u p.1 ≠ 𝒜.psi L u p.2) fun p hp => by
      have hne : p.1 ≠ p.2 := fun h => hp (by
        obtain ⟨i, hi⟩ := 𝒜.cover p.1
        exact ⟨i, hi, h ▸ hi⟩)
      have a1 : Tendsto (fun q : 𝒜.FieldSpace × (X.S × X.S) => (q.1, q.2.1)) (𝓝 (0, p)) (𝓝 (0, p.1)) :=
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _
      have a2 : Tendsto (fun q : 𝒜.FieldSpace × (X.S × X.S) => (q.1, q.2.2)) (𝓝 (0, p)) (𝓝 (0, p.2)) :=
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto _
      have t1 := (𝒜.tendsto_psi L p.1).comp a1
      have t2 := (𝒜.tendsto_psi L p.2).comp a2
      exact (t1.prodMk_nhds t2).eventually (isClosed_diagonal.isOpen_compl.mem_nhds (x := (p.1, p.2)) hne)
  filter_upwards [h1, 𝒜.eventually_goodData L] with u hu hg x y hxy
  by_contra hne
  by_cases hp : (x, y) ∈ O
  · obtain ⟨i, ⟨hx, hxd⟩, hy, hyd⟩ := hp
    have e1 := (hg.read hx (mem_closedBall_zero_iff.2 hxd.le)).2
    have e2 := (hg.read hy (mem_closedBall_zero_iff.2 hyd.le)).2
    refine hne ((𝒜.ψ i).injOn hx hy (hg.injOn_read (i := i) (mem_ball_zero_iff.2 hxd)
      (mem_ball_zero_iff.2 hyd) ?_))
    dsimp only at hxy ⊢
    rw [← e1, ← e2, hxy]
  · exact hu (x, y) hp hxy

variable (L) in
/-- **For small `V` the map `ψ_V` is a homeomorphism.** -/
theorem eventually_isHomeomorph_psi : ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0, IsHomeomorph (𝒜.psi L u) := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have h1 := 𝒜.eventually_forall_mem L (N := {p | p.2 ∈ connectedComponent p.1}) fun x => by
    refine mem_of_superset (prod_mem_nhds (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x)))) fun p hp => ?_
    change p.2 ∈ connectedComponent p.1
    rw [← connectedComponent_eq hp.1]; exact hp.2
  filter_upwards [h1, 𝒜.eventually_goodData L, 𝒜.eventually_injective L] with u hu hg hi
  exact ⟨hg.continuous, hg.isOpenMap, hi, surjective_of_isOpenMap hg.continuous hg.isOpenMap hu⟩

/-- The special points are fixed. -/
lemma psi_eq_self (u : 𝒜.FieldSpace) {x : X.S} (hx : x ∈ Z) : 𝒜.psi L u x = x := by
  rw [psi, expId, 𝒜.toVec_eq_zero u hx]; exact L.ex_zero x

end DiscAtlas

end GWMemoir.General
