import GWMemoir.General.DomainFamilyGluedSmoothness
import GWMemoir.General.DomainFamilyFixedType

/-!
# Isomorphisms between glued surfaces

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorems 2.13 and 2.19.

Let `X` be a noded surface with two small disk structures `𝒟`, `𝒟₁`, and `J(v)` a smooth family of structures
with `J(0) = j` which represents `H¹` and is constant on the discs of `𝒟₁`.  Every surface `X_c` glued with `𝒟`
from a structure `k` near `j` and a small parameter `c` is isomorphic to a surface glued with `𝒟₁` from the
structure `J(ν)`, with parameters `c'_x = λ_x c_x`, where `λ_x ≠ 0`.

## Main results

* `coreSmoothAt_glued`, `coreContinuousAt_glued`: the maps of the glued surfaces.
* **`exists_isomorphisms_glued`**: the statement above, with smooth dependence on the parameters.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface SmallDiskStructure

variable {m : ℕ} {X : NodalSurface m} {Z : Set X.S}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E → AlmostComplexStructure E2 X.S}

/-! ## 1. Lifts -/

section Lifts

variable {𝒟 : SmallDiskStructure X}

lemma SmallDiskStructure.RelAt.not_nodal {c : PlumbingPar X} {x : nodalPts X} {p q : X.S}
    (h : 𝒟.RelAt c x p q) : p ∉ nodalPts X := fun hp => h.chart_ne_zero (by
  obtain rfl : (⟨p, hp⟩ : nodalPts X) = x := eq_of_nodal_mem (disk_subset_cdisk _ _ h.2.1)
  exact 𝒟.zero _)

/-- Lifts of the same non-nodal point are non-nodal. -/
lemma not_nodal_of_proj_eq {c : PlumbingPar X} {p q : X.S} (hp : p ∈ 𝒟.dom c) (hq : q ∈ 𝒟.dom c)
    (h : 𝒟.proj c q = 𝒟.proj c p) (hn : p ∉ nodalPts X) : q ∉ nodalPts X := by
  rcases (proj_eq_iff hq hp).1 h with rfl | ⟨x, h1⟩
  · exact hn
  · exact h1.not_nodal

/-- The set of the lifts is open in the parameters and the point. -/
lemma eventually_mem_lifts {T : Type*} [TopologicalSpace T] {c : T → PlumbingPar X} {t₀ : T} {r : ℝ}
    (hc : ContinuousAt c t₀) (h1 : ∀ x, ‖(c t₀).at' x‖ / r < 1) {p : X.S}
    (hp : p ∈ NeckGluing.lifts 𝒟 (c t₀) r) (hn : p ∉ nodalPts X) :
    ∀ᶠ z in 𝓝 (t₀, p), z.2 ∈ NeckGluing.lifts 𝒟 (c z.1) r := by
  refine eventually_all.2 fun x => ?_
  have h2 : ContinuousAt (fun q : T × X.S => ‖(c q.1).at' x‖ / r) (t₀, p) :=
    (ContinuousAt.comp (g := fun t => (c t).at' x) (f := fun q : T × X.S => q.1) (x := (t₀, p))
      (continuousAt_at' hc x) continuousAt_fst).norm.div_const r
  by_cases hx : p ∈ 𝒟.cdisk x 1
  · have h3 : ‖(c t₀).at' x‖ / r < ‖𝒟.chart x p‖ := by
      by_cases h0 : (c t₀).at' x = 0
      · rw [h0, norm_zero, zero_div]
        refine norm_pos_iff.2 fun h => hn ?_
        have h4 := pt_chart hx.1
        rw [h, pt_zero] at h4
        exact h4 ▸ x.2
      · exact not_le.1 fun h => hp x h0 ⟨hx.1, h⟩
    have h4 : ContinuousAt (fun q : T × X.S => ‖𝒟.chart x q.2‖) (t₀, p) :=
      (ContinuousAt.comp (g := 𝒟.chart x) (f := fun q : T × X.S => q.2) (x := (t₀, p))
        ((𝒟.chart x).continuousAt hx.1) continuousAt_snd).norm
    filter_upwards [h2.eventually_lt h4 h3] with q hq _ hqx using absurd hqx.2 (not_le.2 hq)
  · have h3 : ∀ᶠ y in 𝓝 p, y ∉ 𝒟.cdisk x 1 := (isClosed_cdisk x le_rfl).isOpen_compl.mem_nhds hx
    filter_upwards [h2.eventually (gt_mem_nhds (h1 x)), (continuousAt_snd (p := (t₀, p))).eventually h3]
      with q hq hq' _ hqx using hq' (cdisk_mono hq.le hqx)

end Lifts

/-! ## 2. The maps of the glued surfaces -/

section Maps

variable {𝒟 𝒟₁ : SmallDiskStructure X} {Q : NeckFrame 𝒟 𝒟₁} {hJ0 : J 0 = X.j} {𝒜 : DiscAtlas (J 0) Z}
  {L : LocalAddition E2 X.S} {r κ ρ : ℝ}

/-- The glued map of a solution, for the conditions `NeckGluing`. -/
abbrev NeckFrame.GluedOK (Q : NeckFrame 𝒟 𝒟₁) (hJ0 : J 0 = X.j) (L : LocalAddition E2 X.S)
    (k k' : AlmostComplexStructure E2 X.S) (c c' : PlumbingPar X) (u : 𝒜.FieldSpace) (r κ ρ : ℝ) : Prop :=
  NeckGluing 𝒟 𝒟₁ k k' c c' (𝒜.psi L u) (fun x => (Q.neck hJ0 x).gx 𝒜 L (c.at' x) u) Q.R r κ ρ

lemma GluedOK.div_lt_one {k k' : AlmostComplexStructure E2 X.S} {c c' : PlumbingPar X} {u : 𝒜.FieldSpace}
    (h : Q.GluedOK hJ0 L k k' c c' u r κ ρ) (x : nodalPts X) : ‖c.at' x‖ / r < 1 := by
  by_cases h0 : c.at' x = 0
  · rw [h0, norm_zero, zero_div]; exact one_pos
  · exact (NeckGluing.div_lt h h0).trans (NeckGluing.r_lt_one h)

/-- Non-nodal points have non-nodal images. -/
lemma GluedOK.not_nodal {k k' : AlmostComplexStructure E2 X.S} {c c' : PlumbingPar X} {u : 𝒜.FieldSpace}
    (h : Q.GluedOK hJ0 L k k' c c' u r κ ρ) (hZ : nodalPts X ⊆ Z) {p : X.S}
    (hp : p ∈ NeckGluing.lifts 𝒟 c r) (hn : p ∉ nodalPts X) : Q.glued hJ0 L c u p ∉ nodalPts X := by
  intro hy
  rcases NeckGluing.cases h p with ⟨x, hx⟩ | hoff
  · have hx' := disk_subset_cdisk _ _ hx
    obtain ⟨h1, h2⟩ := NeckGluing.glueMap_mem_disk h hx' hp
    obtain h3 : (⟨_, hy⟩ : nodalPts X) = x := eq_of_nodal_mem (disk_subset_cdisk _ _ h1)
    have h4 := h.g_bd x _ (NeckGluing.adm h hx' hp)
    have h5 : 𝒟₁.chart x (Q.glued hJ0 L c u p) = 0 := by
      have h6 : Q.glued hJ0 L c u p = x.1 := congrArg Subtype.val h3
      rw [h6]; exact 𝒟₁.zero x
    rw [← h2] at h4
    change κ * _ ≤ ‖𝒟₁.chart x (Q.glued hJ0 L c u p)‖ at h4
    rw [h5, norm_zero] at h4
    have h7 : 𝒟.chart x p = 0 := by
      have := norm_nonneg (𝒟.chart x p)
      exact norm_le_zero_iff.1 (by nlinarith [h.κ_pos])
    have h8 := pt_chart hx.1
    rw [h7, pt_zero] at h8
    exact hn (h8 ▸ x.2)
  · have h1 : Q.glued hJ0 L c u p = 𝒜.psi L u p := NeckGluing.glueMap_off h hoff
    rw [h1] at hy
    have h2 := h.homeo.injective (𝒜.psi_eq_self u (hZ hy))
    exact hn (h2 ▸ hy)

/-- **The maps of the glued surfaces are core-continuous.** -/
theorem coreContinuousAt_glued {T : Type} [TopologicalSpace T]
    {τ τ' : T → AlmostComplexStructure E2 X.S} {c c' : T → PlumbingPar X} {u : T → 𝒜.FieldSpace} {t₀ : T}
    (hZ : nodalPts X ⊆ Z) (hc : ContinuousAt c t₀) (hu : ContinuousAt u t₀)
    (hOK : ∀ᶠ w in 𝓝 (u t₀), Q.FieldOK L w)
    (hN : ∀ᶠ t in 𝓝 t₀, Q.GluedOK hJ0 L (τ t) (τ' t) (c t) (c' t) (u t) r κ ρ)
    (hQ : ∀ᶠ t in 𝓝 t₀, ∀ x w, NeckAdm (c t) Q.R r x w → ‖(c t).at' x / w‖ < Q.R ∧
      circQ Q.R ((c t).at' x / w) ((Q.neck hJ0 x).outer 𝒜 L (u t)) ≠ 0)
    {f : ∀ t, 𝒟.Glued (c t) → 𝒟₁.Glued (c' t)}
    (hf : ∀ᶠ t in 𝓝 t₀, ∀ p ∈ NeckGluing.lifts 𝒟 (c t) r,
      f t (𝒟.proj (c t) p) = 𝒟₁.proj (c' t) (Q.glued hJ0 L (c t) (u t) p)) :
    CoreContinuousAt 𝒟 𝒟₁ c c' f t₀ := by
  have h0 := hN.self_of_nhds
  refine coreContinuousAt_of_lifts hc fun p₀ hp₀ hn => ?_
  obtain ⟨p₁, h1, h2⟩ := NeckGluing.exists_goodLift h0 hp₀
  have h3 := NeckGluing.goodLifts_sub h0 h1
  have h4 := NeckGluing.lifts_sub h0 h3
  have hn1 := not_nodal_of_proj_eq hp₀ h4 h2 hn
  refine ⟨p₁, h4, h2, fun q => Q.glued hJ0 L (c q.1) (u q.1) q.2,
    NeckFrame.continuousAt_glued hc hu hOK hN hQ h3 hn1, GluedOK.not_nodal h0 hZ h3 hn1, ?_⟩
  filter_upwards [eventually_mem_lifts hc (GluedOK.div_lt_one h0) h3 hn1,
    (continuousAt_fst (p := (t₀, p₁))).eventually (hN.and hf)] with z a1 ⟨a2, a3⟩ _
  exact ⟨NeckGluing.glueMap_dom a2 a1, (a3 _ a1).symm⟩

/-- **The maps of the glued surfaces are core-smooth.** -/
theorem coreSmoothAt_glued {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {τ τ' : W → AlmostComplexStructure E2 X.S} {c c' : W → PlumbingPar X} {u : W → 𝒜.FieldSpace} {t₀ : W}
    {N : (X.nodes → ℂ) × 𝒜.FieldSpace → 𝒜.EndSpace} {v : W → E} (hZ : nodalPts X ⊆ Z)
    (hτ : SmoothJ τ t₀) (hv : ContDiffAt ℝ ∞ v t₀) (hJ : ∀ᶠ y in 𝓝 (v t₀), SmoothJ J y)
    (hc : ContDiffAt ℝ ∞ (fun t => (c t).1) t₀) (hu : ContDiffAt ℝ ∞ u t₀)
    (hOK : ∀ᶠ w in 𝓝 (u t₀), Q.FieldOK L w)
    (hsol : ∀ᶠ t in 𝓝 t₀, Q.IsSolution hJ0 N L (τ t) (c t).1 (u t) (v t))
    (hN : ∀ᶠ t in 𝓝 t₀, Q.GluedOK hJ0 L (τ t) (τ' t) (c t) (c' t) (u t) r κ ρ)
    (hQ : ∀ᶠ t in 𝓝 t₀, ∀ x w, NeckAdm (c t) Q.R r x w → ‖(c t).at' x / w‖ < Q.R ∧
      circQ Q.R ((c t).at' x / w) ((Q.neck hJ0 x).outer 𝒜 L (u t)) ≠ 0)
    {f : ∀ t, 𝒟.Glued (c t) → 𝒟₁.Glued (c' t)}
    (hf : ∀ᶠ t in 𝓝 t₀, ∀ p ∈ NeckGluing.lifts 𝒟 (c t) r,
      f t (𝒟.proj (c t) p) = 𝒟₁.proj (c' t) (Q.glued hJ0 L (c t) (u t) p)) :
    CoreSmoothAt 𝒟 𝒟₁ id c c' f t₀ := by
  have h0 := hN.self_of_nhds
  have hcc : ContinuousAt c t₀ := Topology.IsInducing.subtypeVal.continuousAt_iff.2 hc.continuousAt
  refine coreSmoothAt_of_lifts (θ := id) continuousAt_id
    ⟨fun t => (c t).1, hc, Eventually.of_forall fun _ => rfl⟩ fun p₀ hp₀ hn => ?_
  obtain ⟨p₁, h1, h2⟩ := NeckGluing.exists_goodLift h0 hp₀
  have h3 := NeckGluing.goodLifts_sub h0 h1
  have h4 := NeckGluing.lifts_sub h0 h3
  have hn1 := not_nodal_of_proj_eq hp₀ h4 h2 hn
  refine ⟨p₁, h4, h2, fun q => Q.glued hJ0 L (c q.1) (u q.1) q.2,
    NeckFrame.contMDiffAt_glued hτ hv hJ hc hu hOK hsol hN hQ h3 hn1, GluedOK.not_nodal h0 hZ h3 hn1, ?_⟩
  filter_upwards [eventually_mem_lifts hcc (GluedOK.div_lt_one h0) h3 hn1,
    (continuousAt_fst (p := (t₀, p₁))).eventually (hN.and hf)] with z a1 ⟨a2, a3⟩ _
  exact ⟨NeckGluing.glueMap_dom a2 a1, (a3 _ a1).symm⟩

end Maps

/-! ## 3. The isomorphisms -/

section Main

variable (𝒟 𝒟₁ : SmallDiskStructure X)

/-- **The parameters** `(k, c)` of the surfaces glued with `𝒟`. -/
abbrev GluePar : Type := {k : AlmostComplexStructure E2 X.S // 𝒟.AgreesOn k} × PlumbingPar X

/-- A germ of isomorphisms `f_t : (X_c, k) → (X_{c'}, J(ν(t)))` at `t = (k, c)`: an isomorphism, with
`c'_x = λ_x c_x`, `λ_x ≠ 0`, which fixes the points of `Z` outside of the discs, continuous and core-continuous at `t`, and smooth and core-smooth along smooth
finite-dimensional families. -/
structure IsGluedGermAt (Z : Set X.S) (J : E → AlmostComplexStructure E2 X.S) (ν : GluePar 𝒟 → E)
    (lam : GluePar 𝒟 → X.nodes → ℂ) (c' : GluePar 𝒟 → PlumbingPar X)
    (f : ∀ t : GluePar 𝒟, 𝒟.Glued t.2 → 𝒟₁.Glued (c' t)) (t : GluePar 𝒟) : Prop where
  par : ∀ e, (c' t).1 e = t.2.1 e * lam t e
  ne : ∀ e, lam t e ≠ 0
  iso : ∃ (h : 𝒟₁.AgreesOn (J (ν t))) (φ : (𝒟.glueC t.2 t.1.1 t.1.2).Iso (𝒟₁.glueC (c' t) (J (ν t)) h)),
    ∀ ζ, φ.φ ζ = f t ζ
  fix : ∀ p ∈ Z, (∀ x, p ∉ 𝒟.cdisk x 1) → f t (𝒟.proj t.2 p) = 𝒟₁.proj (c' t) p
  smoothJ : ∀ᶠ y in 𝓝 (ν t), SmoothJ J y
  continuousAt : ContinuousAt ν t
  continuousAt_lam : ContinuousAt lam t
  coreContinuousAt : CoreContinuousAt 𝒟 𝒟₁ (fun t : GluePar 𝒟 => t.2) c' f t
  smooth : ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (τ : W → GluePar 𝒟) (w₀ : W), τ w₀ = t → SmoothJ (fun w => (τ w).1.1) w₀ →
      ContDiffAt ℝ ∞ (fun w => (τ w).2.1) w₀ →
      ContDiffAt ℝ ∞ (fun w => ν (τ w)) w₀ ∧ ContDiffAt ℝ ∞ (fun w => lam (τ w)) w₀ ∧
        CoreSmoothAt 𝒟 𝒟₁ id (fun w => (τ w).2) (fun w => c' (τ w)) (fun w => f (τ w)) w₀

variable {𝒟 𝒟₁}

/-- For `c = 0` and `u = 0` the glued map is the identity. -/
lemma glued_zero (Q : NeckFrame 𝒟 𝒟₁) (hJ0 : J 0 = X.j) {𝒜 : DiscAtlas (J 0) Z} {L : LocalAddition E2 X.S}
    (hQ : ∀ x, circQ Q.R 0 ((Q.neck hJ0 x).outer 𝒜 L 0) ≠ 0) {c : PlumbingPar X} (hc : ∀ x, c.at' x = 0)
    (p : X.S) : Q.glued hJ0 L c (0 : 𝒜.FieldSpace) p = p := by
  have h0 : ∀ q, 𝒜.psi L 0 q = q := fun q => Neck.psi_zero 𝒜 L q
  by_cases hx : ∃ x, p ∈ 𝒟.cdisk x (4 * Q.R)
  · rw [NeckFrame.glued, NeckGluing.glueMap, dif_pos hx]
    have hp := hx.choose_spec
    set x := hx.choose
    have h1 := Q.maps x _ (mem_closedBall_zero_iff.2 hp.2)
    rw [pt_chart hp.1] at h1
    have h2 : (Q.neck hJ0 x).gx 𝒜 L (c.at' x) 0 (𝒟.chart x p) = 𝒟₁.chart x p := by
      rw [Neck.gx, hc, zero_div, Neck.muX]
      change 𝒟₁.chart x (𝒜.psi L 0 (𝒟.pt x (𝒟.chart x p))) * (1 + _ * (circQ Q.R 0 _ / circQ Q.R 0 _ - 1)) = _
      rw [div_self (hQ x), sub_self, mul_zero, add_zero, mul_one, h0, pt_chart hp.1]
    rw [h2, pt_chart h1.1]
  · rw [NeckFrame.glued, NeckGluing.glueMap, dif_neg hx, h0]

/-- **Isomorphisms between glued surfaces.** -/
theorem exists_isomorphisms_glued [Nonempty X.S] (hZ : Z.Finite) (hnod : nodalPts X ⊆ Z)
    (hmk : ∀ i, X.marked i ∈ Z) (hJ0 : J 0 = X.j) (hJ : ∀ᶠ v in 𝓝 (0 : E), SmoothJ J v)
    (hrep : Represents Z (ksHalf J hJ.self_of_nhds)) (hag : ∀ᶠ v in 𝓝 (0 : E), 𝒟₁.AgreesOn (J v))
    {t₀ : GluePar 𝒟} (ht₀ : t₀.1.1 = X.j) (hc₀ : t₀.2.1 = 0) :
    ∃ (ν : GluePar 𝒟 → E) (lam : GluePar 𝒟 → X.nodes → ℂ) (c' : GluePar 𝒟 → PlumbingPar X)
      (f : ∀ t : GluePar 𝒟, 𝒟.Glued t.2 → 𝒟₁.Glued (c' t)),
      ν t₀ = 0 ∧ (∀ p, f t₀ (𝒟.proj t₀.2 p) = 𝒟₁.proj (c' t₀) p) ∧
        ∀ᶠ t in 𝓝 t₀, IsGluedGermAt 𝒟 𝒟₁ Z J ν lam c' f t := by
  classical
  obtain ⟨𝒜⟩ := exists_discAtlas (J 0) hZ
  obtain ⟨L⟩ := nonempty_localAddition X
  obtain ⟨Q⟩ := exists_neckFrame 𝒟 𝒟₁
  obtain ⟨N, hNs, hN0, hNf⟩ := Q.exists_perturbation hJ0 𝒜 L
  obtain ⟨r, κ, ρ, hr, hrR, ε, hε, hgl⟩ := Q.exists_neckGluing hJ0 𝒜 L hnod hmk
  -- the conditions on the field
  have hOK : ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0, Q.FieldOK L u :=
    (𝒜.eventually_goodData L).and (Q.eventually_maps 𝒜 L)
  have hnp := Q.contDiffAt_newPar hJ0 𝒜 L
  obtain ⟨O₁, hO₁, O₂, hO₂, hO⟩ := mem_nhds_prod_iff.1 hNf
  have hlams : ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0, ContDiffAt ℝ ∞ (Q.lamN hJ0 𝒜 L) u := by
    have h1 : ∀ x, ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0, ContDiffAt ℝ ∞ (Q.lam hJ0 𝒜 L x) u := fun x => by
      filter_upwards [((Q.neck hJ0 x).eventually_outer 𝒜 L).eventually_nhds,
        ((Q.neck hJ0 (partner x)).eventually_outer 𝒜 L).eventually_nhds] with u a1 a2
      exact ((circInt (circK Q.R 0)).contDiff.contDiffAt.comp u ((Q.neck hJ0 x).contDiffAt_outer 𝒜 L a1)).mul
        ((circInt (circK Q.R 0)).contDiff.contDiffAt.comp u
          ((Q.neck hJ0 (partner x)).contDiffAt_outer 𝒜 L a2))
    filter_upwards [eventually_all.2 h1] with u hu
    exact contDiffAt_pi.2 fun e => hu _
  obtain ⟨Og, hOg, hgl⟩ := hgl.exists_mem
  have hP : ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0, (∀ᶠ w in 𝓝 u, Q.FieldOK L w) ∧ u ∈ Og ∧
      ContDiffAt ℝ ∞ (Q.lamN hJ0 𝒜 L) u ∧ u ∈ O₂ :=
    hOK.eventually_nhds.and (Filter.Eventually.and hOg (hlams.and hO₂))
  have hG : {q : 𝒜.FieldSpace × E | ((∀ᶠ w in 𝓝 q.1, Q.FieldOK L w) ∧ q.1 ∈ Og ∧
      ContDiffAt ℝ ∞ (Q.lamN hJ0 𝒜 L) q.1 ∧ q.1 ∈ O₂) ∧
        (∀ᶠ y in 𝓝 q.2, SmoothJ J y) ∧ 𝒟₁.AgreesOn (J q.2)} ∈ 𝓝 0 :=
    ((continuousAt_fst (p := ((0 : 𝒜.FieldSpace), (0 : E)))).eventually hP).and
      ((continuousAt_snd (p := ((0 : 𝒜.FieldSpace), (0 : E)))).eventually (hJ.eventually_nhds.and hag))
  obtain ⟨U, hUo, hU0, W₀, -, σ, hσ0, hσ⟩ := exists_perturbed_family (L := L) (𝒜 := 𝒜) hJ hrep hNs hN0 hG
  -- the functions
  let e : GluePar 𝒟 → AlmostComplexStructure E2 X.S × (X.nodes → ℂ) := fun t => (t.1.1, t.2.1)
  have he : Continuous e := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  let u : GluePar 𝒟 → 𝒜.FieldSpace := fun t => (σ (e t)).1
  let ν : GluePar 𝒟 → E := fun t => (σ (e t)).2
  let c' : GluePar 𝒟 → PlumbingPar X := fun t =>
    if h : ∀ e, ‖Q.newPar hJ0 𝒜 L t.2.1 (u t) e‖ < 1 then ⟨_, h⟩ else t.2
  let f : ∀ t : GluePar 𝒟, 𝒟.Glued t.2 → 𝒟₁.Glued (c' t) := fun t =>
    if h : ∃ g : 𝒟.Glued t.2 → 𝒟₁.Glued (c' t), ∀ p ∈ NeckGluing.lifts 𝒟 t.2 r,
      g (𝒟.proj t.2 p) = 𝒟₁.proj (c' t) (Q.glued hJ0 L t.2 (u t) p) then h.choose
    else fun _ => 𝒟₁.proj _ (Classical.arbitrary X.S)
  have he0 : e t₀ = (J 0, 0) := Prod.ext (ht₀.trans hJ0.symm) hc₀
  have hu0 : u t₀ = 0 := by change (σ (e t₀)).1 = 0; rw [he0, hσ0]; rfl
  have hν0 : ν t₀ = 0 := by change (σ (e t₀)).2 = 0; rw [he0, hσ0]; rfl
  -- the good parameters
  let V : Set (GluePar 𝒟) := {t | e t ∈ U ∧ (∀ i, ‖t.2.1 i‖ < ε) ∧ t.2.1 ∈ interior O₁}
  have hV : IsOpen V := by
    have h1 : IsOpen {t : GluePar 𝒟 | ∀ i, ‖t.2.1 i‖ < ε} := by
      have : {t : GluePar 𝒟 | ∀ i, ‖t.2.1 i‖ < ε} = ⋂ i, {t | ‖t.2.1 i‖ < ε} := by ext; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_lt
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).norm continuous_const
    exact (hUo.preimage he).inter (h1.inter
      (isOpen_interior.preimage (continuous_subtype_val.comp continuous_snd)))
  have ht₀V : t₀ ∈ V := ⟨by change e t₀ ∈ U; rw [he0]; exact hU0,
    fun i => by rw [hc₀]; simpa using hε, by rw [hc₀]; exact mem_interior_iff_mem_nhds.2 hO₁⟩
  -- the solutions
  have hsol : ∀ t ∈ V, Q.IsSolution hJ0 N L t.1.1 t.2.1 (u t) (ν t) := fun t ht => by
    obtain ⟨⟨⟨a1, -, -, a2⟩, -, a3⟩, a4, -⟩ := hσ _ ht.1
    exact ⟨a1.self_of_nhds.1, a4, fun i z hz => hO (mk_mem_prod (interior_subset ht.2.2) a2) i z hz,
      a1.self_of_nhds.2, t.1.2, a3⟩
  have hdat := fun t (ht : t ∈ V) => hgl _ (hσ _ ht.1).1.1.2.1 t.2 ht.2.1
  have hc' : ∀ t ∈ V, (c' t).1 = Q.newPar hJ0 𝒜 L t.2.1 (u t) := fun t ht => by
    have h1 : c' t = ⟨_, (hdat t ht).1⟩ := dif_pos (hdat t ht).1
    rw [h1]
  have hNG : ∀ t ∈ V, Q.GluedOK hJ0 L t.1.1 (J (ν t)) t.2 (c' t) (u t) r κ ρ := fun t ht =>
    (hdat t ht).2.2.2 (c' t) (hc' t ht) N _ _ (hsol t ht)
  have hf : ∀ (t) (ht : t ∈ V), ∃ φ : (𝒟.glueC t.2 t.1.1 t.1.2).Iso (𝒟₁.glueC (c' t) (J (ν t)) (hNG t ht).agrees'),
      (∀ ζ, φ.φ ζ = f t ζ) ∧ ∀ p ∈ NeckGluing.lifts 𝒟 t.2 r,
        f t (𝒟.proj t.2 p) = 𝒟₁.proj (c' t) (Q.glued hJ0 L t.2 (u t) p) := fun t ht => by
    obtain ⟨φ, hφ⟩ := NeckGluing.exists_iso (hNG t ht)
    have hex : ∃ g : 𝒟.Glued t.2 → 𝒟₁.Glued (c' t), ∀ p ∈ NeckGluing.lifts 𝒟 t.2 r,
      g (𝒟.proj t.2 p) = 𝒟₁.proj (c' t) (Q.glued hJ0 L t.2 (u t) p) := ⟨fun ζ => φ.φ ζ, hφ⟩
    have h1 : f t = hex.choose := dif_pos hex
    have h2 : ∀ p ∈ NeckGluing.lifts 𝒟 t.2 r,
        f t (𝒟.proj t.2 p) = 𝒟₁.proj (c' t) (Q.glued hJ0 L t.2 (u t) p) := by
      rw [h1]; exact hex.choose_spec
    refine ⟨φ, fun ζ => ?_, h2⟩
    obtain ⟨p, hp, rfl⟩ := (NeckGluing.isLiftMap (hNG t ht)).exists_good ζ
    have hp' := NeckGluing.goodLifts_sub (hNG t ht) hp
    exact (hφ p hp').trans (h2 p hp').symm
  refine ⟨ν, fun t => Q.lamN hJ0 𝒜 L (u t), c', f, hν0, fun p => ?_, ?_⟩
  · have hat : ∀ x, t₀.2.at' x = 0 := fun x => congrFun hc₀ (nodeOf x)
    obtain ⟨-, -, h1⟩ := hf t₀ ht₀V
    rw [h1 p fun x hx => absurd (hat x) hx, hu0, glued_zero Q hJ0 (fun x => ?_) hat]
    have h2 := ((hdat t₀ ht₀V).2.2.1 x 0 ⟨by rw [norm_zero]; linarith [Q.pos],
      fun hx => absurd (hat x) hx⟩).2
    rw [hat, zero_div] at h2
    have h3 : circQ Q.R 0 ((Q.neck hJ0 x).outer 𝒜 L (u t₀)) ≠ 0 := h2
    rwa [hu0] at h3
  filter_upwards [hV.mem_nhds ht₀V] with t ht
  obtain ⟨⟨⟨a1, -, a2, -⟩, a3, a4⟩, -, -, a5, a6⟩ := hσ _ ht.1
  have hσe : ContinuousAt (fun t => σ (e t)) t := ContinuousAt.comp (g := σ) a5 he.continuousAt
  have hue : ContinuousAt u t := hσe.fst
  have hVt := hV.mem_nhds ht
  have hNGe : ∀ᶠ t in 𝓝 t, Q.GluedOK hJ0 L t.1.1 (J (ν t)) t.2 (c' t) (u t) r κ ρ := by
    filter_upwards [hVt] with s hs using hNG s hs
  have hQe : ∀ᶠ t in 𝓝 t, ∀ x w, NeckAdm t.2 Q.R r x w → ‖t.2.at' x / w‖ < Q.R ∧
      circQ Q.R (t.2.at' x / w) ((Q.neck hJ0 x).outer 𝒜 L (u t)) ≠ 0 := by
    filter_upwards [hVt] with s hs using (hdat s hs).2.2.1
  have hfe : ∀ᶠ t in 𝓝 t, ∀ p ∈ NeckGluing.lifts 𝒟 t.2 r,
      f t (𝒟.proj t.2 p) = 𝒟₁.proj (c' t) (Q.glued hJ0 L t.2 (u t) p) := by
    filter_upwards [hVt] with s hs using (hf s hs).choose_spec.2
  refine
    { par := fun i => by rw [hc' t ht]; rfl
      ne := fun i => (hdat t ht).2.1 _
      iso := ⟨a4, (hf t ht).choose, (hf t ht).choose_spec.1⟩
      fix := fun p hp hpx => by
        have h1 : ∀ x, p ∉ 𝒟.cdisk x (3 * Q.R) := fun x hx =>
          hpx x (cdisk_mono (by linarith [Q.lt, Q.pos]) hx)
        rw [(hf t ht).choose_spec.2 p (NeckGluing.mem_lifts_of_off (hNG t ht) h1)]
        have h2 : Q.glued hJ0 L t.2 (u t) p = 𝒜.psi L (u t) p := NeckGluing.glueMap_off (hNG t ht) h1
        rw [h2, 𝒜.psi_eq_self _ hp]
      smoothJ := a3
      continuousAt := hσe.snd
      continuousAt_lam := ContinuousAt.comp (g := Q.lamN hJ0 𝒜 L) a2.continuousAt hue
      coreContinuousAt := coreContinuousAt_glued (T := GluePar 𝒟) (τ := fun t => t.1.1) (τ' := fun t => J (ν t))
        hnod continuousAt_snd hue a1 hNGe hQe hfe
      smooth := fun W _ _ _ τ w₀ hw hτ hc => ?_ }
  subst hw
  have hs := a6 W (fun w => (τ w).1.1) (fun w => (τ w).2.1) w₀ rfl hτ hc
  have hτc : ContinuousAt τ w₀ := (Topology.IsInducing.subtypeVal.continuousAt_iff.2 hτ.continuousAt).prodMk
    (Topology.IsInducing.subtypeVal.continuousAt_iff.2 hc.continuousAt)
  have hsole : ∀ᶠ w in 𝓝 w₀, Q.IsSolution hJ0 N L (τ w).1.1 (τ w).2.1 (u (τ w)) (ν (τ w)) := by
    filter_upwards [hτc.eventually hVt] with s hs using hsol _ hs
  exact ⟨hs.snd, ContDiffAt.comp w₀ (g := Q.lamN hJ0 𝒜 L) (f := fun w => u (τ w)) a2 hs.fst,
    coreSmoothAt_glued (N := N) (v := fun w => ν (τ w)) hnod hτ hs.snd a3 hc hs.fst a1 hsole
      (hτc.eventually hNGe) (hτc.eventually hQe) (hτc.eventually hfe)⟩

end Main

end GWMemoir.General
