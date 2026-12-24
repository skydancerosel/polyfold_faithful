import GWMemoir.General.TransitionGluedMap
import GWMemoir.General.FilledCRSectionLinearization
import GWMemoir.General.GoodFamilyOpen

/-!
# The points where the maps of a good family meet the slices

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 in the proof of Theorem 3.13.  Let
`D`, `D'` be good data with the finite sets `Σ`, `Σ'` and let `Φ₀ : α_{q₀} → α'_{q₀'}` be an isomorphism.  The map of
`α_{q₀}` is transversal at the point `Φ₀⁻¹(z')`, `z' ∈ Σ'`, to the slice `M'_{u'(z')}`.  By the implicit function
theorem there is for `q` near `q₀` a unique point `y_{z'}(q)` near `Φ₀⁻¹(z')` which the map of `α_q` maps into
`M'_{u'(z')}`, and it depends sc-smoothly on `q`.

* **`SurfScAt.exists_point`**: the implicit function theorem for families sc-smooth near a point and a slice;
* `GoodData.liftMap`: the lift `S → Q` of the map of `α_{(a,v,η)}`, defined for all `(a, v, η)` with `(a, v) ∈ O`, `η ∈ U`;
* **`GoodData.surfScAt_liftMap`**: it is sc-smooth in `(a, v, η)` near every non-nodal point;
* `GoodData.fam_u_pr`: on `α_q` it gives the map of the stable map.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

private instance finrankE2' : Fact (Module.finrank ℝ E2 = 2) := ⟨by simp [E2]⟩

/-! ## 1. The implicit function theorem -/

section Point

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach} {F : X 0 → S → Q} {x₀ : X 0} {y₀ : S}

/-- The orthogonal projection onto the complement of `H` is bijective on a complement of `H`. -/
lemma bijective_proj_of_isCompl {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {T : G →L[ℝ] E}
    (hT : Function.Injective T) {H : Submodule ℝ E} (h : IsCompl (LinearMap.range (T : G →ₗ[ℝ] E)) H) :
    Function.Bijective fun v => Hᗮ.orthogonalProjectionOnto (T v) := by
  have hker : ∀ e : E, Hᗮ.orthogonalProjectionOnto e = 0 ↔ e ∈ H := fun e => by
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
  refine ⟨fun v w hvw => ?_, fun e => ?_⟩
  · have h1 : T (v - w) ∈ H := by
      rw [← hker, map_sub, map_sub, sub_eq_zero]; exact hvw
    have h2 : T (v - w) = 0 := by
      have := h.disjoint.le_bot ⟨⟨v - w, rfl⟩, h1⟩
      exact this
    exact sub_eq_zero.1 (hT (h2.trans (map_zero T).symm))
  · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (h.sup_eq_top ▸ Submodule.mem_top (x := (e : E)))
    obtain ⟨v, rfl⟩ := ha
    refine ⟨v, ?_⟩
    have h1 : Hᗮ.orthogonalProjectionOnto b = 0 := (hker b).2 hb
    have h2 := congrArg Hᗮ.orthogonalProjectionOnto hab
    rw [map_add, h1, add_zero, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at h2
    exact h2

/-- **The implicit function theorem.**  Let `F(x) : S → Q` be sc-smooth near `(x₀, y₀)`, let `ψ` be a chart of `Q` and `H`
a linear subspace with `ψ(F(x₀)(y₀)) ∈ H`, such that `F(x₀)` is at `y₀` an immersion transversal to `H`.  Then for `x`
near `x₀` there is exactly one point `y(x)` near `y₀` with `ψ(F(x)(y(x))) ∈ H`, and it is sc-smooth in `x`. -/
theorem SurfScAt.exists_point (hF : SurfScAt (A := E2) (E := E) δ h0 hmono F x₀ y₀)
    {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hs : F x₀ y₀ ∈ ψ.source) {H : Submodule ℝ E} (hH : ψ (F x₀ y₀) ∈ H)
    {T : E2 →L[ℝ] E} (hd : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => ψ (F x₀ y)) y₀ T)
    (hinj : Function.Injective T) (hcompl : IsCompl (LinearMap.range (T : E2 →ₗ[ℝ] E)) H)
    {W : Set S} (hW : W ∈ 𝓝 y₀) :
    ∃ (N : Set (X 0)) (M : Set S) (ζ : X 0 → ℂ), IsOpen N ∧ x₀ ∈ N ∧ IsOpen M ∧ y₀ ∈ M ∧ M ⊆ W ∧
      IsScSmooth (F := ScBanach.const ℂ) N ζ ∧ ζ x₀ = toPlane (A := E2) y₀ y₀ ∧
      ∀ x ∈ N, ofPlane (A := E2) y₀ (ζ x) ∈ M ∧ F x (ofPlane (A := E2) y₀ (ζ x)) ∈ ψ.source ∧
        ψ (F x (ofPlane (A := E2) y₀ (ζ x))) ∈ H ∧
        ∀ y ∈ M, ψ (F x y) ∈ H → y = ofPlane (A := E2) y₀ (ζ x) := by
  set z₀ := toPlane (A := E2) y₀ y₀ with hz₀
  set Pr : E →L[ℝ] Hᗮ := Hᗮ.orthogonalProjectionOnto with hPr
  have hker : ∀ e : E, Pr e = 0 ↔ e ∈ H := fun e => by
    rw [hPr, Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
  have hc : IsScSmooth (F := ScBanach.const ℝ) (univ : Set (X 0)) fun _ => (0 : ℝ) :=
    isScSmooth_const_val (isScDomain_univ X) (0 : ℝ)
  -- the family in coordinates
  have k1 : SurfScAt (A := E2) (E := E) δ h0 hmono (fun x y => ψ (F x y)) x₀ y₀ := by
    refine hF.smooth isOpen_univ (mem_univ x₀) hc (Φ := fun w : (ℝ × S) × Q => ψ w.2) ?_
    have h1 : Tendsto (fun w : (ℝ × S) × Q => w.2) (𝓝 (((0 : ℝ), y₀), F x₀ y₀)) (𝓝 (F x₀ y₀)) :=
      continuousAt_snd
    filter_upwards [h1.eventually (ψ.open_source.mem_nhds hs)] with w hw
    exact ContMDiffAt.comp w (contMDiffAt_of_mem_maximalAtlas hψ hw) contMDiffAt_snd
  have k2 : ScAt δ h0 hmono (fun x z => Pr (ψ (F x (ofPlane (A := E2) y₀ z)))) x₀ z₀ :=
    (surfScAt_vec.1 k1).clm Pr
  have h00 : Pr (ψ (F x₀ (ofPlane (A := E2) y₀ z₀))) = 0 := by
    rw [hz₀, ofPlane_toPlane_self]; exact (hker _).2 hH
  -- the derivative
  have hb : Function.Bijective (fderiv ℝ (fun z => Pr (ψ (F x₀ (ofPlane (A := E2) y₀ z)))) z₀) := by
    set B : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (ofPlane (A := E2) y₀) z₀ with hB
    have hBi : Function.Injective B := injective_mfderiv_ofPlane y₀
    have hBs : Function.Bijective B := ⟨hBi, by
      have h1 : Module.finrank ℝ ℂ = Module.finrank ℝ E2 := by
        rw [Complex.finrank_real_complex]; exact finrankE2'.out.symm
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h1 (f := (B : ℂ →ₗ[ℝ] E2))).1 hBi⟩
    have d1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (ofPlane (A := E2) y₀) z₀ B :=
      ((contMDiffAt_ofPlane (A := E2) y₀).self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt
    have d2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => ψ (F x₀ y)) (ofPlane (A := E2) y₀ z₀) T := by
      rw [hz₀, ofPlane_toPlane_self]; exact hd
    have d3 : HasFDerivAt (fun z => ψ (F x₀ (ofPlane (A := E2) y₀ z))) (T.comp B) z₀ :=
      hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp (g := fun y => ψ (F x₀ y)) (f := ofPlane (A := E2) y₀) z₀ d2 d1)
    have d4 : HasFDerivAt (fun z => Pr (ψ (F x₀ (ofPlane (A := E2) y₀ z)))) (Pr.comp (T.comp B)) z₀ :=
      Pr.hasFDerivAt.comp z₀ d3
    rw [d4.fderiv]
    exact (bijective_proj_of_isCompl hinj hcompl).comp hBs
  -- the neighbourhoods
  have hsrc : ∀ᶠ w : X 0 × S in 𝓝 (x₀, y₀), F w.1 w.2 ∈ ψ.source := hF.1.eventually (ψ.open_source.mem_nhds hs)
  obtain ⟨N₁, hN₁, M₁, hM₁, hNM⟩ := mem_nhds_prod_iff.1 hsrc
  obtain ⟨N₂, hN₂s, hN₂, hxN₂⟩ := _root_.mem_nhds_iff.1 hN₁
  obtain ⟨W', hW's, hW', hyW'⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem hW hM₁)
  set O := (extChartAt 𝓘(ℝ, E2) y₀).source with hO
  have hOo : IsOpen O := isOpen_extChartAt_source y₀
  have hyO : y₀ ∈ O := mem_extChartAt_source y₀
  have hev : ∀ᶠ z in 𝓝 z₀, toPlane (A := E2) y₀ (ofPlane (A := E2) y₀ z) = z ∧ ofPlane (A := E2) y₀ z ∈ W' ∩ O :=
    (eventually_toPlane_ofPlane y₀).and ((tendsto_ofPlane y₀).eventually ((hW'.inter hOo).mem_nhds ⟨hyW', hyO⟩))
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨N, ε, ζ, hN, hxN, hε, hεε₀, hζ, hζ0, hall⟩ := k2.exists_zero h00 hb hε₀
  have htc : ContinuousOn (toPlane (A := E2) y₀) O :=
    (planeC E2).continuous.comp_continuousOn (continuousOn_extChartAt y₀)
  have hMo : IsOpen (O ∩ toPlane (A := E2) y₀ ⁻¹' ball z₀ ε) := htc.isOpen_inter_preimage hOo isOpen_ball
  refine ⟨N ∩ N₂, (O ∩ toPlane (A := E2) y₀ ⁻¹' ball z₀ ε) ∩ W', ζ, hN.inter hN₂, ⟨hxN, hxN₂⟩,
    hMo.inter hW', ⟨⟨hyO, mem_ball_self hε⟩, hyW'⟩, fun y hy => (hW's hy.2).1,
    IsScSmooth.of_subset (isScDomain_open (hN.inter hN₂)) inter_subset_left hζ, hζ0, fun x hx => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hall x hx.1
  obtain ⟨b1, b2, b3⟩ := hball _ (ball_subset_ball hεε₀ a1)
  have b4 : F x (ofPlane (A := E2) y₀ (ζ x)) ∈ ψ.source :=
    hNM (Set.mk_mem_prod (hN₂s hx.2) (hW's b2).2)
  refine ⟨⟨⟨b3, by rw [mem_preimage, b1]; exact a1⟩, b2⟩, b4, (hker _).1 a2,
    fun y hy hyH => ?_⟩
  have h1 : ofPlane (A := E2) y₀ (toPlane (A := E2) y₀ y) = y := ofPlane_toPlane hy.1.1
  have h2 := a3 (toPlane (A := E2) y₀ y) hy.1.2 (by
    change Pr (ψ (F x (ofPlane (A := E2) y₀ (toPlane (A := E2) y₀ y)))) = 0
    rw [h1]; exact (hker _).2 hyH)
  rw [← h2, h1]

end Point

/-! ## 2. The lifts of the maps of a good family -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α α' : StableMap om m 3 (δ 0)}

namespace GoodData

section Lift

variable (D : GoodData α)

open Classical in
/-- The gluing parameter `a` of `(a, v, η)`, and `0` if `|a| < 1/2` does not hold. -/
def glOn (p : D.ParSp 0) : GluingPar α.dom :=
  if h : ∀ e, ‖(p.1 : α.dom.nodes → ℂ) e‖ < 1 / 2 then ⟨p.1, h⟩ else ⟨0, fun _ => by simp⟩

variable {D}

lemma glOn_val {p : D.ParSp 0} (hp : p ∈ D.parOpen) : (D.glOn p).1 = p.1 := by
  have h : ∀ e, ‖(p.1 : α.dom.nodes → ℂ) e‖ < 1 / 2 := (D.family.subset hp.1).1
  have h1 : D.glOn p = ⟨p.1, h⟩ := dif_pos h
  exact congrArg Subtype.val h1

variable {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}

lemma params_subset (q : D.params o hβ) : q.1 ∈ D.parOpen := ⟨par_mem q, sec_mem_U q⟩

lemma glOn_eq (q : D.params o hβ) : D.glOn q.1 = gl q := Subtype.ext (glOn_val (params_subset q))

variable (D) in
/-- **The lift `S → Q` of the map `⊕_a exp_u(η)`** of `α_{(a, v, η)}`. -/
def liftMap (β : ℝ → ℝ) (p : D.ParSp 0) : α.dom.S → Q :=
  D.𝒟.preGlue (D.glOn p).toPlumbing β D.ψ (expMap D.L α.u (D.secOf p))

/-- **On `α_q` it gives the map of the stable map.** -/
lemma fam_u_pr (hT : SmallDiskStructure.TorusConstituents α.dom) (q : D.params o hβ) {y : α.dom.S}
    (hy : y ∈ D.𝒟.dom (gl q).toPlumbing) : (fam hT q).u (pr hT q y) = D.liftMap β q.1 y := by
  refine (SmallDiskStructure.gluedMap_proj hβ (SmallDiskStructure.glueCharts_expMap (small_secOf q)) hy).trans ?_
  rw [liftMap, glOn_eq]

lemma isScSmooth_gluing : IsScSmooth (F := ScBanach.const (α.dom.nodes → ℂ)) D.parOpen fun p : D.ParSp 0 => p.1 :=
  (ScBanach.prodFstOp _ _).isScSmooth (isScDomain_open D.isOpen_parOpen)

lemma isScSmooth_def : IsScSmooth (F := ScBanach.const D.family.𝔡.E) D.parOpen
    fun p : D.ParSp 0 => p.2.1 :=
  ((ScBanach.prodFstOp D.Vsp D.Eu).comp
    (ScBanach.prodSndOp (ScBanach.const (α.dom.nodes → ℂ)) (D.Vsp.prod D.Eu))).isScSmooth
      (isScDomain_open D.isOpen_parOpen)

lemma isScSmooth_section : IsScSmooth D.parOpen fun p : D.ParSp 0 => D.incE p.2.2 := by
  have hdom := isScDomain_open D.isOpen_parOpen
  have h1 := (D.isScOperator_incE.toScOperator).comp ((ScBanach.prodSndOp D.Vsp D.Eu).comp
    (ScBanach.prodSndOp (ScBanach.const (α.dom.nodes → ℂ)) (D.Vsp.prod D.Eu)))
  refine IsScSmooth.congr hdom (fun p _ => ?_) (((D.isScOperator_incE.toScOperator).comp
    ((ScBanach.prodSndOp D.Vsp D.Eu).comp (ScBanach.prodSndOp (ScBanach.const (α.dom.nodes → ℂ))
      (D.Vsp.prod D.Eu)))).isScSmooth hdom)
  exact congrArg (fun T : D.Eu 0 →L[ℝ] D.centre.sections 0 => T p.2.2) D.isScOperator_incE.toScOperator_zero

include hβ in
/-- **The lift is sc-smooth in the parameters** near every non-nodal point. -/
theorem surfScAt_liftMap {p₀ : D.ParSp 0} (hp : p₀ ∈ D.parOpen) {y : α.dom.S}
    (hy : y ∈ D.𝒟.dom (D.glOn p₀).toPlumbing) (hn : y ∉ nodalPts α.dom) :
    SurfScAt (A := E2) (E := E) δ D.centre.pos.le D.centre.mono (D.liftMap β) p₀ y := by
  refine SmallDiskStructure.surfScAt_preGlue D.isOpen_parOpen hp isScSmooth_gluing
    (C := fun a e => gluingConst (a e)) (contDiff_pi.2 fun e => contDiff_gluingConst.comp (contDiff_apply ℝ ℂ e))
    (c := fun p => (D.glOn p).toPlumbing) (fun p hp => ?_) (longNecks_toPlumbing _) hβ
    (fun p hp => SmallDiskStructure.glueCharts_expMap (D.small _ hp.2)) (fun y hy => ?_) hy hn
  · funext e
    change gluingConst ((D.glOn p).1 e) = _
    rw [glOn_val hp]
  · exact HolAtlas.surfScAt_expMap D.centre D.isOpen_parOpen isScSmooth_section hp hy (D.inDomain _ hp.2 y)

end Lift

/-! ## 3. Lemma 3.15 -/

section Points

variable {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom} {o' : NodeOrder α'.dom} {β β' : ℝ → ℝ}
  {hβ : IsCutoff β} {hβ' : IsCutoff β'} (hT : SmallDiskStructure.TorusConstituents α.dom)
  (hT' : SmallDiskStructure.TorusConstituents α'.dom) {q₀ : D.params o hβ} {q₀' : D'.params o' hβ'}
  (Φ₀ : StableMap.Iso (fam hT q₀) (fam hT' q₀'))

/-- A non-nodal point of `S'` which survives the gluing is the image of a non-nodal point of `S`. -/
lemma exists_preimage {z' : α'.dom.S} (hz : z' ∈ D'.𝒟.dom (gl q₀').toPlumbing) (hn : z' ∉ nodalPts α'.dom) :
    ∃ y₀ ∈ D.𝒟.dom (gl q₀).toPlumbing, y₀ ∉ nodalPts α.dom ∧ Φ₀.φ.φ (pr hT q₀ y₀) = pr hT' q₀' z' := by
  obtain ⟨y₀, h1, h2⟩ := exists_pr hT (Φ₀.φ.symm.φ (pr hT' q₀' z'))
  have h3 : Φ₀.φ.φ (pr hT q₀ y₀) = pr hT' q₀' z' := by rw [h2]; exact Φ₀.φ.apply_symm_apply _
  refine ⟨y₀, h1, fun hy => ?_, h3⟩
  have h4 : pr hT q₀ y₀ ∈ nodalPts (fam hT q₀).dom :=
    (SmallDiskStructure.mem_nodalPts_glueC (agreesOn_str q₀)).2
      ⟨⟨y₀, hy⟩, (SmallDiskStructure.nodal_mem_dom_iff ⟨y₀, hy⟩).1 h1, rfl⟩
  have h5 := (nodalMap Φ₀.φ ⟨_, h4⟩).2
  rw [nodalMap_coe, h3] at h5
  obtain ⟨y, h0, hy'⟩ := (SmallDiskStructure.mem_nodalPts_glueC (agreesOn_str q₀')).1 h5
  exact hn ((SmallDiskStructure.proj_nodal_eq_iff h0 hz).1 hy' ▸ y.2)

lemma bijective_of_injective_plane {B : E2 →L[ℝ] E2} (hi : Function.Injective B) : Function.Bijective B :=
  ⟨hi, (LinearMap.injective_iff_surjective (f := (B : E2 →ₗ[ℝ] E2))).1 hi⟩

/-- A local lift of an isomorphism `α_{q₀} → α'_{q₀'}` near a point, with its differential. -/
lemma exists_isoLift {y₀ : α.dom.S} (hy : y₀ ∈ D.𝒟.dom (gl q₀).toPlumbing) {z' : α'.dom.S}
    (hz : z' ∈ D'.𝒟.dom (gl q₀').toPlumbing) (h : Φ₀.φ.φ (pr hT q₀ y₀) = pr hT' q₀' z') :
    ∃ (l : α.dom.S → α'.dom.S) (B : E2 →L[ℝ] E2), HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) l y₀ B ∧
      Function.Bijective B ∧ l y₀ = z' ∧ ∀ᶠ y in 𝓝 y₀, y ∈ D.𝒟.dom (gl q₀).toPlumbing ∧
        l y ∈ D'.𝒟.dom (gl q₀').toPlumbing ∧ Φ₀.φ.φ (pr hT q₀ y) = pr hT' q₀' (l y) := by
  set F : α.dom.S → D'.𝒟.Glued (gl q₀').toPlumbing := fun y => Φ₀.φ.φ (pr hT q₀ y) with hF
  set e := GluingRel.loc (G := D'.𝒟.plumb (gl q₀').toPlumbing) hz with he
  have hFc : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ F y₀ :=
    ContMDiffAt.comp y₀ Φ₀.φ.φ.contMDiff.contMDiffAt
      (GluingRel.contMDiffAt_proj (G := D.𝒟.plumb (gl q₀).toPlumbing) hy)
  have hFz : F y₀ = pr hT' q₀' z' := h
  have hls : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ e.symm (F y₀) := by
    rw [hFz]; exact GluingRel.contMDiffAt_loc_symm (G := D'.𝒟.plumb (gl q₀').toPlumbing) hz
  have hl0 : e.symm (F y₀) = z' := by
    rw [hFz]; exact GluingRel.loc_symm_proj (G := D'.𝒟.plumb (gl q₀').toPlumbing) hz
  have hlc : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y => e.symm (F y)) y₀ :=
    ContMDiffAt.comp y₀ hls hFc
  have hFt : F y₀ ∈ e.target := by
    rw [hFz]; exact GluingRel.mem_loc_target (G := D'.𝒟.plumb (gl q₀').toPlumbing) hz
  have hev : ∀ᶠ y in 𝓝 y₀, y ∈ D.𝒟.dom (gl q₀).toPlumbing ∧
      e.symm (F y) ∈ D'.𝒟.dom (gl q₀').toPlumbing ∧ F y = pr hT' q₀' (e.symm (F y)) := by
    filter_upwards [(D.𝒟.plumb (gl q₀).toPlumbing).isOpen_dom.mem_nhds hy,
      hFc.continuousAt.eventually (e.open_target.mem_nhds hFt)] with y h1 h2
    exact ⟨h1, GluingRel.loc_source_subset (G := D'.𝒟.plumb (gl q₀').toPlumbing) hz (e.map_target h2),
      (GluingRel.proj_loc_symm (G := D'.𝒟.plumb (gl q₀').toPlumbing) hz h2).symm⟩
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => e.symm (F y)) y₀ :=
    hlc.mdifferentiableAt (by simp)
  refine ⟨fun y => e.symm (F y), _, hd.hasMFDerivAt, ?_, hl0, hev⟩
  have h1 : Function.Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F y₀) := by
    have hp := (GluingRel.mfderiv_proj_bijective (G := D.𝒟.plumb (gl q₀).toPlumbing) hy).1
    have hm := (GluingRel.mdifferentiableAt_proj (G := D.𝒟.plumb (gl q₀).toPlumbing) hy)
    have hc := mfderiv_comp y₀ (Φ₀.φ.φ.contMDiff.mdifferentiable (by simp) _) hm
    intro a b hab
    have hab' := (congrArg (fun L => L a) hc).symm.trans (hab.trans (congrArg (fun L => L b) hc))
    exact hp ((Φ₀.φ.φ.mfderivToContinuousLinearEquiv (by simp) _).injective hab')
  have h2 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => pr hT' q₀' (e.symm (F y))) y₀) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F y₀ :=
    Filter.EventuallyEq.mfderiv_eq (hev.mono fun y hy => hy.2.2.symm)
  have hp' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (pr hT' q₀') (e.symm (F y₀)) := by
    rw [hl0]; exact GluingRel.mdifferentiableAt_proj (G := D'.𝒟.plumb (gl q₀').toPlumbing) hz
  have h3 := mfderiv_comp y₀ hp' hd
  have hi : Function.Injective ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => e.symm (F y)) y₀ : E2 →L[ℝ] E2)) := by
    intro a b hab
    refine h1 ?_
    have k := fun a => (congrArg (fun L : E2 →L[ℝ] E2 => L a) h2).symm.trans (congrArg (fun L : E2 →L[ℝ] E2 => L a) h3)
    exact (k a).trans ((congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (pr hT' q₀') (e.symm (F y₀))) hab).trans (k b).symm)
  exact bijective_of_injective_plane hi

/-- **Memoir Lemma 3.15.**  Let `Φ₀ : α_{q₀} → α'_{q₀'}` be an isomorphism, `z' ∈ Σ'` and `y₀` the point of
`S` with `Φ₀[y₀] = [z']`.  For `q` near `q₀` the lift of the map of `α_q` meets `M'_{u'(z')}` near `y₀`
in exactly one point `y(q)`, and `y(q)` depends sc-smoothly on `q`. -/
theorem exists_slicePoint [T2Space Q] {z' : α'.dom.S} (hz' : z' ∈ D'.stabSet) {y₀ : α.dom.S}
    (hy : y₀ ∈ D.𝒟.dom (gl q₀).toPlumbing) (hn : y₀ ∉ nodalPts α.dom)
    (h : Φ₀.φ.φ (pr hT q₀ y₀) = pr hT' q₀' z') {W : Set α.dom.S} (hW : W ∈ 𝓝 y₀) :
    ∃ (N : Set (D.ParSp 0)) (M : Set α.dom.S) (ζ : D.ParSp 0 → ℂ), IsOpen N ∧ q₀.1 ∈ N ∧ N ⊆ D.parOpen ∧
      IsOpen M ∧ y₀ ∈ M ∧ M ⊆ W ∧ IsScSmooth (F := ScBanach.const ℂ) N ζ ∧
      ζ q₀.1 = toPlane (A := E2) y₀ y₀ ∧ ∀ p ∈ N, ofPlane (A := E2) y₀ (ζ p) ∈ M ∧
        D.liftMap β p (ofPlane (A := E2) y₀ (ζ p)) ∈ D'.T.slice (α'.u z') ∧
        ∀ y ∈ M, D.liftMap β p y ∈ D'.T.slice (α'.u z') → y = ofPlane (A := E2) y₀ (ζ p) := by
  have hw : α'.u z' ∈ sliceValues α' D'.stabSet := TargetCharts.value_mem hz'
  set ψ := D'.T.chart (α'.u z') with hψd
  have hψs : IsSmoothChart E ψ := D'.T.smooth _ hw
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q :=
    (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).2 ⟨hψs.smooth, hψs.smooth_symm⟩
  have hdisc := mem_chartDisc_self (D := D') hz'
  have hoff : z' ∉ D'.𝒟.union := disjoint_left.1 (D'.disc_off z' hz') hdisc
  have hzd : z' ∈ D'.𝒟.dom (gl q₀').toPlumbing := mem_dom_of_notMem_union q₀' hoff
  obtain ⟨l, B, hB, hBb, hl0, hl⟩ := exists_isoLift hT hT' Φ₀ hy hzd h
  set v : α'.dom.S → Q := expMap D'.L α'.u (D'.secOf q₀'.1) with hv
  have hvz : v z' ∈ D'.T.slice (α'.u z') := expMap_mem_slice q₀'.1 hz'
  have hUo : IsOpen (D'.𝒟.union)ᶜ :=
    (isClosed_iUnion_of_finite fun x => SmallDiskStructure.isClosed_cdisk x le_rfl).isOpen_compl
  have hlu : ∀ᶠ y in 𝓝 y₀, D.liftMap β q₀.1 y = v (l y) := by
    have hlc : Tendsto l (𝓝 y₀) (𝓝 z') := hl0 ▸ hB.continuousAt
    filter_upwards [hl, hlc.eventually (hUo.mem_nhds hoff)] with y h1 h2
    rw [← fam_u_pr hT q₀ h1.1, ← Φ₀.comm, h1.2.2]
    exact SmallDiskStructure.gluedMap_expMap_core hβ' (small_secOf q₀') fun x _ hx =>
      h2 (SmallDiskStructure.mem_union.2 ⟨x, SmallDiskStructure.disk_subset_cdisk _ _ hx⟩)
  have h0 : D.liftMap β q₀.1 y₀ = v z' := by rw [hlu.self_of_nhds, hl0]
  obtain ⟨hsd, -⟩ := D'.slice_U _ (sec_mem_U q₀') z' hz'
  have hvd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v z' :=
    mdifferentiableAt_of_mfderiv_injective (hsd.immersion z' hdisc)
  have hD := D'.T.bijective_dAt hw hvz.1
  have hcomp : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => ψ (D.liftMap β q₀.1 y)) y₀
      ((dAt ψ (v z') : E →L[ℝ] E).comp ((dAt v z' : E2 →L[ℝ] E).comp B)) := by
    have a1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => v (l y)) y₀ ((dAt v z' : E2 →L[ℝ] E).comp B) :=
      HasMFDerivAt.comp (g := v) (f := l) y₀ (hl0.symm ▸ hvd.hasMFDerivAt) hB
    have a2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => ψ (v (l y))) y₀
        ((dAt ψ (v z') : E →L[ℝ] E).comp ((dAt v z' : E2 →L[ℝ] E).comp B)) :=
      HasMFDerivAt.comp (g := ψ) (f := fun y => v (l y)) y₀
        (hl0.symm ▸ (hψs.mdiff hvz.1).hasMFDerivAt) a1
    exact a2.congr_of_eventuallyEq (hlu.mono fun y hy => congrArg ψ hy)
  obtain ⟨N, M, ζ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := SurfScAt.exists_point
    (surfScAt_liftMap (hβ := hβ) (params_subset q₀) ((glOn_eq q₀).symm ▸ hy) hn) hψ (h0 ▸ hvz.1)
    (H := D'.T.subspace (α'.u z')) (h0 ▸ hvz.2) hcomp
    (hD.1.comp ((hsd.immersion z' hdisc).comp hBb.1)) (by
      have k1 := (isCompl_map_iff_comap hD _ _).2 (hsd.transversal z' hdisc)
      convert k1 using 1
      ext e
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨_, ⟨B x, rfl⟩, rfl⟩
      · rintro ⟨-, ⟨x, rfl⟩, rfl⟩
        obtain ⟨x', rfl⟩ := hBb.2 x
        exact ⟨x', rfl⟩) hW
  refine ⟨N ∩ D.parOpen, M, ζ, h1.inter D.isOpen_parOpen, ⟨h2, params_subset q₀⟩, inter_subset_right,
    h3, h4, h5, h6.of_subset (isScDomain_open (h1.inter D.isOpen_parOpen)) inter_subset_left, h7,
    fun p hp => ?_⟩
  obtain ⟨k1, k2, k3, k4⟩ := h8 p hp.1
  exact ⟨k1, ⟨k2, k3⟩, fun y hy hs => k4 y hy hs.2⟩

end Points

end GoodData

end GWMemoir.General
