import SFT.Building.BundleTransitionRules
import SFT.Building.BundleTransitionLift

/-!
# The rules for the transported forms on the core

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 11.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, the proof of
Proposition 3.39; blueprint for the stable buildings, 14.5.

Let `Φ_t : Ψ(p(t)) → Ψ'(p'(t))` be a core-smooth family of isomorphisms in the parameters `θ(t)`. The transport of the forms depends on the finitely many parameters
`(θ, a, a', v, v')`, where `a`, `a'` are the gluing parameters and `v`, `v'` the parameters of the complex structures.

* `pars`: these parameters.
* `TransRel`: the relation between a form `η` over `Ψ(p)` and the transported form `η'` over `Ψ'(p')`: at corresponding points with `s < R/2 + 1`, `η'(χ' v') = η(χ v)`.
* `eventually_strJ`: the maps `χ_v` are smooth in `v` and injective near the points of the chart.
* **`isLocalRule_core`**: a local rule near every point of `S'` which is used for the glued surface and is neither nodal nor a puncture.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- **The family of maps `χ_{v(q)} ∘ T G_q ∘ χ'⁻¹_{v'(q)}`** is smooth. -/
theorem smoothTangent_change {S S' : NodedSurface} {P V V' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
    {κ : V → AlmostComplexStructure E2 S.S} {κ' : V' → AlmostComplexStructure E2 S'.S} {τ : P → V} {τ' : P → V'} (hτ : ContDiff ℝ ∞ τ) (hτ' : ContDiff ℝ ∞ τ') {q₀ : P} {y₀ : S'.S}
    (hκ : ∀ᶠ v in 𝓝 (τ q₀), SmoothJ κ v) (hκ' : ∀ᶠ v in 𝓝 (τ' q₀), SmoothJ κ' v) (hi : ∀ᶠ v in 𝓝 (τ' q₀), ∀ y, Injective (shiftJ S'.j (κ' v) y)) {G : P × S'.S → S.S}
    (hG : ∀ᶠ y in 𝓝 (q₀, y₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G y) :
    SmoothTangent (A := E2) (A₁ := E2) G (fun q => (shiftJ S.j (κ (τ q.1)) (G q)).comp ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => G (q.1, y)) q.2).comp (shiftInv S'.j (κ' (τ' q.1)) q.2))) q₀ y₀ := by
  have h1 := smoothTangent_shiftInv (j := S'.j) (κ := κ') (τ := τ') (p₀ := q₀) (y₀ := y₀) hτ' hκ' hi
  have h2 := SmoothTangent.mfderiv (A := E2) (A₁ := E2) hG
  have h3 : SmoothTangent (A := E2) (A₁ := E2) G (fun q => (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => G (q.1, y)) q.2).comp (shiftInv S'.j (κ' (τ' q.1)) q.2)) q₀ y₀ :=
    SmoothTangent.comp (A := E2) (A₁ := E2) (A₂ := E2) (G := G) (R := fun q => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => G (q.1, y)) q.2) (G' := fun q : P × S'.S => q.2) (R' := fun q => shiftInv S'.j (κ' (τ' q.1)) q.2)
      h2 h1 (Eventually.of_forall fun _ => contMDiffAt_snd)
  have h4 : SmoothTangent (A := E2) (A₁ := E2) (fun q : P × S.S => q.2) (fun q => shiftJ S.j (κ (τ q.1)) q.2) q₀ (G (q₀, y₀)) := smoothTangent_shiftJ hτ hκ
  exact SmoothTangent.comp (A := E2) (A₁ := E2) (A₂ := E2) (G := fun q : P × S.S => q.2) (R := fun q => shiftJ S.j (κ (τ q.1)) q.2) (G' := G)
    (R' := fun q => (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => G (q.1, y)) q.2).comp (shiftInv S'.j (κ' (τ' q.1)) q.2)) h4 h3 hG

namespace ChartData

/-- The surface before gluing. -/
abbrev Srf (X : ChartData δ) : NodedSurface := NodedSurface.sigma X.Y

/-- The points with weights. -/
abbrev Wt (X : ChartData δ) : EndSystem X.Srf := endSystem δ X.hB

/-- The necks. -/
abbrev Nk (X : ChartData δ) : X.Wt.Necks X.Srf.nodes := X.𝓕.𝔅.necks X.hB

/-- The parameters `v` of the complex structures. -/
abbrev VS (X : ChartData δ) : Type := ∀ c, (X.𝓕.S.G c).𝔡.E

/-- The complex structure `j(v)` of the surface before gluing. -/
def strJ (X : ChartData δ) (v : X.VS) : AlmostComplexStructure E2 X.Srf.S := (MultiDisks.withK fun c => (X.𝓕.S.G c).𝔡.j (v c)).j

variable {X X' : ChartData δ}

theorem withK_str {p : X.Sp 0} (hp : p ∈ X.O) : (MultiDisks.withK (X.str p)).j = X.strJ p.2 := by
  have h : X.str p = fun c => (X.𝓕.S.G c).𝔡.j (p.2 c) := funext fun c => congrArg (fun q : (X.𝓕.S.G c).Param => (X.𝓕.S.G c).𝔡.j q.2) (optO_val _ ((X.goodAt hp).param c))
  rw [h]; rfl

/-- The points `(x, v)`, `v` near `v₀`, are points of the chart if `(x, v₀)` is one. -/
theorem eventually_mem_O {p : X.Sp 0} (hp : p ∈ X.O) : ∀ᶠ v : X.VS in 𝓝 p.2, ((p.1, v) : X.Sp 0) ∈ X.O := by
  have h1 : Tendsto (fun v : X.VS => ((p.1, v) : X.Sp 0)) (𝓝 p.2) (𝓝 p) := tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [h1.eventually (X.isOpen_U.mem_nhds (O_subset hp))] with v hv
  have h2 := mem_O_iff.1 hp
  exact mem_O_iff.2 ⟨⟨hv, h2.1.2⟩, h2.2⟩

theorem mem_V {p : X.Sp 0} (hp : p ∈ X.O) (c : X.I) : p.2 c ∈ (X.𝓕.S.G c).𝔡.V := ((X.𝓕.T.F c).subset ((X.goodAt hp).param c)).2

/-- **The structures `j(v)` are smooth in `v`, and `χ_v` is injective**, for `v` near the parameter of a point of the chart. -/
theorem eventually_strJ (D : X.FormData) {p : X.Sp 0} (hp : p ∈ X.O) : ∀ᶠ v : X.VS in 𝓝 p.2, SmoothJ X.strJ v ∧ ∀ y, Injective (shiftJ X.Srf.j (X.strJ v) y) := by
  filter_upwards [eventually_mem_O hp] with v hv
  refine ⟨smoothFamilyAt_sigma (A := fun c (v : X.VS) => ((X.𝓕.S.G c).𝔡.j (v c)).J) fun c y => ?_, fun y => ?_⟩
  · have h4 : ContMDiffAt (𝓘(ℝ, X.VS).prod 𝓘(ℝ, E2)) (𝓘(ℝ, (X.𝓕.S.G c).𝔡.E).prod 𝓘(ℝ, E2)) ∞ (fun z : X.VS × (X.Y c).S => (z.1 c, z.2)) (v, y) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun c => (X.𝓕.S.G c).𝔡.E) c).contMDiff.contMDiffAt.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd
    exact ContMDiffAt.comp (v, y) ((X.𝓕.S.G c).𝔡.smooth (v c) (mem_V hv c) y) h4
  · have h1 := (D.good _ hv).inj y
    rwa [withK_str hv] at h1

/-! ## 1. The relation between the forms -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v)

/-- **The transported form**: `η`, `η'` are anti-linear, and at corresponding points with `s < R/2 + 1`, `η'(χ' v') = η(χ v)`. -/
structure TransRel (J₀ : F →L[ℝ] F) {p : X.Sp 0} {p' : X'.Sp 0} {hp : p ∈ X.O} {hp' : p' ∈ X'.O} (Φ : Building.Iso (glued p hp) (glued p' hp')) (η : X.Srf.S → E2 →L[ℝ] F) (η' : X'.Srf.S → E2 →L[ℝ] F) : Prop where
  anti : ∀ y v, η y (X.Srf.j.J y v) = -J₀ (η y v)
  anti' : ∀ y v, η' y (X'.Srf.j.J y v) = -J₀ (η' y v)
  zero' : ∀ y ∈ X'.Wt.pts, η' y = 0
  val : ∀ y ∉ X.Wt.pts, y ∈ X.Nk.mid (hatPar p.1) → ∀ y' ∈ X'.Nk.mid (hatPar p'.1), ∀ v v', Corr Φ y y' v v' → η' y' (shiftJ X'.Srf.j (X'.strJ p'.2) y' v') = η y (shiftJ X.Srf.j (X.strJ p.2) y v)

/-- Corresponding points are punctures or nodal points at the same time. -/
theorem pts_iff (D : X.FormData) (D' : X'.FormData) {p : X.Sp 0} {p' : X'.Sp 0} {hp : p ∈ X.O} {hp' : p' ∈ X'.O} (Φ : Building.Iso (glued p hp) (glued p' hp')) {y : X.Srf.S} {y' : X'.Srf.S}
    (hy : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) (hy' : y' ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p'.1)) (h : Φ.φ.φ (pr p y) = pr p' y') : y ∈ X.Wt.pts ↔ y' ∈ X'.Wt.pts := by
  have n1 := neckGluing_building X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) (mem_hatDom hp) (D.good p hp).free (isBuilding hp)
  have n2 := neckGluing_building X'.𝓕.𝔅 X'.L X'.hB (X'.𝓕.agrees_parO p') (mem_hatDom hp') (D'.good p' hp').free (isBuilding hp')
  rw [← below_eq_dom X.𝓕.𝔅 X.hB (mem_hatDom hp)] at hy
  rw [← below_eq_dom X'.𝓕.𝔅 X'.hB (mem_hatDom hp')] at hy'
  refine (n1.pts y hy).symm.trans (Iff.trans ?_ (n2.pts y' hy'))
  have h1 := ((Φ.isoAlong (d := δ)).pts (pr p y)).symm
  rw [h] at h1
  exact h1

/-! ## 2. The parameters -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The space of the parameters `((θ, a), (a', (v, v')))`. -/
abbrev Pars (P : Type) (X X' : ChartData δ) : Type := (P × (X.Srf.nodes → ℂ)) × ((X'.Srf.nodes → ℂ) × (X.VS × X'.VS))

variable {T : Type*} [TopologicalSpace T] {θ : T → P} {p : T → X.Sp 0} {p' : T → X'.Sp 0}

variable (θ p p') in
/-- The parameters of `Φ_t`. -/
def pars (t : T) : Pars P X X' := ((θ t, hatPar (p t).1), (hatPar (p' t).1, ((p t).2, (p' t).2)))

variable {t₀ : T} {hp : ∀ t, p t ∈ X.O} {hp' : ∀ t, p' t ∈ X'.O} {Φ : ∀ t, Building.Iso (glued (p t) (hp t)) (glued (p' t) (hp' t))}

/-- The set of the points of `S'` with `s < R/2 + 1`. -/
def midSet (p' : T → X'.Sp 0) (t : T) : Set X'.Srf.S := X'.Nk.mid (hatPar (p' t).1)

/-! ## 3. The core -/

variable {h0 : 0 ≤ (δ.δ 0).δ none} {hmono : StrictMono fun m => (δ.δ m).δ none}

/-- **The rule near a point of the core.** -/
theorem isLocalRule_core (D : X.FormData) (D' : X'.FormData) (hθ : ContinuousAt (pars θ p p') t₀) (hΦ : SmoothFamilyAt θ p p' (isoRel Φ) t₀) {y₀ : X'.Srf.S} (hy : y₀ ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (p' t₀).1))
    (hn : y₀ ∉ X'.Srf.nodalPts) (hw : y₀ ∉ X'.Wt.pts) : IsLocalRule hJ (fun m => (δ.δ m).δ none) h0 hmono X.Wt X'.Wt (pars θ p p') (midSet p') (fun t => TransRel J₀ (Φ t)) t₀ y₀ := by
  have c1 : ContinuousAt θ t₀ := (continuous_fst.comp continuous_fst).continuousAt.comp hθ
  have c2 : ContinuousAt (fun t => hatPar (p t).1) t₀ := (continuous_snd.comp continuous_fst).continuousAt.comp hθ
  obtain ⟨G, g1, g2⟩ := exists_rep D hΦ c1 c2 hy hn
  have cV : ContinuousAt (fun t => (p t).2) t₀ := (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.comp hθ
  have cV' : ContinuousAt (fun t => (p' t).2) t₀ := (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.comp hθ
  have hG : ∀ᶠ q : Pars P X X' × X'.Srf.S in 𝓝 (pars θ p p' t₀, y₀), ContMDiffAt (𝓘(ℝ, Pars P X X').prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : Pars P X X' × X'.Srf.S => G (q.1.1, q.2)) q := by
    have t1 : Tendsto (fun q : Pars P X X' × X'.Srf.S => (q.1.1, q.2)) (𝓝 (pars θ p p' t₀, y₀)) (𝓝 ((θ t₀, hatPar (p t₀).1), y₀)) := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).tendsto (pars θ p p' t₀, y₀)
    filter_upwards [t1.eventually g1] with q hq
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, P × (X.Srf.nodes → ℂ)).prod 𝓘(ℝ, E2)) (g := G) (f := fun q : Pars P X X' × X'.Srf.S => (q.1.1, q.2)) q hq
      ((contDiff_fst.contMDiff.comp contMDiff_fst).contMDiffAt.prodMk contMDiffAt_snd)
  have hs := smoothTangent_change (S := X.Srf) (S' := X'.Srf) (P := Pars P X X') (κ := X.strJ) (κ' := X'.strJ) (τ := fun q => q.2.2.1) (τ' := fun q => q.2.2.2) (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)) (q₀ := pars θ p p' t₀) ((eventually_strJ D (hp t₀)).mono fun _ h => h.1) ((eventually_strJ D' (hp' t₀)).mono fun _ h => h.1) ((eventually_strJ D' (hp' t₀)).mono fun _ h => h.2) hG
  have g3 := g2.self_of_nhds
  have t0 : Tendsto (fun z : T × X'.Srf.S => z.1) (𝓝 (t₀, y₀)) (𝓝 t₀) := continuousAt_fst
  -- the derivative at a point
  have hd : ∀ᶠ z in 𝓝 (t₀, y₀), z.2 ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (p' z.1).1) → ∀ v', Corr (Φ z.1) (G ((θ z.1, hatPar (p z.1).1), z.2)) z.2 (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => G ((θ z.1, hatPar (p z.1).1), y)) z.2 v') v' := by
    have t2 : Tendsto (fun z : T × X'.Srf.S => ((θ z.1, hatPar (p z.1).1), z.2)) (𝓝 (t₀, y₀)) (𝓝 ((θ t₀, hatPar (p t₀).1), y₀)) :=
      ((c1.tendsto.comp t0).prodMk_nhds (c2.tendsto.comp t0)).prodMk_nhds continuousAt_snd
    filter_upwards [t2.eventually g1, g2.eventually_nhds] with z z1 z2 hz v'
    have z3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y => G ((θ z.1, hatPar (p z.1).1), y)) z.2 :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, P × (X.Srf.nodes → ℂ)).prod 𝓘(ℝ, E2)) (g := G) (f := fun y : X'.Srf.S => ((θ z.1, hatPar (p z.1).1), y)) z.2 z1 (contMDiffAt_const.prodMk contMDiffAt_id)
    have z4 : Tendsto (fun y : X'.Srf.S => (z.1, y)) (𝓝 z.2) (𝓝 z) := tendsto_const_nhds.prodMk_nhds tendsto_id
    exact Corr.of_lift (Φ := Φ z.1) (z3.mdifferentiableAt (by simp)) (mid_subset_dom (hp z.1) z2.self_of_nhds.1) hz ((z4.eventually z2).mono fun y hy => hy.2) v'
  refine isLocalRule_transport hJ (G := fun q => G (q.1.1, q.2)) ⟨hG, fun h => hw ((pts_iff D D' (Φ t₀) (mid_subset_dom (hp t₀) g3.1) hy g3.2).1 h), hs, ?_, Eventually.of_forall fun _ => contMDiffAt_const⟩ hw (fun t η η' h => h.anti') ?_
  · intro v w hvw
    have k1 := (hd.self_of_nhds hy v).vec
    have k2 := (hd.self_of_nhds hy w).vec
    rw [show mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => G ((θ t₀, hatPar (p t₀).1), y)) y₀ v = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => G ((θ t₀, hatPar (p t₀).1), y)) y₀ w from hvw, k2] at k1
    exact ((MultiDisks.D_bijective (X'.𝓕.agrees_parO (p' t₀)) hy).1 k1).symm
  · have t1 : Tendsto (fun z : T × X'.Srf.S => (p' z.1).2) (𝓝 (t₀, y₀)) (𝓝 (p' t₀).2) := cV'.tendsto.comp t0
    have t3 : ∀ᶠ z : T × X'.Srf.S in 𝓝 (t₀, y₀), z.2 ∉ X'.Wt.pts := continuousAt_snd.eventually (EndSystem.eventually_notMem hw)
    filter_upwards [hd, g2, t1.eventually (eventually_strJ D' (hp' t₀)), t3] with z z1 z2 z3 z4 η η' hK hM v
    have hz := mid_subset_dom (hp' z.1) hM
    have z5 := z1 hz (shiftInv X'.Srf.j (X'.strJ (p' z.1).2) z.2 v)
    have z6 := hK.val _ (fun h => z4 ((pts_iff D D' (Φ z.1) (mid_subset_dom (hp z.1) z2.1) hz z2.2).1 h)) z2.1 _ hM _ _ z5
    have z7 : shiftJ X'.Srf.j (X'.strJ (p' z.1).2) z.2 (shiftInv X'.Srf.j (X'.strJ (p' z.1).2) z.2 v) = v := DFunLike.congr_fun (shiftJ_comp_shiftInv (z3.2 z.2)) v
    rw [z7] at z6
    exact z6

end ChartData

end SFT
