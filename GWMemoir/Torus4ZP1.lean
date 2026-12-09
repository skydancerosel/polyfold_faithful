import Polyfold.Chapter5.Compactness
import Polyfold.Chapter8.SigmaPolyfold
import GWMemoir.SaUnifFam
import GWMemoir.Splicing249Def

/-!
# Near a point `a = 0` of a splicing core

The topological core of the extension condition at the nodal points `a = 0`
(`GWMemoir.Torus4ZO8`, `T4zoNodeExt`).

Let `S = (π, E, V)` be an sc-smooth splicing with parameters `a ∈ V ⊆ ℂ` and `π_0 = id`, and let
`O = K^S ∩ G` be the part of its splicing core in an open set `G`.  Let `O` sit in an M-polyfold
`Y` by an open embedding `e`, through which the chart `ULift O → O` of `O` is a chart of `Y`.
At a smooth point `x₀ = e(0, v₀)`, the open sets

  `V = e {(a, v) ∈ O : |a| < δ, ‖v - v₀‖ < ε}`

form a neighbourhood basis, and the smooth points of `V` with `a ≠ 0` form a set `D ⊆ Y_∞`
which is preconnected and whose closure in `Y_∞` contains every smooth point of `V`:

* every point `(a, v)` of `D` is joined inside `D` by the segment
  `s ↦ (a, (1 - s) π_a v₀ + s v)` (the fibre `{v : π_a v = v}` is a linear subspace) to the curve
  `a ↦ (a, π_a v₀)` over the punctured disc `0 < |a| < δ`, which is preconnected;
* a smooth point `(0, v)` of `V` is the limit in `Y_∞` of `(t, π_t v)` as `t → 0`, `t ≠ 0`
  (`π` is sc⁰, so `π_t v → π_0 v = v` on every level).

Continuity into `Y_∞` is read in the chart on every level (`t4zp_continuousOn_smooth`): the
topology of `Y_∞` is the initial topology of the inclusions into the levels `Y_m`, and in a chart
`Y_m` is embedded in `E_m` (`MPolyfold.isEmbedding_levelLift`).

* `t4zp_continuousOn_smooth` (generic): a map into `Y_∞` is continuous if it is in every level
  of a chart.
* `isPreconnected_t4zpPunct`: the punctured disc `0 < |a| < δ` is preconnected.
* **`t4zp_nodeExt`**: the statement above.
-/

set_option linter.unusedSectionVars false

open Set Function Topology Filter

noncomputable section

namespace GWMemoir

open Polyfold

/-! ## 1. Continuity into `X_∞`, read in a chart -/

section Cont

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}

theorem t4zp_smoothVal_inj {y y' : P.SmoothLevel} (h : P.smoothVal y = P.smoothVal y') :
    y = y' :=
  Subtype.ext h

/-- **A map into `X_∞` is continuous on `s` if it is, on every level, in a chart.** -/
theorem t4zp_continuousOn_smooth {φ : MChart X} (hφ : P.IsChart φ) {T : Type*}
    [TopologicalSpace T] {s : Set T} {Γ : T → P.SmoothLevel}
    (hsrc : ∀ t ∈ s, P.smoothVal (Γ t) ∈ φ.source)
    (hlev : ∀ m, ∃ f : T → φ.model.E m, ContinuousOn f s ∧
      ∀ t ∈ s, φ.model.E.toBase m (f t) = φ (P.smoothVal (Γ t))) :
    ContinuousOn Γ s := by
  have hind : IsInducing P.smoothIncl := ⟨rfl⟩
  rw [hind.continuousOn_iff, continuousOn_pi]
  intro m
  obtain ⟨f, hf, hfe⟩ := hlev m
  rw [continuousOn_iff_continuous_domRestrict]
  let F : s → (P.levelVal m ⁻¹' φ.source : Set (P.Level m)) :=
    fun t => ⟨P.smoothIncl (Γ t) m, hsrc t t.2⟩
  have hemb := P.isEmbedding_levelLift hφ m
  have hF : Continuous F := by
    rw [hemb.continuous_iff]
    refine (hf.domRestrict).congr fun t => ?_
    change f t = MPolyfold.levelLift φ m (P.smoothVal (Γ t))
    apply φ.model.E.toBase_injective m
    rw [hfe t t.2]
    exact (Function.invFun_eq ⟨f t, hfe t t.2⟩).symm
  exact continuous_subtype_val.comp hF

end Cont

/-! ## 2. The punctured disc -/

/-- The punctured disc `0 < |a| < δ`. -/
def t4zpPunct (δ : ℝ) : Set ℂ := {a | a ≠ 0 ∧ ‖a‖ < δ}

theorem isPreconnected_t4zpPunct (δ : ℝ) : IsPreconnected (t4zpPunct δ) := by
  have hc : Continuous fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I) := by
    fun_prop
  have himg : (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) ''
      (Ioo 0 δ ×ˢ univ) = t4zpPunct δ := by
    ext a
    constructor
    · rintro ⟨⟨r, θ⟩, ⟨⟨hr0, hrδ⟩, -⟩, rfl⟩
      have hn : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hr0.le]
      refine ⟨fun h => ?_, by rw [hn]; exact hrδ⟩
      have := congrArg norm h
      rw [hn, norm_zero] at this
      exact hr0.ne' this
    · rintro ⟨ha0, haδ⟩
      refine ⟨(‖a‖, Complex.arg a), ⟨⟨norm_pos_iff.2 ha0, haδ⟩, mem_univ _⟩, ?_⟩
      exact Complex.norm_mul_exp_arg_mul_I a
  rw [← himg]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ hc.continuousOn

/-! ## 3. Near a point `a = 0` of a splicing core -/

section Core

variable {E : ScBanach}

lemma t4zp_toBase_pair (m : ℕ) (a : ℂ) (u : E m) :
    ((ScBanach.const ℂ).prod E).toBase m ((a, u) : ((ScBanach.const ℂ).prod E) m) =
      ((a, E.toBase m u) : ((ScBanach.const ℂ).prod E) 0) := by
  rw [ScBanach.prodScale_toBase]
  exact Prod.ext (ScBanach.const_toBase ℂ m a) rfl

variable (S : ScSplicing (ScBanach.const ℂ) E univ) {G O : Set (((ScBanach.const ℂ).prod E) 0)}
  (hO : IsScRetract ((ScBanach.const ℂ).prod E) (univ ×ˢ univ) O) (o₀ : O)
  {Y : Type 1} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {PY : MPolyfold Y}
  {e : ULift.{1} O → Y} (he : IsOpenEmbedding e)

/-- The chart `ULift O → O` of the retract `O`, pushed into `Y` along `e`. -/
abbrev t4zpChart : MChart Y := (saURetractChart hO o₀).pushforward he

lemma t4zpChart_apply (p : ULift.{1} O) : t4zpChart hO o₀ he (e p) = p.down.1 :=
  MChart.pushforward_apply _ he p

lemma t4zpChart_source (p : ULift.{1} O) : e p ∈ (t4zpChart hO o₀ he).source :=
  ⟨p, mem_univ _, rfl⟩

variable {hO o₀ he}

/-- A point `e(a, v)` is on level `m` iff `v` is. -/
lemma t4zp_mem_levelSet (hχ : PY.IsChart (t4zpChart hO o₀ he)) (p : ULift.{1} O) (m : ℕ) :
    e p ∈ PY.levelSet m ↔ ∃ u : E m, E.toBase m u = p.down.1.2 := by
  rw [PY.mem_levelSet_iff hχ (t4zpChart_source hO o₀ he p), t4zpChart_apply]
  change p.down.1 ∈ range (((ScBanach.const ℂ).prod E).toBase m) ↔ _
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z.2, ?_⟩
    have h := t4zp_toBase_pair m z.1 z.2
    rw [show ((z.1, z.2) : ((ScBanach.const ℂ).prod E) m) = z from rfl, hz] at h
    exact (congrArg Prod.snd h).symm
  · rintro ⟨u, hu⟩
    exact ⟨((p.down.1.1, u) : ((ScBanach.const ℂ).prod E) m), by rw [t4zp_toBase_pair, hu]⟩

/-- **The paths into `Y_∞` through the chart**: a map `t ↦ e(a t, g t)` into `O` whose
components lift continuously to every level is a continuous map into `Y_∞`. -/
theorem t4zp_exists_path (hχ : PY.IsChart (t4zpChart hO o₀ he)) (y₀ : PY.SmoothLevel)
    {T : Type*} [TopologicalSpace T] {s : Set T} (a : T → ℂ) (g : T → E 0)
    (hmem : ∀ t ∈ s, ((a t, g t) : ((ScBanach.const ℂ).prod E) 0) ∈ O)
    (ha : ContinuousOn a s)
    (hlift : ∀ m, ∃ f : T → E m, ContinuousOn f s ∧ ∀ t ∈ s, E.toBase m (f t) = g t) :
    ∃ Γ : T → PY.SmoothLevel, ContinuousOn Γ s ∧
      ∀ t (ht : t ∈ s), PY.smoothVal (Γ t) = e ⟨⟨(a t, g t), hmem t ht⟩⟩ := by
  classical
  have hsm : ∀ t (ht : t ∈ s), e ⟨⟨(a t, g t), hmem t ht⟩⟩ ∈ PY.smoothSet := fun t ht =>
    mem_iInter.2 fun m => (t4zp_mem_levelSet hχ _ m).2
      (let ⟨f, _, hf⟩ := hlift m; ⟨f t, hf t ht⟩)
  refine ⟨fun t => if ht : t ∈ s then PY.smoothMk _ (hsm t ht) else y₀, ?_, fun t ht => by
    simp only [dif_pos ht, MPolyfold.smoothVal_smoothMk]⟩
  apply t4zp_continuousOn_smooth hχ
  · intro t ht
    simp only [dif_pos ht, MPolyfold.smoothVal_smoothMk]
    exact t4zpChart_source hO o₀ he _
  · intro m
    obtain ⟨f, hf, hfe⟩ := hlift m
    refine ⟨fun t => ((a t, f t) : ((ScBanach.const ℂ).prod E) m), ha.prodMk hf, fun t ht => ?_⟩
    simp only [dif_pos ht, MPolyfold.smoothVal_smoothMk]
    change ((ScBanach.const ℂ).prod E).toBase m ((a t, f t) : ((ScBanach.const ℂ).prod E) m) = _
    rw [t4zp_toBase_pair, hfe t ht, t4zpChart_apply]

/-- **Near a point `a = 0` of a splicing core.**  Let `O = K^S ∩ G` with `G` open and `π_0 = id`,
embedded in `Y` by `e` with the chart `ULift O → O` a chart of `Y`.  At a smooth point
`e(0, v₀)`, every open `U ∋ e(0, v₀)` contains an open `V ∋ e(0, v₀)` and a preconnected set
`D ⊆ Y_∞` of points `e(a, v)` of `V` with `a ≠ 0`, whose closure contains every smooth point
of `V`. -/
theorem t4zp_nodeExt (hOeq : O = S.core ∩ G) (hG : IsOpen G) (hS0 : ∀ v, S.proj 0 v = v)
    (hχ : PY.IsChart (t4zpChart hO o₀ he)) (p₀ : ULift.{1} O) (ha₀ : p₀.down.1.1 = 0)
    (hs₀ : e p₀ ∈ PY.smoothSet) (U : Set Y) (hU : IsOpen U) (hx₀ : e p₀ ∈ U) :
    ∃ V : Set Y, IsOpen V ∧ e p₀ ∈ V ∧ V ⊆ U ∧ ∃ D : Set PY.SmoothLevel, IsPreconnected D ∧
      (∀ y ∈ D, PY.smoothVal y ∈ V ∧ ∃ p : ULift.{1} O, PY.smoothVal y = e p ∧ p.down.1.1 ≠ 0) ∧
      ∀ y : PY.SmoothLevel, PY.smoothVal y ∈ V → y ∈ closure D := by
  classical
  obtain ⟨⟨⟨a₀', v₀⟩, hp₀O⟩⟩ := p₀
  change a₀' = 0 at ha₀
  subst ha₀
  -- the map `π(a, v) = π_a v`, sc⁰ on `V ⊕ E`
  let π : ((ScBanach.const ℂ).prod E) 0 → E 0 := fun z => S.proj z.1 z.2
  have hsc0 : IsSc0 ((ScBanach.const ℂ).prod E) E (S.V ×ˢ univ) π := (S.isScSmooth 0).isSc0
  have hVo : IsOpen S.V := by
    obtain ⟨O', hO', h⟩ := S.relOpen.relOpen
    rw [h, inter_univ]
    exact hO'
  have hlvl : ∀ m (a : ℂ) (u : E m), a ∈ S.V →
      ((a, u) : ((ScBanach.const ℂ).prod E) m) ∈
        ((ScBanach.const ℂ).prod E).lvlSet (S.V ×ˢ univ) m := fun m a u ha => by
    rw [ScBanach.mem_lvlSet, t4zp_toBase_pair]
    exact ⟨ha, mem_univ _⟩
  have hπlift : ∀ a, a ∈ S.V → ∀ m (u : E m),
      E.toBase m (levelMap π m ((a, u) : ((ScBanach.const ℂ).prod E) m)) =
        S.proj a (E.toBase m u) := fun a ha m u => by
    rw [hsc0.toBase_levelMap (hlvl m a u ha), t4zp_toBase_pair]
  have hπcont : ∀ m (u : E m),
      ContinuousOn (fun a : ℂ => levelMap π m ((a, u) : ((ScBanach.const ℂ).prod E) m)) S.V :=
    fun m u => (hsc0.continuousOn m).comp
      (continuous_id.prodMk continuous_const).continuousOn fun a ha => hlvl m a u ha
  have hπat : ∀ v, S.proj 0 v = v → (0 : ℂ) ∈ S.V →
      Tendsto (fun a : ℂ => S.proj a v) (𝓝 0) (𝓝 v) := fun v hv h0 => by
    have h1 : ContinuousAt π ((0 : ℂ), v) :=
      hsc0.continuousOn_base.continuousAt
        ((hVo.prod isOpen_univ).mem_nhds ⟨h0, mem_univ _⟩)
    have h2 := (h1.comp (x := (0 : ℂ)) (f := fun a : ℂ => ((a, v) : ((ScBanach.const ℂ).prod E) 0))
      (continuous_id.prodMk continuous_const).continuousAt).tendsto
    simpa [π, Function.comp_def, hv] using h2
  -- Step 1: the radius `ε`
  have hUo : IsOpen ((fun z : O => e (ULift.up z)) ⁻¹' U) :=
    hU.preimage (he.continuous.comp continuous_uliftUp)
  obtain ⟨U₀, hU₀, hU₀eq⟩ := isOpen_induced_iff.1 hUo
  have hcore₀ : (((0 : ℂ), v₀) : ((ScBanach.const ℂ).prod E) 0) ∈ S.core ∩ G := hOeq ▸ hp₀O
  have hN : U₀ ∩ G ∩ (S.V ×ˢ univ) ∈ 𝓝 (((0 : ℂ), v₀) : ((ScBanach.const ℂ).prod E) 0) := by
    have hm : (((0 : ℂ), v₀) : ((ScBanach.const ℂ).prod E) 0) ∈ U₀ := by
      have : (⟨((0 : ℂ), v₀), hp₀O⟩ : O) ∈ (fun z : O => e (ULift.up z)) ⁻¹' U := hx₀
      rw [← hU₀eq] at this
      exact this
    exact inter_mem (inter_mem (hU₀.mem_nhds hm) (hG.mem_nhds hcore₀.2))
      ((hVo.prod isOpen_univ).mem_nhds ⟨hcore₀.1.1, mem_univ _⟩)
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  have hbox : ∀ (a : ℂ) (w : E 0), ‖a‖ < ε → ‖w - v₀‖ < ε →
      ((a, w) : ((ScBanach.const ℂ).prod E) 0) ∈ U₀ ∩ G ∩ (S.V ×ˢ univ) := by
    intro a w ha hw
    apply hεN
    rw [← ball_prod_same]
    exact ⟨mem_ball_zero_iff.2 ha, mem_ball_iff_norm.2 hw⟩
  have hv₀ε : ‖v₀ - v₀‖ < ε := by rw [sub_self, norm_zero]; exact hε
  have hVmem : ∀ a : ℂ, ‖a‖ < ε → a ∈ S.V := fun a ha => (hbox a v₀ ha hv₀ε).2.1
  have hmemO : ∀ (a : ℂ) (w : E 0), ‖a‖ < ε → ‖w - v₀‖ < ε → S.proj a w = w →
      ((a, w) : ((ScBanach.const ℂ).prod E) 0) ∈ O := by
    intro a w ha hw hpw
    have h := hbox a w ha hw
    rw [hOeq]
    exact ⟨⟨h.2.1, hpw⟩, h.1.2⟩
  have hU' : ∀ p : ULift.{1} O, ‖p.down.1.1‖ < ε → ‖p.down.1.2 - v₀‖ < ε → e p ∈ U := by
    intro p ha hw
    have h := (hbox _ _ ha hw).1.1
    have : p.down ∈ (fun z : O => e (ULift.up z)) ⁻¹' U := by
      rw [← hU₀eq]
      exact h
    exact this
  have h0ε : ‖(0 : ℂ)‖ < ε := by rw [norm_zero]; exact hε
  -- Step 2: the radius `δ` of the parameter
  have hev : ∀ᶠ a in 𝓝 (0 : ℂ), ‖S.proj a v₀ - v₀‖ < ε := by
    have h := Metric.tendsto_nhds.1 (hπat v₀ (hS0 v₀) (hVmem 0 h0ε)) ε hε
    simpa [dist_eq_norm] using h
  obtain ⟨δ₁, hδ₁, hδ₁e⟩ := Metric.eventually_nhds_iff.1 hev
  have hδ₁e' : ∀ a : ℂ, ‖a‖ < δ₁ → ‖S.proj a v₀ - v₀‖ < ε := fun a ha =>
    hδ₁e (by rw [dist_zero_right]; exact ha)
  set δ := min δ₁ ε with hδ
  have hδpos : 0 < δ := lt_min hδ₁ hε
  have hδε : ∀ a : ℂ, ‖a‖ < δ → ‖a‖ < ε := fun a ha => ha.trans_le (min_le_right _ _)
  have hδδ₁ : ∀ a : ℂ, ‖a‖ < δ → ‖a‖ < δ₁ := fun a ha => ha.trans_le (min_le_left _ _)
  -- Step 3: `V` and `D`
  let Vs : Set (ULift.{1} O) := {p | ‖p.down.1.1‖ < δ ∧ ‖p.down.1.2 - v₀‖ < ε}
  have hVs : IsOpen Vs := by
    have hc : Continuous fun p : ULift.{1} O => p.down.1 :=
      continuous_subtype_val.comp continuous_uliftDown
    exact (isOpen_lt (continuous_norm.comp (continuous_fst.comp hc)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp ((continuous_snd.comp hc).sub continuous_const))
        continuous_const)
  let D : Set PY.SmoothLevel :=
    {y | ∃ p : ULift.{1} O, PY.smoothVal y = e p ∧ p.down.1.1 ≠ 0 ∧ p ∈ Vs}
  have hlift : ∀ p : ULift.{1} O, e p ∈ PY.smoothSet → ∀ m, ∃ u : E m, E.toBase m u = p.down.1.2 :=
    fun p hp m => (t4zp_mem_levelSet hχ p m).1 (mem_iInter.1 hp m)
  refine ⟨e '' Vs, he.isOpenMap _ hVs, ⟨_, ⟨by rw [norm_zero]; exact hδpos, hv₀ε⟩, rfl⟩, ?_, D,
    ?_, fun y ⟨p, hp, ha, hpV⟩ => ⟨⟨p, hpV, hp.symm⟩, p, hp, ha⟩, ?_⟩
  · rintro _ ⟨p, ⟨ha, hw⟩, rfl⟩
    exact hU' p (hδε _ ha) hw
  · -- `D` is preconnected
    choose u₀ hu₀ using hlift _ hs₀
    have hPmem : ∀ a ∈ t4zpPunct δ, ((a, S.proj a v₀) : ((ScBanach.const ℂ).prod E) 0) ∈ O :=
      fun a ha => hmemO a _ (hδε a ha.2) (hδ₁e' a (hδδ₁ a ha.2))
        (S.proj_proj (hVmem a (hδε a ha.2)) v₀)
    obtain ⟨sig, hsig, hsigv⟩ := t4zp_exists_path hχ (PY.smoothMk _ hs₀) (s := t4zpPunct δ) id
      (fun a => S.proj a v₀) hPmem continuousOn_id fun m =>
        ⟨fun a => levelMap π m ((a, u₀ m) : ((ScBanach.const ℂ).prod E) m),
          (hπcont m (u₀ m)).mono fun a ha => hVmem a (hδε a ha.2), fun a ha => by
            rw [hπlift a (hVmem a (hδε a ha.2)) m, hu₀ m]⟩
    have hC : IsPreconnected (sig '' t4zpPunct δ) := (isPreconnected_t4zpPunct δ).image sig hsig
    have hCD : sig '' t4zpPunct δ ⊆ D := by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨_, hsigv a ha, ha.1, ha.2, hδ₁e' a (hδδ₁ a ha.2)⟩
    have hstar : ((δ / 2 : ℝ) : ℂ) ∈ t4zpPunct δ := by
      refine ⟨Complex.ofReal_ne_zero.2 (by positivity), ?_⟩
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    refine isPreconnected_of_forall (sig ((δ / 2 : ℝ) : ℂ)) fun y hy => ?_
    obtain ⟨p, hpy, ha0, ha, hw⟩ := hy
    have haP : p.down.1.1 ∈ t4zpPunct δ := ⟨ha0, ha⟩
    have haV : p.down.1.1 ∈ S.V := hVmem _ (hδε _ ha)
    have hpv : S.proj p.down.1.1 p.down.1.2 = p.down.1.2 :=
      (show p.down.1 ∈ S.core ∩ G from hOeq ▸ p.down.2).1.2
    choose uv huv using hlift p (hpy ▸ PY.smoothVal_mem y)
    have hconv : ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) • S.proj p.down.1.1 v₀ + s • p.down.1.2 ∈ Metric.ball v₀ ε := fun s hs =>
      convex_ball v₀ ε (mem_ball_iff_norm.2 (hδ₁e' _ (hδδ₁ _ ha))) (mem_ball_iff_norm.2 hw)
        (by linarith [hs.2]) hs.1 (by ring)
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ((p.down.1.1, (1 - s) • S.proj p.down.1.1 v₀ +
        s • p.down.1.2) : ((ScBanach.const ℂ).prod E) 0) ∈ O := by
      intro s hs
      refine hmemO _ _ (hδε _ ha) (mem_ball_iff_norm.1 (hconv s hs)) ?_
      rw [map_add, map_smul, map_smul, S.proj_proj haV, hpv]
    obtain ⟨Γ, hΓc, hΓv⟩ := t4zp_exists_path hχ y (s := Icc (0 : ℝ) 1) (fun _ => p.down.1.1)
      (fun s => (1 - s) • S.proj p.down.1.1 v₀ + s • p.down.1.2) hseg continuousOn_const
      fun m => ⟨fun s => (1 - s) • levelMap π m
          ((p.down.1.1, u₀ m) : ((ScBanach.const ℂ).prod E) m) + s • uv m,
        by fun_prop, fun s _ => by rw [map_add, map_smul, map_smul, hπlift _ haV m, hu₀ m, huv m]⟩
    have hΓ0 : Γ 0 = sig p.down.1.1 := by
      apply t4zp_smoothVal_inj
      rw [hΓv 0 (left_mem_Icc.2 zero_le_one), hsigv _ haP]
      congr 3
      simp
    have hΓ1 : Γ 1 = y := by
      apply t4zp_smoothVal_inj
      rw [hΓv 1 (right_mem_Icc.2 zero_le_one), hpy]
      congr 3
      simp
    refine ⟨sig '' t4zpPunct δ ∪ Γ '' Icc 0 1, union_subset hCD ?_, Or.inl ⟨_, hstar, rfl⟩,
      Or.inr ⟨1, right_mem_Icc.2 zero_le_one, hΓ1⟩,
      hC.union (sig p.down.1.1) ⟨_, haP, rfl⟩ ⟨0, left_mem_Icc.2 zero_le_one, hΓ0⟩
        (isPreconnected_Icc.image Γ hΓc)⟩
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, hΓv s hs, ha0, ha, mem_ball_iff_norm.1 (hconv s hs)⟩
  · -- every smooth point of `V` is in the closure of `D`
    intro y hyV
    obtain ⟨p, ⟨ha, hw⟩, hpy⟩ := hyV
    by_cases ha0 : p.down.1.1 = 0
    · choose u hu using hlift p (hpy ▸ PY.smoothVal_mem y)
      have hev2 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖S.proj t p.down.1.2 - v₀‖ < ε :=
        (hπat _ (hS0 _) (hVmem 0 h0ε)).eventually
          ((isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
            continuous_const).mem_nhds hw)
      let T : Set ℂ := {t | ‖t‖ < δ ∧ ‖S.proj t p.down.1.2 - v₀‖ < ε}
      have hT : T ∈ 𝓝 (0 : ℂ) :=
        inter_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds
          (by rw [mem_ofPred_eq, norm_zero]; exact hδpos)) hev2
      have hTmem : ∀ t ∈ T, ((t, S.proj t p.down.1.2) : ((ScBanach.const ℂ).prod E) 0) ∈ O :=
        fun t ht => hmemO t _ (hδε t ht.1) ht.2 (S.proj_proj (hVmem t (hδε t ht.1)) _)
      obtain ⟨Γ, hΓc, hΓv⟩ := t4zp_exists_path hχ y (s := T) id (fun t => S.proj t p.down.1.2)
        hTmem continuousOn_id fun m =>
          ⟨fun t => levelMap π m ((t, u m) : ((ScBanach.const ℂ).prod E) m),
            (hπcont m (u m)).mono fun t ht => hVmem t (hδε t ht.1), fun t ht => by
              rw [hπlift t (hVmem t (hδε t ht.1)) m, hu m]⟩
      have hΓ0 : Γ 0 = y := by
        apply t4zp_smoothVal_inj
        rw [hΓv 0 (mem_of_mem_nhds hT), ← hpy]
        congr 3
        exact Prod.ext ha0.symm (hS0 _)
      have htend : Tendsto Γ (𝓝[≠] 0) (𝓝 y) :=
        hΓ0 ▸ ((hΓc.continuousAt hT).tendsto.mono_left nhdsWithin_le_nhds)
      refine mem_closure_of_tendsto htend ?_
      filter_upwards [nhdsWithin_le_nhds hT, self_mem_nhdsWithin] with t ht ht0
      exact ⟨_, hΓv t ht, ht0, ht.1, ht.2⟩
    · exact subset_closure ⟨p, hpy.symm, ha0, ha, hw⟩

end Core

end GWMemoir
