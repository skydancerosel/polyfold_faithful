import GWMemoir.General.CoreSmoothGerms

/-!
# Composition, inverses and group translations of core-smooth germs

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13, Proposition 3.12; J. Fish, H. Hofer,
*Lectures on Polyfolds and Symplectic Field Theory*, §17.1.

* `smoothIsoAt_of_transports`: the isomorphisms `S_a → S'_{g ∗ a}` induced by one isomorphism `g : S → S'` are a smooth
  family;
* `exists_ambient_of_isScSmoothOn`: an sc-smooth map between open sets of sc-smooth retracts is locally the restriction
  of an sc-smooth map of the ambient spaces;
* `GoodData.isSmoothGerm_hat`, `GoodData.IsSmoothGerm.transl`, `GoodData.IsSmoothGerm.comp`, `GoodData.IsSmoothGerm.inv`:
  the closure properties of the regularity `IsSmoothGerm`;
* **`csClosed_good`**: the core-smoothness `goodCS` of families of transitions contains the families `q ↦ (g, q)` of the
  groups, and it is stable under translation by the groups, inversion and composition.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure

/-! ## 1. The isomorphisms induced by an isomorphism of the nodal surfaces -/

section Transports

variable {m : ℕ} {X Y : NodalSurface m} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y} {g : X.Iso Y}

lemma rot_symm_mul (hg : MapsDisks g 𝒟 𝒟') (x : nodalPts X) :
    rot g.symm 𝒟' 𝒟 (nodalMap g x) * rot g 𝒟 𝒟' x = 1 := by
  have h1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
  have h2 := hg.symm.chart_apply (nodalMap g x) (hg.apply_pt_mem x h1)
  rw [nodalMap_symm_apply, hg.chart_apply x (pt_mem_cdisk h1 h1), NodalSurface.Iso.symm_apply_apply, chart_pt h1,
    mul_one] at h2
  exact h2.symm

lemma Transports.symm' {c : PlumbingPar X} {c' : PlumbingPar Y} (h : Transports g 𝒟 𝒟' c c') (hg : MapsDisks g 𝒟 𝒟') :
    Transports g.symm 𝒟' 𝒟 c' c := by
  intro y
  obtain ⟨x, rfl⟩ : ∃ x, nodalMap g x = y := ⟨nodalMap g.symm y, nodalMap_apply_symm g y⟩
  have h1 := rot_symm_mul hg x
  have h2 := rot_symm_mul hg (partner x)
  rw [nodalMap_symm_apply, h x, twist, twist, ← nodalMap_partner]
  linear_combination (-(c.at' x) * rot g.symm 𝒟' 𝒟 (nodalMap g (partner x)) * rot g 𝒟 𝒟' (partner x)) * h1 -
    c.at' x * h2

variable {T : Type*} [TopologicalSpace T] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {θ : T → W}
  {c : T → PlumbingPar X} {c' : T → PlumbingPar Y} {f : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)} {t₀ : T}

lemma smoothLiftsAt_of_transports (hc : ∀ t, Transports g 𝒟 𝒟' (c t) (c' t)) (hg : MapsDisks g 𝒟 𝒟')
    (hct : ContinuousAt c t₀)
    (hf : ∀ t, ∀ p ∈ 𝒟.dom (c t), f t (𝒟.proj (c t) p) = 𝒟'.proj (c' t) (g.φ p)) :
    SmoothLiftsAt 𝒟 𝒟' θ c c' f t₀ := by
  intro p₀ hp hn
  refine ⟨fun z => g.φ z.2, Eventually.of_forall fun y => (g.φ.contMDiff.comp contMDiff_snd).contMDiffAt,
    fun h => hn ?_, ?_⟩
  · have h1 := (nodalMap g.symm ⟨_, h⟩).2
    rwa [nodalMap_coe, NodalSurface.Iso.symm_apply_apply] at h1
  · have k1 : ContinuousAt (fun y : T × X.S => (c y.1, y.2)) (t₀, p₀) :=
      (ContinuousAt.comp (g := c) (f := fun z : T × X.S => z.1) hct continuousAt_fst).prodMk continuousAt_snd
    filter_upwards [k1.eventually (eventually_mem_dom hp hn)] with z hz
    exact ⟨((hc z.1).mem_dom_iff hg _).2 hz, (hf z.1 _ hz).symm⟩

lemma neckFactorAt_of_transports (hc : ∀ t, Transports g 𝒟 𝒟' (c t) (c' t)) (hg : MapsDisks g 𝒟 𝒟')
    (hf : ∀ t, ∀ p ∈ 𝒟.dom (c t), f t (𝒟.proj (c t) p) = 𝒟'.proj (c' t) (g.φ p)) {x : nodalPts X}
    (hx : (c t₀).at' x = 0) : NeckFactorAt 𝒟 𝒟' θ c c' f t₀ x (nodalMap g x) := by
  have hr := hg.rot_ne_zero x
  have ht : twist g 𝒟 𝒟' x ≠ 0 := norm_ne_zero_iff.1 (by rw [hg.norm_twist]; exact one_ne_zero)
  refine ⟨fun _ => Complex.log (rot g 𝒟 𝒟' x), fun _ => Complex.log (twist g 𝒟 𝒟' x), fun _ => 0, 1 / 2, by norm_num,
    by norm_num, Eventually.of_forall fun _ => contDiffAt_const, Eventually.of_forall fun _ => contDiffAt_const,
    Eventually.of_forall fun _ => contDiffAt_const, fun _ => rfl, hx, Eventually.of_forall fun t => ⟨?_, fun z hz hz' => ?_⟩⟩
  · rw [hc t x, Complex.exp_log ht, mul_comm]
  · have hz1 : ‖z‖ < 1 := hz.trans (by norm_num)
    have e : neckFactor (fun _ : W => Complex.log (rot g 𝒟 𝒟' x)) (fun _ => 0) (θ t) ((c t).at' x) z =
        rot g 𝒟 𝒟' x * z := by rw [neckFactor, add_zero, Complex.exp_log hr, mul_comm]
    have hd : 𝒟.pt x z ∈ 𝒟.dom (c t) := (mem_dom_iff (pt_mem_cdisk hz1.le hz1.le)).2 fun h0 => by
      rw [chart_pt hz1.le]
      refine lt_of_le_of_lt ?_ (hz' h0)
      rw [le_div_iff₀ (by norm_num)]
      nlinarith [norm_nonneg ((c t).at' x)]
    rw [e, ← hg.apply_pt x hz1.le]
    exact ⟨hd, by rw [norm_mul, hg.norm_rot, one_mul]; exact hz1, ((hc t).mem_dom_iff hg _).2 hd, hf t _ hd⟩

/-- **The isomorphisms `S_{a(t)} → S'_{g ∗ a(t)}`, `[p] ↦ [g(p)]`, are a smooth family**, if the gluing parameters are. -/
theorem smoothIsoAt_of_transports (hg : MapsDisks g 𝒟 𝒟') {a : T → GluingPar X} {a' : T → GluingPar Y}
    {φ : ∀ t, 𝒟.Glued (a t).toPlumbing → 𝒟'.Glued (a' t).toPlumbing}
    {ψ : ∀ t, 𝒟'.Glued (a' t).toPlumbing → 𝒟.Glued (a t).toPlumbing} (hθ : ContinuousAt θ t₀)
    (ha : SmoothGluingAt θ a t₀) (ha' : ∀ t, (a' t).1 = mapN g 𝒟 𝒟' (a t).1)
    (hc : ∀ t, Transports g 𝒟 𝒟' (a t).toPlumbing (a' t).toPlumbing)
    (hφ : ∀ t, ∀ p ∈ 𝒟.dom (a t).toPlumbing, φ t (𝒟.proj (a t).toPlumbing p) = 𝒟'.proj (a' t).toPlumbing (g.φ p))
    (hψ : ∀ t ζ, ψ t (φ t ζ) = ζ) : SmoothIsoAt 𝒟 𝒟' θ a a' φ ψ t₀ := by
  have hs : SmoothGluingAt θ a' t₀ := by
    obtain ⟨C, h1, h2⟩ := ha
    refine ⟨fun w => mapN g 𝒟 𝒟' (C w), h1.mono fun w hw => contDiffAt_pi.2 fun e => ?_, h2.mono fun t ht => by rw [ha' t, ht]⟩
    exact contDiffAt_const.mul (contDiffAt_pi.1 hw _)
  have hc' := fun t => (hc t).symm' hg
  have hψ' : ∀ t, ∀ p ∈ 𝒟'.dom (a' t).toPlumbing, ψ t (𝒟'.proj (a' t).toPlumbing p) =
      𝒟.proj (a t).toPlumbing (g.symm.φ p) := fun t p hp => by
    have h1 := hφ t _ (((hc' t).mem_dom_iff hg.symm p).2 hp)
    rw [NodalSurface.Iso.apply_symm_apply] at h1
    rw [← h1, hψ]
  exact ⟨ha, hs, smoothLiftsAt_of_transports hc hg (ha.continuousAt hθ) hφ,
    smoothLiftsAt_of_transports hc' hg.symm (hs.continuousAt hθ) hψ',
    fun x hx => ⟨_, neckFactorAt_of_transports hc hg hφ hx, by
      rw [← nodalMap_partner]; exact neckFactorAt_of_transports hc hg hφ (by rwa [(a t₀).toPlumbing.at_partner])⟩,
    fun y hy => ⟨_, neckFactorAt_of_transports hc' hg.symm hψ' hy, by
      rw [← nodalMap_partner]
      exact neckFactorAt_of_transports hc' hg.symm hψ' (by rwa [(a' t₀).toPlumbing.at_partner])⟩⟩

end Transports

/-! ## 2. Sc-smooth maps between retracts -/

/-- **An sc-smooth map between sc-smooth retracts** is near every point the restriction of an sc-smooth map of the
ambient spaces. -/
theorem exists_ambient_of_isScSmoothOn {W W' : ScBanach} {C O : Set (W 0)} {C' O' : Set (W' 0)}
    (hO : IsScRetract W C O) (o₀ : O) (hO' : IsScRetract W' C' O') (o₀' : O')
    (hC : IsOpen C)
    {F : ULift.{1} O → ULift.{1} O'} {U : Set (ULift.{1} O)}
    (hF : (saUPolyR hO o₀).IsScSmoothOn (saUPolyR hO' o₀') F U) {x₀ : ULift.{1} O} (hx₀ : x₀ ∈ U) :
    ∃ (N : Set (W 0)) (f : W 0 → W' 0), IsOpen N ∧ x₀.down.1 ∈ N ∧ IsScSmooth N f ∧
      ∀ x ∈ U, x.down.1 ∈ N → (F x).down.1 = f x.down.1 := by
  have hval : Topology.IsInducing fun x : ULift.{1} O => x.down.1 :=
    Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
  obtain ⟨N₁, hN₁, hN₁U⟩ := hval.isOpen_iff.1 hF.isOpen
  have hm : ∀ x : ULift.{1} O, x ∈ U ↔ x.down.1 ∈ N₁ := fun x => by rw [← hN₁U]; rfl
  obtain ⟨R, hR⟩ := id hO
  have hRo : IsOpen R.U := by
    obtain ⟨G, hG, e⟩ := R.relOpen.relOpen
    rw [e]; exact hG.inter hC
  have h1 := hF.smooth (saURetractChart hO o₀) (saURetractChart hO' o₀')
    ((saUPolyR hO o₀).isChart_of_mem (mem_singleton _)) ((saUPolyR hO' o₀').isChart_of_mem (mem_singleton _)) U hF.isOpen
    (fun x hx => ⟨hx, mem_univ _⟩) fun _ _ => mem_univ _
  have hr : (R.restrict hN₁).retract = (saURetractChart hO o₀) '' U := by
    rw [R.restrict_retract hN₁, hR]
    ext y
    constructor
    · rintro ⟨h2, h3⟩; exact ⟨ULift.up ⟨y, h2⟩, (hm _).2 h3, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.down.2, (hm x).1 hx⟩
  have h2 := h1.comp_isScSmooth (R.restrict hN₁) hr
  have hsymm : ∀ x : ULift.{1} O, (saURetractChart hO o₀).symm x.down.1 = x := fun x =>
    (saURetractChart hO o₀).toPartialEquiv.left_inv (mem_univ x)
  refine ⟨(R.restrict hN₁).U, _, ?_, ?_, h2, fun x hx _ => ?_⟩
  · rw [R.restrict_U hN₁]
    exact (continuousOn_of_isScSmooth R.isScSmooth).isOpen_inter_preimage hRo hN₁
  · exact (R.restrict hN₁).retract_subset (by rw [hr]; exact ⟨x₀, hx₀, rfl⟩)
  · have e : R.restrict hN₁ x.down.1 = x.down.1 :=
      (R.restrict hN₁).apply_eq_self_of_mem_retract (by rw [hr]; exact ⟨x, hx, rfl⟩)
    change _ = (F ((saURetractChart hO o₀).symm (R.restrict hN₁ x.down.1))).down.1
    rw [e, hsymm]

/-! ## 3. Change of the parameters near a point -/

section Param

variable {m : ℕ} {X Y : NodalSurface m} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y}
  {T : Type*} [TopologicalSpace T] {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] {θ θ₁ : T → W} {t₀ : T}

lemma SmoothLiftsAt.congr_param {c : T → PlumbingPar X} {c' : T → PlumbingPar Y} {f : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)}
    (h : SmoothLiftsAt 𝒟 𝒟' θ c c' f t₀) (e : ∀ᶠ t in 𝓝 t₀, θ₁ t = θ t) : SmoothLiftsAt 𝒟 𝒟' θ₁ c c' f t₀ := by
  intro p₀ hp hn
  obtain ⟨F, h1, h2, h3⟩ := h p₀ hp hn
  have t5 : Tendsto (Prod.fst : T × X.S → T) (𝓝 (t₀, p₀)) (𝓝 t₀) := continuousAt_fst
  refine ⟨F, by rw [e.self_of_nhds]; exact h1, by rw [e.self_of_nhds]; exact h2, ?_⟩
  filter_upwards [h3, t5.eventually e] with z a1 a2
  rw [a2]; exact a1

lemma NeckFactorAt.congr_param {c : T → PlumbingPar X} {c' : T → PlumbingPar Y} {f : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)}
    {x : nodalPts X} {y : nodalPts Y} (h : NeckFactorAt 𝒟 𝒟' θ c c' f t₀ x y) (e : ∀ᶠ t in 𝓝 t₀, θ₁ t = θ t) :
    NeckFactorAt 𝒟 𝒟' θ₁ c c' f t₀ x y := by
  obtain ⟨A, B, U, ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨A, B, U, ρ, h1, h2, by rw [e.self_of_nhds]; exact h3, by rw [e.self_of_nhds]; exact h4,
    by rw [e.self_of_nhds]; exact h5, h6, h7, ?_⟩
  filter_upwards [h8, e] with t a1 a2
  rw [a2]; exact a1

/-- The same family with parameters which agree near `t₀`. -/
theorem SmoothIsoAt.congr_param {a : T → GluingPar X} {a' : T → GluingPar Y}
    {φ : ∀ t, 𝒟.Glued (a t).toPlumbing → 𝒟'.Glued (a' t).toPlumbing}
    {ψ : ∀ t, 𝒟'.Glued (a' t).toPlumbing → 𝒟.Glued (a t).toPlumbing}
    (h : SmoothIsoAt 𝒟 𝒟' θ a a' φ ψ t₀) (e : ∀ᶠ t in 𝓝 t₀, θ₁ t = θ t) : SmoothIsoAt 𝒟 𝒟' θ₁ a a' φ ψ t₀ := by
  refine ⟨?_, ?_, h.lifts.congr_param e, h.lifts'.congr_param e,
    fun x hx => let ⟨y, h1, h2⟩ := h.nodes x hx; ⟨y, h1.congr_param e, h2.congr_param e⟩,
    fun x hx => let ⟨y, h1, h2⟩ := h.nodes' x hx; ⟨y, h1.congr_param e, h2.congr_param e⟩⟩
  · obtain ⟨C, h1, h2⟩ := h.par
    exact ⟨C, by rw [e.self_of_nhds]; exact h1, by filter_upwards [h2, e] with t b1 b2; rw [b2, b1]⟩
  · obtain ⟨C, h1, h2⟩ := h.par'
    exact ⟨C, by rw [e.self_of_nhds]; exact h1, by filter_upwards [h2, e] with t b1 b2; rw [b2, b1]⟩

/-- The sum of two constant sc-spaces of parameters is the constant sc-space `P ⊕ P'`. -/
def constProdOp (P P' : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup P']
    [NormedSpace ℝ P'] [FiniteDimensional ℝ P'] :
    ScOperator ((ScBanach.const P).prod (ScBanach.const P')) (ScBanach.const (P × P')) where
  lvl _ := ContinuousLinearMap.id ℝ (P × P')
  incl_comm _ _ := rfl

lemma isScSmooth_constPair {G : ScBanach} {U : Set (G 0)} (hU : IsOpen U) {P P' : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P']
    {f : G 0 → P} {f' : G 0 → P'} (hf : IsScSmooth (F := ScBanach.const P) U f)
    (hf' : IsScSmooth (F := ScBanach.const P') U f') :
    IsScSmooth (F := ScBanach.const (P × P')) U fun x => (f x, f' x) :=
  IsScSmooth.comp (isScDomain_open hU) (isScDomain_univ _) ((constProdOp P P').isScSmooth (isScDomain_univ _))
    (IsScSmooth.scPair (isScDomain_open hU) hf hf') (mapsTo_univ _ _)

end Param

/-! ## 4. The isomorphisms of composites and inverses -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}

open GroupoidStr (TransitionSet)

lemma morIso_inv {φ : (stableMaps om m δ).Mor} {x y : (stableMaps om m δ).Obj}
    (hs : (stableMaps om m δ).toGroupoidStr.src φ = x) (ht : (stableMaps om m δ).toGroupoidStr.tgt φ = y)
    (hs' : (stableMaps om m δ).toGroupoidStr.src ((stableMaps om m δ).toGroupoidStr.inv φ) = y)
    (ht' : (stableMaps om m δ).toGroupoidStr.tgt ((stableMaps om m δ).toGroupoidStr.inv φ) = x) :
    morIso ((stableMaps om m δ).toGroupoidStr.inv φ) hs' ht' = (morIso φ hs ht).symm := by
  subst hs; subst ht; rfl

namespace GoodData

open UniformizingDomain

variable {α α' α'' : StableMap om m 3 (δ 0)} {D : GoodData α} {D' : GoodData α'} {D'' : GoodData α''}
  {o : NodeOrder α.dom} {o' : NodeOrder α'.dom} {o'' : NodeOrder α''.dom} {β β' β'' : ℝ → ℝ} {hβ : IsCutoff β}
  {hβ' : IsCutoff β'} {hβ'' : IsCutoff β''} {hT : TorusConstituents α.dom} {hT' : TorusConstituents α'.dom}
  {hT'' : TorusConstituents α''.dom} {V : D.UniformizingDomain o hβ hT} {V' : D'.UniformizingDomain o' hβ' hT'}
  {V'' : D''.UniformizingDomain o'' hβ'' hT''}

lemma trMap_inv (b : (uniformizer V).Trans (uniformizer V')) (ζ) :
    trMap (V := V') (V' := V) b.inv ζ = trInv b ζ :=
  congrArg (fun Φ : StableMap.Iso _ _ => Φ.φ.φ ζ) (morIso_inv b.src_mor b.tgt_mor b.inv.src_mor b.inv.tgt_mor)

lemma trInv_inv (b : (uniformizer V).Trans (uniformizer V')) (ζ) :
    trInv (V := V') (V' := V) b.inv ζ = trMap b ζ :=
  congrArg (fun Φ : StableMap.Iso _ _ => Φ.φ.symm.φ ζ) (morIso_inv b.src_mor b.tgt_mor b.inv.src_mor b.inv.tgt_mor)

/-- The composite, by representatives. -/
lemma trMap_comp (b' : (uniformizer V').Trans (uniformizer V'')) (b : (uniformizer V).Trans (uniformizer V'))
    (hc : (stableMaps om m δ).toGroupoidStr.src b'.mor = (stableMaps om m δ).toGroupoidStr.tgt b.mor)
    (h : b'.src = b.tgt) {p p' p''} (h1 : trMap b (D.𝒟.proj _ p) = D'.𝒟.proj _ p')
    (h2 : trMap b' (D'.𝒟.proj _ p') = D''.𝒟.proj _ p'') :
    trMap (V := V) (V' := V'') (TransitionSet.comp b' b hc) (D.𝒟.proj _ p) = D''.𝒟.proj _ p'' := by
  obtain ⟨q, φ, q', hs, ht⟩ := b
  obtain ⟨q₁, φ', q'', hs', ht'⟩ := b'
  obtain rfl : q₁ = q' := h
  have e : trIso (V := V) (V' := V'') (TransitionSet.comp ⟨q₁, φ', q'', hs', ht'⟩ ⟨q, φ, q₁, hs, ht⟩ hc) =
      (trIso (V := V) (V' := V') ⟨q, φ, q₁, hs, ht⟩).trans (trIso (V := V') (V' := V'') ⟨q₁, φ', q'', hs', ht'⟩) :=
    morIso_comp _ _ _ _ _ _
  refine (congrArg (fun Φ : StableMap.Iso _ _ => Φ.φ.φ (D.𝒟.proj _ p)) e).trans ?_
  exact (congrArg (trMap (V := V') (V' := V'') ⟨q₁, φ', q'', hs', ht'⟩) h1).trans h2

/-- The inverse of the composite, by representatives. -/
lemma trInv_comp (b' : (uniformizer V').Trans (uniformizer V'')) (b : (uniformizer V).Trans (uniformizer V'))
    (hc : (stableMaps om m δ).toGroupoidStr.src b'.mor = (stableMaps om m δ).toGroupoidStr.tgt b.mor)
    (h : b'.src = b.tgt) {p p' p''} (h1 : trInv b' (D''.𝒟.proj _ p'') = D'.𝒟.proj _ p')
    (h2 : trInv b (D'.𝒟.proj _ p') = D.𝒟.proj _ p) :
    trInv (V := V) (V' := V'') (TransitionSet.comp b' b hc) (D''.𝒟.proj _ p'') = D.𝒟.proj _ p := by
  obtain ⟨q, φ, q', hs, ht⟩ := b
  obtain ⟨q₁, φ', q'', hs', ht'⟩ := b'
  obtain rfl : q₁ = q' := h
  have e : trIso (V := V) (V' := V'') (TransitionSet.comp ⟨q₁, φ', q'', hs', ht'⟩ ⟨q, φ, q₁, hs, ht⟩ hc) =
      (trIso (V := V) (V' := V') ⟨q, φ, q₁, hs, ht⟩).trans (trIso (V := V') (V' := V'') ⟨q₁, φ', q'', hs', ht'⟩) :=
    morIso_comp _ _ _ _ _ _
  refine (congrArg (fun Φ : StableMap.Iso _ _ => Φ.φ.symm.φ (D''.𝒟.proj _ p'')) e).trans ?_
  exact (congrArg (trInv (V := V) (V' := V') ⟨q, φ, q₁, hs, ht⟩) h1).trans h2

/-! ## 5. The closure properties -/

lemma isInducing_val : Topology.IsInducing fun x : V.Space => x.down.1 :=
  Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing

/-- **The group element `g` acts by a smooth family of isomorphisms** `α_{q(t)} → α_{g ∗ q(t)}`. -/
lemma smoothIsoAt_hat (g : V.Grp) {T : Type*} [TopologicalSpace T] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {θ : T → P} {r : T → V.Space} {t₀ : T} (hθ : ContinuousAt θ t₀)
    (ha : SmoothGluingAt θ (fun t => gl (UniformizingDomain.par (r t))) t₀) :
    SmoothIsoAt D.𝒟 D.𝒟 θ (fun t => gl (trSrc (V := V) (V' := V) ((uniformizer V).hat (g, r t))))
      (fun t => gl (trTgt (V := V) (V' := V) ((uniformizer V).hat (g, r t))))
      (fun t => trMap (V := V) (V' := V) ((uniformizer V).hat (g, r t)))
      (fun t => trInv (V := V) (V' := V) ((uniformizer V).hat (g, r t))) t₀ :=
  smoothIsoAt_of_transports (D.mapsDisks g.down) hθ ha (fun _ => rfl) (fun t => transports_gl g.down rfl)
    (fun t p hp => famIso_proj hT g.down rfl hp) fun t ζ => trInv_trMap _ ζ

theorem isSmoothGerm_hat (g : V.Grp) : IsSmoothGerm V V (fun x => (uniformizer V).hat (g, x)) univ := by
  intro x₀ _
  refine ⟨univ, isOpen_univ, mem_univ _, ⟨D.act g.down, D.isScSmooth_act g.down (isScDomain_univ _), fun _ _ _ => rfl⟩,
    α.dom.nodes → ℂ, inferInstance, inferInstance, inferInstance, fun p => p.1,
    (ScBanach.prodFstOp (ScBanach.const (α.dom.nodes → ℂ)) (D.Vsp.prod D.Eu)).isScSmooth (isScDomain_univ _),
    fun x _ _ => ?_⟩
  exact smoothIsoAt_hat (r := id) g (continuous_fst.continuousAt.comp isInducing_val.continuous.continuousAt)
    ⟨id, Eventually.of_forall fun _ => contDiffAt_id, Eventually.of_forall fun _ => rfl⟩

theorem IsSmoothGerm.transl {Φ : V.Space → (uniformizer V).Trans (uniformizer V')} {S : Set V.Space}
    (h : IsSmoothGerm V V' Φ S) (g : V'.Grp) :
    IsSmoothGerm V V' (fun x => GWMemoir.transl (Ψ := uniformizer V) (Ψ' := uniformizer V') g (Φ x)) S := by
  intro x₀ hx₀
  obtain ⟨N, hN, hxN, ⟨f, hf, hfe⟩, P, i1, i2, i3, θ, hθ, hiso⟩ := h x₀ hx₀
  refine ⟨N, hN, hxN, ⟨D'.act g.down ∘ f, IsScSmooth.comp (isScDomain_open hN) (isScDomain_univ _)
    (D'.isScSmooth_act g.down (isScDomain_univ _)) hf (mapsTo_univ _ _), fun x hx hxN' => ?_⟩, P, i1, i2, i3, θ, hθ,
    fun x hx hxN' => ?_⟩
  · exact congrArg (D'.act g.down) (hfe x hx hxN')
  · have hc : ContinuousAt (fun x : V.Space => θ x.down.1) x :=
      ContinuousAt.comp (g := θ) (f := fun x : V.Space => x.down.1)
        ((continuousOn_of_isScSmooth hθ).continuousAt (hN.mem_nhds hxN')) isInducing_val.continuous.continuousAt
    have h1 := hiso x hx hxN'
    have h2 := smoothIsoAt_hat (r := fun x => (show V'.Space from (Φ x).tgt)) g hc h1.par'
    have hcc : ∀ y, (stableMaps om m δ).toGroupoidStr.src ((uniformizer V').hat (g, (Φ y).tgt)).mor =
        (stableMaps om m δ).toGroupoidStr.tgt (Φ y).mor := fun y => TransitionSet.mor_composable_of_src_eq_tgt rfl
    have h3 := h1.comp h2 hc hc (Eventually.of_forall fun _ => rfl)
      (χ := fun x => trMap (V := V) (V' := V') (GWMemoir.transl (Ψ := uniformizer V) (Ψ' := uniformizer V') g (Φ x)))
      (χi := fun x => trInv (V := V) (V' := V') (GWMemoir.transl (Ψ := uniformizer V) (Ψ' := uniformizer V') g (Φ x)))
      (Eventually.of_forall fun y p p' p'' k1 k2 => trMap_comp _ (Φ y) (hcc y) rfl k1 k2)
      (Eventually.of_forall fun y p p' p'' k1 k2 => trInv_comp _ (Φ y) (hcc y) rfl k1 k2)
    exact h3.change (π := fun w => (w, w)) (contDiff_id.prodMk contDiff_id) fun _ => rfl

/-- **Compositions**, for a family `Ξ` which is the composite where it is defined. -/
theorem IsSmoothGerm.comp {Φ : V.Space → (uniformizer V).Trans (uniformizer V')}
    {Φ' : V'.Space → (uniformizer V').Trans (uniformizer V'')} {Ξ : V.Space → (uniformizer V).Trans (uniformizer V'')}
    {S : Set V.Space} {S' : Set V'.Space} (h : IsSmoothGerm V V' Φ S) (h' : IsSmoothGerm V' V'' Φ' S') (hS : IsOpen S)
    (hS' : IsOpen S') (hsrc' : ∀ y ∈ S', (Φ' y).src = y)
    (hct : ContinuousOn (fun x => (show V'.Space from (Φ x).tgt)) S)
    (hΞ : ∀ x ∈ S, (show V'.Space from (Φ x).tgt) ∈ S' → ∃ hc, Ξ x = TransitionSet.comp (Φ' (Φ x).tgt) (Φ x) hc) :
    IsSmoothGerm V V'' Ξ (S ∩ (fun x => (show V'.Space from (Φ x).tgt)) ⁻¹' S') := by
  let τ : V.Space → V'.Space := fun x => (Φ x).tgt
  have hU : IsOpen (S ∩ τ ⁻¹' S') := hct.isOpen_inter_preimage hS hS'
  rintro x₀ ⟨hx₀, hy₀⟩
  obtain ⟨N, hN, hxN, ⟨f, hf, hfe⟩, P, i1, i2, i3, θ, hθ, hiso⟩ := h x₀ hx₀
  obtain ⟨N', hN', hyN', ⟨f', hf', hfe'⟩, P', j1, j2, j3, θ', hθ', hiso'⟩ := h' _ hy₀
  have hfc := continuousOn_of_isScSmooth hf
  have hM : IsOpen (N ∩ f ⁻¹' N') := hfc.isOpen_inter_preimage hN hN'
  have hτ : ∀ x ∈ S, x.down.1 ∈ N → (τ x).down.1 = f x.down.1 := fun x hx hxN' => hfe x hx hxN'
  have hdM := isScDomain_open (X := D.ParSp) hM
  have hfM := IsScSmooth.of_subset hdM inter_subset_left hf
  have hmap : MapsTo f (N ∩ f ⁻¹' N') N' := fun _ hx => hx.2
  refine ⟨N ∩ f ⁻¹' N', hM, ⟨hxN, by rw [mem_preimage, ← hτ x₀ hx₀ hxN]; exact hyN'⟩,
    ⟨f' ∘ f, IsScSmooth.comp hdM (isScDomain_open hN') hf' hfM hmap, ?_⟩, P × P', inferInstance, inferInstance,
    inferInstance, fun p => (θ p, θ' (f p)), isScSmooth_constPair hM (IsScSmooth.of_subset hdM inter_subset_left hθ)
      (IsScSmooth.comp hdM (isScDomain_open hN') hθ' hfM hmap), ?_⟩
  · rintro x ⟨hx, hx'⟩ ⟨hx1, hx2⟩
    obtain ⟨hc, e⟩ := hΞ x hx hx'
    have e1 := hτ x hx hx1
    have e2 : (trTgt (Φ' (τ x))).1 = f' (τ x).down.1 := hfe' (τ x) hx' (by change (τ x).down.1 ∈ N'; rw [e1]; exact hx2)
    change (trTgt (Ξ x)).1 = f' (f x.down.1)
    rw [e, ← e1]; exact e2
  · rintro x ⟨hx, hx'⟩ ⟨hx1, hx2⟩
    have hx2' : (τ x).down.1 ∈ N' := by rw [hτ x hx hx1]; exact hx2
    have hτc : ContinuousAt τ x := hct.continuousAt (hS.mem_nhds hx)
    have hv := (isInducing_val (V := V)).continuous.continuousAt (x := x)
    have hv' := (isInducing_val (V := V')).continuous.continuousAt (x := τ x)
    have hc1 : ContinuousAt (fun x : V.Space => θ x.down.1) x :=
      ContinuousAt.comp (g := θ) (f := fun x : V.Space => x.down.1)
        ((continuousOn_of_isScSmooth hθ).continuousAt (hN.mem_nhds hx1)) hv
    have hc2 : ContinuousAt (fun x : V.Space => θ' (τ x).down.1) x :=
      ContinuousAt.comp (g := θ') (f := fun x : V.Space => (τ x).down.1)
        ((continuousOn_of_isScSmooth hθ').continuousAt (hN'.mem_nhds hx2'))
        (ContinuousAt.comp (g := fun y : V'.Space => y.down.1) (f := τ) hv' hτc)
    have ev := hU.mem_nhds ⟨hx, hx'⟩
    have h1 := hiso x hx hx1
    have h2 := (hiso' (τ x) hx' hx2').comp_map (r := τ) hτc
    have evs : ∀ᶠ y in 𝓝 x, trSrc (Φ' (τ y)) = trTgt (Φ y) := by
      filter_upwards [ev] with y hy
      exact trSrc_eq (hsrc' _ hy.2)
    -- the composites
    have key : ∀ y, ∃ (χ : D.𝒟.Glued (gl (trSrc (Φ y))).toPlumbing → D''.𝒟.Glued (gl (trTgt (Φ' (τ y)))).toPlumbing)
        (χi : D''.𝒟.Glued (gl (trTgt (Φ' (τ y)))).toPlumbing → D.𝒟.Glued (gl (trSrc (Φ y))).toPlumbing),
        y ∈ S ∩ τ ⁻¹' S' → (∀ p p' p'', trMap (Φ y) (D.𝒟.proj _ p) = D'.𝒟.proj _ p' →
            trMap (Φ' (τ y)) (D'.𝒟.proj _ p') = D''.𝒟.proj _ p'' → χ (D.𝒟.proj _ p) = D''.𝒟.proj _ p'') ∧
          (∀ p p' p'', trInv (Φ' (τ y)) (D''.𝒟.proj _ p'') = D'.𝒟.proj _ p' →
            trInv (Φ y) (D'.𝒟.proj _ p') = D.𝒟.proj _ p → χi (D''.𝒟.proj _ p'') = D.𝒟.proj _ p) ∧
          gl (trSrc (Ξ y)) = gl (trSrc (Φ y)) ∧ gl (trTgt (Ξ y)) = gl (trTgt (Φ' (τ y))) ∧
          (∀ p p'', χ (D.𝒟.proj _ p) = D''.𝒟.proj _ p'' → trMap (Ξ y) (D.𝒟.proj _ p) = D''.𝒟.proj _ p'') ∧
          ∀ p'' p, χi (D''.𝒟.proj _ p'') = D.𝒟.proj _ p → trInv (Ξ y) (D''.𝒟.proj _ p'') = D.𝒟.proj _ p := by
      intro y
      by_cases hy : y ∈ S ∩ τ ⁻¹' S'
      · obtain ⟨hc, e⟩ := hΞ y hy.1 hy.2
        have hs : (Φ' (τ y)).src = (Φ y).tgt := hsrc' _ hy.2
        refine ⟨trMap (V := V) (V' := V'') (TransitionSet.comp (Φ' (Φ y).tgt) (Φ y) hc),
          trInv (V := V) (V' := V'') (TransitionSet.comp (Φ' (Φ y).tgt) (Φ y) hc), fun _ =>
          ⟨fun p p' p'' => trMap_comp _ _ hc hs, fun p p' p'' => trInv_comp _ _ hc hs, ?_⟩⟩
        rw [e]
        exact ⟨rfl, rfl, fun _ _ h => h, fun _ _ h => h⟩
      · exact ⟨fun _ => D''.𝒟.proj _ (dom_nonempty (𝒟 := D''.𝒟) (c := (gl (trTgt (Φ' (τ y)))).toPlumbing)).some,
          fun _ => D.𝒟.proj _ (dom_nonempty (𝒟 := D.𝒟) (c := (gl (trSrc (Φ y))).toPlumbing)).some, fun h => absurd h hy⟩
    choose χ χi hχ using key
    have h3 := h1.comp h2 hc1 hc2 (evs.mono fun y hy => by rw [hy]) (χ := χ) (χi := χi)
      (by filter_upwards [ev] with y hy using (hχ y hy).1) (by filter_upwards [ev] with y hy using (hχ y hy).2.1)
    have h4 := h3.congr (a₁ := fun y => gl (trSrc (Ξ y))) (a₁' := fun y => gl (trTgt (Ξ y)))
      (φ₁ := fun y => trMap (Ξ y)) (ψ₁ := fun y => trInv (Ξ y))
      (by filter_upwards [ev] with y hy using (hχ y hy).2.2.1) (by filter_upwards [ev] with y hy using (hχ y hy).2.2.2.1)
      (by filter_upwards [ev] with y hy using (hχ y hy).2.2.2.2.1)
      (by filter_upwards [ev] with y hy using (hχ y hy).2.2.2.2.2)
    refine h4.congr_param ?_
    filter_upwards [hS.mem_nhds hx, hv.eventually (hN.mem_nhds hx1)] with y hy hy'
    change (θ y.down.1, θ' (f y.down.1)) = (θ y.down.1, θ' (τ y).down.1)
    rw [hτ y hy hy']

/-- **Inverses.** -/
theorem IsSmoothGerm.inv {Φ : V.Space → (uniformizer V).Trans (uniformizer V')} {S : Set V.Space}
    {ginv : V'.Space → V.Space} (h : IsSmoothGerm V V' Φ S) (hsrc : ∀ x ∈ S, (Φ x).src = x)
    (hd : V.polyfold.IsScDiffeoOn V'.polyfold (fun x => (Φ x).tgt) ginv S ((fun x => (Φ x).tgt) '' S)) :
    IsSmoothGerm V' V (fun y => (Φ (ginv y)).inv) ((fun x => (Φ x).tgt) '' S) := by
  intro y₀ hy₀
  have hgS : ∀ y ∈ (fun x => (show V'.Space from (Φ x).tgt)) '' S, ginv y ∈ S := fun y hy => hd.mapsTo_inv hy
  have hU := hd.isScSmoothOn_inv.isOpen
  obtain ⟨N, hN, hxN, -, P, i1, i2, i3, θ, hθ, hiso⟩ := h _ (hgS y₀ hy₀)
  obtain ⟨N', f, hN', hyN', hf, hfe⟩ := exists_ambient_of_isScSmoothOn V'.isScRetract ⟨0, V'.zero_mem_dom⟩ V.isScRetract
    ⟨0, V.zero_mem_dom⟩ (isOpen_univ.prod isOpen_univ) hd.isScSmoothOn_inv hy₀
  have hM : IsOpen (N' ∩ f ⁻¹' N) := (continuousOn_of_isScSmooth hf).isOpen_inter_preimage hN' hN
  have hdM := isScDomain_open (X := D'.ParSp) hM
  have hfM := IsScSmooth.of_subset hdM inter_subset_left hf
  refine ⟨N' ∩ f ⁻¹' N, hM, ⟨hyN', by rw [mem_preimage, ← hfe y₀ hy₀ hyN']; exact hxN⟩, ⟨f, hfM, fun y hy hyN => ?_⟩,
    P, i1, i2, i3, θ ∘ f, IsScSmooth.comp hdM (isScDomain_open hN) hθ hfM fun _ hx => hx.2, fun y hy hyN => ?_⟩
  · have e1 : (show V.Space from (Φ (ginv y)).src).down.1 = (ginv y).down.1 :=
      congrArg (fun x : V.Space => x.down.1) (hsrc _ (hgS y hy))
    exact e1.trans (hfe y hy hyN.1)
  · have hgc : ContinuousAt ginv y := hd.isScSmoothOn_inv.continuousOn.continuousAt (hU.mem_nhds hy)
    have hx : (ginv y).down.1 ∈ N := by rw [hfe y hy hyN.1]; exact hyN.2
    have h1 := ((hiso _ (hgS y hy) hx).symm.comp_map (r := ginv) hgc).congr
      (a₁ := fun y => gl (trSrc (V := V') (V' := V) (Φ (ginv y)).inv))
      (a₁' := fun y => gl (trTgt (V := V') (V' := V) (Φ (ginv y)).inv))
      (φ₁ := fun y => trMap (V := V') (V' := V) (Φ (ginv y)).inv)
      (ψ₁ := fun y => trInv (V := V') (V' := V) (Φ (ginv y)).inv) (Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun t p p' hp => (trMap_inv _ _).trans hp)
      (Eventually.of_forall fun t p p' hp => (trInv_inv _ _).trans hp)
    refine h1.congr_param ?_
    filter_upwards [hU.mem_nhds hy, (isInducing_val (V := V')).continuous.continuousAt.eventually (hN'.mem_nhds hyN.1)]
      with z hz hz'
    exact congrArg θ (hfe z hz hz').symm

end GoodData

/-! ## 6. The closure properties for the uniformizer construction -/

open GoodData GoodData.UniformizingDomain

/-- **Core-smoothness is stable under the operations of the transition groupoid**: it contains the families
`q ↦ (g, q)`, and it is stable under translation by the groups, inversion and composition. -/
theorem csClosed_good : CSClosed (goodUniformizers om m δ) (goodCS om m δ) where
  hat := by
    rintro ⟨_, a, ha, α, D, hD, o, β, hβ, hT, V, rfl⟩ g
    exact (goodCS_iff _ _).2 (isSmoothGerm_hat g)
  transl := by
    rintro ⟨_, a, ha, α, D, hD, o, β, hβ, hT, V, rfl⟩ ⟨_, a', ha', α', D', hD', o', β', hβ', hT', V', rfl⟩ Φ S g h
    exact (goodCS_iff _ _).2 (((goodCS_iff _ _).1 h).transl g)
  inv := by
    rintro ⟨_, a, ha, α, D, hD, o, β, hβ, hT, V, rfl⟩ ⟨_, a', ha', α', D', hD', o', β', hβ', hT', V', rfl⟩ Φ S ginv h _ h2 h3
    exact (goodCS_iff _ _).2 (((goodCS_iff _ _).1 h).inv h2 h3)
  comp := by
    rintro ⟨_, a, ha, α, D, hD, o, β, hβ, hT, V, rfl⟩ ⟨_, a', ha', α', D', hD', o', β', hβ', hT', V', rfl⟩
      ⟨_, a₂, ha₂, α₂, D₂, hD₂, o₂, β₂, hβ₂, hT₂, V₂, rfl⟩ Φ Φ' S S' d h h' hS hS' _ hs' hc
    refine (goodCS_iff _ _).2 (((goodCS_iff _ _).1 h).comp ((goodCS_iff _ _).1 h') hS hS' hs' hc fun x _ hx' => ?_)
    have hcc := TransitionSet.mor_composable_of_src_eq_tgt (hs' _ hx')
    exact ⟨hcc, compGerm_eq _ _ _ _ _ hcc⟩

end GWMemoir.General
