import SFT.Perturbation.EndBlindDeep
import SFT.Perturbation.EndBlindSame
import SFT.Perturbation.EndBlindTransition
import SFT.Perturbation.EndBlindChart

/-!
# The class of end-blind multisections does not depend on the charts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10 and §18.1; HWZ, *Polyfold and Fredholm Theory*, Definitions 16.3.1, 16.3.3.

The conditions of `EndBlindClass.lean` are stated in a trivialization of `ℰ_J` near `x` by a chart, for discs at the free punctures of the chart. Two trivializations differ by the action of a germ of transitions `Φ_p` of buildings.

* `CRChart.toForms_trans`: on forms, the action of a transition is the push forward by its isomorphism.
* **`ChartTriv.exists_germ`**: two trivializations differ by a core-smooth germ of transitions which does not see the maps near the free punctures.
* **`ChartTriv.exists_isBlind`**: an end-blind section, or function, in one trivialization is one in the other, near `x` and for a larger depth.
* `ChartTriv.isBlindRep_of`, `ChartTriv.isBlindFn_of`: independence of the chart, the trivialization and the discs.
* **`ebClass_mem_iff`**, **`ebClass_fn_iff`**: it is enough to verify the condition in one trivialization, for one choice of discs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor
open Polyfold.GCT.VectorBundle Polyfold.StrongBundle Polyfold.SBLocalization

noncomputable section

namespace SFT

open BuildingDisks NodedSurface ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}

/-! ## 1. Forms and depth under one transition -/

namespace ChartData

variable {X X' : ChartData δ} {hX : X.IsFull} {hX' : X'.IsFull}

theorem conj_apply {Y Y' Z Z' : NodedSurface} (f : Y.Iso Y') (g : Z.Iso Z') (e : Y.Iso Z) (ζ : Y.S) (v : E2) :
    ((f.symm.trans e).trans g).φ (f.φ ζ) = g.φ (e.φ ζ) ∧ ((f.symm.trans e).trans g).D (f.φ ζ) (f.D ζ v) = g.D (e.φ ζ) (e.D ζ v) := by
  have h3 : (f.symm.trans e).φ (f.φ ζ) = e.φ ζ := congrArg e.φ (f.symm_φ_apply ζ)
  refine ⟨congrArg g.φ h3, ?_⟩
  rw [NodedSurface.Iso.D_trans, h3, NodedSurface.Iso.D_trans, f.symm_φ_apply]
  exact congrArg (fun u => g.D (e.φ ζ) (e.D ζ u)) (f.D_symm_apply ζ v)

/-- **The targets agree off `R'`**, if the sources agree off `R`. -/
theorem SameOff.agreesOff {W R : Set X.Srf.S} {R' : Set X'.Srf.S} {b b' : (X.uniformizer hX).Trans (X'.uniformizer hX')} (h : SameOff W b b') (hR : R ⊆ W) (hb : MapsDeep (trIso b) R R')
    (ha : AgreesOff R (trSrc b).down (trSrc b').down) : AgreesOff R' (trTgt b).down (trTgt b').down := by
  obtain ⟨h1, h2⟩ := h (ha.mono hR)
  obtain ⟨-, e, e1, e2⟩ := ha
  refine ⟨h1, ((trIso b).symm.φ.trans e).trans (trIso b').φ, fun y _ => h2 e e1 y, ?_⟩
  have k1 := (trIso b).symm.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt ∅
  have k2 := (trIso b').agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt ∅
  refine ((k1.trans e2).trans k2).mono ?_
  rintro ζ ((hζ | hζ) | hζ)
  · exact absurd hζ (notMem_empty _)
  · have h3 := hb _ hζ
    rwa [show (trIso b).φ.φ ((trIso b).symm.φ.φ ζ) = ζ from NodedSurface.Iso.φ_symm_apply (trIso b).φ ζ] at h3
  · exact absurd hζ (notMem_empty _)

theorem VanishesOn.of_act {R : Set X.Srf.S} {R' : Set X'.Srf.S} {b : (X.uniformizer hX).Trans (X'.uniformizer hX')} (hb : MapsDeep (trIso b) R R')
    {η : (glued (trSrc b).down.1 (trSrc b).down.2).mu δ 0} (h : VanishesOn (p := (trTgt b).down) R' ((trIso b).act 0 η)) : VanishesOn (p := (trSrc b).down) R η := fun ζ hζ => ContinuousLinearMap.ext fun v => by
  have h1 := h _ (hb ζ hζ)
  rw [← (trIso b).act_apply_φ η ζ v, h1]; rfl

theorem act_conj {α α' β β' : Building H 3 (δ.δ 0).δ} (f : α.Iso α') (g : β.Iso β') (e : α.dom.Iso β.dom) {η : α.mu δ 0} {η' : β.mu δ 0}
    (h : ∀ ζ v, (g.act 0 η').1 (((f.symm.φ.trans e).trans g.φ).φ ζ) (((f.symm.φ.trans e).trans g.φ).D ζ v) = (f.act 0 η).1 ζ v) (ζ : α.dom.S) (v : E2) : η'.1 (e.φ ζ) (e.D ζ v) = η.1 ζ v := by
  obtain ⟨k1, k2⟩ := conj_apply f.φ g.φ e ζ v
  refine (g.act_apply_φ η' (e.φ ζ) (e.D ζ v)).symm.trans (Eq.trans ?_ ((h (f.φ.φ ζ) (f.φ.D ζ v)).trans (f.act_apply_φ η ζ v)))
  exact (congrArg₂ (fun z u => (g.act 0 η').1 z u) k1 k2).symm

theorem SameForm.of_act {W : Set X.Srf.S} {b b' : (X.uniformizer hX).Trans (X'.uniformizer hX')} (hW : SameOff W b b') (ha : AgreesOff W (trSrc b).down (trSrc b').down)
    {η : (glued (trSrc b).down.1 (trSrc b).down.2).mu δ 0} {η' : (glued (trSrc b').down.1 (trSrc b').down.2).mu δ 0}
    (h : SameForm (p := (trTgt b).down) (p' := (trTgt b').down) ((trIso b).act 0 η) ((trIso b').act 0 η')) : SameForm (p := (trSrc b).down) (p' := (trSrc b').down) η η' := fun e he =>
  act_conj (trIso b) (trIso b') e (h _ fun y _ => (hW ha).2 e he y)

/-- A core-smooth germ maps small neighbourhoods of the free punctures, and of the nodes and interface pairs, into given ones. -/
theorem IsSmoothGerm.exists_deep {Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')} {S : Set X.Space} (h : IsSmoothGerm hX hX' Φ S) {x₀ : X.Space} (hx : x₀ ∈ S)
    {W' W₁' : Set X'.Srf.S} (hW' : IsOpen W') (h1 : X'.freePts ⊆ W') (hW₁' : IsOpen W₁') (h2 : openNodes (trTgt (Φ x₀)).down.1 ⊆ W₁') :
    ∃ W W₁ : Set X.Srf.S, IsOpen W ∧ X.freePts ⊆ W ∧ IsOpen W₁ ∧ openNodes (trSrc (Φ x₀)).down.1 ⊆ W₁ ∧ ∀ᶠ x in 𝓝 x₀, MapsDeep (trIso (Φ x)) W W' ∧ MapsDeep (trIso (Φ x)) W₁ W₁' := by
  obtain ⟨N, hN, hxN, -, P, i1, i2, i3, θ, hθ, h3⟩ := h x₀ hx
  have h4 := h3 x₀ hx hxN
  clear h3 h
  obtain ⟨t₀⟩ := x₀
  have hup : Continuous (ULift.up : X.O → X.Space) := continuous_uliftUp
  have hdn : Continuous (ULift.down : X.Space → X.O) := continuous_uliftDown
  have k1 : SmoothFamilyAt (fun t : X.O => θ t.1) (fun t => (trSrc (Φ ⟨t⟩)).down.1) (fun t => (trTgt (Φ ⟨t⟩)).down.1)
      (isoRel (hp := fun t => (trSrc (Φ ⟨t⟩)).down.2) (hp' := fun t => (trTgt (Φ ⟨t⟩)).down.2) fun t => trIso (Φ ⟨t⟩)) t₀ :=
    SmoothFamilyAt.comp_map (θ := fun x : X.Space => θ x.down.1) (p := fun x => (trSrc (Φ x)).down.1) (p' := fun x => (trTgt (Φ x)).down.1) (R := fun x => trRel (Φ x)) (r := (ULift.up : X.O → X.Space)) (t₁ := t₀) h4 hup.continuousAt
  have k2 : ContinuousAt (fun t : X.O => θ t.1) t₀ := by
    have e := continuousOn_of_isScSmooth hθ _ ⟨hxN, r_nonneg t₀.2⟩
    have e2 : Tendsto (fun t : X.O => t.1) (𝓝 t₀) (𝓝[N ∩ {p | ∀ m, 0 ≤ p.1.1 m}] t₀.1) :=
      tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt, (continuous_subtype_val.continuousAt.eventually (hN.mem_nhds hxN)).mono fun t ht => ⟨ht, r_nonneg t.2⟩⟩
    exact e.tendsto.comp e2
  obtain ⟨W, a1, a2, a3⟩ := exists_deep_free k1 k2 hW' h1
  obtain ⟨W₁, b1, b2, b3⟩ := exists_deep_nodes k1 k2 hW₁' h2
  exact ⟨W, W₁, a1, a2, b1, b2, (hdn.continuousAt (x := ⟨t₀⟩)).eventually (a3.and b3)⟩

/-- A small disc lies in a given neighbourhood of the points. -/
theorem exists_discPart_subset_open {Z : Set X.Srf.S} (hZ : Z.Finite) {d : X.Srf.S → OpenPartialHomeomorph X.Srf.S ℂ} (hd : ∀ z ∈ Z, X.Srf.IsHolChart (d z) z) {W : Set X.Srf.S} (hW : IsOpen W) (h : Z ⊆ W) :
    ∃ L : ℝ, discPart d Z L ⊆ W := by
  have h1 : ∀ z : Z, ∃ L₀ : ℝ, ∀ y ∈ (d z).source, ‖d z y‖ < Real.exp (-2 * Real.pi * L₀) → y ∈ W := fun z => exists_disc_subset (hd z z.2) (hW.mem_nhds (h z.2))
  choose L hL using h1
  have := hZ.to_subtype
  obtain ⟨M, hM⟩ := (Set.finite_range L).bddAbove
  refine ⟨M, fun y ⟨z, hz, h2, h3⟩ => hL ⟨z, hz⟩ y h2 (h3.trans_le (Real.exp_le_exp.2 ?_))⟩
  nlinarith [Real.pi_pos, hM ⟨⟨z, hz⟩, rfl⟩]

end ChartData

/-! ## 2. The transitions between two trivializations -/

variable [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

/-- **The forms of `Φ(b, k)` are the push forward of those of `k`.** -/
theorem CRChart.toForms_trans (i j : CRChart δ 𝒞) (b : (i.X.uniformizer i.full).Trans (j.X.uniformizer j.full)) (k : i.D.Total) (hk : i.D.proj k = trSrc b) (k' : j.D.Total)
    (hk' : j.D.proj k' = trTgt b) (h : k' = BundleChartOver.trans (i.bundleChart 𝒬) (j.bundleChart 𝒬) b k hk) : j.D.toForms (trTgt b) ⟨k', hk'⟩ = (trIso b).act 0 (i.D.toForms (trSrc b) ⟨k, hk⟩) := by
  obtain ⟨⟨k₁, hk₁⟩, h1⟩ := (j.D.toForms (trTgt b)).surjective ((trIso b).act 0 (i.D.toForms (trSrc b) ⟨k, hk⟩))
  obtain rfl : k₁ = k' := (CRChart.eq_trans 𝒬 i j b k k₁ hk hk₁ h1).trans h.symm
  exact h1

namespace ChartTriv

variable {x : a.S.A.Obj}

/-- The forms at `y` in terms of a point `q` of the chart with `q = ψ(y)`. -/
theorem exists_form (T : ChartTriv a x) {y : a.S.A.Obj} (hy : y ∈ T.V) (w : a.S.A.P ⁻¹' {y}) : ∃ h : T.i.D.proj (T.Φ w) = T.ψ y, T.form y w = T.i.D.toForms (T.ψ y) ⟨T.Φ w, h⟩ := by
  obtain ⟨L, hL⟩ := T.iso.fiber_linear y hy
  have h : T.i.D.proj (T.Φ w) = T.ψ y := by rw [← hL w]; exact (L w).2
  exact ⟨h, T.form_apply hy w h⟩

/-- **Two trivializations differ by the action of a germ of transitions**, which is core-smooth and does not see the maps near the free punctures. -/
theorem exists_germ (T' T : ChartTriv a x) : ∃ (S : Set T'.i.X.Space) (Φ : T'.i.X.Space → (T'.i.X.uniformizer T'.i.full).Trans (T.i.X.uniformizer T.i.full)) (W : Set T'.i.X.Srf.S), IsOpen S ∧ T'.ψ x ∈ S ∧
    IsSmoothGerm T'.i.full T.i.full Φ S ∧ IsOpen W ∧ T'.i.X.freePts ⊆ W ∧ (∀ p ∈ S, ∀ q ∈ S, SameOff W (Φ p) (Φ q)) ∧ ∀ᶠ y in 𝓝 x, y ∈ T'.V ∧ y ∈ T.V ∧ T'.ψ y ∈ S ∧
      trSrc (Φ (T'.ψ y)) = T'.ψ y ∧ trTgt (Φ (T'.ψ y)) = T.ψ y ∧ ∀ (w : a.S.A.P ⁻¹' {y}) (h : T'.i.D.proj (T'.Φ w) = trSrc (Φ (T'.ψ y))) (h' : T.i.D.proj (T.Φ w) = trTgt (Φ (T'.ψ y))),
        T.i.D.toForms (trTgt (Φ (T'.ψ y))) ⟨T.Φ w, h'⟩ = (trIso (Φ (T'.ψ y))).act 0 (T'.i.D.toForms (trSrc (Φ (T'.ψ y))) ⟨T'.Φ w, h⟩) := by
  have hVo := T'.iso.base.isOpen_source.inter T.iso.base.isOpen_source
  have h1 := (T.iso.restrict_image hVo inter_subset_right).comp (T'.iso.restrict_image hVo inter_subset_left).symm
  have hB := (CRChart.hasBundleTransitions 𝒬 H₃).isBundleTrans
  obtain ⟨a₀, a1, a2, a3⟩ := exists_trans_of_isLocalIso₂ (D := fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) hB (CRChart.isCovering 𝒬 h𝒞) 𝒬.isZhou_isEffective.2.1 𝒬.isZhou_isEffective.2.2.1 (CRChart.mem_F 𝒬)
    (i := T'.i) (j := T.i) h1 (by
      rintro k hk
      have k1 := T'.iso.restrict_image hVo inter_subset_left
      have k2 := k1.right_inv hk
      have k3 : a.S.A.P (T'.Φinv k) ∈ T'.V ∩ T.V := k1.symm.mapsTo hk
      refine (T.orbit _ k3.2).symm.trans ((T'.orbit _ k3.1).trans ?_)
      exact congrArg _ (congrArg _ k2)) (p₀ := T'.ψ x) ⟨x, ⟨T'.mem, T.mem⟩, rfl⟩
  let b₀ : (T'.i.X.uniformizer T'.i.full).Trans (T.i.X.uniformizer T.i.full) := a₀
  obtain ⟨S₁, hdS, hS₁, haS, h0, hs, -, hcs⟩ := 𝒬.T_germ (Ψ := T'.i.unif) (Ψ' := T.i.unif) b₀
  have c := (buildingCS_iff T'.i.unif.2 T.i.unif.2).1 hcs
  obtain ⟨S, Φ, W, c1, c2, c3, c4, c5, c6, c7, c8⟩ := exists_smoothGerm_sameOff b₀
  have c2' : T'.ψ x ∈ S := a1 ▸ c2
  refine ⟨S, Φ, W, c1, c2', c5, c6, c7, c8, ?_⟩
  have e1 := c.eventually_eq c5 hS₁ c1 hs c4 haS c2 (h0.trans c3.symm)
  obtain ⟨V, v1, v2, v3⟩ := _root_.mem_nhds_iff.1 (e1.and ((𝒬.T.isOpen_dom T'.i.unif T.i.unif b₀).mem_nhds (𝒬.T.mem_dom _ _ _)))
  have hNo := 𝒬.T.isOpen_image_map T'.i.unif T.i.unif b₀ v2 fun q hq => (v1 hq).2
  have hNo' : IsOpen (X := 𝒬.construction.Tr (T'.i.pUnif 𝒬) (T.i.pUnif 𝒬)) (𝒬.T.map T'.i.unif T.i.unif b₀ '' V) := ((basicOf (buildingUniformizers δ 𝒞) 𝒬.T).isOpen_M_iff (F := 𝒬.T) rfl).2 hNo
  have hc : ContinuousAt T'.ψ x := T'.iso.base.isScSmoothOn.continuousOn.continuousAt (T'.iso.base.isOpen_source.mem_nhds T'.mem)
  filter_upwards [hc.eventually (a3 _ (hNo'.mem_nhds ⟨_, v3, h0⟩)), hVo.mem_nhds ⟨T'.mem, T.mem⟩, hc.eventually (c1.mem_nhds c2')] with y b1 b2 b3
  obtain ⟨-, b, ⟨q, hq, rfl⟩, b4, b5, b6⟩ := b1
  have e2 : Φ q = 𝒬.T.map T'.i.unif T.i.unif b₀ q := (v1 hq).1.symm
  have e3 : q = T'.ψ y := (hs q (hdS (v1 hq).2)).symm.trans b4
  subst e3
  have k1 := T'.iso.restrict_image hVo inter_subset_left
  have k2 : T'.ψinv (T'.ψ y) = y := T'.iso.base.left_inv y b2.1
  refine ⟨b2.1, b2.2, b3, ?_⟩
  rw [e2]
  refine ⟨b4, b5.trans (congrArg T.ψ k2), fun w h h' => ?_⟩
  refine CRChart.toForms_trans (𝒬 := 𝒬) T'.i T.i _ _ h _ h' ?_
  refine Eq.trans ?_ (b6 (T'.Φ w) h)
  exact congrArg T.Φ (T'.iso.left_inv (show a.S.A.P w.1 ∈ T'.V from w.2.symm ▸ b2.1)).symm

/-! ## 3. Independence of the trivialization and the chart -/

theorem vanishesOn_iff (T : ChartTriv a x) {y : a.S.A.Obj} (hy : y ∈ T.V) (w : a.S.A.P ⁻¹' {y}) {q : T.i.X.Space} (hq : q = T.ψ y) (h : T.i.D.proj (T.Φ w) = q) (R : Set T.i.X.Srf.S) :
    VanishesOn (p := q.down) R (T.i.D.toForms q ⟨T.Φ w, h⟩) ↔ VanishesOn (p := T.pt y) R (T.form y w) := by
  subst hq
  rw [T.form_apply hy w h]

theorem sameForm_iff (T : ChartTriv a x) {y y' : a.S.A.Obj} (hy : y ∈ T.V) (hy' : y' ∈ T.V) (w : a.S.A.P ⁻¹' {y}) (w' : a.S.A.P ⁻¹' {y'}) {q q' : T.i.X.Space} (hq : q = T.ψ y) (hq' : q' = T.ψ y')
    (h : T.i.D.proj (T.Φ w) = q) (h' : T.i.D.proj (T.Φ w') = q') :
    SameForm (p := q.down) (p' := q'.down) (T.i.D.toForms q ⟨T.Φ w, h⟩) (T.i.D.toForms q' ⟨T.Φ w', h'⟩) ↔ SameForm (p := T.pt y) (p' := T.pt y') (T.form y w) (T.form y' w') := by
  subst hq
  subst hq'
  rw [T.form_apply hy w h, T.form_apply hy' w' h']

/-- **The conditions in two trivializations**, on a neighbourhood of `x`: the second one with a larger depth. -/
theorem exists_isBlind (T' T : ChartTriv a x) {d' : T'.i.X.Srf.S → OpenPartialHomeomorph T'.i.X.Srf.S ℂ} {d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ} (hd' : T'.i.X.IsDiscs d') (hd : T.i.X.IsDiscs d) (L : ℝ) :
    (∀ (V : Set a.S.A.Obj) (s : a.S.A.Obj → a.S.A.W), x ∈ V → T.IsBlind d L V s → ∃ (L' : ℝ) (N : Set a.S.A.Obj), IsOpen N ∧ x ∈ N ∧ N ⊆ T'.V ∧ T'.IsBlind d' L' (V ∩ N) s) ∧
      ∀ (V : Set a.S.A.Obj) (β : a.S.A.Obj → ℝ), IsOpen V → T.IsBlindFn d L V β → ∃ (L' : ℝ) (N : Set a.S.A.Obj), IsOpen N ∧ x ∈ N ∧ N ⊆ T'.V ∧ T'.IsBlindFn d' L' (V ∩ N) β := by
  obtain ⟨S, Φ, W₀, hS, hxS, hΦ, hW₀, hfW₀, hsame, hev⟩ := exists_germ T' T
  have hfin : T'.i.X.freePts.Finite := T'.i.X.hB.finite_neg.union T'.i.X.hB.finite_pos
  obtain ⟨-, -, -, h1, h2, -⟩ := hev.self_of_nhds
  have hc : ContinuousAt T'.ψ x := T'.iso.base.isScSmoothOn.continuousOn.continuousAt (T'.iso.base.isOpen_source.mem_nhds T'.mem)
  -- the depth for the first chart, and the neighbourhoods of the nodes
  have key : ∀ W₁' : Set T.i.X.Srf.S, IsOpen W₁' → openNodes (T.pt x).1 ⊆ W₁' → ∃ (L₁ : ℝ) (W₁ : Set T'.i.X.Srf.S), IsOpen W₁ ∧ openNodes (T'.pt x).1 ⊆ W₁ ∧ discPart d' T'.i.X.freePts L₁ ⊆ W₀ ∧
      ∀ᶠ y in 𝓝 x, MapsDeep (trIso (Φ (T'.ψ y))) (discPart d' T'.i.X.freePts L₁) (discPart d T.i.X.freePts L) ∧ MapsDeep (trIso (Φ (T'.ψ y))) W₁ W₁' := fun W₁' w1 w2 => by
    obtain ⟨W, W₁, a1, a2, a3, a4, a5⟩ := hΦ.exists_deep hxS (isOpen_discPart d _ L) (subset_discPart hd L) w1 (by rw [h2]; exact w2)
    obtain ⟨L₁, hL₁⟩ := exists_discPart_subset_open hfin hd' (a1.inter hW₀) (subset_inter a2 hfW₀)
    refine ⟨L₁, W₁, a3, by rw [h1] at a4; exact a4, hL₁.trans inter_subset_right, (hc.eventually a5).mono fun y hy => ⟨hy.1.mono (hL₁.trans inter_subset_left) subset_rfl, hy.2⟩⟩
  have hagree : ∀ {y y' : a.S.A.Obj} {L₁ : ℝ}, trSrc (Φ (T'.ψ y)) = T'.ψ y → trTgt (Φ (T'.ψ y)) = T.ψ y → trSrc (Φ (T'.ψ y')) = T'.ψ y' → trTgt (Φ (T'.ψ y')) = T.ψ y' → T'.ψ y ∈ S → T'.ψ y' ∈ S → discPart d' T'.i.X.freePts L₁ ⊆ W₀ →
      MapsDeep (trIso (Φ (T'.ψ y))) (discPart d' T'.i.X.freePts L₁) (discPart d T.i.X.freePts L) → AgreesToDepth d' L₁ (T'.pt y) (T'.pt y') →
        AgreesOff W₀ (trSrc (Φ (T'.ψ y))).down (trSrc (Φ (T'.ψ y'))).down ∧ AgreesToDepth d L (T.pt y) (T.pt y') := by
    intro y y' L₁ e1 e2 e1' e2' hy hy' hL hm ha
    have h3 : AgreesOff (discPart d' T'.i.X.freePts L₁) (trSrc (Φ (T'.ψ y))).down (trSrc (Φ (T'.ψ y'))).down := by rw [e1, e1']; exact ha
    have h4 := (hsame _ hy _ hy').agreesOff hL hm h3
    rw [e2, e2'] at h4
    exact ⟨h3.mono hL, h4⟩
  constructor
  · intro V s hxV hs
    obtain ⟨W₁', w1, w2, w3⟩ := hs.nodes
    obtain ⟨L₁, W₁, b1, b2, b3, b4⟩ := key W₁' w1 w2
    obtain ⟨N, n1, n2, n3⟩ := _root_.mem_nhds_iff.1 (hev.and b4)
    have hcov : ∀ (T : ChartTriv a x) {y : a.S.A.Obj} (_ : y ∈ T.V) (w : a.S.A.P ⁻¹' {y}) {q : T.i.X.Space} (_ : q = T.ψ y), T.i.D.proj (T.Φ w) = q := fun T y hy w q hq => hq ▸ (T.exists_form hy w).choose
    refine ⟨L₁ + 1, N, n2, n3, fun y hy => (n1 hy).1.1, fun y hy w hw => ?_, fun y hy y' hy' ha w w' hw hw' => ?_, W₁, b1, b2, fun y hy w hw => ?_⟩
    · obtain ⟨⟨c1, c2, c3, c4, c5, c6⟩, c7, -⟩ := n1 hy.2
      have k1 := hcov T' c1 w c4
      have k2 := hcov T c2 w c5
      rw [add_sub_cancel_right, ← T'.vanishesOn_iff c1 w c4 k1]
      refine VanishesOn.of_act c7 ?_
      rw [← c6 w k1 k2, T.vanishesOn_iff c2 w c5 k2]
      exact (hs.vanish y hy.1 w hw).mono (discPart_anti d _ (by linarith))
    · obtain ⟨⟨c1, c2, c3, c4, c5, c6⟩, c7, -⟩ := n1 hy.2
      obtain ⟨⟨c1', c2', c3', c4', c5', c6'⟩, -, -⟩ := n1 hy'.2
      obtain ⟨m1, m2⟩ := hagree c4 c5 c4' c5' c3 c3' b3 c7 (ha.mono (discPart_anti d' _ (by linarith)))
      have k1 := hcov T' c1 w c4
      have k2 := hcov T c2 w c5
      have k1' := hcov T' c1' w' c4'
      have k2' := hcov T c2' w' c5'
      rw [← T'.sameForm_iff c1 c1' w w' c4 c4' k1 k1']
      refine SameForm.of_act (hsame _ c3 _ c3') m1 ?_
      rw [← c6 w k1 k2, ← c6' w' k1' k2', T.sameForm_iff c2 c2' w w' c5 c5' k2 k2']
      exact hs.same y hy.1 y' hy'.1 m2 w w' hw hw'
    · obtain ⟨⟨c1, c2, c3, c4, c5, c6⟩, -, c7⟩ := n1 hy.2
      have k1 := hcov T' c1 w c4
      have k2 := hcov T c2 w c5
      rw [← T'.vanishesOn_iff c1 w c4 k1]
      refine VanishesOn.of_act c7 ?_
      rw [← c6 w k1 k2, T.vanishesOn_iff c2 w c5 k2]
      exact w3 y hy.1 w hw
  · intro V β hV hβ
    obtain ⟨L₁, W₁, -, -, b3, b4⟩ := key univ isOpen_univ (subset_univ _)
    obtain ⟨N, n1, n2, n3⟩ := _root_.mem_nhds_iff.1 (hev.and b4)
    refine ⟨L₁, N, n2, n3, fun y hy => (n1 hy).1.1, hβ.smooth.mono (hV.inter n2) inter_subset_left, fun y hy y' hy' ha => ?_⟩
    obtain ⟨⟨c1, c2, c3, c4, c5, c6⟩, c7, -⟩ := n1 hy.2
    obtain ⟨⟨c1', c2', c3', c4', c5', c6'⟩, -, -⟩ := n1 hy'.2
    exact hβ.same y hy.1 y' hy'.1 (hagree c4 c5 c4' c5' c3 c3' b3 c7 ha).2

/-- **The condition on `Λ` does not depend on the chart, the trivialization and the discs.** -/
theorem isBlindRep_of (T' T : ChartTriv a x) {d' : T'.i.X.Srf.S → OpenPartialHomeomorph T'.i.X.Srf.S ℂ} {d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ} (hd' : T'.i.X.IsDiscs d') (hd : T.i.X.IsDiscs d) {Λ : a.S.A.W → ℚ≥0}
    (h : T.IsBlindRep d Λ) : T'.IsBlindRep d' Λ := by
  obtain ⟨L, V, k, s, σ, h1, h2, h3, h4, h5⟩ := h
  choose L' N n1 n2 n3 n4 using fun j => (exists_isBlind T' T hd' hd L).1 V (s j) h2 (h5 j)
  obtain ⟨M, hM⟩ := (Set.finite_range L').bddAbove
  have hNo : IsOpen (V ∩ (T'.V ∩ ⋂ j, N j)) := h1.inter (T'.iso.base.isOpen_source.inter (isOpen_iInter_of_finite n1))
  exact ⟨M, _, k, s, σ, hNo, ⟨h2, T'.mem, mem_iInter.2 n2⟩, inter_subset_right.trans inter_subset_left, h4.mono hNo inter_subset_left,
    fun j => (n4 j).mono (hM ⟨j, rfl⟩) (inter_subset_inter_right _ (inter_subset_right.trans (iInter_subset _ j)))⟩

/-- **The condition on functions does not depend on the chart, the trivialization and the discs.** -/
theorem isBlindFn_of (T' T : ChartTriv a x) {d' : T'.i.X.Srf.S → OpenPartialHomeomorph T'.i.X.Srf.S ℂ} {d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ} (hd' : T'.i.X.IsDiscs d') (hd : T.i.X.IsDiscs d) {β : a.S.A.Obj → ℝ}
    (h : ∃ (L : ℝ) (V : Set a.S.A.Obj), IsOpen V ∧ x ∈ V ∧ T.IsBlindFn d L V β) : ∃ (L : ℝ) (V : Set a.S.A.Obj), IsOpen V ∧ x ∈ V ∧ T'.IsBlindFn d' L V β := by
  obtain ⟨L, V, h1, h2, h3⟩ := h
  obtain ⟨L', N, n1, n2, -, n4⟩ := (exists_isBlind T' T hd' hd L).2 V β h1 h3
  exact ⟨L', V ∩ N, h1.inter n1, ⟨h2, n2⟩, n4⟩

end ChartTriv

/-- **`Λ` is end-blind at `x` if and only if this holds in one trivialization, for one choice of discs.** -/
theorem ebClass_mem_iff {x : a.S.A.Obj} (T : ChartTriv a x) {d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ} (hd : T.i.X.IsDiscs d) {Λ : a.S.A.W → ℚ≥0} : (ebClass a).mem Λ x ↔ T.IsBlindRep d Λ :=
  ⟨fun h => h.2 T d hd, fun h => ⟨h.hasRepNear, fun T' _ hd' => T'.isBlindRep_of T hd' hd h⟩⟩

/-- **The functions of the class at `x`**: it is enough to verify the condition in one trivialization, for one choice of discs. -/
theorem ebClass_fn_iff {x : a.S.A.Obj} (T : ChartTriv a x) {d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ} (hd : T.i.X.IsDiscs d) {β : a.S.A.Obj → ℝ} :
    (ebClass a).fn β x ↔ ∃ (L : ℝ) (V : Set a.S.A.Obj), IsOpen V ∧ x ∈ V ∧ T.IsBlindFn d L V β :=
  ⟨fun h => h.2 T d hd, fun h => ⟨let ⟨_, V, h1, h2, h3⟩ := h; ⟨V, h1, h2, h3.smooth⟩, fun T' _ hd' => T'.isBlindFn_of T hd' hd h⟩⟩

/-- **The condition can be verified in some trivialization**: there is one at every point, with the discs of the chart. -/
theorem ebClass_mem_iff_exists (x : a.S.A.Obj) {Λ : a.S.A.W → ℚ≥0} : (ebClass a).mem Λ x ↔ ∃ (T : ChartTriv a x) (d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ), T.i.X.IsDiscs d ∧ T.IsBlindRep d Λ :=
  ⟨fun h => let ⟨T⟩ := ChartTriv.nonempty a x; ⟨T, _, T.i.X.isDiscs_chart, h.2 T _ T.i.X.isDiscs_chart⟩, fun ⟨T, _, hd, h⟩ => (ebClass_mem_iff T hd).2 h⟩

end SFT
