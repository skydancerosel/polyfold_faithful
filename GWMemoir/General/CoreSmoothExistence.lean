import GWMemoir.General.CoreSmoothUniqueness
import GWMemoir.General.TransitionInverse
import GWMemoir.General.TransitionIsomorphisms

/-!
# Theorem 3.13: the compatibility of the good uniformizing families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13.  Let `Ψ`, `Ψ'` be good uniformizing
families and `h = (q₀, Φ₀, q₀')` a transition.  There is a germ `q ↦ (q, Φ_q, f(q))` of transitions with value `h` at `q₀`,
which is core-smooth, and `f` is a local sc-diffeomorphism; it is uniquely determined near `q₀`.

* **`GoodData.exists_smoothGerm`**: the germ exists, by Lemmas 3.14–3.17;
* **`GoodData.exists_smoothGerm_diffeo`**: `f` is a local sc-diffeomorphism.  The inverse is the germ through `h⁻¹`: the
  two composites are germs through the unit, and by uniqueness they are the unit germs;
* **`thm313_good`**: Theorem 3.13 for the uniformizer construction of the good uniformizing families.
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
open GroupoidStr (TransitionSet)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}

namespace GoodData

open UniformizingDomain

variable {α α' : StableMap om m 3 (δ 0)} {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom}
  {o' : NodeOrder α'.dom} {β β' : ℝ → ℝ} {hβ : IsCutoff β} {hβ' : IsCutoff β'} {hT : TorusConstituents α.dom}
  {hT' : TorusConstituents α'.dom} {V : D.UniformizingDomain o hβ hT} {V' : D'.UniformizingDomain o' hβ' hT'}

/-- A smooth family of isomorphisms of the glued surfaces with other marked points. -/
lemma smoothIsoAt_remark {T : Type*} [TopologicalSpace T] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {θ : T → W} {a : T → GluingPar (stabSurface α D.stabSet).X} {a' : T → GluingPar (stabSurface α' D'.stabSet).X}
    {φ : ∀ t, D.family.𝒟.Glued (a t).toPlumbing → D'.family.𝒟.Glued (a' t).toPlumbing}
    {ψ : ∀ t, D'.family.𝒟.Glued (a' t).toPlumbing → D.family.𝒟.Glued (a t).toPlumbing} {t₀ : T}
    (h : SmoothIsoAt D.family.𝒟 D'.family.𝒟 θ a a' φ ψ t₀) :
    SmoothIsoAt (X := α.dom) (Y := α'.dom) D.𝒟 D'.𝒟 θ a a' φ ψ t₀ :=
  ⟨h.par, h.par', h.lifts, h.lifts', h.nodes, h.nodes'⟩

/-- **Theorem 3.13, existence of the germ**: through every transition `h` there is a core-smooth germ of transitions. -/
theorem exists_smoothGerm (hu : UniversalProperty .exponential D'.family) (hin : D'.IsWithinExpRadius)
    (h : (uniformizer V).Trans (uniformizer V')) :
    ∃ (S : Set V.Space) (Φ : V.Space → (uniformizer V).Trans (uniformizer V')), IsOpen S ∧ (show V.Space from h.src) ∈ S ∧
      Φ h.src = h ∧ (∀ x ∈ S, (Φ x).src = x) ∧ IsSmoothGerm V V' Φ S := by
  classical
  obtain ⟨T⟩ := exists_domainTransition hT hT' hu (trIso h)
  obtain ⟨g, hg⟩ := T.exists_inverse
  obtain ⟨N₀, F, hN₀, hqN₀, hNT, hF, hF0, H⟩ := T.exists_isos hin
  let x₀ : V.Space := h.src
  let y₀ : V'.Space := h.tgt
  have hN : IsOpen (N₀ ∩ F ⁻¹' V'.W) := (continuousOn_of_isScSmooth hF).isOpen_inter_preimage hN₀ V'.isOpen
  have hv := (isInducing_val (V := V)).continuous
  let S : Set V.Space := {x | x.down.1 ∈ N₀ ∩ F ⁻¹' V'.W}
  have hS : IsOpen S := hN.preimage hv
  have hx₀ : x₀ ∈ S := ⟨hqN₀, by
    have e : F x₀.down.1 = y₀.down.1 := hF0
    rw [mem_preimage, e]; exact y₀.down.2.2⟩
  -- the transitions over the points of `S`
  have key : ∀ x ∈ S, ∃ b : (uniformizer V).Trans (uniformizer V'), b.src = x ∧ (trTgt b).1 = F x.down.1 ∧
      gl (trSrc b) = T.src (T.θ x.down.1) ∧ gl (trTgt b) = T.tgt (T.θ x.down.1) ∧
      ∀ y y', T.f (T.θ x.down.1) (D.family.𝒟.proj (T.src (T.θ x.down.1)).toPlumbing y) =
        D'.family.𝒟.proj (T.tgt (T.θ x.down.1)).toPlumbing y' → trMap b (D.𝒟.proj _ y) = D'.𝒟.proj _ y' := by
    intro x hx
    obtain ⟨q', e1, e2, e3, Ξ, hΞ⟩ := H (UniformizingDomain.par x) hx.1
    have hq' : q'.1 ∈ V'.W := by rw [e1]; exact hx.2
    let y : V'.Space := ULift.up ⟨q'.1, q'.2, hq'⟩
    exact ⟨⟨x, namedMor le_rfl Ξ (name (UniformizingDomain.par x)) (name q'), y, rfl, rfl⟩, rfl, e1, e2.symm, e3.symm, hΞ⟩
  choose b hb1 hb2 hb3 hb4 hb5 using key
  let Φ : V.Space → (uniformizer V).Trans (uniformizer V') := fun x => if hx : x ∈ S then b x hx else h
  have hΦ : ∀ x (hx : x ∈ S), Φ x = b x hx := fun x hx => dif_pos hx
  refine ⟨S, Φ, hS, hx₀, ?_, fun x hx => by rw [hΦ x hx]; exact hb1 x hx, ?_⟩
  · -- the value at the source of `h`
    refine (hΦ x₀ hx₀).trans ?_
    have ht : (b x₀ hx₀).tgt = h.tgt := by
      refine (isInducing_val (V := V')).injective ?_
      exact (hb2 x₀ hx₀).trans hF0
    refine trans_ext (hb1 x₀ hx₀) ht fun p hp hn p' hp' => ?_
    have hp1 : p ∈ D.𝒟.dom (gl (trSrc h)).toPlumbing := by
      rw [trSrc_eq (hb1 x₀ hx₀)] at hp; exact hp
    obtain ⟨p₁, hp₁, e1⟩ := exists_pr hT' (trMap h (D.𝒟.proj _ p))
    have e2 := hb5 x₀ hx₀ p p₁ (T.f_zero p hp1 p₁ hp₁ e1.symm)
    have e3 := hp'.symm.trans e2
    have e4 : trTgt (b x₀ hx₀) = trTgt h := congrArg (fun y : V'.Space => UniformizingDomain.par y) ht
    rw [e4] at e3
    exact e1.symm.trans e3.symm
  · intro x hx
    refine ⟨N₀ ∩ F ⁻¹' V'.W, hN, hx, ⟨F, IsScSmooth.of_subset (isScDomain_open hN) inter_subset_left hF,
      fun y hy _ => by change (trTgt (Φ y)).1 = _; rw [hΦ y hy]; exact hb2 y hy⟩, T.B, inferInstance, inferInstance,
      inferInstance, T.θ, IsScSmooth.of_subset (isScDomain_open hN) (inter_subset_left.trans hNT) T.smooth_θ,
      fun y hy _ => ?_⟩
    have h1 := smoothIsoAt_remark ((T.smoothIsoAt_θ hg (hNT hy.1)).comp_map (r := fun x : V.Space => x.down.1)
      hv.continuousAt)
    have ev := hS.mem_nhds hy
    refine h1.congr ?_ ?_ ?_ ?_
    · filter_upwards [ev] with z hz
      change gl (trSrc (Φ z)) = _
      rw [hΦ z hz]; exact hb3 z hz
    · filter_upwards [ev] with z hz
      change gl (trTgt (Φ z)) = _
      rw [hΦ z hz]; exact hb4 z hz
    · filter_upwards [ev] with z hz p p' hp
      change trMap (Φ z) (D.𝒟.proj _ p) = D'.𝒟.proj _ p'
      rw [hΦ z hz]; exact hb5 z hz p p' hp
    · filter_upwards [ev] with z hz p' p hp
      have e1 : T.f (T.θ z.down.1) (D.family.𝒟.proj (T.src (T.θ z.down.1)).toPlumbing p) =
          D'.family.𝒟.proj (T.tgt (T.θ z.down.1)).toPlumbing p' :=
        (congrArg (T.f (T.θ z.down.1)) hp).symm.trans ((hg _ (T.mapsTo_θ (hNT hz.1))).2 _)
      have e2 := hb5 z hz p p' e1
      change trInv (Φ z) (D'.𝒟.proj _ p') = D.𝒟.proj _ p
      rw [hΦ z hz, ← e2, trInv_trMap]

/-- The target of a smooth germ is an sc-smooth map between the M-polyfolds. -/
theorem IsSmoothGerm.isScSmoothOn_tgt {Φ : V.Space → (uniformizer V).Trans (uniformizer V')} {S : Set V.Space}
    (h : IsSmoothGerm V V' Φ S) (hS : IsOpen S) :
    V.polyfold.IsScSmoothOn V'.polyfold (fun x => (show V'.Space from (Φ x).tgt)) S := by
  refine MPolyfold.IsScSmoothOn.of_locally hS fun x hx => ?_
  obtain ⟨N, hN, hxN, ⟨f, hf, hfe⟩, -⟩ := h x hx
  have hU : IsOpen (S ∩ {x : V.Space | x.down.1 ∈ N}) := hS.inter (hN.preimage (isInducing_val (V := V)).continuous)
  exact ⟨_, hU, ⟨hx, hxN⟩, inter_subset_left, saC_isScSmoothOn_retract V.isScRetract ⟨0, V.zero_mem_dom⟩ V'.isScRetract
    ⟨0, V'.zero_mem_dom⟩ hU (isScDomain_open hN) hf (fun _ hy => hy.2) fun y hy => hfe y hy.1 hy.2⟩

/-- **A right inverse**: the germ `Φ'` through `h⁻¹` satisfies `f'(f(x)) = x` near the source of `h`. -/
theorem IsSmoothGerm.eventually_leftInverse {h : (uniformizer V).Trans (uniformizer V')}
    {Φ : V.Space → (uniformizer V).Trans (uniformizer V')} {Φ' : V'.Space → (uniformizer V').Trans (uniformizer V)}
    {S : Set V.Space} {S' : Set V'.Space} (c : IsSmoothGerm V V' Φ S) (c' : IsSmoothGerm V' V Φ' S') (hS : IsOpen S)
    (hS' : IsOpen S') (hs : ∀ x ∈ S, (Φ x).src = x) (hs' : ∀ y ∈ S', (Φ' y).src = y) (hx : (show V.Space from h.src) ∈ S)
    (hy : (show V'.Space from h.tgt) ∈ S') (h0 : Φ h.src = h) (h0' : Φ' h.tgt = h.inv) :
    ∀ᶠ x in 𝓝 (show V.Space from h.src), (Φ' (Φ x).tgt).tgt = x := by
  classical
  let Ξ : V.Space → (uniformizer V).Trans (uniformizer V) := fun x =>
    if hc : (stableMaps om m δ).toGroupoidStr.src (Φ' (Φ x).tgt).mor = (stableMaps om m δ).toGroupoidStr.tgt (Φ x).mor then
      TransitionSet.comp (Φ' (Φ x).tgt) (Φ x) hc else (uniformizer V).hat (1, x)
  have hct : ContinuousOn (fun x => (show V'.Space from (Φ x).tgt)) S := fun x hx =>
    (c.continuousAt_tgt hS hx).continuousWithinAt
  have hU := hct.isOpen_inter_preimage hS hS'
  have hΞ : ∀ x ∈ S, (show V'.Space from (Φ x).tgt) ∈ S' → ∃ hc, Ξ x = TransitionSet.comp (Φ' (Φ x).tgt) (Φ x) hc :=
    fun x _ hx' => by
      have hc := TransitionSet.mor_composable_of_src_eq_tgt (hs' _ hx')
      exact ⟨hc, dif_pos hc⟩
  have h1 := c.comp c' hS hS' hs' hct hΞ
  have hx0 : (show V.Space from h.src) ∈ S ∩ (fun x => (show V'.Space from (Φ x).tgt)) ⁻¹' S' :=
    ⟨hx, by change (show V'.Space from (Φ h.src).tgt) ∈ S'; rw [h0]; exact hy⟩
  have h2 := h1.eventually_eq (isSmoothGerm_hat (V := V) 1) hU isOpen_univ
    (fun x hx => by obtain ⟨hc, e⟩ := hΞ x hx.1 hx.2; rw [e]; exact hs x hx.1) (fun _ _ => rfl) hx0 (mem_univ _) ?_
  · filter_upwards [h2, hU.mem_nhds hx0] with x e hx'
    obtain ⟨hc, e1⟩ := hΞ x hx'.1 hx'.2
    rw [e1] at e
    exact (congrArg TransitionSet.tgt e).trans (one_smul V.Grp x)
  · -- the values at the source of `h` are the unit
    obtain ⟨hc, e1⟩ := hΞ _ hx0.1 hx0.2
    refine e1.trans ?_
    have e2 : Φ' (Φ h.src).tgt = h.inv := by rw [h0]; exact h0'
    have e3 : (uniformizer V).hat (1, h.src) = TransitionSet.unit h.src := (uniformizer V).hat_one h.src
    refine Eq.trans ?_ e3.symm
    have k1 : (Φ h.src).src = h.src := congrArg (fun b : (uniformizer V).Trans (uniformizer V') => b.src) h0
    have k2 : (Φ' (Φ h.src).tgt).tgt = h.src := congrArg (fun b : (uniformizer V').Trans (uniformizer V) => b.tgt) e2
    refine TransitionSet.ext k1 ?_ k2
    change (stableMaps om m δ).toGroupoidStr.comp (Φ' (Φ h.src).tgt).mor (Φ h.src).mor = _
    rw [e2, h0]
    exact ((stableMaps om m δ).toGroupoidStr.inv_comp h.mor).trans
      (congrArg (stableMaps om m δ).toGroupoidStr.unit h.src_mor)

/-- **Theorem 3.13, existence**: the germ of transitions through `h`; the map of the parameters is a local
sc-diffeomorphism. -/
theorem exists_smoothGerm_diffeo (hu : UniversalProperty .exponential D.family)
    (hu' : UniversalProperty .exponential D'.family) (hin : D.IsWithinExpRadius) (hin' : D'.IsWithinExpRadius)
    (h : (uniformizer V).Trans (uniformizer V')) :
    ∃ (S : Set V.Space) (Φ : V.Space → (uniformizer V).Trans (uniformizer V')) (f' : V'.Space → V.Space),
      IsOpen S ∧ (show V.Space from h.src) ∈ S ∧ Φ h.src = h ∧ (∀ x ∈ S, (Φ x).src = x) ∧
      V.polyfold.IsScDiffeoOn V'.polyfold (fun x => (show V'.Space from (Φ x).tgt)) f' S
        ((fun x => (show V'.Space from (Φ x).tgt)) '' S) ∧ IsSmoothGerm V V' Φ S := by
  obtain ⟨S, Φ, hS, hx, h0, hs, c⟩ := exists_smoothGerm hu' hin' h
  obtain ⟨S', Φ', hS', hy, h0', hs', c'⟩ := exists_smoothGerm (V := V') (V' := V) hu hin h.inv
  let f : V.Space → V'.Space := fun x => (Φ x).tgt
  let f' : V'.Space → V.Space := fun y => (Φ' y).tgt
  have hf : ContinuousOn f S := fun x hx => (c.continuousAt_tgt hS hx).continuousWithinAt
  have hf' : ContinuousOn f' S' := fun x hx => (c'.continuousAt_tgt hS' hx).continuousWithinAt
  have e1 : ∀ᶠ x in 𝓝 (show V.Space from h.src), f' (f x) = x :=
    c.eventually_leftInverse c' hS hS' hs hs' hx hy h0 h0'
  have e2 : ∀ᶠ y in 𝓝 (show V'.Space from h.tgt), f (f' y) = y :=
    IsSmoothGerm.eventually_leftInverse (h := h.inv) c' c hS' hS hs' hs hy hx h0' (h0.trans (TransitionSet.inv_inv h).symm)
  obtain ⟨W, hW, hWo, hxW⟩ := _root_.eventually_nhds_iff.1 (e1.and (hS.mem_nhds hx))
  obtain ⟨W', hW', hWo', hyW'⟩ := _root_.eventually_nhds_iff.1 (e2.and (hS'.mem_nhds hy))
  have hfx : f (show V.Space from h.src) = (show V'.Space from h.tgt) := congrArg TransitionSet.tgt h0
  let A : Set V.Space := W ∩ f ⁻¹' W'
  have hA : IsOpen A := (hf.mono fun x hx => (hW x hx).2).isOpen_inter_preimage hWo hWo'
  have hAS : A ⊆ S := fun x hx => (hW x hx.1).2
  have himg : f '' A = W' ∩ f' ⁻¹' W := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx.2, by rw [mem_preimage, (hW x hx.1).1]; exact hx.1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨f' y, ⟨h2, by rw [mem_preimage, (hW' y h1).1]; exact h1⟩, (hW' y h1).1⟩
  have hAo : IsOpen (f '' A) := by
    rw [himg]; exact (hf'.mono fun y hy => (hW' y hy).2).isOpen_inter_preimage hWo' hWo
  have hAS' : f '' A ⊆ S' := by rw [himg]; exact fun y hy => (hW' y hy.1).2
  refine ⟨A, Φ, f', hA, ⟨hxW, by rw [mem_preimage, hfx]; exact hyW'⟩, h0, fun x hx => hs x (hAS hx),
    ⟨(c.isScSmoothOn_tgt hS).mono hA hAS, (c'.isScSmoothOn_tgt hS').mono hAo hAS', mapsTo_image _ _, ?_,
      fun x hx => (hW x hx.1).1, ?_⟩, ?_⟩
  · intro y hy
    rw [himg] at hy
    exact ⟨hy.2, by rw [mem_preimage, (hW' y hy.1).1]; exact hy.1⟩
  · intro y hy
    rw [himg] at hy
    exact (hW' y hy.1).1
  · intro x hx
    obtain ⟨N, k1, k2, ⟨F, k3, k4⟩, P, i1, i2, i3, θ, k5, k6⟩ := c x (hAS hx)
    exact ⟨N, k1, k2, ⟨F, k3, fun t ht => k4 t (hAS ht)⟩, P, i1, i2, i3, θ, k5, fun t ht => k6 t (hAS ht)⟩

end GoodData

open GoodData GoodData.UniformizingDomain

/-- **Memoir Theorem 3.13** for the good uniformizing families of stable maps: through every transition there is a
core-smooth germ of transitions, which is a local sc-diffeomorphism on the parameters, and it is unique.  The hypothesis
is Theorem 2.19 for the exponential gluing profile, on families of stable noded surfaces. -/
theorem thm313_good (h219 : Theorem_2_19 Unit .exponential) : Thm313 (goodUniformizers om m δ) (goodCS om m δ) := by
  refine fun Ψ Ψ' h => ⟨?_, fun V₁ Φ₁ V₂ Φ₂ h₁ h₂ => transGerm_unique h₁ h₂⟩
  obtain ⟨_, a, ha, α, D, hD, o, β, hβ, hT, V, rfl⟩ := Ψ
  obtain ⟨_, a', ha', α', D', hD', o', β', hβ', hT', V', rfl⟩ := Ψ'
  obtain ⟨S, Φ, f', h1, h2, h3, h4, h5, h6⟩ := exists_smoothGerm_diffeo (h219 _ D.family D.uniformizing)
    (h219 _ D'.family D'.uniformizing) hD hD' h
  exact ⟨S, Φ, h1, h2, h3, h4, ⟨f', h5⟩, (goodCS_iff _ _).2 h6⟩

end GWMemoir.General
