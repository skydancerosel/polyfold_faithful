import SFT.Building.CoreSmoothClosed
import GWMemoir.General.CoreSmoothUniqueness

/-!
# Uniqueness of the core-smooth germs, and the compatibility of the charts at buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10 and 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 and
Proposition 3.12; blueprint for the stable buildings, 12.1, 12.5, 12.6.

* **`SmoothFamilyAt.eq_of_ultrafilter`**: two core-smooth families which agree arbitrarily near `t₀` agree at `t₀`.
* `IsSmoothGerm.eq_of_frequently`, **`IsSmoothGerm.eventually_eq`**: two core-smooth germs of transitions with the same value at a point agree near it. `transGerm_unique_buildings`.
* `HasTransition.exists_smoothGerm`: a family as in 12.1 gives a core-smooth germ of transitions.
* **`exists_smoothGerm_diffeo`**: the map of the parameters is a local sc-diffeomorphism. The inverse is the germ through the inverse transition, by uniqueness.
* **`thm313_buildings`**: the compatibility of the charts, from the existence of the families of 12.1 (`HasTransition`) for all pairs of full charts, which is a hypothesis here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface
open GroupoidStr (TransitionSet)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace ChartData

variable {X X' X'' : ChartData δ}

/-! ## 1. Agreement at the limit -/

/-- **Isomorphisms which agree at the points which are not nodal agree.** -/
theorem rel_of_offNodes {p q : X.Sp 0} {p' q' : X'.Sp 0} {hp : p ∈ X.O} {hq : q ∈ X.O} {hp' : p' ∈ X'.O} {hq' : q' ∈ X'.O} {Φ : Building.Iso (glued p hp) (glued p' hp')}
    {Ξ : Building.Iso (glued q hq) (glued q' hq')} (e : p = q) (e' : p' = q')
    (h : ∀ c, ∀ y ∈ (X.disks c).dom (gpar p c).toPlumbing, y ∉ nodalPts (X.Y c) → ∀ y', Φ.φ.φ (pr p ⟨c, y⟩) = pr p' y' → Ξ.φ.φ (pr q ⟨c, y⟩) = pr q' y') :
    ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), ∀ y', Φ.φ.φ (pr p y) = pr p' y' → Ξ.φ.φ (pr q y) = pr q' y' := by
  subst e; subst e'
  rintro ⟨c, y⟩ hy y' hy'
  refine Eq.trans ?_ hy'
  have := neBot_punctured y
  have c1 : Tendsto (fun z : (X.Y c).S => pr p ⟨c, z⟩) (𝓝[≠] y) (𝓝 (pr p ⟨c, y⟩)) :=
    ((MultiDisks.continuousAt_proj (X.𝓕.agrees_parO p) hy).tendsto.comp (continuous_sigmaMk (σ := fun c => (X.Y c).S)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq ((Ξ.φ.φ.contMDiff.continuous.tendsto _).comp c1) ((Φ.φ.φ.contMDiff.continuous.tendsto _).comp c1) ?_
  filter_upwards [eventually_off_node y, mem_nhdsWithin_of_mem_nhds (isOpen_dom.mem_nhds ((mem_dom_piece hp).1 hy))] with z h1 h2
  obtain ⟨z', -, hz'⟩ := exists_pr p' (Φ.φ.φ (pr p ⟨c, z⟩))
  exact (h c z h2 h1 z' hz'.symm).trans hz'

/-- The maps of the pieces of equal isomorphisms. -/
theorem pieceMap_congr {p q : X.Sp 0} {p' q' : X'.Sp 0} {hp : p ∈ X.O} {hq : q ∈ X.O} {hp' : p' ∈ X'.O} {hq' : q' ∈ X'.O} {Φ : Building.Iso (glued p hp) (glued p' hp')}
    {Ξ : Building.Iso (glued q hq) (glued q' hq')} (h : q = p ∧ q' = p' ∧ ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), ∀ y', Φ.φ.φ (pr p y) = pr p' y' → Ξ.φ.φ (pr q y) = pr q' y') (c : X.I)
    (c' : X'.I) : (MapsPiece Ξ c c' → MapsPiece Φ c c') ∧ ∀ y y', pieceMap Ξ c c' (pj q c y) = pj q' c' y' → pieceMap Φ c c' (pj p c y) = pj p' c' y' := by
  obtain ⟨rfl, rfl, h⟩ := h
  obtain rfl := iso_eq_of_rel h
  exact ⟨id, fun _ _ => id⟩

section Family

variable {T : Type} [TopologicalSpace T] {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] {θ : T → W} {θ₁ : T → W'} {t₀ : T}
  {p q : T → X.Sp 0} {p' q' : T → X'.Sp 0} {hp : ∀ t, p t ∈ X.O} {hq : ∀ t, q t ∈ X.O} {hp' : ∀ t, p' t ∈ X'.O} {hq' : ∀ t, q' t ∈ X'.O}
  {Φ : ∀ t, Building.Iso (glued (p t) (hp t)) (glued (p' t) (hp' t))} {Ξ : ∀ t, Building.Iso (glued (q t) (hq t)) (glued (q' t) (hq' t))}

/-- **Two core-smooth families which agree arbitrarily near `t₀` agree at `t₀`.** -/
theorem SmoothFamilyAt.eq_of_ultrafilter (h : SmoothFamilyAt θ p p' (isoRel Φ) t₀) (h₁ : SmoothFamilyAt θ₁ q q' (isoRel Ξ) t₀) (hθ : ContinuousAt θ t₀) (hθ₁ : ContinuousAt θ₁ t₀)
    {𝒰 : Ultrafilter T} (h𝒰 : (𝒰 : Filter T) ≤ 𝓝 t₀)
    (e : ∀ᶠ t in (𝒰 : Filter T), q t = p t ∧ q' t = p' t ∧ ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (p t).1), ∀ y', isoRel Φ t y y' → isoRel Ξ t y y') (e0 : q t₀ = p t₀) (e0' : q' t₀ = p' t₀) :
    ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (p t₀).1), ∀ y', isoRel Φ t₀ y y' → isoRel Ξ t₀ y y' := by
  obtain ⟨b, h1, h2⟩ := smoothFamilyAt_iff.1 h
  obtain ⟨b₁, h1', h2'⟩ := smoothFamilyAt_iff.1 h₁
  -- the bijections of the pieces are the same
  obtain rfl : b₁ = b := Equiv.ext fun c => by
    obtain ⟨t, a1, a2, a3⟩ := (e.and ((h1.filter_mono h𝒰).and (h1'.filter_mono h𝒰))).exists
    have ζ : Piece (p t) c := pj (p t) c (dom_nonempty (𝒟 := X.disks c) (c := (gpar (p t) c).toPlumbing)).some
    exact congrArg Sigma.fst ((((pieceMap_congr a1 c (b₁ c)).1 (a3 c)).spec ζ).symm.trans ((a2 c).spec ζ))
  refine rel_of_offNodes e0.symm e0'.symm fun c y hy hn y' hy' => ?_
  obtain ⟨F, a1, a2, a3⟩ := (h2 c).lifts y hy hn
  obtain ⟨F₁, b1, b2, b3⟩ := (h2' c).lifts y (show y ∈ (X.disks c).dom (gpar (q t₀) c).toPlumbing by rw [e0]; exact hy) hn
  have a4 := a3.self_of_nhds
  have b4 := b3.self_of_nhds
  have t1 : Tendsto (fun t => F (θ t, y)) 𝒰 (𝓝 (F (θ t₀, y))) :=
    (ContinuousAt.comp (g := F) (f := fun t => (θ t, y)) a1.self_of_nhds.continuousAt (hθ.prodMk continuousAt_const)).tendsto.mono_left h𝒰
  have t2 : Tendsto (fun t => F₁ (θ₁ t, y)) 𝒰 (𝓝 (F₁ (θ₁ t₀, y))) :=
    (ContinuousAt.comp (g := F₁) (f := fun t => (θ₁ t, y)) b1.self_of_nhds.continuousAt (hθ₁.prodMk continuousAt_const)).tendsto.mono_left h𝒰
  have hslice : Tendsto (fun t : T => (t, y)) 𝒰 (𝓝 (t₀, y)) := (Continuous.prodMk_left y).continuousAt.tendsto.mono_left h𝒰
  have e1 : ∀ᶠ t in (𝒰 : Filter T), pieceMap (Φ t) c (b₁ c) (pj (p t) c y) = pj (p' t) (b₁ c) (F (θ t, y)) := (hslice.eventually a3).mono fun t h => h.2.symm
  have e2 : ∀ᶠ t in (𝒰 : Filter T), pieceMap (Φ t) c (b₁ c) (pj (p t) c y) = pj (p' t) (b₁ c) (F₁ (θ₁ t, y)) := by
    filter_upwards [hslice.eventually b3, e] with t k1 k2 using (pieceMap_congr k2 c (b₁ c)).2 _ _ k1.2.symm
  have hcc : Tendsto (fun t => (gpar (p' t) (b₁ c)).toPlumbing) 𝒰 (𝓝 (gpar (p' t₀) (b₁ c)).toPlumbing) := ((h2 c).par'.continuousAt hθ).tendsto.mono_left h𝒰
  have b5 : F₁ (θ₁ t₀, y) ∈ (X'.disks (b₁ c)).dom (gpar (p' t₀) (b₁ c)).toPlumbing := by rw [← e0']; exact b4.1
  have e3 : pj (p' t₀) (b₁ c) (F (θ t₀, y)) = pj (p' t₀) (b₁ c) (F₁ (θ₁ t₀, y)) :=
    gluedLim_unique (𝒰 := 𝒰) (cc := fun t => (gpar (p' t) (b₁ c)).toPlumbing) (t := fun t => pieceMap (Φ t) c (b₁ c) (pj (p t) c y)) hcc
      ⟨_, a4.1, a2, rfl, fun t => F (θ t, y), t1, e1⟩ ⟨_, b5, b2, rfl, fun t => F₁ (θ₁ t, y), t2, e2⟩
  -- the values at `t₀`
  have m1 := h1.self_of_nhds c
  have m2 := h1'.self_of_nhds c
  have k1 := m1.eq_iff.1 a4.2.symm
  have k2 := m2.eq_iff.1 b4.2.symm
  refine k2.trans ?_
  have k3 : pr (p' t₀) ⟨b₁ c, F₁ (θ₁ t₀, y)⟩ = pr (p' t₀) y' := ((pr_eq_iff (hp' t₀)).2 e3).symm.trans (k1.symm.trans hy')
  have key : ∀ {r r' : X'.Sp 0} (_ : r' = r) {z z'}, pr r z = pr r z' → pr r' z = pr r' z' := by rintro r _ rfl z z' h; exact h
  exact key e0' k3

end Family

/-! ## 2. Uniqueness of the germs -/

variable {hX : X.IsFull} {hX' : X'.IsFull}

/-- A morphism is determined by its isomorphism of buildings. -/
theorem mor_ext {φ ψ : (buildings δ).Mor} {x y : (buildings δ).Obj} (hs : (buildings δ).toGroupoidStr.src φ = x) (ht : (buildings δ).toGroupoidStr.tgt φ = y)
    (hs' : (buildings δ).toGroupoidStr.src ψ = x) (ht' : (buildings δ).toGroupoidStr.tgt ψ = y) (h : morIso hs ht = morIso hs' ht') : φ = ψ := by
  obtain ⟨⟨γ, γ', f⟩, m, m'⟩ := φ
  obtain ⟨⟨γ₁, γ₁', g⟩, m₁, m₁'⟩ := ψ
  subst hs; subst ht
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hs'
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ht'
  have e : f = g := h
  exact congrArg (fun k : Building.Iso _ _ => ((⟨γ₁, γ₁', k⟩, m₁, m₁') : (buildings δ).Mor)) e

/-- **A transition is determined by its source, its target and its relation on representatives.** -/
theorem trans_ext {b b' : (X.uniformizer hX).Trans (X'.uniformizer hX')} (hs : trSrc b = trSrc b') (ht : trTgt b = trTgt b')
    (h : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (trSrc b).down.1.1), ∀ y', trRel b y y' → trRel b' y y') : b = b' := by
  obtain ⟨q, φ, q', a1, a2⟩ := b
  obtain ⟨q₁, φ', q₁', a3, a4⟩ := b'
  obtain rfl : q = q₁ := hs
  obtain rfl : q' = q₁' := ht
  exact TransitionSet.ext rfl (mor_ext a1 a2 a3 a4 (iso_eq_of_rel (X := X) (X' := X') (hp := (show X.Space from q).down.2) (hp' := (show X'.Space from q').down.2) h).symm) rfl

/-- The target of a core-smooth germ is continuous. -/
theorem IsSmoothGerm.continuousAt_tgt {Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')} {S : Set X.Space} (h : IsSmoothGerm hX hX' Φ S) (hS : IsOpen S) {x : X.Space} (hx : x ∈ S) :
    ContinuousAt (fun x => trTgt (Φ x)) x := by
  obtain ⟨N, hN, hxN, ⟨f, hf, hfe⟩, -⟩ := h x hx
  refine X'.isInducing_val.continuousAt_iff.2 ((continuousAt_of_quad hN (continuousOn_of_isScSmooth hf) hxN).congr ?_)
  filter_upwards [hS.mem_nhds hx, X.isInducing_val.continuous.continuousAt.eventually (hN.mem_nhds hxN)] with y h1 h2 using (hfe y h1 h2).symm

/-- **Two core-smooth germs which agree arbitrarily near a point agree at the point.** -/
theorem IsSmoothGerm.eq_of_frequently {Φ Ξ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')} {S S₁ : Set X.Space} (h : IsSmoothGerm hX hX' Φ S) (h₁ : IsSmoothGerm hX hX' Ξ S₁)
    (hS : IsOpen S) (hS₁ : IsOpen S₁) (hs : ∀ x ∈ S, trSrc (Φ x) = x) (hs₁ : ∀ x ∈ S₁, trSrc (Ξ x) = x) {x₀ : X.Space} (hx : x₀ ∈ S) (hx₁ : x₀ ∈ S₁) (hf : ∃ᶠ x in 𝓝 x₀, Φ x = Ξ x) :
    Φ x₀ = Ξ x₀ := by
  let l : Filter X.Space := 𝓝 x₀ ⊓ 𝓟 {x | Φ x = Ξ x}
  have hl : NeBot l := frequently_mem_iff_neBot.1 hf
  let 𝒰 := Ultrafilter.of l
  have h𝒰 : (𝒰 : Filter X.Space) ≤ 𝓝 x₀ := (Ultrafilter.of_le l).trans inf_le_left
  have hagree : ∀ᶠ x in (𝒰 : Filter X.Space), Φ x = Ξ x := (Ultrafilter.of_le l).trans inf_le_right (mem_principal_self _)
  have ct := (h.continuousAt_tgt hS hx).tendsto.mono_left h𝒰
  have ct₁ := (h₁.continuousAt_tgt hS₁ hx₁).tendsto.mono_left h𝒰
  have hsrc : trSrc (Φ x₀) = trSrc (Ξ x₀) := (hs x₀ hx).trans (hs₁ x₀ hx₁).symm
  have htgt : trTgt (Φ x₀) = trTgt (Ξ x₀) := tendsto_nhds_unique (ct.congr' (hagree.mono fun x e => by rw [e])) ct₁
  obtain ⟨N, hN, hxN, -, P, i1, i2, i3, θ, hθ, hiso⟩ := h x₀ hx
  obtain ⟨N₁, hN₁, hxN₁, -, P₁, j1, j2, j3, θ₁, hθ₁, hiso₁⟩ := h₁ x₀ hx₁
  -- the families over `O`
  have up : Continuous (ULift.up : X.O → X.Space) := continuous_uliftUp
  have H := (hiso x₀ hx hxN).comp_map (r := (ULift.up : X.O → X.Space)) (t₁ := x₀.down) up.continuousAt
  have H₁ := (hiso₁ x₀ hx₁ hxN₁).comp_map (r := (ULift.up : X.O → X.Space)) (t₁ := x₀.down) up.continuousAt
  have hc := ContinuousAt.comp (g := fun x : X.Space => θ x.down.1) (f := (ULift.up : X.O → X.Space)) (x := x₀.down) (continuousAt_of_quad hN (continuousOn_of_isScSmooth hθ) hxN) up.continuousAt
  have hc₁ := ContinuousAt.comp (g := fun x : X.Space => θ₁ x.down.1) (f := (ULift.up : X.O → X.Space)) (x := x₀.down) (continuousAt_of_quad hN₁ (continuousOn_of_isScSmooth hθ₁) hxN₁) up.continuousAt
  have hd : ((𝒰.map ULift.down : Ultrafilter X.O) : Filter X.O) ≤ 𝓝 x₀.down := (continuous_uliftDown.tendsto x₀).mono_left h𝒰
  refine trans_ext hsrc htgt ?_
  exact SmoothFamilyAt.eq_of_ultrafilter (Φ := fun x : X.O => trIso (Φ (ULift.up x))) (Ξ := fun x : X.O => trIso (Ξ (ULift.up x))) H H₁ hc hc₁ hd
    (show ∀ᶠ x in (𝒰 : Filter X.Space), _ from hagree.mono fun x e => by
      change (trSrc (Ξ x)).down.1 = (trSrc (Φ x)).down.1 ∧ (trTgt (Ξ x)).down.1 = (trTgt (Φ x)).down.1 ∧ ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (trSrc (Φ x)).down.1.1), ∀ y',
        trRel (Φ x) y y' → trRel (Ξ x) y y'
      rw [e]; exact ⟨rfl, rfl, fun _ _ _ h => h⟩) (congrArg (fun x : X.Space => x.down.1) hsrc.symm) (congrArg (fun x : X'.Space => x.down.1) htgt.symm)

/-- **Uniqueness of the core-smooth germs**: two germs with the same value at a point agree near it. -/
theorem IsSmoothGerm.eventually_eq {Φ₁ Φ₂ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')} {V₁ V₂ : Set X.Space} (c1 : IsSmoothGerm hX hX' Φ₁ V₁) (c2 : IsSmoothGerm hX hX' Φ₂ V₂)
    (a1 : IsOpen V₁) (b1 : IsOpen V₂) (a4 : ∀ x ∈ V₁, trSrc (Φ₁ x) = x) (b4 : ∀ x ∈ V₂, trSrc (Φ₂ x) = x) {x₀ : X.Space} (a2 : x₀ ∈ V₁) (b2 : x₀ ∈ V₂) (h0 : Φ₁ x₀ = Φ₂ x₀) :
    ∀ᶠ x in 𝓝 x₀, Φ₁ x = Φ₂ x := by
  have hG : Finite X'.Grp := inferInstance
  have h1 : ∀ g : X'.Grp, ∀ᶠ x in 𝓝 x₀, GWMemoir.transl (Ψ := X.uniformizer hX) (Ψ' := X'.uniformizer hX') g (Φ₁ x) = Φ₂ x → g = 1 := fun g => by
    by_contra hcon
    have hf : ∃ᶠ x in 𝓝 x₀, GWMemoir.transl (Ψ := X.uniformizer hX) (Ψ' := X'.uniformizer hX') g (Φ₁ x) = Φ₂ x := fun h' => hcon (h'.mono fun x hx hx' => absurd hx' hx)
    have hg : g ≠ 1 := fun hg => hcon (Eventually.of_forall fun _ _ => hg)
    have e := (c1.transl g).eq_of_frequently c2 a1 b1 a4 b4 a2 b2 hf
    refine hg (transl_injective (Ψ := X.uniformizer hX) (Ψ' := X'.uniformizer hX') (Φ₁ x₀) ?_)
    exact (e.trans h0.symm).trans (transl_one (Ψ := X.uniformizer hX) (Ψ' := X'.uniformizer hX') (Φ₁ x₀)).symm
  filter_upwards [(a1.inter b1).mem_nhds ⟨a2, b2⟩, eventually_all.2 h1] with x hx hx'
  obtain ⟨g, hg⟩ := exists_transl (Ψ := X.uniformizer hX) (Ψ' := X'.uniformizer hX') (a := Φ₁ x) (b := Φ₂ x) ((b4 x hx.2).trans (a4 x hx.1).symm)
  have e := hx' g hg
  subst e
  exact (transl_one (Ψ := X.uniformizer hX) (Ψ' := X'.uniformizer hX') (Φ₁ x)).symm.trans hg

/-! ## 3. The maps of the parameters are local sc-diffeomorphisms -/

/-- The target of a core-smooth germ is an sc-smooth map between the M-polyfolds. -/
theorem IsSmoothGerm.isScSmoothOn_tgt {Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')} {S : Set X.Space} (h : IsSmoothGerm hX hX' Φ S) (hS : IsOpen S) :
    X.polyfold.IsScSmoothOn X'.polyfold (fun x => trTgt (Φ x)) S := by
  refine MPolyfold.IsScSmoothOn.of_locally hS fun x hx => ?_
  obtain ⟨N, hN, hxN, ⟨f, hf, hfe⟩, -⟩ := h x hx
  have hU : IsOpen (S ∩ {x : X.Space | x.down.1 ∈ N}) := hS.inter (hN.preimage X.isInducing_val.continuous)
  exact ⟨_, hU, ⟨hx, hxN⟩, inter_subset_left, saC_isScSmoothOn_retract X.isScRetract ⟨_, X.center_mem⟩ X'.isScRetract ⟨_, X'.center_mem⟩ hU (isScDomain_quad hN) hf
    (fun y hy => ⟨hy.2, mem_quad y.down.2⟩) fun y hy => hfe y hy.1 hy.2⟩

/-- **A right inverse**: the germ `Φ'` through `h⁻¹` satisfies `f'(f(x)) = x` near the source of `h`. -/
theorem IsSmoothGerm.eventually_leftInverse {h : (X.uniformizer hX).Trans (X'.uniformizer hX')} {Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')}
    {Φ' : X'.Space → (X'.uniformizer hX').Trans (X.uniformizer hX)} {S : Set X.Space} {S' : Set X'.Space} (c : IsSmoothGerm hX hX' Φ S) (c' : IsSmoothGerm hX' hX Φ' S') (hS : IsOpen S)
    (hS' : IsOpen S') (hs : ∀ x ∈ S, trSrc (Φ x) = x) (hs' : ∀ y ∈ S', trSrc (Φ' y) = y) (hx : trSrc h ∈ S) (hy : trTgt h ∈ S') (h0 : Φ h.src = h) (h0' : Φ' h.tgt = h.inv) :
    ∀ᶠ x in 𝓝 (trSrc h), trTgt (Φ' (trTgt (Φ x))) = x := by
  classical
  let Ξ : X.Space → (X.uniformizer hX).Trans (X.uniformizer hX) := fun x =>
    if hc : (buildings δ).toGroupoidStr.src (Φ' (Φ x).tgt).mor = (buildings δ).toGroupoidStr.tgt (Φ x).mor then TransitionSet.comp (Φ' (Φ x).tgt) (Φ x) hc else (X.uniformizer hX).hat (1, x)
  have hct : ContinuousOn (fun x => trTgt (Φ x)) S := fun x hx => (c.continuousAt_tgt hS hx).continuousWithinAt
  have hU := hct.isOpen_inter_preimage hS hS'
  have hΞ : ∀ x ∈ S, trTgt (Φ x) ∈ S' → ∃ hc, Ξ x = TransitionSet.comp (Φ' (Φ x).tgt) (Φ x) hc := fun x _ hx' => by
    have hc := TransitionSet.mor_composable_of_src_eq_tgt (hs' _ hx')
    exact ⟨hc, dif_pos hc⟩
  have h1 := c.comp c' hS hS' hs' hct hΞ
  have hx0 : trSrc h ∈ S ∩ (fun x => trTgt (Φ x)) ⁻¹' S' := ⟨hx, by change trTgt (Φ h.src) ∈ S'; rw [h0]; exact hy⟩
  have h2 := h1.eventually_eq (isSmoothGerm_hat hX 1) hU isOpen_univ (fun x hx => by obtain ⟨hc, e⟩ := hΞ x hx.1 hx.2; rw [e]; exact hs x hx.1) (fun _ _ => rfl) hx0 (mem_univ _) ?_
  · filter_upwards [h2, hU.mem_nhds hx0] with x e hx'
    obtain ⟨hc, e1⟩ := hΞ x hx'.1 hx'.2
    rw [e1] at e
    exact (congrArg TransitionSet.tgt e).trans (one_smul X.Grp x)
  · -- the values at the source of `h` are the unit
    obtain ⟨hc, e1⟩ := hΞ _ hx0.1 hx0.2
    refine e1.trans ?_
    have e2 : Φ' (Φ h.src).tgt = h.inv := by rw [h0]; exact h0'
    have e3 : (X.uniformizer hX).hat (1, h.src) = TransitionSet.unit h.src := (X.uniformizer hX).hat_one h.src
    refine Eq.trans ?_ e3.symm
    have k1 : (Φ h.src).src = h.src := congrArg (fun b : (X.uniformizer hX).Trans (X'.uniformizer hX') => b.src) h0
    have k2 : (Φ' (Φ h.src).tgt).tgt = h.src := congrArg (fun b : (X'.uniformizer hX').Trans (X.uniformizer hX) => b.tgt) e2
    refine TransitionSet.ext k1 ?_ k2
    change (buildings δ).toGroupoidStr.comp (Φ' (Φ h.src).tgt).mor (Φ h.src).mor = _
    rw [e2, h0]
    exact ((buildings δ).toGroupoidStr.inv_comp h.mor).trans (congrArg (buildings δ).toGroupoidStr.unit h.src_mor)

/-! ## 4. Existence of the germs -/

/-- **The germ of transitions of a family as in 12.1.** -/
theorem HasTransition.exists_smoothGerm {h : (X.uniformizer hX).Trans (X'.uniformizer hX')} (H : HasTransition (trSrc h).down.2 (trTgt h).down.2 (trIso h)) :
    ∃ (S : Set X.Space) (Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')), IsOpen S ∧ trSrc h ∈ S ∧ Φ h.src = h ∧ (∀ x ∈ S, trSrc (Φ x) = x) ∧ IsSmoothGerm hX hX' Φ S := by
  classical
  obtain ⟨N, f, P, i1, i2, i3, θ, hN, hpN, hf, hθ, hf0, hfO, F, hF0, hiso⟩ := H
  let S : Set X.Space := {x | x.down.1 ∈ N}
  have hv := X.isInducing_val.continuous
  have hS : IsOpen S := hN.preimage hv
  let pt : ∀ x ∈ S, ↥(X.O ∩ N) := fun x hx => ⟨x.down.1, x.down.2, hx⟩
  -- the transition at the point `x`
  let b : ∀ x ∈ S, (X.uniformizer hX).Trans (X'.uniformizer hX') := fun x hx =>
    ⟨x, (⟨_, _, F (pt x hx)⟩, name x.down.1, name (f x.down.1)), (ULift.up ⟨f x.down.1, hfO _ ⟨x.down.2, hx⟩⟩ : X'.Space), rfl, rfl⟩
  let Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX') := fun x => if hx : x ∈ S then b x hx else h
  have hΦ : ∀ x (hx : x ∈ S), Φ x = b x hx := fun x hx => dif_pos hx
  refine ⟨S, Φ, hS, hpN, ?_, fun x hx => by rw [hΦ x hx], ?_⟩
  · -- the value at the source of `h`
    refine (hΦ (trSrc h) hpN).trans (trans_ext (b := h) (b' := b (trSrc h) hpN) rfl ?_ fun y hy y' h1 => ?_).symm
    · exact ULift.ext _ _ (Subtype.ext hf0.symm)
    · obtain ⟨y₁, hy₁, h2⟩ := exists_pr (trTgt h).down.1 (pr (trTgt h).down.1 y')
      have h3 := hF0 (pt _ hpN) rfl y hy y₁ hy₁ (h1.trans h2.symm)
      have key : ∀ {r r' : X'.Sp 0} (_ : r' = r) {z z'}, pr r z = pr r z' → pr r' z = pr r' z' := by rintro r _ rfl z z' h; exact h
      exact h3.trans (key hf0 h2)
  · intro x hx
    refine ⟨N, hN, hx, ⟨f, hf, fun y hy _ => by rw [hΦ y hy]⟩, P, i1, i2, i3, θ, hθ, fun y hy _ => ?_⟩
    -- the family over `O ∩ N`, seen over a neighbourhood of `y` in `O`
    let y₀ : ↥(X.O ∩ N) := pt y hy
    let r : X.Space → ↥(X.O ∩ N) := fun z => if hz : z ∈ S then pt z hz else y₀
    have hr : ∀ z (hz : z ∈ S), r z = pt z hz := fun z hz => dif_pos hz
    have hrc : ContinuousAt r y := by
      refine IsInducing.subtypeVal.continuousAt_iff.2 (hv.continuousAt.congr ?_)
      filter_upwards [hS.mem_nhds hy] with z hz
      change z.down.1 = (r z).1
      rw [hr z hz]
    have h1 : SmoothFamilyAt (fun z => θ (r z).1) (fun z => (r z).1) (fun z => f (r z).1) (isoRel (hp := fun z => (r z).2.1) (hp' := fun z => hfO _ (r z).2) fun z => F (r z)) y :=
      SmoothFamilyAt.comp_map (θ := fun p : ↥(X.O ∩ N) => θ p.1) (p := fun p => p.1) (p' := fun p => f p.1) (R := isoRel (hp := fun p => p.2.1) (hp' := fun p => hfO _ p.2) F) (r := r) (t₁ := y)
        (hiso _) hrc
    refine (h1.congr (Φ₁ := fun z => trIso (Φ z)) ?_).congr_param ?_
    · filter_upwards [hS.mem_nhds hy] with z hz
      have k : ∀ (w : ↥(X.O ∩ N)) (_ : r z = w) (b₁ : (X.uniformizer hX).Trans (X'.uniformizer hX')) (_ : (trSrc b₁).down.1 = w.1) (_ : (trTgt b₁).down.1 = f w.1)
          (_ : ∀ y y', (F w).φ.φ (pr w.1 y) = pr (f w.1) y' → trRel b₁ y y'),
          (trSrc b₁).down.1 = (r z).1 ∧ (trTgt b₁).down.1 = f (r z).1 ∧ ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (r z).1.1), ∀ y', (F (r z)).φ.φ (pr (r z).1 y) = pr (f (r z).1) y' → trRel b₁ y y' := by
        rintro _ rfl b₁ k1 k2 k3; exact ⟨k1, k2, fun y _ y' => k3 y y'⟩
      exact k _ (hr z hz) (Φ z) (by rw [hΦ z hz]) (by rw [hΦ z hz]) (by rw [hΦ z hz]; exact fun _ _ h => h)
    · filter_upwards [hS.mem_nhds hy] with z hz
      rw [hr z hz]

/-- **The germ of transitions through `h`; the map of the parameters is a local sc-diffeomorphism.** -/
theorem exists_smoothGerm_diffeo {h : (X.uniformizer hX).Trans (X'.uniformizer hX')} (H : HasTransition (trSrc h).down.2 (trTgt h).down.2 (trIso h))
    (H' : HasTransition (trTgt h).down.2 (trSrc h).down.2 (trIso h).symm) :
    ∃ (S : Set X.Space) (Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')) (f' : X'.Space → X.Space), IsOpen S ∧ trSrc h ∈ S ∧ Φ h.src = h ∧ (∀ x ∈ S, trSrc (Φ x) = x) ∧
      X.polyfold.IsScDiffeoOn X'.polyfold (fun x => trTgt (Φ x)) f' S ((fun x => trTgt (Φ x)) '' S) ∧ IsSmoothGerm hX hX' Φ S := by
  obtain ⟨S, Φ, hS, hx, h0, hs, c⟩ := H.exists_smoothGerm
  obtain ⟨S', Φ', hS', hy, h0', hs', c'⟩ := HasTransition.exists_smoothGerm (h := h.inv) (hX := hX') (hX' := hX) (by rw [trIso_inv]; exact H')
  let f : X.Space → X'.Space := fun x => trTgt (Φ x)
  let f' : X'.Space → X.Space := fun y => trTgt (Φ' y)
  have hf : ContinuousOn f S := fun x hx => (c.continuousAt_tgt hS hx).continuousWithinAt
  have hf' : ContinuousOn f' S' := fun x hx => (c'.continuousAt_tgt hS' hx).continuousWithinAt
  have e1 : ∀ᶠ x in 𝓝 (trSrc h), f' (f x) = x := c.eventually_leftInverse c' hS hS' hs hs' hx hy h0 h0'
  have e2 : ∀ᶠ y in 𝓝 (trTgt h), f (f' y) = y := IsSmoothGerm.eventually_leftInverse (h := h.inv) c' c hS' hS hs' hs hy hx h0' (h0.trans (TransitionSet.inv_inv h).symm)
  obtain ⟨W, hW, hWo, hxW⟩ := _root_.eventually_nhds_iff.1 (e1.and (hS.mem_nhds hx))
  obtain ⟨W', hW', hWo', hyW'⟩ := _root_.eventually_nhds_iff.1 (e2.and (hS'.mem_nhds hy))
  have hfx : f (trSrc h) = trTgt h := congrArg TransitionSet.tgt h0
  let A : Set X.Space := W ∩ f ⁻¹' W'
  have hA : IsOpen A := (hf.mono fun x hx => (hW x hx).2).isOpen_inter_preimage hWo hWo'
  have hAS : A ⊆ S := fun x hx => (hW x hx.1).2
  have himg : f '' A = W' ∩ f' ⁻¹' W := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx.2, by rw [mem_preimage, (hW x hx.1).1]; exact hx.1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨f' y, ⟨h2, by rw [mem_preimage, (hW' y h1).1]; exact h1⟩, (hW' y h1).1⟩
  have hAo : IsOpen (f '' A) := by rw [himg]; exact (hf'.mono fun y hy => (hW' y hy).2).isOpen_inter_preimage hWo' hWo
  have hAS' : f '' A ⊆ S' := by rw [himg]; exact fun y hy => (hW' y hy.1).2
  refine ⟨A, Φ, f', hA, ⟨hxW, by rw [mem_preimage, hfx]; exact hyW'⟩, h0, fun x hx => hs x (hAS hx),
    ⟨(c.isScSmoothOn_tgt hS).mono hA hAS, (c'.isScSmoothOn_tgt hS').mono hAo hAS', mapsTo_image _ _, ?_, fun x hx => (hW x hx.1).1, ?_⟩, ?_⟩
  · intro y hy
    rw [himg] at hy
    exact ⟨hy.2, by rw [mem_preimage, (hW' y hy.1).1]; exact hy.1⟩
  · intro y hy
    rw [himg] at hy
    exact (hW' y hy.1).1
  · intro x hx
    obtain ⟨N, k1, k2, ⟨F, k3, k4⟩, P, i1, i2, i3, θ, k5, k6⟩ := c x (hAS hx)
    exact ⟨N, k1, k2, ⟨F, k3, fun t ht => k4 t (hAS ht)⟩, P, i1, i2, i3, θ, k5, fun t ht => k6 t (hAS ht)⟩

end ChartData

open ChartData

variable {𝒞 : ChartData δ → Prop}

/-- **Uniqueness**: two core-smooth germs of transitions through `h` agree near the source of `h`. -/
theorem transGerm_unique_buildings {Ψ Ψ' : (buildingUniformizers δ 𝒞).Unif} {h : Ψ.1.Trans Ψ'.1} {V₁ V₂ : Set Ψ.1.O} {Φ₁ Φ₂ : Ψ.1.O → Ψ.1.Trans Ψ'.1}
    (h₁ : TransGerm (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞) Ψ Ψ' h V₁ Φ₁) (h₂ : TransGerm (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞) Ψ Ψ' h V₂ Φ₂) :
    ∃ W : Set Ψ.1.O, IsOpen W ∧ h.src ∈ W ∧ W ⊆ V₁ ∩ V₂ ∧ EqOn Φ₁ Φ₂ W := by
  obtain ⟨_, a, ha, X, hX, h𝒞, rfl⟩ := Ψ
  obtain ⟨_, a', ha', X', hX', h𝒞', rfl⟩ := Ψ'
  obtain ⟨a1, a2, a3, a4, -, a6⟩ := h₁
  obtain ⟨b1, b2, b3, b4, -, b6⟩ := h₂
  have c1 := (buildingCS_iff _ _).1 a6
  have c2 := (buildingCS_iff _ _).1 b6
  have ev : ∀ᶠ x in 𝓝 (show X.Space from h.src), x ∈ V₁ ∩ V₂ := (a1.inter b1).mem_nhds ⟨a2, b2⟩
  have key := c1.eventually_eq c2 a1 b1 a4 b4 a2 b2 (a3.trans b3.symm)
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 (ev.and key)
  exact ⟨W, hWo, hxW, fun x hx => (hW x hx).1, fun x hx => (hW x hx).2⟩

/-- **The compatibility of the charts at buildings** (12.1, 12.5), if through every isomorphism `Φ₀ : Ψ(p₀) → Ψ'(p₀')` there is a family of isomorphisms as in 12.1. -/
theorem thm313_buildings (H : ∀ (X X' : ChartData δ), X.IsFull → X'.IsFull → 𝒞 X → 𝒞 X' → ∀ (p₀ : X.Sp 0) (p₀' : X'.Sp 0) (hp : p₀ ∈ X.O) (hp' : p₀' ∈ X'.O) (Φ₀ : Building.Iso (glued p₀ hp) (glued p₀' hp')),
    HasTransition hp hp' Φ₀) : Thm313 (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞) := by
  refine fun Ψ Ψ' h => ⟨?_, fun V₁ Φ₁ V₂ Φ₂ h₁ h₂ => transGerm_unique_buildings h₁ h₂⟩
  obtain ⟨_, a, ha, X, hX, h𝒞, rfl⟩ := Ψ
  obtain ⟨_, a', ha', X', hX', h𝒞', rfl⟩ := Ψ'
  obtain ⟨S, Φ, f', h1, h2, h3, h4, h5, h6⟩ := exists_smoothGerm_diffeo (h := h) (H X X' hX hX' h𝒞 h𝒞' _ _ _ _ _) (H X' X hX' hX h𝒞' h𝒞 _ _ _ _ _)
  exact ⟨S, Φ, h1, h2, h3, h4, ⟨f', h5⟩, (buildingCS_iff _ _).2 h6⟩

end SFT
