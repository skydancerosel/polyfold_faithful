import GWMemoir.General.CoreSmoothGermsClosed
import GWMemoir.General.GluedConvergence
import GWMemoir.General.FormSpace
import GWMemoir.General.FiniteAutHolomorphic

/-!
# Uniqueness of the transition germs

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 (uniqueness) and Proposition 3.12.

Two core-smooth germs of transitions through the same transition `h` agree near the source of `h`.  For `q` near the
source the two values have the same source, so they differ by an element of the finite group `G'`; if one element `g`
occurs arbitrarily near the source of `h`, then the limit gives `g h = h`, hence `g = 1`.

* `GoodData.trans_ext`: a transition is determined by its source, its target and its map on the points which are not nodal;
* **`GoodData.IsSmoothGerm.eq_of_frequently`**: two smooth germs which agree arbitrarily near a point agree at the point;
* **`GoodData.IsSmoothGerm.eventually_eq`**: two smooth germs with the same value at a point agree near it;
* **`transGerm_unique`**: the uniqueness in Theorem 3.13.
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

/-- A morphism is determined by its isomorphism of stable maps. -/
lemma mor_ext {φ ψ : (stableMaps om m δ).Mor} {x y : (stableMaps om m δ).Obj}
    (hs : (stableMaps om m δ).toGroupoidStr.src φ = x) (ht : (stableMaps om m δ).toGroupoidStr.tgt φ = y)
    (hs' : (stableMaps om m δ).toGroupoidStr.src ψ = x) (ht' : (stableMaps om m δ).toGroupoidStr.tgt ψ = y)
    (h : morIso φ hs ht = morIso ψ hs' ht') : φ = ψ := by
  obtain ⟨⟨γ, γ', f⟩, n, n'⟩ := φ
  obtain ⟨⟨γ₁, γ₁', g⟩, n₁, n₁'⟩ := ψ
  subst hs; subst ht
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hs'
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ht'
  have e : f = g := h
  exact congrArg (fun k : StableMap.Iso _ _ => ((⟨γ₁, γ₁', k⟩ : GWMor om m 3 (δ 0)), n₁, n₁')) e

namespace GoodData

open UniformizingDomain

variable {α α' : StableMap om m 3 (δ 0)} {D : GoodData α} {D' : GoodData α'} {o : NodeOrder α.dom}
  {o' : NodeOrder α'.dom} {β β' : ℝ → ℝ} {hβ : IsCutoff β} {hβ' : IsCutoff β'} {hT : TorusConstituents α.dom}
  {hT' : TorusConstituents α'.dom} {V : D.UniformizingDomain o hβ hT} {V' : D'.UniformizingDomain o' hβ' hT'}

/-- **A transition is determined by its source, its target and its map on the points which are not nodal.** -/
theorem trans_ext {b b' : (uniformizer V).Trans (uniformizer V')} (hs : b.src = b'.src) (ht : b.tgt = b'.tgt)
    (h : ∀ p ∈ D.𝒟.dom (gl (trSrc b)).toPlumbing, p ∉ nodalPts α.dom → ∀ p',
      trMap b (D.𝒟.proj _ p) = D'.𝒟.proj _ p' → trMap b' (D.𝒟.proj _ p) = D'.𝒟.proj _ p') : b = b' := by
  obtain ⟨q, φ, q', a1, a2⟩ := b
  obtain ⟨q₁, φ', q₁', a3, a4⟩ := b'
  obtain rfl : q = q₁ := hs
  obtain rfl : q' = q₁' := ht
  refine TransitionSet.ext rfl (mor_ext a1 a2 a3 a4 (stableMapIso_ext fun ζ => ?_)) rfl
  let F := morIso φ a1 a2
  let F' := morIso φ' a3 a4
  change F.φ.φ ζ = F'.φ.φ ζ
  -- agreement at the points which are not nodal
  have key : ∀ p ∈ D.𝒟.dom (gl (UniformizingDomain.par (show V.Space from q))).toPlumbing, p ∉ nodalPts α.dom →
      F.φ.φ (pr hT _ p) = F'.φ.φ (pr hT _ p) := fun p hp hn => by
    obtain ⟨p', -, hp'⟩ := exists_pr hT' (F.φ.φ (pr hT _ p))
    exact hp'.symm.trans (h p hp hn p' hp'.symm).symm
  obtain ⟨p, hp, rfl⟩ := exists_pr hT ζ
  have := neBot_punctured p
  have c1 : Tendsto (fun z => pr hT (UniformizingDomain.par (show V.Space from q)) z) (𝓝[≠] p) (𝓝 (pr hT _ p)) :=
    (GluingRel.continuousAt_proj (G := D.𝒟.plumb _) hp).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq ((F.φ.φ.contMDiff.continuous.tendsto _).comp c1)
    ((F'.φ.φ.contMDiff.continuous.tendsto _).comp c1) ?_
  filter_upwards [eventually_off_node p, mem_nhdsWithin_of_mem_nhds (isOpen_dom.mem_nhds hp)] with z h1 h2 using key z h2 h1

/-- The target of a smooth germ is continuous where the source is the given point of an open set. -/
lemma IsSmoothGerm.continuousAt_tgt {Φ : V.Space → (uniformizer V).Trans (uniformizer V')} {S : Set V.Space}
    (h : IsSmoothGerm V V' Φ S) (hS : IsOpen S) {x : V.Space} (hx : x ∈ S) :
    ContinuousAt (fun x => (show V'.Space from (Φ x).tgt)) x := by
  obtain ⟨N, hN, hxN, ⟨f, hf, hfe⟩, -⟩ := h x hx
  have hv := (isInducing_val (V := V)).continuous.continuousAt (x := x)
  refine (isInducing_val (V := V')).continuousAt_iff.2 ?_
  refine (ContinuousAt.comp (g := f) (f := fun x : V.Space => x.down.1)
    ((continuousOn_of_isScSmooth hf).continuousAt (hN.mem_nhds hxN)) hv).congr ?_
  filter_upwards [hS.mem_nhds hx, hv.eventually (hN.mem_nhds hxN)] with y h1 h2 using (hfe y h1 h2).symm

/-- **Two smooth germs which agree arbitrarily near a point agree at the point.** -/
theorem IsSmoothGerm.eq_of_frequently {Φ Ξ : V.Space → (uniformizer V).Trans (uniformizer V')} {S S₁ : Set V.Space}
    (h : IsSmoothGerm V V' Φ S) (h₁ : IsSmoothGerm V V' Ξ S₁) (hS : IsOpen S) (hS₁ : IsOpen S₁)
    (hs : ∀ x ∈ S, (Φ x).src = x) (hs₁ : ∀ x ∈ S₁, (Ξ x).src = x) {x₀ : V.Space} (hx : x₀ ∈ S) (hx₁ : x₀ ∈ S₁)
    (hf : ∃ᶠ x in 𝓝 x₀, Φ x = Ξ x) : Φ x₀ = Ξ x₀ := by
  let l : Filter V.Space := 𝓝 x₀ ⊓ 𝓟 {x | Φ x = Ξ x}
  have hl : NeBot l := frequently_mem_iff_neBot.1 hf
  let 𝒰 := Ultrafilter.of l
  have h𝒰 : (𝒰 : Filter V.Space) ≤ 𝓝 x₀ := (Ultrafilter.of_le l).trans inf_le_left
  have hagree : ∀ᶠ x in (𝒰 : Filter V.Space), Φ x = Ξ x :=
    (Ultrafilter.of_le l).trans inf_le_right (mem_principal_self _)
  have ct := (h.continuousAt_tgt hS hx).tendsto.mono_left h𝒰
  have ct₁ := (h₁.continuousAt_tgt hS₁ hx₁).tendsto.mono_left h𝒰
  have htgt : (Φ x₀).tgt = (Ξ x₀).tgt := by
    have hT2 : T2Space V'.Space := inferInstance
    have h1 : Tendsto (fun x => (show V'.Space from (Ξ x).tgt)) 𝒰 (𝓝 (show V'.Space from (Φ x₀).tgt)) :=
      ct.congr' (hagree.mono fun x e => by rw [e])
    exact tendsto_nhds_unique (X := V'.Space) h1 ct₁
  refine trans_ext ((hs x₀ hx).trans (hs₁ x₀ hx₁).symm) htgt fun p hp hn p' hp' => ?_
  obtain ⟨N, hN, hxN, -, P, i1, i2, i3, θ, hθ, hiso⟩ := h x₀ hx
  obtain ⟨N₁, hN₁, hxN₁, -, P₁, j1, j2, j3, θ₁, hθ₁, hiso₁⟩ := h₁ x₀ hx₁
  have hv := (isInducing_val (V := V)).continuous.continuousAt (x := x₀)
  have hc : ContinuousAt (fun x : V.Space => θ x.down.1) x₀ :=
    ContinuousAt.comp (g := θ) (f := fun x : V.Space => x.down.1)
      ((continuousOn_of_isScSmooth hθ).continuousAt (hN.mem_nhds hxN)) hv
  have hc₁ : ContinuousAt (fun x : V.Space => θ₁ x.down.1) x₀ :=
    ContinuousAt.comp (g := θ₁) (f := fun x : V.Space => x.down.1)
      ((continuousOn_of_isScSmooth hθ₁).continuousAt (hN₁.mem_nhds hxN₁)) hv
  have H := hiso x₀ hx hxN
  have H₁ := hiso₁ x₀ hx₁ hxN₁
  have hp₁ : p ∈ D.𝒟.dom (gl (trSrc (Ξ x₀))).toPlumbing := by
    rw [trSrc_eq (hs₁ x₀ hx₁), ← trSrc_eq (hs x₀ hx)]; exact hp
  obtain ⟨F, a1, a2, a3⟩ := H.lifts p hp hn
  obtain ⟨F₁, b1, b2, b3⟩ := H₁.lifts p hp₁ hn
  have a4 := a3.self_of_nhds
  have b4 := b3.self_of_nhds
  -- the values of the lifts at `p` converge
  have t1 : Tendsto (fun x : V.Space => F (θ x.down.1, p)) 𝒰 (𝓝 (F (θ x₀.down.1, p))) :=
    (ContinuousAt.comp (g := F) (f := fun x : V.Space => (θ x.down.1, p)) a1.self_of_nhds.continuousAt
      (hc.prodMk continuousAt_const)).tendsto.mono_left h𝒰
  have t2 : Tendsto (fun x : V.Space => F₁ (θ₁ x.down.1, p)) 𝒰 (𝓝 (F₁ (θ₁ x₀.down.1, p))) :=
    (ContinuousAt.comp (g := F₁) (f := fun x : V.Space => (θ₁ x.down.1, p)) b1.self_of_nhds.continuousAt
      (hc₁.prodMk continuousAt_const)).tendsto.mono_left h𝒰
  have hslice : Tendsto (fun x : V.Space => (x, p)) 𝒰 (𝓝 (x₀, p)) :=
    (Continuous.prodMk_left p).continuousAt.tendsto.mono_left h𝒰
  have e1 : ∀ᶠ x in (𝒰 : Filter V.Space), trMap (Φ x) (D.𝒟.proj _ p) = D'.𝒟.proj _ (F (θ x.down.1, p)) :=
    (hslice.eventually a3).mono fun x h => h.2.symm
  have e2 : ∀ᶠ x in (𝒰 : Filter V.Space), trMap (Φ x) (D.𝒟.proj _ p) = D'.𝒟.proj _ (F₁ (θ₁ x.down.1, p)) := by
    filter_upwards [hslice.eventually b3, hagree] with x h1 h2
    have h3 : trMap (Ξ x) (D.𝒟.proj _ p) = D'.𝒟.proj _ (F₁ (θ₁ x.down.1, p)) := h1.2.symm
    rw [← h2] at h3; exact h3
  have hcc : Tendsto (fun x => (gl (trTgt (Φ x))).toPlumbing) 𝒰 (𝓝 (gl (trTgt (Φ x₀))).toPlumbing) :=
    (H.par'.continuousAt hc).tendsto.mono_left h𝒰
  have b5 : F₁ (θ₁ x₀.down.1, p) ∈ D'.𝒟.dom (gl (trTgt (Φ x₀))).toPlumbing := by
    have h1 : F₁ (θ₁ x₀.down.1, p) ∈ D'.𝒟.dom (gl (trTgt (Ξ x₀))).toPlumbing := b4.1
    have h2 : trTgt (Φ x₀) = trTgt (Ξ x₀) := congrArg (fun y : V'.Space => UniformizingDomain.par y) htgt
    rw [h2]; exact h1
  have e3 : D'.𝒟.proj (gl (trTgt (Φ x₀))).toPlumbing (F (θ x₀.down.1, p)) =
      D'.𝒟.proj (gl (trTgt (Φ x₀))).toPlumbing (F₁ (θ₁ x₀.down.1, p)) :=
    gluedLim_unique (𝒰 := 𝒰.map ULift.down) (cc := fun y : V.dom => (gl (trTgt (Φ (ULift.up y)))).toPlumbing)
      (t := fun y : V.dom => trMap (Φ (ULift.up y)) (D.𝒟.proj _ p)) (tendsto_map' hcc)
      ⟨_, a4.1, a2, rfl, fun y : V.dom => F (θ y.1, p), tendsto_map' t1, e1⟩
      ⟨_, b5, b2, rfl, fun y : V.dom => F₁ (θ₁ y.1, p), tendsto_map' t2, e2⟩
  have e4 : D'.𝒟.proj (gl (trTgt (Φ x₀))).toPlumbing p' =
      D'.𝒟.proj (gl (trTgt (Φ x₀))).toPlumbing (F₁ (θ₁ x₀.down.1, p)) := hp'.symm.trans (a4.2.symm.trans e3)
  have h2 : trTgt (Φ x₀) = trTgt (Ξ x₀) := congrArg (fun y : V'.Space => UniformizingDomain.par y) htgt
  rw [h2] at e4
  exact b4.2.symm.trans e4.symm

/-- **Uniqueness of smooth germs**: two smooth germs with the same value at a point agree near it. -/
theorem IsSmoothGerm.eventually_eq {Φ₁ Φ₂ : V.Space → (uniformizer V).Trans (uniformizer V')} {V₁ V₂ : Set V.Space}
    (c1 : IsSmoothGerm V V' Φ₁ V₁) (c2 : IsSmoothGerm V V' Φ₂ V₂) (a1 : IsOpen V₁) (b1 : IsOpen V₂)
    (a4 : ∀ x ∈ V₁, (Φ₁ x).src = x) (b4 : ∀ x ∈ V₂, (Φ₂ x).src = x) {x₀ : V.Space} (a2 : x₀ ∈ V₁) (b2 : x₀ ∈ V₂)
    (h0 : Φ₁ x₀ = Φ₂ x₀) : ∀ᶠ x in 𝓝 x₀, Φ₁ x = Φ₂ x := by
  have hG : Finite V'.Grp := inferInstance
  have h1 : ∀ g : V'.Grp, ∀ᶠ x in 𝓝 x₀,
      GWMemoir.transl (Ψ := uniformizer V) (Ψ' := uniformizer V') g (Φ₁ x) = Φ₂ x → g = 1 := fun g => by
    by_contra hcon
    have hf : ∃ᶠ x in 𝓝 x₀, GWMemoir.transl (Ψ := uniformizer V) (Ψ' := uniformizer V') g (Φ₁ x) = Φ₂ x := fun h' =>
      hcon (h'.mono fun x hx hx' => absurd hx' hx)
    have hg : g ≠ 1 := fun hg => hcon (Eventually.of_forall fun _ _ => hg)
    have e := (c1.transl g).eq_of_frequently c2 a1 b1 a4 b4 a2 b2 hf
    refine hg (transl_injective (Ψ := uniformizer V) (Ψ' := uniformizer V') (Φ₁ x₀) ?_)
    exact (e.trans h0.symm).trans (transl_one (Ψ := uniformizer V) (Ψ' := uniformizer V') (Φ₁ x₀)).symm
  filter_upwards [(a1.inter b1).mem_nhds ⟨a2, b2⟩, eventually_all.2 h1] with x hx hx'
  obtain ⟨g, hg⟩ := exists_transl (Ψ := uniformizer V) (Ψ' := uniformizer V') (a := Φ₁ x) (b := Φ₂ x)
    ((b4 x hx.2).trans (a4 x hx.1).symm)
  have e := hx' g hg
  subst e
  exact (transl_one (Ψ := uniformizer V) (Ψ' := uniformizer V') (Φ₁ x)).symm.trans hg

end GoodData

open GoodData GoodData.UniformizingDomain

/-- **The uniqueness in Theorem 3.13**: two core-smooth germs of transitions through `h` agree near the source of `h`. -/
theorem transGerm_unique {Ψ Ψ' : (goodUniformizers om m δ).Unif} {h : Ψ.1.Trans Ψ'.1} {V₁ V₂ : Set Ψ.1.O}
    {Φ₁ Φ₂ : Ψ.1.O → Ψ.1.Trans Ψ'.1} (h₁ : TransGerm (goodUniformizers om m δ) (goodCS om m δ) Ψ Ψ' h V₁ Φ₁)
    (h₂ : TransGerm (goodUniformizers om m δ) (goodCS om m δ) Ψ Ψ' h V₂ Φ₂) :
    ∃ W : Set Ψ.1.O, IsOpen W ∧ h.src ∈ W ∧ W ⊆ V₁ ∩ V₂ ∧ EqOn Φ₁ Φ₂ W := by
  obtain ⟨_, a, ha, α, D, hD, o, β, hβ, hT, V, rfl⟩ := Ψ
  obtain ⟨_, a', ha', α', D', hD', o', β', hβ', hT', V', rfl⟩ := Ψ'
  obtain ⟨a1, a2, a3, a4, -, a6⟩ := h₁
  obtain ⟨b1, b2, b3, b4, -, b6⟩ := h₂
  have c1 := (goodCS_iff _ _).1 a6
  have c2 := (goodCS_iff _ _).1 b6
  have ev : ∀ᶠ x in 𝓝 (show V.Space from h.src), x ∈ V₁ ∩ V₂ := (a1.inter b1).mem_nhds ⟨a2, b2⟩
  have key := c1.eventually_eq c2 a1 b1 a4 b4 a2 b2 (a3.trans b3.symm)
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 (ev.and key)
  exact ⟨W, hWo, hxW, fun x hx => (hW x hx).1, fun x hx => (hW x hx).2⟩

end GWMemoir.General
