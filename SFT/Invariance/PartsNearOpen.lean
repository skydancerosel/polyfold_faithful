/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Perturbation.ChangeContinuous
import SFT.Invariance.PartsNearOver
import SFT.Invariance.PieceCharts
import SFT.Invariance.PartNear
import SFT.Invariance.SphereComp

/-!
# To be near a part of `p` is an open condition

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 10, 12.3 and 13; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.19.

Let `X` be a chart at `p`, `x₀` a point of `X` near the centre, and suppose that `Ψ(x₀)` has one floor. A part `S₀` of `Ψ(x₀)` is near a part `P` of `p`, if there is an isomorphism with a member of a chart at `P` which is compatible with the inclusions on given compact sets (`PartChart.Near`). The buildings `γ` near `Ψ(x₀)` have corresponding parts, and these are near `P`, too.

* `Change.eventually_push`: the isomorphisms over a change of charts map points near `w₀` to points near the image of `w₀`.
* **`PartChart.Near.eventually`**: the condition for one part, in a chart at `Ψ(x₀)`.
* `eventually_over`: the components over which the part lies do not change.
* `exists_image_withSphere`: the parts `b_i ⊔ c` of the buildings near `Ψ(x₀)` correspond to those of `Ψ(x₀)`.
* **`exists_nhds_near`**: all parts `b_i ⊔ c` of all buildings near `Ψ(x₀)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingData BuildingFamily NodedSurface BuildingDisks SmallDiskStructure SFT.Perturbation ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The isomorphisms over a change of charts move points only a little -/

namespace Perturbation.Change

attribute [local instance] marksFintype

variable [CompactSpace Q] {X X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')} (C : Change X X' hp' Φ₀)

/-- **The images of the points near `w₀`.** If `Φ₀([w₀]) = [s₀]` and `V` is a neighbourhood of `s₀`, then the isomorphisms over the change map `[w]`, `w` near `w₀`, to `[s]` with `s ∈ V`. The point `[s₀]` may lie on a neck. -/
theorem eventually_push {w₀ : (NodedSurface.sigma X.Y).S} (hw : w₀ ∉ (NodedSurface.sigma X.Y).nodalPts) {s₀ : (NodedSurface.sigma X'.Y).S} (hs : s₀ ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1)) (h : Φ₀.φ.φ (X.pr X.center w₀) = X'.pr p₀' s₀)
    {V : Set (NodedSurface.sigma X'.Y).S} (hV : V ∈ 𝓝 s₀) :
    ∀ᶠ z : X.Sp 0 × (NodedSurface.sigma X.Y).S in 𝓝 (X.center, w₀), ∀ (hp : z.1 ∈ X.O) (hq : C.f z.1 ∈ X'.O) (Ψ : Building.Iso (X.glued z.1 hp) (X'.glued (C.f z.1) hq)), C.Over hp hq Ψ → ∃ s ∈ V, Ψ.φ.φ (X.pr z.1 z.2) = X'.pr (C.f z.1) s := by
  obtain ⟨c, y₀⟩ := w₀
  obtain ⟨c', q₀⟩ := s₀
  have h1 := (C.start c y₀ c' q₀).1 h
  obtain rfl : c' = C.D.e c := (congrArg Sigma.fst h1).symm.trans (congrArg Sigma.fst (C.D.eq c _))
  have hO := hO X
  have hM := C.M.mem_U
  have hdom : y₀ ∈ (X.𝓕.S.G c).𝒟.dom (X.𝓕.T.plumb (X.𝓕.parO X.center) c) := mem_dom' (x := ⟨c, y₀⟩) X.center_mem (by rw [gluePar_center_zero, dom_zero]; exact mem_univ _)
  have hn : y₀ ∉ nodalPts (X.Y c) := fun h => hw (mem_nodalPts_sigma.2 h)
  have hq := mem_dom' hp' hs
  have a4 := C.M.start_apply hO c hq h1
  have hθ := C.M.continuousAt_theta hM c
  have hS := C.M.smoothIsoAt_theta hM c
  have hq' : q₀ ∈ (X'.𝓕.S.G (C.D.e c)).𝒟.dom ((X'.𝓕.T.F (C.D.e c)).c .exponential ((C.D.g c).μ (C.D.tau X'.K (X.center, C.M.x X.center) c))) := by
    have h4 : X'.𝓕.parO p₀' (C.D.e c) = (C.D.g c).μ (C.D.tau X'.K (X.center, C.M.x X.center) c) := (congrFun (C.M.par_start hO) _).symm.trans (C.M.par_apply _ c)
    exact Eq.mp (congrArg (fun o => q₀ ∈ (X'.𝓕.S.G (C.D.e c)).𝒟.dom ((X'.𝓕.T.F (C.D.e c)).c .exponential o)) h4) hq
  obtain ⟨Φ, b1, b2, b3⟩ := (hS.lifts.coreSmoothAt.coreContinuousAt hθ).exists_lift (hS.par'.continuousAt hθ) hdom hn (q₀ := q₀) hq' a4.symm
  have hi : ∀ p ∈ C.M.U, ∀ ζ, (C.D.g c).inv (C.D.tau X'.K (p, C.M.x p) c) ((C.D.g c).φ (C.D.tau X'.K (p, C.M.x p) c) ζ) = ζ := fun p hp => (PtGerm.inv_apply (C.D.g c) (C.M.germ p hp _ (C.M.mem_V p hp) c)).1
  have h7 : Tendsto (fun z : X.Sp 0 × (X.Y c).S => (⟨C.D.e c, Φ z⟩ : (NodedSurface.sigma X'.Y).S)) (𝓝 (X.center, y₀)) (𝓝 ⟨C.D.e c, q₀⟩) :=
    ((isOpenEmbedding_pieceMk (Y := X'.Y) (C.D.e c)).continuous.tendsto _).comp (b2 ▸ b1.tendsto)
  refine nhds_piece (p := fun z : X.Sp 0 × (NodedSurface.sigma X.Y).S => ∀ (hp : z.1 ∈ X.O) (hq : C.f z.1 ∈ X'.O) (Ψ : Building.Iso (X.glued z.1 hp) (X'.glued (C.f z.1) hq)), C.Over hp hq Ψ → ∃ s ∈ V, Ψ.φ.φ (X.pr z.1 z.2) = X'.pr (C.f z.1) s) ?_
  filter_upwards [b3, h7.eventually hV, (continuous_fst.tendsto (X.center, y₀)).eventually (C.M.isOpen_U.mem_nhds hM)] with z a1 a2 a3 hp hq Ψ hΨ
  exact ⟨_, a2, (hΨ c z.2 (Φ z)).2 ((congrArg _ a1.2).trans (hi z.1 a3 _))⟩

/-- The lifts at the base point are given by the isomorphism `Φ₀`. -/
theorem apply_of_liftAt {x : (NodedSurface.sigma X'.Y).S} {s : (NodedSurface.sigma X.Y).S} (h : LiftAt C.D X'.K C.b₀ x s) : Φ₀.φ.φ (X.pr X.center s) = X'.pr p₀' x := by
  obtain ⟨c, q, y, rfl, rfl, h1, h2⟩ := h
  refine (C.start c y _ q).2 (C.M.start_inv ?_)
  rw [← C.parAt_center] at h2
  exact h2

end Perturbation.Change

/-! ## 2. The parts near `P` form an open set -/

section Open

variable [CompactSpace Q] [HasProperEmbedding E Q] {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)}
  {x₀ : X.Sp 0} {hx₀ : x₀ ∈ X.O} (U : CompCharts (X.glued x₀ hx₀)) (C : Change U.X X hx₀ U.Φ.symm) (ht : (X.glued x₀ hx₀).data.top = 0)

set_option maxHeartbeats 1000000 in
include ht in
/-- **The condition to be near `P` is open.** Let `Ψ(x₀)` have one floor, and let its part `S₀` be near `P`, for a test whose sets lie in the glued surface of `x₀`. For the buildings near `Ψ(x₀)`, with the isomorphisms `e` over the change from a chart at `Ψ(x₀)` into `X`, the part over the components of `S₀` is near `P`. -/
theorem PartChart.Near.eventually (c : PartChart Φ) (hcU : IsOpen c.U) (hdom : ∀ r ∈ c.U, ∀ j, ∀ z ∈ c.𝒩.C () j, z ∈ MultiDisks.dom c.Xc.𝓕.𝔅.𝒟 (gluePar r.1)) (hdom' : ∀ j, ∀ s ∈ c.𝒩.V () j, s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x₀.1))
    {S₀ : Set (X.glued x₀ hx₀).dom.S} {hS₀ : (X.glued x₀ hx₀).data.IsPart S₀ 0 0} (hnear : c.Near hx₀ hS₀) :
    ∀ᶠ q in 𝓝 U.X.center, ∀ (hq : q ∈ U.X.O) (hf : C.f q ∈ X.O) (e : Building.Iso (U.X.glued q hq) (X.glued (C.f q) hf)), C.Over hq hf e →
      ∃ hS : (X.glued (C.f q) hf).data.IsPart (e.φ.φ '' {ζ | ζ.1 ∈ U.idx S₀}) 0 0, c.Near hf hS := by
  obtain ⟨r₀, hr₀, G, hr₀U, hG⟩ := hnear
  have hT := U.idx_nonempty hS₀
  obtain ⟨Ψ₀, hΨ₀⟩ := U.exists_centerIso hS₀ ht hT
  have G' : Building.Iso (c.Xc.glued r₀ hr₀) (Building.part hS₀) := G
  obtain ⟨C₂⟩ := Change.nonempty (X := U.XT _ hT) hr₀ (Ψ₀.symm.trans (Building.Iso.symm (α := c.Xc.glued r₀ hr₀) (β := Building.part hS₀) G))
  have hcore : ∀ j, Core c.Xc (c.𝒩.C () j) := fun j => ⟨c.𝒩.compact () j, c.𝒩.off () j⟩
  choose θ V K₀ v1 v2 v3 v4 v5 using fun j => C₂.exists_coreLift (hcore j) (hdom r₀ hr₀U j)
  have hci : Continuous (U.incl _ hT) := (U.F.part _ hT).agree.emb.emb.continuous
  -- the images of the points of the tests
  have key : ∀ j, ∀ᶠ z : U.X.Sp 0 × C₂.Par in 𝓝 (U.X.center, C₂.b₀), ∀ y ∈ c.𝒩.C () j, ∀ (hq : z.1 ∈ U.X.O) (hf : C.f z.1 ∈ X.O) (e : Building.Iso (U.X.glued z.1 hq) (X.glued (C.f z.1) hf)), C.Over hq hf e →
      ∃ s ∈ c.𝒩.V () j, e.φ.φ (U.X.pr z.1 (U.incl _ hT (θ j z.2 y))) = X.pr (C.f z.1) s := fun j => by
    refine (c.𝒩.compact () j).eventually_forall_of_forall_eventually (P := fun (z : U.X.Sp 0 × C₂.Par) y => ∀ (hq : z.1 ∈ U.X.O) (hf : C.f z.1 ∈ X.O) (e : Building.Iso (U.X.glued z.1 hq) (X.glued (C.f z.1) hf)), C.Over hq hf e →
      ∃ s ∈ c.𝒩.V () j, e.φ.φ (U.X.pr z.1 (U.incl _ hT (θ j z.2 y))) = X.pr (C.f z.1) s) fun y hy => ?_
    obtain ⟨a1, a2, a3, -⟩ := v5 j _ (v2 j) y hy
    obtain ⟨s, hs, hs'⟩ := hG j y hy
    have a4 := C₂.apply_of_liftAt a2
    have a5 : Ψ₀.φ.symm.φ ((U.XT _ hT).pr (U.XT _ hT).center (θ j C₂.b₀ y)) = G.φ.φ (c.Xc.pr r₀ y) := by
      rw [← a4]; exact (G.φ.φ.apply_symm_apply _).symm
    have a6 : U.Φ.symm.φ.φ (U.X.pr U.X.center (U.incl _ hT (θ j C₂.b₀ y))) = X.pr x₀ s := by
      refine Eq.trans (ptAt_symm_eq U.Φ _) (Eq.trans ?_ hs')
      rw [← a5]; exact (hΨ₀ _).symm
    have a7 : U.incl _ hT (θ j C₂.b₀ y) ∉ (NodedSurface.sigma U.X.Y).nodalPts := fun h => (v3 j).2 _ a3 (U.of_incl_special hT (Or.inr h))
    have a8 := C.eventually_push a7 (hdom' j s hs) a6 ((c.𝒩.isOpen () j).mem_nhds hs)
    have a9 : Tendsto (fun z : (U.X.Sp 0 × C₂.Par) × (NodedSurface.sigma c.Xc.Y).S => (z.1.1, U.incl _ hT (θ j z.1.2 z.2))) (𝓝 ((U.X.center, C₂.b₀), y)) (𝓝 (U.X.center, U.incl _ hT (θ j C₂.b₀ y))) := by
      refine Tendsto.prodMk_nhds ((continuous_fst.comp continuous_fst).tendsto ((U.X.center, C₂.b₀), y)) ((hci.tendsto _).comp ?_)
      have b1 : Tendsto (fun z : C₂.Par × (NodedSurface.sigma c.Xc.Y).S => θ j z.1 z.2) (𝓝 (C₂.b₀, y)) (𝓝 (θ j C₂.b₀ y)) := a1.continuousAt
      exact b1.comp (((continuous_snd.comp continuous_fst).prodMk continuous_snd).tendsto ((U.X.center, C₂.b₀), y))
    exact a9.eventually a8
  choose A hA B hB hAB using fun j => mem_nhds_prod_iff.1 (key j)
  -- the neighbourhood in the chart at the part
  have hV : {q' : (U.XT _ hT).Sp 0 | (q' ∈ (U.XT _ hT).O → C₂.f q' ∈ c.U) ∧ (∀ j, C₂.parAt q' ∈ B j ∩ V j) ∧ ∀ hq : q' ∈ (U.XT _ hT).O, ∃ (hf : C₂.f q' ∈ c.Xc.O) (e : Building.Iso ((U.XT _ hT).glued q' hq) (c.Xc.glued (C₂.f q') hf)), C₂.Over hq hf e} ∈ 𝓝 (U.XT _ hT).center := by
    filter_upwards [eventually_nhdsWithin_iff.1 (C₂.tendsto_f.eventually (hcU.mem_nhds hr₀U)), C₂.tendsto_parAt.eventually (eventually_all.2 fun j => inter_mem (hB j) ((v1 j).mem_nhds (v2 j))), C₂.eventually_iso] with q' h1 h2 h3
    exact ⟨h1, h2, fun hq => (h3 hq).2.2⟩
  filter_upwards [U.eventually_member hT hV, eventually_all.2 hA] with q h1 h2 hq hf e he
  obtain ⟨q', ⟨w1, w2, w3⟩, PI, hW, Ψ', m1, -⟩ := h1 hq
  obtain ⟨hf₂, e₂, he₂⟩ := w3 PI.hq
  have hS := Building.isPart_image e hW
  obtain ⟨g, hg⟩ := Building.exists_iso_isPart e hW hS rfl
  refine ⟨hS, C₂.f q', hf₂, (e₂.symm.trans Ψ'.symm).trans g, w1 PI.hq, fun j z hz => ?_⟩
  obtain ⟨-, b2, -, -⟩ := v5 j _ (w2 j).2 z hz
  obtain ⟨b3, b4⟩ := he₂.of_lift b2
  obtain ⟨s, hs, hs'⟩ := hAB j (mk_mem_prod (h2 j) (w2 j).1) z hz hq hf e he
  refine ⟨s, hs, Eq.trans ?_ hs'⟩
  refine (hg _).trans (congrArg e.φ.φ (Eq.trans ?_ (m1 _ b3)))
  refine congrArg (fun t => Building.partIncl hW (Ψ'.φ.symm.φ t)) ?_
  rw [← b4]; exact e₂.φ.φ.symm_apply_apply _

include ht in
/-- The points of the surface of `X` which lie over the part `S₀` lie over the corresponding parts of the buildings near `Ψ(x₀)`. -/
theorem eventually_over {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) (hd : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x₀.1)) {S₀ : Set (X.glued x₀ hx₀).dom.S} (hS₀ : (X.glued x₀ hx₀).data.IsPart S₀ 0 0) :
    ∀ᶠ q in 𝓝 U.X.center, ∀ (hq : q ∈ U.X.O) (hf : C.f q ∈ X.O) (e : Building.Iso (U.X.glued q hq) (X.glued (C.f q) hf)), C.Over hq hf e →
      (X.pr (C.f q) y ∈ e.φ.φ '' {ζ | ζ.1 ∈ U.idx S₀} ↔ X.pr x₀ y ∈ S₀) := by
  obtain ⟨θ, V, K₀, v1, v2, v3, v4, v5⟩ := C.exists_coreLift (C' := {y}) ⟨isCompact_singleton, fun x hx => (mem_singleton_iff.1 hx) ▸ hy⟩ fun x hx => (mem_singleton_iff.1 hx) ▸ hd
  obtain ⟨a1, a2, -, -⟩ := v5 _ v2 y rfl
  have h1 : Tendsto (fun b : C.Par => θ b y) (𝓝 C.b₀) (𝓝 (θ C.b₀ y)) := by
    have b1 : Tendsto (fun z : C.Par × (NodedSurface.sigma X.Y).S => θ z.1 z.2) (𝓝 (C.b₀, y)) (𝓝 (θ C.b₀ y)) := a1.continuousAt
    exact b1.comp ((Continuous.prodMk_left y).tendsto C.b₀)
  have h2 : ∀ᶠ w : (NodedSurface.sigma U.X.Y).S in 𝓝 (θ C.b₀ y), w.1 = (θ C.b₀ y).1 := (isOpen_sigma_fst_preimage {(θ C.b₀ y).1}).mem_nhds rfl
  filter_upwards [C.tendsto_parAt.eventually ((h1.eventually h2).and (v1.mem_nhds v2))] with q ⟨h3, h4⟩ hq hf e he
  obtain ⟨-, b1⟩ := he.of_lift (v5 _ h4 y rfl).2.1
  refine (Iff.of_eq (congrArg (· ∈ _) b1.symm)).trans ((Function.Injective.mem_set_image e.φ.φ.injective).trans ?_)
  rw [← C.apply_of_liftAt a2]
  refine Iff.trans ?_ ((U.mem_iff hS₀ ht (θ C.b₀ y)).symm.trans (Iff.of_eq (congrArg (· ∈ S₀) (ptAt_symm_eq U.Φ _).symm)))
  exact Iff.of_eq (congrArg (· ∈ U.idx S₀) h3)

/-- **The parts `b_i ⊔ c` of a building near `Ψ(x₀)`** lie over the components of a part `b_{i₀} ⊔ c` of `Ψ(x₀)`. -/
theorem exists_image_withSphere (h₀ : (X.glued x₀ hx₀).IsMarked) {q : U.X.Sp 0} {hq : q ∈ U.X.O} (ha : SameAreas (U.X.𝓕.agrees_parO q) H U.X.B.u (U.X.glued q hq).data.u) {β : Building H 3 (δ.δ 0).δ} (e : Building.Iso (U.X.glued q hq) β) (h : β.IsMarked) {i : β.dom.PieceIdx} (hi : i ≠ sphereIdx h) :
    ∃ i₀, i₀ ≠ sphereIdx h₀ ∧ e.φ.φ '' {ζ | ζ.1 ∈ U.idx (withSphere h₀ i₀)} = withSphere h i := by
  have hs := (NodedSurface.pieceOf_sigma (Y := U.X.Y))
  have hs' : ∀ ζ ζ' : (U.X.glued q hq).dom.S, (U.X.glued q hq).dom.pieceOf ζ = (U.X.glued q hq).dom.pieceOf ζ' ↔ ζ.1 = ζ'.1 := fun ζ ζ' => NodedSurface.pieceOf_sigma ζ ζ'
  have he : ∀ ζ ζ', β.dom.pieceOf (e.φ.φ ζ) = β.dom.pieceOf (e.φ.φ ζ') ↔ ζ.1 = ζ'.1 := fun ζ ζ' => (Building.pieceOf_iso e.φ ζ ζ').trans (hs' ζ ζ')
  have hr : ∀ y y', (X.glued x₀ hx₀).dom.pieceOf ((readIso U.Φ).φ.φ y) = (X.glued x₀ hx₀).dom.pieceOf ((readIso U.Φ).φ.φ y') ↔ y.1 = y'.1 := fun y y' => (Building.pieceOf_iso (readIso U.Φ).φ y y').trans (hs y y')
  -- a marked point
  obtain ⟨m, hm⟩ := h₀.nonempty_mark
  obtain ⟨m, rfl⟩ := (readIso U.Φ).φ.φ.surjective m
  have hm' : m ∈ U.X.B.sphereMark := by
    have h1 := (readIso U.Φ).sphereMark
    rw [← h1] at hm
    exact (Function.Injective.mem_set_image (readIso U.Φ).φ.φ.injective).1 hm
  have hmq : e.φ.φ (U.X.pr q m) ∈ β.data.sphereMark := by
    rw [← e.sphereMark]; exact mem_image_of_mem _ ((sphereMark_glued hq ha).superset ⟨m, hm', rfl⟩)
  have b1 := Building.pieceOf_eq_sphereIdx h hmq
  have b2 := Building.pieceOf_eq_sphereIdx h₀ hm
  -- a point of the part `i`
  obtain ⟨ξ, rfl⟩ := β.exists_pieceOf i
  obtain ⟨ζ, rfl⟩ := e.φ.φ.surjective ξ
  obtain ⟨y, -, rfl⟩ := U.X.exists_pr q ζ
  have hne : y.1 ≠ m.1 := fun h1 => hi (((he (U.X.pr q y) (U.X.pr q m)).2 h1).trans b1)
  refine ⟨(X.glued x₀ hx₀).dom.pieceOf ((readIso U.Φ).φ.φ y), fun h1 => hne ((hr y m).1 (h1.trans b2.symm)), ?_⟩
  ext ξ
  obtain ⟨ζ, rfl⟩ := e.φ.φ.surjective ξ
  obtain ⟨z, -, rfl⟩ := U.X.exists_pr q ζ
  refine (Function.Injective.mem_set_image e.φ.φ.injective).trans ?_
  have c1 : (U.X.pr q z).1 ∈ U.idx (withSphere h₀ ((X.glued x₀ hx₀).dom.pieceOf ((readIso U.Φ).φ.φ y))) ↔ z.1 = y.1 ∨ z.1 = m.1 := by
    constructor
    · rintro ⟨w, h1, h2 | h2⟩
      · exact Or.inl (h1.symm.trans ((hr w y).1 h2))
      · exact Or.inr (h1.symm.trans ((hr w m).1 (Eq.trans h2 b2.symm)))
    · rintro (h1 | h1)
      · exact ⟨z, rfl, Or.inl ((hr z y).2 h1)⟩
      · exact ⟨z, rfl, Or.inr (((hr z m).2 h1).trans b2)⟩
  refine c1.trans ⟨?_, ?_⟩
  · rintro (h1 | h1)
    · exact Or.inl ((he (U.X.pr q z) (U.X.pr q y)).2 h1)
    · exact Or.inr (((he (U.X.pr q z) (U.X.pr q m)).2 h1).trans b1)
  · rintro (h1 | h1)
    · exact Or.inl ((he (U.X.pr q z) (U.X.pr q y)).1 h1)
    · exact Or.inr ((he (U.X.pr q z) (U.X.pr q m)).1 (Eq.trans h1 b1.symm))

/-- Finitely many points which meet all components decide which points lie over an open and closed set. -/
theorem over_of_points {F : Set (NodedSurface.sigma X.Y).S} (hF : ∀ y, ∃ s ∈ F, s ∈ connectedComponent y) {x : X.Sp 0} (hd : ∀ s ∈ F, s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1)) {S : Set (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar x.1) (X.𝓕.agrees_parO x)).S} (hS : IsClopen S)
    {W : Set (NodedSurface.sigma X.Y).S} (hW : IsClopen W) (h : ∀ s ∈ F, X.pr x s ∈ S ↔ s ∈ W) : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1), X.pr x y ∈ S ↔ y ∈ W := by
  obtain ⟨A, hA, hA'⟩ := exists_clopen_lift (X.𝓕.agrees_parO x) hS
  have h4 : A = W := by
    ext y
    obtain ⟨s, hs, hsy⟩ := hF y
    have b1 : ∀ {B : Set (NodedSurface.sigma X.Y).S}, IsClopen B → (y ∈ B ↔ s ∈ B) := fun hB => ⟨fun h => hB.connectedComponent_subset h hsy, fun h => hB.connectedComponent_subset h (connectedComponent_eq hsy ▸ mem_connectedComponent)⟩
    exact (b1 hA).trans (((hA' s (hd s hs)).symm.trans (h s hs)).trans (b1 hW).symm)
  exact fun y hy => h4 ▸ hA' y hy

/-- **All parts `b_i ⊔ c` of all buildings near `Ψ(x₀)`.** Let `Ψ(x₀)` have a marked sphere and one floor, and let every part `b_i ⊔ c` of `Ψ(x₀)` be near a part `P_j` and lie over it. Then every building near `Ψ(x₀)` is isomorphic to a member `Ψ(x)`, `x` near `x₀`, with the same property. -/
theorem exists_nhds_near {ι : Type} [Finite ι] (c : ι → PartChart Φ) (hcU : ∀ j, IsOpen (c j).U) (hdom : ∀ j, ∀ r ∈ (c j).U, ∀ k, ∀ z ∈ (c j).𝒩.C () k, z ∈ MultiDisks.dom (c j).Xc.𝓕.𝔅.𝒟 (gluePar r.1))
    (hx₀ : x₀ ∈ X.O) (hdom' : ∀ j k, ∀ s ∈ (c j).𝒩.V () k, s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x₀.1)) (h₀ : (X.glued x₀ hx₀).IsMarked) (ht₀ : (X.glued x₀ hx₀).data.top = 0)
    {F : Set (NodedSurface.sigma X.Y).S} (hF : F.Finite) (hF' : ∀ s ∈ F, s ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) (hF2 : ∀ y, ∃ s ∈ F, s ∈ connectedComponent y) (hFd : ∀ᶠ x in 𝓝 x₀, ∀ s ∈ F, s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1))
    {G : ι → Prop} (hG : ∀ i, i ≠ sphereIdx h₀ → ∃ j, G j ∧ (∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x₀.1), X.pr x₀ y ∈ withSphere h₀ i ↔ y ∈ partSet Φ (c j).P) ∧ (c j).Near hx₀ (isPart_withSphere h₀ ht₀ i)) {W : Set (X.Sp 0)} (hW : W ∈ 𝓝 x₀) :
    ∃ N : Set (BldSpace δ), IsOpen N ∧ buildingClass δ (X.glued x₀ hx₀) ∈ N ∧ ∀ γ : Building H 3 (δ.δ 0).δ, buildingClass δ γ ∈ N → ∃ x ∈ W, ∃ hx : x ∈ X.O, Nonempty (Building.Iso γ (X.glued x hx)) ∧
      ∀ (h : (X.glued x hx).IsMarked) (ht : (X.glued x hx).data.top = 0) (i), i ≠ sphereIdx h → ∃ j, G j ∧ (∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1), X.pr x y ∈ withSphere h i ↔ y ∈ partSet Φ (c j).P) ∧ (c j).Near hx (isPart_withSphere h ht i) := by
  have hpl : (X.glued x₀ hx₀).IsPlain := ⟨ht₀, h₀.not_isTrivialCyl le_rfl (δ.δ 0).pos ht₀⟩
  obtain ⟨U⟩ := nonempty_compCharts hpl
  obtain ⟨C⟩ := Change.nonempty (X := U.X) hx₀ U.Φ.symm
  have : Finite (X.glued x₀ hx₀).dom.PieceIdx := inferInstance
  choose J hJ1 hJ2 hJ3 using fun i : {i // i ≠ sphereIdx h₀} => hG i.1 i.2
  have e1 := eventually_all.2 fun i => (hJ3 i).eventually U C ht₀ (c (J i)) (hcU _) (hdom _) (hdom' _)
  have e2 := (eventually_all_finite hF).2 fun s hs => eventually_all.2 fun i : {i // i ≠ sphereIdx h₀} => eventually_over U C ht₀ (hF' s hs) (hFd.self_of_nhds s hs) (isPart_withSphere h₀ ht₀ i.1)
  have e3 := eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually (inter_mem hW hFd))
  obtain ⟨N, n1, n2, n3⟩ := exists_open_member U.full U.Φ (((e1.and e2).and (e3.and C.eventually_iso)).and U.area)
  refine ⟨N, n1, n2, fun γ hγ => ?_⟩
  obtain ⟨q, ⟨⟨⟨k1, k2⟩, k3, k4⟩, k5⟩, hq, ⟨g⟩⟩ := n3 γ hγ
  obtain ⟨-, -, hf, e, he⟩ := k4 hq
  refine ⟨C.f q, (k3 hq).1, hf, ⟨g.trans e⟩, fun h ht i hi => ?_⟩
  obtain ⟨i₀, hi₀, hset⟩ := exists_image_withSphere U h₀ (k5 hq) e h hi
  obtain ⟨hS, hn⟩ := k1 ⟨i₀, hi₀⟩ hq hf e he
  refine ⟨J ⟨i₀, hi₀⟩, hJ1 _, over_of_points hF2 (k3 hq).2 (isPart_withSphere h ht i).clopen (isRange_partSet Φ _).clopen fun s hs => ?_, ?_⟩
  · have h1 := k2 s hs ⟨i₀, hi₀⟩ hq hf e he
    refine (Iff.of_eq (congrArg (_ ∈ ·) hset.symm)).trans (h1.trans (hJ2 ⟨i₀, hi₀⟩ s (hFd.self_of_nhds s hs)))
  · revert hS hn
    rw [hset]
    exact fun _ hn => hn

end Open

end SFT
