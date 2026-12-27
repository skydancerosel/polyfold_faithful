import SFT.Perturbation.DecompositionCoherent
import SFT.Perturbation.DecompositionTransport
import SFT.Building.IndexGlueNear
import GWMemoir.General.GluedDegeneration

/-!
# Transitions near the centre in the forward direction

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 13 and 18; blueprint for the consistent perturbations, D1.7.

Let `Ψ_p : Ψ(p) → Ψ'(f(p))` be the isomorphisms over the transition from a family `A` to a chart `X'`, with `Ψ_p = Φ₀` at the centre. `FamChange.exists_near` controls the points `Ψ_p⁻¹([t])`, `t` in a compact part of the core of `X'`. Here the points `Ψ_p([s])` are controlled.

* `tendsto_gluePar`: the gluing parameters depend continuously on the parameters of the family.
* **`FamChange.exists_forward_at`**, **`FamChange.exists_forward`**: if `T` is a compact part of the core of `A` and `W` is an open set of the surface of `X'` such that every `Φ₀([s])`, `s ∈ T`, is a point `[t]` with `t ∈ W`, then for `p` near the centre and `s ∈ T` one has `Ψ_p([s]) = [t]` with `t ∈ W`.
  The proof: a small connected neighbourhood of `s` is mapped to a connected set, which contains the point `t₀` and does not meet the image of a small circle around `t₀`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (glLength glTwist IsCutoff expProfile)

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

attribute [local instance] marksFintype

/-! ## 1. The gluing parameters -/

/-- The gluing parameters are continuous at the points of the domain. -/
theorem tendsto_gluePar {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {x₀ : (GSp δ hB N) 0} (h : x₀ ∈ glueDom hB) (c : I) :
    Tendsto (fun x : (GSp δ hB N) 0 => gluePar x c) (𝓝 x₀) (𝓝 (gluePar x₀ c)) := by
  have hg : GlueReg x₀ := .of_mem h
  refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun e => ?_)
  obtain ⟨y, rfl⟩ := exists_nodeOf e
  change Tendsto (fun x : (GSp δ hB N) 0 => (gluePar x c).at' y) _ (𝓝 ((gluePar x₀ c).at' y))
  have h3 : ContinuousAt (fun x : (GSp δ hB N) 0 => glPar x s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩)) x₀ := (contDiffAt_glPar hB 0 (x := x₀) hg.mem _).continuousAt
  refine (contDiff_gluingConst.continuous.continuousAt.comp h3).congr ?_ |>.tendsto
  filter_upwards [hg.eventually] with z a using (a.at_eq c y).symm

/-- **A neighbourhood on which nothing is removed or identified**, for all gluing parameters near the given ones. -/
theorem exists_nbhd_proj {I : Type} [Finite I] {Y : I → NodalSurface 0} (𝒟 : MultiDisks Y) {a : MultiPar Y} {p : (NodedSurface.sigma Y).S} (hp : p ∈ 𝒟.dom a) (hn : p ∉ (NodedSurface.sigma Y).nodalPts) :
    ∃ V : Set (NodedSurface.sigma Y).S, IsOpen V ∧ p ∈ V ∧ (∀ q ∈ V, q ∉ (NodedSurface.sigma Y).nodalPts) ∧ (∀ᶠ c' in 𝓝 (a p.1), ∀ a' : MultiPar Y, a' p.1 = c' → V ⊆ 𝒟.dom a') ∧
      ∀ (a' : MultiPar Y) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c)), V ⊆ 𝒟.dom a' → InjOn (𝒟.proj a' hk) V := by
  obtain ⟨c, p⟩ := p
  obtain ⟨V, h1, h2, h3, h4, h5⟩ := GWMemoir.General.exists_nbhd (𝒟 := 𝒟 c) (c := a c) hp fun h => hn (mem_nodalPts_sigma.2 h)
  refine ⟨Sigma.mk c '' V, (IsOpenEmbedding.sigmaMk (σ := fun c => (Y c).S) (i := c)).isOpenMap _ h2, mem_image_of_mem _ (mem_of_mem_nhds h1), ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩ h
    exact h4 q hq (mem_nodalPts_sigma.1 h)
  · filter_upwards [h3] with c' hc' a' ha'
    rintro _ ⟨q, hq, rfl⟩
    change q ∈ (𝒟 c).dom (a' c)
    have ha : a' c = c' := ha'
    rw [ha]; exact hc' hq
  · rintro a' k hk hV _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ h
    have h6 : (𝒟 c).proj (a' c) q = (𝒟 c).proj (a' c) q' := sigma_mk_injective (β := fun c => (𝒟 c).Glued (a' c)) h
    exact congrArg (Sigma.mk c) (h5 (a' c) (fun r hr => hV (mem_image_of_mem _ hr)) hq hq' h6)

/-- An isomorphism maps the punctures to the punctures. -/
theorem _root_.SFT.Building.Iso.mem_punct {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) (x : α.dom.S) : f.φ.φ x ∈ β.data.punct ↔ x ∈ α.data.punct :=
  ((f.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt).mem_punct x).symm

/-! ## 2. The points near a point -/

variable {A : CenterFam δ} {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (A.glued A.center A.center_mem) (X'.glued p₀' hp')}

/-- Nothing is removed at the centre. -/
theorem CenterFam.mem_dom_center (y : (NodedSurface.sigma A.Y).S) : y ∈ MultiDisks.dom A.𝓕.𝔅.𝒟 (gluePar A.center.1) := fun x hx => absurd (by rw [CenterFam.gluePar_center_zero]; rfl) hx

/-- **Coordinate discs in a neighbourhood**: a connected open set `B` with compact closure `B ∪ S`, `S` compact and `x ∉ S`. -/
theorem exists_ball_nhds {X : NodedSurface} (x : X.S) {W : Set X.S} (hW : W ∈ 𝓝 x) : ∃ B S : Set X.S, IsOpen B ∧ x ∈ B ∧ IsPreconnected B ∧ IsCompact (B ∪ S) ∧ IsCompact S ∧ x ∉ S ∧ B ∪ S ⊆ W := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  have h0 : φ.symm 0 = x := by rw [← hφ.2.1]; exact φ.left_inv hφ.1
  have h1 : (0 : ℂ) ∈ φ.target := hφ.2.1 ▸ φ.map_source hφ.1
  have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ φ.target ∧ φ.symm w ∈ W := (φ.open_target.eventually_mem h1).and ((φ.continuousAt_symm h1).eventually (by rw [h0]; exact hW))
  obtain ⟨ε, hε, h3⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h2
  have hs : closedBall (0 : ℂ) ε ⊆ φ.target := fun w hw => (h3 hw).1
  have hc := φ.continuousOn_symm.mono hs
  refine ⟨φ.symm '' ball 0 ε, φ.symm '' sphere 0 ε, φ.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans hs), ⟨0, mem_ball_self hε, h0⟩,
    (convex_ball (0 : ℂ) ε).isPreconnected.image _ (hc.mono ball_subset_closedBall), ?_, (isCompact_sphere _ _).image_of_continuousOn (hc.mono sphere_subset_closedBall), ?_, ?_⟩
  · rw [← image_union, ball_union_sphere]; exact (isCompact_closedBall _ _).image_of_continuousOn hc
  · rintro ⟨w, hw, h4⟩
    have h5 := φ.symm.injOn (hs (sphere_subset_closedBall hw)) h1 (h4.trans h0.symm)
    rw [h5, mem_sphere, dist_self] at hw
    exact hε.ne hw
  · rw [← image_union, ball_union_sphere]
    rintro _ ⟨w, hw, rfl⟩
    exact (h3 hw).2

/-- **The points `Ψ_p([s])` for `s` near `s₀`**: they are points `[t]` with `t` in a given neighbourhood of `t₀`, `Φ₀([s₀]) = [t₀]`. -/
theorem FamChange.exists_forward_at (C : FamChange A X' hp' Φ₀) {s₀ : (NodedSurface.sigma A.Y).S} (hs₀ : s₀ ∉ A.B.punct ∪ (NodedSurface.sigma A.Y).nodalPts) {W : Set (NodedSurface.sigma X'.Y).S} (hW : IsOpen W)
    (hsub : ∃ t ∈ W, t ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1) ∧ Φ₀.φ.φ (A.pr A.center s₀) = X'.pr p₀' t) :
    ∃ N ∈ 𝓝 s₀, ∀ᶠ p in 𝓝 A.center, ∀ (hp : p ∈ A.O) (hq : C.f p ∈ X'.O) (Ψ : Building.Iso (A.glued p hp) (X'.glued (C.f p) hq)), C.Over hp hq Ψ →
      ∀ s ∈ N, ∃ t ∈ W, t ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (C.f p).1) ∧ Ψ.φ.φ (A.pr p s) = X'.pr (C.f p) t := by
  -- the point `t₀`
  obtain ⟨t₀, htW, ht₀, ht₀'⟩ := hsub
  have ht₀' : X'.pr p₀' t₀ = Φ₀.φ.φ (A.pr A.center s₀) := ht₀'.symm
  have h1 : t₀ ∉ X'.B.punct := fun h => hs₀ (Or.inl (by
    have h2 : X'.pr p₀' t₀ ∈ (X'.glued p₀' hp').data.punct := (glueBuilding_mem_punct (mem_glueDom hp') ht₀).2 h
    rw [ht₀'] at h2
    have h3 : A.pr A.center s₀ ∈ (A.glued A.center A.center_mem).data.punct := (Φ₀.mem_punct _).1 h2
    exact (glueBuilding_mem_punct A.center_dom (CenterFam.mem_dom_center s₀)).1 h3))
  have h2 : t₀ ∉ (NodedSurface.sigma X'.Y).nodalPts := fun h => hs₀ (Or.inr (by
    have h3 : X'.pr p₀' t₀ ∈ (X'.glued p₀' hp').dom.nodalPts := (MultiDisks.mem_nodalPts_glued _).2 ⟨t₀, h, (MultiDisks.nodal_mem_dom_iff h).1 ht₀, rfl⟩
    rw [ht₀'] at h3
    have h4 : A.pr A.center s₀ ∈ (A.glued A.center A.center_mem).dom.nodalPts := (Φ₀.nodal_iff _).1 h3
    obtain ⟨z, a, -, b⟩ := (MultiDisks.mem_nodalPts_glued _).1 h4
    exact CenterFam.pr_center_injective (A := A) b ▸ a))
  -- neighbourhoods without identifications
  obtain ⟨V, v1, v2, v3, v4, v5⟩ := exists_nbhd_proj A.𝓕.𝔅.𝒟 (CenterFam.mem_dom_center s₀) fun h => hs₀ (Or.inr h)
  obtain ⟨V', w1, w2, w3, w4, w5⟩ := exists_nbhd_proj X'.𝓕.𝔅.𝒟 ht₀ h2
  have hd : V' ⊆ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1) := w4.self_of_nhds _ rfl
  have hΦ : ∀ᶠ t in 𝓝 t₀, Φ₀.φ.symm.φ (X'.pr p₀' t) ∈ A.pr A.center '' V := by
    have a1 : IsOpen (A.pr A.center '' V) := MultiDisks.isOpen_image _ v1 fun y _ => CenterFam.mem_dom_center y
    have a2 : ContinuousAt (X'.pr p₀') t₀ := MultiDisks.continuousAt_proj _ ht₀
    have a3 : ContinuousAt (fun t => Φ₀.φ.symm.φ (X'.pr p₀' t)) t₀ := ContinuousAt.comp (g := Φ₀.φ.symm.φ) (f := X'.pr p₀') Φ₀.φ.symm.φ.continuous.continuousAt a2
    refine a3.eventually (a1.mem_nhds ?_)
    change Φ₀.φ.symm.φ (X'.pr p₀' t₀) ∈ _
    rw [ht₀', show Φ₀.φ.symm.φ (Φ₀.φ.φ (A.pr A.center s₀)) = A.pr A.center s₀ from Φ₀.φ.symm_φ_apply _]
    exact mem_image_of_mem _ v2
  -- the disc around `t₀` and its circle
  have hP : IsOpen (X'.B.punct)ᶜ := X'.hB.finite_punct.isClosed.isOpen_compl
  obtain ⟨B, S, b1, b2, b3, b4, b5, b6, b7⟩ := exists_ball_nhds t₀ (inter_mem (inter_mem (hW.mem_nhds htW) (w1.mem_nhds w2)) (inter_mem hΦ (hP.mem_nhds h1)))
  have hSV : S ⊆ V' := fun t ht => (b7 (Or.inr ht)).1.2
  have hSc : Core X' S := ⟨b5, fun t ht h => h.elim (b7 (Or.inr ht)).2.2 (w3 t (hSV ht))⟩
  -- the points over the circle
  set R : Set (NodedSurface.sigma A.Y).S := {s | Φ₀.φ.φ (A.pr A.center s) ∈ X'.pr p₀' '' S} with hR
  have hRc : IsClosed R := by
    have a1 : IsCompact (X'.pr p₀' '' S) := b5.image_of_continuousOn fun t ht => (MultiDisks.continuousAt_proj _ (hd (hSV ht))).continuousWithinAt
    have a2 : Continuous (A.pr A.center) := continuous_iff_continuousAt.2 fun y => MultiDisks.continuousAt_proj _ (CenterFam.mem_dom_center y)
    exact a1.isClosed.preimage (Φ₀.φ.φ.continuous.comp a2)
  have hsR : s₀ ∉ R := by
    rintro ⟨t, ht, h⟩
    have := w5 _ (X'.𝓕.agrees_parO p₀') hd (hSV ht) w2 (h.trans ht₀'.symm)
    exact b6 (this ▸ ht)
  obtain ⟨N, T, n1, n2, n3, n4, -, -, n7⟩ := exists_ball_nhds s₀ (inter_mem (v1.mem_nhds v2) (hRc.isOpen_compl.mem_nhds hsR))
  -- the circle and the point `t₀`
  obtain ⟨C₁, -, c2, c3⟩ := C.exists_near (C' := S) (G := V ∩ (N ∪ T)ᶜ) hSc (fun t ht => hd (hSV ht)) (v1.inter n4.isClosed.isOpen_compl) fun t ht y₀ h => by
    have a1 : A.pr A.center y₀ ∈ A.pr A.center '' V := by
      have : Φ₀.φ.symm.φ (X'.pr p₀' t) ∈ A.pr A.center '' V := (b7 (Or.inr ht)).2.1
      rw [← h] at this
      rwa [show Φ₀.φ.symm.φ (Φ₀.φ.φ (A.pr A.center y₀)) = A.pr A.center y₀ from Φ₀.φ.symm_φ_apply _] at this
    obtain ⟨y, hy, hy'⟩ := a1
    refine ⟨CenterFam.pr_center_injective (A := A) hy' ▸ hy, fun h3 => (n7 h3).2 ⟨t, ht, h.symm⟩⟩
  obtain ⟨C₂, -, d2, d3⟩ := C.exists_near (C' := {t₀}) (G := N) ⟨isCompact_singleton, fun t ht => by rw [mem_singleton_iff.1 ht]; exact fun h => h.elim h1 h2⟩ (fun t ht => by rw [mem_singleton_iff.1 ht]; exact ht₀) n1 fun t ht y₀ h => by
    rw [mem_singleton_iff.1 ht, ht₀'] at h
    exact CenterFam.pr_center_injective (A := A) (Φ₀.φ.φ.injective h) ▸ n2
  refine ⟨N, n1.mem_nhds n2, ?_⟩
  have e1 : ∀ᶠ p : A.Sp 0 in 𝓝 A.center, V ⊆ MultiDisks.dom A.𝓕.𝔅.𝒟 (gluePar p.1) :=
    (((tendsto_gluePar A.center_dom s₀.1).comp (continuous_fst.tendsto A.center)).eventually v4).mono fun p h => h _ rfl
  have e2 : ∀ᶠ p : A.Sp 0 in 𝓝 A.center, p ∈ A.O → V' ⊆ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (C.f p).1) := by
    have h3 : ∀ᶠ q : X'.Sp 0 in 𝓝 p₀', V' ⊆ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar q.1) :=
      (((tendsto_gluePar (mem_glueDom hp') t₀.1).comp (continuous_fst.tendsto p₀')).eventually w4).mono fun p h => h _ rfl
    exact eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually h3)
  filter_upwards [c3, d3, e1, e2] with p f1 f2 f3 f4 hp hq Ψ hΨ
  have f4 := f4 hp
  have hBV : B ∪ S ⊆ V' := fun t ht => (b7 ht).1.2
  have hNV : N ⊆ V := fun s hs => (n7 (Or.inl hs)).1
  have g1 : IsPreconnected ((fun s => Ψ.φ.φ (A.pr p s)) '' N) := n3.image _ fun s hs =>
    (ContinuousAt.comp (g := Ψ.φ.φ) (f := A.pr p) Ψ.φ.φ.continuous.continuousAt (MultiDisks.continuousAt_proj _ (f3 (hNV hs)))).continuousWithinAt
  have g2 : IsOpen (X'.pr (C.f p) '' B) := MultiDisks.isOpen_image _ b1 fun t ht => f4 (hBV (Or.inl ht))
  have g3 : IsClosed (X'.pr (C.f p) '' (B ∪ S)) := (b4.image_of_continuousOn fun t ht => (MultiDisks.continuousAt_proj _ (f4 (hBV ht))).continuousWithinAt).isClosed
  have g4 : (fun s => Ψ.φ.φ (A.pr p s)) '' N ⊆ X'.pr (C.f p) '' B := by
    refine g1.subset_of_closure_inter_subset g2 ?_ ?_
    · obtain ⟨y₁, hy₁, h⟩ := f2 hp hq Ψ hΨ t₀ rfl
      refine ⟨X'.pr (C.f p) t₀, ⟨y₁, d2 hy₁, ?_⟩, mem_image_of_mem _ b2⟩
      change Ψ.φ.φ (A.pr p y₁) = _
      rw [← h]; exact Ψ.φ.φ_symm_apply _
    · rintro _ ⟨h3, s, hs, rfl⟩
      have h4 := closure_minimal (image_mono subset_union_left) g3 h3
      obtain ⟨t, ht | ht, h5⟩ := h4
      · exact ⟨t, ht, h5⟩
      · exfalso
        obtain ⟨y₁, hy₁, h⟩ := f1 hp hq Ψ hΨ t ht
        have h6 : A.pr p s = A.pr p y₁ := by rw [← h, h5]; exact (Ψ.φ.symm_φ_apply _).symm
        have h7 := v5 _ (A.𝓕.agrees_parO p) f3 (hNV hs) (c2 hy₁).1 h6
        exact (c2 hy₁).2 (h7 ▸ Or.inl hs)
  intro s hs
  obtain ⟨t, ht, h⟩ := g4 (mem_image_of_mem _ hs)
  exact ⟨t, (b7 (Or.inl ht)).1.1, f4 (hBV (Or.inl ht)), h.symm⟩

/-- **The isomorphisms over the transition on the core, in the forward direction.** -/
theorem FamChange.exists_forward (C : FamChange A X' hp' Φ₀) {T : Set (NodedSurface.sigma A.Y).S} (hT : A.Core T) {W : Set (NodedSurface.sigma X'.Y).S} (hW : IsOpen W)
    (hsub : ∀ s ∈ T, ∃ t ∈ W, t ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1) ∧ Φ₀.φ.φ (A.pr A.center s) = X'.pr p₀' t) :
    ∀ᶠ p in 𝓝 A.center, ∀ (hp : p ∈ A.O) (hq : C.f p ∈ X'.O) (Ψ : Building.Iso (A.glued p hp) (X'.glued (C.f p) hq)), C.Over hp hq Ψ →
      ∀ s ∈ T, ∃ t ∈ W, t ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (C.f p).1) ∧ Ψ.φ.φ (A.pr p s) = X'.pr (C.f p) t := by
  choose! N n1 n2 using fun s hs => C.exists_forward_at (hT.2 s hs) hW (hsub s hs)
  obtain ⟨F, f1, f2⟩ := hT.1.elim_nhds_subcover N n1
  filter_upwards [(eventually_all_finset F).2 fun s hs => n2 s (f1 s hs)] with p h hp hq Ψ hΨ s hs
  obtain ⟨s', h1, h2⟩ := mem_iUnion₂.1 (f2 hs)
  exact h s' h1 hp hq Ψ hΨ s h2

end SFT.Perturbation
