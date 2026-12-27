import SFT.Building.PiecesEmbedding
import SFT.Building.StraightenSplitCyl
import SFT.Building.EndSpaces

/-!
# Holomorphic maps which are local isomorphisms where they are injective

Helper file for the removal of trivial cylinders from glued surfaces (Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7).

* `HasLocInv G p`: the map `G` has a smooth inverse near `p`.
* `IsGoodMap k κ Θ p`: `Θ` is smooth and holomorphic at `p`, and has a smooth inverse near `p` if it is injective near `p`. This property is preserved by the maps `q ↦ ψ⁻¹(m χ(q))`, `χ`, `ψ` holomorphic coordinates, for all `m`, also `m = 0`.
* **`NodedSurface.isoOfGood`**: a bijective map between closed Riemann surfaces which is good at every point and preserves the nodal pairs is an isomorphism.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

open NodedSurface

section LocInv

variable {F₁ F₂ F₃ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
  {M₁ M₂ M₃ : Type} [TopologicalSpace M₁] [ChartedSpace F₁ M₁] [TopologicalSpace M₂] [ChartedSpace F₂ M₂] [TopologicalSpace M₃] [ChartedSpace F₃ M₃]

variable (F₁ F₂) in
/-- **`G` has a smooth inverse near `p`.** -/
def HasLocInv (G : M₁ → M₂) (p : M₁) : Prop :=
  ∃ γ : M₂ → M₁, γ (G p) = p ∧ ContMDiffAt 𝓘(ℝ, F₂) 𝓘(ℝ, F₁) ∞ γ (G p) ∧ (∀ᶠ q in 𝓝 p, γ (G q) = q) ∧ ∀ᶠ x in 𝓝 (G p), G (γ x) = x

theorem HasLocInv.congr {G G' : M₁ → M₂} {p : M₁} (h : HasLocInv F₁ F₂ G p) (e : G' =ᶠ[𝓝 p] G) : HasLocInv F₁ F₂ G' p := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := h
  have e0 := e.eq_of_nhds
  refine ⟨γ, by rw [e0, h1], by rw [e0]; exact h2, ?_, ?_⟩
  · filter_upwards [h3, e] with q a b using by rw [b, a]
  · rw [e0]
    have h5 : Tendsto γ (𝓝 (G p)) (𝓝 p) := by have := h2.continuousAt.tendsto; rwa [h1] at this
    filter_upwards [h4, h5.eventually e] with x a b using by rw [b, a]

theorem HasLocInv.comp {G : M₁ → M₂} {Θ : M₂ → M₃} {p : M₁} (h : HasLocInv F₂ F₃ Θ (G p)) (hG : HasLocInv F₁ F₂ G p) (hc : ContinuousAt G p) : HasLocInv F₁ F₃ (fun q => Θ (G q)) p := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := h
  obtain ⟨γ', g1, g2, g3, g4⟩ := hG
  have h5 : Tendsto γ (𝓝 (Θ (G p))) (𝓝 (G p)) := by have := h2.continuousAt.tendsto; rwa [h1] at this
  refine ⟨fun x => γ' (γ x), by beta_reduce; rw [h1, g1], ?_, ?_, ?_⟩
  · have g2' : ContMDiffAt 𝓘(ℝ, F₂) 𝓘(ℝ, F₁) ∞ γ' (γ (Θ (G p))) := by rw [h1]; exact g2
    exact g2'.comp (Θ (G p)) h2
  · filter_upwards [g3, hc.eventually h3] with q a b using by rw [b, a]
  · filter_upwards [h4, h5.eventually g4] with x a b using by rw [b, a]

/-- Near `p` the points are the values of the inverse. -/
theorem HasLocInv.injOn_image {G : M₁ → M₂} {Θ : M₂ → M₃} {p : M₁} (hG : HasLocInv F₁ F₂ G p) {V : Set M₁} (hV : V ∈ 𝓝 p) (h : InjOn (fun q => Θ (G q)) V) : ∃ V' ∈ 𝓝 (G p), InjOn Θ V' := by
  obtain ⟨γ, g1, g2, g3, g4⟩ := hG
  have h5 : Tendsto γ (𝓝 (G p)) (𝓝 p) := by have := g2.continuousAt.tendsto; rwa [g1] at this
  refine ⟨_, inter_mem (h5 hV) g4, fun x hx y hy e => ?_⟩
  have h6 : γ x = γ y := h hx.1 hy.1 (by beta_reduce; rw [show G (γ x) = x from hx.2, show G (γ y) = y from hy.2]; exact e)
  rw [← show G (γ x) = x from hx.2, h6, show G (γ y) = y from hy.2]

/-- A constant map is not injective near a point with a coordinate. -/
theorem HasLocInv.not_injOn_const {χ : M₁ → ℂ} {p : M₁} (hG : HasLocInv F₁ ℂ χ p) {V : Set M₁} (hV : V ∈ 𝓝 p) {R : Type} (c : R) : ¬ InjOn (fun _ : M₁ => c) V := fun h => by
  obtain ⟨γ, g1, g2, g3, g4⟩ := hG
  have h5 : Tendsto γ (𝓝 (χ p)) (𝓝 p) := by have := g2.continuousAt.tendsto; rwa [g1] at this
  have h6 : ∀ᶠ x in 𝓝 (χ p), x = χ p := by
    filter_upwards [h5 hV, g4] with x h7 h8
    rw [← h8]
    exact congrArg χ (h h7 (mem_of_mem_nhds hV) rfl)
  have h7 : ∀ᶠ x in 𝓝[≠] (χ p), False := by
    filter_upwards [h6.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x a b using b a
  exact h7.exists.elim fun _ h => h

end LocInv

section Good

variable {M N : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] [TopologicalSpace N] [ChartedSpace E2 N] [IsManifold 𝓘(ℝ, E2) ∞ N]

/-- **`Θ` is smooth and holomorphic at `p`, and a local isomorphism if it is injective near `p`.** -/
structure IsGoodMap (k : AlmostComplexStructure E2 M) (κ : AlmostComplexStructure E2 N) (Θ : M → N) (p : M) : Prop where
  smooth : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ Θ p
  holo : Intertwines k κ Θ p
  inv : (∃ V ∈ 𝓝 p, InjOn Θ V) → HasLocInv E2 E2 Θ p

variable {k : AlmostComplexStructure E2 M} {κ : AlmostComplexStructure E2 N} {Θ Θ' : M → N} {p : M}

theorem IsGoodMap.congr (h : IsGoodMap k κ Θ p) (e : Θ' =ᶠ[𝓝 p] Θ) : IsGoodMap k κ Θ' p := by
  refine ⟨h.smooth.congr_of_eventuallyEq e, h.holo.congr e, fun ⟨V, hV, hi⟩ => (h.inv ⟨_, inter_mem hV e, fun x hx y hy exy => hi hx.1 hy.1 ?_⟩).congr e⟩
  rw [show Θ' x = Θ x from hx.2, show Θ' y = Θ y from hy.2, exy]

theorem isGoodMap_const (hp : ∃ χ : M → ℂ, HasLocInv E2 ℂ χ p) (c : N) : IsGoodMap k κ (fun _ => c) p := by
  obtain ⟨χ, hχ⟩ := hp
  exact ⟨contMDiffAt_const, ⟨0, hasMFDerivAt_const c p, fun v => by simp⟩, fun ⟨V, hV, h⟩ => absurd h (hχ.not_injOn_const hV c)⟩

/-- Composition with a holomorphic local isomorphism. -/
theorem IsGoodMap.comp {M' : Type} [TopologicalSpace M'] [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) ∞ M'] {k' : AlmostComplexStructure E2 M'} {G : M' → M} {p : M'} (h : IsGoodMap k κ Θ (G p)) (h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ G p)
    (h2 : Intertwines k' k G p) (h3 : HasLocInv E2 E2 G p) : IsGoodMap k' κ (fun q => Θ (G q)) p :=
  ⟨h.smooth.comp p h1, Intertwines.comp h.holo h2, fun ⟨_, hV, hi⟩ => (h.inv (h3.injOn_image hV hi)).comp h3 h1.continuousAt⟩

end Good

/-! ## Coordinates -/

section Chart

variable {X : NodedSurface} {φ ψ : OpenPartialHomeomorph X.S ℂ} {x y p : X.S}

theorem NodedSurface.IsHolChart.hasLocInv (h : X.IsHolChart φ x) (hp : p ∈ φ.source) : HasLocInv E2 ℂ φ p :=
  ⟨φ.symm, φ.left_inv hp, h.smooth_symm _ (φ.map_source hp), by filter_upwards [φ.open_source.mem_nhds hp] with q hq using φ.left_inv hq,
    by filter_upwards [φ.open_target.mem_nhds (φ.map_source hp)] with w hw using φ.right_inv hw⟩

/-- **The maps `q ↦ Θ(ψ⁻¹(m φ(q)))`.** -/
theorem IsGoodMap.comp_chart {N : Type} [TopologicalSpace N] [ChartedSpace E2 N] [IsManifold 𝓘(ℝ, E2) ∞ N] {κ : AlmostComplexStructure E2 N} {Θ : X.S → N} (hφ : X.IsHolChart φ x) (hψ : X.IsHolChart ψ y) (hp : p ∈ φ.source) (ht : ψ.target = univ)
    (m : ℂ) (h : IsGoodMap X.j κ Θ (ψ.symm (m * φ p))) : IsGoodMap X.j κ (fun q => Θ (ψ.symm (m * φ q))) p := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [zero_mul]
    exact isGoodMap_const ⟨φ, hφ.hasLocInv hp⟩ _
  have hψs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ ψ.symm (m * φ p) := hψ.smooth_symm _ (ht ▸ mem_univ _)
  have hms : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => m * z) (φ p) := (contDiffAt_const.mul contDiffAt_id).contMDiffAt
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun q => m * φ q) p := ContMDiffAt.comp (g := fun z : ℂ => m * z) p hms (hφ.smooth p hp)
  have hh : HolFun X.j φ p := ⟨mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ p, (hφ.2.2 p hp).1.hasMFDerivAt, (hφ.2.2 p hp).2⟩
  have hi : HasLocInv ℂ ℂ (fun z : ℂ => m * z) (φ p) :=
    ⟨fun z => m⁻¹ * z, by field_simp, (contDiffAt_const.mul contDiffAt_id).contMDiffAt, Eventually.of_forall fun q => by field_simp, Eventually.of_forall fun q => by field_simp⟩
  have hj : HasLocInv ℂ E2 ψ.symm (m * φ p) := by
    have ht' : ∀ w, w ∈ ψ.target := fun w => ht ▸ mem_univ w
    have hs := ψ.map_target (ht' (m * φ p))
    refine ⟨ψ, ψ.right_inv (ht' _), hψ.smooth _ hs, Eventually.of_forall fun w => ψ.right_inv (ht' w), ?_⟩
    filter_upwards [ψ.open_source.mem_nhds hs] with q hq using ψ.left_inv hq
  have h2 : HasLocInv E2 ℂ (fun q => m * φ q) p := HasLocInv.comp (Θ := fun z : ℂ => m * z) hi (hφ.hasLocInv hp) (hφ.smooth p hp).continuousAt
  have h3 : HasLocInv E2 E2 (fun q => ψ.symm (m * φ q)) p := HasLocInv.comp (G := fun q => m * φ q) hj h2 h1.continuousAt
  exact h.comp (G := fun q => ψ.symm (m * φ q)) (hψs.comp p h1) ((hh.comp (g := fun z => m * z) (by fun_prop)).intertwines_symm hψ (fun z hz => (hψ.smooth_symm z hz).contMDiffWithinAt) (ht ▸ mem_univ _)) h3

end Chart

/-! ## Bijective good maps -/

/-- **A bijective map which is good at every point is an isomorphism.** -/
def NodedSurface.isoOfGood {X X' : NodedSurface} (e : X.S ≃ X'.S) (h : ∀ p, IsGoodMap X.j X'.j e p) (hn : Sym2.map e '' X.nodes = X'.nodes) : NodedSurface.Iso X X' where
  φ :=
    { toEquiv := e
      contMDiff_toFun := fun p => (h p).smooth
      contMDiff_invFun := fun x => by
        obtain ⟨p, rfl⟩ := e.surjective x
        obtain ⟨γ, -, h2, -, h4⟩ := (h p).inv ⟨univ, univ_mem, e.injective.injOn⟩
        exact h2.congr_of_eventuallyEq (h4.mono fun x hx => (e.symm_apply_eq).2 hx.symm) }
  holo p := by
    obtain ⟨T, h1, h2⟩ := (h p).holo
    have h3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e p = T := h1.mfderiv
    ext1 v
    change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e p : E2 →L[ℝ] E2) (X.j.J p v) = X'.j.J (e p) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e p : E2 →L[ℝ] E2) v)
    rw [h3]; exact h2 v
  nodes := hn

@[simp] theorem NodedSurface.isoOfGood_apply {X X' : NodedSurface} (e : X.S ≃ X'.S) (h : ∀ p, IsGoodMap X.j X'.j e p) (hn : Sym2.map e '' X.nodes = X'.nodes) (p : X.S) : (NodedSurface.isoOfGood e h hn).φ p = e p := rfl

/-- **An injective good map between noded surfaces is a holomorphic open embedding.** -/
theorem NodedSurface.isEmb_of_good {X X' : NodedSurface} {f : X.S → X'.S} (hf : Injective f) (h : ∀ p, IsGoodMap X.j X'.j f p) : NodedSurface.IsEmb (X := X') (Y := X) f where
  emb := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun p => (h p).smooth.continuousAt) hf (isOpenMap_iff_nhds_le.2 fun p => ?_)
    obtain ⟨γ, h1, h2, -, h4⟩ := (h p).inv ⟨univ, univ_mem, hf.injOn⟩
    intro A hA
    have h5 : ∀ᶠ x in 𝓝 (f p), γ x ∈ f ⁻¹' A := h2.continuousAt.eventually (by rw [h1]; exact hA)
    filter_upwards [h4, h5] with x a b using by rw [← a]; exact b
  smooth p := (h p).smooth
  inv p := by
    classical
    obtain ⟨γ, -, h2, -, h4⟩ := (h p).inv ⟨univ, univ_mem, hf.injOn⟩
    have : Nonempty X.S := ⟨p⟩
    exact ⟨invFun f, leftInverse_invFun hf, h2.congr_of_eventuallyEq (h4.mono fun x hx => hf (by rw [invFun_eq ⟨_, hx⟩, hx]))⟩
  holo p v := by
    obtain ⟨T, h1, h2⟩ := (h p).holo
    have h3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f p = T := h1.mfderiv
    change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f p : E2 →L[ℝ] E2) (X.j.J p v) = X'.j.J (f p) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f p : E2 →L[ℝ] E2) v)
    rw [h3]; exact h2 v

end SFT
