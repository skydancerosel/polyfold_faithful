import SFT.Perturbation.PieceLimitsLocal
import SFT.Perturbation.PieceLimitsFree
import SFT.Building.CutDeformation
import GWMemoir.AreaQInj

/-!
# The result of a gluing is determined up to isomorphism

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7.

* `isGoodMap_of_injOn`: a map between Riemann surfaces which is holomorphic and injective near `p` has a holomorphic inverse near `Θ(p)`.
* **`VaryGluing.exists_unique_member`**: for given pieces, coordinates and constants there is exactly one member near the centre of the family with a gluing near the identity (`CutGluing.NearId`, `exists_testPoints`).
* `IsCut.pieceEquiv`: the parameters of the pieces and the numbers at the cut pairs are linear coordinates of the parameters `(b, v')`.
* **`IsEndGluing.exists_iso`**: two noded surfaces which are glued from the same surface, at the same ends with the same coordinates and constants, and with the same nodal pairs, are isomorphic, by an isomorphism which
  carries one gluing map to the other.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

open NodedSurface

/-! ## 1. Injective holomorphic maps -/

section Injective

variable {X Y : NodedSurface}

/-- A holomorphic map into the source of a holomorphic coordinate. -/
theorem holFun_of_intertwines {Θ : X.S → Y.S} {p : X.S} {ψ : OpenPartialHomeomorph Y.S ℂ} {y : Y.S} (hψ : Y.IsHolChart ψ y) (h : Intertwines X.j Y.j Θ p) (hp : Θ p ∈ ψ.source) : HolFun X.j (fun q => ψ (Θ q)) p := by
  obtain ⟨T, h1, h2⟩ := h
  let A : E2 →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ (Θ p)
  refine ⟨A.comp T, (hψ.2.2 _ hp).1.hasMFDerivAt.comp p h1, fun v => ?_⟩
  change A (T (X.j.J p v)) = Complex.I * A (T v)
  rw [h2]
  exact (hψ.2.2 _ hp).2 _

/-- A holomorphic function read in a holomorphic coordinate. -/
theorem HolFun.differentiableAt {H : X.S → ℂ} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x) {w : ℂ} (hw : w ∈ φ.target) (h : HolFun X.j H (φ.symm w)) : DifferentiableAt ℂ (fun w => H (φ.symm w)) w := by
  obtain ⟨T, h1, h2⟩ := h
  have hs := (hφ.smooth_symm w hw).mdifferentiableAt (by simp)
  have hx := φ.map_target hw
  let A : E2 →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (φ.symm w)
  let C : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm w
  have hAC : ∀ v : ℂ, A (C v) = v := by
    have h3 := mfderiv_comp w (hφ.2.2 _ hx).1 hs
    have hev : ((φ : X.S → ℂ) ∘ (φ.symm : ℂ → X.S)) =ᶠ[𝓝 w] id := by
      filter_upwards [φ.open_target.mem_nhds hw] with ζ hζ using φ.right_inv hζ
    have h4 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((φ : X.S → ℂ) ∘ (φ.symm : ℂ → X.S)) w = ContinuousLinearMap.id ℝ ℂ := by rw [hev.mfderiv_eq, mfderiv_id]; rfl
    exact fun v => congrArg (fun L => L v) (h3.symm.trans h4)
  have hsurj : Surjective A := fun v => ⟨_, hAC v⟩
  have hinj : Injective A := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Complex.finrank_real_complex]) (f := (A : E2 →ₗ[ℝ] ℂ))).2 hsurj
  have hJ : ∀ v, A (X.j.J (φ.symm w) v) = Complex.I * A v := (hφ.2.2 _ hx).2
  have hC : ∀ v : ℂ, C (Complex.I * v) = X.j.J (φ.symm w) (C v) := fun v => hinj (by rw [hAC, hJ, hAC])
  have h3 : HasFDerivAt (𝕜 := ℝ) (fun w => H (φ.symm w)) (T.comp C) w := (h1.comp w hs.hasMFDerivAt).hasFDerivAt
  refine (hasFDerivAt_of_restrictScalars ℝ (f' := ContinuousLinearMap.toSpanSingleton ℂ (T (C 1))) h3 (ContinuousLinearMap.ext fun v => ?_)).differentiableAt
  -- `T C` is complex linear
  change v • T (C 1) = T (C v)
  have h4 : v = v.re • (1 : ℂ) + v.im • (Complex.I * 1) := by
    apply Complex.ext <;> simp
  conv_rhs => rw [h4]
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, hC, h2, smul_eq_mul, Complex.real_smul, Complex.real_smul]
  conv_lhs => rw [← Complex.re_add_im v]
  ring

/-- **A map which is holomorphic and injective near `p` is a local isomorphism.** -/
theorem isGoodMap_of_injOn {Θ : X.S → Y.S} {p : X.S} (h : ∀ᶠ q in 𝓝 p, Intertwines X.j Y.j Θ q) {V : Set X.S} (hV : V ∈ 𝓝 p) (hi : InjOn Θ V) : IsGoodMap X.j Y.j Θ p := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart p
  obtain ⟨ψ, hψ⟩ := Y.exists_isHolChart (Θ p)
  have hc : ContinuousAt Θ p := h.self_of_nhds.choose_spec.1.continuousAt
  have hφt : φ p ∈ φ.target := φ.map_source hφ.1
  have hs : Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
    have := (φ.continuousAt_symm hφt).tendsto; rwa [φ.left_inv hφ.1] at this
  set g : ℂ → ℂ := fun w => ψ (Θ (φ.symm w)) with hg
  have h1 : ∀ᶠ w in 𝓝 (φ p), DifferentiableAt ℂ g w := by
    filter_upwards [hs.eventually h, hs.eventually (hc.eventually (ψ.open_source.mem_nhds hψ.1)), φ.open_target.mem_nhds hφt] with w a1 a2 a3
    exact HolFun.differentiableAt hφ a3 (holFun_of_intertwines hψ a1 a2)
  have h2 : AnalyticAt ℂ g (φ p) := Complex.analyticAt_iff_eventually_differentiableAt.2 h1
  have h3 : deriv g (φ p) ≠ 0 := by
    refine areaQ_deriv_ne_zero h2 (S := φ.symm ⁻¹' V ∩ φ.symm ⁻¹' (Θ ⁻¹' ψ.source) ∩ φ.target) ?_ ?_
    · exact inter_mem (inter_mem (hs hV) (hs (hc (ψ.open_source.mem_nhds hψ.1)))) (φ.open_target.mem_nhds hφt)
    · rintro w ⟨⟨a1, a2⟩, a3⟩ w' ⟨⟨b1, b2⟩, b3⟩ e
      exact φ.symm.injOn a3 b3 (hi a1 b1 (ψ.injOn a2 b2 e))
  have h4 : HasLocInv ℂ ℂ g (φ p) := by
    have c1 : ContDiffAt ℂ ∞ g (φ p) := h2.contDiffAt
    have c2 : HasStrictDerivAt g (deriv g (φ p)) (φ p) := h2.hasStrictDerivAt
    have c3 : HasFDerivAt g ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ h3) : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) (φ p) := c2.hasDerivAt.hasFDerivAt_equiv h3
    let e := c1.toOpenPartialHomeomorph g c3 (by simp)
    have e1 : ⇑e = g := c1.toOpenPartialHomeomorph_coe c3 (by simp)
    have e2 : φ p ∈ e.source := c1.mem_toOpenPartialHomeomorph_source c3 (by simp)
    have e3 : g (φ p) ∈ e.target := by have := e.map_source e2; rwa [e1] at this
    refine ⟨e.symm, by rw [← e1]; exact e.left_inv e2, ((c1.to_localInverse c3 (by simp)).restrict_scalars ℝ).contMDiffAt, ?_, ?_⟩
    · filter_upwards [e.open_source.mem_nhds e2] with q hq; rw [← e1]; exact e.left_inv hq
    · filter_upwards [e.open_target.mem_nhds e3] with x hx; rw [← e1]; exact e.right_inv hx
  -- `Θ = ψ⁻¹ g φ` near `p`
  have ht : g (φ p) ∈ ψ.target := by
    change ψ (Θ (φ.symm (φ p))) ∈ _; rw [φ.left_inv hφ.1]; exact ψ.map_source hψ.1
  have he : Θ =ᶠ[𝓝 p] fun q => ψ.symm (g (φ q)) := by
    filter_upwards [φ.open_source.mem_nhds hφ.1, hc.eventually (ψ.open_source.mem_nhds hψ.1)] with q a1 a2
    change Θ q = ψ.symm (ψ (Θ (φ.symm (φ q))))
    rw [φ.left_inv a1, ψ.left_inv a2]
  have k1 : HasLocInv ℂ E2 ψ.symm (g (φ p)) := by
    have hs' := ψ.map_target ht
    refine ⟨ψ, ψ.right_inv ht, hψ.smooth _ hs', ?_, ?_⟩
    · filter_upwards [ψ.open_target.mem_nhds ht] with q hq using ψ.right_inv hq
    · filter_upwards [ψ.open_source.mem_nhds hs'] with q hq using ψ.left_inv hq
  have hgs : ContDiffAt ℝ ∞ g (φ p) := (h2.contDiffAt (n := ∞)).restrict_scalars ℝ
  have k2 : HasLocInv E2 ℂ (fun q => g (φ q)) p := HasLocInv.comp h4 (hφ.hasLocInv hφ.1) (hφ.smooth p hφ.1).continuousAt
  have k3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun q => g (φ q)) p := ContMDiffAt.comp (g := g) (f := φ) p hgs.contMDiffAt (hφ.smooth p hφ.1)
  refine ⟨((hψ.smooth_symm _ ht).comp p k3).congr_of_eventuallyEq he, h.self_of_nhds, fun _ => (HasLocInv.comp (G := fun q => g (φ q)) k1 k2 k3.continuousAt).congr he⟩

/-- If `e ∘ Θ₁ = Θ₂` near `p`, for holomorphic `Θ₁`, `Θ₂`, and `Θ₁` is a local isomorphism at `p`, then `e` is holomorphic at `Θ₁(p)`. -/
theorem intertwines_of_comp {W : NodedSurface} {Θ₁ : X.S → Y.S} {Θ₂ : X.S → W.S} {e : Y.S → W.S} {p : X.S} (hi : HasLocInv E2 E2 Θ₁ p) (h₁ : IsGoodMap X.j Y.j Θ₁ p) (h₂ : IsGoodMap X.j W.j Θ₂ p) (he : ∀ᶠ q in 𝓝 p, e (Θ₁ q) = Θ₂ q) :
    Intertwines Y.j W.j e (Θ₁ p) := by
  obtain ⟨γ, c1, c2, c3, c4⟩ := hi
  obtain ⟨T₁, a1, a2⟩ := h₁.holo
  obtain ⟨T₂, b1, b2⟩ := h₂.holo
  have hγ : Tendsto γ (𝓝 (Θ₁ p)) (𝓝 p) := by have := c2.continuousAt.tendsto; rwa [c1] at this
  let C : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) γ (Θ₁ p)
  have hC : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) γ (Θ₁ p) C := (c2.mdifferentiableAt (by simp)).hasMFDerivAt
  have a1' : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ₁ (γ (Θ₁ p)) T₁ := by rw [c1]; exact a1
  have b1' : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ₂ (γ (Θ₁ p)) T₂ := by rw [c1]; exact b1
  have d1 : ∀ v, C (T₁ v) = v := fun v => by
    have h : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun q => γ (Θ₁ q)) p (C.comp T₁) := hC.comp p a1
    have h' : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun q => γ (Θ₁ q)) p (ContinuousLinearMap.id ℝ E2) := (hasMFDerivAt_id p).congr_of_eventuallyEq c3
    exact congrArg (fun L : E2 →L[ℝ] E2 => L v) (hasMFDerivAt_unique h h')
  have hs : Surjective T₁ := (LinearMap.injective_iff_surjective (f := (T₁ : E2 →ₗ[ℝ] E2))).1 (LeftInverse.injective d1)
  refine ⟨T₂.comp C, (b1'.comp (Θ₁ p) hC).congr_of_eventuallyEq ?_, fun v => ?_⟩
  · filter_upwards [c4, hγ.eventually he] with x h3 h4
    change e x = Θ₂ (γ x)
    rw [← h4, h3]
  · obtain ⟨w, rfl⟩ := hs v
    change T₂ (C (Y.j.J (Θ₁ p) (T₁ w))) = W.j.J (e (Θ₁ p)) (T₂ (C (T₁ w)))
    rw [← a2, d1, d1, b2, he.self_of_nhds]

end Injective

/-! ## 2. Two gluings with the same data -/

section Iso

variable {X N₁ N₂ : NodedSurface} {E : Type} {r : ℝ} {U : Set X.S} {𝔇 𝔇' : EndDiscs X.S E} {𝔓 : EndPairs E} {Θ₁ : X.S → N₁.S} {Θ₂ : X.S → N₂.S}

/-- Only the values of the coordinates on the discs matter. -/
theorem IsEndGluing.congr_discs {S T : Type} {𝔇 𝔇' : EndDiscs S E} {U : Set S} {Θ : S → T} {R : Set T} (H : IsEndGluing r U 𝔇 𝔓 Θ R) (h1 : ∀ e ∈ 𝔓.A, 𝔇'.D e = 𝔇.D e) (h2 : ∀ e ∈ 𝔓.A, ∀ p ∈ 𝔇.D e, 𝔇'.h e p = 𝔇.h e p) :
    IsEndGluing r U 𝔇' 𝔓 Θ R ∧ 𝔓.dom 𝔇' r U = 𝔓.dom 𝔇 r U := by
  have hd : 𝔓.dom 𝔇' r U = 𝔓.dom 𝔇 r U := by
    ext p
    refine and_congr_right fun _ => forall₂_congr fun e he => forall_congr' fun _ => ?_
    rw [h1 e he]
    exact forall_congr' fun hp => by rw [h2 e he p hp]
  have hrel : ∀ e ∈ 𝔓.A, ∀ p q, 𝔓.Rel 𝔇' r e p q ↔ 𝔓.Rel 𝔇 r e p q := fun e he p q => by
    have he' := H.pairs.mem e he
    unfold EndPairs.Rel
    rw [h1 e he, h1 _ he']
    constructor
    · rintro ⟨a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩
      rw [h2 e he p a2] at a3 a6; rw [h2 _ he' q a4] at a5 a6
      exact ⟨a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩
    · rintro ⟨a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩
      rw [← h2 e he p a2] at a3 a6; rw [← h2 _ he' q a4] at a5 a6
      exact ⟨a1, ⟨a2, a3⟩, ⟨a4, a5⟩, a6⟩
  refine ⟨⟨⟨fun e he => h1 e he ▸ H.discs.sub e he, fun e he p hp => ?_, fun e he z hz => ?_, fun e he p hp q hq h => ?_, fun e he e' he' p hp hp' => ?_⟩, H.pairs, fun t => ?_, fun p hp q hq => ?_⟩, hd⟩
  · rw [h1 e he] at hp; rw [h2 e he p hp]; exact H.discs.lt e he p hp
  · obtain ⟨p, hp, h⟩ := H.discs.onto e he z hz
    exact ⟨p, h1 e he ▸ hp, (h2 e he p hp).trans h⟩
  · rw [h1 e he] at hp hq; rw [h2 e he p hp, h2 e he q hq] at h; exact H.discs.inj e he hp hq h
  · rw [h1 e he] at hp; rw [h1 e' he'] at hp'; exact H.discs.disj e he e' he' p hp hp'
  · rw [hd]; exact H.onto t
  · rw [hd] at hp hq
    rw [H.eq_iff p hp q hq]
    exact or_congr Iff.rfl (exists_congr fun e => and_congr_right fun he => (hrel e he p q).symm)

/-- **A gluing map is injective near every point.** -/
theorem IsEndGluing.exists_injOn [Finite E] {R : Set N₁.S} (H : IsEndGluing r U 𝔇 𝔓 Θ₁ R) (hr1 : r < 1) (ht : 𝔇.IsTop 𝔓.A) (ho : IsOpen (𝔓.dom 𝔇 r U)) {p : X.S} (hp : p ∈ 𝔓.dom 𝔇 r U) : ∃ V ∈ 𝓝 p, V ⊆ 𝔓.dom 𝔇 r U ∧ InjOn Θ₁ V := by
  by_cases h : ∃ e ∈ 𝔓.A, p ∈ 𝔇.D e
  · -- near a point of the disc at `e` all points lie in this disc, and the partner lies in another one
    obtain ⟨e, he, hpe⟩ := h
    refine ⟨𝔇.D e ∩ 𝔓.dom 𝔇 r U, inter_mem ((ht.isOpen e he).mem_nhds hpe) (ho.mem_nhds hp), inter_subset_right, fun a ha b hb hab => ?_⟩
    rcases (H.eq_iff a ha.2 b hb.2).1 hab with h1 | ⟨e', he', -, h2, h3, -⟩
    · exact h1
    · have h4 := H.discs.disj e he e' he' a ha.1 h2.1
      have h5 := H.discs.disj e he _ (H.pairs.mem e' he') b hb.1 h3.1
      exact absurd (h5.symm.trans h4) (H.pairs.ne e' he')
  · -- the closed discs `|h_e| ≤ r` do not contain `p`
    have h1 : ∀ᶠ q in 𝓝 p, ∀ e : 𝔓.A, ¬ (q ∈ 𝔇.D e ∧ ‖𝔇.h e q‖ ≤ r) := eventually_all.2 fun e =>
      (ht.isClosed e e.2 r hr1).isOpen_compl.mem_nhds fun h1 => h ⟨e, e.2, h1.1⟩
    refine ⟨_, inter_mem h1 (ho.mem_nhds hp), inter_subset_right, fun a ha b hb hab => ?_⟩
    rcases (H.eq_iff a ha.2 b hb.2).1 hab with h2 | ⟨e', he', -, h2, -⟩
    · exact h2
    · exact absurd ⟨h2.1, h2.2.le⟩ (ha.1 ⟨e', he'⟩)

/-- **Two noded surfaces which are glued from the same data are isomorphic**, by an isomorphism which carries `Θ₁` to `Θ₂`. The nodal pairs are given by the same pairs `𝒩` of points. -/
theorem IsEndGluing.exists_iso [Finite E] (H₁ : IsEndGluing r U 𝔇 𝔓 Θ₁ univ) (H₂ : IsEndGluing r U 𝔇 𝔓 Θ₂ univ) (hr : 0 < r) (hr1 : r < 1) (hU : IsOpen U) (ht : 𝔇.IsTop 𝔓.A)
    (h₁ : ∀ p ∈ 𝔓.dom 𝔇 r U, Intertwines X.j N₁.j Θ₁ p) (h₂ : ∀ p ∈ 𝔓.dom 𝔇 r U, Intertwines X.j N₂.j Θ₂ p)
    (𝒩 : Set (Sym2 X.S)) (h𝒩 : ∀ e ∈ 𝒩, ∀ p ∈ e, p ∈ 𝔓.dom 𝔇 r U) (n₁ : Sym2.map Θ₁ '' 𝒩 = N₁.nodes) (n₂ : Sym2.map Θ₂ '' 𝒩 = N₂.nodes) : ∃ Φ : N₁.Iso N₂, ∀ p ∈ 𝔓.dom 𝔇 r U, Φ.φ (Θ₁ p) = Θ₂ p := by
  have ho := H₁.isOpen_dom hr hr1.le hU ht
  obtain ⟨e, he⟩ := H₁.exists_equiv H₂
  have hol : ∀ x, Intertwines N₁.j N₂.j e x := fun x => by
    obtain ⟨p, hp, rfl⟩ := (H₁.onto x).1 (mem_univ x)
    have hn := ho.mem_nhds hp
    obtain ⟨V₁, a1, a2, a3⟩ := H₁.exists_injOn hr1 ht ho hp
    obtain ⟨V₂, b1, b2, b3⟩ := H₂.exists_injOn hr1 ht ho hp
    have g₁ := isGoodMap_of_injOn (Filter.mem_of_superset hn h₁) a1 a3
    have g₂ := isGoodMap_of_injOn (Filter.mem_of_superset hn h₂) b1 b3
    exact intertwines_of_comp (g₁.inv ⟨V₁, a1, a3⟩) g₁ g₂ (by filter_upwards [hn] with q hq using he q hq)
  have good : ∀ x, IsGoodMap N₁.j N₂.j e x := fun x => isGoodMap_of_injOn (Eventually.of_forall hol) univ_mem e.injective.injOn
  refine ⟨NodedSurface.isoOfGood e good ?_, fun p hp => he p hp⟩
  rw [← n₁, ← n₂, image_image]
  refine image_congr fun q hq => ?_
  induction q using Sym2.inductionOn with
  | _ p p' =>
    simp only [Sym2.map_mk]
    rw [he p (h𝒩 _ hq p (Sym2.mem_mk_left _ _)), he p' (h𝒩 _ hq p' (Sym2.mem_mk_right _ _))]

end Iso

/-! ## 3. The gluing of the pieces onto any marked surface -/

section Cut

variable {L : Type} {α : MarkedSurface L} {𝒟 : SmallDiskStructure α.X} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set W} {K : Type} [Finite K] {Z : K → NodalSurface 0}
  {κ : (NodedSurface.sigma Z).S → α.X.S}

/-- **The marked surface `T` is glued from the pieces**: the surfaces `Z_b` with the structures `k'_b`, glued at their nodal pairs with the constants `a'_b` and the discs `𝒟'`, are glued at the cut pairs with the
coordinates `h_x(w, ·)`, the constants `c` and the radius `r`. The marked points of `T` are the images of the marked points of `α`, the nodal pairs are the images of the nodal pairs with constant `0`. -/
structure CutGluing (B : NodalDiscs α.X W O) (𝒟 : SmallDiskStructure α.X) (hκ : IsCut α.X Z κ) (𝒟' : MultiDisks Z) (r : ℝ) (w : W) (c : α.X.nodes → ℂ) (a' : MultiPar Z) (k' : ∀ b, AlmostComplexStructure E2 (Z b).S)
    (hk : ∀ b, (𝒟' b).AgreesOn (k' b)) (T : MarkedSurface L) where
  𝔇 : EndDiscs (𝒟'.glued a' hk).S (nodalPts α.X)
  Θ : (𝒟'.glued a' hk).S → T.X.S
  gluing : IsEndGluing r univ 𝔇 ((nodalPairs α.X c).without (IsCut.inner κ hκ)) Θ univ
  top : 𝔇.IsTop ((nodalPairs α.X c).without (IsCut.inner κ hκ)).A
  disc : ∀ x, 𝔇.D x = 𝒟'.proj a' hk '' (κ ⁻¹' 𝒟.disk x 1)
  coord : ∀ x ∉ IsCut.inner κ hκ, ∀ p, κ p ∈ 𝒟.disk x 1 → p ∈ 𝒟'.dom a' ∧ 𝔇.h x (𝒟'.proj a' hk p) = B.coord 𝒟 w x (κ p)
  hol : ∀ ζ ∈ ((nodalPairs α.X c).without (IsCut.inner κ hκ)).dom 𝔇 r univ, Intertwines (𝒟'.glued a' hk).j T.X.j Θ ζ
  mark_dom : ∀ p, κ p ∈ α.marks → 𝒟'.proj a' hk p ∈ ((nodalPairs α.X c).without (IsCut.inner κ hκ)).dom 𝔇 r univ
  mark : ∀ l, T.P l = (fun p => Θ (𝒟'.proj a' hk p)) '' (κ ⁻¹' α.P l)
  node_dom : ∀ p, ∀ x : nodalPts α.X, κ p = x.1 → c (nodeOf x) = 0 → 𝒟'.proj a' hk p ∈ ((nodalPairs α.X c).without (IsCut.inner κ hκ)).dom 𝔇 r univ
  node : T.X.nodes = {e | ∃ p q, ∃ x : nodalPts α.X, κ p = x.1 ∧ κ q = (partner x).1 ∧ c (nodeOf x) = 0 ∧ e = s(Θ (𝒟'.proj a' hk p), Θ (𝒟'.proj a' hk q))}

variable {B : NodalDiscs α.X W O} {hκ : IsCut α.X Z κ} {𝒟' : MultiDisks Z} {r : ℝ} {w : W} {c : α.X.nodes → ℂ} {a' : MultiPar Z} {k' : ∀ b, AlmostComplexStructure E2 (Z b).S} {hk : ∀ b, (𝒟' b).AgreesOn (k' b)}

/-- **The glued surface is determined by the pieces, the coordinates and the constants**, up to an isomorphism which carries one gluing map to the other. The constants of the cut pairs may be `0`. -/
theorem CutGluing.exists_iso {T T' : MarkedSurface L} (G : CutGluing B 𝒟 hκ 𝒟' r w c a' k' hk T) (G' : CutGluing B 𝒟 hκ 𝒟' r w c a' k' hk T') (hr : 0 < r) (hr1 : r < 1) :
    ∃ Φ : MarkedSurface.Iso T T', ∀ ζ ∈ ((nodalPairs α.X c).without (IsCut.inner κ hκ)).dom G.𝔇 r univ, Φ.φ (G.Θ ζ) = G'.Θ ζ := by
  set 𝔓 := (nodalPairs α.X c).without (IsCut.inner κ hκ) with h𝔓
  have hx : ∀ x ∈ 𝔓.A, x ∉ IsCut.inner κ hκ := fun x hx => hx.2
  obtain ⟨H', hd⟩ := G'.gluing.congr_discs (𝔇' := G.𝔇) (fun x _ => by rw [G.disc, G'.disc]) (fun x h p hp => by
    rw [G'.disc] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [(G.coord x (hx x h) q hq).2, (G'.coord x (hx x h) q hq).2])
  let 𝒩 : Set (Sym2 (𝒟'.glued a' hk).S) := {e | ∃ p q, ∃ x : nodalPts α.X, κ p = x.1 ∧ κ q = (partner x).1 ∧ c (nodeOf x) = 0 ∧ e = s(𝒟'.proj a' hk p, 𝒟'.proj a' hk q)}
  have hn : ∀ {T : MarkedSurface L} (G : CutGluing B 𝒟 hκ 𝒟' r w c a' k' hk T), Sym2.map G.Θ '' 𝒩 = T.X.nodes := fun G => by
    rw [G.node]
    ext e; constructor
    · rintro ⟨_, ⟨p, q, x, h1, h2, h3, rfl⟩, rfl⟩; exact ⟨p, q, x, h1, h2, h3, rfl⟩
    · rintro ⟨p, q, x, h1, h2, h3, rfl⟩; exact ⟨_, ⟨p, q, x, h1, h2, h3, rfl⟩, rfl⟩
  obtain ⟨Φ, hΦ⟩ := IsEndGluing.exists_iso (X := 𝒟'.glued a' hk) (N₁ := ofNodal T.X) (N₂ := ofNodal T'.X) G.gluing H' hr hr1 isOpen_univ G.top G.hol (fun p hp => G'.hol p (hd ▸ hp)) 𝒩 (by
    rintro _ ⟨p, q, x, h1, h2, h3, rfl⟩ z hz
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact G.node_dom p x h1 h3
    · exact G.node_dom q (partner x) h2 (by rwa [nodeOf_partner])) (hn G) (hn G')
  refine ⟨⟨⟨Φ.φ, Φ.holo, fun i => i.elim0, Φ.nodes⟩, fun l => ?_⟩, hΦ⟩
  rw [G.mark, G'.mark, image_image]
  exact image_congr fun p hp => hΦ _ (G.mark_dom p (mem_iUnion.2 ⟨l, hp⟩))

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {F : LocalFamily α} {O : Set (P × F.𝔡.E)} {B : NodalDiscs α.X (P × F.𝔡.E) O} {τ₀ : P}

/-- **The members of the family are glued from their pieces** (`SplitGluing`): the coordinates are `h_x((τ, v'(y)), ·)`, the constants are `c(b_x(y))`. -/
def SplitGluing.toCut {S : VaryGluing F B τ₀} {hκ : IsCut α.X Z κ} {𝒟' : MultiDisks Z} {r : ℝ} {y : P × F.Param} {a' : MultiPar Z} {k' : ∀ b, AlmostComplexStructure E2 (Z b).S} {hk : ∀ b, (𝒟' b).AgreesOn (k' b)}
    (G : SplitGluing S hκ 𝒟' r y a' k' hk) (ho : (S.o y).1 = y.2) (hb : ∀ e, S.b y e = 0 ↔ y.2.1 e = 0) : CutGluing B F.𝒟 hκ 𝒟' r (S.w y) (S.cst y) a' k' hk (F.surf .exponential (S.o y)) where
  𝔇 := G.𝔇
  Θ := G.Θ
  gluing := G.gluing
  top := G.top
  disc := G.disc
  coord := G.coord
  hol := G.hol
  mark_dom p hp := (G.mark p hp).2.1
  mark l := by
    change F.𝒟.proj _ '' α.P l = _
    rw [← image_preimage_eq (α.P l) hκ.surj, image_image, preimage_image_preimage]
    exact image_congr fun p hp => (G.mark p (mem_iUnion.2 ⟨l, hp⟩)).2.2.symm
  node_dom p x h1 h2 := (G.node p x h1 ((hb _).1 (gluingConst_eq_zero_iff.1 h2))).2.1
  node := by
    have h0 : ∀ x : nodalPts α.X, (F.c .exponential (S.o y)).at' x = 0 ↔ S.cst y (nodeOf x) = 0 := fun x => by
      change gluingConst ((S.o y).1.1 (nodeOf x)) = 0 ↔ gluingConst _ = 0
      rw [gluingConst_eq_zero_iff, gluingConst_eq_zero_iff, hb, ho]
    have h1 : ∀ p, ∀ x : nodalPts α.X, κ p = x.1 → S.cst y (nodeOf x) = 0 → G.Θ (𝒟'.proj a' hk p) = F.𝒟.proj (F.c .exponential (S.o y)) x.1 := fun p x h1 h2 => by
      rw [(G.node p x h1 ((hb _).1 (gluingConst_eq_zero_iff.1 h2))).2.2, h1]
    ext e; constructor
    · rintro ⟨x, h2, rfl⟩
      obtain ⟨p, hp⟩ := hκ.surj x.1
      obtain ⟨q, hq⟩ := hκ.surj (partner x).1
      have h3 := (h0 x).1 h2
      exact ⟨p, q, x, hp, hq, h3, by rw [h1 p x hp h3, h1 q (partner x) hq (by rwa [nodeOf_partner])]; rfl⟩
    · rintro ⟨p, q, x, hp, hq, h3, rfl⟩
      exact ⟨x, (h0 x).2 h3, by rw [h1 p x hp h3, h1 q (partner x) hq (by rwa [nodeOf_partner])]; rfl⟩

end Cut

/-! ## 4. Isomorphisms near the identity -/

section Near

variable {L : Type} {α : MarkedSurface L}

/-- An automorphism `≠ 1` moves a point which is not nodal. -/
theorem exists_moved {g : α.Aut} (hg : g ≠ 1) : ∃ p, p ∉ nodalPts α.X ∧ g.1.φ p ≠ p := by
  by_contra h
  push Not at h
  refine hg (Subtype.ext (NodalSurface.Iso.ext fun p => ?_))
  have h1 : Dense (nodalPts α.X)ᶜ := by
    have h2 := dense_univ.sdiff_finite (toFinite (nodalPts α.X))
    rwa [← compl_eq_univ_sdiff] at h2
  have h2 : IsClosed {p | g.1.φ p = p} := isClosed_eq g.1.φ.continuous continuous_id
  exact h2.closure_subset_iff.2 (fun p hp => h p hp) (h1.closure_eq ▸ mem_univ p)

/-- **An isomorphism between members of a uniformizing family which is near the identity at finitely many points is the identity**, and the members are equal: there are neighbourhoods `V_p` of finitely many points `p`
of the core and a neighbourhood of `0` such that for `o`, `o'` in the latter and an isomorphism `Φ` of the members, which carries for every `p` the class of some point of `V_p` to the class of a point of `V_p`,
one has `o = o'` and `Φ = id`. -/
theorem exists_testPoints {F : LocalFamily α} (hF : IsUniformizing .exponential F) (hst : α.IsStable) : ∃ (T : Finset α.X.S) (V : α.X.S → Set α.X.S), (∀ p ∈ T, p ∉ nodalPts α.X ∧ V p ∈ 𝓝 p) ∧
    ∃ N ∈ 𝓝 (0 : F.Param), ∀ o o' : F.O, o.1 ∈ N → o'.1 ∈ N → ∀ Φ : MarkedSurface.Iso (F.surf .exponential o) (F.surf .exponential o'),
      (∀ p ∈ T, ∃ q ∈ V p, ∃ q' ∈ V p, Φ.φ (F.𝒟.proj (F.c .exponential o) q) = F.𝒟.proj (F.c .exponential o') q') →
      o' = o ∧ ∀ p ∈ F.𝒟.dom (F.c .exponential o), Φ.φ (F.𝒟.proj (F.c .exponential o) p) = F.𝒟.proj (F.c .exponential o') p := by
  classical
  have : Finite α.Aut := hst
  have := Fintype.ofFinite α.Aut
  have hm : ∀ g : α.Aut, ∃ p, g ≠ 1 → p ∉ nodalPts α.X ∧ g.1.φ p ≠ p := fun g => by
    by_cases h : g = 1
    · exact ⟨α.X.nonempty.some, fun h' => absurd h h'⟩
    · obtain ⟨p, hp⟩ := exists_moved h; exact ⟨p, fun _ => hp⟩
  choose m hm using hm
  let T : Finset α.X.S := (Finset.univ.filter fun g : α.Aut => g ≠ 1).image m
  have hT : ∀ p ∈ T, p ∉ nodalPts α.X := fun p hp => by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hp
    exact (hm g (Finset.mem_filter.1 hg).2).1
  -- the points `g p` do not lie in the discs of radius `ρ`
  have hρ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ p ∈ T, ∀ g : α.Aut, ∀ x, g.1.φ p ∉ F.𝒟.cdisk x ρ := by
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ p ∈ T, ∀ g : α.Aut, ∀ x, g.1.φ p ∉ F.𝒟.cdisk x ρ := by
      refine (Finset.eventually_all T).2 fun p hp => eventually_all.2 fun g => eventually_all.2 fun x => ?_
      by_cases h : g.1.φ p ∈ (F.𝒟.chart x).source
      · have h2 : F.𝒟.chart x (g.1.φ p) ≠ 0 := fun h2 => by
          have h3 : g.1.φ p = x.1 := (F.𝒟.chart x).injOn h (F.𝒟.mem x) (h2.trans (F.𝒟.zero x).symm)
          have h4 := (nodalMap g.1.symm x).2
          have h5 : (nodalMap g.1.symm x).1 = p := by
            change g.1.symm.φ x.1 = p
            rw [← h3]; exact g.1.symm_apply_apply p
          exact hT p hp (h5 ▸ h4)
        filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.2 h2)] with ρ hρ h3
        exact absurd h3.2 (not_le.2 hρ.2)
      · exact Eventually.of_forall fun ρ h3 => h h3.1
    obtain ⟨ρ, h2, h3⟩ := (h1.and (Ioc_mem_nhdsGT one_pos)).exists
    exact ⟨ρ, h3.1, h3.2, h2⟩
  obtain ⟨ρ, hρ, hρ1, hoff⟩ := hρ
  -- the neighbourhoods
  have hV : ∀ p, ∃ V : Set α.X.S, p ∈ T → V ∈ 𝓝 p ∧ (∀ q ∈ V, ∀ g : α.Aut, ∀ x, g.1.φ q ∉ F.𝒟.cdisk x ρ) ∧ ∀ g : α.Aut, g.1.φ p ≠ p → ∀ q ∈ V, g.1.φ q ∉ V := fun p => by
    by_cases hp : p ∈ T
    · have h1 : ∀ g : α.Aut, ∃ V ∈ 𝓝 p, g.1.φ p ≠ p → ∀ q ∈ V, g.1.φ q ∉ V := fun g => by
        by_cases h : g.1.φ p = p
        · exact ⟨univ, univ_mem, fun h' => absurd h h'⟩
        · obtain ⟨A, C, hA, hC, a1, a2, a3⟩ := t2_separation h
          refine ⟨C ∩ g.1.φ ⁻¹' A, inter_mem (hC.mem_nhds a2) ((hA.preimage g.1.φ.continuous).mem_nhds a1), fun _ q hq hq' => a3.le_bot ⟨hq.2, hq'.1⟩⟩
      choose V h2 h3 using h1
      have h4 : ∀ᶠ q in 𝓝 p, ∀ g : α.Aut, ∀ x, g.1.φ q ∉ F.𝒟.cdisk x ρ := eventually_all.2 fun g => eventually_all.2 fun x =>
        ((SmallDiskStructure.isClosed_cdisk x hρ1).isOpen_compl.preimage g.1.φ.continuous).mem_nhds (hoff p hp g x)
      exact ⟨_ ∩ ⋂ g, V g, fun _ => ⟨inter_mem h4 (iInter_mem.2 h2), fun q hq => hq.1, fun g hg q hq hq' => h3 g hg q (mem_iInter.1 hq.2 g) (mem_iInter.1 hq'.2 g)⟩⟩
    · exact ⟨univ, fun h => absurd h hp⟩
  choose V hV using hV
  have hN : ∀ᶠ y : F.Param in 𝓝 0, ∀ e, ‖gluingConst (y.1 e)‖ < ρ ^ 2 := eventually_all.2 fun e => by
    have : ContinuousAt (fun y : F.Param => ‖gluingConst (y.1 e)‖) 0 := ((contDiff_gluingConst.continuous.comp ((continuous_apply e).comp continuous_fst)).norm).continuousAt
    exact this.eventually (gt_mem_nhds (by change ‖gluingConst 0‖ < _; rw [gluingConst_zero, norm_zero]; positivity))
  refine ⟨T, V, fun p hp => ⟨hT p hp, (hV p hp).1⟩, _, hN, fun o o' ho ho' Φ h => ?_⟩
  have hdom : ∀ o : F.O, (∀ e, ‖gluingConst (o.1.1 e)‖ < ρ ^ 2) → ∀ q, (∀ x, q ∉ F.𝒟.cdisk x ρ) → q ∈ F.𝒟.dom (F.c .exponential o) := fun o ho q hq x _ hx =>
    hq x ⟨hx.1, hx.2.trans ((ho (nodeOf x)).le.trans (by nlinarith))⟩
  obtain ⟨g, h1, h2⟩ := hF.iso o o' Φ
  have hg : g = 1 := by
    by_contra hg
    have hp : m g ∈ T := Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩, rfl⟩
    obtain ⟨q, hq, q', hq', h3⟩ := h _ hp
    obtain ⟨-, b1, b2⟩ := hV _ hp
    have b3 := fun x => b1 q hq 1 x
    have b4 := fun x => b1 q' hq' 1 x
    rw [h2 q (hdom o ho q b3)] at h3
    have h4 := eq_of_off (𝒟' := F.𝒟) (c := F.c .exponential o') hρ (fun x => ho' (nodeOf x)) (hdom o' ho' _ (b1 q hq g)) (hdom o' ho' q' b4) h3 (b1 q hq g) b4
    exact b2 g (hm g hg).2 q hq (h4 ▸ hq')
  subst hg
  exact ⟨h1.trans (one_smul _ o), h2⟩

end Near

/-! ## 5. The member with given pieces -/

section Member

variable {L : Type} {α : MarkedSurface L} {K : Type} [Finite K] {Z : K → NodalSurface 0} {κ : (NodedSurface.sigma Z).S → α.X.S}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {F : LocalFamily α} {O : Set (P × F.𝔡.E)} {B : NodalDiscs α.X (P × F.𝔡.E) O} {τ₀ : P}

/-- **The gluing onto the member `o` is near the identity**: for every `p ∈ T` some point of the pieces near `p` is mapped to the class of a point near `p`. -/
def CutGluing.NearId {hκ : IsCut α.X Z κ} {𝒟' : MultiDisks Z} {r : ℝ} {w : P × F.𝔡.E} {c : α.X.nodes → ℂ} {a' : MultiPar Z} {k' : ∀ b, AlmostComplexStructure E2 (Z b).S} {hk : ∀ b, (𝒟' b).AgreesOn (k' b)} {o : F.O}
    (G : CutGluing B F.𝒟 hκ 𝒟' r w c a' k' hk (F.surf .exponential o)) (T : Finset α.X.S) (V : α.X.S → Set α.X.S) : Prop :=
  ∀ p ∈ T, ∃ q, κ q ∈ V p ∧ ∃ s ∈ V p, G.Θ (𝒟'.proj a' hk q) = F.𝒟.proj (F.c .exponential o) s

theorem VaryGluing.A_zero (S : VaryGluing F B τ₀) : S.A (τ₀, 0) = 0 := by
  have h := S.A_right.self_of_nhds
  rwa [S.b_zero, S.v_zero] at h

/-- `z = (τ, (b, v')) ↦ y = (τ, (a, v))`. -/
theorem VaryGluing.tendsto_A (S : VaryGluing F B τ₀) : Tendsto (fun z : P × F.Param => (z.1, S.A z)) (𝓝 (τ₀, 0)) (𝓝 (τ₀, 0)) := by
  have h := (continuousAt_fst (p := (τ₀, (0 : F.Param)))).prodMk S.smooth_A.self_of_nhds.continuousAt
  have h2 : ContinuousAt (fun z : P × F.Param => (z.1, S.A z)) (τ₀, 0) := h
  have h3 := h2.tendsto
  rwa [S.A_zero] at h3

/-- The points off the discs of radius `ρ` are used in the gluing for all `y` near `(τ₀, 0)`. -/
theorem VaryGluing.eventually_core_dom (S : VaryGluing F B τ₀) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ p, (∀ x, p ∉ F.𝒟.disk x ρ) → p ∈ B.dom F.𝒟 r (S.b y) (y.1, S.v y) := by
  have h0 : (τ₀, S.v (τ₀, 0)) ∈ O := S.mem.self_of_nhds.1
  have h1 : ∀ x : nodalPts α.X, ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ ζ ∈ {ζ : ℂ | ρ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1}, ‖gluingConst (S.b y (nodeOf x))‖ < r * ‖(B.Γ x).G ((y.1, S.v y), ζ)‖ := fun x => by
    have hK : IsCompact {ζ : ℂ | ρ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1} := by
      refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun ζ h => ?_
      rw [mem_closedBall, dist_zero_right]; exact h.2
    refine hK.eventually_forall_of_forall_eventually (P := fun y ζ => ‖gluingConst (S.b y (nodeOf x))‖ < r * ‖(B.Γ x).G ((y.1, S.v y), ζ)‖) fun ζ hζ => ?_
    have hbv : ContinuousAt (fun y => (S.b y, S.v y)) (τ₀, 0) := S.smooth.self_of_nhds.continuousAt
    have c1 : ContinuousAt (fun q : (P × F.Param) × ℂ => ‖gluingConst (S.b q.1 (nodeOf x))‖) ((τ₀, 0), ζ) :=
      (contDiff_gluingConst.continuous.continuousAt.comp ((continuous_apply (nodeOf x)).continuousAt.comp (continuousAt_fst.comp (f := fun q : (P × F.Param) × ℂ => (S.b q.1, S.v q.1)) (hbv.comp (f := Prod.fst) (x := ((τ₀, 0), ζ)) continuousAt_fst)))).norm
    have c2 : ContinuousAt (fun q : (P × F.Param) × ℂ => ((q.1.1, S.v q.1), q.2)) ((τ₀, 0), ζ) :=
      ((continuousAt_fst.comp (f := Prod.fst) continuousAt_fst).prodMk (continuousAt_snd.comp (f := fun q : (P × F.Param) × ℂ => (S.b q.1, S.v q.1)) (hbv.comp (f := Prod.fst) (x := ((τ₀, 0), ζ)) continuousAt_fst))).prodMk continuousAt_snd
    have c3 : ContinuousAt (fun q : (P × F.Param) × ℂ => r * ‖(B.Γ x).G ((q.1.1, S.v q.1), q.2)‖) ((τ₀, 0), ζ) :=
      continuousAt_const.mul ((((B.Γ x).smooth _ h0 ζ).continuousAt.comp (f := fun q : (P × F.Param) × ℂ => ((q.1.1, S.v q.1), q.2)) c2).norm)
    refine c1.eventually_lt c3 ?_
    change ‖gluingConst (S.b (τ₀, 0) (nodeOf x))‖ < _
    rw [S.b_zero]
    change ‖gluingConst 0‖ < _
    rw [gluingConst_zero, norm_zero]
    exact mul_pos hr (norm_pos_iff.2 ((B.Γ x).ne_zero _ h0 ζ (norm_pos_iff.1 (hρ.trans_le hζ.1))))
  filter_upwards [eventually_all.2 h1] with y hy p hp x _ hx
  exact hy x _ ⟨not_lt.1 fun h => hp x ⟨hx.1, h⟩, hx.2.le⟩

/-- `exists_unique_member` in the parameter `y = (τ, (a, v))`. -/
theorem VaryGluing.exists_unique_member_aux (S : VaryGluing F B τ₀) (hF : IsUniformizing .exponential F) (hst : α.IsStable) (hκ : IsCut α.X Z κ) (hB : ∀ x ∈ IsCut.inner κ hκ, ∀ w ∈ O, ∀ z, (B.Γ x).G (w, z) = z)
    {𝒟' : MultiDisks Z} (hd : hκ.IsDiscs F.𝒟 𝒟') {r : ℝ} (hr : 0 < r) (hrS : r ≤ S.r) :
    ∃ (T : Finset α.X.S) (V : α.X.S → Set α.X.S), (∀ p ∈ T, p ∉ nodalPts α.X ∧ V p ∈ 𝓝 p) ∧ ∃ N ∈ 𝓝 (0 : F.Param), ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)),
      (S.o y).1 = y.2 ∧ y.2 ∈ N ∧ ∀ (a' : MultiPar Z) (k' : ∀ b, AlmostComplexStructure E2 (Z b).S), (∀ b x, (a' b).at' x = S.cst y (nodeOf (hκ.pt b x))) →
        (∀ b p, Intertwines (k' b) (F.𝔡.j (S.v y)) (fun p => κ ⟨b, p⟩) p) → ∃ hk : ∀ b, (𝒟' b).AgreesOn (k' b),
          (∃ G : CutGluing B F.𝒟 hκ 𝒟' r (S.w y) (S.cst y) a' k' hk (F.surf .exponential (S.o y)), G.NearId T V) ∧
          ∀ o : F.O, o.1 ∈ N → ∀ G : CutGluing B F.𝒟 hκ 𝒟' r (S.w y) (S.cst y) a' k' hk (F.surf .exponential o), G.NearId T V → o.1 = y.2 ∧
            ∀ p ∈ 𝒟'.dom a', κ p ∈ B.dom F.𝒟 r (S.b y) (y.1, S.v y) → ∀ s ∈ F.𝒟.dom (F.c .exponential (S.o y)), S.map y (κ p) = F.𝒟.proj (F.c .exponential (S.o y)) s →
              G.Θ (𝒟'.proj a' hk p) = F.𝒟.proj (F.c .exponential o) s := by
  classical
  obtain ⟨T, V, hT, N, hN, hu⟩ := exists_testPoints hF hst
  -- a radius such that the points of `T` do not lie in the discs
  have hρ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ ∀ p ∈ T, ∀ x, p ∉ F.𝒟.cdisk x ρ := by
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ p ∈ T, ∀ x, p ∉ F.𝒟.cdisk x ρ := by
      refine (Finset.eventually_all T).2 fun p hp => eventually_all.2 fun x => ?_
      by_cases h : p ∈ (F.𝒟.chart x).source
      · have h2 : F.𝒟.chart x p ≠ 0 := fun h2 => (hT p hp).1 (((F.𝒟.chart x).injOn h (F.𝒟.mem x) (h2.trans (F.𝒟.zero x).symm)) ▸ x.2)
        filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.2 h2)] with ρ hρ h3
        exact absurd h3.2 (not_le.2 hρ.2)
      · exact Eventually.of_forall fun ρ h3 => h h3.1
    obtain ⟨ρ, h2, h3⟩ := (h1.and (Ioc_mem_nhdsGT hr)).exists
    exact ⟨ρ, h3.1, h3.2, h2⟩
  obtain ⟨ρ, hρ, hρr, hoff⟩ := hρ
  have hr1 : r < 1 := hrS.trans_lt S.r_lt
  have hρ1 : ρ ≤ 1 := hρr.trans hr1.le
  -- the maps `θ` on the core
  obtain ⟨θ, t1, -, t3⟩ := S.core ρ hρ hρ1
  have hdisk : ∀ p ∈ T, ∀ᶠ q in 𝓝 p, ∀ x, q ∉ F.𝒟.disk x ρ := fun p hp => eventually_all.2 fun x =>
    Filter.mem_of_superset ((SmallDiskStructure.isClosed_cdisk x hρ1).isOpen_compl.mem_nhds (hoff p hp x)) fun q hq h => hq (SmallDiskStructure.disk_subset_cdisk x ρ h)
  have hV : ∀ p, ∃ V' : Set α.X.S, p ∈ T → V' ∈ 𝓝 p ∧ V' ⊆ V p ∧ (∀ q ∈ V', ∀ x, q ∉ F.𝒟.disk x ρ) ∧ ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ q ∈ V', θ (y, q) ∈ V p := fun p => by
    by_cases hp : p ∈ T
    · have h1 : θ ((τ₀, 0), p) = p := t3.self_of_nhds rfl p (hdisk p hp).self_of_nhds
      have h2 : Tendsto θ (𝓝 ((τ₀, 0), p)) (𝓝 p) := by
        have := (t1.self_of_nhds p (hdisk p hp).self_of_nhds).1.continuousAt.tendsto; rwa [h1] at this
      obtain ⟨A, hA, C, hC, h3⟩ := mem_nhds_prod_iff.1 (h2 (hT p hp).2)
      exact ⟨C ∩ V p ∩ {q | ∀ x, q ∉ F.𝒟.disk x ρ}, fun _ => ⟨inter_mem (inter_mem hC (hT p hp).2) (hdisk p hp), fun q hq => hq.1.2, fun q hq => hq.2, by
        filter_upwards [hA] with y hy q hq using h3 (mk_mem_prod hy hq.1.1)⟩⟩
    · exact ⟨univ, fun h => absurd h hp⟩
  choose V' hV using hV
  refine ⟨T, V', fun p hp => ⟨(hT p hp).1, (hV p hp).1⟩, N, hN, ?_⟩
  have hN' : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), y.2 ∈ N := (continuous_snd.tendsto (τ₀, (0 : F.Param))).eventually hN
  have hθ : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ p ∈ T, ∀ q ∈ V' p, θ (y, q) ∈ V p := (Finset.eventually_all T).2 fun p hp => (hV p hp).2.2.2
  have hθ' : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ p ∈ T, θ (y, p) ∈ V' p := (Finset.eventually_all T).2 fun p hp => by
    have h1 : θ ((τ₀, 0), p) = p := t3.self_of_nhds rfl p (hdisk p hp).self_of_nhds
    have h2 : ContinuousAt (fun y : P × F.Param => θ (y, p)) (τ₀, 0) :=
      ContinuousAt.comp (g := θ) (f := fun y : P × F.Param => (y, p)) (t1.self_of_nhds p (hdisk p hp).self_of_nhds).1.continuousAt (continuousAt_id.prodMk continuousAt_const)
    refine h2.eventually ?_
    change V' p ∈ 𝓝 (θ ((τ₀, 0), p))
    rw [h1]; exact (hV p hp).1
  filter_upwards [S.exists_split hκ hB hd hr hrS, S.o_val, S.b_eq_zero_iff, hN', hθ, hθ', t1, S.eventually_core_dom hr hρ, S.eventually_cst_lt hρ] with y hs ho hb hyN hy1 hy2 hy3 hy4 hy5
  refine ⟨ho, hyN, fun a' k' ha hk' => ?_⟩
  obtain ⟨hk, ⟨G₀⟩⟩ := hs a' k' ha hk'
  have hdom : ∀ q : (NodedSurface.sigma Z).S, (∀ x, κ q ∉ F.𝒟.disk x ρ) → q ∈ 𝒟'.dom a' := fun q hq x _ hx => by
    refine hq (hκ.pt q.1 x) ⟨((hd q.1 x).2.1 q.2).1 hx.1, ?_⟩
    have h1 : ‖(𝒟' q.1).chart x q.2‖ ≤ ‖(a' q.1).at' x‖ := hx.2
    rw [(hd q.1 x).1 q.2, ha] at h1
    exact h1.trans_lt (hy5 _)
  have hG₀ : ∀ q : (NodedSurface.sigma Z).S, (∀ x, κ q ∉ F.𝒟.disk x ρ) → (G₀.toCut ho hb).Θ (𝒟'.proj a' hk q) = F.𝒟.proj (F.c .exponential (S.o y)) (θ (y, κ q)) := fun q hq =>
    (G₀.map_eq q (hdom q hq) (hy4 _ hq)).trans (hy3 _ hq).2.2.2.1.symm
  refine ⟨hk, ⟨G₀.toCut ho hb, fun p hp => ?_⟩, fun o hoN G hG => ?_⟩
  · obtain ⟨q, rfl⟩ := hκ.surj p
    exact ⟨q, mem_of_mem_nhds (hV _ hp).1, _, hy2 _ hp, hG₀ q ((hV _ hp).2.2.1 _ (mem_of_mem_nhds (hV _ hp).1))⟩
  · obtain ⟨Φ, hΦ⟩ := (G₀.toCut ho hb).exists_iso G hr hr1
    obtain ⟨h1, h2⟩ := hu (S.o y) o (by rw [ho]; exact hyN) hoN Φ fun p hp => by
      obtain ⟨q, hq, s, hs, h3⟩ := hG p hp
      have h4 := (hV _ hp).2.2.1 _ hq
      refine ⟨_, hy1 p hp _ hq, s, (hV p hp).2.1 hs, ?_⟩
      rw [← hG₀ q h4, hΦ _ (G₀.mem_dom q (hdom q h4) (hy4 _ h4)), h3]
    refine ⟨by rw [h1, ho], fun p hp hp' s hs h3 => ?_⟩
    rw [← hΦ _ (G₀.mem_dom p hp hp'), ← h2 s hs]
    exact congrArg Φ.φ ((G₀.map_eq p hp hp').trans h3)

/-- **For given pieces, coordinates and constants there is exactly one member near the centre**, among those with a gluing near the identity: let `z = (τ, (b, v'))` be near `(τ₀, 0)`, and let the pieces be `Z_b` with
the structure `j(v')`, glued at their nodal pairs with the constants `c(b_x)`. Then the member `S.A(z)` is glued from these pieces, with the coordinates `h_x(τ, v')` and the constants `c(b_x)` at the cut pairs, and
every member near `0` with this property, by a gluing which is near the identity at finitely many points, is `S.A(z)`, with the same gluing map. The numbers `b_x` may be `0`. The neighbourhoods depend only on the
family, the coordinates and `τ₀`. -/
theorem VaryGluing.exists_unique_member (S : VaryGluing F B τ₀) (hF : IsUniformizing .exponential F) (hst : α.IsStable) (hκ : IsCut α.X Z κ) (hB : ∀ x ∈ IsCut.inner κ hκ, ∀ w ∈ O, ∀ z, (B.Γ x).G (w, z) = z)
    {𝒟' : MultiDisks Z} (hd : hκ.IsDiscs F.𝒟 𝒟') {r : ℝ} (hr : 0 < r) (hrS : r ≤ S.r) :
    ∃ (T : Finset α.X.S) (V : α.X.S → Set α.X.S), (∀ p ∈ T, p ∉ nodalPts α.X ∧ V p ∈ 𝓝 p) ∧ ∃ N ∈ 𝓝 (0 : F.Param), ∀ᶠ z in 𝓝 (τ₀, (0 : F.Param)),
      (S.o (z.1, S.A z)).1 = S.A z ∧ S.A z ∈ N ∧ ∀ (a' : MultiPar Z) (k' : ∀ b, AlmostComplexStructure E2 (Z b).S), (∀ b x, (a' b).at' x = gluingConst (z.2.1 (nodeOf (hκ.pt b x)))) →
        (∀ b p, Intertwines (k' b) (F.𝔡.j z.2.2) (fun p => κ ⟨b, p⟩) p) → ∃ hk : ∀ b, (𝒟' b).AgreesOn (k' b),
          (∃ G : CutGluing B F.𝒟 hκ 𝒟' r (z.1, z.2.2) (fun e => gluingConst (z.2.1 e)) a' k' hk (F.surf .exponential (S.o (z.1, S.A z))), G.NearId T V) ∧
          ∀ o : F.O, o.1 ∈ N → ∀ G : CutGluing B F.𝒟 hκ 𝒟' r (z.1, z.2.2) (fun e => gluingConst (z.2.1 e)) a' k' hk (F.surf .exponential o), G.NearId T V → o.1 = S.A z ∧
            ∀ p ∈ 𝒟'.dom a', κ p ∈ B.dom F.𝒟 r z.2.1 (z.1, z.2.2) → ∀ s ∈ F.𝒟.dom (F.c .exponential (S.o (z.1, S.A z))), S.map (z.1, S.A z) (κ p) = F.𝒟.proj (F.c .exponential (S.o (z.1, S.A z))) s →
              G.Θ (𝒟'.proj a' hk p) = F.𝒟.proj (F.c .exponential o) s := by
  obtain ⟨T, V, hT, N, hN, h⟩ := S.exists_unique_member_aux hF hst hκ hB hd hr hrS
  refine ⟨T, V, hT, N, hN, ?_⟩
  filter_upwards [S.tendsto_A.eventually h, S.A_left] with z hz h1
  have e1 : S.b (z.1, S.A z) = z.2.1 := congrArg Prod.fst h1
  have e2 : S.v (z.1, S.A z) = z.2.2 := congrArg Prod.snd h1
  rw [← e1, ← e2]
  exact hz

end Member

/-! ## 6. The coordinates given by the pieces -/

section Coordinates

variable {X : NodalSurface 0} {K : Type} [Finite K] {Z : K → NodalSurface 0} {κ : (NodedSurface.sigma Z).S → X.S} (hκ : IsCut X Z κ)

/-- The nodal pairs of `X` which are cut. -/
def IsCut.CutNode : Type := {e : X.nodes // ∀ b e', hκ.nodeMap b e' ≠ e}

instance : Finite hκ.CutNode := inferInstanceAs (Finite {e : X.nodes // ∀ b e', hκ.nodeMap b e' ≠ e})

theorem IsCut.nodeMap_injective {b b' : K} {e : (Z b).nodes} {e' : (Z b').nodes} (h : hκ.nodeMap b e = hκ.nodeMap b' e') : (⟨b, e⟩ : Σ b, (Z b).nodes) = ⟨b', e'⟩ := by
  obtain ⟨x, rfl⟩ := exists_nodeOf e
  obtain ⟨x', rfl⟩ := exists_nodeOf e'
  rw [hκ.nodeMap_nodeOf, hκ.nodeMap_nodeOf] at h
  have key : ∀ x : nodalPts (Z b), hκ.pt b' x' = hκ.pt b x → (⟨b, nodeOf x⟩ : Σ b, (Z b).nodes) = ⟨b', nodeOf x'⟩ := fun x h => by
    have h1 : (⟨b, x.1⟩ : (NodedSurface.sigma Z).S) = ⟨b', x'.1⟩ := hκ.emb.injective (congrArg Subtype.val h.symm)
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h1
    rw [Subtype.ext (eq_of_heq h2)]
  rcases nodeOf_eq_iff.1 h with h1 | h1
  · exact key x h1
  · rw [← hκ.pt_partner] at h1
    rw [← key _ h1, nodeOf_partner]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {E' : K → Type} [∀ b, NormedAddCommGroup (E' b)] [∀ b, NormedSpace ℝ (E' b)]

/-- **The parameters of the pieces and the numbers at the cut pairs, as a linear function of `(b, v')`**: the piece `b` has the parameters `b_x` at its nodal pairs and `λ_b(v')`. -/
def IsCut.pieceL (lam : ∀ b, E →L[ℝ] E' b) : ((X.nodes → ℂ) × E) →L[ℝ] (∀ b, ((Z b).nodes → ℂ) × E' b) × (hκ.CutNode → ℂ) :=
  (ContinuousLinearMap.pi fun b => (ContinuousLinearMap.pi fun e => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X.nodes => ℂ) (hκ.nodeMap b e)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((lam b).comp (ContinuousLinearMap.snd ℝ _ _))).prod (ContinuousLinearMap.pi fun e => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X.nodes => ℂ) e.1).comp (ContinuousLinearMap.fst ℝ _ _))

theorem IsCut.bijective_pieceL {lam : ∀ b, E →L[ℝ] E' b} (h : Bijective fun v b => lam b v) : Bijective (hκ.pieceL lam) := by
  classical
  constructor
  · rintro ⟨u, v⟩ ⟨u', v'⟩ h1
    have h2 : ∀ b, (fun e => u (hκ.nodeMap b e), lam b v) = (fun e => u' (hκ.nodeMap b e), lam b v') := fun b => congrFun (congrArg Prod.fst h1) b
    have h3 : ∀ e : hκ.CutNode, u e.1 = u' e.1 := fun e => congrFun (congrArg Prod.snd h1) e
    refine Prod.ext (funext fun e => ?_) (h.1 (funext fun b => congrArg Prod.snd (h2 b)))
    by_cases he : ∃ b e', hκ.nodeMap b e' = e
    · obtain ⟨b, e', rfl⟩ := he; exact congrFun (congrArg Prod.fst (h2 b)) e'
    · push Not at he; exact h3 ⟨e, he⟩
  · rintro ⟨q, c⟩
    obtain ⟨v, hv⟩ := h.2 fun b => (q b).2
    refine ⟨(fun e => if he : ∃ s : Σ b, (Z b).nodes, hκ.nodeMap s.1 s.2 = e then (q he.choose.1).1 he.choose.2 else c ⟨e, fun b e' h => he ⟨⟨b, e'⟩, h⟩⟩, v), Prod.ext (funext fun b => Prod.ext (funext fun e => ?_) (congrFun hv b)) (funext fun e => ?_)⟩
    · have he : ∃ s : Σ b, (Z b).nodes, hκ.nodeMap s.1 s.2 = hκ.nodeMap b e := ⟨⟨b, e⟩, rfl⟩
      refine (dif_pos he).trans ?_
      have h1 : he.choose = ⟨b, e⟩ := hκ.nodeMap_injective he.choose_spec
      rw [h1]
    · exact dif_neg fun ⟨s, hs⟩ => e.2 s.1 s.2 hs

/-- `pieceL` as an isomorphism. -/
def IsCut.pieceEquiv [FiniteDimensional ℝ E] (lam : ∀ b, E →L[ℝ] E' b) (h : Bijective fun v b => lam b v) : ((X.nodes → ℂ) × E) ≃L[ℝ] (∀ b, ((Z b).nodes → ℂ) × E' b) × (hκ.CutNode → ℂ) :=
  (LinearEquiv.ofBijective (hκ.pieceL lam).toLinearMap (hκ.bijective_pieceL h)).toContinuousLinearEquiv

theorem IsCut.pieceEquiv_fst [FiniteDimensional ℝ E] (lam : ∀ b, E →L[ℝ] E' b) (h : Bijective fun v b => lam b v) (u : (X.nodes → ℂ) × E) (b : K) : (hκ.pieceEquiv lam h u).1 b = (fun e => u.1 (hκ.nodeMap b e), lam b u.2) := rfl

theorem IsCut.pieceEquiv_snd [FiniteDimensional ℝ E] (lam : ∀ b, E →L[ℝ] E' b) (h : Bijective fun v b => lam b v) (u : (X.nodes → ℂ) × E) (e : hκ.CutNode) : (hκ.pieceEquiv lam h u).2 e = u.1 e.1 := rfl

end Coordinates

end SFT
