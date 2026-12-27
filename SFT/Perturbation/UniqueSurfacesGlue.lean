import SFT.Perturbation.EndGluingCompare
import SFT.Perturbation.CutPieces
import SFT.Perturbation.DiscFamilyScale

/-!
# Holomorphic comparison of two gluings

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

* **`IsEndGluing.exists_goodEmbedding`**: the embedding of `IsEndGluing.exists_embedding` is holomorphic, if the gluing maps are.
* **`exists_iso_of_range`**: two holomorphic embeddings `f : X → Z`, `g : Y → Z` with the same image differ by an isomorphism `X ≅ Y`, if the nodal pairs correspond.
* `exists_nodalDiscs_inner`: coordinates at the nodal points with given germs at the points off a set `I`, and unchanged at the points of `I`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

open NodedSurface Perturbation

/-! ## 1. The embedding -/

theorem good_of_injective {X Y : NodedSurface} {f : X.S → Y.S} (hf : Injective f) (h : ∀ x, Intertwines X.j Y.j f x) (x : X.S) : IsGoodMap X.j Y.j f x := isGoodMap_of_injOn (Eventually.of_forall h) univ_mem hf.injOn

/-- **The comparison of two gluings by a holomorphic embedding.** `Θ' : X → N₁` is onto; `Θ : S → N₂`; `ι : X → S`. See `IsEndGluing.exists_embedding`. -/
theorem IsEndGluing.exists_goodEmbedding {S E E' : Type} [Finite E'] {X N₁ N₂ : NodedSurface} {r s r' : ℝ} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {Θ : S → N₂.S} {R : Set N₂.S} (H : IsEndGluing r univ 𝔇 𝔓 Θ R) (hr1 : r ≤ 1) {ι : X.S → S} (hι : Injective ι)
    (hr' : r' < 1) {𝔇' : EndDiscs X.S E'} {𝔓' : EndPairs E'} {Θ' : X.S → N₁.S} (H' : IsEndGluing r' univ 𝔇' 𝔓' Θ' univ) (ht : 𝔇'.IsTop 𝔓'.A) {ε : E' → E} (hε : InjOn ε 𝔓'.A)
    (hA : ∀ e' ∈ 𝔓'.A, ε e' ∈ 𝔓.A) (hσ : ∀ e' ∈ 𝔓'.A, 𝔓.σ (ε e') = ε (𝔓'.σ e')) (h1 : ∀ e' ∈ 𝔓'.A, 𝔇.D (ε e') ⊆ range ι) (h2 : ∀ e ∈ 𝔓.A, e ∉ ε '' 𝔓'.A → Disjoint (𝔇.D e) (range ι))
    {κ : E' → ℂ} (hκ : ∀ e', κ e' ≠ 0) (hs : 0 < s) (hsr : s ≤ r') (hsκ : ∀ e' ∈ 𝔓'.A, s * ‖κ e'‖ ≤ r) (hc : ∀ e' ∈ 𝔓'.A, 𝔓.c (ε e') = 𝔓'.c e' * (κ e' * κ (𝔓'.σ e'))) (hcs : ∀ e' ∈ 𝔓'.A, ‖𝔓'.c e'‖ < s ^ 2)
    (h₁ : ∀ e' ∈ 𝔓'.A, ∀ p ∈ 𝔇'.D e', ‖κ e' * 𝔇'.h e' p‖ < 1 → ι p ∈ 𝔇.D (ε e') ∧ 𝔇.h (ε e') (ι p) = κ e' * 𝔇'.h e' p)
    (h₂ : ∀ e' ∈ 𝔓'.A, ∀ p, ι p ∈ 𝔇.D (ε e') → ‖𝔇.h (ε e') (ι p)‖ < ‖κ e'‖ → p ∈ 𝔇'.D e' ∧ 𝔇.h (ε e') (ι p) = κ e' * 𝔇'.h e' p)
    (hol' : ∀ p ∈ 𝔓'.dom 𝔇' r' univ, Intertwines X.j N₁.j Θ' p) (hol : ∀ p, ι p ∈ 𝔓.dom 𝔇 r univ → Intertwines X.j N₂.j (fun p => Θ (ι p)) p) :
    (∀ p ∈ 𝔓'.dom 𝔇' s univ, ι p ∈ 𝔓.dom 𝔇 r univ) ∧
    ∃ f : N₁.S → N₂.S, Injective f ∧ range f = Θ '' (𝔓.dom 𝔇 r univ ∩ range ι) ∧ (∀ p ∈ 𝔓'.dom 𝔇' s univ, f (Θ' p) = Θ (ι p)) ∧ ∀ x, Intertwines N₁.j N₂.j f x := by
  obtain ⟨a1, f, a2, a3, a4⟩ := H.exists_embedding hr1 hι hr'.le H' hε hA hσ h1 h2 hκ hs hsr hsκ hc hcs h₁ h₂
  have Hs := H'.shrink hr'.le hs hsr hcs
  have hs1 : s < 1 := hsr.trans_lt hr'
  have ho := Hs.isOpen_dom hs hs1.le isOpen_univ ht
  have hd : 𝔓'.dom 𝔇' s univ ⊆ 𝔓'.dom 𝔇' r' univ := fun p hp => ⟨hp.1, fun e he hce hpe => (hp.2 e he hce hpe).trans_le (mul_le_mul_of_nonneg_right hsr (norm_nonneg _))⟩
  refine ⟨a1, f, a2, a3, a4, fun x => ?_⟩
  obtain ⟨p, hp, rfl⟩ := (Hs.onto x).1 (mem_univ x)
  have hn := ho.mem_nhds hp
  obtain ⟨V, b1, b2, b3⟩ := Hs.exists_injOn hs1 ht ho hp
  have g₁ := isGoodMap_of_injOn (X := X) (Y := N₁) (Filter.mem_of_superset hn fun q hq => hol' q (hd hq)) b1 b3
  have g₂ := isGoodMap_of_injOn (X := X) (Y := N₂) (Θ := fun p => Θ (ι p)) (Filter.mem_of_superset hn fun q hq => hol q (a1 q hq)) b1 fun q hq q' hq' h =>
    b3 hq hq' (a2 (by rw [a4 q (b2 hq), a4 q' (b2 hq')]; exact h))
  exact intertwines_of_comp (g₁.inv ⟨V, b1, b3⟩) g₁ g₂ (by filter_upwards [hn] with q hq using a4 q hq)

/-! ## 2. Two embeddings with the same image -/

/-- **Two holomorphic embeddings with the same image differ by an isomorphism.** -/
theorem exists_iso_of_range {X Y Z : NodedSurface} {f : X.S → Z.S} {g : Y.S → Z.S} (hf : Injective f) (hg : Injective g) (hr : range f = range g) (h : ∀ x, Intertwines X.j Z.j f x) (h' : ∀ y, Intertwines Y.j Z.j g y)
    (hn : Sym2.map f '' X.nodes = Sym2.map g '' Y.nodes) : ∃ Φ : X.Iso Y, ∀ x, g (Φ.φ x) = f x := by
  let e : X.S ≃ Y.S := (Equiv.ofInjective f hf).trans ((Equiv.setCongr hr).trans (Equiv.ofInjective g hg).symm)
  have he : ∀ x, g (e x) = f x := fun x => congrArg Subtype.val ((Equiv.ofInjective g hg).apply_symm_apply ((Equiv.setCongr hr) (Equiv.ofInjective f hf x)))
  have he' : ∀ y, f (e.symm y) = g y := fun y => by rw [← he, e.apply_symm_apply]
  have hol : ∀ y, Intertwines Y.j X.j e.symm y := fun y => by
    -- `f⁻¹` near `g(y)`, composed with `g`
    obtain ⟨x, rfl⟩ := e.surjective y
    have gf := good_of_injective hf h x
    have hid : IsGoodMap X.j X.j (fun x => x) x := good_of_injective (f := fun x => x) (fun _ _ h => h) (fun _ => intertwines_id) x
    obtain ⟨γ, c1, c2, c3, c4⟩ := gf.inv ⟨univ, univ_mem, hf.injOn⟩
    have k1 : Intertwines Z.j X.j γ (f x) := intertwines_of_comp (e := γ) (gf.inv ⟨univ, univ_mem, hf.injOn⟩) gf hid c3
    have hgx := h' (e x)
    have k2 : Intertwines Y.j X.j (fun y => γ (g y)) (e x) := Intertwines.comp (χ := γ) (θ := g) (by rw [he]; exact k1) hgx
    refine k2.congr ?_
    have hgc : Tendsto g (𝓝 (e x)) (𝓝 (f x)) := by have := hgx.choose_spec.1.continuousAt.tendsto; rwa [he] at this
    filter_upwards [hgc.eventually c4] with y hy
    exact hf (by rw [he', hy])
  have good : ∀ y, IsGoodMap Y.j X.j e.symm y := good_of_injective e.symm.injective hol
  have hi : Injective (Sym2.map g) := Sym2.map.injective hg
  have hnn : Sym2.map e.symm '' Y.nodes = X.nodes := by
    refine (Sym2.map.injective hf).image_injective ?_
    rw [image_image, hn]
    refine image_congr fun q _ => ?_
    rw [Sym2.map_map]
    exact congrFun (congrArg Sym2.map (funext he')) q
  let Ψ := NodedSurface.isoOfGood e.symm good hnn
  refine ⟨Ψ.symm, fun x => ?_⟩
  have h1 : Ψ.φ (Ψ.symm.φ x) = x := Ψ.φ_symm_apply x
  have h2 : e.symm (Ψ.symm.φ x) = x := h1
  rw [← he', h2]

/-! ## 3. The coordinates -/

/-- **Coordinates at the nodal points** with the germs `ζ exp G_x(w, ζ)` for `x ∉ I`, which are the given ones for `x ∈ I`. -/
theorem exists_nodalDiscs_inner {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {Y : NodalSurface 0} (I : Set (nodalPts Y)) {G : nodalPts Y → W × ℂ → ℂ} {w₀ : W} (h : ∀ x ∉ I, IsHolFam (G x) w₀) :
    ∃ (O : Set W) (N : NodalDiscs Y W O) (r : ℝ), IsOpen O ∧ w₀ ∈ O ∧ 0 < r ∧ (∀ x ∈ I, ∀ w ∈ O, ∀ ζ, (N.Γ x).G (w, ζ) = ζ) ∧ ∀ x ∉ I, ∀ w ∈ O, ∀ ζ, ‖ζ‖ ≤ r → (N.Γ x).G (w, ζ) = ζ * Complex.exp (G x (w, ζ)) := by
  classical
  obtain ⟨O, N, r, hO, h0, hr, h1⟩ := Perturbation.exists_nodalDiscs_full (G := fun x => if x ∈ I then fun _ => 0 else G x) (w₀ := w₀) fun x => by
    by_cases hx : x ∈ I
    · rw [if_pos hx]; exact .const 0
    · rw [if_neg hx]; exact h x hx
  let N' : NodalDiscs Y W O := ⟨fun x => if x ∈ I then DiscFamily.idFam O else N.Γ x, fun x => if x ∈ I then DiscFamily.idFam O else N.Γ' x, fun x w hw z => ?_, fun x w hw z => ?_⟩
  · refine ⟨O, N', r, hO, h0, hr, fun x hx w hw ζ => ?_, fun x hx w hw ζ hζ => ?_⟩
    · change (if x ∈ I then DiscFamily.idFam O else N.Γ x).G (w, ζ) = ζ
      rw [if_pos hx]; rfl
    · change (if x ∈ I then DiscFamily.idFam O else N.Γ x).G (w, ζ) = _
      rw [if_neg hx, h1 x w hw ζ hζ, if_neg hx]
  · by_cases hx : x ∈ I
    · simp only [if_pos hx]; rfl
    · simp only [if_neg hx]; exact N.right x w hw z
  · by_cases hx : x ∈ I
    · simp only [if_pos hx]; rfl
    · simp only [if_neg hx]; exact N.left x w hw z

end SFT
