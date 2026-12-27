import SFT.Perturbation.UniqueSurfacesGlue
import SFT.Perturbation.DecompositionEquiv

/-!
# A gluing of pieces contains the member of the family with the same data

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 2.

A surface `T` is glued at the cut pairs from the pieces `Z_k`, with the coordinates `h_x` and the constants `c` (`CutGluing`). Another surface `N` is glued from surfaces `N_b`, among them the pieces `Z_k`, with the coordinates `κ_x h_x` and the constants `κ_x κ_{x'} c`.
* **`CutGluing.exists_member_embedding`**: then `T` embeds into `N`, holomorphically and compatibly with the gluing maps. The image is the part of `N` which is glued from the `Z_k`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

open NodedSurface Perturbation

variable {L : Type} {α : MarkedSurface L} {𝒟 : SmallDiskStructure α.X} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set W} {K : Type} [Finite K] {Z : K → NodalSurface 0}
  {κ : (NodedSurface.sigma Z).S → α.X.S} {B : NodalDiscs α.X W O} {hκ : IsCut α.X Z κ} {𝒟' : MultiDisks Z} {r₀ : ℝ} {w : W} {c : α.X.nodes → ℂ} {a' : MultiPar Z} {k' : ∀ b, AlmostComplexStructure E2 (Z b).S} {hk : ∀ b, (𝒟' b).AgreesOn (k' b)}

/-- **The data `(𝔇, 𝔓)` at the points `ε_x` are those of the cut pairs, multiplied by `κ_x`**: `ι` is the inclusion of the pieces, `|κ_x| = M`. -/
structure IsScaledCut {S : Type} (B : NodalDiscs α.X W O) (𝒟 : SmallDiskStructure α.X) (hκ : IsCut α.X Z κ) (w : W) (c : α.X.nodes → ℂ) {G : Type} (proj : (NodedSurface.sigma Z).S → G) {E : Type} (𝔇 : EndDiscs S E) (𝔓 : EndPairs E) (ι : G → S) (ε : nodalPts α.X → E) (u : nodalPts α.X → ℂ) (M : ℝ) : Prop where
  pos : 0 < M
  norm : ∀ x, ‖u x‖ = M
  inj : InjOn ε (IsCut.inner κ hκ)ᶜ
  mem : ∀ x ∉ IsCut.inner κ hκ, ε x ∈ 𝔓.A ∧ 𝔓.σ (ε x) = ε (partner x) ∧ 𝔓.c (ε x) = c (nodeOf x) * (u x * u (partner x))
  /-- the discs are `|κ_x h_x| < 1` -/
  onto : ∀ x ∉ IsCut.inner κ hκ, ∀ y ∈ 𝔇.D (ε x), ∃ p, κ p ∈ 𝒟.disk x 1 ∧ y = ι (proj p)
  disc : ∀ x ∉ IsCut.inner κ hκ, ∀ p, κ p ∈ 𝒟.disk x 1 → ((ι (proj p) ∈ 𝔇.D (ε x) ↔ M * ‖B.coord 𝒟 w x (κ p)‖ < 1) ∧ (M * ‖B.coord 𝒟 w x (κ p)‖ < 1 → 𝔇.h (ε x) (ι (proj p)) = u x * B.coord 𝒟 w x (κ p)))
  other : ∀ e ∈ 𝔓.A, (∀ x ∉ IsCut.inner κ hκ, ε x ≠ e) → Disjoint (𝔇.D e) (range ι)

/-- **The member embeds.** The marked points and the nodal pairs of the image are those which come from the pieces. -/
theorem CutGluing.exists_member_embedding {T : MarkedSurface L} (G : CutGluing B 𝒟 hκ 𝒟' r₀ w c a' k' hk T) (hr0 : r₀ < 1) {S E : Type} {N : NodedSurface} {r : ℝ} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {Θ : S → N.S} {R : Set N.S}
    (H : IsEndGluing r univ 𝔇 𝔓 Θ R) (hr : 0 < r) (hr1 : r ≤ 1) {ι : (𝒟'.glued a' hk).S → S} (hι : Injective ι) {ε : nodalPts α.X → E} {u : nodalPts α.X → ℂ} {M : ℝ} (hs : IsScaledCut B 𝒟 hκ w c (𝒟'.proj a' hk) 𝔇 𝔓 ι ε u M)
    (hM : r ≤ M * r₀) (hc : ∀ x ∉ IsCut.inner κ hκ, ‖c (nodeOf x)‖ < (r / M) ^ 2) (hol : ∀ p, ι p ∈ 𝔓.dom 𝔇 r univ → Intertwines (𝒟'.glued a' hk).j N.j (fun p => Θ (ι p)) p) :
    (∀ p ∈ ((nodalPairs α.X c).without (IsCut.inner κ hκ)).dom G.𝔇 (r / M) univ, ι p ∈ 𝔓.dom 𝔇 r univ) ∧
    ∃ f : T.X.S → N.S, Injective f ∧ range f = Θ '' (𝔓.dom 𝔇 r univ ∩ range ι) ∧ (∀ p ∈ ((nodalPairs α.X c).without (IsCut.inner κ hκ)).dom G.𝔇 (r / M) univ, f (G.Θ p) = Θ (ι p)) ∧ (∀ x, Intertwines T.X.j N.j f x) := by
  have hM0 := hs.pos
  have hA : ∀ x, x ∈ ((nodalPairs α.X c).without (IsCut.inner κ hκ)).A → x ∉ IsCut.inner κ hκ := fun x hx => hx.2
  have hu : ∀ x, u x ≠ 0 := fun x => norm_pos_iff.1 (by rw [hs.norm]; exact hM0)
  refine H.exists_goodEmbedding (X := 𝒟'.glued a' hk) (N₁ := ofNodal T.X) (N₂ := N) hr1 hι hr0 G.gluing G.top (ε := ε) (κ := u) (fun x hx y hy h => hs.inj (hA x hx) (hA y hy) h) (fun x hx => (hs.mem x (hA x hx)).1) (fun x hx => (hs.mem x (hA x hx)).2.1) (fun x hx y hy => ?_) (fun e he h => hs.other e he fun x hx hxe => h ⟨x, ⟨?_, hx⟩, hxe⟩) hu
    (div_pos hr hM0) (by rw [div_le_iff₀ hM0, mul_comm]; exact hM) (fun x _ => by rw [hs.norm, div_mul_cancel₀ _ hM0.ne']) (fun x hx => (hs.mem x (hA x hx)).2.2) (fun x hx => hc x (hA x hx)) (fun x hx q hq h => ?_) (fun x hx q hq h => ?_) G.hol hol
  · obtain ⟨p, -, rfl⟩ := hs.onto x (hA x hx) y hy; exact ⟨_, rfl⟩
  · exact mem_univ x
  · rw [G.disc] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have h1 := (G.coord x (hA x hx) p hp).2
    rw [h1, norm_mul, hs.norm] at h
    rw [h1]
    exact ⟨((hs.disc x (hA x hx) p hp).1).2 h, (hs.disc x (hA x hx) p hp).2 h⟩
  · obtain ⟨p, hp, h2⟩ := hs.onto x (hA x hx) _ hq
    obtain rfl := hι h2
    refine ⟨by rw [G.disc]; exact ⟨p, hp, rfl⟩, ?_⟩
    rw [(G.coord x (hA x hx) p hp).2]
    exact (hs.disc x (hA x hx) p hp).2 (((hs.disc x (hA x hx) p hp).1).1 hq)

/-- **Two embeddings of members with the same image are equal**, if they are near the identity: `o' = o`, and `f' ∘ [·] = f ∘ [·]`. The neighbourhoods depend only on the family. -/
theorem exists_unique_embedding {F : LocalFamily α} (hF : IsUniformizing .exponential F) (hst : α.IsStable) : ∃ (T : Finset α.X.S) (V : α.X.S → Set α.X.S), (∀ p ∈ T, p ∉ nodalPts α.X ∧ V p ∈ 𝓝 p) ∧
    ∃ N ∈ 𝓝 (0 : F.Param), ∀ o o' : F.O, o.1 ∈ N → o'.1 ∈ N → ∀ (Y : NodedSurface) (f : (F.surf .exponential o).X.S → Y.S) (f' : (F.surf .exponential o').X.S → Y.S), Injective f → Injective f' → range f = range f' →
      (∀ x, Intertwines (F.surf .exponential o).X.j Y.j f x) → (∀ x, Intertwines (F.surf .exponential o').X.j Y.j f' x) → Sym2.map f '' (F.surf .exponential o).X.nodes = Sym2.map f' '' (F.surf .exponential o').X.nodes →
      (∀ l, f '' (F.surf .exponential o).P l = f' '' (F.surf .exponential o').P l) →
      (∀ p ∈ T, ∃ q ∈ V p, ∃ q' ∈ V p, f (F.𝒟.proj (F.c .exponential o) q) = f' (F.𝒟.proj (F.c .exponential o') q')) →
      o' = o ∧ ∀ p ∈ F.𝒟.dom (F.c .exponential o), f (F.𝒟.proj (F.c .exponential o) p) = f' (F.𝒟.proj (F.c .exponential o') p) := by
  obtain ⟨T, V, hT, N, hN, h⟩ := exists_testPoints hF hst
  refine ⟨T, V, hT, N, hN, fun o o' ho ho' Y f f' hf hf' hr h1 h2 hn hP hV => ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_iso_of_range (X := ofNodal (F.surf .exponential o).X) (Y := ofNodal (F.surf .exponential o').X) (Z := Y) hf hf' hr h1 h2 hn
  obtain ⟨h3, h4⟩ := h o o' ho ho' ⟨⟨Φ.φ, Φ.holo, fun i => i.elim0, Φ.nodes⟩, fun l => hf'.image_injective (by rw [image_image, ← hP l]; exact image_congr fun x _ => hΦ x)⟩ fun p hp => by
    obtain ⟨q, hq, q', hq', e⟩ := hV p hp
    exact ⟨q, hq, q', hq', hf' ((hΦ _).trans e)⟩
  exact ⟨h3, fun p hp => (hΦ _).symm.trans (congrArg f' (h4 p hp))⟩

/-- The image of an injective holomorphic map between surfaces is open. -/
theorem isOpen_range_of_intertwines {X Y : NodedSurface} {f : X.S → Y.S} (hf : Injective f) (h : ∀ x, Intertwines X.j Y.j f x) : IsOpen (range f) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨γ, -, c2, -, c4⟩ := (good_of_injective hf h x).inv ⟨univ, univ_mem, hf.injOn⟩
  filter_upwards [c4] with y hy using ⟨_, hy⟩

/-- **Two systems of disjoint embeddings of connected nodal surfaces `X_i`, `X'_i` with the same total image have the same images `f_i(X_i) = f'_i(X'_i)`**, if `f_i(X_i)` meets `f'_i(X'_i)` for every `i`. The nodal pairs in the images also agree. -/
theorem range_eq_of_iUnion {I : Type} {X X' : I → NodalSurface 0} {Y : NodedSurface} {f : ∀ i, (X i).S → Y.S} {f' : ∀ i, (X' i).S → Y.S} (hf : ∀ i, Injective (f i)) (hf' : ∀ i, Injective (f' i)) (h : ∀ i x, Intertwines (X i).j Y.j (f i) x) (h' : ∀ i x, Intertwines (X' i).j Y.j (f' i) x)
    (hd : ∀ i j x y, f i x = f j y → i = j) (hd' : ∀ i j x y, f' i x = f' j y → i = j) (hr : ⋃ i, range (f i) = ⋃ i, range (f' i)) (hn : ⋃ i, Sym2.map (f i) '' (X i).nodes = ⋃ i, Sym2.map (f' i) '' (X' i).nodes) (hp : ∀ i, ∃ x y, f i x = f' i y) (i : I) :
    range (f i) = range (f' i) ∧ Sym2.map (f i) '' (X i).nodes = Sym2.map (f' i) '' (X' i).nodes := by
  have key : ∀ {X X' : I → NodalSurface 0} {f : ∀ i, (X i).S → Y.S} {f' : ∀ i, (X' i).S → Y.S}, (∀ i, Injective (f' i)) → (∀ i x, Intertwines (X i).j Y.j (f i) x) → (∀ i x, Intertwines (X' i).j Y.j (f' i) x) →
      (∀ i j x y, f' i x = f' j y → i = j) → ⋃ i, range (f i) = ⋃ i, range (f' i) → ⋃ i, Sym2.map (f i) '' (X i).nodes = ⋃ i, Sym2.map (f' i) '' (X' i).nodes → (∀ i, ∃ x y, f i x = f' i y) → ∀ i, range (f i) ⊆ range (f' i) := by
    intro X X' f f' hf' h h' hd' hr hn hp i
    have h1 : ∀ x, ∃ j, f i x ∈ range (f' j) := fun x => mem_iUnion.1 (hr ▸ mem_iUnion.2 ⟨i, x, rfl⟩)
    choose g hg using h1
    have hu : ∀ x j, f i x ∈ range (f' j) → g x = j := fun x j ⟨y, hy⟩ => by
      obtain ⟨y', hy'⟩ := hg x; exact hd' _ _ y' y (hy'.trans hy.symm)
    have hloc : IsLocallyConstant g := by
      refine IsLocallyConstant.iff_eventually_eq g |>.2 fun x => ?_
      have h2 : ContinuousAt (f i) x := (h i x).choose_spec.1.continuousAt
      filter_upwards [h2 ((isOpen_range_of_intertwines (X := ofNodal (X' (g x))) (hf' _) (h' _)).mem_nhds (hg x))] with y hy using hu y _ hy
    have hnode : ∀ x y, s(x, y) ∈ (X i).nodes → g x = g y := fun x y hxy => by
      have h2 : s(f i x, f i y) ∈ ⋃ i, Sym2.map (f' i) '' (X' i).nodes := hn ▸ mem_iUnion.2 ⟨i, _, hxy, rfl⟩
      obtain ⟨j, e, -, he⟩ := mem_iUnion.1 h2
      induction e with
      | _ a b =>
        rcases Sym2.eq_iff.1 (he : s(f' j a, f' j b) = _) with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [hu x j ⟨a, h3⟩, hu y j ⟨b, h4⟩]
        · rw [hu x j ⟨b, h4⟩, hu y j ⟨a, h3⟩]
    obtain ⟨x₀, y₀, h0⟩ := hp i
    rintro _ ⟨x, rfl⟩
    have hc : g x = g x₀ := by
      have h3 : ConnectedSpace (Quot fun x y : (ofNodal (X i)).S => s(x, y) ∈ (ofNodal (X i)).nodes) := (X i).connected
      exact eq_of_locallyConstant (X := ofNodal (X i)) hloc hnode (ConnectedComponents.coe_eq_coe.2 (by rw [PreconnectedSpace.connectedComponent_eq_univ, PreconnectedSpace.connectedComponent_eq_univ]))
    have h2 := hg x
    rwa [hc, hu x₀ i ⟨y₀, h0.symm⟩] at h2
  have hrr := Subset.antisymm (key hf' h h' hd' hr hn hp i) (key hf h' h hd hr.symm hn.symm (fun i => let ⟨x, y, h⟩ := hp i; ⟨y, x, h.symm⟩) i)
  refine ⟨hrr, ?_⟩
  have key2 : ∀ {X X' : I → NodalSurface 0} {f : ∀ i, (X i).S → Y.S} {f' : ∀ i, (X' i).S → Y.S}, (∀ i j x y, f' i x = f' j y → i = j) → range (f i) ⊆ range (f' i) → ⋃ i, Sym2.map (f i) '' (X i).nodes = ⋃ i, Sym2.map (f' i) '' (X' i).nodes →
      Sym2.map (f i) '' (X i).nodes ⊆ Sym2.map (f' i) '' (X' i).nodes := by
    rintro X X' f f' hd' hr hn _ ⟨e, he, rfl⟩
    have h2 : Sym2.map (f i) e ∈ ⋃ i, Sym2.map (f' i) '' (X' i).nodes := hn ▸ mem_iUnion.2 ⟨i, _, he, rfl⟩
    obtain ⟨j, e', he', h3⟩ := mem_iUnion.1 h2
    have hj : j = i := by
      induction e with
      | _ a b =>
        induction e' with
        | _ a' b' =>
          obtain ⟨c, hc⟩ := hr ⟨a, rfl⟩
          rcases Sym2.eq_iff.1 (h3 : s(f' j a', f' j b') = s(f i a, f i b)) with ⟨h4, -⟩ | ⟨-, h4⟩
          · exact hd' _ _ _ _ (h4.trans hc.symm)
          · exact hd' _ _ _ _ (h4.trans hc.symm)
    subst hj
    exact ⟨e', he', h3⟩
  exact Subset.antisymm (key2 hd' hrr.subset hn) (key2 hd hrr.superset hn.symm)

end SFT
