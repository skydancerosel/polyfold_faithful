import SFT.Perturbation.UniqueSurfacesNear
import SFT.Perturbation.UniqueSurfacesMember

/-!
# The members inside a glued surface

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, steps 2 and 3.

* `CutGluing.IsReal`: the member `T`, which is glued from pieces, is embedded by `f` in a surface `N` which is glued from these and other pieces, compatibly with the gluing maps, the nodal pairs and the marked points.
* **`CutGluing.exists_isReal`**: such an embedding exists for the same discs, up to factors.
* `NodalDiscs.exists_coord_lower`: on compact sets off the nodal points the coordinates `h_x` are bounded below.
* **`VaryGluing.eq_of_isReal`**: two members near the centre with the same image, the same nodal pairs and marked points and corresponding test points have the same coordinates in the family, and `f([s]) = f'([s])`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

open NodedSurface

section Real

variable {L : Type} {α : MarkedSurface L} {𝒟 : SmallDiskStructure α.X} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set W} {K : Type} [Finite K] {Z : K → NodalSurface 0}
  {κ : (NodedSurface.sigma Z).S → α.X.S} {B : NodalDiscs α.X W O} {hκ : IsCut α.X Z κ} {𝒟' : MultiDisks Z} {r₀ : ℝ} {w : W} {c : α.X.nodes → ℂ} {a' : MultiPar Z} {k' : ∀ b, AlmostComplexStructure E2 (Z b).S} {hk : ∀ b, (𝒟' b).AgreesOn (k' b)}

/-- **The member `T` in the surface `N`**: `ϑ` is the gluing map of `N` on the pieces of `T`, and `f(Θ_T(ζ)) = ϑ(ζ)` on the part of the pieces which is used for the radius `r₁`. -/
structure CutGluing.IsReal {T : MarkedSurface L} (G : CutGluing B 𝒟 hκ 𝒟' r₀ w c a' k' hk T) (r₁ : ℝ) (N : NodedSurface) (ϑ : (𝒟'.glued a' hk).S → N.S) (f : T.X.S → N.S) : Prop where
  inj : Injective f
  hol : ∀ x, Intertwines T.X.j N.j f x
  map : ∀ ζ ∈ ((nodalPairs α.X c).without (IsCut.inner κ hκ)).dom G.𝔇 r₁ univ, f (G.Θ ζ) = ϑ ζ
  nodes : Sym2.map f '' T.X.nodes = {e | ∃ p q, ∃ x : nodalPts α.X, κ p = x.1 ∧ κ q = (partner x).1 ∧ c (nodeOf x) = 0 ∧ e = s(ϑ (𝒟'.proj a' hk p), ϑ (𝒟'.proj a' hk q))}
  marks : ∀ l, f '' T.P l = (fun p => ϑ (𝒟'.proj a' hk p)) '' (κ ⁻¹' α.P l)

/-- The discs at the cut pairs do not meet the discs at the nodal points of the pieces. -/
theorem eq_of_proj_eq_cut (hd : hκ.IsDiscs 𝒟 𝒟') {x : nodalPts α.X} (hx : x ∉ IsCut.inner κ hκ) {p p' : (NodedSurface.sigma Z).S} (hp : p ∈ 𝒟'.dom a') (hp' : p' ∈ 𝒟'.dom a') (h : κ p' ∈ 𝒟.disk x 1)
    (he : 𝒟'.proj a' hk p' = 𝒟'.proj a' hk p) : p' = p := by
  rcases (MultiDisks.proj_eq_iff hk hp' hp).1 he with h1 | ⟨b, x', y, y', rfl, rfl, -, h2, -⟩
  · exact h1
  · have h3 : κ ⟨b, y⟩ ∈ 𝒟.disk (hκ.pt b x') 1 := ⟨((hd b x').2.1 y).1 h2.1, by rw [← (hd b x').1 y]; exact h2.2⟩
    exact absurd (IsCut.mem_inner hκ |>.2 ⟨b, x', eq_of_mem (disk_subset_cdisk _ _ h) (disk_subset_cdisk _ _ h3)⟩) hx

/-- A point of a piece whose image in the discs of the cut pairs is not deep lies in the domain. -/
theorem CutGluing.mem_dom {T : MarkedSurface L} (G : CutGluing B 𝒟 hκ 𝒟' r₀ w c a' k' hk T) {r₁ : ℝ} {p : (NodedSurface.sigma Z).S} (hp : p ∈ 𝒟'.dom a')
    (h : ∀ x ∉ IsCut.inner κ hκ, c (nodeOf x) ≠ 0 → κ p ∈ 𝒟.disk x 1 → ‖c (nodeOf x)‖ < r₁ * ‖B.coord 𝒟 w x (κ p)‖) (hd : hκ.IsDiscs 𝒟 𝒟') :
    𝒟'.proj a' hk p ∈ ((nodalPairs α.X c).without (IsCut.inner κ hκ)).dom G.𝔇 r₁ univ := by
  refine ⟨mem_univ _, fun x hx hc hpx => ?_⟩
  rw [G.disc] at hpx
  obtain ⟨p', h1, h2⟩ := hpx
  obtain rfl := eq_of_proj_eq_cut hd hx.2 hp (G.coord x hx.2 p' h1).1 h1 h2
  rw [(G.coord x hx.2 p' h1).2]
  exact h x hx.2 hc h1

theorem CutGluing.mem_dom_of_marks {T : MarkedSurface L} (G : CutGluing B 𝒟 hκ 𝒟' r₀ w c a' k' hk T) (r₁ : ℝ) (hm : Disjoint 𝒟.union α.marks) {p : (NodedSurface.sigma Z).S} (hp : κ p ∈ α.marks) (hpd : p ∈ 𝒟'.dom a') (hd : hκ.IsDiscs 𝒟 𝒟') :
    𝒟'.proj a' hk p ∈ ((nodalPairs α.X c).without (IsCut.inner κ hκ)).dom G.𝔇 r₁ univ :=
  G.mem_dom hpd (fun x _ _ h => absurd hp (disjoint_left.1 hm (mem_union.2 ⟨x, disk_subset_cdisk _ _ h⟩))) hd

theorem CutGluing.mem_dom_of_node {T : MarkedSurface L} (G : CutGluing B 𝒟 hκ 𝒟' r₀ w c a' k' hk T) (r₁ : ℝ) {p : (NodedSurface.sigma Z).S} {x : nodalPts α.X} (hp : κ p = x.1) (hc : c (nodeOf x) = 0) (hpd : p ∈ 𝒟'.dom a') (hd : hκ.IsDiscs 𝒟 𝒟') :
    𝒟'.proj a' hk p ∈ ((nodalPairs α.X c).without (IsCut.inner κ hκ)).dom G.𝔇 r₁ univ :=
  G.mem_dom hpd (fun y _ h1 h => absurd (eq_of_mem (x := y) (y := x) (disk_subset_cdisk _ _ h) ⟨hp ▸ 𝒟.mem x, by rw [hp, 𝒟.zero, norm_zero]; exact zero_le_one⟩ ▸ hc) h1) hd

/-- **The member is embedded in the glued surface.** The marked points and the nodal points of the pieces lie in the domains. -/
theorem CutGluing.exists_isReal {T : MarkedSurface L} (G : CutGluing B 𝒟 hκ 𝒟' r₀ w c a' k' hk T) (hr0 : r₀ < 1) (hm : Disjoint 𝒟.union α.marks) (hd : hκ.IsDiscs 𝒟 𝒟') (hdm : ∀ p, κ p ∈ α.marks → p ∈ 𝒟'.dom a')
    (hdn : ∀ p, ∀ x : nodalPts α.X, κ p = x.1 → c (nodeOf x) = 0 → p ∈ 𝒟'.dom a') {S E : Type} {N : NodedSurface} {r : ℝ} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {Θ : S → N.S} {R : Set N.S}
    (H : IsEndGluing r univ 𝔇 𝔓 Θ R) (hr : 0 < r) (hr1 : r ≤ 1) {ι : (𝒟'.glued a' hk).S → S} (hι : Injective ι) {ε : nodalPts α.X → E} {u : nodalPts α.X → ℂ} {M : ℝ} (hs : IsScaledCut B 𝒟 hκ w c (𝒟'.proj a' hk) 𝔇 𝔓 ι ε u M)
    (hM : r ≤ M * r₀) (hc : ∀ x ∉ IsCut.inner κ hκ, ‖c (nodeOf x)‖ < (r / M) ^ 2) (hol : ∀ p, ι p ∈ 𝔓.dom 𝔇 r univ → Intertwines (𝒟'.glued a' hk).j N.j (fun p => Θ (ι p)) p) :
    ∃ f, G.IsReal (r / M) N (fun ζ => Θ (ι ζ)) f ∧ range f = Θ '' (𝔓.dom 𝔇 r univ ∩ range ι) := by
  obtain ⟨-, f, h1, h2, h3, h4⟩ := G.exists_member_embedding hr0 H hr hr1 hι hs hM hc hol
  refine ⟨f, ⟨h1, h4, h3, ?_, fun l => ?_⟩, h2⟩
  · rw [G.node]
    have key : ∀ p, ∀ x : nodalPts α.X, κ p = x.1 → c (nodeOf x) = 0 → f (G.Θ (𝒟'.proj a' hk p)) = Θ (ι (𝒟'.proj a' hk p)) := fun p x a1 a2 => h3 _ (G.mem_dom_of_node _ a1 a2 (hdn p x a1 a2) hd)
    ext e; constructor
    · rintro ⟨_, ⟨p, q, x, a1, a2, a3, rfl⟩, rfl⟩
      exact ⟨p, q, x, a1, a2, a3, by rw [Sym2.map_mk, key p x a1 a3, key q (partner x) a2 (by rwa [nodeOf_partner])]⟩
    · rintro ⟨p, q, x, a1, a2, a3, rfl⟩
      exact ⟨_, ⟨p, q, x, a1, a2, a3, rfl⟩, by rw [Sym2.map_mk, key p x a1 a3, key q (partner x) a2 (by rwa [nodeOf_partner])]⟩
  · rw [G.mark, image_image]
    exact image_congr fun p hp => h3 _ (G.mem_dom_of_marks _ hm (mem_iUnion.2 ⟨l, hp⟩) (hdm p (mem_iUnion.2 ⟨l, hp⟩)) hd)

/-- **The coordinates are bounded below** on compact sets off the nodal points. -/
theorem NodalDiscs.exists_coord_lower (B : NodalDiscs α.X W O) {w₀ : W} (h₀ : w₀ ∈ O) {ι : Type} [Finite ι] {C : ι → Set α.X.S} (hC : ∀ i, IsCompact (C i)) (hCn : ∀ i, ∀ p ∈ C i, p ∉ nodalPts α.X) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ w in 𝓝 w₀, ∀ i, ∀ p ∈ C i, ∀ x, p ∈ 𝒟.disk x 1 → η ≤ ‖B.coord 𝒟 w x p‖ := by
  have h1 : ∀ i x, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ w in 𝓝 w₀, ∀ p ∈ C i, p ∈ 𝒟.disk x 1 → η ≤ ‖B.coord 𝒟 w x p‖ := fun i x => by
    set A : Set ℂ := closedBall 0 1 ∩ 𝒟.pt x ⁻¹' C i with hA
    have hA1 : IsCompact A := by
      have h2 : ContinuousOn (𝒟.pt x) (closedBall 0 1) := (𝒟.chart x).continuousOn_symm.mono (𝒟.target x)
      exact (isCompact_closedBall _ _).of_isClosed_subset (h2.preimage_isClosed_of_isClosed isClosed_closedBall (hC i).isClosed) inter_subset_left
    have hG : ∀ z, ContinuousAt (fun q : W × ℂ => ‖(B.Γ x).G q‖) (w₀, z) := fun z => ((B.Γ x).smooth w₀ h₀ z).continuousAt.norm
    have h3 : ∀ z ∈ A, 0 < ‖(B.Γ x).G (w₀, z)‖ := fun z hz => norm_pos_iff.2 fun h => by
      have h4 := B.left x w₀ h₀ z
      have h5 := B.left x w₀ h₀ 0
      rw [h] at h4; rw [(B.Γ x).zero w₀ h₀] at h5
      have h6 : z = 0 := h4.symm.trans h5
      have h7 : 𝒟.pt x z ∈ C i := hz.2
      rw [h6, pt_zero] at h7
      exact hCn i _ h7 x.2
    obtain ⟨m, hm, h4⟩ : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ A, m < ‖(B.Γ x).G (w₀, z)‖ := by
      rcases A.eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, fun z hz => absurd hz (by rw [h]; exact notMem_empty z)⟩
      · obtain ⟨z, hz, h5⟩ := hA1.exists_isMinOn h (f := fun z => ‖(B.Γ x).G (w₀, z)‖) fun z _ => ((hG z).comp (f := fun z : ℂ => (w₀, z)) (by fun_prop)).continuousWithinAt
        exact ⟨_, half_pos (h3 z hz), fun z' hz' => (half_lt_self (h3 z hz)).trans_le (h5 hz')⟩
    have h5 : ∀ᶠ w in 𝓝 w₀, ∀ z ∈ A, m < ‖(B.Γ x).G (w, z)‖ := hA1.eventually_forall_of_forall_eventually fun z hz => (hG z).eventually (lt_mem_nhds (h4 z hz))
    filter_upwards [Ioo_mem_nhdsGT hm] with η hη
    filter_upwards [h5] with w hw p hp hpd
    refine hη.2.le.trans (hw _ ⟨mem_closedBall_zero_iff.2 hpd.2.le, ?_⟩).le
    change 𝒟.pt x (𝒟.chart x p) ∈ C i
    rwa [pt_chart hpd.1]
  obtain ⟨η, h2, h3⟩ := ((eventually_all.2 fun i => eventually_all.2 fun x => h1 i x).and self_mem_nhdsWithin).exists
  refine ⟨η, h3, (eventually_all.2 fun i => eventually_all.2 fun x => h2 i x).mono fun w h i p hp x hx => h i x p hp hx⟩

end Real

section Compare

variable {L : Type} {α : MarkedSurface L} {K : Type} [Fintype K] {β : K → MarkedSurface L} {F' : ∀ b, LocalFamily (β b)} {κ : (NodedSurface.sigma fun b => (β b).X).S → α.X.S}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {F : LocalFamily α} {O : Set (P × F.𝔡.E)} {B : NodalDiscs α.X (P × F.𝔡.E) O} {τ₀ : P}

/-- **Neighbourhoods and tests with which a member is determined by its image**: `C_t` are compact neighbourhoods of the test points `t`; `z = (τ, (q, u))` are the coordinates of the members, and `N` is a neighbourhood of `0` in the
parameters `(a, v)` of the family. -/
structure VaryGluing.CompareData (S : VaryGluing F B τ₀) (hκ : IsCut α.X (fun b => (β b).X) κ) {lam : ∀ b, F.𝔡.E →L[ℝ] (F' b).𝔡.E} (hbij : Bijective fun v b => lam b v) where
  T : Finset α.X.S
  V : α.X.S → Set α.X.S
  C : α.X.S → Set α.X.S
  mem : ∀ t : T, t.1 ∉ nodalPts α.X ∧ IsCompact (C t) ∧ C t ∈ 𝓝 t.1
  η : ℝ
  η_pos : 0 < η
  N : Set F.Param
  /-- the member with the coordinates `z` -/
  glue : ∀ᶠ z in 𝓝 (τ₀, (0 : (∀ b, (F' b).Param) × (hκ.CutNode → ℂ))), ∀ u : F.Param, u = (hκ.pieceEquiv lam hbij).symm z.2 → ∀ q : ∀ b, (F' b).O, (∀ b, (q b).1 = z.2.1 b) →
    (S.o (z.1, S.A (z.1, u))).1 = S.A (z.1, u) ∧ (S.o (z.1, S.A (z.1, u))).1 ∈ N ∧ (∀ t : T, ∀ p ∈ C t, ∀ x, p ∈ F.𝒟.disk x 1 → η ≤ ‖B.coord F.𝒟 (z.1, u.2) x p‖) ∧
    ∃ G : CutGluing B F.𝒟 hκ (fun b => (F' b).𝒟) S.r (z.1, u.2) (fun e => gluingConst (u.1 e)) (fun b => (F' b).c .exponential (q b)) (fun b => (F' b).𝔡.j (q b).1.2) (fun b => (F' b).agreesOn (q b)) (F.surf .exponential (S.o (z.1, S.A (z.1, u)))),
      G.MapsNear (fun t : T => C t) fun t : T => V t
  /-- a member is determined by its image -/
  unique : ∀ o o' : F.O, o.1 ∈ N → o'.1 ∈ N → ∀ (Y : NodedSurface) (f : (F.surf .exponential o).X.S → Y.S) (f' : (F.surf .exponential o').X.S → Y.S), Injective f → Injective f' → range f = range f' →
      (∀ x, Intertwines (F.surf .exponential o).X.j Y.j f x) → (∀ x, Intertwines (F.surf .exponential o').X.j Y.j f' x) → Sym2.map f '' (F.surf .exponential o).X.nodes = Sym2.map f' '' (F.surf .exponential o').X.nodes →
      (∀ l, f '' (F.surf .exponential o).P l = f' '' (F.surf .exponential o').P l) →
      (∀ p ∈ T, ∃ q ∈ V p, ∃ q' ∈ V p, f (F.𝒟.proj (F.c .exponential o) q) = f' (F.𝒟.proj (F.c .exponential o') q')) →
      o' = o ∧ ∀ p ∈ F.𝒟.dom (F.c .exponential o), f (F.𝒟.proj (F.c .exponential o) p) = f' (F.𝒟.proj (F.c .exponential o') p)

theorem VaryGluing.exists_compareData (S : VaryGluing F B τ₀) (hF : IsUniformizing .exponential F) (hst : α.IsStable) (hκ : IsCut α.X (fun b => (β b).X) κ) (h₀ : (τ₀, (0 : F.𝔡.E)) ∈ O)
    (hB : ∀ x ∈ IsCut.inner κ hκ, ∀ w ∈ O, ∀ z, (B.Γ x).G (w, z) = z) (hd : hκ.IsDiscs F.𝒟 fun b => (F' b).𝒟) {lam : ∀ b, F.𝔡.E →L[ℝ] (F' b).𝔡.E} (hbij : Bijective fun v b => lam b v)
    (hlam : ∀ᶠ v in 𝓝 (0 : F.𝔡.E), ∀ b p, Intertwines ((F' b).𝔡.j (lam b v)) (F.𝔡.j v) (fun p => κ ⟨b, p⟩) p) : Nonempty (S.CompareData hκ hbij) := by
  classical
  have : LocallyCompactSpace α.X.S := ChartedSpace.locallyCompactSpace E2 _
  obtain ⟨T, V, hT, N, hN, hu⟩ := exists_unique_embedding hF hst
  have h1 : ∀ t : T, ∃ C : Set α.X.S, IsCompact C ∧ C ∈ 𝓝 t.1 ∧ C ⊆ interior (V t) ∩ (nodalPts α.X)ᶜ := fun t => by
    obtain ⟨C, a1, a2, a3⟩ := exists_compact_subset (isOpen_interior.inter (finite_nodalPts α.X).isClosed.isOpen_compl) (⟨mem_interior_iff_mem_nhds.2 (hT t t.2).2, (hT t t.2).1⟩ : t.1 ∈ interior (V t) ∩ (nodalPts α.X)ᶜ)
    exact ⟨C, a1, mem_interior_iff_mem_nhds.1 a2, a3⟩
  choose C0 c1 c2 c3 using h1
  let C : α.X.S → Set α.X.S := fun t => if h : t ∈ T then C0 ⟨t, h⟩ else ∅
  have hC : ∀ t : T, C t = C0 t := fun t => dif_pos t.2
  obtain ⟨η, hη, h2⟩ := B.exists_coord_lower (𝒟 := F.𝒟) h₀ (ι := T) (C := fun t => C t) (fun t => by rw [hC]; exact c1 t) fun t p hp => (c3 t (hC t ▸ hp)).2
  have h3 := S.exists_nearGluing hF hst hκ hB hd hbij hlam (ι := T) (C := fun t => C t) (W := fun t => interior (V t)) (fun t => by rw [hC]; exact c1 t) (fun t p hp => (c3 t (hC t ▸ hp)).2) (fun t => isOpen_interior) fun t p hp => (c3 t (hC t ▸ hp)).1
  set Λ := hκ.pieceEquiv lam hbij with hΛ
  have t0 : Tendsto (fun z : P × ((∀ b, (F' b).Param) × (hκ.CutNode → ℂ)) => (z.1, Λ.symm z.2)) (𝓝 (τ₀, 0)) (𝓝 (τ₀, 0)) := by
    have h : Continuous fun z : P × ((∀ b, (F' b).Param) × (hκ.CutNode → ℂ)) => (z.1, Λ.symm z.2) := continuous_fst.prodMk (Λ.symm.continuous.comp continuous_snd)
    have h2 := h.tendsto (τ₀, 0)
    rwa [map_zero] at h2
  have t1 : Tendsto (fun z : P × ((∀ b, (F' b).Param) × (hκ.CutNode → ℂ)) => S.A (z.1, Λ.symm z.2)) (𝓝 (τ₀, 0)) (𝓝 0) := (continuous_snd.tendsto _).comp (S.tendsto_A.comp t0)
  have t2 : Tendsto (fun z : P × ((∀ b, (F' b).Param) × (hκ.CutNode → ℂ)) => (z.1, (Λ.symm z.2).2)) (𝓝 (τ₀, 0)) (𝓝 (τ₀, 0)) := ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto (τ₀, (0 : F.Param))).comp t0
  refine ⟨⟨T, V, C, fun t => ⟨(hT t t.2).1, by rw [hC]; exact c1 t, by rw [hC]; exact c2 t⟩, η, hη, N, ?_, hu⟩⟩
  filter_upwards [h3, t1.eventually hN, t2.eventually h2] with z k1 k2 k3
  rintro u rfl q hq
  obtain ⟨m1, G, m2⟩ := k1 _ rfl q hq
  refine ⟨m1, by rw [m1]; exact k2, k3, G, fun i p hp => ?_⟩
  obtain ⟨n1, s, n2, n3⟩ := m2 i p hp
  exact ⟨n1, s, interior_subset n2, n3⟩

end Compare

end SFT
