import SFT.Perturbation.CutGluing

/-!
# The members of the families of the pieces as local coordinates

Source: HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.13; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Section 17.

`F` is a uniformizing family of `α`, cut into the pieces `Z_b` with families `F'_b`, and `λ_b` are the linear maps for which the piece `b` of `α` with the structure `j(v)` is `Z_b` with the structure `j_b(λ_b v)`.

* `VaryGluing.IsMemberOf`: the member with the parameter `y` is the only one near `0` which is glued from given pieces, near the identity.
* **`VaryGluing.pieces_coordinates`**: the parameters `q_b` of the pieces and the numbers at the cut pairs are local coordinates of the family `F`: for given values near the centre there is exactly one member of `F` near `0`, and it
  depends smoothly on them.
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

section Member

variable {L : Type} {α : MarkedSurface L} {K : Type} [Finite K] {Z : K → NodalSurface 0} {κ : (NodedSurface.sigma Z).S → α.X.S}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {F : LocalFamily α} {O : Set (P × F.𝔡.E)} {B : NodalDiscs α.X (P × F.𝔡.E) O} {τ₀ : P}

/-- The gluing map of `G` is that of the member with the parameter `y`: where `ϑ_y(κ(p)) = [s]`, one has `Θ([p]) = [s]`. -/
def CutGluing.IsMapOf {hκ : IsCut α.X Z κ} {𝒟' : MultiDisks Z} {r : ℝ} {w : P × F.𝔡.E} {c : α.X.nodes → ℂ} {a' : MultiPar Z} {k' : ∀ b, AlmostComplexStructure E2 (Z b).S} {hk : ∀ b, (𝒟' b).AgreesOn (k' b)} {o : F.O}
    (G : CutGluing B F.𝒟 hκ 𝒟' r w c a' k' hk (F.surf .exponential o)) (S : VaryGluing F B τ₀) (y : P × F.Param) : Prop :=
  ∀ p ∈ 𝒟'.dom a', κ p ∈ B.dom F.𝒟 r (S.b y) (y.1, S.v y) → ∀ s ∈ F.𝒟.dom (F.c .exponential (S.o y)), S.map y (κ p) = F.𝒟.proj (F.c .exponential (S.o y)) s → G.Θ (𝒟'.proj a' hk p) = F.𝒟.proj (F.c .exponential o) s

/-- **The member with the parameter `y` is the one which is glued from the pieces** `(Z_b, k'_b, a'_b)` with the coordinates `h_x(w, ·)` and the constants `c`: it is glued from them, near the identity, and it is the only such member with a
parameter in `N`; the gluing map is also determined. -/
structure VaryGluing.IsMemberOf (S : VaryGluing F B τ₀) (T : Finset α.X.S) (V : α.X.S → Set α.X.S) (N : Set F.Param) (hκ : IsCut α.X Z κ) (𝒟' : MultiDisks Z) (r : ℝ) (y : P × F.Param) (w : P × F.𝔡.E) (c : α.X.nodes → ℂ) (a' : MultiPar Z)
    (k' : ∀ b, AlmostComplexStructure E2 (Z b).S) (hk : ∀ b, (𝒟' b).AgreesOn (k' b)) : Prop where
  val : (S.o y).1 = y.2
  mem : y.2 ∈ N
  glued : ∃ G : CutGluing B F.𝒟 hκ 𝒟' r w c a' k' hk (F.surf .exponential (S.o y)), G.NearId T V
  unique : ∀ o : F.O, o.1 ∈ N → ∀ G : CutGluing B F.𝒟 hκ 𝒟' r w c a' k' hk (F.surf .exponential o), G.NearId T V → o.1 = y.2 ∧ G.IsMapOf S y

/-- `exists_unique_member` with `IsMemberOf`. -/
theorem VaryGluing.exists_isMemberOf (S : VaryGluing F B τ₀) (hF : IsUniformizing .exponential F) (hst : α.IsStable) (hκ : IsCut α.X Z κ) (hB : ∀ x ∈ IsCut.inner κ hκ, ∀ w ∈ O, ∀ z, (B.Γ x).G (w, z) = z)
    {𝒟' : MultiDisks Z} (hd : hκ.IsDiscs F.𝒟 𝒟') {r : ℝ} (hr : 0 < r) (hrS : r ≤ S.r) :
    ∃ (T : Finset α.X.S) (V : α.X.S → Set α.X.S), (∀ p ∈ T, p ∉ nodalPts α.X ∧ V p ∈ 𝓝 p) ∧ ∃ N ∈ 𝓝 (0 : F.Param), ∀ᶠ z in 𝓝 (τ₀, (0 : F.Param)), S.b (z.1, S.A z) = z.2.1 ∧ S.v (z.1, S.A z) = z.2.2 ∧
      ∀ (a' : MultiPar Z) (k' : ∀ b, AlmostComplexStructure E2 (Z b).S) (hk : ∀ b, (𝒟' b).AgreesOn (k' b)), (∀ b x, (a' b).at' x = gluingConst (z.2.1 (nodeOf (hκ.pt b x)))) →
        (∀ b p, Intertwines (k' b) (F.𝔡.j z.2.2) (fun p => κ ⟨b, p⟩) p) → S.IsMemberOf T V N hκ 𝒟' r (z.1, S.A z) (z.1, z.2.2) (fun e => gluingConst (z.2.1 e)) a' k' hk := by
  obtain ⟨T, V, hT, N, hN, h⟩ := S.exists_unique_member hF hst hκ hB hd hr hrS
  refine ⟨T, V, hT, N, hN, ?_⟩
  filter_upwards [h, S.A_left] with z hz h1
  have e1 : S.b (z.1, S.A z) = z.2.1 := congrArg Prod.fst h1
  have e2 : S.v (z.1, S.A z) = z.2.2 := congrArg Prod.snd h1
  refine ⟨e1, e2, fun a' k' hk h2 h3 => ?_⟩
  obtain ⟨_, h4, h5⟩ := hz.2.2 a' k' h2 h3
  refine ⟨hz.1, hz.2.1, h4, fun o ho G hG => ?_⟩
  obtain ⟨h6, h7⟩ := h5 o ho G hG
  exact ⟨h6, fun p hp hp' s hs h8 => h7 p hp (by rw [e1] at hp'; change κ p ∈ B.dom F.𝒟 r z.2.1 (z.1, S.v (z.1, S.A z)) at hp'; rw [e2] at hp'; exact hp') s hs h8⟩

end Member

section Pieces

variable {L L' : Type} {α : MarkedSurface L} {K : Type} [Fintype K] {β : K → MarkedSurface L'} {κ : (NodedSurface.sigma fun b => (β b).X).S → α.X.S}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {F : LocalFamily α} {O : Set (P × F.𝔡.E)} {B : NodalDiscs α.X (P × F.𝔡.E) O} {τ₀ : P} {F' : ∀ b, LocalFamily (β b)}

instance (hκ : IsCut α.X (fun b => (β b).X) κ) : Fintype hκ.CutNode := Fintype.ofFinite _

/-- The disjoint union of the members `q_b` of the families of the pieces is the surface which is glued from the `Z_b` in `CutGluing`. -/
theorem sigma_surf (q : ∀ b, (F' b).O) : NodedSurface.sigma (fun b => ((F' b).surf .exponential (q b)).X) = MultiDisks.glued (fun b => (F' b).𝒟) (fun b => (F' b).c .exponential (q b)) (k := fun b => (F' b).𝔡.j (q b).1.2) fun b => (F' b).agreesOn (q b) := rfl

/-- **The members of the families of the pieces and the numbers at the cut pairs are local coordinates of the family `F`.** Let `Λ(b, v') = ((b_x)_{x in b}, λ_b v')_b, (b_x)_{x cut})` be the linear isomorphism `pieceEquiv`. For `z = (τ, (q, u))` near
`(τ₀, 0)` let `(b, v') = Λ⁻¹(q, u)` and `A = S.A(τ, (b, v'))`. Then

* `(τ, (q, u)) ↦ (τ, A)` is smooth, and its inverse is the smooth map `y = (τ, (a, v)) ↦ (τ, Λ(b(y), v'(y)))`,
* `A` is the member which is glued from the members `q_b` of the `F'_b`, with the coordinates `h_x(τ, v')` and the constants `c(u_x)` at the cut pairs (`IsMemberOf`).

This holds also if some of the `u_x` and of the gluing parameters of the `q_b` are `0`. -/
theorem VaryGluing.pieces_coordinates (S : VaryGluing F B τ₀) (hF : IsUniformizing .exponential F) (hst : α.IsStable) (hκ : IsCut α.X (fun b => (β b).X) κ)
    (hB : ∀ x ∈ IsCut.inner κ hκ, ∀ w ∈ O, ∀ z, (B.Γ x).G (w, z) = z) (hd : hκ.IsDiscs F.𝒟 fun b => (F' b).𝒟) {lam : ∀ b, F.𝔡.E →L[ℝ] (F' b).𝔡.E} (hbij : Bijective fun v b => lam b v)
    (hlam : ∀ᶠ v in 𝓝 (0 : F.𝔡.E), ∀ b p, Intertwines ((F' b).𝔡.j (lam b v)) (F.𝔡.j v) (fun p => κ ⟨b, p⟩) p) {r : ℝ} (hr : 0 < r) (hrS : r ≤ S.r) :
    (∀ᶠ z in 𝓝 (τ₀, (0 : (∀ b, (F' b).Param) × (hκ.CutNode → ℂ))), ContDiffAt ℝ ∞ (fun z => S.A (z.1, (hκ.pieceEquiv lam hbij).symm z.2)) z ∧
      hκ.pieceEquiv lam hbij (S.b (z.1, S.A (z.1, (hκ.pieceEquiv lam hbij).symm z.2)), S.v (z.1, S.A (z.1, (hκ.pieceEquiv lam hbij).symm z.2))) = z.2) ∧
    (∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ContDiffAt ℝ ∞ (fun y => hκ.pieceEquiv lam hbij (S.b y, S.v y)) y ∧ S.A (y.1, (hκ.pieceEquiv lam hbij).symm (hκ.pieceEquiv lam hbij (S.b y, S.v y))) = y.2) ∧
    ∃ (T : Finset α.X.S) (V : α.X.S → Set α.X.S), (∀ p ∈ T, p ∉ nodalPts α.X ∧ V p ∈ 𝓝 p) ∧ ∃ N ∈ 𝓝 (0 : F.Param),
      ∀ᶠ z in 𝓝 (τ₀, (0 : (∀ b, (F' b).Param) × (hκ.CutNode → ℂ))), ∀ u : F.Param, u = (hκ.pieceEquiv lam hbij).symm z.2 → ∀ q : ∀ b, (F' b).O, (∀ b, (q b).1 = z.2.1 b) →
        S.IsMemberOf T V N hκ (fun b => (F' b).𝒟) r (z.1, S.A (z.1, u)) (z.1, u.2) (fun e => gluingConst (u.1 e)) (fun b => (F' b).c .exponential (q b)) (fun b => (F' b).𝔡.j (q b).1.2) fun b => (F' b).agreesOn (q b) := by
  set Λ := hκ.pieceEquiv lam hbij with hΛ
  have t1 : Tendsto (fun z : P × ((∀ b, (F' b).Param) × (hκ.CutNode → ℂ)) => (z.1, Λ.symm z.2)) (𝓝 (τ₀, 0)) (𝓝 (τ₀, 0)) := by
    have h : Continuous fun z : P × ((∀ b, (F' b).Param) × (hκ.CutNode → ℂ)) => (z.1, Λ.symm z.2) := continuous_fst.prodMk (Λ.symm.continuous.comp continuous_snd)
    have h2 := h.tendsto (τ₀, 0)
    rwa [map_zero] at h2
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [t1.eventually S.smooth_A, t1.eventually S.A_left] with z hz h1
    refine ⟨ContDiffAt.comp (g := S.A) (f := fun z : P × ((∀ b, (F' b).Param) × (hκ.CutNode → ℂ)) => (z.1, Λ.symm z.2)) z hz (contDiff_fst.prodMk (Λ.symm.contDiff.comp contDiff_snd)).contDiffAt, ?_⟩
    have h1' : (S.b (z.1, S.A (z.1, Λ.symm z.2)), S.v (z.1, S.A (z.1, Λ.symm z.2))) = Λ.symm z.2 := h1
    rw [h1', Λ.apply_symm_apply]
  · filter_upwards [S.smooth, S.A_right] with y hy hy'
    exact ⟨ContDiffAt.comp (g := fun u => Λ u) (f := fun y => (S.b y, S.v y)) y (ContinuousLinearEquiv.contDiff Λ).contDiffAt hy, by rw [Λ.symm_apply_apply]; exact hy'⟩
  obtain ⟨T, V, hT, N, hN, h⟩ := S.exists_isMemberOf hF hst hκ hB hd hr hrS
  refine ⟨T, V, hT, N, hN, ?_⟩
  have t2 : Tendsto (fun z : P × F.Param => z.2.2) (𝓝 (τ₀, 0)) (𝓝 0) := (continuous_snd.comp continuous_snd).tendsto (τ₀, (0 : F.Param))
  filter_upwards [t1.eventually h, t1.eventually (t2.eventually hlam)] with z hz h2
  rintro u rfl q hq
  have h5 : ∀ b, z.2.1 b = (fun e => (Λ.symm z.2).1 (hκ.nodeMap b e), lam b (Λ.symm z.2).2) := fun b => by
    conv_lhs => rw [← Λ.apply_symm_apply z.2]
    rfl
  refine hz.2.2 _ _ _ (fun b x => ?_) fun b p => ?_
  · change gluingConst ((q b).1.1 (nodeOf x)) = _
    rw [hq, h5, ← hκ.nodeMap_nodeOf]
  · rw [hq, h5]; exact h2 b p

end Pieces

end SFT
