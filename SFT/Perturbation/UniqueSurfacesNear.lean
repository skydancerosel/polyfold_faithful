import SFT.Perturbation.CutPieces

/-!
# The members which are glued from given pieces, near the identity

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, steps 2 and 3.

* **`VaryGluing.exists_nearGluing`**: the member with the coordinates `(τ, (q, u))` is glued from the pieces `q_b`, by a gluing map which is uniformly near the identity on compact sets off the nodal points.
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

section

variable {L : Type} {α : MarkedSurface L} {K : Type} [Finite K] {Z : K → NodalSurface 0} {κ : (NodedSurface.sigma Z).S → α.X.S}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {F : LocalFamily α} {O : Set (P × F.𝔡.E)} {B : NodalDiscs α.X (P × F.𝔡.E) O}

/-- The points `p` of the pieces with `κ(p) ∈ C_i` lie in the domains, and the gluing map carries `[p]` to a point `[s]` with `s ∈ W_i`. -/
def CutGluing.MapsNear {hκ : IsCut α.X Z κ} {𝒟' : MultiDisks Z} {r : ℝ} {w : P × F.𝔡.E} {c : α.X.nodes → ℂ} {a' : MultiPar Z} {k' : ∀ b, AlmostComplexStructure E2 (Z b).S} {hk : ∀ b, (𝒟' b).AgreesOn (k' b)} {o : F.O}
    (G : CutGluing B F.𝒟 hκ 𝒟' r w c a' k' hk (F.surf .exponential o)) {ι : Type} (C W : ι → Set α.X.S) : Prop :=
  ∀ i p, κ p ∈ C i → p ∈ 𝒟'.dom a' ∧ ∃ s ∈ W i, G.Θ (𝒟'.proj a' hk p) = F.𝒟.proj (F.c .exponential o) s

end

variable {L : Type} {α : MarkedSurface L} {K : Type} [Fintype K] {β : K → MarkedSurface L} {F' : ∀ b, LocalFamily (β b)} {κ : (NodedSurface.sigma fun b => (β b).X).S → α.X.S}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {F : LocalFamily α} {O : Set (P × F.𝔡.E)} {B : NodalDiscs α.X (P × F.𝔡.E) O} {τ₀ : P}

/-- **The member with the coordinates `z = (τ, (q, u))` is glued from the pieces `q_b`** with the constants `c(u_x)`, and the gluing map carries the points of the compact sets `C_i` to points of the open sets `W_i ⊇ C_i`, if `z` is near `(τ₀, 0)`. -/
theorem VaryGluing.exists_nearGluing (S : VaryGluing F B τ₀) (hF : IsUniformizing .exponential F) (hst : α.IsStable) (hκ : IsCut α.X (fun b => (β b).X) κ)
    (hB : ∀ x ∈ IsCut.inner κ hκ, ∀ w ∈ O, ∀ z, (B.Γ x).G (w, z) = z) (hd : hκ.IsDiscs F.𝒟 fun b => (F' b).𝒟) {lam : ∀ b, F.𝔡.E →L[ℝ] (F' b).𝔡.E} (hbij : Bijective fun v b => lam b v)
    (hlam : ∀ᶠ v in 𝓝 (0 : F.𝔡.E), ∀ b p, Intertwines ((F' b).𝔡.j (lam b v)) (F.𝔡.j v) (fun p => κ ⟨b, p⟩) p) {ι : Type} [Finite ι] {C W : ι → Set α.X.S} (hC : ∀ i, IsCompact (C i)) (hCn : ∀ i, ∀ p ∈ C i, p ∉ nodalPts α.X) (hW : ∀ i, IsOpen (W i)) (hCW : ∀ i, C i ⊆ W i) :
    ∀ᶠ z in 𝓝 (τ₀, (0 : (∀ b, (F' b).Param) × (hκ.CutNode → ℂ))), ∀ u : F.Param, u = (hκ.pieceEquiv lam hbij).symm z.2 → ∀ q : ∀ b, (F' b).O, (∀ b, (q b).1 = z.2.1 b) →
      (S.o (z.1, S.A (z.1, u))).1 = S.A (z.1, u) ∧
      ∃ G : CutGluing B F.𝒟 hκ (fun b => (F' b).𝒟) S.r (z.1, u.2) (fun e => gluingConst (u.1 e)) (fun b => (F' b).c .exponential (q b)) (fun b => (F' b).𝔡.j (q b).1.2) (fun b => (F' b).agreesOn (q b)) (F.surf .exponential (S.o (z.1, S.A (z.1, u)))),
        G.MapsNear C W := by
  classical
  obtain ⟨h1, h2, T, V, hT, N, hN, h3⟩ := S.pieces_coordinates hF hst hκ hB hd hbij hlam S.r_pos le_rfl
  set Λ := hκ.pieceEquiv lam hbij with hΛ
  have t1 : Tendsto (fun z : P × ((∀ b, (F' b).Param) × (hκ.CutNode → ℂ)) => (z.1, S.A (z.1, Λ.symm z.2))) (𝓝 (τ₀, 0)) (𝓝 (τ₀, 0)) := by
    have h : Continuous fun z : P × ((∀ b, (F' b).Param) × (hκ.CutNode → ℂ)) => (z.1, Λ.symm z.2) := continuous_fst.prodMk (Λ.symm.continuous.comp continuous_snd)
    have h2 := h.tendsto (τ₀, 0)
    rw [map_zero] at h2
    exact S.tendsto_A.comp h2
  -- a radius such that the sets `C_i` do not meet the discs
  have hρ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ i, ∀ p ∈ C i, ∀ x, p ∉ F.𝒟.cdisk x ρ := by
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i x, ∀ p ∈ C i, p ∉ F.𝒟.cdisk x ρ := by
      refine eventually_all.2 fun i => eventually_all.2 fun x => ?_
      have h0 : (0 : ℂ) ∈ (F.𝒟.chart x).target := by rw [← F.𝒟.zero x]; exact (F.𝒟.chart x).map_source (F.𝒟.mem x)
      have h2 : Tendsto (F.𝒟.chart x).symm (𝓝 0) (𝓝 x.1) := by
        have := ((F.𝒟.chart x).continuousAt_symm h0).tendsto
        rwa [show (F.𝒟.chart x).symm 0 = x.1 by rw [← F.𝒟.zero x]; exact (F.𝒟.chart x).left_inv (F.𝒟.mem x)] at this
      obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 (h2 ((hC i).isClosed.isOpen_compl.mem_nhds fun h => hCn i _ h x.2))
      filter_upwards [Ioo_mem_nhdsGT hε] with ρ hρ p hp h4
      have h5 := h3 (mem_ball_zero_iff.2 (h4.2.trans_lt hρ.2))
      exact h5 (by rw [(F.𝒟.chart x).left_inv h4.1]; exact hp)
    obtain ⟨ρ, h2, h3⟩ := (h1.and (Ioc_mem_nhdsGT one_pos)).exists
    exact ⟨ρ, h3.1, h3.2, fun i p hp x => h2 i x p hp⟩
  obtain ⟨ρ, hρ, hρ1, hoff⟩ := hρ
  have hoff' : ∀ i, ∀ p ∈ C i, ∀ x, p ∉ F.𝒟.disk x ρ := fun i p hp x h => hoff i p hp x (disk_subset_cdisk x ρ h)
  obtain ⟨θ, a1, -, a3⟩ := S.core ρ hρ hρ1
  have hθ : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ i, ∀ p ∈ C i, θ (y, p) ∈ W i := eventually_all.2 fun i => by
    refine (hC i).eventually_forall_of_forall_eventually fun p hp => ?_
    have e1 : θ ((τ₀, 0), p) = p := a3.self_of_nhds rfl p (hoff' i p hp)
    have e2 : ContinuousAt θ ((τ₀, 0), p) := (a1.self_of_nhds p (hoff' i p hp)).1.continuousAt
    exact e2.eventually (by rw [e1]; exact (hW i).mem_nhds (hCW i hp))
  -- the constants of the pieces are small
  have hcst : ∀ᶠ z in 𝓝 (τ₀, (0 : (∀ b, (F' b).Param) × (hκ.CutNode → ℂ))), ∀ b (e : (β b).X.nodes), ‖gluingConst ((z.2.1 b).1 e)‖ < ρ := eventually_all.2 fun b => eventually_all.2 fun e => by
    have c1 : Continuous fun z : P × ((∀ b, (F' b).Param) × (hκ.CutNode → ℂ)) => ‖gluingConst ((z.2.1 b).1 e)‖ :=
      (continuous_gluingConst.comp ((continuous_apply e).comp (continuous_fst.comp ((continuous_apply b).comp (continuous_fst.comp continuous_snd))))).norm
    have c2 := c1.tendsto (τ₀, 0)
    exact c2.eventually (gt_mem_nhds (by
      change ‖gluingConst 0‖ < ρ
      rw [gluingConst_zero, norm_zero]; exact hρ))
  filter_upwards [h3, t1.eventually a1, t1.eventually hθ, hcst] with z k1 k2 k3 k4
  rintro u rfl q hq
  obtain ⟨m1, m2, ⟨G, hG⟩, m4⟩ := k1 _ rfl q hq
  refine ⟨m1, G, fun i p hp => ?_⟩
  obtain ⟨-, d2, d3, d4, -⟩ := k2 _ (hoff' i _ hp)
  suffices hp' : p ∈ MultiDisks.dom (fun b => (F' b).𝒟) (fun b => (F' b).c .exponential (q b)) from
    ⟨hp', _, k3 i _ hp, (m4 _ (by rw [m1]; exact m2) G hG).2 p hp' d2 _ d3 d4.symm⟩
  intro x h0 hx
  refine hoff' i _ hp (hκ.pt p.1 x) ⟨((hd p.1 x).2.1 p.2).1 hx.1, ?_⟩
  have e1 : ‖((F' p.1).𝒟).chart x p.2‖ ≤ ‖gluingConst ((q p.1).1.1 (nodeOf x))‖ := hx.2
  rw [(hd p.1 x).1 p.2, hq] at e1
  exact e1.trans_lt (k4 _ _)

end SFT
