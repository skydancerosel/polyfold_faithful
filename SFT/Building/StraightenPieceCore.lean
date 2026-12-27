import SFT.Building.StraightenPieceGerm

/-!
# The maps of the core between a piece and the glued surface

Source: HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.19; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Section 17.

In the situation of `StraightenPieceGerm` let `φ_{(y, ξ)} : β_b(y) → S'_{c(y, ξ)}` be the isomorphisms of a piece of `α_{(a, v)}` onto the members of the family `F'`, and `Θ_y : ⨆ β_b(y) → α_{(a, v)}` the
gluing map. On a compact part `C` of the core of `S'` the map `Θ_y ∘ φ_{(y, ξ)}⁻¹` is represented by a map `θ_{(y, ξ)}` into the core of `S`.

* `VaryGluing.eventually_mem_dom`: the points off the discs of a fixed radius lie in the domain of the gluing, for every radius `r` in the identification.
* **`PieceGerm.exists_core`**: `θ` exists, is smooth in `(y, ξ, x)` near `C`, holomorphic in `x`, stays off the discs of a fixed radius, is the inclusion of the piece composed with `χ⁻¹` at the base point, and
  does not depend on `τ` if `a = 0`.
* **`PieceGerm.eventually_core_eq`**: `[θ_{(y, ξ)}(x)] = Θ_y(φ_{(y, ξ)}⁻¹[x])` for every `SplitGluing` with the data of the piece.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

open NodedSurface

/-! ## 1. Preparations -/

/-- The inverse of an isomorphism is holomorphic. -/
theorem IsIsoMap.intertwines_inv {X Y : NodalSurface 0} {f : X.S → Y.S} {g : Y.S → X.S} (h : IsIsoMap X Y f) (hg : LeftInverse g f) (ζ : Y.S) : Intertwines Y.j X.j g ζ := by
  obtain ⟨Φ, hΦ⟩ := h
  have h1 : ∀ ζ, g ζ = Φ.symm.φ ζ := fun ζ => by
    have h2 : f (Φ.symm.φ ζ) = ζ := (hΦ _).symm.trans (Φ.apply_symm_apply ζ)
    exact (congrArg g h2).symm.trans (hg _)
  have h3 : Intertwines Y.j X.j Φ.symm.φ ζ :=
    ⟨_, (Φ.symm.φ.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt, fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (Φ.symm.holo ζ)⟩
  exact h3.congr (Eventually.of_forall h1)

/-- A compact set without nodal points lies off small discs. -/
theorem exists_off_compact {Y : NodalSurface 0} {𝒟 : SmallDiskStructure Y} {C : Set Y.S} (hC : IsCompact C) (hn : ∀ p ∈ C, p ∉ nodalPts Y) :
    ∃ ρ : ℝ, (0 < ρ ∧ ρ ≤ 1) ∧ ∀ p ∈ C, ∀ x, p ∉ 𝒟.cdisk x ρ := by
  refine hC.induction_on (p := fun T => ∃ ρ : ℝ, (0 < ρ ∧ ρ ≤ 1) ∧ ∀ p ∈ T, ∀ x, p ∉ 𝒟.cdisk x ρ) ⟨1, ⟨one_pos, le_rfl⟩, fun _ h => h.elim⟩ ?_ ?_ ?_
  · rintro s t hst ⟨ρ, h1, h2⟩; exact ⟨ρ, h1, fun x hx => h2 x (hst hx)⟩
  · rintro s t ⟨ρ, h1, h2⟩ ⟨ρ', h1', h2'⟩
    refine ⟨min ρ ρ', ⟨lt_min h1.1 h1'.1, (min_le_left _ _).trans h1.2⟩, ?_⟩
    rintro p (hp | hp) x hx
    · exact h2 p hp x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
    · exact h2' p hp x ⟨hx.1, hx.2.trans (min_le_right _ _)⟩
  · intro p hp
    obtain ⟨ρ, h1, h2⟩ := exists_off (𝒟' := 𝒟) (hn p hp)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds ((isOpen_off h1.2).mem_nhds h2), ρ, h1, fun q hq => hq⟩

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {O : Set (P × F.𝔡.E)} {B : NodalDiscs α.X (P × F.𝔡.E) O} {τ₀ : P} {K : Type} [Finite K] {Z : K → NodalSurface 0} {κ : (NodedSurface.sigma Z).S → α.X.S}

/-- **The points off the discs of radius `ρ` are used in the gluing**, for `y` near `(τ₀, 0)`. -/
theorem VaryGluing.eventually_mem_dom (S : VaryGluing F B τ₀) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ p : α.X.S, (∀ x, p ∉ F.𝒟.disk x ρ) → p ∈ B.dom F.𝒟 r (S.b y) (y.1, S.v y) := by
  have hf := (finite_nodalPts α.X).to_subtype
  have hw : ContinuousAt (fun y : P × F.Param => (y.1, S.v y)) (τ₀, 0) := continuousAt_fst.prodMk (contDiffAt_snd.comp _ S.smooth.self_of_nhds).continuousAt
  have h0 : (τ₀, S.v (τ₀, 0)) ∈ O := S.mem.self_of_nhds.1
  have key : ∀ x, ∃ m > 0, ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ t, ‖t‖ < m → ‖(B.Γ' x).G ((y.1, S.v y), t)‖ < ρ := fun x => by
    have h1 : ContinuousAt (fun z => ‖(B.Γ' x).G z‖) ((τ₀, S.v (τ₀, 0)), 0) := ((B.Γ' x).smooth _ h0 0).continuousAt.norm
    have h2 : ∀ᶠ z in 𝓝 ((τ₀, S.v (τ₀, 0)), (0 : ℂ)), ‖(B.Γ' x).G z‖ < ρ := h1.eventually (gt_mem_nhds (by
      change ‖(B.Γ' x).G ((τ₀, S.v (τ₀, 0)), 0)‖ < ρ
      rw [(B.Γ' x).zero _ h0, norm_zero]; exact hρ))
    rw [nhds_prod_eq] at h2
    obtain ⟨p1, hp1, p2, hp2, h3⟩ := eventually_prod_iff.1 h2
    obtain ⟨m, hm, h4⟩ := Metric.eventually_nhds_iff.1 hp2
    exact ⟨m, hm, (hw.eventually hp1).mono fun y hy t ht => h3 hy (h4 (by rwa [dist_zero_right]))⟩
  choose m hm h1 using key
  have h2 : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ x, ‖S.cst y (nodeOf x)‖ < r * m x :=
    eventually_all.2 fun x => (S.eventually_cst_lt (mul_pos hr (hm x))).mono fun y h => h _
  filter_upwards [eventually_all.2 h1, h2, S.mem] with y a1 a2 a3 p hp x _ hx
  have h3 : m x ≤ ‖B.coord F.𝒟 (y.1, S.v y) x p‖ := not_lt.1 fun h => by
    have h4 := a1 x _ h
    rw [NodalDiscs.coord, B.left x _ a3.1] at h4
    exact hp x ⟨hx.1, h4⟩
  exact (a2 x).trans_le (mul_le_mul_of_nonneg_left h3 hr.le)

/-- The parameter determines the plumbing parameter of the piece. -/
theorem VaryGluing.pieceC_congr (S : VaryGluing F B τ₀) (hκ : IsCut α.X Z κ) {𝒟' : MultiDisks Z} (hd : hκ.IsDiscs F.𝒟 𝒟') {b : K} {J : Type} [Fintype J] (x₀ : J → (Z b).S) {w w' : PieceW F P J}
    (h : S.piecePar hκ hd x₀ w = S.piecePar hκ hd x₀ w') : S.pieceC hκ b w.1 = S.pieceC hκ b w'.1 := by
  have h1 : (S.piecePar hκ hd x₀ w).1 = (S.piecePar hκ hd x₀ w').1 := by rw [h]
  have h2 : S.pieceA hκ b w.1 = S.pieceA hκ b w'.1 := h1
  unfold VaryGluing.pieceC
  rw [h2]

/-! ## 2. The maps of the core -/

section Core

variable {S : VaryGluing F B τ₀} {hκ : IsCut α.X Z κ} {𝒟' : MultiDisks Z} {hd : hκ.IsDiscs F.𝒟 𝒟'} {b : K} {L' : Type} {α' : MarkedSurface L'} {F' : LocalFamily α'} {o₀' : F'.O}
  {χ : (Z b).Iso (F'.surf .exponential o₀').X} {x₀ : α'.marks → (Z b).S} [Fintype α'.marks] (G : PieceGerm S hκ hd F' χ x₀)

include G in
theorem PieceGerm.par_start : F'.c .exponential (G.c (pieceBase F τ₀ x₀)) = F'.c .exponential o₀' := congrArg (F'.c .exponential) G.start

/-- At the base point `φ⁻¹[x] = [χ⁻¹(x)]`. -/
theorem PieceGerm.inv_base {p : α'.X.S} (hp : p ∈ F'.𝒟.dom (F'.c .exponential o₀')) {q : (Z b).S} (hq : χ.φ q = F'.𝒟.proj (F'.c .exponential o₀') p) :
    (𝒟' b).proj (S.pieceC hκ b (τ₀, 0)) q = G.inv (pieceBase F τ₀ x₀) (F'.𝒟.proj (F'.c .exponential (G.c (pieceBase F τ₀ x₀))) p) :=
  (G.inv_apply.self_of_nhds.1 _).symm.trans (congrArg _ (G.start_φ q p hp hq))

/-- **The maps `θ_{(y, ξ)}` of the core.** `C` is a compact set of points of `S'` which remain in the member `S'_{o₀'}`, are not nodal, and do not correspond to nodal points of `α` under `χ`; so the points
of `Z_b` at which `α` is cut are excluded. -/
theorem PieceGerm.exists_core {C : Set α'.X.S} (hC : IsCompact C) (hCd : ∀ p ∈ C, p ∈ F'.𝒟.dom (F'.c .exponential o₀') ∧ p ∉ nodalPts α'.X)
    (hCn : ∀ p ∈ C, ∀ q : (Z b).S, χ.φ q = F'.𝒟.proj (F'.c .exponential o₀') p → κ ⟨b, q⟩ ∉ nodalPts α.X) :
    ∃ (θ : PieceW F P α'.marks × α'.X.S → α.X.S) (ρ : ℝ), 0 < ρ ∧
      -- the base point
      (∀ p ∈ C, ∀ q : (Z b).S, χ.φ q = F'.𝒟.proj (F'.c .exponential o₀') p → θ (pieceBase F τ₀ x₀, p) = κ ⟨b, q⟩) ∧
      -- smooth in all variables, off the discs, holomorphic
      (∀ᶠ w : PieceW F P α'.marks in 𝓝 (pieceBase F τ₀ x₀), ∀ p ∈ C, ContMDiffAt (𝓘(ℝ, PieceW F P α'.marks).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ θ (w, p) ∧
        p ∈ F'.𝒟.dom (F'.c .exponential (G.c w)) ∧ θ (w, p) ∈ F.𝒟.dom (F.c .exponential (S.o w.1)) ∧ (∀ x, θ (w, p) ∉ F.𝒟.disk x ρ) ∧
        Intertwines (F'.𝔡.j (G.c w).1.2) (F.𝔡.j w.1.2.2) (fun p => θ (w, p)) p) ∧
      -- `θ` represents `Θ_y ∘ φ⁻¹`
      (∀ r, 0 < r → ∀ᶠ w : PieceW F P α'.marks in 𝓝 (pieceBase F τ₀ x₀), ∀ p ∈ C, ∃ q ∈ (𝒟' b).dom (S.pieceC hκ b w.1), κ ⟨b, q⟩ ∈ B.dom F.𝒟 r (S.b w.1) (w.1.1, S.v w.1) ∧
        (𝒟' b).proj (S.pieceC hκ b w.1) q = G.inv w (F'.𝒟.proj (F'.c .exponential (G.c w)) p) ∧ F.𝒟.proj (F.c .exponential (S.o w.1)) (θ (w, p)) = S.map w.1 (κ ⟨b, q⟩)) ∧
      -- for `a = 0` there is no dependence on `τ`
      ∃ N ∈ 𝓝 (pieceBase F τ₀ x₀), ∀ w ∈ N, ∀ w' ∈ N, w.1.2.1 = 0 → w.1.2 = w'.1.2 → w.2 = w'.2 → ∀ p ∈ C, θ (w, p) = θ (w', p) := by
  set w₀ : PieceW F P α'.marks := pieceBase F τ₀ x₀ with hw₀
  have t1 : Tendsto (fun w : PieceW F P α'.marks => w.1) (𝓝 w₀) (𝓝 (τ₀, 0)) := continuousAt_fst
  have hz : ∀ x, (S.pieceC hκ b w₀.1).at' x = 0 := S.pieceC_base hκ b
  have hA : ContinuousAt (fun w : PieceW F P α'.marks => S.pieceC hκ b w.1) w₀ := by
    have h1 := (S.eventually_smoothInto hκ hd x₀).self_of_nhds.continuousAt
    exact GluingProfile.exponential.continuous_par.continuousAt.comp (continuousAt_fst.comp h1)
  have hc : ContinuousAt (fun w => F'.c .exponential (G.c w)) w₀ :=
    (F'.continuous_c .exponential).continuousAt.comp (Topology.IsInducing.subtypeVal.continuousAt_iff.2 G.smooth.self_of_nhds.continuousAt)
  -- the lifts of the inverse isomorphisms
  obtain ⟨ρ₁, hρ₁, η, a1, a2⟩ := exists_compactLift (f := G.inv) G.smoothIso.self_of_nhds.lifts' hc hA hz hC fun p hp => ⟨G.par_start ▸ (hCd p hp).1, (hCd p hp).2⟩
  have hη₀ : ∀ p ∈ C, ∀ q : (Z b).S, χ.φ q = F'.𝒟.proj (F'.c .exponential o₀') p → η (w₀, p) = q := fun p hp q hq => by
    obtain ⟨-, -, b3, -⟩ := a1.self_of_nhds p hp
    obtain ⟨c1, c2⟩ := b3.self_of_nhds
    have c3 := c2.trans (G.inv_base (hCd p hp).1 hq).symm
    exact ((proj_eq_iff c1 fun x hx => absurd (hz x) hx).1 c3).resolve_right fun ⟨x, hx⟩ => hx.1 (hz x)
  let ν : PieceW F P α'.marks × α'.X.S → α.X.S := fun z => κ ⟨b, η z⟩
  have hν : ∀ᶠ w : PieceW F P α'.marks in 𝓝 w₀, ∀ p ∈ C, ContMDiffAt (𝓘(ℝ, PieceW F P α'.marks).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ ν (w, p) := a1.mono fun w h p hp =>
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := fun q => κ ⟨b, q⟩) (w, p) ((hκ.isEmb b).smooth _) (h p hp).1
  have hν₀ : ∀ p ∈ C, ν (w₀, p) ∉ nodalPts α.X := fun p hp => by
    obtain ⟨q, hq⟩ := χ.φ.surjective (F'.𝒟.proj (F'.c .exponential o₀') p)
    change κ ⟨b, η (w₀, p)⟩ ∉ _
    rw [hη₀ p hp q hq]; exact hCn p hp q hq
  -- the values stay off small discs
  have hcomp : IsCompact ((fun p => ν (w₀, p)) '' C) := hC.image_of_continuousOn fun p hp =>
    ((hν.self_of_nhds p hp).continuousAt.comp (f := fun p => (w₀, p)) (Continuous.prodMk_right w₀).continuousAt).continuousWithinAt
  obtain ⟨ρ, hρ, a3⟩ := exists_off_compact (𝒟 := F.𝒟) hcomp (by rintro _ ⟨p, hp, rfl⟩; exact hν₀ p hp)
  have a4 : ∀ᶠ w : PieceW F P α'.marks in 𝓝 w₀, ∀ p ∈ C, ∀ x, ν (w, p) ∉ F.𝒟.disk x ρ := by
    refine hC.eventually_forall_of_forall_eventually (P := fun w p => ∀ x, ν (w, p) ∉ F.𝒟.disk x ρ) fun p hp => ?_
    exact ((hν.self_of_nhds p hp).continuousAt.eventually ((isOpen_off hρ.2).mem_nhds (a3 _ ⟨p, hp, rfl⟩))).mono fun z h x hx => h x (disk_subset_cdisk _ _ hx)
  obtain ⟨θc, k1, -, k3⟩ := S.core ρ hρ.1 hρ.2
  have k1' := t1.eventually k1
  have k3' := t1.eventually k3
  refine ⟨fun z => θc (z.1.1, ν z), ρ / 2, half_pos hρ.1, fun p hp q hq => ?_, ?_, fun r hr => ?_, ?_⟩
  · have h1 : θc (w₀.1, ν (w₀, p)) = ν (w₀, p) := k3'.self_of_nhds rfl _ (a4.self_of_nhds p hp)
    exact h1.trans (congrArg (fun q => κ ⟨b, q⟩) (hη₀ p hp q hq))
  · filter_upwards [a1, hν, a4, k1', G.iso, G.inv_apply, t1.eventually (S.eventually_pieceK hκ)] with w b1 b2 b3 b4 b5 b6 b7 p hp
    obtain ⟨c1, c2, c3, -⟩ := b1 p hp
    obtain ⟨d1, -, d3, -, d5, d6⟩ := b4 (ν (w, p)) (b3 p hp)
    refine ⟨?_, c2, d3, d5, ?_⟩
    · have h1 : ContMDiffAt (𝓘(ℝ, PieceW F P α'.marks).prod 𝓘(ℝ, E2)) (𝓘(ℝ, P × F.Param).prod 𝓘(ℝ, E2)) ∞ (fun z : PieceW F P α'.marks × α'.X.S => (z.1.1, ν z)) (w, p) :=
        (ContMDiffAt.comp (I' := 𝓘(ℝ, PieceW F P α'.marks)) (g := fun w : PieceW F P α'.marks => w.1) (w, p) contDiff_fst.contMDiff.contMDiffAt contMDiffAt_fst).prodMk (b2 p hp)
      exact ContMDiffAt.comp (g := θc) (w, p) d1 h1
    · have hη : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => η (w, p)) p :=
        (ContMDiffAt.comp (g := η) (f := fun p => (w, p)) p c1 (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
      have h1 : Intertwines (F'.𝔡.j (G.c w).1.2) (S.pieceK hκ b w.1) (fun p => η (w, p)) p :=
        intertwines_lift (F'.agreesOn (G.c w)) (S.agreesOn_pieceK hκ hd b w.1) (b5.intertwines_inv b6.1 _) c2 hη c3
      exact Intertwines.comp (χ := fun q => θc (w.1, q)) d6 (Intertwines.comp (χ := fun q => κ ⟨b, q⟩) (b7 b _) h1)
  · filter_upwards [a1, a4, k1', t1.eventually (S.eventually_mem_dom hr (ρ := ρ) hρ.1)] with w b1 b3 b4 b5 p hp
    obtain ⟨-, -, c3, -⟩ := b1 p hp
    obtain ⟨-, -, -, d4, -⟩ := b4 (ν (w, p)) (b3 p hp)
    exact ⟨η (w, p), c3.self_of_nhds.1, b5 _ (b3 p hp), c3.self_of_nhds.2, d4⟩
  · obtain ⟨N, n1, n2⟩ := S.piecePar_congr hκ hd x₀
    refine ⟨N ∩ {w | (∀ p ∈ C, (∀ x, ν (w, p) ∉ F.𝒟.disk x ρ) ∧ η (w, p) ∈ (𝒟' b).dom (S.pieceC hκ b w.1) ∧ (𝒟' b).proj (S.pieceC hκ b w.1) (η (w, p)) = G.inv w (F'.𝒟.proj (F'.c .exponential (G.c w)) p) ∧
      ∀ x, η (w, p) ∉ (𝒟' b).cdisk x ρ₁) ∧ (∀ p, ∀ s ∈ (𝒟' b).dom (S.pieceC hκ b w.1), (𝒟' b).proj (S.pieceC hκ b w.1) s = G.inv w (F'.𝒟.proj (F'.c .exponential (G.c w)) p) →
        (∀ x, s ∉ (𝒟' b).cdisk x ρ₁) → η (w, p) = s) ∧ (w.1.2.1 = 0 → ∀ p, (∀ x, p ∉ F.𝒟.disk x ρ) → θc (w.1, p) = p)}, inter_mem n1 ?_, ?_⟩
    · filter_upwards [a1, a2, a4, k3'] with w b1 b2 b3 b4
      exact ⟨fun p hp => ⟨b3 p hp, (b1 p hp).2.2.1.self_of_nhds.1, (b1 p hp).2.2.1.self_of_nhds.2, (b1 p hp).2.2.2⟩, b2, b4⟩
    · rintro w ⟨h1, h2, -, h4⟩ w' ⟨h1', h2', h3', h4'⟩ e1 e2 e3 p hp
      have e4 := n2 w h1 w' h1' e1 e2 e3
      obtain ⟨c1, c2, c3, c4⟩ := h2 p hp
      have hC' : S.pieceC hκ b w.1 = S.pieceC hκ b w'.1 := S.pieceC_congr hκ hd x₀ e4
      have c2' : η (w, p) ∈ (𝒟' b).dom (S.pieceC hκ b w'.1) := by rw [← hC']; exact c2
      have e5 : η (w', p) = η (w, p) := h3' p _ c2' ((G.congr w w' e4).2 _ _ c3) c4
      have e6 : ν (w', p) = ν (w, p) := congrArg (fun q => κ ⟨b, q⟩) e5
      change θc (w.1, ν (w, p)) = θc (w'.1, ν (w', p))
      rw [h4 e1 _ c1, h4' ((congrArg Prod.fst e2).symm.trans e1) _ (h2' p hp).1, e6]

/-- **`[θ_{(y, ξ)}(x)] = Θ_y(φ_{(y, ξ)}⁻¹[x])`** for the gluing maps `Θ_y` of the decomposition into pieces. -/
theorem PieceGerm.eventually_core_eq {C : Set α'.X.S} {θ : PieceW F P α'.marks × α'.X.S → α.X.S} {r : ℝ}
    (h : ∀ᶠ w : PieceW F P α'.marks in 𝓝 (pieceBase F τ₀ x₀), ∀ p ∈ C, ∃ q ∈ (𝒟' b).dom (S.pieceC hκ b w.1), κ ⟨b, q⟩ ∈ B.dom F.𝒟 r (S.b w.1) (w.1.1, S.v w.1) ∧
        (𝒟' b).proj (S.pieceC hκ b w.1) q = G.inv w (F'.𝒟.proj (F'.c .exponential (G.c w)) p) ∧ F.𝒟.proj (F.c .exponential (S.o w.1)) (θ (w, p)) = S.map w.1 (κ ⟨b, q⟩)) :
    ∀ᶠ w : PieceW F P α'.marks in 𝓝 (pieceBase F τ₀ x₀), ∀ p ∈ C, ∀ A : SplitGluing S hκ 𝒟' r w.1 (fun b => S.pieceC hκ b w.1) (fun b => S.pieceK hκ b w.1) fun b => S.agreesOn_pieceK hκ hd b w.1,
      (⟨b, G.inv w (F'.𝒟.proj (F'.c .exponential (G.c w)) p)⟩ : (𝒟'.glued (fun b => S.pieceC hκ b w.1) fun b => S.agreesOn_pieceK hκ hd b w.1).S) ∈
          ((nodalPairs α.X (S.cst w.1)).without (IsCut.inner κ hκ)).dom A.𝔇 r univ ∧
        F.𝒟.proj (F.c .exponential (S.o w.1)) (θ (w, p)) = A.Θ ⟨b, G.inv w (F'.𝒟.proj (F'.c .exponential (G.c w)) p)⟩ := by
  filter_upwards [h] with w hw p hp A
  obtain ⟨q, h1, h2, h3, h4⟩ := hw p hp
  have h5 : (⟨b, q⟩ : (NodedSurface.sigma Z).S) ∈ 𝒟'.dom fun b => S.pieceC hκ b w.1 := h1
  rw [← h3]
  exact ⟨A.mem_dom ⟨b, q⟩ h5 h2, h4.trans (A.map_eq ⟨b, q⟩ h5 h2).symm⟩

end Core

end SFT
