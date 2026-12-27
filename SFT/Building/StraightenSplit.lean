import SFT.Building.StraightenDomain
import SFT.Building.StraightenSplitPieces
import SFT.Building.StraightenSplitChain
import SFT.Building.DropCylinderBuilding

/-!
# Decomposition of the members of a uniformizing family into pieces, for varying coordinates at the cut nodal pairs

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Section 17.

`α` is a noded surface with marked points, `F` a uniformizing family for it, and `α` is cut at some of its nodal pairs into connected noded surfaces `Z_b` (`IsCut`); for the domain of a building these are
the pieces of the floors and the trivial cylinders, cut at the interfaces. At the cut nodal points holomorphic coordinates `h_x = G_x((τ, v), z_x)` are given.

* `IsCut.domainPart`: the surfaces `Z_b` are parts of the domain in the sense of `DomainPart`.
* `SplitGluing`: for `y = (τ, (a, v))` the surfaces `β_b(y)` = `Z_b` with the structure `j(v')`, glued at the nodal pairs of `Z_b` with the coordinates `z_x` of `α` and the constants `c(b_x)`; the map
  `Θ_y : ⨆ β_b(y) → α_{(a, v)}`, which is onto, holomorphic, and identifies exactly the points with `h_x(p) h_{x'}(q) = c(b_x) ≠ 0` at the cut pairs. `(b, v')` are the smooth functions of `y` of
  `VaryGluing`.
* **`VaryGluing.exists_split`**: `Θ_y` exists for all `y` near `(τ₀, 0)`, for every small radius `r` in the identification.
* `VaryGluing.exists_splitData`: the constants and the structures on the surfaces `Z_b` exist.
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

/-! ## 1. The pieces of the domain of a building -/

section Domain

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {K : Type} [Finite K] {Z : K → NodalSurface 0}

/-- The surfaces into which one connected surface of the domain is cut are parts of the domain. -/
def IsCut.domainPart (B : BuildingData H (NodedSurface.sigma Y)) (c : I) {κ : (NodedSurface.sigma Z).S → (Y c).S} (hκ : IsCut (Y c) Z κ) (b : K) : DomainPart B (Z b) where
  ι p := ⟨c, κ ⟨b, p⟩⟩
  emb := (IsOpenEmbedding.sigmaMk (σ := fun c => (Y c).S)).comp (hκ.isEmb b).emb
  nodes _ _ h := ⟨c, _, hκ.nodes _ _ ⟨b, _, h, rfl⟩, rfl⟩

end Domain

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {O : Set (P × F.𝔡.E)} {B : NodalDiscs α.X (P × F.𝔡.E) O} {τ₀ : P} {K : Type} [Finite K] {Z : K → NodalSurface 0} {κ : (NodedSurface.sigma Z).S → α.X.S}

/-! ## 2. The maps `ϑ_y` as a gluing -/

/-- The coordinates `h_x` on the pieces. -/
def coordDiscs (B : NodalDiscs α.X (P × F.𝔡.E) O) (κ : (NodedSurface.sigma Z).S → α.X.S) (w : P × F.𝔡.E) : EndDiscs (NodedSurface.sigma Z).S (nodalPts α.X) := cutDiscs F.𝒟 κ (B.coord F.𝒟 w)

theorem isDiscs_coord (hκ : IsCut α.X Z κ) {w : P × F.𝔡.E} (hw : w ∈ O) : (coordDiscs B κ w).IsDiscs univ univ where
  sub _ _ := subset_univ _
  lt x _ p hp := (B.Γ x).norm_lt_one hw hp.2
  onto x _ z hz := by
    have h1 := (B.Γ' x).norm_lt_one hw hz
    obtain ⟨p, hp⟩ := hκ.surj (F.𝒟.pt x ((B.Γ' x).G (w, z)))
    have h2 : κ p ∈ F.𝒟.disk x 1 := hp ▸ pt_mem_disk h1.le h1
    refine ⟨p, h2, ?_⟩
    change (B.Γ x).G (w, F.𝒟.chart x (κ p)) = z
    rw [hp, chart_pt h1.le, B.right x w hw]
  inj x _ p hp q hq h := by
    have h1 : (B.Γ x).G (w, F.𝒟.chart x (κ p)) = (B.Γ x).G (w, F.𝒟.chart x (κ q)) := h
    have h2 := congrArg (fun z => (B.Γ' x).G (w, z)) h1
    simp only [B.left x w hw] at h2
    exact hκ.emb.injective ((F.𝒟.chart x).injOn hp.1 hq.1 h2)
  disj _ _ _ _ p hp hq := eq_of_mem (disk_subset_cdisk _ _ hp) (disk_subset_cdisk _ _ hq)

theorem isTop_coord (hκ : IsCut α.X Z κ) {w : P × F.𝔡.E} (hw : w ∈ O) : (coordDiscs B κ w).IsTop univ := by
  have hcont : ∀ x, ContinuousOn (fun p => B.coord F.𝒟 w x p) (F.𝒟.cdisk x 1) := fun x p hp => by
    have h1 : ContinuousAt (F.𝒟.chart x) p := (F.𝒟.chart x).continuousAt hp.1
    have h2 : ContinuousAt (fun z => (B.Γ x).G (w, z)) (F.𝒟.chart x p) := ContinuousAt.comp (f := fun z : ℂ => (w, z)) ((B.Γ x).smooth w hw _).continuousAt (by fun_prop)
    exact (ContinuousAt.comp (f := F.𝒟.chart x) (g := fun z => (B.Γ x).G (w, z)) h2 h1).continuousWithinAt
  have hk := hκ.emb.continuous
  refine ⟨fun x _ => (isOpen_disk x 1).preimage hk, fun x _ ρ hρ => ?_, fun x _ => (hcont x).comp hk.continuousOn fun p hp => disk_subset_cdisk _ _ hp⟩
  have h1 : IsClosed (F.𝒟.cdisk x 1 ∩ (fun p => ‖B.coord F.𝒟 w x p‖) ⁻¹' Iic ρ) := (hcont x).norm.preimage_isClosed_of_isClosed (isClosed_cdisk x le_rfl) isClosed_Iic
  have h2 : {p | p ∈ (coordDiscs B κ w).D x ∧ ‖(coordDiscs B κ w).h x p‖ ≤ ρ} = κ ⁻¹' (F.𝒟.cdisk x 1 ∩ (fun p => ‖B.coord F.𝒟 w x p‖) ⁻¹' Iic ρ) := by
    ext p
    refine ⟨fun h => ⟨disk_subset_cdisk _ _ h.1, h.2⟩, fun h => ⟨⟨h.1.1, lt_of_le_of_ne h.1.2 fun h3 => ?_⟩, h.2⟩⟩
    have h4 : ‖B.coord F.𝒟 w x (κ p)‖ ≤ ρ := h.2
    have h5 : B.coord F.𝒟 w x (κ p) = F.𝒟.chart x (κ p) := (B.Γ x).eq_self w hw _ (by rw [h3]; exact radS_four_lt_one.le)
    rw [h5, h3] at h4
    exact absurd h4 (not_le.2 hρ)
  rw [h2]
  exact h1.preimage hk

namespace VaryGluing

variable (S : VaryGluing F B τ₀)

/-- The pair `(τ, v')`. -/
def w (y : P × F.Param) : P × F.𝔡.E := (y.1, S.v y)

/-- The constants `c(b_x)`. -/
def cst (y : P × F.Param) (e : α.X.nodes) : ℂ := gluingConst (S.b y e)

theorem cst_ne {y : P × F.Param} {e : α.X.nodes} : S.cst y e ≠ 0 ↔ S.b y e ≠ 0 := not_congr gluingConst_eq_zero_iff

/-- The constants tend to `0`. -/
theorem eventually_cst_lt {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ e, ‖S.cst y e‖ < ε := by
  have h1 : ContinuousAt S.b (τ₀, 0) := (contDiffAt_fst.comp _ S.smooth.self_of_nhds).continuousAt
  have h2 : S.b (τ₀, 0) = 0 := (S.ident.self_of_nhds rfl).1
  refine eventually_all.2 fun e => ?_
  have h3 : ContinuousAt (fun y => ‖S.cst y e‖) (τ₀, 0) := (continuous_gluingConst.continuousAt.comp ((continuousAt_pi.1 h1) e)).norm
  refine h3.eventually (gt_mem_nhds ?_)
  change ‖gluingConst (S.b (τ₀, 0) e)‖ < ε
  rw [h2]
  simpa using hε

theorem mem_dom_iff {y : P × F.Param} {p : (NodedSurface.sigma Z).S} {r : ℝ} :
    p ∈ (nodalPairs α.X (S.cst y)).dom (coordDiscs B κ (S.w y)) r univ ↔ κ p ∈ B.dom F.𝒟 r (S.b y) (y.1, S.v y) :=
  ⟨fun h x hb hp => h.2 x (mem_univ x) (S.cst_ne.2 hb) hp, fun h => ⟨mem_univ _, fun x _ hc hp => h x (S.cst_ne.1 hc) hp⟩⟩

/-- **`ϑ_y` is a gluing at all nodal pairs**, with the coordinates `h_x`. -/
theorem isEndGluing_map (hκ : IsCut α.X Z κ) : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)),
    IsEndGluing S.r univ (coordDiscs B κ (S.w y)) (nodalPairs α.X (S.cst y)) (fun p => S.map y (κ p)) univ := by
  filter_upwards [S.mem, S.const_lt, S.surj, S.eq_iff] with y h1 h2 h3 h4
  refine ⟨isDiscs_coord hκ h1.1, isPairing_nodal h2, fun ζ => ⟨fun _ => ?_, fun _ => mem_univ _⟩, fun p hp q hq => ?_⟩
  · obtain ⟨p, hp, h⟩ := h3 ζ
    obtain ⟨p, rfl⟩ := hκ.surj p
    exact ⟨p, S.mem_dom_iff.2 hp, h⟩
  · refine (h4 _ (S.mem_dom_iff.1 hp) _ (S.mem_dom_iff.1 hq)).trans (or_congr hκ.emb.injective.eq_iff ⟨?_, ?_⟩)
    · rintro ⟨x, a1, a2⟩
      exact ⟨x, mem_univ x, S.cst_ne.2 a1, a2⟩
    · rintro ⟨x, -, a1, a2⟩
      exact ⟨x, S.cst_ne.1 a1, a2⟩

end VaryGluing

/-! ## 3. The pieces -/

/-- **The decomposition of `α_{(a, v)}` into the pieces `β_b(y)`.** `𝒟'` are the discs of `α` at the nodal points of the pieces, `a'` the constants `c(b_x)`, `k'` the structure `j(v')` on the pieces, `r` the
radius in the identification at the cut pairs. -/
structure SplitGluing (S : VaryGluing F B τ₀) (hκ : IsCut α.X Z κ) (𝒟' : MultiDisks Z) (r : ℝ) (y : P × F.Param) (a' : MultiPar Z) (k' : ∀ b, AlmostComplexStructure E2 (Z b).S)
    (hk : ∀ b, (𝒟' b).AgreesOn (k' b)) where
  /-- the discs at the cut points -/
  𝔇 : EndDiscs (𝒟'.glued a' hk).S (nodalPts α.X)
  /-- the map `⨆ β_b(y) → α_{(a, v)}` -/
  Θ : (𝒟'.glued a' hk).S → F.𝒟.Glued (F.c .exponential (S.o y))
  /-- it is onto and identifies `h_x(p) h_{x'}(q) = c(b_x)` at the cut pairs -/
  gluing : IsEndGluing r univ 𝔇 ((nodalPairs α.X (S.cst y)).without (IsCut.inner κ hκ)) Θ univ
  top : 𝔇.IsTop ((nodalPairs α.X (S.cst y)).without (IsCut.inner κ hκ)).A
  disc : ∀ x, 𝔇.D x = 𝒟'.proj a' hk '' (κ ⁻¹' F.𝒟.disk x 1)
  coord : ∀ x ∉ IsCut.inner κ hκ, ∀ p, κ p ∈ F.𝒟.disk x 1 → p ∈ 𝒟'.dom a' ∧ 𝔇.h x (𝒟'.proj a' hk p) = B.coord F.𝒟 (S.w y) x (κ p)
  /-- the points of the pieces which are used -/
  mem_dom : ∀ p ∈ 𝒟'.dom a', κ p ∈ B.dom F.𝒟 r (S.b y) (y.1, S.v y) → 𝒟'.proj a' hk p ∈ ((nodalPairs α.X (S.cst y)).without (IsCut.inner κ hκ)).dom 𝔇 r univ
  /-- `Θ` is `ϑ_y` on the pieces -/
  map_eq : ∀ p ∈ 𝒟'.dom a', κ p ∈ B.dom F.𝒟 r (S.b y) (y.1, S.v y) → Θ (𝒟'.proj a' hk p) = S.map y (κ p)
  hol : ∀ ζ ∈ ((nodalPairs α.X (S.cst y)).without (IsCut.inner κ hκ)).dom 𝔇 r univ, Intertwines (𝒟'.glued a' hk).j (F.surf .exponential (S.o y)).X.j Θ ζ
  /-- the marked points -/
  mark : ∀ p, κ p ∈ α.marks → p ∈ 𝒟'.dom a' ∧ 𝒟'.proj a' hk p ∈ ((nodalPairs α.X (S.cst y)).without (IsCut.inner κ hκ)).dom 𝔇 r univ ∧
    Θ (𝒟'.proj a' hk p) = F.𝒟.proj (F.c .exponential (S.o y)) (κ p)
  /-- the nodal points which are not glued -/
  node : ∀ p, ∀ x : nodalPts α.X, κ p = x.1 → y.2.1 (nodeOf x) = 0 → p ∈ 𝒟'.dom a' ∧ 𝒟'.proj a' hk p ∈ ((nodalPairs α.X (S.cst y)).without (IsCut.inner κ hκ)).dom 𝔇 r univ ∧
    Θ (𝒟'.proj a' hk p) = F.𝒟.proj (F.c .exponential (S.o y)) (κ p)

/-- A map from a disjoint union which is holomorphic on every part. -/
theorem intertwines_sigma {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k' : ∀ b, AlmostComplexStructure E2 (Z b).S} {k : AlmostComplexStructure E2 M} {f : (NodedSurface.sigma Z).S → M} {b : K} {p : (Z b).S}
    (hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f ⟨b, p⟩) (h : Intertwines (k' b) k (fun p => f ⟨b, p⟩) p) : Intertwines (sigmaACS k') k f ⟨b, p⟩ := by
  obtain ⟨T, h1, h2⟩ := h
  refine ⟨mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f ⟨b, p⟩, hf.hasMFDerivAt, fun v => ?_⟩
  have h3 : ∀ v : E2, (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f ⟨b, p⟩) v = T v := fun v =>
    (congrArg (fun L : E2 →L[ℝ] E2 => L v) (mfderiv_sigma (M := fun c => (Z c).S) (J₀ := 𝓘(ℝ, E2)) (J₁ := 𝓘(ℝ, E2)) f b p)).trans (congrArg (fun L : E2 →L[ℝ] E2 => L v) h1.mfderiv)
  exact (h3 _).trans ((h2 v).trans (congrArg _ (h3 v).symm))

/-- **A map on the glued surface is holomorphic if its composition with the projection is.** -/
theorem intertwines_of_proj {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k : AlmostComplexStructure E2 M} {𝒟' : MultiDisks Z} {a' : MultiPar Z} {k' : ∀ b, AlmostComplexStructure E2 (Z b).S}
    (hk : ∀ b, (𝒟' b).AgreesOn (k' b)) {f : (𝒟'.glued a' hk).S → M} {p : (NodedSurface.sigma Z).S} (hp : p ∈ 𝒟'.dom a') (h : Intertwines (sigmaACS k') k (fun q => f (𝒟'.proj a' hk q)) p) :
    Intertwines (𝒟'.glued a' hk).j k f (𝒟'.proj a' hk p) := by
  obtain ⟨T, h1, h2⟩ := h
  have h3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f (𝒟'.proj a' hk p) := (MultiDisks.mdifferentiableAt_iff_comp_proj hk hp).2 h1.mdifferentiableAt
  have h4 : ∀ v, T v = (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f (𝒟'.proj a' hk p)) (𝒟'.D a' hk p v) := fun v =>
    (congrArg (fun L : E2 →L[ℝ] E2 => L v) h1.mfderiv).symm.trans (MultiDisks.mfderiv_comp_proj hk hp h3 v)
  refine ⟨mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f (𝒟'.proj a' hk p), h3.hasMFDerivAt, fun v => ?_⟩
  obtain ⟨u, rfl⟩ := (MultiDisks.D_bijective hk hp).2 v
  exact (congrArg _ (MultiDisks.D_J hk hp u).symm).trans ((h4 _).symm.trans ((h2 u).trans (congrArg _ (h4 u))))

/-- The projection is holomorphic. -/
theorem intertwines_proj_multi {𝒟' : MultiDisks Z} {a' : MultiPar Z} {k' : ∀ b, AlmostComplexStructure E2 (Z b).S}
    (hk : ∀ b, (𝒟' b).AgreesOn (k' b)) {p : (NodedSurface.sigma Z).S} (hp : p ∈ 𝒟'.dom a') : Intertwines (sigmaACS k') (𝒟'.glued a' hk).j (𝒟'.proj a' hk) p :=
  ⟨𝒟'.D a' hk p, (MultiDisks.mdifferentiableAt_proj hk hp).hasMFDerivAt, fun v => MultiDisks.D_J hk hp v⟩

namespace VaryGluing

variable (S : VaryGluing F B τ₀)

/-- The constants `c(b_x)` and the structures `j(v')` on the pieces. -/
theorem exists_splitData (hκ : IsCut α.X Z κ) : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), (∃ a' : MultiPar Z, ∀ b x, (a' b).at' x = S.cst y (nodeOf (hκ.pt b x))) ∧
    ∃ k' : ∀ b, AlmostComplexStructure E2 (Z b).S, ∀ b p, Intertwines (k' b) (F.𝔡.j (S.v y)) (fun p => κ ⟨b, p⟩) p := by
  classical
  filter_upwards [S.eventually_cst_lt one_pos] with y h1
  refine ⟨?_, hκ.exists_pullJ _⟩
  let f : (NodedSurface.sigma Z).S → ℂ := fun z => if h : κ z ∈ nodalPts α.X then S.cst y (nodeOf ⟨κ z, h⟩) else 0
  have hf : ∀ b (x : nodalPts (Z b)), f ⟨b, x.1⟩ = S.cst y (nodeOf (hκ.pt b x)) := fun b x => dif_pos (hκ.pt b x).2
  obtain ⟨a', h2⟩ := MultiPar.exists_of_fun (Y := Z) f (fun z => by
    by_cases h : κ z ∈ nodalPts α.X
    · exact (congrArg norm (dif_pos h)).trans_lt (h1 _)
    · exact (congrArg norm (dif_neg h)).trans_lt (by rw [norm_zero]; exact one_pos)) fun z z' h => by
      obtain ⟨b, x, rfl, rfl⟩ := mem_nodes_sigma.1 h
      rw [hf, hf, hκ.pt_partner, nodeOf_partner]
  exact ⟨a', fun b x => (a'.at_mk x).symm.trans ((h2 ⟨b, x.1⟩ (nodal_piece.2 x.2)).trans (hf b x))⟩

/-- **The decomposition of the member `α_{(a, v)}` into the pieces `β_b(y)`**, for all `y = (τ, (a, v))` near `(τ₀, 0)`: the pieces are the surfaces `Z_b` with the structure `j(v')`, glued at their nodal
pairs with the discs of `α` and the constants `c(b_x)`; at the cut pairs they are glued with the coordinates `h_x`, the constants `c(b_x)` and any small radius `r`. -/
theorem exists_split (hκ : IsCut α.X Z κ) (hB : ∀ x ∈ IsCut.inner κ hκ, ∀ w ∈ O, ∀ z, (B.Γ x).G (w, z) = z) {𝒟' : MultiDisks Z}
    (h' : ∀ b x, (∀ p, (𝒟' b).chart x p = F.𝒟.chart (hκ.pt b x) (κ ⟨b, p⟩)) ∧
      (∀ p, p ∈ ((𝒟' b).chart x).source ↔ κ ⟨b, p⟩ ∈ (F.𝒟.chart (hκ.pt b x)).source) ∧ ∀ w : ℂ, ‖w‖ ≤ 1 → κ ⟨b, (𝒟' b).pt x w⟩ = F.𝒟.pt (hκ.pt b x) w)
    {r : ℝ} (hr : 0 < r) (hrS : r ≤ S.r) : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ (a' : MultiPar Z) (k' : ∀ b, AlmostComplexStructure E2 (Z b).S),
      (∀ b x, (a' b).at' x = S.cst y (nodeOf (hκ.pt b x))) → (∀ b p, Intertwines (k' b) (F.𝔡.j (S.v y)) (fun p => κ ⟨b, p⟩) p) →
      ∃ hk : ∀ b, (𝒟' b).AgreesOn (k' b), Nonempty (SplitGluing S hκ 𝒟' r y a' k' hk) := by
  have hrS1 : S.r ≤ 1 := S.r_lt.le
  have hr1 : r ≤ 1 := hrS.trans hrS1
  filter_upwards [S.mem, S.isEndGluing_map hκ, S.eventually_cst_lt (pow_pos hr 2), S.hol, S.mark, S.node, S.b_eq_zero_iff] with y hm hG hc hhol hmark hnode hb a' k' ha hk'
  have hw : S.w y ∈ O := hm.1
  have hk : ∀ b, (𝒟' b).AgreesOn (k' b) := hκ.agreesOn h' (F.agrees _ hm.2) hk'
  refine ⟨hk, ?_⟩
  have hc1 : ∀ e, ‖S.cst y e‖ < 1 := fun e => (hc e).trans_le (pow_le_one₀ hr.le hr1)
  -- the gluing at the nodal pairs of the pieces
  have hπ := hκ.isEndGluing_proj (𝒟 := F.𝒟) (h := B.coord F.𝒟 (S.w y)) (fun x hx p _ => hB x hx _ hw _) h' hc1 ha hk
  have hπ' := hπ.shrink le_rfl hr hr1 fun x _ => hc _
  have hG' := hG.shrink hrS1 hr hrS fun x _ => hc _
  have hne : Nonempty (NodedSurface.sigma Z).S := by
    obtain ⟨q⟩ : Nonempty (Quot fun x y : α.X.S => s(x, y) ∈ α.X.nodes) := α.X.connected.toNonempty
    obtain ⟨p, -⟩ := hκ.surj q.out
    exact ⟨p⟩
  obtain ⟨𝔇, Θ, e1, e2, e3, e4, e5⟩ := hG'.exists_quot (subset_univ _) hπ'
  -- the domains
  have d1 : ∀ p ∈ 𝒟'.dom a', κ p ∈ B.dom F.𝒟 r (S.b y) (y.1, S.v y) → p ∈ (nodalPairs α.X (S.cst y)).dom (coordDiscs B κ (S.w y)) r univ := fun p _ hp => S.mem_dom_iff.2 hp
  have d2 : ∀ p ∈ ((nodalPairs α.X (S.cst y)).only (IsCut.inner κ hκ)).dom (coordDiscs B κ (S.w y)) r univ, p ∈ 𝒟'.dom a' := fun p hp x hx hq => by
    -- the points of the removed discs do not lie in the domain
    have h1 : κ p ∈ F.𝒟.disk (hκ.pt p.1 x) 1 := ⟨((h' p.1 x).2.1 p.2).1 hq.1, by
      have := hq.2.trans_lt ((a' p.1).norm_lt x)
      rwa [(h' p.1 x).1] at this⟩
    have h2 := hp.2 (hκ.pt p.1 x) (hκ.mem_inner.2 ⟨_, x, rfl⟩) (by rw [ha] at hx; exact hx) h1
    have h3 : (coordDiscs B κ (S.w y)).h (hκ.pt p.1 x) p = (𝒟' p.1).chart x p.2 := (hB _ (hκ.mem_inner.2 ⟨_, x, rfl⟩) _ hw _).trans ((h' p.1 x).1 p.2).symm
    have h4 : ((nodalPairs α.X (S.cst y)).only (IsCut.inner κ hκ)).c (hκ.pt p.1 x) = (a' p.1).at' x := (ha _ _).symm
    rw [h3, h4] at h2
    exact absurd (hq.2.trans_lt h2) (not_lt.2 (mul_le_of_le_one_left (norm_nonneg _) hr1))
  have d3 : ∀ p, p ∈ (nodalPairs α.X (S.cst y)).dom (coordDiscs B κ (S.w y)) r univ → p ∈ ((nodalPairs α.X (S.cst y)).only (IsCut.inner κ hκ)).dom (coordDiscs B κ (S.w y)) r univ := fun p hp =>
    ⟨hp.1, fun e _ => hp.2 e (mem_univ e)⟩
  have hopen : IsOpen ((nodalPairs α.X (S.cst y)).dom (coordDiscs B κ (S.w y)) r univ) := hG'.isOpen_dom hr hr1 isOpen_univ (isTop_coord hκ hw)
  have htop := isTop_coord (B := B) hκ hw
  -- the remaining discs
  have f1 : ∀ x ∉ IsCut.inner κ hκ, ∀ p, κ p ∈ F.𝒟.disk x 1 → p ∈ ((nodalPairs α.X (S.cst y)).only (IsCut.inner κ hκ)).dom (coordDiscs B κ (S.w y)) r univ := fun x hx p hp =>
    ⟨mem_univ _, fun x' hx' _ hp' => absurd (eq_of_mem (disk_subset_cdisk _ _ hp) (disk_subset_cdisk _ _ hp') ▸ hx') hx⟩
  have hcoord : ∀ x ∉ IsCut.inner κ hκ, ∀ p, κ p ∈ F.𝒟.disk x 1 → 𝔇.h x (𝒟'.proj a' hk p) = B.coord F.𝒟 (S.w y) x (κ p) := fun x hx p hp => e3 x ⟨mem_univ _, hx⟩ p hp
  have huse : ∀ p, κ p ∈ B.dom F.𝒟 r (S.b y) (y.1, S.v y) → p ∈ 𝒟'.dom a' ∧ 𝒟'.proj a' hk p ∈ ((nodalPairs α.X (S.cst y)).without (IsCut.inner κ hκ)).dom 𝔇 r univ ∧ Θ (𝒟'.proj a' hk p) = S.map y (κ p) := fun p hp => by
    have h1 := (S.mem_dom_iff (κ := κ)).2 hp
    exact ⟨d2 p (d3 p h1), (e5 p (d3 p h1)).2 h1, e4 p h1⟩
  refine ⟨⟨𝔇, Θ, e1, ⟨fun x hx => ?_, fun x hx ρ hρ => ?_, fun x hx => ?_⟩, e2, fun x hx p hp => ⟨d2 p (f1 x hx p hp), hcoord x hx p hp⟩, fun p _ hp => (huse p hp).2.1, fun p _ hp => (huse p hp).2.2, fun ζ hζ => ?_, fun p hp => ?_,
    fun p x hp hx => ?_⟩⟩
  · rw [e2]
    exact MultiDisks.isOpen_image hk (htop.isOpen x (mem_univ x)) fun p hp => d2 p (f1 x hx.2 p hp)
  · have h1 := (htop.isClosed x (mem_univ x) ρ hρ).isCompact
    have h2 : {ζ | ζ ∈ 𝔇.D x ∧ ‖𝔇.h x ζ‖ ≤ ρ} = 𝒟'.proj a' hk '' {p | p ∈ (coordDiscs B κ (S.w y)).D x ∧ ‖(coordDiscs B κ (S.w y)).h x p‖ ≤ ρ} := by
      ext ζ
      constructor
      · rintro ⟨h3, h4⟩
        rw [e2] at h3
        obtain ⟨p, hp, rfl⟩ := h3
        rw [hcoord x hx.2 p hp] at h4
        exact ⟨p, ⟨hp, h4⟩, rfl⟩
      · rintro ⟨p, ⟨hp, h4⟩, rfl⟩
        refine ⟨by rw [e2]; exact ⟨p, hp, rfl⟩, ?_⟩
        rw [hcoord x hx.2 p hp]; exact h4
    rw [h2]
    exact (h1.image_of_continuousOn fun p hp => (MultiDisks.continuousAt_proj hk (d2 p (f1 x hx.2 p hp.1))).continuousWithinAt).isClosed
  · intro ζ hζ
    rw [e2] at hζ
    obtain ⟨p, hp, rfl⟩ := hζ
    refine ContinuousAt.continuousWithinAt ((MultiDisks.continuousAt_iff_comp_proj hk (d2 p (f1 x hx.2 p hp))).2 ?_)
    have h3 := (htop.isOpen x (mem_univ x)).mem_nhds hp
    refine ((htop.cont x (mem_univ x)).continuousAt h3).congr ?_
    filter_upwards [h3] with q hq using (hcoord x hx.2 q hq).symm
  · -- the map is holomorphic
    obtain ⟨p, hp, rfl⟩ := (hπ'.onto ζ).1 (mem_univ _)
    have hp' := (e5 p hp).1 hζ
    refine intertwines_of_proj hk (d2 p hp) ?_
    have h1 : Intertwines (sigmaACS k') (F.surf .exponential (S.o y)).X.j (fun q => S.map y (κ q)) p := by
      have h2 := hhol (κ p) fun x hbx hpx => ((S.mem_dom_iff.1 hp') x hbx hpx).trans_le (mul_le_mul_of_nonneg_right hrS (norm_nonneg _))
      have h3 : Intertwines (sigmaACS k') (F.𝔡.j (S.v y)) κ p := intertwines_sigma (b := p.1) (p := p.2) (hκ.emb.mdiff p) (hk' p.1 p.2)
      exact h2.comp h3
    refine h1.congr ?_
    filter_upwards [hopen.mem_nhds hp'] with q hq using e4 q hq
  · -- the marked points lie in no disc
    have h1 : κ p ∈ B.dom F.𝒟 r (S.b y) (y.1, S.v y) := fun x _ hx => absurd hp (disjoint_left.1 F.off_marks (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩))
    obtain ⟨a1, a2, a3⟩ := huse p h1
    exact ⟨a1, a2, a3.trans (hmark _ hp).2⟩
  · have h1 : κ p ∈ B.dom F.𝒟 r (S.b y) (y.1, S.v y) := fun x' hx' hp' => by
      rw [hp] at hp'
      obtain rfl := eq_of_nodal_mem (disk_subset_cdisk _ _ hp')
      exact absurd ((hb _).2 hx) hx'
    obtain ⟨a1, a2, a3⟩ := huse p h1
    refine ⟨a1, a2, a3.trans ?_⟩
    rw [hp]; exact (hnode x hx).2

end VaryGluing

end SFT
