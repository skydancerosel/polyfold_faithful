import SFT.Building.StraightenPieceCore
import SFT.Building.CoreTransport
import SFT.Building.BundleTransitionCore

/-!
# The transport of forms from a building to its pieces

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 13, and Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6.

`X` is a chart at a building, `X'` a chart at a piece of it, and `θ_w` the maps of the core of `StraightenPieceCore`, from the surface of `X'` to the surface of `X`. Forms over the core are carried from the bundle over
`X` to the bundle over `X'` by `θ_w^*`, multiplied with a function `μ` with compact support in the core. The forms are anti-linear for the structures at the centres; so the tangent maps are composed with the maps `χ_v`,
`χ'_{v'}` which belong to the structures `j(v)`, `j'(v')`. The parameters are `q = (w, (v, v'))`.

* `coreG`, `coreR`: the maps `G_q(⟨c', y⟩) = ⟨c, θ_w(y)⟩` and the linear maps `R_q = χ_v ∘ T G_q ∘ χ'_{v'}⁻¹`.
* **`isTransport_core`**: they are data for the transport of forms (`IsTransport`) near the base point.
* **`exists_formOp`**: there are operators `A(q)`, sc-smooth in `q` for both filtrations, with `A(q) η = μ · G_q^* η`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev SmallDiskStructure

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

open Classical in
/-- The points of one component of a disjoint union; the other components go to one point. -/
def onPiece {I : Type} [Finite I] {Y : I → NodalSurface 0} (c : I) (y₀ : (Y c).S) (y : (NodedSurface.sigma Y).S) : (Y c).S := if h : y.1 = c then h ▸ y.2 else y₀

theorem onPiece_mk {I : Type} [Finite I] {Y : I → NodalSurface 0} (c : I) (y₀ x : (Y c).S) : onPiece c y₀ ⟨c, x⟩ = x := dif_pos rfl

theorem contMDiffAt_onPiece {I : Type} [Finite I] {Y : I → NodalSurface 0} (c : I) (y₀ x : (Y c).S) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (onPiece (Y := Y) c y₀) ⟨c, x⟩ := by
  refine (contMDiffAt_sigma_iff (M := fun i => (Y i).S)).2 ?_
  exact contMDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall (onPiece_mk c y₀))

variable {X X' : ChartData δ} {c : X.I} {c' : X'.I} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The parameters `(w, (v, v'))`. -/
abbrev FormPar (W : Type) (X X' : ChartData δ) : Type := W × (X.VS × X'.VS)

/-- The maps `⟨c', y⟩ ↦ ⟨c, θ_w(y)⟩` between the surfaces of the charts. -/
def coreG (c : X.I) (c' : X'.I) (y₀ : (X'.Y c').S) (θ : W × (X'.Y c').S → (X.Y c).S) (q : FormPar W X X' × X'.Srf.S) : X.Srf.S := ⟨c, θ (q.1.1, onPiece c' y₀ q.2)⟩

/-- The linear maps `χ_v ∘ T G_q ∘ χ'_{v'}⁻¹`. -/
def coreR (c : X.I) (c' : X'.I) (y₀ : (X'.Y c').S) (θ : W × (X'.Y c').S → (X.Y c).S) (q : FormPar W X X' × X'.Srf.S) : E2 →L[ℝ] E2 :=
  (shiftJ X.Srf.j (X.strJ q.1.2.1) (coreG c c' y₀ θ q)).comp ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => coreG c c' y₀ θ (q.1, y)) q.2).comp (shiftInv X'.Srf.j (X'.strJ q.1.2.2) q.2))

theorem coreG_mk (y₀ : (X'.Y c').S) (θ : W × (X'.Y c').S → (X.Y c).S) (q : FormPar W X X') (y : (X'.Y c').S) : coreG c c' y₀ θ (q, ⟨c', y⟩) = ⟨c, θ (q.1, y)⟩ := by
  rw [coreG, onPiece_mk]

/-- **The data for the transport of forms**, for a map `θ` which is smooth near `(w₀, x)` and immersive there. -/
theorem isTransport_core (D : X.FormData) (D' : X'.FormData) {θ : W × (X'.Y c').S → (X.Y c).S} {w₀ : W} {x : (X'.Y c').S} (y₀ : (X'.Y c').S)
    (hθ : ∀ᶠ z in 𝓝 (w₀, x), ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ θ z) (hi : Immersive (fun y => θ (w₀, y)) x) (hW : (⟨c, θ (w₀, x)⟩ : X.Srf.S) ∉ X.Wt.pts) {μ : X'.Srf.S → ℝ}
    (hμ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ μ) : IsTransport X.Wt (coreG c c' y₀ θ) (coreR c c' y₀ θ) (fun q => μ q.2) (w₀, (X.center.2, X'.center.2)) ⟨c', x⟩ := by
  have hr := contMDiffAt_onPiece (Y := X'.Y) c' y₀ x
  -- smoothness on the disjoint unions
  have t1 : Tendsto (fun q : FormPar W X X' × X'.Srf.S => (q.1.1, onPiece c' y₀ q.2)) (𝓝 ((w₀, (X.center.2, X'.center.2)), ⟨c', x⟩)) (𝓝 (w₀, x)) := by
    have h2 : Tendsto (fun q : FormPar W X X' × X'.Srf.S => onPiece c' y₀ q.2) (𝓝 ((w₀, (X.center.2, X'.center.2)), ⟨c', x⟩)) (𝓝 x) := by
      have h3 := hr.continuousAt.tendsto
      rw [onPiece_mk] at h3
      exact h3.comp continuousAt_snd
    exact Tendsto.prodMk_nhds ((continuous_fst.comp continuous_fst).tendsto ((w₀, (X.center.2, X'.center.2)), (⟨c', x⟩ : X'.Srf.S))) h2
  have hr' : ∀ᶠ y : X'.Srf.S in 𝓝 ⟨c', x⟩, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (onPiece (Y := X'.Y) c' y₀) y := by
    have h1 : {y : X'.Srf.S | ∃ x' : (X'.Y c').S, (⟨c', x'⟩ : X'.Srf.S) = y} ∈ 𝓝 (⟨c', x⟩ : X'.Srf.S) := (isOpen_range_sigmaMk (σ := fun i => (X'.Y i).S) (i := c')).mem_nhds ⟨x, rfl⟩
    filter_upwards [h1] with y hy
    obtain ⟨x', rfl⟩ := hy
    exact contMDiffAt_onPiece c' y₀ x'
  have hG : ∀ᶠ q in 𝓝 (((w₀, (X.center.2, X'.center.2)) : FormPar W X X'), (⟨c', x⟩ : X'.Srf.S)), ContMDiffAt (𝓘(ℝ, FormPar W X X').prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (coreG c c' y₀ θ) q := by
    filter_upwards [t1.eventually hθ, continuousAt_snd.eventually hr'] with q h1 h2
    have h3 : ContMDiffAt (𝓘(ℝ, FormPar W X X').prod 𝓘(ℝ, E2)) (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) ∞ (fun q : FormPar W X X' × X'.Srf.S => (q.1.1, onPiece c' y₀ q.2)) q :=
      (ContMDiffAt.comp (I' := 𝓘(ℝ, FormPar W X X')) (g := fun p : FormPar W X X' => p.1) q contDiff_fst.contMDiff.contMDiffAt contMDiffAt_fst).prodMk
        (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := onPiece (Y := X'.Y) c' y₀) q h2 contMDiffAt_snd)
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := fun y : (X.Y c).S => (⟨c, y⟩ : X.Srf.S)) q (contMDiff_sigmaMk (M := fun i => (X.Y i).S) c).contMDiffAt (ContMDiffAt.comp (g := θ) q h1 h3)
  have hs := smoothTangent_change (S := X.Srf) (S' := X'.Srf) (P := FormPar W X X') (κ := X.strJ) (κ' := X'.strJ) (τ := fun q => q.2.1) (τ' := fun q => q.2.2) (contDiff_fst.comp contDiff_snd)
    (contDiff_snd.comp contDiff_snd) (q₀ := (w₀, (X.center.2, X'.center.2))) ((eventually_strJ D X.center_mem).mono fun _ h => h.1) ((eventually_strJ D' X'.center_mem).mono fun _ h => h.1)
    ((eventually_strJ D' X'.center_mem).mono fun _ h => h.2) hG
  refine ⟨hG, by rwa [coreG_mk], hs, ?_, Eventually.of_forall fun q => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := μ) q hμ.contMDiffAt contMDiffAt_snd⟩
  have h1 : (fun y : (X'.Y c').S => coreG c c' y₀ θ ((w₀, (X.center.2, X'.center.2)), ⟨c', y⟩)) = fun y => (⟨c, θ (w₀, y)⟩ : X.Srf.S) := funext fun y => coreG_mk y₀ θ _ y
  obtain ⟨T, h2, h3⟩ := Immersive.comp (χ := fun y : (X.Y c).S => (⟨c, y⟩ : X.Srf.S)) ⟨_, ((contMDiff_sigmaMk (M := fun i => (X.Y i).S) c (n := ∞)).mdifferentiable (by simp) _).hasMFDerivAt, by
    rw [mfderiv_sigmaMk]; exact fun _ _ h => h⟩ hi
  have h4 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y : (X'.Y c').S => coreG c c' y₀ θ ((w₀, (X.center.2, X'.center.2)), ⟨c', y⟩)) x = T := by
    rw [h1]; exact h2.mfderiv
  have h5 := (mfderiv_sigma (M := fun i => (X'.Y i).S) (fun y => coreG c c' y₀ θ ((w₀, (X.center.2, X'.center.2)), y)) c' x).trans h4
  have h6 : ∀ v : E2, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => coreG c c' y₀ θ ((w₀, (X.center.2, X'.center.2)), y)) (⟨c', x⟩ : X'.Srf.S) v = T v := fun v => congrArg (fun L : E2 →L[ℝ] E2 => L v) h5
  exact fun v w hvw => h3 ((h6 v).symm.trans (hvw.trans (h6 w)))

/-! ## 2. The operators for a piece -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {O : Set (P × (X.𝓕.T.F c).𝔡.E)} {B : NodalDiscs (X.Y c) (P × (X.𝓕.T.F c).𝔡.E) O} {τ₀ : P} {K : Type} [Finite K]
  {Z : K → NodalSurface 0} {κ : (NodedSurface.sigma Z).S → (X.Y c).S} {S : VaryGluing (X.𝓕.T.F c) B τ₀} {hκ : IsCut (X.Y c) Z κ} {𝒟' : MultiDisks Z} {hd : hκ.IsDiscs (X.𝓕.T.F c).𝒟 𝒟'} {b : K}
  {o₀' : (X'.𝓕.T.F c').O} {χ : (Z b).Iso ((X'.𝓕.T.F c').surf .exponential o₀').X} {x₀ : (markedPieces X'.B X'.P c').marks → (Z b).S}

/-- At the base point the map of the core is an immersion. -/
theorem immersive_core_base (hκ : IsCut (X.Y c) Z κ) (χ : (Z b).Iso ((X'.𝓕.T.F c').surf .exponential o₀').X) {f : (X'.Y c').S → (X.Y c).S} {C : Set (X'.Y c').S} (hC : ∀ p ∈ C, p ∈ (X'.𝓕.T.F c').𝒟.dom ((X'.𝓕.T.F c').c .exponential o₀'))
    (hf : ∀ p ∈ C, ∀ q : (Z b).S, χ.φ q = (X'.𝓕.T.F c').𝒟.proj ((X'.𝓕.T.F c').c .exponential o₀') p → f p = κ ⟨b, q⟩) {x : (X'.Y c').S} (hx : x ∈ interior C) : Immersive f x := by
  have h1 : Immersive (fun p => κ ⟨b, χ.φ.symm ((X'.𝓕.T.F c').𝒟.proj ((X'.𝓕.T.F c').c .exponential o₀') p)⟩) x :=
    Immersive.comp (χ := fun q => κ ⟨b, q⟩) (hκ.immersive b _) (Immersive.comp (χ := χ.φ.symm) (immersive_diffeo χ.φ.symm) (immersive_proj (hC x (interior_subset hx))))
  refine h1.congr ?_
  filter_upwards [mem_interior_iff_mem_nhds.1 hx] with p hp using hf p hp _ (χ.φ.apply_symm_apply _)

/-- **The operators on forms for a piece.** `θ` is a map as in `PieceGerm.exists_core`, on the compact set `C`; the support of `μ` lies over a closed set `K₀` in the interior of `C`, off the punctures and nodal points. Then for the parameters `q = (w, (v, v'))`
near the base point there are operators `A(q)`, sc-smooth in `q` on both filtrations, with `A(q) η = μ · G_q^* η`, that is `(A(q) η)(y) = μ(y) η(G_q(y)) ∘ R_q(y)`. -/
theorem exists_formOp (D : X.FormData) (D' : X'.FormData) [Fintype (markedPieces X'.B X'.P c').marks] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v)
    {C K₀ : Set (X'.Y c').S} (hκ : IsCut (X.Y c) Z κ) (χ : (Z b).Iso ((X'.𝓕.T.F c').surf .exponential o₀').X) (hCd : ∀ p ∈ C, p ∈ (X'.𝓕.T.F c').𝒟.dom ((X'.𝓕.T.F c').c .exponential o₀'))
    {θ : PieceW (X.𝓕.T.F c) P (markedPieces X'.B X'.P c').marks × (X'.Y c').S → (X.Y c).S} {w₀ : PieceW (X.𝓕.T.F c) P (markedPieces X'.B X'.P c').marks}
    (hθ₀ : ∀ p ∈ C, ∀ q : (Z b).S, χ.φ q = (X'.𝓕.T.F c').𝒟.proj ((X'.𝓕.T.F c').c .exponential o₀') p → θ (w₀, p) = κ ⟨b, q⟩)
    (hθ : ∀ᶠ w in 𝓝 w₀, ∀ p ∈ C, ContMDiffAt (𝓘(ℝ, PieceW (X.𝓕.T.F c) P (markedPieces X'.B X'.P c').marks).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ θ (w, p))
    (hK : IsClosed K₀) (hKC : K₀ ⊆ interior C) (hK' : ∀ p ∈ K₀, (⟨c', p⟩ : X'.Srf.S) ∉ X'.Wt.pts ∧ (⟨c, θ (w₀, p)⟩ : X.Srf.S) ∉ X.Wt.pts) {μ : X'.Srf.S → ℝ} (hμ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ μ)
    (hμK : ∀ y ∉ Sigma.mk c' '' K₀, μ y = 0) (y₀ : (X'.Y c').S) {T : Type*} [TopologicalSpace T] {t₀ : T} {q : T → FormPar (PieceW (X.𝓕.T.F c) P (markedPieces X'.B X'.P c').marks) X X'} (hq : ContinuousAt q t₀)
    (hq₀ : q t₀ = (w₀, (X.center.2, X'.center.2))) :
    ∃ (N : Set (FormPar (PieceW (X.𝓕.T.F c) P (markedPieces X'.B X'.P c').marks) X X')) (A : FormPar (PieceW (X.𝓕.T.F c) P (markedPieces X'.B X'.P c').marks) X X' → (X.Wt.cform hJ 2 le_rfl) 0 →L[ℝ] (X'.Wt.cform hJ 2 le_rfl) 0),
      IsOpen N ∧ q t₀ ∈ N ∧ ScFibMap (E := ScBanach.const (FormPar (PieceW (X.𝓕.T.F c) P (markedPieces X'.B X'.P c').marks) X X')) (F := X.Wt.cform hJ 2 le_rfl) (F' := X'.Wt.cform hJ 2 le_rfl) N A ∧
      ∀ᶠ t in 𝓝 t₀, ∀ v η', coreRel (X := X.Srf) (X' := X'.Srf) J₀ q (coreG c c' y₀ θ) (coreR c c' y₀ θ) μ t (evLin hJ X.Wt 2 le_rfl 0 v) η' → evLin hJ X'.Wt 2 le_rfl 0 (A (q t) v) = η' := by
  refine exists_coreOp hJ hq (K := Sigma.mk c' '' K₀) ((isClosedMap_sigmaMk (σ := fun i => (X'.Y i).S)) _ hK) hμK ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩; exact (hK' p hp).1
  · rintro _ ⟨p, hp, rfl⟩
    rw [hq₀]
    refine isTransport_core D D' y₀ ?_ (immersive_core_base hκ χ hCd hθ₀ (hKC hp)) (hK' p hp).2 hμ
    rw [nhds_prod_eq]
    exact eventually_prod_iff.2 ⟨_, hθ, _, mem_interior_iff_mem_nhds.1 (hKC hp), fun hw p' hp' => hw p' hp'⟩

end SFT
