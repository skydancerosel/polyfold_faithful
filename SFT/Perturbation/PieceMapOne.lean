import SFT.Building.StraightenPieceLiftMap
import SFT.Perturbation.DecompositionSolve

/-!
# The map of one piece

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12 and 13, and Section 17.

`X` is a chart of the space of buildings, `C'` a building without interface pairs which lies in the building of the centre of `X` by an embedding `e`, for example a piece of a floor, and `𝓕'` a family of the domain of `C'` with the discs of `X`,
for example the restricted family of `ChartData.exists_restriction`. At the free punctures of `C'` there are holomorphic coordinates which depend on finitely many parameters `τ` and on the deformation `v'`.

* `pieceFam`: the family `𝓕'` with the centre `C'`.
* **`exists_onePieceMap`**: the maps `Q_L : (τ, p) ↦ Q_L(τ, p)` into the parameters of `𝓕'` with the properties `core`, `near` and `smooth` of `PieceMaps`, and with the values which are described by `PieceMapAt`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The parameters -/

section Par

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}
  {𝓕 : BuildingFamily B P F₀} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (Y c) (Λ × (𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ}
  {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {C' : BuildingData H (NodedSurface.sigma Y')} {P' F₀' : Set (NodedSurface.sigma Y').S} {𝓕' : BuildingFamily C' P' F₀'} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}
  (S : ∀ c, VaryGluing (𝓕.T.F c) (D c) τ₀) (lam : 𝓕.DefPar →L[ℝ] 𝓕'.DefPar)

open Classical in
/-- `b(y)` as a function of the finitely many parameters `((a, v), τ)`. -/
def nodeBp (e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (b : (∀ c, (𝓕.S.G c).Param) × Λ) (k : FloorNode C') : ℂ :=
  if h : (e (nodeL k)).2 ∈ nodalPts (Y (e (nodeL k)).1) then (S (e (nodeL k)).1).b (b.2, b.1 (e (nodeL k)).1) (nodeOf ⟨(e (nodeL k)).2, h⟩) else 0

open Classical in
/-- **The parameters of the member of `𝓕'`** as a function of `((a, v), τ)`. -/
def parP (e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (b : (∀ c, (𝓕.S.G c).Param) × Λ) (c' : I') : (𝓕'.S.G c').Param :=
  (fun k => if h : Sym2.map (Sigma.mk c') k.1 ∈ (NodedSurface.sigma Y').nodes ∧ ∀ y ∈ Sym2.map (Sigma.mk c') k.1, y ∉ C'.punct then nodeBp S e b (⟨_, h⟩ : FloorNode C') else 0, lam (fun c => (S c).v (b.2, b.1 c)) c')

theorem famPar_eq_parP [IsEmpty (IfacePair C')] {hC : C'.IsBuilding 3 (δ.δ 0).δ} {q : (𝓕'.PSp N hC) 0} {z : Λ × (𝓕.PSp N hB) 0} (ha : q.1.2.1 = nodeB S e z) (hv : q.2 = pieceDef S lam z) :
    𝓕'.famPar q = parP (𝓕' := 𝓕') S lam e (𝓕.famPar z.2, z.1) := by
  funext c'
  refine Prod.ext (funext fun k => ?_) (by rw [show (𝓕'.famPar q c').2 = q.2 c' from rfl, hv]; rfl)
  change glPar q.1 (Sym2.map (Sigma.mk c') k.1) = _
  rw [glPar, dif_neg fun ⟨z, _⟩ => isEmptyElim z, ha]
  rfl

theorem parP_zero (e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) : ∀ᶠ τ in 𝓝 τ₀, parP (𝓕' := 𝓕') S lam e (0, τ) = 0 := by
  have h1 : ∀ c, Tendsto (fun τ : Λ => ((τ, 0) : Λ × (𝓕.T.F c).Param)) (𝓝 τ₀) (𝓝 (τ₀, 0)) := fun c => (Continuous.prodMk_left _).tendsto _
  filter_upwards [eventually_all.2 fun c => (h1 c).eventually (S c).ident] with τ h
  funext c'
  refine Prod.ext (funext fun k => ?_) ?_
  · unfold parP
    dsimp only
    split_ifs with h2
    · change nodeBp S e (0, τ) _ = 0
      unfold nodeBp
      split_ifs with h3
      · exact congrFun (h _ rfl).1 _
      · rfl
    · rfl
  · have h2 : (fun c => (S c).v (τ, (0 : ∀ c, (𝓕.S.G c).Param) c)) = (0 : 𝓕.DefPar) := funext fun c => (h c rfl).2
    exact congrFun ((congrArg lam h2).trans (map_zero lam)) c'

theorem contDiffAt_parP (e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) : ∀ᶠ b in 𝓝 ((0 : ∀ c, (𝓕.S.G c).Param), τ₀), ContDiffAt ℝ ∞ (parP (𝓕' := 𝓕') S lam e) b := by
  have cb : ∀ c, Tendsto (fun b : (∀ c, (𝓕.S.G c).Param) × Λ => ((b.2, b.1 c) : Λ × (𝓕.T.F c).Param)) (𝓝 (0, τ₀)) (𝓝 (τ₀, 0)) := fun c =>
    (continuous_snd.prodMk ((continuous_apply c).comp continuous_fst)).tendsto ((0, τ₀) : (∀ c, (𝓕.S.G c).Param) × Λ)
  have cs : ∀ c, ContDiff ℝ ∞ fun b : (∀ c, (𝓕.S.G c).Param) × Λ => ((b.2, b.1 c) : Λ × (𝓕.T.F c).Param) := fun c =>
    contDiff_snd.prodMk ((ContinuousLinearMap.proj (R := ℝ) (φ := fun c => (𝓕.S.G c).Param) c).contDiff.comp contDiff_fst)
  filter_upwards [eventually_all.2 fun c => (cb c).eventually (S c).smooth] with b hb
  have h1 : ∀ c, ContDiffAt ℝ ∞ (fun b : (∀ c, (𝓕.S.G c).Param) × Λ => ((S c).b (b.2, b.1 c), (S c).v (b.2, b.1 c))) b := fun c => (hb c).comp b (cs c).contDiffAt
  have hn : ∀ k : FloorNode C', ContDiffAt ℝ ∞ (fun b => nodeBp S e b k) b := fun k => by
    unfold nodeBp
    split_ifs with h
    · exact ((contDiff_apply ℝ ℂ _).comp contDiff_fst).contDiffAt.comp b (h1 _)
    · exact contDiffAt_const
  refine contDiffAt_pi.2 fun c' => ContDiffAt.prodMk (contDiffAt_pi.2 fun k => ?_) ?_
  · split_ifs with h
    · exact hn _
    · exact contDiffAt_const
  · have h2 : ContDiffAt ℝ ∞ (fun b : (∀ c, (𝓕.S.G c).Param) × Λ => ((fun c => (S c).v (b.2, b.1 c)) : 𝓕.DefPar)) b := contDiffAt_pi.2 fun c => contDiff_snd.contDiffAt.comp b (h1 c)
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun c => (𝓕'.S.G c).𝔡.E) c').contDiff.comp lam.contDiff).contDiffAt.comp b h2

end Par

/-! ## 2. The map -/

/-- The family of a piece with its centre, as an object of the same kind as the family of a chart. -/
abbrev pieceFam {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {C' : BuildingData H (NodedSurface.sigma Y')} (hC : C'.IsBuilding 3 (δ.δ 0).δ) {N : ℕ} (L' : BaseLoops C' N) {P' F₀' : Set (NodedSurface.sigma Y').S}
    (𝓕' : BuildingFamily C' P' F₀') {v₁ : (ZSp δ hC N) 0} (h₁ : IsCenter 𝓕'.𝔅 L' v₁) {β' : ℝ → ℝ} (hβ' : IsCutoff β') : CenterFam δ := ⟨I', Y', C', hC, N, L', P', F₀', 𝓕', v₁, h₁, β', hβ'⟩

variable [T2Space Q] [CompactSpace Q] (X : ChartData δ) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ}
  {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {C' : BuildingData H (NodedSurface.sigma Y')} {P' F₀' : Set (NodedSurface.sigma Y').S} {𝓕' : BuildingFamily C' P' F₀'} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma X.Y).S}
  (S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀) {A : ∀ c, Set (X.Y c).nodes} (lam : X.𝓕.DefPar →L[ℝ] 𝓕'.DefPar)
  {C : StdChoice E Q} (G : ∀ P : orbits H, StdLoop C P.1) (Θ : RN X.N → RN C.N) (Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)) {β' : ℝ → ℝ}

/-- **The map of one piece.** `near`, `smooth` and `core` are the fields of `PieceMaps` for this piece, `smooth` even on a full neighbourhood of the centre and not only for `r ≥ 0`; `theta` gives the maps `θ_b` between the surfaces with `ũ_Q = ũ_p ∘ θ_b` on a compact part of the core, and `[θ_b(y)] = ϑ(e(y))` in the glued surface; `values` describes the members `Q_L(τ, p)`: `r = 0`, the gluing parameters `b(τ, p)`, the deformation `λ(v'(τ, p))`, and the map of `p`, straightened at the depth `L` at all free punctures of the piece. -/
theorem exists_onePieceMap [IsEmpty (IfacePair C')] (hC : C'.IsBuilding 3 (δ.δ 0).δ) (hR : C'.IsRestr X.B e) (hD : DiscRestr 𝓕'.𝔅 X.𝓕.𝔅 e) {L' : BaseLoops C' X.N} (hL : LoopRestr L' X.L e)
    (hA : ∀ c, ∀ x : nodalPts (X.Y c), nodeOf x ∈ A c → ∀ w ∈ OΛ c, ∀ z, ((D c).Γ x).G (w, z) = z) (hAn : ∀ (k : FloorNode C') c (x : nodalPts (X.Y c)), e (nodeL k) = ⟨c, x.1⟩ → nodeOf x ∈ A c)
    (hβ' : IsCutoff β') (hΘs : ContDiff ℝ ∞ Θ) (hΘ : ∀ q, Θ (X.L.emb q) = C.emb q) (hOΛ : ∀ c, IsOpen (OΛ c))
    (hΓ : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z)
    {v₁ : (ZSp δ hC X.N) 0} (h₁ : IsCenter 𝓕'.𝔅 L' v₁) :
    ∃ (W₀ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)) (Q₀ : ℝ → Λ × X.Sp 0 → (pieceFam hC L' 𝓕' h₁ hβ').Sp 0), (∀ c, W₀ c ∈ 𝓝 (τ₀, 0) ∧ W₀ c ⊆ OΛ c) ∧
      -- `core`
      (∀ K₁ : Set (NodedSurface.sigma Y').S, (pieceFam hC L' 𝓕' h₁ hβ').Core K₁ → ∃ (K₀ : Set (NodedSurface.sigma X.Y).S) (𝒲 : Set ((ParOf X × Λ) × CoreMap X)) (P : ParOf X × Λ → CoreMap X → (pieceFam hC L' 𝓕' h₁ hβ').Par × (pieceFam hC L' 𝓕' h₁ hβ').CoreMap),
        Core X K₀ ∧ LevelMap K₀ K₁ 𝒲 P ∧ ((X.𝓕.famPar X.center, τ₀), uOf X.center) ∈ 𝒲 ∧
        (∀ᶠ τ in 𝓝 τ₀, (P (X.𝓕.famPar X.center, τ) (uOf X.center)).1 = 𝓕'.famPar (pieceFam hC L' 𝓕' h₁ hβ').center ∧ EqOn (P (X.𝓕.famPar X.center, τ) (uOf X.center)).2 ((pieceFam hC L' 𝓕' h₁ hβ').uOf (pieceFam hC L' 𝓕' h₁ hβ').center) K₁) ∧
        ∃ T ∈ 𝓝 τ₀, ∀ᶠ ℓ in atTop, ∀ᶠ p in 𝓝 X.center, p ∈ X.O → ∀ τ ∈ T, 𝓕'.famPar (Q₀ ℓ (τ, p)) = (P (X.𝓕.famPar p, τ) (uOf p)).1 ∧ EqOn (P (X.𝓕.famPar p, τ) (uOf p)).2 ((pieceFam hC L' 𝓕' h₁ hβ').uOf (Q₀ ℓ (τ, p))) K₁) ∧
      -- `theta`: the maps of the pieces are given by maps `θ` between the surfaces
      (∀ K₁ : Set (NodedSurface.sigma Y').S, (pieceFam hC L' 𝓕' h₁ hβ').Core K₁ → ∃ (θ : ParOf X × Λ → (NodedSurface.sigma Y').S → (NodedSurface.sigma X.Y).S) (V : Set (ParOf X × Λ)) (K₀ : Set (NodedSurface.sigma X.Y).S),
        IsOpen V ∧ (0, τ₀) ∈ V ∧ Core X K₀ ∧ (∀ᶠ b in 𝓝 (0, τ₀), ContDiffAt ℝ ∞ (parP (𝓕' := 𝓕') S lam e) b) ∧
        (∀ b ∈ V, ∀ y ∈ K₁, ContMDiffAt (𝓘(ℝ, ParOf X × Λ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : (ParOf X × Λ) × (NodedSurface.sigma Y').S => θ q.1 q.2) (b, y) ∧ θ b y ∈ K₀) ∧
        (∀ᶠ τ in 𝓝 τ₀, ∀ y ∈ K₁, θ (0, τ) y = e y) ∧
        ∃ T ∈ 𝓝 τ₀, ∀ᶠ ℓ in atTop, ∀ᶠ p in 𝓝 X.center, p ∈ X.O → ∀ τ ∈ T, 𝓕'.famPar (Q₀ ℓ (τ, p)) = parP (𝓕' := 𝓕') S lam e (X.𝓕.famPar p, τ) ∧ ∀ y ∈ K₁, (pieceFam hC L' 𝓕' h₁ hβ').uOf (Q₀ ℓ (τ, p)) y = uOf p (θ (X.𝓕.famPar p, τ) y) ∧
          ∃ q ∈ (X.𝓕.T.F (e y).1).𝒟.dom ((X.𝓕.T.F (e y).1).c .exponential ((S (e y).1).o (splitPar X.𝓕 (e y).1 (τ, p)))), θ (X.𝓕.famPar p, τ) y = ⟨(e y).1, q⟩ ∧
            (X.𝓕.T.F (e y).1).𝒟.proj ((X.𝓕.T.F (e y).1).c .exponential ((S (e y).1).o (splitPar X.𝓕 (e y).1 (τ, p)))) q = (S (e y).1).map (splitPar X.𝓕 (e y).1 (τ, p)) (e y).2) ∧
      -- `near`
      (∀ U ∈ 𝓝 (pieceFam hC L' 𝓕' h₁ hβ').center, ∀ᶠ ℓ in atTop, ∀ᶠ q : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), Q₀ ℓ q ∈ U) ∧
      -- `smooth`
      (∀ᶠ ℓ in atTop, ∃ W : Set (Λ × X.Sp 0), IsOpen W ∧ (τ₀, X.center) ∈ W ∧ IsScSmooth (E := (ScBanach.const Λ).prod X.Sp) (F := (pieceFam hC L' 𝓕' h₁ hβ').Sp) W (Q₀ ℓ) ∧ ∀ q ∈ W, ∀ m, 0 ≤ (Q₀ ℓ q).1.1 m) ∧
      -- `values`
      ∀ᶠ ℓ : ℝ in atTop, ∃ O, (τ₀, X.center) ∈ O ∧ PieceMapAt X.L X.β S (A := A) lam G Θ Γf Γf' (e := e) hC L' β' W₀ ℓ O (Q₀ ℓ) := by
  obtain ⟨W₀, Q₀, hW₀, near, vals, core⟩ := exists_pieceChoice (L := X.L) (β := X.β) (A := A) S lam G Θ Γf Γf' hC hR hD hL hA hAn X.hβ hβ' X.h₀ hΘs hΘ hOΛ hΓ h₁
  have theta : ∀ K₁ : Set (NodedSurface.sigma Y').S, (pieceFam hC L' 𝓕' h₁ hβ').Core K₁ → ∃ (θ : ParOf X × Λ → (NodedSurface.sigma Y').S → (NodedSurface.sigma X.Y).S) (V : Set (ParOf X × Λ)) (K₀ : Set (NodedSurface.sigma X.Y).S),
        IsOpen V ∧ (0, τ₀) ∈ V ∧ Core X K₀ ∧ (∀ᶠ b in 𝓝 (0, τ₀), ContDiffAt ℝ ∞ (parP (𝓕' := 𝓕') S lam e) b) ∧
        (∀ b ∈ V, ∀ y ∈ K₁, ContMDiffAt (𝓘(ℝ, ParOf X × Λ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : (ParOf X × Λ) × (NodedSurface.sigma Y').S => θ q.1 q.2) (b, y) ∧ θ b y ∈ K₀) ∧
        (∀ᶠ τ in 𝓝 τ₀, ∀ y ∈ K₁, θ (0, τ) y = e y) ∧
        ∃ T ∈ 𝓝 τ₀, ∀ᶠ ℓ in atTop, ∀ᶠ p in 𝓝 X.center, p ∈ X.O → ∀ τ ∈ T, 𝓕'.famPar (Q₀ ℓ (τ, p)) = parP (𝓕' := 𝓕') S lam e (X.𝓕.famPar p, τ) ∧ ∀ y ∈ K₁, (pieceFam hC L' 𝓕' h₁ hβ').uOf (Q₀ ℓ (τ, p)) y = uOf p (θ (X.𝓕.famPar p, τ) y) ∧
          ∃ q ∈ (X.𝓕.T.F (e y).1).𝒟.dom ((X.𝓕.T.F (e y).1).c .exponential ((S (e y).1).o (splitPar X.𝓕 (e y).1 (τ, p)))), θ (X.𝓕.famPar p, τ) y = ⟨(e y).1, q⟩ ∧
            (X.𝓕.T.F (e y).1).𝒟.proj ((X.𝓕.T.F (e y).1).c .exponential ((S (e y).1).o (splitPar X.𝓕 (e y).1 (τ, p)))) q = (S (e y).1).map (splitPar X.𝓕 (e y).1 (τ, p)) (e y).2 := fun K₁ hK₁ => by
    obtain ⟨θ, V, K₀, hV, hV₀, hK₀, hK₀n, hθ, hθ0, hval⟩ := exists_pieceTheta (L := X.L) (β := X.β) (A := A) S hR hA X.hβ X.v₀ hK₁.1 hK₁.2
    obtain ⟨V', hV'1, hV'2, hV'3⟩ := _root_.mem_nhds_iff.1 ((contDiffAt_parP (𝓕' := 𝓕') S lam e).and (hV.mem_nhds hV₀))
    refine ⟨θ, V, K₀, hV, hV₀, ⟨hK₀, hK₀n⟩, contDiffAt_parP (𝓕' := 𝓕') S lam e, hθ, hθ0, ?_⟩
    obtain ⟨T₁, hT₁, M₁, hM₁, hcore⟩ := core K₁ hK₁.1 hK₁.2
    have g1 : Tendsto (fun z : Λ × X.Sp 0 => ((X.𝓕.famPar z.2, z.1) : ParOf X × Λ)) (𝓝 (τ₀, X.center)) (𝓝 (0, τ₀)) := by
      refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun c => ?_) (continuous_fst.tendsto _)
      have h1 := (continuousAt_splitPar (Λ := Λ) (c := c) (τ₀ := τ₀) (center_glueReg (𝓕 := X.𝓕) (hB := X.hB) X.v₀).mem).tendsto
      rw [show splitPar X.𝓕 c (τ₀, X.𝓕.pZero X.N X.hB X.v₀) = (τ₀, 0) from Prod.ext rfl (X.𝓕.famPar_zero X.v₀ c)] at h1
      exact (continuous_snd.tendsto _).comp h1
    have g2 := (continuous_snd.tendsto (τ₀, X.center)).eventually (X.toFam.visible_center (K := K₀) ⟨hK₀, hK₀n⟩)
    obtain ⟨T₂, hT₂, M₂, hM₂, hTM⟩ := mem_nhds_prod_iff.1 ((hval.and (g1.eventually (hV'2.mem_nhds hV'3))).and g2)
    refine ⟨T₁ ∩ T₂, inter_mem hT₁ hT₂, ?_⟩
    filter_upwards [hcore] with ℓ hℓ
    filter_upwards [hM₁, hM₂] with p hp₁ hp₂ hpO τ hτ
    obtain ⟨-, b2, b3, -, b5⟩ := hℓ τ hτ.1 p hp₁
    obtain ⟨⟨c1, c2⟩, c3⟩ := hTM (show (τ, p) ∈ T₂ ×ˢ M₂ from ⟨hτ.2, hp₂⟩)
    refine ⟨famPar_eq_parP S lam b2 b3, fun y hy => ?_⟩
    obtain ⟨d1, d2, d5⟩ := c1 y hy
    obtain ⟨d3, d4⟩ := c3 _ (hθ _ (hV'1 c2).2 y hy).2
    set x := θ (X.𝓕.famPar p, τ) y with hx
    have hx0 := hK₀n x (hθ _ (hV'1 c2).2 y hy).2
    have hs : splitV X.L X.β S (τ, p) (e y) = uOf p x := by
      rw [d2]
      refine (congrArg _ d4).trans ?_
      exact Prod.ext (by simp only [tShift]; exact add_neg_cancel_right _ _) rfl
    have hr : (uOf p x).2 ∈ range X.L.emb := by
      have h1 := mem_range hpO (X.toFam.pr p x) fun h => hx0 (Or.inl ((glueBuilding_mem_punct (mem_glueDom hpO) d3).1 h))
      have h2 : glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1 (X.toFam.pr p x) = _ := (vecGlue_proj (U := fun y => shiftedMap X.𝓕.𝔅 X.L p.1 ⟨x.1, y⟩) X.hβ d3).trans d4
      rw [h2] at h1; exact h1
    refine ⟨?_, d5⟩
    rw [show (pieceFam hC L' 𝓕' h₁ hβ').uOf (Q₀ ℓ (τ, p)) y = _ from b5 y hy]
    exact (mixVal_eq S Θ hC hΘ (hK₁.2 y hy) (d1.trans hs) hs hr)
  refine ⟨W₀, Q₀, hW₀, fun K₁ hK₁ => ?_, theta, near, ?_, vals⟩
  · obtain ⟨θ, V, K₀, hV, hV₀, ⟨hK₀, hK₀n⟩, -, hθ, hθ0, T, hT, hval⟩ := theta K₁ hK₁
    obtain ⟨V', hV'1, hV'2, hV'3⟩ := _root_.mem_nhds_iff.1 ((contDiffAt_parP (𝓕' := 𝓕') S lam e).and (hV.mem_nhds hV₀))
    have hLM := LevelMap.of_smooth (M := ℝ × RN X.N) (M' := ℝ × RN X.N) (X := ℝ) (K := K₀) (K' := K₁) (O := V' ×ˢ univ) (hV'2.prod isOpen_univ) (c := fun q => parP (𝓕' := 𝓕') S lam e q.1)
      (fun q hq => ((hV'1 hq.1).1.comp q contDiff_fst.contDiffAt).contDiffWithinAt) (θ := fun q => θ q.1)
      (fun b hb x hx => ContMDiffAt.comp (g := fun q : (ParOf X × Λ) × (NodedSurface.sigma Y').S => θ q.1 q.2) (f := fun q : ((ParOf X × Λ) × ℝ) × (NodedSurface.sigma Y').S => (q.1.1, q.2)) (b, x) (hθ b.1 (hV'1 hb.1).2 x hx).1
        ((ContMDiffAt.comp (b, x) contDiff_fst.contMDiff.contMDiffAt contMDiffAt_fst).prodMk contMDiffAt_snd))
      (fun b hb x hx => (hθ b.1 (hV'1 hb.1).2 x hx).2) (T := fun q => q.2.2) (fun b _ x _ w => contMDiffAt_snd.snd) (𝒰 := univ) (Ξ := fun _ _ => (0 : ℝ)) (levelSmoothOn_const 0)
    have h00 : X.𝓕.famPar X.center = 0 := funext fun c => X.𝓕.famPar_zero X.v₀ c
    refine ⟨K₀, _, _, ⟨hK₀, hK₀n⟩, hLM, ⟨mem_univ _, by rw [h00]; exact hV'3, mem_univ _⟩, ?_, ?_⟩
    · filter_upwards [parP_zero (𝓕' := 𝓕') S lam e, hθ0] with τ a1 a2
      rw [h00]
      refine ⟨a1.trans (funext fun c => 𝓕'.famPar_zero v₁ c).symm, fun y hy => ?_⟩
      change uOf X.center (θ (0, τ) y) = mapOf δ 𝓕'.𝔅 L' hC v₁ y
      have b1 : e y ∉ X.B.punct := fun h => hK₁.2 y hy (hR.of_mem_ends X.hB (Or.inl h))
      rw [a2 y hy, h₁.1 y fun h => hK₁.2 y hy (Or.inl h), hR.a, hR.u, hL.emb]
      exact X.h₀.1 _ b1
    · exact ⟨T, hT, hval.mono fun ℓ h => h.mono fun p h hp τ hτ => ⟨(h hp τ hτ).1, fun y hy => ((h hp τ hτ).2 y hy).1.symm⟩⟩
  · filter_upwards [vals] with ℓ ⟨O, hO₀, h⟩
    refine ⟨O, h.isOpen, hO₀, h.smooth, fun q hq m => ?_⟩
    rw [h.r q hq]; exact le_rfl

end SFT.Perturbation
