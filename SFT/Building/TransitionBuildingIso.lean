import SFT.Building.TransitionSurfaceIso
import SFT.Building.TransitionAngles

/-!
# The transition between two charts: the isomorphisms `Ψ(p) → Ψ'(f(p))`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 10; blueprint for the stable buildings, 12.1 and 12.2.

* **`Heights.exists_buildingIso`**: the buildings `Ψ(p)` and `Ψ'(p')` are isomorphic by `φ_p`, for all `p` near `p₀` with `r(p) ≥ 0` and every `p'` with the parameters `(r', ã', v')(p)` and the values
  `(-d) ∗ (Id × Θ) ∘ w_p ∘ φ_p⁻¹`. At the interfaces with `r'_j(p) = 0` the parameters `ϑ` and `ϑ̃` correspond in the sense of `IsNeckAngle`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}

namespace BuildingFamily

variable {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F₀'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0}

namespace MovedPoints

variable {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} {D : MoveData S} {A' : Anchors B'} {ℛ' : RN N' → RN N'} {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} {hP : ↑K'.pts ⊆ P'}
  [∀ c, Fintype (markedPieces B' P' c).marks] {M : MovedPoints D K' hP} {lam' : Fin (B'.top + 1) → ℝ}

/-- **The angles at the unglued interfaces.** The parameters `ϑ` of `p` and `ϑ'` of `p'` correspond under `φ_p` at every interface pair of the second building with `r'_j = 0`. -/
def AnglesMatch (M : MovedPoints D K' hP) (p : (𝓕.PSp N hB) 0) (p' : (𝓕'.PSp N' hB') 0) : Prop :=
  ∀ c (y : nodalPts (Y' (D.e c))) (hI : B'.IsIface ⟨D.e c, y.1⟩ ⟨D.e c, (partner y).1⟩), p'.1.1 (ifaceIdx hB' ⟨(_, _), hI⟩) = 0 →
    ∃ (x : nodalPts (Y c)) (hJ : B.IsIface ⟨c, x.1⟩ ⟨c, (partner x).1⟩),
      IsNeckAngle (𝓕'.S.G (D.e c)).𝒟 (𝓕.S.G c).𝒟 (D.psi c (M.theta p c)) y x (ifPar hB' ⟨(_, _), hI⟩ p'.1.2.2).2.2.2 (ifPar hB ⟨(_, _), hJ⟩ p.1.2.2).2.2.2

/-- **The isomorphism `φ_p` at an unglued interface pair with the normal form `(α, β, V)`**: it maps the points of the pair to each other, and its differentials are `e^α`, `e^β` in the coordinates of the
discs. -/
theorem surfIso_neck {p : (𝓕.PSp N hB) 0} (hp : p.1 ∈ glueDom hB) (hO : ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O) {p' : (𝓕'.PSp N' hB') 0} (hp' : p'.1 ∈ glueDom hB') (hO' : ∀ c, 𝓕'.famPar p' c ∈ (𝓕'.T.F c).O)
    (hpar : 𝓕'.parO p' = M.par p) {c : I} {y : nodalPts (Y' (D.e c))} {x : nodalPts (Y c)}
    (φ : (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p)).Iso (MultiDisks.glued 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p')))
    (h1 : ∀ y q, (D.g c).inv (D.tau K' (p, M.x p) c) (M.tgtPr p c q) = (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) y →
      φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, y⟩) = MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨D.e c, q⟩)
    (hI : B'.IsIface ⟨D.e c, y.1⟩ ⟨D.e c, (partner y).1⟩) (hJ : B.IsIface ⟨c, x.1⟩ ⟨c, (partner x).1⟩) (h00 : (gluePar p'.1 (D.e c)).at' y = 0) {α β₀ : ℂ} {V : ℂ × ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hV : ContDiffAt ℝ ∞ V 0) (hV0 : V 0 = 0) (hF₀ : IsNeckForm (𝓕'.S.G (D.e c)).𝒟 (𝓕.S.G c).𝒟 (D.psi c (M.theta p c)) y x α β₀ V ρ) :
    (gluePar p.1 c).at' x = 0 ∧
    φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, x.1⟩) = MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨D.e c, y.1⟩ ∧
    φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, (partner x).1⟩) = MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨D.e c, (partner y).1⟩ ∧
    (∀ u w : E2, φ.D (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, x.1⟩) (MultiDisks.D 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, x.1⟩ u) =
        MultiDisks.D 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨D.e c, y.1⟩ w →
      (Y c).areaMD ((𝓕.𝔅.𝒟 c).chart x) x.1 u = Complex.exp α * (Y' (D.e c)).areaMD ((𝓕'.𝔅.𝒟 (D.e c)).chart y) y.1 w) ∧
    ∀ u w : E2, φ.D (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, (partner x).1⟩) (MultiDisks.D 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, (partner x).1⟩ u) =
        MultiDisks.D 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨D.e c, (partner y).1⟩ w →
      (Y c).areaMD ((𝓕.𝔅.𝒟 c).chart (partner x)) (partner x).1 u = Complex.exp β₀ * (Y' (D.e c)).areaMD ((𝓕'.𝔅.𝒟 (D.e c)).chart (partner y)) (partner y).1 w := by
  have t0 : (D.tgtPar c (M.theta p c)).toPlumbing.at' y = 0 := by
    refine (M.tgtPar_at p c y).trans ?_
    rw [← hpar, ← congrFun (gluePar_eq (.of_mem hp') hO') (D.e c)]
    exact h00
  have s0 : (D.srcPar c (M.theta p c)).toPlumbing.at' x = 0 := hF₀.par.trans (mul_eq_zero_of_left t0 _)
  have g0 : (gluePar p.1 c).at' x = 0 := by
    rw [congrFun (gluePar_eq (.of_mem hp) hO) c]; exact s0
  obtain ⟨⟨κ, k1, k2, k3⟩, ⟨κ', k1', k2', k3'⟩⟩ := hF₀.exists_coord hρ t0 hV hV0
  have m3 : ∀ᶠ z in 𝓝 (0 : ℂ), φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, (𝓕.S.G c).𝒟.pt x (κ z)⟩) =
      MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨D.e c, (𝓕'.S.G (D.e c)).𝒟.pt y z⟩ := k3.mono fun z hz => h1 _ _ hz
  have m3' : ∀ᶠ z in 𝓝 (0 : ℂ), φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, (𝓕.S.G c).𝒟.pt (partner x) (κ' z)⟩) =
      MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨D.e c, (𝓕'.S.G (D.e c)).𝒟.pt (partner y) z⟩ := k3'.mono fun z hz => h1 _ _ hz
  have z0 : ∀ x : nodalPts (Y c), (𝓕.S.G c).𝒟.pt x 0 = x.1 := fun x => General.SmallDiskStructure.pt_zero x
  have z0' : ∀ y : nodalPts (Y' (D.e c)), (𝓕'.S.G (D.e c)).𝒟.pt y 0 = y.1 := fun y => General.SmallDiskStructure.pt_zero y
  have q1 : φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, x.1⟩) = MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨D.e c, y.1⟩ :=
    (congrArg (fun q => φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, q⟩)) ((congrArg ((𝓕.S.G c).𝒟.pt x) k2).trans (z0 x))).symm.trans
      (m3.self_of_nhds.trans (congrArg (fun q => MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨D.e c, q⟩) (z0' y)))
  have q1' : φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, (partner x).1⟩) = MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨D.e c, (partner y).1⟩ :=
    (congrArg (fun q => φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, q⟩)) ((congrArg ((𝓕.S.G c).𝒟.pt (partner x)) k2').trans (z0 (partner x)))).symm.trans
      (m3'.self_of_nhds.trans (congrArg (fun q => MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨D.e c, q⟩) (z0' (partner y))))
  obtain ⟨l1, l1'⟩ := BuildingData.mem_core_of_nodes (𝒟 := 𝓕.𝔅.𝒟) (a := gluePar p.1) hJ.1 ((MultiPar.at_mk _ x).trans g0)
  obtain ⟨l2, l2'⟩ := BuildingData.mem_core_of_nodes (𝒟 := 𝓕'.𝔅.𝒟) (a := gluePar p'.1) hI.1 ((MultiPar.at_mk _ y).trans h00)
  have key : ∀ (x : nodalPts (Y c)) (y : nodalPts (Y' (D.e c))) (l : ℂ) (κ : ℂ → ℂ) (u w : E2), HasDerivAt κ l 0 → κ 0 = 0 →
      (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1) → (⟨D.e c, y.1⟩ : (NodedSurface.sigma Y').S) ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar p'.1) →
      (∀ᶠ z in 𝓝 (0 : ℂ), φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, (𝓕.S.G c).𝒟.pt x (κ z)⟩) =
        MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨D.e c, (𝓕'.S.G (D.e c)).𝒟.pt y z⟩) →
      φ.D (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, x.1⟩) (MultiDisks.D 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, x.1⟩ u) =
        MultiDisks.D 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨D.e c, y.1⟩ w →
      (Y c).areaMD ((𝓕.𝔅.𝒟 c).chart x) x.1 u = l * (Y' (D.e c)).areaMD ((𝓕'.𝔅.𝒟 (D.e c)).chart y) y.1 w := fun x y l κ u w a1 a2 a3 a4 a5 a6 => by
    have b1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun q : (Y c).S => MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, q⟩) x.1 :=
      mdifferentiableAt_sigma_iff.1 (MultiDisks.mdifferentiableAt_proj (𝓕.agrees_parO p) a3)
    have b2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun q : (Y' (D.e c)).S => MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨D.e c, q⟩) y.1 :=
      mdifferentiableAt_sigma_iff.1 (MultiDisks.mdifferentiableAt_proj (𝓕'.agrees_parO p') a4)
    rw [𝓕.discs c, 𝓕'.discs (D.e c)]
    exact areaMD_eq_mul (𝒟 := (𝓕.S.G c).𝒟) (𝒟' := (𝓕'.S.G (D.e c)).𝒟) b1 b2 (φ.φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (mfderiv_sigma (M := fun c => (Y c).S) (J₀ := 𝓘(ℝ, E2)) (J₁ := 𝓘(ℝ, E2)) _ c x.1) (mfderiv_sigma (M := fun c => (Y' c).S) (J₀ := 𝓘(ℝ, E2)) (J₁ := 𝓘(ℝ, E2)) _ (D.e c) y.1) rfl
      (MultiDisks.D_bijective (𝓕.agrees_parO p) a3).1 (φ.D_injective _) a1 a2 a5 a6
  exact ⟨g0, q1, q1', fun u w => key x y _ κ u w k1 k2 (MultiDisks.core_subset_dom l1) (MultiDisks.core_subset_dom l2) m3,
    fun u w => key (partner x) (partner y) _ κ' u w k1' k2' (MultiDisks.core_subset_dom l1') (MultiDisks.core_subset_dom l2') m3'⟩

/-- **The angle is determined by the isomorphism.** If an isomorphism `Φ : Ψ(p) → Ψ'(p')` of buildings is `φ_p` on the piece `c`, and `ϑ₁` corresponds to `ϑ(p)` at an interface pair with `r'_j = 0`,
then `ϑ'(p') = ϑ₁` modulo `ℤ`. -/
theorem exists_int_of_iso {p : (𝓕.PSp N hB) 0} (hp : p.1 ∈ glueDom hB) (hO : ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O) {p' : (𝓕'.PSp N' hB') 0} (hp' : p'.1 ∈ glueDom hB') (hO' : ∀ c, 𝓕'.famPar p' c ∈ (𝓕'.T.F c).O)
    (hpar : 𝓕'.parO p' = M.par p) {c : I} {y : nodalPts (Y' (D.e c))} {x : nodalPts (Y c)}
    {hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ} {hb' : (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_parO p') p'.1).IsBuilding 3 (δ.δ 0).δ}
    (Φ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb'⟩)
    (h1 : ∀ y q, (D.g c).inv (D.tau K' (p, M.x p) c) (M.tgtPr p c q) = (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) y →
      Φ.φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, y⟩) = MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨D.e c, q⟩)
    (hI : B'.IsIface ⟨D.e c, y.1⟩ ⟨D.e c, (partner y).1⟩) (hJ : B.IsIface ⟨c, x.1⟩ ⟨c, (partner x).1⟩) (h0 : p'.1.1 (ifaceIdx hB' ⟨(_, _), hI⟩) = 0) {ϑ₁ : ℝ}
    (hN : IsNeckAngle (𝓕'.S.G (D.e c)).𝒟 (𝓕.S.G c).𝒟 (D.psi c (M.theta p c)) y x ϑ₁ (ifPar hB ⟨(_, _), hJ⟩ p.1.2.2).2.2.2) :
    ∃ j : ℤ, (ifPar hB' ⟨(_, _), hI⟩ p'.1.2.2).2.2.2 = ϑ₁ + j := by
  obtain ⟨α, β₀, V, ρ, j, hρ, hV, hV0, hF₀, hϑ⟩ := hN
  have h00 : (gluePar p'.1 (D.e c)).at' y = 0 := (gluePar_at hp' (D.e c) y).trans (gluingConst_eq_zero_iff.2 ((glPar_iface_eq_zero_iff hp' ⟨(_, _), hI⟩).2 h0))
  obtain ⟨g0, q1, q1', d1, d2⟩ := M.surfIso_neck hp hO hp' hO' hpar Φ.φ h1 hI hJ h00 hρ hV hV0 hF₀
  obtain ⟨l1, l1'⟩ := BuildingData.mem_core_of_nodes (𝒟 := 𝓕.𝔅.𝒟) (a := gluePar p.1) hJ.1 ((MultiPar.at_mk _ x).trans g0)
  obtain ⟨w₀, w₀', -, -, hw⟩ := isAngle_angleOf 𝓕'.𝔅 p'.1.2.2 ⟨(_, _), hI⟩
  obtain ⟨w, w', hw0⟩ : ∃ w w', (w, w') ∈ angleOf δ 𝓕'.𝔅 hB' p'.1.2.2 ⟨D.e c, y.1⟩ ⟨D.e c, (partner y).1⟩ := ⟨_, _, hw.symm.subset ⟨1, 1, one_pos, one_pos, 0, rfl⟩⟩
  have hA : (MultiDisks.D 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨D.e c, y.1⟩ w, MultiDisks.D 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨D.e c, (partner y).1⟩ w') ∈
      (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_parO p') p'.1).angle (Φ.φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, x.1⟩))
        (Φ.φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, (partner x).1⟩)) :=
    ⟨_, _, hI, (MultiPar.at_mk _ y).trans h00, q1.symm, q1'.symm, ⟨(w, w'), hw0, rfl⟩⟩
  obtain ⟨_, ⟨z₁, z₂, a1, a2, a3, a4, ⟨⟨u, u'⟩, a5, rfl⟩⟩, a6⟩ := (Φ.angle _ _).subset hA
  obtain ⟨m1, m1'⟩ := BuildingData.mem_core_of_nodes (𝒟 := 𝓕.𝔅.𝒟) (a := gluePar p.1) a1.1 a2
  obtain rfl := MultiDisks.eq_of_proj_eq _ m1 (MultiDisks.core_subset_dom l1) a3
  obtain rfl := MultiDisks.eq_of_proj_eq _ m1' (MultiDisks.core_subset_dom l1') a4
  have e1 := d1 u w (congrArg Prod.fst a6)
  have e2 := d2 u' w' (congrArg Prod.snd a6)
  exact exists_int_of_angleOf hJ hI hϑ e1 e2 a5 hw0

/-- **The isomorphism `Ψ(p) → Ψ'(p')`**: if `p'` has the parameters `(r', ã', v')(p)`, the values `s'(p) ∗ (Id × Θ) ∘ newVal` and the angles which correspond, then `φ_p` is an isomorphism of the glued
buildings. The hypothesis on the floors holds for all `p` near `p₀` (`Heights.eventually_floor`). -/
theorem Heights.exists_buildingIso (T : M.Heights lam') (hβ : IsCutoff β) (hΘ : ∀ q, Θ (L.emb q) = L'.emb q) {p : (𝓕.PSp N hB) 0} (hpW : p ∈ T.W) (hp : p.1 ∈ glueDom hB)
    (hfl : ∀ c, ∀ y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p) c), ∀ q ∈ (𝓕'.S.G (D.e c)).𝒟.dom ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p, M.x p) c))),
      (D.g c).inv (D.tau K' (p, M.x p) c) (M.tgtPr p c q) = (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) y → floorIndex p.1.1 (B.floor ⟨c, y⟩) = floorIndex (M.newR lam' p) (B'.floor ⟨D.e c, q⟩))
    {p' : (𝓕'.PSp N' hB') 0} (hp' : p'.1 ∈ glueDom hB') (hO' : ∀ c, 𝓕'.famPar p' c ∈ (𝓕'.T.F c).O) (hr : p'.1.1 = M.newR lam' p) (hpar : 𝓕'.parO p' = M.par p)
    (hval : ∀ c q, (⟨D.e c, q⟩ : (NodedSurface.sigma Y').S) ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar p'.1) → (⟨D.e c, q⟩ : (NodedSurface.sigma Y').S) ∉ B'.punct →
      glueMap β' 𝓕'.𝔅 L' (𝓕'.agrees_parO p') p'.1 (MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨D.e c, q⟩) =
        tShift (gluedShift (M.newR lam' p) (flo hB' ⟨D.e c, q⟩)) ((M.newVal lam' p c q).1, Θ (M.newVal lam' p c q).2))
    (hv : ∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 ζ).2 ∈ range L.emb) (hang : M.AnglesMatch p p')
    (hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ) (hb' : (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_parO p') p'.1).IsBuilding 3 (δ.δ 0).δ) :
    ∃ Ψ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb'⟩, ∀ c y q,
      Ψ.φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, y⟩) = MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨D.e c, q⟩ ↔
        (D.g c).inv (D.tau K' (p, M.x p) c) (M.tgtPr p c q) = (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) y := by
  have hpU := T.sub hpW
  have hO := M.param p hpU
  obtain ⟨φ, h1, h2, h3⟩ := M.exists_surfIso hpU (.of_mem hp') hO' hpar
  have hd : ∀ c y, (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1) → y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p) c) := fun c y hy =>
    (mem_dom_iff_member (GlueReg.of_mem hp) hO).1 hy
  have hd' : ∀ c q, (⟨D.e c, q⟩ : (NodedSurface.sigma Y').S) ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar p'.1) →
      q ∈ (𝓕'.S.G (D.e c)).𝒟.dom ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p, M.x p) c))) := fun c q hq => by
    have := (mem_dom_iff_member (GlueReg.of_mem hp') hO').1 hq
    rw [hpar] at this
    have e : 𝓕'.T.plumb (M.par p) (D.e c) = (𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p, M.x p) c)) := congrArg ((𝓕'.T.F (D.e c)).c .exponential) (M.par_apply p c)
    rwa [e] at this
  -- the floors
  have hF : ∀ c y, (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1) → ∀ q, (⟨D.e c, q⟩ : (NodedSurface.sigma Y').S) ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar p'.1) →
      φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, y⟩) = MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p') ⟨D.e c, q⟩ →
      floorIndex (M.newR lam' p) (B'.floor ⟨D.e c, q⟩) = floorIndex p.1.1 (B.floor ⟨c, y⟩) := fun c y hy q hq h => (hfl c y (hd c y hy) q (hd' c q hq) ((h1 c y q).1 h)).symm
  -- the shifts
  let s : ℕ → ℝ := fun k => if h : ∃ j : Fin (B'.top + 1), floorIndex (M.newR lam' p) j = k then -M.lev lam' p (floorBottom (M.newR lam' p) h.choose) else 0
  have hs : ∀ j : Fin (B'.top + 1), s (floorIndex (M.newR lam' p) j) = -M.lev lam' p (floorBottom (M.newR lam' p) j) := fun j => by
    have h : ∃ i : Fin (B'.top + 1), floorIndex (M.newR lam' p) i = floorIndex (M.newR lam' p) j := ⟨j, rfl⟩
    rw [show s _ = _ from dif_pos h, floorBottom_congr h.choose_spec]
  have main := exists_iso_of_rel (𝓕.agrees_parO p) (𝓕'.agrees_parO p') (L := L) (L' := L') (β := β) (β' := β') (Θ := Θ) hp hp' φ (h3 .neg (by simp)) (h3 .mark (by simp)) (h3 .pos (by simp))
    (fun y hy y' hy' h => ?_) hΘ s (fun y hy y' hy' h hyp hyp' => ?_) hv ?_ hb hb'
  · obtain ⟨Ψ, hΨ⟩ := main
    exact ⟨Ψ, fun c y q => Iff.trans (by rw [hΨ]) (h1 c y q)⟩
  · obtain ⟨c, y⟩ := y
    obtain ⟨c', q⟩ := y'
    obtain rfl := h2 _ _ _ _ h
    rw [hr]; exact hF c y hy q hy' h
  · obtain ⟨c, y⟩ := y
    obtain ⟨c', q⟩ := y'
    obtain rfl := h2 _ _ _ _ h
    have h5 := hval c q hy' hyp'
    have h6 := T.newVal_shift hpW (fun l => hp.2 l) c q
    have h7 : M.oldVal p c q = glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, y⟩) :=
      (M.oldVal_eq hβ hpU (hd c y hy) ((h1 c y q).1 h)).trans (glueMap_proj 𝓕.𝔅 L (𝓕.agrees_parO p) hβ p.1 hy).symm
    rw [h7] at h6
    refine h5.trans ?_
    have h8 : (M.newVal lam' p c q).2 = _ := (Prod.ext_iff.1 h6).2
    refine Prod.ext ((congrArg Prod.fst h6).trans ?_) (congrArg Θ h8)
    rw [← hF c y hy q hy' h]
    exact congrArg (fun a : ℝ => (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, y⟩)).1 + a) (hs (flo hB' ⟨D.e c, q⟩)).symm
  · intro y₁ y₂ hI h0
    obtain ⟨c', y, rfl, rfl⟩ := mem_nodes_sigma.1 (show s(y₁, y₂) ∈ _ from hI.1)
    obtain ⟨c, rfl⟩ := D.e.surjective c'
    have h00 : (gluePar p'.1 (D.e c)).at' y = 0 := (MultiPar.at_mk _ y).symm.trans h0
    have h0' : gluingConst (glPar p'.1 s((⟨D.e c, y.1⟩ : (NodedSurface.sigma Y').S), ⟨D.e c, (partner y).1⟩)) = 0 := (gluePar_at hp' (D.e c) y).symm.trans h00
    obtain ⟨x, hJ, α, β₀, V, ρ, j, hρ, hV, hV0, hF₀, hϑ⟩ := hang c y hI ((glPar_iface_eq_zero_iff hp' ⟨(_, _), hI⟩).1 (gluingConst_eq_zero_iff.1 h0'))
    obtain ⟨g0, q1, q1', d1, d2⟩ := M.surfIso_neck hp hO hp' hO' hpar φ (fun y q h => (h1 c y q).2 h) hI hJ h00 hρ hV hV0 hF₀
    exact ⟨_, _, hJ, (MultiPar.at_mk _ x).trans g0, q1, q1', fun u u' w w' hu hu' => angleOf_iff hJ hI hϑ (d1 u w hu) (d2 u' w' hu')⟩

end MovedPoints

end BuildingFamily

end SFT
