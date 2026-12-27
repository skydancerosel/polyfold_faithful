import SFT.Orientation.VariationsPar

/-!
# The variation of the domain at the glued building

Sources: J. Fish, H. Hofer, *Lectures on Polyfold Theory and Symplectic Field Theory*, arXiv 1808.07147, Lecture 10 and Section 18.3; H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 2.1 and Theorem 2.19.

Let `p₀` be a parameter of the chart at a building `Ψ` such that all its nodes are glued, and let `Ψ'` be the glued building, with its own chart. The transition takes `p` to the parameter `M.par p` of the domain at `Ψ'`.

* `MovedPoints.x_eq_of_eqn`, **`MovedPoints.x_eq_of_sat`**: if the constraints of `Ψ'` are of the first kind and the map of `p` satisfies them at the points `y_z` off the necks, then the moved points `x(p)` are the points `y_z`.
* **`hasFDerivWithinAt_par`**: along these `p` the parameter of the deformation at `Ψ'` has the derivative `g'(D ṗ)`, with `D` the derivative of the coordinates `(z, e)` of the domain (`hasFDerivAt_famLog`). So it depends only on `v̇`, on `ṙ` and on the differences of the constants of the two floors at the interface.
* **`par_mk_variation`**: the variation at `Ψ'` which belongs to it has the class `χ_*[D ṗ]`, `χ` the isomorphism of the glued surface with the domain of `Ψ'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure FrozenBase LocalFamily Polyfold
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT.BuildingFamily

open SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}
  {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F₀'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0}
  {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} {D : MoveData S} {A' : Anchors B'} {ℛ' : RN N' → RN N'} {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} {hP : ↑K'.pts ⊆ P'}
  [∀ c, Fintype (markedPieces B' P' c).marks] (M : MovedPoints D K' hP)

/-! ## 1. The points do not move -/

/-- If the points `y_z` satisfy the equations of the constraints for `p`, they are the points `x(p)`. -/
theorem MovedPoints.x_eq_of_eqn {p : (𝓕.PSp N hB) 0} (hp : p ∈ M.U) (h : D.fn K' hP (p, D.xi0 K' hP) = 0) : M.x p = D.xi0 K' hP :=
  ((M.zero_iff p hp _ (by rw [← M.start]; exact M.mem_V _ M.mem_U)).1 h).symm

/-- The value of the glued map at a point off the discs. -/
theorem gval_core (hβ : IsCutoff β) {p : (𝓕.PSp N hB) 0} {c : I} {y : (Y c).S} (hy : y ∉ (𝓕.S.G c).𝒟.union) (hp : (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∉ B.punct) :
    𝓕.gval L β p c ((𝓕.S.G c).𝒟.proj _ y) = tShift (gluedShift p.1.1 (flo hB ⟨c, y⟩)) (mapOf δ 𝓕.𝔅 L hB p.1.2.2 ⟨c, y⟩) := by
  refine (vecGlue_core hβ fun x _ hx => hy (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)).trans ?_
  exact shiftedMap_apply 𝓕.𝔅 L p.1 hp

/-- **The points `x(p)` are the points `y_z`**, if the constraints are of the first kind and the values of the map of the building at `y_z` satisfy them. The gluing changes the `ℝ`-component only. -/
theorem MovedPoints.x_eq_of_sat (hβ : IsCutoff β) {p : (𝓕.PSp N hB) 0} (hp : p ∈ M.U) (hlev : ∀ z : K'.pts, (K'.type z.1).lev = none) (hy : ∀ z : K'.pts, D.yz K' hP z ∉ (𝓕.S.G _).𝒟.union)
    (hs : ∀ z : K'.pts, (K'.type z.1).C.pr ((K'.type z.1).C.ψ (Θ (mapOf δ 𝓕.𝔅 L hB p.1.2.2 ⟨_, D.yz K' hP z⟩).2)) = 0) : M.x p = D.xi0 K' hP := by
  have hV : D.xi0 K' hP ∈ M.V := by rw [← M.start]; exact M.mem_V _ M.mem_U
  refine M.x_eq_of_eqn hp (funext fun z => ?_)
  have h1 := M.src p hp _ hV z
  have h2 := M.off p hp _ hV z
  rw [D.pt_xi0 K' hP z] at h1 h2
  have h3 := gval_core (L := L) hβ (p := p) (hy z) fun h => h2 (Or.inl h)
  have h4 : 𝓕.gval L β p _ ((𝓕.S.G _).𝒟.proj (𝓕.T.plumb (𝓕.parO p) _) (D.pt K' hP (D.xi0 K' hP) z)) = _ := (congrArg (fun y => 𝓕.gval L β p _ ((𝓕.S.G _).𝒟.proj (𝓕.T.plumb (𝓕.parO p) _) y)) (D.pt_xi0 K' hP z)).trans h3
  refine ((K'.type z.1).sat_iff_eqn (w := (_, _)) (by rw [h4]; rw [h3] at h1; exact h1)).1 ⟨by rw [h4]; rw [h3] at h1; exact h1, ?_, ?_⟩
  · rw [h4]; exact hs z
  · rw [ConstraintType.dev, hlev z]; rfl

/-! ## 2. The parameter of the glued building -/

/-- **Near `p₀` the domain of `p` is `neckPar` of the coordinates `(z, e)`**, if all nodes are glued at `p₀`. -/
theorem eventually_parO (hp : p₀.1 ∈ glueOpen hB) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hn : ∀ c e, (𝓕.famPar p₀ c).1 e ≠ 0) (c : I) :
    ∀ᶠ p in 𝓝 p₀, 𝓕.parO p c = neckO (𝓕.parO p₀ c) (famLog 𝓕 p₀ p c) := by
  have e0 : (𝓕.parO p₀ c).1 = 𝓕.famPar p₀ c := optO_val _ (hO c)
  have h1 : ContinuousAt (fun p => 𝓕.famPar p c) p₀ := 𝓕.continuousAt_famPar hp c
  have h2 : ContinuousAt (fun p => famLog 𝓕 p₀ p c) p₀ := ContinuousAt.comp (g := parLog (𝓕.parO p₀ c)) (by rw [← e0]; exact (contDiffAt_parLog _).continuousAt) h1
  have h3 : famLog 𝓕 p₀ p₀ c = 0 := by rw [famLog, ← e0]; exact parLog_self _
  have h4 := eventually_eq_neckPar (𝓕.parO p₀ c)
  rw [e0] at h4
  have h5 := eventually_neckO (𝓕.parO p₀ c)
  rw [← h3] at h5
  filter_upwards [h1.eventually h4, h2.eventually h5, 𝓕.eventually_famPar_mem_of_mem hp hO] with p a1 a2 a3
  refine Subtype.ext ((optO_val _ (a3 c)).trans ((a1 fun e he => absurd ?_ (hn c e)).trans a2.symm))
  exact he

variable (D) in
/-- The parameter of the deformation at `Ψ'` as a function of the coordinates `(z, e)`, with the points `y_i`. -/
def parFun (c : I) (w : (𝓕.T.F c).Npar (𝓕.parO p₀ c) × (𝓕.T.F c).𝔡.E) : (𝓕'.T.F (D.e c)).𝔡.E := ((D.g c).μ (neckT (𝓕.parO p₀ c) (D.y c) w)).1.2

theorem contDiffAt_parFun (c : I) : ContDiffAt ℝ ∞ (parFun D c) 0 := by
  have ev : IsSmoothGermAt .exponential (markLabel (markedPieces B' P' (D.e c))) (𝓕'.T.F (D.e c)) (D.g c).μ (D.g c).φ (neckT (𝓕.parO p₀ c) (D.y c) 0) := by rw [neckT_zero]; exact (D.g c).smooth.self_of_nhds
  exact contDiffAt_snd.comp _ (ev.smooth _ (neckT (𝓕.parO p₀ c) (D.y c)) 0 rfl smoothInto_neckT).1

/-- **The parameter at `Ψ'` along the `p` whose points do not move.** -/
theorem eventually_par_eq (hp : p₀.1 ∈ glueOpen hB) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hn : ∀ c e, (𝓕.famPar p₀ c).1 e ≠ 0) (c : I) :
    ∀ᶠ p in 𝓝 p₀, M.x p = D.xi0 K' hP → M.par p (D.e c) = (D.g c).μ (neckT (𝓕.parO p₀ c) (D.y c) (famLog 𝓕 p₀ p c)) := by
  filter_upwards [eventually_parO hp hO hn c] with p h hx
  rw [M.par_apply, hx]
  refine congrArg (D.g c).μ ?_
  refine (congrArg (ptTau (𝓕.T.F c) (D.y c)) (congrArg (Prod.mk (𝓕.famPar p c)) (D.xiOf_xi0 K' hP c))).trans ?_
  change ptPar (𝓕.T.F c) (𝓕.parO p c) (ptOf (D.y c) (ptZero (D.y c))) = _
  rw [ptOf_zero, h, neckT]

/-- **The derivative of the parameter of the deformation at `Ψ'`** along the `p` whose points do not move: it is a linear function of the derivative of the coordinates `(z, e)` of the domain. -/
theorem hasFDerivWithinAt_par (hp : p₀.1 ∈ glueOpen hB) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hn : ∀ c e, (𝓕.famPar p₀ c).1 e ≠ 0) (c : I)
    {D₁ : (𝓕.PSp N hB) 0 →L[ℝ] (𝓕.T.F c).Npar (𝓕.parO p₀ c) × (𝓕.T.F c).𝔡.E} (hD : HasFDerivAt (fun p => famLog 𝓕 p₀ p c) D₁ p₀) :
    HasFDerivWithinAt (fun p => (M.par p (D.e c)).1.2) ((fderiv ℝ (parFun D c) 0).comp D₁) {p | M.x p = D.xi0 K' hP} p₀ := by
  have e0 : (𝓕.parO p₀ c).1 = 𝓕.famPar p₀ c := optO_val _ (hO c)
  have h3 : famLog 𝓕 p₀ p₀ c = 0 := by rw [famLog, ← e0]; exact parLog_self _
  have h1 : HasFDerivAt (parFun D c) (fderiv ℝ (parFun D c) 0) (famLog 𝓕 p₀ p₀ c) := by rw [h3]; exact ((contDiffAt_parFun c).differentiableAt (by simp)).hasFDerivAt
  have h2 := (h1.comp p₀ hD).hasFDerivWithinAt (s := {p | M.x p = D.xi0 K' hP})
  have h4 := eventually_par_eq M hp hO hn c
  refine h2.congr_of_eventuallyEq ?_ (congrArg (fun o : (𝓕'.T.F (D.e c)).O => o.1.2) (h4.self_of_nhds M.start))
  filter_upwards [nhdsWithin_le_nhds h4, self_mem_nhdsWithin] with p a1 a2
  exact congrArg (fun o : (𝓕'.T.F (D.e c)).O => o.1.2) (a1 a2)

/-! ## 3. The classes -/

/-- **The variation at the glued building.** Let the domain of `Ψ'` have no nodes on the piece `D.e c`. The variation at `Ψ'` given by `fderiv (parFun D c) 0 w` has the class `χ_*[w]`, where `w = (ż, ė)` is a variation of the glued surface. With `hasFDerivWithinAt_par` this holds for the derivative of the parameter at `Ψ'`, `w = D₁ ṗ`. -/
theorem par_mk_variation (c : I) [IsEmpty (markedPieces B' P' (D.e c)).X.nodes] (hy : ∀ i x, D.y c i ∉ (𝓕.T.F c).𝒟.cdisk x 1) {Z : Set ((𝓕.T.F c).surf .exponential (𝓕.parO p₀ c)).X.S}
    (hZ : Z = (D.χ c).φ ⁻¹' ((𝓕'.T.F (D.e c)).surf .exponential (𝓕'.parO p₀' (D.e c))).Z) (hZ' : MapsTo (D.χ c).φ.symm ((𝓕'.T.F (D.e c)).surf .exponential (𝓕'.parO p₀' (D.e c))).Z Z)
    (w : (𝓕.T.F c).Npar (𝓕.parO p₀ c) × (𝓕.T.F c).𝔡.E) :
    H1.mk _ ((𝓕'.T.F (D.e c)).surf .exponential (𝓕'.parO p₀' (D.e c))).Z ((neckVar (𝓕'.parO p₀' (D.e c)) (𝓕'.T.isUniformizing (D.e c))).A (0, fderiv ℝ (parFun D c) 0 w)) =
      H1.map (D.χ c).holo hZ' (H1.mk _ Z ((neckVar (𝓕.parO p₀ c) (𝓕.T.isUniformizing c)).A w)) := by
  have h1 := neckAlong_of_isEmpty (o₀ := 𝓕.parO p₀ c) (D.g c)
  have h2 := germ_mk_variation (D.g c) (𝓕.T.isUniformizing c) (𝓕'.T.isUniformizing (D.e c)) (D.start c) hy h1 hZ hZ' w
  have h3 : HasFDerivAt (fun w => ((0 : (𝓕'.T.F (D.e c)).Npar (𝓕'.parO p₀' (D.e c))), parFun D c w - (𝓕'.parO p₀' (D.e c)).1.2)) ((0 : _ →L[ℝ] _).prod (fderiv ℝ (parFun D c) 0)) 0 :=
    (hasFDerivAt_const _ _).prodMk (((contDiffAt_parFun c).differentiableAt (by simp)).hasFDerivAt.sub_const _)
  have h4 := congrArg (fun T : _ →L[ℝ] _ => T w) h3.fderiv
  refine Eq.trans (congrArg (fun v => H1.mk _ _ ((neckVar (𝓕'.parO p₀' (D.e c)) (𝓕'.T.isUniformizing (D.e c))).A v)) h4.symm) h2

end SFT.BuildingFamily
