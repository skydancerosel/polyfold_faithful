import SFT.Orientation.ChangeLift
import SFT.Orientation.FloorPull
import SFT.Orientation.CentreFamily
import SFT.Building.FilledFredholmCentre
import SFT.Filler.SectionTangent
import GWMemoir.General.OrientationTransitionDerivative

/-!
# The derivative of the transition maps between buildings with one floor and no nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179 (2017), Theorem 3.13 and Appendix 5.11 ((5.63)–(5.65)); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

Let `f` be the transition from the centre of a chart `X` to the centre of a chart `X'` over an isomorphism `Φ₀`; let the centres have one floor and no nodal points, and let `e : S → S'` be `Φ₀` read on the surfaces. Let `p_t` be a curve of parameters with
`p_0` the centre and the derivative `(w, v)`, and let `f (p_t)` have the derivative `(w', v')`. Then there are a smooth vector field `η` on `S`, zero at the punctures and the marked points, and a number `r` such that

  `∂̄ η = ½ i (A_v - e^* A'_{v'})`,   `ξ' (e (y)) = DΘ (ξ (y) + T(a, u) η (y)) + r ∂_a`,

`A_v` the derivative of the complex structure in the direction `v`, `ξ`, `ξ'` the derivatives of the maps in the directions `w`, `w'`, and `Θ` the change of the ambient space. Here `η = d/dt θ_t (e (y))`, for the isomorphisms `θ_t` from the surface of `f (p_t)` to the one of `p_t`.

* `isDbar_of_variation`: the equation for `∂̄ η`, for two families of complex structures.
* `hasDerivAt_move`: the derivative of `t ↦ F_t (g_t)`.
* **`Change.exists_velocity`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-! ## 1. The equation for `∂̄ η` -/

section Variation

variable {X Y : NodalSurface 0} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S Y.S ∞} {b : ℝ → X.S → Y.S} {θ : ℝ → W} {θd : W}
  {j : V → AlmostComplexStructure E2 X.S} {j' : V' → AlmostComplexStructure E2 Y.S} {v : ℝ → V} {v' : ℝ → V'} {vd : V} {vd' : V'}

/-- The velocity of `b_t`, as a vector field on the target. -/
def pushVel (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S Y.S ∞) (b : ℝ → X.S → Y.S) (y : Y.S) : E2 := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => b t (g.symm y)) 0 (1 : ℝ)

theorem pullV_velocity {k : AlmostComplexStructure E2 X.S} {k' : AlmostComplexStructure E2 Y.S} (h : IsHolDiffeo g k k') : (HolEmb.ofDiffeo h.symm).pullV (velocity g b) = pushVel g b := funext fun y => by
  change GWMemoir.General.dg g (g.symm y) (GWMemoir.General.dg g.symm (g (g.symm y)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => b t (g.symm y)) 0 (1 : ℝ))) = _
  exact (congrArg (fun z => GWMemoir.General.dg g (g.symm y) (GWMemoir.General.dg g.symm z _)) (g.apply_symm_apply y)).trans (dg_dg_symm g y _)

/-- **The equation for the velocity**: let `b_t : (S, j(v(t))) → (S', j'(v'(t)))` be a family of holomorphic maps with `b_0 = g`, and `A`, `A'` the derivatives of the complex structures. Then `∂̄ η = ½ i (A' - g_* A)`. -/
theorem isDbar_of_variation (h : SmoothJ j (v 0)) (h' : SmoothJ j' (v' 0)) (hv : HasDerivAt v vd 0) (hv' : HasDerivAt v' vd' 0) {k : AlmostComplexStructure E2 X.S} {k' : AlmostComplexStructure E2 Y.S} (hk : j (v 0) = k) (hk' : j' (v' 0) = k')
    (hg : IsHolDiffeo g k k') (hb : IsSmoothPath θ b) (hθ : HasDerivAt θ θd 0) (h0 : ∀ y, b 0 y = g y)
    (hhol : ∀ y, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (b t) y : E2 →L[ℝ] E2) ((j (v t)).J y w) = (j' (v' t)).J (b t y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (b t) y : E2 →L[ℝ] E2) w))
    (A : Omega01 k) (A' : Omega01 k') (hA : ∀ x, A.val x = fderiv ℝ (fun w => (j w).J x) (v 0) vd) (hA' : ∀ x, A'.val x = fderiv ℝ (fun w => (j' w).J x) (v' 0) vd') :
    SmoothVectorField (pushVel g b) ∧ IsDbar k' (pushVel g b) ((Complex.I / 2) • (A' - (HolEmb.ofDiffeo hg.symm).pullΩ A)).val := by
  subst hk hk'
  have h1 : SmoothVectorField (velocity g b) := smoothVectorField_velocity hb hθ h0
  obtain ⟨B, hB⟩ := exists_isDbar (j (v 0)) h1
  have h2 := KSfield_variation h h' hv hv' hg hb hθ h0 hhol hB
  have e1 : KSfield j h vd = A := Omega01.ext fun x w => by rw [hA]; rfl
  have e2 : KSfield j' h' vd' = A' := Omega01.ext fun x w => by rw [hA']; rfl
  rw [e1, e2, HolEmb.push_eq_pull] at h2
  have e3 : (Complex.I / 2) • (A' - (HolEmb.ofDiffeo hg.symm).pullΩ A) = (HolEmb.ofDiffeo hg.symm).pullΩ B := by
    rw [h2, map_sub, map_smul, sub_sub_cancel_left, smul_neg, smul_smul, ← neg_smul]
    have : -(Complex.I / 2 * (2 * Complex.I)) = 1 := by linear_combination -Complex.I_mul_I
    rw [this, one_smul]
  rw [e3, ← pullV_velocity hg]
  exact ⟨((HolEmb.ofDiffeo hg.symm).pullV_mem (Z := ∅) (Z' := ∅) (mapsTo_empty _ _) ⟨h1, fun _ h => h.elim⟩).1, (HolEmb.ofDiffeo hg.symm).isDbar_pull h1 hB⟩

end Variation

/-! ## 2. The derivative of `F_t (g_t)` -/

/-- **The derivative of `t ↦ F_t (g_t)`** for a map `F` which is differentiable in both variables. -/
theorem hasDerivAt_move {Y : NodedSurface} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℝ × Y.S → V} {g : ℝ → Y.S} {x : Y.S} (hF : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, V) F (0, x)) (hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) g 0) (h0 : g 0 = x)
    {d : V} (hd : HasDerivAt (fun t => F (t, x)) d 0) : HasDerivAt (fun t => F (t, g t)) (d + Y.d (fun y => F (0, y)) x (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) g 0 (1 : ℝ))) 0 := by
  subst h0
  let L : ℝ × E2 →L[ℝ] V := mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, V) F (0, g 0)
  have hL : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, V) F (0, g 0) L := hF.hasMFDerivAt
  let G : ℝ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) g 0
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun t => F (t, g t)) 0 (L.comp ((ContinuousLinearMap.id ℝ ℝ).prod G)) :=
    HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) (0 : ℝ) hL ((hasMFDerivAt_id (0 : ℝ)).prodMk hg.hasMFDerivAt)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun t => F (t, g 0)) 0 (L.comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E2))) :=
    HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) (f := fun t : ℝ => (t, g 0)) (0 : ℝ) hL ((hasMFDerivAt_id (0 : ℝ)).prodMk (hasMFDerivAt_const _ _))
  have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, V) (fun y => F (0, y)) (g 0) (L.comp ((0 : E2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E2))) :=
    HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) (f := fun y : Y.S => ((0 : ℝ), y)) (g 0) hL ((hasMFDerivAt_const _ _).prodMk (hasMFDerivAt_id (g 0)))
  have h2' : HasFDerivAt (fun t => F (t, g 0)) (L.comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E2)) : ℝ →L[ℝ] V) 0 := h2.hasFDerivAt
  have h1' : HasFDerivAt (fun t => F (t, g t)) (L.comp ((ContinuousLinearMap.id ℝ ℝ).prod G) : ℝ →L[ℝ] V) 0 := h1.hasFDerivAt
  have e2 : d = L (1, 0) := hd.unique h2'.hasDerivAt
  have e3 : Y.d (fun y => F (0, y)) (g 0) (G 1) = L (0, G 1) := congrArg (fun T : E2 →L[ℝ] V => T (G 1)) h3.mfderiv
  have e4 : d + Y.d (fun y => F (0, y)) (g 0) (G 1) = L (1, G 1) := by
    rw [e2, e3, ← map_add]; simp
  change HasDerivAt _ (d + Y.d (fun y => F (0, y)) (g 0) (G 1)) 0
  rw [e4]
  exact h1'.hasDerivAt

end SFT

namespace SFT.ChartData

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {X : ChartData δ}

/-! ## 3. The derivative of the complex structure and of the parameters -/

theorem left_of_mem {p : X.Sp 0} (hp : p ∈ X.O) : Left X p := ⟨r_nonneg hp, (mem_O_iff.1 hp).1.2.2.2.1⟩

/-- The variations of the domain are the derivatives of the complex structure of the whole surface. -/
theorem domainVar_val_strJ (hs : SmoothJ X.strJ 0) (v : X.𝓕.DefPar) (x : X.Srf.S) : (X.𝓕.domainVar.A v).val x = fderiv ℝ (fun w : X.VS => (X.strJ w).J x) 0 v := by
  classical
  rw [BuildingFamily.domainVar_val]
  have h1 : DifferentiableAt ℝ (fun w : X.VS => (X.strJ w).J x) 0 := (SmoothFamilyAt.contDiffAt hs x).differentiableAt (by simp)
  let i : (X.𝓕.S.G x.1).𝔡.E →L[ℝ] X.VS := ContinuousLinearMap.single ℝ (fun c => (X.𝓕.S.G c).𝔡.E) x.1
  let π : X.VS →L[ℝ] (X.𝓕.S.G x.1).𝔡.E := ContinuousLinearMap.proj (R := ℝ) (φ := fun c => (X.𝓕.S.G c).𝔡.E) x.1
  have e1 : (fun w => ((X.𝓕.S.G x.1).𝔡.j w).J x.2) = fun w => (X.strJ (i w)).J x := funext fun w => by
    have : i w x.1 = w := Pi.single_eq_same (M := fun c => (X.𝓕.S.G c).𝔡.E) x.1 w
    change _ = ((X.𝓕.S.G x.1).𝔡.j (i w x.1)).J x.2
    rw [this]
  have h2 : DifferentiableAt ℝ (fun w => ((X.𝓕.S.G x.1).𝔡.j w).J x.2) 0 := by
    rw [e1]; exact DifferentiableAt.comp (0 : (X.𝓕.S.G x.1).𝔡.E) (g := fun w : X.VS => (X.strJ w).J x) (by rw [map_zero]; exact h1) i.differentiableAt
  have h3 : HasFDerivAt (fun w : X.VS => (X.strJ w).J x) ((fderiv ℝ (fun w => ((X.𝓕.S.G x.1).𝔡.j w).J x.2) 0).comp π) 0 := HasFDerivAt.comp (0 : X.VS) (g := fun w => ((X.𝓕.S.G x.1).𝔡.j w).J x.2) (f := fun w : X.VS => π w) (by rw [map_zero]; exact h2.hasFDerivAt) π.hasFDerivAt
  rw [h3.fderiv]; rfl

end SFT.ChartData

namespace SFT.Perturbation.Change

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData Filler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

attribute [local instance] marksFintype fintypeFreeX

variable {X X' : ChartData δ} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued X'.center X'.center_mem)} (C : Change X X' X'.center_mem Φ₀)
  (hN : (NodedSurface.sigma X.Y).nodalPts = ∅) (hN' : (NodedSurface.sigma X'.Y).nodalPts = ∅)

include hN in
/-- **The parameters of the transition are differentiable** along a curve. -/
theorem exists_hasDerivAt_parAt {q : ℝ → X.Sp 1} {q' : X.Sp 1} (h0 : X.Sp.toBase 1 (q 0) = X.center) (hq : HasDerivAt q q' 0) : ∃ b' : C.Par, HasDerivAt (fun t => C.parAt (X.Sp.toBase 1 (q t))) b' 0 := by
  have h1 : DifferentiableAt ℝ (fun p : X.Sp 1 => C.M.x (X.Sp.toBase 1 p)) (q 0) :=
    ((C.M.contDiffOn 1).contDiffAt ((C.M.isOpen_U.preimage (X.Sp.toBase 1).continuous).mem_nhds (by change X.Sp.toBase 1 (q 0) ∈ C.M.U; rw [h0]; exact C.M.mem_U))).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun t => X.𝓕.famPar (X.Sp.toBase 1 (q t))) 0 := by
    refine differentiableAt_pi.2 fun c => ?_
    refine DifferentiableAt.prodMk (differentiableAt_pi.2 fun e => ?_) ?_
    · obtain ⟨y, -⟩ := exists_nodeOf e
      exact absurd (mem_nodalPts_sigma.2 y.2 : (⟨c, y.1⟩ : (NodedSurface.sigma X.Y).S) ∈ (NodedSurface.sigma X.Y).nodalPts) (by rw [hN]; exact notMem_empty _)
    · let L : X.Sp 0 →L[ℝ] (X.𝓕.S.G c).𝔡.E := (ContinuousLinearMap.proj (R := ℝ) (φ := fun c => (X.𝓕.S.G c).𝔡.E) c).comp (ContinuousLinearMap.snd ℝ _ X.𝓕.DefPar)
      exact ((L.comp (X.Sp.toBase 1)).differentiableAt (x := q 0)).comp (0 : ℝ) hq.differentiableAt
  exact ⟨_, (h2.prodMk (h1.comp (0 : ℝ) hq.differentiableAt)).hasDerivAt⟩

/-- The maps `(t, y) ↦ ũ_t (y)` along a curve. -/
theorem mdifferentiableAt_uOf {q : ℝ → X.Sp 1} {q' : X.Sp 1} (hq : HasDerivAt q q' 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × RN X.N) (fun z : ℝ × (NodedSurface.sigma X.Y).S => uOf (X.Sp.toBase 1 (q z.1)) z.2) (0, y) := by
  let L : X.Sp 1 →L[ℝ] (ZSp δ X.hB X.N) 1 := (ContinuousLinearMap.snd ℝ (FloorNode X.B → ℂ) ((ZSp δ X.hB X.N) 1)) ∘L (ContinuousLinearMap.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (ZSp δ X.hB X.N) 1)) ∘L (ContinuousLinearMap.fst ℝ _ X.𝓕.DefPar)
  have h1 := (contMDiffAt_mapOf (𝔅 := X.𝓕.𝔅) (L := X.L) (hB := X.hB) 1 (v₀ := L (q 0)) hy).mdifferentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun t => L (q t)) 0 := L.differentiableAt.comp (0 : ℝ) hq.differentiableAt
  exact MDifferentiableAt.comp (I' := 𝓘(ℝ, (ZSp δ X.hB X.N) 1).prod 𝓘(ℝ, E2)) (0, y) (f := fun z : ℝ × (NodedSurface.sigma X.Y).S => (L (q z.1), z.2)) h1
    ((MDifferentiableAt.comp (I' := 𝓘(ℝ, ℝ)) (0, y) h2.mdifferentiableAt mdifferentiableAt_fst).prodMk mdifferentiableAt_snd)

/-- The derivative of `t ↦ ũ_t (y)`. -/
theorem hasDerivAt_uOf {p : ℝ → X.Sp 0} {p' : X.Sp 0} (h0 : p 0 = X.center) (hp : HasDerivAt p p' 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ X.B.punct) : HasDerivAt (fun t => uOf (p t) y) (derMap X.𝓕.𝔅 X.L X.v₀ y p'.1.2.2) 0 := by
  let L : X.Sp 0 →L[ℝ] (ZSp δ X.hB X.N) 0 := (ContinuousLinearMap.snd ℝ (FloorNode X.B → ℂ) ((ZSp δ X.hB X.N) 0)) ∘L (ContinuousLinearMap.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (ZSp δ X.hB X.N) 0)) ∘L (ContinuousLinearMap.fst ℝ _ X.𝓕.DefPar)
  have h1 := hasFDerivAt_mapOf (𝔅 := X.𝓕.𝔅) (L := X.L) X.v₀ hy
  exact h1.comp_hasDerivAt_of_eq (0 : ℝ) (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp) (by rw [h0]; rfl)

/-! ## 4. The derivative of the transition -/

/-- Finitely many points off the punctures and the nodal points have a common compact neighbourhood of this kind. -/
theorem exists_core_near {F : Set (NodedSurface.sigma X'.Y).S} (hF : F.Finite) {θ : C.Par → (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma X.Y).S} {V : Set C.Par} (hV : IsOpen V) (hb : C.b₀ ∈ V)
    (hθ : ∀ x ∈ F, ContinuousAt (fun b => θ b x) C.b₀) (hoff : ∀ x ∈ F, θ C.b₀ x ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) :
    ∃ (V' : Set C.Par) (K₀ : Set (NodedSurface.sigma X.Y).S), IsOpen V' ∧ C.b₀ ∈ V' ∧ V' ⊆ V ∧ Core X K₀ ∧ ∀ b ∈ V', ∀ x ∈ F, θ b x ∈ K₀ := by
  have hG : IsOpen (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts)ᶜ := (X.hB.finite_punct.isClosed.union (NodedSurface.sigma X.Y).finite_nodalPts.isClosed).isOpen_compl
  obtain ⟨K₀, k1, k2, k3⟩ := exists_compact_between (hF.image (θ C.b₀)).isCompact hG (by rintro _ ⟨x, hx, rfl⟩; exact hoff x hx)
  have h1 : ∀ᶠ b in 𝓝 C.b₀, ∀ x ∈ F, θ b x ∈ K₀ := (Set.Finite.eventually_all hF).2 fun x hx => (hθ x hx).eventually (mem_interior_iff_mem_nhds.1 (k2 ⟨x, hx, rfl⟩))
  obtain ⟨V', v1, v2, v3⟩ := _root_.mem_nhds_iff.1 (h1.and (hV.mem_nhds hb))
  exact ⟨V', K₀, v2, v3, fun b hb => (v1 hb).2, ⟨k1, k3⟩, fun b hb => (v1 hb).1⟩

include hN hN' in
/-- **The derivative of the transition at the centre.** -/
theorem exists_velocity (hT : X.B.top = 0) (hT' : X'.B.top = 0) (D : X.FormData) (D' : X'.FormData) {q : ℝ → X.Sp 1} {q' : X.Sp 1} (h0 : X.Sp.toBase 1 (q 0) = X.center) (hq : HasDerivAt q q' 0) (hm : ∀ᶠ t in 𝓝 (0 : ℝ), X.Sp.toBase 1 (q t) ∈ X.O)
    {w' : X'.Sp 0} (hf : HasDerivAt (fun t => C.f (X.Sp.toBase 1 (q t))) w' 0) :
    ∃ (r : ℝ) (η : X.Srf.S → E2), SmoothVectorField η ∧ (∀ x ∈ X.B.special, η x = 0) ∧
      IsDbar X.Srf.j η ((Complex.I / 2) • (X.𝓕.domainVar.A (X.Sp.toBase 1 q').2 - (isoHol (isoAt Φ₀).φ).pullΩ (X'.𝓕.domainVar.A w'.2))).val ∧
      ∀ y ∉ X.B.punct, derMap X'.𝓕.𝔅 X'.L X'.v₀ ((isoAt Φ₀).φ.φ y) w'.1.2.2 =
        ((derMap X.𝓕.𝔅 X.L X.v₀ y (X.Sp.toBase 1 q').1.2.2 + X.Srf.d (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀) y (η y)).1 + r,
          fderiv ℝ C.Θ (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2 (derMap X.𝓕.𝔅 X.L X.v₀ y (X.Sp.toBase 1 q').1.2.2 + X.Srf.d (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀) y (η y)).2) := by
  classical
  obtain ⟨θ, V, hV, hb, hθ⟩ := C.exists_lift hN'
  let p : ℝ → X.Sp 0 := fun t => X.Sp.toBase 1 (q t)
  have hp : HasDerivAt p (X.Sp.toBase 1 q') 0 := (X.Sp.toBase 1).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hq
  have hp0 : p 0 = X.center := h0
  have hpt : Tendsto p (𝓝 0) (𝓝 X.center) := hp0 ▸ hp.continuousAt.tendsto
  have hL : ∀ᶠ t in 𝓝 (0 : ℝ), Left X (p t) := hm.mono fun t ht => left_of_mem ht
  obtain ⟨b', hb'⟩ := C.exists_hasDerivAt_parAt hN h0 hq
  let B : ℝ → C.Par := fun t => C.parAt (p t)
  have hB' : HasDerivAt B b' 0 := hb'
  have hB0 : B 0 = C.b₀ := by change C.parAt (p 0) = _; rw [hp0]; exact C.parAt_center
  let e := (isoAt Φ₀).φ
  let g := e.φ.symm
  have hne : Nonempty (NodedSurface.sigma X.Y).S := ⟨(X.A.nonempty 0).choose⟩
  have hne' : Nonempty (NodedSurface.sigma X'.Y).S := ⟨(X'.A.nonempty 0).choose⟩
  let bt : ℝ → (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma X.Y).S := fun t => θ (B t)
  have hbt0 : ∀ x, bt 0 x = g x := fun x => by
    change θ (B 0) x = _; rw [hB0]; exact C.lift_centre_eq hN' (hθ _ hb x).2
  -- the velocity
  have hm' : ∀ᶠ t in 𝓝 (0 : ℝ), C.f (p t) ∈ X'.O := by
    filter_upwards [hpt.eventually C.eventually_iso, hm] with t h1 h2 using (h1 h2).2.2.choose
  let s₂ : X.Sp 0 →L[ℝ] X.VS := ContinuousLinearMap.snd ℝ _ X.𝓕.DefPar
  let s₂' : X'.Sp 0 →L[ℝ] X'.VS := ContinuousLinearMap.snd ℝ _ X'.𝓕.DefPar
  have hv : HasDerivAt (fun t => s₂ (p t)) (s₂ (X.Sp.toBase 1 q')) 0 := s₂.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp
  have hv' : HasDerivAt (fun t => s₂' (C.f (p t))) (s₂' w') 0 := s₂'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf
  have v0 : (p 0).2 = 0 := by rw [hp0]; rfl
  have v0' : (C.f (p 0)).2 = 0 := by rw [hp0, C.f_center]; rfl
  have hs : SmoothJ X.strJ (0 : X.VS) := (eventually_strJ D X.center_mem).self_of_nhds.1
  have hs' : SmoothJ X'.strJ (0 : X'.VS) := (eventually_strJ D' X'.center_mem).self_of_nhds.1
  have j0 : X.strJ 0 = X.Srf.j := acs_ext fun y => strJ_zero y
  have j0' : X'.strJ 0 = X'.Srf.j := acs_ext fun y => strJ_zero y
  have hhol : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x w, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (bt t) x : E2 →L[ℝ] E2) ((X'.strJ (C.f (p t)).2).J x w) = (X.strJ (p t).2).J (bt t x) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (bt t) x : E2 →L[ℝ] E2) w) := by
    filter_upwards [hpt.eventually (C.eventually_holo_all hN hN' hV hb hθ), hL, hm, hm'] with t h1 h2 h3 h4 x w
    have h5 := h1 h2 x w
    rw [withK_str h3, withK_str h4] at h5
    exact h5
  have hdb := isDbar_of_variation (X := (NodedSurface.sigma X'.Y).conn) (Y := (NodedSurface.sigma X.Y).conn) (g := g) (b := bt) (θ := B) (θd := b') (j := X'.strJ) (j' := X.strJ) (v := fun t => (C.f (p t)).2) (v' := fun t => (p t).2)
    (by rw [v0']; exact hs') (by rw [v0]; exact hs) hv' hv (k := X'.Srf.j) (k' := X.Srf.j) (by simp only [v0']; exact j0') (by simp only [v0]; exact j0) e.symm.holo
    (fun x => ⟨fun z => θ z.1 z.2, by rw [hB0]; exact (hθ _ hb x).1, Eventually.of_forall fun z => rfl⟩) hB' hbt0 (fun y => hhol.mono fun t h => h y)
    (X'.𝓕.domainVar.A w'.2) (X.𝓕.domainVar.A (X.Sp.toBase 1 q').2) (fun x => by simp only [v0']; exact domainVar_val_strJ hs' _ x) (fun x => by simp only [v0]; exact domainVar_val_strJ hs _ x)
  -- the values of the maps
  have hθd : ∀ x, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => bt t x) 0 := fun x =>
    MDifferentiableAt.comp (I' := 𝓘(ℝ, C.Par).prod 𝓘(ℝ, E2)) (0 : ℝ) (g := fun z : C.Par × (NodedSurface.sigma X'.Y).S => θ z.1 z.2) (f := fun t => (B t, x)) (by rw [hB0]; exact (hθ _ hb x).1.mdifferentiableAt (by simp))
      (hB'.differentiableAt.mdifferentiableAt.prodMk mdifferentiableAt_const)
  have hge : ∀ y, g (e.φ y) = y := fun y => e.φ.symm_apply_apply y
  have hpun : ∀ x, x ∉ X'.B.punct → g x ∉ X.B.punct := fun x hx h => hx ((C.lift_center (mem_domAll hN' X'.center_mem x) (hθ _ hb x).2).1.2 (by rw [C.lift_centre_eq hN' (hθ _ hb x).2]; exact h))
  have hpun' : ∀ y, y ∉ X.B.punct → e.φ y ∉ X'.B.punct := fun y hy h => hy (by
    have h1 := (C.lift_center (mem_domAll hN' X'.center_mem (e.φ y)) (hθ _ hb (e.φ y)).2).1.1 h
    rw [C.lift_centre_eq hN' (hθ _ hb (e.φ y)).2] at h1
    exact (hge y) ▸ h1)
  let η : X.Srf.S → E2 := pushVel (X := (NodedSurface.sigma X'.Y).conn) (Y := (NodedSurface.sigma X.Y).conn) g bt
  let G : X.Srf.S → ℝ × RN X.N := fun y => derMap X.𝓕.𝔅 X.L X.v₀ y (X.Sp.toBase 1 q').1.2.2 + X.Srf.d (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀) y (η y)
  have hG : ∀ x, x ∉ X'.B.punct → HasDerivAt (fun t => uOf (p t) (bt t x)) (G (g x)) 0 := fun x hx => by
    have h1 := hasDerivAt_move (F := fun z : ℝ × (NodedSurface.sigma X.Y).S => uOf (p z.1) z.2) (x := g x) (mdifferentiableAt_uOf hq (by rw [hN, union_empty]; exact hpun x hx)) (hθd x) (hbt0 x) (hasDerivAt_uOf hp0 hp (hpun x hx))
    have h2 : (fun y => uOf (p 0) y) = mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ := by rw [hp0]; rfl
    have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => bt t x) 0 (1 : ℝ) = η (g x) := by
      change _ = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => bt t (e.φ (g x))) 0 (1 : ℝ)
      rw [show e.φ (g x) = x from e.φ.apply_symm_apply x]
    rw [h2, h3] at h1
    exact h1
  have hfl0 : ∀ y, X.B.floor y = 0 := fun y => by have := X.hB.floor_le y; omega
  have hfl0' : ∀ x, flo X'.hB x = 0 := fun x => Fin.ext (by have := X'.hB.floor_le x; change X'.B.floor x = 0; omega)
  let r₀ : ℝ := ((X'.A.Υ 0).card : ℝ)⁻¹ * ∑ υ ∈ X'.A.Υ 0, (G (g υ)).1
  refine ⟨-r₀, η, hdb.1, fun x hx => ?_, hdb.2, fun y hy => ?_⟩
  · -- the special points
    have h1 : e.φ x ∈ X'.B.special := by
      rcases hx with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl ((isoAt Φ₀).neg ▸ mem_image_of_mem _ h)))
      · exact Or.inl (Or.inl (Or.inr ((isoAt Φ₀).mark ▸ mem_image_of_mem _ h)))
      · exact Or.inl (Or.inr ((isoAt Φ₀).pos ▸ mem_image_of_mem _ h))
      · exact absurd h (by rw [hN]; exact notMem_empty _)
    have h2 : (fun t => bt t (e.φ x)) =ᶠ[𝓝 0] fun _ => x := by
      filter_upwards [hpt.eventually (C.eventually_lift_special hN hN' hV hb fun b hb x => (hθ b hb x).2)] with t ht
      exact (ht _ h1).trans (hge x)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => bt t (e.φ x)) 0 (1 : ℝ) = 0
    have h3 := h2.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E2))
    have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => bt t (e.φ x)) 0 (0 : ℝ →L[ℝ] E2) := (hasMFDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h2
    exact congrArg (fun T : ℝ →L[ℝ] E2 => T 1) h4.mfderiv
  · -- the values
    set x := e.φ y with hx
    have hxp : x ∉ X'.B.punct := hpun' y hy
    have hgx : g x = y := hge y
    have hK : Core X' {x} := ⟨isCompact_singleton, fun z hz => by rw [mem_singleton_iff.1 hz, hN', union_empty]; exact hxp⟩
    have hF : ({x} ∪ anchorSet X' : Set (NodedSurface.sigma X'.Y).S).Finite := (finite_singleton x).union (finite_iUnion fun i => (X'.A.Υ i).finite_toSet)
    have hFc := hK.union (core_anchorSet X')
    obtain ⟨V', K₀, w1, w2, w3, w4, w5⟩ := C.exists_core_near (θ := θ) hF hV hb (fun z _ => (hθ _ hb z).1.continuousAt.comp (f := fun b => (b, z)) (Continuous.prodMk_left z).continuousAt)
      fun z hz => by rw [C.lift_centre_eq hN' (hθ _ hb z).2, hN, union_empty]; exact hpun z fun h => hFc.2 z hz (Or.inl h)
    have h1 := C.eventually_uOf hK (visible_center hK) w1 w2 w4 (fun z _ => (C.lift_center (mem_domAll hN' X'.center_mem z) (hθ _ hb z).2).2)
      (fun b hb z hz => ⟨(hθ b (w3 hb) z).2, w5 b hb z hz, (hfl0 _).trans (hfl0 _).symm⟩)
    have h2 : (fun t => uOf (C.f (p t)) x) =ᶠ[𝓝 0] fun t => C.newU θ (B t) (uOf (p t)) x := by
      filter_upwards [hpt.eventually h1, hm] with t a b using a b x rfl
    have h3 : HasDerivAt (fun t => uOf (C.f (p t)) x) (derMap X'.𝓕.𝔅 X'.L X'.v₀ x w'.1.2.2) 0 := hasDerivAt_uOf (p := fun t => C.f (p t)) (by change C.f (p 0) = _; rw [hp0, C.f_center]) hf hxp
    have h4 := hG x hxp
    have h5 : HasDerivAt (fun t => C.avg θ (B t) (uOf (p t)) (flo X'.hB x)) r₀ 0 := by
      rw [hfl0']
      refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun υ hυ => ?_)
      have h6 := hG υ fun h => (core_anchorSet X').2 υ (mem_iUnion.2 ⟨_, hυ⟩) (Or.inl h)
      exact (ContinuousLinearMap.fst ℝ ℝ (RN X.N)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h6
    have h7 : HasDerivAt (fun t => (uOf (p t) (bt t x)).1) (G (g x)).1 0 := (ContinuousLinearMap.fst ℝ ℝ (RN X.N)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
    have h8 : HasDerivAt (fun t => (uOf (p t) (bt t x)).2) (G (g x)).2 0 := (ContinuousLinearMap.snd ℝ ℝ (RN X.N)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
    have h9 : HasDerivAt (fun t => C.Θ (uOf (p t) (bt t x)).2) (fderiv ℝ C.Θ (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2 (G (g x)).2) 0 := by
      refine ((C.smooth_Θ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h8 ?_
      rw [hbt0, hgx, hp0]; rfl
    have h10 : HasDerivAt (fun t => C.newU θ (B t) (uOf (p t)) x) ((G (g x)).1 - r₀, fderiv ℝ C.Θ (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2 (G (g x)).2) 0 := ((h7.sub h5).add_const _).prodMk h9
    have h11 := h3.unique (h10.congr_of_eventuallyEq h2)
    rw [hgx, sub_eq_add_neg] at h11
    exact h11

end SFT.Perturbation.Change
