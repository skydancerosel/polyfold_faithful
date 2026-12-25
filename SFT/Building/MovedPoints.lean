import SFT.Building.MovedFunction

/-!
# The moved points `x(p)` and the isomorphisms `φ_p`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13.

Let `Φ₀ : Ψ(p₀) → Ψ'(p₀')` be an isomorphism, where `p₀`, `p₀'` need not be the centres, let `Ψ'` satisfy the conditions of `GoodAt` at `p₀'`, and let the map of `p₀'` satisfy the constraints.
`E'` is the function `MoveData.fn`.

* **`exists_implicit_zero`**: the implicit function theorem on all levels, with one neighbourhood from level `0`.
* **`MoveData.eventually_fn_eq`**: `E'(p₀, ξ) = E(p₀', η(ξ))`, where `E` is the constraint function of `Ψ'` and `η` is `φ₀` in the coordinates of the points.
* **`MoveData.bijective_fderiv_fn`**, `MoveData.fn_start`: `D_x E'(p₀, x₀)` is invertible, and `E'(p₀, x₀) = 0`.
* **`MovedPoints`**, **`MoveData.exists_movedPoints`**: neighbourhoods `U ∋ p₀`, `V ∋ x₀` and `x : U → V` with `E'(p, x) = 0 ⟺ x = x(p)`; `x(p)` and `(ã', v')(p) = μ(ã(p), v, x(p))` are sc-smooth, and
  `φ_p = φ_{p,x(p)}` is a smooth family of isomorphisms in the sc-smooth parameters `(ã(p), v, x(p))`.
* **`MovedPoints.exists_iso`**: `φ_p : S_{ã(p)} → S'_{ã'(p)}` preserves the punctures and marked points, and `φ_p(x_z(p)) = z`. `MoveData.target_start`, `MoveData.start_apply`: `φ_{p₀} = φ₀`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

/-! ## 1. The implicit function theorem on the levels -/

/-- **The implicit function theorem on all levels.** Let `Φ(p, ξ)` be of class `C^{m+1}` on level `m`, for all `m`, near the points over a neighbourhood of `(p₀, ξ₀)` on level `0`, let
`Φ(p₀, ξ₀) = 0`, and let `D_ξ Φ(p₀, ξ₀)` be invertible. Then on neighbourhoods `U ∋ p₀`, `V ∋ ξ₀` there is exactly one zero `ξ = x(p)`, and `x` is of class `C^{m+1}` on level `m`. The
neighbourhoods can be chosen such that a condition `G` which holds near `(p₀, ξ₀)` holds on `U × V`. -/
theorem exists_implicit_zero {𝓔 : ScBanach} {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {Φ : 𝓔 0 × F → F'} {p₀ : 𝓔 0} {ξ₀ : F} (hΦ : ∀ᶠ q in 𝓝 (p₀, ξ₀), ∀ (m : ℕ) (p : 𝓔 m), 𝓔.toBase m p = q.1 → ContDiffAt ℝ (m + 1) (fun q : 𝓔 m × F => Φ (𝓔.toBase m q.1, q.2)) (p, q.2))
    (h0 : Φ (p₀, ξ₀) = 0) (hb : Bijective (fderiv ℝ (fun ξ => Φ (p₀, ξ)) ξ₀)) {G : 𝓔 0 × F → Prop} (hG : ∀ᶠ q in 𝓝 (p₀, ξ₀), G q) :
    ∃ (U : Set (𝓔 0)) (V : Set F) (x : 𝓔 0 → F), IsOpen U ∧ p₀ ∈ U ∧ IsOpen V ∧ x p₀ = ξ₀ ∧ (∀ p ∈ U, x p ∈ V) ∧ (∀ p ∈ U, ∀ ξ ∈ V, Φ (p, ξ) = 0 ↔ ξ = x p) ∧
      (∀ p ∈ U, ∀ ξ ∈ V, G (p, ξ)) ∧ ∀ m : ℕ, ContDiffOn ℝ (m + 1) (fun p : 𝓔 m => x (𝓔.toBase m p)) (𝓔.toBase m ⁻¹' U) := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have h1 : ∀ᶠ q in 𝓝 (p₀, ξ₀), ContDiffAt ℝ 1 Φ q := hΦ.mono fun q h => by
    have h2 := h 0 q.1 rfl
    rw [Nat.cast_zero, zero_add] at h2
    exact h2
  have hs := h1.self_of_nhds.hasStrictFDerivAt one_ne_zero
  -- `(p, ξ) ↦ (p, Φ(p, ξ))` is a local homeomorphism
  have h2 : ∀ z, fderiv ℝ (fun ξ => Φ (p₀, ξ)) ξ₀ z = fderiv ℝ Φ (p₀, ξ₀) (0, z) := fun z =>
    congrArg (fun T : F →L[ℝ] F' => T z) (HasFDerivAt.comp ξ₀ (f := fun ξ => (p₀, ξ)) hs.hasFDerivAt (hasFDerivAt_prodMk_right p₀ ξ₀)).fderiv
  let e : F ≃L[ℝ] F' := (LinearEquiv.ofBijective (fderiv ℝ (fun ξ => Φ (p₀, ξ)) ξ₀ : F →ₗ[ℝ] F') hb).toContinuousLinearEquiv
  let T : (𝓔 0 × F) ≃L[ℝ] 𝓔 0 × F' := (ContinuousLinearEquiv.refl ℝ (𝓔 0)).skewProd e ((fderiv ℝ Φ (p₀, ξ₀)).comp (ContinuousLinearMap.inl ℝ (𝓔 0) F))
  have hT : HasStrictFDerivAt (fun q : 𝓔 0 × F => (q.1, Φ q)) (T : 𝓔 0 × F →L[ℝ] 𝓔 0 × F') (p₀, ξ₀) := by
    refine (hasStrictFDerivAt_fst.prodMk hs).congr_fderiv (ContinuousLinearMap.ext fun q => Prod.ext rfl ?_)
    change fderiv ℝ Φ (p₀, ξ₀) q = e q.2 + fderiv ℝ Φ (p₀, ξ₀) (q.1, 0)
    rw [show e q.2 = fderiv ℝ Φ (p₀, ξ₀) (0, q.2) from h2 q.2, ← map_add]
    exact congrArg _ (Prod.ext (zero_add _).symm (add_zero _).symm)
  let ε := hT.toOpenPartialHomeomorph _
  have hε : ∀ q, ε q = (q.1, Φ q) := fun q => rfl
  have hεs : (p₀, ξ₀) ∈ ε.source := hT.mem_toOpenPartialHomeomorph_source
  have hbij := eventually_bijective_partial h1.self_of_nhds hb
  have hall := (ε.open_source.eventually_mem hεs).and (hΦ.and (hbij.and hG))
  obtain ⟨O, V, hO, hpO, hV, hξV, hOV⟩ := mem_nhds_prod_iff'.1 hall
  let x : 𝓔 0 → F := fun p => (ε.symm (p, 0)).2
  let U : Set (𝓔 0) := (fun p => (p, (0 : F'))) ⁻¹' (ε.target ∩ ε.symm ⁻¹' (O ×ˢ V))
  have hUo : IsOpen U := (ε.isOpen_inter_preimage_symm (hO.prod hV)).preimage (by fun_prop)
  have e0 : ε.symm (p₀, 0) = (p₀, ξ₀) := by
    have := ε.left_inv hεs
    rwa [hε, h0] at this
  have hU0 : p₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · have := ε.map_source hεs
      rwa [hε, h0] at this
    · exact mem_preimage.2 (e0.symm ▸ (⟨hpO, hξV⟩ : (p₀, ξ₀) ∈ O ×ˢ V))
  have hUx : ∀ p ∈ U, ε.symm (p, 0) = (p, x p) ∧ Φ (p, x p) = 0 := fun p hp => by
    have a1 : ε (ε.symm (p, 0)) = (p, 0) := ε.right_inv hp.1
    rw [hε] at a1
    have a2 : ε.symm (p, 0) = (p, x p) := Prod.ext (Prod.mk.inj a1).1 rfl
    exact ⟨a2, a2 ▸ (Prod.mk.inj a1).2⟩
  have hUO : ∀ p ∈ U, p ∈ O ∧ x p ∈ V := fun p hp => by
    have := hp.2
    rw [mem_preimage, (hUx p hp).1] at this
    exact this
  have huniq : ∀ p ∈ U, ∀ ξ ∈ V, Φ (p, ξ) = 0 → ξ = x p := fun p hp ξ hξ h => by
    have a1 := (hOV (mk_mem_prod (hUO p hp).1 hξ)).1
    have a2 := (hOV (mk_mem_prod (hUO p hp).1 (hUO p hp).2)).1
    have a3 : ε (p, ξ) = ε (p, x p) := by rw [hε, hε, h, (hUx p hp).2]
    exact congrArg Prod.snd (ε.injOn a1 a2 a3)
  refine ⟨U, V, x, hUo, hU0, hV, congrArg Prod.snd e0, fun p hp => (hUO p hp).2, fun p hp ξ hξ => ⟨huniq p hp ξ hξ, fun h => h ▸ (hUx p hp).2⟩,
    fun p hp ξ hξ => (hOV (mk_mem_prod (hUO p hp).1 hξ)).2.2.2, fun m => ?_⟩
  exact contDiffOn_zero hUo hV (fun m q hq => ((hOV (mk_mem_prod (hUO _ hq.1).1 hq.2)).2.1 m q.1 rfl).contDiffWithinAt) (fun p hp => ⟨(hUO p hp).2, (hUx p hp).2⟩) huniq
    (fun p hp => (hOV (mk_mem_prod (hUO p hp).1 (hUO p hp).2)).2.2.1) m

/-! ## 2. Coordinates of points of the target -/

/-- A map in the coordinates of the chart at `y`. -/
theorem chart_lift {X X' : NodalSurface 0} {Λ : X.S → X'.S} {y : X.S} (h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ Λ y) (h2 : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Λ y)) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun x => Λ ((chartAt (H := E2) y).symm x)) (chartAt (H := E2) y y) ∧ Λ ((chartAt (H := E2) y).symm (chartAt (H := E2) y y)) = Λ y ∧
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun x => Λ ((chartAt (H := E2) y).symm x)) (chartAt (H := E2) y y)) := by
  have hb : (chartAt (H := E2) y).symm (chartAt (H := E2) y y) = y := (chartAt (H := E2) y).left_inv (mem_chart_source E2 _)
  have hs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt (H := E2) y).symm (chartAt (H := E2) y y) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (n := ∞)).contMDiffAt ((chartAt (H := E2) y).open_target.mem_nhds (mem_chart_target E2 _))
  have h1' : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ Λ ((chartAt (H := E2) y).symm (chartAt (H := E2) y y)) := hb.symm ▸ h1
  have h2' : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Λ ((chartAt (H := E2) y).symm (chartAt (H := E2) y y))) := by rw [hb]; exact h2
  refine ⟨h1'.comp _ hs, congrArg Λ hb, ?_⟩
  have h3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun x => Λ ((chartAt (H := E2) y).symm x)) (chartAt (H := E2) y y) = _ := mfderiv_comp (chartAt (H := E2) y y) (h1'.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  rw [h3]
  exact h2'.comp ((mdifferentiable_chart (I := 𝓘(ℝ, E2)) y).symm.mfderiv_injective (mem_chart_target E2 y))

/-- A family of points `f(x)` of the piece `c'` near `z = (c', q)`, in the chart at `z`. -/
theorem exists_coord {I' : Type} [Finite I'] {Y' : I' → NodalSurface 0} {z : (NodedSurface.sigma Y').S} {c' : I'} {q : (Y' c').S} (h : (⟨c', q⟩ : (NodedSurface.sigma Y').S) = z) {f : E2 → (Y' c').S}
    {x₀ : E2} (hf : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f x₀) (h0 : f x₀ = q) (hi : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f x₀)) :
    ContDiffAt ℝ ∞ (fun x => chartAt (H := E2) (M := (Y' z.1).S) z.2 (pieceRetr Y' z.1 ⟨c', f x⟩)) x₀ ∧
      Injective (fderiv ℝ (fun x => chartAt (H := E2) (M := (Y' z.1).S) z.2 (pieceRetr Y' z.1 ⟨c', f x⟩)) x₀) ∧
      chartAt (H := E2) (M := (Y' z.1).S) z.2 (pieceRetr Y' z.1 ⟨c', f x₀⟩) = chartAt (H := E2) (M := (Y' z.1).S) z.2 z.2 ∧
      ∀ᶠ x in 𝓝 x₀, (⟨z.1, (chartAt (H := E2) (M := (Y' z.1).S) z.2).symm (chartAt (H := E2) (M := (Y' z.1).S) z.2 (pieceRetr Y' z.1 ⟨c', f x⟩))⟩ : (NodedSurface.sigma Y').S) = ⟨c', f x⟩ := by
  subst h; subst h0
  simp only [pieceRetr_mk]
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt (H := E2) (f x₀)) (f x₀) := contMDiffAt_extChartAt
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun x => chartAt (H := E2) (f x₀) (f x)) x₀ := h1.comp x₀ hf
  refine ⟨h2.contDiffAt, ?_, trivial, ?_⟩
  · have h3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun x => chartAt (H := E2) (f x₀) (f x)) x₀ = _ := mfderiv_comp x₀ (h1.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
    rw [← mfderiv_eq_fderiv, h3]
    exact ((isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E2)) (mem_extChartAt_source (f x₀))).bijective.injective).comp hi
  · filter_upwards [hf.continuousAt.eventually ((chartAt (H := E2) (f x₀)).open_source.mem_nhds (mem_chart_source E2 _))] with x hx
    exact congrArg (Sigma.mk c') ((chartAt (H := E2) (f x₀)).left_inv hx)

/-! ## 3. Comparison at `p₀` -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}

namespace BuildingFamily

variable {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F₀'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0}

namespace MoveData

variable {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} (D : MoveData S) {A' : Anchors B'} {ℛ' : RN N' → RN N'} {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} (hP : ↑K'.pts ⊆ P')
  {g' : ∀ c, MovingGerm (𝓕'.T.F c)}

/-- The value of `w_{p₀'}` at a point of the building. -/
def valAt (𝓕' : BuildingFamily B' P' F₀') (L' : BaseLoops B' N') (β' : ℝ → ℝ) (p₀' : (𝓕'.PSp N' hB') 0) (z : (NodedSurface.sigma Y').S) : Tgt N' :=
  𝓕'.gval L' β' p₀' z.1 ((𝓕'.S.G z.1).𝒟.proj _ z.2)

/-- **The maps on the pieces**: `w_{p₀'} ∘ φ₀ = Θ(s ∗ w_{p₀})`, where the shift `s` depends only on the floor. -/
theorem exists_gval_χ (hβ : IsCutoff β) (hβ' : IsCutoff β') (hp : GlueReg p₀.1) (hp' : GlueReg p₀'.1) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hO' : ∀ c, 𝓕'.famPar p₀' c ∈ (𝓕'.T.F c).O) :
    ∃ s : ℕ → ℝ, ∀ c, ∀ y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p₀) c), (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∉ B.punct →
      𝓕'.gval L' β' p₀' (D.e c) ((D.χ c).φ ((𝓕.S.G c).𝒟.proj _ y)) =
        ((𝓕.gval L β p₀ c ((𝓕.S.G c).𝒟.proj _ y)).1 + s (floorIndex p₀.1.1 (B.floor ⟨c, y⟩)), Θ (𝓕.gval L β p₀ c ((𝓕.S.G c).𝒟.proj _ y)).2) := by
  obtain ⟨s, hs⟩ := S.val
  refine ⟨s, fun c y hy hyp => ?_⟩
  obtain ⟨y', a1, a2⟩ := GluingRel.exists_rep (G := (𝓕'.S.G (D.e c)).𝒟.plumb (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c))) ((D.χ c).φ ((𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p₀) c) y))
  have a3 := hs c y hy (D.e c) y' a1 ((D.eq c _).trans (congrArg (Sigma.mk (D.e c)) a2.symm)) hyp
  refine (congrArg (𝓕'.gval L' β' p₀' (D.e c)) a2.symm).trans ((gval_proj hβ' hp' hO' a1).trans (a3.trans ?_))
  rw [show 𝓕.gval L β p₀ c ((𝓕.S.G c).𝒟.proj _ y) = _ from gval_proj hβ hp hO hy]

variable [∀ c, Fintype (markedPieces B' P' c).marks]

/-- The values at `y_z` lie in the charts of the constraints. -/
theorem src_yz (hβ' : IsCutoff β') (hp' : GlueReg p₀'.1) (good : 𝓕'.GoodAt K' β' g' p₀') (z : K'.pts) :
    Θ (repVal 𝓕.𝔅 L β p₀.1 ⟨_, D.yz K' hP z⟩).2 ∈ (K'.type z.1).C.ψ.source := by
  obtain ⟨s, hs⟩ := S.val
  have hzd : preQ D.e z.1 ∈ (𝓕'.S.G _).𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') _) := 𝓕'.T.marks_dom _ _ (D.mem_marks K' hP z)
  have h1 := hs _ _ ((D.start _).mem_dom _) _ _ hzd (D.ψ_yz hP z) fun h => K'.notMem_punct z.2 (K'.self_mem z.2)
    (pre_eq D.e z.1 ▸ (S.punct _ _ ((D.start _).mem_dom _) _ _ hzd (D.ψ_yz hP z)).2 h)
  rw [pre_eq D.e z.1] at h1
  have hzu := 𝓕'.con_notMem_union K' hB' z
  have h2 : z.1.2 ∈ (𝓕'.S.G z.1.1).𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') z.1.1) := mem_dom_of_not_mem fun x hx => hzu (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
  have h3 : 𝓕'.gval L' β' p₀' z.1.1 ((𝓕'.S.G z.1.1).𝒟.proj _ z.1.2) = tShift (gluedShift p₀'.1.1 (flo hB' z.1)) (mapOf δ 𝓕'.𝔅 L' hB' p₀'.1.2.2 z.1) :=
    𝓕'.conVal_core K' hβ' (p₀', 𝓕'.xiZero K') hzu (K'.notMem_punct z.2 (K'.self_mem z.2))
  have h4 := (gval_proj hβ' hp' good.param h2).symm.trans h3
  have h5 : Θ (repVal 𝓕.𝔅 L β p₀.1 ⟨_, D.yz K' hP z⟩).2 = (mapOf δ 𝓕'.𝔅 L' hB' p₀'.1.2.2 z.1).2 := by
    have h6 := congrArg Prod.snd h4
    exact (congrArg Prod.snd h1).symm.trans h6
  rw [h5]; exact good.source z.1 z.2

/-- **`E'(p₀, ξ) = E(p₀', η(ξ))`** for `ξ` near `x₀`, where `η` is `φ₀` in the coordinates of the points: it is smooth, `η(x₀) = Ξ'`, and `Dη(x₀)` is injective. -/
theorem eventually_fn_eq (hβ : IsCutoff β) (hβ' : IsCutoff β') (hΘ : ContDiff ℝ ∞ Θ) (hp : GlueReg p₀.1) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hp' : GlueReg p₀'.1)
    (good : 𝓕'.GoodAt K' β' g' p₀') (hA : ∀ i, ∀ υ ∈ A'.Υ i, υ.2 ∉ (𝓕'.S.G υ.1).𝒟.union) :
    ∃ η : (K'.pts → E2) → (K'.pts → E2), ContDiffAt ℝ ∞ η (D.xi0 K' hP) ∧ η (D.xi0 K' hP) = 𝓕'.xiZero K' ∧ Injective (fderiv ℝ η (D.xi0 K' hP)) ∧
      ∀ᶠ ξ in 𝓝 (D.xi0 K' hP), D.fn K' hP (p₀, ξ) = 𝓕'.conFun K' β' g' (p₀', η ξ) := by
  have hO' := good.param
  have hpar : ∀ c, 𝓕'.parO p₀' c = ⟨_, hO' c⟩ := fun c => optO_eq _ (hO' c)
  have hyd : ∀ c i, D.y c i ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p₀) c) := fun c => (D.start c).mem_dom
  choose Λ l1 l2 l3 using fun c (i : (markedPieces B' P' (D.e c)).marks) =>
    (D.g c).exists_startLift (hyd c i) ((D.start c).not_nodal i) (𝓕'.T.marks_dom (𝓕'.parO p₀') (D.e c) i.2) ((D.start c).apply i)
  -- the coordinates `η_z`
  let f : ∀ z : K'.pts, E2 → (Y' (D.e (preC D.e z.1))).S := fun z x => Λ _ (D.idx K' hP z) ((chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).symm x)
  have hf := fun z : K'.pts => chart_lift (l1 _ (D.idx K' hP z)) (PtGerm.injective_mfderiv_startLift (hyd _ (D.idx K' hP z)) (l1 _ _) (l3 _ _))
  have co := fun z : K'.pts => exists_coord (f := f z) (x₀ := D.xi0 K' hP z) (pre_eq D.e z.1) (hf z).1 ((hf z).2.1.trans (l2 _ (D.idx K' hP z))) (hf z).2.2
  let η : (K'.pts → E2) → (K'.pts → E2) := fun ξ z => chartAt (H := E2) (M := (Y' z.1.1).S) z.1.2 (pieceRetr Y' z.1.1 ⟨_, f z (ξ z)⟩)
  have hev : ∀ z : K'.pts, Tendsto (fun ξ : K'.pts → E2 => ξ z) (𝓝 (D.xi0 K' hP)) (𝓝 (D.xi0 K' hP z)) := fun z => (continuous_apply z).continuousAt
  have hη : ∀ z, HasFDerivAt (fun ξ => η ξ z) _ (D.xi0 K' hP) := fun z =>
    HasFDerivAt.comp (D.xi0 K' hP) (f := fun ξ : K'.pts → E2 => ξ z) ((co z).1.differentiableAt (by simp)).hasFDerivAt (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K'.pts => E2) z).hasFDerivAt
  have hηpt : ∀ᶠ ξ in 𝓝 (D.xi0 K' hP), ∀ z : K'.pts, (⟨z.1.1, 𝓕'.conPt K' (η ξ) z⟩ : (NodedSurface.sigma Y').S) = ⟨_, Λ _ (D.idx K' hP z) (D.pt K' hP ξ z)⟩ :=
    eventually_all.2 fun z => (hev z).eventually (co z).2.2.2
  refine ⟨η, contDiffAt_pi.2 fun z => ContDiffAt.comp (D.xi0 K' hP) (f := fun ξ : K'.pts → E2 => ξ z) (co z).1 (contDiff_apply ℝ E2 z).contDiffAt, funext fun z => (co z).2.2.1, ?_, ?_⟩
  · rw [(hasFDerivAt_pi.2 hη).fderiv]
    intro v w hvw
    exact funext fun z => (co z).2.1 (congrFun hvw z)
  -- the comparison of the values
  obtain ⟨s, hs⟩ := D.exists_gval_χ hβ hβ' hp hp' hO hO'
  obtain ⟨Φ, hΦ⟩ := D.exists_isLift hA
  have hq : Tendsto (fun ξ : K'.pts → E2 => (p₀, ξ)) (𝓝 (D.xi0 K' hP)) (𝓝 (p₀, D.xi0 K' hP)) := (Continuous.prodMk_right p₀).continuousAt
  have hreg := hq.eventually (D.eventually_isReg hP hβ hΘ hp hO hΦ (D.src_yz hP hβ' hp' good))
  have hx : ∀ c, Tendsto (fun ξ => ptOf (D.y c) (D.xiOf K' ξ c)) (𝓝 (D.xi0 K' hP)) (𝓝 (D.y c)) := fun c => by
    refine tendsto_pi_nhds.2 fun i => ?_
    by_cases h : (⟨D.e c, i.1⟩ : (NodedSurface.sigma Y').S) ∈ K'.pts
    · have h1 : (fun ξ => ptOf (D.y c) (D.xiOf K' ξ c) i) = fun ξ => (chartAt E2 (D.y c i)).symm (ξ ⟨_, h⟩) := funext fun ξ => congrArg (chartAt E2 (D.y c i)).symm (dif_pos h)
      have h2 : D.xi0 K' hP ⟨_, h⟩ = chartAt E2 (D.y c i) (D.y c i) := D.idx_congr K' hP (fun c i => ptZero (D.y c) i) ⟨_, h⟩ rfl
      rw [h1]
      have h3 := ((chartAt E2 (D.y c i)).continuousAt_symm (mem_chart_target E2 _)).tendsto
      rw [(chartAt E2 (D.y c i)).left_inv (mem_chart_source E2 _), ← h2] at h3
      exact h3.comp (hev _)
    · have h1 : (fun ξ => ptOf (D.y c) (D.xiOf K' ξ c) i) = fun _ => D.y c i := funext fun ξ => (congrArg (chartAt E2 (D.y c i)).symm (dif_neg h)).trans (congrFun (ptOf_zero (D.y c)) i)
      rw [h1]; exact tendsto_const_nhds
  have hcmp := eventually_all.2 fun c => (hx c).eventually ((D.g c).eventually_compare (𝓕'.T.isUniformizing (D.e c)) (g' (D.e c)) (by rw [hpar]; exact good.germ (D.e c))
    (by rw [hpar]; exact good.ident (D.e c)) (fun i => (l1 c i).continuousAt) (l2 c) (l3 c))
  have hl3 := eventually_all.2 fun c => (hx c).eventually (eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually (l3 c i))
  filter_upwards [hreg, hcmp, hηpt, hl3] with ξ r1 r2 r3 r4
  -- the parameters on the target
  have htau : ∀ c, 𝓕'.conTau K' (p₀', η ξ) (D.e c) = movePar (𝓕'.T.F (D.e c)) (𝓕'.parO p₀' (D.e c)) fun i => Λ c i (ptOf (D.y c) (D.xiOf K' ξ c) i) := fun c => by
    refine congrArg (movePar (𝓕'.T.F (D.e c)) (𝓕'.parO p₀' (D.e c))) (funext fun i => ?_)
    by_cases h : (⟨D.e c, i.1⟩ : (NodedSurface.sigma Y').S) ∈ K'.pts
    · have h1 : movePt (markedPieces B' P' (D.e c)) (𝓕'.moveXi K' (η ξ) (D.e c)) i = 𝓕'.conPt K' (η ξ) ⟨_, h⟩ := congrArg (chartAt E2 i.1).symm (dif_pos h)
      have h2 := r3 ⟨_, h⟩
      rw [← D.ptOf_idx K' hP] at h2
      have h3 := D.idx_congr K' hP (fun c i => (⟨D.e c, Λ c i (ptOf (D.y c) (D.xiOf K' ξ c) i)⟩ : (NodedSurface.sigma Y').S)) ⟨_, h⟩ rfl
      exact h1.trans (sigma_mk_injective (β := fun c => (Y' c).S) (h2.trans h3))
    · have h1 : movePt (markedPieces B' P' (D.e c)) (𝓕'.moveXi K' (η ξ) (D.e c)) i = i.1 := (congrArg (chartAt E2 i.1).symm (dif_neg h)).trans ((chartAt E2 i.1).left_inv (mem_chart_source E2 _))
      have h2 : ptOf (D.y c) (D.xiOf K' ξ c) i = D.y c i := (congrArg (chartAt E2 (D.y c i)).symm (dif_neg h)).trans (congrFun (ptOf_zero (D.y c)) i)
      exact h1.trans ((l2 c i).symm.trans (congrArg (Λ c i) h2.symm))
  refine funext fun z => ?_
  set k := s (floorIndex p₀.1.1 (B.floor ⟨_, D.yz K' hP z⟩)) with hk
  -- the value at `x_z`
  have v1 : 𝓕'.conVal K' β' (p₀', η ξ) z.1.1 ((𝓕'.S.G z.1.1).𝒟.proj _ (𝓕'.conPt K' (η ξ) z)) =
      ((𝓕.gval L β p₀ _ ((𝓕.S.G _).𝒟.proj _ (D.pt K' hP ξ z))).1 + k, Θ (𝓕.gval L β p₀ _ ((𝓕.S.G _).𝒟.proj _ (D.pt K' hP ξ z))).2) := by
    have h1 : valAt 𝓕' L' β' p₀' ⟨z.1.1, 𝓕'.conPt K' (η ξ) z⟩ = valAt 𝓕' L' β' p₀' ⟨_, Λ _ (D.idx K' hP z) (D.pt K' hP ξ z)⟩ := congrArg _ (r3 z)
    have h2 := (r4 _ (D.idx K' hP z)).2
    rw [D.ptOf_idx K' hP] at h2
    have h3 := hs _ _ (r1.dom z) fun h => r1.off z (Or.inl h)
    rw [r1.floor z] at h3
    exact h1.trans ((congrArg (𝓕'.gval L' β' p₀' _) h2).trans h3)
  -- the values at the anchors
  have v2 : 𝓕'.conMean K' β' g' (p₀', η ξ) (flo hB' z.1) = D.mean A' (p₀, ξ) (flo hB' z.1) + k := by
    have h1 : ∀ υ ∈ A'.Υ (flo hB' z.1), (𝓕'.conVal K' β' (p₀', η ξ) υ.1 ((g' υ.1).inv (𝓕'.conTau K' (p₀', η ξ) υ.1)
        ((𝓕'.S.G υ.1).𝒟.proj ((𝓕'.T.F υ.1).c .exponential ((g' υ.1).μ (𝓕'.conTau K' (p₀', η ξ) υ.1))) υ.2))).1 =
        (𝓕.gval L β p₀ (preC D.e υ) ((D.g _).inv (D.tau K' (p₀, ξ) _) ((𝓕'.S.G _).𝒟.proj ((𝓕'.T.F _).c .exponential ((D.g _).μ (D.tau K' (p₀, ξ) _))) (preQ D.e υ)))).1 + k := fun υ hυ => by
      have a1 : 𝓕'.conVal K' β' (p₀', η ξ) υ.1 ((g' υ.1).inv (𝓕'.conTau K' (p₀', η ξ) υ.1)
          ((𝓕'.S.G υ.1).𝒟.proj ((𝓕'.T.F υ.1).c .exponential ((g' υ.1).μ (𝓕'.conTau K' (p₀', η ξ) υ.1))) υ.2)) =
          𝓕'.conVal K' β' (p₀', η ξ) (D.e (preC D.e υ)) ((g' _).inv (𝓕'.conTau K' (p₀', η ξ) _)
          ((𝓕'.S.G _).𝒟.proj ((𝓕'.T.F _).c .exponential ((g' _).μ (𝓕'.conTau K' (p₀', η ξ) _))) (preQ D.e υ))) :=
        congrArg (fun υ : (NodedSurface.sigma Y').S => 𝓕'.conVal K' β' (p₀', η ξ) υ.1 ((g' υ.1).inv (𝓕'.conTau K' (p₀', η ξ) υ.1)
          ((𝓕'.S.G υ.1).𝒟.proj ((𝓕'.T.F υ.1).c .exponential ((g' υ.1).μ (𝓕'.conTau K' (p₀', η ξ) υ.1))) υ.2))) (pre_eq D.e υ).symm
      have a2 := (r2 (preC D.e υ)).2 (preQ D.e υ) (mem_dom_of_not_mem fun x hx => hΦ.target _ υ hυ (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩))
      have a3 : ∀ τ, τ = movePar (𝓕'.T.F (D.e (preC D.e υ))) (𝓕'.parO p₀' _) (fun i => Λ _ i (ptOf (D.y _) (D.xiOf K' ξ _) i)) →
          vecGlue (𝓕'.S.G (D.e (preC D.e υ))).𝒟 (GluingProfile.exponential.par τ.1) β' (fun y => shiftedMap 𝓕'.𝔅 L' p₀'.1 ⟨_, y⟩) ((g' _).inv τ ((𝓕'.S.G _).𝒟.proj ((𝓕'.T.F _).c .exponential ((g' _).μ τ)) (preQ D.e υ))) =
          𝓕'.gval L' β' p₀' (D.e (preC D.e υ)) ((D.χ _).φ ((𝓕.S.G _).𝒟.proj _ (Φ υ (D.w K' (p₀, ξ) _)))) := by
        rintro _ rfl
        exact congrArg (𝓕'.gval L' β' p₀' (D.e (preC D.e υ))) (a2.symm.trans (congrArg (D.χ _).φ (r1.lift_val _ υ hυ).symm))
      have a4 := hs _ _ (r1.lift_dom _ υ hυ) fun h => r1.lift_off _ υ hυ (Or.inl h)
      have a5 : floorIndex p₀.1.1 (B.floor ⟨_, D.yz K' hP z⟩) = floorIndex p₀.1.1 (B.floor ⟨_, Φ υ (D.w K' (p₀, ξ) _)⟩) := r1.lift_floor z υ hυ
      rw [← a5] at a4
      refine (congrArg Prod.fst (a1.trans ((a3 _ (htau _)).trans a4))).trans ?_
      exact congrArg (fun ζ => (𝓕.gval L β p₀ (preC D.e υ) ζ).1 + k) (r1.lift_val _ υ hυ)
    have hc : ((A'.Υ (flo hB' z.1)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (A'.nonempty _))
    rw [conMean, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hc]
    rfl
  refine Eq.symm ?_
  rw [conFun]
  refine (congrArg₂ (K'.type z.1).eqn v1 v2).trans ?_
  exact (K'.type z.1).eqn_shift (_, _) _ _

/-- **`D_x E'(p₀, x₀)` is invertible**: it is `D_x E(p₀', Ξ')` composed with the injective map `Dη(x₀)`. -/
theorem bijective_fderiv_fn (hβ : IsCutoff β) (hβ' : IsCutoff β') (hΘ : ContDiff ℝ ∞ Θ) (hp : GlueReg p₀.1) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hp' : GlueReg p₀'.1)
    (good : 𝓕'.GoodAt K' β' g' p₀') (hA : ∀ i, ∀ υ ∈ A'.Υ i, υ.2 ∉ (𝓕'.S.G υ.1).𝒟.union) :
    Bijective (fderiv ℝ (fun ξ => D.fn K' hP (p₀, ξ)) (D.xi0 K' hP)) := by
  obtain ⟨η, h1, h2, h3, h4⟩ := D.eventually_fn_eq hP hβ hβ' hΘ hp hO hp' good hA
  have h5 : DifferentiableAt ℝ (fun ξ : K'.pts → E2 => 𝓕'.conFun K' β' g' (p₀', ξ)) (η (D.xi0 K' hP)) := by
    rw [h2]
    have h6 := (good.regular 0 p₀' rfl).comp (𝓕'.xiZero K') (f := fun ξ : K'.pts → E2 => (p₀', ξ)) (contDiffAt_const.prodMk contDiffAt_id)
    exact h6.differentiableAt (by simp)
  have h7 : fderiv ℝ (fun ξ => D.fn K' hP (p₀, ξ)) (D.xi0 K' hP) = (fderiv ℝ (fun ξ : K'.pts → E2 => 𝓕'.conFun K' β' g' (p₀', ξ)) (𝓕'.xiZero K')).comp (fderiv ℝ η (D.xi0 K' hP)) := by
    rw [Filter.EventuallyEq.fderiv_eq h4, ← h2]
    exact fderiv_comp (D.xi0 K' hP) h5 (h1.differentiableAt (by simp))
  rw [h7]
  exact good.invertible.comp ⟨h3, (LinearMap.injective_iff_surjective (f := (fderiv ℝ η (D.xi0 K' hP) : (K'.pts → E2) →ₗ[ℝ] (K'.pts → E2)))).1 h3⟩

/-- **`E'(p₀, x₀) = 0`**, if the map of `p₀'` satisfies the constraints. -/
theorem fn_start (hβ : IsCutoff β) (hβ' : IsCutoff β') (hΘ : ContDiff ℝ ∞ Θ) (hp : GlueReg p₀.1) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hp' : GlueReg p₀'.1)
    (good : 𝓕'.GoodAt K' β' g' p₀') (hA : ∀ i, ∀ υ ∈ A'.Υ i, υ.2 ∉ (𝓕'.S.G υ.1).𝒟.union) (hsat : K'.Sat L' hB' p₀'.1.2.2) : D.fn K' hP (p₀, D.xi0 K' hP) = 0 := by
  obtain ⟨η, -, h2, -, h4⟩ := D.eventually_fn_eq hP hβ hβ' hΘ hp hO hp' good hA
  rw [h4.self_of_nhds, h2]
  exact (𝓕'.conFun_eq_zero_iff K' hβ' hA good.ident_inv good.source).2 hsat

/-! ## 4. The parameter and the isomorphisms for `(p, x)` -/

/-- The germs `φ_{p,x}` of all pieces, as a germ of isomorphisms of the disjoint unions. -/
def germ : 𝓕'.T.Germ (𝒟' := fun c => (𝓕.S.G c).𝒟) (J := fun c => (markedPieces B' P' (D.e c)).marks) (fun c => markLabel (markedPieces B' P' (D.e c)))
    (fun c => ptPar (𝓕.T.F c) (𝓕.parO p₀ c) (D.y c)) := ⟨D.e, fun c => (D.g c).μ, fun c => (D.g c).φ, fun c => (D.g c).smooth⟩

variable (K') in
/-- **The parameter `(ã', v') = μ(ã(p), v, x)`** of the target. -/
def target (q : (𝓕.PSp N hB) 0 × (K'.pts → E2)) : 𝓕'.T.Par := D.germ.total fun c => D.tau K' q c

theorem target_apply (q : (𝓕.PSp N hB) 0 × (K'.pts → E2)) (c : I) : D.target K' q (D.e c) = (D.g c).μ (D.tau K' q c) := D.germ.total_apply _ c

/-- **`μ(ã(p₀), v₀, x₀) = (ã(p₀'), v₀')`.** -/
theorem target_start (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) : D.target K' (p₀, D.xi0 K' hP) = 𝓕'.parO p₀' := funext fun c' => by
  obtain ⟨c, rfl⟩ := D.e.surjective c'
  rw [D.target_apply, D.tau_base K' hP hO]
  exact (D.g c).start

/-- **`φ_{p₀,x₀} = φ₀`.** -/
theorem start_apply (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (c : I) {y : (Y c).S} {q : (Y' (D.e c)).S} (hq : q ∈ (𝓕'.S.G (D.e c)).𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)))
    (h : S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c y) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) q) :
    (D.g c).φ (D.tau K' (p₀, D.xi0 K' hP) c) ((𝓕.S.G c).𝒟.proj _ y) = (𝓕'.S.G (D.e c)).𝒟.proj ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p₀, D.xi0 K' hP) c))) q := by
  have h1 : (D.χ c).φ ((𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p₀) c) y) = (𝓕'.S.G (D.e c)).𝒟.proj (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)) q :=
    sigma_mk_injective (β := fun c => (𝓕'.T.member (𝓕'.parO p₀') c).X.S) ((D.eq c _).symm.trans h)
  have key : ∀ τ, τ = ptPar (𝓕.T.F c) (𝓕.parO p₀ c) (D.y c) → (D.g c).φ τ ((𝓕.S.G c).𝒟.proj (GluingProfile.exponential.par τ.1) y) =
      (𝓕'.S.G (D.e c)).𝒟.proj ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ τ)) q := by
    rintro _ rfl
    exact (D.g c).start_φ _ q hq h1
  exact key _ (D.tau_base K' hP hO c)

/-- The points `y_i` over the punctures and marked points are all the punctures and marked points of the piece. -/
theorem image_label (c : I) {l : PointLabel} (hl : l ≠ PointLabel.extra) : D.y c '' {i | markLabel (markedPieces B' P' (D.e c)) i = l} = (markedPieces B P c).P l := by
  have hα' := (𝓕'.T.isUniformizing (D.e c)).adm
  ext m
  constructor
  · rintro ⟨i, rfl, rfl⟩; exact D.label c i _ hl (mem_markLabel _ i)
  · intro hm
    have h0 : 𝓕.T.pr (𝓕.parO p₀) c m ∈ multiMarks (𝓕.T.member (𝓕.parO p₀)) l := mem_image_of_mem ((𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p₀) c)) hm
    have h1 : S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c m) ∈ multiMarks (𝓕'.T.member (𝓕'.parO p₀')) l := by
      rw [← S.marks l hl]; exact mem_image_of_mem _ h0
    rw [show S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c m) = _ from D.eq c _] at h1
    obtain ⟨q, h2, h3⟩ : (D.χ c).φ ((𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p₀) c) m) ∈ (𝓕'.S.G (D.e c)).𝒟.proj (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)) '' (markedPieces B' P' (D.e c)).P l := h1
    have hi : q ∈ (markedPieces B' P' (D.e c)).marks := mem_iUnion_of_mem l h2
    have h4 := (D.χ c).φ.injective (h3.symm.trans ((D.start c).apply ⟨q, hi⟩).symm)
    have h5 : m = D.y c ⟨q, hi⟩ := MarkedSurface.injOn_marks (c := (𝓕.T.F c).c .exponential (𝓕.parO p₀ c)) (𝓕.T.F c).off_marks (mem_iUnion_of_mem l hm)
      (mem_iUnion_of_mem l (D.label c ⟨q, hi⟩ l hl h2)) h4
    refine ⟨⟨q, hi⟩, ?_, h5.symm⟩
    have h6 : q ∈ Subtype.val '' {i : (markedPieces B' P' (D.e c)).marks | markLabel (markedPieces B' P' (D.e c)) i = l} := by rw [image_markLabel hα' l]; exact h2
    obtain ⟨i, h7, h8⟩ := h6
    obtain rfl : i = ⟨q, hi⟩ := Subtype.ext h8
    exact h7

/-- The punctures and marked points do not move. -/
theorem ptOf_label (hP : ↑K'.pts ⊆ P') (ξ : K'.pts → E2) (c : I) {i : (markedPieces B' P' (D.e c)).marks} (hi : markLabel (markedPieces B' P' (D.e c)) i ≠ PointLabel.extra) :
    ptOf (D.y c) (D.xiOf K' ξ c) i = D.y c i := by
  have h : (⟨D.e c, i.1⟩ : (NodedSurface.sigma Y').S) ∉ K'.pts := fun h =>
    disjoint_left.1 ((𝓕'.T.isUniformizing (D.e c)).adm.disjoint _ _ hi) (mem_markLabel _ i) (hP h)
  exact (congrArg (chartAt E2 (D.y c i)).symm (dif_neg h)).trans (congrFun (ptOf_zero (D.y c)) i)

end MoveData

/-! ## 5. The moved points -/

/-- **The moved points**: `x(p)` for `p ∈ U`, and the isomorphisms `φ_{p,x}` for `p ∈ U`, `x ∈ V`. -/
structure MovedPoints {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} (D : MoveData S) {A' : Anchors B'} {ℛ' : RN N' → RN N'} (K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ') (hP : ↑K'.pts ⊆ P')
    [∀ c, Fintype (markedPieces B' P' c).marks] where
  U : Set ((𝓕.PSp N hB) 0)
  V : Set (K'.pts → E2)
  /-- the points `x(p)`, in the charts at `x₀` -/
  x : (𝓕.PSp N hB) 0 → K'.pts → E2
  isOpen_U : IsOpen U
  mem_U : p₀ ∈ U
  isOpen_V : IsOpen V
  start : x p₀ = D.xi0 K' hP
  mem_V : ∀ p ∈ U, x p ∈ V
  /-- **`x(p)` is the only zero of `E'(p, ·)` in `V`** -/
  zero_iff : ∀ p ∈ U, ∀ ξ ∈ V, D.fn K' hP (p, ξ) = 0 ↔ ξ = x p
  /-- `x` is of class `C^{m+1}` on level `m` -/
  contDiffOn : ∀ m : ℕ, ContDiffOn ℝ (m + 1) (fun p : (𝓕.PSp N hB) m => x ((𝓕.PSp N hB).toBase m p)) ((𝓕.PSp N hB).toBase m ⁻¹' U)
  glue : ∀ p ∈ U, GlueReg p.1
  param : ∀ p ∈ U, ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O
  chart : ∀ p ∈ U, ∀ ξ ∈ V, ∀ z, ξ z ∈ (chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).target
  dom : ∀ p ∈ U, ∀ ξ ∈ V, ∀ z, D.pt K' hP ξ z ∈ (𝓕.S.G _).𝒟.dom (𝓕.T.plumb (𝓕.parO p) _)
  /-- the points `x_z` are neither punctures nor nodal points -/
  off : ∀ p ∈ U, ∀ ξ ∈ V, ∀ z, (⟨_, D.pt K' hP ξ z⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts
  src : ∀ p ∈ U, ∀ ξ ∈ V, ∀ z, Θ (𝓕.gval L β p _ ((𝓕.S.G _).𝒟.proj _ (D.pt K' hP ξ z))).2 ∈ (K'.type z.1).C.ψ.source
  /-- `φ_{p,x}` are the isomorphisms of Theorem 2.19 of the memoir -/
  germ : ∀ p ∈ U, ∀ ξ ∈ V, ∀ c, IsSmoothGermAt .exponential (markLabel (markedPieces B' P' (D.e c))) (𝓕'.T.F (D.e c)) (D.g c).μ (D.g c).φ (D.tau K' (p, ξ) c)
  contDiffAt_μ : ∀ p ∈ U, ∀ ξ ∈ V, ∀ c, ContDiffAt ℝ ∞ (fun w => ((D.g c).μ (ptTau (𝓕.T.F c) (D.y c) w)).1) (D.w K' (p, ξ) c)
  /-- `φ_{p,x}` and the inverses are smooth in the parameters `(ã(p), v, x)` -/
  smoothIsoAt : ∀ p ∈ U, ∀ ξ ∈ V, ∀ c, SmoothIsoAt (𝓕.S.G c).𝒟 (𝓕'.S.G (D.e c)).𝒟 id (fun w => (ptTau (𝓕.T.F c) (D.y c) w).1) (fun w => (𝓕'.T.F (D.e c)).a ((D.g c).μ (ptTau (𝓕.T.F c) (D.y c) w)))
    (fun w => (D.g c).φ (ptTau (𝓕.T.F c) (D.y c) w)) (fun w => (D.g c).inv (ptTau (𝓕.T.F c) (D.y c) w)) (D.w K' (p, ξ) c)
  /-- `φ_{p,x}` maps the marked points `x_i` to `i` -/
  apply : ∀ p ∈ U, ∀ ξ ∈ V, ∀ c i, (D.g c).φ (D.tau K' (p, ξ) c) ((𝓕.S.G c).𝒟.proj (GluingProfile.exponential.par (D.tau K' (p, ξ) c).1) (ptOf (D.y c) (D.xiOf K' ξ c) i)) =
    (𝓕'.S.G (D.e c)).𝒟.proj ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p, ξ) c))) i.1

/-- **Existence of the moved points.** The neighbourhoods can be chosen in a given neighbourhood of `(p₀, x₀)`. -/
theorem MoveData.exists_movedPoints {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} (D : MoveData S) {A' : Anchors B'} {ℛ' : RN N' → RN N'} {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} (hP : ↑K'.pts ⊆ P')
    {g' : ∀ c, MovingGerm (𝓕'.T.F c)} [∀ c, Fintype (markedPieces B' P' c).marks] (hβ : IsCutoff β) (hβ' : IsCutoff β') (hΘ : ContDiff ℝ ∞ Θ) (hp : GlueReg p₀.1)
    (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hp' : GlueReg p₀'.1) (good : 𝓕'.GoodAt K' β' g' p₀') (hA : ∀ i, ∀ υ ∈ A'.Υ i, υ.2 ∉ (𝓕'.S.G υ.1).𝒟.union) (hsat : K'.Sat L' hB' p₀'.1.2.2)
    {G : (𝓕.PSp N hB) 0 × (K'.pts → E2) → Prop} (hG : ∀ᶠ q in 𝓝 (p₀, D.xi0 K' hP), G q) :
    ∃ M : MovedPoints D K' hP, ∀ p ∈ M.U, ∀ ξ ∈ M.V, G (p, ξ) := by
  obtain ⟨Φ, hΦ⟩ := D.exists_isLift hA
  have hs := D.src_yz hP hβ' hp' good
  have hreg := D.eventually_isReg hP hβ hΘ hp hO hΦ hs
  have hw := D.tendsto_w K' hP hp.mem hO
  have e1 := eventually_all.2 fun c => (hw c).eventually (D.g c).eventually_smooth
  have e2 := eventually_all.2 fun c => (hw c).eventually (D.g c).contDiffAt_μ
  have e3 := eventually_all.2 fun c => (hw c).eventually (D.g c).smoothIsoAt
  have e4 := eventually_all.2 fun c => (hw c).eventually ((PtGerm.tendsto_ptTau (D.y c) (𝓕.parO p₀ c)).eventually ((D.g c).apply_point (D.start c)))
  obtain ⟨U, V, x, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_implicit_zero (D.eventually_contDiffAt_fn hP hβ hΘ hp hO hA hs) (D.fn_start hP hβ hβ' hΘ hp hO hp' good hA hsat)
    (D.bijective_fderiv_fn hP hβ hβ' hΘ hp hO hp' good hA) (hreg.and (e1.and (e2.and (e3.and (e4.and hG)))))
  have hx := fun p hp => h7 p hp (x p) (h5 p hp)
  exact ⟨⟨U, V, x, h1, h2, h3, h4, h5, h6, h8, fun p hp => (hx p hp).1.glue, fun p hp => (hx p hp).1.param, fun p hp ξ hξ => (h7 p hp ξ hξ).1.chart, fun p hp ξ hξ => (h7 p hp ξ hξ).1.dom,
    fun p hp ξ hξ => (h7 p hp ξ hξ).1.off,
    fun p hp ξ hξ z => by
      have h9 := (h7 p hp ξ hξ).1
      rw [show 𝓕.gval L β p _ ((𝓕.S.G _).𝒟.proj _ (D.pt K' hP ξ z)) = _ from gval_proj hβ h9.glue h9.param (h9.dom z)]
      exact h9.src z,
    fun p hp ξ hξ => (h7 p hp ξ hξ).2.1, fun p hp ξ hξ => (h7 p hp ξ hξ).2.2.1, fun p hp ξ hξ => (h7 p hp ξ hξ).2.2.2.1, fun p hp ξ hξ => (h7 p hp ξ hξ).2.2.2.2.1⟩,
    fun p hp ξ hξ => (h7 p hp ξ hξ).2.2.2.2.2⟩

namespace MovedPoints

variable {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} {D : MoveData S} {A' : Anchors B'} {ℛ' : RN N' → RN N'} {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} {hP : ↑K'.pts ⊆ P'}
  [∀ c, Fintype (markedPieces B' P' c).marks] (M : MovedPoints D K' hP)

/-- **`x(p)` is sc-smooth.** -/
theorem isScSmooth_x : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const (K'.pts → E2)) M.U M.x := isScSmooth_of_contDiffOn M.isOpen_U M.contDiffOn

/-- **The parameters `θ(p) = (ã(p), v, x(p))`** of the isomorphisms. -/
def theta (p : (𝓕.PSp N hB) 0) (c : I) : D.WSp c := D.w K' (p, M.x p) c

theorem contDiffOn_theta (m : ℕ) (c : I) : ContDiffOn ℝ (m + 1) (fun p : (𝓕.PSp N hB) m => M.theta ((𝓕.PSp N hB).toBase m p) c) ((𝓕.PSp N hB).toBase m ⁻¹' M.U) := fun p hp =>
  ContDiffAt.comp_contDiffWithinAt p (f := fun p : (𝓕.PSp N hB) m => (p, M.x ((𝓕.PSp N hB).toBase m p)))
    ((D.contDiffAt_w K' m (q := (p, M.x ((𝓕.PSp N hB).toBase m p))) (M.glue _ hp).mem c).of_le (by exact_mod_cast le_top)) (contDiffWithinAt_id.prodMk (M.contDiffOn m p hp))

theorem isScSmooth_theta : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const (∀ c, D.WSp c)) M.U M.theta :=
  isScSmooth_of_contDiffOn M.isOpen_U fun m => contDiffOn_pi.2 fun c => M.contDiffOn_theta m c

theorem continuousAt_theta {p : (𝓕.PSp N hB) 0} (hp : p ∈ M.U) (c : I) : ContinuousAt (fun p => M.theta p c) p :=
  ((M.contDiffOn_theta 0 c).continuousOn p hp).continuousAt (M.isOpen_U.mem_nhds hp)

/-- **The parameter `(ã', v')(p) = μ(ã(p), v, x(p))`.** -/
def par (p : (𝓕.PSp N hB) 0) : 𝓕'.T.Par := D.target K' (p, M.x p)

theorem par_apply (p : (𝓕.PSp N hB) 0) (c : I) : M.par p (D.e c) = (D.g c).μ (D.tau K' (p, M.x p) c) := D.target_apply _ c

theorem par_start (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) : M.par p₀ = 𝓕'.parO p₀' := by rw [par, M.start]; exact D.target_start hP hO

theorem contDiffOn_par (m : ℕ) (c' : I') : ContDiffOn ℝ (m + 1) (fun p : (𝓕.PSp N hB) m => (M.par ((𝓕.PSp N hB).toBase m p) c').1) ((𝓕.PSp N hB).toBase m ⁻¹' M.U) := by
  obtain ⟨c, rfl⟩ := D.e.surjective c'
  simp only [par_apply]
  exact fun p hp => ContDiffAt.comp_contDiffWithinAt p (f := fun p : (𝓕.PSp N hB) m => M.theta ((𝓕.PSp N hB).toBase m p) c)
    ((M.contDiffAt_μ _ hp _ (M.mem_V _ hp) c).of_le (by exact_mod_cast le_top)) (M.contDiffOn_theta m c p hp)

/-- **`(ã', v')(p)` is sc-smooth.** -/
theorem isScSmooth_par : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const (∀ c', (𝓕'.S.G c').Param)) M.U fun p c' => (M.par p c').1 :=
  isScSmooth_of_contDiffOn (V := ∀ c', (𝓕'.S.G c').Param) M.isOpen_U fun m => contDiffOn_pi (F' := fun c' => (𝓕'.S.G c').Param).2 fun c' => M.contDiffOn_par m c'

/-- **`φ_p` is on every piece a smooth family of isomorphisms in the parameters `θ(p)`.** -/
theorem smoothIsoAt_theta {p : (𝓕.PSp N hB) 0} (hp : p ∈ M.U) (c : I) :
    SmoothIsoAt (𝓕.S.G c).𝒟 (𝓕'.S.G (D.e c)).𝒟 (fun p => M.theta p c) (fun p => (D.tau K' (p, M.x p) c).1) (fun p => (𝓕'.T.F (D.e c)).a ((D.g c).μ (D.tau K' (p, M.x p) c)))
      (fun p => (D.g c).φ (D.tau K' (p, M.x p) c)) (fun p => (D.g c).inv (D.tau K' (p, M.x p) c)) p :=
  (M.smoothIsoAt p hp _ (M.mem_V p hp) c).comp_map (r := fun p => M.theta p c) (M.continuousAt_theta hp c)

/-- **The isomorphism `φ_p : S_{ã(p)} → S'_{ã'(p)}`** of the disjoint unions: it is `φ_{p,x(p)}` on the pieces, it preserves the punctures and marked points, and it maps `x_z(p)` to `z`. -/
theorem exists_iso {p : (𝓕.PSp N hB) 0} (hp : p ∈ M.U) : ∃ Φ : (multi (𝓕.T.member (𝓕.parO p))).Iso (multi (𝓕'.T.member (M.par p))),
    (∀ c ζ, ∀ q, (D.g c).φ (D.tau K' (p, M.x p) c) ζ = (𝓕'.S.G (D.e c)).𝒟.proj ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p, M.x p) c))) q →
      Φ.φ ⟨c, ζ⟩ = 𝓕'.T.pr (M.par p) (D.e c) q) ∧
    (∀ l, l ≠ PointLabel.extra → Φ.φ '' multiMarks (𝓕.T.member (𝓕.parO p)) l = multiMarks (𝓕'.T.member (M.par p)) l) ∧
    ∀ z : K'.pts, Φ.φ (𝓕.T.pr (𝓕.parO p) _ (D.pt K' hP (M.x p) z)) = 𝓕'.T.pr (M.par p) z.1.1 z.1.2 := by
  choose χ hχ using fun c => (M.germ p hp _ (M.mem_V p hp) c).iso
  let Φ : MultiIso (fun c => domSurf .exponential (markLabel (markedPieces B' P' (D.e c))) (D.tau K' (p, M.x p) c)) (𝓕'.T.member (M.par p)) :=
    .ofPieces D.e fun c => (χ c).trans (surfCast (F := 𝓕'.T.F (D.e c)) (M.par_apply p c).symm)
  have h1 : ∀ c ζ, ∀ q, (D.g c).φ (D.tau K' (p, M.x p) c) ζ = (𝓕'.S.G (D.e c)).𝒟.proj ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p, M.x p) c))) q →
      Φ.1.φ ⟨c, ζ⟩ = 𝓕'.T.pr (M.par p) (D.e c) q := fun c ζ q h => congrArg (Sigma.mk (D.e c))
    ((congrArg (surfCast (F := 𝓕'.T.F (D.e c)) (M.par_apply p c).symm).φ ((hχ c ζ).trans h)).trans (surfCast_proj (F := 𝓕'.T.F (D.e c)) (M.par_apply p c).symm q))
  refine ⟨Φ.1, h1, fun l hl => ?_, fun z => ?_⟩
  · rw [← Φ.2 l]
    refine congrArg (Φ.1.φ '' ·) (Set.ext fun ⟨c, ζ⟩ => ?_)
    have h2 : (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) '' ((markedPieces B P c).P l) =
        (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) '' (ptOf (D.y c) (D.xiOf K' (M.x p) c) '' {i | markLabel (markedPieces B' P' (D.e c)) i = l}) := by
      rw [← D.image_label c hl]
      refine congrArg _ (image_congr fun i hi => (D.ptOf_label hP (M.x p) c ?_).symm)
      rw [show markLabel (markedPieces B' P' (D.e c)) i = l from hi]; exact hl
    exact Set.ext_iff.1 h2 ζ
  · have h2 := h1 _ _ _ (M.apply p hp _ (M.mem_V p hp) _ (D.idx K' hP z))
    rw [D.ptOf_idx K' hP] at h2
    refine h2.trans ?_
    exact congrArg (fun z : (NodedSurface.sigma Y').S => 𝓕'.T.pr (M.par p) z.1 z.2) (pre_eq D.e z.1)

/-- **The map `w_p ∘ φ_p⁻¹` satisfies the constraints of `Ψ'`**, with the averages over the points `φ_p⁻¹(υ)`. -/
theorem sat {p : (𝓕.PSp N hB) 0} (hp : p ∈ M.U) (z : K'.pts) :
    (K'.type z.1).Sat ((𝓕.gval L β p _ ((𝓕.S.G _).𝒟.proj _ (D.pt K' hP (M.x p) z))).1, Θ (𝓕.gval L β p _ ((𝓕.S.G _).𝒟.proj _ (D.pt K' hP (M.x p) z))).2) (D.mean A' (p, M.x p) (flo hB' z.1)) :=
  ((K'.type z.1).sat_iff_eqn (M.src p hp _ (M.mem_V p hp) z)).2 (congrFun ((M.zero_iff p hp _ (M.mem_V p hp)).2 rfl) z)

/-- **`φ_{p₀} = φ₀`.** -/
theorem start_apply (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (c : I) {y : (Y c).S} {q : (Y' (D.e c)).S} (hq : q ∈ (𝓕'.S.G (D.e c)).𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)))
    (h : S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c y) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) q) :
    (D.g c).φ (D.tau K' (p₀, M.x p₀) c) ((𝓕.S.G c).𝒟.proj _ y) = (𝓕'.S.G (D.e c)).𝒟.proj ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p₀, M.x p₀) c))) q := by
  rw [M.start]; exact D.start_apply hP hO c hq h

end MovedPoints

end BuildingFamily

end SFT
