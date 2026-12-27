import SFT.Perturbation.LevelSmoothMaps

/-!
# The positions of the points given by constraints

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10 and Lecture 12.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13.

Let `X`, `X'` be two charts of the space of buildings and `Φ₀` an isomorphism from the building at the centre of `X` to an element of `X'`.  The additional points of `X'`, which are the points where the
map satisfies the constraints of `X'`, have positions `x(p)` on the element with the parameter `p` in `X`, for `p` near the centre (`BuildingFamily.MovedPoints`).

* `eventually_fn_eq_conF`: near the centre the function `E'(p, ξ)` which defines `x(p)` is `conF ((ã(p), v), ξ) ũ`: it depends on the parameters `(ã(p), v)` and on `ũ` on a compact part of the core.
* **`exists_levelSmooth_moved`**: `x(p) = Ξ((ã(p), v), ũ)` near the centre, where `Ξ` satisfies `LevelSmoothOn`.
* **`exists_levelSmooth_points`**: this for two charts of the space of buildings.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section Moved

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}
  {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F₀'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0} {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} {D : MoveData S} {A' : Anchors B'} {ℛ' : RN N' → RN N'}
  {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} {hP : ↑K'.pts ⊆ P'} {Φ : ∀ υ : (NodedSurface.sigma Y').S, D.WSp (preC D.e υ) → (Y (preC D.e υ)).S}
  [∀ c, Fintype (markedPieces B' P' c).marks]

/-- **Near an element without gluing the function `E'(p, ξ)` is `conF`**: it is given by the parameters `(ã(p), v)`, by `ξ` and by `ũ` on the core. -/
theorem eventually_fn_eq_conF {v₀ : (ZSp δ hB N) 0} (h₀ : p₀.1 = (0, 0, v₀)) (hβ : IsCutoff β) (hΘ : ContDiff ℝ ∞ Θ) (hp : GlueReg p₀.1) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O)
    (hΦ : D.IsLift (A' := A') Φ) (hs : ∀ z : K'.pts, Θ (repVal 𝓕.𝔅 L β p₀.1 ⟨_, D.yz K' hP z⟩).2 ∈ (K'.type z.1).C.ψ.source) :
    ∀ᶠ q in 𝓝 (p₀, D.xi0 K' hP), D.fn K' hP q = conF D K' hP Φ (𝓕.famPar q.1, q.2) (mapOf δ 𝓕.𝔅 L hB q.1.1.2.2) := by
  have hreg := D.eventually_isReg hP hβ hΘ hp hO hΦ hs
  have r0 := hreg.self_of_nhds
  have hx : ContinuousAt (fun q : (𝓕.PSp N hB) 0 × (K'.pts → E2) => q.1.1) (p₀, D.xi0 K' hP) := (continuous_fst.comp continuous_fst).continuousAt
  have h1 : ∀ᶠ q in 𝓝 (p₀, D.xi0 K' hP), ∀ z : K'.pts, tShift (-gluedShift q.1.1.1 (D.fz hP z)) (repVal 𝓕.𝔅 L β q.1.1 ⟨_, D.pt K' hP q.2 z⟩) =
      mapOf δ 𝓕.𝔅 L hB q.1.1.2.2 ⟨_, D.pt K' hP q.2 z⟩ := eventually_all.2 fun z => by
    have hq : ContinuousAt (fun q : (𝓕.PSp N hB) 0 × (K'.pts → E2) => D.pt K' hP q.2 z) (p₀, D.xi0 K' hP) := by
      rw [ContinuousAt, show D.pt K' hP (p₀, D.xi0 K' hP).2 z = D.yz K' hP z from D.pt_xi0 K' hP z]; exact D.tendsto_pt hP z
    exact eventually_repVal_eq hβ hx h₀ hq (r0.off z) (r0.floor z).symm
  have h2 : ∀ᶠ q in 𝓝 (p₀, D.xi0 K' hP), ∀ z : K'.pts, ∀ υ ∈ A'.Υ (flo hB' z.1), tShift (-gluedShift q.1.1.1 (D.fz hP z)) (repVal 𝓕.𝔅 L β q.1.1 ⟨_, Φ υ (D.w K' q _)⟩) =
      mapOf δ 𝓕.𝔅 L hB q.1.1.2.2 ⟨_, Φ υ (D.w K' q _)⟩ := eventually_all.2 fun z => (Finset.eventually_all _).2 fun υ hυ => by
    have hq : ContinuousAt (fun q : (𝓕.PSp N hB) 0 × (K'.pts → E2) => Φ υ (D.w K' q (preC D.e υ))) (p₀, D.xi0 K' hP) :=
      ContinuousAt.comp (g := Φ υ) (r0.lift _ υ hυ).continuousAt (D.contDiffAt_w K' 0 (q := (p₀, D.xi0 K' hP)) hp.mem _).continuousAt
    refine eventually_repVal_eq hβ hx h₀ hq (r0.lift_off _ υ hυ) ?_
    have h3 := r0.lift_floor z υ hυ
    rw [show (p₀, D.xi0 K' hP).1.1.1 = 0 from congrArg Prod.fst h₀] at h3
    have h4 : ∀ x, floorIndex (0 : Fin B.top → ℝ) (B.floor x) = B.floor x := fun x => floorIndex_const_zero (hB.floor_le x)
    exact (h4 _).symm.trans (h3.trans (h4 _))
  filter_upwards [hreg, h1, h2] with q a0 a1 a2
  rw [a0.fn_eq D hP hβ]
  funext z
  unfold MoveData.loc conF
  rw [a1 z, Finset.sum_congr rfl fun υ hυ => congrArg Prod.fst (a2 z υ hυ)]
  rfl

/-- The base point lies in the domain of the equations, for a suitable compact set in the complement of the punctures and nodal points. -/
theorem exists_compact_conReg (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hΦ : D.IsLift (A' := A') Φ) (r0 : D.IsReg K' hP Φ (p₀, D.xi0 K' hP)) :
    ∃ K : Set (NodedSurface.sigma Y).S, IsCompact K ∧ (∀ x ∈ K, x ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts) ∧ (𝓕.famPar p₀, D.xi0 K' hP) ∈ conReg D K' hP Φ K := by
  have := ChartedSpace.locallyCompactSpace E2 (NodedSurface.sigma Y).S
  have ho : IsOpen (B.punct ∪ (NodedSurface.sigma Y).nodalPts)ᶜ := ((hB.finite_punct).union (NodedSurface.sigma Y).finite_nodalPts).isClosed.isOpen_compl
  let b₀ : ConPar D K' := (𝓕.famPar p₀, D.xi0 K' hP)
  let T : Set (NodedSurface.sigma Y).S := range (fun z => conPtAt D K' hP b₀ z) ∪ ⋃ i, (fun υ => ancPtAt D K' Φ b₀ υ) '' (A'.Υ i : Set (NodedSurface.sigma Y').S)
  have hT : T.Finite := (finite_range _).union (finite_iUnion fun i => (A'.Υ i).finite_toSet.image _)
  have hTs : T ⊆ (B.punct ∪ (NodedSurface.sigma Y).nodalPts)ᶜ := by
    rintro x (⟨z, rfl⟩ | hx)
    · exact r0.off z
    · obtain ⟨i, υ, hυ, rfl⟩ := mem_iUnion.1 hx
      exact r0.lift_off i υ hυ
  obtain ⟨K, hK, hTK, hKs⟩ := exists_compact_between hT.isCompact ho hTs
  refine ⟨K, hK, fun x hx => hKs hx, mem_interior_iff_mem_nhds.2 ?_⟩
  have hw : ∀ c, Tendsto (fun b : ConPar D K' => ((b.1 c, D.xiOf K' b.2 c) : D.WSp c)) (𝓝 b₀) (𝓝 ((𝓕.parO p₀ c).1, ptZero (D.y c))) := fun c => by
    rw [← D.w_base K' hP hO]; exact (contDiff_wOf D K' c).continuous.continuousAt
  have k1 : ∀ᶠ b in 𝓝 b₀, ∀ z, conPtAt D K' hP b z ∈ K ∧ b.2 z ∈ (chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).target := eventually_all.2 fun z => by
    have a1 : ContinuousAt (chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).symm (b₀.2 z) :=
      (chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).continuousAt_symm (r0.chart z)
    have a0 : ContinuousAt (fun b : ConPar D K' => b.2 z) b₀ := ((continuous_apply z).comp continuous_snd).continuousAt
    have a2 : ContinuousAt (fun b : ConPar D K' => conPtAt D K' hP b z) b₀ :=
      ContinuousAt.comp (g := fun y : (Y (preC D.e z.1)).S => (⟨_, y⟩ : (NodedSurface.sigma Y).S)) (contMDiff_sigmaMk' (k := ∞) _).continuous.continuousAt
        (ContinuousAt.comp (f := fun b : ConPar D K' => b.2 z) a1 a0)
    exact (a2.eventually (mem_interior_iff_mem_nhds.1 (hTK (Or.inl ⟨z, rfl⟩)))).and (a0.eventually ((chartAt (H := E2) (M := (Y (preC D.e z.1)).S) (D.yz K' hP z)).open_target.mem_nhds (r0.chart z)))
  have k2 : ∀ᶠ b in 𝓝 b₀, ∀ i, ∀ υ ∈ A'.Υ i, ancPtAt D K' Φ b υ ∈ K ∧ ContMDiffAt 𝓘(ℝ, D.WSp (preC D.e υ)) 𝓘(ℝ, E2) ∞ (Φ υ) (b.1 _, D.xiOf K' b.2 _) :=
    eventually_all.2 fun i => (Finset.eventually_all _).2 fun υ hυ => by
      have a2 : ContinuousAt (fun b : ConPar D K' => ancPtAt D K' Φ b υ) b₀ :=
        ContinuousAt.comp (g := fun y : (Y (preC D.e υ)).S => (⟨_, y⟩ : (NodedSurface.sigma Y).S)) (contMDiff_sigmaMk' (k := ∞) _).continuous.continuousAt
          (ContinuousAt.comp (f := fun b : ConPar D K' => ((b.1 _, D.xiOf K' b.2 _) : D.WSp (preC D.e υ))) (r0.lift i υ hυ).continuousAt (contDiff_wOf D K' _).continuous.continuousAt)
      exact (a2.eventually (mem_interior_iff_mem_nhds.1 (hTK (Or.inr (mem_iUnion.2 ⟨i, υ, hυ, rfl⟩))))).and ((hw _).eventually (hΦ.smooth i υ hυ))
  exact k1.and k2

/-- **The positions of the points given by constraints are smooth on every level, together with all changes of the domain**: near an element `p₀` without gluing the moved points are
`x(p) = Ξ((ã(p), v), ũ)`, where `Ξ` satisfies `LevelSmoothOn` for a compact part `K` of the core. -/
theorem exists_levelSmooth_moved (M : MovedPoints D K' hP) {v₀ : (ZSp δ hB N) 0} (h₀ : p₀.1 = (0, 0, v₀)) (hβ : IsCutoff β) (hβ' : IsCutoff β') (hΘ : ContDiff ℝ ∞ Θ)
    {g' : ∀ c, MovingGerm (𝓕'.T.F c)} (hp' : GlueReg p₀'.1) (good : 𝓕'.GoodAt K' β' g' p₀') (hA : ∀ i, ∀ υ ∈ A'.Υ i, υ.2 ∉ (𝓕'.S.G υ.1).𝒟.union) (hsat : K'.Sat L' hB' p₀'.1.2.2) :
    ∃ (K : Set (NodedSurface.sigma Y).S) (𝒰 : Set ((∀ c, (𝓕.S.G c).Param) × ((NodedSurface.sigma Y).S → ℝ × RN N)))
      (Ξ : (∀ c, (𝓕.S.G c).Param) → ((NodedSurface.sigma Y).S → ℝ × RN N) → (K'.pts → E2)),
      IsCompact K ∧ (∀ x ∈ K, x ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts) ∧ LevelSmoothOn K 𝒰 Ξ ∧
      ∀ᶠ p in 𝓝 p₀, (𝓕.famPar p, mapOf δ 𝓕.𝔅 L hB p.1.2.2) ∈ 𝒰 ∧ M.x p = Ξ (𝓕.famPar p) (mapOf δ 𝓕.𝔅 L hB p.1.2.2) := by
  have hp := M.glue p₀ M.mem_U
  have hO := M.param p₀ M.mem_U
  obtain ⟨Φ, hΦ⟩ := D.exists_isLift hA
  have hs := D.src_yz hP hβ' hp' good
  have r0 := (D.eventually_isReg hP hβ hΘ hp hO hΦ hs).self_of_nhds
  have hfn := eventually_fn_eq_conF h₀ hβ hΘ hp hO hΦ hs
  obtain ⟨K, hK, hKs, hreg⟩ := exists_compact_conReg hO hΦ r0
  have hF := levelSmoothOn_conF D K' hP Φ hΘ K
  set b₀ := 𝓕.famPar p₀
  set u₀ := mapOf δ 𝓕.𝔅 L hB p₀.1.2.2 with hu₀
  have hfam : IsFam K 1 (fun p : (𝓕.PSp N hB) 0 => 𝓕.famPar p) (fun p => mapOf δ 𝓕.𝔅 L hB p.1.2.2) p₀ := isFam_chart 𝓕 L 0 hKs (p := p₀) hp.mem
  have hu : ∀ x ∈ K, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN N) 1 u₀ x := fun x hx =>
    ContMDiffAt.comp (I' := 𝓘(ℝ, (𝓕.PSp N hB) 0).prod 𝓘(ℝ, E2)) (g := fun q : (𝓕.PSp N hB) 0 × (NodedSurface.sigma Y).S => mapOf δ 𝓕.𝔅 L hB q.1.1.2.2 q.2) (f := fun x => (p₀, x)) x
      (hfam.map x hx) (contMDiffAt_const.prodMk contMDiffAt_id)
  have hm : ((b₀, D.xi0 K' hP), u₀) ∈ conDom D K' hP Φ K := by
    refine ⟨hreg, fun z => ?_⟩
    have a1 := (eventually_repVal_eq (𝔅 := 𝓕.𝔅) (L := L) hβ (x := fun _ : ℝ => p₀.1) (z₀ := 0) continuousAt_const h₀ (q := fun _ => D.pt K' hP (D.xi0 K' hP) z) continuousAt_const (r0.off z)
      (f := D.fz hP z) (r0.floor z).symm).self_of_nhds
    have a2 := r0.src z
    change Θ (mapOf δ 𝓕.𝔅 L hB p₀.1.2.2 ⟨_, D.pt K' hP (D.xi0 K' hP) z⟩).2 ∈ _
    rw [← a1]; exact a2
  have hι : Tendsto (fun ξ : K'.pts → E2 => (p₀, ξ)) (𝓝 (D.xi0 K' hP)) (𝓝 (p₀, D.xi0 K' hP)) := (Continuous.prodMk_right p₀).continuousAt
  have h0 : conF D K' hP Φ (b₀, D.xi0 K' hP) u₀ = 0 := hfn.self_of_nhds.symm.trans (D.fn_start hP hβ hβ' hΘ hp hO hp' good hA hsat)
  -- the derivative
  have hd : DifferentiableAt ℝ (fun ξ => conF D K' hP Φ (b₀, ξ) u₀) (D.xi0 K' hP) := by
    have a1 : IsFam K 1 (fun ξ : K'.pts → E2 => (b₀, ξ)) (fun _ => u₀) (D.xi0 K' hP) :=
      ⟨contDiffAt_const.prodMk contDiffAt_id, fun x hx => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := u₀) (D.xi0 K' hP, x) (hu x hx) contMDiffAt_snd⟩
    exact (hF.contDiffAt le_rfl a1 hm).differentiableAt (by simp)
  have hb : Bijective (fderiv ℝ (fun ξ => conF D K' hP Φ (b₀, ξ) u₀) (D.xi0 K' hP)) := by
    have a1 : (fun ξ => conF D K' hP Φ (b₀, ξ) u₀) =ᶠ[𝓝 (D.xi0 K' hP)] fun ξ => D.fn K' hP (p₀, ξ) := (hι.eventually hfn).mono fun ξ h => h.symm
    rw [a1.fderiv_eq]
    exact D.bijective_fderiv_fn hP hβ hβ' hΘ hp hO hp' good hA
  let e : (K'.pts → E2) ≃L[ℝ] ∀ z : K'.pts, (K'.type z.1).tgt :=
    (LinearEquiv.ofBijective (fderiv ℝ (fun ξ => conF D K' hP Φ (b₀, ξ) u₀) (D.xi0 K' hP) : (K'.pts → E2) →ₗ[ℝ] _) hb).toContinuousLinearEquiv
  have he : HasFDerivAt (fun ξ => conF D K' hP Φ (b₀, ξ) u₀) (e : (K'.pts → E2) →L[ℝ] ∀ z : K'.pts, (K'.type z.1).tgt) (D.xi0 K' hP) := by
    have a1 : (e : (K'.pts → E2) →L[ℝ] ∀ z : K'.pts, (K'.type z.1).tgt) = fderiv ℝ (fun ξ => conF D K' hP Φ (b₀, ξ) u₀) (D.xi0 K' hP) := by ext1 v; rfl
    rw [a1]; exact hd.hasFDerivAt
  obtain ⟨ε, ⟨hε, -⟩, hε0⟩ := ((eventually_mem_solSet hF hu hm h0 he).and self_mem_nhdsWithin).exists
  have hs' := levelSmoothOn_sol hF (isCompact_closedBall (D.xi0 K' hP) ε)
  refine ⟨K, _, _, hK, hKs, hs', ?_⟩
  have hx : Tendsto M.x (𝓝 p₀) (𝓝 (D.xi0 K' hP)) := by
    have a1 : ContinuousAt M.x p₀ := ((M.contDiffOn 0).continuousOn p₀ M.mem_U).continuousAt (M.isOpen_U.mem_nhds M.mem_U)
    rw [ContinuousAt, M.start] at a1; exact a1
  have hpx : Tendsto (fun p => (p, M.x p)) (𝓝 p₀) (𝓝 (p₀, D.xi0 K' hP)) := tendsto_id.prodMk_nhds hx
  filter_upwards [hs'.dom.isOpen hfam hε, hx.eventually (closedBall_mem_nhds _ hε0), hpx.eventually hfn, M.isOpen_U.mem_nhds M.mem_U] with p a1 a2 a3 a4
  exact ⟨a1, (eq_sol a1 a2 (a3.symm.trans ((M.zero_iff p a4 _ (M.mem_V p a4)).2 rfl))).symm⟩

end Moved

/-! ## Two charts of the space of buildings -/

/-- **The positions of the additional points of a chart `X'` on the elements near the centre of a chart `X`** are functions `Ξ((ã(p), v), ũ)`, where `Ξ` satisfies `LevelSmoothOn` for a compact part of
the core of `X`. -/
theorem exists_levelSmooth_points [T2Space Q] [CompactSpace Q] {X X' : ChartData δ} [∀ c, Fintype (markedPieces X'.B X'.P c).marks] {p₀' : X'.Sp 0} (hp' : p₀' ∈ X'.O)
    (Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')) :
    ∃ (Θ : RN X.N → RN X'.N) (S : StartIso X.𝓕 X'.𝓕 X.L X'.L X.β X'.β Θ X.center p₀') (D : MoveData S) (M : MovedPoints D X'.K X'.pts_subset)
      (K : Set (NodedSurface.sigma X.Y).S) (𝒰 : Set ((∀ c, (X.𝓕.S.G c).Param) × ((NodedSurface.sigma X.Y).S → ℝ × RN X.N)))
      (Ξ : (∀ c, (X.𝓕.S.G c).Param) → ((NodedSurface.sigma X.Y).S → ℝ × RN X.N) → (X'.K.pts → E2)),
      (∀ c y c' y', Φ₀.φ.φ (X.pr X.center ⟨c, y⟩) = X'.pr p₀' ⟨c', y'⟩ ↔ S.ψ.φ (X.𝓕.T.pr (X.𝓕.parO X.center) c y) = X'.𝓕.T.pr (X'.𝓕.parO p₀') c' y') ∧
      IsCompact K ∧ (∀ x ∈ K, x ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) ∧ LevelSmoothOn K 𝒰 Ξ ∧
      ∀ᶠ p in 𝓝 X.center, (X.𝓕.famPar p, mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2) ∈ 𝒰 ∧ M.x p = Ξ (X.𝓕.famPar p) (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2) := by
  obtain ⟨Θ, S, D, h1, -, h3, ⟨M⟩⟩ := ChartData.exists_movedPoints X.center_mem hp' Φ₀
  obtain ⟨K, 𝒰, Ξ, h4⟩ := exists_levelSmooth_moved M (v₀ := X.v₀) rfl X.hβ X'.hβ h1 (.of_mem (ChartData.mem_glueDom hp')) (ChartData.goodAt hp') X'.anchor_off (ChartData.sat hp')
  exact ⟨Θ, S, D, M, K, 𝒰, Ξ, h3, h4⟩

end SFT.Perturbation
