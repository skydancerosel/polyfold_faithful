import SFT.Building.CoreSmoothClosed
import SFT.Building.Fullness
import SFT.Building.NearbyUnglued
import SFT.Building.TransitionOrbits
import SFT.Building.TransitionBuildingIso

/-!
# The transition between two charts: the germ of transitions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 10; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 2.19 and 3.13;
blueprint for the stable buildings, 12.1.

* `BuildingFamily.IsTransitionMap`: the properties of the map `f` of 12.1 which determine it: the parameters `(r', ã', v')(p)`, the values `s'(p) ∗ (Id × Θ) ∘ newVal` and the angles.
* **`BuildingFamily.IsTransitionMap.exists_iso`**: the isomorphisms `Ψ(p) → Ψ'(f(p))` for all `p` near `p₀`, for a uniformizing family on the left side.
* **`ChartData.smoothFamilyAt_theta`**: the isomorphisms `φ_p` are a core-smooth family in the parameters `θ(p) = (ã(p), v, x(p))`.
* **`ChartData.hasTransition_of_map`**: the germ of transitions through `Φ₀`, from the map `f`.
* `ChartData.HasTransitionMap`: the existence of the map `f` for all isomorphisms into the chart, with a uniformizing family on the left side. It is a hypothesis in this file (12.1,
  Step 5); it is proved in `TransitionMember.lean` (`ChartData.hasTransitionMap`).
* **`ChartData.HasTransitionMap.hasTransition`**, **`ChartData.HasTransitionMap.hasFamilyTransition`**: the transitions in the two forms; **`polyfoldData_of_maps`**: the data of the polyfold of stable
  buildings.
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
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. The map `f` and the isomorphisms over it -/

namespace BuildingFamily

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S} {𝓕 : BuildingFamily B P F₀} {N : ℕ}
  {L : BaseLoops B N} {β : ℝ → ℝ} {X' : ChartData δ} [∀ c, Fintype (markedPieces X'.B X'.P c).marks] {Θ : RN N → RN X'.N} {p₀ : (𝓕.PSp N hB) 0} {p₀' : X'.Sp 0}
  {S : StartIso 𝓕 X'.𝓕 L X'.L β X'.β Θ p₀ p₀'} {D : MoveData S} {M : MovedPoints D X'.K X'.pts_subset}

/-- **The map `f` of 12.1** on a neighbourhood `O` of `p₀`: `f(p)` has the parameters `(r', ã', v')(p)` and the values `s'(p) ∗ (Id × Θ) ∘ newVal`, and at the interfaces with `r'_j(p₀') = 0` the angles
which correspond under `φ_p`; it lies in `O'` if the values of `w_p` lie in the hypersurface. -/
structure IsTransitionMap (T : M.Heights X'.lam) (O : Set ((𝓕.PSp N hB) 0)) (f : (𝓕.PSp N hB) 0 → X'.Sp 0) : Prop where
  isOpen : IsOpen O
  mem : p₀ ∈ O
  sub : O ⊆ T.W
  start : f p₀ = p₀'
  smooth : IsScSmooth (E := 𝓕.PSp N hB) (F := X'.Sp) (O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) f
  angle : ∀ (c : I) (y : nodalPts (X'.Y (D.e c))) (hI : X'.B.IsIface ⟨D.e c, y.1⟩ ⟨D.e c, (partner y).1⟩), p₀'.1.1 (ifaceIdx X'.hB ⟨(_, _), hI⟩) = 0 →
    ∃ (x : nodalPts (Y c)) (hJ : B.IsIface ⟨c, x.1⟩ ⟨c, (partner x).1⟩), ∀ p ∈ O,
      IsNeckAngle (X'.𝓕.S.G (D.e c)).𝒟 (𝓕.S.G c).𝒟 (D.psi c (M.theta p c)) y x (ifPar X'.hB ⟨(_, _), hI⟩ (f p).1.2.2).2.2.2 (ifPar hB ⟨(_, _), hJ⟩ p.1.2.2).2.2.2
  r_eq : ∀ p ∈ O, (∀ m, 0 ≤ p.1.1 m) → (f p).1.1 = M.newR X'.lam p
  par_eq : ∀ p ∈ O, (∀ m, 0 ≤ p.1.1 m) → X'.𝓕.parO (f p) = M.par p
  val_eq : ∀ p ∈ O, (∀ m, 0 ≤ p.1.1 m) → ∀ c q, (⟨D.e c, q⟩ : (NodedSurface.sigma X'.Y).S) ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (f p).1) → (⟨D.e c, q⟩ : (NodedSurface.sigma X'.Y).S) ∉ X'.B.punct →
    glueAt X'.β X'.𝓕.𝔅 X'.L (X'.𝓕.agrees_parO (f p)) (f p).1 ⟨D.e c, q⟩ = ((M.newVal X'.lam p c q).1 + gluedShift (M.newR X'.lam p) (flo X'.hB ⟨D.e c, q⟩), Θ (M.newVal X'.lam p c q).2)
  mem_O : ∀ p ∈ O, (∀ m, 0 ≤ p.1.1 m) → (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 ζ).2 ∈ range L.emb) → f p ∈ X'.O

/-- The angles of `p` and `f(p)` correspond, also at the interfaces which are glued at `p₀`, since these remain glued. -/
theorem IsTransitionMap.anglesMatch {T : M.Heights X'.lam} {O : Set ((𝓕.PSp N hB) 0)} {f : (𝓕.PSp N hB) 0 → X'.Sp 0} (h : IsTransitionMap T O f) {p : (𝓕.PSp N hB) 0} (hp : p ∈ O) (hr : ∀ m, 0 ≤ p.1.1 m) :
    M.AnglesMatch p (f p) := fun c y hI h0 => by
  rw [h.r_eq p hp hr] at h0
  have h1 : p₀'.1.1 (ifaceIdx X'.hB ⟨(_, _), hI⟩) = 0 := by
    rcases h2 : ifaceMatch p₀.1.1 p₀'.1.1 (ifaceIdx X'.hB ⟨(_, _), hI⟩) with _ | l
    · exact absurd h0 (T.newR_pos_of_none (h.sub hp) h2).ne'
    · exact (ifaceMatch_eq_some_iff.1 h2).1
  obtain ⟨x, hJ, h3⟩ := h.angle c y hI h1
  exact ⟨x, hJ, h3 p hp⟩

/-- **The isomorphisms `Ψ(p) → Ψ'(f(p))`** for all `p` near `p₀` with `r(p) ≥ 0`, for which `Ψ(p)` is a building with values in the hypersurface: they are `φ_p`. -/
theorem IsTransitionMap.exists_iso {T : M.Heights X'.lam} {O : Set ((𝓕.PSp N hB) 0)} {f : (𝓕.PSp N hB) 0 → X'.Sp 0} (h : IsTransitionMap T O f) (hβ : IsCutoff β) (hΘ : ∀ q, Θ (L.emb q) = X'.L.emb q)
    (hp₀ : p₀.1 ∈ glueDom hB) :
    ∃ O₁, IsOpen O₁ ∧ p₀ ∈ O₁ ∧ O₁ ⊆ O ∧ ∀ p ∈ O₁, (∀ m, 0 ≤ p.1.1 m) → ∀ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ,
      (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 ζ).2 ∈ range L.emb) →
      ∃ (hp' : f p ∈ X'.O) (Ψ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (X'.glued (f p) hp')), ∀ c y q,
        Ψ.φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, y⟩) = X'.pr (f p) ⟨D.e c, q⟩ ↔
          (D.g c).inv (D.tau X'.K (p, M.x p) c) (M.tgtPr p c q) = (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) y := by
  have h1 : ∀ᶠ p : (𝓕.PSp N hB) 0 in 𝓝 p₀, p.1 ∈ glueOpen hB := ((isOpen_glueOpen hB).preimage continuous_fst).mem_nhds hp₀.1
  obtain ⟨O₁, a1, a2, a3⟩ := _root_.mem_nhds_iff.1 ((h.isOpen.eventually_mem h.mem).and (h1.and T.eventually_floor))
  refine ⟨O₁, a2, a3, fun p hp => (a1 hp).1, fun p hp hr hb hv => ?_⟩
  obtain ⟨b1, b2, b3⟩ := a1 hp
  have hpg : p.1 ∈ glueDom hB := ⟨b2, hr⟩
  have hp' := h.mem_O p b1 hr hv
  obtain ⟨Ψ, hΨ⟩ := T.exists_buildingIso (β' := X'.β) hβ hΘ (h.sub b1) hpg (b3 hpg) (p' := f p) (ChartData.mem_glueDom hp') (ChartData.goodAt hp').param (h.r_eq p b1 hr) (h.par_eq p b1 hr)
    (h.val_eq p b1 hr) hv (h.anglesMatch b1 hr) hb (ChartData.isBuilding hp')
  exact ⟨hp', Ψ, hΨ⟩

end BuildingFamily

namespace ChartData

variable {X X' : ChartData δ}

/-! ## 2. The isomorphisms `φ_p` are a core-smooth family -/

section Family

variable [∀ c, Fintype (markedPieces X'.B X'.P c).marks] {p₀ : X.Sp 0} {p₀' : X'.Sp 0} {Θ : RN X.N → RN X'.N}
  {S : BuildingFamily.StartIso X.𝓕 X'.𝓕 X.L X'.L X.β X'.β Θ p₀ p₀'} {D : BuildingFamily.MoveData S} (M : BuildingFamily.MovedPoints D X'.K X'.pts_subset)

/-- **The isomorphisms `φ_p` are a core-smooth family** in the parameters `θ(p) = (ã(p), v, x(p))_c`, along every map `t ↦ r(t)` into the parameters which is continuous at `t₀`, if the parameters
`(ã', v')` of `p'(t)` are those of the transition. -/
theorem smoothFamilyAt_theta {T : Type*} [TopologicalSpace T] {t₀ : T} {r : T → X.Sp 0} {p' : T → X'.Sp 0} (hr : ContinuousAt r t₀) (hrU : r t₀ ∈ M.U) (hpar : ∀ᶠ t in 𝓝 t₀, X'.𝓕.parO (p' t) = M.par (r t))
    {R : T → (NodedSurface.sigma X.Y).S → (NodedSurface.sigma X'.Y).S → Prop}
    (hR : ∀ᶠ t in 𝓝 t₀, ∀ c y q, (D.g c).inv (D.tau X'.K (r t, M.x (r t)) c) (M.tgtPr (r t) c q) = (X.𝓕.S.G c).𝒟.proj (X.𝓕.T.plumb (X.𝓕.parO (r t)) c) y → R t ⟨c, y⟩ ⟨D.e c, q⟩) :
    SmoothFamilyAt (fun t => M.theta (r t)) r p' R t₀ := by
  refine ⟨D.e, fun c => ?_⟩
  have h1 := ((M.smoothIsoAt_theta hrU c).comp_map (r := r) hr).change (θ' := fun t => M.theta (r t)) (π := fun w : ∀ c, D.WSp c => w c) (ContinuousLinearMap.proj (R := ℝ) (φ := fun c => D.WSp c) c).contDiff fun _ => rfl
  -- the maps for the parameters of `p'(t)`
  have key : ∀ t, ∃ (φ : (X.disks c).Glued (gpar (r t) c).toPlumbing → (X'.disks (D.e c)).Glued (gpar (p' t) (D.e c)).toPlumbing)
      (ψ : (X'.disks (D.e c)).Glued (gpar (p' t) (D.e c)).toPlumbing → (X.disks c).Glued (gpar (r t) c).toPlumbing), X'.𝓕.parO (p' t) = M.par (r t) →
        (∀ y q, (D.g c).φ (D.tau X'.K (r t, M.x (r t)) c) ((X.disks c).proj _ y) = M.tgtPr (r t) c q ↔ φ ((X.disks c).proj _ y) = (X'.disks (D.e c)).proj _ q) ∧
        ∀ q y, (D.g c).inv (D.tau X'.K (r t, M.x (r t)) c) (M.tgtPr (r t) c q) = (X.disks c).proj _ y ↔ ψ ((X'.disks (D.e c)).proj _ q) = (X.disks c).proj _ y := fun t => by
    by_cases h : X'.𝓕.parO (p' t) = M.par (r t)
    · have h2 : ∀ o, o = (D.g c).μ (D.tau X'.K (r t, M.x (r t)) c) → ∃ (φ : (X.disks c).Glued (gpar (r t) c).toPlumbing → (X'.disks (D.e c)).Glued ((X'.𝓕.T.F (D.e c)).a o).toPlumbing)
          (ψ : (X'.disks (D.e c)).Glued ((X'.𝓕.T.F (D.e c)).a o).toPlumbing → (X.disks c).Glued (gpar (r t) c).toPlumbing),
          (∀ y q, (D.g c).φ (D.tau X'.K (r t, M.x (r t)) c) ((X.disks c).proj _ y) = M.tgtPr (r t) c q ↔ φ ((X.disks c).proj _ y) = (X'.disks (D.e c)).proj _ q) ∧
          ∀ q y, (D.g c).inv (D.tau X'.K (r t, M.x (r t)) c) (M.tgtPr (r t) c q) = (X.disks c).proj _ y ↔ ψ ((X'.disks (D.e c)).proj _ q) = (X.disks c).proj _ y := by
        rintro _ rfl
        exact ⟨(D.g c).φ (D.tau X'.K (r t, M.x (r t)) c), (D.g c).inv (D.tau X'.K (r t, M.x (r t)) c), fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
      obtain ⟨φ, ψ, h3⟩ := h2 (X'.𝓕.parO (p' t) (D.e c)) ((congrFun h (D.e c)).trans (M.par_apply (r t) c))
      exact ⟨φ, ψ, fun _ => h3⟩
    · exact ⟨fun _ => (X'.disks (D.e c)).proj _ (dom_nonempty (𝒟 := X'.disks (D.e c)) (c := (gpar (p' t) (D.e c)).toPlumbing)).some,
        fun _ => (X.disks c).proj _ (dom_nonempty (𝒟 := X.disks c) (c := (gpar (r t) c).toPlumbing)).some, fun h' => absurd h' h⟩
  choose φ ψ hφ using key
  have hU : ∀ᶠ t in 𝓝 t₀, r t ∈ M.U := hr.eventually (M.isOpen_U.mem_nhds hrU)
  refine ⟨φ, ψ, h1.congr (Eventually.of_forall fun _ => rfl) ?_ ?_ ?_, ?_⟩
  · filter_upwards [hpar] with t ht
    exact congrArg (X'.𝓕.T.F (D.e c)).a ((congrFun ht (D.e c)).trans (M.par_apply (r t) c))
  · filter_upwards [hpar] with t ht y q h using ((hφ t ht).1 y q).1 h
  · filter_upwards [hpar] with t ht q y h using ((hφ t ht).2 q y).1 h
  · filter_upwards [hpar, hU, hR] with t ht htU hRt
    have a1 := PtGerm.inv_apply (D.g c) (M.germ (r t) htU _ (M.mem_V _ htU) c)
    have a2 : ∀ y q, φ t ((X.disks c).proj _ y) = (X'.disks (D.e c)).proj _ q → (D.g c).inv (D.tau X'.K (r t, M.x (r t)) c) (M.tgtPr (r t) c q) = (X.disks c).proj _ y := fun y q h =>
      (congrArg _ (((hφ t ht).1 y q).2 h)).symm.trans (a1.1 _)
    refine ⟨fun ζ => ?_, fun y _ q _ h => hRt c y q (a2 y q h)⟩
    obtain ⟨y, -, rfl⟩ := GluingRel.exists_rep (G := (X.disks c).plumb _) ζ
    obtain ⟨q, -, hq⟩ := GluingRel.exists_rep (G := (X'.disks (D.e c)).plumb _) (φ t ((X.disks c).proj _ y))
    exact (congrArg (ψ t) hq.symm).trans (((hφ t ht).2 q y).1 (a2 y q hq.symm))

end Family

/-! ## 3. The germ of transitions through `Φ₀` -/

/-- **The transition between two charts** (12.1), from the map `f`: the isomorphisms are `φ_p`, `Φ_{p₀} = Φ₀`, and they are a core-smooth family in the parameters `θ(p) = (ã(p), v, x(p))`. -/
theorem hasTransition_of_map [∀ c, Fintype (markedPieces X'.B X'.P c).marks] {p₀ : X.Sp 0} {p₀' : X'.Sp 0} (hp : p₀ ∈ X.O) (hp' : p₀' ∈ X'.O) (Φ₀ : Building.Iso (glued p₀ hp) (glued p₀' hp'))
    {Θ : RN X.N → RN X'.N} (hΘ : ∀ q, Θ (X.L.emb q) = X'.L.emb q) {S : BuildingFamily.StartIso X.𝓕 X'.𝓕 X.L X'.L X.β X'.β Θ p₀ p₀'} {D : BuildingFamily.MoveData S}
    (hS : ∀ c y c' y', Φ₀.φ.φ (X.pr p₀ ⟨c, y⟩) = X'.pr p₀' ⟨c', y'⟩ ↔ S.ψ.φ (X.𝓕.T.pr (X.𝓕.parO p₀) c y) = X'.𝓕.T.pr (X'.𝓕.parO p₀') c' y')
    {M : BuildingFamily.MovedPoints D X'.K X'.pts_subset} {T : M.Heights X'.lam} {O : Set (X.Sp 0)} {f : X.Sp 0 → X'.Sp 0} (h : BuildingFamily.IsTransitionMap T O f) : HasTransition hp hp' Φ₀ := by
  obtain ⟨N, n1, n2, n3, n4⟩ := h.exists_iso X.hβ hΘ (mem_glueDom hp)
  have n5 : ∀ p : ↥(X.O ∩ N), ∃ (hq : f p.1 ∈ X'.O) (Ψ : Building.Iso (glued p.1 p.2.1) (glued (f p.1) hq)), ∀ c y q, Ψ.φ.φ (X.pr p.1 ⟨c, y⟩) = X'.pr (f p.1) ⟨D.e c, q⟩ ↔
      (D.g c).inv (D.tau X'.K (p.1, M.x p.1) c) (M.tgtPr p.1 c q) = (X.𝓕.S.G c).𝒟.proj (X.𝓕.T.plumb (X.𝓕.parO p.1) c) y := fun p =>
    n4 p.1 p.2.2 (r_nonneg p.2.1) (isBuilding p.2.1) (mem_range p.2.1)
  choose hf Φ hΦ using n5
  have hNU : N ⊆ M.U := n3.trans (h.sub.trans T.sub)
  refine ⟨N, f, ∀ c, D.WSp c, inferInstance, inferInstance, inferInstance, M.theta, n1, n2, h.smooth.of_subset (isScDomain_quad n1) (inter_subset_inter_left _ n3),
    M.isScSmooth_theta.of_subset (isScDomain_quad n1) (inter_subset_left.trans hNU), h.start, fun p hpN => hf ⟨p, hpN⟩, Φ, ?_, fun p => ?_⟩
  · rintro ⟨p, h1, h2⟩ rfl ⟨c, y⟩ hy ⟨c', y'⟩ hy' h3
    have h4 := (hS _ _ _ _).1 h3
    obtain rfl : D.e c = c' := congrArg Sigma.fst ((D.eq c _).symm.trans h4)
    refine (hΦ ⟨p, h1, h2⟩ c y y').2 ?_
    have h5 := M.start_apply (goodAt hp).param c ((BuildingFamily.mem_dom_iff_member (.of_mem (mem_glueDom hp')) (goodAt hp').param).1 hy') h4
    exact (congrArg _ h5).symm.trans ((PtGerm.inv_apply (D.g c) (M.germ p (hNU h2) _ (M.mem_V p (hNU h2)) c)).1 _)
  · exact smoothFamilyAt_theta M (r := fun p : ↥(X.O ∩ N) => p.1) (p' := fun p => f p.1) continuous_subtype_val.continuousAt (hNU p.2.2)
      (Eventually.of_forall fun p => h.par_eq p.1 (n3 p.2.2) (r_nonneg p.2.1)) (Eventually.of_forall fun p c y q h1 => (hΦ p c y q).2 h1)

/-! ## 4. The two forms of the transitions -/

/-- **The existence of the map `f` of 12.1** into the chart `X'`: for a uniformizing family `𝓕` of the domain of a building with ambient loops `L` and a cut-off function `β`, every isomorphism
`Φ₀ : Ψ(p₀) → Ψ'(p₀')`, `p₀' ∈ O'`, and all choices of the data `Θ`, `(φ_{p,x})`, `x(p)` and of the neighbourhood for the heights. It is proved for all charts in
`TransitionMember.lean` (`ChartData.hasTransitionMap`). -/
def HasTransitionMap (X' : ChartData δ) : Prop :=
  ∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F₀) {N : ℕ}
    (L : BaseLoops B N) {β : ℝ → ℝ} [∀ c, Fintype (markedPieces X'.B X'.P c).marks], IsCutoff β → ∀ {p₀ : (𝓕.PSp N hB) 0}, p₀.1 ∈ glueDom hB → (∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) →
    ∀ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p₀) p₀.1).IsBuilding 3 (δ.δ 0).δ,
    (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p₀) p₀.1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p₀) p₀.1 ζ).2 ∈ range L.emb) →
    ∀ {p₀' : X'.Sp 0} (hp' : p₀' ∈ X'.O) (Φ₀ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (X'.glued p₀' hp')) {Θ : RN N → RN X'.N}, ContDiff ℝ ∞ Θ → (∀ q, Θ (L.emb q) = X'.L.emb q) →
    ∀ {S : BuildingFamily.StartIso 𝓕 X'.𝓕 L X'.L β X'.β Θ p₀ p₀'} {D : BuildingFamily.MoveData S},
    (∀ c y c' y', Φ₀.φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p₀.1) (𝓕.agrees_parO p₀) ⟨c, y⟩) = X'.pr p₀' ⟨c', y'⟩ ↔ S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c y) = X'.𝓕.T.pr (X'.𝓕.parO p₀') c' y') →
    ∀ {M : BuildingFamily.MovedPoints D X'.K X'.pts_subset} (T : M.Heights X'.lam), ∃ O f, BuildingFamily.IsTransitionMap T O f

/-- **The germs of transitions between two charts** (12.1), from the maps `f`. -/
theorem HasTransitionMap.hasTransition [CompactSpace Q] (h : X'.HasTransitionMap) {p₀ : X.Sp 0} {p₀' : X'.Sp 0} (hp : p₀ ∈ X.O) (hp' : p₀' ∈ X'.O) (Φ₀ : Building.Iso (glued p₀ hp) (glued p₀' hp')) :
    HasTransition hp hp' Φ₀ := by
  let _ : ∀ c, Fintype (markedPieces X'.B X'.P c).marks := fun c => Fintype.ofFinite _
  obtain ⟨Θ, S, D, h1, h2, h3, M, ⟨T⟩⟩ := exists_movedPoints_heights hp hp' Φ₀
  obtain ⟨O, f, h4⟩ := h X.𝓕 X.L X.hβ (mem_glueDom hp) (goodAt hp).param (isBuilding hp) (mem_range hp) hp' Φ₀ h1 h2 h3 T
  exact hasTransition_of_map hp hp' Φ₀ h2 h3 h4

/-- **The transitions with a uniformizing family on the left side** (12.1), from the maps `f`. -/
theorem HasTransitionMap.hasFamilyTransition [CompactSpace Q] (h : X'.HasTransitionMap) : X'.HasFamilyTransition := by
  intro I _ Y B hB P F₀ 𝓕 N L β hβ p₀ hp hO hb hv p₀' hp' Φ₀
  let _ : ∀ c, Fintype (markedPieces X'.B X'.P c).marks := fun c => Fintype.ofFinite _
  obtain ⟨Θ, -, h1, -, h2, -⟩ := exists_contDiff_change (IsProperEmbedding.of_compactSpace L.smooth L.embedding.injective L.immersion : IsProperEmbedding E L.emb) X'.isProperEmbedding
  obtain ⟨S, h3⟩ := BuildingFamily.exists_startIso hβ X'.hβ h2 hp (mem_glueDom hp') hO (goodAt hp').param hb (isBuilding hp') hv (mem_range hp') Φ₀
  obtain ⟨D⟩ := BuildingFamily.exists_moveData S
  obtain ⟨M, -⟩ := D.exists_movedPoints X'.pts_subset hβ X'.hβ h1 (.of_mem hp) hO (.of_mem (mem_glueDom hp')) (goodAt hp') X'.anchor_off (sat hp') (G := fun _ => True) (Eventually.of_forall fun _ => trivial)
  obtain ⟨T⟩ := M.exists_heights X'.lam hβ X'.hβ h1 (.of_mem hp) hO (.of_mem (mem_glueDom hp')) (r_nonneg hp') (goodAt hp') Φ₀.top.symm X'.anchor_off (level_eq hp')
  obtain ⟨O, f, h4⟩ := h 𝓕 L hβ hp hO hb hv hp' Φ₀ h1 h2 h3 T
  obtain ⟨O₁, n1, n2, -, n4⟩ := h4.exists_iso hβ h2 hp
  refine ⟨f, h4.start, ?_, ?_⟩
  · have h5 := continuousOn_of_isScSmooth h4.smooth p₀ ⟨h4.mem, hp.2⟩
    exact (continuousWithinAt_inter' (mem_nhdsWithin_of_mem_nhds (h4.isOpen.mem_nhds h4.mem))).1 (by rwa [inter_comm] at h5)
  · filter_upwards [n1.mem_nhds n2] with p h5 h6 h7 h8
    obtain ⟨a1, Ψ, -⟩ := n4 p h5 h6 h7 h8
    exact ⟨a1, ⟨Ψ⟩⟩

end ChartData

/-- **The data of the polyfold of stable buildings** over a closed manifold, for the full charts with a condition `𝒞` which holds for all small parameter sets, from the existence of the maps `f`. -/
theorem polyfoldData_of_maps [CompactSpace Q] {𝒞 : ChartData δ → Prop} (h𝒞 : HoldsForSmall 𝒞) (h : ∀ X : ChartData δ, X.IsFull → 𝒞 X → X.HasTransitionMap) :
    PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞) :=
  polyfoldData_of_transitions h𝒞 (fun _ X' _ hX' _ h' _ _ hp hp' Φ₀ => ChartData.HasTransitionMap.hasTransition (h X' hX' h') hp hp' Φ₀) fun X hX hX' =>
    ChartData.HasTransitionMap.hasFamilyTransition (h X hX hX')

end SFT
