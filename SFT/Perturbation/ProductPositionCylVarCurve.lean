import SFT.Perturbation.ProductPositionCylVarFamily
import SFT.Perturbation.ProductPositionCylVarCalc
import SFT.Filler.SectionFibre

/-!
# The curves of variations of a smooth field

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 9 and 12, §18.3.

Let `w` be a smooth field on the building at the centre of the chart `X`, and `p_t = famP (t w)`. The maps `ũ(p_t)` are smooth functions of `t` and of the point (`contMDiffAt_uOf_famP`), and so are the parameters of the transition of the chart to itself (`contDiffAt_parAt`).
At `t = 0` the transition is the identity (`Change.lift_start`).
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

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily

/-- **The line through a smooth vector** is an sc-operator. -/
theorem exists_lineOp {V : ScBanach} {w : V 0} (hw : w ∈ V.smooth) : ∃ T : ScOperator (ScBanach.const ℝ) V, ∀ t : ℝ, T 0 t = t • w := by
  choose a ha using (V.mem_smooth_iff).1 hw
  have h1 : ∀ m, V.incl m (a (m + 1)) = a m := fun m => V.toBase_injective m ((show V.toBase m (V.incl m (a (m + 1))) = V.toBase (m + 1) (a (m + 1)) from rfl).trans ((ha _).trans (ha m).symm))
  refine ⟨⟨fun m => ContinuousLinearMap.toSpanSingleton ℝ (a m), fun m t => ?_⟩, fun t => ?_⟩
  · change V.incl m (t • a (m + 1)) = t • a m
    rw [map_smul, h1]
  · change t • a 0 = t • w
    rw [show a 0 = w from ha 0]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. The maps -/

namespace ChartData

variable {X : ChartData δ}

/-- The maps `v₀ + t w` are smooth in `t` and in the point. -/
theorem contMDiffAt_mapOf_line (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) {w : (ZSp δ X.hB X.N) 0} (hw : w ∈ (ZSp δ X.hB X.N).smooth) {x : (NodedSurface.sigma X.Y).S} (hx : x ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) (t₀ : ℝ) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × RN X.N) ∞ (fun q : ℝ × (NodedSurface.sigma X.Y).S => mapOf δ X.𝓕.𝔅 X.L X.hB (X.v₀ + q.1 • w) q.2) (t₀, x) := by
  refine contMDiffAt_infty.2 fun m => ?_
  obtain ⟨a, ha⟩ := ((ZSp δ X.hB X.N).mem_smooth_iff).1 h m
  obtain ⟨b, hb⟩ := ((ZSp δ X.hB X.N).mem_smooth_iff).1 hw m
  have h1 := (contMDiffAt_mapOf (𝔅 := X.𝓕.𝔅) (L := X.L) (hB := X.hB) m (v₀ := a + t₀ • b) hx).of_le (m := (m : WithTop ℕ∞)) (by exact_mod_cast Nat.le_succ m)
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) (𝓘(ℝ, (ZSp δ X.hB X.N) m).prod 𝓘(ℝ, E2)) (m : WithTop ℕ∞) (fun q : ℝ × (NodedSurface.sigma X.Y).S => (a + q.1 • b, q.2)) (t₀, x) := by
    have h3 : ContDiff ℝ (m : WithTop ℕ∞) fun t : ℝ => a + t • b := contDiff_const.add (contDiff_id.smul contDiff_const)
    exact (ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) (t₀, x) h3.contMDiff.contMDiffAt contMDiffAt_fst).prodMk contMDiffAt_snd
  refine (ContMDiffAt.comp (I' := 𝓘(ℝ, (ZSp δ X.hB X.N) m).prod 𝓘(ℝ, E2)) (t₀, x) h1 h2).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  change _ = mapOf δ X.𝓕.𝔅 X.L X.hB ((ZSp δ X.hB X.N).toBase m (a + q.1 • b)) q.2
  rw [map_add, map_smul, ha, hb]

/-- **The maps `ũ(famP (t w))`** are smooth in `t` and in the point. -/
theorem contMDiffAt_uOf_famP (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) {w : (ZSp δ X.hB X.N) 0} (hw : w ∈ (ZSp δ X.hB X.N).smooth) {x : (NodedSurface.sigma X.Y).S} (hx : x ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) (t₀ : ℝ) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × RN X.N) ∞ (fun q : ℝ × (NodedSurface.sigma X.Y).S => Perturbation.uOf (X.famP (q.1 • w)) q.2) (t₀, x) := by
  have h1 := contMDiffAt_mapOf_line h hw hx t₀
  have h2 : ContDiff ℝ ∞ fun z : ℝ × RN X.N => (z.1, X.R.toFun z.2) := contDiff_fst.prodMk (X.R.smooth.comp contDiff_snd)
  refine (ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × RN X.N)) (t₀, x) h2.contMDiff.contMDiffAt h1).congr_of_eventuallyEq ?_
  have h3 : ∀ᶠ y in 𝓝 x, y ∉ X.B.punct := X.hB.finite_punct.isClosed.isOpen_compl.mem_nhds fun h => hx (Or.inl h)
  filter_upwards [(continuous_snd.tendsto (t₀, x)).eventually h3] with q hq using uOf_famP _ hq

/-- The parameters of the domain do not change. -/
theorem famPar_famP (w : (ZSp δ X.hB X.N) 0) : X.𝓕.famPar (X.famP w) = X.𝓕.famPar X.center :=
  funext fun c => (X.𝓕.famPar_zero _ c).trans (X.𝓕.famPar_zero X.v₀ c).symm

theorem str_famP (w : (ZSp δ X.hB X.N) 0) : X.str (X.famP w) = X.str X.center := by
  have h1 : X.𝓕.parO (X.famP w) = X.𝓕.parO X.center := funext fun c => congrArg (optO _) (congrFun (famPar_famP w) c)
  exact congrArg (fun k => fun c => (X.𝓕.S.G c).𝔡.j (k c).1.2) h1

end ChartData

/-! ## 2. The transition -/

namespace Perturbation.Change

attribute [local instance] marksFintype

variable {X : ChartData δ} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X.glued X.center X.center_mem)} (C : Change X X X.center_mem Φ₀)

/-- **The parameters of the transition are smooth functions of `t`.** -/
theorem contDiffAt_parAt (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) {w : (ZSp δ X.hB X.N) 0} (hw : w ∈ (ZSp δ X.hB X.N).smooth) : ContDiffAt ℝ ∞ (fun t : ℝ => C.parAt (X.famP (t • w))) 0 := by
  have h1 : (fun t : ℝ => C.parAt (X.famP (t • w))) = fun t => (X.𝓕.famPar X.center, C.M.x (X.famP (t • w))) := funext fun t => Prod.ext (ChartData.famPar_famP _) rfl
  rw [h1]
  refine contDiffAt_const.prodMk ?_
  obtain ⟨T, hT⟩ := exists_lineOp hw
  have h2 : IsScSmooth (E := ScBanach.const ℝ) (F := X.Sp) univ (fun t : ℝ => X.famP (t • w)) :=
    (IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _) (ChartData.isScSmooth_famP h) (T.isScSmooth (isScDomain_univ _)) (mapsTo_univ _ _)).congr (isScDomain_univ _) fun t _ => congrArg X.famP (hT t)
  have h3 : IsOpen ((fun t : ℝ => X.famP (t • w)) ⁻¹' C.M.U) := C.M.isOpen_U.preimage (continuous_of_isScSmooth h2)
  have h4 := (relOpen_univ' (V := ScBanach.const ℝ) h3).isScDomain
  have h5 : IsScSmooth (E := ScBanach.const ℝ) (F := ScBanach.const (X.K.pts → E2)) ((fun t : ℝ => X.famP (t • w)) ⁻¹' C.M.U) (fun t : ℝ => C.M.x (X.famP (t • w))) :=
    IsScSmooth.comp h4 (relOpen_univ' (V := X.Sp) C.M.isOpen_U).isScDomain C.M.isScSmooth_x (h2.of_subset h4 (subset_univ _)) fun t ht => ht
  refine (h5.contDiffOn_const h4).contDiffAt (h3.mem_nhds ?_)
  change X.famP ((0 : ℝ) • w) ∈ C.M.U
  rw [zero_smul, ChartData.famP_zero]; exact C.M.mem_U

theorem parAt_zero (w : (ZSp δ X.hB X.N) 0) : C.parAt (X.famP ((0 : ℝ) • w)) = C.b₀ := by rw [zero_smul, ChartData.famP_zero, C.parAt_center]

/-- **At the base point the lifts are given by `Φ₀`.** -/
theorem lift_start {x s : (NodedSurface.sigma X.Y).S} (hx : x ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar X.center.1)) (h : LiftAt C.D X.K C.b₀ x s) : Φ₀.φ.φ (X.pr X.center s) = X.pr X.center x := by
  obtain ⟨c, q, y, rfl, rfl, h1, h2⟩ := h
  have hq := mem_dom' X.center_mem hx
  obtain ⟨⟨c₁, ζ⟩, hζ⟩ := C.S.ψ.φ.surjective (X.𝓕.T.pr (X.𝓕.parO X.center) (C.D.e c) q)
  obtain ⟨y₁, hy₁, rfl⟩ := GluingRel.exists_rep (G := (X.𝓕.S.G c₁).𝒟.plumb _) ζ
  obtain rfl : c₁ = c := C.D.e.injective (congrArg Sigma.fst ((C.D.eq c₁ _).symm.trans hζ))
  have h3 := C.D.start_apply (K' := X.K) X.pts_subset (hO X) c₁ (y := y₁) (q := q) hq hζ
  have h4 : (C.D.g c₁).inv (tauB C.D X.K C.b₀ c₁) ((X.𝓕.S.G (C.D.e c₁)).𝒟.proj ((X.𝓕.T.F (C.D.e c₁)).c .exponential ((C.D.g c₁).μ (tauB C.D X.K C.b₀ c₁))) q) = (X.𝓕.S.G c₁).𝒟.proj _ y₁ := by
    have h5 := (PtGerm.inv_apply (C.D.g c₁) (C.M.germ X.center C.M.mem_U _ (C.M.mem_V _ C.M.mem_U) c₁)).1
    rw [C.M.start] at h5
    exact (congrArg _ h3).symm.trans (h5 _)
  have hz : ∀ x, (GluingProfile.exponential.par (tauB C.D X.K C.b₀ c₁).1).at' x = 0 := fun x => plumb_center X c₁ x
  obtain rfl : y = y₁ := (proj_inj_zero hz).1 (h2.trans h4)
  exact (C.start c₁ y _ q).2 hζ

/-- If `Φ₀` is the identity, the lifts at the base point are the points themselves. -/
theorem lift_refl (hΦ : ∀ z, Φ₀.φ.φ z = z) {x s : (NodedSurface.sigma X.Y).S} (hx : x ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar X.center.1)) (h : LiftAt C.D X.K C.b₀ x s) : s = x := by
  have h1 := C.lift_start hx h
  obtain ⟨Ψ, hΨ⟩ := X.exists_isoCenter
  exact Ψ.φ.φ.injective ((hΨ s).trans (((hΦ _).symm.trans h1).trans (hΨ x).symm))

end Perturbation.Change

end SFT
