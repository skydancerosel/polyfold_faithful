import SFT.Invariance.ConstSphereDeriv
import SFT.Invariance.ConstSphereIndex

/-!
# The kernel of the linearization at a constant sphere

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 12, §18.3.

* **`NodedSurface.eq_const_of_holo`**: a map `f` of a connected closed Riemann surface to a complex vector space with `df(j v) = i df(v)` is constant (maximum principle).
* `ChartData.IsConstCentre X r q₀`: the centre of the chart `X` is a constant map on a sphere with three marked points, without nodes, punctures and interfaces.
* **`ChartData.IsConstCentre.exists_tangent_of_scDeriv_eq_zero`**: if the derivative of the section vanishes along a variation, the field of the variation is constant, with values in `0 ⊕ T_{q₀}Q`; `ChartData.IsConstCentre.eq_zero_of_fld`: a vector of the chart whose field is `0` is `0`. So the kernel of the linearization has at most the dimension of `Q`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap SumV sumCS)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndSystem.EndBundle SFT.Filler Perturbation.Change

/-! ## 1. Holomorphic maps on a closed surface -/

/-- **A holomorphic map of a connected closed surface to a complex vector space is constant.** -/
theorem NodedSurface.eq_const_of_holo (Y : NodedSurface) [ConnectedSpace Y.S] {k : ℕ} {f : Y.S → CxE k} (hf : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, CxE k) f y) (hJ : ∀ y v, Y.d f y (Y.j.J y v) = Complex.I • Y.d f y v) (y y' : Y.S) : f y = f y' := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun y => (hf y).continuousAt
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hc.norm.continuousOn (s := univ))
  have hmax : ∀ x, ‖f x‖ ≤ ‖f x₀‖ := fun x => hx₀ (mem_univ x)
  let S : Set Y.S := {x | f x = f x₀}
  have hS : IsClosed S := isClosed_eq hc continuous_const
  have hSo : IsOpen S := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨φ, hφ⟩ := Y.exists_isHolChart x
    let g : ℂ → CxE k := fun z => f (φ.symm z)
    have hl : φ.symm (φ x) = x := φ.left_inv hφ.1
    have hd : ∀ᶠ z in 𝓝 (φ x), DifferentiableAt ℂ g z := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hφ.1)] with z hz
      have hy : φ.symm z ∈ φ.source := φ.map_target hz
      have hr : φ (φ.symm z) = z := φ.right_inv hz
      have h1 : HasFDerivAt g _ (φ (φ.symm z)) := hφ.d_vec hy (hf _)
      rw [hr] at h1
      refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h1.differentiableAt, ?_⟩
      have h2 : ∀ c : ℂ, fderiv ℝ g z (Complex.I * c) = Complex.I • fderiv ℝ g z c := fun c => by
        obtain ⟨v, rfl⟩ : ∃ v, Y.dφ φ (φ.symm z) v = c := ⟨Y.vec φ (φ.symm z) c, hφ.dφ_vec hy c⟩
        have h3 : Y.dφ φ (φ.symm z) (Y.j.J (φ.symm z) v) = Complex.I * Y.dφ φ (φ.symm z) v := (hφ.2.2 _ hy).2 v
        have h4 := d_cylChart hφ hy (hf _) (Y.j.J (φ.symm z) v)
        have h5 := d_cylChart hφ hy (hf _) v
        rw [hr] at h4 h5
        rw [← h3]
        exact h4.symm.trans ((hJ _ v).trans (congrArg (Complex.I • ·) h5))
      simpa using h2 1
    have hm : IsLocalMax (norm ∘ g) (φ x) := Eventually.of_forall fun z => by
      change ‖f (φ.symm z)‖ ≤ ‖f (φ.symm (φ x))‖
      rw [hl, show f x = f x₀ from hx]; exact hmax _
    have h3 := Complex.eventually_eq_of_isLocalMax_norm hd hm
    have h4 : ContinuousAt φ x := φ.continuousAt hφ.1
    filter_upwards [h4.eventually h3, φ.open_source.mem_nhds hφ.1] with z hz hz'
    change f (φ.symm (φ z)) = f (φ.symm (φ x)) at hz
    rw [φ.left_inv hz', hl] at hz
    exact hz.trans hx
  have h : S = univ := IsClopen.eq_univ ⟨hS, hSo⟩ ⟨x₀, rfl⟩
  have h1 : ∀ x, f x = f x₀ := fun x => (h ▸ mem_univ x : x ∈ S)
  rw [h1 y, h1 y']

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace ChartData

/-! ## 2. Charts around a constant sphere -/

/-- **The centre of the chart is a constant sphere** with three marked points and the value `(r, q₀)`. -/
structure IsConstCentre (X : ChartData δ) (r : ℝ) (q₀ : Q) : Prop where
  nodes : (NodedSurface.sigma X.Y).nodes = ∅
  neg : X.B.neg = ∅
  pos : X.B.pos = ∅
  mark : X.B.mark.ncard = 3
  top : X.B.top = 0
  a : X.B.a = fun _ => r
  u : X.B.u = fun _ => q₀
  conn : ConnectedSpace X.Srf.S
  euler : (NodedSurface.sigma X.Y).nodalEuler univ = 2

namespace IsConstCentre

variable {X : ChartData δ} {r : ℝ} {q₀ : Q} (h : X.IsConstCentre r q₀)

include h

theorem nodalPts : (NodedSurface.sigma X.Y).nodalPts = ∅ := by
  rw [NodedSurface.nodalPts, h.nodes]; simp

theorem punct : X.B.punct = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
  rcases hz with (hz | ⟨z', hz⟩) | (hz | ⟨z', hz⟩)
  · rw [h.pos] at hz; exact hz
  · have := hz.mem_nodalPts.1; rw [h.nodalPts] at this; exact this
  · rw [h.neg] at hz; exact hz
  · have := hz.mem_nodalPts.2; rw [h.nodalPts] at this; exact this

theorem notMem_punct (y : X.Srf.S) : y ∉ X.B.punct := by rw [h.punct]; exact notMem_empty y

theorem notMem_pts (y : X.Srf.S) : y ∉ (endSystem δ X.hB).pts := fun hy => by
  rcases (mem_pts_iff X.hB).1 hy with hy | hy
  · exact h.notMem_punct y hy
  · rw [h.nodalPts] at hy; exact hy

/-- The centre is of all levels. -/
theorem isLevel (m : ℕ) : (bld X.hB).IsLevel δ m := by
  have hB := X.hB
  refine ⟨hB.finite_neg, hB.finite_mark, hB.finite_pos, hB.neg_mark, hB.neg_pos, hB.mark_pos, hB.free_nodal, hB.floor_const, hB.floor_le, hB.floor_node, hB.floor_neg, hB.floor_pos, hB.orbit_none, hB.orbit_iface, hB.continuousOn_a, hB.continuousOn_u,
    fun x _ _ => ?_, fun x y hxy => ?_, fun z hz => absurd (Or.inl hz) (h.notMem_punct z), fun z hz => absurd (Or.inr hz) (h.notMem_punct z),
    hB.angle_iface, hB.angle_empty, hB.angle_match, hB.area_nonneg, hB.stable, hB.nontrivial⟩
  · change (NodedSurface.sigma X.Y).IsHlocNear (F := ℝ) (2 + m + 1) X.B.a x ∧ (NodedSurface.sigma X.Y).IsHlocNear (F := E) (2 + m + 1) X.B.u x
    rw [h.a, h.u]
    exact ⟨isHlocNear_of_contMDiffAt (by omega) (Eventually.of_forall fun _ => contMDiffAt_const), isHlocNear_of_contMDiffAt (by omega) (Eventually.of_forall fun _ => contMDiffAt_const)⟩
  · have h1 := hxy.1
    rw [show (bld X.hB).dom.nodes = ∅ from h.nodes] at h1
    exact absurd h1 (notMem_empty _)

theorem center_smooth [CompactSpace Q] : X.v₀ ∈ (ZSp δ X.hB X.N).smooth := center_smooth_of_isLevel h.isLevel

/-- The centre is holomorphic. -/
theorem crSection : (bld X.hB).crSection δ = 0 := by
  refine Building.crSection_eq_zero_iff.2 fun x _ _ v => ?_
  change ((NodedSurface.sigma X.Y).tmap X.B.a X.B.u x : E2 →L[ℝ] ℝ × E) _ = J.Jtilde (X.B.u x) (((NodedSurface.sigma X.Y).tmap X.B.a X.B.u x : E2 →L[ℝ] ℝ × E) v)
  have h1 : ((NodedSurface.sigma X.Y).tmap X.B.a X.B.u x : E2 →L[ℝ] ℝ × E) = 0 := by
    have h2 : (NodedSurface.sigma X.Y).d X.B.a x = 0 := by rw [h.a]; exact mfderiv_const
    have h3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) X.B.u x = 0 := by rw [h.u]; exact mfderiv_const
    exact (congrArg₂ (fun (A : E2 →L[ℝ] ℝ) (B : E2 →L[ℝ] E) => A.prod B) h2 h3).trans rfl
  rw [h1]
  exact (map_zero (J.Jtilde (X.B.u x))).symm

/-- There are no additional points, since the constraints there ask for a map with a derivative which is not `0`. -/
theorem pts : X.P = ∅ := by
  rw [← X.pts_eq]
  refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
  have h1 := (X.con z hz).2.2.1
  obtain ⟨v, hv⟩ := exists_ne (0 : E2)
  cases hl : (X.K.type z).lev with
  | none =>
    have h2 := (h1.first hl).2
    rw [h.u] at h2
    exact hv (h2.1 ((congrArg (fun T : E2 →L[ℝ] RN (X.K.type z).d => T v) mfderiv_const).trans (congrArg (fun T : E2 →L[ℝ] RN (X.K.type z).d => T 0) mfderiv_const).symm))
  | some r' =>
    have h2 := (h1.second r' hl).2.2
    rw [h.u, h.a] at h2
    exact hv (h2.1 ((congrArg (fun T : E2 →L[ℝ] ℝ × RN (X.K.type z).d => T v) mfderiv_const).trans (congrArg (fun T : E2 →L[ℝ] ℝ × RN (X.K.type z).d => T 0) mfderiv_const).symm))

/-- **The three marked points have no moduli.** -/
theorem subsingleton_defPar : Subsingleton X.𝓕.DefPar := by
  have h1 := finrank_defPar X.hB (by rw [h.pts]; exact finite_empty) (by rw [h.pts]; exact empty_disjoint _) X.stable X.𝓕
  have h2 : X.P.ncard = 0 := by rw [h.pts, ncard_empty]
  rw [h.neg, h.pos, h.mark, h2, h.nodes, h.euler, ncard_empty, ncard_empty] at h1
  exact finrank_zero_iff.1 (by norm_num at h1; exact h1)

/-! ## 3. The field of a variation in the kernel -/

variable [CompactSpace Q]

omit h in
/-- The field of a variation is differentiable at the points without weights. -/
theorem _root_.SFT.mdifferentiableAt_fldA (w : (ZSp δ X.hB X.N) 0) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) (fldA X.𝓕.𝔅 X.L X.v₀ w) y := by
  have hyp : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  have hev : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN X.N) (fun z => (endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 z (ZSp.rest w)) y := mdiff_of_maps le_rfl (EndSystem.ev_mem _) hy
  have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) (fun z => (cvT X.N).symm ((endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 z (ZSp.rest w))) y _ :=
    HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × RN X.N)) y (cvT X.N).symm.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt hev.hasMFDerivAt
  have e1 : fldA X.𝓕.𝔅 X.L X.v₀ w = (fun z => (cvT X.N).symm ((endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 z (ZSp.rest w))) + fldP X.𝓕.𝔅 X.L X.v₀ (ZSp.par w) := funext fun x => fldA_eq X.𝓕.𝔅 X.L X.v₀ w x
  rw [e1]
  exact h2.mdifferentiableAt.add ((smooth_fldP X.𝓕.𝔅 X.L X.v₀ (ZSp.par w) hyp).mdifferentiableAt (by simp))

/-- **The field of a variation in the kernel is constant**, and it is tangent to `Q`. -/
theorem exists_tangent_of_scDeriv_eq_zero (K : X.CRData) (𝒜 : Ambient J (emC X.L)) {u : X.Var 0} (hu : scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 u = 0) :
    ∃ c : ℝ × (Fin X.N → ℝ), c.1 = 0 ∧ 𝒜.aP (emC X.L q₀) c = c ∧ ∀ y, X.fldV u y = c := by
  have hconn := h.conn
  set ξ := X.fldV u with hξ
  have hyu : ∀ y, X.B.u y = q₀ := fun y => by rw [h.u]
  have hP : ∀ y, 𝒜.aP (emC X.L q₀) (ξ y) = ξ y := fun y => by
    have := aP_fld_free h.nodes 𝒜 h.center_smooth (h.notMem_punct y) u
    rwa [hyu] at this
  have hdiff : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) ξ y := fun y => mdifferentiableAt_fldA _ (h.notMem_pts y)
  have hgl : ∀ y, glW X X.center y = (r, emC X.L q₀) := fun y => by
    rw [glW_center_eq (h.notMem_punct y), h.a, h.u]; rfl
  have hd0 : ∀ y, X.Srf.d (glW X X.center) y = 0 := fun y => by
    rw [show glW X X.center = fun _ => (r, emC X.L q₀) from funext hgl]; exact mfderiv_const
  -- the differential of a tangent field is tangent
  have hdP : ∀ y v, 𝒜.aP (emC X.L q₀) (X.Srf.d ξ y v) = X.Srf.d ξ y v := fun y v => by
    have h1 := HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × (Fin X.N → ℝ))) y (𝒜.aP (emC X.L q₀)).hasFDerivAt.hasMFDerivAt (hdiff y).hasMFDerivAt
    have h2 : (𝒜.aP (emC X.L q₀) : ℝ × (Fin X.N → ℝ) → ℝ × (Fin X.N → ℝ)) ∘ ξ = ξ := funext hP
    rw [h2] at h1
    exact (congrArg (fun T : E2 →L[ℝ] ℝ × (Fin X.N → ℝ) => T v) h1.mfderiv).symm
  -- the equation
  have hCR : ∀ y v, X.Srf.d ξ y v + 𝒜.aK (emC X.L q₀) (X.Srf.d ξ y (X.Srf.j.J y v)) = 0 := fun y v => by
    have h1 := evF_scDeriv_free h.nodes K 𝒜 h.isLevel (y := y) (by rw [h.crSection]; rfl) (h.notMem_pts y) v u
    rw [hu, map_zero] at h1
    have h2 : upC 𝒜.aP 𝒜.aK (glW X X.center y).2 ((1 / 2 : ℝ) • (linV (X := X) 𝒜 ξ y v + X.defR 𝒜 y v (X.dVar u).2)) = 0 := h1.symm.trans (map_zero (crdL X.N))
    have h3 : X.defR 𝒜 y v = 0 := by
      rw [defR, hd0]; exact ContinuousLinearMap.ext fun _ => map_zero (𝒜.aK (glW X X.center y).2)
    have h4 : linV (X := X) 𝒜 ξ y v = X.Srf.d ξ y v + 𝒜.aK (emC X.L q₀) (X.Srf.d ξ y (X.Srf.j.J y v)) := by
      rw [linV, hd0, hgl]
      simp
    rw [h3, h4, hgl] at h2
    have h5 := congrArg Prod.fst h2
    have h6 : 𝒜.aP (emC X.L q₀) ((1 / 2 : ℝ) • (X.Srf.d ξ y v + 𝒜.aK (emC X.L q₀) (X.Srf.d ξ y (X.Srf.j.J y v)))) = 0 := by
      have h7 : (0 : X.𝓕.DefPar →L[ℝ] ℝ × (Fin X.N → ℝ)) (X.dVar u).2 = 0 := rfl
      rw [h7, add_zero] at h5
      exact h5
    rw [map_smul, map_add, hdP, Ambient.aP_aK] at h6
    exact (smul_eq_zero.1 h6).resolve_left (by norm_num)
  -- the coordinates
  obtain ⟨g, l, F⟩ := Orientation.exists_constFrame 𝒜 q₀
  have hlg : ∀ v, l (g v) = v := F.inv 0
  have hgl' : ∀ v, g (l v) = 𝒜.aP (emC X.L q₀) v := F.proj 0
  have hKg : ∀ v, 𝒜.aK (emC X.L q₀) (g v) = g ((sumCS (stdCS (n - 1))).J v) := fun v => by
    have h1 : 𝒜.aP (emC X.L q₀) (g v) = g v := by rw [← hgl', hlg]
    rw [← F.complex 0 v]
    change 𝒜.A (emC X.L q₀) (𝒜.aP (emC X.L q₀) (g v)) = _
    rw [h1]
  have hdim : finrank ℝ (SumV (GWMemoir.StdE (n - 1))) = 2 * finrank ℂ (CxE n) := by
    have h2 : finrank ℝ (SumV (GWMemoir.StdE (n - 1))) = 2 + 2 * (n - 1) :=
      ((WithLp.linearEquiv 2 ℝ (ℂ × GWMemoir.StdE (n - 1))).finrank_eq).trans (by rw [finrank_prod, Complex.finrank_real_complex, GWMemoir.finrank_stdE])
    have h3 := H.one_le
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨e, he⟩ := Global.exists_cx_equiv (CxE n) ((sumCS (stdCS (n - 1))).J : SumV (GWMemoir.StdE (n - 1)) →L[ℝ] _) (sumCS (stdCS (n - 1))).sq hdim
  let m : ℝ × (Fin X.N → ℝ) →L[ℝ] CxE n := (e : SumV (GWMemoir.StdE (n - 1)) →L[ℝ] CxE n) ∘L l
  have hmK : ∀ w, 𝒜.aP (emC X.L q₀) w = w → m (𝒜.aK (emC X.L q₀) w) = Complex.I • m w := fun w hw => by
    have h1 : w = g (l w) := by rw [hgl', hw]
    change e (l _) = Complex.I • e (l w)
    conv_lhs => rw [h1, hKg, hlg]
    exact he _
  have hm : ∀ y, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, CxE n) (fun x => m (ξ x)) y (m ∘L X.Srf.d ξ y) := fun y =>
    HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × (Fin X.N → ℝ))) y m.hasFDerivAt.hasMFDerivAt (hdiff y).hasMFDerivAt
  have hconst := X.Srf.eq_const_of_holo (f := fun x => m (ξ x)) (fun y => (hm y).mdifferentiableAt) fun y v => by
    rw [show X.Srf.d (fun x => m (ξ x)) y = m ∘L X.Srf.d ξ y from (hm y).mfderiv]
    change m (X.Srf.d ξ y (X.Srf.j.J y v)) = Complex.I • m (X.Srf.d ξ y v)
    have h1 : X.Srf.d ξ y v = -𝒜.aK (emC X.L q₀) (X.Srf.d ξ y (X.Srf.j.J y v)) := eq_neg_of_add_eq_zero_left (hCR y v)
    rw [h1, map_neg, hmK _ (hdP _ _), smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]
  have hinj : ∀ y y', ξ y = ξ y' := fun y y' => by
    have h1 : l (ξ y) = l (ξ y') := e.injective (hconst y y')
    rw [← hP y, ← hP y', ← hgl', ← hgl', h1]
  -- the `ℝ`-component
  obtain ⟨x₀, hx₀⟩ := X.A.nonempty 0
  refine ⟨ξ x₀, ?_, hP x₀, fun y => hinj y x₀⟩
  have h1 := sum_fld_anchor h.center_smooth 0 u
  rw [Finset.sum_congr rfl fun x _ => congrArg Prod.fst (hinj x x₀), Finset.sum_const, nsmul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (X.A.nonempty 0)))

/-- **A parameter is determined by its field.** -/
theorem eq_zero_of_fld {w : X.Sp 0} (hw : ∀ y, fldA X.𝓕.𝔅 X.L X.v₀ w.1.2.2 y = 0) : w = 0 := by
  have h1 := h.subsingleton_defPar
  have h2 : IsEmpty (Fin X.B.top) := by rw [h.top]; infer_instance
  have h3 : IsEmpty (FloorNode X.B) := ⟨fun e => by have := node_mem e; rw [h.nodes] at this; exact this⟩
  have h4 : IsEmpty (IfacePair X.B) := ⟨fun z => by have := z.2.1; rw [h.nodes] at this; exact this⟩
  have h5 : IsEmpty (FreePunct X.B) := ⟨fun z => by
    rcases z.2 with hz | hz
    · exact notMem_empty z.1 (h.neg ▸ hz)
    · exact notMem_empty z.1 (h.pos ▸ hz)⟩
  have h6 : ZSp.par w.1.2.2 = 0 := Subsingleton.elim _ _
  have h7 : ZSp.rest w.1.2.2 = 0 := EndSystem.ev_injective fun y => by
    have h8 := hw y
    rw [fldA_eq, h6] at h8
    have h9 : fldP X.𝓕.𝔅 X.L X.v₀ 0 y = 0 := by simp only [fldP, map_zero]
    rw [h9, add_zero] at h8
    rw [map_zero]
    exact (cvT X.N).symm.injective (h8.trans (map_zero _).symm)
  refine Prod.ext (Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) (ZSp.ext h6 h7))) (Subsingleton.elim _ _)

end IsConstCentre

end ChartData

end SFT
