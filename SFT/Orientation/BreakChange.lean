import SFT.Orientation.BreakField
import SFT.Orientation.ChangeDeriv

/-!
# The velocity of the transition at a point near a building with several floors

Sources: H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 2.1 (Theorems 2.13 and 2.19); J. Fish, H. Hofer, *Lectures on Polyfold Theory and Symplectic Field Theory*, arXiv 1808.07147, Lecture 10 and Sections 13.4, 18.3.

Let `X` be a chart centred at a building with one floor and without nodes, and `Φ₀` an isomorphism from its centre to the member `Ψ'(p₀')` of a second chart `X'`. The point `p₀'` need not be the centre of `X'`: the member may be glued from several floors.

* `Change.glIso`: `Φ₀`, as an isomorphism from the domain of the centre to the disjoint union of the glued pieces of `Ψ'(p₀')`.
* **`Change.exists_velocityB`**: along a curve `p_t` in `X` through the centre the isomorphisms `Ψ(p_t) → Ψ'(f(p_t))` have a velocity `η` on the domain of the centre; `η` vanishes at the special points, and `∂̄ η` is the difference of the variation of `X` and of the variation `(dR + i dϑ, dv)` of the glued surface.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation.Change

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData Filler SFT.Orientation LocalFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

attribute [local instance] marksFintype fintypeFreeX

variable {X X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')} (C : Change X X' hp' Φ₀)
  (hN : (NodedSurface.sigma X.Y).nodalPts = ∅)

/-! ## 1. The parameters on the pieces -/

include hN in
theorem isEmpty_nodesB (c : X.I) : IsEmpty (markedPieces X.B X.P c).X.nodes := ⟨fun e => by
  obtain ⟨y, -⟩ := exists_nodeOf e
  exact absurd (mem_nodalPts_sigma.2 y.2 : (⟨c, y.1⟩ : (NodedSurface.sigma X.Y).S) ∈ (NodedSurface.sigma X.Y).nodalPts) (by rw [hN]; exact notMem_empty _)⟩

theorem parO_centerB (X : ChartData δ) (c : X.I) : X.𝓕.parO X.center c = 0 := Subtype.ext ((optO_val _ (hO X c)).trans (X.𝓕.famPar_zero X.v₀ c))

/-- The surfaces of the pieces. -/
def oB (c : X.I) (w : C.Par) : (X.𝓕.T.F c).O := optO (X.𝓕.T.F c) ((C.b₀ + w).1 c)

/-- The marked points on the pieces. -/
def qB (c : X.I) (w : C.Par) : (markedPieces X'.B X'.P (C.D.e c)).marks → (markedPieces X.B X.P c).X.S := ptOf (C.D.y c) (C.D.xiOf X'.K (C.b₀ + w).2 c)

theorem tauB_eq (c : X.I) (w : C.Par) : tauB C.D X'.K (C.b₀ + w) c = movT (C.oB c) (C.qB c) w := rfl

/-- The coordinates of the surfaces at the centre. -/
def nuB (c : X.I) (w : C.Par) : (X.𝓕.T.F c).Npar (X.𝓕.parO X.center c) × (X.𝓕.T.F c).𝔡.E := parLog (X.𝓕.parO X.center c) ((C.b₀ + w).1 c)

/-- The coordinates `(z, e)` of the surfaces of the second chart. -/
def nuB' (c : X.I) (w : C.Par) : (X'.𝓕.T.F (C.D.e c)).Npar (X'.𝓕.parO p₀' (C.D.e c)) × (X'.𝓕.T.F (C.D.e c)).𝔡.E := parLog (X'.𝓕.parO p₀' (C.D.e c)) ((C.D.g c).μ (movT (C.oB c) (C.qB c) w)).1

theorem b₀_fst (c : X.I) : C.b₀.1 c = (X.𝓕.parO X.center c).1 := (optO_val _ (hO X c)).symm

theorem qB_zero (c : X.I) : C.qB c 0 = C.D.y c := by
  have h1 : C.D.xiOf X'.K (C.b₀ + 0).2 c = ptZero (C.D.y c) := by rw [add_zero]; exact C.D.xiOf_xi0 X'.K X'.pts_subset c
  rw [qB, h1, ptOf_zero]

theorem contMDiffAt_qB (c : X.I) (i) : ContMDiffAt 𝓘(ℝ, C.Par) 𝓘(ℝ, E2) ∞ (fun w => C.qB c w i) 0 := by
  have h1 : ContDiff ℝ ∞ fun w : C.Par => C.D.xiOf X'.K (C.b₀ + w).2 c i :=
    (contDiff_pi.1 (contDiff_snd.comp ((contDiff_wB (D := C.D) (K' := X'.K) c).comp (contDiff_const.add contDiff_id))) i)
  have h2 : C.D.xiOf X'.K (C.b₀ + 0).2 c i = chartAt E2 (C.D.y c i) (C.D.y c i) := by rw [add_zero]; exact congrFun (C.D.xiOf_xi0 X'.K X'.pts_subset c) i
  have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 (C.D.y c i)).symm (C.D.xiOf X'.K (C.b₀ + 0).2 c i) := by
    rw [h2]
    exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (x := C.D.y c i)).contMDiffAt ((chartAt E2 (C.D.y c i)).open_target.mem_nhds (mem_chart_target E2 _))
  exact ContMDiffAt.comp (0 : C.Par) h3 h1.contMDiff.contMDiffAt

/-- The coordinates `parLog` along a smooth family of parameters. -/
theorem neckAlong_parLog {L : Type} {α : MarkedSurface L} {F : LocalFamily α} (o₀ : F.O) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : W → F.Param} {O : W → F.O} (hf : ContDiffAt ℝ ∞ f 0) (h0 : f 0 = o₀.1)
    (hO : ∀ᶠ w in 𝓝 (0 : W), (O w).1 = f w) (hz : ∀ w e, o₀.1.1 e = 0 → (f w).1 e = 0) : NeckAlong o₀ O (fun w => parLog o₀ (f w)) := by
  refine ⟨ContDiffAt.comp (0 : W) (g := parLog o₀) (by rw [h0]; exact contDiffAt_parLog o₀) hf, ?_, ?_⟩
  · beta_reduce; rw [h0]; exact parLog_self o₀
  · have h1 := hf.continuousAt.tendsto
    rw [h0] at h1
    filter_upwards [hO, h1.eventually (eventually_eq_neckPar o₀)] with w a b using a.trans (b (hz w))

/-- The parameters of a piece as a smooth function. -/
theorem contDiff_parB (c : X.I) : ContDiff ℝ ∞ fun w : C.Par => (C.b₀ + w).1 c := contDiff_pi.1 (contDiff_fst.comp (contDiff_const.add contDiff_id)) c

include hN in
theorem neckAlong_nuB (c : X.I) : NeckAlong (X.𝓕.parO X.center c) (C.oB c) (C.nuB c) := by
  have := isEmpty_nodesB hN c
  have h0 : (C.b₀ + 0).1 c = (X.𝓕.parO X.center c).1 := by rw [add_zero]; exact C.b₀_fst c
  have h1 : Tendsto (fun w : C.Par => (C.b₀ + w).1 c) (𝓝 0) (𝓝 (X.𝓕.parO X.center c).1) := by rw [← h0]; exact (C.contDiff_parB c).continuous.tendsto 0
  exact neckAlong_parLog _ (C.contDiff_parB c).contDiffAt h0 ((h1.eventually ((X.𝓕.T.F c).isOpen_O.mem_nhds (X.𝓕.parO X.center c).2)).mono fun w a => optO_val _ a) fun w e => isEmptyElim e

/-- A glued surface without nodes has only parameters `≠ 0`. -/
theorem par_ne_zero_of_nodalPts {L : Type} {α : MarkedSurface L} {F : LocalFamily α} {o : F.O} (h : nodalPts (F.surf .exponential o).X = ∅) (e : α.X.nodes) : o.1.1 e ≠ 0 := fun h0 => by
  obtain ⟨y, rfl⟩ := exists_nodeOf e
  have h1 : (F.c .exponential o).at' y = 0 := gluingConst_eq_zero_iff.2 h0
  have h2 : y.1 ∈ F.𝒟.dom (F.c .exponential o) := (nodal_mem_dom_iff y).2 h1
  have h3 := Orientation.nodal_proj (o := o) h2 y.2
  rw [h] at h3; exact h3

include hN in
theorem nodalPts_glued (c : X.I) : nodalPts ((X'.𝓕.T.F (C.D.e c)).surf .exponential (X'.𝓕.parO p₀' (C.D.e c))).X = ∅ := by
  have := isEmpty_nodesB hN c
  refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
  obtain ⟨e, he⟩ := nodeOf ⟨p, hp⟩
  rw [← (C.D.χ c).nodes] at he
  obtain ⟨e', he', -⟩ := he
  rw [← (surfZero (F := X.𝓕.T.F c) (parO_centerB X c)).symm.nodes] at he'
  obtain ⟨e'', he'', -⟩ := he'
  exact isEmptyElim (⟨e'', he''⟩ : (markedPieces X.B X.P c).X.nodes)

include hN in
theorem neckAlong_nuB' (c : X.I) : NeckAlong (X'.𝓕.parO p₀' (C.D.e c)) (fun w => (C.D.g c).μ (movT (C.oB c) (C.qB c) w)) (C.nuB' c) := by
  have h1 := C.neckAlong_nuB hN c
  have ev := (tendsto_movT h1 (C.contMDiffAt_qB c) (C.qB_zero c)).eventually (C.D.g c).smooth
  have hs : ContDiffAt ℝ ∞ (fun w => ((C.D.g c).μ (movT (C.oB c) (C.qB c) w)).1) 0 := (ev.self_of_nhds.smooth _ (movT (C.oB c) (C.qB c)) 0 rfl (smoothInto_movT h1 (C.contMDiffAt_qB c))).1
  have h0 : (C.D.g c).μ (movT (C.oB c) (C.qB c) 0) = X'.𝓕.parO p₀' (C.D.e c) := by rw [movT_zero h1 (C.qB_zero c)]; exact (C.D.g c).start
  exact neckAlong_parLog _ hs (congrArg Subtype.val h0) (Eventually.of_forall fun _ => rfl) fun w e h => absurd h (par_ne_zero_of_nodalPts (C.nodalPts_glued hN c) e)

/-- The second component of the derivative of `parLog`. -/
theorem fderiv_parLog_snd {L : Type} {α : MarkedSurface L} {F : LocalFamily α} (o₀ : F.O) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : W → F.Param} {f' : W →L[ℝ] F.Param} (hf : HasFDerivAt f f' 0)
    (h : DifferentiableAt ℝ (fun w => parLog o₀ (f w)) 0) (d : W) : (fderiv ℝ (fun w => parLog o₀ (f w)) 0 d).2 = (f' d).2 := by
  have h1 : HasFDerivAt (fun w => (f w).2 - o₀.1.2) ((ContinuousLinearMap.snd ℝ _ _).comp f') 0 := hf.snd.sub_const _
  exact congrArg (fun S : W →L[ℝ] _ => S d) (h.hasFDerivAt.snd.unique h1)

include hN in
theorem fderiv_nuB (c : X.I) (d : C.Par) : (fderiv ℝ (C.nuB c) 0 d).2 = (d.1 c).2 := by
  have h1 : HasFDerivAt (fun w : C.Par => (C.b₀ + w).1) ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.id ℝ C.Par)) 0 := ((hasFDerivAt_id (0 : C.Par)).const_add C.b₀).fst
  have h2 := hasFDerivAt_pi'.1 h1 c
  exact fderiv_parLog_snd (X.𝓕.parO X.center c) h2 ((C.neckAlong_nuB hN c).smooth.differentiableAt (by simp)) d

/-! ## 2. The velocity on the whole surface -/

/-- The glued pieces of `Ψ'(p₀')`. -/
abbrev _root_.SFT.ChartData.glPieces (X' : ChartData δ) (p₀' : X'.Sp 0) (c' : X'.I) : NodalSurface 0 := ((X'.𝓕.T.F c').surf .exponential (X'.𝓕.parO p₀' c')).X

/-- `Φ₀` on a piece of the domain of the centre. -/
def pcIso (c : X.I) : (X.Y c).Iso (X'.glPieces p₀' (C.D.e c)) := (surfZero (F := X.𝓕.T.F c) (parO_centerB X c)).symm.trans (C.D.χ c)

/-- **`Φ₀` as an isomorphism from the domain of the centre to the union of the glued pieces.** -/
def glIso : X.Srf.Iso (NodedSurface.sigma (X'.glPieces p₀')) := NodedSurface.sigmaIso C.D.e C.pcIso

theorem glIso_apply (c : X.I) (y : (X.Y c).S) : C.glIso.φ ⟨c, y⟩ = ⟨C.D.e c, (C.pcIso c).φ y⟩ := rfl

/-- The curves of points of the centre: the images of `Φ₀(y)` under the inverse isomorphisms. -/
def bkB (w : C.Par) (x : X.Srf.S) : X.Srf.S := ⟨x.1, (surfZero (F := X.𝓕.T.F x.1) (parO_centerB X x.1)).φ (movedBack (C.D.g x.1) (C.oB x.1) (C.qB x.1) w ((C.pcIso x.1).φ x.2))⟩

/-- **The variations of the glued surface `Ψ'(p₀')`** on the domain of the centre: the variables are `(dR + i dϑ, dv)` on every piece. -/
def glVar [Nonempty X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S] :
    DomainVar X.Srf.j (C.glIso.φ ⁻¹' {x | x.2 ∈ ((X'.𝓕.T.F x.1).surf .exponential (X'.𝓕.parO p₀' x.1)).Z}) (NeckVars X'.𝓕 p₀') :=
  DomainVar.pullSigma C.glIso fun c' => neckVarN (X'.𝓕.parO p₀' c') (X'.𝓕.T.isUniformizing c')

/-- The special points are the points `y_i` which do not move. -/
theorem exists_label (hN : (NodedSurface.sigma X.Y).nodalPts = ∅) {c : X.I} {y : (X.Y c).S} (hy : (⟨c, y⟩ : X.Srf.S) ∈ X.B.special) : ∃ i, C.D.y c i = y ∧ ∀ w, C.qB c w i = C.D.y c i := by
  have key : ∀ l, l ≠ PointLabel.extra → y ∈ (markedPieces X.B X.P c).P l → ∃ i, C.D.y c i = y ∧ ∀ w, C.qB c w i = C.D.y c i := fun l hl h => by
    rw [← C.D.image_label c hl] at h
    obtain ⟨i, hi, rfl⟩ := h
    exact ⟨i, rfl, fun w => C.D.ptOf_label X'.pts_subset _ c (by rw [show markLabel _ i = l from hi]; exact hl)⟩
  rcases hy with ((h | h) | h) | h
  · exact key .neg (by simp) h
  · exact key .mark (by simp) h
  · exact key .pos (by simp) h
  · exact absurd h (by rw [hN]; exact notMem_empty _)

theorem pull_glVar [Nonempty X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S] (v' : NeckVars X'.𝓕 p₀') (c : X.I) :
    (HolEmb.mkSigma X.Y c).pullΩ (C.glVar.A v') = (HolEmb.ofDiffeo (C.pcIso c).holo).pullΩ ((neckVar (X'.𝓕.parO p₀' (C.D.e c)) (X'.𝓕.T.isUniformizing (C.D.e c))).A (v' (C.D.e c))) := by
  have h2 := DomainVar.pullΩ_pullSigma C.glIso (fun c' => neckVarN (X'.𝓕.parO p₀' c') (X'.𝓕.T.isUniformizing c')) (HolEmb.mkSigma X.Y c) (C.D.e c) (HolEmb.ofDiffeo (C.pcIso c).holo) (fun y => rfl) v'
  exact h2.trans (congrArg (HolEmb.ofDiffeo (C.pcIso c).holo).pullΩ (neckVarN_A (X'.𝓕.parO p₀' (C.D.e c)) (X'.𝓕.T.isUniformizing (C.D.e c)) (v' (C.D.e c))))

/-- The form on a piece. -/
def pcForm (v : X.𝓕.DefPar) (v' : NeckVars X'.𝓕 p₀') (c : X.I) : Omega01 (X.Y c).j :=
  (Complex.I / 2) • ((X.𝓕.pieceVar c).A (v c) - (HolEmb.ofDiffeo (C.pcIso c).holo).pullΩ ((neckVar (X'.𝓕.parO p₀' (C.D.e c)) (X'.𝓕.T.isUniformizing (C.D.e c))).A (v' (C.D.e c))))

theorem sum_pcForm [Nonempty X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S] (v : X.𝓕.DefPar) (v' : NeckVars X'.𝓕 p₀') :
    (DomainVar.sumΩ (C.pcForm v v') : Omega01 X.Srf.j) = (Complex.I / 2) • (X.𝓕.domainVar.A v - C.glVar.A v') := DomainVar.omega_ext_sigma fun c => by
  have h1 : (HolEmb.mkSigma X.Y c).pullΩ (X.𝓕.domainVar.A v) = (X.𝓕.pieceVar c).A (v c) := DomainVar.pull_sumΩ (fun c => (X.𝓕.pieceVar c).A (v c)) c
  refine (DomainVar.pull_sumΩ (C.pcForm v v') c).trans ?_
  rw [map_smul, map_sub, C.pull_glVar v' c]
  exact congrArg (fun A => (Complex.I / 2) • (A - _)) h1.symm

include hN in
/-- The velocity on a piece. -/
theorem exists_velocityPc {θ : ℝ → C.Par} {θd : C.Par} (hθ : HasDerivAt θ θd 0) (hθ0 : θ 0 = 0) {v : X.𝓕.DefPar} (hv : ∀ c, v c = (θd.1 c).2)
    {v' : NeckVars X'.𝓕 p₀'} (hv' : ∀ c, v' (C.D.e c) = fderiv ℝ (C.nuB' c) 0 θd) (c : X.I) :
    ∃ ξ : (X.Y c).S → E2, SmoothVectorField ξ ∧ IsDbar (X.Y c).j ξ (C.pcForm v v' c).val ∧
      (∀ y, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => (surfZero (F := X.𝓕.T.F c) (parO_centerB X c)).φ (movedBack (C.D.g c) (C.oB c) (C.qB c) (θ t) ((C.pcIso c).φ y))) 0 ∧
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => (surfZero (F := X.𝓕.T.F c) (parO_centerB X c)).φ (movedBack (C.D.g c) (C.oB c) (C.qB c) (θ t) ((C.pcIso c).φ y))) 0 (1 : ℝ) = ξ y) ∧
      ∀ i, (∀ w, C.qB c w i = C.D.y c i) → ξ (C.D.y c i) = 0 := by
  have := isEmpty_nodesB hN c
  obtain ⟨ξ, k1, k2, k3, k4⟩ := exists_pieceVelocity (C.D.g c) (C.neckAlong_nuB hN c) (C.contMDiffAt_qB c) (C.qB_zero c) (C.neckAlong_nuB' hN c) (X.𝓕.T.isUniformizing c) (X'.𝓕.T.isUniformizing (C.D.e c))
    (A := (X.𝓕.pieceVar c).A) (X.𝓕.pieceVar_val c) (parO_centerB X c) (C.D.start c) hθ hθ0
  refine ⟨ξ, k1, ?_, k3, fun i hi => k4 i (Eventually.of_forall hi)⟩
  rw [pcForm, hv, hv', ← C.fderiv_nuB hN]
  exact k2

include hN in
/-- **The velocity of the isomorphisms on the domain of the centre.** -/
theorem exists_velocityB [Nonempty X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S] {θ : ℝ → C.Par} {θd : C.Par} (hθ : HasDerivAt θ θd 0) (hθ0 : θ 0 = 0) {v : X.𝓕.DefPar} (hv : ∀ c, v c = (θd.1 c).2)
    {v' : NeckVars X'.𝓕 p₀'} (hv' : ∀ c, v' (C.D.e c) = fderiv ℝ (C.nuB' c) 0 θd) :
    ∃ η : X.Srf.S → E2, SmoothVectorField η ∧ (∀ x ∈ X.B.special, η x = 0) ∧ IsDbar X.Srf.j η ((Complex.I / 2) • (X.𝓕.domainVar.A v - C.glVar.A v')).val ∧
      ∀ x, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => C.bkB (θ t) x) 0 ∧ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => C.bkB (θ t) x) 0 (1 : ℝ) = η x := by
  choose ξ k1 k2 k3 k4 using C.exists_velocityPc hN hθ hθ0 hv hv'
  obtain ⟨η, e1, e2, e3⟩ := exists_field_sigma (Y := X.Y) ξ (C.pcForm v v') k1 k2
  refine ⟨η, e1, fun x hx => ?_, ?_, fun ⟨c, y⟩ => ?_⟩
  · obtain ⟨c, y⟩ := x
    obtain ⟨i, rfl, hi⟩ := C.exists_label hN hx
    exact (e3 c _).trans (k4 c i hi)
  · rw [← C.sum_pcForm]; exact e2
  · obtain ⟨a1, a2⟩ := k3 c y
    have b1 := contMDiff_sigmaMk' (Y := X.Y) (k := ∞) c ((surfZero (F := X.𝓕.T.F c) (parO_centerB X c)).φ (movedBack (C.D.g c) (C.oB c) (C.qB c) (θ 0) ((C.pcIso c).φ y)))
    have b2 := HasMFDerivAt.comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E2)) (I'' := 𝓘(ℝ, E2)) (0 : ℝ) (b1.mdifferentiableAt (by simp)).hasMFDerivAt a1.hasMFDerivAt
    refine ⟨b2.mdifferentiableAt, (congrArg (fun T : ℝ →L[ℝ] E2 => T 1) b2.mfderiv).trans ?_⟩
    rw [e3]
    refine Eq.trans ?_ a2
    exact congrArg (fun T : E2 →L[ℝ] E2 => T _) (mfderiv_sigmaMk (J₀ := 𝓘(ℝ, E2)) (M := fun c => (X.Y c).S) c _)

end SFT.Perturbation.Change
