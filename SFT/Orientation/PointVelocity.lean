import SFT.Orientation.PointIso
import SFT.Orientation.ChangeDeriv

/-!
# The derivative of a transition from the centre of a chart to a point of another chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §2.3 and §18.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179 (2017), §2.1, Theorem 2.19 and Theorem 3.13.

`ChangeLift.lean` and `ChangeDeriv.lean` treat the transition `f` from the centre of a chart `X` to the centre of a chart `X'`. Here the target is an arbitrary point `p₀' = (·, v₀')` of `X'`. The surfaces of the centres have no nodal points; so the building at `p₀'` lives on the
surface `S'` of the centre of `X'` with the structure `j'(v₀')`, and `Φ₀` gives an isomorphism `e : (S, j) → (S', j'(v₀'))` (`ChartData.isoPt`).

* `Change.lift_eq_isoPt`: at the centre of `X` the maps `θ_b : S' → S` are the inverse of `e`; `exists_lift_pt`, `eventually_holo_all_pt`, `lift_special_pt`, `eventually_lift_special_pt`.
* **`Change.exists_velocity_pt`**: the derivative of `f` at the centre, in terms of the variations: if `f` has the derivative `w'` along a curve with the velocity `q'`, there are a vector field `η` with zeros at the special points and a number `r` with
  `∂̄ η = ½ i (A(v) - e^* A'(v'))` and `ũ'(w')(e(y)) = DΘ (ũ(q')(y) + dũ(y) η(y)) + (r, 0)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation.Change

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData Filler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

attribute [local instance] marksFintype fintypeFreeX

variable {X X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')} (C : Change X X' hp' Φ₀)
  (hN : (NodedSurface.sigma X.Y).nodalPts = ∅) (hN' : (NodedSurface.sigma X'.Y).nodalPts = ∅)

/-! ## 1. The maps `θ_b` -/

include hN' in
/-- **At the centre of `X` the lifts are given by the inverse of `e`.** -/
theorem lift_eq_isoPt {x : (NodedSurface.sigma X'.Y).S} {s : (NodedSurface.sigma X.Y).S} (h : LiftAt C.D X'.K C.b₀ x s) : s = (isoPt hN' Φ₀).φ.symm x := by
  have h1 : (isoPt hN' Φ₀).φ s = x := (isoPt_eq_iff hN' Φ₀).2 (C.lift_apply (mem_domAll hN' hp' x) h)
  rw [← h1]; exact ((isoPt hN' Φ₀).φ.symm_apply_apply s).symm

include hN' in
/-- **The maps `θ_b`** are defined on the whole surface, and smooth in both variables. -/
theorem exists_lift_pt : ∃ (θ : C.Par → (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma X.Y).S) (V : Set C.Par), IsOpen V ∧ C.b₀ ∈ V ∧
    ∀ b ∈ V, ∀ x, ContMDiffAt (𝓘(ℝ, C.Par).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : C.Par × (NodedSurface.sigma X'.Y).S => θ z.1 z.2) (b, x) ∧ LiftAt C.D X'.K b x (θ b x) := by
  obtain ⟨θ, -, h2⟩ := exists_liftMap (D := C.D) (K' := X'.K) X'.pts_subset (hO X) (plumb_center X) (C' := univ) isCompact_univ fun x _ =>
    ⟨mem_dom_of_noNode hN' x.1 _ x.2, fun h => (Set.ext_iff.1 hN' x).1 (mem_nodalPts_sigma.2 h)⟩
  obtain ⟨V, v1, v2, v3⟩ := _root_.mem_nhds_iff.1 h2
  exact ⟨θ, V, v2, v3, fun b hb x => v1 hb x (mem_univ x)⟩

include hN hN' in
/-- **The maps `θ_b` are holomorphic** from the complex structure of `f (p)` to the one of `p`, at all points. -/
theorem eventually_holo_all_pt {θ : C.Par → (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma X.Y).S} {V : Set C.Par} (hV : IsOpen V) (hb : C.b₀ ∈ V)
    (hθ : ∀ b ∈ V, ∀ x, ContMDiffAt (𝓘(ℝ, C.Par).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : C.Par × (NodedSurface.sigma X'.Y).S => θ z.1 z.2) (b, x) ∧ LiftAt C.D X'.K b x (θ b x)) :
    ∀ᶠ p in 𝓝 X.center, Left X p → ∀ x v, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (θ (C.parAt p)) x ((MultiDisks.withK (X'.str (C.f p))).j.J x v) =
      (MultiDisks.withK (X.str p)).j.J (θ (C.parAt p) x) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (θ (C.parAt p)) x v) := by
  filter_upwards [C.tendsto_parAt.eventually (hV.mem_nhds hb), C.eventually_iso_left] with p a2 a3 hp x v
  obtain ⟨-, b2, hb', hq, Ψ, hΨ⟩ := a3 hp
  set b := C.parAt p
  have key : ∀ x', θ b x' ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) ∧ Ψ.φ.φ (X.pr p (θ b x')) = X'.pr (C.f p) x' := fun x' => C.iso_lift b2 hΨ (hθ b a2 x').2
  have hxd : x ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (C.f p).1) := mem_domAll hN' hq x
  obtain ⟨k1, k2⟩ := key x
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (θ b) x :=
    (ContMDiffAt.comp (I' := 𝓘(ℝ, C.Par).prod 𝓘(ℝ, E2)) (g := fun z : C.Par × (NodedSurface.sigma X'.Y).S => θ z.1 z.2) (f := fun x => (b, x)) x (hθ b a2 x).1 (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (X.pr p) (θ b x) := MultiDisks.mdifferentiableAt_proj (X.𝓕.agrees_parO p) k1
  let D₁ : E2 →L[ℝ] E2 := MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) (θ b x)
  let D₂ : E2 →L[ℝ] E2 := MultiDisks.D X'.𝓕.𝔅.𝒟 (gluePar (C.f p).1) (X'.𝓕.agrees_parO (C.f p)) x
  let D₃ : E2 →L[ℝ] E2 := Ψ.φ.D (X.pr p (θ b x))
  let T : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (θ b) x
  have e1 : ∀ w, D₃ (D₁ (T w)) = D₂ w := fun w => by
    have h1 := (Ψ.φ.mdiff (X.pr p (θ b x))).hasMFDerivAt.comp x (hd1.hasMFDerivAt.comp x hd.hasMFDerivAt)
    have h2 : (Ψ.φ.φ ∘ X.pr p ∘ θ b) =ᶠ[𝓝 x] X'.pr (C.f p) := Eventually.of_forall fun x' => (key x').2
    exact (congrArg (fun A : E2 →L[ℝ] E2 => A w) (h2.symm.mfderiv_eq.trans h1.mfderiv)).symm
  have i1 : Injective D₁ := (MultiDisks.D_bijective (X.𝓕.agrees_parO p) k1).1
  have i3 : Injective D₃ := Ψ.φ.D_injective _
  refine i1 (i3 ((e1 _).trans ?_))
  have f1 : D₁ ((MultiDisks.withK (X.str p)).j.J (θ b x) (T v)) = _ := MultiDisks.D_J (X.𝓕.agrees_parO p) k1 (T v)
  have f2 : D₂ ((MultiDisks.withK (X'.str (C.f p))).j.J x v) = _ := MultiDisks.D_J (X'.𝓕.agrees_parO (C.f p)) hxd v
  have f3 := Ψ.φ.D_J (X.pr p (θ b x)) (D₁ (T v))
  rw [f2]
  refine Eq.trans ?_ (congrArg D₃ f1).symm
  refine Eq.trans ?_ f3.symm
  have f4 : (Ψ.φ.D (X.pr p (θ b x))) (D₁ (T v)) = D₂ v := e1 v
  rw [f4]
  exact congrArg (fun ζ => (X'.glued (C.f p) hq).dom.j.J ζ (D₂ v)) k2.symm

include hN hN' in
/-- **The maps `θ_b` are constant in `b` at the special points.** -/
theorem lift_special_pt {p : X.Sp 0} (hp : p ∈ C.M.U) {x : (NodedSurface.sigma X'.Y).S} (hx : x ∈ X'.B.special) {s s₀ : (NodedSurface.sigma X.Y).S} (h : LiftAt C.D X'.K (C.parAt p) x s) (h₀ : LiftAt C.D X'.K C.b₀ x s₀) : s = s₀ := by
  -- a special point is a marked point which does not move
  have key : ∀ {p : X.Sp 0} (_ : p ∈ C.M.U) (c : X.I) (i : (markedPieces X'.B X'.P (C.D.e c)).marks) (_ : (⟨C.D.e c, i.1⟩ : (NodedSurface.sigma X'.Y).S) ∈ X'.B.special) {s : (NodedSurface.sigma X.Y).S}
      (_ : LiftAt C.D X'.K (C.parAt p) ⟨C.D.e c, i.1⟩ s), s = ⟨c, C.D.y c i⟩ := fun {p} hp c i hi {s} h => by
    obtain ⟨y, rfl, h1, h2⟩ := LiftAt.iff.1 h
    have h3 := C.M.apply p hp _ (C.M.mem_V p hp) c i
    have h4 := (PtGerm.inv_apply (C.D.g c) (C.M.germ p hp _ (C.M.mem_V p hp) c)).1
    have h5 := (congrArg _ h3).symm.trans (h4 _)
    have h6 : ptOf (C.D.y c) (C.D.xiOf X'.K (C.M.x p) c) i = C.D.y c i := by
      have h7 : C.D.xiOf X'.K (C.M.x p) c i = ptZero (C.D.y c) i := dif_neg fun h => (X'.con _ h).1 hi
      change (chartAt E2 (C.D.y c i)).symm _ = _
      rw [h7]
      exact (chartAt E2 (C.D.y c i)).left_inv (mem_chart_source E2 _)
    rw [h6] at h5
    have h8 : (X.𝓕.S.G c).𝒟.proj (GluingProfile.exponential.par (tauB C.D X'.K (C.parAt p) c).1) y = (X.𝓕.S.G c).𝒟.proj (GluingProfile.exponential.par (tauB C.D X'.K (C.parAt p) c).1) (C.D.y c i) := h2.trans h5
    rcases (proj_eq_iff h1 (mem_dom_of_noNode hN c _ _)).1 h8 with h9 | ⟨x, -⟩
    · rw [h9]
    · exact absurd (mem_nodalPts_sigma.2 x.2 : (⟨c, x.1⟩ : (NodedSurface.sigma X.Y).S) ∈ (NodedSurface.sigma X.Y).nodalPts) (by rw [hN]; exact notMem_empty _)
  obtain ⟨c, q, rfl⟩ := exists_pre C.D.e x
  have hm : q ∈ (markedPieces X'.B X'.P (C.D.e c)).marks := by
    rcases hx with h1 | h1
    · exact mem_marks_markedPieces.2 (Or.inl h1)
    · exact absurd h1 (by rw [hN']; exact notMem_empty _)
  have h1 := key hp c ⟨q, hm⟩ hx h
  have h2 := key C.M.mem_U c ⟨q, hm⟩ hx (s := s₀) (by rw [C.parAt_center]; exact h₀)
  exact h1.trans h2.symm

include hN hN' in
/-- **Near the centre the maps `θ_b` agree with the isomorphism of the centres at the special points.** -/
theorem eventually_lift_special_pt {θ : C.Par → (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma X.Y).S} {V : Set C.Par} (hV : IsOpen V) (hb : C.b₀ ∈ V) (hθ : ∀ b ∈ V, ∀ x, LiftAt C.D X'.K b x (θ b x)) :
    ∀ᶠ p in 𝓝 X.center, ∀ x ∈ X'.B.special, θ (C.parAt p) x = (isoPt hN' Φ₀).φ.symm x := by
  filter_upwards [C.tendsto_parAt.eventually (hV.mem_nhds hb), C.M.isOpen_U.mem_nhds C.M.mem_U] with p h1 h2 x hx
  exact (C.lift_special_pt hN hN' h2 hx (hθ _ h1 x) (hθ _ hb x)).trans (C.lift_eq_isoPt hN' (hθ _ hb x))

/-! ## 2. The derivative of the transition -/

/-- The derivative of `t ↦ ũ_t (y)`, at an arbitrary point. -/
theorem hasDerivAt_uOf_pt {X : ChartData δ} {p : ℝ → X.Sp 0} {p₀ p' : X.Sp 0} (h0 : p 0 = p₀) (hp : HasDerivAt p p' 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ X.B.punct) : HasDerivAt (fun t => uOf (p t) y) (derMap X.𝓕.𝔅 X.L p₀.1.2.2 y p'.1.2.2) 0 := by
  let L : X.Sp 0 →L[ℝ] (ZSp δ X.hB X.N) 0 := (ContinuousLinearMap.snd ℝ (FloorNode X.B → ℂ) ((ZSp δ X.hB X.N) 0)) ∘L (ContinuousLinearMap.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (ZSp δ X.hB X.N) 0)) ∘L (ContinuousLinearMap.fst ℝ _ X.𝓕.DefPar)
  have h1 := hasFDerivAt_mapOf (𝔅 := X.𝓕.𝔅) (L := X.L) p₀.1.2.2 hy
  exact h1.comp_hasDerivAt_of_eq (0 : ℝ) (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp) (by rw [h0])

include hN in
/-- **The parameters of the transition are differentiable** along a curve. -/
theorem exists_hasDerivAt_parAt_pt {q : ℝ → X.Sp 1} {q' : X.Sp 1} (h0 : X.Sp.toBase 1 (q 0) = X.center) (hq : HasDerivAt q q' 0) : ∃ b' : C.Par, HasDerivAt (fun t => C.parAt (X.Sp.toBase 1 (q t))) b' 0 := by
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

/-- Finitely many points off the punctures and the nodal points have a common compact neighbourhood of this kind. -/
theorem exists_core_near_pt {F : Set (NodedSurface.sigma X'.Y).S} (hF : F.Finite) {θ : C.Par → (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma X.Y).S} {V : Set C.Par} (hV : IsOpen V) (hb : C.b₀ ∈ V)
    (hθ : ∀ x ∈ F, ContinuousAt (fun b => θ b x) C.b₀) (hoff : ∀ x ∈ F, θ C.b₀ x ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) :
    ∃ (V' : Set C.Par) (K₀ : Set (NodedSurface.sigma X.Y).S), IsOpen V' ∧ C.b₀ ∈ V' ∧ V' ⊆ V ∧ Core X K₀ ∧ ∀ b ∈ V', ∀ x ∈ F, θ b x ∈ K₀ := by
  have hG : IsOpen (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts)ᶜ := (X.hB.finite_punct.isClosed.union (NodedSurface.sigma X.Y).finite_nodalPts.isClosed).isOpen_compl
  obtain ⟨K₀, k1, k2, k3⟩ := exists_compact_between (hF.image (θ C.b₀)).isCompact hG (by rintro _ ⟨x, hx, rfl⟩; exact hoff x hx)
  have h1 : ∀ᶠ b in 𝓝 C.b₀, ∀ x ∈ F, θ b x ∈ K₀ := (Set.Finite.eventually_all hF).2 fun x hx => (hθ x hx).eventually (mem_interior_iff_mem_nhds.1 (k2 ⟨x, hx, rfl⟩))
  obtain ⟨V', v1, v2, v3⟩ := _root_.mem_nhds_iff.1 (h1.and (hV.mem_nhds hb))
  exact ⟨V', K₀, v2, v3, fun b hb => (v1 hb).2, ⟨k1, k3⟩, fun b hb => (v1 hb).1⟩

include hN in
/-- **The derivative of the transition** at the centre of `X`, with values at `p₀'`. -/
theorem exists_velocity_pt (hT : X.B.top = 0) (hT' : X'.B.top = 0) (D : X.FormData) (hs' : SmoothJ X'.strJ p₀'.2) {q : ℝ → X.Sp 1} {q' : X.Sp 1} (h0 : X.Sp.toBase 1 (q 0) = X.center) (hq : HasDerivAt q q' 0) (hm : ∀ᶠ t in 𝓝 (0 : ℝ), X.Sp.toBase 1 (q t) ∈ X.O)
    {w' : X'.Sp 0} (hf : HasDerivAt (fun t => C.f (X.Sp.toBase 1 (q t))) w' 0) :
    ∃ (r : ℝ) (η : X.Srf.S → E2), SmoothVectorField η ∧ (∀ x ∈ X.B.special, η x = 0) ∧
      IsDbar X.Srf.j η ((Complex.I / 2) • (X.𝓕.domainVar.A (X.Sp.toBase 1 q').2 - (isoHol (isoPt hN' Φ₀)).pullΩ (KSfield X'.strJ hs' w'.2))).val ∧
      ∀ y ∉ X.B.punct, derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 ((isoPt hN' Φ₀).φ y) w'.1.2.2 =
        ((derMap X.𝓕.𝔅 X.L X.v₀ y (X.Sp.toBase 1 q').1.2.2 + X.Srf.d (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀) y (η y)).1 + r,
          fderiv ℝ C.Θ (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2 (derMap X.𝓕.𝔅 X.L X.v₀ y (X.Sp.toBase 1 q').1.2.2 + X.Srf.d (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀) y (η y)).2) := by
  classical
  obtain ⟨θ, V, hV, hb, hθ⟩ := C.exists_lift_pt hN'
  let p : ℝ → X.Sp 0 := fun t => X.Sp.toBase 1 (q t)
  have hp : HasDerivAt p (X.Sp.toBase 1 q') 0 := (X.Sp.toBase 1).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hq
  have hp0 : p 0 = X.center := h0
  have hpt : Tendsto p (𝓝 0) (𝓝 X.center) := hp0 ▸ hp.continuousAt.tendsto
  have hL : ∀ᶠ t in 𝓝 (0 : ℝ), Left X (p t) := hm.mono fun t ht => left_of_mem ht
  obtain ⟨b', hb'⟩ := C.exists_hasDerivAt_parAt_pt hN h0 hq
  let B : ℝ → C.Par := fun t => C.parAt (p t)
  have hB' : HasDerivAt B b' 0 := hb'
  have hB0 : B 0 = C.b₀ := by change C.parAt (p 0) = _; rw [hp0]; exact C.parAt_center
  have hcont : ∀ z : (NodedSurface.sigma X'.Y).S, ContinuousAt (fun b => θ b z) C.b₀ := fun z =>
    (hθ _ hb z).1.continuousAt.comp (f := fun b => (b, z)) (Continuous.prodMk_left z).continuousAt
  let e := isoPt hN' Φ₀
  let g := e.φ.symm
  have hne : Nonempty (NodedSurface.sigma X.Y).S := ⟨(X.A.nonempty 0).choose⟩
  have hne' : Nonempty (NodedSurface.sigma X'.Y).S := ⟨(X'.A.nonempty 0).choose⟩
  let bt : ℝ → (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma X.Y).S := fun t => θ (B t)
  have hbt0 : ∀ x, bt 0 x = g x := fun x => by
    change θ (B 0) x = _; rw [hB0]; exact C.lift_eq_isoPt hN' (hθ _ hb x).2
  -- the velocity
  have hm' : ∀ᶠ t in 𝓝 (0 : ℝ), C.f (p t) ∈ X'.O := by
    filter_upwards [hpt.eventually C.eventually_iso, hm] with t h1 h2 using (h1 h2).2.2.choose
  let s₂ : X.Sp 0 →L[ℝ] X.VS := ContinuousLinearMap.snd ℝ _ X.𝓕.DefPar
  let s₂' : X'.Sp 0 →L[ℝ] X'.VS := ContinuousLinearMap.snd ℝ _ X'.𝓕.DefPar
  have hv : HasDerivAt (fun t => s₂ (p t)) (s₂ (X.Sp.toBase 1 q')) 0 := s₂.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp
  have hv' : HasDerivAt (fun t => s₂' (C.f (p t))) (s₂' w') 0 := s₂'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf
  have v0 : (p 0).2 = 0 := by rw [hp0]; rfl
  have v0' : (C.f (p 0)).2 = p₀'.2 := by rw [hp0, C.f_center]
  have hs : SmoothJ X.strJ (0 : X.VS) := (eventually_strJ D X.center_mem).self_of_nhds.1
  have j0 : X.strJ 0 = X.Srf.j := acs_ext fun y => strJ_zero y
  have hhol : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x w, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (bt t) x : E2 →L[ℝ] E2) ((X'.strJ (C.f (p t)).2).J x w) = (X.strJ (p t).2).J (bt t x) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (bt t) x : E2 →L[ℝ] E2) w) := by
    filter_upwards [hpt.eventually (C.eventually_holo_all_pt hN hN' hV hb hθ), hL, hm, hm'] with t h1 h2 h3 h4 x w
    have h5 := h1 h2 x w
    rw [withK_str h3, withK_str h4] at h5
    exact h5
  have hdb := isDbar_of_variation (X := (NodedSurface.sigma X'.Y).conn) (Y := (NodedSurface.sigma X.Y).conn) (g := g) (b := bt) (θ := B) (θd := b') (j := X'.strJ) (j' := X.strJ) (v := fun t => (C.f (p t)).2) (v' := fun t => (p t).2)
    (by rw [v0']; exact hs') (by rw [v0]; exact hs) hv' hv (k := X'.strJ p₀'.2) (k' := X.Srf.j) (congrArg X'.strJ v0') (by simp only [v0]; exact j0) e.symm.holo
    (fun x => ⟨fun z => θ z.1 z.2, by rw [hB0]; exact (hθ _ hb x).1, Eventually.of_forall fun z => rfl⟩) hB' hbt0 (fun y => hhol.mono fun t h => h y)
    (KSfield X'.strJ hs' w'.2) (X.𝓕.domainVar.A (X.Sp.toBase 1 q').2) (fun x => by simp only [v0']; rfl) (fun x => by simp only [v0]; exact domainVar_val_strJ hs _ x)
  -- the values of the maps
  have hθd : ∀ x, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => bt t x) 0 := fun x =>
    MDifferentiableAt.comp (I' := 𝓘(ℝ, C.Par).prod 𝓘(ℝ, E2)) (0 : ℝ) (g := fun z : C.Par × (NodedSurface.sigma X'.Y).S => θ z.1 z.2) (f := fun t => (B t, x)) (by rw [hB0]; exact (hθ _ hb x).1.mdifferentiableAt (by simp))
      (hB'.differentiableAt.mdifferentiableAt.prodMk mdifferentiableAt_const)
  have hge : ∀ y, g (e.φ y) = y := fun y => e.φ.symm_apply_apply y
  have hpun : ∀ x, x ∉ X'.B.punct → g x ∉ X.B.punct := fun x hx h => hx ((C.lift_center (mem_domAll hN' hp' x) (hθ _ hb x).2).1.2 (by rw [C.lift_eq_isoPt hN' (hθ _ hb x).2]; exact h))
  have hpun' : ∀ y, y ∉ X.B.punct → e.φ y ∉ X'.B.punct := fun y hy h => hy (by
    have h1 := (C.lift_center (mem_domAll hN' hp' (e.φ y)) (hθ _ hb (e.φ y)).2).1.1 h
    rw [C.lift_eq_isoPt hN' (hθ _ hb (e.φ y)).2] at h1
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
    have h1 : e.φ x ∈ X'.B.special := (mem_special_isoPt hN hN' Φ₀ x).1 hx
    have h2 : (fun t => bt t (e.φ x)) =ᶠ[𝓝 0] fun _ => x := by
      filter_upwards [hpt.eventually (C.eventually_lift_special_pt hN hN' hV hb fun b hb x => (hθ b hb x).2)] with t ht
      exact (ht _ h1).trans (hge x)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => bt t (e.φ x)) 0 (1 : ℝ) = 0
    have h3 := h2.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E2))
    have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => bt t (e.φ x)) 0 (0 : ℝ →L[ℝ] E2) := (hasMFDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h2
    exact congrArg (fun T : ℝ →L[ℝ] E2 => T 1) h4.mfderiv
  · -- the values
    suffices key : ∀ x : (NodedSurface.sigma X'.Y).S, x ∉ X'.B.punct → g x = y → derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 x w'.1.2.2 = ((G y).1 + -r₀, fderiv ℝ C.Θ (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y).2 (G y).2) from key _ (hpun' y hy) (hge y)
    intro x hxp hgx
    have hK : Core X' {x} := ⟨isCompact_singleton, fun z hz => by rw [mem_singleton_iff.1 hz, hN', union_empty]; exact hxp⟩
    have hF : ({x} ∪ anchorSet X' : Set (NodedSurface.sigma X'.Y).S).Finite := (finite_singleton x).union (finite_iUnion fun i => (X'.A.Υ i).finite_toSet)
    have hFc := hK.union (core_anchorSet X')
    obtain ⟨V', K₀, w1, w2, w3, w4, w5⟩ := C.exists_core_near_pt (θ := θ) hF hV hb (fun z _ => hcont z)
      fun z hz => by rw [C.lift_eq_isoPt hN' (hθ _ hb z).2, hN, union_empty]; exact hpun z fun h => hFc.2 z hz (Or.inl h)
    have h1 := C.eventually_uOf hK (visible_point hN' p₀' hK) w1 w2 w4 (fun z _ => (C.lift_center (mem_domAll hN' hp' z) (hθ _ hb z).2).2)
      (fun b hb z hz => ⟨(hθ b (w3 hb) z).2, w5 b hb z hz, (hfl0 _).trans (hfl0 _).symm⟩)
    have h2 : (fun t => uOf (C.f (p t)) x) =ᶠ[𝓝 0] fun t => C.newU θ (B t) (uOf (p t)) x := by
      filter_upwards [hpt.eventually h1, hm] with t a b using a b x rfl
    have h3 : HasDerivAt (fun t => uOf (C.f (p t)) x) (derMap X'.𝓕.𝔅 X'.L p₀'.1.2.2 x w'.1.2.2) 0 := hasDerivAt_uOf_pt (p := fun t => C.f (p t)) (by change C.f (p 0) = _; rw [hp0, C.f_center]) hf hxp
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
