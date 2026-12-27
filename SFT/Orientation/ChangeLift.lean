import SFT.Perturbation.ProductPositionCylVarTransition
import SFT.Perturbation.ProductPositionCylVarCurve

/-!
# The change of the domain between two charts whose centres have no nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §2.3 and §18.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179 (2017), Theorem 2.19 and Theorem 3.13.

Let `f` be the transition from the centre of a chart `X` to the centre of a chart `X'` over an isomorphism `Φ₀`, and let the surfaces of the centres have no nodal points. For `p` near the centre the isomorphism
of the building of `p` with the one of `f (p)` is then a diffeomorphism of the fixed surfaces. Its inverse `θ_b : S' → S`, `b` the parameters of `p`, has these properties.

* `exists_lift`: `θ` is smooth in both variables on the whole of `S'`; `lift_centre`: at the centre it is the inverse of `Φ₀`, read on `S` and `S'` (`isoAt`).
* `eventually_holo_all`: `θ_b` is holomorphic from the complex structure of `f (p)` to the one of `p`, at all points.
* `eventually_lift_special`: `θ_b` takes the punctures and the marked points of `S'` to the ones of `S`, and does not depend on `b` there.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation.Change

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

attribute [local instance] marksFintype

variable {X X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')} (C : Change X X' hp' Φ₀)

/-! ## 1. The isomorphism of the centres -/

/-- **At the base point the lifts are given by `Φ₀`**, for two charts. -/
theorem lift_apply {x : (NodedSurface.sigma X'.Y).S} {s : (NodedSurface.sigma X.Y).S} (hx : x ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1)) (h : LiftAt C.D X'.K C.b₀ x s) : Φ₀.φ.φ (X.pr X.center s) = X'.pr p₀' x := by
  obtain ⟨c, q, y, rfl, rfl, h1, h2⟩ := h
  have hq := mem_dom' hp' hx
  obtain ⟨⟨c₁, ζ⟩, hζ⟩ := C.S.ψ.φ.surjective (X'.𝓕.T.pr (X'.𝓕.parO p₀') (C.D.e c) q)
  obtain ⟨y₁, hy₁, rfl⟩ := GluingRel.exists_rep (G := (X.𝓕.S.G c₁).𝒟.plumb _) ζ
  obtain rfl : c₁ = c := C.D.e.injective (congrArg Sigma.fst ((C.D.eq c₁ _).symm.trans hζ))
  have h3 := C.D.start_apply (K' := X'.K) X'.pts_subset (hO X) c₁ (y := y₁) (q := q) hq hζ
  have h4 : (C.D.g c₁).inv (tauB C.D X'.K C.b₀ c₁) ((X'.𝓕.S.G (C.D.e c₁)).𝒟.proj ((X'.𝓕.T.F (C.D.e c₁)).c .exponential ((C.D.g c₁).μ (tauB C.D X'.K C.b₀ c₁))) q) = (X.𝓕.S.G c₁).𝒟.proj _ y₁ := by
    have h5 := (PtGerm.inv_apply (C.D.g c₁) (C.M.germ X.center C.M.mem_U _ (C.M.mem_V _ C.M.mem_U) c₁)).1
    rw [C.M.start] at h5
    exact (congrArg _ h3).symm.trans (h5 _)
  have hz : ∀ x, (GluingProfile.exponential.par (tauB C.D X'.K C.b₀ c₁).1).at' x = 0 := fun x => plumb_center X c₁ x
  obtain rfl : y = y₁ := (proj_inj_zero hz).1 (h2.trans h4)
  exact (C.start c₁ y _ q).2 hζ

end SFT.Perturbation.Change

namespace SFT.ChartData

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

variable {X X' : ChartData δ}

/-- **An isomorphism of the glued centres, read on the centres themselves.** -/
def isoAt (Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued X'.center X'.center_mem)) : Building.Iso (bld X.hB) (bld X'.hB) :=
  X.exists_isoCenter.choose.trans (Φ₀.trans X'.exists_isoCenter.choose.symm)

theorem isoAt_eq_iff (Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued X'.center X'.center_mem)) {s : (NodedSurface.sigma X.Y).S} {x : (NodedSurface.sigma X'.Y).S} : (isoAt Φ₀).φ.φ s = x ↔ Φ₀.φ.φ (X.pr X.center s) = X'.pr X'.center x := by
  have h1 := X.exists_isoCenter.choose_spec s
  have h2 := X'.exists_isoCenter.choose_spec x
  rw [← h1, ← h2]
  change X'.exists_isoCenter.choose.φ.φ.symm (Φ₀.φ.φ (X.exists_isoCenter.choose.φ.φ s)) = x ↔ _
  exact X'.exists_isoCenter.choose.φ.φ.toEquiv.symm_apply_eq

/-- Without nodal points the whole surface remains in the glued surfaces. -/
theorem mem_dom_of_noNode (hN : (NodedSurface.sigma X.Y).nodalPts = ∅) (c : X.I) (a : PlumbingPar (X.Y c)) (y : (X.Y c).S) : y ∈ (X.𝓕.S.G c).𝒟.dom a := fun x _ =>
  absurd (mem_nodalPts_sigma.2 x.2 : (⟨c, x.1⟩ : (NodedSurface.sigma X.Y).S) ∈ (NodedSurface.sigma X.Y).nodalPts) (by rw [hN]; exact notMem_empty _)

end SFT.ChartData

namespace SFT.Perturbation.Change

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

attribute [local instance] marksFintype

variable {X X' : ChartData δ} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued X'.center X'.center_mem)} (C : Change X X' X'.center_mem Φ₀)
  (hN : (NodedSurface.sigma X.Y).nodalPts = ∅) (hN' : (NodedSurface.sigma X'.Y).nodalPts = ∅)

/-! ## 2. The maps `θ_b` on the whole surface -/

include hN' in
theorem mem_domAll {p : X'.Sp 0} (hp : p ∈ X'.O) (x : (NodedSurface.sigma X'.Y).S) : x ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p.1) :=
  (mem_dom_iff_member (.of_mem (mem_glueDom hp)) (goodAt hp).param).2 (mem_dom_of_noNode hN' x.1 _ x.2)

include hN' in
/-- **The maps `θ_b`** are defined on the whole surface, and smooth in both variables. -/
theorem exists_lift : ∃ (θ : C.Par → (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma X.Y).S) (V : Set C.Par), IsOpen V ∧ C.b₀ ∈ V ∧
    ∀ b ∈ V, ∀ x, ContMDiffAt (𝓘(ℝ, C.Par).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : C.Par × (NodedSurface.sigma X'.Y).S => θ z.1 z.2) (b, x) ∧ LiftAt C.D X'.K b x (θ b x) := by
  obtain ⟨θ, -, h2⟩ := exists_liftMap (D := C.D) (K' := X'.K) X'.pts_subset (hO X) (plumb_center X) (C' := univ) isCompact_univ fun x _ =>
    ⟨mem_dom_of_noNode hN' x.1 _ x.2, fun h => (Set.ext_iff.1 hN' x).1 (mem_nodalPts_sigma.2 h)⟩
  obtain ⟨V, v1, v2, v3⟩ := _root_.mem_nhds_iff.1 h2
  exact ⟨θ, V, v2, v3, fun b hb x => v1 hb x (mem_univ x)⟩

include hN' in
/-- **At the centre the lifts are given by the isomorphism of the centres.** -/
theorem lift_centre {x : (NodedSurface.sigma X'.Y).S} {s : (NodedSurface.sigma X.Y).S} (h : LiftAt C.D X'.K C.b₀ x s) : (isoAt Φ₀).φ.φ s = x :=
  (isoAt_eq_iff Φ₀).2 (C.lift_apply (mem_domAll hN' X'.center_mem x) h)

include hN' in
theorem lift_centre_eq {x : (NodedSurface.sigma X'.Y).S} {s : (NodedSurface.sigma X.Y).S} (h : LiftAt C.D X'.K C.b₀ x s) : s = (isoAt Φ₀).φ.φ.symm x := by
  rw [← C.lift_centre hN' h]; exact ((isoAt Φ₀).φ.φ.symm_apply_apply s).symm

include hN hN' in
/-- **The maps `θ_b` are holomorphic** from the complex structure of `f (p)` to the one of `p`, at all points. -/
theorem eventually_holo_all {θ : C.Par → (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma X.Y).S} {V : Set C.Par} (hV : IsOpen V) (hb : C.b₀ ∈ V)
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

/-! ## 3. The punctures and the marked points -/

include hN hN' in
/-- **The maps `θ_b` are constant in `b` at the special points.** -/
theorem lift_special {p : X.Sp 0} (hp : p ∈ C.M.U) {x : (NodedSurface.sigma X'.Y).S} (hx : x ∈ X'.B.special) {s s₀ : (NodedSurface.sigma X.Y).S} (h : LiftAt C.D X'.K (C.parAt p) x s) (h₀ : LiftAt C.D X'.K C.b₀ x s₀) : s = s₀ := by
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
theorem eventually_lift_special {θ : C.Par → (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma X.Y).S} {V : Set C.Par} (hV : IsOpen V) (hb : C.b₀ ∈ V) (hθ : ∀ b ∈ V, ∀ x, LiftAt C.D X'.K b x (θ b x)) :
    ∀ᶠ p in 𝓝 X.center, ∀ x ∈ X'.B.special, θ (C.parAt p) x = (isoAt Φ₀).φ.φ.symm x := by
  filter_upwards [C.tendsto_parAt.eventually (hV.mem_nhds hb), C.M.isOpen_U.mem_nhds C.M.mem_U] with p h1 h2 x hx
  exact (C.lift_special hN hN' h2 hx (hθ _ h1 x) (hθ _ hb x)).trans (C.lift_centre_eq hN' (hθ _ hb x))

end SFT.Perturbation.Change
