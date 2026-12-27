import SFT.Perturbation.DiscFieldChart
import SFT.Building.TargetRetraction
import SFT.Building.BundleTransitionCore

/-!
# The transition from maps which do not satisfy the constraints

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 9 and 12, §18.3.

Let `C` be the data of the transition `f` between two charts `X`, `X'` of the space of buildings (`Perturbation.Change`). The parameters `p` of `X` need not lie in `X.O`: it is enough that the values of the glued map lie in
`ℝ × Q` (`Left`). For these `p`, near the centre:

* `Change.eventually_iso_left`: `f(p) ∈ X'.O`, and the glued building of `p` is isomorphic to `Ψ'(f(p))`;
* `Change.eventually_uOf_left`, `Change.eventually_famPar_left`: the map and the deformation parameters of `f(p)` in terms of the smooth family `θ_b`;
* **`Change.eventually_holo_left`**: `θ_b` is holomorphic from the complex structure of `f(p)` to the one of `p`.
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

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

attribute [local instance] marksFintype

variable {X X' : ChartData δ}

/-! ## 1. Parameters whose maps have values in `ℝ × Q` -/

variable (X) in
/-- `r(p) ≥ 0`, and the projection to the maps with values in `ℝ × Q` does not change `p`. -/
def Left (p : X.Sp 0) : Prop := (∀ m, 0 ≤ p.1.1 m) ∧ tgt X.hβ X.𝓕.𝔅 X.R X.hB p.1 = p.1

/-- Near the centre the data glued with these parameters are a building with values in `ℝ × Q`. -/
theorem eventually_left : ∀ᶠ p in 𝓝 X.center, Left X p → p.1 ∈ glueDom X.hB ∧ p ∈ X.U ∧ p.1 ∈ tgtDom X.hβ X.𝓕.𝔅 X.R X.hB ∧ (glueBuilding X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ ∧
    ∀ ζ ∉ (glueBuilding X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1).punct, (glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1 ζ).2 ∈ range X.L.emb := by
  obtain ⟨W, hW, hWe⟩ := (isRelOpen_tgtDom X.hβ X.𝓕.𝔅 X.R X.hB).2
  have h0 : X.center.1 ∈ W := (hWe.subset (tgtDom_of_mem X.center_mem)).1
  filter_upwards [X.isOpen_U.mem_nhds X.center_mem_U, (hW.preimage continuous_fst).mem_nhds h0] with p h1 h2 hp
  have h3 : p.1 ∈ tgtDom X.hβ X.𝓕.𝔅 X.R X.hB := hWe.superset ⟨h2, hp.1⟩
  have h4 := mem_glueDom_of_tauDom h3.1.1
  refine ⟨h4, h1, h3, X.building p h1 hp.1 hp.2, fun ζ hζ => ?_⟩
  obtain ⟨q, hq, rfl⟩ := MultiDisks.exists_rep (X.𝓕.agrees_parO p) ζ
  have h5 := glueAt_tgt_mem (X.𝓕.agrees_parO p) h3.1 hq fun h => hζ (by
    have e2 : (glueBuilding X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1).punct = _ := glueBuilding_punct (X.𝓕.agrees_parO p) h4
    rw [e2]; exact ⟨q, ⟨h, hq⟩, rfl⟩)
  rw [hp.2] at h5
  exact h5

/-- Near the centre the glued maps are `ũ` on every compact part of the core, up to the shifts of the floors. -/
theorem visible_center' {K : Set (NodedSurface.sigma X.Y).S} (hK : Core X K) : ∀ᶠ p in 𝓝 X.center, ∀ x ∈ K, x ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) ∧ repVal X.𝓕.𝔅 X.L X.β p.1 x = tShift (gluedShift p.1.1 (flo X.hB x)) (uOf p x) := by
  refine (hK.1.eventually_forall_of_forall_eventually (P := fun (p : X.Sp 0) x => x ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) ∧
    repVal X.𝓕.𝔅 X.L X.β p.1 x = tShift (gluedShift p.1.1 (flo X.hB x)) (uOf p x)) fun x₀ hx₀ => ?_)
  obtain ⟨c, q₀⟩ := x₀
  have hn := hK.2 _ hx₀
  refine nhds_piece (p := fun z : X.Sp 0 × (NodedSurface.sigma X.Y).S => z.2 ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.1.1) ∧
    repVal X.𝓕.𝔅 X.L X.β z.1.1 z.2 = tShift (gluedShift z.1.1.1 (flo X.hB z.2)) (uOf z.1 z.2)) ?_
  have cx : ContinuousAt (fun z : X.Sp 0 × (X.Y c).S => z.1.1) (X.center, q₀) := (continuous_fst.comp continuous_fst).continuousAt
  have h1 := eventually_repVal_eq (𝔅 := X.𝓕.𝔅) (L := X.L) (hB := X.hB) X.hβ (Z := X.Sp 0 × (X.Y c).S) (x := fun z => z.1.1) (z₀ := (X.center, q₀)) (v₀ := X.v₀) cx rfl (c := c) (q := fun z => z.2)
    continuousAt_snd hn (f := flo X.hB ⟨c, q₀⟩) rfl
  have cq : Tendsto (fun z : X.Sp 0 × (X.Y c).S => (⟨c, z.2⟩ : (NodedSurface.sigma X.Y).S)) (𝓝 (X.center, q₀)) (𝓝 ⟨c, q₀⟩) :=
    ((isOpenEmbedding_pieceMk (Y := X.Y) c).continuous.comp continuous_snd).tendsto (X.center, q₀)
  let _ := X.hB.fintypeFree
  have h2 := cq.eventually (flo_near (hB := X.hB) ⟨c, q₀⟩)
  -- the domain
  have hg : GlueReg X.center.1 := .of_mem (mem_glueDom X.center_mem)
  have hC : Tendsto (fun z : X.Sp 0 × (X.Y c).S => (gluePar z.1.1 c, z.2)) (𝓝 (X.center, q₀)) (𝓝 (gluePar X.center.1 c, q₀)) := by
    refine Tendsto.prodMk_nhds (tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun e => ?_)) (continuous_snd.tendsto _)
    obtain ⟨y, rfl⟩ := exists_nodeOf e
    change Tendsto (fun z : X.Sp 0 × (X.Y c).S => (gluePar z.1.1 c).at' y) _ (𝓝 ((gluePar X.center.1 c).at' y))
    have h3 : ContinuousAt (fun z : X.Sp 0 × (X.Y c).S => glPar z.1.1 s((⟨c, y.1⟩ : (NodedSurface.sigma X.Y).S), ⟨c, (partner y).1⟩)) (X.center, q₀) :=
      ContinuousAt.comp (g := fun x : (GSp δ X.hB X.N) 0 => glPar x s((⟨c, y.1⟩ : (NodedSurface.sigma X.Y).S), ⟨c, (partner y).1⟩)) (contDiffAt_glPar X.hB 0 (x := X.center.1) hg.mem _).continuousAt cx
    refine (contDiff_gluingConst.continuous.continuousAt.comp h3).congr ?_ |>.tendsto
    filter_upwards [cx.eventually hg.eventually] with z a using (a.at_eq c y).symm
  have hq₀ : q₀ ∈ (X.𝓕.𝔅.𝒟 c).dom (gluePar X.center.1 c) := by rw [gluePar_center_zero]; exact fun x hx => absurd rfl hx
  have h4 := hC.eventually (eventually_mem_dom hq₀ fun h => hn (Or.inr (mem_nodalPts_sigma.2 h)))
  filter_upwards [h1, h2, h4] with z a b d
  refine ⟨d, ?_⟩
  rw [b]
  refine Eq.trans ?_ (congrArg (tShift (gluedShift z.1.1.1 (flo X.hB ⟨c, q₀⟩))) a)
  exact Prod.ext (by simp only [tShift]; ring) rfl

/-! ## 2. The transition -/

namespace Change

variable {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')} (C : Change X X' hp' Φ₀)

/-- The map `f` is continuous at the centre, for `r ≥ 0`. -/
theorem tendsto_f_left : Tendsto C.f (𝓝[{p | ∀ m, 0 ≤ p.1.1 m}] X.center) (𝓝 p₀') := by
  have h5 := continuousOn_of_isScSmooth C.tr.smooth X.center ⟨C.tr.mem, r_nonneg X.center_mem⟩
  have h6 : ContinuousWithinAt C.f {p | ∀ m, 0 ≤ p.1.1 m} X.center := (continuousWithinAt_inter' (mem_nhdsWithin_of_mem_nhds (C.tr.isOpen.mem_nhds C.tr.mem))).1 (by rwa [inter_comm] at h5)
  rw [ContinuousWithinAt, C.f_center] at h6; exact h6

/-- **The isomorphisms over `f`.** -/
theorem eventually_iso_left : ∀ᶠ p in 𝓝 X.center, Left X p → p ∈ C.O ∧ p ∈ C.M.U ∧ ∃ (hb : (glueBuilding X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ) (hq : C.f p ∈ X'.O)
    (Ψ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (X'.glued (C.f p) hq)), ∀ c y q, Ψ.φ.φ (X.pr p ⟨c, y⟩) = X'.pr (C.f p) ⟨C.D.e c, q⟩ ↔
      (C.D.g c).inv (C.D.tau X'.K (p, C.M.x p) c) (C.M.tgtPr p c q) = (X.𝓕.S.G c).𝒟.proj (X.𝓕.T.plumb (X.𝓕.parO p) c) y := by
  obtain ⟨O₁, n1, n2, n3, n4⟩ := C.tr.exists_iso X.hβ C.Θ_emb (mem_glueDom X.center_mem)
  filter_upwards [n1.mem_nhds n2, C.M.isOpen_U.mem_nhds C.M.mem_U, eventually_left] with p h1 h2 h3 hp
  obtain ⟨-, -, -, a1, a2⟩ := h3 hp
  obtain ⟨hq, Ψ, h⟩ := n4 p h1 hp.1 a1 a2
  exact ⟨n3 h1, h2, a1, hq, Ψ, h⟩

section Values

variable {C' : Set (NodedSurface.sigma X'.Y).S} {θ : C.Par → (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma X.Y).S} {V : Set C.Par} {K₀ : Set (NodedSurface.sigma X.Y).S}

/-- **The map `ũ'(f(p))` on a compact part of the core.** -/
theorem eventually_uOf_left {K' : Set (NodedSurface.sigma X'.Y).S} (hK' : Core X' K') (hv : Visible X' K' p₀') (hV : IsOpen V) (hb : C.b₀ ∈ V) (hK₀ : Core X K₀)
    (hfl : ∀ x ∈ K' ∪ anchorSet X', floorIndex p₀'.1.1 (X'.B.floor x) = X.B.floor (θ C.b₀ x))
    (hθ : ∀ b ∈ V, ∀ x ∈ K' ∪ anchorSet X', LiftAt C.D X'.K b x (θ b x) ∧ θ b x ∈ K₀ ∧ X.B.floor (θ b x) = X.B.floor (θ C.b₀ x)) :
    ∀ᶠ p in 𝓝 X.center, Left X p → ∀ x ∈ K', uOf (C.f p) x = C.newU θ (C.parAt p) (uOf p) x := by
  filter_upwards [visible_center' hK₀, C.tendsto_parAt.eventually (hV.mem_nhds hb), C.eventually_iso_left, eventually_nhdsWithin_iff.1 (C.tendsto_f_left.eventually hv)] with p a1 a2 a3 a4 hp x hx
  obtain ⟨b1, b2, -, hq, -⟩ := a3 hp
  obtain ⟨d1, d2⟩ := a4 hp.1 hq x hx
  have hr := hp.1
  have hθ := hθ _ a2
  -- the average
  have hmean : C.D.mean X'.A (p, C.M.x p) (flo X'.hB x) = C.avg θ (C.parAt p) (uOf p) (flo X'.hB x) + gluedShift p.1.1 (flo X.hB (θ (C.parAt p) x)) := by
    have hc : ((X'.A.Υ (flo X'.hB x)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (X'.A.nonempty _))
    have h1 : ∀ υ ∈ X'.A.Υ (flo X'.hB x), (C.M.oldVal p (preC C.D.e υ) (preQ C.D.e υ)).1 = (uOf p (θ (C.parAt p) υ)).1 + gluedShift p.1.1 (flo X.hB (θ (C.parAt p) x)) := fun υ hυ => by
      have hυ' : υ ∈ K' ∪ anchorSet X' := Or.inr (mem_iUnion.2 ⟨_, hυ⟩)
      obtain ⟨e1, e2, e3⟩ := hθ υ hυ'
      have e4 : LiftAt C.D X'.K (C.parAt p) ⟨C.D.e (preC C.D.e υ), preQ C.D.e υ⟩ (θ (C.parAt p) υ) := by rw [pre_eq]; exact e1
      have e5 : flo X.hB (θ (C.parAt p) υ) = flo X.hB (θ (C.parAt p) x) := Fin.ext (by
        change X.B.floor _ = X.B.floor _
        rw [e3, (hθ x (Or.inl hx)).2.2, ← hfl υ hυ', ← hfl x (Or.inl hx), X'.A.floor _ υ hυ]; rfl)
      rw [C.oldVal_eq' b2 a1 e2 e4, e5]; rfl
    have h2 : C.D.mean X'.A (p, C.M.x p) (flo X'.hB x) = ((X'.A.Υ (flo X'.hB x)).card : ℝ)⁻¹ * ∑ υ ∈ X'.A.Υ (flo X'.hB x), (C.M.oldVal p (preC C.D.e υ) (preQ C.D.e υ)).1 := rfl
    rw [h2, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hc]; rfl
  obtain ⟨c, q, rfl⟩ := exists_pre C.D.e x
  obtain ⟨e1, e2, -⟩ := hθ _ (Or.inl hx)
  have hold := C.oldVal_eq' b2 a1 e2 e1
  -- the values of the glued map
  have hval := C.tr.val_eq p b1 hr c q d1 fun h => hK'.2 _ hx (Or.inl h)
  have hglue : glueAt X'.β X'.𝓕.𝔅 X'.L (X'.𝓕.agrees_parO (C.f p)) (C.f p).1 ⟨C.D.e c, q⟩ = repVal X'.𝓕.𝔅 X'.L X'.β (C.f p).1 ⟨C.D.e c, q⟩ :=
    vecGlue_proj (U := fun y => shiftedMap X'.𝓕.𝔅 X'.L (C.f p).1 ⟨C.D.e c, y⟩) X'.hβ d1
  rw [hglue, d2, C.tr.r_eq p b1 hr] at hval
  have h3 : uOf (C.f p) ⟨C.D.e c, q⟩ = ((C.M.newVal X'.lam p c q).1, C.Θ (C.M.newVal X'.lam p c q).2) :=
    have h4 : (uOf (C.f p) ⟨C.D.e c, q⟩).2 = C.Θ (C.M.newVal X'.lam p c q).2 := congrArg Prod.snd hval
    Prod.ext (add_right_cancel (congrArg Prod.fst hval)) h4
  rw [h3, MovedPoints.newVal, hold]
  refine Prod.ext ?_ rfl
  simp only [tShift, MovedPoints.lev, newU]
  rw [hmean]; ring

end Values

/-- **The deformation parameters of `f(p)`.** -/
theorem eventually_famPar_left : ∀ᶠ p in 𝓝 X.center, Left X p → X'.𝓕.famPar (C.f p) = C.newPar (C.parAt p) := by
  filter_upwards [C.eventually_iso_left] with p a1 hp
  obtain ⟨b1, -, -, hq, -⟩ := a1 hp
  funext c'
  have h1 : (X'.𝓕.parO (C.f p) c').1 = (C.M.par p c').1 := congrArg Subtype.val (congrFun (C.tr.par_eq p b1 (hp.1)) c')
  exact (optO_val _ ((goodAt hq).param c')).symm.trans h1

/-- The representatives `θ_b(x)` are the inverse images of the points of the glued surface of `f(p)`. -/
theorem iso_lift {p : X.Sp 0} (hp : p ∈ C.M.U) {hb : (glueBuilding X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ} {hq : C.f p ∈ X'.O} {Ψ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (X'.glued (C.f p) hq)}
    (h : ∀ c y q, Ψ.φ.φ (X.pr p ⟨c, y⟩) = X'.pr (C.f p) ⟨C.D.e c, q⟩ ↔ (C.D.g c).inv (C.D.tau X'.K (p, C.M.x p) c) (C.M.tgtPr p c q) = (X.𝓕.S.G c).𝒟.proj (X.𝓕.T.plumb (X.𝓕.parO p) c) y)
    {x : (NodedSurface.sigma X'.Y).S} {s : (NodedSurface.sigma X.Y).S} (hl : LiftAt C.D X'.K (C.parAt p) x s) : s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) ∧ Ψ.φ.φ (X.pr p s) = X'.pr (C.f p) x := by
  obtain ⟨c, q, y, rfl, rfl, h1, h2⟩ := hl
  exact ⟨(mem_dom_iff_member (C.M.glue p hp) (C.M.param p hp)).2 h1, (h c y q).2 h2.symm⟩

/-- **The maps `θ_b` are holomorphic** from the complex structure of `f(p)` to the one of `p`. -/
theorem eventually_holo_left {K' : Set (NodedSurface.sigma X'.Y).S} (hv : Visible X' K' p₀') {θ : C.Par → (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma X.Y).S} {V : Set C.Par} (hV : IsOpen V) (hb : C.b₀ ∈ V)
    (hθ : ∀ b ∈ V, ∀ x ∈ K', ContMDiffAt (𝓘(ℝ, C.Par).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : C.Par × (NodedSurface.sigma X'.Y).S => θ z.1 z.2) (b, x) ∧ LiftAt C.D X'.K b x (θ b x)) :
    ∀ᶠ p in 𝓝 X.center, Left X p → ∀ x, K' ∈ 𝓝 x → ∀ v, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (θ (C.parAt p)) x ((MultiDisks.withK (X'.str (C.f p))).j.J x v) =
      (MultiDisks.withK (X.str p)).j.J (θ (C.parAt p) x) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (θ (C.parAt p)) x v) := by
  filter_upwards [C.tendsto_parAt.eventually (hV.mem_nhds hb), C.eventually_iso_left, eventually_nhdsWithin_iff.1 (C.tendsto_f_left.eventually hv)] with p a2 a3 a4 hp x hx v
  obtain ⟨-, b2, hb', hq, Ψ, hΨ⟩ := a3 hp
  set b := C.parAt p
  have key : ∀ x' ∈ K', θ b x' ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) ∧ Ψ.φ.φ (X.pr p (θ b x')) = X'.pr (C.f p) x' := fun x' hx' => C.iso_lift b2 hΨ (hθ b a2 x' hx').2
  have hxd : x ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (C.f p).1) := (a4 hp.1 hq x (mem_of_mem_nhds hx)).1
  obtain ⟨k1, k2⟩ := key x (mem_of_mem_nhds hx)
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (θ b) x :=
    (ContMDiffAt.comp (I' := 𝓘(ℝ, C.Par).prod 𝓘(ℝ, E2)) (g := fun z : C.Par × (NodedSurface.sigma X'.Y).S => θ z.1 z.2) (f := fun x => (b, x)) x (hθ b a2 x (mem_of_mem_nhds hx)).1 (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (X.pr p) (θ b x) := MultiDisks.mdifferentiableAt_proj (X.𝓕.agrees_parO p) k1
  let D₁ : E2 →L[ℝ] E2 := MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) (θ b x)
  let D₂ : E2 →L[ℝ] E2 := MultiDisks.D X'.𝓕.𝔅.𝒟 (gluePar (C.f p).1) (X'.𝓕.agrees_parO (C.f p)) x
  let D₃ : E2 →L[ℝ] E2 := Ψ.φ.D (X.pr p (θ b x))
  let T : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (θ b) x
  have e1 : ∀ w, D₃ (D₁ (T w)) = D₂ w := fun w => by
    have h1 := (Ψ.φ.mdiff (X.pr p (θ b x))).hasMFDerivAt.comp x (hd1.hasMFDerivAt.comp x hd.hasMFDerivAt)
    have h2 : (Ψ.φ.φ ∘ X.pr p ∘ θ b) =ᶠ[𝓝 x] X'.pr (C.f p) := by filter_upwards [hx] with x' hx' using (key x' hx').2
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

end Change

end SFT.Perturbation
