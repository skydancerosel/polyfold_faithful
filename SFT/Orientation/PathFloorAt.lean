import SFT.Orientation.PathAt
import SFT.Orientation.PointLevels
import SFT.Orientation.PointConst

/-!
# The floor at a point near the centre is near to the floor of the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §6.4.

`E₀ = CentreSetup.domE` is the isomorphism from the variations, constants and sections of the centre to the values of the constraints, the levels and the variables of the chart, `E_p = floorEAt d` the isomorphism of the floor at `p`.

* **`CentreSetup.nonempty_floorsNear`**: `E₀` and `E_p` are near to each other in the sense of `FloorsNear`, for the derivative `Λ_p` of the maps and the isomorphism `D` of the sections of `CentreSetup.exists_sections`.
* **`CentreSetup.exists_glue_at`**: the comparison at the point `p`. If `θ` is the orientation of the linearization `Df(p)` which is given by the orientation of `T` and by `E₀`, then `Λ_p`, `Γ_p` carry `θ` to the orientation of the operator of the floor at `p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open Fredholm EndSystem EndSystem.EndBundle Orientation SFT.Glue BuildingDisks NodedSurface ChartData Filler SecCoord Building

namespace Orientation

variable {V K A₀ A A' X L G G' F F' F'' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [CompleteSpace A₀] [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] [NormedAddCommGroup A'] [NormedSpace ℝ A'] [CompleteSpace A']
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] [CompleteSpace L] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [NormedAddCommGroup F''] [NormedSpace ℝ F''] [CompleteSpace F'']
  {E₁ : (V × (K × A)) ≃L[ℝ] (X × (L × G))} {E₂ : (V × (K × A')) ≃L[ℝ] (X × (L × G'))} {Λ : G ≃L[ℝ] G'} {D : A ≃L[ℝ] A'}

/-- The comparison of two floors, with the gluing condition for the first floor as a part of the conclusion. -/
theorem exists_glue_of_floors (n : FloorsNear E₁ E₂ Λ D) {R : A₀ ≃L[ℝ] A} {Γ₁ : F ≃L[ℝ] F'} {Γ : F' ≃L[ℝ] F''} {T : FredholmOp A₀ F} {T₂ : FredholmOp A' F''} {S₁ : FredholmOp G F'} {S₂ : FredholmOp G' F''}
    (hm : Orientation.Near (R.trans D) (Γ₁.trans Γ) T T₂) (hn : Orientation.Near Λ Γ S₁ S₂) {o : Or T} {r : Or T₂} (ho : Orientation.glue hm o = r) {κ : Or (Orientation.zK V)} {κ' : Or (Orientation.zK K)} {ν : Or (Orientation.zK X)} {τ : Or (Orientation.zK L)} {θ' : Or S₂}
    (h : ∃ h₂ : Orientation.Near E₂ (ContinuousLinearEquiv.refl ℝ _) (Orientation.prodOp (Orientation.zK V) (Orientation.prodOp (Orientation.zK K) T₂)) (Orientation.prodOp (Orientation.zK X) (Orientation.prodOp (Orientation.zK L) S₂)),
      Orientation.glue h₂ (sumRay κ (sumRay κ' r)) = sumRay ν (sumRay τ θ')) :
    ∃ h₁ : Orientation.Near ((tailE V K R).trans E₁) (tailE PUnit.{1} PUnit.{1} Γ₁) (Orientation.prodOp (Orientation.zK V) (Orientation.prodOp (Orientation.zK K) T)) (Orientation.prodOp (Orientation.zK X) (Orientation.prodOp (Orientation.zK L) S₁)),
      ∀ θ : Or S₁, sumRay ν (sumRay τ θ) = Orientation.glue h₁ (sumRay κ (sumRay κ' o)) → Orientation.glue hn θ = θ' := by
  obtain ⟨h₂, e⟩ := h
  subst ho
  exact ⟨near_of_floors n hm h₂ hn, fun θ hθ => glue_floor_eq n κ κ' ν τ _ hm h₂ hn hθ e⟩

end Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype Shifted.dec Shifted.fin

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} {S : CentreSetup a 𝔉 bp hx}
  {p : (KSrc S.T.i.X S.𝒜 S.h) 0} {hp : S.pt p ∈ S.T.i.X.O} (d : PtChoice hp S.𝒜 𝔉 S.d.ray S.l)

/-- The sections along the map at `p`. -/
abbrev SecAt : Type := (sec (isMatched_mapBundle S.𝒜 d.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0

/-- **The isomorphism of the floor at `p`.** -/
def floorEAt : (S.T.i.X.𝓕.DefPar × (((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) × SecAt d)) ≃L[ℝ] ((∀ z : S.T.i.X.K.pts, RN (S.T.i.X.K.type z).d × (Fin (levN S.T.i.X z) → ℝ)) × ((Fin (S.T.i.X.B.top + 1) → ℝ) × d.Dm)) :=
  floorE S.𝒜 d.h d.𝒪.hasOrbitEnds d.D₀ (le_refl 2) 0 d.𝒱 (pointConAt hp S.𝒜) pts_subset_marked d.c

theorem floorEAt_symm (y : d.Dm) : (floorEAt d).symm (0, (0, y)) = d.c.incl (y : d.X₁) :=
  (floorEAt d).symm_apply_eq.2 (floorE_incl S.𝒜 d.h d.𝒪.hasOrbitEnds d.D₀ (le_refl 2) 0 d.𝒱 (pointConAt hp S.𝒜) pts_subset_marked d.c y).symm

theorem domE_symm (q : (KSrc S.T.i.X S.𝒜 S.h) 0) : S.domE.symm (0, (0, q)) = S.T.i.X.lamOp S.𝒜 S.h q := (congrArg S.domE.symm (S.domE_lam q)).symm.trans (S.domE.symm_apply_apply (S.T.i.X.lamOp S.𝒜 S.h q))

/-- The levels at the centre. -/
def levC : (S.T.i.X.𝓕.DefPar × (((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) × S.Sec₀)) →L[ℝ] (Fin (S.T.i.X.B.top + 1) → ℝ) :=
  S.T.i.X.floorLev.lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) ∘L ContinuousLinearMap.snd ℝ S.T.i.X.𝓕.DefPar (Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2))

/-- The levels at `p`. -/
def levP : (S.T.i.X.𝓕.DefPar × (((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) × SecAt d)) →L[ℝ] (Fin (S.T.i.X.B.top + 1) → ℝ) :=
  (S.T.i.X.floorLevAt (S.pt p).2).lev 0 (isMatched_mapBundle S.𝒜 d.h) (d.D₀.fields S.𝒜 d.h) (le_refl 2) ∘L ContinuousLinearMap.snd ℝ S.T.i.X.𝓕.DefPar (Dom ((S.T.i.X.ptEnds (S.pt p).2).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 d.h) (le_refl 2))

theorem domE_clC (w : S.T.i.X.𝓕.DefPar × (((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) × S.Sec₀)) : ((S.domE w).1, levC w) = S.clC w :=
  congrArg (fun z => (z, levC w)) (floorE_fst S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c w)

theorem floorEAt_clP (w : S.T.i.X.𝓕.DefPar × (((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) × SecAt d)) : ((floorEAt d w).1, levP d w) = clP d w :=
  congrArg (fun z => (z, levP d w)) (floorE_fst S.𝒜 d.h d.𝒪.hasOrbitEnds d.D₀ (le_refl 2) 0 d.𝒱 (pointConAt hp S.𝒜) pts_subset_marked d.c w)

/-- On the elements without variations and constants `Λ_p` is `D` on the sections. -/
theorem sect_of_isDerPt {Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm} {D : S.Sec₀ ≃L[ℝ] SecAt d}
    (hev : ∀ q, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, fullEv 0 (isMatched_mapBundle S.𝒜 d.h) (d.D₀.fields S.𝒜 d.h) (le_refl 2) y (d.c.incl (Λ q : d.X₁)).2 = addD S.C.S.F (S.arg p y) (S.vel p q y))
    (hD : ∀ ζ, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, sev (isMatched_mapBundle S.𝒜 d.h) ((le_refl 2).trans (Nat.le_succ 2)) 0 y (D ζ) = addD S.C.S.F (S.arg p y) (S.ev₀ y ζ))
    {q : (KSrc S.T.i.X S.𝒜 S.h) 0} (h0 : (d.c.incl (Λ q : d.X₁)).2.1 = 0) (h1 : SecSp.par (S.ξL q) = 0) : (d.c.incl (Λ q : d.X₁)).2.2 = D (SecSp.sect (S.ξL q)) := BunMap.sev_ext fun y hy => by
  have e1 : sev (isMatched_mapBundle S.𝒜 d.h) ((le_refl 2).trans (Nat.le_succ 2)) 0 y (d.c.incl (Λ q : d.X₁)).2.2 + (d.D₀.fields S.𝒜 d.h).X (d.c.incl (Λ q : d.X₁)).2.1 y = addD S.C.S.F (S.arg p y) (S.vel p q y) := hev q y hy
  have e3 : (d.D₀.fields S.𝒜 d.h).X (d.c.incl (Λ q : d.X₁)).2.1 y = 0 := (congrArg (fun c => (d.D₀.fields S.𝒜 d.h).X c y) h0).trans (congrFun (map_zero (d.D₀.fields S.𝒜 d.h).X) y)
  have e2 : S.vel p q y = S.ev₀ y (SecSp.sect (S.ξL q)) := by
    change fderiv ℝ (fun m => S.C.D.fld S.𝒜 m y) (SecSp.par (S.ξL p)) (SecSp.par (S.ξL q)) + SecSp.val (S.ξL q) y = _
    rw [h1, map_zero, zero_add]; rfl
  have e4 := (congrArg (sev (isMatched_mapBundle S.𝒜 d.h) ((le_refl 2).trans (Nat.le_succ 2)) 0 y (d.c.incl (Λ q : d.X₁)).2.2 + ·) e3).symm.trans e1
  exact (add_zero _).symm.trans (e4.trans ((congrArg (addD S.C.S.F (S.arg p y)) e2).trans (hD _ y hy).symm))

/-- **The two floors are near to each other.** -/
theorem nonempty_floorsNear {Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm} (hΛ : IsDerPt d Λ) (hk : ∀ q, (d.c.incl (Λ q : d.X₁)).2.1 = S.T.i.X.constEquiv (SecSp.par (kerIncl S.T.i.X S.𝒜 S.h 0 q.1.2.2))) {D : S.Sec₀ ≃L[ℝ] SecAt d}
    (hev : ∀ q, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, fullEv 0 (isMatched_mapBundle S.𝒜 d.h) (d.D₀.fields S.𝒜 d.h) (le_refl 2) y (d.c.incl (Λ q : d.X₁)).2 = addD S.C.S.F (S.arg p y) (S.vel p q y))
    (hD : ∀ ζ, ∀ y ∉ (endSystem δ S.T.i.X.hB).pts, sev (isMatched_mapBundle S.𝒜 d.h) ((le_refl 2).trans (Nat.le_succ 2)) 0 y (D ζ) = addD S.C.S.F (S.arg p y) (S.ev₀ y ζ))
    {g : S.CLSp →L[ℝ] S.CLSp} (hg : ‖g - ContinuousLinearMap.id ℝ S.CLSp‖ < 1) (hgD : ∀ v k ζ, clP d (v, (k, D ζ)) = g (S.clC (v, (k, ζ)))) : Nonempty (FloorsNear S.domE (floorEAt d) Λ D) := by
  have keep : ∀ q, finPart ((floorEAt d).symm (0, (0, Λ q))) = finPart (S.domE.symm (0, (0, q))) := fun q =>
    (congrArg finPart (floorEAt_symm d (Λ q))).trans ((Prod.ext (hΛ q).1 (hk q) : finPart (d.c.incl (Λ q : d.X₁)) = finPart (S.T.i.X.lamOp S.𝒜 S.h q)).trans (congrArg finPart (domE_symm q)).symm)
  refine ⟨{
    lev₁ := levC
    lev₂ := levP d
    lam₁ := floorLam S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.T.i.X.pointCon S.𝒜) S.c
    lam₂ := floorLam S.𝒜 d.h d.D₀ (le_refl 2) 0 (pointConAt hp S.𝒜) d.c
    eq₁ := floorE_lev S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 S.T.i.X.𝓕.domainVar (S.T.i.X.pointCon S.𝒜) pts_subset_marked S.c
    eq₂ := floorE_lev S.𝒜 d.h d.𝒪.hasOrbitEnds d.D₀ (le_refl 2) 0 d.𝒱 (pointConAt hp S.𝒜) pts_subset_marked d.c
    surj := fun c => ?_
    keep := keep
    ker := fun q h0 => ?_
    g := g
    B := 0
    small := hg
    near := fun w => ?_ }⟩
  · obtain ⟨q, hq⟩ := mem_range_lamOp.2 (show conV S.T.i.X S.𝒜 S.h ((c.1, (c.2, 0)) : DomX S.T.i.X S.𝒜 S.h).2.2 = 0 from map_zero _)
    refine ⟨q, ?_⟩
    exact (congrArg finPart (domE_symm q)).trans (congrArg finPart hq)
  · have h1 := (congrArg finPart (floorEAt_symm d (Λ q))).symm.trans ((keep q).trans h0)
    replace h0 := (congrArg finPart (domE_symm q)).symm.trans h0
    refine (floorEAt_symm d (Λ q)).trans (Eq.trans ?_ (congrArg (tailE _ _ D) (domE_symm q)).symm)
    have h2 : (d.c.incl (Λ q : d.X₁)).2.1 = 0 := congrArg Prod.snd h1
    have h3 : S.T.i.X.constEquiv (SecSp.par (S.ξL q)) = 0 := congrArg Prod.snd h0
    have h4 : SecSp.par (S.ξL q) = 0 := S.T.i.X.constEquiv.map_eq_zero_iff.1 h3
    exact Prod.ext (hΛ q).1 (Prod.ext (hk q) (sect_of_isDerPt d hev hD h2 h4))
  · refine Eq.trans ?_ (add_zero _).symm
    exact (floorEAt_clP d (tailE _ _ D w)).trans ((hgD w.1 w.2.1 w.2.2).trans (congrArg g (domE_clC w)).symm)

/-! ## 2. The orientations of the finite-dimensional parts -/

/-- The orientation of the variations at `p` is the one of the family of variations. -/
theorem var_orient : vcx d.𝒱.rot_rot = vcx (varAt hp).rot_rot := by
  have h : d.𝒱 = varAt hp := by
    have h1 : ∀ e, d.𝒱.A e = (varAt hp).A e := fun e => (d.var e).trans (varAt_eq hp d.smooth e).symm
    revert h1
    generalize d.𝒱 = 𝒱
    generalize varAt hp = 𝒱'
    intro h1
    obtain ⟨A, a1, a2⟩ := 𝒱
    obtain ⟨A', b1, b2⟩ := 𝒱'
    obtain rfl : A = A' := LinearMap.ext h1
    rfl
  rw [h]

/-- The orientation of the constants at `p` is the one at the centre. -/
theorem const_orient (hs : ∀ x, (d.D₀ x).A = (S.D₀ x).A) : vcx (constRot_sq d.𝒪.hasOrbitEnds d.D₀) = vcx (constRot_sq S.𝒪.hasOrbitEnds S.D₀) := by
  refine vcx_congr (ContinuousLinearMap.ext fun c => funext fun x => ?_) _ _
  have e := hs x
  exact (constRot_apply d.D₀ c x).trans ((by rw [e] : _ = (-(S.D₀ x).A * (c x).2, (S.D₀ x).A⁻¹ * (c x).1)).trans (constRot_apply S.D₀ c x).symm)

/-! ## 3. The comparison at a point -/

set_option maxHeartbeats 1000000 in
/-- **The comparison at a point.** -/
theorem exists_glue_at {Λ : (KSrc S.T.i.X S.𝒜 S.h) 0 ≃L[ℝ] d.Dm} {Γ : S.Frm₀ ≃L[ℝ] ((mapBundle S.𝒜 d.h).sp 2 le_rfl) 0} {D : S.Sec₀ ≃L[ℝ] SecAt d} (n : FloorsNear S.domE (floorEAt d) Λ D) {P : S.Sec₀ ≃L[ℝ] S.Sec₀} {P' : S.Frm₀ ≃L[ℝ] S.Frm₀}
    {T : FredholmOp S.Sec₀ S.Frm₀} (hm : Orientation.Near (P.trans D) (P'.trans Γ) T (floorSec S.𝒜 d.h d.𝒪.hasOrbitEnds (le_refl 2) 0)) {L : FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) S.Frm₀} (hn : Orientation.Near Λ Γ L d.op) {o : Or T}
    (ho : Orientation.glue hm o = mapOr (W := S.T.i.X.ptEnds (S.pt p).2) S.𝒜 d.h (le_refl 2) d.uses (l := S.l) S.nodup S.all) {κ : Or (Orientation.zK S.T.i.X.𝓕.DefPar)} {κ' : Or (Orientation.zK ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ))}
    {ν : Or (Orientation.zK (∀ z : S.T.i.X.K.pts, RN (S.T.i.X.K.type z).d × (Fin (levN S.T.i.X z) → ℝ)))} (hκ : vcx d.𝒱.rot_rot = κ) (hκ' : vcx (constRot_sq d.𝒪.hasOrbitEnds d.D₀) = κ') (hν : (pointConAt hp S.𝒜).conOr d.trans = ν) :
    ∃ h₁ : Orientation.Near ((tailE _ _ P).trans S.domE) (tailE PUnit.{1} PUnit.{1} P') (Orientation.prodOp (Orientation.zK _) (Orientation.prodOp (Orientation.zK _) T)) (Orientation.prodOp (Orientation.zK _) (Orientation.prodOp (Orientation.zK _) L)),
      ∀ θ : Or L, sumRay ν (sumRay (oneFloorOr S.T.i.X.B.top) θ) = Orientation.glue h₁ (sumRay κ (sumRay κ' o)) → Orientation.glue hn θ = d.or S.nodup S.all := by
  subst hκ hκ' hν
  exact exists_glue_of_floors n hm hn ho (floorSecOr_spec S.𝒜 d.h d.𝒪.hasOrbitEnds d.D₀ (le_refl 2) 0 d.𝒱 (pointConAt hp S.𝒜) pts_subset_marked d.trans d.c (oneFloorOr S.T.i.X.B.top) (mapOr (W := S.T.i.X.ptEnds (S.pt p).2) S.𝒜 d.h (le_refl 2) d.uses (l := S.l) S.nodup S.all))

end CentreSetup

end SFT
