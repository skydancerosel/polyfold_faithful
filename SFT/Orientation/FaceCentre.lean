import SFT.Orientation.FaceRead
import SFT.Orientation.CentreDeriv

/-!
# The coordinates of a chart at a building without nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.7 and 6.2.1.

`X` is a chart centred at a building `w` with several floors and without nodes. The variables are `(r, k, v)`: the gluing parameters `r ≥ 0` of the levels, the sections `k` with the parameters of the limits, and the variations `v` of the domain. The retraction of the chart is the identity on `{r = 0}` and does not change `r`. So its
derivative at the centre is the identity, all forms satisfy the matching conditions over the centre, and the tangent space at `w` is the whole space of the variables `(ṙ, k, v)`.

* `scDeriv_comp_proj`, `scDeriv_push`: the derivative of an sc-smooth map in the directions of a projection, and in a coordinate.
* **`FaceChart.scDeriv_rc`**: the derivative of the retraction at the centre is the identity.
* `FaceChart.fib_of_r_zero`: the fibres over the points with `r = 0`, in particular over the centre, are the space of all forms.
* **`FaceChart.scDeriv_fwd`**: the derivative of the parametrization at the centre is `(0, k, v) ↦ (0, T k, v)`, `T` the derivative of the coordinates by sections; `FaceChart.scDeriv_fwd_r`: it keeps `ṙ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

/-! ## 1. The derivative in some directions -/

section Abstract

variable {G F : ScBanach} {C U : Set (G 0)}

/-- **The derivative in the directions of a projection.** `κ` is an sc-operator with values in the partial quadrant which fixes the point `z`, and `t (κ u) = t' (u)` with a map `t'` which is differentiable at `z` on the level `1`. Then `Dt(z) κ = Dt'(z)`. -/
theorem scDeriv_comp_proj (hU : IsRelOpenInQuadrant G C U) {t : G 0 → F 0} (ht : IsSc1 (E := G) (F := F) U t) {z : G 1} (hz : z ∈ G.lvlSet U 1) (κ : ScOperator G G) (hκ : ∀ u, κ 0 u ∈ C) (hz' : κ 1 z = z) {t' : G 0 → F 0} {S : G 0 →L[ℝ] F 0}
    (h' : HasFDerivAt (t' ∘ G.toBase 1) (S.comp (G.toBase 1)) z) (he : ∀ u, κ 0 u ∈ U → t (κ 0 u) = t' u) (q : G 0) : scDeriv (E := G) (F := F) U t z (κ 0 q) = S q := by
  obtain ⟨-, W, hW, e⟩ := hU
  have d1 := ht.isSc1With_scDeriv.hasFDerivWithinAt z hz
  have hb : ∀ y : G 1, G.toBase 1 (κ 1 y) = κ 0 (G.toBase 1 y) := fun y => κ.toBase_comm 1 y
  have hev : ∀ᶠ y in 𝓝 z, κ 1 y ∈ G.lvlSet U 1 := by
    have h1 : G.toBase 1 (κ 1 z) ∈ W := by rw [hz']; exact (e.subset hz).1
    have h2 : Continuous fun y : G 1 => G.toBase 1 (κ 1 y) := (G.toBase 1).continuous.comp (κ 1).continuous
    filter_upwards [h2.continuousAt.preimage_mem_nhds (hW.mem_nhds h1)] with y hy
    refine e.symm.subset ⟨hy, ?_⟩
    rw [hb]; exact hκ _
  have d2 := d1.comp_hasFDerivAt_of_eq z (κ 1).hasFDerivAt hev hz'.symm
  have d3 : (t ∘ G.toBase 1) ∘ κ 1 =ᶠ[𝓝 z] t' ∘ G.toBase 1 := hev.mono fun y hy => by
    have h1 : κ 0 (G.toBase 1 y) ∈ U := by rw [← hb]; exact hy
    change t (G.toBase 1 (κ 1 y)) = t' (G.toBase 1 y)
    rw [hb]; exact he _ h1
  have d4 := (h'.congr_of_eventuallyEq d3).unique d2
  refine congrFun ((G.denseRange_inclK 0 1).equalizer ((scDeriv (E := G) (F := F) U t z).comp (κ 0)).continuous S.continuous (funext fun y => ?_)) q
  have h5 := DFunLike.congr_fun d4 y
  change scDeriv (E := G) (F := F) U t z (κ 0 (G.toBase 1 y)) = S (G.toBase 1 y)
  rw [← hb]; exact h5.symm

/-- **The derivative in a coordinate**: if `π t = S` on `U` with linear maps `π`, `S`, then `π Dt(z) = S`. -/
theorem scDeriv_push (hU : IsRelOpenInQuadrant G C U) {t : G 0 → F 0} (ht : IsSc1 (E := G) (F := F) U t) {z : G 1} (hz : z ∈ G.lvlSet U 1) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (π : F 0 →L[ℝ] V) (S : G 0 →L[ℝ] V) (he : ∀ u ∈ U, π (t u) = S u) (q : G 0) :
    π (scDeriv (E := G) (F := F) U t z q) = S q := by
  have d1 := π.hasFDerivAt.comp_hasFDerivWithinAt z (ht.isSc1With_scDeriv.hasFDerivWithinAt z hz)
  have d2 : HasFDerivWithinAt (π ∘ (t ∘ G.toBase 1)) (S.comp (G.toBase 1)) (G.lvlSet U 1) z := (S.comp (G.toBase 1)).hasFDerivWithinAt.congr (fun y hy => he _ hy) (he _ hz)
  have d3 := (hU.isScDomain.uniqueDiffWithinAt 1 z hz).eq d1 d2
  exact congrFun ((G.denseRange_inclK 0 1).equalizer (π.comp (scDeriv (E := G) (F := F) U t z)).continuous S.continuous (funext fun y => DFunLike.congr_fun d3 y)) q

end Abstract

/-! ## 2. The retraction and the parametrization at the centre -/

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

section Centre

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

variable (X 𝒜 h) in
/-- The projection `(r, a, k, v) ↦ (0, a, k, v)`. -/
def killR : ScOperator (KSrc X 𝒜 h) (KSrc X 𝒜 h) where
  lvl m := ((0 : (KSrc X 𝒜 h) m →L[ℝ] (Fin X.B.top → ℝ)).prod ((ContinuousLinearMap.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) m)) ∘L (.fst ℝ _ X.𝓕.DefPar))).prod (ContinuousLinearMap.snd ℝ _ X.𝓕.DefPar)
  incl_comm _ _ := rfl

theorem killR_apply (p : (KSrc X 𝒜 h) 0) : killR X 𝒜 h 0 p = ((0, p.1.2), p.2) := rfl

theorem killR_mem (p : (KSrc X 𝒜 h) 0) : killR X 𝒜 h 0 p ∈ kquad X 𝒜 h := fun _ => le_rfl

theorem killR_eq {p : (KSrc X 𝒜 h) 0} (hp : p.1.1 = 0) : killR X 𝒜 h 0 p = p := Prod.ext (Prod.ext hp.symm rfl) rfl

variable (X 𝒜 h) in
/-- The parameter `r`. -/
def rPart : (KSrc X 𝒜 h) 0 →L[ℝ] (Fin X.B.top → ℝ) := (ContinuousLinearMap.fst ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0)) ∘L (.fst ℝ _ X.𝓕.DefPar)

theorem kcen_r : (kcen X 𝒜 h).1.1 = 0 := rfl

theorem kcen_add_killR (p : (KSrc X 𝒜 h) 0) : (kcen X 𝒜 h + killR X 𝒜 h 0 p).1.1 = 0 := add_zero (0 : Fin X.B.top → ℝ)

section

variable [IsEmpty (FloorNode X.B)]

/-- **Without gluing the retraction is the identity.** -/
theorem kfix_of_r_zero (C : SecCoord X 𝒜 h) {p : (KSrc X 𝒜 h) 0} (hp : p.1.1 = 0) : kfix C p = p := by
  have h1 : (fun j => pjE C p.1.1 p.1.2.1 j (C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2))) = fun j => C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2) := funext fun j => by
    rcases j with z | e
    · exact pjE_zero C z (congrFun hp _) _
    · exact isEmptyElim e
  rw [kfix, h1, C.T.md_self]
  exact projK_inclK p

/-- **The parametrization without gluing**: `F (0, k, v) = (0, F_S (k), v)`. -/
theorem _root_.SFT.Filler.SecCoord.fwd_inclK_of_r_zero (C : SecCoord X 𝒜 h) {p : (KSrc X 𝒜 h) 0} (hp : p.1.1 = 0) : C.fwd (inclK p) = ((p.1.1, p.1.2.1, C.M.fwd (kerIncl X 𝒜 h 0 p.1.2.2)), p.2) := by
  have h2 : p.1.2.1 = 0 := Subsingleton.elim _ _
  refine Prod.ext ?_ rfl
  change tau X.hβ X.𝓕.𝔅 X.L X.hB (p.1.1, p.1.2.1, C.M.fwd (C.T.coS X.hβ p.1.1 p.1.2.1 (kerIncl X 𝒜 h 0 p.1.2.2))) = (p.1.1, p.1.2.1, C.M.fwd (kerIncl X 𝒜 h 0 p.1.2.2))
  rw [hp, h2, C.T.coS_zero]
  exact tau_zero (fun _ => rfl) rfl

end

/-- `(ṙ, a, k, v) ↦ (ṙ, a, T k, v)`, `T` the derivative of the coordinates by sections. -/
def _root_.SFT.Filler.SecCoord.tanB (C : SecCoord X 𝒜 h) : (KSrc X 𝒜 h) 0 →L[ℝ] X.Sp 0 :=
  let k : (KSrc X 𝒜 h) 0 →L[ℝ] (kerSp X 𝒜 h) 0 := (ContinuousLinearMap.snd ℝ (FloorNode X.B → ℂ) ((kerSp X 𝒜 h) 0)) ∘L (.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0)) ∘L (.fst ℝ _ X.𝓕.DefPar)
  let a : (KSrc X 𝒜 h) 0 →L[ℝ] (FloorNode X.B → ℂ) := (ContinuousLinearMap.fst ℝ (FloorNode X.B → ℂ) ((kerSp X 𝒜 h) 0)) ∘L (.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0)) ∘L (.fst ℝ _ X.𝓕.DefPar)
  ((rPart X 𝒜 h).prod (a.prod (C.M.tan ∘L kerIncl X 𝒜 h 0 ∘L k))).prod (ContinuousLinearMap.snd ℝ _ X.𝓕.DefPar)

theorem _root_.SFT.Filler.SecCoord.tanB_apply (C : SecCoord X 𝒜 h) (p : (KSrc X 𝒜 h) 0) : C.tanB p = ((p.1.1, p.1.2.1, C.M.tan (kerIncl X 𝒜 h 0 p.1.2.2)), p.2) := rfl

namespace FaceChart

variable {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰)

/-- The retraction in the coordinates centred at the centre of the chart. -/
abbrev rc : ScRetraction (KSrc X 𝒜 h) (kquad X 𝒜 h) := trRetr Fch.r kcen_mem_smooth kcen_add_mem

theorem rc_apply (p : (KSrc X 𝒜 h) 0) : Fch.rc p = kfix C (kcen X 𝒜 h + p) - kcen X 𝒜 h := congrArg (· - kcen X 𝒜 h) (Fch.eq_kfix _)

theorem zero_mem_rc : (0 : (KSrc X 𝒜 h) 1) ∈ (KSrc X 𝒜 h).lvlSet Fch.rc.U 1 := by
  change kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 0 ∈ Fch.r.U
  rw [map_zero, add_zero]; exact Fch.r.retract_subset Fch.cen_mem

theorem rc_r (p : (KSrc X 𝒜 h) 0) : (Fch.rc p).1.1 = p.1.1 := by
  rw [rc_apply]
  change (0 : Fin X.B.top → ℝ) + p.1.1 - 0 = p.1.1
  rw [zero_add, sub_zero]

theorem smooth_fwd : IsScSmooth (E := KSrc X 𝒜 h) (F := X.Sp) Fch.rc.U fun u => C.fwd (inclK (Fch.r (kcen X 𝒜 h + u))) :=
  IsScSmooth.comp Fch.rc.isScDomain Fch.r.isScDomain Fch.smooth_g ((isScSmooth_const_of_mem_smooth Fch.rc.isScDomain kcen_mem_smooth).add Fch.rc.isScDomain (isScSmooth_id Fch.rc.isScDomain)) fun _ hv => hv

/-- **The derivative of the parametrization keeps `ṙ`.** -/
theorem scDeriv_fwd_r (q : (KSrc X 𝒜 h) 0) : (show X.Sp 0 from scDeriv (E := KSrc X 𝒜 h) (F := X.Sp) Fch.rc.U (fun u => C.fwd (inclK (Fch.r (kcen X 𝒜 h + u)))) 0 q).1.1 = q.1.1 := by
  let π : X.Sp 0 →L[ℝ] (Fin X.B.top → ℝ) := (ContinuousLinearMap.fst ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (ZSp δ X.hB X.N) 0)) ∘L (.fst ℝ _ X.𝓕.DefPar)
  refine scDeriv_push Fch.rc.relOpen Fch.smooth_fwd.isSc1 Fch.zero_mem_rc π (rPart X 𝒜 h) (fun u _ => ?_) q
  rw [Fch.eq_kfix]
  exact zero_add u.1.1

variable [IsEmpty (FloorNode X.B)]

theorem rc_killR (p : (KSrc X 𝒜 h) 0) : Fch.rc (killR X 𝒜 h 0 p) = killR X 𝒜 h 0 p := by
  rw [rc_apply, kfix_of_r_zero C (kcen_add_killR p), add_sub_cancel_left]

theorem rc_zero : Fch.rc 0 = 0 := by
  have h1 := Fch.rc_killR 0
  rwa [map_zero] at h1

/-- **The derivative of the retraction at the centre is the identity.** It is an idempotent, it is the identity on `{ṙ = 0}` and it keeps `ṙ`. -/
theorem scDeriv_rc (q : (KSrc X 𝒜 h) 0) : scDeriv (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) Fch.rc.U Fch.rc 0 q = q := by
  set P : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0 := scDeriv (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) Fch.rc.U Fch.rc 0 with hP
  have h1 : ∀ v, P (killR X 𝒜 h 0 v) = killR X 𝒜 h 0 v := fun v =>
    scDeriv_comp_proj Fch.rc.relOpen Fch.rc.isScSmooth.isSc1 Fch.zero_mem_rc (killR X 𝒜 h) killR_mem (map_zero _) (t' := killR X 𝒜 h 0) ((killR X 𝒜 h 0).comp ((KSrc X 𝒜 h).toBase 1)).hasFDerivAt (fun u _ => Fch.rc_killR u) v
  have h2 : ∀ v, (P v).1.1 = v.1.1 := fun v => scDeriv_push Fch.rc.relOpen Fch.rc.isScSmooth.isSc1 Fch.zero_mem_rc (rPart X 𝒜 h) (rPart X 𝒜 h) (fun u _ => Fch.rc_r u) v
  have h3 : ∀ v, P (P v) = P v := fun v => by
    have h4 := scDeriv_comp_apply' (G := KSrc X 𝒜 h) Fch.rc.relOpen Fch.rc.relOpen Fch.rc.isScSmooth.isSc1 Fch.rc.isScSmooth.isSc1 Fch.rc.mapsTo Fch.zero_mem_rc v
    rw [levelMap_eq_of_toBase_eq (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) (y := (0 : (KSrc X 𝒜 h) 1)) (by rw [map_zero]; exact Fch.rc_zero.symm)] at h4
    refine h4.trans ?_
    have h5 : IsSc1 (F := KSrc X 𝒜 h) Fch.rc.U (Fch.rc ∘ Fch.rc) := (IsScSmooth.comp Fch.rc.isScDomain Fch.rc.isScDomain Fch.rc.isScSmooth Fch.rc.isScSmooth Fch.rc.mapsTo).isSc1
    exact congrArg (fun T : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0 => T v) (scDeriv_eq_of_eqOn_relOpen Fch.rc.relOpen h5 Fch.rc.isScSmooth.isSc1 subset_rfl subset_rfl (fun u hu => Fch.rc.idem u hu) Fch.zero_mem_rc)
  have h6 : (q - P q).1.1 = 0 := (congrArg (q.1.1 - ·) (h2 q)).trans (sub_self _)
  have h7 := h1 (q - P q)
  rw [killR_eq h6, map_sub, h3, sub_self] at h7
  exact (sub_eq_zero.1 h7.symm).symm

/-- **All forms satisfy the matching conditions over the points without gluing**: there are no conditions. -/
theorem fib_of_r_zero (p : Fch.O) (hp : p.1.1.1 = 0) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) : η ∈ Fch.𝓜.fib p :=
  (Fch.fib p η).2 fun i hi => absurd (by
    have h2 : p.1.1.2.1 = 0 := Subsingleton.elim _ _
    rw [C.fwd_inclK_of_r_zero hp, hp, h2]
    exact BuildingFamily.glPar_zero _ i.1) hi

/-- **The derivative of the parametrization at the centre**: `(0, k, v) ↦ (0, T k, v)`. -/
theorem scDeriv_fwd {q : (KSrc X 𝒜 h) 0} (hq : q.1.1 = 0) :
    scDeriv (E := KSrc X 𝒜 h) (F := X.Sp) Fch.rc.U (fun u => C.fwd (inclK (Fch.r (kcen X 𝒜 h + u)))) 0 q = C.tanB q := by
  let k : (KSrc X 𝒜 h) 1 →L[ℝ] (kerSp X 𝒜 h) 1 := (ContinuousLinearMap.snd ℝ (FloorNode X.B → ℂ) ((kerSp X 𝒜 h) 1)) ∘L (.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 1)) ∘L (.fst ℝ _ X.𝓕.DefPar)
  let a : (KSrc X 𝒜 h) 1 →L[ℝ] (FloorNode X.B → ℂ) := (ContinuousLinearMap.fst ℝ (FloorNode X.B → ℂ) ((kerSp X 𝒜 h) 1)) ∘L (.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 1)) ∘L (.fst ℝ _ X.𝓕.DefPar)
  -- the parametrization on `{r = 0}`
  let t' : (KSrc X 𝒜 h) 0 → X.Sp 0 := fun p => ((0, (kcen X 𝒜 h).1.2.1 + p.1.2.1, C.M.fwd (kerIncl X 𝒜 h 0 ((kcen X 𝒜 h).1.2.2 + p.1.2.2))), (kcen X 𝒜 h).2 + p.2)
  obtain ⟨c, hc⟩ : ∃ c : (KSrc X 𝒜 h) 1, (KSrc X 𝒜 h).toBase 1 c = kcen X 𝒜 h := (KSrc X 𝒜 h).toScScale.mem_smooth_iff.1 kcen_mem_smooth 1
  have hc2 : (kerSp X 𝒜 h).toBase 1 c.1.2.2 = (kcen X 𝒜 h).1.2.2 := congrArg (fun q : (KSrc X 𝒜 h) 0 => q.1.2.2) hc
  have h1 : kerIncl X 𝒜 h 1 c.1.2.2 = SecSp.cen₁ 𝒜 h X.v₀ := by
    refine (SecSp 𝒜 h).toBase_injective 1 ?_
    rw [SecSp.toBase_cen₁, (kerIncl X 𝒜 h).toBase_comm, hc2]
    exact congrArg (fun q : (PSrc X 𝒜 h) 0 => q.1.2.2) (inclK_kcen C)
  have h3 : HasFDerivAt (fun p : (KSrc X 𝒜 h) 1 => C.M.fwd ((SecSp 𝒜 h).toBase 1 (kerIncl X 𝒜 h 1 (c.1.2.2 + k p)))) ((C.M.tan.comp ((SecSp 𝒜 h).toBase 1)).comp ((kerIncl X 𝒜 h 1).comp k)) 0 := by
    have h4 : HasFDerivAt (C.M.fwd ∘ (SecSp 𝒜 h).toBase 1) (C.M.tan.comp ((SecSp 𝒜 h).toBase 1)) (kerIncl X 𝒜 h 1 (c.1.2.2 + k 0)) := by
      rw [map_zero, add_zero, h1]; exact C.M.hasFDerivAt_fwd
    have h5 : HasFDerivAt (fun p : (KSrc X 𝒜 h) 1 => kerIncl X 𝒜 h 1 (c.1.2.2 + k p)) ((kerIncl X 𝒜 h 1).comp k) 0 := (kerIncl X 𝒜 h 1).hasFDerivAt.comp (0 : (KSrc X 𝒜 h) 1) (k.hasFDerivAt.const_add c.1.2.2)
    exact h4.comp (0 : (KSrc X 𝒜 h) 1) h5
  have h6 := ((hasFDerivAt_const (0 : Fin X.B.top → ℝ) (0 : (KSrc X 𝒜 h) 1)).prodMk ((a.hasFDerivAt.const_add (kcen X 𝒜 h).1.2.1).prodMk h3)).prodMk
    (((ContinuousLinearMap.snd ℝ _ X.𝓕.DefPar : (KSrc X 𝒜 h) 1 →L[ℝ] X.𝓕.DefPar).hasFDerivAt (x := (0 : (KSrc X 𝒜 h) 1))).const_add (kcen X 𝒜 h).2)
  have h7 : HasFDerivAt (t' ∘ (KSrc X 𝒜 h).toBase 1) ((C.tanB.comp (killR X 𝒜 h 0)).comp ((KSrc X 𝒜 h).toBase 1)) 0 := by
    have e1 : t' ∘ (KSrc X 𝒜 h).toBase 1 = fun p : (KSrc X 𝒜 h) 1 => (((0, (kcen X 𝒜 h).1.2.1 + a p, C.M.fwd ((SecSp 𝒜 h).toBase 1 (kerIncl X 𝒜 h 1 (c.1.2.2 + k p)))), (kcen X 𝒜 h).2 + p.2) : X.Sp 0) := funext fun p => by
      rw [(kerIncl X 𝒜 h).toBase_comm, map_add, hc2]; rfl
    rw [e1]
    refine h6.congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    change ((0, a p, C.M.tan ((SecSp 𝒜 h).toBase 1 (kerIncl X 𝒜 h 1 (k p)))), p.2) = C.tanB (killR X 𝒜 h 0 ((KSrc X 𝒜 h).toBase 1 p))
    rw [C.tanB_apply, (kerIncl X 𝒜 h).toBase_comm]; rfl
  have h8 := scDeriv_comp_proj Fch.rc.relOpen Fch.smooth_fwd.isSc1 Fch.zero_mem_rc (killR X 𝒜 h) killR_mem (map_zero _) (t' := t') h7 (fun u _ => by
    rw [Fch.eq_kfix, kfix_of_r_zero C (kcen_add_killR u), C.fwd_inclK_of_r_zero (kcen_add_killR u), kcen_add_killR u]; rfl) q
  rw [killR_eq hq] at h8
  exact h8.trans (congrArg C.tanB (killR_eq hq))

end FaceChart

end Centre

end SFT
