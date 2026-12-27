import SFT.Building.ClassicalPatching
import SFT.Building.FilledCollarEstimate
import SFT.Filler.SectionCR
import Polyfold.Chapter5.Theorem5315_LocalTangent

/-!
# Continuity in the norm of the linearized Cauchy–Riemann operator

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 11.3 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4.

In a chart centred at a building of height one without nodal pairs there are no parameters of a gluing. The surface is fixed, the Cauchy–Riemann section in the coordinates by sections has no filler, and it is a map `f` between fixed Banach spaces: the variables are the
asymptotic constants at the punctures, the sections, and the variations of the complex structure. This map is `C^∞` in the classical sense on every level, near the centre. At the ends the reason is that the cylinders over the periodic orbits are solutions for all values of the
asymptotic constants, so that the section is a smooth function of the constants with values in the weighted space.

* `kquad_eq_univ`, `IsFilledSection.eq_section`: without pairs there is no quadrant, and `f` is the Cauchy–Riemann section.
* `IsReadSection.smoothFormAt_off`, `smoothFormAt_disc`, `smoothFormAt_end`: smoothness near the points off the discs, on the discs, and at the free punctures and marked points.
* **`IsReadSection.exists_contDiffOn_filM`**: smoothness on every level.
* **`IsFilledSection.exists_contDiffOn_level`**: `f` on the level `m` is `C^∞` on a neighbourhood of the centre.
* **`IsFilledSection.exists_contDiffOn`**: on a neighbourhood of the centre `f` is `C^∞` from level `0` to level `0`, `Df` is the classical derivative, and it is continuous for the norm of the bounded operators, on level `0` and so also at the points of level `1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap Contracts)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}
  {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

/-! ## 1. Buildings without pairs -/

/-- A building of height one without nodes has no pairs. -/
theorem isEmpty_pr (hT : X.B.top = 0) [IsEmpty (FloorNode X.B)] : IsEmpty (Pr X.B) :=
  haveI : IsEmpty (IfacePair X.B) := ⟨fun z => by
    have h1 := z.2.2
    have h2 := X.hB.floor_le z.1.2
    omega⟩
  inferInstanceAs (IsEmpty (IfacePair X.B ⊕ FloorNode X.B))

theorem notMem_nodalPts [IsEmpty (Pr X.B)] (x : X.Srf.S) : x ∉ X.Srf.nodalPts := fun hx => isEmptyElim (exists_pairPt hx).choose.1

variable (X 𝒜 h) in
/-- Without interfaces the quadrant is the whole space. -/
theorem kquad_eq_univ (hT : X.B.top = 0) : kquad X 𝒜 h = univ := eq_univ_of_forall fun _ m => absurd m.2 (by omega)

/-- Without pairs a filled section satisfies the conditions `IsReadSection`: there are no fillers. -/
theorem IsFilledSection.isReadSection_of_isEmpty [IsEmpty (Pr X.B)] (hf : IsFilledSection Fc D f W s₂) : IsReadSection Fc D f W s₂ :=
  { isOpen := hf.isOpen, cen_mem := hf.cen_mem, smooth := hf.smooth, eq_core := hf.eq_core
    iface := fun z => (IsEmpty.false (Sum.inl z : Pr X.B)).elim
    node := fun e => (IsEmpty.false (Sum.inr e : Pr X.B)).elim }

/-- **Without pairs `f` is the Cauchy–Riemann section** in the coordinates `F` of the base and `A` of the fibres. -/
theorem IsFilledSection.eq_section [IsEmpty (Pr X.B)] (hf : IsFilledSection Fc D f W s₂) {p : (KSrc X 𝒜 h) 0} (hp : p ∈ W ∩ kquad X 𝒜 h) :
    f p = Fc.A (C.fwd (inclK p)) (D.s (C.fwd (inclK p))) := hf.eq_sec p ⟨hp.1, hp.2, fun j => isEmptyElim j⟩

/-! ## 2. The local smoothness -/

variable {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)}

/-- **Off the discs.** -/
theorem IsReadSection.smoothFormAt_off (hf : IsReadSection Fc D f W s₂) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (m : ℕ) {y : X.Srf.S} (hy : y ∈ offDiscs X) :
    SmoothFormAt (mapBundle 𝒜 h) le_rfl m (filM Φ f m (kPar₀ X)) y := by
  have hyW := notMem_pts_of_off hy
  obtain ⟨φ, c, hφ, hys, h0⟩ := exists_chart_ne (endSystem δ X.hB) hyW
  obtain ⟨T, hT, hv⟩ := hf.value_off hΦ m
  obtain ⟨O, V, o1, o2, v1, v2, hG⟩ := exists_smooth_off (C := C) Fc D hT hφ hy hys
  have hv' := (((continuous_const (y := kPar₀ X)).prodMk continuous_id).tendsto (0 : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m)).eventually hv
  obtain ⟨ε₁, hε₁, hb⟩ := Metric.eventually_nhds_iff_ball.1 hv'
  obtain ⟨ε₂, hε₂, hf₂⟩ := eventually_filM hf hΦ m
  let R : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m →L[ℝ] (PUnit.{1} × (NPar X.B × X.𝓕.DefPar)) × secM 𝒜 h m :=
    ((0 : _ →L[ℝ] PUnit.{1}).prod ((ContinuousLinearMap.fst ℝ _ _).comp (subL 𝒜 h Φ m))).prod ((ContinuousLinearMap.snd ℝ _ _).comp (subL 𝒜 h Φ m))
  refine SmoothFormAt.of_chart (hB := isMatched_mapBundle 𝒜 h) hyW hφ hys h0 o1 o2 one_pos v1 v2 hG R ((isOpen_offDiscs X).inter φ.open_source) ⟨hy, hys⟩ ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun x hx z hz _ => ?_⟩
  rw [hf₂.self_of_nhds x (hx.trans_le (min_le_right _ _))]
  have e1 : ((PUnit.unit, 0) : PUnit.{1} × (NPar X.B × X.𝓕.DefPar)) + (R x).1 = (PUnit.unit, (subL 𝒜 h Φ m x).1) := Prod.ext rfl (zero_add _)
  rw [e1]
  exact hb x (mem_ball_zero_iff.2 (hx.trans_le (min_le_left _ _))) φ c hφ z hz.1 hz.2

/-- **On the closed discs**, the centres not included. -/
theorem IsReadSection.smoothFormAt_disc [IsEmpty (Pr X.B)] (hf : IsReadSection Fc D f W s₂) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (m : ℕ) {x₀ : X.Srf.S} (hx : x₀ ∈ (endSystem δ X.hB).pts) {p₀ : ℝ × ℝ} (hp : 0 ≤ p₀.1) :
    SmoothFormAt (mapBundle 𝒜 h) le_rfl m (filM Φ f m (kPar₀ X)) (X.Srf.polar (X.𝓕.𝔅.chart x₀) p₀) := by
  obtain ⟨G₀, O, V, U, o1, o2, v1, v2, u1, u2, hG, ε, hε, hv⟩ := hf.value_disc hΦ m hx hp (κ := Empty) (B := fun k => k.elim) fun k => k.elim
  obtain ⟨e1, hsr, hev⟩ := eventually_disc hx hp
  obtain ⟨hh, hball⟩ := X.𝓕.𝔅.isHolChart ((mem_pts_iff X.hB).1 hx)
  let R : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m →L[ℝ] (((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × ((NPar X.B × X.𝓕.DefPar) × (Empty → ℝ))) × secM 𝒜 h m :=
    ((0 : _ →L[ℝ] (Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)).prod (((ContinuousLinearMap.fst ℝ _ _).comp (subL 𝒜 h Φ m)).prod 0)).prod ((ContinuousLinearMap.snd ℝ _ _).comp (subL 𝒜 h Φ m))
  refine SmoothFormAt.of_chart (hB := isMatched_mapBundle 𝒜 h) (hev.self_of_nhds).2.1 hh hsr (by rw [e1]; exact expPolar_ne _) o1 (o2 0) one_pos v1 v2 hG R u1 u2 ⟨ε, hε, fun x hx z hz _ => ?_⟩
  refine (hv.self_of_nhds x hx 0 (fun j => isEmptyElim j) z hz).trans ?_
  have h1 : (((kPar₀ X).1, ((0 : NPar X.B × X.𝓕.DefPar), (0 : Empty → ℝ))) : ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × ((NPar X.B × X.𝓕.DefPar) × (Empty → ℝ))) + (R x).1 = ((kPar₀ X).1, (((kMap 𝒜 h Φ m (x.1.1, x.2)).1, x.1.2), 0)) :=
    Prod.ext (add_zero _) (Prod.ext (zero_add _) (zero_add _))
  exact congrArg (fun q => G₀ (q, _)) h1.symm

/-- **At the punctures and the marked points.** The hypothesis `hs`: the map at the centre is of all classes. -/
theorem IsReadSection.smoothFormAt_end (hf : IsReadSection Fc D f W s₂) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k)
    (hs : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) (m : ℕ) {x₀ : X.Srf.S} (hx : x₀ ∈ (endSystem δ X.hB).pts) (hn : x₀ ∉ X.Srf.nodalPts) :
    SmoothFormAt (mapBundle 𝒜 h) le_rfl m (filM Φ f m (kPar₀ X)) x₀ := by
  obtain ⟨e, rfl⟩ := PEnd.exists_pt (((mem_pts_iff X.hB).1 hx).resolve_right hn)
  have hd := X.𝓕.𝔅.isDisk X.hB hx
  obtain ⟨T, hT, s₁, hs₁, ε, hε, hv⟩ := hf.value_end hΦ m e hn
  obtain ⟨N₁, hN₁, hNv⟩ := exists_endForm₁ (mapBundle 𝒜 h) hd hx (isCut_neckCut hx) (endCoef C hT e)
  obtain ⟨c, R, hR⟩ := exists_endAff Φ hs m e
  obtain ⟨U, hU, hxU, hUv⟩ := ev_eq_of_polar (mapBundle 𝒜 h) hx s₁
  refine ⟨U, hU, hxU, fun x => N₁ m (c + R x), ε, hε, ((hN₁.contDiffOn m).comp (contDiff_const.add R.contDiff).contDiffOn fun x _ => ⟨mem_univ _, mem_univ _⟩), fun x hx => hUv m _ _ fun q hq hq1 hκ => ?_⟩
  obtain ⟨h7, h4⟩ := hR x
  have h3 := hNv m (c + R x).1 (c + R x).2 q hq
  rw [hκ, one_smul] at h3
  exact ⟨_, hv.self_of_nhds x (mem_ball_zero_iff.1 hx) q hq1 _ (differentiableAt_endRd (Nat.le_succ 2) le_rfl hd (c + R x).2 (by rw [one_mul]; exact hq)) h4,
    h3.trans (congrArg _ (congrArg (fun p => (endCoef C hT e).expr p _ _ _ _) h7))⟩

/-- **The section is `C^∞` on every level near `0`**, in the variables `((n, v), x)`: constants at the punctures, variations of the complex structure, sections. -/
theorem IsReadSection.exists_contDiffOn_filM [IsEmpty (Pr X.B)] (hf : IsReadSection Fc D f W s₂) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k)
    (hs : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) (m : ℕ) : ∃ ε > 0, ContDiffOn ℝ ∞ (filM Φ f m (kPar₀ X)) (ball 0 ε) := by
  refine exists_contDiffOn_of_smoothFormAt (B := mapBundle 𝒜 h) (hℓ := le_rfl) fun y => ?_
  by_cases hy : y ∈ offDiscs X
  · exact hf.smoothFormAt_off hΦ m hy
  obtain ⟨x₀, hx, hyd⟩ : ∃ x ∈ (endSystem δ X.hB).pts, y ∈ (X.𝓕.𝔅.chart x).symm '' closedBall 0 1 := by
    simpa [offDiscs] using hy
  by_cases hyx : y = x₀
  · rw [hyx]; exact hf.smoothFormAt_end hΦ hs m hx (notMem_nodalPts _)
  · obtain ⟨p, hp, rfl⟩ := (X.𝓕.𝔅.isDisk X.hB hx).exists_polar hyd hyx
    exact hf.smoothFormAt_disc hΦ m hx hp

/-! ## 3. The section in the coordinates -/

variable (X 𝒜 h) in
/-- The variables `((n, v), x)` of a point of the level `m`: an affine map. -/
def srcInv (m : ℕ) (p : (KSrc X 𝒜 h) m) : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m :=
  let ξ : NPar X.B × secM 𝒜 h m := kerIncl X 𝒜 h m p.1.2.2
  ((ξ.1 - ZSp.par X.v₀, p.2), ξ.2)

theorem contDiff_srcInv (m : ℕ) : ContDiff ℝ ∞ (srcInv X 𝒜 h m) := by
  let L : (KSrc X 𝒜 h) m →L[ℝ] NPar X.B × secM 𝒜 h m := (kerIncl X 𝒜 h m).comp ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))
  let L₂ : (KSrc X 𝒜 h) m →L[ℝ] X.𝓕.DefPar := ContinuousLinearMap.snd ℝ _ _
  exact ((L.contDiff.fst.sub contDiff_const).prodMk L₂.contDiff).prodMk L.contDiff.snd

/-- The projection is the identity on the kernel, on every level. -/
theorem kerProj_incl_level (m : ℕ) (k : (kerSp X 𝒜 h) m) : kerProj X 𝒜 h m (kerIncl X 𝒜 h m k) = k := by
  apply (kerSp X 𝒜 h).toBase_injective m
  rw [ScOperator.toBase_comm, ScOperator.toBase_comm, kerProj_incl]

/-- Without parameters of a gluing `srcInv` is a right inverse of the change of variables. -/
theorem srcM_srcInv (hT : X.B.top = 0) [IsEmpty (FloorNode X.B)] (m : ℕ) (p : (KSrc X 𝒜 h) m) : srcM 𝒜 h (kerProj X 𝒜 h) m (kPar₀ X) (srcInv X 𝒜 h m p) = p := by
  refine Prod.ext (Prod.ext (funext fun i => absurd i.2 (by omega)) (Prod.ext (funext fun e => isEmptyElim e) ?_)) rfl
  refine Eq.trans (congrArg (kerProj X 𝒜 h m) ?_) (kerProj_incl_level m p.1.2.2)
  exact Prod.ext (add_sub_cancel _ _) rfl

/-- The centre has the variables `0`. -/
theorem srcInv_eq_zero (C : SecCoord X 𝒜 h) (m : ℕ) {c : (KSrc X 𝒜 h) m} (hc : (KSrc X 𝒜 h).toBase m c = kcen X 𝒜 h) : srcInv X 𝒜 h m c = 0 := by
  have e0 : (kerSp X 𝒜 h).toBase m c.1.2.2 = (kcen X 𝒜 h).1.2.2 ∧ c.2 = (kcen X 𝒜 h).2 := by
    rw [ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.prod_toBase] at hc
    exact ⟨congrArg (fun p : (KSrc X 𝒜 h) 0 => p.1.2.2) hc, (ScBanach.const_toBase _ m _).symm.trans (congrArg (fun p : (KSrc X 𝒜 h) 0 => p.2) hc)⟩
  have h1 : kerIncl X 𝒜 h m c.1.2.2 = mkM 𝒜 h m (ZSp.par X.v₀, 0) := by
    apply (SecSp 𝒜 h).toBase_injective m
    rw [ScOperator.toBase_comm, e0.1]
    refine (congrArg (fun p : (PSrc X 𝒜 h) 0 => p.1.2.2) (inclK_kcen C)).trans ?_
    exact ((ScBanach.prod_toBase _ _ m _).trans (Prod.ext (ScBanach.const_toBase _ m _) (map_zero _))).symm
  have h2 : (kerIncl X 𝒜 h m c.1.2.2 : NPar X.B × secM 𝒜 h m) = (ZSp.par X.v₀, 0) := h1
  refine Prod.ext (Prod.ext ?_ e0.2) (show (kerIncl X 𝒜 h m c.1.2.2 : NPar X.B × secM 𝒜 h m).2 = 0 from congrArg Prod.snd h2)
  exact sub_eq_zero.2 (congrArg Prod.fst h2)

/-- **The section on the level `m` is `C^∞`** on a neighbourhood of the centre, in the classical sense. -/
theorem IsFilledSection.exists_contDiffOn_level (hf : IsFilledSection Fc D f W s₂) (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hT : X.B.top = 0) [IsEmpty (FloorNode X.B)] (m : ℕ) :
    ∃ W' : Set ((KSrc X 𝒜 h) m), IsOpen W' ∧ (∀ c, (KSrc X 𝒜 h).toBase m c = kcen X 𝒜 h → c ∈ W') ∧
      ContDiffOn ℝ ∞ (levelMap (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) f m) W' := by
  have := isEmpty_pr hT
  obtain ⟨ε, hε, h1⟩ := hf.isReadSection_of_isEmpty.exists_contDiffOn_filM kerProj_incl (rest_smooth hB) m
  refine ⟨srcInv X 𝒜 h m ⁻¹' ball 0 ε, isOpen_ball.preimage (contDiff_srcInv m).continuous, fun c hc => ?_, ?_⟩
  · rw [mem_preimage, srcInv_eq_zero C m hc]; exact mem_ball_self hε
  refine (h1.comp (contDiff_srcInv m).contDiffOn fun p hp => hp).congr fun p _ => ?_
  exact (congrArg (levelMap (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) f m) (srcM_srcInv hT m p)).symm

/-- **Continuity in the norm of the linearized Cauchy–Riemann operator.** Let the chart be centred at a building of all classes, of height one and without nodal pairs. Then on a neighbourhood `W'` of the centre
`f` is the Cauchy–Riemann section in the coordinates, there is no quadrant, and `f` is `C^∞` in the classical sense from level `0` to level `0`; the linearization `Df(x)` at the points `x` of level `1` is the classical derivative, and it is continuous for the norm of `L(E₀, F₀)`, already for the
topology of level `0`. -/
theorem IsFilledSection.exists_contDiffOn (hf : IsFilledSection Fc D f W s₂) (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hT : X.B.top = 0) [IsEmpty (FloorNode X.B)] :
    ∃ W' : Set ((KSrc X 𝒜 h) 0), IsOpen W' ∧ kcen X 𝒜 h ∈ W' ∧ W' ⊆ W ∩ kquad X 𝒜 h ∧ ContDiffOn ℝ ∞ f W' ∧
      (∀ p ∈ W', f p = Fc.A (C.fwd (inclK p)) (D.s (C.fwd (inclK p)))) ∧
      (∀ x ∈ (KSrc X 𝒜 h).lvlSet W' 1, scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (W ∩ kquad X 𝒜 h) f x = fderiv ℝ f ((KSrc X 𝒜 h).toBase 1 x)) ∧
      ContinuousOn (fderiv ℝ f) W' ∧
      ContinuousOn (scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (W ∩ kquad X 𝒜 h) f) ((KSrc X 𝒜 h).lvlSet W' 1) := by
  have := isEmpty_pr hT
  obtain ⟨W₀, w1, w2, w3⟩ := hf.exists_contDiffOn_level hB hT 0
  have e0 : levelMap (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) f 0 = f := funext fun p => levelMap_zero f p
  rw [e0] at w3
  have hQ : kquad X 𝒜 h = univ := kquad_eq_univ X 𝒜 h hT
  have ho : IsOpen (W₀ ∩ W) := w1.inter hf.isOpen
  have hsub : W₀ ∩ W ⊆ W ∩ kquad X 𝒜 h := fun p hp => ⟨hp.2, hQ ▸ mem_univ p⟩
  have hc : ContDiffOn ℝ ∞ f (W₀ ∩ W) := w3.mono inter_subset_left
  have hd : ContinuousOn (fderiv ℝ f) (W₀ ∩ W) := hc.continuousOn_fderiv_of_isOpen ho (by simp)
  have hD : ∀ x ∈ (KSrc X 𝒜 h).lvlSet (W₀ ∩ W) 1, scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (W ∩ kquad X 𝒜 h) f x = fderiv ℝ f ((KSrc X 𝒜 h).toBase 1 x) := fun x hx => by
    have h1 : HasFDerivAt f (fderiv ℝ f ((KSrc X 𝒜 h).toBase 1 x)) ((KSrc X 𝒜 h).toBase 1 x) := ((hc.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    exact scDeriv_eq_of_hasFDerivWithinAt (F := (mapBundle 𝒜 h).sp 2 le_rfl) (isRelOpen_kquad hf.isOpen) hf.smooth.isSc1 ((KSrc X 𝒜 h).lvlSet_mono hsub 1 hx) (h1.comp x ((KSrc X 𝒜 h).toBase 1).hasFDerivAt).hasFDerivWithinAt
  refine ⟨W₀ ∩ W, ho, ⟨w2 _ rfl, hf.cen_mem⟩, hsub, hc, fun p hp => hf.eq_section (hsub hp), hD, hd, ?_⟩
  exact (hd.comp ((KSrc X 𝒜 h).toBase 1).continuous.continuousOn fun x hx => hx).congr hD

end SFT.Filler
