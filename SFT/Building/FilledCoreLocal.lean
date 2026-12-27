import SFT.Building.FilledCoreChart
import SFT.Building.FilledCoreSubst
import SFT.Building.NeckPatch

/-!
# The estimate for the filled section off the discs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

* `KPar`: the gluing parameters `(r, a)` with `r ≥ 0`.
* `srcB m b ((n, v), x)`: **the change of variables**: the point `(r, a, k, v)` of `KSrc`, `(r, a) = b`, where `k = Φ(n₀ + n, x)`, for a projection `Φ` onto the kernel of the linear conditions, e.g. `kerProj` or that of `exists_neckProj`. `kMap m`: this projection on the level `m`; `kerIncl_srcB`: `k = (n₀ + n', x')` with `(n', x') = kMap m (n, x)`. `tendsto_srcB`.
* **`coreLocalAt_off`**: for a filled section `f`, read in these variables on the level `m`, the estimate `CoreLocalAt` near every point which is in none of the closed discs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap Contracts)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord
attribute [local instance] fintypeFreeX

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-! ## 1. The change of variables -/

variable (X) in
/-- **The gluing parameters** `(r, a)`, `r ≥ 0`. -/
abbrev KPar : Type := {b : (Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) // ∀ m, 0 ≤ b.1 m}

variable (X) in
/-- The parameters at the centre. -/
def kPar₀ : KPar X := ⟨0, fun _ => le_rfl⟩

variable (𝒜 h) in
/-- The sections on the level `m`. -/
abbrev secM (m : ℕ) : Type := (EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)) m

variable (𝒜 h) in
/-- The pair `(n, x)` as an element of `SecSp`. -/
def mkM (m : ℕ) : (NPar X.B × secM 𝒜 h m) →L[ℝ] (SecSp 𝒜 h) m := ContinuousLinearMap.id ℝ _

variable (𝒜 h) in
/-- **The projection onto the kernel of the linear conditions**, on the level `m`. -/
def kMap (Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)) (m : ℕ) : (NPar X.B × secM 𝒜 h m) →L[ℝ] NPar X.B × secM 𝒜 h m := ((kerIncl X 𝒜 h m).comp (Φ m)).comp (mkM 𝒜 h m)

variable (𝒜 h) in
/-- **The change of variables**: `((r, a), ((n, v), x)) ↦ (r, a, k, v)`, `k` the projection of `(n₀ + n, x)`. -/
def srcB (Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)) (m : ℕ) (b : KPar X) (x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) : (KSrc X 𝒜 h) 0 :=
  ((b.1.1, b.1.2, Φ 0 (SecSp.cen 𝒜 h X.v₀ + (SecSp 𝒜 h).toBase m (mkM 𝒜 h m (x.1.1, x.2)))), x.1.2)

variable {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)}

/-- A projection onto the kernel keeps the centre. -/
theorem proj_cen (C : SecCoord X 𝒜 h) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) : Φ 0 (SecSp.cen 𝒜 h X.v₀) = kerProj X 𝒜 h 0 (SecSp.cen 𝒜 h X.v₀) := by
  have h1 : kerIncl X 𝒜 h 0 (kerProj X 𝒜 h 0 (SecSp.cen 𝒜 h X.v₀)) = SecSp.cen 𝒜 h X.v₀ := kerIncl_proj C.cen_mem_core.2.2
  conv_lhs => rw [← h1]
  exact hΦ _

theorem kerIncl_srcB (C : SecCoord X 𝒜 h) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (m : ℕ) (b : KPar X) (x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) :
    kerIncl X 𝒜 h 0 (srcB 𝒜 h Φ m b x).1.2.2 = SecSp.cen 𝒜 h X.v₀ + (SecSp 𝒜 h).toBase m (mkM 𝒜 h m (kMap 𝒜 h Φ m (x.1.1, x.2))) := by
  have h1 : kerIncl X 𝒜 h 0 (Φ 0 (SecSp.cen 𝒜 h X.v₀)) = SecSp.cen 𝒜 h X.v₀ := by rw [proj_cen C hΦ]; exact kerIncl_proj C.cen_mem_core.2.2
  change kerIncl X 𝒜 h 0 (Φ 0 (SecSp.cen 𝒜 h X.v₀ + (SecSp 𝒜 h).toBase m (mkM 𝒜 h m (x.1.1, x.2)))) = _
  rw [map_add, map_add, h1, ← ScOperator.toBase_comm, ← ScOperator.toBase_comm]; rfl

/-- The parameter `n` of the point. -/
theorem par_srcB (C : SecCoord X 𝒜 h) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (m : ℕ) (b : KPar X) (x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) : SecSp.par (kerIncl X 𝒜 h 0 (srcB 𝒜 h Φ m b x).1.2.2) = ZSp.par X.v₀ + (kMap 𝒜 h Φ m (x.1.1, x.2)).1 := by
  rw [kerIncl_srcB C hΦ]
  change ZSp.par X.v₀ + SecSp.par ((SecSp 𝒜 h).toBase m (mkM 𝒜 h m (kMap 𝒜 h Φ m (x.1.1, x.2)))) = _
  exact congrArg (ZSp.par X.v₀ + ·) ((congrArg Prod.fst (ScBanach.prod_toBase _ _ m _)).trans (ScBanach.const_toBase _ m _))

/-- The values of the section of the point. -/
theorem val_srcB (C : SecCoord X 𝒜 h) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (m : ℕ) (b : KPar X) (x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) (y : X.Srf.S) :
    SecSp.val (kerIncl X 𝒜 h 0 (srcB 𝒜 h Φ m b x).1.2.2) y = EndBundle.sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m y (kMap 𝒜 h Φ m (x.1.1, x.2)).2 := by
  rw [kerIncl_srcB C hΦ]
  have h1 : SecSp.sect (SecSp.cen 𝒜 h X.v₀ + (SecSp 𝒜 h).toBase m (mkM 𝒜 h m (kMap 𝒜 h Φ m (x.1.1, x.2)))) = (EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)).toBase m (kMap 𝒜 h Φ m (x.1.1, x.2)).2 :=
    (zero_add _).trans (congrArg Prod.snd (ScBanach.prod_toBase _ _ m _))
  rw [SecSp.val, h1, sev_base]

/-- **For `(r, a) → 0`, `(n, v, x) → 0` the points tend to the centre**, in the quadrant. -/
theorem tendsto_srcB (C : SecCoord X 𝒜 h) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (m : ℕ) : Tendsto (fun q : KPar X × ((NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) => srcB 𝒜 h Φ m q.1 q.2) (𝓝 (kPar₀ X, 0)) (𝓝[kquad X 𝒜 h] (kcen X 𝒜 h)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun q => q.1.2⟩
  have h1 : Continuous fun q : KPar X × ((NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) => srcB 𝒜 h Φ m q.1 q.2 := by
    have a1 : Continuous fun q : KPar X × ((NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) => Φ 0 (SecSp.cen 𝒜 h X.v₀ + (SecSp 𝒜 h).toBase m (mkM 𝒜 h m (q.2.1.1, q.2.2))) :=
      (Φ 0).continuous.comp (continuous_const.add (((SecSp 𝒜 h).toBase m).continuous.comp ((mkM 𝒜 h m).continuous.comp (continuous_snd.fst.fst.prodMk continuous_snd.snd))))
    exact ((continuous_subtype_val.comp continuous_fst).fst.prodMk ((continuous_subtype_val.comp continuous_fst).snd.prodMk a1)).prodMk continuous_snd.fst.snd
  have h2 : srcB 𝒜 h Φ m (kPar₀ X) 0 = kcen X 𝒜 h := by
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
    change Φ 0 (SecSp.cen 𝒜 h X.v₀ + (SecSp 𝒜 h).toBase m (mkM 𝒜 h m (0, 0))) = kerProj X 𝒜 h 0 (SecSp.cen 𝒜 h X.v₀)
    rw [show ((0, 0) : NPar X.B × secM 𝒜 h m) = 0 from rfl, map_zero, map_zero, add_zero, proj_cen C hΦ]
  exact h2 ▸ h1.tendsto (kPar₀ X, 0)

/-! ## 2. Points off the discs -/

variable (X) in
/-- The points which are in none of the closed discs. -/
def offDiscs : Set X.Srf.S := {y | ∀ x ∈ (endSystem δ X.hB).pts, y ∉ (X.𝓕.𝔅.chart x).symm '' closedBall 0 1}

variable (X) in
theorem isOpen_offDiscs : IsOpen (offDiscs X) := by
  have e : offDiscs X = ⋂ x ∈ (endSystem δ X.hB).pts, ((X.𝓕.𝔅.chart x).symm '' closedBall 0 1)ᶜ := by ext y; simp [offDiscs]
  rw [e]
  exact (endSystem δ X.hB).finite_pts.isOpen_biInter fun x hx => (isClosed_disc (X.𝓕.𝔅.isHolChart ((mem_pts_iff X.hB).1 hx)).2).isOpen_compl

theorem notMem_pts_of_off {y : X.Srf.S} (hy : y ∈ offDiscs X) : y ∉ (endSystem δ X.hB).pts := fun h1 => by
  have h2 := (X.𝓕.𝔅.isHolChart ((mem_pts_iff X.hB).1 h1)).1
  exact hy y h1 ⟨0, mem_closedBall_self zero_le_one, by rw [← h2.2.1, (X.𝓕.𝔅.chart y).left_inv h2.1]⟩

/-- Off the discs `χ = 0`. -/
theorem chi_off (Fc : FibreChange C) {y : X.Srf.S} (hy : y ∈ offDiscs X) : Fc.χ y = 0 := by
  refine Fc.cut.core y (notMem_pts_of_off hy) fun x hx hys => ?_
  by_contra h1
  push Not at h1
  refine hy x hx ⟨X.𝓕.𝔅.chart x y, mem_closedBall_zero_iff.2 (h1.trans ?_), (X.𝓕.𝔅.chart x).left_inv hys⟩
  rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos]

/-- Near the centre `F` is near the centre of the chart. -/
theorem tendsto_fwd (C : SecCoord X 𝒜 h) : Tendsto (fun p => C.fwd (inclK p)) (𝓝[kquad X 𝒜 h] (kcen X 𝒜 h)) (𝓝 X.center) := by
  have ht : Tendsto (fun p : (KSrc X 𝒜 h) 0 => (inclK p).1) (𝓝[kquad X 𝒜 h] (kcen X 𝒜 h)) (𝓝[srcQ 𝒜 h] (srcCen X.v₀ 𝒜 h)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with p hp; exact hp⟩
    have h1 := (continuous_fst.comp continuous_inclK).tendsto (kcen X 𝒜 h)
    have h2 : (Prod.fst ∘ inclK) (kcen X 𝒜 h) = srcCen X.v₀ 𝒜 h := congrArg Prod.fst (inclK_kcen C)
    rw [h2] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun p : (KSrc X 𝒜 h) 0 => (C.T.toG X.hβ C.M (inclK p).1, (inclK p).2)) (𝓝[kquad X 𝒜 h] (kcen X 𝒜 h)) (𝓝 (ctr X.v₀, (kcen X 𝒜 h).2)) :=
    ((C.T.tendsto_toG X.hβ C.M X.h₀).comp ht).prodMk_nhds ((continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds)
  exact h3

/-- Off the discs the condition `IsLow` holds, if the necks with `a ≠ 0` are long. -/
theorem isLow_off {y : X.Srf.S} (hy : y ∈ offDiscs X) {p : X.Sp 0} (hp : ∀ i, hatPar p.1 i ≠ 0 → 4 ≤ glLength (hatPar p.1 i)) : IsLow X p y := fun i b z e ha => by
  by_contra h1
  have h2 : 0 ≤ z.1 := by linarith [hp i ha]
  rw [neckPt, necks_φ] at e
  exact hy _ ((X.𝓕.𝔅.necks X.hB).mem (i, b)) (e ▸ polar_mem_image h2)

/-- A holomorphic coordinate `φ` with `φ(y) ≠ 0`. -/
theorem exists_chart_ne {Y : NodedSurface} (W : EndSystem Y) {y : Y.S} (hy : y ∉ W.pts) : ∃ (φ : OpenPartialHomeomorph Y.S ℂ) (c : Y.S), Y.IsHolChart φ c ∧ y ∈ φ.source ∧ φ y ≠ 0 := by
  rcases W.cov.cover y with ⟨j, h1, h2, -⟩ | ⟨x, h1, -⟩
  · exact ⟨_, _, W.cov.ann_hol j, h1, norm_pos_iff.1 ((Real.exp_pos _).trans_le h2)⟩
  · refine ⟨_, _, W.cov.neck_hol x, h1, fun h0 => hy ?_⟩
    have h2 := W.cov.neck_hol x
    have h3 := (W.cov.neck x).injOn h1 h2.1 (h0.trans h2.2.1.symm)
    exact h3 ▸ x.2

/-- The section after the retraction off the discs. -/
theorem tot_off (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) {m : ℕ} (b : KPar X) (x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) {y : X.Srf.S} (hy : y ∈ offDiscs X) :
    SecSp.tot C.D (kerIncl X 𝒜 h 0 (kfix C (srcB 𝒜 h Φ m b x)).1.2.2) y = EndBundle.sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m y (kMap 𝒜 h Φ m (x.1.1, x.2)).2 := by
  have hp := notMem_pts_of_off hy
  rw [tot_kfix_off _ (fun h1 => hp ((mem_pts_iff X.hB).2 (Or.inl h1))) fun q => hy _ (pairPt_mem_pts X q), SecSp.tot, C.D.fld_off 𝒜 _ fun e => hy _ ((mem_pts_iff X.hB).2 (Or.inl e.pt_mem)), zero_add, val_srcB C hΦ]

/-- **The value of the filled section on `∂_s` off the discs**, in one holomorphic coordinate. -/
theorem IsReadSection.value_off {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (m : ℕ) :
    ∃ T : (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ) → (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ), ContDiff ℝ ∞ T ∧
      ∀ᶠ q : KPar X × ((NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) in 𝓝 (kPar₀ X, 0), ∀ (φ : OpenPartialHomeomorph X.Srf.S ℂ) (c : X.Srf.S), X.Srf.IsHolChart φ c → ∀ z ∈ offDiscs X, z ∈ φ.source →
        evM 𝒜 h z (f (srcB 𝒜 h Φ m q.1 q.2)) (X.Srf.ds φ z) = crG C T Fc.χ φ (fun _ : PUnit.{1} × ℂ => (0 : ℝ × (Fin X.N → ℝ))) ((q.2.1.2, PUnit.unit), φ z,
          EndBundle.sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z (kMap 𝒜 h Φ m (q.2.1.1, q.2.2)).2, (X.Srf.d (fun z => EndBundle.sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z (kMap 𝒜 h Φ m (q.2.1.1, q.2.2)).2) z).comp (X.Srf.vec φ z)) := by
  obtain ⟨T, hT, hv⟩ := hf.value_solved
  refine ⟨T, hT, ?_⟩
  have hc2 : X.center.2 = 0 := (congrArg Prod.snd C.fwd_cen).symm
  have hi : ∀ᶠ v : X.VS in 𝓝 0, ∀ z, Injective (shiftJ X.Srf.j (X.strJ v) z) := by rw [← hc2]; exact (eventually_strJ D.toFormData X.center_mem).mono fun _ h1 => h1.2
  have hc : Continuous fun q : KPar X × ((NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) => q.2.1.2 := continuous_snd.fst.snd
  filter_upwards [(tendsto_srcB C hΦ m).eventually hv, (tendsto_srcB C hΦ m).eventually ((tendsto_fwd C).eventually (eventually_neckLength X 4)), (hc.tendsto (kPar₀ X, 0)).eventually hi] with q c1 c2 c3 φ c hφ z hz hzs
  have hzW := notMem_pts_of_off hz
  rw [c1 z hzW (isLow_off hz c2) _ (Or.inl (chi_off Fc hz))]
  refine crCo_ds_eq (C := C) hφ T Fc.χ hzs hzW (c3 z) (π := PUnit.unit) (differentiableAt_const _) (mdiff_sev (isMatched_mapBundle 𝒜 h) le_rfl (Nat.le_succ 2) m (kMap 𝒜 h Φ m (q.2.1.1, q.2.2)).2 hzW) ?_
  filter_upwards [(isOpen_offDiscs X).mem_nhds hz] with z' hz'
  exact congrArg (C.S.map X.B.a z') ((tot_off hΦ q.1 q.2 hz').trans (zero_add _).symm)

variable (C) in
/-- The value of `crG` for `Φ = 0`, as a function of the variables of `CoreLocalAt.of_chart_subst`. -/
def g₀off (T : (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ) → (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ)) (χ : X.Srf.S → Pr X.B → ℝ) (φ : OpenPartialHomeomorph X.Srf.S ℂ)
    (q : (PUnit.{1} × (NPar X.B × X.𝓕.DefPar)) × ℂ × (ℝ × (Fin X.N → ℝ)) × (ℂ →L[ℝ] ℝ × (Fin X.N → ℝ))) : ℝ × (Fin X.N → ℝ) := crG C T χ φ (fun _ : PUnit.{1} × ℂ => (0 : ℝ × (Fin X.N → ℝ))) ((q.1.2.2, PUnit.unit), q.2)

/-- It is smooth near every point off the discs. -/
theorem exists_smooth_off (Fc : FibreChange C) (D : X.CRData) {T : (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ) → (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ)} (hT : ContDiff ℝ ∞ T) {φ : OpenPartialHomeomorph X.Srf.S ℂ} {c : X.Srf.S} (hφ : X.Srf.IsHolChart φ c)
    {y : X.Srf.S} (hy : y ∈ offDiscs X) (hys : y ∈ φ.source) : ∃ (O : Set (PUnit.{1} × (NPar X.B × X.𝓕.DefPar))) (V : Set ℂ), IsOpen O ∧ (PUnit.unit, 0) ∈ O ∧ IsOpen V ∧ φ y ∈ V ∧ ContDiffOn ℝ ∞ (g₀off C T Fc.χ φ) (O ×ˢ V ×ˢ ball 0 1 ×ˢ univ) := by
  have hc2 : X.center.2 = 0 := (congrArg Prod.snd C.fwd_cen).symm
  have hr := eventually_rInv D.toFormData X.center_mem hφ hys
  rw [hc2, nhds_prod_eq, eventually_prod_iff] at hr
  obtain ⟨p₁, hp₁, p₂, hp₂, hr⟩ := hr
  obtain ⟨O₁, o1, o2, o3⟩ := _root_.mem_nhds_iff.1 hp₁
  have hV : {z | p₂ z ∧ z ∈ φ.target ∧ φ.symm z ∈ offDiscs X} ∈ 𝓝 (φ y) := by
    have t := φ.continuousAt_symm (φ.map_source hys)
    rw [ContinuousAt, φ.left_inv hys] at t
    filter_upwards [hp₂, φ.open_target.mem_nhds (φ.map_source hys), t.eventually ((isOpen_offDiscs X).mem_nhds hy)] with z a1 a2 a3 using ⟨a1, a2, a3⟩
  obtain ⟨V, v1, v2, v3⟩ := _root_.mem_nhds_iff.1 hV
  refine ⟨univ ×ˢ (univ ×ˢ O₁), V, isOpen_univ.prod (isOpen_univ.prod o2), ⟨mem_univ _, mem_univ _, o3⟩, v2, v3, fun q hq => ?_⟩
  obtain ⟨a1, a2, a3⟩ := v1 hq.2.1
  have hχ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, Pr X.B → ℝ) ∞ Fc.χ (φ.symm q.2.1) := (contMDiffAt_const (c := (0 : Pr X.B → ℝ))).congr_of_eventuallyEq (by
    filter_upwards [(isOpen_offDiscs X).mem_nhds a3] with z hz using chi_off Fc hz)
  have k1 := contDiffAt_crG (C := C) hφ hT (χ := Fc.χ) (Φ := fun _ : PUnit.{1} × ℂ => (0 : ℝ × (Fin X.N → ℝ))) (q := ((q.1.2.2, PUnit.unit), q.2)) a2 (notMem_pts_of_off a3) hχ (hr (o1 hq.1.2.2) a1) contDiffAt_const
  exact (ContDiffAt.comp (g := crG C T Fc.χ φ (fun _ : PUnit.{1} × ℂ => (0 : ℝ × (Fin X.N → ℝ)))) (f := fun q : (PUnit.{1} × (NPar X.B × X.𝓕.DefPar)) × ℂ × (ℝ × (Fin X.N → ℝ)) × (ℂ →L[ℝ] ℝ × (Fin X.N → ℝ)) => (((q.1.2.2, PUnit.unit), q.2) : (X.VS × PUnit.{1}) × ℂ × (ℝ × (Fin X.N → ℝ)) × (ℂ →L[ℝ] ℝ × (Fin X.N → ℝ)))) q k1
    ((contDiffAt_fst.snd.snd.prodMk contDiffAt_const).prodMk contDiffAt_snd)).contDiffWithinAt

variable (𝒜 h) in
/-- The linear map `((n, v), x) ↦ ((n', v), x')`, `(n', x') = kMap m (n, x)`. -/
def subL (Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)) (m : ℕ) : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m →L[ℝ] (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m :=
  let K := (kMap 𝒜 h Φ m).comp (((ContinuousLinearMap.fst ℝ (NPar X.B) X.𝓕.DefPar).comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _))
  (((ContinuousLinearMap.fst ℝ _ _).comp K).prod ((ContinuousLinearMap.snd ℝ (NPar X.B) X.𝓕.DefPar).comp (ContinuousLinearMap.fst ℝ _ _))).prod ((ContinuousLinearMap.snd ℝ _ _).comp K)

lemma subL_apply (m : ℕ) (x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) : subL 𝒜 h Φ m x = (((kMap 𝒜 h Φ m (x.1.1, x.2)).1, x.1.2), (kMap 𝒜 h Φ m (x.1.1, x.2)).2) := rfl

/-- **The estimate for the filled section off the discs.** Here `f'` is the filled section `f` on the level `m`, in the variables `(r, a)`, `((n, v), x)` of `srcB`. -/
theorem IsReadSection.coreLocalAt_off {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) {m : ℕ}
    {f' : KPar X → (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m → ((mapBundle 𝒜 h).sp 2 le_rfl) m} (hf' : ∃ ε > 0, ∀ᶠ b in 𝓝 (kPar₀ X), ∀ x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m, ‖x‖ < ε → ∀ z, (mapBundle 𝒜 h).ev le_rfl m z (f' b x) = evM 𝒜 h z (f (srcB 𝒜 h Φ m b x)))
    {y : X.Srf.S} (hy : y ∈ offDiscs X) : CoreLocalAt (mapBundle 𝒜 h) le_rfl m (kPar₀ X) f' y := by
  have hyW := notMem_pts_of_off hy
  obtain ⟨φ, c, hφ, hys, h0⟩ := exists_chart_ne (endSystem δ X.hB) hyW
  obtain ⟨T, hT, hv⟩ := hf.value_off hΦ m
  obtain ⟨O, V, o1, o2, v1, v2, hG⟩ := exists_smooth_off (C := C) Fc D hT hφ hy hys
  rw [nhds_prod_eq, eventually_prod_iff] at hv
  obtain ⟨pa, ha, pb, hb, hab⟩ := hv
  obtain ⟨ε₁, hε₁, hb'⟩ := Metric.eventually_nhds_iff.1 hb
  obtain ⟨ε₂, hε₂, hf₂⟩ := hf'
  have hs : Contracts (fun (_ : KPar X) x => subL 𝒜 h Φ m x) (fun _ => subL 𝒜 h Φ m) (kPar₀ X) := fun η hη => ⟨1, one_pos, Eventually.of_forall fun _ k k' _ _ => by
    rw [← map_sub, sub_self, norm_zero]; positivity⟩
  have hs0 : Tendsto (fun _ : KPar X => subL 𝒜 h Φ m 0) (𝓝 (kPar₀ X)) (𝓝 0) := by rw [map_zero]; exact tendsto_const_nhds
  refine CoreLocalAt.of_chart_subst (θ := fun _ : KPar X => PUnit.unit.{1}) continuousAt_const hyW hφ hys h0 o1 o2 one_pos v1 v2 hG hs hs0 ((isOpen_offDiscs X).inter φ.open_source) ⟨hy, hys⟩ ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  filter_upwards [ha, hf₂] with b b1 b2 x hx z hz hzW
  rw [b2 x (hx.trans_le (min_le_right _ _))]
  exact hab b1 (hb' (by rw [dist_zero_right]; exact hx.trans_le (min_le_left _ _))) φ c hφ z hz.1 hz.2

end SFT.Filler
