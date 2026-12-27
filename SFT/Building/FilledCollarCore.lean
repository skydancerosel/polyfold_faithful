import SFT.Building.FilledCollarPoint

/-!
# The estimate for the filled section on the core, in the variables with shears

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4.

* `ValueAt φ y`: near `y` the values of the filled section in the variables `varN` are a smooth function of the parameters, the coefficients of the mean values, the point, the section and its derivative. **`valueAt_off`**, **`valueAt_disc`**: this holds off the discs and on the
  discs, the centres not included.
* `ShearFree`: the points where the shears of the necks change nothing. **`coreLocalAt_filN_free`**: the estimate near such points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}
  {𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))}
  (M : ∀ j, NeckMaps (mapBundle 𝒜 h).isMatched_free ((pairSystem (h := h) 𝒯).𝒯 j) (ℓ := 2) le_rfl ((pairSystem (h := h) 𝒯).h0 j) ((pairSystem (h := h) 𝒯).hmono j)) {χ : Pr X.B → ℝ → ℝ} (hχ : ∀ j, IsNeckProfile ((pairSystem (h := h) 𝒯).𝒯 j).s₀ (χ j)) (x₀ : ∀ m, secF 𝒜 h m)
  {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)}

/-! ## 1. The values near a point -/

/-- The parameters of the value formula. -/
abbrev PC (X : ChartData δ) (κ : Type) : Type := (NPar X.B × X.𝓕.DefPar) × (κ → ℝ)

/-- The parameters `(r, a)`. -/
abbrev PL (X : ChartData δ) : Type := (Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)

variable (𝒜 h Φ) in
/-- The projected section, in the coordinate `φ`. -/
def rdS (m : ℕ) (φ : OpenPartialHomeomorph X.Srf.S ℂ) (x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) (ζ : ℂ) : ℝ × (Fin X.N → ℝ) := sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m (φ.symm ζ) (kMap 𝒜 h Φ m (x.1.1, x.2)).2

variable (Φ) in
/-- **The value formula near the point `y`**, in the coordinate `φ`. -/
def ValueAt (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (m : ℕ) (χ : Pr X.B → ℝ → ℝ) (φ : OpenPartialHomeomorph X.Srf.S ℂ) (y : X.Srf.S) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (Λ : ↥(pvQ X) → CV X 𝒜 h × secF 𝒜 h m → κ → ℝ) (G₀ : (PL X × PC X κ) × ℂ × (ℝ × (Fin X.N → ℝ)) × (ℂ →L[ℝ] ℝ × (Fin X.N → ℝ)) → ℝ × (Fin X.N → ℝ)) (O : Set (PL X × PC X κ)) (V : Set ℂ),
    Contracts Λ (fun _ => 0) (pv₀ X) ∧ Tendsto (fun b => Λ b 0) (𝓝 (pv₀ X)) (𝓝 0) ∧ IsOpen O ∧ ((kPar₀ X).1, 0) ∈ O ∧ IsOpen V ∧ φ y ∈ V ∧ V ⊆ φ.target ∩ φ.symm ⁻¹' (endSystem δ X.hB).ptsᶜ ∧ ContDiffOn ℝ ∞ G₀ (O ×ˢ V ×ˢ ball 0 1 ×ˢ univ) ∧
    ∃ ε > 0, ∀ᶠ b in 𝓝 (pv₀ X), ∀ x : CV X 𝒜 h × secF 𝒜 h m, ‖x‖ < ε → ∀ ζ ∈ V, (mapBundle 𝒜 h).ev le_rfl m (φ.symm ζ) (filM Φ f m (kPV b) (varN M χ x₀ m b x)) (X.Srf.ds φ (φ.symm ζ)) =
      G₀ (((kPV b).1, (((varN M χ x₀ m b x).1.1, (varN M χ x₀ m b x).1.2), Λ b x)), ζ, rdS 𝒜 h Φ m φ (varN M χ x₀ m b x) ζ, fderiv ℝ (rdS 𝒜 h Φ m φ (varN M χ x₀ m b x)) ζ)

/-- From a neighbourhood of `y` to a neighbourhood of `φ(y)`. -/
lemma chart_nhds {φ : OpenPartialHomeomorph X.Srf.S ℂ} {y : X.Srf.S} (hys : y ∈ φ.source) (hy : y ∉ (endSystem δ X.hB).pts) {U : Set X.Srf.S} (hU : IsOpen U) (hyU : y ∈ U) {V : Set ℂ} (hV : IsOpen V) (hyV : φ y ∈ V) :
    ∃ V' : Set ℂ, IsOpen V' ∧ φ y ∈ V' ∧ V' ⊆ V ∧ V' ⊆ φ.target ∩ φ.symm ⁻¹' (endSystem δ X.hB).ptsᶜ ∧ V' ⊆ φ.symm ⁻¹' U := by
  have h1 : IsOpen (φ.target ∩ φ.symm ⁻¹' (U ∩ (endSystem δ X.hB).ptsᶜ)) := φ.symm.isOpen_inter_preimage (hU.inter (endSystem δ X.hB).finite_pts.isClosed.isOpen_compl)
  refine ⟨_, hV.inter h1, ⟨hyV, φ.map_source hys, ?_⟩, inter_subset_left, fun ζ hζ => ⟨hζ.2.1, hζ.2.2.2⟩, fun ζ hζ => hζ.2.2.1⟩
  change φ.symm (φ y) ∈ U ∩ (endSystem δ X.hB).ptsᶜ
  rw [φ.left_inv hys]; exact ⟨hyU, hy⟩

/-- The derivative of the section in the coordinate. -/
lemma fderiv_rdS {φ : OpenPartialHomeomorph X.Srf.S ℂ} {c : X.Srf.S} (hφ : X.Srf.IsHolChart φ c) (m : ℕ) (x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) {ζ : ℂ} (hζ : ζ ∈ φ.target ∩ φ.symm ⁻¹' (endSystem δ X.hB).ptsᶜ) :
    fderiv ℝ (rdS 𝒜 h Φ m φ x) ζ = (X.Srf.d (fun z => sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z (kMap 𝒜 h Φ m (x.1.1, x.2)).2) (φ.symm ζ)).comp (X.Srf.vec φ (φ.symm ζ)) := by
  have h1 := hφ.d_vec (φ.map_target hζ.1) (mdiff_sev (hB := isMatched_mapBundle 𝒜 h) (ℓ := 2) le_rfl (Nat.le_succ 2) m (kMap 𝒜 h Φ m (x.1.1, x.2)).2 hζ.2)
  rw [φ.right_inv hζ.1] at h1
  exact h1.fderiv

include hχ in
/-- **The value formula off the discs.** -/
theorem valueAt_off {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k)
    (m : ℕ) {φ : OpenPartialHomeomorph X.Srf.S ℂ} {c : X.Srf.S} (hφ : X.Srf.IsHolChart φ c) {y : X.Srf.S} (hy : y ∈ offDiscs X) (hys : y ∈ φ.source) : ValueAt M x₀ Φ f m χ φ y := by
  obtain ⟨T, hT, hv⟩ := hf.value_off hΦ m
  obtain ⟨O, V, o1, o2, v1, v2, hG⟩ := exists_smooth_off (C := C) Fc D hT hφ hy hys
  obtain ⟨V', w1, w2, w3, w4, w5⟩ := chart_nhds hys (notMem_pts_of_off hy) (isOpen_offDiscs X) hy v1 v2
  have hc : ContDiff ℝ ∞ fun q : (PL X × PC X Empty) × ℂ × (ℝ × (Fin X.N → ℝ)) × (ℂ →L[ℝ] ℝ × (Fin X.N → ℝ)) => (((PUnit.unit.{1}, q.1.2.1), q.2) : (PUnit.{1} × (NPar X.B × X.𝓕.DefPar)) × ℂ × (ℝ × (Fin X.N → ℝ)) × (ℂ →L[ℝ] ℝ × (Fin X.N → ℝ))) := by fun_prop
  refine ⟨Empty, inferInstance, fun _ _ => 0, fun q => g₀off C T Fc.χ φ ((PUnit.unit.{1}, q.1.2.1), q.2), (fun p : PL X × PC X Empty => ((PUnit.unit.{1}, p.2.1) : PUnit.{1} × (NPar X.B × X.𝓕.DefPar))) ⁻¹' O, V',
    fun ε hε => ⟨1, one_pos, Eventually.of_forall fun _ k k' _ _ => by rw [sub_self, zero_apply, sub_zero, norm_zero]; positivity⟩, tendsto_const_nhds, o1.preimage (by fun_prop), o2, w1, w2, w4,
    hG.comp hc.contDiffOn fun q hq => ⟨hq.1, w3 hq.2.1, hq.2.2.1, mem_univ _⟩, ?_⟩
  obtain ⟨ε₂, hε₂, h2⟩ := eventually_filM hf hΦ m
  obtain ⟨ε, hε, h1⟩ := exists_ball_of_eventually (((tendsto_varN M hχ x₀ m).eventually hv).and ((tendsto_varN M hχ x₀ m).eventually (eventually_of_exists_ball (p := fun q : KPar X × ((NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) => ∀ z, (mapBundle 𝒜 h).ev le_rfl m z (filM Φ f m q.1 q.2) = evM 𝒜 h z (f (srcB 𝒜 h Φ m q.1 q.2))) ⟨ε₂, hε₂, h2⟩)))
  refine ⟨ε, hε, h1.mono fun b hb x hx ζ hζ => ?_⟩
  obtain ⟨a1, a2⟩ := hb x hx
  rw [fderiv_rdS hφ m _ (w4 hζ)]
  refine (congrArg (fun T : E2 →L[ℝ] ℝ × (Fin X.N → ℝ) => T _) (a2 (φ.symm ζ))).trans ?_
  have h3 := a1 φ c hφ (φ.symm ζ) (w5 hζ) (φ.map_target (w4 hζ).1)
  rw [φ.right_inv (w4 hζ).1] at h3
  exact h3

include hχ in
/-- **The value formula on the discs**, the centres not included. -/
theorem valueAt_disc {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂) (hM : ∀ j, Matched C j (𝒯 j)) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k)
    (hp : ∀ ξ, SecSp.par (kerIncl X 𝒜 h 0 (Φ 0 ξ)) = SecSp.par ξ) (hv : ∀ ξ (j : Pr X.B) b (p : ℝ × ℝ), 2 ≤ p.1 → SecSp.val (kerIncl X 𝒜 h 0 (Φ 0 ξ)) (polP X j b p) = SecSp.val ξ (polP X j b p)) (m : ℕ)
    {q₀ : X.Srf.S} (hq : q₀ ∈ (endSystem δ X.hB).pts) {p₀ : ℝ × ℝ} (hp₀ : 0 ≤ p₀.1) : ValueAt M x₀ Φ f m χ (X.𝓕.𝔅.chart q₀) (X.Srf.polar (X.𝓕.𝔅.chart q₀) p₀) := by
  obtain ⟨κ, hκ, Λ, B, hB, hc, h0, hΛ⟩ := exists_isMean_varN C M hχ x₀ hM hΦ hp hv m q₀
  obtain ⟨G₀, O, V, U, o1, o2, v1, v2, u1, u2, hG, hv'⟩ := hf.value_disc hΦ m hq hp₀ hB
  have hd := X.𝓕.𝔅.isDisk X.hB hq
  have hyW : X.Srf.polar (X.𝓕.𝔅.chart q₀) p₀ ∉ (endSystem δ X.hB).pts := hd.polar_notMem hp₀
  obtain ⟨V', w1, w2, w3, w4, w5⟩ := chart_nhds (hd.polar_mem hp₀) hyW u1 u2 v1 v2
  obtain ⟨ε, hε, h1⟩ := exists_ball_of_eventually ((tendsto_varN M hχ x₀ m).eventually (eventually_of_exists_ball (p := fun q : KPar X × ((NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) => ∀ l, IsMean C Φ m q₀ B q.1 q.2 l → ∀ z ∈ U,
        (mapBundle 𝒜 h).ev le_rfl m z (filM Φ f m q.1 q.2) (X.Srf.ds (X.𝓕.𝔅.chart q₀) z) = G₀ ((q.1.1, (((kMap 𝒜 h Φ m (q.2.1.1, q.2.2)).1, q.2.1.2), l)), X.𝓕.𝔅.chart q₀ z,
          EndBundle.sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z (kMap 𝒜 h Φ m (q.2.1.1, q.2.2)).2, (X.Srf.d (fun z => EndBundle.sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z (kMap 𝒜 h Φ m (q.2.1.1, q.2.2)).2) z).comp (X.Srf.vec (X.𝓕.𝔅.chart q₀) z))) hv'))
  refine ⟨κ, hκ, Λ, G₀, O, V', hc, h0, o1, o2 0, w1, w2, w4, hG.mono fun q hq => ⟨hq.1, w3 hq.2.1, hq.2.2⟩, ε, hε, h1.mono fun b hb x hx ζ hζ => ?_⟩
  rw [fderiv_rdS hd.hol m _ (w4 hζ)]
  have h3 := hb x hx (Λ b x) (hΛ b x) ((X.𝓕.𝔅.chart q₀).symm ζ) (w5 hζ)
  rw [(X.𝓕.𝔅.chart q₀).right_inv (w4 hζ).1, kMap_par hp] at h3
  exact h3

/-! ## 2. The points where the shears change nothing -/

variable (𝒯) in
/-- The points `s ≥ s₀ + 2` of the second half of the neck `i`. -/
def collarSet (i : IfacePair X.B) : Set X.Srf.S := ((pairEnds X (.inl i)).φ false).symm '' closedBall 0 (Real.exp (-2 * Real.pi * (((pairSystem (h := h) 𝒯).𝒯 (.inl i)).s₀ + 2)))

variable (𝒯) in
/-- **The points where the shears change nothing.** -/
def shearFree : Set X.Srf.S := (endSystem δ X.hB).ptsᶜ ∩ ⋂ i, (collarSet (h := h) 𝒯 i)ᶜ

variable (𝒯) in
lemma isOpen_shearFree : IsOpen (shearFree (h := h) 𝒯) := by
  refine (endSystem δ X.hB).finite_pts.isClosed.isOpen_compl.inter (isOpen_iInter_of_finite fun i => IsClosed.isOpen_compl (self := ?_))
  have hd := (pairEnds X (.inl i)).disk false
  refine IsCompact.isClosed ((isCompact_closedBall _ _).image_of_continuousOn (((pairEnds X (.inl i)).φ false).continuousOn_symm.mono ((closedBall_subset_closedBall ?_).trans hd.target)))
  rw [Real.exp_le_one_iff]
  have := ((pairSystem (h := h) 𝒯).𝒯 (.inl i)).one_le
  nlinarith [Real.pi_pos]

include hχ in
/-- The shear moves no polar coordinates of a point of `shearFree`. -/
lemma shPt_free {z : X.Srf.S} (hz : z ∈ shearFree (h := h) 𝒯) (c : CV X 𝒜 h) (r : ℝ) (j : Pr X.B) (b : Bool) {p : ℝ × ℝ} (e : z = X.Srf.polar ((pairEnds X j).φ b) p) : _root_.SFT.shPt (χ j) (r * thB c j) b p = p := by
  cases j with
  | inr e' =>
    have h1 : thB c (.inr e') = 0 := rfl
    rw [h1, mul_zero]
    cases b
    · exact Prod.ext rfl (by simp [_root_.SFT.shPt])
    · rfl
  | inl i =>
    cases b
    · refine _root_.SFT.shPt_of_zero _ _ ((hχ (.inl i)).zero _ ?_)
      by_contra h1
      refine mem_iInter.1 hz.2 i ⟨expPolar p, ?_, e.symm⟩
      rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_exp]
      nlinarith [Real.pi_pos]
    · rfl

include hχ in
/-- The change of the sections by the shears is `0` on `shearFree`. -/
lemma sev_dSh_free (m : ℕ) (c : CV X 𝒜 h) (x : secF 𝒜 h m) {z : X.Srf.S} (hz : z ∈ shearFree (h := h) 𝒯) : sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m z (dSh M χ x₀ m c x) = 0 := by
  by_cases hO : ∀ j, (pairEnds X j).Off z
  · exact sev_dSh_off M χ x₀ m c x hz.1 hO
  · obtain ⟨j, hj⟩ := not_forall.1 hO
    obtain ⟨b, p, hp, e⟩ := ((pairEnds X j).cases_pt z).resolve_left hj
    have h1 := shPt_free hχ hz c 1 j b e
    rw [one_mul] at h1
    rw [sev_dSh, sub_eq_zero, e]
    refine ((pairSystem (h := h) 𝒯).sev_secShear M hχ (thB c) (x + x₀ m) j b hp).trans ?_
    rw [h1, sub_self, map_zero, smul_zero, add_zero]
    rfl

include hχ in
/-- The shears of the forms change nothing on `shearFree`. -/
lemma ev_formShear_free (m : ℕ) (c : CV X 𝒜 h) (w : ((mapBundle 𝒜 h.free).sp 2 le_rfl) m) {z : X.Srf.S} (hz : z ∈ shearFree (h := h) 𝒯) :
    (mapBundle 𝒜 h.free).ev le_rfl m z ((pairSystem (h := h) 𝒯).formShear M χ (-thB c) m w) = (mapBundle 𝒜 h.free).ev le_rfl m z w := by
  have hzW : z ∉ (endSystem δ X.hB).free.pts := by rw [EndSystem.free_pts]; exact hz.1
  by_cases hO : ∀ j, (pairEnds X j).Off z
  · exact (pairSystem (h := h) 𝒯).ev_formShear_off M (-thB c) w hzW hO
  · obtain ⟨j, hj⟩ := not_forall.1 hO
    obtain ⟨b, p, hp, e⟩ := ((pairEnds X j).cases_pt z).resolve_left hj
    have h1 := shPt_free hχ hz c (-1) j b e
    rw [neg_one_mul] at h1
    have h2 := (pairSystem (h := h) 𝒯).ev_formShear M hχ (-thB c) w j b hp
    have h3 : (-thB c) j = -thB c j := rfl
    rw [h3, h1, sub_self, map_zero, smul_zero, add_zero] at h2
    have hd := (pairEnds X j).disk b
    have h4 := fun w' : ((mapBundle 𝒜 h.free).sp 2 le_rfl) m => EndBundle.antiForm_eq (B := mapBundle 𝒜 h.free) ((mapBundle 𝒜 h.free).ev_mem_forms w').1 (hd.polar_notMem hp.le) hd.hol (hd.polar_mem hp.le) (by rw [show (pairEnds X j).φ b (X.Srf.polar ((pairEnds X j).φ b) p) = expPolar p from ((pairEnds X j).φ b).right_inv (hd.expPolar_mem hp.le)]; exact expPolar_ne p)
    subst e
    rw [← h4, ← h4 w]
    exact congrArg _ h2

/-! ## 3. The estimate near such a point -/

lemma contracts_prodMk {G V W W' : Type} [TopologicalSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] {b₀ : G} {f : G → V → W} {g : G → V → W'} {T : V →L[ℝ] W} {T' : V →L[ℝ] W'}
    (hf : Contracts f (fun _ => T) b₀) (hg : Contracts g (fun _ => T') b₀) : Contracts (fun b x => (f b x, g b x)) (fun _ => T.prod T') b₀ := fun ε hε => by
  obtain ⟨r, hr, h1⟩ := hf ε hε
  obtain ⟨r', hr', h2⟩ := hg ε hε
  refine ⟨min r r', lt_min hr hr', ?_⟩
  filter_upwards [h1, h2] with b k1 k2 x x' hx hx'
  exact max_le (k1 x x' (hx.trans_le (min_le_left _ _)) (hx'.trans_le (min_le_left _ _))) (k2 x x' (hx.trans_le (min_le_right _ _)) (hx'.trans_le (min_le_right _ _)))

variable (𝒜 h Φ) in
/-- The projected section without shears, split into the values at the nodes and the free section, together with the parameters `(n, v)`. -/
def spL (m : ℕ) : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m →L[ℝ] (NPar X.B × X.𝓕.DefPar) × ((mapBundle 𝒜 h).nodVal × secF 𝒜 h m) :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2)) m).symm : secM 𝒜 h m →L[ℝ] (mapBundle 𝒜 h).nodVal × secF 𝒜 h m).comp
    ((ContinuousLinearMap.snd ℝ (NPar X.B) (secM 𝒜 h m)).comp ((kMap 𝒜 h Φ m).comp (((ContinuousLinearMap.fst ℝ (NPar X.B) X.𝓕.DefPar).comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)))))

lemma sev_spL (m : ℕ) (x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) (z : X.Srf.S) : sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z (kMap 𝒜 h Φ m (x.1.1, x.2)).2 =
    sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m z (spL 𝒜 h Φ m x).2.2 + (mapBundle 𝒜 h).nodField (spL 𝒜 h Φ m x).2.1 z := by
  have h1 : splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m ((spL 𝒜 h Φ m x).2.1, (spL 𝒜 h Φ m x).2.2) = (kMap 𝒜 h Φ m (x.1.1, x.2)).2 := ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2)) m).apply_symm_apply _
  rw [← h1, splitNodes_sev]

/-- The section in the variables with shears is the one without shears and the change by the shears. -/
lemma sev_kMap_varN (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (m : ℕ) (b : ↥(pvQ X)) (x : CV X 𝒜 h × secF 𝒜 h m) (z : X.Srf.S) :
    sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z (kMap 𝒜 h Φ m ((varN M χ x₀ m b x).1.1, (varN M χ x₀ m b x).2)).2 =
      sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z (kMap 𝒜 h Φ m ((linN 𝒜 h m b x).1.1, (linN 𝒜 h m b x).2)).2 + sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) m z (dSh M χ x₀ m x.1 x.2) := by
  rw [kMap_varN M χ x₀ hΦ m b x, ← sev_dShM M χ x₀ m x.1 x.2 z]
  exact map_add (sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z) _ _

lemma ev_formsFree_symm (m : ℕ) (w : ((mapBundle 𝒜 h).sp 2 le_rfl) m) (z : X.Srf.S) : (mapBundle 𝒜 h.free).ev le_rfl m z (((mapBundle 𝒜 h).formsFree le_rfl m).symm w) = (mapBundle 𝒜 h).ev le_rfl m z w :=
  ((mapBundle 𝒜 h).formsFree_ev le_rfl m (((mapBundle 𝒜 h).formsFree le_rfl m).symm w) z).symm.trans (congrArg _ (((mapBundle 𝒜 h).formsFree le_rfl m).apply_symm_apply w))

set_option maxHeartbeats 1000000 in
include hχ in
/-- **The estimate for the filled section near the points where the shears change nothing.** -/
theorem coreLocalAt_filN_free {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (m : ℕ) {φ : OpenPartialHomeomorph X.Srf.S ℂ} {c : X.Srf.S} (hφ : X.Srf.IsHolChart φ c) {y : X.Srf.S} (hys : y ∈ φ.source) (h0 : φ y ≠ 0)
    (hva : ValueAt M x₀ Φ f m χ φ y) (hy : y ∈ shearFree (h := h) 𝒯) : CoreLocalAt (mapBundle 𝒜 h.free) le_rfl m (pv₀ X) (fun b (x : CV X 𝒜 h × secF 𝒜 h m) => filN M χ x₀ Φ f m b x) y := by
  obtain ⟨κ, hκ, Λ, G₀, O, V, hc, hc0, o1, o2, v1, v2, v3, hG, ε, hε, hv⟩ := hva
  let S : ShiftData (PC X κ × (mapBundle 𝒜 h).nodVal) (ℝ × (Fin X.N → ℝ)) (φ y) :=
    { ψ := fun q => q.2
      ψ' := fun q => q.2
      A := fun _ => ContinuousLinearMap.id ℝ _
      a := fun q => (mapBundle 𝒜 h).nodField q.1.2 (φ.symm q.2)
      L := fun _ => ContinuousLinearMap.id ℝ _
      N := univ ×ˢ V
      isOpen := isOpen_univ.prod v1
      mem := ⟨mem_univ _, v2⟩
      smooth_ψ := contDiffOn_snd
      smooth_ψ' := contDiffOn_snd
      smooth_A := contDiffOn_const
      smooth_a := (contDiffOn_nodField (B := mapBundle 𝒜 h) hφ).comp (f := fun q : (PC X κ × (mapBundle 𝒜 h).nodVal) × ℂ => (q.1.2, q.2)) (contDiff_fst.snd.prodMk contDiff_snd).contDiffOn fun q hq => ⟨mem_univ _, v3 hq.2⟩
      smooth_L := contDiffOn_const
      ψ_zero := rfl
      a_zero := congrFun (map_zero (mapBundle 𝒜 h).nodField) _ }
  let T := spL 𝒜 h Φ m
  let U₁ : ((NPar X.B × X.𝓕.DefPar) × ((mapBundle 𝒜 h).nodVal × secF 𝒜 h m)) × (κ → ℝ) →L[ℝ] (PC X κ × (mapBundle 𝒜 h).nodVal) × secF 𝒜 h m :=
    ((((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)).prod ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))
  have hs := (contracts_prodMk (contracts_linN m T) hc).comp U₁ (ContinuousLinearMap.id ℝ _)
  have hs0 : Tendsto (fun b : ↥(pvQ X) => U₁ (T (linN 𝒜 h m b 0), Λ b 0)) (𝓝 (pv₀ X)) (𝓝 0) := by
    have h1 := (T.continuous.tendsto 0).comp (tendsto_linN (𝒜 := 𝒜) (h := h) m)
    rw [map_zero] at h1
    have h2 := (U₁.continuous.tendsto 0).comp (h1.prodMk_nhds hc0)
    rw [map_zero] at h2; exact h2
  refine CoreLocalAt.of_shift (hB := (mapBundle 𝒜 h).isMatched_free) (θ := fun b => (kPV b).1) (O := (fun p : PL X × (PC X κ × (mapBundle 𝒜 h).nodVal) => (p.1, p.2.1)) ⁻¹' O) (V := V) (r := 1)
    (G₀ := fun q => G₀ ((q.1.1, q.1.2.1), q.2)) (s := fun b x => U₁ (T (linN 𝒜 h m b x), Λ b x)) (U := shearFree (h := h) 𝒯) (continuous_subtype_val.comp continuous_kPV).continuousAt (by rw [EndSystem.free_pts]; exact hy.1) hφ hys h0 S (o1.preimage (by fun_prop)) o2 one_pos v1 v2
    (hG.comp (f := fun q : (PL X × (PC X κ × (mapBundle 𝒜 h).nodVal)) × ℂ × (ℝ × (Fin X.N → ℝ)) × (ℂ →L[ℝ] ℝ × (Fin X.N → ℝ)) => ((q.1.1, q.1.2.1), q.2)) (by fun_prop) fun q hq => ⟨hq.1, hq.2⟩) hs hs0 (isOpen_shearFree 𝒯) hy ⟨ε, hε, ?_⟩
  filter_upwards [hv] with b b1 x hx z hz hzW hzs n1 _ _
  refine ⟨rfl, rdS 𝒜 h Φ m φ (varN M χ x₀ m b x), ?_, ?_⟩
  · have h1 : IsOpen (V ∩ φ.target ∩ φ.symm ⁻¹' (shearFree (h := h) 𝒯)) := by
      rw [inter_assoc]; exact v1.inter (φ.symm.isOpen_inter_preimage (isOpen_shearFree 𝒯))
    filter_upwards [h1.mem_nhds ⟨⟨n1.2, φ.map_source hzs⟩, (show φ.symm (φ z) ∈ _ from (φ.left_inv hzs).symm ▸ hz)⟩] with ζ' hζ'
    refine (sev_kMap_varN M x₀ hΦ m b x _).trans ?_
    rw [sev_dSh_free M hχ x₀ m x.1 x.2 hζ'.2, add_zero, sev_spL]
    rfl
  · refine (congrArg (fun T : E2 →L[ℝ] ℝ × (Fin X.N → ℝ) => T _) ((ev_formShear_free M hχ m x.1 _ hz).trans (ev_formsFree_symm m _ z))).trans ?_
    have h2 := b1 x hx (φ z) n1.2
    rw [φ.left_inv hzs] at h2
    exact h2

end SFT.Filler
