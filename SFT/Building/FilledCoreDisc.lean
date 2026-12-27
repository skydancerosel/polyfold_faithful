import SFT.Building.FilledCoreDiscField
import SFT.Building.FilledCoreLevel

/-!
# The value of the filled section on the discs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

* **`IsReadSection.value_disc`**: near a point `y₀ ≠ x₀` of the closed disc at a point `x₀` of `pts` the value of the filled section on `∂_s` is `G₀(b, ((n', v), λ), w, x'(z), D x'(z))`, for one smooth map `G₀`; here `(n', x') = kMap m (n, x)`, `w` is the coordinate of `z`, and `λ` are the coefficients of the mean values over the middle loop of the neck. They are separate variables.
* **`IsReadSection.coreLocalAt_filM_disc`**: the estimate for the filled section near these points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap Contracts)
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-- **The cut-off `χ` on a disc**, for `s < 0` also. -/
theorem eventually_chi (Fc : FibreChange C) {x₀ : X.Srf.S} (hx : x₀ ∈ (endSystem δ X.hB).pts) {p₀ : ℝ × ℝ} (hp : 0 ≤ p₀.1) :
    ∀ᶠ y in 𝓝 (X.Srf.polar (X.𝓕.𝔅.chart x₀) p₀), Fc.χ y = Real.smoothTransition ((tauP p₀ (X.𝓕.𝔅.chart x₀ y)).1 - Fc.s₀) • pairInd X x₀ := by
  obtain ⟨e1, hs, hev⟩ := eventually_disc hx hp
  filter_upwards [hev] with y hy
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hy
  rcases lt_or_ge (tauP p₀ (X.𝓕.𝔅.chart x₀ y)).1 0 with h7 | h7
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith [Fc.one_le]), zero_smul]
    refine chi_off Fc fun x hx' h8 => ?_
    by_cases h' : x = x₀
    · rw [h'] at h8; exact h6 h7 h8
    · exact h5 x hx' h' h8
  · exact (congrArg Fc.χ h3).trans (Fc.cut.disc x₀ hx _ h7)

/-- `χ` is smooth near the points of a disc. -/
theorem eventually_smooth_chi (Fc : FibreChange C) {x₀ : X.Srf.S} (hx : x₀ ∈ (endSystem δ X.hB).pts) {p₀ : ℝ × ℝ} (hp : 0 ≤ p₀.1) :
    ∀ᶠ y in 𝓝 (X.Srf.polar (X.𝓕.𝔅.chart x₀) p₀), ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, Pr X.B → ℝ) ∞ Fc.χ y := by
  obtain ⟨e1, hs, hev⟩ := eventually_disc hx hp
  have hh := (X.𝓕.𝔅.isHolChart ((mem_pts_iff X.hB).1 hx)).1
  have hc : ContinuousAt (X.𝓕.𝔅.chart x₀) (X.Srf.polar (X.𝓕.𝔅.chart x₀) p₀) := (X.𝓕.𝔅.chart x₀).continuousAt hs
  have h1 := (e1 ▸ hc.tendsto).eventually (contDiffAt_tauP p₀)
  filter_upwards [(eventually_chi Fc hx hp).eventually_nhds, h1, (X.𝓕.𝔅.chart x₀).open_source.mem_nhds hs] with y h2 h3 h4
  refine ContMDiffAt.congr_of_eventuallyEq ?_ h2
  have h5 : ContDiffAt ℝ ∞ (fun w : ℂ => Real.smoothTransition ((tauP p₀ w).1 - Fc.s₀) • pairInd X x₀) (X.𝓕.𝔅.chart x₀ y) :=
    (Real.smoothTransition.contDiff.contDiffAt.comp _ (h3.fst.sub contDiffAt_const)).smul contDiffAt_const
  exact ContMDiffAt.comp (g := fun w : ℂ => Real.smoothTransition ((tauP p₀ w).1 - Fc.s₀) • pairInd X x₀) y (contMDiffAt_iff_contDiffAt.2 h5) (hh.smooth _ h4)

variable {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)}

set_option maxHeartbeats 1000000 in
/-- **The value of the filled section on `∂_s` near a point of a disc.** The coefficients `λ` of the mean values are separate variables; at a free puncture they do not occur. -/
theorem IsReadSection.value_disc {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (m : ℕ)
    {x₀ : X.Srf.S} (hx : x₀ ∈ (endSystem δ X.hB).pts) {p₀ : ℝ × ℝ} (hp : 0 ≤ p₀.1) {κ : Type} [Fintype κ] {B : κ → (((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × NPar X.B) × ℝ → Tgt (finrank ℝ E)} (hB : ∀ k, ContDiff ℝ ∞ (B k)) :
    ∃ (G₀ : (((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × ((NPar X.B × X.𝓕.DefPar) × (κ → ℝ))) × ℂ × (ℝ × (Fin X.N → ℝ)) × (ℂ →L[ℝ] ℝ × (Fin X.N → ℝ)) → ℝ × (Fin X.N → ℝ))
      (O : Set (((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × ((NPar X.B × X.𝓕.DefPar) × (κ → ℝ)))) (V : Set ℂ) (U : Set X.Srf.S),
      IsOpen O ∧ (∀ l, ((kPar₀ X).1, (0, l)) ∈ O) ∧ IsOpen V ∧ X.𝓕.𝔅.chart x₀ (X.Srf.polar (X.𝓕.𝔅.chart x₀) p₀) ∈ V ∧ IsOpen U ∧ X.Srf.polar (X.𝓕.𝔅.chart x₀) p₀ ∈ U ∧ ContDiffOn ℝ ∞ G₀ (O ×ˢ V ×ˢ ball 0 1 ×ˢ univ) ∧
      ∃ ε > 0, ∀ᶠ b in 𝓝 (kPar₀ X), ∀ x : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m, ‖x‖ < ε → ∀ l, IsMean C Φ m x₀ B b x l → ∀ z ∈ U,
        (mapBundle 𝒜 h).ev le_rfl m z (filM Φ f m b x) (X.Srf.ds (X.𝓕.𝔅.chart x₀) z) = G₀ ((b.1, (((kMap 𝒜 h Φ m (x.1.1, x.2)).1, x.1.2), l)), X.𝓕.𝔅.chart x₀ z,
          EndBundle.sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z (kMap 𝒜 h Φ m (x.1.1, x.2)).2, (X.Srf.d (fun z => EndBundle.sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z (kMap 𝒜 h Φ m (x.1.1, x.2)).2) z).comp (X.Srf.vec (X.𝓕.𝔅.chart x₀) z)) := by
  obtain ⟨e1, hs, hev⟩ := eventually_disc hx hp
  obtain ⟨hh, hball⟩ := X.𝓕.𝔅.isHolChart ((mem_pts_iff X.hB).1 hx)
  obtain ⟨Ψ, hΨ, htot⟩ := exists_totRep C hΦ m hx hp hB
  obtain ⟨T, hT, hv⟩ := hf.value_solved
  set φ := X.𝓕.𝔅.chart x₀ with hφ
  set y₀ := X.Srf.polar φ p₀ with hy₀
  have hc2 : X.center.2 = 0 := (congrArg Prod.snd C.fwd_cen).symm
  have hφc : Tendsto φ (𝓝 y₀) (𝓝 (expPolar p₀)) := e1 ▸ (φ.continuousAt hs).tendsto
  -- the set `O × V`
  have hr := eventually_rInv D.toFormData X.center_mem hh hs
  rw [hc2, nhds_prod_eq, eventually_prod_iff] at hr
  obtain ⟨p₁, hp₁, p₂, hp₂, hr⟩ := hr
  obtain ⟨O₁, o1, o2, o3⟩ := _root_.mem_nhds_iff.1 hp₁
  have hsy : Tendsto φ.symm (𝓝 (expPolar p₀)) (𝓝 y₀) := φ.continuousAt_symm (e1 ▸ φ.map_source hs)
  rw [e1] at hp₂ ⊢
  obtain ⟨V, v1, v2, v3⟩ := _root_.mem_nhds_iff.1 (inter_mem (inter_mem hp₂ hΨ) (inter_mem (eventually_good hx hp) (hsy.eventually (eventually_smooth_chi Fc hx hp))))
  -- the set `U`
  obtain ⟨U, u1, u2, u3⟩ := _root_.mem_nhds_iff.1 (inter_mem (inter_mem hev htot) (inter_mem (eventually_chi Fc hx hp) (hφc.eventually hΨ)))
  refine ⟨fun q => crG C T Fc.χ φ Ψ ((q.1.2.1.2, ((q.1.1, q.1.2.1.1), q.1.2.2)), q.2), univ ×ˢ ((univ ×ˢ O₁) ×ˢ univ), V, U, isOpen_univ.prod ((isOpen_univ.prod o2).prod isOpen_univ),
    fun l => ⟨mem_univ _, ⟨mem_univ _, o3⟩, mem_univ _⟩, v2, v3, u2, u3, fun q hq => ?_, ?_⟩
  · obtain ⟨⟨a1, a2⟩, ⟨-, a3, a4⟩, a5⟩ := v1 hq.2.1
    have k1 := contDiffAt_crG (C := C) hh hT (χ := Fc.χ) (Φ := Ψ) (q := ((q.1.2.1.2, ((q.1.1, q.1.2.1.1), q.1.2.2)), q.2)) a3 a4 a5 (hr (o1 hq.1.2.1.2) a1) (a2 _)
    refine (ContDiffAt.comp (g := crG C T Fc.χ φ Ψ) (f := fun q : (((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × ((NPar X.B × X.𝓕.DefPar) × (κ → ℝ))) × ℂ × (ℝ × (Fin X.N → ℝ)) × (ℂ →L[ℝ] ℝ × (Fin X.N → ℝ)) =>
      (((q.1.2.1.2, ((q.1.1, q.1.2.1.1), q.1.2.2)), q.2) : (X.VS × ((((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × NPar X.B) × (κ → ℝ))) × ℂ × (ℝ × (Fin X.N → ℝ)) × (ℂ →L[ℝ] ℝ × (Fin X.N → ℝ)))) q k1 ?_).contDiffWithinAt
    exact (contDiffAt_fst.snd.fst.snd.prodMk ((contDiffAt_fst.fst.prodMk contDiffAt_fst.snd.fst.fst).prodMk contDiffAt_fst.snd.snd)).prodMk contDiffAt_snd
  have hi : ∀ᶠ v : X.VS in 𝓝 0, ∀ z, Injective (shiftJ X.Srf.j (X.strJ v) z) := by rw [← hc2]; exact (eventually_strJ D.toFormData X.center_mem).mono fun _ h1 => h1.2
  have hc : Continuous fun q : KPar X × ((NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m) => q.2.1.2 := continuous_snd.fst.snd
  have hq := ((tendsto_srcB C hΦ m).eventually (hv.and (eventually_dom C (2 * p₀.1 + 4)))).and ((hc.tendsto (kPar₀ X, 0)).eventually hi)
  rw [nhds_prod_eq, eventually_prod_iff] at hq
  obtain ⟨pa, ha, pb, hb, hab⟩ := hq
  obtain ⟨ε₁, hε₁, hb'⟩ := Metric.eventually_nhds_iff.1 hb
  obtain ⟨ε₂, hε₂, hf₂⟩ := eventually_filM hf hΦ m
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  filter_upwards [ha, hf₂] with b b1 b2 x hxε l hl z hz
  obtain ⟨⟨c1, -, c2, c3, c4⟩, c5⟩ := hab b1 (hb' (show dist x 0 < ε₁ by rw [dist_zero_right]; exact hxε.trans_le (min_le_left _ _)))
  obtain ⟨⟨⟨h1, h2, h3, h4, h5, h6⟩, d2⟩, d3, d4⟩ := u1 hz
  have h0 : φ z ≠ 0 := fun h0 => h2 (φ.injOn h1 hh.1 (h0.trans hh.2.1.symm) ▸ hx)
  rw [b2 x (hxε.trans_le (min_le_right _ _)), c1 z h2 (isLow_disc hp hball (expPolar_tauP p₀ h0).symm h4 h5 c4) _ ?_]
  · refine crCo_ds_eq (C := C) hh T Fc.χ h1 h2 (c5 z) (π := ((b.1, (kMap 𝒜 h Φ m (x.1.1, x.2)).1), l)) ((d4 _).differentiableAt (by simp)) (mdiff_sev (isMatched_mapBundle 𝒜 h) le_rfl (Nat.le_succ 2) m (kMap 𝒜 h Φ m (x.1.1, x.2)).2 h2) ?_
    filter_upwards [u2.mem_nhds hz] with z' hz'
    exact congrArg (C.S.map X.B.a z') ((u1 hz').1.2 (b, x) l c2 c3 hl)
  · rcases le_or_gt 1 (tauP p₀ (φ z)).1 with h7 | h7
    · exact Or.inr ⟨x₀, hx, _, h7, h3, rfl⟩
    · refine Or.inl (d3.trans ?_)
      rw [Real.smoothTransition.zero_of_nonpos (by linarith [Fc.one_le]), zero_smul]

/-- **There are coefficients of the mean values** which satisfy the contraction estimate with the derivative `0`. -/
theorem exists_isMean (Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)) (m : ℕ) (x₀ : X.Srf.S) :
    ∃ (κ : Type) (_ : Fintype κ) (Λ : KPar X → (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m → κ → ℝ) (B : κ → (((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ)) × NPar X.B) × ℝ → Tgt (finrank ℝ E)),
      (∀ k, ContDiff ℝ ∞ (B k)) ∧ Contracts Λ (fun _ => 0) (kPar₀ X) ∧ Tendsto (fun b => Λ b 0) (𝓝 (kPar₀ X)) (𝓝 0) ∧ ∀ b x, IsMean C Φ m x₀ B b x (Λ b x) := by
  by_cases hpr : ∃ q : Pr X.B × Bool, pairPt q = x₀
  · obtain ⟨⟨j, c⟩, rfl⟩ := hpr
    obtain ⟨κ, hκ, Λ, B, hB, hc, h0, hav⟩ := exists_avRep C (Φ := Φ) m j c
    refine ⟨κ, hκ, Λ, B, hB, hc, h0, fun b x j' c' e t => ?_⟩
    have e' : (j', c') = (j, c) := pairPt_injective X.hB e
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e'
    exact hav b x t
  · exact ⟨Empty, inferInstance, fun _ _ => 0, fun k => k.elim, fun k => k.elim, fun ε hε => ⟨1, one_pos, Eventually.of_forall fun _ x x' _ _ => by simp; positivity⟩, tendsto_const_nhds, fun b x j c e => (hpr ⟨_, e⟩).elim⟩

/-- **The estimate for the filled section near the points of the discs**, the centres not included, after a substitution `x ↦ s_b(x)` of the variables. -/
theorem IsReadSection.coreLocalAt_filM_disc {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (m : ℕ)
    {s : KPar X → (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m → (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m} {R : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m →L[ℝ] (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m} (hs : Contracts s (fun _ => R) (kPar₀ X)) (hs0 : Tendsto (fun b => s b 0) (𝓝 (kPar₀ X)) (𝓝 0))
    {x₀ : X.Srf.S} (hx : x₀ ∈ (endSystem δ X.hB).pts) {p₀ : ℝ × ℝ} (hp : 0 ≤ p₀.1) : CoreLocalAt (mapBundle 𝒜 h) le_rfl m (kPar₀ X) (fun b x => filM Φ f m b (s b x)) (X.Srf.polar (X.𝓕.𝔅.chart x₀) p₀) := by
  obtain ⟨κ, hκ, Λ, B, hB, hc, h0, hΛ⟩ := exists_isMean (C := C) Φ m x₀
  obtain ⟨G₀, O, V, U, o1, o2, v1, v2, u1, u2, hG, ε, hε, hv⟩ := hf.value_disc hΦ m hx hp hB
  obtain ⟨e1, hsr, hev⟩ := eventually_disc hx hp
  obtain ⟨hh, hball⟩ := X.𝓕.𝔅.isHolChart ((mem_pts_iff X.hB).1 hx)
  -- `s_b(x)` is small
  have hsm : ∀ η > 0, ∃ r > 0, ∀ᶠ b in 𝓝 (kPar₀ X), ∀ x, ‖x‖ < r → ‖s b x‖ < η := fun η hη => by
    obtain ⟨r, hr, h1⟩ := hs 1 one_pos
    refine ⟨min r (η / 2 / (‖R‖ + 1)), lt_min hr (by positivity), ?_⟩
    filter_upwards [h1, hs0.eventually (Metric.ball_mem_nhds 0 (half_pos hη))] with b h2 h3 x hx
    have h4 := h2 x 0 (hx.trans_le (min_le_left _ _)) (by rwa [norm_zero])
    rw [sub_zero, one_mul] at h4
    have h5 : ‖x‖ * (‖R‖ + 1) < η / 2 := (lt_div_iff₀ (by positivity)).1 (hx.trans_le (min_le_right _ _))
    have h6 : ‖s b 0‖ < η / 2 := by simpa using h3
    calc ‖s b x‖ = ‖(s b x - s b 0 - R x) + R x + s b 0‖ := by congr 1; abel
      _ ≤ ‖x‖ + ‖R‖ * ‖x‖ + ‖s b 0‖ := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h4 (R.le_opNorm x))) le_rfl)
      _ < η := by nlinarith
  -- the coefficients of the mean values after the substitution
  have hΛs : Contracts (fun b x => Λ b (s b x)) (fun _ => 0) (kPar₀ X) := fun η hη => by
    obtain ⟨r, hr, h1⟩ := hc (η / (‖R‖ + 1)) (by positivity)
    obtain ⟨r₁, hr₁, h2⟩ := hs 1 one_pos
    obtain ⟨r₂, hr₂, h3⟩ := hsm r hr
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
    filter_upwards [h1, h2, h3] with b k1 k2 k3 x x' hx hx'
    have k4 := k1 _ _ (k3 x (hx.trans_le (min_le_right _ _))) (k3 x' (hx'.trans_le (min_le_right _ _)))
    have k5 := k2 x x' (hx.trans_le (min_le_left _ _)) (hx'.trans_le (min_le_left _ _))
    have k6 : ‖s b x - s b x'‖ ≤ (‖R‖ + 1) * ‖x - x'‖ := by
      calc ‖s b x - s b x'‖ = ‖(s b x - s b x' - R (x - x')) + R (x - x')‖ := by congr 1; abel
        _ ≤ 1 * ‖x - x'‖ + ‖R‖ * ‖x - x'‖ := (norm_add_le _ _).trans (add_le_add k5 (R.le_opNorm _))
        _ = _ := by ring
    rw [zero_apply, sub_zero] at k4 ⊢
    calc _ ≤ η / (‖R‖ + 1) * ((‖R‖ + 1) * ‖x - x'‖) := k4.trans (by gcongr)
      _ = η * ‖x - x'‖ := by field_simp
  have hΛ0 : Tendsto (fun b => Λ b (s b 0)) (𝓝 (kPar₀ X)) (𝓝 0) := by
    obtain ⟨r, hr, h1⟩ := hc 1 one_pos
    have h2 : Tendsto (fun b => ‖s b 0‖ + ‖Λ b 0‖) (𝓝 (kPar₀ X)) (𝓝 0) := by simpa using hs0.norm.add h0.norm
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [h1, hs0.eventually (Metric.ball_mem_nhds 0 hr)] with b h3 h4
    have h5 := h3 (s b 0) 0 (by simpa using h4) (by rwa [norm_zero])
    rw [zero_apply, sub_zero, sub_zero, one_mul] at h5
    calc ‖Λ b (s b 0)‖ = ‖(Λ b (s b 0) - Λ b 0) + Λ b 0‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h5 le_rfl)
  -- the substitution, with the mean values
  let S : KPar X → (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m → ((NPar X.B × X.𝓕.DefPar) × (κ → ℝ)) × secM 𝒜 h m := fun b x => (((subL 𝒜 h Φ m (s b x)).1, Λ b (s b x)), (subL 𝒜 h Φ m (s b x)).2)
  let R' : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m →L[ℝ] ((NPar X.B × X.𝓕.DefPar) × (κ → ℝ)) × secM 𝒜 h m :=
    (((ContinuousLinearMap.fst ℝ _ _).comp ((subL 𝒜 h Φ m).comp R)).prod 0).prod ((ContinuousLinearMap.snd ℝ _ _).comp ((subL 𝒜 h Φ m).comp R))
  have hS : Contracts S (fun _ => R') (kPar₀ X) := fun η hη => by
    obtain ⟨r, hr, h1⟩ := hs.comp (subL 𝒜 h Φ m) (ContinuousLinearMap.id ℝ _) η hη
    obtain ⟨r', hr', h2⟩ := hΛs η hη
    refine ⟨min r r', lt_min hr hr', ?_⟩
    filter_upwards [h1, h2] with b k1 k2 x x' hx hx'
    have k3 : ‖subL 𝒜 h Φ m (s b x) - subL 𝒜 h Φ m (s b x') - subL 𝒜 h Φ m (R (x - x'))‖ ≤ η * ‖x - x'‖ := k1 x x' (hx.trans_le (min_le_left _ _)) (hx'.trans_le (min_le_left _ _))
    have k4 := k2 x x' (hx.trans_le (min_le_right _ _)) (hx'.trans_le (min_le_right _ _))
    have k5 := (norm_fst_le (subL 𝒜 h Φ m (s b x) - subL 𝒜 h Φ m (s b x') - subL 𝒜 h Φ m (R (x - x')))).trans k3
    have k6 := (norm_snd_le (subL 𝒜 h Φ m (s b x) - subL 𝒜 h Φ m (s b x') - subL 𝒜 h Φ m (R (x - x')))).trans k3
    exact max_le (max_le k5 k4) k6
  have hS0 : Tendsto (fun b => S b 0) (𝓝 (kPar₀ X)) (𝓝 0) := by
    have h1 : Tendsto (fun b => subL 𝒜 h Φ m (s b 0)) (𝓝 (kPar₀ X)) (𝓝 0) := by
      have h2 := ((subL 𝒜 h Φ m).continuous.tendsto 0).comp hs0
      rw [map_zero] at h2; exact h2
    exact ((((continuous_fst.tendsto _).comp h1).prodMk_nhds hΛ0).prodMk_nhds ((continuous_snd.tendsto _).comp h1))
  obtain ⟨r, hr, hr'⟩ := hsm ε hε
  refine CoreLocalAt.of_chart_subst (θ := fun b : KPar X => b.1) continuous_subtype_val.continuousAt (hev.self_of_nhds).2.1 hh hsr (by rw [e1]; exact expPolar_ne _) o1 (o2 0) one_pos v1 v2 hG hS hS0 u1 u2 ⟨r, hr, ?_⟩
  filter_upwards [hv, hr'] with b b1 b2 x hx z hz _
  exact b1 (s b x) (b2 x hx) _ (hΛ b (s b x)) z hz

end SFT.Filler
