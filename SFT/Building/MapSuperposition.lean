import SFT.Building.MapSpaceFamily
import SFT.Orbit.ProperRetraction

/-!
# Composition with smooth maps on the spaces of maps

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 8.4. `W.sp F` is the sc-Banach space of the maps on a
noded surface with values in a finite-dimensional space `F`, with the ends of `W` (`EndSpaces.lean`).

* **`EndSystem.exists_superpose`**: for `Φ : P × F → G` smooth, `P` finite-dimensional, `(p, f) ↦ Φ(p, f(·))` is sc-smooth from `P ⊕ W.sp F` to `W.sp G`,
  if `Φ(p, 0) = 0`; this condition is needed only if there are points at which the maps vanish.
* **`EndSystem.exists_superpose_open`**: for `χ : S → V` smooth with support off the punctures and nodal points, and `g(p, v, x)` smooth on an open set `Ω`
  with `g(p, 0, x) = 0`, the map `(p, f) ↦ g(p, χ(·), f(·))` is sc-smooth on the open set `EndSystem.valSet` of the `(p, f)` with `(p, χ(y), f(y)) ∈ Ω`
  for `y ∈ supp χ`.
* `EndSystem.continuous_ev_prod`: `(f, y) ↦ f(y)` is continuous.

The proof of the first statement is local: with a partition of unity `ρ_a` subordinate to the charts of a cover, `ρ_a (Φ(p, f) - Φ(p, b_a))` is computed in
the coordinates of the chart `a`, where `b_a` is the value at the centre, or `0` for an annulus, from the function `c_a (f - b_a)` on the half-cylinder with a cut-off
`c_a` which is bounded below on the support of `ρ_a`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (S1)
open SFT.Orbit (SobModel)

local notation "β" => Real.smoothTransition

noncomputable section

namespace SFT

/-! ## 1. Division by a cut-off -/

section Quot

variable {Z V W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `τ(c) (g(z, c⁻¹ w))` is smooth if `τ` vanishes near `0`. -/
theorem contDiff_cutoff_div {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (h0 : ∀ᶠ c in 𝓝 (0 : ℝ), τ c = 0) {g : Z × V → W}
    (hg : ContDiff ℝ ∞ g) {c : Z → ℝ} (hc : ContDiff ℝ ∞ c) {w : Z → V} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ fun z => τ (c z) • g (z, (c z)⁻¹ • w z) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : c z = 0
  · refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
    have h1 : Tendsto c (𝓝 z) (𝓝 0) := hz ▸ hc.continuous.continuousAt
    filter_upwards [h1.eventually h0] with y hy
    rw [hy, zero_smul]
  · have h1 : ContDiffAt ℝ ∞ (fun z => (c z)⁻¹ • w z) z := (hc.contDiffAt.inv hz).smul hw.contDiffAt
    exact (hτ.contDiffAt.comp z hc.contDiffAt).smul (hg.contDiffAt.comp z (contDiffAt_id.prodMk h1))

end Quot

namespace EndSystem

variable {X : NodedSurface} {W : EndSystem X}

/-! ## 2. The operators of a covering -/

namespace Cover

variable {A : W.Cover} {ρ : SmoothPartitionOfUnity A.Idx 𝓘(ℝ, E2) X.S univ}

open Classical in
variable (ρ) in
/-- The function `ρ_a` of the partition in the coordinate of the chart `a`. -/
def chartPart (a : A.Idx) (z : ℂ) : ℝ := if z ∈ (A.ch a).target then ρ a ((A.ch a).symm z) else 0

lemma chartPart_ch {a : A.Idx} {y : X.S} (hy : y ∈ (A.ch a).source) : chartPart ρ a (A.ch a y) = ρ a y := by
  rw [chartPart, if_pos ((A.ch a).map_source hy), (A.ch a).left_inv hy]

lemma chartPart_zero (a : A.Idx) {z : ℂ} (hz : z ∉ A.ch a '' tsupport (ρ a)) : chartPart ρ a z = 0 := by
  rw [chartPart]
  split_ifs with h
  · refine image_eq_zero_of_notMem_tsupport fun h1 => hz ⟨_, h1, (A.ch a).right_inv h⟩
  · rfl

theorem isCut_chartPart (hρ : ρ.IsSubordinate A.reg) (a : A.Idx) : W.IsCut (A.ctr a) (chartPart ρ a) := by
  have hK : IsCompact (A.ch a '' tsupport (ρ a)) := ((isClosed_tsupport _).isCompact).image_of_continuousOn
    ((A.ch a).continuousOn.mono fun y hy => (hρ a hy).1)
  have hKt : A.ch a '' tsupport (ρ a) ⊆ (A.ch a).target := by
    rintro _ ⟨y, hy, rfl⟩; exact (A.ch a).map_source (hρ a hy).1
  have hoff : ∀ z ∉ A.ch a '' tsupport (ρ a), ∀ᶠ w in 𝓝 z, chartPart ρ a w = 0 := fun z hz => by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with w hw
    exact chartPart_zero a hw
  have h0 : ∀ j, a = Sum.inl j → (0 : ℂ) ∉ A.ch a '' tsupport (ρ a) := by
    rintro j rfl ⟨y, hy, hy0⟩
    exact (hρ _ hy).2.1 (by rw [hy0, cutC_inl_zero])
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, fun z hz => chartPart_zero a ?_, ?_, fun h => ?_⟩
  · by_cases hz : z ∈ A.ch a '' tsupport (ρ a)
    · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun w => ρ a ((A.ch a).symm w)) z :=
        ContMDiffAt.comp (g := ρ a) z (ρ a).contMDiff.contMDiffAt ((A.isHol a).smooth_symm z (hKt hz))
      refine h1.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(A.ch a).open_target.mem_nhds (hKt hz)] with w hw
      exact if_pos hw
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hoff z hz)
  · rintro ⟨y, hy, rfl⟩
    exact absurd (mem_ball_zero_iff.1 (hρ a hy).2.2) (not_lt.2 hz)
  · rcases a with j | x
    · have h1 := hoff 0 (h0 j rfl)
      filter_upwards [h1] with z hz
      rw [hz, h1.self_of_nhds]
    · have hs : (0 : ℂ) ∈ (A.neck x).target := A.neck_target x (mem_closedBall_self zero_le_one)
      have h1 : Tendsto (A.neck x).symm (𝓝 0) (𝓝 x.1) := by
        have h2 := (A.neck x).continuousAt_symm hs
        rwa [ContinuousAt, show (A.neck x).symm 0 = x.1 by
          rw [← (A.neck_hol x).2.1, (A.neck x).left_inv (A.neck_hol x).1]] at h2
      have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), chartPart ρ (Sum.inr x) z = 1 := by
        filter_upwards [(A.neck x).open_target.mem_nhds hs, h1.eventually (eventually_partition hρ x)] with z hz hz1
        exact (if_pos hz).trans hz1.1
      filter_upwards [h2] with z hz
      rw [hz, h2.self_of_nhds]
  · rcases a with j | x
    · exact chartPart_zero _ (h0 j rfl)
    · exact absurd x.2 h

/-- On the support of `ρ_a` the cut-off of the chart is bounded from below. -/
theorem exists_cut_lower (hρ : ρ.IsSubordinate A.reg) (a : A.Idx) : ∃ ε > 0, ∀ y, ρ a y ≠ 0 → ε ≤ A.cutC a (A.ch a y) := by
  have hK : IsCompact (tsupport (ρ a)) := (isClosed_tsupport _).isCompact
  have hpos : ∀ y ∈ tsupport (ρ a), 0 < A.cutC a (A.ch a y) := fun y hy => by
    have h1 := (hρ a hy).2.1
    refine lt_of_le_of_ne ?_ (Ne.symm h1)
    by_cases h0 : A.ch a y = 0
    · rw [h0] at h1 ⊢
      rcases a with j | x
      · exact absurd (cutC_inl_zero j) h1
      · change 0 ≤ neckCut 0
        rw [neckCut_eq_one (by rw [norm_zero]; exact (Real.exp_pos _).le)]; exact zero_le_one
    · obtain ⟨p, -, hp⟩ := A.exists_pol (hρ a hy).1 h0
      rw [← hp, A.cutC_expPolar]; exact A.cut_nonneg a _
  rcases (tsupport (ρ a)).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun y hy => absurd (subset_tsupport _ hy) (by rw [h]; exact notMem_empty y)⟩
  · obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn h ((A.contDiff_cutC a).continuous.comp_continuousOn
      ((A.ch a).continuousOn.mono fun y hy => (hρ a hy).1))
    exact ⟨_, hpos y₀ hy₀, fun y hy => hmin (subset_tsupport _ hy)⟩

/-- `H^{ℓ+m,δ_m(a)}` of the half-cylinder of the chart `a`. -/
abbrev halfM (A : W.Cover) (ℓ : ℕ) (a : A.Idx) : SobModel (Ioi 0) (Neck.scHalfPosOff ℓ (A.wt a) (A.wt_zero a) (A.wt_mono a)) :=
  SobModel.restr ℓ (A.wt a) (A.wt_zero a) (A.wt_mono a) (Ioi 0) measurableSet_Ioi

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ℓ : ℕ}

variable (A) in
/-- The constant of the chart `a`: `f(x)` at the points `x` of `W`, `0` on the annuli. -/
def base (hℓ : 2 ≤ ℓ) : A.Idx → (W.sp F ℓ hℓ) 0 → F
  | Sum.inl _, _ => 0
  | Sum.inr x, f => W.ev F hℓ 0 x.1 f

lemma contDiff_base (hℓ : 2 ≤ ℓ) : ∀ a : A.Idx, ContDiff ℝ ∞ (A.base (F := F) hℓ a)
  | Sum.inl _ => contDiff_const
  | Sum.inr x => (W.ev F hℓ 0 x.1).contDiff

/-- **The part of a map in the chart `a`**: `χ_a(s) (f(σ_a(s, t)) - f_a)`, `s ≥ 0`, in the coordinates `some i`. -/
theorem exists_chartOp {ι : Type} [Fintype ι] (hℓ : 2 ≤ ℓ) (e : F ≃L[ℝ] (ι → ℝ)) (a : A.Idx) :
    ∃ T : ScOperator (W.sp F ℓ hℓ) (vecSc (Option ι) (Neck.scHalfPosOff ℓ (A.wt a) (A.wt_zero a) (A.wt_mono a))),
      ∀ f (s : Ici (0 : ℝ)) (t : ℝ), fnC (Ici 0) (A.halfM ℓ a) (m := 0) hℓ (T 0 f none) (s, (t : S1)) = 0 ∧
        ∀ i, fnC (Ici 0) (A.halfM ℓ a) (m := 0) hℓ (T 0 f (some i)) (s, (t : S1)) =
          A.cut a s * e (W.ev F hℓ 0 (A.pol a (s, t)) f - A.base hℓ a f) i := by
  set E := Neck.scHalfPosOff ℓ (A.wt a) (A.wt_zero a) (A.wt_mono a)
  set M := A.halfM ℓ a
  have hk : ∀ m, 2 ≤ M.k m := fun m => hℓ.trans (Nat.le_add_right ℓ m)
  have hs := isSide_pos
  let b : (W.sp F ℓ hℓ) 0 →L[ℝ] F := a.elim (fun _ => 0) fun x => W.ev F hℓ 0 x.1
  have hb : ∀ f, b f = A.base hℓ a f := fun f => by rcases a with j | x <;> rfl
  let c : Option ι × Ici (0 : ℝ) × ℝ → (W.sp F ℓ hℓ) 0 →L[ℝ] ℝ := fun q => q.1.elim 0 fun i =>
    A.cut a q.2.1 • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp e.toContinuousLinearMap).comp
      (W.ev F hℓ 0 (A.pol a (q.2.1, q.2.2)) - b)
  obtain ⟨T, hT⟩ := exists_scOperator_of_functionals (E := W.sp F ℓ hℓ) (E' := vecSc (Option ι) E)
    (Λ := fun q : Option ι × Ici (0 : ℝ) × ℝ => (fnL hk hs.half (q.2.1, (q.2.2 : S1))).comp (projOp (fun _ : Option ι => E) q.1 0))
    (fun v hv => funext fun i => fnC_injective M hs.half hk 0 (funext fun p => by
      obtain ⟨s, t⟩ := p
      obtain ⟨t, rfl⟩ := coeCircle_surj t
      exact (hv (i, s, t)).trans (map_zero (fnL hk hs.half (s, (t : S1)))).symm)) c fun m v => by
      have hv := ev_mem v
      have key : ∀ i : ι, ∃ w : E m, ∀ (s : Ici (0 : ℝ)) (t : ℝ), fnC (Ici 0) M (hk m) w (s, (t : S1)) =
          c (some i, s, t) ((W.sp F ℓ hℓ).toBase m v) := fun i => by
        obtain ⟨u, -, hu⟩ := A.exists_rep_of_mem (maps_clm hv ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
          e.toContinuousLinearMap))
        obtain ⟨w, hw⟩ := hs.exists_fnC hk (Cover.blk u a)
        refine ⟨w, fun s t => (hw s t).trans ?_⟩
        rw [one_mul, one_mul]
        refine ((congrFun (ev_toBase hℓ u a) _).symm.trans (hu.1 a _)).trans ?_
        change _ = A.cut a s * (e (W.ev F hℓ 0 (A.pol a (s, t)) ((W.sp F ℓ hℓ).toBase m v) - b ((W.sp F ℓ hℓ).toBase m v)) i)
        rw [rep, hb]
        congr 1
        rw [map_sub, Pi.sub_apply, EndSystem.ev_toBase]
        congr 1
        rcases a with j | x
        · change (0 : ℝ) = e 0 i
          rw [map_zero]; rfl
        · change _ = e (W.ev F hℓ 0 x.1 ((W.sp F ℓ hℓ).toBase m v)) i
          rw [EndSystem.ev_toBase]; rfl
      choose w hw using key
      let w' : (vecSc (Option ι) E) m := fun i => i.elim 0 w
      refine ⟨w', fun q => ?_⟩
      obtain ⟨i, s, t⟩ := q
      change fnC (Ici 0) M (hk 0) (((vecSc (Option ι) E).toBase m w') i) (s, (t : S1)) = _
      rw [vecSc_toBase, fnC_toBase M hs.half (hk m)]
      rcases i with - | i
      · exact congrFun (congrArg Subtype.val (map_zero (SFT.fnEquiv M hs.half m (hk m)))) (s, (t : S1))
      · exact hw i s t
  refine ⟨T, fun f s t => ⟨hT f (none, s, t), fun i => ?_⟩⟩
  rw [← hb]; exact hT f (some i, s, t)

end Cover

/-! ## 3. Superposition -/

variable {P F G : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {ℓ : ℕ}

open Cover in
/-- **Superposition on the space of maps.** Let `Φ : P × F → G` be smooth, with `Φ(p, 0) = 0` if `W` has points at which the maps
vanish. Then `(p, f) ↦ Φ(p, f(·))` is an sc-smooth map from `P ⊕ sp F` to `sp G`. -/
theorem exists_superpose (W : EndSystem X) (hℓ : 2 ≤ ℓ) {Φ : P × F → G} (hΦ : ContDiff ℝ ∞ Φ)
    (h0 : W.Γ.Nonempty → ∀ p, Φ (p, 0) = 0) :
    ∃ N : P × (W.sp F ℓ hℓ) 0 → (W.sp G ℓ hℓ) 0,
      IsScSmooth (E := (ScBanach.const P).prod (W.sp F ℓ hℓ)) (F := W.sp G ℓ hℓ) univ N ∧
      ∀ p f y, W.ev G hℓ 0 y (N (p, f)) = Φ (p, W.ev F hℓ 0 y f) := by
  classical
  obtain ⟨A⟩ := W.exists_cover
  obtain ⟨ρ, hρ⟩ := A.exists_partition
  set ι := Fin (Module.finrank ℝ F)
  set κ := Fin (Module.finrank ℝ G)
  let e : F ≃L[ℝ] (ι → ℝ) := (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  let e' : G ≃L[ℝ] (κ → ℝ) := (Module.finBasis ℝ G).equivFun.toContinuousLinearEquiv
  set D := (ScBanach.const P).prod (W.sp F ℓ hℓ)
  have hD := isScDomain_univ D
  have hf : IsScSmooth (E := D) (F := W.sp F ℓ hℓ) univ fun q => q.2 :=
    (ScBanach.prodSndOp (ScBanach.const P) (W.sp F ℓ hℓ)).isScSmooth hD
  have hpb : ∀ a : A.Idx, ContDiff ℝ ∞ fun q : P × (W.sp F ℓ hℓ) 0 => (q.1, A.base hℓ a q.2) := fun a =>
    contDiff_fst.prodMk ((contDiff_base hℓ a).comp contDiff_snd)
  -- the part in the chart `a`
  have key : ∀ a : A.Idx, ∃ N : P × (W.sp F ℓ hℓ) 0 → (W.sp G ℓ hℓ) 0,
      IsScSmooth (E := D) (F := W.sp G ℓ hℓ) univ N ∧ ∀ p f y, W.ev G hℓ 0 y (N (p, f)) =
        ρ a y • (Φ (p, W.ev F hℓ 0 y f) - Φ (p, A.base hℓ a f)) := fun a => by
    set M := A.halfM ℓ a
    have hk : ∀ m, 2 ≤ M.k m := fun m => hℓ.trans (Nat.le_add_right ℓ m)
    obtain ⟨T, hT⟩ := exists_chartOp hℓ e a
    obtain ⟨ε, hε, hερ⟩ := exists_cut_lower hρ a
    -- the cut-off as an element of the half-cylinder
    obtain ⟨o, σ, d, S, hd, hds, hdS⟩ : ∃ (o σ : ℝ) (d : ℝ → ℝ) (S : ℝ), (∀ s, o + σ * d s = A.cut a s) ∧ ContDiff ℝ ∞ d ∧
        ∀ s, S ≤ s → d s = 0 := by
      rcases a with j | x
      · refine ⟨0, 1, A.cut (Sum.inl j), 3, fun s => by ring, A.contDiff_cut _, fun s hs => ?_⟩
        change β s * (1 - β (s - 2)) = 0
        rw [Real.smoothTransition.one_of_one_le (show 1 ≤ s - 2 by linarith), sub_self, mul_zero]
      · refine ⟨1, -1, fun s => 1 - β s, 1, fun s => ?_, contDiff_const.sub Real.smoothTransition.contDiff, fun s hs => ?_⟩
        · change _ = β s; ring
        · change 1 - β s = 0
          rw [Real.smoothTransition.one_of_one_le hs, sub_self]
    let HH := vecSc (Option ι) (Neck.scHalfPosOff ℓ (A.wt a) (A.wt_zero a) (A.wt_mono a))
    obtain ⟨C, hC, hC'⟩ : ∃ C : P → HH 0, IsScSmooth (E := ScBanach.const P) (F := HH) univ C ∧ ∀ p ∈ (univ : Set P), ∀ (i : Option ι)
        (s : Ici (0 : ℝ)) (t : ℝ), fnC (Ici 0) M (m := 0) hℓ (C p i) (s, (t : S1)) = i.elim (d s) fun _ => 0 := exists_smoothFamily (P := P) (κ := Option ι) (δ := A.wt a) (h0 := A.wt_zero a) (hmono := A.wt_mono a)
      halfPos measurableSet_Ioi hℓ isOpen_univ (f := fun i q => i.elim (d q.2.1) fun _ => 0) (S := S)
      (fun i => by
        rcases i with - | i
        · exact (hds.comp (contDiff_fst.comp contDiff_snd)).contDiffOn
        · exact contDiffOn_const)
      (fun i p _ s t => rfl) (fun i p _ s hs hsS t => by
        rcases i with - | i
        · exact hdS s (by rwa [abs_of_pos hs] at hsS)
        · rfl)
    -- the composition
    let τ : ℝ → ℝ := fun c => β (2 / ε * c - 1)
    have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    have hτ0 : ∀ᶠ c in 𝓝 (0 : ℝ), τ c = 0 := by
      filter_upwards [gt_mem_nhds (half_pos hε)] with c hc
      refine Real.smoothTransition.zero_of_nonpos ?_
      have : 2 / ε * c < 2 / ε * (ε / 2) := mul_lt_mul_of_pos_left hc (by positivity)
      rw [show 2 / ε * (ε / 2) = 1 by field_simp] at this
      linarith
    have hτ1 : ∀ c, ε ≤ c → τ c = 1 := fun c hc => Real.smoothTransition.one_of_one_le (by
      have : 2 / ε * ε ≤ 2 / ε * c := mul_le_mul_of_nonneg_left hc (by positivity)
      rw [show 2 / ε * ε = 2 by field_simp] at this
      linarith)
    let Ψ : (P × F) × ℝ × (Option ι → ℝ) → G := fun q => τ (o + σ * q.2.2 none) •
      (Φ (q.1.1, q.1.2 + (o + σ * q.2.2 none)⁻¹ • e.symm fun i => q.2.2 (some i)) - Φ q.1)
    have hΨ : ContDiff ℝ ∞ Ψ := by
      have h1 : ContDiff ℝ ∞ fun q : (P × F) × ℝ × (Option ι → ℝ) => o + σ * q.2.2 none :=
        contDiff_const.add (contDiff_const.mul ((contDiff_apply ℝ ℝ (none : Option ι)).comp (contDiff_snd.comp contDiff_snd)))
      have h2 : ContDiff ℝ ∞ fun q : (P × F) × ℝ × (Option ι → ℝ) => e.symm fun i => q.2.2 (some i) :=
        e.symm.contDiff.comp (contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ (some i)).comp (contDiff_snd.comp contDiff_snd))
      refine contDiff_cutoff_div hτ hτ0 (g := fun z : ((P × F) × ℝ × (Option ι → ℝ)) × F => Φ (z.1.1.1, z.1.1.2 + z.2) - Φ z.1.1) ?_ h1 h2
      exact (hΦ.comp (by fun_prop)).sub (hΦ.comp (by fun_prop))
    obtain ⟨N, hN, hN'⟩ := exists_comp_fnC (P := P × F) (κ := κ) (ι := Option ι) halfPos measurableSet_Ioi hℓ (δ := A.wt a)
      (h0 := A.wt_zero a) (hmono := A.wt_mono a) isOpen_univ (Ψ := fun j q => e' (Ψ q) j)
      (fun j => ((contDiff_apply ℝ ℝ j).comp (e'.contDiff.comp hΨ)).contDiffOn) (fun j p _ t z => rfl) (fun j p _ t => by
        have h1 : (fun i : ι => (0 : Option ι → ℝ) (some i)) = 0 := rfl
        simp only [Ψ, h1, map_zero, smul_zero, add_zero, sub_self]
        rfl)
    have hwt : ∀ m, A.ctr a ∈ W.pts → W.w m (A.ctr a) ≤ M.δ m := by
      intro m hx
      rcases a with j | x
      · exact absurd hx (Set.disjoint_left.1 (A.ann_avoid j) (A.ann_hol j).1)
      · exact le_rfl
    obtain ⟨η, hη, hη'⟩ := exists_extOp (A.isDisk a) isSide_pos hk e' hℓ (isCut_chartPart hρ a) (fun m => le_rfl) hwt
    let R : P × (W.sp F ℓ hℓ) 0 → HH 0 := fun q => T 0 q.2 + C q.1
    have hR : IsScSmooth (E := D) (F := HH) univ R :=
      (IsScSmooth.comp hD (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) hf (mapsTo_univ _ _)).add hD
        (IsScSmooth.comp hD (isScDomain_univ _) hC
          ((ScBanach.prodFstOp (ScBanach.const P) (W.sp F ℓ hℓ)).isScSmooth hD) (mapsTo_univ _ _))
    have hRv : ∀ p f i (s : Ici (0 : ℝ)) (t : ℝ), fnC (Ici 0) M (m := 0) hℓ (R (p, f) i) (s, (t : S1)) =
        i.elim (d s) fun i => A.cut a s * e (W.ev F hℓ 0 (A.pol a (s, t)) f - A.base hℓ a f) i := fun p f i s t => by
      have h1 := congrFun (congrArg Subtype.val (map_add (SFT.fnEquiv M halfPos 0 (hk 0)) (T 0 f i) (C p i))) (s, (t : S1))
      refine h1.trans ?_
      change fnC (Ici 0) M (m := 0) hℓ (T 0 f i) (s, (t : S1)) + fnC (Ici 0) M (m := 0) hℓ (C p i) (s, (t : S1)) = _
      rw [hC' p (mem_univ _) i s t]
      rcases i with - | i
      · exact (congrArg (· + d s) (hT f s t).1).trans (zero_add _)
      · exact (add_zero _).trans ((hT f s t).2 i)
    refine ⟨fun q => η 0 (N ((q.1, A.base hℓ a q.2), R q)), ?_, fun p f y => ?_⟩
    · refine IsScSmooth.comp hD (isScDomain_univ _) (η.isScSmooth (isScDomain_univ _)) ?_ (mapsTo_univ _ _)
      exact IsScSmooth.comp hD (Neck.isScDomain_famDom isOpen_univ) hN
        (IsScSmooth.scPair hD (F := ScBanach.const (P × F)) (IsScSmooth.of_contDiffOn_finiteDimensional hD (hpb a).contDiffOn) hR)
        fun q _ => mem_univ _
    · refine e'.injective (funext fun j => ?_)
      have hsm : ∀ (r : ℝ) (u : G), e' (r • u) j = r * e' u j := fun r u => by rw [map_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hy : y ∈ (A.ch a).source ∧ ‖A.ch a y‖ < 1 ∧ A.ch a y ≠ 0
      · obtain ⟨hys, hy1, hy0⟩ := hy
        obtain ⟨q, hq, hq'⟩ := A.exists_pol hys hy0
        have hq0 : 0 < q.1 := by
          rw [← hq', GWMemoir.norm_expPolar, Real.exp_lt_one_iff] at hy1
          nlinarith [Real.pi_pos]
        have h1 := hη 0 (N ((p, A.base hℓ a f), R (p, f))) q hq0.le j
        have h2 : fnC (Ici 0) M (m := 0) hℓ (N ((p, A.base hℓ a f), R (p, f)) j) (⟨1 * q.1, (isSide_pos.mem _).2 hq0.le⟩, ((1 * q.2 : ℝ) : S1)) =
          e' (Ψ ((p, A.base hℓ a f), 1 * q.2, fun i => fnC (Ici 0) M (m := 0) hℓ (R (p, f) i)
            (⟨1 * q.1, (isSide_pos.mem _).2 hq0.le⟩, ((1 * q.2 : ℝ) : S1)))) j :=
          hN' (p, A.base hℓ a f) (mem_univ _) (R (p, f)) j ⟨1 * q.1, (isSide_pos.mem _).2 hq0.le⟩ (1 * q.2)
        rw [show X.polar (A.ch a) q = y from hq, hq', chartPart_ch hys] at h1
        refine h1.trans ((congrArg (ρ a y * ·) h2).trans ?_)
        rw [hsm (ρ a y)]
        by_cases hρy : ρ a y = 0
        · rw [hρy, zero_mul, zero_mul]
        · refine congrArg (ρ a y * ·) ?_
          simp only [hRv, one_mul, Prod.mk.eta, hq, Ψ, Option.elim, hd]
          have h3 : A.cut a q.1 = A.cutC a (A.ch a y) := by rw [← hq', A.cutC_expPolar]
          have h4 : ε ≤ A.cut a q.1 := h3 ▸ hερ y hρy
          have h5 : (fun i => A.cut a q.1 * e (W.ev F hℓ 0 y f - A.base hℓ a f) i) =
              A.cut a q.1 • e (W.ev F hℓ 0 y f - A.base hℓ a f) := rfl
          rw [hτ1 _ h4, one_smul, h5, map_smul, e.symm_apply_apply, inv_smul_smul₀ (hε.trans_le h4).ne', add_sub_cancel]
      · have h3 : y ∈ (A.ch a).source → 1 ≤ ‖A.ch a y‖ ∨ A.ch a y = 0 := fun h4 => by
          by_contra h5
          push Not at h5
          exact hy ⟨h4, h5⟩
        refine (congrArg (fun z => e' z j) (hη' 0 _ y h3)).trans ?_
        rw [hsm, map_zero, Pi.zero_apply]
        by_cases h5 : ρ a y = 0
        · rw [h5, zero_mul]
        · have h6 := hρ a (subset_tsupport _ h5)
          have h7 : A.ch a y = 0 := (h3 h6.1).resolve_left (not_le.2 (mem_ball_zero_iff.1 h6.2.2))
          rcases a with j' | x
          · exact absurd (by rw [h7, cutC_inl_zero]) h6.2.1
          · have h8 : y = x.1 := (A.neck x).injOn h6.1 (A.neck_hol x).1 (h7.trans (A.neck_hol x).2.1.symm)
            rw [h8, show A.base hℓ (Sum.inr x) f = W.ev F hℓ 0 x.1 f from rfl, sub_self, map_zero, Pi.zero_apply, mul_zero]
  choose N hN hN' using key
  -- the constants
  let V : Submodule ℝ (A.Idx → G) :=
    { carrier := {v | (∀ x : W.pts, x.1 ∈ W.Γ → v (Sum.inr x) = 0) ∧ ∀ x y : W.pts, s(x.1, y.1) ∈ W.D → v (Sum.inr x) = v (Sum.inr y)}
      add_mem' := fun {v w} hv hw => ⟨fun x hx => by rw [Pi.add_apply, hv.1 x hx, hw.1 x hx, add_zero], fun x y hxy => by
        rw [Pi.add_apply, Pi.add_apply, hv.2 x y hxy, hw.2 x y hxy]⟩
      zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
      smul_mem' := fun c v hv => ⟨fun x hx => by rw [Pi.smul_apply, hv.1 x hx, smul_zero], fun x y hxy => by
        rw [Pi.smul_apply, Pi.smul_apply, hv.2 x y hxy]⟩ }
  obtain ⟨pr, hpr⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  have hpr' : ∀ v (hv : v ∈ V), ((pr v : V) : A.Idx → G) = v := fun v hv =>
    congrArg Subtype.val (LinearMap.congr_fun hpr ⟨v, hv⟩)
  let c : X.S → V →L[ℝ] G := fun y => ∑ a : A.Idx, ρ a y • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A.Idx => G) a).comp V.subtypeL
  have hc : ∀ y (v : V), c y v = ∑ a : A.Idx, ρ a y • (v : A.Idx → G) a := fun y v => by
    simp only [c, _root_.sum_apply, _root_.smul_apply]; rfl
  have hcx : ∀ (x : W.pts) (v : V), c x.1 v = (v : A.Idx → G) (Sum.inr x) := fun x v => by
    obtain ⟨h1, h2⟩ := (eventually_partition hρ x).self_of_nhds
    rw [hc, Finset.sum_eq_single (Sum.inr x) (fun a _ ha => by rw [h2 a ha, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), h1, one_smul]
  obtain ⟨K, hK⟩ := W.exists_constOp hℓ c (fun v => by
      simp only [hc]
      exact ContMDiff.sum fun a _ => (ρ a).contMDiff.smul contMDiff_const)
    (fun x hx => by
      filter_upwards [eventually_partition hρ ⟨x, hx⟩] with y hy
      ext v
      rw [hcx ⟨x, hx⟩, hc, Finset.sum_eq_single (Sum.inr ⟨x, hx⟩) (fun a _ ha => by rw [hy.2 a ha, zero_smul])
        (fun h => absurd (Finset.mem_univ _) h), hy.1, one_smul])
    (fun x hx => by
      ext v
      rw [hcx ⟨x, Or.inl hx⟩, v.2.1 _ hx]; rfl)
    fun x y hxy => by
      ext v
      have hx : x ∈ W.pts := Or.inr ⟨_, hxy, Sym2.mem_mk_left _ _⟩
      have hy : y ∈ W.pts := Or.inr ⟨_, hxy, Sym2.mem_mk_right _ _⟩
      rw [hcx ⟨x, hx⟩, hcx ⟨y, hy⟩, v.2.2 ⟨x, hx⟩ ⟨y, hy⟩ hxy]
  let v : P × (W.sp F ℓ hℓ) 0 → A.Idx → G := fun q a => Φ (q.1, A.base hℓ a q.2)
  have hv : ContDiff ℝ ∞ fun q => pr (v q) :=
    (LinearMap.toContinuousLinearMap pr).contDiff.comp (contDiff_pi.2 fun a => hΦ.comp (hpb a))
  have hvV : ∀ q, v q ∈ V := fun q => by
    refine ⟨fun x hx => ?_, fun x y hxy => ?_⟩
    · change Φ (q.1, W.ev F hℓ 0 x.1 q.2) = 0
      rw [(mem_maps.1 (ev_mem q.2)).2.1 x.1 hx, h0 ⟨_, hx⟩]
    · change Φ (q.1, W.ev F hℓ 0 x.1 q.2) = Φ (q.1, W.ev F hℓ 0 y.1 q.2)
      rw [(mem_maps.1 (ev_mem q.2)).2.2.1 x.1 y.1 hxy]
  refine ⟨fun q => ∑ a : A.Idx, N a q + K 0 (pr (v q)), ?_, fun p f y => ?_⟩
  · refine (IsScSmooth.finsetSum hD Finset.univ fun a _ => hN a).add hD ?_
    exact IsScSmooth.comp hD (isScDomain_univ (ScBanach.const V)) (K.isScSmooth (isScDomain_univ _))
      (IsScSmooth.of_contDiffOn_finiteDimensional hD hv.contDiffOn) (mapsTo_univ _ _)
  · rw [map_add, map_sum, Finset.sum_congr rfl fun a _ => hN' a p f y, hK, hc, hpr' _ (hvV _), ← Finset.sum_add_distrib]
    simp only [v, ← smul_add, sub_add_cancel]
    rw [← Finset.sum_smul, sum_partition, one_smul]

/-! ## 4. Values in an open set -/

/-- The value at `y` is continuous in the map and in `y`. -/
theorem continuous_ev_prod (W : EndSystem X) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hℓ : 2 ≤ ℓ) :
    Continuous fun q : (W.sp F ℓ hℓ) 0 × X.S => W.ev F hℓ 0 q.2 q.1 := by
  obtain ⟨C, hC⟩ := W.exists_bound F ℓ hℓ 0
  refine continuous_iff_continuousAt.2 fun ⟨f, y⟩ => ?_
  have h1 : Tendsto (fun q : (W.sp F ℓ hℓ) 0 × X.S => W.ev F hℓ 0 q.2 (q.1 - f)) (𝓝 (f, y)) (𝓝 0) := by
    refine squeeze_zero_norm (fun q => hC (q.1 - f) q.2) ?_
    have h2 : Continuous fun q : (W.sp F ℓ hℓ) 0 × X.S => C * ‖q.1 - f‖ :=
      continuous_const.mul (continuous_norm.comp (continuous_fst.sub continuous_const))
    simpa using h2.tendsto (f, y)
  have h2 : Tendsto (fun q : (W.sp F ℓ hℓ) 0 × X.S => W.ev F hℓ 0 q.2 f) (𝓝 (f, y)) (𝓝 (W.ev F hℓ 0 y f)) :=
    ((mem_maps.1 (ev_mem f)).1.comp continuous_snd).tendsto (f, y)
  have h3 := h1.add h2
  simp only [map_sub, sub_add_cancel, zero_add] at h3
  exact h3

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem isOpen_forall_compact {Z Y T : Type*} [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace T] {K : Set Y}
    (hK : IsCompact K) {Ω : Set T} (hΩ : IsOpen Ω) {h : Z × Y → T} (hh : Continuous h) : IsOpen {z | ∀ y ∈ K, h (z, y) ∈ Ω} :=
  isOpen_iff_mem_nhds.2 fun _ hz => hK.eventually_forall_of_forall_eventually fun y hy =>
    hh.continuousAt.eventually (hΩ.mem_nhds (hz y hy))

theorem continuous_triple {Z P Y V F : Type*} [TopologicalSpace Z] [TopologicalSpace P] [TopologicalSpace Y] [TopologicalSpace V]
    [TopologicalSpace F] {χ : Y → V} (hχ : Continuous χ) {h : Z × Y → F} (hh : Continuous h) :
    Continuous fun z : (P × Z) × Y => (z.1.1, χ z.2, h (z.1.2, z.2)) :=
  (continuous_fst.comp continuous_fst).prodMk ((hχ.comp continuous_snd).prodMk
    (hh.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

/-- The pairs `(p, f)` for which `(p, χ(y), f(y))` lies in `Ω` for all `y` in the support of `χ`. -/
def valSet (W : EndSystem X) (hℓ : 2 ≤ ℓ) (χ : X.S → V) (Ω : Set (P × V × F)) : Set (P × (W.sp F ℓ hℓ) 0) :=
  {q | ∀ y ∈ tsupport χ, (q.1, χ y, W.ev F hℓ 0 y q.2) ∈ Ω}

theorem isOpen_valSet (W : EndSystem X) (hℓ : 2 ≤ ℓ) {χ : X.S → V} (hχ : Continuous χ) {Ω : Set (P × V × F)} (hΩ : IsOpen Ω) :
    IsOpen (W.valSet hℓ χ Ω) :=
  isOpen_forall_compact (isClosed_tsupport χ).isCompact hΩ (continuous_triple hχ (W.continuous_ev_prod F hℓ))

/-- **Superposition with values in an open set, on a compact part of the surface.** Let `χ : S → V` be smooth and constant near the
points of `W`, with `χ = 0` there. Let `g(p, v, x)` be smooth for `(p, v, x)` in the open set `Ω`, and `g(p, 0, x) = 0`. Then
`(p, f) ↦ g(p, χ(·), f(·))` is an sc-smooth map on the open set of the `(p, f)` with `(p, χ(y), f(y)) ∈ Ω` for `y ∈ supp χ`. -/
theorem exists_superpose_open (W : EndSystem X) (hℓ : 2 ≤ ℓ) {χ : X.S → V} (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ χ)
    (hχ0 : Disjoint (tsupport χ) W.pts) {Ω : Set (P × V × F)} (hΩ : IsOpen Ω) {g : P × V × F → G} (hg : ContDiffOn ℝ ∞ g Ω)
    (hg0 : ∀ p x, g (p, 0, x) = 0) :
    ∃ N : P × (W.sp F ℓ hℓ) 0 → (W.sp G ℓ hℓ) 0,
      IsScSmooth (E := (ScBanach.const P).prod (W.sp F ℓ hℓ)) (F := W.sp G ℓ hℓ) (W.valSet hℓ χ Ω) N ∧
      ∀ p f, (p, f) ∈ W.valSet hℓ χ Ω → ∀ y, W.ev G hℓ 0 y (N (p, f)) = g (p, χ y, W.ev F hℓ 0 y f) := by
  classical
  set D := (ScBanach.const P).prod (W.sp F ℓ hℓ)
  have hD := isScDomain_univ D
  have hU := W.isOpen_valSet (P := P) (F := F) hℓ hχ.continuous hΩ
  have hUd : IsScDomain D (W.valSet hℓ χ Ω) := by simpa only [univ_inter] using hD.inter_isOpen hU
  -- `χ` is a map in every level
  have hnear : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, χ y = 0 := fun x hx => by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => Set.disjoint_left.1 hχ0 h hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  obtain ⟨T, hT⟩ := W.exists_constOp (F := V) hℓ (V := ℝ) (fun y => (ContinuousLinearMap.id ℝ ℝ).smulRight (χ y))
    (fun v => by
      have h1 : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ fun x : V => (v : ℝ) • x := (contDiff_const_smul (v : ℝ)).contMDiff
      exact h1.comp hχ) (fun x hx => (hnear x hx).mono fun y hy => by rw [hy, (hnear x hx).self_of_nhds])
    (fun x hx => by rw [(hnear x (Or.inl hx)).self_of_nhds]; ext; simp)
    (fun x y hxy => by rw [(hnear x (Or.inr ⟨_, hxy, Sym2.mem_mk_left _ _⟩)).self_of_nhds,
      (hnear y (Or.inr ⟨_, hxy, Sym2.mem_mk_right _ _⟩)).self_of_nhds])
  -- the pair `(χ, f)`
  obtain ⟨i₁, hi₁⟩ := W.exists_clmOp hℓ (ContinuousLinearMap.inl ℝ V F)
  obtain ⟨i₂, hi₂⟩ := W.exists_clmOp hℓ (ContinuousLinearMap.inr ℝ V F)
  let j : P × (W.sp F ℓ hℓ) 0 → P × (W.sp (V × F) ℓ hℓ) 0 := fun q => (q.1, i₂ 0 q.2 + i₁ 0 (T 0 (1 : ℝ)))
  have hj : IsScSmooth (E := D) (F := (ScBanach.const P).prod (W.sp (V × F) ℓ hℓ)) univ j := by
    refine IsScSmooth.scPair hD ((ScBanach.prodFstOp (ScBanach.const P) (W.sp F ℓ hℓ)).isScSmooth hD) ?_
    refine (IsScSmooth.comp hD (isScDomain_univ _) (i₂.isScSmooth (isScDomain_univ _))
      ((ScBanach.prodSndOp (ScBanach.const P) (W.sp F ℓ hℓ)).isScSmooth hD) (mapsTo_univ _ _)).add hD ?_
    let c : (W.sp (V × F) ℓ hℓ) 0 := i₁ 0 (T 0 (1 : ℝ))
    have h1 : IsScSmooth (E := D) (F := W.sp (V × F) ℓ hℓ) univ fun _ => c := by
      refine isScSmooth_const_of_mem_smooth hD ?_
      refine (ScScale.mem_smooth_iff _).2 fun m => ⟨(i₁.comp T) m (1 : ℝ), ?_⟩
      rw [ScOperator.toBase_comm]
      exact congrArg ((i₁.comp T) 0) (by rw [ScBanach.const_toBase])
    exact h1
  have hjv : ∀ q y, W.ev (V × F) hℓ 0 y (j q).2 = (χ y, W.ev F hℓ 0 y q.2) := fun q y => by
    simp only [j]
    rw [map_add, hi₁, hi₂, hT]
    simp
  -- the map near a point
  have hloc : ∀ q₀ ∈ W.valSet hℓ χ Ω, ∃ O : Set (P × (W.sp F ℓ hℓ) 0), IsOpen O ∧ q₀ ∈ O ∧
      ∃ N : P × (W.sp F ℓ hℓ) 0 → (W.sp G ℓ hℓ) 0, IsScSmooth (E := D) (F := W.sp G ℓ hℓ) univ N ∧
        ∀ q ∈ O, ∀ y, W.ev G hℓ 0 y (N q) = g (q.1, χ y, W.ev F hℓ 0 y q.2) := fun q₀ hq₀ => by
    have hc : Continuous fun y : X.S => (q₀.1, χ y, W.ev F hℓ 0 y q₀.2) :=
      continuous_const.prodMk (hχ.continuous.prodMk (mem_maps.1 (ev_mem q₀.2)).1)
    have hK : IsCompact ((fun y : X.S => (q₀.1, χ y, W.ev F hℓ 0 y q₀.2)) '' tsupport χ) :=
      (isClosed_tsupport χ).isCompact.image hc
    obtain ⟨μ, O₁, a1, a2, a3, a4, a5, a6, -⟩ := exists_contDiff_cutoff hK.isClosed hΩ (by rintro _ ⟨y, hy, rfl⟩; exact hq₀ y hy)
    have hΦ : ContDiff ℝ ∞ fun z => μ z • g z := contDiff_cutoff_smul a1 hΩ a6 hg
    obtain ⟨N, hN, hN'⟩ := W.exists_superpose (P := P) (F := V × F) (G := G) hℓ hΦ fun _ p => by
      change μ (p, 0, 0) • g (p, 0, 0) = 0
      rw [hg0, smul_zero]
    refine ⟨W.valSet hℓ χ O₁, W.isOpen_valSet hℓ hχ.continuous a2, fun y hy => a3 ⟨y, hy, rfl⟩, fun q => N (j q),
      IsScSmooth.comp hD (isScDomain_univ _) hN hj (mapsTo_univ _ _), fun q hq y => ?_⟩
    refine (hN' (j q).1 (j q).2 y).trans ?_
    rw [hjv]
    change μ (q.1, χ y, W.ev F hℓ 0 y q.2) • g (q.1, χ y, W.ev F hℓ 0 y q.2) = _
    by_cases hy : y ∈ tsupport χ
    · rw [a5 _ (hq y hy), one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hy, hg0, smul_zero]
  have hex : ∀ q ∈ W.valSet hℓ χ Ω, ∃ v : (W.sp G ℓ hℓ) 0, ∀ y, W.ev G hℓ 0 y v = g (q.1, χ y, W.ev F hℓ 0 y q.2) := fun q hq => by
    obtain ⟨O, -, hqO, N, -, hN⟩ := hloc q hq
    exact ⟨N q, hN q hqO⟩
  let N : P × (W.sp F ℓ hℓ) 0 → (W.sp G ℓ hℓ) 0 := fun q => if hq : q ∈ W.valSet hℓ χ Ω then (hex q hq).choose else 0
  have hN : ∀ q ∈ W.valSet hℓ χ Ω, ∀ y, W.ev G hℓ 0 y (N q) = g (q.1, χ y, W.ev F hℓ 0 y q.2) := fun q hq => by
    simp only [N, dif_pos hq]; exact (hex q hq).choose_spec
  refine ⟨N, IsScSmooth.of_locally hUd fun q₀ hq₀ => ?_, fun p f hq y => hN (p, f) hq y⟩
  obtain ⟨O, hO, hqO, N₀, hN₀, hv⟩ := hloc q₀ hq₀
  refine ⟨O, hO, hqO, IsScSmooth.congr (hUd.inter_isOpen hO) (fun q hq => ev_injective fun y => ?_)
    (IsScSmooth.of_subset (hUd.inter_isOpen hO) (subset_univ _) hN₀)⟩
  rw [hv q hq.2, hN q hq.1]

end EndSystem

end SFT
