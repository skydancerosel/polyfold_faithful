import SFT.Building.IndexGlueOrbit

/-!
# The first Chern number of a map does not change under gluing

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3 and Lecture 8.

* `MapGlue`: a surface `X'` glued from `X` (`GlueGeom`), with maps `(a, u)` on `X` and `(a', u')` on `X'` with ends at periodic orbits. At a glued pair of punctures the orbits are equal, with the same
  trivialization, and the signs are opposite; at the other punctures the orbits, the trivializations and the signs of `u` and `u'` are equal.
* **`exists_c1_glue`**: let `Q` be compact and let `u` be given with trivializations at its orbits. There is a `δ > 0` such that `c₁(u') = c₁(u)` for all `(X', u')` glued from `X`, for which `u'` differs
  from `u` by at most `δ` on the part of `X` which remains.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap IsSymm IsLoopSmooth SumV sumCS SmLoop sumSmLoop)
open SFT.EndSystem.EndBundle SFT.Global SFT.Glue

noncomputable section

namespace SFT

local notation "S¹" => AddCircle (1 : ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} {a' : X'.S → ℝ} {u' : X'.S → Q}

/-! ## 1. Uniform constants -/

/-- Close points of a compact set have close complex structures. -/
theorem exists_nearK [CompactSpace Q] : ∃ δ : ℝ, 0 < δ ∧ ∀ q q' : Q, ‖Φ q - Φ q'‖ ≤ δ → NearK (𝒜.aK (Φ q)) (𝒜.aK (Φ q')) := by
  have hΦ : Continuous Φ := 𝒜.emb.contMDiff.continuous
  let T : (ι → ℝ) × (ι → ℝ) → (ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ)) := fun p => tK (𝒜.aK p.1) (𝒜.aK p.2)
  have cK : Continuous 𝒜.aK := 𝒜.contDiff_aK.continuous
  have hT : Continuous T := by
    have c1 : Continuous fun p : (ι → ℝ) × (ι → ℝ) => 𝒜.aK p.1 := cK.comp continuous_fst
    have c2 : Continuous fun p : (ι → ℝ) × (ι → ℝ) => 𝒜.aK p.2 := cK.comp continuous_snd
    exact (continuous_const (y := (1 / 2 : ℝ))).smul (((c1.clm_comp c1).clm_comp (c2.clm_comp c2)).sub (c1.clm_comp c2))
  have hc : IsCompact (range Φ ×ˢ range Φ) := (isCompact_range hΦ).prod (isCompact_range hΦ)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 (hc.uniformContinuousOn_of_continuous hT.continuousOn) 1 one_pos
  refine ⟨δ / 2, by positivity, fun q q' hq v hv h0 => ?_⟩
  have h1 := h (Φ q, Φ q') ⟨mem_range_self _, mem_range_self _⟩ (Φ q', Φ q') ⟨mem_range_self _, mem_range_self _⟩ (by
    rw [Prod.dist_eq, dist_self, dist_eq_norm]; exact max_lt (by linarith) hδ)
  rw [dist_eq_norm] at h1
  have h2 : (T (Φ q, Φ q') - T (Φ q', Φ q')) v = -v := by
    change tK (𝒜.aK (Φ q)) (𝒜.aK (Φ q')) v - tK (𝒜.aK (Φ q')) (𝒜.aK (Φ q')) v = -v
    rw [h0, tK_self hv, zero_sub]
  by_contra hne
  have h3 := (T (Φ q, Φ q') - T (Φ q', Φ q')).le_opNorm v
  rw [h2, norm_neg] at h3
  have h4 : 0 < ‖v‖ := norm_pos_iff.2 hne
  nlinarith

section Loop

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₁ : ComplexStr F} (ψ : SpecialCoord J J₁)

include 𝒜 in
/-- A small rotation moves the points of the loop little. -/
theorem exists_rot_small {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ r τ : ℝ, |τ| < η → ‖Φ (ψ.loop ((r + τ : ℝ) : S¹)) - Φ (ψ.loop (r : S¹))‖ < ε := by
  have hc : Continuous fun r : ℝ => Φ (ψ.loop (r : S¹)) := (𝒜.contDiff_loop ψ).continuous
  have hp : ∀ r : ℝ, Φ (ψ.loop ((r + 1 : ℝ) : S¹)) = Φ (ψ.loop (r : S¹)) := fun r => by
    have h := loop_add_int (ψ := ψ) r 1
    rw [Int.cast_one] at h
    rw [h]
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous hc.continuousOn) ε hε
  refine ⟨min η 1, lt_min hη one_pos, fun r τ hτ => ?_⟩
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hτ
  have e : ∀ s : ℝ, ψ.loop ((s - ⌊r⌋ : ℝ) : S¹) = ψ.loop (s : S¹) := fun s => by
    have h := loop_add_int (ψ := ψ) s (-⌊r⌋)
    rwa [Int.cast_neg, ← sub_eq_add_neg] at h
  have h3 := Int.floor_le r
  have h4 := Int.lt_floor_add_one r
  have h5 := abs_lt.1 h2
  have h6 := h (r + τ - ⌊r⌋) ⟨by linarith, by linarith⟩ (r - ⌊r⌋) ⟨by linarith, by linarith⟩ (by rw [Real.dist_eq, show r + τ - ⌊r⌋ - (r - ⌊r⌋) = τ by ring]; exact h1)
  beta_reduce at h6
  rwa [e, e, dist_eq_norm] at h6

include 𝒜 in
/-- **Close points of the embedded loop have close angles.** -/
theorem exists_angle_small {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ r r' : ℝ, ‖Φ (ψ.loop (r : S¹)) - Φ (ψ.loop (r' : S¹))‖ ≤ δ → ∃ m : ℤ, |r - r' - m| < η := by
  have hc : Continuous fun r : ℝ => Φ (ψ.loop (r : S¹)) := (𝒜.contDiff_loop ψ).continuous
  have hcS : Continuous fun s : S¹ => Φ (ψ.loop s) := by
    refine (QuotientAddGroup.isQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.2 hc
  have hinj : Injective fun s : S¹ => Φ (ψ.loop s) := 𝒜.emb.injective.comp ψ.loop_injective
  let C : Set (S¹ × S¹) := {p | η ≤ dist p.1 p.2}
  have hC : IsCompact C := (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
  have key : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ C, δ < ‖Φ (ψ.loop p.1) - Φ (ψ.loop p.2)‖ := by
    rcases C.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun p hp => absurd hp (h0 ▸ notMem_empty p)⟩
    · obtain ⟨p, hp, hm⟩ := hC.exists_isMinOn h0 (f := fun p : S¹ × S¹ => ‖Φ (ψ.loop p.1) - Φ (ψ.loop p.2)‖) ((hcS.comp continuous_fst).sub (hcS.comp continuous_snd)).norm.continuousOn
      have h1 : 0 < ‖Φ (ψ.loop p.1) - Φ (ψ.loop p.2)‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => by
        have h2 : p.1 = p.2 := hinj h
        have h3 : η ≤ dist p.1 p.2 := hp
        rw [h2, dist_self] at h3; linarith)
      exact ⟨_, half_pos h1, fun q hq => (half_lt_self h1).trans_le (hm hq)⟩
  obtain ⟨δ, h1, h2⟩ := key
  refine ⟨δ, h1, fun r r' h => ?_⟩
  have h3 : dist (r : S¹) (r' : S¹) < η := by
    by_contra h4
    exact absurd h (not_le.2 (h2 ((r : S¹), (r' : S¹)) (not_lt.1 h4)))
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq] at h3
  exact ⟨round (1⁻¹ * (r - r')), by simpa using h3⟩

end Loop

/-! ## 2. Limits of the maps -/

/-- A bound is preserved in the limit. -/
lemma UL_le {G : Type*} [NormedAddCommGroup G] {f f' : ℝ × ℝ → G} {g g' : ℝ → G} (h : UL f g) (h' : UL f' g') {δ s₀ : ℝ} (hb : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ‖f p - f' p‖ ≤ δ) (t : ℝ) : ‖g t - g' t‖ ≤ δ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, h1⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨s', h2⟩ := h' (ε / 2) (half_pos hε)
  let r := max s₀ (max s s')
  have a1 := h1 (r, t) ((le_max_left _ _).trans (le_max_right _ _))
  have a2 := h2 (r, t) ((le_max_right _ _).trans (le_max_right _ _))
  have a3 := hb (r, t) (le_max_left _ _)
  have e : g t - g' t = -(f (r, t) - g t) + (f (r, t) - f' (r, t)) + (f' (r, t) - g' t) := by abel
  rw [e]
  have b1 := norm_add_le (-(f (r, t) - g t) + (f (r, t) - f' (r, t))) (f' (r, t) - g' t)
  have b2 := norm_add_le (-(f (r, t) - g t)) (f (r, t) - f' (r, t))
  rw [norm_neg] at b2
  change ‖f (r, t) - g t‖ < _ at a1
  change ‖f' (r, t) - g' t‖ < _ at a2
  linarith

section Limits

variable (h : W.IsSmoothCylMap J.Jtilde a u)

include 𝒜 h in
/-- The map near a cylindrical end. -/
lemma ul_end {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ} {A c : ℝ} {q : ℝ → Q} (h1 : CylEndAt W J.Jtilde a u x φ A c q) : UL (fun p => Φ (u (X.polar φ p))) fun t => Φ (q t) := fun ε hε => by
  have h2 := (h1.asy_emb 𝒜 (h.eventually x).2).cls 2 0
  obtain ⟨I, hI, hIU⟩ := mem_comap.1 (tendsto_of_end le_rfl (W.w_pos 0 x) h2 (ball_mem_nhds _ hε))
  obtain ⟨s, hs⟩ := mem_atTop_sets.1 hI
  exact ⟨s, fun p hp => mem_ball_zero_iff.1 (hIU (hs p.1 hp))⟩

include 𝒜 h in
/-- **Off the punctures the map is continuous.** -/
lemma cont_emb {z : X.S} (hz : z ∉ W.Γ) : ContinuousAt (fun y => Φ (u y)) z := by
  by_cases hp : z ∈ W.pts
  · obtain ⟨φ, c, h1⟩ := h.node z hp hz
    refine continuousAt_iff_punctured_nhds.2 fun U hU => ?_
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨s, hs⟩ := ul_end 𝒜 h h1 ε hε
    exact h1.hol.eventually_of_polar_ge fun p hp => hεU (mem_ball_iff_norm.2 (hs p hp))
  · exact ContinuousAt.comp (g := Φ) 𝒜.emb.contMDiff.continuous.continuousAt (h.smooth z hp).2.continuousAt

variable (𝒪 : OrbitData W J a u)

include 𝒜 h in
lemma OrbitData.ul_loop (x : W.Γ) : UL (fun p => Φ (u (X.polar (𝒪.φ x) p))) fun t => Φ ((𝒪.ψ x).loop ((𝒪.sk x * t : ℝ) : S¹)) := by
  have h1 := ul_end 𝒜 h (𝒪.end_ x).end_
  rw [𝒪.hψ x]
  exact h1

lemma OrbitData.exists_int (x : W.Γ) : ∃ σ : ℤ, 𝒪.sk x = σ := by
  rcases (𝒪.end_ x).sign with he | he
  · exact ⟨(𝒪.P x).k, by rw [OrbitData.sk, he, one_mul]; push_cast; rfl⟩
  · exact ⟨-(𝒪.P x).k, by rw [OrbitData.sk, he]; push_cast; ring⟩

end Limits

/-! ## 3. Glued maps -/

variable {Z : Set X.S} (hZ : Z.Finite) (hd : Disjoint Z W.pts) {Z' : Set X'.S} (hZ' : Z'.Finite) (hd' : Disjoint Z' W'.pts)

/-- **A map on a surface glued from `X`.** `Z` and `Z' = pr(Z)` are additional points, one on every component without punctures. -/
structure MapGlue (𝒪 : OrbitData W J a u) (𝒪' : OrbitData W' J a' u') (𝒩 : GlueGeom X X' (W.addP hZ hd).pts (W'.addP hZ' hd').pts) : Prop where
  coord : ∀ x : W.Γ, 𝒩.φ x.1 = 𝒪.φ x
  sub : ↑𝒩.N ⊆ W.pts
  pair_Γ : ∀ z ∈ 𝒩.N, z ∈ W.Γ → 𝒩.τ z ∈ W.Γ
  pair_D : ∀ z ∈ 𝒩.N, z ∉ W.Γ → s(z, 𝒩.τ z) ∈ W.D
  orbit : ∀ x x' : W.Γ, x.1 ∈ 𝒩.N → 𝒩.τ x.1 = x'.1 → 𝒪.P x' = 𝒪.P x ∧ 𝒪.ψ x' = 𝒪.ψ x ∧ 𝒪.ε x' = -𝒪.ε x
  bij : BijOn 𝒩.pr (W.Γ \ 𝒩.N) W'.Γ
  bij_Z : BijOn 𝒩.pr Z Z'
  kept_node : ∀ z ∈ W.pts, z ∉ W.Γ → z ∉ 𝒩.N → 𝒩.pr z ∈ W'.pts ∧ 𝒩.pr z ∉ W'.Γ ∧ ContinuousAt 𝒩.pr z
  kept_Γ : ∀ (x : W.Γ) (x' : W'.Γ), x.1 ∉ 𝒩.N → 𝒩.pr x.1 = x'.1 → (𝒪'.P x' = 𝒪.P x ∧ 𝒪'.ψ x' = 𝒪.ψ x ∧ 𝒪'.ε x' = 𝒪.ε x) ∧
    ∃ ϑ s₀ : ℝ, ∀ p : ℝ × ℝ, s₀ ≤ p.1 → 𝒩.pr (X.polar (𝒩.φ x.1) p) = X'.polar (𝒪'.φ x') (p.1, p.2 + ϑ)
  /-- at the additional points `pr` is the identity in the coordinates, up to a homotopy `h_λ` -/
  kept_Z : ∀ z ∈ Z, ∃ φ', X'.IsHolChart φ' (𝒩.pr z) ∧ ∃ s₀ : ℝ, ∃ hh : ℝ × (ℝ × ℝ) → X'.S,
    (ContinuousOn hh (Icc 0 1 ×ˢ {p | s₀ ≤ p.1})) ∧ (∀ l ∈ Icc (0 : ℝ) 1, ∀ s t : ℝ, s₀ ≤ s → hh (l, (s, t + 1)) = hh (l, (s, t))) ∧
    (∀ p : ℝ × ℝ, s₀ ≤ p.1 → hh (0, p) = X'.polar φ' p) ∧ (∀ p : ℝ × ℝ, s₀ ≤ p.1 → hh (1, p) = 𝒩.pr (X.polar (𝒩.φ z) p)) ∧
    (∀ l ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, s₀ ≤ p.1 → hh (l, p) ∉ (W'.addP hZ' hd').pts) ∧
    ∀ U ∈ 𝓝 (𝒩.pr z), ∃ s₁ : ℝ, ∀ l ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → hh (l, p) ∈ U
  /-- every component contains a puncture or an additional point -/
  comp : ∀ z : X.S, ∃ x ∈ W.Γ ∪ Z, z ∈ connectedComponent x
  comp' : ∀ z : X'.S, ∃ x ∈ W'.Γ ∪ Z', z ∈ connectedComponent x

/-- **Two frames over the same loop**, one of them rotated a little: the winding number of the comparison is `0`. -/
theorem wind_same {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₁ : ComplexStr F} {P : PeriodicOrbit E Q} {ψ : SpecialCoord J J₁}
    {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀] (hP : IsReebOrbit H P) (hψ : ψ.IsFor P) {e e' : SumV F ≃L[ℝ] F₀} (he : ∀ v, e ((sumCS J₁).J v) = Complex.I • e v)
    (he' : ∀ v, e' ((sumCS J₁).J v) = Complex.I • e' v) (σ : ℤ) {η : ℝ} (hη : 0 < η) {δN : ℝ} (hN : ∀ q q' : Q, ‖Φ q - Φ q'‖ ≤ δN → NearK (𝒜.aK (Φ q)) (𝒜.aK (Φ q')))
    (hrot : ∀ r τ : ℝ, |τ| < η → ‖Φ (ψ.loop ((r + τ : ℝ) : S¹)) - Φ (ψ.loop (r : S¹))‖ < δN / 2) {ϑ : ℝ} {m : ℤ} (hm : |σ * ϑ - m| < η) :
    Wind (fun t : ℝ => cdet (cmp ((e : SumV F →L[ℝ] F₀) ∘L oL 𝒜 P ψ (σ * t)) (𝒜.aK (Φ (ψ.loop ((σ * t : ℝ) : S¹)))) (𝒜.aK (Φ (ψ.loop ((σ * t + σ * ϑ : ℝ) : S¹))))
      (oG 𝒜 P ψ (σ * t + σ * ϑ) ∘L (e'.symm : F₀ →L[ℝ] SumV F)))) 0 := by
  have hr : Continuous fun t : ℝ => (σ * t + σ * ϑ : ℝ) := by fun_prop
  have hr1 : ∀ t : ℝ, (σ * (t + 1) + σ * ϑ : ℝ) = σ * t + σ * ϑ + σ := fun t => by ring
  let G₂ : ℝ → F₀ →L[ℝ] ℝ × (ι → ℝ) := fun t => oG 𝒜 P ψ (σ * t + σ * ϑ) ∘L (e'.symm : F₀ →L[ℝ] SumV F)
  have hG₂ : ∀ t, IsRf (𝒜.aK (Φ (ψ.loop ((σ * t + σ * ϑ : ℝ) : S¹)))) (G₂ t) := fun t => by
    refine ⟨(isLf_oL 𝒜 hP hψ he' _).cube, fun v => ?_, (oG_injective 𝒜 _).comp e'.symm.injective⟩
    change 𝒜.aK _ (oG 𝒜 P ψ _ (e'.symm v)) = oG 𝒜 P ψ _ (e'.symm (Complex.I • v))
    rw [oK_eq 𝒜 hP hψ]
    change oG 𝒜 P ψ _ ((sumCS J₁).J (oL 𝒜 P ψ _ (oG 𝒜 P ψ _ (e'.symm v)))) = _
    rw [oL_oG 𝒜 hP hψ]
    congr 1
    exact e'.injective (by rw [he', e'.apply_symm_apply, e'.apply_symm_apply])
  have w0 : Wind (fun t : ℝ => cdet (cmp ((e' : SumV F →L[ℝ] F₀) ∘L oL 𝒜 P ψ (σ * t + σ * ϑ)) (𝒜.aK (Φ (ψ.loop ((σ * t + σ * ϑ : ℝ) : S¹))))
      (𝒜.aK (Φ (ψ.loop ((σ * t + σ * ϑ : ℝ) : S¹)))) (G₂ t))) 0 := by
    refine (Wind.const one_ne_zero).congr fun t => ?_
    rw [← cdet_id (F₀ := F₀)]
    congr 1
    ext1 v
    change v = e' (oL 𝒜 P ψ _ (tK _ _ (G₂ t v)))
    rw [tK_self ((hG₂ t).sq v)]
    change v = e' (oL 𝒜 P ψ _ (oG 𝒜 P ψ _ (e'.symm v)))
    rw [oL_oG 𝒜 hP hψ, e'.apply_symm_apply]
  have key := wind_rot 𝒜 hP hψ (K' := fun t => 𝒜.aK (Φ (ψ.loop ((σ * t + σ * ϑ : ℝ) : S¹)))) (G' := G₂) ((𝒜.contDiff_aK.comp (𝒜.contDiff_loop ψ)).continuous.comp hr)
    (((contDiff_oG (P := P) (ψ := ψ) 𝒜).continuous.comp hr).clm_comp continuous_const) (fun t => by rw [hr1, loop_add_int]) (fun t => by simp only [G₂]; rw [hr1, oG_add_int 𝒜 hP hψ]) hG₂
    he' he σ (η := η) (fun τ hτ t => hN _ _ (by
      have b1 := (hrot (σ * t) τ hτ).le
      have b2 := (hrot (σ * t) (σ * ϑ - m) hm).le
      have e3 : (σ * t + (σ * ϑ - m) : ℝ) = σ * t + σ * ϑ + (-m : ℤ) := by push_cast; ring
      rw [e3, loop_add_int] at b2
      have e : ∀ v w z : ι → ℝ, v - w = (v - z) - (w - z) := fun v w z => by abel
      rw [e _ _ (Φ (ψ.loop ((σ * t : ℝ) : S¹)))]
      exact (norm_sub_le _ _).trans (by linarith))) (τ₀ := σ * ϑ) (τ₁ := 0) m 0 hm (by rw [Int.cast_zero, sub_zero, abs_zero]; exact hη) w0
  exact key.congr fun t => by rw [add_zero]

/-- The middle circle of a neck. -/
lemma mid_spec_aux {W : EndSystem X} {W' : EndSystem X'} (𝒩 : GlueGeom X X' W.pts W'.pts) {F F₀ : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F₀] [NormedSpace ℂ F₀]
    [FiniteDimensional ℂ F₀] {B' : W'.EndBundle F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {𝓕' : B'.PunctureFrames A'} (𝒢' : GlobalFrame F₀ 𝓕') {z : X.S} (hz : z ∈ 𝒩.N) :
    (Continuous fun t => B'.K (𝒩.mid z t)) ∧ (Continuous fun t => 𝒢'.G (𝒩.mid z t)) ∧ (∀ t, 𝒩.mid z (t + 1) = 𝒩.mid z t) ∧ ∀ t, 𝒩.mid z t ∉ W'.pts := by
  have hm : 𝒩.S₀ ≤ 𝒩.m z := by have := 𝒩.hm z hz; linarith
  have h1 : ∀ t : ℝ, _ := fun t => 𝒩.smooth_neck z hz (𝒩.m z, t) hm le_rfl
  have c := continuous_circle (f := 𝒩.pr) (fun t => 𝒩.target z hz (𝒩.m z, t) hm) fun t => (h1 t).1.continuousAt
  exact ⟨continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := B'.K) (B'.K_coeff.smooth _ (h1 t).2).continuousAt c.continuousAt,
    continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := 𝒢'.G) (𝒢'.G_coeff.smooth _ (h1 t).2).continuousAt c.continuousAt, fun t => GlueGeom.per_pr _ _, fun t => (h1 t).2⟩

/-- **The first Chern number does not change under gluing**, if the map changes little. -/
theorem exists_c1_glue [CompactSpace Q] [Nonempty X.S] (𝒪 : OrbitData W J a u) (h : W.IsSmoothCylMap J.Jtilde a u) : ∃ δ : ℝ, 0 < δ ∧
    ∀ {X' : NodedSurface} [Nonempty X'.S] {W' : EndSystem X'} {a' : X'.S → ℝ} {u' : X'.S → Q} (𝒪' : OrbitData W' J a' u') (h' : W'.IsSmoothCylMap J.Jtilde a' u')
      {Z : Set X.S} (hZ : Z.Finite) (hd : Disjoint Z W.pts) {Z' : Set X'.S} (hZ' : Z'.Finite) (hd' : Disjoint Z' W'.pts) (𝒩 : GlueGeom X X' (W.addP hZ hd).pts (W'.addP hZ' hd').pts),
      MapGlue hZ hd hZ' hd' 𝒪 𝒪' 𝒩 → (∀ y ∉ (W.addP hZ hd).pts, ‖Φ (u y) - Φ (u' (𝒩.prT y))‖ ≤ δ) → 𝒪.c1 𝒜 h = 𝒪'.c1 𝒜 h' := by
  classical
  have : Finite W.Γ := W.finite
  obtain ⟨δN, hδN, hN⟩ := exists_nearK (Φ := Φ) 𝒜
  choose η hη hrot using fun x : W.Γ => exists_rot_small 𝒜 (𝒪.ψ x) (half_pos hδN)
  choose δA hδA hang using fun x : W.Γ => exists_angle_small 𝒜 (𝒪.ψ x) (hη x)
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δN / 2 ∧ ∀ x, 2 * δ ≤ δA x := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x, δ < δA x / 2 := Filter.eventually_all.2 fun x => nhdsWithin_le_nhds (gt_mem_nhds (half_pos (hδA x)))
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < δN / 2 := nhdsWithin_le_nhds (gt_mem_nhds (half_pos hδN))
    obtain ⟨δ, ⟨a1, a2⟩, a3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨δ, a3, a2.le, fun x => by linarith [a1 x]⟩
  refine ⟨δ, hδ, fun {X'} _ {W'} {a'} {u'} 𝒪' h' {Z} hZ hd {Z'} hZ' hd' 𝒩 M hcl => ?_⟩
  have hNn : ∀ q q' : Q, ‖Φ q - Φ q'‖ ≤ δ → NearK (𝒜.aK (Φ q)) (𝒜.aK (Φ q')) := fun q q' hq => hN q q' (by linarith)
  -- the frames
  choose φ' hφ' s' hh q1 q2 q3 q4 q5 q6 using M.kept_Z
  let φZ' : X'.S → OpenPartialHomeomorph X'.S ℂ := fun z' => if hz : ∃ z, ∃ _ : z ∈ Z, 𝒩.pr z = z' then φ' hz.choose hz.choose_spec.choose else (X'.exists_isHolChart z').choose
  have hφZ' : ∀ z (hz : z ∈ Z), φZ' (𝒩.pr z) = φ' z hz := fun z hz => by
    have h1 : ∃ w, ∃ _ : w ∈ Z, 𝒩.pr w = 𝒩.pr z := ⟨z, hz, rfl⟩
    have h2 : h1.choose = z := M.bij_Z.injOn h1.choose_spec.choose hz h1.choose_spec.choose_spec
    simp only [φZ', dif_pos h1]
    congr 1
  have hZc' : ∀ z' ∈ Z', X'.IsHolChart (φZ' z') z' := fun z' hz' => by
    obtain ⟨z, hz, rfl⟩ := M.bij_Z.surjOn hz'
    rw [hφZ' z hz]; exact hφ' z hz
  have hZc : ∀ z ∈ Z, X.IsHolChart (𝒩.φ z) z := fun z hz => 𝒩.hol z (Or.inl (Or.inr hz))
  obtain ⟨T⟩ : Nonempty (∀ x, 𝒪.FrameL 𝒜 h hZ hd 𝒩.φ x) := ⟨fun x => (𝒪.exists_frameL 𝒜 h hZ hd hZc x).some⟩
  obtain ⟨T'⟩ : Nonempty (∀ x, 𝒪'.FrameL 𝒜 h' hZ' hd' φZ' x) := ⟨fun x => (𝒪'.exists_frameL 𝒜 h' hZ' hd' hZc' x).some⟩
  let _ : Fintype (W.addP hZ hd).Γ := (W.addP hZ hd).finite.fintype
  let _ : Fintype (W'.addP hZ' hd').Γ := (W'.addP hZ' hd').finite.fintype
  have hV := values_addP hZ hd (values_mapBundle 𝒜 h)
  have hV' := values_addP hZ' hd' (values_mapBundle 𝒜 h')
  let 𝒢 := (hV.exists_globalFrame (𝒪.framesL 𝒜 h hZ hd T) M.comp).some
  let 𝒢' := (hV'.exists_globalFrame (𝒪'.framesL 𝒜 h' hZ' hd' T') M.comp').some
  rw [𝒪.c1_eq_framesL 𝒜 h hZ hd M.comp T 𝒢, 𝒪'.c1_eq_framesL 𝒜 h' hZ' hd' M.comp' T' 𝒢']
  -- the points
  have ptsΓ : ∀ {x}, x ∈ W.Γ → x ∈ (W.addP hZ hd).pts := fun hx => Or.inl (Or.inl hx)
  have ptsP : ∀ {z}, z ∈ (W.addP hZ hd).pts → z ∉ (W.addP hZ hd).Γ → z ∈ W.pts ∧ z ∉ W.Γ := fun hz hz' => node_addP hZ hd hz hz'
  have ptsW : ∀ {z}, z ∈ W.pts → z ∈ (W.addP hZ hd).pts := fun {z} hz => hz.elim (fun h1 => Or.inl (Or.inl h1)) Or.inr
  have ptsW' : ∀ {z}, z ∈ W'.pts → z ∈ (W'.addP hZ' hd').pts := fun {z} hz => hz.elim (fun h1 => Or.inl (Or.inl h1)) Or.inr
  have NnZ : ∀ {z}, z ∈ 𝒩.N → z ∉ Z := fun hz hz' => disjoint_left.1 hd hz' (M.sub hz)
  have NΓ : ∀ x : (W.addP hZ hd).Γ, x.1 ∈ 𝒩.N → x.1 ∈ W.Γ := fun x hx => x.2.resolve_right (NnZ hx)
  -- the limits of the closeness
  have cl_mid : ∀ z ∈ 𝒩.N, ∀ g : ℝ → ι → ℝ, UL (fun p => Φ (u (X.polar (𝒩.φ z) p))) g → ∀ t, ‖g t - Φ (u' (𝒩.mid z t))‖ ≤ δ := fun z hz g hg t => by
    obtain ⟨s, hs⟩ := (𝒩.hol z (𝒩.sub hz)).exists_polar_mem (EndSystem.eventually_ne_notMem (W := W.addP hZ hd) z)
    refine UL_le (f' := fun p => Φ (u' (𝒩.mid z p.2))) hg (UL.const fun t => Φ (u' (𝒩.mid z t))) (s₀ := max s (𝒩.m z)) (fun p hp => ?_) t
    have h1 := hcl _ (hs p ((le_max_left _ _).trans hp)).2
    rwa [𝒩.prT_deep hz ((le_max_right _ _).trans hp)] at h1
  have cl_kept : ∀ x ∈ (W.addP hZ hd).pts, x ∉ 𝒩.N → ∀ (φ' : OpenPartialHomeomorph X'.S ℂ) (ϑ s₀ : ℝ), (∀ p : ℝ × ℝ, s₀ ≤ p.1 → 𝒩.pr (X.polar (𝒩.φ x) p) = X'.polar φ' (p.1, p.2 + ϑ)) →
      ∀ g g' : ℝ → ι → ℝ, UL (fun p => Φ (u (X.polar (𝒩.φ x) p))) g → UL (fun p => Φ (u' (X'.polar φ' p))) g' → ∀ t, ‖g t - g' (t + ϑ)‖ ≤ δ := fun x hx hxN φ' ϑ s₀ h1 g g' hg hg' t => by
    obtain ⟨s, hs⟩ := (𝒩.hol x hx).exists_polar_mem (EndSystem.eventually_ne_notMem (W := W.addP hZ hd) x)
    obtain ⟨s₁, hs₁⟩ := (𝒩.hol x hx).exists_polar_nhds (𝒩.prT_near hx hxN)
    refine UL_le hg (hg'.shift ϑ) (s₀ := max s (max s₁ s₀)) (fun p hp => ?_) t
    have h2 := hcl _ (hs p ((le_max_left _ _).trans hp)).2
    have h3 : 𝒩.prT (X.polar (𝒩.φ x) p) = X'.polar φ' (p.1, p.2 + ϑ) := (hs₁ p ((le_max_left _ _).trans ((le_max_right _ _).trans hp))).2.trans (h1 p ((le_max_right _ _).trans ((le_max_right _ _).trans hp)))
    rwa [h3] at h2
  have ulΓ : ∀ x : W.Γ, UL (fun p => Φ (u (X.polar (𝒩.φ x.1) p))) fun t => Φ ((𝒪.ψ x).loop ((𝒪.sk x * t : ℝ) : S¹)) := fun x => by rw [M.coord]; exact 𝒪.ul_loop 𝒜 h x
  -- the limits of the complex structures
  have KΓ : ∀ (x : (W.addP hZ hd).Γ) (hx : x.1 ∈ W.Γ) (t : ℝ), (T x).G₀ t ∘L ((sumCS (stdCS (n - 1))).J ∘L (T x).L₀ t) = 𝒜.aK (Φ ((𝒪.ψ ⟨x.1, hx⟩).loop ((𝒪.sk ⟨x.1, hx⟩ * t : ℝ) : S¹))) := fun x hx t => by
    obtain ⟨-, h1, h2⟩ := (T x).spec_Γ hx
    rw [h1, h2, oK_eq 𝒜 (𝒪.end_ ⟨x.1, hx⟩).reeb (𝒪.isFor ⟨x.1, hx⟩)]
  have KΓ' : ∀ (x : (W'.addP hZ' hd').Γ) (hx : x.1 ∈ W'.Γ) (t : ℝ), (T' x).G₀ t ∘L ((sumCS (stdCS (n - 1))).J ∘L (T' x).L₀ t) = 𝒜.aK (Φ ((𝒪'.ψ ⟨x.1, hx⟩).loop ((𝒪'.sk ⟨x.1, hx⟩ * t : ℝ) : S¹))) := fun x hx t => by
    obtain ⟨-, h1, h2⟩ := (T' x).spec_Γ hx
    rw [h1, h2, oK_eq 𝒜 (𝒪'.end_ ⟨x.1, hx⟩).reeb (𝒪'.isFor ⟨x.1, hx⟩)]
  have disjZ' : ∀ {z}, z ∈ W'.pts → z ∉ Z' := fun hz hz' => disjoint_left.1 hd' hz' hz
  have ecx : ∀ (x) (v : SumV (GWMemoir.StdE (n - 1))), 𝒢.e x ((sumCS (stdCS (n - 1))).J v) = Complex.I • 𝒢.e x v := fun x v => by
    have h1 := 𝒢.e_cplx x v
    rw [show ((𝒪.framesL 𝒜 h hZ hd T).Φ x).J₀ = sumCS (stdCS (n - 1)) from (T x).J_eq] at h1; exact h1
  have ecx' : ∀ (x) (v : SumV (GWMemoir.StdE (n - 1))), 𝒢'.e x ((sumCS (stdCS (n - 1))).J v) = Complex.I • 𝒢'.e x v := fun x v => by
    have h1 := 𝒢'.e_cplx x v
    rw [show ((𝒪'.framesL 𝒜 h' hZ' hd' T').Φ x).J₀ = sumCS (stdCS (n - 1)) from (T' x).J_eq] at h1; exact h1
  refine GlueBundle.chern_glue (𝒩 := 𝒩) (K₀ := fun x t => (T x).G₀ t ∘L ((sumCS (stdCS (n - 1))).J ∘L (T x).L₀ t)) (G₀ := fun x => (T x).G₀) (L₀ := fun x => (T x).L₀)
    (K₀' := fun x t => (T' x).G₀ t ∘L ((sumCS (stdCS (n - 1))).J ∘L (T' x).L₀ t)) (G₀' := fun x => (T' x).G₀) (L₀' := fun x => (T' x).L₀) ?_ hV hV'
  have hbij : BijOn 𝒩.pr ((W.addP hZ hd).Γ \ 𝒩.N) (W'.addP hZ' hd').Γ := by
    have e : (W.addP hZ hd).Γ \ 𝒩.N = (W.Γ \ 𝒩.N) ∪ Z := by
      ext z
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr h1
      · rintro (h1 | h1)
        · exact ⟨Or.inl h1.1, h1.2⟩
        · exact ⟨Or.inr h1, fun h2 => NnZ h2 h1⟩
    rw [e]
    refine M.bij.union M.bij_Z ?_
    rintro z (hz | hz) w (hw | hw) hzw
    · exact M.bij.injOn hz hw hzw
    · exact absurd (hzw ▸ M.bij_Z.mapsTo hw) (disjZ' (Or.inl (M.bij.mapsTo hz)))
    · exact absurd (hzw ▸ M.bij_Z.mapsTo hz) (disjZ' (Or.inl (M.bij.mapsTo hw)))
    · exact M.bij_Z.injOn hz hw hzw
  have nearΓ : ∀ x : W.Γ, x.1 ∈ 𝒩.N → ∀ t, ‖Φ ((𝒪.ψ x).loop ((𝒪.sk x * t : ℝ) : S¹)) - Φ (u' (𝒩.mid x.1 t))‖ ≤ δ := fun x hx t => cl_mid x.1 hx _ (ulΓ x) t
  refine
    { lim := fun x => (T x).lim
      lim' := fun x => (T' x).lim
      coord := fun x => ?_
      near := fun y hy => hNn _ _ (hcl y hy)
      near_mid := fun x hx t => ?_
      near_node := fun z hz hΓ hN t => ?_
      near_kept := fun z hz hΓ hN => ?_
      pair_Γ := fun z hz hΓ => Or.inl (M.pair_Γ z hz (hΓ.resolve_right (NnZ hz)))
      pair_D := fun z hz hΓ => M.pair_D z hz fun h1 => hΓ (Or.inl h1)
      matched := fun x x' hx hxx k hk => ?_
      bij := hbij
      kept_node := fun z hz hΓ hN => ?_
      kept_Γ := fun x x' hx hxx => ?_ }
  · by_cases hx : x.1 ∈ W.Γ
    · exact (M.coord ⟨x.1, hx⟩).trans ((T x).spec_Γ hx).1.symm
    · exact ((T x).spec_Z (x.2.resolve_left hx)).1.symm
  · have hxΓ := NΓ x hx
    rw [KΓ x hxΓ]
    exact hNn _ _ (nearΓ ⟨x.1, hxΓ⟩ hx t)
  · have h1 := cont_emb 𝒜 h (ptsP hz hΓ).2
    exact hNn _ _ (cl_mid z hN (fun _ => Φ (u z)) (ul_of_tendsto (𝒩.hol z hz) (h1.tendsto.mono_left nhdsWithin_le_nhds)) t)
  · obtain ⟨h0, h0'⟩ := ptsP hz hΓ
    obtain ⟨h1, h2, h3⟩ := M.kept_node z h0 h0' hN
    have c1 := cont_emb 𝒜 h h0'
    have c2 : ContinuousAt (fun y => Φ (u' (𝒩.pr y))) z := ContinuousAt.comp (g := fun y => Φ (u' y)) (cont_emb 𝒜 h' h2) h3
    obtain ⟨s, hs⟩ := (𝒩.hol z hz).exists_polar_mem (EndSystem.eventually_ne_notMem (W := W.addP hZ hd) z)
    obtain ⟨s₁, hs₁⟩ := (𝒩.hol z hz).exists_polar_nhds (𝒩.prT_near hz hN)
    refine hNn _ _ (UL_le (ul_of_tendsto (𝒩.hol z hz) (c1.tendsto.mono_left nhdsWithin_le_nhds)) (ul_of_tendsto (𝒩.hol z hz) (c2.tendsto.mono_left nhdsWithin_le_nhds)) (s₀ := max s s₁) (fun p hp => ?_) 0)
    have h4 := hcl _ (hs p ((le_max_left _ _).trans hp)).2
    rwa [show 𝒩.prT (X.polar (𝒩.φ z) p) = 𝒩.pr (X.polar (𝒩.φ z) p) from (hs₁ p ((le_max_right _ _).trans hp)).2] at h4
  · -- the matched frames at a glued pair
    have hxΓ := NΓ x hx
    have hxN' : x'.1 ∈ 𝒩.N := hxx ▸ 𝒩.τ_mem x.1 hx
    have hxΓ' := NΓ x' hxN'
    obtain ⟨o1, o2, o3⟩ := M.orbit ⟨x.1, hxΓ⟩ ⟨x'.1, hxΓ'⟩ hx hxx
    obtain ⟨σ, hσ⟩ := 𝒪.exists_int ⟨x.1, hxΓ⟩
    have hsk : 𝒪.sk ⟨x'.1, hxΓ'⟩ = -σ := by rw [← hσ, OrbitData.sk, OrbitData.sk, o1, o3]; ring
    have hP := (𝒪.end_ ⟨x.1, hxΓ⟩).reeb
    have hψ := 𝒪.isFor ⟨x.1, hxΓ⟩
    obtain ⟨-, -, f1⟩ := (T x).spec_Γ hxΓ
    obtain ⟨-, -, f2⟩ := (T x').spec_Γ hxΓ'
    have e2 : ∀ t : ℝ, 𝒪.sk ⟨x'.1, hxΓ'⟩ * (𝒩.θ x.1 - t) = σ * t + -(σ * 𝒩.θ x.1) := fun t => by rw [hsk]; ring
    have hmid : 𝒩.mid x'.1 (𝒩.θ x.1 - 0) = 𝒩.mid x.1 0 := by
      rw [GlueGeom.mid, GlueGeom.mid, 𝒩.neck x.1 hx, ← hxx, 𝒩.m_τ x.1 hx]
    have a1 := nearΓ ⟨x.1, hxΓ⟩ hx 0
    have a2 := nearΓ ⟨x'.1, hxΓ'⟩ hxN' (𝒩.θ x.1 - 0)
    rw [hmid, e2, o2] at a2
    rw [hσ] at a1
    obtain ⟨m, hm⟩ := hang ⟨x.1, hxΓ⟩ (σ * 0 + -(σ * 𝒩.θ x.1)) (σ * 0) (by
      have e : ∀ v w z : ι → ℝ, v - w = (v - z) - (w - z) := fun v w z => by abel
      rw [e _ _ (Φ (u' (𝒩.mid x.1 0)))]
      exact (norm_sub_le _ _).trans ((add_le_add a2 a1).trans (by linarith [hδ2 ⟨x.1, hxΓ⟩])))
    have hm' : |-(σ * 𝒩.θ x.1) - m| < η ⟨x.1, hxΓ⟩ := by convert hm using 2; ring
    obtain ⟨-, c1, c2, c3, c4⟩ : True ∧ (Continuous fun t => ((mapBundle 𝒜 h').addP hZ' hd').K (𝒩.mid x.1 t)) ∧ (Continuous fun t => 𝒢'.G (𝒩.mid x.1 t)) ∧ (∀ t, 𝒩.mid x.1 (t + 1) = 𝒩.mid x.1 t) ∧ ∀ t, 𝒩.mid x.1 t ∉ (W'.addP hZ' hd').pts :=
      ⟨trivial, mid_spec_aux 𝒩 𝒢' hx⟩
    have key := wind_rot 𝒜 hP hψ (K' := fun t => ((mapBundle 𝒜 h').addP hZ' hd').K (𝒩.mid x.1 t)) (G' := fun t => 𝒢'.G (𝒩.mid x.1 t)) c1 c2 (fun t => by rw [c3]) (fun t => by rw [c3]) (fun t => isRf_G 𝒢'.toSurfFrame (c4 t))
      (ecx x) (ecx x') σ (η := η ⟨x.1, hxΓ⟩) (fun τ hτ t => hN _ _ (by
        have b1 := (hrot ⟨x.1, hxΓ⟩ (σ * t) τ hτ).le
        have b2 := nearΓ ⟨x.1, hxΓ⟩ hx t
        rw [hσ] at b2
        have e : ∀ v w z : ι → ℝ, v - w = (v - z) + (z - w) := fun v w z => by abel
        rw [e _ _ (Φ ((𝒪.ψ ⟨x.1, hxΓ⟩).loop ((σ * t : ℝ) : S¹)))]
        exact (norm_add_le _ _).trans (by linarith))) (τ₀ := 0) (τ₁ := -(σ * 𝒩.θ x.1)) 0 m (by rw [Int.cast_zero, sub_zero, abs_zero]; exact hη _) hm' (k := k) (hk.congr fun t => by
        beta_reduce
        rw [KΓ x hxΓ, f1, hσ, add_zero]; rfl)
    refine key.congr fun t => ?_
    beta_reduce
    rw [KΓ x' hxΓ', f2]
    beta_reduce
    rw [e2, o1, o2]; rfl
  · obtain ⟨h0, h0'⟩ := ptsP hz hΓ
    obtain ⟨h1, h2, h3⟩ := M.kept_node z h0 h0' hN
    exact ⟨ptsW' h1, fun h4 => h4.elim h2 (disjZ' h1), h3⟩
  · by_cases hxΓ : x.1 ∈ W.Γ
    · -- a puncture
      have hxΓ' : x'.1 ∈ W'.Γ := hxx ▸ M.bij.mapsTo ⟨hxΓ, hx⟩
      obtain ⟨⟨o1, o2, o3⟩, ϑ, s₀, h1⟩ := M.kept_Γ ⟨x.1, hxΓ⟩ ⟨x'.1, hxΓ'⟩ hx hxx
      obtain ⟨i1, i2, i3⟩ := (T' x').spec_Γ hxΓ'
      obtain ⟨-, -, f1⟩ := (T x).spec_Γ hxΓ
      obtain ⟨σ, hσ⟩ := 𝒪.exists_int ⟨x.1, hxΓ⟩
      have hsk : 𝒪'.sk ⟨x'.1, hxΓ'⟩ = σ := by rw [← hσ, OrbitData.sk, OrbitData.sk, o1, o3]
      have hP := (𝒪.end_ ⟨x.1, hxΓ⟩).reeb
      have hψ := 𝒪.isFor ⟨x.1, hxΓ⟩
      have hpt := (𝒩.hol x.1 (ptsΓ hxΓ)).exists_polar_mem (EndSystem.eventually_ne_notMem (W := W.addP hZ hd) x.1)
      obtain ⟨s₂, hs₂⟩ := hpt
      obtain ⟨s₃, hs₃⟩ := (𝒩.hol x.1 (ptsΓ hxΓ)).exists_polar_nhds (𝒩.prT_near (ptsΓ hxΓ) hx)
      have b0 : ∀ p : ℝ × ℝ, max s₀ (max s₂ s₃) ≤ p.1 → 𝒩.prT (X.polar (𝒩.φ x.1) p) = 𝒩.pr (X.polar (𝒩.φ x.1) p) := fun p hp => (hs₃ p ((le_max_right _ _).trans ((le_max_right _ _).trans hp))).2
      have b1 : ∀ p : ℝ × ℝ, max s₀ (max s₂ s₃) ≤ p.1 → expPolar p ∈ (𝒩.φ x.1).target ∧ X.polar (𝒩.φ x.1) p ∉ (W.addP hZ hd).pts := fun p hp => hs₂ p ((le_max_left _ _).trans ((le_max_right _ _).trans hp))
      refine ⟨ϑ, max s₀ (max s₂ s₃), fun q => 𝒩.prT (X.polar (𝒩.φ x.1) q.2), fun q hq => ?_, fun l _ s t _ => congrArg 𝒩.prT (X.polar_add_one _ s t), fun p hp => (b0 p hp).trans ((h1 p ((le_max_left _ _).trans hp)).trans
        (by rw [show ((𝒪'.framesL 𝒜 h' hZ' hd' T').Φ x').φ = _ from i1])), fun p hp => b0 p hp, fun l _ p hp => ⟨(𝒩.smooth_prT (b1 p hp).2).2, hNn _ _ (hcl _ (b1 p hp).2)⟩, ?_⟩
      · refine ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := 𝒩.prT) (𝒩.smooth_prT (b1 q.2 hq.2).2).1.continuousAt (ContinuousAt.comp (g := X.polar (𝒩.φ x.1)) (continuousAt_polar (b1 q.2 hq.2).1) continuousAt_snd))
      have a1 := cl_kept x.1 (ptsΓ hxΓ) hx (𝒪'.φ ⟨x'.1, hxΓ'⟩) ϑ s₀ h1 _ _ (ulΓ ⟨x.1, hxΓ⟩) (𝒪'.ul_loop 𝒜 h' ⟨x'.1, hxΓ'⟩) 0
      rw [hσ, hsk, o2, zero_add] at a1
      obtain ⟨m, hm⟩ := hang ⟨x.1, hxΓ⟩ (σ * ϑ) (σ * 0) (by rw [norm_sub_rev]; linarith [hδ2 ⟨x.1, hxΓ⟩])
      rw [mul_zero, sub_zero] at hm
      have e1 : ∀ t : ℝ, σ * (t + ϑ) = σ * t + σ * ϑ := fun t => mul_add _ _ _
      have key := wind_same 𝒜 hP hψ (e := 𝒢.e x) (e' := 𝒢'.e x') (ecx x) (ecx' x') σ (hη ⟨x.1, hxΓ⟩) hN (hrot ⟨x.1, hxΓ⟩) hm
      refine key.congr fun t => ?_
      beta_reduce
      rw [KΓ x hxΓ, KΓ' x' hxΓ', f1, i2]
      beta_reduce
      rw [hσ, hsk, o1, o2, e1]; rfl
    · -- an additional point
      have hxZ : x.1 ∈ Z := x.2.resolve_left hxΓ
      have hxZ' : x'.1 ∈ Z' := hxx ▸ M.bij_Z.mapsTo hxZ
      obtain ⟨-, j1, j2, j3⟩ := (T x).spec_Z hxZ
      obtain ⟨i1, i2, i3, i4⟩ := (T' x').spec_Z hxZ'
      have hφ2 : ((𝒪'.framesL 𝒜 h' hZ' hd' T').Φ x').φ = φ' x.1 hxZ := i1.trans (by rw [← hxx, hφZ' x.1 hxZ])
      have c1 := cont_emb 𝒜 h hxΓ
      have c2 : ContinuousAt (fun y => Φ (u' y)) (𝒩.pr x.1) := by rw [hxx]; exact cont_emb 𝒜 h' fun h4 => disjZ' (Or.inl h4) hxZ'
      have hxp : x.1 ∈ (W.addP hZ hd).pts := Or.inl x.2
      have cpr : Tendsto (fun p : ℝ × ℝ => 𝒩.pr (X.polar (𝒩.φ x.1) p)) (comap Prod.fst atTop) (𝓝 (𝒩.pr x.1)) := fun U hU => by
        obtain ⟨s₁, hs₁⟩ := q6 x.1 hxZ U hU
        exact mem_comap.2 ⟨Ici (max s₁ (s' x.1 hxZ)), Ici_mem_atTop _, fun p hp => by
          have := hs₁ 1 (right_mem_Icc.2 zero_le_one) p ((le_max_left _ _).trans hp)
          rwa [q4 x.1 hxZ p ((le_max_right _ _).trans hp)] at this⟩
      have ulc : ∀ {G : Type} [NormedAddCommGroup G] (f : ℝ × ℝ → G) (b : G), Tendsto f (comap Prod.fst atTop) (𝓝 b) → UL f fun _ => b := fun f b hf ε hε => by
        obtain ⟨I, hI, hIU⟩ := mem_comap.1 (hf (ball_mem_nhds _ hε))
        obtain ⟨s, hs⟩ := mem_atTop_sets.1 hI
        exact ⟨s, fun p hp => mem_ball_iff_norm.1 (hIU (hs p.1 hp))⟩
      obtain ⟨s₂, hs₂⟩ := (𝒩.hol x.1 hxp).exists_polar_mem (EndSystem.eventually_ne_notMem (W := W.addP hZ hd) x.1)
      have a1 : ‖Φ (u x.1) - Φ (u' (𝒩.pr x.1))‖ ≤ δ := by
        obtain ⟨s₃, hs₃⟩ := (𝒩.hol x.1 hxp).exists_polar_nhds (𝒩.prT_near hxp hx)
        refine UL_le (ul_of_tendsto (𝒩.hol _ hxp) (c1.tendsto.mono_left nhdsWithin_le_nhds)) (ulc _ _ (c2.tendsto.comp cpr)) (s₀ := max s₂ s₃) (fun p hp => ?_) 0
        have h4 := hcl _ (hs₂ p ((le_max_left _ _).trans hp)).2
        rwa [show 𝒩.prT (X.polar (𝒩.φ x.1) p) = 𝒩.pr (X.polar (𝒩.φ x.1) p) from (hs₃ p ((le_max_right _ _).trans hp)).2] at h4
      -- near `x` the structures are close
      obtain ⟨s₄, hs₄⟩ := ul_of_tendsto (𝒩.hol _ hxp) (c1.tendsto.mono_left nhdsWithin_le_nhds) (δN / 4) (by positivity)
      obtain ⟨s₅, hs₅⟩ := q6 x.1 hxZ _ (c2 (ball_mem_nhds _ (show 0 < δN / 4 by positivity)))
      set r₀ := max (s' x.1 hxZ) (max s₄ s₅)
      refine ⟨0, r₀, hh x.1 hxZ, (q1 x.1 hxZ).mono (prod_mono le_rfl fun p (hp : r₀ ≤ p.1) => show s' x.1 hxZ ≤ p.1 from (le_max_left _ _).trans hp), fun l hl s t hs => q2 x.1 hxZ l hl s t ((le_max_left _ _).trans hs), fun p hp => ?_, fun p hp => q4 x.1 hxZ p ((le_max_left _ _).trans hp),
        fun l hl p hp => ⟨q5 x.1 hxZ l hl p ((le_max_left _ _).trans hp), hN _ _ ?_⟩, ?_⟩
      · rw [hφ2, add_zero]; exact q3 x.1 hxZ p ((le_max_left _ _).trans hp)
      · have b1 := hs₄ p ((le_max_left _ _).trans ((le_max_right _ _).trans hp))
        have b2 : ‖Φ (u' (hh x.1 hxZ (l, p))) - Φ (u' (𝒩.pr x.1))‖ < δN / 4 := mem_ball_iff_norm.1 (hs₅ l hl p ((le_max_right _ _).trans ((le_max_right _ _).trans hp)))
        have e : Φ (u (X.polar (𝒩.φ x.1) p)) - Φ (u' (hh x.1 hxZ (l, p))) = (Φ (u (X.polar (𝒩.φ x.1) p)) - Φ (u x.1)) + (Φ (u x.1) - Φ (u' (𝒩.pr x.1))) - (Φ (u' (hh x.1 hxZ (l, p))) - Φ (u' (𝒩.pr x.1))) := by abel
        rw [e]
        have b3 := norm_sub_le ((Φ (u (X.polar (𝒩.φ x.1) p)) - Φ (u x.1)) + (Φ (u x.1) - Φ (u' (𝒩.pr x.1)))) (Φ (u' (hh x.1 hxZ (l, p))) - Φ (u' (𝒩.pr x.1)))
        have b4 := norm_add_le (Φ (u (X.polar (𝒩.φ x.1) p)) - Φ (u x.1)) (Φ (u x.1) - Φ (u' (𝒩.pr x.1)))
        change ‖Φ (u (X.polar (𝒩.φ x.1) p)) - Φ (u x.1)‖ < _ at b1
        linarith
      rw [hxx] at a1
      have l1 := (T x).lim.isLf (e := 𝒢.e x) (fun v => 𝒢.e_cplx x v) 0
      have l2 := (T' x').lim.isRf (e := 𝒢'.e x') (fun v => 𝒢'.e_cplx x' v) 0
      refine (Wind.const (cdet_cmp_ne_zero l1 l2 (by rw [j3, i4]; exact hNn _ _ a1))).congr fun t => ?_
      beta_reduce
      rw [j1 t, j2 t, i2 (t + _), i3 (t + _)]; rfl

end SFT
