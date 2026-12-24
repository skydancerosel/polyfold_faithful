import SFT.Orbit.OrbitMaps

/-!
# The elements of `Y(ℝ × ℝᴺ, γ̄)` with values in `ℝ × O`

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), used in the proof of Theorem 3.28; blueprint 13.4.

* **`valSet hβ S ⊆ Y`**: the elements all of whose values lie in `ℝ × S`: for `(0, (ũ^x, [x̂, ŷ], ũ^y))` the values of both maps, for
  `(r, (a, w))` the values of `w` on `Z_a`.
* **`isOpen_valSet`**: for open `O ⊇ γ(S¹)` the set `valSet O` is open in `Y`.  Near `(0, u₀)` this uses the exponential decay: in the
  middle of a long neck `w` is close to the orbit, uniformly, and elsewhere it is one of `ũ^x`, `φ(r) ∗ ũ^y`.
* `mapYD_mem_valSet`, `mapYD_eq_of_eqOn`, `mapYD_eq_self_iff`: `f̃_*` maps `valSet S` to `valSet S'` if `f(S) ⊆ S'`, depends on `valSet S` only on
  `f` on `S`, and its fixed points are the elements with values in `ℝ × {f = id}`.
* `exists_mem_valSet`: every value `r ∈ [0,1)` is attained on `valSet S`, `S ⊇ γ(S¹)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

/-! ## 1. Half-cylinders asymptotic to the orbit -/

section Half

variable {N : ℕ}

/-- A neighbourhood of a circle contains a uniform neighbourhood. -/
lemma exists_uniform_nhd {γ : S1 → RN N} (hγ : Continuous γ) {O : Set (RN N)} (hO : IsOpen O) (h : range γ ⊆ O) :
    ∃ ε > 0, ∀ (t : S1) (v : RN N), ‖v‖ < ε → γ t + v ∈ O := by
  obtain ⟨ε, hε, h1⟩ := (isCompact_range hγ).exists_thickening_subset_open hO h
  refine ⟨ε, hε, fun t v hv => h1 (Metric.mem_thickening_iff.2 ⟨γ t, mem_range_self t, ?_⟩)⟩
  rwa [dist_eq_norm, add_sub_cancel_left]

private lemma eventually_half_aux {E : Type*} [NormedAddCommGroup E] {J : Set ℝ} (hJ : IsClosed J) {v : E → J × S1 → Tgt N}
    (hc : Continuous fun q : E × (J × S1) => v q.1 q.2) {w₀ : E}
    (hs : ∀ ε > 0, ∃ S : ℝ, ∀ᶠ w in 𝓝 w₀, ∀ p : J × S1, S ≤ |(p.1 : ℝ)| → ‖v w p‖ < ε) {γ : S1 → RN N} (hγ : Continuous γ)
    {O : Set (RN N)} (hO : IsOpen O) (h : range γ ⊆ O) (k : ℕ) {m₀ : S1} (h₀ : ∀ p : J × S1, γ (k • p.2 + m₀) + (v w₀ p).2 ∈ O) :
    ∀ᶠ q : S1 × E in 𝓝 (m₀, w₀), ∀ p : J × S1, γ (k • p.2 + q.1) + (v q.2 p).2 ∈ O := by
  obtain ⟨ε, hε, h1⟩ := exists_uniform_nhd hγ hO h
  obtain ⟨S, hS⟩ := hs ε hε
  have hK : IsCompact ((Subtype.val ⁻¹' Icc (-S) S : Set J) ×ˢ (univ : Set S1)) :=
    (hJ.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc).prod isCompact_univ
  have hF : Continuous fun q : (S1 × E) × (J × S1) => γ (k • q.2.2 + q.1.1) + (v q.1.2 q.2).2 :=
    (hγ.comp (by fun_prop)).add (continuous_snd.comp (hc.comp (f := fun q : (S1 × E) × (J × S1) => (q.1.2, q.2)) (by fun_prop)))
  have h2 := hK.eventually_forall_of_forall_eventually (x₀ := (m₀, w₀))
    (P := fun q p => γ (k • p.2 + q.1) + (v q.2 p).2 ∈ O) fun p _ => hF.continuousAt.eventually (hO.mem_nhds (h₀ p))
  filter_upwards [h2, (continuous_snd.tendsto (m₀, w₀)).eventually hS] with q a1 a2 p
  by_cases hp : |(p.1 : ℝ)| ≤ S
  · exact a1 p ⟨abs_le.1 hp, mem_univ _⟩
  · exact h1 _ _ ((norm_snd_le _).trans_lt (a2 p (not_le.1 hp).le))

variable {o : WOrbitRN N}

/-- "`(Ts + c, γ(kt + m)) + h^x` has values in `ℝ × O`" is an open condition on `(m, h)`. -/
lemma eventually_valP {γ : S1 → RN N} (hγ : Continuous γ) {O : Set (RN N)} (hO : IsOpen O) (h : range γ ⊆ O) (k : ℕ) {m₀ : S1}
    {w₀ : (WeightedOrbit.sc o) 0} (h₀ : ∀ p : HalfP, γ (k • p.2 + m₀) + (valP w₀ p).2 ∈ O) :
    ∀ᶠ q : S1 × (WeightedOrbit.sc o) 0 in 𝓝 (m₀, w₀), ∀ p : HalfP, γ (k • p.2 + q.1) + (valP q.2 p).2 ∈ O :=
  eventually_half_aux isClosed_Ici continuous_valP_uncurry (fun _ hε => exists_small_valP o.δ_pos w₀ hε) hγ hO h k h₀

lemma eventually_valN {γ : S1 → RN N} (hγ : Continuous γ) {O : Set (RN N)} (hO : IsOpen O) (h : range γ ⊆ O) (k : ℕ) {m₀ : S1}
    {w₀ : (WeightedOrbit.sc o) 0} (h₀ : ∀ p : HalfN, γ (k • p.2 + m₀) + (valN w₀ p).2 ∈ O) :
    ∀ᶠ q : S1 × (WeightedOrbit.sc o) 0 in 𝓝 (m₀, w₀), ∀ p : HalfN, γ (k • p.2 + q.1) + (valN q.2 p).2 ∈ O :=
  eventually_half_aux isClosed_Iic continuous_valN_uncurry (fun _ hε => exists_small_valN o.δ_pos w₀ hε) hγ hO h k h₀

end Half

/-! ## 2. The set of elements with values in `ℝ × S` -/

section ValSet

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- Both maps of a triple have values in `ℝ × S`. -/
def tripleIn {Q : Type*} (S : Set Q) (u : Triple D Q) : Prop := (∀ p, (u.1 p).2 ∈ S) ∧ ∀ p, (u.2.2 p).2 ∈ S

/-- The map `w` on `Z_a` has values in `ℝ × S`. -/
def xdotIn (S : Set (RN N)) (z : XDot D o hβ) : Prop := ∀ p ∈ Z (XDot.par hβ z), (XDot.map hβ z p).2 ∈ S

/-- **The elements of `Y` all of whose values lie in `ℝ × S`.** -/
def valSet (S : Set (RN N)) : Set (YD D o hβ) := {y | Sum.elim (fun u => tripleIn S u.1) (fun z => xdotIn hβ S z.2) y}

lemma node_mem_valSet {S : Set (RN N)} {u : ZD D o} : YD.node hβ u ∈ valSet hβ S ↔ tripleIn S u.1 := Iff.rfl

lemma glued_mem_valSet {S : Set (RN N)} {z : XD D o hβ} : YD.glued hβ z ∈ valSet hβ S ↔ xdotIn hβ S z.2 := Iff.rfl

lemma valSet_mono {S S' : Set (RN N)} (h : S ⊆ S') : valSet (D := D) (o := o) hβ S ⊆ valSet hβ S' := fun y hy => by
  induction y using YD.ind with
  | h0 u => exact ⟨fun p => h (hy.1 p), fun p => h (hy.2 p)⟩
  | h1 z => exact fun p hp => h (hy p hp)

variable {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

lemma aux_swap (k : ℕ) (t m ϑ : S1) : k • t + m + k • ϑ = k • t + (m + k • ϑ) := add_assoc _ _ _

/-- The values of an element of `Z_D` in the parameters. -/
lemma tripleIn_zdLift {S : Set (RN N)} (P : Par4) (w : (WeightedOrbit.sc o) 0) :
    tripleIn S (zdLift hγ₀ x₀ y₀ (P, w)).1 ↔ (∀ p : HalfP, γ₀ (o.k • p.2 + (P.2.2.1 : S1)) + (valP w p).2 ∈ S) ∧
      ∀ p : HalfN, γ₀ (o.k • p.2 + ((P.2.2.1 : S1) + o.k • (P.2.2.2 : S1))) + (valN w p).2 ∈ S := by
  refine and_congr ((sigmaP x₀).surjective.forall.trans (forall_congr' fun p => ?_))
    ((sigmaN y₀).surjective.forall.trans (forall_congr' fun p => ?_))
  · rw [zdLift_fst]; exact Iff.rfl
  · rw [zdLift_snd, ← aux_swap]; exact Iff.rfl

/-- The gluing parameter of `(r, zdLift(P, w))` in coordinates, for `r > 0`. -/
lemma corePar_of_mem {r : Ico (0 : ℝ) 1} {P : Par4} {w : (WeightedOrbit.sc o) 0} (h : (r, zdLift hγ₀ x₀ y₀ (P, w)) ∈ vPos D o) :
    ((r : ℝ), P) ∈ corePar o.T ∧ coreGl o.T ((r : ℝ), P) ≠ 0 ∧ Adapted o.T (expProfile r) (coreGl o.T ((r : ℝ), P)) P :=
  have h1 := (mem_vSet_zdLift_iff hγ₀ x₀ y₀ r P w).1 h.1
  ⟨h1, coreGl_adapted o.T_pos h.2 h1⟩

/-- **The values of a glued map in the parameters**: `γ₀(kt + m) + ⊕_a(h)`. -/
lemma xdotIn_gluedPt {S : Set (RN N)} {r : Ico (0 : ℝ) 1} {P : Par4} {w : (WeightedOrbit.sc o) 0}
    (h : (r, zdLift hγ₀ x₀ y₀ (P, w)) ∈ vPos D o) :
    xdotIn hβ S (gluedPt hβ (r, zdLift hγ₀ x₀ y₀ (P, w))) ↔ ∀ (p : HalfP) (hp : p.1.1 ≤ glLength (coreGl o.T ((r : ℝ), P))),
      γ₀ (o.k • p.2 + (P.2.2.1 : S1)) + (glueVal β (coreGl o.T ((r : ℝ), P)) w p hp).2 ∈ S := by
  have hα : GluePar.coord x₀ y₀ (aBar (r, zdLift hγ₀ x₀ y₀ (P, w))) = coreGl o.T ((r : ℝ), P) := coord_aBar_zdLift hγ₀ x₀ y₀ h.1
  have hl : expProfile (aBar (r, zdLift hγ₀ x₀ y₀ (P, w))).abs = glLength (coreGl o.T ((r : ℝ), P)) := by
    rw [← hα]; exact (glLength_coord _ _ _).symm
  have key : ∀ (p : HalfP) (h1 : p.1.1 ≤ expProfile (aBar (r, zdLift hγ₀ x₀ y₀ (P, w))).abs)
      (h2 : p.1.1 ≤ glLength (coreGl o.T ((r : ℝ), P))),
      (gluedFun β (r, zdLift hγ₀ x₀ y₀ (P, w)) (twoPt x₀ y₀ p (lowPt (expProfile (aBar (r, zdLift hγ₀ x₀ y₀ (P, w))).abs)
        (glTwist (GluePar.coord x₀ y₀ (aBar (r, zdLift hγ₀ x₀ y₀ (P, w)))) : S1) p h1))).2 =
      γ₀ (o.k • p.2 + (P.2.2.1 : S1)) + (glueVal β (coreGl o.T ((r : ℝ), P)) w p h2).2 := fun p h1 h2 => by
    have h3 := congrArg Prod.snd ((gluedFun_eq_gluedMap (β := β) hγ₀ h rfl hα p h1 h2).trans
      (gluedMap_eq hβ o.k (corePar_of_mem hγ₀ x₀ y₀ h).2.2 w p h2))
    refine h3.trans ?_
    change γ₀ ((o.k : ℤ) • p.2 + (P.2.2.1 : S1)) + _ = _
    rw [natCast_zsmul]
  have e1 : XDot.par hβ (gluedPt hβ (r, zdLift hγ₀ x₀ y₀ (P, w))) = aBar (r, zdLift hγ₀ x₀ y₀ (P, w)) := par_gluedPt hβ h
  have e2 : XDot.map hβ (gluedPt hβ (r, zdLift hγ₀ x₀ y₀ (P, w))) = gluedFun β (r, zdLift hγ₀ x₀ y₀ (P, w)) := map_gluedPt hβ h
  rw [xdotIn, e1, e2]
  refine ⟨fun H p hp => ?_, fun H z hz => ?_⟩
  · have h1 : p.1.1 ≤ expProfile (aBar (r, zdLift hγ₀ x₀ y₀ (P, w))).abs := by rw [hl]; exact hp
    rw [← key p h1 hp]
    exact H _ ((mem_Z_iff_coord x₀ y₀ (abs_aBar_ne h)).2 ⟨p, h1, rfl⟩)
  · obtain ⟨p, h1, rfl⟩ := (mem_Z_iff_coord x₀ y₀ (abs_aBar_ne h)).1 hz
    have h2 : p.1.1 ≤ glLength (coreGl o.T ((r : ℝ), P)) := by rw [← hl]; exact h1
    rw [key p h1 h2]; exact H p h2

/-! ## 3. The set is open -/

variable {O : Set (RN N)} (hO : IsOpen O) (h : range γ₀ ⊆ O)

lemma glueVal_eq_winFun {α : ℂ} (w : (WeightedOrbit.sc o) 0) (p : HalfP) (hp : p.1.1 ≤ glLength α) :
    glueVal β α w p hp = winFun β ((α, w) : (xSc o) 0) (p.1.1 - glLength α / 2) p.2 := by
  have h1 : projIci (0 : ℝ) (glLength α / 2 + (p.1.1 - glLength α / 2)) = p.1 := by
    rw [add_sub_cancel]; exact projIci_of_mem p.1.2
  have h2 : projIic (0 : ℝ) (p.1.1 - glLength α / 2 - glLength α / 2) = (lowPt (glLength α) (glTwist α : S1) p hp).1 := by
    rw [sub_sub, add_halves]; exact projIic_of_mem _
  rw [winFun, glueVal]
  simp only
  rw [h1, h2]; rfl

include hβ hγ₀ hO h in
/-- **Near `a = 0`**: if both maps have values in `ℝ × O`, then so do all glued maps nearby. -/
lemma eventually_glueVal_zero (k : ℕ) {m₀ m₁ : S1} {w₀ : (WeightedOrbit.sc o) 0}
    (h₀ : ∀ p : HalfP, γ₀ (k • p.2 + m₀) + (valP w₀ p).2 ∈ O) (h₁ : ∀ p : HalfN, γ₀ (k • p.2 + m₁) + (valN w₀ p).2 ∈ O) :
    ∃ ρ > 0, ∀ᶠ q : (S1 × S1) × (WeightedOrbit.sc o) 0 in 𝓝 ((m₀, m₁), w₀), ∀ α : ℂ, α ≠ 0 → ‖α‖ < ρ →
      q.1.2 = q.1.1 + k • (glTwist α : S1) → ∀ (p : HalfP) (hp : p.1.1 ≤ glLength α),
        γ₀ (k • p.2 + q.1.1) + (glueVal β α q.2 p hp).2 ∈ O := by
  have hc : Continuous γ₀ := (orbitLoop hγ₀).continuous
  obtain ⟨ε, hε, h2⟩ := exists_uniform_nhd hc hO h
  obtain ⟨S, hS⟩ := exists_small_valP (h0 := o.δ_pos.le) (hmono := o.δ_mono) o.δ_pos w₀ hε
  obtain ⟨S', hS'⟩ := exists_small_valN (h0 := o.δ_pos.le) (hmono := o.δ_mono) o.δ_pos w₀ hε
  obtain ⟨ρ, hρ, h3⟩ := exists_lt_expProfile (2 * (|S| + |S'| + 3))
  refine ⟨ρ, hρ, ?_⟩
  have c1 : Continuous fun q : (S1 × S1) × (WeightedOrbit.sc o) 0 => (q.1.1, q.2) := by fun_prop
  have c2 : Continuous fun q : (S1 × S1) × (WeightedOrbit.sc o) 0 => (q.1.2, q.2) := by fun_prop
  filter_upwards [(c1.tendsto ((m₀, m₁), w₀)).eventually (eventually_valP hc hO h k h₀),
    (c2.tendsto ((m₀, m₁), w₀)).eventually (eventually_valN hc hO h k h₁),
    (continuous_snd.tendsto ((m₀, m₁), w₀)).eventually hS, (continuous_snd.tendsto ((m₀, m₁), w₀)).eventually hS']
    with q a1 a2 a3 a4 α hα hα' hq p hp
  have hR : 2 * (|S| + |S'| + 3) < glLength α := h3 _ (norm_pos_iff.2 hα) hα'
  have hp0 : (0 : ℝ) ≤ p.1.1 := p.1.2
  rw [glueVal]
  rcases le_or_gt p.1.1 |S| with h4 | h4
  · rw [hβ.one_of_le _ (by linarith [abs_nonneg S, abs_nonneg S']), hβ.zero_of_ge (by linarith [abs_nonneg S, abs_nonneg S']),
      one_smul, zero_smul, add_zero]
    exact a1 p
  rcases le_or_gt (glLength α - p.1.1) |S'| with h5 | h5
  · rw [hβ.one_of_le (-(p.1.1 - glLength α / 2)) (by linarith [abs_nonneg S, abs_nonneg S']),
      hβ.zero_of_ge (by linarith [abs_nonneg S, abs_nonneg S']), one_smul, zero_smul, zero_add]
    have h6 := a2 (lowPt (glLength α) (glTwist α : S1) p hp)
    have e : k • (lowPt (glLength α) (glTwist α : S1) p hp).2 + q.1.2 = k • p.2 + q.1.1 := by
      change k • (p.2 - (glTwist α : S1)) + q.1.2 = _
      rw [hq, smul_sub]; abel
    rwa [e] at h6
  · refine h2 _ _ ((norm_snd_le _).trans_lt ?_)
    have b1 := a3 p (by rw [abs_of_nonneg hp0]; exact (le_abs_self S).trans h4.le)
    have b2 := a4 (lowPt (glLength α) (glTwist α : S1) p hp) (by
      change S' ≤ |p.1.1 - glLength α|
      rw [abs_of_nonpos (by linarith)]
      linarith [le_abs_self S'])
    set s := p.1.1 - glLength α / 2
    have d1 : 0 ≤ β s := (hβ.mem s).1
    have d2 : 0 ≤ β (-s) := (hβ.mem (-s)).1
    have d3 : β s + β (-s) = 1 := by linarith [hβ.symm s]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg d1, Real.norm_of_nonneg d2]
    rcases d1.eq_or_lt with b | b
    · rw [← b, zero_add] at d3
      rw [← b, d3, zero_mul, zero_add, one_mul]; exact b2
    · nlinarith [mul_lt_mul_of_pos_left b1 b, mul_le_mul_of_nonneg_left b2.le d2]

include hβ hγ₀ hO in
/-- **Near `a ≠ 0`**: the set `Z_a` is compact, and the values depend continuously on all variables. -/
lemma eventually_glueVal_pos (k : ℕ) {m₀ : S1} {v₀ : (xSc o) 0} (hv : v₀ ∈ xDom o)
    (h₀ : ∀ (p : HalfP) (hp : p.1.1 ≤ glLength v₀.1), γ₀ (k • p.2 + m₀) + (glueVal β v₀.1 v₀.2 p hp).2 ∈ O) :
    ∀ᶠ q : S1 × (xSc o) 0 in 𝓝 (m₀, v₀), ∀ (p : HalfP) (hp : p.1.1 ≤ glLength q.2.1),
      γ₀ (k • p.2 + q.1) + (glueVal β q.2.1 q.2.2 p hp).2 ∈ O := by
  have hc : Continuous γ₀ := (orbitLoop hγ₀).continuous
  let G : (S1 × (xSc o) 0) × (ℝ × S1) → RN N := fun q =>
    γ₀ (k • q.2.2 + q.1.1) + (winFun β q.1.2 (glLength q.1.2.1 * (q.2.1 - 1 / 2)) q.2.2).2
  have hG : ContinuousOn G {q | q.1.2 ∈ xDom o} := by
    have c0 : ContinuousOn (fun q : (S1 × (xSc o) 0) × (ℝ × S1) => glLength q.1.2.1) {q | q.1.2 ∈ xDom o} :=
      continuousOn_glLength.comp (continuous_fst.comp (continuous_snd.comp continuous_fst)).continuousOn fun q hq => hq.1
    have c1 : ContinuousOn (fun q : (S1 × (xSc o) 0) × (ℝ × S1) => (q.1.2, (glLength q.1.2.1 * (q.2.1 - 1 / 2), q.2.2)))
        {q | q.1.2 ∈ xDom o} :=
      (continuous_snd.comp continuous_fst).continuousOn.prodMk
        ((c0.mul (Continuous.continuousOn (by fun_prop))).prodMk (Continuous.continuousOn (by fun_prop)))
    exact (Continuous.continuousOn (hc.comp (by fun_prop))).add (continuous_snd.comp_continuousOn
      ((continuousOn_winFun hβ).comp c1 fun q hq => ⟨hq, mem_univ _⟩))
  have hoX : IsOpen {q : (S1 × (xSc o) 0) × (ℝ × S1) | q.1.2 ∈ xDom o} :=
    isOpen_xDom.preimage (continuous_snd.comp continuous_fst)
  have key : ∀ (m : S1) (v : (xSc o) 0) (p : HalfP) (hp : p.1.1 ≤ glLength v.1), v ∈ xDom o →
      G ((m, v), (p.1.1 / glLength v.1, p.2)) = γ₀ (k • p.2 + m) + (glueVal β v.1 v.2 p hp).2 := fun m v p hp hv => by
    have h3 := three_lt_of_mem hv
    have e : glLength v.1 * (p.1.1 / glLength v.1 - 1 / 2) = p.1.1 - glLength v.1 / 2 := by
      rw [mul_sub, mul_div_cancel₀ _ (by linarith)]; ring
    change γ₀ (k • p.2 + m) + (winFun β v (glLength v.1 * (p.1.1 / glLength v.1 - 1 / 2)) p.2).2 = _
    rw [e, glueVal_eq_winFun]
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set S1)) := isCompact_Icc.prod isCompact_univ
  have h2 := hK.eventually_forall_of_forall_eventually (x₀ := (m₀, v₀)) (P := fun q p => G (q, p) ∈ O) fun p hp => by
    refine (hG.continuousAt (hoX.mem_nhds (x := ((m₀, v₀), p)) hv)).eventually (hO.mem_nhds ?_)
    have h3 := three_lt_of_mem hv
    have hp' : 0 ≤ glLength v₀.1 * p.1 := mul_nonneg (by linarith) hp.1.1
    have h4 := key m₀ v₀ (⟨glLength v₀.1 * p.1, hp'⟩, p.2) (mul_le_of_le_one_right (by linarith) hp.1.2) hv
    simp only at h4
    rw [mul_div_cancel_left₀ _ (by linarith : glLength v₀.1 ≠ 0)] at h4
    change G ((m₀, v₀), (p.1, p.2)) ∈ O
    rw [h4]
    exact h₀ (⟨glLength v₀.1 * p.1, hp'⟩, p.2) (mul_le_of_le_one_right (by linarith) hp.1.2)
  have h5 : ∀ᶠ q : S1 × (xSc o) 0 in 𝓝 (m₀, v₀), q.2 ∈ xDom o := (continuous_snd.tendsto (m₀, v₀)).eventually (isOpen_xDom.mem_nhds hv)
  filter_upwards [h2, h5] with q a1 a2 p hp
  rw [← key q.1 q.2 p hp a2]
  have h3 := three_lt_of_mem a2
  exact a1 _ ⟨⟨div_nonneg p.1.2 (by linarith), div_le_one_of_le₀ hp (by linarith)⟩, mem_univ _⟩

include hγ₀ hO h in
/-- **The elements with values in `ℝ × O` form an open subset of `Y`**, for open `O ⊇ γ(S¹)`. -/
theorem isOpen_valSet : IsOpen (valSet (D := D) (o := o) hβ O) := by
  let x₀ : D.X.Dec := Classical.arbitrary _
  let y₀ : D.Y.Dec := Classical.arbitrary _
  refine (isQuotientMap_glueBar hβ).isOpen_preimage.1 (isOpen_iff_mem_nhds.2 ?_)
  rintro ⟨⟨r₀, u₀⟩, hq⟩ hy
  obtain ⟨W, κ, hu, hκ, hl⟩ := exists_zdLift_section hγ₀ x₀ y₀ u₀
  suffices H : ∀ᶠ q : Ico (0 : ℝ) 1 × ZD D o in 𝓝 (r₀, u₀), q ∈ vSet D o → glueBar hβ q ∈ valSet hβ O from by
    filter_upwards [(continuous_subtype_val.tendsto (⟨(r₀, u₀), hq⟩ : vSet D o)).eventually H] with q hq' using hq' q.2
  have hW : ∀ᶠ q : Ico (0 : ℝ) 1 × ZD D o in 𝓝 (r₀, u₀), q.2 ∈ W :=
    continuous_snd.continuousAt (x := (r₀, u₀)) (hκ.isOpen.mem_nhds hu)
  have c1 : ContinuousAt (fun q : Ico (0 : ℝ) 1 × ZD D o => κ q.2) (r₀, u₀) :=
    ContinuousAt.comp (f := Prod.snd) (hκ.continuousOn.continuousAt (hκ.isOpen.mem_nhds hu)) continuousAt_snd
  have c2 : ContinuousAt (fun q : Ico (0 : ℝ) 1 × ZD D o => (κ q.2).2) (r₀, u₀) := continuous_snd.continuousAt.comp c1
  have c0 : ContinuousAt (fun q : Ico (0 : ℝ) 1 × ZD D o => ((κ q.2).1 : Par4)) (r₀, u₀) := continuous_fst.continuousAt.comp c1
  have c3 : ContinuousAt (fun q : Ico (0 : ℝ) 1 × ZD D o => (((q.1 : ℝ), (κ q.2).1) : ℝ × Par4)) (r₀, u₀) :=
    (continuous_subtype_val.continuousAt.comp continuousAt_fst).prodMk c0
  have hp : (((r₀ : ℝ), (κ u₀).1) : ℝ × Par4) ∈ corePar o.T :=
    (mem_vSet_zdLift_iff hγ₀ x₀ y₀ r₀ (κ u₀).1 (κ u₀).2).1 (by
      have : zdLift hγ₀ x₀ y₀ ((κ u₀).1, (κ u₀).2) = u₀ := hl _ hu
      rw [this]; exact hq)
  have c4 : ContinuousAt (fun q : Ico (0 : ℝ) 1 × ZD D o => coreGl o.T ((q.1 : ℝ), (κ q.2).1)) (r₀, u₀) :=
    ContinuousAt.comp (g := coreGl o.T)
      (((contDiffOn_coreGl' o.T).continuousOn.mono fun _ hq => hq.1).continuousAt ((isOpen_corePar o.T).mem_nhds hp))
      (f := fun q : Ico (0 : ℝ) 1 × ZD D o => (((q.1 : ℝ), (κ q.2).1) : ℝ × Par4)) c3
  have c5 : ContinuousAt (fun q : Ico (0 : ℝ) 1 × ZD D o => ((κ q.2).1.2.2.1 : S1)) (r₀, u₀) :=
    ((AddCircle.continuous_mk' 1).comp (by fun_prop : Continuous fun P : Par4 => P.2.2.1)).continuousAt.comp c0
  have c6 : ContinuousAt (fun q : Ico (0 : ℝ) 1 × ZD D o => ((κ q.2).1.2.2.1 : S1) + o.k • ((κ q.2).1.2.2.2 : S1)) (r₀, u₀) :=
    c5.add ((((continuous_const_smul o.k).comp (AddCircle.continuous_mk' 1)).comp
      (by fun_prop : Continuous fun P : Par4 => P.2.2.2)).continuousAt.comp c0)
  -- the values near `(r₀, u₀)`
  have gl : ∀ q : Ico (0 : ℝ) 1 × ZD D o, q.2 ∈ W → q ∈ vPos D o →
      ((∀ (p : HalfP) (hp : p.1.1 ≤ glLength (coreGl o.T ((q.1 : ℝ), (κ q.2).1))),
        γ₀ (o.k • p.2 + ((κ q.2).1.2.2.1 : S1)) + (glueVal β (coreGl o.T ((q.1 : ℝ), (κ q.2).1)) (κ q.2).2 p hp).2 ∈ O) ↔
      glueBar hβ q ∈ valSet hβ O) := fun q h1 h2 => by
    obtain ⟨r, u⟩ := q
    have e : zdLift hγ₀ x₀ y₀ ((κ u).1, (κ u).2) = u := hl _ h1
    have h3 : (r, zdLift hγ₀ x₀ y₀ ((κ u).1, (κ u).2)) ∈ vPos D o := by rw [e]; exact h2
    have h4 := xdotIn_gluedPt hβ hγ₀ x₀ y₀ (S := O) h3
    rw [glueBar_glued hβ h2.2]
    refine h4.symm.trans ?_
    rw [e]; exact Iff.rfl
  have ad : ∀ q : Ico (0 : ℝ) 1 × ZD D o, q.2 ∈ W → q ∈ vPos D o → ((q.1 : ℝ), ((κ q.2).1 : Par4)) ∈ corePar o.T ∧
      coreGl o.T ((q.1 : ℝ), (κ q.2).1) ≠ 0 ∧ Adapted o.T (expProfile q.1) (coreGl o.T ((q.1 : ℝ), (κ q.2).1)) (κ q.2).1 :=
    fun q h1 h2 => by
      obtain ⟨r, u⟩ := q
      have e : zdLift hγ₀ x₀ y₀ ((κ u).1, (κ u).2) = u := hl _ h1
      exact corePar_of_mem hγ₀ x₀ y₀ (w := (κ u).2) (by rw [e]; exact h2)
  rcases r₀.2.1.eq_or_lt with hr | hr
  · have e0 : glueBar hβ (r₀, u₀) = YD.node hβ u₀ := glueBar_node hβ hr.symm
    have h1 : tripleIn O u₀.1 := by
      have : glueBar hβ (r₀, u₀) ∈ valSet hβ O := hy
      rwa [e0] at this
    have ti : ∀ u ∈ W, tripleIn O u.1 ↔ (∀ p : HalfP, γ₀ (o.k • p.2 + ((κ u).1.2.2.1 : S1)) + (valP (κ u).2 p).2 ∈ O) ∧
        ∀ p : HalfN, γ₀ (o.k • p.2 + (((κ u).1.2.2.1 : S1) + o.k • ((κ u).1.2.2.2 : S1))) + (valN (κ u).2 p).2 ∈ O :=
      fun u h => by
        have e : zdLift hγ₀ x₀ y₀ ((κ u).1, (κ u).2) = u := hl _ h
        have := tripleIn_zdLift hγ₀ x₀ y₀ (S := O) (κ u).1 (κ u).2
        rwa [e] at this
    obtain ⟨b1, b2⟩ := (ti u₀ hu).1 h1
    obtain ⟨ρ, hρ, h2⟩ := eventually_glueVal_zero hβ hγ₀ hO h o.k b1 b2
    have hc : Continuous γ₀ := (orbitLoop hγ₀).continuous
    have e1 : ‖coreGl o.T ((r₀ : ℝ), (κ u₀).1)‖ < ρ := by rw [← hr, coreGl_zero, norm_zero]; exact hρ
    filter_upwards [hW, ((c5.prodMk c6).prodMk c2).eventually h2, c4.norm.eventually (gt_mem_nhds e1),
      (c5.prodMk c2).eventually (eventually_valP hc hO h o.k b1), (c6.prodMk c2).eventually (eventually_valN hc hO h o.k b2)]
      with q a1 a2 a3 a4 a5 a6
    rcases q.1.2.1.eq_or_lt with h3 | h3
    · rw [show glueBar hβ q = YD.node hβ q.2 from glueBar_node hβ h3.symm]
      exact (ti _ a1).2 ⟨a4, a5⟩
    · obtain ⟨d1, d2, d3⟩ := ad q a1 ⟨a6, h3⟩
      refine (gl q a1 ⟨a6, h3⟩).1 (a2 _ d2 a3 ?_)
      change _ = _ + o.k • ((glTwist (coreGl o.T ((q.1 : ℝ), (κ q.2).1)) : ℝ) : S1)
      rw [d3.2]
  · obtain ⟨d1, d2, d3⟩ := ad (r₀, u₀) hu ⟨hq, hr⟩
    have h2 := eventually_glueVal_pos (β := β) (o := o) hβ hγ₀ hO o.k (m₀ := ((κ u₀).1.2.2.1 : S1))
      (v₀ := (coreGl o.T ((r₀ : ℝ), (κ u₀).1), (κ u₀).2)) ⟨d2, d1.2⟩ ((gl (r₀, u₀) hu ⟨hq, hr⟩).2 hy)
    have h3 : ∀ᶠ q : Ico (0 : ℝ) 1 × ZD D o in 𝓝 (r₀, u₀), 0 < (q.1 : ℝ) :=
      (continuous_subtype_val.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hr)
    filter_upwards [hW, (c5.prodMk (c4.prodMk c2)).eventually h2, h3] with q a1 a2 a3 a4
    exact (gl q a1 ⟨a4, a3⟩).1 a2

/-! ## 4. The set over the gluing parameters, and induced maps -/

include hγ₀ in
/-- Every `r ∈ [0,1)` is attained on `valSet S`, for `S ⊇ γ(S¹)`: glue an orbit cylinder to itself. -/
theorem exists_mem_valSet {S : Set (RN N)} (hS : range γ₀ ⊆ S) (r : Ico (0 : ℝ) 1) :
    ∃ y ∈ valSet (D := D) (o := o) hβ S, rBarY hβ y = r := by
  let x₀ : D.X.Dec := Classical.arbitrary _
  let y₀ : D.Y.Dec := Classical.arbitrary _
  let P : Par4 := (0, o.T * (Real.exp 4 - Real.exp 1) + 1 - expProfile r, 0, 0)
  have h1 : (r, zdLift hγ₀ x₀ y₀ (P, 0)) ∈ vSet D o := by
    change ((r : ℝ), zdC (zdLift hγ₀ x₀ y₀ (P, 0))) ∈ lengthDomain o.T
    rw [zdC_zdLift]
    refine ⟨r.2.1, r.2.2, Or.inr ?_⟩
    change _ < expProfile r + (o.T * (Real.exp 4 - Real.exp 1) + 1 - expProfile r - 0)
    linarith
  have z1 : ∀ p, valP (0 : (WeightedOrbit.sc o) 0) p = 0 := fun p => by
    obtain ⟨C, -, h⟩ := norm_valP_le (N := N) (δ := o.δ) (h0 := o.δ_pos.le) (hmono := o.δ_mono)
    have := h 0 p; rw [norm_zero, mul_zero] at this; exact norm_le_zero_iff.1 this
  have z2 : ∀ p, valN (0 : (WeightedOrbit.sc o) 0) p = 0 := fun p => by
    obtain ⟨C, -, h⟩ := norm_valN_le (N := N) (δ := o.δ) (h0 := o.δ_pos.le) (hmono := o.δ_mono)
    have := h 0 p; rw [norm_zero, mul_zero] at this; exact norm_le_zero_iff.1 this
  refine ⟨glueBar hβ (r, zdLift hγ₀ x₀ y₀ (P, 0)), ?_, rBarY_glueBar hβ _⟩
  rcases r.2.1.eq_or_lt with h0 | h0
  · rw [glueBar_node hβ h0.symm, node_mem_valSet, tripleIn_zdLift hγ₀ x₀ y₀]
    exact ⟨fun p => by rw [z1]; exact hS ⟨_, (add_zero _).symm⟩, fun p => by rw [z2]; exact hS ⟨_, (add_zero _).symm⟩⟩
  · rw [glueBar_glued hβ h0, glued_mem_valSet]
    refine (xdotIn_gluedPt hβ hγ₀ x₀ y₀ ⟨h1, h0⟩).2 fun p hp => ?_
    rw [glueVal, z1, z2, smul_zero, smul_zero, add_zero]
    exact hS ⟨_, (add_zero _).symm⟩

/-- `valSet S` is invariant under the action of `ℝ`. -/
lemma vadd_mem_valSet {S : Set (RN N)} (c : ℝ) {y : YD D o hβ} (hy : y ∈ valSet hβ S) : c +ᵥ y ∈ valSet hβ S := by
  induction y using YD.ind with
  | h0 u => exact hy
  | h1 z =>
    refine fun p hp => ?_
    have h1 := map_vadd hβ c z.2 (p := p) hp
    change (XDot.map hβ (c +ᵥ z.2) p).2 ∈ S
    rw [h1]; exact hy p hp

/-- `valSet S` is invariant under the automorphisms of the disk pair. -/
lemma smul_mem_valSet {S : Set (RN N)} (g : D.Aut) {y : YD D o hβ} (hy : y ∈ valSet hβ S) : g • y ∈ valSet hβ S := by
  induction y using YD.ind with
  | h0 u => exact ⟨fun p => hy.1 _, fun p => hy.2 _⟩
  | h1 z =>
    refine fun p hp => ?_
    have hp' : (g.1.1.symm p.1, g.2.1.symm p.2) ∈ Z (XDot.par hβ z.2) := by
      refine (map_mem_Z_iff g).1 ?_
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]; exact hp
    change (XDot.map hβ (g • z.2) p).2 ∈ S
    rw [map_smul_xdot]
    exact hy _ hp'

end ValSet

section Induced

variable {N M : ℕ} {D : DiskPair} {o : WOrbitRN N} {o' : WOrbitRN M} {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **`f̃_*(y)` has values in `ℝ × S'` iff `y` has values in `ℝ × f⁻¹(S')`.** -/
theorem mapYD_mem_valSet_iff (F : OrbitMap o o') {S' : Set (RN M)} {y : YD D o hβ} :
    F.mapYD D hβ y ∈ valSet hβ S' ↔ y ∈ valSet hβ (F.f ⁻¹' S') := by
  induction y using YD.ind with
  | h0 u => exact Iff.rfl
  | h1 z =>
    refine forall₂_congr fun p hp => ?_
    rw [show XDot.map hβ (F.mapXDot hβ z.2) p = _ from F.map_mapXDot hβ z.2 hp]; exact Iff.rfl

lemma mapYD_mem_valSet (F : OrbitMap o o') {S : Set (RN N)} {S' : Set (RN M)} (h : MapsTo F.f S S') {y : YD D o hβ}
    (hy : y ∈ valSet hβ S) : F.mapYD D hβ y ∈ valSet hβ S' :=
  (mapYD_mem_valSet_iff hβ F).2 (valSet_mono hβ h hy)

/-- `f̃_*(y)` depends only on `f` on a set `S` with `y` in `ℝ × S`. -/
theorem mapYD_eq_of_eqOn {F F' : OrbitMap o o'} {S : Set (RN N)} (h : EqOn F.f F'.f S) {y : YD D o hβ}
    (hy : y ∈ valSet hβ S) : F.mapYD D hβ y = F'.mapYD D hβ y := by
  induction y using YD.ind with
  | h0 u =>
    refine congrArg (YD.node hβ) (Subtype.ext (Prod.ext (funext fun p => ?_) (Prod.ext rfl (funext fun p => ?_))))
    · exact Prod.ext rfl (h (hy.1 p))
    · exact Prod.ext rfl (h (hy.2 p))
  | h1 z =>
    refine congrArg (YD.glued hβ) (Prod.ext rfl (XDot.ext_on hβ rfl fun p hp => ?_))
    refine (F.map_mapXDot hβ z.2 hp).trans (Eq.trans ?_ (F'.map_mapXDot hβ z.2 hp).symm)
    exact Prod.ext rfl (h (hy p hp))

/-- `f̃_*` is the identity on the elements with values in `ℝ × S`, if `f = id` on `S`. -/
theorem mapYD_eq_self (F : OrbitMap o o) {S : Set (RN N)} (h : ∀ x ∈ S, F.f x = x) {y : YD D o hβ} (hy : y ∈ valSet hβ S) :
    F.mapYD D hβ y = y :=
  (mapYD_eq_of_eqOn hβ (F' := OrbitMap.id o) h hy).trans (OrbitMap.mapYD_id hβ y)

/-- The fixed points of `f̃_*`: the values are fixed by `f`. -/
theorem mapYD_eq_self_iff (F : OrbitMap o o) {y : YD D o hβ} : F.mapYD D hβ y = y ↔ y ∈ valSet hβ {x | F.f x = x} := by
  refine ⟨fun h => ?_, mapYD_eq_self hβ F fun _ hx => hx⟩
  induction y using YD.ind with
  | h0 u =>
    have h1 := congrArg Subtype.val (YD.node_injective hβ h)
    exact ⟨fun p => congrArg Prod.snd (congrFun (congrArg Prod.fst h1) p),
      fun p => congrArg Prod.snd (congrFun (congrArg (fun t : Triple D (RN N) => t.2.2) h1) p)⟩
  | h1 z =>
    have h1 := congrArg Prod.snd (YD.glued_injective hβ h)
    intro p hp
    have h2 := congrFun (congrArg (XDot.map hβ) h1) p
    exact congrArg Prod.snd ((F.map_mapXDot hβ z.2 hp).symm.trans h2)

end Induced

end SFT
