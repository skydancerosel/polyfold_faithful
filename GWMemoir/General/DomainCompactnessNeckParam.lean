import GWMemoir.General.DomainCompactnessNeckPieces
import GWMemoir.General.DomainCompactnessAssembly

/-!
# The holomorphic coordinates of the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.2: a tool for the
compactness of the space of stable noded surfaces.

* `NeckParam Z G k t t' γ d`: the annulus `G({t' < |v|^k < t})` of `Z` has the holomorphic coordinate
  `γ : {|d| < |z| < 1} → Z`, which is `G(v) = γ(v / t^{1/k})` near the outer circle and
  `G(v) = γ(d v / t'^{1/k})` near the inner circle; `exists_neckParam`.
* **`exists_coverNeckMap`**: a homeomorphism which is holomorphic outside of the necks gives a map as
  in the assembly of the glued surfaces.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Function

noncomputable section

namespace GWMemoir.General

variable {m : ℕ}

/-! ## 1. The coordinate of one neck -/

/-- **The holomorphic coordinate of an annulus.** -/
structure NeckParam (Z : NodalSurface m) (G : ℂ → Z.S) (k : ℕ) (t t' : ℝ) (γ : ℂ → Z.S) (d : ℂ) : Prop where
  hol : ∀ z, ‖d‖ < ‖z‖ → ‖z‖ < 1 → HolInto Z γ z
  inj : InjOn γ {z | ‖d‖ < ‖z‖ ∧ ‖z‖ < 1}
  image : γ '' {z | ‖d‖ < ‖z‖ ∧ ‖z‖ < 1} = G '' radial (Ioo t' t) k
  outer : ∀ v, t / 2 < ‖v‖ ^ k → ‖v‖ ^ k < t → G v = γ (v / (posRoot k t : ℂ))
  inner : ∀ v, t' < ‖v‖ ^ k → ‖v‖ ^ k < 2 * t' → G v = γ (d * v / (posRoot k t' : ℂ))

lemma posRoot_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    posRoot k (a * b) = posRoot k a * posRoot k b := Real.mul_rpow ha hb

/-- **The coordinate of a component over a neck.** -/
theorem exists_neckParam {Z : NodalSurface m} {q f : Z.S → OnePoint ℂ} {B : Set ℂ} {D : ℕ}
    (hf : SphereMap Z f B D) {Ψ : ℂ ≃ₜ ℂ} {p P : ℂ} {t t' a a' : ℝ} (N : NeckAt Ψ p t t' P a a')
    (hqc : Continuous q) (hqf : ∀ y (z : ℂ), q y = z ↔ f y = (Ψ z : ℂ))
    (hq : IsCoveringMapOn q (ringIn (↑) p (Ioo (t' / 2) (2 * t)))) (hqf' : ∀ z, (q ⁻¹' {z}).Finite)
    (hB : ∀ u : ℂ, ‖u‖ ∈ Ioo (t' / 2) (2 * t) → Ψ (p + u) ∉ B) {k : ℕ} {G : ℂ → Z.S}
    (hG : AnnulusPiece (↑) p (Ioo (t' / 2) (2 * t)) q k G) :
    ∃ (γ : ℂ → Z.S) (d : ℂ), d ≠ 0 ∧ ‖d‖ ^ k = a' * t' / (a * t) ∧ NeckParam Z G k t t' γ d := by
  have ha := N.a_pos
  have ha' := N.a'_pos
  have hp := N.pos
  have hlt := N.lt
  have ht := N.t_pos
  have hw := N.width
  have hk := hG.pos
  have he : IsOpenEmbedding ((↑) : ℂ → OnePoint ℂ) := OnePoint.isOpenEmbedding_coe
  have hBr : ∀ w : ℂ, ‖w‖ ∈ Ioo (a' * (t' / 2)) (a * (2 * t)) → P + w ∉ B := fun w hw => by
    set u := Ψ.symm (P + w) - p with hu
    have h3 : Ψ (p + u) = P + w := by rw [hu, add_sub_cancel, Ψ.apply_symm_apply]
    rw [← h3]
    refine hB u ((N.ring_big u).2 ?_)
    rw [h3, add_sub_cancel_left]; exact hw
  have hfr : IsCoveringMapOn f (ringIn (↑) P (Ioo (a' * (t' / 2)) (a * (2 * t)))) := by
    refine hf.planeCover.cover.mono ?_
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨P + w, hBr w ?_, rfl⟩
    rw [mem_radial, pow_one] at hw; exact hw
  obtain ⟨g, ω, hω, hg, hgi, hout, hin⟩ :=
    exists_conformal_piece N hqc hf.cont hqf hq hfr hqf' hf.finite hG
  have hat : 0 < a * t := mul_pos ha ht
  have hat' : 0 < a' * t' := mul_pos ha' hp
  have hωn : ‖ω‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg ω) hk).1 (by rw [← norm_pow, hω, norm_one])
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hωn
  set ρ : ℂ := (posRoot k (a * t) : ℂ) with hρ
  have hρ0 : ρ ≠ 0 := by rw [hρ]; exact_mod_cast (posRoot_pos hat k).ne'
  set d : ℂ := ω * (posRoot k (a' * t') / posRoot k (a * t)) with hd
  have hdn : ‖d‖ ^ k = a' * t' / (a * t) := by
    rw [hd, norm_mul, hωn, one_mul, Complex.norm_div, div_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (posRoot_pos hat' k).le, Real.norm_of_nonneg (posRoot_pos hat k).le,
      posRoot_pow hat'.le hk, posRoot_pow hat.le hk]
  have hd0 : d ≠ 0 := mul_ne_zero hω0 (div_ne_zero (by exact_mod_cast (posRoot_pos hat' k).ne') hρ0)
  -- the annulus
  have hmem : ∀ z : ℂ, (‖d‖ < ‖z‖ ∧ ‖z‖ < 1) ↔ ρ * z ∈ radial (Ioo (a' * t') (a * t)) k := by
    intro z
    rw [mem_radial, hρ, norm_posRoot_mul_pow hat hk, mem_Ioo,
      ← pow_lt_pow_iff_left₀ (norm_nonneg d) (norm_nonneg z) hk, hdn, div_lt_iff₀ hat, mul_comm (a * t),
      ← pow_lt_one_iff_of_nonneg (norm_nonneg z) hk]
    exact and_congr Iff.rfl (by rw [← div_lt_one hat, mul_div_cancel_right₀ _ hat.ne'])
  have hsub : radial (Ioo (a' * t') (a * t)) k ⊆ radial (Ioo (a' * (t' / 2)) (a * (2 * t))) k :=
    fun v hv => ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  have hsub' : radial (Ioo t' t) k ⊆ radial (Ioo (t' / 2) (2 * t)) k :=
    fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  refine ⟨fun z => g (ρ * z), d, hd0, hdn, ⟨fun z h1 h2 => ?_, fun z hz z' hz' h => ?_, ?_, fun v h1 h2 => ?_,
    fun v h1 h2 => ?_⟩⟩
  · have := hg.holInto hf N.isRadii_big' hBr (hsub ((hmem z).1 ⟨h1, h2⟩))
    exact this.comp_analytic (τ := fun z => ρ * z) (by fun_prop)
  · exact mul_left_cancel₀ hρ0 (hg.inj (hsub ((hmem z).1 hz)) (hsub ((hmem z').1 hz')) h)
  · -- the images
    have h3 : (fun z => g (ρ * z)) '' {z | ‖d‖ < ‖z‖ ∧ ‖z‖ < 1} = g '' radial (Ioo (a' * t') (a * t)) k := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨_, (hmem z).1 hz, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        have h1 : ρ * (ρ⁻¹ * v) = v := mul_inv_cancel_left₀ hρ0 v
        exact ⟨ρ⁻¹ * v, (hmem _).2 (by rwa [h1]), by simp only [h1]⟩
    have h4 : ∀ v ∈ radial (Ioo (a' * (t' / 2)) (a * (2 * t))) k, ∀ v' ∈ radial (Ioo (t' / 2) (2 * t)) k,
        g v = G v' → (v ∈ radial (Ioo (a' * t') (a * t)) k ↔ v' ∈ radial (Ioo t' t) k) := by
      intro v hv v' hv' h
      have h5 := (hqf _ _).1 (hG.proj v' hv')
      rw [← h, hg.proj v hv] at h5
      have h6 := OnePoint.coe_injective h5
      have h7 := N.ring (v' ^ k)
      rw [← h6, add_sub_cancel_left, norm_pow, norm_pow] at h7
      exact h7.symm
    rw [h3]
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨v', hv', h⟩ := hgi.subset (mem_image_of_mem g (hsub hv))
      exact ⟨v', (h4 v (hsub hv) v' hv' h.symm).1 hv, h⟩
    · rintro ⟨v', hv', rfl⟩
      obtain ⟨v, hv, h⟩ := hgi.symm.subset (mem_image_of_mem G (hsub' hv'))
      exact ⟨v, (h4 v hv v' (hsub' hv') h).2 hv', h⟩
  · have ht0 : (posRoot k t : ℂ) ≠ 0 := by exact_mod_cast (posRoot_pos ht k).ne'
    rw [hout v h1 (by linarith)]
    congr 1
    rw [hρ, posRoot_mul ha.le ht.le]; push_cast; field_simp
  · have ht0 : (posRoot k t' : ℂ) ≠ 0 := by exact_mod_cast (posRoot_pos hp k).ne'
    rw [hin v (by linarith) h2]
    congr 1
    rw [hd, ← hρ, posRoot_mul ha'.le hp.le]; push_cast; field_simp

/-! ## 2. The map of the glued surfaces -/

/-- **The map from a homeomorphism.**  `Φ : S → S_Z` is holomorphic outside of the necks, and near the
circles of the necks it is compatible with the coordinates. -/
theorem exists_coverNeckMap {X Z : NodalSurface m} {N : ℕ} (𝔑 : NeckSystem X N)
    {κ : AlmostComplexStructure E2 X.S} (Φ : X.S ≃ₜ Z.S) {G : Fin N → ℂ → X.S} {k : Fin N → ℕ}
    {t t' : Fin N → ℝ} {γ : Fin N → ℂ → Z.S} {d d₀ : Fin N → ℂ} (hk : ∀ i, k i ≠ 0)
    (ht' : ∀ i, 0 < t' i) (ht : ∀ i, 4 * t' i < t i) (hd0 : ∀ i, d i ≠ 0) (hd₀ : ∀ i, d₀ i ≠ 0)
    (hs : ∀ i, 𝔑.s i ^ 2 = ‖d₀ i‖) (hsmall : ∀ i, ‖d i‖ < ‖d₀ i‖)
    (hv : ∀ i, (𝔑.v i).source = G i '' radial (Ioo (t' i) (t i)) (k i))
    (hvo : ∀ i v, t i / 2 < ‖v‖ ^ k i → ‖v‖ ^ k i < t i → 𝔑.v i (G i v) = v / (posRoot (k i) (t i) : ℂ))
    (hvi : ∀ i v, t' i < ‖v‖ ^ k i → ‖v‖ ^ k i < 2 * t' i →
      𝔑.v i (G i v) = d₀ i * v / (posRoot (k i) (t' i) : ℂ))
    (hγ : ∀ i, NeckParam Z (fun v => Φ (G i v)) (k i) (t i) (t' i) (γ i) (d i)) {W : Set X.S}
    (hWo : IsOpen W) (hW : ∀ p, (∀ i, p ∉ (𝔑.v i).source) → p ∈ W)
    (hWs : ∀ i, ∀ v ∈ radial (Ioo (t' i) (t i)) (k i), G i v ∈ W → ‖v‖ ^ k i < 2 * t' i ∨ t i / 2 < ‖v‖ ^ k i)
    (hol : ∀ p, (∀ i, p ∉ (𝔑.v i).source) → HolMapAt (withJ X κ) Z Φ p)
    (hmark : ∀ i, Φ (X.marked i) = Z.marked i) (hnode : Sym2.map Φ '' X.nodes = Z.nodes) :
    Nonempty (CoverNeckMap 𝔑 Z κ fun i => d i * (‖d₀ i‖ / d₀ i)) := by
  classical
  have hdn : ∀ i, ‖d i * ((‖d₀ i‖ : ℂ) / d₀ i)‖ = ‖d i‖ := fun i => by
    rw [norm_mul, Complex.norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hd₀ i)), mul_one]
  have hsk : ∀ i, 2 * 𝔑.s i ^ k i < 1 := fun i => by
    have h1 : 𝔑.s i ^ k i ≤ 𝔑.s i := pow_le_of_le_one (𝔑.s_pos i).le (by linarith [𝔑.s_lt i]) (hk i)
    linarith [𝔑.s_lt i]
  have huniq : ∀ {i i' p}, p ∈ (𝔑.v i).source → p ∈ (𝔑.v i').source → i = i' := fun {i i' p} h h' => by
    by_contra hne; exact disjoint_left.1 (𝔑.disjoint i i' hne) h h'
  let β' : Fin N → ℂ → Z.S := fun i z =>
    if 𝔑.s i < ‖z‖ then γ i z else γ i (d i * (‖d₀ i‖ / d₀ i) * z / (𝔑.s i ^ 2 : ℝ))
  let h : X.S → Z.S := fun p =>
    if hp : ∃ i, p ∈ (𝔑.v i).source then β' hp.choose (𝔑.v hp.choose p) else Φ p
  have h_in : ∀ i, ∀ p ∈ (𝔑.v i).source, h p = β' i (𝔑.v i p) := fun i p hp => by
    have hex : ∃ i, p ∈ (𝔑.v i).source := ⟨i, hp⟩
    have h1 : h p = β' hex.choose (𝔑.v hex.choose p) := dif_pos hex
    rw [h1, huniq hex.choose_spec hp]
  have h_out : ∀ p, (∀ i, p ∉ (𝔑.v i).source) → h p = Φ p := fun p hp =>
    dif_neg fun ⟨i, hi⟩ => hp i hi
  -- the images of the annuli
  have himg : ∀ i, γ i '' {z | ‖d i‖ < ‖z‖ ∧ ‖z‖ < 1} = Φ '' (𝔑.v i).source := fun i => by
    rw [(hγ i).image, hv i, image_image]
  -- `h` agrees with `Φ` near the complement of the necks
  have hhW : ∀ p ∈ W, h p = Φ p := by
    intro p hp
    by_cases hex : ∃ i, p ∈ (𝔑.v i).source
    · obtain ⟨i, hi⟩ := hex
      rw [h_in i p hi]
      have hi' := hi
      rw [hv i] at hi'
      obtain ⟨v, hv1, rfl⟩ := hi'
      have hki := hk i
      have hs0 := 𝔑.s_pos i
      rcases hWs i v hv1 hp with h2 | h2
      · rw [hvi i v hv1.1 h2]
        have hr := posRoot_pos (ht' i) (k i)
        have hr0 : (posRoot (k i) (t' i) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
        have h3 : ‖d₀ i * v / (posRoot (k i) (t' i) : ℂ)‖ ^ k i = (𝔑.s i ^ k i) ^ 2 * (‖v‖ ^ k i / t' i) := by
          rw [Complex.norm_div, norm_mul, div_pow, mul_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
            posRoot_pow (ht' i).le hki, ← hs i, ← pow_mul, ← pow_mul, mul_comm 2]
          ring
        have h4 : ¬ 𝔑.s i < ‖d₀ i * v / (posRoot (k i) (t' i) : ℂ)‖ := by
          rw [not_lt, ← pow_le_pow_iff_left₀ (norm_nonneg _) hs0.le hki, h3]
          have h5 : ‖v‖ ^ k i / t' i < 2 := by rw [div_lt_iff₀ (ht' i)]; exact h2
          have h6 : 0 < 𝔑.s i ^ k i := pow_pos hs0 _
          nlinarith [hsk i, mul_pos h6 h6]
        change (if _ then _ else _) = _
        rw [if_neg h4, hs i]
        have h7 := (hγ i).inner v hv1.1 h2
        refine Eq.trans (congrArg (γ i) ?_) h7.symm
        have h8 : (‖d₀ i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hd₀ i)
        have h9 := hd₀ i
        field_simp
      · rw [hvo i v h2 hv1.2]
        have ht0 : 0 < t i := by linarith [ht i, ht' i]
        have hr := posRoot_pos ht0 (k i)
        have h3 : ‖v / (posRoot (k i) (t i) : ℂ)‖ ^ k i = ‖v‖ ^ k i / t i := by
          rw [Complex.norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, posRoot_pow ht0.le hki]
        have h4 : 𝔑.s i < ‖v / (posRoot (k i) (t i) : ℂ)‖ := by
          rw [← pow_lt_pow_iff_left₀ hs0.le (norm_nonneg _) hki, h3, lt_div_iff₀ ht0]
          nlinarith [hsk i]
        change (if _ then _ else _) = _
        rw [if_pos h4]
        exact ((hγ i).outer v h2 hv1.2).symm
    · exact h_out p fun i hi => hex ⟨i, hi⟩
  have hns : ∀ x ∈ nodalPts X, ∀ i, x ∉ (𝔑.v i).source := fun x hx i hi =>
    disjoint_left.1 (𝔑.off_disks ⟨x, hx⟩ i) (𝔑.𝒟.self_mem_cdisk ⟨x, hx⟩ zero_le_one) hi
  refine ⟨⟨h, γ, fun i => ?_, fun i => ?_, fun i v h1 h2 => ?_, fun i i' v v' h1 h2 h3 h4 h5 => ?_,
    fun i p hp h1 => ?_, fun i p hp h1 => ?_, fun p hp => ?_, fun p q hp hq h1 => ?_,
    fun p hp i v h1 h2 h3 => ?_, fun y => ?_, fun i => ?_, ?_⟩⟩
  · exact norm_ne_zero_iff.1 (by rw [hdn]; exact norm_ne_zero_iff.2 (hd0 i))
  · rw [hdn, hs]; exact hsmall i
  · rw [hdn] at h1; exact (hγ i).hol v h1 h2
  · rw [hdn] at h1 h3
    have h6 : γ i v ∈ Φ '' (𝔑.v i).source := himg i ▸ mem_image_of_mem (γ i) ⟨h1, h2⟩
    have h7 : γ i v ∈ Φ '' (𝔑.v i').source := h5 ▸ himg i' ▸ mem_image_of_mem (γ i') ⟨h3, h4⟩
    obtain ⟨p, hp, hp'⟩ := h6
    obtain ⟨p', hp2, hp2'⟩ := h7
    obtain rfl : p = p' := Φ.injective (hp'.trans hp2'.symm)
    obtain rfl := huniq hp hp2
    exact ⟨rfl, (hγ i).inj ⟨h1, h2⟩ ⟨h3, h4⟩ h5⟩
  · rw [h_in i p hp]; exact if_pos h1
  · rw [h_in i p hp]; exact if_neg (not_lt.2 h1.le)
  · obtain ⟨φ, hφ, hpφ, hh⟩ := hol p hp
    have h1 : ∀ᶠ y in 𝓝 p, h y = Φ y := by filter_upwards [hWo.mem_nhds (hW p hp)] with y hy using hhW y hy
    refine ⟨φ, hφ, hpφ, hh.congr ?_⟩
    have h2 := φ.continuousAt_symm (φ.map_source hpφ)
    rw [ContinuousAt, φ.left_inv hpφ] at h2
    exact (h2.eventually h1).mono fun z hz => hz.symm
  · rw [h_out p hp, h_out q hq] at h1; exact Φ.injective h1
  · rw [hdn] at h1
    have h6 : γ i v ∈ Φ '' (𝔑.v i).source := himg i ▸ mem_image_of_mem (γ i) ⟨h1, h2⟩
    obtain ⟨p', hp', h7⟩ := h6
    rw [h_out p hp, ← h7] at h3
    exact hp i (Φ.injective h3 ▸ hp')
  · obtain ⟨p, rfl⟩ := Φ.surjective y
    by_cases hex : ∃ i, p ∈ (𝔑.v i).source
    · obtain ⟨i, hi⟩ := hex
      right
      obtain ⟨z, hz, hz'⟩ := (himg i).symm.subset (mem_image_of_mem Φ hi)
      exact ⟨i, z, by rw [hdn]; exact hz.1, hz.2, hz'⟩
    · left
      have : ∀ i, p ∉ (𝔑.v i).source := fun i hi => hex ⟨i, hi⟩
      exact ⟨p, this, h_out p this⟩
  · rw [h_out _ fun e => 𝔑.off_marked i e]; exact hmark i
  · rw [← hnode]
    refine image_congr fun e he => ?_
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨hx, hy⟩ := mem_nodalPts_of_mem_nodes he
      rw [Sym2.map_mk, Sym2.map_mk, h_out x (hns x hx), h_out y (hns y hy)]

end GWMemoir.General
