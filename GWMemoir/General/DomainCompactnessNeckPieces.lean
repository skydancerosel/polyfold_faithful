import GWMemoir.General.DomainCompactnessSphereMaps
import GWMemoir.General.DomainCompactnessAnnuli

/-!
# The components over a neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.2: a tool for the
compactness of the space of stable noded surfaces.

Over a neck of the model plane a component of the cover has a parametrization `G` by the coordinate of the
model plane, `q(G(v)) = p + v^k`, and a holomorphic parametrization `g`, `f(g(v)) = P + v^k`.

* `NeckAt`: a neck, for one map `Ψ`; `PlaneNeck.at`.
* `AnnulusPiece.restrict`, `AnnulusPiece.reparam`: smaller annuli, and multiplication of the coordinate.
* `AnnulusPiece.subset_of_preconnected`: a connected set over the annulus which meets a component lies
  in it.
* **`exists_conformal_piece`**: `G(v) = g(a^{1/k} v)` near the outer circle, and
  `G(v) = g(ω a'^{1/k} v)`, `ω^k = 1`, near the inner circle.
* `AnnulusPiece.holInto`: `g` is holomorphic.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open Complex (exp)

noncomputable section

namespace GWMemoir.General

/-! ## 1. Roots -/

/-- The positive `k`-th root. -/
def posRoot (k : ℕ) (a : ℝ) : ℝ := a ^ ((k : ℝ)⁻¹)

lemma posRoot_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < posRoot k a := Real.rpow_pos_of_pos ha _

lemma posRoot_pow {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (hk : k ≠ 0) : posRoot k a ^ k = a :=
  Real.rpow_inv_natCast_pow ha hk

lemma norm_posRoot_mul_pow {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : k ≠ 0) (v : ℂ) :
    ‖(posRoot k a : ℂ) * v‖ ^ k = a * ‖v‖ ^ k := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (posRoot_pos ha k).le, posRoot_pow ha.le hk]

/-! ## 2. Annuli -/

section Pieces

variable {B V : Type} [TopologicalSpace B] [TopologicalSpace V] {e : ℂ → B} {p P : ℂ} {J J₁ : Set ℝ}
  {q f : V → B} {k : ℕ} {g : ℂ → V}

lemma mem_radial {v : ℂ} : v ∈ radial J k ↔ ‖v‖ ^ k ∈ J := Iff.rfl

lemma mem_ringIn (he : Injective e) {w : ℂ} : e (p + w) ∈ ringIn e p J ↔ ‖w‖ ∈ J := by
  constructor
  · rintro ⟨w', hw', h⟩
    have : w' = w := add_left_cancel (he h)
    rw [← this]
    have h1 : ‖w'‖ ^ 1 ∈ J := hw'
    rwa [pow_one] at h1
  · intro h; exact ⟨w, by change ‖w‖ ^ 1 ∈ J; rwa [pow_one], rfl⟩

lemma AnnulusPiece.mem_iff (he : Injective e) (h : AnnulusPiece e p J q k g) (y : V)
    (hy : y ∈ g '' radial J k) : y ∈ g '' radial J₁ k ∨ q y ∉ ringIn e p J₁ := by
  obtain ⟨v, hv, rfl⟩ := hy
  by_cases h1 : v ∈ radial J₁ k
  · exact Or.inl ⟨v, h1, rfl⟩
  · right
    rw [h.proj v hv, mem_ringIn he, norm_pow]
    exact h1

/-- **A component over a smaller annulus.** -/
theorem AnnulusPiece.restrict (hJ₁ : IsRadii J₁) (he : IsOpenEmbedding e) (hq : Continuous q)
    (h : AnnulusPiece e p J q k g) (hs : J₁ ⊆ J) : AnnulusPiece e p J₁ q k g := by
  have hs' : radial J₁ k ⊆ radial J k := fun v hv => hs hv
  refine ⟨h.pos, h.cont.mono hs', fun v hv => h.proj v (hs' hv), h.inj.mono hs', ?_⟩
  have h1 : g '' radial J₁ k = g '' radial J k ∩ q ⁻¹' ringIn e p J₁ := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨⟨v, hs' hv, rfl⟩, ?_⟩
      rw [mem_preimage, h.proj v (hs' hv), mem_ringIn he.injective, norm_pow]; exact hv
    · rintro ⟨h2, h3⟩; exact (h.mem_iff he.injective y h2).resolve_right (not_not.2 h3)
  rw [h1]
  refine h.isOpen.inter (IsOpen.preimage hq ?_)
  have h2 : ringIn e p J₁ = e '' ((fun w => p + w) '' radial J₁ 1) := by rw [ringIn, ← image_image]
  rw [h2]
  exact he.isOpenMap _ ((Homeomorph.addLeft p).isOpenMap _ (hJ₁.isOpen_radial 1))

/-- **Multiplication of the coordinate.** -/
theorem AnnulusPiece.reparam (h : AnnulusPiece e p J q k g) {c : ℂ} (hc : c ≠ 0)
    (hr : ∀ v, v ∈ radial J₁ k ↔ c * v ∈ radial J k)
    (hp : ∀ v ∈ radial J₁ k, f (g (c * v)) = e (P + v ^ k)) :
    AnnulusPiece e P J₁ f k (fun v => g (c * v)) ∧
      (fun v => g (c * v)) '' radial J₁ k = g '' radial J k := by
  have hi : (fun v => g (c * v)) '' radial J₁ k = g '' radial J k := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨_, (hr v).1 hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      have h1 : c * (c⁻¹ * v) = v := mul_inv_cancel_left₀ hc v
      exact ⟨c⁻¹ * v, (hr _).2 (by rwa [h1]), by simp only [h1]⟩
  refine ⟨⟨h.pos, h.cont.comp (by fun_prop) fun v hv => (hr v).1 hv, hp, fun v hv v' hv' he => ?_, ?_⟩, hi⟩
  · exact mul_left_cancel₀ hc (h.inj ((hr v).1 hv) ((hr v').1 hv') he)
  · rw [hi]; exact h.isOpen

lemma isPreconnected_radial (hJ : IsRadii J) (hk : k ≠ 0) : IsPreconnected (radial J k) := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have h1 : (fun ζ => exp (ζ / k)) '' strip J = radial J k := by
    ext v
    constructor
    · rintro ⟨ζ, hζ, rfl⟩; change exp (ζ / k) ∈ _; rw [← mul_mem_strip, mul_div_cancel₀ _ hk']; exact hζ
    · intro hv
      refine ⟨k * Complex.log v, ?_, ?_⟩
      · rw [mul_mem_strip, Complex.exp_log (hJ.ne_zero hk hv)]; exact hv
      · simp only [mul_div_cancel_left₀ _ hk', Complex.exp_log (hJ.ne_zero hk hv)]
  rw [← h1]
  exact hJ.convex_strip.isPreconnected.image _ (by fun_prop)

/-- **A connected set over the annulus which meets a component lies in it.** -/
theorem AnnulusPiece.subset_of_preconnected (hJ : IsRadii J) (he : IsOpenEmbedding e)
    (hq : IsCoveringMapOn q (ringIn e p J)) (hf : ∀ z ∈ ringIn e p J, (q ⁻¹' {z}).Finite)
    (h : AnnulusPiece e p J q k g) {C : Set V} (hC : IsPreconnected C) (hCr : ∀ y ∈ C, q y ∈ ringIn e p J)
    (hne : (C ∩ g '' radial J k).Nonempty) : C ⊆ g '' radial J k := by
  classical
  have h1 : ∀ y : {y : V // q y ∈ ringIn e p J}, ∃ k' g', AnnulusPiece e p J q k' g' ∧ y.1 ∈ g' '' radial J k' :=
    fun y => exists_annulusPiece hJ he hq hf y.2
  choose k' g' hg' hy' using h1
  let W : Set V := ⋃ y : {y : {y : V // q y ∈ ringIn e p J} // y.1 ∉ g '' radial J k}, g' y.1 '' radial J (k' y.1)
  refine IsPreconnected.subset_left_of_subset_union h.isOpen (isOpen_iUnion fun y => (hg' y.1).isOpen)
    (v := W) ?_ (fun y hy => ?_) hne hC
  · refine disjoint_iUnion_right.2 fun y => ?_
    by_contra h2
    have h3 := h.image_eq hJ he.injective hq (hg' y.1) (not_disjoint_iff_nonempty_inter.1 h2)
    exact y.2 (h3.symm.subset (hy' y.1))
  · by_cases h2 : y ∈ g '' radial J k
    · exact Or.inl h2
    · exact Or.inr (mem_iUnion.2 ⟨⟨⟨y, hCr y hy⟩, h2⟩, hy' _⟩)

end Pieces

/-! ## 3. A neck -/

/-- **A neck for one map**: the annulus `{t' < |z - p| < t}`; near its circles `Ψ` is affine. -/
structure NeckAt (Ψ : ℂ ≃ₜ ℂ) (p : ℂ) (t t' : ℝ) (P : ℂ) (a a' : ℝ) : Prop where
  pos : 0 < t'
  lt : 4 * t' < t
  a_pos : 0 < a
  a'_pos : 0 < a'
  outer : ∀ u, t / 2 ≤ ‖u‖ → ‖u‖ ≤ 2 * t → Ψ (p + u) = P + a * u
  inner : ∀ u, t' / 2 ≤ ‖u‖ → ‖u‖ ≤ 2 * t' → Ψ (p + u) = P + a' * u
  ring : ∀ u, (t' < ‖u‖ ∧ ‖u‖ < t) ↔ (a' * t' < ‖Ψ (p + u) - P‖ ∧ ‖Ψ (p + u) - P‖ < a * t)

lemma PlaneNeck.at {Ψ : ℕ → ℂ ≃ₜ ℂ} (N : PlaneNeck fun n => Ψ n) (n : ℕ) :
    NeckAt (Ψ n) N.p N.t N.t' (N.P n) (N.a n) (N.a' n) :=
  ⟨N.pos, N.lt, N.a_pos n, N.a'_pos n, N.outer n, N.inner n, N.ring n⟩

namespace NeckAt

variable {Ψ : ℂ ≃ₜ ℂ} {p : ℂ} {t t' : ℝ} {P : ℂ} {a a' : ℝ} (N : NeckAt Ψ p t t' P a a')
include N

lemma t_pos : 0 < t := by linarith [N.pos, N.lt]

lemma width : a' * t' < a * t := by
  have h1 : ‖((t / 2 : ℝ) : ℂ)‖ = t / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [N.t_pos])]
  have := (N.ring ((t / 2 : ℝ) : ℂ)).1 ⟨by rw [h1]; linarith [N.lt, N.pos], by rw [h1]; linarith [N.t_pos]⟩
  exact this.1.trans this.2

private lemma norm_div {c : ℝ} (hc : 0 < c) (v : ℂ) : ‖v / c‖ = ‖v‖ / c := by
  rw [Complex.norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]

/-- The larger annulus. -/
lemma ring_big (u : ℂ) : ‖u‖ ∈ Ioo (t' / 2) (2 * t) ↔ ‖Ψ (p + u) - P‖ ∈ Ioo (a' * (t' / 2)) (a * (2 * t)) := by
  have ha := N.a_pos
  have ha' := N.a'_pos
  have hp := N.pos
  have hlt := N.lt
  have hw := N.width
  have hn : ∀ {c : ℝ}, 0 < c → ‖P + c * u - P‖ = c * ‖u‖ := fun {c} hc => by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_or_gt ‖u‖ t' with h3 | h3
    · rw [N.inner u h1.le (by linarith), hn ha']
      exact ⟨mul_lt_mul_of_pos_left h1 ha', by nlinarith⟩
    · rcases lt_or_ge ‖u‖ t with h4 | h4
      · obtain ⟨h5, h6⟩ := (N.ring u).1 ⟨h3, h4⟩
        exact ⟨by nlinarith, by nlinarith⟩
      · rw [N.outer u (by linarith) h2.le, hn ha]
        exact ⟨by nlinarith, mul_lt_mul_of_pos_left h2 ha⟩
  · rintro ⟨h1, h2⟩
    set v := Ψ (p + u) - P with hv
    have hv' : Ψ (p + u) = P + v := by rw [hv]; ring
    have key : ∀ {c : ℝ}, 0 < c → Ψ (p + v / c) = P + c * (v / c) → u = v / c := fun {c} hc h => by
      have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      rw [mul_div_cancel₀ _ hc', ← hv'] at h
      exact (add_left_cancel (Ψ.injective h)).symm
    rcases le_or_gt ‖v‖ (a' * t') with h3 | h3
    · have h4 : ‖v / a'‖ = ‖v‖ / a' := norm_div N ha' v
      have h5 : t' / 2 < ‖v‖ / a' := by rw [lt_div_iff₀ ha']; linarith
      have h6 : ‖v‖ / a' ≤ t' := by rw [div_le_iff₀ ha']; linarith
      rw [key ha' (N.inner _ (by rw [h4]; exact h5.le) (by rw [h4]; linarith)), h4]
      exact ⟨h5, by linarith⟩
    · rcases lt_or_ge ‖v‖ (a * t) with h4 | h4
      · obtain ⟨h5, h6⟩ := (N.ring u).2 ⟨h3, h4⟩
        exact ⟨by linarith, by linarith⟩
      · have h5 : ‖v / a‖ = ‖v‖ / a := norm_div N ha v
        have h6 : t ≤ ‖v‖ / a := by rw [le_div_iff₀ ha]; linarith
        have h7 : ‖v‖ / a < 2 * t := by rw [div_lt_iff₀ ha]; linarith
        rw [key ha (N.outer _ (by rw [h5]; linarith) (by rw [h5]; linarith)), h5]
        exact ⟨by linarith, h7⟩

lemma isRadii_big : IsRadii (Ioo (t' / 2) (2 * t)) :=
  isRadii_Ioo (by linarith [N.pos]) (by linarith [N.pos, N.lt])

lemma isRadii_big' : IsRadii (Ioo (a' * (t' / 2)) (a * (2 * t))) :=
  isRadii_Ioo (mul_nonneg N.a'_pos.le (by linarith [N.pos])) (by
    nlinarith [N.width, N.pos, N.a'_pos, N.a_pos, N.t_pos])

end NeckAt

/-! ## 4. The two parametrizations -/

section Conformal

variable {V : Type} [TopologicalSpace V] {Ψ : ℂ ≃ₜ ℂ} {p : ℂ} {t t' : ℝ} {P : ℂ} {a a' : ℝ}
  {q f : V → OnePoint ℂ} {k : ℕ} {G : ℂ → V}

/-- **The holomorphic parametrization of a component over a neck.** -/
theorem exists_conformal_piece (N : NeckAt Ψ p t t' P a a') (hqc : Continuous q) (hfc : Continuous f)
    (hqf : ∀ y (z : ℂ), q y = z ↔ f y = (Ψ z : ℂ))
    (hq : IsCoveringMapOn q (ringIn (↑) p (Ioo (t' / 2) (2 * t))))
    (hf : IsCoveringMapOn f (ringIn (↑) P (Ioo (a' * (t' / 2)) (a * (2 * t)))))
    (hqf' : ∀ z, (q ⁻¹' {z}).Finite) (hff : ∀ z, (f ⁻¹' {z}).Finite)
    (hG : AnnulusPiece (↑) p (Ioo (t' / 2) (2 * t)) q k G) :
    ∃ (g : ℂ → V) (ω : ℂ), ω ^ k = 1 ∧
      AnnulusPiece (↑) P (Ioo (a' * (t' / 2)) (a * (2 * t))) f k g ∧
      g '' radial (Ioo (a' * (t' / 2)) (a * (2 * t))) k = G '' radial (Ioo (t' / 2) (2 * t)) k ∧
      (∀ v, t / 2 < ‖v‖ ^ k → ‖v‖ ^ k < 2 * t → G v = g (posRoot k a * v)) ∧
      (∀ v, t' / 2 < ‖v‖ ^ k → ‖v‖ ^ k < 2 * t' → G v = g (ω * (posRoot k a' * v))) := by
  have ha := N.a_pos
  have ha' := N.a'_pos
  have hp := N.pos
  have hlt := N.lt
  have ht := N.t_pos
  have hw := N.width
  have he : IsOpenEmbedding ((↑) : ℂ → OnePoint ℂ) := OnePoint.isOpenEmbedding_coe
  have hk := hG.pos
  set J := Ioo (t' / 2) (2 * t) with hJdef
  set J' := Ioo (a' * (t' / 2)) (a * (2 * t)) with hJ'def
  have hJ : IsRadii J := N.isRadii_big
  have hJ' : IsRadii J' := N.isRadii_big'
  -- the two rings have the same preimage
  have hpre : ∀ y, q y ∈ ringIn (↑) p J ↔ f y ∈ ringIn (↑) P J' := by
    intro y
    constructor
    · rintro ⟨u, hu, h⟩
      have h1 := (hqf y (p + u)).1 h.symm
      have h2 : ‖u‖ ∈ J := by have : ‖u‖ ^ 1 ∈ J := hu; rwa [pow_one] at this
      rw [h1, show Ψ (p + u) = P + (Ψ (p + u) - P) by ring, mem_ringIn he.injective]
      exact (N.ring_big u).1 h2
    · rintro ⟨w, hw, h⟩
      have h2 : ‖w‖ ∈ J' := by have : ‖w‖ ^ 1 ∈ J' := hw; rwa [pow_one] at this
      set u := Ψ.symm (P + w) - p with hu
      have h3 : Ψ (p + u) = P + w := by rw [hu, add_sub_cancel, Ψ.apply_symm_apply]
      have h4 : q y = (p + u : ℂ) := (hqf y (p + u)).2 (by rw [h3]; exact h.symm)
      rw [h4, mem_ringIn he.injective, N.ring_big u, h3, add_sub_cancel_left]; exact h2
  -- the parametrization `G` near a circle, in the coordinate of `f`
  have rim : ∀ {c r r' : ℝ}, 0 < c → 0 ≤ r → r < r' → Ioo r r' ⊆ J →
      (∀ u : ℂ, r < ‖u‖ → ‖u‖ < r' → Ψ (p + u) = P + c * u) →
      AnnulusPiece (↑) P (Ioo (c * r) (c * r')) f k (fun v => G ((posRoot k c : ℂ)⁻¹ * v)) ∧
      (fun v => G ((posRoot k c : ℂ)⁻¹ * v)) '' radial (Ioo (c * r) (c * r')) k = G '' radial (Ioo r r') k := by
    intro c r r' hc hr hrr hs hΨ
    have hρ : (posRoot k c : ℂ) ≠ 0 := by exact_mod_cast (posRoot_pos hc k).ne'
    have hn : ∀ v : ℂ, ‖(posRoot k c : ℂ)⁻¹ * v‖ ^ k = ‖v‖ ^ k / c := fun v => by
      rw [eq_div_iff hc.ne', mul_comm, ← norm_posRoot_mul_pow hc hk, mul_inv_cancel_left₀ hρ]
    have hv : ∀ v : ℂ, v ∈ radial (Ioo (c * r) (c * r')) k ↔ (posRoot k c : ℂ)⁻¹ * v ∈ radial (Ioo r r') k := by
      intro v
      change (_ < _ ∧ _ < _) ↔ (_ < _ ∧ _ < _)
      rw [hn, lt_div_iff₀ hc, div_lt_iff₀ hc, mul_comm r, mul_comm r']
    refine (hG.restrict (isRadii_Ioo hr hrr) he hqc hs).reparam (inv_ne_zero hρ) hv fun v h1 => ?_
    have h2 := (hv v).1 h1
    have h3 := hG.proj _ (hs h2 : _ ∈ radial J k)
    have h4 := (hqf _ _).1 h3
    rw [h4]
    have h5 : ((posRoot k c : ℂ)⁻¹ * v) ^ k = v ^ k / c := by
      rw [mul_pow, inv_pow, ← Complex.ofReal_pow, posRoot_pow hc.le hk]; ring
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [hΨ _ (by rw [norm_pow]; exact h2.1) (by rw [norm_pow]; exact h2.2), h5, mul_div_cancel₀ _ hc']
  -- the outer circle
  obtain ⟨A1, A1i⟩ := rim ha (r := t / 2) (r' := 2 * t) (by linarith) (by linarith)
    (Ioo_subset_Ioo_left (by linarith)) fun u h1 h2 => N.outer u h1.le h2.le
  have hv0 : ‖(posRoot k t : ℂ)‖ ^ k = t := by
    rw [Complex.norm_real, Real.norm_of_nonneg (posRoot_pos ht k).le, posRoot_pow ht.le hk]
  set v₀ : ℂ := (posRoot k t : ℂ) with hv₀
  have hv0J : v₀ ∈ radial J k := by
    change ‖v₀‖ ^ k ∈ J; rw [hv0]; exact ⟨by linarith, by linarith⟩
  have hv0o : v₀ ∈ radial (Ioo (t / 2) (2 * t)) k := by
    rw [mem_radial]; rw [hv0]; exact ⟨by linarith, by linarith⟩
  have hGr : ∀ v ∈ radial J k, f (G v) ∈ ringIn (↑) P J' := fun v hv =>
    (hpre _).1 (by rw [hG.proj v hv]; exact ringIn_of_pow hv)
  obtain ⟨k₁, g₁, hg₁, hy₁⟩ := exists_annulusPiece hJ' he hf (fun z _ => hff z) (hGr v₀ hv0J)
  have hso : Ioo (a * (t / 2)) (a * (2 * t)) ⊆ J' := Ioo_subset_Ioo_left (by nlinarith)
  have hRo : IsRadii (Ioo (a * (t / 2)) (a * (2 * t))) :=
    isRadii_Ioo (mul_nonneg ha.le (by linarith)) (by nlinarith)
  have hmono : ∀ {J₁ : Set ℝ}, J₁ ⊆ J' → ringIn ((↑) : ℂ → OnePoint ℂ) P J₁ ⊆ ringIn (↑) P J' :=
    fun hs => image_mono fun v hv => hs hv
  have A2 := hg₁.restrict hRo he hfc hso
  have hA1 : G v₀ ∈ (fun v => G ((posRoot k a : ℂ)⁻¹ * v)) '' radial (Ioo (a * (t / 2)) (a * (2 * t))) k := by
    rw [A1i]; exact mem_image_of_mem G hv0o
  have hA2 : G v₀ ∈ g₁ '' radial (Ioo (a * (t / 2)) (a * (2 * t))) k₁ := by
    refine (hg₁.mem_iff he.injective _ hy₁).resolve_right (not_not.2 ?_)
    obtain ⟨v, hv, h⟩ := hA1
    rw [← h, A1.proj v hv]; exact ringIn_of_pow hv
  obtain ⟨rfl, u, hu, hrot⟩ := A1.exists_rotation hRo he.injective (hf.mono (hmono hso)) A2 ⟨_, hA1, hA2⟩
  have hu0 : u ≠ 0 := by rintro rfl; rw [zero_pow hk] at hu; exact zero_ne_one hu
  have hun : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg u) hk).1 (by rw [← norm_pow, hu, norm_one])
  obtain ⟨hg, hgi⟩ := hg₁.reparam (f := f) (P := P) (J₁ := J') hu0
    (fun v => by change ‖v‖ ^ k ∈ J' ↔ ‖u * v‖ ^ k ∈ J'; rw [norm_mul, hun, one_mul])
    (fun v hv => by
      have h1 : u * v ∈ radial J' k := by
        change ‖u * v‖ ^ k ∈ J'; rw [norm_mul, hun, one_mul]; exact hv
      rw [hg₁.proj _ h1, mul_pow, hu, one_mul])
  set g : ℂ → V := fun v => g₁ (u * v) with hgdef
  have hρ : (posRoot k a : ℂ) ≠ 0 := by exact_mod_cast (posRoot_pos ha k).ne'
  have hρ' : (posRoot k a' : ℂ) ≠ 0 := by exact_mod_cast (posRoot_pos ha' k).ne'
  have hout : ∀ v : ℂ, t / 2 < ‖v‖ ^ k → ‖v‖ ^ k < 2 * t → G v = g (posRoot k a * v) := by
    intro v h1 h2
    have := hrot (posRoot k a * v) (by
      rw [mem_radial]
      rw [norm_posRoot_mul_pow ha hk]
      exact ⟨mul_lt_mul_of_pos_left h1 ha, mul_lt_mul_of_pos_left h2 ha⟩)
    rwa [inv_mul_cancel_left₀ hρ] at this
  -- the images
  have hy0 : G v₀ ∈ g '' radial J' k := by rw [hgi]; exact hy₁
  have hi : g '' radial J' k = G '' radial J k := by
    refine Subset.antisymm ?_ ?_
    · refine hG.subset_of_preconnected hJ he hq (fun z _ => hqf' z)
        ((isPreconnected_radial hJ' hk).image _ hg.cont) ?_ ⟨_, hy0, mem_image_of_mem G hv0J⟩
      rintro _ ⟨v, hv, rfl⟩
      rw [hpre, hg.proj v hv]; exact ringIn_of_pow hv
    · refine hg.subset_of_preconnected hJ' he hf (fun z _ => hff z)
        ((isPreconnected_radial hJ hk).image _ hG.cont) ?_ ⟨_, mem_image_of_mem G hv0J, hy0⟩
      rintro _ ⟨v, hv, rfl⟩
      exact hGr v hv
  -- the inner circle
  obtain ⟨A3, A3i⟩ := rim ha' (r := t' / 2) (r' := 2 * t') (by linarith) (by linarith)
    (Ioo_subset_Ioo_right (by linarith)) fun u h1 h2 => N.inner u h1.le h2.le
  have hsi : Ioo (a' * (t' / 2)) (a' * (2 * t')) ⊆ J' := Ioo_subset_Ioo_right (by nlinarith)
  have hRi : IsRadii (Ioo (a' * (t' / 2)) (a' * (2 * t'))) :=
    isRadii_Ioo (mul_nonneg ha'.le (by linarith)) (by nlinarith)
  have A4 := hg.restrict hRi he hfc hsi
  have hv1 : ‖(posRoot k t' : ℂ)‖ ^ k = t' := by
    rw [Complex.norm_real, Real.norm_of_nonneg (posRoot_pos hp k).le, posRoot_pow hp.le hk]
  have hv1J : (posRoot k t' : ℂ) ∈ radial J k := by
    change ‖_‖ ^ k ∈ J; rw [hv1]; exact ⟨by linarith, by linarith⟩
  have hA3 : G (posRoot k t' : ℂ) ∈
      (fun v => G ((posRoot k a' : ℂ)⁻¹ * v)) '' radial (Ioo (a' * (t' / 2)) (a' * (2 * t'))) k := by
    rw [A3i]
    refine mem_image_of_mem G ?_
    rw [mem_radial]; rw [hv1]; exact ⟨by linarith, by linarith⟩
  have hA4 : G (posRoot k t' : ℂ) ∈ g '' radial (Ioo (a' * (t' / 2)) (a' * (2 * t'))) k := by
    refine (hg.mem_iff he.injective _ (hi ▸ mem_image_of_mem G hv1J)).resolve_right (not_not.2 ?_)
    obtain ⟨v, hv, h⟩ := hA3
    rw [← h, A3.proj v hv]; exact ringIn_of_pow hv
  obtain ⟨-, ω, hω, hrot'⟩ := A3.exists_rotation hRi he.injective (hf.mono (hmono hsi)) A4 ⟨_, hA3, hA4⟩
  refine ⟨g, ω, hω, hg, hi, hout, fun v h1 h2 => ?_⟩
  have := hrot' (posRoot k a' * v) (by
    rw [mem_radial]
    rw [norm_posRoot_mul_pow ha' hk]
    exact ⟨mul_lt_mul_of_pos_left h1 ha', mul_lt_mul_of_pos_left h2 ha'⟩)
  rwa [inv_mul_cancel_left₀ hρ'] at this

end Conformal

/-- **The parametrization is holomorphic.** -/
theorem AnnulusPiece.holInto {m : ℕ} {Z : NodalSurface m} {f : Z.S → OnePoint ℂ} {B : Set ℂ} {D : ℕ}
    (hf : SphereMap Z f B D) {P : ℂ} {J : Set ℝ} (hJ : IsRadii J) {k : ℕ} {g : ℂ → Z.S}
    (h : AnnulusPiece (↑) P J f k g) (hB : ∀ w : ℂ, ‖w‖ ∈ J → P + w ∉ B) {v : ℂ} (hv : v ∈ radial J k) :
    HolInto Z g v := by
  have hO := (hJ.isOpen_radial k).mem_nhds hv
  have hc : ContinuousAt g v := h.cont.continuousAt hO
  obtain ⟨χ, hχ, hm, h1⟩ := hf.chart (g v) (P + v ^ k) (h.proj v hv)
    (hB _ (by rw [norm_pow]; exact hv))
  refine ⟨hc, χ, hχ, hm, ?_⟩
  have h2 : AnalyticAt ℂ (fun w : ℂ => P + w ^ k) v := by fun_prop
  refine h2.congr ?_
  filter_upwards [hO, hc.eventually (χ.open_source.mem_nhds hm)] with w hw hw'
  exact OnePoint.coe_injective ((h.proj w hw).symm.trans (h1 _ hw'))

end GWMemoir.General
