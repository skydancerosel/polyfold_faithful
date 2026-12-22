import GWMemoir.P1Prop19

/-!
# Limits of sequences of Möbius maps of `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (properness of
the chart family at nodal points).  The uniqueness of limits of stable maps compares two sequences
of parametrizations of the same spheres; their transition maps are holomorphic automorphisms `Φ_n`
of `S²`.  Along an ultrafilter `l` on `ℕ` such a sequence either converges to a holomorphic
automorphism, or converges to a constant away from one point.

The proof uses the invariance of the cross-ratio of the chordal distances: with
`s(x, y) = 1 − ⟨x, y⟩`, `s(M_p x, M_p y) D(x) D(y) = c² s(x, y)` (`p1pq_mob_s`).

## Main results

* `p1pq_lim`: every sequence in `S²` converges along an ultrafilter;
* `p1pq_mob_s`, **`p1pq_cross`**: the invariance of the cross-ratio;
* `P1pqCv l Φ φ`, `P1pqDg l Φ a b`: convergence to `φ`, and to the constant `b` away from `a`;
  `P1pqCv.symm`, `P1pqDg.symm`: the inverses;
* **`p1pq_dich`**: one of the two holds;
* **`p1pq_cv_three`**: if three sequences with distinct limits have images with distinct limits,
  then `Φ_n` converges;
* `p1pq_const_of`: a continuous map of `S²` constant off two points is constant.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. The cross-ratio of the chordal distances -/

/-- `s(x, y) = 1 − ⟨x, y⟩ = ‖x − y‖²/2`. -/
def p1pqS (x y : S2) : ℝ := 1 - inner ℝ (x : E3) y

lemma p1pqS_pos {x y : S2} (h : x ≠ y) : 0 < p1pqS x y := p1m_lam_pos h

lemma p1pqS_self (x : S2) : p1pqS x x = 0 := by
  rw [p1pqS, real_inner_self_eq_norm_sq, p1m_norm]; norm_num

lemma p1pqS_eq_zero {x y : S2} (h : p1pqS x y = 0) : x = y := by
  by_contra hne
  exact (p1pqS_pos hne).ne' h

lemma p1pq_continuous_S : Continuous fun q : S2 × S2 => p1pqS q.1 q.2 :=
  continuous_const.sub ((continuous_subtype_val.comp continuous_fst).inner
    (continuous_subtype_val.comp continuous_snd))

/-- **`D(x) D(y) − ⟨N(x), N(y)⟩ = c² (1 − ⟨x, y⟩)`** for the Lorentz matrix of `M_p`. -/
lemma p1pq_form {a b c : E3} (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1)
    (hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1) (hc : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = 1) (x y : E3) :
    p1MDen a b c x * p1MDen a b c y - inner ℝ (p1MNum a b c x) (p1MNum a b c y) =
      p1MC2 a b c * (1 - inner ℝ x y) := by
  have h := p1m_inv_den ha hb hc y
  have h0 := p1m_inv_num_0 ha hb hc y
  have h1 := p1m_inv_num_1 ha hb hc y
  have h2 := p1m_inv_num_2 ha hb hc y
  have e : inner ℝ (p1MNum a b c x) (p1MNum a b c y) =
      (1 - x 0 - x 1 - x 2) * inner ℝ (p1MNn a b c) (p1MNum a b c y) +
        (x 0 * (1 - inner ℝ b c)) * inner ℝ a (p1MNum a b c y) +
        (x 1 * (1 - inner ℝ a c)) * inner ℝ b (p1MNum a b c y) +
        (x 2 * (1 - inner ℝ a b)) * inner ℝ c (p1MNum a b c y) := by
    conv_lhs => rw [p1MNum]
    simp only [inner_add_left, real_inner_smul_left]
  have eD : p1MDen a b c x = (1 - x 0 - x 1 - x 2) * p1MDd a b c + x 0 * (1 - inner ℝ b c) +
      x 1 * (1 - inner ℝ a c) + x 2 * (1 - inner ℝ a b) := rfl
  rw [e, eD, inner_E3 x y]
  linear_combination (1 - x 0 - x 1 - x 2) * h + x 0 * h0 + x 1 * h1 + x 2 * h2

/-- **`s(M_p x, M_p y) D(x) D(y) = c² s(x, y)`.** -/
theorem p1pq_mob_s (p : p1Conf3) (x y : S2) :
    p1pqS (p1Mob p x) (p1Mob p y) * (p1MDen (p1a p) (p1b p) (p1c p) x *
      p1MDen (p1a p) (p1b p) (p1c p) y) = p1MC2 (p1a p) (p1b p) (p1c p) * p1pqS x y := by
  have hx := (p1m_den_pos p x).ne'
  have hy := (p1m_den_pos p y).ne'
  rw [p1pqS, p1pqS, ← p1pq_form (p1m_ha p) (p1m_hb p) (p1m_hc p), p1Mob_coe,
    p1Mob_coe, p1MF, p1MF, real_inner_smul_left, real_inner_smul_right]
  field_simp

/-- A holomorphic automorphism is `M_p`, `p` the triple of its values at `e₀, e₁, e₂`. -/
lemma p1pq_aut_eq (Φ : HolAutS2) :
    Φ.φ = p1Mob (p1propConf (fun i => Φ.φ (pt i))
      ((p1prop_aut_injective Φ).comp pt_injective)) :=
  p1Mob_unique _ Φ fun i => (p1Pt_p1propConf (fun i => Φ.φ (pt i))
    ((p1prop_aut_injective Φ).comp pt_injective) i).symm

/-- **The invariance of the cross-ratio** under a holomorphic automorphism. -/
theorem p1pq_cross (Φ : HolAutS2) (x y z w : S2) :
    p1pqS (Φ.φ x) (Φ.φ y) * p1pqS (Φ.φ z) (Φ.φ w) * (p1pqS x z * p1pqS y w) =
      p1pqS (Φ.φ x) (Φ.φ z) * p1pqS (Φ.φ y) (Φ.φ w) * (p1pqS x y * p1pqS z w) := by
  rw [p1pq_aut_eq Φ]
  generalize p1propConf _ _ = p
  have h1 := p1pq_mob_s p x y
  have h2 := p1pq_mob_s p z w
  have h3 := p1pq_mob_s p x z
  have h4 := p1pq_mob_s p y w
  have hx := (p1m_den_pos p x).ne'
  have hy := (p1m_den_pos p y).ne'
  have hz := (p1m_den_pos p z).ne'
  have hw := (p1m_den_pos p w).ne'
  have hc := (p1m_c2_pos p).ne'
  set Dx := p1MDen (p1a p) (p1b p) (p1c p) x
  set Dy := p1MDen (p1a p) (p1b p) (p1c p) y
  set Dz := p1MDen (p1a p) (p1b p) (p1c p) z
  set Dw := p1MDen (p1a p) (p1b p) (p1c p) w
  set c2 := p1MC2 (p1a p) (p1b p) (p1c p)
  have hP : Dx * Dy * Dz * Dw * c2 ^ 2 ≠ 0 := by positivity
  refine mul_left_cancel₀ hP ?_
  calc Dx * Dy * Dz * Dw * c2 ^ 2 * (p1pqS (p1Mob p x) (p1Mob p y) *
          p1pqS (p1Mob p z) (p1Mob p w) * (p1pqS x z * p1pqS y w))
      = (p1pqS (p1Mob p x) (p1Mob p y) * (Dx * Dy)) * (p1pqS (p1Mob p z) (p1Mob p w) *
          (Dz * Dw)) * ((c2 * p1pqS x z) * (c2 * p1pqS y w)) := by ring
    _ = (p1pqS (p1Mob p x) (p1Mob p z) * (Dx * Dz)) * (p1pqS (p1Mob p y) (p1Mob p w) *
          (Dy * Dw)) * ((c2 * p1pqS x y) * (c2 * p1pqS z w)) := by rw [h1, h2, h3, h4]; ring
    _ = _ := by ring

/-! ## 2. Convergence along an ultrafilter -/

variable {l : Ultrafilter ℕ}

/-- **Every sequence in `S²` converges along an ultrafilter.** -/
lemma p1pq_lim (l : Ultrafilter ℕ) (f : ℕ → S2) : ∃ z, Tendsto f l (𝓝 z) := by
  obtain ⟨z, -, hz⟩ := isCompact_univ.ultrafilter_le_nhds (l.map f) (by simp)
  exact ⟨z, hz⟩

attribute [irreducible] p1pqS

/-- The limit of `s(f_n, g_n)`. -/
lemma p1pq_tendsto_S {f g : ℕ → S2} {x y : S2} (hf : Tendsto f l (𝓝 x))
    (hg : Tendsto g l (𝓝 y)) : Tendsto (fun n => p1pqS (f n) (g n)) l (𝓝 (p1pqS x y)) := by
  have h2 : Tendsto (fun n => (f n, g n)) l (𝓝 (x, y)) := hf.prodMk_nhds hg
  exact (p1pq_continuous_S.tendsto (x, y)).comp h2

/-- **`Φ_n` converges to `φ`** along `l`, continuously: `Φ_n(y_n) → φ(z)` whenever `y_n → z`. -/
def P1pqCv (l : Ultrafilter ℕ) (Φ : ℕ → HolAutS2) (φ : HolAutS2) : Prop :=
  ∀ (y : ℕ → S2) (z : S2), Tendsto y l (𝓝 z) → Tendsto (fun n => (Φ n).φ (y n)) l (𝓝 (φ.φ z))

/-- **`Φ_n` converges to the constant `b` away from `a`** along `l`. -/
def P1pqDg (l : Ultrafilter ℕ) (Φ : ℕ → HolAutS2) (a b : S2) : Prop :=
  ∀ (y : ℕ → S2) (z : S2), Tendsto y l (𝓝 z) → z ≠ a →
    Tendsto (fun n => (Φ n).φ (y n)) l (𝓝 b)

lemma P1pqCv.symm {Φ : ℕ → HolAutS2} {φ : HolAutS2} (h : P1pqCv l Φ φ) :
    P1pqCv l (fun n => (Φ n).symm) φ.symm := by
  intro y z hy
  obtain ⟨w, hw⟩ := p1pq_lim l fun n => (Φ n).ψ (y n)
  have h1 := h _ w hw
  simp only [HolAutS2.right] at h1
  have e : φ.φ w = z := tendsto_nhds_unique h1 hy
  have e' : φ.ψ z = w := by rw [← e, φ.left]
  change Tendsto (fun n => (Φ n).ψ (y n)) l (𝓝 (φ.ψ z))
  rw [e']; exact hw

lemma P1pqDg.symm {Φ : ℕ → HolAutS2} {a b : S2} (h : P1pqDg l Φ a b) :
    P1pqDg l (fun n => (Φ n).symm) b a := by
  intro y z hy hz
  obtain ⟨w, hw⟩ := p1pq_lim l fun n => (Φ n).ψ (y n)
  by_cases hwa : w = a
  · subst hwa; exact hw
  · have h1 := h _ w hw hwa
    simp only [HolAutS2.right] at h1
    exact absurd (tendsto_nhds_unique hy h1) hz

/-- Points of `S²` off a finite set. -/
lemma p1pq_exists_notMem (s : Finset S2) : ∃ z : S2, z ∉ s := by
  have : Infinite S2 := by
    refine Infinite.of_injective (fun z : ℂ => nodeU_chart.symm z) nodeU_chart_symm_injective
  exact s.exists_notMem

/-- **Two points with the same limit value give a constant limit away from a point.** -/
lemma p1pq_dg_of_eq {Φ : ℕ → HolAutS2} {x x' b : S2} (hxx : x ≠ x')
    (hx : Tendsto (fun n => (Φ n).φ x) l (𝓝 b)) (hx' : Tendsto (fun n => (Φ n).φ x') l (𝓝 b)) :
    ∃ a, P1pqDg l Φ a b := by
  -- a value off `b` and its preimages
  obtain ⟨c, hc⟩ := p1pq_exists_notMem {b}
  have hcb : b ≠ c := fun e => hc (by simp [e])
  obtain ⟨a, ha⟩ := p1pq_lim l fun n => (Φ n).ψ c
  have hΦa : Tendsto (fun n => (Φ n).φ ((Φ n).ψ c)) l (𝓝 c) := by
    simp only [HolAutS2.right]; exact tendsto_const_nhds
  -- the key step: two points `x₁ ≠ x₂` with value `b`, `x₂ ≠ a`
  have key : ∀ x₁ x₂ : S2, x₁ ≠ x₂ → Tendsto (fun n => (Φ n).φ x₁) l (𝓝 b) →
      Tendsto (fun n => (Φ n).φ x₂) l (𝓝 b) → ∀ (y : ℕ → S2) (z : S2), Tendsto y l (𝓝 z) →
      z ≠ a → Tendsto (fun n => (Φ n).φ (y n)) l (𝓝 b) := by
    intro x₁ x₂ h12 h1 h2 y z hy hza
    obtain ⟨v, hv⟩ := p1pq_lim l fun n => (Φ n).φ (y n)
    have hcr := fun n => p1pq_cross (Φ n) x₁ x₂ (y n) ((Φ n).ψ c)
    have hL := ((p1pq_tendsto_S h1 h2).mul (p1pq_tendsto_S hv hΦa)).mul
      ((p1pq_tendsto_S (tendsto_const_nhds (x := x₁)) hy).mul
        (p1pq_tendsto_S (tendsto_const_nhds (x := x₂)) ha))
    have hR := ((p1pq_tendsto_S h1 hv).mul (p1pq_tendsto_S h2 hΦa)).mul
      ((tendsto_const_nhds (x := p1pqS x₁ x₂)).mul (p1pq_tendsto_S hy ha))
    have e := tendsto_nhds_unique hL (hR.congr fun n => (hcr n).symm)
    rw [p1pqS_self, zero_mul, zero_mul] at e
    have h3 := (p1pqS_pos h12).ne'
    have h4 := (p1pqS_pos hza).ne'
    have h5 := (p1pqS_pos hcb).ne'
    have e' : p1pqS b v = 0 := by
      by_contra hne
      exact (mul_ne_zero (mul_ne_zero hne h5) (mul_ne_zero h3 h4)) e.symm
    rw [p1pqS_eq_zero e']; exact hv
  exact ⟨a, key x x' hxx hx hx'⟩

/-- **The dichotomy**: a sequence of holomorphic automorphisms of `S²` converges along `l` to a
holomorphic automorphism, or to a constant away from a point. -/
theorem p1pq_dich (l : Ultrafilter ℕ) (Φ : ℕ → HolAutS2) :
    (∃ φ, P1pqCv l Φ φ) ∨ ∃ a b, P1pqDg l Φ a b := by
  choose v hv using fun i : Fin 3 => p1pq_lim l fun n => (Φ n).φ (pt i)
  by_cases hinj : Injective v
  · left
    set p := p1propConf v hinj with hp
    refine ⟨p1MobAut p, fun y z hy => ?_⟩
    set q : ℕ → p1Conf3 := fun n => p1propConf (fun i => (Φ n).φ (pt i))
      ((p1prop_aut_injective (Φ n)).comp pt_injective)
    have hq : Tendsto q l (𝓝 p) := by
      rw [tendsto_subtype_rng]
      exact (hv 0).prodMk_nhds ((hv 1).prodMk_nhds (hv 2))
    have h1 := (contMDiff_p1Mob.continuous.tendsto (p, z)).comp (hq.prodMk_nhds hy)
    refine h1.congr fun n => ?_
    exact congrFun (p1pq_aut_eq (Φ n)).symm (y n)
  · right
    rw [Injective] at hinj
    push Not at hinj
    obtain ⟨i, j, hij, hne⟩ := hinj
    obtain ⟨a, ha⟩ := p1pq_dg_of_eq (fun e => hne (pt_injective e)) (hv i) (hij ▸ hv j)
    exact ⟨a, _, ha⟩

/-- **Three sequences with distinct limits and distinct limits of the images give convergence.** -/
theorem p1pq_cv_three {Φ : ℕ → HolAutS2} {x : ℕ → Fin 3 → S2} {a b : Fin 3 → S2}
    (ha : Injective a) (hb : Injective b) (hx : ∀ i, Tendsto (fun n => x n i) l (𝓝 (a i)))
    (hΦ : ∀ i, Tendsto (fun n => (Φ n).φ (x n i)) l (𝓝 (b i))) :
    ∃ φ, P1pqCv l Φ φ ∧ ∀ i, φ.φ (a i) = b i := by
  rcases p1pq_dich l Φ with ⟨φ, hφ⟩ | ⟨c, d, hd⟩
  · exact ⟨φ, hφ, fun i => tendsto_nhds_unique (hφ _ _ (hx i)) (hΦ i)⟩
  · exfalso
    have h : ∀ i, a i ≠ c → b i = d := fun i hi =>
      tendsto_nhds_unique (hΦ i) (hd _ _ (hx i) hi)
    by_cases h0 : a 0 = c
    · have e1 := h 1 fun e => absurd (ha (e.trans h0.symm)) (by decide)
      have e2 := h 2 fun e => absurd (ha (e.trans h0.symm)) (by decide)
      exact absurd (hb (e1.trans e2.symm)) (by decide)
    · have e0 := h 0 h0
      by_cases h1 : a 1 = c
      · have e2 := h 2 fun e => absurd (ha (e.trans h1.symm)) (by decide)
        exact absurd (hb (e0.trans e2.symm)) (by decide)
      · exact absurd (hb (e0.trans (h 1 h1).symm)) (by decide)

/-! ## 3. Maps constant off finitely many points -/

/-- **A continuous map of `S²` which is constant off a finite set is constant.** -/
lemma p1pq_const_of {f : S2 → S2} (hf : Continuous f) (s : Finset S2) {c : S2}
    (h : ∀ z ∉ s, f z = c) (z : S2) : f z = c := by
  have : Nontrivial S2 := ⟨⟨pt 0, pt 2, pt0_ne_pt2⟩⟩
  have hd : Dense ((s : Set S2)ᶜ) := by
    have := (dense_univ (X := S2)).sdiff_finset s
    rwa [← compl_eq_univ_sdiff] at this
  have hc : IsClosed {z | f z = c} := isClosed_eq hf continuous_const
  have hsub : ((s : Set S2)ᶜ) ⊆ {z | f z = c} := fun z hz => h z fun hz' => hz hz'
  exact closure_minimal hsub hc (hd z)

end GWMemoir
