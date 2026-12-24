import GWMemoir.General.DomainCompactnessCovers
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Finite covers of annuli

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.2: a tool for the
compactness of the space of stable noded surfaces.  Over an annulus or a punctured disc
`{z | ‖z - p‖ ∈ J}` a finite cover is a disjoint union of the covers `v ↦ p + v ^ k`.

* `radial J k`: the set `{v | ‖v‖ ^ k ∈ J}`.
* `AnnulusPiece e p J q k g`: `g` is an injective parametrization of a component by `radial J k`, over
  `v ↦ p + v ^ k`.
* **`exists_annulusPiece`**: every point of the cover lies in a component of this form.
* `AnnulusPiece.image_eq`: two components which meet are equal.
* **`exists_annulus_decomposition`**: the finite decomposition.
* `AnnulusPiece.exists_rotation`: two parametrizations of a component differ by a root of unity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open Complex (I exp log)

noncomputable section

namespace GWMemoir.General

/-! ## 1. Radial sets -/

/-- The set `{v | ‖v‖ ^ k ∈ J}`. -/
def radial (J : Set ℝ) (k : ℕ) : Set ℂ := {v | ‖v‖ ^ k ∈ J}

/-- An interval of radii: open, convex, nonempty and positive. -/
structure IsRadii (J : Set ℝ) : Prop where
  isOpen : IsOpen J
  convex : Convex ℝ J
  nonempty : J.Nonempty
  pos : ∀ r ∈ J, 0 < r

variable {J : Set ℝ} {k : ℕ}

lemma isRadii_Ioo {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : IsRadii (Ioo a b) :=
  ⟨isOpen_Ioo, convex_Ioo a b, nonempty_Ioo.2 h, fun _ hr => ha.trans_lt hr.1⟩

lemma isRadii_Ioi {a : ℝ} (ha : 0 ≤ a) : IsRadii (Ioi a) :=
  ⟨isOpen_Ioi, convex_Ioi a, nonempty_Ioi, fun _ hr => ha.trans_lt hr⟩

namespace IsRadii

variable (hJ : IsRadii J)
include hJ

lemma ne_zero (hk : k ≠ 0) {v : ℂ} (hv : v ∈ radial J k) : v ≠ 0 := by
  rintro rfl
  have := hJ.pos _ hv
  rw [norm_zero, zero_pow hk] at this
  exact lt_irrefl _ this

lemma isOpen_radial (k : ℕ) : IsOpen (radial J k) := hJ.isOpen.preimage (continuous_norm.pow k)

/-- The logarithmic strip. -/
def _root_.GWMemoir.General.strip (J : Set ℝ) : Set ℂ := {ζ | Real.exp ζ.re ∈ J}

lemma isOpen_strip : IsOpen (strip J) :=
  hJ.isOpen.preimage (Real.continuous_exp.comp Complex.continuous_re)

lemma convex_strip : Convex ℝ (strip J) := by
  have h1 : OrdConnected {s : ℝ | Real.exp s ∈ J} :=
    hJ.convex.ordConnected.preimage_mono Real.exp_monotone
  exact h1.convex.linear_preimage Complex.reLm

lemma nonempty_strip : (strip J).Nonempty := by
  obtain ⟨r, hr⟩ := hJ.nonempty
  exact ⟨(Real.log r : ℂ), by
    change Real.exp ((Real.log r : ℂ)).re ∈ J
    rw [Complex.ofReal_re, Real.exp_log (hJ.pos r hr)]; exact hr⟩

end IsRadii

lemma mem_strip {ζ : ℂ} : ζ ∈ strip J ↔ exp ζ ∈ radial J 1 := by
  change Real.exp ζ.re ∈ J ↔ ‖exp ζ‖ ^ 1 ∈ J
  rw [pow_one, Complex.norm_exp]

lemma strip_add {ζ : ℂ} (m : ℤ) : ζ + m * (2 * Real.pi * I) ∈ strip J ↔ ζ ∈ strip J := by
  change Real.exp (ζ + m * (2 * Real.pi * I)).re ∈ J ↔ _
  have : (ζ + m * (2 * Real.pi * I)).re = ζ.re := by simp
  rw [this]; rfl

lemma mul_mem_strip {ζ : ℂ} : (k : ℂ) * ζ ∈ strip J ↔ exp ζ ∈ radial J k := by
  change Real.exp ((k : ℂ) * ζ).re ∈ J ↔ ‖exp ζ‖ ^ k ∈ J
  have : ((k : ℂ) * ζ).re = k * ζ.re := by simp
  rw [this, Complex.norm_exp, Real.exp_nat_mul]

/-! ## 2. Components over an annulus -/

section Pieces

variable {B V : Type} [TopologicalSpace B] [TopologicalSpace V]

/-- The annulus `{z | ‖z - p‖ ∈ J}` in the space `B ⊇ ℂ`. -/
def ringIn (e : ℂ → B) (p : ℂ) (J : Set ℝ) : Set B := (fun w => e (p + w)) '' radial J 1

/-- **A component over an annulus**, with its parametrization. -/
structure AnnulusPiece (e : ℂ → B) (p : ℂ) (J : Set ℝ) (q : V → B) (k : ℕ) (g : ℂ → V) : Prop where
  pos : k ≠ 0
  cont : ContinuousOn g (radial J k)
  proj : ∀ v ∈ radial J k, q (g v) = e (p + v ^ k)
  inj : InjOn g (radial J k)
  isOpen : IsOpen (g '' radial J k)

variable {e : ℂ → B} {p : ℂ} {q : V → B} {g g' : ℂ → V} {k' : ℕ}

lemma ringIn_of_pow {v : ℂ} (hv : v ∈ radial J k) : e (p + v ^ k) ∈ ringIn e p J :=
  ⟨v ^ k, by change ‖v ^ k‖ ^ 1 ∈ J; rw [pow_one, norm_pow]; exact hv, rfl⟩

/-- The lift of `p + exp ζ`. -/
private structure Lift (e : ℂ → B) (p : ℂ) (J : Set ℝ) (q : V → B) (G : ℂ → V) : Prop where
  cont : ContinuousOn G (strip J)
  proj : ∀ ζ ∈ strip J, q (G ζ) = e (p + exp ζ)

private lemma exp_mem_ringIn {ζ : ℂ} (h : ζ ∈ strip J) : e (p + exp ζ) ∈ ringIn e p J :=
  ⟨exp ζ, mem_strip.1 h, rfl⟩

private lemma exists_lift (hJ : IsRadii J) (he : Continuous e)
    (hq : IsCoveringMapOn q (ringIn e p J)) {y : V} {ζ₀ : ℂ} (h0 : ζ₀ ∈ strip J)
    (hy : q y = e (p + exp ζ₀)) : ∃ G, Lift e p J q G ∧ G ζ₀ = y := by
  classical
  have : ContractibleSpace (strip J) := hJ.convex_strip.contractibleSpace hJ.nonempty_strip
  have : LocallyPathConnectedSpace (strip J) := hJ.convex_strip.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hq.existsUnique_continuousMap_lifts (A := strip J)
    ⟨fun ζ => e (p + exp ζ.1), he.comp (continuous_const.add
      (Complex.continuous_exp.comp continuous_subtype_val))⟩ (a₀ := ⟨ζ₀, h0⟩) (e₀ := y) hy
    fun a => exp_mem_ringIn a.2
  refine ⟨fun z => if h : z ∈ strip J then F ⟨z, h⟩ else y, ⟨?_, fun ζ hζ => ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine F.continuous.congr fun z => ?_
    rw [domRestrict_apply, dif_pos z.2]
  · simp only [dif_pos hζ]; exact congrFun hF ⟨ζ, hζ⟩
  · simp only [dif_pos h0]; exact hF0

/-- Two lifts with a common value differ by a translation. -/
private lemma lift_translate (hJ : IsRadii J) (he : Injective e)
    (hq : IsCoveringMapOn q (ringIn e p J)) {G G' : ℂ → V} (hG : Lift e p J q G)
    (hG' : Lift e p J q G') {ζ₁ ζ₂ : ℂ} (h1 : ζ₁ ∈ strip J) (h2 : ζ₂ ∈ strip J)
    (h : G ζ₁ = G' ζ₂) : ∃ m : ℤ, ζ₂ = ζ₁ + m * (2 * Real.pi * I) ∧
      ∀ ζ ∈ strip J, G ζ = G' (ζ + m * (2 * Real.pi * I)) := by
  have h3 : exp ζ₂ = exp ζ₁ := by
    have := congrArg q h
    rw [hG.proj _ h1, hG'.proj _ h2] at this
    exact (add_left_cancel (he this)).symm
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
  refine ⟨m, hm, ?_⟩
  have : PreconnectedSpace (strip J) :=
    isPreconnected_iff_preconnectedSpace.1 hJ.convex_strip.isPreconnected
  have hr := hq.isCoveringMap_restrictPreimage
  have hG2 : ContinuousOn (fun ζ => G' (ζ + m * (2 * Real.pi * I))) (strip J) :=
    hG'.cont.comp (by fun_prop) fun ζ hζ => (strip_add m).2 hζ
  have hP2 : ∀ ζ ∈ strip J, q (G' (ζ + m * (2 * Real.pi * I))) = e (p + exp ζ) := fun ζ hζ => by
    rw [hG'.proj _ ((strip_add m).2 hζ), Complex.exp_eq_exp_iff_exists_int.2 ⟨m, rfl⟩]
  let s : strip J → q ⁻¹' ringIn e p J := fun z =>
    ⟨G z, by rw [mem_preimage, hG.proj z z.2]; exact exp_mem_ringIn z.2⟩
  let t : strip J → q ⁻¹' ringIn e p J := fun z =>
    ⟨G' (z.1 + m * (2 * Real.pi * I)), by rw [mem_preimage, hP2 z z.2]; exact exp_mem_ringIn z.2⟩
  have h4 : s = t := hr.eq_of_comp_eq (hG.cont.domRestrict.subtype_mk _)
    (hG2.domRestrict.subtype_mk _)
    (funext fun z => Subtype.ext ((hG.proj z z.2).trans (hP2 z z.2).symm)) ⟨ζ₁, h1⟩
    (Subtype.ext (by change G ζ₁ = G' (ζ₁ + _); rw [← hm]; exact h))
  exact fun ζ hζ => congrArg Subtype.val (congrFun h4 ⟨ζ, hζ⟩)

/-- The lift given by a parametrization. -/
private lemma AnnulusPiece.lift (h : AnnulusPiece e p J q k g) :
    Lift e p J q fun ζ => g (exp (ζ / k)) := by
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos
  have h1 : ∀ ζ ∈ strip J, exp (ζ / k) ∈ radial J k := fun ζ hζ => by
    rw [← mul_mem_strip, mul_div_cancel₀ _ hk]; exact hζ
  refine ⟨h.cont.comp (by fun_prop) h1, fun ζ hζ => ?_⟩
  rw [h.proj _ (h1 ζ hζ), ← Complex.exp_nat_mul, mul_div_cancel₀ _ hk]

private lemma AnnulusPiece.image_lift (hJ : IsRadii J) (h : AnnulusPiece e p J q k g) :
    (fun ζ => g (exp (ζ / k))) '' strip J = g '' radial J k := by
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos
  ext y
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨_, by rw [← mul_mem_strip, mul_div_cancel₀ _ hk]; exact hζ, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    have hv0 := hJ.ne_zero h.pos hv
    refine ⟨k * log v, by rw [mul_mem_strip, Complex.exp_log hv0]; exact hv, ?_⟩
    simp only [mul_div_cancel_left₀ _ hk, Complex.exp_log hv0]

/-- **Two components which meet are equal.** -/
theorem AnnulusPiece.image_eq (hJ : IsRadii J) (he : Injective e)
    (hq : IsCoveringMapOn q (ringIn e p J)) (h : AnnulusPiece e p J q k g)
    (h' : AnnulusPiece e p J q k' g') (hne : (g '' radial J k ∩ g' '' radial J k').Nonempty) :
    g '' radial J k = g' '' radial J k' := by
  rw [← h.image_lift hJ, ← h'.image_lift hJ] at hne ⊢
  obtain ⟨y, ⟨ζ₁, h1, rfl⟩, ζ₂, h2, h3⟩ := hne
  obtain ⟨m, -, hm⟩ := lift_translate hJ he hq h.lift h'.lift h1 h2 h3.symm
  ext y
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨_, (strip_add m).2 hζ, (hm ζ hζ).symm⟩
  · rintro ⟨ζ, hζ, rfl⟩
    have h4 : ζ + (-m : ℤ) * (2 * Real.pi * I) ∈ strip J := (strip_add _).2 hζ
    refine ⟨_, h4, (hm _ h4).trans ?_⟩
    congr 3; push_cast; ring

/-- **Every point over the annulus lies in a component `v ↦ p + v ^ k`.** -/
theorem exists_annulusPiece (hJ : IsRadii J) (he : IsOpenEmbedding e)
    (hq : IsCoveringMapOn q (ringIn e p J)) (hf : ∀ z ∈ ringIn e p J, (q ⁻¹' {z}).Finite) {y : V}
    (hy : q y ∈ ringIn e p J) :
    ∃ k g, AnnulusPiece e p J q k g ∧ y ∈ g '' radial J k := by
  classical
  obtain ⟨w₀, hw₀, hyw⟩ := hy
  have hw0 : w₀ ≠ 0 := hJ.ne_zero one_ne_zero hw₀
  set ζ₀ := log w₀ with hζ₀
  have hex : exp ζ₀ = w₀ := Complex.exp_log hw0
  have h0 : ζ₀ ∈ strip J := by rw [mem_strip, hex]; exact hw₀
  obtain ⟨G, hG, hG0⟩ := exists_lift hJ he.continuous hq h0 (y := y) (by rw [hex]; exact hyw.symm)
  -- the periods
  let P : ℤ → Prop := fun m => ∀ ζ ∈ strip J, G (ζ + m * (2 * Real.pi * I)) = G ζ
  have hP : ∀ (m : ℤ) (ζ : ℂ), ζ ∈ strip J → G (ζ + m * (2 * Real.pi * I)) = G ζ → P m := by
    intro m ζ hζ h
    obtain ⟨m', h1, h2⟩ := lift_translate hJ he.injective hq hG hG hζ ((strip_add m).2 hζ) h.symm
    have hm : m' = m := by
      have h3 := add_left_cancel h1
      have h4 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      exact_mod_cast (mul_right_cancel₀ h4 h3).symm
    subst hm
    exact fun ζ hζ => (h2 ζ hζ).symm
  have hPsub : ∀ a b, P a → P b → P (a - b) := fun a b ha hb ζ hζ => by
    have h1 : ζ + ((a - b : ℤ) : ℂ) * (2 * Real.pi * I) ∈ strip J := (strip_add _).2 hζ
    rw [← hb _ h1, ← ha ζ hζ]
    congr 1; push_cast; ring
  have hex1 : ∃ m : ℕ, m ≠ 0 ∧ P m := by
    have hfin := hf _ ⟨w₀, hw₀, rfl⟩
    have hmem : ∀ m : ℕ, G (ζ₀ + ((m : ℤ) : ℂ) * (2 * Real.pi * I)) ∈ q ⁻¹' {e (p + w₀)} := fun m => by
      rw [mem_preimage, hG.proj _ ((strip_add _).2 h0),
        Complex.exp_eq_exp_iff_exists_int.2 ⟨(m : ℤ), rfl⟩, hex]; rfl
    have hni : ¬ Injective fun m : ℕ => G (ζ₀ + ((m : ℤ) : ℂ) * (2 * Real.pi * I)) := fun hi =>
      (infinite_range_of_injective hi) (hfin.subset (range_subset_iff.2 hmem))
    rw [Injective] at hni
    push Not at hni
    obtain ⟨a, b, hab, hne⟩ := hni
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm hne.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
    refine ⟨b - a, by omega, hP _ (ζ₀ + ((a : ℤ) : ℂ) * (2 * Real.pi * I)) ((strip_add _).2 h0) ?_⟩
    rw [hab]
    congr 1
    push_cast [Nat.cast_sub hlt.le]; ring
  set k := Nat.find hex1 with hkdef
  obtain ⟨hk0, hPk⟩ := Nat.find_spec hex1
  have hmin : ∀ m : ℕ, m < k → m ≠ 0 → ¬ P m := fun m hm h1 h2 => Nat.find_min hex1 hm ⟨h1, h2⟩
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk0
  have hPmul : ∀ n : ℤ, P (n * k) := by
    have hP0 : P 0 := fun ζ _ => by simp
    have hPneg : ∀ a, P a → P (-a) := fun a ha => by simpa using hPsub 0 a hP0 ha
    have hPadd : ∀ a b, P a → P b → P (a + b) := fun a b ha hb => by
      simpa using hPsub a (-b) ha (hPneg b hb)
    intro n
    induction n with
    | zero => simpa using hP0
    | succ n ih => rw [add_mul, one_mul]; exact hPadd _ _ ih hPk
    | pred n ih => rw [sub_mul, one_mul]; exact hPsub _ _ ih hPk
  have hdvd : ∀ m : ℤ, P m → (k : ℤ) ∣ m := fun m hm => by
    have h1 : P (m % k) := by
      have h2 := hPsub m (m / k * k) hm (hPmul _)
      rwa [show m - m / k * k = m % k by rw [Int.emod_def]; ring] at h2
    have h3 := Int.emod_nonneg m (show (k : ℤ) ≠ 0 by exact_mod_cast hk0)
    have h4 := Int.emod_lt_of_pos m (show (0 : ℤ) < k by exact_mod_cast Nat.pos_of_ne_zero hk0)
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h3
    rw [hr] at h1 h4
    by_contra h5
    refine hmin r (by exact_mod_cast h4) (fun h6 => h5 (Int.dvd_of_emod_eq_zero (by rw [hr, h6]; rfl))) h1
  -- the parametrization
  let g : ℂ → V := fun v => G (k * log v)
  have hg : ∀ ζ, exp ζ ∈ radial J k → g (exp ζ) = G (k * ζ) := fun ζ hζ => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (Complex.exp_log (Complex.exp_ne_zero ζ))
    change G (k * log (exp ζ)) = _
    rw [hn, ← hPmul n _ (mul_mem_strip.2 hζ)]
    congr 1; push_cast; ring
  have hmemk : ∀ v ∈ radial J k, (k : ℂ) * log v ∈ strip J := fun v hv => by
    rw [mul_mem_strip, Complex.exp_log (hJ.ne_zero hk0 hv)]; exact hv
  have hproj : ∀ v ∈ radial J k, q (g v) = e (p + v ^ k) := fun v hv => by
    change q (G _) = _
    rw [hG.proj _ (hmemk v hv), Complex.exp_nat_mul, Complex.exp_log (hJ.ne_zero hk0 hv)]
  have hcont : ContinuousOn g (radial J k) := by
    refine continuousOn_of_forall_continuousAt fun v hv => ?_
    have hv0 := hJ.ne_zero hk0 hv
    let L : ℂ → ℂ := fun u => log (u / v) + log v
    have hL : ContinuousAt L v := by
      refine (ContinuousAt.clog (by fun_prop) ?_).add continuousAt_const
      rw [div_self hv0]; exact Complex.one_mem_slitPlane
    have hLv : L v = log v := by simp only [L, div_self hv0, Complex.log_one, zero_add]
    have h1 : ContinuousAt (fun u => G (k * L u)) v := by
      refine ContinuousAt.comp (g := G) ?_ (continuousAt_const.mul hL)
      rw [hLv]; exact hG.cont.continuousAt (hJ.isOpen_strip.mem_nhds (hmemk v hv))
    refine h1.congr ?_
    filter_upwards [(hJ.isOpen_radial k).mem_nhds hv] with u hu
    have hu0 := hJ.ne_zero hk0 hu
    have h2 : exp (L u) = u := by
      simp only [L]
      rw [Complex.exp_add, Complex.exp_log (div_ne_zero hu0 hv0), Complex.exp_log hv0,
        div_mul_cancel₀ _ hv0]
    have h3 := hg (L u) (by rw [h2]; exact hu)
    rw [h2] at h3
    exact h3.symm
  have hinj : InjOn g (radial J k) := by
    intro v hv v' hv' h
    obtain ⟨m, h1, h2⟩ := lift_translate hJ he.injective hq hG hG (hmemk v hv) (hmemk v' hv') h
    obtain ⟨n, rfl⟩ := hdvd m fun ζ hζ => (h2 ζ hζ).symm
    have h3 : log v' = log v + n * (2 * Real.pi * I) := by
      refine mul_left_cancel₀ hkC ?_
      rw [h1]; push_cast; ring
    rw [← Complex.exp_log (hJ.ne_zero hk0 hv), ← Complex.exp_log (hJ.ne_zero hk0 hv'), h3]
    exact (Complex.exp_eq_exp_iff_exists_int.2 ⟨n, rfl⟩).symm
  have hopen : IsOpen (g '' radial J k) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨v, hv, rfl⟩
    have hv0 := hJ.ne_zero hk0 hv
    have hqv : q (g v) ∈ ringIn e p J := by rw [hproj v hv]; exact ringIn_of_pow hv
    obtain ⟨φ, hφ, hqφ⟩ := hq.isLocalHomeomorphOn (g v) hqv
    -- a local inverse of `u ↦ p + u ^ k`
    have h1 : ContinuousAt g v := hcont.continuousAt ((hJ.isOpen_radial k).mem_nhds hv)
    have h2 : (fun u : ℂ => p + u ^ k) '' {u | u ∈ radial J k ∧ g u ∈ φ.source} ∈ 𝓝 (p + v ^ k) := by
      have h3 : HasStrictDerivAt (fun u : ℂ => p + u ^ k) (k * v ^ (k - 1)) v := by
        simpa using (hasStrictDerivAt_pow k v).const_add p
      rw [← h3.map_nhds_eq (mul_ne_zero hkC (pow_ne_zero _ hv0))]
      exact image_mem_map (inter_mem ((hJ.isOpen_radial k).mem_nhds hv)
        (h1.eventually (φ.open_source.mem_nhds hφ)))
    have h4 : e '' ((fun u : ℂ => p + u ^ k) '' {u | u ∈ radial J k ∧ g u ∈ φ.source}) ∈
        𝓝 (q (g v)) := by
      rw [hproj v hv]; exact he.isOpenMap.image_mem_nhds h2
    filter_upwards [(hq.continuousAt hqv).eventually h4, φ.open_source.mem_nhds hφ] with y' h5 h6
    obtain ⟨_, ⟨u, ⟨hu, hus⟩, rfl⟩, hu'⟩ := h5
    refine ⟨u, hu, φ.injOn hus h6 ?_⟩
    rw [← hqφ, hproj u hu]; exact hu'
  refine ⟨k, g, ⟨hk0, hcont, hproj, hinj, hopen⟩, exp (ζ₀ / k), ?_, ?_⟩
  · rw [← mul_mem_strip, mul_div_cancel₀ _ hkC]; exact h0
  · rw [hg _ (by rw [← mul_mem_strip, mul_div_cancel₀ _ hkC]; exact h0), mul_div_cancel₀ _ hkC, hG0]

/-- A component meets every fibre. -/
lemma AnnulusPiece.meets (hJ : IsRadii J) (h : AnnulusPiece e p J q k g) {z : B}
    (hz : z ∈ ringIn e p J) : ∃ v ∈ radial J k, q (g v) = z := by
  obtain ⟨w, hw, rfl⟩ := hz
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos
  have hw0 := hJ.ne_zero one_ne_zero hw
  have h1 : exp (log w / k) ^ k = w := by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hk, Complex.exp_log hw0]
  have h2 : exp (log w / k) ∈ radial J k := by
    change ‖_‖ ^ k ∈ J
    rw [← norm_pow, h1]
    have : ‖w‖ ^ 1 ∈ J := hw
    rwa [pow_one] at this
  exact ⟨_, h2, by rw [h.proj _ h2, h1]⟩

/-- **The part of a finite cover over an annulus is a finite disjoint union of covers
`v ↦ p + v ^ k`.** -/
theorem exists_annulus_decomposition (hJ : IsRadii J) (he : IsOpenEmbedding e)
    (hq : IsCoveringMapOn q (ringIn e p J)) (hf : ∀ z ∈ ringIn e p J, (q ⁻¹' {z}).Finite) :
    ∃ (E : Finset V) (k : V → ℕ) (g : V → ℂ → V),
      (∀ x ∈ E, AnnulusPiece e p J q (k x) (g x) ∧ x ∈ g x '' radial J (k x)) ∧
      (∀ x ∈ E, ∀ x' ∈ E, x ≠ x' → Disjoint (g x '' radial J (k x)) (g x' '' radial J (k x'))) ∧
      (∀ y, q y ∈ ringIn e p J → ∃ x ∈ E, y ∈ g x '' radial J (k x)) := by
  classical
  obtain ⟨r, hr⟩ := hJ.nonempty
  have hz : e (p + (r : ℂ)) ∈ ringIn e p J := ⟨r, by
    change ‖(r : ℂ)‖ ^ 1 ∈ J
    rw [pow_one, Complex.norm_real, Real.norm_of_nonneg (hJ.pos r hr).le]; exact hr, rfl⟩
  set z := e (p + (r : ℂ)) with hzdef
  have h1 : ∀ y, q y ∈ ringIn e p J → ∃ k g, AnnulusPiece e p J q k g ∧ y ∈ g '' radial J k :=
    fun y hy => exists_annulusPiece hJ he hq hf hy
  choose! k g hkg hyg using h1
  let C : V → Set V := fun x => g x '' radial J (k x)
  have hmem : ∀ x ∈ q ⁻¹' {z}, q x ∈ ringIn e p J := fun x hx => by
    rw [show q x = z from hx]; exact hz
  -- one point of the fibre in every component
  let T : Set (Set V) := C '' (q ⁻¹' {z})
  have hTf : T.Finite := (hf z hz).image C
  have h2 : ∀ t : T, ∃ x ∈ q ⁻¹' {z}, C x = t := fun t => t.2
  choose r hr1 hr2 using h2
  have := hTf.fintype
  refine ⟨Finset.univ.image r, k, g, fun x hx => ?_, fun x hx x' hx' hne => ?_, fun y hy => ?_⟩
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨hkg _ (hmem _ (hr1 t)), hyg _ (hmem _ (hr1 t))⟩
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hx'
    rw [disjoint_iff_inter_eq_empty]
    by_contra h3
    have h4 := (hkg _ (hmem _ (hr1 t))).image_eq hJ he.injective hq (hkg _ (hmem _ (hr1 t')))
      (nonempty_iff_ne_empty.2 h3)
    exact hne (congrArg r (Subtype.ext ((hr2 t).symm.trans (Eq.trans h4 (hr2 t')))))
  · obtain ⟨v, hv, hvz⟩ := (hkg y hy).meets hJ hz
    have hx : g y v ∈ q ⁻¹' {z} := hvz
    have h3 : C (g y v) = C y := (hkg _ (hmem _ hx)).image_eq hJ he.injective hq (hkg y hy)
      ⟨g y v, hyg _ (hmem _ hx), v, hv, rfl⟩
    let t : T := ⟨C (g y v), _, hx, rfl⟩
    refine ⟨r t, Finset.mem_image_of_mem r (Finset.mem_univ t), ?_⟩
    have h4 : C (r t) = C y := (hr2 t).trans h3
    change y ∈ C (r t)
    rw [h4]; exact hyg y hy

/-- **Two parametrizations of a component differ by a root of unity.** -/
theorem AnnulusPiece.exists_rotation (hJ : IsRadii J) (he : Injective e)
    (hq : IsCoveringMapOn q (ringIn e p J)) (h : AnnulusPiece e p J q k g)
    (h' : AnnulusPiece e p J q k' g') (hne : (g '' radial J k ∩ g' '' radial J k').Nonempty) :
    k = k' ∧ ∃ u : ℂ, u ^ k = 1 ∧ ∀ v ∈ radial J k, g v = g' (u * v) := by
  have key : ∀ {k k' : ℕ} {g g' : ℂ → V} (_ : AnnulusPiece e p J q k g)
      (_ : AnnulusPiece e p J q k' g') (m : ℤ)
      (_ : ∀ ζ ∈ strip J, g (exp (ζ / k)) = g' (exp ((ζ + m * (2 * Real.pi * I)) / k'))), k' ∣ k := by
    intro k k' g g' h h' m hm
    have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos
    have hk' : (k' : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h'.pos
    obtain ⟨ζ, hζ⟩ := hJ.nonempty_strip
    have h1 : ζ + ((k : ℤ) : ℂ) * (2 * Real.pi * I) ∈ strip J := (strip_add _).2 hζ
    have h2 : exp ((ζ + ((k : ℤ) : ℂ) * (2 * Real.pi * I)) / k) = exp (ζ / k) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨1, ?_⟩
      push_cast; field_simp
    have h3 := hm _ h1
    rw [h2, hm ζ hζ] at h3
    have hs : ∀ ζ' ∈ strip J, exp (ζ' / k') ∈ radial J k' := fun ζ' hζ' => by
      rw [← mul_mem_strip, mul_div_cancel₀ _ hk']; exact hζ'
    have h4 := h'.inj (hs _ ((strip_add m).2 hζ)) (hs _ ((strip_add m).2 h1)) h3
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
    have h5 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have h6 : ((k' : ℤ) * -n : ℂ) = (k : ℤ) := by
      rw [div_eq_iff hk'] at hn
      rw [add_mul, div_mul_cancel₀ _ hk'] at hn
      refine mul_right_cancel₀ h5 ?_
      push_cast at hn ⊢
      linear_combination hn
    have h7 : (k' : ℤ) * -n = k := by exact_mod_cast h6
    exact Int.natCast_dvd_natCast.1 ⟨-n, h7.symm⟩
  rw [← h.image_lift hJ, ← h'.image_lift hJ] at hne
  obtain ⟨y, ⟨ζ₁, h1, rfl⟩, ζ₂, h2, h3⟩ := hne
  obtain ⟨m, -, hm⟩ := lift_translate hJ he hq h.lift h'.lift h1 h2 h3.symm
  obtain ⟨m', -, hm'⟩ := lift_translate hJ he hq h'.lift h.lift h2 h1 h3
  obtain rfl : k = k' := Nat.dvd_antisymm (key h' h m' hm') (key h h' m hm)
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos
  refine ⟨rfl, exp (m * (2 * Real.pi * I) / k), ?_, fun v hv => ?_⟩
  · rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hk]
    exact Complex.exp_int_mul_two_pi_mul_I m
  · have hv0 := hJ.ne_zero h.pos hv
    have h4 := hm (k * log v) (by rw [mul_mem_strip, Complex.exp_log hv0]; exact hv)
    simp only [mul_div_cancel_left₀ _ hk, Complex.exp_log hv0] at h4
    rw [h4, add_div, mul_div_cancel_left₀ _ hk, Complex.exp_add, Complex.exp_log hv0, mul_comm]

end Pieces

end GWMemoir.General
