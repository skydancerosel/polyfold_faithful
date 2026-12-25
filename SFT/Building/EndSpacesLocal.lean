import SFT.Building.MapSpaceFamily
import SFT.Fredholm.PatchedOperators
import GWMemoir.General.LiftedFormBlocks
import GWMemoir.General.TransitionBlocks

/-!
# A local criterion for sc-smooth maps into the spaces of maps

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 10; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179,
the proof of Theorem 3.13. Let `f_x : S → F` be functions, `x` in an sc-Banach space.

* `exists_halfOp`, `IsScCyl.exists_half`: restriction of families on the cylinder to the half-cylinder; after the multiplication by a function with compact support the weights are arbitrary.
* `exists_ringFamily`: a family of functions of `z`, sc-smooth near the points of a closed ring, is sc-smooth on the cylinder in the coordinates `z = e^{-2π(s+it)}`.
* **`EndSystem.exists_isScSmooth_of_local`**: `x ↦ f_x` is an sc-smooth map into the space `EndSystem.sp` near `x₀`, if it is sc-smooth near every point of `S` which is not in
  `W`, if the values at the points of `W` are sc-smooth, and if at these points `f_x(σ(s, t)) - f_x(z)`, for large `s`, is an sc-smooth family on the cylinder with the weights of `z`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (S1)
open SFT.Orbit (SobModel)
open SFT.Fredholm (theta raise theta_eq_one contDiff_theta val_raise)

local notation "β" => Real.smoothTransition

noncomputable section

namespace SFT

/-! ## 1. Restriction to the half-cylinder -/

section Half

variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ w : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {w0 : 0 ≤ w 0} {wmono : StrictMono w}

/-- Multiplication by `c(s)` and restriction to `[0, ∞) × S¹`, if `c v` has the weights `w` for all `v` on all levels. -/
theorem exists_halfOp_of {c : ℝ → ℝ} (h : ∀ m (v : H (ℓ + m) (Neck.δ_nonneg δ h0 hmono m)), ∃ v' : H (ℓ + m) (Neck.δ_nonneg w w0 wmono m),
      ∀ p, evC (hℓ.trans (Nat.le_add_right ℓ m)) v' p = c p.1 * evC (hℓ.trans (Nat.le_add_right ℓ m)) v p) :
    ∃ T : ScOperator (Neck.scCylOff ℓ δ h0 hmono) (Neck.scHalfPosOff ℓ w w0 wmono), ∀ (v : (Neck.scCylOff ℓ δ h0 hmono) 0) (s : Ici (0 : ℝ)) (t : ℝ),
      fnC (Ici 0) (SobModel.restr ℓ w w0 wmono (Ioi 0) measurableSet_Ioi) (m := 0) hℓ (T 0 v) (s, (t : S1)) = c s * evC (k := ℓ + 0) hℓ v (s, t) := by
  let M : SobModel (Ioi 0) (Neck.scHalfPosOff ℓ w w0 wmono) := SobModel.restr ℓ w w0 wmono (Ioi 0) measurableSet_Ioi
  have hk : ∀ m, 2 ≤ M.k m := fun m => hℓ.trans (Nat.le_add_right ℓ m)
  obtain ⟨T, hT⟩ := exists_scOperator_of_functionals (E := Neck.scCylOff ℓ δ h0 hmono) (E' := Neck.scHalfPosOff ℓ w w0 wmono)
    (Λ := fun q : Ici (0 : ℝ) × ℝ => fnL (M := M) hk halfPos (q.1, (q.2 : S1)))
    (fun v hv => fnC_injective M halfPos hk 0 (funext fun p => by
      obtain ⟨s, t⟩ := p
      obtain ⟨t, rfl⟩ := coeCircle_surj t
      exact (hv (s, t)).trans (map_zero (fnL hk halfPos (s, (t : S1)))).symm))
    (fun q => c q.1 • evL (k := ℓ + 0) (hd := Neck.δ_nonneg δ h0 hmono 0) hℓ (q.1, q.2)) fun m v => by
      obtain ⟨v', hv'⟩ := h m v
      refine ⟨M.π m v', fun q => ?_⟩
      have h1 : fnC (Ici 0) M (hk 0) ((Neck.scHalfPosOff ℓ w w0 wmono).toBase m (M.π m v')) (q.1, (q.2 : S1)) = evC (hk m) v' (q.1, q.2) := by
        exact congrFun ((fnC_toBase M halfPos (hk m) (hk 0) (M.π m v')).trans (fnC_π M halfPos (hk m) v')) (q.1, (q.2 : S1))
      have h2 : evC (k := ℓ + 0) hℓ ((Neck.scCylOff ℓ δ h0 hmono).toBase m v) = evC (hk m) v :=
        evC_congr_val _ _ (Neck.val_toBaseOff ℓ δ h0 hmono m v)
      refine h1.trans ((hv' _).trans ?_)
      exact congrArg (c q.1 * ·) (congrFun h2 (q.1, q.2)).symm
  exact ⟨T, fun v s t => (hT v (s, t)).trans rfl⟩

/-- Restriction to the half-cylinder. -/
theorem exists_halfOp : ∃ T : ScOperator (Neck.scCylOff ℓ δ h0 hmono) (Neck.scHalfPosOff ℓ δ h0 hmono), ∀ (v : (Neck.scCylOff ℓ δ h0 hmono) 0) (s : Ici (0 : ℝ)) (t : ℝ),
      fnC (Ici 0) (SobModel.restr ℓ δ h0 hmono (Ioi 0) measurableSet_Ioi) (m := 0) hℓ (T 0 v) (s, (t : S1)) = evC (k := ℓ + 0) hℓ v (s, t) := by
  obtain ⟨T, hT⟩ := exists_halfOp_of (δ := δ) (h0 := h0) (hmono := hmono) (w := δ) (w0 := h0) (wmono := hmono) hℓ (c := fun _ => 1) fun m v => ⟨v, fun p => (one_mul _).symm⟩
  exact ⟨T, fun v s t => (hT v s t).trans (one_mul _)⟩

/-- **Restriction to a bounded part of the half-cylinder, for arbitrary weights**: the operator multiplies by a function which is `1` for `|s| ≤ R`. -/
theorem exists_halfOp_weight (R : ℝ) : ∃ (c : ℝ → ℝ) (T : ScOperator (Neck.scCylOff ℓ δ h0 hmono) (Neck.scHalfPosOff ℓ w w0 wmono)), (∀ s, |s| ≤ R → c s = 1) ∧
    ∀ (v : (Neck.scCylOff ℓ δ h0 hmono) 0) (s : Ici (0 : ℝ)) (t : ℝ),
      fnC (Ici 0) (SobModel.restr ℓ w w0 wmono (Ioi 0) measurableSet_Ioi) (m := 0) hℓ (T 0 v) (s, (t : S1)) = c s * evC (k := ℓ + 0) hℓ v (s, t) := by
  have hχ := Neck.isCutoff_stdCutoff
  set χ := Neck.stdCutoff
  have key : ∀ m (v : H (ℓ + m) (Neck.δ_nonneg δ h0 hmono m)), ∃ v' : H (ℓ + m) (Neck.δ_nonneg w w0 wmono m),
      ∀ p, evC (hℓ.trans (Nat.le_add_right ℓ m)) v' p = theta χ R p.1 * evC (hℓ.trans (Nat.le_add_right ℓ m)) v p := fun m v => by
    have hk : 2 ≤ ℓ + m := hℓ.trans (Nat.le_add_right ℓ m)
    refine ⟨raise hχ R (ℓ + m) (Neck.δ_nonneg δ h0 hmono m) (Neck.δ_nonneg w w0 wmono m) v, fun p => ?_⟩
    refine congrFun (evC_eq hk _ (g := fun p => theta χ R p.1 * evC hk v p) (((contDiff_theta hχ R).continuous.comp continuous_fst).mul (continuous_evC hk v))
      (fun s t => by simp only [evC_per]) ?_) p
    filter_upwards [val_raise hχ R (Neck.δ_nonneg δ h0 hmono m) (Neck.δ_nonneg w w0 wmono m) v, evC_ae hk v] with q h1 h2
    exact h1.trans (congrArg _ h2)
  obtain ⟨T, hT⟩ := exists_halfOp_of hℓ key
  exact ⟨theta χ R, T, fun s hs => theta_eq_one hχ R hs, hT⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type} [Fintype ι] {Z : ScBanach} {U : Set (Z 0)}

/-- **An sc-smooth family of continuous functions on the cylinder** as a family of elements of the space of the half-cylinder, in linear coordinates of the values. -/
theorem exists_half (hU : IsScDomain Z U) {c : ℝ → ℝ} {T : ScOperator (Neck.scCylOff ℓ δ h0 hmono) (Neck.scHalfPosOff ℓ w w0 wmono)}
    (hT : ∀ (v : (Neck.scCylOff ℓ δ h0 hmono) 0) (s : Ici (0 : ℝ)) (t : ℝ),
      fnC (Ici 0) (SobModel.restr ℓ w w0 wmono (Ioi 0) measurableSet_Ioi) (m := 0) hℓ (T 0 v) (s, (t : S1)) = c s * evC (k := ℓ + 0) hℓ v (s, t))
    {G : Z 0 → ℝ × ℝ → V} (hG : IsScCyl δ h0 hmono ℓ U G) (hc : ∀ x ∈ U, Continuous (G x) ∧ ∀ s t, G x (s, t + 1) = G x (s, t)) (e : V ≃L[ℝ] (ι → ℝ)) :
    ∃ r : Z 0 → (vecSc ι (Neck.scHalfPosOff ℓ w w0 wmono)) 0, IsScSmooth U r ∧ ∀ x ∈ U, ∀ i (s : Ici (0 : ℝ)) (t : ℝ),
      fnC (Ici 0) (SobModel.restr ℓ w w0 wmono (Ioi 0) measurableSet_Ioi) (m := 0) hℓ (r x i) (s, (t : S1)) = c s * e (G x (s, t)) i := by
  choose r hr hv using fun i : ι => hG ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp e.toContinuousLinearMap)
  refine ⟨fun x i => T 0 (r i x), gwIsoFib_isScSmooth_pi (F := fun _ : ι => Neck.scHalfPosOff ℓ w w0 wmono) hU fun i =>
    IsScSmooth.comp hU (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) (hr i) (mapsTo_univ _ _), fun x hx i s t => ?_⟩
  refine (hT _ s t).trans (congrArg (c s * ·) ?_)
  exact congrFun (evC_eq (k := ℓ + 0) hℓ (r i x) (g := fun p => e (G x p) i) ((continuous_apply i).comp (e.continuous.comp (hc x hx).1))
    (fun s t => by simp only [(hc x hx).2]) (hv i x hx)) (s, t)

end Half

/-! ## 2. Families near a closed ring -/

section Collar

variable {k : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {Z : ScBanach} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma injective_fderiv_expPolarC (z : ℂ) : Function.Injective (fderiv ℝ (fun z : ℂ => expPolar (z.re, z.im)) z) := by
  have e : (fun z : ℂ => expPolar (z.re, z.im)) = fun z => Complex.exp (-2 * Real.pi * z) := funext fun z => by
    rw [expPolar]; simp only [Complex.re_add_im]
  have h1 : HasDerivAt (fun z : ℂ => Complex.exp (-2 * Real.pi * z)) (Complex.exp (-2 * Real.pi * z) * (-2 * Real.pi * 1)) z :=
    ((hasDerivAt_id z).const_mul (-2 * Real.pi : ℂ)).cexp
  rw [e, (h1.hasFDerivAt.restrictScalars ℝ).fderiv]
  have hne : Complex.exp (-2 * Real.pi * z) * (-2 * Real.pi * 1) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (by simp [Real.pi_ne_zero])
  intro v w hvw
  simp only [ContinuousLinearMap.coe_restrictScalars'] at hvw
  exact mul_right_cancel₀ hne (by simpa using hvw)

/-- **Families near a closed ring.** Let `v_x` be functions of `z`, sc-smooth of class `k` near `x₀` and every `z` with `e^{-2πS} ≤ |z| ≤ 1`, and continuous there. Then there is an sc-smooth
family of continuous functions on the cylinder with the values `v_x(e^{-2π(s+it)})` for `0 ≤ s ≤ S`. -/
theorem exists_ringFamily {v : Z 0 → ℂ → V} {x₀ : Z 0} {S : ℝ} (hS : 0 ≤ S)
    (hv : ∀ z : ℂ, Real.exp (-2 * Real.pi * S) ≤ ‖z‖ → ‖z‖ ≤ 1 → ScFormAt k δ h0 hmono v x₀ z)
    (hc : ∀ z : ℂ, Real.exp (-2 * Real.pi * S) ≤ ‖z‖ → ‖z‖ ≤ 1 → ∀ᶠ q : Z 0 × ℂ in 𝓝 (x₀, z), ContinuousAt (v q.1) q.2) :
    ∃ O : Set (Z 0), IsOpen O ∧ x₀ ∈ O ∧ ∃ G : Z 0 → ℝ × ℝ → V, IsScCyl δ h0 hmono k O G ∧
      ∀ x ∈ O, (Continuous (G x) ∧ ∀ s t, G x (s, t + 1) = G x (s, t)) ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ S → G x p = v x (expPolar p) := by
  let Ω : Set ℂ := {z | ScFormAt k δ h0 hmono v x₀ z ∧ ∀ᶠ q : Z 0 × ℂ in 𝓝 (x₀, z), ContinuousAt (v q.1) q.2}
  have hΩ : IsOpen Ω := isOpen_iff_mem_nhds.2 fun z hz => ((Continuous.prodMk_right x₀).tendsto z).eventually (hz.1.eventually.and hz.2.eventually_nhds)
  have hpi := Real.pi_pos
  have hfract : ∀ p : ℝ × ℝ, expPolar (p.1, Int.fract p.2) = expPolar p := fun p => by
    have h : Function.Periodic (fun t => expPolar (p.1, t)) 1 := expPolar_add_one p.1
    have h1 := h.sub_int_mul_eq (x := p.2) ⌊p.2⌋
    rw [mul_one] at h1
    exact h1
  obtain ⟨η, hη, hηs⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) S ×ˢ Icc (0 : ℝ) 1)).exists_cthickening_subset_open
    (hΩ.preimage continuous_expPolar) fun p hp => by
      have a1 : Real.exp (-2 * Real.pi * S) ≤ ‖expPolar p‖ := by rw [General.norm_expPolar']; exact Real.exp_le_exp.2 (by nlinarith [hp.1.2])
      have a2 : ‖expPolar p‖ ≤ 1 := by rw [General.norm_expPolar']; exact Real.exp_le_one_iff.2 (by nlinarith [hp.1.1])
      exact ⟨hv _ a1 a2, hc _ a1 a2⟩
  have big : ∀ p : ℝ × ℝ, p.1 ∈ Icc (-η) (S + η) → expPolar p ∈ Ω := fun p hp => by
    rw [← hfract]
    refine hηs ((Metric.mem_cthickening_of_dist_le _ ((max 0 (min p.1 S), Int.fract p.2) : ℝ × ℝ) η _
      ⟨⟨le_max_left _ _, max_le hS (min_le_right _ _)⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩ ?_))
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    refine max_le (abs_le.2 ?_) hη.le
    rcases le_total p.1 S with h1 | h1
    · rw [min_eq_left h1]
      rcases le_total 0 p.1 with h2 | h2
      · rw [max_eq_right h2]; constructor <;> linarith
      · rw [max_eq_left h2]; constructor <;> linarith [hp.1]
    · rw [min_eq_right h1, max_eq_right hS]; constructor <;> linarith [hp.2]
  let b : ℝ → ℝ := fun s => β (s / η + 1) * β ((S - s) / η + 1)
  have hb : ContDiff ℝ ∞ b := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hb1 : ∀ s, 0 ≤ s → s ≤ S → b s = 1 := fun s h1 h2 => by
    simp only [b]
    rw [Real.smoothTransition.one_of_one_le (by have := div_nonneg h1 hη.le; linarith),
      Real.smoothTransition.one_of_one_le (by have := div_nonneg (sub_nonneg.2 h2) hη.le; linarith), one_mul]
  have hbs : ∀ s, s ∉ Icc (-η) (S + η) → b s = 0 := fun s hs => by
    simp only [b]
    by_cases h1 : -η ≤ s
    · have h2 : S + η < s := by by_contra h2; exact hs ⟨h1, not_lt.1 h2⟩
      rw [Real.smoothTransition.zero_of_nonpos (x := (S - s) / η + 1) (by rw [div_add_one hη.ne', div_nonpos_iff]; right; constructor <;> linarith), mul_zero]
    · rw [Real.smoothTransition.zero_of_nonpos (by rw [div_add_one hη.ne', div_nonpos_iff]; right; constructor <;> linarith), zero_mul]
  let F : Z 0 → ℝ × ℝ → V := fun x p => v x (expPolar p)
  have Fper : ∀ x s t, F x (s, t + 1) = F x (s, t) := fun x s t => by simp only [F, expPolar_add_one]
  have hF : ∀ p : ℝ × ℝ, p.1 ∈ Icc (-η) (S + η) → ScFormAt k δ h0 hmono (fun x z => F x (z.re, z.im)) x₀ (p.1 + p.2 * Complex.I) := fun p hp => by
    have c1 : ContDiff ℝ ∞ fun z : ℂ => ((z.re, z.im) : ℝ × ℝ) := Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff
    exact (big p hp).1.comp (P := ℝ) (z₀ := (p.1 + p.2 * Complex.I : ℂ)) isOpen_univ (mem_univ _) (θ := fun _ => 0) (isScSmooth_const_val (isScDomain_univ Z) (0 : ℝ))
      (G := fun y : ℝ × ℂ => expPolar (y.2.re, y.2.im)) (Eventually.of_forall fun y => (contDiff_expPolar.comp (c1.comp contDiff_snd)).contDiffAt) (by simp)
      (injective_fderiv_expPolarC _)
  obtain ⟨N₁, hN₁, hxN, hcyl⟩ := exists_isScCyl_of_periodic Fper hF hb hbs
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ z ∈ expPolar '' (Icc (-η) (S + η) ×ˢ Icc (0 : ℝ) 1), ContinuousAt (v x) z :=
    ((isCompact_Icc.prod isCompact_Icc).image continuous_expPolar).eventually_forall_of_forall_eventually (by
      rintro _ ⟨p, hp, rfl⟩; exact (big p hp.1).2)
  obtain ⟨O₁, hO₁s, hO₁, hx₁⟩ := _root_.mem_nhds_iff.1 ((hN₁.eventually_mem hxN).and hev)
  refine ⟨O₁, hO₁, hx₁, fun x p => b p.1 • F x p, hcyl.restrict (isScDomain_open hO₁) fun x hx => (hO₁s hx).1, fun x hx =>
    ⟨⟨?_, fun s t => by simp only [Fper]⟩, fun p h1 h2 => by simp only [hb1 p.1 h1 h2, one_smul, F]⟩⟩
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.1 ∈ Icc (-η) (S + η)
  · have h1 : ContinuousAt (v x) (expPolar p) := (hO₁s hx).2 _ ⟨(p.1, Int.fract p.2), ⟨hp, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hfract p⟩
    exact (hb.continuous.continuousAt.comp continuousAt_fst).smul (ContinuousAt.comp (f := expPolar) h1 continuous_expPolar.continuousAt)
  · have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 ∉ Icc (-η) (S + η) := continuousAt_fst.eventually (isClosed_Icc.isOpen_compl.mem_nhds hp)
    exact (continuousAt_const (y := (0 : V))).congr (h1.mono fun q hq => by simp only [hbs _ hq, zero_smul])

end Collar

/-! ## 3. The criterion -/

namespace EndSystem

/-- **A local criterion.** Let `f_x : S → F` vanish at the points of `Γ` and agree at the pairs in `D`. Suppose that `f` is sc-smooth of class `ℓ` near `x₀` and every point `y` which is not in
`W`, in holomorphic coordinates and with some weights `δ`, that `f_x` is continuous near these `y`, that the values at the points `z` of `W` are sc-smooth, and that for a disc `φ` at `z` and
`s ≥ s₀` the differences `f_x(σ(s, t)) - f_x(z)` are an sc-smooth family on the cylinder with the weights of `z`. Then near `x₀` the maps `f_x` are the values of an sc-smooth map
into `W.sp F ℓ`. -/
theorem exists_isScSmooth_of_local {X : NodedSurface} (W : EndSystem X) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {Z : ScBanach} {f : Z 0 → X.S → F} {x₀ : Z 0} {O : Set (Z 0)} (hO : IsOpen O) (hx₀ : x₀ ∈ O)
    (hF : ∀ c φ, X.IsHolChart φ c → ∀ z ∈ φ.target, φ.symm z ∉ W.pts → ScFormAt ℓ δ h0 hmono (fun x z => f x (φ.symm z)) x₀ z)
    (hc : ∀ y ∉ W.pts, ∀ᶠ q : Z 0 × X.S in 𝓝 (x₀, y), ContinuousAt (f q.1) q.2)
    (hΓ : ∀ x ∈ O, ∀ y ∈ W.Γ, f x y = 0) (hD : ∀ x ∈ O, ∀ y y', s(y, y') ∈ W.D → f x y = f x y')
    (hv : ∀ z ∈ W.pts, IsScSmooth (F := ScBanach.const F) O fun x => f x z)
    (hend : ∀ z ∈ W.pts, ∃ (φ : OpenPartialHomeomorph X.S ℂ) (s₀ : ℝ) (G : Z 0 → ℝ × ℝ → F), W.IsDisk φ z ∧ 0 ≤ s₀ ∧
      IsScCyl (fun m => W.w m z) (W.w_nonneg 0 z) (W.mono z) ℓ O G ∧
      ∀ x ∈ O, (Continuous (G x) ∧ ∀ s t, G x (s, t + 1) = G x (s, t)) ∧ ∀ p : ℝ × ℝ, s₀ ≤ p.1 → G x p = f x (X.polar φ p) - f x z) :
    ∃ O₁ : Set (Z 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧ ∃ u : Z 0 → (W.sp F ℓ hℓ) 0, IsScSmooth O₁ u ∧ ∀ x ∈ O₁, ∀ y, W.ev F hℓ 0 y (u x) = f x y := by
  classical
  choose φ s₀ G hφ hs₀ hG hGv using fun z : W.pts => hend z.1 z.2
  set ι := Fin (Module.finrank ℝ F)
  let e : F ≃L[ℝ] (ι → ℝ) := (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  let κ : W.pts → ℂ → ℝ := fun z => farCut (s₀ z)
  have hκ : ∀ z : W.pts, W.IsCut z.1 (κ z) := fun z => isCut_farCut z.2 (hs₀ z)
  -- the cut-off function of the core
  let χ : X.S → ℝ := fun y => 1 - ∑ z : W.pts, extFn (φ z) (κ z) (fun _ => 1) y
  have hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ := contMDiff_const.sub (ContMDiff.sum fun z _ => (hφ z).contMDiff_extFn (hκ z))
  have hself : ∀ z : W.pts, extFn (φ z) (κ z) (fun _ => 1) z.1 = 1 := fun z => by
    rw [extFn_mem (hφ z).hol.1, (hφ z).hol.2.1]
    exact (mul_one _).trans (farCut_zero _)
  have hχ0 : ∀ y ∈ W.pts, ∀ᶠ z in 𝓝 y, χ z = 0 := fun y hy => by
    have h1 : ∀ᶠ z in 𝓝 y, ∀ x : W.pts, extFn (φ x) (κ x) (fun _ => 1) z = extFn (φ x) (κ x) (fun _ => 1) y :=
      Filter.eventually_all.2 fun x => (hφ x).eventually_extFn_const (hκ x) hy
    filter_upwards [h1] with z hz
    have h2 : ∑ x : W.pts, extFn (φ x) (κ x) (fun _ => 1) z = 1 := by
      rw [Finset.sum_congr rfl fun x _ => hz x, Finset.sum_eq_single ⟨y, hy⟩]
      · exact hself ⟨y, hy⟩
      · exact fun x _ hx => (hφ x).extFn_other (hκ x) hy (fun h => hx (Subtype.ext h.symm)) _
      · exact fun h => absurd (Finset.mem_univ _) h
    simp only [χ, h2, sub_self]
  -- the parts of the core
  obtain ⟨A⟩ := W.exists_cover
  obtain ⟨ρ, hρ⟩ := A.exists_partition
  have hSa : ∀ a : A.Idx, ∃ S : ℝ, 0 ≤ S ∧ ∀ q : ℝ × ℝ, S < q.1 → χ (A.pol a q) = 0 ∨ A.cut a q.1 = 0 := by
    rintro (j | x)
    · refine ⟨3, by norm_num, fun q hq => Or.inr ?_⟩
      change β q.1 * (1 - β (q.1 - 2)) = 0
      rw [Real.smoothTransition.one_of_one_le (show 1 ≤ q.1 - 2 by linarith), sub_self, mul_zero]
    · obtain ⟨S, hS⟩ := (A.neck_hol x).exists_polar_nhds (hχ0 x.1 x.2)
      exact ⟨max S 0, le_max_right _ _, fun q hq => Or.inl (hS q ((le_max_left _ _).trans hq.le)).2⟩
  choose S hS0 hS using hSa
  have hnot : ∀ (a : A.Idx) (z : ℂ), Real.exp (-2 * Real.pi * S a) ≤ ‖z‖ → ‖z‖ ≤ 1 → z ∈ (A.ch a).target ∧ (A.ch a).symm z ∉ W.pts := fun a z h1 h2 => by
    obtain ⟨p, rfl, -⟩ := exists_expPolar_eq (norm_pos_iff.1 ((Real.exp_pos _).trans_le h1))
    rw [GWMemoir.norm_expPolar, Real.exp_le_one_iff] at h2
    have hp : 0 ≤ p.1 := by nlinarith [Real.pi_pos]
    exact ⟨A.expPolar_mem hp, A.pol_notMem hp⟩
  choose N hN hxN g hg hgv using fun a : A.Idx => exists_ringFamily (k := ℓ) (δ := δ) (h0 := h0) (hmono := hmono) (v := fun x z => f x ((A.ch a).symm z)) (x₀ := x₀) (hS0 a)
    (fun z h1 h2 => hF _ _ (A.isHol a) z (hnot a z h1 h2).1 (hnot a z h1 h2).2) fun z h1 h2 => by
      obtain ⟨h3, h4⟩ := hnot a z h1 h2
      have h5 : Tendsto (fun q : Z 0 × ℂ => (q.1, (A.ch a).symm q.2)) (𝓝 (x₀, z)) (𝓝 (x₀, (A.ch a).symm z)) :=
        continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) (g := (A.ch a).symm) ((A.ch a).continuousAt_symm h3) continuousAt_snd)
      filter_upwards [h5.eventually (hc _ h4), continuousAt_snd.eventually ((A.ch a).open_target.mem_nhds h3)] with q h6 h7
      exact ContinuousAt.comp (f := (A.ch a).symm) (g := f q.1) h6 ((A.ch a).continuousAt_symm h7)
  choose c T hc1 hT using fun a : A.Idx => exists_halfOp_weight (δ := δ) (h0 := h0) (hmono := hmono) (w := A.wt a) (w0 := A.wt_zero a) (wmono := A.wt_mono a) hℓ (S a)
  choose r hr hrv using fun a : A.Idx => exists_half hℓ (isScDomain_open (hN a)) (hT a) (hg a) (fun x hx => (hgv a x hx).1) e
  have hwt : ∀ (a : A.Idx) m, A.ctr a ∈ W.pts → W.w m (A.ctr a) ≤ A.wt a m := by
    rintro (j | x) m hx
    · exact absurd hx (Set.disjoint_left.1 (A.ann_avoid j) (A.ann_hol j).1)
    · exact le_rfl
  choose η h1 h2 using fun a : A.Idx => exists_extOp (M := SobModel.restr ℓ (A.wt a) (A.wt_zero a) (A.wt_mono a) (Ioi 0) measurableSet_Ioi) (A.isDisk a) isSide_pos
    (fun m => hℓ.trans (Nat.le_add_right ℓ m)) e hℓ (A.isCut a) (fun m => le_rfl) (hwt a)
  choose μ hμ using fun a : A.Idx => exists_mulOp W F hℓ (χ := fun y => χ y * Cover.coef ρ a y) (hχ.mul (Cover.contMDiff_coef hρ a))
    (fun y hy => (hχ0 y hy).mono fun z hz => by rw [hz, (hχ0 y hy).self_of_nhds, zero_mul, zero_mul])
    fun y y' h => by rw [(hχ0 y (W.mem_pts_left h)).self_of_nhds, (hχ0 y' (W.mem_pts_right h)).self_of_nhds, zero_mul, zero_mul]
  -- the parts at the points
  choose T' hT' using fun z : W.pts => exists_halfOp (δ := fun m => W.w m z.1) (h0 := W.w_nonneg 0 z.1) (hmono := W.mono z.1) hℓ
  choose r' hr' hrv' using fun z : W.pts => exists_half (c := fun _ => 1) hℓ (isScDomain_open hO) (fun v s t => (hT' z v s t).trans (one_mul _).symm) (hG z) (fun x hx => (hGv z x hx).1) e
  choose η' h1' h2' using fun z : W.pts => exists_extOp (M := SobModel.restr ℓ (fun m => W.w m z.1) (W.w_nonneg 0 z.1) (W.mono z.1) (Ioi 0) measurableSet_Ioi) (hφ z) isSide_pos
    (fun m => hℓ.trans (Nat.le_add_right ℓ m)) e hℓ (hκ z) (fun m => le_rfl) fun m _ => le_rfl
  -- the values
  let L : Submodule ℝ (W.pts → F) :=
    { carrier := {b | (∀ z : W.pts, z.1 ∈ W.Γ → b z = 0) ∧ ∀ z z' : W.pts, s(z.1, z'.1) ∈ W.D → b z = b z'}
      add_mem' := fun ha hb => ⟨fun z hz => by rw [Pi.add_apply, ha.1 z hz, hb.1 z hz, add_zero], fun z z' h => by rw [Pi.add_apply, Pi.add_apply, ha.2 z z' h, hb.2 z z' h]⟩
      zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
      smul_mem' := fun t a ha => ⟨fun z hz => by rw [Pi.smul_apply, ha.1 z hz, smul_zero], fun z z' h => by rw [Pi.smul_apply, Pi.smul_apply, ha.2 z z' h]⟩ }
  obtain ⟨Pr, hPr⟩ := LinearMap.exists_extend (LinearMap.id : L →ₗ[ℝ] L)
  have hPr' : ∀ b ∈ L, (Pr b : W.pts → F) = b := fun b hb => congrArg Subtype.val (LinearMap.congr_fun hPr ⟨b, hb⟩)
  let C₀ : X.S → (W.pts → F) →L[ℝ] F := fun y => ∑ z : W.pts, extFn (φ z) (κ z) (fun _ => 1) y •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : W.pts => F) z).comp (LinearMap.toContinuousLinearMap (L.subtype.comp Pr)))
  have hC₀ : ∀ y b, C₀ y b = ∑ z : W.pts, extFn (φ z) (κ z) (fun _ => 1) y • (Pr b : W.pts → F) z := fun y b => by
    simp only [C₀, _root_.sum_apply, _root_.smul_apply]; rfl
  have hC₀p : ∀ (z : W.pts) b, C₀ z.1 b = (Pr b : W.pts → F) z := fun z b => by
    rw [hC₀, Finset.sum_eq_single z, hself, one_smul]
    · exact fun x _ hx => by rw [(hφ x).extFn_other (hκ x) z.2 (fun h => hx (Subtype.ext h.symm)), zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h
  obtain ⟨C, hC⟩ := exists_constOp W hℓ C₀ (fun b => by
      simp only [hC₀]
      exact ContMDiff.sum fun z _ => ((hφ z).contMDiff_extFn (hκ z)).smul contMDiff_const)
    (fun y hy => by
      have h3 : ∀ᶠ z in 𝓝 y, ∀ x : W.pts, extFn (φ x) (κ x) (fun _ => 1) z = extFn (φ x) (κ x) (fun _ => 1) y :=
        Filter.eventually_all.2 fun x => (hφ x).eventually_extFn_const (hκ x) hy
      filter_upwards [h3] with z hz
      exact ContinuousLinearMap.ext fun b => by rw [hC₀, hC₀]; exact Finset.sum_congr rfl fun x _ => by rw [hz x])
    (fun y hy => ContinuousLinearMap.ext fun b => (hC₀p ⟨y, Or.inl hy⟩ b).trans ((Pr b).2.1 _ hy))
    fun y y' h => ContinuousLinearMap.ext fun b => (hC₀p ⟨y, W.mem_pts_left h⟩ b).trans (((Pr b).2.2 _ _ h).trans (hC₀p ⟨y', W.mem_pts_right h⟩ b).symm)
  have hval : IsScSmooth (F := ScBanach.const (W.pts → F)) O fun x => (fun z => f x z.1 : W.pts → F) := by
    have h3 : IsScSmooth (F := ScBanach.const (W.pts → F)) O fun x => ∑ z : W.pts, ContinuousLinearMap.single ℝ (fun _ : W.pts => F) z (f x z.1) :=
      IsScSmooth.finsetSum (isScDomain_open hO) Finset.univ fun z _ => isScSmooth_clm_comp (isScDomain_open hO) _ (hv z.1 z.2)
    refine h3.congr (isScDomain_open hO) fun x _ => ?_
    exact Finset.univ_sum_single (fun z : W.pts => f x z.1)
  -- the sum
  let O₁ : Set (Z 0) := O ∩ ⋂ a, N a
  have hO₁ : IsOpen O₁ := hO.inter (isOpen_iInter_of_finite hN)
  have hd := isScDomain_open (X := Z) hO₁
  refine ⟨O₁, hO₁, ⟨hx₀, mem_iInter.2 hxN⟩, inter_subset_left, fun x => (∑ a : A.Idx, μ a 0 (η a 0 (r a x))) + ((∑ z : W.pts, η' z 0 (r' z x)) + C 0 fun z => f x z.1), ?_, fun x hx y => ?_⟩
  · refine (IsScSmooth.finsetSum hd Finset.univ fun a _ => ?_).add hd ((IsScSmooth.finsetSum hd Finset.univ fun z _ => ?_).add hd ?_)
    · exact IsScSmooth.comp hd (isScDomain_univ _) ((μ a).isScSmooth (isScDomain_univ _)) (IsScSmooth.comp hd (isScDomain_univ _) ((η a).isScSmooth (isScDomain_univ _))
        (IsScSmooth.of_subset hd (fun x hx => mem_iInter.1 hx.2 a) (hr a)) (mapsTo_univ _ _)) (mapsTo_univ _ _)
    · exact IsScSmooth.comp hd (isScDomain_univ _) ((η' z).isScSmooth (isScDomain_univ _)) (IsScSmooth.of_subset hd inter_subset_left (hr' z)) (mapsTo_univ _ _)
    · exact IsScSmooth.comp hd (isScDomain_univ _) (C.isScSmooth (isScDomain_univ _)) (IsScSmooth.of_subset hd inter_subset_left hval) (mapsTo_univ _ _)
  -- the values of the sum
  have k1 : ∀ a : A.Idx, W.ev F hℓ 0 y (μ a 0 (η a 0 (r a x))) = (χ y * ρ a y) • f x y := fun a => by
    rw [hμ, mul_smul, mul_smul]
    by_cases hχy : χ y = 0
    · rw [hχy, zero_smul, zero_smul]
    congr 1
    by_cases hρy : ρ a y = 0
    · rw [Cover.coef, hρy, zero_div, zero_smul, zero_smul]
    have hy : y ∉ W.pts := fun h => hχy (hχ0 y h).self_of_nhds
    have hreg := hρ a (subset_tsupport _ hρy)
    obtain ⟨q, rfl, hq⟩ := A.exists_pol hreg.1 (Cover.ch_ne_zero hy hreg)
    have hq0 : 0 < q.1 := by
      have h3 := mem_ball_zero_iff.1 hreg.2.2
      rw [← hq, GWMemoir.norm_expPolar, Real.exp_lt_one_iff] at h3
      nlinarith [Real.pi_pos]
    have hcut : A.cutC a (expPolar q) ≠ 0 := by have h3 := hreg.2.1; rwa [← hq] at h3
    have hqS : q.1 ≤ S a := by
      by_contra h3
      rcases hS a q (not_le.1 h3) with h4 | h4
      · exact hχy h4
      · exact hcut ((A.cutC_expPolar a q).trans h4)
    have h5 : W.ev F hℓ 0 (A.pol a q) (η a 0 (r a x)) = A.cutC a (expPolar q) • f x (A.pol a q) := by
      refine e.injective (funext fun i => ?_)
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      refine (h1 a 0 (r a x) q hq0.le i).trans (congrArg (A.cutC a (expPolar q) * ·) ?_)
      have h6 := hrv a x (mem_iInter.1 hx.2 a) i ⟨1 * q.1, by rw [one_mul]; exact hq0.le⟩ (1 * q.2)
      refine h6.trans ?_
      simp only [one_mul]
      rw [hc1 a q.1 (abs_le.2 ⟨by linarith, hqS⟩), one_mul, (hgv a x (mem_iInter.1 hx.2 a)).2 q hq0.le hqS]
      rfl
    rw [h5, smul_smul, Cover.coef, ← hq, div_mul_cancel₀ _ hcut]
  have k2 : ∀ z : W.pts, W.ev F hℓ 0 y (η' z 0 (r' z x)) = extFn (φ z) (κ z) (fun _ => 1) y • (f x y - f x z.1) := fun z => by
    by_cases hy : y ∈ (φ z).source ∧ ‖φ z y‖ < 1 ∧ φ z y ≠ 0
    · obtain ⟨hys, hy1, hy0⟩ := hy
      obtain ⟨q, hq, -⟩ := exists_expPolar_eq hy0
      replace hq := hq.symm
      have hyq : y = X.polar (φ z) q := by rw [NodedSurface.polar, ← hq, (φ z).left_inv hys]
      have hq0 : 0 ≤ q.1 := by
        rw [hq, GWMemoir.norm_expPolar, Real.exp_lt_one_iff] at hy1
        nlinarith [Real.pi_pos]
      refine e.injective (funext fun i => ?_)
      rw [extFn_mem hys, mul_one, hq, hyq, map_smul, Pi.smul_apply, smul_eq_mul]
      refine (h1' z 0 (r' z x) q hq0 i).trans ?_
      have h3 := hrv' z x hx.1 i ⟨1 * q.1, by rw [one_mul]; exact hq0⟩ (1 * q.2)
      refine (congrArg (κ z (expPolar q) * ·) h3).trans ?_
      simp only [one_mul]
      by_cases h4 : s₀ z ≤ q.1
      · rw [(hGv z x hx.1).2 q h4]
      · have h5 : κ z (expPolar q) = 0 := (farCut_expPolar _ _).trans (Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 h4]))
        rw [h5, zero_mul, zero_mul]
    · have h3 : y ∈ (φ z).source → 1 ≤ ‖φ z y‖ ∨ φ z y = 0 := fun h4 => by
        by_contra h5
        push Not at h5
        exact hy ⟨h4, h5⟩
      refine (h2' z 0 (r' z x) y h3).trans (Eq.symm ?_)
      by_cases h4 : y ∈ (φ z).source ∧ φ z y = 0
      · have h5 : y = z.1 := (φ z).injOn h4.1 (hφ z).hol.1 (h4.2.trans (hφ z).hol.2.1.symm)
        rw [h5, sub_self, smul_zero]
      · rw [(hφ z).extFn_eq_zero (hκ z) _ fun h5 => (h3 h5).resolve_right fun h6 => h4 ⟨h5, h6⟩, zero_smul]
  have k3 : W.ev F hℓ 0 y (C 0 fun z => f x z.1) = ∑ z : W.pts, extFn (φ z) (κ z) (fun _ => 1) y • f x z.1 := by
    rw [hC, hC₀, hPr' _ ⟨fun z hz => hΓ x hx.1 z.1 hz, fun z z' h => hD x hx.1 _ _ h⟩]
  rw [map_add, map_add, map_sum, map_sum, Finset.sum_congr rfl fun a _ => k1 a, Finset.sum_congr rfl fun z _ => k2 z, k3, ← Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum,
    Cover.sum_partition, mul_one, Finset.sum_congr rfl fun z _ => by rw [← smul_add, sub_add_cancel], ← Finset.sum_smul, ← add_smul]
  simp only [χ, sub_add_cancel, one_smul]

end EndSystem

end SFT
