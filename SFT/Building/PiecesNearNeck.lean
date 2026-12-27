import SFT.Building.PiecesNearElement
import SFT.Orbit.StraightenSwap
import SFT.Building.TransitionIface
import SFT.Building.BundleTransitionEnds

/-!
# Convergence of the remainders on ends and necks in the weighted spaces

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, (2.4), (2.5) (gluing with `β`); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*,
arXiv 1808.07147, Lectures 7, 8, and *Polyfold and SFT Notes II*, arXiv 1808.04939, Section 3.  The argument is ours.

* **`exists_end_tendsto`** (positive end), **`exists_end_tendsto_neg`** (negative end): remainders which converge in `H³` on every part `[0, ℓ] × S¹`, and whose derivatives up to order `3` are at most
  `M e^{-μ s}`, `μ > δ₀`, uniformly in the index, converge in `H^{3,δ₀}` of the half-cylinder.
* **`exists_ifaceVal_tendsto`**: the same for an interface pair, with parameters `r_i → 0`, `r_i ≥ 0`: the neck may be finite or infinite.  The remainder is split by cut-offs in the middle of the neck, and
  the two halves are the elements which are glued in our charts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit

noncomputable section

namespace SFT

/-! ## 1. Representatives and coordinates -/

/-- Convergent families have convergent lifts under a surjective operator between Banach spaces. -/
theorem exists_tendsto_lift {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (T : E →L[ℝ] F) (hT : Surjective T)
    {ι : Type*} {l : Filter ι} {g : ι → F} {g₀ : F} (h : Tendsto g l (𝓝 g₀)) : ∃ (u : ι → E) (u₀ : E), Tendsto u l (𝓝 u₀) ∧ (∀ i, T (u i) = g i) ∧ T u₀ = g₀ := by
  obtain ⟨C, -, hC⟩ := T.exists_preimage_norm_le hT
  obtain ⟨u₀, hu₀⟩ := hT g₀
  choose e he hen using fun i => hC (g i - g₀)
  refine ⟨fun i => u₀ + e i, u₀, ?_, fun i => by rw [map_add, hu₀, he, add_sub_cancel], hu₀⟩
  have h1 : Tendsto (fun i => C * ‖g i - g₀‖) l (𝓝 (C * 0)) := (tendsto_iff_norm_sub_tendsto_zero.1 h).const_mul C
  rw [mul_zero] at h1
  have h2 : Tendsto e l (𝓝 0) := squeeze_zero_norm hen h1
  simpa using h2.const_add u₀

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma crd_halfP_mk (u : Option (Fin N) → H (3 + 0) (δ_nonneg δ h0 hmono 0)) (p : HalfP) (c : Option (Fin N)) :
    crd c (halfP (h0 := h0) (hmono := hmono) (fun c => qPo 3 δ h0 hmono 0 (u c)) p) = repC (two_le_three_add 0) (u c) (p.1.1, p.2) :=
  (crd_ofCrd _ c).trans (congrFun (fnC_π (modP δ h0 hmono) halfPos (m := 0) (two_le_three_add 0) (u c)) p)

lemma crd_halfN_mk (u : Option (Fin N) → H (3 + 0) (δ_nonneg δ h0 hmono 0)) (p : HalfN) (c : Option (Fin N)) :
    crd c (halfN (h0 := h0) (hmono := hmono) (fun c => qNo 3 δ h0 hmono 0 (u c)) p) = repC (two_le_three_add 0) (u c) (p.1.1, p.2) :=
  (crd_ofCrd _ c).trans (congrFun (fnC_π (modN δ h0 hmono) halfNeg (m := 0) (two_le_three_add 0) (u c)) p)

lemma halfP_injective : Injective (halfP (N := N) (h0 := h0) (hmono := hmono)) := fun h h' e => funext fun c =>
  fnC_injective (modP δ h0 hmono) halfPos (fun _ => two_le_three_add _) 0 (funext fun p => by have := congrArg (crd c) (congrFun e p); rwa [halfP, halfP, crd_ofCrd, crd_ofCrd] at this)

lemma halfN_injective : Injective (halfN (N := N) (h0 := h0) (hmono := hmono)) := fun h h' e => funext fun c =>
  fnC_injective (modN δ h0 hmono) halfNeg (fun _ => two_le_three_add _) 0 (funext fun p => by have := congrArg (crd c) (congrFun e p); rwa [halfN, halfN, crd_ofCrd, crd_ofCrd] at this)

lemma exists_repP (h : (posSc N δ h0 hmono) 0) : ∃ u : Option (Fin N) → H (3 + 0) (δ_nonneg δ h0 hmono 0), (fun c => qPo 3 δ h0 hmono 0 (u c)) = h :=
  ⟨fun c => (Submodule.mkQ_surjective _ (h c)).choose, funext fun c => (Submodule.mkQ_surjective _ (h c)).choose_spec⟩

lemma exists_repN (h : (negSc N δ h0 hmono) 0) : ∃ u : Option (Fin N) → H (3 + 0) (δ_nonneg δ h0 hmono 0), (fun c => qNo 3 δ h0 hmono 0 (u c)) = h :=
  ⟨fun c => (Submodule.mkQ_surjective _ (h c)).choose, funext fun c => (Submodule.mkQ_surjective _ (h c)).choose_spec⟩

/-! ## 2. The ends -/

/-- **The remainder `f` decays with the rate `μ` and the constant `M` on `{s > S}`**, and on `{S < s < R/2 + 2}` for a neck of length `R` (`b` says that the neck is finite). -/
structure DecaysOn (S M μ : ℝ) (b : Prop) (R : ℝ) (f : ℝ × ℝ → Tgt N) : Prop where
  smooth : ContDiffOn ℝ ∞ f {p | S < p.1 ∧ (b → p.1 < R / 2 + 2)}
  periodic : ∀ s t, S < s → (b → s < R / 2 + 2) → f (s, t + 1) = f (s, t)
  bound : ∀ j ≤ 3, ∀ p : ℝ × ℝ, S < p.1 → (b → p.1 < R / 2 + 2) → ‖iteratedFDeriv ℝ j f p‖ ≤ M * Real.exp (-(μ * p.1))

lemma isOpen_decay (S : ℝ) (b : Prop) (R : ℝ) : IsOpen {p : ℝ × ℝ | S < p.1 ∧ (b → p.1 < R / 2 + 2)} := by
  by_cases hb : b
  · simp only [hb, true_imp_iff]
    exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  · simp only [hb, false_imp_iff, and_true]
    exact isOpen_lt continuous_const continuous_fst

/-- The coordinates of a decaying function decay. -/
lemma DecaysOn.crd {S M μ : ℝ} {b : Prop} {R : ℝ} {f : ℝ × ℝ → Tgt N} (h : DecaysOn S M μ b R f) (c : Option (Fin N)) :
    ContDiffOn ℝ ∞ (fun p => crd c (f p)) {p | S < p.1 ∧ (b → p.1 < R / 2 + 2)} ∧ (∀ s t, S < s → (b → s < R / 2 + 2) → crd c (f (s, t + 1)) = crd c (f (s, t))) ∧
      ∀ j ≤ 3, ∀ p : ℝ × ℝ, S < p.1 → (b → p.1 < R / 2 + 2) → ‖iteratedFDeriv ℝ j (fun p => crd c (f p)) p‖ ≤ ‖crdL' (N := N) c‖ * |M| * Real.exp (-(μ * p.1)) := by
  refine ⟨(crdL' c).contDiff.comp_contDiffOn h.smooth, fun s t h1 h2 => by rw [h.periodic s t h1 h2], fun j hj p h1 h2 => ?_⟩
  have hs : ContDiffAt ℝ ∞ f p := h.smooth.contDiffAt ((isOpen_decay S b R).mem_nhds ⟨h1, h2⟩)
  have e := (crdL' (N := N) c).norm_iteratedFDeriv_comp_left (hs.of_le (leInfty j)) le_rfl
  refine e.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h.bound j hj p h1 h2).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)) (norm_nonneg _)

variable {ι : Type*} {l : Filter ι}

/-- **Convergence of the remainders at a positive end in the weighted norm.** -/
theorem exists_end_tendsto {μ : ℝ} (hμ : δ 0 < μ) {f : ι → ℝ × ℝ → Tgt N} {h₀ : (posSc N δ h0 hmono) 0} {S M : ℝ} (tail : ∀ᶠ i in l, DecaysOn S M μ False 0 (f i))
    (loc : ∀ ℓ : ℝ, ∃ (g : ι → (posSc N δ h0 hmono) 0) (g₀ : (posSc N δ h0 hmono) 0), Tendsto g l (𝓝 g₀) ∧ (∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ ℓ → halfP (g i) (upP p) = f i p) ∧
      ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ ℓ → halfP g₀ (upP p) = halfP h₀ (upP p)) :
    ∃ h : ι → (posSc N δ h0 hmono) 0, Tendsto h l (𝓝 h₀) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → halfP (h i) (upP p) = f i p := by
  obtain ⟨u₀, rfl⟩ := exists_repP h₀
  have up1 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ((upP p).1.1, (upP p).2) = (p.1, ((p.2 : ℝ) : S1)) := fun p hp => Prod.ext (max_eq_left hp) rfl
  have key : ∀ c, ∃ (u : ι → H (3 + 0) (δ_nonneg δ h0 hmono 0)) (u' : H (3 + 0) (δ_nonneg δ h0 hmono 0)), Tendsto u l (𝓝 u') ∧
      (∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → repC (two_le_three_add 0) (u i) (p.1, ((p.2 : ℝ) : S1)) = crd c (f i p)) ∧
      ∀ p : ℝ × ℝ, 0 ≤ p.1 → repC (two_le_three_add 0) u' (p.1, ((p.2 : ℝ) : S1)) = repC (two_le_three_add 0) (u₀ c) (p.1, ((p.2 : ℝ) : S1)) := fun c => by
    refine exists_tendsto_of_decay (two_le_three_add 0) (δ_nonneg δ h0 hmono 0) hμ (S := S) (M := ‖crdL' (N := N) c‖ * |M|) ?_ fun ℓ => ?_
    · filter_upwards [tail] with i hi
      obtain ⟨h1, h2, h3⟩ := hi.crd c
      exact ⟨h1.mono fun p hp => ⟨hp.1, False.elim⟩, fun s t hs => h2 s t hs False.elim, fun j hj p hp => h3 j hj p hp False.elim⟩
    · obtain ⟨g, g₀, h1, h2, h3⟩ := loc ℓ
      obtain ⟨v, v₀, h4, h5, h6⟩ := exists_tendsto_lift (qPo 3 δ h0 hmono 0) (Submodule.mkQ_surjective _) (tendsto_pi_nhds.1 h1 c)
      have ev : ∀ (w : H (3 + 0) (δ_nonneg δ h0 hmono 0)) (h : (posSc N δ h0 hmono) 0), qPo 3 δ h0 hmono 0 w = h c → ∀ p : ℝ × ℝ, 0 ≤ p.1 →
          repC (two_le_three_add 0) w (p.1, ((p.2 : ℝ) : S1)) = crd c (halfP h (upP p)) := fun w h hw p hp => by
        rw [halfP, crd_ofCrd, ← hw, ← up1 p hp]
        exact (congrFun (fnC_π (modP δ h0 hmono) halfPos (m := 0) (two_le_three_add 0) w) (upP p)).symm
      refine ⟨v, v₀, h4, ?_, fun p hp hp' => ?_⟩
      · filter_upwards [h2] with i hi p hp hp'
        rw [ev _ _ (h5 i) p hp, hi p hp hp']
      · rw [ev _ _ h6 p hp, h3 p hp hp', crd_halfP_mk, up1 p hp]
  choose u u' hu hf hu' using key
  have e : (fun c => qPo 3 δ h0 hmono 0 (u' c)) = fun c => qPo 3 δ h0 hmono 0 (u₀ c) := halfP_injective (funext fun z => crd_ext fun c => by
    obtain ⟨p, hp, rfl, -⟩ := exists_upP z
    rw [crd_halfP_mk, crd_halfP_mk, up1 p hp, hu' c p hp])
  refine ⟨fun i c => qPo 3 δ h0 hmono 0 (u c i), ?_, ?_⟩
  · rw [← e]
    exact tendsto_pi_nhds.2 fun c => ((qPo 3 δ h0 hmono 0).continuous.tendsto _).comp (hu c)
  · filter_upwards [eventually_all.2 hf] with i hi p hp
    exact crd_ext fun c => by rw [crd_halfP_mk, up1 p hp, hi c p hp]

/-- **Convergence of the remainders at a negative end in the weighted norm**, in the coordinates `(-s, -t)`. -/
theorem exists_end_tendsto_neg {μ : ℝ} (hμ : δ 0 < μ) {f : ι → ℝ × ℝ → Tgt N} {h₀ : (negSc N δ h0 hmono) 0} {S M : ℝ} (tail : ∀ᶠ i in l, DecaysOn S M μ False 0 (f i))
    (loc : ∀ ℓ : ℝ, ∃ (g : ι → (negSc N δ h0 hmono) 0) (g₀ : (negSc N δ h0 hmono) 0), Tendsto g l (𝓝 g₀) ∧ (∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ ℓ → halfN (g i) (dnP p) = f i p) ∧
      ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ ℓ → halfN g₀ (dnP p) = halfN h₀ (dnP p)) :
    ∃ h : ι → (negSc N δ h0 hmono) 0, Tendsto h l (𝓝 h₀) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → halfN (h i) (dnP p) = f i p := by
  obtain ⟨u₀, rfl⟩ := exists_repN h₀
  have hk := two_le_three_add 0
  have dn1 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ((dnP p).1.1, (dnP p).2) = (-p.1, -((p.2 : ℝ) : S1)) := fun p hp => by
    refine Prod.ext ?_ (AddCircle.coe_neg _)
    change (clampN p.1 : Iic (0 : ℝ)).1 = -p.1
    rw [clampN_of_nonneg hp]
  have key : ∀ c, ∃ (u : ι → H (3 + 0) (δ_nonneg δ h0 hmono 0)) (u' : H (3 + 0) (δ_nonneg δ h0 hmono 0)), Tendsto u l (𝓝 u') ∧
      (∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → repC (two_le_three_add 0) (u i) (p.1, ((p.2 : ℝ) : S1)) = crd c (f i p)) ∧
      ∀ p : ℝ × ℝ, 0 ≤ p.1 → repC (two_le_three_add 0) u' (p.1, ((p.2 : ℝ) : S1)) = repC (two_le_three_add 0) (reflH 0 0 (u₀ c)) (p.1, ((p.2 : ℝ) : S1)) := fun c => by
    refine exists_tendsto_of_decay (two_le_three_add 0) (δ_nonneg δ h0 hmono 0) hμ (S := S) (M := ‖crdL' (N := N) c‖ * |M|) ?_ fun ℓ => ?_
    · filter_upwards [tail] with i hi
      obtain ⟨h1, h2, h3⟩ := hi.crd c
      exact ⟨h1.mono fun p hp => ⟨hp.1, False.elim⟩, fun s t hs => h2 s t hs False.elim, fun j hj p hp => h3 j hj p hp False.elim⟩
    · obtain ⟨g, g₀, h1, h2, h3⟩ := loc ℓ
      obtain ⟨v, v₀, h4, h5, h6⟩ := exists_tendsto_lift (qNo 3 δ h0 hmono 0) (Submodule.mkQ_surjective _) (tendsto_pi_nhds.1 h1 c)
      have ev : ∀ (w : H (3 + 0) (δ_nonneg δ h0 hmono 0)) (h : (negSc N δ h0 hmono) 0), qNo 3 δ h0 hmono 0 w = h c → ∀ p : ℝ × ℝ, 0 ≤ p.1 →
          repC (two_le_three_add 0) (reflH 0 0 w) (p.1, ((p.2 : ℝ) : S1)) = crd c (halfN h (dnP p)) := fun w h hw p hp => by
        rw [halfN, crd_ofCrd, ← hw, repC_reflH, ← dn1 p hp]
        exact (congrFun (fnC_π (modN δ h0 hmono) halfNeg (m := 0) (two_le_three_add 0) w) (dnP p)).symm
      refine ⟨fun i => reflH 0 0 (v i), reflH 0 0 v₀, ((reflH 0 0).continuous.tendsto _).comp h4, ?_, fun p hp hp' => ?_⟩
      · filter_upwards [h2] with i hi p hp hp'
        rw [ev _ _ (h5 i) p hp, hi p hp hp']
      · rw [ev _ _ h6 p hp, h3 p hp hp', crd_halfN_mk, dn1 p hp, repC_reflH]
  choose u u' hu hf hu' using key
  have e : (fun c => qNo 3 δ h0 hmono 0 (reflH 0 0 (u' c))) = fun c => qNo 3 δ h0 hmono 0 (u₀ c) := halfN_injective (funext fun z => crd_ext fun c => by
    obtain ⟨p, hp, rfl, -⟩ := exists_dnP z
    rw [crd_halfN_mk, crd_halfN_mk, dn1 p hp, repC_reflH, neg_neg, neg_neg, hu' c p hp, repC_reflH])
  refine ⟨fun i c => qNo 3 δ h0 hmono 0 (reflH 0 0 (u c i)), ?_, ?_⟩
  · rw [← e]
    exact tendsto_pi_nhds.2 fun c => ((qNo 3 δ h0 hmono 0).continuous.tendsto _).comp (((reflH 0 0).continuous.tendsto _).comp (hu c))
  · filter_upwards [eventually_all.2 hf] with i hi p hp
    exact crd_ext fun c => by rw [crd_halfN_mk, dn1 p hp, repC_reflH, neg_neg, neg_neg, hi c p hp]

/-! ## 3. The necks -/

variable {β : ℝ → ℝ}

/-- `β / (β² + (1 - β)²)`: the cut-off which inverts the gluing with `β` on the diagonal. -/
def splitCut (β : ℝ → ℝ) (s : ℝ) : ℝ := β s / (β s ^ 2 + (1 - β s) ^ 2)

lemma splitCut_den_pos (y : ℝ) : 0 < y ^ 2 + (1 - y) ^ 2 := by nlinarith [sq_nonneg (2 * y - 1)]

lemma contDiff_splitCut (hβ : IsCutoff β) : ContDiff ℝ ∞ (splitCut β) :=
  hβ.smooth.div ((hβ.smooth.pow 2).add ((contDiff_const.sub hβ.smooth).pow 2)) fun s => (splitCut_den_pos (β s)).ne'

lemma splitCut_one (hβ : IsCutoff β) {s : ℝ} (hs : s ≤ -1) : splitCut β s = 1 := by rw [splitCut, hβ.one_of_le s hs]; norm_num

lemma splitCut_zero (hβ : IsCutoff β) {s : ℝ} (hs : 1 ≤ s) : splitCut β s = 0 := by rw [splitCut, hβ.zero_of_ge hs, zero_div]

/-- `β(s) b(s) + β(-s) b(-s) = 1`. -/
lemma splitCut_sum (hβ : IsCutoff β) (s : ℝ) : β s * splitCut β s + β (-s) * splitCut β (-s) = 1 := by
  have h : β (-s) = 1 - β s := by linarith [hβ.symm s]
  rw [splitCut, splitCut, h, sub_sub_cancel, add_comm ((1 - β s) ^ 2), ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_one_iff_eq (splitCut_den_pos _).ne']
  ring

/-- The derivatives of `s ↦ b(s - R/2)` are bounded independently of `R`. -/
lemma exists_splitCut_bound (hβ : IsCutoff β) (k : ℕ) : ∃ K, 0 ≤ K ∧ ∀ i ≤ k, ∀ R s : ℝ, |iteratedDeriv i (fun s => splitCut β (s - R)) s| ≤ K := by
  have h1 : Mult k (splitCut β) := by
    refine NeckNeg.mult_of_bounds (contDiff_splitCut hβ) (fun i => ?_) k
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn ((contDiff_splitCut hβ).continuous_iteratedDeriv i (by exact_mod_cast le_top)).continuousOn
    refine ⟨|C| + 1, by positivity, fun s => ?_⟩
    have hc : ∀ (c : ℝ), |c| ≤ 1 → splitCut β =ᶠ[𝓝 s] (fun _ => c) → |iteratedDeriv i (splitCut β) s| ≤ |C| + 1 := fun c hc he => by
      rw [he.iteratedDeriv_eq i, iteratedDeriv_const]
      split_ifs
      · linarith [abs_nonneg C]
      · rw [abs_zero]; positivity
    rcases lt_or_ge s (-1) with h | h
    · exact hc 1 (by simp) (by filter_upwards [isOpen_Iio.mem_nhds h] with x hx using splitCut_one hβ (le_of_lt hx))
    rcases lt_or_ge 1 s with h' | h'
    · exact hc 0 (by simp) (by filter_upwards [isOpen_Ioi.mem_nhds h'] with x hx using splitCut_zero hβ (le_of_lt hx))
    · exact (hC s ⟨h, h'⟩).trans ((le_abs_self _).trans (by linarith))
  obtain ⟨K, hK⟩ := h1.bdd
  refine ⟨|K|, abs_nonneg _, fun i hi R s => ?_⟩
  rw [iteratedDeriv_comp_sub_const]
  exact (hK i hi _).trans (le_abs_self _)

open Classical in
/-- The remainder on a neck of length `R`, cut off in the middle; the remainder itself on an infinite neck. -/
def halfCut (β : ℝ → ℝ) (b : Prop) (R : ℝ) (f : ℝ × ℝ → Tgt N) (p : ℝ × ℝ) : Tgt N :=
  if b then (if p.1 < R / 2 + 2 then splitCut β (p.1 - R / 2) • f p else 0) else f p

/-- **The two halves of a decaying remainder decay on the whole half-cylinder.** -/
theorem exists_decaysOn_halfCut (hβ : IsCutoff β) : ∃ K : ℝ, ∀ {S M μ : ℝ} {b : Prop} {R : ℝ} {f : ℝ × ℝ → Tgt N}, 0 ≤ M → (b → S < R / 2 + 1) → DecaysOn S M μ b R f →
    DecaysOn S (K * M) μ False 0 (halfCut β b R f) := by
  obtain ⟨K, hK, hb⟩ := exists_splitCut_bound hβ 3
  refine ⟨2 ^ 3 * K + 1, fun {S M μ b R f} hM hS h => ?_⟩
  by_cases hbb : b
  swap
  · have e : halfCut β b R f = f := funext fun p => if_neg hbb
    have hs : {p : ℝ × ℝ | S < p.1 ∧ (b → p.1 < R / 2 + 2)} = {p : ℝ × ℝ | S < p.1 ∧ (False → p.1 < (0 : ℝ) / 2 + 2)} := by ext p; simp [hbb]
    rw [e]
    refine ⟨hs ▸ h.smooth, fun s t h1 _ => h.periodic s t h1 fun h => absurd h hbb, fun j hj p h1 _ => (h.bound j hj p h1 fun h => absurd h hbb).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM (by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 ^ 3) hK])) (Real.exp_pos _).le
  have e : ∀ p : ℝ × ℝ, halfCut β b R f p = if p.1 < R / 2 + 2 then splitCut β (p.1 - R / 2) • f p else 0 := fun p => if_pos hbb
  have e1 : ∀ p : ℝ × ℝ, p.1 < R / 2 + 2 → halfCut β b R f =ᶠ[𝓝 p] fun x => splitCut β (x.1 - R / 2) • f x := fun p hp => by
    filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds (show p.1 < R / 2 + 2 from hp)] with x hx
    rw [e]; exact if_pos hx
  have e2 : ∀ p : ℝ × ℝ, R / 2 + 1 < p.1 → halfCut β b R f =ᶠ[𝓝 p] fun _ => 0 := fun p hp => by
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds (show R / 2 + 1 < p.1 from hp)] with x hx
    rw [e]
    split_ifs
    · rw [splitCut_zero hβ (by have : R / 2 + 1 < x.1 := hx; linarith), zero_smul]
    · rfl
  have hbs : ContDiff ℝ ∞ fun s => splitCut β (s - R / 2) := (contDiff_splitCut hβ).comp (contDiff_id.sub contDiff_const)
  have hf : ∀ p : ℝ × ℝ, S < p.1 → p.1 < R / 2 + 2 → ContDiffAt ℝ ∞ f p := fun p h1 h2 => h.smooth.contDiffAt ((isOpen_decay S b R).mem_nhds ⟨h1, fun _ => h2⟩)
  refine ⟨fun p hp => ContDiffAt.contDiffWithinAt ?_, fun s t h1 _ => ?_, fun j hj p h1 _ => ?_⟩
  · rcases lt_or_ge p.1 (R / 2 + 2) with h2 | h2
    · exact (((hbs.comp contDiff_fst).contDiffAt).smul (hf p hp.1 h2)).congr_of_eventuallyEq (e1 p h2)
    · exact contDiffAt_const.congr_of_eventuallyEq (e2 p (by linarith))
  · rw [e, e]
    change (if s < R / 2 + 2 then _ else _) = if s < R / 2 + 2 then _ else _
    split_ifs with h2
    · rw [h.periodic s t h1 fun _ => h2]
    · rfl
  · rcases lt_or_ge p.1 (R / 2 + 2) with h2 | h2
    · rw [((e1 p h2).iteratedFDeriv ℝ j).eq_of_nhds]
      refine (norm_iteratedFDeriv_cut_le hbs (hf p h1 h2) hK (fun i hi => hb i hi (R / 2) p.1) (fun i hi => h.bound i hi p h1 fun _ => h2) j hj).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hM) (Real.exp_pos _).le
    · rw [((e2 p (by linarith)).iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero_fun]
      simp only [Pi.zero_apply, norm_zero]
      positivity

/-- The remainder at the lower end: `v(s, t) - (T s + c^x, γ(k t + m))`. -/
def lowRem (γ₀ : S1 → RN N) (o : WOrbitRN N) (P : W4) (v : ℂ → Tgt N) (p : ℝ × ℝ) : Tgt N := v (expPolar p) - stdEnd (loopR γ₀) o.T o.k P.1 P.2.2.1 p

/-- The remainder at the upper end: `v(s, t) - (-T s + c^y, γ(-k t + m + kϑ))`. -/
def upRem (γ₀ : S1 → RN N) (o : WOrbitRN N) (P : W4) (v : ℂ → Tgt N) (p : ℝ × ℝ) : Tgt N :=
  v (expPolar p) - stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) P.2.1 (P.2.2.1 + o.k * P.2.2.2) p

/-- The gluing parameters tend to `0` and are defined. -/
theorem eventually_neck (o : WOrbitRN N) {r : ι → ℝ} {P : ι → W4} {P₀ : W4} (hr : Tendsto r l (𝓝 0)) (hP : Tendsto P l (𝓝 P₀)) (ℓ : ℝ) :
    ∀ᶠ i in l, (r i, (P i).2.1 - (P i).1) ∈ rhoDomain o.T ∧ (0 < r i → ℓ < glLength (parGl o.T (r i, P i))) := by
  have h1 : Tendsto (fun i => (r i, (P i).2.1 - (P i).1)) l (𝓝 (0, P₀.2.1 - P₀.1)) := hr.prodMk_nhds (((continuous_fst.comp continuous_snd).sub continuous_fst).tendsto P₀ |>.comp hP)
  have h0 := zero_mem_rhoDomain o.T_pos (P₀.2.1 - P₀.1)
  have h2 : Tendsto (fun i => orbitRho o.T (r i) ((P i).2.1 - (P i).1)) l (𝓝 0) := by
    have := (contDiffAt_orbitRho h0).continuousAt.tendsto.comp h1
    rwa [orbitRho_zero] at this
  have h3 : Tendsto (fun i => parGl o.T (r i, P i)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e : ∀ i, ‖parGl o.T (r i, P i)‖ = |orbitRho o.T (r i) ((P i).2.1 - (P i).1)| := fun i => by
      rw [parGl, orbitGluing, norm_mul, Complex.norm_real, Real.norm_eq_abs, show -2 * (Real.pi : ℂ) * Complex.I * ((P i).2.2.2 : ℂ) = ((-2 * Real.pi * (P i).2.2.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    simp only [e]
    simpa using h2.abs
  filter_upwards [h1.eventually ((isOpen_rhoDomain o.T).mem_nhds h0), h3.eventually (eventually_lt_glLength ℓ)] with i h4 h5
  exact ⟨h4, fun h6 => h5 fun h7 => h6.ne' ((orbitGluing_eq_zero_iff h4 _).1 h7)⟩

/-- **Convergence of the remainders at an interface pair in the weighted norm.**  The parameters `r_i ≥ 0` tend to `0`; for `r_i > 0` the two maps `v^x_i`, `v^y_i` are one map on a neck of length
`R_i`, for `r_i = 0` they are maps on two half-cylinders.  If the remainders converge in `H³` on all bounded parts of the two half-cylinders, and if their derivatives are at most `M e^{-μ s}` with
`μ > δ₀` up to beyond the middle of the neck, then the two maps have the coordinates `(r_i, P_i, h_i)` of our charts, and `h_i → h₀` in the weighted space `H^{3,δ₀}`. -/
theorem exists_ifaceVal_tendsto (hβ : IsCutoff β) {o : WOrbitRN N} {γ₀ : S1 → RN N} {μ : ℝ} (hμ : o.δ 0 < μ) {r : ι → ℝ} {P : ι → W4} {P₀ : W4} {vx vy : ι → ℂ → Tgt N}
    {h₀ : (WeightedOrbit.sc o) 0} {S M : ℝ} (hr0 : ∀ᶠ i in l, 0 ≤ r i) (hr : Tendsto r l (𝓝 0)) (hP : Tendsto P l (𝓝 P₀))
    (rev : ∀ᶠ i in l, 0 < r i → ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < glLength (parGl o.T (r i, P i)) →
      vx i (expPolar p) = tShift (expProfile (r i)) (vy i (expPolar (glLength (parGl o.T (r i, P i)) - p.1, glTwist (parGl o.T (r i, P i)) - p.2))))
    (tx : ∀ᶠ i in l, DecaysOn S M μ (0 < r i) (glLength (parGl o.T (r i, P i))) (lowRem γ₀ o (P i) (vx i)))
    (ty : ∀ᶠ i in l, DecaysOn S M μ (0 < r i) (glLength (parGl o.T (r i, P i))) (upRem γ₀ o (P i) (vy i)))
    (lx : ∀ ℓ : ℝ, ∃ (g : ι → (posSc N o.δ o.δ_pos.le o.δ_mono) 0) (g₀ : (posSc N o.δ o.δ_pos.le o.δ_mono) 0), Tendsto g l (𝓝 g₀) ∧
      (∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ ℓ → halfP (g i) (upP p) = lowRem γ₀ o (P i) (vx i) p) ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ ℓ → halfP g₀ (upP p) = valP h₀ (upP p))
    (ly : ∀ ℓ : ℝ, ∃ (g : ι → (negSc N o.δ o.δ_pos.le o.δ_mono) 0) (g₀ : (negSc N o.δ o.δ_pos.le o.δ_mono) 0), Tendsto g l (𝓝 g₀) ∧
      (∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ ℓ → halfN (g i) (dnP p) = upRem γ₀ o (P i) (vy i) p) ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ ℓ → halfN g₀ (dnP p) = valN h₀ (dnP p)) :
    ∃ h : ι → (WeightedOrbit.sc o) 0, Tendsto h l (𝓝 h₀) ∧ ∀ᶠ i in l, IsIfaceVal β o γ₀ (r i) (P i) (h i) (vx i) (vy i) := by
  obtain ⟨K, hK⟩ := exists_decaysOn_halfCut (N := N) hβ
  set R : ι → ℝ := fun i => glLength (parGl o.T (r i, P i)) with hR
  have hDmono : ∀ {S M M' μ : ℝ} {b : Prop} {R : ℝ} {f : ℝ × ℝ → Tgt N}, M ≤ M' → DecaysOn S M μ b R f → DecaysOn S M' μ b R f := fun hM h =>
    ⟨h.smooth, h.periodic, fun j hj p h1 h2 => (h.bound j hj p h1 h2).trans (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le)⟩
  have hlong := fun ℓ => eventually_neck (l := l) o hr hP ℓ
  have hloc : ∀ (F : ι → ℝ × ℝ → Tgt N) (ℓ : ℝ), ∀ᶠ i in l, ∀ p : ℝ × ℝ, p.1 ≤ ℓ → halfCut β (0 < r i) (R i) (F i) p = F i p := fun F ℓ => by
    filter_upwards [hlong (2 * (ℓ + 1))] with i hi p hp
    unfold halfCut
    split_ifs with h1 h2
    · have := hi.2 h1
      rw [splitCut_one hβ (by simp only [hR]; linarith), one_smul]
    · exact absurd (by have := hi.2 h1; simp only [hR]; linarith) h2
    · rfl
  obtain ⟨hx, hx1, hx2⟩ := exists_end_tendsto (h₀ := fun c => (h₀ c).1) hμ (f := fun i => halfCut β (0 < r i) (R i) (lowRem γ₀ o (P i) (vx i))) (S := S) (M := K * |M|)
    (by filter_upwards [tx, hlong (2 * S)] with i h1 h2 using hK (abs_nonneg _) (fun h => by have := h2.2 h; simp only [hR]; linarith) (hDmono (le_abs_self _) h1)) fun ℓ => by
      obtain ⟨g, g₀, h1, h2, h3⟩ := lx ℓ
      refine ⟨g, g₀, h1, ?_, h3⟩
      filter_upwards [h2, hloc (fun i => lowRem γ₀ o (P i) (vx i)) ℓ] with i h4 h5 p h6 h7
      rw [h4 p h6 h7, h5 p h7]
  obtain ⟨hy, hy1, hy2⟩ := exists_end_tendsto_neg (h₀ := fun c => (h₀ c).2) hμ (f := fun i => halfCut β (0 < r i) (R i) (upRem γ₀ o (P i) (vy i))) (S := S) (M := K * |M|)
    (by filter_upwards [ty, hlong (2 * S)] with i h1 h2 using hK (abs_nonneg _) (fun h => by have := h2.2 h; simp only [hR]; linarith) (hDmono (le_abs_self _) h1)) fun ℓ => by
      obtain ⟨g, g₀, h1, h2, h3⟩ := ly ℓ
      refine ⟨g, g₀, h1, ?_, h3⟩
      filter_upwards [h2, hloc (fun i => upRem γ₀ o (P i) (vy i)) ℓ] with i h4 h5 p h6 h7
      rw [h4 p h6 h7, h5 p h7]
  let h : ι → (WeightedOrbit.sc o) 0 := fun i c => (hx i c, hy i c)
  refine ⟨h, tendsto_pi_nhds.2 fun c => (tendsto_pi_nhds.1 hx1 c).prodMk_nhds (tendsto_pi_nhds.1 hy1 c), ?_⟩
  filter_upwards [hx2, hy2, hr0, rev, hlong 4] with i ex ey h1 h2 h3
  have exP : ∀ p : ℝ × ℝ, 0 ≤ p.1 → valP (h i) (upP p) = halfCut β (0 < r i) (R i) (lowRem γ₀ o (P i) (vx i)) p := ex
  have eyN : ∀ p : ℝ × ℝ, 0 ≤ p.1 → valN (h i) (dnP p) = halfCut β (0 < r i) (R i) (upRem γ₀ o (P i) (vy i)) p := ey
  refine ⟨fun h4 p hp => ?_, fun h4 p hp hp' => ?_, h2⟩
  · have h5 : ¬0 < r i := by rw [h4]; exact lt_irrefl _
    rw [ifX, ifY, exP p hp, eyN p hp, halfCut, halfCut, if_neg h5, if_neg h5, lowRem, upRem, add_sub_cancel, add_sub_cancel]
    exact ⟨rfl, rfl⟩
  · have h5 := h3.2 h4
    change 4 < R i at h5
    change p.1 < R i at hp'
    set q : ℝ × ℝ := (R i - p.1, glTwist (parGl o.T (r i, P i)) - p.2) with hq
    have hq0 : 0 ≤ q.1 := by simp only [hq]; linarith
    set x := p.1 - R i / 2 with hx'
    have hqx : q.1 - R i / 2 = -x := by simp only [hq, hx']; ring
    set F := lowRem γ₀ o (P i) (vx i) p with hF
    have a1 : β x • valP (h i) (upP p) = (β x * splitCut β x) • F := by
      rw [exP p hp, halfCut, if_pos h4]
      split_ifs with h6
      · rw [smul_smul]
      · rw [hβ.zero_of_ge (by simp only [hx']; linarith), zero_smul, zero_mul, zero_smul]
    have b0 : ∀ w : Tgt N, tShift (expProfile (r i)) (stdEnd (loopR γ₀) (-o.T) (-(o.k : ℤ)) (P i).2.1 ((P i).2.2.1 + o.k * (P i).2.2.2) q + w) = stdEnd (loopR γ₀) o.T o.k (P i).1 (P i).2.2.1 p + w :=
      fun w => low_of_up h4 h3.1 rfl rfl
    have a2 : β (-x) • tShift (expProfile (r i)) (ifY o γ₀ (P i) (h i) q) = β (-x) • stdEnd (loopR γ₀) o.T o.k (P i).1 (P i).2.2.1 p + (β (-x) * splitCut β (-x)) • F := by
      rw [ifY, b0, eyN q hq0, halfCut, if_pos h4, smul_add]
      congr 1
      split_ifs with h6
      · rw [hqx, smul_smul]
        rcases eq_or_lt_of_le hp with h7 | h7
        · rw [hβ.zero_of_ge (s := -x) (by simp only [hx']; linarith), zero_mul, zero_smul, zero_smul]
        · congr 1
          have h8 : vx i (expPolar p) = stdEnd (loopR γ₀) o.T o.k (P i).1 (P i).2.2.1 p + upRem γ₀ o (P i) (vy i) q := low_of_up h4 h3.1 (h2 h4 p h7 hp') (by rw [upRem, add_sub_cancel])
          rw [hF, lowRem, h8, add_sub_cancel_left]
      · rw [hβ.zero_of_ge (s := -x) (by rw [← hqx]; linarith), zero_smul, zero_mul, zero_smul]
    change vx i (expPolar p) = β x • ifX o γ₀ (P i) (h i) p + β (-x) • tShift (expProfile (r i)) (ifY o γ₀ (P i) (h i) q)
    rw [a2, ifX, smul_add, a1]
    have a3 : vx i (expPolar p) = stdEnd (loopR γ₀) o.T o.k (P i).1 (P i).2.2.1 p + F := by rw [hF, lowRem, add_sub_cancel]
    rw [a3]
    have s1 := hβ.symm x
    have s2 := splitCut_sum hβ x
    generalize stdEnd (loopR γ₀) o.T o.k (P i).1 (P i).2.2.1 p = Z
    calc Z + F = (β (-x) + β x) • Z + (β x * splitCut β x + β (-x) * splitCut β (-x)) • F := by rw [s1, s2, one_smul, one_smul]
      _ = _ := by module

end SFT
