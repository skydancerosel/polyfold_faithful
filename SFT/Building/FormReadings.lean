import SFT.Building.FormEndOps
import SFT.Building.PunctureTransition
import GWMemoir.General.LiftedFormPullback

/-!
# Families of forms on a noded surface, read in coordinates

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 11; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.6, the
readings in the proof of Proposition 3.39.

Let `u(x)`, `x` in an sc-Banach space, be an sc-smooth family of `(0,1)`-forms on the surface `S` with values in a vector space `(F, J₀)`, of class `(ℓ + m, w_m)` on level `m`.

* `EndSystem.raise`: the same points with the weights `w_{m+1}`; **`exists_toRaise`**, **`exists_ofRaise`**: the forms of class `(3 + m, w_{m+1})` on level `m` are the forms of class
  `(2 + m, w_m)` with the shifted filtration. So the two filtrations of a strong bundle are the cases `ℓ = 2` and `ℓ = 3`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

/-! ## 1. The two filtrations -/

section Raise

variable {X : NodedSurface}

/-- The points of `W` with the weights `w_{m+1}`. -/
def EndSystem.raise (W : EndSystem X) : EndSystem X where
  Γ := W.Γ
  D := W.D
  finite := W.finite
  sub := W.sub
  disj := W.disj
  w m := W.w (m + 1)
  pos x := (W.pos x).trans (W.mono x (Nat.lt_succ_self 0))
  mono x := (W.mono x).comp (fun _ _ h => Nat.succ_lt_succ h)
  lt m x := W.lt (m + 1) x

@[simp] lemma EndSystem.raise_pts (W : EndSystem X) : W.raise.pts = W.pts := rfl

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) (W : EndSystem X)

/-- The forms with values in `(F, J₀)`, of class `(ℓ + m, w_m)`. -/
abbrev EndSystem.cform (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : ScBanach := (EndSystem.EndBundle.const W J₀ hJ).sp ℓ hℓ

lemma mem_forms_raise {ℓ m : ℕ} {ξ : X.S → E2 →L[ℝ] F} :
    ξ ∈ (EndSystem.EndBundle.const W.raise J₀ hJ).forms (ℓ + 1) m ↔ ξ ∈ (EndSystem.EndBundle.const W J₀ hJ).forms ℓ (m + 1) := by
  have e : ℓ + 1 + m = ℓ + (m + 1) := by omega
  rw [EndSystem.EndBundle.mem_forms, EndSystem.EndBundle.mem_forms, e]
  exact ⟨fun h => ⟨⟨h.1.anti, h.1.zero⟩, h.2⟩, fun h => ⟨⟨h.1.anti, h.1.zero⟩, h.2⟩⟩

lemma ev_shift_toBase {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) (v : (W.cform hJ ℓ hℓ) (m + 1)) (y : X.S) :
    (EndSystem.EndBundle.const W J₀ hJ).ev hℓ 1 y ((W.cform hJ ℓ hℓ).shift.toBase m v) = (EndSystem.EndBundle.const W J₀ hJ).ev hℓ (m + 1) y v := by
  rw [← EndSystem.EndBundle.ev_base, ← EndSystem.EndBundle.ev_base (m := m + 1)]
  exact congrArg _ (ScBanach.shift_toBase _ _ _).symm

/-- **The shifted filtration as a space of forms.** -/
theorem exists_toRaise {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : ∃ T : ScOperator (W.cform hJ ℓ hℓ).shift (W.raise.cform hJ (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))),
    ∀ m (v : (W.cform hJ ℓ hℓ) (m + 1)) y, (EndSystem.EndBundle.const W.raise J₀ hJ).ev (hℓ.trans (Nat.le_succ ℓ)) m y (T m v) = (EndSystem.EndBundle.const W J₀ hJ).ev hℓ (m + 1) y v := by
  have hb := ev_shift_toBase hJ W hℓ
  obtain ⟨T, hT⟩ := (EndSystem.EndBundle.const W.raise J₀ hJ).exists_opForm (hℓ := hℓ.trans (Nat.le_succ ℓ)) (E := (W.cform hJ ℓ hℓ).shift)
    (fun y => (EndSystem.EndBundle.const W J₀ hJ).ev hℓ 1 y) fun m v => by
      rw [mem_forms_raise, funext (hb m v)]
      exact EndSystem.EndBundle.ev_mem_forms _ _
  exact ⟨T, fun m v y => (hT m v y).trans (hb m v y)⟩

/-- The inverse of `exists_toRaise`. -/
theorem exists_ofRaise {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : ∃ T : ScOperator (W.raise.cform hJ (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (W.cform hJ ℓ hℓ).shift,
    ∀ m (v : (W.raise.cform hJ (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) y, (EndSystem.EndBundle.const W J₀ hJ).ev hℓ (m + 1) y (T m v) =
      (EndSystem.EndBundle.const W.raise J₀ hJ).ev (hℓ.trans (Nat.le_succ ℓ)) m y v := by
  have key : ∀ (a b : E2 →L[ℝ] F), (∀ w i, p1wiCo F i (a w) = p1wiCo F i (b w)) → a = b := fun a b hab => by
    ext1 w
    rw [← p1wiCo_sum (a w), ← p1wiCo_sum (b w)]; simp only [hab]
  let L : E2 × Fin (Module.finrank ℝ F) → (E2 →L[ℝ] F) →L[ℝ] ℝ := fun q => p1wiCo F q.2 ∘L ContinuousLinearMap.apply ℝ F q.1
  obtain ⟨T, hT⟩ := exists_scOperator_of_functionals (E := W.raise.cform hJ (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (E' := (W.cform hJ ℓ hℓ).shift)
    (Λ := fun q : X.S × E2 × Fin (Module.finrank ℝ F) => L q.2 ∘L (EndSystem.EndBundle.const W J₀ hJ).ev hℓ 1 q.1)
    (fun v hv => EndSystem.EndBundle.ev_inj _ fun y => key _ _ fun w i => (hv (y, w, i)).trans (by simp))
    (fun q => L q.2 ∘L (EndSystem.EndBundle.const W.raise J₀ hJ).ev (hℓ.trans (Nat.le_succ ℓ)) 0 q.1) fun m v => by
      obtain ⟨w, hw⟩ := (EndSystem.EndBundle.const W J₀ hJ).exists_form (hℓ := hℓ) ((mem_forms_raise hJ W).1 (EndSystem.EndBundle.ev_mem_forms _ v))
      exact ⟨w, fun q => congrArg (L q.2) ((ev_shift_toBase hJ W hℓ m w q.1).trans ((hw q.1).trans (EndSystem.EndBundle.ev_base _ v q.1).symm))⟩
  refine ⟨T, fun m v y => ?_⟩
  rw [← ev_shift_toBase hJ W hℓ m, ← EndSystem.EndBundle.ev_base _ v, T.toBase_comm]
  exact key _ _ fun w i => hT _ (y, w, i)

end Raise

/-! ## 2. The values on `∂_s` in polar coordinates -/

section Read

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (B : W.EndBundle F) {φ φ' : OpenPartialHomeomorph X.S ℂ} {c c' : X.S} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The cut-off `b(s)` is allowed for the reading of forms in the polar coordinates of `φ`: it vanishes for `s ≤ a`, its support lies in the chart and off the points of `W`, and for large `s` it
vanishes, or it is `1`, the centre is a point of `W`, and the weights are at most those of `W`. -/
structure IsReadCut (W : EndSystem X) (φ : OpenPartialHomeomorph X.S ℂ) (c : X.S) (δ : ℕ → ℝ) (b : ℝ → ℝ) (a : ℝ) : Prop where
  hol : X.IsHolChart φ c
  smooth : ContDiff ℝ ∞ b
  zero : ∀ s ≤ a, b s = 0
  mem : ∀ p : ℝ × ℝ, a ≤ p.1 → p.1 ∈ tsupport b → expPolar p ∈ φ.target ∧ X.polar φ p ∉ W.pts
  end_ : (∃ C, ∀ s ≥ C, b s = 0) ∨ (c ∈ W.pts ∧ (∀ m, δ m ≤ W.w m c) ∧ ∃ C, ∀ s ≥ C, b s = 1)

variable {b : ℝ → ℝ} {a : ℝ}

/-- The values `b(s) ξ(∂_s)` on the cylinder. -/
def readVal (φ : OpenPartialHomeomorph X.S ℂ) (b : ℝ → ℝ) (ξ : X.S → E2 →L[ℝ] F) (p : ℝ × ℝ) : F := b p.1 • ξ (X.polar φ p) (X.ds φ (X.polar φ p))

lemma readVal_add_one (φ : OpenPartialHomeomorph X.S ℂ) (b : ℝ → ℝ) (ξ : X.S → E2 →L[ℝ] F) (s t : ℝ) : readVal φ b ξ (s, t + 1) = readVal φ b ξ (s, t) := by
  simp only [readVal, NodedSurface.polar_add_one]

include hℓ in
theorem IsReadCut.exists_H (h : IsReadCut W φ c δ b a) {ξ : X.S → E2 →L[ℝ] F} {m : ℕ} (hξ : ξ ∈ B.forms ℓ m) (L : F →L[ℝ] ℝ) :
    ∃ u : H (ℓ + m) (Neck.δ_nonneg δ h0 hmono m), evC (hℓ.trans (Nat.le_add_right ℓ m)) u = fun p => L (readVal φ b ξ p) := by
  have h2 : 2 ≤ ℓ + m := hℓ.trans (Nat.le_add_right ℓ m)
  have hz : ∀ p : ℝ × ℝ, p.1 ∉ tsupport b → SobInvAt saGL (ℓ + m) (fun p => L (readVal φ b ξ p)) p := fun p hp => by
    refine (sobInvAt_const saGL (0 : ℝ) p).congr ?_
    filter_upwards [continuous_fst.continuousAt.eventually ((isClosed_tsupport b).isOpen_compl.mem_nhds hp)] with q hq
    rw [readVal, image_eq_zero_of_notMem_tsupport hq, zero_smul, map_zero]
  refine exists_H_of_end h2 (fun s t => by rw [readVal_add_one]) (fun p => ?_) (a := a) (fun p hp => by rw [readVal, h.zero _ hp, zero_smul, map_zero]) ?_
  · by_cases hp : p.1 ∈ tsupport b
    · have ha : a ≤ p.1 := by
        by_contra hlt
        exact (notMem_tsupport_iff_eventuallyEq.2 (by
          filter_upwards [gt_mem_nhds (not_le.1 hlt)] with s hs using h.zero s hs.le)) hp
      obtain ⟨h3, h4⟩ := h.mem p ha hp
      have h5 := NodedSurface.polar_of_hloc h.hol h3 (NodedSurface.hloc_clm (EndSystem.EndBundle.forms_hloc hξ h4 h.hol (φ.map_target h3)
        (EndSystem.EndBundle.smooth_ds h.hol (φ.map_target h3))) L)
      refine (h5.smul (h := fun q : ℝ × ℝ => b q.1) (Eventually.of_forall fun q => h.smooth.contDiffAt.comp q contDiffAt_fst)).congr (Eventually.of_forall fun q => ?_)
      simp only [readVal, map_smul]; rfl
    · exact hz p hp
  · rcases h.end_ with ⟨C, hC⟩ | ⟨hc, hw, C, hC⟩
    · refine (EndSystem.p1WiEnd_zero (F := ℝ) (Neck.δ_nonneg δ h0 hmono m)).congr (s₁ := C) fun p hp => ?_
      rw [readVal, hC _ hp, zero_smul, map_zero]
    · have h3 : EndClass (ℓ + m) (W.w m c) (fun p => L (ξ (X.polar φ p) (X.ds φ (X.polar φ p)))) 0 := by
        rw [EndClass]; simpa only [sub_zero] using (EndSystem.EndBundle.forms_end hξ hc h.hol).clm L
      have h4 := h3.mono_weight (Neck.δ_nonneg δ h0 hmono m) (hw m)
      rw [EndClass] at h4
      refine P1WiEnd.congr h4 (s₁ := C) fun p hp => ?_
      rw [readVal, hC _ hp, one_smul, sub_zero]

/-- **The values on `∂_s` are sc-operators** into the functions on the cylinder. -/
theorem IsReadCut.exists_op (h : IsReadCut W φ c δ b a) (L : F →L[ℝ] ℝ) : ∃ T : ScOperator (B.sp ℓ hℓ) (Neck.Zs δ h0 hmono ℓ),
    ∀ (v : (B.sp ℓ hℓ) 0) p, evC (k := ℓ + 0) hℓ (T 0 v) p = L (readVal φ b (fun y => B.ev hℓ 0 y v) p) := by
  obtain ⟨T, hT⟩ := exists_scOperator_of_functionals (E := B.sp ℓ hℓ) (E' := Neck.Zs δ h0 hmono ℓ)
    (Λ := fun p : ℝ × ℝ => evL (k := ℓ + 0) (hd := Neck.δ_nonneg δ h0 hmono 0) hℓ p) (fun v hv => evC_injective (k := ℓ + 0) hℓ (funext fun p => (hv p).trans (map_zero (evL _ p)).symm))
    (fun p => b p.1 • (L ∘L ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ p)) ∘L B.ev hℓ 0 (X.polar φ p))) fun m v => by
      obtain ⟨u, hu⟩ := h.exists_H B hℓ (h0 := h0) (hmono := hmono) (B.ev_mem_forms v) L
      refine ⟨u, fun p => ?_⟩
      have h1 : evC (k := ℓ + 0) hℓ ((Neck.scCylOff ℓ δ h0 hmono).toBase m u) = evC (hℓ.trans (Nat.le_add_right ℓ m)) u := evC_congr_val _ _ (Neck.val_toBaseOff ℓ δ h0 hmono m u)
      refine (congrFun h1 p).trans ((congrFun hu p).trans ?_)
      simp only [readVal, map_smul, _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, B.ev_base]
  refine ⟨T, fun v p => (hT v p).trans ?_⟩
  simp only [readVal, map_smul, _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

variable {Z : ScBanach} {O : Set (Z 0)} {u : Z 0 → (B.sp ℓ hℓ) 0}

/-- **The values on `∂_s` of an sc-smooth family of forms are an sc-smooth family of functions on the cylinder.** -/
theorem IsReadCut.isScCyl (h : IsReadCut W φ c δ b a) (hO : IsScDomain Z O) (hu : IsScSmooth O u) :
    IsScCyl δ h0 hmono ℓ O fun x => readVal φ b fun y => B.ev hℓ 0 y (u x) := fun L => by
  obtain ⟨T, hT⟩ := h.exists_op B hℓ (h0 := h0) (hmono := hmono) L
  refine ⟨fun x => T 0 (u x), IsScSmooth.comp hO (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) hu (mapsTo_univ _ _), fun x _ => ?_⟩
  filter_upwards [evC_ae (k := ℓ + 0) hℓ (T 0 (u x))] with p hp
  exact hp.trans (hT _ p)

/-- The values are continuous. -/
theorem IsReadCut.continuous (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (h : IsReadCut W φ c δ b a) (v : (B.sp ℓ hℓ) 0) : Continuous (readVal φ b fun y => B.ev hℓ 0 y v) := by
  have h1 : ∀ i, Continuous fun p => p1wiCo F i (readVal φ b (fun y => B.ev hℓ 0 y v) p) := fun i => by
    obtain ⟨w, hw⟩ := h.exists_H B hℓ (h0 := h0) (hmono := hmono) (B.ev_mem_forms v) (p1wiCo F i)
    rw [← hw]; exact continuous_evC _ w
  have h2 : (readVal φ b fun y => B.ev hℓ 0 y v) = fun p => ∑ i, p1wiCo F i (readVal φ b (fun y => B.ev hℓ 0 y v) p) • Module.finBasis ℝ F i := funext fun p => (p1wiCo_sum _).symm
  rw [h2]
  exact continuous_finsetSum _ fun i _ => (h1 i).smul continuous_const

end Read

/-! ## 3. The values in a holomorphic coordinate -/

section Coordinate

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {k : ℕ} {Z : ScBanach} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **An sc-smooth family of class `k` on the cylinder is sc-smooth of class `k` near every `z₀ ≠ 0`** in the coordinate `z = e^{-2π(s + it)}`. -/
theorem scFormAt_of_isScCyl {F : Z 0 → ℝ × ℝ → V} {O : Set (Z 0)} (hO : IsOpen O) (hF : IsScCyl δ h0 hmono k O F)
    (pF : ∀ x ∈ O, ∀ s t, F x (s, t + 1) = F x (s, t)) {x₀ : Z 0} (hx₀ : x₀ ∈ O) {v : Z 0 → ℂ → V} {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (hv : ∀ᶠ y : Z 0 × ℂ in 𝓝 (x₀, z₀), ∀ p, expPolar p = y.2 → v y.1 y.2 = F y.1 p) : ScFormAt k δ h0 hmono v x₀ z₀ := by
  obtain ⟨p₀, hp₀⟩ := General.exists_expPolar hz₀
  have hd := isScDomain_open (X := Z) hO
  let g : ℂ → ℝ × ℝ := fun z => (p₀.1, 1 / 2) + polL (Complex.log (z / z₀))
  have hsl : ∀ᶠ z in 𝓝 z₀, z / z₀ ∈ Complex.slitPlane :=
    (continuousAt_id.div_const z₀).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [hz₀, Complex.one_mem_slitPlane]))
  have hg : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ g z := hsl.mono fun z hz => contDiffAt_const.add (polL.contDiff.contDiffAt.comp z
    (((Complex.contDiffAt_log hz).restrict_scalars ℝ).comp z (contDiffAt_id.div_const _)))
  have ge : ∀ {z}, z / z₀ ∈ Complex.slitPlane → expPolar (g z + (0, p₀.2 - 1 / 2)) = z := fun {z} hz => by
    have e : g z + (0, p₀.2 - 1 / 2) = p₀ + polL (Complex.log (z / z₀)) :=
      Prod.ext (by simp only [g, Prod.fst_add]; ring) (by simp only [g, Prod.snd_add]; ring)
    rw [e, expPolar_add_polL, Complex.exp_log (Complex.slitPlane_ne_zero hz), hp₀, mul_div_cancel₀ _ hz₀]
  have hinj : Function.Injective (fderiv ℝ g z₀) := by
    have h1 := hg.self_of_nhds.differentiableAt (by simp)
    have h2 : (fun z => expPolar (g z + (0, p₀.2 - 1 / 2))) =ᶠ[𝓝 z₀] id := hsl.mono fun z hz => ge hz
    have h3 : DifferentiableAt ℝ (fun p : ℝ × ℝ => expPolar (p + (0, p₀.2 - 1 / 2))) (g z₀) :=
      ((contDiff_expPolar.comp (contDiff_id.add contDiff_const)).differentiable (by simp)) _
    have h4 := (h3.hasFDerivAt.comp z₀ h1.hasFDerivAt).unique (h2.hasFDerivAt_iff.2 (hasFDerivAt_id z₀))
    exact Function.LeftInverse.injective (g := fderiv ℝ (fun p : ℝ × ℝ => expPolar (p + (0, p₀.2 - 1 / 2))) (g z₀)) fun v =>
      congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h4
  have hgz : g z₀ = (p₀.1, 1 / 2) := by simp only [g]; rw [div_self hz₀, Complex.log_one, map_zero, add_zero]
  have key := (hF.rotate hd pF (p₀.2 - 1 / 2)).scFormAt hO (P := ℝ) (θ := fun _ => 0)
    (isScSmooth_const_val hd (0 : ℝ)) hx₀ (g := fun w => g w.2) (z₀ := z₀) ((continuous_snd.tendsto ((0 : ℝ), z₀)).eventually hg |>.mono fun w hw =>
      ContDiffAt.comp (g := g) (f := Prod.snd) w hw contDiffAt_snd) (by rw [hgz]; exact ⟨mem_univ _, by norm_num, by norm_num⟩) hinj
  refine key.congr ?_
  filter_upwards [hv, (continuous_snd.tendsto (x₀, z₀)).eventually hsl] with y h1 h2
  rw [h1 _ (ge h2)]
  exact congrArg (F y.1) (Prod.ext (add_zero _).symm rfl)

end Coordinate

section Forms

variable {X : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F}
  {φ φ' : OpenPartialHomeomorph X.S ℂ} {c c' y : X.S}

/-- The multiplication by `q ∈ ℂ` for the complex structure `-J₀`: the values of anti-linear forms on complex multiples. -/
def conjMul (J₀ : F →L[ℝ] F) : ℂ →L[ℝ] F →L[ℝ] F := Complex.reCLM.smulRight (ContinuousLinearMap.id ℝ F) - Complex.imCLM.smulRight J₀

lemma conjMul_apply (q : ℂ) (v : F) : conjMul J₀ q v = q.re • v - q.im • J₀ v := rfl

/-- The value on `v` of an anti-linear form from the value on `∂_x`. -/
lemma form_apply {η : E2 →L[ℝ] F} (h : ∀ v, η (X.j.J y v) = -J₀ (η v)) (hφ : X.IsHolChart φ c) (hy : y ∈ φ.source) (v : E2) :
    η v = conjMul J₀ (X.dφ φ y v) (η (X.vec φ y 1)) := by
  have h1 := EndSystem.EndBundle.anti_mul (K := J₀) h hφ hy (X.dφ φ y v) 1
  rw [mul_one, hφ.vec_dφ hy] at h1
  exact h1

/-- The change of the coordinate. -/
def factor (X : NodedSurface) (φ φ' : OpenPartialHomeomorph X.S ℂ) (z : ℂ) : ℂ := X.dφ φ (φ'.symm z) (X.vec φ' (φ'.symm z) 1)

lemma contDiffAt_factor (hφ : X.IsHolChart φ c) (hφ' : X.IsHolChart φ' c') {z : ℂ} (hz : z ∈ φ'.target) (hz' : φ'.symm z ∈ φ.source) :
    ContDiffAt ℝ ∞ (factor X φ φ') z := by
  have h1 := hφ.smooth_factor hφ' hz' (φ'.map_target hz) (c' := fun _ => 1) contMDiffAt_const
  exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp z h1 (hφ'.smooth_symm z hz))

lemma injective_change (hφ : X.IsHolChart φ c) (hφ' : X.IsHolChart φ' c') {z : ℂ} (hz : z ∈ φ'.target) (hz' : φ'.symm z ∈ φ.source) :
    Injective (fderiv ℝ (fun z => φ (φ'.symm z)) z) := by
  have h1 := hφ.dφ_vec_change hφ' hz' (φ'.map_target hz)
  rw [φ'.right_inv hz] at h1
  rw [h1.fderiv]
  intro a b hab
  have h2 : X.vec φ (φ'.symm z) (X.dφ φ (φ'.symm z) (X.vec φ' (φ'.symm z) a)) = X.vec φ (φ'.symm z) (X.dφ φ (φ'.symm z) (X.vec φ' (φ'.symm z) b)) := congrArg _ hab
  rw [hφ.vec_dφ hz', hφ.vec_dφ hz'] at h2
  have h3 := congrArg (X.dφ φ' (φ'.symm z)) h2
  rwa [hφ'.dφ_vec (φ'.map_target hz), hφ'.dφ_vec (φ'.map_target hz)] at h3

/-- **The reading of a form in a coordinate**: the value on `∂_x`. -/
def read (X : NodedSurface) (φ : OpenPartialHomeomorph X.S ℂ) (η : X.S → E2 →L[ℝ] F) (z : ℂ) : F := η (φ.symm z) (X.vec φ (φ.symm z) 1)

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {k : ℕ} {Z : ScBanach} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Multiplication of a family by a smooth function of the parameters and the point. -/
theorem scFormAt_mulP {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : Z 0 → ℂ → F} {x₀ : Z 0} {z₀ : ℂ} (hf : ScFormAt k δ h0 hmono f x₀ z₀) (hk2 : 2 ≤ k) (hk3 : k ≤ 3)
    {N : Set (Z 0)} (hN : IsOpen N) (hx₀ : x₀ ∈ N) {θ : Z 0 → P} (hθ : IsScSmooth (F := ScBanach.const P) N θ) {Φ : P × ℂ → F →L[ℝ] F'}
    (hΦ : ∀ᶠ y in 𝓝 (θ x₀, z₀), ContDiffAt ℝ ∞ Φ y) : ScFormAt k δ h0 hmono (fun x z => Φ (θ x, z) (f x z)) x₀ z₀ := by
  have hB : ScAt δ h0 hmono (fun (_ : Z 0) (_ : ℂ) => (0 : ℝ)) x₀ z₀ := scAt_const hN hx₀ hθ (Φ := fun _ => (0 : ℝ)) (Eventually.of_forall fun _ => contDiffAt_const)
  refine hf.mulSmooth hk2 hk3 hB hN hx₀ hθ (Φ := fun v : (P × ℂ) × ℝ => Φ v.1) ?_
  exact ((continuous_fst.tendsto ((θ x₀, z₀), (0 : ℝ))).eventually hΦ).mono fun v hv => ContDiffAt.comp (g := Φ) (f := Prod.fst) v hv contDiffAt_fst

/-- **The change of the coordinate for families of anti-linear forms.** -/
theorem scFormAt_change (hk2 : 2 ≤ k) (hk3 : k ≤ 3) {Ξ : Z 0 → X.S → E2 →L[ℝ] F} {x₀ : Z 0} (hφ : X.IsHolChart φ c) (hφ' : X.IsHolChart φ' c') {z : ℂ} (hz : z ∈ φ'.target)
    (hz' : φ'.symm z ∈ φ.source) (h : ScFormAt k δ h0 hmono (fun x => read X φ (Ξ x)) x₀ (φ (φ'.symm z)))
    (ha : ∀ᶠ q : Z 0 × X.S in 𝓝 (x₀, φ'.symm z), ∀ v, Ξ q.1 q.2 (X.j.J q.2 v) = -J₀ (Ξ q.1 q.2 v)) : ScFormAt k δ h0 hmono (fun x => read X φ' (Ξ x)) x₀ z := by
  have hU := isOpen_univ (X := Z 0)
  have hθ : IsScSmooth (F := ScBanach.const ℝ) (univ : Set (Z 0)) fun _ => (0 : ℝ) := isScSmooth_const_val (isScDomain_open hU) _
  have t : Tendsto φ'.symm (𝓝 z) (𝓝 (φ'.symm z)) := φ'.continuousAt_symm hz
  have hs : ∀ᶠ w in 𝓝 z, w ∈ φ'.target ∧ φ'.symm w ∈ φ.source := Filter.Eventually.and (φ'.open_target.mem_nhds hz) (t.eventually (φ.open_source.mem_nhds hz'))
  have hcd : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (fun z => φ (φ'.symm z)) w := hs.mono fun w hw => by
    have := hφ.contDiffAt_change hφ' hw.2 (φ'.map_target hw.1)
    rwa [φ'.right_inv hw.1] at this
  have t2 : Tendsto (fun w : ℝ × ℂ => w.2) (𝓝 (0, z)) (𝓝 z) := continuousAt_snd
  have h1 := h.comp hU (mem_univ x₀) hθ (G := fun w => φ (φ'.symm w.2)) (z₀ := z) ((t2.eventually hcd).mono fun w hw =>
    ContDiffAt.comp (g := fun z => φ (φ'.symm z)) (f := Prod.snd) w hw contDiffAt_snd) rfl (injective_change hφ hφ' hz hz')
  have h2 := scFormAt_mulP h1 hk2 hk3 hU (mem_univ x₀) hθ (Φ := fun w => conjMul J₀ (factor X φ φ' w.2)) ((t2.eventually hs).mono fun w hw =>
    (conjMul J₀).contDiff.contDiffAt.comp w (ContDiffAt.comp (g := factor X φ φ') (f := Prod.snd) w (contDiffAt_factor hφ hφ' hw.1 hw.2) contDiffAt_snd))
  refine h2.congr ?_
  have t3 : Tendsto (fun q : Z 0 × ℂ => (q.1, φ'.symm q.2)) (𝓝 (x₀, z)) (𝓝 (x₀, φ'.symm z)) := (continuousAt_fst).prodMk_nhds (t.comp continuousAt_snd)
  filter_upwards [t3.eventually ha, (continuousAt_snd (p := (x₀, z))).eventually hs] with q h3 h4
  simp only [read, φ.left_inv h4.2]
  exact (form_apply h3 hφ h4.2 _).symm

/-- **An sc-smooth family of forms is sc-smooth in every holomorphic coordinate**, off the points of `W`. -/
theorem scFormAt_ev {W : EndSystem X} (hJ : ∀ v, J₀ (J₀ v) = -v) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓ3 : ℓ ≤ 3) {O : Set (Z 0)} (hO : IsOpen O) {x₀ : Z 0} (hx₀ : x₀ ∈ O) {u : Z 0 → (W.cform hJ ℓ hℓ) 0} (hu : IsScSmooth O u)
    (hφ : X.IsHolChart φ c) {z : ℂ} (hz : z ∈ φ.target) (hzW : φ.symm z ∉ W.pts) :
    ScFormAt ℓ δ h0 hmono (fun x => read X φ fun y => (EndSystem.EndBundle.const W J₀ hJ).ev hℓ 0 y (u x)) x₀ z := by
  have hd := isScDomain_open (X := Z) hO
  set y₀ := φ.symm z with hy₀
  obtain ⟨ψ, x₁, hψ, ht, hs, hys, hyv⟩ := NodedSurface.exists_shifted_chart y₀ (EndSystem.eventually_notMem hzW)
  set z₀ : ℂ := ψ y₀ with hz₀
  have hn₀ : ‖z₀‖ = Real.exp (-3 * Real.pi) := by rw [hyv, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hpi := Real.pi_pos
  have hne : z₀ ≠ 0 := norm_pos_iff.1 (by rw [hn₀]; exact Real.exp_pos _)
  -- the cut-off
  let b : ℝ → ℝ := fun s => Real.smoothTransition s * Real.smoothTransition (3 - s)
  have hb1 : ∀ s, 1 ≤ s → s ≤ 2 → b s = 1 := fun s h1 h2 => by
    simp only [b]; rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  have hread : IsReadCut W ψ x₁ δ b 0 := by
    refine ⟨hψ, Real.smoothTransition.contDiff.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)), fun s h1 => ?_, fun p hp _ => ?_, Or.inl ⟨3, fun s h1 => ?_⟩⟩
    · simp only [b]; rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]
    · have h1 : expPolar p ∈ ψ.target := ht (mem_closedBall_zero_iff.2 (by rw [GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith)))
      exact ⟨h1, hs (ψ.map_target h1)⟩
    · simp only [b]; rw [Real.smoothTransition.zero_of_nonpos (x := 3 - s) (by linarith), mul_zero]
  have hC := hread.isScCyl (EndSystem.EndBundle.const W J₀ hJ) hℓ (h0 := h0) (hmono := hmono) hd hu
  have hz₀t : z₀ ∈ ψ.target := ψ.map_source hys
  have hnear : ∀ᶠ w in 𝓝 z₀, w ∈ ψ.target ∧ w ≠ 0 ∧ Real.exp (-2 * Real.pi * 2) < ‖w‖ ∧ ‖w‖ < Real.exp (-2 * Real.pi * 1) := by
    have h1 : ∀ᶠ w in 𝓝 z₀, Real.exp (-2 * Real.pi * 2) < ‖w‖ := continuous_norm.continuousAt.eventually (lt_mem_nhds (by change _ < ‖z₀‖; rw [hn₀]; exact Real.exp_lt_exp.2 (by nlinarith)))
    have h2 : ∀ᶠ w in 𝓝 z₀, ‖w‖ < Real.exp (-2 * Real.pi * 1) := continuous_norm.continuousAt.eventually (gt_mem_nhds (by change ‖z₀‖ < _; rw [hn₀]; exact Real.exp_lt_exp.2 (by nlinarith)))
    filter_upwards [ψ.open_target.mem_nhds hz₀t, isOpen_ne.mem_nhds hne, h1, h2] with w a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩
  -- the values on `∂_s` in the coordinate `ψ`
  have h1 : ScFormAt ℓ δ h0 hmono (fun x w => (EndSystem.EndBundle.const W J₀ hJ).ev hℓ 0 (ψ.symm w) (u x) (X.ds ψ (ψ.symm w))) x₀ z₀ := by
    refine scFormAt_of_isScCyl hO hC (fun x _ s t => readVal_add_one _ _ _ _ _) hx₀ hne ?_
    filter_upwards [(continuousAt_snd (p := (x₀, z₀))).eventually hnear] with q hq p hp
    have h2 := hq.2.2
    rw [← hp, GWMemoir.norm_expPolar] at h2
    have h3 := Real.exp_lt_exp.1 h2.1
    have h4 := Real.exp_lt_exp.1 h2.2
    rw [readVal, hb1 p.1 (by nlinarith) (by nlinarith), one_smul, ← hp]; rfl
  have hU := isOpen_univ (X := Z 0)
  have hθ : IsScSmooth (F := ScBanach.const ℝ) (univ : Set (Z 0)) fun _ => (0 : ℝ) := isScSmooth_const_val (isScDomain_open hU) _
  have hform : ∀ x, (EndSystem.EndBundle.const W J₀ hJ).IsForm fun y => (EndSystem.EndBundle.const W J₀ hJ).ev hℓ 0 y (u x) := fun x => (EndSystem.EndBundle.ev_mem_forms _ (u x)).1
  have h2 : ScFormAt ℓ δ h0 hmono (fun x => read X ψ fun y => (EndSystem.EndBundle.const W J₀ hJ).ev hℓ 0 y (u x)) x₀ z₀ := by
    have h3 := scFormAt_mulP h1 hℓ hℓ3 hU (mem_univ x₀) hθ (Φ := fun w => conjMul J₀ (-2 * Real.pi * w.2)⁻¹) (((continuousAt_snd (p := ((0 : ℝ), z₀))).eventually hnear).mono fun w hw =>
      (conjMul J₀).contDiff.contDiffAt.comp w (((contDiffAt_inv ℝ (mul_ne_zero (by simp [Real.pi_ne_zero]) hw.2.1)).comp w (contDiffAt_const.mul contDiffAt_snd))))
    refine h3.congr ?_
    filter_upwards [(continuousAt_snd (p := (x₀, z₀))).eventually hnear] with q hq
    have hq0 : (-2 * Real.pi * q.2 : ℂ) ≠ 0 := mul_ne_zero (by simp [Real.pi_ne_zero]) hq.2.1
    have h4 := EndSystem.EndBundle.anti_mul (K := J₀) ((hform q.1).anti (ψ.symm q.2) (hs (ψ.map_target hq.1))) hψ (ψ.map_target hq.1) (-2 * Real.pi * q.2)⁻¹ (-2 * Real.pi * q.2)
    rw [inv_mul_cancel₀ hq0] at h4
    simp only [read, h4, NodedSurface.ds, ψ.right_inv hq.1]; rfl
  refine scFormAt_change (J₀ := J₀) hℓ hℓ3 hψ hφ hz (hy₀ ▸ hys) (by rw [← hy₀]; exact h2) ?_
  filter_upwards [(continuousAt_snd (p := (x₀, φ.symm z))).eventually (EndSystem.eventually_notMem hzW)] with q hq
  exact (hform q.1).anti q.2 hq

end Forms

end SFT
