import SFT.Filler.SectionLinks

/-!
# The change of the fibre: linear algebra

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 11.2; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6.

`P(q)`, `K(q)` are the extensions of the projection onto `T(ℝ × Q)` and of `J̃ P`. For a point `w` near `u` a map `T_u → T_w` is given by `½ (P_w P_u - K_w K_u)`, which is complex linear, and by the maps
`Dκ_j(w)⁻¹ Dκ_j(u)` of finitely many charts, which are only real linear. The numbers `χ_j` interpolate between these maps.

* `exists_inverse_near`: a smooth family of linear maps which is the identity on a bounded set has a smooth inverse near the set.
* `linP`, `antP`: the complex linear and the anti-linear part of a real linear map on `U ⊗ ℂ`; `linP_add_antP`.
* `fibM P K M (w, u, χ)`: the interpolated map, with the projections; `fibM_diag`, `fibM_comm`, `fibM_K`.
* **`exists_fibreMaps`**: smooth families `B(w, u, χ)`, `A(w, u, χ)` of real linear maps on `U ⊗ ℂ`, inverse to each other on the vectors `(P z, -K z)` at `u` and at `w`, and complex linear on them if `χ = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped ContDiff
open GWMemoir Polyfold

noncomputable section

namespace SFT.Filler

/-! ## 1. Inverses -/

section Inverse

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

/-- **A smooth inverse near a bounded set** on which the family is the identity. -/
theorem exists_inverse_near {G : V → U →L[ℝ] U} (hG : ContDiff ℝ ∞ G) {S : Set V} (hS : Bornology.IsBounded S) (h1 : ∀ x ∈ S, G x = 1) :
    ∃ (T : V → U →L[ℝ] U) (ε : ℝ), 0 < ε ∧ ContDiff ℝ ∞ T ∧ ∀ x ∈ S, ∀ x', dist x' x < ε → T x' * G x' = 1 ∧ G x' * T x' = 1 := by
  have hcomp : CompleteSpace U := FiniteDimensional.complete ℝ U
  let O : Set V := G ⁻¹' {A | IsUnit A}
  have hO : IsOpen O := Units.isOpen.preimage hG.continuous
  have hK : IsCompact (closure S) := hS.isCompact_closure
  have hKO : closure S ⊆ O := fun x hx => by
    have h2 : G x = 1 := closure_minimal (t := {x | G x = 1}) h1 (isClosed_eq hG.continuous continuous_const) hx
    change IsUnit (G x)
    rw [h2]; exact isUnit_one
  obtain ⟨χ, O₁, b1, b2, b3, b4, b5, b6, -⟩ := exists_contDiff_cutoff hK.isClosed hO hKO
  obtain ⟨ε, hε, h3⟩ := hK.exists_thickening_subset_open b2 b3
  have c1 : ContDiffOn ℝ ∞ (fun x => Ring.inverse (G x)) O := fun x hx => by
    obtain ⟨u, hu⟩ : IsUnit (G x) := hx
    have := (contDiffAt_ringInverse (n := ∞) ℝ u)
    rw [hu] at this
    exact (this.comp x hG.contDiffAt).contDiffWithinAt
  refine ⟨fun x => χ x • Ring.inverse (G x), ε, hε, contDiff_cutoff_smul b1 hO b6 c1, fun x hx x' h => ?_⟩
  have h4 : x' ∈ O₁ := h3 (mem_thickening_iff.2 ⟨x, subset_closure hx, h⟩)
  have h5 : IsUnit (G x') := b4 h4
  simp only [b5 _ h4, one_smul]
  exact ⟨Ring.inverse_mul_cancel _ h5, Ring.mul_inverse_cancel _ h5⟩

end Inverse

/-! ## 2. The complex linear and the anti-linear part -/

section Parts

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (V) in
/-- The conjugation of `(ℝ × V) ⊗ ℂ`. -/
def conjC : Cx V ≃L[ℝ] Cx V := (ContinuousLinearEquiv.refl ℝ (ℝ × V)).prodCongr (ContinuousLinearEquiv.neg ℝ)

@[simp] lemma conjC_apply (x : Cx V) : conjC V x = (x.1, -x.2) := rfl

lemma conjC_conjC (x : Cx V) : conjC V (conjC V x) = x := by simp

lemma conjC_mulI (x : Cx V) : conjC V (mulI V x) = -mulI V (conjC V x) := by simp [mulI_apply]

/-- The complex linear part `½ (S - i S i)`. -/
def linP (S : Cx V →L[ℝ] Cx V) : Cx V →L[ℝ] Cx V := (1 / 2 : ℝ) • (S - (mulI V).comp (S.comp (mulI V)))

/-- The anti-linear part `½ (S + i S i)`, composed with the conjugation, so that it is complex linear. -/
def antP (S : Cx V →L[ℝ] Cx V) : Cx V →L[ℝ] Cx V := ((1 / 2 : ℝ) • (S + (mulI V).comp (S.comp (mulI V)))).comp (conjC V : Cx V →L[ℝ] Cx V)

lemma linP_apply (S : Cx V →L[ℝ] Cx V) (x : Cx V) : linP S x = (1 / 2 : ℝ) • (S x - mulI V (S (mulI V x))) := rfl

lemma antP_apply (S : Cx V →L[ℝ] Cx V) (x : Cx V) : antP S x = (1 / 2 : ℝ) • (S (conjC V x) + mulI V (S (mulI V (conjC V x)))) := rfl

lemma linP_mulI (S : Cx V →L[ℝ] Cx V) (x : Cx V) : linP S (mulI V x) = mulI V (linP S x) := by
  rw [linP_apply, linP_apply, map_smul, map_sub, mulI_mulI, mulI_mulI, map_neg, map_neg]
  congr 1; abel

lemma antP_mulI (S : Cx V →L[ℝ] Cx V) (x : Cx V) : antP S (mulI V x) = mulI V (antP S x) := by
  have h1 : mulI V (-mulI V (conjC V x)) = conjC V x := by rw [map_neg, mulI_mulI, neg_neg]
  rw [antP_apply, antP_apply, conjC_mulI, h1, map_smul, map_add, map_neg, mulI_mulI, add_comm]

/-- **`S = linP S + antP S ∘ conj`.** -/
theorem linP_add_antP (S : Cx V →L[ℝ] Cx V) (x : Cx V) : linP S x + antP S (conjC V x) = S x := by
  rw [linP_apply, antP_apply, conjC_conjC, ← smul_add, sub_add_add_cancel, ← two_smul ℝ, smul_smul]; norm_num

lemma antP_eq_zero {S : Cx V →L[ℝ] Cx V} {x : Cx V} (h : S (mulI V x) = mulI V (S x)) : antP S (conjC V x) = 0 := by
  rw [antP_apply, conjC_conjC, h, mulI_mulI, add_neg_cancel, smul_zero]

lemma linP_eq {S : Cx V →L[ℝ] Cx V} {x : Cx V} (h : S (mulI V x) = mulI V (S x)) : linP S x = S x := by
  have := linP_add_antP S x
  rwa [antP_eq_zero h, add_zero] at this

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : Z → Cx V →L[ℝ] Cx V}

lemma contDiff_linP (h : ContDiff ℝ ∞ S) : ContDiff ℝ ∞ fun z => linP (S z) :=
  (h.sub (contDiff_const.clm_comp (h.clm_comp contDiff_const))).const_smul _

lemma contDiff_antP (h : ContDiff ℝ ∞ S) : ContDiff ℝ ∞ fun z => antP (S z) :=
  ((h.add (contDiff_const.clm_comp (h.clm_comp contDiff_const))).const_smul (1 / 2 : ℝ)).clm_comp contDiff_const

end Parts

/-! ## 3. The interpolated maps -/

section Fibre

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type} [Fintype ι]
  (P K : V → (ℝ × V) →L[ℝ] (ℝ × V)) (M : ι → V → V → (ℝ × V) →L[ℝ] (ℝ × V))

/-- **The map from the fibre at `u` to the fibre at `w`**: the interpolation, on the image of `P(u)`, and the identity on the complements. -/
def fibM (x : V × V × (ι → ℝ)) : (ℝ × V) →L[ℝ] (ℝ × V) :=
  P x.1 * ((1 - ∑ j, x.2.2 j) • ((1 / 2 : ℝ) • (P x.1 * P x.2.1 - K x.1 * K x.2.1)) + ∑ j, x.2.2 j • M j x.1 x.2.1) * P x.2.1 + (1 - P x.1) * (1 - P x.2.1)

/-- The laws of the projection and of the complex structure at a point. -/
structure FibLaw (q : V) : Prop where
  PP : P q * P q = P q
  KK : K q * K q = -P q
  PK : P q * K q = K q
  KP : K q * P q = K q

variable {P K M}

lemma contDiff_fibM (hP : ContDiff ℝ ∞ P) (hK : ContDiff ℝ ∞ K) (hM : ∀ j, ContDiff ℝ ∞ fun x : V × V => M j x.1 x.2) : ContDiff ℝ ∞ (fibM P K M) := by
  have a1 : ContDiff ℝ ∞ fun x : V × V × (ι → ℝ) => P x.1 := hP.comp contDiff_fst
  have a2 : ContDiff ℝ ∞ fun x : V × V × (ι → ℝ) => P x.2.1 := hP.comp contDiff_snd.fst
  have b1 : ContDiff ℝ ∞ fun x : V × V × (ι → ℝ) => K x.1 := hK.comp contDiff_fst
  have b2 : ContDiff ℝ ∞ fun x : V × V × (ι → ℝ) => K x.2.1 := hK.comp contDiff_snd.fst
  have c1 : ∀ j, ContDiff ℝ ∞ fun x : V × V × (ι → ℝ) => x.2.2 j := fun j => (contDiff_apply ℝ ℝ j).comp contDiff_snd.snd
  have d1 : ∀ j, ContDiff ℝ ∞ fun x : V × V × (ι → ℝ) => M j x.1 x.2.1 := fun j => (hM j).comp (contDiff_fst.prodMk contDiff_snd.fst)
  refine ContDiff.add (ContDiff.clm_comp (ContDiff.clm_comp a1 (ContDiff.add (ContDiff.smul (contDiff_const.sub (ContDiff.sum fun j _ => c1 j)) ?_) (ContDiff.sum fun j _ => (c1 j).smul (d1 j)))) a2)
    ((contDiff_const.sub a1).clm_comp (contDiff_const.sub a2))
  exact ((a1.clm_comp a2).sub (b1.clm_comp b2)).const_smul _

/-- At `w = u` it is the identity, if the maps `M_j` which are used are the identity on the image of `P(u)`. -/
theorem fibM_diag {u : V} (hu : FibLaw P K u) {χ : ι → ℝ} (h : ∀ j, χ j ≠ 0 → M j u u * P u = P u) : fibM P K M (u, u, χ) = 1 := by
  have h1 : (∑ j, χ j • M j u u) * P u = (∑ j, χ j) • P u := by
    rw [Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : χ j = 0
    · rw [hj, zero_smul, zero_smul, zero_mul]
    · rw [smul_mul_assoc, h j hj]
  have h2 : (1 / 2 : ℝ) • (P u * P u - K u * K u) = P u := by rw [hu.PP, hu.KK, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
  change P u * ((1 - ∑ j, χ j) • ((1 / 2 : ℝ) • (P u * P u - K u * K u)) + ∑ j, χ j • M j u u) * P u + (1 - P u) * (1 - P u) = 1
  rw [h2, mul_assoc, add_mul, h1, smul_mul_assoc, hu.PP, ← add_smul, sub_add_cancel, one_smul, hu.PP, sub_mul, mul_sub, mul_sub, hu.PP]
  simp

variable {w u : V} (hw : FibLaw P K w) (hu : FibLaw P K u)
include hw hu

/-- It respects the projections. -/
theorem fibM_comm (χ : ι → ℝ) : P w * fibM P K M (w, u, χ) = fibM P K M (w, u, χ) * P u := by
  unfold fibM
  generalize (1 - ∑ j, χ j) • ((1 / 2 : ℝ) • (P w * P u - K w * K u)) + ∑ j, χ j • M j w u = L
  have e1 : P w * (P w * L * P u) = P w * L * P u := by rw [← mul_assoc, ← mul_assoc, hw.PP]
  have e2 : P w * L * P u * P u = P w * L * P u := by rw [mul_assoc, hu.PP]
  have e3 : P w * ((1 - P w) * (1 - P u)) = 0 := by rw [← mul_assoc, show P w * (1 - P w) = 0 by rw [mul_sub, mul_one, hw.PP, sub_self], zero_mul]
  have e4 : (1 - P w) * (1 - P u) * P u = 0 := by rw [mul_assoc, show (1 - P u) * P u = 0 by rw [sub_mul, one_mul, hu.PP, sub_self], mul_zero]
  change P w * (P w * L * P u + (1 - P w) * (1 - P u)) = (P w * L * P u + (1 - P w) * (1 - P u)) * P u
  rw [mul_add, add_mul, e1, e2, e3, e4]

/-- For `χ = 0` it is complex linear. -/
theorem fibM_K : K w * fibM P K M (w, u, 0) = fibM P K M (w, u, 0) * K u := by
  have e0 : fibM P K M (w, u, 0) = P w * ((1 / 2 : ℝ) • (P w * P u - K w * K u)) * P u + (1 - P w) * (1 - P u) := by simp [fibM]
  rw [e0]
  have e3 : K w * ((1 - P w) * (1 - P u)) = 0 := by rw [← mul_assoc, show K w * (1 - P w) = 0 by rw [mul_sub, mul_one, hw.KP, sub_self], zero_mul]
  have e4 : (1 - P w) * (1 - P u) * K u = 0 := by rw [mul_assoc, show (1 - P u) * K u = 0 by rw [sub_mul, one_mul, hu.PK, sub_self], mul_zero]
  rw [mul_add, add_mul, e3, e4, add_zero, add_zero, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
  congr 1
  have f1 : K w * (P w * (P w * P u - K w * K u) * P u) = K w * P u + P w * K u := by
    calc _ = (K w * P w) * (P w * (P u * P u) - K w * (K u * P u)) := by noncomm_ring
      _ = K w * P u - (K w * K w) * K u := by rw [hu.PP, hu.KP, hw.KP, mul_sub, ← mul_assoc, ← mul_assoc, hw.KP]
      _ = _ := by rw [hw.KK]; noncomm_ring
  have f2 : P w * (P w * P u - K w * K u) * P u * K u = K w * P u + P w * K u := by
    calc _ = (P w * P w) * (P u * (P u * K u)) - (P w * K w) * (K u * (P u * K u)) := by noncomm_ring
      _ = _ := by rw [hu.PK, hu.PK, hw.PP, hw.PK, hu.KK]; noncomm_ring
  rw [f1, f2]

end Fibre

/-! ## 4. The maps on `(ℝ × V) ⊗ ℂ` -/

section Maps

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type} [Fintype ι]
  {P K : V → (ℝ × V) →L[ℝ] (ℝ × V)} {M : ι → V → V → (ℝ × V) →L[ℝ] (ℝ × V)}

variable (P K) in
/-- `z ↦ (P z, -K z)`: the vector `P z` as an element of the fibre in `(ℝ × V) ⊗ ℂ`. -/
def upC (q : V) : (ℝ × V) →L[ℝ] Cx V := (P q).prod (-K q)

@[simp] lemma upC_apply (q : V) (z : ℝ × V) : upC P K q z = (P q z, -K q z) := rfl

lemma FibLaw.mulI_upC {q : V} (h : FibLaw P K q) (z : ℝ × V) : mulI V (upC P K q z) = upC P K q (K q z) := by
  have h1 : P q (K q z) = K q z := congrArg (fun L : (ℝ × V) →L[ℝ] (ℝ × V) => L z) h.PK
  have h2 : K q (K q z) = -P q z := congrArg (fun L : (ℝ × V) →L[ℝ] (ℝ × V) => L z) h.KK
  rw [mulI_apply, upC_apply, upC_apply, h1, h2, neg_neg, neg_neg]

lemma FibLaw.upC_P {q : V} (h : FibLaw P K q) (z : ℝ × V) : upC P K q (P q z) = upC P K q z := by
  have h1 : P q (P q z) = P q z := congrArg (fun L : (ℝ × V) →L[ℝ] (ℝ × V) => L z) h.PP
  have h2 : K q (P q z) = K q z := congrArg (fun L : (ℝ × V) →L[ℝ] (ℝ × V) => L z) h.KP
  rw [upC_apply, upC_apply, h1, h2]

/-- **The fibre maps.** Let `S` be a bounded set of triples `(u, u, χ)`, `u` in a set `Ω` on which the laws hold, where the maps `M_j` with `χ_j ≠ 0` are the identity on the image of `P(u)`. There are smooth families `B`, `A`
of real linear maps of `(ℝ × V) ⊗ ℂ` and `ε > 0`, such that for `w ∈ Ω` with `|w - u| < ε`:
`B` maps `(P z, -K z)` at `u` to the same kind of vector for `G z` at `w`, `G` the interpolated map, and `A` is the inverse; for `χ = 0` both are complex linear on these vectors. -/
theorem exists_fibreMaps {Ω : Set V} (hP : ContDiff ℝ ∞ P) (hK : ContDiff ℝ ∞ K) (hM : ∀ j, ContDiff ℝ ∞ fun x : V × V => M j x.1 x.2) (hΩ : ∀ q ∈ Ω, FibLaw P K q)
    {S : Set (V × V × (ι → ℝ))} (hS : Bornology.IsBounded S) (h1 : ∀ x ∈ S, x.1 = x.2.1 ∧ x.2.1 ∈ Ω ∧ ∀ j, x.2.2 j ≠ 0 → M j x.2.1 x.2.1 * P x.2.1 = P x.2.1) :
    ∃ (B A : V × V × (ι → ℝ) → Cx V →L[ℝ] Cx V) (ε : ℝ), 0 < ε ∧ ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ A ∧ ∀ u χ, (u, u, χ) ∈ S → ∀ w ∈ Ω, dist w u < ε →
      (∀ z, B (w, u, χ) (upC P K u z) = upC P K w (fibM P K M (w, u, χ) z)) ∧
      (∀ z, ∃ z', A (w, u, χ) (upC P K w z) = upC P K u z') ∧
      (∀ z, A (w, u, χ) (B (w, u, χ) (upC P K u z)) = upC P K u z) ∧ (∀ z, B (w, u, χ) (A (w, u, χ) (upC P K w z)) = upC P K w z) ∧
      (χ = 0 → (∀ z, B (w, u, χ) (mulI V (upC P K u z)) = mulI V (B (w, u, χ) (upC P K u z))) ∧ ∀ z, A (w, u, χ) (mulI V (upC P K w z)) = mulI V (A (w, u, χ) (upC P K w z))) := by
  have hG := contDiff_fibM hP hK hM
  obtain ⟨T, ε, hε, hT, h2⟩ := exists_inverse_near hG hS fun x hx => by
    obtain ⟨a1, a2, a3⟩ := h1 x hx
    have : x = (x.2.1, x.2.1, x.2.2) := Prod.ext a1 rfl
    rw [this]
    exact fibM_diag (hΩ _ a2) a3
  have sup : ∀ {f : V × V × (ι → ℝ) → V}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun x => upC P K (f x) := fun {f} hf => by
    have e : (fun x => upC P K (f x)) = fun x => (ContinuousLinearMap.inl ℝ (ℝ × V) (ℝ × V)).comp (P (f x)) - (ContinuousLinearMap.inr ℝ (ℝ × V) (ℝ × V)).comp (K (f x)) :=
      funext fun x => ContinuousLinearMap.ext fun z => (by simp : ((P (f x) z, -K (f x) z) : Cx V) = (P (f x) z, 0) - (0, K (f x) z))
    rw [e]
    exact (contDiff_const.clm_comp (hP.comp hf)).sub (contDiff_const.clm_comp (hK.comp hf))
  refine ⟨fun x => (upC P K x.1).comp ((fibM P K M x).comp (ContinuousLinearMap.fst ℝ _ _)), fun x => (upC P K x.2.1).comp ((T x).comp (ContinuousLinearMap.fst ℝ _ _)), ε, hε,
    (sup contDiff_fst).clm_comp (hG.clm_comp contDiff_const), (sup contDiff_snd.fst).clm_comp (hT.clm_comp contDiff_const), fun u χ hu w hw hd => ?_⟩
  have lu := hΩ u (h1 _ hu).2.1
  have lw := hΩ w hw
  obtain ⟨t1, t2⟩ := h2 _ hu (w, u, χ) (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hd)
  set G := fibM P K M (w, u, χ) with hGdef
  set T' := T (w, u, χ) with hTdef
  have c1 : P w * G = G * P u := fibM_comm lw lu χ
  have c2 : T' * P w = P u * T' := by
    calc T' * P w = T' * (P w * G) * T' := by rw [mul_assoc, mul_assoc, t2, mul_one]
      _ = _ := by rw [c1, ← mul_assoc, t1, one_mul]
  have ap : ∀ {L L' : (ℝ × V) →L[ℝ] (ℝ × V)}, L = L' → ∀ z, L z = L' z := fun h z => by rw [h]
  have b1 : ∀ z, upC P K w (G (P u z)) = upC P K w (G z) := fun z => by rw [← lw.upC_P (G z)]; exact congrArg _ (ap c1 z).symm
  have b2 : ∀ z, upC P K u (T' (P w z)) = upC P K u (T' z) := fun z => by rw [← lu.upC_P (T' z)]; exact congrArg _ (ap c2 z)
  have B1 : ∀ z, (upC P K w).comp (G.comp (ContinuousLinearMap.fst ℝ (ℝ × V) (ℝ × V))) (upC P K u z) = upC P K w (G z) := b1
  have A1 : ∀ z, (upC P K u).comp (T'.comp (ContinuousLinearMap.fst ℝ (ℝ × V) (ℝ × V))) (upC P K w z) = upC P K u (T' z) := b2
  refine ⟨B1, fun z => ⟨_, A1 z⟩, fun z => ?_, fun z => ?_, fun hχ => ⟨fun z => ?_, fun z => ?_⟩⟩
  · exact (congrArg _ (B1 z)).trans ((A1 _).trans (congrArg _ (ap t1 z)))
  · exact (congrArg _ (A1 z)).trans ((B1 _).trans (congrArg _ (ap t2 z)))
  · subst hχ
    have c3 : K w * G = G * K u := fibM_K lw lu
    refine (congrArg _ (lu.mulI_upC z)).trans ((B1 _).trans (Eq.trans ?_ (congrArg _ (B1 z)).symm))
    rw [lw.mulI_upC]; exact congrArg _ (ap c3 z).symm
  · subst hχ
    have c3 : K w * G = G * K u := fibM_K lw lu
    have c4 : T' * K w = K u * T' := by
      calc T' * K w = T' * (K w * G) * T' := by rw [mul_assoc, mul_assoc, t2, mul_one]
        _ = _ := by rw [c3, ← mul_assoc, t1, one_mul]
    refine (congrArg _ (lw.mulI_upC z)).trans ((A1 _).trans (Eq.trans ?_ (congrArg _ (A1 z)).symm))
    rw [lu.mulI_upC]; exact congrArg _ (ap c4 z)

end Maps

end SFT.Filler
