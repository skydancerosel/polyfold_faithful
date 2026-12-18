import GWMemoir.P1TSmInv2

/-!
# The inverse chart map `Ψ_sm → T`: the target map and the output blocks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.12 and
Theorem 5.7 (pp. 107, 164–169) and Lemma 3.17 (pp. 72–74), for the inverse of the chart map
`τ : T → Ψ_sm` of `GWMemoir.P1TSmTo1`; the analogue of `GWMemoir.P1NSmInv16` with the two
parameters `(a, κ)`.

For the parameters `(a, κ, π)` and a section `ξ` of `S²`, the target point of the inverse is
`T'(y) = M_c⁻¹ M_{p(π)} ex_id(ξ)(Θ_T(a, κ)⁻¹ y)` (`p1tvTg`); the far and neck fields of the
inverse are `p1neFarT T'` and `p1neZtT a T'` (`GWMemoir.P1NSmInv17`).

* at the actual data `((a, κ), π, ψ_z(y), ι ξ(Θ_T⁻¹ y))` the pointwise functions of
  `GWMemoir.P1TSmInv2` are these fields (`p1tvFv_data`, `p1tvZv_data`), with
  `⟪ι Θ_T⁻¹ y, E⟫ = 1` (`p1tvI_data`);
* **`p1tv_far_isRep`**, **`p1tv_neck_isRep`**: for inputs `X = (λ, v, ·, ·)` with `λ` the encoding
  of `((a, κ), π)`, `v` representing `ι ξ ∘ Θ_T⁻¹`, `ρ = 1` there and the margin
  `1 + ⟪c(y), T'(y)⟫ ≥ 2m`, the output blocks of the composition operator represent the far
  field in the atlas of `sphere3` and the neck field in its constant atlas;
* `p1tvTg_Th`: `T'(Θ_T y) = M_c⁻¹ M_p ex_id(ξ)(y)`; `p1tvTg_pt`: `T'(eⱼ) = eⱼ` when
  `M_p ex_id(ξ)(Θ_T⁻¹ eⱼ) = M_c(eⱼ)`; `continuous_p1tvTg`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The target map and the data -/

section Sec

variable (l : ℂ) (c p₀ : p1Conf3) (a κ : ℂ) (w : E2 × E2 × E2) (ξ : Section E2 sphere3)

/-- **The target point** `T'(y) = M_c⁻¹ M_{p(π)} ex_id(ξ)(Θ_T(a, κ)⁻¹ y)`. -/
def p1tvTg (y : S2) : S2 := p1MobInv c (p1Mob (p1nsiCf p₀ w) (p1SmEx ξ (p1tsThi l a κ y)))

/-- The input section `y ↦ ι ξ(Θ_T⁻¹ y)`. -/
def p1tvV (y : S2) : E3 := incD (p1tsThi l a κ y) (ξ (p1tsThi l a κ y))

variable {a κ} (z : S2) (ha : (a, κ) ∈ p1tvΛ l) (x : E2)

include ha in
lemma p1tvYb_data (V : E3) : p1tvYb l z ((a, κ), w, x, V) = p1tsThi l a κ (lbq z x) :=
  (p1tsThi_eq_f l ha.1 κ _).symm

include ha in
lemma p1tvT_data :
    p1tvT l c p₀ z ((a, κ), w, x, p1tvV l a κ ξ (lbq z x)) = p1tvTg l c p₀ a κ w ξ (lbq z x) := by
  unfold p1tvT p1tvE
  rw [p1tvYb_data l w z ha x]
  rfl

include ha in
lemma p1tvI_data : p1tvI l z ((a, κ), w, x, p1tvV l a κ ξ (lbq z x)) = 1 := by
  unfold p1tvI p1tvE
  rw [p1tvYb_data l w z ha x]
  exact ncM_inner_lift _ _

include ha in
lemma p1tvM_data : p1tvM l c p₀ z ((a, κ), w, x, p1tvV l a κ ξ (lbq z x)) =
    1 + inner ℝ (p1lCen (lbq z x)) ((p1tvTg l c p₀ a κ w ξ (lbq z x) : S2) : E3) := by
  rw [p1tvM, p1tvT_data l c p₀ w ξ z ha x]
  rfl

include ha in
lemma p1tvFv_data : p1tvFv l c p₀ z ((a, κ), w, x, p1tvV l a κ ξ (lbq z x)) =
    tangentCoordChange 𝓘(ℝ, E2) (lbq z x) z (lbq z x)
      (p1neFarT (p1tvTg l c p₀ a κ w ξ) (lbq z x)) := by
  rw [p1neFarT, map_smul, p1ne_tcc_locInv, p1tvFv, p1tvT_data l c p₀ w ξ z ha x]

include ha in
lemma p1tvZv_data : p1tvZv l c p₀ z ((a, κ), w, x, p1tvV l a κ ξ (lbq z x)) =
    p1neZtT a (p1tvTg l c p₀ a κ w ξ) (lbq z x) := by
  rw [p1tvZv, p1tvT_data l c p₀ w ξ z ha x]
  rfl

end Sec

/-! ## 2. The output blocks -/

section Rep

variable {l : ℂ} {c p₀ : p1Conf3}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

/-- **The output blocks, pointwise** (as `p1ne_SB_rep`, with `d = 10`). -/
theorem p1tv_SB_rep (GB : GlueData (p1nsCst E3 As)) {ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1tvLamU l p₀) {m : ℝ} (hm : 0 < m)
    {f : S2 → P1tvQ → E2} (hf : ∀ z, P1tvSmooth l c p₀ z (f z))
    {X : (p1nsX 10 As δs h0s hmonos) 0} {u : (ℂ × ℂ) × (E2 × E2 × E2)}
    (hXl : (X.1 : Fin 10 → ℝ) = p1tsEnc u) {V : S2 → E3}
    (hX1 : IsRep (A := p1nsCst E3 As) V X.2.1) (hρ1 : ρ u = 1) (i : Fin As.nd)
    (k : Fin (Module.finrank ℝ E2)) {R : ℝ × ℝ → ℝ}
    (hR : ∀ p : ℝ × ℝ, discCut p ≠ 0 →
      1 / 2 ≤ p1tvI l (As.center i) (u.1, u.2, p1nsPl (As.center i) (As.ε i) p,
        V (sphere3.discPt (As.center i) (As.ε i) p)) ∧
      2 * m ≤ p1tvM l c p₀ (As.center i) (u.1, u.2, p1nsPl (As.center i) (As.ε i) p,
        V (sphere3.discPt (As.center i) (As.ε i) p)) ∧
      crd k (f (As.center i) (u.1, u.2, p1nsPl (As.center i) (As.ε i) p,
        V (sphere3.discPt (As.center i) (As.ε i) p))) = R p) :
    (H.val ((p1nsSB GB δs h0s hmonos (p1tvCoef l c p₀ As hρ hρs hm f hf) 0 X).1 (i, k)) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => discCut p * R p := by
  filter_upwards [coeFn_p1nsSB GB δs h0s hmonos (p1tvCoef l c p₀ As hρ hρs hm f hf) 0 X (i, k),
    ae_all_iff.2 fun l' => p1ns_rec_rep GB hX1 i l'] with p hp h1p
  rw [hp]
  by_cases hdc : discCut p = 0
  · rw [hdc, zero_mul, zero_mul]
  have hchi : chiP p = 1 := by
    have e := discCut_mul_chiP p
    have : discCut p * (chiP p - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdc)
  set z := As.center i
  set ε := As.ε i
  set P := p1nsPt GB δs h0s hmonos 0 (X.1 : Fin 10 → ℝ) (p1nsV X) i p with hPdef
  have hlam : p1tsLamOf P = (X.1 : Fin 10 → ℝ) := by
    funext j
    change (X.1 : Fin 10 → ℝ) j * chiP p = _
    rw [hchi, mul_one]
  have hpt : p1tsPtOf P = p := by
    change (chiP p * (if (0 : Fin 2) = 0 then p.1 else p.2),
      chiP p * (if (1 : Fin 2) = 0 then p.1 else p.2)) = p
    rw [hchi]
    simp
  have hAv : p1tsAOf P = V (sphere3.discPt z ε p) := by
    refine p1tsAOf_eq P fun l' => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.1).1 (i, l')) : ℝ × ℝ → ℝ) p = _
    rw [h1p l', hchi, one_mul]
  have hdata : p1tvData z ε P = (u.1, u.2, p1nsPl z ε p, V (sphere3.discPt z ε p)) := by
    unfold p1tvData
    rw [hlam, hpt, hAv, hXl, p1tsEnc.symm_apply_apply]
  obtain ⟨hI, hM, hv⟩ := hR p hdc
  change discCut p * (chiP (p1tsPtOf P) *
    p1tvH l c p₀ z ρ m (f z) k (p1tvData z ε P)) = discCut p * R p
  rw [hpt, hchi, hdata]
  simp only [p1tvH, hρ1, p1nsRK_one hI, p1nsSig_one hm hM, hv]
  ring

variable (l c p₀) in
/-- **The output blocks of the far coefficients represent the far field** `p1neFarT T'`, for
`(a, κ) ∈ p1tvΛ l`, `λ` the encoding of `((a, κ), π)`, `v` representing `ι ξ ∘ Θ_T⁻¹`,
`ρ((a, κ), π) = 1` and `1 + ⟪c(y), T'(y)⟫ ≥ 2m` for all `y`. -/
theorem p1tv_far_isRep (GB : GlueData (p1nsCst E3 As)) {ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1tvLamU l p₀) {m : ℝ} (hm : 0 < m)
    {a κ : ℂ} (ha : (a, κ) ∈ p1tvΛ l) {w : E2 × E2 × E2} {ξ : Section E2 sphere3}
    {X : (p1nsX 10 As δs h0s hmonos) 0} (hXl : (X.1 : Fin 10 → ℝ) = p1tsEnc ((a, κ), w))
    (hX1 : IsRep (A := p1nsCst E3 As) (p1tvV l a κ ξ) X.2.1) (hρ1 : ρ ((a, κ), w) = 1)
    (hmar : ∀ y : S2,
      2 * m ≤ 1 + inner ℝ (p1lCen y) ((p1tvTg l c p₀ a κ w ξ y : S2) : E3)) :
    IsRep (A := As) (p1neFarT (p1tvTg l c p₀ a κ w ξ))
      (p1nsSB GB δs h0s hmonos (p1tvCoef l c p₀ As hρ hρs hm (p1tvFv l c p₀)
        fun _ => p1tvFv_smooth) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  refine (p1tv_SB_rep GB hρ hρs hm _ hXl hX1 hρ1 i k fun p _ => ?_)
  set z := As.center i
  set x := p1nsPl z (As.ε i) p
  have hy : sphere3.discPt z (As.ε i) p = lbq z x := rfl
  rw [hy, p1tvI_data l w ξ z ha x, p1tvM_data l c p₀ w ξ z ha x,
    p1tvFv_data l c p₀ w ξ z ha x]
  exact ⟨by norm_num, hmar _, rfl⟩

variable (l c p₀) in
/-- **The output blocks of the neck coefficients represent the neck field** `p1neZtT a T'` in
the constant atlas of `sphere3` with values in `ℝ²`, under the hypotheses of `p1tv_far_isRep`. -/
theorem p1tv_neck_isRep (GB : GlueData (p1nsCst E3 As)) {ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1tvLamU l p₀) {m : ℝ} (hm : 0 < m)
    {a κ : ℂ} (ha : (a, κ) ∈ p1tvΛ l) {w : E2 × E2 × E2} {ξ : Section E2 sphere3}
    {X : (p1nsX 10 As δs h0s hmonos) 0} (hXl : (X.1 : Fin 10 → ℝ) = p1tsEnc ((a, κ), w))
    (hX1 : IsRep (A := p1nsCst E3 As) (p1tvV l a κ ξ) X.2.1) (hρ1 : ρ ((a, κ), w) = 1)
    (hmar : ∀ y : S2,
      2 * m ≤ 1 + inner ℝ (p1lCen y) ((p1tvTg l c p₀ a κ w ξ y : S2) : E3)) :
    IsRep (A := p1nsCst E2 As) (p1neZtT a (p1tvTg l c p₀ a κ w ξ))
      (p1nsSB GB δs h0s hmonos (p1tvCoef l c p₀ As hρ hρs hm (p1tvZv l c p₀)
        fun _ => p1tvZv_smooth) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl (p1nsCst E2 As)).elim j⟩
  have h := p1tv_SB_rep (R := fun p => crd k (p1neZtT a (p1tvTg l c p₀ a κ w ξ)
      (sphere3.discPt (As.center i) (As.ε i) p))) GB hρ hρs hm (f := p1tvZv l c p₀)
      (fun _ => p1tvZv_smooth) hXl hX1 hρ1 i k
    fun p _ => by
      set z := As.center i
      set x := p1nsPl z (As.ε i) p
      have hy : sphere3.discPt z (As.ε i) p = lbq z x := rfl
      rw [hy, p1tvI_data l w ξ z ha x, p1tvM_data l c p₀ w ξ z ha x,
        p1tvZv_data l c p₀ w ξ z ha x]
      exact ⟨by norm_num, hmar _, rfl⟩
  refine h.trans (Eventually.of_forall fun p => ?_)
  exact (p1ns_discRep_cst3 i k _ p).symm

end Rep

/-! ## 3. The target map -/

section Tg

variable (l : ℂ) (c p₀ : p1Conf3) (a κ : ℂ) (w : E2 × E2 × E2) (ξ : Section E2 sphere3)

/-- `T'(Θ_T y) = M_c⁻¹ M_p ex_id(ξ)(y)`. -/
lemma p1tvTg_Th (y : S2) :
    p1tvTg l c p₀ a κ w ξ (p1tsTh l a κ y) =
      p1MobInv c (p1Mob (p1nsiCf p₀ w) (p1SmEx ξ y)) := by
  rw [p1tvTg, p1tsThi_p1tsTh]

/-- `T'(eⱼ) = eⱼ` if `M_p ex_id(ξ)(Θ_T⁻¹ eⱼ) = M_c(eⱼ)`. -/
lemma p1tvTg_pt (j : Fin 3)
    (h : p1Mob (p1nsiCf p₀ w) (p1SmEx ξ (p1tsThi l a κ (pt j))) = p1Mob c (pt j)) :
    p1tvTg l c p₀ a κ w ξ (pt j) = pt j := by
  rw [p1tvTg, h, p1MobInv_p1Mob]

lemma continuous_p1tsThi : Continuous (p1tsThi l a κ) :=
  (contMDiff_p1MobInv_left _).continuous.comp (p1tsS a).symm.continuous

/-- **`T'` is continuous** for `ex_id(ξ)` continuous. -/
lemma continuous_p1tvTg (hξ : Continuous (p1SmEx ξ)) : Continuous (p1tvTg l c p₀ a κ w ξ) := by
  have h0 : Continuous (fun q : p1Conf3 × S2 => p1Mob q.1 q.2) := contMDiff_p1Mob.continuous
  have hp : Continuous (fun y : S2 => ((p1nsiCf p₀ w, y) : p1Conf3 × S2)) :=
    continuous_const.prodMk continuous_id
  have h1 : Continuous ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
      (fun y : S2 => ((p1nsiCf p₀ w, y) : p1Conf3 × S2))) := h0.comp hp
  have h3 : Continuous (p1SmEx ξ ∘ (p1tsThi l a κ)) :=
    hξ.comp (continuous_p1tsThi l a κ)
  have h2 : Continuous (p1MobInv c ∘ (((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
      (fun y : S2 => ((p1nsiCf p₀ w, y) : p1Conf3 × S2))) ∘ (p1SmEx ξ ∘ (p1tsThi l a κ)))) :=
    (contMDiff_p1MobInv_left c).continuous.comp (h1.comp h3)
  exact h2

end Tg

end GWMemoir
