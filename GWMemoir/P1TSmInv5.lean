import GWMemoir.P1TSmInv4

/-!
# The inverse chart map `Ψ_sm → T`: the two parameters `(a, κ)` from two points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map `τ : T → Ψ_sm` of `GWMemoir.P1TSmTo1`.

`Θ_T(a, κ) = S_a ∘ M_{V(κ)}` sends `eᵢ` to `χ⁻¹(gᵢ)`, `g = (c/λ, 0, c/(λκ))`, `c = c(a)`
(`p1tsTh_pt`); in particular `Θ_T(e₁) = e₂`.  So with `y♯ⱼ = Θ_T⁻¹(eⱼ)` (`j = 0, 1`),
`Θ_T⁻¹ = M_R`, `R = (y♯₀, y♯₁, e₁)` (**`p1tvYs_spec`**), and `(a, κ)` is read from `R`:
`uᵢ = χ(M_R⁻¹ eᵢ)`, `c = λ u₀`, `κ = u₀/u₂`, `a = μ(κ_S(c))` for a local inverse `μ` of
`a ↦ κ_S(c(a))` (`t4n_lam_localInv`):

* `p1tvAK μ l y = (a, κ)`; **`p1tvAK_Ys`**: at `y♯(a, κ)` it gives back `(a, κ)`;
* **`p1tvAK_spec`**: on the open set `p1tvGood` it gives `a ∈ S`, `P1TripLam λ κ` and
  `Θ_T(a, κ)⁻¹(eⱼ) = yⱼ` (`p1tvAK_thi`);
* **`contMDiffAt_p1tvAK`**: `C^∞` on `p1tvGood`; in the chart coordinates of two discs,
  **`contDiffOn_p1tvAE`** on the open set `p1tvLam` (`isOpen_p1tvLam`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The triple `(y₀, y₁, e₁)` -/

section R

/-- The triple `(y₀, y₁, e₁)`. -/
def p1tvRf (y : S2 × S2) : Fin 3 → S2 := ![y.1, y.2, pt 1]

/-- The pairs `(y₀, y₁)` with `y₀, y₁, e₁` distinct. -/
def p1tvDom : Set (S2 × S2) := {y | y.1 ≠ y.2 ∧ y.1 ≠ pt 1 ∧ y.2 ≠ pt 1}

lemma isOpen_p1tvDom : IsOpen p1tvDom :=
  (isOpen_ne_fun continuous_fst continuous_snd).inter
    ((isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const))

lemma p1tvRf_injective {y : S2 × S2} (hy : y ∈ p1tvDom) : Injective (p1tvRf y) := by
  obtain ⟨h01, h0, h1⟩ := hy
  intro i k h
  fin_cases i <;> fin_cases k <;> first
    | rfl
    | (exfalso; revert h; simp [p1tvRf, h01, h0, h1, Ne.symm h01, Ne.symm h0, Ne.symm h1])

/-- **The triple `R(y) = (y₀, y₁, e₁)`** as a point of `Conf₃`. -/
def p1tvR3 (y : S2 × S2) : p1Conf3 := p1nsiC3 (p1tvRf y)

lemma p1Pt_p1tvR3 {y : S2 × S2} (hy : y ∈ p1tvDom) (i : Fin 3) :
    p1Pt (p1tvR3 y) i = p1tvRf y i :=
  p1Pt_p1nsiC3 (p1tvRf_injective hy) i

/-- `y ↦ R(y)` is `C^∞` into `Conf₃` on `p1tvDom`. -/
theorem contMDiffAt_p1tvR3 {y : S2 × S2} (hy : y ∈ p1tvDom) :
    ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) p1I3 ∞ p1tvR3 y := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hv : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun y => (p1tvRf y 0, p1tvRf y 1, p1tvRf y 2)) y :=
    contMDiffAt_fst.prodMk (contMDiffAt_snd.prodMk contMDiffAt_const)
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_p1tvDom.mem_nhds hy] with y' hy'
  exact val_p1nsiC3 (p1tvRf_injective hy')

/-- `M_{R(y)}⁻¹(eᵢ)`. -/
def p1tvMi (i : Fin 3) (y : S2 × S2) : S2 := p1MobInv (p1tvR3 y) (pt i)

lemma contMDiffAt_p1tvMi (i : Fin 3) {y : S2 × S2} (hy : y ∈ p1tvDom) :
    ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (p1tvMi i) y := by
  have hp : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun y => ((p1tvR3 y, pt i) : p1Conf3 × S2)) y :=
    (contMDiffAt_p1tvR3 hy).prodMk contMDiffAt_const
  have h : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) ∘
        (fun y => ((p1tvR3 y, pt i) : p1Conf3 × S2))) y :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) y (contMDiff_p1MobInv _) hp
  exact h

/-- `uᵢ(y) = χ(M_{R(y)}⁻¹ eᵢ)`. -/
def p1tvU (i : Fin 3) (y : S2 × S2) : ℂ := nodeU_chart (p1tvMi i y)

lemma contMDiffAt_p1tvU (i : Fin 3) {y : S2 × S2} (hy : y ∈ p1tvDom)
    (hne : p1tvMi i y ≠ -pt 2) :
    ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (p1tvU i) y :=
  (contMDiffAt_holChart (-1) (by norm_num) ((nodeSa_mem_chi_source_iff _).2 hne)).comp y
    (contMDiffAt_p1tvMi i hy)

end R

/-! ## 2. `Θ_T⁻¹ = M_R` -/

section Th

variable {a l κ : ℂ}

/-- `Θ_T(a, κ)` as a holomorphic automorphism. -/
def p1tvThAut (l κ : ℂ) (ha : a ∈ t4kΛ) : HolAutS2 :=
  p1MAutComp (p1MobAut (p1tsV1 l κ)) (p1tsSAut ha)

lemma p1tvThAut_φ (ha : a ∈ t4kΛ) (y : S2) : (p1tvThAut l κ ha).φ y = p1tsTh l a κ y := by
  change (p1tsSAut ha).φ (p1Mob (p1tsV1 l κ) y) = _
  rw [p1tsSAut_φ]
  rfl

lemma p1tvThAut_ψ (ha : a ∈ t4kΛ) (y : S2) : (p1tvThAut l κ ha).ψ y = p1tsThi l a κ y := by
  have e := (p1tvThAut l κ ha).right y
  rw [p1tvThAut_φ] at e
  rw [← p1tsThi_p1tsTh l a κ ((p1tvThAut l κ ha).ψ y), e]

/-- **`Θ_T(eᵢ) = χ⁻¹(gᵢ)`**, `g = (c/λ, 0, c/(λκ))`. -/
lemma p1tsTh_pt (ha : a ∈ t4kΛ) (h : P1TripLam l κ) (i : Fin 3) :
    p1tsTh l a κ (pt i) = nodeU_chart.symm (p1crsGPos (nodeSa_c a) l κ i) := by
  rw [← p1tst_theta_eq ha.1 ha.2 h, p1Mob_eval, p1tstV_eq]

lemma p1tsTh_pt1 (ha : a ∈ t4kΛ) (h : P1TripLam l κ) : p1tsTh l a κ (pt 1) = pt 2 := by
  rw [p1tsTh_pt ha h]
  simp [p1crsGPos, nodeSa_chi_symm_zero]

lemma p1tsThi_injective (l a κ : ℂ) : Injective (p1tsThi l a κ) := fun u v e => by
  rw [← p1tsTh_p1tsThi l a κ u, e, p1tsTh_p1tsThi]

/-- **The points `y♯ⱼ = Θ_T(a, κ)⁻¹(eⱼ)`**, `j = 0, 1`. -/
def p1tvYs (l a κ : ℂ) : S2 × S2 := (p1tsThi l a κ (pt 0), p1tsThi l a κ (pt 1))

/-- **`Θ_T⁻¹ = M_R`, `R = (y♯₀, y♯₁, e₁)`.** -/
theorem p1tvYs_spec (ha : a ∈ t4kΛ) (h : P1TripLam l κ) :
    p1tvYs l a κ ∈ p1tvDom ∧ ∀ z, p1MobInv (p1tvR3 (p1tvYs l a κ)) z = p1tsTh l a κ z := by
  have h2 : p1tsThi l a κ (pt 2) = pt 1 :=
    (p1tsThi_eq_iff l a κ _ _).2 (p1tsTh_pt1 ha h).symm
  have hinj := p1tsThi_injective l a κ
  have hdom : p1tvYs l a κ ∈ p1tvDom := by
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · exact absurd (pt_injective (hinj e)) (by decide)
    · rw [← h2] at e
      exact absurd (pt_injective (hinj e)) (by decide)
    · rw [← h2] at e
      exact absurd (pt_injective (hinj e)) (by decide)
  refine ⟨hdom, fun z => ?_⟩
  have hu := p1Mob_unique (p1tvR3 (p1tvYs l a κ)) (p1tvThAut l κ ha).symm fun i => by
    change (p1tvThAut l κ ha).ψ (pt i) = _
    rw [p1tvThAut_ψ, p1Pt_p1tvR3 hdom]
    fin_cases i
    · rfl
    · rfl
    · exact h2
  have e : p1Mob (p1tvR3 (p1tvYs l a κ)) (p1tsTh l a κ z) = z := by
    rw [← hu]
    change (p1tvThAut l κ ha).ψ _ = z
    rw [p1tvThAut_ψ, p1tsThi_p1tsTh]
  conv_lhs => rw [← e]
  exact p1MobInv_p1Mob _ _

lemma p1tvMi_Ys (ha : a ∈ t4kΛ) (h : P1TripLam l κ) (i : Fin 3) :
    p1tvMi i (p1tvYs l a κ) = nodeU_chart.symm (p1crsGPos (nodeSa_c a) l κ i) := by
  rw [p1tvMi, (p1tvYs_spec ha h).2, p1tsTh_pt ha h]

lemma p1tvU_Ys (ha : a ∈ t4kΛ) (h : P1TripLam l κ) (i : Fin 3) :
    p1tvU i (p1tvYs l a κ) = p1crsGPos (nodeSa_c a) l κ i := by
  rw [p1tvU, p1tvMi_Ys ha h, nodeSa_chi_chi_symm]

end Th

/-! ## 3. The parameters from the triple -/

section AK

/-- `c(y) = λ u₀(y)`. -/
def p1tvC (l : ℂ) (y : S2 × S2) : ℂ := l * p1tvU 0 y

/-- `κ(y) = u₀(y)/u₂(y)`. -/
def p1tvK (y : S2 × S2) : ℂ := p1tvU 0 y * (p1tvU 2 y)⁻¹

/-- **The parameters `(a, κ)` from `y`**: `a = μ(κ_S(c(y)))`, `κ = κ(y)`. -/
def p1tvAK (μ : ℂ → ℂ) (l : ℂ) (y : S2 × S2) : ℂ × ℂ :=
  (μ (nodeSa_kappa (p1tvC l y)), p1tvK y)

lemma p1tv_lam_eq {a : ℂ} (ha : a ≠ 0) : t4γLam a = nodeSa_kappa (nodeSa_c a) := by
  rw [t4γLam, nodeDef212_cc_of_ne ha]

variable {a l κ : ℂ}

lemma p1tvC_Ys (ha : a ∈ t4kΛ) (h : P1TripLam l κ) : p1tvC l (p1tvYs l a κ) = nodeSa_c a := by
  rw [p1tvC, p1tvU_Ys ha h]
  have hl := p1tco_lam_ne_zero h
  simp [p1crsGPos]
  field_simp

lemma p1tvK_Ys (ha : a ∈ t4kΛ) (h : P1TripLam l κ) : p1tvK (p1tvYs l a κ) = κ := by
  rw [p1tvK, p1tvU_Ys ha h, p1tvU_Ys ha h]
  have hl := p1tco_lam_ne_zero h
  have hlk := p1em2_lk_ne h
  have hk : κ ≠ 0 := fun h0 => hlk (by rw [h0, mul_zero])
  have hc := nodeSa_c_ne_zero a
  simp [p1crsGPos]
  field_simp

/-- **At `y♯(a, κ)` the parameters are `(a, κ)`**, for `μ` inverting `a ↦ κ_S(c(a))` at `a`. -/
theorem p1tvAK_Ys {μ : ℂ → ℂ} (ha : a ∈ t4kΛ) (h : P1TripLam l κ)
    (hμ : μ (t4γLam a) = a) : p1tvAK μ l (p1tvYs l a κ) = (a, κ) := by
  rw [p1tvAK, p1tvC_Ys ha h, p1tvK_Ys ha h, ← p1tv_lam_eq ha.1, hμ]

/-- **The open set on which the parameters are read**: `y ∈ p1tvDom`, `M_R⁻¹ e₀, M_R⁻¹ e₂ ≠ -e₂`,
`u₀, u₂ ≠ 0`, `|c| < 1`, `κ_S(c) ∈ T`, `P1TripLam λ κ`. -/
def p1tvGood (l : ℂ) (T : Set ℂ) : Set (S2 × S2) :=
  {y | y ∈ p1tvDom ∧ p1tvMi 0 y ≠ -pt 2 ∧ p1tvMi 2 y ≠ -pt 2 ∧ p1tvU 0 y ≠ 0 ∧ p1tvU 2 y ≠ 0 ∧
    ‖p1tvC l y‖ < 1 ∧ nodeSa_kappa (p1tvC l y) ∈ T ∧ P1TripLam l (p1tvK y)}

/-- `y♯(a, κ)` lies in `p1tvGood` for `κ_S(c(a)) ∈ T`. -/
theorem p1tvYs_good {T : Set ℂ} (ha : a ∈ t4kΛ) (h : P1TripLam l κ)
    (hT : t4γLam a ∈ T) : p1tvYs l a κ ∈ p1tvGood l T := by
  have hl := p1tco_lam_ne_zero h
  have hlk := p1em2_lk_ne h
  have hc := nodeSa_c_ne_zero a
  refine ⟨(p1tvYs_spec ha h).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p1tvMi_Ys ha h]; exact nodeSa_chi_symm_ne _
  · rw [p1tvMi_Ys ha h]; exact nodeSa_chi_symm_ne _
  · rw [p1tvU_Ys ha h]
    simp [p1crsGPos, hc, hl]
  · rw [p1tvU_Ys ha h]
    simp [p1crsGPos, hc, hlk]
  · rw [p1tvC_Ys ha h]
    exact (nodeSa_norm_c_lt ha.1 ha.2).trans (by norm_num)
  · rw [p1tvC_Ys ha h, ← p1tv_lam_eq ha.1]; exact hT
  · rw [p1tvK_Ys ha h]; exact h

variable {μ : ℂ → ℂ} {S T : Set ℂ}

/-- **On `p1tvGood` the parameters invert the points**: `a ∈ S`, `P1TripLam λ κ`, and
`Θ_T(a, κ) = M_R⁻¹`. -/
theorem p1tvAK_spec (hST : S ⊆ t4kΛ) (hμT : MapsTo μ T S) (hμ : ∀ k ∈ T, t4γLam (μ k) = k)
    {y : S2 × S2} (hy : y ∈ p1tvGood l T) :
    (p1tvAK μ l y).1 ∈ S ∧ P1TripLam l (p1tvAK μ l y).2 ∧
      ∀ z, p1tsTh l (p1tvAK μ l y).1 (p1tvAK μ l y).2 z = p1MobInv (p1tvR3 y) z := by
  obtain ⟨hD, hM0, hM2, hU0, hU2, hC, hkT, hK⟩ := hy
  set a := (p1tvAK μ l y).1 with ha_def
  set κ := (p1tvAK μ l y).2 with hκ_def
  have haS : a ∈ S := hμT hkT
  have haΛ : a ∈ t4kΛ := hST haS
  have hκ : P1TripLam l κ := hK
  have hca : nodeSa_c a = p1tvC l y := by
    refine nodeSa_kappa_injOn ((nodeSa_norm_c_lt haΛ.1 haΛ.2).trans (by norm_num)) hC ?_
    rw [← p1tv_lam_eq haΛ.1]
    exact hμ _ hkT
  have hl := p1tco_lam_ne_zero hκ
  refine ⟨haS, hκ, fun z => ?_⟩
  have hv : ∀ i : Fin 3, p1MobInv (p1tvR3 y) (pt i) =
      nodeU_chart.symm (p1crsGPos (p1tvC l y) l κ i) := by
    intro i
    fin_cases i
    · have e : p1crsGPos (p1tvC l y) l κ 0 = p1tvU 0 y := by
        simp only [p1crsGPos, p1tvC]
        simp
        field_simp
      change p1tvMi 0 y = nodeU_chart.symm (p1crsGPos (p1tvC l y) l κ 0)
      rw [e, p1tvU, nodeSa_chi_symm_chi hM0]
    · have e1 : pt 1 = p1Pt (p1tvR3 y) 2 := by rw [p1Pt_p1tvR3 hD]; rfl
      have e2 : p1crsGPos (p1tvC l y) l κ 1 = 0 := by simp [p1crsGPos]
      change p1MobInv (p1tvR3 y) (pt 1) = nodeU_chart.symm (p1crsGPos (p1tvC l y) l κ 1)
      rw [e2, nodeSa_chi_symm_zero]
      conv_lhs => rw [e1]
      rw [p1MobInv_eval]
    · have e : p1crsGPos (p1tvC l y) l κ 2 = p1tvU 2 y := by
        simp only [p1crsGPos, p1tvC, hκ_def, p1tvAK, p1tvK]
        simp
        field_simp
      change p1tvMi 2 y = nodeU_chart.symm (p1crsGPos (p1tvC l y) l κ 2)
      rw [e, p1tvU, nodeSa_chi_symm_chi hM2]
  have hu := p1Mob_unique (p1tstV a l κ haΛ.1 haΛ.2 hκ) (p1MobAut (p1tvR3 y)).symm fun i => by
    change p1MobInv (p1tvR3 y) (pt i) = _
    rw [p1tstV_eq, hca]
    exact hv i
  rw [← p1tst_theta_eq haΛ.1 haΛ.2 hκ, ← hu]
  rfl

/-- **`Θ_T(a, κ)⁻¹(eⱼ) = yⱼ`** on `p1tvGood`, `j = 0, 1`. -/
theorem p1tvAK_thi (hST : S ⊆ t4kΛ) (hμT : MapsTo μ T S) (hμ : ∀ k ∈ T, t4γLam (μ k) = k)
    {y : S2 × S2} (hy : y ∈ p1tvGood l T) :
    p1tsThi l (p1tvAK μ l y).1 (p1tvAK μ l y).2 (pt 0) = y.1 ∧
      p1tsThi l (p1tvAK μ l y).1 (p1tvAK μ l y).2 (pt 1) = y.2 := by
  have hs := (p1tvAK_spec hST hμT hμ hy).2.2
  have hD := hy.1
  have h : ∀ j : Fin 3, p1tsThi l (p1tvAK μ l y).1 (p1tvAK μ l y).2 (pt j) = p1tvRf y j := by
    intro j
    rw [← p1MobInv_eval (p1tvR3 y) j, ← hs, p1tsThi_p1tsTh, p1Pt_p1tvR3 hD]
  exact ⟨h 0, h 1⟩

/-! ### Openness and smoothness -/

lemma contMDiffAt_p1tvC {y : S2 × S2} (hD : y ∈ p1tvDom) (hM0 : p1tvMi 0 y ≠ -pt 2) :
    ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (p1tvC l) y := by
  have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun u : ℂ => l * u) (p1tvU 0 y) :=
    contMDiffAt_iff_contDiffAt.2 (contDiffAt_const.mul contDiffAt_id)
  exact h.comp y (contMDiffAt_p1tvU 0 hD hM0)

lemma contMDiffAt_p1tvK {y : S2 × S2} (hD : y ∈ p1tvDom) (hM0 : p1tvMi 0 y ≠ -pt 2)
    (hM2 : p1tvMi 2 y ≠ -pt 2) (hU2 : p1tvU 2 y ≠ 0) :
    ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ p1tvK y := by
  have h0 := contMDiffAt_p1tvU 0 hD hM0
  have h2 := contMDiffAt_p1tvU 2 hD hM2
  have hq : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun p : ℂ × ℂ => p.1 * p.2⁻¹)
      (p1tvU 0 y, p1tvU 2 y) :=
    contMDiffAt_iff_contDiffAt.2 (contDiffAt_fst.mul (contDiffAt_snd.inv hU2))
  exact hq.comp y (h0.prodMk_space h2)

lemma contMDiffAt_p1tvKap {y : S2 × S2} (hD : y ∈ p1tvDom) (hM0 : p1tvMi 0 y ≠ -pt 2)
    (hC : ‖p1tvC l y‖ < 1) :
    ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun y => nodeSa_kappa (p1tvC l y)) y :=
  (contMDiffAt_iff_contDiffAt.2 (contDiffAt_nodeSa_kappa (nodeSa_one_sub_sq_ne hC))).comp y
    (contMDiffAt_p1tvC hD hM0)

theorem isOpen_p1tvGood (l : ℂ) {T : Set ℂ} (hT : IsOpen T) : IsOpen (p1tvGood l T) := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  obtain ⟨hD, hM0, hM2, hU0, hU2, hC, hkT, hK⟩ := hy
  have hne : IsOpen {y : S2 | y ≠ -pt 2} := isOpen_ne
  have c0 := (contMDiffAt_p1tvMi 0 hD).continuousAt
  have c2 := (contMDiffAt_p1tvMi 2 hD).continuousAt
  have u0 := (contMDiffAt_p1tvU 0 hD hM0).continuousAt
  have u2 := (contMDiffAt_p1tvU 2 hD hM2).continuousAt
  have cc := (contMDiffAt_p1tvC (l := l) hD hM0).continuousAt
  have ck := (contMDiffAt_p1tvKap (l := l) hD hM0 hC).continuousAt
  have kk := (contMDiffAt_p1tvK hD hM0 hM2 hU2).continuousAt
  filter_upwards [isOpen_p1tvDom.mem_nhds hD, c0.preimage_mem_nhds (hne.mem_nhds hM0),
    c2.preimage_mem_nhds (hne.mem_nhds hM2), u0.preimage_mem_nhds (isOpen_ne.mem_nhds hU0),
    u2.preimage_mem_nhds (isOpen_ne.mem_nhds hU2),
    cc.preimage_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds hC),
    ck.preimage_mem_nhds (hT.mem_nhds hkT), kk.preimage_mem_nhds ((p1cet_isOpen_lam l).mem_nhds hK)]
    with y' h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **The parameters are `C^∞` on `p1tvGood`.** -/
theorem contMDiffAt_p1tvAK (hT : IsOpen T) (hμs : ContDiffOn ℝ ∞ μ T) {y : S2 × S2}
    (hy : y ∈ p1tvGood l T) :
    ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ × ℂ) ∞ (p1tvAK μ l) y := by
  obtain ⟨hD, hM0, hM2, hU0, hU2, hC, hkT, hK⟩ := hy
  have hμ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ (nodeSa_kappa (p1tvC l y)) :=
    contMDiffAt_iff_contDiffAt.2 (hμs.contDiffAt (hT.mem_nhds hkT))
  have h1 := hμ.comp y (contMDiffAt_p1tvKap hD hM0 hC)
  exact h1.prodMk_space (contMDiffAt_p1tvK hD hM0 hM2 hU2)

/-! ### In the chart coordinates of two discs -/

/-- The points `(ψ_{z₀}⁻¹ λ₀, ψ_{z₁}⁻¹ λ₁)`. -/
def p1tvCh (z₀ z₁ : S2) (w : E2 × E2) : S2 × S2 :=
  ((extChartAt 𝓘(ℝ, E2) z₀).symm w.1, (extChartAt 𝓘(ℝ, E2) z₁).symm w.2)

/-- **The open set of chart coordinates** on which the parameters are read. -/
def p1tvLam (z₀ z₁ : S2) (l : ℂ) (T : Set ℂ) : Set (E2 × E2) :=
  {w | w.1 ∈ (extChartAt 𝓘(ℝ, E2) z₀).target ∧ w.2 ∈ (extChartAt 𝓘(ℝ, E2) z₁).target ∧
    p1tvCh z₀ z₁ w ∈ p1tvGood l T}

lemma contMDiffAt_p1tvCh (z₀ z₁ : S2) {w : E2 × E2}
    (h0 : w.1 ∈ (extChartAt 𝓘(ℝ, E2) z₀).target) (h1 : w.2 ∈ (extChartAt 𝓘(ℝ, E2) z₁).target) :
    ContMDiffAt 𝓘(ℝ, E2 × E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) ∞ (p1tvCh z₀ z₁) w := by
  have hs0 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z₀).symm w.1 :=
    (contMDiffOn_extChartAt_symm z₀).contMDiffAt ((isOpen_extChartAt_target z₀).mem_nhds h0)
  have hs1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z₁).symm w.2 :=
    (contMDiffOn_extChartAt_symm z₁).contMDiffAt ((isOpen_extChartAt_target z₁).mem_nhds h1)
  exact (hs0.comp w contDiff_fst.contMDiff.contMDiffAt).prodMk
    (hs1.comp w contDiff_snd.contMDiff.contMDiffAt)

theorem isOpen_p1tvLam (z₀ z₁ : S2) (l : ℂ) {T : Set ℂ} (hT : IsOpen T) :
    IsOpen (p1tvLam z₀ z₁ l T) := by
  have ho : IsOpen {w : E2 × E2 | w.1 ∈ (extChartAt 𝓘(ℝ, E2) z₀).target ∧
      w.2 ∈ (extChartAt 𝓘(ℝ, E2) z₁).target} :=
    ((isOpen_extChartAt_target z₀).preimage continuous_fst).inter
      ((isOpen_extChartAt_target z₁).preimage continuous_snd)
  have hc : ContinuousOn (p1tvCh z₀ z₁) {w : E2 × E2 | w.1 ∈ (extChartAt 𝓘(ℝ, E2) z₀).target ∧
      w.2 ∈ (extChartAt 𝓘(ℝ, E2) z₁).target} := fun w hw =>
    (contMDiffAt_p1tvCh z₀ z₁ hw.1 hw.2).continuousAt.continuousWithinAt
  have h := hc.isOpen_inter_preimage ho (isOpen_p1tvGood l hT)
  convert h using 1
  ext w
  simp only [p1tvLam, mem_inter_iff, mem_ofPred_eq, mem_preimage, and_assoc]

/-- **The parameters are `C^∞` in the chart coordinates** on `p1tvLam`. -/
theorem contDiffOn_p1tvAE (z₀ z₁ : S2) (hT : IsOpen T) (hμs : ContDiffOn ℝ ∞ μ T) :
    ContDiffOn ℝ ∞ (fun w => p1tvAK μ l (p1tvCh z₀ z₁ w)) (p1tvLam z₀ z₁ l T) := by
  intro w hw
  have h := (contMDiffAt_p1tvAK hT hμs hw.2.2).comp w (contMDiffAt_p1tvCh z₀ z₁ hw.1 hw.2.1)
  exact (contMDiffAt_iff_contDiffAt.1 h).contDiffWithinAt

end AK

end GWMemoir
