import GWMemoir.P1NSmInv7
import GWMemoir.P1NSmTo8
import GWMemoir.P1CptFam
import GWMemoir.Torus4GlobN3
import GWMemoir.CokernelSphere

/-!
# The gluing parameter from the point `y♯` of the smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map `N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.  Over `a ≠ 0` the object of
`N_s` read on `sphere3` is `y ↦ u(Θ_a y)` with `Θ_a = M_{c(a)}⁻¹ ∘ M_{W(a)}` (`p1nsTh`), and the
stabilization point `e₁` of the main sphere is read at

  `y*(a) = Θ_a⁻¹(e₁) = M_{W(a)}⁻¹(-e₂)`   (`p1nsiYs`, `p1nsTh_Ys`),

since `M_{c(a)}(e₁) = -e₂`.  The point `y*(a)` determines `a`: the triple `W(a)` consists of two
of the fixed points `e₀, e₂` and of the moving point `k(a) = χ⁻¹(κ(c(a)))` (`p1nsK`) at the
position `j(s)` (`p1nsiJs`), and `M_{W(a)}` is the Möbius map with `e_i ↦ W(a)_i` (`i ≠ j(s)`)
and `y*(a) ↦ -e₂`.  So

  `k(a) = L_s(y*(a))`,   `L_s(y) = M_P(M_{R(y)}⁻¹(e_{j(s)}))`   (`p1nsiLs`, **`p1nsiLs_Ys`**),

with `R(y)` the standard triple with `y` at the position `j(s)` and `P` the fixed points of `W(a)`
with `-e₂` at the position `j(s)` (`p1nsiR3`, `p1nsiP3`); conversely `k(a) = L_s(y)` forces
`y = y*(a)` (**`p1nsiYs_of_Ls`**).  With a `C^∞` local inverse `μ` of `a ↦ κ(c(a))`
(`t4n_lam_localInv`), `a = μ(χ(L_s(y*(a))))` (`p1nsiAY`), smooth in `y`
(`contMDiffAt_p1nsiLs`, `contDiffOn_p1nsiAE`).

* **`p1nsi_exists_aOf`**: near a point `(π₀, ξ₀)` of `(ℝ²)³ ⊕ H₀` at which `y*(a₀)` is the
  solution `y♯` of `M_{p(π)}(ex_id(ξ)(y)) = t`, read in the open core of a disc
  (`GWMemoir.P1NSmInv7`), there are an open `O ∋ (π₀, ξ₀)`, an open `S ∋ a₀` and an sc-smooth
  `α : O → ℂ` with `α(π₀, ξ₀) = a₀`, such that `y*(α(π, ξ))` is the solution `y♯(π, ξ)` and
  `α(π, ξ)` is the only `a ∈ S` for which `y*(a)` solves the equation in the parameter ball.

## Witness

`p1nsi_aOf_witness`: for every `a₀` with `0 < |a₀| < 1/2`, every disc whose open core contains
`y*(a₀)` and every `p₀`, the point `(ψ(p₀), 0)` with `t = M_{p₀}(y*(a₀))` satisfies the
hypotheses of `p1nsi_exists_aOf`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (famDom)

noncomputable section

namespace GWMemoir

/-! ## 1. The point `y*(a)` -/

section Ys

/-- **The point of `sphere3` at which the stabilization point is read**:
`y*(a) = M_{W(a)}⁻¹(-e₂)`. -/
def p1nsiYs (s : Fin 3) (a : ℂ) : S2 := p1MobInv (p1nsW s a) (-pt 2)

lemma p1nsW_Ys (s : Fin 3) (a : ℂ) : p1Mob (p1nsW s a) (p1nsiYs s a) = -pt 2 :=
  p1Mob_p1MobInv _ _

/-- `M_{c(a)}(e₁) = -e₂`. -/
lemma p1nsi_t4kM_pt1 {a : ℂ} (ha : a ∈ t4kΛ) : t4kM a (pt 1) = -pt 2 := by
  rw [t4kM_eq ha]
  exact nodeSa_mob_pt1

/-- **`Θ_a(y*(a)) = e₁`.** -/
theorem p1nsTh_Ys (s : Fin 3) {a : ℂ} (ha : a ∈ t4kΛ) : p1nsTh s a (p1nsiYs s a) = pt 1 := by
  rw [p1nsTh_apply, p1nsW_Ys, ← p1nsi_t4kM_pt1 ha]
  exact (t4kM a).symm_apply_apply _

/-- `M_{c(a)}⁻¹(-e₂) = e₁` with the glued `c(a) = nodeSa_c a`. -/
lemma p1nsi_mobInv_neg {a : ℂ} (ha : a ∈ t4kΛ) : nodeSa_mobInv (nodeSa_c a) (-pt 2) = pt 1 := by
  rw [← nodeSa_mob_pt1 (c := nodeSa_c a)]
  exact nodeSa_mobInv_mob (nodeSa_c_ne_one ha.1 ha.2) (nodeSa_c_ne_I ha.1 ha.2) _

end Ys

/-! ## 2. Recovering `k(a)` from `y*(a)` -/

section Rec

/-- The position `j(s)` of the moving marked point `k(a)` in the triple `W(a)`. -/
def p1nsiJs (s : Fin 3) : Fin 3 := ![1, 2, 2] s

/-- The fixed points of `W(a)`, with `-e₂` at the position `j(s)`. -/
def p1nsiPf (s : Fin 3) : Fin 3 → S2 :=
  ![![pt 2, -pt 2, pt 0], ![pt 2, pt 0, -pt 2], ![pt 0, pt 2, -pt 2]] s

/-- The standard triple with `y` at the position `j(s)`. -/
def p1nsiRf (s : Fin 3) (y : S2) : Fin 3 → S2 :=
  ![![pt 0, y, pt 2], ![pt 0, pt 1, y], ![pt 0, pt 1, y]] s

lemma p1nsiRf_Js (s : Fin 3) (y : S2) : p1nsiRf s y (p1nsiJs s) = y := by
  fin_cases s <;> rfl

lemma p1nsiRf_ne (s : Fin 3) (y : S2) {i : Fin 3} (hi : i ≠ p1nsiJs s) : p1nsiRf s y i = pt i := by
  fin_cases s <;> fin_cases i <;> first | rfl | exact absurd rfl hi

lemma p1nsiPf_Js (s : Fin 3) : p1nsiPf s (p1nsiJs s) = -pt 2 := by
  fin_cases s <;> rfl

/-- The points of `W(a)` off the position `j(s)` are the fixed points. -/
lemma p1Pt_p1nsW_ne (s : Fin 3) {a : ℂ} (ha : a ∈ t4kΛ) {i : Fin 3} (hi : i ≠ p1nsiJs s) :
    p1Pt (p1nsW s a) i = p1nsiPf s i := by
  have h : p1Pt (p1nsW s a) i = p1nsMk a (p1NLab s i) := by
    fin_cases i <;> simp [p1Pt, p1nsW_val s ha]
  rw [h]
  fin_cases s <;> fin_cases i <;> first | rfl | exact absurd rfl hi

/-- The point of `W(a)` at the position `j(s)` is `k(a)`. -/
lemma p1Pt_p1nsW_Js (s : Fin 3) {a : ℂ} (ha : a ∈ t4kΛ) :
    p1Pt (p1nsW s a) (p1nsiJs s) = p1nsK a := by
  have h : ∀ i, p1Pt (p1nsW s a) i = p1nsMk a (p1NLab s i) := fun i => by
    fin_cases i <;> simp [p1Pt, p1nsW_val s ha]
  rw [h]
  fin_cases s <;> rfl

lemma p1nsiPf_injective (s : Fin 3) : Injective (p1nsiPf s) := by
  have h02 := pt0_ne_pt2
  have hn0 := pt_ne_neg 0
  have hn2 := pt_ne_neg 2
  intro i k h
  fin_cases s <;> fin_cases i <;> fin_cases k <;> first
    | rfl
    | (exfalso; revert h; simp [p1nsiPf, h02, h02.symm, hn0, hn2, hn0.symm, hn2.symm])

/-- A triple from a function `Fin 3 → S²` (the standard triple if two values agree). -/
def p1nsiC3 (f : Fin 3 → S2) : p1Conf3 := by
  classical
  exact if h : (f 0, f 1, f 2) ∈ p1Conf3 then ⟨_, h⟩ else p1Std

lemma mem_p1Conf3_of_injective {f : Fin 3 → S2} (hf : Injective f) : (f 0, f 1, f 2) ∈ p1Conf3 :=
  ⟨fun h => absurd (hf h) (by decide), fun h => absurd (hf h) (by decide),
    fun h => absurd (hf h) (by decide)⟩

lemma p1Pt_p1nsiC3 {f : Fin 3 → S2} (hf : Injective f) (i : Fin 3) : p1Pt (p1nsiC3 f) i = f i := by
  rw [p1nsiC3, dif_pos (mem_p1Conf3_of_injective hf)]
  fin_cases i <;> rfl

lemma val_p1nsiC3 {f : Fin 3 → S2} (hf : Injective f) :
    ((p1nsiC3 f : p1Conf3) : S2 × S2 × S2) = (f 0, f 1, f 2) := by
  rw [p1nsiC3, dif_pos (mem_p1Conf3_of_injective hf)]

/-- The triple `P`. -/
def p1nsiP3 (s : Fin 3) : p1Conf3 := p1nsiC3 (p1nsiPf s)

/-- The set of `y` different from the standard points off the position `j(s)`. -/
def p1nsiDom (s : Fin 3) : Set S2 := {y | ∀ i, i ≠ p1nsiJs s → y ≠ pt i}

lemma isOpen_p1nsiDom (s : Fin 3) : IsOpen (p1nsiDom s) := by
  have e : p1nsiDom s = ⋂ i : Fin 3, {y : S2 | i ≠ p1nsiJs s → y ≠ pt i} := by
    ext y
    simp [p1nsiDom]
  rw [e]
  refine isOpen_iInter_of_finite fun i => ?_
  by_cases hi : i = p1nsiJs s
  · simp [hi]
  · simpa [hi] using (isOpen_ne : IsOpen {y : S2 | y ≠ pt i})

lemma p1nsiRf_injective (s : Fin 3) {y : S2} (hy : y ∈ p1nsiDom s) : Injective (p1nsiRf s y) := by
  intro i k h
  by_cases hi : i = p1nsiJs s
  · by_cases hk : k = p1nsiJs s
    · rw [hi, hk]
    · subst hi
      rw [p1nsiRf_Js, p1nsiRf_ne s y hk] at h
      exact absurd h (hy k hk)
  · by_cases hk : k = p1nsiJs s
    · subst hk
      rw [p1nsiRf_Js, p1nsiRf_ne s y hi] at h
      exact absurd h.symm (hy i hi)
    · rw [p1nsiRf_ne s y hi, p1nsiRf_ne s y hk] at h
      exact pt_injective h

/-- The triple `R(y)`: the standard triple with `y` at the position `j(s)`. -/
def p1nsiR3 (s : Fin 3) (y : S2) : p1Conf3 := p1nsiC3 (p1nsiRf s y)

/-- **The moving point from `y`**: `L_s(y) = M_P(M_{R(y)}⁻¹(e_{j(s)}))`. -/
def p1nsiLs (s : Fin 3) (y : S2) : S2 := p1MobOf (p1nsiR3 s y) (p1nsiP3 s) (pt (p1nsiJs s))

/-- **`y*(a)` avoids the standard points off `j(s)`, and `L_s(y*(a)) = k(a)`.** -/
theorem p1nsiLs_Ys (s : Fin 3) {a : ℂ} (ha : a ∈ t4kΛ) :
    p1nsiYs s a ∈ p1nsiDom s ∧ p1nsiLs s (p1nsiYs s a) = p1nsK a := by
  set W := p1nsW s a
  have hdom : p1nsiYs s a ∈ p1nsiDom s := by
    intro i hi e
    have h1 := p1nsW_Ys s a
    rw [e, p1Mob_eval, p1Pt_p1nsW_ne s ha hi, ← p1nsiPf_Js s] at h1
    exact hi (p1nsiPf_injective s h1)
  refine ⟨hdom, ?_⟩
  have hRi := p1nsiRf_injective s hdom
  have hPi := p1nsiPf_injective s
  have hu : (p1MobAut W).φ = p1MobOf (p1nsiR3 s (p1nsiYs s a)) (p1nsiP3 s) := by
    refine p1MobOf_unique _ _ _ fun i => ?_
    rw [p1nsiR3, p1nsiP3, p1Pt_p1nsiC3 hRi, p1Pt_p1nsiC3 hPi, p1MobAut_φ]
    by_cases hi : i = p1nsiJs s
    · subst hi
      rw [p1nsiRf_Js, p1nsW_Ys, p1nsiPf_Js]
    · rw [p1nsiRf_ne s _ hi, p1Mob_eval, p1Pt_p1nsW_ne s ha hi]
  rw [p1nsiLs, ← hu, p1MobAut_φ, p1Mob_eval, p1Pt_p1nsW_Js s ha]

/-- **`k(a) = L_s(y)` forces `y = y*(a)`.** -/
theorem p1nsiYs_of_Ls (s : Fin 3) {a : ℂ} (ha : a ∈ t4kΛ) {y : S2} (hy : y ∈ p1nsiDom s)
    (hk : p1nsK a = p1nsiLs s y) : p1nsiYs s a = y := by
  have hRi := p1nsiRf_injective s hy
  have hPi := p1nsiPf_injective s
  have hu : (p1MobOfAut (p1nsiR3 s y) (p1nsiP3 s)).φ = p1Mob (p1nsW s a) := by
    refine p1Mob_unique _ _ fun i => ?_
    rw [p1MobOfAut_φ]
    by_cases hi : i = p1nsiJs s
    · subst hi
      rw [p1Pt_p1nsW_Js s ha, hk]
      rfl
    · have e : pt i = p1Pt (p1nsiR3 s y) i := by
        rw [p1nsiR3, p1Pt_p1nsiC3 hRi, p1nsiRf_ne s y hi]
      rw [p1Pt_p1nsW_ne s ha hi, e, p1MobOf_eval, p1nsiP3, p1Pt_p1nsiC3 hPi]
  have hW : p1Mob (p1nsW s a) y = -pt 2 := by
    rw [← hu, p1MobOfAut_φ, p1MobOf]
    have e : p1Pt (p1nsiR3 s y) (p1nsiJs s) = y := by
      rw [p1nsiR3, p1Pt_p1nsiC3 hRi, p1nsiRf_Js]
    have h2 := p1MobInv_eval (p1nsiR3 s y) (p1nsiJs s)
    rw [e] at h2
    rw [h2, p1Mob_eval, p1nsiP3, p1Pt_p1nsiC3 hPi, p1nsiPf_Js]
  rw [p1nsiYs, ← hW, p1MobInv_p1Mob]

/-- `y ↦ R(y)` is `C^∞` into `Conf₃` on `p1nsiDom s`. -/
theorem contMDiffAt_p1nsiR3 (s : Fin 3) {y : S2} (hy : y ∈ p1nsiDom s) :
    ContMDiffAt 𝓘(ℝ, E2) p1I3 ∞ (p1nsiR3 s) y := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hv : ContMDiffAt 𝓘(ℝ, E2) p1I3 ∞
      (fun y => (p1nsiRf s y 0, p1nsiRf s y 1, p1nsiRf s y 2)) y := by
    fin_cases s
    · exact contMDiffAt_const.prodMk (contMDiffAt_id.prodMk contMDiffAt_const)
    · exact contMDiffAt_const.prodMk (contMDiffAt_const.prodMk contMDiffAt_id)
    · exact contMDiffAt_const.prodMk (contMDiffAt_const.prodMk contMDiffAt_id)
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_p1nsiDom s).mem_nhds hy] with y' hy'
  exact val_p1nsiC3 (p1nsiRf_injective s hy')

/-- **`L_s` is `C^∞` on `p1nsiDom s`.** -/
theorem contMDiffAt_p1nsiLs (s : Fin 3) {y : S2} (hy : y ∈ p1nsiDom s) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1nsiLs s) y := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
      (fun y => p1MobInv (p1nsiR3 s y) (pt (p1nsiJs s))) y := by
    have hp : ContMDiffAt 𝓘(ℝ, E2) (p1I3.prod 𝓘(ℝ, E2)) ∞
        (fun y => ((p1nsiR3 s y, pt (p1nsiJs s)) : p1Conf3 × S2)) y :=
      (contMDiffAt_p1nsiR3 s hy).prodMk contMDiffAt_const
    have h : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
        ((fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) ∘
          (fun y => ((p1nsiR3 s y, pt (p1nsiJs s)) : p1Conf3 × S2))) y :=
      ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) y (contMDiff_p1MobInv _) hp
    exact h
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
      (fun y => p1Mob (p1nsiP3 s) (p1MobInv (p1nsiR3 s y) (pt (p1nsiJs s)))) y :=
    (contMDiff_p1Mob_left (p1nsiP3 s)).contMDiffAt.comp y h1
  exact h2

end Rec

/-! ## 3. The gluing parameter as a function of the point -/

section Aof

/-- **The gluing parameter from the point**: `a(y) = μ(χ(L_s(y)))`, `μ` a local inverse of
`a ↦ κ(c(a))`. -/
def p1nsiAY (s : Fin 3) (μ : ℂ → ℂ) (y : S2) : ℂ := μ (nodeU_chart (p1nsiLs s y))

/-- `χ(k(a)) = κ(c(a))`. -/
lemma p1nsi_chi_K (a : ℂ) : nodeU_chart (p1nsK a) = t4γLam a :=
  nodeSa_chi_chi_symm _

/-- **`a(y*(a)) = a`** for `a` in the domain of the local inverse. -/
theorem p1nsiAY_Ys (s : Fin 3) {μ : ℂ → ℂ} {S : Set ℂ} (hμ : ∀ a ∈ S, μ (t4γLam a) = a)
    {a : ℂ} (ha : a ∈ t4kΛ) (haS : a ∈ S) : p1nsiAY s μ (p1nsiYs s a) = a := by
  rw [p1nsiAY, (p1nsiLs_Ys s ha).2, p1nsi_chi_K, hμ a haS]

/-- **`y*(a(y)) = y`** where `χ(L_s(y))` lies in the domain of `μ`. -/
theorem p1nsiYs_AY (s : Fin 3) {μ : ℂ → ℂ} {S T : Set ℂ} (hST : S ⊆ t4kΛ) (hμT : MapsTo μ T S)
    (hμ : ∀ κ ∈ T, t4γLam (μ κ) = κ) {y : S2} (hy : y ∈ p1nsiDom s)
    (hL : p1nsiLs s y ≠ -pt 2) (hT : nodeU_chart (p1nsiLs s y) ∈ T) :
    p1nsiAY s μ y ∈ S ∧ p1nsiYs s (p1nsiAY s μ y) = y := by
  have hS : p1nsiAY s μ y ∈ S := hμT hT
  refine ⟨hS, p1nsiYs_of_Ls s (hST hS) hy ?_⟩
  have e : t4γLam (p1nsiAY s μ y) = nodeU_chart (p1nsiLs s y) := hμ _ hT
  rw [p1nsK, ← nodeSa_chi_symm_chi hL, ← e]
  rfl

variable (ψ : OpenPartialHomeomorph S2 E2)

/-- The open set of chart coordinates `λ` on which `a(ψ⁻¹ λ)` is defined and smooth. -/
def p1nsiLam (s : Fin 3) (z : S2) (T : Set ℂ) : Set E2 :=
  {l | l ∈ (extChartAt 𝓘(ℝ, E2) z).target ∧ (extChartAt 𝓘(ℝ, E2) z).symm l ∈ p1nsiDom s ∧
    p1nsiLs s ((extChartAt 𝓘(ℝ, E2) z).symm l) ≠ -pt 2 ∧
    nodeU_chart (p1nsiLs s ((extChartAt 𝓘(ℝ, E2) z).symm l)) ∈ T}

lemma contMDiffAt_p1nsiLs_symm (s : Fin 3) (z : S2) {T : Set ℂ} {l : E2}
    (hl : l ∈ p1nsiLam s z T) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun l => p1nsiLs s ((extChartAt 𝓘(ℝ, E2) z).symm l)) l := by
  have hs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z).symm l :=
    (contMDiffOn_extChartAt_symm z).contMDiffAt ((isOpen_extChartAt_target z).mem_nhds hl.1)
  exact (contMDiffAt_p1nsiLs s hl.2.1).comp l hs

lemma contMDiffAt_p1nsiChiL (s : Fin 3) (z : S2) {T : Set ℂ} {l : E2}
    (hl : l ∈ p1nsiLam s z T) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞
      (fun l => nodeU_chart (p1nsiLs s ((extChartAt 𝓘(ℝ, E2) z).symm l))) l := by
  have hc : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ nodeU_chart
      (p1nsiLs s ((extChartAt 𝓘(ℝ, E2) z).symm l)) :=
    contMDiffAt_holChart (-1) (by norm_num) ((nodeSa_mem_chi_source_iff _).2 hl.2.2.1)
  exact hc.comp l (contMDiffAt_p1nsiLs_symm s z hl)

theorem isOpen_p1nsiLam (s : Fin 3) (z : S2) {T : Set ℂ} (hT : IsOpen T) :
    IsOpen (p1nsiLam s z T) := by
  refine isOpen_iff_mem_nhds.2 fun l hl => ?_
  have hc1 : ContinuousAt (extChartAt 𝓘(ℝ, E2) z).symm l :=
    continuousAt_extChartAt_symm'' hl.1
  have hc2 := (contMDiffAt_p1nsiLs_symm s z hl).continuousAt
  have hc3 := (contMDiffAt_p1nsiChiL s z hl).continuousAt
  have hne : IsOpen {y : S2 | y ≠ -pt 2} := isOpen_ne
  filter_upwards [(isOpen_extChartAt_target z).mem_nhds hl.1,
    hc1.preimage_mem_nhds ((isOpen_p1nsiDom s).mem_nhds hl.2.1),
    hc2.preimage_mem_nhds (hne.mem_nhds hl.2.2.1), hc3.preimage_mem_nhds (hT.mem_nhds hl.2.2.2)]
    with l' h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- **`λ ↦ a(ψ_z⁻¹ λ)` is `C^∞`** on `p1nsiLam`. -/
theorem contDiffOn_p1nsiAE (s : Fin 3) (z : S2) {T : Set ℂ} (hT : IsOpen T) {μ : ℂ → ℂ}
    (hμ : ContDiffOn ℝ ∞ μ T) :
    ContDiffOn ℝ ∞ (fun l => p1nsiAY s μ ((extChartAt 𝓘(ℝ, E2) z).symm l)) (p1nsiLam s z T) := by
  intro l hl
  have hm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ
      (nodeU_chart (p1nsiLs s ((extChartAt 𝓘(ℝ, E2) z).symm l))) :=
    (hμ.contDiffAt (hT.mem_nhds hl.2.2.2)).contMDiffAt
  have h := hm.comp l (contMDiffAt_p1nsiChiL s z hl)
  exact (contMDiffAt_iff_contDiffAt.1 h).contDiffWithinAt

end Aof

/-! ## 4. The gluing parameter as an sc-smooth function on the smooth chart -/

section Exist

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `p1nsiGv` at the chart coordinate of a point `y` of the chart is `M_{p(π)}(ex_id(ξ)(y))`. -/
lemma p1nsiGv_chart (i : Fin A.nd) (p₀ : p1Conf3)
    (x : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0) {y : S2}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) (ncMU (A.center i))).source) :
    p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀ (x, extChartAt 𝓘(ℝ, E2) (ncMU (A.center i)) y) =
      p1Mob (p1nsiCf p₀ x.1) (p1SmEx (p1H0Sec hA δ h0 hmono x.2.1) y) := by
  change p1Mob (p1nsiCf p₀ x.1) (p1SmEx (p1H0Sec hA δ h0 hmono x.2.1)
    (ncMU (p1nsiPt (A := A) i (p1nsiQ (A := A) i (0 + extChartAt 𝓘(ℝ, E2) _ y))))) = _
  rw [p1nsi_pt_Q, (extChartAt 𝓘(ℝ, E2) _).left_inv hy]

/-- **The gluing parameter of a point of the smooth chart is an sc-smooth function**: if at
`(π₀, ξ₀)` the point `y*(a₀)`, read in the open core of the disc `i`, solves
`M_{p(π)}(ex_id(ξ)(y)) = t`, then there are an open `O ∋ (π₀, ξ₀)`, an open `S ∋ a₀` inside
`0 < |a| < 1/2` and `α`, sc-smooth on `O`, with `α(π₀, ξ₀) = a₀`, such that for `(π, ξ) ∈ O`:
`α(π, ξ) ∈ S`, `y*(α(π, ξ))` solves the equation with chart coordinate in the parameter ball
`p1nsiL1` of `ψ_z(y*(a₀))`, and `α(π, ξ)` is the only `a ∈ S` for which `y*(a)` does. -/
theorem p1nsi_exists_aOf (s : Fin 3) {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) (i : Fin A.nd) (t : S2)
    (p₀ : p1Conf3) {x₀ : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0}
    (hx₀t : x₀.1 ∈ (extChartAt p1I3 p₀).target) (hx₀r : ‖x₀.2‖ < p1nsiRad hA δ h0 hmono)
    (hys : p1nsiYs s a₀ ∈ (extChartAt 𝓘(ℝ, E2) (ncMU (A.center i))).source)
    (hyb : extChartAt 𝓘(ℝ, E2) (ncMU (A.center i)) (p1nsiYs s a₀) ∈ p1nsiBall (A := A) i)
    (hsol : p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀
      (x₀, extChartAt 𝓘(ℝ, E2) (ncMU (A.center i)) (p1nsiYs s a₀)) = t) :
    ∃ (O : Set (((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0)) (S : Set ℂ)
      (α : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0 →
        (ScBanach.const ℂ) 0),
      IsOpen O ∧ x₀ ∈ O ∧ IsOpen S ∧ a₀ ∈ S ∧ S ⊆ t4kΛ ∧ α x₀ = a₀ ∧
      (∀ x ∈ O, α x ∈ S ∧ p1nsiYs s (α x) ∈ (extChartAt 𝓘(ℝ, E2) (ncMU (A.center i))).source ∧
        extChartAt 𝓘(ℝ, E2) (ncMU (A.center i)) (p1nsiYs s (α x)) ∈
          p1nsiL1 (A := A) i (extChartAt 𝓘(ℝ, E2) (ncMU (A.center i)) (p1nsiYs s a₀)) ∧
        p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀
          (x, extChartAt 𝓘(ℝ, E2) (ncMU (A.center i)) (p1nsiYs s (α x))) = t) ∧
      (∀ x ∈ O, ∀ a ∈ S, p1nsiYs s a ∈ (extChartAt 𝓘(ℝ, E2) (ncMU (A.center i))).source →
        extChartAt 𝓘(ℝ, E2) (ncMU (A.center i)) (p1nsiYs s a) ∈
          p1nsiL1 (A := A) i (extChartAt 𝓘(ℝ, E2) (ncMU (A.center i)) (p1nsiYs s a₀)) →
        p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀
          (x, extChartAt 𝓘(ℝ, E2) (ncMU (A.center i)) (p1nsiYs s a)) = t → α x = a) ∧
      IsScSmooth (F := ScBanach.const ℂ) O α := by
  set z := ncMU (A.center i)
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set l₁ := ψ (p1nsiYs s a₀)
  obtain ⟨S, T, μ, hSo, hTo, ha₀S, hSΛ, hST, hμT, hμl, hμr, hμs⟩ :=
    t4n_lam_localInv ha₀.1 ha₀.2
  have hSΛ' : S ⊆ t4kΛ := fun a ha => hSΛ a ha
  obtain ⟨O₁, g, hO₁, hx₀O₁, hgx₀, hgsol, hguniq, hgs⟩ :=
    p1nsi_exists_sharp1 hA δ h0 hmono i t p₀ hx₀t hx₀r hyb (p1nsiL1_self i hyb) hsol
  set Λ' := p1nsiLam s z T
  have hΛ'o : IsOpen Λ' := isOpen_p1nsiLam s z hTo
  have hgc : ContinuousOn g O₁ := (hgs 0).continuousOn_base
  set O := O₁ ∩ g ⁻¹' Λ'
  have hO : IsOpen O := hgc.isOpen_inter_preimage hO₁ hΛ'o
  set α : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0 →
      (ScBanach.const ℂ) 0 := fun x => p1nsiAY s μ (ψ.symm (g x))
  -- the base point
  have hY₀ := p1nsiLs_Ys s ha₀
  have hl₁Λ : l₁ ∈ Λ' := by
    refine ⟨ψ.map_source hys, ?_, ?_, ?_⟩
    · change ψ.symm (ψ (p1nsiYs s a₀)) ∈ _
      rw [ψ.left_inv hys]
      exact hY₀.1
    · change p1nsiLs s (ψ.symm (ψ (p1nsiYs s a₀))) ≠ _
      rw [ψ.left_inv hys, hY₀.2]
      exact nodeSa_chi_symm_ne _
    · change nodeU_chart (p1nsiLs s (ψ.symm (ψ (p1nsiYs s a₀)))) ∈ T
      rw [ψ.left_inv hys, hY₀.2, p1nsi_chi_K]
      exact hST ha₀S
  have hx₀O : x₀ ∈ O := ⟨hx₀O₁, by change g x₀ ∈ Λ'; rw [hgx₀]; exact hl₁Λ⟩
  have hαx₀ : α x₀ = a₀ := by
    change p1nsiAY s μ (ψ.symm (g x₀)) = a₀
    rw [hgx₀]
    change p1nsiAY s μ (ψ.symm (ψ (p1nsiYs s a₀))) = a₀
    rw [ψ.left_inv hys]
    exact p1nsiAY_Ys s hμl ha₀ ha₀S
  -- the solution property
  have hsolα : ∀ x ∈ O, α x ∈ S ∧ p1nsiYs s (α x) ∈ ψ.source ∧
      ψ (p1nsiYs s (α x)) ∈ p1nsiL1 (A := A) i l₁ ∧
      p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀ (x, ψ (p1nsiYs s (α x))) = t := by
    intro x hx
    have hl : g x ∈ Λ' := hx.2
    obtain ⟨hαS, hαY⟩ := p1nsiYs_AY s hSΛ' hμT hμr hl.2.1 hl.2.2.1 hl.2.2.2
    have hY : p1nsiYs s (α x) = ψ.symm (g x) := hαY
    rw [hY, ψ.right_inv hl.1]
    exact ⟨hαS, ψ.map_target hl.1, (hgsol x hx.1).1, (hgsol x hx.1).2⟩
  -- uniqueness
  have huα : ∀ x ∈ O, ∀ a ∈ S, p1nsiYs s a ∈ ψ.source →
      ψ (p1nsiYs s a) ∈ p1nsiL1 (A := A) i l₁ →
      p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀ (x, ψ (p1nsiYs s a)) = t → α x = a := by
    intro x hx a haS has hal hGa
    have e := hguniq x hx.1 _ hal hGa
    change p1nsiAY s μ (ψ.symm (g x)) = a
    rw [← e, ψ.left_inv has]
    exact p1nsiAY_Ys s hμl (hSΛ' haS) haS
  -- sc-smoothness
  have hsm : IsScSmooth (F := ScBanach.const ℂ) O α := by
    have hAE := isScSmooth_of_contDiffOn_const_finiteDim (F := ScBanach.const ℂ)
      (p1nsi_isScDomain hΛ'o) (contDiffOn_p1nsiAE s z hTo hμs)
    have hg' : IsScSmooth (F := ScBanach.const E2) O g :=
      IsScSmooth.of_subset (p1nsi_isScDomain hO) inter_subset_left hgs
    exact IsScSmooth.comp (p1nsi_isScDomain hO) (p1nsi_isScDomain hΛ'o) hAE hg'
      fun x hx => hx.2
  exact ⟨O, S, α, hO, hx₀O, hSo, ha₀S, hSΛ', hαx₀, hsolα, huα, hsm⟩

end Exist

/-! ## 5. Witness -/

section Witness

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Witness for `p1nsi_exists_aOf`**: for every `a₀` with `0 < |a₀| < 1/2`, every disc `i`
whose open core contains `y*(a₀)` and every `p₀`, the point `(ψ(p₀), 0)` with
`t = M_{p₀}(y*(a₀))` satisfies the hypotheses on `(π₀, ξ₀)` and `t`. -/
theorem p1nsi_aOf_witness (s : Fin 3) (a₀ : ℂ) (i : Fin A.nd) (p₀ : p1Conf3)
    (hys : p1nsiYs s a₀ ∈ (extChartAt 𝓘(ℝ, E2) (ncMU (A.center i))).source) :
    let x₀ : ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)) 0 :=
      (extChartAt p1I3 p₀ p₀, 0)
    x₀.1 ∈ (extChartAt p1I3 p₀).target ∧ ‖x₀.2‖ < p1nsiRad hA δ h0 hmono ∧
      p1nsiGv hA δ h0 hmono i (p1nsiQ i) 0 p₀
        (x₀, extChartAt 𝓘(ℝ, E2) (ncMU (A.center i)) (p1nsiYs s a₀)) =
          p1Mob p₀ (p1nsiYs s a₀) := by
  intro x₀
  refine ⟨mem_extChartAt_target p₀, ?_, ?_⟩
  · change ‖(0 : (p1H0 hA δ h0 hmono) 0)‖ < _
    rw [norm_zero]
    exact p1nsiRad_pos hA δ h0 hmono
  · rw [p1nsiGv_chart hA δ h0 hmono i p₀ x₀ hys]
    change p1Mob (p1nsiCf p₀ (extChartAt p1I3 p₀ p₀))
      (p1SmEx (p1H0Sec hA δ h0 hmono (0 : (s2SecSc hA δ h0 hmono) 0)) (p1nsiYs s a₀)) = _
    rw [p1nsi_sec_zero]
    have e1 : p1nsiCf p₀ (extChartAt p1I3 p₀ p₀) = p₀ :=
      (extChartAt p1I3 p₀).left_inv (mem_extChartAt_source p₀)
    rw [e1]
    congr 1
    exact p1sm_ex_zero _

/-- `0 < |1/4| < 1/2`. -/
lemma p1nsi_quarter_mem : (1 / 4 : ℂ) ∈ t4kΛ := by
  refine ⟨by norm_num, ?_⟩
  rw [norm_div, norm_one]
  have : ‖(4 : ℂ)‖ = 4 := by simp
  rw [this]
  norm_num

end Witness

end GWMemoir
