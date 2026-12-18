import GWMemoir.P1CSmTo13
import GWMemoir.P1TSmTo12

/-!
# The corner charts and the smooth chart: the section part as a composition

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 (p. 56) and
Lemma 3.17 (p. 72), for the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`, with the cut-off
`β = stdCutoff` of the gluing.

## The section given by the normalized point

At `x = ((a₁, a₂), x')` with `0 < |a₁|, |a₂| < 1/2`, let `p(x)` be the triple of values at the
marked points (`p1csConf κ τ (p1cevLin C τ x)`) and
`Y_x(y) = M_{p(x)}⁻¹ M_κ N(p1csKE a₁ Θ_C(y) A_x(y) Z₁(y) Z₂(y))` the normalized point (`p1csYz`).
If the inputs `X` represent `A_x`, `ι Z₁`, `ι Z₂`, the bump `ρ` is `1` at `λ(x)` and
`⟪y, Y_x(y)⟫ ≥ 2m` for all `y`, then the output blocks of the composition operator represent
`y ↦ ex_y⁻¹(Y_x(y))` (**`p1cs_SB_isRep`**).

## On the overlap

At a point `q` of the overlap, `p(q) = τ_C(q).1` (`p1cst_tau_fst`) and
`ex_y⁻¹(Y_q(y)) = τ_C(q).2(y)` (`p1cst_tau_xi_eq_KE` with `p1csKz_eq`), with margin
`⟪y, Y_q(y)⟫ ≥ 2 p1nsMg` (**`p1cs_Yz_tau`**).  So (**`p1cs_F_eq_xi`**) `p1nsF g X = τ_C(q).2`
for every margin `0 < m ≤ p1nsMg`.

* `p1csYS`, `p1csIP`: the normalized point and `⟪y, Y⟫` as functions of
  `(a₁, a₂, p, y, A, Z₁, Z₂)`;
* `norm_p1csKE_z`: `|K| = 1` at the inputs.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The normalized point -/

/-- The points `(a₁, a₂, p, y, A, Z₁, Z₂)`. -/
abbrev P1csW := ℂ × ℂ × p1Conf3 × S2 × E3 × E2 × E2

section YS

variable (τ : Equiv.Perm (Fin 3)) (κ : p1Conf3)

/-- **The normalized point** `M_p⁻¹ M_κ N(p1csKE a₁ Θ_C(a₂)(y) A Z₁ Z₂)` at
`w = (a₁, a₂, p, y, A, Z₁, Z₂)`. -/
def p1csYS (w : P1csW) : S2 :=
  p1MobInv w.2.2.1 (p1Mob κ (retr (p1csKE stdCutoff w.1 (p1csTh τ w.2.1 w.2.2.2.1)
    w.2.2.2.2.1 w.2.2.2.2.2.1 w.2.2.2.2.2.2)))

/-- The inner product `⟪y, Y⟫` at `w = (a₁, a₂, p, y, A, Z₁, Z₂)`, `Y = p1csYS w`. -/
def p1csIP (w : P1csW) : ℝ :=
  inner ℝ ((w.2.2.2.1 : S2) : E3) ((p1csYS τ κ w : S2) : E3)

end YS

section Rep

variable (C : NTChart chain3 ntCentre3) (τ : Equiv.Perm (Fin 3)) (κ : p1Conf3)

local notation "DC" => parDom (ℂ × ℂ) (ntEuSc C)

/-- **The normalized point at `x = ((a₁, a₂), x')`**:
`M_{p(x)}⁻¹ M_κ N(p1csKE a₁ Θ_C(y) A_x(y) Z₁(y) Z₂(y))`. -/
def p1csYz (x : DC 0) (y : S2) : S2 :=
  p1csYS τ κ (x.1.1, x.1.2, p1csConf κ τ (p1cevLin C τ x), y, p1csAz C τ x y,
    p1csZ1z C τ x y, p1csZ2z C τ x y)

/-- `|K| = 1` at the inputs. -/
lemma norm_p1csKE_z {x : DC 0} (ha : x.1 ∈ t4kΛ ×ˢ t4kΛ) (y : S2) :
    ‖p1csKE stdCutoff x.1.1 (p1csTh τ x.1.2 y) (p1csAz C τ x y) (p1csZ1z C τ x y)
      (p1csZ2z C τ x y)‖ = 1 :=
  norm_p1csKz isCutoff_stdCutoff ha.1 ha.2 _ _

lemma p1csKE_z_ne_zero {x : DC 0} (ha : x.1 ∈ t4kΛ ×ˢ t4kΛ) (y : S2) :
    p1csKE stdCutoff x.1.1 (p1csTh τ x.1.2 y) (p1csAz C τ x y) (p1csZ1z C τ x y)
      (p1csZ2z C τ x y) ≠ 0 := by
  intro h0'
  have := norm_p1csKE_z C τ ha y
  rw [h0', norm_zero] at this
  exact zero_ne_one this

variable {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

/-- **The output blocks represent `ex⁻¹(Y_x)`**: for `0 < |a₁|, |a₂| < 1/2`, inputs
`X = (λ(x), v₁, v₂, v₃)` with `v₁ ~ A_x`, `v₂ ~ ι Z₁`, `v₃ ~ ι Z₂`, `ρ(λ(x)) = 1` and
`⟪y, Y_x(y)⟫ ≥ 2m` for all `y`. -/
theorem p1cs_SB_isRep (GB : GlueData (p1nsCst E3 As))
    {ρ : (Fin 10 → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1csLamU κ τ)
    {m : ℝ} (hm : 0 < m) {x : DC 0} (ha : x.1 ∈ t4kΛ ×ˢ t4kΛ)
    {X : (p1nsX 10 As δs h0s hmonos) 0}
    (hXl : (X.1 : Fin 10 → ℝ) = p1csLam C τ x)
    (hX1 : IsRep (A := p1nsCst E3 As) (p1csAz C τ x) X.2.1)
    (hX2 : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (p1csZ1z C τ x y)) X.2.2.1)
    (hX3 : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (p1csZ2z C τ x y)) X.2.2.2)
    (hρ1 : ρ (p1csLam C τ x) = 1)
    (hmar : ∀ y : S2, 2 * m ≤ inner ℝ (y : E3) ((p1csYz C τ κ x y : S2) : E3)) :
    IsRep (fun y : sphere3.S => ncM_exInv y (p1csYz C τ κ x y))
      (p1nsSB GB δs h0s hmonos (p1csCoefG κ τ As hρ hρs hm) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  filter_upwards [coeFn_p1nsSB GB δs h0s hmonos (p1csCoefG κ τ As hρ hρs hm) 0 X (i, k),
    ae_all_iff.2 fun l' => p1ns_rec_rep GB hX1 i l',
    ae_all_iff.2 fun l' => p1ns_rec_rep GB hX2 i l',
    ae_all_iff.2 fun l' => p1ns_rec_rep GB hX3 i l'] with p hp h1p h2p h3p
  change (H.val ((p1nsSB GB δs h0s hmonos _ 0 X).1 (i, k)) : ℝ × ℝ → ℝ) p = _
  rw [hp]
  set zc := As.center i
  set ε := As.ε i
  set y := sphere3.discPt zc ε p with hydef
  set Y := p1csYz C τ κ x
  change discCut p * p1csG κ τ zc ε ρ m k _ =
    discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) y zc y (ncM_exInv y (Y y)))
  by_cases hdc : discCut p = 0
  · rw [hdc, zero_mul, zero_mul]
  have hchi : chiP p = 1 := by
    have e := discCut_mul_chiP p
    have : discCut p * (chiP p - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdc)
  set P := p1nsPt GB δs h0s hmonos 0 (X.1 : Fin 10 → ℝ) (p1nsV X) i p with hPdef
  have hlam : p1tsLamOf P = p1csLam C τ x := by
    funext j
    change (X.1 : Fin 10 → ℝ) j * chiP p = _
    rw [hchi, mul_one, hXl]
  have hpt : p1tsPtOf P = p := by
    change (chiP p * (if (0 : Fin 2) = 0 then p.1 else p.2),
      chiP p * (if (1 : Fin 2) = 0 then p.1 else p.2)) = p
    rw [hchi]
    simp
  have hAv : p1tsAOf P = p1csAz C τ x y := by
    refine p1tsAOf_eq P fun l' => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.1).1 (i, l')) : ℝ × ℝ → ℝ) p = _
    rw [h1p l', hchi, one_mul]
  have hZv : p1tsZOf P = p1csZ1z C τ x y := by
    refine p1tsZOf_eq P fun l' => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.2.1).1 (i, l')) : ℝ × ℝ → ℝ) p = _
    rw [h2p l', hchi, one_mul]
  have hZ2v : p1csZ2Of P = p1csZ2z C τ x y := by
    refine p1csZ2Of_eq P fun l' => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.2.2).1 (i, l')) : ℝ × ℝ → ℝ) p = _
    rw [h3p l', hchi, one_mul]
  have hdata : p1csData κ τ zc ε P = (x.1.1, p1csTh τ x.1.2 y,
      p1csConf κ τ (p1cevLin C τ x), p1nsPl zc ε p, p1csAz C τ x y, p1csZ1z C τ x y,
      p1csZ2z C τ x y) := by
    unfold p1csData
    rw [hlam, hpt, hAv, hZv, hZ2v, p1csEnc_symm_lam]
    rfl
  have hKn : ‖p1csKd stdCutoff (p1csData κ τ zc ε P)‖ ^ 2 = 1 := by
    rw [hdata]
    change ‖p1csKE stdCutoff x.1.1 (p1csTh τ x.1.2 y) (p1csAz C τ x y) (p1csZ1z C τ x y)
      (p1csZ2z C τ x y)‖ ^ 2 = 1
    rw [norm_p1csKE_z C τ ha y, one_pow]
  have hYf : p1csYg stdCutoff κ (p1csData κ τ zc ε P) = Y y := by
    rw [hdata]
    rfl
  have hhemi : Y y ∈ ncM_hemi y := by
    change 0 < inner ℝ (show S2 from y).1 ((Y y : S2) : E3)
    exact lt_of_lt_of_le (by linarith) (hmar y)
  have hInd : 2 * m ≤ p1csInd κ zc (p1csData κ τ zc ε P) := by
    unfold p1csInd
    rw [hYf, hdata]
    exact hmar y
  have hval : crd k (p1csXg stdCutoff κ zc (p1csData κ τ zc ε P)) =
      crd k (tangentCoordChange 𝓘(ℝ, E2) y zc y (ncM_exInv y (Y y))) := by
    have e := p1ns_tcc_exInv zc (p1nsPl zc ε p) hhemi
    unfold p1csXg
    rw [hYf, hdata]
    exact congrArg (crd k) e.symm
  unfold p1csG p1csGt
  rw [hpt, hchi, hlam, hρ1, hKn, p1nsRK_one (by norm_num), p1nsSig_one hm hInd, hval]
  ring

end Rep

/-! ## 2. The identity on the overlap -/

section Id

variable {C : NTChart chain3 ntCentre3} {h1 : ∀ j, C.A.s0 j = 1} {hL : C.L = p1NLoc}
  {hβ : IsCutoff stdCutoff} {κ : p1Conf3} {r : ℝ} {hR : P1coRad C κ r}
  {hD : P1csgRad C r} {τ : Equiv.Perm (Fin 3)}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hC : p1cuOb C hβ hR τ ⊆ ⋃ i, Ob i}
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦC" => p1cstT C h1 hL hβ hR hD τ hC (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- **The triple of values of a point of the overlap is the `Conf₃` component of `τ_C`.** -/
lemma p1cs_conf_tau {q : (ΦC).O} (hq : q ∈ p1nstV ΦC Φs) :
    p1csConf κ τ (p1cevLin C τ q.down.1) = (p1nstTau ΦC Φs q).1 :=
  p1csConf_eq κ τ (p1cst_tau_fst hr' hrR' h₂ hq)

/-- `Θ_C` of a point of the overlap is `M_{W(a₂)}`. -/
lemma p1cst_th_eq (q : (ΦC).O) (ha₁ : (p1cstQ q).1.1.1 ≠ 0) (ha₂ : (p1cstQ q).1.1.2 ≠ 0)
    (y : S2) : p1cstTh q ha₁ ha₂ y = p1csTh τ q.down.1.1.2 y := by
  change p1Mob (p1cstW τ ha₁ (p1co_half₁ _) ha₂ (p1co_half₂ _)) y = _
  rw [p1cstW_eq_csW]
  rfl

/-- **On the overlap the normalized point is the normalized map**, and the section part of
`τ_C` is `ex⁻¹` of it. -/
theorem p1cs_Yz_tau {q : (ΦC).O} (hq : q ∈ p1nstV ΦC Φs) :
    q.down.1.1 ∈ t4kΛ ×ˢ t4kΛ ∧ ∀ y : S2,
      p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau ΦC Φs q)).1 y =
        ncM_exInv y (p1csYz C τ κ q.down.1 y) ∧
      p1csYz C τ κ q.down.1 y ∈ ncM_hemi y := by
  have hAf : ∀ y : S2, p1nsHt y ≤ 4 / 5 →
      p1csAf (p1cstEta q) y = incD y (p1cstEta q (NTSph.comp chain3.k 0 y)) :=
    fun y hy => p1csAf_far _ hy
  obtain ⟨ha₁, ha₂, hxi⟩ := p1cst_tau_xi_eq_KE hr' hrR' h₂ hq hAf
  have hΛ : q.down.1.1 ∈ t4kΛ ×ˢ t4kΛ :=
    ⟨p1cst_mem_t4kΛ₁ q ha₁, p1cst_mem_t4kΛ₂ q ha₂⟩
  have hY : ∀ y : S2, p1csYz C τ κ q.down.1 y =
      p1MobInv (p1nstTau ΦC Φs q).1 (p1Mob κ (retr (p1cstKq q ha₁ ha₂ (p1csAf (p1cstEta q))
        y))) := by
    intro y
    unfold p1csYz p1csYS
    simp only
    rw [p1cs_conf_tau hr' hrR' h₂ hq]
    unfold p1cstKq
    rw [p1cst_th_eq q ha₁ ha₂ y]
    unfold p1csAz p1csZ1z p1csZ2z
    rw [p1csKz_eq isCutoff_stdCutoff hΛ.1, ← p1cgSc_eq_S hΛ.1]
    rfl
  refine ⟨hΛ, fun y => ⟨by rw [hxi y, hY y], ?_⟩⟩
  rw [hY y]
  obtain ⟨ha₁', ha₂', hh⟩ := p1cst_KE_hemi hr' hrR' h₂ hq hAf
  exact hh y

/-- **The margin on the overlap**: `⟪y, Y_q(y)⟫ ≥ 2 p1nsMg` for `q ∈ V`. -/
theorem p1cs_mar_tau {q : (ΦC).O} (hq : q ∈ p1nstV ΦC Φs) (y : S2) :
    2 * p1nsMg As r' ≤ inner ℝ (y : E3) ((p1csYz C τ κ q.down.1 y : S2) : E3) := by
  obtain ⟨-, hY⟩ := p1cs_Yz_tau hr' hrR' h₂ hq
  set ξ := p1ssXi hAs δs h0s hmonos (p1nstTau ΦC Φs q) with hξdef
  set η := p1H0Sec hAs δs h0s hmonos ξ.1 with hηdef
  obtain ⟨hηc, hηr⟩ := p1H0Sec_spec hAs δs h0s hmonos ξ.1
  have hYex : ncM_ex ⟨y, η y⟩ = p1csYz C τ κ q.down.1 y := by
    rw [(hY y).1]
    exact ncM_ex_exInv (hY y).2
  have hinc : ‖incD y (η y)‖ ≤ p1IncK As * r' :=
    (p1_incD_sup_bound hηc hηr y).trans
      (mul_le_mul_of_nonneg_left (p1ss_xi_lt _).le (p1IncK_nonneg As))
  have h2 := p1ns_inner_ex_ge y (η y) hinc
  rw [hYex, ← two_p1nsMg] at h2
  exact h2

/-- **On the overlap the composition operator gives the section part of the chart map**: for
`q ∈ V`, `X = (λ(q), v₁, v₂, v₃)` with `v₁ ~ A_q`, `v₂ ~ ι Z₁`, `v₃ ~ ι Z₂` and `ρ(λ(q)) = 1`,
`p1nsF g X = τ_C(q).2`, for every margin `0 < m ≤ p1nsMg`. -/
theorem p1cs_F_eq_xi (GB : GlueData (p1nsCst E3 As))
    {ρb : (Fin 10 → ℝ) → ℝ} (hρb : ContDiff ℝ ∞ ρb) (hρs : tsupport ρb ⊆ p1csLamU κ τ)
    {m : ℝ} (hm : 0 < m) (hmM : m ≤ p1nsMg As r') {q : (ΦC).O} (hq : q ∈ p1nstV ΦC Φs)
    {X : (p1nsX 10 As δs h0s hmonos) 0}
    (hXl : (X.1 : Fin 10 → ℝ) = p1csLam C τ q.down.1)
    (hX1 : IsRep (A := p1nsCst E3 As) (p1csAz C τ q.down.1) X.2.1)
    (hX2 : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (p1csZ1z C τ q.down.1 y)) X.2.2.1)
    (hX3 : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (p1csZ2z C τ q.down.1 y)) X.2.2.2)
    (hρ1 : ρb (p1csLam C τ q.down.1) = 1) :
    p1nsF hAs GB δs h0s hmonos (p1csCoefG κ τ As hρb hρs hm) X =
      (p1ssXi hAs δs h0s hmonos (p1nstTau ΦC Φs q)).1 := by
  obtain ⟨hΛ, hY⟩ := p1cs_Yz_tau hr' hrR' h₂ hq
  set ξ := p1ssXi hAs δs h0s hmonos (p1nstTau ΦC Φs q) with hξdef
  set η := p1H0Sec hAs δs h0s hmonos ξ.1 with hηdef
  obtain ⟨-, hηr⟩ := p1H0Sec_spec hAs δs h0s hmonos ξ.1
  have hmar : ∀ y : S2, 2 * m ≤ inner ℝ (y : E3) ((p1csYz C τ κ q.down.1 y : S2) : E3) :=
    fun y => le_trans (mul_le_mul_of_nonneg_left hmM (by norm_num))
      (p1cs_mar_tau hr' hrR' h₂ hq y)
  have hrep := p1cs_SB_isRep C τ κ GB hρb hρs hm hΛ hXl hX1 hX2 hX3 hρ1 hmar
  have e : (fun y : sphere3.S => ncM_exInv y (p1csYz C τ κ q.down.1 y)) = η :=
    funext fun y => ((hY y).1).symm
  have hrep' : IsRep η (p1nsSB GB δs h0s hmonos (p1csCoefG κ τ As hρb hρs hm) 0 X) := by
    rw [← e]
    exact hrep
  have hmem : p1nsSB GB δs h0s hmonos (p1csCoefG κ τ As hρb hρs hm) 0 X = ξ.1.1 :=
    p1ns_isRep_unique hrep' hηr
  have hsec : p1nsSB GB δs h0s hmonos (p1csCoefG κ τ As hρb hρs hm) 0 X ∈
      sectionSpace As δs h0s hmonos := by
    rw [hmem]
    exact ξ.1.2
  apply Subtype.ext
  rw [p1nsF_coe_of_mem hAs GB δs h0s hmonos _ hsec, hmem]

end Id

end GWMemoir
