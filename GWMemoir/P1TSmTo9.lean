import GWMemoir.P1TSmTo8

/-!
# The charts at `D₁₂₃` and the smooth chart: the section part as a composition

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 (p. 56) and
Lemma 3.17 (p. 72), for the chart map `τ : T → Ψ_sm` of `GWMemoir.P1TSmTo1`, with the cut-off
`β = stdCutoff` of the gluing.

## The section given by the normalized point

At a point `z = (λ, a, η)` of the chart domain with `0 < |a| < 1/2`, let `p(z)` be the triple of
values at the three marked points of the ghost (`p1tsConf c (p1tstMk z)`) and
`Y_z(y) = M_{p(z)}⁻¹ M_c N(p1nsKE a Θ_T(y) A_z(y) Z_z(y))` the normalized point (`p1tsYz`),
`Θ_T = Θ_T(a, κ₀ + λ)`.  If the inputs `X` represent `A_z`, `ι Z_z`, the bump `ρ` is `1` at
`λ(z)` and `⟪y, Y_z(y)⟫ ≥ 2m` for all `y`, then the output blocks of the composition operator
represent the section `y ↦ ex_y⁻¹(Y_z(y))` (**`p1ts_SB_isRep`**).

## On the overlap

At a point `q` of the overlap, `p(q) = τ(q).1` (`p1tst_tau_fst`, `p1tst_ev_eq`) and
`ex_y⁻¹(Y_q(y)) = τ(q).2(y)` (`p1tst_tau_xi_eq_KE`); the margin is `⟪y, Y_q(y)⟫ ≥ 2 p1nsMg`
(`p1ns_inner_ex_ge` with the sup bound of `‖ξ‖ < r'`).  So (**`p1ts_F_eq_xi`**)
`p1nsF g X = τ(q).2` for every margin `0 < m ≤ p1nsMg`.

* `p1tsYS`, `p1tsIP`: the normalized point and the inner product `⟪y, Y⟫` as functions of
  `(a, κ, p, y, A, Z)`; `p1tsYz`: the normalized point at `z`;
* `norm_p1tsKE_z`: `|K| = 1` at the inputs `A_z`, `Z_z`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The normalized point -/

section YS

variable (l : ℂ) (c : p1Conf3)

/-- **The normalized point** `M_p⁻¹ M_c N(p1nsKE a Θ_T(a, κ)(y) A Z)` at
`w = (a, κ, p, y, A, Z)`. -/
def p1tsYS (w : ℂ × ℂ × p1Conf3 × S2 × E3 × E2) : S2 :=
  p1MobInv w.2.2.1 (p1Mob c (retr (p1nsKE stdCutoff w.1 (p1tsThf l (w.1, w.2.1, w.2.2.2.1))
    w.2.2.2.2.1 w.2.2.2.2.2)))

/-- The inner product `⟪y, Y⟫` at `w = (a, κ, p, y, A, Z)`, `Y = p1tsYS w`. -/
def p1tsIP (w : ℂ × ℂ × p1Conf3 × S2 × E3 × E2) : ℝ :=
  inner ℝ ((w.2.2.2.1 : S2) : E3) ((p1tsYS l c w : S2) : E3)

end YS

section Rep

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C)

local notation "DT" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)

/-- **The normalized point at `z = (λ, a, η)`**:
`M_{p(z)}⁻¹ M_c N(p1nsKE a Θ_T(y) A_z(y) Z_z(y))`, `p(z)` the triple of values at the three
marked points of the ghost. -/
def p1tsYz (l κ₀ : ℂ) (c : p1Conf3) (z : DT 0) (y : S2) : S2 :=
  p1tsYS l c (z.1.2 p1nbJ, κ₀ + z.1.1, p1tsConf c (p1tstMk C l κ₀ z), y,
    p1tsAz C hle l κ₀ z y, p1tsZz C hle l κ₀ z y)

/-- `|K| = 1` at the inputs `A_z`, `Z_z`. -/
lemma norm_p1tsKE_z (l κ₀ : ℂ) {z : DT 0} (hΛ : z.1.2 p1nbJ ∈ t4kΛ) (y : S2) :
    ‖p1nsKE stdCutoff (z.1.2 p1nbJ) (p1tsThf l (z.1.2 p1nbJ, κ₀ + z.1.1, y))
      (p1tsAz C hle l κ₀ z y) (p1tsZz C hle l κ₀ z y)‖ = 1 := by
  rw [← p1tsTh_eq_f l hΛ]
  exact norm_p1nsKE isCutoff_stdCutoff hΛ _ (fun y hy => p1nsZeta_neck _ hy) (fun z => rfl) _
    (p1nsAf_far _)

lemma p1tsKE_z_ne_zero (l κ₀ : ℂ) {z : DT 0} (hΛ : z.1.2 p1nbJ ∈ t4kΛ) (y : S2) :
    p1nsKE stdCutoff (z.1.2 p1nbJ) (p1tsThf l (z.1.2 p1nbJ, κ₀ + z.1.1, y))
      (p1tsAz C hle l κ₀ z y) (p1tsZz C hle l κ₀ z y) ≠ 0 := by
  intro h0'
  have := norm_p1tsKE_z C hle l κ₀ hΛ y
  rw [h0', norm_zero] at this
  exact zero_ne_one this

variable {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

/-- **The output blocks represent `ex⁻¹(Y_z)`**: for `0 < |a| < 1/2`, inputs
`X = (λ(z), v₁, v₂, ·)` with `v₁ ~ A_z`, `v₂ ~ ι Z_z`, `ρ(λ(z)) = 1` and `⟪y, Y_z(y)⟫ ≥ 2m` for
all `y`. -/
theorem p1ts_SB_isRep (l κ₀ : ℂ) (c : p1Conf3) (GB : GlueData (p1nsCst E3 As))
    {ρ : (Fin 10 → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1tsLamU l κ₀ c)
    {m : ℝ} (hm : 0 < m) {z : DT 0} (hΛ : z.1.2 p1nbJ ∈ t4kΛ)
    {X : (p1nsX 10 As δs h0s hmonos) 0}
    (hXl : (X.1 : Fin 10 → ℝ) = p1tsLam C l κ₀ z)
    (hX1 : IsRep (A := p1nsCst E3 As) (p1tsAz C hle l κ₀ z) X.2.1)
    (hX2 : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (p1tsZz C hle l κ₀ z y)) X.2.2.1)
    (hρ1 : ρ (p1tsLam C l κ₀ z) = 1)
    (hmar : ∀ y : S2, 2 * m ≤ inner ℝ (y : E3) ((p1tsYz C hle l κ₀ c z y : S2) : E3)) :
    IsRep (fun y : sphere3.S => ncM_exInv y (p1tsYz C hle l κ₀ c z y))
      (p1nsSB GB δs h0s hmonos (p1tsCoefG l κ₀ c As hρ hρs hm) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  filter_upwards [coeFn_p1nsSB GB δs h0s hmonos (p1tsCoefG l κ₀ c As hρ hρs hm) 0 X (i, k),
    ae_all_iff.2 fun l' => p1ns_rec_rep GB hX1 i l',
    ae_all_iff.2 fun l' => p1ns_rec_rep GB hX2 i l'] with p hp h1p h2p
  change (H.val ((p1nsSB GB δs h0s hmonos _ 0 X).1 (i, k)) : ℝ × ℝ → ℝ) p = _
  rw [hp]
  set zc := As.center i
  set ε := As.ε i
  set y := sphere3.discPt zc ε p with hydef
  set Y := p1tsYz C hle l κ₀ c z
  change discCut p * p1tsG l κ₀ c zc ε ρ m k _ =
    discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) y zc y (ncM_exInv y (Y y)))
  by_cases hdc : discCut p = 0
  · rw [hdc, zero_mul, zero_mul]
  have hchi : chiP p = 1 := by
    have e := discCut_mul_chiP p
    have : discCut p * (chiP p - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdc)
  set P := p1nsPt GB δs h0s hmonos 0 (X.1 : Fin 10 → ℝ) (p1nsV X) i p with hPdef
  have hlam : p1tsLamOf P = p1tsLam C l κ₀ z := by
    funext j
    change (X.1 : Fin 10 → ℝ) j * chiP p = _
    rw [hchi, mul_one, hXl]
  have hpt : p1tsPtOf P = p := by
    change (chiP p * (if (0 : Fin 2) = 0 then p.1 else p.2),
      chiP p * (if (1 : Fin 2) = 0 then p.1 else p.2)) = p
    rw [hchi]
    simp
  have hAv : p1tsAOf P = p1tsAz C hle l κ₀ z y := by
    refine p1tsAOf_eq P fun l' => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.1).1 (i, l')) : ℝ × ℝ → ℝ) p = _
    rw [h1p l', hchi, one_mul]
  have hZv : p1tsZOf P = p1tsZz C hle l κ₀ z y := by
    refine p1tsZOf_eq P fun l' => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.2.1).1 (i, l')) : ℝ × ℝ → ℝ) p = _
    rw [h2p l', hchi, one_mul]
  have hdata : p1tsData l κ₀ c zc ε P = (z.1.2 p1nbJ,
      p1tsThf l (z.1.2 p1nbJ, κ₀ + z.1.1, y), p1tsConf c (p1tstMk C l κ₀ z),
      p1nsPl zc ε p, p1tsAz C hle l κ₀ z y, p1tsZz C hle l κ₀ z y) := by
    unfold p1tsData
    rw [hlam, hpt, hAv, hZv, p1tsEnc_symm_lam]
    rfl
  have hKn : ‖p1tsKEd (p1tsData l κ₀ c zc ε P)‖ ^ 2 = 1 := by
    rw [hdata]
    change ‖p1nsKE stdCutoff (z.1.2 p1nbJ) (p1tsThf l (z.1.2 p1nbJ, κ₀ + z.1.1, y))
      (p1tsAz C hle l κ₀ z y) (p1tsZz C hle l κ₀ z y)‖ ^ 2 = 1
    rw [norm_p1tsKE_z C hle l κ₀ hΛ y, one_pow]
  have hYf : p1tsYg stdCutoff c (p1tsData l κ₀ c zc ε P) = Y y := by
    rw [hdata]
    rfl
  have hhemi : Y y ∈ ncM_hemi y := by
    change 0 < inner ℝ (show S2 from y).1 ((Y y : S2) : E3)
    exact lt_of_lt_of_le (by linarith) (hmar y)
  have hInd : 2 * m ≤ p1tsInd c zc (p1tsData l κ₀ c zc ε P) := by
    unfold p1tsInd
    rw [hYf, hdata]
    exact hmar y
  have hval : crd k (p1tsXg stdCutoff c zc (p1tsData l κ₀ c zc ε P)) =
      crd k (tangentCoordChange 𝓘(ℝ, E2) y zc y (ncM_exInv y (Y y))) := by
    have e := p1ns_tcc_exInv zc (p1nsPl zc ε p) hhemi
    unfold p1tsXg
    rw [hYf, hdata]
    exact congrArg (crd k) e.symm
  unfold p1tsG p1tsGt
  rw [hpt, hchi, hlam, hρ1, hKn, p1nsRK_one (by norm_num), p1nsSig_one hm hInd, hval]
  ring

end Rep

/-! ## 2. The identity on the overlap -/

section Id

variable {C : NTChart sphTree2 ntCentre2} {hle : P1NBLe C} {hβ : IsCutoff stdCutoff}
  {l : ℂ} {Λ₀ : Set ℂ} {hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}} {κ₀ : ℂ} {c : p1Conf3} {r ρ : ℝ}
  {hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r}
  {hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r}
  {hE : P1TripObjE0 C} {h1 : ∀ j, (ntA2 C).s0 j = 1} {hΛo : IsOpen Λ₀} {hκ : κ₀ ∈ Λ₀}
  {hρ : 0 < ρ}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hT : p1t1Ob C hle hβ hΛ κ₀ ρ hR ⊆ ⋃ i, Ob i}
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦT" => p1tstT C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- **The triple of values of a point of the overlap is the `Conf₃` component of `τ`.** -/
lemma p1ts_conf_tau {q : (ΦT).O} (hq : q ∈ p1nstV ΦT Φs) :
    p1tsConf c (p1tstMk C l κ₀ q.down.1) = (p1nstTau ΦT Φs q).1 :=
  p1tsConf_eq c ((p1tst_tau_fst hr' hrR' h₂ hq).trans (p1tst_ev_eq C hle l κ₀ c q.down.1))

/-- **On the overlap the normalized point is the normalized map**, and the section part of `τ`
is `ex⁻¹` of it. -/
theorem p1ts_Yz_tau {q : (ΦT).O} (hq : q ∈ p1nstV ΦT Φs) :
    q.down.1.1.2 p1nbJ ∈ t4kΛ ∧ ∀ y : S2,
      p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau ΦT Φs q)).1 y =
        ncM_exInv y (p1tsYz C hle l κ₀ c q.down.1 y) ∧
      p1tsYz C hle l κ₀ c q.down.1 y ∈ ncM_hemi y := by
  have hζ1 : ∀ y : S2, 1 / 2 ≤ p1nsHt y →
      p1nsZeta p1nsChit (p1tstEta q) (Sum.inl y) =
        tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (p1tstEta q (Sum.inl y)) :=
    fun y hy => p1nsZeta_neck _ hy
  have hζ2 : ∀ z : S2, p1nsZeta p1nsChit (p1tstEta q) (Sum.inr z) = p1tstEta q (Sum.inr z) :=
    fun z => rfl
  have hAf : ∀ y : S2, p1nsHt y ≤ 4 / 5 →
      p1nsAf (p1tstEta q) y = incD y (p1tstEta q (Sum.inl y)) :=
    fun y hy => p1nsAf_far _ hy
  obtain ⟨ha0, hxi⟩ := p1tst_tau_xi_eq_KE hr' hrR' h₂ hq hζ1 hζ2 hAf
  have hΛ' : q.down.1.1.2 p1nbJ ∈ t4kΛ := p1tst_mem_t4kΛ q ha0
  have hY : ∀ y : S2, p1tsYz C hle l κ₀ c q.down.1 y =
      p1MobInv (p1nstTau ΦT Φs q).1 (p1Mob c (retr (p1nsKE stdCutoff (p1tstX q).1.1
        (p1tsTh l (p1tstX q).1.1 (p1tstK q) y)
        (p1nsAf (p1tstEta q) (p1tsTh l (p1tstX q).1.1 (p1tstK q) y))
        (nodeSec_G stdCutoff (p1tstX q).1.1 (p1nsZeta p1nsChit (p1tstEta q))
          (p1tsTh l (p1tstX q).1.1 (p1tstK q) y))))) := by
    intro y
    unfold p1tsYz p1tsYS
    simp only
    rw [p1ts_conf_tau hr' hrR' h₂ hq, ← p1tsTh_eq_f l hΛ']
    rfl
  refine ⟨hΛ', fun y => ⟨by rw [hxi y, hY y], ?_⟩⟩
  rw [hY y]
  exact p1tst_KE_hemi hr' hrR' h₂ hq hζ1 hζ2 hAf y

/-- **On the overlap the composition operator gives the section part of the chart map**: for
`q ∈ V`, `X = (λ(q), v₁, v₂, ·)` with `v₁ ~ A_q`, `v₂ ~ ι Z_q` and `ρ(λ(q)) = 1`,
`p1nsF g X = τ(q).2`, for every margin `0 < m ≤ p1nsMg`. -/
theorem p1ts_F_eq_xi (GB : GlueData (p1nsCst E3 As))
    {ρb : (Fin 10 → ℝ) → ℝ} (hρb : ContDiff ℝ ∞ ρb) (hρs : tsupport ρb ⊆ p1tsLamU l κ₀ c)
    {m : ℝ} (hm : 0 < m) (hmM : m ≤ p1nsMg As r') {q : (ΦT).O} (hq : q ∈ p1nstV ΦT Φs)
    {X : (p1nsX 10 As δs h0s hmonos) 0}
    (hXl : (X.1 : Fin 10 → ℝ) = p1tsLam C l κ₀ q.down.1)
    (hX1 : IsRep (A := p1nsCst E3 As) (p1tsAz C hle l κ₀ q.down.1) X.2.1)
    (hX2 : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (p1tsZz C hle l κ₀ q.down.1 y))
      X.2.2.1)
    (hρ1 : ρb (p1tsLam C l κ₀ q.down.1) = 1) :
    p1nsF hAs GB δs h0s hmonos (p1tsCoefG l κ₀ c As hρb hρs hm) X =
      (p1ssXi hAs δs h0s hmonos (p1nstTau ΦT Φs q)).1 := by
  obtain ⟨hΛ', hY⟩ := p1ts_Yz_tau hr' hrR' h₂ (c := c) hq
  set ξ := p1ssXi hAs δs h0s hmonos (p1nstTau ΦT Φs q) with hξdef
  set η := p1H0Sec hAs δs h0s hmonos ξ.1 with hηdef
  obtain ⟨hηc, hηr⟩ := p1H0Sec_spec hAs δs h0s hmonos ξ.1
  have hξn : ‖ξ.1.1‖ < r' := p1ss_xi_lt _
  have hmar : ∀ y : S2,
      2 * m ≤ inner ℝ (y : E3) ((p1tsYz C hle l κ₀ c q.down.1 y : S2) : E3) := by
    intro y
    have hYex : ncM_ex ⟨y, η y⟩ = p1tsYz C hle l κ₀ c q.down.1 y := by
      rw [(hY y).1]
      exact ncM_ex_exInv (hY y).2
    have hinc : ‖incD y (η y)‖ ≤ p1IncK As * r' :=
      (p1_incD_sup_bound hηc hηr y).trans
        (mul_le_mul_of_nonneg_left hξn.le (p1IncK_nonneg As))
    have h2 := p1ns_inner_ex_ge y (η y) hinc
    rw [hYex, ← two_p1nsMg] at h2
    have h3 : 2 * m ≤ 2 * p1nsMg As r' := mul_le_mul_of_nonneg_left hmM (by norm_num)
    linarith
  have hrep := p1ts_SB_isRep C hle l κ₀ c GB hρb hρs hm hΛ' hXl hX1 hX2 hρ1 hmar
  have e : (fun y : sphere3.S => ncM_exInv y (p1tsYz C hle l κ₀ c q.down.1 y)) = η :=
    funext fun y => ((hY y).1).symm
  have hrep' : IsRep η (p1nsSB GB δs h0s hmonos (p1tsCoefG l κ₀ c As hρb hρs hm) 0 X) := by
    rw [← e]
    exact hrep
  have hmem : p1nsSB GB δs h0s hmonos (p1tsCoefG l κ₀ c As hρb hρs hm) 0 X = ξ.1.1 :=
    p1ns_isRep_unique hrep' hηr
  have hsec : p1nsSB GB δs h0s hmonos (p1tsCoefG l κ₀ c As hρb hρs hm) 0 X ∈
      sectionSpace As δs h0s hmonos := by
    rw [hmem]
    exact ξ.1.2
  apply Subtype.ext
  rw [p1nsF_coe_of_mem hAs GB δs h0s hmonos _ hsec, hmem]

end Id

end GWMemoir
