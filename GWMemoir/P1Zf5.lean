import GWMemoir.P1GlGl31

/-!
# The change of centre with a finite-dimensional parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.12 and
Theorem 5.7 (pp. 107, 164–169: the composition with smooth functions on `H^{3+m,δ_m}`), §3.1
(p. 66: the section spaces `H^{3,δ₀}(S², u*TS²)` at smooth maps `u`) and Lemmas 3.14–3.17
(pp. 72–75), for genus `0`, three marked points and `Q = S²` with the radial local addition.

Let `u₀, u : S² → S²` be smooth and `F(l, q)` a family of maps `S² → S²`, `C^∞` in `(l, q)` for
`l` in an open set `Λ ⊆ ℝ⁸`.  The change of centre with parameter is

  `(l, η) ↦ η'`,   `η'(y) = ex_{u(y)}⁻¹(F(l, ex(u₀(y), η(y))))`,

defined where `F(l, ex(u₀(y), η(y)))` lies in the open hemisphere of `u(y)`.  It is realized near a
point `(l₀, v₀)` by an sc-smooth map on `ℝ⁸ ⊕ H^{3,δ₀}(S², u₀*TS²)`, with values in
`H^{3,δ₀}(S², u*TS²)`, through the composition operator of `GWMemoir.P1NSmTo5` with the section
`y ↦ ι_{u₀ y} η(y)` of `S² × ℝ³` as input (`p1g29Mi`).

* `p1zfT u₀ F (l, y, A) = F(l, N(u₀(y) + A))`, `N` the radial retraction; `P1zfFam Λ F`: the
  smoothness of the family;
* `p1zfG`, **`contDiff_p1zfG`**, `p1zfCoef`: the coefficients;
* **`p1zf_SB_isRep`**: the output blocks represent `η'`;
* `p1zfX`, **`isScSmooth_p1zfX`**: the input of a point `(l, v)`;
* **`p1zf_param`**: the local statement at `(l₀, v₀)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The family of maps -/

/-- The parameters. -/
abbrev P1zfL := Fin 8 → ℝ

/-- **A family of maps `S² → S²`, smooth in the parameter `l ∈ Λ` and the point.** -/
def P1zfFam (Λ : Set P1zfL) (F : P1zfL → S2 → S2) : Prop :=
  ∀ l ∈ Λ, ∀ q, ContMDiffAt (𝓘(ℝ, P1zfL).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
    (fun w : P1zfL × S2 => F w.1 w.2) (l, q)

section T

variable (u₀ : S2 → S2) (F : P1zfL → S2 → S2)

/-- The target point `F(l, N(u₀(y) + A))`. -/
def p1zfT (w : P1zfL × S2 × E3) : S2 := F w.1 (retr ((u₀ w.2.1 : E3) + w.2.2))

variable {u₀ F}

lemma contMDiffAt_p1zfT {Λ : Set P1zfL} (hF : P1zfFam Λ F)
    (hu₀ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₀) {w : P1zfL × S2 × E3} (hl : w.1 ∈ Λ)
    (hK : (u₀ w.2.1 : E3) + w.2.2 ≠ 0) :
    ContMDiffAt (𝓘(ℝ, P1zfL).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E3))) 𝓘(ℝ, E2) ∞ (p1zfT u₀ F) w := by
  have hy : ContMDiffAt (𝓘(ℝ, P1zfL).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E3))) 𝓘(ℝ, E2) ∞
      (fun w : P1zfL × S2 × E3 => w.2.1) w := contMDiffAt_fst.comp w contMDiffAt_snd
  have hA : ContMDiffAt (𝓘(ℝ, P1zfL).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E3))) 𝓘(ℝ, E3) ∞
      (fun w : P1zfL × S2 × E3 => w.2.2) w := contMDiffAt_snd.comp w contMDiffAt_snd
  have hc : ContMDiffAt (𝓘(ℝ, P1zfL).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E3))) 𝓘(ℝ, E3) ∞
      (fun w : P1zfL × S2 × E3 => ((u₀ w.2.1 : S2) : E3)) w :=
    (contMDiff_coe_sphere (n := 2)).contMDiffAt.comp w (hu₀.contMDiffAt.comp w hy)
  have hR : ContMDiffAt (𝓘(ℝ, P1zfL).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E3))) 𝓘(ℝ, E2) ∞
      (fun w : P1zfL × S2 × E3 => retr ((u₀ w.2.1 : E3) + w.2.2)) w :=
    (ncM_contMDiffAt_retr hK).comp w (hc.add hA)
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, P1zfL).prod 𝓘(ℝ, E2))
    (g := fun w : P1zfL × S2 => F w.1 w.2)
    (f := fun w : P1zfL × S2 × E3 => (w.1, retr ((u₀ w.2.1 : E3) + w.2.2))) w (hF _ hl _)
    (contMDiffAt_fst.prodMk hR)

lemma p1zf_add_ne (q : S2) (v : E2) : (q : E3) + incD q v ≠ 0 := ncM_lift_ne_zero q v

lemma p1zfT_ex (l : P1zfL) (y : S2) (v : E2) :
    p1zfT u₀ F (l, y, incD (u₀ y) v) = F l (ncM_localAddition.ex ⟨u₀ y, v⟩) := rfl

end T

/-! ## 2. The coefficients -/

section Coef

variable (u₀ : S2 → S2) (F : P1zfL → S2 → S2) (z : S2) (ε : ℝ) (u : sphere3.S → S2)
  (ρ : P1zfL → ℝ) (m : ℝ)

/-- The point `(l, y, A)` read from a point of the coefficients. -/
def p1zfW (P : P1nsPS) : P1zfL × S2 × E3 := (p1nsLamOf P, p1g14Y z ε P, p1nsAOf P)

/-- The vector `u₀(y) + A` at a point of the coefficients. -/
abbrev p1zfK (P : P1nsPS) : E3 := (u₀ (p1g14Y z ε P) : E3) + p1nsAOf P

/-- The inner product `⟪u(y), T⟫`, read through the chart at `u(z)`. -/
def p1zfIn (P : P1nsPS) : ℝ :=
  inner ℝ (s2Inc (u z) (p1g14Xu z ε u P)) ((p1zfT u₀ F (p1zfW z ε P) : S2) : E3)

/-- The factor of the coefficient after `χ(p)`. -/
def p1zfGt (k : Fin (Module.finrank ℝ E2)) (P : P1nsPS) : ℝ :=
  ρ (p1nsLamOf P) * (p1nsRK (‖p1zfK u₀ z ε P‖ ^ 2) * (p1nsSig m (p1zfIn u₀ F z ε u P) *
    crd k (p1g6T (u z) (p1g14Xu z ε u P, ((p1zfT u₀ F (p1zfW z ε P) : S2) : E3)))))

/-- **The coefficient** in the disc of centre `z` and scale `ε`. -/
def p1zfG (k : Fin (Module.finrank ℝ E2)) (P : P1nsPS) : ℝ :=
  chiP (p1nsPtOf P) * p1zfGt u₀ F z ε u ρ m k P

lemma p1zfG_zero (k : Fin (Module.finrank ℝ E2)) : p1zfG u₀ F z ε u ρ m k 0 = 0 := by
  rw [p1zfG, map_zero, chiP_zero, zero_mul]

lemma contMDiff_p1zfW : ContMDiff 𝓘(ℝ, P1nsPS) (𝓘(ℝ, P1zfL).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E3))) ∞
    (p1zfW z ε) := fun P =>
  p1nsLamOf.contDiff.contMDiff.contMDiffAt.prodMk ((contMDiff_p1g14Y z ε P).prodMk
    p1nsAOf.contDiff.contMDiff.contMDiffAt)

variable {u₀ F z ε u ρ m}

/-- **The factor after `χ(p)` is `C^∞` on `p1g14O`.** -/
theorem contDiffOn_p1zfGt {Λ : Set P1zfL} (hF : P1zfFam Λ F)
    (hu₀ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₀) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ Λ) (hm : 0 < m) (k : Fin (Module.finrank ℝ E2)) :
    ContDiffOn ℝ ∞ (p1zfGt u₀ F z ε u ρ m k) (p1g14O z ε u) := by
  intro P hPO
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h1 : p1nsLamOf P ∈ tsupport ρ
  swap
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact p1ns_eventually_zero p1nsLamOf.continuous.continuousAt h1 _
  have hU : (p1zfW z ε P).1 ∈ Λ := hρs h1
  have hW := contMDiff_p1zfW z ε P
  have hKm : ContMDiffAt 𝓘(ℝ, P1nsPS) 𝓘(ℝ, E3) ∞ (p1zfK u₀ z ε) P :=
    ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp P
      (hu₀.contMDiffAt.comp P (contMDiff_p1g14Y z ε P))).add
      p1nsAOf.contDiff.contMDiff.contMDiffAt
  have hK : ContDiffAt ℝ ∞ (p1zfK u₀ z ε) P := contMDiffAt_iff_contDiffAt.1 hKm
  have hKc : ContinuousAt (fun P => ‖p1zfK u₀ z ε P‖ ^ 2) P := (hK.continuousAt.norm).pow 2
  by_cases h2 : ‖p1zfK u₀ z ε P‖ ^ 2 ∈ tsupport p1nsRK
  swap
  · have e := p1ns_eventually_zero hKc h2 (fun P => p1nsSig m (p1zfIn u₀ F z ε u P) *
      crd k (p1g6T (u z) (p1g14Xu z ε u P, ((p1zfT u₀ F (p1zfW z ε P) : S2) : E3))))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1zfGt]
    rw [show p1nsRK (‖p1zfK u₀ z ε P'‖ ^ 2) * _ = 0 from hP', mul_zero]
  have hK0 : p1zfK u₀ z ε P ≠ 0 := by
    intro h0
    have := tsupport_p1nsRK h2
    rw [h0, norm_zero] at this
    norm_num at this
  have hT := (contMDiffAt_p1zfT hF hu₀ hU hK0).comp P hW
  have hTc : ContDiffAt ℝ ∞ (fun P => ((p1zfT u₀ F (p1zfW z ε P) : S2) : E3)) P :=
    ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp P hT).contDiffAt
  have hX := contDiffAt_p1g14Xu hu hPO
  have hIn : ContDiffAt ℝ ∞ (p1zfIn u₀ F z ε u) P :=
    ((contDiff_s2Inc (u z)).contDiffAt.comp P hX).inner ℝ hTc
  by_cases h3 : p1zfIn u₀ F z ε u P ∈ tsupport (p1nsSig m)
  swap
  · have e := p1ns_eventually_zero hIn.continuousAt h3
      (fun P => crd k (p1g6T (u z) (p1g14Xu z ε u P, ((p1zfT u₀ F (p1zfW z ε P) : S2) : E3))))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [e] with P' hP'
    rw [p1zfGt, show p1nsSig m (p1zfIn u₀ F z ε u P') * _ = 0 from hP', mul_zero, mul_zero]
  have hI0 : p1zfIn u₀ F z ε u P ≠ 0 := (lt_of_lt_of_le hm (tsupport_p1nsSig hm h3)).ne'
  have hT6 : ContDiffAt ℝ ∞ (p1g6T (u z))
      (p1g14Xu z ε u P, ((p1zfT u₀ F (p1zfW z ε P) : S2) : E3)) := contDiffAt_p1g6T (u z) hI0
  have hO : ContDiffAt ℝ ∞
      (fun P => p1g6T (u z) (p1g14Xu z ε u P, ((p1zfT u₀ F (p1zfW z ε P) : S2) : E3))) P :=
    hT6.comp (f := fun P => (p1g14Xu z ε u P, ((p1zfT u₀ F (p1zfW z ε P) : S2) : E3))) P
      (hX.prodMk hTc)
  have hρP : ContDiffAt ℝ ∞ (fun P => ρ (p1nsLamOf P)) P :=
    (hρ.comp p1nsLamOf.contDiff).contDiffAt
  have hKP : ContDiffAt ℝ ∞ (fun P => p1nsRK (‖p1zfK u₀ z ε P‖ ^ 2)) P :=
    contDiff_p1nsRK.contDiffAt.comp P (hK.norm_sq ℝ)
  have hIP : ContDiffAt ℝ ∞ (fun P => p1nsSig m (p1zfIn u₀ F z ε u P)) P :=
    (contDiff_p1nsSig m).contDiffAt.comp P hIn
  exact hρP.mul (hKP.mul (hIP.mul ((crdL k).contDiff.contDiffAt.comp P hO)))

/-- **The coefficient is `C^∞`** when the discs of `z` lie in the chart of `S²` at `u(z)`, for a
smooth `ρ` supported in `Λ` and `m > 0`. -/
theorem contDiff_p1zfG {Λ : Set P1zfL} (hF : P1zfFam Λ F)
    (hu₀ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₀) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ Λ) (hm : 0 < m)
    (hD : ∀ p ∈ KP, u (sphere3.discPt z ε p) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source)
    (k : Fin (Module.finrank ℝ E2)) : ContDiff ℝ ∞ (p1zfG u₀ F z ε u ρ m k) :=
  s2_contDiff_mul_of_closed (K := p1nsPtOf ⁻¹' KP) (contDiff_chiP.comp p1nsPtOf.contDiff)
    (fun _ hP => chiP_eq_zero hP) (isClosed_KP.preimage p1nsPtOf.continuous)
    (isOpen_p1g14O hu.continuous) (fun _ hP => hD _ hP) (contDiffOn_p1zfGt hF hu₀ hu hρ hρs hm k)

/-- **The coefficients** on an atlas of `sphere3` whose discs lie in the charts for `u`. -/
def p1zfCoef {Λ : Set P1zfL} (hF : P1zfFam Λ F)
    (hu₀ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₀) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (As : SectionAtlas (E := E2) sphere3 ncMU)
    (hD : DiscsInChartsAt u As) (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ Λ)
    (hm : 0 < m) : P1nsCoef As 8 where
  g i k := p1zfG u₀ F (As.center i) (As.ε i) u ρ m k
  cd i k := contDiff_p1zfG hF hu₀ hu hρ hρs hm (hD i) k
  g0 i k := p1zfG_zero u₀ F (As.center i) (As.ε i) u ρ m k

end Coef

/-! ## 3. The output blocks -/

section Rep

variable {u₀ u : S2 → S2} {F : P1zfL → S2 → S2} {ρ : P1zfL → ℝ} {m : ℝ} {Λ : Set P1zfL}
  (hF : P1zfFam Λ F)
  (hu₀ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₀) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hDu : DiscsInChartsAt u As)
  (GB : GlueData (p1nsCst E3 As)) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ Λ) (hm : 0 < m)

/-- **The output blocks represent `ex_u⁻¹ ∘ F(l, ex(u₀, η))`.** -/
theorem p1zf_SB_isRep {X : (p1nsX 8 As δ h0 hmono) 0} {η : Section E2 sphere3}
    (hX1 : IsRep (A := p1nsCst E3 As) (fun y => incD (u₀ y) (η y)) X.2.1)
    (hρ1 : ρ (X.1 : Fin 8 → ℝ) = 1)
    (hmar : ∀ y : S2, 2 * m ≤ inner ℝ ((u y : S2) : E3)
      ((F (X.1 : Fin 8 → ℝ) (ncM_localAddition.ex ⟨u₀ y, η y⟩) : S2) : E3)) :
    IsRep (A := reAtlasD u As hDu)
      (p1g6Eta u fun y => F (X.1 : Fin 8 → ℝ) (ncM_localAddition.ex ⟨u₀ y, η y⟩))
      (p1nsSB GB δ h0 hmono (p1zfCoef hF hu₀ hu As hDu hρ hρs hm) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  filter_upwards [coeFn_p1nsSB GB δ h0 hmono (p1zfCoef hF hu₀ hu As hDu hρ hρs hm) 0 X (i, k),
    ae_all_iff.2 fun l => p1ns_rec_rep GB hX1 i l] with p hp h1p
  change (H.val ((p1nsSB GB δ h0 hmono _ 0 X).1 (i, k)) : ℝ × ℝ → ℝ) p = _
  rw [hp]
  set z := As.center i
  set ε := As.ε i
  set y := sphere3.discPt z ε p with hydef
  set T : S2 → S2 := fun y => F (X.1 : Fin 8 → ℝ) (ncM_localAddition.ex ⟨u₀ y, η y⟩) with hTdef
  change discCut p * p1zfG u₀ F z ε u ρ m k _ =
    discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) (u y) (u z) (u y) (ncM_exInv (u y) (T y)))
  by_cases hdc : discCut p = 0
  · rw [hdc, zero_mul, zero_mul]
  have hchi : chiP p = 1 := by
    have e := discCut_mul_chiP p
    have : discCut p * (chiP p - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdc)
  have hpK : p ∈ KP := by
    by_contra hpK
    rw [chiP_eq_zero hpK] at hchi
    exact zero_ne_one hchi
  have hsrc : u y ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source := hDu i p hpK
  set P := p1nsPt GB δ h0 hmono 0 (X.1 : Fin 8 → ℝ) (p1nsV X) i p with hPdef
  have hlam : p1nsLamOf P = (X.1 : Fin 8 → ℝ) := by
    funext j
    change (X.1 : Fin 8 → ℝ) j * chiP p = _
    rw [hchi, mul_one]
  have hpt : p1nsPtOf P = p := by
    change (chiP p * (if (0 : Fin 2) = 0 then p.1 else p.2),
      chiP p * (if (1 : Fin 2) = 0 then p.1 else p.2)) = p
    rw [hchi]
    simp
  have hAv : p1nsAOf P = incD (u₀ y) (η y) := by
    refine p1nsAOf_eq P fun l => ?_
    change (H.val ((p1nsRecOp GB δ h0 hmono 0 X.2.1).1 (i, l)) : ℝ × ℝ → ℝ) p = _
    rw [h1p l, hchi, one_mul]
  have hY : p1g14Y z ε P = y := by
    unfold p1g14Y; rw [hpt]; rfl
  have hKn : 1 / 2 ≤ ‖p1zfK u₀ z ε P‖ ^ 2 := by
    change 1 / 2 ≤ ‖((u₀ (p1g14Y z ε P) : S2) : E3) + p1nsAOf P‖ ^ 2
    rw [hY, hAv, norm_add_sq_real, inner_incD, norm_eq_of_mem_sphere]
    nlinarith [sq_nonneg ‖incD (u₀ y) (η y)‖]
  have hT : p1zfT u₀ F (p1zfW z ε P) = T y := by
    unfold p1zfW
    rw [hlam, hY, hAv]
    rfl
  have hX : p1g14Xu z ε u P = extChartAt 𝓘(ℝ, E2) (u z) (u y) := by
    unfold p1g14Xu; rw [hY]
  have hIn : p1zfIn u₀ F z ε u P = inner ℝ ((u y : S2) : E3) ((T y : S2) : E3) := by
    unfold p1zfIn; rw [hX, hT, p1g6_s2Inc_chart hsrc]
  have hhemi : T y ∈ ncM_hemi (u y) := by
    change 0 < inner ℝ ((u y : S2) : E3) ((T y : S2) : E3)
    exact lt_of_lt_of_le (by linarith) (hmar y)
  have hval : crd k (p1g6T (u z) (p1g14Xu z ε u P, ((p1zfT u₀ F (p1zfW z ε P) : S2) : E3))) =
      crd k (tangentCoordChange 𝓘(ℝ, E2) (u y) (u z) (u y) (ncM_exInv (u y) (T y))) := by
    rw [hX, hT, p1g6T_eq hsrc hhemi]
  have hInd : 2 * m ≤ p1zfIn u₀ F z ε u P := by rw [hIn]; exact hmar y
  unfold p1zfG p1zfGt
  rw [hpt, hchi, hlam, hρ1, p1nsRK_one hKn, p1nsSig_one hm hInd, hval]
  ring

/-- **The map into the model represents `ex_u⁻¹ ∘ F(l, ex(u₀, η))`**, a continuous section. -/
theorem p1zf_F_isRep {X : (p1nsX 8 As δ h0 hmono) 0} {η : Section E2 sphere3}
    (hX1 : IsRep (A := p1nsCst E3 As) (fun y => incD (u₀ y) (η y)) X.2.1)
    (hρ1 : ρ (X.1 : Fin 8 → ℝ) = 1)
    (hTc : Continuous fun y : S2 => F (X.1 : Fin 8 → ℝ) (ncM_localAddition.ex ⟨u₀ y, η y⟩))
    (hmar : ∀ y : S2, 2 * m ≤ inner ℝ ((u y : S2) : E3)
      ((F (X.1 : Fin 8 → ℝ) (ncM_localAddition.ex ⟨u₀ y, η y⟩) : S2) : E3)) :
    IsContSection (X := sphere3) u
        (p1g6Eta u fun y => F (X.1 : Fin 8 → ℝ) (ncM_localAddition.ex ⟨u₀ y, η y⟩)) ∧
      IsRep (A := reAtlasD u As hDu)
        (p1g6Eta u fun y => F (X.1 : Fin 8 → ℝ) (ncM_localAddition.ex ⟨u₀ y, η y⟩))
        (p1g14F hu hDu GB δ h0 hmono (p1zfCoef hF hu₀ hu As hDu hρ hρs hm) X).1 := by
  have hhemi : ∀ y, F (X.1 : Fin 8 → ℝ) (ncM_localAddition.ex ⟨u₀ y, η y⟩) ∈ ncM_hemi (u y) :=
    fun y => lt_of_lt_of_le (by linarith) (hmar y)
  have hc := p1g6_isContSection hu.continuous hTc hhemi
  have hr := p1zf_SB_isRep hF hu₀ hu hDu GB hρ hρs hm hX1 hρ1 hmar
  have hmem : p1g14SB hu hDu GB δ h0 hmono (p1zfCoef hF hu₀ hu As hDu hρ hρs hm) 0 X ∈
      sectionSpace (p1g14C hu As hDu δ h0 hmono).A (p1g14C hu As hDu δ h0 hmono).δ
        (p1g14C hu As hDu δ h0 hmono).h0 (p1g14C hu As hDu δ h0 hmono).hmono :=
    Submodule.le_topologicalClosure _ ⟨_, hc, fun _ _ hxy => absurd hxy (notMem_empty _), hr⟩
  refine ⟨hc, ?_⟩
  have e : (p1g14F hu hDu GB δ h0 hmono (p1zfCoef hF hu₀ hu As hDu hρ hρs hm) X).1 =
      p1g14SB hu hDu GB δ h0 hmono (p1zfCoef hF hu₀ hu As hDu hρ hρs hm) 0 X :=
    (p1g14F_val hu hDu GB δ h0 hmono _ X).trans (p1g10Pr_fix _ hmem)
  exact e.symm ▸ hr

end Rep

/-! ## 4. The input -/

section Input

variable {u₀ : S2 → S2} (hu₀ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₀)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hD₀ : DiscsInChartsAt u₀ As)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The space `ℝ⁸ ⊕ H^{3,δ₀}(S², u₀*TS²)` of the points `(l, v)`. -/
abbrev p1zfEp : ScBanach := (ScBanach.const P1zfL).prod (p1g14C hu₀ As hD₀ δ h0 hmono).W

/-- **The input of a point `(l, v)`**: `(l, ι_{u₀} v, 0, 0)`. -/
def p1zfX (x : (p1zfEp hu₀ hD₀ δ h0 hmono) 0) : (p1nsX 8 As δ h0 hmono) 0 :=
  (x.1, p1g29Mi hu₀ As hD₀ δ h0 hmono 0 x.2.1, 0, 0)

theorem isScSmooth_p1zfX : IsScSmooth univ (p1zfX hu₀ hD₀ δ h0 hmono) := by
  have hOd : IsScDomain (p1zfEp hu₀ hD₀ δ h0 hmono) univ := isScDomain_univ _
  have hfst : IsScSmooth (E := p1zfEp hu₀ hD₀ δ h0 hmono) (F := ScBanach.const P1zfL) univ
      (Prod.fst) :=
    (ScBanach.fstOp (ScBanach.const P1zfL) (p1g14C hu₀ As hD₀ δ h0 hmono).W).isScSmooth hOd
  have hsnd : IsScSmooth (E := p1zfEp hu₀ hD₀ δ h0 hmono)
      (F := (p1g14C hu₀ As hD₀ δ h0 hmono).W) univ (Prod.snd) :=
    (ScBanach.sndOp (ScBanach.const P1zfL) (p1g14C hu₀ As hD₀ δ h0 hmono).W).isScSmooth hOd
  have hNx := IsScSmooth.comp hOd (isScDomain_univ _)
    ((p1g31In (p1g14C hu₀ As hD₀ δ h0 hmono)).isScSmooth (isScDomain_univ _)) hsnd
    (mapsTo_univ _ _)
  have hMx := IsScSmooth.comp hOd (isScDomain_univ _)
    ((p1g29Mi hu₀ As hD₀ δ h0 hmono).isScSmooth (isScDomain_univ _)) hNx (mapsTo_univ _ _)
  have hz : IsScSmooth (E := p1zfEp hu₀ hD₀ δ h0 hmono)
      (F := blocks (p1nsCst E3 As) δ h0 hmono) univ fun _ => 0 :=
    isScSmooth_const_of_mem_smooth hOd (zero_mem _)
  exact hfst.scPair hOd (hMx.scPair hOd (hz.scPair hOd hz))

end Input

/-! ## 5. The local statement -/

section Local

variable {u₀ u : S2 → S2} {F : P1zfL → S2 → S2} {Λ : Set P1zfL}
  (hu₀ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u₀) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hD₀ : DiscsInChartsAt u₀ As)
  (hDu : DiscsInChartsAt u As) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The map `y ↦ F(l, ex(u₀(y), ξ_v(y)))` of a point `(l, v)`. -/
def p1zfU (F : P1zfL → S2 → S2) (x : (p1zfEp hu₀ hD₀ δ h0 hmono) 0) (y : S2) : S2 :=
  F (x.1 : P1zfL) (ncM_localAddition.ex ⟨u₀ y, p1g20Sec (p1g14C hu₀ As hD₀ δ h0 hmono) x.2 y⟩)

variable {hu₀ hD₀ δ h0 hmono} in
lemma p1zf_continuous_incD (v : (p1g14C hu₀ As hD₀ δ h0 hmono).W 0) :
    Continuous fun y : S2 =>
      incD (u₀ y) (p1g20Sec (p1g14C hu₀ As hD₀ δ h0 hmono) v y) :=
  p1g10_continuous_incD hu₀.continuous
    (p1g20Sec_spec (p1g14C hu₀ As hD₀ δ h0 hmono) v).1

/-- **The change of centre with a parameter, near a point.**  Let `F(l, ·)` be a smooth family for
`l` in the open set `Λ`, `l₀ ∈ Λ`, and let `F(l₀, ex(u₀(y), ξ_{v₀}(y)))` lie in the hemisphere of
`u(y)` for every `y`.  There are an sc-smooth map `Φ` on `ℝ⁸ ⊕ H^{3,δ₀}(S², u₀*TS²)` with values in
`H^{3,δ₀}(S², u*TS²)` and an open `U ∋ (l₀, v₀)` such that for `(l, v) ∈ U` the map
`y ↦ F(l, ex(u₀(y), ξ_v(y)))` stays in the hemispheres of `u` and `Φ(l, v)` represents its section
along `u`. -/
theorem p1zf_param (hΛ : IsOpen Λ) (hF : P1zfFam Λ F)
    {x₀ : (p1zfEp hu₀ hD₀ δ h0 hmono) 0} (hl₀ : (x₀.1 : P1zfL) ∈ Λ)
    (hh₀ : ∀ y, p1zfU hu₀ hD₀ δ h0 hmono F x₀ y ∈ ncM_hemi (u y)) :
    ∃ Φ : (p1zfEp hu₀ hD₀ δ h0 hmono) 0 → (p1g14C hu As hDu δ h0 hmono).W 0,
      IsScSmooth univ Φ ∧ ∃ U : Set ((p1zfEp hu₀ hD₀ δ h0 hmono) 0), IsOpen U ∧ x₀ ∈ U ∧
        ∀ x ∈ U, (x.1 : P1zfL) ∈ Λ ∧
          (∀ y, p1zfU hu₀ hD₀ δ h0 hmono F x y ∈ ncM_hemi (u y)) ∧
          IsContSection (X := sphere3) u (p1g6Eta u (p1zfU hu₀ hD₀ δ h0 hmono F x)) ∧
          IsRep (A := reAtlasD u As hDu) (p1g6Eta u (p1zfU hu₀ hD₀ δ h0 hmono F x)) (Φ x).1 := by
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  set C₀ := p1g14C hu₀ As hD₀ δ h0 hmono with hC₀
  -- the inner product with the centre
  set IP : P1zfL × S2 × E3 → ℝ := fun w =>
    inner ℝ ((u w.2.1 : S2) : E3) ((p1zfT u₀ F w : S2) : E3) with hIPdef
  have hIPc : ∀ w : P1zfL × S2 × E3, w.1 ∈ Λ → (u₀ w.2.1 : E3) + w.2.2 ≠ 0 →
      ContinuousAt IP w := fun w hl hK => by
    have h1 : Continuous fun w : P1zfL × S2 × E3 => ((u w.2.1 : S2) : E3) :=
      continuous_subtype_val.comp (hu.continuous.comp (continuous_fst.comp continuous_snd))
    have h2 : ContinuousAt (fun w : P1zfL × S2 × E3 => ((p1zfT u₀ F w : S2) : E3)) w :=
      continuous_subtype_val.continuousAt.comp (contMDiffAt_p1zfT hF hu₀ hl hK).continuousAt
    exact h1.continuousAt.inner h2
  set a : (C₀.W 0) → S2 → E3 := fun v y => incD (u₀ y) (p1g20Sec C₀ v y) with hadef
  have hac : ∀ v, Continuous (a v) := fun v => p1zf_continuous_incD v
  have hIPx : ∀ (x : (p1zfEp hu₀ hD₀ δ h0 hmono) 0) y, IP (x.1, y, a x.2 y) =
      inner ℝ ((u y : S2) : E3) ((p1zfU hu₀ hD₀ δ h0 hmono F x y : S2) : E3) := fun x y => rfl
  have hTc : ∀ x : (p1zfEp hu₀ hD₀ δ h0 hmono) 0, (x.1 : P1zfL) ∈ Λ →
      Continuous (p1zfU hu₀ hD₀ δ h0 hmono F x) := fun x hx => by
    refine continuous_iff_continuousAt.2 fun y => ?_
    have h1 : ContinuousAt (p1zfT u₀ F) ((x.1 : P1zfL), y, a x.2 y) :=
      (contMDiffAt_p1zfT hF hu₀ hx (p1zf_add_ne _ _)).continuousAt
    have h2 : Continuous fun y : S2 => ((x.1 : P1zfL), y, a x.2 y) :=
      continuous_const.prodMk (continuous_id.prodMk (hac x.2))
    exact ContinuousAt.comp (g := p1zfT u₀ F)
      (f := fun y : S2 => ((x.1 : P1zfL), y, a x.2 y)) h1 h2.continuousAt
  -- the margin at `x₀`
  set f₀ : S2 → P1zfL × S2 × E3 := fun y => ((x₀.1 : P1zfL), y, a x₀.2 y) with hf₀def
  have hf₀ : Continuous f₀ := continuous_const.prodMk (continuous_id.prodMk (hac x₀.2))
  have hIPc₀ : ∀ y, ContinuousAt IP (f₀ y) := fun y => hIPc _ hl₀ (p1zf_add_ne _ _)
  have hIPf : Continuous fun y => IP (f₀ y) := continuous_iff_continuousAt.2 fun y =>
    ContinuousAt.comp (g := IP) (hIPc₀ y) hf₀.continuousAt
  obtain ⟨m₀, hm₀, hmar₀⟩ : ∃ m > 0, ∀ y : S2, 2 * m ≤ IP (f₀ y) := by
    obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hIPf.continuousOn
    have h0 : 0 < IP (f₀ y₀) := hh₀ y₀
    refine ⟨_ / 2, half_pos h0, fun y => ?_⟩
    have := hy₀ (mem_univ y)
    simp only [mem_ofPred_eq] at this
    linarith
  -- the bump of the parameters
  set l₀ : P1zfL := x₀.1 with hl₀def
  obtain ⟨R₁, hR₁, hR₁s⟩ := Metric.isOpen_iff.1 hΛ l₀ hl₀
  let ρb : ContDiffBump l₀ := ⟨R₁ / 4, R₁ / 2, by positivity, by linarith⟩
  have hρ : ContDiff ℝ ∞ (ρb : P1zfL → ℝ) := ρb.contDiff (n := ⊤)
  have hρs : tsupport (ρb : P1zfL → ℝ) ⊆ Λ := by
    rw [ρb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change R₁ / 2 < R₁; linarith)).trans hR₁s
  have hm' : 0 < m₀ / 2 := half_pos hm₀
  set g := p1zfCoef hF hu₀ hu As hDu hρ hρs hm'
  refine ⟨fun x => p1g14F hu hDu GB δ h0 hmono g (p1zfX hu₀ hD₀ δ h0 hmono x),
    (isScSmooth_p1g14F hu hDu GB δ h0 hmono g).comp (isScDomain_univ _) (isScDomain_univ _)
      (isScSmooth_p1zfX hu₀ hD₀ δ h0 hmono) (mapsTo_univ _ _), ?_⟩
  -- uniform continuity on the compact set of the data at `x₀`
  have hU := (isCompact_range hf₀).uniformContinuousAt_of_continuousAt IP
    (by rintro _ ⟨y, rfl⟩; exact hIPc₀ y) (Metric.dist_mem_uniformity hm₀)
  obtain ⟨δu, hδu, hδ⟩ := Metric.mem_uniformity_dist.1 hU
  set K : ℝ := |p1g10K C₀.hu C₀.A C₀.hA| + 1 with hKdef
  have hK : 0 < K := by positivity
  set U : Set ((p1zfEp hu₀ hD₀ δ h0 hmono) 0) :=
    {x | dist (x.1 : P1zfL) l₀ < min (R₁ / 4) δu} ∩ {x | ‖x.2 - x₀.2‖ < δu / K} with hUdef
  refine ⟨U, (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
    (isOpen_lt ((continuous_snd.sub continuous_const).norm) continuous_const), ⟨?_, ?_⟩,
    fun x hx => ?_⟩
  · rw [mem_ofPred_eq, dist_self]; positivity
  · rw [mem_ofPred_eq, sub_self, norm_zero]; positivity
  obtain ⟨hxl, hxv⟩ := hx
  have hxl' : dist (x.1 : P1zfL) l₀ < min (R₁ / 4) δu := hxl
  have hxv' : ‖x.2 - x₀.2‖ < δu / K := hxv
  have hρ1 : (ρb : P1zfL → ℝ) (x.1 : P1zfL) = 1 :=
    ρb.one_of_mem_closedBall (Metric.mem_closedBall.2 (hxl'.trans_le (min_le_left _ _)).le)
  have hxΛ : (x.1 : P1zfL) ∈ Λ := hR₁s (Metric.mem_ball.2 (by
    have := hxl'.trans_le (min_le_left _ _); linarith))
  have hav : ∀ y, dist (a x₀.2 y) (a x.2 y) < δu := fun y => by
    have e : a x.2 y - a x₀.2 y = incD (u₀ y) (p1g20Sec C₀ (x.2 - x₀.2) y) := by
      rw [p1g20Sec_sub]
      exact (map_sub (incD (u₀ y)) _ _).symm
    rw [dist_comm, dist_eq_norm, e]
    have h1 := p1g10_incD_le C₀.hu C₀.hA (p1g20Sec_spec C₀ (x.2 - x₀.2)).1
      (p1g20Sec_spec C₀ (x.2 - x₀.2)).2 y
    have h2 : ‖(x.2 - x₀.2).1‖ < δu / K := hxv'
    refine (h1.trans (mul_le_mul_of_nonneg_right (?_ : _ ≤ K) (norm_nonneg _))).trans_lt ?_
    · rw [hKdef]; linarith [le_abs_self (p1g10K C₀.hu C₀.A C₀.hA)]
    · rw [lt_div_iff₀ hK] at h2; linarith
  have hmar : ∀ y : S2, 2 * (m₀ / 2) ≤
      inner ℝ ((u y : S2) : E3) ((p1zfU hu₀ hD₀ δ h0 hmono F x y : S2) : E3) := fun y => by
    have hdist : dist (f₀ y) ((x.1 : P1zfL), y, a x.2 y) < δu := by
      rw [Prod.dist_eq, Prod.dist_eq]
      refine max_lt ?_ (max_lt ?_ (hav y))
      · rw [dist_comm]; exact hxl'.trans_le (min_le_right _ _)
      · change dist y y < δu
        rw [dist_self]; exact hδu
    have hu' := hδ hdist (mem_range_self y)
    have h0y := hmar₀ y
    change dist (IP (f₀ y)) (IP ((x.1 : P1zfL), y, a x.2 y)) < m₀ at hu'
    rw [Real.dist_eq] at hu'
    have hlt := (abs_lt.1 hu').2
    rw [← hIPx x y]
    linarith
  have hX1 : IsRep (A := p1nsCst E3 As) (fun y => incD (u₀ y) (p1g20Sec C₀ x.2 y))
      (p1zfX hu₀ hD₀ δ h0 hmono x).2.1 :=
    p1g29Mi_isRep hu₀ As hD₀ δ h0 hmono (p1g20Sec_spec C₀ x.2).2
  obtain ⟨hc, hr⟩ := p1zf_F_isRep hF hu₀ hu hDu GB hρ hρs hm'
    (X := p1zfX hu₀ hD₀ δ h0 hmono x) hX1 hρ1 (hTc x hxΛ) hmar
  exact ⟨hxΛ, fun y => lt_of_lt_of_le (by linarith) (hmar y), hc, hr⟩

end Local

end GWMemoir
