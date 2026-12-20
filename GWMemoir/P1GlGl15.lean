import GWMemoir.P1GlGl14

/-!
# The one-node chart into the model at a smooth centre: the section and the map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), §3.1 (p. 66: the section spaces at smooth maps), for genus `0`, three marked points and
`Q = S²`; continued from `GWMemoir.P1GlGl14`.

## The centre

For a smooth `u : S² → S²` and an atlas `As` of `sphere3` at `u = id` whose discs lie in the
charts for `u` (`DiscsInChartsAt u As`), `p1g14C` is the smooth centre with map `u`, the atlas
`As` read as an atlas of `u` (`reAtlasD`) and given weights.  The inputs of the composition
operator (`p1ns_exists_inputs`) are blocks of the constant atlases with the discs of `As`, so
the output blocks are blocks of the model at this centre without a change of atlas.

## The section

At `x = (a, η)` with `0 < |a| < 1/2` the glued point at `y` is
`T_x(y) = M_c N(p1nsKE a Θ_a(y) A_x(y) Z_x(y))` (`p1g14Tx`), continuous in `y`
(`p1g14_continuous_Tx`).

* **`p1g14_SB_isRep`**: for inputs `X = (λ(x), v₁, v₂, ·)` with `v₁ ~ A_x`, `v₂ ~ ι Z_x`, a bump
  `ρ` with `ρ(λ(x)) = 1` and the margin `⟪u(y), T_x(y)⟫ ≥ 2m` for all `y`, the output blocks of
  the composition operator with the coefficients `p1g14Coef` represent the section
  `y ↦ ex_{u(y)}⁻¹(T_x(y))` in the atlas of the centre.

## The map into the model

* `p1g14Fn n`, **`p1g14F`**: the output blocks followed by the projection onto the section space
  at the centre (`p1g10Pr`); **`isScSmooth_p1g14F`**: sc-smooth on the whole input space;
* **`p1g14F_isRep`**: under the hypotheses of `p1g14_SB_isRep`, `p1g14F X` represents the
  continuous section `ex_u⁻¹ ∘ T_x` (`p1g6Eta`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The centre -/

/-- **The smooth centre `u` with the atlas `As` of `sphere3`** read as an atlas of `u`. -/
def p1g14C {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (As : SectionAtlas (E := E2) sphere3 ncMU) (hDu : DiscsInChartsAt u As) (δ : ℕ → ℝ)
    (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) : P1ggCentre where
  u := u
  hu := hu
  A := reAtlasD u As hDu
  hA := discsInCharts_reAtlasD
  δ := δ
  h0 := h0
  hmono := hmono

/-! ## 2. The glued point and the section -/

section Rep

variable {c : p1Conf3}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

variable (c hA δ h0 hmono hD) in
/-- **The glued point at `x = (a, η)`**: `T_x(y) = M_c N(p1nsKE a Θ_a(y) A_x(y) Z_x(y))`. -/
def p1g14Tx (s : Fin 3) (x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) (y : S2) :
    S2 :=
  p1g14Tg s c (x.1, y, p1nsAq hA δ h0 hmono hD s x y, p1nsZq hA δ h0 hmono hD s x y)

/-- **`y ↦ T_x(y)` is continuous.** -/
lemma p1g14_continuous_Tx (s : Fin 3)
    {x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0} (hΛ : x.1 ∈ t4kΛ) :
    Continuous (p1g14Tx c hA δ h0 hmono hD s x) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have hf : Continuous fun y : S2 => ((x.1, y, p1nsAq hA δ h0 hmono hD s x y,
      p1nsZq hA δ h0 hmono hD s x y) : ℂ × S2 × E3 × E2) :=
    continuous_const.prodMk (continuous_id.prodMk
      ((p1ns_continuous_Aq hA δ h0 hmono hD s x).prodMk
        (p1ns_continuous_Zq hA δ h0 hmono hD s x hΛ)))
  have hK : p1g14KE s (x.1, y, p1nsAq hA δ h0 hmono hD s x y, p1nsZq hA δ h0 hmono hD s x y) ≠ 0 :=
    p1nsKE_x_ne_zero s hΛ y
  have hT : ContinuousAt (p1g14Tg s c)
      (x.1, y, p1nsAq hA δ h0 hmono hD s x y, p1nsZq hA δ h0 hmono hD s x y) :=
    (contMDiffAt_p1g14Tg s c hΛ hK).continuousAt
  exact ContinuousAt.comp (g := p1g14Tg s c) (f := fun y : S2 => ((x.1, y,
    p1nsAq hA δ h0 hmono hD s x y, p1nsZq hA δ h0 hmono hD s x y) : ℂ × S2 × E3 × E2)) hT
    hf.continuousAt

/-- **The output blocks represent `ex_u⁻¹ ∘ T_x`** in the atlas `As` read at `u`: for
`0 < |a| < 1/2`, inputs `X = (λ(x), v₁, v₂, ·)` with `v₁ ~ A_x`, `v₂ ~ ι Z_x`, `ρ(λ(x)) = 1` and
`⟪u(y), T_x(y)⟫ ≥ 2m` for all `y`. -/
theorem p1g14_SB_isRep (s : Fin 3) (GB : GlueData (p1nsCst E3 As)) {u : sphere3.S → S2}
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hDu : DiscsInChartsAt u As)
    {ρ : (Fin 8 → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1g14LamU)
    {m : ℝ} (hm : 0 < m) {x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0}
    (hΛ : x.1 ∈ t4kΛ) {X : (p1nsX 8 As δs h0s hmonos) 0}
    (hXl : (X.1 : Fin 8 → ℝ) = p1nsLamL hA δ h0 hmono hD s x)
    (hX1 : IsRep (A := p1nsCst E3 As) (p1nsAq hA δ h0 hmono hD s x) X.2.1)
    (hX2 : IsRep (A := p1nsCst E3 As)
      (fun y => p1nsI23 (p1nsZq hA δ h0 hmono hD s x y)) X.2.2.1)
    (hρ1 : ρ (p1nsLamL hA δ h0 hmono hD s x) = 1)
    (hmar : ∀ y : S2, 2 * m ≤
      inner ℝ ((u y : S2) : E3) ((p1g14Tx c hA δ h0 hmono hD s x y : S2) : E3)) :
    IsRep (A := reAtlasD u As hDu) (p1g6Eta u (p1g14Tx c hA δ h0 hmono hD s x))
      (p1nsSB GB δs h0s hmonos (p1g14Coef s c hu As hDu hρ hρs hm) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  filter_upwards [coeFn_p1nsSB GB δs h0s hmonos (p1g14Coef s c hu As hDu hρ hρs hm) 0 X (i, k),
    ae_all_iff.2 fun l => p1ns_rec_rep GB hX1 i l,
    ae_all_iff.2 fun l => p1ns_rec_rep GB hX2 i l] with p hp h1p h2p
  change (H.val ((p1nsSB GB δs h0s hmonos _ 0 X).1 (i, k)) : ℝ × ℝ → ℝ) p = _
  rw [hp]
  set z := As.center i
  set ε := As.ε i
  set y := sphere3.discPt z ε p with hydef
  set T := p1g14Tx c hA δ h0 hmono hD s x
  change discCut p * p1g14G s c z ε u ρ m k _ =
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
  set P := p1nsPt GB δs h0s hmonos 0 (X.1 : Fin 8 → ℝ) (p1nsV X) i p with hPdef
  have hlam : p1nsLamOf P = p1nsLamL hA δ h0 hmono hD s x := by
    funext j
    change (X.1 : Fin 8 → ℝ) j * chiP p = _
    rw [hchi, mul_one, hXl]
  have hpt : p1nsPtOf P = p := by
    change (chiP p * (if (0 : Fin 2) = 0 then p.1 else p.2),
      chiP p * (if (1 : Fin 2) = 0 then p.1 else p.2)) = p
    rw [hchi]
    simp
  have hAv : p1nsAOf P = p1nsAq hA δ h0 hmono hD s x y := by
    refine p1nsAOf_eq P fun l => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.1).1 (i, l)) : ℝ × ℝ → ℝ) p = _
    rw [h1p l, hchi, one_mul]
  have hZv : p1nsZOf P = p1nsZq hA δ h0 hmono hD s x y := by
    refine p1nsZOf_eq P fun l => ?_
    change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.2.1).1 (i, l)) : ℝ × ℝ → ℝ) p = _
    rw [h2p l, hchi, one_mul]
  have hY : p1g14Y z ε P = y := by
    unfold p1g14Y; rw [hpt]; rfl
  have hW : p1g14W z ε P = (x.1, y, p1nsAq hA δ h0 hmono hD s x y,
      p1nsZq hA δ h0 hmono hD s x y) := by
    unfold p1g14W p1g14A
    rw [hlam, hY, hAv, hZv, p1nsEnc_symm_lam]
    rfl
  have hKn : ‖p1g14K s z ε P‖ ^ 2 = 1 := by
    change ‖p1g14KE s (p1g14W z ε P)‖ ^ 2 = 1
    rw [hW]
    change ‖p1nsKE stdCutoff x.1 (p1nsThf s (x.1, y)) (p1nsAq hA δ h0 hmono hD s x y)
      (p1nsZq hA δ h0 hmono hD s x y)‖ ^ 2 = 1
    rw [norm_p1nsKE_x s hΛ y, one_pow]
  have hT : p1g14T s c z ε P = T y := by
    change p1g14Tg s c (p1g14W z ε P) = _
    rw [hW]
    rfl
  have hX : p1g14Xu z ε u P = extChartAt 𝓘(ℝ, E2) (u z) (u y) := by
    unfold p1g14Xu; rw [hY]
  have hIn : p1g14In s c z ε u P = inner ℝ ((u y : S2) : E3) ((T y : S2) : E3) := by
    unfold p1g14In; rw [hX, hT, p1g6_s2Inc_chart hsrc]
  have hhemi : T y ∈ ncM_hemi (u y) := by
    change 0 < inner ℝ ((u y : S2) : E3) ((T y : S2) : E3)
    exact lt_of_lt_of_le (by linarith) (hmar y)
  have hval : crd k (p1g6T (u z) (p1g14Xu z ε u P, ((p1g14T s c z ε P : S2) : E3))) =
      crd k (tangentCoordChange 𝓘(ℝ, E2) (u y) (u z) (u y) (ncM_exInv (u y) (T y))) := by
    rw [hX, hT, p1g6T_eq hsrc hhemi]
  have hInd : 2 * m ≤ p1g14In s c z ε u P := by rw [hIn]; exact hmar y
  unfold p1g14G p1g14Gt
  rw [hpt, hchi, hlam, hρ1, hKn, p1nsRK_one (by norm_num), p1nsSig_one hm hInd, hval]
  ring

end Rep

/-! ## 3. The map into the model at the centre -/

section Map

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hDu : DiscsInChartsAt u As)
  (GB : GlueData (p1nsCst E3 As)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (g : P1nsCoef As 8)

local notation "CC" => p1g14C hu As hDu δ h0 hmono

/-- The output blocks on level `n`, read as blocks of the model at the centre. -/
def p1g14SB (n : ℕ) (X : (p1nsX 8 As δ h0 hmono) n) :
    (blocks (CC).A (CC).δ (CC).h0 (CC).hmono) n :=
  p1nsSB GB δ h0 hmono g n X

lemma toBase_p1g14SB (n : ℕ) (X : (p1nsX 8 As δ h0 hmono) n) :
    (blocks (CC).A (CC).δ (CC).h0 (CC).hmono).toBase n (p1g14SB hu hDu GB δ h0 hmono g n X) =
      p1g14SB hu hDu GB δ h0 hmono g 0 ((p1nsX 8 As δ h0 hmono).toBase n X) :=
  toBase_p1nsSB GB δ h0 hmono g n X

lemma contDiff_p1g14SB (n : ℕ) : ContDiff ℝ ∞ (p1g14SB hu hDu GB δ h0 hmono g n) :=
  contDiff_p1nsSB GB δ h0 hmono g n

/-- Level `n` of the map on the blocks: the output blocks, projected onto the section space. -/
def p1g14L (n : ℕ) (X : (p1nsX 8 As δ h0 hmono) n) : (blocks (CC).A (CC).δ (CC).h0 (CC).hmono) n :=
  p1g10Pr (CC) n (p1g14SB hu hDu GB δ h0 hmono g n X)

lemma toBase_p1g14L (n : ℕ) (X : (p1nsX 8 As δ h0 hmono) n) :
    (blocks (CC).A (CC).δ (CC).h0 (CC).hmono).toBase n (p1g14L hu hDu GB δ h0 hmono g n X) =
      p1g14L hu hDu GB δ h0 hmono g 0 ((p1nsX 8 As δ h0 hmono).toBase n X) := by
  rw [p1g14L, toBase_p1g10Pr, toBase_p1g14SB]
  rfl

lemma contDiff_p1g14L (n : ℕ) : ContDiff ℝ ∞ (p1g14L hu hDu GB δ h0 hmono g n) :=
  (p1g10Pr (CC) n).contDiff.comp (contDiff_p1g14SB hu hDu GB δ h0 hmono g n)

lemma p1g14L_mem_level (n : ℕ) (X : (p1nsX 8 As δ h0 hmono) n) :
    p1g14L hu hDu GB δ h0 hmono g n X ∈ (blocks (CC).A (CC).δ (CC).h0 (CC).hmono).levelSub
      (sectionSpace (CC).A (CC).δ (CC).h0 (CC).hmono) n := by
  rw [ScBanach.mem_levelSub, toBase_p1g14L, p1g14L]
  exact p1g10Pr_mem (CC) _

/-- Level `n` of the map into the section space at the centre. -/
def p1g14Fn (n : ℕ) (X : (p1nsX 8 As δ h0 hmono) n) : (CC).W n :=
  ⟨p1g14L hu hDu GB δ h0 hmono g n X, p1g14L_mem_level hu hDu GB δ h0 hmono g n X⟩

/-- **The composition operator into the model at the centre `u`.** -/
def p1g14F : (p1nsX 8 As δ h0 hmono) 0 → (CC).W 0 := p1g14Fn hu hDu GB δ h0 hmono g 0

lemma p1g14F_val (X : (p1nsX 8 As δ h0 hmono) 0) :
    (p1g14F hu hDu GB δ h0 hmono g X).1 =
      p1g10Pr (CC) 0 (p1g14SB hu hDu GB δ h0 hmono g 0 X) := rfl

lemma toBase_p1g14Fn (n : ℕ) (X : (p1nsX 8 As δ h0 hmono) n) :
    (CC).W.toBase n (p1g14Fn hu hDu GB δ h0 hmono g n X) =
      p1g14F hu hDu GB δ h0 hmono g ((p1nsX 8 As δ h0 hmono).toBase n X) := by
  apply Subtype.ext
  rw [S2DegLin.s2Sec_coe_toBase]
  exact toBase_p1g14L hu hDu GB δ h0 hmono g n X

theorem contDiff_p1g14Fn (n : ℕ) : ContDiff ℝ ∞ (p1g14Fn hu hDu GB δ h0 hmono g n) := by
  have : CompleteSpace ((blocks (CC).A (CC).δ (CC).h0 (CC).hmono).levelSub
      (sectionSpace (CC).A (CC).δ (CC).h0 (CC).hmono) n) :=
    ((blocks (CC).A (CC).δ (CC).h0 (CC).hmono).isClosed_levelSub
      (isClosed_sectionSpace (CC).A (CC).δ (CC).h0 (CC).hmono) n).completeSpace_coe
  exact ncFull_contDiff_infty_of_isometry
    ((blocks (CC).A (CC).δ (CC).h0 (CC).hmono).levelSub
      (sectionSpace (CC).A (CC).δ (CC).h0 (CC).hmono) n).subtypeₗᵢ
    (contDiff_p1g14L hu hDu GB δ h0 hmono g n)

/-- **The composition operator into the model is sc-smooth** on the whole input space. -/
theorem isScSmooth_p1g14F : IsScSmooth univ (p1g14F hu hDu GB δ h0 hmono g) := by
  refine ncMap_isScSmooth_of (fun n X => ⟨p1g14Fn hu hDu GB δ h0 hmono g n X,
    toBase_p1g14Fn hu hDu GB δ h0 hmono g n X⟩) fun n => ?_
  have e : levelMap (p1g14F hu hDu GB δ h0 hmono g) n = p1g14Fn hu hDu GB δ h0 hmono g n :=
    funext fun X => levelMap_eq_of_toBase_eq (toBase_p1g14Fn hu hDu GB δ h0 hmono g n X)
  rw [e]
  exact contDiff_p1g14Fn hu hDu GB δ h0 hmono g n

end Map

/-! ## 4. The map represents the glued map -/

section FRep

variable {c : p1Conf3}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

/-- **The map into the model represents `ex_u⁻¹ ∘ T_x`**, a continuous section along `u`, under
the hypotheses of `p1g14_SB_isRep`. -/
theorem p1g14F_isRep (s : Fin 3) (GB : GlueData (p1nsCst E3 As)) {u : sphere3.S → S2}
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hDu : DiscsInChartsAt u As)
    {ρ : (Fin 8 → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1g14LamU)
    {m : ℝ} (hm : 0 < m) {x : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0}
    (hΛ : x.1 ∈ t4kΛ) {X : (p1nsX 8 As δs h0s hmonos) 0}
    (hXl : (X.1 : Fin 8 → ℝ) = p1nsLamL hA δ h0 hmono hD s x)
    (hX1 : IsRep (A := p1nsCst E3 As) (p1nsAq hA δ h0 hmono hD s x) X.2.1)
    (hX2 : IsRep (A := p1nsCst E3 As)
      (fun y => p1nsI23 (p1nsZq hA δ h0 hmono hD s x y)) X.2.2.1)
    (hρ1 : ρ (p1nsLamL hA δ h0 hmono hD s x) = 1)
    (hmar : ∀ y : S2, 2 * m ≤
      inner ℝ ((u y : S2) : E3) ((p1g14Tx c hA δ h0 hmono hD s x y : S2) : E3)) :
    IsContSection (X := sphere3) u (p1g6Eta u (p1g14Tx c hA δ h0 hmono hD s x)) ∧
      IsRep (A := reAtlasD u As hDu) (p1g6Eta u (p1g14Tx c hA δ h0 hmono hD s x))
        (p1g14F hu hDu GB δs h0s hmonos (p1g14Coef s c hu As hDu hρ hρs hm) X).1 := by
  have hhemi : ∀ y, p1g14Tx c hA δ h0 hmono hD s x y ∈ ncM_hemi (u y) := fun y =>
    lt_of_lt_of_le (by linarith) (hmar y)
  have hc := p1g6_isContSection hu.continuous (p1g14_continuous_Tx s hΛ) hhemi
  have hr := p1g14_SB_isRep s GB hu hDu hρ hρs hm hΛ hXl hX1 hX2 hρ1 hmar
  have hmem : p1g14SB hu hDu GB δs h0s hmonos (p1g14Coef s c hu As hDu hρ hρs hm) 0 X ∈
      sectionSpace (p1g14C hu As hDu δs h0s hmonos).A (p1g14C hu As hDu δs h0s hmonos).δ
        (p1g14C hu As hDu δs h0s hmonos).h0 (p1g14C hu As hDu δs h0s hmonos).hmono :=
    Submodule.le_topologicalClosure _ ⟨_, hc, fun _ _ hxy => absurd hxy (notMem_empty _), hr⟩
  refine ⟨hc, ?_⟩
  rw [p1g14F_val, p1g10Pr_fix _ hmem]
  exact hr

end FRep

end GWMemoir
