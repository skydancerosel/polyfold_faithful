import GWMemoir.P1GlGl35

/-!
# The chart at `D₁₂₃` into the model at a smooth centre: the section and the map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), §3.1 (p. 66: the section spaces at smooth maps), for genus `0`, three marked points and
`Q = S²`; continued from `GWMemoir.P1GlGl35`.

## The section

At a point `z = (λ, a, η)` of the domain of a chart at `D₁₂₃` (tree chart `C`, `κ = κ₀ + λ`) with
`0 < |a| < 1/2` and `P1TripLam l κ`, the glued point at `y` is
`T_z(y) = M_c N(p1nsKE a Θ_T(a, κ)(y) A_z(y) Z_z(y))` (`p1g36Tx`), continuous in `y`
(`p1g36_continuous_Tx`).

* **`p1g36_SB_isRep`**: for inputs `X = (λ(z), v₁, v₂, ·)` with `v₁ ~ A_z`, `v₂ ~ ι Z_z`, a bump
  `ρ` with `ρ(λ(z)) = 1` and the margin `⟪u(y), T_z(y)⟫ ≥ 2m` for all `y`, the output blocks of
  the composition operator with the coefficients `p1g35Coef` represent the section
  `y ↦ ex_{u(y)}⁻¹(T_z(y))` in the atlas of the centre `p1g14C`.

## The map into the model

* `p1g36Fn n`, **`p1g36F`**: the output blocks (`d = 10`) followed by the projection onto the
  section space at the centre (`p1g10Pr`); **`isScSmooth_p1g36F`**: sc-smooth on the whole input
  space;
* **`p1g36F_isRep`**: under the hypotheses of `p1g36_SB_isRep`, `p1g36F X` represents the
  continuous section `ex_u⁻¹ ∘ T_z` (`p1g6Eta`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The glued point and the section -/

section Rep

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C)

local notation "DT" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)

/-- **The glued point at `z = (λ, a, η)`**:
`T_z(y) = M_c N(p1nsKE a Θ_T(a, κ₀ + λ)(y) A_z(y) Z_z(y))`. -/
def p1g36Tx (l κ₀ : ℂ) (c : p1Conf3) (z : DT 0) (y : S2) : S2 :=
  p1g35Tg l c (z.1.2 p1nbJ, κ₀ + z.1.1, y, p1tsAz C hle l κ₀ z y, p1tsZz C hle l κ₀ z y)

/-- The data `(a, κ, y, A_z(y), Z_z(y))` of the glued point. -/
abbrev p1g36Dz (l κ₀ : ℂ) (z : DT 0) (y : S2) : ℂ × ℂ × S2 × E3 × E2 :=
  (z.1.2 p1nbJ, κ₀ + z.1.1, y, p1tsAz C hle l κ₀ z y, p1tsZz C hle l κ₀ z y)

lemma p1g36_KE_ne (l κ₀ : ℂ) {z : DT 0} (hΛ : z.1.2 p1nbJ ∈ t4kΛ) (y : S2) :
    p1g35KE l (p1g36Dz C hle l κ₀ z y) ≠ 0 :=
  p1tsKE_z_ne_zero C hle l κ₀ hΛ y

lemma p1g36_norm_KE (l κ₀ : ℂ) {z : DT 0} (hΛ : z.1.2 p1nbJ ∈ t4kΛ) (y : S2) :
    ‖p1g35KE l (p1g36Dz C hle l κ₀ z y)‖ = 1 :=
  norm_p1tsKE_z C hle l κ₀ hΛ y

lemma p1g36_continuous_Dz (l κ₀ : ℂ) {z : DT 0} (hΛ : z.1.2 p1nbJ ∈ t4kΛ) :
    Continuous (p1g36Dz C hle l κ₀ z) :=
  continuous_const.prodMk (continuous_const.prodMk (continuous_id.prodMk
    ((p1ts_continuous_Az C hle l κ₀ z).prodMk (p1ts_continuous_Zz C hle l κ₀ z hΛ))))

/-- **`y ↦ T_z(y)` is continuous.** -/
lemma p1g36_continuous_Tx (l κ₀ : ℂ) (c : p1Conf3) {z : DT 0} (hΛ : z.1.2 p1nbJ ∈ t4kΛ)
    (hκ : P1TripLam l (κ₀ + z.1.1)) : Continuous (p1g36Tx C hle l κ₀ c z) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have hT : ContinuousAt (p1g35Tg l c) (p1g36Dz C hle l κ₀ z y) :=
    (contMDiffAt_p1g35Tg l c hΛ hκ (p1g36_KE_ne C hle l κ₀ hΛ y)).continuousAt
  exact ContinuousAt.comp (g := p1g35Tg l c) (f := p1g36Dz C hle l κ₀ z) hT
    (p1g36_continuous_Dz C hle l κ₀ hΛ).continuousAt

variable {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

/-- **The output blocks represent `ex_u⁻¹ ∘ T_z`** in the atlas `As` read at `u`: for
`0 < |a| < 1/2`, inputs `X = (λ(z), v₁, v₂, ·)` with `v₁ ~ A_z`, `v₂ ~ ι Z_z`, `ρ(λ(z)) = 1` and
`⟪u(y), T_z(y)⟫ ≥ 2m` for all `y`. -/
theorem p1g36_SB_isRep (l κ₀ : ℂ) (c : p1Conf3) (GB : GlueData (p1nsCst E3 As))
    {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hDu : DiscsInChartsAt u As)
    {ρ : (Fin 10 → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1g35LamU l κ₀)
    {m : ℝ} (hm : 0 < m) {z : DT 0} (hΛ : z.1.2 p1nbJ ∈ t4kΛ)
    {X : (p1nsX 10 As δs h0s hmonos) 0}
    (hXl : (X.1 : Fin 10 → ℝ) = p1tsLam C l κ₀ z)
    (hX1 : IsRep (A := p1nsCst E3 As) (p1tsAz C hle l κ₀ z) X.2.1)
    (hX2 : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (p1tsZz C hle l κ₀ z y)) X.2.2.1)
    (hρ1 : ρ (p1tsLam C l κ₀ z) = 1)
    (hmar : ∀ y : S2, 2 * m ≤
      inner ℝ ((u y : S2) : E3) ((p1g36Tx C hle l κ₀ c z y : S2) : E3)) :
    IsRep (A := reAtlasD u As hDu) (p1g6Eta u (p1g36Tx C hle l κ₀ c z))
      (p1nsSB GB δs h0s hmonos (p1g35Coef l κ₀ c hu As hDu hρ hρs hm) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  filter_upwards [coeFn_p1nsSB GB δs h0s hmonos (p1g35Coef l κ₀ c hu As hDu hρ hρs hm) 0 X (i, k),
    ae_all_iff.2 fun l' => p1ns_rec_rep GB hX1 i l',
    ae_all_iff.2 fun l' => p1ns_rec_rep GB hX2 i l'] with p hp h1p h2p
  change (H.val ((p1nsSB GB δs h0s hmonos _ 0 X).1 (i, k)) : ℝ × ℝ → ℝ) p = _
  rw [hp]
  set zc := As.center i
  set ε := As.ε i
  set y := sphere3.discPt zc ε p with hydef
  set T := p1g36Tx C hle l κ₀ c z
  change discCut p * p1g35G l κ₀ c zc ε u ρ m k _ =
    discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) (u y) (u zc) (u y) (ncM_exInv (u y) (T y)))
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
  have hsrc : u y ∈ (extChartAt 𝓘(ℝ, E2) (u zc)).source := hDu i p hpK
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
  have hY : p1g35Y zc ε P = y := by
    unfold p1g35Y; rw [hpt]; rfl
  have hW : p1g35W κ₀ zc ε P = p1g36Dz C hle l κ₀ z y := by
    unfold p1g35W
    rw [hlam, hY, hAv, hZv, p1tsEnc_symm_lam]
  have hKn : ‖p1g35K l κ₀ zc ε P‖ ^ 2 = 1 := by
    change ‖p1g35KE l (p1g35W κ₀ zc ε P)‖ ^ 2 = 1
    rw [hW, p1g36_norm_KE C hle l κ₀ hΛ y, one_pow]
  have hT : p1g35T l κ₀ c zc ε P = T y := by
    change p1g35Tg l c (p1g35W κ₀ zc ε P) = _
    rw [hW]
    rfl
  have hX : p1g35Xu zc ε u P = extChartAt 𝓘(ℝ, E2) (u zc) (u y) := by
    unfold p1g35Xu; rw [hY]
  have hIn : p1g35In l κ₀ c zc ε u P = inner ℝ ((u y : S2) : E3) ((T y : S2) : E3) := by
    unfold p1g35In; rw [hX, hT, p1g6_s2Inc_chart hsrc]
  have hhemi : T y ∈ ncM_hemi (u y) := by
    change 0 < inner ℝ ((u y : S2) : E3) ((T y : S2) : E3)
    exact lt_of_lt_of_le (by linarith) (hmar y)
  have hval : crd k (p1g6T (u zc) (p1g35Xu zc ε u P, ((p1g35T l κ₀ c zc ε P : S2) : E3))) =
      crd k (tangentCoordChange 𝓘(ℝ, E2) (u y) (u zc) (u y) (ncM_exInv (u y) (T y))) := by
    rw [hX, hT, p1g6T_eq hsrc hhemi]
  have hInd : 2 * m ≤ p1g35In l κ₀ c zc ε u P := by rw [hIn]; exact hmar y
  unfold p1g35G p1g35Gt
  rw [hpt, hchi, hlam, hρ1, hKn, p1nsRK_one (by norm_num), p1nsSig_one hm hInd, hval]
  ring

end Rep

/-! ## 2. The map into the model at the centre -/

section Map

variable {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hDu : DiscsInChartsAt u As)
  (GB : GlueData (p1nsCst E3 As)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (g : P1nsCoef As 10)

local notation "CC" => p1g14C hu As hDu δ h0 hmono

/-- The output blocks on level `n`, read as blocks of the model at the centre. -/
def p1g36SB (n : ℕ) (X : (p1nsX 10 As δ h0 hmono) n) :
    (blocks (CC).A (CC).δ (CC).h0 (CC).hmono) n :=
  p1nsSB GB δ h0 hmono g n X

lemma toBase_p1g36SB (n : ℕ) (X : (p1nsX 10 As δ h0 hmono) n) :
    (blocks (CC).A (CC).δ (CC).h0 (CC).hmono).toBase n (p1g36SB hu hDu GB δ h0 hmono g n X) =
      p1g36SB hu hDu GB δ h0 hmono g 0 ((p1nsX 10 As δ h0 hmono).toBase n X) :=
  toBase_p1nsSB GB δ h0 hmono g n X

lemma contDiff_p1g36SB (n : ℕ) : ContDiff ℝ ∞ (p1g36SB hu hDu GB δ h0 hmono g n) :=
  contDiff_p1nsSB GB δ h0 hmono g n

/-- Level `n` of the map on the blocks: the output blocks, projected onto the section space. -/
def p1g36L (n : ℕ) (X : (p1nsX 10 As δ h0 hmono) n) :
    (blocks (CC).A (CC).δ (CC).h0 (CC).hmono) n :=
  p1g10Pr (CC) n (p1g36SB hu hDu GB δ h0 hmono g n X)

lemma toBase_p1g36L (n : ℕ) (X : (p1nsX 10 As δ h0 hmono) n) :
    (blocks (CC).A (CC).δ (CC).h0 (CC).hmono).toBase n (p1g36L hu hDu GB δ h0 hmono g n X) =
      p1g36L hu hDu GB δ h0 hmono g 0 ((p1nsX 10 As δ h0 hmono).toBase n X) := by
  rw [p1g36L, toBase_p1g10Pr, toBase_p1g36SB]
  rfl

lemma contDiff_p1g36L (n : ℕ) : ContDiff ℝ ∞ (p1g36L hu hDu GB δ h0 hmono g n) :=
  (p1g10Pr (CC) n).contDiff.comp (contDiff_p1g36SB hu hDu GB δ h0 hmono g n)

lemma p1g36L_mem_level (n : ℕ) (X : (p1nsX 10 As δ h0 hmono) n) :
    p1g36L hu hDu GB δ h0 hmono g n X ∈ (blocks (CC).A (CC).δ (CC).h0 (CC).hmono).levelSub
      (sectionSpace (CC).A (CC).δ (CC).h0 (CC).hmono) n := by
  rw [ScBanach.mem_levelSub, toBase_p1g36L, p1g36L]
  exact p1g10Pr_mem (CC) _

/-- Level `n` of the map into the section space at the centre. -/
def p1g36Fn (n : ℕ) (X : (p1nsX 10 As δ h0 hmono) n) : (CC).W n :=
  ⟨p1g36L hu hDu GB δ h0 hmono g n X, p1g36L_mem_level hu hDu GB δ h0 hmono g n X⟩

/-- **The composition operator into the model at the centre `u`** (`d = 10`). -/
def p1g36F : (p1nsX 10 As δ h0 hmono) 0 → (CC).W 0 := p1g36Fn hu hDu GB δ h0 hmono g 0

lemma p1g36F_val (X : (p1nsX 10 As δ h0 hmono) 0) :
    (p1g36F hu hDu GB δ h0 hmono g X).1 =
      p1g10Pr (CC) 0 (p1g36SB hu hDu GB δ h0 hmono g 0 X) := rfl

lemma toBase_p1g36Fn (n : ℕ) (X : (p1nsX 10 As δ h0 hmono) n) :
    (CC).W.toBase n (p1g36Fn hu hDu GB δ h0 hmono g n X) =
      p1g36F hu hDu GB δ h0 hmono g ((p1nsX 10 As δ h0 hmono).toBase n X) := by
  apply Subtype.ext
  rw [S2DegLin.s2Sec_coe_toBase]
  exact toBase_p1g36L hu hDu GB δ h0 hmono g n X

theorem contDiff_p1g36Fn (n : ℕ) : ContDiff ℝ ∞ (p1g36Fn hu hDu GB δ h0 hmono g n) := by
  have : CompleteSpace ((blocks (CC).A (CC).δ (CC).h0 (CC).hmono).levelSub
      (sectionSpace (CC).A (CC).δ (CC).h0 (CC).hmono) n) :=
    ((blocks (CC).A (CC).δ (CC).h0 (CC).hmono).isClosed_levelSub
      (isClosed_sectionSpace (CC).A (CC).δ (CC).h0 (CC).hmono) n).completeSpace_coe
  exact ncFull_contDiff_infty_of_isometry
    ((blocks (CC).A (CC).δ (CC).h0 (CC).hmono).levelSub
      (sectionSpace (CC).A (CC).δ (CC).h0 (CC).hmono) n).subtypeₗᵢ
    (contDiff_p1g36L hu hDu GB δ h0 hmono g n)

/-- **The composition operator into the model is sc-smooth** on the whole input space. -/
theorem isScSmooth_p1g36F : IsScSmooth univ (p1g36F hu hDu GB δ h0 hmono g) := by
  refine ncMap_isScSmooth_of (fun n X => ⟨p1g36Fn hu hDu GB δ h0 hmono g n X,
    toBase_p1g36Fn hu hDu GB δ h0 hmono g n X⟩) fun n => ?_
  have e : levelMap (p1g36F hu hDu GB δ h0 hmono g) n = p1g36Fn hu hDu GB δ h0 hmono g n :=
    funext fun X => levelMap_eq_of_toBase_eq (toBase_p1g36Fn hu hDu GB δ h0 hmono g n X)
  rw [e]
  exact contDiff_p1g36Fn hu hDu GB δ h0 hmono g n

end Map

/-! ## 3. The map represents the glued map -/

section FRep

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C)

local notation "DT" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)

variable {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

/-- **The map into the model represents `ex_u⁻¹ ∘ T_z`**, a continuous section along `u`, under
the hypotheses of `p1g36_SB_isRep`. -/
theorem p1g36F_isRep (l κ₀ : ℂ) (c : p1Conf3) (GB : GlueData (p1nsCst E3 As))
    {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hDu : DiscsInChartsAt u As)
    {ρ : (Fin 10 → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1g35LamU l κ₀)
    {m : ℝ} (hm : 0 < m) {z : DT 0} (hΛ : z.1.2 p1nbJ ∈ t4kΛ) (hκ : P1TripLam l (κ₀ + z.1.1))
    {X : (p1nsX 10 As δs h0s hmonos) 0}
    (hXl : (X.1 : Fin 10 → ℝ) = p1tsLam C l κ₀ z)
    (hX1 : IsRep (A := p1nsCst E3 As) (p1tsAz C hle l κ₀ z) X.2.1)
    (hX2 : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (p1tsZz C hle l κ₀ z y)) X.2.2.1)
    (hρ1 : ρ (p1tsLam C l κ₀ z) = 1)
    (hmar : ∀ y : S2, 2 * m ≤
      inner ℝ ((u y : S2) : E3) ((p1g36Tx C hle l κ₀ c z y : S2) : E3)) :
    IsContSection (X := sphere3) u (p1g6Eta u (p1g36Tx C hle l κ₀ c z)) ∧
      IsRep (A := reAtlasD u As hDu) (p1g6Eta u (p1g36Tx C hle l κ₀ c z))
        (p1g36F hu hDu GB δs h0s hmonos (p1g35Coef l κ₀ c hu As hDu hρ hρs hm) X).1 := by
  have hhemi : ∀ y, p1g36Tx C hle l κ₀ c z y ∈ ncM_hemi (u y) := fun y =>
    lt_of_lt_of_le (by linarith) (hmar y)
  have hc := p1g6_isContSection hu.continuous (p1g36_continuous_Tx C hle l κ₀ c hΛ hκ) hhemi
  have hr := p1g36_SB_isRep C hle l κ₀ c GB hu hDu hρ hρs hm hΛ hXl hX1 hX2 hρ1 hmar
  have hmem : p1g36SB hu hDu GB δs h0s hmonos (p1g35Coef l κ₀ c hu As hDu hρ hρs hm) 0 X ∈
      sectionSpace (p1g14C hu As hDu δs h0s hmonos).A (p1g14C hu As hDu δs h0s hmonos).δ
        (p1g14C hu As hDu δs h0s hmonos).h0 (p1g14C hu As hDu δs h0s hmonos).hmono :=
    Submodule.le_topologicalClosure _ ⟨_, hc, fun _ _ hxy => absurd hxy (notMem_empty _), hr⟩
  refine ⟨hc, ?_⟩
  rw [p1g36F_val, p1g10Pr_fix _ hmem]
  exact hr

end FRep

end GWMemoir
