import GWMemoir.P1GlGl48

/-!
# The corner charts into the model at a smooth centre: the section and the map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), §3.1 (p. 66: the section spaces at smooth maps), for genus `0`, three marked points and
`Q = S²`; continued from `GWMemoir.P1GlGl48`.

At a point `x = ((a₁, a₂), x')` of the domain of a corner chart (chart `C` on `chain3`, the
labelling `τ`, the Möbius transformation `κ`) with `0 < |a₁|, |a₂| < 1/2`, the glued point at
`y` is `T_x(y) = M_κ N(p1csKE a₁ Θ_C(a₂)(y) A_x(y) Z₁(y) Z₂(y))` (`p1g49Tx`), continuous in `y`
(`p1g49_continuous_Tx`).

* **`p1g49_SB_isRep`**: for inputs `X = (λ(x), v₁, v₂, v₃)` with `v₁ ~ A_x`, `v₂ ~ ι Z₁`,
  `v₃ ~ ι Z₂`, a bump `ρ` with `ρ(λ(x)) = 1` and the margin `⟪u(y), T_x(y)⟫ ≥ 2m` for all `y`, the
  output blocks of the composition operator with the coefficients `p1g48Coef` represent the
  section `y ↦ ex_{u(y)}⁻¹(T_x(y))` in the atlas of the centre `p1g14C`;
* **`p1g49F_isRep`**: under the same hypotheses the map `p1g36F` into the model at the centre,
  with the coefficients `p1g48Coef`, represents the continuous section `ex_u⁻¹ ∘ T_x`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Rep

variable (C : NTChart chain3 ntCentre3) (τ : Equiv.Perm (Fin 3)) (κ : p1Conf3)

local notation "DC" => parDom (ℂ × ℂ) (ntEuSc C)

/-- The data `(a₁, a₂, y, A_x(y), Z₁(y), Z₂(y))` of the glued point. -/
abbrev p1g49Dz (x : DC 0) (y : S2) : P1g48D :=
  (x.1.1, x.1.2, y, p1csAz C τ x y, p1csZ1z C τ x y, p1csZ2z C τ x y)

/-- **The glued point at `x = ((a₁, a₂), x')`**:
`T_x(y) = M_κ N(p1csKE a₁ Θ_C(a₂)(y) A_x(y) Z₁(y) Z₂(y))`. -/
def p1g49Tx (x : DC 0) (y : S2) : S2 := p1g48Tg τ κ (p1g49Dz C τ x y)

lemma p1g49_KE_ne {x : DC 0} (ha : x.1 ∈ t4kΛ ×ˢ t4kΛ) (y : S2) :
    p1g48KE τ (p1g49Dz C τ x y) ≠ 0 :=
  p1csKE_z_ne_zero C τ ha y

lemma p1g49_norm_KE {x : DC 0} (ha : x.1 ∈ t4kΛ ×ˢ t4kΛ) (y : S2) :
    ‖p1g48KE τ (p1g49Dz C τ x y)‖ = 1 :=
  norm_p1csKE_z C τ ha y

lemma p1g49_continuous_Dz {x : DC 0} (ha : x.1 ∈ t4kΛ ×ˢ t4kΛ) :
    Continuous (p1g49Dz C τ x) :=
  continuous_const.prodMk (continuous_const.prodMk (continuous_id.prodMk
    ((p1cs_continuous_Az C τ x).prodMk ((p1cs_continuous_Z1z C τ ha.1).prodMk
      (p1cs_continuous_Z2z C τ ha.2)))))

/-- **`y ↦ T_x(y)` is continuous.** -/
lemma p1g49_continuous_Tx {x : DC 0} (ha : x.1 ∈ t4kΛ ×ˢ t4kΛ) :
    Continuous (p1g49Tx C τ κ x) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have hT : ContinuousAt (p1g48Tg τ κ) (p1g49Dz C τ x y) :=
    (contMDiffAt_p1g48Tg τ κ ha.1 ha.2 (p1g49_KE_ne C τ ha y)).continuousAt
  exact ContinuousAt.comp (g := p1g48Tg τ κ) (f := p1g49Dz C τ x) hT
    (p1g49_continuous_Dz C τ ha).continuousAt

variable {As : SectionAtlas (E := E2) sphere3 ncMU} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

/-- **The output blocks represent `ex_u⁻¹ ∘ T_x`** in the atlas `As` read at `u`: for
`0 < |a₁|, |a₂| < 1/2`, inputs `X = (λ(x), v₁, v₂, v₃)` with `v₁ ~ A_x`, `v₂ ~ ι Z₁`,
`v₃ ~ ι Z₂`, `ρ(λ(x)) = 1` and `⟪u(y), T_x(y)⟫ ≥ 2m` for all `y`. -/
theorem p1g49_SB_isRep (GB : GlueData (p1nsCst E3 As))
    {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hDu : DiscsInChartsAt u As)
    {ρ : (Fin 10 → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1g48LamU)
    {m : ℝ} (hm : 0 < m) {x : DC 0} (ha : x.1 ∈ t4kΛ ×ˢ t4kΛ)
    {X : (p1nsX 10 As δs h0s hmonos) 0}
    (hXl : (X.1 : Fin 10 → ℝ) = p1csLam C τ x)
    (hX1 : IsRep (A := p1nsCst E3 As) (p1csAz C τ x) X.2.1)
    (hX2 : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (p1csZ1z C τ x y)) X.2.2.1)
    (hX3 : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (p1csZ2z C τ x y)) X.2.2.2)
    (hρ1 : ρ (p1csLam C τ x) = 1)
    (hmar : ∀ y : S2, 2 * m ≤
      inner ℝ ((u y : S2) : E3) ((p1g49Tx C τ κ x y : S2) : E3)) :
    IsRep (A := reAtlasD u As hDu) (p1g6Eta u (p1g49Tx C τ κ x))
      (p1nsSB GB δs h0s hmonos (p1g48Coef τ κ hu As hDu hρ hρs hm) 0 X) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
  filter_upwards [coeFn_p1nsSB GB δs h0s hmonos (p1g48Coef τ κ hu As hDu hρ hρs hm) 0 X (i, k),
    ae_all_iff.2 fun l' => p1ns_rec_rep GB hX1 i l',
    ae_all_iff.2 fun l' => p1ns_rec_rep GB hX2 i l',
    ae_all_iff.2 fun l' => p1ns_rec_rep GB hX3 i l'] with p hp h1p h2p h3p
  change (H.val ((p1nsSB GB δs h0s hmonos _ 0 X).1 (i, k)) : ℝ × ℝ → ℝ) p = _
  rw [hp]
  set zc := As.center i
  set ε := As.ε i
  set y := sphere3.discPt zc ε p with hydef
  set T := p1g49Tx C τ κ x
  change discCut p * p1g48G τ κ zc ε u ρ m k _ =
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
  have hY : p1g35Y zc ε P = y := by
    unfold p1g35Y; rw [hpt]; rfl
  have hW : p1g48W zc ε P = p1g49Dz C τ x y := by
    unfold p1g48W
    rw [hlam, hY, hAv, hZv, hZ2v, p1csEnc_symm_lam]
  have hKn : ‖p1g48K τ zc ε P‖ ^ 2 = 1 := by
    change ‖p1g48KE τ (p1g48W zc ε P)‖ ^ 2 = 1
    rw [hW, p1g49_norm_KE C τ ha y, one_pow]
  have hT : p1g48T τ κ zc ε P = T y := by
    change p1g48Tg τ κ (p1g48W zc ε P) = _
    rw [hW]
    rfl
  have hX : p1g35Xu zc ε u P = extChartAt 𝓘(ℝ, E2) (u zc) (u y) := by
    unfold p1g35Xu; rw [hY]
  have hIn : p1g48In τ κ zc ε u P = inner ℝ ((u y : S2) : E3) ((T y : S2) : E3) := by
    unfold p1g48In; rw [hX, hT, p1g6_s2Inc_chart hsrc]
  have hhemi : T y ∈ ncM_hemi (u y) := by
    change 0 < inner ℝ ((u y : S2) : E3) ((T y : S2) : E3)
    exact lt_of_lt_of_le (by linarith) (hmar y)
  have hval : crd k (p1g6T (u zc) (p1g35Xu zc ε u P, ((p1g48T τ κ zc ε P : S2) : E3))) =
      crd k (tangentCoordChange 𝓘(ℝ, E2) (u y) (u zc) (u y) (ncM_exInv (u y) (T y))) := by
    rw [hX, hT, p1g6T_eq hsrc hhemi]
  have hInd : 2 * m ≤ p1g48In τ κ zc ε u P := by rw [hIn]; exact hmar y
  unfold p1g48G p1g48Gt
  rw [hpt, hchi, hlam, hρ1, hKn, p1nsRK_one (by norm_num), p1nsSig_one hm hInd, hval]
  ring

/-- **The map into the model represents `ex_u⁻¹ ∘ T_x`**, a continuous section along `u`, under
the hypotheses of `p1g49_SB_isRep`. -/
theorem p1g49F_isRep (GB : GlueData (p1nsCst E3 As))
    {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hDu : DiscsInChartsAt u As)
    {ρ : (Fin 10 → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1g48LamU)
    {m : ℝ} (hm : 0 < m) {x : DC 0} (ha : x.1 ∈ t4kΛ ×ˢ t4kΛ)
    {X : (p1nsX 10 As δs h0s hmonos) 0}
    (hXl : (X.1 : Fin 10 → ℝ) = p1csLam C τ x)
    (hX1 : IsRep (A := p1nsCst E3 As) (p1csAz C τ x) X.2.1)
    (hX2 : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (p1csZ1z C τ x y)) X.2.2.1)
    (hX3 : IsRep (A := p1nsCst E3 As) (fun y => p1nsI23 (p1csZ2z C τ x y)) X.2.2.2)
    (hρ1 : ρ (p1csLam C τ x) = 1)
    (hmar : ∀ y : S2, 2 * m ≤
      inner ℝ ((u y : S2) : E3) ((p1g49Tx C τ κ x y : S2) : E3)) :
    IsContSection (X := sphere3) u (p1g6Eta u (p1g49Tx C τ κ x)) ∧
      IsRep (A := reAtlasD u As hDu) (p1g6Eta u (p1g49Tx C τ κ x))
        (p1g36F hu hDu GB δs h0s hmonos (p1g48Coef τ κ hu As hDu hρ hρs hm) X).1 := by
  have hhemi : ∀ y, p1g49Tx C τ κ x y ∈ ncM_hemi (u y) := fun y =>
    lt_of_lt_of_le (by linarith) (hmar y)
  have hc := p1g6_isContSection hu.continuous (p1g49_continuous_Tx C τ κ ha) hhemi
  have hr := p1g49_SB_isRep C τ κ GB hu hDu hρ hρs hm ha hXl hX1 hX2 hX3 hρ1 hmar
  have hmem : p1g36SB hu hDu GB δs h0s hmonos (p1g48Coef τ κ hu As hDu hρ hρs hm) 0 X ∈
      sectionSpace (p1g14C hu As hDu δs h0s hmonos).A (p1g14C hu As hDu δs h0s hmonos).δ
        (p1g14C hu As hDu δs h0s hmonos).h0 (p1g14C hu As hDu δs h0s hmonos).hmono :=
    Submodule.le_topologicalClosure _ ⟨_, hc, fun _ _ hxy => absurd hxy (notMem_empty _), hr⟩
  refine ⟨hc, ?_⟩
  rw [p1g36F_val, p1g10Pr_fix _ hmem]
  exact hr

end Rep

end GWMemoir
