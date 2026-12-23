import GWMemoir.P1Hn5
import GWMemoir.P1BunR4

/-!
# The fibre maps near one node of a corner chart, for a target map depending on the point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.55,
pp. 57–60), Lemma 3.17 (pp. 72–74), §4 (pp. 101–121) and Theorem 1.12, for charts at the centres
`y ↦ M_{c(y)}(u₀(y))`.  Source and target are described by pairs `(W_q, Φ_q)` on `S² ⊔ S²` as in
`GWMemoir.P1BunR3`; the change of the target is `g⁺_z` on the first and `g⁻_w` on the second sphere.

* `p1hnRp`, `p1hnRm`: the forms `dg_z (⊕_b Φ) dD`; `p1hn6_conj`;
* **`p1hn6_glue`**: a form over the target with the parts `(1 - θ) R` and `θ R` has the glued form
  `R`;
* **`p1hn6_far`**: the far part in the coordinates of the two sides;
* **`p1hn6_exists_T`**: near a point with `a = 0` there is an sc-smooth family of fibre maps
  `F ↦ F'` with `⊕_{a'} Φ'(F') = dg^± (⊕_a Φ(F)) dD`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The forms -/

section R

/-- `dg_z (⊕_b Φ) dD` on the first sphere. -/
def p1hnRp (b : ℂ) (W : twoSpheres.S → S2) (Φ : Form E2 twoSpheres) (G : S2 → HolAutS2) (D : S2D) :
    Form E2 sphere3 := fun z => p1bucRp b W Φ (G z) D z

/-- `dg_w (⊕_b Φ) dD` on the second sphere. -/
def p1hnRm (b : ℂ) (W : twoSpheres.S → S2) (Φ : Form E2 twoSpheres) (G : S2 → HolAutS2) (D : S2D) :
    Form E2 sphere3 := fun w => p1bucRm b W Φ (G w) D w

/-- `R⁻ = I_{b'}^* R⁺`. -/
lemma p1hn6_conj {b b' : ℂ} {W : twoSpheres.S → S2} {Φ : Form E2 twoSpheres}
    {gP gM : S2 → HolAutS2} {D : S2D} (hb : b ∈ t4kΛ) {C : S2D}
    (h : ∀ w, C w = t4kI b (D (t4kI b' w))) (hg : ∀ w, gM w = gP (t4kI b' w)) (w : S2) :
    zwPull (t4kI b') (p1hnRp b W Φ gP D) w = p1hnRm b W Φ gM C w := by
  have e := p1buc7_conj (g := gP (t4kI b' w)) (W := W) (Φ := Φ) hb h w
  change _ = p1bucRm b W Φ (gM w) C w
  rw [hg w, ← e]
  rfl

end R

/-! ## 2. The glued form from the two parts -/

section Glue

variable {gP gM : S2 → HolAutS2} {D Cd : S2D} {a a' : ℂ} {W W' : twoSpheres.S → S2}
  {Φ : Form E2 twoSpheres} {η' : Section E2 twoSpheres} {S : ℝ}

/-- **A form with the parts `(1 - θ) R` and `θ R`** has the glued form `R`. -/
theorem p1hn6_glue (hS : 399 / 400 ≤ p1nnHs S) (hz : a' = 0 ↔ a = 0) (ha : ‖a‖ < 1 / 2)
    (ha' : ‖a'‖ < 1 / 2) (hc : a ≠ 0 → ∀ w, Cd w = t4kI a (D (t4kI a' w)))
    (hg : a' ≠ 0 → ∀ w, gM w = gP (t4kI a' w))
    (hwl : ∀ z : S2, 399 / 400 ≤ p1nsHt z → p1bxPre η' (Sum.inl z) = W' (Sum.inl z))
    (hwr : ∀ w : S2, p1bxPre η' (Sum.inr w) = W' (Sum.inr w))
    (hfar : ∀ z, p1bxTh S z ≠ 1 → a' = 0 ∨ zyB a' z = 1)
    {F₁ F₂ μ : Form E2 twoSpheres}
    (f1 : ∀ z : S2, F₁ (Sum.inl z) = (1 - p1bxTh S z) • p1hnRp a W Φ gP D z)
    (f2 : ∀ w : S2, F₁ (Sum.inr w) = 0)
    (n1 : ∀ z : S2, 399 / 400 ≤ p1nsHt z →
      F₂ (Sum.inl z) = (p1bu1M η' z).comp (μ (Sum.inl z)))
    (n2 : ∀ z : S2, μ (Sum.inl z) = 0 → F₂ (Sum.inl z) = 0)
    (n3 : ∀ w : S2, F₂ (Sum.inr w) = (p1bxKM η' w).comp (μ (Sum.inr w)))
    (m1 : ∀ z ∈ p1bxWp a', p1bxTh S z = 0 → μ (Sum.inl z) = 0)
    (m2 : ∀ z ∈ p1bxWp a', p1nnHs S < p1nsHt z → (p1bxTo z).comp (μ (Sum.inl z)) =
      p1bxTh S z • (p1bxTo (p1bucPm a' W' z)).comp (p1hnRp a W Φ gP D z))
    (m3 : ∀ w ∈ p1bxWm a', μ (Sum.inr w) =
      (p1bxTo (p1bucMm a' W' w)).comp (p1hnRm a W Φ gM Cd w)) :
    (∀ z, p1bucPf a' W' (F₁ + F₂) z = p1hnRp a W Φ gP D z) ∧
      (a' = 0 → ∀ w : S2, (F₁ + F₂) (Sum.inr w) = p1hnRm a W Φ gM Cd w) := by
  have hr : ∀ w ∈ p1bxWm a', (p1bxTo (W' (Sum.inr w))).comp ((F₁ + F₂) (Sum.inr w)) =
      (p1bxTo (p1bucMm a' W' w)).comp (p1hnRm a W Φ gM Cd w) := fun w hw => by
    have e : (F₁ + F₂) (Sum.inr w) = (p1bxKM η' w).comp (μ (Sum.inr w)) := by
      change F₁ (Sum.inr w) + F₂ (Sum.inr w) = _
      rw [f2, zero_add, n3]
    rw [e, ← hwr, p1buc6_To_KM, m3 w hw]
  have hs : ∀ w : S2, W' (Sum.inr w) ∈ (φp).source := fun w => by
    rw [← hwr]; exact p1bxPre_inr_source η' w
  refine ⟨fun z => p1buc6_crit ha' (fun hW => ?_) (fun h0 h => ?_), fun h0 w => ?_⟩
  · have e : (F₁ + F₂) (Sum.inl z) = (1 - p1bxTh S z) • p1hnRp a W Φ gP D z + F₂ (Sum.inl z) := by
      exact congrArg (· + F₂ (Sum.inl z)) (f1 z)
    by_cases ht : p1bxTh S z = 0
    · refine Or.inl ⟨?_, hfar z (by rw [ht]; exact zero_ne_one)⟩
      rw [e, n2 z (m1 z hW ht), ht, sub_zero, one_smul, add_zero]
    · have h8 : p1nnHs S < p1nsHt z := by
        by_contra hc'; exact ht (p1bxTh_zero (not_lt.1 hc'))
      have h9 : 399 / 400 ≤ p1nsHt z := hS.trans h8.le
      have h5 : (1 / 2 : ℝ) ≤ p1nsHt z := by linarith
      refine Or.inr ⟨by rw [← hwl z h9]; exact p1bxPre_inl_source η' h5, ?_⟩
      have e2 : (p1bxTo (W' (Sum.inl z))).comp (F₂ (Sum.inl z)) =
          p1bxTh S z • (p1bxTo (p1bucPm a' W' z)).comp (p1hnRp a W Φ gP D z) := by
        rw [n1 z h9, ← hwl z h9, ← ContinuousLinearMap.comp_assoc, p1buc6_To_M η' h5, m2 z hW h8]
      rw [e, ContinuousLinearMap.comp_add, e2, ContinuousLinearMap.comp_smul]
      by_cases h1 : p1bxTh S z = 1
      · rw [h1, sub_self, zero_smul, zero_add, one_smul]
      · rw [p1buc6_mfar (hfar z h1), ← add_smul, sub_add_cancel, one_smul]
  · have h0' : a ≠ 0 := fun e => h0 (hz.2 e)
    rw [p1hn6_conj ⟨h0', ha⟩ (hc h0') (hg h0)]
    exact hr _ (Or.inr (by
      have e := t4kI_invol (a := a') ⟨h0, ha'⟩ z
      exact fun h' => h ((congrArg (zyB a') e).symm.trans h')))
  · have h1 := hr w (Or.inl h0)
    rw [p1buc6_Mm0 h0] at h1
    exact p1buc6_eq_of_To (hs w) h1

end Glue

/-! ## 3. The far part -/

section FarPart

variable {gP : S2 → HolAutS2} {D χ χ' : S2D} {a a' : ℂ} {W W' : twoSpheres.S → S2}
  {Φ : Form E2 twoSpheres} {ξ ξ' : Section E2 sphere3} {S H H' : ℝ} {ν : Form E2 sphere3}

/-- **The far part** is `(1 - θ) dg (⊕_a Φ) dD`. -/
theorem p1hn6_far
    (hS' : ∀ y : S2, IsUnit (ncM_localAddition.transport jStd (ncMU y) (ξ' y)))
    (hx : ∀ y : S2, p1nsHt y ≤ H → ncM_localAddition.ex ⟨ncMU (χ y), ξ (χ y)⟩ = W (Sum.inl y))
    (hx' : ∀ y : S2, p1nsHt y ≤ H' →
      ncM_localAddition.ex ⟨ncMU (χ' y), ξ' (χ' y)⟩ = W' (Sum.inl y))
    (hν : ∀ y : S2, p1nsHt y ≤ H →
      (ncM_localAddition.transport jStd (ncMU (χ y)) (ξ (χ y))).comp (zwPull χ ν y) =
        Φ (Sum.inl y))
    (hrel : ∀ z, p1bucPm a' W' z = (gP z).φ (p1bucPm a W (D z)))
    (hSH : p1nnHs (S + 1) ≤ H')
    (hfar : ∀ z, p1bxTh S z ≠ 1 → p1nsHt (D z) ≤ H ∧ (a = 0 ∨ zyB a (D z) = 1) ∧
      (a' = 0 ∨ zyB a' z = 1)) :
    (∀ y, 1 - p1bxTh S (χ'.symm y) ≠ 0 →
      (gP (χ'.symm y)).φ (ncM_localAddition.ex ⟨ncMU (p1brcConj χ χ' D y), ξ
          (p1brcConj χ χ' D y)⟩) =
        ncM_localAddition.ex ⟨ncMU y, ξ' y⟩) ∧
    ∀ z, (ncM_localAddition.transport jStd (ncMU (χ' z)) (ξ' (χ' z))).comp
      (zwPull χ' (p1hnF (fun y => gP (χ'.symm y)) (fun y => 1 - p1bxTh S (χ'.symm y))
        (p1brcConj χ χ' D) ξ ξ' ν) z) =
        (1 - p1bxTh S z) • p1hnRp a W Φ gP D z := by
  have key : ∀ y, 1 - p1bxTh S (χ'.symm y) ≠ 0 →
      (gP (χ'.symm y)).φ (ncM_localAddition.ex ⟨ncMU (p1brcConj χ χ' D y), ξ
          (p1brcConj χ χ' D y)⟩) =
        ncM_localAddition.ex ⟨ncMU y, ξ' y⟩ := fun y hy => by
    obtain ⟨z, rfl⟩ : ∃ z, χ' z = y := ⟨χ'.symm y, χ'.apply_symm_apply y⟩
    rw [χ'.symm_apply_apply] at hy ⊢
    have h1 : p1bxTh S z ≠ 1 := fun h => hy (by rw [h, sub_self])
    obtain ⟨k1, k2, k3⟩ := hfar z h1
    have hz : p1nsHt z ≤ H' := by
      by_contra hc; exact h1 (p1bxTh_one (hSH.trans (not_le.1 hc).le))
    rw [p1brc3_conj_apply, hx _ k1, hx' _ hz]
    have h2 := hrel z
    rw [p1buc6_mfar k3, p1buc6_mfar k2] at h2
    exact h2.symm
  refine ⟨key, fun z => ContinuousLinearMap.ext fun v => ?_⟩
  set v' : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) χ' z v with hv'
  have e0 := p1bx7F_apply (g := gP z) (Ω := fun y => 1 - p1bxTh S (χ'.symm y))
    (D := p1brcConj χ χ' D) (ξ := ξ) (ξ' := ξ') ν (y := χ' z) (fun hy => by
      have := key _ hy; rwa [χ'.symm_apply_apply] at this) v'
  have e0' : p1hnF (fun y => gP (χ'.symm y)) (fun y => 1 - p1bxTh S (χ'.symm y)) (p1brcConj χ χ' D)
      ξ ξ' ν (χ' z) = p1bx7F (gP z) (fun y => 1 - p1bxTh S (χ'.symm y)) (p1brcConj χ χ' D) ξ ξ' ν
        (χ' z) := by
    rw [p1hnF_eq, χ'.symm_apply_apply]
  change ncM_localAddition.transport jStd (ncMU (χ' z)) (ξ' (χ' z))
    (p1hnF (fun y => gP (χ'.symm y)) (fun y => 1 - p1bxTh S (χ'.symm y)) (p1brcConj χ χ' D) ξ ξ' ν
      (χ' z) v') =
      (1 - p1bxTh S z) • p1hnRp a W Φ gP D z v
  rw [e0', e0, map_smul, χ'.symm_apply_apply]
  by_cases h1 : p1bxTh S z = 1
  · rw [h1, sub_self, zero_smul, zero_smul]
  · obtain ⟨k1, k2, -⟩ := hfar z h1
    congr 1
    have hu := ContinuousLinearMap.ext_iff.1 (Ring.mul_inverse_cancel _ (hS' (χ' z)))
    refine (hu _).trans ?_
    have e1 : ν (p1brcConj χ χ' D (χ' z))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1brcConj χ χ' D) (χ' z) v') =
          zwPull D (zwPull χ ν) z v := by
      rw [← p1brc3_conj_pull (χ' := χ')]; rfl
    have e2 := congrArg (fun T : E2 →L[ℝ] E2 => T (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D z v)) (hν _ k1)
    have e3 : p1hnRp a W Φ gP D z v = (gP z).d (p1bucPm a W (D z)) (p1bucPf a W Φ (D z)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D z v)) := rfl
    rw [e3, p1buc6_mfar k2, p1buc6_far k2, ← hx _ k1, e1]
    refine Eq.trans ?_ (congrArg ((gP z).d (ncM_localAddition.ex ⟨ncMU (χ (D z)), ξ (χ (D z))⟩)) e2)
    have e4 : p1brcConj χ χ' D (χ' z) = χ (D z) := p1brc3_conj_apply z
    rw [e4]
    rfl

end FarPart

/-! ## 4. The fibre maps -/

section Main

variable (C : NTChart sphTree2 ntCentre2) (hC1 : ∀ o, C.A.s0 o = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (GS : GlueData As)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {Bt : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck Bt)
  (hDB : P1NDense hB C.δ C.h0 C.hmono) (hGB : GlueCharts Bt) (hsB : ∀ j, Bt.s0 j = 1)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
  {P Pn : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Pn] [NormedSpace ℝ Pn] [FiniteDimensional ℝ Pn]
  {Pg : Type} [NormedAddCommGroup Pg] [NormedSpace ℝ Pg] [FiniteDimensional ℝ Pg]

set_option hygiene false in
local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "EB" => p1NEuSc hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "ηB" => p1NEta hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "SS" => (parDom V W) 0

variable {G : Set SS} {a a' : SS → ℂ} {x : SS → (EA) 0} {x' : SS → (EB) 0}
  {g : HolAutS2} {Gm Gg : Pg → S2 → HolAutS2} {Λg : Set Pg} {lf : SS → Pg} {Λ : Set P}
  {Dm Cm : P → S2D} {Nd Nc : P × S2 → S2} {κf : SS → P} {κn : SS → Pn} {B : Set Pn} {N : ℕ}
  {h₁ : ℝ} {Ψp Ψm : Pn × (ℝ × ℝ) → ℝ × ℝ} {Hr : ℝ}
  {m₁ m₂ : ℕ} {X : NodalSurface m₁} {X' : NodalSurface m₂} {Y Y' : ScBanach}
  {Rp : Form E2 X → Y 0 → Prop} {An : Form E2 X → Prop}
  {Rp' : Form E2 X' → Y' 0 → Prop} {An' : Form E2 X' → Prop}
  {Wq Wq' : SS → twoSpheres.S → S2} {Fm : SS → Form E2 X → Form E2 twoSpheres}
  {Fm' : SS → Form E2 X' → Form E2 twoSpheres}
  {In : ScOperator Y (ntFib C)} {Out' : ScOperator (ntFib C) Y'}

set_option maxHeartbeats 1600000 in
-- the statement combines the two parts of the fibre maps
include hC1 hAs GS hG hs1 hGB hsB in
/-- **The fibre maps near one node.** -/
theorem p1hn6_exists_T
    (H : P1hnRTr C hA hD hB hDB G a a' x x' g Gg Λg lf Λ Dm Cm Nd Nc κf κn B N h₁ Ψp Ψm Hr)
    (Tm : P1hnNear g Gm Gg Λg)
    {b₀ : (p1ndtD2 C.δ C.h0 C.hmono) 0} (hb₀ : P1bxBg C.δ C.h0 C.hmono b₀)
    (hbs : b₀ ∈ (p1ndtD2 C.δ C.h0 C.hmono).smooth)
    {r : ℝ} (hr0 : 0 < r) {u₀ : SS} (hu₀ : u₀ ∈ G) (h0 : a u₀ = 0)
    (hr : P1bwtRad hA C.δ C.h0 C.hmono hD As (x u₀) r)
    (hr' : P1bwtRad hB C.δ C.h0 C.hmono hDB As (x' u₀) r)
    (hsm : ∀ᶠ y in 𝓝 (x u₀), P1bxSmN C.δ C.h0 C.hmono hA hD y) (hHr : Hr < 1)
    (Ns : P1brcIn C hA hD Y Rp An G Wq Fm x In)
    (Nt : P1brcOu C hB hDB Y' Rp' G Wq' Fm' x' Out')
    (Fs : ∀ t < 1, P1brcFar C hAs Y Rp An Wq Fm u₀ t)
    (Ft : ∀ t < 1, P1brcFar C hAs Y' Rp' An' Wq' Fm' u₀ t)
    (hDh : ∀ q ∈ G, ∀ z, Hr ≤ p1nsHt z → 399 / 400 ≤ p1nsHt (Dm (κf q) z))
    (hrel : ∀ q ∈ G, ∀ z, p1bucPm (a' q) (Wq' q) z =
      (p1hnGP (a' q) (Gm (lf q)) (Gg (lf q)) z).φ (p1bucPm (a q) (Wq q) (Dm (κf q) z)))
    (hcj : ∀ q ∈ G, a q ≠ 0 → ∀ w, Cm (κf q) w = t4kI (a q) (Dm (κf q) (t4kI (a' q) w)))
    (hRadd : ∀ F₁ F₂ w₁ w₂, Rp' F₁ w₁ → Rp' F₂ w₂ → Rp' (F₁ + F₂) (w₁ + w₂))
    (hFadd : ∀ q F₁ F₂, Fm' q (F₁ + F₂) = Fm' q F₁ + Fm' q F₂) :
    ∃ (G' : Set SS) (T : SS → Y 0 →L[ℝ] Y' 0), IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧
      P1BvFib G' T ∧ ∀ q ∈ G', ∀ (F : Form E2 X) (w : Y 0), An F → Rp F w →
        ∃ F' : Form E2 X', Rp' F' (T q w) ∧
          (∀ z, p1bucPf (a' q) (Wq' q) (Fm' q F') z =
            p1hnRp (a q) (Wq q) (Fm q F) (p1hnGP (a' q) (Gm (lf q)) (Gg (lf q)))
              (Dm (κf q)) z) ∧
          (a' q = 0 → ∀ w : S2, Fm' q F' (Sum.inr w) =
            p1hnRm (a q) (Wq q) (Fm q F) (p1hnGM (a' q) (Gm (lf q)) (Gg (lf q)))
              (Cm (κf q)) w) := by
  obtain ⟨Sm₀, hSm₀⟩ := p1brc2_high hHr
  obtain ⟨Sg, hSg⟩ := Tm.exists_ht
  set Sm := max Sm₀ Sg with hSmd
  have hSm : Hr ≤ p1nnHs Sm := hSm₀.trans (p1nnHs_mono' (le_max_left _ _))
  obtain ⟨S, S', G₁, T, hS, hS1, hS4, hG₁, hu₁, hG₁G, hT, hTr⟩ := p1hn5_exists_near C hC1 hAs hA hD
    hG hs1 hB hDB hGB hsB H hb₀ hbs hr0 hu₀ h0 hr hr' hsm hHr Sm
  have hgS : p1nnHs Sg ≤ p1nnHs S := p1nnHs_mono' ((le_max_right _ _).trans hS)
  have hHS : Hr ≤ p1nnHs S := hSm.trans (p1nnHs_mono' hS)
  obtain ⟨χ, G₂, ξ, m, NA, NB₀, hχ, hG₂, hu₂, hm, hl, hc, hs, hNA, -, hF₂⟩ := Fs _
      (p1nnHs_lt_one S')
  obtain ⟨χ', G₃, ξ', m', NA₀, NB, hχ', hG₃, hu₃, hm', hl', hc', hs', -, hNB, hF₃⟩ :=
    Ft _ (p1nnHs_lt_one (S + 1))
  set G₄ : Set SS := G₁ ∩ (G₂ ∩ G₃) with hG₄
  have hG₄o : IsOpen G₄ := hG₁.inter (hG₂.inter hG₃)
  have hu₄ : u₀ ∈ G₄ := ⟨hu₁, hu₂, hu₃⟩
  have hd₄ : IsScDomain (parDom V W) G₄ := (relOpen_of_isOpen hG₄o).isScDomain
  have hΩ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun y => 1 - p1bxTh S (χ'.symm y) :=
    contMDiff_const.sub ((contMDiff_p1nsCut (p1nnHs S) (p1nnHs (S + 1))).comp χ'.symm.contMDiff)
  obtain ⟨G₅, hG₅, hu₅, hG₅s, -, R, hR, hRr⟩ := p1hn_exists_far hAs C.δ C.h0 C.hmono GS
    (u₀ := u₀) (G := G₄) hG₄o hu₄ (m := m) (m' := m') (hm.of_subset hd₄ fun q hq => hq.2.1)
    (hm'.of_subset hd₄ fun q hq => hq.2.2) hl (fun u hu => hc u hu.2.1)
    (fun u hu => hc' u hu.2.2) hs hs' Tm.isOpen
    (Tm.main.comp_pt χ'.symm.contMDiff) (Ω := fun p => 1 - p1bxTh S (χ'.symm p.2))
    (fun b _ y => (hΩ.comp contMDiff_snd).contMDiffAt)
    (H.lf_smooth.of_subset hd₄ fun q hq => hG₁G hq.1) (H.lf_maps hu₀) H.Λ_open
    (Nf := fun p => χ (Nd (p.1, χ'.symm p.2)))
    (fun κ hκ y => χ.contMDiff.contMDiffAt.comp (κ, y)
      (ContMDiffAt.comp (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (κ, y) (H.Nd_smooth κ hκ (χ'.symm y))
        (contMDiffAt_fst.prodMk (χ'.symm.contMDiff.comp contMDiff_snd).contMDiffAt)))
    (D := fun κ => p1brcConj χ χ' (Dm κ))
    (fun κ hκ y => congrArg χ (H.Nd_eq κ hκ (χ'.symm y)))
    (H.κf_smooth.of_subset hd₄ fun q hq => hG₁G hq.1) (H.maps hu₀)
  obtain ⟨ε, hε, hεS⟩ := p1bx17_small_b S
  have hca : ContinuousOn a' G := H.a'_smooth.isSc1.isSc0.continuousOn_base
  set G₆ : Set SS := G₅ ∩ a' ⁻¹' Metric.ball 0 ε with hG₆
  have hG₅G : G₅ ⊆ G := hG₅s.trans fun q hq => hG₁G hq.1
  have hG₆o : IsOpen G₆ := (hca.mono hG₅G).isOpen_inter_preimage hG₅ Metric.isOpen_ball
  have hu₆ : u₀ ∈ G₆ := ⟨hu₅, by
    change a' u₀ ∈ Metric.ball 0 ε
    rw [H.zero hu₀ h0]; exact Metric.mem_ball_self hε⟩
  have h61 : G₆ ⊆ G₁ := fun q hq => (hG₅s hq.1).1
  have h62 : G₆ ⊆ G₂ := fun q hq => (hG₅s hq.1).2.1
  have h63 : G₆ ⊆ G₃ := fun q hq => (hG₅s hq.1).2.2
  refine ⟨G₆, fun q => (NB q).comp ((R q).comp (NA q)) +
    (Out' 0 : (ntFib C) 0 →L[ℝ] Y' 0).comp ((T q).comp (In 0 : Y 0 →L[ℝ] (ntFib C) 0)), hG₆o, hu₆,
    fun q hq => hG₅G hq.1, ?_, fun q hq F w hAF hw => ?_⟩
  · exact P1BvFib.add hG₆o
      (P1BvFib.comp hG₆o (hNB.mono hG₆o h63) (P1BvFib.comp hG₆o (hR.mono hG₆o fun q hq => hq.1)
        (hNA.mono hG₆o h62)))
      (P1BvFib.comp hG₆o (P1BvFib.op hG₆o Out') (P1BvFib.comp hG₆o (hT.mono hG₆o h61)
        (P1BvFib.op hG₆o In)))
  have hqG : q ∈ G := hG₅G hq.1
  obtain ⟨hfar, hnear⟩ := hTr q (h61 hq)
  have ha := H.neck.lt_half q hqG
  have ha' := H.neck.lt_half' q hqG
  have hz := H.neck.zero_iff q hqG
  -- the near part
  obtain ⟨μ, hμa, hμr, hμ⟩ := Ns.inp F w hAF hw
  obtain ⟨hμ1, hμ2⟩ := hμ q hqG
  obtain ⟨μ', hμ'r, m1, m2, m3⟩ := hnear μ _ hμa hμr
  obtain ⟨F₂, hF₂r, hF₂q⟩ := Nt.out μ' _ hμ'r
  obtain ⟨n1, n2, n3⟩ := hF₂q q hqG
  -- the far part
  obtain ⟨hU, hx, hA', -⟩ := hF₂ q (h62 hq)
  obtain ⟨hU', hx', -, hB'⟩ := hF₃ q (h63 hq)
  obtain ⟨ν, hνa, hνr, hν⟩ := hA' F w hAF hw
  obtain ⟨k1, k2⟩ := p1hn6_far (gP := p1hnGP (a' q) (Gm (lf q)) (Gg (lf q))) (D := Dm (κf q)) (χ :=
      χ) (χ' := χ') (a := a q)
    (a' := a' q) (W := Wq q) (W' := Wq' q) (Φ := Fm q F) (S := S) (ν := ν) hU' hx hx' hν
    (hrel q hqG) le_rfl hfar
  have hDc : P1BvgHol (p1brcConj χ χ' (Dm (κf q))) :=
    p1bv_holo_trans hχ'.symm (p1bv_holo_trans (H.holD _ (H.maps hqG)) hχ)
  have hϖa := p1hnF_anti (G := fun y => p1hnGP (a' q) (Gm (lf q)) (Gg (lf q))
      (χ'.symm y)) hDc hU' k1 hνa
  have eF : p1hnF (fun y => p1hnGP (a' q) (Gm (lf q)) (Gg (lf q)) (χ'.symm y))
      (fun y => 1 - p1bxTh S (χ'.symm y)) (p1brcConj χ χ' (Dm (κf q))) (ξ q) (ξ' q) ν =
      p1hnF (fun y => Gm (lf q) (χ'.symm y)) (fun y => 1 - p1bxTh S (χ'.symm y))
        (p1brcConj χ χ' (Dm (κf q))) (ξ q) (ξ' q) ν := p1hnF_congr fun y hy =>
    p1hnGP_far (hfar (χ'.symm y) fun h' => hy (by rw [h', sub_self])).2.2
  rw [eF] at hϖa k2
  have hϖr := hRr q hq.1 ν _ hϖa hνr
  obtain ⟨F₁, hF₁r, f1, f2, f3⟩ := hB' _ _ hϖa hϖr fun y hy => by
    refine ContinuousLinearMap.ext fun v => ?_
    refine (p1hnF_van (χ' y) (by rw [χ'.symm_apply_apply, p1bxTh_one hy.le, sub_self]) v).trans ?_
    rfl
  refine ⟨F₁ + F₂, hRadd _ _ _ _ hF₁r hF₂r, ?_⟩
  rw [hFadd]
  have hhigh : ∀ z, a' q = 0 ∨ zyB (a' q) z ≠ 1 → a' q ≠ 0 → Hr ≤ p1nsHt z := fun z hz' h0' => by
    by_contra hc'
    have hb := (hεS (a' q) ⟨h0', ha'⟩ (by simpa using hq.2)).1 z ((not_le.1 hc').le.trans hHS)
    exact (hz'.resolve_left h0') hb
  have hS400 : p1nnHs S < 1 := p1nnHs_lt_one S
  refine p1hn6_glue (S := S) hS4 hz ha ha' (hcj q hqG) (fun h w => p1hnGM_ne h w) (Nt.wl q hqG)
      (Nt.wr q hqG)
    (fun z h => (hfar z h).2.2) (fun z => ?_) f3 n1 n2 n3 m1 (fun z hW hz' => ?_) fun w hW => ?_
  · by_cases ht : p1nsHt z ≤ p1nnHs (S + 1)
    · exact (f1 z ht).trans (k2 z)
    · rw [f2 z (not_le.1 ht), p1bxTh_one (not_le.1 ht).le, sub_self, zero_smul]
  · have h9 : 399 / 400 ≤ p1nsHt z := hS4.trans hz'.le
    have e1 := m2 z hW (by linarith)
    rw [p1brc4_near ha g (Dm (κf q)) (Ns.wl q hqG) (Ns.wr q hqG) hμ1 hμ2
      (hDh q hqG z (hHS.trans hz'.le)), p1buc6_MP,
      p1buc6_mcongr ha' (Nt.wl q hqG z h9) fun _ _ => Nt.wr q hqG _] at e1
    have eG : p1hnGP (a' q) (Gm (lf q)) (Gg (lf q)) z = g :=
      p1hnGP_near ha' (S₀ := S) (fun y hy => (hSg y (hgS.trans_lt hy) _ (H.lf_maps hqG)).1)
        (fun y hy => (hSg y (hgS.trans_lt hy) _ (H.lf_maps hqG)).2)
        (fun h => (hεS (a' q) ⟨h, ha'⟩ (by simpa using hq.2)).2) hW hz'
    change _ = p1bxTh S z • (p1bxTo (p1bucPm (a' q) (Wq' q) z)).comp (p1bucRp (a q) (Wq q) (Fm q F)
      (p1hnGP (a' q) (Gm (lf q)) (Gg (lf q)) z) (Dm (κf q)) z)
    rw [eG]
    exact e1
  · rw [m3 w hW]
    change _ = (p1bxTo (p1bucMm (a' q) (Wq' q) w)).comp (p1bucRm (a q) (Wq q) (Fm q F)
      (p1hnGM (a' q) (Gm (lf q)) (Gg (lf q)) w) (Cm (κf q)) w)
    rw [p1hnGM_far ha' hW]
    change (p1bxTo (p1bxMM (a' q) (ηB (x' q)) w)).comp
      (p1bxOmM (Gg (lf q) w) (Cm (κf q)) (a q) (ηA (x q)) μ w) = _
    generalize Gg (lf q) w = g
    have eM : p1bxOmM g (Cm (κf q)) (a q) (ηA (x q)) μ w =
        p1bucRm (a q) (p1bxPre (ηA (x q))) (p1bucOm (ηA (x q)) μ) g (Cm (κf q)) w := by
      change (g.d (p1bxMM (a q) (ηA (x q)) (Cm (κf q) w))).comp
        (zwPull (Cm (κf q)) (p1bxWM (a q) (ηA (x q)) μ) w) = _
      rw [p1buc6_WM ha]; rfl
    rw [eM, p1buc6_MM]
    by_cases h0' : a' q = 0
    · have h0'' := hz.1 h0'
      rw [p1buc6_Mm0 h0', p1buc6_Mm0 h0']
      refine congrArg₂ (fun (p : S2) (L : E2 →L[ℝ] E2) => (p1bxTo p).comp L) (Nt.wr q hqG w) ?_
      refine ContinuousLinearMap.ext fun v => ?_
      change g.d (p1bucMm (a q) (p1bxPre (ηA (x q))) (Cm (κf q) w))
        (p1bucMf (a q) (p1bxPre (ηA (x q))) (p1bucOm (ηA (x q)) μ) (Cm (κf q) w) _) =
        g.d (p1bucMm (a q) (Wq q) (Cm (κf q) w)) (p1bucMf (a q) (Wq q) (Fm q F) (Cm (κf q) w) _)
      rw [p1buc6_Mm0 h0'', p1buc6_Mm0 h0'', p1buc6_Mf0 h0'', p1buc6_Mf0 h0'']
      exact congrArg₂ (fun (p : S2) (L : E2 →L[ℝ] E2) => g.d p (L _))
        (Ns.wr q hqG (Cm (κf q) w)) (hμ2 (Cm (κf q) w)).symm
    · have h0'' : a q ≠ 0 := fun e => h0' (hz.2 e)
      have hy : Hr ≤ p1nsHt (t4kI (a' q) w) := hhigh _ (Or.inr (hW.resolve_left h0')) h0'
      have hy4 : 399 / 400 ≤ p1nsHt (Dm (κf q) (t4kI (a' q) w)) := hDh q hqG _ hy
      have e1 : p1bucMm (a' q) (p1bxPre (ηB (x' q))) w = p1bucMm (a' q) (Wq' q) w := by
        have hS9 : 399 / 400 ≤ p1nsHt (t4kI (a' q) w) := by
          by_contra hc'
          have hb := (hεS (a' q) ⟨h0', ha'⟩ (by simpa using hq.2)).1 (t4kI (a' q) w)
            ((not_le.1 hc').le.trans hS4)
          exact (hW.resolve_left h0') hb
        have h3 := p1buc6_mcongr (z := t4kI (a' q) w) ha' (Nt.wl q hqG _ hS9)
          fun _ _ => Nt.wr q hqG _
        rw [p1buc6_Pm1 h0', p1buc6_Pm1 h0'] at h3
        rw [p1buc6_Mm1 h0', p1buc6_Mm1 h0', h3]
      rw [e1, ← p1buc7_conj ⟨h0'', ha⟩ (hcj q hqG h0''), ← p1buc7_conj ⟨h0'', ha⟩ (hcj q hqG h0'')]
      congr 1
      have e2 : p1bucRp (a q) (p1bxPre (ηA (x q))) (p1bucOm (ηA (x q)) μ) g (Dm (κf q))
          (t4kI (a' q) w) = p1bucRp (a q) (Wq q) (Fm q F) g (Dm (κf q)) (t4kI (a' q) w) :=
        p1buc7_Rp_congr (p1buc6_mcongr ha (Ns.wl q hqG _ hy4) fun _ _ => Ns.wr q hqG _)
          (p1buc6_congr ha (Ns.wl q hqG _ hy4) (hμ1 _ hy4).symm
            fun _ _ => ⟨Ns.wr q hqG _, (hμ2 _).symm⟩)
      exact congrArg (fun L : E2 →L[ℝ] E2 => L.comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI (a' q)) w : E2 →L[ℝ] E2)) e2

end Main

end GWMemoir
