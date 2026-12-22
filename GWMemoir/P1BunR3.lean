import GWMemoir.P1BunR2
import GWMemoir.P1BunU7

/-!
# The fibre maps near one node from the two sides

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.55,
pp. 57–60), Lemma 3.17 (pp. 72–74), §4 (pp. 101–121) and Theorem 1.12.  A chart near a map with one
node, with a possible second node glued with a parameter `≠ 0`, is described by a map `W_q` on
`S² ⊔ S²` and a form `Φ_q(F)` along `W_q` for every vector `F` of the fibre; the forms along the
glued maps are `⊕_a Φ_q(F)`.

* `P1brcIn`, `P1brcOu`: near `e₂` and on the second sphere the pair `(W_q, Φ_q)` comes from a chart
  on two spheres, for the source and for the target;
* `P1brcFar`: at height `≤ H` on the first sphere it is given, in both directions, by the forms along
  sections near the identity of `S²`, read through a fixed diffeomorphism `χ`;
* **`p1brc3_glue`**: a form over the target with the two parts `(1 - θ) R` and `θ R` has the glued
  form `R`;
* **`p1brc3_far`**: the far part in the coordinates of the two sides.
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

/-! ## 1. The two sides -/

section Defs

variable (C : NTChart sphTree2 ntCentre2)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
  {m₀ : ℕ} {X : NodalSurface m₀} (Y : ScBanach) (Rp : Form E2 X → Y 0 → Prop)
  (An : Form E2 X → Prop)

/-- **The source pair `(W_q, Φ_q)` near `e₂` and on the second sphere** is the one of the section
`x(q)` on two spheres: `In` reads a form of the fibre on two spheres. -/
structure P1brcIn (G : Set ((parDom V W) 0)) (Wq : (parDom V W) 0 → twoSpheres.S → S2)
    (Fm : (parDom V W) 0 → Form E2 X → Form E2 twoSpheres)
    (x : (parDom V W) 0 → (p1NEuSc hA C.δ C.h0 C.hmono hD) 0)
    (In : ScOperator Y (ntFib C)) : Prop where
  wl : ∀ q ∈ G, ∀ z : S2, 399 / 400 ≤ p1nsHt z →
    p1bxPre (p1NEta hA C.δ C.h0 C.hmono hD (x q)) (Sum.inl z) = Wq q (Sum.inl z)
  wr : ∀ q ∈ G, ∀ w : S2,
    p1bxPre (p1NEta hA C.δ C.h0 C.hmono hD (x q)) (Sum.inr w) = Wq q (Sum.inr w)
  inp : ∀ F w, An F → Rp F w → ∃ μ : Form E2 twoSpheres,
    IsAntiOff jStd sphTree2.X ntCentre2.fold (μ : Form E2 sphTree2.X) ∧
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (μ : Form E2 sphTree2.X) (In 0 w).1 ∧
    ∀ q ∈ G, (∀ z : S2, 399 / 400 ≤ p1nsHt z → Fm q F (Sum.inl z) =
        (p1bu1M (p1NEta hA C.δ C.h0 C.hmono hD (x q)) z).comp (μ (Sum.inl z))) ∧
      ∀ w : S2, Fm q F (Sum.inr w) =
        (p1bxKM (p1NEta hA C.δ C.h0 C.hmono hD (x q)) w).comp (μ (Sum.inr w))

/-- **The target pair `(W_q, Φ_q)` near `e₂` and on the second sphere** is the one of the section
`x(q)` on two spheres: `Out` puts a form on two spheres into the fibre. -/
structure P1brcOu (G : Set ((parDom V W) 0)) (Wq : (parDom V W) 0 → twoSpheres.S → S2)
    (Fm : (parDom V W) 0 → Form E2 X → Form E2 twoSpheres)
    (x : (parDom V W) 0 → (p1NEuSc hA C.δ C.h0 C.hmono hD) 0)
    (Out : ScOperator (ntFib C) Y) : Prop where
  wl : ∀ q ∈ G, ∀ z : S2, 399 / 400 ≤ p1nsHt z →
    p1bxPre (p1NEta hA C.δ C.h0 C.hmono hD (x q)) (Sum.inl z) = Wq q (Sum.inl z)
  wr : ∀ q ∈ G, ∀ w : S2,
    p1bxPre (p1NEta hA C.δ C.h0 C.hmono hD (x q)) (Sum.inr w) = Wq q (Sum.inr w)
  out : ∀ (μ : Form E2 twoSpheres) (w : (ntFib C) 0),
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (μ : Form E2 sphTree2.X) w.1 → ∃ F, Rp F (Out 0 w) ∧
    ∀ q ∈ G, (∀ z : S2, 399 / 400 ≤ p1nsHt z → Fm q F (Sum.inl z) =
        (p1bu1M (p1NEta hA C.δ C.h0 C.hmono hD (x q)) z).comp (μ (Sum.inl z))) ∧
      (∀ z : S2, μ (Sum.inl z) = 0 → Fm q F (Sum.inl z) = 0) ∧
      ∀ w : S2, Fm q F (Sum.inr w) =
        (p1bxKM (p1NEta hA C.δ C.h0 C.hmono hD (x q)) w).comp (μ (Sum.inr w))

/-- **The pair `(W_q, Φ_q)` at height `≤ H` on the first sphere**, near `q₀`: with a fixed holomorphic
`χ` it is given by the forms along sections `ξ_q` near the identity, in both directions. -/
def P1brcFar (Wq : (parDom V W) 0 → twoSpheres.S → S2)
    (Fm : (parDom V W) 0 → Form E2 X → Form E2 twoSpheres) (q₀ : (parDom V W) 0) (H : ℝ) : Prop :=
  ∃ (χ : S2D) (G : Set ((parDom V W) 0)) (ξ : (parDom V W) 0 → Section E2 sphere3)
    (m : (parDom V W) 0 → (p1buCX As 1 C.δ C.h0 C.hmono) 0)
    (NA : (parDom V W) 0 → Y 0 →L[ℝ] (s2FibSc jStd hAs C.δ C.h0 C.hmono) 0)
    (NB : (parDom V W) 0 → (s2FibSc jStd hAs C.δ C.h0 C.hmono) 0 →L[ℝ] Y 0),
    P1BvgHol χ ∧ IsOpen G ∧ q₀ ∈ G ∧
    IsScSmooth (E := parDom V W) (F := p1buCX As 1 C.δ C.h0 C.hmono) G m ∧
    (∀ u, ((m u).1 : Fin 1 → ℝ) = fun _ => 1) ∧
    (∀ u ∈ G, IsContSection ncMU (ξ u) ∧
      IsRep (A := As) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (ξ u) (m u).2) ∧
    P1bx7Sm As (ξ q₀) ∧ P1BvFib G NA ∧ P1BvFib G NB ∧ ∀ u ∈ G,
      (∀ y : S2, IsUnit (ncM_localAddition.transport jStd (ncMU y) (ξ u y))) ∧
      (∀ y : S2, p1nsHt y ≤ H →
        ncM_localAddition.ex ⟨ncMU (χ y), ξ u (χ y)⟩ = Wq u (Sum.inl y)) ∧
      (∀ F w, An F → Rp F w → ∃ ν : Form E2 sphere3, IsAntiOff jStd sphere3 ncMU ν ∧
        IsFormRep (A := As) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ν (NA u w).1 ∧
        ∀ y : S2, p1nsHt y ≤ H → (ncM_localAddition.transport jStd (ncMU (χ y)) (ξ u (χ y))).comp
          (zwPull χ ν y) = Fm u F (Sum.inl y)) ∧
      ∀ (ϖ : Form E2 sphere3) (w : (s2FibSc jStd hAs C.δ C.h0 C.hmono) 0),
        IsAntiOff jStd sphere3 ncMU ϖ →
        IsFormRep (A := As) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ϖ w.1 →
        (∀ y : S2, H < p1nsHt y → ϖ (χ y) = 0) → ∃ F, Rp F (NB u w) ∧
          (∀ y : S2, p1nsHt y ≤ H → Fm u F (Sum.inl y) =
            (ncM_localAddition.transport jStd (ncMU (χ y)) (ξ u (χ y))).comp (zwPull χ ϖ y)) ∧
          (∀ y : S2, H < p1nsHt y → Fm u F (Sum.inl y) = 0) ∧
          ∀ w : S2, Fm u F (Sum.inr w) = 0

end Defs

/-! ## 2. The glued form from the two parts -/

section Glue

variable {g : HolAutS2} {D Cd : S2D} {a a' : ℂ} {W W' : twoSpheres.S → S2}
  {Φ : Form E2 twoSpheres} {η' : Section E2 twoSpheres} {S : ℝ}

/-- **A form with the parts `(1 - θ) R` and `θ R`** has the glued form `R`. -/
theorem p1brc3_glue (hS : 399 / 400 ≤ p1nnHs S) (hz : a' = 0 ↔ a = 0) (ha : ‖a‖ < 1 / 2)
    (ha' : ‖a'‖ < 1 / 2) (hc : a ≠ 0 → ∀ w, Cd w = t4kI a (D (t4kI a' w)))
    (hwl : ∀ z : S2, 399 / 400 ≤ p1nsHt z → p1bxPre η' (Sum.inl z) = W' (Sum.inl z))
    (hwr : ∀ w : S2, p1bxPre η' (Sum.inr w) = W' (Sum.inr w))
    (hfar : ∀ z, p1bxTh S z ≠ 1 → a' = 0 ∨ zyB a' z = 1)
    {F₁ F₂ μ : Form E2 twoSpheres}
    (f1 : ∀ z : S2, F₁ (Sum.inl z) = (1 - p1bxTh S z) • p1bucRp a W Φ g D z)
    (f2 : ∀ w : S2, F₁ (Sum.inr w) = 0)
    (n1 : ∀ z : S2, 399 / 400 ≤ p1nsHt z →
      F₂ (Sum.inl z) = (p1bu1M η' z).comp (μ (Sum.inl z)))
    (n2 : ∀ z : S2, μ (Sum.inl z) = 0 → F₂ (Sum.inl z) = 0)
    (n3 : ∀ w : S2, F₂ (Sum.inr w) = (p1bxKM η' w).comp (μ (Sum.inr w)))
    (m1 : ∀ z ∈ p1bxWp a', p1bxTh S z = 0 → μ (Sum.inl z) = 0)
    (m2 : ∀ z ∈ p1bxWp a', p1nnHs S < p1nsHt z → (p1bxTo z).comp (μ (Sum.inl z)) =
      p1bxTh S z • (p1bxTo (p1bucPm a' W' z)).comp (p1bucRp a W Φ g D z))
    (m3 : ∀ w ∈ p1bxWm a', μ (Sum.inr w) =
      (p1bxTo (p1bucMm a' W' w)).comp (p1bucRm a W Φ g Cd w)) :
    (∀ z, p1bucPf a' W' (F₁ + F₂) z = p1bucRp a W Φ g D z) ∧
      (a' = 0 → ∀ w : S2, (F₁ + F₂) (Sum.inr w) = p1bucRm a W Φ g Cd w) := by
  have hr : ∀ w ∈ p1bxWm a', (p1bxTo (W' (Sum.inr w))).comp ((F₁ + F₂) (Sum.inr w)) =
      (p1bxTo (p1bucMm a' W' w)).comp (p1bucRm a W Φ g Cd w) := fun w hw => by
    have e : (F₁ + F₂) (Sum.inr w) = (p1bxKM η' w).comp (μ (Sum.inr w)) := by
      change F₁ (Sum.inr w) + F₂ (Sum.inr w) = _
      rw [f2, zero_add, n3]
    rw [e, ← hwr, p1buc6_To_KM, m3 w hw]
  have hs : ∀ w : S2, W' (Sum.inr w) ∈ (φp).source := fun w => by
    rw [← hwr]; exact p1bxPre_inr_source η' w
  refine ⟨fun z => p1buc6_crit ha' (fun hW => ?_) (fun h0 h => ?_), fun h0 w => ?_⟩
  · have e : (F₁ + F₂) (Sum.inl z) = (1 - p1bxTh S z) • p1bucRp a W Φ g D z + F₂ (Sum.inl z) := by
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
          p1bxTh S z • (p1bxTo (p1bucPm a' W' z)).comp (p1bucRp a W Φ g D z) := by
        rw [n1 z h9, ← hwl z h9, ← ContinuousLinearMap.comp_assoc, p1buc6_To_M η' h5, m2 z hW h8]
      rw [e, ContinuousLinearMap.comp_add, e2, ContinuousLinearMap.comp_smul]
      by_cases h1 : p1bxTh S z = 1
      · rw [h1, sub_self, zero_smul, zero_add, one_smul]
      · rw [p1buc6_mfar (hfar z h1), ← add_smul, sub_add_cancel, one_smul]
  · have h0' : a ≠ 0 := fun e => h0 (hz.2 e)
    rw [p1buc7_conj ⟨h0', ha⟩ (hc h0')]
    exact hr _ (Or.inr (by
      have e := t4kI_invol (a := a') ⟨h0, ha'⟩ z
      exact fun h' => h ((congrArg (zyB a') e).symm.trans h')))
  · have h1 := hr w (Or.inl h0)
    rw [p1buc6_Mm0 h0] at h1
    exact p1buc6_eq_of_To (hs w) h1

end Glue

/-! ## 3. The far part -/

section FarPart

variable {g : HolAutS2} {D χ χ' : S2D} {a a' : ℂ} {W W' : twoSpheres.S → S2}
  {Φ : Form E2 twoSpheres} {ξ ξ' : Section E2 sphere3} {S H H' : ℝ} {ν : Form E2 sphere3}

/-- The domain map in the coordinates of the two sides. -/
def p1brcConj (χ χ' D : S2D) : S2D := χ'.symm.trans (D.trans χ)

lemma p1brc3_conj_apply (y : S2) : p1brcConj χ χ' D (χ' y) = χ (D y) := by
  change χ (D (χ'.symm (χ' y))) = _
  rw [χ'.symm_apply_apply]

lemma p1brc3_conj_pull (ζ : Form E2 sphere3) :
    zwPull χ' (zwPull (p1brcConj χ χ' D) ζ) = zwPull D (zwPull χ ζ) := by
  rw [← zwPull_trans, ← zwPull_trans]
  congr 1
  exact Diffeomorph.ext fun y => p1brc3_conj_apply y

/-- **The far part** is `(1 - θ) dg (⊕_a Φ) dD`. -/
theorem p1brc3_far
    (hS' : ∀ y : S2, IsUnit (ncM_localAddition.transport jStd (ncMU y) (ξ' y)))
    (hx : ∀ y : S2, p1nsHt y ≤ H → ncM_localAddition.ex ⟨ncMU (χ y), ξ (χ y)⟩ = W (Sum.inl y))
    (hx' : ∀ y : S2, p1nsHt y ≤ H' →
      ncM_localAddition.ex ⟨ncMU (χ' y), ξ' (χ' y)⟩ = W' (Sum.inl y))
    (hν : ∀ y : S2, p1nsHt y ≤ H →
      (ncM_localAddition.transport jStd (ncMU (χ y)) (ξ (χ y))).comp (zwPull χ ν y) =
        Φ (Sum.inl y))
    (hrel : ∀ z, p1bucPm a' W' z = g.φ (p1bucPm a W (D z)))
    (hSH : p1nnHs (S + 1) ≤ H')
    (hfar : ∀ z, p1bxTh S z ≠ 1 → p1nsHt (D z) ≤ H ∧ (a = 0 ∨ zyB a (D z) = 1) ∧
      (a' = 0 ∨ zyB a' z = 1)) :
    (∀ y, 1 - p1bxTh S (χ'.symm y) ≠ 0 →
      g.φ (ncM_localAddition.ex ⟨ncMU (p1brcConj χ χ' D y), ξ (p1brcConj χ χ' D y)⟩) =
        ncM_localAddition.ex ⟨ncMU y, ξ' y⟩) ∧
    ∀ z, (ncM_localAddition.transport jStd (ncMU (χ' z)) (ξ' (χ' z))).comp
      (zwPull χ' (p1bx7F g (fun y => 1 - p1bxTh S (χ'.symm y)) (p1brcConj χ χ' D) ξ ξ' ν) z) =
        (1 - p1bxTh S z) • p1bucRp a W Φ g D z := by
  have key : ∀ y, 1 - p1bxTh S (χ'.symm y) ≠ 0 →
      g.φ (ncM_localAddition.ex ⟨ncMU (p1brcConj χ χ' D y), ξ (p1brcConj χ χ' D y)⟩) =
        ncM_localAddition.ex ⟨ncMU y, ξ' y⟩ := fun y hy => by
    obtain ⟨z, rfl⟩ : ∃ z, χ' z = y := ⟨χ'.symm y, χ'.apply_symm_apply y⟩
    rw [χ'.symm_apply_apply] at hy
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
  have e0 := p1bx7F_apply (g := g) (Ω := fun y => 1 - p1bxTh S (χ'.symm y))
    (D := p1brcConj χ χ' D) (ξ := ξ) (ξ' := ξ') ν (y := χ' z) (key _) v'
  change ncM_localAddition.transport jStd (ncMU (χ' z)) (ξ' (χ' z))
    (p1bx7F g (fun y => 1 - p1bxTh S (χ'.symm y)) (p1brcConj χ χ' D) ξ ξ' ν (χ' z) v') =
      (1 - p1bxTh S z) • p1bucRp a W Φ g D z v
  rw [e0, map_smul, χ'.symm_apply_apply]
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
    have e3 : p1bucRp a W Φ g D z v = g.d (p1bucPm a W (D z)) (p1bucPf a W Φ (D z)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D z v)) := rfl
    rw [e3, p1buc6_mfar k2, p1buc6_far k2, ← hx _ k1, e1]
    refine Eq.trans ?_ (congrArg (g.d (ncM_localAddition.ex ⟨ncMU (χ (D z)), ξ (χ (D z))⟩)) e2)
    have e4 : p1brcConj χ χ' D (χ' z) = χ (D z) := p1brc3_conj_apply z
    rw [e4]
    rfl

end FarPart

end GWMemoir
