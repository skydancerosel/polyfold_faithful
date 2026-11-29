import GWMemoir.Comp51Fam

/-!
# Theorem 5.1, part 5: the derivative in the parameter and all orders

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.1, Theorem 5.1
and Lemma 5.3 (the induction on the tangent maps).

For `u ∈ E_{m+1}`, the map `p ↦ b_p · (u ∘ ψ̄_p) ∈ E_m` has the derivative
`q ↦ (∂_p b · q) (u ∘ ψ̄_p) + b_p (∂_p Ψ · q)₁ ((∂_s u) ∘ ψ̄_p) + b_p (∂_p Ψ · q)₂ ((∂_t u) ∘ ψ̄_p)`.
Each of the three terms is again of the form `b' · (v ∘ ψ̄')` for parameters `(p, q) ∈ P × P`, with
`(b', Ψ')` satisfying `c51_Hyp` on `B × P` (`c51_Hyp.d1`, `c51_Hyp.d2`, `c51_Hyp.d3`).

* **`c51_famD`**: the derivative in the sense of `FamD`;
* **`c51_isScFam`**: the family is in the class `IsScFam n` for every `n`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (δ_nonneg FamC FamD IsScFam Zs Ws jSc dsW dtW inclSc)
open GWMemoir.Reparam255 (rp255_dP rp255_dΨ rp255_b1 rp255_b2 rp255_b3 rp255_Ψ1
  rp255_contDiff_dPar rp255_contDiff_base rp255_dP_mul_comp rp255_hasFDerivAt_L2 rp255_lift)

noncomputable section

namespace GWMemoir.Comp51

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {B : Set P} {b : P × (ℝ × ℝ) → ℝ} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ}

/-! ## 1. The hypotheses for the three new families -/

lemma c51_fderiv_Ψ1 (hΨ : ContDiff ℝ ∞ Ψ) (z : (P × P) × (ℝ × ℝ)) :
    _root_.fderiv ℝ (rp255_Ψ1 Ψ) z =
      (ContinuousLinearMap.compL ℝ ((P × P) × (ℝ × ℝ)) (P × (ℝ × ℝ)) (ℝ × ℝ)).flip c51_π
        (_root_.fderiv ℝ Ψ (z.1.1, z.2)) := by
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  have e : rp255_Ψ1 Ψ = Ψ ∘ c51_π := rfl
  rw [e, fderiv_comp _ ((hΨ.differentiable (by simp)) _) c51_π.differentiableAt,
    ContinuousLinearMap.fderiv]
  rfl

lemma c51_Hyp.bdd_Ψ1 (h : c51_Hyp B b Ψ) :
    c51_Bdd (B ×ˢ (univ : Set P)) fun z => _root_.fderiv ℝ (rp255_Ψ1 Ψ) z := by
  have e : (fun z => _root_.fderiv ℝ (rp255_Ψ1 Ψ) z) = fun z : (P × P) × (ℝ × ℝ) =>
      (ContinuousLinearMap.compL ℝ ((P × P) × (ℝ × ℝ)) (P × (ℝ × ℝ)) (ℝ × ℝ)).flip c51_π
        (_root_.fderiv ℝ Ψ (z.1.1, z.2)) := funext (c51_fderiv_Ψ1 h.smooth_Ψ)
  rw [e]
  exact (h.bdd_Ψ.lift (contDiff_fderiv_inf h.smooth_Ψ)).clm_comp
    (rp255_contDiff_base (contDiff_fderiv_inf h.smooth_Ψ)) _

lemma c51_dΨ_per (h : c51_Hyp B b Ψ) (z : P × P) (s t : ℝ) :
    rp255_dΨ Ψ (z, (s, t + 1)) = rp255_dΨ Ψ (z, (s, t)) := by
  have e : (fun p' => Ψ (p', (s, t + 1))) = fun p' => Ψ (p', (s, t)) + (0, 1) :=
    funext fun p' => h.per_Ψ p' s t
  simp only [rp255_dΨ]
  rw [e, fderiv_add_const]

lemma c51_Hyp.det1 (h : c51_Hyp B b Ψ) :
    ∀ z₀ ∈ B ×ˢ (univ : Set P), ∃ c > 0, ∀ᶠ z in 𝓝 z₀, ∀ x,
      c ≤ |(_root_.fderiv ℝ (fun y => rp255_Ψ1 Ψ (z, y)) x).det| := by
  intro z₀ hz₀
  obtain ⟨c, hc, hev⟩ := h.det z₀.1 hz₀.1
  exact ⟨c, hc, (continuous_fst.tendsto z₀).eventually hev⟩

lemma c51_Hyp.disp1 (h : c51_Hyp B b Ψ) :
    ∀ z₀ ∈ B ×ˢ (univ : Set P), ∃ M, ∀ᶠ z in 𝓝 z₀, ∀ x, |(rp255_Ψ1 Ψ (z, x)).1 - x.1| ≤ M := by
  intro z₀ hz₀
  obtain ⟨M, hev⟩ := h.disp z₀.1 hz₀.1
  exact ⟨M, (continuous_fst.tendsto z₀).eventually hev⟩

lemma c51_Hyp.d1 (h : c51_Hyp B b Ψ) :
    c51_Hyp (B ×ˢ (univ : Set P)) (rp255_b1 b) (rp255_Ψ1 Ψ) where
  isOpen := h.isOpen.prod isOpen_univ
  smooth_b := rp255_contDiff_dPar h.smooth_b
  smooth_Ψ := rp255_contDiff_base h.smooth_Ψ
  per_b z s t := by
    have e : (fun p' => b (p', (s, t + 1))) = fun p' => b (p', (s, t)) :=
      funext fun p' => h.per_b p' s t
    simp only [rp255_b1, rp255_dP]
    rw [e]
  per_Ψ z s t := h.per_Ψ z.1 s t
  inj z hz := h.inj z.1 hz.1
  bdd_b := h.bdd_b.dirP h.smooth_b
  bdd_Ψ := h.bdd_Ψ1
  det := h.det1
  disp := h.disp1

lemma c51_Hyp.d2 (h : c51_Hyp B b Ψ) :
    c51_Hyp (B ×ˢ (univ : Set P)) (rp255_b2 b Ψ) (rp255_Ψ1 Ψ) where
  isOpen := h.isOpen.prod isOpen_univ
  smooth_b := (rp255_contDiff_base h.smooth_b).mul
    (contDiff_fst.comp (rp255_contDiff_dPar h.smooth_Ψ))
  smooth_Ψ := rp255_contDiff_base h.smooth_Ψ
  per_b z s t := by simp only [rp255_b2]; rw [h.per_b, c51_dΨ_per h]
  per_Ψ z s t := h.per_Ψ z.1 s t
  inj z hz := h.inj z.1 hz.1
  bdd_b := (h.bdd_b.lift h.smooth_b).mul (rp255_contDiff_base h.smooth_b)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp (rp255_contDiff_dPar h.smooth_Ψ))
    (h.bdd_Ψ.dΨ h.smooth_Ψ (ContinuousLinearMap.fst ℝ ℝ ℝ))
  bdd_Ψ := h.bdd_Ψ1
  det := h.det1
  disp := h.disp1

lemma c51_Hyp.d3 (h : c51_Hyp B b Ψ) :
    c51_Hyp (B ×ˢ (univ : Set P)) (rp255_b3 b Ψ) (rp255_Ψ1 Ψ) where
  isOpen := h.isOpen.prod isOpen_univ
  smooth_b := (rp255_contDiff_base h.smooth_b).mul
    (contDiff_snd.comp (rp255_contDiff_dPar h.smooth_Ψ))
  smooth_Ψ := rp255_contDiff_base h.smooth_Ψ
  per_b z s t := by simp only [rp255_b3]; rw [h.per_b, c51_dΨ_per h]
  per_Ψ z s t := h.per_Ψ z.1 s t
  inj z hz := h.inj z.1 hz.1
  bdd_b := (h.bdd_b.lift h.smooth_b).mul (rp255_contDiff_base h.smooth_b)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp (rp255_contDiff_dPar h.smooth_Ψ))
    (h.bdd_Ψ.dΨ h.smooth_Ψ (ContinuousLinearMap.snd ℝ ℝ ℝ))
  bdd_Ψ := h.bdd_Ψ1
  det := h.det1
  disp := h.disp1

/-! ## 2. The derivative family -/

variable (ℓ : ℕ) (δs : ℕ → ℝ) (h0 : 0 ≤ δs 0) (hmono : StrictMono δs)

/-- **The derivative family** `T'(p, q) : E¹ → E`:
`u ↦ b₁ (u ∘ ψ̄_p) + b₂ ((∂_s u) ∘ ψ̄_p) + b₃ ((∂_t u) ∘ ψ̄_p)`. -/
def c51_T' (b : P × (ℝ × ℝ) → ℝ) (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (z : P × P) :
    ScOperator (Zs δs h0 hmono ℓ).shift (Zs δs h0 hmono ℓ) :=
  ((ScOperator.id _).comp ((c51_core ℓ δs h0 hmono (rp255_b1 b) (rp255_Ψ1 Ψ) z).comp
      (inclSc _)) +
    (ScOperator.id _).comp ((c51_core ℓ δs h0 hmono (rp255_b2 b Ψ) (rp255_Ψ1 Ψ) z).comp
      ((jSc δs h0 hmono ℓ).comp (dsW δs h0 hmono ℓ)))) +
  (ScOperator.id _).comp ((c51_core ℓ δs h0 hmono (rp255_b3 b Ψ) (rp255_Ψ1 Ψ) z).comp
      ((jSc δs h0 hmono ℓ).comp (dtW δs h0 hmono ℓ)))

/-- The class `IsScFam n` passes from the three coefficient families to `T'`. -/
lemma c51_isScFam_T' {n : ℕ}
    (h1 : IsScFam n (P × P) (Zs δs h0 hmono ℓ) (Zs δs h0 hmono ℓ) (B ×ˢ univ)
      (c51_core ℓ δs h0 hmono (rp255_b1 b) (rp255_Ψ1 Ψ)))
    (h2 : IsScFam n (P × P) (Zs δs h0 hmono ℓ) (Zs δs h0 hmono ℓ) (B ×ˢ univ)
      (c51_core ℓ δs h0 hmono (rp255_b2 b Ψ) (rp255_Ψ1 Ψ)))
    (h3 : IsScFam n (P × P) (Zs δs h0 hmono ℓ) (Zs δs h0 hmono ℓ) (B ×ˢ univ)
      (c51_core ℓ δs h0 hmono (rp255_b3 b Ψ) (rp255_Ψ1 Ψ))) :
    IsScFam n (P × P) (Zs δs h0 hmono ℓ).shift (Zs δs h0 hmono ℓ) (B ×ˢ univ)
      (c51_T' ℓ δs h0 hmono b Ψ) :=
  ((h1.sandwich (ScOperator.id _) (inclSc _)).add
    (h2.sandwich (ScOperator.id _) ((jSc δs h0 hmono ℓ).comp (dsW δs h0 hmono ℓ)))).add
    (h3.sandwich (ScOperator.id _) ((jSc δs h0 hmono ℓ).comp (dtW δs h0 hmono ℓ)))

local notation "hdm" m => δ_nonneg δs h0 hmono m

/-- `T'(p, q)` on a test function, as a function: `∂_p (b(p, x) φ(Ψ(p, x))) q`. -/
lemma c51_coeFn_T'_toH (h : c51_Hyp B b Ψ) {p : P} (hp : p ∈ B) (q : P) (m : ℕ)
    {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    (valCLM (ℓ + m) (hdm m) (c51_T' ℓ δs h0 hmono b Ψ (p, q) m
        (toH (ℓ + (m + 1)) (hdm (m + 1)) hφ)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => rp255_dP (fun z => b z * φ (Ψ z)) (p, x) q := by
  have hpq : (p, q) ∈ B ×ˢ (univ : Set P) := ⟨hp, mem_univ _⟩
  have e1 := c51_coeFn_opH_of_val (h.d1.ok hpq)
    (inclH (hdm m) (hdm (m + 1)) (Nat.le_succ _) (hmono (Nat.lt_succ_self m)).le
      (toH (ℓ + (m + 1)) (hdm (m + 1)) hφ)) hφ rfl
  have e2 := c51_coeFn_opH_of_val (h.d2.ok hpq)
    (jSc δs h0 hmono ℓ m (dsW δs h0 hmono ℓ m (toH (ℓ + (m + 1)) (hdm (m + 1)) hφ))) hφ.ds (by
      show valCLM (ℓ + m) (hdm (m + 1)) (dsH (ℓ + m) (hdm (m + 1))
        (toH (ℓ + m + 1) (hdm (m + 1)) hφ)) = _
      rw [dsH_toH]; rfl)
  have e3 := c51_coeFn_opH_of_val (h.d3.ok hpq)
    (jSc δs h0 hmono ℓ m (dtW δs h0 hmono ℓ m (toH (ℓ + (m + 1)) (hdm (m + 1)) hφ))) hφ.dt (by
      show valCLM (ℓ + m) (hdm (m + 1)) (dtH (ℓ + m) (hdm (m + 1))
        (toH (ℓ + m + 1) (hdm (m + 1)) hφ)) = _
      rw [dtH_toH]; rfl)
  set u := toH (ℓ + (m + 1)) (hdm (m + 1)) hφ
  set X1 := c51_opH (fun x => rp255_Ψ1 Ψ ((p, q), x)) (ℓ + m) (hdm m)
    (fun x => rp255_b1 b ((p, q), x))
    (inclH (hdm m) (hdm (m + 1)) (Nat.le_succ _) (hmono (Nat.lt_succ_self m)).le u)
  set X2 := c51_opH (fun x => rp255_Ψ1 Ψ ((p, q), x)) (ℓ + m) (hdm m)
    (fun x => rp255_b2 b Ψ ((p, q), x)) (jSc δs h0 hmono ℓ m (dsW δs h0 hmono ℓ m u))
  set X3 := c51_opH (fun x => rp255_Ψ1 Ψ ((p, q), x)) (ℓ + m) (hdm m)
    (fun x => rp255_b3 b Ψ ((p, q), x)) (jSc δs h0 hmono ℓ m (dtW δs h0 hmono ℓ m u))
  have eq : c51_T' ℓ δs h0 hmono b Ψ (p, q) m u = X1 + X2 + X3 := rfl
  rw [eq, map_add, map_add]
  filter_upwards [Lp.coeFn_add (valCLM (ℓ + m) (hdm m) X1 + valCLM (ℓ + m) (hdm m) X2)
      (valCLM (ℓ + m) (hdm m) X3),
    Lp.coeFn_add (valCLM (ℓ + m) (hdm m) X1) (valCLM (ℓ + m) (hdm m) X2), e1, e2, e3]
    with x a1 a2 a3 a4 a5
  rw [a1, Pi.add_apply, a2, Pi.add_apply, a4, a5,
    rp255_dP_mul_comp h.smooth_b h.smooth_Ψ hφ.smooth]
  erw [a3]
  rfl

/-- **The derivative in the parameter** (`FamD`): for `u ∈ E_{m+1}`, `p ↦ b_p · (u ∘ ψ̄_p) ∈ E_m`
has the derivative `q ↦ T'(p, q) u` at every `p ∈ B`. -/
theorem c51_famD [FiniteDimensional ℝ P] (h : c51_Hyp B b Ψ) :
    FamD B (c51_core ℓ δs h0 hmono b Ψ) (c51_T' ℓ δs h0 hmono b Ψ) := by
  intro m ξ p hp
  set T' := c51_T' ℓ δs h0 hmono b Ψ with hT'
  have hS := dense_test (ℓ + (m + 1)) (hdm (m + 1))
  have hlin : ∀ p ∈ B, ∀ q₁ q₂ (w : H (ℓ + (m + 1)) (hdm (m + 1))),
      T' (p, q₁ + q₂) m w = T' (p, q₁) m w + T' (p, q₂) m w := by
    intro p hp q₁ q₂ w
    refine hS.induction (P := fun w => T' (p, q₁ + q₂) m w = T' (p, q₁) m w + T' (p, q₂) m w)
      ?_ (isClosed_eq (T' _ m).continuous ((T' _ m).continuous.add (T' _ m).continuous)) w
    rintro _ ⟨φ, hφ, rfl⟩
    refine valCLM_injective (m := ℓ + m) (hδ := hdm m)
      ((Lp.ext ?_).trans (map_add (valCLM (ℓ + m) (hdm m)) _ _).symm)
    filter_upwards [c51_coeFn_T'_toH ℓ δs h0 hmono h hp (q₁ + q₂) m hφ,
      c51_coeFn_T'_toH ℓ δs h0 hmono h hp q₁ m hφ,
      c51_coeFn_T'_toH ℓ δs h0 hmono h hp q₂ m hφ,
      Lp.coeFn_add (valCLM (ℓ + m) (hdm m) (T' (p, q₁) m (toH _ _ hφ)))
        (valCLM (ℓ + m) (hdm m) (T' (p, q₂) m (toH _ _ hφ)))] with x e1 e2 e3 e4
    rw [e1, e4, Pi.add_apply, e2, e3, map_add]
  have hsmul : ∀ p ∈ B, ∀ (c : ℝ) q (w : H (ℓ + (m + 1)) (hdm (m + 1))),
      T' (p, c • q) m w = c • T' (p, q) m w := by
    intro p hp c q w
    refine hS.induction (P := fun w => T' (p, c • q) m w = c • T' (p, q) m w)
      ?_ (isClosed_eq (T' _ m).continuous ((T' _ m).continuous.const_smul c)) w
    rintro _ ⟨φ, hφ, rfl⟩
    refine valCLM_injective (m := ℓ + m) (hδ := hdm m)
      ((Lp.ext ?_).trans (map_smul (valCLM (ℓ + m) (hdm m)) c _).symm)
    filter_upwards [c51_coeFn_T'_toH ℓ δs h0 hmono h hp (c • q) m hφ,
      c51_coeFn_T'_toH ℓ δs h0 hmono h hp q m hφ,
      Lp.coeFn_smul c (valCLM (ℓ + m) (hdm m) (T' (p, q) m (toH _ _ hφ)))] with x e1 e2 e3
    rw [e1, e3, Pi.smul_apply, e2, map_smul]
  have hGc : ContinuousOn (fun z : (P × P) × H (ℓ + (m + 1)) (hdm (m + 1)) => T' z.1 m z.2)
      ((B ×ˢ univ) ×ˢ univ) :=
    (c51_isScFam_T' ℓ δs h0 hmono (n := 0) (c51_famC ℓ δs h0 hmono h.d1)
      (c51_famC ℓ δs h0 hmono h.d2) (c51_famC ℓ δs h0 hmono h.d3)) m
  have key := rp255_lift (P := P) (Xs := H (ℓ + (m + 1)) (hdm (m + 1))) (Y := H (ℓ + m) (hdm m))
    (Z := Lp ℝ 2 cyl) (valCLM (ℓ + m) (hdm m)) valCLM_injective h.isOpen
    (fun p' => (c51_core ℓ δs h0 hmono b Ψ p' m).comp ((Zs δs h0 hmono ℓ).incl m))
    (fun z => T' z m) hGc hlin hsmul hS ?_ ξ p hp
  · obtain ⟨L, hL, hLq⟩ := key
    exact ⟨L, hL, hLq⟩
  rintro _ ⟨φ, hφ, rfl⟩ p hp
  let Lq : P →ₗ[ℝ] Lp ℝ 2 cyl :=
    { toFun := fun q => valCLM (ℓ + m) (hdm m) (T' (p, q) m (toH _ _ hφ))
      map_add' := fun q₁ q₂ => by
        simp only; rw [hlin p hp]; exact map_add (valCLM (ℓ + m) (hdm m)) _ _
      map_smul' := fun c q => by
        simp only; rw [hsmul p hp]; exact map_smul (valCLM (ℓ + m) (hdm m)) c _ }
  refine ⟨LinearMap.toContinuousLinearMap Lq, ?_, fun q => rfl⟩
  -- the cut-off: `b(p', x) φ(Ψ(p', x))` vanishes for `|x¹| > R + M` and `p'` near `p`
  obtain ⟨M, hM⟩ := h.disp p hp
  have hU : {p' | ∀ x, |(Ψ (p', x)).1 - x.1| ≤ M} ∩ B ∈ 𝓝 p :=
    Filter.inter_mem hM (h.isOpen.mem_nhds hp)
  obtain ⟨ρ, hρs, hρ0, hρ1⟩ := c51_exists_cutP hU
  obtain ⟨R, hR⟩ := hφ.bddSupp
  set G : P × (ℝ × ℝ) → ℝ := fun z => b z * φ (Ψ z) with hG_def
  have hGs : ContDiff ℝ ∞ G := h.smooth_b.mul (hφ.smooth.comp h.smooth_Ψ)
  have hφv : ∀ z : P × (ℝ × ℝ), R < |(Ψ z).1| → φ (Ψ z) = 0 := fun z hz => by
    have := hR (Ψ z).1 (Ψ z).2 hz
    rwa [Prod.mk.eta] at this
  have hGv : ∀ p' ∈ {p' | ∀ x, |(Ψ (p', x)).1 - x.1| ≤ M} ∩ B, ∀ x : ℝ × ℝ,
      R + M < |x.1| → G (p', x) = 0 := fun p' hp' x hx => by
    simp only [G]
    rw [c51_vanish_of_disp (G := fun z => φ (Ψ z)) hφv hp'.1 x hx, mul_zero]
  refine rp255_hasFDerivAt_L2 (c51_compact_K (R + M)) (G := c51_cut ρ G)
    (c51_contDiff_cut hρs hGs) (c51_cut_vanish hρ0 hGv) ?_ _ ?_
  · filter_upwards [h.isOpen.mem_nhds hp, hρ1] with p' hp' hρp'
    refine (c51_coeFn_opH_of_val (h.ok hp') _ hφ rfl).trans ?_
    filter_upwards [c51_ae_strip] with x hx
    exact (c51_cut_eq G hρp' hx).symm
  · intro q
    filter_upwards [c51_coeFn_T'_toH ℓ δs h0 hmono h hp q m hφ, c51_ae_strip] with x e hx
    have hev : (fun p' => c51_cut ρ G (p', x)) =ᶠ[𝓝 p] fun p' => G (p', x) :=
      hρ1.mono fun p' hp' => c51_cut_eq G hp' hx
    change valCLM (ℓ + m) (hdm m) (T' (p, q) m (toH _ _ hφ)) x = _
    rw [e]
    show _root_.fderiv ℝ (fun p' => G (p', x)) p q =
      _root_.fderiv ℝ (fun p' => c51_cut ρ G (p', x)) p q
    rw [hev.fderiv_eq]

/-! ## 3. All orders -/

/-- **The family `p ↦ b_p · (· ∘ ψ̄_p)` is in the class `IsScFam n` for every `n`.** -/
theorem c51_isScFam (n : ℕ) : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {B : Set P} {b : P × (ℝ × ℝ) → ℝ} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ},
    c51_Hyp B b Ψ →
      IsScFam n P (Zs δs h0 hmono ℓ) (Zs δs h0 hmono ℓ) B (c51_core ℓ δs h0 hmono b Ψ) := by
  induction n with
  | zero => intro P _ _ _ B b Ψ h; exact c51_famC ℓ δs h0 hmono h
  | succ n ih =>
    intro P _ _ _ B b Ψ h
    exact ⟨c51_famC ℓ δs h0 hmono h, c51_T' ℓ δs h0 hmono b Ψ,
      c51_famD ℓ δs h0 hmono h,
      c51_isScFam_T' ℓ δs h0 hmono (ih h.d1) (ih h.d2) (ih h.d3)⟩

end GWMemoir.Comp51
