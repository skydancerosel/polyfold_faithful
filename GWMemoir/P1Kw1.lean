import GWMemoir.P1Hs9
import GWMemoir.P1Kj22

/-!
# Trivialisations of the forms along the maps near a smooth map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and §4.3
(pp. 113-115), for the target `S²`.

In the memoir the charts of the bundle `W` near a map `u` are `(η, ξ) ↦ Γ(exp_u η, ξ)`, where
`Γ(exp_p v, ·) : T_p Q → T_{exp_p v} Q` is the parallel transport of a complex connection along
`t ↦ exp_p(t v)`.  Only the following properties of `Γ` are used: it is smooth near the zero section,
complex linear, and the identity for `v = 0`.

* **`P1kwTr L`**: such a family `Γ(p, v) : T_p S² → T_{ex_p v} S²` for a local addition `L`;
* `P1kwTr.n`, `P1kwTr.D`: `Γ` completed to `ℝ³`, and the vectors near `0` for which `Γ` is
  invertible and `ex_p v` lies in the hemisphere of `p`;
* `P1kwTr.m`, `P1kwTr.mi`: the products `Γ₀⁻¹ Γ` and `Γ⁻¹ Γ₀` in `ℝ³`, where `Γ₀` is the transport of
  `GWMemoir.ncM_localAddition`; `P1kwTr.m_incD`, `P1kwTr.mi_incD`, and their smoothness;
* `p1kw_exists_coefs`, **`p1kw_mul`**: the multiplication of the forms along `u` by a smooth function
  of `y` and of a small section `η(y)`, as fibre maps which are sc-smooth on `[0]` and on `[1]`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory Bundle
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)

/-- **A smooth complex linear trivialisation** along the fibres of a local addition `L`: maps
`Γ(q, v) : T_q S² → T_{ex_q v} S²`, smooth near the zero section, complex linear, with
`Γ(q, 0) = id`. -/
structure P1kwTr (L : LocalAddition E2 S2) where
  /-- The maps. -/
  Γ : S2 → E2 → E2 →L[ℝ] E2
  /-- The neighbourhood of the zero section. -/
  O : Set (TangentBundle 𝐈 S2)
  isOpen : IsOpen O
  zero_mem : ∀ q : S2, (⟨q, 0⟩ : TangentBundle 𝐈 S2) ∈ O
  smooth : ContMDiffOn 𝐈.tangent 𝓘(ℝ, E3 →L[ℝ] E3) ∞
    (fun v : TangentBundle 𝐈 S2 => p1wiHat v.1 (L.ex v) (Γ v.1 v.2)) O
  comp_J : ∀ (q : S2) (v : E2), (⟨q, v⟩ : TangentBundle 𝐈 S2) ∈ O →
    (Γ q v).comp (jStd.J q) = (jStd.J (L.ex ⟨q, v⟩)).comp (Γ q v)
  zero : ∀ q : S2, Γ q 0 = ContinuousLinearMap.id ℝ E2

section Hat

/-- The rank one map `x ↦ ⟨p, x⟩ q`. -/
def p1kwN (p q : E3) : E3 →L[ℝ] E3 := (innerSL ℝ p).smulRight q

lemma p1kwN_apply (p q x : E3) : p1kwN p q x = (inner ℝ p x : ℝ) • q := rfl

lemma p1kwN_smooth : ContDiff ℝ ∞ fun r : E3 × E3 => p1kwN r.1 r.2 := by
  refine contDiff_clm_apply_iff.2 fun x => ?_
  exact (contDiff_fst.inner ℝ contDiff_const).smul contDiff_snd

lemma p1kwN_incD (p : S2) (q : E3) (x : E2) : p1kwN (p : E3) q (incD p x) = 0 := by
  rw [p1kwN_apply, inner_incD, zero_smul]

/-- `P_p + p ⊗ p = id`. -/
lemma p1kw_hat_id (p : S2) :
    p1wiHat p p (ContinuousLinearMap.id ℝ E2) + p1kwN (p : E3) (p : E3) =
      ContinuousLinearMap.id ℝ E3 := by
  refine ContinuousLinearMap.ext fun x => ?_
  set c : ℝ := inner ℝ (p : E3) x with hc
  have h1 : inner ℝ (p : E3) (x - c • (p : E3)) = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    ring
  have h2 := incD_retrD_of_perp p h1
  rw [map_sub, map_smul, p1bta_retrD_self, smul_zero, sub_zero] at h2
  change incD p (retrD p x) + c • (p : E3) = x
  rw [h2]; abel

/-- For an injective map with `n (incD p x) = incD q (T x)` the map `T` is invertible. -/
lemma p1kw_unit {p q : S2} {T : E2 →L[ℝ] E2} (h : IsUnit (p1wiHat p q T + p1kwN (p : E3) (q : E3))) :
    IsUnit T := by
  have hi : Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun x hx => ?_
    obtain ⟨U, hU⟩ := h
    have h1 : (p1wiHat p q T + p1kwN (p : E3) (q : E3)) (incD p x) = 0 := by
      change p1wiHat p q T (incD p x) + p1kwN (p : E3) (q : E3) (incD p x) = 0
      rw [p1kwN_incD, p1wiHat_apply, retrD_incD, hx, map_zero, add_zero]
    have h2 : incD p x = 0 := by
      have h3 : (↑U⁻¹ * ↑U : E3 →L[ℝ] E3) (incD p x) = 0 := by
        change (↑U⁻¹ : E3 →L[ℝ] E3) ((U : E3 →L[ℝ] E3) (incD p x)) = 0
        rw [hU, h1, map_zero]
      rwa [Units.inv_mul] at h3
    rw [← retrD_incD p x, h2, map_zero]
  exact p1nsi_isUnit hi

lemma p1kw_inv {p q : S2} {T : E2 →L[ℝ] E2} (h : IsUnit (p1wiHat p q T + p1kwN (p : E3) (q : E3)))
    (x : E2) : Ring.inverse (p1wiHat p q T + p1kwN (p : E3) (q : E3)) (incD q x) =
      incD p (Ring.inverse T x) := by
  have hT := p1kw_unit h
  have e : incD q x = (p1wiHat p q T + p1kwN (p : E3) (q : E3)) (incD p (Ring.inverse T x)) := by
    change _ = p1wiHat p q T _ + p1kwN (p : E3) (q : E3) _
    rw [p1kwN_incD, p1wiHat_apply, retrD_incD, add_zero]
    exact congrArg (incD q) (congrArg (fun S : E2 →L[ℝ] E2 => S x)
      (Ring.mul_inverse_cancel _ hT)).symm
  rw [e]
  exact congrArg (fun S : E3 →L[ℝ] E3 => S (incD p (Ring.inverse T x)))
    (Ring.inverse_mul_cancel _ h)

end Hat


/-! ## 2. The two multipliers -/

section Mul

variable {L : LocalAddition E2 S2} (T : P1kwTr L)

/-- The point `ex(q, v)` for the vector `v` of `w ∈ ℝ³`. -/
def p1kwPt (q : S2) (w : E3) : TangentBundle 𝐈 S2 := ⟨q, retrD q w⟩

/-- `Γ` in `ℝ³`, completed in the direction of the normal. -/
def P1kwTr.n (q : S2) (w : E3) : E3 →L[ℝ] E3 :=
  p1wiHat q (L.ex (p1kwPt q w)) (T.Γ q (retrD q w)) +
    p1kwN (q : E3) ((L.ex (p1kwPt q w) : S2) : E3)

/-- The vectors near `0` on which the multipliers are smooth. -/
def P1kwTr.D : Set (S2 × E3) :=
  {p | (p1kwPt p.1 p.2 ∈ T.O ∧ p1kwPt p.1 p.2 ∈ L.O) ∧ IsUnit (T.n p.1 p.2) ∧
    L.ex (p1kwPt p.1 p.2) ∈ ncM_hemi p.1}

lemma p1kwPt_smooth : ContMDiff (𝐈.prod 𝓘(ℝ, E3)) 𝐈.tangent ∞
    fun p : S2 × E3 => p1kwPt p.1 p.2 := fun x =>
  p1kj_tot (IM := 𝐈.prod 𝓘(ℝ, E3)) (x := x) contMDiffAt_fst contMDiffAt_snd

lemma p1kwPt_zero (q : S2) : p1kwPt q 0 = ⟨q, 0⟩ := by unfold p1kwPt; rw [map_zero]; rfl

lemma p1kwPt_incD (q : S2) (v : E2) : p1kwPt q (incD q v) = ⟨q, v⟩ := by
  unfold p1kwPt; rw [retrD_incD]

lemma p1kwEx_zero (q : S2) : L.ex (p1kwPt q 0) = q := by rw [p1kwPt_zero]; exact L.ex_zero q

lemma P1kwTr.n_zero (q : S2) : T.n q 0 = ContinuousLinearMap.id ℝ E3 := by
  unfold P1kwTr.n
  rw [p1kwEx_zero, map_zero, T.zero]
  exact p1kw_hat_id q

/-- `ex` is smooth on `L.O`, in terms of `(q, w)`. -/
lemma p1kwEx_smooth {p : S2 × E3} (h : p1kwPt p.1 p.2 ∈ L.O) :
    ContMDiffAt (𝐈.prod 𝓘(ℝ, E3)) 𝐈 ∞ (fun p : S2 × E3 => L.ex (p1kwPt p.1 p.2)) p :=
  (L.smooth.contMDiffAt (L.isOpen.mem_nhds h)).comp p (p1kwPt_smooth p)

lemma p1kw_coe {M : Type} [TopologicalSpace M] {H F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H] [ChartedSpace H M] {I : ModelWithCorners ℝ F H}
    {f : M → S2} {x : M} (h : ContMDiffAt I 𝐈 ∞ f x) :
    ContMDiffAt I 𝓘(ℝ, E3) ∞ (fun y => (f y : E3)) x :=
  (contMDiff_coe_sphere (n := 2) (m := ∞)).contMDiffAt.comp x h

lemma P1kwTr.n_smooth {p : S2 × E3} (h : p1kwPt p.1 p.2 ∈ T.O) (h' : p1kwPt p.1 p.2 ∈ L.O) :
    ContMDiffAt (𝐈.prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ (fun p : S2 × E3 => T.n p.1 p.2) p := by
  have h1 := (T.smooth.contMDiffAt (T.isOpen.mem_nhds h)).comp p (p1kwPt_smooth p)
  have h2 := p1kwN_smooth.contMDiff.contMDiffAt.comp p
    ((p1kw_coe (contMDiffAt_fst (I := 𝐈) (J := 𝓘(ℝ, E3)) (p := p))).prodMk_space
      (p1kw_coe (p1kwEx_smooth h')))
  exact h1.add h2

lemma P1kwTr.D_isOpen : IsOpen T.D := by
  have h0 : IsOpen {p : S2 × E3 | p1kwPt p.1 p.2 ∈ T.O ∧ p1kwPt p.1 p.2 ∈ L.O} :=
    (T.isOpen.preimage p1kwPt_smooth.continuous).inter (L.isOpen.preimage p1kwPt_smooth.continuous)
  have h1 : ContinuousOn (fun p : S2 × E3 => (T.n p.1 p.2, (inner ℝ (p.1 : E3)
      ((L.ex (p1kwPt p.1 p.2) : S2) : E3) : ℝ)))
      {p : S2 × E3 | p1kwPt p.1 p.2 ∈ T.O ∧ p1kwPt p.1 p.2 ∈ L.O} := fun p hp =>
    ((T.n_smooth hp.1 hp.2).continuousAt.prodMk
      ((continuous_subtype_val.comp continuous_fst).continuousAt.inner
        (p1kw_coe (p1kwEx_smooth hp.2)).continuousAt)).continuousWithinAt
  exact h1.isOpen_inter_preimage h0 (Units.isOpen.prod (isOpen_Ioi (a := (0 : ℝ))))

lemma P1kwTr.zero_mem_D (q : S2) : (q, (0 : E3)) ∈ T.D := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change p1kwPt q 0 ∈ _; rw [p1kwPt_zero]; exact T.zero_mem q
  · change p1kwPt q 0 ∈ _; rw [p1kwPt_zero]; exact L.zero_mem q
  · change IsUnit (T.n q 0); rw [T.n_zero]; exact isUnit_one
  · change L.ex (p1kwPt q 0) ∈ ncM_hemi q
    rw [p1kwEx_zero]
    change 0 < inner ℝ (q : E3) (q : E3)
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num

/-- `Γ₀(q, v')⁻¹ Γ(q, v)` in `ℝ³`, for the transport `Γ₀` of `ncM_localAddition`. -/
def P1kwTr.m (p : S2 × E3) : E3 →L[ℝ] E3 :=
  (p1ollGi ((p.1 : E3), ((L.ex (p1kwPt p.1 p.2) : S2) : E3))).comp (T.n p.1 p.2)

/-- `Γ(q, v)⁻¹ Γ₀(q, v')` in `ℝ³`. -/
def P1kwTr.mi (p : S2 × E3) : E3 →L[ℝ] E3 :=
  (Ring.inverse (T.n p.1 p.2)).comp
    (p1ollGm ((p.1 : E3), ((L.ex (p1kwPt p.1 p.2) : S2) : E3)))

theorem P1kwTr.m_smooth : ContMDiffOn (𝐈.prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ T.m T.D :=
  fun p hp => by
  have h1 := (p1kw_coe (contMDiffAt_fst (I := 𝐈) (J := 𝓘(ℝ, E3)) (n := ∞) (p := p))).prodMk_space
      (p1kw_coe (p1kwEx_smooth hp.1.2))
  exact (((p1oll_Gi_smooth (r := ((p.1 : E3), ((L.ex (p1kwPt p.1 p.2) : S2) : E3)))
    hp.2.2).contMDiffAt.comp p h1).clm_comp (T.n_smooth hp.1.1 hp.1.2)).contMDiffWithinAt

theorem P1kwTr.mi_smooth : ContMDiffOn (𝐈.prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ T.mi T.D :=
  fun p hp => by
  have h1 := (p1kw_coe (contMDiffAt_fst (I := 𝐈) (J := 𝓘(ℝ, E3)) (n := ∞) (p := p))).prodMk_space
      (p1kw_coe (p1kwEx_smooth hp.1.2))
  obtain ⟨U, hU⟩ := hp.2.1
  have h2 : ContDiffAt ℝ ∞ (Ring.inverse : (E3 →L[ℝ] E3) → _) (T.n p.1 p.2) := by
    rw [← hU]; exact contDiffAt_ringInverse ℝ U
  exact ((h2.contMDiffAt.comp p (T.n_smooth hp.1.1 hp.1.2)).clm_comp
    (p1oll_Gm_smooth.contDiffAt.contMDiffAt.comp p h1)).contMDiffWithinAt

variable {T} {q : S2} {v v' : E2}

lemma P1kwTr.unit (h : (q, incD q v) ∈ T.D) : IsUnit (T.Γ q v) := by
  have h1 := p1kw_unit h.2.1
  rwa [retrD_incD] at h1

theorem P1kwTr.m_incD (h : (q, incD q v) ∈ T.D)
    (he : ncM_localAddition.ex ⟨q, v'⟩ = L.ex ⟨q, v⟩) (x : E2) :
    T.m (q, incD q v) (incD q x) = incD q (Ring.inverse (ncM_localAddition.transport jStd q v')
      (T.Γ q v x)) := by
  change p1ollGi ((q : E3), ((L.ex (p1kwPt q (incD q v)) : S2) : E3))
    (p1wiHat q (L.ex (p1kwPt q (incD q v))) (T.Γ q (retrD q (incD q v))) (incD q x) +
      p1kwN (q : E3) _ (incD q x)) = _
  rw [p1kwN_incD, add_zero, p1wiHat_apply, retrD_incD, retrD_incD, p1kwPt_incD, p1oll_Gi_incD,
    ← he]
  rfl

theorem P1kwTr.mi_incD (h : (q, incD q v) ∈ T.D)
    (he : ncM_localAddition.ex ⟨q, v'⟩ = L.ex ⟨q, v⟩) (x : E2) :
    T.mi (q, incD q v) (incD q x) = incD q (Ring.inverse (T.Γ q v)
      (ncM_localAddition.transport jStd q v' x)) := by
  have h1 := p1oll_Gm_incD q v' x
  have h2 := p1kw_inv h.2.1 (ncM_localAddition.transport jStd q v' x)
  have e : ((ncM_ex ⟨q, v'⟩ : S2)) = L.ex (p1kwPt q (incD q v)) := by rw [p1kwPt_incD]; exact he
  change Ring.inverse (T.n q (incD q v)) (p1ollGm ((q : E3), _) (incD q x)) = _
  rw [← e, ← h1, e]
  refine h2.trans ?_
  change incD q (Ring.inverse (T.Γ q (retrD q (incD q v))) _) = _
  rw [retrD_incD]

end Mul

/-! ## 3. Multiplication of the forms along `u` by a smooth function of a small section -/

section Fib

variable (C : P1ggCentre)

/-- The vector `incD a v` of `e = ex(a, v)`. -/
def p1kwV (r : E3 × E3) : E3 := (inner ℝ r.1 r.2 : ℝ)⁻¹ • r.2 - r.1

lemma p1kwV_ex (a : S2) (v : E2) :
    p1kwV ((a : E3), ((ncM_localAddition.ex ⟨a, v⟩ : S2) : E3)) = incD a v := by
  have hn : ‖(a : E3) + incD a v‖ ≠ 0 := norm_ne_zero_iff.2 (ncM_lift_ne_zero a v)
  change (inner ℝ (a : E3) ((ncM_ex ⟨a, v⟩ : S2) : E3) : ℝ)⁻¹ • ((ncM_ex ⟨a, v⟩ : S2) : E3) - a = _
  rw [ncM_ex_coe, inner_smul_right, ncM_inner_lift, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ hn, one_smul, add_sub_cancel_left]

lemma p1kwV_smooth {r : E3 × E3} (h : 0 < (inner ℝ r.1 r.2 : ℝ)) : ContDiffAt ℝ ∞ p1kwV r :=
  (((contDiffAt_fst.inner ℝ contDiffAt_snd).inv h.ne').smul contDiffAt_snd).sub contDiffAt_fst

/-- **The coefficients** of the multiplication by `m(y, η(y))` for small sections `η`. -/
theorem p1kw_exists_coefs {m : S2 × E3 → E3 →L[ℝ] E3} {N : Set (S2 × E3)} (hN : IsOpen N)
    (h0 : ∀ y : S2, (y, (0 : E3)) ∈ N)
    (hm : ContMDiffOn (𝐈.prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ m N) {l₀ : Fin 1 → ℝ} (hl₀ : l₀ ≠ 0) :
    ∃ (k : P1hsCoef C.A 1 (Module.finrank ℝ E3) (Module.finrank ℝ E3)) (ε : ℝ), 0 < ε ∧
      ∀ (ξ : Section E2 sphere3),
        (∀ i, ∀ p ∈ closedDisc, ‖p1hsRd C.A ξ i p - p1hsRd C.A (0 : Section E2 sphere3) i p‖ < ε) →
        ∀ i, ∀ p ∈ closedDisc,
          (p1bt9y (C.A.center i) (C.A.ε i) p, incD (C.u (p1bt9y (C.A.center i) (C.A.ε i) p))
            (ξ (p1bt9y (C.A.center i) (C.A.ε i) p))) ∈ N ∧
          ∀ a b, k.g i a b (p1bvCoord p l₀ (p1hsRd C.A ξ i p)) =
          crd a (m (p1bt9y (C.A.center i) (C.A.ε i) p, incD (C.u (p1bt9y (C.A.center i) (C.A.ε i) p))
            (ξ (p1bt9y (C.A.center i) (C.A.ε i) p))) (Module.finBasis ℝ E3 b)) := by
  have ha' : ∀ {f : S2 → S2}, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f → ∀ (z : S2) (ε : ℝ)
      (q : P1BvArg 1), ContMDiffAt 𝓘(ℝ, P1BvArg 1) 𝓘(ℝ, E2) ∞ (fun q => f (p1ollY z ε q)) q :=
    fun hf z ε q => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) q (hf _) (p1ollY_smooth z ε q)
  have ha := ha' C.hu
  let W : Fin C.A.nd → P1BvArg 1 → S2 × E3 := fun i q =>
    (p1ollY (C.A.center i) (C.A.ε i) q, p1kwV ((C.u (p1ollY (C.A.center i) (C.A.ε i) q) : E3),
      (p1hsE C.u (C.A.center i) (C.A.ε i) q : E3)))
  let Ω₀ : Fin C.A.nd → Set (P1BvArg 1) := fun i => p1hsEO C.u 1 (C.A.center i) (C.A.ε i) ∩
    {q | p1hsE C.u (C.A.center i) (C.A.ε i) q ∈ ncM_hemi (C.u (p1ollY (C.A.center i) (C.A.ε i) q))}
  have hΩ₀ : ∀ i, IsOpen (Ω₀ i) := fun i => by
    have h1 : Continuous fun q : P1BvArg 1 => C.u (p1ollY (C.A.center i) (C.A.ε i) q) :=
      continuous_iff_continuousAt.2 fun q => (ha _ _ q).continuousAt
    have h2 : ContinuousOn (p1hsE (d := 1) C.u (C.A.center i) (C.A.ε i))
        (p1hsEO C.u 1 (C.A.center i) (C.A.ε i)) := fun q hq =>
      (p1hsE_smooth C.hu hq).continuousAt.continuousWithinAt
    have h3 : ContinuousOn (fun q : P1BvArg 1 =>
        (inner ℝ (C.u (p1ollY (C.A.center i) (C.A.ε i) q) : E3)
          (p1hsE C.u (C.A.center i) (C.A.ε i) q : E3) : ℝ))
          (p1hsEO C.u 1 (C.A.center i) (C.A.ε i)) :=
      (continuous_subtype_val.comp h1).continuousOn.inner
        (continuous_subtype_val.comp_continuousOn h2)
    exact h3.isOpen_inter_preimage (p1hsEO_isOpen C.hu _ _) (isOpen_Ioi (a := (0 : ℝ)))
  have hW : ∀ i, ∀ q ∈ Ω₀ i, ContMDiffAt 𝓘(ℝ, P1BvArg 1) (𝐈.prod 𝓘(ℝ, E3)) ∞ (W i) q :=
    fun i q hq => by
      have h1 : ContMDiffAt 𝓘(ℝ, P1BvArg 1) 𝐈 ∞
          (p1ollY (d := 1) (C.A.center i) (C.A.ε i)) q := p1ollY_smooth _ _ q
      exact h1.prodMk ((p1kwV_smooth (r := ((C.u (p1ollY (C.A.center i) (C.A.ε i) q) : E3),
        (p1hsE C.u (C.A.center i) (C.A.ε i) q : E3))) hq.2).comp q
        ((p1bv_coe (ha _ _ q)).prodMk (p1bv_coe (p1hsE_smooth C.hu hq.1)))).contMDiffAt
  let Ω : Fin C.A.nd → Set (P1BvArg 1) := fun i => Ω₀ i ∩ W i ⁻¹' N
  have hΩ : ∀ i, IsOpen (Ω i) := fun i =>
    ContinuousOn.isOpen_inter_preimage
      (fun q hq => (hW i q hq).continuousAt.continuousWithinAt) (hΩ₀ i) hN
  have hWpt : ∀ (ξ : Section E2 sphere3) (i) (p) (hp : p ∈ closedDisc),
      W i (p, l₀, p1hsRd C.A ξ i p) = (p1bt9y (C.A.center i) (C.A.ε i) p,
        incD (C.u (p1bt9y (C.A.center i) (C.A.ε i) p)) (ξ (p1bt9y (C.A.center i) (C.A.ε i) p))) :=
    fun ξ i p hp => by
      refine Prod.ext rfl ?_
      change p1kwV ((C.u (p1bt9y (C.A.center i) (C.A.ε i) p) : E3), _) = _
      rw [p1hsE_pt C.hA ξ l₀ i hp, p1kwV_ex]
  have hK : ∀ i, ∀ p ∈ closedDisc,
      (p, l₀, p1hsRd C.A (0 : Section E2 sphere3) i p) ∈ Ω i := fun i p hp => by
    refine ⟨⟨S2DegLin.place_mem_s2UDom C.hA i (closedDisc_sub_KP hp), ?_⟩, ?_⟩
    · have h := ncM_ex_mem_hemi (C.u (p1bt9y (C.A.center i) (C.A.ε i) p))
        ((0 : Section E2 sphere3) (p1bt9y (C.A.center i) (C.A.ε i) p))
      have h' := p1hsE_pt C.hA (0 : Section E2 sphere3) l₀ i hp
      exact (congrArg (· ∈ ncM_hemi (C.u (p1bt9y (C.A.center i) (C.A.ε i) p))) h').mpr h
    · change W i _ ∈ N
      rw [hWpt 0 i p hp]
      have e : incD (C.u (p1bt9y (C.A.center i) (C.A.ε i) p))
          ((0 : Section E2 sphere3) (p1bt9y (C.A.center i) (C.A.ε i) p)) = 0 := map_zero _
      rw [e]
      exact h0 _
  have hc0 : IsContSection C.u (0 : Section E2 sphere3) := by
    have h := (p1g20Sec_spec C 0).1
    have h' := h.smul 0
    rwa [zero_smul] at h'
  obtain ⟨k, e, he, H⟩ := p1hs_exists_coef C.hu C.hA hc0 hl₀ (f := fun i q => m (W i q)) hΩ
    (fun i q hq => ((hm.contMDiffAt (hN.mem_nhds hq.2)).comp q
      (hW i q hq.1)).contDiffAt.contDiffWithinAt) hK
  refine ⟨k, e, he, fun ξ hξ i p hp => ?_⟩
  obtain ⟨h1, h2⟩ := H i p hp l₀ _ (by rw [sub_self, norm_zero]; exact he) (hξ i p hp)
  refine ⟨?_, fun a b => ?_⟩
  · have h3 : W i _ ∈ N := h1.2
    rwa [hWpt ξ i p hp] at h3
  · rw [h2 a b, hWpt ξ i p hp]

/-- **Multiplication by a smooth function of a small section**, as fibre maps of the forms along
`u`: `(M ϖ)(y) = M(y) ∘ ϖ(y)` where `M(y)` is given in `ℝ³` by `m(y, η(y))`. -/
theorem p1kw_mul {m : S2 × E3 → E3 →L[ℝ] E3} {N : Set (S2 × E3)} (hN : IsOpen N)
    (h0 : ∀ y : S2, (y, (0 : E3)) ∈ N)
    (hm : ContMDiffOn (𝐈.prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ m N) :
    ∃ ε > 0, ∃ T : (parDom ℝ C.W) 0 → (p1olbFb C) 0 →L[ℝ] (p1olbFb C) 0,
      P1BvFib {p : (parDom ℝ C.W) 0 | ‖p.2‖ < ε} T ∧
      ∀ v : (parDom ℝ C.W) 0, ‖v.2‖ < ε → ∀ η : Section E2 sphere3, IsContSection C.u η →
        IsRep η v.2.1 → (∀ y : S2, (y, incD (C.u y) (η y)) ∈ N) ∧
        ∀ (M : S2 → E2 →L[ℝ] E2), (∀ (y : S2) (x : E2), m (y, incD (C.u y) (η y)) (incD (C.u y) x) =
          incD (C.u y) (M y x)) → ∀ ϖ : Form E2 sphere3, IsAntiOff jStd sphere3 C.u (p1bvMl M ϖ) →
          ∀ w : (p1olbFb C) 0, IsFormRep (A := C.A) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
              ϖ w.1 →
            IsFormRep (A := C.A) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
              (p1bvMl M ϖ) (T v w).1 := by
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto C.A rfl
  obtain ⟨As, hAs⟩ := exists_sectionAtlas_discsInCharts (E := E2) sphere3 ncMU
    contMDiff_ncMU.continuous rfl
  let l₀ : Fin 1 → ℝ := fun _ => 1
  have hl₀ : l₀ ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨k, ε, hε, hcoef⟩ := p1kw_exists_coefs C hN h0 hm hl₀
  have hF : FormsDense jStd C.A C.δ C.h0 C.hmono :=
    formsDense_of_discsInCharts rfl sphere3_chartsOnto C.hu jStd C.A C.hA C.δ C.h0 C.hmono
  obtain ⟨P, hP⟩ := p1bu1_exists_fibProj (X := sphere3) rfl sphere3_chartsOnto C.hu jStd
    C.A C.hA C.δ C.h0 C.hmono hF
  obtain ⟨I, hI⟩ := p1oll_inc_op C.hu C.A C.hA C.δ C.h0 C.hmono As C.δ C.h0 C.hmono
  obtain ⟨I₂, hI₂⟩ := p1bv_exists_transfer (p1nsCst E3 As) C.δ C.h0 C.hmono (p1nsCst E3 C.A)
    C.δ C.h0 C.hmono
  obtain ⟨R₂, hR₂⟩ := p1bv_exists_transfer (p1nsCst E3 C.A) C.δ C.h0 C.hmono (p1nsCst E3 As)
    C.δ C.h0 C.hmono
  obtain ⟨R, hR⟩ := p1oll_ret_op C.hu C.A C.hA C.δ C.h0 C.hmono As C.δ C.h0 C.hmono
  have hKp : 0 < S2DegLin.s2SupK C.hu C.A C.hA + 1 := by
    have := S2DegLin.s2SupK_nonneg C.hu C.A C.hA; linarith
  have hc0 : IsContSection C.u (0 : Section E2 sphere3) := by
    have h' := (p1g20Sec_spec C 0).1.smul 0
    rwa [zero_smul] at h'
  have hr0 : IsRep (A := C.A) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (0 : Section E2 sphere3) 0 := by
    have h' := (p1g20Sec_spec C 0).2.smul 0
    rwa [zero_smul, zero_smul] at h'
  set G' : Set ((parDom ℝ C.W) 0) :=
    {p | ‖p.2‖ < ε / (S2DegLin.s2SupK C.hu C.A C.hA + 1)} with hG'
  have hG'o : IsOpen G' := isOpen_lt continuous_snd.norm continuous_const
  have hdG : IsScDomain (parDom ℝ C.W) G' := (relOpen_of_isOpen hG'o).isScDomain
  have hS' : IsScSmooth (E := parDom ℝ C.W) (F := blocks C.A C.δ C.h0 C.hmono) G'
      fun v => v.2.1 :=
    (p1ncbIncl _).isScSmooth (isScDomain_univ _) |>.comp hdG (isScDomain_univ _)
      (((ScBanach.const ℝ).prodSndOp C.W).isScSmooth hdG) (mapsTo_univ _ _)
  have hm' : IsScSmooth (E := parDom ℝ C.W) (F := p1hsCX C.A 1 C.δ C.h0 C.hmono) G'
      fun v => (l₀, v.2.1) := by
    have h1 : IsScSmooth (E := parDom ℝ C.W) (F := ScBanach.const (Fin 1 → ℝ)) G' fun _ => l₀ :=
      UntamedCorner.isScSmooth_const hdG ((ScScale.mem_smooth_iff _).2
        fun m => ⟨l₀, by rw [ScBanach.const_toBase]⟩)
    exact h1.scPair hdG hS'
  refine ⟨ε / (S2DegLin.s2SupK C.hu C.A C.hA + 1), by positivity,
    fun v => (P 0).comp ((R 0).comp ((R₂ 0).comp
      ((p1hsC_clm k C.hu C.hA GS C.δ C.h0 C.hmono
        ((l₀, v.2.1) : (p1hsCX C.A 1 C.δ C.h0 C.hmono) 0)).comp
        ((I₂ 0).comp ((I 0).comp (p1ncbIncl hF 0)))))), ?_, ?_⟩
  · exact P1BvFib.comp hG'o (P1BvFib.op hG'o P) (P1BvFib.comp hG'o (P1BvFib.op hG'o R)
      (P1BvFib.comp hG'o (P1BvFib.op hG'o R₂) (P1BvFib.comp hG'o (p1hsFib_coef hG'o hm')
        (P1BvFib.comp hG'o (P1BvFib.op hG'o I₂)
          (P1BvFib.comp hG'o (P1BvFib.op hG'o I) (P1BvFib.op hG'o (p1ncbIncl hF)))))))
  intro v hv η hcη hrη
  have hcf := hcoef η fun i p hp => p1hs_near (hu := C.hu) (hA := C.hA) hcη hc0 hrη hr0
    (by rw [sub_zero]; exact (lt_div_iff₀ hKp).1 hv) i hp
  refine ⟨fun y => ?_, fun M hM ϖ hanti w hw => ?_⟩
  · obtain ⟨i, p, hp, rfl⟩ : ∃ i, ∃ p ∈ closedDisc, p1bt9y (C.A.center i) (C.A.ε i) p = y := by
      rcases C.A.cover y with ⟨i, p, hp, h⟩ | ⟨j, -⟩
      · exact ⟨i, p, by change _ ≤ (1 / 8 : ℝ); linarith, h.symm⟩
      · exact (isEmpty_neck_of_nodes_empty rfl C.A).elim j
    exact (hcf i p hp).1
  have f1 := hI₂ _ _ (hI _ _ hw)
  have f2 := p1hs_coef_rep (hu := C.hu) (hA := C.hA) (G := GS) hrη l₀
    (L := fun y : S2 => m (y, incD (C.u y) (η y))) (fun i p hp => (hcf i p hp).2) f1
  have f3 := hR _ _ (hR₂ _ _ f2)
  have e : p1bvMl (fun y => retrD (C.u y)) (p1bvMl (fun y : S2 => m (y, incD (C.u y) (η y)))
        (p1bvMl (fun y => incD (C.u y)) ϖ)) = p1bvMl M ϖ := by
    refine funext fun y : S2 => ContinuousLinearMap.ext fun x => ?_
    change retrD (C.u y) (m (y, incD (C.u y) (η y)) (incD (C.u y) (ϖ y x))) = M y (ϖ y x)
    rw [hM, retrD_incD]
  replace f3 := (congrArg (fun r => IsFormRep (A := C.A) (δ := C.δ) (h0 := C.h0)
    (hmono := C.hmono) r _) e).mp f3
  have hmem := formsSub_le jStd C.A C.δ C.h0 C.hmono ⟨_, hanti, f3⟩
  exact (congrArg (fun r => IsFormRep (A := C.A) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
    (p1bvMl M ϖ) r) (congrArg Subtype.val (hP _ hmem))).mpr f3

end Fib

end GWMemoir
