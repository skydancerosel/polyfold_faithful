import GWMemoir.P1Hd1
import GWMemoir.P1BunT30
import GWMemoir.P1BunZ10
import GWMemoir.P1OrjB2

/-!
# The twist term of `∂̄` for maps `y ↦ M_{A(y)}(w(y))`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, §4.3
(pp. 83–84) and (4.2) (p. 102), for genus `0`, `Q = ℙ¹ = S²`.

Let `A` be a smooth family of Möbius maps on a surface.  Then
`∂̄(A·w)(y) = dM_{A(y)} (∂̄w(y) + z_A(y, w(y)))`, where `z_A(y, q)` is the `(0,1)`-part at `b = y` of
the derivative of `b ↦ M_{A(y)}⁻¹ M_{A(b)}(q)`.  It contains no derivative of `w`, and is zero where
`A` is locally constant.

* `p1htD`, `p1htZ`: the derivative and its `(0,1)`-part; `p1htZ_anti`, `p1htZ_of_const`;
* **`p1ht_dbar_act`**: the formula for `∂̄(A·w)`;
* `p1htS L A u η`: the term `s_A(η)(y) = Γ(u(y), η(y))⁻¹ z_A(y, ex(u(y), η(y)))` in the
  coordinates of the fibre; `p1htS_anti`, `p1htS_of_const`; **`p1ht_dbar_act_ex`**: `∂̄(A·ex(u, η))`
  is the image under `dM_{A(y)} ∘ Γ` of `Γ⁻¹ ∂̄ ex(u, η) + s_A(η)`;
* `p1htN`: for the addition `p1NLoc` the term `s_A` as a map of `ℝ³`, a function of `y`, `u(y)` and
  `Tι η(y)`; **`p1htN_smooth`**: it is smooth; **`p1htN_eq`**: it gives `s_A`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. The derivative in the direction of the family -/

section Term

variable {m : ℕ} {X : NodalSurface m}

/-- **The derivative at `b = y` of `b ↦ M_{A(y)}⁻¹ M_{A(b)}(q)`.** -/
def p1htD (c : X.S → p1Conf3) (y : X.S) (q : S2) : E2 →L[ℝ] E2 :=
  mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun b => p1MobInv (c y) (p1Mob (c b) q)) y

variable (X) in
/-- **Its `(0,1)`-part.** -/
def p1htZ (c : X.S → p1Conf3) (y : X.S) (q : S2) : E2 →L[ℝ] E2 :=
  (1 / 2 : ℝ) • (p1htD c y q + (jStd.J q).comp ((p1htD c y q).comp (X.j.J y)))

/-- It is anti-linear. -/
theorem p1htZ_anti (c : X.S → p1Conf3) (y : X.S) (q : S2) :
    p1htZ X c y q ∈ X.antiLinearForms jStd q y := by
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  have h1 : ∀ w, jStd.J q (jStd.J q w) = -w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (jStd.sq q)
  have h2 : ∀ w, X.j.J y (X.j.J y w) = -w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (X.j.sq y)
  change jStd.J q ((1 / 2 : ℝ) • (p1htD c y q v + jStd.J q (p1htD c y q (X.j.J y v)))) =
    -((1 / 2 : ℝ) • (p1htD c y q (X.j.J y v) + jStd.J q (p1htD c y q (X.j.J y (X.j.J y v)))))
  rw [map_smul, map_add, h1, h2, map_neg, map_neg]
  module

/-- **It vanishes where the family is locally constant.** -/
theorem p1htZ_of_const {c : X.S → p1Conf3} {y : X.S} {c₀ : p1Conf3} (h : ∀ᶠ b in 𝓝 y, c b = c₀)
    (q : S2) : p1htZ X c y q = 0 := by
  have e : p1htD c y q = 0 := by
    have h1 : (fun b => p1MobInv (c y) (p1Mob (c b) q)) =ᶠ[𝓝 y]
        fun _ => p1MobInv (c y) (p1Mob c₀ q) := h.mono fun b hb => by simp only [hb]
    rw [p1htD, h1.mfderiv_eq, mfderiv_const]
    rfl
  rw [p1htZ, e]
  simp

/-- The change `(b, q) ↦ M_{A(y)}⁻¹ M_{A(b)}(q)` is differentiable. -/
lemma p1ht_mdiff_change {c : X.S → p1Conf3} {y : X.S} (hc : ContMDiffAt 𝓘(ℝ, E2) p1I3 ∞ c y)
    (q : S2) : MDifferentiableAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2)
      (fun r : X.S × S2 => p1MobInv (c y) (p1Mob (c r.1) r.2)) (y, q) := by
  have h1 : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) p1I3 ∞ (fun r : X.S × S2 => c r.1) (y, q) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (y, q) hc contMDiffAt_fst
  exact (p1hd_mobInv_smoothAt contMDiffAt_const
    (p1hd_mob_smoothAt h1 contMDiffAt_snd)).mdifferentiableAt (by simp)

/-- **`∂̄(A·w) = dM_{A(y)} (∂̄w + z_A(y, w(y)))`.** -/
theorem p1ht_dbar_act {c : X.S → p1Conf3} {w : X.S → S2} {y : X.S}
    (hc : ContMDiffAt 𝓘(ℝ, E2) p1I3 ∞ c y) (hw : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y) :
    X.dbar jStd (fun b => p1Mob (c b) (w b)) y =
      ((p1MobAut (c y)).d (w y)).comp (X.dbar jStd w y + p1htZ X c y (w y)) := by
  set W : X.S → S2 := fun b => p1MobInv (c y) (p1Mob (c b) (w b)) with hW
  have e : (fun b => p1Mob (c b) (w b)) = (p1MobAut (c y)).φ ∘ W := funext fun b =>
    (p1Mob_p1MobInv (c y) _).symm
  have hWy : W y = w y := p1MobInv_p1Mob _ _
  have hT : X.Tu (E := E2) W y = X.Tu w y + p1htD c y (w y) := by
    have hR := p1ht_mdiff_change (X := X) hc (w y)
    have h1 := mfderiv_comp (I' := 𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) y (f := fun b : X.S => (b, w b))
      (g := fun r : X.S × S2 => p1MobInv (c y) (p1Mob (c r.1) r.2)) hR
      (mdifferentiableAt_id.prodMk hw)
    refine ContinuousLinearMap.ext fun v => ?_
    have h2 : mfderiv 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) (fun b : X.S => (b, w b)) y v =
        (v, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y v) := by
      have h := mdifferentiableAt_id.mfderiv_prod (x := y) hw
      refine (congrArg (fun T : E2 →L[ℝ] E2 × E2 => T v) h).trans ?_
      refine Prod.ext ?_ rfl
      exact congrArg (fun T : E2 →L[ℝ] E2 => T v) mfderiv_id
    have h3 := mfderiv_prod_eq_add_apply (v := ((v, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y v) :
      TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) (y, w y))) hR
    have h4 : (fun z : S2 => p1MobInv (c y) (p1Mob (c y) z)) = id := funext fun z =>
      p1MobInv_p1Mob _ _
    have h5 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1MobInv (c y) (p1Mob (c y) z)) (w y) =
        ContinuousLinearMap.id ℝ E2 := by rw [h4]; exact mfderiv_id
    have h6 : X.Tu (E := E2) W y v = mfderiv (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2)
        (fun r : X.S × S2 => p1MobInv (c y) (p1Mob (c r.1) r.2)) (y, w y)
          (v, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y v) := by
      refine (congrArg (fun T : E2 →L[ℝ] E2 => T v) h1).trans ?_
      exact congrArg _ h2
    rw [h6]
    refine h3.trans ?_
    refine (congrArg (fun T : E2 →L[ℝ] E2 => p1htD c y (w y) v +
        T (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y v)) h5).trans ?_
    exact add_comm _ _
  have hd : X.dbar jStd W y = X.dbar jStd w y + p1htZ X c y (w y) := by
    change (1 / 2 : ℝ) • (X.Tu W y + (jStd.J (W y)).comp ((X.Tu W y).comp (X.j.J y))) =
      (1 / 2 : ℝ) • (X.Tu w y + (jStd.J (w y)).comp ((X.Tu w y).comp (X.j.J y))) +
        (1 / 2 : ℝ) • (p1htD c y (w y) +
          (jStd.J (w y)).comp ((p1htD c y (w y)).comp (X.j.J y)))
    rw [hT, hWy]
    refine ContinuousLinearMap.ext fun v => ?_
    change (1 / 2 : ℝ) • ((X.Tu w y v + p1htD c y (w y) v) +
        jStd.J (w y) (X.Tu w y (X.j.J y v) + p1htD c y (w y) (X.j.J y v))) =
      (1 / 2 : ℝ) • (X.Tu w y v + jStd.J (w y) (X.Tu w y (X.j.J y v))) +
        (1 / 2 : ℝ) • (p1htD c y (w y) v + jStd.J (w y) (p1htD c y (w y) (X.j.J y v)))
    rw [map_add]
    module
  rw [e, p1bz10_dbar_aut, hd, hWy]

/-! ## 2. The term in the coordinates of the fibre -/

/-- **`s_A(η)(y) = Γ(u(y), η(y))⁻¹ z_A(y, ex(u(y), η(y)))`.** -/
def p1htS (L : LocalAddition E2 S2) (c : X.S → p1Conf3) (u : X.S → S2) (η : Section E2 X) :
    Form E2 X := fun y =>
  (Ring.inverse (L.transport jStd (u y) (η y))).comp (p1htZ X c y (L.ex ⟨u y, η y⟩))

/-- It is anti-linear along `u`. -/
theorem p1htS_anti (L : LocalAddition E2 S2) (c : X.S → p1Conf3) (u : X.S → S2)
    (η : Section E2 X) (y : X.S) (hU : IsUnit (L.transport jStd (u y) (η y))) :
    p1htS L c u η y ∈ X.antiLinearForms jStd (u y) y := by
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  set Γ := L.transport jStd (u y) (η y)
  have hz := (NodalSurface.mem_antiLinearForms jStd X).1 (p1htZ_anti c y (L.ex ⟨u y, η y⟩)) v
  have h1 : ∀ x, Ring.inverse Γ (Γ x) = x := fun x =>
    congrArg (fun T : E2 →L[ℝ] E2 => T x) (Ring.inverse_mul_cancel Γ hU)
  have h2 : ∀ x, Γ (Ring.inverse Γ x) = x := fun x =>
    congrArg (fun T : E2 →L[ℝ] E2 => T x) (Ring.mul_inverse_cancel Γ hU)
  have h3 : ∀ x, Γ (jStd.J (u y) x) = jStd.J (L.ex ⟨u y, η y⟩) (Γ x) := fun x =>
    congrArg (fun T : E2 →L[ℝ] E2 => T x) (L.transport_comp_J jStd (u y) (η y))
  change jStd.J (u y) (Ring.inverse Γ (p1htZ X c y (L.ex ⟨u y, η y⟩) v)) =
    -(Ring.inverse Γ (p1htZ X c y (L.ex ⟨u y, η y⟩) (X.j.J y v)))
  rw [← h1 (jStd.J (u y) _), h3, h2, hz, map_neg]

/-- It vanishes where the family is locally constant. -/
theorem p1htS_of_const (L : LocalAddition E2 S2) {c : X.S → p1Conf3} (u : X.S → S2)
    (η : Section E2 X) {y : X.S} {c₀ : p1Conf3} (h : ∀ᶠ b in 𝓝 y, c b = c₀) :
    p1htS L c u η y = 0 := by
  rw [p1htS, p1htZ_of_const h, ContinuousLinearMap.comp_zero]

/-- **`∂̄(A·ex(u, η))` in the coordinates of the fibre.** -/
theorem p1ht_dbar_act_ex (L : LocalAddition E2 S2) {c : X.S → p1Conf3} {u : X.S → S2}
    {η : Section E2 X} {y : X.S} (hc : ContMDiffAt 𝓘(ℝ, E2) p1I3 ∞ c y)
    (hw : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun b => L.ex ⟨u b, η b⟩) y)
    (hU : IsUnit (L.transport jStd (u y) (η y))) :
    X.dbar jStd (fun b => p1Mob (c b) (L.ex ⟨u b, η b⟩)) y =
      (((p1MobAut (c y)).d (L.ex ⟨u y, η y⟩)).comp (L.transport jStd (u y) (η y))).comp
        ((Ring.inverse (L.transport jStd (u y) (η y))).comp
          (X.dbar jStd (fun b => L.ex ⟨u b, η b⟩) y) + p1htS L c u η y) := by
  rw [p1ht_dbar_act hc hw]
  refine ContinuousLinearMap.ext fun v => ?_
  set Γ := L.transport jStd (u y) (η y)
  have h2 : ∀ x, Γ (Ring.inverse Γ x) = x := fun x =>
    congrArg (fun T : E2 →L[ℝ] E2 => T x) (Ring.mul_inverse_cancel Γ hU)
  change (p1MobAut (c y)).d _ (_ + _) = (p1MobAut (c y)).d _ (Γ (Ring.inverse Γ _ +
    Ring.inverse Γ _))
  rw [map_add Γ, h2, h2]

end Term

/-! ## 3. The term as a map of `ℝ³` -/

section Amb

/-- The point `ex(x, w)`, for `w ∈ ℝ³`. -/
def p1htQ (r : E3 × E3 × E3) : E3 := p1lG (p1lCen r.2.1) r.2.1 r.2.2

/-- The family `((y, x, w), b) ↦ M_{A(y)}⁻¹ M_{A(b)}(ex(x, w))`. -/
def p1htPhi (c : S2 → p1Conf3) (r : (E3 × E3 × E3) × S2) : S2 :=
  p1MobInv (c (retr r.1.1)) (p1Mob (c r.2) (retr (p1htQ r.1)))

/-- **The term `s_A` as a map of `ℝ³`**: a function of `y`, `x = u(y)` and `w = Tι η(y)`. -/
def p1htN (c : S2 → p1Conf3) (r : E3 × E3 × E3) : E3 →L[ℝ] E3 :=
  (p1bvMm (p1lCen r.2.1) (p1htQ r) r.2.1).comp ((1 / 2 : ℝ) • (p1bvAmb (p1htPhi c) (r, r.1) +
    (crossL (p1htQ r)).comp ((p1bvAmb (p1htPhi c) (r, r.1)).comp (crossL r.1))))

variable {c : S2 → p1Conf3} (hc : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c)

lemma p1htQ_ex (y x : S2) (v : E2) :
    p1htQ ((y : E3), (x : E3), incD x v) = ((p1NLoc.ex ⟨x, v⟩ : S2) : E3) :=
  (p1NLoc_ex_coe x v).symm

lemma p1htQ_smooth (y x : S2) (w : E3) : ContDiffAt ℝ ∞ p1htQ ((y : E3), (x : E3), w) := by
  have h1 : ContDiffAt ℝ ∞ (fun r : E3 × E3 × E3 => p1lCen r.2.1) ((y : E3), (x : E3), w) :=
    ContDiffAt.comp (g := p1lCen) _ (contDiffAt_p1lCen x) (contDiffAt_fst.comp _ contDiffAt_snd)
  exact ContDiffAt.comp (g := fun q : E3 × E3 × E3 => p1lG q.1 q.2.1 q.2.2)
    (f := fun r : E3 × E3 × E3 => (p1lCen r.2.1, r.2.1, r.2.2)) _
    (contDiffAt_p1lG (q := (p1lCen (x : E3), (x : E3), w)) (p1lCen_ne x))
    (h1.prodMk contDiffAt_snd)

lemma p1htQ_norm (y x : S2) (w : E3) : ‖p1htQ ((y : E3), (x : E3), w)‖ = 1 :=
  norm_p1lG (norm_p1lCen x) (p1lCen_ne x) w

lemma p1htQ_ne (y x : S2) (w : E3) : p1htQ ((y : E3), (x : E3), w) ≠ 0 := fun h => by
  have := p1htQ_norm y x w
  rw [h, norm_zero] at this
  exact zero_ne_one this

include hc in
lemma p1htPhi_smooth (y x : S2) (w : E3) (b : S2) :
    ContMDiffAt (𝓘(ℝ, E3 × E3 × E3).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (p1htPhi c)
      (((y : E3), (x : E3), w), b) := by
  have h0 : ContMDiffAt (𝓘(ℝ, E3 × E3 × E3).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E3 × E3 × E3) ∞
      (fun r : (E3 × E3 × E3) × S2 => r.1) (((y : E3), (x : E3), w), b) := contMDiffAt_fst
  have h1 : ContMDiffAt (𝓘(ℝ, E3 × E3 × E3).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun r : (E3 × E3 × E3) × S2 => retr r.1.1) (((y : E3), (x : E3), w), b) := by
    have h : ContMDiffAt 𝓘(ℝ, E3 × E3 × E3) 𝓘(ℝ, E2) ∞ (fun r : E3 × E3 × E3 => retr r.1)
        ((y : E3), (x : E3), w) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, E3)) (g := retr) ((y : E3), (x : E3), w) (contMDiffAt_retr y)
        contDiff_fst.contMDiff.contMDiffAt
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, E3 × E3 × E3)) (((y : E3), (x : E3), w), b) h h0
  have h2 : ContMDiffAt (𝓘(ℝ, E3 × E3 × E3).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun r : (E3 × E3 × E3) × S2 => retr (p1htQ r.1)) (((y : E3), (x : E3), w), b) := by
    have h : ContMDiffAt 𝓘(ℝ, E3 × E3 × E3) 𝓘(ℝ, E2) ∞ (fun r : E3 × E3 × E3 => retr (p1htQ r))
        ((y : E3), (x : E3), w) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, E3)) (g := retr) ((y : E3), (x : E3), w)
        (ncM_contMDiffAt_retr (p1htQ_ne y x w)) (p1htQ_smooth y x w).contMDiffAt
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, E3 × E3 × E3)) (((y : E3), (x : E3), w), b) h h0
  have h3 : ContMDiffAt (𝓘(ℝ, E3 × E3 × E3).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun r : (E3 × E3 × E3) × S2 => c (retr r.1.1)) (((y : E3), (x : E3), w), b) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (((y : E3), (x : E3), w), b) (hc _) h1
  have h4 : ContMDiffAt (𝓘(ℝ, E3 × E3 × E3).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun r : (E3 × E3 × E3) × S2 => c r.2) (((y : E3), (x : E3), w), b) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (((y : E3), (x : E3), w), b) (hc _) contMDiffAt_snd
  exact p1hd_mobInv_smoothAt h3 (p1hd_mob_smoothAt h4 h2)

include hc in
/-- **The term is smooth in `y`, `u(y)` and `Tι η(y)`.** -/
theorem p1htN_smooth (y x : S2) (w : E3) :
    ContDiffAt ℝ ∞ (p1htN c) ((y : E3), (x : E3), w) := by
  have hQ := p1htQ_smooth y x w
  have hC : ContDiffAt ℝ ∞ (fun r : E3 × E3 × E3 => p1lCen r.2.1) ((y : E3), (x : E3), w) :=
    ContDiffAt.comp (g := p1lCen) _ (contDiffAt_p1lCen x) (contDiffAt_fst.comp _ contDiffAt_snd)
  have h1 : ContDiffAt ℝ ∞ (fun r : E3 × E3 × E3 => p1bvMm (p1lCen r.2.1) (p1htQ r) r.2.1)
      ((y : E3), (x : E3), w) :=
    ContDiffAt.comp (g := fun q : E3 × E3 × E3 => p1bvMm q.1 q.2.1 q.2.2)
      (f := fun r : E3 × E3 × E3 => (p1lCen r.2.1, p1htQ r, r.2.1)) _
      (p1bvMm_smooth (q := (p1lCen (x : E3), p1htQ ((y : E3), (x : E3), w), (x : E3)))
        (p1lG_ne (norm_p1lCen x) (p1lCen_ne x) w) (p1lCen_ne x))
      (hC.prodMk (hQ.prodMk (contDiffAt_fst.comp _ contDiffAt_snd)))
  have h2 : ContDiffAt ℝ ∞ (fun r : E3 × E3 × E3 => p1bvAmb (p1htPhi c) (r, r.1))
      ((y : E3), (x : E3), w) :=
    ContDiffAt.comp (g := p1bvAmb (p1htPhi c)) (f := fun r : E3 × E3 × E3 => (r, r.1)) _
      (p1bvAmb_smooth (p1htPhi_smooth hc y x w y)) (contDiffAt_id.prodMk contDiffAt_fst)
  have h3 : ContDiffAt ℝ ∞ (fun r : E3 × E3 × E3 => crossL (p1htQ r)) ((y : E3), (x : E3), w) :=
    crossL.contDiff.contDiffAt.comp _ hQ
  have h4 : ContDiffAt ℝ ∞ (fun r : E3 × E3 × E3 => crossL r.1) ((y : E3), (x : E3), w) :=
    crossL.contDiff.contDiffAt.comp _ contDiffAt_fst
  exact h1.clm_comp ((h2.add (h3.clm_comp (h2.clm_comp h4))).const_smul (1 / 2 : ℝ))

/-- `p1bvMm` along the inverse of the transport of `p1NLoc`. -/
lemma p1ht_Mm_inverse (x : S2) (v z : E2) :
    p1bvMm (p1lCen (x : E3)) ((p1NLoc.ex ⟨x, v⟩ : S2) : E3) x (incD (p1NLoc.ex ⟨x, v⟩) z) =
      incD x (Ring.inverse (p1NLoc.transport jStd x v) z) := by
  have hx := p1bu1_mem_source x
  have hq : p1NLoc.ex ⟨x, v⟩ ∈ (extChartAt 𝓘(ℝ, E2) (p1bu1Cen x)).source := by
    rw [p1bu1_ex_chart]; exact s2_symm_mem_source _ _
  have h := p1bvMm_incD (c := p1bu1Cen x) hq hx z
  refine h.trans (congrArg (incD x) ?_)
  have hU := p1bu1_isUnit_NLoc x v
  set Γ := p1NLoc.transport jStd x v with hΓ
  have h1 : ∀ a, Ring.inverse Γ (Γ a) = a := fun a =>
    congrArg (fun T : E2 →L[ℝ] E2 => T a) (Ring.inverse_mul_cancel Γ hU)
  set a := tangentCoordChange 𝓘(ℝ, E2) (p1bu1Cen x) x x
    (tangentCoordChange 𝓘(ℝ, E2) (p1NLoc.ex ⟨x, v⟩) (p1bu1Cen x) (p1NLoc.ex ⟨x, v⟩) z)
  have h2 : Γ a = z := by
    rw [hΓ, p1bu1_transport_chart]
    change tangentCoordChange 𝓘(ℝ, E2) (p1bu1Cen x) (p1NLoc.ex ⟨x, v⟩) (p1NLoc.ex ⟨x, v⟩)
      (tangentCoordChange 𝓘(ℝ, E2) x (p1bu1Cen x) x
        (tangentCoordChange 𝓘(ℝ, E2) (p1bu1Cen x) x x _)) = z
    rw [s2_tcc_inv' _ _ hx, s2_tcc_inv _ _ hq]
  rw [← h2, h1]

include hc in
/-- **The map of `ℝ³` gives the term `s_A`.** -/
theorem p1htN_eq (u : S2 → S2) (η : Section E2 sphere3) (y : S2) (v : E2) :
    p1htN c ((y : E3), (u y : E3), incD (u y) (η y)) (incD y v) =
      incD (u y) (p1htS (X := sphere3) p1NLoc c u η y v) := by
  set r : E3 × E3 × E3 := ((y : E3), (u y : E3), incD (u y) (η y)) with hr
  set q : S2 := p1NLoc.ex ⟨u y, η y⟩ with hq
  have hQ : p1htQ r = (q : E3) := p1htQ_ex y (u y) (η y)
  have e1 : (fun b => p1htPhi c (r, b)) = fun b => p1MobInv (c y) (p1Mob (c b) q) := by
    funext b
    change p1MobInv (c (retr (y : E3))) (p1Mob (c b) (retr (p1htQ r))) = _
    rw [hQ, retr_coe, retr_coe]
  have hy : p1htPhi c (r, y) = q := (congrFun e1 y).trans (p1MobInv_p1Mob _ _)
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun b => p1htPhi c (r, b)) y :=
    (ContMDiffAt.comp (I' := 𝓘(ℝ, E3 × E3 × E3).prod 𝓘(ℝ, E2)) y
      (p1htPhi_smooth hc y (u y) (incD (u y) (η y)) y)
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hD : ∀ z : E2, p1bvAmb (p1htPhi c) (r, r.1) (incD y z) =
      incD q (p1htD (X := sphere3) c y q z) := fun z => by
    refine (p1bvAmb_incD hd z).trans ?_
    rw [hy]
    refine congrArg (incD q) ?_
    exact congrArg (fun f : S2 → S2 => (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y : E2 →L[ℝ] E2) z) e1
  have hj : crossL (y : E3) (incD y v) = incD y (jStdMap y v) := (p1olb_incD_j y v).symm
  have hZ : ((1 / 2 : ℝ) • (p1bvAmb (p1htPhi c) (r, r.1) +
      (crossL (p1htQ r)).comp ((p1bvAmb (p1htPhi c) (r, r.1)).comp (crossL r.1)))) (incD y v) =
        incD q (p1htZ sphere3 c y q v) := by
    change (1 / 2 : ℝ) • (p1bvAmb (p1htPhi c) (r, r.1) (incD y v) +
      crossL (p1htQ r) (p1bvAmb (p1htPhi c) (r, r.1) (crossL (y : E3) (incD y v)))) =
        incD q ((1 / 2 : ℝ) • (p1htD (X := sphere3) c y q v +
          jStdMap q (p1htD (X := sphere3) c y q (jStdMap y v))))
    rw [hj, hD, hD, hQ, map_smul, map_add, ← p1olb_incD_j]
  refine (congrArg (p1bvMm (p1lCen (u y : E3)) (p1htQ r) (u y)) hZ).trans ?_
  rw [hQ]
  exact p1ht_Mm_inverse (u y) (η y) _

end Amb

end GWMemoir
