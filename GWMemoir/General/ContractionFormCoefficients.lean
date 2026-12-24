import GWMemoir.General.GluedLinearNodes

/-!
# The coefficients of the linearized section near the nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.4, pp. 113–117.  In the chart of `Q` at a nodal value the
linearized expression along a map `w = (u, k)` is
`DΦ₁(w)(0, ζ) ∂_s w + Φ₁(w)(0, ∂_s ζ) + DΦ₂(w)(0, ζ) ∂_t w + Φ₂(w)(0, ∂_t ζ)`; here `Φ₁(w)(0, ·) = ½ M(w)` and
`Φ₂(w)(0, ·) = ½ M(w) 𝒥(w)`, with `M(w)` invertible and `𝒥(w)² = -1`, for `w` in a small ball.

* `NodeCoeff E`: the matrix functions `Φ₁`, `Φ₂`, `M`, `M⁻¹`, `𝒥` at a node, and the ball.
* `NodeCoeff.zero`: the term of order zero; **`NodeCoeff.lin_eq`**: the linearized expression is
  `M(w) (½ (∂_s ζ + 𝒥 ∂_t ζ) + N ζ)`.
* `NodeMaps X C B`: smooth maps on the necks at the nodal points, with values in the balls, whose derivatives decay, and the
  gluing parameters of a family.
* **`NodeMaps.family`**: the coefficients along the glued maps as a `NeckFamily`: `𝒥` and `N` have the bounds
  `e^{-ρ s} + e^{-ρ (R - s)}`, uniformly in the gluing parameters.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa glLength glTwist)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*}

/-- Families of smooth functions given by finitely many cases. -/
theorem UniSmooth.of_cover {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : ι → ℝ × ℝ → ℝ}
    {A : ι → ℝ × ℝ → V} (hw : ∀ i x, 0 ≤ w i x) {κ : Type*} [Finite κ] (c : ι → κ)
    (h : ∀ k, UniSmooth (fun i : {i // c i = k} => w i.1) fun i => A i.1) : UniSmooth w A where
  smooth i := (h (c i)).smooth ⟨i, rfl⟩
  per i := (h (c i)).per ⟨i, rfl⟩
  bound n := by
    have := Fintype.ofFinite κ
    choose C hC using fun k => (h k).bound n
    refine ⟨∑ k, |C k|, fun i x => (hC (c i) ⟨i, rfl⟩ x).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (hw i x))⟩
    exact Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

/-! ## 1. The matrix functions at a node -/

variable (E) in
/-- **The coefficients at a node**: `Φ₁`, `Φ₂` and, on the ball of radius `ε` at `z`, the matrices `M`, `M⁻¹` and `𝒥`. -/
structure NodeCoeff where
  /-- The centre. -/
  z : E × E
  /-- The radius. -/
  ε : ℝ
  /-- The complex structure at the node. -/
  J₀ : E →L[ℝ] E
  J₀_sq : ∀ v, J₀ (J₀ v) = -v
  /-- The coefficient of `∂_s`. -/
  Φ₁ : E × E → E × E →L[ℝ] E
  /-- The coefficient of `∂_t`. -/
  Φ₂ : E × E → E × E →L[ℝ] E
  smooth₁ : ContDiff ℝ ∞ Φ₁
  smooth₂ : ContDiff ℝ ∞ Φ₂
  /-- The leading matrix. -/
  M : E × E → E →L[ℝ] E
  /-- The inverse of the leading matrix. -/
  M' : E × E → E →L[ℝ] E
  /-- The complex structure. -/
  G : E × E → E →L[ℝ] E
  smooth_M : ContDiff ℝ ∞ M
  smooth_M' : ContDiff ℝ ∞ M'
  smooth_G : ContDiff ℝ ∞ G
  M_M' : ∀ w ∈ ball z ε, ∀ v, M w (M' w v) = v
  M'_M : ∀ w ∈ ball z ε, ∀ v, M' w (M w v) = v
  fst_eq : ∀ w ∈ ball z ε, ∀ v, Φ₁ w (0, v) = (1 / 2 : ℝ) • M w v
  snd_eq : ∀ w ∈ ball z ε, ∀ v, Φ₂ w (0, v) = (1 / 2 : ℝ) • M w (G w v)
  G_sq : ∀ w ∈ ball z ε, ∀ v, G w (G w v) = -v
  close : ∀ w ∈ ball z ε, ‖(G w - J₀).comp J₀‖ ≤ 1

namespace NodeCoeff

variable (C : NodeCoeff E)

/-- `v ↦ (e ↦ M(w)⁻¹ DΦ(w)(0, e) v)`. -/
def ord (Φ : E × E → E × E →L[ℝ] E) (w : E × E) : E × E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E E E (C.M' w)).comp
    (((fderiv ℝ Φ w).comp (ContinuousLinearMap.inr ℝ E E)).flip)

lemma ord_apply (Φ : E × E → E × E →L[ℝ] E) (w v : E × E) (e : E) :
    C.ord Φ w v e = C.M' w (fderiv ℝ Φ w (0, e) v) := rfl

lemma contDiff_ord {Φ : E × E → E × E →L[ℝ] E} (hΦ : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (C.ord Φ) := by
  have h1 : ContDiff ℝ ∞ fun w => (fderiv ℝ Φ w).comp (ContinuousLinearMap.inr ℝ E E) :=
    (hΦ.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
  have h2 : ContDiff ℝ ∞ fun w => ((fderiv ℝ Φ w).comp (ContinuousLinearMap.inr ℝ E E)).flip :=
    (ContinuousLinearMap.flipₗᵢ ℝ E (E × E) E).contDiff.comp h1
  exact ((ContinuousLinearMap.compL ℝ E E E).contDiff.comp C.smooth_M').clm_comp h2

/-- **The term of order zero** for the value `w` and the derivatives `a = ∂_s w`, `b = ∂_t w`. -/
def zero (w a b : E × E) : E →L[ℝ] E := C.ord C.Φ₁ w a + C.ord C.Φ₂ w b

lemma zero_neg (w a b : E × E) : C.zero w (-a) (-b) = -C.zero w a b := by
  simp only [zero, map_neg]; abel

/-- **The linearized expression** in terms of `M`, `𝒥` and the term of order zero. -/
theorem lin_eq {w : E × E} (hw : w ∈ ball C.z C.ε) (a b : E × E) (ζ ζs ζt : E) :
    (fderiv ℝ C.Φ₁ w (0, ζ) a + C.Φ₁ w (0, ζs)) + (fderiv ℝ C.Φ₂ w (0, ζ) b + C.Φ₂ w (0, ζt)) =
      C.M w ((1 / 2 : ℝ) • (ζs + C.G w ζt) + C.zero w a b ζ) := by
  rw [C.fst_eq w hw, C.snd_eq w hw, zero, add_apply, ord_apply, ord_apply, map_add, map_add, C.M_M' w hw,
    C.M_M' w hw, map_smul, map_add, smul_add]
  abel

end NodeCoeff

/-! ## 2. The maps on the necks -/

variable {m : ℕ}

/-- **Smooth maps on the necks** at the nodal points: `c x + r x` with values in the balls, all derivatives of `r x` bounded by
`e^{-ρ|s|}`, together with the gluing parameters of a family. -/
structure NodeMaps (X : NodalSurface m) (C : X.nodes → NodeCoeff E) (B : Type*) where
  /-- The cut-off function (2.1). -/
  β : ℝ → ℝ
  isCutoff : IsCutoff β
  /-- The rate. -/
  ρ : ℝ
  ρ_pos : 0 < ρ
  /-- The limits. -/
  c : nodalPts X → E × E
  /-- The remainders. -/
  r : nodalPts X → ℝ × ℝ → E × E
  c_partner : ∀ x, c (partner x) = c x
  smooth_r : UniSmooth (fun (_ : nodalPts X) x => wt (-ρ) x) r
  c_mem : ∀ x, c x ∈ ball (C (nodeOf x)).z (C (nodeOf x)).ε
  mem : ∀ x p, c x + r x p ∈ ball (C (nodeOf x)).z (C (nodeOf x)).ε
  /-- The node is glued. -/
  gl : B → X.nodes → Prop
  /-- The lengths of the necks. -/
  R : B → X.nodes → ℝ
  /-- The twists. -/
  ϑ : B → X.nodes → ℝ
  R_ge : ∀ b n, gl b n → 14 ≤ R b n

namespace NodeMaps

variable {X : NodalSurface m} {C : X.nodes → NodeCoeff E} {B : Type*} (Y : NodeMaps X C B)

/-- The remainder of the glued map. -/
def gr (b : B) (x : nodalPts X) (p : ℝ × ℝ) : E × E :=
  Y.β (p.1 - Y.R b (nodeOf x) / 2) • Y.r x p +
    (1 - Y.β (p.1 - Y.R b (nodeOf x) / 2)) • Y.r (partner x) ((Y.R b (nodeOf x), Y.ϑ b (nodeOf x)) - p)

open Classical in
/-- **The map along which the operator is linearized**: the glued map for a glued node. -/
def map (b : B) (x : nodalPts X) (p : ℝ × ℝ) : E × E :=
  Y.c x + if Y.gl b (nodeOf x) then Y.gr b x p else Y.r x p

variable {Y}

lemma map_glued {b : B} {x : nodalPts X} (h : Y.gl b (nodeOf x)) (p : ℝ × ℝ) :
    Y.map b x p = Y.c x + Y.gr b x p := by rw [map, if_pos h]

lemma map_free {b : B} {x : nodalPts X} (h : ¬Y.gl b (nodeOf x)) (p : ℝ × ℝ) :
    Y.map b x p = Y.c x + Y.r x p := by rw [map, if_neg h]

lemma β_mem (s : ℝ) : 0 ≤ Y.β s ∧ Y.β s ≤ 1 := Y.isCutoff.mem s

/-- The values are in the ball. -/
lemma map_mem (b : B) (x : nodalPts X) (p : ℝ × ℝ) :
    Y.map b x p ∈ ball (C (nodeOf x)).z (C (nodeOf x)).ε := by
  by_cases h : Y.gl b (nodeOf x)
  · rw [map_glued h]
    have h1 := Y.mem x p
    have h2 := Y.mem (partner x) ((Y.R b (nodeOf x), Y.ϑ b (nodeOf x)) - p)
    rw [nodeOf_partner, Y.c_partner] at h2
    obtain ⟨k1, k2⟩ := Y.β_mem (p.1 - Y.R b (nodeOf x) / 2)
    have := convex_ball (C (nodeOf x)).z (C (nodeOf x)).ε h1 h2 k1 (by linarith) (add_sub_cancel _ _)
    convert this using 1
    rw [gr]; module
  · rw [map_free h]; exact Y.mem x p

lemma gr_partner (b : B) (x : nodalPts X) (p : ℝ × ℝ) :
    Y.gr b (partner x) ((Y.R b (nodeOf x), Y.ϑ b (nodeOf x)) - p) = Y.gr b x p := by
  have e : Y.β ((Y.R b (nodeOf x) - p.1) - Y.R b (nodeOf x) / 2) =
      1 - Y.β (p.1 - Y.R b (nodeOf x) / 2) := by
    have h := Y.isCutoff.symm (p.1 - Y.R b (nodeOf x) / 2)
    rw [show Y.R b (nodeOf x) - p.1 - Y.R b (nodeOf x) / 2 = -(p.1 - Y.R b (nodeOf x) / 2) by ring]
    linarith
  rw [gr, gr, nodeOf_partner, partner_partner, sub_sub_cancel]
  simp only [Prod.fst_sub, e]
  rw [sub_sub_cancel, add_comm]

lemma map_partner {b : B} {x : nodalPts X} (h : Y.gl b (nodeOf x)) (p : ℝ × ℝ) :
    Y.map b (partner x) ((Y.R b (nodeOf x), Y.ϑ b (nodeOf x)) - p) = Y.map b x p := by
  rw [map_glued h, map_glued (by rwa [nodeOf_partner]), gr_partner, Y.c_partner]

/-- The families of the glued maps. -/
abbrev Gl (Y : NodeMaps X C B) : Type _ := {q : B × nodalPts X // Y.gl q.1 (nodeOf q.2)}

/-- The families of the maps which are not glued. -/
abbrev Fr (Y : NodeMaps X C B) : Type _ := {q : B × nodalPts X // ¬Y.gl q.1 (nodeOf q.2)}

/-- **The glued remainders** are bounded by `e^{-ρ s} + e^{-ρ (R - s)}`, uniformly in the parameters. -/
theorem uniSmooth_gr : UniSmooth (fun q : Y.Gl => neckWt Y.ρ (fun q : B × nodalPts X => Y.R q.1 (nodeOf q.2)) q.1)
    fun q p => Y.gr q.1.1 q.1.2 p := by
  have hb : UniSmooth (fun (_ : Y.Gl) _ => 1) fun q (p : ℝ × ℝ) => Y.β (p.1 - Y.R q.1.1 (nodeOf q.1.2) / 2) := by
    refine (uniSmooth_cut Y.isCutoff.smooth isClosed_univ (fun s hs => absurd (mem_univ s) hs) (a₁ := -1) (a₂ := 1)
      (c₁ := 1) (c₂ := 0) (fun s hs => Y.isCutoff.one_of_le s hs) (fun s hs => Y.isCutoff.zero_of_ge hs)
      _).mono (fun _ _ => indicator_one_nonneg _ _) (K := 1) fun i x => by simp
  have hb' : UniSmooth (fun (_ : Y.Gl) _ => 1) fun q (p : ℝ × ℝ) =>
      1 - Y.β (p.1 - Y.R q.1.1 (nodeOf q.1.2) / 2) :=
    (UniSmooth.const (c := fun _ => (1 : ℝ)) (C := 1) fun _ => by simp).sub hb
  have h1 := hb.bilin (Y.smooth_r.reindex fun q : Y.Gl => q.1.2) (fun _ _ => zero_le_one)
    (fun _ x => (wt_pos _ x).le) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E × E) →L[ℝ] (E × E))
  have h2 := hb'.bilin ((Y.smooth_r.reindex fun q : Y.Gl => partner q.1.2).comp_affine (ε := -1) (Or.inr rfl)
    fun q => (Y.R q.1.1 (nodeOf q.1.2), Y.ϑ q.1.1 (nodeOf q.1.2))) (fun _ _ => zero_le_one)
    (fun _ x => (wt_pos _ _).le) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E × E) →L[ℝ] (E × E))
  simp only [one_mul] at h1 h2
  have k1 := h1.mono (fun _ x => (wt_pos _ x).le) (K := 1)
    (w' := fun q : Y.Gl => neckWt Y.ρ (fun q : B × nodalPts X => Y.R q.1 (nodeOf q.2)) q.1) fun q x => by
      rw [one_mul]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  have k2 := h2.mono (fun _ x => (wt_pos _ _).le) (K := 1)
    (w' := fun q : Y.Gl => neckWt Y.ρ (fun q : B × nodalPts X => Y.R q.1 (nodeOf q.2)) q.1) fun q x => by
      rw [one_mul]
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (wt_pos _ x).le)
      simp [wt, sub_eq_add_neg]
  have := k1.add k2
  simpa only [gr, ContinuousLinearMap.lsmul_apply, neg_smul, _root_.one_smul, ← sub_eq_add_neg] using this

section Compose

variable {I : Type*} {q : I → B × nodalPts X} {w : I → ℝ × ℝ → ℝ} (hw : ∀ i x, 0 ≤ w i x)
  (hw2 : ∀ i x, w i x ≤ 2)
  (h : UniSmooth w fun i p => Y.map (q i).1 (q i).2 p - Y.c (q i).2)

include hw hw2 h

lemma uniSmooth_map : UniSmooth (fun _ _ => 1) fun i p => Y.map (q i).1 (q i).2 p := by
  have h1 : UniSmooth (fun (_ : I) _ => 1) fun i p => Y.map (q i).1 (q i).2 p - Y.c (q i).2 :=
    h.mono hw (K := 2) fun i x => by rw [mul_one]; exact hw2 i x
  have h2 : UniSmooth (fun (_ : I) _ => 1) fun i (_ : ℝ × ℝ) => Y.c (q i).2 :=
    UniSmooth.const (C := ∑ x, ‖Y.c x‖) fun i =>
      Finset.single_le_sum (f := fun x => ‖Y.c x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
  simpa using h1.add h2

/-- The complex structure along the maps. -/
theorem uniSmooth_G : UniSmooth w fun i p =>
    (C (nodeOf (q i).2)).G (Y.map (q i).1 (q i).2 p) - (C (nodeOf (q i).2)).G (Y.c (q i).2) := by
  refine UniSmooth.of_cover hw (fun i => nodeOf (q i).2) fun n => ?_
  have h1 := (uniSmooth_map hw hw2 h).reindex fun i : {i // nodeOf (q i).2 = n} => i.1
  have h2 : UniSmooth (fun (_ : {i // nodeOf (q i).2 = n}) _ => 1) fun i (_ : ℝ × ℝ) => Y.c (q i.1).2 :=
    UniSmooth.const (C := ∑ x, ‖Y.c x‖) fun i =>
      Finset.single_le_sum (f := fun x => ‖Y.c x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
  have h3 := h1.comp_sub h2 (fun i x => hw i.1 x) (h.reindex fun i : {i // nodeOf (q i).2 = n} => i.1)
    (C n).smooth_G
  have e : (fun (i : {i // nodeOf (q i).2 = n}) p => (C (nodeOf (q i.1).2)).G (Y.map (q i.1).1 (q i.1).2 p) -
      (C (nodeOf (q i.1).2)).G (Y.c (q i.1).2)) = fun i p =>
        (C n).G (Y.map (q i.1).1 (q i.1).2 p) - (C n).G (Y.c (q i.1).2) := by
    funext i p; rw [i.2]
  rw [e]; exact h3

/-- The term of order zero along the maps. -/
theorem uniSmooth_zero : UniSmooth w fun i p => (C (nodeOf (q i).2)).zero (Y.map (q i).1 (q i).2 p)
    (fderiv ℝ (Y.map (q i).1 (q i).2) p (1, 0)) (fderiv ℝ (Y.map (q i).1 (q i).2) p (0, 1)) := by
  have hd : ∀ v, UniSmooth w fun i p => fderiv ℝ (Y.map (q i).1 (q i).2) p v := fun v => by
    have e : (fun i p => fderiv ℝ (Y.map (q i).1 (q i).2) p v) = fun i p =>
        fderiv ℝ (fun p => Y.map (q i).1 (q i).2 p - Y.c (q i).2) p v := by
      funext i p; rw [fderiv_sub_const]
    rw [e]; exact h.fderiv v
  refine UniSmooth.of_cover hw (fun i => nodeOf (q i).2) fun n => ?_
  have h1 := (uniSmooth_map hw hw2 h).reindex fun i : {i // nodeOf (q i).2 = n} => i.1
  have k1 := (h1.comp ((C n).contDiff_ord (C n).smooth₁)).one_apply (fun i x => hw i.1 x)
    ((hd (1, 0)).reindex fun i : {i // nodeOf (q i).2 = n} => i.1)
  have k2 := (h1.comp ((C n).contDiff_ord (C n).smooth₂)).one_apply (fun i x => hw i.1 x)
    ((hd (0, 1)).reindex fun i : {i // nodeOf (q i).2 = n} => i.1)
  have e : (fun (i : {i // nodeOf (q i).2 = n}) p => (C (nodeOf (q i.1).2)).zero (Y.map (q i.1).1 (q i.1).2 p)
      (fderiv ℝ (Y.map (q i.1).1 (q i.1).2) p (1, 0)) (fderiv ℝ (Y.map (q i.1).1 (q i.1).2) p (0, 1))) =
      fun i p => (C n).zero (Y.map (q i.1).1 (q i.1).2 p) (fderiv ℝ (Y.map (q i.1).1 (q i.1).2) p (1, 0))
        (fderiv ℝ (Y.map (q i.1).1 (q i.1).2) p (0, 1)) := by
    funext i p; rw [i.2]
  rw [e]; exact k1.add k2

end Compose

lemma smooth_glued : UniSmooth (fun q : Y.Gl => neckWt Y.ρ (fun q : B × nodalPts X => Y.R q.1 (nodeOf q.2)) q.1)
    fun q p => Y.map q.1.1 q.1.2 p - Y.c q.1.2 := by
  have e : (fun (q : Y.Gl) p => Y.map q.1.1 q.1.2 p - Y.c q.1.2) = fun q p => Y.gr q.1.1 q.1.2 p := by
    funext q p; rw [map_glued q.2, add_sub_cancel_left]
  rw [e]; exact uniSmooth_gr

lemma smooth_free : UniSmooth (fun (_ : Y.Fr) x => wt (-Y.ρ) x) fun q p => Y.map q.1.1 q.1.2 p - Y.c q.1.2 := by
  have e : (fun (q : Y.Fr) p => Y.map q.1.1 q.1.2 p - Y.c q.1.2) = fun q p => Y.r q.1.2 p := by
    funext q p; rw [map_free q.2, add_sub_cancel_left]
  rw [e]; exact Y.smooth_r.reindex fun q : Y.Fr => q.1.2

lemma wt_le_two (x : ℝ × ℝ) : wt (-Y.ρ) x ≤ 2 :=
  (Real.exp_le_one_iff.2 (by nlinarith [Y.ρ_pos, abs_nonneg x.1])).trans one_le_two

variable (Y) in
/-- **The coefficients along the glued maps.** -/
def family : NeckFamily X E B where
  gl := Y.gl
  β := Y.β
  isCutoff := Y.isCutoff
  ρ := Y.ρ
  ρ_pos := Y.ρ_pos
  J₀ n := (C n).J₀
  J₀_sq n := (C n).J₀_sq
  R b x := Y.R b (nodeOf x)
  ϑ b x := Y.ϑ b (nodeOf x)
  R_ge b x hx := Y.R_ge b _ hx
  R_partner b x := by rw [nodeOf_partner]
  ϑ_partner b x := by rw [nodeOf_partner]
  JJ b x p := (C (nodeOf x)).G (Y.map b x p)
  J₁ _ x := (C (nodeOf x)).G (Y.c x)
  N b x p := (C (nodeOf x)).zero (Y.map b x p) (fderiv ℝ (Y.map b x) p (1, 0)) (fderiv ℝ (Y.map b x) p (0, 1))
  JJ_sq b x p v := (C (nodeOf x)).G_sq _ (map_mem b x p) v
  J₁_le := ⟨∑ x, ‖(C (nodeOf x)).G (Y.c x)‖, fun _ x =>
    Finset.single_le_sum (f := fun x => ‖(C (nodeOf x)).G (Y.c x)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ x)⟩
  close b x p := (C (nodeOf x)).close _ (map_mem b x p)
  smooth_JJ := uniSmooth_G (q := fun q : Y.Gl => q.1) (fun _ _ => neckWt_nonneg _ _)
    (fun q x => neckWt_le Y.ρ_pos.le q.1 x) smooth_glued
  smooth_N := uniSmooth_zero (q := fun q : Y.Gl => q.1) (fun _ _ => neckWt_nonneg _ _)
    (fun q x => neckWt_le Y.ρ_pos.le q.1 x) smooth_glued
  smooth_JJ' := uniSmooth_G (q := fun q : Y.Fr => q.1) (fun _ _ => (wt_pos _ _).le) (fun _ x => wt_le_two x)
    smooth_free
  smooth_N' := uniSmooth_zero (q := fun q : Y.Fr => q.1) (fun _ _ => (wt_pos _ _).le) (fun _ x => wt_le_two x)
    smooth_free
  JJ_refl b x p hx := by rw [nodeOf_partner, map_partner hx]
  N_refl b x p hx := by
    have hs : Differentiable ℝ (Y.map b (partner x)) := by
      have := (smooth_glued (Y := Y)).smooth ⟨(b, partner x), by rwa [nodeOf_partner]⟩
      have h2 := (this.add (contDiff_const (c := Y.c (partner x)))).differentiable (by simp)
      simpa using h2
    have e : Y.map b x = fun p => Y.map b (partner x) ((Y.R b (nodeOf x), Y.ϑ b (nodeOf x)) - p) :=
      funext fun p => (map_partner hx p).symm
    have hd : ∀ v, fderiv ℝ (Y.map b x) p v =
        -fderiv ℝ (Y.map b (partner x)) ((Y.R b (nodeOf x), Y.ϑ b (nodeOf x)) - p) v := fun v => by
      have h1 := (hs ((Y.R b (nodeOf x), Y.ϑ b (nodeOf x)) - p)).hasFDerivAt.comp p
        ((hasFDerivAt_id p).const_sub (Y.R b (nodeOf x), Y.ϑ b (nodeOf x)))
      rw [show fderiv ℝ (Y.map b x) p = _ from (congrArg (fun f => fderiv ℝ f p) e).trans h1.fderiv]
      simp
    rw [hd, hd, NodeCoeff.zero_neg, neg_neg, nodeOf_partner, map_partner hx]

end NodeMaps

end GWMemoir.General
