import GWMemoir.GlueEquationsLeibniz

/-!
# The equations (4.18) in their printed form

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.4)–(4.6) (pp. 103–104)
and (4.18) (p. 116), at `u ≡ q` on two spheres joined at a node (`twoSpheres`), `0 < |a| < a₀`,
`R = glLength a`, `ϑ = glTwist a`, `J₀ = J(q)`.  `GWMemoir.GlueFilled` gives (4.18) with the
commutator written out (`filledOp_glue`, `filledOp_antiGlue`); here it takes the printed form.

* **`neckRowN_far`**, **`neckRowNL_far`**: `D = ½ (∂_s + J₀ ∂_t)` on the necks for `s > s₀ + 1`
  in the polar coordinates, on every level: the chart-change terms of `neckRowN` live in
  `s₀ ≤ s ≤ s₀ + 1` (on representatives they carry `β'(s - s₀)`; then by closure).  In the
  memoir's coordinate on the node pair: `glP_crScN_far` (`ξ⁺ = ½ ∂̄₀ r⁺` on `s > 1`),
  `glN_crScN_far` (`τξ⁻ = ½ ∂̄₀(τr⁻)` on `s < R - 1`).  `FarBound` puts `σ ≥ s₀ + 1`.
* **`phiHat_nodePairF`**: on the node pair of a form, `Φ̂_a` (`PhiHat`, Theorem 2.50, p. 52) is
  `(⊕̂_a, ⊖̂_a) = (glHat, glAnti)`; `phiHat_piHatLvl_nodePairF` reads `π̂_a` through it.
* **`memoir_equation_4_18_glue`**: `⊕̂_a(ξ) = ½ (∂_s + J₀ ∂_t) ⊕_a(h)`;
  **`memoir_equation_4_18_antiGlue`**: `⊖̂_a(ξ) = (∂_s + J₀ ∂_t) ⊖_a(h)`; for `ξ = filledOp a h`,
  almost everywhere on `(1, R - 1) × S¹ ⊂ Z_a`, in every coordinate.

The equations hold on `(1, R - 1) × S¹`, where the neck blocks are the memoir's `h^± = c + r^±`
(the neck cut-off is `1` for `s ≥ 1`); this interval contains `|s - R/2| ≤ 2`, where `β_a` varies.

**Readings.**
* pp. 103, 117: the glued equation carries `½`, "`½[∂_s(v_a + h_a) + …]`", the anti-glued one
  `∂̄₀ = ∂_s + J(0)∂_t`.  We take both as printed; with `D = ½ ∂̄₀` on the necks the second one
  is the factor `2` of `hatScale a` in `filledOp`.  The kernel, the index and the filler do not
  depend on it.
* p. 117: "`h_a = ⊕̂_a(h⁺, h⁻)`" is read as `⊕_a(h⁺, h⁻)`: `h` carries a constant, while `⊕̂_a` is
  defined on `F`, whose pairs have none.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (βa F3 F4 multβ IsCutoff shH reflH mulHL trH Van van_shH van_reflH van_mulHL kq dβa
  glLength glTwist stdCutoff isCutoff_stdCutoff)

/-! ## 1. `D = ½ ∂̄₀` on the far part of the necks -/

section FarRow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (J₀ : E →L[ℝ] E)

/-- `½ (∂_s + J₀ ∂_t) v_j(s - s₀, t)` on the neck `j`, coordinate `k`, level `0`: the principal
part of the neck row `neckRowN`. -/
def neckDbarN (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) 0 →L[ℝ] H 2 (Neck.δ_nonneg δ h0 hmono 0) :=
  (1 / 2 : ℝ) • ((Neck.shH (A.s0 jk.1) 0).comp
      ((dsH 2 (Neck.δ_nonneg δ h0 hmono 0)).comp (neckW δ h0 hmono jk)) +
    ∑ l, Jm J₀ jk.2 l • (Neck.shH (A.s0 jk.1) 0).comp
      ((dtH 2 (Neck.δ_nonneg δ h0 hmono 0)).comp (neckW δ h0 hmono (jk.1, l))))

/-- The same on level `n`. -/
def neckDbarNL (n : ℕ) (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (1 / 2 : ℝ) • ((Neck.shH (A.s0 jk.1) 0).comp
      ((dHL δ h0 hmono n 0).comp (neckWL δ h0 hmono n jk)) +
    ∑ l, Jm J₀ jk.2 l • (Neck.shH (A.s0 jk.1) 0).comp
      ((dHL δ h0 hmono n 1).comp (neckWL δ h0 hmono n (jk.1, l))))

lemma valEqB_neckDbarNL (n : ℕ) (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    ValEqB n (neckDbarNL δ h0 hmono J₀ n jk) (neckDbarN δ h0 hmono J₀ jk) :=
  (((valEq_shH _ _).compB ((valEq_dHL δ h0 hmono n 0).compB (valEqB_neckWL δ h0 hmono n jk))).add
    (ValEqB.sum _ fun _ => ((valEq_shH _ _).compB ((valEq_dHL δ h0 hmono n 1).compB
      (valEqB_neckWL δ h0 hmono n _))).smul _)).smul _

/-- The disc pieces of a neck row vanish on `s > s₀ + 1` for every element of the section space
(on representatives they carry the factor `β'(s - s₀)`, `neckD_rep`; then by closure). -/
lemma van_neckD (jk : Fin A.nn × Fin (Module.finrank ℝ E)) {v : (blocks A δ h0 hmono) 0}
    (hv : v ∈ sectionSpace A δ h0 hmono) :
    Van (Ioi (A.s0 jk.1 + 1)) (valCLM 2 (Neck.δ_nonneg δ h0 hmono 0) (∑ i, ∑ a, (Neck.shH 0 (G.θ a))
      ((G.Dd jk.1 i a).op 2 (Neck.δ_nonneg δ h0 hmono 0) (G.cD_smooth jk.1 i a)
        (G.cD_supp jk.1 i a) (Neck.δ_nonneg δ h0 hmono 0)
          (incl32 δ h0 hmono (secProj δ h0 hmono (i, jk.2) v))))) := by
  set L : (blocks A δ h0 hmono) 0 →L[ℝ] Lp ℝ 2 cyl :=
    (valCLM 2 (Neck.δ_nonneg δ h0 hmono 0)).comp (∑ i, ∑ a, (Neck.shH 0 (G.θ a)).comp
      (((G.Dd jk.1 i a).op 2 (Neck.δ_nonneg δ h0 hmono 0) (G.cD_smooth jk.1 i a)
        (G.cD_supp jk.1 i a) (Neck.δ_nonneg δ h0 hmono 0)).comp
          ((incl32 δ h0 hmono).comp (secProj δ h0 hmono (i, jk.2)))))
  have hL : ∀ w, L w = valCLM 2 (Neck.δ_nonneg δ h0 hmono 0) (∑ i, ∑ a, (Neck.shH 0 (G.θ a))
      ((G.Dd jk.1 i a).op 2 (Neck.δ_nonneg δ h0 hmono 0) (G.cD_smooth jk.1 i a)
        (G.cD_supp jk.1 i a) (Neck.δ_nonneg δ h0 hmono 0)
          (incl32 δ h0 hmono (secProj δ h0 hmono (i, jk.2) w)))) := fun w => by
    simp only [L, ContinuousLinearMap.comp_apply, sum_apply]
  have hle : sectionsSub A δ h0 hmono ≤
      (Neck.vanishLp (Ioi (A.s0 jk.1 + 1)) measurableSet_Ioi).comap (L : _ →ₗ[ℝ] Lp ℝ 2 cyl) := by
    rintro w ⟨η, -, -, hr⟩
    change L w ∈ Neck.vanishLp _ _
    rw [Neck.mem_vanishLp, hL]
    filter_upwards [neckD_rep G hr jk.1 jk.2] with x hx hx1
    refine Eq.trans hx ?_
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [dTr_eq_zero_of_one_lt (by simp only [mem_Ioi] at hx1; linarith)]
    ring
  have hcl := (Neck.isClosed_vanishLp (Ioi (A.s0 jk.1 + 1)) measurableSet_Ioi).preimage L.continuous
  have := Submodule.topologicalClosure_minimal _ hle hcl hv
  change L v ∈ Neck.vanishLp _ _ at this
  rw [Neck.mem_vanishLp, hL] at this
  exact this

/-- **`D = ½ ∂̄₀` on the far part of the necks**, level `0`: on `s > s₀ + 1` (the polar
coordinate of the neck `j`) the neck row of `D v` is `½ (∂_s + J₀ ∂_t) v_j(s - s₀, t)`; the
chart-change terms of `neckRowN` live in `s₀ ≤ s ≤ s₀ + 1`. -/
theorem neckRowN_far (jk : Fin A.nn × Fin (Module.finrank ℝ E)) {v : (blocks A δ h0 hmono) 0}
    (hv : v ∈ sectionSpace A δ h0 hmono) :
    Van (Ioi (A.s0 jk.1 + 1)) (valCLM 2 (Neck.δ_nonneg δ h0 hmono 0)
      (neckRowN G δ h0 hmono J₀ jk v - neckDbarN δ h0 hmono J₀ jk v)) := by
  have e : neckRowN G δ h0 hmono J₀ jk v - neckDbarN δ h0 hmono J₀ jk v =
      -((1 / 2 : ℝ) • ((∑ i, ∑ a, (Neck.shH 0 (G.θ a)) ((G.Dd jk.1 i a).op 2
        (Neck.δ_nonneg δ h0 hmono 0) (G.cD_smooth jk.1 i a) (G.cD_supp jk.1 i a)
          (Neck.δ_nonneg δ h0 hmono 0) (incl32 δ h0 hmono (secProj δ h0 hmono (i, jk.2) v)))) +
        Neck.mulHL (mulN (A.s0 jk.1) (G.χ jk.1)) (mult_mulN (G.χ_smooth jk.1) (G.χ_zero jk.1) 2)
          (Neck.shH (A.s0 jk.1) 0 (incl32 δ h0 hmono (neckW δ h0 hmono jk v))) -
        neckC δ h0 hmono jk v • toH 2 (Neck.δ_nonneg δ h0 hmono 0)
          (isTest_cstN (s₀ := A.s0 jk.1) (G.χ_smooth jk.1)))) := by
    simp only [neckRowN, neckDbarN, sub_apply, smul_apply, add_apply, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
    abel
  rw [e, map_neg, map_smul, map_sub, map_add, sub_eq_add_neg, ← map_neg]
  refine Neck.van_neg (Neck.van_smul _ (Neck.van_add (Neck.van_add (van_neckD G δ h0 hmono jk hv)
    ?_) ?_))
  · exact Neck.van_of_ae (Neck.val_mulHL _ _ _) fun x hx => by
      simp only [mem_Ioi] at hx
      rw [mulN, dTr_eq_zero_of_one_lt (by linarith), zero_mul, zero_div, zero_mul]
  · rw [map_neg, map_smul]
    exact Neck.van_neg (Neck.van_smul _ (Neck.van_of_ae (Neck.val_toH _) fun x hx => by
      simp only [mem_Ioi] at hx
      rw [cstN, dTr_eq_zero_of_one_lt (by linarith), zero_mul]))

/-- **`D = ½ ∂̄₀` on the far part of the necks**, on every level `H^{3+n,δ_n} → H^{2+n,δ_n}`. -/
theorem neckRowNL_far (n : ℕ) (jk : Fin A.nn × Fin (Module.finrank ℝ E))
    {v : (blocks A δ h0 hmono) n}
    (hv : v ∈ (blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n) :
    Van (Ioi (A.s0 jk.1 + 1)) (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)
      (neckRowNL G δ h0 hmono n J₀ jk v - neckDbarNL δ h0 hmono J₀ n jk v)) := by
  have h := ((valEqB_neckRowNL G δ h0 hmono n J₀ jk).sub (valEqB_neckDbarNL δ h0 hmono J₀ n jk)) v
  rw [sub_apply, sub_apply] at h
  rw [h]
  exact neckRowN_far G δ h0 hmono J₀ jk ((ScBanach.mem_levelSub _).1 hv)

end FarRow

/-! ## 2. The node pair: `ξ⁺ = ½ ∂̄₀ r⁺` and `τξ⁻ = ½ ∂̄₀(τr⁻)` far from the discs -/

section NodeFar

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (R ϑ : ℝ) (jx jy : Fin A.nn) (n : ℕ)
  (J₀ : E →L[ℝ] E)

lemma dHL_reflH_neg (d : Fin 2) (c θ : ℝ) (u : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    dHL δ h0 hmono n d (reflH c θ u) = -reflH c θ (dHL δ h0 hmono n d u) := by
  have e : inclH (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n)
      (by omega : 2 + n + 1 ≤ 3 + n) le_rfl (reflH c θ u) =
      reflH c θ (inclH (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n)
        (by omega : 2 + n + 1 ≤ 3 + n) le_rfl u) := valCLM_injective rfl
  fin_cases d
  · change dsH (2 + n) _ (inclH _ _ _ _ (reflH c θ u)) = -reflH c θ (dsH (2 + n) _ (inclH _ _ _ _ u))
    rw [e, Neck.dsH_reflH_neg]
  · change dtH (2 + n) _ (inclH _ _ _ _ (reflH c θ u)) = -reflH c θ (dtH (2 + n) _ (inclH _ _ _ _ u))
    rw [e, Neck.dtH_reflH_neg]

/-- `½ ∂̄₀ r⁺` read back in the polar coordinates is the principal part of the neck row. -/
lemma shH_neckDbarNL (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    shH (-A.s0 jx) 0 (neckDbarNL δ h0 hmono J₀ n (jx, k) v) =
      (1 / 2 : ℝ) • glDbar δ h0 hmono n J₀ (glWP δ h0 hmono jx n) k v := by
  have hs : ∀ u : H (2 + n) (Neck.δ_nonneg δ h0 hmono n), shH (-A.s0 jx) 0 (shH (A.s0 jx) 0 u) = u :=
    fun u => by have := Neck.shH_shH (A.s0 jx) 0 u; rwa [neg_zero] at this
  simp only [neckDbarNL, glDbar_apply, smul_apply, add_apply, sum_apply,
    ContinuousLinearMap.comp_apply, map_smul, map_add, map_sum, hs]
  rfl

/-- `½ ∂̄₀(τr⁻)`, `τr⁻ = r_y(R - s, ϑ - t)`, from the neck row at `jy`. -/
lemma reflH_neckDbarNL (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    -reflH (R + A.s0 jy) ϑ (neckDbarNL δ h0 hmono J₀ n (jy, k) v) =
      (1 / 2 : ℝ) • glDbar δ h0 hmono n J₀ (glWN δ h0 hmono R ϑ jy n) k v := by
  have hs : ∀ u : H (2 + n) (Neck.δ_nonneg δ h0 hmono n),
      reflH (R + A.s0 jy) ϑ (shH (A.s0 jy) 0 u) = reflH R ϑ u :=
    fun u => by rw [Neck.reflH_comp_shH, add_sub_cancel_right, sub_zero]
  simp only [neckDbarNL, glDbar_apply, glWN, smul_apply, add_apply, sum_apply,
    ContinuousLinearMap.comp_apply, map_smul, map_add, map_sum, hs, dHL_reflH_neg, smul_neg,
    Finset.sum_neg_distrib]
  rw [← neg_add, smul_neg]

variable (J : AlmostComplexStructure E Q) (hsm : NeckSmooth A) (hA : IsStdNeck A)
  (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

/-- **`D = ½ ∂̄₀` on the node pair, `+` side**: `ξ⁺ = ½ (∂_s + J₀ ∂_t) r⁺` on `s > 1`, for
`ξ = D h`, `J₀ = J(q)` (memoir coordinate `s` on `ℝ⁺ × S¹`). -/
theorem glP_crScN_far (h : (secScN J hsm G δ h0 hmono hA hδ hδ0 hG) 0)
    (k : Fin (Module.finrank ℝ E)) :
    Van (Ioi 1) (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (glP δ h0 hmono jx 0 k (crScN J hsm G δ h0 hmono hA hδ hδ0 hG 0 h).1 -
        (1 / 2 : ℝ) • glDbar δ h0 hmono 0 (J.J q) (glWP δ h0 hmono jx 0) k h.1)) := by
  have e : glP δ h0 hmono jx 0 k (crScN J hsm G δ h0 hmono hA hδ hδ0 hG 0 h).1 -
      (1 / 2 : ℝ) • glDbar δ h0 hmono 0 (J.J q) (glWP δ h0 hmono jx 0) k h.1 =
      shH (-A.s0 jx) 0 (neckRowNL G δ h0 hmono 0 (J.J q) (jx, k) h.1 -
        neckDbarNL δ h0 hmono (J.J q) 0 (jx, k) h.1) := by
    rw [map_sub, shH_neckDbarNL]; rfl
  rw [e]
  exact van_shH (neckRowNL_far G δ h0 hmono (J.J q) 0 (jx, k) h.2) _ 0 fun s hs => by
    simp only [mem_Ioi] at hs ⊢; linarith

/-- **`D = ½ ∂̄₀` on the node pair, `-` side**: `τξ⁻ = ½ (∂_s + J₀ ∂_t)(τr⁻)` on `s < R - 1`. -/
theorem glN_crScN_far (h : (secScN J hsm G δ h0 hmono hA hδ hδ0 hG) 0)
    (k : Fin (Module.finrank ℝ E)) :
    Van (Iio (R - 1)) (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (glN δ h0 hmono R ϑ jy 0 k (crScN J hsm G δ h0 hmono hA hδ hδ0 hG 0 h).1 -
        (1 / 2 : ℝ) • glDbar δ h0 hmono 0 (J.J q) (glWN δ h0 hmono R ϑ jy 0) k h.1)) := by
  have e : glN δ h0 hmono R ϑ jy 0 k (crScN J hsm G δ h0 hmono hA hδ hδ0 hG 0 h).1 -
      (1 / 2 : ℝ) • glDbar δ h0 hmono 0 (J.J q) (glWN δ h0 hmono R ϑ jy 0) k h.1 =
      -reflH (R + A.s0 jy) ϑ (neckRowNL G δ h0 hmono 0 (J.J q) (jy, k) h.1 -
        neckDbarNL δ h0 hmono (J.J q) 0 (jy, k) h.1) := by
    have e1 : glN δ h0 hmono R ϑ jy 0 k (crScN J hsm G δ h0 hmono hA hδ hδ0 hG 0 h).1 =
        -reflH (R + A.s0 jy) ϑ (neckRowNL G δ h0 hmono 0 (J.J q) (jy, k) h.1) := rfl
    rw [e1, ← reflH_neckDbarNL, map_sub]
    abel
  rw [e, map_neg]
  exact Neck.van_neg (van_reflH (neckRowNL_far G δ h0 hmono (J.J q) 0 (jy, k) h.2) _ _
    fun s hs => by simp only [mem_Iio] at hs; simp only [mem_Ioi]; linarith)

end NodeFar

/-! ## 3. The node pair of a form and the total hat gluing `Φ̂_a` -/

section NodeHat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ}
  (hR2 : 2 ≤ R) (ϑ : ℝ) (n : ℕ)

/-- **The node pair of a form and `Φ̂_a`**: for the pair `(ξ⁺, ξ⁻) = nodePairF y ∈ F` (Memoir
p. 51), `Φ̂_a(ξ⁺, ξ⁻) = ([⊕̂_a]_{Z_a}, ⊖̂_a)` with `⊕̂_a = glHat`, `⊖̂_a = glAnti` read on the fibre
blocks.  The point is `τ ξ⁻ = ξ⁻(s - R, t - ϑ) = -G_y(R + s₀ - s, ϑ - t)`, i.e.
`shH R ϑ ∘ reflH s₀ 0 = reflH (R + s₀) ϑ` (`Neck.shH_comp_reflH`). -/
theorem phiHat_nodePairF (y : (fibreBlocks A δ h0 hmono) n) (k : Fin (Module.finrank ℝ E)) :
    Neck.PhiHat 2 δ h0 hmono hβ hR2 ϑ n (nodePairF δ h0 hmono n k y) =
      (Neck.qZo 2 δ h0 hmono (R := R) n
          (glHat δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) n k y),
        glAnti δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) n k y) := by
  have e : shH R ϑ (-reflH (A.s0 (glNodeY A)) 0 (glFibNeck δ h0 hmono n (glNodeY A, k) y)) =
      glN δ h0 hmono R ϑ (glNodeY A) n k y := by
    rw [map_neg, Neck.shH_comp_reflH, zero_add, add_comm (A.s0 _) R]; rfl
  refine Prod.ext ?_ ?_
  · change Neck.qZo 2 δ h0 hmono (R := R) n (mulHL _ (Neck.m1 hβ R (2 + n))
        (glP δ h0 hmono (glNodeX A) n k y)) + Neck.qZo 2 δ h0 hmono (R := R) n
        (mulHL _ (Neck.m2 hβ R (2 + n)) (shH R ϑ (-reflH (A.s0 (glNodeY A)) 0
          (glFibNeck δ h0 hmono n (glNodeY A, k) y)))) = _
    rw [e, ← map_add]; rfl
  · change mulHL _ (Neck.m5 hβ R (2 + n)) (glP δ h0 hmono (glNodeX A) n k y) +
        mulHL _ (Neck.m1 hβ R (2 + n)) (shH R ϑ (-reflH (A.s0 (glNodeY A)) 0
          (glFibNeck δ h0 hmono n (glNodeY A, k) y))) = _
    rw [e]; rfl

/-- `π̂_a` on the node pair of a form, read through `Φ̂_a`: the hat gluing part is kept and the
hat anti-gluing part is removed. -/
theorem phiHat_piHatLvl_nodePairF (y : (fibreBlocks A δ h0 hmono) n)
    (k : Fin (Module.finrank ℝ E)) :
    Neck.PhiHat 2 δ h0 hmono hβ hR2 ϑ n
        (Neck.piHatLvl 2 δ h0 hmono hβ hR2 ϑ n (nodePairF δ h0 hmono n k y)) =
      (Neck.qZo 2 δ h0 hmono (R := R) n
          (glHat δ h0 hmono hβ R ϑ (glNodeX A) (glNodeY A) n k y), 0) := by
  rw [Neck.phiHat_piHatLvl, phiHat_nodePairF]

end NodeHat

/-! ## 4. The equations (4.18) as printed -/

section Printed

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < glA0 hG)

/-- **Memoir (4.18), first equation** (p. 116; at `(a, 0)`, `u ≡ q`, so `Γ = id` and
`δ(a, 0) = id`): for `ξ = filledOp a h`,
`⊕̂_a(ξ) = ½ (∂_s + J₀ ∂_t) ⊕_a(h)`, `J₀ = J(q)`,
almost everywhere on `(1, R - 1) × S¹ ⊂ Z_a`, in every coordinate `k`.  Here `⊕_a(h) = c +
β_a r⁺ + (1 - β_a) τr⁻` and `∂̄₀ c = 0`, so the right side is `½ glDbar` of `glGlueW`
(`hasWeakDeriv_glue_s`, `hasWeakDeriv_glue_t`).  On `s > 1` the neck blocks are the memoir's
`h^±` (the neck cut-off is `1` there); the interval contains the gluing region
`|s - R/2| ≤ 2` (`glA0_spec`).

Readings (as in `GWMemoir.GlueFilled`): the glued equation carries `½`, as printed on pp. 103
and 117, "`½[∂_s(v_a + h_a) + …]`", while the anti-glued one is `∂̄₀ = ∂_s + J(0)∂_t` without
`½`; we take both as printed.  On p. 117 "`h_a = ⊕̂_a(h⁺, h⁻)`" is read as `⊕_a(h⁺, h⁻)`: `h`
carries a constant, and `⊕̂_a` is defined on `F`, which has none. -/
theorem memoir_equation_4_18_glue (h : (secScN J hsm G δ h0 hmono hA hδ hδ0 hG) 0)
    (k : Fin (Module.finrank ℝ E)) :
    Van (Ioo 1 (glLength a - 1)) (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (glHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k
          (filledOp J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 h).1 -
        (1 / 2 : ℝ) • glDbar δ h0 hmono 0 (J.J q) (glGlueW δ h0 hmono isCutoff_stdCutoff
          (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0) k h.1)) := by
  set Y := (crScN J hsm G δ h0 hmono hA hδ hδ0 hG 0 h).1
  have e : glHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k
          (filledOp J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 h).1 -
        (1 / 2 : ℝ) • glDbar δ h0 hmono 0 (J.J q) (glGlueW δ h0 hmono isCutoff_stdCutoff
          (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0) k h.1 =
      mulHL _ (Neck.m1 isCutoff_stdCutoff (glLength a) (2 + 0))
          (glP δ h0 hmono (glNodeX A) 0 k Y -
            (1 / 2 : ℝ) • glDbar δ h0 hmono 0 (J.J q) (glWP δ h0 hmono (glNodeX A) 0) k h.1) +
        mulHL _ (Neck.m2 isCutoff_stdCutoff (glLength a) (2 + 0))
          (glN δ h0 hmono (glLength a) (glTwist a) (glNodeY A) 0 k Y -
            (1 / 2 : ℝ) • glDbar δ h0 hmono 0 (J.J q)
              (glWN δ h0 hmono (glLength a) (glTwist a) (glNodeY A) 0) k h.1) := by
    rw [filledOp_glue, glDbar_glue]
    change mulHL _ (Neck.m1 isCutoff_stdCutoff (glLength a) (2 + 0))
        (glP δ h0 hmono (glNodeX A) 0 k Y) +
      mulHL _ (Neck.m2 isCutoff_stdCutoff (glLength a) (2 + 0))
        (glN δ h0 hmono (glLength a) (glTwist a) (glNodeY A) 0 k Y) + _ - _ = _
    simp only [map_sub, map_smul, smul_add]
    abel
  rw [e, map_add]
  refine Neck.van_add (van_mulHL (glP_crScN_far G δ h0 hmono (glNodeX A) J hsm hA hδ hδ0 hG h k) _
    fun s hs hs' => absurd hs.1 hs') (van_mulHL
      (glN_crScN_far G δ h0 hmono (glLength a) (glTwist a) (glNodeY A) J hsm hA hδ hδ0 hG h k) _
      fun s hs hs' => absurd hs.2 hs')

/-- **Memoir (4.18), second equation** (p. 116): for `ξ = filledOp a h`,
`⊖̂_a(ξ) = (∂_s + J₀ ∂_t) ⊖_a(h)`, `J₀ = J(q)`, almost everywhere on `(1, R - 1) × S¹`, in every
coordinate `k`.  Here `⊖_a(h) = -(1 - β_a) r⁺ + β_a τr⁻ + (1 - 2β_a) c'` and
`∂̄₀ ⊖_a(h) = glDbarAnti` (`hasWeakDeriv_antiGlue_s`, `hasWeakDeriv_antiGlue_t`).  The operator
`∂̄₀ = ∂_s + J(0)∂_t` carries no `½`, as printed on p. 117; with `D = ½ ∂̄₀` on the necks this is
the factor `2` of `hatScale a` (the reading recorded at `memoir_equation_4_18_glue`). -/
theorem memoir_equation_4_18_antiGlue (h : (secScN J hsm G δ h0 hmono hA hδ hδ0 hG) 0)
    (k : Fin (Module.finrank ℝ E)) :
    Van (Ioo 1 (glLength a - 1)) (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k
          (filledOp J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 h).1 -
        glDbarAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A)
          0 (J.J q) k h.1)) := by
  set Y := (crScN J hsm G δ h0 hmono hA hδ hδ0 hG 0 h).1
  have e : glAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A) 0 k
          (filledOp J hsm G δ h0 hmono hA hδ hδ0 hG ha ha0 0 h).1 -
        glDbarAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (glNodeX A) (glNodeY A)
          0 (J.J q) k h.1 =
      (2 : ℝ) • (mulHL _ (Neck.m5 isCutoff_stdCutoff (glLength a) (2 + 0))
          (glP δ h0 hmono (glNodeX A) 0 k Y -
            (1 / 2 : ℝ) • glDbar δ h0 hmono 0 (J.J q) (glWP δ h0 hmono (glNodeX A) 0) k h.1) +
        mulHL _ (Neck.m1 isCutoff_stdCutoff (glLength a) (2 + 0))
          (glN δ h0 hmono (glLength a) (glTwist a) (glNodeY A) 0 k Y -
            (1 / 2 : ℝ) • glDbar δ h0 hmono 0 (J.J q)
              (glWN δ h0 hmono (glLength a) (glTwist a) (glNodeY A) 0) k h.1)) := by
    rw [filledOp_antiGlue, glDbarAnti_eq]
    change (2 : ℝ) • (mulHL _ (Neck.m5 isCutoff_stdCutoff (glLength a) (2 + 0))
        (glP δ h0 hmono (glNodeX A) 0 k Y) +
      mulHL _ (Neck.m1 isCutoff_stdCutoff (glLength a) (2 + 0))
        (glN δ h0 hmono (glLength a) (glTwist a) (glNodeY A) 0 k Y)) + _ - _ = _
    simp only [map_sub, map_smul]
    module
  rw [e, map_smul, map_add]
  refine Neck.van_smul _ (Neck.van_add (van_mulHL
    (glP_crScN_far G δ h0 hmono (glNodeX A) J hsm hA hδ hδ0 hG h k) _
    fun s hs hs' => absurd hs.1 hs') (van_mulHL
      (glN_crScN_far G δ h0 hmono (glLength a) (glTwist a) (glNodeY A) J hsm hA hδ hδ0 hG h k) _
      fun s hs hs' => absurd hs.2 hs'))

end Printed

end GWMemoir
