import GWMemoir.GlueFilled
import GWMemoir.NeckNegSpaces

/-!
# The Leibniz rule for gluing on `H^{3+n,δ_n}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179: the gluing and anti-gluing
of p. 49 and the equations (4.18) of p. 116, at `u ≡ q` on two spheres joined at a node.  In the
memoir's coordinate `s` on the glued cylinder, `r⁺ = glWP`, `τr⁻ = glWN = r_y(R - s, ϑ - t)`,
`c' = glC`, `β_a' = dβa`.

* `Neck.reflH_comp_shH`, `Neck.shH_comp_reflH`: reflections and shifts compose to reflections;
  `Neck.dsH_reflH_neg`, `Neck.dtH_reflH_neg`: `∂(u(c - s, ϑ - t)) = -(∂u)(c - s, ϑ - t)`.
* `glDbar`: `∂̄₀ = ∂_s + J₀ ∂_t` on a tuple of maps into `H^{3+n,δ_n}`, coordinate `k`.
* `glGlueW`: `⊕_a(h) = c + β_a r⁺ + (1 - β_a) τr⁻` less its constant `c`;
  `glAntiW`: `⊖_a(h) = -(1 - β_a) r⁺ + β_a τr⁻ + (1 - 2β_a) c'` less its part `(1 - 2β_a) c'`;
  `glDbarAnti`: `∂̄₀ ⊖_a(h)`.
* **`glDbar_glue`**, **`glDbarAnti_eq`**: the Leibniz rule on every level,
  `∂̄₀ ⊕_a(h) = ⊕̂_a(∂̄₀ r⁺, ∂̄₀ r⁻) + β_a'(r⁺ - τr⁻)` and
  `∂̄₀ ⊖_a(h) = ⊖̂_a(∂̄₀ r⁺, ∂̄₀ r⁻) + β_a'(r⁺ + τr⁻ - 2c')`, the terms `glComP`, `glComM` of
  `GWMemoir.GlueFilledK`.
* `hasWeakDeriv_glue_s`, `hasWeakDeriv_glue_t`, `hasWeakDeriv_antiGlue_s`,
  `hasWeakDeriv_antiGlue_t`, `val_glDbarAnti`: the functions `⊕_a(h)`, `⊖_a(h)` on `ℝ × S¹`,
  constants included, have these weak derivatives.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. Reflections, shifts and derivatives -/

section Refl

variable {m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

lemma rot_rot_refl (ϑ θ t : ℝ) : rot θ (rot t ϑ) = rot t (ϑ - θ) := by
  simp only [rot]
  rw [AddCircle.coe_equivIoc]
  congr 2
  simp only [AddCircle.coe_sub]; abel

lemma rot_refl_rot (ϑ θ t : ℝ) : rot (rot θ t) ϑ = rot t (ϑ + θ) := by
  simp only [rot]
  rw [AddCircle.coe_equivIoc]
  congr 2
  simp only [AddCircle.coe_add]; abel

/-- `(τ_{c,ϑ} ∘ σ_{s,θ}) f = τ_{c-s,ϑ-θ} f` on `L²`, with `σ_{s,θ} f = f(· - s, · - θ)` and
`τ_{c,ϑ} f = f(c - ·, ϑ - ·)`. -/
lemma rfLp_comp_shLp (c ϑ s θ : ℝ) (f : Lp ℝ 2 cyl) :
    rfLp c ϑ (shLp s θ f) = rfLp (c - s) (ϑ - θ) f := by
  apply Lp.ext
  filter_upwards [coeFn_rfLp c ϑ (shLp s θ f),
    (measurePreserving_rfT c ϑ).quasiMeasurePreserving.ae_eq_comp (coeFn_shLp s θ f),
    coeFn_rfLp (c - s) (ϑ - θ) f] with x h1 h2 h3
  rw [h1, h3]
  simp only [Function.comp] at h2
  rw [h2]
  simp only [shT, rfT, rot_rot_refl]
  congr 2; ring

lemma shLp_comp_rfLp (c ϑ s θ : ℝ) (f : Lp ℝ 2 cyl) :
    shLp s θ (rfLp c ϑ f) = rfLp (c + s) (ϑ + θ) f := by
  apply Lp.ext
  filter_upwards [coeFn_shLp s θ (rfLp c ϑ f),
    (measurePreserving_shT s θ).quasiMeasurePreserving.ae_eq_comp (coeFn_rfLp c ϑ f),
    coeFn_rfLp (c + s) (ϑ + θ) f] with x h1 h2 h3
  rw [h1, h3]
  simp only [Function.comp] at h2
  rw [h2]
  simp only [shT, rfT, rot_refl_rot]
  congr 2; ring

lemma reflH_comp_shH (c ϑ s θ : ℝ) (u : H m hδ) :
    reflH c ϑ (shH s θ u) = reflH (c - s) (ϑ - θ) u :=
  valCLM_injective (rfLp_comp_shLp c ϑ s θ _)

lemma shH_comp_reflH (c ϑ s θ : ℝ) (u : H m hδ) :
    shH s θ (reflH c ϑ u) = reflH (c + s) (ϑ + θ) u :=
  valCLM_injective (shLp_comp_rfLp c ϑ s θ _)

lemma reflH_toH_csub (c ϑ : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    reflH c ϑ (toH m hδ hφ) = toH m hδ (hφ.csub (c, ϑ)) := by
  apply valCLM_injective
  apply Lp.ext
  filter_upwards [val_reflH (hδ := hδ) c ϑ (toH m hδ hφ),
    (measurePreserving_rfT c ϑ).quasiMeasurePreserving.ae_eq_comp (val_toH (m := m) (hδ := hδ) hφ),
    val_toH (m := m) (hδ := hδ) (hφ.csub (c, ϑ))] with x h1 h2 h3
  rw [h1, h3]
  simp only [Function.comp] at h2
  rw [h2]
  have := (hφ.csub (c, ϑ)).eq_rfT c ϑ x
  simp only [sub_sub_cancel] at this
  exact this.symm

lemma toH_eq_neg_of {φ ψ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) (h : φ = -ψ) :
    toH m hδ hφ = -toH m hδ hψ := by
  apply valCLM_injective
  rw [map_neg]
  apply Lp.ext
  filter_upwards [val_toH (m := m) (hδ := hδ) hφ, val_toH (m := m) (hδ := hδ) hψ,
    Lp.coeFn_neg (valCLM m hδ (toH m hδ hψ))] with x h1 h2 h3
  rw [h1, h3, Pi.neg_apply, h2, h]; rfl

/-- `∂_s (u(c - s, ϑ - t)) = -(∂_s u)(c - s, ϑ - t)`. -/
lemma dsH_reflH_neg (c ϑ : ℝ) (u : H (m + 1) hδ) :
    GWMemoir.dsH m hδ (reflH c ϑ u) = -reflH c ϑ (GWMemoir.dsH m hδ u) := by
  have h := Continuous.ext_on (dense_test (m + 1) hδ)
    (f := fun u => GWMemoir.dsH m hδ (reflH c ϑ u)) (g := fun u => -reflH c ϑ (GWMemoir.dsH m hδ u))
    (by fun_prop) (by fun_prop)
    (by
      rintro _ ⟨φ, hφ, rfl⟩
      simp only [reflH_toH_csub, GWMemoir.dsH_toH]
      exact toH_eq_neg_of _ _ (Ds_csub hφ.smooth _))
  exact congrFun h u

/-- `∂_t (u(c - s, ϑ - t)) = -(∂_t u)(c - s, ϑ - t)`. -/
lemma dtH_reflH_neg (c ϑ : ℝ) (u : H (m + 1) hδ) :
    GWMemoir.dtH m hδ (reflH c ϑ u) = -reflH c ϑ (GWMemoir.dtH m hδ u) := by
  have h := Continuous.ext_on (dense_test (m + 1) hδ)
    (f := fun u => GWMemoir.dtH m hδ (reflH c ϑ u)) (g := fun u => -reflH c ϑ (GWMemoir.dtH m hδ u))
    (by fun_prop) (by fun_prop)
    (by
      rintro _ ⟨φ, hφ, rfl⟩
      simp only [reflH_toH_csub, GWMemoir.dtH_toH]
      exact toH_eq_neg_of _ _ (Dt_csub hφ.smooth _))
  exact congrFun h u

end Refl

/-! ## 2. Multipliers and derivatives -/

section MulDeriv

variable {m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

lemma mulHL_congr_fn {χ χ' : ℝ → ℝ} (e : χ = χ') (h : Mult m χ) (h' : Mult m χ') (u : H m hδ) :
    mulHL χ h u = mulHL χ' h' u := by subst e; rfl

lemma mulHL_neg_fn {χ : ℝ → ℝ} (h : Mult m χ) (h' : Mult m fun s => -χ s) (u : H m hδ) :
    mulHL (fun s => -χ s) h' u = -mulHL χ h u := by
  apply valCLM_injective
  rw [map_neg]
  apply Lp.ext
  filter_upwards [val_mulHL (hδ := hδ) _ h' u, val_mulHL (hδ := hδ) χ h u,
    Lp.coeFn_neg (valCLM m hδ (mulHL χ h u))] with x h1 h2 h3
  rw [h1, h3, Pi.neg_apply, h2]; ring

lemma mulHL_sum {ι : Type*} (s : Finset ι) {χ : ℝ → ℝ} (h : Mult m χ) (c : ι → ℝ)
    (u : ι → H m hδ) : ∑ i ∈ s, c i • mulHL χ h (u i) = mulHL χ h (∑ i ∈ s, c i • u i) := by
  rw [map_sum]; simp only [map_smul]

variable {β : ℝ → ℝ} {R : ℝ}

lemma mult_dβa (hβ : IsCutoff β) (m : ℕ) : Mult m (dβa β R) :=
  mult_of_hasCompactSupport (contDiff_dβa hβ)
    (HasCompactSupport.intro isCompact_Icc fun _ hs => dβa_eq_zero hβ hs) m

lemma mult_neg_dβa (hβ : IsCutoff β) (m : ℕ) : Mult m fun s => -dβa β R s :=
  mult_of_hasCompactSupport (contDiff_dβa hβ).neg
    (HasCompactSupport.intro (isCompact_Icc (a := R / 2 - 2) (b := R / 2 + 2)) fun _ hs => by
      simp [dβa_eq_zero hβ hs]) m

lemma deriv_βa_eq : deriv (fun s => βa β R s) = dβa β R := rfl

lemma deriv_one_sub_βa : deriv (fun s => 1 - βa β R s) = fun s => -dβa β R s := by
  funext s
  rw [deriv_const_sub]; rfl

lemma deriv_βa_sub_one : deriv (fun s => βa β R s - 1) = dβa β R := by
  funext s
  rw [deriv_sub_const]; rfl

lemma kq_one_eq : kq β R (fun _ => 1) = dβa β R := by
  funext s; simp [kq]

end MulDeriv

end GWMemoir.Neck

namespace GWMemoir

open Neck (βa F3 F4 multβ IsCutoff shH reflH mulHL trH Van van_shH van_reflH van_mulHL kq dβa
  glLength glTwist stdCutoff isCutoff_stdCutoff)

/-! ## 3. The Leibniz rule for gluing, on `H^{3+n,δ_n}` -/

section Leibniz

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (jx jy : Fin A.nn) (n : ℕ) (J₀ : E →L[ℝ] E)

/-- `∂_s (χ u) = χ' u + χ ∂_s u` on `H^{3+n,δ_n}`. -/
lemma dHL_s_mulHL {χ χ' : ℝ → ℝ} (hχ : deriv χ = χ') (h3 : Mult (3 + n) χ) (h2 : Mult (2 + n) χ)
    (h2' : Mult (2 + n) χ') (u : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    dHL δ h0 hmono n 0 (mulHL χ h3 u) =
      mulHL χ' h2' (incl32L δ h0 hmono n u) + mulHL χ h2 (dHL δ h0 hmono n 0 u) := by
  subst hχ
  have h3' : Mult (2 + n + 1) χ := ⟨h3.smooth, h3.bdd.imp fun C hC i hi => hC i (by omega)⟩
  have e : inclH (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n)
      (by omega : 2 + n + 1 ≤ 3 + n) le_rfl (mulHL χ h3 u) =
      mulHL χ h3' (inclH (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n)
        (by omega : 2 + n + 1 ≤ 3 + n) le_rfl u) := by
    apply valCLM_injective
    apply Lp.ext
    filter_upwards [Neck.val_mulHL (hδ := Neck.δ_nonneg δ h0 hmono n) χ h3 u,
      Neck.val_mulHL (hδ := Neck.δ_nonneg δ h0 hmono n) χ h3'
        (inclH (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n)
          (by omega : 2 + n + 1 ≤ 3 + n) le_rfl u)] with x h1 h2
    exact h1.trans h2.symm
  change dsH (2 + n) _ (inclH _ _ _ _ (mulHL χ h3 u)) = _
  rw [e, NeckNeg.dsH_mulHL h3' h2 h2']
  rfl

/-- `∂_t (χ u) = χ ∂_t u` on `H^{3+n,δ_n}`. -/
lemma dHL_t_mulHL {χ : ℝ → ℝ} (h3 : Mult (3 + n) χ) (h2 : Mult (2 + n) χ)
    (u : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    dHL δ h0 hmono n 1 (mulHL χ h3 u) = mulHL χ h2 (dHL δ h0 hmono n 1 u) := by
  have h3' : Mult (2 + n + 1) χ := ⟨h3.smooth, h3.bdd.imp fun C hC i hi => hC i (by omega)⟩
  have e : inclH (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n)
      (by omega : 2 + n + 1 ≤ 3 + n) le_rfl (mulHL χ h3 u) =
      mulHL χ h3' (inclH (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n)
        (by omega : 2 + n + 1 ≤ 3 + n) le_rfl u) := by
    apply valCLM_injective
    apply Lp.ext
    filter_upwards [Neck.val_mulHL (hδ := Neck.δ_nonneg δ h0 hmono n) χ h3 u,
      Neck.val_mulHL (hδ := Neck.δ_nonneg δ h0 hmono n) χ h3'
        (inclH (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n)
          (by omega : 2 + n + 1 ≤ 3 + n) le_rfl u)] with x h1 h2
    exact h1.trans h2.symm
  change dtH (2 + n) _ (inclH _ _ _ _ (mulHL χ h3 u)) = _
  rw [e, NeckNeg.dtH_mulHL h3' h2]
  rfl

/-- **`∂̄₀ = ∂_s + J₀ ∂_t`** on a tuple `u` of maps into `H^{3+n,δ_n}` (one for each coordinate of
`E`), coordinate `k`: `∂_s u_k + ∑_l (J₀)_{kl} ∂_t u_l`. -/
def glDbar (u : Fin (Module.finrank ℝ E) →
      ((blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n)))
    (k : Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (dHL δ h0 hmono n 0).comp (u k) + ∑ l, Jm J₀ k l • (dHL δ h0 hmono n 1).comp (u l)

lemma glDbar_apply (u : Fin (Module.finrank ℝ E) →
      ((blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n)))
    (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    glDbar δ h0 hmono n J₀ u k v =
      dHL δ h0 hmono n 0 (u k v) + ∑ l, Jm J₀ k l • dHL δ h0 hmono n 1 (u l v) := by
  simp only [glDbar, add_apply, sum_apply,
    smul_apply, ContinuousLinearMap.comp_apply]

/-- **The gluing `⊕_a(h)` less its constant**: `⊕_a(h) = c + β_a r⁺ + (1 - β_a) τr⁻` (Memoir
p. 49, `h^± = c + r^±`); the remainder part `β_a r⁺ + (1 - β_a) τr⁻ ∈ H^{3+n,δ_n}`. -/
def glGlueW (k : Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (mulHL _ (Neck.m1 hβ R (3 + n))).comp (glWP δ h0 hmono jx n k) +
    (mulHL _ (Neck.m2 hβ R (3 + n))).comp (glWN δ h0 hmono R ϑ jy n k)

/-- **The anti-gluing `⊖_a(h)` less its constant part**: `⊖_a(h) = -(1 - β_a)(h⁺ - [h]_a) +
β_a(τh⁻ - [h]_a) = -(1 - β_a) r⁺ + β_a τr⁻ + (1 - 2β_a) c'` (Memoir p. 49, `[h]_a = c + c'`); the
part `-(1 - β_a) r⁺ + β_a τr⁻ ∈ H^{3+n,δ_n}`. -/
def glAntiW (k : Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (mulHL _ (Neck.m5 hβ R (3 + n))).comp (glWP δ h0 hmono jx n k) +
    (mulHL _ (Neck.m1 hβ R (3 + n))).comp (glWN δ h0 hmono R ϑ jy n k)

/-- **`∂̄₀ ⊖_a(h)`**, coordinate `k`: `∂̄₀` of `-(1 - β_a) r⁺ + β_a τr⁻`, plus
`∂_s((1 - 2β_a) c') = -2 β_a' c'` (`hasWeakDeriv_antiGlue_s`, `hasWeakDeriv_antiGlue_t`). -/
def glDbarAnti (k : Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  glDbar δ h0 hmono n J₀ (glAntiW δ h0 hmono hβ R ϑ jx jy n) k -
    (2 : ℝ) • (glC δ h0 hmono R ϑ jx jy n k).smulRight
      (toH (2 + n) (Neck.δ_nonneg δ h0 hmono n)
        (Neck.isTest_kq (R := R) (F := fun _ => (1 : ℝ)) hβ contDiff_const))

lemma glComP_eq (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    glComP δ h0 hmono hβ R ϑ jx jy n k v =
      mulHL _ (Neck.mult_dβa (R := R) hβ (2 + n)) (incl32L δ h0 hmono n (glWP δ h0 hmono jx n k v)) +
        mulHL _ (Neck.mult_neg_dβa (R := R) hβ (2 + n))
          (incl32L δ h0 hmono n (glWN δ h0 hmono R ϑ jy n k v)) := by
  change mulHL _ _ (incl32L δ h0 hmono n (glWP δ h0 hmono jx n k v - glWN δ h0 hmono R ϑ jy n k v)) = _
  rw [Neck.mulHL_congr_fn Neck.kq_one_eq _ (Neck.mult_dβa (R := R) hβ (2 + n)),
    Neck.mulHL_neg_fn (Neck.mult_dβa (R := R) hβ (2 + n)), map_sub, map_sub, sub_eq_add_neg]

lemma glComM_eq (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    glComM δ h0 hmono hβ R ϑ jx jy n k v =
      mulHL _ (Neck.mult_dβa (R := R) hβ (2 + n)) (incl32L δ h0 hmono n (glWP δ h0 hmono jx n k v)) +
        mulHL _ (Neck.mult_dβa (R := R) hβ (2 + n)) (incl32L δ h0 hmono n (glWN δ h0 hmono R ϑ jy n k v)) -
      (2 : ℝ) • (glC δ h0 hmono R ϑ jx jy n k v • toH (2 + n) (Neck.δ_nonneg δ h0 hmono n)
        (Neck.isTest_kq (R := R) (F := fun _ => (1 : ℝ)) hβ contDiff_const)) := by
  change mulHL _ _ (incl32L δ h0 hmono n (glWP δ h0 hmono jx n k v + glWN δ h0 hmono R ϑ jy n k v)) -
    _ = _
  rw [Neck.mulHL_congr_fn Neck.kq_one_eq _ (Neck.mult_dβa (R := R) hβ (2 + n)), map_add, map_add]
  rfl

/-- **The Leibniz rule for gluing** on `H^{3+n,δ_n}`:
`∂̄₀(⊕_a h) = ⊕̂_a(∂̄₀ r⁺, ∂̄₀ r⁻) + β_a'(r⁺ - τr⁻)`, i.e.
`∂̄₀(β_a r⁺ + (1 - β_a) τr⁻) = β_a ∂̄₀ r⁺ + (1 - β_a) ∂̄₀(τr⁻) + β_a'(r⁺ - τr⁻)`
(the constant `c` of `⊕_a h` has no derivative, `hasWeakDeriv_glue_s`). -/
theorem glDbar_glue (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    glDbar δ h0 hmono n J₀ (glGlueW δ h0 hmono hβ R ϑ jx jy n) k v =
      mulHL _ (Neck.m1 hβ R (2 + n)) (glDbar δ h0 hmono n J₀ (glWP δ h0 hmono jx n) k v) +
        mulHL _ (Neck.m2 hβ R (2 + n)) (glDbar δ h0 hmono n J₀ (glWN δ h0 hmono R ϑ jy n) k v) +
        glComP δ h0 hmono hβ R ϑ jx jy n k v := by
  simp only [glDbar_apply, glGlueW, add_apply,
    ContinuousLinearMap.comp_apply, map_add,
    dHL_t_mulHL δ h0 hmono n (Neck.m1 hβ R (3 + n)) (Neck.m1 hβ R (2 + n)),
    dHL_t_mulHL δ h0 hmono n (Neck.m2 hβ R (3 + n)) (Neck.m2 hβ R (2 + n)),
    smul_add, Finset.sum_add_distrib, Neck.mulHL_sum]
  rw [dHL_s_mulHL δ h0 hmono n Neck.deriv_βa_eq (Neck.m1 hβ R (3 + n)) (Neck.m1 hβ R (2 + n))
      (Neck.mult_dβa (R := R) hβ (2 + n)),
    dHL_s_mulHL δ h0 hmono n Neck.deriv_one_sub_βa (Neck.m2 hβ R (3 + n))
      (Neck.m2 hβ R (2 + n)) (Neck.mult_neg_dβa (R := R) hβ (2 + n)), glComP_eq]
  abel

/-- **The Leibniz rule for anti-gluing** on `H^{3+n,δ_n}`:
`∂̄₀(⊖_a h) = ⊖̂_a(∂̄₀ r⁺, ∂̄₀ r⁻) + β_a'(r⁺ + τr⁻ - 2c')`, i.e.
`∂̄₀ ⊖_a(h) = -(1 - β_a) ∂̄₀ r⁺ + β_a ∂̄₀(τr⁻) + β_a'(r⁺ + τr⁻ - 2c')`. -/
theorem glDbarAnti_eq (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    glDbarAnti δ h0 hmono hβ R ϑ jx jy n J₀ k v =
      mulHL _ (Neck.m5 hβ R (2 + n)) (glDbar δ h0 hmono n J₀ (glWP δ h0 hmono jx n) k v) +
        mulHL _ (Neck.m1 hβ R (2 + n)) (glDbar δ h0 hmono n J₀ (glWN δ h0 hmono R ϑ jy n) k v) +
        glComM δ h0 hmono hβ R ϑ jx jy n k v := by
  simp only [glDbarAnti, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, glDbar_apply, glAntiW, add_apply,
    ContinuousLinearMap.comp_apply, map_add,
    dHL_t_mulHL δ h0 hmono n (Neck.m5 hβ R (3 + n)) (Neck.m5 hβ R (2 + n)),
    dHL_t_mulHL δ h0 hmono n (Neck.m1 hβ R (3 + n)) (Neck.m1 hβ R (2 + n)),
    smul_add, Finset.sum_add_distrib, Neck.mulHL_sum]
  rw [dHL_s_mulHL δ h0 hmono n Neck.deriv_βa_sub_one (Neck.m5 hβ R (3 + n)) (Neck.m5 hβ R (2 + n))
      (Neck.mult_dβa (R := R) hβ (2 + n)),
    dHL_s_mulHL δ h0 hmono n Neck.deriv_βa_eq (Neck.m1 hβ R (3 + n)) (Neck.m1 hβ R (2 + n))
      (Neck.mult_dβa (R := R) hβ (2 + n)), glComM_eq]
  abel

end Leibniz

/-! ### The constants: `⊕_a(h)` and `⊖_a(h)` as functions on `ℝ × S¹` -/

section Weak

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (jx jy : Fin A.nn) (n : ℕ)

lemma hasWeakDeriv_dHL_s (u : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    HasWeakDeriv 1 0 (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n) u)
      (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n) (dHL δ h0 hmono n 0 u)) :=
  (dv_spec (H.toSub (inclH (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n)
    (by omega : 2 + n + 1 ≤ 3 + n) le_rfl u)) (idxS (2 + n))).1.congr_ae (ae_eq_refl _)
      (coeFn_dsH _).symm

lemma hasWeakDeriv_dHL_t (u : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    HasWeakDeriv 0 1 (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n) u)
      (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n) (dHL δ h0 hmono n 1 u)) :=
  (dv_spec (H.toSub (inclH (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n)
    (by omega : 2 + n + 1 ≤ 3 + n) le_rfl u)) (idxT (2 + n))).1.congr_ae (ae_eq_refl _)
      (coeFn_dtH _).symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
lemma smPer_fn_s {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) : SmPer fun x : ℝ × ℝ => χ x.1 :=
  ⟨hχ.comp contDiff_fst, fun _ _ => rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
lemma Ds_fn_s {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    Ds (fun x : ℝ × ℝ => χ x.1) = fun x => deriv χ x.1 := by
  have hd : Differentiable ℝ χ := hχ.differentiable (by simp)
  funext ⟨s, t⟩
  exact (hasDerivAt_s (φ := fun x : ℝ × ℝ => χ x.1) (hd.comp differentiable_fst) s t).unique
    (hd s).hasDerivAt

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
lemma Dt_fn_s {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) : Dt (fun x : ℝ × ℝ => χ x.1) = fun _ => 0 := by
  have hd : Differentiable ℝ χ := hχ.differentiable (by simp)
  funext ⟨s, t⟩
  exact (hasDerivAt_t (φ := fun x : ℝ × ℝ => χ x.1) (hd.comp differentiable_fst) s t).unique
    (hasDerivAt_const t (χ s))

/-- **`⊕_a(h) = c + β_a r⁺ + (1 - β_a) τr⁻` as a function**: its weak derivative `∂_s` is that of
`glGlueW` (the constant `c` of the neck `jx` has none). -/
theorem hasWeakDeriv_glue_s (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    HasWeakDeriv 1 0 (fun x => neckCL δ h0 hmono n (jx, k) v +
        valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n) (glGlueW δ h0 hmono hβ R ϑ jx jy n k v) x)
      (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)
        (dHL δ h0 hmono n 0 (glGlueW δ h0 hmono hβ R ϑ jx jy n k v))) := by
  have hc := smPer_fn_s (contDiff_const (c := neckCL δ h0 hmono n (jx, k) v))
  refine (hc.hasWeakDeriv_s.add' (hasWeakDeriv_dHL_s δ h0 hmono n _) hc.locL
    (locL_of_memLp (Lp.memLp _)) hc.ds.locL (locL_of_memLp (Lp.memLp _))).congr_fun fun x => ?_
  simp [Ds_fn_s contDiff_const]

/-- The same for `∂_t`. -/
theorem hasWeakDeriv_glue_t (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    HasWeakDeriv 0 1 (fun x => neckCL δ h0 hmono n (jx, k) v +
        valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n) (glGlueW δ h0 hmono hβ R ϑ jx jy n k v) x)
      (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)
        (dHL δ h0 hmono n 1 (glGlueW δ h0 hmono hβ R ϑ jx jy n k v))) := by
  have hc := smPer_fn_s (contDiff_const (c := neckCL δ h0 hmono n (jx, k) v))
  refine (hc.hasWeakDeriv_t.add' (hasWeakDeriv_dHL_t δ h0 hmono n _) hc.locL
    (locL_of_memLp (Lp.memLp _)) hc.dt.locL (locL_of_memLp (Lp.memLp _))).congr_fun fun x => ?_
  simp [Dt_fn_s contDiff_const]

include hβ in
lemma contDiff_antiCst (c : ℝ) : ContDiff ℝ ∞ fun s => (1 - 2 * βa β R s) * c :=
  (contDiff_const.sub (contDiff_const.mul (Neck.contDiff_βa hβ))).mul contDiff_const

include hβ in
lemma deriv_antiCst (c : ℝ) (s : ℝ) :
    deriv (fun s => (1 - 2 * βa β R s) * c) s = -(2 * (c * dβa β R s)) := by
  have hb : DifferentiableAt ℝ (βa β R) s := (Neck.contDiff_βa hβ).differentiable (by simp) s
  have h1 : HasDerivAt (fun s => (1 - 2 * βa β R s) * c) ((0 - 2 * dβa β R s) * c) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (hb.hasDerivAt.const_mul 2)).mul_const c
  rw [h1.deriv]; ring

/-- **`⊖_a(h) = -(1 - β_a) r⁺ + β_a τr⁻ + (1 - 2β_a) c'` as a function**: its weak derivative
`∂_s` is `∂_s` of `glAntiW` minus `2 β_a' c'`. -/
theorem hasWeakDeriv_antiGlue_s (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    HasWeakDeriv 1 0 (fun x =>
        valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n) (glAntiW δ h0 hmono hβ R ϑ jx jy n k v) x +
          (1 - 2 * βa β R x.1) * glC δ h0 hmono R ϑ jx jy n k v)
      (fun x => valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)
          (dHL δ h0 hmono n 0 (glAntiW δ h0 hmono hβ R ϑ jx jy n k v)) x -
        2 * (glC δ h0 hmono R ϑ jx jy n k v * dβa β R x.1)) := by
  have hc := smPer_fn_s (contDiff_antiCst hβ (R := R)
    (glC δ h0 hmono R ϑ jx jy n k v))
  refine ((hasWeakDeriv_dHL_s δ h0 hmono n _).add' hc.hasWeakDeriv_s
    (locL_of_memLp (Lp.memLp _)) hc.locL (locL_of_memLp (Lp.memLp _)) hc.ds.locL).congr_fun
      fun x => ?_
  simp only [Ds_fn_s (contDiff_antiCst hβ R _), deriv_antiCst hβ R]
  ring

/-- The same for `∂_t`: the part `(1 - 2β_a) c'` depends on `s` alone. -/
theorem hasWeakDeriv_antiGlue_t (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    HasWeakDeriv 0 1 (fun x =>
        valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n) (glAntiW δ h0 hmono hβ R ϑ jx jy n k v) x +
          (1 - 2 * βa β R x.1) * glC δ h0 hmono R ϑ jx jy n k v)
      (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)
          (dHL δ h0 hmono n 1 (glAntiW δ h0 hmono hβ R ϑ jx jy n k v))) := by
  have hc := smPer_fn_s (contDiff_antiCst hβ (R := R)
    (glC δ h0 hmono R ϑ jx jy n k v))
  refine ((hasWeakDeriv_dHL_t δ h0 hmono n _).add' hc.hasWeakDeriv_t
    (locL_of_memLp (Lp.memLp _)) hc.locL (locL_of_memLp (Lp.memLp _)) hc.dt.locL).congr_fun
      fun x => ?_
  rw [Dt_fn_s (contDiff_antiCst hβ R _), add_zero]

/-- `glDbarAnti` is `∂_s ⊖_a(h)_k + ∑_l (J₀)_{kl} ∂_t ⊖_a(h)_l`, with the weak derivatives of
`hasWeakDeriv_antiGlue_s`, `hasWeakDeriv_antiGlue_t`. -/
theorem val_glDbarAnti (J₀ : E →L[ℝ] E) (k : Fin (Module.finrank ℝ E))
    (v : (blocks A δ h0 hmono) n) :
    (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n) (glDbarAnti δ h0 hmono hβ R ϑ jx jy n J₀ k v) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
        (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)
            (dHL δ h0 hmono n 0 (glAntiW δ h0 hmono hβ R ϑ jx jy n k v)) x -
          2 * (glC δ h0 hmono R ϑ jx jy n k v * dβa β R x.1)) +
        ∑ l, Jm J₀ k l * valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)
          (dHL δ h0 hmono n 1 (glAntiW δ h0 hmono hβ R ϑ jx jy n l v)) x := by
  set T := toH (2 + n) (Neck.δ_nonneg δ h0 hmono n)
    (Neck.isTest_kq (R := R) (F := fun _ => (1 : ℝ)) hβ contDiff_const)
  have e : glDbarAnti δ h0 hmono hβ R ϑ jx jy n J₀ k v =
      (dHL δ h0 hmono n 0 (glAntiW δ h0 hmono hβ R ϑ jx jy n k v) +
        ∑ l, Jm J₀ k l • dHL δ h0 hmono n 1 (glAntiW δ h0 hmono hβ R ϑ jx jy n l v)) -
      (2 : ℝ) • (glC δ h0 hmono R ϑ jx jy n k v • T) := by
    simp only [glDbarAnti, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      glDbar_apply, T]
  rw [e]
  filter_upwards [val_sub_ae (k := 2 + n) _ _, val_add_ae (k := 2 + n) _ _,
    coeFn_sumH (k := 2 + n) Finset.univ fun l => Jm J₀ k l •
      dHL δ h0 hmono n 1 (glAntiW δ h0 hmono hβ R ϑ jx jy n l v),
    ae_all_iff.2 fun l => val_smul_ae (k := 2 + n) (hd := Neck.δ_nonneg δ h0 hmono n) (Jm J₀ k l)
      (dHL δ h0 hmono n 1 (glAntiW δ h0 hmono hβ R ϑ jx jy n l v)),
    val_smul_ae (k := 2 + n) (hd := Neck.δ_nonneg δ h0 hmono n) (2 : ℝ)
      (glC δ h0 hmono R ϑ jx jy n k v • T),
    val_smul_ae (k := 2 + n) (hd := Neck.δ_nonneg δ h0 hmono n)
      (glC δ h0 hmono R ϑ jx jy n k v) T,
    Neck.val_toH (m := 2 + n) (hδ := Neck.δ_nonneg δ h0 hmono n)
      (Neck.isTest_kq (R := R) (F := fun _ => (1 : ℝ)) hβ contDiff_const)] with
    x h1 h2 h3 h4 h5 h6 h7
  refine h1.trans ?_
  rw [h2, h3, Finset.sum_congr rfl fun l _ => h4 l, h5, smul_eq_mul, h6, smul_eq_mul]
  rw [show (H.val T : ℝ × ℝ → ℝ) x = kq β R (fun _ => 1) x.1 from h7, Neck.kq_one_eq]
  change _ = (H.val (dHL δ h0 hmono n 0 (glAntiW δ h0 hmono hβ R ϑ jx jy n k v)) x - _) +
    ∑ l, Jm J₀ k l * H.val (dHL δ h0 hmono n 1 (glAntiW δ h0 hmono hβ R ϑ jx jy n l v)) x
  simp only [smul_eq_mul]
  ring

end Weak

end GWMemoir
