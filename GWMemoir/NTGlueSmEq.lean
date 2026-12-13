import GWMemoir.NTGlueSmCpt

/-!
# The equations (4.18) at a node pair on any nodal surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.4)–(4.6) (pp. 103–104),
(4.18) (p. 116) and the proof of Proposition 5.5 (pp. 152–160), at a constant map `u ≡ q` from a
nodal surface `Xs`, on the data `P : NTSmNode J A δ h0 hmono` at a node pair.  The statements and
proofs are those of `GWMemoir.GlueEquationsLeibniz`, `GWMemoir.GlueEquations` §2–3,
`GWMemoir.GlueKEstimateAnti`, `GWMemoir.GlueKEstimateAntiW` and `GWMemoir.GlueKEstimateAntiLvl`
with the sections and the fibre of `Xs`:

* `ntSmGlDbar`, `ntSmGlGlueW`, `ntSmGlAntiW`, `ntSmGlDbar_glue`, `ntSmGlDbarAnti_eq`: the
  Leibniz rule for `∂̄₀` past the gluing and the anti-gluing;
* `ntSmGlP_crScN_far`, `ntSmGlN_crScN_far`: `D = ½ ∂̄₀` on the node pair far from the discs
  (`neckRowNL_far`, which holds on any `Xs`);
* `ntSmMemoir_equation_4_18_glue`, `ntSmMemoir_equation_4_18_antiGlue`;
* the anti-glued part of the centre bound on every level (`GWMemoir.GlueKEstimateAntiLvl`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (βa F3 F4 multβ IsCutoff shH reflH mulHL trH Van van_shH van_reflH van_mulHL kq dβa
  glLength glTwist stdCutoff isCutoff_stdCutoff dsH_shH dtH_shH)
section Leibniz

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (jx jy : Fin A.nn) (n : ℕ) (J₀ : E →L[ℝ] E)

/-- `∂_s (χ u) = χ' u + χ ∂_s u` on `H^{3+n,δ_n}`. -/
lemma ntSmDHL_s_mulHL {χ χ' : ℝ → ℝ} (hχ : deriv χ = χ') (h3 : Mult (3 + n) χ) (h2 : Mult (2 + n) χ)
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
lemma ntSmDHL_t_mulHL {χ : ℝ → ℝ} (h3 : Mult (3 + n) χ) (h2 : Mult (2 + n) χ)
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
def ntSmGlDbar (u : Fin (Module.finrank ℝ E) →
      ((blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n)))
    (k : Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (dHL δ h0 hmono n 0).comp (u k) + ∑ l, Jm J₀ k l • (dHL δ h0 hmono n 1).comp (u l)

lemma ntSmGlDbar_apply (u : Fin (Module.finrank ℝ E) →
      ((blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n)))
    (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    ntSmGlDbar δ h0 hmono n J₀ u k v =
      dHL δ h0 hmono n 0 (u k v) + ∑ l, Jm J₀ k l • dHL δ h0 hmono n 1 (u l v) := by
  simp only [ntSmGlDbar, add_apply, sum_apply,
    smul_apply, ContinuousLinearMap.comp_apply]

/-- **The gluing `⊕_a(h)` less its constant**: `⊕_a(h) = c + β_a r⁺ + (1 - β_a) τr⁻` (Memoir
p. 49, `h^± = c + r^±`); the remainder part `β_a r⁺ + (1 - β_a) τr⁻ ∈ H^{3+n,δ_n}`. -/
def ntSmGlGlueW (k : Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (mulHL _ (Neck.m1 hβ R (3 + n))).comp (ntWP δ h0 hmono jx n k) +
    (mulHL _ (Neck.m2 hβ R (3 + n))).comp (ntWN δ h0 hmono R ϑ jy n k)

/-- **The anti-gluing `⊖_a(h)` less its constant part**: `⊖_a(h) = -(1 - β_a)(h⁺ - [h]_a) +
β_a(τh⁻ - [h]_a) = -(1 - β_a) r⁺ + β_a τr⁻ + (1 - 2β_a) c'` (Memoir p. 49, `[h]_a = c + c'`); the
part `-(1 - β_a) r⁺ + β_a τr⁻ ∈ H^{3+n,δ_n}`. -/
def ntSmGlAntiW (k : Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (mulHL _ (Neck.m5 hβ R (3 + n))).comp (ntWP δ h0 hmono jx n k) +
    (mulHL _ (Neck.m1 hβ R (3 + n))).comp (ntWN δ h0 hmono R ϑ jy n k)

/-- **`∂̄₀ ⊖_a(h)`**, coordinate `k`: `∂̄₀` of `-(1 - β_a) r⁺ + β_a τr⁻`, plus
`∂_s((1 - 2β_a) c') = -2 β_a' c'` (`ntSmHasWeakDeriv_antiGlue_s`, `ntSmHasWeakDeriv_antiGlue_t`). -/
def ntSmGlDbarAnti (k : Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ntSmGlDbar δ h0 hmono n J₀ (ntSmGlAntiW δ h0 hmono hβ R ϑ jx jy n) k -
    (2 : ℝ) • (ntWC δ h0 hmono R ϑ jx jy n k).smulRight
      (toH (2 + n) (Neck.δ_nonneg δ h0 hmono n)
        (Neck.isTest_kq (R := R) (F := fun _ => (1 : ℝ)) hβ contDiff_const))

lemma ntSmGlComP_eq (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    ntComP δ h0 hmono hβ R ϑ jx jy n k v =
      mulHL _ (Neck.mult_dβa (R := R) hβ (2 + n)) (incl32L δ h0 hmono n (ntWP δ h0 hmono jx n k v)) +
        mulHL _ (Neck.mult_neg_dβa (R := R) hβ (2 + n))
          (incl32L δ h0 hmono n (ntWN δ h0 hmono R ϑ jy n k v)) := by
  change mulHL _ _ (incl32L δ h0 hmono n (ntWP δ h0 hmono jx n k v - ntWN δ h0 hmono R ϑ jy n k v)) = _
  rw [Neck.mulHL_congr_fn Neck.kq_one_eq _ (Neck.mult_dβa (R := R) hβ (2 + n)),
    Neck.mulHL_neg_fn (Neck.mult_dβa (R := R) hβ (2 + n)), map_sub, map_sub, sub_eq_add_neg]

lemma ntSmGlComM_eq (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    ntComM δ h0 hmono hβ R ϑ jx jy n k v =
      mulHL _ (Neck.mult_dβa (R := R) hβ (2 + n)) (incl32L δ h0 hmono n (ntWP δ h0 hmono jx n k v)) +
        mulHL _ (Neck.mult_dβa (R := R) hβ (2 + n)) (incl32L δ h0 hmono n (ntWN δ h0 hmono R ϑ jy n k v)) -
      (2 : ℝ) • (ntWC δ h0 hmono R ϑ jx jy n k v • toH (2 + n) (Neck.δ_nonneg δ h0 hmono n)
        (Neck.isTest_kq (R := R) (F := fun _ => (1 : ℝ)) hβ contDiff_const)) := by
  change mulHL _ _ (incl32L δ h0 hmono n (ntWP δ h0 hmono jx n k v + ntWN δ h0 hmono R ϑ jy n k v)) -
    _ = _
  rw [Neck.mulHL_congr_fn Neck.kq_one_eq _ (Neck.mult_dβa (R := R) hβ (2 + n)), map_add, map_add]
  rfl

/-- **The Leibniz rule for gluing** on `H^{3+n,δ_n}`:
`∂̄₀(⊕_a h) = ⊕̂_a(∂̄₀ r⁺, ∂̄₀ r⁻) + β_a'(r⁺ - τr⁻)`, i.e.
`∂̄₀(β_a r⁺ + (1 - β_a) τr⁻) = β_a ∂̄₀ r⁺ + (1 - β_a) ∂̄₀(τr⁻) + β_a'(r⁺ - τr⁻)`
(the constant `c` of `⊕_a h` has no derivative, `ntSmHasWeakDeriv_glue_s`). -/
theorem ntSmGlDbar_glue (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    ntSmGlDbar δ h0 hmono n J₀ (ntSmGlGlueW δ h0 hmono hβ R ϑ jx jy n) k v =
      mulHL _ (Neck.m1 hβ R (2 + n)) (ntSmGlDbar δ h0 hmono n J₀ (ntWP δ h0 hmono jx n) k v) +
        mulHL _ (Neck.m2 hβ R (2 + n)) (ntSmGlDbar δ h0 hmono n J₀ (ntWN δ h0 hmono R ϑ jy n) k v) +
        ntComP δ h0 hmono hβ R ϑ jx jy n k v := by
  simp only [ntSmGlDbar_apply, ntSmGlGlueW, add_apply,
    ContinuousLinearMap.comp_apply, map_add,
    ntSmDHL_t_mulHL δ h0 hmono n (Neck.m1 hβ R (3 + n)) (Neck.m1 hβ R (2 + n)),
    ntSmDHL_t_mulHL δ h0 hmono n (Neck.m2 hβ R (3 + n)) (Neck.m2 hβ R (2 + n)),
    smul_add, Finset.sum_add_distrib, Neck.mulHL_sum]
  rw [ntSmDHL_s_mulHL δ h0 hmono n Neck.deriv_βa_eq (Neck.m1 hβ R (3 + n)) (Neck.m1 hβ R (2 + n))
      (Neck.mult_dβa (R := R) hβ (2 + n)),
    ntSmDHL_s_mulHL δ h0 hmono n Neck.deriv_one_sub_βa (Neck.m2 hβ R (3 + n))
      (Neck.m2 hβ R (2 + n)) (Neck.mult_neg_dβa (R := R) hβ (2 + n)), ntSmGlComP_eq]
  abel

/-- **The Leibniz rule for anti-gluing** on `H^{3+n,δ_n}`:
`∂̄₀(⊖_a h) = ⊖̂_a(∂̄₀ r⁺, ∂̄₀ r⁻) + β_a'(r⁺ + τr⁻ - 2c')`, i.e.
`∂̄₀ ⊖_a(h) = -(1 - β_a) ∂̄₀ r⁺ + β_a ∂̄₀(τr⁻) + β_a'(r⁺ + τr⁻ - 2c')`. -/
theorem ntSmGlDbarAnti_eq (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    ntSmGlDbarAnti δ h0 hmono hβ R ϑ jx jy n J₀ k v =
      mulHL _ (Neck.m5 hβ R (2 + n)) (ntSmGlDbar δ h0 hmono n J₀ (ntWP δ h0 hmono jx n) k v) +
        mulHL _ (Neck.m1 hβ R (2 + n)) (ntSmGlDbar δ h0 hmono n J₀ (ntWN δ h0 hmono R ϑ jy n) k v) +
        ntComM δ h0 hmono hβ R ϑ jx jy n k v := by
  simp only [ntSmGlDbarAnti, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ntSmGlDbar_apply, ntSmGlAntiW, add_apply,
    ContinuousLinearMap.comp_apply, map_add,
    ntSmDHL_t_mulHL δ h0 hmono n (Neck.m5 hβ R (3 + n)) (Neck.m5 hβ R (2 + n)),
    ntSmDHL_t_mulHL δ h0 hmono n (Neck.m1 hβ R (3 + n)) (Neck.m1 hβ R (2 + n)),
    smul_add, Finset.sum_add_distrib, Neck.mulHL_sum]
  rw [ntSmDHL_s_mulHL δ h0 hmono n Neck.deriv_βa_sub_one (Neck.m5 hβ R (3 + n)) (Neck.m5 hβ R (2 + n))
      (Neck.mult_dβa (R := R) hβ (2 + n)),
    ntSmDHL_s_mulHL δ h0 hmono n Neck.deriv_βa_eq (Neck.m1 hβ R (3 + n)) (Neck.m1 hβ R (2 + n))
      (Neck.mult_dβa (R := R) hβ (2 + n)), ntSmGlComM_eq]
  abel

end Leibniz

section Weak

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (jx jy : Fin A.nn) (n : ℕ)

lemma ntSmHasWeakDeriv_dHL_s (u : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    HasWeakDeriv 1 0 (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n) u)
      (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n) (dHL δ h0 hmono n 0 u)) :=
  (dv_spec (H.toSub (inclH (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n)
    (by omega : 2 + n + 1 ≤ 3 + n) le_rfl u)) (idxS (2 + n))).1.congr_ae (ae_eq_refl _)
      (coeFn_dsH _).symm

lemma ntSmHasWeakDeriv_dHL_t (u : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    HasWeakDeriv 0 1 (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n) u)
      (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n) (dHL δ h0 hmono n 1 u)) :=
  (dv_spec (H.toSub (inclH (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n)
    (by omega : 2 + n + 1 ≤ 3 + n) le_rfl u)) (idxT (2 + n))).1.congr_ae (ae_eq_refl _)
      (coeFn_dtH _).symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
lemma ntSmSmPer_fn_s {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) : SmPer fun x : ℝ × ℝ => χ x.1 :=
  ⟨hχ.comp contDiff_fst, fun _ _ => rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
lemma NTSmDs_fn_s {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    Ds (fun x : ℝ × ℝ => χ x.1) = fun x => deriv χ x.1 := by
  have hd : Differentiable ℝ χ := hχ.differentiable (by simp)
  funext ⟨s, t⟩
  exact (hasDerivAt_s (φ := fun x : ℝ × ℝ => χ x.1) (hd.comp differentiable_fst) s t).unique
    (hd s).hasDerivAt

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
lemma NTSmDt_fn_s {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) : Dt (fun x : ℝ × ℝ => χ x.1) = fun _ => 0 := by
  have hd : Differentiable ℝ χ := hχ.differentiable (by simp)
  funext ⟨s, t⟩
  exact (hasDerivAt_t (φ := fun x : ℝ × ℝ => χ x.1) (hd.comp differentiable_fst) s t).unique
    (hasDerivAt_const t (χ s))

/-- **`⊕_a(h) = c + β_a r⁺ + (1 - β_a) τr⁻` as a function**: its weak derivative `∂_s` is that of
`ntSmGlGlueW` (the constant `c` of the neck `jx` has none). -/
theorem ntSmHasWeakDeriv_glue_s (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    HasWeakDeriv 1 0 (fun x => neckCL δ h0 hmono n (jx, k) v +
        valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n) (ntSmGlGlueW δ h0 hmono hβ R ϑ jx jy n k v) x)
      (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)
        (dHL δ h0 hmono n 0 (ntSmGlGlueW δ h0 hmono hβ R ϑ jx jy n k v))) := by
  have hc := ntSmSmPer_fn_s (contDiff_const (c := neckCL δ h0 hmono n (jx, k) v))
  refine (hc.hasWeakDeriv_s.add' (ntSmHasWeakDeriv_dHL_s δ h0 hmono n _) hc.locL
    (locL_of_memLp (Lp.memLp _)) hc.ds.locL (locL_of_memLp (Lp.memLp _))).congr_fun fun x => ?_
  simp [NTSmDs_fn_s contDiff_const]

/-- The same for `∂_t`. -/
theorem ntSmHasWeakDeriv_glue_t (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    HasWeakDeriv 0 1 (fun x => neckCL δ h0 hmono n (jx, k) v +
        valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n) (ntSmGlGlueW δ h0 hmono hβ R ϑ jx jy n k v) x)
      (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)
        (dHL δ h0 hmono n 1 (ntSmGlGlueW δ h0 hmono hβ R ϑ jx jy n k v))) := by
  have hc := ntSmSmPer_fn_s (contDiff_const (c := neckCL δ h0 hmono n (jx, k) v))
  refine (hc.hasWeakDeriv_t.add' (ntSmHasWeakDeriv_dHL_t δ h0 hmono n _) hc.locL
    (locL_of_memLp (Lp.memLp _)) hc.dt.locL (locL_of_memLp (Lp.memLp _))).congr_fun fun x => ?_
  simp [NTSmDt_fn_s contDiff_const]

include hβ in
lemma ntSmContDiff_antiCst (c : ℝ) : ContDiff ℝ ∞ fun s => (1 - 2 * βa β R s) * c :=
  (contDiff_const.sub (contDiff_const.mul (Neck.contDiff_βa hβ))).mul contDiff_const

include hβ in
lemma ntSmDeriv_antiCst (c : ℝ) (s : ℝ) :
    deriv (fun s => (1 - 2 * βa β R s) * c) s = -(2 * (c * dβa β R s)) := by
  have hb : DifferentiableAt ℝ (βa β R) s := (Neck.contDiff_βa hβ).differentiable (by simp) s
  have h1 : HasDerivAt (fun s => (1 - 2 * βa β R s) * c) ((0 - 2 * dβa β R s) * c) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (hb.hasDerivAt.const_mul 2)).mul_const c
  rw [h1.deriv]; ring

/-- **`⊖_a(h) = -(1 - β_a) r⁺ + β_a τr⁻ + (1 - 2β_a) c'` as a function**: its weak derivative
`∂_s` is `∂_s` of `ntSmGlAntiW` minus `2 β_a' c'`. -/
theorem ntSmHasWeakDeriv_antiGlue_s (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    HasWeakDeriv 1 0 (fun x =>
        valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n) (ntSmGlAntiW δ h0 hmono hβ R ϑ jx jy n k v) x +
          (1 - 2 * βa β R x.1) * ntWC δ h0 hmono R ϑ jx jy n k v)
      (fun x => valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)
          (dHL δ h0 hmono n 0 (ntSmGlAntiW δ h0 hmono hβ R ϑ jx jy n k v)) x -
        2 * (ntWC δ h0 hmono R ϑ jx jy n k v * dβa β R x.1)) := by
  have hc := ntSmSmPer_fn_s (ntSmContDiff_antiCst hβ (R := R)
    (ntWC δ h0 hmono R ϑ jx jy n k v))
  refine ((ntSmHasWeakDeriv_dHL_s δ h0 hmono n _).add' hc.hasWeakDeriv_s
    (locL_of_memLp (Lp.memLp _)) hc.locL (locL_of_memLp (Lp.memLp _)) hc.ds.locL).congr_fun
      fun x => ?_
  simp only [NTSmDs_fn_s (ntSmContDiff_antiCst hβ R _), ntSmDeriv_antiCst hβ R]
  ring

/-- The same for `∂_t`: the part `(1 - 2β_a) c'` depends on `s` alone. -/
theorem ntSmHasWeakDeriv_antiGlue_t (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    HasWeakDeriv 0 1 (fun x =>
        valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n) (ntSmGlAntiW δ h0 hmono hβ R ϑ jx jy n k v) x +
          (1 - 2 * βa β R x.1) * ntWC δ h0 hmono R ϑ jx jy n k v)
      (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)
          (dHL δ h0 hmono n 1 (ntSmGlAntiW δ h0 hmono hβ R ϑ jx jy n k v))) := by
  have hc := ntSmSmPer_fn_s (ntSmContDiff_antiCst hβ (R := R)
    (ntWC δ h0 hmono R ϑ jx jy n k v))
  refine ((ntSmHasWeakDeriv_dHL_t δ h0 hmono n _).add' hc.hasWeakDeriv_t
    (locL_of_memLp (Lp.memLp _)) hc.locL (locL_of_memLp (Lp.memLp _)) hc.dt.locL).congr_fun
      fun x => ?_
  rw [NTSmDt_fn_s (ntSmContDiff_antiCst hβ R _), add_zero]

/-- `ntSmGlDbarAnti` is `∂_s ⊖_a(h)_k + ∑_l (J₀)_{kl} ∂_t ⊖_a(h)_l`, with the weak derivatives of
`ntSmHasWeakDeriv_antiGlue_s`, `ntSmHasWeakDeriv_antiGlue_t`. -/
theorem ntSmVal_glDbarAnti (J₀ : E →L[ℝ] E) (k : Fin (Module.finrank ℝ E))
    (v : (blocks A δ h0 hmono) n) :
    (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n) (ntSmGlDbarAnti δ h0 hmono hβ R ϑ jx jy n J₀ k v) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
        (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)
            (dHL δ h0 hmono n 0 (ntSmGlAntiW δ h0 hmono hβ R ϑ jx jy n k v)) x -
          2 * (ntWC δ h0 hmono R ϑ jx jy n k v * dβa β R x.1)) +
        ∑ l, Jm J₀ k l * valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n)
          (dHL δ h0 hmono n 1 (ntSmGlAntiW δ h0 hmono hβ R ϑ jx jy n l v)) x := by
  set T := toH (2 + n) (Neck.δ_nonneg δ h0 hmono n)
    (Neck.isTest_kq (R := R) (F := fun _ => (1 : ℝ)) hβ contDiff_const)
  have e : ntSmGlDbarAnti δ h0 hmono hβ R ϑ jx jy n J₀ k v =
      (dHL δ h0 hmono n 0 (ntSmGlAntiW δ h0 hmono hβ R ϑ jx jy n k v) +
        ∑ l, Jm J₀ k l • dHL δ h0 hmono n 1 (ntSmGlAntiW δ h0 hmono hβ R ϑ jx jy n l v)) -
      (2 : ℝ) • (ntWC δ h0 hmono R ϑ jx jy n k v • T) := by
    simp only [ntSmGlDbarAnti, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ntSmGlDbar_apply, T]
  rw [e]
  filter_upwards [val_sub_ae (k := 2 + n) _ _, val_add_ae (k := 2 + n) _ _,
    coeFn_sumH (k := 2 + n) Finset.univ fun l => Jm J₀ k l •
      dHL δ h0 hmono n 1 (ntSmGlAntiW δ h0 hmono hβ R ϑ jx jy n l v),
    ae_all_iff.2 fun l => val_smul_ae (k := 2 + n) (hd := Neck.δ_nonneg δ h0 hmono n) (Jm J₀ k l)
      (dHL δ h0 hmono n 1 (ntSmGlAntiW δ h0 hmono hβ R ϑ jx jy n l v)),
    val_smul_ae (k := 2 + n) (hd := Neck.δ_nonneg δ h0 hmono n) (2 : ℝ)
      (ntWC δ h0 hmono R ϑ jx jy n k v • T),
    val_smul_ae (k := 2 + n) (hd := Neck.δ_nonneg δ h0 hmono n)
      (ntWC δ h0 hmono R ϑ jx jy n k v) T,
    Neck.val_toH (m := 2 + n) (hδ := Neck.δ_nonneg δ h0 hmono n)
      (Neck.isTest_kq (R := R) (F := fun _ => (1 : ℝ)) hβ contDiff_const)] with
    x h1 h2 h3 h4 h5 h6 h7
  refine h1.trans ?_
  rw [h2, h3, Finset.sum_congr rfl fun l _ => h4 l, h5, smul_eq_mul, h6, smul_eq_mul]
  rw [show (H.val T : ℝ × ℝ → ℝ) x = kq β R (fun _ => 1) x.1 from h7, Neck.kq_one_eq]
  change _ = (H.val (dHL δ h0 hmono n 0 (ntSmGlAntiW δ h0 hmono hβ R ϑ jx jy n k v)) x - _) +
    ∑ l, Jm J₀ k l * H.val (dHL δ h0 hmono n 1 (ntSmGlAntiW δ h0 hmono hβ R ϑ jx jy n l v)) x
  simp only [smul_eq_mul]
  ring

end Weak

section NodeFar

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)} (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (R ϑ : ℝ) (jx jy : Fin A.nn) (n : ℕ)
  (J₀ : E →L[ℝ] E)

lemma ntSmDHL_reflH_neg (d : Fin 2) (c θ : ℝ) (u : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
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
lemma ntSmShH_neckDbarNL (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    shH (-A.s0 jx) 0 (neckDbarNL δ h0 hmono J₀ n (jx, k) v) =
      (1 / 2 : ℝ) • ntSmGlDbar δ h0 hmono n J₀ (ntWP δ h0 hmono jx n) k v := by
  have hs : ∀ u : H (2 + n) (Neck.δ_nonneg δ h0 hmono n), shH (-A.s0 jx) 0 (shH (A.s0 jx) 0 u) = u :=
    fun u => by have := Neck.shH_shH (A.s0 jx) 0 u; rwa [neg_zero] at this
  simp only [neckDbarNL, ntSmGlDbar_apply, smul_apply, add_apply, sum_apply,
    ContinuousLinearMap.comp_apply, map_smul, map_add, map_sum, hs]
  rfl

/-- `½ ∂̄₀(τr⁻)`, `τr⁻ = r_y(R - s, ϑ - t)`, from the neck row at `jy`. -/
lemma ntSmReflH_neckDbarNL (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    -reflH (R + A.s0 jy) ϑ (neckDbarNL δ h0 hmono J₀ n (jy, k) v) =
      (1 / 2 : ℝ) • ntSmGlDbar δ h0 hmono n J₀ (ntWN δ h0 hmono R ϑ jy n) k v := by
  have hs : ∀ u : H (2 + n) (Neck.δ_nonneg δ h0 hmono n),
      reflH (R + A.s0 jy) ϑ (shH (A.s0 jy) 0 u) = reflH R ϑ u :=
    fun u => by rw [Neck.reflH_comp_shH, add_sub_cancel_right, sub_zero]
  simp only [neckDbarNL, ntSmGlDbar_apply, ntWN, smul_apply, add_apply, sum_apply,
    ContinuousLinearMap.comp_apply, map_smul, map_add, map_sum, hs, ntSmDHL_reflH_neg, smul_neg,
    Finset.sum_neg_distrib]
  rw [← neg_add, smul_neg]

end NodeFar

section NodeFarP

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono) (R ϑ : ℝ)


/-- **`D = ½ ∂̄₀` on the node pair, `+` side**: `ξ⁺ = ½ (∂_s + J₀ ∂_t) r⁺` on `s > 1`, for
`ξ = D h`, `J₀ = J(q)` (memoir coordinate `s` on `ℝ⁺ × S¹`). -/
theorem ntSmGlP_crScN_far (h : (sectionSc A δ h0 hmono P.hdS) 0)
    (k : Fin (Module.finrank ℝ E)) :
    Van (Ioi 1) (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (ntGP δ h0 hmono P.jx 0 k (ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0 h).1 -
        (1 / 2 : ℝ) • ntSmGlDbar δ h0 hmono 0 (J.J q) (ntWP δ h0 hmono P.jx 0) k h.1)) := by
  have e : ntGP δ h0 hmono P.jx 0 k (ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0 h).1 -
      (1 / 2 : ℝ) • ntSmGlDbar δ h0 hmono 0 (J.J q) (ntWP δ h0 hmono P.jx 0) k h.1 =
      shH (-A.s0 P.jx) 0 (neckRowNL P.G δ h0 hmono 0 (J.J q) (P.jx, k) h.1 -
        neckDbarNL δ h0 hmono (J.J q) 0 (P.jx, k) h.1) := by
    rw [map_sub, ntSmShH_neckDbarNL]; rfl
  rw [e]
  exact van_shH (neckRowNL_far P.G δ h0 hmono (J.J q) 0 (P.jx, k) h.2) _ 0 fun s hs => by
    simp only [mem_Ioi] at hs ⊢; linarith

/-- **`D = ½ ∂̄₀` on the node pair, `-` side**: `τξ⁻ = ½ (∂_s + J₀ ∂_t)(τr⁻)` on `s < R - 1`. -/
theorem ntSmGlN_crScN_far (h : (sectionSc A δ h0 hmono P.hdS) 0)
    (k : Fin (Module.finrank ℝ E)) :
    Van (Iio (R - 1)) (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (ntGN δ h0 hmono R ϑ P.jy 0 k (ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0 h).1 -
        (1 / 2 : ℝ) • ntSmGlDbar δ h0 hmono 0 (J.J q) (ntWN δ h0 hmono R ϑ P.jy 0) k h.1)) := by
  have e : ntGN δ h0 hmono R ϑ P.jy 0 k (ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0 h).1 -
      (1 / 2 : ℝ) • ntSmGlDbar δ h0 hmono 0 (J.J q) (ntWN δ h0 hmono R ϑ P.jy 0) k h.1 =
      -reflH (R + A.s0 P.jy) ϑ (neckRowNL P.G δ h0 hmono 0 (J.J q) (P.jy, k) h.1 -
        neckDbarNL δ h0 hmono (J.J q) 0 (P.jy, k) h.1) := by
    have e1 : ntGN δ h0 hmono R ϑ P.jy 0 k (ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0 h).1 =
        -reflH (R + A.s0 P.jy) ϑ (neckRowNL P.G δ h0 hmono 0 (J.J q) (P.jy, k) h.1) := rfl
    rw [e1, ← ntSmReflH_neckDbarNL, map_sub]
    abel
  rw [e, map_neg]
  exact Neck.van_neg (van_reflH (neckRowNL_far P.G δ h0 hmono (J.J q) 0 (P.jy, k) h.2) _ _
    fun s hs => by simp only [mem_Iio] at hs; simp only [mem_Ioi]; linarith)

end NodeFarP

section Printed

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)
  {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < ntSmA0 P)

include P

/-- **Memoir (4.18), first equation** (p. 116; at `(a, 0)`, `u ≡ q`, so `Γ = id` and
`δ(a, 0) = id`): for `ξ = ntSmFilledOp a h`,
`⊕̂_a(ξ) = ½ (∂_s + J₀ ∂_t) ⊕_a(h)`, `J₀ = J(q)`,
almost everywhere on `(1, R - 1) × S¹ ⊂ Z_a`, in every coordinate `k`.  Here `⊕_a(h) = c +
β_a r⁺ + (1 - β_a) τr⁻` and `∂̄₀ c = 0`, so the right side is `½ ntSmGlDbar` of `ntSmGlGlueW`
(`ntSmHasWeakDeriv_glue_s`, `ntSmHasWeakDeriv_glue_t`).  On `s > 1` the neck blocks are the memoir's
`h^±` (the neck cut-off is `1` there); the interval contains the gluing region
`|s - R/2| ≤ 2` (`glA0_spec`).

Readings (as in `GWMemoir.GlueFilled`): the glued equation carries `½`, as printed on pp. 103
and 117, "`½[∂_s(v_a + h_a) + …]`", while the anti-glued one is `∂̄₀ = ∂_s + J(0)∂_t` without
`½`; we take both as printed.  On p. 117 "`h_a = ⊕̂_a(h⁺, h⁻)`" is read as `⊕_a(h⁺, h⁻)`: `h`
carries a constant, and `⊕̂_a` is defined on `F`, which has none. -/
theorem ntSmMemoir_equation_4_18_glue (h : (sectionSc A δ h0 hmono P.hdS) 0)
    (k : Fin (Module.finrank ℝ E)) :
    Van (Ioo 1 (glLength a - 1)) (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (ntHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy) 0 k
          (ntSmFilledOp J δ h0 hmono P ha ha0 0 h).1 -
        (1 / 2 : ℝ) • ntSmGlDbar δ h0 hmono 0 (J.J q) (ntSmGlGlueW δ h0 hmono isCutoff_stdCutoff
          (glLength a) (glTwist a) (P.jx) (P.jy) 0) k h.1)) := by
  set Y := (ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0 h).1
  have e : ntHat δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy) 0 k
          (ntSmFilledOp J δ h0 hmono P ha ha0 0 h).1 -
        (1 / 2 : ℝ) • ntSmGlDbar δ h0 hmono 0 (J.J q) (ntSmGlGlueW δ h0 hmono isCutoff_stdCutoff
          (glLength a) (glTwist a) (P.jx) (P.jy) 0) k h.1 =
      mulHL _ (Neck.m1 isCutoff_stdCutoff (glLength a) (2 + 0))
          (ntGP δ h0 hmono (P.jx) 0 k Y -
            (1 / 2 : ℝ) • ntSmGlDbar δ h0 hmono 0 (J.J q) (ntWP δ h0 hmono (P.jx) 0) k h.1) +
        mulHL _ (Neck.m2 isCutoff_stdCutoff (glLength a) (2 + 0))
          (ntGN δ h0 hmono (glLength a) (glTwist a) (P.jy) 0 k Y -
            (1 / 2 : ℝ) • ntSmGlDbar δ h0 hmono 0 (J.J q)
              (ntWN δ h0 hmono (glLength a) (glTwist a) (P.jy) 0) k h.1) := by
    rw [ntSmFilledOp_glue, ntSmGlDbar_glue]
    change mulHL _ (Neck.m1 isCutoff_stdCutoff (glLength a) (2 + 0))
        (ntGP δ h0 hmono (P.jx) 0 k Y) +
      mulHL _ (Neck.m2 isCutoff_stdCutoff (glLength a) (2 + 0))
        (ntGN δ h0 hmono (glLength a) (glTwist a) (P.jy) 0 k Y) + _ - _ = _
    simp only [map_sub, map_smul, smul_add]
    abel
  rw [e, map_add]
  refine Neck.van_add (van_mulHL (ntSmGlP_crScN_far J δ h0 hmono P h k) _
    fun s hs hs' => absurd hs.1 hs') (van_mulHL
      (ntSmGlN_crScN_far J δ h0 hmono P (glLength a) (glTwist a) h k) _
      fun s hs hs' => absurd hs.2 hs')

/-- **Memoir (4.18), second equation** (p. 116): for `ξ = ntSmFilledOp a h`,
`⊖̂_a(ξ) = (∂_s + J₀ ∂_t) ⊖_a(h)`, `J₀ = J(q)`, almost everywhere on `(1, R - 1) × S¹`, in every
coordinate `k`.  Here `⊖_a(h) = -(1 - β_a) r⁺ + β_a τr⁻ + (1 - 2β_a) c'` and
`∂̄₀ ⊖_a(h) = ntSmGlDbarAnti` (`ntSmHasWeakDeriv_antiGlue_s`, `ntSmHasWeakDeriv_antiGlue_t`).  The operator
`∂̄₀ = ∂_s + J(0)∂_t` carries no `½`, as printed on p. 117; with `D = ½ ∂̄₀` on the necks this is
the factor `2` of `ntSmHatScale a` (the reading recorded at `ntSmMemoir_equation_4_18_glue`). -/
theorem ntSmMemoir_equation_4_18_antiGlue (h : (sectionSc A δ h0 hmono P.hdS) 0)
    (k : Fin (Module.finrank ℝ E)) :
    Van (Ioo 1 (glLength a - 1)) (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (ntAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy) 0 k
          (ntSmFilledOp J δ h0 hmono P ha ha0 0 h).1 -
        ntSmGlDbarAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy)
          0 (J.J q) k h.1)) := by
  set Y := (ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0 h).1
  have e : ntAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy) 0 k
          (ntSmFilledOp J δ h0 hmono P ha ha0 0 h).1 -
        ntSmGlDbarAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy)
          0 (J.J q) k h.1 =
      (2 : ℝ) • (mulHL _ (Neck.m5 isCutoff_stdCutoff (glLength a) (2 + 0))
          (ntGP δ h0 hmono (P.jx) 0 k Y -
            (1 / 2 : ℝ) • ntSmGlDbar δ h0 hmono 0 (J.J q) (ntWP δ h0 hmono (P.jx) 0) k h.1) +
        mulHL _ (Neck.m1 isCutoff_stdCutoff (glLength a) (2 + 0))
          (ntGN δ h0 hmono (glLength a) (glTwist a) (P.jy) 0 k Y -
            (1 / 2 : ℝ) • ntSmGlDbar δ h0 hmono 0 (J.J q)
              (ntWN δ h0 hmono (glLength a) (glTwist a) (P.jy) 0) k h.1)) := by
    rw [ntSmFilledOp_antiGlue, ntSmGlDbarAnti_eq]
    change (2 : ℝ) • (mulHL _ (Neck.m5 isCutoff_stdCutoff (glLength a) (2 + 0))
        (ntGP δ h0 hmono (P.jx) 0 k Y) +
      mulHL _ (Neck.m1 isCutoff_stdCutoff (glLength a) (2 + 0))
        (ntGN δ h0 hmono (glLength a) (glTwist a) (P.jy) 0 k Y)) + _ - _ = _
    simp only [map_sub, map_smul]
    module
  rw [e, map_smul, map_add]
  refine Neck.van_smul _ (Neck.van_add (van_mulHL
    (ntSmGlP_crScN_far J δ h0 hmono P h k) _
    fun s hs hs' => absurd hs.1 hs') (van_mulHL
      (ntSmGlN_crScN_far J δ h0 hmono P (glLength a) (glTwist a) h k) _
      fun s hs hs' => absurd hs.2 hs'))

end Printed

section Anti

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (jx jy : Fin A.nn) (n : ℕ) (J₀ : E →L[ℝ] E)

/-- `H^{3+n,δ_n} → H^{(2+n)+1,δ_n}`, the identity. -/
abbrev ntSmGlKECast :
    H (3 + n) (Neck.δ_nonneg δ h0 hmono n) →L[ℝ] H (2 + n + 1) (Neck.δ_nonneg δ h0 hmono n) :=
  inclH _ _ (by omega) le_rfl

/-- **The anti-gluing translated by `R/2`**, as an element of `E^{2+n+1,δ_n}` of
Proposition 4.15: `(c', ⊖_a(h)(· + R/2) - (1 - 2β)c')`. -/
def ntSmGlKEAntiX (v : (blocks A δ h0 hmono) n) :
    HcSp (2 + n + 1) (Neck.δ_nonneg δ h0 hmono n) (Module.finrank ℝ E) :=
  (fun k => ntWC δ h0 hmono R ϑ jx jy n k v,
    fun k => ntSmGlKECast δ h0 hmono n (shH (-(R / 2)) 0 (ntSmGlAntiW δ h0 hmono hβ R ϑ jx jy n k v)))

lemma ntSmKq_one_shift (s : ℝ) :
    kq β R (fun _ => (1 : ℝ)) (s + R / 2) = deriv β s := by
  have e : βa β R = fun s => β (s - R / 2) := rfl
  simp only [kq, dβa, one_mul, e]
  rw [deriv_comp_sub_const]
  congr 1; ring

/-- `β_a'(· + R/2) = β'`. -/
lemma ntSmShH_toH_kq_one :
    shH (-(R / 2)) 0 (toH (2 + n) (Neck.δ_nonneg δ h0 hmono n)
        (Neck.isTest_kq (R := R) (F := fun _ => (1 : ℝ)) hβ contDiff_const)) =
      toH (2 + n) (Neck.δ_nonneg δ h0 hmono n) (isTest_dcut hβ) := by
  rw [Neck.shH_toH]
  refine toH_congr ?_ _ _
  funext x
  simp only [neg_neg, neg_zero]
  exact ntSmKq_one_shift (R := R) x.1

lemma ntSmShH_dHL (d : Fin 2) (c θ : ℝ) (u : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    shH c θ (dHL δ h0 hmono n d u) =
      (![dsH (2 + n) (Neck.δ_nonneg δ h0 hmono n), dtH (2 + n) (Neck.δ_nonneg δ h0 hmono n)] d)
        (ntSmGlKECast δ h0 hmono n (shH c θ u)) := by
  rw [Neck.inclH_shH]
  fin_cases d
  · exact (dsH_shH c θ _).symm
  · exact (dtH_shH c θ _).symm

/-- **`∂̄₀` of the translated anti-gluing is the translate of `∂̄₀ ⊖_a(h)`.** -/
theorem ntSmGlKE_dbarCL_anti (v : (blocks A δ h0 hmono) n) :
    dbarCL (2 + n) (Neck.δ_nonneg δ h0 hmono n) (Jm J₀) hβ
        (ntSmGlKEAntiX δ h0 hmono hβ R ϑ jx jy n v) =
      fun k => shH (-(R / 2)) 0 (ntSmGlDbarAnti δ h0 hmono hβ R ϑ jx jy n J₀ k v) := by
  funext k
  rw [dbarCL_apply]
  simp only [ntSmGlDbarAnti, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ntSmGlDbar_apply, map_sub, map_add, map_sum, map_smul, ntSmShH_dHL]
  simp only [crOpW, ntSmGlKEAntiX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [mul_smul, ntSmShH_toH_kq_one δ h0 hmono hβ R n]

/-- **Memoir Proposition 4.15, p. 107, centred at `R/2`**: for `IsCxMat J₀` and
`0 < δ_n < 2π` there is `C` with
`‖(c', ⊖_a(h)(· + R/2) - (1 - 2β)c')‖ ≤ C ‖(∂̄₀ ⊖_a(h))(· + R/2)‖` on level `n`, for all
`R`, `ϑ` and `h`. -/
theorem ntSmGlKE_anti_centre (hJ : IsCxMat (Jm J₀)) (hn : 0 < δ n) (hn' : δ n < 2 * Real.pi) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R ϑ : ℝ) (jx jy : Fin A.nn) (v : (blocks A δ h0 hmono) n),
      ‖ntSmGlKEAntiX δ h0 hmono hβ R ϑ jx jy n v‖ ≤
        C * ‖fun k => shH (-(R / 2)) 0 (ntSmGlDbarAnti δ h0 hmono hβ R ϑ jx jy n J₀ k v)‖ := by
  obtain ⟨-, C, hC, hest⟩ :=
    cyl_dbar_iso_C (hδ := Neck.δ_nonneg δ h0 hmono n) (n := Module.finrank ℝ E) hJ hβ hn hn' (2 + n)
  refine ⟨C, hC, fun R ϑ jx jy v => ?_⟩
  have h := (hest (ntSmGlKEAntiX δ h0 hmono hβ R ϑ jx jy n v)).1
  rwa [ntSmGlKE_dbarCL_anti] at h

end Anti

section AntiFilled

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)
  {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < ntSmA0 P)

include P

/-- **Memoir (4.18), second equation, on the whole cylinder** (p. 116): for `R = φ(|a|) ≥ 4`,
`⊖̂_a(ntSmFilledOp a h) = ∂̄₀ ⊖_a(h)` on all of `ℝ × S¹`, in every coordinate `k`. -/
theorem ntSmGlKE_antiGlue_univ (hR : 4 ≤ glLength a) (h : (sectionSc A δ h0 hmono P.hdS) 0)
    (k : Fin (Module.finrank ℝ E)) :
    ntAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy) 0 k
        (ntSmFilledOp J δ h0 hmono P ha ha0 0 h).1 =
      ntSmGlDbarAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy)
        0 (J.J q) k h.1 := by
  set Y := (ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF 0 h).1
  have e : ntAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy) 0 k
          (ntSmFilledOp J δ h0 hmono P ha ha0 0 h).1 -
        ntSmGlDbarAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy)
          0 (J.J q) k h.1 =
      (2 : ℝ) • (mulHL _ (Neck.m5 isCutoff_stdCutoff (glLength a) (2 + 0))
          (ntGP δ h0 hmono (P.jx) 0 k Y -
            (1 / 2 : ℝ) • ntSmGlDbar δ h0 hmono 0 (J.J q) (ntWP δ h0 hmono (P.jx) 0) k h.1) +
        mulHL _ (Neck.m1 isCutoff_stdCutoff (glLength a) (2 + 0))
          (ntGN δ h0 hmono (glLength a) (glTwist a) (P.jy) 0 k Y -
            (1 / 2 : ℝ) • ntSmGlDbar δ h0 hmono 0 (J.J q)
              (ntWN δ h0 hmono (glLength a) (glTwist a) (P.jy) 0) k h.1)) := by
    rw [ntSmFilledOp_antiGlue, ntSmGlDbarAnti_eq]
    change (2 : ℝ) • (mulHL _ (Neck.m5 isCutoff_stdCutoff (glLength a) (2 + 0))
        (ntGP δ h0 hmono (P.jx) 0 k Y) +
      mulHL _ (Neck.m1 isCutoff_stdCutoff (glLength a) (2 + 0))
        (ntGN δ h0 hmono (glLength a) (glTwist a) (P.jy) 0 k Y)) + _ - _ = _
    simp only [map_sub, map_smul]
    module
  have hv : Neck.Van univ (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (ntAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy) 0 k
          (ntSmFilledOp J δ h0 hmono P ha ha0 0 h).1 -
        ntSmGlDbarAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy)
          0 (J.J q) k h.1)) := by
    rw [e, map_smul, map_add]
    refine Neck.van_smul _ (Neck.van_add (Neck.van_mulHL
      (ntSmGlP_crScN_far J δ h0 hmono P h k) _
      fun s _ hs' => ?_) (Neck.van_mulHL
        (ntSmGlN_crScN_far J δ h0 hmono P (glLength a) (glTwist a) h k) _
        fun s _ hs' => ?_))
    · simp only [mem_Ioi, not_lt] at hs'
      rw [Neck.βa_one isCutoff_stdCutoff (by linarith), sub_self]
    · simp only [mem_Iio, not_lt] at hs'
      exact Neck.βa_zero isCutoff_stdCutoff (by linarith)
  refine sub_eq_zero.1 (valCLM_injective ?_)
  rw [map_zero]
  apply Lp.ext
  filter_upwards [hv, Lp.coeFn_zero ℝ 2 cyl] with x hx hz
  rw [hx (mem_univ _), hz]; rfl

/-- **Memoir Proposition 4.15 with (4.18), p. 107 and p. 116, on level `0`**: for `R = φ(|a|) ≥ 4`
the translated anti-gluing `(c', ⊖_a(h)(· + R/2) - (1 - 2β)c')` is bounded by the translate of
`⊖̂_a(ntSmFilledOp a h)`, with a constant independent of `a`. -/
theorem ntSmGlKE_anti_filled : ∃ C : ℝ, 0 < C ∧ ∀ (a : ℂ) (ha : a ≠ 0) (ha0 : ‖a‖ < ntSmA0 P),
    4 ≤ glLength a → ∀ h : (sectionSc A δ h0 hmono P.hdS) 0,
      ‖ntSmGlKEAntiX δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy) 0
          h.1‖ ≤
        C * ‖fun k => shH (-(glLength a / 2)) 0 (ntAnti δ h0 hmono isCutoff_stdCutoff (glLength a)
          (glTwist a) (P.jx) (P.jy) 0 k
            (ntSmFilledOp J δ h0 hmono P ha ha0 0 h).1)‖ := by
  have hJ : IsCxMat (Jm (J.J q)) := by
    have := isCxMat_Jc (J.sq q) (b := 1) (by norm_num)
    simp only [one_mul] at this
    exact this
  obtain ⟨C, hC, hest⟩ :=
    ntSmGlKE_anti_centre (A := A) δ h0 hmono isCutoff_stdCutoff 0 (J.J q) hJ P.hδ0 (P.hδ 0)
  refine ⟨C, hC, fun a ha ha0 hR h => ?_⟩
  have e : (fun k => shH (-(glLength a / 2)) 0 (ntAnti δ h0 hmono isCutoff_stdCutoff (glLength a)
        (glTwist a) (P.jx) (P.jy) 0 k
          (ntSmFilledOp J δ h0 hmono P ha ha0 0 h).1)) =
      fun k => shH (-(glLength a / 2)) 0 (ntSmGlDbarAnti δ h0 hmono isCutoff_stdCutoff (glLength a)
        (glTwist a) (P.jx) (P.jy) 0 (J.J q) k h.1) := by
    funext k
    rw [ntSmGlKE_antiGlue_univ J δ h0 hmono P ha ha0 hR h k]
  rw [e]
  exact hest _ _ _ _ _

end AntiFilled

section AntiForm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (jx jy : Fin A.nn) (n : ℕ)

/-- `τξ⁻ = τ(-G_{jy}(s₀ - s, -t))`: the factor depending on `R` is the translation `τ`. -/
lemma ntSmGlN_eq_shH (R ϑ : ℝ) (k : Fin (Module.finrank ℝ E)) (Y : (fibreBlocks A δ h0 hmono) n) :
    ntGN δ h0 hmono R ϑ jy n k Y =
      shH R ϑ (-reflH (A.s0 jy) 0 (ntFibNeck δ h0 hmono n (jy, k) Y)) := by
  rw [map_neg, Neck.shH_comp_reflH, zero_add, add_comm (A.s0 _) R]; rfl

/-- **The anti-gluing of a form, centred at `R/2`** (Memoir Proposition 4.14, p. 108): there is
`C` with `‖⊖̂_a(Y)(· + R/2)‖_{2+n,δ_n} ≤ C e^{-δ_n R/2} ‖Y‖` for all `R ≥ 2`, `ϑ`, `k` and
`Y` on level `n`. -/
theorem ntSmGlKE_glAnti_shift : ∃ C, 0 ≤ C ∧ ∀ R, 2 ≤ R → ∀ ϑ (k : Fin (Module.finrank ℝ E))
    (Y : (fibreBlocks A δ h0 hmono) n),
      ‖shH (-(R / 2)) 0 (ntAnti δ h0 hmono hβ R ϑ jx jy n k Y)‖ ≤
        C * Real.exp (-(δ n * R / 2)) * ‖Y‖ := by
  obtain ⟨K, hK, hb⟩ := Neck.norm_antiShift_le (k := 2 + n) (hd := Neck.δ_nonneg δ h0 hmono n) hβ
    (Neck.δ_nonneg δ h0 hmono n)
  set P0 := fun k : Fin (Module.finrank ℝ E) => ntGP δ h0 hmono jx n k
  set N0 := fun k : Fin (Module.finrank ℝ E) =>
    -((reflH (A.s0 jy) 0).comp (ntFibNeck δ h0 hmono n (jy, k)))
  set M := ∑ k, (‖P0 k‖ + ‖N0 k‖)
  have hM : ∀ k, ‖P0 k‖ + ‖N0 k‖ ≤ M := fun k =>
    Finset.single_le_sum (f := fun k => ‖P0 k‖ + ‖N0 k‖) (fun _ _ => by positivity)
      (Finset.mem_univ k)
  refine ⟨K * M, mul_nonneg hK (Finset.sum_nonneg fun _ _ => by positivity),
    fun R hR ϑ k Y => ?_⟩
  have e : ntAnti δ h0 hmono hβ R ϑ jx jy n k Y =
      mulHL _ (Neck.m5 hβ R (2 + n)) (P0 k Y) +
        mulHL _ (Neck.m1 hβ R (2 + n)) (shH R ϑ (N0 k Y)) := by
    change mulHL _ (Neck.m5 hβ R (2 + n)) (ntGP δ h0 hmono jx n k Y) +
      mulHL _ (Neck.m1 hβ R (2 + n)) (ntGN δ h0 hmono R ϑ jy n k Y) = _
    rw [ntSmGlN_eq_shH]; rfl
  rw [e]
  refine (hb R hR ϑ _ _).trans ?_
  have h1 : ‖P0 k Y‖ + ‖N0 k Y‖ ≤ M * ‖Y‖ := by
    have := (P0 k).le_opNorm Y
    have := (N0 k).le_opNorm Y
    have := hM k
    nlinarith [norm_nonneg Y]
  have hE := (Real.exp_pos (-(δ n * R / 2))).le
  calc K * Real.exp (-(δ n * R / 2)) * (‖P0 k Y‖ + ‖N0 k Y‖)
      ≤ K * Real.exp (-(δ n * R / 2)) * (M * ‖Y‖) := by gcongr
    _ = K * M * Real.exp (-(δ n * R / 2)) * ‖Y‖ := by ring

end AntiForm

section Transfer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {mX : ℕ} {Xs : NodalSurface mX} {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {R ϑ : ℝ} {jx jy : Fin A.nn} {n : ℕ} {J₀ : E →L[ℝ] E}

lemma ntSmValEq_dHL0 (d : Fin 2) : ValEq (dHL δ h0 hmono n d) (dHL δ h0 hmono 0 d) :=
  fun w w' h => (val_dHL δ h0 hmono n d w w' h).trans (val_dHL δ h0 hmono 0 d w' w' rfl).symm

lemma ntSmValEqF_glAnti (k : Fin (Module.finrank ℝ E)) :
    ValEqF n (ntAnti δ h0 hmono hβ R ϑ jx jy n k) (ntAnti δ h0 hmono hβ R ϑ jx jy 0 k) :=
  ((valEq_mulHL _ _).compF ((valEq_shH _ _).compF (ntSmValEqF_glFibNeck _))).add
    ((valEq_mulHL _ _).compF (ntSmValEqF_neg ((valEq_reflH _ _).compF (ntSmValEqF_glFibNeck _))))

lemma ntSmValEqB_glAntiW (k : Fin (Module.finrank ℝ E)) :
    ValEqB n (ntSmGlAntiW δ h0 hmono hβ R ϑ jx jy n k) (ntSmGlAntiW δ h0 hmono hβ R ϑ jx jy 0 k) :=
  ((valEq_mulHL _ _).compB (ntSmValEqB_glWP k)).add ((valEq_mulHL _ _).compB (ntSmValEqB_glWN k))

lemma ntSmValEqB_glDbarAnti (k : Fin (Module.finrank ℝ E)) :
    ValEqB n (ntSmGlDbarAnti δ h0 hmono hβ R ϑ jx jy n J₀ k)
      (ntSmGlDbarAnti δ h0 hmono hβ R ϑ jx jy 0 J₀ k) :=
  (((ntSmValEq_dHL0 0).compB (ntSmValEqB_glAntiW k)).add
    (ValEqB.sum _ fun l => ((ntSmValEq_dHL0 1).compB (ntSmValEqB_glAntiW l)).smul _)).sub
    ((valEqB_smulRight (ntSmGlC_toBase k) (val_toH_eq _)).smul _)

end Transfer

section Level

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {mX : ℕ} {Xs : NodalSurface mX}
  {q : Q} {A : SectionAtlas (E := E) Xs (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (P : NTSmNode J A δ h0 hmono)

include P

local notation "SE" => sectionSc A δ h0 hmono P.hdS
local notation "SF" => fibreSc J A δ h0 hmono P.hdF
local notation "DD" => ntCrSc J P.hX P.hsm P.G δ h0 hmono P.hdS P.hdF

/-- **Memoir (4.18), second equation, on every level** (p. 116): for `R = φ(|a|) ≥ 4` and `x`
on level `m`, `2 ⊖̂_a((D + K_a) x) = ∂̄₀ ⊖_a(x)` on the whole cylinder. -/
theorem ntSmGlKE_antiGlue_lvl {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < ntSmA0 P) (hR : 4 ≤ glLength a)
    (m : ℕ) (x : SE m) (k : Fin (Module.finrank ℝ E)) :
    (2 : ℝ) • ntAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx)
        (P.jy) m k ((DD + (ntSmGlueK J δ h0 hmono P ha ha0).toScOperator) m x).1 =
      ntSmGlDbarAnti δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy)
        m (J.J q) k x.1 := by
  set Pq := DD + (ntSmGlueK J δ h0 hmono P ha ha0).toScOperator
  set x0 := (SE).toBase m x
  have hx0 : x0.1 = (blocks A δ h0 hmono).toBase m x.1 :=
    ScBanach.ofSubspaceScale_coe_toBase _ (isClosed_sectionSpace A δ h0 hmono) _ _
  have hP0 : (fibreBlocks A δ h0 hmono).toBase m (Pq m x).1 = (Pq 0 x0).1 := by
    rw [← ScBanach.ofSubspaceScale_coe_toBase _ (isClosed_fibreSpace J A δ h0 hmono) m (Pq m x)]
    exact congrArg Subtype.val (ScOperator.toBase_comm Pq m x)
  have hF : (ntSmFilledOp J δ h0 hmono P ha ha0 0 x0).1 =
      (Pq 0 x0).1 + (1 : ℝ) • ntThL δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a)
        (P.jx) (P.jy) 0 (Pq 0 x0).1 := ntSmFilledOp_val J δ h0 hmono P ha ha0 x0
  have h00 := ntSmGlKE_antiGlue_univ J δ h0 hmono P ha ha0 hR x0 k
  rw [hF, one_smul, ntSmGlAnti_add_theta (P.hxy)] at h00
  apply valCLM_injective
  rw [map_smul, ntSmValEqF_glAnti k (Pq m x).1, hP0, ntSmValEqB_glDbarAnti k x.1, ← hx0, ← map_smul, h00]

/-- **The anti-glued part is `O(e^{-δ_m R/2})`** (Memoir Propositions 4.14, 4.15 and (4.18),
pp. 107–116): on level `m` there is `C`, independent of `a`, with
`‖(c', ⊖_a(x)(· + R/2) - (1 - 2β)c')‖ ≤ C e^{-δ_m R/2} ‖(D + K_a) x‖` for `R = φ(|a|) ≥ 4`. -/
theorem ntSmGlKE_anti_bound (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℂ) (ha : a ≠ 0) (ha0 : ‖a‖ < ntSmA0 P),
    4 ≤ glLength a → ∀ x : SE m,
      ‖ntSmGlKEAntiX δ h0 hmono isCutoff_stdCutoff (glLength a) (glTwist a) (P.jx) (P.jy) m
          x.1‖ ≤
        C * Real.exp (-(δ m * glLength a / 2)) *
          ‖(DD + (ntSmGlueK J δ h0 hmono P ha ha0).toScOperator) m x‖ := by
  have hJ : IsCxMat (Jm (J.J q)) := by
    have := isCxMat_Jc (J.sq q) (b := 1) (by norm_num)
    simp only [one_mul] at this
    exact this
  obtain ⟨C1, hC1, hest⟩ := ntSmGlKE_anti_centre (A := A) δ h0 hmono isCutoff_stdCutoff m (J.J q) hJ
    (lt_of_lt_of_le P.hδ0 (hmono.monotone (Nat.zero_le m))) (P.hδ m)
  obtain ⟨C2, hC2, hW⟩ := ntSmGlKE_glAnti_shift δ h0 hmono isCutoff_stdCutoff (P.jx) (P.jy) m
  refine ⟨C1 * (2 * C2), by positivity, fun a ha ha0 hR x => ?_⟩
  set Pq := DD + (ntSmGlueK J δ h0 hmono P ha ha0).toScOperator
  have h1 := hest (glLength a) (glTwist a) (P.jx) (P.jy) x.1
  have e : (fun k => shH (-(glLength a / 2)) 0 (ntSmGlDbarAnti δ h0 hmono isCutoff_stdCutoff
      (glLength a) (glTwist a) (P.jx) (P.jy) m (J.J q) k x.1)) =
      fun k => (2 : ℝ) • shH (-(glLength a / 2)) 0 (ntAnti δ h0 hmono isCutoff_stdCutoff
        (glLength a) (glTwist a) (P.jx) (P.jy) m k (Pq m x).1) := by
    funext k
    rw [← ntSmGlKE_antiGlue_lvl J δ h0 hmono P ha ha0 hR m x k, map_smul]
  rw [e] at h1
  have hE := (Real.exp_pos (-(δ m * glLength a / 2))).le
  have h2 : ‖fun k => (2 : ℝ) • shH (-(glLength a / 2)) 0 (ntAnti δ h0 hmono isCutoff_stdCutoff
      (glLength a) (glTwist a) (P.jx) (P.jy) m k (Pq m x).1)‖ ≤
        2 * C2 * Real.exp (-(δ m * glLength a / 2)) * ‖Pq m x‖ := by
    refine pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun k => ?_
    rw [norm_smul, Real.norm_two]
    have := hW (glLength a) (by linarith) (glTwist a) k (Pq m x).1
    have hn : ‖(Pq m x).1‖ = ‖Pq m x‖ := rfl
    rw [hn] at this
    nlinarith
  calc _ ≤ C1 * _ := h1
    _ ≤ C1 * (2 * C2 * Real.exp (-(δ m * glLength a / 2)) * ‖Pq m x‖) := by gcongr
    _ = C1 * (2 * C2) * Real.exp (-(δ m * glLength a / 2)) * ‖Pq m x‖ := by ring

end Level

end GWMemoir
