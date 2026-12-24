import GWMemoir.NeckNegSpaces

/-!
# Multiplication by bounded smooth functions on `H^{m,δ}(ℝ × S¹)`

Preparation for the operators `∂_s + J ∂_t + S(t)` of Fish–Hofer, *Polyfold and SFT Notes II*, Theorem G.4, on the
weighted spaces `H^{m,δ}(ℝ × S¹)` of `Polyfold.CylinderSobolev`.

* `IsCoef A`: `A : ℝ × ℝ → ℝ` is smooth, `1`-periodic in `t`, and all its derivatives are bounded.  Examples: smooth
  functions of `t` alone (`isCoef_of_t`), and functions of `s` with bounded derivatives (`isCoef_of_s`).
* **`mulF A : H^{m,δ} → H^{m,δ}`**, `u ↦ A u`, for every `m`; `dsH_mulF`: the product rule.
* **`H.exists_lift`**: `u ∈ H^{m+1,δ}` whose derivatives `∂_s u`, `∂_t u` lie in `H^{m+1,δ}` lies in `H^{m+2,δ}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg

noncomputable section

namespace SFT.Fredholm

/-! ### Coefficients -/

/-- Smooth, `1`-periodic in `t`, with bounded derivatives of all orders. -/
structure IsCoef (A : ℝ × ℝ → ℝ) : Prop where
  smPer : SmPer A
  bdd : ∀ a b, ∃ C, ∀ x, |pD a b A x| ≤ C

namespace IsCoef

variable {A B : ℝ × ℝ → ℝ}

theorem ds (h : IsCoef A) : IsCoef (Ds A) :=
  ⟨h.smPer.ds, fun a b => by rw [← pD_succ_s h.smPer.1]; exact h.bdd (a + 1) b⟩

theorem dt (h : IsCoef A) : IsCoef (Dt A) :=
  ⟨h.smPer.dt, fun a b => by rw [← pD_succ_t]; exact h.bdd a (b + 1)⟩

theorem bound (h : IsCoef A) : ∃ C, ∀ x, |A x| ≤ C := h.bdd 0 0

theorem add (h : IsCoef A) (k : IsCoef B) : IsCoef fun x => A x + B x :=
  ⟨⟨h.smPer.1.add k.smPer.1, fun s t => by simp only [h.smPer.2, k.smPer.2]⟩, fun a b => by
    obtain ⟨C, hC⟩ := h.bdd a b
    obtain ⟨C', hC'⟩ := k.bdd a b
    refine ⟨C + C', fun x => ?_⟩
    have : pD a b (fun x => A x + B x) x = pD a b A x + pD a b B x :=
      congrFun (pD_add_fun h.smPer.1 k.smPer.1 a b) x
    rw [this]
    exact (abs_add_le _ _).trans (add_le_add (hC x) (hC' x))⟩

theorem const (c : ℝ) : IsCoef fun _ => c := by
  refine ⟨⟨contDiff_const, fun _ _ => rfl⟩, fun a b => ⟨|c|, fun x => ?_⟩⟩
  have h1 : Dt (fun _ : ℝ × ℝ => c) = fun _ => 0 := by funext x; simp [Dt]
  rcases b with _ | b
  · rcases a with _ | a
    · simp [pD]
    · have h2 : Ds (fun _ : ℝ × ℝ => c) = fun _ => 0 := by funext x; simp [Ds]
      have h3 : pD (a + 1) 0 (fun _ : ℝ × ℝ => c) = fun _ => 0 := by
        change Ds^[a + 1] (fun _ => c) = _
        rw [Function.iterate_succ_apply, h2, iterate_zero_fun Ds Ds_zero_fun]
      rw [h3]; simp
  · have h3 : pD a (b + 1) (fun _ : ℝ × ℝ => c) = fun _ => 0 := by
      change Ds^[a] (Dt^[b + 1] (fun _ => c)) = _
      rw [Function.iterate_succ_apply, h1, iterate_zero_fun Dt Dt_zero_fun,
        iterate_zero_fun Ds Ds_zero_fun]
    rw [h3]; simp

end IsCoef

/-- `Dt^[b]` of a function of `t`. -/
theorem iterate_Dt_fun_t {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ b : ℕ, Dt^[b] (fun x : ℝ × ℝ => f x.2) = fun x => iteratedDeriv b f x.2
  | 0 => by funext x; simp
  | b + 1 => by
    rw [Function.iterate_succ_apply', iterate_Dt_fun_t hf b]
    funext x
    have hd : Differentiable ℝ (iteratedDeriv b f) :=
      (contDiff_iteratedDeriv hf b).differentiable (by simp)
    have h1 := (hd x.2).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
    change fderiv ℝ (fun y : ℝ × ℝ => iteratedDeriv b f y.2) x (0, 1) = _
    rw [show (fun y : ℝ × ℝ => iteratedDeriv b f y.2) = iteratedDeriv b f ∘ Prod.snd from rfl,
      h1.fderiv, iteratedDeriv_succ]
    simp

/-- A smooth periodic function of `t`. -/
theorem isCoef_of_t {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Periodic f 1) :
    IsCoef fun x : ℝ × ℝ => f x.2 := by
  refine ⟨⟨hf.comp contDiff_snd, fun s t => hp t⟩, fun a b => ?_⟩
  have hper : ∀ b, Periodic (iteratedDeriv b f) 1 := fun b => by
    induction b with
    | zero => rw [iteratedDeriv_zero]; exact hp
    | succ b ih =>
      intro t
      rw [iteratedDeriv_succ, ← deriv_comp_add_const, show (fun x => iteratedDeriv b f (x + 1)) =
        iteratedDeriv b f from funext ih]
  have hbd : ∀ b, ∃ C, ∀ t, |iteratedDeriv b f t| ≤ C := fun b => by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (contDiff_iteratedDeriv hf b).continuous.continuousOn
    refine ⟨C, fun t => ?_⟩
    obtain ⟨y, hy, hy'⟩ := (hper b).exists_mem_Ico₀ one_pos t
    rw [hy']
    exact hC y ⟨hy.1, hy.2.le⟩
  rcases a with _ | a
  · obtain ⟨C, hC⟩ := hbd b
    refine ⟨C, fun x => ?_⟩
    change |Dt^[b] _ x| ≤ C
    rw [iterate_Dt_fun_t hf]; exact hC _
  · refine ⟨0, fun x => ?_⟩
    have h1 : Ds (fun x : ℝ × ℝ => iteratedDeriv b f x.2) = fun _ => 0 := by
      funext x
      have hd : Differentiable ℝ (iteratedDeriv b f) :=
        (contDiff_iteratedDeriv hf b).differentiable (by simp)
      have h1 := (hd x.2).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
      change fderiv ℝ (iteratedDeriv b f ∘ Prod.snd) x (1, 0) = 0
      rw [h1.fderiv]; simp
    change |Ds^[a + 1] (Dt^[b] _) x| ≤ 0
    rw [iterate_Dt_fun_t hf, Function.iterate_succ_apply, h1, iterate_zero_fun Ds Ds_zero_fun]
    simp

/-- A function of `s` with bounded derivatives. -/
theorem isCoef_of_s {f : ℝ → ℝ} (hf : ∀ m, Mult m f) : IsCoef fun x : ℝ × ℝ => f x.1 := by
  have hs := (hf 0).smooth
  refine ⟨⟨hs.comp contDiff_fst, fun s t => rfl⟩, fun a b => ?_⟩
  rcases b with _ | b
  · obtain ⟨C, hC⟩ := (hf a).bdd
    refine ⟨C, fun x => ?_⟩
    change |Ds^[a] (fun x : ℝ × ℝ => f x.1) x| ≤ C
    rw [iterate_Ds_fun_s hs]; exact hC a le_rfl _
  · refine ⟨0, fun x => ?_⟩
    have h1 : Dt (fun x : ℝ × ℝ => f x.1) = fun _ => 0 := Dt_fun_s (hs.differentiable (by simp))
    change |Ds^[a] (Dt^[b + 1] _) x| ≤ 0
    rw [Function.iterate_succ_apply, h1, iterate_zero_fun Dt Dt_zero_fun,
      iterate_zero_fun Ds Ds_zero_fun]
    simp

/-! ### Weak derivatives of products -/

theorem Ds_mul' {A φ : ℝ × ℝ → ℝ} (hA : SmPer A) (hφ : IsTest φ) (x : ℝ × ℝ) :
    Ds (fun y => A y * φ y) x = Ds A x * φ x + A x * Ds φ x :=
  Ds_mul (hA.1.differentiable (by simp)) (hφ.smooth.differentiable (by simp)) x

theorem Dt_mul' {A φ : ℝ × ℝ → ℝ} (hA : SmPer A) (hφ : IsTest φ) (x : ℝ × ℝ) :
    Dt (fun y => A y * φ y) x = Dt A x * φ x + A x * Dt φ x :=
  Dt_mul (hA.1.differentiable (by simp)) (hφ.smooth.differentiable (by simp)) x

theorem LocL.mul_smPer {A u : ℝ × ℝ → ℝ} (hA : SmPer A) (hu : LocL u) : LocL fun x => A x * u x :=
  fun φ hφ => (hu _ (hφ.mul_smPer hA)).congr (ae_of_all _ fun x => by simp only; ring)

theorem hasWeakDeriv_mul_s {A u g : ℝ × ℝ → ℝ} (hA : SmPer A) (hu : LocL u) (hg : LocL g)
    (h : HasWeakDeriv 1 0 u g) :
    HasWeakDeriv 1 0 (fun x => A x * u x) (fun x => A x * g x + Ds A x * u x) := fun φ hφ => by
  have hAφ : IsTest fun x => A x * φ x := hφ.mul_smPer hA
  have hdφ : IsTest fun x => Ds A x * φ x := hφ.mul_smPer hA.ds
  have h1 := h _ hAφ
  simp only [pD, Function.iterate_one, Function.iterate_zero, id] at h1 ⊢
  have e : ∀ x, A x * u x * Ds φ x =
      u x * Ds (fun y => A y * φ y) x - u x * (Ds A x * φ x) := fun x => by
    rw [Ds_mul' hA hφ]; ring
  have e2 : ∀ x, (A x * g x + Ds A x * u x) * φ x =
      g x * (A x * φ x) + u x * (Ds A x * φ x) := fun x => by ring
  simp only [e, e2]
  rw [integral_sub (hu _ hAφ.ds) (hu _ hdφ), h1, integral_add (hg _ hAφ) (hu _ hdφ)]
  ring

theorem hasWeakDeriv_mul_t {A u g : ℝ × ℝ → ℝ} (hA : SmPer A) (hu : LocL u) (hg : LocL g)
    (h : HasWeakDeriv 0 1 u g) :
    HasWeakDeriv 0 1 (fun x => A x * u x) (fun x => A x * g x + Dt A x * u x) := fun φ hφ => by
  have hAφ : IsTest fun x => A x * φ x := hφ.mul_smPer hA
  have hdφ : IsTest fun x => Dt A x * φ x := hφ.mul_smPer hA.dt
  have h1 := h _ hAφ
  simp only [pD, Function.iterate_one, Function.iterate_zero, id] at h1 ⊢
  have e : ∀ x, A x * u x * Dt φ x =
      u x * Dt (fun y => A y * φ y) x - u x * (Dt A x * φ x) := fun x => by
    rw [Dt_mul' hA hφ]; ring
  have e2 : ∀ x, (A x * g x + Dt A x * u x) * φ x =
      g x * (A x * φ x) + u x * (Dt A x * φ x) := fun x => by ring
  simp only [e, e2]
  rw [integral_sub (hu _ hAφ.dt) (hu _ hdφ), h1, integral_add (hg _ hAφ) (hu _ hdφ)]
  ring

/-- Order `k + 1` from the function and its two first derivatives. -/
theorem memH_succ {δ : ℝ} {k : ℕ} {f gs gt : ℝ × ℝ → ℝ}
    (h0 : MemLp (fun x => wt δ x * f x) 2 cyl) (hs : HasWeakDeriv 1 0 f gs)
    (ht : HasWeakDeriv 0 1 f gt) (hs' : MemH k δ gs) (ht' : MemH k δ gt) : MemH (k + 1) δ f := by
  intro a b hab
  rcases a with _ | a
  · rcases b with _ | b
    · exact ⟨f, hasWeakDeriv_zero f, h0⟩
    · obtain ⟨g, hg, hgw⟩ := ht' 0 b (by omega)
      refine ⟨g, fun φ hφ => ?_, hgw⟩
      have h1 := ht (pD 0 b φ) (hφ.pD 0 b)
      have h2 := hg φ hφ
      have e : pD 0 1 (pD 0 b φ) = pD 0 (b + 1) φ := by
        simp only [pD, Function.iterate_zero, id, Function.iterate_succ_apply']
      rw [e, h2] at h1
      rw [h1]; ring
  · obtain ⟨g, hg, hgw⟩ := hs' a b (by omega)
    refine ⟨g, fun φ hφ => ?_, hgw⟩
    have h1 := hs (pD a b φ) (hφ.pD a b)
    have h2 := hg φ hφ
    have e : pD 1 0 (pD a b φ) = pD (a + 1) b φ := by
      simp only [pD, Function.iterate_zero, id, Function.iterate_succ_apply']
    rw [e, h2] at h1
    rw [h1]; ring

/-! ### The spaces `H^{m,δ}`: representatives -/

variable {m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

theorem hasWeakDeriv_dsH (u : H (m + 1) hδ) :
    HasWeakDeriv 1 0 (valCLM (m + 1) hδ u) (valCLM m hδ (dsH m hδ u)) :=
  (dv_spec (H.toSub u) (idxS m)).1.congr_ae (ae_eq_refl _) (coeFn_dsH u).symm

theorem hasWeakDeriv_dtH (u : H (m + 1) hδ) :
    HasWeakDeriv 0 1 (valCLM (m + 1) hδ u) (valCLM m hδ (dtH m hδ u)) :=
  (dv_spec (H.toSub u) (idxT m)).1.congr_ae (ae_eq_refl _) (coeFn_dtH u).symm

theorem memLp_wt_val (u : H m hδ) : MemLp (fun x => wt δ x * valCLM m hδ u x) 2 cyl := by
  refine (dv_spec (H.toSub u) (idx0 m)).2.ae_eq ?_
  filter_upwards [dv_idx0 (H.toSub u)] with x hx
  rw [hx]; rfl

theorem memH_val (u : H m hδ) : MemH m δ (valCLM m hδ u) := (H.toSub u).2

theorem memH_add {f g : ℝ × ℝ → ℝ} (hδ : 0 ≤ δ) (hf : MemH m δ f) (hg : MemH m δ g) (hf2 : MemLp f 2 cyl)
    (hg2 : MemLp g 2 cyl) : MemH m δ fun x => f x + g x := fun a b hab => by
  obtain ⟨f', h1, h2⟩ := hf a b hab
  obtain ⟨g', h3, h4⟩ := hg a b hab
  refine ⟨f' + g', h1.add h3 hf2 hg2 (memLp_of_weighted hδ h2) (memLp_of_weighted hδ h4), ?_⟩
  refine (h2.add h4).ae_eq (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply]; ring

/-- `A u ∈ H^{m,δ}`. -/
theorem memH_mul : ∀ (m : ℕ) {A : ℝ × ℝ → ℝ} (_ : IsCoef A) (u : H m hδ),
    MemH m δ fun x => A x * valCLM m hδ u x
  | 0, A, hA, u => fun a b hab => by
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    obtain ⟨C, hC⟩ := hA.bound
    refine ⟨_, hasWeakDeriv_zero _, ?_⟩
    refine (memLp_mul hA.smPer.1.continuous.aestronglyMeasurable hC (memLp_wt_val u)).ae_eq
      (ae_of_all _ fun x => ?_)
    simp only; ring
  | m + 1, A, hA, u => by
    obtain ⟨C, hC⟩ := hA.bound
    have hsm := hA.smPer.1.continuous.aestronglyMeasurable (μ := cyl)
    have h0 : MemLp (fun x => wt δ x * (A x * valCLM (m + 1) hδ u x)) 2 cyl :=
      (memLp_mul hsm hC (memLp_wt_val u)).ae_eq (ae_of_all _ fun x => by simp only; ring)
    have hL : ∀ f : Lp ℝ 2 cyl, LocL f := fun f => locL_of_memLp (Lp.memLp f)
    have hs := hasWeakDeriv_mul_s hA.smPer (hL _) (hL _) (hasWeakDeriv_dsH u)
    have ht := hasWeakDeriv_mul_t hA.smPer (hL _) (hL _) (hasWeakDeriv_dtH u)
    have key : ∀ {D : ℝ × ℝ → ℝ} (_ : IsCoef D) (v : H m hδ),
        MemH m δ fun x => A x * valCLM m hδ v x + D x * valCLM m hδ (lowH m hδ u) x := fun hD v => by
      obtain ⟨C', hC'⟩ := hD.bound
      exact memH_add hδ (memH_mul m hA v) (memH_mul m hD (lowH m hδ u))
        (memLp_mul hsm hC (Lp.memLp _))
        (memLp_mul hD.smPer.1.continuous.aestronglyMeasurable hC' (Lp.memLp _))
    exact memH_succ h0 hs ht (key hA.ds _) (key hA.dt _)

/-! ### The multiplication operator -/

/-- Multiplication by `A` on `L²(ℝ × S¹)`. -/
def mulLp (A : ℝ × ℝ → ℝ) (hA : IsCoef A) : Lp ℝ 2 cyl →L[ℝ] Lp ℝ 2 cyl :=
  CylinderSobolev.mulOp A hA.smPer.1.continuous.aestronglyMeasurable hA.bound.choose hA.bound.choose_spec

theorem coeFn_mulLp {A : ℝ × ℝ → ℝ} (hA : IsCoef A) (f : Lp ℝ 2 cyl) :
    mulLp A hA f =ᵐ[cyl] fun x => A x * f x := coeFn_mulOp _ _ _ _ f

variable (m hδ) in
/-- **`u ↦ A u` on `H^{m,δ}(ℝ × S¹)`.** -/
def mulF (A : ℝ × ℝ → ℝ) (hA : IsCoef A) : H m hδ →L[ℝ] H m hδ :=
  liftVal (mulLp A hA) fun u => by
    refine mem_Hsub.2 fun a b hab => ?_
    obtain ⟨g, h1, h2⟩ := memH_mul m hA u a b hab
    exact ⟨g, h1.congr_ae (coeFn_mulLp hA _).symm (ae_eq_refl _), h2⟩

theorem val_mulF' {A : ℝ × ℝ → ℝ} (hA : IsCoef A) (u : H m hδ) :
    valCLM m hδ (mulF m hδ A hA u) = mulLp A hA (valCLM m hδ u) := rfl

theorem val_mulF {A : ℝ × ℝ → ℝ} (hA : IsCoef A) (u : H m hδ) :
    valCLM m hδ (mulF m hδ A hA u) =ᵐ[cyl] fun x => A x * valCLM m hδ u x := coeFn_mulLp hA _

theorem mulF_toH {A : ℝ × ℝ → ℝ} (hA : IsCoef A) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    mulF m hδ A hA (toH m hδ hφ) = toH m hδ (hφ.mul_smPer hA.smPer) := by
  refine valCLM_injective (Lp.ext ?_)
  filter_upwards [val_mulF hA (toH m hδ hφ), Neck.val_toH (m := m) (hδ := hδ) hφ,
    Neck.val_toH (m := m) (hδ := hδ) (hφ.mul_smPer hA.smPer)] with x h1 h2 h3
  rw [h1, h2, h3]

theorem lowH_mulF {A : ℝ × ℝ → ℝ} (hA : IsCoef A) (u : H (m + 1) hδ) :
    lowH m hδ (mulF (m + 1) hδ A hA u) = mulF m hδ A hA (lowH m hδ u) := rfl

/-- Elements are equal if their functions agree. -/
theorem H.ext_ae {u v : H m hδ} (h : valCLM m hδ u =ᵐ[cyl] valCLM m hδ v) : u = v :=
  valCLM_injective (Lp.ext h)

/-- **The product rule** `∂_s (A u) = A ∂_s u + (∂_s A) u`. -/
theorem dsH_mulF {A : ℝ × ℝ → ℝ} (hA : IsCoef A) (u : H (m + 1) hδ) :
    dsH m hδ (mulF (m + 1) hδ A hA u) =
      mulF m hδ A hA (dsH m hδ u) + mulF m hδ (Ds A) hA.ds (lowH m hδ u) := by
  have hL : ∀ f : Lp ℝ 2 cyl, LocL f := fun f => locL_of_memLp (Lp.memLp f)
  have h1 := (hasWeakDeriv_mul_s hA.smPer (hL _) (hL _) (hasWeakDeriv_dsH u)).congr_ae
    (val_mulF hA u).symm (ae_eq_refl _)
  refine H.ext_ae ((hasWeakDeriv_dsH _).ae_eq (h1.congr_ae (ae_eq_refl _) ?_) (Lp.memLp _) (Lp.memLp _))
  rw [map_add]
  filter_upwards [Lp.coeFn_add (valCLM m hδ (mulF m hδ A hA (dsH m hδ u)))
    (valCLM m hδ (mulF m hδ (Ds A) hA.ds (lowH m hδ u))), val_mulF hA (dsH m hδ u),
    val_mulF hA.ds (lowH m hδ u)] with x h2 h3 h4
  rw [h2, Pi.add_apply, h3, h4]; rfl

/-- `∂_t (A u) = A ∂_t u + (∂_t A) u`. -/
theorem dtH_mulF {A : ℝ × ℝ → ℝ} (hA : IsCoef A) (u : H (m + 1) hδ) :
    dtH m hδ (mulF (m + 1) hδ A hA u) =
      mulF m hδ A hA (dtH m hδ u) + mulF m hδ (Dt A) hA.dt (lowH m hδ u) := by
  have hL : ∀ f : Lp ℝ 2 cyl, LocL f := fun f => locL_of_memLp (Lp.memLp f)
  have h1 := (hasWeakDeriv_mul_t hA.smPer (hL _) (hL _) (hasWeakDeriv_dtH u)).congr_ae
    (val_mulF hA u).symm (ae_eq_refl _)
  refine H.ext_ae ((hasWeakDeriv_dtH _).ae_eq (h1.congr_ae (ae_eq_refl _) ?_) (Lp.memLp _) (Lp.memLp _))
  rw [map_add]
  filter_upwards [Lp.coeFn_add (valCLM m hδ (mulF m hδ A hA (dtH m hδ u)))
    (valCLM m hδ (mulF m hδ (Dt A) hA.dt (lowH m hδ u))), val_mulF hA (dtH m hδ u),
    val_mulF hA.dt (lowH m hδ u)] with x h2 h3 h4
  rw [h2, Pi.add_apply, h3, h4]; rfl

/-- **One more derivative**: if `∂_s u` and `∂_t u` are of class `H^{m+1,δ}`, then `u` is of class
`H^{m+2,δ}`. -/
theorem H.exists_lift {u : H (m + 1) hδ} {a b : H (m + 1) hδ} (ha : lowH m hδ a = dsH m hδ u)
    (hb : lowH m hδ b = dtH m hδ u) : ∃ w : H (m + 2) hδ, lowH (m + 1) hδ w = u := by
  have h1 : HasWeakDeriv 1 0 (valCLM (m + 1) hδ u) (valCLM (m + 1) hδ a) := by
    have := hasWeakDeriv_dsH u
    rw [← ha] at this; exact this
  have h2 : HasWeakDeriv 0 1 (valCLM (m + 1) hδ u) (valCLM (m + 1) hδ b) := by
    have := hasWeakDeriv_dtH u
    rw [← hb] at this; exact this
  have h3 : MemH (m + 2) δ (valCLM (m + 1) hδ u) :=
    memH_succ (memLp_wt_val u) h1 h2 (memH_val a) (memH_val b)
  exact ⟨(⟨valCLM (m + 1) hδ u, h3⟩ : Hsub (m + 2) hδ), valCLM_injective rfl⟩

theorem lowH_injective : Injective (lowH m hδ) := fun u v h =>
  valCLM_injective (by rw [← val_lowH, ← val_lowH, h])

end SFT.Fredholm
