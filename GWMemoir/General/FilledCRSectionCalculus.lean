import GWMemoir.General.FilledCRSectionSubstitution
import GWMemoir.General.CylinderClasses
import GWMemoir.LinearCRKernel

/-!
# Sc-smooth families of functions on the half cylinders

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.5 and the proofs of
Propositions 4.20 and 4.21.  A family `F(x) : ℝ × S¹ → V` of functions with values in a
finite-dimensional space, `x` in an open subset of a sc-Banach space, is *sc-smooth of class `k`*,
`IsScCyl δ h0 hmono k U F`, if for every linear functional `ℓ` the map `x ↦ ℓ ∘ F(x)` is sc-smooth
into the scale `m ↦ H^{k+m, δ_m}`.

* `IsScCyl.clm`, `.add`, `.sub`, `.prodMk`, `.incl`, `.mulS`, `isScCyl_const`, `isScCyl_of_op`: the
  linear operations;
* `IsScCyl.fderiv_s`, `IsScCyl.fderiv_t`: the partial derivatives, class `3` to class `2`;
* `IsScCyl.low`, `.midX`, `.midY`, `.midAvg`: the operations depending on the gluing parameter `a(x)`,
  through `a = 0`;
* **`IsScCyl.subst`**: `Φ(c(x) + R(x)) G(x)` for `Φ` smooth, `R` of class `3` and `G` of class `2`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir.General

variable {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W]

section Defs

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `v` has the values `f`. -/
def HasVal {k : ℕ} (v : (Zs δ h0 hmono k) 0) (f : ℝ × ℝ → ℝ) : Prop :=
  (valCLM (k + 0) (δ_nonneg δ h0 hmono 0) v : ℝ × ℝ → ℝ) =ᵐ[cyl] f

/-- **A sc-smooth family of functions on the cylinder**, of class `k`. -/
def IsScCyl {X : ScBanach} (k : ℕ) (U : Set (X 0)) (F : X 0 → ℝ × ℝ → V) : Prop :=
  ∀ ℓ : V →L[ℝ] ℝ, ∃ r : X 0 → (Zs δ h0 hmono k) 0, IsScSmooth U r ∧
    ∀ x ∈ U, HasVal δ h0 hmono (r x) fun p => ℓ (F x p)

end Defs

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach} {k : ℕ} {U : Set (X 0)}
  {F G : X 0 → ℝ × ℝ → V}

lemma HasVal.add {v w : (Zs δ h0 hmono k) 0} {f g : ℝ × ℝ → ℝ} (hv : HasVal δ h0 hmono v f)
    (hw : HasVal δ h0 hmono w g) : HasVal δ h0 hmono (v + w) fun p => f p + g p := by
  filter_upwards [val_add_ae (k := k + 0) (hd := δ_nonneg δ h0 hmono 0) v w, hv, hw] with p h1 h2 h3
  exact h1.trans (congrArg₂ (· + ·) h2 h3)

lemma HasVal.smul {v : (Zs δ h0 hmono k) 0} {f : ℝ × ℝ → ℝ} (hv : HasVal δ h0 hmono v f) (c : ℝ) :
    HasVal δ h0 hmono (c • v) fun p => c * f p := by
  filter_upwards [val_smul_ae (k := k + 0) (hd := δ_nonneg δ h0 hmono 0) c v, hv] with p h1 h2
  exact h1.trans (congrArg (c * ·) h2)

lemma hasVal_zero : HasVal δ h0 hmono (0 : (Zs δ h0 hmono k) 0) fun _ => 0 := by
  filter_upwards [val_zero_ae (k := k + 0) (hd := δ_nonneg δ h0 hmono 0)] with p h1
  exact h1

lemma HasVal.congr {v : (Zs δ h0 hmono k) 0} {f g : ℝ × ℝ → ℝ} (hv : HasVal δ h0 hmono v f)
    (h : f =ᵐ[cyl] g) : HasVal δ h0 hmono v g := Filter.EventuallyEq.trans hv h

lemma HasVal.unique {v w : (Zs δ h0 hmono k) 0} {f : ℝ × ℝ → ℝ} (hv : HasVal δ h0 hmono v f)
    (hw : HasVal δ h0 hmono w f) : v = w :=
  valCLM_injective (Lp.ext (Filter.EventuallyEq.trans hv (Filter.EventuallyEq.symm hw)))

/-- A map into `ℝⁿ` is sc-smooth when its coordinates are. -/
lemma isScSmooth_const_pi (hU : IsScDomain X U) {n : ℕ} {c : X 0 → Fin n → ℝ}
    (hc : ∀ l, IsScSmooth (F := ScBanach.const ℝ) U fun x => c x l) :
    IsScSmooth (F := ScBanach.const (Fin n → ℝ)) U c := by
  have h : IsScSmooth (F := ScBanach.const (Fin n → ℝ)) U (fun x => ∑ l ∈ Finset.univ,
      ScOperator.ofConst (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ) l) 0 (c x l)) :=
    IsScSmooth.finsetSum hU Finset.univ fun l _ => IsScSmooth.comp hU (isScDomain_univ _)
      ((ScOperator.ofConst _).isScSmooth (isScDomain_univ _)) (hc l) (mapsTo_univ _ _)
  refine IsScSmooth.congr hU (fun x _ => ?_) h
  funext j
  change (∑ l ∈ Finset.univ, Pi.single (M := fun _ => ℝ) l (c x l)) j = c x j
  rw [Finset.sum_apply, Finset.sum_pi_single, if_pos (Finset.mem_univ _)]

namespace IsScCyl

/-! ## 1. The linear operations -/

lemma congr_ae (hF : IsScCyl δ h0 hmono k U F) (h : ∀ x ∈ U, F x =ᵐ[cyl] G x) :
    IsScCyl δ h0 hmono k U G := fun ℓ => by
  obtain ⟨r, hr, hv⟩ := hF ℓ
  refine ⟨r, hr, fun x hx => (hv x hx).congr ?_⟩
  filter_upwards [h x hx] with p hp
  rw [hp]

lemma congr (hF : IsScCyl δ h0 hmono k U F) (h : ∀ x ∈ U, F x = G x) :
    IsScCyl δ h0 hmono k U G := hF.congr_ae fun x hx => by rw [h x hx]

lemma clm (hF : IsScCyl δ h0 hmono k U F) (L : V →L[ℝ] V') :
    IsScCyl δ h0 hmono k U fun x p => L (F x p) := fun ℓ => hF (ℓ.comp L)

lemma add (hU : IsScDomain X U) (hF : IsScCyl δ h0 hmono k U F) (hG : IsScCyl δ h0 hmono k U G) :
    IsScCyl δ h0 hmono k U fun x p => F x p + G x p := fun ℓ => by
  obtain ⟨r, hr, hv⟩ := hF ℓ
  obtain ⟨s, hs, hw⟩ := hG ℓ
  refine ⟨fun x => r x + s x, fun n => IsSck.add hU (hr n) (hs n), fun x hx => ?_⟩
  simpa only [map_add] using (hv x hx).add (hw x hx)

lemma smul (hF : IsScCyl δ h0 hmono k U F) (c : ℝ) :
    IsScCyl δ h0 hmono k U fun x p => c • F x p :=
  hF.clm (c • ContinuousLinearMap.id ℝ V)

lemma neg (hF : IsScCyl δ h0 hmono k U F) : IsScCyl δ h0 hmono k U fun x p => -F x p := by
  simpa using hF.smul (-1)

lemma sub (hU : IsScDomain X U) (hF : IsScCyl δ h0 hmono k U F) (hG : IsScCyl δ h0 hmono k U G) :
    IsScCyl δ h0 hmono k U fun x p => F x p - G x p := by
  simpa only [sub_eq_add_neg] using hF.add hU hG.neg

lemma prodMk (hU : IsScDomain X U) (hF : IsScCyl δ h0 hmono k U F) {H : X 0 → ℝ × ℝ → W}
    (hH : IsScCyl δ h0 hmono k U H) : IsScCyl δ h0 hmono k U fun x p => (F x p, H x p) := by
  have h1 := (hF.clm (ContinuousLinearMap.inl ℝ V W)).add hU (hH.clm (ContinuousLinearMap.inr ℝ V W))
  simpa using h1

/-- Restriction to a smaller domain. -/
lemma mono {U' : Set (X 0)} (hU' : IsScDomain X U') (hF : IsScCyl δ h0 hmono k U F) (h : U' ⊆ U)
    (hr : ∀ {r : X 0 → (Zs δ h0 hmono k) 0}, IsScSmooth U r → IsScSmooth U' r) :
    IsScCyl δ h0 hmono k U' F := fun ℓ => by
  obtain ⟨r, h1, h2⟩ := hF ℓ
  exact ⟨r, hr h1, fun x hx => h2 x (h hx)⟩

/-- The image under a sc-operator, given its action on the values. -/
lemma op (hU : IsScDomain X U) {k' : ℕ} (hF : IsScCyl δ h0 hmono k U F)
    (T : ScOperator (Zs δ h0 hmono k) (Zs δ h0 hmono k')) {F' : X 0 → ℝ × ℝ → V}
    (hT : ∀ x ∈ U, ∀ (ℓ : V →L[ℝ] ℝ) (v : (Zs δ h0 hmono k) 0),
      HasVal δ h0 hmono v (fun p => ℓ (F x p)) → HasVal δ h0 hmono (T 0 v) fun p => ℓ (F' x p)) :
    IsScCyl δ h0 hmono k' U F' := fun ℓ => by
  obtain ⟨r, hr, hv⟩ := hF ℓ
  exact ⟨fun x => T 0 (r x), IsScSmooth.comp hU (isScDomain_univ _)
    (T.isScSmooth (isScDomain_univ _)) hr (mapsTo_univ _ _), fun x hx => hT x hx ℓ _ (hv x hx)⟩

/-- The inclusion of class `3` in class `2`. -/
lemma incl (hU : IsScDomain X U) (hF : IsScCyl δ h0 hmono 3 U F) : IsScCyl δ h0 hmono 2 U F :=
  hF.op hU (gkInclSc δ h0 hmono) fun _ _ _ _ hv => hv

private lemma val_mulHL_congr {χ : ℝ → ℝ} {n n' : ℕ} (hχ : Mult n χ) (hχ' : Mult n' χ) {d d' : ℝ}
    {hd : 0 ≤ d} {hd' : 0 ≤ d'} {u : H n hd} {v : H n' hd'} (h : valCLM n hd u = valCLM n' hd' v) :
    valCLM n hd (mulHL χ hχ u) = valCLM n' hd' (mulHL χ hχ' v) := by
  apply Lp.ext
  filter_upwards [val_mulHL χ hχ u, val_mulHL χ hχ' v] with p h1 h2
  exact h1.trans ((congrArg (fun f : Lp ℝ 2 cyl => χ p.1 * f p) h).trans h2.symm)

/-- Multiplication by a function of `s` with bounded derivatives. -/
lemma mulS (hU : IsScDomain X U) (hF : IsScCyl δ h0 hmono k U F) {χ : ℝ → ℝ} (hχ : saQJVA_CBdd χ) :
    IsScCyl δ h0 hmono k U fun x p => χ p.1 • F x p := by
  let T : ScOperator (Zs δ h0 hmono k) (Zs δ h0 hmono k) :=
    ofValSc (fun m => mulHL χ (hχ.mult (k + m))) fun m u v h =>
      val_mulHL_congr _ _ h
  refine hF.op hU T fun x _ ℓ v hv => ?_
  filter_upwards [val_mulHL χ (hχ.mult (k + 0)) v, hv] with p h1 h2
  rw [map_smul, smul_eq_mul, ← h2]
  exact h1

/-! ## 2. Derivatives -/

end IsScCyl

/-- The derivatives of the continuous representative of an element of `H³`. -/
lemma HasVal.fderiv {v : (Zs δ h0 hmono 3) 0} {f : ℝ × ℝ → ℝ} (hv : HasVal δ h0 hmono v f)
    (hf : ContinuousOn f openStrip) :
    HasVal δ h0 hmono (dsZ δ h0 hmono 2 0 v) (fun p => _root_.fderiv ℝ f p (1, 0)) ∧
      HasVal δ h0 hmono (dtZ δ h0 hmono 2 0 v) (fun p => _root_.fderiv ℝ f p (0, 1)) := by
  obtain ⟨g, gs, gt, hg, -, -, h1, h2, h3, hd⟩ := exists_C1_rep (hδ := δ_nonneg δ h0 hmono 0) v
  have ho : IsOpen openStrip := isOpen_univ.prod isOpen_Ioo
  have hae : f =ᵐ[(volume : Measure (ℝ × ℝ)).restrict openStrip] g := by
    have h4 : f =ᵐ[cyl] g := (Filter.EventuallyEq.symm hv).trans h1
    have hle : (volume : Measure (ℝ × ℝ)).restrict openStrip ≤ cyl := by
      rw [cyl_eq_vol_restrict]
      exact Measure.restrict_mono (prod_mono_right Ioo_subset_Ioc_self) le_rfl
    exact h4.filter_mono (ae_mono hle)
  have heq : EqOn f g openStrip :=
    Measure.eqOn_open_of_ae_eq hae ho hf hg.continuousOn
  have hfd : ∀ p ∈ openStrip, _root_.fderiv ℝ f p =
      gs p • ContinuousLinearMap.fst ℝ ℝ ℝ + gt p • ContinuousLinearMap.snd ℝ ℝ ℝ := fun p hp => by
    have : f =ᶠ[𝓝 p] g := by filter_upwards [ho.mem_nhds hp] with q hq using heq hq
    rw [this.fderiv_eq, (hd p hp).fderiv]
  constructor
  · filter_upwards [ae_openStrip, h2] with p hp h
    refine Eq.trans h ?_
    rw [hfd p hp]; simp
  · filter_upwards [ae_openStrip, h3] with p hp h
    refine Eq.trans h ?_
    rw [hfd p hp]; simp

namespace IsScCyl

/-- **The derivative in `s`**, for a family of continuous functions differentiable almost everywhere. -/
lemma fderiv_s (hU : IsScDomain X U) (hF : IsScCyl δ h0 hmono 3 U F)
    (hc : ∀ x ∈ U, ContinuousOn (F x) openStrip)
    (hd : ∀ x ∈ U, ∀ᵐ p ∂cyl, DifferentiableAt ℝ (F x) p) :
    IsScCyl δ h0 hmono 2 U fun x p => fderiv ℝ (F x) p (1, 0) :=
  hF.op hU (dsZ δ h0 hmono 2) fun x hx ℓ v hv => by
    refine (hv.fderiv (ℓ.continuous.comp_continuousOn (hc x hx))).1.congr ?_
    filter_upwards [hd x hx] with p hp
    exact congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T (1, 0)) (ℓ.hasFDerivAt.comp p hp.hasFDerivAt).fderiv

/-- **The derivative in `t`.** -/
lemma fderiv_t (hU : IsScDomain X U) (hF : IsScCyl δ h0 hmono 3 U F)
    (hc : ∀ x ∈ U, ContinuousOn (F x) openStrip)
    (hd : ∀ x ∈ U, ∀ᵐ p ∂cyl, DifferentiableAt ℝ (F x) p) :
    IsScCyl δ h0 hmono 2 U fun x p => fderiv ℝ (F x) p (0, 1) :=
  hF.op hU (dtZ δ h0 hmono 2) fun x hx ℓ v hv => by
    refine (hv.fderiv (ℓ.continuous.comp_continuousOn (hc x hx))).2.congr ?_
    filter_upwards [hd x hx] with p hp
    exact congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T (0, 1)) (ℓ.hasFDerivAt.comp p hp.hasFDerivAt).fderiv

/-! ## 3. The operations depending on the gluing parameter -/

section Param

variable {a : X 0 → ℂ}

/-- The image under a family of operators through `a = 0`, given its action on the values. -/
lemma fam (hU : IsScDomain X U) {k' : ℕ} (hF : IsScCyl δ h0 hmono k U F)
    (ha : IsScSmooth (F := ScBanach.const ℂ) U a) (ha' : ∀ x ∈ U, ‖a x‖ < 1 / 2)
    {T : ℂ → ScOperator (Zs δ h0 hmono k) (Zs δ h0 hmono k')}
    (hT : ∀ n, IsScFam n ℂ _ _ (ballπ (ContinuousLinearMap.id ℝ ℂ)) T) {F' : X 0 → ℝ × ℝ → V}
    (hv : ∀ x ∈ U, ∀ (ℓ : V →L[ℝ] ℝ) (v : (Zs δ h0 hmono k) 0),
      HasVal δ h0 hmono v (fun p => ℓ (F x p)) →
        HasVal δ h0 hmono (T (a x) 0 v) fun p => ℓ (F' x p)) :
    IsScCyl δ h0 hmono k' U F' := fun ℓ => by
  obtain ⟨r, hr, hrv⟩ := hF ℓ
  have hB := isOpen_ballπ (ContinuousLinearMap.id ℝ ℂ)
  have h1 : IsScSmooth (F := (ScBanach.const ℂ).prod (Zs δ h0 hmono k)) U
      (fun x => ((a x, r x) : ((ScBanach.const ℂ).prod (Zs δ h0 hmono k)) 0)) :=
    IsScSmooth.scPair hU ha hr
  have h2 : IsScSmooth (famDom (Zs δ h0 hmono k) (ballπ (ContinuousLinearMap.id ℝ ℂ)))
      (famMap T) := fun n => (hT n).isSck hB
  exact ⟨fun x => T (a x) 0 (r x), IsScSmooth.comp hU (isScDomain_famDom hB) h2 h1
    fun x hx => ha' x hx, fun x hx => hv x hx ℓ _ (hrv x hx)⟩

variable (hU : IsScDomain X U) (ha : IsScSmooth (F := ScBanach.const ℂ) U a)
  (ha' : ∀ x ∈ U, ‖a x‖ < 1 / 2)

include hU ha ha'

open Classical in
/-- `φ(s - R/2) F`, and `F` at `a = 0`. -/
lemma low (hF : IsScCyl δ h0 hmono k U F) {φ : ℝ → ℝ} (hφ : IsCutoff φ) :
    IsScCyl δ h0 hmono k U fun x p =>
      if a x = 0 then F x p else φ (p.1 - glLength (a x) / 2) • F x p := by
  refine hF.fam hU ha ha' (fun n => isScFam_lowX δ h0 hmono hφ k n) fun x hx ℓ v hv => ?_
  by_cases h : a x = 0
  · simp only [if_pos h]; rw [h]
    have e : lowX δ h0 hmono hφ k 0 0 v = v := lowX_zero hφ v
    rw [e]; exact hv
  · simp only [if_neg h]
    filter_upwards [val_lowX hφ (a := a x) ⟨h, ha' x hx⟩ v, hv] with p h1 h2
    rw [map_smul, smul_eq_mul, ← h2]
    exact h1

open Classical in
/-- `χ(s - R/2) F`, and `0` at `a = 0`. -/
lemma midX (hF : IsScCyl δ h0 hmono k U F) {χ : ℝ → ℝ} (hχ : MidCut χ) :
    IsScCyl δ h0 hmono k U fun x p =>
      if a x = 0 then 0 else χ (p.1 - glLength (a x) / 2) • F x p := by
  refine hF.fam hU ha ha' (fun n => isScFam_midX δ h0 hmono hχ k n) fun x hx ℓ v hv => ?_
  by_cases h : a x = 0
  · simp only [if_pos h, map_zero]; rw [h]
    have e : General.midX δ h0 hmono hχ k 0 0 v = 0 := midX_zero hχ v
    rw [e]; exact hasVal_zero
  · simp only [if_neg h]
    filter_upwards [val_midX hχ (a := a x) ⟨h, ha' x hx⟩ v, hv] with p h1 h2
    rw [map_smul, smul_eq_mul, ← h2]
    exact h1

open Classical in
/-- `χ(s - R/2) F(R - s, ϑ - t)`, and `0` at `a = 0`. -/
lemma midY (hF : IsScCyl δ h0 hmono k U F) (hper : ∀ x ∈ U, ∀ s t, F x (s, t + 1) = F x (s, t))
    {χ : ℝ → ℝ} (hχ : MidCut χ) :
    IsScCyl δ h0 hmono k U fun x p => if a x = 0 then 0 else
      χ (p.1 - glLength (a x) / 2) • F x (glLength (a x) - p.1, glTwist (a x) - p.2) := by
  refine hF.fam hU ha ha' (fun n => isScFam_midY δ h0 hmono hχ k n) fun x hx ℓ v hv => ?_
  by_cases h : a x = 0
  · simp only [if_pos h, map_zero]; rw [h]
    have e : General.midY δ h0 hmono hχ k 0 0 v = 0 := midY_zero hχ v
    rw [e]; exact hasVal_zero
  · simp only [if_neg h, map_smul, smul_eq_mul]
    exact val_midY hχ (a := a x) ⟨h, ha' x hx⟩ (g := fun p => ℓ (F x p))
      (fun s t => congrArg ℓ (hper x hx s t)) hv

open Classical in
/-- `χ(s - R/2) [F]_{R/2}`, and `0` at `a = 0`. -/
lemma midAvg [FiniteDimensional ℝ V] (hF : IsScCyl δ h0 hmono 3 U F)
    (hc : ∀ x ∈ U, ContinuousOn (F x) (Ioi 0 ×ˢ univ))
    {χ : ℝ → ℝ} (hχ : MidCut χ) (hχ2 : ∀ s, 2 < |s| → χ s = 0) :
    IsScCyl δ h0 hmono 2 U fun x p => if a x = 0 then 0 else
      χ (p.1 - glLength (a x) / 2) • ∫ t in Ioc (0 : ℝ) 1, F x (glLength (a x) / 2, t) := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  refine hF.fam hU ha ha' (fun n => isScFam_midAvg δ h0 hmono hχ hχ2 n) fun x hx ℓ v hv => ?_
  by_cases h : a x = 0
  · simp only [if_pos h, map_zero]; rw [h]
    have e : General.midAvg δ h0 hmono hχ hχ2 0 0 v = 0 := midAvg_zero hχ hχ2 v
    rw [e]; exact hasVal_zero
  · simp only [if_neg h, map_smul, smul_eq_mul]
    have hR : 4 < glLength (a x) := four_lt_glLength h (ha' x hx)
    have h1 : trH (hm3 0) (glLength (a x) / 2) v =
        ∫ t in Ioc (0 : ℝ) 1, ℓ (F x (glLength (a x) / 2, t)) := by
      refine gwIsoIL_trH_eval (hd := δ_nonneg δ h0 hmono 0) (hm3 0) (glLength (a x) / 2) v hv ?_
      refine ℓ.continuous.comp_continuousOn ((hc x hx).mono ?_)
      rintro p ⟨hp, -⟩
      exact ⟨show (0 : ℝ) < p.1 by linarith [hp.1], mem_univ _⟩
    have h2 : IntegrableOn (fun t => F x (glLength (a x) / 2, t)) (Ioc 0 1) := by
      have : Continuous fun t : ℝ => F x (glLength (a x) / 2, t) :=
        (hc x hx).comp_continuous (Continuous.prodMk_right _) fun t =>
          ⟨show (0 : ℝ) < glLength (a x) / 2 by linarith, mem_univ _⟩
      exact (this.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
    rw [← ℓ.integral_comp_comm h2, ← h1]
    exact val_midAvg hχ hχ2 (a := a x) ⟨h, ha' x hx⟩ v

end Param

/-! ## 4. Substitution -/

/-- **Substitution**: `Φ(c(x) + R(x)) G(x)` with `Φ` smooth. -/
theorem subst [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (hU : IsScDomain X U)
    {Φ : V → W →L[ℝ] V'} (hΦ : ContDiff ℝ ∞ Φ) {c : X 0 → V}
    (hc : ∀ ℓ : V →L[ℝ] ℝ, IsScSmooth (F := ScBanach.const ℝ) U fun x => ℓ (c x))
    (hF : IsScCyl δ h0 hmono 3 U F) {H : X 0 → ℝ × ℝ → W} (hH : IsScCyl δ h0 hmono 2 U H) :
    IsScCyl δ h0 hmono 2 U fun x p => Φ (c x + F x p) (H x p) := by
  intro ℓ
  let K : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := (Module.finBasis ℝ V).equivFunL
  let b := Module.finBasis ℝ W
  let α : Fin (Module.finrank ℝ W) → (Fin (Module.finrank ℝ V) → ℝ) → ℝ := fun i z =>
    ℓ (Φ (K.symm z) (b i))
  have hα : ∀ i, ContDiff ℝ ∞ (α i) := fun i =>
    ℓ.contDiff.comp ((hΦ.comp K.symm.contDiff).clm_apply contDiff_const)
  choose r hr hrv using fun l => hF ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ V) => ℝ) l).comp K.toContinuousLinearMap)
  choose g hg hgv using fun i => hH (LinearMap.toContinuousLinearMap (b.coord i))
  have hc' : IsScSmooth (F := ScBanach.const (Fin (Module.finrank ℝ V) → ℝ)) U
      (fun x => K (c x)) := isScSmooth_const_pi hU fun l =>
        hc ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ V) => ℝ) l).comp K.toContinuousLinearMap)
  refine ⟨fun x => substMap hα δ h0 hmono ((K (c x), fun l => r l x), fun i => g i x), ?_, ?_⟩
  · exact isScSmooth_of_val hα hU hc' hr hg fun x _ => val_substMap hα _
  · intro x hx
    filter_upwards [val_substMap hα (((K (c x), fun l => r l x), fun i => g i x) :
        ((argSc δ h0 hmono _).prod (facSc δ h0 hmono _)) 0),
      ae_all_iff.2 fun l => hrv l x hx, ae_all_iff.2 fun i => hgv i x hx] with p h1 h2 h3
    refine h1.trans ?_
    have e1 : (K (c x) + fun l => valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (r l x) p) =
        K (c x + F x p) := by
      rw [map_add]; exact congrArg _ (funext h2)
    have e2 : H x p = ∑ i, b.coord i (H x p) • b i := (b.sum_repr (H x p)).symm
    simp only [e1]
    conv_rhs => rw [e2, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    refine congrArg₂ (· * ·) (h3 i) ?_
    change ℓ (Φ (K.symm (K (c x + F x p))) (b i)) = _
    rw [K.symm_apply_apply]

end IsScCyl

/-! ## 5. Constants and operators -/

/-- A fixed function of class `H^{k+m, δ_m}` for every `m`. -/
theorem isScCyl_const (hU : IsScDomain X U) {F : ℝ × ℝ → V}
    (hF : ∀ (ℓ : V →L[ℝ] ℝ) (m : ℕ), ∃ v : H (k + m) (δ_nonneg δ h0 hmono m),
      (valCLM _ _ v : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => ℓ (F p)) :
    IsScCyl δ h0 hmono k U fun _ => F := fun ℓ => by
  choose v hv using hF ℓ
  have hb : ∀ m, (Zs δ h0 hmono k).toBase m (v m) = v 0 := fun m => by
    apply valCLM_injective
    refine (val_toBaseOff k δ h0 hmono m (v m)).trans (Lp.ext ((hv m).trans (hv 0).symm))
  refine ⟨fun _ => v 0, IsScSmooth.of_contDiffOn_levels hU (fun m x _ => ⟨v m, hb m⟩) fun m => ?_,
    fun x _ => hv 0⟩
  have e : levelMap (E := X) (F := Zs δ h0 hmono k) (fun _ => v 0) m = fun _ => v m :=
    funext fun x => levelMap_eq_of_toBase_eq (hb m)
  rw [e]; exact contDiffOn_const

/-- The functions of a linear map read by sc-operators. -/
theorem isScCyl_of_op {Y : ScBanach} (hU : IsScDomain X U) {q : X 0 → Y 0} (hq : IsScSmooth U q)
    {F : Y 0 → ℝ × ℝ → V}
    (hF : ∀ ℓ : V →L[ℝ] ℝ, ∃ T : ScOperator Y (Zs δ h0 hmono k),
      ∀ v, HasVal δ h0 hmono (T 0 v) fun p => ℓ (F v p)) :
    IsScCyl δ h0 hmono k U fun x => F (q x) := fun ℓ => by
  obtain ⟨T, hT⟩ := hF ℓ
  exact ⟨fun x => T 0 (q x), IsScSmooth.comp hU (isScDomain_univ _)
    (T.isScSmooth (isScDomain_univ _)) hq (mapsTo_univ _ _), fun x _ => hT _⟩

end GWMemoir.General
