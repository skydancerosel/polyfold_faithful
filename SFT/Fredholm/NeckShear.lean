import SFT.Orbit.RotationTerms
import SFT.Orbit.CutoffGlue
import GWMemoir.Comp51NF
import GWMemoir.GwIsoQShear

/-!
# Shears of a half-cylinder

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Theorem 3.28 (the decoration `ϑ` at a periodic orbit); *Polyfold and SFT Notes II: Local-Local M-Polyfold Constructions*, §3.1 (rotations of the
half-cylinders); HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 5.1.

A change of the decoration at an interface moves one half of the neck against the other in the coordinate `t`.  Near the boundary of the half-cylinder nothing is to be changed.  Therefore we use, for a smooth
function `χ(s)` with bounded values and with a derivative of compact support, the shears

`ψ_θ(s, t) = (s, t + θ χ(s))`, `(Sh_θ u)(s, t) = u(s, t + θ χ(s))`.

Where `χ = 1` the operator `Sh_θ` is the rotation by `θ`, and where `χ = 0` it is the identity.

* `IsShearProfile χ`: the conditions on `χ`; `isShearProfile_cutoff`: `χ(s) = 1 - β(s - b)` and `χ(s) = β(s - b)` with a cut-off `β`.
* `shearMap_mapHyp`: the maps `ψ_θ`, `θ ∈ ℝ`, have the properties assumed in Theorem 5.1 of the memoir.
* `shear`: `Sh_θ` on the spaces over `I × S¹`; **`isScFam_shear`**: `θ ↦ Sh_θ` is in the class `IsScFam n` for every `n`.
* `shear_zero`, `shear_add`: `Sh_0 = 1`, `Sh_{θ + θ'} = Sh_θ Sh_{θ'}`; `shearIso`: `Sh_θ` is an sc-isomorphism with the inverse `Sh_{-θ}`.
* `shear_eq_rot`, `shear_eq_self`: the restrictions to parts where `χ = 1` and where `χ = 0`.
* **`pairShear`**, `isScFam_pairShear`, `isScSmooth_pairShear`: the shears of the second half of a neck, on the pairs of maps with values in `ℝ^ι`.

What is not done here: the comparison of the operators `linGlued` for different decorations by means of these shears.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.Comp51 SFT

noncomputable section

namespace SFT.Fredholm

/-! ## 1. The maps -/

/-- **The conditions on the function `χ`** of a shear. -/
structure IsShearProfile (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  bdd : ∃ C, ∀ s, ‖χ s‖ ≤ C
  compact : HasCompactSupport (deriv χ)

namespace IsShearProfile

variable {χ : ℝ → ℝ} (h : IsShearProfile χ)
include h

lemma bdd_all (n : ℕ) : ∃ C, ∀ s, ‖iteratedFDeriv ℝ n χ s‖ ≤ C := by
  cases n with
  | zero => obtain ⟨C, hC⟩ := h.bdd; exact ⟨C, fun s => by simpa using hC s⟩
  | succ n =>
    have hd : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.1 h.smooth).2
    obtain ⟨C, hC⟩ := c51_global_of_compact hd h.compact n
    refine ⟨C, fun s => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hC s

end IsShearProfile

/-- `r(θ, (s, t)) = (0, θ χ(s))`. -/
def shearRem (χ : ℝ → ℝ) (z : ℝ × (ℝ × ℝ)) : ℝ × ℝ := (0, z.1 * χ z.2.1)

/-- **The shear** `ψ_θ(s, t) = (s, t + θ χ(s))`. -/
def shearMap (χ : ℝ → ℝ) (z : ℝ × (ℝ × ℝ)) : ℝ × ℝ := (z.2.1, z.2.2 + z.1 * χ z.2.1)

lemma shearMap_eq (χ : ℝ → ℝ) : c51_nf (fun _ : ℝ => (0 : ℝ × ℝ)) (shearRem χ) = shearMap χ := by
  funext z
  ext <;> simp [c51_nf, shearRem, shearMap]

section Maps

variable {χ : ℝ → ℝ} (h : IsShearProfile χ)
include h

lemma contDiff_shearRem : ContDiff ℝ ∞ (shearRem χ) := by
  have := h.smooth
  unfold shearRem
  fun_prop

lemma hasFDerivAt_shearRem (θ : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (fun y => shearRem χ (θ, y)) ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((θ * deriv χ x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) x := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ => χ y.1) (deriv χ x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    ((h.smooth.differentiable (by simp)) x.1).hasDerivAt.comp_hasFDerivAt x hasFDerivAt_fst
  have h2 := (hasFDerivAt_const (0 : ℝ) x).prodMk (h1.const_mul θ)
  rwa [smul_smul] at h2

lemma bdd_shearRem : c51_Bdd (univ : Set ℝ) (shearRem χ) := by
  have b1 : c51_Bdd (univ : Set ℝ) fun z : ℝ × (ℝ × ℝ) => χ z.2.1 :=
    c51_Bdd.ofGlobal (B := (univ : Set ℝ)) h.smooth h.bdd_all ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have s1 : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => χ z.2.1 := h.smooth.comp (contDiff_fst.comp contDiff_snd)
  have b2 : c51_Bdd (univ : Set ℝ) fun z : ℝ × (ℝ × ℝ) => z.1 := c51_Bdd.ofParam (g := fun θ : ℝ => θ) contDiff_id
  have s2 : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => z.1 := contDiff_fst
  have b3 := c51_Bdd.clm_comp (s2.mul s1) (c51_Bdd.mul s2 s1 b2 b1) (ContinuousLinearMap.inr ℝ ℝ ℝ)
  exact b3

theorem shear_normalForm : c51_NormalForm (univ : Set ℝ) (fun _ => (0 : ℝ × ℝ)) (shearRem χ) where
  isOpen := isOpen_univ
  smooth_d := contDiff_const
  smooth_r := contDiff_shearRem h
  per_r _ _ _ := rfl
  bdd_r := bdd_shearRem h
  decay := by
    intro p₀ _ ε hε
    obtain ⟨R, -, hR⟩ := h.compact.exists_pos_le_norm
    refine ⟨R, Eventually.of_forall fun p x hx => ?_⟩
    rw [(hasFDerivAt_shearRem h p x).fderiv, hR x.1 (by rw [Real.norm_eq_abs]; exact hx.le), mul_zero, zero_smul]
    rw [show (ContinuousLinearMap.prod (0 : ℝ × ℝ →L[ℝ] ℝ) 0) = 0 from rfl, norm_zero]
    exact hε.le
  inj := by
    intro p _ x y k hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    simp only [c51_nf, shearRem, Prod.fst_add, Prod.snd_add, add_zero] at h1 h2
    refine ⟨k, Prod.ext (by simpa using h1) ?_⟩
    simp only [Prod.snd_add]
    rw [h1] at h2
    linarith
  det_ne := by
    intro p _ x
    rw [c51_fderiv_nf_slice (contDiff_shearRem h), (hasFDerivAt_shearRem h p x).fderiv]
    set A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.id ℝ (ℝ × ℝ) + (0 : ℝ × ℝ →L[ℝ] ℝ).prod ((p * deriv χ x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) with hA
    have hker : LinearMap.ker (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro w hw
      have h1 : w.1 = 0 := by simpa [hA] using congrArg Prod.fst hw
      have h2 : w.2 + p * deriv χ x.1 * w.1 = 0 := by simpa [hA, smul_eq_mul] using congrArg Prod.snd hw
      exact Prod.ext h1 (by rw [h1] at h2; simpa using h2)
    have hu : IsUnit (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := (LinearMap.isUnit_iff_ker_eq_bot _).2 hker
    exact ((LinearMap.isUnit_iff_isUnit_det _).1 hu).ne_zero

/-- **The shears satisfy the assumptions of Theorem 5.1** of the memoir. -/
theorem shearMap_mapHyp : c51_MapHyp (univ : Set ℝ) (shearMap χ) := by
  have := (shear_normalForm h).mapHyp
  rwa [shearMap_eq] at this

end Maps

/-- `ψ̄_θ ψ̄_{θ'} = ψ̄_{θ + θ'}`. -/
lemma bar_shear_comp (χ : ℝ → ℝ) (θ θ' : ℝ) (x : ℝ × ℝ) :
    c51_bar (fun y => shearMap χ (θ', y)) (c51_bar (fun y => shearMap χ (θ, y)) x) = c51_bar (fun y => shearMap χ (θ + θ', y)) x := by
  obtain ⟨k, hk⟩ := rot0_eq (x.2 + θ * χ x.1)
  refine Prod.ext rfl ?_
  change rot 0 (rot 0 (x.2 + θ * χ x.1) + θ' * χ x.1) = rot 0 (x.2 + (θ + θ') * χ x.1)
  rw [hk, show x.2 + θ * χ x.1 + k + θ' * χ x.1 = x.2 + (θ + θ') * χ x.1 + k by ring, rot0_add_int]

/-! ## 2. The operators -/

variable {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

variable (ℓ δ h0 hmono) in
/-- `Sh_θ` on the cylinder. -/
def shearCyl (χ : ℝ → ℝ) (θ : ℝ) : ScOperator (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) := c51_core ℓ δ h0 hmono (fun _ => 1) (shearMap χ) θ

variable (ℓ δ h0 hmono) in
/-- **The shear `Sh_θ`** on the space over `I × S¹`. -/
def shear (χ : ℝ → ℝ) (I : Set ℝ) (hI : MeasurableSet I) (θ : ℝ) : ScOperator (scRestrOff ℓ δ h0 hmono I hI) (scRestrOff ℓ δ h0 hmono I hI) :=
  resOp (shearCyl ℓ δ h0 hmono χ θ) I I hI hI

section Ops

variable {χ : ℝ → ℝ} (h : IsShearProfile χ)
include h

lemma coeFn_shearCyl (θ : ℝ) (m : ℕ) (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    (valCLM _ _ (shearCyl ℓ δ h0 hmono χ θ m u) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => valCLM _ _ u (c51_bar (fun y => shearMap χ (θ, y)) x) := by
  filter_upwards [c51_coeFn_opH ((shearMap_mapHyp h).hyp.ok (mem_univ θ)) u] with x hx
  rw [← one_mul (valCLM _ _ u (c51_bar (fun y => shearMap χ (θ, y)) x))]
  exact hx

/-- A property which holds a.e. holds a.e. after the shear. -/
lemma ae_shear (θ : ℝ) {p : ℝ × ℝ → Prop} (hp : ∀ᵐ x ∂cyl, p x) : ∀ᵐ x ∂cyl, p (c51_bar (fun y => shearMap χ (θ, y)) x) := by
  obtain ⟨c, M, hc⟩ := (shearMap_mapHyp h).hyp.cond (mem_univ θ)
  exact (c51_quasi hc).ae hp

lemma shearCyl_zero (m : ℕ) (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) : shearCyl ℓ δ h0 hmono χ 0 m u = u := by
  refine valCLM_injective (Lp.ext ?_)
  have hs : ∀ᵐ x ∂cyl, x ∈ strip := by
    rw [GWMemoir.cyl_eq_vol_restrict]
    exact ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)
  filter_upwards [coeFn_shearCyl h 0 m u, hs] with x e hx
  rw [e]
  congr 1
  rw [c51_bar, show shearMap χ (0, x) = x from Prod.ext rfl (by simp [shearMap])]
  exact c51_w_of_mem hx

lemma shearCyl_add (θ θ' : ℝ) (m : ℕ) (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    shearCyl ℓ δ h0 hmono χ (θ + θ') m u = shearCyl ℓ δ h0 hmono χ θ m (shearCyl ℓ δ h0 hmono χ θ' m u) := by
  refine valCLM_injective (Lp.ext ?_)
  filter_upwards [coeFn_shearCyl h (θ + θ') m u, coeFn_shearCyl h θ m (shearCyl ℓ δ h0 hmono χ θ' m u), ae_shear h θ (coeFn_shearCyl h θ' m u)] with x e1 e2 e3
  rw [e1, e2, e3, bar_shear_comp]

lemma keeps_shear (θ : ℝ) (I : Set ℝ) : Keeps (shearCyl ℓ δ h0 hmono χ θ) I I := fun m u hu => by
  filter_upwards [coeFn_shearCyl h θ m u, ae_shear h θ hu] with x e1 e2 hx
  rw [e1]; exact e2 hx

variable {I : Set ℝ} {hI : MeasurableSet I}

/-- The value: `[u] ↦ [u(s, t + θ χ(s))]`. -/
theorem shear_mk (θ : ℝ) (m : ℕ) (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    shear ℓ δ h0 hmono χ I hI θ m (resQ ℓ δ h0 hmono I hI m u) = resQ ℓ δ h0 hmono I hI m (shearCyl ℓ δ h0 hmono χ θ m u) :=
  resOp_mk (keeps_shear h θ I) hI hI m u

theorem shear_zero (m : ℕ) (x : (scRestrOff ℓ δ h0 hmono I hI) m) : shear ℓ δ h0 hmono χ I hI 0 m x = x := by
  obtain ⟨u, rfl⟩ := resQ_surjective ℓ δ h0 hmono I hI m x
  exact (shear_mk h 0 m u).trans (congrArg _ (shearCyl_zero h m u))

/-- `Sh_{θ + θ'} = Sh_θ Sh_{θ'}`. -/
theorem shear_add (θ θ' : ℝ) (m : ℕ) (x : (scRestrOff ℓ δ h0 hmono I hI) m) :
    shear ℓ δ h0 hmono χ I hI (θ + θ') m x = shear ℓ δ h0 hmono χ I hI θ m (shear ℓ δ h0 hmono χ I hI θ' m x) := by
  obtain ⟨u, rfl⟩ := resQ_surjective ℓ δ h0 hmono I hI m x
  have e1 := shear_mk (h0 := h0) (hmono := hmono) (hI := hI) h θ' m u
  have e2 := shear_mk (h0 := h0) (hmono := hmono) (hI := hI) h θ m (shearCyl ℓ δ h0 hmono χ θ' m u)
  exact (shear_mk h (θ + θ') m u).trans ((congrArg _ (shearCyl_add h θ θ' m u)).trans (e2.symm.trans (congrArg _ e1.symm)))

/-- **The shears are in the class** `IsScFam n` for every `n`. -/
theorem isScFam_shear (n : ℕ) : IsScFam n ℝ (scRestrOff ℓ δ h0 hmono I hI) (scRestrOff ℓ δ h0 hmono I hI) univ (shear ℓ δ h0 hmono χ I hI) := by
  have h1 := c51_isScFam ℓ δ h0 hmono n (shearMap_mapHyp h).hyp
  refine IsScFam.descend isOpen_univ (resQ ℓ δ h0 hmono I hI) (resQ_surjective ℓ δ h0 hmono I hI)
    (S := fun θ => (resQ ℓ δ h0 hmono I hI).comp ((shearCyl ℓ δ h0 hmono χ θ).comp (ScOperator.id _))) (fun θ _ m x => shear_mk h θ m x) (h1.sandwich _ _)

/-- **`Sh_θ` is an sc-isomorphism**, with the inverse `Sh_{-θ}`. -/
def shearIso (hI : MeasurableSet I) (θ : ℝ) : ScIso (scRestrOff ℓ δ h0 hmono I hI) (scRestrOff ℓ δ h0 hmono I hI) where
  lvl m := ContinuousLinearEquiv.equivOfInverse (shear ℓ δ h0 hmono χ I hI θ m) (shear ℓ δ h0 hmono χ I hI (-θ) m)
    (fun x => by rw [← shear_add h, neg_add_cancel, shear_zero h]) fun x => by rw [← shear_add h, add_neg_cancel, shear_zero h]
  incl_comm m x := (shear ℓ δ h0 hmono χ I hI θ).incl_comm m x

/-- Where `χ = 1` the shear is the rotation by `θ`. -/
theorem shear_eq_rot (θ : ℝ) {J : Set ℝ} (hJ : ∀ s ∈ J, χ s = 1) (m : ℕ) (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    ∀ᵐ x ∂cyl, x.1 ∈ J → valCLM _ _ (shearCyl ℓ δ h0 hmono χ θ m u) x = valCLM _ _ (shH 0 (-θ) u) x := by
  filter_upwards [coeFn_shearCyl h θ m u, val_shH 0 (-θ) u] with x e1 e2 hx
  rw [e1]
  refine Eq.trans ?_ e2.symm
  congr 1
  refine Prod.ext (by simp [c51_bar, c51_w, shearMap, GWMemoir.Neck.shT]) ?_
  change rot 0 (x.2 + θ * χ x.1) = rot (-θ) x.2
  rw [hJ x.1 hx, mul_one, GWMemoir.Neck.rot, GWMemoir.Neck.rot]
  congr 2
  simp

/-- Where `χ = 0` the shear is the identity. -/
theorem shear_eq_self (θ : ℝ) {J : Set ℝ} (hJ : ∀ s ∈ J, χ s = 0) (m : ℕ) (u : H (ℓ + m) (δ_nonneg δ h0 hmono m)) :
    ∀ᵐ x ∂cyl, x.1 ∈ J → valCLM _ _ (shearCyl ℓ δ h0 hmono χ θ m u) x = valCLM _ _ u x := by
  filter_upwards [coeFn_shearCyl h θ m u, coeFn_shearCyl (h0 := h0) (hmono := hmono) h 0 m u] with x e1 e2 hx
  have e3 : valCLM _ _ u x = valCLM _ _ u (c51_bar (fun y => shearMap χ (0, y)) x) := (congrArg (fun v => valCLM _ _ v x) (shearCyl_zero h m u)).symm.trans e2
  rw [e1, e3]
  simp only [c51_bar, shearMap, hJ x.1 hx, mul_zero]

end Ops

/-! ## 3. The second half of a neck -/

section Pair

variable (ι : Type) [Fintype ι]

variable (ℓ δ h0 hmono) in
/-- **The shear of the second half of a neck**: `(u, u') ↦ (u, Sh_θ u')`. -/
def pairShear (χ : ℝ → ℝ) (θ : ℝ) : ScOperator (pairSc ℓ δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) :=
  prodOp (ScOperator.id _) (vecOp (shear ℓ δ h0 hmono χ (Iio 0) measurableSet_Iio θ))

variable {χ : ℝ → ℝ} (h : IsShearProfile χ)
include h

theorem isScFam_pairShear (n : ℕ) : IsScFam n ℝ (pairSc ℓ δ h0 hmono ι) (pairSc ℓ δ h0 hmono ι) univ (pairShear ℓ δ h0 hmono ι χ) :=
  isScFam_prodMap (isScFam_const n univ _) (isScFam_vec (isScFam_shear h n))

/-- **`(θ, u) ↦ Sh_θ u` is sc-smooth** on the pairs. -/
theorem isScSmooth_pairShear : IsScSmooth (famDom (pairSc ℓ δ h0 hmono ι) (univ : Set ℝ)) (famMap (pairShear ℓ δ h0 hmono ι χ)) :=
  isScSmooth_famMap isOpen_univ fun n => isScFam_pairShear ι h n

theorem pairShear_zero (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) : pairShear ℓ δ h0 hmono ι χ 0 m x = x :=
  Prod.ext rfl (funext fun i => shear_zero h m (x.2 i))

theorem pairShear_add (θ θ' : ℝ) (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) :
    pairShear ℓ δ h0 hmono ι χ (θ + θ') m x = pairShear ℓ δ h0 hmono ι χ θ m (pairShear ℓ δ h0 hmono ι χ θ' m x) :=
  Prod.ext rfl (funext fun i => shear_add h θ θ' m (x.2 i))

end Pair

/-- **Example**: `χ(s) = β(s - b)`, equal to `1` for `s ≤ b - 1` and to `0` for `s ≥ b + 1`. -/
theorem isShearProfile_cutoff {β : ℝ → ℝ} (hβ : IsCutoff β) (b : ℝ) : IsShearProfile fun s => β (s - b) where
  smooth := hβ.smooth.comp (contDiff_id.sub contDiff_const)
  bdd := ⟨1, fun s => by rw [Real.norm_eq_abs, abs_of_nonneg (hβ.mem _).1]; exact (hβ.mem _).2⟩
  compact := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := b - 1) (b := b + 1)) fun s hs => ?_
    by_contra hn
    apply hs
    rw [mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with hn | hn
    · have e : (fun s => β (s - b)) =ᶠ[𝓝 s] fun _ => 1 := by
        filter_upwards [Iio_mem_nhds hn] with x hx
        exact hβ.one_of_le _ (by have := mem_Iio.1 hx; linarith)
      rw [e.deriv_eq, deriv_const]
    · have e : (fun s => β (s - b)) =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds hn] with x hx
        exact hβ.zero_of_ge (by have := mem_Ioi.1 hx; linarith)
      rw [e.deriv_eq, deriv_const]

end SFT.Fredholm
