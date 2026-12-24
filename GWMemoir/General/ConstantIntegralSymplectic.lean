import GWMemoir.General.ConstantIntegralPower
import GWMemoir.General.ConstantIntegralSheet
import GWMemoir.General.OrientationTangent
import GWMemoir.General.SymplecticCompatible

/-!
# The integral over a closed symplectic manifold

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12: a closed symplectic manifold `(Q, ω)` of dimension `2d` is oriented by
`ω`.  Here the orientation of `T_qQ` is the ray of the top form `ω(q)ᵈ`.

* `symplecticTwoForm om`: `ω` as a smooth `2`-form (an alternating form on every tangent space);
* `symplecticPower om d`: `ωᵈ`, a smooth `2d`-form;
* `symplecticOrientation om hd`: the orientation of `Q` by `ω`, `hd : 2 d = dim Q`; a basis is positive iff `ωᵈ` is positive on it;
* `orientedByForm_symplecticPower`: this orientation belongs to the form `ωᵈ`;
* **`isPositiveBasis_symplecticOrientation_iff`**: for every compatible almost complex structure `J` it is the complex orientation of `(T_qQ, J(q))`,
  the ray of `c₁ ∧ Jc₁ ∧ … ∧ c_d ∧ Jc_d` for a complex basis `c`;
* `symplecticIntegral om hd η`: `∫_Q η` for a `2d`-form `η`, with this orientation; `symplecticIntegral_eq` (any basis of the model space);
* **`symplecticIntegral_power_pos`**: `∫_Q ωᵈ > 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Module Polyfold

noncomputable section

namespace GWMemoir.General

/-! ## 1. Bilinear forms and alternating `2`-forms -/

section Alternating

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The alternating part `(v, w) ↦ (B(v, w) - B(w, v)) / 2` of a bilinear form. -/
def alternatingPart (B : V →L[ℝ] V →L[ℝ] ℝ) : V [⋀^Fin 2]→L[ℝ] ℝ where
  toFun v := 2⁻¹ * (B (v 0) (v 1) - B (v 1) (v 0))
  map_update_add' v i x y := by
    fin_cases i <;> simp [Function.update_apply] <;> ring
  map_update_smul' v i r x := by
    fin_cases i <;> simp [Function.update_apply] <;> ring
  map_eq_zero_of_eq' v i j hij hne := by
    have : v 0 = v 1 := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | exact hij | exact hij.symm
    simp [this]
  cont := by fun_prop

lemma alternatingPart_apply (B : V →L[ℝ] V →L[ℝ] ℝ) (v : Fin 2 → V) : alternatingPart B v = 2⁻¹ * (B (v 0) (v 1) - B (v 1) (v 0)) := rfl

lemma alternatingPart_of_antisymm {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ v w, B v w = -B w v) (v : Fin 2 → V) : alternatingPart B v = B (v 0) (v 1) := by
  rw [alternatingPart_apply, hB (v 1) (v 0)]; ring

variable (V) in
/-- The alternating part as a linear map. -/
def alternatingPartₗ : (V →L[ℝ] V →L[ℝ] ℝ) →ₗ[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ where
  toFun := alternatingPart
  map_add' B B' := by ext v; simp only [alternatingPart_apply, _root_.add_apply, ContinuousAlternatingMap.add_apply]; ring
  map_smul' r B := by ext v; simp only [alternatingPart_apply, _root_.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

end Alternating

/-! ## 2. The top power of `ω` -/

section Symplectic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **The symplectic form as a smooth `2`-form.** -/
def symplecticTwoForm (om : SymplecticForm E Q) : smoothForms 𝓘(ℝ, E) Q 2 :=
  ⟨fun q => (alternatingPart (om.form q) : E [⋀^Fin 2]→L[ℝ] ℝ), fun q => by
    have e : ManifoldForm.chartForm 𝓘(ℝ, E) (chartAt E q) (fun q => (alternatingPart (om.form q) : E [⋀^Fin 2]→L[ℝ] ℝ)) =
        fun y => LinearMap.toContinuousLinearMap (alternatingPartₗ E) (inChart om.form q y) := by
      funext y; ext v; rfl
    rw [e]
    exact (LinearMap.toContinuousLinearMap (alternatingPartₗ E)).contDiff.comp_contDiffOn (om.smooth q)⟩

lemma valueAt_symplecticTwoForm (om : SymplecticForm E Q) (q : Q) (v : Fin 2 → E) :
    valueAt (symplecticTwoForm om).1 q v = om.form q (v 0) (v 1) := alternatingPart_of_antisymm (om.antisymm q) v

/-- The constant function `1` as a smooth form of degree `0`. -/
def smoothOne : smoothForms 𝓘(ℝ, E) Q 0 :=
  ⟨fun _ => (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 : E [⋀^Fin 0]→L[ℝ] ℝ), fun q => by
    have e : ManifoldForm.chartForm 𝓘(ℝ, E) (chartAt E q)
        (fun _ : Q => (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 : E [⋀^Fin 0]→L[ℝ] ℝ)) =
        fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 := by
      funext y; ext v; rfl
    rw [e]; exact contDiffOn_const⟩

/-- **The powers `ωᵈ`** of the symplectic form. -/
def symplecticPower (om : SymplecticForm E Q) : ∀ d : ℕ, smoothForms 𝓘(ℝ, E) Q (2 * d)
  | 0 => smoothOne
  | d + 1 => smoothWedge (symplecticPower om d) (symplecticTwoForm om)

lemma valueAt_symplecticPower (om : SymplecticForm E Q) (q : Q) : ∀ d : ℕ, valueAt (symplecticPower om d).1 q = twoPower (valueAt (symplecticTwoForm om).1 q) d
  | 0 => rfl
  | d + 1 => by rw [twoPower_succ, ← valueAt_symplecticPower om q d]; rfl

/-! ## 3. Compatible almost complex structures -/

variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}

lemma isCompatibleForm (hJ : IsCompatible om J) (q : Q) : IsCompatibleForm (valueAt (symplecticTwoForm om).1 q) (J.J q : E →L[ℝ] E).toLinearMap where
  sq := by
    ext v; exact DFunLike.congr_fun (J.sq q) v
  inv v w := by rw [valueAt_symplecticTwoForm, valueAt_symplecticTwoForm]; exact hJ.1 q v w
  pos v hv := by rw [valueAt_symplecticTwoForm]; exact hJ.2 q v hv

/-- **`ωᵈ(c₁, Jc₁, …, c_d, Jc_d) > 0`** for every complex basis `c` of `(T_qQ, J(q))`. -/
theorem symplecticPower_pos (hJ : IsCompatible om J) (q : Q) {d : ℕ} {c : Fin d → E} (hc : P1orcBasis (J.J q : E →L[ℝ] E).toLinearMap c) :
    0 < valueAt (symplecticPower om d).1 q (realFamily (J.J q : E →L[ℝ] E).toLinearMap c) := by
  rw [valueAt_symplecticPower]; exact twoPower_pos_of_complexBasis (isCompatibleForm hJ q) hc

/-- A complex basis has `d` members, `2d = dim Q`. -/
lemma exists_complexBasis (J : AlmostComplexStructure E Q) (q : Q) {d : ℕ} (hd : 2 * d = finrank ℝ E) :
    ∃ c : Fin d → E, P1orcBasis (J.J q : E →L[ℝ] E).toLinearMap c := by
  obtain ⟨n, c, hc⟩ := p1orc_exists_basis (J := (J.J q : E →L[ℝ] E).toLinearMap) (by ext v; exact DFunLike.congr_fun (J.sq q) v)
  obtain rfl : n = d := by have := hc.card; omega
  exact ⟨c, hc⟩

variable [T2Space Q] [CompactSpace Q]

theorem symplecticPower_ne_zero (om : SymplecticForm E Q) (q : Q) {d : ℕ} (hd : 2 * d = finrank ℝ E) :
    (valueAt (symplecticPower om d).1 q).toAlternatingMap ≠ 0 := fun h => by
  obtain ⟨J, hJ⟩ := exists_isCompatible om
  obtain ⟨c, hc⟩ := exists_complexBasis J q hd
  exact (symplecticPower_pos hJ q hc).ne' (DFunLike.congr_fun h _)

/-- **The dimension of a nonempty closed symplectic manifold is even.** -/
theorem exists_half_dim [Nonempty Q] (om : SymplecticForm E Q) : ∃ d : ℕ, 2 * d = finrank ℝ E := by
  obtain ⟨J, -⟩ := exists_isCompatible om
  obtain ⟨q⟩ := ‹Nonempty Q›
  obtain ⟨n, c, hc⟩ := p1orc_exists_basis (J := (J.J q : E →L[ℝ] E).toLinearMap) (by ext v; exact DFunLike.congr_fun (J.sq q) v)
  exact ⟨n, by have := hc.card; omega⟩

/-! ## 4. The orientation by `ω` -/

/-- **The orientation of `Q` by `ω`**: the orientation of `T_qQ` is the ray of `ω(q)ᵈ`, `2d = dim Q`. -/
def symplecticOrientation (om : SymplecticForm E Q) {d : ℕ} (hd : 2 * d = finrank ℝ E) : TangentOrientation 𝓘(ℝ, E) Q (2 * d) := fun q =>
  (rayOfNeZero ℝ (valueAt (symplecticPower om d).1 q).toAlternatingMap (symplecticPower_ne_zero om q hd) : Orientation ℝ E (Fin (2 * d)))

lemma basis_orientation_eq_ray_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (b : Basis (Fin n) ℝ V) {f : V [⋀^Fin n]→ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    b.orientation = rayOfNeZero ℝ f hf ↔ 0 < f b := by
  have hfb : f b ≠ 0 := fun h => hf (by rw [f.eq_smul_basis_det b, h, zero_smul])
  have e : f = f b • b.det := f.eq_smul_basis_det b
  rw [Basis.orientation, ray_eq_iff]
  constructor
  · intro h
    rw [e] at h
    exact (sameRay_smul_right_iff_of_ne b.det_ne_zero hfb).1 h
  · intro h
    rw [e]
    exact SameRay.sameRay_pos_smul_right _ h

/-- **A basis is positive iff `ωᵈ` is positive on it.** -/
theorem orientation_eq_symplecticOrientation_iff {d : ℕ} (hd : 2 * d = finrank ℝ E) (q : Q) (b : Basis (Fin (2 * d)) ℝ E) :
    b.orientation = tangentOrToModel (symplecticOrientation om hd q) ↔ 0 < valueAt (symplecticPower om d).1 q b :=
  basis_orientation_eq_ray_iff b _

/-- **The orientation by `ω` belongs to the form `ωᵈ`.** -/
theorem orientedByForm_symplecticPower (om : SymplecticForm E Q) {d : ℕ} (hd : 2 * d = finrank ℝ E) :
    OrientedByForm (symplecticOrientation om hd) (symplecticPower om d).1 where
  smooth := (symplecticPower om d).2
  pos q b hb := (orientation_eq_symplecticOrientation_iff hd q b).1 hb

/-- **For every compatible `J` the orientation by `ω` is the complex orientation**: a family of tangent vectors is a positive basis iff it is linearly
independent and its wedge lies in the ray of `c₁ ∧ Jc₁ ∧ … ∧ c_d ∧ Jc_d` for complex bases `c`. -/
theorem isPositiveBasis_symplecticOrientation_iff (hJ : IsCompatible om J) (q : Q) (hJq : (J.J q : E →L[ℝ] E).toLinearMap * (J.J q : E →L[ℝ] E).toLinearMap = -1)
    {d : ℕ} (hd : 2 * d = finrank ℝ E) (w : Fin (2 * d) → E) :
    IsPositiveBasis (tangentOrToModel (symplecticOrientation om hd q)) w ↔
      ∃ hw : LinearIndependent ℝ w, rayOfNeZero ℝ (wedge w hd) ((wedge_ne_zero_iff hd).2 hw) = p1orcRay (J.J q : E →L[ℝ] E).toLinearMap hJq := by
  obtain ⟨c, hc⟩ := exists_complexBasis J q hd
  have hpos := symplecticPower_pos hJ q hc
  have hli := (linearIndependent_p1orcRe_iff c).1 hc.li
  obtain ⟨u, hu⟩ : ∃ u : Basis (Fin (2 * d)) ℝ E, ⇑u = realFamily (J.J q : E →L[ℝ] E).toLinearMap c :=
    ⟨basisOfLinearIndependentOfCardEqFinrank' _ hli (by rw [Fintype.card_fin]; exact hd), coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _⟩
  have hray : p1orcRay (J.J q : E →L[ℝ] E).toLinearMap hJq = rayOfNeZero ℝ (wedge u hd) ((wedge_ne_zero_iff hd).2 u.linearIndependent) := by
    rw [p1orcRay_eq hJq hc, ray_eq_iff, wedge_p1orcRe c hc.2 hd, hu]
  have hval : ∀ w' : Fin (2 * d) → E, valueAt (symplecticPower om d).1 q w' = u.det w' * valueAt (symplecticPower om d).1 q u := fun w' => by
    have := congrArg (fun g : E [⋀^Fin (2 * d)]→ₗ[ℝ] ℝ => g w') (AlternatingMap.eq_smul_basis_det u (valueAt (symplecticPower om d).1 q).toAlternatingMap)
    simp only [AlternatingMap.smul_apply, smul_eq_mul] at this
    exact this.trans (mul_comm _ _)
  rw [← hu] at hpos
  -- both sides say `det_u w > 0`
  have hR : ∀ hw : LinearIndependent ℝ w, (rayOfNeZero ℝ (wedge w hd) ((wedge_ne_zero_iff hd).2 hw) = p1orcRay (J.J q : E →L[ℝ] E).toLinearMap hJq ↔ 0 < u.det w) := by
    intro hw
    have hne := (wedge_ne_zero_iff hd).2 u.linearIndependent
    have hw0 := (wedge_ne_zero_iff hd).2 hw
    have e := wedge_eq_det_smul' u w hd
    have hdet : u.det w ≠ 0 := fun h => hw0 (by rw [e, h, zero_smul])
    rw [hray, ray_eq_iff, e, SameRay.sameRay_comm]
    exact sameRay_smul_right_iff_of_ne hne hdet
  constructor
  · rintro ⟨b, rfl, hb⟩
    have := (orientation_eq_symplecticOrientation_iff hd q b).1 hb
    rw [hval] at this
    exact ⟨b.linearIndependent, (hR b.linearIndependent).2 (pos_of_mul_pos_left this hpos.le)⟩
  · rintro ⟨hw, h⟩
    refine ⟨basisOfLinearIndependentOfCardEqFinrank' w hw (by rw [Fintype.card_fin]; exact hd), coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _, ?_⟩
    rw [orientation_eq_symplecticOrientation_iff, coe_basisOfLinearIndependentOfCardEqFinrank', hval]
    exact mul_pos ((hR hw).1 h) hpos

/-! ## 5. The integral -/

/-- A basis of the model space, with indices in `Fin (2 d)`. -/
def halfBasis {d : ℕ} (hd : 2 * d = finrank ℝ E) : Basis (Fin (2 * d)) ℝ E := (Module.finBasis ℝ E).reindex (finCongr hd.symm)

/-- **`∫_Q η` over the closed symplectic manifold `(Q, ω)`** for a `2d`-form `η`, `2d = dim Q`; `Q` is oriented by `ω`. -/
def symplecticIntegral (om : SymplecticForm E Q) {d : ℕ} (hd : 2 * d = finrank ℝ E) (η : smoothForms 𝓘(ℝ, E) Q (2 * d)) : ℝ :=
  orientedIntegral (halfBasis hd) (symplecticOrientation om hd) η.1

/-- The integral does not depend on the basis of the model space. -/
theorem symplecticIntegral_eq (om : SymplecticForm E Q) {d : ℕ} (hd : 2 * d = finrank ℝ E) (h0 : 0 < d) (η : smoothForms 𝓘(ℝ, E) Q (2 * d))
    (b : Basis (Fin (2 * d)) ℝ E) : symplecticIntegral om hd η = orientedIntegral b (symplecticOrientation om hd) η.1 :=
  orientedIntegral_basis _ (orientedByForm_symplecticPower om hd) (by omega) η.2 b

/-- **`∫_Q ωᵈ > 0`.** -/
theorem symplecticIntegral_power_pos [Nonempty Q] (om : SymplecticForm E Q) {d : ℕ} (hd : 2 * d = finrank ℝ E) (h0 : 0 < d) :
    0 < symplecticIntegral om hd (symplecticPower om d) :=
  orientedIntegral_pos _ (orientedByForm_symplecticPower om hd) (by omega) (symplecticPower om d).2 (orientedByForm_symplecticPower om hd)


private lemma alternating_eq_zero {n : ℕ} (hn : n = finrank ℝ E) (f : E [⋀^Fin (n + 1)]→L[ℝ] ℝ) (v : Fin (n + 1) → E) : f v = 0 :=
  f.toAlternatingMap.map_linearDependent v fun h => by
    have := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at this; omega

/-- **Forms of the top degree are closed.** -/
theorem mem_closedForms_of_top {n : ℕ} (hn : n = finrank ℝ E) (τ : smoothForms 𝓘(ℝ, E) Q n) : τ ∈ closedForms 𝓘(ℝ, E) Q n :=
  LinearMap.mem_ker.2 (Subtype.ext (funext fun q => ContinuousAlternatingMap.ext fun v =>
    alternating_eq_zero hn (valueAt (extDerivₗ 𝓘(ℝ, E) Q n τ).1 q) v))

end Symplectic

end GWMemoir.General
