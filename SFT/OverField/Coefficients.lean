import SFT.OverField.Powers

/-!
# The variables of closed forms as coefficients

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2, 2.4. With marked points the Hamiltonian contains the variables `t_i` of closed forms. They commute in the graded sense with all elements of the Weyl algebra, so the homology of `[H, ·]` is an algebra over the series in `t_i`, `ħ` and `T`, and an isomorphism of such homologies should be linear over them. In this file the variables `t_i` are letters `p_o`, `o ∈ s`, whose partners `q_o` do not occur.

* `IsCoeff s z`: `z` is a series in the letters `p_o`, `o ∈ s`, in `ħ` and in `T`.
* `IsCoeff.even_mul`, `IsCoeff.odd_mul`, **`IsCoeff.mul_of_odd`**: these series commute in the graded sense with the series without the letters `q_o`, `o ∈ s`.
* **`HbarHam.IsoOverCoeff`**: the homologies of two Hamiltonians are isomorphic as algebras over these series, with the parity. **`HbarHam.isoOverCoeff_of_conj`**: an even unit `U` with `H₀ U = U H₁`, whose conjugation preserves `W₊`, gives such an isomorphism.
* **`HbarHam.subCoeff`**: an odd series `z` in the coefficients can be subtracted from a Hamiltonian; `HbarHam.subCoeff_iso`: the differential and the homology do not change. This applies to the contribution of the constant curves.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function
open scoped NNReal

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {O : Type*} {V : Vars O} {D : ProductData (Mon O)} {s : Set O}

/-! ## 1. Series in the coefficients -/

/-- **A series in the letters `p_o`, `o ∈ s`, in `ħ` and in `T`.** -/
def IsCoeff (s : Set O) (z : D.over 𝕜) : Prop := ∀ m, z.1 m ≠ 0 → m.q = 0 ∧ ∀ o, m.p o ≠ 0 → o ∈ s

omit [CharZero 𝕜] in
theorem IsCoeff.hasNoQ {z : D.over 𝕜} (hz : IsCoeff s z) : HasNoQ s z := fun m hm o _ => by rw [(hz m hm).1]; rfl

theorem isCoeff_oHT (hD : IsWeyl V D) (h : ℤ) (A : ℝ) : IsCoeff s (oHT 𝕜 D h A) := fun m hm => by
  rw [oHT_ne hD hm]; exact ⟨rfl, fun o ho => absurd rfl ho⟩

theorem mpar_of_oGrade {f : D.over 𝕜} (h : oGrade V f = f) {m : Mon O} (hm : f.1 m ≠ 0) : V.mpar m = 0 := by
  have h1 : chi 𝕜 (V.mpar m) * f.1 m = f.1 m := congrArg (fun f : D.over 𝕜 => f.1 m) h
  obtain e | e := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (V.mpar m)
  · exact e
  · rw [e, chi_one, neg_one_mul] at h1
    exact absurd (neg_eq_self.1 h1) hm

theorem mpar_of_oGrade_neg {f : D.over 𝕜} (h : oGrade V f = -f) {m : Mon O} (hm : f.1 m ≠ 0) : V.mpar m = 1 := by
  have h1 : chi 𝕜 (V.mpar m) * f.1 m = -f.1 m := congrArg (fun f : D.over 𝕜 => f.1 m) h
  obtain e | e := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (V.mpar m)
  · rw [e, chi_zero, one_mul] at h1
    exact absurd (self_eq_neg.1 h1) hm
  · exact e

/-- The coefficients of `f z`, with the factors exchanged. -/
theorem IsCoeff.mul_apply (hD : IsWeyl V D) {z f : D.over 𝕜} (hz : IsCoeff s z) (hf : HasNoQ s f) (n : Mon O) :
    (f * z).1 n = ∑ᶠ p : Mon O × Mon O, chi 𝕜 (V.mpar p.1 * V.mpar p.2) * z.1 p.1 * f.1 p.2 * (D.c p.1 p.2 n : 𝕜) := by
  rw [ProductData.over_mul_apply, ← finsum_comp_equiv (Equiv.prodComm (Mon O) (Mon O))]
  refine finsum_congr fun p => ?_
  change f.1 p.2 * z.1 p.1 * (D.c p.2 p.1 n : 𝕜) = _
  by_cases h1 : z.1 p.1 = 0
  · simp [h1]
  by_cases h2 : f.1 p.2 = 0
  · simp [h2]
  obtain ⟨g1, g2⟩ := hz _ h1
  rw [hD.c, c_swap g1 (fun o ho => hf _ h2 o (g2 o ho)) n, Rat.cast_mul]
  change _ = _ * _ * _ * (chi 𝕜 _ * _)
  linear_combination (-(f.1 p.2 * z.1 p.1 * (V.c p.2 p.1 n : 𝕜))) * chi_mul_self 𝕜 (V.mpar p.1 * V.mpar p.2)

/-- An even series without the letters `q_o`, `o ∈ s`, commutes with the coefficients. -/
theorem IsCoeff.even_mul (hD : IsWeyl V D) {z f : D.over 𝕜} (hz : IsCoeff s z) (hf : HasNoQ s f) (he : oGrade V f = f) : f * z = z * f := Subtype.ext (funext fun n => by
  rw [hz.mul_apply hD hf, ProductData.over_mul_apply]
  refine finsum_congr fun p => ?_
  by_cases h2 : f.1 p.2 = 0
  · simp [h2]
  · rw [mpar_of_oGrade he h2, mul_zero, chi_zero, one_mul])

/-- An odd series without the letters `q_o`, `o ∈ s`, commutes in the graded sense with the coefficients. -/
theorem IsCoeff.odd_mul (hD : IsWeyl V D) {z f : D.over 𝕜} (hz : IsCoeff s z) (hf : HasNoQ s f) (ho : oGrade V f = -f) : f * z = oGrade V z * f := Subtype.ext (funext fun n => by
  rw [hz.mul_apply hD hf, ProductData.over_mul_apply]
  refine finsum_congr fun p => ?_
  rw [oGrade_apply]
  by_cases h2 : f.1 p.2 = 0
  · simp [h2]
  · rw [mpar_of_oGrade_neg ho h2, mul_one])

/-- **An odd series in the coefficients commutes in the graded sense** with all series without the letters `q_o`, `o ∈ s`. -/
theorem IsCoeff.mul_of_odd (hD : IsWeyl V D) {z f : D.over 𝕜} (hz : IsCoeff s z) (ho : oGrade V z = -z) (hf : HasNoQ s f) : z * f = oGrade V f * z := Subtype.ext (funext fun n => by
  rw [hz.mul_apply hD hf.grade, ProductData.over_mul_apply]
  refine finsum_congr fun p => ?_
  rw [oGrade_apply]
  by_cases h1 : z.1 p.1 = 0
  · simp [h1]
  · rw [mpar_of_oGrade_neg ho h1, one_mul]
    linear_combination (-(z.1 p.1 * f.1 p.2 * (D.c p.1 p.2 n : 𝕜))) * chi_mul_self 𝕜 (V.mpar p.2))

/-- The square of an odd series in the coefficients is `0`. -/
theorem IsCoeff.mul_self (hD : IsWeyl V D) {z : D.over 𝕜} (hz : IsCoeff s z) (ho : oGrade V z = -z) : z * z = 0 := by
  have h := hz.mul_of_odd hD ho hz.hasNoQ
  rw [ho, neg_mul] at h
  exact Subtype.ext (funext fun n => self_eq_neg.1 (congrArg (fun f : D.over 𝕜 => f.1 n) h))

/-! ## 2. The homology as an algebra over the coefficients -/

namespace HbarHam

variable {hD : IsWeyl V D} (h h₀ h₁ : HbarHam (hbarPartOver 𝕜 s hD))

theorem hasNoQ_H : HasNoQ s h.H := ((oħ_mul_mem_iff hD).1 h.mem).2
theorem H_mem_oGe : h.H ∈ oGe 𝕜 D (-1) := ((oħ_mul_mem_iff hD).1 h.mem).1

/-- **The series in the coefficients are cocycles.** -/
theorem coeff_mem_cocycles {z : (hbarPartOver 𝕜 s hD).pos} (hz : IsCoeff s z.1) : z ∈ h.oddDer.cocycles := by
  refine Subtype.ext ?_
  change h.H * z.1 - oGrade V z.1 * h.H = 0
  rw [hz.odd_mul hD h.hasNoQ_H h.odd, sub_self]

/-- The class of a series in the coefficients. -/
def coeffCls (z : (hbarPartOver 𝕜 s hD).pos) (hz : IsCoeff s z.1) : h.hbarHomology := h.cls ⟨z, h.coeff_mem_cocycles hz⟩

/-- **The homologies are isomorphic as algebras over the coefficients**: there is an isomorphism of algebras over `HbarT`, the polynomials in `ħ` with real powers of `T`, which preserves the parity and maps the class of each series in the letters `p_o`, `o ∈ s`, in `ħ` and in `T` to the class of the same series. -/
def IsoOverCoeff : Prop :=
  ∃ φ : h₀.hbarHomology ≃ₐ[HbarT] h₁.hbarHomology, (∀ x, φ (h₀.hbarHomologyParity.σ x) = h₁.hbarHomologyParity.σ (φ x)) ∧ ∀ z hz, φ (h₀.coeffCls z hz) = h₁.coeffCls z hz

variable {h h₀ h₁}

theorem IsoOverCoeff.isoOverHbar (r : IsoOverCoeff h₀ h₁) : h₀.IsoOverHbar h₁ := let ⟨φ, h, _⟩ := r; ⟨φ, h⟩

/-- The isomorphism is linear over the coefficients. -/
theorem IsoOverCoeff.exists_linear (r : IsoOverCoeff h₀ h₁) : ∃ φ : h₀.hbarHomology ≃ₐ[HbarT] h₁.hbarHomology, ∀ z hz x, φ (h₀.coeffCls z hz * x) = h₁.coeffCls z hz * φ x :=
  let ⟨φ, _, h⟩ := r
  ⟨φ, fun z hz x => by rw [map_mul, h]⟩

theorem IsoOverCoeff.refl : IsoOverCoeff h₀ h₀ := ⟨AlgEquiv.refl, fun _ => rfl, fun _ _ => rfl⟩

theorem IsoOverCoeff.symm (r : IsoOverCoeff h₀ h₁) : IsoOverCoeff h₁ h₀ := by
  obtain ⟨φ, h1, h2⟩ := r
  refine ⟨φ.symm, fun x => ?_, fun z hz => ?_⟩
  · rw [AlgEquiv.symm_apply_eq, h1, AlgEquiv.apply_symm_apply]
  · rw [AlgEquiv.symm_apply_eq, h2]

theorem IsoOverCoeff.trans {h₂ : HbarHam (hbarPartOver 𝕜 s hD)} (r : IsoOverCoeff h₀ h₁) (r' : IsoOverCoeff h₁ h₂) : IsoOverCoeff h₀ h₂ := by
  obtain ⟨φ, h1, h2⟩ := r
  obtain ⟨ψ, h3, h4⟩ := r'
  exact ⟨φ.trans ψ, fun x => by rw [AlgEquiv.trans_apply, h1, h3, AlgEquiv.trans_apply], fun z hz => by rw [AlgEquiv.trans_apply, h2, h4]⟩

/-- **An even unit `U` with `H₀ U = U H₁`** without the letters `q_o`, `o ∈ s`, whose conjugation preserves `W₊`, gives an isomorphism of the homologies over the coefficients. -/
theorem isoOverCoeff_of_conj {U : (D.over 𝕜)ˣ} (hU : ∀ f, conj U f ∈ posOver 𝕜 s hD ↔ f ∈ posOver 𝕜 s hD) (hs : HasNoQ s U.1) (i : Intertwines h₀.toHam h₁.toHam U) : IsoOverCoeff h₀ h₁ := by
  refine ⟨equivOfConj hU i, OddDer.homologyEquiv_parity h₀.oddDer h₁.oddDer ((hbarPartOver 𝕜 s hD).conjPos hU) (conjPos_D hU i) (fun f => Subtype.ext (i.conj_σ f.1).symm), fun z hz => ?_⟩
  refine OddDer.homologyEquiv_cls _ _ ((hbarPartOver 𝕜 s hD).conjPos hU) (conjPos_D hU i) ⟨z, h₀.coeff_mem_cocycles hz⟩ ⟨z, h₁.coeff_mem_cocycles hz⟩ (Subtype.ext ?_)
  change ↑U⁻¹ * z.1 * U.1 = z.1
  rw [mul_assoc, ← hz.even_mul hD hs i.even, Units.inv_mul_cancel_left]

/-- The conjugation preserves `W₊` if it preserves the condition on the powers of `ħ` and the letters `q_o`, `o ∈ s`, do not occur in `U` and `U⁻¹`. -/
theorem conj_mem_posOver_iff {U : (D.over 𝕜)ˣ} (h1 : HasNoQ s U.1) (h2 : HasNoQ s (U⁻¹).1) (h3 : ∀ f, conj U f ∈ oGe 𝕜 D 0 ↔ f ∈ oGe 𝕜 D 0) (f : D.over 𝕜) :
    conj U f ∈ posOver 𝕜 s hD ↔ f ∈ posOver 𝕜 s hD := by
  refine and_congr (h3 f) ⟨fun h => ?_, fun h => ?_⟩
  · have h4 := (h1.mul hD h).mul hD h2
    rwa [conj_apply, mul_assoc, mul_assoc, mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left] at h4
  · rw [conj_apply]
    exact (h2.mul hD h).mul hD h1

/-! ## 3. An odd series in the coefficients can be split off -/

/-- **The Hamiltonian `H - z`** for an odd series `z ∈ ħ⁻¹ W₊` in the coefficients. -/
def subCoeff (h : HbarHam (hbarPartOver 𝕜 s hD)) (z : D.over 𝕜) (hz : IsCoeff s z) (ho : oGrade V z = -z) (hz' : z ∈ oGe 𝕜 D (-1)) : HbarHam (hbarPartOver 𝕜 s hD) where
  H := h.H - z
  odd := by rw [map_sub, h.odd, show (oParity 𝕜 hD).σ z = -z from ho]; abel
  sq := by
    have e := hz.odd_mul hD h.hasNoQ_H h.odd
    rw [ho, neg_mul] at e
    rw [sub_mul, mul_sub, mul_sub, h.sq, hz.mul_self hD ho, e]; abel
  mem := (oħ_mul_mem_iff hD).2 ⟨(oGe 𝕜 D (-1)).sub_mem h.H_mem_oGe hz', h.hasNoQ_H.sub hz.hasNoQ⟩

/-- **`H - z` has the same differential as `H`**, hence the same homology. -/
theorem subCoeff_D (h : HbarHam (hbarPartOver 𝕜 s hD)) {z : D.over 𝕜} (hz : IsCoeff s z) (ho : oGrade V z = -z) (hz' : z ∈ oGe 𝕜 D (-1)) (f : (hbarPartOver 𝕜 s hD).pos) :
    (h.subCoeff z hz ho hz').D f = h.D f := by
  refine Subtype.ext ?_
  change (h.H - z) * f.1 - oGrade V f.1 * (h.H - z) = h.H * f.1 - oGrade V f.1 * h.H
  rw [sub_mul, mul_sub, hz.mul_of_odd hD ho f.2.2]; abel

theorem subCoeff_iso (h : HbarHam (hbarPartOver 𝕜 s hD)) {z : D.over 𝕜} (hz : IsCoeff s z) (ho : oGrade V z = -z) (hz' : z ∈ oGe 𝕜 D (-1)) : IsoOverCoeff h (h.subCoeff z hz ho hz') := by
  have e : ∀ f, RingEquiv.refl _ (h.oddDer.D f) = (h.subCoeff z hz ho hz').oddDer.D (RingEquiv.refl _ f) := fun f => (h.subCoeff_D hz ho hz' f).symm
  exact ⟨AlgEquiv.ofRingEquiv (f := (h.oddDer.homologyEquiv (h.subCoeff z hz ho hz').oddDer (RingEquiv.refl _) e : h.hbarHomology ≃+* (h.subCoeff z hz ho hz').hbarHomology)) fun r =>
      OddDer.homologyEquiv_cls _ _ _ e ⟨_, h.D_scalar r⟩ ⟨_, (h.subCoeff z hz ho hz').D_scalar r⟩ rfl,
    OddDer.homologyEquiv_parity _ _ _ e fun _ => rfl,
    fun w hw => OddDer.homologyEquiv_cls _ _ _ e ⟨w, h.coeff_mem_cocycles hw⟩ ⟨w, (h.subCoeff z hz ho hz').coeff_mem_cocycles hw⟩ rfl⟩

end HbarHam

end SFT.Weyl
