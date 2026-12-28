import SFT.Marked.SecondCompletion
import SFT.Invariance.PaperConjugation

/-!
# The powers of `ħ` for series with coefficients in a field

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2. The Weyl algebra there contains the powers `ħ^g`, `g ≥ 0`, and the variables `t_i` of closed forms. The integrals of closed forms are real numbers, so the coefficients lie in a field `𝕜` of characteristic `0`. This file treats all completions with the structure constants of the Weyl algebra together.

* `chi 𝕜 a`: the sign `(-1)^a` in `𝕜`.
* `IsWeyl V D`: the data `D` of a completion have the structure constants of `V`; `isWeyl_data`, `isWeyl_dataHat`, `isWeyl_dataP`: the three completions.
* `oGrade`, `oParity`, `oGe`, `oHT`: the parity, the series with the powers `ħ^h`, `h ≥ k`, only, and the elements `ħ^h T^A` of `D.over 𝕜`.
* `HasNoQ s f`: the letters `q_o`, `o ∈ s`, do not occur in `f`.
* **`oComm_mem`**: the graded commutator with an odd series has one more power of `ħ`.
* **`hbarPartOver`**: the algebra `W₊` of the series over `𝕜` with the powers `ħ^g`, `g ≥ 0`, only, in which `q_o`, `o ∈ s`, does not occur, with the properties which define the homology of `[H, ·]`. For the letters `t_i` of closed forms `s` is the set of these letters: the source has no partners of `t_i`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function
open scoped NNReal

/-! ## 1. The signs in `𝕜` -/

variable (𝕜 : Type*) [Field 𝕜]

/-- The sign `(-1)^a` in `𝕜`. -/
def chi (a : ZMod 2) : 𝕜 := (χ a : 𝕜)

@[simp] theorem chi_zero : chi 𝕜 0 = 1 := by simp [chi]
@[simp] theorem chi_one : chi 𝕜 1 = -1 := by simp [chi]

variable [CharZero 𝕜]

theorem chi_add (a b : ZMod 2) : chi 𝕜 (a + b) = chi 𝕜 a * chi 𝕜 b := by unfold chi; rw [χ_add]; push_cast; rfl
theorem chi_mul_self (a : ZMod 2) : chi 𝕜 a * chi 𝕜 a = 1 := χ_cast_mul_self a
theorem chi_ne_zero (a : ZMod 2) : chi 𝕜 a ≠ 0 := Rat.cast_ne_zero.2 (χ_ne_zero a)

/-- The rational numbers act on the series over `𝕜`. -/
instance instAlgebraRatOver {I : Type*} (D : ProductData I) : Algebra ℚ (D.over 𝕜) :=
  Algebra.ofModule (fun a f g => by rw [← Rat.cast_smul_eq_qsmul 𝕜, ← Rat.cast_smul_eq_qsmul 𝕜, smul_mul_assoc])
    (fun a f g => by rw [← Rat.cast_smul_eq_qsmul 𝕜, ← Rat.cast_smul_eq_qsmul 𝕜, mul_smul_comm])

/-! ## 2. Completions of the Weyl algebra -/

variable {O : Type*}

/-- **The data `D` have the structure constants of the Weyl algebra of `V`.** -/
structure IsWeyl (V : Vars O) (D : ProductData (Mon O)) : Prop where
  c : D.c = V.c
  one : D.one = 0
  red : D.red = {m | m.IsReduced V}

variable (V : Vars O)

theorem isWeyl_data : IsWeyl V V.data := ⟨rfl, rfl, rfl⟩
theorem isWeyl_dataHat (K : ℝ≥0) : IsWeyl V (V.dataHat K) := ⟨rfl, rfl, rfl⟩
theorem isWeyl_dataP (pol : Prop) : IsWeyl V (V.dataP pol) := ⟨rfl, rfl, rfl⟩

variable {V 𝕜} {D D' : ProductData (Mon O)}

/-- `(-1)^{|f|}` on homogeneous elements. -/
def oGrade (V : Vars O) (f : D.over 𝕜) : D.over 𝕜 := ⟨fun m => chi 𝕜 (V.mpar m) * f.1 m, D.adm_mono (fun _ hm => right_ne_zero_of_mul hm) f.2⟩

omit [CharZero 𝕜] in
theorem oGrade_apply (f : D.over 𝕜) (m : Mon O) : (oGrade V f).1 m = chi 𝕜 (V.mpar m) * f.1 m := rfl

theorem oGrade_oGrade (f : D.over 𝕜) : oGrade V (oGrade V f) = f := Subtype.ext (funext fun m => by
  rw [oGrade_apply, oGrade_apply, ← mul_assoc, chi_mul_self, one_mul])

theorem oGrade_mul (hD : IsWeyl V D) (f g : D.over 𝕜) : oGrade V (f * g) = oGrade V f * oGrade V g := by
  refine Subtype.ext (funext fun n => ?_)
  rw [oGrade_apply, ProductData.over_mul_apply, ProductData.over_mul_apply, ← smul_eq_mul, smul_finsum]
  refine finsum_congr fun p => ?_
  rw [oGrade_apply, oGrade_apply, smul_eq_mul]
  by_cases h : D.c p.1 p.2 n = 0
  · simp [h]
  · rw [mpar_of_c (V := V) (by rwa [← hD.c]), chi_add]; ring

theorem oGrade_one (hD : IsWeyl V D) : oGrade V (1 : D.over 𝕜) = 1 := by
  calc oGrade V (1 : D.over 𝕜) = oGrade V 1 * oGrade V (oGrade V 1) := by rw [oGrade_oGrade, mul_one]
    _ = oGrade V (1 * oGrade V 1) := (oGrade_mul hD _ _).symm
    _ = 1 := by rw [one_mul, oGrade_oGrade]

variable (𝕜) in
/-- **The parity.** -/
def oParity (hD : IsWeyl V D) : Parity (D.over 𝕜) where
  σ :=
    { toFun := oGrade V
      map_one' := oGrade_one hD
      map_mul' := oGrade_mul hD
      map_zero' := Subtype.ext (funext fun _ => mul_zero _)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => mul_add _ _ _) }
  invol := oGrade_oGrade

theorem oParity_σ (hD : IsWeyl V D) (f : D.over 𝕜) : (oParity 𝕜 hD).σ f = oGrade V f := rfl

/-- A monomial of a product. -/
theorem over_exists_of_mul_ne (hD : IsWeyl V D) {f g : D.over 𝕜} {n : Mon O} (h : (f * g).1 n ≠ 0) : ∃ m m', f.1 m ≠ 0 ∧ g.1 m' ≠ 0 ∧ V.c m m' n ≠ 0 := by
  obtain ⟨m, hm, m', hm', hc⟩ := ProductData.support_mulOver_subset (D := D) f.1 g.1 h
  exact ⟨m, m', hm, hm', hD.c ▸ hc⟩

omit [CharZero 𝕜] in
open Classical in
theorem over_cast_basis_apply [CharZero 𝕜] {m : Mon O} (hm : m ∈ D.red) (n : Mon O) : (D.cast 𝕜 (D.basis m)).1 n = if n = m then 1 else 0 := by
  rw [ProductData.cast_apply, ProductData.basis_apply hm]
  split_ifs <;> simp

/-- The product has the same coefficients in all completions with the same structure constants. -/
theorem over_mul_val_congr (hD : D.c = D'.c) {f g : D.over 𝕜} {f' g' : D'.over 𝕜} (hf : f.1 = f'.1) (hg : g.1 = g'.1) : (f * g).1 = (f' * g').1 := by
  funext n
  rw [ProductData.over_mul_apply, ProductData.over_mul_apply, hf, hg, hD]

/-! ## 3. The powers of `ħ` -/

variable (D 𝕜) in
/-- **The series with the powers `ħ^h`, `h ≥ k`, only.** -/
def oGe (k : ℤ) : Submodule 𝕜 (D.over 𝕜) where
  carrier := {f | ∀ m, f.1 m ≠ 0 → k ≤ m.h}
  add_mem' {f g} hf hg m hm := by
    by_contra h
    exact hm ((congrArg₂ (· + ·) (not_not.1 (mt (hf m) h)) (not_not.1 (mt (hg m) h))).trans (add_zero _))
  zero_mem' _ hm := absurd rfl hm
  smul_mem' a f hf m hm := hf m (right_ne_zero_of_mul (a := a) hm)

omit [CharZero 𝕜] in
theorem mem_oGe {k : ℤ} {f : D.over 𝕜} : f ∈ oGe 𝕜 D k ↔ ∀ m, f.1 m ≠ 0 → k ≤ m.h := Iff.rfl

omit [CharZero 𝕜] in
theorem oGe_anti {j k : ℤ} (h : j ≤ k) : oGe 𝕜 D k ≤ oGe 𝕜 D j := fun _ hf m hm => h.trans (hf m hm)

theorem oGe_mul (hD : IsWeyl V D) {j k : ℤ} {f g : D.over 𝕜} (hf : f ∈ oGe 𝕜 D j) (hg : g ∈ oGe 𝕜 D k) : f * g ∈ oGe 𝕜 D (j + k) := fun n hn => by
  obtain ⟨m, m', h1, h2, h3⟩ := over_exists_of_mul_ne hD hn
  have := hf m h1
  have := hg m' h2
  have := Vars.c_le h3
  omega

omit [CharZero 𝕜] in
theorem oGrade_mem_oGe {k : ℤ} {f : D.over 𝕜} (hf : f ∈ oGe 𝕜 D k) : oGrade V f ∈ oGe 𝕜 D k := fun m hm => hf m (right_ne_zero_of_mul hm)

/-- **The graded commutator with an odd series has one more power of `ħ`.** -/
theorem oComm_mem (hD : IsWeyl V D) {j k : ℤ} {H f : D.over 𝕜} (odd : oGrade V H = -H) (hH : H ∈ oGe 𝕜 D j) (hf : f ∈ oGe 𝕜 D k) : H * f - oGrade V f * H ∈ oGe 𝕜 D (j + k + 1) := fun n hn => by
  by_contra h
  refine hn (sub_eq_zero.2 ?_)
  rw [ProductData.over_mul_apply, ProductData.over_mul_apply, ← finsum_comp_equiv (Equiv.prodComm (Mon O) (Mon O)) (f := fun p : Mon O × Mon O => (oGrade V f).1 p.1 * H.1 p.2 * _)]
  refine finsum_congr fun p => ?_
  change _ = chi 𝕜 (V.mpar p.2) * f.1 p.2 * H.1 p.1 * (D.c p.2 p.1 n : 𝕜)
  by_cases h1 : H.1 p.1 = 0
  · simp [h1]
  by_cases h2 : f.1 p.2 = 0
  · simp [h2]
  have h3 : V.mpar p.1 = 1 := by
    have h4 : chi 𝕜 (V.mpar p.1) * H.1 p.1 = -(H.1 p.1) := congrArg (fun f : D.over 𝕜 => f.1 p.1) odd
    obtain e | e := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (V.mpar p.1)
    · rw [e, chi_zero, one_mul] at h4
      exact absurd (self_eq_neg.1 h4) h1
    · exact e
  have := hH _ h1
  have := hf _ h2
  rw [hD.c, Vars.c_swap (show n.h ≤ p.1.h + p.2.h by omega), h3, one_mul]
  unfold chi; push_cast; ring

variable (D 𝕜) in
/-- The element `ħ^h T^A`. -/
def oHT (h : ℤ) (A : ℝ) : D.over 𝕜 := D.cast 𝕜 (D.basis ⟨0, 0, h, A⟩)

theorem IsWeyl.red_hT (hD : IsWeyl V D) (h : ℤ) (A : ℝ) : (⟨0, 0, h, A⟩ : Mon O) ∈ D.red := by rw [hD.red]; exact Weyl.red_hT h A

open Classical in
theorem oHT_apply (hD : IsWeyl V D) (h : ℤ) (A : ℝ) (n : Mon O) : (oHT 𝕜 D h A).1 n = if n = ⟨0, 0, h, A⟩ then 1 else 0 := over_cast_basis_apply (hD.red_hT h A) n

theorem oHT_ne (hD : IsWeyl V D) {h : ℤ} {A : ℝ} {n : Mon O} (hn : (oHT 𝕜 D h A).1 n ≠ 0) : n = ⟨0, 0, h, A⟩ := by
  classical
  rw [oHT_apply hD] at hn
  exact (ite_ne_right_iff.1 hn).1

theorem oHT_comm (hD : IsWeyl V D) (h : ℤ) (A : ℝ) (f : D.over 𝕜) : oHT 𝕜 D h A * f = f * oHT 𝕜 D h A := Subtype.ext (funext fun n => by
  rw [ProductData.over_mul_apply, ProductData.over_mul_apply, ← finsum_comp_equiv (Equiv.prodComm (Mon O) (Mon O)) (f := fun p : Mon O × Mon O => f.1 p.1 * _ * _)]
  refine finsum_congr fun p => ?_
  change _ = f.1 p.2 * (oHT 𝕜 D h A).1 p.1 * (D.c p.2 p.1 n : 𝕜)
  by_cases h1 : (oHT 𝕜 D h A).1 p.1 = 0
  · simp [h1]
  · rw [oHT_ne hD h1, hD.c, Vars.c_hT]; ring)

theorem oHT_val (hD : IsWeyl V D) (hD' : IsWeyl V D') (h : ℤ) (A : ℝ) : (oHT 𝕜 D h A).1 = (oHT 𝕜 D' h A).1 := by
  classical
  funext n
  rw [oHT_apply hD, oHT_apply hD']

theorem oHT_mul (hD : IsWeyl V D) (h h' : ℤ) (A A' : ℝ) : oHT 𝕜 D h A * oHT 𝕜 D h' A' = oHT 𝕜 D (h + h') (A + A') := Subtype.ext <| by
  rw [over_mul_val_congr hD.c (oHT_val hD (isWeyl_data V) h A) (oHT_val hD (isWeyl_data V) h' A'), oHT_val hD (isWeyl_data V), oHT, oHT, ← map_mul]
  exact congrArg (fun f : W V => (V.data.cast 𝕜 f).1) (mon_central_mul h h' A A')

theorem oHT_zero (hD : IsWeyl V D) : oHT 𝕜 D 0 0 = 1 := by
  rw [← map_one (D.cast 𝕜)]
  change D.cast 𝕜 (D.basis 0) = D.cast 𝕜 (D.basis D.one)
  rw [hD.one]

theorem oGrade_oHT (hD : IsWeyl V D) (h : ℤ) (A : ℝ) : oGrade V (oHT 𝕜 D h A) = oHT 𝕜 D h A := Subtype.ext (funext fun n => by
  rw [oGrade_apply]
  by_cases h1 : (oHT 𝕜 D h A).1 n = 0
  · rw [h1, mul_zero]
  · rw [oHT_ne hD h1, show V.mpar ⟨0, 0, h, A⟩ = 0 by simp [Vars.mpar], chi_zero, one_mul])

theorem oHT_mem_oGe (hD : IsWeyl V D) {k h : ℤ} (hk : k ≤ h) (A : ℝ) : oHT 𝕜 D h A ∈ oGe 𝕜 D k := fun m hm => by rw [oHT_ne hD hm]; exact hk

/-! ## 4. The algebra `W₊` -/

/-- **The letters `q_o`, `o ∈ s`, do not occur in `f`.** -/
def HasNoQ (s : Set O) (f : D.over 𝕜) : Prop := ∀ m, f.1 m ≠ 0 → ∀ o ∈ s, m.q o = 0

variable {s : Set O}

theorem HasNoQ.mul (hD : IsWeyl V D) {f g : D.over 𝕜} (hf : HasNoQ s f) (hg : HasNoQ s g) : HasNoQ s (f * g) := fun n h o ho => by
  obtain ⟨m, m', h1, h2, h3⟩ := over_exists_of_mul_ne hD h
  obtain ⟨Z, h3, -⟩ := Vars.exists_contraction h3
  have h4 := congrArg (fun q : O →₀ ℕ => q o) h3
  simp only [Finsupp.add_apply, hf _ h1 o ho, hg _ h2 o ho] at h4
  omega

omit [CharZero 𝕜] in
theorem HasNoQ.add {f g : D.over 𝕜} (hf : HasNoQ s f) (hg : HasNoQ s g) : HasNoQ s (f + g) := fun m h o ho => by
  by_cases h1 : f.1 m = 0
  · refine hg m (fun h2 => h ?_) o ho
    change f.1 m + g.1 m = 0
    rw [h1, h2, add_zero]
  · exact hf m h1 o ho

omit [CharZero 𝕜] in
theorem HasNoQ.neg {f : D.over 𝕜} (hf : HasNoQ s f) : HasNoQ s (-f) := fun m h => hf m fun h1 => h (by change -(f.1 m) = 0; rw [h1, neg_zero])

omit [CharZero 𝕜] in
theorem HasNoQ.sub {f g : D.over 𝕜} (hf : HasNoQ s f) (hg : HasNoQ s g) : HasNoQ s (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

omit [CharZero 𝕜] in
theorem HasNoQ.smul {f : D.over 𝕜} (hf : HasNoQ s f) (a : 𝕜) : HasNoQ s (a • f) := fun m h => hf m (right_ne_zero_of_mul (a := a) h)

omit [CharZero 𝕜] in
theorem HasNoQ.grade {f : D.over 𝕜} (hf : HasNoQ s f) : HasNoQ s (oGrade V f) := fun m h => hf m (right_ne_zero_of_mul h)

theorem hasNoQ_oHT (hD : IsWeyl V D) (h : ℤ) (A : ℝ) : HasNoQ s (oHT 𝕜 D h A) := fun m hm o _ => by rw [oHT_ne hD hm]; rfl

theorem hasNoQ_one (hD : IsWeyl V D) : HasNoQ s (1 : D.over 𝕜) := oHT_zero (𝕜 := 𝕜) hD ▸ hasNoQ_oHT hD 0 0

omit [CharZero 𝕜] in
theorem hasNoQ_empty (f : D.over 𝕜) : HasNoQ ∅ f := fun _ _ _ h => h.elim

variable (𝕜 s) in
/-- **The algebra `W₊`**: the series with the powers `ħ^g`, `g ≥ 0`, only, in which the letters `q_o`, `o ∈ s`, do not occur. -/
def posOver (hD : IsWeyl V D) : Subalgebra ℚ (D.over 𝕜) where
  carrier := {f | f ∈ oGe 𝕜 D 0 ∧ HasNoQ s f}
  mul_mem' hf hg := ⟨oGe_mul hD hf.1 hg.1, hf.2.mul hD hg.2⟩
  add_mem' hf hg := ⟨(oGe 𝕜 D 0).add_mem hf.1 hg.1, hf.2.add hg.2⟩
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one, ← oHT_zero hD, ← Rat.cast_smul_eq_qsmul 𝕜]
    exact ⟨(oGe 𝕜 D 0).smul_mem _ (oHT_mem_oGe hD le_rfl 0), (hasNoQ_oHT hD 0 0).smul _⟩

theorem mem_posOver (hD : IsWeyl V D) {f : D.over 𝕜} : f ∈ posOver 𝕜 s hD ↔ f ∈ oGe 𝕜 D 0 ∧ HasNoQ s f := Iff.rfl

/-- The condition on a Hamiltonian: it lies in `ħ⁻¹ W₊`. -/
theorem oħ_mul_mem_iff (hD : IsWeyl V D) {f : D.over 𝕜} : oHT 𝕜 D 1 0 * f ∈ posOver 𝕜 s hD ↔ f ∈ oGe 𝕜 D (-1) ∧ HasNoQ s f := by
  refine ⟨fun h => ?_, fun h => ⟨oGe_mul hD (oHT_mem_oGe hD le_rfl 0) h.1, (hasNoQ_oHT hD 1 0).mul hD h.2⟩⟩
  have h1 := oGe_mul hD (oHT_mem_oGe (𝕜 := 𝕜) hD (le_refl (-1)) 0) h.1
  have h2 := (hasNoQ_oHT (𝕜 := 𝕜) (s := s) hD (-1) 0).mul hD h.2
  have h3 : oHT 𝕜 D (-1) 0 * (oHT 𝕜 D 1 0 * f) = f := by
    rw [← mul_assoc, oHT_mul hD, show (-1 : ℤ) + 1 = 0 by ring, add_zero, oHT_zero hD, one_mul]
  rw [h3] at h1 h2
  exact ⟨h1, h2⟩

variable (𝕜 s) in
/-- **`W₊` over `𝕜`, with the properties which define the homology of `[H, ·]`.** -/
def hbarPartOver (hD : IsWeyl V D) : HbarPart (oParity 𝕜 hD) where
  pos := posOver 𝕜 s hD
  hT :=
    { toFun := fun x => oHT 𝕜 D x.toAdd.1 x.toAdd.2
      map_one' := oHT_zero hD
      map_mul' := fun x y => by rw [oHT_mul hD]; congr 1 }
  hT_mem x := ⟨oHT_mem_oGe hD (Int.natCast_nonneg _) _, hasNoQ_oHT hD _ _⟩
  hT_comm x f := oHT_comm hD _ _ f
  hT_even x := oGrade_oHT hD _ _
  ħinv := oHT 𝕜 D (-1) 0
  ħinv_mul := by
    change oHT 𝕜 D (-1) 0 * oHT 𝕜 D ((1 : ℕ) : ℤ) 0 = 1
    rw [oHT_mul hD, ← oHT_zero hD]; norm_num
  σ_mem hf := ⟨oGrade_mem_oGe hf.1, hf.2.grade⟩
  comm_mem {H f} odd hH hf := by
    obtain ⟨h1, h2⟩ := (oħ_mul_mem_iff hD).1 hH
    exact ⟨oComm_mem hD odd h1 hf.1, (h2.mul hD hf.2).sub (hf.2.grade.mul hD h2)⟩

end SFT.Weyl
