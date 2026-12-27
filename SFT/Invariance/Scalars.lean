import SFT.Invariance.CompletedHat
import SFT.Invariance.Conjugation

/-!
# Linearity over `ħ` and `T`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 to 2.6.

* `conj_of_mem_center`: a conjugation is the identity on the center. **`Intertwines.homologyEquiv_mul_of_mem_center`**: the isomorphism of the homology rings is linear over the even central elements;
* **`WHat.hT h A`**: the monomial `ħ^h T^A` in the second completion; `WHat.hT_mem_center`, `WHat.parityHat_hT`: it is central and even;
* **`Intertwines.homologyEquiv_hT_mul`**: the isomorphism of the homology rings is linear over the powers of `ħ` and of `T`; `Ham.IsoOverHT`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open scoped NNReal

section Center

variable {A : Type*} [Ring A] {π : Parity A}

theorem conj_of_mem_center (U : Aˣ) {z : A} (hz : z ∈ Subring.center A) : conj U z = z := by
  rw [conj_apply, mul_assoc, ← Subring.mem_center_iff.1 hz, ← mul_assoc, Units.inv_mul, one_mul]

/-- An even central element is a cocycle. -/
theorem Ham.mem_cocycles_of_center (h : Ham π) {z : A} (hz : z ∈ Subring.center A) (hσ : π.σ z = z) : z ∈ h.cocycles := by
  rw [Ham.mem_cocycles, Ham.D_apply, hσ, Subring.mem_center_iff.1 hz, sub_self]

/-- **The isomorphism of the homology rings is linear over the even central elements.** -/
theorem Intertwines.homologyEquiv_mul_of_mem_center {h₀ h₁ : Ham π} {U : Aˣ} (i : Intertwines h₀ h₁ U) {z : A} (hz : z ∈ Subring.center A) (hσ : π.σ z = z) (x : h₀.homology) :
    i.homologyEquiv (h₀.cls ⟨z, h₀.mem_cocycles_of_center hz hσ⟩ * x) = h₁.cls ⟨z, h₁.mem_cocycles_of_center hz hσ⟩ * i.homologyEquiv x := by
  rw [map_mul, i.homologyEquiv_cls]
  exact congrArg (fun y => h₁.cls y * _) (Subtype.ext (conj_of_mem_center U hz))

end Center

variable {O : Type*} (V : Vars O) (K : ℝ≥0)

/-- **The monomial `ħ^h T^A`.** -/
def WHat.hT (h : ℤ) (A : ℝ) : WHat V K := (V.dataHat K).basis ⟨0, 0, h, A⟩

variable {V K}

/-- The structure constants for the product with `ħ^h T^A` from the left and from the right agree. -/
theorem Vars.c_hT (h : ℤ) (A : ℝ) (m n : Mon O) : V.c ⟨0, 0, h, A⟩ m n = V.c m ⟨0, 0, h, A⟩ n := by
  rw [Vars.c_of_noContr (fun o => Or.inl rfl), Vars.c_of_noContr (fun o => Or.inr rfl), Mon.add_comm' m]
  simp

theorem WHat.hT_mem_center (h : ℤ) (A : ℝ) : WHat.hT V K h A ∈ Subring.center (WHat V K) := by
  have hr : (⟨0, 0, h, A⟩ : Mon O) ∈ (V.dataHat K).red := fun o _ => ⟨zero_le_one, zero_le_one⟩
  refine Subring.mem_center_iff.2 fun f => WHat.ext fun n => ?_
  refine ((V.dataHat K).mul_basis_apply hr f n).trans (Eq.trans (finsum_congr fun m => ?_) ((V.dataHat K).basis_mul_apply hr f n).symm)
  exact congrArg _ (Vars.c_hT h A m n).symm

theorem WHat.parityHat_hT (h : ℤ) (A : ℝ) : (parityHat V K).σ (WHat.hT V K h A) = WHat.hT V K h A := by
  have hr : (⟨0, 0, h, A⟩ : Mon O) ∈ (V.dataHat K).red := fun o _ => ⟨zero_le_one, zero_le_one⟩
  refine WHat.ext fun n => ?_
  change χ (V.mpar n) * ((V.dataHat K).basis ⟨0, 0, h, A⟩).1 n = ((V.dataHat K).basis ⟨0, 0, h, A⟩).1 n
  rw [(V.dataHat K).basis_apply hr]
  split_ifs with e
  · rw [e, mul_one]; simp [Vars.mpar, χ]
  · rw [mul_zero]

/-- **The isomorphism of the homology rings is linear over the powers of `ħ` and of `T`.** -/
theorem Intertwines.homologyEquiv_hT_mul {h₀ h₁ : Ham (parityHat V K)} {U : (WHat V K)ˣ} (i : Intertwines h₀ h₁ U) (h : ℤ) (A : ℝ) (x : h₀.homology) :
    i.homologyEquiv (h₀.cls ⟨WHat.hT V K h A, h₀.mem_cocycles_of_center (WHat.hT_mem_center h A) (WHat.parityHat_hT h A)⟩ * x) =
      h₁.cls ⟨WHat.hT V K h A, h₁.mem_cocycles_of_center (WHat.hT_mem_center h A) (WHat.parityHat_hT h A)⟩ * i.homologyEquiv x :=
  i.homologyEquiv_mul_of_mem_center (WHat.hT_mem_center h A) (WHat.parityHat_hT h A) x

/-- The class of `ħ^h T^A` in the homology. -/
def Ham.hTcls (h₀ : Ham (parityHat V K)) (h : ℤ) (A : ℝ) : h₀.homology := h₀.cls ⟨WHat.hT V K h A, h₀.mem_cocycles_of_center (WHat.hT_mem_center h A) (WHat.parityHat_hT h A)⟩

/-- **The homology rings of `h₀` and `h₁` are isomorphic over `ħ` and `T`**: there is an isomorphism of rings which is linear over the powers of `ħ` and of `T`. -/
def Ham.IsoOverHT (h₀ h₁ : Ham (parityHat V K)) : Prop := ∃ Φ : h₀.homology ≃+* h₁.homology, ∀ (h : ℤ) (A : ℝ) (x : h₀.homology), Φ (h₀.hTcls h A * x) = h₁.hTcls h A * Φ x

theorem Intertwines.isoOverHT {h₀ h₁ : Ham (parityHat V K)} {U : (WHat V K)ˣ} (i : Intertwines h₀ h₁ U) : h₀.IsoOverHT h₁ := ⟨i.homologyEquiv, i.homologyEquiv_hT_mul⟩

end SFT.Weyl
