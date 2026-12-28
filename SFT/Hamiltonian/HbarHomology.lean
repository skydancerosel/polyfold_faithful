import SFT.Algebra.BoundaryExamples
import SFT.Hamiltonian.HbarPowers
import Mathlib.Algebra.Module.Rat

/-!
# The homology of `[H, ·]` on the algebra without `ħ⁻¹`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2. The Weyl algebra there has only the powers `ħ^g`, `g ≥ 0`. The Hamiltonian `H` lies in `ħ⁻¹ W₊`, not in `W₊`, but `D = [H, ·]` maps `W₊` to itself, since the graded commutator of two elements of `W₊` is divisible by `ħ` (`SFT/Hamiltonian/HbarPowers.lean`). So the homology of `(W₊, D)` is defined.

* `OddDer π`: an odd derivation `D` with `D ∘ D = 0` of a ring with the parity `π`; `OddDer.homology`: the cocycles modulo the boundaries, a ring, with the parity `OddDer.homologyParity`.
* `HbarPart π`: a subalgebra `W₊` of a `ℚ`-algebra with a parity, with the central elements `ħ^g T^A`, `g ≥ 0`, such that `[H, ·]` maps `W₊` to itself for odd `H` with `ħ H ∈ W₊`. **`hbarPartW V`**, **`hbarPartWHat V K`**: the algebras `W₊` in the two completions.
* **`HbarHam 𝔓`**: an odd element `H` with `ħ H ∈ W₊` and `H H = 0`. **`HbarHam.D`**: `[H, ·]` on `W₊`; `HbarHam.D_mul`, `HbarHam.D_D`: it is a graded derivation with the square `0`.
* **`HbarHam.hbarHomology`**: the homology of `(W₊, [H, ·])`, a ring and an algebra over `HbarT`, the polynomials in `ħ` with real powers of `T`. The ring need not be graded-commutative.
* `HbarHam.toInverted`: the homomorphism to the homology with `ħ` inverted (`Ham.homology`). `HbarHam.toInverted_eq_zero`: it is `0` on the elements which a power of `ħ` annihilates.
* `HbarHam.zero`: for `H = 0` the homology is `W₊`. **`HbarHam.plane`**: for `H = p_γ`, one plane of genus one over an odd orbit, the class of `1` is not `0` and `ħ` annihilates it (`plane_one_ne_zero`, `plane_hbar_eq_zero`), so the homology with `ħ` inverted is `0`. `HbarHam.square`: the square of four cylinders, where `H H = 0` comes from a cancellation.

* `HbarHam.IsoOverHbar`: there is an isomorphism of two such homology rings which is linear over `HbarT` and preserves the parity.

**What is not in this file.** The invariance of `HbarHam.hbarHomology` under a change of `H` is not treated here. For `H₀ U = U H₁` with `U = :e^F:` it is proved in `SFT/Invariance/HbarInvariance.lean`, and for the Hamiltonians of two perturbations in `SFT/Invariance/HbarInvarianceTheorem.lean`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open scoped NNReal

/-! ## 1. Odd derivations -/

section OddDer

variable {A : Type*} [Ring A]

/-- **An odd derivation with the square `0`** of a ring with a parity. -/
structure OddDer (π : Parity A) where
  D : A →+ A
  D_mul : ∀ f g, D (f * g) = D f * g + π.σ f * D g
  D_σ : ∀ f, D (π.σ f) = -π.σ (D f)
  D_D : ∀ f, D (D f) = 0

variable {π : Parity A}

/-- The differential of an odd element `H` with `H H = 0`. -/
def Ham.toOddDer (h : Ham π) : OddDer π := ⟨h.D, h.D_mul, h.D_σ, h.D_D⟩

namespace OddDer

variable (d : OddDer π)

theorem D_one : d.D 1 = 0 := by
  have h := d.D_mul 1 1
  rw [map_one π.σ, mul_one, mul_one, one_mul] at h
  exact left_eq_add.1 h

/-- The cocycles, a subring. -/
def cocycles : Subring A where
  carrier := {f | d.D f = 0}
  mul_mem' {f g} hf hg := by
    change d.D (f * g) = 0
    rw [d.D_mul, show d.D f = 0 from hf, show d.D g = 0 from hg, zero_mul, mul_zero, add_zero]
  one_mem' := d.D_one
  add_mem' {f g} hf hg := by
    change d.D (f + g) = 0
    rw [map_add, show d.D f = 0 from hf, show d.D g = 0 from hg, add_zero]
  zero_mem' := map_zero _
  neg_mem' {f} hf := by change d.D (-f) = 0; rw [map_neg, show d.D f = 0 from hf, neg_zero]

theorem mem_cocycles {f : A} : f ∈ d.cocycles ↔ d.D f = 0 := Iff.rfl

/-- The boundaries, an ideal of the ring of the cocycles. -/
def boundaries : Ideal d.cocycles where
  carrier := {z | ∃ g, d.D g = z}
  add_mem' := by rintro _ _ ⟨g, hg⟩ ⟨g', hg'⟩; exact ⟨g + g', by rw [map_add, hg, hg']; rfl⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' := by
    rintro ⟨z, hz⟩ x ⟨g, hg⟩
    refine ⟨π.σ z * g, ?_⟩
    rw [d.D_mul, d.D_σ, show d.D z = 0 from hz, map_zero, neg_zero, zero_mul, zero_add, π.invol, hg]; rfl

theorem mem_boundaries {z : d.cocycles} : z ∈ d.boundaries ↔ ∃ g, d.D g = z := Iff.rfl

instance : d.boundaries.IsTwoSided where
  mul_mem_of_left := by
    rintro x ⟨z, hz⟩ ⟨g, hg⟩
    refine ⟨g * z, ?_⟩
    rw [d.D_mul, show d.D z = 0 from hz, mul_zero, add_zero, hg]; rfl

/-- **The homology of `D`**, a ring. -/
abbrev homology : Type _ := d.cocycles ⧸ d.boundaries

/-- The class of a cocycle. -/
def cls : d.cocycles →+* d.homology := Ideal.Quotient.mk d.boundaries

theorem cls_surjective : Function.Surjective d.cls := Ideal.Quotient.mk_surjective

/-- **The class of a cocycle is `0` if and only if it is a boundary.** -/
theorem cls_eq_zero {z : d.cocycles} : d.cls z = 0 ↔ ∃ g, d.D g = z := Ideal.Quotient.eq_zero_iff_mem

theorem cls_eq {z z' : d.cocycles} : d.cls z = d.cls z' ↔ ∃ g, d.D g = z - z' := Ideal.Quotient.eq

/-- The parity on the cocycles. -/
def cocyclesσ : d.cocycles →+* d.cocycles := (π.σ.comp d.cocycles.subtype).codRestrict _ fun f => by
  change d.D (π.σ f) = 0
  rw [d.D_σ, d.mem_cocycles.1 f.2, map_zero, neg_zero]

/-- **The parity on the homology.** -/
def homologyParity : Parity d.homology where
  σ := Ideal.quotientMap _ d.cocyclesσ (by
    rintro z ⟨g, hg⟩
    exact ⟨-π.σ g, by rw [map_neg, d.D_σ, neg_neg, hg]; rfl⟩)
  invol x := by
    obtain ⟨z, rfl⟩ := d.cls_surjective x
    exact congrArg d.cls (Subtype.ext (π.invol z))

theorem homologyParity_cls (z : d.cocycles) : d.homologyParity.σ (d.cls z) = d.cls (d.cocyclesσ z) := rfl

variable {R : Type*} [CommSemiring R] (φ : R →+* A) (h0 : ∀ r, d.D (φ r) = 0) (hc : ∀ r f, φ r * f = f * φ r)

/-- Scalars which are cocycles act on the homology. -/
def scalar : R →+* d.homology := d.cls.comp (φ.codRestrict d.cocycles h0)

include hc in
theorem scalar_comm (r : R) (x : d.homology) : d.scalar φ h0 r * x = x * d.scalar φ h0 r := by
  obtain ⟨z, rfl⟩ := d.cls_surjective x
  exact congrArg d.cls (Subtype.ext (hc r z))

/-- A ring homomorphism which commutes with the differentials gives a homomorphism of the homology rings. -/
def homologyMap {B : Type*} [Ring B] {π' : Parity B} (d' : OddDer π') (ψ : A →+* B) (hψ : ∀ f, ψ (d.D f) = d'.D (ψ f)) : d.homology →+* d'.homology :=
  Ideal.quotientMap _ ((ψ.comp d.cocycles.subtype).codRestrict d'.cocycles fun f => by
    change d'.D (ψ f) = 0
    rw [← hψ, d.mem_cocycles.1 f.2, map_zero]) (by
    rintro z ⟨g, hg⟩
    exact ⟨ψ g, by rw [← hψ, hg]; rfl⟩)

end OddDer

end OddDer

/-! ## 2. The algebra `W₊` in a larger algebra -/

/-- **The polynomials in `ħ` with real powers of `T`**: the finite sums `∑ a ħ^g T^A` with `a ∈ ℚ`, `g ∈ ℕ`, `A ∈ ℝ`. -/
abbrev HbarT : Type := AddMonoidAlgebra ℚ (ℕ × ℝ)

/-- The variable `ħ` of `HbarT`. -/
def HbarT.ħ : HbarT := AddMonoidAlgebra.single (1, 0) 1

/-- The power `T^A` in `HbarT`. -/
def HbarT.T (A : ℝ) : HbarT := AddMonoidAlgebra.single (0, A) 1

/-- **The part without `ħ⁻¹`** of a `ℚ`-algebra with a parity: a subalgebra `pos`, the elements `hT (g, A) = ħ^g T^A`, `g ≥ 0`, of `pos`, central and even, and the inverse of `ħ` in the larger algebra. The last property says that the graded commutator with an odd element of `ħ⁻¹ pos` maps `pos` to itself. -/
structure HbarPart {A : Type*} [Ring A] [Algebra ℚ A] (π : Parity A) where
  pos : Subalgebra ℚ A
  hT : Multiplicative (ℕ × ℝ) →* A
  hT_mem : ∀ x, hT x ∈ pos
  hT_comm : ∀ x f, hT x * f = f * hT x
  hT_even : ∀ x, π.σ (hT x) = hT x
  ħinv : A
  ħinv_mul : ħinv * hT (.ofAdd (1, 0)) = 1
  σ_mem : ∀ {f}, f ∈ pos → π.σ f ∈ pos
  comm_mem : ∀ {H f}, π.σ H = -H → hT (.ofAdd (1, 0)) * H ∈ pos → f ∈ pos → H * f - π.σ f * H ∈ pos

namespace HbarPart

variable {A : Type*} [Ring A] [Algebra ℚ A] {π : Parity A} (𝔓 : HbarPart π)

/-- The element `ħ`. -/
def ħ : A := 𝔓.hT (.ofAdd (1, 0))

/-- The parity on `W₊`. -/
def parity : Parity 𝔓.pos where
  σ := (π.σ.comp (𝔓.pos.val : 𝔓.pos →+* A)).codRestrict 𝔓.pos fun f => 𝔓.σ_mem f.2
  invol f := Subtype.ext (π.invol f)

theorem parity_val (f : 𝔓.pos) : (𝔓.parity.σ f : A) = π.σ f := rfl

/-- The elements `ħ^g T^A` of `W₊`. -/
def hTpos : Multiplicative (ℕ × ℝ) →* 𝔓.pos := 𝔓.hT.codRestrict 𝔓.pos 𝔓.hT_mem

/-- **The scalars of `W₊`.** -/
def scalar : HbarT →ₐ[ℚ] 𝔓.pos := AddMonoidAlgebra.lift ℚ _ _ 𝔓.hTpos

theorem scalar_single (x : ℕ × ℝ) (r : ℚ) : 𝔓.scalar (AddMonoidAlgebra.single x r) = r • 𝔓.hTpos (.ofAdd x) := AddMonoidAlgebra.lift_single _ _ _

theorem scalar_ħ : (𝔓.scalar HbarT.ħ : A) = 𝔓.ħ := by
  rw [HbarT.ħ, scalar_single, one_smul]; rfl

/-- The scalars are central, in the larger algebra too. -/
theorem scalar_comm_val (r : HbarT) (f : A) : (𝔓.scalar r : A) * f = f * 𝔓.scalar r := by
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, Subalgebra.coe_zero, zero_mul, mul_zero]
  | add r s hr hs => rw [map_add, Subalgebra.coe_add, add_mul, mul_add, hr, hs]
  | single x a =>
    rw [scalar_single, Subalgebra.coe_smul, smul_mul_assoc, mul_smul_comm]
    exact congrArg _ (𝔓.hT_comm _ f)

theorem scalar_comm (r : HbarT) (f : 𝔓.pos) : 𝔓.scalar r * f = f * 𝔓.scalar r := Subtype.ext (𝔓.scalar_comm_val r f)

theorem scalar_even (r : HbarT) : 𝔓.parity.σ (𝔓.scalar r) = 𝔓.scalar r := by
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add r s hr hs => rw [map_add, map_add, hr, hs]
  | single x a =>
    rw [scalar_single, map_rat_smul]
    exact congrArg _ (Subtype.ext (𝔓.hT_even _))

end HbarPart

/-! ## 3. The homology -/

/-- **A Hamiltonian over `ħ`**: an odd element `H` of the larger algebra with `H H = 0` and `ħ H ∈ W₊`. -/
structure HbarHam {A : Type*} [Ring A] [Algebra ℚ A] {π : Parity A} (𝔓 : HbarPart π) extends Ham π where
  mem : 𝔓.ħ * H ∈ 𝔓.pos

namespace HbarHam

variable {A : Type*} [Ring A] [Algebra ℚ A] {π : Parity A} {𝔓 : HbarPart π} (h : HbarHam 𝔓)

/-- **The differential `D = [H, ·]` on `W₊`**, an odd derivation with the square `0`. -/
def oddDer : OddDer 𝔓.parity where
  D := (h.toHam.D.comp 𝔓.pos.val.toAddMonoidHom).codRestrict 𝔓.pos fun f => 𝔓.comm_mem h.odd h.mem f.2
  D_mul f g := Subtype.ext (h.toHam.D_mul f g)
  D_σ f := Subtype.ext (h.toHam.D_σ f)
  D_D f := Subtype.ext (h.toHam.D_D f)

/-- The differential on `W₊`. -/
abbrev D : 𝔓.pos →+ 𝔓.pos := h.oddDer.D

/-- `D f = H f - (-1)^{|f|} f H`. -/
theorem D_val (f : 𝔓.pos) : (h.D f : A) = h.H * f - π.σ f * h.H := rfl

/-- **`D` is a graded derivation of `W₊`.** -/
theorem D_mul (f g : 𝔓.pos) : h.D (f * g) = h.D f * g + 𝔓.parity.σ f * h.D g := h.oddDer.D_mul f g

/-- **`D ∘ D = 0` on `W₊`.** -/
theorem D_D (f : 𝔓.pos) : h.D (h.D f) = 0 := h.oddDer.D_D f

theorem D_scalar (r : HbarT) : h.D (𝔓.scalar r) = 0 := Subtype.ext <| by
  have h1 := congrArg Subtype.val (𝔓.scalar_even r)
  rw [𝔓.parity_val] at h1
  rw [D_val, h1, 𝔓.scalar_comm_val, sub_self]; rfl

/-- **`D` is linear over `ħ` and `T`.** -/
theorem D_scalar_mul (r : HbarT) (f : 𝔓.pos) : h.D (𝔓.scalar r * f) = 𝔓.scalar r * h.D f := by
  rw [D_mul, D_scalar, zero_mul, zero_add, 𝔓.scalar_even]

/-- **The homology of `(W₊, [H, ·])`**, where `W₊` contains only the powers `ħ^g`, `g ≥ 0`. It is not the homology `Ham.homology` of `H` in the larger algebra, where `ħ` is invertible. For its invariance under a change of `H` see `WHat.hbarHomologyEquiv` in `SFT/Invariance/HbarInvariance.lean`. -/
def hbarHomology : Type _ := h.oddDer.homology

instance : Ring h.hbarHomology := inferInstanceAs (Ring h.oddDer.homology)

/-- The class of a cocycle of `W₊`. -/
def cls : h.oddDer.cocycles →+* h.hbarHomology := h.oddDer.cls

theorem cls_surjective : Function.Surjective h.cls := h.oddDer.cls_surjective

/-- **The class of a cocycle is `0` if and only if it is `D g` with `g` in `W₊`.** -/
theorem cls_eq_zero {z : h.oddDer.cocycles} : h.cls z = 0 ↔ ∃ g : 𝔓.pos, h.D g = z := h.oddDer.cls_eq_zero

/-- The parity of the homology. -/
def hbarHomologyParity : Parity h.hbarHomology := h.oddDer.homologyParity

/-- **The homology is an algebra over the polynomials in `ħ` with real powers of `T`.** -/
instance : Algebra HbarT h.hbarHomology := (h.oddDer.scalar (𝔓.scalar : HbarT →+* 𝔓.pos) h.D_scalar).toAlgebra' (h.oddDer.scalar_comm _ h.D_scalar 𝔓.scalar_comm)

/-- **The homology rings of two Hamiltonians are isomorphic** by an isomorphism which is linear over `HbarT`, the polynomials in `ħ` with real powers of `T`, and preserves the parity. The algebras in which the two Hamiltonians lie may be different. -/
def IsoOverHbar {A' : Type*} [Ring A'] [Algebra ℚ A'] {π' : Parity A'} {𝔓' : HbarPart π'} (h' : HbarHam 𝔓') : Prop :=
  ∃ φ : h.hbarHomology ≃ₐ[HbarT] h'.hbarHomology, ∀ x, φ (h.hbarHomologyParity.σ x) = h'.hbarHomologyParity.σ (φ x)

/-- The scalars act by the multiplication in `W₊`. -/
theorem smul_cls (r : HbarT) (z : h.oddDer.cocycles) : r • h.cls z = h.cls (⟨𝔓.scalar r, h.D_scalar r⟩ * z) := rfl

/-- `ħ^k`, with the inverse in the larger algebra. -/
theorem ħinv_pow_mul (k : ℕ) (f : A) : 𝔓.ħinv ^ k * (𝔓.ħ ^ k * f) = f := by
  induction k generalizing f with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ k ih =>
    rw [pow_succ, pow_succ', mul_assoc, mul_assoc, ← mul_assoc 𝔓.ħinv 𝔓.ħ, show 𝔓.ħinv * 𝔓.ħ = 1 from 𝔓.ħinv_mul, one_mul, ih]

/-- **The homomorphism to the homology with `ħ` inverted.** -/
def toInverted : h.hbarHomology →+* h.toHam.homology :=
  Ideal.quotientMap h.toHam.boundaries (((𝔓.pos.val : 𝔓.pos →+* A).comp h.oddDer.cocycles.subtype).codRestrict h.toHam.cocycles fun f => congrArg Subtype.val (h.oddDer.mem_cocycles.1 f.2)) (by
    rintro z ⟨g, hg⟩
    exact ⟨g, congrArg Subtype.val hg⟩)

/-- **The elements which a power of `ħ` annihilates are not seen by the homology with `ħ` inverted.** -/
theorem toInverted_eq_zero {x : h.hbarHomology} {k : ℕ} (hx : HbarT.ħ ^ k • x = 0) : h.toInverted x = 0 := by
  obtain ⟨z, rfl⟩ := h.cls_surjective x
  rw [smul_cls, cls_eq_zero] at hx
  obtain ⟨g, hg⟩ := hx
  have h1 : h.toHam.D g = 𝔓.ħ ^ k * (z : 𝔓.pos) := by
    have h2 := congrArg Subtype.val hg
    refine h2.trans ?_
    change ((𝔓.scalar (HbarT.ħ ^ k) : 𝔓.pos) : A) * _ = _
    rw [map_pow, Subalgebra.coe_pow, 𝔓.scalar_ħ]
  -- `ħ⁻¹` is central and even, since `ħ` is
  have c : ∀ f : A, 𝔓.ħinv * f = f * 𝔓.ħinv := fun f => by
    have e1 : 𝔓.ħ * 𝔓.ħinv = 1 := (𝔓.hT_comm _ _).trans 𝔓.ħinv_mul
    calc 𝔓.ħinv * f = 𝔓.ħinv * (f * (𝔓.ħ * 𝔓.ħinv)) := by rw [e1, mul_one]
      _ = 𝔓.ħinv * (𝔓.ħ * f) * 𝔓.ħinv := by rw [show 𝔓.ħ * f = f * 𝔓.ħ from 𝔓.hT_comm _ f]; simp only [mul_assoc]
      _ = f * 𝔓.ħinv := by rw [← mul_assoc, show 𝔓.ħinv * 𝔓.ħ = 1 from 𝔓.ħinv_mul, one_mul]
  have e : π.σ 𝔓.ħinv = 𝔓.ħinv := by
    have e1 : π.σ 𝔓.ħinv * 𝔓.ħ = 1 := by
      have e2 := congrArg π.σ 𝔓.ħinv_mul
      rwa [map_mul, 𝔓.hT_even, map_one] at e2
    calc π.σ 𝔓.ħinv = π.σ 𝔓.ħinv * (𝔓.ħ * 𝔓.ħinv) := by rw [show 𝔓.ħ * 𝔓.ħinv = 1 from (𝔓.hT_comm _ _).trans 𝔓.ħinv_mul, mul_one]
      _ = 𝔓.ħinv := by rw [← mul_assoc, e1, one_mul]
  have c' : ∀ f : A, 𝔓.ħinv ^ k * f = f * 𝔓.ħinv ^ k := fun f => ((show Commute 𝔓.ħinv f from c f).pow_left k).eq
  refine Ideal.Quotient.eq_zero_iff_mem.2 ⟨𝔓.ħinv ^ k * g, ?_⟩
  have h3 : h.toHam.D (𝔓.ħinv ^ k * g) = 𝔓.ħinv ^ k * h.toHam.D g := by
    rw [Ham.D_apply, Ham.D_apply, map_mul, map_pow, e, mul_sub, ← mul_assoc, ← c', mul_assoc, mul_assoc]
  rw [h3, h1]
  exact ħinv_pow_mul k _

/-! ## 4. The example `H = 0` -/

/-- **The Hamiltonian `0`.** -/
def zero (𝔓 : HbarPart π) : HbarHam 𝔓 where
  H := 0
  odd := by rw [map_zero, neg_zero]
  sq := mul_zero _
  mem := by rw [mul_zero]; exact zero_mem _

theorem zero_D (f : 𝔓.pos) : (zero 𝔓).D f = 0 := Subtype.ext (by rw [D_val]; change 0 * _ - _ * 0 = _; rw [zero_mul, mul_zero, sub_zero]; rfl)

/-- **For `H = 0` the homology is `W₊`.** -/
def zeroEquiv (𝔓 : HbarPart π) : 𝔓.pos ≃+* (zero 𝔓).hbarHomology :=
  RingEquiv.ofBijective ((zero 𝔓).cls.comp ((RingHom.id 𝔓.pos).codRestrict (zero 𝔓).oddDer.cocycles zero_D)) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => ?_, fun x => ?_⟩
    · obtain ⟨g, hg⟩ := (zero 𝔓).cls_eq_zero.1 hf
      exact hg.symm.trans (zero_D g)
    · obtain ⟨z, rfl⟩ := (zero 𝔓).cls_surjective x
      exact ⟨z.1, rfl⟩

end HbarHam

/-! ## 5. The two completions -/

variable {O : Type*} (V : Vars O) (K : ℝ≥0)

/-- **The algebra `W₊` in the completion `W V`**, in which the Hamiltonian lies. -/
def hbarPartW : HbarPart (parityW V) where
  pos := WPos V
  hT :=
    { toFun := fun x => mon V ⟨0, 0, x.toAdd.1, x.toAdd.2⟩
      map_one' := rfl
      map_mul' := fun x y => by rw [mon_central_mul]; congr 2 }
  hT_mem x := mon_mem_hGe (Int.natCast_nonneg _)
  hT_comm x f := mon_central _ _ f
  hT_even x := by
    change W.grade (mon V _) = mon V _
    rw [W.grade_mon, show V.mpar ⟨0, 0, x.toAdd.1, x.toAdd.2⟩ = 0 by simp [Vars.mpar], χ_zero, one_smul]
  ħinv := W.ħinv V
  ħinv_mul := W.ħinv_mul_ħ
  σ_mem hf := W.grade_mem_hGe hf
  comm_mem {H f} odd hH hf := W.D_mem_WPos odd (W.ħ_mul_mem_iff.1 hH) hf

/-- **The algebra `W₊` in the second completion `WHat V K`.** -/
def hbarPartWHat : HbarPart (parityHat V K) where
  pos := WHatPos V K
  hT :=
    { toFun := fun x => WHat.hT V K x.toAdd.1 x.toAdd.2
      map_one' := rfl
      map_mul' := fun x y => by rw [WHat.hT_mul]; congr 1 }
  hT_mem x := WHat.hGe_anti (Int.natCast_nonneg _) (WHat.hT_mem_hGe _ _)
  hT_comm x f := (Subring.mem_center_iff.1 (WHat.hT_mem_center _ _) f).symm
  hT_even x := WHat.parityHat_hT _ _
  ħinv := WHat.hT V K (-1) 0
  ħinv_mul := by
    change WHat.hT V K (-1) 0 * WHat.hT V K ((1 : ℕ) : ℤ) 0 = 1
    rw [WHat.hT_mul]; norm_num; rfl
  σ_mem hf := WHat.grade_mem_hGe hf
  comm_mem {H f} odd hH hf := by
    rw [← gcomm_of_odd odd]
    exact WHat.gcomm_mem (WHat.ħ_mul_mem_iff.1 hH) hf

variable {V K}

/-- **The generating series of pieces of genus `g ≥ 0` with the boundary identity is a Hamiltonian over `ħ`.** -/
def Pieces.hbarHam {X : Type*} (S : Pieces V X) (hg : ∀ x, S.c x ≠ 0 → 0 ≤ S.g x) (hb : S.Boundary) : HbarHam (hbarPartW V) where
  H := S.H
  odd := S.isOdd_H
  sq := S.H_mul_H hb
  mem := W.ħ_mul_mem_iff.2 (S.H_mem_hGe hg)

/-- A Hamiltonian over `ħ` of `W V` which lies in the second completion is one there. -/
def HbarHam.toHat (h : HbarHam (hbarPartW V)) (hK : h.H ∈ hatSub V K) : HbarHam (hbarPartWHat V K) where
  toHam := hamHat ⟨h.H, hK⟩ h.odd h.sq
  mem := WHat.ħ_mul_mem_iff.2 (W.ħ_mul_mem_iff.1 h.mem)

/-! ## 6. Examples with `H ≠ 0` -/

namespace HbarHam

variable (o : O) (ho : V.odd o)

include ho in
theorem isOdd_p : W.IsOdd (W.p V o) := by
  change W.grade (mon V _) = -mon V _
  rw [W.grade_mon, show V.mpar ⟨0, Finsupp.single o 1, 0, 0⟩ = 1 by simp [Vars.mpar, V.par_single, tot, ho], χ_one, neg_smul, one_smul]

include ho in
theorem isOdd_q : W.IsOdd (W.q V o) := by
  change W.grade (mon V _) = -mon V _
  rw [W.grade_mon, show V.mpar ⟨Finsupp.single o 1, 0, 0, 0⟩ = 1 by simp [Vars.mpar, V.par_single, tot, ho], χ_one, neg_smul, one_smul]

/-- **One plane of genus one over an odd orbit**: `H = p_γ`, with the power `ħ^{g-1} = 1`. -/
def plane : HbarHam (hbarPartW V) where
  H := W.p V o
  odd := isOdd_p o ho
  sq := (W.sq_odd o ho).2
  mem := (WPos V).mul_mem W.ħ_mem_WPos (W.p_mem_WPos o)

theorem plane_H_ne_zero : (plane o ho).H ≠ 0 := fun h => by
  classical
  have h1 : (W.p V o).1 ⟨0, Finsupp.single o 1, 0, 0⟩ = 0 := congrArg (fun f : W V => f.1 _) h
  unfold W.p at h1
  rw [mon_apply, if_pos ⟨rfl, fun o' _ => ⟨by simp, by simp only [Finsupp.single_apply]; split_ifs <;> simp⟩⟩] at h1
  exact one_ne_zero h1

/-- **`1` is not a boundary in `W₊`** for the plane of genus one. -/
theorem plane_one_ne_zero : (1 : (plane o ho).hbarHomology) ≠ 0 := fun h => by
  classical
  obtain ⟨g, hg⟩ := (plane o ho).cls_eq_zero.1 (((plane o ho).cls.map_one).trans h)
  have h1 : W.D (W.p V o) (g : W V) = 1 := congrArg Subtype.val hg
  have h2 : (1 : W V) ∈ W.hGe V 1 := by
    rw [← h1, ← W.gcomm_eq_D (isOdd_p o ho)]
    exact W.gcomm_mem (W.p_mem_WPos o) g.2
  refine absurd (h2 0 ?_) (show ¬ (1 : ℤ) ≤ 0 by omega)
  rw [one_eq_mon, mon_apply, if_pos ⟨rfl, V.data.one_mem⟩]
  exact one_ne_zero

/-- **`ħ` annihilates the homology** for the plane of genus one: `[p_γ, q_γ] = κ_γ ħ`. -/
theorem plane_hbar_eq_zero (x : (plane o ho).hbarHomology) : HbarT.ħ • x = 0 := by
  suffices h : HbarT.ħ • (1 : (plane o ho).hbarHomology) = 0 by
    rw [← one_mul x, ← smul_mul_assoc, h, zero_mul]
  have hκ : (V.κ o : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (V.κ_pos o).ne'
  rw [← (plane o ho).cls.map_one, smul_cls, mul_one, cls_eq_zero]
  refine ⟨⟨(V.κ o : ℚ)⁻¹ • W.q V o, (WPos V).smul_mem (W.q_mem_WPos o) _⟩, Subtype.ext ?_⟩
  change W.D (W.p V o) ((V.κ o : ℚ)⁻¹ • W.q V o) = ((hbarPartW V).scalar HbarT.ħ : W V)
  have h1 : W.grade (W.q V o) = -W.q V o := isOdd_q o ho
  rw [HbarPart.scalar_ħ, map_smul, W.D_apply, h1, neg_mul, W.p_mul_q_self, show sgn V o o = -1 by simp [sgn, ho], neg_smul, one_smul, sub_neg_eq_add, add_comm, ← add_assoc, add_neg_cancel, zero_add, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  rfl

/-- The homology with `ħ` inverted is `0` for the plane of genus one. -/
theorem plane_inverted (x : (plane o ho).toHam.homology) : x = 0 := by
  have h1 : (plane o ho).toInverted 1 = 0 := (plane o ho).toInverted_eq_zero (k := 1) (by rw [pow_one]; exact plane_hbar_eq_zero o ho 1)
  rw [map_one] at h1
  rw [← one_mul x, h1, zero_mul]

/-- **The square of four cylinders** (`SFT/Algebra/BoundaryExamples.lean`), where `H H = 0` holds since two broken cylinders cancel. -/
def square : HbarHam (hbarPartW squareVars) := (Weyl.square (-2)).hbarHam (fun _ _ => le_rfl) square_boundary

end HbarHam

end SFT.Weyl
