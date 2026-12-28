import SFT.OverField.NormalProduct

/-!
# Commutators with normally ordered products gain powers of `ħ`: coefficients in a field

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2, 2.3. In the product `f g` of the Weyl algebra each contraction of a `p` of `f` with a `q` of `g` gives a factor `ħ`. So for fixed `g` the map `f ↦ f g` is a differential operator for the normally ordered product, with a factor `ħ` for each derivative. This file proves the consequence which is used, without the derivatives, for the series `V.HatOver K 𝕜` with coefficients in a field `𝕜` of characteristic `0`.

* `HatOver.ad T F`: the commutator of an operator `T` with the normally ordered product with `F`.
* `HatOver.Ord N r T`: the operator `T` raises the powers of `ħ` by `r`, and up to `N` commutators with even monomials `b` raise them by `h(b) + 1` more each. `Ord.mul`: compositions; `Ord.lim`: limits.
* `HatOver.ord_R_letter`, `HatOver.ord_L_letter`: this holds for the multiplications with one letter, since the second commutator is `0`. **`HatOver.ord_R`**, **`HatOver.ord_L`**: it holds for the multiplications with all series.
* **`HatOver.raise_iterate`**: for an even `F ∈ ħ⁻¹ W₊` the successive commutators with `F` do not lower the powers of `ħ`.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

noncomputable section

namespace SFT.Weyl.HatOver

open Function Filter
open scoped NNReal

variable {O : Type*} {V : Vars O} {K : ℝ≥0} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ## 1. Operators -/

variable (V K 𝕜) in
/-- The linear operators on the series. -/
abbrev Op : Type _ := Module.End 𝕜 (V.HatOver K 𝕜)

/-- The normally ordered product with `g`. -/
def M (g : V.HatOver K 𝕜) : Op V K 𝕜 := (toNormOver V K 𝕜).symm.toLinearMap ∘ₗ LinearMap.mulLeft 𝕜 (toNormOver V K 𝕜 g) ∘ₗ (toNormOver V K 𝕜).toLinearMap

theorem M_apply (g f : V.HatOver K 𝕜) : M g f = nprod g f := rfl

/-- The product with `g` on the right. -/
def R (g : V.HatOver K 𝕜) : Op V K 𝕜 := LinearMap.mulRight 𝕜 g
/-- The product with `g` on the left. -/
def L (g : V.HatOver K 𝕜) : Op V K 𝕜 := LinearMap.mulLeft 𝕜 g

theorem R_apply (g f : V.HatOver K 𝕜) : R g f = f * g := rfl
theorem L_apply (g f : V.HatOver K 𝕜) : L g f = g * f := rfl

/-- The commutator with the normally ordered product with `g`. -/
def ad (T : Op V K 𝕜) (g : V.HatOver K 𝕜) : Op V K 𝕜 := T * M g - M g * T

theorem ad_apply (T : Op V K 𝕜) (g f : V.HatOver K 𝕜) : ad T g f = T (nprod g f) - nprod g (T f) := rfl

theorem nprod_add (f g h : V.HatOver K 𝕜) : nprod f (g + h) = nprod f g + nprod f h := map_add (M f) g h
theorem nprod_sub (f g h : V.HatOver K 𝕜) : nprod f (g - h) = nprod f g - nprod f h := map_sub (M f) g h
theorem nprod_smul (a : 𝕜) (f g : V.HatOver K 𝕜) : nprod f (a • g) = a • nprod f g := map_smul (M f) a g
theorem M_add (f g : V.HatOver K 𝕜) : M (f + g) = M f + M g := LinearMap.ext fun h => (toNormOver V K 𝕜).injective (add_mul (toNormOver V K 𝕜 f) (toNormOver V K 𝕜 g) (toNormOver V K 𝕜 h))
theorem M_smul (a : 𝕜) (f : V.HatOver K 𝕜) : M (a • f) = a • M f := LinearMap.ext fun h => (toNormOver V K 𝕜).injective (smul_mul_assoc a (toNormOver V K 𝕜 f) (toNormOver V K 𝕜 h))
theorem M_zero : M (0 : V.HatOver K 𝕜) = 0 := LinearMap.ext fun h => (toNormOver V K 𝕜).injective (zero_mul (toNormOver V K 𝕜 h))

theorem ad_zero (T : Op V K 𝕜) : ad T 0 = 0 := by rw [ad, M_zero, mul_zero, zero_mul, sub_zero]
theorem ad_add (T : Op V K 𝕜) (f g : V.HatOver K 𝕜) : ad T (f + g) = ad T f + ad T g := by rw [ad, ad, ad, M_add]; noncomm_ring
theorem ad_smul (T : Op V K 𝕜) (a : 𝕜) (f : V.HatOver K 𝕜) : ad T (a • f) = a • ad T f := by rw [ad, ad, M_smul, mul_smul_comm, smul_mul_assoc, smul_sub]
theorem ad_sum (T : Op V K 𝕜) {α : Type*} (s : Finset α) (f : α → V.HatOver K 𝕜) : ad T (∑ i ∈ s, f i) = ∑ i ∈ s, ad T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ad_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ad_add, ih]

theorem ad_mul (T T' : Op V K 𝕜) (g : V.HatOver K 𝕜) : ad (T * T') g = T * ad T' g + ad T g * T' := by unfold ad; rw [mul_sub, sub_mul]; simp only [mul_assoc]; abel
theorem add_ad (T T' : Op V K 𝕜) (g : V.HatOver K 𝕜) : ad (T + T') g = ad T g + ad T' g := by unfold ad; noncomm_ring
theorem smul_ad (a : 𝕜) (T : Op V K 𝕜) (g : V.HatOver K 𝕜) : ad (a • T) g = a • ad T g := by unfold ad; rw [smul_mul_assoc, mul_smul_comm, smul_sub]
theorem zero_ad (g : V.HatOver K 𝕜) : ad (0 : Op V K 𝕜) g = 0 := by unfold ad; rw [zero_mul, mul_zero, sub_zero]

/-! ## 2. Continuity -/

theorem conv_nprod {ι : Type*} {l : Filter ι} {u v : ι → V.HatOver K 𝕜} {x y : V.HatOver K 𝕜} (hu : ConvOver l u x) (hv : ConvOver l v y) : ConvOver l (fun i => nprod (u i) (v i)) (nprod x y) := by
  have h := ConvOver.mul (D := V.dataNorm K) (l := l) (u := fun i => toNormOver V K 𝕜 (u i)) (v := fun i => toNormOver V K 𝕜 (v i)) (x := toNormOver V K 𝕜 x) (y := toNormOver V K 𝕜 y) ⟨hu.supp, hu.ev⟩ ⟨hv.supp, hv.ev⟩
  exact ⟨h.supp, h.ev⟩

/-- The operator is continuous for dominated convergence. -/
def Cont (T : Op V K 𝕜) : Prop := ∀ (u : Finset (Mon O) → V.HatOver K 𝕜) (x : V.HatOver K 𝕜), ConvOver atTop u x → ConvOver atTop (fun s => T (u s)) (T x)

theorem cont_R (g : V.HatOver K 𝕜) : Cont (R g) := fun _ _ h => h.mul (ConvOver.const g)
theorem cont_L (g : V.HatOver K 𝕜) : Cont (L g) := fun _ _ h => (ConvOver.const g).mul h
theorem Cont.ad {T : Op V K 𝕜} (h : Cont T) (g : V.HatOver K 𝕜) : Cont (ad T g) := fun _ _ hu =>
  (h _ _ (conv_nprod (ConvOver.const g) hu)).sub (conv_nprod (ConvOver.const g) (h _ _ hu))

/-! ## 3. The order of an operator in `ħ` -/

/-- The operator raises the powers of `ħ` by `r`, at least. -/
def Raise (r : ℤ) (T : Op V K 𝕜) : Prop := ∀ (k : ℤ) (f : V.HatOver K 𝕜), f ∈ oGe 𝕜 (V.dataHat K) k → T f ∈ oGe 𝕜 (V.dataHat K) (k + r)

variable (V K 𝕜) in
/-- The monomial `m` as a series; it is `0` if `m` is not reduced. -/
def mo (m : Mon O) : V.HatOver K 𝕜 := (V.dataHat K).cast 𝕜 ((V.dataHat K).basis m)

/-- **The operators whose commutators with normally ordered products gain powers of `ħ`**: `T` raises the powers of `ħ` by `r`, and up to `N` successive commutators with even monomials `b` raise them by `h(b) + 1` more each. Differential operators with one factor `ħ` for each derivative are of this kind. -/
def Ord : ℕ → ℤ → Op V K 𝕜 → Prop
  | 0, r, T => Raise r T
  | N + 1, r, T => Raise r T ∧ ∀ b : Mon O, V.mpar b = 0 → Ord N (r + b.h + 1) (ad T (mo V K 𝕜 b))

theorem Raise.mono {r s : ℤ} {T : Op V K 𝕜} (h : Raise r T) (hs : s ≤ r) : Raise s T := fun k f hf => oGe_anti (by omega) (h k f hf)

theorem Ord.raise {N : ℕ} {r : ℤ} {T : Op V K 𝕜} (h : Ord N r T) : Raise r T := by
  cases N with
  | zero => exact h
  | succ N => exact h.1

theorem Ord.mono {N : ℕ} {r s : ℤ} {T : Op V K 𝕜} (h : Ord N r T) (hs : s ≤ r) : Ord N s T := by
  induction N generalizing r s T with
  | zero => exact Raise.mono h hs
  | succ N ih => exact ⟨h.1.mono hs, fun b hb => ih (h.2 b hb) (by omega)⟩

theorem Ord.pred {N : ℕ} {r : ℤ} {T : Op V K 𝕜} (h : Ord (N + 1) r T) : Ord N r T := by
  induction N generalizing r T with
  | zero => exact h.1
  | succ N ih => exact ⟨h.1, fun b hb => ih (h.2 b hb)⟩

theorem Ord.zero (N : ℕ) (r : ℤ) : Ord N r (0 : Op V K 𝕜) := by
  induction N generalizing r with
  | zero => exact fun k f _ => zero_mem _
  | succ N ih => exact ⟨fun k f _ => zero_mem _, fun b _ => by rw [zero_ad]; exact ih _⟩

theorem Ord.add {N : ℕ} {r : ℤ} {T T' : Op V K 𝕜} (h : Ord N r T) (h' : Ord N r T') : Ord N r (T + T') := by
  induction N generalizing r T T' with
  | zero => exact fun k f hf => add_mem (h k f hf) (h' k f hf)
  | succ N ih => exact ⟨fun k f hf => add_mem (h.1 k f hf) (h'.1 k f hf), fun b hb => by rw [add_ad]; exact ih (h.2 b hb) (h'.2 b hb)⟩

theorem Ord.smul {N : ℕ} {r : ℤ} {T : Op V K 𝕜} (a : 𝕜) (h : Ord N r T) : Ord N r (a • T) := by
  induction N generalizing r T with
  | zero => exact fun k f hf => (oGe 𝕜 (V.dataHat K) _).smul_mem a (h k f hf)
  | succ N ih => exact ⟨fun k f hf => (oGe 𝕜 (V.dataHat K) _).smul_mem a (h.1 k f hf), fun b hb => by rw [smul_ad]; exact ih (h.2 b hb)⟩

theorem Ord.sum {N : ℕ} {r : ℤ} {α : Type*} (s : Finset α) (T : α → Op V K 𝕜) (h : ∀ i ∈ s, Ord N r (T i)) : Ord N r (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Ord.zero N r
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Compositions.** -/
theorem Ord.mul {N : ℕ} {r s : ℤ} {T T' : Op V K 𝕜} (h : Ord N r T) (h' : Ord N s T') : Ord N (r + s) (T * T') := by
  have h0 : ∀ {r s : ℤ} {T T' : Op V K 𝕜}, Raise r T → Raise s T' → Raise (r + s) (T * T') := fun h h' k f hf => by
    have h1 := h _ _ (h' k f hf)
    exact oGe_anti (by omega) h1
  induction N generalizing r s T T' with
  | zero => exact h0 h h'
  | succ N ih =>
    refine ⟨h0 h.1 h'.1, fun b hb => ?_⟩
    rw [ad_mul]
    exact ((ih h.pred (h'.2 b hb)).mono (by omega)).add ((ih (h.2 b hb) h'.pred).mono (by omega))

/-- **Limits.** -/
theorem Ord.lim {N : ℕ} {r : ℤ} {U : Finset (Mon O) → Op V K 𝕜} {T : Op V K 𝕜} (h : ∀ s, Ord N r (U s)) (hU : ∀ f, ConvOver atTop (fun s => U s f) (T f)) : Ord N r T := by
  have h0 : ∀ {r : ℤ} {U : Finset (Mon O) → Op V K 𝕜} {T : Op V K 𝕜}, (∀ s, Raise r (U s)) → (∀ f, ConvOver atTop (fun s => U s f) (T f)) → Raise r T := fun h hU k f hf m hm => by
    obtain ⟨s, hs⟩ := ((hU f).ev m).exists
    exact h s k f hf m (hs ▸ hm)
  induction N generalizing r U T with
  | zero => exact h0 h hU
  | succ N ih =>
    refine ⟨h0 (fun s => (h s).1) hU, fun b hb => ih (fun s => (h s).2 b hb) fun f => ?_⟩
    exact (hU _).sub (conv_nprod (ConvOver.const _) (hU f))

/-- Operators which commute with the products with even monomials. -/
theorem Ord.of_comm {r : ℤ} {T : Op V K 𝕜} (h : Raise r T) (hc : ∀ b : Mon O, V.mpar b = 0 → ad T (mo V K 𝕜 b) = 0) (N : ℕ) : Ord N r T := by
  cases N with
  | zero => exact h
  | succ N => exact ⟨h, fun b hb => by rw [hc b hb]; exact Ord.zero _ _⟩

/-! ## 4. Monomials -/

theorem mo_mul {m m' n : Mon O} (h : mon V m * mon V m' = mon V n) : mo V K 𝕜 m * mo V K 𝕜 m' = mo V K 𝕜 n := by
  have h1 := WHat.mo_mul (K := K) h
  exact (map_mul ((V.dataHat K).cast 𝕜) _ _).symm.trans (congrArg _ h1)

theorem mo_ne {m n : Mon O} (h : (mo V K 𝕜 m).1 n ≠ 0) : n = m := by
  rw [mo, ProductData.cast_apply] at h
  exact WHat.mo_ne (V := V) (K := K) (Rat.cast_ne_zero.1 h)

theorem mo_mem (m : Mon O) : mo V K 𝕜 m ∈ oGe 𝕜 (V.dataHat K) m.h := fun n hn => by rw [mo_ne hn]

theorem par_mo (m : Mon O) : Par (V.mpar m) (mo V K 𝕜 m) := fun n hn => by rw [mo_ne hn]

/-- The three parts of a monomial. -/
theorem mo_eq (b : Mon O) : mo V K 𝕜 b = oHT 𝕜 (V.dataHat K) b.h b.A * (mo V K 𝕜 ⟨b.q, 0, 0, 0⟩ * mo V K 𝕜 ⟨0, b.p, 0, 0⟩) := by
  have e1 : mon V ⟨b.q, 0, 0, 0⟩ * mon V ⟨0, b.p, 0, 0⟩ = mon V ⟨b.q, b.p, 0, 0⟩ := by
    rw [mon_mul_mon fun _ => Or.inl rfl]
    simp only [map_zero, inv_zero_left, inv_zero_right, add_zero, χ_zero, one_smul]
    congr 1; ext <;> simp
  have e2 : mon V ⟨0, 0, b.h, b.A⟩ * mon V ⟨b.q, b.p, 0, 0⟩ = mon V b := by
    rw [mon_mul_mon fun _ => Or.inl rfl]
    simp only [map_zero, inv_zero_left, inv_zero_right, add_zero, χ_zero, one_smul]
    congr 1; ext <;> simp
  rw [mo_mul e1]
  exact (mo_mul (K := K) e2).symm

theorem hT_comm (h : ℤ) (A : ℝ) (f : V.HatOver K 𝕜) : f * oHT 𝕜 (V.dataHat K) h A = oHT 𝕜 (V.dataHat K) h A * f := (oHT_comm (isWeyl_dataHat V K) h A f).symm

/-- The series without the variables `p`. -/
def NoP (X : V.HatOver K 𝕜) : Prop := ∀ m, X.1 m ≠ 0 → m.p = 0
/-- The series without the variables `q`. -/
def NoQ (X : V.HatOver K 𝕜) : Prop := ∀ m, X.1 m ≠ 0 → m.q = 0

theorem noP_hT (h : ℤ) (A : ℝ) : NoP (oHT 𝕜 (V.dataHat K) h A) := fun n hn => by rw [mo_ne (V := V) (K := K) (𝕜 := 𝕜) (m := ⟨0, 0, h, A⟩) hn]
theorem noQ_hT (h : ℤ) (A : ℝ) : NoQ (oHT 𝕜 (V.dataHat K) h A) := fun n hn => by rw [mo_ne (V := V) (K := K) (𝕜 := 𝕜) (m := ⟨0, 0, h, A⟩) hn]
theorem noP_mo (N : O →₀ ℕ) : NoP (mo V K 𝕜 ⟨N, 0, 0, 0⟩) := fun n hn => by rw [mo_ne hn]
theorem noQ_mo (N : O →₀ ℕ) : NoQ (mo V K 𝕜 ⟨0, N, 0, 0⟩) := fun n hn => by rw [mo_ne hn]

theorem NoP.mul {X Y : V.HatOver K 𝕜} (hX : NoP X) (hY : NoP Y) : NoP (X * Y) := fun n hn => by
  obtain ⟨m, m', h1, h2, Z, -, h3, -⟩ := HatOver.exists_of_mul_ne hn
  rw [hX m h1, hY m' h2, add_zero] at h3
  exact le_antisymm (le_self_add.trans h3.le) zero_le

theorem par_hT (h : ℤ) (A : ℝ) (a : ZMod 2) : gr V K 𝕜 a (oHT 𝕜 (V.dataHat K) h A) = oHT 𝕜 (V.dataHat K) h A := by
  rw [(par_mo (V := V) (K := K) (𝕜 := 𝕜) ⟨0, 0, h, A⟩).gr a |> fun e => (e : gr V K 𝕜 a (oHT 𝕜 (V.dataHat K) h A) = _)]
  rw [show V.mpar ⟨0, 0, h, A⟩ = 0 by simp [Vars.mpar], mul_zero, chi_zero, one_smul]; rfl

/-- **The normally ordered product with a monomial**: the `q` go to the left, the `p` to the right. -/
theorem nprod_mo (b : Mon O) (f : V.HatOver K 𝕜) :
    nprod (mo V K 𝕜 b) f = oHT 𝕜 (V.dataHat K) b.h b.A * (mo V K 𝕜 ⟨b.q, 0, 0, 0⟩ * gr V K 𝕜 (V.mpar ⟨0, b.p, 0, 0⟩) f * mo V K 𝕜 ⟨0, b.p, 0, 0⟩) := by
  rw [mo_eq, mul_eq_nprod (Or.inl (noP_hT _ _)), mul_eq_nprod (Or.inl (noP_mo _)), nprod_assoc, nprod_assoc, nprod_comm (par_mo _) f,
    ← mul_eq_nprod (Or.inr (noQ_mo _)), ← mul_eq_nprod (Or.inl (noP_mo _)), ← mul_eq_nprod (Or.inl (noP_hT _ _)), mul_assoc]

theorem mpar_split (b : Mon O) : V.mpar b = V.mpar ⟨b.q, 0, 0, 0⟩ + V.mpar ⟨0, b.p, 0, 0⟩ := by simp [Vars.mpar]

theorem mpar_eq {b : Mon O} (h : V.mpar b = 0) : V.mpar ⟨b.q, 0, 0, 0⟩ = V.mpar ⟨0, b.p, 0, 0⟩ := by
  rw [mpar_split] at h
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ h

/-- **The operators `f ↦ ± X f Y`, with `X` in the variables `q` and `Y` in the variables `p`**, commute with the products with even monomials. -/
theorem ad_sandwich {T : Op V K 𝕜} {a : ZMod 2} {X Y : V.HatOver K 𝕜} (hX : NoP X) (hY : NoQ Y) (hT : ∀ f, T f = X * gr V K 𝕜 a f * Y) {b : Mon O} (hb : V.mpar b = 0) : ad T (mo V K 𝕜 b) = 0 := by
  refine LinearMap.ext fun f => ?_
  rw [ad_apply, hT, hT, nprod_mo, nprod_mo, LinearMap.zero_apply, sub_eq_zero]
  have hQ := par_mo (V := V) (K := K) (𝕜 := 𝕜) ⟨b.q, 0, 0, 0⟩
  have hP := par_mo (V := V) (K := K) (𝕜 := 𝕜) ⟨0, b.p, 0, 0⟩
  have nQ := noP_mo (V := V) (K := K) (𝕜 := 𝕜) b.q
  have nP := noQ_mo (V := V) (K := K) (𝕜 := 𝕜) b.p
  rw [mpar_eq hb] at hQ
  generalize V.mpar ⟨0, b.p, 0, 0⟩ = c at *
  generalize mo V K 𝕜 ⟨b.q, 0, 0, 0⟩ = Q at *
  generalize mo V K 𝕜 ⟨0, b.p, 0, 0⟩ = P at *
  have e1 : Q * gr V K 𝕜 c X = X * Q := by rw [mul_eq_nprod (Or.inl nQ), mul_eq_nprod (Or.inl hX), nprod_comm hQ, gr_self]
  have e2 : gr V K 𝕜 c Y * P = P * Y := by rw [mul_eq_nprod (Or.inr nP), mul_eq_nprod (Or.inr hY), nprod_comm hP]
  simp only [map_mul, par_hT, hQ.gr, hP.gr]
  calc _ = oHT 𝕜 (V.dataHat K) b.h b.A * ((chi 𝕜 (a * c) * chi 𝕜 (a * c)) • (X * Q * gr V K 𝕜 a (gr V K 𝕜 c f) * (P * Y))) := by
        rw [← mul_assoc X, hT_comm]
        simp only [mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = _ := by rw [chi_mul_self, one_smul, ← e1, ← e2, gr_gr]; simp only [mul_assoc]

/-! ## 5. The multiplications -/

/-- One commutator of a multiplication gains one power of `ħ`. -/
theorem raise_ad_R {j k : ℤ} {b g : V.HatOver K 𝕜} (hb : b ∈ oGe 𝕜 (V.dataHat K) j) (hg : g ∈ oGe 𝕜 (V.dataHat K) k) : Raise (k + j + 1) (ad (R g) b) := fun i f hf => by
  have h1 := mul_sub_nprod_mem (oGe_nprod hb hf) hg
  have h2 := oGe_nprod hb (mul_sub_nprod_mem hf hg)
  rw [nprod_sub, ← nprod_assoc] at h2
  have h3 := sub_mem (oGe_anti (show i + (k + j + 1) ≤ _ by omega) h1) (oGe_anti (show i + (k + j + 1) ≤ _ by omega) h2)
  rwa [sub_sub_sub_cancel_right] at h3

theorem raise_ad_L {j k : ℤ} {b g : V.HatOver K 𝕜} (h0 : Par 0 b) (hb : b ∈ oGe 𝕜 (V.dataHat K) j) (hg : g ∈ oGe 𝕜 (V.dataHat K) k) : Raise (k + j + 1) (ad (L g) b) := fun i f hf => by
  have h1 := mul_sub_nprod_mem hg (oGe_nprod hb hf)
  have h2 := oGe_nprod hb (mul_sub_nprod_mem hg hf)
  rw [nprod_sub, ← nprod_assoc, h0.nprod_comm g, nprod_assoc] at h2
  have h3 := sub_mem (oGe_anti (show i + (k + j + 1) ≤ _ by omega) h1) (oGe_anti (show i + (k + j + 1) ≤ _ by omega) h2)
  rwa [sub_sub_sub_cancel_right] at h3

theorem raise_R {k : ℤ} {g : V.HatOver K 𝕜} (hg : g ∈ oGe 𝕜 (V.dataHat K) k) : Raise k (R g) := fun _ _ hf => oGe_mul (isWeyl_dataHat V K) hf hg
theorem raise_L {k : ℤ} {g : V.HatOver K 𝕜} (hg : g ∈ oGe 𝕜 (V.dataHat K) k) : Raise k (L g) := fun i _ hf => add_comm k i ▸ oGe_mul (isWeyl_dataHat V K) hg hf

theorem ord_R_letter {m : Mon O} (hh : m.h = 0) (hq : m.q.degree ≤ 1) (N : ℕ) : Ord N 0 (R (mo V K 𝕜 m)) := by
  have hx : mo V K 𝕜 m ∈ oGe 𝕜 (V.dataHat K) 0 := hh ▸ mo_mem m
  cases N with
  | zero => exact raise_R hx
  | succ N =>
    refine ⟨raise_R hx, fun b hb => Ord.of_comm (raise_ad_R (mo_mem b) hx) (fun b' hb' => ?_) N⟩
    obtain ⟨a, ha⟩ : ∃ a, a = V.mpar ⟨0, b.p, 0, 0⟩ := ⟨_, rfl⟩
    refine ad_sandwich (a := a) (X := oHT 𝕜 (V.dataHat K) b.h b.A * mo V K 𝕜 ⟨b.q, 0, 0, 0⟩) (Y := mo V K 𝕜 ⟨0, b.p, 0, 0⟩ * mo V K 𝕜 m - gr V K 𝕜 a (mo V K 𝕜 m) * mo V K 𝕜 ⟨0, b.p, 0, 0⟩)
      ((noP_hT _ _).mul (noP_mo _)) (fun n hn => ?_) (fun f => ?_) hb'
    · have hP : mo V K 𝕜 ⟨0, b.p, 0, 0⟩ ∈ oGe 𝕜 (V.dataHat K) 0 := mo_mem _
      have hx' : gr V K 𝕜 a (mo V K 𝕜 m) ∈ oGe 𝕜 (V.dataHat K) 0 := fun n hn => hx n (gr_ne hn)
      have e : nprod (mo V K 𝕜 ⟨0, b.p, 0, 0⟩) (mo V K 𝕜 m) = nprod (gr V K 𝕜 a (mo V K 𝕜 m)) (mo V K 𝕜 ⟨0, b.p, 0, 0⟩) := ha ▸ nprod_comm (par_mo _) _
      have h1 : 1 ≤ n.h := by
        have h2 := sub_mem (mul_sub_nprod_mem hP hx) (mul_sub_nprod_mem hx' hP)
        rw [e, sub_sub_sub_cancel_right] at h2
        exact h2 n hn
      by_cases h2 : (mo V K 𝕜 ⟨0, b.p, 0, 0⟩ * mo V K 𝕜 m).1 n = 0
      · have h3 : (gr V K 𝕜 a (mo V K 𝕜 m) * mo V K 𝕜 ⟨0, b.p, 0, 0⟩).1 n ≠ 0 := fun h3 => hn (by
          change (mo V K 𝕜 ⟨0, b.p, 0, 0⟩ * mo V K 𝕜 m).1 n - (gr V K 𝕜 a (mo V K 𝕜 m) * mo V K 𝕜 ⟨0, b.p, 0, 0⟩).1 n = 0
          rw [h2, h3, sub_zero])
        obtain ⟨k, k', a1, a2, a3⟩ := HatOver.exists_of_mul_ne h3
        rw [mo_ne (gr_ne a1), mo_ne a2] at a3
        exact (WHat.contr_letter a3 h1 hh rfl).1 (by simpa using hq)
      · obtain ⟨k, k', a1, a2, a3⟩ := HatOver.exists_of_mul_ne h2
        rw [mo_ne a1, mo_ne a2] at a3
        exact (WHat.contr_letter a3 h1 rfl hh).1 (by simpa using hq)
    · rw [ad_apply, R_apply, R_apply, nprod_mo, nprod_mo, ← ha, map_mul, mul_sub]
      simp only [mul_assoc]

theorem ord_L_letter {m : Mon O} (hh : m.h = 0) (hp : m.p.degree ≤ 1) (N : ℕ) : Ord N 0 (L (mo V K 𝕜 m)) := by
  have hx : mo V K 𝕜 m ∈ oGe 𝕜 (V.dataHat K) 0 := hh ▸ mo_mem m
  cases N with
  | zero => exact raise_L hx
  | succ N =>
    refine ⟨raise_L hx, fun b hb => Ord.of_comm (raise_ad_L (hb ▸ par_mo b) (mo_mem b) hx) (fun b' hb' => ?_) N⟩
    obtain ⟨a, ha⟩ : ∃ a, a = V.mpar ⟨0, b.p, 0, 0⟩ := ⟨_, rfl⟩
    have nY : NoP (mo V K 𝕜 m * mo V K 𝕜 ⟨b.q, 0, 0, 0⟩ - mo V K 𝕜 ⟨b.q, 0, 0, 0⟩ * gr V K 𝕜 a (mo V K 𝕜 m)) := fun n hn => by
      have hQ : mo V K 𝕜 ⟨b.q, 0, 0, 0⟩ ∈ oGe 𝕜 (V.dataHat K) 0 := mo_mem _
      have hx' : gr V K 𝕜 a (mo V K 𝕜 m) ∈ oGe 𝕜 (V.dataHat K) 0 := fun n hn => hx n (gr_ne hn)
      have e : nprod (mo V K 𝕜 ⟨b.q, 0, 0, 0⟩) (gr V K 𝕜 a (mo V K 𝕜 m)) = nprod (mo V K 𝕜 m) (mo V K 𝕜 ⟨b.q, 0, 0, 0⟩) := by
        rw [nprod_comm (par_mo _), mpar_eq hb, ← ha, gr_self]
      have h1 : 1 ≤ n.h := by
        have h2 := sub_mem (mul_sub_nprod_mem hx hQ) (mul_sub_nprod_mem hQ hx')
        rw [e, sub_sub_sub_cancel_right] at h2
        exact h2 n hn
      by_cases h2 : (mo V K 𝕜 m * mo V K 𝕜 ⟨b.q, 0, 0, 0⟩).1 n = 0
      · have h3 : (mo V K 𝕜 ⟨b.q, 0, 0, 0⟩ * gr V K 𝕜 a (mo V K 𝕜 m)).1 n ≠ 0 := fun h3 => hn (by
          change (mo V K 𝕜 m * mo V K 𝕜 ⟨b.q, 0, 0, 0⟩).1 n - (mo V K 𝕜 ⟨b.q, 0, 0, 0⟩ * gr V K 𝕜 a (mo V K 𝕜 m)).1 n = 0
          rw [h2, h3, sub_zero])
        obtain ⟨k, k', a1, a2, a3⟩ := HatOver.exists_of_mul_ne h3
        rw [mo_ne a1, mo_ne (gr_ne a2)] at a3
        exact (WHat.contr_letter a3 h1 rfl hh).2 (by simpa using hp)
      · obtain ⟨k, k', a1, a2, a3⟩ := HatOver.exists_of_mul_ne h2
        rw [mo_ne a1, mo_ne a2] at a3
        exact (WHat.contr_letter a3 h1 hh rfl).2 (by simpa using hp)
    refine ad_sandwich (a := a) (X := oHT 𝕜 (V.dataHat K) b.h b.A * (mo V K 𝕜 m * mo V K 𝕜 ⟨b.q, 0, 0, 0⟩ - mo V K 𝕜 ⟨b.q, 0, 0, 0⟩ * gr V K 𝕜 a (mo V K 𝕜 m))) (Y := mo V K 𝕜 ⟨0, b.p, 0, 0⟩)
      ((noP_hT _ _).mul nY) (noQ_mo _) (fun f => ?_) hb'
    rw [ad_apply, L_apply, L_apply, nprod_mo, nprod_mo, ← ha, map_mul, ← mul_assoc (mo V K 𝕜 m), hT_comm, mul_sub, sub_mul, sub_mul]
    simp only [mul_assoc]

theorem R_mul (x y : V.HatOver K 𝕜) : R (x * y) = R y * R x := LinearMap.ext fun f => (mul_assoc f x y).symm
theorem L_mul (x y : V.HatOver K 𝕜) : L (x * y) = L x * L y := LinearMap.ext fun f => mul_assoc x y f

theorem noP_one : NoP (1 : V.HatOver K 𝕜) := noP_hT (V := V) (K := K) (𝕜 := 𝕜) 0 0
theorem noQ_one : NoQ (1 : V.HatOver K 𝕜) := noQ_hT (V := V) (K := K) (𝕜 := 𝕜) 0 0

theorem ord_hT (h : ℤ) (A : ℝ) (N : ℕ) : Ord N h (L (oHT 𝕜 (V.dataHat K) h A)) :=
  Ord.of_comm (raise_L (oHT_mem_oGe (isWeyl_dataHat V K) le_rfl A)) (fun _ hb => ad_sandwich (a := 0) (noP_hT h A) noQ_one (fun f => by rw [gr_zero, mul_one]; rfl) hb) N

theorem R_hT (h : ℤ) (A : ℝ) : R (oHT 𝕜 (V.dataHat K) h A) = L (oHT 𝕜 (V.dataHat K) h A) := LinearMap.ext fun f => hT_comm h A f

theorem mo_cons_q {o : O} {l : List O} (h : Ordered (o :: l)) : mo V K 𝕜 ⟨cnt (o :: l), 0, 0, 0⟩ = mo V K 𝕜 ⟨Finsupp.single o 1, 0, 0, 0⟩ * mo V K 𝕜 ⟨cnt l, 0, 0, 0⟩ :=
  (mo_mul (by rw [← prod_q _ h, List.map_cons, List.prod_cons, prod_q _ (List.pairwise_cons.1 h).2]; rfl)).symm

theorem mo_cons_p {o : O} {l : List O} (h : Ordered (o :: l)) : mo V K 𝕜 ⟨0, cnt (o :: l), 0, 0⟩ = mo V K 𝕜 ⟨0, Finsupp.single o 1, 0, 0⟩ * mo V K 𝕜 ⟨0, cnt l, 0, 0⟩ :=
  (mo_mul (by rw [← prod_p _ h, List.map_cons, List.prod_cons, prod_p _ (List.pairwise_cons.1 h).2]; rfl)).symm

/-- **The multiplications with a monomial.** -/
theorem ord_mo (m : Mon O) (N : ℕ) : Ord N m.h (R (mo V K 𝕜 m)) ∧ Ord N m.h (L (mo V K 𝕜 m)) := by
  have d : ∀ o : O, (Finsupp.single o 1 : O →₀ ℕ).degree ≤ 1 := fun o => by simp
  have one : Ord N 0 (R (mo V K 𝕜 0)) ∧ Ord N 0 (L (mo V K 𝕜 0)) := ⟨by have := ord_hT (V := V) (K := K) (𝕜 := 𝕜) 0 0 N; rwa [← R_hT] at this, ord_hT 0 0 N⟩
  have hq : ∀ l : List O, Ordered l → Ord N 0 (R (mo V K 𝕜 ⟨cnt l, 0, 0, 0⟩)) ∧ Ord N 0 (L (mo V K 𝕜 ⟨cnt l, 0, 0, 0⟩)) := fun l => by
    induction l with
    | nil => exact fun _ => one
    | cons o l ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih (List.pairwise_cons.1 h).2
      rw [mo_cons_q h, R_mul, L_mul]
      exact ⟨h1.mul (ord_R_letter rfl (d o) N), (ord_L_letter rfl (by simp) N).mul h2⟩
  have hp : ∀ l : List O, Ordered l → Ord N 0 (R (mo V K 𝕜 ⟨0, cnt l, 0, 0⟩)) ∧ Ord N 0 (L (mo V K 𝕜 ⟨0, cnt l, 0, 0⟩)) := fun l => by
    induction l with
    | nil => exact fun _ => one
    | cons o l ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih (List.pairwise_cons.1 h).2
      rw [mo_cons_p h, R_mul, L_mul]
      exact ⟨h1.mul (ord_R_letter rfl (by simp) N), (ord_L_letter rfl (d o) N).mul h2⟩
  obtain ⟨l, hl, e⟩ := exists_ordered m.q
  obtain ⟨l', hl', e'⟩ := exists_ordered m.p
  have h1 := hq l hl
  have h2 := hp l' hl'
  rw [e] at h1
  rw [e'] at h2
  rw [mo_eq m, R_mul, R_mul, L_mul, L_mul, R_hT]
  exact ⟨((h2.1.mul h1.1).mul (ord_hT _ _ N)).mono (by omega), ((ord_hT _ _ N).mul (h1.2.mul h2.2)).mono (by omega)⟩

theorem R_restr (s : Finset (Mon O)) (g : V.HatOver K 𝕜) : R (restrOver (D := V.dataHat K) (s : Set (Mon O)) g) = ∑ m ∈ s, g.1 m • R (mo V K 𝕜 m) := by
  refine LinearMap.ext fun f => ?_
  rw [R_apply, restrOver_eq_sum, Finset.mul_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun m _ => mul_smul_comm _ _ _

theorem L_restr (s : Finset (Mon O)) (g : V.HatOver K 𝕜) : L (restrOver (D := V.dataHat K) (s : Set (Mon O)) g) = ∑ m ∈ s, g.1 m • L (mo V K 𝕜 m) := by
  refine LinearMap.ext fun f => ?_
  rw [L_apply, restrOver_eq_sum, Finset.sum_mul, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun m _ => smul_mul_assoc _ _ _

theorem ord_coeff {N : ℕ} {r : ℤ} {a : 𝕜} {T : Op V K 𝕜} (h : a ≠ 0 → Ord N r T) : Ord N r (a • T) := by
  by_cases h0 : a = 0
  · rw [h0, zero_smul]; exact Ord.zero _ _
  · exact (h h0).smul a

/-- **The multiplications with a series.** -/
theorem ord_R {r : ℤ} {g : V.HatOver K 𝕜} (hg : g ∈ oGe 𝕜 (V.dataHat K) r) (N : ℕ) : Ord N r (R g) :=
  Ord.lim (U := fun s => R (restrOver (D := V.dataHat K) (s : Set (Mon O)) g)) (fun s => by
    rw [R_restr]; exact Ord.sum _ _ fun m _ => ord_coeff fun h => (ord_mo m N).1.mono (hg m h)) fun f => (ConvOver.const f).mul (conv_restrOver g)

theorem ord_L {r : ℤ} {g : V.HatOver K 𝕜} (hg : g ∈ oGe 𝕜 (V.dataHat K) r) (N : ℕ) : Ord N r (L g) :=
  Ord.lim (U := fun s => L (restrOver (D := V.dataHat K) (s : Set (Mon O)) g)) (fun s => by
    rw [L_restr]; exact Ord.sum _ _ fun m _ => ord_coeff fun h => (ord_mo m N).2.mono (hg m h)) fun f => (conv_restrOver g).mul (ConvOver.const f)

/-- **The commutator with an even series.** -/
theorem Ord.ad {N : ℕ} {r j : ℤ} {T : Op V K 𝕜} (hT : Cont T) (h : Ord (N + 1) r T) {F : V.HatOver K 𝕜} (h0 : Par 0 F) (hF : F ∈ oGe 𝕜 (V.dataHat K) j) : Ord N (r + j + 1) (ad T F) :=
  Ord.lim (U := fun s => HatOver.ad T (restrOver (D := V.dataHat K) (s : Set (Mon O)) F)) (fun s => by
    rw [restrOver_eq_sum, ad_sum]
    refine Ord.sum _ _ fun m _ => ?_
    rw [ad_smul]
    exact ord_coeff fun hm => (h.2 m (h0 m hm)).mono (by have := hF m hm; omega)) fun f =>
    (hT _ _ (conv_nprod (conv_restrOver F) (ConvOver.const f))).sub (conv_nprod (conv_restrOver F) (ConvOver.const _))

/-- **The commutators with an even `F ∈ ħ⁻¹ W₊` do not lower the powers of `ħ`.** -/
theorem raise_iterate {F : V.HatOver K 𝕜} (h0 : Par 0 F) (hF : F ∈ oGe 𝕜 (V.dataHat K) (-1)) (N : ℕ) {r : ℤ} {T : Op V K 𝕜} (hT : Cont T) (h : Ord N r T) : Raise r ((fun T => HatOver.ad T F)^[N] T) := by
  induction N generalizing T with
  | zero => exact h
  | succ N ih =>
    rw [iterate_succ_apply]
    exact ih (hT.ad F) ((h.ad hT h0 hF).mono (by omega))

end SFT.Weyl.HatOver
