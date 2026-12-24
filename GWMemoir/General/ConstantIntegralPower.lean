import GWMemoir.General.WedgeProductManifold
import GWMemoir.P1Ori12

/-!
# The top power of a symplectic form on a vector space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12: the closed symplectic manifold `(Q, ω)` is oriented by `ω`, that is
by the top power `ωᵈ`, `2d = dim Q`; for a compatible almost complex structure `J` this is the complex orientation, with the positive bases
`(c₁, Jc₁, …, c_d, Jc_d)`.  This file is the linear algebra.

* `twoPower a d`: the power `a ∧ … ∧ a` of a `2`-form, of degree `2d`;
* `IsPaired a p`: `a(p_i, p_j) = 0` unless `i`, `j` belong to one pair `{2j, 2j+1}`, and `a(p_{2j}, p_{2j+1}) > 0`;
* **`twoPower_pos`**: `aᵈ(p) > 0` for a paired family `p`;
* `exists_isPaired`: for a compatible complex structure `J` there is a paired family `(c₁, Jc₁, …, c_d, Jc_d)`;
* **`twoPower_pos_of_complexBasis`**: `aᵈ(c₁, Jc₁, …, c_d, Jc_d) > 0` for every complex basis `c`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Module Polyfold

noncomputable section

namespace GWMemoir.General

section Power

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The powers of a `2`-form** `a`: `twoPower a d = a ∧ … ∧ a` (`d` factors), of degree `2d`. -/
def twoPower (a : V [⋀^Fin 2]→L[ℝ] ℝ) : ∀ d : ℕ, V [⋀^Fin (2 * d)]→L[ℝ] ℝ
  | 0 => haveI : IsEmpty (Fin (2 * 0)) := Fin.isEmpty
    ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin (2 * 0)) 1
  | d + 1 => altWedgeAt (twoPower a d) a

lemma twoPower_zero (a : V [⋀^Fin 2]→L[ℝ] ℝ) (p : Fin (2 * 0) → V) : twoPower a 0 p = 1 := rfl

lemma twoPower_succ (a : V [⋀^Fin 2]→L[ℝ] ℝ) (d : ℕ) : twoPower a (d + 1) = altWedgeAt (twoPower a d) a := rfl

/-- **A family of `d` pairs** `(p₀, p₁), (p₂, p₃), …` which are orthogonal to each other for `a`, with `a(p_{2j}, p_{2j+1}) > 0`. -/
structure IsPaired (a : V [⋀^Fin 2]→L[ℝ] ℝ) {N : ℕ} (p : Fin N → V) : Prop where
  orth : ∀ i j : Fin N, i.1 / 2 ≠ j.1 / 2 → a ![p i, p j] = 0
  pos : ∀ i j : Fin N, i.1 % 2 = 0 → j.1 = i.1 + 1 → 0 < a ![p i, p j]

/-- The term of the sum for `(aᵈ ∧ a)(p)` which belongs to the permutation `σ`. -/
def pairTerm (a : V [⋀^Fin 2]→L[ℝ] ℝ) (d : ℕ) (p : Fin (2 * d + 2) → V) (σ : Equiv.Perm (Fin (2 * d + 2))) : ℝ :=
  ((Equiv.Perm.sign σ : ℤ) : ℝ) * (twoPower a d (fun i => p (σ (Fin.castAdd 2 i))) * a (fun j => p (σ (Fin.natAdd (2 * d) j))))

lemma twoPower_succ_apply (a : V [⋀^Fin 2]→L[ℝ] ℝ) (d : ℕ) (p : Fin (2 * d + 2) → V) :
    twoPower a (d + 1) p = wedgeCoeff (2 * d) 2 * ∑ σ, pairTerm a d p σ := by
  rw [twoPower_succ]
  change altWedge (twoPower a d).toAlternatingMap a.toAlternatingMap p = _
  rw [altWedge_apply]
  rfl

lemma sign_mul_self_cast {n : ℕ} (σ : Equiv.Perm (Fin n)) : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- The restriction of a paired family to its first pairs is paired. -/
lemma IsPaired.castAdd {a : V [⋀^Fin 2]→L[ℝ] ℝ} {d : ℕ} {p : Fin (2 * d + 2) → V} (hp : IsPaired a p) : IsPaired a fun i => p (Fin.castAdd 2 i) :=
  ⟨fun i j hij => hp.orth _ _ hij, fun i j hi hij => hp.pos _ _ hi hij⟩

/-- **The term of a permutation which preserves the last pair is positive.** -/
lemma pairTerm_pos {a : V [⋀^Fin 2]→L[ℝ] ℝ} {d : ℕ} (ih : ∀ q : Fin (2 * d) → V, IsPaired a q → 0 < twoPower a d q) {p : Fin (2 * d + 2) → V}
    (hp : IsPaired a p) {σ : Equiv.Perm (Fin (2 * d + 2))} (hσ : ∀ i, 2 * d ≤ i.1 → 2 * d ≤ (σ i).1) : 0 < pairTerm a d p σ := by
  classical
  -- `σ` preserves the first block too
  have h1 : ∀ i : Fin (2 * d + 2), (σ i).1 < 2 * d → i.1 < 2 * d := fun i h => by
    by_contra h'; exact absurd (hσ i (not_lt.1 h')) (not_le.2 h)
  have h2 : ∀ i : Fin (2 * d + 2), i.1 < 2 * d → (σ i).1 < 2 * d := by
    let S : Finset (Fin (2 * d + 2)) := Finset.univ.filter fun i => 2 * d ≤ i.1
    have hS : S.image σ = S := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [Finset.card_image_of_injective _ σ.injective])
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ y (Finset.mem_filter.1 hy).2⟩
    intro i hi
    by_contra h'
    have : σ i ∈ S.image σ := by rw [hS]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.1 h'⟩
    obtain ⟨y, hy, hyi⟩ := Finset.mem_image.1 this
    rw [σ.injective hyi] at hy
    exact absurd (Finset.mem_filter.1 hy).2 (not_le.2 hi)
  let e : Fin (2 * d) ⊕ Fin 2 ≃ Fin (2 * d + 2) := finSumFinEquiv
  have hmaps : MapsTo (e.symm.permCongr σ) (range Sum.inl) (range Sum.inl) := by
    rintro _ ⟨i, rfl⟩
    have h3 : (σ (Fin.castAdd 2 i)).1 < 2 * d := h2 _ i.2
    refine ⟨⟨_, h3⟩, e.injective ?_⟩
    rw [Equiv.permCongr_apply, Equiv.apply_symm_apply]
    exact Fin.ext rfl
  obtain ⟨⟨τ, ρ⟩, hτ⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
  have hsg : Equiv.Perm.sign σ = Equiv.Perm.sign τ * Equiv.Perm.sign ρ := by
    rw [← Equiv.Perm.sign_permCongr e.symm σ, ← hτ]; exact Equiv.Perm.sign_sumCongr τ ρ
  have hl : ∀ i, σ (Fin.castAdd 2 i) = Fin.castAdd 2 (τ i) := fun i => by
    have := congrArg (fun f => e (f (Sum.inl i))) hτ
    simp only [Equiv.permCongr_apply, Equiv.apply_symm_apply] at this
    exact this.symm
  have hr : ∀ i, σ (Fin.natAdd (2 * d) i) = Fin.natAdd (2 * d) (ρ i) := fun i => by
    have := congrArg (fun f => e (f (Sum.inr i))) hτ
    simp only [Equiv.permCongr_apply, Equiv.apply_symm_apply] at this
    exact this.symm
  have e1 : twoPower a d (fun i => p (σ (Fin.castAdd 2 i))) = ((Equiv.Perm.sign τ : ℤ) : ℝ) * twoPower a d (fun i => p (Fin.castAdd 2 i)) := by
    simp only [hl]
    have := (twoPower a d).toAlternatingMap.map_perm (fun i => p (Fin.castAdd 2 i)) τ
    rw [Units.smul_def, zsmul_eq_mul] at this
    exact this
  have e2 : a (fun i => p (σ (Fin.natAdd (2 * d) i))) = ((Equiv.Perm.sign ρ : ℤ) : ℝ) * a (fun i => p (Fin.natAdd (2 * d) i)) := by
    simp only [hr]
    have := a.toAlternatingMap.map_perm (fun i => p (Fin.natAdd (2 * d) i)) ρ
    rw [Units.smul_def, zsmul_eq_mul] at this
    exact this
  have h4 : 0 < a (fun i => p (Fin.natAdd (2 * d) i)) := by
    have := hp.pos (Fin.natAdd (2 * d) 0) (Fin.natAdd (2 * d) 1) (by simp) (by simp)
    convert this using 2
    funext i; fin_cases i <;> rfl
  have h5 := ih _ hp.castAdd
  unfold pairTerm
  rw [e1, e2, hsg]
  have h6 : (((Equiv.Perm.sign τ * Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℝ) = ((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign ρ : ℤ) : ℝ) := by push_cast; ring
  rw [h6]
  have h7 := sign_mul_self_cast τ
  have h8 := sign_mul_self_cast ρ
  have : ((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign ρ : ℤ) : ℝ) * (((Equiv.Perm.sign τ : ℤ) : ℝ) * twoPower a d (fun i => p (Fin.castAdd 2 i)) *
      (((Equiv.Perm.sign ρ : ℤ) : ℝ) * a (fun i => p (Fin.natAdd (2 * d) i)))) =
      (((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) * (((Equiv.Perm.sign ρ : ℤ) : ℝ) * ((Equiv.Perm.sign ρ : ℤ) : ℝ)) *
        (twoPower a d (fun i => p (Fin.castAdd 2 i)) * a (fun i => p (Fin.natAdd (2 * d) i))) := by ring
  rw [this, h7, h8]
  simpa using mul_pos h5 h4

/-- The exchange of the pair `j` with the last pair. -/
private def pairSwap (d j : ℕ) (hj : j ≤ d) : Equiv.Perm (Fin (2 * d + 2)) :=
  Equiv.swap ⟨2 * j, by omega⟩ ⟨2 * d, by omega⟩ * Equiv.swap ⟨2 * j + 1, by omega⟩ ⟨2 * d + 1, by omega⟩

private lemma pairSwap_val (d j : ℕ) (hj : j ≤ d) (i : Fin (2 * d + 2)) :
    (pairSwap d j hj i).1 = if i.1 / 2 = j then 2 * d + i.1 % 2 else if i.1 / 2 = d then 2 * j + i.1 % 2 else i.1 := by
  obtain ⟨i, hi⟩ := i
  simp only [pairSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> simp_all <;> omega

private lemma sign_pairSwap (d j : ℕ) (hj : j ≤ d) : Equiv.Perm.sign (pairSwap d j hj) = 1 := by
  rcases hj.eq_or_lt with rfl | h
  · simp [pairSwap]
  · rw [pairSwap, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap, Equiv.Perm.sign_swap]
    · rfl
    · simp only [ne_eq, Fin.ext_iff]; omega
    · simp only [ne_eq, Fin.ext_iff]; omega

private lemma isPaired_pairSwap {a : V [⋀^Fin 2]→L[ℝ] ℝ} {d : ℕ} {p : Fin (2 * d + 2) → V} (hp : IsPaired a p) (j : ℕ) (hj : j ≤ d) :
    IsPaired a (p ∘ pairSwap d j hj) := by
  refine ⟨fun x y hxy => hp.orth _ _ ?_, fun x y hx hxy => hp.pos _ _ ?_ ?_⟩
  · rw [pairSwap_val, pairSwap_val]; split_ifs <;> omega
  · rw [pairSwap_val]; split_ifs <;> omega
  · rw [pairSwap_val, pairSwap_val]; split_ifs <;> omega

/-- **All terms are nonnegative.** -/
lemma pairTerm_nonneg {a : V [⋀^Fin 2]→L[ℝ] ℝ} {d : ℕ} (ih : ∀ q : Fin (2 * d) → V, IsPaired a q → 0 < twoPower a d q) {p : Fin (2 * d + 2) → V}
    (hp : IsPaired a p) (σ : Equiv.Perm (Fin (2 * d + 2))) : 0 ≤ pairTerm a d p σ := by
  set x := σ (Fin.natAdd (2 * d) 0) with hx
  set y := σ (Fin.natAdd (2 * d) 1) with hy
  by_cases hxy : x.1 / 2 = y.1 / 2
  · have hj : x.1 / 2 ≤ d := by have := x.2; omega
    set s := pairSwap d (x.1 / 2) hj
    have hss : ∀ i, s (s i) = i := fun i => Fin.ext (by
      rw [pairSwap_val, pairSwap_val]
      split_ifs <;> omega)
    have h1 : pairTerm a d p σ = pairTerm a d (p ∘ s) (s * σ) := by
      unfold pairTerm
      rw [Equiv.Perm.sign_mul, sign_pairSwap, one_mul]
      simp only [Function.comp_apply, Equiv.Perm.mul_apply, hss]
    rw [h1]
    refine (pairTerm_pos ih (isPaired_pairSwap hp _ hj) fun i hi => ?_).le
    have hi' : i = Fin.natAdd (2 * d) 0 ∨ i = Fin.natAdd (2 * d) 1 := by
      have := i.2
      rcases (by omega : i.1 = 2 * d ∨ i.1 = 2 * d + 1) with h | h
      · exact Or.inl (Fin.ext (by simpa using h))
      · exact Or.inr (Fin.ext (by simpa using h))
    rw [Equiv.Perm.mul_apply, pairSwap_val]
    rcases hi' with rfl | rfl
    · rw [← hx, if_pos rfl]; omega
    · rw [← hy, if_pos hxy.symm]; omega
  · have h0 : a (fun j => p (σ (Fin.natAdd (2 * d) j))) = 0 := by
      have := hp.orth x y hxy
      convert this using 2
      funext i; fin_cases i <;> rfl
    unfold pairTerm
    rw [h0, mul_zero, mul_zero]

/-- **`aᵈ` is positive on paired families.** -/
theorem twoPower_pos {a : V [⋀^Fin 2]→L[ℝ] ℝ} : ∀ {d : ℕ} {p : Fin (2 * d) → V} (_ : IsPaired a p), 0 < twoPower a d p
  | 0, p, _ => by rw [twoPower_zero]; exact one_pos
  | d + 1, p, hp => by
    have ih : ∀ q : Fin (2 * d) → V, IsPaired a q → 0 < twoPower a d q := fun q hq => twoPower_pos hq
    have h := twoPower_succ_apply a d p
    rw [h]
    refine mul_pos (by unfold wedgeCoeff; positivity) (Finset.sum_pos' (fun σ _ => pairTerm_nonneg ih hp σ) ⟨1, Finset.mem_univ _, ?_⟩)
    exact pairTerm_pos ih hp fun i hi => hi

end Power

/-! ## 2. Compatible complex structures -/

section Compatible

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {a : V [⋀^Fin 2]→L[ℝ] ℝ} {J : Module.End ℝ V}

/-- **Compatibility** of a complex structure `J` with a `2`-form `a`. -/
structure IsCompatibleForm (a : V [⋀^Fin 2]→L[ℝ] ℝ) (J : Module.End ℝ V) : Prop where
  sq : J * J = -1
  inv : ∀ v w, a ![J v, J w] = a ![v, w]
  pos : ∀ v, v ≠ 0 → 0 < a ![v, J v]

/-- The family `(c₁, Jc₁, …, c_d, Jc_d)`, with indices in `Fin (2 d)`. -/
def realFamily (J : Module.End ℝ V) {d : ℕ} (c : Fin d → V) (i : Fin (2 * d)) : V := (J ^ (i.1 % 2)) (c ⟨i.1 / 2, by omega⟩)

lemma realFamily_eq (J : Module.End ℝ V) {d : ℕ} (c : Fin d → V) (i : Fin (d * 2)) : p1orcRe J c i = realFamily J c (Fin.cast (Nat.mul_comm d 2) i) := by
  rfl

lemma form_zero_right (v : V) : a ![v, 0] = 0 := a.map_coord_zero (m := ![v, 0]) 1 rfl

lemma form_zero_left (v : V) : a ![0, v] = 0 := a.map_coord_zero (m := ![0, v]) 0 rfl

lemma form_swap (v w : V) : a ![v, w] = -a ![w, v] := by
  have := a.toAlternatingMap.map_swap ![w, v] (i := 0) (j := 1) (by decide)
  have h1 : ![w, v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v, w] := by funext i; fin_cases i <;> rfl
  rw [h1] at this
  exact this

/-- The linear form `v ↦ a(v, w)`. -/
def formLeft (a : V [⋀^Fin 2]→L[ℝ] ℝ) (w : V) : V →ₗ[ℝ] ℝ where
  toFun v := a ![v, w]
  map_add' v v' := by
    have h : ∀ u : V, Function.update ![0, w] 0 u = ![u, w] := fun u => by funext i; fin_cases i <;> rfl
    have := a.toAlternatingMap.map_update_add ![0, w] 0 v v'
    rw [h, h, h] at this
    exact this
  map_smul' r v := by
    have h : ∀ u : V, Function.update ![0, w] 0 u = ![u, w] := fun u => by funext i; fin_cases i <;> rfl
    have := a.toAlternatingMap.map_update_smul ![0, w] 0 r v
    rw [h, h] at this
    exact this

/-- **Paired families `(c₁, Jc₁, …, c_d, Jc_d)`** exist for every `d` with `2d ≤ dim V`. -/
theorem exists_isPaired (hJ : IsCompatibleForm a J) : ∀ d : ℕ, 2 * d ≤ finrank ℝ V → ∃ c : Fin d → V, IsPaired a (realFamily J c)
  | 0, _ => ⟨fun i => i.elim0, ⟨fun i => absurd i.2 (by omega), fun i => absurd i.2 (by omega)⟩⟩
  | d + 1, hd => by
    obtain ⟨c, hc⟩ := exists_isPaired hJ d (by omega)
    -- a vector orthogonal to the span of the family
    let L : V →ₗ[ℝ] (Fin (2 * d) → ℝ) := LinearMap.pi fun i => formLeft a (realFamily J c i)
    have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_fin_fun]; omega)
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hker
    have hvc : ∀ i, a ![v, realFamily J c i] = 0 := fun i => congrFun (LinearMap.mem_ker.1 hv) i
    have hJ2 : ∀ w, J (J w) = -w := fun w => p1orc_J_J hJ.sq w
    have hneg : ∀ w w', a ![-w, w'] = -a ![w, w'] := fun w w' => (formLeft a w').map_neg w
    have h0 : ∀ j : Fin d, a ![v, c j] = 0 := fun j => by
      have := hvc ⟨2 * j.1, by omega⟩
      have e : realFamily J c ⟨2 * j.1, by omega⟩ = c j := by
        unfold realFamily
        simp only [Nat.mul_mod_right, pow_zero, Module.End.one_apply]
        congr 1; exact Fin.ext (by simp)
      rwa [e] at this
    have h1 : ∀ j : Fin d, a ![v, J (c j)] = 0 := fun j => by
      have := hvc ⟨2 * j.1 + 1, by omega⟩
      have e : realFamily J c ⟨2 * j.1 + 1, by omega⟩ = J (c j) := by
        unfold realFamily
        have e1 : (2 * j.1 + 1) % 2 = 1 := by omega
        simp only [e1, pow_one]
        congr 2; exact Fin.ext (by simp only; omega)
      rwa [e] at this
    have h2 : ∀ j : Fin d, a ![J v, J (c j)] = 0 := fun j => by rw [hJ.inv, h0]
    have h3 : ∀ j : Fin d, a ![J v, c j] = 0 := fun j => by
      have := hJ.inv (J v) (c j)
      rw [hJ2, hneg, h1, neg_zero] at this
      exact this.symm
    let c' : Fin (d + 1) → V := Fin.snoc (α := fun _ => V) c v
    have hlast : c' (Fin.last d) = v := Fin.snoc_last (α := fun _ => V) (x := v) (p := c)
    have hcast : ∀ j : Fin d, c' j.castSucc = c j := fun j => Fin.snoc_castSucc (α := fun _ => V) (x := v) (p := c) j
    have hpow : ∀ (k : ℕ) (w : V), (J ^ (k % 2)) w = if k % 2 = 0 then w else J w := fun k w => by
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
    -- the value on two members
    have key : ∀ (j : Fin d) (k l : ℕ), a ![(J ^ (k % 2)) v, (J ^ (l % 2)) (c j)] = 0 := fun j k l => by
      rw [hpow, hpow]; split_ifs; exacts [h0 j, h1 j, h3 j, h2 j]
    have hval : ∀ i : Fin (2 * (d + 1)), (∃ h : i.1 < 2 * d, realFamily J c' i = realFamily J c ⟨i.1, h⟩) ∨
        i.1 / 2 = d ∧ realFamily J c' i = (J ^ (i.1 % 2)) v := fun i => by
      rcases lt_or_ge i.1 (2 * d) with h | h
      · refine Or.inl ⟨h, ?_⟩
        unfold realFamily
        congr 1
        have : (⟨i.1 / 2, by omega⟩ : Fin (d + 1)) = (⟨i.1 / 2, by omega⟩ : Fin d).castSucc := rfl
        rw [this, hcast]
      · have h' : i.1 / 2 = d := by have := i.2; omega
        refine Or.inr ⟨h', ?_⟩
        unfold realFamily
        congr 1
        have : (⟨i.1 / 2, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext h'
        rw [this, hlast]
    refine ⟨c', ⟨fun i j hij => ?_, fun i j hi hij => ?_⟩⟩
    · rcases hval i with ⟨h, e⟩ | ⟨h, e⟩ <;> rcases hval j with ⟨h', e'⟩ | ⟨h', e'⟩ <;> rw [e, e']
      · exact hc.orth _ _ hij
      · rw [form_swap]
        rw [show a ![(J ^ (j.1 % 2)) v, realFamily J c ⟨i.1, h⟩] = 0 from key _ _ _, neg_zero]
      · exact key _ _ _
      · exact absurd (h.trans h'.symm) hij
    · rcases hval i with ⟨h, e⟩ | ⟨h, e⟩ <;> rcases hval j with ⟨h', e'⟩ | ⟨h', e'⟩ <;> rw [e, e']
      · exact hc.pos _ _ hi hij
      · omega
      · omega
      · have hj : j.1 % 2 = 1 := by omega
        rw [hi, hj, pow_zero, pow_one]
        exact hJ.pos v hv0

private lemma wedge_cast {N N' : ℕ} (h : N = N') (p : Fin N → V) (h1 : N = finrank ℝ V) (h2 : N' = finrank ℝ V) :
    wedge p h1 = wedge (fun i : Fin N' => p (Fin.cast h.symm i)) h2 := by subst h; rfl

/-- If `q₁ ∧ … ∧ q_N = t p₁ ∧ … ∧ p_N` then `f(q) = t f(p)` for every top form `f`. -/
lemma apply_eq_of_wedge {N : ℕ} (hN : N = finrank ℝ V) (f : V [⋀^Fin N]→ₗ[ℝ] ℝ) {p q : Fin N → V} (hp : LinearIndependent ℝ p) {t : ℝ}
    (e : wedge q hN = t • wedge p hN) : f q = t * f p := by
  obtain ⟨u, hu⟩ : ∃ u : Basis (Fin N) ℝ V, ⇑u = p :=
    ⟨basisOfLinearIndependentOfCardEqFinrank' p hp (by rw [Fintype.card_fin]; exact hN), coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _⟩
  have h1 : f q = f u * u.det q := by
    have := congrArg (fun g : V [⋀^Fin N]→ₗ[ℝ] ℝ => g q) (AlternatingMap.eq_smul_basis_det u f)
    simpa only [AlternatingMap.smul_apply, smul_eq_mul] using this
  have h2 : u.det q = t := by
    rw [wedge_eq_det_smul' u q hN, hu] at e
    exact smul_left_injective ℝ ((wedge_ne_zero_iff hN).2 hp) e
  rw [h1, h2, hu, mul_comm]

lemma wedge_p1orcRe {d : ℕ} (c : Fin d → V) (h1 : d * 2 = finrank ℝ V) (h2 : 2 * d = finrank ℝ V) : wedge (p1orcRe J c) h1 = wedge (realFamily J c) h2 :=
  (wedge_cast (Nat.mul_comm d 2) (p1orcRe J c) h1 h2).trans (congrArg (fun p => wedge p h2) (funext fun i => realFamily_eq J c (Fin.cast (Nat.mul_comm 2 d) i)))

lemma linearIndependent_p1orcRe_iff {d : ℕ} (c : Fin d → V) : LinearIndependent ℝ (p1orcRe J c) ↔ LinearIndependent ℝ (realFamily J c) := by
  have e : p1orcRe J c = realFamily J c ∘ finCongr (Nat.mul_comm d 2) := funext fun i => realFamily_eq J c i
  rw [e, linearIndependent_equiv]

/-- **`aᵈ(c₁, Jc₁, …, c_d, Jc_d) > 0`** for every complex basis `c` of `(V, J)`, `2d = dim V`. -/
theorem twoPower_pos_of_complexBasis (hJ : IsCompatibleForm a J) {d : ℕ} {c : Fin d → V} (hc : P1orcBasis J c) : 0 < twoPower a d (realFamily J c) := by
  have hd : finrank ℝ V = 2 * d := by have := hc.card; omega
  obtain ⟨c₀, hc₀⟩ := exists_isPaired hJ d hd.ge
  have hp : 0 < twoPower a d (realFamily J c₀) := twoPower_pos hc₀
  have hli : LinearIndependent ℝ (realFamily J c₀) := by
    by_contra h
    exact hp.ne' ((twoPower a d).toAlternatingMap.map_linearDependent _ h)
  have hc₀' : P1orcBasis J c₀ := ⟨(linearIndependent_p1orcRe_iff c₀).2 hli, hc.card⟩
  obtain ⟨t, ht, e⟩ := p1orc_wedge_eq_pos_smul hJ.sq hc₀' hc
  rw [wedge_p1orcRe c hc.2 hd.symm, wedge_p1orcRe c₀ hc₀'.2 hd.symm] at e
  have h1 : twoPower a d (realFamily J c) = t * twoPower a d (realFamily J c₀) := apply_eq_of_wedge hd.symm (twoPower a d).toAlternatingMap hli e
  rw [h1]
  exact mul_pos ht hp

end Compatible

end GWMemoir.General
