import SFT.Forms

/-!
# The form `λ ∧ ω^m` and the Reeb vector, on a vector space

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §18.1, pointwise linear algebra.

Let `λ` be a linear form and `ω` an alternating bilinear form on a vector space `V` of dimension
`2m + 1`.  The `(2m+1)`-form `λ ∧ ω^m` is
`(λ ∧ ω^m)(v₀, …, v_{2m}) = 2^{-m} ∑_σ sign(σ) λ(v_{σ0}) ω(v_{σ1}, v_{σ2}) ⋯ ω(v_{σ(2m-1)}, v_{σ(2m)})`,
the usual expression of a wedge product.  The `2m + 1` arguments are indexed here by
`Option (Fin m × Fin 2)`: `none` is the place of `λ`, and `(i, 0)`, `(i, 1)` the places of the
`i`-th factor `ω`.

## Main definitions and results

* `oneL λ`, `twoL ω`: a `1`-form as a linear map, a `2`-form as a bilinear map.
* `IsReebVector`, `reebMap`: the Reeb vector, and the map `v ↦ ω(v, ·) + λ(v) λ` which computes it.
* `lamOmPow m l w`: the form `λ ∧ ω^m`.
* `lamOmPow_ne_zero_of_symplecticTuple`: it is nonzero if there is a vector `r` with `λ(r) = 1` and
  symplectic pairs `e_i, f_i` in `ker λ`.
* `eq_zero_of_lamOmPow_ne_zero`: if it is nonzero, `ω` is non-degenerate on `ker λ`: a vector
  `x ∈ ker λ` with `ω(x, ·) = 0` vanishes.
* `finrank_range_of_lamOmPow_ne_zero`: if it is nonzero, `ω` has rank `2m`.
* `existsUnique_reebVector`: if it is nonzero and `ω` has rank `2m`, there is exactly one vector
  `R` with `λ(R) = 1` and `ω(R, ·) = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Module

noncomputable section

namespace SFT

/-! ### `1`-forms and `2`-forms as linear and bilinear maps -/

section Bilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (E) in
/-- A `1`-form as a continuous linear map. -/
def oneL : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm :
    (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))

variable (E) in
/-- A `2`-form as a continuous bilinear map. -/
def twoL : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E (E [⋀^Fin 1]→L[ℝ] ℝ) (E →L[ℝ] ℝ) (oneL E)).comp
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 1)).toContinuousLinearMap

theorem oneL_apply (l : E [⋀^Fin 1]→L[ℝ] ℝ) (v : E) : oneL E l v = l ![v] := by
  change l (fun _ => v) = l ![v]
  congr 1; ext i; fin_cases i; rfl

theorem twoL_apply (w : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) : twoL E w u v = w ![u, v] := by
  change oneL E (w.curryLeft u) v = _
  rw [oneL_apply]; rfl

theorem two_self (w : E [⋀^Fin 2]→L[ℝ] ℝ) (u : E) : w ![u, u] = 0 :=
  w.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

theorem twoL_self (w : E [⋀^Fin 2]→L[ℝ] ℝ) (u : E) : twoL E w u u = 0 := by
  rw [twoL_apply, two_self]

theorem twoL_swap (w : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) : twoL E w u v = -twoL E w v u := by
  have h := twoL_self w (u + v)
  simp only [map_add, _root_.add_apply, twoL_self] at h
  linarith

theorem two_swap (w : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) : w ![u, v] = -w ![v, u] := by
  rw [← twoL_apply, ← twoL_apply, twoL_swap]

/-- A `2`-form as a bilinear map, without the topology. -/
def twoLin (w : E [⋀^Fin 2]→L[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.coeLM ℝ).comp (twoL E w).toLinearMap

theorem twoLin_apply (w : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) : twoLin w u v = w ![u, v] :=
  twoL_apply w u v

theorem twoLin_swap (w : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) : twoLin w u v = -twoLin w v u :=
  twoL_swap w u v

/-- `v ↦ ω(v, ·) + λ(v) λ`, a linear map `E → E*`: it is invertible when `ω` is non-degenerate on
`ker λ` and there is a Reeb vector. -/
def reebMap (l : E [⋀^Fin 1]→L[ℝ] ℝ) (w : E [⋀^Fin 2]→L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  twoL E w + (oneL E l).smulRight (oneL E l)

theorem reebMap_apply (l : E [⋀^Fin 1]→L[ℝ] ℝ) (w : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    reebMap l w u v = w ![u, v] + l ![u] * l ![v] := by
  simp [reebMap, twoL_apply, oneL_apply]

/-- **The Reeb vector** of a `1`-form and a `2`-form on a vector space:
`λ(R) = 1` and `ω(R, ·) = 0`. -/
structure IsReebVector (l : E [⋀^Fin 1]→L[ℝ] ℝ) (w : E [⋀^Fin 2]→L[ℝ] ℝ) (R : E) : Prop where
  one : l ![R] = 1
  ker : ∀ v, w ![R, v] = 0

theorem IsReebVector.ker' {l : E [⋀^Fin 1]→L[ℝ] ℝ} {w : E [⋀^Fin 2]→L[ℝ] ℝ} {R : E}
    (h : IsReebVector l w R) (v : E) : w ![v, R] = 0 := by rw [two_swap, h.ker, neg_zero]

/-- The Reeb vector is mapped to `λ` by `reebMap`. -/
theorem IsReebVector.reebMap_eq {l : E [⋀^Fin 1]→L[ℝ] ℝ} {w : E [⋀^Fin 2]→L[ℝ] ℝ} {R : E}
    (h : IsReebVector l w R) : reebMap l w R = oneL E l := by
  ext v; rw [reebMap_apply, h.ker, h.one, oneL_apply]; ring

/-- With a Reeb vector, `reebMap` is injective exactly when `ω` is non-degenerate on `ker λ`. -/
theorem IsReebVector.injective_iff {l : E [⋀^Fin 1]→L[ℝ] ℝ} {w : E [⋀^Fin 2]→L[ℝ] ℝ} {R : E}
    (h : IsReebVector l w R) : Injective (reebMap l w) ↔
      ∀ v, l ![v] = 0 → (∀ u, l ![u] = 0 → w ![v, u] = 0) → v = 0 := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro H v hv hu
    refine H v ?_
    ext u
    -- split `u` along `R` and `ker λ`
    have h1 : l ![u - l ![u] • R] = 0 := by
      rw [← oneL_apply, ← oneL_apply, map_sub, map_smul, oneL_apply, oneL_apply, h.one]; simp
    have h2 := hu _ h1
    rw [← twoL_apply, map_sub, map_smul, twoL_apply, twoL_apply, h.ker'] at h2
    rw [reebMap_apply, hv]
    simpa using h2
  · intro H v hv
    have h1 : ∀ u, w ![v, u] + l ![v] * l ![u] = 0 := fun u => by rw [← reebMap_apply, hv]; rfl
    have h2 : l ![v] = 0 := by simpa [h.ker', h.one] using h1 R
    exact H v h2 fun u _ => by simpa [h2] using h1 u

end Bilinear

/-! ### The form `λ ∧ ω^m` -/

section Wedge

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The product `λ(v_none) ∏ᵢ ω(v_(i,0), v_(i,1))`, before alternation. -/
def lamOmProd (m : ℕ) (l : V →ₗ[ℝ] ℝ) (w : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    MultilinearMap ℝ (fun _ : Option (Fin m × Fin 2) => V) ℝ where
  toFun v := l (v none) * ∏ i, w (v (some (i, 0))) (v (some (i, 1)))
  map_update_add' := by
    intro inst v j x y
    rcases j with _ | ⟨i, b⟩
    · simp [add_mul]
    · rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i,
        Fintype.prod_eq_mul_prod_compl i]
      have h : ∀ z : V, ∏ k ∈ ({i} : Finset (Fin m))ᶜ, w (update v (some (i, b)) z (some (k, 0)))
          (update v (some (i, b)) z (some (k, 1))) =
          ∏ k ∈ ({i} : Finset (Fin m))ᶜ, w (v (some (k, 0))) (v (some (k, 1))) := fun z =>
        Finset.prod_congr rfl fun k hk => by
          have hk' : k ≠ i := by simpa using hk
          rw [update_of_ne (by simp [hk']), update_of_ne (by simp [hk'])]
      rw [h, h, h]
      fin_cases b <;> simp <;> ring
  map_update_smul' := by
    intro inst v j c x
    rcases j with _ | ⟨i, b⟩
    · simp [mul_assoc]
    · rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i]
      have h : ∀ z : V, ∏ k ∈ ({i} : Finset (Fin m))ᶜ, w (update v (some (i, b)) z (some (k, 0)))
          (update v (some (i, b)) z (some (k, 1))) =
          ∏ k ∈ ({i} : Finset (Fin m))ᶜ, w (v (some (k, 0))) (v (some (k, 1))) := fun z =>
        Finset.prod_congr rfl fun k hk => by
          have hk' : k ≠ i := by simpa using hk
          rw [update_of_ne (by simp [hk']), update_of_ne (by simp [hk'])]
      rw [h, h]
      fin_cases b <;> simp <;> ring

/-- **The form `λ ∧ ω^m`** on a vector space, a `(2m+1)`-form. -/
def lamOmPow (m : ℕ) (l : V →ₗ[ℝ] ℝ) (w : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    V [⋀^Option (Fin m × Fin 2)]→ₗ[ℝ] ℝ :=
  ((2 : ℝ) ^ m)⁻¹ • MultilinearMap.alternatization (lamOmProd m l w)

theorem lamOmPow_apply (m : ℕ) (l : V →ₗ[ℝ] ℝ) (w : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (v : Option (Fin m × Fin 2) → V) :
    lamOmPow m l w v = ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Equiv.Perm (Option (Fin m × Fin 2)),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (l (v (σ none)) * ∏ i, w (v (σ (some (i, 0)))) (v (σ (some (i, 1))))) := by
  simp only [lamOmPow, AlternatingMap.smul_apply, MultilinearMap.alternatization_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

/-- If one of the arguments lies in `ker λ` and in `ker ω`, then `λ ∧ ω^m` vanishes. -/
theorem lamOmPow_eq_zero_of_mem {m : ℕ} {l : V →ₗ[ℝ] ℝ} {w : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hw : ∀ x y, w x y = -w y x) {x : V} (hl : l x = 0) (hx : ∀ y, w x y = 0)
    (v : Option (Fin m × Fin 2) → V) {j : Option (Fin m × Fin 2)} (hj : v j = x) :
    lamOmPow m l w v = 0 := by
  rw [lamOmPow_apply, Finset.sum_eq_zero, mul_zero]
  intro σ _
  obtain ⟨j', rfl⟩ := σ.surjective j
  rcases j' with _ | ⟨i, b⟩
  · rw [hj, hl]; ring
  · have : w (v (σ (some (i, 0)))) (v (σ (some (i, 1)))) = 0 := by
      fin_cases b
      · exact (congrArg (fun z => w z _) hj).trans (hx _)
      · exact (congrArg (fun z => w _ z) hj).trans (by rw [hw, hx, neg_zero])
    rw [Finset.prod_eq_zero (Finset.mem_univ i) this]; ring

/-- **If `λ ∧ ω^m ≠ 0` on a space of dimension `2m + 1`, then `ω` is non-degenerate on `ker λ`**:
a vector of `ker λ` in the kernel of `ω` vanishes. -/
theorem eq_zero_of_lamOmPow_ne_zero [FiniteDimensional ℝ V] {m : ℕ} (hV : finrank ℝ V = 2 * m + 1)
    {l : V →ₗ[ℝ] ℝ} {w : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hw : ∀ x y, w x y = -w y x)
    (h : lamOmPow m l w ≠ 0) {x : V} (hl : l x = 0) (hx : ∀ y, w x y = 0) : x = 0 := by
  by_contra hx0
  apply h
  -- a basis which contains `x`
  have hli : LinearIndepOn ℝ id ({x} : Set V) := LinearIndepOn.singleton (by simpa using hx0)
  let b := Basis.extend hli
  have hxb : x ∈ hli.extend (subset_univ _) := hli.subset_extend _ (mem_singleton x)
  have : Fintype (hli.extend (subset_univ _)) := FiniteDimensional.fintypeBasisIndex b
  have hcard : Fintype.card (hli.extend (subset_univ _)) =
      Fintype.card (Option (Fin m × Fin 2)) := by
    rw [← finrank_eq_card_basis b, hV]; simp [mul_comm]
  let e := Fintype.equivOfCardEq hcard
  let b' := b.reindex e
  refine Basis.ext_alternating b' fun s hs => ?_
  rw [AlternatingMap.zero_apply]
  have hbij : Bijective s := Finite.injective_iff_bijective.1 hs
  obtain ⟨j, hj⟩ := hbij.2 (e ⟨x, hxb⟩)
  refine lamOmPow_eq_zero_of_mem hw hl hx _ (j := j) ?_
  simp only [b', Basis.reindex_apply, hj, Equiv.symm_apply_apply]
  simp [b]

/-- **The Reeb vector**: if `λ ∧ ω^m ≠ 0` and `ω` has maximal rank `2m` on a space of dimension
`2m + 1`, there is exactly one `R` with `λ(R) = 1` and `ω(R, ·) = 0`. -/
theorem existsUnique_reebVector [FiniteDimensional ℝ V] {m : ℕ} (hV : finrank ℝ V = 2 * m + 1)
    {l : V →ₗ[ℝ] ℝ} {w : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hw : ∀ x y, w x y = -w y x)
    (h : lamOmPow m l w ≠ 0) (hr : finrank ℝ (LinearMap.range w) = 2 * m) :
    ∃! R : V, l R = 1 ∧ ∀ y, w R y = 0 := by
  have hk : finrank ℝ (LinearMap.ker w) = 1 := by
    have := LinearMap.finrank_range_add_finrank_ker w; omega
  obtain ⟨⟨r, hr0⟩, hrne⟩ : ∃ r : LinearMap.ker w, r ≠ 0 :=
    @exists_ne _ (finrank_pos_iff.1 (by rw [hk]; exact one_pos) : Nontrivial (LinearMap.ker w)) 0
  have hr1 : ∀ y, w r y = 0 := fun y => by rw [LinearMap.mem_ker.1 hr0]; rfl
  have hlr : l r ≠ 0 := fun h0 =>
    hrne (Subtype.ext (eq_zero_of_lamOmPow_ne_zero hV hw h h0 hr1))
  refine ⟨(l r)⁻¹ • r, ⟨by simp [hlr], fun y => by simp [hr1 y]⟩, fun R' hR' => ?_⟩
  refine sub_eq_zero.1 (eq_zero_of_lamOmPow_ne_zero hV hw h ?_ fun y => ?_)
  · simp [hR'.1, hlr]
  · simp [hR'.2 y, hr1 y]

/-- An alternating bilinear form on a space of odd dimension is degenerate. -/
theorem exists_ne_zero_of_odd [FiniteDimensional ℝ V] {m : ℕ} (hV : finrank ℝ V = 2 * m + 1)
    {w : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hw : ∀ x y, w x y = -w y x) : ∃ x ≠ 0, ∀ y, w x y = 0 := by
  let b := finBasisOfFinrankEq ℝ V hV
  let M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ := Matrix.of fun i j => w (b i) (b j)
  have hM : M.transpose = -M := by
    ext i j; exact hw _ _
  have hdet : M.det = 0 := by
    have h1 := M.det_transpose
    rw [hM, Matrix.det_neg, Fintype.card_fin, Odd.neg_one_pow ⟨m, rfl⟩] at h1
    linarith
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  refine ⟨∑ i, v i • b i, fun h => hv0 ?_, fun y => ?_⟩
  · funext i
    exact linearIndependent_iff'.1 b.linearIndependent Finset.univ v h i (Finset.mem_univ i)
  · have h2 : w (∑ i, v i • b i) = 0 := b.ext fun j => by
      have := congrFun hv j
      simpa [Matrix.vecMul, dotProduct, M, map_sum] using this
    rw [h2]; rfl

/-- **If `λ ∧ ω^m ≠ 0` on a space of dimension `2m + 1`, then `ω` has maximal rank `2m`.** -/
theorem finrank_range_of_lamOmPow_ne_zero [FiniteDimensional ℝ V] {m : ℕ}
    (hV : finrank ℝ V = 2 * m + 1) {l : V →ₗ[ℝ] ℝ} {w : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hw : ∀ x y, w x y = -w y x) (h : lamOmPow m l w ≠ 0) :
    finrank ℝ (LinearMap.range w) = 2 * m := by
  have h1 := LinearMap.finrank_range_add_finrank_ker w
  have h2 : finrank ℝ (LinearMap.ker w) ≤ 1 := by
    have hinj : Injective (l.domRestrict (LinearMap.ker w)) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, hx⟩ hlx
      refine Subtype.ext (eq_zero_of_lamOmPow_ne_zero hV hw h hlx fun y => ?_)
      rw [LinearMap.mem_ker.1 hx]; rfl
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  have h3 : 0 < finrank ℝ (LinearMap.ker w) := by
    obtain ⟨x, hx0, hx⟩ := exists_ne_zero_of_odd hV hw
    have hmem : x ∈ LinearMap.ker w := LinearMap.mem_ker.2 (LinearMap.ext hx)
    exact finrank_pos_iff_exists_ne_zero.2 ⟨⟨x, hmem⟩, fun h => hx0 (congrArg Subtype.val h)⟩
  omega

/-- The sign of a permutation which permutes the pairs `{(i,0), (i,1)}` is the product of the signs
of its swaps. -/
theorem sign_of_pairs {m : ℕ} (τ : Equiv.Perm (Fin m × Fin 2)) (h : ∀ i, (τ (i, 0)).1 = (τ (i, 1)).1) :
    ((Equiv.Perm.sign τ : ℤ) : ℝ) = ∏ i, if (τ (i, 0)).2 = 0 then (1 : ℝ) else -1 := by
  have hinj : Injective fun i => (τ (i, 0)).1 := by
    intro i j hij
    have hij' : (τ (i, 0)).1 = (τ (j, 0)).1 := hij
    by_contra hne
    have h1 := h i
    -- the three distinct points `(i,0)`, `(i,1)`, `(j,0)` have images with the same first entry
    have a1 : (τ (i, 0)).2 ≠ (τ (i, 1)).2 := fun e =>
      absurd (τ.injective (Prod.ext h1 e)) (by simp)
    have a2 : (τ (i, 0)).2 ≠ (τ (j, 0)).2 := fun e =>
      absurd (τ.injective (Prod.ext hij' e)) (by simp [hne])
    have a3 : (τ (i, 1)).2 ≠ (τ (j, 0)).2 := fun e =>
      absurd (τ.injective (Prod.ext (h1.symm.trans hij') e)) (by simp)
    omega
  let π : Equiv.Perm (Fin m) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  let s : Fin m → Equiv.Perm (Fin 2) := fun i =>
    if (τ (i, 0)).2 = 0 then 1 else Equiv.swap 0 1
  have hτ : τ = Equiv.prodCongrLeft (fun _ => π) * Equiv.prodCongrRight s := by
    ext1 ⟨i, b⟩
    have hb : (τ (i, 0)).2 ≠ (τ (i, 1)).2 := fun e =>
      absurd (τ.injective (Prod.ext (h i) e)) (by simp)
    refine Prod.ext ?_ ?_
    · change (τ (i, b)).1 = (τ (i, 0)).1
      fin_cases b
      · rfl
      · exact (h i).symm
    · change (τ (i, b)).2 = s i b
      simp only [s]
      split_ifs with h0 <;> fin_cases b <;> simp <;> omega
  conv_lhs => rw [hτ]
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_prodCongrLeft, Equiv.Perm.sign_prodCongrRight]
  have h2 : (∏ _k : Fin 2, Equiv.Perm.sign π) = 1 := by
    rw [Finset.prod_const]; simp [Int.units_sq]
  rw [h2, one_mul]
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [s]
  split_ifs <;> simp

/-- **A symplectic tuple shows that `λ ∧ ω^m ≠ 0`**: `λ(r) = 1`, `λ(e_i) = λ(f_i) = 0`,
`ω(e_i, f_j) = δ_ij`, `ω(e_i, e_j) = ω(f_i, f_j) = 0`. -/
theorem lamOmPow_ne_zero_of_symplecticTuple {m : ℕ} {l : V →ₗ[ℝ] ℝ} {w : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hw : ∀ x y, w x y = -w y x) {r : V} {e : Fin m × Fin 2 → V} (hr : l r = 1)
    (he : ∀ p, l (e p) = 0) (h01 : ∀ i j, w (e (i, 0)) (e (j, 1)) = if i = j then 1 else 0)
    (h00 : ∀ i j b, w (e (i, b)) (e (j, b)) = 0) : lamOmPow m l w ≠ 0 := by
  intro h0
  let v : Option (Fin m × Fin 2) → V := fun o => o.elim r e
  have hv := congrArg (fun f => f v) h0
  rw [AlternatingMap.zero_apply] at hv
  rw [lamOmPow_apply] at hv
  have hpos : 0 < ∑ σ : Equiv.Perm (Option (Fin m × Fin 2)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (l (v (σ none)) * ∏ i, w (v (σ (some (i, 0)))) (v (σ (some (i, 1))))) := by
    refine Finset.sum_pos' (fun σ _ => ?_) ⟨1, Finset.mem_univ _, ?_⟩
    · by_cases hσ : σ none = none
      · obtain ⟨τ, rfl⟩ : ∃ τ : Equiv.Perm (Fin m × Fin 2), Equiv.optionCongr τ = σ := by
          refine ⟨σ.removeNone, ?_⟩
          ext1 o
          rcases o with _ | x
          · rw [hσ]; rfl
          · have hx : ∃ x', σ (some x) = some x' := Option.ne_none_iff_exists'.1 fun h =>
              absurd (σ.injective (h.trans hσ.symm)) (by simp)
            rw [Equiv.optionCongr_apply, Option.map_some, Equiv.removeNone_some _ hx]
        rw [Equiv.optionCongr_sign]
        simp only [Equiv.optionCongr_apply, Option.map_none, Option.map_some]
        change 0 ≤ ((Equiv.Perm.sign τ : ℤ) : ℝ) * (l r * ∏ i, w (e (τ (i, 0))) (e (τ (i, 1))))
        rw [hr, one_mul]
        by_cases hp : ∀ i, (τ (i, 0)).1 = (τ (i, 1)).1
        · rw [sign_of_pairs τ hp, ← Finset.prod_mul_distrib]
          refine Finset.prod_nonneg fun i _ => ?_
          have hb : (τ (i, 0)).2 ≠ (τ (i, 1)).2 := fun e =>
            absurd (τ.injective (Prod.ext (hp i) e)) (by simp)
          have h2 := hp i
          rcases h3 : τ (i, 0) with ⟨j, b⟩
          rcases h4 : τ (i, 1) with ⟨j', b'⟩
          rw [h3, h4] at hb h2
          simp only at hb h2 ⊢
          subst h2
          fin_cases b <;> fin_cases b' <;> simp at hb ⊢
          · rw [h01]; simp
          · rw [hw, h01]; simp
        · push Not at hp
          obtain ⟨i, hi⟩ := hp
          rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
          rcases h3 : τ (i, 0) with ⟨j, b⟩
          rcases h4 : τ (i, 1) with ⟨j', b'⟩
          rw [h3, h4] at hi
          simp only at hi
          fin_cases b <;> fin_cases b'
          · exact h00 _ _ _
          · exact (h01 _ _).trans (if_neg hi)
          · exact (hw _ _).trans (by simp [h01, Ne.symm hi])
          · exact h00 _ _ _
      · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hσ
        rw [hp]
        change 0 ≤ _ * (l (e p) * _)
        rw [he, zero_mul, mul_zero]
    · simp only [Equiv.Perm.sign_one, Equiv.Perm.one_apply]
      change 0 < _ * (l r * ∏ i, w (e (i, 0)) (e (i, 1)))
      simp [hr, h01]
  have h2 : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹ := by positivity
  exact absurd hv (mul_pos h2 hpos).ne'

end Wedge

end SFT
