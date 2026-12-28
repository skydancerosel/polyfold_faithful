import SFT.Examples.QuotientManifold
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The mapping torus of a matrix in `SL(2, ℤ)`

For `A ∈ SL(2, ℤ)` let `Q_A = ℝ × T² / (t + 1, X) ~ (t, A X)`. It is the quotient of `ℝ³` by the group `ℤ² ⋊ ℤ` of the maps `(t, X) ↦ (t + k, A^k X + m)`, which acts freely and properly discontinuously. The forms `λ = dt` and `ω = dx ∧ dy` are invariant, and they are a stable Hamiltonian structure in the sense of Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definition 18.1, with `dλ = 0`.

* `DeckGroup A`: the group; `MappingTorus A`: the closed manifold `Q_A` of dimension 3.
* **`mappingTorusSH A`**: the structure `(dt, dx ∧ dy)`; `dForm_lam`: `dλ = 0`; `mappingTorusSH_reeb`: the Reeb field is `∂_t`.

For the structure `(dt, -dx ∧ dy)` exchange `x` and `y`; this replaces `A = (a b; c d)` by `(d c; b a)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false

open Set Function Filter Topology Module
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace SFT

open MulAction QuotientMfd

/-! ## 1. Coordinates on `ℝ³` -/

/-- The space `ℝ³` with the coordinates `(t, x, y)`. -/
abbrev E3 : Type := Ehat 1

namespace E3

/-- The point `(t, x, y)`. -/
def mk (t x y : ℝ) : E3 := WithLp.toLp 2 fun o => o.elim t fun p => if p.2 = 0 then x else y

/-- The coordinate `t`. -/
abbrev t (v : E3) : ℝ := v none
/-- The coordinate `x`. -/
abbrev x (v : E3) : ℝ := v (some (0, 0))
/-- The coordinate `y`. -/
abbrev y (v : E3) : ℝ := v (some (0, 1))

@[simp] theorem t_mk (a b c : ℝ) : t (mk a b c) = a := rfl
@[simp] theorem x_mk (a b c : ℝ) : x (mk a b c) = b := rfl
@[simp] theorem y_mk (a b c : ℝ) : y (mk a b c) = c := rfl

theorem ext' {v w : E3} (h1 : t v = t w) (h2 : x v = x w) (h3 : y v = y w) : v = w := by
  ext o
  rcases o with _ | ⟨i, j⟩
  · exact h1
  · fin_cases i; fin_cases j
    · exact h2
    · exact h3

theorem stdOm_eq (v w : E3) : stdOm 1 ![v, w] = x v * y w - x w * y v := by
  rw [stdOm_apply, Fin.sum_univ_one]

/-- **The linear map** `(t, X) ↦ (t, B X)` for `B ∈ SL(2, ℤ)`. -/
def mapL (B : SL(2, ℤ)) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => mk (t v) (B 0 0 * x v + B 0 1 * y v) (B 1 0 * x v + B 1 1 * y v)
      map_add' := fun v w => ext' rfl
        (show (B 0 0 : ℝ) * (x v + x w) + B 0 1 * (y v + y w) = (B 0 0 * x v + B 0 1 * y v) + (B 0 0 * x w + B 0 1 * y w) by ring)
        (show (B 1 0 : ℝ) * (x v + x w) + B 1 1 * (y v + y w) = (B 1 0 * x v + B 1 1 * y v) + (B 1 0 * x w + B 1 1 * y w) by ring)
      map_smul' := fun c v => ext' rfl
        (show (B 0 0 : ℝ) * (c * x v) + B 0 1 * (c * y v) = c * (B 0 0 * x v + B 0 1 * y v) by ring)
        (show (B 1 0 : ℝ) * (c * x v) + B 1 1 * (c * y v) = c * (B 1 0 * x v + B 1 1 * y v) by ring) }

@[simp] theorem t_mapL (B : SL(2, ℤ)) (v : E3) : t (mapL B v) = t v := rfl
@[simp] theorem x_mapL (B : SL(2, ℤ)) (v : E3) : x (mapL B v) = B 0 0 * x v + B 0 1 * y v := rfl
@[simp] theorem y_mapL (B : SL(2, ℤ)) (v : E3) : y (mapL B v) = B 1 0 * x v + B 1 1 * y v := rfl

theorem mapL_one (v : E3) : mapL 1 v = v := ext' rfl (by simp) (by simp)

theorem mapL_mul (B C : SL(2, ℤ)) (v : E3) : mapL (B * C) v = mapL B (mapL C v) := by
  refine ext' rfl ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem det_real (B : SL(2, ℤ)) : (B 0 0 : ℝ) * B 1 1 - B 0 1 * B 1 0 = 1 := by
  have h := B.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

/-- `B ∈ SL(2, ℤ)` preserves `dx ∧ dy`. -/
theorem stdOm_mapL (B : SL(2, ℤ)) (v w : E3) : stdOm 1 ![mapL B v, mapL B w] = stdOm 1 ![v, w] := by
  rw [stdOm_eq, stdOm_eq, x_mapL, y_mapL, x_mapL, y_mapL]
  linear_combination (x v * y w - x w * y v) * det_real B

end E3

open E3

/-! ## 2. The group -/

/-- **The group `ℤ² ⋊ ℤ`** of the maps `(t, X) ↦ (t + k, A^k X + m)`. -/
@[ext] structure DeckGroup (A : SL(2, ℤ)) where
  /-- the shift of `t` -/
  k : ℤ
  /-- the first coordinate of the translation -/
  m : ℤ
  /-- the second coordinate of the translation -/
  n : ℤ

namespace DeckGroup

variable {A : SL(2, ℤ)}

/-- The translation part of an element, a vector of `ℝ³`. -/
def shift (g : DeckGroup A) : E3 := E3.mk g.k g.m g.n

instance : Mul (DeckGroup A) := ⟨fun g h => ⟨g.k + h.k, (A ^ g.k) 0 0 * h.m + (A ^ g.k) 0 1 * h.n + g.m, (A ^ g.k) 1 0 * h.m + (A ^ g.k) 1 1 * h.n + g.n⟩⟩
instance : One (DeckGroup A) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (DeckGroup A) := ⟨fun g => ⟨-g.k, -((A ^ (-g.k)) 0 0 * g.m + (A ^ (-g.k)) 0 1 * g.n), -((A ^ (-g.k)) 1 0 * g.m + (A ^ (-g.k)) 1 1 * g.n)⟩⟩

/-- The action on points, before the group laws. -/
def act (g : DeckGroup A) (v : E3) : E3 := mapL (A ^ g.k) v + g.shift

theorem t_act (g : DeckGroup A) (v : E3) : t (g.act v) = t v + g.k := rfl
theorem x_act (g : DeckGroup A) (v : E3) : x (g.act v) = (A ^ g.k) 0 0 * x v + (A ^ g.k) 0 1 * y v + g.m := rfl
theorem y_act (g : DeckGroup A) (v : E3) : y (g.act v) = (A ^ g.k) 1 0 * x v + (A ^ g.k) 1 1 * y v + g.n := rfl

theorem act_one (v : E3) : (1 : DeckGroup A).act v = v := by
  change mapL (A ^ (0 : ℤ)) v + E3.mk ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ) = v
  rw [zpow_zero, mapL_one]
  refine ext' ?_ ?_ ?_
  · change t v + ((0 : ℤ) : ℝ) = _; simp
  · change x v + ((0 : ℤ) : ℝ) = _; simp
  · change y v + ((0 : ℤ) : ℝ) = _; simp

theorem act_mul (g h : DeckGroup A) (v : E3) : (g * h).act v = g.act (h.act v) := by
  have h1 : mapL (A ^ (g.k + h.k)) v = mapL (A ^ g.k) (mapL (A ^ h.k) v) := by rw [zpow_add, mapL_mul]
  have hk : (g * h).k = g.k + h.k := rfl
  have hm : (g * h).m = (A ^ g.k) 0 0 * h.m + (A ^ g.k) 0 1 * h.n + g.m := rfl
  have hn : (g * h).n = (A ^ g.k) 1 0 * h.m + (A ^ g.k) 1 1 * h.n + g.n := rfl
  have e : (g * h).act v = mapL (A ^ g.k) (mapL (A ^ h.k) v) + (g * h).shift := congrArg (· + (g * h).shift) h1
  rw [e]
  refine ext' ?_ ?_ ?_
  · change t v + ((g * h).k : ℝ) = t v + h.k + g.k; rw [hk]; push_cast; ring
  · rw [x_act]
    change x (mapL (A ^ g.k) (mapL (A ^ h.k) v)) + ((g * h).m : ℝ) = _
    rw [hm, x_mapL, x_act, y_act, x_mapL, y_mapL]; push_cast; ring
  · rw [y_act]
    change y (mapL (A ^ g.k) (mapL (A ^ h.k) v)) + ((g * h).n : ℝ) = _
    rw [hn, y_mapL, x_act, y_act, x_mapL, y_mapL]; push_cast; ring

/-- An element is determined by the image of one point. -/
theorem act_injective {g h : DeckGroup A} {v : E3} (e : g.act v = h.act v) : g = h := by
  have h1 : g.k = h.k := by
    have := congrArg t e; rw [t_act, t_act] at this; exact_mod_cast add_left_cancel this
  have h2 := congrArg x e
  have h3 := congrArg y e
  rw [x_act, x_act, h1] at h2
  rw [y_act, y_act, h1] at h3
  exact DeckGroup.ext h1 (by exact_mod_cast add_left_cancel h2) (by exact_mod_cast add_left_cancel h3)

instance : Group (DeckGroup A) where
  mul_assoc a b c := act_injective (v := 0) (by rw [act_mul, act_mul, act_mul, act_mul])
  one_mul a := act_injective (v := 0) (by rw [act_mul, act_one])
  mul_one a := act_injective (v := 0) (by rw [act_mul, act_one])
  inv_mul_cancel a := by
    have h1 : (a⁻¹ * a).k = 0 := neg_add_cancel a.k
    exact DeckGroup.ext h1 (add_neg_cancel _) (add_neg_cancel _)

instance : MulAction (DeckGroup A) E3 where
  smul := act
  one_smul := act_one
  mul_smul := act_mul

theorem smul_def (g : DeckGroup A) (v : E3) : g • v = mapL (A ^ g.k) v + g.shift := rfl

theorem hasFDerivAt_smul (g : DeckGroup A) (v : E3) : HasFDerivAt (fun x : E3 => g • x) (mapL (A ^ g.k)) v :=
  (mapL (A ^ g.k)).hasFDerivAt.add_const g.shift

theorem fderiv_smul (g : DeckGroup A) (v : E3) : fderiv ℝ (fun x : E3 => g • x) v = mapL (A ^ g.k) := (hasFDerivAt_smul g v).fderiv

instance : IsSmoothAction (DeckGroup A) E3 := ⟨fun g => (mapL (A ^ g.k)).contDiff.add contDiff_const⟩

instance : ContinuousConstSMul (DeckGroup A) E3 := ⟨fun g => (IsSmoothAction.contDiff_smul g).continuous⟩

instance : IsCancelSMul (DeckGroup A) E3 where
  right_cancel' _ _ _ e := act_injective e

theorem abs_le_norm (v : E3) (o) : |v o| ≤ ‖v‖ := PiLp.norm_apply_le v o

/-- **The action is properly discontinuous.** -/
instance : ProperlyDiscontinuousSMul (DeckGroup A) E3 where
  finite_disjoint_inter_image {K L} hK hL := by
    obtain ⟨r, hr⟩ := (hK.union hL).isBounded.exists_norm_le
    have hb : ∀ k : ℤ, ∃ N : ℤ, 2 * r ≤ N ∧ r + ‖mapL (A ^ k)‖ * r ≤ N := fun k => by
      obtain ⟨N, hN⟩ := exists_int_gt (max (2 * r) (r + ‖mapL (A ^ k)‖ * r))
      exact ⟨N, (le_max_left _ _).trans hN.le, (le_max_right _ _).trans hN.le⟩
    choose N h1 h2 using hb
    let S : Set (DeckGroup A) := ⋃ k ∈ Icc (-N 0) (N 0), (fun p : ℤ × ℤ => (⟨k, p.1, p.2⟩ : DeckGroup A)) '' (Icc (-N k) (N k) ×ˢ Icc (-N k) (N k))
    have hS : S.Finite := (finite_Icc _ _).biUnion fun k _ => ((finite_Icc _ _).prod (finite_Icc _ _)).image _
    refine hS.subset ?_
    rintro g ⟨_, ⟨v, hv, rfl⟩, hw⟩
    have hv' := hr v (Or.inl hv)
    have hw' := hr _ (Or.inr hw)
    have hL' : ‖mapL (A ^ g.k) v‖ ≤ ‖mapL (A ^ g.k)‖ * r := ((mapL (A ^ g.k)).le_opNorm v).trans (mul_le_mul_of_nonneg_left hv' (norm_nonneg _))
    have key : ∀ o, |g.shift o| ≤ r + ‖mapL (A ^ g.k)‖ * r := fun o => by
      have e : g.shift o = (g • v) o - mapL (A ^ g.k) v o := (add_sub_cancel_left (mapL (A ^ g.k) v o) (g.shift o)).symm
      rw [e]
      exact (abs_sub _ _).trans (add_le_add ((abs_le_norm _ o).trans hw') ((abs_le_norm _ o).trans hL'))
    have hk : |(g.k : ℝ)| ≤ 2 * r := by
      have e : (g.k : ℝ) = t (g • v) - t v := (add_sub_cancel_left (t v) (g.k : ℝ)).symm
      rw [e, two_mul]
      exact (abs_sub _ _).trans (add_le_add ((abs_le_norm _ none).trans hw') ((abs_le_norm _ none).trans hv'))
    have c1 := abs_le.1 (hk.trans (h1 0))
    have c2 := abs_le.1 ((key (some (0, 0))).trans (h2 g.k))
    have c3 := abs_le.1 ((key (some (0, 1))).trans (h2 g.k))
    refine mem_iUnion₂.2 ⟨g.k, ⟨(Int.cast_le (R := ℝ)).1 ((Int.cast_neg (R := ℝ) _).le.trans c1.1), (Int.cast_le (R := ℝ)).1 c1.2⟩, (g.m, g.n), ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩
    · exact (Int.cast_le (R := ℝ)).1 ((Int.cast_neg (R := ℝ) _).le.trans c2.1)
    · exact (Int.cast_le (R := ℝ)).1 c2.2
    · exact (Int.cast_le (R := ℝ)).1 ((Int.cast_neg (R := ℝ) _).le.trans c3.1)
    · exact (Int.cast_le (R := ℝ)).1 c3.2

end DeckGroup

/-! ## 3. The manifold -/

/-- **The mapping torus** `ℝ × T² / (t + 1, X) ~ (t, A X)`. -/
abbrev MappingTorus (A : SL(2, ℤ)) : Type := Quot (DeckGroup A) E3

variable (A : SL(2, ℤ))

example : T2Space (MappingTorus A) := inferInstance
example : IsManifold 𝓘(ℝ, E3) ∞ (MappingTorus A) := inferInstance

instance : Nonempty (MappingTorus A) := ⟨proj _ 0⟩

/-- **The mapping torus is compact.** -/
instance : CompactSpace (MappingTorus A) := by
  refine compactSpace_quotient (K := (WithLp.equiv 2 _).symm '' Set.pi univ fun _ => Icc (0 : ℝ) 1)
    ((isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)) fun v => ?_
  let w := mapL (A ^ (-⌊t v⌋)) v
  refine ⟨⟨-⌊t v⌋, -⌊x w⌋, -⌊y w⌋⟩, ⟨_, ?_, (WithLp.equiv 2 _).symm_apply_apply _⟩⟩
  have hf : ∀ r : ℝ, r + ((-⌊r⌋ : ℤ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun r => by
    have e : r + ((-⌊r⌋ : ℤ) : ℝ) = Int.fract r := by rw [Int.fract]; push_cast; ring
    rw [e]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rintro (_ | ⟨i, j⟩) -
  · exact hf (t v)
  · fin_cases i; fin_cases j
    · exact hf (x w)
    · exact hf (y w)

/-! ## 4. The stable Hamiltonian structure -/

/-- The form `dt` on `ℝ³`. -/
def dtForm : E3 → E3 [⋀^Fin 1]→L[ℝ] ℝ := fun _ => covec (coordL 1 none)

theorem isInvariantForm_dt : IsInvariantForm (DeckGroup A) dtForm := fun g v => by
  rw [DeckGroup.fderiv_smul]; rfl

theorem isInvariantForm_stdOm : IsInvariantForm (DeckGroup A) (fun _ : E3 => stdOm 1) := fun g v => by
  rw [DeckGroup.fderiv_smul]
  ext w
  have hw : w = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
  rw [hw]
  refine Eq.trans ?_ (stdOm_mapL (A ^ g.k) (w 0) (w 1))
  exact congrArg (stdOm 1) (funext fun i => by fin_cases i <;> rfl)

theorem dForm_descend_const {k : ℕ} {w : E3 [⋀^Fin k]→L[ℝ] ℝ} (h : IsInvariantForm (DeckGroup A) fun _ : E3 => w) :
    dForm (descend (DeckGroup A) fun _ : E3 => w) = 0 := by
  rw [dForm_descend h]; funext q; exact extDeriv_const' w _

theorem lam_bas : dtForm 0 ![bas 1 none] = 1 := by rw [dtForm, covec_apply, coordL_bas]; simp

/-- **The stable Hamiltonian structure `(dt, dx ∧ dy)`** on the mapping torus. -/
def mappingTorusSH : StableHamiltonian E3 (MappingTorus A) 2 where
  lam := descend _ dtForm
  om := descend _ fun _ => stdOm 1
  one_le := by omega
  dim := finrank_Ehat 1
  smooth_lam := isSmoothForm_descend (isInvariantForm_dt A) contDiff_const
  smooth_om := isSmoothForm_descend (isInvariantForm_stdOm A) contDiff_const
  closed := dForm_descend_const A (isInvariantForm_stdOm A)
  rank q := finrank_range_of_lamOmPow_ne_zero (m := 1) (by rw [finrank_Ehat]) (twoLin_swap _) (lamOmPow_stdOm 1 (l := dtForm 0) lam_bas)
  volume q := lamOmPow_stdOm 1 (l := dtForm 0) lam_bas
  stable R hR q v := by
    have hvol : IsVolume 1 (descend (DeckGroup A) dtForm) (descend (DeckGroup A) fun _ => stdOm 1) := fun q => lamOmPow_stdOm 1 (l := dtForm 0) lam_bas
    have hRs : IsSmoothField R := isSmoothField_of_reeb (m := 1) (by rw [finrank_Ehat]) (isSmoothForm_descend (isInvariantForm_dt A) contDiff_const)
      (isSmoothForm_descend (isInvariantForm_stdOm A) contDiff_const) hvol hR
    have h2 : (fun p => descend (DeckGroup A) dtForm p ![R p]) = fun _ => (1 : ℝ) := funext fun p => (hR p).one
    have h3 : dfun 𝓘(ℝ, E3) (fun _ : MappingTorus A => (1 : ℝ)) q v = 0 :=
      congrArg (fun L : E3 →L[ℝ] ℝ => L v) (mfderiv_const (I := 𝓘(ℝ, E3)) (I' := 𝓘(ℝ, ℝ)))
    rw [lieDerivOne_eq hRs (isSmoothForm_descend (isInvariantForm_dt A) contDiff_const), h2, h3, show dForm (descend (DeckGroup A) dtForm) = 0 from dForm_descend_const A (isInvariantForm_dt A)]
    simp

theorem mappingTorusSH_lam (q : MappingTorus A) : (mappingTorusSH A).lam q = covec (coordL 1 none) := rfl

theorem mappingTorusSH_om (q : MappingTorus A) : (mappingTorusSH A).om q = stdOm 1 := rfl

/-- **`dλ = 0`.** -/
theorem dForm_lam : dForm (mappingTorusSH A).lam = 0 := dForm_descend_const A (isInvariantForm_dt A)

/-- **The Reeb field is `∂_t`.** -/
theorem mappingTorusSH_reeb (q : MappingTorus A) : (mappingTorusSH A).reeb q = bas 1 none :=
  ((mappingTorusSH A).existsUnique_reebAt q).unique ((mappingTorusSH A).reeb_spec q) ⟨lam_bas, stdOm_bas_none 1⟩

theorem mem_xi_mappingTorusSH {q : MappingTorus A} {v : E3} : v ∈ (mappingTorusSH A).xi q ↔ t v = 0 := by
  rw [StableHamiltonian.mem_xi]; rfl

end SFT
