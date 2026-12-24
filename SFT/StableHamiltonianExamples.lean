import SFT.Symplectization
import GWMemoir.TorusEvalMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Examples of stable Hamiltonian structures

Examples for the notions of Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §18.1, in
every dimension `2m + 1`.  The model space is `Ê_m = ℝ ⊕ ℝ^{2m}` with coordinates `(z, x_i, y_i)`.

* `affineSH`, `affineJ`: on `Ê_m` the forms `λ = dz + ½ b(x, ·)` (so `dλ = b`) and a constant `ω`.
* **`isContactForm_std`**: the standard contact form `dz + ½ Σ (x_i dy_i - y_i dx_i)` on `ℝ^{2m+1}`.
* `intLattice ι`, `IntTorus ι`: the torus `ℝ^ι / ℤ^ι`, a closed manifold.
* **`torusSH m`**: the structure `(dz, Σ dx_i ∧ dy_i)` on the closed manifold `T^{2m+1}`, with the
  compatible `J` (`torusSHJ m`): the hypotheses of Lemma 18.3 and Lemma 18.5 are satisfied.
* **`lemma_18_5_dependence_on_J`**: on `ℝ⁵` there are `(λ, ω)`, a compatible `J`, an `ε` for which the
  statement of Lemma 18.3 holds, and `φ ∈ Σ_ε` with `φ' > 0` for which `Q_φ` takes a negative value.
  So in Lemma 18.5 the number `ε` has to be taken small with respect to `J` as well.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology Module
open scoped Manifold

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

namespace SFT

/-! ### Forms on a normed space -/

section Forms

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `a ∧ b` for two covectors. -/
def wedge (a b : V →L[ℝ] ℝ) : V [⋀^Fin 2]→L[ℝ] ℝ :=
  { toFun := fun v => a (v 0) * b (v 1) - a (v 1) * b (v 0)
    map_update_add' := fun v i x y => by
      fin_cases i <;> simp [Function.update] <;> ring
    map_update_smul' := fun v i c x => by
      fin_cases i <;> simp [Function.update] <;> ring
    cont := by fun_prop
    map_eq_zero_of_eq' := fun v i j h hij => by
      fin_cases i <;> fin_cases j <;> simp_all }

theorem wedge_apply (a b : V →L[ℝ] ℝ) (u v : V) : wedge a b ![u, v] = a u * b v - a v * b u := rfl

/-- A covector as a `1`-form. -/
def covec : (V →L[ℝ] ℝ) →L[ℝ] V [⋀^Fin 1]→L[ℝ] ℝ :=
  ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)) :
    (V →L[ℝ] ℝ) →L[ℝ] V [⋀^Fin 1]→L[ℝ] ℝ)

theorem covec_apply (a : V →L[ℝ] ℝ) (v : V) : covec a ![v] = a v := rfl

/-- `λ_x = a + ½ b(x, ·)`. -/
def affineForm (a : V →L[ℝ] ℝ) (b : V [⋀^Fin 2]→L[ℝ] ℝ) : Form V V 1 :=
  fun x => covec (a + (2⁻¹ : ℝ) • twoL V b x)

theorem affineForm_apply (a : V →L[ℝ] ℝ) (b : V [⋀^Fin 2]→L[ℝ] ℝ) (x v : V) :
    affineForm a b x ![v] = a v + 2⁻¹ * b ![x, v] := by
  rw [affineForm, covec_apply, _root_.add_apply, _root_.smul_apply, twoL_apply, smul_eq_mul]

/-- On a normed space the chart expressions are the forms themselves. -/
theorem formChart_self {k : ℕ} (η : Form V V k) (q : V) : formChart η q = η := by
  funext y
  ext v
  exact congrArg (η y) (funext fun i => tangentCoordChange_self (I := 𝓘(ℝ, V))
    (x := (extChartAt 𝓘(ℝ, V) q).symm y) (mem_extChartAt_source _))

theorem hasFDerivAt_affineForm (a : V →L[ℝ] ℝ) (b : V [⋀^Fin 2]→L[ℝ] ℝ) (x : V) :
    HasFDerivAt (affineForm a b) (covec.comp ((2⁻¹ : ℝ) • twoL V b)) x :=
  covec.hasFDerivAt.comp x (((twoL V b).hasFDerivAt.const_smul (2⁻¹ : ℝ)).const_add a)

theorem isSmoothForm_affineForm (a : V →L[ℝ] ℝ) (b : V [⋀^Fin 2]→L[ℝ] ℝ) :
    IsSmoothForm (affineForm a b) := fun q => by
  rw [formChart_self]
  exact (covec.contDiff.comp
    (contDiff_const.add ((twoL V b).contDiff.const_smul (2⁻¹ : ℝ)))).contDiffOn

/-- `d(a + ½ b(x, ·)) = b`. -/
theorem dForm_affineForm (a : V →L[ℝ] ℝ) (b : V [⋀^Fin 2]→L[ℝ] ℝ) :
    dForm (affineForm a b) = fun _ => b := by
  funext x
  rw [dForm_eq_chart, formChart_self]
  ext v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  have h := (hasFDerivAt_affineForm a b x).fderiv
  have h2 := extDeriv_one_apply (hasFDerivAt_affineForm a b x).differentiableAt (v 0) (v 1)
  rw [h] at h2
  rw [hv]
  refine h2.trans ?_
  have h3 : ∀ u w : V, (covec.comp ((2⁻¹ : ℝ) • twoL V b)) u ![w] = 2⁻¹ * b ![u, w] := fun u w => by
    rw [ContinuousLinearMap.comp_apply, covec_apply, _root_.smul_apply, _root_.smul_apply,
      twoL_apply, smul_eq_mul]
  rw [h3, h3, two_swap b (v 1) (v 0)]; ring

theorem isSmoothForm_const {k : ℕ} (w : V [⋀^Fin k]→L[ℝ] ℝ) : IsSmoothForm (fun _ : V => w) :=
  fun q => by rw [formChart_self]; exact contDiffOn_const

theorem extDeriv_const' {k : ℕ} (w : V [⋀^Fin k]→L[ℝ] ℝ) (x : V) :
    _root_.extDeriv (fun _ : V => w) x = 0 := by
  ext v
  rw [_root_.extDeriv_apply (differentiableAt_const _)]
  simp

theorem dForm_const {k : ℕ} (w : V [⋀^Fin k]→L[ℝ] ℝ) : dForm (fun _ : V => w) = 0 := by
  funext x
  rw [dForm_eq_chart, formChart_self]
  exact extDeriv_const' w _

end Forms

/-! ### The model space `ℝ ⊕ ℝ^{2m}` -/

/-- `Ê_m = ℝ ⊕ ℝ^{2m}`, with coordinates `(z, x_i, y_i)`. -/
abbrev Ehat (m : ℕ) : Type := EuclideanSpace ℝ (Option (Fin m × Fin 2))

section Model

variable (m : ℕ)

/-- The coordinate covectors. -/
def coordL (o : Option (Fin m × Fin 2)) : Ehat m →L[ℝ] ℝ := EuclideanSpace.proj o

theorem coordL_apply (o : Option (Fin m × Fin 2)) (v : Ehat m) : coordL m o v = v o := rfl

/-- The coordinate vectors. -/
def bas (o : Option (Fin m × Fin 2)) : Ehat m := EuclideanSpace.single o 1

theorem coordL_bas (o o' : Option (Fin m × Fin 2)) : coordL m o (bas m o') = if o = o' then 1 else 0 := by
  rw [coordL_apply, bas, PiLp.single_apply]

/-- `ω₀ = Σ dx_i ∧ dy_i`. -/
def stdOm : (Ehat m) [⋀^Fin 2]→L[ℝ] ℝ := ∑ i, wedge (coordL m (some (i, 0))) (coordL m (some (i, 1)))

theorem stdOm_apply (u v : Ehat m) : stdOm m ![u, v] =
    ∑ i, (u (some (i, 0)) * v (some (i, 1)) - v (some (i, 0)) * u (some (i, 1))) := by
  rw [stdOm, ContinuousAlternatingMap.sum_apply]; rfl

theorem stdOm_bas_none (v : Ehat m) : stdOm m ![bas m none, v] = 0 := by
  rw [stdOm_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : ∀ p, (bas m none) (some p) = 0 := fun p => by rw [← coordL_apply, coordL_bas]; simp
  rw [h, h]; ring

theorem finrank_Ehat : finrank ℝ (Ehat m) = 2 * (m + 1) - 1 := by
  rw [finrank_euclideanSpace, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  omega

/-- `λ ∧ ω₀^m ≠ 0` whenever `λ(∂_z) = 1`. -/
theorem lamOmPow_stdOm {l : (Ehat m) [⋀^Fin 1]→L[ℝ] ℝ} (hl : l ![bas m none] = 1) :
    lamOmPow m (oneL _ l).toLinearMap (twoLin (stdOm m)) ≠ 0 := by
  let e : Fin m × Fin 2 → Ehat m := fun p => bas m (some p) - l ![bas m (some p)] • bas m none
  have he : ∀ p o, (e p) (some o) = if o = p then 1 else 0 := fun p o => by
    change coordL m (some o) (e p) = _
    simp only [e, map_sub, map_smul, coordL_bas]
    simp
  refine lamOmPow_ne_zero_of_symplecticTuple (twoLin_swap _) (r := bas m none) (e := e) ?_
    (fun p => ?_) (fun i j => ?_) fun i j b => ?_
  · exact (oneL_apply _ _).trans hl
  · change oneL _ l (e p) = 0
    simp only [e, map_sub, map_smul, oneL_apply, hl]; simp
  · rw [twoLin_apply, stdOm_apply]
    simp only [he, Prod.mk.injEq]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  · rw [twoLin_apply, stdOm_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [he, Prod.mk.injEq]
    fin_cases b <;> simp

/-- The linear map `J₀(z, x, y) = (0, -y, x)`. -/
def Jhat : Ehat m →L[ℝ] Ehat m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun o => o.elim 0 fun p =>
        if p.2 = 0 then -v (some (p.1, 1)) else v (some (p.1, 0))
      map_add' := fun v w => by
        ext o; rcases o with _ | ⟨i, b⟩
        · simp
        · fin_cases b <;> simp; ring
      map_smul' := fun a v => by
        ext o; rcases o with _ | ⟨i, b⟩
        · simp
        · fin_cases b <;> simp }

theorem Jhat_none (v : Ehat m) : Jhat m v none = 0 := rfl

theorem Jhat_zero (v : Ehat m) (i : Fin m) : Jhat m v (some (i, 0)) = -v (some (i, 1)) := rfl

theorem Jhat_one (v : Ehat m) (i : Fin m) : Jhat m v (some (i, 1)) = v (some (i, 0)) := rfl

theorem Jhat_bas : Jhat m (bas m none) = 0 := by
  have h : ∀ p, (bas m none) (some p) = 0 := fun p => by rw [← coordL_apply, coordL_bas]; simp
  ext o; rcases o with _ | ⟨i, b⟩
  · rfl
  · fin_cases b
    · exact (Jhat_zero m _ i).trans (by rw [h]; simp)
    · exact (Jhat_one m _ i).trans (by rw [h]; simp)

theorem Jhat_Jhat (v : Ehat m) : Jhat m (Jhat m v) = -v + v none • bas m none := by
  have h : ∀ o, (v none • bas m none) o = if o = none then v none else 0 := fun o => by
    change v none * coordL m o (bas m none) = _
    rw [coordL_bas]; split_ifs <;> simp
  ext o
  rw [PiLp.add_apply, h, PiLp.neg_apply]
  rcases o with _ | ⟨i, b⟩
  · simp [Jhat_none]
  · fin_cases b
    · refine (Jhat_zero m _ i).trans ?_
      rw [Jhat_one]; simp
    · refine (Jhat_one m _ i).trans ?_
      rw [Jhat_zero]; simp

theorem stdOm_Jhat (u v : Ehat m) : stdOm m ![u, Jhat m v] =
    ∑ i, (u (some (i, 0)) * v (some (i, 0)) + u (some (i, 1)) * v (some (i, 1))) := by
  rw [stdOm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Jhat_one, Jhat_zero]; ring

theorem stdOm_Jhat_symm (u v : Ehat m) :
    stdOm m ![u, Jhat m v] = stdOm m ![v, Jhat m u] := by
  rw [stdOm_Jhat, stdOm_Jhat]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `ω₀(v, J₀ v) > 0` unless `v` is a multiple of `∂_z`. -/
theorem stdOm_Jhat_pos {v : Ehat m} (hv : ∃ p, v (some p) ≠ 0) : 0 < stdOm m ![v, Jhat m v] := by
  obtain ⟨⟨i, b⟩, hp⟩ := hv
  rw [stdOm_Jhat]
  refine Finset.sum_pos' (fun j _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    ⟨i, Finset.mem_univ _, ?_⟩
  fin_cases b
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.2 hp) (mul_self_nonneg _)
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.2 hp)

/-- A vector with `v(z) = 0` and all other coordinates `0` vanishes. -/
theorem Ehat_eq_zero {v : Ehat m} (h0 : v none = 0) (h : ∀ p, v (some p) = 0) : v = 0 := by
  ext o; rcases o with _ | p
  · exact h0
  · exact h p

end Model

/-! ### Structures on `ℝ^{2m+1}` -/

section Affine

variable {m : ℕ} {b : (Ehat m) [⋀^Fin 2]→L[ℝ] ℝ}

theorem affineForm_bas (hb : ∀ v, b ![bas m none, v] = 0) (x : Ehat m) :
    affineForm (coordL m none) b x ![bas m none] = 1 := by
  rw [affineForm_apply, coordL_bas, two_swap, hb]; simp

/-- **`λ = dz + ½ b(x, ·)`, `ω = Σ dx_i ∧ dy_i` on `ℝ^{2m+1}`**, for a constant `2`-form `b` with
`b(∂_z, ·) = 0`: a stable Hamiltonian structure with `dλ = b` and Reeb field `∂_z`. -/
def affineSH (hb : ∀ v, b ![bas m none, v] = 0) : StableHamiltonian (Ehat m) (Ehat m) (m + 1) where
  lam := affineForm (coordL m none) b
  om := fun _ => stdOm m
  one_le := by omega
  dim := finrank_Ehat m
  smooth_lam := isSmoothForm_affineForm _ _
  smooth_om := isSmoothForm_const _
  closed := dForm_const _
  rank q := finrank_range_of_lamOmPow_ne_zero (m := m) (by rw [finrank_Ehat]; omega) (twoLin_swap _)
    (lamOmPow_stdOm m (affineForm_bas hb q))
  volume q := lamOmPow_stdOm m (affineForm_bas hb q)
  stable R hR q v := by
    have hvol : IsVolume m (affineForm (coordL m none) b) (fun _ => stdOm m) := fun q =>
      lamOmPow_stdOm m (affineForm_bas hb q)
    have hd : finrank ℝ (Ehat m) = 2 * m + 1 := by rw [finrank_Ehat]; omega
    have hRc : R = fun _ => bas m none := funext fun p =>
      (existsUnique_reebAt hd hvol (fun q => finrank_range_of_lamOmPow_ne_zero hd (twoLin_swap _)
        (hvol q)) p).unique (hR p) ⟨affineForm_bas hb p, stdOm_bas_none m⟩
    have hRs : IsSmoothField R := isSmoothField_of_reeb hd (isSmoothForm_affineForm _ _)
      (isSmoothForm_const _) hvol hR
    have h2 : (fun p => affineForm (coordL m none) b p ![R p]) = fun _ => (1 : ℝ) :=
      funext fun p => (hR p).one
    have h3 : dfun 𝓘(ℝ, Ehat m) (fun _ : Ehat m => (1 : ℝ)) q v = 0 :=
      congrArg (fun L : Ehat m →L[ℝ] ℝ => L v)
        (mfderiv_const (I := 𝓘(ℝ, Ehat m)) (I' := 𝓘(ℝ, ℝ)))
    rw [lieDerivOne_eq hRs (isSmoothForm_affineForm _ _), h2, h3, dForm_affineForm, hRc, hb,
      add_zero]

theorem affineSH_reeb (hb : ∀ v, b ![bas m none, v] = 0) (q : Ehat m) :
    (affineSH hb).reeb q = bas m none :=
  ((affineSH hb).existsUnique_reebAt q).unique ((affineSH hb).reeb_spec q)
    ⟨affineForm_bas hb q, stdOm_bas_none m⟩

theorem mem_xi_affineSH (hb : ∀ v, b ![bas m none, v] = 0) (q v : Ehat m) :
    v ∈ (affineSH hb).xi q ↔ v none + 2⁻¹ * b ![q, v] = 0 := by
  rw [StableHamiltonian.mem_xi]
  change affineForm (coordL m none) b q ![v] = 0 ↔ _
  rw [affineForm_apply, coordL_apply]

/-- The compatible `J` on `ξ = ker λ`: the lift of `J₀` on `ℝ^{2m}` to `ξ`. -/
def affineJ (hb : ∀ v, b ![bas m none, v] = 0) : (affineSH hb).CompatibleJ where
  J q := Jhat m - ((2⁻¹ : ℝ) • (twoL _ b q).comp (Jhat m)).smulRight (bas m none)
  smooth q := by
    have h : endChart (fun q : Ehat m => Jhat m -
        ((2⁻¹ : ℝ) • (twoL _ b q).comp (Jhat m)).smulRight (bas m none)) q = fun q : Ehat m =>
        Jhat m - ((2⁻¹ : ℝ) • (twoL _ b q).comp (Jhat m)).smulRight (bas m none) := by
      funext y
      have hid : ∀ (y : Ehat m) (v : Ehat m), frameAt q y v = v := fun y v =>
        tangentCoordChange_self (I := 𝓘(ℝ, Ehat m)) (x := y) (mem_extChartAt_source _)
      have hid' : ∀ (y : Ehat m) (v : Ehat m), coframeAt q y v = v := fun y v =>
        tangentCoordChange_self (I := 𝓘(ℝ, Ehat m)) (x := y) (mem_extChartAt_source _)
      ext1 v
      refine (hid' _ _).trans ?_
      exact congrArg (fun u => Jhat m u - (2⁻¹ * twoL _ b y (Jhat m u)) • bas m none) (hid y v)
    rw [h]
    have h1 : ContDiff ℝ ∞ fun q : Ehat m => (2⁻¹ : ℝ) • (twoL _ b q).comp (Jhat m) :=
      ((twoL _ b).contDiff.clm_comp contDiff_const).const_smul (2⁻¹ : ℝ)
    exact (contDiff_const.sub (h1.smulRight contDiff_const)).contDiffOn
  reeb q := by
    rw [affineSH_reeb]
    change Jhat m (bas m none) - (2⁻¹ * twoL _ b q (Jhat m (bas m none))) • bas m none = 0
    rw [Jhat_bas, map_zero]; simp
  mem_xi q v := by
    rw [mem_xi_affineSH]
    change coordL m none (Jhat m v - (2⁻¹ * twoL _ b q (Jhat m v)) • bas m none) +
      2⁻¹ * b ![q, Jhat m v - (2⁻¹ * twoL _ b q (Jhat m v)) • bas m none] = 0
    have h : twoL _ b q (bas m none) = 0 := by rw [twoL_apply, two_swap, hb, neg_zero]
    rw [← twoL_apply, map_sub, map_smul, map_sub, map_smul, h, coordL_bas, coordL_apply, Jhat_none]
    simp
  sq q v hv := by
    rw [mem_xi_affineSH] at hv
    have h : twoL _ b q (bas m none) = 0 := by rw [twoL_apply, two_swap, hb, neg_zero]
    change Jhat m (Jhat m v - (2⁻¹ * twoL _ b q (Jhat m v)) • bas m none) -
      (2⁻¹ * twoL _ b q (Jhat m (Jhat m v - (2⁻¹ * twoL _ b q (Jhat m v)) • bas m none))) •
        bas m none = -v
    rw [map_sub, map_smul, Jhat_bas, smul_zero, sub_zero, Jhat_Jhat, map_add, map_neg, map_smul, h,
      smul_zero, add_zero, twoL_apply, add_sub_assoc, ← sub_smul]
    have h2 : v none - 2⁻¹ * -b ![q, v] = 0 := by linarith
    rw [h2, zero_smul, add_zero]
  symm q u _ v _ := by
    have h : ∀ u v : Ehat m, stdOm m ![u, Jhat m v - (2⁻¹ * twoL _ b q (Jhat m v)) • bas m none] =
        stdOm m ![u, Jhat m v] := fun u v => by
      have h1 : twoL _ (stdOm m) u (bas m none) = 0 := by
        rw [twoL_apply, two_swap, stdOm_bas_none, neg_zero]
      rw [← twoL_apply, map_sub, map_smul, h1, smul_zero, sub_zero, twoL_apply]
    exact (h u v).trans ((stdOm_Jhat_symm m u v).trans (h v u).symm)
  pos q v hv hv0 := by
    have h : stdOm m ![v, Jhat m v - (2⁻¹ * twoL _ b q (Jhat m v)) • bas m none] =
        stdOm m ![v, Jhat m v] := by
      have h1 : twoL _ (stdOm m) v (bas m none) = 0 := by
        rw [twoL_apply, two_swap, stdOm_bas_none, neg_zero]
      rw [← twoL_apply, map_sub, map_smul, h1, smul_zero, sub_zero, twoL_apply]
    refine lt_of_lt_of_eq (stdOm_Jhat_pos m ?_) h.symm
    by_contra hne
    push Not at hne
    rw [mem_xi_affineSH] at hv
    -- `v = v(z) ∂_z`, so `b(q, v) = 0` and `v(z) = 0`
    have h1 : v = v none • bas m none := by
      ext o
      change _ = v none * coordL m o (bas m none)
      rw [coordL_bas]
      rcases o with _ | p
      · simp
      · rw [hne p]; simp
    have h2 : b ![q, v] = 0 := by
      rw [h1, ← twoL_apply, map_smul, twoL_apply, two_swap, hb]; simp
    exact hv0 (Ehat_eq_zero m (by linarith) hne)

/-- **The standard contact form** `dz + ½ Σ (x_i dy_i - y_i dx_i)` on `ℝ^{2m+1}`. -/
theorem isContactForm_std (m : ℕ) :
    IsContactForm (m + 1) (affineForm (coordL m none) (stdOm m)) where
  smooth := isSmoothForm_affineForm _ _
  volume q := by
    rw [dForm_affineForm]
    exact lamOmPow_stdOm m (affineForm_bas (stdOm_bas_none m) q)

/-- The standard contact form on `ℝ^{2m+1}` as a stable Hamiltonian structure `(λ, dλ)`. -/
def contactStd (m : ℕ) : StableHamiltonian (Ehat m) (Ehat m) (m + 1) :=
  StableHamiltonian.ofContact (isContactForm_std m) (by omega) (finrank_Ehat m)

/-- **In Lemma 18.5 the number `ε` depends on `J` as well.**  On `ℝ⁵` with
`λ = dz + ½ b(x, ·)`, `b = -ω + dx₀ ∧ dx₁ - dy₀ ∧ dy₁`, the form `ω + t dλ` is non-degenerate on `ξ`
for every `t`, so every `ε > 0`, in particular `ε = 4`, serves for Lemma 18.3; but for
`φ(s) = (8/π) arctan s` in `Σ_4` the form `Q_φ` takes the value `-1`. -/
theorem lemma_18_5_dependence_on_J :
    ∃ (H : StableHamiltonian (Ehat 2) (Ehat 2) 3) (J : H.CompatibleJ), H.IsAdmissible 4 ∧
      ∃ φ ∈ Sigma 4, (∀ s, 0 < deriv φ s) ∧ IsSymplecticForm (H.Omega φ) ∧
        ∃ s q x, J.Qform φ s q x < 0 := by
  let b : (Ehat 2) [⋀^Fin 2]→L[ℝ] ℝ := -stdOm 2 +
    (wedge (coordL 2 (some (0, 0))) (coordL 2 (some (1, 0))) -
      wedge (coordL 2 (some (0, 1))) (coordL 2 (some (1, 1))))
  have hbv : ∀ u v : Ehat 2, b ![u, v] = -stdOm 2 ![u, v] +
      ((u (some (0, 0)) * v (some (1, 0)) - v (some (0, 0)) * u (some (1, 0))) -
        (u (some (0, 1)) * v (some (1, 1)) - v (some (0, 1)) * u (some (1, 1)))) := fun u v => rfl
  have hr : ∀ p, (bas 2 none) (some p) = 0 := fun p => by rw [← coordL_apply, coordL_bas]; simp
  have hb : ∀ v, b ![bas 2 none, v] = 0 := fun v => by
    rw [hbv, stdOm_bas_none, hr, hr, hr, hr]; ring
  have hbas : ∀ p o, (bas 2 (some p)) (some o) = if o = p then 1 else 0 := fun p o => by
    rw [← coordL_apply, coordL_bas]; simp
  have hadm : (affineSH hb).IsAdmissible 4 := by
    refine ⟨by norm_num, fun t _ q v hv hu => ?_⟩
    have hu' : ∀ u : Ehat 2, stdOm 2 ![v, u] + t * b ![v, u] = 0 := fun u => by
      have h1 := hu _ ((affineSH hb).sub_mem_xi q u)
      rw [affineSH_reeb] at h1
      have h2 : dForm (affineSH hb).lam q = b := congrFun (dForm_affineForm _ _) q
      rw [h2] at h1
      change stdOm 2 _ + _ = 0 at h1
      rw [← twoL_apply, ← twoL_apply, map_sub, map_smul, map_sub, map_smul, twoL_apply, twoL_apply,
        twoL_apply, twoL_apply, two_swap b v (bas 2 none), two_swap (stdOm 2) v (bas 2 none), hb,
        stdOm_bas_none] at h1
      simpa using h1
    have e1 := hu' (bas 2 (some (0, 0)))
    have e2 := hu' (bas 2 (some (1, 0)))
    have e3 := hu' (bas 2 (some (0, 1)))
    have e4 := hu' (bas 2 (some (1, 1)))
    rw [hbv, stdOm_apply, Fin.sum_univ_two] at e1 e2 e3 e4
    simp only [hbas, Prod.mk.injEq] at e1 e2 e3 e4
    norm_num at e1 e2 e3 e4
    have ht : 0 < (1 - t) ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (1 - t), sq_nonneg t]
    have h00 : v (some (0, 0)) = 0 := by
      have : ((1 - t) ^ 2 + t ^ 2) * v (some (0, 0)) = 0 := by linear_combination (1 - t) * e3 + t * e2
      exact (mul_eq_zero.1 this).resolve_left ht.ne'
    have h11 : v (some (1, 1)) = 0 := by
      have : ((1 - t) ^ 2 + t ^ 2) * v (some (1, 1)) = 0 := by linear_combination t * e3 - (1 - t) * e2
      exact (mul_eq_zero.1 this).resolve_left ht.ne'
    have h10 : v (some (1, 0)) = 0 := by
      have : ((1 - t) ^ 2 + t ^ 2) * v (some (1, 0)) = 0 := by linear_combination (1 - t) * e4 - t * e1
      exact (mul_eq_zero.1 this).resolve_left ht.ne'
    have h01 : v (some (0, 1)) = 0 := by
      have : ((1 - t) ^ 2 + t ^ 2) * v (some (0, 1)) = 0 := by linear_combination -(1 - t) * e1 - t * e4
      exact (mul_eq_zero.1 this).resolve_left ht.ne'
    have hvp : ∀ p, v (some p) = 0 := by
      rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> assumption
    rw [mem_xi_affineSH] at hv
    have hv1 : v = v none • bas 2 none := by
      ext o
      change _ = v none * coordL 2 o (bas 2 none)
      rw [coordL_bas]
      rcases o with _ | p
      · simp
      · rw [hvp p]; simp
    have h2 : b ![q, v] = 0 := by
      rw [hv1, ← twoL_apply, map_smul, twoL_apply, two_swap, hb]; simp
    exact Ehat_eq_zero 2 (by linarith) hvp
  have hφd : ∀ s, HasDerivAt (fun s => 8 / Real.pi * Real.arctan s) (8 / Real.pi * (1 / (1 + s ^ 2)))
      s := fun s => (Real.hasDerivAt_arctan s).const_mul _
  have hφ' : ∀ s, 0 < deriv (fun s => 8 / Real.pi * Real.arctan s) s := fun s => by
    rw [(hφd s).deriv]; have := Real.pi_pos; positivity
  have hφs : ContDiff ℝ ∞ fun s => 8 / Real.pi * Real.arctan s :=
    contDiff_const.mul Real.contDiff_arctan
  have hφb : ∀ s, 8 / Real.pi * Real.arctan s ∈ Icc (-4 : ℝ) 4 := fun s => by
    have h1 := Real.neg_pi_div_two_lt_arctan s
    have h2 := Real.arctan_lt_pi_div_two s
    have hπ := Real.pi_pos
    constructor
    · rw [div_mul_eq_mul_div, le_div_iff₀ hπ]; linarith
    · rw [div_mul_eq_mul_div, div_le_iff₀ hπ]; linarith
  refine ⟨affineSH hb, affineJ hb, hadm, _, ⟨hφs, hφb, fun s => (hφ' s).le⟩, hφ',
    (affineSH hb).isSymplecticForm_Omega hadm hφs hφb hφ', 1, 0,
    (0, (0 : ℝ) • (affineSH hb).reeb 0 + bas 2 (some (0, 0))), ?_⟩
  have hb0 : ∀ v, b ![(0 : Ehat 2), v] = 0 := fun v => by rw [← twoL_apply, map_zero]; rfl
  have hξ : bas 2 (some (0, 0)) ∈ (affineSH hb).xi 0 := by
    rw [mem_xi_affineSH, hb0, ← coordL_apply, coordL_bas]; simp
  rw [(affineJ hb).Qform_eq hφs 1 0 0 0 hξ]
  have hJ : (affineJ hb).J 0 (bas 2 (some (0, 0))) = Jhat 2 (bas 2 (some (0, 0))) := by
    change Jhat 2 _ - (2⁻¹ * twoL _ b 0 _) • bas 2 none = _
    rw [map_zero]; simp
  have hd : dForm (affineSH hb).lam 0 = b := congrFun (dForm_affineForm _ _) 0
  rw [hJ, hd]
  change stdOm 2 _ + _ + _ < 0
  have h1 : stdOm 2 ![bas 2 (some (0, 0)), Jhat 2 (bas 2 (some (0, 0)))] = 1 := by
    rw [stdOm_Jhat, Fin.sum_univ_two]
    simp only [hbas, Prod.mk.injEq]; norm_num
  have h2 : b ![bas 2 (some (0, 0)), Jhat 2 (bas 2 (some (0, 0)))] = -1 := by
    rw [hbv, h1, Jhat_zero, Jhat_zero, Jhat_one, Jhat_one]
    simp only [hbas, Prod.mk.injEq]; norm_num
  rw [h1, h2, Real.arctan_one]
  have hπ := Real.pi_pos.ne'
  field_simp
  norm_num

end Affine

/-! ### The torus `ℝ^ι / ℤ^ι` -/

section Torus

open GWMemoir

variable (ι : Type) [Fintype ι]

/-- The integer lattice of `ℝ^ι`. -/
def intLattice : TorusLattice (EuclideanSpace ℝ ι) where
  Λ :=
    { carrier := {v | ∀ p, ∃ z : ℤ, v p = z}
      add_mem' := fun {a b} ha hb p => by
        obtain ⟨z, hz⟩ := ha p
        obtain ⟨z', hz'⟩ := hb p
        exact ⟨z + z', by simp [hz, hz']⟩
      zero_mem' := fun p => ⟨0, by simp⟩
      neg_mem' := fun {a} ha p => by
        obtain ⟨z, hz⟩ := ha p
        exact ⟨-z, by simp [hz]⟩ }
  sep v hv h0 := by
    obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
      by_contra h
      push Not at h
      exact h0 (PiLp.ext fun p => by simp [h p])
    obtain ⟨z, hz⟩ := hv p
    have hz0 : z ≠ 0 := by rintro rfl; exact hp (by simp [hz])
    have h1 : (1 : ℝ) ≤ ‖v p‖ := by
      rw [hz, Real.norm_eq_abs, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hz0
    exact h1.trans (PiLp.norm_apply_le v p)

theorem intLattice_cocompact : (intLattice ι).Cocompact := by
  refine ⟨(WithLp.equiv 2 _).symm '' Set.pi univ fun _ => Icc (0 : ℝ) 1,
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _), fun v => ?_⟩
  refine ⟨(WithLp.equiv 2 _).symm fun p => Int.fract (v p), ⟨_, fun p _ =>
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩, fun p => ⟨⌊v p⌋, ?_⟩⟩
  change v p - Int.fract (v p) = _
  rw [Int.fract, sub_sub_cancel]

/-- The torus `ℝ^ι / ℤ^ι`. -/
abbrev IntTorus : Type := TorusQ (intLattice ι)

instance : CompactSpace (IntTorus ι) := (intLattice_cocompact ι).compactSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : TorusLattice E)

omit [FiniteDimensional ℝ E] in
theorem symm_mem_chart_source {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] (q : Q) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    (extChartAt 𝓘(ℝ, E) q).symm y ∈ (chartAt E q).source := by
  rw [← extChartAt_source 𝓘(ℝ, E)]; exact (extChartAt 𝓘(ℝ, E) q).map_target hy

/-- A constant form on `E / Λ` is constant in every chart. -/
theorem formChart_torus_const {k : ℕ} (w : E [⋀^Fin k]→L[ℝ] ℝ) (q : TorusQ L) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) q).target) : formChart (fun _ : TorusQ L => w) q y = w := by
  have h := torus_tcc L (symm_mem_chart_source q hy)
    (mem_chart_source E ((extChartAt 𝓘(ℝ, E) q).symm y))
  ext v
  exact congrArg w (funext fun i => congrArg (fun A : E →L[ℝ] E => A (v i)) h)

theorem isSmoothForm_torus_const {k : ℕ} (w : E [⋀^Fin k]→L[ℝ] ℝ) :
    IsSmoothForm (fun _ : TorusQ L => w) := fun q =>
  contDiffOn_const.congr fun _ hy => formChart_torus_const L w q hy

theorem dForm_torus_const {k : ℕ} (w : E [⋀^Fin k]→L[ℝ] ℝ) :
    dForm (fun _ : TorusQ L => w) = 0 := by
  funext q
  rw [dForm_eq_chart]
  have h : formChart (fun _ : TorusQ L => w) q =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) q q)] fun _ => w := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).mem_nhds
      (mem_extChartAt_target q)] with y hy
    exact formChart_torus_const L w q hy
  rw [h.extDeriv_eq]
  exact extDeriv_const' w _

/-- **The structure `(dz, Σ dx_i ∧ dy_i)` on the closed manifold `T^{2m+1}`.** -/
def torusSH (m : ℕ) : StableHamiltonian (Ehat m) (IntTorus (Option (Fin m × Fin 2))) (m + 1) where
  lam := fun _ => covec (coordL m none)
  om := fun _ => stdOm m
  one_le := by omega
  dim := finrank_Ehat m
  smooth_lam := isSmoothForm_torus_const _ _
  smooth_om := isSmoothForm_torus_const _ _
  closed := dForm_torus_const _ _
  rank q := finrank_range_of_lamOmPow_ne_zero (m := m) (by rw [finrank_Ehat]; omega) (twoLin_swap _)
    (lamOmPow_stdOm m (l := covec (coordL m none)) (by rw [covec_apply, coordL_bas]; simp))
  volume q := lamOmPow_stdOm m (by rw [covec_apply, coordL_bas]; simp)
  stable R hR q v := by
    have hvol : IsVolume m (fun _ : IntTorus (Option (Fin m × Fin 2)) => covec (coordL m none))
        (fun _ => stdOm m) := fun q =>
      lamOmPow_stdOm m (by rw [covec_apply, coordL_bas]; simp)
    have hd : finrank ℝ (Ehat m) = 2 * m + 1 := by rw [finrank_Ehat]; omega
    have hRs : IsSmoothField R := isSmoothField_of_reeb hd (isSmoothForm_torus_const _ _)
      (isSmoothForm_torus_const _ _) hvol hR
    have h2 : (fun p => (fun _ : IntTorus (Option (Fin m × Fin 2)) => covec (coordL m none)) p ![R p]) =
        fun _ => (1 : ℝ) := funext fun p => (hR p).one
    have h3 : dfun 𝓘(ℝ, Ehat m) (fun _ : IntTorus (Option (Fin m × Fin 2)) => (1 : ℝ)) q v = 0 :=
      congrArg (fun L : Ehat m →L[ℝ] ℝ => L v)
        (mfderiv_const (I := 𝓘(ℝ, Ehat m)) (I' := 𝓘(ℝ, ℝ)))
    rw [lieDerivOne_eq hRs (isSmoothForm_torus_const _ _), h2, h3, dForm_torus_const]
    simp

theorem torusSH_reeb (m : ℕ) (q) : (torusSH m).reeb q = bas m none :=
  ((torusSH m).existsUnique_reebAt q).unique ((torusSH m).reeb_spec q)
    ⟨by change coordL m none (bas m none) = 1; rw [coordL_bas]; simp, stdOm_bas_none m⟩

theorem mem_xi_torusSH (m : ℕ) (q) (v : Ehat m) : v ∈ (torusSH m).xi q ↔ v none = 0 := by
  rw [StableHamiltonian.mem_xi]; rfl

/-- The standard compatible `J₀` on `T^{2m+1}`. -/
def torusSHJ (m : ℕ) : (torusSH m).CompatibleJ where
  J _ := Jhat m
  smooth q := by
    refine contDiffOn_const (c := Jhat m) |>.congr fun y hy => ?_
    have h1 := torus_tcc (intLattice (Option (Fin m × Fin 2))) (symm_mem_chart_source q hy)
      (mem_chart_source (Ehat m) ((extChartAt 𝓘(ℝ, Ehat m) q).symm y))
    have h2 := torus_tcc (intLattice (Option (Fin m × Fin 2)))
      (mem_chart_source (Ehat m) ((extChartAt 𝓘(ℝ, Ehat m) q).symm y)) (symm_mem_chart_source q hy)
    rw [endChart, coframeAt, frameAt, h1, h2]
    rfl
  reeb q := by rw [torusSH_reeb]; exact Jhat_bas m
  mem_xi q v := (mem_xi_torusSH m q _).2 (Jhat_none m v)
  sq q v hv := by
    rw [mem_xi_torusSH] at hv
    rw [Jhat_Jhat, hv, zero_smul, add_zero]
  symm q u _ v _ := stdOm_Jhat_symm m u v
  pos q v hv hv0 := stdOm_Jhat_pos m (by
    by_contra hne
    push Not at hne
    exact hv0 (Ehat_eq_zero m ((mem_xi_torusSH m q v).1 hv) hne))

/-- Lemma 18.3 and Lemma 18.5 applied to `T^{2m+1}`. -/
example (m : ℕ) : ∃ ε > 0, ∀ φ ∈ Sigma ε,
    (∀ s q x, 0 ≤ (torusSHJ m).Qform φ s q x) ∧ ((∀ s, 0 < deriv φ s) →
      IsSymplecticForm ((torusSH m).Omega φ) ∧ ∀ s q x, x ≠ 0 → 0 < (torusSHJ m).Qform φ s q x) :=
  (torusSHJ m).lemma_18_5

end Torus

end SFT
