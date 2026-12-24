import GWMemoir.GwIsoQOutRep
import SFT.Orbit.StepTerm
import SFT.Orbit.CircleLoops

/-!
# The restriction to the circle `{0} × S¹`

Fish–Hofer, *Polyfold and SFT Notes II: Local-Local M-Polyfold Constructions*, §1.2, (M2), and §3.3:
the restriction of `h ∈ H^{ℓ,δ}(ℝ × S¹)`, `ℓ ≥ 2`, to the circle `{0} × S¹`.

* `rest0 k δ h0 hmono hk`: the sc-operator `H^{k,δ}(ℝ × S¹) → C(S¹)`, `h ↦ h(0, ·)`, for `k ≥ 2`; on level
  `m` it maps `H^{k+m,δ_m}` to `C^m(S¹)`, by the Sobolev embedding `H² ⊂ C⁰` for
  `h, ∂_t h, …, ∂_t^m h`.
* `rest0_toH`: on test functions it is the restriction; `rest0_coe`: for every `h` it is the
  restriction of the continuous representative.
* `rest0_eq_zero`: it vanishes if `h` vanishes near `s = 0`.
* `loopAvg`: the average `g ↦ ∮ g(t) dt`; `loopAvg_rest0`: it gives the circle average
  `GWMemoir.Neck.trH`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev MeasureTheory
open GWMemoir GWMemoir.Neck
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace SFT

/-! ## 1. The values on a circle, and the `t`-derivatives -/

section Lvl

variable {d : ℝ} {hd : 0 ≤ d}

/-- The restriction `H^{2,d}(ℝ × S¹) → C⁰(S¹)`, `u ↦ u(0, ·)`. -/
def rest2 (hd : 0 ≤ d) : H 2 hd →L[ℝ] C(UnitAddCircle, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        { toFun := Function.Periodic.lift (f := fun t => gwIsoQ_repH u (0, t)) (c := 1)
            fun t => gwIsoQ_repH_per u 0 t
          continuous_toFun := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
            ((gwIsoQ_repH_continuous u).comp (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t))) }
      map_add' := fun u v => by
        ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
        exact congrFun (gwIsoQ_repH_add u v) (0, t)
      map_smul' := fun c u => by
        ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
        exact congrFun (gwIsoQ_repH_smul c u) (0, t) }
    3 fun u => (ContinuousMap.norm_le _ (by positivity)).2 fun x => by
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact gwIsoQ_repH_bound u (0, t)

lemma rest2_coe (u : H 2 hd) (t : ℝ) :
    rest2 hd u (t : UnitAddCircle) = gwIsoQ_repH u (0, t) := rfl

lemma repH_toH {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) : gwIsoQ_repH (toH 2 hd hφ) = φ :=
  gwIsoQ_repH_eq hφ.smooth.continuous hφ.periodic (Neck.val_toH (m := 2) (hδ := hd) hφ)

/-- `∂_t^i`, on functions. -/
def DtI : ℕ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ
  | 0, φ => φ
  | i + 1, φ => DtI i (Dt φ)

lemma isTest_DtI : ∀ (i : ℕ) {φ : ℝ × ℝ → ℝ}, IsTest φ → IsTest (DtI i φ)
  | 0, _, h => h
  | i + 1, _, h => isTest_DtI i h.dt

lemma DtI_eq : ∀ (i : ℕ) {φ : ℝ × ℝ → ℝ}, IsTest φ → ∀ s t,
    DtI i φ (s, t) = iteratedDeriv i (fun u => φ (s, u)) t
  | 0, _, _, _, _ => by simp [DtI]
  | i + 1, φ, h, s, t => by
    have e : deriv (fun u => φ (s, u)) = fun u => Dt φ (s, u) := funext fun u =>
      (hasDerivAt_t (h.smooth.differentiable (by simp)) s u).deriv
    rw [iteratedDeriv_succ', e]
    exact DtI_eq i h.dt s t

/-- `∂_t^i : H^{n+i,d} → H^{n,d}`. -/
def dtI (n : ℕ) (hd : 0 ≤ d) : ∀ i, H (n + i) hd →L[ℝ] H n hd
  | 0 => ContinuousLinearMap.id ℝ _
  | i + 1 => (dtI n hd i).comp (dtH (n + i) hd)

lemma dtI_toH (n : ℕ) : ∀ (i : ℕ) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ),
    dtI n hd i (toH (n + i) hd hφ) = toH n hd (isTest_DtI i hφ)
  | 0, _, _ => rfl
  | i + 1, φ, hφ => by
    change dtI n hd i (dtH (n + i) hd (toH (n + i + 1) hd hφ)) = _
    rw [dtH_toH]; exact dtI_toH n i hφ.dt

/-- The restriction of a test function to a circle. -/
lemma isLoop_test {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (s : ℝ) : IsLoop fun t => φ (s, t) :=
  ⟨hφ.smooth.comp (contDiff_const.prodMk contDiff_id), hφ.periodic s⟩

/-- The `i`-th component `u ↦ ∂_t^i u(0, ·)`. -/
def restC (n m : ℕ) (hd : 0 ≤ d) (hn : 2 + m ≤ n) (i : Fin (m + 1)) :
    H n hd →L[ℝ] C(UnitAddCircle, ℝ) :=
  (rest2 hd).comp ((dtI 2 hd i).comp
    (inclH hd hd (show 2 + (i : ℕ) ≤ n by have := i.2; omega) le_rfl))

lemma restC_toH (n m : ℕ) (hn : 2 + m ≤ n) (i : Fin (m + 1)) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    restC n m hd hn i (toH n hd hφ) = (loopOf (isLoop_test hφ 0) m).1 i := by
  ext x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  change rest2 hd (dtI 2 hd i (inclH hd hd _ le_rfl (toH n hd hφ))) (t : UnitAddCircle) =
    (loopOf (isLoop_test hφ 0) m).1 i (t : UnitAddCircle)
  rw [inclH_toH, dtI_toH, rest2_coe, repH_toH, loopOf_coe, DtI_eq _ hφ]

/-- **The restriction on level `m`**, `H^{n,d}(ℝ × S¹) → C^m(S¹)` for `n ≥ m + 2`. -/
def restL (n m : ℕ) (hd : 0 ≤ d) (hn : 2 + m ≤ n) : H n hd →L[ℝ] loopLvl m :=
  (ContinuousLinearMap.pi fun i => restC n m hd hn i).codRestrict (loopLvl m) fun u => by
    have hcl : IsClosed {u : H n hd |
        (ContinuousLinearMap.pi fun i => restC n m hd hn i) u ∈ loopLvl m} :=
      (isClosed_loopLvl m).preimage (ContinuousLinearMap.continuous _)
    have h : {u : H n hd | (ContinuousLinearMap.pi fun i => restC n m hd hn i) u ∈ loopLvl m} =
        univ := by
      refine (hcl.closure_eq.symm.trans ?_)
      refine Set.eq_univ_of_univ_subset ?_
      rw [← (dense_test n hd).closure_eq]
      refine closure_mono ?_
      rintro _ ⟨φ, hφ, rfl⟩
      have e : (ContinuousLinearMap.pi fun i => restC n m hd hn i) (toH n hd hφ) =
          (loopOf (isLoop_test hφ 0) m).1 := funext fun i => restC_toH n m hn i hφ
      rw [mem_ofPred_eq, e]
      exact (loopOf (isLoop_test hφ 0) m).2
    exact (h ▸ mem_univ u : u ∈ {u : H n hd |
      (ContinuousLinearMap.pi fun i => restC n m hd hn i) u ∈ loopLvl m})

lemma restL_toH (n m : ℕ) (hn : 2 + m ≤ n) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    restL n m hd hn (toH n hd hφ) = loopOf (isLoop_test hφ 0) m :=
  Subtype.ext (funext fun i => restC_toH n m hn i hφ)

/-- The value on the circle, for the continuous representative. -/
lemma restL_coe (n m : ℕ) (hn : 2 + m ≤ n) (u : H n hd) {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hper : ∀ s t, g (s, t + 1) = g (s, t)) (hug : valCLM n hd u =ᵐ[cyl] g) (t : ℝ) :
    (restL n m hd hn u).1 0 (t : UnitAddCircle) = g (0, t) := by
  change rest2 hd (inclH hd hd (by omega : 2 ≤ n) le_rfl u) (t : UnitAddCircle) = g (0, t)
  rw [rest2_coe, gwIsoQ_repH_eq (u := inclH hd hd (by omega : 2 ≤ n) le_rfl u) hg hper hug]

end Lvl

lemma loop_ext {m : ℕ} {g h : loopLvl m} (e : g.1 0 = h.1 0) : g = h := by
  apply loopScale.toBase_injective m
  apply loopLvl_zero_ext
  exact (loop_toBase m g).trans (e.trans (loop_toBase m h).symm)

/-! ## 2. The sc-operator -/

section Sc

variable (k : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hk : 2 ≤ k)

local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- **The restriction to `{0} × S¹`** as an sc-operator `H^{k,δ}(ℝ × S¹) → C(S¹)`. -/
def rest0 : ScOperator (Zs δ h0 hmono k) loopSc where
  lvl m := restL (k + m) m (hdm m) (by omega)
  incl_comm m x := by
    have := Continuous.ext_on (dense_test (k + (m + 1)) (hdm (m + 1)))
      ((loopIncl m).comp (restL (k + (m + 1)) (m + 1) (hdm (m + 1)) (by omega))).continuous
      ((restL (k + m) m (hdm m) (by omega)).comp ((Zs δ h0 hmono k).incl m)).continuous
      (by
        rintro _ ⟨φ, hφ, rfl⟩
        change loopIncl m (restL (k + (m + 1)) (m + 1) (hdm (m + 1)) _ (toH _ _ hφ)) =
          restL (k + m) m (hdm m) _ ((Zs δ h0 hmono k).incl m (toH _ _ hφ))
        have e : (Zs δ h0 hmono k).incl m (toH (k + (m + 1)) (hdm (m + 1)) hφ) =
            toH (k + m) (hdm m) hφ := valCLM_injective rfl
        rw [e, restL_toH, restL_toH]
        rfl)
    exact congrFun this x

variable {k δ h0 hmono hk}

lemma rest0_toH (m : ℕ) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    rest0 k δ h0 hmono hk m (toH (k + m) (hdm m) hφ) = loopOf (isLoop_test hφ 0) m :=
  restL_toH _ _ _ hφ

/-- **The value**: `(h|_{\{0\} × S¹})(t) = g(0, t)` for the continuous representative `g` of `h`. -/
theorem rest0_coe (m : ℕ) (u : H (k + m) (hdm m)) {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hper : ∀ s t, g (s, t + 1) = g (s, t)) (hug : valCLM (k + m) (hdm m) u =ᵐ[cyl] g) (t : ℝ) :
    (rest0 k δ h0 hmono hk m u).1 0 (t : UnitAddCircle) = g (0, t) :=
  restL_coe _ _ _ u hg hper hug t

/-- The restriction to the circle vanishes if `h` vanishes on a neighbourhood of it. -/
theorem rest0_eq_zero (m : ℕ) (u : H (k + m) (hdm m)) {J : Set ℝ} (hJ : IsOpen J) (h0J : (0 : ℝ) ∈ J)
    (hu : Van J (valCLM (k + m) (hdm m) u)) : rest0 k δ h0 hmono hk m u = 0 := by
  refine loop_ext (m := m) ?_
  ext x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  set v : H 2 (hdm m) := inclH (hdm m) (hdm m) (by omega) le_rfl u
  change gwIsoQ_repH v (0, t) = 0
  classical
  set F : ℝ × ℝ → ℝ := fun y => if y.1 ∈ J then 0 else gwIsoQ_repH v y with hF
  have hFJ : ∀ y : ℝ × ℝ, y.1 ∈ J → F y = 0 := fun y hy => if_pos hy
  have h1 := gwIsoQ_repH_eqOn v (F := F) hJ (continuousOn_const.congr fun y hy => hFJ y hy.1)
    (fun s hs t => by rw [hFJ _ hs, hFJ _ hs]) (by
      filter_upwards [gwIsoQ_repH_ae v, hu] with y h1 h2
      by_cases h : y.1 ∈ J
      · rw [hFJ y h]; exact h2 h
      · rw [h1, hF]; exact (if_neg h).symm)
  rw [h1 (show ((0 : ℝ), t) ∈ J ×ˢ univ from ⟨h0J, trivial⟩), hFJ _ h0J]

/-- **The restriction of a product** `χ(s) h` is `χ(0)` times the one of `h`. -/
lemma rest0_mulHL_smul (m : ℕ) {χ : ℝ → ℝ} (hχ : Mult (k + m) χ) (u : H (k + m) (hdm m)) :
    rest0 k δ h0 hmono hk m (mulHL χ hχ u) = χ 0 • rest0 k δ h0 hmono hk m u := by
  have := Continuous.ext_on (dense_test (k + m) (hdm m))
    ((rest0 k δ h0 hmono hk m).comp (mulHL χ hχ)).continuous
    (χ 0 • rest0 k δ h0 hmono hk m).continuous (by
      rintro _ ⟨φ, hφ, rfl⟩
      change rest0 k δ h0 hmono hk m (mulHL χ hχ (toH _ _ hφ)) =
        χ 0 • rest0 k δ h0 hmono hk m (toH _ _ hφ)
      rw [mulHL_toH, rest0_toH, rest0_toH]
      refine loop_ext (m := m) ?_
      ext x
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      change (loopOf _ m).1 0 (t : UnitAddCircle) = χ 0 * (loopOf _ m).1 0 (t : UnitAddCircle)
      rw [loopOf_coe, loopOf_coe, Fin.val_zero, iteratedDeriv_zero, iteratedDeriv_zero])
  exact congrFun this u

/-- Multiplication by a function equal to `1` at `s = 0` does not change the restriction. -/
lemma rest0_mulHL (m : ℕ) {χ : ℝ → ℝ} (hχ : Mult (k + m) χ) (h1 : χ 0 = 1)
    (u : H (k + m) (hdm m)) :
    rest0 k δ h0 hmono hk m (mulHL χ hχ u) = rest0 k δ h0 hmono hk m u := by
  rw [rest0_mulHL_smul, h1, one_smul]

end Sc

/-! ## 3. The average -/

/-- **The average** `g ↦ ∮ g(t) dt`, an sc-operator `C(S¹) → ℝ`. -/
def loopAvg : ScOperator loopSc (ScBanach.const ℝ) where
  lvl m := (loopInt 1).comp ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (m + 1) => C(UnitAddCircle, ℝ)) 0).comp (loopLvl m).subtypeL)
  incl_comm _ _ := rfl

lemma loopAvg_apply (m : ℕ) (g : loopLvl m) :
    loopAvg m g = ∫ t in (0 : ℝ)..1, g.1 0 (t : UnitAddCircle) := rfl

/-- The average of the restriction is the circle average at `s = 0`. -/
theorem loopAvg_rest0 {k : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hk : 2 ≤ k} (m : ℕ)
    (u : H (k + m) (δ_nonneg δ h0 hmono m)) :
    loopAvg m (rest0 k δ h0 hmono hk m u) = trH (by omega : 1 ≤ k + m) 0 u := by
  have := Continuous.ext_on (dense_test (k + m) (δ_nonneg δ h0 hmono m))
    ((loopAvg m).comp (rest0 k δ h0 hmono hk m)).continuous
    (trH (by omega : 1 ≤ k + m) 0 : H (k + m) (δ_nonneg δ h0 hmono m) →L[ℝ] ℝ).continuous (by
      rintro _ ⟨φ, hφ, rfl⟩
      change loopAvg m (rest0 k δ h0 hmono hk m (toH _ _ hφ)) = trH _ 0 (toH _ _ hφ)
      rw [rest0_toH, trH_toH, loopAvg_apply, intervalIntegral.integral_of_le zero_le_one]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [loopOf_coe, Fin.val_zero, iteratedDeriv_zero])
  exact congrFun this u

end SFT
