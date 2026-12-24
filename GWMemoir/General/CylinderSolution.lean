import GWMemoir.General.CylinderClasses

/-!
# The equation `½ (∂_s h + J ∂_t h) = g` on the cylinder

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.15 (p. 109):
for a constant complex structure `J` and weights in `(0, 2π)` the operator `∂_s + J ∂_t` is an
isomorphism of the functions with antipodal asymptotic constants onto `H^{k,δ}`.  Here the
solution is normalized by the limit `0` for `s → ∞` instead of the antipodal constants, so its limit
for `s → -∞` is `-2c`; this is the form in which the local solutions are patched on a nodal
surface, where the end `s → ∞` is the nodal point.

* `AsymClass k δ c h`: `h + 2β(s) c` is of class `H^{k,δ}(ℝ × S¹)`, `β` the cut-off (2.1) with
  `β = 1` for `s ≤ -1` and `β = 0` for `s ≥ 1`.
* **`exists_solution`**, **`solution_unique`**: existence in the class `(k + 1, δ)` for a right-hand
  side of class `(k, δ)`, `k ≥ 2`, `0 < δ < 2π`, and uniqueness in all these classes together.
* `solutionMap`, `solutionVal`: the solution as a bounded linear operator on `H^{2,δ}`;
  **`solution_spec`**: its equation, class and regularity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real NNReal
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (stdCutoff isCutoff_stdCutoff IsCutoff)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ} {δ : ℝ}

/-- The matrix of a linear map. -/
def matOf (J : E →L[ℝ] E) (i j : Fin (finrank ℝ E)) : ℝ := p1wiCo E i (J (finBasis ℝ E j))

lemma coord_apply_eq (J : E →L[ℝ] E) (i : Fin (finrank ℝ E)) (v : E) :
    p1wiCo E i (J v) = ∑ j, matOf J i j * p1wiCo E j v := by
  conv_lhs => rw [← p1wiCo_sum v]
  simp only [map_sum, map_smul, smul_eq_mul, matOf]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma isCxMat_matOf {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) : IsCxMat (matOf J) := fun i j => by
  have h := coord_apply_eq J i (J (finBasis ℝ E j))
  rw [hJ] at h
  have h' : ∑ l, matOf J i l * matOf J l j = p1wiCo E i (-(finBasis ℝ E j)) := h.symm
  rw [h', map_neg]
  have : p1wiCo E i (finBasis ℝ E j) = if i = j then 1 else 0 := by
    change (finBasis ℝ E).repr (finBasis ℝ E j) i = _
    rw [Basis.repr_self, Finsupp.single_apply]; simp only [eq_comm]
  rw [this]; split_ifs <;> simp

lemma coord_ext {v w : E} (h : ∀ i, p1wiCo E i v = p1wiCo E i w) : v = w := by
  rw [← p1wiCo_sum v, ← p1wiCo_sum w]; simp only [h]

/-- `h` is of class `H^{k,δ}` up to the asymptotic constants `0` at `∞` and `-2c` at `-∞`. -/
def AsymClass (k : ℕ) (δ : ℝ) (c : E) (h : ℝ × ℝ → E) : Prop :=
  CylClass k δ fun p => h p + (2 * stdCutoff p.1) • c

lemma contDiff_cut : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * stdCutoff p.1 :=
  contDiff_const.mul (isCutoff_stdCutoff.smooth.comp contDiff_fst)

namespace AsymClass

variable {c : E} {h : ℝ × ℝ → E}

lemma mono {k' : ℕ} {δ' : ℝ} (hh : AsymClass k δ c h) (hk : k' ≤ k) (hδ' : 0 ≤ δ') (hd : δ' ≤ δ) :
    AsymClass k' δ' c h := CylClass.mono hh hk hδ' hd

lemma eq (h : ℝ × ℝ → E) (c : E) :
    h = fun p => (h p + (2 * stdCutoff p.1) • c) - (2 * stdCutoff p.1) • c := by
  funext p; simp

lemma continuous (hh : AsymClass k δ c h) : Continuous h := by
  rw [eq h c]
  exact hh.cont.sub (contDiff_cut.continuous.smul continuous_const)

lemma per (hh : AsymClass k δ c h) (s t : ℝ) : h (s, t + 1) = h (s, t) := by
  simpa using CylClass.per hh s t

lemma contDiff_one (hk : 3 ≤ k) (hh : AsymClass k δ c h) : ContDiff ℝ 1 h := by
  rw [eq h c]
  exact (CylClass.contDiff_one hk hh).sub ((contDiff_cut.of_le (by simp)).smul contDiff_const)

/-- `h` is of the local class. -/
lemma loc (hh : AsymClass k δ c h) (z : ℝ × ℝ) : SobInvAt saGL k h z := by
  rw [eq h c]
  have h1 : SobInvAt saGL k (fun p : ℝ × ℝ => -((2 * stdCutoff p.1) • c)) z :=
    p1wi_smooth (Eventually.of_forall fun p => (contDiff_cut.smul contDiff_const).neg.contDiffAt)
  exact ((CylClass.loc hh z).add h1).congr (Eventually.of_forall fun p => by simp [sub_eq_add_neg])

/-- `h` is of class `(k, δ)` at the end `s → ∞`. -/
lemma end_ (hh : AsymClass k δ c h) : P1WiEnd k δ h :=
  (CylClass.end_ hh).congr (s₁ := 1) fun p hp => by
    rw [isCutoff_stdCutoff.zero_of_ge hp]; simp

lemma fderiv_eq (hk : 3 ≤ k) (hh : AsymClass k δ c h) (p v : ℝ × ℝ) :
    fderiv ℝ (fun p => h p + (2 * stdCutoff p.1) • c) p v =
      fderiv ℝ h p v + (2 * deriv stdCutoff p.1 * v.1) • c := by
  have h1 := ((hh.contDiff_one hk).differentiable (by simp) p).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => 2 * stdCutoff p.1)
      ((2 : ℝ) • (deriv stdCutoff p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    have := ((isCutoff_stdCutoff.smooth.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)
    exact this.const_mul 2
  have h3 := (h1.add (h2.smul_const c)).fderiv
  have h4 : fderiv ℝ (fun p => h p + (2 * stdCutoff p.1) • c) p = _ := h3
  rw [h4]; simp [mul_assoc]

end AsymClass

/-- `½ (∂_s h + J ∂_t h)`. -/
def dbarC (J : E →L[ℝ] E) (h : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  (1 / 2 : ℝ) • (fderiv ℝ h p (1, 0) + J (fderiv ℝ h p (0, 1)))

/-- The pair `(c, r)` of the functions `h` and the operator of Proposition 4.15. -/
lemma dbarCL_ae (hk : 2 ≤ k) (J : E →L[ℝ] E) {hδ : 0 ≤ δ} {c : E} {h : ℝ × ℝ → E}
    (hh : AsymClass (k + 1) δ c h) (x : HcSp (k + 1) hδ (finrank ℝ E))
    (hc : ∀ i, x.1 i = p1wiCo E i c)
    (hx : ∀ i, (H.val (x.2 i) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => p1wiCo E i (h p + (2 * stdCutoff p.1) • c)) (i : Fin (finrank ℝ E)) :
    (H.val (dbarCL k hδ (matOf J) isCutoff_stdCutoff x i) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => p1wiCo E i ((2 : ℝ) • dbarC J h p) := by
  have hd := fun j => CylClass.fderiv_aux hk (CylClass.clm hh (p1wiCo E j)) hδ (x.2 j) (hx j)
  have h1 : ∀ᵐ p ∂cyl, ∀ j, (H.val (dsH k hδ (x.2 j)) : ℝ × ℝ → ℝ) p =
      p1wiCo E j (fderiv ℝ h p (1, 0) + (2 * deriv stdCutoff p.1) • c) := by
    refine ae_all_iff.2 fun j => ?_
    filter_upwards [(hd j).1] with p hp
    rw [hp, ← CylClass.fderiv_clm (by omega) hh, AsymClass.fderiv_eq (by omega) hh]; simp
  have h2 : ∀ᵐ p ∂cyl, ∀ j, (H.val (dtH k hδ (x.2 j)) : ℝ × ℝ → ℝ) p =
      p1wiCo E j (fderiv ℝ h p (0, 1)) := by
    refine ae_all_iff.2 fun j => ?_
    filter_upwards [(hd j).2] with p hp
    rw [hp, ← CylClass.fderiv_clm (by omega) hh, AsymClass.fderiv_eq (by omega) hh]; simp
  rw [dbarCL_apply, crOpW, sub_eq_add_neg, ← neg_smul]
  have e1 := val_add_ae (dsH k hδ (x.2 i) + ∑ l, matOf J i l • dtH k hδ (x.2 l))
    (-(2 * x.1 i) • toH k hδ (isTest_dcut isCutoff_stdCutoff))
  have e2 := val_add_ae (dsH k hδ (x.2 i)) (∑ l, matOf J i l • dtH k hδ (x.2 l))
  have e3 := saG_val_sum hδ Finset.univ (fun l => matOf J i l) (fun l => dtH k hδ (x.2 l))
    (fun l => ae_eq_refl _)
  have e5 := val_smul_ae (-(2 * x.1 i)) (toH k hδ (isTest_dcut isCutoff_stdCutoff))
  have e6 := val_toH (m := k) (hδ := hδ) (isTest_dcut isCutoff_stdCutoff)
  filter_upwards [h1, h2, e1, e2, e3, e5, e6] with p h1 h2 e1 e2 e3 e5 e6
  rw [e1, e2, e3, e5, e6, h1]
  simp only [h2]
  rw [← coord_apply_eq, hc]
  simp only [dbarC, map_smul, map_add, smul_eq_mul]
  ring

/-! ## Solutions -/

/-- The function `h = r - 2β(s) c` of a pair `(c, r)`. -/
def ofPair {hδ : 0 ≤ δ} (x : HcSp 3 hδ (finrank ℝ E)) (p : ℝ × ℝ) : E :=
  ∑ i, (gwIsoQ_repH (inclH hδ hδ (show 2 ≤ 3 by norm_num) le_rfl (x.2 i)) p -
    2 * stdCutoff p.1 * x.1 i) • finBasis ℝ E i

lemma coord_sum (a : Fin (finrank ℝ E) → ℝ) (i : Fin (finrank ℝ E)) :
    p1wiCo E i (∑ j, a j • finBasis ℝ E j) = a i := by
  change (finBasis ℝ E).repr (∑ j, a j • finBasis ℝ E j) i = _
  rw [Basis.repr_sum_self]

lemma coord_ofPair {hδ : 0 ≤ δ} (x : HcSp 3 hδ (finrank ℝ E)) (p : ℝ × ℝ)
    (i : Fin (finrank ℝ E)) : p1wiCo E i (ofPair x p) =
      gwIsoQ_repH (inclH hδ hδ (show 2 ≤ 3 by norm_num) le_rfl (x.2 i)) p -
        2 * stdCutoff p.1 * x.1 i := coord_sum _ i

lemma ofPair_spec {hδ : 0 ≤ δ} (x : HcSp 3 hδ (finrank ℝ E)) :
    (∀ i, x.1 i = p1wiCo E i (∑ j, x.1 j • finBasis ℝ E j)) ∧
    (∀ i, (H.val (x.2 i) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => p1wiCo E i
      (ofPair x p + (2 * stdCutoff p.1) • ∑ j, x.1 j • finBasis ℝ E j)) ∧
    AsymClass 3 δ (∑ j, x.1 j • finBasis ℝ E j) (ofPair x) := by
  have e : ∀ i p, p1wiCo E i (ofPair x p + (2 * stdCutoff p.1) • ∑ j, x.1 j • finBasis ℝ E j) =
      gwIsoQ_repH (inclH hδ hδ (show 2 ≤ 3 by norm_num) le_rfl (x.2 i)) p := fun i p => by
    rw [map_add, coord_ofPair, map_smul, coord_sum, smul_eq_mul]; ring
  have h2 : ∀ i, (H.val (x.2 i) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      gwIsoQ_repH (inclH hδ hδ (show 2 ≤ 3 by norm_num) le_rfl (x.2 i)) := fun i => by
    have h := gwIsoQ_repH_ae (inclH hδ hδ (show 2 ≤ 3 by norm_num) le_rfl (x.2 i))
    have e : H.val (inclH hδ hδ (show 2 ≤ 3 by norm_num) le_rfl (x.2 i)) = H.val (x.2 i) :=
      valCLM_inclH hδ hδ (show 2 ≤ 3 by norm_num) le_rfl (x.2 i)
    rwa [e] at h
  refine ⟨fun i => (coord_sum _ i).symm, fun i => by simp only [e]; exact h2 i, ?_⟩
  refine CylClass.of_coord ?_ (fun s t => ?_) hδ fun i => ?_
  · refine Continuous.add ?_ (contDiff_cut.continuous.smul continuous_const)
    exact continuous_finsetSum _ fun i _ => ((gwIsoQ_repH_continuous _).sub
      (contDiff_cut.continuous.mul continuous_const)).smul continuous_const
  · refine coord_ext fun i => ?_
    simp only [e, gwIsoQ_repH_per]
  · simp only [e]
    exact ⟨hδ, x.2 i, h2 i⟩

lemma dbarC_continuous (hk : 3 ≤ k) (J : E →L[ℝ] E) {c : E} {h : ℝ × ℝ → E}
    (hh : AsymClass k δ c h) : Continuous (dbarC J h) := by
  have h1 := (hh.contDiff_one hk).continuous_fderiv one_ne_zero
  unfold dbarC
  exact ((h1.clm_apply continuous_const).add
    (J.continuous.comp (h1.clm_apply continuous_const))).const_smul _

lemma dbarC_per (J : E →L[ℝ] E) {c : E} {h : ℝ × ℝ → E}
    (hh : AsymClass k δ c h) (s t : ℝ) : dbarC J h (s, t + 1) = dbarC J h (s, t) := by
  have e : (fun q : ℝ × ℝ => h (q + (0, 1))) = h := funext fun q => by
    change h (q.1 + 0, q.2 + 1) = h q
    rw [add_zero]; exact hh.per q.1 q.2
  have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := h) (x := (s, t)) (0, 1)
  rw [e] at h1
  simp only [dbarC, h1, Prod.mk_add_mk, add_zero]

/-- **Uniqueness**, for all classes together: two functions with the same `½ (∂_s + J ∂_t)`, both of
class `H^{3,δ}` up to constants which vanish at `s → ∞`, agree. -/
theorem solution_unique {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) (h0 : 0 < δ) (h1 : δ < 2 * π)
    {c c' : E} {h h' : ℝ × ℝ → E} (hh : AsymClass 3 δ c h) (hh' : AsymClass 3 δ c' h')
    (he : ∀ p, dbarC J h p = dbarC J h' p) : h = h' ∧ c = c' := by
  choose hδ a ha using fun i => CylClass.cls hh (p1wiCo E i)
  choose hδ' a' ha' using fun i => CylClass.cls hh' (p1wiCo E i)
  set x : HcSp 3 h0.le (finrank ℝ E) := (fun i => p1wiCo E i c, a)
  set x' : HcSp 3 h0.le (finrank ℝ E) := (fun i => p1wiCo E i c', a')
  have k1 := dbarCL_ae (k := 2) le_rfl J hh x (fun _ => rfl) ha
  have k2 := dbarCL_ae (k := 2) le_rfl J hh' x' (fun _ => rfl) ha'
  have hxx : x = x' := by
    refine (cyl_dbar_iso_C (hδ := h0.le) (isCxMat_matOf hJ) isCutoff_stdCutoff h0 h1 2).1.1 ?_
    funext i
    refine H_ext_ae ((k1 i).trans ?_)
    simp only [he]; exact (k2 i).symm
  have hcc : c = c' := coord_ext fun i => congrFun (congrArg Prod.fst hxx) i
  refine ⟨?_, hcc⟩
  have haa : a = a' := congrArg Prod.snd hxx
  have key : (fun p => h p + (2 * stdCutoff p.1) • c) =
      fun p => h' p + (2 * stdCutoff p.1) • c' := by
    funext p
    refine coord_ext fun i => ?_
    refine congrFun (gwIsoQ_rep_unique ((p1wiCo E i).continuous.comp hh.cont)
      ((p1wiCo E i).continuous.comp hh'.cont) (fun s t => congrArg (p1wiCo E i) (CylClass.per hh s t))
      (fun s t => congrArg (p1wiCo E i) (CylClass.per hh' s t)) ?_) p
    exact (ha i).symm.trans (by rw [haa]; exact ha' i)
  funext p
  have := congrFun key p
  simpa [hcc] using this

section Map

variable (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v) (h0 : 0 < δ) (h1 : δ < 2 * π)

/-- The solution operator on `H^{2,δ}`, with values the pairs `(c, r)`. -/
def solutionMap : (Fin (finrank ℝ E) → H 2 h0.le) →L[ℝ] HcSp 3 h0.le (finrank ℝ E) :=
  (2 : ℝ) • ((cylDbarEquiv (hδ := h0.le) (isCxMat_matOf hJ) isCutoff_stdCutoff h0 h1 2).symm :
    (Fin (finrank ℝ E) → H 2 h0.le) →L[ℝ] HcSp 3 h0.le (finrank ℝ E))

/-- The value of `h = r - 2β(s) c` at `p`, a bounded linear map. -/
def pairVal (hδ : 0 ≤ δ) (p : ℝ × ℝ) : HcSp 3 hδ (finrank ℝ E) →L[ℝ] E :=
  ∑ i, ContinuousLinearMap.smulRight
    ((gwIsoQ_repCLM hδ p).comp ((inclH hδ hδ (show 2 ≤ 3 by norm_num) le_rfl).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (finrank ℝ E) => H 3 hδ) i).comp
        (ContinuousLinearMap.snd ℝ (Fin (finrank ℝ E) → ℝ) (Fin (finrank ℝ E) → H 3 hδ)))) -
    (2 * stdCutoff p.1) • ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (finrank ℝ E) => ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin (finrank ℝ E) → ℝ) (Fin (finrank ℝ E) → H 3 hδ))))
    (finBasis ℝ E i)

lemma pairVal_apply (hδ : 0 ≤ δ) (p : ℝ × ℝ) (x : HcSp 3 hδ (finrank ℝ E)) :
    pairVal hδ p x = ofPair x p := by
  simp only [pairVal, sum_apply]
  rfl

/-- **The solution** `h` of `½ (∂_s h + J ∂_t h) = g`, `g ∈ H^{2,δ}`. -/
def solution (g : Fin (finrank ℝ E) → H 2 h0.le) : ℝ × ℝ → E := ofPair (solutionMap J hJ h0 h1 g)

/-- The values of the solution are bounded linear functionals of `g`. -/
lemma solution_eq_clm (g : Fin (finrank ℝ E) → H 2 h0.le) (p : ℝ × ℝ) :
    solution J hJ h0 h1 g p = ((pairVal h0.le p).comp (solutionMap J hJ h0 h1)) g :=
  (pairVal_apply _ _ _).symm

/-- The equation and the class of the solution. -/
theorem solution_spec {g : Fin (finrank ℝ E) → H 2 h0.le} {G : ℝ × ℝ → E} (hG : Continuous G)
    (hGp : ∀ s t, G (s, t + 1) = G (s, t))
    (hg : ∀ i, (H.val (g i) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => p1wiCo E i (G p)) :
    (∃ c, AsymClass 3 δ c (solution J hJ h0 h1 g)) ∧
      ∀ p, dbarC J (solution J hJ h0 h1 g) p = G p := by
  set x := solutionMap J hJ h0 h1 g with hx
  obtain ⟨e1, e2, e3⟩ := ofPair_spec x
  refine ⟨⟨_, e3⟩, ?_⟩
  have k1 := dbarCL_ae (k := 2) le_rfl J e3 x e1 e2
  have k2 : dbarCL 2 h0.le (matOf J) isCutoff_stdCutoff x = (2 : ℝ) • g := by
    simp only [hx, solutionMap]
    rw [smul_apply, map_smul]
    congr 1
    exact (cylDbarEquiv (hδ := h0.le) (isCxMat_matOf hJ) isCutoff_stdCutoff h0 h1 2).apply_symm_apply g
  intro p
  refine coord_ext fun i => ?_
  have k3 := gwIsoQ_rep_unique (g₁ := fun p => p1wiCo E i ((2 : ℝ) • dbarC J (ofPair x) p))
    (g₂ := fun p => 2 * p1wiCo E i (G p))
    ((p1wiCo E i).continuous.comp ((dbarC_continuous le_rfl J e3).const_smul _))
    (continuous_const.mul ((p1wiCo E i).continuous.comp hG))
    (fun s t => by simp only [dbarC_per J e3]) (fun s t => by simp only [hGp]) ?_
  · have k4 := congrFun k3 p
    simp only [map_smul, smul_eq_mul] at k4
    exact mul_left_cancel₀ two_ne_zero k4
  · refine (k1 i).symm.trans ?_
    rw [k2]
    filter_upwards [val_smul_ae (2 : ℝ) (g i), hg i] with q h2 h3
    exact h2.trans (congrArg (2 * ·) h3)

end Map

/-- **Existence**: for `g` of class `(k, δ)`, `k ≥ 2`, the equation has a solution of class
`(k + 1, δ)`, up to constants which vanish at `s → ∞`. -/
theorem exists_solution {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) (h0 : 0 < δ) (h1 : δ < 2 * π)
    (hk : 2 ≤ k) {G : ℝ × ℝ → E} (hG : CylClass k δ G) :
    ∃ c h, AsymClass (k + 1) δ c h ∧ ∀ p, dbarC J h p = G p := by
  choose hδ g hg using fun i => hG.cls (p1wiCo E i)
  obtain ⟨x, hx⟩ := (cyl_dbar_iso_C (hδ := h0.le) (isCxMat_matOf hJ) isCutoff_stdCutoff h0 h1 k).1.2
    ((2 : ℝ) • g)
  -- the pair of level `3`
  set y : HcSp 3 h0.le (finrank ℝ E) := (x.1, fun i =>
    inclH h0.le h0.le (show 3 ≤ k + 1 by omega) le_rfl (x.2 i)) with hy
  obtain ⟨e1, e2, e3⟩ := ofPair_spec y
  have e2' : ∀ i, (H.val (x.2 i) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => p1wiCo E i
      (ofPair y p + (2 * stdCutoff p.1) • ∑ j, y.1 j • finBasis ℝ E j) := fun i => by
    have h := e2 i
    have e : H.val (y.2 i) = H.val (x.2 i) :=
      valCLM_inclH h0.le h0.le (show 3 ≤ k + 1 by omega) le_rfl (x.2 i)
    rwa [e] at h
  have e4 : AsymClass (k + 1) δ (∑ j, y.1 j • finBasis ℝ E j) (ofPair y) :=
    CylClass.of_coord e3.cont (CylClass.per e3) h0.le fun i => ⟨h0.le, x.2 i, e2' i⟩
  refine ⟨_, _, e4, fun p => coord_ext fun i => ?_⟩
  have k1 := dbarCL_ae hk J e4 x e1 e2'
  have k3 := gwIsoQ_rep_unique (g₁ := fun p => p1wiCo E i ((2 : ℝ) • dbarC J (ofPair y) p))
    (g₂ := fun p => 2 * p1wiCo E i (G p))
    ((p1wiCo E i).continuous.comp ((dbarC_continuous le_rfl J e3).const_smul _))
    (continuous_const.mul ((p1wiCo E i).continuous.comp hG.cont))
    (fun s t => by simp only [dbarC_per J e3]) (fun s t => by simp only [hG.per]) ?_
  · have k4 := congrFun k3 p
    simp only [map_smul, smul_eq_mul] at k4
    exact mul_left_cancel₀ two_ne_zero k4
  · refine (k1 i).symm.trans ?_
    rw [hx]
    filter_upwards [val_smul_ae (2 : ℝ) (g i), hg i] with q h2 h3
    exact h2.trans (congrArg (2 * ·) h3)

/-- **Regularity of the solution**: if `g` is of class `(k, δ')`, `k ≥ 2`, `δ ≤ δ' < 2π`, the
solution is of class `(k + 1, δ')`. -/
theorem solution_regular {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) (h0 : 0 < δ) (h1 : δ < 2 * π)
    {g : Fin (finrank ℝ E) → H 2 h0.le} {G : ℝ × ℝ → E}
    (hg : ∀ i, (H.val (g i) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => p1wiCo E i (G p)) {δ' : ℝ}
    (hk : 2 ≤ k) (hδ : δ ≤ δ') (h1' : δ' < 2 * π) (hG : CylClass k δ' G) :
    ∃ c, AsymClass (k + 1) δ' c (solution J hJ h0 h1 g) := by
  obtain ⟨c, h, hh, he⟩ := exists_solution hJ (h0.trans_le hδ) h1' hk hG
  obtain ⟨⟨c', hc'⟩, he'⟩ := solution_spec J hJ h0 h1 hG.cont hG.per hg
  have := (solution_unique hJ h0 h1 (hh.mono (by omega) h0.le hδ) hc'
    fun p => (he p).trans (he' p).symm).1
  exact ⟨c, this ▸ hh⟩

end GWMemoir.General
