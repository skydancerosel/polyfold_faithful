import SFT.Filler.NeckLocalPar

/-!
# The filled operators near a node or a broken orbit, with the constants

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11, Theorem 11.3, §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4–§4.5.

The filled section depends on the parameters `v ∈ P`; at a periodic orbit these are the gluing parameter `r` and the constants `(c, c', m, ϑ)`, at a node they contain the value at the node.  So the
linearization is an operator on `C ⊕ E`, where `C` is a space of finite dimension, as `SFT.EndSystem.EndBundle.EndFields.crFull` on a surface.

* `LocalPar.addConst`: a uniform local parametrix of `T_p` gives one of `(z, h) ↦ T_p h + L_p z`, for the operators `(z, h) ↦ (0, c h)` and `c'`; `LocalPar.constPart`: the part `(z, h) ↦ (z, 0)`.
* `valSec`: the values `v ↦ 𝐟(v, 0)` of the filled section, `fill_eq_valSec`; `isScSmooth_valSec`, **`contDiffOn_valSec`**: they are `C^∞` in `v` on every level, `a(v) = 0` included.
* **`constOp`**: the derivative `z ↦ ∂_z 𝐟(v, 0)`, an sc-operator on `P`; `hasFDerivAt_valSec`, `bddNear_constOp`.
* **`fullFill`**: `(z, h) ↦ 𝓛_v h + ∂_{R z} 𝐟(v, 0)`, for a linear map `R : C → P`; **`exists_localPar_fullFill`**: its uniform local parametrix.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.General SFT.Fredholm SFT.Orbit
open GWMemoir.Neck (IsCutoff fstSc sndSc)

noncomputable section

namespace SFT.Filler

/-! ## 1. A summand of finite dimension -/

section Summand

variable {P : Type*} [TopologicalSpace P] {E F : ScBanach} {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] {p₀ : P} {m : ℕ}

/-- `(z, h) ↦ T h + L z`. -/
def addC (T : ScOperator E F) (L : ScOperator (ScBanach.const C) F) : ScOperator ((ScBanach.const C).prod E) F := T.comp (sndSc _ _) + L.comp (fstSc _ _)

lemma addC_apply (T : ScOperator E F) (L : ScOperator (ScBanach.const C) F) (m : ℕ) (z : C) (h : E m) : addC T L m (z, h) = T m h + L m z := rfl

/-- **A uniform local parametrix with a summand of finite dimension in the domain.** -/
def _root_.SFT.Fredholm.LocalPar.addConst {T : P → ScOperator E F} {c : P → E m →L[ℝ] E m} {c' : P → F m →L[ℝ] F m} (H : LocalPar T p₀ m c c')
    (L : P → ScOperator (ScBanach.const C) F) (hL : BddNear (fun p => (L p (m + 1) : C →L[ℝ] F (m + 1))) p₀) :
    LocalPar (fun p => addC (T p) (L p)) p₀ m (fun p => ((0 : C × E m →L[ℝ] C).prod ((c p).comp (ContinuousLinearMap.snd ℝ C (E m))) : C × E m →L[ℝ] C × E m)) c' where
  N p := ((0 : F m →L[ℝ] C).prod (H.N p) : F m →L[ℝ] C × E m)
  N' p := ((0 : F (m + 1) →L[ℝ] C).prod (H.N' p) : F (m + 1) →L[ℝ] C × E (m + 1))
  K p := ((0 : C × E m →L[ℝ] C).prod ((H.K p).comp (ContinuousLinearMap.snd ℝ C (E m)) + ((H.N' p).comp (L p (m + 1) : C →L[ℝ] F (m + 1))).comp (ContinuousLinearMap.fst ℝ C (E m))) :
    C × E m →L[ℝ] C × E (m + 1))
  R := H.R
  SL p := ((0 : C × E m →L[ℝ] C).prod ((H.SL p).comp (ContinuousLinearMap.snd ℝ C (E m))) : C × E m →L[ℝ] C × E m)
  SR := H.SR
  bdd_N := by
    obtain ⟨B, hB⟩ := H.bdd_N
    refine ⟨B, hB.mono fun p hp => ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hp) fun y => ?_
    change ‖((0 : C), H.N p y)‖ ≤ _
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact ((H.N p).le_opNorm y).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  bdd_N' := by
    obtain ⟨B, hB⟩ := H.bdd_N'
    refine ⟨B, hB.mono fun p hp => ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hp) fun y => ?_
    change ‖((0 : C), H.N' p y)‖ ≤ _
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact ((H.N' p).le_opNorm y).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  bdd_K := by
    obtain ⟨B, hB⟩ := H.bdd_K
    obtain ⟨B', hB'⟩ := H.bdd_N'
    obtain ⟨B'', hB''⟩ := hL
    refine ⟨B + B' * B'', ?_⟩
    filter_upwards [hB, hB', hB''] with p h1 h2 h3
    have b1 := (norm_nonneg _).trans h1
    have b2 := (norm_nonneg _).trans h2
    have b3 := (norm_nonneg _).trans h3
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    change ‖((0 : C), H.K p y.2 + H.N' p (L p (m + 1) y.1))‖ ≤ _
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((H.K p).le_opNorm _).trans (mul_le_mul h1 (norm_snd_le y) (norm_nonneg _) b1)
    · refine ((H.N' p).le_opNorm _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul h2 ?_ (norm_nonneg _) b2
      exact ((L p (m + 1) : C →L[ℝ] F (m + 1)).le_opNorm _).trans (mul_le_mul h3 (norm_fst_le y) (norm_nonneg _) b3)
  bdd_R := H.bdd_R
  small_SL := by
    refine squeeze_zero (fun p => norm_nonneg _) (fun p => ?_) H.small_SL
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
    change ‖((0 : C), H.SL p y.2)‖ ≤ _
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact ((H.SL p).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_snd_le y) (norm_nonneg _))
  small_SR := H.small_SR
  SL_self := by rw [H.SL_self]; rfl
  SR_self := H.SR_self
  incl_N := H.incl_N.mono fun p hp y => congrArg (Prod.mk (0 : C)) (hp y)
  left := by
    filter_upwards [H.left, H.incl_N] with p hp hp' x
    obtain ⟨z, h⟩ := x
    have e1 : H.N p (T p m h + L p m z) = c p h + H.SL p h + E.incl m (H.K p h + H.N' p (L p (m + 1) z)) := by
      rw [map_add, map_add, hp, hp', ← add_assoc]
      exact congrArg (_ + H.N p ·) ((L p).incl_comm m z).symm
    refine (congrArg (Prod.mk (0 : C)) e1).trans (Prod.ext ?_ rfl)
    change (0 : C) = 0 + 0 + 0
    simp
  right := by
    filter_upwards [H.right] with p hp y
    refine Eq.trans ?_ (hp y)
    change T p m (H.N p y) + L p m (0 : C) = _
    exact (congrArg (_ + ·) (map_zero _)).trans (add_zero _)

/-- **The remaining part** `(z, h) ↦ (z, 0)` of the identity: its values are in every level, so `N = 0`, for every family of operators. -/
def _root_.SFT.Fredholm.LocalPar.constPart (T : P → ScOperator ((ScBanach.const C).prod E) F) (p₀ : P) (m : ℕ) :
    LocalPar T p₀ m (fun _ => ((ContinuousLinearMap.fst ℝ C (E m)).prod 0 : C × E m →L[ℝ] C × E m)) (fun _ => 0) where
  N _ := 0
  N' _ := 0
  K _ := (-(ContinuousLinearMap.fst ℝ C (E m)).prod 0 : C × E m →L[ℝ] C × E (m + 1))
  R _ := 0
  SL _ := 0
  SR _ := 0
  bdd_N := BddNear.const _
  bdd_N' := BddNear.const _
  bdd_K := BddNear.const _
  bdd_R := BddNear.const _
  small_SL := by simp
  small_SR := by simp
  SL_self := rfl
  SR_self := rfl
  incl_N := Eventually.of_forall fun _ y => map_zero (((ScBanach.const C).prod E).incl m)
  left := Eventually.of_forall fun p x => by
    obtain ⟨z, h⟩ := x
    refine Prod.ext ?_ ?_
    · change (0 : C) = z + 0 + -z
      simp
    · change (0 : E m) = 0 + 0 + E.incl m (-0)
      simp
  right := Eventually.of_forall fun p y => by simp

end Summand

/-! ## 2. The derivative in the parameters -/

section Values

variable {ι : Type} [Fintype ι] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : Type} [Fintype κ] [DecidableEq κ]
  (N : NeckData P (Option ι) κ) (Dx Dy : CRData P ι) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0) (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m))

/-- **The values `𝐟(v, 0)`** of the filled section at `h₀`. -/
def valSec (v : P) : (pairSc ℓ δ h0.le hmono (Option ι)) 0 :=
  N.crSec Dx Dy hℓ δ h0 hmono hβ (v, N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ v 0 h₀) + N.fillOp hℓ δ h0.le hmono hβ v 0 h₀

lemma fill_eq_valSec (hF : ∀ p ∈ N.D ∩ N.C, N.a p ≠ 0 → N.IsoAt hℓ δ h0.le hmono hβ p) (v : P) :
    (N.spliceFiller hℓ δ h0 hmono hβ hF).fill (N.crSec Dx Dy hℓ δ h0 hmono hβ) h₀ (v, 0) = valSec N Dx Dy hℓ δ h0 hmono hβ h₀ v := by
  change N.crSec Dx Dy hℓ δ h0 hmono hβ (v, N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ v 0 (h₀ + 0)) + N.fillOp hℓ δ h0.le hmono hβ v 0 (h₀ + 0) = _
  rw [add_zero]; rfl

lemma isScDomain_D : IsScDomain (ScBanach.const P) N.D := atlasSec_isScDomain (E := ScBanach.const P) N.isOpen_D

include hh in
/-- `v ↦ 𝐟(v, 0)` is sc-smooth on `D`. -/
theorem isScSmooth_valSec : IsScSmooth (E := ScBanach.const P) (F := pairSc ℓ δ h0.le hmono (Option ι)) N.D (valSec N Dx Dy hℓ δ h0 hmono hβ h₀) := by
  have hd := isScDomain_D N
  have f1 : IsScSmooth (E := ScBanach.const P) (F := ScBanach.const P) N.D fun v => v := IsScSmooth.of_contDiffOn_finiteDimensional hd contDiffOn_id
  have f0 : IsScSmooth (E := ScBanach.const P) (F := pairSc (ℓ + 1) δ h0.le hmono (Option ι)) N.D fun _ => h₀ := isScSmooth_constant hd hh
  have f2 := isScSmooth_family_comp (E := ScBanach.const P) hd N.isOpen_D (T := N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ) (fun n => N.isScFam_projOp _ hβ h0 n) f1 f0 fun x hx => hx
  have f3 : IsScSmooth (E := ScBanach.const P) (F := ScBanach.const ℂ) N.D N.a := IsScSmooth.of_contDiffOn_finiteDimensional hd N.smooth_a
  have f4 := isScSmooth_crGlue_comp (h0 := h0.le) (hmono := hmono) hℓ hβ Dx Dy hd f3 f1 f2 fun x hx => N.small _ hx
  have f5 := isScSmooth_family_comp (E := ScBanach.const P) hd N.isOpen_D (T := fun v => rhoOp ℓ δ h0.le hmono (ι := Option ι) hβ (N.a v))
    (fun n => N.isScFam_a (by norm_num) (isScFam_rhoOp ℓ δ h0.le hmono (ι := Option ι) hβ n)) f1 f4 fun x hx => hx
  have f6 := isScSmooth_family_comp (E := ScBanach.const P) hd N.isOpen_D (T := N.fillOp hℓ δ h0.le hmono hβ) (fun n => N.isScFam_fillOp hℓ hβ h0 n) f1 f0 fun x hx => hx
  exact f5.add hd f6

/-- `𝐟(v, 0)` on the level `m`. -/
def valLvl (m : ℕ) : P → (pairSc ℓ δ h0.le hmono (Option ι)) m := levelMap (E := ScBanach.const P) (F := pairSc ℓ δ h0.le hmono (Option ι)) (valSec N Dx Dy hℓ δ h0 hmono hβ h₀) m

include hh in
lemma toBase_valLvl (m : ℕ) {v : P} (hv : v ∈ N.D) : (pairSc ℓ δ h0.le hmono (Option ι)).toBase m (valLvl N Dx Dy hℓ δ h0 hmono hβ h₀ m v) = valSec N Dx Dy hℓ δ h0 hmono hβ h₀ v := by
  have h1 := (isScSmooth_valSec N Dx Dy hℓ δ h0 hmono hβ h₀ hh).isSc1.isSc0
  have h2 : (ScBanach.const P).toBase m v = v := ScBanach.const_toBase P m v
  have h3 := h1.toBase_levelMap (m := m) (x := v) (by rw [ScBanach.mem_lvlSet, h2]; exact hv)
  rwa [h2] at h3

include hh in
/-- **`v ↦ 𝐟(v, 0)` is `C^k` into every level**, `a(v) = 0` included. -/
theorem contDiffOn_valSec (m k : ℕ) : ContDiffOn ℝ k (valLvl N Dx Dy hℓ δ h0 hmono hβ h₀ m) N.D := by
  have h1 := (isScSmooth_valSec N Dx Dy hℓ δ h0 hmono hβ h₀ hh).contDiffOn_levels (isScDomain_D N) m k
  have e1 : ∀ v : P, (ScBanach.const P).toBase (m + k) v = v := fun v => ScBanach.const_toBase P _ v
  have e2 : ∀ v : P, (ScBanach.const P).inclK m k v = v := fun v => by
    have h := (ScBanach.const P).toBase_inclK m k v
    rw [ScBanach.const_toBase, ScBanach.const_toBase] at h
    exact h
  have e3 : (ScBanach.const P).lvlSet N.D (m + k) = N.D := by
    ext v
    rw [ScBanach.mem_lvlSet]
    exact iff_of_eq (congrArg (· ∈ N.D) (e1 v))
  rw [e3] at h1
  exact h1.congr fun v _ => congrArg (valLvl N Dx Dy hℓ δ h0 hmono hβ h₀ m) (e2 v).symm

include hh in
/-- The derivative of `v ↦ 𝐟(v, 0)` on the level `m`. -/
theorem hasFDerivAt_valSec (m : ℕ) {v : P} (hv : v ∈ N.D) :
    HasFDerivAt (valLvl N Dx Dy hℓ δ h0 hmono hβ h₀ m) (fderiv ℝ (valLvl N Dx Dy hℓ δ h0 hmono hβ h₀ m) v) v :=
  (((contDiffOn_valSec N Dx Dy hℓ δ h0 hmono hβ h₀ hh m 1).contDiffAt (N.isOpen_D.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt

/-- **The derivative of the filled section in the parameters**, `z ↦ ∂_z 𝐟(v, 0)`. -/
def constOp (v : N.D) : ScOperator (ScBanach.const P) (pairSc ℓ δ h0.le hmono (Option ι)) where
  lvl m := (fderiv ℝ (valLvl N Dx Dy hℓ δ h0 hmono hβ h₀ m) v : P →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m)
  incl_comm m z := by
    have g1 := ((pairSc ℓ δ h0.le hmono (Option ι)).incl m).hasFDerivAt.comp (v : P) (hasFDerivAt_valSec N Dx Dy hℓ δ h0 hmono hβ h₀ hh (m + 1) v.2)
    have g2 := hasFDerivAt_valSec N Dx Dy hℓ δ h0 hmono hβ h₀ hh m v.2
    have g3 : (pairSc ℓ δ h0.le hmono (Option ι)).incl m ∘ valLvl N Dx Dy hℓ δ h0 hmono hβ h₀ (m + 1) =ᶠ[𝓝 (v : P)] valLvl N Dx Dy hℓ δ h0 hmono hβ h₀ m := by
      filter_upwards [N.isOpen_D.mem_nhds v.2] with w hw
      refine (pairSc ℓ δ h0.le hmono (Option ι)).toBase_injective m ?_
      rw [comp_apply, ← ScScale.toBase_succ, toBase_valLvl N Dx Dy hℓ δ h0 hmono hβ h₀ hh _ hw, toBase_valLvl N Dx Dy hℓ δ h0 hmono hβ h₀ hh _ hw]
    exact congrArg (fun L : P →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m => L z) (g1.unique (g2.congr_of_eventuallyEq g3))

/-- The derivative in the parameters is bounded near every `v₀ ∈ D`, on every level; for the topology of a subset `S ⊆ D`. -/
theorem bddNear_constOp {S : Set P} (hS : S ⊆ N.D) (v₀ : S) (m : ℕ) :
    BddNear (fun v : S => (constOp N Dx Dy hℓ δ h0 hmono hβ h₀ hh ⟨v, hS v.2⟩ m : P →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m)) v₀ := by
  have h1 : ContinuousAt (fun v : S => fderiv ℝ (valLvl N Dx Dy hℓ δ h0 hmono hβ h₀ m) (v : P)) v₀ :=
    (((contDiffOn_valSec N Dx Dy hℓ δ h0 hmono hβ h₀ hh m 1).continuousOn_fderiv_of_isOpen N.isOpen_D (by simp)).continuousAt
      (N.isOpen_D.mem_nhds (hS v₀.2))).comp continuous_subtype_val.continuousAt
  exact ⟨_, (h1.norm.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le⟩

/-! ## 3. The operator with the constants -/

/-- A linear map between spaces of finite dimension as an sc-operator. -/
def finOp {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] (R : C →L[ℝ] P) : ScOperator (ScBanach.const C) (ScBanach.const P) where
  lvl _ := (R : C →L[ℝ] P)
  incl_comm _ _ := rfl

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

/-- **The linearized filled operator with the constants**: `(z, h) ↦ 𝓛_v h + ∂_{R z} 𝐟(v, 0)`.  For `R = id` it is the derivative in all variables; for the inclusion `R` of
a subspace, the derivative in the parameters in this subspace: the constants at an orbit, or the value at a node. -/
def fullFill (R : C →L[ℝ] P) (v : N.D) : ScOperator ((ScBanach.const C).prod (pairSc (ℓ + 1) δ h0.le hmono (Option ι))) (pairSc ℓ δ h0.le hmono (Option ι)) :=
  addC (linFill N Dx Dy hℓ δ h0 hmono hβ hh v) ((constOp N Dx Dy hℓ δ h0 hmono hβ h₀ hh v).comp (finOp R))

lemma fullFill_apply (R : C →L[ℝ] P) (v : N.D) (m : ℕ) (z : C) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) :
    fullFill N Dx Dy hℓ δ h0 hmono hβ h₀ hh R v m (z, h) = linFill N Dx Dy hℓ δ h0 hmono hβ hh v m h + fderiv ℝ (valLvl N Dx Dy hℓ δ h0 hmono hβ h₀ m) v (R z) := rfl

/-- **A uniform local parametrix of the operators with the constants**, from one of the operators `𝓛_v`; the point `a(v) = 0` is included. -/
theorem localPar_fullFill (R : C →L[ℝ] P) {S : Set P} (hS : S ⊆ N.D) (v₀ : S) (m : ℕ)
    {c : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} {c' : (pairSc ℓ δ h0.le hmono (Option ι)) m →L[ℝ] (pairSc ℓ δ h0.le hmono (Option ι)) m}
    (H : LocalPar (fun v : S => linFill N Dx Dy hℓ δ h0 hmono hβ hh v) v₀ m (fun _ => c) fun _ => c') :
    Nonempty (LocalPar (fun v : S => fullFill N Dx Dy hℓ δ h0 hmono hβ h₀ hh R ⟨v, hS v.2⟩) v₀ m
      (fun _ => ((0 : C × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m →L[ℝ] C).prod (c.comp (ContinuousLinearMap.snd ℝ C _)) :
        C × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m →L[ℝ] C × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m)) fun _ => c') :=
  ⟨H.addConst (fun v : S => (constOp N Dx Dy hℓ δ h0 hmono hβ h₀ hh ⟨v, hS v.2⟩).comp (finOp R))
    ((bddNear_constOp N Dx Dy hℓ δ h0 hmono hβ h₀ hh hS v₀ (m + 1)).comp (BddNear.const R))⟩

end Values

/-! ## 4. The linearization of the filled section at the centre -/

section Centre

variable {ι : Type} [Fintype ι] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : Type} [Fintype κ] [DecidableEq κ]
  (N : NeckData P (Option ι) κ) (Dx Dy : CRData P ι) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m))

/-- **For `R = id` and `v = 0` the operator is the sc-linearization of the filled section** at `(0, 0)`. -/
theorem scDeriv_fill_eq_fullFill (hF : ∀ p ∈ N.D ∩ N.C, N.a p ≠ 0 → N.IsoAt hℓ δ h0.le hmono hβ p)
    {V : Set (P × (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0)} (hC : IsPartialQuadrant (ScBanach.const P) N.C) (hV : IsOpen V)
    (h1 : (0 : P) ∈ N.C) (h2 : (0 : P) ∈ N.D) (h3 : ((0 : P), h₀) ∈ V) (h4 : N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ 0 0 h₀ = h₀) (ha : N.a 0 = 0)
    (x : ((ScBanach.const P).prod (pairSc (ℓ + 1) δ h0.le hmono (Option ι))) 0) :
    scDeriv (E := (ScBanach.const P).prod (pairSc (ℓ + 1) δ h0.le hmono (Option ι))) (F := pairSc ℓ δ h0.le hmono (Option ι)) ((N.spliceFiller hℓ δ h0 hmono hβ hF).cdom V h₀)
      ((N.spliceFiller hℓ δ h0 hmono hβ hF).fill (N.crSec Dx Dy hℓ δ h0 hmono hβ) h₀) 0 x =
    fullFill N Dx Dy hℓ δ h0 hmono hβ h₀ hh (ContinuousLinearMap.id ℝ P) ⟨0, h2⟩ 0 x := by
  let X := pairSc (ℓ + 1) δ h0.le hmono (Option ι)
  let Y := pairSc ℓ δ h0.le hmono (Option ι)
  let Z := (ScBanach.const P).prod X
  set S := N.spliceFiller hℓ δ h0 hmono hβ hF
  set F := S.fill (N.crSec Dx Dy hℓ δ h0 hmono hβ) h₀
  have hU := SpliceFiller.relOpen (S := S) h₀ hC hV
  have hm : (0 : Z 0) ∈ S.cdom V h₀ := SpliceFiller.zero_mem h1 h2 h3 h4
  have hsm := (N.isFilledVersion_crSec Dx Dy hℓ δ h0 hmono hβ hF hC hV hh h1 h2 h3 h4).isScSmooth
  have hs1 : IsSc1 (E := Z) (F := Y) (S.cdom V h₀) F := hsm.isSc1
  set L := scDeriv (E := Z) (F := Y) (S.cdom V h₀) F 0
  have hL := hs1.isSc1With_scDeriv.hasFDerivWithinAt (0 : Z 1) (by rw [ScBanach.mem_lvlSet, map_zero]; exact hm)
  obtain ⟨O, hO, hOU⟩ := hU.relOpen
  have hO0 : ((0 : P), (0 : X 0)) ∈ O := (hOU ▸ hm : (0 : Z 0) ∈ O ∩ S.C ×ˢ univ).1
  have hmem : ∀ (v : P) (k : X 0), (((v, k) : P × X 0) ∈ O ∧ v ∈ N.C) → ((v, k) : Z 0) ∈ S.cdom V h₀ := fun v k h => by
    rw [hOU]; exact ⟨h.1, h.2, mem_univ _⟩
  have tb : ∀ (v : P) (k : X 1), Z.toBase 1 ((v, k) : Z 1) = ((v, X.toBase 1 k) : Z 0) := fun v k =>
    (ScBanach.prod_toBase _ _ 1 _).trans (Prod.ext (ScBanach.const_toBase P 1 v) rfl)
  -- the parameters
  have a1 : ∀ z : P, L ((z, (0 : X 0)) : Z 0) = fderiv ℝ (valLvl N Dx Dy hℓ δ h0 hmono hβ h₀ 0) 0 z := by
    let i : P →L[ℝ] Z 1 := (ContinuousLinearMap.inl ℝ P (X 1) : P →L[ℝ] P × X 1)
    have ei : ∀ v, Z.toBase 1 (i v) = ((v, (0 : X 0)) : Z 0) := fun v => (tb v 0).trans (congrArg (Prod.mk v) (map_zero (X.toBase 1)))
    let W : Set P := (fun v : P => (v, (0 : X 0))) ⁻¹' O
    have hW : IsOpen W := hO.preimage (continuous_id.prodMk continuous_const)
    have g1 : HasFDerivWithinAt ((F ∘ Z.toBase 1) ∘ i) ((L.comp (Z.toBase 1)).comp i) (N.C ∩ W) 0 := by
      refine HasFDerivWithinAt.comp (0 : P) (t := Z.lvlSet (S.cdom V h₀) 1) ?_ i.hasFDerivWithinAt fun v hv => ?_
      · rw [map_zero i]; exact hL
      · rw [ScBanach.mem_lvlSet, ei]; exact hmem v 0 ⟨hv.2, hv.1⟩
    have g2 := (hasFDerivAt_valSec N Dx Dy hℓ δ h0 hmono hβ h₀ hh 0 h2).hasFDerivWithinAt (s := N.C ∩ W)
    have g3 : ∀ v ∈ N.C ∩ W, ((F ∘ Z.toBase 1) ∘ i) v = valLvl N Dx Dy hℓ δ h0 hmono hβ h₀ 0 v := fun v hv => by
      have hv' : ((v, (0 : X 0)) : Z 0) ∈ S.cdom V h₀ := hmem v 0 ⟨hv.2, hv.1⟩
      have q := toBase_valLvl N Dx Dy hℓ δ h0 hmono hβ h₀ hh 0 (v := v) hv'.2.1
      refine (congrArg F (ei v)).trans ((fill_eq_valSec N Dx Dy hℓ δ h0 hmono hβ h₀ hF v).trans ?_)
      exact q.symm
    have h00 : (0 : P) ∈ N.C ∩ W := ⟨h1, hO0⟩
    have hq := hC.uniqueDiffWithinAt_lvlSet (m := 0) (x := (0 : P)) h1
    have hu : UniqueDiffWithinAt ℝ (N.C ∩ W) (0 : P) := UniqueDiffWithinAt.inter hq (hW.mem_nhds hO0)
    have g4 := hu.eq g1 (g2.congr g3 (g3 _ h00))
    intro z
    have g5 := congrArg (fun M : P →L[ℝ] Y 0 => M z) g4
    exact (congrArg L (ei z)).symm.trans g5
  -- the maps
  have a2 : ∀ k : X 0, L (((0 : P), k) : Z 0) = linFill N Dx Dy hℓ δ h0 hmono hβ hh 0 0 k := by
    have g1 : HasFDerivAt (fun k : X 0 => F (((0 : P), k) : Z 0)) (linFill N Dx Dy hℓ δ h0 hmono hβ hh 0 0) 0 := by
      refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
      obtain ⟨r, hr, h5⟩ := fill_contraction N Dx Dy hℓ δ h0 hmono hβ hh hF h2 ha 0 hε
      filter_upwards [Metric.ball_mem_nhds (0 : X 0) hr] with k hk
      obtain ⟨e, he, h6⟩ := h5 0 (by rw [norm_zero]; exact hr) k 0 (mem_ball_zero_iff.1 hk) (by rw [norm_zero]; exact hr)
      have h7 : F (((0 : P), k) : Z 0) - F (((0 : P), (0 : X 0)) : Z 0) = linFill N Dx Dy hℓ δ h0 hmono hβ hh 0 0 (k - 0) + e := h6
      rw [h7, add_sub_cancel_left]
      exact he
    have hd : DenseRange (X.toBase 1) := X.denseRange_inclK 0 1
    have hc : Continuous fun k : X 0 => L (((0 : P), k) : Z 0) := L.continuous.comp (continuous_const.prodMk continuous_id)
    refine fun k => congrFun (hd.equalizer hc (linFill N Dx Dy hℓ δ h0 hmono hβ hh 0 0).continuous (funext fun y => ?_)) k
    have e : ∀ t : ℝ, Z.toBase 1 (0 + t • (((0 : P), y) : Z 1)) = (((0 : P), t • X.toBase 1 y) : Z 0) := fun t => by
      rw [zero_add, map_smul, tb]
      exact Prod.ext (smul_zero t) rfl
    have q1 : Continuous fun t : ℝ => ((0 : P), t • X.toBase 1 y) := continuous_const.prodMk (continuous_id.smul continuous_const)
    have q2 := scDeriv_line (X := Z) (Y := Y) hs1 (x := 0) (by rw [map_zero]; exact hm) (((0 : P), y) : Z 1)
      (by
        have q3 : ∀ᶠ t in 𝓝 (0 : ℝ), ((0 : P), t • X.toBase 1 y) ∈ O := q1.continuousAt.eventually (hO.mem_nhds (by beta_reduce; rw [zero_smul]; exact hO0))
        filter_upwards [q3] with t ht
        rw [e]; exact hmem _ _ ⟨ht, h1⟩)
      (w := linFill N Dx Dy hℓ δ h0 hmono hβ hh 0 0 (X.toBase 1 y)) (by
        have q4 : HasDerivAt (fun t : ℝ => t • X.toBase 1 y) (X.toBase 1 y) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (X.toBase 1 y)
        have q5 := HasFDerivAt.comp_hasDerivAt (l := fun k : X 0 => F (((0 : P), k) : Z 0)) (0 : ℝ) (by rw [zero_smul]; exact g1) q4
        exact q5.congr_of_eventuallyEq (Eventually.of_forall fun t => congrArg F (e t)))
    rw [tb] at q2
    exact q2
  obtain ⟨z, k⟩ := x
  have e : ((z, k) : Z 0) = ((z, (0 : X 0)) : Z 0) + (((0 : P), k) : Z 0) := Prod.ext (add_zero z).symm (zero_add k).symm
  refine (congrArg L e).trans ((map_add L _ _).trans ?_)
  rw [a1, a2, add_comm]
  rfl

end Centre

end SFT.Filler
