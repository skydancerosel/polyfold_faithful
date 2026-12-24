import GWMemoir.General.TransitionCalculus
import GWMemoir.General.FilledCRSectionSmooth
import GWMemoir.P1BunT28

/-!
# Sc-smooth families of forms on the levels `(n, n)` and `(n, n + 1)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (Proposition 3.39) and
Theorem 5.7; J. Fish, H. Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §2.6.
A family of maps `ξ ↦ A(y) ξ` of spaces of forms is sc-smooth on the levels `(n, n)` and `(n, n + 1)`
if the blocks of `A(y) ξ` are sc-smooth in `(y, ξ)` into the scale `m ↦ H^{2+m, δ_m}`, and, for `ξ` in the
space of level `1`, into the scale `m ↦ H^{3+m, δ_{m+1}}`.  Both cases are the same statement for the
scales `m ↦ H^{k+m, δ'_m}`, `k = 2, 3`, with weights `δ'` other than those of the sections.

* **`IsScCyl.substMixed`**: `Φ(c(y) + R(y)) H(y)` for `R` in the scale `H^{3+m, δ_m}` and `H` in a scale
  `H^{k+m, δ'_m}`, `k = 2, 3`, with arbitrary weights `δ'`;
* `isScSmooth_of_blocks_one`: forms whose blocks are sc-smooth into `m ↦ H^{3+m, δ_{m+1}}` depend
  sc-smoothly on the parameter as elements of the space of level `1`;
* **`p1BvFib_of_blocks`**: a family of bounded operators into a space of forms, whose blocks are
  sc-smooth in both cases, is sc-smooth on the levels `(n, n)` and `(n, n + 1)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir.General

/-! ## 1. Substitution with two weights -/

section Mixed

variable {δ₁ δ₂ : ℝ} {k j n : ℕ} (hk : 3 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)

/-- The product `H^{k,δ₁} × H^{j,δ₂} → H^{j,δ₂}`. -/
def mixMul : H k hδ₁ →L[ℝ] H j hδ₂ →L[ℝ] H j hδ₂ :=
  (ContinuousLinearMap.compL ℝ (H j hδ₂) (H j (add_nonneg hδ₁ hδ₂)) (H j hδ₂)
    (inclH hδ₂ (add_nonneg hδ₁ hδ₂) le_rfl (le_add_of_nonneg_left hδ₁))).comp
    (SobAlg.mulL hk hj hjk hδ₁ hδ₂)

lemma val_mixMul (u : H k hδ₁) (g : H j hδ₂) :
    (H.val (mixMul hk hj hjk hδ₁ hδ₂ u g) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => H.val u x * H.val g x :=
  SobAlg.val_mulH hk hj hjk hδ₁ hδ₂ u g

variable {a : (Fin n → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a)

/-- Multiplication by `a(c + r)`, `r` in `H^{k,δ₁}`, on `H^{j,δ₂}`. -/
def mixMul1 (z : (Fin n → ℝ) × (Fin n → H k hδ₁)) : H j hδ₂ →L[ℝ] H j hδ₂ :=
  a z.1 • ContinuousLinearMap.id ℝ (H j hδ₂) +
    mixMul hk hj hjk hδ₁ hδ₂ (SobCompN.sobCompN_compShift hk hδ₁ ha z.1 z.2)

lemma val_mixMul1 (z : (Fin n → ℝ) × (Fin n → H k hδ₁)) (g : H j hδ₂) :
    (H.val (mixMul1 hk hj hjk hδ₁ hδ₂ ha z g) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => a (z.1 + fun l => H.val (z.2 l) x) * H.val g x := by
  filter_upwards [val_add_ae (a z.1 • g)
      (mixMul hk hj hjk hδ₁ hδ₂ (SobCompN.sobCompN_compShift hk hδ₁ ha z.1 z.2) g),
    val_smul_ae (a z.1) g,
    val_mixMul hk hj hjk hδ₁ hδ₂ (SobCompN.sobCompN_compShift hk hδ₁ ha z.1 z.2) g,
    SobCompN.sobCompN_val_compShift hk hδ₁ ha z.1 z.2] with x h1 h2 h3 h4
  change H.val (a z.1 • g + mixMul hk hj hjk hδ₁ hδ₂ _ g) x = _
  rw [h1, h2, h3, h4, smul_eq_mul]
  ring

lemma contDiff_mixMul1 : ContDiff ℝ ∞ (mixMul1 hk hj hjk hδ₁ hδ₂ ha) := by
  have h1 : ContDiff ℝ ∞ (fun z : (Fin n → ℝ) × (Fin n → H k hδ₁) => a z.1) :=
    ha.comp contDiff_fst
  exact (h1.smul contDiff_const).add
    ((mixMul hk hj hjk hδ₁ hδ₂).contDiff.comp (SobCompNC1.sobCompNCk_shift_contDiff hk hδ₁ ha))

end Mixed

section MixedScale

variable {N k : ℕ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3) {α : (Fin N → ℝ) → ℝ} (hα : ContDiff ℝ ∞ α)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (δ' : ℕ → ℝ) (h0' : 0 ≤ δ' 0) (hmono' : StrictMono δ')

/-- `(c, r, g) ↦ α(c + r) g` on level `m`. -/
private def mixLvl (m : ℕ) (x : ((argSc δ h0 hmono N).prod (Zs δ' h0' hmono' k)) m) :
    (Zs δ' h0' hmono' k) m :=
  mixMul1 (by omega : 3 ≤ 3 + m) (by omega : 2 ≤ k + m) (by omega : k + m ≤ 3 + m)
    (δ_nonneg δ h0 hmono m) (δ_nonneg δ' h0' hmono' m) hα x.1 x.2

variable {δ h0 hmono δ' h0' hmono'}

private lemma val_mixLvl (m : ℕ) (x : ((argSc δ h0 hmono N).prod (Zs δ' h0' hmono' k)) m) :
    (valCLM (k + m) (δ_nonneg δ' h0' hmono' m)
      (mixLvl hk2 hk3 hα δ h0 hmono δ' h0' hmono' m x) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => α (x.1.1 + fun l => valCLM (3 + m) (δ_nonneg δ h0 hmono m) (x.1.2 l) p) *
        valCLM (k + m) (δ_nonneg δ' h0' hmono' m) x.2 p :=
  val_mixMul1 _ _ _ _ _ _ _ _

private lemma mixLvl_toBase (m : ℕ) (x : ((argSc δ h0 hmono N).prod (Zs δ' h0' hmono' k)) m) :
    (Zs δ' h0' hmono' k).toBase m (mixLvl hk2 hk3 hα δ h0 hmono δ' h0' hmono' m x) =
      mixLvl hk2 hk3 hα δ h0 hmono δ' h0' hmono' 0
        (((argSc δ h0 hmono N).prod (Zs δ' h0' hmono' k)).toBase m x) := by
  have e : ((argSc δ h0 hmono N).prod (Zs δ' h0' hmono' k)).toBase m x =
      (((x.1.1, fun l => (Zs δ h0 hmono 3).toBase m (x.1.2 l)),
        (Zs δ' h0' hmono' k).toBase m x.2) :
        ((argSc δ h0 hmono N).prod (Zs δ' h0' hmono' k)) 0) := by
    rw [ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.const_toBase]
    exact Prod.ext (Prod.ext rfl (finPiScale_toBase _ m x.1.2)) rfl
  rw [e]
  have hv : ∀ u : (Zs δ h0 hmono 3) m,
      valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) ((Zs δ h0 hmono 3).toBase m u) =
        valCLM (3 + m) (δ_nonneg δ h0 hmono m) u := fun u => val_toBaseOff 3 δ h0 hmono m u
  have hv' : ∀ u : (Zs δ' h0' hmono' k) m,
      valCLM (k + 0) (δ_nonneg δ' h0' hmono' 0) ((Zs δ' h0' hmono' k).toBase m u) =
        valCLM (k + m) (δ_nonneg δ' h0' hmono' m) u := fun u => val_toBaseOff k δ' h0' hmono' m u
  apply valCLM_injective
  refine (hv' _).trans ?_
  apply Lp.ext
  filter_upwards [val_mixLvl hk2 hk3 hα m x, val_mixLvl hk2 hk3 hα 0
    (((x.1.1, fun l => (Zs δ h0 hmono 3).toBase m (x.1.2 l)),
        (Zs δ' h0' hmono' k).toBase m x.2) :
        ((argSc δ h0 hmono N).prod (Zs δ' h0' hmono' k)) 0)] with p h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine congrArg₂ (· * ·) (congrArg α (congrArg (x.1.1 + ·) (funext fun l => ?_))) ?_
  · exact (congrArg (fun f : Lp ℝ 2 cyl => f p) (hv (x.1.2 l))).symm
  · exact (congrArg (fun f : Lp ℝ 2 cyl => f p) (hv' x.2)).symm

private lemma mixLvl_isScSmooth : IsScSmooth
    (univ : Set (((argSc δ h0 hmono N).prod (Zs δ' h0' hmono' k)) 0))
      (mixLvl hk2 hk3 hα δ h0 hmono δ' h0' hmono' 0) := by
  refine IsScSmooth.of_contDiffOn_levels (isScDomain_univ _)
    (fun m x _ => ⟨_, mixLvl_toBase hk2 hk3 hα m x⟩) fun m => ?_
  have e : levelMap (mixLvl hk2 hk3 hα δ h0 hmono δ' h0' hmono' 0) m =
      mixLvl hk2 hk3 hα δ h0 hmono δ' h0' hmono' m :=
    funext fun x => levelMap_eq_of_toBase_eq (mixLvl_toBase hk2 hk3 hα m x)
  rw [e]
  have hM : ContDiff ℝ ∞ (mixMul1 (by omega : 3 ≤ 3 + m) (by omega : 2 ≤ k + m)
    (by omega : k + m ≤ 3 + m) (δ_nonneg δ h0 hmono m) (δ_nonneg δ' h0' hmono' m) hα) :=
    contDiff_mixMul1 _ _ _ _ _ _
  exact ((hM.comp contDiff_fst).clm_apply contDiff_snd).contDiffOn

end MixedScale

variable {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **Substitution with two weights**: `Φ(c(x) + F(x)) H(x)` for `Φ` smooth, `F` of class `3` for the
weights `δ`, and `H` of class `k`, `2 ≤ k ≤ 3`, for arbitrary weights `δ'`. -/
theorem IsScCyl.substMixed [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {δ' : ℕ → ℝ}
    {h0' : 0 ≤ δ' 0} {hmono' : StrictMono δ'} {k : ℕ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3) {X : ScBanach}
    {U : Set (X 0)} (hU : IsScDomain X U) {Φ : V → W →L[ℝ] V'} (hΦ : ContDiff ℝ ∞ Φ) {c : X 0 → V}
    (hc : ∀ ℓ : V →L[ℝ] ℝ, IsScSmooth (F := ScBanach.const ℝ) U fun x => ℓ (c x))
    {F : X 0 → ℝ × ℝ → V} (hF : IsScCyl δ h0 hmono 3 U F) {H : X 0 → ℝ × ℝ → W}
    (hH : IsScCyl δ' h0' hmono' k U H) :
    IsScCyl δ' h0' hmono' k U fun x p => Φ (c x + F x p) (H x p) := by
  intro ℓ
  let K : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := (Module.finBasis ℝ V).equivFunL
  let b := Module.finBasis ℝ W
  let α : Fin (Module.finrank ℝ W) → (Fin (Module.finrank ℝ V) → ℝ) → ℝ := fun i z =>
    ℓ (Φ (K.symm z) (b i))
  have hα : ∀ i, ContDiff ℝ ∞ (α i) := fun i =>
    ℓ.contDiff.comp ((hΦ.comp K.symm.contDiff).clm_apply contDiff_const)
  choose r hr hrv using fun l => hF ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (Module.finrank ℝ V) => ℝ) l).comp K.toContinuousLinearMap)
  choose g hg hgv using fun i => hH (LinearMap.toContinuousLinearMap (b.coord i))
  have hc' : IsScSmooth (F := ScBanach.const (Fin (Module.finrank ℝ V) → ℝ)) U
      (fun x => K (c x)) := isScSmooth_const_pi hU fun l =>
        hc ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (Module.finrank ℝ V) => ℝ) l).comp K.toContinuousLinearMap)
  have h1 : IsScSmooth (F := argSc δ h0 hmono _) U
      (fun x => ((K (c x), fun l => r l x) : (argSc δ h0 hmono _) 0)) :=
    IsScSmooth.scPair hU hc' (saQJVB_isScSmooth_pi hU hr)
  have key : ∀ i, IsScCyl δ' h0' hmono' k U fun x p =>
      α i (K (c x + F x p)) * b.coord i (H x p) := fun i => by
    have h2 : IsScSmooth (F := (argSc δ h0 hmono _).prod (Zs δ' h0' hmono' k)) U
        (fun x => (((K (c x), fun l => r l x), g i x) :
          ((argSc δ h0 hmono _).prod (Zs δ' h0' hmono' k)) 0)) := IsScSmooth.scPair hU h1 (hg i)
    intro ℓ'
    have hα' : ContDiff ℝ ∞ fun z => ℓ' 1 * α i z := contDiff_const.mul (hα i)
    refine ⟨fun x => mixLvl hk2 hk3 hα' δ h0 hmono δ' h0' hmono' 0
      ((K (c x), fun l => r l x), g i x), IsScSmooth.comp hU (isScDomain_univ _)
        (mixLvl_isScSmooth (δ := δ) (h0 := h0) (hmono := hmono) (δ' := δ') (h0' := h0')
          (hmono' := hmono') hk2 hk3 hα') h2 (mapsTo_univ _ _), fun x hx => ?_⟩
    filter_upwards [val_mixLvl hk2 hk3 hα' 0 (((K (c x), fun l => r l x), g i x) :
      ((argSc δ h0 hmono _).prod (Zs δ' h0' hmono' k)) 0),
      ae_all_iff.2 fun l => hrv l x hx, hgv i x hx] with p h1 h2 h3
    refine h1.trans ?_
    have e1 : (K (c x) + fun l => valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (r l x) p) =
        K (c x + F x p) := by
      rw [map_add]; exact congrArg _ (funext h2)
    rw [e1]
    have e3 : ℓ' (α i (K (c x + F x p)) * b.coord i (H x p)) =
        α i (K (c x + F x p)) * b.coord i (H x p) * ℓ' 1 := by
      rw [← smul_eq_mul (a := α i (K (c x + F x p)) * b.coord i (H x p)), ← map_smul, smul_eq_mul,
        mul_one]
    refine Eq.trans ?_ e3.symm
    refine (congrArg (ℓ' 1 * α i (K (c x + F x p)) * ·) h3).trans ?_
    change ℓ' 1 * α i (K (c x + F x p)) * b.coord i (H x p) = _
    ring
  obtain ⟨s, hs, hsv⟩ := IsScCyl.sum hU Finset.univ (fun i _ => key i) (ContinuousLinearMap.id ℝ ℝ)
  refine ⟨s, hs, fun x hx => (hsv x hx).congr (Eventually.of_forall fun p => ?_)⟩
  have e2 : H x p = ∑ i, b.coord i (H x p) • b i := (b.sum_repr (H x p)).symm
  change ∑ i, α i (K (c x + F x p)) * b.coord i (H x p) = ℓ (Φ (c x + F x p) (H x p))
  conv_rhs => rw [e2, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  change _ * ℓ (Φ (K.symm (K (c x + F x p))) (b i)) = _
  rw [K.symm_apply_apply]

/-! ## 2. Forms of level one -/

section LevelOne

/-- The sc-operator `H^{3+m, δ_{m+1}} = H^{2+(m+1), δ_{m+1}}`. -/
def upSc (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ScOperator (Ws δ h0 hmono 3) (Zs δ h0 hmono 2).shift where
  lvl m := inclH (δ_nonneg δ h0 hmono (m + 1))
    (δ_nonneg (δup δ) (δup_zero δ h0 hmono) (δup_mono δ hmono) m) (by omega) le_rfl
  incl_comm _ _ := valCLM_injective rfl

lemma val_upSc (v : (Ws δ h0 hmono 3) 0) :
    valCLM (2 + 1) (δ_nonneg δ h0 hmono 1) (upSc δ h0 hmono 0 v) =
      valCLM (3 + 0) (δ_nonneg (δup δ) (δup_zero δ h0 hmono) (δup_mono δ hmono) 0) v := rfl

/-- `∏ E_i.shift → (∏ E_i).shift`. -/
def piShift {ι : Type} [Fintype ι] (F : ι → ScBanach) :
    ScOperator (finPiSc fun i => (F i).shift) (finPiSc F).shift where
  lvl m := ContinuousLinearMap.id ℝ _
  incl_comm _ _ := rfl

/-- `E.shift × F.shift → (E × F).shift`. -/
def prodShift (F G : ScBanach) : ScOperator (F.shift.prod G.shift) (F.prod G).shift where
  lvl m := ContinuousLinearMap.id ℝ _
  incl_comm _ _ := rfl

lemma isScSubspace_levelSub_one {F : ScBanach} {A : Submodule ℝ (F 0)} (hA : F.IsScSubspace A) :
    F.shift.IsScSubspace (F.levelSub A 1) := by
  have e : ∀ m, F.shift.levelSub (F.levelSub A 1) m = F.levelSub A (m + 1) := fun m => by
    ext x
    change F.toBase 1 (F.shift.toBase m x) ∈ A ↔ F.toBase (m + 1) x ∈ A
    rw [← ScBanach.shift_toBase]
  refine ⟨F.isClosed_levelSub hA.1 1, fun m => ?_⟩
  rw [e m]
  have h1 := hA.2 (m + 1)
  rwa [← ScBanach.shift_smoothLvl] at h1

/-- The subspace of level one. -/
def subShift {F : ScBanach} {A : Submodule ℝ (F 0)} (hA : F.IsScSubspace A) :
    ScOperator (F.shift.ofSubspace (isScSubspace_levelSub_one hA)) (F.ofSubspace hA).shift where
  lvl m := ((F.shift.levelSub (F.levelSub A 1) m).subtypeL).codRestrict (F.levelSub A (m + 1))
    fun x => by
      have h := x.2
      change F.toBase 1 (F.shift.toBase m x.1) ∈ A at h
      rw [← ScBanach.shift_toBase] at h
      exact h
  incl_comm _ _ := rfl

end LevelOne

/-! ## 3. Operators between spaces of forms -/

section Forms

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {S : NodalSurface m} {u : S.S → Q} {A : HolAtlas (E := E) S u} {δ : ℕ → ℝ}
  (h : IsCentre A δ) {JJ : ComplexAlong (E := E) u}

/-- The function on the strip which represents a form on the disc `i`. -/
def discBlock (A : HolAtlas (E := E) S u) (i : A.ι) (ξ : Form E S) (p : ℝ × ℝ) : E :=
  discCut p • paramRead u (A.disc i) (A.discQ i) stripDisc dStrip ξ p

/-- The function on the cylinder which represents a form on the neck at `x`. -/
def neckBlock (A : HolAtlas (E := E) S u) (x : nodalPts S) (ξ : Form E S) (p : ℝ × ℝ) : E :=
  Real.smoothTransition p.1 • A.formVal ξ x p

variable (A) in
/-- **All blocks of the forms `f(y)` are sc-smooth in `y`**, into the scale `m ↦ H^{k+m, δ_m}`. -/
structure IsScForms (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (k : ℕ) {Y : ScBanach}
    (U : Set (Y 0)) (f : Y 0 → Form E S) : Prop where
  disc : ∀ i, IsScCyl δ h0 hmono k U fun y => discBlock A i (f y)
  neck : ∀ x, IsScCyl δ h0 hmono k U fun y => neckBlock A x (f y)

variable {Y : ScBanach} {U : Set (Y 0)}

/-- **Forms whose blocks are sc-smooth into `m ↦ H^{3+m, δ_{m+1}}`** are sc-smooth in the parameter as
elements of the space of level one. -/
theorem isScSmooth_of_blocks_one (hUo : IsOpen U) (hU : IsScDomain Y U) {f : Y 0 → Form E S}
    (hf : ∀ y ∈ U, IsForm JJ (f y))
    (hb : IsScForms A (δup δ) (δup_zero δ h.pos.le h.mono) (δup_mono δ h.mono) 3 U f) :
    ∃ F : Y 0 → h.forms JJ 1, IsScSmooth (F := (h.forms JJ).shift) U F ∧
      ∀ y ∈ U, h.form JJ ((h.forms JJ).toBase 1 (F y)) = f y := by
  letI := Classical.decEq A.ι
  choose r hr hrv using fun (l : A.ι × Fin (Module.finrank ℝ E)) => hb.disc l.1 (p1wiCo E l.2)
  choose s hs hsv using fun (l : nodalPts S × Fin (Module.finrank ℝ E)) =>
    hb.neck l.1 (p1wiCo E l.2)
  let Bl : ScBanach := A.formBlocks δ h.pos.le h.mono
  let T := upSc δ h.pos.le h.mono
  have hT : ∀ {r : Y 0 → (Ws δ h.pos.le h.mono 3) 0}, IsScSmooth U r →
      IsScSmooth (F := (Zs δ h.pos.le h.mono 2).shift) U fun y => T 0 (r y) := fun hr =>
    IsScSmooth.comp hU (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) hr (mapsTo_univ _ _)
  let B : Y 0 → Bl.shift 0 := fun y => (fun l => T 0 (r l y), fun l => T 0 (s l y))
  have h1 : IsScSmooth (F := (finPiSc fun _ : A.ι × Fin (Module.finrank ℝ E) =>
      Zs δ h.pos.le h.mono 2).shift) U fun y => fun l => T 0 (r l y) :=
    IsScSmooth.comp hU (isScDomain_univ _) ((piShift _).isScSmooth (isScDomain_univ _))
      (saQJVB_isScSmooth_pi hU fun l => hT (hr l)) (mapsTo_univ _ _)
  have h2 : IsScSmooth (F := (finPiSc fun _ : nodalPts S × Fin (Module.finrank ℝ E) =>
      Zs δ h.pos.le h.mono 2).shift) U fun y => fun l => T 0 (s l y) :=
    IsScSmooth.comp hU (isScDomain_univ _) ((piShift _).isScSmooth (isScDomain_univ _))
      (saQJVB_isScSmooth_pi hU fun l => hT (hs l)) (mapsTo_univ _ _)
  have hB : IsScSmooth (F := Bl.shift) U B :=
    IsScSmooth.comp hU (isScDomain_univ _) ((prodShift _ _).isScSmooth (isScDomain_univ _))
      (IsScSmooth.scPair hU h1 h2) (mapsTo_univ _ _)
  have hrep : ∀ y ∈ U, HolAtlas.IsFormRep (A := A) (n := 1) (f y) (show Bl 1 from B y) :=
    fun y hy => ⟨fun i k => (hrv (i, k) y hy).trans (Eventually.of_forall fun p => by
        simp only [HolAtlas.discForm, discBlock, map_smul, smul_eq_mul]),
      fun x k => (hsv (x, k) y hy).trans (Eventually.of_forall fun p => by
        simp only [HolAtlas.neckForm, neckBlock, map_smul, smul_eq_mul]; rfl)⟩
  have hmem : ∀ y ∈ U, B y ∈ Bl.levelSub (A.formSpace JJ δ h.pos.le h.mono h.smooth) 1 :=
    fun y hy => ⟨f y, hf y hy, HolAtlas.isFormRep_toBase.2 (hrep y hy)⟩
  classical
  let hA := HolAtlas.formsDense (δ := δ) (h0 := h.pos.le) (hmono := h.mono) h.smooth h.sep JJ
  let F : Y 0 → h.forms JJ 1 := fun y => if hy : y ∈ U then ⟨B y, hmem y hy⟩ else 0
  have hF : ∀ y ∈ U, (F y).1 = B y := fun y hy => by
    have e : F y = ⟨B y, hmem y hy⟩ := dif_pos hy
    rw [e]
  let F' : Y 0 → (Bl.shift.ofSubspace (isScSubspace_levelSub_one hA)) 0 := fun y =>
    if hy : y ∈ U then ⟨B y, by rw [ScBanach.levelSub_zero]; exact hmem y hy⟩ else 0
  have hF' : ∀ y ∈ U, (F' y).1 = B y := fun y hy => by
    have e : F' y = ⟨B y, by rw [ScBanach.levelSub_zero]; exact hmem y hy⟩ := dif_pos hy
    rw [e]
  have h3 : IsScSmooth U F' := fun k => isSck_scCod k (isScSubspace_levelSub_one hA) hUo (hB k) hF'
  refine ⟨F, IsScSmooth.congr hU (fun y hy => Subtype.ext ?_) (IsScSmooth.comp hU
    (isScDomain_univ _) ((subShift hA).isScSmooth (isScDomain_univ _)) h3 (mapsTo_univ _ _)),
      fun y hy => ?_⟩
  · first
      | exact (hF y hy).trans (hF' y hy).symm
      | exact (hF' y hy).trans (hF y hy).symm
  · refine HolAtlas.IsFormRep.form_unique h.smooth h.sep (h.isForm_form _) (hf y hy)
      (h.isFormRep_form _) ?_
    have e : ((h.forms JJ).toBase 1 (F y)).1 = Bl.toBase 1 (B y) := by
      rw [← hF y hy]; exact ScBanach.ofSubspaceScale_coe_toBase Bl hA.isClosed 1 (F y)
    rw [e]
    exact HolAtlas.isFormRep_toBase.2 (hrep y hy)

/-- **Families of operators between spaces of forms.**  `T(q)`, `q` in an open set `G`, are bounded
operators into the space of the forms along `u`; if the blocks of `T(q) ξ` are sc-smooth in `(q, ξ)`
into `m ↦ H^{2+m, δ_m}`, and for `ξ` in the space of level one into `m ↦ H^{3+m, δ_{m+1}}`, the family is
sc-smooth on the levels `(n, n)` and `(n, n + 1)`. -/
theorem p1BvFib_of_blocks {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {W X : ScBanach} {G : Set ((parDom V W) 0)} (hG : IsOpen G)
    {T : (parDom V W) 0 → X 0 →L[ℝ] h.forms JJ 0}
    (h2 : IsScForms A δ h.pos.le h.mono 2 (Y := (parDom V W).prod X) (G ×ˢ univ)
      fun z => h.form JJ (T z.1 z.2))
    (h3 : IsScForms A (δup δ) (δup_zero δ h.pos.le h.mono) (δup_mono δ h.mono) 3
      (Y := (parDom V W).prod X.shift) (G ×ˢ univ)
      fun z => h.form JJ (T z.1 (X.toBase 1 z.2))) : P1BvFib G T := by
  constructor
  · obtain ⟨F, hF, hF'⟩ := HolAtlas.isScSmooth_of_blocks h (hG.prod isOpen_univ) (P1BvFib.dom hG)
      (fun z _ => h.isForm_form (T z.1 z.2)) h2.disc h2.neck
    refine IsScSmooth.congr (P1BvFib.dom hG) (fun z hz => ?_) hF
    first
      | exact h.form_injective (hF' z hz)
      | exact (h.form_injective (hF' z hz)).symm
  · obtain ⟨F, hF, hF'⟩ := isScSmooth_of_blocks_one h (Y := (parDom V W).prod X.shift)
      (hG.prod isOpen_univ) (P1BvFib.dom hG)
      (fun z _ => h.isForm_form (T z.1 (X.toBase 1 z.2))) h3
    exact ⟨F, hF, fun q hq ζ => h.form_injective (hF' (q, ζ) ⟨hq, mem_univ _⟩)⟩

end Forms

end GWMemoir.General
