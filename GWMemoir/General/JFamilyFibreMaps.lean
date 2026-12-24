import GWMemoir.General.FredholmCRSectionTranslation
import GWMemoir.General.CoreJoinAbstract
import GWMemoir.P1NCDGen
import Polyfold.Chapter3.BasicGermCriterionSplit

/-!
# The estimates of Chapter 4 under a change of the fibres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.4, Propositions 4.23 and 4.25, §4.5.

Let `f` be an sc-smooth map on an open set `U` of an sc-Banach space, and `M(p)`, `p ∈ U`, a family of isomorphisms of the
fibres which is sc-smooth on the levels `(m, m)` and `(m, m + 1)`.  For `F(p) = M(p) f(p)` one has

`DF(p)h = M(p) Df(p)h + (∂_h M)(p) f(p)`,

and at smooth points the last term is an sc⁺-operator in `h`.  Therefore the linearizations of `F` at smooth points are sc-Fredholm
operators with the index of those of `f`, and the compactness property of Proposition 4.23 is the same for `f` and `F`.

## Main results

* `IsFibreMap U M`: the family `M` is sc-smooth together with its `[1]`-part;
* `IsFibreMap.scDeriv_mul`: the formula for `DF(p)`;
* `HasCompactLinearizations U f A H`: the compactness property of Proposition 4.23;
* **`isScFredholm_fibreMul`**, **`hasCompactLinearizations_fibreMul`**: the statements for `F` from those for `f`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Topology LinearMap.FiniteRangeSetoid
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir.General

variable {E X Y : ScBanach} {U : Set (E 0)}

/-- **A family of fibre maps `M(p) : X₀ → Y₀`, `p ∈ U`**, sc-smooth together with its `[1]`-part. -/
structure IsFibreMap (U : Set (E 0)) (M : E 0 → X 0 →L[ℝ] Y 0) : Prop where
  smooth : IsScSmooth (E := E.prod X) (F := Y) (U ×ˢ univ) fun p => M p.1 p.2
  shift : ∃ M₁ : E 0 × X 1 → Y 1, IsScSmooth (E := E.prod X.shift) (F := Y.shift) (U ×ˢ univ) M₁ ∧
    ∀ u ∈ U, ∀ ζ, Y.toBase 1 (M₁ (u, ζ)) = M u (X.toBase 1 ζ)

/-- **The compactness property of Proposition 4.23** for the splitting `A ⊕ H`. -/
def HasCompactLinearizations (U : Set (E 0)) (f : E 0 → Y 0) (A H : Submodule ℝ (E 0)) : Prop :=
  ∀ (K : Submodule ℝ (E 0)), FiniteDimensional ℝ K → K ≤ H → K ≤ E.smooth →
    ∀ (m : ℕ) (p : ℕ → E (m + 1)) (p₀ : E m) (h : ℕ → E m) (y : ℕ → Y m) (z : ℕ → Y (m + 1)),
      (∀ j, E.toBase (m + 1) (p j) ∈ A ⊔ K ∧ p j ∈ E.lvlSet U (m + 1)) →
      E.toBase m p₀ ∈ U → Tendsto (fun j => E.incl m (p j)) atTop (𝓝 p₀) →
      (∀ j, h j ∈ E.levelSub H m) → (∃ M : ℝ, ∀ j, ‖h j‖ ≤ M) →
      (∀ j, levelDeriv (scDeriv U f) m (p j) (h j) = y j + Y.incl m (z j)) →
      Tendsto y atTop (𝓝 0) → (∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) →
      ∃ (h₀ : E m) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 h₀)

/-! ## 1. Bounded sequences of operators -/

/-- A sequence of operators which converges at every vector is bounded. -/
lemma exists_norm_le_of_tendsto_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {B : ℕ → V →L[ℝ] W} {B₀ : V → W}
    (h : ∀ v, Tendsto (fun j => B j v) atTop (𝓝 (B₀ v))) : ∃ C, 0 ≤ C ∧ ∀ j, ‖B j‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := B) fun v => by
    obtain ⟨C, hC⟩ := (h v).norm.bddAbove_range
    exact ⟨C, fun j => hC ⟨j, rfl⟩⟩
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

private lemma tendsto_levelDeriv {f : E 0 → Y 0} {D : E 1 → E 0 →L[ℝ] Y 0} (hf : IsSc1With U f D) (m : ℕ)
    {x : ℕ → E (m + 1)} {x₀ : E (m + 1)} (hx : ∀ j, x j ∈ E.lvlSet U (m + 1)) (hx₀ : x₀ ∈ E.lvlSet U (m + 1))
    (hlim : Tendsto x atTop (𝓝 x₀)) (v : E m) :
    Tendsto (fun j => levelDeriv D m (x j) v) atTop (𝓝 (levelDeriv D m x₀ v)) := by
  have h1 := (hf.continuousOn_levelDeriv m) (x₀, v) ⟨hx₀, mem_univ _⟩
  generalize levelDeriv D m = T at h1 ⊢
  have h2 : Tendsto (fun j => ((x j, v) : E (m + 1) × E m)) atTop (𝓝[E.lvlSet U (m + 1) ×ˢ univ] (x₀, v)) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim.prodMk_nhds tendsto_const_nhds, Eventually.of_forall fun j => ⟨hx j, mem_univ _⟩⟩
  exact Tendsto.comp (g := fun p : E (m + 1) × E m => T p.1 p.2) h1 h2

/-- **The linearizations along a convergent sequence are bounded** on every level. -/
lemma exists_norm_levelDeriv_le {f : E 0 → Y 0} (hf : IsSc1 U f) (m : ℕ) {x : ℕ → E (m + 1)} {x₀ : E (m + 1)}
    (hx : ∀ j, x j ∈ E.lvlSet U (m + 1)) (hx₀ : x₀ ∈ E.lvlSet U (m + 1)) (hlim : Tendsto x atTop (𝓝 x₀)) :
    ∃ C, 0 ≤ C ∧ ∀ j, ‖levelDeriv (scDeriv U f) m (x j)‖ ≤ C := by
  have key := tendsto_levelDeriv hf.isSc1With_scDeriv m hx hx₀ hlim
  generalize levelDeriv (scDeriv U f) m = T at key ⊢
  exact exists_norm_le_of_tendsto_apply key

/-! ## 2. The derivative of `M(p)ξ` -/

lemma isOpen_fibreDom (hU : IsOpen U) : IsOpen (X := (E.prod X) 0) (U ×ˢ univ) := hU.prod isOpen_univ

/-- Two operators on `E₀` which agree on `E₁` are equal. -/
lemma clm_ext_level_one {T T' : E 0 →L[ℝ] Y 0} (h : ∀ x : E 1, T (E.toBase 1 x) = T' (E.toBase 1 x)) : T = T' := by
  have hd : Dense (Submodule.span ℝ (range (E.toBase 1)) : Set (E 0)) :=
    Dense.mono Submodule.subset_span (E.denseRange_inclK 0 1)
  refine ContinuousLinearMap.ext_on hd ?_
  rintro _ ⟨y, rfl⟩
  exact h y

namespace IsFibreMap

variable {M : E 0 → X 0 →L[ℝ] Y 0} (hM : IsFibreMap U M) (hU : IsOpen U)

include hM hU in
/-- The derivative in the direction of the fibre. -/
theorem scDeriv_snd {x : E 1} (hx : x ∈ E.lvlSet U 1) (ξ : X 1) (ζ : X 0) :
    scDeriv (E := E.prod X) (F := Y) (U ×ˢ univ) (fun p => M p.1 p.2) ((x, ξ) : (E.prod X) 1) ((0, ζ) : (E.prod X) 0) =
      M (E.toBase 1 x) ζ := by
  have h1 := p1ncd_hasFDerivAt (E := E.prod X) (isOpen_fibreDom hU) hM.smooth.isSc1 (x := ((x, ξ) : (E.prod X) 1))
    ⟨hx, mem_univ _⟩
  have h2 : HasFDerivAt (fun s : X 1 => ((x, s) : E 1 × X 1)) (ContinuousLinearMap.inr ℝ (E 1) (X 1)) ξ :=
    hasFDerivAt_prodMk_right x ξ
  have h3 := HasFDerivAt.comp ξ (g := fun q : E 1 × X 1 => M (E.toBase 1 q.1) (X.toBase 1 q.2)) h1 h2
  have h4 : HasFDerivAt (fun s : X 1 => M (E.toBase 1 x) (X.toBase 1 s)) ((M (E.toBase 1 x)).comp (X.toBase 1)) ξ :=
    ((M (E.toBase 1 x)).comp (X.toBase 1)).hasFDerivAt
  have h5 := h3.unique h4
  let T : X 0 →L[ℝ] Y 0 := (scDeriv (E := E.prod X) (F := Y) (U ×ˢ univ) (fun p => M p.1 p.2)
    ((x, ξ) : (E.prod X) 1)).comp (ContinuousLinearMap.inr ℝ (E 0) (X 0))
  have h6 : T = M (E.toBase 1 x) := by
    refine clm_ext_level_one fun s => ?_
    have h7 := congrArg (fun L : X 1 →L[ℝ] Y 0 => L s) h5
    refine Eq.trans ?_ h7
    change scDeriv (E := E.prod X) (F := Y) (U ×ˢ univ) (fun p => M p.1 p.2) ((x, ξ) : (E.prod X) 1)
      ((0, X.toBase 1 s) : E 0 × X 0) = scDeriv (E := E.prod X) (F := Y) (U ×ˢ univ) (fun p => M p.1 p.2)
        ((x, ξ) : (E.prod X) 1) ((E.toBase 1 0, X.toBase 1 s) : E 0 × X 0)
    rw [map_zero]
  exact congrArg (fun L : X 0 →L[ℝ] Y 0 => L ζ) h6

include hM hU in
/-- **`D(M f)(p)h = M(p) Df(p)h + (∂_h M)(p) f(p)`.** -/
theorem scDeriv_mul {f : E 0 → X 0} (hf : IsScSmooth U f) {F : E 0 → Y 0}
    (hFf : ∀ p ∈ U, F p = M p (f p)) {x : E 1} (hx : x ∈ E.lvlSet U 1) (h : E 0) :
    scDeriv U F x h = M (E.toBase 1 x) (scDeriv U f x h) +
      scDeriv (E := E.prod X) (F := Y) (U ×ˢ univ) (fun p => M p.1 p.2) ((x, levelMap f 1 x) : (E.prod X) 1)
        ((h, 0) : (E.prod X) 0) := by
  have hD : IsScDomain E U := (relOpen_of_isOpen hU).isScDomain
  have hp : IsScSmooth (E := E) (F := E.prod X) U fun p => ((p, f p) : E 0 × X 0) :=
    ((ScOperator.id E).isScSmooth hD).scPair hD hf
  have hpd : scDeriv (E := E) (F := E.prod X) U (fun p => ((p, f p) : E 0 × X 0)) x =
      (ContinuousLinearMap.id ℝ (E 0)).prod (scDeriv U f x) := by
    refine p1ncd_scDeriv_eq hU hp.isSc1 hx ?_
    exact HasFDerivAt.prodMk (E.toBase 1).hasFDerivAt (p1ncd_hasFDerivAt hU hf.isSc1 hx)
  have hlvl : levelMap (E := E) (F := E.prod X) (fun p => ((p, f p) : E 0 × X 0)) 1 x = ((x, levelMap f 1 x) : E 1 × X 1) := by
    refine levelMap_eq_of_toBase_eq (E := E) (F := E.prod X) ?_
    change ((E.toBase 1 x, X.toBase 1 (levelMap f 1 x)) : E 0 × X 0) = _
    rw [hf.isSc1.isSc0.toBase_levelMap hx]
  have hc := IsSc1With.comp (E := E) (F := E.prod X) (G := Y)
    ⟨(E.prod X).lvlSet (U ×ˢ univ) 1, univ, (E.prod X).isOpen_lvlSet (isOpen_fibreDom hU) 1, convex_univ, (inter_univ _).symm⟩
    hM.smooth.isSc1.isSc1With_scDeriv hp.isSc1.isSc1With_scDeriv (fun p hp => ⟨hp, mem_univ _⟩)
  have hc' := hc.congr (f' := F) fun p hp => (hFf p hp).symm
  have h1 : scDeriv U F x = _ := IsSc1.scDeriv_eqOn hc' (hD.uniqueDiffWithinAt 1) hx
  rw [h1]
  beta_reduce
  rw [hpd, hlvl]
  have h2 : ((h, scDeriv U f x h) : E 0 × X 0) = (0, scDeriv U f x h) + (h, 0) := by
    rw [Prod.mk_add_mk, zero_add, add_zero]
  change scDeriv (E := E.prod X) (F := Y) (U ×ˢ univ) (fun p => M p.1 p.2) ((x, levelMap f 1 x) : (E.prod X) 1)
    ((h, scDeriv U f x h) : E 0 × X 0) = _
  rw [h2, ← hM.scDeriv_snd hU hx (levelMap f 1 x)]
  exact map_add _ _ _

/-- The derivative of the `[1]`-part. -/
theorem toBase_scDeriv_shift (hM : IsFibreMap U M) (hU : IsOpen U) {M₁ : E 0 × X 1 → Y 1}
    (h₁ : IsScSmooth (E := E.prod X.shift) (F := Y.shift) (U ×ˢ univ) M₁)
    (h₂ : ∀ u ∈ U, ∀ ζ, Y.toBase 1 (M₁ (u, ζ)) = M u (X.toBase 1 ζ)) {x : E 1} (hx : x ∈ E.lvlSet U 1) (ξ : X 2)
    (h : E 0) (ζ : X 1) :
    Y.toBase 1 (scDeriv (E := E.prod X.shift) (F := Y.shift) (U ×ˢ univ) M₁ ((x, ξ) : (E.prod X.shift) 1)
      ((h, ζ) : (E.prod X.shift) 0)) =
    scDeriv (E := E.prod X) (F := Y) (U ×ˢ univ) (fun p => M p.1 p.2) ((x, X.incl 1 ξ) : (E.prod X) 1)
      ((h, X.toBase 1 ζ) : (E.prod X) 0) := by
  have h3 := p1ncd_hasFDerivAt (E := E.prod X.shift) (F := Y.shift) (isOpen_fibreDom hU) h₁.isSc1
    (x := ((x, ξ) : (E.prod X.shift) 1)) ⟨hx, mem_univ _⟩
  have h4 := (Y.toBase 1).hasFDerivAt.comp _ h3
  have h5 := p1ncd_hasFDerivAt (E := E.prod X) (isOpen_fibreDom hU) hM.smooth.isSc1 (x := ((x, X.incl 1 ξ) : (E.prod X) 1))
    ⟨hx, mem_univ _⟩
  let P : E 1 × X 2 →L[ℝ] E 1 × X 1 := (ContinuousLinearMap.id ℝ (E 1)).prodMap (X.incl 1)
  have h6 := HasFDerivAt.comp ((x, ξ) : E 1 × X 2) (g := fun q : E 1 × X 1 => M (E.toBase 1 q.1) (X.toBase 1 q.2))
    (f := P) h5 P.hasFDerivAt
  have h7 := h4.unique (h6.congr_of_eventuallyEq (by
    filter_upwards [((E.prod X.shift).isOpen_lvlSet (isOpen_fibreDom hU) 1).mem_nhds
      (show ((x, ξ) : (E.prod X.shift) 1) ∈ _ from ⟨hx, mem_univ _⟩)] with q hq
    exact h₂ _ hq.1 _))
  let T : (E.prod X.shift) 0 →L[ℝ] Y 0 := (Y.toBase 1).comp
    (scDeriv (E := E.prod X.shift) (F := Y.shift) (U ×ˢ univ) M₁ ((x, ξ) : (E.prod X.shift) 1))
  let T' : (E.prod X.shift) 0 →L[ℝ] Y 0 :=
    (scDeriv (E := E.prod X) (F := Y) (U ×ˢ univ) (fun p => M p.1 p.2) ((x, X.incl 1 ξ) : (E.prod X) 1)).comp
      ((ContinuousLinearMap.id ℝ (E 0)).prodMap (X.toBase 1))
  have h8 : T = T' := clm_ext_level_one (E := E.prod X.shift) (Y := Y) fun s =>
    congrArg (fun L : (E 1 × X 2) →L[ℝ] Y 0 => L s) h7
  exact congrArg (fun L : (E.prod X.shift) 0 →L[ℝ] Y 0 => L ((h, ζ) : E 0 × X 1)) h8

end IsFibreMap

/-! ## 3. Operators on the levels -/

private lemma prod_shift_toBase (m : ℕ) (x : E (m + 1)) (ξ : X (m + 1)) :
    (E.prod X).shift.toBase m ((x, ξ) : (E.prod X) (m + 1)) = ((E.shift.toBase m x, X.shift.toBase m ξ) : E 1 × X 1) := by
  refine (E.prod X).toBase_injective 1 ?_
  refine ((E.prod X).shift_toBase m ((x, ξ) : (E.prod X) (m + 1))).symm.trans ?_
  rw [ScBanach.prod_toBase]
  change _ = ((E.toBase 1 (E.shift.toBase m x), X.toBase 1 (X.shift.toBase m ξ)) : E 0 × X 0)
  rw [← E.shift_toBase, ← X.shift_toBase]

variable {M : E 0 → X 0 →L[ℝ] Y 0}

/-- **The fibre maps on the level `m` along a convergent sequence** are bounded. -/
private theorem exists_seq_ops_aux (hM : IsScSmooth (E := E.prod X) (F := Y) (U ×ˢ univ) fun p => M p.1 p.2)
    (hd : ∀ x ∈ E.lvlSet U 1, ∀ ζ : X 0, scDeriv (E := E.prod X) (F := Y) (U ×ˢ univ) (fun p => M p.1 p.2)
      ((x, 0) : (E.prod X) 1) ((0, ζ) : (E.prod X) 0) = M (E.toBase 1 x) ζ)
    (m : ℕ) {x : ℕ → E (m + 1)} {x₀ : E (m + 1)}
    (hx : ∀ j, x j ∈ E.lvlSet U (m + 1)) (hx₀ : x₀ ∈ E.lvlSet U (m + 1)) (hlim : Tendsto x atTop (𝓝 x₀)) :
    ∃ (B : ℕ → X m →L[ℝ] Y m) (C : ℝ), 0 ≤ C ∧ (∀ j, ‖B j‖ ≤ C) ∧
      ∀ j ζ, Y.toBase m (B j ζ) = M (E.toBase (m + 1) (x j)) (X.toBase m ζ) := by
  have hz : ∀ j, ((x j, 0) : E (m + 1) × X (m + 1)) ∈ (E.prod X).lvlSet (U ×ˢ univ) (m + 1) := fun j => by
    rw [ScBanach.mem_lvlSet, ScBanach.prod_toBase]; exact ⟨hx j, mem_univ _⟩
  have hz₀ : ((x₀, 0) : E (m + 1) × X (m + 1)) ∈ (E.prod X).lvlSet (U ×ˢ univ) (m + 1) := by
    rw [ScBanach.mem_lvlSet, ScBanach.prod_toBase]; exact ⟨hx₀, mem_univ _⟩
  obtain ⟨C, hC, hb⟩ := exists_norm_levelDeriv_le (E := E.prod X) (Y := Y) hM.isSc1 m
    (x := fun j => ((x j, 0) : E (m + 1) × X (m + 1))) hz hz₀ (hlim.prodMk_nhds tendsto_const_nhds)
  let T : ℕ → E m × X m →L[ℝ] Y m := fun j => levelDeriv (E := E.prod X) (F := Y)
    (scDeriv (E := E.prod X) (F := Y) (U ×ˢ univ) fun p => M p.1 p.2) m ((x j, 0) : E (m + 1) × X (m + 1))
  refine ⟨fun j => (T j).comp (ContinuousLinearMap.inr ℝ (E m) (X m)), C, hC, fun j => ?_, fun j ζ => ?_⟩
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul (hb j) (ContinuousLinearMap.norm_inr_le_one ℝ _ _) (norm_nonneg _) hC).trans (mul_one C).le
  · refine (hM.isSc1.isSc1With_scDeriv.toBase_levelDeriv (hz j) ((0, ζ) : E m × X m)).trans ?_
    rw [prod_shift_toBase, ScBanach.prod_toBase]
    simp only [map_zero]
    rw [hd _ (E.mem_lvlSet_shift_toBase.2 (hx j)), ← E.shift_toBase]

theorem IsFibreMap.exists_seq_ops (hM : IsFibreMap U M) (hU : IsOpen U) (m : ℕ) {x : ℕ → E (m + 1)} {x₀ : E (m + 1)}
    (hx : ∀ j, x j ∈ E.lvlSet U (m + 1)) (hx₀ : x₀ ∈ E.lvlSet U (m + 1)) (hlim : Tendsto x atTop (𝓝 x₀)) :
    ∃ (B : ℕ → X m →L[ℝ] Y m) (B₁ : ℕ → X (m + 1) →L[ℝ] Y (m + 1)) (C : ℝ), 0 ≤ C ∧ (∀ j, ‖B j‖ ≤ C ∧ ‖B₁ j‖ ≤ C) ∧
      (∀ j ζ, Y.toBase m (B j ζ) = M (E.toBase (m + 1) (x j)) (X.toBase m ζ)) ∧
      ∀ j ζ, Y.toBase (m + 1) (B₁ j ζ) = M (E.toBase (m + 1) (x j)) (X.toBase (m + 1) ζ) := by
  obtain ⟨B, C, hC, h1, h2⟩ := exists_seq_ops_aux hM.smooth (fun x hx ζ => hM.scDeriv_snd hU hx 0 ζ) m hx hx₀ hlim
  obtain ⟨M₁, hM₁, hMM⟩ := hM.shift
  have hid := fun (x : E 1) (hx : x ∈ E.lvlSet U 1) (ζ : X 1) => hM.toBase_scDeriv_shift hU hM₁ hMM hx 0 0 ζ
  have hz : ∀ j, ((x j, 0) : E (m + 1) × X (m + 1 + 1)) ∈ (E.prod X.shift).lvlSet (U ×ˢ univ) (m + 1) := fun j => by
    rw [ScBanach.mem_lvlSet, ScBanach.prod_toBase]; exact ⟨hx j, mem_univ _⟩
  have hz₀ : ((x₀, 0) : E (m + 1) × X (m + 1 + 1)) ∈ (E.prod X.shift).lvlSet (U ×ˢ univ) (m + 1) := by
    rw [ScBanach.mem_lvlSet, ScBanach.prod_toBase]; exact ⟨hx₀, mem_univ _⟩
  obtain ⟨C', hC', hb⟩ := exists_norm_levelDeriv_le (E := E.prod X.shift) (Y := Y.shift) hM₁.isSc1 m
    (x := fun j => ((x j, 0) : E (m + 1) × X (m + 1 + 1))) hz hz₀ (hlim.prodMk_nhds tendsto_const_nhds)
  let T : ℕ → E m × X (m + 1) →L[ℝ] Y (m + 1) := fun j => levelDeriv (E := E.prod X.shift) (F := Y.shift)
    (scDeriv (E := E.prod X.shift) (F := Y.shift) (U ×ˢ univ) M₁) m ((x j, 0) : E (m + 1) × X (m + 1 + 1))
  refine ⟨B, fun j => (T j).comp (ContinuousLinearMap.inr ℝ (E m) (X (m + 1))), max C C', hC.trans (le_max_left _ _),
    fun j => ⟨(h1 j).trans (le_max_left _ _), ?_⟩, h2, fun j ζ => ?_⟩
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (le_trans ?_ (le_max_right _ _))
    exact (mul_le_mul (hb j) (ContinuousLinearMap.norm_inr_le_one ℝ _ _) (norm_nonneg _) hC').trans (mul_one C').le
  · refine (Y.shift_toBase m _).trans ?_
    refine (congrArg (Y.toBase 1) (hM₁.isSc1.isSc1With_scDeriv.toBase_levelDeriv (hz j) ((0, ζ) : E m × X (m + 1)))).trans ?_
    rw [prod_shift_toBase, ScBanach.prod_toBase]
    simp only [map_zero]
    refine (hid _ (E.mem_lvlSet_shift_toBase.2 (hx j)) (X.shift.toBase m ζ)).trans ?_
    rw [map_zero, hM.scDeriv_snd hU (E.mem_lvlSet_shift_toBase.2 (hx j)), ← E.shift_toBase, ← X.shift_toBase]

/-- **The terms `(∂_h M)(x) f(x)` along a sequence which converges on the level `m + 2`** are bounded on the level `m + 1`. -/
theorem IsFibreMap.exists_seq_remainder (hM : IsFibreMap U M) (hU : IsOpen U) {f : E 0 → X 0} (hf : IsScSmooth U f) (m : ℕ)
    {x : ℕ → E (m + 2)} {x₀ : E (m + 2)} (hx : ∀ j, x j ∈ E.lvlSet U (m + 2)) (hx₀ : x₀ ∈ E.lvlSet U (m + 2))
    (hlim : Tendsto x atTop (𝓝 x₀)) {h : ℕ → E m} {R : ℝ} (hh : ∀ j, ‖h j‖ ≤ R) :
    ∃ (r : ℕ → Y (m + 1)) (C : ℝ), (∀ j, ‖r j‖ ≤ C) ∧ ∀ j, Y.toBase (m + 1) (r j) =
      scDeriv (E := E.prod X) (F := Y) (U ×ˢ univ) (fun p => M p.1 p.2)
        ((E.shift.toBase m (E.incl (m + 1) (x j)), levelMap f 1 (E.shift.toBase m (E.incl (m + 1) (x j)))) : (E.prod X) 1)
          ((E.toBase m (h j), 0) : (E.prod X) 0) := by
  obtain ⟨M₁, hM₁, hMM⟩ := hM.shift
  have hx' : ∀ j, E.incl (m + 1) (x j) ∈ E.lvlSet U (m + 1) := fun j => hx j
  have hfc := hf.isSc1.isSc0.continuousOn (m + 2)
  have hfl : Tendsto (fun j => levelMap f (m + 2) (x j)) atTop (𝓝 (levelMap f (m + 2) x₀)) :=
    (hfc x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hx⟩)
  have hz : ∀ j, ((E.incl (m + 1) (x j), levelMap f (m + 2) (x j)) : E (m + 1) × X (m + 1 + 1)) ∈
      (E.prod X.shift).lvlSet (U ×ˢ univ) (m + 1) := fun j => by
    rw [ScBanach.mem_lvlSet, ScBanach.prod_toBase]; exact ⟨hx j, mem_univ _⟩
  have hz₀ : ((E.incl (m + 1) x₀, levelMap f (m + 2) x₀) : E (m + 1) × X (m + 1 + 1)) ∈
      (E.prod X.shift).lvlSet (U ×ˢ univ) (m + 1) := by
    rw [ScBanach.mem_lvlSet, ScBanach.prod_toBase]; exact ⟨hx₀, mem_univ _⟩
  obtain ⟨C, hC, hb⟩ := exists_norm_levelDeriv_le (E := E.prod X.shift) (Y := Y.shift) hM₁.isSc1 m
    (x := fun j => ((E.incl (m + 1) (x j), levelMap f (m + 2) (x j)) : E (m + 1) × X (m + 1 + 1))) hz hz₀
    ((((E.incl (m + 1)).continuous.tendsto _).comp hlim).prodMk_nhds hfl)
  let T : ℕ → E m × X (m + 1) →L[ℝ] Y (m + 1) := fun j => levelDeriv (E := E.prod X.shift) (F := Y.shift)
    (scDeriv (E := E.prod X.shift) (F := Y.shift) (U ×ˢ univ) M₁) m
      ((E.incl (m + 1) (x j), levelMap f (m + 2) (x j)) : E (m + 1) × X (m + 1 + 1))
  refine ⟨fun j => T j (h j, 0), C * R, fun j => ?_, fun j => ?_⟩
  · refine ((T j).le_opNorm _).trans (mul_le_mul (hb j) ?_ (norm_nonneg _) hC)
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]; exact hh j
  · refine (Y.shift_toBase m _).trans ?_
    refine (congrArg (Y.toBase 1) (hM₁.isSc1.isSc1With_scDeriv.toBase_levelDeriv (hz j) ((h j, 0) : E m × X (m + 1)))).trans ?_
    rw [prod_shift_toBase, ScBanach.prod_toBase]
    simp only [map_zero]
    refine (hM.toBase_scDeriv_shift hU hM₁ hMM (E.mem_lvlSet_shift_toBase.2 (hx' j)) _ _ 0).trans ?_
    have e : X.incl 1 (X.shift.shift.toBase m (levelMap f (m + 2) (x j))) =
        levelMap f 1 (E.shift.toBase m (E.incl (m + 1) (x j))) := by
      refine (levelMap_eq_of_toBase_eq ?_).symm
      change X.toBase 2 (X.shift.shift.toBase m (levelMap f (m + 2) (x j))) = _
      have e1 : X.toBase 2 (X.shift.shift.toBase m (levelMap f (m + 2) (x j))) = X.toBase (m + 2) (levelMap f (m + 2) (x j)) := by
        refine Eq.trans ?_ (X.shift_toBase (m + 1) _).symm
        exact congrArg (X.toBase 1) (X.shift.shift_toBase m _).symm
      rw [e1, hf.isSc1.isSc0.toBase_levelMap (hx j), ← E.shift_toBase]; rfl
    rw [map_zero]
    exact congrArg (fun ξ : X 1 => scDeriv (E := E.prod X) (F := Y) (U ×ˢ univ) (fun p => M p.1 p.2)
      ((E.shift.toBase m (E.incl (m + 1) (x j)), ξ) : (E.prod X) 1) ((E.toBase m (h j), 0) : (E.prod X) 0)) e

/-! ## 4. The estimates for `F = M f` -/

section Mul

variable {N : E 0 → Y 0 →L[ℝ] X 0} (hU : IsOpen U) (hM : IsFibreMap U M) (hN : IsFibreMap U N)
  (hNM : ∀ u ∈ U, ∀ ξ, N u (M u ξ) = ξ) (hMN : ∀ u ∈ U, ∀ ζ, M u (N u ζ) = ζ)
  {f : E 0 → X 0} (hf : IsScSmooth U f) {F : E 0 → Y 0} (hF : IsScSmooth U F) (hFf : ∀ p ∈ U, F p = M p (f p))

/-- Compositions of Fredholm operators are Fredholm operators. -/
private lemma isFredholm_comp {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂]
    [NormedSpace ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃] {S : V₁ →L[ℝ] V₂} {T : V₂ →L[ℝ] V₃} (hS : S.IsFredholm)
    (hT : T.IsFredholm) : (T.comp S).IsFredholm := by
  obtain ⟨T', h1, h2⟩ := hT.exists_isQuasiInverse
  obtain ⟨S', h3, h4⟩ := hS.exists_isQuasiInverse
  refine ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := S'.comp T') ⟨?_, ?_⟩
  · have k := LinearMap.FiniteRangeSetoid.equiv_comp_left (u' := (S' : V₂ →ₗ[ℝ] V₁))
      (LinearMap.FiniteRangeSetoid.equiv_comp_right (u := (S : V₁ →ₗ[ℝ] V₂)) h1)
    rw [LinearMap.id_comp] at k
    exact Setoid.trans k h3
  · have k := LinearMap.FiniteRangeSetoid.equiv_comp_left (u' := (T : V₂ →ₗ[ℝ] V₃))
      (LinearMap.FiniteRangeSetoid.equiv_comp_right (u := (T' : V₃ →ₗ[ℝ] V₂)) h4)
    rw [LinearMap.id_comp] at k
    exact Setoid.trans k h2

/-- Isomorphisms are Fredholm operators. -/
private lemma isFredholm_equiv {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂]
    [NormedSpace ℝ V₂] (Λ : V₁ ≃L[ℝ] V₂) : (Λ : V₁ →L[ℝ] V₂).IsFredholm := by
  refine ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := (Λ.symm : V₂ →L[ℝ] V₁)) ⟨?_, ?_⟩
  · have e : ((Λ.symm : V₂ →L[ℝ] V₁) : V₂ →ₗ[ℝ] V₁) ∘ₗ ((Λ : V₁ →L[ℝ] V₂) : V₁ →ₗ[ℝ] V₂) = LinearMap.id :=
      LinearMap.ext fun v => Λ.symm_apply_apply v
    change ((Λ.symm : V₂ →L[ℝ] V₁) : V₂ →ₗ[ℝ] V₁) ∘ₗ ((Λ : V₁ →L[ℝ] V₂) : V₁ →ₗ[ℝ] V₂) ≈ LinearMap.id
    rw [e]
  · have e : ((Λ : V₁ →L[ℝ] V₂) : V₁ →ₗ[ℝ] V₂) ∘ₗ ((Λ.symm : V₂ →L[ℝ] V₁) : V₂ →ₗ[ℝ] V₁) = LinearMap.id :=
      LinearMap.ext fun v => Λ.apply_symm_apply v
    change ((Λ : V₁ →L[ℝ] V₂) : V₁ →ₗ[ℝ] V₂) ∘ₗ ((Λ.symm : V₂ →L[ℝ] V₁) : V₂ →ₗ[ℝ] V₁) ≈ LinearMap.id
    rw [e]

/-- The inclusion of the first factor. -/
private def inlOp (E X : ScBanach) : ScOperator E (E.prod X) where
  lvl m := ContinuousLinearMap.inl ℝ (E m) (X m)
  incl_comm m x := by
    change ((E.incl m x, X.incl m 0) : E m × X m) = (E.incl m x, 0)
    rw [map_zero]

/-- The inclusion of the second factor. -/
private def inrOp (E X : ScBanach) : ScOperator X (E.prod X) where
  lvl m := ContinuousLinearMap.inr ℝ (E m) (X m)
  incl_comm m x := by
    change ((E.incl m 0, X.incl m x) : E m × X m) = (0, X.incl m x)
    rw [map_zero]

include hU hM in
/-- At a smooth point `M(x)` is an sc-operator. -/
theorem IsFibreMap.exists_scOperator {x : E 1} (hx : x ∈ E.lvlSet U 1) (hs : x ∈ E.smoothLvl 1) :
    ∃ T : ScOperator X Y, ∀ ξ, T 0 ξ = M (E.toBase 1 x) ξ := by
  have h1 : ((x, 0) : E 1 × X 1) ∈ (E.prod X).lvlSet (U ×ˢ univ) 1 := ⟨hx, mem_univ _⟩
  have h2 : ((x, 0) : E 1 × X 1) ∈ (E.prod X).smoothLvl 1 := by
    rw [ScBanach.prod_smoothLvl]
    refine ⟨hs, ?_⟩
    change X.toBase 1 0 ∈ X.smooth
    rw [map_zero]; exact X.smooth.zero_mem
  refine ⟨(derivOpAt (E := E.prod X) (F := Y) hM.smooth h1 h2).comp (inrOp E X), fun ξ => ?_⟩
  refine Eq.trans ?_ (hM.scDeriv_snd hU hx 0 ξ)
  exact congrArg (fun L : (E.prod X) 0 →L[ℝ] Y 0 => L ((0, ξ) : E 0 × X 0)) (derivOpAt_zero (E := E.prod X) (F := Y) hM.smooth h1 h2)

include hU hM hf hFf in
/-- **At a smooth point the term `(∂_h M)(x) f(x)` is an sc⁺-operator in `h`.** -/
theorem IsFibreMap.exists_scPlus {x : E 1} (hx : x ∈ E.lvlSet U 1) (hs : x ∈ E.smoothLvl 1) :
    ∃ S : ScPlus E Y, ∀ h, scDeriv U F x h = M (E.toBase 1 x) (scDeriv U f x h) + S.toScOperator 0 h := by
  obtain ⟨M₁, hM₁, hMM⟩ := hM.shift
  have hsm : f (E.toBase 1 x) ∈ X.smooth := by
    refine X.mem_smooth_iff.2 fun k => ?_
    obtain ⟨y, hy⟩ := E.mem_smooth_iff.1 hs k
    have hy' : y ∈ E.lvlSet U k := by rw [ScBanach.mem_lvlSet, hy]; exact hx
    exact ⟨levelMap f k y, by rw [hf.isSc1.isSc0.toBase_levelMap hy', hy]⟩
  obtain ⟨ξ, hξ⟩ := X.mem_smooth_iff.1 hsm 2
  have h1 : ((x, ξ) : E 1 × X 2) ∈ (E.prod X.shift).lvlSet (U ×ˢ univ) 1 := ⟨hx, mem_univ _⟩
  have h2 : ((x, ξ) : E 1 × X 2) ∈ (E.prod X.shift).smoothLvl 1 := by
    rw [ScBanach.prod_smoothLvl]
    refine ⟨hs, ?_⟩
    change ξ ∈ X.shift.smoothLvl 1
    rw [X.shift_smoothLvl]
    change X.toBase 2 ξ ∈ X.smooth
    rw [hξ]; exact hsm
  have h3 : levelMap f 1 x = X.incl 1 ξ := levelMap_eq_of_toBase_eq hξ
  refine ⟨(derivOpAt (E := E.prod X.shift) (F := Y.shift) hM₁ h1 h2).comp (inlOp E X.shift), fun h => ?_⟩
  rw [hM.scDeriv_mul hU hf hFf hx h, h3]
  congr 1
  have h4 := hM.toBase_scDeriv_shift hU hM₁ hMM hx ξ h 0
  rw [map_zero] at h4
  refine h4.symm.trans (congrArg (Y.toBase 1) ?_)
  exact (congrArg (fun L : (E.prod X.shift) 0 →L[ℝ] Y.shift 0 => L ((h, 0) : E 0 × X 1))
    (derivOpAt_zero (E := E.prod X.shift) (F := Y.shift) hM₁ h1 h2)).symm

include hU hM hN hNM hMN hFf in
/-- **The linearization of `F = M f` at a smooth point** is an sc-Fredholm operator if that of `f` is, and it has the same index. -/
theorem isScFredholm_fibreMul {x : E 1} (hx : x ∈ E.lvlSet U 1) (hs : x ∈ E.smoothLvl 1)
    (h : IsScFredholm (derivOpAt hf hx hs)) :
    IsScFredholm (derivOpAt hF hx hs) ∧ scIndex (derivOpAt hF hx hs) = scIndex (derivOpAt hf hx hs) := by
  obtain ⟨S, hS⟩ := hM.exists_scPlus hU hf hFf hx hs
  obtain ⟨A, hA⟩ := hM.exists_scOperator hU hx hs
  obtain ⟨B, hB⟩ := hN.exists_scOperator hU hx hs
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ScOperator Y.shift X.shift, ∀ ζ, X.toBase 1 (B₁ 0 ζ) = B 0 (Y.toBase 1 ζ) :=
    ⟨⟨fun m => B (m + 1), fun m ζ => B.incl_comm (m + 1) ζ⟩, fun ζ => B.toBase_comm 1 ζ⟩
  have hx' : E.toBase 1 x ∈ U := hx
  let S' : ScPlus E X := B₁.comp S
  have k1 := proposition_1_1_11_preprint h S'
  have k2 := proposition_1_1_11_index h S'
  have hBA : ∀ ξ, B 0 (A 0 ξ) = ξ := fun ξ => by rw [hB, hA]; exact hNM _ hx' ξ
  have hAB : ∀ ζ, A 0 (B 0 ζ) = ζ := fun ζ => by rw [hB, hA]; exact hMN _ hx' ζ
  have e : ∀ v, derivOpAt hF hx hs 0 v = A 0 ((derivOpAt hf hx hs + S'.toScOperator) 0 v) := fun v => by
    rw [ScOperator.add_apply, map_add, derivOpAt_zero, derivOpAt_zero, hS v, hA]
    congr 1
    refine ((congrArg (A 0) (hB₁ (S 0 v))).trans (hAB _)).symm
  let Λ : X 0 ≃L[ℝ] Y 0 := ContinuousLinearEquiv.equivOfInverse (A 0) (B 0) hBA hAB
  have hΛ : (Λ : X 0 →L[ℝ] Y 0).IsFredholm := isFredholm_equiv Λ
  have hT := isScFredholm_iff.1 k1
  have e' : derivOpAt hF hx hs 0 = (Λ : X 0 →L[ℝ] Y 0).comp ((derivOpAt hf hx hs + S'.toScOperator) 0) :=
    ContinuousLinearMap.ext e
  refine ⟨isScFredholm_iff.2 ⟨by rw [e']; exact isFredholm_comp hT.1 hΛ, fun m v hv => hT.2 m v ?_⟩, ?_⟩
  · obtain ⟨w, hw⟩ := hv
    refine ⟨B m w, ?_⟩
    rw [B.toBase_comm, hw, e v, hBA]
  · rw [← k2, scIndex_eq_fredholmIndex, scIndex_eq_fredholmIndex, e', fredholmIndex_comp_eq hT.1 hΛ,
      show fredholmIndex (Λ : X 0 →L[ℝ] Y 0) = 0 from linIndex_equiv Λ.toLinearEquiv, add_zero]

/-! ## 5. The compactness property -/

private lemma toBase_levelDeriv_mul (hU : IsOpen U) (hM : IsFibreMap U M) (hf : IsScSmooth U f)
    (hF : IsScSmooth U F) (hFf : ∀ p ∈ U, F p = M p (f p)) (m : ℕ) {x : E (m + 1)} (hx : x ∈ E.lvlSet U (m + 1)) (h : E m) :
    Y.toBase m (levelDeriv (scDeriv U F) m x h) =
      M (E.toBase (m + 1) x) (X.toBase m (levelDeriv (scDeriv U f) m x h)) +
      scDeriv (E := E.prod X) (F := Y) (U ×ˢ univ) (fun p => M p.1 p.2)
        ((E.shift.toBase m x, levelMap f 1 (E.shift.toBase m x)) : (E.prod X) 1) ((E.toBase m h, 0) : (E.prod X) 0) := by
  rw [hF.isSc1.isSc1With_scDeriv.toBase_levelDeriv hx, hf.isSc1.isSc1With_scDeriv.toBase_levelDeriv hx,
    hM.scDeriv_mul hU hf hFf (E.mem_lvlSet_shift_toBase.2 hx), ← E.shift_toBase]

/-- **Convergence in a finite-dimensional space of smooth points** is convergence on every level. -/
theorem exists_lift_of_tendsto {S : Submodule ℝ (E 0)} [FiniteDimensional ℝ S] (hS : S ≤ E.smooth) (m : ℕ)
    {p : ℕ → E (m + 1)} {p₀ : E m} (hp : ∀ j, E.toBase (m + 1) (p j) ∈ S)
    (hlim : Tendsto (fun j => E.incl m (p j)) atTop (𝓝 p₀)) :
    ∃ (q : ℕ → E (m + 2)) (q₀ : E (m + 2)), Tendsto q atTop (𝓝 q₀) ∧ (∀ j, E.incl (m + 1) (q j) = p j) ∧
      E.toBase (m + 2) q₀ = E.toBase m p₀ := by
  have h1 : Tendsto (fun j => E.toBase (m + 1) (p j)) atTop (𝓝 (E.toBase m p₀)) :=
    ((E.toBase m).continuous.tendsto _).comp hlim
  have h2 : E.toBase m p₀ ∈ S := S.closed_of_finiteDimensional.mem_of_tendsto h1 (Eventually.of_forall hp)
  have h3 : Tendsto (fun j => (⟨E.toBase (m + 1) (p j), hp j⟩ : S)) atTop (𝓝 ⟨E.toBase m p₀, h2⟩) :=
    tendsto_subtype_rng.2 h1
  refine ⟨fun j => ScBanach.liftB hS (m + 2) ⟨_, hp j⟩, ScBanach.liftB hS (m + 2) ⟨_, h2⟩,
    ((ScBanach.liftB hS (m + 2)).continuous.tendsto _).comp h3, fun j => ?_, ScBanach.toBase_liftB hS _ _⟩
  exact E.toBase_injective (m + 1) (by rw [← E.toBase_succ, ScBanach.toBase_liftB])

include hU hM hN hNM hF hf hFf in
/-- **The compactness property of `F = M f`** follows from that of `f`. -/
theorem hasCompactLinearizations_fibreMul {A H : Submodule ℝ (E 0)} [FiniteDimensional ℝ A] (hA : A ≤ E.smooth)
    (h : HasCompactLinearizations U f A H) : HasCompactLinearizations U F A H := by
  intro K hK hKH hKs m p p₀ w y z hp hp₀ hlim hw hwb hT hy hz
  have := hK
  obtain ⟨q, q₀, hq, hqp, hq₀⟩ := exists_lift_of_tendsto (S := A ⊔ K) (sup_le hA hKs) m (fun j => (hp j).1) hlim
  have hqU : ∀ j, q j ∈ E.lvlSet U (m + 2) := fun j => by
    have := (hp j).2; rw [← hqp j] at this; exact this
  have hq₀U : q₀ ∈ E.lvlSet U (m + 2) := by rw [ScBanach.mem_lvlSet, hq₀]; exact hp₀
  have hplim : Tendsto p atTop (𝓝 (E.incl (m + 1) q₀)) := by
    refine (((E.incl (m + 1)).continuous.tendsto _).comp hq).congr fun j => hqp j
  obtain ⟨R, hR⟩ := hwb
  obtain ⟨r, C, hr, hr'⟩ := hM.exists_seq_remainder hU hf m hqU hq₀U hq hR
  obtain ⟨B, B₁, C', hC', hB, hB1, hB2⟩ := hN.exists_seq_ops hU m (fun j => (hp j).2) (x₀ := E.incl (m + 1) q₀) hq₀U hplim
  obtain ⟨Z, hZ⟩ := hz
  refine h K hK hKH hKs m p p₀ w (fun j => B j (y j)) (fun j => B₁ j (z j - r j)) hp hp₀ hlim hw ⟨R, hR⟩ (fun j => ?_) ?_
    ⟨C' * (Z + C), fun j => ?_⟩
  · apply X.toBase_injective m
    have hu : E.toBase (m + 1) (p j) ∈ U := (hp j).2
    have e1 := toBase_levelDeriv_mul hU hM hf hF hFf m (hp j).2 (w j)
    have e2 := hr' j
    rw [hqp j] at e2
    rw [← e2, hT j, map_add] at e1
    have e3 : X.toBase m (X.incl m (B₁ j (z j - r j))) = N (E.toBase (m + 1) (p j)) (Y.toBase (m + 1) (z j) - Y.toBase (m + 1) (r j)) := by
      refine (hB2 j _).trans ?_
      rw [map_sub]
    rw [map_add, e3, hB1, ← map_add]
    have e4 : Y.toBase m (y j) + (Y.toBase (m + 1) (z j) - Y.toBase (m + 1) (r j)) =
        M (E.toBase (m + 1) (p j)) (X.toBase m (levelDeriv (scDeriv U f) m (p j) (w j))) := by
      rw [← add_sub_assoc]
      exact sub_eq_of_eq_add e1
    rw [e4, hNM _ hu]
  · refine squeeze_zero_norm (a := fun j => C' * ‖y j‖) (fun j => ?_) ?_
    · exact ((B j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB j).1 (norm_nonneg _))
    · have := hy.norm.const_mul C'
      rwa [norm_zero, mul_zero] at this
  · refine ((B₁ j).le_opNorm _).trans (mul_le_mul (hB j).2 ?_ (norm_nonneg _) hC')
    exact (norm_sub_le _ _).trans (add_le_add (hZ j) (hr j))

end Mul

end GWMemoir.General
