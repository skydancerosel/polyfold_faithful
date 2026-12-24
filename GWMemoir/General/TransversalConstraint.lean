import GWMemoir.General.SobolevEvaluation
import GWMemoir.General.SectionConstraints
import GWMemoir.General.TransversalDisc
import GWMemoir.Recollections

/-!
# The transversal constraint construction: Proposition 2.54

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, pp. 55–56.  Let `f` be a
`C¹` map on a disc with `f(0) = 0`, `Tf(0)` injective, and `H` a complement of the image of
`Tf(0)`.  The maps `v` which are `C¹`-close to `f` meet `H` in exactly one point `v(z_v)` with `z_v`
near `0`, transversally, and `v ↦ z_v` is sc-smooth on `E = H³(D)` with the levels
`E_m = H^{3+m}(D)`.  As in the memoir the only property of the spaces `E_m` that is used is
`E_m → C^{m+1}`, in the form: `(v, z) ↦ v(z)` is of class `C^{m+1}` on `E_m × D`.

* **`contDiffAt_zero_of_unique`**: the implicit function theorem for a function given as the unique
  zero.
* `isScSmooth_of_contDiffOn`: a map to a finite-dimensional space which is of class `C^{m+1}` on
  every level `m` is sc-smooth (Proposition 2.53).
* `isScSmooth_zero`: the zeros of a family `Φ(v, ·)` which is of class `C^{m+1}` on level `m`.
* **`memoir_proposition_2_54`**: Proposition 2.54, for families `v ↦ Φ(v, ·)` of maps, and the
  sc-smoothness of `v ↦ v(z_v)` (p. 56).

The application to the sections along `u : S → Q` is in `TransversalSections.lean`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

/-! ## 1. Zeros which depend on a parameter -/

/-- **The implicit function theorem for unique zeros.**  Let `Φ(v, β v) = 0`, let `β v` be the only
zero of `Φ(v, ·)` in a neighbourhood of `β v₀`, and let the partial derivative of `Φ` at
`(v₀, β v₀)` in the second variable be invertible.  Then `β` is as smooth as `Φ`. -/
theorem contDiffAt_zero_of_unique {P F F' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {n : WithTop ℕ∞} (hn : n ≠ 0)
    {Φ : P × F → F'} {β : P → F} {v₀ : P} (hΦ : ContDiffAt ℝ n Φ (v₀, β v₀))
    (e : F ≃L[ℝ] F') (he : ∀ z, e z = fderiv ℝ Φ (v₀, β v₀) (0, z)) (h0 : Φ (v₀, β v₀) = 0)
    {U : Set F} (hU : U ∈ 𝓝 (β v₀)) (hβ : ∀ᶠ v in 𝓝 v₀, ∀ z ∈ U, Φ (v, z) = 0 → z = β v) :
    ContDiffAt ℝ n β v₀ := by
  let D := fderiv ℝ Φ (v₀, β v₀)
  let T : (P × F) ≃L[ℝ] P × F' := (ContinuousLinearEquiv.refl ℝ P).skewProd e
    (D.comp (ContinuousLinearMap.inl ℝ P F))
  let Ψ : P × F → P × F' := fun x => (x.1, Φ x)
  have hΨ : ContDiffAt ℝ n Ψ (v₀, β v₀) := contDiffAt_fst.prodMk hΦ
  have hT : HasFDerivAt Ψ (T : (P × F) →L[ℝ] P × F') (v₀, β v₀) := by
    have h1 := hasFDerivAt_fst.prodMk (hΦ.differentiableAt hn).hasFDerivAt
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun x => Prod.ext rfl ?_)
    change D x = e x.2 + D (x.1, 0)
    rw [he, ← map_add]
    congr 1
    ext <;> simp
  let g := hΨ.localInverse hT hn
  have hs := hΨ.hasStrictFDerivAt' hT hn
  have hΨ0 : Ψ (v₀, β v₀) = (v₀, 0) := Prod.ext rfl h0
  have hg : ContDiffAt ℝ n g (v₀, 0) := hΨ0 ▸ hΨ.to_localInverse hT hn
  have hg0 : g (v₀, 0) = (v₀, β v₀) := hΨ0 ▸ hΨ.localInverse_apply_image hT hn
  have hr : ∀ᶠ y in 𝓝 (v₀, (0 : F')), Ψ (g y) = y := hΨ0 ▸ hs.eventually_right_inverse
  have hi : ContDiffAt ℝ n (fun v : P => (v, (0 : F'))) v₀ := contDiffAt_id.prodMk contDiffAt_const
  have hz : ContDiffAt ℝ n (fun v => (g (v, 0)).2) v₀ := contDiffAt_snd.comp v₀ (hg.comp v₀ hi)
  refine hz.congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ v in 𝓝 v₀, (g (v, 0)).2 ∈ U := hz.continuousAt.preimage_mem_nhds (by
    rw [hg0]; exact hU)
  filter_upwards [h1, hβ, hi.continuousAt.eventually hr] with v h2 h3 h4
  have h5 : (g (v, 0)).1 = v := congrArg Prod.fst h4
  have h6 : Φ (g (v, 0)) = 0 := congrArg Prod.snd h4
  have h7 : (v, (g (v, 0)).2) = g (v, 0) := Prod.ext h5.symm rfl
  exact (h3 _ h2 ((congrArg Φ h7).trans h6)).symm

/-! ## 2. Sc-smoothness -/

section ScSmooth

variable {𝓔 : ScBanach}

/-- **Proposition 2.53 for finite-dimensional targets**: a map on an open set which is of class
`C^{m+1}` on every level `m` is sc-smooth. -/
theorem isScSmooth_of_contDiffOn {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {O : Set (𝓔 0)} (hO : IsOpen O) {g : 𝓔 0 → V}
    (hg : ∀ m : ℕ, ContDiffOn ℝ (m + 1) (fun v : 𝓔 m => g (𝓔.toBase m v)) (𝓔.toBase m ⁻¹' O)) :
    IsScSmooth (E := 𝓔) (F := ScBanach.const V) O g := by
  have hdom : IsScDomain 𝓔 O := (show IsRelOpenInQuadrant 𝓔 univ O from
    ⟨isPartialQuadrant_univ 𝓔, O, hO, (inter_univ _).symm⟩).isScDomain
  have hl : ∀ m, (levelMap (E := 𝓔) (F := ScBanach.const V) g m) =
      fun v : 𝓔 m => g (𝓔.toBase m v) := fun m => funext fun v => by
    have h1 : g (𝓔.toBase m v) ∈ range ((ScBanach.const V).toBase m) :=
      ⟨g (𝓔.toBase m v), ScBanach.const_toBase V m _⟩
    exact (ScBanach.const_toBase V m _).symm.trans (toBase_levelMap h1)
  refine memoir_proposition_2_53 hdom ⟨fun m x _ => ?_, fun m => ?_⟩ fun m k => ?_
  · exact ⟨g (𝓔.toBase m x), ScBanach.const_toBase V m _⟩
  · rw [hl]; exact (hg m).continuousOn
  · rw [hl]
    have h1 : (fun v : 𝓔 m => g (𝓔.toBase m v)) ∘ 𝓔.inclK m k =
        fun v : 𝓔 (m + k) => g (𝓔.toBase (m + k) v) := funext fun v => by
      rw [comp_apply, 𝓔.toBase_inclK]
    rw [h1]
    refine (hg (m + k)).of_le ?_
    have h2 : k + 1 ≤ m + k + 1 := by omega
    exact_mod_cast h2

variable {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']

/-- The zeros of a family of maps which is of class `C^{m+1}` on level `m`, on the levels. -/
theorem contDiffOn_zero {O : Set (𝓔 0)} (hO : IsOpen O) {B : Set F} (hB : IsOpen B)
    {Φ : 𝓔 0 × F → F'}
    (hΦ : ∀ m : ℕ, ContDiffOn ℝ (m + 1) (fun x : 𝓔 m × F => Φ (𝓔.toBase m x.1, x.2))
      ((𝓔.toBase m ⁻¹' O) ×ˢ B))
    {β : 𝓔 0 → F} (hβ : ∀ v ∈ O, β v ∈ B ∧ Φ (v, β v) = 0)
    (huniq : ∀ v ∈ O, ∀ z ∈ B, Φ (v, z) = 0 → z = β v)
    (hbij : ∀ v ∈ O, Bijective (fderiv ℝ (fun z => Φ (v, z)) (β v))) (m : ℕ) :
    ContDiffOn ℝ (m + 1) (fun v : 𝓔 m => β (𝓔.toBase m v)) (𝓔.toBase m ⁻¹' O) := by
  intro v hv
  have hOm : IsOpen (𝓔.toBase m ⁻¹' O) := hO.preimage (𝓔.toBase m).continuous
  have h1 : ContDiffAt ℝ (m + 1) (fun x : 𝓔 m × F => Φ (𝓔.toBase m x.1, x.2))
      (v, β (𝓔.toBase m v)) :=
    (hΦ m).contDiffAt ((hOm.prod hB).mem_nhds ⟨hv, (hβ _ hv).1⟩)
  have h2 : ∀ z, fderiv ℝ (fun z => Φ (𝓔.toBase m v, z)) (β (𝓔.toBase m v)) z =
      fderiv ℝ (fun x : 𝓔 m × F => Φ (𝓔.toBase m x.1, x.2)) (v, β (𝓔.toBase m v)) (0, z) := by
    intro z
    have h3 : HasFDerivAt (fun z : F => (v, z)) (ContinuousLinearMap.inr ℝ (𝓔 m) F)
        (β (𝓔.toBase m v)) := (hasFDerivAt_const v _).prodMk (hasFDerivAt_id _)
    have h4 := ((h1.differentiableAt (by simp)).hasFDerivAt).comp (β (𝓔.toBase m v)) h3
    exact congrArg (fun T : F →L[ℝ] F' => T z) h4.fderiv
  let e : F ≃L[ℝ] F' := (LinearEquiv.ofBijective
    (fderiv ℝ (fun z => Φ (𝓔.toBase m v, z)) (β (𝓔.toBase m v)) : F →ₗ[ℝ] F')
    (hbij _ hv)).toContinuousLinearEquiv
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  refine (contDiffAt_zero_of_unique (n := m + 1) (v₀ := v)
    (Φ := fun x : 𝓔 m × F => Φ (𝓔.toBase m x.1, x.2)) (β := fun v => β (𝓔.toBase m v))
    (by simp) h1 e (fun z => h2 z) (hβ _ hv).2
    (hB.mem_nhds (hβ _ hv).1) ?_).contDiffWithinAt
  filter_upwards [hOm.mem_nhds hv] with w hw z hz h
  exact huniq _ hw z hz h

/-- The unique zero depends sc-smoothly on the parameter. -/
theorem isScSmooth_zero {O : Set (𝓔 0)} (hO : IsOpen O) {B : Set F} (hB : IsOpen B)
    {Φ : 𝓔 0 × F → F'}
    (hΦ : ∀ m : ℕ, ContDiffOn ℝ (m + 1) (fun x : 𝓔 m × F => Φ (𝓔.toBase m x.1, x.2))
      ((𝓔.toBase m ⁻¹' O) ×ˢ B))
    {β : 𝓔 0 → F} (hβ : ∀ v ∈ O, β v ∈ B ∧ Φ (v, β v) = 0)
    (huniq : ∀ v ∈ O, ∀ z ∈ B, Φ (v, z) = 0 → z = β v)
    (hbij : ∀ v ∈ O, Bijective (fderiv ℝ (fun z => Φ (v, z)) (β v))) :
    IsScSmooth (E := 𝓔) (F := ScBanach.const F) O β :=
  isScSmooth_of_contDiffOn hO (contDiffOn_zero hO hB hΦ hβ huniq hbij)

end ScSmooth

/-! ## 3. Proposition 2.54 -/

section Proposition

variable {𝓔 : ScBanach} {F V : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The parameters `v ∈ W` for which `Φ(v, ·)` is `ε`-close to `f` in `C¹` on the closed disc of
radius `r`. -/
def nearC1 (W : Set (𝓔 0)) (Φ : 𝓔 0 × F → V) (f : F → V) (r ε : ℝ) : Set (𝓔 0) :=
  {v | v ∈ W ∧ ∀ y ∈ closedBall (0 : F) r, ‖Φ (v, y) - f y‖ < ε ∧
    ‖fderiv ℝ (fun z => Φ (v, z)) y - fderiv ℝ f y‖ < ε}

/-- The partial derivative of a family which is `C¹` on level `0` is jointly continuous. -/
lemma continuousOn_partial {W : Set (𝓔 0)} (hW : IsOpen W) {B : Set F} (hB : IsOpen B)
    {Φ : 𝓔 0 × F → V} (hΦ : ContDiffOn ℝ 1 Φ (W ×ˢ B)) :
    ContinuousOn (fun x : 𝓔 0 × F => fderiv ℝ (fun z => Φ (x.1, z)) x.2) (W ×ˢ B) := by
  have h1 : ContinuousOn (fun x => (fderiv ℝ Φ x).comp (ContinuousLinearMap.inr ℝ (𝓔 0) F))
      (W ×ˢ B) := (hΦ.continuousOn_fderiv_of_isOpen (hW.prod hB) le_rfl).clm_comp continuousOn_const
  refine h1.congr fun x hx => ?_
  have h2 : HasFDerivAt Φ (fderiv ℝ Φ (x.1, x.2)) (x.1, x.2) :=
    ((hΦ.contDiffAt ((hW.prod hB).mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have h3 : HasFDerivAt (fun z : F => (x.1, z)) (ContinuousLinearMap.inr ℝ (𝓔 0) F) x.2 :=
    (hasFDerivAt_const x.1 _).prodMk (hasFDerivAt_id _)
  exact (h2.comp x.2 h3).fderiv

/-- `C¹`-closeness on a compact disc is an open condition. -/
theorem isOpen_nearC1 {W : Set (𝓔 0)} (hW : IsOpen W) {B : Set F} (hB : IsOpen B)
    {Φ : 𝓔 0 × F → V} (hΦ : ContDiffOn ℝ 1 Φ (W ×ˢ B)) {f : F → V} {r ε : ℝ}
    (hr : closedBall (0 : F) r ⊆ B) (hf : ∀ y ∈ closedBall (0 : F) r, ContDiffAt ℝ 1 f y) :
    IsOpen (nearC1 W Φ f r ε) := by
  rw [isOpen_iff_mem_nhds]
  rintro v ⟨hv, h⟩
  have h1 : ∀ y ∈ closedBall (0 : F) r, ∀ᶠ x : 𝓔 0 × F in 𝓝 (v, y),
      ‖Φ x - f x.2‖ < ε ∧ ‖fderiv ℝ (fun z => Φ (x.1, z)) x.2 - fderiv ℝ f x.2‖ < ε := by
    intro y hy
    have hn := (hW.prod hB).mem_nhds (⟨hv, hr hy⟩ : (v, y) ∈ W ×ˢ B)
    have h2 : ContinuousAt (fun x : 𝓔 0 × F => ‖Φ x - f x.2‖) (v, y) :=
      ((hΦ.continuousOn.continuousAt hn).sub
        ((hf y hy).continuousAt.comp (f := fun x : 𝓔 0 × F => x.2) (x := (v, y))
          continuousAt_snd)).norm
    have h3 : ContinuousAt (fun x : 𝓔 0 × F =>
        ‖fderiv ℝ (fun z => Φ (x.1, z)) x.2 - fderiv ℝ f x.2‖) (v, y) :=
      (((continuousOn_partial hW hB hΦ).continuousAt hn).sub
        (((hf y hy).continuousAt_fderiv one_ne_zero).comp (f := fun x : 𝓔 0 × F => x.2)
          (x := (v, y)) continuousAt_snd)).norm
    exact (h2.eventually (gt_mem_nhds (h y hy).1)).and (h3.eventually (gt_mem_nhds (h y hy).2))
  have h4 := (isCompact_closedBall (0 : F) r).eventually_forall_of_forall_eventually
    (x₀ := v) (P := fun v y => ‖Φ (v, y) - f y‖ < ε ∧
      ‖fderiv ℝ (fun z => Φ (v, z)) y - fderiv ℝ f y‖ < ε) h1
  filter_upwards [hW.mem_nhds hv, h4] with w hw1 hw2
  exact ⟨hw1, hw2⟩

/-- **Memoir Proposition 2.54.**  Let `f` be of class `C¹` at `0` with `f(0) = 0`, `Tf(0)` injective
and `H` a complement of the image of `Tf(0)`, and let `Φ(v, ·)`, `v ∈ W`, be a family of maps on
the disc of radius `R` such that `(v, z) ↦ Φ(v, z)` is of class `C^{m+1}` on level `m`.  For every
sufficiently small `r` and `0 < r' < r` there is an open `C¹`-neighbourhood `O` of `f` in `W` such
that for `v ∈ O`:

* `Φ(v, ·)⁻¹(H)` consists of exactly one point `z_v` in the closed disc of radius `r`, and
  `|z_v| < r'`; the map `Φ(v, ·)` is injective on this disc and transversal to `H`;
* the maps `v ↦ z_v` and `v ↦ Φ(v, z_v) ∈ H` are sc-smooth on `O`. -/
theorem memoir_proposition_2_54 {W : Set (𝓔 0)} (hW : IsOpen W) {R : ℝ} (hR : 0 < R)
    {Φ : 𝓔 0 × F → V}
    (hΦ : ∀ m : ℕ, ContDiffOn ℝ (m + 1) (fun x : 𝓔 m × F => Φ (𝓔.toBase m x.1, x.2))
      ((𝓔.toBase m ⁻¹' W) ×ˢ ball 0 R))
    {f : F → V} (hf : ContDiffAt ℝ 1 f 0) (h0 : f 0 = 0) (hinj : Injective (fderiv ℝ f 0))
    {H : Submodule ℝ V} (hH : IsCompl (LinearMap.range (fderiv ℝ f 0 : F →ₗ[ℝ] V)) H) :
    ∃ r₀ > 0, r₀ < R ∧ ∀ r, 0 < r → r ≤ r₀ → ∀ r', 0 < r' → r' < r → ∃ ε > 0,
      IsOpen (nearC1 W Φ f r ε) ∧ ∃ β : 𝓔 0 → F,
        (∀ v ∈ nearC1 W Φ f r ε, IsTransversalDisc (fun z => Φ (v, z)) H r ∧ β v ∈ ball 0 r' ∧
          Φ (v, β v) ∈ H ∧ ∀ y ∈ closedBall (0 : F) r, Φ (v, y) ∈ H → y = β v) ∧
        IsScSmooth (E := 𝓔) (F := ScBanach.const F) (nearC1 W Φ f r ε) β ∧
        IsScSmooth (E := 𝓔) (F := ScBanach.const V) (nearC1 W Φ f r ε) fun v => Φ (v, β v) := by
  obtain ⟨r₁, hr₁, hf₁, hkey⟩ := exists_transversal_radius hf h0 hinj hH
  refine ⟨min r₁ (R / 2), lt_min hr₁ (half_pos hR),
    (min_le_right _ _).trans_lt (half_lt_self hR), fun r hr hr0 r' hr' hrr => ?_⟩
  have hrr₁ : r ≤ r₁ := hr0.trans (min_le_left _ _)
  have hrR : r < R := (hr0.trans (min_le_right _ _)).trans_lt (half_lt_self hR)
  obtain ⟨-, -, h1⟩ := hkey r hr hrr₁
  obtain ⟨ε, hε, h2⟩ := h1 r' hr' hrr
  have hB : closedBall (0 : F) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have hΦ0 : ContDiffOn ℝ 1 Φ (W ×ˢ ball 0 R) := by
    have h3 := hΦ 0
    rw [Nat.cast_zero, zero_add] at h3
    exact h3
  have hO : IsOpen (nearC1 W Φ f r ε) := isOpen_nearC1 hW isOpen_ball hΦ0 hB
    fun y hy => hf₁ y (closedBall_subset_closedBall hrr₁ hy)
  have hdiff : ∀ v ∈ W, ∀ y ∈ closedBall (0 : F) r, DifferentiableAt ℝ (fun z => Φ (v, z)) y :=
    fun v hv y hy => ((hΦ0.contDiffAt ((hW.prod isOpen_ball).mem_nhds
      (⟨hv, hB hy⟩ : (v, y) ∈ W ×ˢ ball 0 R))).differentiableAt one_ne_zero).comp y
      ((differentiableAt_const v).prodMk differentiableAt_id)
  have h3 : ∀ v : 𝓔 0, ∃ z : F, v ∈ nearC1 W Φ f r ε →
      IsTransversalDisc (fun z => Φ (v, z)) H r ∧ z ∈ ball 0 r' ∧ Φ (v, z) ∈ H ∧
        ∀ y ∈ closedBall (0 : F) r, Φ (v, y) ∈ H → y = z := by
    intro v
    by_cases hv : v ∈ nearC1 W Φ f r ε
    · obtain ⟨h4, z, h5, h6, h7⟩ := h2 (fun z => Φ (v, z)) fun y hy =>
        ⟨hdiff v hv.1 y hy, (hv.2 y hy).1.le, (hv.2 y hy).2.le⟩
      exact ⟨z, fun _ => ⟨h4, h5, h6, h7⟩⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose β hβ using h3
  -- the projection along `H`
  obtain ⟨C, hC⟩ := H.exists_isCompl
  obtain ⟨P, hP, hPs⟩ : ∃ P : V →L[ℝ] C, (∀ w, P w = 0 ↔ w ∈ H) ∧ Surjective P := by
    refine ⟨LinearMap.toContinuousLinearMap (Submodule.projectionOnto C H hC.symm), fun w => ?_,
      fun c => ⟨c, Submodule.projectionOnto_apply_left hC.symm c⟩⟩
    exact Submodule.projectionOnto_apply_eq_zero_iff hC.symm
  have hsub : ball (0 : F) r' ⊆ closedBall 0 r :=
    (ball_subset_ball hrr.le).trans ball_subset_closedBall
  have hr'R : ball (0 : F) r' ⊆ ball 0 R := hsub.trans hB
  have hzero : ∀ m : ℕ, ContDiffOn ℝ (m + 1) (fun v : 𝓔 m => β (𝓔.toBase m v))
      (𝓔.toBase m ⁻¹' nearC1 W Φ f r ε) := by
    refine contDiffOn_zero (Φ := fun x => P (Φ x)) hO (isOpen_ball (x := (0 : F)) (ε := r'))
      (fun m => ?_) (fun v hv => ⟨(hβ v hv).2.1, (hP _).2 (hβ v hv).2.2.1⟩)
      (fun v hv z hz h => (hβ v hv).2.2.2 z (hsub hz) ((hP _).1 h)) fun v hv => ?_
    · exact P.contDiff.comp_contDiffOn ((hΦ m).mono (prod_mono (fun v hv => hv.1) hr'R))
    · have hz := hsub (hβ v hv).2.1
      have h4 : fderiv ℝ (fun z => P (Φ (v, z))) (β v) =
          P.comp (fderiv ℝ (fun z => Φ (v, z)) (β v)) :=
        (P.hasFDerivAt.comp (β v) (hdiff v hv.1 _ hz).hasFDerivAt).fderiv
      rw [h4]
      have h5 := (hβ v hv).1.transversal _ hz
      have h6 := (hβ v hv).1.immersion _ hz
      constructor
      · refine (injective_iff_map_eq_zero _).2 fun x hx => h6 ?_
        rw [map_zero]
        exact Submodule.disjoint_def.1 h5.disjoint _ ⟨x, rfl⟩ ((hP _).1 hx)
      · intro q
        obtain ⟨w, rfl⟩ := hPs q
        obtain ⟨a, ⟨x, hx⟩, b, hb, hab⟩ := Submodule.mem_sup.1
          (h5.codisjoint.eq_top ▸ Submodule.mem_top : w ∈ _)
        refine ⟨x, ?_⟩
        have h7 : P w = P a := by rw [← hab, map_add, (hP b).2 hb, add_zero]
        exact (congrArg P hx).trans h7.symm
  refine ⟨ε, hε, hO, β, hβ, isScSmooth_of_contDiffOn hO hzero, isScSmooth_of_contDiffOn hO
    fun m => ?_⟩
  exact (hΦ m).comp (contDiffOn_id.prodMk (hzero m)) fun v hv =>
    ⟨hv.1, hr'R (hβ _ hv).2.1⟩

end Proposition

end GWMemoir.General
