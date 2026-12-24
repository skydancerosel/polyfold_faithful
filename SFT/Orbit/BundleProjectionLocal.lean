import SFT.Orbit.ComplexEmbedding
import SFT.Orbit.CauchyRiemannLocal
import SFT.Orbit.CutoffGlue

/-!
# The projection onto the pull-back bundle, on the half-cylinders

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), §3.7; the local statement in blueprint 14.6.

Let `P : ℝ^ι → End((ℝ × ℝ^ι) ⊗ ℂ)` be smooth, for example the extended projection of `SFT.exists_projection`, and let `q̄ : M × ℝ → ℝ^ι`
be a smooth family of loops, `1`-periodic in `t`, with parameters in a finite-dimensional space `M`.  At a periodic orbit
`q̄((c, m), t) = γ(kt + m)`.  Then

  `(p, h, ξ) ↦ P(q̄(p, t) + h(s, t)) ξ(s, t)`

is sc-smooth, and `C^∞` on every level, for `h ∈ H^{3+m,δ_m}` and `ξ ∈ H^{2+m+i,δ_{m+i}}`, `i = 0, 1`.

* `CxI ι`: the index set of the real coordinates of `(ℝ × ℝ^ι) ⊗ ℂ = ℂ^{1+N}`; `cxE`: the coordinates; `cxEntry`: the matrix of an
  endomorphism.
* **`projection_zero`**, **`projection_one`**: the statement on `I × S¹` for `i = 0`, `i = 1`; `I = (0,∞)` and `I = (-∞,0)` are the two
  half-cylinders.
* **`projection_pair_zero`**, **`projection_pair_one`**: the statement for pairs on the two half-cylinders, with the two loops
  `q̄^x`, `q̄^y` depending on common parameters, in the spaces `pairSc` of `SFT.Orbit.GluedBundle`.
* `contDiff_orbit_loop`, `periodic_orbit_loop`: the loops `q̄(p, t) = γ̂(kt + m(p))` of a periodic orbit.
* **`exists_projection_orbit`**: both statements for the projection `P` onto the image of the embedding `SFT.embC` of `T(ℝ × Q)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Manifold
open Set Function Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg

noncomputable section

namespace SFT.Orbit

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {ι : Type} [Fintype ι]

/-! ## 1. Coordinates -/

/-- The real coordinates of `(ℝ × ℝ^ι) ⊗ ℂ`: `inl` for the real and `inr` for the imaginary parts. -/
abbrev CxI (ι : Type) : Type := Option ι ⊕ Option ι

/-- The coordinates of `(ℝ × ℝ^ι) ⊗ ℂ`. -/
def cxE (ι : Type) [Fintype ι] : (CxI ι → ℝ) ≃L[ℝ] Cx (ι → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (vecE ι fun o => x (Sum.inl o), vecE ι fun o => x (Sum.inr o))
      invFun := fun z => Sum.elim ((vecE ι).symm z.1) ((vecE ι).symm z.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by
        funext o
        cases o with
        | inl o => exact congrFun ((vecE ι).symm_apply_apply fun o => x (Sum.inl o)) o
        | inr o => exact congrFun ((vecE ι).symm_apply_apply fun o => x (Sum.inr o)) o
      right_inv := fun z => Prod.ext ((vecE ι).apply_symm_apply z.1) ((vecE ι).apply_symm_apply z.2) }

variable [DecidableEq ι]

/-- The matrix of an endomorphism of `(ℝ × ℝ^ι) ⊗ ℂ`. -/
def cxEntry (A : Cx (ι → ℝ) →L[ℝ] Cx (ι → ℝ)) (i j : CxI ι) : ℝ := (cxE ι).symm (A (cxE ι (Pi.single j 1))) i

theorem cxEntry_sum (A : Cx (ι → ℝ) →L[ℝ] Cx (ι → ℝ)) (x : CxI ι → ℝ) (i : CxI ι) :
    (cxE ι).symm (A (cxE ι x)) i = ∑ j, cxEntry A i j * x j := by
  have h : x = ∑ j, x j • (Pi.single j (1 : ℝ) : CxI ι → ℝ) := by
    funext l; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The entries of `P(q̄(p, t) + z)` are smooth, and `1`-periodic in `t`. -/
theorem smT_cxEntry {P : (ι → ℝ) → Cx (ι → ℝ) →L[ℝ] Cx (ι → ℝ)} (hP : ContDiff ℝ ∞ P) {q : M × ℝ → ι → ℝ}
    (hq : ContDiff ℝ ∞ q) (hper : ∀ p t, q (p, t + 1) = q (p, t)) (i j : CxI ι) :
    SmT fun x : M × ℝ × (ι → ℝ) => cxEntry (P (q (x.1, x.2.1) + x.2.2)) i j where
  smooth := by
    have h1 : ContDiff ℝ ∞ fun x : M × ℝ × (ι → ℝ) => P (q (x.1, x.2.1) + x.2.2) :=
      hP.comp ((hq.comp (by fun_prop)).add (by fun_prop))
    exact contDiff_pi.1 ((cxE ι).symm.contDiff.comp (h1.clm_apply contDiff_const)) i
  periodic p t z := by simp only [hper]

/-! ## 2. One half-cylinder -/

section One

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (I : Set ℝ) (hI : MeasurableSet I)
  {P : (ι → ℝ) → Cx (ι → ℝ) →L[ℝ] Cx (ι → ℝ)} (hP : ContDiff ℝ ∞ P) {q : M × ℝ → ι → ℝ}
  (hq : ContDiff ℝ ∞ q) (hper : ∀ p t, q (p, t + 1) = q (p, t))

include hP hq hper

/-- **The filtration `i = 0`**: `(p, h, ξ) ↦ P(q̄(p, t) + h) ξ` is sc-smooth, and `C^∞` on every level, for `h ∈ H^{3+m,δ_m}(I × S¹)`,
`ξ ∈ H^{2+m,δ_m}(I × S¹)`. -/
theorem projection_zero :
    ∃ N : (SobModel.mulDom M ι (CxI ι) (Neck.scRestrOff 3 δ h0 hmono I hI) (Neck.scRestrOff 2 δ h0 hmono I hI)) 0 →
        (finPiSc fun _ : CxI ι => Neck.scRestrOff 2 δ h0 hmono I hI) 0,
      IsScSmooth univ N ∧ (∀ m, ContDiff ℝ ∞ (levelMap N m)) ∧
      ∀ (p : M) (h : ι → Neck.scRestrOff 3 δ h0 hmono I hI 0) (ξ : CxI ι → Neck.scRestrOff 2 δ h0 hmono I hI 0),
        ∀ᵐ y ∂cyl, y.1 ∈ I →
          cxE ι (fun i => (SobModel.restr 2 δ h0 hmono I hI).fn (m := 0) (N (p, h, ξ) i) y) =
            P (q (p, y.2) + fun l => (SobModel.restr 3 δ h0 hmono I hI).fn (m := 0) (h l) y)
              (cxE ι fun j => (SobModel.restr 2 δ h0 hmono I hI).fn (m := 0) (ξ j) y) := by
  obtain ⟨N, h1, h2, h3⟩ := product_restr_zero δ h0 hmono I hI fun i j => smT_cxEntry hP hq hper i j
  refine ⟨N, h1, h2, fun p h ξ => ?_⟩
  filter_upwards [ae_all_iff.2 fun i => h3 p h ξ i] with y hy hyI
  refine (cxE ι).symm.injective (funext fun i => ?_)
  rw [ContinuousLinearEquiv.symm_apply_apply, cxEntry_sum]
  exact hy i hyI

/-- **The filtration `i = 1`**: the same for `ξ ∈ H^{2+m+1,δ_{m+1}}(I × S¹)`. -/
theorem projection_one :
    ∃ N : (SobModel.mulDom M ι (CxI ι) (Neck.scRestrOff 3 δ h0 hmono I hI)
        (Neck.scRestrOff 2 δ h0 hmono I hI).shift) 0 →
        (finPiSc fun _ : CxI ι => (Neck.scRestrOff 2 δ h0 hmono I hI).shift) 0,
      IsScSmooth univ N ∧ (∀ m, ContDiff ℝ ∞ (levelMap N m)) ∧
      ∀ (p : M) (h : ι → Neck.scRestrOff 3 δ h0 hmono I hI 0)
        (ξ : CxI ι → (Neck.scRestrOff 2 δ h0 hmono I hI).shift 0),
        ∀ᵐ y ∂cyl, y.1 ∈ I →
          cxE ι (fun i => (SobModel.restr 2 δ h0 hmono I hI).shift.fn (m := 0) (N (p, h, ξ) i) y) =
            P (q (p, y.2) + fun l => (SobModel.restr 3 δ h0 hmono I hI).fn (m := 0) (h l) y)
              (cxE ι fun j => (SobModel.restr 2 δ h0 hmono I hI).shift.fn (m := 0) (ξ j) y) := by
  obtain ⟨N, h1, h2, h3⟩ := product_restr_one δ h0 hmono I hI fun i j => smT_cxEntry hP hq hper i j
  refine ⟨N, h1, h2, fun p h ξ => ?_⟩
  filter_upwards [ae_all_iff.2 fun i => h3 p h ξ i] with y hy hyI
  refine (cxE ι).symm.injective (funext fun i => ?_)
  rw [ContinuousLinearEquiv.symm_apply_apply, cxEntry_sum]
  exact hy i hyI

end One

/-! ## 3. Pairs on the two half-cylinders -/

section Pair

variable {X : ScBanach}

/-- `(p, h, ξ) ↦ (p, h^x, ξ^x)`. -/
def selX (A₁ A₂ B₁ B₂ : ScBanach) :
    ScOperator ((ScBanach.const M).prod ((A₁.prod A₂).prod (B₁.prod B₂))) ((ScBanach.const M).prod (A₁.prod B₁)) :=
  pairOp (Neck.fstSc _ _) (pairOp ((Neck.fstSc _ _).comp ((Neck.fstSc _ _).comp (Neck.sndSc _ _)))
    ((Neck.fstSc _ _).comp ((Neck.sndSc _ _).comp (Neck.sndSc _ _))))

/-- `(p, h, ξ) ↦ (p, h^y, ξ^y)`. -/
def selY (A₁ A₂ B₁ B₂ : ScBanach) :
    ScOperator ((ScBanach.const M).prod ((A₁.prod A₂).prod (B₁.prod B₂))) ((ScBanach.const M).prod (A₂.prod B₂)) :=
  pairOp (Neck.fstSc _ _) (pairOp ((Neck.sndSc _ _).comp ((Neck.fstSc _ _).comp (Neck.sndSc _ _)))
    ((Neck.sndSc _ _).comp ((Neck.sndSc _ _).comp (Neck.sndSc _ _))))

/-- Two sc-smooth maps on the two half-cylinders define an sc-smooth map of pairs. -/
theorem isScSmooth_pair {A₁ A₂ B₁ B₂ C₁ C₂ : ScBanach} {N₁ : ((ScBanach.const M).prod (A₁.prod B₁)) 0 → C₁ 0}
    {N₂ : ((ScBanach.const M).prod (A₂.prod B₂)) 0 → C₂ 0} (h₁ : IsScSmooth univ N₁) (h₂ : IsScSmooth univ N₂) :
    IsScSmooth (E := (ScBanach.const M).prod ((A₁.prod A₂).prod (B₁.prod B₂))) (F := C₁.prod C₂) univ
      (scPair (E := (ScBanach.const M).prod ((A₁.prod A₂).prod (B₁.prod B₂)))
        (N₁ ∘ selX A₁ A₂ B₁ B₂ 0) (N₂ ∘ selY A₁ A₂ B₁ B₂ 0)) :=
  IsScSmooth.scPair (isScDomain_univ _)
    (IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _) h₁ ((selX A₁ A₂ B₁ B₂).isScSmooth (isScDomain_univ _))
      (mapsTo_univ _ _))
    (IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _) h₂ ((selY A₁ A₂ B₁ B₂).isScSmooth (isScDomain_univ _))
      (mapsTo_univ _ _))

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {P : (ι → ℝ) → Cx (ι → ℝ) →L[ℝ] Cx (ι → ℝ)} (hP : ContDiff ℝ ∞ P) {qx qy : M × ℝ → ι → ℝ}
  (hqx : ContDiff ℝ ∞ qx) (hpx : ∀ p t, qx (p, t + 1) = qx (p, t))
  (hqy : ContDiff ℝ ∞ qy) (hpy : ∀ p t, qy (p, t + 1) = qy (p, t))

/-- The values of `u ∈ H^{ℓ,δ₀}(I × S¹)` in the coordinates `(s, t) ∈ ℝ × (0, 1)`; they are determined almost everywhere on `I × (0, 1)`. -/
abbrev fnR (ℓ : ℕ) (I : Set ℝ) (hI : MeasurableSet I) (u : Neck.scRestrOff ℓ δ h0 hmono I hI 0) (y : ℝ × ℝ) : ℝ :=
  (SobModel.restr ℓ δ h0 hmono I hI).fn (m := 0) u y

include hP hqx hpx hqy hpy

/-- **The filtration `i = 0`, for pairs**: `(p, h, ξ) ↦ (P(q̄^x(p, t) + h^x) ξ^x, P(q̄^y(p, t) + h^y) ξ^y)` is sc-smooth for `h` in the
pairs of class `(3 + m, δ_m)` and `ξ` in the pairs of class `(2 + m, δ_m)`. -/
theorem projection_pair_zero :
    ∃ N : ((ScBanach.const M).prod ((pairSc 3 δ h0 hmono ι).prod (pairSc 2 δ h0 hmono (CxI ι)))) 0 →
        (pairSc 2 δ h0 hmono (CxI ι)) 0,
      IsScSmooth univ N ∧
      ∀ (p : M) (h : (pairSc 3 δ h0 hmono ι) 0) (ξ : (pairSc 2 δ h0 hmono (CxI ι)) 0),
        (∀ᵐ y ∂cyl, y.1 ∈ Ioi 0 →
          cxE ι (fun i => fnR δ h0 hmono 2 (Ioi 0) measurableSet_Ioi ((N (p, h, ξ)).1 i) y) =
            P (qx (p, y.2) + fun l => fnR δ h0 hmono 3 (Ioi 0) measurableSet_Ioi (h.1 l) y)
              (cxE ι fun j => fnR δ h0 hmono 2 (Ioi 0) measurableSet_Ioi (ξ.1 j) y)) ∧
        ∀ᵐ y ∂cyl, y.1 ∈ Iio 0 →
          cxE ι (fun i => fnR δ h0 hmono 2 (Iio 0) measurableSet_Iio ((N (p, h, ξ)).2 i) y) =
            P (qy (p, y.2) + fun l => fnR δ h0 hmono 3 (Iio 0) measurableSet_Iio (h.2 l) y)
              (cxE ι fun j => fnR δ h0 hmono 2 (Iio 0) measurableSet_Iio (ξ.2 j) y) := by
  obtain ⟨N₁, a1, -, a2⟩ := projection_zero δ h0 hmono (Ioi 0) measurableSet_Ioi hP hqx hpx
  obtain ⟨N₂, b1, -, b2⟩ := projection_zero δ h0 hmono (Iio 0) measurableSet_Iio hP hqy hpy
  exact ⟨_, isScSmooth_pair a1 b1, fun p h ξ => ⟨a2 p h.1 ξ.1, b2 p h.2 ξ.2⟩⟩

/-- **The filtration `i = 1`, for pairs**: the same map, for `ξ` of class `(2 + m + 1, δ_{m+1})`. -/
theorem projection_pair_one :
    ∃ N : ((ScBanach.const M).prod ((pairSc 3 δ h0 hmono ι).prod (pairSc 2 δ h0 hmono (CxI ι)).shift)) 0 →
        (pairSc 2 δ h0 hmono (CxI ι)).shift 0,
      IsScSmooth univ N ∧
      ∀ (p : M) (h : (pairSc 3 δ h0 hmono ι) 0) (ξ : (pairSc 2 δ h0 hmono (CxI ι)).shift 0),
        (∀ᵐ y ∂cyl, y.1 ∈ Ioi 0 →
          cxE ι (fun i => (SobModel.restr 2 δ h0 hmono (Ioi 0) measurableSet_Ioi).shift.fn (m := 0) ((N (p, h, ξ)).1 i) y) =
            P (qx (p, y.2) + fun l => fnR δ h0 hmono 3 (Ioi 0) measurableSet_Ioi (h.1 l) y)
              (cxE ι fun j => (SobModel.restr 2 δ h0 hmono (Ioi 0) measurableSet_Ioi).shift.fn (m := 0) (ξ.1 j) y)) ∧
        ∀ᵐ y ∂cyl, y.1 ∈ Iio 0 →
          cxE ι (fun i => (SobModel.restr 2 δ h0 hmono (Iio 0) measurableSet_Iio).shift.fn (m := 0) ((N (p, h, ξ)).2 i) y) =
            P (qy (p, y.2) + fun l => fnR δ h0 hmono 3 (Iio 0) measurableSet_Iio (h.2 l) y)
              (cxE ι fun j => (SobModel.restr 2 δ h0 hmono (Iio 0) measurableSet_Iio).shift.fn (m := 0) (ξ.2 j) y) := by
  obtain ⟨N₁, a1, -, a2⟩ := projection_one δ h0 hmono (Ioi 0) measurableSet_Ioi hP hqx hpx
  obtain ⟨N₂, b1, -, b2⟩ := projection_one δ h0 hmono (Iio 0) measurableSet_Iio hP hqy hpy
  exact ⟨_, isScSmooth_pair a1 b1, fun p h ξ => ⟨a2 p h.1 ξ.1, b2 p h.2 ξ.2⟩⟩

end Pair

/-! ## 4. Periodic orbits -/

section Orbit

/-- The loops `(p, t) ↦ γ(kt + μ(p))` are smooth. -/
theorem contDiff_orbit_loop {γ : ℝ → ι → ℝ} (hγ : ContDiff ℝ ∞ γ) (k : ℤ) {μ : M → ℝ} (hμ : ContDiff ℝ ∞ μ) :
    ContDiff ℝ ∞ fun x : M × ℝ => γ (k * x.2 + μ x.1) :=
  hγ.comp ((contDiff_const.mul contDiff_snd).add (hμ.comp contDiff_fst))

/-- The loops `(p, t) ↦ γ(kt + μ(p))` are `1`-periodic in `t`. -/
theorem periodic_orbit_loop {γ : ℝ → ι → ℝ} (hγ : Function.Periodic γ 1) (k : ℤ) (μ : M → ℝ) (p : M) (t : ℝ) :
    γ (k * (t + 1) + μ p) = γ (k * t + μ p) := periodic_path hγ k t (μ p)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **The local statement of blueprint 14.6 at a periodic orbit.**  Let `φ : Q → ℝ^ι` be a proper embedding, `J̃` an `ℝ`-invariant almost
complex structure on `ℝ × Q`, `γ̂ : ℝ → ℝ^ι` smooth and `1`-periodic (`γ̂ = φ ∘ γ` in the source), `k ∈ ℤ`, and `m^x`, `m^y` smooth functions of the
parameters `p ∈ M` (the phases of the two standard maps).  There is a smooth `P : ℝ^ι → End(ℂ^{1+N})` with complex linear values, such that `P(φ(q))`
is a projection onto the image of `embC φ J̃ q`, and `(p, h, ξ) ↦ (P(γ̂(kt + m^x) + h^x) ξ^x, P(γ̂(kt + m^y) + h^y) ξ^y)` is sc-smooth for both filtrations. -/
theorem exists_projection_orbit (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {φ : Q → ι → ℝ} (hφ : IsProperEmbedding E φ)
    {J : Q → ℝ × E →L[ℝ] ℝ × E} (hJ : IsSmoothCyl J) (hJ2 : ∀ q x, J q (J q x) = -x) {γ : ℝ → ι → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ 1) (k : ℤ) {mx my : M → ℝ} (hmx : ContDiff ℝ ∞ mx) (hmy : ContDiff ℝ ∞ my) :
    ∃ P : (ι → ℝ) → Cx (ι → ℝ) →L[ℝ] Cx (ι → ℝ), ContDiff ℝ ∞ P ∧
      (∀ p z, P p (mulI (ι → ℝ) z) = mulI (ι → ℝ) (P p z)) ∧
      (∀ q, (∀ v, P (φ q) (embC φ J q v) = embC φ J q v) ∧ ∀ z, ∃ v, P (φ q) z = embC φ J q v) ∧
      (∃ N : ((ScBanach.const M).prod ((pairSc 3 δ h0 hmono ι).prod (pairSc 2 δ h0 hmono (CxI ι)))) 0 →
          (pairSc 2 δ h0 hmono (CxI ι)) 0,
        IsScSmooth univ N ∧ ∀ (p : M) (h : (pairSc 3 δ h0 hmono ι) 0) (ξ : (pairSc 2 δ h0 hmono (CxI ι)) 0),
          (∀ᵐ y ∂cyl, y.1 ∈ Ioi 0 →
            cxE ι (fun i => fnR δ h0 hmono 2 (Ioi 0) measurableSet_Ioi ((N (p, h, ξ)).1 i) y) =
              P (γ (k * y.2 + mx p) + fun l => fnR δ h0 hmono 3 (Ioi 0) measurableSet_Ioi (h.1 l) y)
                (cxE ι fun j => fnR δ h0 hmono 2 (Ioi 0) measurableSet_Ioi (ξ.1 j) y)) ∧
          ∀ᵐ y ∂cyl, y.1 ∈ Iio 0 →
            cxE ι (fun i => fnR δ h0 hmono 2 (Iio 0) measurableSet_Iio ((N (p, h, ξ)).2 i) y) =
              P (γ (k * y.2 + my p) + fun l => fnR δ h0 hmono 3 (Iio 0) measurableSet_Iio (h.2 l) y)
                (cxE ι fun j => fnR δ h0 hmono 2 (Iio 0) measurableSet_Iio (ξ.2 j) y)) ∧
      ∃ N : ((ScBanach.const M).prod ((pairSc 3 δ h0 hmono ι).prod (pairSc 2 δ h0 hmono (CxI ι)).shift)) 0 →
          (pairSc 2 δ h0 hmono (CxI ι)).shift 0,
        IsScSmooth univ N ∧ ∀ (p : M) (h : (pairSc 3 δ h0 hmono ι) 0) (ξ : (pairSc 2 δ h0 hmono (CxI ι)).shift 0),
          (∀ᵐ y ∂cyl, y.1 ∈ Ioi 0 →
            cxE ι (fun i => (SobModel.restr 2 δ h0 hmono (Ioi 0) measurableSet_Ioi).shift.fn (m := 0)
                ((N (p, h, ξ)).1 i) y) =
              P (γ (k * y.2 + mx p) + fun l => fnR δ h0 hmono 3 (Ioi 0) measurableSet_Ioi (h.1 l) y)
                (cxE ι fun j => (SobModel.restr 2 δ h0 hmono (Ioi 0) measurableSet_Ioi).shift.fn (m := 0) (ξ.1 j) y)) ∧
          ∀ᵐ y ∂cyl, y.1 ∈ Iio 0 →
            cxE ι (fun i => (SobModel.restr 2 δ h0 hmono (Iio 0) measurableSet_Iio).shift.fn (m := 0)
                ((N (p, h, ξ)).2 i) y) =
              P (γ (k * y.2 + my p) + fun l => fnR δ h0 hmono 3 (Iio 0) measurableSet_Iio (h.2 l) y)
                (cxE ι fun j => (SobModel.restr 2 δ h0 hmono (Iio 0) measurableSet_Iio).shift.fn (m := 0) (ξ.2 j) y) := by
  obtain ⟨P, h1, h2, h3⟩ := exists_projection hφ hJ hJ2
  have a1 := contDiff_orbit_loop hγ k hmx
  have a2 := contDiff_orbit_loop hγ k hmy
  exact ⟨P, h1, h2, h3,
    projection_pair_zero δ h0 hmono h1 a1 (periodic_orbit_loop hper k mx) a2 (periodic_orbit_loop hper k my),
    projection_pair_one δ h0 hmono h1 a1 (periodic_orbit_loop hper k mx) a2 (periodic_orbit_loop hper k my)⟩

end Orbit

/-! ## 5. An example -/

/-- The assumptions of `exists_projection_orbit` hold for `Q = ℝ ⊂ ℝ²`, `J̃(a, b) = (-b, a)`, a loop in `Q`, and `δ_m = m + 1`. -/
example : ∃ (φ : ℝ → Fin 2 → ℝ) (J : ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ) (γ : ℝ → Fin 2 → ℝ) (δ : ℕ → ℝ), IsProperEmbedding ℝ φ ∧
    IsSmoothCyl J ∧ (∀ q x, J q (J q x) = -x) ∧ ContDiff ℝ ∞ γ ∧ Function.Periodic γ 1 ∧ (∀ t, γ t ∈ range φ) ∧
    0 < δ 0 ∧ StrictMono δ := by
  let T : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ) := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  have h1 : IsProperEmbedding ℝ fun x : ℝ => T (x, (0 : ℝ)) := (isProperEmbedding_inl ℝ ℝ).linearEquiv_comp T
  refine ⟨_, fun _ => (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ),
    fun t => T (Real.cos (2 * Real.pi * t), 0), fun m => m + 1, h1, isSmoothCyl_const _, fun _ _ => rfl,
    T.contDiff.comp (by fun_prop), fun t => ?_, fun t => ⟨_, rfl⟩, by norm_num, fun a b h => ?_⟩
  · simp only
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  · have : (a : ℝ) < b := by exact_mod_cast h
    simp only
    linarith

end SFT.Orbit
