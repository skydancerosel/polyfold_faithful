import SFT.Orbit.CircleManifold
import SFT.Orbit.ProperRetraction
import SFT.SpecialCoordinates
import SFT.Building.Area
import SFT.Building.EndStokes
import SFT.Building.OpenHomotopy

/-!
# A closed form on `Q` near finitely many periodic orbits

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §3.1: the integrals `∫_C u*ω`, where `ω` is the closed form of a
stable Hamiltonian structure and `u` converges at the punctures to periodic orbits. The manifold `Q` is properly embedded in a
Euclidean space `V` by `e`, with a smooth retraction `π` of a neighbourhood `O` of `e(Q)`.

* `retForm π ω`: the form `π*ω` on `V`; `contDiffAt_retForm`, `retForm_closed`, `pullOm_eq_formPull`: `u*ω = (e ∘ u)*(π*ω)`.
* `HasCollar A`: a compact set `A` which is a retract of a neighbourhood by a smooth map of rank `≤ 1`. Points (`HasCollar.singleton`),
  embedded loops (`HasCollar.range_loop`), finite disjoint unions (`HasCollar.sUnion`).
* `exists_shift`: a primitive of an exact form can be changed such that it vanishes at finitely many more points.
* **`exists_reduction`**: for a finite set of embedded loops which are equal or disjoint, and finitely many points, there is a
  closed form `τ` on `O` which vanishes near the loops and the points, with `∫ u*ω = ∫ (e ∘ u)*τ` for all maps `u` which converge
  at the punctures to these loops. No homotopy and no Reeb vector field enters here. `Q` need not be compact; only a proper embedding
  into a Euclidean space is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ## 1. The form `π*ω` -/

section Amb

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]
  [IsManifold 𝓘(ℝ, E) ∞ Q] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {π : V → Q} {om : Form E Q 2} {y : V}

/-- The form `π*ω` on `V`, as a bilinear form. -/
def retForm (π : V → Q) (om : Form E Q 2) (y : V) : V →L[ℝ] V →L[ℝ] ℝ := twoL V (pullV π om y)

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem retForm_self (a : V) : retForm π om y a a = 0 := twoL_self _ _

theorem contDiffAt_retForm (hom : IsSmoothForm om) (hπ : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ π y) :
    ContDiffAt ℝ ∞ (retForm π om) y := (twoL V).contDiff.contDiffAt.comp y (contDiffAt_pullV hom hπ)

/-- `π*ω` is closed. -/
theorem retForm_closed (hom : IsSmoothForm om) (hcl : dForm om = 0) (hπ : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ π y) (a b c : V) :
    fderiv ℝ (retForm π om) y a b c + fderiv ℝ (retForm π om) y b c a + fderiv ℝ (retForm π om) y c a b = 0 := by
  have hd : DifferentiableAt ℝ (pullV π om) y := (contDiffAt_pullV hom hπ).differentiableAt (by simp)
  have h1 : ∀ a b c, fderiv ℝ (retForm π om) y a b c = fderiv ℝ (pullV π om) y a ![b, c] := fun a b c => by
    have h2 : fderiv ℝ (retForm π om) y = (twoL V).comp (fderiv ℝ (pullV π om) y) :=
      ((twoL V).hasFDerivAt.comp y hd.hasFDerivAt).fderiv
    rw [h2]; exact twoL_apply _ _ _
  have h3 := extDeriv_two_apply hd a b c
  have h4 : _root_.extDeriv (pullV π om) y ![a, b, c] = 0 := by
    rw [extDeriv_pullV hom hπ, hcl]; rfl
  have h5 : fderiv ℝ (pullV π om) y b ![a, c] = -fderiv ℝ (pullV π om) y b ![c, a] := by
    rw [← twoL_apply, ← twoL_apply, twoL_swap]
  rw [h1, h1, h1]
  rw [h4, h5] at h3
  linarith

/-- **`u*ω = (e ∘ u)*(π*ω)`** where `u` is differentiable, if `π ∘ e = id`. -/
theorem pullOm_eq_formPull {m : ℕ} {X : NodalSurface m} {e : Q → V} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e)
    (hπe : ∀ q, π (e q) = q) {u : X.S → Q} {z : X.S} (hπ : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ π (e (u z)))
    (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u z) : pullOm om u z = formPull (retForm π om) (fun y => e (u y)) z := by
  have h0 := (he (u z)).mdifferentiableAt (by simp)
  have h1 := h0.hasMFDerivAt.comp z hu.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) π ((e ∘ u) z) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) π (e (u z))) :=
    (hπ.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := h2.comp z h1
  have h4 : (π ∘ e ∘ u) = u := funext fun y => hπe _
  have h5 := h3.mfderiv
  rw [h4] at h5
  have h6 : X.areaMD (fun y => e (u y)) z = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e (u z) : E →L[ℝ] V).comp
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u z : E2 →L[ℝ] E) := h1.mfderiv
  have key : ∀ (T : E2 →L[ℝ] E) (G : E2 →L[ℝ] V) (D : V →L[ℝ] E), T = D.comp G → ∀ a b,
      twoL E (om (u z)) (T a) (T b) = om (u z) ![D (G a), D (G b)] := by
    rintro _ G D rfl a b; exact twoL_apply _ _ _
  ext a b
  refine (key _ (X.areaMD (fun y => e (u y)) z) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) π (e (u z))) (h5.trans (by rw [h6]; rfl)) a b).trans ?_
  refine Eq.trans ?_ (twoL_apply (pullV π om (e (u z))) (X.areaMD (fun y => e (u y)) z a) (X.areaMD (fun y => e (u y)) z b)).symm
  rw [pullV_two, hπe]; rfl

end Amb

/-! ## 2. Sets with a retraction of rank one -/

section Collar

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `A` is compact and has a neighbourhood with a smooth retraction to `A` of rank `≤ 1`. -/
def HasCollar (A : Set V) : Prop := IsCompact A ∧ ∃ (ρ : V → V) (U : Set V), IsOpen U ∧ A ⊆ U ∧ ContDiffOn ℝ ∞ ρ U ∧
  (∀ a ∈ A, ρ a = a) ∧ (∀ y ∈ U, ∃ w : V, ∀ v, ∃ c : ℝ, fderiv ℝ ρ y v = c • w) ∧ MapsTo ρ U A

theorem HasCollar.empty : HasCollar (∅ : Set V) :=
  ⟨isCompact_empty, id, ∅, isOpen_empty, Subset.rfl, contDiffOn_empty, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩

theorem HasCollar.singleton (a : V) : HasCollar ({a} : Set V) :=
  ⟨isCompact_singleton, fun _ => a, univ, isOpen_univ, subset_univ _, contDiffOn_const, fun _ h => h.symm, fun y _ =>
    ⟨0, fun v => ⟨0, by simp⟩⟩, fun _ _ => rfl⟩

/-- Disjoint unions. -/
theorem HasCollar.union {A B : Set V} (hA : HasCollar A) (hB : HasCollar B) (h : Disjoint A B) : HasCollar (A ∪ B) := by
  classical
  obtain ⟨hAc, ρ, U, a1, a2, a3, a4, a5, a6⟩ := hA
  obtain ⟨hBc, ρ', U', b1, b2, b3, b4, b5, b6⟩ := hB
  obtain ⟨W, W', c1, c2, c3, c4, c5⟩ := SeparatedNhds.of_isCompact_isCompact hAc hBc h
  set σ : V → V := fun y => if y ∈ W then ρ y else ρ' y
  have e1 : ∀ y ∈ W, σ =ᶠ[𝓝 y] ρ := fun y hy => by
    filter_upwards [c1.mem_nhds hy] with z hz using if_pos hz
  have e2 : ∀ y ∈ W', σ =ᶠ[𝓝 y] ρ' := fun y hy => by
    filter_upwards [c2.mem_nhds hy] with z hz using if_neg fun h => disjoint_left.1 c5 h hz
  refine ⟨hAc.union hBc, σ, (U ∩ W) ∪ (U' ∩ W'), (a1.inter c1).union (b1.inter c2),
    union_subset_union (subset_inter a2 c3) (subset_inter b2 c4), ?_, ?_, ?_, ?_⟩
  · rintro y (hy | hy)
    · exact ((a3.contDiffAt (a1.mem_nhds hy.1)).congr_of_eventuallyEq (e1 y hy.2)).contDiffWithinAt
    · exact ((b3.contDiffAt (b1.mem_nhds hy.1)).congr_of_eventuallyEq (e2 y hy.2)).contDiffWithinAt
  · rintro y (hy | hy)
    · exact (e1 y (c3 hy)).eq_of_nhds.trans (a4 y hy)
    · exact (e2 y (c4 hy)).eq_of_nhds.trans (b4 y hy)
  · rintro y (hy | hy)
    · rw [(e1 y hy.2).fderiv_eq]; exact a5 y hy.1
    · rw [(e2 y hy.2).fderiv_eq]; exact b5 y hy.1
  · rintro y (hy | hy)
    · exact Or.inl ((e1 y hy.2).eq_of_nhds ▸ a6 hy.1)
    · exact Or.inr ((e2 y hy.2).eq_of_nhds ▸ b6 hy.1)

/-- Finite unions of disjoint sets. -/
theorem HasCollar.sUnion {𝒞 : Set (Set V)} (hf : 𝒞.Finite) (h : ∀ C ∈ 𝒞, HasCollar C) (hd : 𝒞.PairwiseDisjoint id) :
    HasCollar (⋃₀ 𝒞) := by
  induction 𝒞, hf using Set.Finite.induction_on with
  | empty => rw [sUnion_empty]; exact HasCollar.empty
  | @insert C 𝒞 hC hf ih =>
    rw [sUnion_insert]
    refine (h C (mem_insert _ _)).union (ih (fun D hD => h D (mem_insert_of_mem _ hD)) (hd.subset (subset_insert _ _))) ?_
    refine disjoint_sUnion_right.2 fun D hD => hd (mem_insert _ _) (mem_insert_of_mem _ hD) ?_
    rintro rfl; exact hC hD

/-- **Embedded loops.** -/
theorem HasCollar.range_loop [FiniteDimensional ℝ V] {γ : S¹ → V} (h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ γ) (h2 : Injective γ)
    (h3 : ∀ x, Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) γ x)) : HasCollar (range γ) := by
  obtain ⟨O, π, hO, a1, a2, a3⟩ := exists_open_retraction (IsProperEmbedding.of_compactSpace h1 h2 h3)
  refine ⟨isCompact_range h1.continuous, fun y => γ (π y), O, hO, ?_, ?_, ?_, fun y hy => ?_, fun y _ => ⟨_, rfl⟩⟩
  · rintro _ ⟨x, rfl⟩; exact a1 x
  · exact contMDiffOn_iff_contDiffOn.1 (h1.comp_contMDiffOn a3)
  · rintro _ ⟨x, rfl⟩; exact congrArg γ (a2 x)
  · obtain ⟨B, b1⟩ : ∃ B : V →L[ℝ] ℝ, HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) π y B :=
      ⟨_, ((a3.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt⟩
    obtain ⟨A, b2⟩ : ∃ A : ℝ →L[ℝ] V, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) γ (π y) A :=
      ⟨_, ((h1 (π y)).mdifferentiableAt (by simp)).hasMFDerivAt⟩
    have b3 : HasFDerivAt (fun y => γ (π y)) (A.comp B) y := (b2.comp y b1).hasFDerivAt
    refine ⟨A 1, fun v => ⟨B v, ?_⟩⟩
    rw [b3.fderiv, ← map_smul, smul_eq_mul, mul_one]; rfl

end Collar

/-! ## 3. Loops in `Q` -/

section Loops

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The image of an embedded loop of `Q`. -/
theorem HasCollar.image_loop {e : Q → V} (he : IsProperEmbedding E e) (γ : EmbeddedLoop E Q) : HasCollar (e '' range γ.1) := by
  have a1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ.1 := contMDiff_of_comp_coeCircle γ.2.smooth
  rw [← range_comp]
  refine HasCollar.range_loop (he.contMDiff.comp a1) (he.injective.comp γ.2.inj) fun x => ?_
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have b0 := (a1 (t : S¹)).mdifferentiableAt (by simp)
  obtain ⟨A, hA⟩ : ∃ A : ℝ →L[ℝ] E, A = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ.1 (t : S¹) := ⟨_, rfl⟩
  have b2 : Injective A := by
    refine (injective_iff_map_eq_zero _).2 fun r hr => ?_
    by_contra hr0
    have hA0 : A = 0 := by
      ext
      have h := map_smul A r⁻¹ r
      rwa [smul_eq_mul, inv_mul_cancel₀ hr0, hr, smul_zero] at h
    exact γ.2.immersion t ((mfderiv_comp_coeCircle b0).trans (hA.symm.trans hA0))
  have b1 := ((he.contMDiff (γ.1 t)).mdifferentiableAt (by simp)).hasMFDerivAt.comp _ b0.hasMFDerivAt
  change Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (e ∘ γ.1) (t : S¹))
  rw [b1.mfderiv, ← hA]
  exact (he.injective_mfderiv _).comp b2

/-- The loops of `Γ` and the points of `F`. -/
def loopSet (Γ : Set (EmbeddedLoop E Q)) (F : Set Q) : Set Q := (⋃ γ ∈ Γ, range γ.1) ∪ F

variable (E) in
/-- The loops of `Γ` have equal or disjoint images. -/
def LoopsApart (Γ : Set (EmbeddedLoop E Q)) : Prop := ∀ γ ∈ Γ, ∀ γ' ∈ Γ, range γ.1 = range γ'.1 ∨ Disjoint (range γ.1) (range γ'.1)

theorem HasCollar.image_loopSet {e : Q → V} (he : IsProperEmbedding E e) {Γ : Set (EmbeddedLoop E Q)} (hΓ : Γ.Finite)
    (hd : LoopsApart E Γ) {F : Set Q} (hF : F.Finite) : HasCollar (e '' loopSet Γ F) := by
  set R : Set Q := ⋃ γ ∈ Γ, range γ.1 with hR
  have h1 : HasCollar (e '' R) := by
    have h2 : e '' R = ⋃₀ ((fun γ : EmbeddedLoop E Q => e '' range γ.1) '' Γ) := by
      rw [hR, image_iUnion₂, sUnion_image]
    rw [h2]
    refine HasCollar.sUnion (hΓ.image _) ?_ ?_
    · rintro _ ⟨γ, -, rfl⟩; exact HasCollar.image_loop he γ
    · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ hne
      rcases hd γ hγ γ' hγ' with h | h
      · exact absurd (congrArg (image e) h) hne
      · exact (disjoint_image_iff he.injective).2 h
  have h3 : HasCollar (e '' (F \ R)) := by
    have h2 : e '' (F \ R) = ⋃₀ ((fun q => {e q}) '' (F \ R)) := by
      rw [sUnion_image, ← image_eq_iUnion]
    rw [h2]
    refine HasCollar.sUnion ((hF.subset sdiff_subset).image _) ?_ ?_
    · rintro _ ⟨q, -, rfl⟩; exact HasCollar.singleton _
    · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hne
      exact disjoint_singleton.2 fun h => hne (congrArg _ h)
  have h4 : e '' loopSet Γ F = e '' R ∪ e '' (F \ R) := by
    rw [← image_union, union_sdiff_self]; rfl
  rw [h4]
  exact h1.union h3 ((disjoint_image_iff he.injective).2 disjoint_sdiff_right)

end Loops

/-! ## 4. The change of a primitive at finitely many points -/

section Shift

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A primitive which vanishes on the compact set `K` can be changed by an exact form such that it vanishes also at `q`. -/
theorem exists_shift_point (A : AreaPrim V) {K : Set V} (hK : IsCompact K) (h0 : ∀ v ∈ K, A.lam v = 0) (q : V) :
    ∃ A' : AreaPrim V, A'.om = A.om ∧ ∀ v ∈ insert q K, A'.lam v = 0 := by
  by_cases hq : q ∈ K
  · exact ⟨A, rfl, fun v hv => h0 v (by rwa [insert_eq_of_mem hq] at hv)⟩
  obtain ⟨χ, c1, -⟩ : ∃ χ : ContDiffBump q, closedBall q χ.rOut ⊆ Kᶜ ∧ True := by
    obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hK.isClosed.isOpen_compl.mem_nhds hq)
    exact ⟨⟨ε / 2, ε, by positivity, by linarith⟩, h, trivial⟩
  set g : V → ℝ := fun y => χ y * A.lam q (y - q) with hg
  have hgs : ContDiff ℝ ∞ g := χ.contDiff.mul ((A.lam q).contDiff.comp (contDiff_id.sub contDiff_const))
  have hg1 : ContDiff ℝ ∞ (fderiv ℝ g) := hgs.fderiv_right (by simp)
  have hgq : fderiv ℝ g q = A.lam q := by
    have e : g =ᶠ[𝓝 q] fun y => A.lam q (y - q) := by
      filter_upwards [χ.eventuallyEq_one] with y hy
      simp only [hg, hy, Pi.one_apply, one_mul]
    rw [e.fderiv_eq]
    exact ((A.lam q).hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const q)).fderiv
  have hgK : ∀ v ∈ K, fderiv ℝ g v = 0 := fun v hv => by
    have e : g =ᶠ[𝓝 v] fun _ => 0 := by
      have h1 : v ∉ tsupport χ := fun h => c1 (χ.tsupport_eq ▸ h) hv
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h1] with y hy
      simp only [hg, image_eq_zero_of_notMem_tsupport hy, zero_mul]
    rw [e.fderiv_eq]; simp
  refine ⟨{ om := A.om
            lam := fun y => A.lam y - fderiv ℝ g y
            lam' := fun y => A.lam' y - fderiv ℝ (fderiv ℝ g) y
            hasDeriv := fun p => (A.hasDeriv p).sub ((hg1.differentiable (by simp)) p).hasFDerivAt
            cont_lam' := A.cont_lam'.sub (hg1.continuous_fderiv (by simp))
            cont_om := A.cont_om
            d_lam := fun p a b => ?_ }, rfl, ?_⟩
  · have h1 : fderiv ℝ (fderiv ℝ g) p a b = fderiv ℝ (fderiv ℝ g) p b a :=
      (hgs.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)) a b
    have h2 := A.d_lam p a b
    simp only [sub_apply, h1]; linarith
  · rintro v (rfl | hv)
    · simp only [hgq, sub_self]
    · simp only [hgK v hv, h0 v hv, sub_zero]

/-- The same for finitely many points. -/
theorem exists_shift (A : AreaPrim V) {K : Set V} (hK : IsCompact K) (h0 : ∀ v ∈ K, A.lam v = 0) {F : Set V} (hF : F.Finite) :
    ∃ A' : AreaPrim V, A'.om = A.om ∧ ∀ v ∈ K ∪ F, A'.lam v = 0 := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨A, rfl, by simpa using h0⟩
  | @insert q F _ hF ih =>
    obtain ⟨A₁, h1, h2⟩ := ih
    obtain ⟨A₂, h3, h4⟩ := exists_shift_point A₁ (hK.union hF.isCompact) h2 q
    exact ⟨A₂, h3.trans h1, by rwa [union_insert]⟩

end Shift

/-! ## 5. The reduction -/

section Reduction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q]
  [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {om : Form E Q 2}

/-- `τ` is a closed form on the open set `O ⊇ e(Q)`, zero on the open set `U ⊇ e(K)`, and `∫ u*ω = ∫ (e ∘ u)*τ` for all maps `u`
which converge at finitely many points to `K`, or to a point of any finite set `F`, in the sense of `PolarEnd`. -/
structure IsReduction (om : Form E Q 2) (e : Q → V) (K : Set Q) (O U : Set V) (τ : V → V →L[ℝ] V →L[ℝ] ℝ) : Prop where
  isOpen : IsOpen O
  mem : ∀ q, e q ∈ O
  smooth : ContDiffOn ℝ ∞ τ O
  anti : ∀ p ∈ O, ∀ a b, τ p a b = -τ p b a
  closed : ∀ p ∈ O, ∀ a b c, fderiv ℝ τ p a b c + fderiv ℝ τ p b c a + fderiv ℝ τ p c a b = 0
  isOpen' : IsOpen U
  subset : e '' K ⊆ U
  zero : ∀ p ∈ U, τ p = 0
  integral : ∀ {m : ℕ} (X : NodalSurface m) (u : X.S → Q) (P : Finset X.S) {F : Set Q}, F.Finite →
    (∀ p ∈ P, PolarEnd X (fun y => e (u y)) (e '' (K ∪ F)) p) →
    (∀ x ∉ P, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u x) → SurfIntegrable X (pullOm om u) →
      SurfIntegrable X (formPull τ fun y => e (u y)) ∧
        X.surfaceIntegral (pullOm om u) = X.surfaceIntegral (formPull τ fun y => e (u y))

/-- **The reduction**: near finitely many loops and points the closed form is exact, and a primitive which vanishes on them does not
contribute to the integrals. -/
theorem exists_reduction [Nonempty Q] (hom : IsSmoothForm om) (hcl : dForm om = 0) {e : Q → V} (he : IsProperEmbedding E e)
    {Γ : Set (EmbeddedLoop E Q)} (hΓ : Γ.Finite) (hd : LoopsApart E Γ) {F : Set Q} (hF : F.Finite) :
    ∃ O U τ, IsReduction om e (loopSet Γ F) O U τ := by
  obtain ⟨O, π, hO, a1, a2, a3⟩ := exists_open_retraction he
  have hπ : ∀ y ∈ O, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ π y := fun y hy => a3.contMDiffAt (hO.mem_nhds hy)
  have b1 : ContDiffOn ℝ ∞ (retForm π om) O := fun y hy => (contDiffAt_retForm hom (hπ y hy)).contDiffWithinAt
  have b2 : ∀ p, ∀ a b, retForm π om p a b = -retForm π om p b a := fun p a b => twoL_swap _ _ _
  have b3 := fun p (hp : p ∈ O) => retForm_closed hom hcl (hπ p hp)
  obtain ⟨hA, ρ, U₀, c1, c2, c3, c4, c5, -⟩ := HasCollar.image_loopSet he hΓ hd hF
  have hAO : e '' loopSet Γ F ⊆ O := by rintro _ ⟨q, -, rfl⟩; exact a1 q
  obtain ⟨l, hl, U, d1, d2, d3, d4, d5⟩ := exists_relative_prim hO b1 (fun p _ => b2 p) b3 hA hAO c1 c2 c3 c4 fun y hy v w => by
    obtain ⟨w₀, h⟩ := c5 y hy
    obtain ⟨c, hc⟩ := h v
    obtain ⟨c', hc'⟩ := h w
    rw [hc, hc', map_smul, map_smul, smul_apply, retForm_self, smul_zero, smul_zero]
  have hs : ContDiff ℝ ∞ (primOf hl).om := contDiff_primOf hl
  have hfd : ∀ p ∈ O, fderiv ℝ (fun y => retForm π om y - (primOf hl).om y) p =
      fderiv ℝ (retForm π om) p - fderiv ℝ (primOf hl).om p := fun p hp =>
    fderiv_fun_sub ((b1.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)) (hs.differentiable (by simp) p)
  refine ⟨O, U, fun y => retForm π om y - (primOf hl).om y, hO, a1, b1.sub hs.contDiffOn, fun p _ a b => ?_, fun p hp a b c => ?_,
    d1, d2, fun p hp => by rw [d5 p hp, sub_self], fun {m} X u P F' hF' hP hu hi => ?_⟩
  · have h1 := b2 p a b
    have h2 : (primOf hl).om p a b = -(primOf hl).om p b a := by simp only [primOf_om]; ring
    simp only [sub_apply, h1, h2]; ring
  · have h1 := b3 p hp a b c
    have h2 := primOf_closed hl p a b c
    rw [hfd p hp]
    simp only [sub_apply]
    linarith
  · obtain ⟨A', e1, e2⟩ := exists_shift (primOf hl) hA d4 (hF'.image e)
    have e3 : X.areaHPull A' (fun y => e (u y)) = X.areaHPull (primOf hl) fun y => e (u y) := by
      unfold NodalSurface.areaHPull; rw [e1]
    obtain ⟨g1, g2⟩ := stokes_ends (X := X) P A' (g := fun y => e (u y)) (hA.union (hF'.image e).isCompact) e2 (by rwa [← image_union])
      fun x hx => ((he.contMDiff.of_le (by simp)) _).comp x (hu x hx)
    rw [e3] at g1 g2
    have g3 : ∀ x ∉ (P : Set X.S), pullOm om u x + (-1 : ℝ) • X.areaHPull (primOf hl) (fun y => e (u y)) x =
        formPull (fun y => retForm π om y - (primOf hl).om y) (fun y => e (u y)) x := fun x hx => by
      rw [pullOm_eq_formPull (π := π) he.contMDiff a2 (hπ _ (a1 _)) ((hu x hx).mdifferentiableAt one_ne_zero)]
      ext a b
      change retForm π om (e (u x)) _ _ + (-1 : ℝ) * (primOf hl).om (e (u x)) _ _ = retForm π om (e (u x)) _ _ - (primOf hl).om (e (u x)) _ _
      ring
    have g4 := hi.add (g1.const_smul (-1))
    refine ⟨g4.congr_finite P.finite_toSet g3, ?_⟩
    rw [← surfaceIntegral_congr_finite P.finite_toSet g3, surfaceIntegral_add hi (g1.const_smul (-1)), surfaceIntegral_smul, g2, mul_zero,
      add_zero]

end Reduction

end SFT
