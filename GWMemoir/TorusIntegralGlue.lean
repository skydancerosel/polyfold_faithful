import GWMemoir.TorusIntegralSheet

/-!
# Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})`: the branched integral from local values

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); in the
book, Theorem 9.5.4 (2021 p. 438) and Definition 9.5.6 (p. 439).

* `EpLocal.tameBranchedIntegral_eq_of_local` (generic): the branched integral of Definition
  9.5.6 is `ν(S)` for every finitely additive `ν` on the Borel sets of `S = |supp Θ|` which,
  near every point of `S`, is the local measure (9.20) of an oriented tame structure with sheets
  in the integration class.
* `setIntegral_inter_saturation` (generic): for a fundamental domain `D` of a lattice `Λ`, a
  measurable set `A'` whose `Λ`-translates are disjoint, and a `Λ`-periodic `h`,
  `∫_{D ∩ (Λ + A')} h = ∫_{A'} h`.
* `torusCstObj_eq_iff`: `[ξ_e] = [ξ_{e'}]` exactly when `e - e' ∈ Λ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Pointwise

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ### The branched integral from local values -/

namespace EpLocal

open Polyfold.EpGroupoid

universe u

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {n : ℕ} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] {Θ : Obj → ℚ}
  {T : Obj → X.PObj.OrTangent →₀ ℚ}

/-- **The branched integral from local values** (Theorem 9.5.4, 2021 p. 438, and Definition
9.5.6, p. 439): if `ν` is additive on disjoint Borel subsets of `S = |supp Θ|`, and near every
point of `S` it agrees on Borel sets with the local measure (9.20) of an oriented tame structure
describing `T` with sheets in the integration class, then `∫_Θ̂ ω = ν(S)`. -/
theorem tameBranchedIntegral_eq_of_local (F : X.FormEval n Ω) (hn : 0 < n)
    (hΘ : X.IsBranchedEpSubgroupoid Θ) (hcpt : X.IsCompactBranched Θ) (hT : X.IsOrientation Θ T)
    (hloc : ∀ x ∈ supp Θ, ∃ C : X.OrientedTameStructure n Θ x, C.Represents T) (ω : Ω)
    (ν : Set (X.orbitSupp Θ) → ℝ) (hν0 : ν ∅ = 0)
    (hνadd : ∀ K₁ K₂, MeasurableSet[borel (X.orbitSupp Θ)] K₁ →
      MeasurableSet[borel (X.orbitSupp Θ)] K₂ → Disjoint K₁ K₂ → ν (K₁ ∪ K₂) = ν K₁ + ν K₂)
    (hl : ∀ s : X.orbitSupp Θ, ∃ O : Set (X.orbitSupp Θ), IsOpen O ∧ s ∈ O ∧
      ∃ x, ∃ C : X.OrientedTameStructure n Θ x, (∀ i, C.M i ∈ F.sheets) ∧ C.Represents T ∧
        Subtype.val '' O ⊆ X.π '' C.U ∧ ∀ K, MeasurableSet[borel (X.orbitSupp Θ)] K → K ⊆ O →
          C.localMeasure (F.sheetIntegration hn) ω (Subtype.val '' K) = ν K) :
    F.tameBranchedIntegral hn hΘ hcpt hT hloc ω = ν univ := by
  have : CompactSpace (X.orbitSupp Θ) := isCompact_iff_compactSpace.1 hcpt
  change branchedMeasure (F.sheetIntegration hn) hΘ hcpt hT
    (FormEval.hcov_of_tameOpen (FormEval.tameOpen X) hloc) ω univ = ν univ
  refine @measure_univ_eq_of_local _ _ (X.lebesgueSigma F.sheetNull Θ) _
    (fun K hK => borel_le_borelNullSigma _ K hK) _ ν hν0 hνadd fun s => ?_
  obtain ⟨O, hO, hsO, x, C, hS, hCT, hOU, hC⟩ := hl s
  exact ⟨O, hO, hsO, fun K hK hKO => (branchedMeasure_apply _ _ _ _ _ ω C hS hCT
    (borel_le_borelNullSigma _ K hK) ((image_mono hKO).trans hOU)).trans (hC K hK hKO)⟩

end EpLocal

/-! ### Saturations and fundamental domains -/

section Saturation

variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {Λ : AddSubgroup E} [Countable Λ] {μ : Measure E} [VAddInvariantMeasure Λ E μ]

/-- **The integral of a periodic function over the saturation of a set inside a fundamental
domain**: if the `Λ`-translates of `A'` are disjoint and `h` is `Λ`-periodic,
`∫_{D ∩ (Λ + A')} h = ∫_{A'} h`. -/
theorem setIntegral_inter_saturation {D A' : Set E} (hDm : MeasurableSet D)
    (hD : ∀ e, ∃! γ : Λ, γ +ᵥ e ∈ D)
    (hA' : MeasurableSet A') (hdisj : ∀ (γ : Λ), ∀ a ∈ A', γ +ᵥ a ∈ A' → γ = 0)
    {h : E → ℝ} (hh : ∀ (γ : Λ) e, h (γ +ᵥ e) = h e) :
    ∫ e in D ∩ {e | ∃ γ : Λ, γ +ᵥ e ∈ A'}, h e ∂μ = ∫ e in A', h e ∂μ := by
  set S' := {e | ∃ γ : Λ, γ +ᵥ e ∈ A'} with hS'def
  have hS'm : MeasurableSet S' := by
    have : S' = ⋃ γ : Λ, (fun e => γ +ᵥ e) ⁻¹' A' := by ext e; simp [S']
    rw [this]
    exact MeasurableSet.iUnion fun γ => (measurable_const_vadd (γ : Λ)) hA'
  have hS'inv : ∀ (γ : Λ) e, γ +ᵥ e ∈ S' ↔ e ∈ S' := fun γ e => by
    constructor
    · rintro ⟨γ', hγ'⟩; exact ⟨γ' + γ, by rwa [add_vadd]⟩
    · rintro ⟨γ', hγ'⟩; exact ⟨γ' - γ, by rwa [← add_vadd, sub_add_cancel]⟩
  have hAS : A' ⊆ S' := fun a ha => ⟨0, by rwa [zero_vadd]⟩
  set D' := A' ∪ (D \ S')
  have hD₀ : IsAddFundamentalDomain Λ D μ :=
    IsAddFundamentalDomain.mk' hDm.nullMeasurableSet hD
  have hD' : IsAddFundamentalDomain Λ D' μ := by
    refine IsAddFundamentalDomain.mk' (hA'.union (hDm.diff hS'm)).nullMeasurableSet fun e => ?_
    by_cases he : e ∈ S'
    · obtain ⟨γ, hγ⟩ := he
      refine ⟨γ, Or.inl hγ, fun γ' hγ' => ?_⟩
      rcases hγ' with hγ' | hγ'
      · have h1 : (γ' - γ) +ᵥ (γ +ᵥ e) ∈ A' := by rwa [← add_vadd, sub_add_cancel]
        exact sub_eq_zero.1 (hdisj _ _ hγ h1)
      · exact absurd ((hS'inv γ' e).2 ⟨γ, hγ⟩) hγ'.2
    · obtain ⟨γ, hγ, huniq⟩ := hD e
      refine ⟨γ, Or.inr ⟨hγ, fun h' => he ((hS'inv γ e).1 h')⟩, fun γ' hγ' => ?_⟩
      rcases hγ' with hγ' | hγ'
      · exact absurd ((hS'inv γ' e).1 (hAS hγ')) he
      · exact huniq γ' hγ'.1
  have hper : ∀ (γ : Λ) e, S'.indicator h (γ +ᵥ e) = S'.indicator h e := fun γ e => by
    by_cases he : e ∈ S'
    · rw [indicator_of_mem he, indicator_of_mem ((hS'inv γ e).2 he), hh]
    · rw [indicator_of_notMem he, indicator_of_notMem (fun h' => he ((hS'inv γ e).1 h'))]
  have hD'S : D' ∩ S' = A' := by
    ext e
    constructor
    · rintro ⟨he | he, hS⟩
      · exact he
      · exact absurd hS he.2
    · exact fun he => ⟨Or.inl he, hAS he⟩
  rw [← setIntegral_indicator hS'm, hD₀.setIntegral_eq hD' hper, setIntegral_indicator hS'm, hD'S]

end Saturation

/-! ### Bounded sets and local integrability -/

section Bounded

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A function integrable on a ball around every point is integrable on every bounded set. -/
theorem integrableOn_of_isBounded {μ : Measure E} {g : E → ℝ} {D : Set E}
    (hD : Bornology.IsBounded D) (hg : ∀ e₀ : E, ∃ r > 0, IntegrableOn g (Metric.ball e₀ r) μ) :
    IntegrableOn g D μ := by
  classical
  choose r hr hgr using hg
  obtain ⟨t, ht⟩ := hD.isCompact_closure.elim_finite_subcover (fun e => Metric.ball e (r e))
    (fun _ => Metric.isOpen_ball) fun e _ => mem_iUnion.2 ⟨e, Metric.mem_ball_self (hr e)⟩
  exact ((integrableOn_finset_iUnion).2 fun e _ => hgr e).mono_set
    (subset_closure.trans ht)

end Bounded

/-! ### The torus model -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section DomainUnique

variable (L : TorusLattice E)

/-- Every orbit of `Λ` meets `torusDomain` exactly once. -/
theorem existsUnique_vadd_mem_torusDomain (hL : L.Cocompact) (x : E) :
    ∃! g : L.Λ, g +ᵥ x ∈ torusDomain L hL := by
  have := finite_torusZBasis_index L hL
  obtain ⟨⟨v, hv⟩, hvx, huniq⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain
    (torusZBasis L hL) x
  have hvΛ : v ∈ L.Λ := by
    have : v ∈ torusZ L := span_torusZBasis L hL ▸ hv
    exact this
  refine ⟨⟨v, hvΛ⟩, hvx, fun g hg => ?_⟩
  have hg' : (g : E) ∈ Submodule.span ℤ (range (torusZBasis L hL)) := by
    rw [span_torusZBasis L hL]; exact g.2
  have := huniq ⟨g, hg'⟩ hg
  exact Subtype.ext (congrArg Subtype.val this : (g : E) = v)

end DomainUnique

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q : TorusQ L} (A : SectionAtlas (E := E) sphere3 (fun _ => q))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ)

local notation "SEPT" => torusSEP L hsq hskew A δ h0 hmono d
local notation "cstT" => torusCstObj L hsq hskew A δ h0 hmono d

/-- **`[ξ_e] = [ξ_{e'}]` exactly when `e - e' ∈ Λ`.** -/
theorem torusCstObj_eq_iff {e e' : E} : cstT e = cstT e' ↔ e - e' ∈ L.Λ := by
  refine ⟨fun h => ?_, torusCstObj_eq L hsq hskew A δ h0 hmono d⟩
  have h2 : (QuotientAddGroup.mk (cstSc0 (A := A) δ h0 hmono e) : TorusX L A δ h0 hmono) =
      QuotientAddGroup.mk (cstSc0 (A := A) δ h0 hmono e') :=
    congrArg ULift.down (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  obtain ⟨l, hl, hle⟩ := QuotientAddGroup.eq.1 h2
  have : cstSc0 (A := A) δ h0 hmono l = cstSc0 (A := A) δ h0 hmono (e' - e) := by
    rw [map_sub]
    exact hle.trans (by abel)
  have hl' := cstSc0_injective A δ h0 hmono this
  rw [← neg_sub, ← hl']
  exact L.Λ.neg_mem hl

/-- The class `|[ξ_e]|` of `[ξ_e]` in the orbit space of the model. -/
abbrev torusψ (e : E) : (SEPT).X.OrbitSpace := (SEPT).X.π (cstT e)

theorem continuous_torusψ : Continuous (torusψ L hsq hskew A δ h0 hmono d) :=
  (SEPT).X.continuous_π.comp (continuous_torusCstObj L hsq hskew A δ h0 hmono d)

theorem torusψ_eq_iff {e e' : E} :
    torusψ L hsq hskew A δ h0 hmono d e = torusψ L hsq hskew A δ h0 hmono d e' ↔
      e - e' ∈ L.Λ :=
  ((torusSEP_π_injective L hsq hskew A δ h0 hmono d).eq_iff).trans
    (torusCstObj_eq_iff L hsq hskew A δ h0 hmono d)

/-- **`e ↦ |[ξ_e]|` is injective on every ball of radius `1/2`** (the points of `Λ` are
`1`-separated). -/
theorem injOn_torusψ_ball (e₀ : E) {r : ℝ} (hr : r ≤ 1 / 2) :
    InjOn (torusψ L hsq hskew A δ h0 hmono d) (Metric.ball e₀ r) := fun e he e' he' h => by
  have hm := (torusψ_eq_iff L hsq hskew A δ h0 hmono d).1 h
  by_contra hne
  have h1 := L.sep _ hm (sub_ne_zero.2 hne)
  have h2 : ‖e - e'‖ < 1 := by
    calc ‖e - e'‖ = dist e e' := (dist_eq_norm _ _).symm
      _ ≤ dist e e₀ + dist e' e₀ := dist_triangle_right _ _ _
      _ < r + r := add_lt_add he he'
      _ ≤ 1 := by linarith
  linarith

/-! ### The assembly -/

section Assembly

open Polyfold.EpGroupoid

local notation "ψT" => torusψ L hsq hskew A δ h0 hmono d

/-- **The integral over a solution set of the constant maps from local formulas** (Memoir
Theorem 1.12, p. 9; Theorem 9.5.4, 2021 p. 438, and Definition 9.5.6, p. 439): let `P` be an
oriented regular perturbation of the model `X_Ψ` whose support is the set of classes `[ξ_e]`, and
`g` a `Λ`-periodic function on `E`.  Suppose that near every `e₀` there is an oriented tame
structure at `[ξ_e₀]` describing the orientation of `P`, with sheets in the integration class,
whose constant maps are those of a ball `B(e₀, r)` on which `e ↦ |[ξ_e]|` is injective, and
whose local measure (9.20) of `|[ξ_{A'}]|` is `∫_{A'} g dμ` for the measurable `A' ⊆ B(e₀, r)`
with `[ξ_{A'}] ⊆ U(C)`; suppose also that `g` is integrable near every point.  Then
`∫_{(Θ, T̂)} ω = ∫_D g dμ` for the fundamental domain `D = torusDomain`. -/
theorem torus_integral_eq_of_local (hL : L.Cocompact) {m' : ℕ} {f : (SEPT).Obj → (SEPT).W}
    (P : OrientedRegularPerturbation (SEPT) f m')
    (hsupp : supp (fun z => (P.Λ (f z) : ℚ)) = range cstT)
    (w : (SEPT).baseEP.epFormsInfty (m' + 1)) (μ : Measure E) [VAddInvariantMeasure L.Λ E μ]
    (g : E → ℝ) (hg : ∀ (γ : L.Λ) e, g (γ +ᵥ e) = g e)
    (hloc : ∀ e₀ : E, ∃ r > 0, ∃ C : (SEPT).X.OrientedTameStructure (m' + 1)
        (fun z => (P.Λ (f z) : ℚ)) (cstT e₀),
      (∀ i, C.M i ∈ ((SEPT).baseEP.epFormsInftyEval (m' + 1)).sheets) ∧ C.Represents P.T ∧
      (∀ y ∈ C.U, y ∈ range cstT → ∃ e ∈ Metric.ball e₀ r, cstT e = y) ∧
      InjOn ψT (Metric.ball e₀ r) ∧
      ∀ A' ⊆ Metric.ball e₀ r ∩ cstT ⁻¹' C.U, MeasurableSet A' →
        C.localMeasure (((SEPT).baseEP.epFormsInftyEval (m' + 1)).sheetIntegration
          (Nat.succ_pos m')) w (ψT '' A') =
          ∫ e in A', g e ∂μ)
    (hint : ∀ e₀ : E, ∃ r > 0, IntegrableOn g (Metric.ball e₀ r) μ) :
    P.integral w = ∫ e in torusDomain L hL, g e ∂μ := by
  have := torusLattice_countable L
  set Θ : (SEPT).Obj → ℚ := fun z => (P.Λ (f z) : ℚ) with hΘ
  set D := torusDomain L hL with hDdef
  have hDm : MeasurableSet D := measurableSet_torusDomain L hL
  have hgD : IntegrableOn g D μ := integrableOn_of_isBounded (isBounded_torusDomain L hL) hint
  have hmemS : ∀ e, ψT e ∈ (SEPT).X.orbitSupp Θ := fun e =>
    ⟨cstT e, by rw [hsupp]; exact mem_range_self e, rfl⟩
  let ψ' : E → (SEPT).X.orbitSupp Θ := fun e => ⟨ψT e, hmemS e⟩
  have hψ' : Continuous ψ' :=
    (continuous_torusψ L hsq hskew A δ h0 hmono d).subtype_mk _
  have hmeas : ∀ K, MeasurableSet[borel ((SEPT).X.orbitSupp Θ)] K → MeasurableSet (ψ' ⁻¹' K) :=
    fun K hK => by
      have h := hψ'.borel_measurable hK
      rwa [← BorelSpace.measurable_eq] at h
  have hψ'per : ∀ (γ : L.Λ) e, ψ' (γ +ᵥ e) = ψ' e := fun γ e => Subtype.ext
    ((torusψ_eq_iff L hsq hskew A δ h0 hmono d).2 (by
      change (γ : E) + e - e ∈ L.Λ
      rw [add_sub_cancel_right]; exact γ.2))
  unfold OrientedRegularPerturbation.integral
  have key := EpLocal.tameBranchedIntegral_eq_of_local ((SEPT).baseEP.epFormsInftyEval (m' + 1))
    (Nat.succ_pos m') P.isBranched P.isCompact P.isOrientation P.loc w
    (fun K => ∫ e in D ∩ ψ' ⁻¹' K, g e ∂μ)
    (by simp) (fun K₁ K₂ hK₁ hK₂ hdis => by
      rw [preimage_union, inter_union_distrib_left]
      exact setIntegral_union (disjoint_left.2 fun e h1 h2 =>
          disjoint_left.1 hdis h1.2 h2.2) (hDm.inter (hmeas K₂ hK₂))
        (hgD.mono_set inter_subset_left) (hgD.mono_set inter_subset_left))
    (fun s => ?_)
  · rw [key, preimage_univ, inter_univ]
  obtain ⟨_, ⟨y, hy, hys⟩⟩ := s
  rw [hsupp] at hy
  obtain ⟨e₀, rfl⟩ := hy
  obtain ⟨r, hr, C, hS, hCT, hUc, hinj, hform⟩ := hloc e₀
  refine ⟨Subtype.val ⁻¹' ((SEPT).X.π '' C.U),
    ((SEPT).X.proposition_7_1_8 _ C.isOpen_U).preimage continuous_subtype_val,
    ⟨cstT e₀, C.mem_U, hys⟩, cstT e₀, C, hS, hCT, image_preimage_subset _ _, fun K hK hKO => ?_⟩
  -- the points of `K` are the classes of the constant maps of the ball
  have hball : ∀ t ∈ K, ∃ e ∈ Metric.ball e₀ r, ψ' e = t := fun t ht => by
    obtain ⟨y', hy'U, hy't⟩ := hKO ht
    obtain ⟨z, hz, hzt⟩ := t.2
    have hyz : y' = z := torusSEP_π_injective L hsq hskew A δ h0 hmono d (hy't.trans hzt.symm)
    rw [hsupp] at hz
    obtain ⟨e, he, hey⟩ := hUc y' hy'U (hyz ▸ hz)
    exact ⟨e, he, Subtype.ext (by
      change (SEPT).X.π (cstT e) = t.1
      rw [hey]; exact hy't)⟩
  set A' := Metric.ball e₀ r ∩ ψ' ⁻¹' K with hA'def
  have hA'm : MeasurableSet A' := Metric.isOpen_ball.measurableSet.inter (hmeas K hK)
  have himg : ψT '' A' = Subtype.val '' K := by
    ext t
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨ψ' e, he.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨e, he, het⟩ := hball t ht
      exact ⟨e, ⟨he, by rw [mem_preimage, het]; exact ht⟩, congrArg Subtype.val het⟩
  have hsat : ψ' ⁻¹' K = {e | ∃ γ : L.Λ, γ +ᵥ e ∈ A'} := by
    ext e
    constructor
    · intro he
      obtain ⟨a, ha, hae⟩ := hball _ he
      have hd : a - e ∈ L.Λ :=
        (torusψ_eq_iff L hsq hskew A δ h0 hmono d).1 (congrArg Subtype.val hae)
      refine ⟨⟨a - e, hd⟩, ?_⟩
      change a - e + e ∈ A'
      rw [sub_add_cancel]
      exact ⟨ha, by rw [mem_preimage, hae]; exact he⟩
    · rintro ⟨γ, hγ⟩
      rw [mem_preimage, ← hψ'per γ e]
      exact hγ.2
  have hdisj : ∀ (γ : L.Λ), ∀ a ∈ A', γ +ᵥ a ∈ A' → γ = 0 := fun γ a ha hγa => by
    have h1 : ψT (γ +ᵥ a) = ψT a := congrArg Subtype.val (hψ'per γ a)
    have h2 := hinj hγa.1 ha.1 h1
    change (γ : E) + a = a at h2
    exact Subtype.ext (by simpa using h2)
  have hA'U : A' ⊆ Metric.ball e₀ r ∩ cstT ⁻¹' C.U := fun e he => by
    refine ⟨he.1, ?_⟩
    obtain ⟨y', hy'U, hy't⟩ := hKO he.2
    have : y' = cstT e := torusSEP_π_injective L hsq hskew A δ h0 hmono d hy't
    rw [mem_preimage, ← this]; exact hy'U
  rw [← himg, hform A' hA'U hA'm, hsat,
    setIntegral_inter_saturation hDm (existsUnique_vadd_mem_torusDomain L hL) hA'm hdisj hg]

end Assembly

end GWMemoir
