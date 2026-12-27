import SFT.SectionIndex.ConstraintIndex
import SFT.SectionIndex.GermIndexCR
import SFT.Building.FilledFredholmGlobal

/-!
# The index of the filled section at the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), Proposition 1.7.1; HWZ, *Polyfold and Fredholm
Theory* (Springer 2021), Definition 6.2.1.

The parameters of the filled section are `((r, a, k), v)`: the gluing parameters `r` of the interfaces and `a` of the nodes inside the floors, a pair `k = (n, h)` of parameters `n` at the punctures and a section `h` which
satisfies the linear conditions, and a deformation `v` of the surface. Along the sections `h` with `r = 0`, `a = 0`, `n = 0`, `v = 0` the derivative at the centre is the linearized Cauchy–Riemann operator and an sc⁺-operator. So the index
is the one of this operator on the sections which vanish at the punctures, plus the number of the parameters, minus the number of the conditions.

* `kParam`: the parameters `(r, a, v, n)`; `kLine`: the inclusion of the sections with the linear conditions; `range_kLine`, `surjective_kParam`.
* **`IsReadSection.scDeriv_kLine`**: the derivative along the sections.
* **`IsReadSection.fredholmIndex_centre`**: the index of the derivative at the centre.
* **`hasGermIndex_centre`**: so the index of the Cauchy–Riemann section over the space of the chart at the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable (X : ChartData δ) (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u)

/-! ## 1. The parameters and the sections -/

/-- The space of the sections which vanish at the punctures. -/
abbrev SecX : ScBanach := EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)

/-- The space of the parameters `(r, a, v, n)`. -/
abbrev ParX : Type := ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × X.𝓕.DefPar) × NPar X.B

/-- **The parameters** of a point. -/
def kParam : (KSrc X 𝒜 h) 0 →ₗ[ℝ] ParX X where
  toFun p := ((p.1.1, p.1.2.1, p.2), SecSp.par (kerIncl X 𝒜 h 0 p.1.2.2))
  map_add' p q := Prod.ext rfl (congrArg SecSp.par (map_add (kerIncl X 𝒜 h 0) p.1.2.2 q.1.2.2))
  map_smul' c p := Prod.ext rfl (congrArg SecSp.par (map_smul (kerIncl X 𝒜 h 0) c p.1.2.2))

/-- The inclusion `w ↦ (0, w)`, projected to the kernel of the conditions. -/
def lineOp : ScOperator (SecX X 𝒜 h) (KSrc X 𝒜 h) where
  lvl m := (ContinuousLinearMap.inl ℝ _ _).comp ((ContinuousLinearMap.inr ℝ _ _).comp ((ContinuousLinearMap.inr ℝ _ _).comp ((kerProj X 𝒜 h m).comp (ContinuousLinearMap.inr ℝ (NPar X.B) ((SecX X 𝒜 h) m)))))
  incl_comm m x := Prod.ext (Prod.ext rfl (Prod.ext rfl ((kerProj X 𝒜 h).incl_comm m (0, x)))) rfl

/-- **The inclusion of the sections with the linear conditions.** -/
def kLine : LinearMap.ker (conV X 𝒜 h).toLinearMap →ₗ[ℝ] (KSrc X 𝒜 h) 0 := (lineOp X 𝒜 h 0 : (SecX X 𝒜 h) 0 →ₗ[ℝ] (KSrc X 𝒜 h) 0).comp (Submodule.subtype _)

variable {X 𝒜 h}

theorem lineOp_apply (w : (SecX X 𝒜 h) 0) : lineOp X 𝒜 h 0 w = ((0, 0, kerProj X 𝒜 h 0 (SecSp.mk 0 w)), 0) := rfl

theorem kerIncl_line {w : (SecX X 𝒜 h) 0} (hw : conV X 𝒜 h w = 0) : kerIncl X 𝒜 h 0 (kerProj X 𝒜 h 0 (SecSp.mk 0 w)) = SecSp.mk 0 w := kerIncl_proj ((conV_eq_zero_iff w).1 hw)

/-- The conditions concern the section only. -/
theorem conMap_mk (m : NPar X.B) (w : (SecX X 𝒜 h) 0) : conMap 𝒜 h X.K (SecSp.mk m w) = conMap 𝒜 h X.K (SecSp.mk 0 w) := by
  rw [← sub_eq_zero, ← map_sub, conMap_eq_zero_iff]
  have hv : ∀ y, SecSp.val (SecSp.mk m w - SecSp.mk 0 w : (SecSp 𝒜 h) 0) y = 0 := fun y => by
    change SecSp.valL 𝒜 h y (SecSp.mk m w - SecSp.mk 0 w) = 0
    rw [map_sub, sub_eq_zero]; rfl
  refine ⟨fun i => ?_, fun z _ => ?_⟩
  · rw [meanL_apply, Finset.sum_eq_zero fun y _ => by rw [hv y]; rfl, mul_zero]
  · rw [hv z]; exact ⟨map_zero _, fun _ _ => rfl⟩

theorem injective_kLine : Injective (kLine X 𝒜 h) := fun w w' e => by
  have h1 : kerProj X 𝒜 h 0 (SecSp.mk 0 w.1) = kerProj X 𝒜 h 0 (SecSp.mk 0 w'.1) := congrArg (fun p : (KSrc X 𝒜 h) 0 => p.1.2.2) e
  have h2 := congrArg (kerIncl X 𝒜 h 0) h1
  rw [kerIncl_line w.2, kerIncl_line w'.2] at h2
  exact Subtype.ext (congrArg SecSp.sect h2)

theorem range_kLine : LinearMap.range (kLine X 𝒜 h) = LinearMap.ker (kParam X 𝒜 h) := by
  ext p
  constructor
  · rintro ⟨w, rfl⟩
    exact Prod.ext rfl (congrArg SecSp.par (kerIncl_line w.2))
  · intro hp
    have h1 : ((p.1.1, p.1.2.1, p.2), SecSp.par (kerIncl X 𝒜 h 0 p.1.2.2)) = (0 : ParX X) := hp
    have h2 : SecSp.mk 0 (SecSp.sect (kerIncl X 𝒜 h 0 p.1.2.2)) = kerIncl X 𝒜 h 0 p.1.2.2 := Prod.ext (congrArg Prod.snd h1).symm rfl
    have h3 : conV X 𝒜 h (SecSp.sect (kerIncl X 𝒜 h 0 p.1.2.2)) = 0 := (conV_eq_zero_iff _).2 (by rw [h2]; exact conMap_kerIncl _)
    refine ⟨⟨_, h3⟩, ?_⟩
    change lineOp X 𝒜 h 0 (SecSp.sect (kerIncl X 𝒜 h 0 p.1.2.2)) = p
    rw [lineOp_apply, h2, kerProj_incl]
    exact Prod.ext (Prod.ext (congrArg (fun q : ParX X => q.1.1) h1).symm (Prod.ext (congrArg (fun q : ParX X => q.1.2.1) h1).symm rfl)) (congrArg (fun q : ParX X => q.1.2.2) h1).symm

theorem surjective_kParam : Surjective (kParam X 𝒜 h) := by
  rintro ⟨⟨r, a, v⟩, m⟩
  have h1 : conMap 𝒜 h X.K (SecSp.mk m 0) = 0 := (conMap_mk m 0).trans (map_zero _)
  exact ⟨((r, a, kerProj X 𝒜 h 0 (SecSp.mk m 0)), v), Prod.ext rfl (congrArg SecSp.par (kerIncl_proj h1))⟩

/-- The smooth sections with the linear conditions are dense in the sections with these conditions. -/
theorem ker_subset_closure : {w : (SecX X 𝒜 h) 0 | conV X 𝒜 h w = 0} ⊆ closure {w | conV X 𝒜 h w = 0 ∧ w ∈ (SecX X 𝒜 h).smooth} := fun w hw =>
  (ScBanach.exists_split_ker (G := SecX X 𝒜 h) (conV X 𝒜 h)).choose_spec.2.2.2.1.2 0 hw

/-! ## 2. The derivative along the sections -/

variable {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W W₀ : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

/-- **The derivative at the centre along the sections** is the linearized Cauchy–Riemann operator and an sc⁺-operator. -/
theorem IsReadSection.scDeriv_kLine (hf : IsReadSection Fc D f W s₂) (hs : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) (hW₀ : IsOpen W₀) (hcW₀ : kcen X 𝒜 h ∈ W₀) (hsub : W₀ ⊆ W)
    {T₀ : ScOperator (SecX X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl)}
    (hT₀ : ∀ m v y, (mapBundle 𝒜 h).ev le_rfl m y (T₀ m v) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) (fun z => sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z v) y) :
    IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h) (fun v => f (kcen X 𝒜 h + v) - f (kcen X 𝒜 h)) ∧
    ∃ Z : ScPlus (SecX X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl), ∀ w : (SecX X 𝒜 h) 0, conV X 𝒜 h w = 0 →
      scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h) (fun v => f (kcen X 𝒜 h + v) - f (kcen X 𝒜 h)) 0 (lineOp X 𝒜 h 0 w) = (T₀ + Z.toScOperator) 0 w := by
  have hb : f (kcen X 𝒜 h) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth := mem_smooth_kcen hf.smooth hf.cen_mem
  obtain ⟨Z, hZ⟩ := hf.exists_hasDerivAt_line hs hb
  set U : Set ((KSrc X 𝒜 h) 0) := {v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h with hU
  obtain ⟨q1, q2⟩ := GaugeOps.isRelOpen_kcen (X := X) (𝒜 := 𝒜) (h := h) hW₀
  set k : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0 := fun v => f (kcen X 𝒜 h + v) - f (kcen X 𝒜 h) with hk
  have hks : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U k := by
    have h1 : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U fun v => f (kcen X 𝒜 h + v) :=
      IsScSmooth.comp q1.isScDomain (isRelOpen_kquad hf.isOpen).isScDomain hf.smooth (GaugeOps.isScSmooth_trans q1 kcen_mem_smooth) fun v hv => ⟨hsub (q2 hv).1, (q2 hv).2⟩
    exact h1.sub q1.isScDomain (isScSmooth_const_of_mem_smooth q1.isScDomain hb)
  refine ⟨hks, Z, ?_⟩
  set T := scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U k 0 with hT
  -- on the smooth sections
  have key : ∀ w : (SecX X 𝒜 h) 0, conV X 𝒜 h w = 0 → w ∈ (SecX X 𝒜 h).smooth → T (lineOp X 𝒜 h 0 w) = (T₀ + Z.toScOperator) 0 w := fun w hw hws => by
    obtain ⟨w₁, hw₁⟩ := (SecX X 𝒜 h).mem_smooth_iff.1 hws 1
    have e1 : (KSrc X 𝒜 h).toBase 1 (lineOp X 𝒜 h 1 w₁) = lineOp X 𝒜 h 0 w := by rw [ScOperator.toBase_comm, hw₁]
    set κ := kerProj X 𝒜 h 0 (SecSp.mk 0 w) with hκ
    have hl : ∀ t : ℝ, kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 (0 + t • lineOp X 𝒜 h 1 w₁) = lineK κ t := fun t => by
      rw [zero_add, map_smul, e1, lineOp_apply, ← hκ]
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) ?_
      · change (0 : Fin X.B.top → ℝ) + t • 0 = 0; rw [smul_zero, add_zero]
      · change (0 : FloorNode X.B → ℂ) + t • 0 = 0; rw [smul_zero, add_zero]
      · change (0 : X.𝓕.DefPar) + t • 0 = 0; rw [smul_zero, add_zero]
    have h0 : (KSrc X 𝒜 h).toBase 1 0 ∈ U := by
      rw [map_zero]
      exact ⟨by change kcen X 𝒜 h + 0 ∈ W₀; rwa [add_zero], fun _ => le_rfl⟩
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (KSrc X 𝒜 h).toBase 1 (0 + t • lineOp X 𝒜 h 1 w₁) ∈ U := by
      have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), lineK κ t ∈ W₀ := ((tendsto_lineK κ).mono_right nhdsWithin_le_nhds).eventually (hW₀.mem_nhds hcW₀)
      filter_upwards [h1] with t ht
      refine ⟨by change _ + _ ∈ W₀; rw [hl t]; exact ht, (kcen_add_mem _).1 ?_⟩
      rw [hl t]; exact fun _ => le_rfl
    have hd : HasDerivAt (fun t : ℝ => k ((KSrc X 𝒜 h).toBase 1 (0 + t • lineOp X 𝒜 h 1 w₁))) (T (lineOp X 𝒜 h 0 w)) 0 := by
      have h1 := hks.isSc1.isSc1With_scDeriv.hasFDerivWithinAt (0 : (KSrc X 𝒜 h) 1) h0
      have h2 : HasDerivAt (fun t : ℝ => (0 : (KSrc X 𝒜 h) 1) + t • lineOp X 𝒜 h 1 w₁) (lineOp X 𝒜 h 1 w₁) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (lineOp X 𝒜 h 1 w₁)).const_add (0 : (KSrc X 𝒜 h) 1)
      have h3 : HasFDerivWithinAt (k ∘ (KSrc X 𝒜 h).toBase 1) (T.comp ((KSrc X 𝒜 h).toBase 1)) ((KSrc X 𝒜 h).lvlSet U 1) (0 + (0 : ℝ) • lineOp X 𝒜 h 1 w₁) := by rwa [zero_smul, add_zero]
      have h4 := HasFDerivWithinAt.comp_hasDerivAt (l := k ∘ (KSrc X 𝒜 h).toBase 1) (0 : ℝ) h3 h2 hev
      rw [ContinuousLinearMap.comp_apply, e1] at h4
      exact h4
    have hpar : SecSp.par (kerIncl X 𝒜 h 0 κ) = 0 := congrArg SecSp.par (kerIncl_line hw)
    refine (mapBundle 𝒜 h).ev_inj (hℓ := le_rfl) fun y => ?_
    by_cases hy : y ∈ (endSystem δ X.hB).pts
    · rw [((mapBundle 𝒜 h).ev_mem_forms (T (lineOp X 𝒜 h 0 w))).1.zero y hy, ((mapBundle 𝒜 h).ev_mem_forms ((T₀ + Z.toScOperator) 0 w)).1.zero y hy]
    · have h1 := (evM 𝒜 h y).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
      have h2 := (hZ κ hpar y hy).sub_const (evM 𝒜 h y (f (kcen X 𝒜 h)))
      have h3 := h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => by
        change evM 𝒜 h y (f (kcen X 𝒜 h + _) - f (kcen X 𝒜 h)) = _
        rw [hl t, map_sub]))
      refine h3.trans ?_
      rw [show kerIncl X 𝒜 h 0 κ = SecSp.mk 0 w from kerIncl_line hw]
      change _ = (mapBundle 𝒜 h).ev le_rfl 0 y (T₀ 0 w + ((mapBundle 𝒜 h).sp 2 le_rfl).toBase 1 (Z 0 w))
      rw [map_add, hT₀, (mapBundle 𝒜 h).ev_base]
      rfl
  -- on all sections with the conditions
  intro w hw
  have hcl : IsClosed {w : (SecX X 𝒜 h) 0 | T (lineOp X 𝒜 h 0 w) = (T₀ + Z.toScOperator) 0 w} := isClosed_eq (T.continuous.comp (lineOp X 𝒜 h 0).continuous) ((T₀ + Z.toScOperator) 0).continuous
  exact hcl.closure_subset_iff.2 (fun _ hw => key _ hw.1 hw.2) (ker_subset_closure hw)

/-! ## 3. The index -/

/-- **The index of the derivative at the centre**: the index of the linearized Cauchy–Riemann operator on the sections which vanish at the punctures, plus the number of the parameters, minus the number of the conditions. -/
theorem IsReadSection.fredholmIndex_centre (hf : IsReadSection Fc D f W s₂) (hs : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) (hW₀ : IsOpen W₀) (hcW₀ : kcen X 𝒜 h ∈ W₀) (hsub : W₀ ⊆ W)
    {T₀ : ScOperator (SecX X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl)}
    (hT₀ : ∀ m v y, (mapBundle 𝒜 h).ev le_rfl m y (T₀ m v) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) (fun z => sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z v) y) (hT₀F : (T₀ 0).IsFredholm)
    (hT : (scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h) (fun v => f (kcen X 𝒜 h + v) - f (kcen X 𝒜 h)) 0).IsFredholm) :
    fredholmIndex (scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h) (fun v => f (kcen X 𝒜 h + v) - f (kcen X 𝒜 h)) 0) =
      fredholmIndex (T₀ 0) + finrank ℝ (ParX X) - (X.B.top + 1 + 2 * X.K.pts.card) := by
  obtain ⟨-, Z, hZ⟩ := hf.scDeriv_kLine hs hW₀ hcW₀ hsub hT₀
  have hc := Z.isCompactOperator 0
  have h1 : ((T₀ + Z.toScOperator) 0).IsFredholm := isFredholm_add_isCompactOperator hT₀F hc
  have h2 : fredholmIndex ((T₀ + Z.toScOperator) 0) = fredholmIndex (T₀ 0) := fredholmIndex_add_isCompactOperator hT₀F hc
  have h3 := linIndex_constrained (IsFredholm.hasFiniteIndex hT) (IsFredholm.hasFiniteIndex h1) (c := (conV X 𝒜 h).toLinearMap) surjective_conV (q := kParam X 𝒜 h) surjective_kParam
    (i := kLine X 𝒜 h) injective_kLine range_kLine fun w => hZ w.1 w.2
  rw [finrank_conV] at h3
  rw [← h2]
  refine h3.trans ?_
  push_cast
  rfl

/-- **The index of the Cauchy–Riemann section at the centre of a full chart** at a building of all classes. -/
theorem hasGermIndex_centre (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (C : SecCoord X 𝒜 h) (hL : LinkNear C) (D : X.CRData) {T₀ : ScOperator (SecX X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl)}
    (hT₀ : ∀ m v y, (mapBundle 𝒜 h).ev le_rfl m y (T₀ m v) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) (fun z => sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z v) y) (hT₀F : (T₀ 0).IsFredholm) (o₀ : X.O) :
    (D.model.bundle o₀).HasGermIndex (D.model.sec D.model_sec) (ULift.up ⟨X.center, X.center_mem⟩) (fredholmIndex (T₀ 0) + finrank ℝ (ParX X) - (X.B.top + 1 + 2 * X.K.pts.card)) := by
  have hs := rest_smooth hB
  obtain ⟨Fc⟩ := exists_fibreChange (C := C) hs
  obtain ⟨f, W, s₂, hf⟩ := exists_isFilledSection hL Fc D
  obtain ⟨G⟩ := nonempty_gaugeOps Fc
  obtain ⟨W', -, S, -, -, h1, -⟩ := exists_isReadSection hf G
  obtain ⟨W₀, a1, a2, a3, a4⟩ := exists_isConjugateToBasicGerm_kcen hB h1
  obtain ⟨q1, q2⟩ := GaugeOps.isRelOpen_kcen (X := X) (𝒜 := 𝒜) (h := h) a1
  have h0 : (0 : (KSrc X 𝒜 h) 0) ∈ {v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h := ⟨by change kcen X 𝒜 h + 0 ∈ W₀; rwa [add_zero], fun _ => le_rfl⟩
  obtain ⟨b1, -⟩ := h1.scDeriv_kLine hs a1 a2 a3 hT₀
  have b0 : (fun v => G.tgtInv (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h + v)) - G.tgtInv (kcen X 𝒜 h) 0 (f (kcen X 𝒜 h))) 0 = 0 := by
    change G.tgtInv (kcen X 𝒜 h + 0) 0 (f (kcen X 𝒜 h + 0)) - _ = 0
    rw [add_zero, sub_self]
  have b2 := hasConjIndex_of_isConjugate a4 q1 h0 b1 b0
  have b3 := (b2.fredholmIndex_eq q1 h0 b1 b0).1
  rw [h1.fredholmIndex_centre hs a1 a2 a3 hT₀ hT₀F b3] at b2
  -- the value at the centre as an sc⁺-section
  have e0 : G.tgtInv (kcen X 𝒜 h) 0 (f (kcen X 𝒜 h)) = f (kcen X 𝒜 h) := (G.tgt_kcen 0 _).2
  have hsm : f (kcen X 𝒜 h) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth := mem_smooth_kcen hf.smooth hf.cen_mem
  obtain ⟨w, hw⟩ := ((mapBundle 𝒜 h).sp 2 le_rfl).mem_smooth_iff.1 hsm 1
  have hws : (w : ((mapBundle 𝒜 h).sp 2 le_rfl).shift 0) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).shift.smooth := by
    refine (ScScale.mem_smooth_iff _).2 fun m => ?_
    obtain ⟨z, hz⟩ := ((mapBundle 𝒜 h).sp 2 le_rfl).mem_smooth_iff.1 hsm (m + 1)
    refine ⟨z, ((mapBundle 𝒜 h).sp 2 le_rfl).toBase_injective 1 ?_⟩
    exact (((mapBundle 𝒜 h).sp 2 le_rfl).shift_toBase m z).symm.trans (hz.trans hw.symm)
  refine hf.hasGermIndex_model G a1 a2 (s₁ := fun _ => w) (isScSmooth_const_of_mem_smooth (G := KSrc X 𝒜 h) q1.isScDomain hws) hw ?_ o₀
  have e1 : (fun v => G.tgtInv (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h + v)) - G.tgtInv (kcen X 𝒜 h) 0 (f (kcen X 𝒜 h))) =
      fun v => G.tgtInv (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h + v)) - ((mapBundle 𝒜 h).sp 2 le_rfl).toBase 1 w := by rw [e0, hw]
  exact e1 ▸ b2

end SFT.Filler
