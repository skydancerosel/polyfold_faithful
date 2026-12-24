import GWMemoir.General.SectionIso
import Polyfold.Chapter2.TangentBundle

/-!
# The linear constraints: the sc-Banach space `E_u`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 68: for a finite set `Σ` of
points of `S` and subspaces `H_{u(z)} ⊆ T_{u(z)}Q`, `z ∈ Σ`, the sections with `η(z) ∈ H_{u(z)}`,
`z ∈ Σ`, are an sc-subspace `E_u` of finite codimension of `H^{3,δ₀}_c(S, u^*TQ)`.

* **`exists_ker_splitting`**: the kernel of a bounded linear map of an sc-Banach space into a
  finite-dimensional space is an sc-subspace with a finite-dimensional sc-complement of smooth
  points; `isScSubspace_map`: an sc-subspace of an sc-subspace is an sc-subspace.
* `HolAtlas.evalOp y`: the evaluation `η ↦ η(y)`, an sc-operator to `E`;
  `HolAtlas.isScSmooth_evalOp`.
* **`HolAtlas.constraints_splitting`**: `E_u` is an sc-subspace of the section space, with a
  finite-dimensional complement of smooth sections.
* **`HolAtlas.constraintsDense`**, **`HolAtlas.constraintBanach`**: `E_u` as an sc-Banach space.
* `HolAtlas.isoOp_mem_constraintSpace`, **`HolAtlas.exists_constraintIso`**: an isomorphism which
  preserves the constraints acts on the spaces `E_u`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

/-! ## 1. Finite-dimensional conditions on an sc-Banach space -/

section Abstract

variable {F : ScBanach} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- A bounded map to a finite-dimensional space has a linear right inverse on its range with values
in the smooth points. -/
theorem exists_smooth_rightInverse (L : F 0 →L[ℝ] W) :
    ∃ R : LinearMap.range (L : F 0 →ₗ[ℝ] W) →ₗ[ℝ] F 0,
      (∀ w, L (R w) = w) ∧ ∀ w, R w ∈ F.smooth := by
  let L' : F.smooth →ₗ[ℝ] W := (L : F 0 →ₗ[ℝ] W).comp F.smooth.subtype
  have h1 : LinearMap.range (L : F 0 →ₗ[ℝ] W) ≤ LinearMap.range L' := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ closure (F.smooth : Set (F 0)) := by
      have := F.dense_smooth 0
      rw [ScScale.smoothLvl_zero] at this
      exact this x
    have h2 : L x ∈ closure (L '' (F.smooth : Set (F 0))) :=
      image_closure_subset_closure_image L.continuous ⟨x, hx, rfl⟩
    have h3 : (L '' (F.smooth : Set (F 0))) ⊆ (LinearMap.range L' : Set W) := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
    exact ((LinearMap.range L').closed_of_finiteDimensional.closure_subset_iff.2 h3) h2
  obtain ⟨g, hg⟩ := L'.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict L')
  refine ⟨(F.smooth.subtype.comp g).comp (Submodule.inclusion h1), fun w => ?_, fun w =>
    (g (Submodule.inclusion h1 w)).2⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hg (Submodule.inclusion h1 w))

/-- **The kernel of a bounded linear map into a finite-dimensional space** is an sc-subspace, with
a finite-dimensional sc-complement which consists of smooth points. -/
theorem exists_ker_splitting (L : F 0 →L[ℝ] W) : ∃ G : Submodule ℝ (F 0),
    FiniteDimensional ℝ G ∧ G ≤ F.smooth ∧ F.IsScSplitting (LinearMap.ker (L : F 0 →ₗ[ℝ] W)) G := by
  obtain ⟨R, hR, hRs⟩ := exists_smooth_rightInverse L
  have hG : LinearMap.range R ≤ F.smooth := by rintro _ ⟨w, rfl⟩; exact hRs w
  let ρ : F 0 →ₗ[ℝ] LinearMap.range (L : F 0 →ₗ[ℝ] W) := (L : F 0 →ₗ[ℝ] W).rangeRestrict
  have hρ : ∀ x, L (R (ρ x)) = L x := fun x => hR _
  -- the lift of `R` to the levels
  have hlift : ∀ m, ∃ Rm : LinearMap.range (L : F 0 →ₗ[ℝ] W) →ₗ[ℝ] F m,
      ∀ w, F.toBase m (Rm w) = R w := fun m => by
    let e := LinearEquiv.ofInjective (F.toBase m : F m →ₗ[ℝ] F 0) (F.toBase_injective m)
    have h1 : ∀ w, R w ∈ LinearMap.range (F.toBase m : F m →ₗ[ℝ] F 0) := fun w =>
      F.mem_smooth_iff.1 (hRs w) m
    refine ⟨(e.symm : _ →ₗ[ℝ] F m).comp (R.codRestrict _ h1), fun w => ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨R w, h1 w⟩)
  choose Rm hRm using hlift
  refine ⟨LinearMap.range R, inferInstance, hG, ⟨?_, fun m => ?_⟩, ⟨?_, fun m => ?_⟩, fun m => ?_⟩
  · exact L.isClosed_ker
  · intro x hx
    let P : F m → F m := fun x => x - Rm m (ρ (F.toBase m x))
    have hP : Continuous P := by
      refine continuous_id.sub ((Rm m).continuous_of_finiteDimensional.comp
        (Continuous.subtype_mk (L.continuous.comp (F.toBase m).continuous) _))
    have hPx : P x = x := by
      have h1 : ρ (F.toBase m x) = 0 := Subtype.ext hx
      simp only [P, h1, map_zero, sub_zero]
    have h2 : P x ∈ closure (P '' F.smoothLvl m) :=
      image_closure_subset_closure_image hP ⟨x, F.dense_smooth m x, rfl⟩
    rw [hPx] at h2
    refine closure_mono ?_ h2
    rintro _ ⟨y, hy, rfl⟩
    have hb : F.toBase m (P y) = F.toBase m y - R (ρ (F.toBase m y)) := by
      simp only [P, map_sub, hRm]
    refine ⟨?_, ?_⟩
    · change L (F.toBase m (P y)) = 0
      rw [hb, map_sub, hρ, sub_self]
    · change F.toBase m (P y) ∈ F.smooth
      rw [hb]
      exact F.smooth.sub_mem hy (hRs _)
  · exact (LinearMap.range R).closed_of_finiteDimensional
  · exact fun x hx => subset_closure ⟨hx, hG hx⟩
  · refine ⟨disjoint_iff_inf_le.2 fun x hx => ?_, codisjoint_iff_le_sup.2 fun x _ => ?_⟩
    · obtain ⟨w, hw⟩ := hx.2
      have h1 : L (F.toBase m x) = 0 := hx.1
      have h2 : w = 0 := Subtype.ext (by
        have := hR w
        rw [hw] at this
        exact this.symm.trans h1)
      rw [h2, map_zero] at hw
      exact F.toBase_injective m (hw.symm.trans (map_zero _).symm)
    · refine Submodule.mem_sup.2 ⟨x - Rm m (ρ (F.toBase m x)), ?_, Rm m (ρ (F.toBase m x)),
        ⟨_, (hRm m _).symm⟩, sub_add_cancel _ _⟩
      change L (F.toBase m (x - Rm m (ρ (F.toBase m x)))) = 0
      rw [map_sub, hRm, map_sub, hρ, sub_self]

/-- **An sc-subspace of an sc-subspace is an sc-subspace.** -/
theorem isScSubspace_map {E : ScBanach} {A : Submodule ℝ (E 0)} (hA : E.IsScSubspace A)
    {K : Submodule ℝ ((E.ofSubspace hA) 0)} (hK : (E.ofSubspace hA).IsScSubspace K)
    {B : Submodule ℝ (E 0)}
    (hB : ∀ x : E 0, x ∈ B ↔ ∃ h : x ∈ A, (⟨x, h⟩ : (E.ofSubspace hA) 0) ∈ K) :
    E.IsScSubspace B := by
  have he : ∀ (m : ℕ) (y : (E.ofSubspace hA) m) (h : E.toBase m y.1 ∈ A),
      (⟨E.toBase m y.1, h⟩ : (E.ofSubspace hA) 0) = (E.ofSubspace hA).toBase m y := fun m y h =>
    Subtype.ext (p := fun z : E 0 => z ∈ E.levelSub A 0)
      (E.ofSubspaceScale_coe_toBase hA.1 m y).symm
  refine ⟨?_, fun m x hx => ?_⟩
  · have h1 : (B : Set (E 0)) = (Subtype.val : A → E 0) '' {a | (show (E.ofSubspace hA) 0 from
        ⟨a.1, a.2⟩) ∈ K} := by
      ext x
      constructor
      · intro hx
        obtain ⟨h, hk⟩ := (hB x).1 hx
        exact ⟨⟨x, h⟩, hk, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact (hB _).2 ⟨a.2, ha⟩
    rw [h1]
    exact hA.1.isClosedEmbedding_subtypeVal.isClosedMap _ hK.1
  · obtain ⟨h, hk⟩ := (hB _).1 hx
    let x' : (E.ofSubspace hA) m := ⟨x, h⟩
    have hx' : x' ∈ (E.ofSubspace hA).levelSub K m := by
      rw [ScBanach.mem_levelSub]
      rw [← he m x' h]
      exact hk
    have h2 := image_closure_subset_closure_image
      (continuous_subtype_val (p := fun z : E m => z ∈ E.levelSub A m)) ⟨x', hK.2 m hx', rfl⟩
    refine closure_mono ?_ h2
    rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
    have hy3 : (E.ofSubspace hA).toBase m y ∈ K := hy1
    rw [← he m y y.2] at hy3
    exact ⟨(hB _).2 ⟨y.2, hy3⟩, (E.mem_ofSubspaceScale_smoothLvl hA.1 m y).1 hy2⟩

/-- **The restriction of an sc-isomorphism to sc-subspaces.** -/
theorem exists_scIso_restrict {E F : ScBanach} {A A' : Submodule ℝ (E 0)} {B B' : Submodule ℝ (F 0)}
    (hA : E.IsScSubspace A) (hA' : E.IsScSubspace A') (hB : F.IsScSubspace B)
    (hB' : F.IsScSubspace B') (hAA : A' ≤ A) (hBB : B' ≤ B)
    (T : ScIso (E.ofSubspace hA) (F.ofSubspace hB))
    (hT : ∀ x : (E.ofSubspace hA) 0, x.1 ∈ A' ↔ (T 0 x).1 ∈ B') :
    ∃ S : ScIso (E.ofSubspace hA') (F.ofSubspace hB'), ∀ m (x : (E.ofSubspace hA') m),
      (S m x).1 = (T m ⟨x.1, hAA x.2⟩).1 := by
  have hmem : ∀ m (x : (E.ofSubspace hA) m), F.toBase m (T m x).1 =
      (T 0 ((E.ofSubspace hA).toBase m x)).1 := fun m x => by
    rw [← T.toBase_comm]; exact (F.ofSubspaceScale_coe_toBase hB.1 m (T m x)).symm
  have hb : ∀ m (x : (E.ofSubspace hA) m), ((E.ofSubspace hA).toBase m x).1 = E.toBase m x.1 :=
    fun m x => E.ofSubspaceScale_coe_toBase hA.1 m x
  have h1 : ∀ m (x : (E.ofSubspace hA) m), x.1 ∈ E.levelSub A' m ↔ (T m x).1 ∈ F.levelSub B' m :=
    fun m x => by
      rw [ScBanach.mem_levelSub, ScBanach.mem_levelSub, hmem, ← hT, hb]
  let T₁ : ∀ m, E.levelSub A m →L[ℝ] F.levelSub B m := fun m =>
    ((T m : (E.ofSubspace hA) m ≃L[ℝ] (F.ofSubspace hB) m) :
      (E.ofSubspace hA) m →L[ℝ] (F.ofSubspace hB) m)
  let T₂ : ∀ m, F.levelSub B m →L[ℝ] E.levelSub A m := fun m =>
    (((T m).symm : (F.ofSubspace hB) m ≃L[ℝ] (E.ofSubspace hA) m) :
      (F.ofSubspace hB) m →L[ℝ] (E.ofSubspace hA) m)
  let f : ∀ m, E.levelSub A' m →L[ℝ] F.levelSub B' m := fun m =>
    (((F.levelSub B m).subtypeL.comp (T₁ m)).comp
      ((E.levelSub A' m).subtypeL.codRestrict (E.levelSub A m) fun x => hAA x.2)).codRestrict _
      fun x => (h1 m ⟨x.1, hAA x.2⟩).1 x.2
  let g : ∀ m, F.levelSub B' m →L[ℝ] E.levelSub A' m := fun m =>
    (((E.levelSub A m).subtypeL.comp (T₂ m)).comp
      ((F.levelSub B' m).subtypeL.codRestrict (F.levelSub B m) fun x => hBB x.2)).codRestrict _
      fun x => (h1 m _).2 (by
        have h2 : (T m ((T m).symm ⟨x.1, hBB x.2⟩)).1 = x.1 :=
          congrArg Subtype.val ((T m).apply_symm_apply ⟨x.1, hBB x.2⟩)
        exact h2.symm ▸ x.2)
  refine ⟨⟨fun m => ContinuousLinearEquiv.equivOfInverse (f m) (g m) (fun x => ?_) fun y => ?_,
    fun m x => ?_⟩, fun m x => rfl⟩
  · have h2 : ((T m).symm (T m ⟨x.1, hAA x.2⟩)).1 = x.1 :=
      congrArg Subtype.val ((T m).symm_apply_apply ⟨x.1, hAA x.2⟩)
    exact Subtype.ext (p := fun z : E m => z ∈ E.levelSub A' m) h2
  · have h2 : (T m ((T m).symm ⟨y.1, hBB y.2⟩)).1 = y.1 :=
      congrArg Subtype.val ((T m).apply_symm_apply ⟨y.1, hBB y.2⟩)
    exact Subtype.ext (p := fun z : F m => z ∈ F.levelSub B' m) h2
  · have h2 : ((F.ofSubspace hB).incl m (T (m + 1) ⟨x.1, hAA x.2⟩)).1 =
        (T m ((E.ofSubspace hA).incl m ⟨x.1, hAA x.2⟩)).1 :=
      congrArg Subtype.val (T.incl_comm m ⟨x.1, hAA x.2⟩)
    exact Subtype.ext (p := fun z : F m => z ∈ F.levelSub B' m) h2

end Abstract

/-! ## 2. The evaluation and the constraints -/

namespace HolAtlas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X X' : NodalSurface m} {u : X.S → Q} {u' : X'.S → Q}
  {A : HolAtlas (E := E) X u} {A' : HolAtlas (E := E) X' u'}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The evaluation `η ↦ η(y)` on `H^{3,δ₀}_c(S, u^*TQ)`. -/
def evalCLM (hd : A.SectionsDense δ h0 hmono) (hu : Continuous u) (y : X.S) :
    (A.sectionSc δ h0 hmono hd) 0 →L[ℝ] E where
  toFun v := toSec hu (⟨v.1, v.2⟩ : A.sectionSpace δ h0 hmono) y
  map_add' v w := congrFun ((toSec hu).map_add (⟨v.1, v.2⟩ : A.sectionSpace δ h0 hmono)
    ⟨w.1, w.2⟩) y
  map_smul' c v := congrFun ((toSec hu).map_smul c (⟨v.1, v.2⟩ : A.sectionSpace δ h0 hmono)) y
  cont := (continuous_toSec hu y).comp (continuous_subtype_val.subtype_mk _)

/-- The evaluation of the element which represents `η` is `η(y)`. -/
theorem evalCLM_eq (hd : A.SectionsDense δ h0 hmono) (hu : Continuous u) (y : X.S)
    {η : Section E X} {v : (A.sectionSc δ h0 hmono hd) 0} (hc : IsContSection u η)
    (hr : IsRep η v.1) : evalCLM hd hu y v = η y := congrFun (toSec_eq hu hc hr) y

/-- **The evaluation at a point as an sc-operator.** -/
def evalOp (hd : A.SectionsDense δ h0 hmono) (hu : Continuous u) (y : X.S) :
    ScOperator (A.sectionSc δ h0 hmono hd) (ScBanach.const E) where
  lvl k := (evalCLM hd hu y).comp ((A.sectionSc δ h0 hmono hd).toBase k)
  incl_comm _ _ := rfl

/-- **The evaluation at a point is sc-smooth.** -/
theorem isScSmooth_evalOp (hd : A.SectionsDense δ h0 hmono) (hu : Continuous u) (y : X.S) :
    IsScSmooth (E := A.sectionSc δ h0 hmono hd) (F := ScBanach.const E) univ
      (evalOp hd hu y 0) := (evalOp hd hu y).isScSmooth (isScDomain_univ _)

variable (C : LinearConstraints X E)

/-- The components of the values `η(z)`, `z ∈ Σ`, orthogonal to `H_{u(z)}`. -/
def constraintCLM (hd : A.SectionsDense δ h0 hmono) (hu : Continuous u) :
    (A.sectionSc δ h0 hmono hd) 0 →L[ℝ] (Fin C.ns → E) :=
  ContinuousLinearMap.pi fun l => (C.H l)ᗮ.starProjection.comp (evalCLM hd hu (C.pt l))

theorem mem_ker_constraintCLM (hd : A.SectionsDense δ h0 hmono) (hu : Continuous u)
    {v : (A.sectionSc δ h0 hmono hd) 0} :
    v ∈ LinearMap.ker
        (constraintCLM C hd hu : (A.sectionSc δ h0 hmono hd) 0 →ₗ[ℝ] (Fin C.ns → E)) ↔
      v.1 ∈ A.constraintSpace δ h0 hmono C := by
  have h1 : v ∈ LinearMap.ker
        (constraintCLM C hd hu : (A.sectionSc δ h0 hmono hd) 0 →ₗ[ℝ] (Fin C.ns → E)) ↔
      ∀ l, evalCLM hd hu (C.pt l) v ∈ C.H l := by
    rw [LinearMap.mem_ker]
    refine funext_iff.trans (forall_congr' fun l => ?_)
    change (C.H l)ᗮ.starProjection (evalCLM hd hu (C.pt l) v) = 0 ↔ _
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  rw [h1, mem_constraintSpace hu]
  constructor
  · intro h
    obtain ⟨η, hc, hm, hr⟩ := exists_section hd hu v
    exact ⟨η, hc, hm, hr, fun l => evalCLM_eq hd hu (C.pt l) hc hr ▸ h l⟩
  · rintro ⟨η, hc, -, hr, h⟩ l
    rw [evalCLM_eq hd hu (C.pt l) hc hr]
    exact h l

/-- **`E_u` is an sc-subspace of finite codimension of `H^{3,δ₀}_c(S, u^*TQ)`**: it has a
finite-dimensional sc-complement which consists of smooth points. -/
theorem constraints_splitting (hd : A.SectionsDense δ h0 hmono) (hu : Continuous u) :
    ∃ K G : Submodule ℝ ((A.sectionSc δ h0 hmono hd) 0),
      (∀ v, v ∈ K ↔ v.1 ∈ A.constraintSpace δ h0 hmono C) ∧ FiniteDimensional ℝ G ∧
      G ≤ (A.sectionSc δ h0 hmono hd).smooth ∧ (A.sectionSc δ h0 hmono hd).IsScSplitting K G := by
  obtain ⟨G, h1, h2, h3⟩ := exists_ker_splitting (constraintCLM C hd hu)
  exact ⟨_, G, fun v => mem_ker_constraintCLM C hd hu, h1, h2, h3⟩

/-- **The smooth points of `E_u` are dense in every level.** -/
theorem constraintsDense (hd : A.SectionsDense δ h0 hmono) (hu : Continuous u) :
    A.ConstraintsDense δ h0 hmono C := by
  obtain ⟨K, G, hK, -, -, h⟩ := constraints_splitting C hd hu
  refine isScSubspace_map hd h.1 fun x => ⟨fun hx => ?_, fun ⟨h1, h2⟩ => (hK _).1 h2⟩
  exact ⟨A.constraintSpace_le δ h0 hmono C hx, (hK _).2 hx⟩

/-- **`E_u` as an sc-Banach space** (memoir p. 68), for an arbitrary nodal surface and target. -/
def constraintBanach (hd : A.SectionsDense δ h0 hmono) (hu : Continuous u) : ScBanach :=
  A.constraintSc δ h0 hmono C (constraintsDense C hd hu)

/-! ## 3. The action on the constrained sections -/

section Action

variable (hA : A.IsSeparated) (hA' : A'.IsSeparated)
  (hu : IsRegularMap (E := E) δ u) (hu' : IsRegularMap (E := E) δ u')
  (hd : A.SectionsDense δ h0 hmono) (hd' : A'.SectionsDense δ h0 hmono)

variable {C}

/-- An isomorphism with `g(Σ) ⊇ Σ'` which maps the constraints into the constraints maps `E_u` to
`E_{u'}`. -/
theorem isoOp_mem_constraintSpace (g : X.Iso X') (hg : ∀ z, u' (g.φ z) = u z)
    {C' : LinearConstraints X' E}
    (hC : ∀ l', ∃ l, g.φ (C.pt l) = C'.pt l' ∧ C.H l ≤ C'.H l')
    {v : (A.sectionSc δ h0 hmono hd) 0} (hv : v.1 ∈ A.constraintSpace δ h0 hmono C) :
    (isoOp hA hA' hu hu' hd hd' g hg 0 v).1 ∈ A'.constraintSpace δ h0 hmono C' := by
  obtain ⟨η, hc, hm, hr, hH⟩ := (mem_constraintSpace hu.continuous C).1 hv
  refine (mem_constraintSpace hu'.continuous C').2 ⟨pullSec E g.symm.φ η,
    isContSection_pull hu g hg hc hr, IsMatchingSection.comp_iso g.symm hm,
    isRep_isoOp hA hA' hu hu' hd hd' g hg hc hr, fun l' => ?_⟩
  obtain ⟨l, h1, h2⟩ := hC l'
  have h3 : (pullSec E g.symm.φ η (C'.pt l') : E) = η (C.pt l) := by
    rw [← h1]
    exact congrArg (fun x => (η x : E)) (g.φ.symm_apply_apply _)
  rw [h3]
  exact h2 (hH l)

/-- **The action on `E_u`**: an isomorphism which maps the constraints onto the constraints induces
an sc-isomorphism `E_u → E_{u'}`, the restriction of `η ↦ η ∘ g⁻¹`. -/
theorem exists_constraintIso (g : X.Iso X') (hg : ∀ z, u' (g.φ z) = u z)
    {C' : LinearConstraints X' E}
    (hC : ∀ l', ∃ l, g.φ (C.pt l) = C'.pt l' ∧ C.H l ≤ C'.H l')
    (hC' : ∀ l, ∃ l', g.φ (C.pt l) = C'.pt l' ∧ C'.H l' ≤ C.H l) :
    ∃ S : ScIso (constraintBanach C hd hu.continuous) (constraintBanach C' hd' hu'.continuous),
      ∀ k (x : (constraintBanach C hd hu.continuous) k), (S k x).1 =
        (isoOp hA hA' hu hu' hd hd' g hg k ⟨x.1, A.constraintSpace_le δ h0 hmono C x.2⟩).1 := by
  refine exists_scIso_restrict hd (constraintsDense C hd hu.continuous) hd'
    (constraintsDense C' hd' hu'.continuous) (A.constraintSpace_le δ h0 hmono C)
    (A'.constraintSpace_le δ h0 hmono C') (isoOp hA hA' hu hu' hd hd' g hg) fun v =>
      ⟨isoOp_mem_constraintSpace hA hA' hu hu' hd hd' g hg hC, fun h => ?_⟩
  obtain ⟨η, hc, hm, hr⟩ := exists_section hd hu.continuous v
  obtain ⟨η', hc', -, hr', hH⟩ := (mem_constraintSpace hu'.continuous C').1 h
  have h1 : η' = pullSec E g.symm.φ η := IsRep.section_unique hu'.continuous hc'
    (isContSection_pull hu g hg hc hr) hr' (isRep_isoOp hA hA' hu hu' hd hd' g hg hc hr)
  refine (mem_constraintSpace hu.continuous C).2 ⟨η, hc, hm, hr, fun l => ?_⟩
  obtain ⟨l', h2, h3⟩ := hC' l
  have h4 := hH l'
  rw [h1, ← h2] at h4
  have h5 : (pullSec E g.symm.φ η (g.φ (C.pt l)) : E) = η (C.pt l) :=
    congrArg (fun x => (η x : E)) (g.φ.symm_apply_apply _)
  rw [h5] at h4
  exact h3 h4

end Action

end HolAtlas

end GWMemoir.General
