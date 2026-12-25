import SFT.Filler.SectionLocal

/-!
# The kernel of the linear conditions, and the model as a retract over it

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.4 and 9.2; *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorem 3.20.

* **`exists_split_ker`**: the kernel of a bounded linear map `A : E₀ → V` to a finite dimensional space has an sc-complement in the smooth elements.
* `SecCoord.kerSp`: the sc-Banach space `ker conOp`; `SecCoord.KSrc`: the parameters `((r, a, k), v)` with `k ∈ ker conOp`; `inclK`, `projK`: the inclusion and the projection.
* `conMap_liS`: the coretraction `liS` changes a section on the discs only, where the anchors and the additional points are not. So **it preserves the linear conditions exactly**, and it maps `ker conOp` to itself.
  No correction of finite rank is needed.
* **`SecCoord.exists_retraction`**: near the centre `((r, a, k), v) ↦ ((r, a, liS k), v)` is an sc-smooth retraction on a relatively open subset of the partial quadrant `{r ≥ 0}` of `KSrc`, and its image
  consists of the points with `π_a k_z = k_z` at all pairs. The retraction is tame.
* **`SecCoord.exists_chart`**: the image is sc-diffeomorphic to a neighbourhood of the centre in the parameter set `X.O` of the chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (fstSc sndSc expProfile glLength glTwist IsCutoff HalfP HalfN)
open SFT.Fredholm (Ambient tanMap OrbitChart)

noncomputable section

/-! ## 1. Kernels of finite rank maps -/

section Kernel

variable {G : ScBanach} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The kernel of a bounded linear map to a finite dimensional space is an sc-subspace, and it has a finite dimensional sc-complement in the smooth elements.** -/
theorem _root_.Polyfold.ScBanach.exists_split_ker (A : G 0 →L[ℝ] V) :
    ∃ K : Submodule ℝ (G 0), K ≤ G.smooth ∧ FiniteDimensional ℝ K ∧ G.IsScSplitting K (LinearMap.ker (A : G 0 →ₗ[ℝ] V)) := by
  -- the range is the image of the smooth elements
  have h1 : ∀ x, A x ∈ G.smooth.map (A : G 0 →ₗ[ℝ] V) := fun x => by
    have h2 : IsClosed ((G.smooth.map (A : G 0 →ₗ[ℝ] V) : Submodule ℝ V) : Set V) := Submodule.closed_of_finiteDimensional _
    have h3 : x ∈ closure (G.smooth : Set (G 0)) := G.dense_smooth 0 x
    exact h2.closure_subset (map_mem_closure A.continuous h3 fun y hy => Submodule.mem_map_of_mem hy)
  let A' : G.smooth →ₗ[ℝ] G.smooth.map (A : G 0 →ₗ[ℝ] V) := (A : G 0 →ₗ[ℝ] V).submoduleMap G.smooth
  obtain ⟨s, hs⟩ := A'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (LinearMap.submoduleMap_surjective _ _))
  have hs' : ∀ w, A (s w : G 0) = w := fun w => congrArg Subtype.val (LinearMap.congr_fun hs w)
  let K : Submodule ℝ (G 0) := LinearMap.range (G.smooth.subtype.comp s)
  have hK : K ≤ G.smooth := by rintro _ ⟨w, rfl⟩; exact (s w).2
  have hfd : FiniteDimensional ℝ K := inferInstance
  have hdis : ∀ x ∈ K, A x = 0 → x = 0 := by
    rintro _ ⟨w, rfl⟩ h
    have h4 : (w : V) = 0 := (hs' w).symm.trans h
    rw [show w = 0 from Subtype.ext h4, map_zero]
  let q : G.smooth.map (A : G 0 →ₗ[ℝ] V) →ₗ[ℝ] K := LinearMap.rangeRestrict (G.smooth.subtype.comp s)
  have hlift : ∀ m, Continuous fun x : G m => ScBanach.liftB hK m (q ⟨A (G.toBase m x), h1 _⟩) := fun m =>
    (ScBanach.liftB hK m).continuous.comp ((LinearMap.continuous_of_finiteDimensional q).comp ((A.continuous.comp (G.toBase m).continuous).subtype_mk _))
  have hAq : ∀ w, A (q w : G 0) = w := fun w => hs' w
  have hcl : IsClosed ((LinearMap.ker (A : G 0 →ₗ[ℝ] V) : Submodule ℝ (G 0)) : Set (G 0)) := A.isClosed_ker
  refine ⟨K, hK, hfd, (G.proposition_1_1_7_iff K).2 hK, ⟨hcl, fun m x hx => ?_⟩, fun m => ?_⟩
  · have hx0 : A (G.toBase m x) = 0 := hx
    have h5 : Continuous fun y : G m => y - ScBanach.liftB hK m (q ⟨A (G.toBase m y), h1 _⟩) := continuous_id.sub (hlift m)
    have h6 := map_mem_closure h5 (G.dense_smooth m x) (t := (G.levelSub (LinearMap.ker (A : G 0 →ₗ[ℝ] V)) m : Set (G m)) ∩ G.smoothLvl m) fun y hy => ⟨?_, ?_⟩
    · have h7 : (⟨A (G.toBase m x), h1 _⟩ : G.smooth.map (A : G 0 →ₗ[ℝ] V)) = 0 := Subtype.ext hx0
      simp only [h7, map_zero, sub_zero] at h6
      exact h6
    · change A (G.toBase m _) = 0
      rw [map_sub, ScBanach.toBase_liftB, map_sub, hAq, sub_self]
    · change G.toBase m _ ∈ G.smooth
      rw [map_sub, ScBanach.toBase_liftB]
      exact G.smooth.sub_mem hy (hK (Subtype.coe_prop _))
  · refine IsCompl.of_eq ?_ ?_
    · rw [eq_bot_iff]
      rintro x ⟨h8, h9⟩
      exact (Submodule.mem_bot ℝ).2 (G.toBase_injective m ((hdis _ h8 h9).trans (map_zero _).symm))
    · rw [eq_top_iff]
      intro x _
      refine Submodule.mem_sup.2 ⟨ScBanach.liftB hK m (q ⟨A (G.toBase m x), h1 _⟩), ?_, x - ScBanach.liftB hK m (q ⟨A (G.toBase m x), h1 _⟩), ?_, add_sub_cancel _ _⟩
      · change G.toBase m _ ∈ K
        rw [ScBanach.toBase_liftB]; exact Subtype.coe_prop _
      · change A (G.toBase m _) = 0
        rw [map_sub, ScBanach.toBase_liftB, map_sub, hAq, sub_self]

end Kernel

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

/-! ## 2. The coretraction preserves the linear conditions -/

section Con

variable {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {v₀ : (ZSp δ hB N) 0}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Finset (NodedSurface.sigma Y).S}
  {κ : (NodedSurface.sigma Y).S → OpenPartialHomeomorph Q F} [inst : Fintype (FreePunct B)] {S : SectionChart E (endSystem δ hB) P (emC L) B.u κ} {D : ParField 𝔅 S v₀}
  {Λ : PairLink D} {d : ℕ} {c : F ≃L[ℝ] RN d} {𝒜 : Ambient J (emC L)} {h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u}

/-- **`conMap` depends on the values off the discs only.** -/
theorem conMap_congr {A : Anchors B} {ℛ : RN N → RN N} (hA : AnchorsOffAll 𝔅 A) (K : Constraints 𝔅 A L.emb ℛ) {ξ ξ' : (SecSp 𝒜 h) 0}
    (e : ∀ y ∉ B.punct, (∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, y ∉ 𝔅.disc z) → SecSp.val ξ y = SecSp.val ξ' y) : conMap 𝒜 h K ξ = conMap 𝒜 h K ξ' := by
  rw [← sub_eq_zero, ← map_sub, conMap_eq_zero_iff]
  have hv : ∀ y ∉ B.punct, (∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, y ∉ 𝔅.disc z) → SecSp.val (ξ - ξ') y = 0 := fun y h1 h2 => by
    change SecSp.valL 𝒜 h y (ξ - ξ') = 0
    rw [map_sub, sub_eq_zero]; exact e y h1 h2
  refine ⟨fun i => ?_, fun z hz => ?_⟩
  · rw [meanL_apply, Finset.sum_eq_zero fun y hy => by rw [hv y (A.off i y hy) fun z hz => hA i y hy z hz]; rfl, mul_zero]
  · rw [hv z (K.off_punct hz) fun y hy => K.off_disc hz hy]
    exact ⟨map_zero _, fun _ _ => rfl⟩

/-- **`conMap (md x ξ) = conMap ξ`**: the section is changed on the discs only. -/
theorem conMap_md (T : SecSplice Λ c 𝒜 h) {A : Anchors B} {ℛ : RN N → RN N} (hA : AnchorsOffAll 𝔅 A) (K : Constraints 𝔅 A L.emb ℛ) (x : ∀ j, El Λ c j) (ξ : (SecSp 𝒜 h) 0) :
    conMap 𝒜 h K (T.md x ξ) = conMap 𝒜 h K ξ := by
  refine conMap_congr hA K fun y hy hy' => ?_
  have h2 : ∀ ξ : (SecSp 𝒜 h) 0, SecSp.tot D ξ y = SecSp.val ξ y := fun ξ => by rw [SecSp.tot, D.fld_off 𝒜 _ fun e => hy' _ (Or.inl e.pt_mem), zero_add]
  rw [← h2, ← h2]
  exact T.tot_md_off _ _ y hy fun q => hy' _ (pairPt_mem q)

/-- **The coretraction of the splicing preserves the linear conditions.** -/
theorem conMap_liS {β : ℝ → ℝ} (hβ : IsCutoff β) (T : SecSplice Λ c 𝒜 h) {A : Anchors B} {ℛ : RN N → RN N} (hA : AnchorsOffAll 𝔅 A) (K : Constraints 𝔅 A L.emb ℛ) (ρ : Fin B.top → ℝ)
    (α : FloorNode B → ℂ) (ξ : (SecSp 𝒜 h) 0) : conMap 𝒜 h K (T.liS hβ ρ α ξ) = conMap 𝒜 h K ξ := conMap_md T hA K _ ξ

/-- `liS ξ = ξ` for `ξ` in the splicing core. -/
theorem liS_eq_self {β : ℝ → ℝ} (hβ : IsCutoff β) (T : SecSplice Λ c 𝒜 h) {ρ : Fin B.top → ℝ} {α : FloorNode B → ℂ} (hρ : ∀ m, 0 ≤ ρ m) {ξ : (SecSp 𝒜 h) 0}
    (hd : ∀ j, T.rd j ξ ∈ dmE Λ c ρ α j) (hcr : ∀ j, crE Λ c hβ ρ α j (T.rd j ξ)) : T.liS hβ ρ α ξ = ξ := by
  rw [SecSplice.liS, show (fun j => liE Λ c hβ ρ α j (T.rd j ξ)) = fun j => T.rd j ξ from funext fun j => (liE_eq_self_iff hβ hρ (hd j)).2 (hcr j)]
  exact T.md_self ξ

end Con

/-! ## 3. The space `ker conOp` -/

namespace SecCoord

variable (X : ChartData δ) (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u)

/-- **A complement of `ker conOp`**, of finite dimension and in the smooth elements. -/
def conCompl : Submodule ℝ ((SecSp 𝒜 h) 0) := (ScBanach.exists_split_ker (conMap 𝒜 h X.K)).choose

theorem conCompl_le : conCompl X 𝒜 h ≤ (SecSp 𝒜 h).smooth := (ScBanach.exists_split_ker (conMap 𝒜 h X.K)).choose_spec.1

instance finiteDimensional_conCompl : FiniteDimensional ℝ (conCompl X 𝒜 h) := (ScBanach.exists_split_ker (conMap 𝒜 h X.K)).choose_spec.2.1

/-- `ker conOp` on the level `0`. -/
abbrev conKer : Submodule ℝ ((SecSp 𝒜 h) 0) := LinearMap.ker (conMap 𝒜 h X.K).toLinearMap

/-- **The sc-splitting `SecSp = K' ⊕ ker conOp`** on all levels. -/
theorem splitting_con : (SecSp 𝒜 h).IsScSplitting (conCompl X 𝒜 h) (conKer X 𝒜 h) := (ScBanach.exists_split_ker (conMap 𝒜 h X.K)).choose_spec.2.2

/-- **The sc-Banach space `ker conOp`**: on the level `m` the kernel of `conOp` on the level `m`. -/
def kerSp : ScBanach := (SecSp 𝒜 h).ofSubspace (splitting_con X 𝒜 h).2.1

/-- The kernel on the level `m`. -/
theorem levelSub_conKer (m : ℕ) (ξ : (SecSp 𝒜 h) m) : ξ ∈ (SecSp 𝒜 h).levelSub (conKer X 𝒜 h) m ↔ conOp 𝒜 h X.K m ξ = 0 := Iff.rfl

/-- The inclusion. -/
def kerIncl : ScOperator (kerSp X 𝒜 h) (SecSp 𝒜 h) := (splitting_con X 𝒜 h).2.1.inclOp

/-- The projection. -/
def kerProj : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h) := (splitting_con X 𝒜 h).symm.projOp

/-- **The sc-isomorphism `SecSp ≅ K' ⊕ ker conOp`.** -/
def kerIso : ScIso (SecSp 𝒜 h) ((ScBanach.const (conCompl X 𝒜 h)).prod (kerSp X 𝒜 h)) := ScBanach.splitScIso (conCompl_le X 𝒜 h) (splitting_con X 𝒜 h)

variable {X 𝒜 h}

theorem conMap_kerIncl (k : (kerSp X 𝒜 h) 0) : conMap 𝒜 h X.K (kerIncl X 𝒜 h 0 k) = 0 := (show (SecSp 𝒜 h).levelSub (conKer X 𝒜 h) 0 from k).2

theorem kerProj_incl (k : (kerSp X 𝒜 h) 0) : kerProj X 𝒜 h 0 (kerIncl X 𝒜 h 0 k) = k :=
  (splitting_con X 𝒜 h).symm.proj_apply_left 0 (show (SecSp 𝒜 h).levelSub (conKer X 𝒜 h) 0 from k).2

theorem kerIncl_proj {ξ : (SecSp 𝒜 h) 0} (hξ : conMap 𝒜 h X.K ξ = 0) : kerIncl X 𝒜 h 0 (kerProj X 𝒜 h 0 ξ) = ξ :=
  congrArg Subtype.val ((splitting_con X 𝒜 h).symm.proj_apply_left 0 (a := ξ) hξ)

/-! ## 4. The parameters over `ker conOp` -/

variable (X 𝒜 h) in
/-- **The space of the parameters `((r, a, k), v)`**, `k ∈ ker conOp`. -/
abbrev KSrc : ScBanach := ((ScBanach.const (Fin X.B.top → ℝ)).prod ((ScBanach.const (FloorNode X.B → ℂ)).prod (kerSp X 𝒜 h))).prod (ScBanach.const X.𝓕.DefPar)

variable (X 𝒜 h) in
/-- The partial quadrant `{r ≥ 0}`. -/
def kquad : Set ((KSrc X 𝒜 h) 0) := {p | ∀ m, 0 ≤ p.1.1 m}

/-- The inclusion. -/
def inclK (p : (KSrc X 𝒜 h) 0) : (PSrc X 𝒜 h) 0 := ((p.1.1, p.1.2.1, kerIncl X 𝒜 h 0 p.1.2.2), p.2)

/-- The projection. -/
def projK (p : (PSrc X 𝒜 h) 0) : (KSrc X 𝒜 h) 0 := ((p.1.1, p.1.2.1, kerProj X 𝒜 h 0 p.1.2.2), p.2)

theorem projK_inclK (p : (KSrc X 𝒜 h) 0) : projK (inclK p) = p := by
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
  exact kerProj_incl p.1.2.2

theorem inclK_projK {p : (PSrc X 𝒜 h) 0} (hp : conMap 𝒜 h X.K p.1.2.2 = 0) : inclK (projK p) = p := by
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
  exact kerIncl_proj hp

theorem isScSmooth_inclK : IsScSmooth (E := KSrc X 𝒜 h) (F := PSrc X 𝒜 h) univ inclK := by
  let T : ScOperator (KSrc X 𝒜 h) (PSrc X 𝒜 h) :=
    { lvl := fun m => ((ContinuousLinearMap.id ℝ (Fin X.B.top → ℝ)).prodMap ((ContinuousLinearMap.id ℝ (FloorNode X.B → ℂ)).prodMap (kerIncl X 𝒜 h m))).prodMap (ContinuousLinearMap.id ℝ X.𝓕.DefPar)
      incl_comm := fun m x => Prod.ext (Prod.ext rfl (Prod.ext rfl ((kerIncl X 𝒜 h).incl_comm m x.1.2.2))) rfl }
  exact T.isScSmooth (isScDomain_univ _)

theorem isScSmooth_projK : IsScSmooth (E := PSrc X 𝒜 h) (F := KSrc X 𝒜 h) univ projK := by
  let T : ScOperator (PSrc X 𝒜 h) (KSrc X 𝒜 h) :=
    { lvl := fun m => ((ContinuousLinearMap.id ℝ (Fin X.B.top → ℝ)).prodMap ((ContinuousLinearMap.id ℝ (FloorNode X.B → ℂ)).prodMap (kerProj X 𝒜 h m))).prodMap (ContinuousLinearMap.id ℝ X.𝓕.DefPar)
      incl_comm := fun m x => Prod.ext (Prod.ext rfl (Prod.ext rfl ((kerProj X 𝒜 h).incl_comm m x.1.2.2))) rfl }
  exact T.isScSmooth (isScDomain_univ _)

theorem continuous_inclK : Continuous (inclK (X := X) (𝒜 := 𝒜) (h := h)) := continuous_of_isScSmooth isScSmooth_inclK

theorem continuous_projK : Continuous (projK (X := X) (𝒜 := 𝒜) (h := h)) := continuous_of_isScSmooth isScSmooth_projK

variable (X 𝒜 h) in
/-- The centre. -/
def kcen : (KSrc X 𝒜 h) 0 := projK (cen X 𝒜 h)

theorem inclK_kcen (C : SecCoord X 𝒜 h) : inclK (kcen X 𝒜 h) = cen X 𝒜 h := inclK_projK C.cen_mem_core.2.2

lemma isRelOpen_kquad {W : Set ((KSrc X 𝒜 h) 0)} (hW : IsOpen W) : IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) (W ∩ kquad X 𝒜 h) := by
  have h2 := ((MPolyfold.isRelOpenInQuadrant_quadrant X.B.top ((ScBanach.const (FloorNode X.B → ℂ)).prod (kerSp X 𝒜 h))).isPartialQuadrant).prod_univ (ScBanach.const X.𝓕.DefPar)
  refine ⟨?_, W, hW, rfl⟩
  have h3 : (quadrant X.B.top ((ScBanach.const (FloorNode X.B → ℂ)).prod (kerSp X 𝒜 h)) 0) ×ˢ (univ : Set ((ScBanach.const X.𝓕.DefPar) 0)) = kquad X 𝒜 h := Set.ext fun p => ⟨fun hp => hp.1, fun hp => ⟨hp, mem_univ _⟩⟩
  rwa [h3] at h2

/-! ## 5. The retraction -/

variable (C : SecCoord X 𝒜 h)

/-- The coretraction of the splicing on the parameters. -/
def spl (p : (PSrc X 𝒜 h) 0) : (PSrc X 𝒜 h) 0 := ((p.1.1, p.1.2.1, C.T.liS X.hβ p.1.1 p.1.2.1 p.1.2.2), p.2)

/-- **The retraction** `((r, a, k), v) ↦ ((r, a, liS k), v)`. -/
def kret (p : (KSrc X 𝒜 h) 0) : (KSrc X 𝒜 h) 0 := projK (C.spl (inclK p))

theorem conMap_spl (p : (PSrc X 𝒜 h) 0) : conMap 𝒜 h X.K (C.spl p).1.2.2 = conMap 𝒜 h X.K p.1.2.2 := conMap_liS X.hβ C.T X.anchorsOff X.K _ _ _

theorem inclK_kret (p : (KSrc X 𝒜 h) 0) : inclK (C.kret p) = C.spl (inclK p) := inclK_projK ((C.conMap_spl _).trans (conMap_kerIncl _))

theorem spl_cen : C.spl (cen X 𝒜 h) = cen X 𝒜 h := by
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
  exact C.T.liS_zero X.hβ _

/-- **The model over `ker conOp`**: `r ≥ 0` and `π_a k_z = k_z` at all pairs. -/
def kcore : Set ((KSrc X 𝒜 h) 0) := {p | (∀ m, 0 ≤ p.1.1 m) ∧ ∀ j, crE C.Λ (toRN (finrank ℝ E)) X.hβ p.1.1 p.1.2.1 j (C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2))}

theorem mem_kcore_iff {p : (KSrc X 𝒜 h) 0} : p ∈ C.kcore ↔ inclK p ∈ C.core := ⟨fun hp => ⟨hp.1, hp.2, conMap_kerIncl _⟩, fun hp => ⟨hp.1, hp.2.1⟩⟩

theorem projK_mem_kcore {p : (PSrc X 𝒜 h) 0} (hp : p ∈ C.core) : projK p ∈ C.kcore := C.mem_kcore_iff.2 (by rwa [inclK_projK hp.2.2])

/-- **The retraction onto the model.** Inside any neighbourhood `𝒰'` of the centre there is a tame sc-smooth retraction `R` with values `((r, a, liS k), v)`, defined on a relatively open subset of the partial
quadrant `{r ≥ 0}`; its image is the set of the points of its domain with `π_a k_z = k_z` at all pairs. -/
theorem exists_retraction {𝒰' : Set ((KSrc X 𝒜 h) 0)} (h𝒰 : 𝒰' ∈ 𝓝 (kcen X 𝒜 h)) :
    ∃ (R : ScRetraction (KSrc X 𝒜 h) (kquad X 𝒜 h)) (W : Set ((KSrc X 𝒜 h) 0)), IsOpen W ∧ R.U = W ∩ kquad X 𝒜 h ∧ kcen X 𝒜 h ∈ W ∧ W ⊆ 𝒰' ∧ (∀ p, R p = C.kret p) ∧
      (∀ p, (R p).1.1 = p.1.1 ∧ (R p).1.2.1 = p.1.2.1 ∧ (R p).2 = p.2) ∧ kcen X 𝒜 h ∈ R.retract ∧ R.retract = R.U ∩ C.kcore ∧ R.IsTame := by
  obtain ⟨ρ₀, r0, -⟩ := C.T.exists_kv C.M
  have ht : Tendsto (fun p : (KSrc X 𝒜 h) 0 => (inclK p).1) (𝓝[kquad X 𝒜 h] (kcen X 𝒜 h)) (𝓝[srcQ 𝒜 h] (srcCen X.v₀ 𝒜 h)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with p hp; exact hp⟩
    have h1 := (continuous_fst.comp continuous_inclK).tendsto (kcen X 𝒜 h)
    have h2 : (Prod.fst ∘ inclK) (kcen X 𝒜 h) = srcCen X.v₀ 𝒜 h := congrArg Prod.fst (inclK_kcen C)
    rw [h2] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hev := ht.eventually (C.T.eventually_isSmall X.hβ C.M X.h₀ r0 one_pos)
  obtain ⟨W₀, w1, w2, w3⟩ := _root_.mem_nhds_iff.1 (inter_mem h𝒰 (eventually_nhdsWithin_iff.1 hev))
  have hd : ∀ p ∈ W₀ ∩ kquad X 𝒜 h, ∀ j, C.T.rd j (inclK p).1.2.2 ∈ dmE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 j := fun p hp => ((w1 hp.1).2 hp.2).dom.1.1.1.2
  have hcr : ∀ p ∈ W₀ ∩ kquad X 𝒜 h, C.kret p ∈ W₀ → C.kret p ∈ C.kcore := fun p hp hp' => by
    have h3 : C.kret p ∈ W₀ ∩ kquad X 𝒜 h := ⟨hp', hp.2⟩
    have h4 := hd _ h3
    rw [inclK_kret] at h4
    refine C.mem_kcore_iff.2 ?_
    rw [inclK_kret]
    exact ⟨hp.2, fun j => C.T.crE_liS X.hβ hp.2 (hd p hp) j (((w1 hp.1).2 hp.2).long j) (h4 j), (C.conMap_spl _).trans (conMap_kerIncl _)⟩
  have hfix : ∀ p ∈ W₀ ∩ kquad X 𝒜 h, p ∈ C.kcore → C.kret p = p := fun p hp hp' => by
    have h5 : C.spl (inclK p) = inclK p := Prod.ext (Prod.ext rfl (Prod.ext rfl (liS_eq_self X.hβ C.T hp.2 (hd p hp) hp'.2))) rfl
    rw [kret, h5, projK_inclK]
  have hU₀ := (isRelOpen_kquad w2).isScDomain
  have hsm : IsScSmooth (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) (W₀ ∩ kquad X 𝒜 h) C.kret := by
    have s0 : IsScSmooth (E := KSrc X 𝒜 h) (F := PSrc X 𝒜 h) (W₀ ∩ kquad X 𝒜 h) inclK := isScSmooth_inclK.of_subset hU₀ (subset_univ _)
    have s1 : IsScSmooth (E := KSrc X 𝒜 h) (F := Src 𝒜 h) (W₀ ∩ kquad X 𝒜 h) fun p => (inclK p).1 := IsScSmooth.comp hU₀ (isScDomain_univ _) ((fstSc _ _).isScSmooth (isScDomain_univ _)) s0 (mapsTo_univ _ _)
    have s2 : IsScSmooth (E := KSrc X 𝒜 h) (F := ScBanach.const X.𝓕.DefPar) (W₀ ∩ kquad X 𝒜 h) fun p => p.2 := (sndSc _ _).isScSmooth hU₀
    have s3 : IsScSmooth (E := KSrc X 𝒜 h) (F := ScBanach.const (Fin X.B.top → ℝ)) (W₀ ∩ kquad X 𝒜 h) fun p => (inclK p).1.1 := IsScSmooth.comp hU₀ (isScDomain_univ _) isScSmooth_srcR s1 (mapsTo_univ _ _)
    have s4 : IsScSmooth (E := KSrc X 𝒜 h) (F := ScBanach.const (FloorNode X.B → ℂ)) (W₀ ∩ kquad X 𝒜 h) fun p => (inclK p).1.2.1 := IsScSmooth.comp (f := fun p => (inclK p).1) (g := fun x : (Src 𝒜 h) 0 => x.2.1) hU₀ (isScDomain_univ _) isScSmooth_srcA s1 (mapsTo_univ _ _)
    have s5 : IsScSmooth (E := KSrc X 𝒜 h) (F := SecSp 𝒜 h) (W₀ ∩ kquad X 𝒜 h) fun p => (inclK p).1.2.2 := IsScSmooth.comp (f := fun p => (inclK p).1) (g := fun x : (Src 𝒜 h) 0 => x.2.2) hU₀ (isScDomain_univ _) isScSmooth_srcS s1 (mapsTo_univ _ _)
    have s6 := C.T.isScSmooth_liS X.hβ hU₀ s3 s4 s5 hd
    exact IsScSmooth.comp hU₀ (isScDomain_univ _) isScSmooth_projK ((s3.scPair hU₀ (s4.scPair hU₀ s6)).scPair hU₀ s2) (mapsTo_univ _ _)
  obtain ⟨u, s1, s2⟩ := continuousOn_iff'.1 ((hsm 1).isSc0.continuousOn_base) W₀ w2
  have hrc : C.kret (kcen X 𝒜 h) = kcen X 𝒜 h := by rw [kret, inclK_kcen C, C.spl_cen]; rfl
  have hq : kcen X 𝒜 h ∈ kquad X 𝒜 h := fun _ => le_rfl
  have k0 : kcen X 𝒜 h ∈ C.kret ⁻¹' W₀ ∩ (W₀ ∩ kquad X 𝒜 h) := ⟨by change C.kret _ ∈ W₀; rw [hrc]; exact w3, w3, hq⟩
  have k1 : kcen X 𝒜 h ∈ u ∩ W₀ := ⟨(s2.subset k0).1, w3⟩
  have k2 : ∀ p, p ∈ (u ∩ W₀) ∩ kquad X 𝒜 h ↔ C.kret p ∈ W₀ ∧ p ∈ W₀ ∩ kquad X 𝒜 h := fun p =>
    ⟨fun hp => ⟨(s2.symm.subset (show p ∈ u ∩ (W₀ ∩ kquad X 𝒜 h) from ⟨hp.1.1, hp.1.2, hp.2⟩)).1, hp.1.2, hp.2⟩, fun hp => ⟨⟨(s2.subset (show p ∈ C.kret ⁻¹' W₀ ∩ (W₀ ∩ kquad X 𝒜 h) from hp)).1, hp.2.1⟩, hp.2.2⟩⟩
  have k3 : ∀ p ∈ (u ∩ W₀) ∩ kquad X 𝒜 h, C.kret (C.kret p) = C.kret p := fun p hp => by
    obtain ⟨a1, a2⟩ := (k2 p).1 hp
    exact hfix _ ⟨a1, a2.2⟩ (hcr p a2 a1)
  have k4 := isRelOpen_kquad (s1.inter w2)
  let R : ScRetraction (KSrc X 𝒜 h) (kquad X 𝒜 h) :=
    { U := (u ∩ W₀) ∩ kquad X 𝒜 h
      toFun := C.kret
      relOpen := k4
      mapsTo := fun p hp => (k2 _).2 ⟨by rw [k3 p hp]; exact ((k2 p).1 hp).1, ((k2 p).1 hp).1, hp.2⟩
      isScSmooth := hsm.of_subset k4.isScDomain fun p hp => ((k2 p).1 hp).2
      idem := k3 }
  refine ⟨R, u ∩ W₀, s1.inter w2, rfl, k1, fun p hp => (w1 hp.2).1, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩, ⟨kcen X 𝒜 h, ⟨k1, hq⟩, hrc⟩, ?_, (isTameWith_of_coord R fun _ _ => rfl).isTame quadrant_assoc⟩
  ext p
  constructor
  · rintro ⟨p', hp', rfl⟩
    exact ⟨R.mapsTo hp', hcr p' ((k2 p').1 hp').2 ((k2 p').1 hp').1⟩
  · intro hp
    exact ⟨p, hp.1, hfix p ((k2 p).1 hp.1).2 hp.2⟩

/-- **The parameter set `X.O` near the centre is sc-diffeomorphic to the retract over `ker conOp`.** `F = fwd ∘ inclK` and `G = projK ∘ inv` are sc-smooth on `W ∩ {r ≥ 0}` and on the open set `𝒱`, preserve `(r, a)` and `v`,
and give inverse bijections between the image of the retraction and `𝒱 ∩ X.O`. -/
theorem exists_chart {𝒱' : Set (X.Sp 0)} (h𝒱 : 𝒱' ∈ 𝓝 X.center) :
    ∃ (R : ScRetraction (KSrc X 𝒜 h) (kquad X 𝒜 h)) (𝒱 : Set (X.Sp 0)), R.IsTame ∧ (∀ p, R p = C.kret p) ∧ R.retract = R.U ∩ C.kcore ∧ kcen X 𝒜 h ∈ R.retract ∧ IsOpen 𝒱 ∧ X.center ∈ 𝒱 ∧ 𝒱 ⊆ 𝒱' ∧
      IsScSmooth (E := KSrc X 𝒜 h) (F := X.Sp) R.U (fun p => C.fwd (inclK p)) ∧ IsScSmooth (E := X.Sp) (F := KSrc X 𝒜 h) 𝒱 (fun w => projK (C.inv w)) ∧ C.fwd (inclK (kcen X 𝒜 h)) = X.center ∧
      (∀ p ∈ R.retract, C.fwd (inclK p) ∈ 𝒱 ∩ X.O ∧ projK (C.inv (C.fwd (inclK p))) = p) ∧ ∀ w ∈ 𝒱 ∩ X.O, projK (C.inv w) ∈ R.retract ∧ C.fwd (inclK (projK (C.inv w))) = w := by
  obtain ⟨𝒰, 𝒱₀, u1, u2, -, v1, v2, v3, -, f1, g1, -, -, f2, g2, f3, g3⟩ := C.exists_local univ_mem h𝒱
  have hU : inclK ⁻¹' 𝒰 ∈ 𝓝 (kcen X 𝒜 h) := continuous_inclK.continuousAt.preimage_mem_nhds (by rw [inclK_kcen C]; exact u1.mem_nhds u2)
  obtain ⟨R, W, w1, w2, w3, w4, r1, -, r2, r3, r4⟩ := C.exists_retraction hU
  have g4 : IsScSmooth (E := X.Sp) (F := KSrc X 𝒜 h) 𝒱₀ (fun w => projK (C.inv w)) := IsScSmooth.comp (Orbit.isScDomain_of_isOpen v1) (isScDomain_univ _) isScSmooth_projK g1 (mapsTo_univ _ _)
  have hV : IsOpen (𝒱₀ ∩ (fun w => projK (C.inv w)) ⁻¹' W) := ((g4 1).isSc0.continuousOn_base).isOpen_inter_preimage v1 w1
  have hRU : ∀ p ∈ R.U, inclK p ∈ 𝒰 ∩ quad X 𝒜 h := fun p hp => by rw [w2] at hp; exact ⟨w4 hp.1, hp.2⟩
  have hc : X.center ∈ 𝒱₀ ∩ (fun w => projK (C.inv w)) ⁻¹' W := ⟨v2, by change projK (C.inv _) ∈ W; rw [g2]; exact w3⟩
  refine ⟨R, 𝒱₀ ∩ (fun w => projK (C.inv w)) ⁻¹' W, r4, r1, r3, r2, hV, hc, fun w hw => v3 hw.1, ?_, g4.of_subset (Orbit.isScDomain_of_isOpen hV) inter_subset_left, ?_, fun p hp => ?_, fun w hw => ?_⟩
  · exact IsScSmooth.comp R.relOpen.isScDomain (isRelOpen_quad u1).isScDomain f1 (isScSmooth_inclK.of_subset R.relOpen.isScDomain (subset_univ _)) hRU
  · rw [inclK_kcen C, f2]
  · rw [r3] at hp
    obtain ⟨a1, a2⟩ := f3 (inclK p) ⟨(hRU p hp.1).1, C.mem_kcore_iff.1 hp.2⟩
    have a3 : projK (C.inv (C.fwd (inclK p))) = p := by rw [a2, projK_inclK]
    refine ⟨⟨⟨a1.1, ?_⟩, a1.2⟩, a3⟩
    change projK (C.inv (C.fwd (inclK p))) ∈ W
    rw [a3]
    have := hp.1
    rw [w2] at this
    exact this.1
  · obtain ⟨a1, a2⟩ := g3 w ⟨hw.1.1, hw.2⟩
    refine ⟨?_, by rw [inclK_projK a1.2.2.2]; exact a2⟩
    rw [r3, w2]
    exact ⟨⟨hw.1.2, a1.2.1⟩, C.projK_mem_kcore a1.2⟩

end SecCoord

end SFT.Filler
