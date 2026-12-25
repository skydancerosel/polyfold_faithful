import SFT.Building.GluedBundle

/-!
# The model of the strong bundle over the glued buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 11.2; blueprint for the stable buildings, 14.3 and 14.5.

* `formSc N δ hB`: the `(0,1)`-forms on the surface before gluing with values in `(ℝ × ℝᴺ) ⊗ ℂ`, of class `(2 + m, δ_m)`; `hatRho a`: the hat retraction `ρ_a`.
* **`IsBundleBase 𝔅 L hB β hk r A`**: `r` is a retraction with domain in `hatDom`, and the components in `ℝᴺ` of the glued maps `w_x`, `r(x) = x`, have values in `A` at the
  points used for the glued surface.
* **`bundleRet`**: the retraction `R(x, ξ) = (r(x), 𝑓̂(c(w_{r(x)}) · ⊕̂ξ))` of the model.
* `bundleRet_fst`, **`isStrongBundleRetraction_bundleRet`**, **`ev_bundleRet`**, `ev_bundleRet_of_notMem`, `eq_bundleRet`: `R` is a strong bundle retraction, and it is given by the
  formula at all points.
* **`bundleRet_eq_self_iff`**, **`bundleRet_eq_self_iff_target`**: the fibre over `x`; for `c = Pr` its elements have values in the image of `T(ℝ × Q)` along `w_x`.
* `isBundleBase_tau`, `exists_bundleRet_ellipsoid`: examples.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

/-! ## 1. The objects -/

/-- Fixed linear coordinates of `(ℝ × ℝᴺ) ⊗ ℂ`. -/
def crdCx (N : ℕ) : Cx (RN N) ≃L[ℝ] (Fin (Module.finrank ℝ (Cx (RN N))) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)

variable (δ N) in
/-- **The fibre of the ambient bundle**: the `(0,1)`-forms on the surface before gluing with values in `(ℝ × ℝᴺ) ⊗ ℂ`, of class `(2 + m, δ_m)` on level `m`. -/
abbrev formSc (hB : B.IsBuilding 3 (δ.δ 0).δ) : ScBanach := ((endSystem δ hB).cxBundle (RN N)).sp 2 le_rfl

/-- The value of a form at a point. -/
abbrev evF {hB : B.IsBuilding 3 (δ.δ 0).δ} (m : ℕ) (y : (NodedSurface.sigma Y).S) : (formSc N δ hB) m →L[ℝ] E2 →L[ℝ] Cx (RN N) :=
  ((endSystem δ hB).cxBundle (RN N)).ev le_rfl m y

/-- A form is determined by its values off the points with weights. -/
theorem evF_ext {hB : B.IsBuilding 3 (δ.δ 0).δ} {m : ℕ} {ξ ξ' : (formSc N δ hB) m} (h : ∀ y ∉ (endSystem δ hB).pts, evF m y ξ = evF m y ξ') : ξ = ξ' := by
  refine ((endSystem δ hB).cxBundle (RN N)).ev_inj fun y => ?_
  by_cases hy : y ∈ (endSystem δ hB).pts
  · rw [(EndBundle.ev_mem_forms _ ξ).1.zero y hy, (EndBundle.ev_mem_forms _ ξ').1.zero y hy]
  · exact h y hy

variable (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))
  {C : Set ((GSp δ hB N) 0)} (r : ScRetraction (GSp δ hB N) C)

/-- **The hat retraction** `ρ_a = 𝑓̂_a ∘ ⊕̂_a` on the necks of the building. -/
def hatRho (a : (NodedSurface.sigma Y).nodes → ℂ) : ScOperator (formSc N δ hB) (formSc N δ hB) :=
  (𝔅.necks hB).hatOp ((endSystem δ hB).cxBundle (RN N)) le_rfl (crdCx N) hβ a

variable (β) in
/-- **A base of the model**: `r` has its domain in `hatDom`, and for `r(x) = x` the component in `ℝᴺ` of the glued map `w_x` has values in `A` at the points used for the glued surface. -/
structure IsBundleBase (A : Set (RN N)) : Prop where
  sub : r.U ⊆ hatDom hB
  value : ∀ x ∈ r.U, r x = x → ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) →
    (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)).2 ∈ A

/-- **Smooth families of complex linear maps** of `(ℝ × ℝᴺ) ⊗ ℂ` which are projections at the points of `A`. -/
structure IsProjFamily (A : Set (RN N)) (c : RN N → Cx (RN N) →L[ℝ] Cx (RN N)) : Prop where
  smooth : ContDiff ℝ ∞ c
  mulI : ∀ q v, c q (mulI (RN N) v) = SFT.mulI (RN N) (c q v)
  idem : ∀ q ∈ A, ∀ v, c q (c q v) = c q v

theorem IsCxProj.isProjFamily {J' : Q → ℝ × E →L[ℝ] ℝ × E} {Φ : Q → RN N} {Pr : RN N → Cx (RN N) →L[ℝ] Cx (RN N)} (h : IsCxProj J' Φ Pr) : IsProjFamily (range Φ) Pr :=
  ⟨h.smooth, h.mulI, by rintro _ ⟨q, rfl⟩ v; exact h.idem q v⟩

variable {𝔅 L hB hk r} {A : Set (RN N)} {c : RN N → Cx (RN N) →L[ℝ] Cx (RN N)}

/-- The retraction with the formulas; the base is `r`, the discs are those of `𝔅`. -/
theorem exists_bundleRet (h : IsBundleBase 𝔅 L hB β hk r A) (hc : IsProjFamily A c) : ∃ R : (GSp δ hB N) 0 × (formSc N δ hB) 0 → (GSp δ hB N) 0 × (formSc N δ hB) 0,
    IsStrongBundleRetraction (E := GSp δ hB N) (F := formSc N δ hB) r.U R ∧ (∀ y, (R y).1 = r y.1) ∧
      (∀ y, r (r y.1) = r y.1 → R y = R (r y.1, y.2)) ∧
      ∀ x ∈ r.U, r x = x → ∀ ξ, hatRho 𝔅 hB hβ (hatPar x) 0 (R (x, ξ)).2 = (R (x, ξ)).2 ∧ ∀ y ∉ (endSystem δ hB).pts, (y ∈ (𝔅.necks hB).kept (hatPar x) →
        evF 0 y (R (x, ξ)).2 = (c (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)).2).comp (evF 0 y (hatRho 𝔅 hB hβ (hatPar x) 0 ξ))) ∧
        (y ∉ (𝔅.necks hB).kept (hatPar x) → evF 0 y (R (x, ξ)).2 = 0) := by
  obtain ⟨P, i1, i2, i3, 𝒟, e1, e2, e3⟩ := exists_glueData 𝔅 L hB hβ hk r h.sub h.value
  refine ⟨𝒟.proj mulI_mulI (crdCx N) hβ hc.smooth hc.mulI, 𝒟.isStrongBundleRetraction mulI_mulI (crdCx N) hβ hc.smooth hc.mulI fun q hq => hc.idem q (e2 ▸ hq), fun _ => rfl,
    fun y hy => ?_, fun x hx hrx ξ => ⟨?_, fun y hy => ?_⟩⟩
  · change (r y.1, _) = (r (r y.1), _)
    rw [hy]
  · change hatRho 𝔅 hB hβ (hatPar x) 0 (𝒟.mul mulI_mulI hc.smooth hc.mulI (r x, (𝔅.necks hB).hatOp _ le_rfl (crdCx N) hβ (𝒟.a (r x)) 0 ξ)) =
      𝒟.mul mulI_mulI hc.smooth hc.mulI (r x, (𝔅.necks hB).hatOp _ le_rfl (crdCx N) hβ (𝒟.a (r x)) 0 ξ)
    rw [hrx]
    have h4 := 𝒟.hatOp_mul mulI_mulI (crdCx N) hβ hc.smooth hc.mulI hx hrx ((𝔅.necks hB).hatOp_idem le_rfl (crdCx N) hβ (fun _ _ _ => rfl) (𝒟.a_mem hx) 0 ξ)
    rw [e1] at h4 ⊢
    exact h4
  have h1 : evF 0 y (𝒟.proj mulI_mulI (crdCx N) hβ hc.smooth hc.mulI (x, ξ)).2 = (c (𝒟.w x y)).comp (evF 0 y (hatRho 𝔅 hB hβ (hatPar x) 0 ξ)) := by
    change EndBundle.ev _ _ _ _ (𝒟.mul mulI_mulI hc.smooth hc.mulI (r x, (𝔅.necks hB).hatOp _ le_rfl (crdCx N) hβ (𝒟.a (r x)) 0 ξ)) = _
    rw [hrx, 𝒟.ev_mul mulI_mulI hc.smooth hc.mulI hx _ hy, e1]; rfl
  refine ⟨fun hyk => by rw [h1, e3 x hx y hy hyk], fun hyk => ?_⟩
  have h2 := hatPar_mem (h.sub hx)
  rw [h1, hatRho, evF, (𝔅.necks hB).ev_eq_zero mulI_mulI (crdCx N) hβ h2 ((𝔅.necks hB).hatOp_idem le_rfl (crdCx N) hβ (fun _ _ _ => rfl) h2 0 ξ) hyk, ContinuousLinearMap.comp_zero]

/-- **The retraction of the model**: `R(x, ξ) = (r(x), 𝑓̂(c(w_{r(x)}) · ⊕̂ξ))`. It is determined by `bundleRet_fst`, `ev_bundleRet` and `ev_bundleRet_of_notMem`. -/
def bundleRet (h : IsBundleBase 𝔅 L hB β hk r A) (hc : IsProjFamily A c) : (GSp δ hB N) 0 × (formSc N δ hB) 0 → (GSp δ hB N) 0 × (formSc N δ hB) 0 :=
  (exists_bundleRet hβ h hc).choose

variable (h : IsBundleBase 𝔅 L hB β hk r A) (hc : IsProjFamily A c)

/-! ## 2. The formulas -/

theorem bundleRet_fst (y : (GSp δ hB N) 0 × (formSc N δ hB) 0) : (bundleRet hβ h hc y).1 = r y.1 := (exists_bundleRet hβ h hc).choose_spec.2.1 y

/-- **It is a strong bundle retraction over `r`.** -/
theorem isStrongBundleRetraction_bundleRet : IsStrongBundleRetraction (E := GSp δ hB N) (F := formSc N δ hB) r.U (bundleRet hβ h hc) := (exists_bundleRet hβ h hc).choose_spec.1

variable {x : (GSp δ hB N) 0} (hx : x ∈ r.U) (ξ : (formSc N δ hB) 0) {y : (NodedSurface.sigma Y).S} (hy : y ∉ (endSystem δ hB).pts)
include hx

/-- The retraction depends on `x` only through `r(x)`. -/
theorem bundleRet_base : bundleRet hβ h hc (x, ξ) = bundleRet hβ h hc (r x, ξ) := (exists_bundleRet hβ h hc).choose_spec.2.2.1 (x, ξ) (r.idem x hx)

include hy

/-- **The value at the points used for the glued surface**: `c(w) · ρ_a ξ`, with the glued map `w` and the parameters `a` at `r(x)`. -/
theorem ev_bundleRet (hyk : y ∈ (𝔅.necks hB).kept (hatPar (r x))) : evF 0 y (bundleRet hβ h hc (x, ξ)).2 =
    (c (glueMap β 𝔅 L hk (r x) (MultiDisks.proj 𝔅.𝒟 (gluePar (r x)) hk y)).2).comp (evF 0 y (hatRho 𝔅 hB hβ (hatPar (r x)) 0 ξ)) := by
  rw [bundleRet_base hβ h hc hx]
  exact (((exists_bundleRet hβ h hc).choose_spec.2.2.2 (r x) (r.mapsTo hx) (r.idem x hx) ξ).2 y hy).1 hyk

/-- At the other points, `s ≥ R/2 + 3` on a glued neck, the value is `0`. -/
theorem ev_bundleRet_of_notMem (hyk : y ∉ (𝔅.necks hB).kept (hatPar (r x))) : evF 0 y (bundleRet hβ h hc (x, ξ)).2 = 0 := by
  rw [bundleRet_base hβ h hc hx]
  exact (((exists_bundleRet hβ h hc).choose_spec.2.2.2 (r x) (r.mapsTo hx) (r.idem x hx) ξ).2 y hy).2 hyk

omit hy

/-- These formulas determine `R`. -/
theorem eq_bundleRet {η : (formSc N δ hB) 0} (h1 : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar (r x)) →
      evF 0 y η = (c (glueMap β 𝔅 L hk (r x) (MultiDisks.proj 𝔅.𝒟 (gluePar (r x)) hk y)).2).comp (evF 0 y (hatRho 𝔅 hB hβ (hatPar (r x)) 0 ξ)))
    (h2 : ∀ y ∉ (endSystem δ hB).pts, y ∉ (𝔅.necks hB).kept (hatPar (r x)) → evF 0 y η = 0) : η = (bundleRet hβ h hc (x, ξ)).2 := by
  refine evF_ext fun y hy => ?_
  by_cases hyk : y ∈ (𝔅.necks hB).kept (hatPar (r x))
  · rw [h1 y hy hyk, ev_bundleRet hβ h hc hx ξ hy hyk]
  · rw [h2 y hy hyk, ev_bundleRet_of_notMem hβ h hc hx ξ hy hyk]

/-- `R` maps to forms with `ρ_a ξ = ξ`. -/
theorem hatRho_bundleRet : hatRho 𝔅 hB hβ (hatPar (r x)) 0 (bundleRet hβ h hc (x, ξ)).2 = (bundleRet hβ h hc (x, ξ)).2 := by
  rw [bundleRet_base hβ h hc hx]
  exact ((exists_bundleRet hβ h hc).choose_spec.2.2.2 (r x) (r.mapsTo hx) (r.idem x hx) ξ).1

/-- **The fibre over `x`**: `ρ_a ξ = ξ`, and `c(w_x) ξ = ξ` at the points used for the glued surface. -/
theorem bundleRet_eq_self_iff : bundleRet hβ h hc (x, ξ) = (x, ξ) ↔ r x = x ∧ hatRho 𝔅 hB hβ (hatPar x) 0 ξ = ξ ∧
    ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → (c (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)).2).comp (evF 0 y ξ) = evF 0 y ξ := by
  constructor
  · intro h0
    have hrx : r x = x := (bundleRet_fst hβ h hc (x, ξ)).symm.trans (congrArg Prod.fst h0)
    have h1 := hatRho_bundleRet hβ h hc hx ξ
    rw [hrx, h0] at h1
    refine ⟨hrx, h1, fun y hy hyk => ?_⟩
    have h2 := ev_bundleRet hβ h hc hx ξ hy (by rwa [hrx])
    rw [hrx, h0, h1] at h2
    exact h2.symm
  · rintro ⟨hrx, h1, h2⟩
    refine Prod.ext ((bundleRet_fst hβ h hc _).trans hrx) (eq_bundleRet hβ h hc hx ξ (fun y hy hyk => ?_) fun y hy hyk => ?_).symm
    · rw [hrx] at hyk ⊢
      rw [h1, h2 y hy hyk]
    · rw [hrx] at hyk
      exact (𝔅.necks hB).ev_eq_zero mulI_mulI (crdCx N) hβ (hatPar_mem (h.sub hx)) h1 hyk

omit hx in
/-- **The fibre for `c = Pr`**: the forms `ξ` with `ρ_a ξ = ξ` whose values at the points used for the glued surface lie in the image of `T_{w_x}(ℝ × Q)`. -/
theorem bundleRet_eq_self_iff_target {J' : Q → ℝ × E →L[ℝ] ℝ × E} {Pr : RN N → Cx (RN N) →L[ℝ] Cx (RN N)} (h : IsBundleBase 𝔅 L hB β hk r (range L.emb)) (hP : IsCxProj J' L.emb Pr)
    (hx : x ∈ r.U) : bundleRet hβ h hP.isProjFamily (x, ξ) = (x, ξ) ↔ r x = x ∧ hatRho 𝔅 hB hβ (hatPar x) 0 ξ = ξ ∧
      ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → ∀ q, L.emb q = (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)).2 →
        ∀ v, ∃ w, evF 0 y ξ v = embC L.emb J' q w := by
  refine (bundleRet_eq_self_iff hβ h hP.isProjFamily hx ξ).trans (and_congr_right fun hrx => and_congr_right fun _ => forall_congr' fun y => forall_congr' fun hy => forall_congr' fun hyk => ?_)
  obtain ⟨q, hq⟩ := h.value x hx hrx y hy hyk
  constructor
  · intro h q' hq' v
    have h5 := DFunLike.congr_fun h v
    rw [← hq'] at h5
    obtain ⟨w, hw⟩ := hP.into q' (evF 0 y ξ v)
    exact ⟨w, h5.symm.trans hw⟩
  · intro h
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, hw⟩ := h q hq v
    change Pr _ (evF 0 y ξ v) = _
    rw [hw, ← hq, hP.self]

/-! ## 3. Examples -/

omit hx in
variable (𝔅 L hB hk) in
/-- The coretraction `τ` is a base, for maps with values in `ℝ × ℝᴺ`. -/
theorem isBundleBase_tau : IsBundleBase 𝔅 L hB β hk (tauRet hβ 𝔅 L hB) univ := ⟨tauDom_subset_hatDom 𝔅 L hB hβ, fun _ _ _ _ _ _ => mem_univ _⟩

open Ellipsoid in
omit hx in
/-- **An example with one interface**: a building of height two over the ellipsoid `S³` with an interface pair; the hypotheses hold for `r = τ` and the projection onto
`ℝ ⊗ ℂ`, and there is a point `x` with `r(x) = x` and `0 < r_m`. -/
theorem exists_bundleRet_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (B : BuildingData (ellSH hb) (NodedSurface.sigma Y))
      (hB : B.IsBuilding 3 (δ.δ 0).δ) (N : ℕ) (𝔅 : BuildingDisks B) (L : BaseLoops B N) (r : ScRetraction (GSp δ hB N) {x | ∀ m, 0 ≤ x.1 m})
      (c : RN N → Cx (RN N) →L[ℝ] Cx (RN N)), B.top = 1 ∧ Nonempty (IfacePair B) ∧
        IsBundleBase 𝔅 L hB Neck.stdCutoff (fun _ => SmallDiskStructure.agreesOn_j) r univ ∧ IsProjFamily univ c ∧ (∀ q, c q ≠ 0) ∧ ∃ x ∈ r.U, r x = x ∧ ∀ m, 0 < x.1 m := by
  obtain ⟨δ, I, hI, Y, B, hB, N, 𝔅, L, x, h1, h2, h3, h4, h5⟩ := exists_tau_ellipsoid hb hirr
  let P : ℝ × RN N →L[ℝ] ℝ × RN N := (ContinuousLinearMap.inl ℝ ℝ (RN N)).comp (ContinuousLinearMap.fst ℝ ℝ (RN N))
  let c : Cx (RN N) →L[ℝ] Cx (RN N) := P.prodMap P
  have h0 : c ≠ 0 := fun h => one_ne_zero (congrArg (fun T : Cx (RN N) →L[ℝ] Cx (RN N) => (T ((1, 0), 0)).1.1) h)
  exact ⟨δ, I, hI, Y, B, hB, N, 𝔅, L, tauRet Neck.isCutoff_stdCutoff 𝔅 L hB, fun _ => c, h1, h2, isBundleBase_tau 𝔅 L hB Neck.isCutoff_stdCutoff _,
    ⟨contDiff_const, fun _ v => Prod.ext (map_neg P v.2) rfl, fun _ _ _ => rfl⟩, fun _ => h0, x, h3, h4, h5⟩

end SFT
