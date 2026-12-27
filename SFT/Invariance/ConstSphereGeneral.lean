import SFT.Invariance.ConstSphereOnto
import SFT.Hamiltonian.BoundaryAt
import SFT.Hamiltonian.IndexSolutions
import SFT.Perturbation.ProductPositionReduced

/-!
# General position at the constant spheres

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 14 and §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definition 15.3.5; Eliashberg–Givental–Hofer (arXiv math/0010059), §1.7 and §2.

The constant maps of the sphere with three marked points to `ℝ × Q` are solutions of `∂̄_J̃ = 0`.

* `Building.F_eq_fiberZero_of_isHolomorphic`: at an object over a holomorphic building the section `∂̄_J̃` is zero.
* `Building.exists_constCentre`: around such a solution there is a chart whose centre is a constant sphere.
* **`Building.isInGeneralPositionAt_constSphere`**: `∂̄_J̃`, without a perturbation, is in general position at the constant spheres.
* **`Building.exists_kerEquiv_constSphere`**: the kernel of the operator is `T_{q₀}Q = E`, of dimension `2 n - 1`: the field of a vector in the kernel is a constant tangent vector of `Q` at `q₀`. (The shift in the direction of `ℝ` is divided out in the space of buildings.)
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.GroupoidalCategory Polyfold.GCT ChartData Building SFT.Perturbation StrongPolyfoldBundle EndSystem.EndBundle SFT.Filler
open SFT.Fredholm (Ambient tanMap)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- Vectors which have constant values `(0, j ξ)` depend linearly on `ξ`. -/
theorem exists_kerMap_aux {Y V F E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup F] [Module ℝ F] [AddCommGroup E] [Module ℝ E] (y₀ : Y) (f : Y → V →ₗ[ℝ] ℝ × F) (j : E →ₗ[ℝ] F) (hj : Injective j) (K : Submodule ℝ V)
    (h : ∀ α ∈ K, ∃ ξ, ∀ y, f y α = (0, j ξ)) (h' : ∀ α, (∀ y, f y α = 0) → α = 0) : ∃ κ : K →ₗ[ℝ] E, Injective κ ∧ ∀ (α : K) y, f y α.1 = (0, j (κ α)) := by
  obtain ⟨g, hg⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hj)
  let κ : K →ₗ[ℝ] E := g ∘ₗ LinearMap.snd ℝ ℝ F ∘ₗ f y₀ ∘ₗ K.subtype
  have h1 : ∀ (α : K) y, f y α.1 = (0, j (κ α)) := fun α y => by
    obtain ⟨ξ, hξ⟩ := h α.1 α.2
    have h2 : κ α = ξ := (congrArg (fun c : ℝ × F => g c.2) (hξ y₀)).trans (LinearMap.congr_fun hg ξ)
    rw [h2]; exact hξ y
  refine ⟨κ, (injective_iff_map_eq_zero κ).2 fun α hα => Subtype.ext (h' α.1 fun y => ?_), h1⟩
  rw [h1 α y, hα, map_zero]; rfl

/-- The same with an isomorphism, if the dimensions are equal. -/
theorem exists_kerEquiv_aux {Y V F E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup F] [Module ℝ F] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (y₀ : Y) (f : Y → V →ₗ[ℝ] ℝ × F) (j : E →ₗ[ℝ] F) (hj : Injective j) (K : Submodule ℝ V)
    (h : ∀ α ∈ K, ∃ ξ, ∀ y, f y α = (0, j ξ)) (h' : ∀ α, (∀ y, f y α = 0) → α = 0) (hK : FiniteDimensional ℝ K ∧ finrank ℝ K = finrank ℝ E) : ∃ κ : K ≃ₗ[ℝ] E, ∀ (α : K) y, f y α.1 = (0, j (κ α)) := by
  obtain ⟨κ, h1, h2⟩ := exists_kerMap_aux y₀ f j hj K h h'
  have := hK.1
  refine ⟨LinearMap.linearEquivOfInjective κ h1 hK.2, fun α y => ?_⟩
  rw [LinearMap.linearEquivOfInjective_apply]; exact h2 α y

/-! ## 1. A chart around a constant sphere -/

/-- **A chart whose centre is isomorphic to a constant sphere** has a constant sphere at its centre. -/
theorem ChartData.isConstCentre_of_iso [CompactSpace Q] [HasProperEmbedding E Q] (X : ChartData δ) (q₀ : Q) {P : Set S2} (hP : P.ncard = 3) (f : Building.Iso (constSphere (H := H) q₀ hP (δ.δ 0).δ) (bld X.hB)) : ∃ r, X.IsConstCentre r q₀ := by
  have hnp : ∀ x, x ∉ (constSphere (H := H) q₀ hP (δ.δ 0).δ).data.punct := by
    rintro x ((hz | ⟨z', hz⟩) | (hz | ⟨z', hz⟩))
    · exact hz
    · exact constData_iface q₀ _ _ hz
    · exact hz
    · exact constData_iface q₀ _ _ hz
  have htop : (bld X.hB).data.top = 0 := Nat.le_zero.1 f.symm.top_le
  obtain ⟨c, hc⟩ := f.comm_a
  have hconn : ConnectedSpace (constSphere (H := H) q₀ hP (δ.δ 0).δ).dom.S := inferInstanceAs (ConnectedSpace (spheres Unit).S)
  refine ⟨c 0, ?_, ?_, ?_, ?_, htop, ?_, ?_, ?_, ?_⟩
  · exact f.φ.nodes.symm.trans ((congrArg (Sym2.map f.φ.φ '' ·) nodes_spheres).trans (image_empty _))
  · exact f.neg.symm.trans (image_empty _)
  · exact f.pos.symm.trans (image_empty _)
  · refine (congrArg ncard f.mark.symm).trans ((ncard_image_of_injective _ f.φ.φ.injective).trans ((ncard_image_of_injective _ fun a b h => ?_).trans hP))
    exact congrArg (fun z : (spheres Unit).S => z.2) h
  · funext y
    obtain ⟨x, rfl⟩ := f.φ.surjective y
    exact (hc x (hnp x)).trans (zero_add _)
  · funext y
    obtain ⟨x, rfl⟩ := f.φ.surjective y
    exact f.comm_u x (hnp x)
  · exact f.φ.surjective.connectedSpace f.φ.φ.continuous
  · exact (nodalEuler_iso f.φ isClopen_univ).symm.trans nodalEuler_sphere

namespace Building

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

include hR in
/-- **Over a holomorphic building the section is zero.** -/
theorem F_eq_fiberZero_of_isHolomorphic {α : Building H 3 (δ.δ 0).δ} (hα : α.IsHolomorphic) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) : R.F x = fiberZero R.S.A.P x := by
  obtain ⟨T⟩ := ChartTriv.nonempty R x
  obtain ⟨e⟩ := buildingClass_eq.1 ((buildingClass_bld T T.mem).trans hx)
  have h1 : (T.bld x).crSection δ = 0 := crSection_eq_zero_iff.2 (e.isHolomorphic_iff.2 hα)
  have h2 := T.form_section hR T.mem (R.hF.1.1 x)
  have h3 : T.form x ⟨R.F x, R.hF.1.1 x⟩ = 0 := h2.trans (Subtype.ext h1)
  exact congrArg Subtype.val (ChartTriv.form_injective T T.mem (h3.trans (map_zero _).symm))

variable (q₀ : Q) {P : Set S2} (hP : P.ncard = 3)

/-- **A chart around an object over a constant sphere.** -/
theorem exists_constCentre {x : R.S.A.Obj} (hx : R.g x = buildingClass δ (constSphere q₀ hP (δ.δ 0).δ)) : ∃ (i : CRChart δ fun _ => True) (_ : TrivAt R i x) (r : ℝ), i.X.IsConstCentre r q₀ := by
  obtain ⟨_, T, _, _, ⟨f⟩⟩ := exists_triv_iso R (constSphere q₀ hP (δ.δ 0).δ)
  obtain ⟨T₀⟩ := ChartTriv.nonempty R x
  obtain ⟨e⟩ := buildingClass_eq.1 ((buildingClass_bld T₀ T₀.mem).trans hx)
  obtain ⟨t⟩ := exists_trivAt (T₀.rep T₀.mem) (e.trans f)
  exact ⟨_, t, T.i.X.isConstCentre_of_iso q₀ hP f⟩

/-! ## 2. The kernel -/

section Kernel

variable {x : R.S.A.X.PObj.Level 1} {i : CRChart δ fun _ => True} (t : TrivAt R i (R.S.A.X.PObj.levelVal 1 x))

/-- The field of a tangent vector at the point `y` of the domain, as a linear map. -/
def fieldAt (y : i.X.Srf.S) : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] ℝ × (Fin i.X.N → ℝ) where
  toFun α := fldA i.X.𝓕.𝔅 i.X.L i.X.v₀ (t.coord α).1.2.2 y
  map_add' α β := by
    have h1 : t.coord (α + β) = t.coord α + t.coord β := map_add (fiberCoord t.toTriv.chart.isChart t.mem_source) α β
    rw [h1]
    exact (congrArg (cvT i.X.N).symm (map_add (derMap i.X.𝓕.𝔅 i.X.L i.X.v₀ y) _ _)).trans (map_add _ _ _)
  map_smul' c α := by
    have h1 : t.coord (c • α) = c • t.coord α := map_smul (fiberCoord t.toTriv.chart.isChart t.mem_source) c α
    rw [h1]
    exact (congrArg (cvT i.X.N).symm (map_smul (derMap i.X.𝓕.𝔅 i.X.L i.X.v₀ y) c _)).trans (map_smul _ _ _)

variable {q₀} {r : ℝ} (hc : i.X.IsConstCentre r q₀) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (h0 : R.F (R.S.A.X.PObj.levelVal 1 x) = fiberZero R.S.A.P (R.S.A.X.PObj.levelVal 1 x))
  {L : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization R.F (zeroMultisection R.S.A) x).support)

include hR hc hF h0 hL in
/-- **The field of a vector in the kernel is a constant tangent vector of `Q`.** -/
theorem exists_fieldAt_eq {α : R.S.A.X.PObj.tangentFiber x} (hα : L α = 0) : ∃ ξ : E, ∀ y, fieldAt t y α = (0, tanMap E (emC i.X.L) q₀ ξ) := by
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (isProperEmbedding_emC i.X.L)
  obtain ⟨u, hu⟩ := t.exists_dVar_eq hc.top hc.center_smooth α
  have h1 := t.fiberLin_eq_scDeriv_sec hR hF hc.center_smooth h0 hL hu
  rw [hα, map_zero] at h1
  obtain ⟨c, hc1, hc2, hc3⟩ := hc.exists_tangent_of_scDeriv_eq_zero i.D 𝒜 h1.symm
  obtain ⟨a, ξ, h2⟩ := 𝒜.exists_tv_of hc2
  refine ⟨ξ, fun y => ?_⟩
  have h3 : fieldAt t y α = i.X.fldV u y := congrArg (fun w : i.X.Sp 0 => fldA i.X.𝓕.𝔅 i.X.L i.X.v₀ w.1.2.2 y) hu.symm
  rw [h3, hc3 y]
  have h4 : a = 0 := (congrArg Prod.fst h2).symm.trans hc1
  rw [h2, h4]; rfl

include hc in
/-- A tangent vector whose field is zero is zero. -/
theorem eq_zero_of_fieldAt {α : R.S.A.X.PObj.tangentFiber x} (hα : ∀ y, fieldAt t y α = 0) : α = 0 :=
  fiberCoord_injective t.mem_source ((hc.eq_zero_of_fld hα).trans (map_zero _).symm)

set_option maxHeartbeats 1000000 in
include hR hc hF h0 hL in
/-- **The kernel maps injectively to `T_{q₀}Q`.** -/
theorem exists_kerMap : ∃ κ : LinearMap.ker L →ₗ[ℝ] E, Injective κ ∧ ∀ α y, fieldAt t y α.1 = (0, tanMap E (emC i.X.L) q₀ (κ α)) := by
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (isProperEmbedding_emC i.X.L)
  obtain ⟨y₀, -⟩ := i.X.A.nonempty 0
  exact exists_kerMap_aux y₀ (fieldAt t) (tanMap E (emC i.X.L) q₀).toLinearMap (𝒜.injective_tan q₀) (LinearMap.ker L) (fun α hα => exists_fieldAt_eq hR t hc hF h0 hL (LinearMap.mem_ker.1 hα)) fun α => eq_zero_of_fieldAt t hc

set_option maxHeartbeats 1000000 in
include hR hc hF h0 hL in
/-- **The kernel is `T_{q₀}Q`**, if it has the dimension of `Q`. -/
theorem exists_kerEquiv (hK : FiniteDimensional ℝ (LinearMap.ker L) ∧ finrank ℝ (LinearMap.ker L) = finrank ℝ E) : ∃ κ : LinearMap.ker L ≃ₗ[ℝ] E, ∀ α y, fieldAt t y α.1 = (0, tanMap E (emC i.X.L) q₀ (κ α)) := by
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (isProperEmbedding_emC i.X.L)
  obtain ⟨y₀, -⟩ := i.X.A.nonempty 0
  exact exists_kerEquiv_aux y₀ (fieldAt t) (tanMap E (emC i.X.L) q₀).toLinearMap (𝒜.injective_tan q₀) (LinearMap.ker L) (fun α hα => exists_fieldAt_eq hR t hc hF h0 hL (LinearMap.mem_ker.1 hα)) (fun α => eq_zero_of_fieldAt t hc) hK

end Kernel

/-! ## 3. The theorems -/

variable (hn : 2 ≤ n)

include hR hn in
/-- **The operator at a constant sphere is onto.** -/
theorem surjective_constSphere {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (constSphere q₀ hP (δ.δ 0).δ)) {L : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}}
    (hL : L ∈ (linearization R.F (zeroMultisection R.S.A) x).support) : Surjective L := by
  obtain ⟨hF, -⟩ := isTameFredholm_rep hn hR
  obtain ⟨i, t, r, hc⟩ := exists_constCentre q₀ hP hx
  obtain ⟨κ, h1, -⟩ := exists_kerMap hR t hc hF (F_eq_fiberZero_of_isHolomorphic hR (isHolomorphic_constSphere q₀ hP δ) hx) hL
  obtain ⟨d⟩ := nonempty_localLinData_of_hasRepNear ((isScPlusMultisection_zeroMultisection R.S.A).hasRepNear (R.S.A.X.PObj.levelVal 1 x))
  refine surjective_of_finrank_ker_le hF (hasScPlusSectionsThrough_rep R) (mem_smoothSet_of_isLevel (isLevel_constSphere q₀ hP δ) hx) d hL (isIndexAt_constSphere q₀ hP δ hn hR hx) ?_
  have h2 := LinearMap.finrank_le_finrank_of_injective h1
  rw [H.dim] at h2
  omega

include hR hn in
/-- The kernel of the operator at a constant sphere has the dimension of `Q`. -/
theorem finrank_ker_constSphere {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (constSphere q₀ hP (δ.δ 0).δ)) {L : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}}
    (hL : L ∈ (linearization R.F (zeroMultisection R.S.A) x).support) : FiniteDimensional ℝ (LinearMap.ker L) ∧ finrank ℝ (LinearMap.ker L) = finrank ℝ E := by
  obtain ⟨hF, -⟩ := isTameFredholm_rep hn hR
  obtain ⟨d⟩ := nonempty_localLinData_of_hasRepNear ((isScPlusMultisection_zeroMultisection R.S.A).hasRepNear (R.S.A.X.PObj.levelVal 1 x))
  have h3 := finrank_ker_of_isIndexAt hF (hasScPlusSectionsThrough_rep R) (mem_smoothSet_of_isLevel (isLevel_constSphere q₀ hP δ) hx) d hL (isIndexAt_constSphere q₀ hP δ hn hR hx)
  have h4 := h3.2 (surjective_constSphere hR q₀ hP hn hx hL)
  exact ⟨h3.1, by rw [H.dim]; omega⟩

include hR hn in
/-- **The kernel of the operator at a constant sphere is `T_{q₀}Q`**: in every chart whose centre is the constant sphere (`exists_constCentre`) the fields of the vectors of the kernel are the constant fields `(0, ξ)`, `ξ ∈ T_{q₀}Q`. -/
theorem exists_kerEquiv_constSphere {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (constSphere q₀ hP (δ.δ 0).δ)) {L : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}}
    (hL : L ∈ (linearization R.F (zeroMultisection R.S.A) x).support)
    {i : CRChart δ fun _ => True} (t : TrivAt R i (R.S.A.X.PObj.levelVal 1 x)) {r : ℝ} (hc : i.X.IsConstCentre r q₀) : ∃ κ : LinearMap.ker L ≃ₗ[ℝ] E, ∀ α y, fieldAt t y α.1 = (0, tanMap E (emC i.X.L) q₀ (κ α)) :=
  exists_kerEquiv hR t hc (isTameFredholm_rep hn hR).1 (F_eq_fiberZero_of_isHolomorphic hR (isHolomorphic_constSphere q₀ hP δ) hx) hL (finrank_ker_constSphere hR q₀ hP hn hx hL)

/-- If the centre of a chart has one floor, the reduced tangent space at the centre is the whole tangent space. -/
theorem reducedTangentFiber_eq_top_of_top {x : R.S.A.X.PObj.Level 1} {i : CRChart δ fun _ => True} (t : TrivAt R i (R.S.A.X.PObj.levelVal 1 x)) (ht : i.X.B.top = 0) (φ : MChart R.S.A.Obj) (hφ : R.S.A.X.PObj.IsChart φ) (hx : R.S.A.X.PObj.levelVal 1 x ∈ φ.source) (k : ℕ) (V : ScBanach)
    (T : ScIso φ.model.E ((ScBanach.const (Fin k → ℝ)).prod V)) (hT : φ.model.C = T 0 ⁻¹' quadrant k V 0) (α : R.S.A.X.PObj.tangentFiber x) : α ∈ reducedTangentFiber hφ hx T := by
  obtain ⟨m, W, T', hT'⟩ := t.toTriv.chart.φ.model.isPartialQuadrant
  rw [reducedTangentFiber_eq (hφ := hφ) (hx := hx) (T := T) (hψ := t.toTriv.chart.isChart) (hx' := t.mem_source) (T' := T') hT hT', reducedTangentFiber, Submodule.mem_comap]
  have hC : (univ : Set (t.toTriv.chart.φ.model.E 0)) = t.toTriv.chart.φ.model.C := by
    refine (eq_univ_of_forall fun p => ?_).symm
    have hE : IsEmpty (Fin i.X.B.top) := by rw [ht]; infer_instance
    exact fun m => hE.elim m
  obtain rfl := eq_zero_of_quadrant_univ T' (hC.trans hT')
  exact (mem_minimalSubspaceWith T').2 fun i => i.elim0

include hR hn in
/-- The operators at a constant sphere are onto on the reduced tangent space. -/
theorem isReducedOnto_constSphere {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (constSphere q₀ hP (δ.δ 0).δ)) : IsReducedOntoAtLevel R.F (zeroMultisection R.S.A) x := by
  intro L hL φ hφ hxφ k V T hT w
  obtain ⟨α, hα⟩ := surjective_constSphere hR q₀ hP hn hx hL w
  obtain ⟨i, t, r, hc⟩ := exists_constCentre q₀ hP hx
  exact ⟨⟨α, reducedTangentFiber_eq_top_of_top t hc.top φ hφ hxφ k V T hT α⟩, hα⟩

include hR hn in
/-- **The section `∂̄_J̃` is in general position at the constant spheres**, without a perturbation. -/
theorem isInGeneralPositionAt_constSphere {x : R.S.A.Obj} (hx : R.g x = buildingClass δ (constSphere q₀ hP (δ.δ 0).δ)) : IsInGeneralPositionAt R.F (zeroMultisection R.S.A) x :=
  ⟨mem_iInter.1 (mem_smoothSet_of_isLevel (isLevel_constSphere q₀ hP δ) hx) 1, isReducedOnto_constSphere hR q₀ hP hn hx⟩

end Building

end SFT
