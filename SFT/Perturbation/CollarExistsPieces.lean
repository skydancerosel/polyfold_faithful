import SFT.Perturbation.CollarExistsBranch
import SFT.Perturbation.CollarExistsSame
import SFT.Perturbation.EndBlindBuildings
import SFT.Perturbation.InductionStepBasics

/-!
# The local sections over the pieces, and the values of the collar formula

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4.

* `ChartTriv.secForm`: the form on the member `r` of the chart which belongs to a section.
* `eval_formClass_secForm`: a functor with a local section structure, as a function of the forms on the members of the chart.
* **`exists_pieceSections`**: near the centre of a chart an end-blind multisection has a local section structure whose forms have support in one compact part of the core.
* `isCollarValue_of_isCollarAt`: a function which satisfies the collar formula near `p` has the value of the formula for all decompositions near the identity.
* `exists_triv_area`: trivializations of the bundle by charts with constant areas near the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open BuildingDisks NodedSurface ChartData SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. Sections over a chart as forms -/

namespace ChartTriv

variable {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x)

theorem objAt_pt {y : R.S.A.Obj} (hy : y ∈ T.V) : T.objAt (T.pt y).1 = y := by
  rw [T.objAt_of_mem (T.pt y).2]; exact T.iso.base.left_inv y hy

theorem pt_objAt {r : T.i.X.Sp 0} (hr : r ∈ T.i.X.O) (h : (ULift.up ⟨r, hr⟩ : T.i.X.Space) ∈ T.V') : T.pt (T.objAt r) = ⟨r, hr⟩ := by
  rw [T.objAt_of_mem hr, pt, T.iso.base.right_inv _ h]

theorem objAt_mem {r : T.i.X.Sp 0} (hr : r ∈ T.i.X.O) (h : (ULift.up ⟨r, hr⟩ : T.i.X.Space) ∈ T.V') : T.objAt r ∈ T.V := by
  rw [T.objAt_of_mem hr]; exact T.iso.base.mapsTo_inv h

open Classical in
/-- The form on the member `r` which belongs to the vector `w`, if this lies in the fibre over `r`. -/
def wForm (w : R.S.A.W) (r : T.i.X.Sp 0) (hr : r ∈ T.i.X.O) : (T.i.X.glued r hr).Forms := if h : T.vec w ∈ T.i.D.model.fib ⟨r, hr⟩ then T.i.D.formOf ⟨r, hr⟩ (T.vec w) h else 0

/-- **The form on the member `r` of the chart which belongs to the section `s`.** -/
def secForm (s : R.S.A.Obj → R.S.A.W) (r : T.i.X.Sp 0) (hr : r ∈ T.i.X.O) : (T.i.X.glued r hr).Forms := T.wForm (s (T.objAt r)) r hr

theorem wForm_eq {w : R.S.A.W} {r : T.i.X.Sp 0} {hr : r ∈ T.i.X.O} (h : T.vec w ∈ T.i.D.model.fib ⟨r, hr⟩) : T.wForm w r hr = T.i.D.formOf ⟨r, hr⟩ (T.vec w) h := dif_pos h

theorem secForm_pt {s : R.S.A.Obj → R.S.A.W} {y : R.S.A.Obj} (hy : y ∈ T.V) (w : R.S.A.P ⁻¹' {y}) (hw : w.1 = s y) : T.secForm s (T.pt y).1 (T.pt y).2 = Building.Forms.up _ (T.form y w) := by
  rw [secForm, T.objAt_pt hy, ← hw, T.wForm_eq (T.vec_mem hy w.2), T.up_form hy w]

/-- The points of the chart near the centre belong to objects of a given neighbourhood. -/
theorem eventually_objAt (hT : T.ψ x = T.i.X.centerPt) {O : Set R.S.A.Obj} (hO : IsOpen O) (hx : x ∈ O) : ∀ᶠ r in 𝓝 T.i.X.center, ∀ hr : r ∈ T.i.X.O, (ULift.up ⟨r, hr⟩ : T.i.X.Space) ∈ T.V' ∧ T.objAt r ∈ O := by
  filter_upwards [T.exists_pt hT (hO.mem_nhds hx)] with r h hr
  obtain ⟨y, ⟨h1, h2⟩, h3⟩ := h hr
  have h4 : T.ψ y = ULift.up ⟨r, hr⟩ := ULift.ext _ _ h3
  refine ⟨h4 ▸ T.iso.base.mapsTo h2, ?_⟩
  have h5 := T.objAt_pt h2
  rw [h3] at h5
  rw [show T.objAt r = y from h5]; exact h1

/-- To prove a statement for a member `r` one may assume that `r` is the point of an object. -/
theorem of_objAt {P : ∀ r : T.i.X.Sp 0, r ∈ T.i.X.O → Prop} {r : T.i.X.Sp 0} (hr : r ∈ T.i.X.O) (h : (ULift.up ⟨r, hr⟩ : T.i.X.Space) ∈ T.V') (hP : P (T.pt (T.objAt r)).1 (T.pt (T.objAt r)).2) : P r hr := by
  have h1 := T.pt_objAt hr h
  have h2 : ∀ a : T.i.X.O, a = ⟨r, hr⟩ → P a.1 a.2 → P r hr := by rintro _ rfl h; exact h
  exact h2 _ h1 hP

open Classical in
/-- **The values of a functor on the forms on the members of the chart**, by a local section structure. -/
theorem eval_formClass_secForm {Λ : FormSpace δ → ℚ≥0} {O : Set R.S.A.Obj} (hOV : O ⊆ T.V) {k : ℕ} {s : Fin k → R.S.A.Obj → R.S.A.W} {σ : Fin k → ℚ≥0} (hs : IsLocalRepOn R.S.A (pullΛ R Λ) O s σ) {r : T.i.X.Sp 0} (hr : r ∈ T.i.X.O) (h : (ULift.up ⟨r, hr⟩ : T.i.X.Space) ∈ T.V') (hO : T.objAt r ∈ O)
    (η : (T.i.X.glued r hr).Forms) : Λ (formClass (T.i.X.glued r hr) η) = ∑ i, if η = T.secForm (s i) r hr then σ i else 0 := by
  revert η
  refine T.of_objAt (P := fun r hr => ∀ η : (T.i.X.glued r hr).Forms, Λ (formClass (T.i.X.glued r hr) η) = ∑ i, if η = T.secForm (s i) r hr then σ i else 0) hr h fun η => ?_
  have hyV := hOV hO
  obtain ⟨w, hw⟩ := T.form_surjective hyV η.down
  have h1 := (T.pullΛ_form Λ hyV w).symm.trans (hs.2.2.2 w.1 (by rw [show R.S.A.P w.1 = T.objAt r from w.2]; exact hO))
  rw [hw] at h1
  change Λ (formClass (T.bld (T.objAt r)) (Building.Forms.up _ η.down)) = _
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : R.S.A.P (s i (T.objAt r)) = T.objAt r := (hs.2.1 i).1 _ hO
  rw [T.secForm_pt hyV ⟨s i (T.objAt r), h2⟩ rfl, show R.S.A.P w.1 = T.objAt r from w.2]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · refine ULift.ext _ _ ?_
    rw [← hw, show w = ⟨s i (T.objAt r), h2⟩ from Subtype.ext h]; rfl
  · have h3 : T.form (T.objAt r) w = T.form (T.objAt r) ⟨s i (T.objAt r), h2⟩ := hw.trans (congrArg ULift.down h)
    exact congrArg Subtype.val (T.form_injective hyV h3)

/-! ## 2. The sections over a chart at a piece -/

/-- **The local section structure of an end-blind multisection near the centre of a chart**: the forms have their support in one compact part of the core. -/
theorem exists_pieceSections (hT : T.ψ x = T.i.X.centerPt) {Λ : FormSpace δ → ℚ≥0} (h : (ebClass R).mem (pullΛ R Λ) x) :
    ∃ (O : Set R.S.A.Obj) (k : ℕ) (s : Fin k → R.S.A.Obj → R.S.A.W) (σ : Fin k → ℚ≥0) (W : Set T.i.X.Srf.S) (ℓ₀ : ℝ), IsOpen O ∧ x ∈ O ∧ O ⊆ T.V ∧ IsLocalRepOn R.S.A (pullΛ R Λ) O s σ ∧ IsOpen W ∧ T.i.X.Srf.nodalPts ⊆ W ∧ 0 ≤ ℓ₀ ∧
      ∀ i, ∀ (r : T.i.X.Sp 0) (hr : r ∈ T.i.X.O), (ULift.up ⟨r, hr⟩ : T.i.X.Space) ∈ T.V' → T.objAt r ∈ O → ∀ ζ v, (T.secForm (s i) r hr).eval ζ v ≠ 0 →
        ∃ y ∈ MultiDisks.dom T.i.X.𝓕.𝔅.𝒟 (gluePar r.1), T.i.X.pr r y = ζ ∧ y ∈ (W ∪ discPart (X := T.i.X.Srf) T.i.X.𝓕.𝔅.chart T.i.X.freePts ℓ₀)ᶜ := by
  obtain ⟨L, O, k, s, σ, h1, h2, h3, h4, h5⟩ := (ebClass_mem_iff T T.i.X.isDiscs_chart).1 h
  choose W w1 w2 w3 using fun j => (h5 j).nodes
  have hc : (T.pt x).1 = T.i.X.center := by rw [pt, hT]; rfl
  refine ⟨O, k, s, σ, ⋂ j, W j, max (L - 1) 0, h1, h2, h3, h4, isOpen_iInter_of_finite w1, subset_iInter fun j => ?_, le_max_right _ _, fun i r hr hV hO => ?_⟩
  · refine fun z hz => w2 j ⟨hz, ?_⟩
    rw [hc]; exact CenterFam.mem_dom_center (A := T.i.X.toFam) z
  · refine T.of_objAt (P := fun r hr => ∀ ζ v, (T.secForm (s i) r hr).eval ζ v ≠ 0 →
        ∃ y ∈ MultiDisks.dom T.i.X.𝓕.𝔅.𝒟 (gluePar r.1), T.i.X.pr r y = ζ ∧ y ∈ ((⋂ j, W j) ∪ discPart (X := T.i.X.Srf) T.i.X.𝓕.𝔅.chart T.i.X.freePts (max (L - 1) 0))ᶜ) hr hV fun ζ v hne => ?_
    have hP : R.S.A.P (s i (T.objAt r)) = T.objAt r := (h4.2.1 i).1 _ hO
    rw [T.secForm_pt (h3 hO) ⟨_, hP⟩ rfl] at hne
    refine exists_rep_of_ne_zero (le_max_right _ _) (((h5 i).vanish _ hO ⟨_, hP⟩ rfl).mono (discPart_anti _ _ (le_max_left _ _))) ((w3 i _ hO ⟨_, hP⟩ rfl).mono (iInter_subset W i)) fun h0 => hne ?_
    exact congrArg (fun A : E2 →L[ℝ] ℝ × E => A v) h0

end ChartTriv

/-! ## 3. The collar formula for all decompositions -/

section Value

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {db : p.floorPieces → DiscFam δ} {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {Λb : p.floorPieces → FormSpace δ → ℚ≥0} {Λ : FormSpace δ → ℚ≥0}

/-- **The value of the formula for all decompositions near the identity.** -/
theorem isCollarValue_of_isCollarAt (hU : UniqueNearId p db) (hd : ∀ b, IsDiscField (V b) (db b)) (hV : ∀ b, p.piece b ∈ V b) (hΛ : IsCollarAt stdRho p db Λb Λ) (hX : X.IsFull) (hXb : ∀ b, (Xb b).IsFull)
    (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) :
    ∀ᶠ σ in atTop, ∃ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) ∧ ∃ 𝒩 : PieceTest Φ Φb, ∀ᶠ L in atTop, ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O,
      ∀ {β : p.floorPieces → Building H 3 (δ.δ 0).δ} (D : Decomposition stdRho L db β (X.glued x hx)) {q : ∀ b, (Xb b).Sp 0} {hq : ∀ b, q b ∈ (Xb b).O} (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))), (∀ b, q b ∈ U b) →
        D.IsExact (fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (db b) σ (q b) (hq b))) → D.IsNearId Φ Φb 𝒩 (Building.Iso.refl _) Ψ → ∀ e, D.IsCollarValue Λb e (Λ (formClass (X.glued x hx) e)) := by
  filter_upwards [hU V hd hV X Xb Φ Φb hX hXb, hΛ X Xb Φ Φb hX hXb] with σ ⟨U, u1, 𝒩, h1⟩ h2
  refine ⟨U, u1, 𝒩, ?_⟩
  filter_upwards [h1, h2 U u1 𝒩, eventually_ge_atTop 0] with L h1 h2 hL
  filter_upwards [h1, h2] with x h1 h2 hx β D q hq Ψ hqU hD hN e
  obtain ⟨α, Ψ₀, q', hq', β', Ψ', a1, D', a2, a3, a4⟩ := h2 hx
  obtain ⟨T⟩ := h1 hx α Ψ₀ q' hq' β' Ψ' D' _ (Building.Iso.refl _) q hq β Ψ D a1 hqU a2 hD a3 hN
  have h3 := T.isCollarValue (a2.mdifferentiableAt hL) (hD.mdifferentiableAt hL) (a4 ((Ψ₀.trans (Building.Iso.refl _).symm).symm.actCLE e))
  have h4 : ∀ {α α' : Building H 3 (δ.δ 0).δ} (f : Building.Iso α α') (e : α'.Forms), f.actCLE (f.symm.actCLE e) = e := fun f e => by
    rw [← Building.Iso.actCLE_trans, show f.symm.trans f = Building.Iso.refl _ from Building.Iso.ext (by ext x; exact f.φ.φ_symm_apply x), Building.Iso.actCLE_refl]
  rw [h4] at h3
  have h5 := formClass_iso (Ψ₀.trans (Building.Iso.refl _).symm).symm e
  rwa [h5] at h3

end Value

/-! ## 4. Trivializations with constant areas near the centre -/

/-- **Every building is the centre of a chart with constant areas near the centre which trivializes the bundle.** -/
theorem exists_triv_area (R : CRRep δ) (α : Building H 3 (δ.δ 0).δ) : ∃ (y : R.S.A.Obj) (T : ChartTriv R y), R.g y = buildingClass δ α ∧ T.ψ y = T.i.X.centerPt ∧ T.i.X.AreaNear := by
  obtain ⟨y, hy⟩ := exists_obj R α
  obtain ⟨X₀, -, ⟨e⟩, -, hA⟩ := Building.exists_chartData_area δ α Neck.isCutoff_stdCutoff
  obtain ⟨W, hW, h1⟩ := (holdsForSmall_crData (δ := δ)) X₀
  obtain ⟨U, a1, a2, a3, a4, h2, -, hX⟩ := X₀.exists_isFull hW
  obtain ⟨D⟩ := h1 U a1 a2 a3 a4 h2
  let i : CRChart δ (fun _ => True) := ⟨X₀.withU U a1 a2 a3 a4, hX, trivial, D⟩
  have hAi : i.X.AreaNear := hA.withU a1 a2 a3 a4
  obtain ⟨Φ, -⟩ := i.X.exists_isoCenter
  have h2 : zcls R y = clsAt (buildingsData δ) i i.X.centerPt := by
    obtain ⟨j, q, h2, ⟨e'⟩⟩ := hy
    exact h2.trans (clsAt_eq_iff.2 ⟨(e'.symm.trans e.symm).trans Φ⟩)
  obtain ⟨T, hT⟩ := exists_triv_of_mem h2
  have h4 : T.ψ y = T.i.X.centerPt := by
    have h3 := T.zcls_eq T.mem
    revert h3
    generalize T.ψ y = p
    revert p
    rw [hT]
    intro p h3
    obtain ⟨g, hg⟩ := clsAt_eq (h2.symm.trans h3)
    rw [← hg]; exact smul_centerPt _ g
  exact ⟨y, T, (buildingClass_bld T T.mem).symm.trans (buildingClass_eq.2 (((T.rep T.mem).π_eq_iff hy).1 rfl)), h4, hT ▸ hAi⟩

end SFT
