import SFT.Orientation.PointGlue
import SFT.Orientation.FullRead
import SFT.Orientation.CrossChange

/-!
# Units, fibres and decorations for a point near the centre of a chart

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3, §18.4 and Lecture 11.1.

The transition from the chart centred at a smooth object `y` to a chart in which `y` is given by a point `p₀'` which need not be the centre.

* `crossT_unit`, `crossK_unit`: for a unit the maps `Tσ` and `μ(σ, ·)` are the changes of the charts.
* `ChartData.act_point`, `ChartData.deco_point`, `ChartData.formRel_point`: the fibres, the decorations and the values of the forms.
* `ChartTriv.crossT_eq_change'`, `ChartTriv.crossK_eq_morIso'`: `Tσ` and `μ(σ, ·)` for a morphism to an object `y'` in the domain of a chart centred at another object.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.StrongRetr StrongBundle MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

universe u

/-! ## 1. Units -/

section Unit

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj} [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B) {x : Obj} (hx : X.src (X.unit x) = x) (hx' : X.tgt (X.unit x) = x) (hs : x ∈ X.PObj.smoothSet) (p p' : ChartPoint B x)

/-- The inverse of the source map of the sheet of `σ` is continuous at `s(σ)`. -/
theorem tendsto_srcInv (σ : Mor) : Tendsto (X.sheetAt σ).srcInv (𝓝 (X.src σ)) (𝓝 σ) := by
  have h2 := ((X.sheetAt σ).isScDiffeoOn_src.isScSmoothOn_inv.continuousOn.continuousAt ((X.sheetAt σ).isScDiffeoOn_src.isOpen_target.mem_nhds (X.src_mem_sheetAt σ))).tendsto
  rwa [(X.sheetAt σ).isScDiffeoOn_src.left_inv σ (X.mem_sheetAt σ)] at h2

theorem eventually_src_srcInv (σ : Mor) : ∀ᶠ y in 𝓝 (X.src σ), X.src ((X.sheetAt σ).srcInv y) = y := by
  filter_upwards [(X.sheetAt σ).isScDiffeoOn_src.isOpen_target.mem_nhds (X.src_mem_sheetAt σ)] with y hy
  exact (X.sheetAt σ).isScDiffeoOn_src.right_inv y hy

/-- Near a unit the morphisms of its sheet are units. -/
theorem eventually_tgt_unit (x : Obj) : ∀ᶠ y in 𝓝 x, X.tgt ((X.sheetAt (X.unit x)).srcInv y) = y := by
  have h1 : ∀ᶠ y in 𝓝 x, X.unit y ∈ (X.sheetAt (X.unit x)).carrier := X.continuous_unit.continuousAt.eventually ((X.sheetAt (X.unit x)).isScDiffeoOn_src.isOpen_source.mem_nhds (X.mem_sheetAt _))
  filter_upwards [h1] with y hy
  have h2 := (X.sheetAt (X.unit x)).isScDiffeoOn_src.left_inv _ hy
  rw [X.src_unit] at h2
  rw [h2, X.tgt_unit]

/-- **`Tσ` for a unit `σ`** is the change of the charts. -/
theorem crossT_unit (v : ↥p.T) : (crossT E (X.unit x) hx hx' hs hs p p' v : p'.c.φ.model.E 0) = p.transferT p' v := by
  refine crossT_eq_scDeriv E (X.unit x) hx hx' hs hs p p' (p.baseRet p').relOpen (p.isSc1_transition p') ?_ v
  filter_upwards [eventually_tgt_unit (X := X) x, p.c.φ.isOpen_source.eventually_mem p.mem_source, p'.c.φ.isOpen_source.eventually_mem p'.mem_source] with y h1 h2 h3
  have h4 : p.c.φ y ∈ (p.baseRet p').retract := by rw [p.baseRet_retract p']; exact p.c.φ.mem_overlap p'.c.φ h2 h3
  refine ⟨(p.baseRet p').retract_subset h4, ?_⟩
  rw [h1]
  change _ = p.c.φ.transition p'.c.φ (p.baseRet p' (p.c.φ y))
  rw [(p.baseRet p').apply_eq_self_of_mem_retract h4, p.c.φ.transition_apply p'.c.φ h2]

/-- Each element of `K` is the fibre coordinate of a vector over `x`. -/
theorem _root_.Polyfold.ChartPoint.exists_vec {k : p.c.F 0} (hk : k ∈ p.K) : ∃ w : W, P w = x ∧ (p.c w).2 = k := by
  have hK := p.mem_K_of_mem hk
  rw [← p.c.image_source] at hK
  obtain ⟨w, hw, e⟩ := hK
  refine ⟨w, ?_, congrArg Prod.snd e⟩
  have h1 : P w ∈ p.c.φ.source := by rw [p.c.source_eq] at hw; exact hw
  have h2 : p.c.φ (P w) = p.c.φ x := (p.c.covers w hw).symm.trans ((congrArg Prod.fst e).trans p.toBase_z)
  exact p.c.φ.toPartialEquiv.injOn h1 p.mem_source h2

/-- **`μ(σ, ·)` for a unit `σ`** is the change of the charts. -/
theorem crossK_unit (k : ↥p.K) : (crossK E (X.unit x) hx hx' hs hs p p' k : p'.c.F 0) = p.transferK p' k := by
  obtain ⟨w, hw, e⟩ := p.exists_vec k.2
  have h : P w = X.src (X.unit x) := hw.trans hx.symm
  have h1 := crossK_snd E (X.unit x) hx hx' hs hs p p' h k e.symm
  have h2 : E.μ ⟨(X.unit x, w), h⟩ = w := (E.μ_congr (q := ⟨(X.unit x, w), h⟩) (q' := X.unitPair w) (Prod.ext (congrArg X.unit hw.symm) rfl)).trans (E.μ_unit w)
  have h3 : p.fiberMap p' (p.c w).2 = (p'.c w).2 := (fiberMap_snd p p' hw).2
  rw [h1, h2, ← h3, e]; rfl

/-- If the fibre coordinates of the vectors over `x` in two charts are related by a map `L`, then so are the changes from a third chart. -/
theorem transferK_of_vec (p₁ q p₂ : ChartPoint B x) (L : p₂.c.F 0 → q.c.F 0) (h : ∀ w, P w = x → (q.c w).2 = L (p₂.c w).2) (k : ↥p₁.K) : (p₁.transferK q k : q.c.F 0) = L (p₁.transferK p₂ k) := by
  obtain ⟨w, hw, e⟩ := p₁.exists_vec k.2
  have h1 : (p₁.transferK q k : q.c.F 0) = (q.c w).2 := (congrArg (p₁.fiberMap q) e).symm.trans (fiberMap_snd p₁ q hw).2
  have h2 : (p₁.transferK p₂ k : p₂.c.F 0) = (p₂.c w).2 := (congrArg (p₁.fiberMap p₂) e).symm.trans (fiberMap_snd p₁ p₂ hw).2
  rw [h1, h2, h w hw]

end Unit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype

/-! ## 2. The fibres -/

namespace ChartData

variable {X X' : ChartData δ} {hX : X.IsFull} {hX' : X'.IsFull}

/-- Two transitions between the same points agree if and only if the isomorphisms agree. -/
private theorem transOf_inj_pt {p : X.Space} {p' : X'.Space} {f g : Building.Iso (glued p.down.1 p.down.2) (glued p'.down.1 p'.down.2)} (h : transOf hX hX' p p' f = transOf hX hX' p p' g) : f = g := eq_of_heq (congr_arg_heq trIso h)

/-- **The action on the fibres**, for the centre of `X` and the point `p₀'` of `X'`. -/
theorem act_point (D : X.CRData) (D' : X'.CRData) {p : X.Space} {p' : X'.Space} {f : Building.Iso (glued p.down.1 p.down.2) (glued p'.down.1 p'.down.2)} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')}
    (h : transOf hX hX' p p' f = transOf hX hX' ⟨⟨X.center, X.center_mem⟩⟩ ⟨⟨p₀', hp'⟩⟩ Φ₀) {ξ : X.Fm 0} (hξ : ξ ∈ X.Fm.levelSub (D.model.fib p.down) 0) {ξ' : X'.Fm 0} (hξ' : ξ' ∈ X'.Fm.levelSub (D'.model.fib p'.down) 0)
    (e : D'.fibreEquiv₀ p'.down (m := 0) (Nat.zero_le 1) ⟨ξ', hξ'⟩ = f.act 0 (D.fibreEquiv₀ p.down (m := 0) (Nat.zero_le 1) ⟨ξ, hξ⟩)) :
    ∃ (h1 : ξ ∈ X.Fm.levelSub (D.model.fib ⟨X.center, X.center_mem⟩) 0) (h2 : ξ' ∈ X'.Fm.levelSub (D'.model.fib ⟨p₀', hp'⟩) 0),
      D'.fibreEquiv₀ ⟨p₀', hp'⟩ (m := 0) (Nat.zero_le 1) ⟨ξ', h2⟩ = Φ₀.act 0 (D.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) ⟨ξ, h1⟩) := by
  obtain rfl : p = ⟨⟨X.center, X.center_mem⟩⟩ := congrArg trSrc h
  obtain rfl : p' = ⟨⟨p₀', hp'⟩⟩ := congrArg trTgt h
  obtain rfl := transOf_inj_pt h
  exact ⟨hξ, hξ', e⟩

/-- **The decorations**, for the centre of `X` and the point `p₀'` of `X'`. -/
theorem deco_point [CompactSpace Q] {bp : orbits H → Q} {p : X.Space} {p' : X'.Space} {f : Building.Iso (glued p.down.1 p.down.2) (glued p'.down.1 p'.down.2)} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')}
    (h : transOf hX hX' p p' f = transOf hX hX' ⟨⟨X.center, X.center_mem⟩⟩ ⟨⟨p₀', hp'⟩⟩ Φ₀) {d : NumDeco bp (bld X.hB)} {d' : NumDeco bp (bld X'.hB)}
    (e : transport bp p'.down.2 d'.cls = DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt f (transport bp p.down.2 d.cls)) : transport bp hp' d'.cls = DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt Φ₀ (transport bp X.center_mem d.cls) := by
  obtain rfl : p = ⟨⟨X.center, X.center_mem⟩⟩ := congrArg trSrc h
  obtain rfl : p' = ⟨⟨p₀', hp'⟩⟩ := congrArg trTgt h
  obtain rfl := transOf_inj_pt h
  exact e

variable [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)] [IsEmpty (Fin X'.B.top)] [IsEmpty (FloorNode X'.B)] [IsEmpty (IfacePair X'.B)]
  {𝒜 : Ambient J (emC X.L)} {𝒜' : Ambient J (emC X'.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {ray' : X'.Srf.S → E2}
  {l' : List (endSystem δ X'.hB).Γ} (d : PtChoice hp' 𝒜' 𝔉 ray' l') {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')}

variable [CompactSpace Q] in
/-- **The values of the forms** in the coordinates of the embeddings, if the form of `k'` at `p₀'` is `Φ₀ · (the form of k)`. -/
theorem formRel_point {C : SecCoord X 𝒜 h} (Fc : FibreChange C) (D : X.CRData) (D' : X'.CRData) (k : X.Fm.levelSub (D.model.fib ⟨X.center, X.center_mem⟩) 0) (k' : X'.Fm.levelSub (D'.model.fib ⟨p₀', hp'⟩) 0)
    (hk : D'.fibreEquiv₀ ⟨p₀', hp'⟩ (m := 0) (Nat.zero_le 1) k' = Φ₀.act 0 (D.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) k)) {ζ' : ((mapBundle 𝒜' d.h).sp 2 le_rfl) 0}
    (hζ : ∀ y ∉ (endSystem δ X'.hB).pts, ∀ v : E2, (mapBundle 𝒜' d.h).ev le_rfl 0 y ζ' v = (((D'.fibreEquiv₀ ⟨p₀', hp'⟩ (m := 0) (Nat.zero_le 1) k').1 (ChartData.pr p₀' y) (MultiDisks.D X'.𝓕.𝔅.𝒟 (gluePar p₀'.1) (X'.𝓕.agrees_parO p₀') y v)).1,
      tanMap E (emC X'.L) (uAt hp' y) ((D'.fibreEquiv₀ ⟨p₀', hp'⟩ (m := 0) (Nat.zero_le 1) k').1 (ChartData.pr p₀' y) (MultiDisks.D X'.𝓕.𝔅.𝒟 (gluePar p₀'.1) (X'.𝓕.agrees_parO p₀') y v)).2)) :
    FormRel 𝒜 𝒜' (isoPt X'.nodalPts_eq_empty Φ₀) h d.h (le_refl 2) 0 (Fc.A X.center k.1) ζ' := by
  intro y hy v
  have hu : X.B.u y = uAt hp' ((isoPt X'.nodalPts_eq_empty Φ₀).φ y) := u_isoPt' y hy
  have h1 := Building.Iso.act_apply_φ (d := δ) (m := 0) Φ₀ (D.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) k) (ChartData.pr X.center y) (prD X.center y v)
  have h2 := hζ ((isoPt X'.nodalPts_eq_empty Φ₀).φ y) (fun h3 => hy (((compatOn_isoPt X.nodalPts_eq_empty X'.nodalPts_eq_empty Φ₀).pts y).2 h3)) ((isoPt X'.nodalPts_eq_empty Φ₀).D y v)
  rw [hk, D_isoPt, D_toPt, pr_isoPt, toPt_apply] at h2
  refine h2.trans ((congrArg (fun w : ℝ × E => ((w.1, tanMap E (emC X'.L) (uAt hp' ((isoPt X'.nodalPts_eq_empty Φ₀).φ y)) w.2) : ℝ × (Fin X'.N → ℝ))) h1).trans ?_)
  have h3 := value_centre Fc D k hy v
  refine Eq.trans ?_ (congrArg (tanG (isoPt X'.nodalPts_eq_empty Φ₀) 𝒜 𝒜' (uAt hp') y) h3.symm)
  let om : ℝ × E := (D.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) k).1 (ChartData.pr X.center y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center) y v)
  have h4 := tanG_apply' (e := isoPt X'.nodalPts_eq_empty Φ₀) (u' := uAt hp') 𝒜 𝒜' y om.1 om.2
  exact h4.symm.trans (congrArg (fun q : Q => tanG (isoPt X'.nodalPts_eq_empty Φ₀) 𝒜 𝒜' (uAt hp') y (om.1, tanMap E (emC X.L) q om.2)) hu.symm)

/-- The form which corresponds to `ζ` is unique. -/
theorem formRel_unique_point {ζ : (mapBundle 𝒜 h).sp 2 (le_refl 2) 0} {ζ₁ ζ₂ : (mapBundle 𝒜' d.h).sp 2 (le_refl 2) 0} (h1 : FormRel 𝒜 𝒜' (isoPt X'.nodalPts_eq_empty Φ₀) h d.h (le_refl 2) 0 ζ ζ₁) (h2 : FormRel 𝒜 𝒜' (isoPt X'.nodalPts_eq_empty Φ₀) h d.h (le_refl 2) 0 ζ ζ₂) :
    ζ₁ = ζ₂ := (mapBundle 𝒜' d.h).ev_inj fun y' => by
  by_cases hy' : y' ∈ (endSystem δ X'.hB).pts
  · exact (((mapBundle 𝒜' d.h).ev_mem_forms ζ₁).1.zero y' hy').trans (((mapBundle 𝒜' d.h).ev_mem_forms ζ₂).1.zero y' hy').symm
  · refine ContinuousLinearMap.ext fun v' => ?_
    obtain ⟨y, rfl⟩ := (isoPt X'.nodalPts_eq_empty Φ₀).φ.surjective y'
    obtain ⟨v, rfl⟩ := (LinearMap.injective_iff_surjective (f := ((isoPt X'.nodalPts_eq_empty Φ₀).D y : E2 →ₗ[ℝ] E2))).1 ((isoPt X'.nodalPts_eq_empty Φ₀).D_injective y) v'
    have hy : y ∉ (endSystem δ X.hB).pts := fun h3 => hy' (((compatOn_isoPt X.nodalPts_eq_empty X'.nodalPts_eq_empty Φ₀).pts y).1 h3)
    exact (h1 y hy v).trans (h2 y hy v).symm

end ChartData

/-! ## 3. The charts at `x` and at `y` -/

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

namespace ChartTriv

/-- The elements of the fibre `K` of a chart point are in the fibre of the model. -/
theorem mem_fib_pt {y₀ y : a.S.A.Obj} (U : ChartTriv a y₀) (hy : y ∈ U.V) (hys : y ∈ a.S.A.X.PObj.smoothSet) (k : ↥(U.centrePt hy hys).K) : (show U.i.X.Fm 0 from (k.1 : (U.centrePt hy hys).c.F 0)) ∈ U.i.X.Fm.levelSub (U.i.D.model.fib (U.ψ y).down) 0 := by
  have h1 : (show U.i.X.Fm 0 from (k.1 : (U.centrePt hy hys).c.F 0)) ∈ U.i.D.model.fib (U.ψ y).down := by
    rw [RetractBundle.mem_fib]
    obtain ⟨η, hη⟩ := k.2
    have h2 := StrongRetr.ρ_ρ (U.centrePt hy hys).c.isRetraction (U.centrePt hy hys).mem_O η
    have hz : (U.centrePt hy hys).c.φ.model.E.toBase 1 (U.centrePt hy hys).z = (U.pt y).1 := (U.centrePt hy hys).toBase_z
    have h3 : ∀ {z z' : U.i.X.Sp 0} {ξ ξ' : U.i.X.Fm 0}, z = z' → ξ = ξ' → (U.i.D.model.R (z, ξ)).2 = ξ → (U.i.D.model.R (z', ξ')).2 = ξ' := by rintro _ _ _ _ rfl rfl h; exact h
    exact h3 hz hη h2
  exact (SetLike.ext_iff.1 (ScBanach.levelSub_zero (E := U.i.X.Fm) _) _).2 h1

/-- `eventually_change` for an object of the domain of the second chart. -/
theorem eventually_change' {σ : a.S.A.Mor} {y₀ : a.S.A.Obj} {T : ChartTriv a (a.S.A.X.src σ)} {T' : ChartTriv a y₀} (hy' : a.S.A.X.tgt σ ∈ T'.V) {p₀' : T'.i.X.Sp 0} {hp' : p₀' ∈ T'.i.X.O}
    {Φ₀ : Building.Iso (T.i.X.glued T.i.X.center T.i.X.center_mem) (T'.i.X.glued p₀' hp')} (C : Perturbation.Change T.i.X T'.i.X hp' Φ₀)
    (h : transOf T.i.full T'.i.full (T.ψ (a.S.A.X.src σ)) (T'.ψ (a.S.A.X.tgt σ)) (morIso σ rfl rfl T.mem hy') = transOf T.i.full T'.i.full ⟨⟨T.i.X.center, T.i.X.center_mem⟩⟩ ⟨⟨p₀', hp'⟩⟩ Φ₀) :
    ∀ᶠ φ in 𝓝 σ, (T'.pt (a.S.A.X.tgt φ)).1 = C.f (T.pt (a.S.A.X.src φ)).1 := by
  obtain ⟨S, Φ, hS, hxS, hs, hΦ, hev⟩ := exists_morGerm T T' T.mem hy'
  obtain ⟨S₁, Φ₁, hS₁, hxS₁, h0, hs₁, hΦ₁, hf⟩ := C.exists_smoothGerm T.i.full T'.i.full
  have e0 : T.ψ (a.S.A.X.src σ) = ⟨⟨T.i.X.center, T.i.X.center_mem⟩⟩ := congrArg trSrc h
  have e1 : Φ (T.ψ (a.S.A.X.src σ)) = Φ₁ (T.ψ (a.S.A.X.src σ)) := by
    rw [hev.self_of_nhds T.mem hy', h, e0, h0]
  rw [← e0] at hxS₁
  have h2 := (hΦ.eventually_eq hΦ₁ hS hS₁ hs hs₁ hxS hxS₁ e1).and (hS₁.eventually_mem hxS₁)
  have hc : ContinuousAt (fun φ => T.ψ (a.S.A.X.src φ)) σ :=
    (T.iso.base.isScSmoothOn.continuousOn.continuousAt (T.iso.base.isOpen_source.mem_nhds T.mem)).comp (f := a.S.A.X.src) a.S.A.X.continuous_src.continuousAt
  filter_upwards [hc.eventually h2, hev, a.S.A.X.continuous_src.continuousAt.eventually (T.iso.base.isOpen_source.eventually_mem T.mem), a.S.A.X.continuous_tgt.continuousAt.eventually (T'.iso.base.isOpen_source.eventually_mem hy')] with φ b1 b2 b3 b4
  have b5 := hf _ b1.2
  rw [← b1.1, b2 b3 b4] at b5
  exact b5

/-- `crossT_eq_change` for a morphism between given objects. -/
theorem crossT_eq_change' {σ : a.S.A.Mor} {y y' y₀ : a.S.A.Obj} (h1 : a.S.A.X.src σ = y) (h2 : a.S.A.X.tgt σ = y') {T : ChartTriv a y} {T' : ChartTriv a y₀} (hy' : y' ∈ T'.V) (hs : y ∈ a.S.A.X.PObj.smoothSet) (hs' : y' ∈ a.S.A.X.PObj.smoothSet)
    {p₀' : T'.i.X.Sp 0} {hp' : p₀' ∈ T'.i.X.O} {Φ₀ : Building.Iso (T.i.X.glued T.i.X.center T.i.X.center_mem) (T'.i.X.glued p₀' hp')} (C : Perturbation.Change T.i.X T'.i.X hp' Φ₀)
    (h : transOf T.i.full T'.i.full (T.ψ y) (T'.ψ y') (morIso σ h1 h2 T.mem hy') = transOf T.i.full T'.i.full ⟨⟨T.i.X.center, T.i.X.center_mem⟩⟩ ⟨⟨p₀', hp'⟩⟩ Φ₀) (v : ↥(T.centrePt T.mem hs).T) :
    (show T'.i.X.Sp 0 from (crossT a.S.A.E σ h1 h2 hs hs' (T.centrePt T.mem hs) (T'.centrePt hy' hs') v : (T'.centrePt hy' hs').c.φ.model.E 0)) =
      scDeriv (E := T.i.X.Sp) (F := T'.i.X.Sp) (C.O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) C.f (T.centrePt T.mem hs).z (show T.i.X.Sp 0 from (v : (T.centrePt T.mem hs).c.φ.model.E 0)) := by
  subst h1 h2
  have h1 : a.S.A.X.src σ = a.S.A.X.src σ := rfl
  have h2 : a.S.A.X.tgt σ = a.S.A.X.tgt σ := rfl
  have e0 : T.ψ (a.S.A.X.src σ) = ⟨⟨T.i.X.center, T.i.X.center_mem⟩⟩ := congrArg trSrc h
  have hc : (T.pt (a.S.A.X.src σ)).1 = T.i.X.center := congrArg (fun p => p.down.1) e0
  have hU : IsRelOpenInQuadrant T.i.X.Sp T.i.X.quad (C.O ∩ T.i.X.quad) := by
    refine ⟨T.i.X.retr.relOpen.isPartialQuadrant, C.O, C.tr.isOpen, rfl⟩
  let P := T.centrePt T.mem hs
  let P' := T'.centrePt hy' hs'
  have hsm : IsSc1 (E := P.c.φ.model.E) (F := P'.c.φ.model.E) (C.O ∩ T.i.X.quad) C.f := C.tr.smooth.isSc1
  have hU' : IsRelOpenInQuadrant P.c.φ.model.E P.c.φ.model.C (C.O ∩ T.i.X.quad) := hU
  have key := crossT_eq_scDeriv a.S.A.E σ rfl rfl hs hs' P P' (U₀ := C.O ∩ T.i.X.quad) hU' (g := C.f) hsm
  have k1 : ∀ᶠ y in 𝓝 (a.S.A.X.src σ), P.c.φ y ∈ C.O ∩ T.i.X.quad ∧ P'.c.φ (a.S.A.X.tgt ((a.S.A.X.sheetAt σ).srcInv y)) = C.f (P.c.φ y) := by
    have h1 := tendsto_srcInv (X := a.S.A.X) σ
    have hψ : ContinuousAt (fun y => (T.pt y).1) (a.S.A.X.src σ) :=
      T.i.X.isInducing_val.continuous.continuousAt.comp (T.iso.base.isScSmoothOn.continuousOn.continuousAt (T.iso.base.isOpen_source.mem_nhds T.mem))
    have hm : (T.pt (a.S.A.X.src σ)).1 ∈ C.O := (congrArg (· ∈ C.O) hc).mpr C.tr.mem
    have h3 : ∀ᶠ y in 𝓝 (a.S.A.X.src σ), (T.pt y).1 ∈ C.O := hψ.eventually (C.tr.isOpen.eventually_mem hm)
    have h4 : ∀ᶠ φ in 𝓝 σ, (T'.pt (a.S.A.X.tgt φ)).1 = C.f (T.pt (a.S.A.X.src φ)).1 := eventually_change' hy' C h
    filter_upwards [h1.eventually h4, h3, eventually_src_srcInv (X := a.S.A.X) σ] with y b1 b2 b3
    have b4 : (T.pt y).1 ∈ C.O ∩ T.i.X.quad := ⟨b2, r_nonneg (T.pt y).2⟩
    refine ⟨b4, ?_⟩
    exact b1.trans (congrArg (fun y => C.f (T.pt y).1) b3)
  have k2 := key k1 v
  have k3 : (crossT a.S.A.E σ h1 h2 hs hs' (T.centrePt T.mem hs) (T'.centrePt hy' hs') v : (T'.centrePt hy' hs').c.φ.model.E 0) = scDeriv (E := P.c.φ.model.E) (F := P'.c.φ.model.E) (C.O ∩ T.i.X.quad) C.f P.z v := k2
  have k4 : (show T'.i.X.Sp 0 from (crossT a.S.A.E σ h1 h2 hs hs' (T.centrePt T.mem hs) (T'.centrePt hy' hs') v : (T'.centrePt hy' hs').c.φ.model.E 0)) = scDeriv (E := P.c.φ.model.E) (F := P'.c.φ.model.E) (C.O ∩ T.i.X.quad) C.f P.z v := k3
  have k5 : (show T'.i.X.Sp 0 from (crossT a.S.A.E σ h1 h2 hs hs' (T.centrePt T.mem hs) (T'.centrePt hy' hs') v : (T'.centrePt hy' hs').c.φ.model.E 0)) = scDeriv (E := T.i.X.Sp) (F := T'.i.X.Sp) (C.O ∩ T.i.X.quad) C.f P.z v.1 := k4
  exact k5

/-- `crossK_eq_morIso` for a morphism between given objects. -/
theorem crossK_eq_morIso' {σ : a.S.A.Mor} {y y' y₀ : a.S.A.Obj} (h1 : a.S.A.X.src σ = y) (h2 : a.S.A.X.tgt σ = y') {T : ChartTriv a y} {T' : ChartTriv a y₀} (hy' : y' ∈ T'.V) (hs : y ∈ a.S.A.X.PObj.smoothSet) (hs' : y' ∈ a.S.A.X.PObj.smoothSet) (k : ↥(T.centrePt T.mem hs).K)
    (ξ : T.i.X.Fm 0) (hξ : ξ ∈ T.i.X.Fm.levelSub (T.i.D.model.fib (T.ψ y).down) 0) (hk : (k.1 : (T.centrePt T.mem hs).c.F 0) = ξ) (ξ' : T'.i.X.Fm 0) (hξ' : ξ' ∈ T'.i.X.Fm.levelSub (T'.i.D.model.fib (T'.ψ y').down) 0)
    (hk' : ((crossK a.S.A.E σ h1 h2 hs hs' (T.centrePt T.mem hs) (T'.centrePt hy' hs') k).1 : (T'.centrePt hy' hs').c.F 0) = ξ') :
    T'.i.D.fibreEquiv₀ (T'.ψ y').down (m := 0) (Nat.zero_le 1) ⟨ξ', hξ'⟩ = (morIso σ h1 h2 T.mem hy').act 0 (T.i.D.fibreEquiv₀ (T.ψ y).down (m := 0) (Nat.zero_le 1) ⟨ξ, hξ⟩) := by
  subst h1 h2
  have h0 := T.exists_snd_eq (y := a.S.A.X.src σ) T.mem ξ hξ
  obtain ⟨w, hw⟩ := h0
  have e1 : k.1 = ((T.centrePt T.mem hs).c w.1).2 := hk.trans hw.symm
  have e2 := crossK_snd a.S.A.E σ rfl rfl hs hs' (T.centrePt T.mem hs) (T'.centrePt hy' hs') w.2 k e1
  have e3 : (show T'.i.X.Fm 0 from (T'.chart (a.S.A.E.μ ⟨(σ, w.1), w.2⟩)).2) = ξ' := e2.symm.trans hk'
  have h5 := isMorIso_morIso (T := T) (T' := T') (φ := σ) (h1 := rfl) (h2 := rfl) (hy := T.mem) (hy' := hy') w.1 w.2 w.2 (a.S.A.E.P_μ _)
  have h6 := T'.form_eq_of_snd hy' ⟨_, a.S.A.E.P_μ _⟩ ξ' hξ' e3
  have h7 := T.form_eq_of_snd T.mem w ξ hξ hw
  refine h6.symm.trans ?_
  refine h5.symm.trans ?_
  congr 1

end ChartTriv

end SFT
