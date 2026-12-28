import SFT.Orientation.GermConstsExists

/-!
# Variations, constraints and levels near a floor germ, for the common choice

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

* **`IsFloorGerm.eventually_cyl_eq_empty_cen`**: the buildings at the objects near the face have no trivial cylinders.
* `GermFloors.eventually_varInput`: `CentreSetup.eventually_varInput` over the choices `GermChart`, `GermFace`, `GermFloors`, for any coordinates of the sections on the floors with constants at the interface. **`GermConsts.eventually_varInput`**: the same for the data `GermConsts`; all hypotheses about the building are fields of these data.
* **`GermChart.exists_commonChoice`**, **`IsFloorGerm.exists_commonChoice`**: the four structures exist together over a floor germ with smooth floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option genInjectivity false
set_option genSizeOf false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop kerLoops)
open SmallDiskStructure BuildingFamily Perturbation CentreSetup BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation SFT.Orientation.NeckSurf Building Polyfold.SBLocalization ChartTriv

attribute [local instance 2000] completeSpace_kerLoops
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts Perturbation.marksFintype

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : a.S.A.Obj} {T : ChartTriv a x}
  {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F}

set_option maxHeartbeats 3200000 in
/-- **No trivial cylinders at the objects near the face.** At a floor germ, for all small gluing parameters `w` with positive components, the building at every smooth object `y` of the chart whose point is `retr (cenP w)` has no trivial cylinders. -/
theorem IsFloorGerm.eventually_cyl_eq_empty_cen {R : CRRep δ} {x : R.S.A.X.PObj.Level 1} {T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝒥 : Type} {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Y : Type} {G : Y → ScBanach}
    {𝔤 : VarGerm R.S.A x xb G} {bv bu : 𝒥} (hg : IsFloorGerm hv hu M T' Tb 𝔤 bv bu) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (hc : (T.pt (R.S.A.X.PObj.levelVal 1 x)).1 = T.i.X.center) (hA : T.i.X.AreaNear) :
    ∀ᶠ w in 𝓝 (0 : GlPar T.i.X), w.Pos → ∀ {y : R.S.A.Obj} {hy : y ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hy) (_ : y ∈ T.V) (_ : (T.pt y).1 = T.i.X.retr.toFun (cenP T.i.X w)), S.T.i.X.floorLev.cyl = ∅ := by
  filter_upwards [eventually_retr_cen (X := T.i.X) (hg.eventually_cyl_eq_empty T hc hA)] with w hw hpos
  intro y hy S hyT hyw
  have h1 := hw fun m => (hpos.1 m).le
  rw [← hyw] at h1
  obtain ⟨f⟩ := S.nonempty_iso_pt T hyT
  exact h1.2.1 (fun l => by rw [h1.2.2.2.1]; exact (hpos.1 l).ne') f

set_option maxHeartbeats 20000000 in
/-- **The input for variations, constraints and levels near the building**, over the common choices `GermFace` and `GermFloors`, for coordinates `Tn i` of the sections on the floors with constants in a space `K`. For all small gluing parameters `w` with positive components, at every smooth object `y` whose point in the chart is `retr (cenP w)`, the elements of the two floors are glued to the elements at `y`. -/
theorem GermFloors.eventually_varInput {𝔣 : GermFace 𝔠 hx hF} (𝔩 : GermFloors 𝔣) [IsEmpty (FloorNode T.i.X.B)] [∀ i, Unique {k // T.i.X.isUpper k = i}] {pF : ∀ i, (T.i.X.floorPart.sys i).Γ → Prop} [∀ i, DecidablePred (pF i)]
    {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] (hpF : ∀ i (y : (T.i.X.floorPart.sys i).Γ), pF i y ↔ T.i.X.floorPart.val i y.1 ∉ T.i.X.B.neg ∪ T.i.X.B.pos)
    {Tn : ∀ i, (PartSec 𝔣.𝒜 𝔠.map i × ({y // pF i y} → ℝ × ℝ)) ≃L[ℝ] (PartSec 𝔣.𝒜 𝔠.map i × K)} (hT0 : ∀ i v, (Tn i).symm (v, 0) = (v, 0)) {Rn : ∀ i, FredholmOp (PartSec 𝔣.𝒜 𝔠.map i × K) (PartForm 𝔣.𝒜 𝔠.map i)}
    {B₂ : (𝔩.𝒲.partV T.i.X.floorPart true × ({y // ¬pF true y} → ℝ × ℝ)) →L[ℝ] PartForm 𝔣.𝒜 𝔠.map true} {B₁ : (𝔩.𝒲.partV T.i.X.floorPart false × ({y // ¬pF false y} → ℝ × ℝ)) →L[ℝ] PartForm 𝔣.𝒜 𝔠.map false}
    {s₂ : ShiftSplit ((partCut Tn true (𝔩.b true)).op B₂ (Rn true)) ℝ (PartKer 𝔩.D₀ 𝔩.𝒲 true (𝔩.b true))} {s₁ : ShiftSplit ((partCut Tn false (𝔩.b false)).op B₁ (Rn false)) ℝ (PartKer 𝔩.D₀ 𝔩.𝒲 false (𝔩.b false))}
    (hs₂ : ∀ x, s₂.toE x = (((partSplit 𝔠.ends 𝔩.pt 𝔩.div true (𝔩.b true)).toE x).1 default, ((partSplit 𝔠.ends 𝔩.pt 𝔩.div true (𝔩.b true)).toE x).2)) (hs₁ : ∀ x, s₁.toE x = (((partSplit 𝔠.ends 𝔩.pt 𝔩.div false (𝔩.b false)).toE x).1 default, ((partSplit 𝔠.ends 𝔩.pt 𝔩.div false (𝔩.b false)).toE x).2))
    (ζK : K ≃L[ℝ] (IfacePair T.i.X.B → ℝ × ℝ))
    (hζ₂ : ∀ v z (y : {y // pF true y}), T.i.X.floorPart.val true y.1.1 = z.1.2 → ζK v.2 z = ((((Tn true).symm v).2 y).1, (((Tn true).symm v).2 y).2 * (T.i.X.floorPart.choice 𝔩.D₀ true y.1).A))
    (hζ₁ : ∀ v z (y : {y // pF false y}), T.i.X.floorPart.val false y.1.1 = z.1.1 → ζK v.2 z = ((((Tn false).symm v).2 y).1, (((Tn false).symm v).2 y).2 * (T.i.X.floorPart.choice 𝔩.D₀ false y.1).A)) :
    ∀ᶠ w in 𝓝 (0 : GlPar T.i.X), w.Pos → ∀ {y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy) (hyT : y ∈ T.V) (_ : (T.pt y).1 = T.i.X.retr.toFun (cenP T.i.X w)) (hyN : (T.pt y).1 ∈ 𝔣.Fch.N)
      {A : (KSrc T.i.X 𝔣.𝒜 𝔠.map) 0 →L[ℝ] ((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0} (d : FillData A) (hp : d.p = (ChartTriv.faceData 𝔣.Fch 𝔣.hV hyT hy hyN).param.dr)
      {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y).1 (T.pt y).2)} (C : Perturbation.Change S.T.i.X T.i.X (T.pt y).2 Φ₀) (_ : S.IsIdOf hyT Φ₀) (hc : S.T.i.X.floorLev.cyl = ∅) [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (T.i.X.glPieces (T.pt y).1)).S]
      {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0).pt) V)
      {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
      (c : ConstraintCut ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 V) X₁) (c' : ConstraintCut (conFree (V' := NeckVars T.i.X.𝓕 (T.pt y).1) S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0) (S.glFree C T.i.X.cylF T.i.X.cylF_subset)) X₂)
      (hW : (endSystem δ S.T.i.X.hB).pts ⊆ S.T.i.X.B.special ∪ range (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0).pt) (p : (endSystem δ S.T.i.X.hB).Γ → Prop) [DecidablePred p] (hp0 : ∀ x, ¬p x),
      S.VarInput (C := C) (hc := hc) (j := 0) (hW := hW) (p := p) 𝒱 c c' (faceTan 𝔣.Fch 𝔣.hV hyT hyN d hp) hpF 𝔩.div s₂ s₁ 𝔩.pt 𝔩.D₀ (fun z => slope_ne_zero_of_orbit 𝔠.ends 𝔩.D₀ ⟨z.1, PEnd.pt_mem (.inr (.inr z))⟩) hp0 (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) ζK
        (floorS 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔩.sq) d.totA :=
  CentreSetup.eventually_varInput 𝔣.Fch 𝔣.hV 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔩.sq 𝔩.par hpF hT0 hs₂ hs₁ ζK hζ₂ hζ₁ 𝔠.level 𝔠.split 𝔠.sep 𝔩.cls

namespace GermConsts

variable {𝔣 : GermFace 𝔠 hx hF} {𝔩 : GermFloors 𝔣} {𝔫 : GermNeck 𝔠 𝔣.𝒜} [IsEmpty (FloorNode T.i.X.B)] [∀ i, Unique {k // T.i.X.isUpper k = i}] {l : ∀ i, List (T.i.X.floorPart.sys i).Γ} {hl : ∀ i, (l i).Nodup} {hl' : ∀ i y, y ∈ l i}

set_option maxHeartbeats 20000000 in
/-- **The input for variations, constraints and levels near the building**, with the common choices at the floor germ. For all small gluing parameters `w` with positive components, at every smooth object `y` whose point in the chart is `retr (cenP w)`, the elements of the two floors are glued to the elements at `y`. All data at the building are fields of the structures; the only hypotheses are about the data at `y`. -/
theorem eventually_varInput (𝔨 : GermConsts 𝔩 𝔫 hl hl') :
    ∀ᶠ w in 𝓝 (0 : GlPar T.i.X), w.Pos → ∀ {y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy) (hyT : y ∈ T.V) (_ : (T.pt y).1 = T.i.X.retr.toFun (cenP T.i.X w)) (hyN : (T.pt y).1 ∈ 𝔣.Fch.N)
      {A : (KSrc T.i.X 𝔣.𝒜 𝔠.map) 0 →L[ℝ] ((mapBundle 𝔣.𝒜 𝔠.map).sp 2 le_rfl) 0} (d : FillData A) (hp : d.p = (ChartTriv.faceData 𝔣.Fch 𝔣.hV hyT hy hyN).param.dr)
      {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y).1 (T.pt y).2)} (C : Perturbation.Change S.T.i.X T.i.X (T.pt y).2 Φ₀) (_ : S.IsIdOf hyT Φ₀) (hc : S.T.i.X.floorLev.cyl = ∅) [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (T.i.X.glPieces (T.pt y).1)).S]
      {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0).pt) V)
      {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
      (c : ConstraintCut ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 V) X₁) (c' : ConstraintCut (conFree (V' := NeckVars T.i.X.𝓕 (T.pt y).1) S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0) (S.glFree C T.i.X.cylF T.i.X.cylF_subset)) X₂)
      (hW : (endSystem δ S.T.i.X.hB).pts ⊆ S.T.i.X.B.special ∪ range (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF 0).pt) (p : (endSystem δ S.T.i.X.hB).Γ → Prop) [DecidablePred p] (hp0 : ∀ x, ¬p x),
      S.VarInput (C := C) (hc := hc) (j := 0) (hW := hW) (p := p) 𝒱 c c' (faceTan 𝔣.Fch 𝔣.hV hyT hyN d hp) (pF := T.i.X.floorIface) (fun _ _ => Iff.rfl) 𝔩.div (𝔨.s true) (𝔨.s false) 𝔩.pt 𝔩.D₀ (fun z => slope_ne_zero_of_orbit 𝔠.ends 𝔩.D₀ ⟨z.1, PEnd.pt_mem (.inr (.inr z))⟩) hp0 (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) (.refl ℝ _) 𝔨.ζ
        (floorS 𝔠.ends 𝔩.pt 𝔩.div 𝔩.c₀ (𝔩.b true) (𝔩.b false) 𝔩.vanish 𝔠.top 𝔩.sq) d.totA :=
  𝔩.eventually_varInput (pF := T.i.X.floorIface) (fun _ _ => Iff.rfl) 𝔨.S_zero (Rn := fun i => rowOp (𝔨.c i) (floorSec 𝔣.𝒜 (T.i.X.floorPart.restr_map 𝔠.map i) (T.i.X.floorPart.orbits 𝔠.orb i).hasOrbitEnds (le_refl 2) 0)) (s₂ := 𝔨.s true) (s₁ := 𝔨.s false) (𝔨.s_eq true) (𝔨.s_eq false) 𝔨.ζ 𝔨.ζ_upp 𝔨.ζ_low

end GermConsts

/-! ## The common choice -/

set_option maxHeartbeats 3200000 in
/-- **One choice of all data over a chart `𝔠`**, for the section `∂̄_J`. -/
theorem GermChart.exists_commonChoice (𝔠 : GermChart T 𝔉 hv hu M d d') (hn : 2 ≤ n) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hx : x ∈ a.S.A.X.PObj.smoothSet) :
    ∃ (𝔣 : GermFace 𝔠 hx hF) (𝔩 : GermFloors 𝔣) (𝔫 : GermNeck 𝔠 𝔣.𝒜), ∀ [IsEmpty (FloorNode T.i.X.B)] [∀ i, Unique {k // T.i.X.isUpper k = i}] {l : ∀ i, List (T.i.X.floorPart.sys i).Γ} (hl : ∀ i, (l i).Nodup) (hl' : ∀ i y, y ∈ l i), Nonempty (GermConsts 𝔩 𝔫 hl hl') := by
  obtain ⟨𝔣⟩ := 𝔠.nonempty_germFace hn ha hF hx
  obtain ⟨𝔩⟩ := 𝔣.nonempty_germFloors
  obtain ⟨𝔫⟩ := 𝔠.nonempty_germNeck 𝔣.𝒜
  exact ⟨𝔣, 𝔩, 𝔫, fun hl hl' => 𝔩.nonempty_germConsts 𝔫 hl hl'⟩

set_option maxHeartbeats 3200000 in
/-- **One choice of all data at a floor germ** with smooth floors, for the section `∂̄_J` with its Fredholm property. `F` are the parts of the building for the floors, and all data are over its chart `F.T`. -/
theorem IsFloorGerm.exists_commonChoice {R : CRRep δ} {x : R.S.A.X.PObj.Level 1} {T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝒥 : Type} {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Y : Type} {G : Y → ScBanach}
    {𝔤 : VarGerm R.S.A x xb G} {bv bu : 𝒥} (hg : IsFloorGerm hv hu M T' Tb 𝔤 bv bu) (nv : v.IsSmoothFloor) (nu : u.IsSmoothFloor) (hb : 𝔉.IsBased bp) (hd : Fits M d d') (hn : 2 ≤ n)
    (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hx : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) :
    ∃ (𝒥' : Type) (_ : Finite 𝒥') (F : FaceSetup R x 𝒥') (𝔠 : GermChart F.T 𝔉 hv hu M d d') (𝔣 : GermFace 𝔠 hx hF) (𝔩 : GermFloors 𝔣) (𝔫 : GermNeck 𝔠 𝔣.𝒜),
      ∀ [IsEmpty (FloorNode F.T.i.X.B)] [∀ i, Unique {k // F.T.i.X.isUpper k = i}] {l : ∀ i, List (F.T.i.X.floorPart.sys i).Γ} (hl : ∀ i, (l i).Nodup) (hl' : ∀ i y, y ∈ l i), Nonempty (GermConsts 𝔩 𝔫 hl hl') := by
  obtain ⟨𝒥', hJ, F, -, ⟨𝔠⟩, -⟩ := hg.exists_setup_germChart nv nu hb hd hx
  exact ⟨𝒥', hJ, F, 𝔠, 𝔠.exists_commonChoice hn ha hF hx⟩

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["eventually_varInput", "eventually_cyl_eq_empty_cen", "exists_commonChoice"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
