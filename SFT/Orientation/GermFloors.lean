import SFT.Orientation.GermChart
import SFT.Orientation.FillFace
import SFT.Orientation.VariationsFaceParts
import SFT.Orientation.NeckCentreValue
import SFT.Orientation.GluedLineLimit
import SFT.Orientation.FloorExample

/-!
# The coordinates of the section and the two floors at a floor germ, with the choices which are made once

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Over a chart `GermChart` at a building with two floors there are two further groups of choices.

* `GermFace`: the coordinates of the maps by sections, the filled section and the chart at the face, in which the linearization at the centre reads the section of the bundle. **`GermChart.nonempty_germFace`**: they exist.
* `GermFloors`: the cut-off fields at the punctures, the variations of the domain which are divided between the floors, the coordinates of the constraints of the building and of each floor, and the change of the sections by which the two floors are glued to the building. **`GermFace.nonempty_germFloors`**: they exist.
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

open SFT.Fredholm (Ambient)
open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization ChartTriv

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : a.S.A.Obj} {T : ChartTriv a x}

namespace GermChart

/-- The data of the chart. -/
abbrev X (_ : GermChart T 𝔉 hv hu M d d') : ChartData δ := T.i.X

variable (𝔠 : GermChart T 𝔉 hv hu M d d')

instance : IsEmpty (FloorNode 𝔠.X.B) := 𝔠.noNode

include 𝔠 in
/-- The map of the building at the centre is a smooth cylindrical map. -/
theorem map : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u := BuildingData.IsBuilding.isSmoothCylMap 𝔠.level T.i.X.hB.finite_punct

include 𝔠 in
/-- The ends of the map at the centre. -/
theorem ends : HasOrbitEnds (endSystem δ T.i.X.hB) J T.i.X.B.a T.i.X.B.u := BuildingData.IsBuilding.hasOrbitEnds 𝔠.level _

end GermChart

/-! ## 1. The chart at the face -/

/-- **The coordinates by sections and the chart at the face**, over the chart `𝔠`. `C` are the coordinates of the maps by sections, `f` the filled section on `W`; `Fch` is the chart at the face. `L` is the linearization at the centre, and `d₀` reads the orientations of the section of the bundle at `x` in the kernel and the cokernel of `L`. On the domain `𝒰` the points are so small that the fields of the glued maps at the centre vanish (`low`), and at the smooth objects near the face the linearization is Fredholm with data `FillData` which belong to the chart (`fill`). -/
structure GermFace (𝔠 : GermChart T 𝔉 hv hu M d d') (hx : x ∈ a.S.A.X.PObj.smoothSet) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) where
  𝒜 : Ambient J (emC T.i.X.L)
  C : SecCoord T.i.X 𝒜 𝔠.map
  link : LinkNear C
  Fc : FibreChange C
  f : (KSrc T.i.X 𝒜 𝔠.map) 0 → ((mapBundle 𝒜 𝔠.map).sp 2 le_rfl) 0
  W : Set ((KSrc T.i.X 𝒜 𝔠.map) 0)
  s₂ : ℝ
  filled : IsFilledSection Fc T.i.D f W s₂
  𝒱₀ : Set (T.i.X.Sp 0)
  𝒰 : Set ((KSrc T.i.X 𝒜 𝔠.map) 0)
  Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰
  hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V'
  hxN : (T.pt x).1 ∈ Fch.N
  sub : 𝒰 ⊆ W
  necks : BuildingNecks C f (trU Fch.r)
  L : FredholmOp ((KSrc T.i.X 𝒜 𝔠.map) 0) (((mapBundle 𝒜 𝔠.map).sp 2 le_rfl) 0)
  L_eq : L.1 = dShift f Fch.r Fch.𝓜 0
  d₀ : FillData L.1
  hp₀ : d₀.p = (faceData Fch hV T.mem hx hxN).param.dr
  hq₀ : d₀.q = (faceData Fch hV T.mem hx hxN).param.dq
  reads : FaceReads Fch hV T.mem hx hxN hF L.2 d₀ hp₀ hq₀
  ρ₀ : ℝ
  ρ₁ : ℝ
  small : ∀ p ∈ 𝒰 ∩ kquad T.i.X 𝒜 𝔠.map, C.T.IsSmall T.i.X.hβ C.M ρ₀ ρ₁ (inclK (kfix C p)).1
  low : ∀ {v : (KSrc T.i.X 𝒜 𝔠.map) 1}, (KSrc T.i.X 𝒜 𝔠.map).toBase 1 v ∈ trU Fch.r → ∀ {w' : GlPar T.i.X}, cenP T.i.X w' ∈ T.i.X.retr.U → Fch.par ((KSrc T.i.X 𝒜 𝔠.map).toBase 1 v) = T.i.X.retr.toFun (cenP T.i.X w') →
    ∀ {y : T.i.X.Srf.S}, y ∉ (endSystem δ T.i.X.hB).pts → IsLow T.i.X (Fch.par ((KSrc T.i.X 𝒜 𝔠.map).toBase 1 v)) y → SecSp.tot C.D (secO (Fch.r (kcen T.i.X 𝒜 𝔠.map + (KSrc T.i.X 𝒜 𝔠.map).toBase 1 v))) y = 0
  fill : ∀ᶠ v in 𝓝[rayPts (trU Fch.r)] (0 : (KSrc T.i.X 𝒜 𝔠.map) 1), ∀ {y : a.S.A.Obj} (hy : y ∈ T.V) (hys : y ∈ a.S.A.X.PObj.smoothSet) (hyN : (T.pt y).1 ∈ Fch.N), projK (C.inv (T.pt y).1) = kcen T.i.X 𝒜 𝔠.map + (KSrc T.i.X 𝒜 𝔠.map).toBase 1 v →
    (dShift f Fch.r Fch.𝓜 v).IsFredholm ∧ ∃ d : FillData (dShift f Fch.r Fch.𝓜 v), d.p = (faceData Fch hV hy hys hyN).param.dr ∧ d.q = (faceData Fch hV hy hys hyN).param.dq

set_option maxHeartbeats 3200000 in
/-- **The chart at the face, on a small domain**: the data of `exists_faceChart_necks`, on a domain on which the glued maps at the centre have the values which `GermFace.low` states. -/
theorem ChartTriv.exists_faceChart_necks_small {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u} {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C}
    (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hxs : x ∈ a.S.A.X.PObj.smoothSet) (hc : (T.pt x).1 = T.i.X.center) (hL : LinkNear C)
    {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsFilledSection Fc T.i.D f W s₂) :
    ∃ (𝒱₀ : Set (T.i.X.Sp 0)) (𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)) (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V') (hxN : (T.pt x).1 ∈ Fch.N), 𝒰 ⊆ W ∧ Nonempty (BuildingNecks C f (trU Fch.r)) ∧
      (∃ ρ₀ ρ₁ : ℝ, ∀ p ∈ 𝒰 ∩ kquad T.i.X 𝒜 h, C.T.IsSmall T.i.X.hβ C.M ρ₀ ρ₁ (inclK (kfix C p)).1) ∧
      (∀ {v : (KSrc T.i.X 𝒜 h) 1}, (KSrc T.i.X 𝒜 h).toBase 1 v ∈ trU Fch.r → ∀ {w' : GlPar T.i.X}, cenP T.i.X w' ∈ T.i.X.retr.U → Fch.par ((KSrc T.i.X 𝒜 h).toBase 1 v) = T.i.X.retr.toFun (cenP T.i.X w') →
        ∀ {y : T.i.X.Srf.S}, y ∉ (endSystem δ T.i.X.hB).pts → IsLow T.i.X (Fch.par ((KSrc T.i.X 𝒜 h).toBase 1 v)) y → SecSp.tot C.D (secO (Fch.r (kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 v))) y = 0) ∧
      (∀ᶠ v in 𝓝[rayPts (trU Fch.r)] (0 : (KSrc T.i.X 𝒜 h) 1), ∀ {y : a.S.A.Obj} (hy : y ∈ T.V) (hys : y ∈ a.S.A.X.PObj.smoothSet) (hyN : (T.pt y).1 ∈ Fch.N), projK (C.inv (T.pt y).1) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 v →
    (dShift f Fch.r Fch.𝓜 v).IsFredholm ∧ ∃ d : FillData (dShift f Fch.r Fch.𝓜 v), d.p = (faceData Fch hV hy hys hyN).param.dr ∧ d.q = (faceData Fch hV hy hys hyN).param.dq) ∧
      ∃ (L : FredholmOp ((KSrc T.i.X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)) (_ : L.1 = dShift f Fch.r Fch.𝓜 0) (d₀ : FillData L.1) (hp₀ : d₀.p = (faceData Fch hV T.mem hxs hxN).param.dr) (hq₀ : d₀.q = (faceData Fch hV T.mem hxs hxN).param.dq),
        FaceReads Fch hV T.mem hxs hxN hF L.2 d₀ hp₀ hq₀ := by
  have hB := isBuilding_centre hc hxs
  obtain ⟨𝒱₀, h𝒱, hV⟩ := T.exists_nhds_domain hc
  obtain ⟨W₁, w1, w2, w3, w4⟩ := hf.exists_isFredholm_kcen hB
  obtain ⟨W₂, v1, v2, v3, v4⟩ := exists_buildingNecks hB hf
  obtain ⟨W₃, u1, u2, u3, u4⟩ := exists_fillData_face hf hL
  obtain ⟨W₄, -, t2, t3, t4⟩ := exists_fillData_near hB hf hL
  obtain ⟨ρ, hρ, H₀⟩ := tot_glued_centre C
  obtain ⟨𝒰, a1, ⟨Fch⟩, a3⟩ := exists_faceChart_small Fc T.i.D h𝒱 ((((w2.inter v2).inter u2).inter t2).mem_nhds ⟨⟨⟨w3, v3⟩, u3⟩, t3⟩) hρ one_pos
  have hxN : (T.pt x).1 ∈ Fch.N := by rw [hc]; exact Fch.center_mem
  have hz : SFT.Filler.SecCoord.projK (C.inv (T.pt x).1) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 0 := by
    refine (congrArg SFT.Filler.SecCoord.projK ((congrArg C.inv hc).trans C.inv_cen)).trans ?_
    rw [map_zero]
    exact (add_zero _).symm
  have ez : (faceData Fch hV T.mem hxs hxN).z = 0 := faceData_z Fch hV T.mem hxs hxN hz
  have hrel := (trRetr Fch.r (kcen_mem_smooth (X := T.i.X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen
  have hUW : ∀ v ∈ trU Fch.r, kcen T.i.X 𝒜 h + v ∈ ((W₁ ∩ W₂) ∩ W₃) ∩ W₄ := fun v hv => a1 (Fch.dom_sub hv)
  have h1 := w4 (trU Fch.r) hrel (zero_mem_trU Fch) fun v hv => (hUW v hv).1.1.1
  obtain ⟨-, h3, d, hp, hq⟩ := u4 Fch hV (a1.trans (inter_subset_left.trans inter_subset_right)) T.mem hxs hxN (by rw [ez]; exact h1)
  have hN : Nonempty (BuildingNecks C f (trU Fch.r)) := v4 (trU Fch.r) hrel (zero_mem_trU Fch) fun v hv => (hUW v hv).1.1.2
  have e1 := dShift_eq Fch hV T.mem hxs hxN hz f
  have key : ∀ A : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0,
      scDeriv (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (faceData Fch hV T.mem hxs hxN).rc.U ((faceData Fch hV T.mem hxs hxN).fillSec f) (faceData Fch hV T.mem hxs hxN).z = A →
      A.IsFredholm ∧ ∃ d : FillData A, d.p = (faceData Fch hV T.mem hxs hxN).param.dr ∧ d.q = (faceData Fch hV T.mem hxs hxN).param.dq := by
    rintro _ rfl
    exact ⟨h3, d, hp, hq⟩
  obtain ⟨hA, d₀, hp₀, hq₀⟩ := key _ e1
  refine ⟨𝒱₀, _, Fch, hV, hxN, fun q hq => w1 (a1 hq).1.1.1, hN, ⟨ρ, 1, a3⟩, ?_, t4 Fch hV (a1.trans inter_subset_right) hN, ⟨_, hA⟩, rfl, d₀, hp₀, hq₀,
    faceReads_dShift Fch hV T.mem hxs hxN hz ha hF hf (fun q hq => w1 (a1 hq).1.1.1) hA d₀ hp₀ hq₀⟩
  intro v hv w' hw' he y hy hl
  have k1 := Fch.r.apply_mem_retract hv
  rw [Fch.retract_eq] at k1
  have k2 := a3 _ ⟨Fch.dom_sub k1.1, k1.2.1⟩
  rw [kfix_eq_self C k1.2] at k2
  exact H₀ le_rfl k1.2.1 k2 hw' he hy hl

set_option maxHeartbeats 1600000 in
/-- **The chart at the face exists** over every chart `𝔠`. -/
theorem GermChart.nonempty_germFace (𝔠 : GermChart T 𝔉 hv hu M d d') (hn : 2 ≤ n) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hx : x ∈ a.S.A.X.PObj.smoothSet) : Nonempty (GermFace 𝔠 hx hF) := by
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (SFT.Filler.isProperEmbedding_emC T.i.X.L)
  obtain ⟨C, hL⟩ := SFT.Filler.exists_secCoord_near hn T.i.X 𝒜 𝔠.map 𝔠.level
  obtain ⟨Fc⟩ := SFT.Filler.exists_fibreChange (C := C) (rest_smooth 𝔠.level)
  obtain ⟨f, W, s₂, hf⟩ := exists_isFilledSection hL Fc T.i.D
  obtain ⟨𝒱₀, 𝒰, Fch, hV, hxN, h1, ⟨𝔅⟩, ⟨ρ₀, ρ₁, h2⟩, h3, h5, L, hL', d₀, hp₀, hq₀, h4⟩ := ChartTriv.exists_faceChart_necks_small ha hF hx 𝔠.centred hL hf
  exact ⟨⟨𝒜, C, hL, Fc, f, W, s₂, hf, 𝒱₀, 𝒰, Fch, hV, hxN, h1, 𝔅, L, hL', d₀, hp₀, hq₀, h4, ρ₀, ρ₁, h2, h3, h5⟩⟩

/-! ## 2. The two floors -/

/-- **The two floors at the centre**, over the chart at the face `𝔣`. `D₀` are the cut-off fields at the punctures, which vanish at the points with conditions; `𝒲` are variations of the domain which are divided between the floors and have the classes of those of the chart; `c₀` and `b i` are coordinates of the kernel of the constraints of the building and of the part `i` (`true` is the upper floor); `N` is the change of the sections for which the field of `q` at the centre has the variables `Λ (q + N q)`. -/
structure GermFloors {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} (𝔣 : GermFace 𝔠 hx hF) where
  D₀ : PunctChoice (endSystem δ T.i.X.hB) J T.i.X.B.a T.i.X.B.u
  vanish : CutVanishes D₀ T.i.X.condPts
  𝒲 : DomainVar T.i.X.Srf.j {x : T.i.X.Srf.S | x.2 ∈ (markedPieces T.i.X.B T.i.X.P x.1).Z} T.i.X.𝓕.DefPar
  div : 𝒲.IsDivided T.i.X.floorPart
  cls : ∀ v, General.H1.mk T.i.X.Srf.j {x : T.i.X.Srf.S | x.2 ∈ (markedPieces T.i.X.B T.i.X.P x.1).Z} (𝒲.A v) = General.H1.mk T.i.X.Srf.j {x : T.i.X.Srf.S | x.2 ∈ (markedPieces T.i.X.B T.i.X.P x.1).Z} (T.i.X.𝓕.domainVar.A v)
  pt : ∀ i, (T.i.X.floorPart.surf i).S
  X₀ : Type
  [grp₀ : NormedAddCommGroup X₀]
  [spc₀ : NormedSpace ℝ X₀]
  [cpl₀ : CompleteSpace X₀]
  c₀ : ConstraintCut ((T.i.X.pointCon 𝔣.𝒜).conV 𝔣.𝒜 𝔠.map D₀ (le_refl 2) 0 T.i.X.𝓕.DefPar) X₀
  Y : Bool → Type
  [grp : ∀ i, NormedAddCommGroup (Y i)]
  [spc : ∀ i, NormedSpace ℝ (Y i)]
  [cpl : ∀ i, CompleteSpace (Y i)]
  b : ∀ i, ConstraintCut (partConV 𝔣.𝒜 𝔠.map D₀ 𝒲 i) (Y i)
  N : (KSrc T.i.X 𝔣.𝒜 𝔠.map) 0 →L[ℝ] (KSrc T.i.X 𝔣.𝒜 𝔠.map) 0
  sq : ∀ q, N (N q) = 0
  compact : IsCompactOperator N
  par : ∀ q, (N q).1.1 = 0 ∧ (N q).2 = 0 ∧ SecSp.par (secO (N q)) = 0
  tot : ∀ q, ∀ y ∉ (endSystem δ T.i.X.hB).pts, dTot 𝔣.C (kcen T.i.X 𝔣.𝒜 𝔠.map) y q = fullEv 0 (isMatched_mapBundle 𝔣.𝒜 𝔠.map) (D₀.fields 𝔣.𝒜 𝔠.map) (le_refl 2) y (T.i.X.lamOp 𝔣.𝒜 𝔠.map (q + N q)).2

attribute [instance] GermFloors.grp₀ GermFloors.spc₀ GermFloors.cpl₀ GermFloors.grp GermFloors.spc GermFloors.cpl

set_option maxHeartbeats 1600000 in
/-- **The data of the two floors exist** over every chart at the face. -/
theorem GermFace.nonempty_germFloors {𝔠 : GermChart T 𝔉 hv hu M d d'} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} (𝔣 : GermFace 𝔠 hx hF) : Nonempty (GermFloors 𝔣) := by
  have := 𝔠.noNode
  obtain ⟨D₀, hD, X₀, i1, i2, i3, ⟨c₀⟩⟩ := T.i.X.exists_centreCut (𝒜 := 𝔣.𝒜) 𝔠.map
  obtain ⟨𝒲, hs, hcl⟩ := T.i.X.𝓕.domainVar.exists_divided T.i.X.floorPart
  have hpt : ∀ i, Nonempty (T.i.X.floorPart.surf i).S := T.i.X.nonempty_floorPart (by have := 𝔠.top; omega)
  obtain ⟨N, n1, n2, n3, n4⟩ := 𝔣.C.exists_unip_floors 𝔠.level 𝔠.ends hD
  have hb : ∀ i, ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y), Nonempty (ConstraintCut (partConV 𝔣.𝒜 𝔠.map D₀ 𝒲 i) Y) := fun i => by
    have htr := (T.i.X.pointCon 𝔣.𝒜).isTransversal_restr 𝔣.𝒜 𝔠.map T.i.X.floorPart T.i.X.mem_floorPart (T.i.X.pointCon_isTransversal 𝔣.𝒜 𝔠.map) i
    obtain ⟨c', -⟩ := ConstraintCut.exists_ofKer ((T.i.X.partCon 𝔣.𝒜 i).conV_surjective (V := 𝒲.partV T.i.X.floorPart i) 𝔣.𝒜 (T.i.X.floorPart.restr_map 𝔠.map i) (T.i.X.floorPart.choice D₀ i) (le_refl 2) 0 htr)
    exact ⟨_, _, _, inferInstance, ⟨c'⟩⟩
  choose Y j1 j2 j3 b using hb
  exact ⟨{ D₀ := D₀, vanish := hD, 𝒲 := 𝒲, div := hs, cls := hcl, pt := fun i => (hpt i).some, X₀ := X₀, c₀ := c₀, Y := Y, b := fun i => (b i).some, N := N, sq := n1, compact := n2, par := n3, tot := n4 }⟩

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["GermFace", "GermFloors", "exists_faceChart_necks_small", "nonempty_germFace", "nonempty_germFloors", "mk", "rec", "recOn", "casesOn"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
