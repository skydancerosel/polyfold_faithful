import SFT.Orientation.BreakSliceValues
import SFT.Orientation.VariationsFaceReal
import SFT.Orientation.TransportExists
import SFT.Orientation.FloorExample
import SFT.Orientation.NeckRetrPath
import SFT.Orientation.BreakFredholm
import SFT.Orientation.CentredChart
import SFT.Orientation.BasedFrames

/-!
# The values of the related elements: the data exist at the buildings near a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2, Lectures 11.1, 11.2 and §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definition 3.1.7 (the filled section).

`CentreSetup.NearFaceCon.value_fix` compares the element of the floor at a glued building `y` which is related to a direction `w` with the derivative `Ẇ` of the glued maps. Its hypotheses are the conditions `NearFaceCon`, the relation `RelDir` and the level `0`. Here all of them are obtained at once.

* `ChartTriv.exists_point_near`: in every neighbourhood of a smooth object `x` there is an object `y` with one floor, whose building is `P(w, v₀)` with positive gluing parameters, with the operator `D(f̂ - s_y)` and the data of the filler which read the orientation at `y`.
* `CentreSetup.SliceValues`: the constraints, the related elements of level `0`, and the conclusion of `value_fix`.
* **`exists_sliceValues`**: if the trivial cylinders of the building of `x` are separated, all this exists at objects `y` in every neighbourhood of `x`.
* **`exists_sliceValues_ellipsoid`**: an example with two floors, an interface pair and a trivial cylinder.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

/-! ## 1. An object with one floor and the operator there -/

namespace ChartTriv

variable {x : a.S.A.Obj} {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u} {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C}

set_option maxHeartbeats 3200000 in
/-- **An object with one floor near a building, with the operator which reads the orientation there.** Let `x` be a smooth object, `T` a chart centred at `x`, and let `S` hold for the points `p` near the centre with `p₂ = 0`, `r_l ≠ 0` and the map of the centre off the discs. In every neighbourhood `N` of `x` there is a smooth object `y` with one floor, whose point in the chart satisfies `S`, with a face chart at `y` and the data of the filler for the operator `D(f̂ - s_y)(v)`. -/
theorem exists_point_near (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hxs : x ∈ a.S.A.X.PObj.smoothSet) (hc : (T.pt x).1 = T.i.X.center) (hL : LinkNear C)
    {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsFilledSection Fc T.i.D f W s₂) {N : Set a.S.A.Obj} (hN : IsOpen N) (hx : x ∈ N) {S : T.i.X.Sp 0 → Prop} (hS : ∀ᶠ p in 𝓝 T.i.X.center, S p) :
    ∃ (𝒱₀ : Set (T.i.X.Sp 0)) (𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)) (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V') (y : a.S.A.Obj) (hy : y ∈ a.S.A.X.PObj.smoothSet) (hyT : y ∈ T.V) (hyN : (T.pt y).1 ∈ Fch.N) (v : (KSrc T.i.X 𝒜 h) 1)
      (hA : (dShift f Fch.r Fch.𝓜 v).IsFredholm) (d : FillData (dShift f Fch.r Fch.𝓜 v)) (hp : d.p = (faceData Fch hV hyT hy hyN).param.dr) (hq : d.q = (faceData Fch hV hyT hy hyN).param.dq),
      y ∈ N ∧ y ∈ floorSet a ∧ projK (C.inv (T.pt y).1) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 v ∧ FaceReads Fch hV hyT hy hyN hF hA d hp hq ∧ S (T.pt y).1 ∧ (T.pt y).1.2 = 0 ∧ (∀ l, (T.pt y).1.1.1 l ≠ 0) ∧
      ∀ z, Change.OffDiscs T.i.X z → z ∉ T.i.X.B.punct → uOf (T.pt y).1 z = uOf T.i.X.center z := by
  have hB := isBuilding_centre hc hxs
  obtain ⟨𝒱₀, h𝒱, hV⟩ := T.exists_nhds_domain hc
  obtain ⟨W₁, w1, w2, w3, w4⟩ := hf.exists_isFredholm_kcen hB
  obtain ⟨W₂, v1, v2, v3, v4⟩ := exists_buildingNecks hB hf
  obtain ⟨W₃, u1, u2, u3, u4⟩ := exists_fillData_face hf hL
  obtain ⟨Fch⟩ := nonempty_faceChart C Fc T.i.D h𝒱 (((w2.inter v2).inter u2).mem_nhds ⟨⟨w3, v3⟩, u3⟩)
  have hrel := (trRetr Fch.r (kcen_mem_smooth (X := T.i.X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen
  have hUW : ∀ v ∈ trU Fch.r, kcen T.i.X 𝒜 h + v ∈ (W₁ ∩ W₂) ∩ W₃ := fun v hv => Fch.dom_sub hv
  have h1 := w4 (trU Fch.r) hrel (zero_mem_trU Fch) fun v hv => (hUW v hv).1.1
  obtain ⟨𝔅⟩ := v4 (trU Fch.r) hrel (zero_mem_trU Fch) fun v hv => (hUW v hv).1.2
  have hFr := 𝔅.eventually_isFredholm h1
  have hW : ∀ᶠ w : GlPar T.i.X in 𝓝 0, (∀ m, 0 ≤ w.1 m) → (T.i.X.retr.toFun (cenP T.i.X w) ∈ {p | S p}) ∧ (T.i.X.retr.toFun (cenP T.i.X w)).2 = 0 ∧ (T.i.X.retr.toFun (cenP T.i.X w)).1.1 = w.1 ∧
      ∀ z, Change.OffDiscs T.i.X z → z ∉ T.i.X.B.punct → uOf (T.i.X.retr.toFun (cenP T.i.X w)) z = uOf T.i.X.center z := by
    filter_upwards [eventually_retr_cen (X := T.i.X) (𝒱₀ := {p | S p}) hS] with w hw h0
    obtain ⟨-, e2, e3, e4, -, e6⟩ := hw h0
    exact ⟨e2, e3, e4, e6⟩
  obtain ⟨γ, v, s, s1, s2, s3, s4, s5, s6, g1, g2, g3, g4, -, g6, g7, g8, g9, -⟩ := Fch.exists_retrPath hB hV hc hrel (zero_mem_trU Fch) hN hx hW
  -- a small time
  have tv : Tendsto (fun t : ℝ => v (pt1 t)) (𝓝[>] 0) (𝓝[rayPts (trU Fch.r)] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with t ht using g8 t ht⟩
    have h2 := (g6.comp (continuous_pi fun _ => continuous_id : Continuous fun t : ℝ => pt1 t)).tendsto 0
    simp only [Function.comp_def, g7] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((tv.eventually hFr).and self_mem_nhdsWithin).exists
  have hys := mem_smoothSet_of_isScSmoothMap g1 (pt1 t)
  have hyN := (g3 (pt1 t)).2
  have hyT := (g3 (pt1 t)).1.2
  have ez : (faceData Fch hV hyT hys hyN).z = v (pt1 t) := faceData_z Fch hV hyT hys hyN (g9 _)
  obtain ⟨-, h3, d, hp, hq⟩ := u4 Fch hV inter_subset_right hyT hys hyN (by rw [ez]; exact ht)
  have key : ∀ A : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0,
      scDeriv (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (faceData Fch hV hyT hys hyN).rc.U ((faceData Fch hV hyT hys hyN).fillSec f) (faceData Fch hV hyT hys hyN).z = A →
      A.IsFredholm ∧ ∃ d : FillData A, d.p = (faceData Fch hV hyT hys hyN).param.dr ∧ d.q = (faceData Fch hV hyT hys hyN).param.dq := by
    rintro _ rfl
    exact ⟨h3, d, hp, hq⟩
  obtain ⟨hA, d₀, hp₀, hq₀⟩ := key _ (dShift_eq Fch hV hyT hys hyN (g9 _) f)
  obtain ⟨q1, q2, q3, q4⟩ := (s5 (pt1 t)).1 fun _ => s3 _
  refine ⟨𝒱₀, _, Fch, hV, γ (pt1 t), hys, hyT, hyN, v (pt1 t), hA, d₀, hp₀, hq₀, (g3 _).1.1, g4 t ht0, g9 _, faceReads_dShift Fch hV hyT hys hyN (g9 _) ha hF hf (fun q hq => w1 hq.1.1) hA d₀ hp₀ hq₀, ?_⟩
  rw [s6]
  exact ⟨q1, q2, fun l => by rw [q3]; exact (s4 t ht0).ne', q4⟩

end ChartTriv

/-! ## 2. The related elements and their values -/

section Values

variable {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} {S : CentreSetup a 𝔉 bp hy}
  {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}
  {C₁ : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C₁} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C₁ Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V')
  (hyT : y ∈ T.V) (hyN : (T.pt y).1 ∈ Fch.N)
  {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y).1 (T.pt y).2)} (C : Perturbation.Change S.T.i.X T.i.X (T.pt y).2 Φ₀)
  {A : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (d : FillData A) (hp : d.p = (ChartTriv.faceData Fch hV hyT hy hyN).param.dr)
  (hc : S.T.i.X.floorLev.cyl = ∅) (j : Fin (T.i.X.B.top + 1)) [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (T.i.X.glPieces (T.pt y).1)).S]

/-- **The related elements and their values at `y`.** There are variations of the domain, coordinates on the solutions of the constraints which are kept near the face, and an operator `N` which completes the variables of a direction, such that for every direction `w` in the parameters of the chart there is an element `ξ` of level `0` related to the direction at `y` which corresponds to `w`;
if `w` does not change the domain, the variation of the domain of `ξ` is `0`, and its values at all points of the glued surface off the punctures are those of `Ẇ`. -/
def CentreSetup.SliceValues : Prop :=
  ∃ (k : ℕ) (𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).pt) (EuclideanSpace ℝ (Fin k))) (X₁ : Type) (_ : NormedAddCommGroup X₁) (_ : NormedSpace ℝ X₁) (_ : CompleteSpace X₁)
    (c : ConstraintCut ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 (EuclideanSpace ℝ (Fin k))) X₁) (N : S.Src 0 →L[ℝ] S.Src 0), (∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q)) ∧
    ∀ w : (KSrc T.i.X 𝒜 h) 0, ∃ ξ : X₁, S.RelDir C hc j N 𝒱 c (sliceDir Fch hV hyT hyN d hp w) ξ ∧ (S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (c.incl ξ).2 = 0 ∧
      (IsEq w → (c.incl ξ).1 = 0 ∧ ∀ x ∈ MultiDisks.dom T.i.X.𝓕.𝔅.𝒟 (gluePar (T.pt y).1.1), x ∉ (endSystem δ T.i.X.hB).pts → ∀ z, C.glIso.φ z = Perturbation.Change.toGl T.i.X (T.pt y).1 x →
        S.cvG C z (fullEv 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) z (c.incl ξ).2) =
          cvT T.i.X.N (gVel T.i.X (T.pt y).1 (velL Fch (ChartTriv.faceData Fch hV hyT hy hyN).z w) (ChartData.pr (T.pt y).1 x)))

omit [Nonempty (NodedSurface.sigma (T.i.X.glPieces (T.pt y).1)).S] [Nonempty S.T.i.X.Srf.S] in
variable {C hc j} in
/-- The elements of the floor in the splitting have the level `0`. -/
private theorem lev_split {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).pt) V)
    {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 V) X₁)
    (hW : (endSystem δ S.T.i.X.hB).pts ⊆ S.T.i.X.B.special ∪ range (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).pt) (e) :
    (S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2)
      (c.incl (((floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 𝒱 (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j) hW c).reindex (oneFloorE S.T.i.X.B.top)).incl e)).2 = 0 := by
  rw [ShiftSplit.reindex_incl]
  exact lev_floorSplit S.𝒜 S.h S.𝒪.hasOrbitEnds S.D₀ (le_refl 2) 0 𝒱 _ hW c e

variable {Fch hV hyT hyN C d hp hc j}

set_option maxHeartbeats 3200000 in
/-- **Near the face the elements exist and have these values**, if `R` reads the derivative at `y` in the chart. -/
theorem CentreSetup.NearFaceCon.sliceValues (hF : S.NearFaceCon C hc j) (hI : S.IsIdOf hyT Φ₀) (hr : ∀ l, (T.pt y).1.1.1 l ≠ 0) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hFr : a.S.A.E.IsScFredholmSectionFunctor a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough)
    {hA : A.IsFredholm} {hq : d.q = (ChartTriv.faceData Fch hV hyT hy hyN).param.dq} (hR : ChartTriv.FaceReads Fch hV hyT hy hyN hFr hA d hp hq) : S.SliceValues Fch hV hyT hyN C d hp hc j := by
  obtain ⟨k, ⟨𝒱⟩⟩ := exists_domainVar (X := S.T.i.X.Srf) hF.finite
  obtain ⟨c, -⟩ := ConstraintCut.exists_ofKer ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).conV_surjective (V := EuclideanSpace ℝ (Fin k)) S.𝒜 S.h S.D₀ (le_refl 2) 0 hF.trans)
  obtain ⟨N, hN, aL, -, -, h1, -⟩ := hF.exists_faceReal (𝒱 := 𝒱) c (S.T.i.X.pts_subset_specialPts.trans subset_union_left) (ha := ha) (hF := hFr) hsec hR
  have hl := fun e => lev_split (S := S) (C := C) (hc := hc) (j := j) 𝒱 c (S.T.i.X.pts_subset_specialPts.trans subset_union_left) e
  refine ⟨k, 𝒱, _, _, _, inferInstance, c, N, hN, fun w => ⟨_, h1 ⟨d.p w, ⟨w, rfl⟩⟩, ?_, fun hw => ?_⟩⟩
  · exact hl _
  · exact hF.value_fix Fch hV hyT hyN C hI d hp hr hN hw (h1 ⟨d.p w, ⟨w, rfl⟩⟩) (hl _)

end Values

/-! ## 3. The data at every smooth object with separated trivial cylinders -/

/-- **There are directions `≠ 0` without a change of the domain**: a section with the value `(1, 0)` at one point, which vanishes near the points with constraints and the anchors. -/
theorem exists_isEq_ne_zero {X : ChartData δ} (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) : ∃ w : (KSrc X 𝒜 h) 0, IsEq w ∧ w ≠ 0 := by
  classical
  let F : Set X.Srf.S := (endSystem δ X.hB).pts ∪ X.condPts
  have hF : F.Finite := (endSystem δ X.hB).finite_pts.union X.condPts_finite
  obtain ⟨p, -, hp⟩ := exists_notMem_finite (S := NodedSurface.sigma X.Y) hF isOpen_univ (mem_univ (X.A.nonempty 0).choose)
  obtain ⟨D₀, -, -⟩ := X.exists_centreCut (𝒜 := 𝒜) h
  obtain ⟨v, v1, v2⟩ := exists_bump_sec (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) 0 (z := p) (fun h => hp (Or.inl h)) (hF.isClosed.isOpen_compl.mem_nhds hp) (w := ((1 : ℝ), (0 : Fin X.N → ℝ)))
    (by change idProd _ _ = _; simp [idProd])
  let κ : (SecSp 𝒜 h) 0 := SecSp.mk 0 v
  have e0 : ∀ y, SecSp.val κ y = fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y (0, v) := fun y => by
    rw [fullEv_apply, map_zero]; exact (add_zero _).symm
  have h0 : ∀ y ∈ X.condPts, SecSp.val κ y = 0 := fun y hy => (e0 y).trans (v2 y fun h1 => h1 (Or.inr hy))
  have h1 : conMap 𝒜 h X.K κ = 0 := by
    refine (conMap_eq_zero_iff X.K κ).2 ⟨fun i => ?_, fun z hz => ?_⟩
    · rw [meanL_apply, Finset.sum_eq_zero fun y hy => by rw [h0 y (Or.inl ⟨i, hy⟩)]; rfl, mul_zero]
    · rw [h0 z (Or.inr hz)]; exact ⟨map_zero _, fun _ _ => rfl⟩
  have h2 := kerIncl_proj h1
  refine ⟨((0, (0, kerProj X 𝒜 h 0 κ)), 0), ⟨rfl, rfl, rfl, fun z => ?_, fun z => ?_⟩, fun h3 => ?_⟩
  · change ((SecSp.par (kerIncl X 𝒜 h 0 (kerProj X 𝒜 h 0 κ))).1 z).2.1 = ((SecSp.par (kerIncl X 𝒜 h 0 (kerProj X 𝒜 h 0 κ))).1 z).1
    rw [h2]; rfl
  · change ((SecSp.par (kerIncl X 𝒜 h 0 (kerProj X 𝒜 h 0 κ))).1 z).2.2.2 = 0
    rw [h2]; rfl
  · have h4 : kerProj X 𝒜 h 0 κ = 0 := congrArg (fun q : (KSrc X 𝒜 h) 0 => q.1.2.2) h3
    rw [h4, map_zero] at h2
    have h5 : SecSp.val κ p = 0 := by rw [← h2]; exact map_zero (SecSp.valL 𝒜 h p)
    exact one_ne_zero (congrArg Prod.fst (((e0 p).trans v1).symm.trans h5))

namespace ChartTriv

variable {x : a.S.A.Obj} (T : ChartTriv a x) {bp : orbits H → Q} (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (bp) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F)

/-- **All data of `CentreSetup.NearFaceCon.value_fix` in the set `N`**: a chart at the face, an object `y` in `N` with one floor, the operator at `y` with the data of the filler which read the orientation at `y`, a chart centred at `y` and the change between the two charts, such that for every floor `j` the conditions `NearFaceCon` hold and the related elements exist and have the values of `Ẇ`. -/
def HasSliceValues (N : Set a.S.A.Obj) : Prop :=
  ∃ (𝒜 : Ambient J (emC T.i.X.L)) (h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u) (C₁ : SecCoord T.i.X 𝒜 h) (Fc : FibreChange C₁) (𝒱₀ : Set (T.i.X.Sp 0)) (𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)) (Fch : FaceChart C₁ Fc T.i.D 𝒱₀ 𝒰)
    (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V') (f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (W : Set ((KSrc T.i.X 𝒜 h) 0)) (s₂ : ℝ) (_ : IsFilledSection Fc T.i.D f W s₂)
    (y : a.S.A.Obj) (hy : y ∈ a.S.A.X.PObj.smoothSet) (hyT : y ∈ T.V) (hyN : (T.pt y).1 ∈ Fch.N) (v : (KSrc T.i.X 𝒜 h) 1) (hA : (dShift f Fch.r Fch.𝓜 v).IsFredholm) (d : FillData (dShift f Fch.r Fch.𝓜 v))
    (hp : d.p = (faceData Fch hV hyT hy hyN).param.dr) (hq : d.q = (faceData Fch hV hyT hy hyN).param.dq)
    (S : CentreSetup a 𝔉 bp hy) (Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y).1 (T.pt y).2)) (C : Perturbation.Change S.T.i.X T.i.X (T.pt y).2 Φ₀) (hc : S.T.i.X.floorLev.cyl = ∅)
    (_ : Nonempty S.T.i.X.Srf.S) (_ : Nonempty (NodedSurface.sigma (T.i.X.glPieces (T.pt y).1)).S),
    y ∈ N ∧ y ∈ floorSet a ∧ projK (C₁.inv (T.pt y).1) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 v ∧ (∀ l, (T.pt y).1.1.1 l ≠ 0) ∧ FaceReads Fch hV hyT hy hyN hF hA d hp hq ∧ S.IsIdOf hyT Φ₀ ∧ (∃ w : (KSrc T.i.X 𝒜 h) 0, IsEq w ∧ w ≠ 0) ∧
    ∀ j, S.NearFaceCon C hc j ∧ S.SliceValues Fch hV hyT hyN C d hp hc j

variable {T 𝔉 bp hF}

set_option maxHeartbeats 3200000 in
/-- **The data exist in every neighbourhood of a smooth object** with a chart whose trivial cylinders are separated. -/
theorem hasSliceValues (hn : 2 ≤ n) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hsec : a.S.A.B.HasScPlusSectionsThrough) (hb : IsBase H bp) (h𝔉 : 𝔉.IsBased bp) (hxs : x ∈ a.S.A.X.PObj.smoothSet) (hc : (T.pt x).1 = T.i.X.center) (hs : T.i.X.B.CylSeparated)
    (hsp : ∀ c, IsSplit (T.i.X.𝓕.S.G c).𝔡) (hA : T.i.X.AreaNear) {N : Set a.S.A.Obj} (hN : IsOpen N) (hx : x ∈ N) : T.HasSliceValues 𝔉 bp hF N := by
  have hB := isBuilding_centre hc hxs
  have h := isSmoothCylMap_centre_triv T hc hxs
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (SFT.Filler.isProperEmbedding_emC T.i.X.L)
  obtain ⟨C₁, hL⟩ := SFT.Filler.exists_secCoord_near hn T.i.X 𝒜 h hB
  obtain ⟨Fc⟩ := SFT.Filler.exists_fibreChange (C := C₁) (rest_smooth hB)
  obtain ⟨f, W, s₂, hf⟩ := exists_isFilledSection hL Fc T.i.D
  obtain ⟨𝒱₀, 𝒰, Fch, hV, y, hy, hyT, hyN, v, hAv, d, hp, hq, y1, y2, y3, y4, ⟨y5, y6⟩, y7, y8, y9⟩ := exists_point_near ha hF hxs hc hL hf hN hx ((eventually_nearFaceCon (a := a) (bp := bp) (𝔉 := 𝔉) T.i.X h hsp hs).and hA)
  obtain ⟨S, -⟩ := CentreSetup.exists_setup (hx := hy) hn h𝔉 y2 ((nonempty_numDeco le_rfl (δ.δ 0).pos (δ.δ 0).lt hb ((modelTriv a y).bld y)).some.cls)
  obtain ⟨Φ₀, hI⟩ := S.exists_isIdOf hyT
  obtain ⟨C⟩ := Perturbation.Change.nonempty (T.pt y).2 Φ₀
  obtain ⟨i1, i2⟩ := CentreSetup.nonempty_glued C
  have hcyl : S.T.i.X.floorLev.cyl = ∅ := floorLev_cyl_eq_empty (T.pt y).2 (S.T.i.X.exists_isoCenter.choose.trans Φ₀) hs y8 (y6 (T.pt y).2)
  refine ⟨𝒜, h, C₁, Fc, 𝒱₀, 𝒰, Fch, hV, f, W, s₂, hf, y, hy, hyT, hyN, v, hAv, d, hp, hq, S, Φ₀, C, hcyl, i1, i2, y1, y2, y3, y8, y4, hI, exists_isEq_ne_zero 𝒜 h, fun j => ?_⟩
  have h1 := y5 y9 y7 y8 S C hcyl j
  exact ⟨h1, h1.sliceValues hI y8 ha hF hsec y4⟩

end ChartTriv

/-- **The data at every smooth object whose trivial cylinders are separated.** Let `R` represent `∂̄_J̃` over the space of stable buildings of a closed manifold of dimension `2 n - 1`, `n ≥ 2`, and let `x` be a smooth object over the building `α` whose trivial cylinders are separated. Then there is a chart centred at `x` with the data of `ChartTriv.HasSliceValues` in every neighbourhood of `x`. -/
theorem exists_sliceValues {R : CRRep δ} (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (hb : IsBase H bp) (h𝔉 : 𝔉.IsBased bp)
    {x : R.S.A.Obj} (hxs : x ∈ R.S.A.X.PObj.smoothSet) {α : Building H 3 (δ.δ 0).δ} (hx : R.g x = buildingClass δ α) (hs : α.data.CylSeparated) :
    ∃ T : ChartTriv R x, (T.pt x).1 = T.i.X.center ∧ Nonempty (Building.Iso α (bld T.i.X.hB)) ∧ ∀ N : Set R.S.A.Obj, IsOpen N → x ∈ N → T.HasSliceValues 𝔉 bp (isTameFredholm_rep hn hR).1 N := by
  obtain ⟨T, -, hc, ⟨ρ, hN⟩, hA, -, -, -⟩ := exists_triv_centre_smooth R hb hxs
  obtain ⟨f⟩ := buildingClass_eq.1 (hx.symm.trans (buildingClass_bld T T.mem).symm)
  obtain ⟨g⟩ := ChartTriv.nonempty_iso_centre hc
  have e := f.trans g
  exact ⟨T, hc, ⟨e⟩, fun N hN' hxN => T.hasSliceValues hn hR (hasScPlusSectionsThrough_rep R) hb h𝔉 hxs hc (e.symm.cylSeparated hs) hN.split hA hN' hxN⟩

/-! ## 4. An example -/

open Ellipsoid in
set_option maxHeartbeats 1600000 in
-- the statement contains the data of the polyfold bundle over the ellipsoid
/-- **An example with two floors**: over the ellipsoid `S³` with an irrational parameter there are weights, a representative of `∂̄_J̃`, base points and frames, and a smooth object `x` whose building has the floors `0`, `1`, an interface pair and a trivial cylinder, and a chart centred at `x` with the data of `ChartTriv.HasSliceValues` in every neighbourhood of `x`. -/
theorem exists_sliceValues_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (bp : orbits (ellSH hb) → S3) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (α : Building (ellSH hb) 3 (δ.δ 0).δ) (x : R.S.A.Obj),
      α.data.top = 1 ∧ (∃ z z', α.data.IsIface z z') ∧ (∃ z, α.data.IsTrivialCyl z) ∧ α.data.CylSeparated ∧ x ∈ R.S.A.X.PObj.smoothSet ∧ R.g x = buildingClass δ α ∧
      ∃ T : ChartTriv R x, (T.pt x).1 = T.i.X.center ∧ Nonempty (Building.Iso α (bld T.i.X.hB)) ∧ ∀ N : Set R.S.A.Obj, IsOpen N → x ∈ N → T.HasSliceValues 𝔉 bp (isTameFredholm_rep le_rfl hR).1 N := by
  obtain ⟨d⟩ := exists_weightSequence (ellCJ hb) (isNondegenerate_ell hb hirr)
  let P : orbits (ellSH hb) := ⟨circOrb hb 2 one_le_two, isReebOrbit_circle hb 2 one_le_two⟩
  let γ : EmbeddedLoop R3 S3 := ⟨circ b, isEmbeddedLoop_circ hb⟩
  have hγ : γ ∈ P.1.reps := rfl
  let α : Building (ellSH hb) 3 (d.δ 0).δ := ⟨towerSurface 1, sepFloors (γ.1 0) hγ, isBuilding_sepFloors (γ.1 0) hγ le_rfl _⟩
  have hl : ∀ m, α.IsLevel d m := fun m => isBuilding_sepFloors (γ.1 0) hγ (by omega) (d.δ m).δ
  obtain ⟨R, hR⟩ := Quotient.exists_rep (dbarJ (buildingsData d) holdsForSmall_true fibreTransitions)
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass d α)
  obtain ⟨bp, h1, h2⟩ := exists_isBase_cls (H := ellSH hb)
  obtain ⟨𝔉, h𝔉⟩ := exists_orbitFrames_isBased (d.δ 0) (2 + 0) h1 h2
  have hs := cylSeparated_sepFloors (γ.1 0) hγ
  have hxs := mem_smoothSet_of_isLevel hl hx
  exact ⟨d, R, hR, bp, 𝔉, α, x, rfl, ⟨_, _, isIface_sepFloors (γ.1 0) hγ⟩, ⟨_, (isTrivialCyl_sepFloors (γ.1 0) hγ 0 zeroS).2 rfl⟩, hs, hxs, hx, exists_sliceValues le_rfl hR h1 h𝔉 hxs hx hs⟩

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_point_near", "SliceValues", "sliceValues", "HasSliceValues", "hasSliceValues", "exists_sliceValues", "exists_sliceValues_ellipsoid", "lev_split"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
