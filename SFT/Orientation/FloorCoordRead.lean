import SFT.Orientation.FloorCoordParts
import SFT.Orientation.GermCurveFactor
import SFT.Orientation.FloorCoordGerm
import SFT.Orientation.FloorCoordOp
import SFT.Orientation.GermPieces

/-!
# The parts of a variation, read at the parts of the building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `x` be a building with two floors, `x_b` one of the floors, and `S` a choice of data at `x_b`. The relation `S.FloorReadT` says that an element of the operator of a floor and a tangent vector at `x_b` describe the same variation of the curves of the floor.

* `CentreSetup.floorReadT_of_values`: an element with the variation of the domain and the values of a tangent vector `t`, up to a constant in the direction `∂_a`, is related to `t`, if some element is related to `t`.
* `GermFloors.floorReadT_parts`: the same for the part of a tangent vector at `x` on a floor.
* `tanG_self`: for one embedding of `Q` the change of the embedding is the identity on the tangent vectors.
* `FaceSetup.part_var`, `FaceSetup.part_val`: over the curves of a floor, the direction `Dg_b(0)w` has the variation of the domain and the values of `Dg(0)w`, the values up to a constant in the direction `∂_a`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
noncomputable section
namespace SFT
open SFT.Fredholm (Ambient)
open BuildingDisks CylEnd NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition ChartData SFT.Orientation Filler SecCoord RetractBundle Polyfold.SBLocalization
/-- The elements of `{e = 0, ℓ = 0}` in the splitting `cutSplit`. -/
theorem Orientation.cutSplit_incl {E F V N X L₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L₀] [NormedSpace ℝ L₀] [FiniteDimensional ℝ L₀] [CompleteSpace L₀] {e : (V × E) →L[ℝ] N} (c : ConstraintCut e X) (B : V →L[ℝ] F) {D : FredholmOp E F} (s : L₀ →L[ℝ] E) (l : E →L[ℝ] L₀)
    (hs : ∀ w, D.1 (s w) = 0) (hl : ∀ w, l (s w) = w) (he : ∀ w, e (0, s w) = 0) (y) : (cutSplit c B s l hs hl he).incl y = (y : X) := ShiftSplit.ofLevel_incl ..

section Gen
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The curves of one floor -/

attribute [local instance] Classical.propDecidable
attribute [local instance] ChartData.finEnds ChartData.nonempty_srf

section Curve

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}
  {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : Building.PMatching v u} {d : Building.Deco bp v} {d' : Building.Deco bp u}

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {X : ChartData δ} {𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u} {y₀ : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 y₀ ∈ R.S.A.X.PObj.smoothSet}


set_option maxHeartbeats 3200000 in
-- the types contain the data of the chart
/-- **Elements with the variation and the values of a tangent vector.** -/
theorem CentreSetup.floorReadT_of_values (S : CentreSetup R 𝔉 bp hys) (𝒜 : Ambient J (SFT.Filler.emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u) [∀ i, Fintype (X.floorPart.sys i).Γ] (i : Bool) [∀ j, Fintype ((X.partLev i).cylPart.sys j).Γ]
    {V₁ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] (𝒱₁ : DomainVar (X.floorPart.surf i).j (X.floorPart.val i ⁻¹' {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z}) V₁) (hW₁ : (X.floorPart.sys i).pts ⊆ (X.floorPart.val i ⁻¹' {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z}))
    {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut ((X.partCon 𝒜 i).conV 𝒜 (X.floorPart.restr_map h i) (X.floorPart.choice D₀ i) (le_refl 2) 0 V₁) X₁) [Nonempty ((X.partLev i).cylPart.surf true).S]
    {ε : ((X.partLev i).cylPart.surf true).Iso S.T.i.X.Srf} (hc : CompatOn ε ((X.partLev i).cylPart.sys true) (endSystem δ S.T.i.X.hB)) {r : ℝ}
    (ha : ∀ z ∉ ((X.partLev i).cylPart.sys true).pts, X.B.a (X.floorPart.val i ((X.partLev i).cylPart.val true z)) = S.T.i.X.B.a (ε.φ z) + (fun _ => r) z) (hu : ∀ z ∉ ((X.partLev i).cylPart.sys true).pts, X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val true z)) = S.T.i.X.B.u (ε.φ z))
    (p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 y₀)) (x : LinearMap.ker (cutLevel c ((X.partLev i).lev 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2)) : X₁ →ₗ[ℝ] {k // X.isUpper k = i} → ℝ)) (t : ↥p.T) {q : V₁ × Dom ((X.floorPart.sys i).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) (le_refl 2)} {f : ((X.partLev i).cylPart.surf true).S → ℝ × (Fin X.N → ℝ)} (hq : c.incl (x : X₁) = q)
    (hf : ∀ z ∉ ((X.partLev i).cylPart.sys true).pts, fullEv 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2) ((X.partLev i).cylPart.val true z) q.2 = f z)
    (hex : ∃ x', S.FloorReadT (𝒪 := 𝒪) 𝒜 h D₀ i 𝒱₁ hW₁ c hc ha hu p x' t)
    (hA : ∀ z, (𝒱₁.A q.1).val ((X.partLev i).cylPart.val true z) = ((S.T.i.X.𝓕.domainVar.pull ε).A (show S.T.i.X.Sp 0 from ((p.transferT (S.T.centrePt S.T.mem hys) t).1)).2).val z) (k : ℝ)
    (hv : ∀ z ∉ ((X.partLev i).cylPart.sys true).pts, 𝒜.aP (emC X.L (X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val true z)))) (f z + (k, 0)) = f z + (k, 0) →
      (cvT S.T.i.X.N).symm (derMap S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.v₀ (ε.φ z) (show S.T.i.X.Sp 0 from ((p.transferT (S.T.centrePt S.T.mem hys) t).1)).1.2.2) = tanG ε 𝒜 S.𝒜 S.T.i.X.B.u z (f z + (k, 0))) :
    S.FloorReadT (𝒪 := 𝒪) 𝒜 h D₀ i 𝒱₁ hW₁ c hc ha hu p x t := by
  subst hq
  obtain ⟨x', w, -, hw⟩ := hex
  refine ⟨w, ?_, hw⟩
  obtain ⟨w', v1, e1, e2⟩ := hw
  have hX : (floorSplit 𝒜 (X.floorPart.restr_map h i) (X.floorPart.orbits 𝒪 i).hasOrbitEnds (X.floorPart.choice D₀ i) (le_refl 2) 0 𝒱₁ (X.partCon 𝒜 i) hW₁ c).incl x = (x : X₁) := Orientation.cutSplit_incl _ _ _ _ _ _ _ x
  refine Eq.mpr (congrArg (fun q => IsRelatedOnPart 𝒜 (X.floorPart.restr_map h i) (X.partLev i).cylPart true (X.floorPart.choice D₀ i) (S.D₀.pullL hc (IsLocallyConstant.const r) ha hu) (le_refl 2) 0 (X.floorPart.val i ⁻¹' X.B.special) 𝒱₁ (S.T.i.X.𝓕.domainVar.pull ε) (X.partLev i) (c.incl q) w) hX) ?_
  refine isRelatedOnPart_of_values _ _ _ _ _ _ _ _ _ _ _ _ (fun z => (hA z).trans ?_) k fun z hz => ?_
  · exact congrArg (fun v => ((S.T.i.X.𝓕.domainVar.pull ε).A v).val z) (v1.1.trans e1)
  · have hz1 : (X.partLev i).cylPart.val true z ∉ (X.floorPart.sys i).pts := fun h1 => hz ((pts_restr ((X.partLev i).cylPart.sat true)).2 h1)
    have hz3 : ε.φ z ∉ (endSystem δ S.T.i.X.hB).pts := fun h1 => hz ((hc.pts z).2 h1)
    have h2 := (map_add (𝒜.aP (emC X.L (X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val true z))))) (fullEv 0 (isMatched_mapBundle 𝒜 (X.floorPart.restr_map h i)) ((X.floorPart.choice D₀ i).fields 𝒜 (X.floorPart.restr_map h i)) (le_refl 2) ((X.partLev i).cylPart.val true z) (c.incl (x : X₁)).2) (k, 0)).trans (congrArg₂ (· + ·) (aP_fullEv 𝒜 (X.floorPart.restr_map h i) (le_refl 2) 0 (X.floorPart.choice D₀ i) (c.incl (x : X₁)).2 hz1) (aP_one 𝒜 _ k))
    refine tanG_injOn 𝒜 S.𝒜 ε hu hz (aP_fullEv 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true) (le_refl 2) 0 (S.D₀.pullL hc (IsLocallyConstant.const r) ha hu) w.2 hz) h2 ?_
    refine (e2 z hz).symm.trans (Eq.trans ?_ ((hv z hz ((congrArg (fun q => 𝒜.aP (emC X.L (X.B.u (X.floorPart.val i ((X.partLev i).cylPart.val true z)))) (q + (k, 0))) (hf z hz)).symm.trans (h2.trans (congrArg (· + (k, 0)) (hf z hz))))).trans (congrArg (fun q => tanG ε 𝒜 S.𝒜 S.T.i.X.B.u z (q + (k, 0))) (hf z hz).symm)))
    exact ((cvT S.T.i.X.N).symm_apply_apply _).symm.trans (congrArg (cvT S.T.i.X.N).symm (v1.2 _ hz3).symm)
end Curve
end Gen

open Building ChartTriv Perturbation SFT.Orientation
attribute [local instance 2000] completeSpace_kerLoops
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds ChartData.finParts

section Self
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {X Y : NodedSurface} {W : EndSystem X} (𝒜 𝒜' : Ambient J Φ) {u : X.S → Q} {u' : Y.S → Q} {e : X.Iso Y}

/-- For one embedding `tanG` is the identity on the tangent vectors. -/
theorem tanG_self (hu : ∀ z ∉ W.pts, u z = u' (e.φ z)) {y : X.S} (hy : y ∉ W.pts) {w : ℝ × (ι → ℝ)} (hw : 𝒜.aP (Φ (u y)) w = w) : tanG e 𝒜 𝒜' u' y w = w := by
  obtain ⟨v, hv⟩ := exists_aP 𝒜 (u y) w
  rw [hw] at hv
  rw [hv]
  exact tanG_apply 𝒜 𝒜' hu hy _ _
end Self

attribute [local instance] ChartData.nonempty_srf

section Parts

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q]
  {R : CRRep δ} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}
  {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝔠 : GermChart T 𝔉 hv hu M d d'} {𝔣 : GermFace 𝔠 hys hF} (𝔩 : GermFloors 𝔣) [IsEmpty (FloorNode T.i.X.B)] [∀ i, Unique {k // T.i.X.isUpper k = i}]
  [∀ i j, Fintype ((T.i.X.partLev i).cylPart.sys j).Γ] [∀ i, Nonempty ((T.i.X.partLev i).cylPart.surf true).S]

set_option maxHeartbeats 1600000 in
-- the types contain the data of the chart
/-- The values of a part of a tangent vector, as values in `ℝ × ℝ^{Fin N}`. -/
theorem GermFloors.parts_fullEv (e : (KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) (i : Bool) {z : ((T.i.X.partLev i).cylPart.surf true).S} (hz : z ∉ ((T.i.X.partLev i).cylPart.sys true).pts) :
    fullEv 0 (isMatched_mapBundle 𝔣.𝒜 (T.i.X.floorPart.restr_map 𝔠.map i)) ((T.i.X.floorPart.choice 𝔩.D₀ i).fields 𝔣.𝒜 (T.i.X.floorPart.restr_map 𝔠.map i)) (le_refl 2) ((T.i.X.partLev i).cylPart.val true z) (𝔩.parts e i).2 = (cvT T.i.X.N).symm (derMap T.i.X.𝓕.𝔅 T.i.X.L T.i.X.v₀ (T.i.X.floorPart.val i ((T.i.X.partLev i).cylPart.val true z)) (𝔣.C.tanB e).1.2.2) :=
  ((cvT T.i.X.N).symm_apply_apply _).symm.trans (congrArg (cvT T.i.X.N).symm (𝔩.parts_values e i fun h1 => hz ((pts_restr ((T.i.X.partLev i).cylPart.sat true)).2 ((pts_restr (T.i.X.floorPart.sat i)).2 h1))))

set_option maxHeartbeats 3200000 in
-- the types contain the data of the chart
/-- **The part of a tangent vector on a floor is read as `t`**, if `t` has its variation of the domain and its values. -/
theorem GermFloors.floorReadT_parts {y₀ : R.S.A.X.PObj.Level 1} {hy₀ : R.S.A.X.PObj.levelVal 1 y₀ ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hy₀) (i : Bool)
    {ε : ((T.i.X.partLev i).cylPart.surf true).Iso S.T.i.X.Srf} (hc : CompatOn ε ((T.i.X.partLev i).cylPart.sys true) (endSystem δ S.T.i.X.hB)) {r : ℝ}
    (ha : ∀ z ∉ ((T.i.X.partLev i).cylPart.sys true).pts, T.i.X.B.a (T.i.X.floorPart.val i ((T.i.X.partLev i).cylPart.val true z)) = S.T.i.X.B.a (ε.φ z) + (fun _ => r) z) (hu' : ∀ z ∉ ((T.i.X.partLev i).cylPart.sys true).pts, T.i.X.B.u (T.i.X.floorPart.val i ((T.i.X.partLev i).cylPart.val true z)) = S.T.i.X.B.u (ε.φ z))
    (p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 y₀)) (e : (KSrc T.i.X 𝔣.𝒜 𝔠.map) 0) (x₁ : PartKer 𝔩.D₀ 𝔩.𝒲 i (𝔩.b i)) (hx₁ : (𝔩.b i).incl (x₁ : 𝔩.Y i) = 𝔩.parts e i) (t : ↥p.T)
    (hex : ∃ x', S.FloorReadT (𝒪 := 𝔠.orb) 𝔣.𝒜 𝔠.map 𝔩.D₀ i (partVar 𝔩.pt 𝔩.div i) (pts_part T.i.X.floorPart pts_subset_markedB i) (𝔩.b i) hc ha hu' p x' t)
    (hA : ∀ z, (𝔩.𝒲.A e.2).val (T.i.X.floorPart.val i ((T.i.X.partLev i).cylPart.val true z)) = ((S.T.i.X.𝓕.domainVar.pull ε).A (show S.T.i.X.Sp 0 from ((p.transferT (S.T.centrePt S.T.mem hy₀) t).1)).2).val z) (k : ℝ)
    (hv' : ∀ z ∉ ((T.i.X.partLev i).cylPart.sys true).pts, 𝔣.𝒜.aP (emC T.i.X.L (T.i.X.B.u (T.i.X.floorPart.val i ((T.i.X.partLev i).cylPart.val true z)))) ((cvT T.i.X.N).symm (derMap T.i.X.𝓕.𝔅 T.i.X.L T.i.X.v₀ (T.i.X.floorPart.val i ((T.i.X.partLev i).cylPart.val true z)) (𝔣.C.tanB e).1.2.2) + (k, 0)) = (cvT T.i.X.N).symm (derMap T.i.X.𝓕.𝔅 T.i.X.L T.i.X.v₀ (T.i.X.floorPart.val i ((T.i.X.partLev i).cylPart.val true z)) (𝔣.C.tanB e).1.2.2) + (k, 0) →
      (cvT S.T.i.X.N).symm (derMap S.T.i.X.𝓕.𝔅 S.T.i.X.L S.T.i.X.v₀ (ε.φ z) (show S.T.i.X.Sp 0 from ((p.transferT (S.T.centrePt S.T.mem hy₀) t).1)).1.2.2) =
      tanG ε 𝔣.𝒜 S.𝒜 S.T.i.X.B.u z ((cvT T.i.X.N).symm (derMap T.i.X.𝓕.𝔅 T.i.X.L T.i.X.v₀ (T.i.X.floorPart.val i ((T.i.X.partLev i).cylPart.val true z)) (𝔣.C.tanB e).1.2.2) + (k, 0))) :
    S.FloorReadT (𝒪 := 𝔠.orb) 𝔣.𝒜 𝔠.map 𝔩.D₀ i (partVar 𝔩.pt 𝔩.div i) (pts_part T.i.X.floorPart pts_subset_markedB i) (𝔩.b i) hc ha hu' p x₁ t :=
  CentreSetup.floorReadT_of_values S 𝔣.𝒜 𝔠.map 𝔩.D₀ i _ _ (𝔩.b i) hc ha hu' p x₁ t hx₁ (f := fun z => (cvT T.i.X.N).symm (derMap T.i.X.𝓕.𝔅 T.i.X.L T.i.X.v₀ (T.i.X.floorPart.val i ((T.i.X.partLev i).cylPart.val true z)) (𝔣.C.tanB e).1.2.2)) (fun _ hz => 𝔩.parts_fullEv e i hz) hex (fun z => (𝔩.parts_var e i _).trans (hA z)) k hv'

end Parts

section PartVar
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q]
  {R : CRRep δ} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}


attribute [local instance] ChartData.nonempty_srf
section Part

variable {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup R x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) (b : 𝒥) [IsEmpty (FloorNode (F.𝔓.C b))]

/-- The derivative of the inclusion of the curves of a floor. -/
theorem tm_curve (X : ChartData δ) (i : Bool) (z : ((X.partLev i).cylPart.surf true).S) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z => X.floorPart.val i ((X.partLev i).cylPart.val true z)) z ∧ tm ((X.partLev i).cylPart.surf true) X.Srf (fun z => X.floorPart.val i ((X.partLev i).cylPart.val true z)) z = ContinuousLinearMap.id ℝ E2 := by
  have d1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ((X.partLev i).cylPart.val true) z := (contMDiff_subtype_val (n := ∞) z).mdifferentiableAt (by simp)
  have d2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (X.floorPart.val i) ((X.partLev i).cylPart.val true z) := (contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp)
  refine ⟨d2.comp z d1, ContinuousLinearMap.ext fun v => (tm_comp d2 d1 v).trans ?_⟩
  exact (congrArg (fun L : E2 →L[ℝ] E2 => L _) (mfderiv_opens_val (U := X.floorPart.U i) _)).trans (congrArg (fun L : E2 →L[ℝ] E2 => L v) (mfderiv_opens_val (U := (X.partLev i).cylPart.U true) z))

include G in
/-- **The variation of the domain of a part.** Let `ε` identify the curves of the floor `i` with the surface of the part `b`, inverse to the embedding of the part. Then `Dg(0)w` has over these curves the variation of `Dg_b(0)w`, taken back by `ε`. -/
theorem FaceSetup.part_var (w₁ : F.X.Var 0) {i : Bool} [Nonempty ((F.T.i.X.partLev i).cylPart.surf true).S] (ε : ((F.T.i.X.partLev i).cylPart.surf true).Iso (F.Tb b).i.X.Srf) (hpl : ∀ z, F.𝔓.e b (ε.φ z) = F.T.i.X.floorPart.val i ((F.T.i.X.partLev i).cylPart.val true z)) (z) :
    (F.T.i.X.𝓕.domainVar.A (scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w₁).2).val (F.T.i.X.floorPart.val i ((F.T.i.X.partLev i).cylPart.val true z)) =
      (((F.Tb b).i.X.𝓕.domainVar.pull ε).A (scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) 0 w₁).2).val z := by
  have hq := (exists_dgb G b w₁).2
  refine ContinuousLinearMap.ext fun v => ?_
  let A := F.T.i.X.𝓕.domainVar.A (scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w₁).2
  have hm : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (F.𝔓.e b) (ε.φ z) := (F.𝔓.hR b).emb.mdiff _
  have hε : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ε.φ z := (ε.φ.contMDiff z).mdifferentiableAt (by simp)
  have k1 : ∀ v, tm (NodedSurface.sigma (F.Xb b).Y) F.X.Srf (F.𝔓.e b) (ε.φ z) (ε.D z v) = v := fun v =>
    (tm_comp hm hε v).symm.trans ((congrArg (fun f => tm ((F.T.i.X.partLev i).cylPart.surf true) F.T.i.X.Srf f z v) (funext hpl)).trans (congrArg (fun L : E2 →L[ℝ] E2 => L v) (tm_curve F.T.i.X i z).2))
  have k2 := D_pullΩ ε ((F.Tb b).i.X.𝓕.domainVar.A (scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) 0 w₁).2) z v
  have k3 := (F.𝔮 b).domainVar_lam (scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w₁).2 (ε.φ z) (ε.D z v)
  refine Eq.trans ?_ (k1 _)
  refine Eq.trans ?_ (congrArg (tm (NodedSurface.sigma (F.Xb b).Y) F.X.Srf (F.𝔓.e b) (ε.φ z)) k2).symm
  refine Eq.trans ?_ ((congrArg (fun q => tm (NodedSurface.sigma (F.Xb b).Y) F.X.Srf (F.𝔓.e b) (ε.φ z) (((F.Xb b).𝓕.domainVar.A q).val (ε.φ z) (ε.D z v))) hq).trans k3).symm
  exact (congrArg₂ (fun y w => A.val y w) (hpl z) (k1 v)).symm


set_option maxHeartbeats 1600000 in
-- the types contain the data of the chart
include G in
/-- The values of the direction of a part, as values in `ℝ × ℝ^{Fin N}`. -/
theorem FaceSetup.part_val (w₁ : F.X.Var 0) : ∃ c : ℝ, ∀ {i : Bool} [Nonempty ((F.T.i.X.partLev i).cylPart.surf true).S] (ε : ((F.T.i.X.partLev i).cylPart.surf true).Iso (F.Tb b).i.X.Srf) (_ : ∀ z, F.𝔓.e b (ε.φ z) = F.T.i.X.floorPart.val i ((F.T.i.X.partLev i).cylPart.val true z)) (z), ε.φ z ∉ (F.𝔓.C b).punct →
    (cvT (F.Tb b).i.X.N).symm (derMap (F.Tb b).i.X.𝓕.𝔅 (F.Tb b).i.X.L (F.Tb b).i.X.v₀ (ε.φ z) (scDeriv (E := F.X.Var) (F := (F.Xb b).Sp) U (F.gb b) 0 w₁).1.2.2) =
      (cvT F.T.i.X.N).symm (derMap F.T.i.X.𝓕.𝔅 F.T.i.X.L F.T.i.X.v₀ (F.T.i.X.floorPart.val i ((F.T.i.X.partLev i).cylPart.val true z)) (scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w₁).1.2.2) + (c, 0) := by
  obtain ⟨c, hd⟩ := (exists_dgb G b w₁).1
  refine ⟨c, fun {i} _ ε hpl z hz => ?_⟩
  have h1 : (cvT F.X.N).symm ((c, 0) : ℝ × RN F.X.N) = (c, 0) := Prod.ext rfl (map_zero (crdN F.X.N))
  refine (congrArg (cvT F.X.N).symm (hd (ε.φ z) hz)).trans ((map_add (cvT F.X.N).symm _ _).trans (congrArg₂ (· + ·) ?_ h1))
  exact congrArg (fun y => (cvT F.X.N).symm (derMap F.X.𝓕.𝔅 F.X.L F.X.v₀ y (scDeriv (E := F.X.Var) (F := F.X.Sp) U F.X.var 0 w₁).1.2.2)) (hpl z)

end Part
end PartVar
end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/

run_cmd
  for n in ["cutSplit_incl", "floorReadT_of_values", "tanG_self", "parts_fullEv", "floorReadT_parts", "tm_curve", "part_var", "part_val"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
