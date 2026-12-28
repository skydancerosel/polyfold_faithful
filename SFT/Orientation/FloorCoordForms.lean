import SFT.Orientation.FloorCoordFormValues
import SFT.Orientation.GermPieces
import SFT.Orientation.KernelTerm

/-!
# The forms of the floors at a building, read at the objects of the floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4.

* `CentreSetup.IsReadK.eq`, **`CentreSetup.FloorReadK.unique`**: a form on a floor determines the vector of the fibre which is related to it.
* `ev_twoFloorsF_upp`, `ev_twoFloorsF_low`: the two components of a form at a building with two floors are its restrictions to the floors.
* **`FaceSetup.floorReadK_own`**: the form of a vector `k` of the fibre at a building, over the curves of a floor, is read in the chart of the floor as the restriction of `k` along the germ of the compatible charts.
* **`GermPieces.floorReadK_upp`**, **`GermPieces.floorReadK_low`**: the same for the upper and the lower floor of a setup and its own germ.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks CylEnd NodedSurface EndSystem EndBundle EndSystem.Partition ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q}

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

/-! ## 1. A form determines the vector -/

/-- Two forms on the surface of a chart are equal, if they have the same values along an isomorphism. -/
theorem ChartData.form_ext_iso {X : ChartData δ} [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)] {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {X₀ : NodedSurface} {W₀ : EndSystem X₀} {e : X₀.Iso X.Srf} (hc : CompatOn e W₀ (endSystem δ X.hB))
    {ζ ζ' : ((mapBundle 𝒜 h).sp 2 (le_refl 2)) 0} (H : ∀ z ∉ W₀.pts, ∀ v, evM 𝒜 h (e.φ z) ζ (e.D z v) = evM 𝒜 h (e.φ z) ζ' (e.D z v)) : ζ = ζ' := by
  refine ChartData.form_ext fun q hq t => ?_
  obtain ⟨z, rfl⟩ := e.φ.surjective q
  obtain ⟨v, rfl⟩ := (LinearMap.injective_iff_surjective (f := (e.D z : E2 →ₗ[ℝ] E2))).1 (e.D_injective z) t
  exact H z (fun h3 => hq ((hc.pts z).1 h3)) v

/-- Values of a form at equal points and vectors. -/
theorem ChartData.evM_move {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {ζ : ((mapBundle 𝒜 h).sp 2 (le_refl 2)) 0} {y y' : X.Srf.S} {v v' : E2} (e : y = y') (e' : v = v') {w : ℝ × E}
    (H : evM 𝒜 h y ζ v = (w.1, tanMap E (emC X.L) (X.B.u y) w.2)) : evM 𝒜 h y' ζ v' = (w.1, tanMap E (emC X.L) (X.B.u y') w.2) := by
  subst e e'; exact H

section Unique

variable {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {y₀ : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 y₀ ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hys)
  {X₀ : NodedSurface} {W₀ : EndSystem X₀} [Fintype W₀.Γ] {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {a₀ : X₀.S → ℝ} {u₀ : X₀.S → Q} (h₀ : W₀.IsSmoothCylMap J.Jtilde a₀ u₀)
  {e : X₀.Iso S.T.i.X.Srf} (hc : CompatOn e W₀ (endSystem δ S.T.i.X.hB)) {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 y₀)}

include hc in
/-- **Vectors which are related to forms with the same values are equal.** -/
theorem CentreSetup.IsReadK.eq {k k' : ↥p.K} {g g' : ((mapBundle 𝒜 h₀).sp 2 (le_refl 2)) 0} (h1 : S.IsReadK 𝒜 h₀ e p k g) (h2 : S.IsReadK 𝒜 h₀ e p k' g') (hg : ∀ z ∉ W₀.pts, ∀ v, (mapBundle 𝒜 h₀).ev (le_refl 2) 0 z g v = (mapBundle 𝒜 h₀).ev (le_refl 2) 0 z g' v) : k = k' :=
  (readK p (p' := S.T.centrePt S.T.mem hys) (S.M.fibre.trans (ContinuousLinearEquiv.refl ℝ _))).injective (ChartData.form_ext_iso hc fun z hz v =>
    (h1 z hz v).trans ((congrArg (tanG e 𝒜 S.𝒜 S.T.i.X.B.u z) (hg z hz v)).trans (h2 z hz v).symm))

/-- The map `tanG` for the values of one vector `w`. -/
theorem CentreSetup.read_values {z : X₀.S} {v : E2} {w : ℝ × E} {q : Q} (hq : q = S.T.i.X.B.u (e.φ z)) {ζ : ((mapBundle S.𝒜 S.h).sp 2 (le_refl 2)) 0} {g : ((mapBundle 𝒜 h₀).sp 2 (le_refl 2)) 0}
    (e4 : (mapBundle S.𝒜 S.h).ev (le_refl 2) 0 (e.φ z) ζ (e.D z v) = (w.1, tanMap E (emC S.T.i.X.L) (S.T.i.X.B.u (e.φ z)) w.2)) (e5 : (mapBundle 𝒜 h₀).ev (le_refl 2) 0 z g v = (w.1, tanMap E Φ q w.2)) :
    (mapBundle S.𝒜 S.h).ev (le_refl 2) 0 (e.φ z) ζ (e.D z v) = tanG e 𝒜 S.𝒜 S.T.i.X.B.u z ((mapBundle 𝒜 h₀).ev (le_refl 2) 0 z g v) := by
  subst hq
  exact e4.trans ((tanG_apply' 𝒜 S.𝒜 z w.1 w.2).symm.trans (congrArg (tanG e 𝒜 S.𝒜 S.T.i.X.B.u z) e5.symm))

end Unique

/-- **A form on a part determines the vector of the fibre** which is related to it by `FloorReadK`. -/
theorem CentreSetup.FloorReadK.unique {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {y₀ : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 y₀ ∈ R.S.A.X.PObj.smoothSet} {S : CentreSetup R 𝔉 bp hys}
    [∀ i, Fintype (X.floorPart.sys i).Γ] {i : Bool} [∀ j, Fintype ((X.partLev i).cylPart.sys j).Γ] {ε : ((X.partLev i).cylPart.surf true).Iso S.T.i.X.Srf} (hc : CompatOn ε ((X.partLev i).cylPart.sys true) (endSystem δ S.T.i.X.hB)) {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 y₀)}
    {f : ((mapBundle 𝒜 (X.floorPart.restr_map h i)).sp 2 (le_refl 2)) 0} {k k' : ↥p.K} (h1 : S.FloorReadK 𝒜 h i ε p f k) (h2 : S.FloorReadK 𝒜 h i ε p f k') : k = k' :=
  Exists.elim h1 fun _ a => Exists.elim h2 fun _ b => CentreSetup.IsReadK.eq S 𝒜 _ hc a.2 b.2 fun z hz v => (a.1 z hz v).trans (b.1 z hz v).symm

/-! ## 2. The restriction to a floor in the coordinates of the pairs of forms -/

section Two

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} [∀ i, Fintype (X.floorPart.sys i).Γ]

/-- The forms at a building with two floors, restricted to the upper floor. -/
theorem ev_twoFloorsF_upp (η : ((mapBundle 𝒜 h).sp 2 (le_refl 2)) 0) (z : (X.floorPart.surf true).S) : (mapBundle 𝒜 (X.floorPart.restr_map h true)).ev (le_refl 2) 0 z (twoFloorsF 𝒜 h η).2.1 = (mapBundle 𝒜 h).ev (le_refl 2) 0 (X.floorPart.val true z) η :=
  ((isSplit_map 𝒜 h X.floorPart).formS_apply (le_refl 2) (m := 0) (boolE (fun i => ((mapBundle 𝒜 (X.floorPart.restr_map h i)).sp 2 (le_refl 2)) 0) (twoPartsForm (𝒜 := 𝒜) (h := h) η)) true z).symm.trans
    (congrArg ((mapBundle 𝒜 h).ev (le_refl 2) 0 (X.floorPart.val true z)) (((isSplit_map 𝒜 h X.floorPart).formU (le_refl 2) 0).apply_symm_apply η))

/-- The forms at a building with two floors, restricted to the lower floor. -/
theorem ev_twoFloorsF_low (η : ((mapBundle 𝒜 h).sp 2 (le_refl 2)) 0) (z : (X.floorPart.surf false).S) : (mapBundle 𝒜 (X.floorPart.restr_map h false)).ev (le_refl 2) 0 z (twoFloorsF 𝒜 h η).2.2 = (mapBundle 𝒜 h).ev (le_refl 2) 0 (X.floorPart.val false z) η :=
  ((isSplit_map 𝒜 h X.floorPart).formS_apply (le_refl 2) (m := 0) (boolE (fun i => ((mapBundle 𝒜 (X.floorPart.restr_map h i)).sp 2 (le_refl 2)) 0) (twoPartsForm (𝒜 := 𝒜) (h := h) η)) false z).symm.trans
    (congrArg ((mapBundle 𝒜 h).ev (le_refl 2) 0 (X.floorPart.val false z)) (((isSplit_map 𝒜 h X.floorPart).formU (le_refl 2) 0).apply_symm_apply η))

/-- The restriction of a form over a part to the curves of the part. -/
theorem exists_curveForm (i : Bool) [∀ j, Fintype ((X.partLev i).cylPart.sys j).Γ] (f : ((mapBundle 𝒜 (X.floorPart.restr_map h i)).sp 2 (le_refl 2)) 0) :
    ∃ g : ((mapBundle 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true)).sp 2 (le_refl 2)) 0, ∀ z, (mapBundle 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) true)).ev (le_refl 2) 0 z g = (mapBundle 𝒜 (X.floorPart.restr_map h i)).ev (le_refl 2) 0 ((X.partLev i).cylPart.val true z) f :=
  let σ := isSplit_map 𝒜 (X.floorPart.restr_map h i) (X.partLev i).cylPart
  ⟨((σ.formU (le_refl 2) 0).symm f).1, fun z => (σ.formS_apply (le_refl 2) (m := 0) (boolE (fun j => ((mapBundle 𝒜 ((X.partLev i).cylPart.restr_map (X.floorPart.restr_map h i) j)).sp 2 (le_refl 2)) 0) ((σ.formU (le_refl 2) 0).symm f)) true z).symm.trans
    (congrArg ((mapBundle 𝒜 (X.floorPart.restr_map h i)).ev (le_refl 2) 0 ((X.partLev i).cylPart.val true z)) ((σ.formU (le_refl 2) 0).apply_symm_apply f))⟩

end Two

/-! ## 3. The restriction of a vector to a part is the vector which is read on the curves -/

namespace FaceSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} {F : FaceSetup a x 𝒥} {hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet} (b : 𝒥) {hyb : a.S.A.X.PObj.levelVal 1 (F.xb b) ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hyb)
  {Φ₀ : Building.Iso ((F.Tb b).i.X.glued (F.Tb b).i.X.center (F.Tb b).i.X.center_mem) (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem)}
  {𝒜 : Ambient J (emC F.T.i.X.L)} {h : (endSystem δ F.T.i.X.hB).IsSmoothCylMap J.Jtilde F.T.i.X.B.a F.T.i.X.B.u} {C : SecCoord F.T.i.X 𝒜 h} {Fc : FibreChange C} {𝒱₀ : Set (F.T.i.X.Sp 0)} {𝒰 : Set ((KSrc F.T.i.X 𝒜 h) 0)}
  (Fch : FaceChart C Fc F.T.i.D 𝒱₀ 𝒰) (hV : ∀ p : F.T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ F.T.V') (hc : (F.T.pt (a.S.A.X.PObj.levelVal 1 x)).1 = F.T.i.X.center) [IsEmpty (FloorNode F.T.i.X.B)]
  [IsEmpty (Fin (F.Tb b).i.X.B.top)] [IsEmpty (FloorNode (F.Tb b).i.X.B)] [IsEmpty (IfacePair (F.Tb b).i.X.B)]

section Curves

variable {X₀ : NodedSurface} {W₀ : EndSystem X₀} [Fintype W₀.Γ] {κ : X₀.S → F.X.Srf.S} {a₀ : X₀.S → ℝ} {u₀ : X₀.S → Q} (h₀ : W₀.IsSmoothCylMap J.Jtilde a₀ u₀) {ε : X₀.Iso S.T.i.X.Srf} (hcε : CompatOn ε W₀ (endSystem δ S.T.i.X.hB))
  (hκ : ∀ z v, tm X₀ F.X.Srf κ z v = v) (hκp : ∀ z ∉ W₀.pts, κ z ∉ (endSystem δ F.X.hB).pts) (hε : ∀ (y : (F.Xb b).Srf.S) z, ε.φ z = (isoAt Φ₀).φ.φ y → F.𝔓.e b y = κ z) (hu : ∀ z ∉ W₀.pts, F.X.B.u (κ z) = S.T.i.X.B.u (ε.φ z))

include hκ hε in
/-- The points and the vectors which correspond to each other. -/
theorem exists_corr (z : X₀.S) (v : E2) : ∃ (y : (F.Xb b).Srf.S) (v' : E2), (isoAt Φ₀).φ.φ y = ε.φ z ∧ (isoAt Φ₀).φ.D y v' = ε.D z v ∧ F.𝔓.e b y = κ z ∧ tm _ _ (F.𝔓.e b) y v' = v := by
  let j := ε.trans (isoAt Φ₀).φ.symm
  have hj : ∀ z, (isoAt Φ₀).φ.φ (j.φ z) = ε.φ z := fun z => (isoAt Φ₀).φ.φ_symm_apply _
  have hq : ∀ z, F.𝔓.e b (j.φ z) = κ z := fun z => hε _ z (hj z).symm
  refine ⟨j.φ z, j.D z v, hj z, ?_, hq z, ?_⟩
  · have h1 := NodedSurface.Iso.D_trans j (isoAt Φ₀).φ z
    rw [show j.trans (isoAt Φ₀).φ = ε from NodedSurface.Iso.ext hj] at h1
    exact (DFunLike.congr_fun h1 v).symm
  · have h1 := (F.𝔓.hR b).emb.tm_comp (isEmb_iso j) z v
    rw [show (fun z => F.𝔓.e b (j.φ z)) = κ from funext hq] at h1
    exact h1.symm.trans (hκ z v)

include hcε hκ hκp hε hu in
set_option maxHeartbeats 400000 in
/-- **The values of a vector `k` of the fibre at the building along the curves `κ` of a floor are read as the restriction `k_b` of `k` to the part `b`.** Here `ε` identifies the curves with the surface of the chart `S` centred at the object of the part, over the embedding of the part (`hε`). -/
theorem isReadK_part (hΦ : S.IsUnitAt (F.Tb b) Φ₀) (k : ↥(F.T.centrePt F.T.mem hys).K) (kb : ↥((F.Tb b).centrePt (F.Tb b).mem hyb).K)
    (hk : (show (F.Xb b).Fm 0 from (kb.1 : ((F.Tb b).centrePt (F.Tb b).mem hyb).c.F 0)) = F.resb b 0 (show F.X.Fm 0 from (k.1 : (F.T.centrePt F.T.mem hys).c.F 0)))
    {g : ((mapBundle 𝒜 h₀).sp 2 (le_refl 2)) 0} (hg : ∀ z, (mapBundle 𝒜 h₀).ev (le_refl 2) 0 z g = (mapBundle 𝒜 h).ev (le_refl 2) 0 (κ z) (ChartTriv.fibX Fch hV hc hys k))
    {p : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 (F.xb b))} (k' : ↥p.K) (hk' : p.transferK (S.T.centrePt S.T.mem hyb) k' = ((F.Tb b).centrePt (F.Tb b).mem hyb).transferK (S.T.centrePt S.T.mem hyb) kb) :
    S.IsReadK 𝒜 h₀ ε p k' g := fun z hz v => by
  refine Exists.elim (exists_corr b S hκ hε z v) fun y q => Exists.elim q fun v' q => ?_
  have hy2 := hκp z hz
  have hy1 : y ∉ (endSystem δ (F.Xb b).hB).pts := fun h1 => hz ((hcε.pts z).2 (q.1 ▸ ((compatOn_iso (isoAt Φ₀)).pts _).1 h1))
  refine Exists.elim (value_part b S Fch hV hc hΦ k kb hk (y := y) hy1 (fun h1 => hy2 (q.2.2.1 ▸ h1)) v') fun w e => ?_
  have e1 := ChartData.evM_move (X := F.T.i.X) (𝒜 := 𝒜) (h := h) q.2.2.1 q.2.2.2 e.1
  have e2 := ChartData.evM_move (X := S.T.i.X) (𝒜 := S.𝒜) (h := S.h) q.1 q.2.1 e.2
  have e3 : readK p (p' := S.T.centrePt S.T.mem hyb) (S.M.fibre.trans (ContinuousLinearEquiv.refl ℝ _)) k' = S.M.fibre (((F.Tb b).centrePt (F.Tb b).mem hyb).transferK (S.T.centrePt S.T.mem hyb) kb) := congrArg S.M.fibre hk'
  have e4 := (congrArg (fun ζ => evM S.𝒜 S.h (ε.φ z) ζ (ε.D z v)) e3).trans e2
  have e5 := (DFunLike.congr_fun (hg z) v).trans e1
  exact S.read_values 𝒜 h₀ (hu z hz) e4 e5

end Curves

end FaceSetup

/-! ## 4. The own germ -/

/-- The chart of `S` and the chart `T` are the same: the identity of the centre is the identity of the object. -/
theorem CentreSetup.isUnitAt_withT {y₀ : a.S.A.Obj} {hys : y₀ ∈ a.S.A.X.PObj.smoothSet} (S₀ : CentreSetup a 𝔉 bp hys) {T : ChartTriv a y₀} (hT : S₀.T = T) : (S₀.withT hT).IsUnitAt T (Building.Iso.refl _) := by
  have h1 : T.ψ y₀ = ⟨⟨T.i.X.center, T.i.X.center_mem⟩⟩ := ULift.down_injective (Subtype.ext (S₀.withT hT).centred)
  have h2 : ∀ q : T.i.X.Space, q = ⟨⟨T.i.X.center, T.i.X.center_mem⟩⟩ → transOf T.i.full T.i.full q q (Building.Iso.refl _) = transOf T.i.full T.i.full ⟨⟨T.i.X.center, T.i.X.center_mem⟩⟩ ⟨⟨T.i.X.center, T.i.X.center_mem⟩⟩ (Building.Iso.refl _) := by
    rintro _ rfl; rfl
  exact (congrArg (transOf T.i.full T.i.full (T.ψ y₀) (T.ψ y₀)) (ChartTriv.morIso_unit (T := T) T.mem)).trans (h2 _ h1)

theorem ChartData.isoAt_refl (X : ChartData δ) (y : X.Srf.S) : (isoAt (X := X) (X' := X) (Building.Iso.refl _)).φ.φ y = y := (isoAt_eq_iff _).2 rfl

namespace FaceSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} {F : FaceSetup a x 𝒥} {hys : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet} {hyb : ∀ b, a.S.A.X.PObj.levelVal 1 (F.xb b) ∈ a.S.A.X.PObj.smoothSet}
  {U : Set (F.X.Var 0)} {G : F.GermDom U} {ι : Type} [Fintype ι] {Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ)}
  {u₀ : F.X.Var 0} {hu₀ : u₀ ∈ U} {h₀ : u₀ ∈ F.X.Var.smooth} {hx : a.S.A.X.PObj.levelVal 1 x = (F.germ G Λ).pt u₀} {hxb : ∀ b, a.S.A.X.PObj.levelVal 1 (F.xb b) = (F.germ G Λ).ptb b u₀}
  {f₀ : a.S.A.Obj → a.S.A.W} {𝔥 : PartGerm a.S.A f₀ x F.xb fun _ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι} (e : 𝔥.toVarGerm = F.germShift G Λ hu₀ h₀ hx hxb)

omit e in
set_option maxHeartbeats 400000 in
theorem shift_res {𝔤 : VarGerm a.S.A x F.xb fun _ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι} (e : 𝔤 = F.germShift G Λ hu₀ h₀ hx hxb) (b : 𝒥) (k : ↥(𝔤.point hys).K) (kb : ↥(𝔤.pointb hyb b).K) (hk : kb.1 = 𝔤.n b 0 k.1) :
    (show (F.Xb b).Fm 0 from (((𝔤.pointb hyb b).transferK ((F.Tb b).centrePt (F.Tb b).mem (hyb b)) kb).1 : ((F.Tb b).centrePt (F.Tb b).mem (hyb b)).c.F 0)) =
      F.resb b 0 (show F.X.Fm 0 from (((𝔤.point hys).transferK (F.T.centrePt F.T.mem hys) k).1 : (F.T.centrePt F.T.mem hys).c.F 0)) := by
  subst e
  refine Exists.elim (((F.germShift G Λ hu₀ h₀ hx hxb).point hys).exists_vec k.2) fun w hw => Exists.elim (((F.germShift G Λ hu₀ h₀ hx hxb).pointb hyb b).exists_vec kb.2) fun w' hw' => ?_
  have e1 := transferK_of_fibre ((F.germShift G Λ hu₀ h₀ hx hxb).point hys) (F.T.centrePt F.T.mem hys) hw.1 hw.2
  have e2 := transferK_of_fibre ((F.germShift G Λ hu₀ h₀ hx hxb).pointb hyb b) ((F.Tb b).centrePt (F.Tb b).mem (hyb b)) hw'.1 hw'.2
  have e3 : (show F.X.Fm 0 from (F.T.chart w).2) = (show F.X.Fm 0 from k.1) := hw.2
  have e4 : (show (F.Xb b).Fm 0 from ((F.Tb b).chart w').2) = (show (F.Xb b).Fm 0 from kb.1) := hw'.2
  have e5 : (show (F.Xb b).Fm 0 from kb.1) = F.resb b 0 (show F.X.Fm 0 from k.1) := hk
  exact e2.symm.trans (e4.trans (e5.trans (congrArg (F.resb b 0) (e3.symm.trans e1))))

include e in
/-- The restriction to a part along the germ, in the charts of the setup. -/
theorem own_res (b : 𝒥) (k : ↥(𝔥.point hys).K) :
    (show (F.Xb b).Fm 0 from (((𝔥.pointb hyb b).transferK ((F.Tb b).centrePt (F.Tb b).mem (hyb b)) (𝔥.res hys hyb b k)).1 : ((F.Tb b).centrePt (F.Tb b).mem (hyb b)).c.F 0)) =
      F.resb b 0 (show F.X.Fm 0 from (((𝔥.point hys).transferK (F.T.centrePt F.T.mem hys) k).1 : (F.T.centrePt F.T.mem hys).c.F 0)) := shift_res e b k _ rfl

variable {𝒜 : Ambient J (emC F.T.i.X.L)} {h : (endSystem δ F.T.i.X.hB).IsSmoothCylMap J.Jtilde F.T.i.X.B.a F.T.i.X.B.u} {C : SecCoord F.T.i.X 𝒜 h} {Fc : FibreChange C} {𝒱₀ : Set (F.T.i.X.Sp 0)} {𝒰 : Set ((KSrc F.T.i.X 𝒜 h) 0)}
  (Fch : FaceChart C Fc F.T.i.D 𝒱₀ 𝒰) (hV : ∀ p : F.T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ F.T.V') (hc : (F.T.pt (a.S.A.X.PObj.levelVal 1 x)).1 = F.T.i.X.center) [IsEmpty (FloorNode F.T.i.X.B)]
  [∀ i, Fintype (F.T.i.X.floorPart.sys i).Γ] {i : Bool} [∀ j, Fintype ((F.T.i.X.partLev i).cylPart.sys j).Γ]

include e in
set_option maxHeartbeats 400000 in
/-- **The form of a vector `k` of the fibre at the building over the curves of a floor is read as the restriction of `k` to the part**, for the own germ of the setup. `S₀` is a choice at the object of the part in the chart of the setup, `ε` identifies the curves of the floor `i` with the surface of the part and is inverse to the embedding of the part (`hε`), and `f` has the values of the form of `k` over the floor `i`. -/
theorem floorReadK_own (b : 𝒥) (S₀ : CentreSetup a 𝔉 bp (hyb b)) (hT : S₀.T = F.Tb b) {ε : ((F.T.i.X.partLev i).cylPart.surf true).Iso (S₀.withT hT).T.i.X.Srf} (hcε : CompatOn ε ((F.T.i.X.partLev i).cylPart.sys true) (endSystem δ (S₀.withT hT).T.i.X.hB))
    (hε : ∀ z, F.𝔓.e b (ε.φ z) = F.T.i.X.floorPart.val i ((F.T.i.X.partLev i).cylPart.val true z))
    (k : ↥(𝔥.point hys).K) {f : ((mapBundle 𝒜 (F.T.i.X.floorPart.restr_map h i)).sp 2 (le_refl 2)) 0}
    (hf : ∀ z, (mapBundle 𝒜 (F.T.i.X.floorPart.restr_map h i)).ev (le_refl 2) 0 z f = (mapBundle 𝒜 h).ev (le_refl 2) 0 (F.T.i.X.floorPart.val i z) (ChartTriv.fibX Fch hV hc hys ((𝔥.point hys).transferK (F.T.centrePt F.T.mem hys) k))) :
    (S₀.withT hT).FloorReadK 𝒜 h i ε (𝔥.pointb hyb b) f (𝔥.res hys hyb b k) := by
  have i1 : IsEmpty (Fin (F.Tb b).i.X.B.top) := (S₀.withT hT).top
  have i2 : IsEmpty (FloorNode (F.Tb b).i.X.B) := (S₀.withT hT).node
  have i3 : IsEmpty (IfacePair (F.Tb b).i.X.B) := (S₀.withT hT).iface
  have hu : ∀ z ∉ ((F.T.i.X.partLev i).cylPart.sys true).pts, F.T.i.X.B.u (F.T.i.X.floorPart.val i ((F.T.i.X.partLev i).cylPart.val true z)) = (S₀.withT hT).T.i.X.B.u (ε.φ z) := fun z _ => (congrArg F.X.B.u (hε z)).symm.trans ((F.𝔓.hR b).u (ε.φ z)).symm
  refine Exists.elim (exists_curveForm (X := F.T.i.X) (h := h) i f) fun g hg => ⟨g, fun z _ v => DFunLike.congr_fun (hg z) v, ?_⟩
  exact isReadK_part (hys := hys) b (S₀.withT hT) Fch hV hc _ (κ := fun z => F.T.i.X.floorPart.val i ((F.T.i.X.partLev i).cylPart.val true z)) hcε (isPartOf_curves (J := J) F.T.i.X i).tm
    (fun z hz h1 => hz ((pts_restr ((F.T.i.X.partLev i).cylPart.sat true)).2 ((pts_restr (F.T.i.X.floorPart.sat i)).2 h1)))
    (fun y z h1 => (congrArg (F.𝔓.e b) (h1.trans (ChartData.isoAt_refl (F.Tb b).i.X y)).symm).trans (hε z)) hu (S₀.isUnitAt_withT hT) _ _ (own_res e b k) (fun z => (hg z).trans (hf _)) _
    ((𝔥.pointb hyb b).transferK_trans_apply ((F.Tb b).centrePt (F.Tb b).mem (hyb b)) ((S₀.withT hT).T.centrePt (S₀.withT hT).T.mem (hyb b)) (𝔥.res hys hyb b k)).symm

end FaceSetup

/-! ## 5. The two floors of a setup -/

section Setup

attribute [local instance] ChartData.finParts

variable {R : CRRep δ} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {𝔰 : GermSetup x 𝔉 hv hu M d d'}
  (𝔭 : GermPieces 𝔰) {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} (𝔣 : GermFace 𝔰.𝔠 hys hF) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (𝔰.F.xb b) ∈ R.S.A.X.PObj.smoothSet) (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : IsSection R.S.A.P R.F)
  [∀ i j, Fintype ((𝔰.F.T.i.X.partLev i).cylPart.sys j).Γ]

/-- **The upper floor**: for every vector `k` of the fibre at the building the form over the curves of the upper floor is read, in the chart of `S_u`, as the restriction of `k` along the own germ. -/
theorem GermPieces.floorReadK_upp {ε : ((𝔰.F.T.i.X.partLev true).cylPart.surf true).Iso 𝔭.Su.T.i.X.Srf} (hc : CompatOn ε ((𝔰.F.T.i.X.partLev true).cylPart.sys true) (endSystem δ 𝔭.Su.T.i.X.hB))
    (he : ∀ z, 𝔰.F.𝔓.e 𝔰.bu (ε.φ z) = 𝔰.F.T.i.X.floorPart.val true ((𝔰.F.T.i.X.partLev true).cylPart.val true z)) (k : ↥((𝔰.own ha hs).point hys).K) :
    𝔭.Su.FloorReadK 𝔣.𝒜 𝔰.𝔠.map true ε ((𝔰.own ha hs).pointb hyb 𝔰.bu) (twoFloorsF 𝔣.𝒜 𝔰.𝔠.map (𝔣.tF ((𝔰.own ha hs).point hys) k)).2.1 ((𝔰.own ha hs).res hys hyb 𝔰.bu k) :=
by
  have key := FaceSetup.floorReadK_own (𝔰.own_toVarGerm ha hs) 𝔣.Fch 𝔣.hV 𝔰.𝔠.centred 𝔰.bu 𝔭.Su₀ 𝔭.Tu hc he k fun z => ev_twoFloorsF_upp _ z
  kernel_app key

/-- **The lower floor.** -/
theorem GermPieces.floorReadK_low {ε : ((𝔰.F.T.i.X.partLev false).cylPart.surf true).Iso 𝔭.Sv.T.i.X.Srf} (hc : CompatOn ε ((𝔰.F.T.i.X.partLev false).cylPart.sys true) (endSystem δ 𝔭.Sv.T.i.X.hB))
    (he : ∀ z, 𝔰.F.𝔓.e 𝔰.bv (ε.φ z) = 𝔰.F.T.i.X.floorPart.val false ((𝔰.F.T.i.X.partLev false).cylPart.val true z)) (k : ↥((𝔰.own ha hs).point hys).K) :
    𝔭.Sv.FloorReadK 𝔣.𝒜 𝔰.𝔠.map false ε ((𝔰.own ha hs).pointb hyb 𝔰.bv) (twoFloorsF 𝔣.𝒜 𝔰.𝔠.map (𝔣.tF ((𝔰.own ha hs).point hys) k)).2.2 ((𝔰.own ha hs).res hys hyb 𝔰.bv k) :=
by
  have key := FaceSetup.floorReadK_own (𝔰.own_toVarGerm ha hs) 𝔣.Fch 𝔣.hV 𝔰.𝔠.centred 𝔰.bv 𝔭.Sv₀ 𝔭.Tv hc he k fun z => ev_twoFloorsF_low _ z
  kernel_app key

end Setup

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/

run_cmd
  for n in ["form_ext_iso", "evM_move", "eq", "read_values", "unique", "ev_twoFloorsF_upp", "ev_twoFloorsF_low", "exists_curveForm", "exists_corr", "isReadK_part", "isUnitAt_withT", "isoAt_refl", "shift_res", "own_res", "floorReadK_own", "floorReadK_upp", "floorReadK_low"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
