import SFT.Orientation.GluedLine
import SFT.Orientation.BreakCorr
import SFT.Orientation.FaceRead
import SFT.Orientation.FloorPath

/-!
# The tangent vectors at a point near a face, in the parameters of the chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3–18.4; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

Let `T` be a chart centred at a building with several floors and `y` an object near the centre. The tangent space at `y` is parametrized by the retract in the space of the parameters `((r, a, h), v)`, where `h` are the sections at the centre with their constants at the ends.

* `clm_scDeriv_of_affine`: if a linear reading of an sc-smooth map is affine, then its derivative is the linear part.
* **`ChartTriv.spOf_faceTan`**: the tangent vector at `y` which corresponds to `w` is the derivative of the parametrization in the direction `w`.
* **`FaceChart.scDeriv_par_r`**, **`FaceChart.scDeriv_par_v`**: this derivative has the same components `ṙ` and the same variation of the domain as `w`.
* `FaceChart.dr_r`, `FaceChart.dr_v`: the derivative of the retraction does not change them either.
* **`CentreSetup.dtrG_face`**, `CentreSetup.dtrG_face_r`, `CentreSetup.dtrG_face_v`: the same for the direction at `y` in a chart centred at `y`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building Polyfold.SBLocalization

/-- **The derivative of a linear reading.** If `Λ (f q) = c + M q` for all `q` in the domain `U` of an sc¹-map `f`, then `Λ (Df(z) w) = M w` for all `w` in the level `0`. -/
theorem clm_scDeriv_of_affine {E F : ScBanach} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {U : Set (E 0)} (hU : IsScDomain E U) {f : E 0 → F 0} (hf : IsSc1 U f) (Λ : F 0 →L[ℝ] Z) (M : E 0 →L[ℝ] Z) (c : Z) (h : ∀ q ∈ U, Λ (f q) = c + M q) {z : E 1} (hz : E.toBase 1 z ∈ U) (w : E 0) :
    Λ (scDeriv U f z w) = M w := by
  have hz' : z ∈ E.lvlSet U 1 := hz
  have h1 : HasFDerivWithinAt (fun x : E 1 => c + M (E.toBase 1 x)) (Λ.comp ((scDeriv U f z).comp (E.toBase 1))) (E.lvlSet U 1) z :=
    (Λ.hasFDerivAt.comp_hasFDerivWithinAt z (hf.isSc1With_scDeriv.hasFDerivWithinAt z hz')).congr (fun x hx => (h _ hx).symm) (h _ hz').symm
  have h2 : HasFDerivWithinAt (fun x : E 1 => c + M (E.toBase 1 x)) (M.comp (E.toBase 1)) (E.lvlSet U 1) z := ((M.comp (E.toBase 1)).hasFDerivWithinAt).const_add c
  have h3 := (hU.uniqueDiffWithinAt 1 z hz').eq h1 h2
  exact congrFun ((E.denseRange_inclK 0 1).equalizer (Λ.continuous.comp (scDeriv U f z).continuous) M.continuous (funext fun x => DFunLike.congr_fun h3 x)) w

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}

attribute [local instance] fintypeFreeX

/-! ## 1. The components of the derivative of the parametrization -/

namespace FaceChart

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰)
  {v : (KSrc X 𝒜 h) 1} (hv : (KSrc X 𝒜 h).toBase 1 v ∈ trU Fch.r) (w : (KSrc X 𝒜 h) 0)

/-- The domain in the centred coordinates. -/
theorem isScDomain_trU : IsScDomain (KSrc X 𝒜 h) (trU Fch.r) := (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen.isScDomain

include hv in
/-- **The components `ṙ` do not change.** -/
theorem scDeriv_par_r : (scDeriv (E := KSrc X 𝒜 h) (F := X.Sp) (trU Fch.r) Fch.par v w).1.1 = w.1.1 :=
  clm_scDeriv_of_affine Fch.isScDomain_trU Fch.smooth_par.isSc1 ((ContinuousLinearMap.fst ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (ZSp δ X.hB X.N) 0)) ∘L (ContinuousLinearMap.fst ℝ ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × (ZSp δ X.hB X.N) 0) X.𝓕.DefPar))
    ((ContinuousLinearMap.fst ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0)) ∘L (ContinuousLinearMap.fst ℝ ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0) X.𝓕.DefPar)) (kcen X 𝒜 h).1.1
    (fun q _ => by change (C.fwd (inclK (Fch.r (kcen X 𝒜 h + q)))).1.1 = _; rw [Fch.eq_kfix]; rfl) hv w

include hv in
/-- **The variations of the domain do not change.** -/
theorem scDeriv_par_v : (scDeriv (E := KSrc X 𝒜 h) (F := X.Sp) (trU Fch.r) Fch.par v w).2 = w.2 :=
  clm_scDeriv_of_affine Fch.isScDomain_trU Fch.smooth_par.isSc1 (ContinuousLinearMap.snd ℝ ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × (ZSp δ X.hB X.N) 0) X.𝓕.DefPar)
    (ContinuousLinearMap.snd ℝ ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0) X.𝓕.DefPar) (kcen X 𝒜 h).2
    (fun q _ => by change (C.fwd (inclK (Fch.r (kcen X 𝒜 h + q)))).2 = _; rw [Fch.eq_kfix]; rfl) hv w

include hv in
/-- The derivative of the retraction does not change the components `ṙ`. -/
theorem dr_r : (scDeriv (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) (trU Fch.r) (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem) v w).1.1 = w.1.1 :=
  clm_scDeriv_of_affine Fch.isScDomain_trU (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).isScSmooth.isSc1 ((ContinuousLinearMap.fst ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0)) ∘L (ContinuousLinearMap.fst ℝ ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0) X.𝓕.DefPar))
    ((ContinuousLinearMap.fst ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0)) ∘L (ContinuousLinearMap.fst ℝ ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0) X.𝓕.DefPar)) 0
    (fun q _ => by
      change (Fch.r (kcen X 𝒜 h + q) - kcen X 𝒜 h).1.1 = _
      rw [Fch.eq_kfix, zero_add]
      exact add_sub_cancel_left (kcen X 𝒜 h).1.1 q.1.1) hv w

include hv in
/-- The derivative of the retraction does not change the variation of the domain. -/
theorem dr_v : (scDeriv (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) (trU Fch.r) (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem) v w).2 = w.2 :=
  clm_scDeriv_of_affine Fch.isScDomain_trU (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).isScSmooth.isSc1 (ContinuousLinearMap.snd ℝ ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0) X.𝓕.DefPar)
    (ContinuousLinearMap.snd ℝ ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0) X.𝓕.DefPar) 0
    (fun q _ => by
      change (Fch.r (kcen X 𝒜 h + q) - kcen X 𝒜 h).2 = _
      rw [Fch.eq_kfix, zero_add]
      exact add_sub_cancel_left (kcen X 𝒜 h).2 q.2) hv w

end FaceChart

/-! ## 2. The tangent vectors -/

namespace ChartTriv

variable [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.Obj} {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}
  {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V')
  {y : a.S.A.Obj} (hy : y ∈ T.V) (hys : y ∈ a.S.A.X.PObj.smoothSet) (hyN : (T.pt y).1 ∈ Fch.N)

/-- **The tangent vector at `y` which corresponds to the parameter `w`** is the derivative of the parametrization at the parameter of `y`, in the direction `w`. -/
theorem spOf_faceTan {A : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (d : FillData A) (hp : d.p = (faceData Fch hV hy hys hyN).param.dr) (w : rangeS d.p) :
    CentreSetup.spOf T hy hys (((faceData Fch hV hy hys hyN).param.tan.trans ((faceData Fch hV hy hys hyN).param.domEq d hp)).symm w) =
      scDeriv (E := KSrc T.i.X 𝒜 h) (F := T.i.X.Sp) (trU Fch.r) Fch.par (faceData Fch hV hy hys hyN).z w.1 := by
  have hz := (faceData Fch hV hy hys hyN).param.cen_memU
  have h1 : ∀ u, (faceData Fch hV hy hys hyN).param.gr u = Fch.par u := fun u => congrArg (fun q => C.fwd (inclK q)) ((faceData Fch hV hy hys hyN).add_rc u)
  have h2 := scDeriv_eq_of_eqOn_relOpen (faceData Fch hV hy hys hyN).param.relOpen (faceData Fch hV hy hys hyN).param.smooth_gr.isSc1 Fch.smooth_par.isSc1 subset_rfl subset_rfl (fun u _ => h1 u) hz
  exact congrArg (fun L : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] (T.i.X.Sp) 0 => L w.1) h2

end ChartTriv

/-! ## 3. The directions at `y` in a chart centred at `y` -/

namespace CentreSetup

variable [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} {S : CentreSetup a 𝔉 bp hy}
  {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}
  {C₁ : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C₁} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C₁ Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V')
  (hyT : y ∈ T.V) (hyN : (T.pt y).1 ∈ Fch.N) {A : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (d : FillData A) (hp : d.p = (ChartTriv.faceData Fch hV hyT hy hyN).param.dr)

/-- **The isomorphism `α`** of the tangent space at `y` in the chart `T` and the image of the projection of the data of the filler. -/
abbrev faceTan : ↥(T.centrePt hyT hy).T ≃L[ℝ] rangeS d.p := (ChartTriv.faceData Fch hV hyT hy hyN).param.tan.trans ((ChartTriv.faceData Fch hV hyT hy hyN).param.domEq d hp)

variable {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y).1 (T.pt y).2)} (C : Perturbation.Change S.T.i.X T.i.X (T.pt y).2 Φ₀) (hI : S.IsIdOf hyT Φ₀) (w : rangeS d.p)

include hI in
/-- **The direction at `y` which corresponds to `w`**, in the chart `T`: it is the derivative of the parametrization in the direction `w`. -/
theorem dtrG_face : S.dtrG C (S.Dgc (Reads.tanChange (p' := S.T.centrePt S.T.mem hy) (faceTan Fch hV hyT hyN d hp) S.M.tan w)) = scDeriv (E := KSrc T.i.X 𝒜 h) (F := T.i.X.Sp) (trU Fch.r) Fch.par (ChartTriv.faceData Fch hV hyT hy hyN).z w.1 :=
  (dtrG_tanChange C hI _ w).trans (ChartTriv.spOf_faceTan Fch hV hyT hy hyN d hp w)

include hI in
/-- Its components `ṙ` are those of `w`. -/
theorem dtrG_face_r : (S.dtrG C (S.Dgc (Reads.tanChange (p' := S.T.centrePt S.T.mem hy) (faceTan Fch hV hyT hyN d hp) S.M.tan w))).1.1 = w.1.1.1 := by
  rw [dtrG_face Fch hV hyT hyN d hp C hI w]
  exact Fch.scDeriv_par_r (ChartTriv.faceData Fch hV hyT hy hyN).param.cen_memU w.1

include hI in
/-- Its variation of the domain is that of `w`. -/
theorem dtrG_face_v : (S.dtrG C (S.Dgc (Reads.tanChange (p' := S.T.centrePt S.T.mem hy) (faceTan Fch hV hyT hyN d hp) S.M.tan w))).2 = w.1.2 := by
  rw [dtrG_face Fch hV hyT hyN d hp C hI w]
  exact Fch.scDeriv_par_v (ChartTriv.faceData Fch hV hyT hy hyN).param.cen_memU w.1

end CentreSetup

end SFT
