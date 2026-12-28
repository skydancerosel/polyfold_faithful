import SFT.Orientation.BreakSliceValues
import SFT.Orientation.GlueValuesRead
import SFT.Orientation.CentreEmbeddingChange
import SFT.Orientation.MatchClose

/-!
# The operator on the glued elements

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1, 11.2 and §18.3–18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (arXiv 1707.08941), §2.1 and §3.1; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `T` be a chart centred at a building with several floors, `y` a building with one floor near the centre, and `v` the parameter of `y`. Let `L` be the linearization of the filled section at `v`, with the term of the change of the fibres (`FaceChart.floorOp`), and `Γ` the total gluing maps of the filler. For a direction `q` in the parameters which changes neither the gluing parameters nor the domain let `z` be the section on the glued surface which belongs to `q`.

* `FillData.totG_addRange`: the total gluing maps do not depend on the added term.
* **`FaceChart.totG_floorOp`**: `(Γ (L q))₁ = L (p q)` and `(Γ (L q))₂ = Φ (q - p q)`.
* **`FaceChart.B_floorOp`**: `L (p q)`, read on the glued curve, is the projected derivative of the Cauchy–Riemann section in the direction `q`.
* **`FaceChart.gam_eq_floorSec`**: the values of this derivative are those of `(∂̄ + A) z`, if the values of `z` are those of the derivative `Ẇ` of the glued maps.
* **`CentreSetup.NearFaceCon.floorOp_glued`**: `𝔤 ((∂̄ + A) z) = g (Γ (L q))₁`, for the directions `q` which change neither the domain nor the constants at the free ends. **`CentreSetup.NearFaceCon.floorOp_gluedSec`**: the same for the common elements of the slices of the two floors, in the form in which it is used for the sign of the gluing.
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

/-! ## 1. The added term and the total gluing maps -/

section Fill

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {L : E →L[ℝ] F} (d : FillData L)

/-- **The total gluing map of the target does not depend on the added term.** -/
theorem _root_.SFT.Orientation.FillData.totG_addRange (K : E →L[ℝ] F) (h1 : ∀ v, d.q (K v) = K v) (h2 : ∀ v, d.p v = 0 → K v = 0) (y : F) : (d.addRange K h1 h2).totG y = d.totG y := by
  refine Prod.ext ?_ rfl
  refine Subtype.ext ?_
  change d.q y - d.q ((L + K) (d.Φ.symm ⟨y - d.q y, _⟩ : LinearMap.ker (d.p : E →ₗ[ℝ] E))) = d.q y - d.q (L (d.Φ.symm ⟨y - d.q y, _⟩ : LinearMap.ker (d.p : E →ₗ[ℝ] E)))
  rw [_root_.add_apply, h2 _ (LinearMap.mem_ker.1 (Subtype.prop _)), add_zero]

end Fill

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section Chart

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}
  {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰) (D₁ : X.FormData)
  {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {v : (KSrc X 𝒜 h) 1} (hvU : (KSrc X 𝒜 h).toBase 1 v ∈ trU Fch.r) (hs : f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth)
  (d : FillData (dShift f Fch.r Fch.𝓜 v)) (hp : d.p = scDeriv (trRetr Fch.r kcen_mem_smooth kcen_add_mem).U (trRetr Fch.r kcen_mem_smooth kcen_add_mem) v) (hq : d.q = Fch.𝓜.gam (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v)))

include hvU hs hp hq in
set_option maxHeartbeats 1600000 in
/-- **The operator in the total gluing maps**: `(Γ (L q))₁ = L (p q)` and `(Γ (L q))₂ = Φ (q - p q)`, for the linearization `L` with the term of the change of the fibres and the total gluing maps of the linearization without it. -/
theorem _root_.SFT.FaceChart.totG_floorOp (q : (KSrc X 𝒜 h) 0) :
    ((d.totG (Fch.floorOp D₁ f v q)).1 : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) = Fch.floorOp D₁ f v (d.p q) ∧ (d.totG (Fch.floorOp D₁ f v q)).2 = d.Φ (d.totA q).2 := by
  have h1 := (Fch.fillFloor D₁ hvU hs d hp hq).intertwines q
  have h2 : (Fch.fillFloor D₁ hvU hs d hp hq).totG (Fch.floorOp D₁ f v q) = d.totG (Fch.floorOp D₁ f v q) := d.totG_addRange _ _ _ _
  rw [h2] at h1
  rw [← h1]
  exact ⟨rfl, rfl⟩

include hp hq in
/-- **The operator on the tangent vectors `p q`, read on the glued curve**, is the projected derivative of the Cauchy–Riemann section in the direction `q`. -/
theorem _root_.SFT.FaceChart.B_floorOp (hf : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU Fch.r) fun q => f (kcen X 𝒜 h + q)) (hfs : ∀ p ∈ Fch.r.retract, f p = Fc.A (C.fwd (inclK p)) (D.s (C.fwd (inclK p))))
    (hv : (KSrc X 𝒜 h).toBase 1 v ∈ (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).retract) (hsm : (KSrc X 𝒜 h).toBase 1 v ∈ (KSrc X 𝒜 h).smooth) (q : (KSrc X 𝒜 h) 0) :
    Fc.B (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) (Fch.floorOp D₁ f v (d.p q)) =
      D₁.model.gam (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) (scDeriv (E := KSrc X 𝒜 h) (F := X.Fm) (trU Fch.r) (fun q => D.s (Fch.par q)) v q) := by
  let ρ := trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem
  have hU := ρ.relOpen.isScDomain
  have hvU := ρ.retract_subset hv
  have hsD : IsSc1 (E := KSrc X 𝒜 h) (F := X.Fm) (trU Fch.r) fun q => D.s (Fch.par q) := by
    have k1 := IsScSmooth.comp hU X.retr.isScDomain D.smooth Fch.smooth_par fun q hq' => X.retr.retract_subset (Fch.par_mem hq')
    exact (k1.congr hU fun q hq' => congrArg D.s (X.retr.apply_eq_self_of_mem_retract (Fch.par_mem hq'))).isSc1
  -- the derivative on `p q`
  have h1 : scDeriv (E := KSrc X 𝒜 h) (F := X.Fm) (trU Fch.r) (fun q => D.s (Fch.par q)) v (d.p q) = scDeriv (E := KSrc X 𝒜 h) (F := X.Fm) (trU Fch.r) (fun q => D.s (Fch.par q)) v q := by
    have k1 := FibRead.scDeriv_ker (ρ := ρ) hsD (fun u hu => congrArg D.s (Fch.par_base hu)) hvU (v := q - d.p q) (by
      rw [map_sub, ← hp, d.idem_p, sub_self])
    rw [map_sub, sub_eq_zero] at k1
    exact k1.symm
  rw [Fch.floorOp_apply D₁ hf hfs hv hsm d hp hq (d.idem_p q), h1]
  -- the isomorphism of the fibres
  have hr := Fch.r.apply_mem_retract hvU
  set ξ := scDeriv (E := KSrc X 𝒜 h) (F := X.Fm) (trU Fch.r) (fun q => D.s (Fch.par q)) v q
  have k1 := D₁.model.gam_mem (D₁.model.mem_U (Fch.par_mem hvU)) ξ
  have k2 : D₁.model.gam (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) ξ ∈ D₁.model.fib ⟨Fch.par ((KSrc X 𝒜 h).toBase 1 v), Fch.par_mem hvU⟩ := by
    rw [RetractBundle.mem_fib] at k1 ⊢
    simpa only [D₁.model.base_eq (Fch.par_mem hvU)] using k1
  exact (Fch.A_mem _ hr _ ((RetractBundle.mem_fib _).1 (mem_fib_congr D₁ D.toFormData _ _ k2))).2

/-- The points of the middle parts off the punctures are no punctures of the glued surface. -/
theorem _root_.SFT.ChartData.proj_notMem_pts (D : X.CRData) {p : X.Sp 0} {hp' : p ∈ X.O} {S' : MapOn X} (hS' : S' = chartMap hp') {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (hym : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1)) :
    MultiDisks.proj X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 y ∉ S'.2.1.pts := by
  subst hS'
  exact fun h3 => hy (((neckGluing_building X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) (mem_hatDom hp') (D.good _ hp').free (isBuilding hp')).pts y (Necks.NeckGluing.mid_subset (hatPar_mem (mem_hatDom hp')) hym)).1 h3)

include hvU in
set_option maxHeartbeats 1600000 in
/-- **The values of the projected derivative**: if the values of the section `z` on the glued surface are those of the derivative `Ẇ` of the glued maps in the direction `w`, then the values of the projected derivative of the Cauchy–Riemann section in this direction are those of `(∂̄ + A) z`. -/
theorem _root_.SFT.FaceChart.gam_eq_floorSec {w : (KSrc X 𝒜 h) 1} (hw : IsEq ((KSrc X 𝒜 h).toBase 1 w)) {p : X.Sp 0} (hp' : p ∈ X.O) (hpar : Fch.par ((KSrc X 𝒜 h).toBase 1 v) = p) {S' : MapOn X} (hS' : S' = chartMap hp')
    (h' : S'.2.1.IsSmoothCylMap J.Jtilde S'.2.2.1 S'.2.2.2) (ho : HasOrbitEnds S'.2.1 J S'.2.2.1 S'.2.2.2) [Fintype S'.2.1.Γ]
    {z : (sec (isMatched_mapBundle 𝒜 h') (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0}
    (hz : ∀ x ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), x ∉ (endSystem δ X.hB).pts → MultiDisks.proj X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 x ∉ S'.2.1.pts →
      sev (isMatched_mapBundle 𝒜 h') ((le_refl 2).trans (Nat.le_succ 2)) 0 (MultiDisks.proj X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 x) z = gVel X p (velL Fch v ((KSrc X 𝒜 h).toBase 1 w)) (ChartData.pr p x))
    {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (hym : y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1)) (hy' : MultiDisks.proj X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 y ∉ S'.2.1.pts) (e : E2) :
    (crdL X.N (evF 0 y ((cxData D₁ 𝒜).model.gam p (scDeriv (E := KSrc X 𝒜 h) (F := X.Fm) (trU Fch.r) (fun q => D.s (Fch.par q)) v ((KSrc X 𝒜 h).toBase 1 w))) (chP X p y e))).1 =
      (mapBundle 𝒜 h').ev le_rfl 0 (MultiDisks.proj X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 y) ((floorSec 𝒜 h' ho le_rfl 0).1 z) (MultiDisks.D X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 y e) := by
  rw [← ptL_zero v w] at hpar
  subst hS'
  subst hpar
  rw [Fch.gam_deriv hvU hw D₁ h' hy hym hy' e]
  -- the fields agree off the punctures
  have h1 : ∀ ζ, ζ ∉ (chartMap hp').2.1.pts → sev (isMatched_mapBundle 𝒜 h') ((le_refl 2).trans (Nat.le_succ 2)) 0 ζ z = gVel X (Fch.par (ptL v w 0)) (velC Fch v w) ζ := fun ζ hζ => by
    have hG := neckGluing_building X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO (Fch.par (ptL v w 0))) (mem_hatDom hp') (D.good _ hp').free (isBuilding hp')
    obtain ⟨(x : X.Srf.S), hx, e1⟩ := (hG.cover_mid (hatPar_mem (mem_hatDom hp'))).surj ζ
    have e2 : ζ = MultiDisks.proj X.𝓕.𝔅.𝒟 (chartMap hp').1.1.1 (chartMap hp').1.2 x := e1.symm
    rw [e2] at hζ ⊢
    exact hz x (mid_subset_dom hp' hx) (fun h3 => hζ ((hG.pts x (Necks.NeckGluing.mid_subset (hatPar_mem (mem_hatDom hp')) hx)).2 h3)) hζ
  have h2 := crF_apply (m := 0) (hB := isMatched_mapBundle 𝒜 h') (hℓ := le_refl 2) (isZeroOrder_mapTerm 𝒜 h') (exists_mapFrame 𝒜 h' ho) z (MultiDisks.proj X.𝓕.𝔅.𝒟 (chartMap hp').1.1.1 (chartMap hp').1.2 y)
  have h3 : (mapBundle 𝒜 h').ev le_rfl 0 (MultiDisks.proj X.𝓕.𝔅.𝒟 (chartMap hp').1.1.1 (chartMap hp').1.2 y) ((floorSec 𝒜 h' ho le_rfl 0).1 z) = (mapBundle 𝒜 h').cr (mapTerm 𝒜 (chartMap hp').2.2.1 (chartMap hp').2.2.2) (gVel X (Fch.par (ptL v w 0)) (velC Fch v w)) (MultiDisks.proj X.𝓕.𝔅.𝒟 (chartMap hp').1.1.1 (chartMap hp').1.2 y) :=
    h2.trans (congrFun (EndBundle.cr_congr_off h1) _)
  have h4 := ((mapBundle 𝒜 h').ev_mem_forms ((floorSec 𝒜 h' ho le_rfl 0).1 z)).1.proj hy' (MultiDisks.D X.𝓕.𝔅.𝒟 (chartMap hp').1.1.1 (chartMap hp').1.2 y e)
  rw [h3] at h4 ⊢
  rw [← emC_glued hp' hy hym]
  exact h4

end Chart

/-- **The directions of level `1` are dense**, also with finitely many further linear conditions `κ`. -/
theorem _root_.SFT.Orientation.IsEq.eq_of_level_one_con {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R] (κ : (KSrc X 𝒜 h) 0 →L[ℝ] R)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {T T' : (KSrc X 𝒜 h) 0 →L[ℝ] Z} (hT : ∀ w : (KSrc X 𝒜 h) 1, IsEq ((KSrc X 𝒜 h).toBase 1 w) → κ ((KSrc X 𝒜 h).toBase 1 w) = 0 → T ((KSrc X 𝒜 h).toBase 1 w) = T' ((KSrc X 𝒜 h).toBase 1 w))
    {w : (KSrc X 𝒜 h) 0} (hw : IsEq w) (hκ : κ w = 0) : T w = T' w := by
  have hi' : ∀ u, ((eqL X 𝒜 h).prod κ) u = 0 ↔ IsEq u ∧ κ u = 0 := fun u => by rw [isEq_iff]; exact Prod.mk_eq_zero
  obtain ⟨Y, i, -, -, -, -, hi⟩ := exists_kernelSpace (G := KSrc X 𝒜 h) ((eqL X 𝒜 h).prod κ)
  obtain ⟨y, rfl⟩ : w ∈ range (i 0) := (hi 0 w).2 ((hi' w).2 ⟨hw, hκ⟩)
  refine congrFun ((Y.denseRange_inclK 0 1).equalizer (T.continuous.comp (i 0).continuous) (T'.continuous.comp (i 0).continuous) (funext fun z => ?_)) y
  change T (i 0 (Y.toBase 1 z)) = T' (i 0 (Y.toBase 1 z))
  rw [← i.toBase_comm]
  obtain ⟨k1, k2⟩ := (hi' _).1 ((hi 1 _).1 ⟨z, rfl⟩)
  exact hT _ k1 k2

/-! ## 2. The operator on the glued elements -/

namespace CentreSetup

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}
  {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} {S : CentreSetup a 𝔉 bp hy}
  {T : ChartTriv a x} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}
  {C₁ : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C₁} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C₁ Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V')
  (hyT : y ∈ T.V) (hyN : (T.pt y).1 ∈ Fch.N)
  {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (T.i.X.glued (T.pt y).1 (T.pt y).2)} (C : Perturbation.Change S.T.i.X T.i.X (T.pt y).2 Φ₀) (hI : S.IsIdOf hyT Φ₀)
  -- the linearization at the parameter of `y` and the data of the filler
  {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (hf : IsScSmooth (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU Fch.r) fun q => f (kcen T.i.X 𝒜 h + q))
  (hfs : ∀ p ∈ Fch.r.retract, f p = Fc.A (C₁.fwd (inclK p)) (T.i.D.s (C₁.fwd (inclK p)))) (D₁ : T.i.X.FormData)
  {v : (KSrc T.i.X 𝒜 h) 1} (hv : projK (C₁.inv (T.pt y).1) = kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 v)
  (d : FillData (dShift f Fch.r Fch.𝓜 v)) (hp : d.p = (ChartTriv.faceData Fch hV hyT hy hyN).param.dr) (hq : d.q = (ChartTriv.faceData Fch hV hyT hy hyN).param.dq)
  {j : Fin (T.i.X.B.top + 1)} {hc : S.T.i.X.floorLev.cyl = ∅} [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (T.i.X.glPieces (T.pt y).1)).S]
  -- the constraints at `y`
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {𝒱 : DomainVar S.T.i.X.Srf.j (S.T.i.X.B.special ∪ range (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).pt) V}
  {X₁ X₂ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  {c : ConstraintCut ((S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j).conV S.𝒜 S.h S.D₀ (le_refl 2) 0 V) X₁}
  {c' : ConstraintCut (conFree (V' := NeckVars T.i.X.𝓕 (T.pt y).1) S.𝒜 S.h S.D₀ (le_refl 2) 0 (S.glCon C hc T.i.X.keptF_subset T.i.X.lev_keptF j) (S.glFree C T.i.X.cylF T.i.X.cylF_subset)) X₂}
  {Θ : X₂ ≃L[ℝ] X₁} {Kc : NeckVars T.i.X.𝓕 (T.pt y).1 →L[ℝ] Dom ((endSystem δ S.T.i.X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle S.𝒜 S.h) (le_refl 2)}
  (hΘ : ∀ x, c.incl (Θ x) = (DomainVar.proj 𝒱 C.glVar (c'.incl x).1, (c'.incl x).2 + Kc (c'.incl x).1))
  {p : (endSystem δ S.T.i.X.hB).Γ → Prop} [DecidablePred p] {N' : Type*} [NormedAddCommGroup N'] [NormedSpace ℝ N'] {e₁ : _ →L[ℝ] N'} {c'' : ConstraintCut e₁ X₂}
  (hc'' : ∀ x, c''.incl x = endSort S.𝒜 S.h (le_refl 2) 0 p (NeckVars T.i.X.𝓕 (T.pt y).1) (c'.incl x))
  -- the glued surface
  {S' : MapOn T.i.X} (hS' : S' = chartMap (T.pt y).2) {e : (MultiDisks.glued T.i.X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2).Iso S.T.i.X.Srf} {r : ℝ} (he : S'.IsoTo S.T.i.X e r)
  (hl : ∀ (x : S.T.i.X.Srf.S) (z : T.i.X.Srf.S), e.φ (MultiDisks.proj T.i.X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 z) = x ↔ Φ₀.φ.φ (ChartData.pr S.T.i.X.center x) = ChartData.pr (T.pt y).1 z)
  (h' : S'.2.1.IsSmoothCylMap J.Jtilde S'.2.2.1 S'.2.2.2) (ho : HasOrbitEnds S'.2.1 J S'.2.2.1 S'.2.2.2) [Fintype S'.2.1.Γ]
  {g : (MultiDisks.glued T.i.X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2).S → ℝ × (Fin T.i.X.N → ℝ) →L[ℝ] ℝ × (Fin S.T.i.X.N → ℝ)}
  (hg : ∀ z ∉ S'.2.1.pts, ∀ s v, g z (s, tanMap E (emC T.i.X.L) (S'.2.2.2 z) v) = (s, tanMap E (emC S.T.i.X.L) (S'.2.2.2 z) v))
  {𝔞 : (sec (isMatched_mapBundle 𝒜 h') (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0 ≃L[ℝ] (sec (isMatched_mapBundle S.𝒜 S.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0}
  (h𝔞 : ∀ v z, sev (isMatched_mapBundle S.𝒜 S.h) ((le_refl 2).trans (Nat.le_succ 2)) 0 (e.φ z) (𝔞 v) = g z (sev (isMatched_mapBundle 𝒜 h') ((le_refl 2).trans (Nat.le_succ 2)) 0 z v))
  {𝔤 : ((mapBundle 𝒜 h').sp 2 le_rfl) 0 ≃L[ℝ] ((mapBundle S.𝒜 S.h).sp 2 le_rfl) 0} (h𝔤 : ∀ ξ z w, (mapBundle S.𝒜 S.h).ev le_rfl 0 (e.φ z) (𝔤 ξ) (e.D z w) = g z ((mapBundle 𝒜 h').ev le_rfl 0 z ξ w))
  {𝔞' : (sec (isMatched_mapBundle 𝒜 h') (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0 ≃L[ℝ] ((sec (isMatched_mapBundle S.𝒜 S.h) (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0) × ({x // p x} → ℝ × ℝ)} (h𝔞' : ∀ v, 𝔞' v = (𝔞 v, 0))

include hI hv hΘ hc'' he hl hg h𝔞 h𝔞' in
set_option maxHeartbeats 1600000 in
/-- **The values of the glued section**: the section `z` on the glued surface which belongs to the related element has the values of the derivative `Ẇ` of the glued maps in the direction `w`. -/
theorem NearFaceCon.sev_glued (hF : S.NearFaceCon C hc j) (hr : ∀ l, (T.pt y).1.1.1 l ≠ 0) {N : S.Src 0 →L[ℝ] S.Src 0} (hN : ∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q)) {w : (KSrc T.i.X 𝒜 h) 0} (hw : IsEq w)
    {ξ : X₁} (hξ : S.RelDir C hc j N 𝒱 c (sliceDir Fch hV hyT hyN d hp w) ξ) (hξl : (S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (c.incl ξ).2 = 0) (hx₀ : (c''.incl (Θ.symm ξ)).1 = 0) {z} (hz : 𝔞' z = (c''.incl (Θ.symm ξ)).2)
    {x : T.i.X.Srf.S} (hx : x ∈ MultiDisks.dom T.i.X.𝓕.𝔅.𝒟 (gluePar (T.pt y).1.1)) (hxp : x ∉ (endSystem δ T.i.X.hB).pts) (hxS : MultiDisks.proj T.i.X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 x ∉ S'.2.1.pts) :
    sev (isMatched_mapBundle 𝒜 h') ((le_refl 2).trans (Nat.le_succ 2)) 0 (MultiDisks.proj T.i.X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 x) z = gVel T.i.X (T.pt y).1 (velL Fch v w) (ChartData.pr (T.pt y).1 x) := by
  have h0 := ChartTriv.faceData_z Fch hV hyT hy hyN hv
  have a2 := (hF.value_fix Fch hV hyT hyN C hI d hp hr hN hw hξ hξl).2 x hx hxp (e.φ (MultiDisks.proj T.i.X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 x)) (by rw [S.isoTo_glPoint C hl x]; exact S.glIso_glPoint C x)
  rw [h0, S.incl_eq_section h𝔞' hc'' hΘ hx₀ hz] at a2
  exact S.sev_of_value C he hg h𝔞 hxS a2

include hI hf hfs hv hp hq hS' hl hg h𝔤 in
set_option maxHeartbeats 1600000 in
/-- `𝔤 ((∂̄ + A) z) = g (Γ (L w))₁` for a direction `w` of level `1`, if the values of `z` are those of `Ẇ`. -/
theorem floorOp_glued_one {w : (KSrc T.i.X 𝒜 h) 1} (hw : IsEq ((KSrc T.i.X 𝒜 h).toBase 1 w)) {z : (sec (isMatched_mapBundle 𝒜 h') (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0}
    (hz : ∀ x ∈ MultiDisks.dom T.i.X.𝓕.𝔅.𝒟 (gluePar (T.pt y).1.1), x ∉ (endSystem δ T.i.X.hB).pts → MultiDisks.proj T.i.X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 x ∉ S'.2.1.pts →
      sev (isMatched_mapBundle 𝒜 h') ((le_refl 2).trans (Nat.le_succ 2)) 0 (MultiDisks.proj T.i.X.𝓕.𝔅.𝒟 S'.1.1.1 S'.1.2 x) z = gVel T.i.X (T.pt y).1 (velL Fch v ((KSrc T.i.X 𝒜 h).toBase 1 w)) (ChartData.pr (T.pt y).1 x)) :
    𝔤 ((floorSec 𝒜 h' ho le_rfl 0).1 z) = S.brkG ((ChartTriv.faceData Fch hV hyT hy hyN).param.fibre.trans ((ChartTriv.faceData Fch hV hyT hy hyN).param.codEq d hq)) (d.totG (Fch.floorOp (cxData D₁ 𝒜) f v ((KSrc T.i.X 𝒜 h).toBase 1 w))).1 := by
  have h0 := ChartTriv.faceData_z Fch hV hyT hy hyN hv
  have hpar : Fch.par ((KSrc T.i.X 𝒜 h).toBase 1 v) = (T.pt y).1 := h0 ▸ par_faceData Fch hV hyT hyN
  have hvs : (KSrc T.i.X 𝒜 h).toBase 1 v ∈ (KSrc T.i.X 𝒜 h).smooth := h0 ▸ (ChartTriv.faceData Fch hV hyT hy hyN).z_smooth
  have hvR : (KSrc T.i.X 𝒜 h).toBase 1 v ∈ (trRetr Fch.r (kcen_mem_smooth (X := T.i.X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).retract := h0 ▸ (ChartTriv.faceData Fch hV hyT hy hyN).z_mem
  have hvU : (KSrc T.i.X 𝒜 h).toBase 1 v ∈ trU Fch.r := (trRetr Fch.r (kcen_mem_smooth (X := T.i.X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).retract_subset hvR
  have hs : f (kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 v) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth := hf.mem_smooth hvU hvs
  have hq' : d.q = Fch.𝓜.gam (Fch.r (kcen T.i.X 𝒜 h + (KSrc T.i.X 𝒜 h).toBase 1 v)) := hq.trans (ContinuousLinearMap.ext fun η => dq_face Fch hV hyT hy hyN hv η)
  have hp' : d.p = scDeriv (trRetr Fch.r kcen_mem_smooth kcen_add_mem).U (trRetr Fch.r kcen_mem_smooth kcen_add_mem) v := hp.trans (h0 ▸ rfl)
  have b1 : Fc.B (T.pt y).1 ((d.totG (Fch.floorOp (cxData D₁ 𝒜) f v ((KSrc T.i.X 𝒜 h).toBase 1 w))).1 : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) =
      (cxData D₁ 𝒜).model.gam (T.pt y).1 (scDeriv (E := KSrc T.i.X 𝒜 h) (F := T.i.X.Fm) (trU Fch.r) (fun q => T.i.D.s (Fch.par q)) v ((KSrc T.i.X 𝒜 h).toBase 1 w)) := by
    have b2 := Fch.B_floorOp (cxData D₁ 𝒜) d hp' hq' hf hfs hvR hvs ((KSrc T.i.X 𝒜 h).toBase 1 w)
    rw [hpar] at b2
    exact (congrArg (Fc.B (T.pt y).1) (Fch.totG_floorOp (cxData D₁ 𝒜) hvU hs d hp' hq' _).1).trans b2
  exact S.eq_brkG _ hI hS' hl h' hg h𝔤 fun x hx hxp e₀ =>
    (congrArg (fun k => (crdL T.i.X.N (evF 0 x k (chP T.i.X (T.pt y).1 x e₀))).1) ((ChartTriv.brkForm_face Fch hV hyT hy hyN d hq _).trans b1)).trans
      (Fch.gam_eq_floorSec D₁ hvU hw (T.pt y).2 hpar hS' h' ho hz hxp hx (proj_notMem_pts T.i.D hS' hxp hx) e₀)

include hf hv hp hq in
set_option maxHeartbeats 800000 in
/-- `Φ (q - p q) = (Γ (L q))₂`. -/
theorem isoOp_floorOp (q : (KSrc T.i.X 𝒜 h) 0) : d.isoOp.1 (d.totA q).2 = (d.totG (Fch.floorOp (cxData D₁ 𝒜) f v q)).2 := by
  have h0 := ChartTriv.faceData_z Fch hV hyT hy hyN hv
  have hvs : (KSrc T.i.X 𝒜 h).toBase 1 v ∈ (KSrc T.i.X 𝒜 h).smooth := h0 ▸ (ChartTriv.faceData Fch hV hyT hy hyN).z_smooth
  have hvU : (KSrc T.i.X 𝒜 h).toBase 1 v ∈ trU Fch.r := h0 ▸ (ChartTriv.faceData Fch hV hyT hy hyN).param.cen_memU
  exact (Fch.totG_floorOp (cxData D₁ 𝒜) hvU (hf.mem_smooth hvU hvs) d (hp.trans (h0 ▸ rfl)) (hq.trans (ContinuousLinearMap.ext fun η => dq_face Fch hV hyT hy hyN hv η)) q).2.symm

include hI hf hfs hv hp hq hΘ hc'' hS' he hl hg h𝔞 h𝔤 h𝔞' in
set_option maxHeartbeats 1600000 in
/-- **The operator on the glued elements.** Let `ξ q` satisfy the constraints at `y`, have the level `0` and be related to the direction at `y` which corresponds to `q`, for all directions `q` in the chart `T` which change neither the domain nor the constants at the free ends, and let `z` be the section on the glued surface which belongs to `ξ q`.
Then `𝔤` takes the form `(∂̄ + A) z` of the glued map to `g (Γ (L q))₁`, where `L` is the linearization of the filled section at the parameter of `y` with the term of the change of the fibres, and `(Γ (L q))₂` is the value of the isomorphism of the filler. -/
theorem NearFaceCon.floorOp_glued (hF : S.NearFaceCon C hc j) (hr : ∀ l, (T.pt y).1.1.1 l ≠ 0) {N : S.Src 0 →L[ℝ] S.Src 0} (hN : ∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q)) {ξ : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] X₁}
    (hξ : ∀ w, IsEq w → (c''.incl (Θ.symm (ξ w))).1 = 0 → S.RelDir C hc j N 𝒱 c (sliceDir Fch hV hyT hyN d hp w) (ξ w) ∧ (S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (c.incl (ξ w)).2 = 0)
    {q : (KSrc T.i.X 𝒜 h) 0} (hE : IsEq q) (hq₀ : (c''.incl (Θ.symm (ξ q))).1 = 0) {z} (hz : 𝔞' z = (c''.incl (Θ.symm (ξ q))).2) :
    𝔤 ((floorSec 𝒜 h' ho le_rfl 0).1 z) = S.brkG ((ChartTriv.faceData Fch hV hyT hy hyN).param.fibre.trans ((ChartTriv.faceData Fch hV hyT hy hyN).param.codEq d hq)) (d.totG (Fch.floorOp (cxData D₁ 𝒜) f v q)).1 ∧
      d.isoOp.1 (d.totA q).2 = (d.totG (Fch.floorOp (cxData D₁ 𝒜) f v q)).2 := by
  refine ⟨?_, isoOp_floorOp Fch hV hyT hyN hf D₁ hv d hp hq q⟩
  -- both sides are continuous in the direction
  let Z : (KSrc T.i.X 𝒜 h) 0 →L[ℝ] (sec (isMatched_mapBundle 𝒜 h') (2 + 1) ((le_refl 2).trans (Nat.le_succ 2))) 0 := 𝔞'.symm.toContinuousLinearMap ∘L (ContinuousLinearMap.snd ℝ _ _) ∘L c''.incl ∘L Θ.symm.toContinuousLinearMap ∘L ξ
  have e0 : z = Z q := 𝔞'.injective (hz.trans (𝔞'.apply_symm_apply _).symm)
  rw [e0]
  exact IsEq.eq_of_level_one_con ((ContinuousLinearMap.fst ℝ _ _) ∘L c''.incl ∘L Θ.symm.toContinuousLinearMap ∘L ξ) (T := 𝔤.toContinuousLinearMap ∘L (floorSec 𝒜 h' ho le_rfl 0).1 ∘L Z) (T' := (S.brkG ((ChartTriv.faceData Fch hV hyT hy hyN).param.fibre.trans ((ChartTriv.faceData Fch hV hyT hy hyN).param.codEq d hq))).toContinuousLinearMap ∘L (ContinuousLinearMap.fst ℝ _ _) ∘L d.totG.toContinuousLinearMap ∘L Fch.floorOp (cxData D₁ 𝒜) f v)
    (fun w hw hκ => floorOp_glued_one Fch hV hyT hyN hI hf hfs D₁ hv d hp hq hS' hl h' ho hg h𝔤 hw fun x hx hxp hxS =>
      hF.sev_glued Fch hV hyT hyN C hI hv d hp hΘ hc'' he hl h' hg h𝔞 h𝔞' hr hN hw (hξ _ hw hκ).1 (hξ _ hw hκ).2 hκ (𝔞'.apply_symm_apply _) hx hxp hxS) hE hq₀

include hI hf hfs hv hp hq hΘ hc'' hS' he hl hg h𝔞 h𝔤 h𝔞' in
set_option maxHeartbeats 1600000 in
/-- **The condition `hs` of `IsGluing.map_stack_near_addK`.** `s` are the coordinates of the slices of the two floors and `(0, u)` a common element, `Com u` (`IsCommon s₂ s₁ 0 0 u`), which gives a direction without a change of the domain (`hE`, see `ChartData.isEq_of_common`) and a glued element without variation and with the constants `0` at the free ends (`hvar`, see `IsGluing.var_common`).
`a` is the isomorphism of the tangent space with the slice at `y`; the glued elements satisfy the constraints and have the level `0`, and they are related to the directions at `y` (`relDir_brk`). -/
theorem NearFaceCon.floorOp_gluedSec (hF : S.NearFaceCon C hc j) (hr : ∀ l, (T.pt y).1.1.1 l ≠ 0) {N : S.Src 0 →L[ℝ] S.Src 0} (hN : ∀ q, IsVarOf S.D₀ (S.Dgc q) (S.var N q))
    {L L₁ L₂ Y : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {D : FredholmOp X₁ Y} (d₀ : ShiftSplit D ℝ L) (s : (KSrc T.i.X 𝒜 h) 0 ≃L[ℝ] (ℝ × (L₂ × L₁))) (b : rangeS d.p ≃L[ℝ] L)
    (hξ : ∀ w, IsEq w → S.RelDir C hc j N 𝒱 c (sliceDir Fch hV hyT hyN d hp w) (d₀.incl (b (d.totA w).1)) ∧ (S.glLevels C hc j).lev 0 (isMatched_mapBundle S.𝒜 S.h) (S.D₀.fields S.𝒜 S.h) (le_refl 2) (c.incl (d₀.incl (b (d.totA w).1))).2 = 0)
    {Com : L₂ × L₁ → Prop} (hE : ∀ u, Com u → IsEq (s.symm (0, u))) (hvar : ∀ u, Com u → (c''.incl (Θ.symm (sliceGlue d₀ s d.totA b u).1)).1 = 0) :
    ∀ u, Com u → ∀ z, 𝔞' z = gluedSec d₀ s c'' d.totA Θ b u →
      𝔤 ((floorSec 𝒜 h' ho le_rfl 0).1 z) = S.brkG ((ChartTriv.faceData Fch hV hyT hy hyN).param.fibre.trans ((ChartTriv.faceData Fch hV hyT hy hyN).param.codEq d hq)) (d.totG (Fch.floorOp (cxData D₁ 𝒜) f v (s.symm (0, u)))).1 ∧
        d.isoOp.1 (d.totA (s.symm (0, u))).2 = (d.totG (Fch.floorOp (cxData D₁ 𝒜) f v (s.symm (0, u)))).2 := fun u hu _ hz =>
  hF.floorOp_glued Fch hV hyT hyN C hI hf hfs D₁ hv d hp hq hΘ hc'' hS' he hl h' ho hg h𝔞 h𝔤 h𝔞' hr hN (ξ := d₀.incl ∘L b.toContinuousLinearMap ∘L (ContinuousLinearMap.fst ℝ _ _) ∘L d.totA.toContinuousLinearMap) (fun w hw _ => hξ w hw) (hE u hu) (hvar u hu) hz

end CentreSetup

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["totG_addRange", "totG_floorOp", "B_floorOp", "proj_notMem_pts", "gam_eq_floorSec", "eq_of_level_one_con", "sev_glued", "floorOp_glued_one", "isoOp_floorOp", "floorOp_glued", "floorOp_gluedSec"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
