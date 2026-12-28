import SFT.Marked.StokesOver
import SFT.Lift.SignedBoundary
import SFT.Lift.PerturbationOriented
import SFT.Invariance.BlockStokes
import SFT.Marked.PerturbationOver

/-!
# Stokes' theorem for the solutions in a class, with the boundary as a sum over pairs of floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.7, 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 15, 16, 18; HWZ, *Polyfold and Fredholm Theory* (2021), Theorems 9.5.15, 9.5.17, 15.4.1.

Let `Λ` be a consistent perturbation of `∂̄_J̃` over `𝒰`, `a` a class of buildings, and `V` an open saturated part of the space of buildings of the class `a` over which the index is `m + 1`, `m ≥ 1`, with an orientation. The solutions in `V`, modulo the translations of the floors, are a
branched suborbifold `S` of dimension `m + 1`. It is compact if `V` is the whole part of index `m + 1`.

* **`Building.faceLabel`**: the classes of the connected pieces of the floors `0` and `1` which are not trivial cylinders, with multiplicities. It is invariant under isomorphisms, and
  **`isFaceLabel_objLabel`**: it is locally constant on the buildings with two floors;
* **`ConsistentPerturbation.finite_faceLabels`**: only finitely many labels occur for the solutions of a class;
* `PerturbationOver.isTransversal`: at a solution a branch is a boundary point of index one only if the building has two floors. This is the general position in (P5);
* **`PerturbationOver.boundaryMeasure_corners`**: the solutions with three or more floors have measure zero in the boundary;
* `ConsistentPerturbation.mem_face_iff`: the points of the face `(N₀, N₁)` are the classes of the solutions in `V` with two floors, with the pieces `N₀` on the lower and `N₁` on the upper floor;
* **`ConsistentPerturbation.stokes_faces`**: `∫_S dω = ∑ μ_ω(face (N₀, N₁))`, where the sum is over the finitely many labels; **`ConsistentPerturbation.sum_faces_eq_zero`**: the sum is zero for a closed form `ω`.

The local formula for `μ_ω` on a face is `TameOrientedOver.boundaryMeasure_eq_sum`. The compactness of the spaces of holomorphic buildings (`ModuliCompact`) is a theorem for `n ≥ 2`; it is used for the finiteness of the labels only.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter

noncomputable section

namespace SFT

open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle Building SFT.Perturbation Linearization15 MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. The classes of the pieces on the floors -/

namespace Building

/-- **The classes of the pieces on the floor `i`**, with multiplicities. The pieces are the connected pieces which are not trivial cylinders. -/
def floorClasses (α : Building H 3 (δ.δ 0).δ) (i : ℕ) : Multiset (BClass H) := by
  classical
  exact ((Finset.univ : Finset α.floorPieces).filter fun p => pieceFloor p = i).val.map fun p => (α.piece p).cls

/-- **The label of a building with two floors**: the classes of the pieces on the lower and on the upper floor. -/
def faceLabel (α : Building H 3 (δ.δ 0).δ) : Multiset (BClass H) × Multiset (BClass H) := (α.floorClasses 0, α.floorClasses 1)

open Classical in
theorem floorClasses_eq {α : Building H 3 (δ.δ 0).δ} {B : Type} [Fintype B] (e : B ≃ α.floorPieces) {fl : B → ℕ} {c : B → BClass H} (h1 : ∀ b, pieceFloor (e b) = fl b) (h2 : ∀ b, (α.piece (e b)).cls = c b) (i : ℕ) :
    α.floorClasses i = ((Finset.univ : Finset B).filter fun b => fl b = i).val.map c := by
  have h3 : ((Finset.univ : Finset α.floorPieces).filter fun p => pieceFloor p = i) = ((Finset.univ : Finset B).filter fun b => fl b = i).map e.toEmbedding := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨fun h => ⟨e.symm p, ?_, e.apply_symm_apply p⟩, ?_⟩
    · rw [← h1, e.apply_symm_apply, h]
    · rintro ⟨b, hb, rfl⟩
      rw [h1, hb]
  rw [floorClasses, h3, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun b _ => h2 b

/-- Isomorphic buildings have the same classes on the floors. -/
theorem faceLabel_iso {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) : β.faceLabel = α.faceLabel := by
  classical
  have key : ∃ κ : α.floorPieces ≃ β.floorPieces, (∀ c, pieceFloor (κ c) = pieceFloor c) ∧ ∀ c, (β.piece (κ c)).cls = (α.piece c).cls := by
    obtain ⟨κ, hκ, hg⟩ := exists_partsEquiv f f.carriesParts
    refine ⟨Equiv.ofBijective κ hκ, fun c => ?_, fun c => cls_iso (hg c).choose le_rfl (δ.δ 0).pos (δ.δ 0).lt⟩
    obtain ⟨y, hy⟩ : ∃ y, α.pieceIncl c y = pieceBase c := (α.dom.range_incl (α.data.inner.isClopen_piece _)).superset (pieceBase_mem_pieceSet c)
    obtain ⟨g, hg⟩ := hg c
    have h1 : f.φ.φ (pieceBase c) ∈ pieceSet (κ c) := by
      rw [← hy, ← hg]
      exact NodedSurface.incl_mem _ _ _
    exact (floor_of_mem_pieceSet h1).symm.trans (f.floor _)
  obtain ⟨κ, h1, h2⟩ := key
  have h3 : ∀ i, β.floorClasses i = α.floorClasses i := fun i => floorClasses_eq κ h1 h2 i
  exact Prod.ext (h3 0) (h3 1)

end Building

/-- For connected classes the class is determined by the invariant. -/
theorem BClass.eq_of_inv {a b : BClass H} (ha : a.IsConn) (hb : b.IsConn) (h : a.inv = b.inv) : a = b := by
  obtain ⟨⟨γ, m, N, P⟩, A⟩ := a
  obtain ⟨⟨γ', m', N', P'⟩, A'⟩ := b
  obtain ⟨g, rfl⟩ := Multiset.card_eq_one.1 ha
  obtain ⟨g', rfl⟩ := Multiset.card_eq_one.1 hb
  simp only [BClass.inv, Multiset.map_singleton, Multiset.sum_singleton, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, h1, rfl⟩, rfl, rfl⟩ := h
  obtain rfl : g = g' := by linarith
  rfl

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {a : BClass H}

/-- Every object lies over a building. -/
theorem exists_g_eq (R : CRRep δ) (y : R.S.A.Obj) : ∃ α : Building H 3 (δ.δ 0).δ, R.g y = buildingClass δ α := by
  obtain ⟨T⟩ := ChartTriv.nonempty R y
  exact ⟨T.bld y, (buildingClass_bld T T.mem).symm⟩

variable (R) in
/-- **The label of an object**: that of the buildings over which it lies. -/
def objLabel (y : R.S.A.Obj) : Multiset (BClass H) × Multiset (BClass H) := (exists_g_eq R y).choose.faceLabel

theorem objLabel_eq {y : R.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (hy : R.g y = buildingClass δ α) : objLabel R y = α.faceLabel := by
  obtain ⟨f⟩ := buildingClass_eq.1 (hy.symm.trans (exists_g_eq R y).choose_spec)
  exact faceLabel_iso f

theorem objLabel_mor (φ : R.S.A.Mor) : objLabel R (R.S.A.X.src φ) = objLabel R (R.S.A.X.tgt φ) := by
  obtain ⟨α, hα⟩ := exists_g_eq R (R.S.A.X.src φ)
  have h1 : R.S.A.X.π (R.S.A.X.src φ) = R.S.A.X.π (R.S.A.X.tgt φ) := R.S.A.X.π_eq_π_iff.2 ⟨φ, rfl, rfl⟩
  rw [objLabel_eq hα, objLabel_eq (((g_eq_iff R).2 h1).symm.trans hα)]

/-- **The label is locally constant on the buildings with a fixed number of floors**, near a smooth object. -/
theorem eventually_objLabel {y : R.S.A.Obj} (hy : y ∈ R.S.A.X.PObj.smoothSet) : ∀ᶠ z in 𝓝 y, R.S.A.X.PObj.degIndex z = R.S.A.X.PObj.degIndex y → objLabel R z = objLabel R y := by
  classical
  obtain ⟨x, rfl⟩ : ∃ x : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 x = y := ⟨R.S.A.X.PObj.levelMk 1 y (mem_iInter.1 hy 1), R.S.A.X.PObj.levelVal_levelMk 1 _ _⟩
  obtain ⟨𝒥, h𝒥, F, hP⟩ := exists_faceSetup hy
  have := Fintype.ofFinite 𝒥
  obtain ⟨U, G, -⟩ := F.exists_germDom (W := univ) univ_mem
  let 𝔤 := F.germ G (ι := Fin 0) 0
  have hface : IsFaceGerm F.T F.xb F.Tb 𝔤 := FaceSetup.isFaceGerm G 0 hP
  obtain ⟨fl, hfl⟩ := hface.pieces_floor
  choose β hβ using fun b => exists_g_eq R (R.S.A.X.PObj.levelVal 1 (F.xb b))
  have hW : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∀ b, R.g (𝔤.ptb b u) ∈ classSet δ (β b).cls := eventually_all.2 fun b => by
    have h2 : ContinuousAt (𝔤.ptb b) 0 :=
      ((𝔤.cb b).φ.continuousOn_invFun.comp (𝔤.smooth_gb b).isSc1.isSc0.continuousOn_base (𝔤.maps_gb b)).continuousAt (𝔤.isOpen.mem_nhds 𝔤.zero_mem)
    have h3 := h2.tendsto
    rw [𝔤.ptb_zero] at h3
    refine ((continuous_g R).continuousAt.tendsto.comp h3).eventually ((isClopen_classSet _).isOpen.mem_nhds ?_)
    rw [hβ]
    exact ⟨(β b, none), rfl, rfl⟩
  have key : ∀ u ∈ 𝔤.U, (∀ b, R.g (𝔤.ptb b u) ∈ classSet δ (β b).cls) → objLabel R (𝔤.pt u) =
      ((((Finset.univ : Finset 𝒥).filter fun b => fl b = 0).val.map fun b => (β b).cls), (((Finset.univ : Finset 𝒥).filter fun b => fl b = 1).val.map fun b => (β b).cls)) := fun u hu hc => by
    obtain ⟨e, h1, h2⟩ := hfl u hu
    have h3 : ∀ b, ((F.T.bld (𝔤.pt u)).piece (e b)).cls = (β b).cls := fun b => by
      have h4 := hc b
      rw [ConsistentPerturbation.g_of_restrictsTo (h2 b) (FaceSetup.ptb_mem G 0 b hu)] at h4
      exact (π_mem_classSet (((F.T.bld (𝔤.pt u)).piece (e b), none) : (buildings δ).Obj)).1 h4
    rw [objLabel_eq (buildingClass_bld F.T (FaceSetup.pt_mem G 0 hu)).symm]
    exact Prod.ext (floorClasses_eq e h1 h3 0) (floorClasses_eq e h1 h3 1)
  have h0 := key 0 𝔤.zero_mem hW.self_of_nhds
  rw [𝔤.pt_zero] at h0
  filter_upwards [hface.onto_face _ hW] with z hz hd
  obtain ⟨u, ⟨h1, h2⟩, rfl⟩ := hz hd
  rw [key u h2 h1, h0]

/-- **The label of the floors is a label of the faces.** -/
theorem isFaceLabel_objLabel {V : Set R.S.A.Obj} {Θ : R.S.A.Obj → ℚ} {T : R.S.A.Obj → R.S.A.X.PObj.OrTangent →₀ ℚ} {d : ℕ} (h : R.S.A.X.TameOrientedOver d V Θ T) : R.S.A.baseEP.IsFaceLabel V Θ (objLabel R) where
  invariant := objLabel_mor
  locConst y hy hd := by
    have h1 := (supp_boundaryTheta_subset _ hy).2
    rw [supp_indicator] at h1
    filter_upwards [eventually_objLabel (h.support h1.1 h1.2)] with z hz _ hd'
    exact hz (hd'.trans hd.symm)

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ)
include h

/-! ## 2. Finitely many labels -/

/-- **Only finitely many labels occur for the solutions in a class.** -/
theorem finite_faceLabels (hc : ModuliCompact δ) (a : BClass H) : {l | ∃ α : Building H 3 (δ.δ 0).δ, α.cls = a ∧ IsSolutionFor 𝒰 Λ α ∧ α.faceLabel = l}.Finite := by
  classical
  have h1 := hc.finite_pieces a.inv
  set M := {m : Multiset (Invariants H) | ∃ α : Building H 3 (δ.δ 0).δ, α.inv = a.inv ∧ (∀ p : α.floorPieces, SFT.maxHeight δ (Building.pieceBuilding le_rfl (δ.δ 0).pos p).inv ≠ 0) ∧
      m = (Finset.univ : Finset α.floorPieces).val.map fun p => (Building.pieceBuilding le_rfl (δ.δ 0).pos p).inv} with hM
  let S : Set (BClass H) := {c | c.IsConn ∧ c.inv ∈ ⋃ m ∈ M, {t | t ∈ m}}
  have hS : S.Finite := by
    refine Set.Finite.of_finite_image (f := BClass.inv) ((h1.biUnion fun m _ => ?_).subset (image_subset_iff.2 fun c hc => hc.2)) fun c hc c' hc' e => BClass.eq_of_inv hc.1 hc'.1 e
    exact m.finite_toSet
  let N := h1.toFinset.sup Multiset.card
  have h2 := finite_multisets hS N
  refine (h2.prod h2).subset ?_
  rintro _ ⟨α, rfl, hα, rfl⟩
  have h3 : ((Finset.univ : Finset α.floorPieces).val.map fun p => (Building.pieceBuilding le_rfl (δ.δ 0).pos p).inv) ∈ M :=
    ⟨α, α.inv_cls.symm, fun p => h.maxHeight_ne_zero _ (h.isSol_piece hα p).1 (h.isSol_piece hα p).2, rfl⟩
  have h4 : ∀ i, α.floorClasses i ∈ {s : Multiset (BClass H) | (∀ x ∈ s, x ∈ S) ∧ Multiset.card s ≤ N} := fun i => by
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hx
      refine ⟨cls_pieceBuilding_isConn p, mem_biUnion h3 ?_⟩
      exact Multiset.mem_map.2 ⟨p, Finset.mem_univ _, (inv_cls _).symm⟩
    · refine le_trans ?_ (Finset.le_sup (f := Multiset.card) (h1.mem_toFinset.2 h3))
      rw [floorClasses, Multiset.card_map, Multiset.card_map]
      exact Finset.card_le_card (Finset.filter_subset _ _)
  exact ⟨h4 0, h4 1⟩

/-- The finite set of the labels of the solutions in the class `a`. -/
def faceLabels (hc : ModuliCompact δ) (a : BClass H) : Finset (Multiset (BClass H) × Multiset (BClass H)) := (h.finite_faceLabels hc a).toFinset

end ConsistentPerturbation

/-! ## 3. General position at the boundary -/

namespace PerturbationOver

variable (h : PerturbationOver R 𝒰 Λ)
include h

variable {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough}
  {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F hF.2 y hy} {V : Set R.S.A.Obj}

include hft in
/-- **The branches of the solutions are transversal to the boundary.** At a solution over which a branch has reduced codimension one the building has two floors. -/
theorem isTransversal (hV : V ⊆ classPart R 𝒰 a) : R.S.A.baseEP.IsTransversal V (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) hF.2 hsec o) := by
  rintro y ⟨hyV, hpos⟩ hys g hg hcod
  obtain ⟨x, rfl⟩ : ∃ x : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 x = y := ⟨R.S.A.X.PObj.levelMk 1 y (mem_iInter.1 hys 1), R.S.A.X.PObj.levelVal_levelMk 1 _ _⟩
  have h0 : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) := by
    have h1 : (0 : ℚ) < modelTheta R Λ (R.S.A.X.PObj.levelVal 1 x) := hpos
    exact_mod_cast h1
  obtain ⟨K⟩ := h.nonempty_kernelBranching hF hft (hV hyV) h0
  obtain ⟨L, hL, rfl⟩ := exists_linOr_of_mem_support hF hsec o K K.mem_U hys hg
  obtain ⟨p, S, hS, hLS⟩ := exists_reads_of_mem_support hF hsec K K.mem_U hys hL
  obtain ⟨h1, h2⟩ := h.generalPos_classPart (hV hyV) h0
  rw [show R.S.A.X.PObj.levelMk 1 (R.S.A.X.PObj.levelVal 1 x) h1 = x from R.S.A.X.PObj.levelVal_injective 1 (R.S.A.X.PObj.levelVal_levelMk 1 _ h1)] at h2
  exact (hasReducedCodim_linOr_iff (isTame_rep R) hF.2 hys _ hS hLS (h2 L hL) 1).1 hcod

/-! ## 4. Stokes' theorem -/

variable {m : ℕ} (hm : 0 < m) (hV : V ⊆ indexClassPart R 𝒰 a (m + 1 : ℕ)) (ho : IsOrientationOver (isTame_rep R) hF hft hsec V o) (hcpt : IsCompact (R.S.A.X.π '' (V ∩ EpGroupoid.supp (modelTheta R Λ))))

/-- **The boundary measure of the solutions in `V`**, for a form `η` of degree `m`. -/
def boundaryMeasure (η : R.S.A.baseEP.epFormsInfty m) : @SignedMeasure (R.S.A.baseEP.bdOver V (modelTheta R Λ)) (R.S.A.baseEP.bdSigma m V (modelTheta R Λ)) :=
  (h.tameOrientedOver_of_orientation hV ho).boundaryMeasure R.S.A.baseEP hm hcpt η

/-- **The solutions with more than two floors have measure zero in the boundary.** -/
theorem boundaryMeasure_corners (η : R.S.A.baseEP.epFormsInfty m) {D : Set (R.S.A.baseEP.bdOver V (modelTheta R Λ))} (hD : MeasurableSet[R.S.A.baseEP.bdSigma m V (modelTheta R Λ)] D)
    (hd : ∀ q ∈ D, ∀ (y : R.S.A.Obj) (α : Building H 3 (δ.δ 0).δ), R.S.A.X.π y = q.1 → R.g y = buildingClass δ α → α.data.top ≠ 1) : h.boundaryMeasure hm hV ho hcpt η D = 0 := by
  refine (h.tameOrientedOver_of_orientation hV ho).boundaryMeasure_corners R.S.A.baseEP hm hcpt (h.isTransversal (hF := hF) (hft := hft) (hV.trans (indexClassPart_subset _))) η hD (disjoint_left.2 fun q hq ⟨y, hy, hy1⟩ => ?_)
  obtain ⟨α, hα⟩ := exists_g_eq R y
  exact hd q hq y α hy hα ((degIndex_eq_top hα).symm.trans hy1)

/-- **Stokes' theorem with the boundary as a sum over the faces**, if the labels of all solutions in the class `a` with two floors lie in the finite set `N`. -/
theorem stokes_faces_of (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (N : Finset (Multiset (BClass H) × Multiset (BClass H))) (hN : ∀ α : Building H 3 (δ.δ 0).δ, α.cls = a → IsSolutionFor 𝒰 Λ α → α.faceLabel ∈ N) (η : R.S.A.baseEP.epFormsInfty m) :
    let h1 := h.tameOrientedOver_of_orientation hV ho
    (R.S.A.baseEP.epFormsInftyEval (m + 1)).tameBranchedIntegral (Nat.succ_pos m) (h1.isBranched hcpt) (h1.isCompactBranched hcpt) h1.isOrientation h1.exists_represents (R.S.A.baseEP.epFormsInftyD m η) =
      ∑ l ∈ N, h.boundaryMeasure hm hV ho hcpt η (R.S.A.baseEP.face V (modelTheta R Λ) (objLabel R) l) := by
  intro h1
  refine h1.stokes_faces R.S.A.baseEP hm hcpt (h.isTransversal (hF := hF) (hft := hft) (hV.trans (indexClassPart_subset _))) (isFaceLabel_objLabel h1) _ (fun y hy _ => ?_) η
  have h2 := (supp_boundaryTheta_subset _ hy).2
  rw [supp_indicator] at h2
  obtain ⟨h3, β, h4, h5⟩ := (hV h2.1).1
  have h6 : R.g y = buildingClass δ β.1 := h4.symm.trans ((buildingClass_eq_iff (α' := β.1) β.2).2 ⟨Building.Iso.refl _⟩).symm
  have h7 : 0 < pullΛ R Λ (R.F y) := by
    have h8 : (0 : ℚ) < modelTheta R Λ y := h2.2
    exact_mod_cast h8
  exact objLabel_eq h6 ▸ hN β.1 h5 ⟨h6 ▸ h3, by rw [← pullΛ_section hR hF.1.1.1 Λ h6]; exact h7⟩

end PerturbationOver

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ)
include h

variable {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough}
  {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F hF.2 y hy} {V : Set R.S.A.Obj}

variable {m : ℕ} (hm : 0 < m) (hV : V ⊆ indexClassPart R 𝒰 a (m + 1 : ℕ)) (ho : IsOrientationOver (isTame_rep R) hF hft hsec V o) (hcpt : IsCompact (R.S.A.X.π '' (V ∩ EpGroupoid.supp (modelTheta R Λ))))

/-- **The boundary measure of the solutions in `V`**, for a form `η` of degree `m`. -/
abbrev boundaryMeasure (η : R.S.A.baseEP.epFormsInfty m) : @SignedMeasure (R.S.A.baseEP.bdOver V (modelTheta R Λ)) (R.S.A.baseEP.bdSigma m V (modelTheta R Λ)) := h.over.boundaryMeasure hm hV ho hcpt η

omit h in
/-- **The points of a face**: they are the orbits in the boundary over buildings with two floors and with the given classes of pieces on the floors. -/
theorem mem_face_iff {l : Multiset (BClass H) × Multiset (BClass H)} {q : R.S.A.baseEP.bdOver V (modelTheta R Λ)} {y : R.S.A.Obj} (hy : R.S.A.X.π y = q.1) {α : Building H 3 (δ.δ 0).δ} (hα : R.g y = buildingClass δ α) :
    q ∈ R.S.A.baseEP.face V (modelTheta R Λ) (objLabel R) l ↔ α.data.top = 1 ∧ α.faceLabel = l := by
  rw [← degIndex_eq_top hα, ← objLabel_eq hα]
  refine ⟨fun ⟨z, h1, h2, h3⟩ => ?_, fun h1 => ⟨y, hy, h1⟩⟩
  obtain ⟨φ, rfl, rfl⟩ := R.S.A.X.π_eq_π_iff.1 (h1.trans hy.symm)
  exact ⟨(EP.degIndex_eq_of_π (A := R.S.A.baseEP) (h1.trans hy.symm)).symm.trans h2, (objLabel_mor φ).symm.trans h3⟩

/-- **Stokes' theorem for the solutions in a class, with the boundary as a sum over the faces.** The solutions in the open saturated part `V` of index `m + 1` of the class `a` are a branched suborbifold `S` of dimension `m + 1`, oriented by `o`; let it be compact. Then
`∫_S dη = ∑ μ_η(face (N₀, N₁))`, where the sum runs over the finitely many pairs of multisets of classes which occur as the classes of the pieces on the two floors of a solution. -/
theorem stokes_faces (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hc : ModuliCompact δ) (η : R.S.A.baseEP.epFormsInfty m) :
    let h1 := h.tameOrientedOver_of_orientation hV ho
    (R.S.A.baseEP.epFormsInftyEval (m + 1)).tameBranchedIntegral (Nat.succ_pos m) (h1.isBranched hcpt) (h1.isCompactBranched hcpt) h1.isOrientation h1.exists_represents (R.S.A.baseEP.epFormsInftyD m η) =
      ∑ l ∈ h.faceLabels hc a, h.boundaryMeasure hm hV ho hcpt η (R.S.A.baseEP.face V (modelTheta R Λ) (objLabel R) l) :=
  h.over.stokes_faces_of hm hV ho hcpt hR _ (fun α h1 h2 => (h.finite_faceLabels hc a).mem_toFinset.2 ⟨α, h1, h2, rfl⟩) η

/-- **For a closed form the sum over the faces is zero.** For the whole part `V = indexClassPart R 𝒰 a (m + 1)` the compactness is `isCompact_support_index`. -/
theorem sum_faces_eq_zero (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hc : ModuliCompact δ) (η : R.S.A.baseEP.epFormsInfty m) (hη : R.S.A.baseEP.epFormsInftyD m η = 0) :
    ∑ l ∈ h.faceLabels hc a, h.boundaryMeasure hm hV ho hcpt η (R.S.A.baseEP.face V (modelTheta R Λ) (objLabel R) l) = 0 := by
  rw [← h.stokes_faces hm hV ho hcpt hR hc η, hη]
  simp [FormEval.tameBranchedIntegral, FormEval.concreteBranchedIntegral, branchedIntegral]

end ConsistentPerturbation

end SFT
