import SFT.Orientation.VariationsTransfer
import SFT.Orientation.VariationsSupport
import SFT.Orientation.VariationsSplit

/-!
# The values at the anchors of a glued building with thin necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §2.1.

Let `y` be a building with one floor and without nodes, isomorphic to the member `Ψ'(p₀')` of a chart `X'` centred at a building with several floors, and let `F` be a set of points with constraints on the trivial cylinders of `X'`.

* `ChartData.HasThinNecks`: the maps of `p₀'` off the discs and its deformation parameters are those of the centre, and the constants of the plumbing are at most `ε` and not `0`.
* **`ChartData.exists_piece_bound`**: the bound for the fields on the pieces of `X'`.
* **`CentreSetup.bijective_glConL`**, `CentreSetup.glFree_isTransversal`: the maps of `y` are transversal to the constraints which come from points of `X'`.
* **`exists_thin_anchorVal`**: the values which come from the anchors are at most half of the constraints at the points `F`, if the necks are thin; **`exists_thin_injective`**: then `1 + t R` is injective for `0 ≤ t ≤ 1`, `R` the compensation of these values.

The bound `ε₀` depends on `X'` and `F`, and not on `y`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure FrozenBase LocalFamily Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The pieces of the building at the face -/

namespace ChartData

/-- **The member `p₀'` of the chart has thin necks**: the maps off the discs and the deformation parameters are those of the centre, all nodal pairs are glued, and the constants of the plumbing are at most `ε`. -/
def HasThinNecks (X' : ChartData δ) (p₀' : X'.Sp 0) (ε : ℝ) : Prop :=
  (∀ x, Perturbation.Change.OffDiscs X' x → x ∉ X'.B.punct → uOf p₀' x = uOf X'.center x) ∧ p₀'.2 = 0 ∧ ∀ c' x, (frozenBase (short_exponential (X'.𝓕.T.F c')) (X'.𝓕.parO p₀' c')).c₀.at' x ≠ 0 ∧ ‖(frozenBase (short_exponential (X'.𝓕.T.F c')) (X'.𝓕.parO p₀' c')).c₀.at' x‖ ≤ ε

/-- **The bound on the pieces of the building at the face.** -/
theorem exists_piece_bound (X' : ChartData δ) (hsp : ∀ c, IsSplit (X'.𝓕.S.G c).𝔡) :
    ∃ K, 0 ≤ K ∧ ∀ (ε : ℝ) (p₀' : X'.Sp 0), p₀' ∈ X'.O → 0 ≤ ε → ε ≤ 1 / 64 → K * ε ≤ 1 / 2 → X'.HasThinNecks p₀' ε →
      ∀ (c' : X'.I) (w : NeckSpace (X'.𝓕.parO p₀' c')) (U : ((X'.𝓕.T.F c').surf .exponential (X'.𝓕.parO p₀' c')).X.S → E2) (T : ℝ), SmoothVectorField U →
      IsDbar ((X'.𝓕.T.F c').surf .exponential (X'.𝓕.parO p₀' c')).X.j U ((neckVar (X'.𝓕.parO p₀' c') (X'.𝓕.T.isUniformizing c')).A w).val →
      (∀ p ∈ (markedPieces X'.B X'.P c').marks, ¬ X'.B.IsTrivialCyl (⟨c', p⟩ : (NodedSurface.sigma X'.Y).S) → pullF (frozenBase (short_exponential (X'.𝓕.T.F c')) (X'.𝓕.parO p₀' c')) U p = 0) → 0 ≤ T →
      (∀ p ∈ (markedPieces X'.B X'.P c').marks, X'.B.IsTrivialCyl (⟨c', p⟩ : (NodedSurface.sigma X'.Y).S) → ‖pullF (frozenBase (short_exponential (X'.𝓕.T.F c')) (X'.𝓕.parO p₀' c')) U p‖ ≤ T) →
      ∀ i p, (⟨c', p⟩ : (NodedSurface.sigma X'.Y).S) ∈ X'.A.Υ i → ‖pullF (frozenBase (short_exponential (X'.𝓕.T.F c')) (X'.𝓕.parO p₀' c')) U p‖ ≤ K * ε * T := by
  classical
  have key : ∀ c', ∃ K, 0 ≤ K ∧ ∀ (ε : ℝ) (o₀ : (X'.𝓕.T.F c').O), 0 ≤ ε → ε ≤ 1 / 64 → K * ε ≤ 1 / 2 → o₀.1.2 = 0 → (∀ x, (frozenBase (short_exponential (X'.𝓕.T.F c')) o₀).c₀.at' x ≠ 0 ∧ ‖(frozenBase (short_exponential (X'.𝓕.T.F c')) o₀).c₀.at' x‖ ≤ ε) →
      ∀ (w : NeckSpace o₀) (U : ((X'.𝓕.T.F c').surf .exponential o₀).X.S → E2) (T : ℝ), SmoothVectorField U → IsDbar ((X'.𝓕.T.F c').surf .exponential o₀).X.j U ((neckVar o₀ (X'.𝓕.T.isUniformizing c')).A w).val →
      (∀ p ∈ (markedPieces X'.B X'.P c').marks, ¬ X'.B.IsTrivialCyl (⟨c', p⟩ : (NodedSurface.sigma X'.Y).S) → pullF (frozenBase (short_exponential (X'.𝓕.T.F c')) o₀) U p = 0) → 0 ≤ T →
      (∀ p ∈ (markedPieces X'.B X'.P c').marks, X'.B.IsTrivialCyl (⟨c', p⟩ : (NodedSurface.sigma X'.Y).S) → ‖pullF (frozenBase (short_exponential (X'.𝓕.T.F c')) o₀) U p‖ ≤ T) →
      ∀ i p, (⟨c', p⟩ : (NodedSurface.sigma X'.Y).S) ∈ X'.A.Υ i → ‖pullF (frozenBase (short_exponential (X'.𝓕.T.F c')) o₀) U p‖ ≤ K * ε * T := fun c' => by
    have hst := isStable_markedPieces X'.hB X'.finite_condP X'.disjoint_condP X'.stable c'
    have hadm := admissible_markedPieces X'.hB X'.finite_condP X'.disjoint_condP c'
    have hZ : (markedPieces X'.B X'.P c').Z.Finite := hadm.finite.union (General.finite_nodalPts _)
    obtain ⟨𝒜⟩ := exists_discAtlas (markedPieces X'.B X'.P c').X.j hZ
    have hol : holFields (markedPieces X'.B X'.P c').X.j (markedPieces X'.B X'.P c').Z = ⊥ := (Submodule.eq_bot_iff _).2 fun ξ hξ => MarkedSurface.dbar_injective_of_stable hst hξ.1 hξ.2
    let S : Set (X'.Y c').S := {p | X'.B.IsTrivialCyl (⟨c', p⟩ : (NodedSurface.sigma X'.Y).S)}
    have hS : IsClopen S := BuildingData.isClopen_trivialCyl.preimage continuous_sigmaMk
    have hoffm : ∀ p ∈ (markedPieces X'.B X'.P c').marks, ∀ x, p ∉ (X'.𝓕.T.F c').𝒟.cdisk x 1 := fun p hp x hx => (X'.𝓕.T.F c').off_marks.le_bot ⟨mem_union.2 ⟨x, hx⟩, hp⟩
    let Υ : Finset (X'.Y c').S := (Finset.univ.biUnion X'.A.Υ).preimage (fun p => (⟨c', p⟩ : (NodedSurface.sigma X'.Y).S)) (sigma_mk_injective (β := fun c => (X'.Y c).S)).injOn
    obtain ⟨K, hK, h⟩ := exists_anchor_bound (F := X'.𝓕.T.F c') (X'.𝓕.T.isUniformizing c') hZ (X'.𝓕.pieceVar c') (X'.𝓕.pieceVar_val c') 𝒜 hol (κ := 1) one_ne_zero
      (fun p hp => hp.elim (fun h => Or.inr (hoffm p h)) Or.inl) hS (X'.𝓕.splitsOff_piece c' (hsp c') hS) Υ
    refine ⟨K, hK, fun ε o₀ h1 h2 h3 h4 h5 w U T hU hd hU0 hT hUT i p hp => ?_⟩
    have a1 := h ε o₀ h1 h2 h3 h4 h5 w U T hU (by rw [one_smul]; exact hd) (fun p hp hn hpS => hU0 p (hp.resolve_right hn) hpS) hT (fun p hp hn hpS => hUT p (hp.resolve_right hn) hpS)
    exact a1.1 p (Finset.mem_preimage.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hp⟩)) (fun x hx => X'.anchor_off i _ hp (mem_union.2 ⟨x, hx⟩)) (X'.anchor_spec i _ hp).1
  choose K hK h using key
  have hle : ∀ c', K c' ≤ ∑ c, K c := fun c' => Finset.single_le_sum (fun c _ => hK c) (Finset.mem_univ c')
  refine ⟨∑ c, K c, Finset.sum_nonneg fun c _ => hK c, fun ε p₀' hp' h1 h2 h3 hth c' w U T hU hd hU0 hT hUT i p hp => ?_⟩
  refine (h c' ε (X'.𝓕.parO p₀' c') h1 h2 ((mul_le_mul_of_nonneg_right (hle c') h1).trans h3) ((congrArg Prod.snd (optO_val _ ((X'.goodAt hp').param c'))).trans (congrFun hth.2.1 c')) (hth.2.2 c') w U T hU hd hU0 hT hUT i p hp).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hle c') h1) hT

/-- **The derivative of the constraint** at a point `z` of the building at the centre: the component normal to the submanifold, and the `ℝ`-component if `z` is of the second kind. -/
def conTan (X' : ChartData δ) (z : (NodedSurface.sigma X'.Y).S) : E2 →L[ℝ] RN (X'.K.type z).d × (Fin (levN X' z) → ℝ) :=
  (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, RN (X'.K.type z).d) (fun x => (X'.K.type z).H.h (X'.B.u x)) z : E2 →L[ℝ] RN (X'.K.type z).d).prod (ContinuousLinearMap.pi fun _ => (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) X'.B.a z : E2 →L[ℝ] ℝ))

theorem conTan_bijective (X' : ChartData δ) (h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u) {z : (NodedSurface.sigma X'.Y).S} (hz : z ∈ X'.K.pts) : Bijective (X'.conTan z) := by
  have hs := h'.smooth _ (con_notMem_pts hz)
  have ha := hs.1.mdifferentiableAt (by simp)
  have hu := hs.2.mdifferentiableAt (by simp)
  have hc := (X'.con z hz).2.2.1
  rcases hl : (X'.K.type z).lev with _ | r
  · have e : IsEmpty (Fin (levN X' z)) := by rw [levN, hl]; exact Fin.isEmpty
    have h2 := (hc.first hl).2
    exact ⟨fun v w hvw => h2.1 (congrArg Prod.fst hvw), fun p => (h2.2 p.1).imp fun v hv => Prod.ext hv (Subsingleton.elim _ _)⟩
  · have e : levN X' z = 1 := by rw [levN, hl]; rfl
    have h2 := (hc.second r hl).2.2
    have hq : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, RN (X'.K.type z).d) (fun x => (X'.K.type z).H.h (X'.B.u x)) z := (((X'.K.type z).H.hasMFDerivAt (X'.B.u z)).comp (z : (NodedSurface.sigma X'.Y).S) hu.hasMFDerivAt).mdifferentiableAt
    have hp : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN (X'.K.type z).d) (fun x => (X'.B.a x, (X'.K.type z).H.h (X'.B.u x))) z
        ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) X'.B.a z : E2 →L[ℝ] ℝ).prod (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, RN (X'.K.type z).d) (fun x => (X'.K.type z).H.h (X'.B.u x)) z : E2 →L[ℝ] _)) :=
      ⟨(ha.prodMk_space hq).continuousAt, ha.hasMFDerivAt.2.prodMk hq.hasMFDerivAt.2⟩
    have h3 : ∀ v, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN (X'.K.type z).d) (fun x => (X'.B.a x, (X'.K.type z).H.h (X'.B.u x))) z : E2 →L[ℝ] _) v =
        ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) X'.B.a z : E2 →L[ℝ] ℝ) v, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, RN (X'.K.type z).d) (fun x => (X'.K.type z).H.h (X'.B.u x)) z : E2 →L[ℝ] _) v) := fun v =>
      congrArg (fun T : E2 →L[ℝ] _ => T v) hp.mfderiv
    refine ⟨fun v w hvw => h2.1 ?_, fun p => ?_⟩
    · exact (h3 v).trans ((Prod.ext (congrFun (congrArg Prod.snd hvw) ⟨0, by omega⟩) (congrArg Prod.fst hvw)).trans (h3 w).symm)
    · obtain ⟨v, hv⟩ := h2.2 (p.2 ⟨0, by omega⟩, p.1)
      have h4 := (h3 v).symm.trans hv
      refine ⟨v, Prod.ext (congrArg Prod.snd h4) (funext fun j => (congrArg Prod.fst h4).trans (congrArg p.2 (Fin.ext ?_)))⟩
      have := j.2; change 0 = j.1; omega

end ChartData

section All

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀)
  {X' : ChartData δ} {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)



namespace CentreSetup

/-! ## 2. Transversality at the points of the glued building -/

/-- **The constraint at the point of `y` which corresponds to `z`**, on the derivative of the maps of `y`: it is the constraint at `z` for the maps at the centre of `X'`, composed with an isomorphism. -/
theorem exists_glConL_tan (hr : ∀ l, p₀'.1.1 l ≠ 0) (hv : ∀ x, Perturbation.Change.OffDiscs X' x → x ∉ X'.B.punct → uOf p₀' x = uOf X'.center x) (h0 : p₀'.2 = 0) (h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u) {z : (NodedSurface.sigma X'.Y).S} (hz : z ∈ X'.K.pts) :
    ∃ T : E2 →L[ℝ] E2, Bijective T ∧ (∀ Y : S.T.i.X.Srf.S → E2, T ((1 / 2 : ℝ) • S.T.i.X.Srf.j.J (S.glPoint C z) (Y (S.glPoint C z))) = (1 / 2 : ℝ) • (NodedSurface.sigma X'.Y).j.J z (S.glFld C Y z)) ∧
      ∀ v : E2, S.glConL C z (S.T.i.X.Srf.d (ambMap (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u) (S.glPoint C z) v) = X'.conTan z (T v) := by
  obtain ⟨h1, h2⟩ := ChartData.off_con hz
  obtain ⟨T, t1, t2, t3, t4⟩ := S.exists_deriv_glPoint C hr hv h0 h' h1 h2
  refine ⟨T, t1, t2, fun v => ?_⟩
  have hs := S.h.smooth _ (Corr.notMem_pts S C (S.corrOf C h1 h2))
  have ha := hs.1.mdifferentiableAt (by simp)
  have hu := hs.2.mdifferentiableAt (by simp)
  refine (congrArg (S.glConL C z) (d_ambMap_eq S.𝒜 (y := S.glPoint C z) ha hu v)).trans ?_
  refine Prod.ext ((trL_tan S.𝒜.emb _ _ _).trans ?_) (funext fun _ => t3 v)
  refine Eq.trans ?_ (t4 (X'.K.type z).H.h (X'.K.type z).H.smooth v)
  exact congrArg (fun T : E2 →L[ℝ] _ => T v) ((((X'.K.type z).H.hasMFDerivAt (S.T.i.X.B.u (S.glPoint C z))).comp (S.glPoint C z) hu.hasMFDerivAt).mfderiv).symm

/-- **The maps of `y` are transversal to the constraints which come from points of `X'`.** -/
theorem bijective_glConL (hr : ∀ l, p₀'.1.1 l ≠ 0) (hv : ∀ x, Perturbation.Change.OffDiscs X' x → x ∉ X'.B.punct → uOf p₀' x = uOf X'.center x) (h0 : p₀'.2 = 0) (h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u) {z : (NodedSurface.sigma X'.Y).S} (hz : z ∈ X'.K.pts) :
    Bijective (S.glConL C z ∘L (S.T.i.X.Srf.d (ambMap (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u) (S.glPoint C z) : E2 →L[ℝ] ℝ × (Fin S.T.i.X.N → ℝ))) := by
  obtain ⟨T, t1, -, t3⟩ := S.exists_glConL_tan C hr hv h0 h' hz
  exact (show ⇑(S.glConL C z ∘L (S.T.i.X.Srf.d (ambMap (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u) (S.glPoint C z) : E2 →L[ℝ] ℝ × (Fin S.T.i.X.N → ℝ))) = X'.conTan z ∘ T from funext t3) ▸ (X'.conTan_bijective h' hz).comp t1

theorem glFree_isTransversal {F : Finset (NodedSurface.sigma X'.Y).S} (hF : F ⊆ X'.K.pts) (hr : ∀ l, p₀'.1.1 l ≠ 0) (hv : ∀ x, Perturbation.Change.OffDiscs X' x → x ∉ X'.B.punct → uOf p₀' x = uOf X'.center x) (h0 : p₀'.2 = 0) (h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u) :
    (S.glFree C F hF).IsTransversal (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u := fun z => S.bijective_glConL C hr hv h0 h' (hF z.2)

/-! ## 3. The bound at the glued building -/

/-- The field on the pieces is `0` at a point, if `Y` is `0` at the corresponding point. -/
theorem glFld_eq_zero (h0 : p₀'.2 = 0) {x : (NodedSurface.sigma X'.Y).S} (hx : Perturbation.Change.OffDiscs X' x) {Y : S.T.i.X.Srf.S → E2} (hY : Y (S.glPoint C x) = 0) : S.glFld C Y x = 0 := by
  obtain ⟨T, -, -, hT2, -⟩ := exists_glBack (F := X'.𝓕.T.F x.1) (X'.𝓕.parO p₀' x.1) (ChartData.parO_snd_eq_zero hp' h0 x.1) (S.glEmb C x.1) (p := x.2) fun z hz => hx (mem_union.2 ⟨z, hz⟩)
  have h1 := hT2 Y
  rw [S.glEmb_q C hx, hY, map_zero] at h1
  exact h1

variable [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S]

/-- **The equation `∂̄Y = 𝒱 (w)` on the pieces of `X'`.** -/
theorem isDbar_pull_glEmb {Y : S.T.i.X.Srf.S → E2} (hY : SmoothVectorField Y) {w : NeckVars X'.𝓕 p₀'} (hd : IsDbar S.T.i.X.Srf.j Y (C.glVar.A w).val) (c' : X'.I) :
    IsDbar (X'.glPieces p₀' c').j ((S.glEmb C c').pullV Y) ((neckVar (X'.𝓕.parO p₀' c') (X'.𝓕.T.isUniformizing c')).A (w c')).val := by
  have h1 := (S.glEmb C c').isDbar_pull (X := S.T.i.X.Srf.conn) hY hd
  let r := HolEmb.ofDiffeo (g := (NodalSurface.Iso.refl (X'.glPieces p₀' c')).φ) (NodalSurface.Iso.refl (X'.glPieces p₀' c')).holo
  have h2 := DomainVar.pullΩ_pullSigma C.glIso (fun c' => neckVarN (X'.𝓕.parO p₀' c') (X'.𝓕.T.isUniformizing c')) (S.glEmb C c') c' r (fun y => C.glIso.φ.apply_symm_apply _) w
  have h3 := h2.trans ((HolEmb.pullΩ_of_id r (fun _ => rfl) _).trans (neckVarN_A (X'.𝓕.parO p₀' c') (X'.𝓕.T.isUniformizing c') (w c')))
  exact (congrArg (fun A : Omega01 (X'.glPieces p₀' c').j => IsDbar (X'.glPieces p₀' c').j ((S.glEmb C c').pullV Y) A.val) h3).mp h1

/-- The marked points of the glued surface which come from the marked points of `X'`. -/
theorem glPoint_mem_glVar {c' : X'.I} {p : (X'.Y c').S} (hp : p ∈ (markedPieces X'.B X'.P c').marks) : S.glPoint C ⟨c', p⟩ ∈ C.glIso.φ ⁻¹' {x | x.2 ∈ ((X'.𝓕.T.F x.1).surf .exponential (X'.𝓕.parO p₀' x.1)).Z} := by
  obtain ⟨l, hl⟩ := mem_iUnion.1 hp
  refine (iff_of_eq (congrArg (· ∈ {x : (NodedSurface.sigma (X'.glPieces p₀')).S | x.2 ∈ ((X'.𝓕.T.F x.1).surf .exponential (X'.𝓕.parO p₀' x.1)).Z}) (S.glIso_glPoint C ⟨c', p⟩))).2 ?_
  exact Or.inl (mem_iUnion.2 ⟨l, p, hl, rfl⟩)

theorem _root_.SFT.ChartData.offDiscs_of_mark {c' : X'.I} {p : (X'.Y c').S} (hp : p ∈ (markedPieces X'.B X'.P c').marks) : Perturbation.Change.OffDiscs X' (⟨c', p⟩ : (NodedSurface.sigma X'.Y).S) := fun h => (X'.𝓕.T.F c').off_marks.le_bot ⟨h, hp⟩

end CentreSetup

/-- **The values at the anchors are small, if the necks are thin.** Let `F` be a set of points with constraints on the trivial cylinders of `X'`. Then there is `ε₀ > 0`, which depends only on `X'` and `F`: let the necks of `p₀'` be thin with `ε₀`, and let `Y` be a field on `y` with `∂̄Y = 𝒱 (w)`, `w` a variation of the glued surface, which is `0` at the marked points of `X'` not in `F`. If the constraints of `½ j Y` at the points of `F` are at most `T`, then the values which come from the anchors are at most `T / 2`. -/
theorem exists_thin_anchorVal (X' : ChartData δ) (h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u) (hsp : ∀ c, IsSplit (X'.𝓕.S.G c).𝔡) (F : Finset (NodedSurface.sigma X'.Y).S) (hF : F ⊆ X'.K.pts) (hFc : ∀ z ∈ F, X'.B.IsTrivialCyl z) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀) {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)
      [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S], (∀ l, p₀'.1.1 l ≠ 0) → X'.HasThinNecks p₀' ε₀ → ∀ (w : NeckVars X'.𝓕 p₀') (Y : S.T.i.X.Srf.S → E2) (T : ℝ), SmoothVectorField Y → IsDbar S.T.i.X.Srf.j Y (C.glVar.A w).val →
      (∀ c' (p : (X'.Y c').S), p ∈ (markedPieces X'.B X'.P c').marks → (⟨c', p⟩ : (NodedSurface.sigma X'.Y).S) ∉ F → Y (S.glPoint C ⟨c', p⟩) = 0) → 0 ≤ T →
      (∀ z, ‖(S.glFree C F hF).tan (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u z ((1 / 2 : ℝ) • S.T.i.X.Srf.j.J ((S.glFree C F hF).pt z) (Y ((S.glFree C F hF).pt z)))‖ ≤ T) →
      ∀ z, ‖anchorVal (S.glFree C F hF) (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u Y z‖ ≤ T / 2 := by
  classical
  obtain ⟨K, hK, hb⟩ := X'.exists_piece_bound hsp
  -- the fields at the points of `F` are bounded by the constraints
  have c1 : ∀ z : F, ∃ c, 0 ≤ c ∧ ∀ t : E2, ‖t‖ ≤ c * ‖X'.conTan z ((1 / 2 : ℝ) • (NodedSurface.sigma X'.Y).j.J z t)‖ := fun z => by
    obtain ⟨M, -, hM⟩ := ((X'.conTan z : E2 →L[ℝ] _) : E2 →ₗ[ℝ] RN (X'.K.type z).d × (Fin (levN X' z) → ℝ)).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 (X'.conTan_bijective h' (hF z.2)).1)
    let j : E2 →L[ℝ] E2 := (NodedSurface.sigma X'.Y).j.J z
    refine ⟨2 * ‖j‖ * M, by positivity, fun t => ?_⟩
    have e1 : t = -(2 : ℝ) • j ((1 / 2 : ℝ) • j t) := by
      have e2 : j (j t) = -t := congrArg (fun T : E2 →L[ℝ] E2 => T t) ((NodedSurface.sigma X'.Y).j.sq z)
      rw [map_smul, e2, smul_smul, smul_neg]; norm_num
    have e3 : ‖(1 / 2 : ℝ) • j t‖ ≤ M * ‖X'.conTan z ((1 / 2 : ℝ) • j t)‖ := by simpa using hM.le_mul_dist ((1 / 2 : ℝ) • j t) 0
    calc ‖t‖ = 2 * ‖j ((1 / 2 : ℝ) • j t)‖ := by conv_lhs => rw [e1, norm_smul]
                                                 norm_num
      _ ≤ 2 * (‖j‖ * (M * ‖X'.conTan z ((1 / 2 : ℝ) • j t)‖)) := by gcongr; exact (j.le_opNorm _).trans (by gcongr)
      _ = _ := by ring
  choose c hc hcb using c1
  -- the derivatives of the `ℝ`-component at the anchors
  let da : (NodedSurface.sigma X'.Y).S → E2 →L[ℝ] ℝ := fun x => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) X'.B.a x
  let jj : (NodedSurface.sigma X'.Y).S → E2 →L[ℝ] E2 := fun x => (NodedSurface.sigma X'.Y).j.J x
  let m : (NodedSurface.sigma X'.Y).S → ℝ := fun x => ‖da x‖ * (1 / 2 * ‖jj x‖)
  have hm : ∀ x, 0 ≤ m x := fun x => mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))
  have hmb : ∀ (x : (NodedSurface.sigma X'.Y).S) (t : E2), ‖da x ((1 / 2 : ℝ) • jj x t)‖ ≤ m x * ‖t‖ := fun x t => by
    have e1 : ‖(1 / 2 : ℝ) • jj x t‖ ≤ 1 / 2 * (‖jj x‖ * ‖t‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left ((jj x).le_opNorm t) (by norm_num)
    refine (((da x).le_opNorm _).trans (mul_le_mul_of_nonneg_left e1 (norm_nonneg _))).trans (le_of_eq ?_)
    change _ = ‖da x‖ * (1 / 2 * ‖jj x‖) * ‖t‖; ring
  let A : Finset (NodedSurface.sigma X'.Y).S := Finset.univ.biUnion X'.A.Υ
  let c₀ : ℝ := ∑ z, c z
  let m₀ : ℝ := ∑ x ∈ A, m x
  have hc₀ : 0 ≤ c₀ := Finset.sum_nonneg fun z _ => hc z
  have hm₀ : 0 ≤ m₀ := Finset.sum_nonneg fun x _ => hm x
  let ε₀ : ℝ := min (1 / 64) (1 / (2 * (K + m₀ * K * c₀ + 1)))
  have hD : 0 < 2 * (K + m₀ * K * c₀ + 1) := by positivity
  have hε : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε2 : (K + m₀ * K * c₀ + 1) * ε₀ ≤ 1 / 2 := by
    have h1 : ε₀ ≤ 1 / (2 * (K + m₀ * K * c₀ + 1)) := min_le_right _ _
    rw [le_div_iff₀ hD] at h1; linarith
  have hKε : K * ε₀ ≤ 1 / 2 := by nlinarith [mul_nonneg (mul_nonneg hm₀ hK) hc₀, mul_nonneg (mul_nonneg (mul_nonneg hm₀ hK) hc₀) hε.le]
  have hKε2 : m₀ * K * c₀ * ε₀ ≤ 1 / 2 := by nlinarith [mul_nonneg hK hε.le]
  refine ⟨ε₀, hε, fun {y₀ hy₀} S {p₀' hp' Φ₀} C _ _ hr hth w Y T hY hd hY0 hT hYT z => ?_⟩
  obtain ⟨hv, h0, -⟩ := id hth
  -- the bound at the points of `F`
  have b1 : ∀ z : F, ‖S.glFld C Y z‖ ≤ c₀ * T := fun z => by
    obtain ⟨R, -, r2, r3⟩ := S.exists_glConL_tan C hr hv h0 h' (hF z.2)
    have e1 : X'.conTan z ((1 / 2 : ℝ) • (NodedSurface.sigma X'.Y).j.J z (S.glFld C Y z)) = (S.glFree C F hF).tan (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u z ((1 / 2 : ℝ) • S.T.i.X.Srf.j.J ((S.glFree C F hF).pt z) (Y ((S.glFree C F hF).pt z))) := (congrArg _ (r2 Y)).symm.trans (r3 _).symm
    have e2 := hcb z (S.glFld C Y z)
    rw [e1] at e2
    exact (e2.trans (mul_le_mul_of_nonneg_left (hYT z) (hc z))).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun z _ => hc z) (Finset.mem_univ z)) hT)
  -- the bound at the anchors
  have b2 : ∀ i, ∀ x ∈ X'.A.Υ i, ‖S.glFld C Y x‖ ≤ K * ε₀ * (c₀ * T) := fun i x hx => by
    refine hb ε₀ p₀' hp' hε.le (min_le_left _ _) hKε hth x.1 (w x.1) ((S.glEmb C x.1).pullV Y) (c₀ * T) ((S.glEmb C x.1).pullV_mem (Z := ∅) (Z' := ∅) (mapsTo_empty _ _) ⟨hY, fun _ h => h.elim⟩).1 (S.isDbar_pull_glEmb C hY hd x.1) (fun p hp hn => ?_) (mul_nonneg hc₀ hT) (fun p hp hn => ?_) i x.2 hx
    · exact S.glFld_eq_zero C h0 (x := ⟨x.1, p⟩) (ChartData.offDiscs_of_mark hp) (hY0 x.1 p hp fun h => hn (hFc _ h))
    · by_cases h : (⟨x.1, p⟩ : (NodedSurface.sigma X'.Y).S) ∈ F
      · exact b1 ⟨_, h⟩
      · exact (congrArg norm (S.glFld_eq_zero C h0 (x := ⟨x.1, p⟩) (ChartData.offDiscs_of_mark hp) (hY0 x.1 p hp h))).le.trans (norm_zero.le.trans (mul_nonneg hc₀ hT))
  have b3 : ∀ x ∈ X'.A.Υ (flo X'.hB z), |(S.T.i.X.Srf.d (ambMap (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u) (S.glPoint C x) ((1 / 2 : ℝ) • S.T.i.X.Srf.j.J (S.glPoint C x) (Y (S.glPoint C x)))).1| ≤ T / 2 := fun x hx => by
    obtain ⟨k1, k2⟩ := ChartData.off_anchor hx
    obtain ⟨R, -, r2, r3, -⟩ := S.exists_deriv_glPoint C hr hv h0 h' k1 k2
    have hs := S.h.smooth _ (CentreSetup.Corr.notMem_pts S C (S.corrOf C k1 k2))
    have e1 := congrArg Prod.fst (d_ambMap_eq S.𝒜 (y := S.glPoint C x) (hs.1.mdifferentiableAt (by simp)) (hs.2.mdifferentiableAt (by simp)) ((1 / 2 : ℝ) • S.T.i.X.Srf.j.J (S.glPoint C x) (Y (S.glPoint C x))))
    have e2 := (e1.trans (r3 _)).trans (congrArg _ (r2 Y))
    have hxA : x ∈ A := Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩
    refine (le_of_eq (congrArg norm e2)).trans ((hmb x _).trans ?_)
    calc m x * ‖S.glFld C Y x‖ ≤ m₀ * (K * ε₀ * (c₀ * T)) := mul_le_mul (Finset.single_le_sum (fun x _ => hm x) hxA) (b2 _ x hx) (norm_nonneg _) hm₀
      _ = m₀ * K * c₀ * ε₀ * T := by ring
      _ ≤ 1 / 2 * T := mul_le_mul_of_nonneg_right hKε2 hT
      _ = T / 2 := by ring
  -- the mean value
  let f : S.T.i.X.Srf.S → ℝ := fun x => (S.T.i.X.Srf.d (ambMap (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u) x ((1 / 2 : ℝ) • S.T.i.X.Srf.j.J x (Y x))).1
  have hcard : (0 : ℝ) < ((X'.A.Υ (flo X'.hB z)).card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 (X'.A.nonempty _))
  have b4 : |(((S.glFree C F hF).Υ z).card : ℝ)⁻¹ * ∑ x ∈ (S.glFree C F hF).Υ z, f x| ≤ T / 2 := by
    rw [S.glFree_sum C hF z f, S.glFree_card C hF z, abs_mul, abs_of_pos (inv_pos.2 hcard), inv_mul_le_iff₀ hcard]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum b3).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul]
  have b5 : ∀ s : ℝ, ‖S.glConL C z (s, 0)‖ ≤ |s| := fun s => by
    have e1 : S.glConL C z (s, 0) = ((0 : RN (X'.K.type z).d), fun _ => s) := Prod.ext (map_zero (trL S.𝒜.emb (X'.K.type z).H (S.T.i.X.B.u (S.glPoint C z)))) rfl
    rw [e1, Prod.norm_def, norm_zero]
    exact max_le (abs_nonneg s) ((pi_norm_le_iff_of_nonneg (abs_nonneg s)).2 fun _ => le_rfl)
  exact (b5 _).trans b4

/-- **`1 + t R` is injective for `0 ≤ t ≤ 1`, if the necks are thin**, `R` the compensation of the values at the anchors, for the constraints which come from points on the trivial cylinders of `X'`. -/
theorem exists_thin_injective (X' : ChartData δ) (h' : (endSystem δ X'.hB).IsSmoothCylMap J.Jtilde X'.B.a X'.B.u) (hsp : ∀ c, IsSplit (X'.𝓕.S.G c).𝔡) (F : Finset (NodedSurface.sigma X'.Y).S) (hF : F ⊆ X'.K.pts) (hFc : ∀ z ∈ F, X'.B.IsTrivialCyl z) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {y₀ : a.S.A.Obj} {hy₀ : y₀ ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hy₀) {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (S.T.i.X.glued S.T.i.X.center S.T.i.X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change S.T.i.X X' hp' Φ₀)
      [Nonempty S.T.i.X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S], (∀ l, p₀'.1.1 l ≠ 0) → X'.HasThinNecks p₀' ε₀ →
      ∀ {Z : Set S.T.i.X.Srf.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {𝒱 : DomainVar S.T.i.X.Srf.j Z V} {R : NeckVars X'.𝓕 p₀' →L[ℝ] NeckVars X'.𝓕 p₀'},
      IsAnchorMap 𝒱 C.glVar (S.glFree C F hF) (emC S.T.i.X.L) S.T.i.X.B.a S.T.i.X.B.u R → Z.Finite → C.glIso.φ ⁻¹' {x | x.2 ∈ ((X'.𝓕.T.F x.1).surf .exponential (X'.𝓕.parO p₀' x.1)).Z} = Z ∪ range (S.glFree C F hF).pt → (∀ p, (S.glFree C F hF).pt p ∉ Z) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ v, v + t • R v = 0 → v = 0 := by
  obtain ⟨ε₀, hε, h⟩ := exists_thin_anchorVal (a := a) (bp := bp) (𝔉 := 𝔉) X' h' hsp F hF hFc
  refine ⟨ε₀, hε, fun {y₀ hy₀} S {p₀' hp' Φ₀} C _ _ hr hth {Z V} _ _ _ _ {𝒱 R} hR hZ hZ' hoff t ht0 ht1 v hvt => ?_⟩
  refine hR.injective_of_small hZ hZ' hoff (S.glFree_isTransversal C hF hr hth.1 hth.2.1 h') (fun v _ Y hY hY0 hd T hT hYT => ?_) ht0 ht1 v hvt
  refine h S C hr hth v Y T hY hd (fun c' p hp hpF => ?_) hT hYT
  have h1 := S.glPoint_mem_glVar C hp
  rw [hZ'] at h1
  refine hY0 _ (h1.resolve_right ?_)
  rintro ⟨z, hz⟩
  exact hpF (S.glPoint_injOn C (ChartData.off_con (hF z.2)).1 (ChartData.offDiscs_of_mark hp) hz ▸ z.2)

end All

end SFT
