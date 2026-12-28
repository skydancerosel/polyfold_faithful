import SFT.Marked.FloorOrientation
import SFT.Marked.PartValue
import SFT.Invariance.CurveSignLaws
import SFT.Marked.FloorSplits

/-!
# The signs at the curves with marked points

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 15 and 18.4.

The signs of the operators at the solutions with `ind D = 1`, and at the solutions with `ind D = 2` and two floors, for the orientations `limDeco`. The number of the marked points is arbitrary.

* `IsPoint`, `IsEndPoint`: these two sets of solutions; `isEndPoint_join_iff`: a building joined from connected curves `v`, `u` along `M ≠ ∅` is an `IsEndPoint` if and only if `v` and `u` are of the first kind;
* **`ConsistentPerturbation.markedSigns`**: the signs have the laws `BranchSigns`; `markedCount`: the signed count of the branches at a building with a decoration;
* `outSign_of_isOrientedProduct`: the sign at a boundary point from the orientation of the floors, if the kernels at the floors have dimension zero;
* **`ConsistentPerturbation.markedCount_join`**: the signed count at a joined building is `- faceSign` times the product of the signed counts at the two curves.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open Building
open ConsistentPerturbation (branchSum)

section Zero

variable {A : SEP.{1}} {f : A.Obj → A.W}

theorem frameSign_zero {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {g : P.OrTangent} (h : g.dim = 0) {m : ℕ} (hm : m = 0) (a : Fin m → P.TangentSpace) : open Classical in frameSign g a = if g.frames.Nonempty then 1 else -1 := by
  classical
  subst hm
  obtain ⟨k, L, O⟩ := g
  obtain rfl : k = 0 := h
  rw [frameSign_mk]
  exact if_congr ⟨fun h => ⟨_, h⟩, fun ⟨b, hb⟩ => Subsingleton.elim b a ▸ hb⟩ rfl rfl

/-- **The sign at a boundary point** for two floors with kernels of dimension zero. -/
theorem outSign_of_isOrientedProduct (hf : A.B.IsScFredholmSection f) {x xu xv : A.X.PObj.Level 1} {hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet} {hyu : A.X.PObj.levelVal 1 xu ∈ A.X.PObj.smoothSet} {hyv : A.X.PObj.levelVal 1 xv ∈ A.X.PObj.smoothSet}
    {o : Orx f hf _ hys} {ou : Orx f hf _ hyu} {ov : Orx f hf _ hyv} {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} {Lu : A.X.PObj.tangentFiber xu →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 xu}} {Lv : A.X.PObj.tangentFiber xv →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 xv}}
    {τu : A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber xu} {τv : A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber xv} {E E₀ E₁} {s : ℚ}
    (h : IsOrientedProduct τu τv E E₀ E₁ (A.X.PObj.boundaryOp (linOr hf hys o L)) (linOr hf hyu ou Lu) (linOr hf hyv ov Lv) s) (h0 : outSign hf hys o L ≠ 0) (hu : isoSign hf hyu ou Lu ≠ 0) (hv : isoSign hf hyv ov Lv ≠ 0) :
    outSign hf hys o L = s * (isoSign hf hyu ou Lu * isoSign hf hyv ov Lv) := by
  classical
  have h1 := (ite_ne_right_iff.1 h0).1
  have hu1 := (ite_ne_right_iff.1 hu).1
  have hv1 := (ite_ne_right_iff.1 hv).1
  have hd : (A.X.PObj.boundaryOp (linOr hf hys o L)).dim = 0 := h.dim.trans (by rw [hu1.1, hv1.1])
  have key := h.sign (n₀ := 0) (n₁ := 0) Fin.elim0 Fin.elim0 linearIndependent_empty_type linearIndependent_empty_type hu1.1.symm hv1.1.symm Fin.elim0 Fin.elim0 (fun i => i.elim0) fun i => i.elim0
  rw [frameSign_zero hd rfl, frameSign_zero hu1.1 rfl, frameSign_zero hv1.1 rfl] at key
  exact (if_pos h1).trans (key.trans (congrArg (s * ·) (congrArg₂ (· * ·) (if_pos hu1).symm (if_pos hv1).symm)))

end Zero

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. The solutions -/

/-- A solution with `ind D = 1`; marked points are allowed. -/
def IsPoint (R : CRRep δ) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (α : Building H 3 (δ.δ 0).δ) : Prop := IsSolutionFor 𝒰 Λ α ∧ HasInd R α 1

/-- A solution with `ind D = 2` and two floors; marked points are allowed. -/
def IsEndPoint (R : CRRep δ) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (α : Building H 3 (δ.δ 0).δ) : Prop := IsSolutionFor 𝒰 Λ α ∧ HasInd R α 2 ∧ α.data.top = 1

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

theorem IsPoint.iso {α β : Building H 3 (δ.δ 0).δ} (h : IsPoint R 𝒰 Λ α) (f : Building.Iso α β) : IsPoint R 𝒰 Λ β := ⟨h.1.iso ⟨f⟩, h.2.congr ⟨f⟩⟩

theorem IsEndPoint.iso {α β : Building H 3 (δ.δ 0).δ} (h : IsEndPoint R 𝒰 Λ α) (f : Building.Iso α β) : IsEndPoint R 𝒰 Λ β := ⟨h.1.iso ⟨f⟩, h.2.1.congr ⟨f⟩, f.top.trans h.2.2⟩

variable (h : ConsistentPerturbation R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))

include h hn hR in
theorem isEndPoint_join_iff {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (cv : v.cls.IsConn) (cu : u.cls.IsConn) (M : PMatching v u) :
    IsEndPoint R 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ↔ IsPoint R 𝒰 Λ v ∧ IsPoint R 𝒰 Λ u := by
  have hF := (isTameFredholm_rep hn hR).1
  have h1 := h.ind_two_isJoin_iff hR hF (indexAdditive hn hR hF) (isJoin_join (hk := le_rfl) (hδ := (δ.δ 0).pos) (δ.δ 0).lt hv hu cv cu M)
  exact ⟨fun h2 => h1.1 ⟨h2.1, h2.2.1⟩, fun h2 => ⟨(h1.2 h2).1, (h1.2 h2).2, rfl⟩⟩

/-! ## 2. The signs -/

namespace ConsistentPerturbation

include h hn hR in
theorem isCountable_marked : IsCountable R Λ fun α => IsPoint R 𝒰 Λ α ∨ IsEndPoint R 𝒰 Λ α where
  iso h1 f := h1.imp (fun h => h.iso f) fun h => h.iso f
  exists_triv h1 := h.exists_triv hR (isTameFredholm_rep hn hR).1 (h1.elim (fun h => h.1) fun h => h.1)
  lin {_ T} h1 := h.nonempty_localLinData (buildingClass_bld T T.mem ▸ (h1.elim (fun h => h.1) fun h => h.1 : IsSolutionFor 𝒰 Λ _).1)

variable {hn hR 𝔉} in
include h in
theorem signOf_point {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} (hT : IsPoint R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (d : Deco 𝔉.basePoint (T.bld (R.S.A.X.PObj.levelVal 1 x))) {L : Op R x} (hL : L ∈ branchOps R Λ x) :
    signOf (repOr hn hR 𝔉) x T d L = isoSign (isTameFredholm_rep hn hR).1.2 hys (repOr hn hR 𝔉 x T d hys) L ∧ (isoSign (isTameFredholm_rep hn hR).1.2 hys (repOr hn hR 𝔉 x T d hys) L = 1 ∨ isoSign (isTameFredholm_rep hn hR).1.2 hys (repOr hn hR 𝔉 x T d hys) L = -1) := by
  have h1 := h.isoSign_unit hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hT.1 hT.2 (class_bld T) hys (repOr hn hR 𝔉 x T d hys) hL
  refine ⟨?_, h1⟩
  have h2 : outSign (isTameFredholm_rep hn hR).1.2 hys (repOr hn hR 𝔉 x T d hys) L = 0 := (isoSign_eq_zero_or _ hys _ L).resolve_left fun h3 => by rcases h1 with h1 | h1 <;> rw [h3] at h1 <;> norm_num at h1
  rw [signOf, dif_pos hys, h2, add_zero]

variable {hn hR 𝔉} in
include h in
theorem signOf_endPoint {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} (hT : IsEndPoint R 𝒰 Λ (T.bld (R.S.A.X.PObj.levelVal 1 x))) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (d : Deco 𝔉.basePoint (T.bld (R.S.A.X.PObj.levelVal 1 x))) {L : Op R x} (hL : L ∈ branchOps R Λ x) :
    signOf (repOr hn hR 𝔉) x T d L = outSign (isTameFredholm_rep hn hR).1.2 hys (repOr hn hR 𝔉 x T d hys) L ∧ (outSign (isTameFredholm_rep hn hR).1.2 hys (repOr hn hR 𝔉 x T d hys) L = 1 ∨ outSign (isTameFredholm_rep hn hR).1.2 hys (repOr hn hR 𝔉 x T d hys) L = -1) := by
  have h1 := h.outSign_unit hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hT.1 hT.2.1 hT.2.2 (class_bld T) hys (repOr hn hR 𝔉 x T d hys) hL
  refine ⟨?_, h1⟩
  have h2 : isoSign (isTameFredholm_rep hn hR).1.2 hys (repOr hn hR 𝔉 x T d hys) L = 0 := (isoSign_eq_zero_or _ hys _ L).resolve_right fun h3 => by rcases h1 with h1 | h1 <;> rw [h3] at h1 <;> norm_num at h1
  rw [signOf, dif_pos hys, h2, zero_add]

/-- **The signs of `limDeco` at the solutions with marked points** have the laws `BranchSigns`. -/
def markedSigns : BranchSigns R Λ 𝔉.orbPar 𝔉.basePoint fun α => IsPoint R 𝒰 Λ α ∨ IsEndPoint R 𝒰 Λ α :=
  (isLawful_limDeco (centreContinuous_all hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint)).branchSigns
    (fun h1 f => h1.imp (fun h => h.iso f) fun h => h.iso f) (fun hT => smooth_of_solution h hR (isTameFredholm_rep hn hR).1 (hT.elim (fun h => h.1) fun h => h.1) (class_bld _)) (signOf (repOr hn hR 𝔉))
    (fun {x T} hT d L hL => by
      have hys := smooth_of_solution h hR (isTameFredholm_rep hn hR).1 (hT.elim (fun h => h.1) fun h => h.1) (class_bld T)
      rcases hT with hT | hT
      · rw [(h.signOf_point hT hys d hL).1]; exact (h.signOf_point hT hys d hL).2
      · rw [(h.signOf_endPoint hT hys d hL).1]; exact (h.signOf_endPoint hT hys d hL).2)
    (fun _ φ h1 h2 hys hys' _ _ e L _ => by
      unfold signOf
      rw [dif_pos hys, dif_pos hys', repOr, ← e]
      exact congrArg₂ (· + ·) (isoSign_conjOp _ _ φ _ h1.symm h2.symm hys hys' _ L) (outSign_conjOp _ _ φ _ h1.symm h2.symm hys hys' _ L))
    (fun _ hys _ _ hne L _ => by
      unfold signOf
      rw [dif_pos hys, dif_pos hys, isoSign_of_ne _ hys hne L, outSign_of_ne _ hys hne L, neg_add])
    (fun hys _ _ e _ => by
      unfold signOf
      rw [dif_pos hys, dif_pos hys, repOr, e])

/-- The signed counts, `0` at the other buildings. -/
def markedWeight : DecoWeight δ 𝔉.orbPar 𝔉.basePoint := (h.markedSigns hn hR 𝔉).weight (h.isCountable_marked hn hR) (isTameFredholm_rep hn hR).1

/-- **The signed count of the branches** at a building with a decoration. -/
def markedCount (α : Building H 3 (δ.δ 0).δ) (d : Deco 𝔉.basePoint α) : ℚ := (h.markedWeight hn hR 𝔉).σ α d

theorem markedCount_eq {α : Building H 3 (δ.δ 0).δ} (hα : IsPoint R 𝒰 Λ α ∨ IsEndPoint R 𝒰 Λ α) {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {f : Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))} {d : Deco 𝔉.basePoint α} {d' : Deco 𝔉.basePoint _} (hd : Deco.Along f d d') :
    h.markedCount hn hR 𝔉 α d = branchSum R Λ (signOf (repOr hn hR 𝔉) x T d') :=
  ((h.markedSigns hn hR 𝔉).weight_apply (h.isCountable_marked hn hR) (isTameFredholm_rep hn hR).1 hα d).trans ((h.markedSigns hn hR 𝔉).count_eq (h.isCountable_marked hn hR) (isTameFredholm_rep hn hR).1 hα hd)

set_option maxHeartbeats 4000000 in
include h hn hR in
/-- **The product formula for `Λ` along a germ of variations with one part for each floor.** -/
theorem isProductAlong_floors {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ} {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α)
    {𝒥 : Type} [Fintype 𝒥] {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} :
    letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    PieceVariations T xb Tb 𝒜 𝔤 → IsFaceGerm T xb Tb 𝔤 → (∀ b, R.g (R.S.A.X.PObj.levelVal 1 (xb b)) ∈ 𝒰) → 𝔤.IsProductAlong (pullΛ R Λ) fun _ => pullΛ R Λ := by
  let _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  intro 𝔓 hface hxb
  have hF := (isTameFredholm_rep hn hR).1
  have hU := 𝔤.isOpen.mem_nhds 𝔤.zero_mem
  have hpt := 𝔤.continuousAt_pt.tendsto
  rw [𝔤.pt_zero] at hpt
  have h1 : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∀ b, R.g (𝔤.ptb b u) ∈ 𝒰 := eventually_all.2 fun b => by
    have h3 := (VarGerm.continuousAt_ptb (𝔤 := 𝔤) b).tendsto
    rw [𝔤.ptb_zero] at h3
    exact ((continuous_g R).continuousAt.tendsto.comp h3).eventually (h.isOpen.mem_nhds (hxb b))
  have htop : ∀ u ∈ 𝔤.U, (T.bld (𝔤.pt u)).data.top = α.data.top := fun u hu => by
    obtain ⟨f⟩ := buildingClass_eq.1 (hx.symm.trans (buildingClass_bld T T.mem).symm)
    obtain ⟨e₁, -⟩ := hface.pieces u hu
    obtain ⟨e₀, -⟩ := hface.pieces 0 𝔤.zero_mem
    have h1 : 𝒥 ≃ Fin ((T.bld (𝔤.pt u)).data.top + 1) := e₁
    have h0 : 𝒥 ≃ Fin ((T.bld (𝔤.pt 0)).data.top + 1) := e₀
    have h2 := Fintype.card_congr (h1.symm.trans h0)
    rw [Fintype.card_fin, Fintype.card_fin, 𝔤.pt_zero] at h2
    have h3 := f.top
    omega
  refine isProductAlong_of_isProductAt 𝔓 ?_
  filter_upwards [h1, hpt.eventually (h.eventually_product hR hF hα hx)] with u h2 h3 hu
  obtain ⟨e', h4⟩ := hface.pieces u hu
  refine ⟨e', h4, (h3 _ (buildingClass_bld T (𝔓.mem_V u hu)).symm (htop u hu)).isProductAt_floors h fun i hi => ?_⟩
  have h6 := h4 (e'.symm (⟨i, Nat.lt_succ_iff.2 hi⟩ : Fin ((T.bld (𝔤.pt u)).data.top + 1)))
  rw [e'.apply_symm_apply] at h6
  exact (buildingClass_piece_floor (β := T.bld (𝔤.pt u)) (⟨i, Nat.lt_succ_iff.2 hi⟩ : Fin ((T.bld (𝔤.pt u)).data.top + 1)) hi (floor_base_floor _)) ▸ (g_of_restrictsTo h6 (𝔓.mem_Vb _ u hu)) ▸ h2 _

/-- **The signed count at a joined building** is `- faceSign` times the product of the signed counts at the two curves, for a decoration with the negative ends `N_u' N_v` and the positive ends `P_u P_v'`. -/
theorem markedCount_join {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (cv : v.cls.IsConn) (cu : u.cls.IsConn) (rv : IsPoint R 𝒰 Λ v) (ru : IsPoint R 𝒰 Λ u) (M : PMatching v u) (d : Deco 𝔉.basePoint v) (d' : Deco 𝔉.basePoint u) (hd : Fits M d d') :
    ∃ e : Deco 𝔉.basePoint (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M), e.N.map (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.orbit = (freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit ∧
      e.P.map (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.orbit = d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit ∧
        h.markedCount hn hR 𝔉 _ e = -1 * faceSign M d d' 𝔉.orbPar * h.markedCount hn hR 𝔉 u d' * h.markedCount hn hR 𝔉 v d := by
  classical
  have hF := (isTameFredholm_rep hn hR).1
  have hα := (isEndPoint_join_iff h hn hR hv hu cv cu M).2 ⟨rv, ru⟩
  obtain ⟨N, φ, hφ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (hφ.linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ))
  obtain ⟨x, hx⟩ := h.over.exists_level_obj hn hR hα.1
  obtain ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e, S, hS, O, N, bv, bu, hface, 𝔓, -, -, -, -, -, -, hg, hall⟩ := h.over.exists_orientedProduct hn hR 𝔉 𝒜 hv hu M (not_isTrivialCyl_of_isConn cv hv) (not_isTrivialCyl_of_isConn cu hu) hα.1 (h.splitsAtFloors hR hF hα.1) hx
  obtain ⟨fv, fu, e', hN, hP, key⟩ := hall d d' hd
  obtain ⟨fw⟩ := hg.iso
  have hT := hα.iso fw
  have hTu := ru.iso fu
  have hTv := rv.iso fv
  have hys := smooth_of_solution h hR hF hT.1 (class_bld T)
  have hyu := smooth_of_solution h hR hF hTu.1 (class_bld (Tb bu))
  have hyv := smooth_of_solution h hR hF hTv.1 (class_bld (Tb bv))
  have hU : ∀ b, R.g (R.S.A.X.PObj.levelVal 1 (xb b)) ∈ 𝒰 := fun b => by
    rcases hg.all b with rfl | rfl
    · rw [class_bld (Tb _)]; exact hTu.1.1
    · rw [class_bld (Tb _)]; exact hTv.1.1
  have hs : IsSection R.S.A.P R.F := hF.1.1.1
  let _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  have h3 := branchSum_two (𝔓.toPartGerm hR hs) hg.ne hg.all hF (Λb := fun _ => Λ) (h.isProductAlong_floors hn hR hα.1 hx 𝔓 hface hU) (h.nonempty_localLinData (hx ▸ hα.1.1)).some (fun b => h.nonempty_localLinData (hU b))
    (by rw [pullΛ_section hR hs Λ hx]; exact hα.1.2) (-1 * faceSign M d d' 𝔉.orbPar) (s := signOf (repOr hn hR 𝔉) x T e') (su := signOf (repOr hn hR 𝔉) (xb bu) (Tb bu) (d'.map fu)) (sv := signOf (repOr hn hR 𝔉) (xb bv) (Tb bv) (d.map fv)) fun L hL Lb hLb hr => by
    obtain ⟨s1, s2⟩ := h.signOf_endPoint hT hys e' hL
    obtain ⟨u1, u2⟩ := h.signOf_point hTu hyu (d'.map fu) (hLb bu)
    obtain ⟨v1, v2⟩ := h.signOf_point hTv hyv (d.map fv) (hLb bv)
    have ne : ∀ {q : ℚ}, q = 1 ∨ q = -1 → q ≠ 0 := fun h => by rcases h with rfl | rfl <;> norm_num
    rw [s1, u1, v1, outSign_of_isOrientedProduct _ (key hys hyu hyv (a := 1) (by simpa using ru.2) L hL Lb hLb hr) (ne s2) (ne u2) (ne v2)]
    ring
  have ha := Deco.Along.map fw.symm e'
  refine ⟨e'.map fw.symm, ha.orbits.1.trans hN, ha.orbits.2.trans hP, ?_⟩
  rw [h.markedCount_eq hn hR 𝔉 (Or.inr hα) ha.symm, h.markedCount_eq hn hR 𝔉 (Or.inl ru) (Deco.Along.map fu d'), h.markedCount_eq hn hR 𝔉 (Or.inl rv) (Deco.Along.map fv d), h3]

end ConsistentPerturbation

end SFT
