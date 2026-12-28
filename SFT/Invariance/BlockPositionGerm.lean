import SFT.Invariance.SphereSlide
import SFT.Invariance.SphereUnionSetup
import SFT.Invariance.SphereOnto
import SFT.Invariance.UnionGlue
import SFT.Invariance.SphereGlued

/-!
# General position for perturbations which are products over the components

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 14 and 18.

Let `α` be a building with one floor and a marked sphere `c`, on which the map is constant and there is no perturbation. The parts `b_i ⊔ c` have only the marked sphere in common.

* `ChartData.IsSphereChart.subsingleton_defPar`: the marked sphere has no deformations of its complex structure.
* `ChartData.IsSphereChart.evF_eq_zero`: a form which is `0` on the marked sphere has coordinates which are `0` there.
* `UnionSetup.HasSphereZeroPreimages`: every value of an operator at a part which vanishes on the marked sphere is the value at a vector whose field is `0` on the marked sphere.
* `UnionSetup.exists_common_variation`, `UnionSetup.exists_variation`: vectors at the parts whose fields are `0` on the marked sphere are the restrictions of one vector at `α`.
* **`UnionSetup.isReducedOntoAtPt_of_parts`**: if the operators at the parts are onto and have the property `HasSphereZeroPreimages`, then `α` is in general position.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData RetractBundle Building Polyfold.SBLocalization StrongPolyfoldBundle
open SFT.Fredholm (Ambient tanMap)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData.IsSphereChart

variable {X : ChartData δ} {i : Fin (X.B.top + 1)} (hX : X.IsSphereChart i)
include hX

/-- **The marked sphere has no deformations** of its complex structure. -/
theorem subsingleton_defPar {c : X.I} (hc : X.sph = {x | x.1 = c}) : Subsingleton (X.𝓕.S.G c).𝔡.E := by
  obtain ⟨hs, hZ⟩ := hX.piece_spec hc
  have hc1 : ConnectedSpace (NodedSurface.ofNodal (X.Y c)).S := inferInstanceAs (ConnectedSpace (X.Y c).S)
  have h1 : Subsingleton (markedPieces X.B X.P c).H1 := subsingleton_H1_of_sphere (X := NodedSurface.ofNodal (X.Y c)) hs hZ
  obtain ⟨e, -⟩ := (X.𝓕.S.G c).𝔡.natural
  exact e.injective.subsingleton

/-- **A form which is `0` on the marked sphere** has coordinates which are `0` there. -/
theorem evF_eq_zero [CompactSpace Q] [HasProperEmbedding E Q] (D : X.FormData) {p : X.Sp 0} (hp : p ∈ X.O) (hs : (glued p hp).sphereSet = pr p '' X.sph) {ξ : X.Fm 0} (hξ : ξ ∈ D.model.fib ⟨p, hp⟩) (hz : SphereZero (D.formOf ⟨p, hp⟩ ξ hξ)) {y : X.Srf.S} (hy : y ∈ X.sph) : evF 0 y ξ = 0 := by
  have h0 := fun w => (D.fibreEquiv_apply ⟨p, hp⟩ Building.isLevel_zero (Nat.zero_le 1) ⟨ξ, by rw [ScBanach.levelSub_zero]; exact hξ⟩ (hX.isFreeSet.mem_mid hp hy) w).symm
  have h1 : pr p y ∈ (glued p hp).sphereSet := hs.superset ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hxy⟩ := h1
  have h2 : (D.formOf ⟨p, hp⟩ ξ hξ).down.1 (pr p y) = 0 := sphereZero_iff.1 hz x hx _ hxy
  have h4 : (MultiDisks.withK (X.str p)).j.J y = X.Srf.j.J y := congrArg (fun j : AlmostComplexStructure E2 (X.Y y.1).S => j.J y.2) (hX.j_eq (X.𝓕.parO p) hy)
  have h3 : ∀ w, shiftJ X.Srf.j (MultiDisks.withK (X.str p)).j y w = w := fun w => by
    have h5 : X.Srf.j.J y (X.Srf.j.J y w) = -w := DFunLike.congr_fun (X.Srf.j.sq y) w
    change (1 / 2 : ℝ) • (w - X.Srf.j.J y ((MultiDisks.withK (X.str p)).j.J y w)) = w
    have h6 : (MultiDisks.withK (X.str p)).j.J y w = X.Srf.j.J y w := congrArg (fun L : E2 →L[ℝ] E2 => L w) h4
    have h7 : X.Srf.j.J y ((MultiDisks.withK (X.str p)).j.J y w) = -w := (congrArg (X.Srf.j.J y) h6).trans h5
    rw [h7, sub_neg_eq_add, ← two_smul ℝ w, smul_smul]; norm_num
  refine ContinuousLinearMap.ext fun w => ?_
  refine (congrArg (evF 0 y ξ) (h3 w)).symm.trans ((h0 w).trans ?_)
  have h6 : ∀ v : E2, (D.formOf ⟨p, hp⟩ ξ hξ).down.1 (pr p y) v = 0 := fun v => congrArg (fun L : E2 →L[ℝ] ℝ × E => L v) h2
  exact (congrArg (embC X.L.emb J.Jtilde ((glued p hp).data.u (pr p y))) (h6 _)).trans (map_zero _)

end ChartData.IsSphereChart

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ}

set_option maxHeartbeats 1000000 in
/-- **The vectors whose form vanishes on the marked sphere** have coordinates which vanish there. -/
theorem TrivAt.evF_eq_zero {i : CRChart δ fun _ => True} {y₀ : R.S.A.Obj} (t : TrivAt R i y₀) {j : Fin (i.X.B.top + 1)} (hX : i.X.IsSphereChart j) {w : R.S.A.P ⁻¹' {y₀}} (hw : w ∈ sphereFib R y₀) {y : i.X.Srf.S} (hy : y ∈ i.X.sph) :
    evF 0 y (show i.X.Fm 0 from t.toTriv.vec w.1) = 0 := by
  have h0 : t.toTriv.pt y₀ = (⟨i.X.center, i.X.center_mem⟩ : i.X.O) := congrArg ULift.down t.center
  have h1 : (t.toTriv.bld y₀).IsMarked := by
    clear hw
    have key : ∀ p : i.X.O, p = ⟨i.X.center, i.X.center_mem⟩ → (i.X.glued p.1 p.2).IsMarked := by
      rintro _ rfl
      obtain ⟨Φ, -⟩ := i.X.exists_isoCenter
      exact hX.marked.iso Φ le_rfl (δ.δ 0).pos (δ.δ 0).lt
    exact key _ h0
  have h2 := (mem_sphereVec_iff t.toTriv.mem w).1 hw h1
  have h3 := t.toTriv.up_form t.toTriv.mem w
  rw [h3] at h2
  have key : ∀ p : i.X.O, p.1 = i.X.center → ∀ (ξ : i.X.Fm 0) (hξ : ξ ∈ i.D.model.fib p), SphereZero (i.D.formOf p ξ hξ) → evF 0 y ξ = 0 := fun p h0 ξ hξ h => hX.evF_eq_zero i.D.toFormData p.2 (ChartData.IsSphereChart.sphereSet_center p.2 h0) hξ h hy
  exact key (t.toTriv.pt y₀) (congrArg Subtype.val h0) (t.toTriv.vec w.1) (t.toTriv.vec_mem t.toTriv.mem w.2) h2

namespace UnionSetup

variable {x : R.S.A.X.PObj.Level 1} {𝒦 : Type} (F : UnionSetup R x 𝒦)

/-- The restriction of a form which is `0` at `e_k(y)` is `0` at `y`. -/
theorem evF_resb (k : 𝒦) {ξ : F.X.Fm 0} {y : (NodedSurface.sigma (F.Y₁ k)).S} (h : evF 0 (F.e k y) ξ = 0) : evF 0 y (F.resb k 0 ξ) = 0 :=
  ((F.𝔮 k).hR.ev_resF (F.hC k) F.hB 0 ξ y).trans ((congrArg (fun T : E2 →L[ℝ] Cx (RN F.N) => T.comp (tm (NodedSurface.sigma (F.Y₁ k)) (NodedSurface.sigma F.Y) (F.e k) y)) h).trans (ContinuousLinearMap.zero_comp _))

/-- The marked sphere of a part is that of the building. -/
theorem mem_sph (hm : (bld F.hB).IsMarked) (k : 𝒦) (hk : (bld (F.hC k)).IsMarked) (y : (NodedSurface.sigma (F.Y₁ k)).S) : F.e k y ∈ F.X.sph ↔ y ∈ (F.Xb k).sph := mem_sphereSet_emb (α := bld F.hB) (γ := bld (F.hC k)) (F.𝔮 k).agree hm hk

/-- The common surfaces have no deformations, if the common points lie on the marked sphere. -/
theorem subsingleton_common {j : Fin (F.X.B.top + 1)} (hX : F.X.IsSphereChart j) {k k' : 𝒦} (h : range (F.e k) ∩ range (F.e k') ⊆ F.X.sph) {c₁ : F.I₁ k'} {c : F.I₁ k} (hc : (F.𝔮 k').emb.κ c₁ = (F.𝔮 k).emb.κ c) : Subsingleton (F.D.𝓕.S.G ((F.𝔮 k).emb.κ c)).𝔡.E := by
  obtain ⟨c₀, hc₀⟩ := hX.exists_piece
  refine hX.subsingleton_defPar (hc₀.trans (congrArg (fun d => {x : F.X.Srf.S | x.1 = d}) ?_))
  have hfl : ∀ z, F.B.floor z = 0 := fun z => Nat.le_zero.1 ((F.hB.floor_le z).trans F.top.le)
  -- a part contains all components of `Y_c` if it contains one point of `Y_c`
  have h1 : ∀ l (z y : (NodedSurface.sigma F.Y).S), z.1 = y.1 → z ∈ range (F.e l) → y ∈ range (F.e l) := fun l z y hzy hz =>
    NodedSurface.mem_of_pieceOf_eq (F.𝔮 l).part.clopen (fun a b hab ha => (F.𝔮 l).part.node a b ⟨hab, (hfl a).trans (hfl b).symm⟩ ha) ((NodedSurface.pieceOf_sigma z y).2 hzy) hz
  have h2 : ∀ l (c : F.I₁ l), ∃ z ∈ range (F.e l), z.1 = (F.𝔮 l).emb.κ c := fun l c => by
    obtain ⟨z⟩ := (F.Y₁ l c).connected.toNonempty
    obtain ⟨z, -⟩ := Quot.exists_rep z
    exact ⟨_, ⟨⟨c, z⟩, rfl⟩, congrArg Sigma.fst ((F.𝔮 l).emb.spec c z)⟩
  obtain ⟨z, hz, hz1⟩ := h2 k c
  obtain ⟨z', hz', hz1'⟩ := h2 k' c₁
  have h3 : z ∈ F.X.sph := h ⟨hz, h1 k' z' z (hz1'.trans (hc.trans hz1.symm)) hz'⟩
  rw [hc₀] at h3
  exact h3.symm.trans hz1

set_option maxHeartbeats 1000000 in
/-- **Vectors at the parts whose fields are `0` on the marked sphere** come from one variation of the building. -/
theorem exists_common_variation [Finite 𝒦] (hX : ∀ i, F.X.IsSphereChart i) (hm : ∀ k, (bld (F.hC k)).IsMarked) (hinter : ∀ k k', k ≠ k' → range (F.e k) ∩ range (F.e k') ⊆ F.X.sph) (τ : ∀ k, R.S.A.X.PObj.tangentFiber (F.xb k))
    (hτ0 : ∀ k, ∀ y ∈ (F.Xb k).sph, (endSystem δ (F.Xb k).hB).ev (ℝ × RN (F.Xb k).N) (Nat.le_succ 2) 0 y (ZSp.rest ((F.tb k).coord (τ k)).1.2.2) = 0) :
    ∃ v : F.X.Var 0, ∀ k, scDeriv (E := F.X.Var) (F := (F.Xb k).Sp) ((F.𝔮 k).varbDom F.S (F.S' k)) (F.gb k) 0 v = (F.tb k).coord (τ k) := by
  have h0 := hX (0 : Fin (F.X.B.top + 1))
  refine PreChart.Part.exists_common_variation (S := F.S) F.𝔮 F.S' F.smooth_center (Z := F.X.sph) hinter (fun y hy => h0.isFreeSet.punct y hy) (fun y hy => h0.isFreeSet.nodal y hy) (fun k => ?_) (fun k k' hk c₁ c hc => F.subsingleton_common h0 (hinter k k' hk) hc)
    (c' := fun k => levelLift (F.Tb k).chart.φ 1 (R.S.A.X.PObj.levelVal 1 (F.xb k))) (fun k => (R.S.A.X.PObj.toBase_levelLift (F.Tb k).chart.isChart (F.tb k).mem_source (levelVal_mem (F.xb k))).trans (F.tb k).chart_center)
    (fun k => (F.tb k).coord (τ k)) (fun k => mem_range_scDeriv_of_model (F.Tb k).chart (F.Xb k).retr (fun p hp => ((F.Tb k).mem_chart_O.1 hp).choose) (F.tb k).mem_source (τ k))
    (fun k y hy => hτ0 k y ((F.mem_sph h0.marked k (hm k) y).1 hy))
  have h2 := (hX (F.𝔮 k).i).anchors
  refine h2.subset.trans ?_
  exact (image_sphereCentres (α := bld F.hB) (γ := bld (F.hC k)) (F.𝔮 k).agree (hX (F.𝔮 k).i).marked (hm k)).superset.trans (image_subset_range _ _)

/-- **An operator at a part has the restriction of `w` as a value** at a vector whose field is `0` on the marked sphere. -/
def HasSphereZeroPreimages (k : 𝒦) (L : R.S.A.X.PObj.tangentFiber (F.xb k) →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 (F.xb k)}) : Prop :=
  ∀ τ : R.S.A.X.PObj.tangentFiber (F.xb k), (∀ y ∈ (F.Xb k).sph, evF 0 y (show (F.Xb k).Fm 0 from (F.tb k).toTriv.vec (L τ).1) = 0) →
    ∃ τ' : R.S.A.X.PObj.tangentFiber (F.xb k), L τ' = L τ ∧ ∀ y ∈ (F.Xb k).sph, (endSystem δ (F.Xb k).hB).ev (ℝ × RN (F.Xb k).N) (Nat.le_succ 2) 0 y (ZSp.rest ((F.tb k).coord τ').1.2.2) = 0

include F in
/-- The object `x` does not lie in the boundary. -/
theorem notMem_boundary : R.S.A.X.PObj.levelVal 1 x ∉ R.S.A.X.PObj.boundary := fun h => by
  have h1 := (mem_boundary_iff R).1 h
  rw [← buildingClass_bld F.T F.T.mem, floors_buildingClass, F.bld_top] at h1
  omega

variable {F} {U : Set (F.X.Var 0)} (G : F.GermDom U)

include G in
theorem germ_n_vec (k : 𝒦) (w : R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}) : ∃ w' : R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 (F.xb k)}, (show (F.Xb k).Fm 0 from (F.tb k).toTriv.vec w'.1) = F.resb k 0 (show F.X.Fm 0 from F.t.toTriv.vec w.1) := germ_n_fib G k w

include G in
theorem exists_restr_vectors {j : Fin (F.X.B.top + 1)} (hX : F.X.IsSphereChart j) (hm : ∀ k, (bld (F.hC k)).IsMarked) (k : 𝒦) {L : R.S.A.X.PObj.tangentFiber (F.xb k) →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 (F.xb k)}} (hL : Surjective L) (hcorr : F.HasSphereZeroPreimages k L)
    {w : R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}} (hw : w ∈ sphereFib R (R.S.A.X.PObj.levelVal 1 x)) :
    ∃ τ : R.S.A.X.PObj.tangentFiber (F.xb k), (show (F.Xb k).Fm 0 from (F.tb k).toTriv.vec (L τ).1) = F.resb k 0 (show F.X.Fm 0 from F.t.toTriv.vec w.1) ∧
      ∀ y ∈ (F.Xb k).sph, (endSystem δ (F.Xb k).hB).ev (ℝ × RN (F.Xb k).N) (Nat.le_succ 2) 0 y (ZSp.rest ((F.tb k).coord τ).1.2.2) = 0 := by
  obtain ⟨w', hw'⟩ := germ_n_vec G k w
  obtain ⟨τ, rfl⟩ := hL w'
  obtain ⟨τ', h3, h4⟩ := hcorr τ fun y hy => by
    rw [hw']; exact F.evF_resb k (F.t.evF_eq_zero hX hw ((F.mem_sph hX.marked k (hm k) y).2 hy))
  exact ⟨τ', by rw [h3]; exact hw', h4⟩

include G in
theorem scDeriv_gb (k : 𝒦) (v : F.X.Var 0) : scDeriv (E := F.X.Var) (F := (F.Xb k).Sp) U (F.gb k) 0 v = scDeriv (E := F.X.Var) (F := (F.Xb k).Sp) ((F.𝔮 k).varbDom F.S (F.S' k)) (F.gb k) 0 v :=
  congrArg (fun T : F.X.Var 0 →L[ℝ] (F.Xb k).Sp 0 => T v) (scDeriv_shrink (V := F.X.Var) (F := (F.Xb k).Sp) G.isOpen (G.varb k) G.zero_mem ((F.𝔮 k).isScSmooth_varb F.S (F.S' k) F.smooth_center).isSc1)

set_option maxHeartbeats 1000000 in
theorem exists_variation [Finite 𝒦] (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hsec : IsSection R.S.A.P R.F) (hX : ∀ i, F.X.IsSphereChart i) (hm : ∀ k, (bld (F.hC k)).IsMarked)
    (hinter : ∀ k k', k ≠ k' → range (F.e k) ∩ range (F.e k') ⊆ F.X.sph) {Lb : ∀ k, R.S.A.X.PObj.tangentFiber (F.xb k) →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 (F.xb k)}} (honto : ∀ k, Surjective (Lb k)) (hcorr : ∀ k, F.HasSphereZeroPreimages k (Lb k))
    {w : R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}} (hw : w ∈ sphereFib R (R.S.A.X.PObj.levelVal 1 x)) :
    ∃ (v : (partGerm G hR hsec).V 0) (τ : ∀ k, R.S.A.X.PObj.tangentFiber (F.xb k)),
      (∀ k, fiberCoord ((partGerm G hR hsec).cb k).isChart ((partGerm G hR hsec).memb k) (τ k) = scDeriv (partGerm G hR hsec).U ((partGerm G hR hsec).gb k) 0 v ∧
        ((partGerm G hR hsec).cb k).fiberLin ((partGerm G hR hsec).memb k) (Lb k (τ k)) = (partGerm G hR hsec).n k 0 ((partGerm G hR hsec).c.fiberLin (partGerm G hR hsec).mem w)) ∧ ∀ y, (partGerm G hR hsec).dY R.F y v = (partGerm G hR hsec).nY y 0 ((partGerm G hR hsec).c.fiberLin (partGerm G hR hsec).mem w) := by
  choose τ hτ hτ0 using fun k => exists_restr_vectors G (hX 0) hm k (honto k) (hcorr k) hw
  obtain ⟨v, hv⟩ := F.exists_common_variation hX hm hinter τ hτ0
  refine ⟨v, τ, fun k => ⟨?_, hτ k⟩, fun y => y.elim⟩
  exact ((scDeriv_gb G k v).trans (hv k)).symm

/-- **General position from the parts**, which have only the marked sphere in common. Every operator at `x` is onto modulo the vectors which vanish on the marked sphere. For such a vector `w` the restrictions to the parts are `L_k τ_k`, where the field of `τ_k` can be chosen to be `0` on the marked sphere (hypothesis `hcorr`);
then the `τ_k` come from one variation of the building. -/
theorem isReducedOntoAtPt_of_parts [Finite 𝒦] (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hf : R.S.A.E.IsScFredholmSectionFunctor R.F) (hX : ∀ i, F.X.IsSphereChart i) (hm : ∀ k, (bld (F.hC k)).IsMarked)
    (hinter : ∀ k k', k ≠ k' → range (F.e k) ∩ range (F.e k') ⊆ F.X.sph) {Λ : R.S.A.W → ℚ≥0} {Λb : 𝒦 → R.S.A.W → ℚ≥0} (hΛ : SphereNear R Λ (R.S.A.X.PObj.levelVal 1 x))
    (hpos : 0 < Λ (R.F (R.S.A.X.PObj.levelVal 1 x))) (hsupp : (partGerm G hR hf.1.1.1).Supports Λ Λb) (hΛb : ∀ k, Nonempty (LocalLinData R.S.A (Λb k) (F.xb k)))
    (honto : ∀ k, ∀ L ∈ (linearization R.F (Λb k) (F.xb k)).support, Surjective L) (hcorr : ∀ k, ∀ L ∈ (linearization R.F (Λb k) (F.xb k)).support, F.HasSphereZeroPreimages k L) :
    IsReducedOntoAtPt R.F Λ x :=
  PartGerm.isReducedOntoAtPt_of_sub_mem (partGerm G hR hf.1.1.1) hf hsupp hΛb (sphereFib R (R.S.A.X.PObj.levelVal 1 x)) (exists_sub_mem_sphereFib hn hR F.notMem_boundary hΛ hpos)
    fun Lb hLb _ hw => exists_variation G hR hf.1.1.1 hX hm hinter (fun k => honto k (Lb k) (hLb k)) (fun k => hcorr k (Lb k) (hLb k)) hw

end UnionSetup

end SFT
