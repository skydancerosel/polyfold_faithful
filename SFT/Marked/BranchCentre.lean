import SFT.Marked.FloorOrientation
import SFT.Marked.BranchTransport

/-!
# The weighted oriented branches at a solution with two floors are products

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 9.3.8, 15.1.2.

* `PartGerm.related_unique`: the operators at the parts are determined by the operator at `x`, if the variations reach all tangent vectors at the parts;
* **`PartGerm.isBranchProduct`**: if the perturbation is along a germ with two parts the product of the perturbations at the parts, and all related branches satisfy the relation of the orientations, then the weighted oriented branches at the centre are the products of those at the parts;
* **`PerturbationOver.exists_isBranchProduct`**: this at each solution `join v u M` with two floors, for the derivatives of the cut maps and the orientations which belong to decorations; `exists_isBranchProduct_lists`: for the orientations which belong to lists of ends.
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

universe u

/-! ## 1. Germs with two parts -/

namespace Polyfold.SBLocalization.PartGerm

open SFT SFT.Orientation Polyfold.SBLocalization.VarGerm

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm A f x xb G)

variable {τ : ∀ b, A.X.PObj.tangentFiber x →ₗ[ℝ] A.X.PObj.tangentFiber (xb b)}
  (hτ : ∀ (α : A.X.PObj.tangentFiber x) v, fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v → ∀ b, fiberCoord (𝔤.cb b).isChart (𝔤.memb b) (τ b α) = scDeriv 𝔤.U (𝔤.gb b) 0 v)
  (hred : ∀ α : A.X.PObj.tangentFiber x, α ∈ A.X.PObj.redFiber x ↔ ∃ v, fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v) (honto : 𝔤.Onto)

include honto in
/-- **The operators at the parts are determined by the operator at `x`.** -/
theorem related_unique {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} {Lb Lb' : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}} (h : 𝔤.toVarGerm.Related L Lb) (h' : 𝔤.toVarGerm.Related L Lb') : Lb = Lb' := by
  refine funext fun b => LinearMap.ext fun β => ?_
  classical
  obtain ⟨v, h1, -⟩ := honto (fun b' => if e : b' = b then e ▸ β else 0) 0
  obtain ⟨α, hα⟩ := exists_fiberCoord_scDeriv 𝔤.isOpen 𝔤.zero_mem 𝔤.mem 𝔤.smooth_g 𝔤.maps_g 𝔤.g_zero v
  have h2 : fiberCoord (𝔤.cb b).isChart (𝔤.memb b) β = scDeriv 𝔤.U (𝔤.gb b) 0 v := by
    have h3 := h1 b
    rw [dif_pos rfl] at h3
    exact h3.symm
  exact (𝔤.cb b).fiberLin_injective (𝔤.memb b) ((h v α hα b β h2).symm.trans (h' v α hα b β h2))

variable [Fintype B] (hF : A.E.IsScFredholmSectionFunctor f) {Λ : A.W → ℚ≥0} (hsupp : 𝔤.Supports Λ fun _ => Λ) (d : LocalLinData A Λ x) (hΛb : ∀ b, Nonempty (LocalLinData A Λ (xb b)))

include hτ hred honto hsupp d hΛb in
/-- **The weighted oriented branches at the centre of a germ with two parts.** -/
theorem isBranchProduct (hprod : 𝔤.toVarGerm.IsProductAlong Λ fun _ => Λ) (hpos : 0 < Λ (f (A.X.PObj.levelVal 1 x))) {bu bv : B} (huv : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv)
    {hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet} {hu : A.X.PObj.levelVal 1 (xb bu) ∈ A.X.PObj.smoothSet} {hv : A.X.PObj.levelVal 1 (xb bv) ∈ A.X.PObj.smoothSet} {o : Orx f hF.2 (A.X.PObj.levelVal 1 x) hx} {ou : Orx f hF.2 (A.X.PObj.levelVal 1 (xb bu)) hu}
    {ov : Orx f hF.2 (A.X.PObj.levelVal 1 (xb bv)) hv} {s : ℚ}
    (hor : ∀ L ∈ (linearization f Λ x).support, ∀ Lb : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}, (∀ b, Lb b ∈ (linearization f Λ (xb b)).support) → 𝔤.toVarGerm.Related L Lb →
      IsOrientedProduct (τ bu) (τ bv) (LinearMap.ker L ⊓ A.X.PObj.redFiber x) (LinearMap.ker (Lb bu)) (LinearMap.ker (Lb bv)) (A.X.PObj.boundaryOp (linOr hF.2 hx o L)) (linOr hF.2 hu ou (Lb bu)) (linOr hF.2 hv ov (Lb bv)) s) :
    IsBranchProduct hF.2 Λ (τ bu) (τ bv) o ou ov s := by
  classical
  have hex : ∀ L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}, ∃ Lb : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}, L ∈ (linearization f Λ x).support → (∀ b, Lb b ∈ (linearization f Λ (xb b)).support) ∧ 𝔤.toVarGerm.Related L Lb := fun L => by
    by_cases hL : L ∈ (linearization f Λ x).support
    · obtain ⟨Lb, h1⟩ := 𝔤.exists_related_branches hF hsupp d hΛb hL
      exact ⟨Lb, fun _ => h1⟩
    · exact ⟨fun _ => 0, fun h => absurd h hL⟩
  choose κ hκ using hex
  refine ⟨fun L => (κ L bu, κ L bv), fun L hL => ⟨⟨(hκ L hL).1 bu, (hκ L hL).1 bv⟩, fun α hα => ?_, hor L hL _ (hκ L hL).1 (hκ L hL).2⟩, fun K₀ _ K₁ _ => ?_⟩
  · rw [𝔤.ker_inf_redFiber hτ hred (hκ L hL).2 (𝔤.value_of_mem_support hF hsupp d hΛb hL)] at hα
    exact ⟨(mem_gluedSpace.1 hα).2 bu, (mem_gluedSpace.1 hα).2 bv⟩
  · obtain ⟨K, hK₀, hK₁⟩ : ∃ K : ∀ b, A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}, K bu = K₀ ∧ K bv = K₁ :=
      ⟨update (update (fun _ => 0) bu K₀) bv K₁, by rw [update_of_ne huv, update_self], update_self _ _ _⟩
    have hiff : ∀ L, ((κ L bu, κ L bv) = (K₀, K₁) ↔ κ L = K) := fun L => by
      rw [← hK₀, ← hK₁, Prod.mk.injEq]
      exact ⟨fun h => funext fun b => (hall b).elim (fun e => e ▸ h.1) fun e => e ▸ h.2, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
    have h1 := 𝔤.toVarGerm.sum_linearization_eq_prod hF 𝔤.n_f hprod d (fun b => (hΛb b).some) hpos (RingHom.id ℚ≥0) (S := fun L => if κ L = K then 1 else 0) (Sb := fun b L => if L = K b then 1 else 0) fun L hL Lb _ hrel => by
      rw [Fintype.prod_boole, 𝔤.related_unique honto hrel (hκ L hL).2]
      exact if_congr funext_iff rfl rfl
    have h2 : ∀ b, ((linearization f Λ (xb b)).sum fun L q => RingHom.id ℚ≥0 q * if L = K b then 1 else 0) = linearization f Λ (xb b) (K b) := fun b => by
      simp only [RingHom.id_apply, mul_ite, mul_one, mul_zero]
      rw [Finsupp.sum_ite_eq']
      exact ite_eq_left_iff.2 fun h => (Finsupp.notMem_support_iff.1 h).symm
    rw [Finset.prod_congr rfl fun b _ => h2 b, Fintype.prod_eq_mul bu bv huv fun b hb => ((hall b).elim hb.1 hb.2).elim, hK₀, hK₁] at h1
    rw [← h1, Finsupp.sum]
    exact Finset.sum_congr rfl fun L _ => by rw [RingHom.id_apply, mul_ite, mul_one, mul_zero]; exact if_congr (hiff L) rfl rfl

end Polyfold.SBLocalization.PartGerm

namespace SFT

/-! ## 2. Solutions with two floors -/

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

variable (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

namespace PerturbationOver

set_option maxHeartbeats 8000000 in
include h hn hR in
/-- **The weighted oriented branches at a solution with two floors are products.** Let `x` lie over a solution `join v u M` with `v` below and `u` above. There are a germ of variations with one part for each floor and a cut map, and `b_v`, `b_u` are the parts over `v`, `u`; the tangent vectors of the variations are the vectors of `T^R_xX`. Let `d`, `d'` be decorations which fit to `M`. There are isomorphisms `f_v`, `f_u` of the floors with the buildings over the parts and a decoration `e` over `x` with the negative ends `N_u' N_v` and the positive ends `P_u P_v'`, such that for the orientations which belong to these decorations the branches at `x` are the products of those at the parts, through the derivatives of the cut maps, with the sign `(-1)^a · faceSign`, `a = ind u`. -/
theorem exists_isBranchProduct (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z)
    (hα : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hsp : SplitsAtFloors 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) :
    letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι)
      (e : 𝒥 ≃ Fin ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top + 1)) (S : ScOperator 𝔤.c.φ.model.E 𝔤.V) (hS : 𝔤.IsCut S) (O : Set R.S.A.Obj) (bv bu : 𝒥), IsFaceGerm T xb Tb 𝔤 ∧ PieceVariations T xb Tb 𝒜 𝔤 ∧ CutsOn 𝔤 S (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) e O ∧ SeparatesFloors T 𝔤 ∧
        (∀ α : R.S.A.X.PObj.tangentFiber x, α ∈ R.S.A.X.PObj.redFiber x ↔ ∃ v, fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v) ∧ (∀ᶠ u in 𝓝 (0 : 𝔤.V 0), R.S.A.X.PObj.degIndex (𝔤.pt u) = R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x)) ∧
          (e bv).1 = 0 ∧ (e bu).1 = 1 ∧ IsFloorGerm hv hu M T Tb 𝔤 bv bu ∧ ∀ (d : Deco 𝔉.basePoint v) (d' : Deco 𝔉.basePoint u), Fits M d d' →
            ∃ (fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))) (fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))) (e' : Deco 𝔉.basePoint (T.bld (R.S.A.X.PObj.levelVal 1 x))),
              e'.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit ∧ e'.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit ∧
                ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyu : R.S.A.X.PObj.levelVal 1 (xb bu) ∈ R.S.A.X.PObj.smoothSet) (hyv : R.S.A.X.PObj.levelVal 1 (xb bv) ∈ R.S.A.X.PObj.smoothSet) {a : ℕ}, HasInd R u a →
                  IsBranchProduct (isTameFredholm_rep hn hR).1.2 (pullΛ R Λ) (tangentMapOnCLM (hS.isScSmoothOn_cut bu) (𝔤.mem_cutDom S) (VarGerm.cut_center bu) : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.X.PObj.tangentFiber (xb bu))
                    (tangentMapOnCLM (hS.isScSmoothOn_cut bv) (𝔤.mem_cutDom S) (VarGerm.cut_center bv) : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.X.PObj.tangentFiber (xb bv))
                    (repOr hn hR 𝔉 x T e' hys) (repOr hn hR 𝔉 (xb bu) (Tb bu) (d'.map fu) hyu) (repOr hn hR 𝔉 (xb bv) (Tb bv) (d.map fv) hyv) ((-1) ^ a * faceSign M d d' 𝔉.orbPar) := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  have hs : IsSection R.S.A.P R.F := hF.1.1.1
  have hfl := hsp.self.solution_iff.1 hα
  obtain ⟨x', hx', hsm, -⟩ := h.exists_level hR hF hα hx
  have hprod := hsp.eventually hx
  let _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  obtain ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e, S, hface, 𝔓, h0, hS, hsep, he⟩ := exists_faceGerm_cut hR hs 𝒜 hfl.1 hx hsm
  obtain ⟨O, -, hO⟩ := exists_cutsOn hx hS (fun u hu => (he u hu).choose_spec.2.2) univ_mem
  have hxb : ∀ b, R.g (R.S.A.X.PObj.levelVal 1 (xb b)) = buildingClass δ ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorBlock (Nat.lt_succ_iff.1 (e b).2)) := fun b =>
    (congrArg R.g (VarGerm.cut_center b).symm).trans (hO.floor _ hO.mem rfl _ hx b (Nat.lt_succ_iff.1 (e b).2))
  -- the buildings over the germ have as many floors as `α`
  have htop : ∀ u ∈ 𝔤.U, (T.bld (𝔤.pt u)).data.top = (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top := fun u hu => by
    obtain ⟨e', -⟩ := he u hu
    have h1 : 𝒥 ≃ Fin ((T.bld (𝔤.pt u)).data.top + 1) := e'
    have h2 := Fintype.card_congr (h1.symm.trans e)
    rw [Fintype.card_fin, Fintype.card_fin] at h2
    omega
  have hU := 𝔤.isOpen.mem_nhds 𝔤.zero_mem
  have hdeg : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), R.S.A.X.PObj.degIndex (𝔤.pt u) = R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) := by
    filter_upwards [hU] with u hu
    rw [degIndex_eq_top hx, degIndex_eq_top (buildingClass_bld T (𝔓.mem_V u hu)).symm, htop u hu]
  have hpt := 𝔤.continuousAt_pt.tendsto
  rw [𝔤.pt_zero] at hpt
  have h1 : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∀ b, R.g (𝔤.ptb b u) ∈ 𝒰 := eventually_all.2 fun b => by
    have h3 := (VarGerm.continuousAt_ptb (𝔤 := 𝔤) b).tendsto
    rw [𝔤.ptb_zero] at h3
    exact ((continuous_g R).continuousAt.tendsto.comp h3).eventually (h.isOpen.mem_nhds (hxb b ▸ (hfl.2 _ _).1))
  have hp : ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), u ∈ 𝔤.U → ∃ e' : 𝒥 ≃ (T.bld (𝔤.pt u)).floorPieces, (∀ b, RestrictsTo T (Tb b) (𝔤.pt u) (𝔤.ptb b u) (e' b) fun w w' => ((𝔤.cb b) w').2 = 𝔤.n b u (𝔤.c w).2) ∧
      ∀ e₁ : (T.bld (𝔤.pt u)).Forms, IsProductAt (Λ (formClass (T.bld (𝔤.pt u)) e₁)) (fun _ => Λ) e₁ := by
    filter_upwards [h1, hpt.eventually hprod] with u h2 h3 hu
    obtain ⟨e', -, h4, h5⟩ := he u hu
    refine ⟨e', h4, (h3 _ (buildingClass_bld T (𝔓.mem_V u hu)).symm (htop u hu)).product fun i hi => ?_⟩
    have h6 := h5 (e.symm ⟨i, by rw [← htop u hu]; omega⟩)
    rw [e.apply_symm_apply] at h6
    exact h6 hi ▸ h2 _
  obtain ⟨i, hi, hib⟩ := h.exists_index_floors hn hR hα hsp rfl e
  have r := h.isPartReady hR hF hft hα hi hx
  have rb := fun b => h.isPartReady hR hF hft (hfl.2 _ _) (hib b) (hxb b)
  have hl : ∀ m, (T.bld (R.S.A.X.PObj.levelVal 1 x)).IsLevel δ m := T.isLevel_of_smooth T.mem hsm
  obtain ⟨f⟩ := buildingClass_eq.1 (hx.symm.trans (buildingClass_bld T T.mem).symm)
  have ho := 𝔓.onto hR hs hl (hfl.1.iso f)
  have hsupp : (𝔓.toPartGerm hR hs).Supports (pullΛ R Λ) fun _ => pullΛ R Λ := supports_of_isProductAt 𝔓 hR hs hp
  have hdx : R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) = 1 := degIndex_eq_top hx
  have hsb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet := fun b => (h.exists_level hR hF (hfl.2 _ _) (hxb b)).choose_spec.2.1
  have h0' : ∀ v, (𝔓.toPartGerm hR hs).dg hsm v = 0 → ∀ b, (𝔓.toPartGerm hR hs).dgb hsb b v = 0 := fun v hv b => Subtype.ext (h0 v (congrArg Subtype.val hv) b)
  have hred : ∀ α : R.S.A.X.PObj.tangentFiber x, α ∈ R.S.A.X.PObj.redFiber x ↔ ∃ v, fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v := fun α => by
    obtain ⟨ρ, hρ, -, k1, -, -⟩ := (𝔓.toPartGerm hR hs).exists_splitting_of_index hsm hsb (isTame_rep R) hF (hasScPlusSectionsThrough_rep R) hdx hsupp ho r.lin.some (fun b => (rb b).lin) r.ker (fun b => (rb b).ker) (fun b => (rb b).onto) (support_nonempty hF r.lin.some r.pos) r.index (fun b => (rb b).index) h0'
    let t : ↥((𝔓.toPartGerm hR hs).point hsm).T := ⟨chartVec 𝔤.c.isChart α.1, chartVec_mem_T ((𝔓.toPartGerm hR hs).point hsm) (congrArg _ α.2)⟩
    rw [mem_redFiber, ← (k1 α t rfl).1, hρ]
    exact exists_congr fun v => ⟨fun h => (congrArg Subtype.val h).symm, fun h => Subtype.ext h.symm⟩
  -- the two parts
  obtain ⟨bv, hbv⟩ := e.surjective (⟨0, Nat.succ_pos _⟩ : Fin (1 + 1))
  obtain ⟨bu, hbu⟩ := e.surjective (⟨1, Nat.lt_succ_self _⟩ : Fin (1 + 1))
  have hv0 : (e bv).1 = 0 := congrArg Fin.val hbv
  have hu1 : (e bu).1 = 1 := congrArg Fin.val hbu
  have hne : bv ≠ bu := fun h5 => by rw [h5, hu1] at hv0; exact one_ne_zero hv0
  have hall : ∀ b, b = bv ∨ b = bu := fun b => by
    have h5 : (e b).1 < 2 := (e b).2
    rcases (show (e b).1 = 0 ∨ (e b).1 = 1 by omega) with h6 | h6
    · exact Or.inl (e.injective (Fin.ext (h6.trans hv0.symm)))
    · exact Or.inr (e.injective (Fin.ext (h6.trans hu1.symm)))
  have hcl : ∀ (i j : ℕ) (hi : i ≤ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top) (hj : j ≤ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top), i = j →
      buildingClass δ ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorBlock hi) = buildingClass δ ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorBlock hj) := by
    rintro i j hi hj rfl; rfl
  have hcu : buildingClass δ ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorBlock (Nat.lt_succ_iff.1 (e bu).2)) = buildingClass δ u := (hcl _ 1 _ le_rfl hu1).trans (buildingClass_eq.2 (floorBlock_join_upp hv hu M nu))
  have hcv : buildingClass δ ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorBlock (Nat.lt_succ_iff.1 (e bv).2)) = buildingClass δ v := (hcl _ 0 _ (Nat.zero_le _) hv0).trans (buildingClass_eq.2 (floorBlock_join_low hv hu M nv))
  have hfg : IsFloorGerm hv hu M T Tb 𝔤 bv bu := PieceVariations.isFloorGerm hv hu M nv nu hx hne hall ((hxb bv).trans hcv) ((hxb bu).trans hcu) 𝔓 fun w hw => by
    obtain ⟨e', h2, h3, -⟩ := he w hw
    exact ⟨⟨e' bv, (h2 bv).trans hv0, h3 bv⟩, e' bu, (h2 bu).trans hu1, h3 bu⟩
  refine ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e, S, hS, O, bv, bu, hface, 𝔓, hO, hsep, hred, hdeg, hv0, hu1, hfg, fun d d' hd => ?_⟩
  obtain ⟨fv, fu, e', hN, hP, hg⟩ := isGluedFloors_limDeco hn hR 𝔉 hv hu trivial trivial M d d' hd T Tb (𝔓.toPartGerm hR hs) hfg
  refine ⟨fv, fu, e', hN, hP, fun hys hyu hyv a ha => ?_⟩
  refine (𝔓.toPartGerm hR hs).isBranchProduct (fun α v hα b => hS.fiberCoord_tangentMap_cut hdeg b (fun w hw => h0 w hw b) hα) hred ho hF hsupp r.lin.some (fun b => (rb b).lin) (isProductAlong_of_isProductAt 𝔓 hp) r.pos hne.symm (fun b => (hall b).symm) fun L hL Lb hLb hrel => ?_
  have h0' : ∀ v, (𝔓.toPartGerm hR hs).dg hys v = 0 → ∀ b, (𝔓.toPartGerm hR hs).dgb hsb b v = 0 := fun v hv b => Subtype.ext (h0 v (congrArg Subtype.val hv) b)
  obtain ⟨ρ, hρ, t, 𝔅, hc, S₁, hS₁, Ss, hSs, h1, h2, h3, h4⟩ := exists_isOrientedProduct_cut (𝔓.toPartGerm hR hs) ho hF hsupp r.lin.some (fun b => (rb b).lin) hys hsb (isTame_rep R) (hasScPlusSectionsThrough_rep R) hdx r.ker (fun b => (rb b).ker) (fun b => (rb b).onto) r.index (fun b => (rb b).index) hS hdeg hL hLb hrel hfg.ne hfg.all h0'
  obtain ⟨j, m, hm, hj, hE⟩ := hg hys hsb ho ρ hρ h0' t 𝔅 hc h1 S₁ hS₁ Ss hSs h2
  have hai : a = i bu + 1 := by
    have h5 := (h.existsUnique_ind hR hF ((hfl.2 1 le_rfl).iso (floorBlock_join_upp hv hu M nu))).unique ha ((hib bu).congr (buildingClass_eq.1 hcu))
    exact_mod_cast h5
  rw [h3] at hj
  rw [← hm, hai, ← neg_one_pow_of_even hj]
  exact h4 _ _ _ j hE

set_option maxHeartbeats 4000000 in
include h hn hR in
/-- **The weighted oriented branches at a solution with two floors, for the orientations which belong to lists of ends.** -/
theorem exists_isBranchProduct_lists (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z)
    (hα : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hsp : SplitsAtFloors 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) :
    letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι)
      (e : 𝒥 ≃ Fin ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top + 1)) (S : ScOperator 𝔤.c.φ.model.E 𝔤.V) (hS : 𝔤.IsCut S) (O : Set R.S.A.Obj) (bv bu : 𝒥), IsFaceGerm T xb Tb 𝔤 ∧ PieceVariations T xb Tb 𝒜 𝔤 ∧ CutsOn 𝔤 S (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) e O ∧ SeparatesFloors T 𝔤 ∧
        (∀ α : R.S.A.X.PObj.tangentFiber x, α ∈ R.S.A.X.PObj.redFiber x ↔ ∃ v, fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v) ∧ (∀ᶠ u in 𝓝 (0 : 𝔤.V 0), R.S.A.X.PObj.degIndex (𝔤.pt u) = R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x)) ∧
          (e bv).1 = 0 ∧ (e bu).1 = 1 ∧ IsFloorGerm hv hu M T Tb 𝔤 bv bu ∧ ∀ (d : Deco 𝔉.basePoint v) (d' : Deco 𝔉.basePoint u), Fits M d d' → ∀ {V Vu Vv : Set R.S.A.Obj} (_ : R.S.A.X.PObj.levelVal 1 x ∈ V) (_ : R.S.A.X.PObj.levelVal 1 (xb bu) ∈ Vu) (_ : R.S.A.X.PObj.levelVal 1 (xb bv) ∈ Vv)
            {o ou ov : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy}, IsListOrientation R hn hR 𝔉 V ((freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit) (d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit) o →
              IsListOrientation R hn hR 𝔉 Vu (d'.N.map u.data.orbit) (d'.P.map u.data.orbit) ou → IsListOrientation R hn hR 𝔉 Vv (d.N.map v.data.orbit) (d.P.map v.data.orbit) ov →
                ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyu : R.S.A.X.PObj.levelVal 1 (xb bu) ∈ R.S.A.X.PObj.smoothSet) (hyv : R.S.A.X.PObj.levelVal 1 (xb bv) ∈ R.S.A.X.PObj.smoothSet) {a : ℕ}, HasInd R u a →
                  IsBranchProduct (isTameFredholm_rep hn hR).1.2 (pullΛ R Λ) (tangentMapOnCLM (hS.isScSmoothOn_cut bu) (𝔤.mem_cutDom S) (VarGerm.cut_center bu) : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.X.PObj.tangentFiber (xb bu))
                    (tangentMapOnCLM (hS.isScSmoothOn_cut bv) (𝔤.mem_cutDom S) (VarGerm.cut_center bv) : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.X.PObj.tangentFiber (xb bv)) (o _ hys) (ou _ hyu) (ov _ hyv) ((-1) ^ a * faceSign M d d' 𝔉.orbPar) := by
  obtain ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e, S, hS, O, bv, bu, h1, h2, h3, hsep, h4, h5, h6, h7, h8, h9⟩ := h.exists_isBranchProduct hn hR 𝔉 𝒜 hv hu M nv nu hα hsp hx
  refine ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e, S, hS, O, bv, bu, h1, h2, h3, hsep, h4, h5, h6, h7, h8, fun d d' hd V Vu Vv hxV hxu hxv o ou ov ho hou hov hys hyu hyv a ha => ?_⟩
  obtain ⟨fv, fu, e', hN, hP, h10⟩ := h9 d d' hd
  have k0 : repOr hn hR 𝔉 x T e' hys = o _ hys := ho T T.mem hxV hys e'.num ⟨hN, hP⟩
  have ku : repOr hn hR 𝔉 (xb bu) (Tb bu) (d'.map fu) hyu = ou _ hyu := hou (Tb bu) (Tb bu).mem hxu hyu (d'.map fu).num (Deco.Along.map fu d').orbits
  have kv : repOr hn hR 𝔉 (xb bv) (Tb bv) (d.map fv) hyv = ov _ hyv := hov (Tb bv) (Tb bv).mem hxv hyv (d.map fv).num (Deco.Along.map fv d).orbits
  have h11 := h10 hys hyu hyv ha
  rw [k0, ku, kv] at h11
  exact h11

end PerturbationOver

end SFT
