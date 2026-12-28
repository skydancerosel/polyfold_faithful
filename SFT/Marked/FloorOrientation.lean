import SFT.Marked.FloorTangent
import SFT.Marked.OrientedProduct
import SFT.Invariance.HamiltonianTheorem
import SFT.Invariance.BlockOrientations

/-!
# The orientation of the solutions with two floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.7, 1.8, 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1, 15.1, 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Definition 9.3.8.

Let `v` (below) and `u` (above) be solutions with one floor, joined along a partial matching `M` of their ends, let `a = ind u`, and let `d`, `d'` be decorations of `v`, `u` which fit to `M`.

* **`PerturbationOver.exists_orientedProduct`**: at an object `x` over the joined building the derivatives of the cut maps carry, for every branch, `ker L ∩ T^R_xX` with the boundary orientation (outward vector first) to `(-1)^a · faceSign · (ker L_u ∧ ker L_v)`. The orientations are those of `limDeco` for the decorations `d'` at `u`, `d` at `v`, and at `x` for a decoration with the
  negative ends `N_u' N_v` and the positive ends `P_u P_v'`, where `'` stands for the ends which are not matched. All indices are allowed;
* **`PerturbationOver.exists_orientedProduct_lists`**: the same for orientations `o`, `o_u`, `o_v` over open sets which belong to lists of orbits at the ends, as in `exists_isOrientationOver_lists`;
* `IsListOrientation`: this property of `o`. `PerturbationOver.exists_orientation_lists`: over the part of index `k` of a class with good orbits at the ends, and no odd orbit twice at the ends of one sign, there are such orientations; `mem_indexClassPart_of_solution`: the objects over solutions lie in these parts.

The sign is the one of `IsGluedFloors`, with the exponent `1 + ind S_u + m`, `(-1)^m = faceSign`: after division by the translations of the floor `u` the index is `ind S_u = a - 1`, so the exponent is `a + m`.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

variable (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

/-! ## 1. The orientations for decorations -/

namespace PerturbationOver

theorem neg_one_pow_of_even {j a m : ℕ} (h : Even (j + (1 + a + m))) : (-1 : ℚ) ^ j = (-1) ^ (a + 1) * (-1) ^ m := by
  rw [← pow_add]
  have h1 : (-1 : ℚ) ^ j * (-1) ^ (1 + a + m) = 1 := by rw [← pow_add, h.neg_one_pow]
  have h2 : ((-1 : ℚ) ^ (1 + a + m)) * (-1) ^ (1 + a + m) = 1 := by rw [← pow_add, (Even.add_self _).neg_one_pow]
  rw [show a + 1 + m = 1 + a + m by ring]
  calc (-1 : ℚ) ^ j = (-1) ^ j * ((-1) ^ (1 + a + m) * (-1) ^ (1 + a + m)) := by rw [h2, mul_one]
    _ = _ := by rw [← mul_assoc, h1, one_mul]

set_option maxHeartbeats 8000000 in
include h hn hR in
/-- **The orientation at a solution with two floors.** Let `x` lie over a solution `join v u M` with two floors, `v` below and `u` above. There are a germ of variations with one part for each floor and a cut map as in `exists_tangentProduct`, and `b_v`, `b_u` are the parts over `v`, `u`. Let `d`, `d'` be decorations which fit to `M`. There are isomorphisms `f_v`, `f_u` of the floors with
the buildings over the parts, and a decoration `e` over `x` with the negative ends `N_u' N_v` and the positive ends `P_u P_v'`, such that for all related branches `L`, `L_b` the derivatives of the cut maps carry `ker L ∩ T^R_xX` with the boundary orientation for `e` to `(-1)^a · faceSign · (ker L_u ∧ ker L_v)`, `a = ind u`. -/
theorem exists_orientedProduct (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z)
    (hα : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hsp : SplitsAtFloors 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) :
    letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι)
      (e : 𝒥 ≃ Fin ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top + 1)) (S : ScOperator 𝔤.c.φ.model.E 𝔤.V) (hS : 𝔤.IsCut S) (O : Set R.S.A.Obj) (N : Submodule ℝ (R.S.A.X.PObj.tangentFiber x)) (bv bu : 𝒥), IsFaceGerm T xb Tb 𝔤 ∧ PieceVariations T xb Tb 𝒜 𝔤 ∧ CutsOn 𝔤 S (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) e O ∧ SeparatesFloors T 𝔤 ∧
        IsTangentProduct R.F (pullΛ R Λ) x (fun _ => pullΛ R Λ) xb N (fun b => (tangentMapOnCLM (hS.isScSmoothOn_cut b) (𝔤.mem_cutDom S) (VarGerm.cut_center b) : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.X.PObj.tangentFiber (xb b))) ∧
          (∀ L ∈ (linearization R.F (pullΛ R Λ) x).support, ∃ Lb, (∀ b, Lb b ∈ (linearization R.F (pullΛ R Λ) (xb b)).support) ∧ 𝔤.Related L Lb) ∧
          (e bv).1 = 0 ∧ (e bu).1 = 1 ∧ IsFloorGerm hv hu M T Tb 𝔤 bv bu ∧ ∀ (d : Deco 𝔉.basePoint v) (d' : Deco 𝔉.basePoint u), Fits M d d' →
            ∃ (fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))) (fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))) (e' : Deco 𝔉.basePoint (T.bld (R.S.A.X.PObj.levelVal 1 x))),
              e'.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit ∧ e'.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit ∧
                ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyu : R.S.A.X.PObj.levelVal 1 (xb bu) ∈ R.S.A.X.PObj.smoothSet) (hyv : R.S.A.X.PObj.levelVal 1 (xb bv) ∈ R.S.A.X.PObj.smoothSet) {a : ℕ}, HasInd R u a →
                  ∀ L ∈ (linearization R.F (pullΛ R Λ) x).support, ∀ Lb : ∀ b, R.S.A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 (xb b)}, (∀ b, Lb b ∈ (linearization R.F (pullΛ R Λ) (xb b)).support) → 𝔤.Related L Lb →
                    IsOrientedProduct (tangentMapOnCLM (hS.isScSmoothOn_cut bu) (𝔤.mem_cutDom S) (VarGerm.cut_center bu) : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.X.PObj.tangentFiber (xb bu)) (tangentMapOnCLM (hS.isScSmoothOn_cut bv) (𝔤.mem_cutDom S) (VarGerm.cut_center bv) : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.X.PObj.tangentFiber (xb bv))
                      (LinearMap.ker L ⊓ R.S.A.X.PObj.redFiber x) (LinearMap.ker (Lb bu)) (LinearMap.ker (Lb bv)) (R.S.A.X.PObj.boundaryOp (linOr (isTameFredholm_rep hn hR).1.2 hys (repOr hn hR 𝔉 x T e' hys) L)) (linOr (isTameFredholm_rep hn hR).1.2 hyu (repOr hn hR 𝔉 (xb bu) (Tb bu) (d'.map fu) hyu) (Lb bu)) (linOr (isTameFredholm_rep hn hR).1.2 hyv (repOr hn hR 𝔉 (xb bv) (Tb bv) (d.map fv) hyv) (Lb bv))
                      ((-1) ^ a * faceSign M d d' 𝔉.orbPar) := by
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
  have hT := (𝔓.toPartGerm hR hs).isTangentProduct_cut ho hF hsupp r.lin.some (fun b => (rb b).lin) hsm hsb (isTame_rep R) (hasScPlusSectionsThrough_rep R) hdx r.ker (fun b => (rb b).ker) (fun b => (rb b).onto) r.index (fun b => (rb b).index) h0 (isProductAlong_of_isProductAt 𝔓 hp) r.pos hS hdeg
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
  refine ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e, S, hS, O, (𝔓.toPartGerm hR hs).valSpace, bv, bu, hface, 𝔓, hO, hsep, hT, fun L hL => (𝔓.toPartGerm hR hs).exists_related_branches hF hsupp r.lin.some (fun b => (rb b).lin) hL, hv0, hu1, hfg, fun d d' hd => ?_⟩
  obtain ⟨fv, fu, e', hN, hP, hg⟩ := isGluedFloors_limDeco hn hR 𝔉 hv hu trivial trivial M d d' hd T Tb (𝔓.toPartGerm hR hs) hfg
  refine ⟨fv, fu, e', hN, hP, fun hys hyu hyv a ha L hL Lb hLb hrel => ?_⟩
  have h0' : ∀ v, (𝔓.toPartGerm hR hs).dg hys v = 0 → ∀ b, (𝔓.toPartGerm hR hs).dgb hsb b v = 0 := fun v hv b => Subtype.ext (h0 v (congrArg Subtype.val hv) b)
  obtain ⟨ρ, hρ, t, 𝔅, hc, S₁, hS₁, Ss, hSs, h1, h2, h3, h4⟩ := exists_isOrientedProduct_cut (𝔓.toPartGerm hR hs) ho hF hsupp r.lin.some (fun b => (rb b).lin) hys hsb (isTame_rep R) (hasScPlusSectionsThrough_rep R) hdx r.ker (fun b => (rb b).ker) (fun b => (rb b).onto) r.index (fun b => (rb b).index) hS hdeg hL hLb hrel hfg.ne hfg.all h0'
  obtain ⟨j, m, hm, hj, hE⟩ := hg hys hsb ho ρ hρ h0' t 𝔅 hc h1 S₁ hS₁ Ss hSs h2
  have hai : a = i bu + 1 := by
    have h5 := (h.existsUnique_ind hR hF ((hfl.2 1 le_rfl).iso (floorBlock_join_upp hv hu M nu))).unique ha ((hib bu).congr (buildingClass_eq.1 hcu))
    exact_mod_cast h5
  rw [h3] at hj
  rw [← hm, hai, ← neg_one_pow_of_even hj]
  exact h4 _ _ _ j hE

end PerturbationOver

/-! ## 2. The orientations which belong to lists of ends -/

variable (R) in
/-- **The orientation `o` over `V` belongs to the lists** `LN`, `LP` of orbits at the negative and at the positive ends: at every `x ∈ V` it is the orientation `decoOrx` of each decoration whose ends stand over these lists. This is the property in `exists_isOrientationOver_lists`. -/
def IsListOrientation (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (V : Set R.S.A.Obj) (LN LP : List (OrbitsStar H)) (o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy) : Prop :=
  ∀ {x₀ x : R.S.A.Obj} (T : ChartTriv R x₀) (hx : x ∈ T.V) (_ : x ∈ V) (hxs : x ∈ R.S.A.X.PObj.smoothSet) (e : NumDeco 𝔉.basePoint (T.bld x)), e.HasLists LN LP →
    decoOrx hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint T hx hxs e = o x hxs

namespace PerturbationOver

include h in
/-- **Such orientations exist** over the part of index `k` of a class `a` whose ends are good and have no odd orbit twice at the ends of one sign, for all lists. -/
theorem exists_orientation_lists (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (a : BClass H) (k : ℤ) (gN : GoodEnds 𝔉.orbPar a.inv.2.1) (gP : GoodEnds 𝔉.orbPar a.inv.2.2) (LN LP : List (OrbitsStar H)) :
    ∃ o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy,
      IsOrientationOver (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) (indexClassPart R 𝒰 a k) o ∧ IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 a k) LN LP o :=
  exists_isOrientationOver_lists (centreContinuous_all hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint) gN.1 gP.1 gN.2 gP.2 (h.isOpen_classPart.inter (isOpen_indexPart k)) (isSaturated_indexClassPart (isTameFredholm_rep hn hR).1 _)
    (fun T hx hxV => by
      have h1 := hxV.1.2
      rw [← buildingClass_bld T hx] at h1
      rw [← mem_classSet_iff.1 h1, Building.inv_cls]) LN LP

include h hn hR in
/-- The objects over a solution `α` lie in the part of its class and its index. -/
theorem mem_indexClassPart_of_solution {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {k : ℤ} (hi : HasInd R α (k + 1)) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 α.cls k := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  exact (mem_indexClassPart_iff hft (h.exists_level hR hF hα hx).choose_spec.2.1).2 ⟨ConsistentPerturbation.mem_classPart_of_solution hα hx, (add_sub_cancel_right k 1) ▸ h.isIndexAt_of_hasInd hR hF hα hi hx⟩

set_option maxHeartbeats 4000000 in
include h hn hR in
/-- **The orientation at a solution with two floors, for the orientations which belong to lists of ends.** Let `o`, `o_u`, `o_v` be orientations over sets which contain the objects `x`, `x_u`, `x_v`, for the lists of the orbits at `N_u' N_v` and `P_u P_v'`, at the ends of `d'`, and at the ends of `d`. Then for all related branches the derivatives of the cut maps carry
`ker L ∩ T^R_xX` with the boundary orientation of Definition 9.3.8 to `(-1)^a · faceSign · (ker L_u ∧ ker L_v)`, `a = ind u`. -/
theorem exists_orientedProduct_lists (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z)
    (hα : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hsp : SplitsAtFloors 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) :
    letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι)
      (e : 𝒥 ≃ Fin ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top + 1)) (S : ScOperator 𝔤.c.φ.model.E 𝔤.V) (hS : 𝔤.IsCut S) (O : Set R.S.A.Obj) (N : Submodule ℝ (R.S.A.X.PObj.tangentFiber x)) (bv bu : 𝒥), IsFaceGerm T xb Tb 𝔤 ∧ PieceVariations T xb Tb 𝒜 𝔤 ∧ CutsOn 𝔤 S (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) e O ∧ SeparatesFloors T 𝔤 ∧
        IsTangentProduct R.F (pullΛ R Λ) x (fun _ => pullΛ R Λ) xb N (fun b => (tangentMapOnCLM (hS.isScSmoothOn_cut b) (𝔤.mem_cutDom S) (VarGerm.cut_center b) : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.X.PObj.tangentFiber (xb b))) ∧
          (∀ L ∈ (linearization R.F (pullΛ R Λ) x).support, ∃ Lb, (∀ b, Lb b ∈ (linearization R.F (pullΛ R Λ) (xb b)).support) ∧ 𝔤.Related L Lb) ∧
          (e bv).1 = 0 ∧ (e bu).1 = 1 ∧ IsFloorGerm hv hu M T Tb 𝔤 bv bu ∧ ∀ (d : Deco 𝔉.basePoint v) (d' : Deco 𝔉.basePoint u), Fits M d d' → ∀ {V Vu Vv : Set R.S.A.Obj} (_ : R.S.A.X.PObj.levelVal 1 x ∈ V) (_ : R.S.A.X.PObj.levelVal 1 (xb bu) ∈ Vu) (_ : R.S.A.X.PObj.levelVal 1 (xb bv) ∈ Vv)
            {o ou ov : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy}, IsListOrientation R hn hR 𝔉 V ((freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit) (d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit) o →
              IsListOrientation R hn hR 𝔉 Vu (d'.N.map u.data.orbit) (d'.P.map u.data.orbit) ou → IsListOrientation R hn hR 𝔉 Vv (d.N.map v.data.orbit) (d.P.map v.data.orbit) ov →
                ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyu : R.S.A.X.PObj.levelVal 1 (xb bu) ∈ R.S.A.X.PObj.smoothSet) (hyv : R.S.A.X.PObj.levelVal 1 (xb bv) ∈ R.S.A.X.PObj.smoothSet) {a : ℕ}, HasInd R u a →
                  ∀ L ∈ (linearization R.F (pullΛ R Λ) x).support, ∀ Lb : ∀ b, R.S.A.X.PObj.tangentFiber (xb b) →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 (xb b)}, (∀ b, Lb b ∈ (linearization R.F (pullΛ R Λ) (xb b)).support) → 𝔤.Related L Lb →
                    IsOrientedProduct (tangentMapOnCLM (hS.isScSmoothOn_cut bu) (𝔤.mem_cutDom S) (VarGerm.cut_center bu) : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.X.PObj.tangentFiber (xb bu)) (tangentMapOnCLM (hS.isScSmoothOn_cut bv) (𝔤.mem_cutDom S) (VarGerm.cut_center bv) : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.X.PObj.tangentFiber (xb bv))
                      (LinearMap.ker L ⊓ R.S.A.X.PObj.redFiber x) (LinearMap.ker (Lb bu)) (LinearMap.ker (Lb bv)) (R.S.A.X.PObj.boundaryOp (linOr (isTameFredholm_rep hn hR).1.2 hys (o _ hys) L)) (linOr (isTameFredholm_rep hn hR).1.2 hyu (ou _ hyu) (Lb bu)) (linOr (isTameFredholm_rep hn hR).1.2 hyv (ov _ hyv) (Lb bv))
                      ((-1) ^ a * faceSign M d d' 𝔉.orbPar) := by
  obtain ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e, S, hS, O, N, bv, bu, h1, h2, h3, hsep, h4, h5, h6, h7, h8, h9⟩ := h.exists_orientedProduct hn hR 𝔉 𝒜 hv hu M nv nu hα hsp hx
  refine ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e, S, hS, O, N, bv, bu, h1, h2, h3, hsep, h4, h5, h6, h7, h8, fun d d' hd V Vu Vv hxV hxu hxv o ou ov ho hou hov hys hyu hyv a ha L hL Lb hLb hrel => ?_⟩
  obtain ⟨fv, fu, e', hN, hP, h10⟩ := h9 d d' hd
  have k0 : repOr hn hR 𝔉 x T e' hys = o _ hys := ho T T.mem hxV hys e'.num ⟨hN, hP⟩
  have ku : repOr hn hR 𝔉 (xb bu) (Tb bu) (d'.map fu) hyu = ou _ hyu := hou (Tb bu) (Tb bu).mem hxu hyu (d'.map fu).num (Deco.Along.map fu d').orbits
  have kv : repOr hn hR 𝔉 (xb bv) (Tb bv) (d.map fv) hyv = ov _ hyv := hov (Tb bv) (Tb bv).mem hxv hyv (d.map fv).num (Deco.Along.map fv d).orbits
  have h11 := h10 hys hyu hyv ha L hL Lb hLb hrel
  rw [k0, ku, kv] at h11
  exact h11

end PerturbationOver

end SFT
