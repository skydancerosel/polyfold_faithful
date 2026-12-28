import SFT.Marked.BranchDeco
import SFT.Marked.IsotropyNull
import SFT.Marked.SheetBranches

/-!
# The sign of the branches near a solution with two floors is constant outside a null set

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1, 15.4 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 9.3.8, 12.5.4, Theorem 15.1.1.

Let `x` lie over a solution `join v u M` with two floors, and let `d`, `d'` be decorations of `v`, `u` which fit to `M`. The ends may lie over bad orbits, and an odd orbit may occur several times. In the charts around the floors the decorations are continued, with the orientations `chartOr`. At the solutions `a` of the face near `x` the weighted
oriented branches are the products of those at `cut_u(a)`, `cut_v(a)`, with a sign `± s`, `s = (-1)^{ind u} · faceSign`. It is `s` at each `a` at which the automorphisms of `cut_u(a)` and `cut_v(a)` do not move the tangent spaces of the boundary sheets. The other `a` form a null set.

* `exists_boundarySheet_of_branch`: at a point of the face `ker L ∩ T^R_yX` is for each branch `L` the tangent space of a boundary sheet;
* **`PerturbationOver.eventually_isBranchProduct_null`**: the statement above;
* **`PerturbationOver.exists_faceGerm_branches`**: a germ of variations with cut maps for which it holds, for all decorations which fit to `M`.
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

namespace PerturbationOver

variable (h : PerturbationOver R 𝒰 Λ)

/-! ## 1. The branches and the boundary sheets -/

section Sheets

variable {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} (hft : R.S.A.B.IsScFredholmSectionTame R.F) {hsec : R.S.A.B.HasScPlusSectionsThrough}
  {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F hF.2 y hy} {b : BClass H} {V : Set R.S.A.Obj} (hV : V ⊆ classPart R 𝒰 b) {x : R.S.A.X.PObj.Level 1} (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet)
  {m : ℕ} {x₁ : R.S.A.Obj} (C : R.S.A.X.OrientedTameStructure (m + 1) (V.indicator (modelTheta R Λ)) x₁) (hC : C.Represents (extT V (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) hF.2 hsec o)))

include h hft hV hys hC in
/-- **For each branch `L` at a point `y` of the face there is a boundary sheet through `y` with the tangent space `ker L ∩ T^R_yX`.** -/
theorem exists_boundarySheet_of_branch {i₀ : C.ι} (hy : R.S.A.X.PObj.levelVal 1 x ∈ C.M i₀) (hd : R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) = 1) {L : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization R.F (pullΛ R Λ) x).support) :
    ∃ i, R.S.A.X.PObj.levelVal 1 x ∈ C.boundarySheet i ∧
      R.S.A.X.PObj.submanifoldTangent (C.boundarySheet i) (R.S.A.X.PObj.levelVal 1 x) = Subtype.val '' ((LinearMap.ker L ⊓ R.S.A.X.PObj.redFiber x : Submodule ℝ (R.S.A.X.PObj.tangentFiber x)) : Set (R.S.A.X.PObj.tangentFiber x)) := by
  classical
  obtain ⟨h1, ⟨K⟩, h3⟩ := h.branch_data (hF := hF) hft hV hC hy
  have hcar := fun L hL => linOr_carrier_of_isReducedOnto (hF := hF) hys K K.mem_U h3 hsec (o _ hys) (L := L) hL
  let g₀ := R.S.A.X.PObj.boundaryOp (linOr hF.2 hys (o _ hys) L)
  have h4 := OrientedTameStructure.sum_boundarySheets_eq hF hsec o K K.mem_U hys C h1 (fun L hL => (hcar L hL).2.2 hd) fun g => if g = g₀ then 1 else 0
  have h5 : 0 < (linearization R.F (pullΛ R Λ) x).sum fun L' q => (q : ℚ) * if R.S.A.X.PObj.boundaryOp (linOr hF.2 hys (o _ hys) L') = g₀ then (1 : ℚ) else 0 := by
    refine Finset.sum_pos' (fun L' _ => mul_nonneg (NNRat.coe_nonneg _) (ite_nonneg zero_le_one le_rfl)) ⟨L, hL, mul_pos ?_ ((zero_lt_one' ℚ).trans_eq (if_pos rfl).symm)⟩
    exact_mod_cast pos_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hL)
  rw [← h4] at h5
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h5.ne'
  have hiy : R.S.A.X.PObj.levelVal 1 x ∈ C.boundarySheet i := by
    by_contra hc; exact hi (if_neg hc)
  rw [if_pos hiy] at hi
  have h6 : (C.boundaryOrient i).tangent (R.S.A.X.PObj.levelVal 1 x) = g₀ := by
    by_contra hc; exact hi (by rw [if_neg hc, mul_zero])
  refine ⟨i, hiy, (congrArg (fun g => g.carrier) h6).trans ?_⟩
  refine Eq.trans ?_ ((congrArg R.S.A.X.PObj.boundaryCarrier (hcar L hL).1).trans (boundaryCarrier_kerCarrier L))
  exact boundaryOp_carrier _

end Sheets

/-! ## 2. The sign -/

variable (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)}
  {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} {S : ScOperator 𝔤.c.φ.model.E 𝔤.V} {e : 𝒥 ≃ Fin ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top + 1)}
  {O : Set R.S.A.Obj} {bv bu : 𝒥}

set_option maxHeartbeats 8000000 in
include h in
/-- **The weighted oriented branches at the solutions of the face near `x`, for all ends, with the sign `s` outside a null set.** Let `x` lie over the solution `join v u M` with two floors, let `S` give the cut maps `cut_b` of a germ at `x` which carries the decorations `d`, `d'` along, and let `b_v`, `b_u` be the parts over the lower and the upper floor.
Let `o` be an orientation over a neighbourhood `V` of `x` which belongs to the lists of the orbits at `N_u' N_v` and `P_u P_v'`, and let `C` be a branching structure at `x` for the solutions in `V`, oriented by `o` or by another orientation `o'`. At the floors take the orientations `chartOr` for `f_u d'`, `f_v d`.
There is a set `Z₀`, null in the parameters of each graph chart of each boundary sheet near `x`, such that at all solutions `a` near `x` with `d(a) = 1` the weighted oriented branches at `a` are the products of those at `cut_u(a)`, `cut_v(a)` through `T cut_u`, `T cut_v`, with a sign `± s`, which is `s = (-1)^k · faceSign`, `k = ind u`, if `a ∉ Z₀`. -/
theorem eventually_isBranchProduct_null (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (𝒜 : Ambient J Φ) (nu : ∀ z, ¬ u.data.IsTrivialCyl z) (hα : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hsp : SplitsAtFloors 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M))
    (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hS : 𝔤.IsCut S) (hO : CutsOn 𝔤 S (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) e O) (hbv : (e bv).1 = 0) (hbu : (e bu).1 = 1)
    (hT : ∀ w ∈ 𝔤.U, 𝔤.pt w ∈ T.V) (hTb : ∀ b, ∀ w ∈ 𝔤.U, 𝔤.ptb b w ∈ (Tb b).V) {d : Deco 𝔉.basePoint v} {d' : Deco 𝔉.basePoint u} {fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))} {fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))}
    (hc : CarriesDeco M d d' T Tb 𝔤 bv bu fv fu) {b : BClass H} {V : Set R.S.A.Obj} (hVb : V ⊆ classPart R 𝒰 b) (hV : IsOpen V) (hxV : R.S.A.X.PObj.levelVal 1 x ∈ V)
    {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy} (ho : IsListOrientation R hn hR 𝔉 V ((freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit) (d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit) o) {k : ℕ} (hk : HasInd R u k)
    {o' : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy} {m : ℕ} (C : R.S.A.X.OrientedTameStructure (m + 1) (V.indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x)) (hC : C.Represents (extT V (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) o'))) :
    ∃ Z₀ : Set R.S.A.Obj, (∃ D ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x), ∀ i, ∀ V : Set R.S.A.Obj, IsOpen V → V ⊆ D → ∀ c : R.S.A.X.PObj.GraphChart m (C.boundarySheet i ∩ V), MeasureTheory.volume {t ∈ c.dom | c.q t ∈ Z₀} = 0) ∧
    ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), R.S.A.X.PObj.degIndex a = 1 → 0 < pullΛ R Λ (R.F a) → ∀ (y yu yv : R.S.A.X.PObj.Level 1) (_ : R.S.A.X.PObj.levelVal 1 y = a) (hyS : R.S.A.X.PObj.levelVal 1 y ∈ 𝔤.cutDom S) (hyu : 𝔤.cut S bu (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 yu)
      (hyv : 𝔤.cut S bv (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 yv) (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) (hsu : R.S.A.X.PObj.levelVal 1 yu ∈ R.S.A.X.PObj.smoothSet) (hsv : R.S.A.X.PObj.levelVal 1 yv ∈ R.S.A.X.PObj.smoothSet),
      ∃ s' : ℚ, (s' = (-1) ^ k * faceSign M d d' 𝔉.orbPar ∨ s' = -((-1) ^ k * faceSign M d d' 𝔉.orbPar)) ∧ (a ∉ Z₀ → s' = (-1) ^ k * faceSign M d d' 𝔉.orbPar) ∧
        IsBranchProduct (isTameFredholm_rep hn hR).1.2 (pullΛ R Λ) (tangentMapOnCLM (hS.isScSmoothOn_cut bu) hyS hyu : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yu)
          (tangentMapOnCLM (hS.isScSmoothOn_cut bv) hyS hyv : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yv) (o _ hs) (chartOr hn hR 𝔉 (Tb bu) (Tb bu).mem (d'.map fu) _ hsu) (chartOr hn hR 𝔉 (Tb bv) (Tb bv).mem (d.map fv) _ hsv) s' := by
  have hF := (isTameFredholm_rep hn hR).1
  have hft := (isTameFredholm_rep hn hR).2
  have : Finite 𝒥 := Finite.of_equiv _ e.symm
  refine ⟨movedSet R.S.A.X (fun b => hS.isScSmoothOn_cut b) C.boundarySheet, ?_, ?_⟩
  · obtain ⟨D, hD, hxD, h1⟩ := exists_movedSet_null (X := R.S.A.X) (fun b => hS.isScSmoothOn_cut b) C.isSubmanifoldOfDim_boundarySheet fun _ => 𝔤.mem_cutDom S
    exact ⟨D, hD.mem_nhds hxD, h1⟩
  · filter_upwards [h.eventually_isBranchProduct_deco hn hR 𝔉 𝒜 nu hα hsp hx hS hO hbv hbu hT hTb hc hV hxV ho hk, hV.mem_nhds hxV, C.isOpen_U.mem_nhds C.mem_U] with a h1 haV haC hda hpos y yu yv hy hyS hyu hyv hs hsu hsv
    obtain ⟨⟨φu, φv, hφu, hφv, iu, ju, iv, jv, h2⟩, s', hs', h3⟩ := h1 hda hpos y yu yv hy hyS hyu hyv hs hsu hsv
    by_cases haZ : a ∈ movedSet R.S.A.X (fun b => hS.isScSmoothOn_cut b) C.boundarySheet
    · exact ⟨s', hs', fun hc => absurd haZ hc, h3⟩
    subst hy
    refine ⟨_, Or.inl rfl, fun _ => rfl, ?_⟩
    have hsupp : R.S.A.X.PObj.levelVal 1 y ∈ EpGroupoid.supp (V.indicator (modelTheta R Λ)) := by
      change (0 : ℚ) < V.indicator (modelTheta R Λ) _
      rw [indicator_of_mem haV]
      change (0 : ℚ) < ((pullΛ R Λ (R.F _) : ℚ≥0) : ℚ)
      exact_mod_cast hpos
    obtain ⟨i₀, hi₀⟩ := (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure haC).1 hsupp
    have key : ∀ (b : 𝒥) {y' : R.S.A.X.PObj.Level 1} (hy' : 𝔤.cut S b (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 y') {φ : R.S.A.Mor} (hφ : φ ∈ R.S.A.X.PMor.levelSet 1) (i1 : R.S.A.X.PObj.levelVal 1 y' = R.S.A.X.src φ) (i2 : R.S.A.X.PObj.levelVal 1 y' = R.S.A.X.tgt φ),
        ∀ L ∈ (linearization R.F (pullΛ R Λ) y).support, ∀ α ∈ LinearMap.ker L ⊓ R.S.A.X.PObj.redFiber y, tangentMapOnCLM (hS.isScSmoothOn_cut b) hyS hy' α = R.S.A.X.tangentMorCLE hφ i1 i2 (tangentMapOnCLM (hS.isScSmoothOn_cut b) hyS hy' α) := by
      intro b y' hy' φ hφ i1 i2 L hL α hα'
      obtain ⟨i, hi, hiT⟩ := h.exists_boundarySheet_of_branch (hF := hF) hft hVb hs C hC hi₀ hda hL
      refine Subtype.ext ?_
      rw [tangentMorCLE_apply, tangentMapOnCLM_apply]
      by_contra hne
      exact haZ ⟨b, φ, i, i1.symm.trans hy'.symm, i2.symm.trans hy'.symm, hi, α.1, hiT.symm ▸ mem_image_of_mem _ hα', fun hc => hne hc.symm⟩
    exact h2.congr (key bu hyu hφu iu ju) (key bv hyv hφv iv jv)

/-! ## 3. A germ of variations with these properties -/

set_option maxHeartbeats 8000000 in
include h hn hR in
/-- **At every solution with two floors there is a germ of variations with cut maps which carries all decorations along.** The germ separates the objects of the face by their floors, `b_v`, `b_u` are its parts over `v` and `u`, and the weighted tangent spaces of the face at `x` are the products of those at the floors, through the derivatives of the cut maps.
So `eventually_isBranchProduct_null` holds for it, for all `d`, `d'` which fit to `M`. -/
theorem exists_faceGerm_branches (𝒜 : Ambient J Φ) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z) (hα : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hsp : SplitsAtFloors 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M))
    {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) :
    letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι)
      (e : 𝒥 ≃ Fin ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top + 1)) (S : ScOperator 𝔤.c.φ.model.E 𝔤.V) (hS : 𝔤.IsCut S) (O : Set R.S.A.Obj) (bv bu : 𝒥), IsFaceGerm T xb Tb 𝔤 ∧ PieceVariations T xb Tb 𝒜 𝔤 ∧ CutsOn 𝔤 S (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) e O ∧ SeparatesFloors T 𝔤 ∧ (e bv).1 = 0 ∧ (e bu).1 = 1 ∧ IsFloorGerm hv hu M T Tb 𝔤 bv bu ∧
        (∃ N, IsTangentProduct R.F (pullΛ R Λ) x (fun _ => pullΛ R Λ) xb N fun b => (tangentMapOnCLM (hS.isScSmoothOn_cut b) (𝔤.mem_cutDom S) (VarGerm.cut_center b) : R.S.A.X.PObj.tangentFiber x →ₗ[ℝ] R.S.A.X.PObj.tangentFiber (xb b))) ∧
          (∀ w ∈ 𝔤.U, 𝔤.pt w ∈ T.V) ∧ (∀ b, ∀ w ∈ 𝔤.U, 𝔤.ptb b w ∈ (Tb b).V) ∧ ∀ {bp : orbits H → Q} {d : Deco bp v} {d' : Deco bp u}, Fits M d d' → ∃ fv fu, CarriesDeco M d d' T Tb 𝔤 bv bu fv fu := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  have hs : IsSection R.S.A.P R.F := hF.1.1.1
  have hfl := hsp.self.solution_iff.1 hα
  obtain ⟨x', hx', hsm, -⟩ := h.exists_level hR hF hα hx
  have hprod := hsp.eventually hx
  let _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  obtain ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e, S, bv, bu, hface, 𝔓, h0, hS, hsep, he, hv0, hu1, hcar⟩ := exists_faceGerm_cut_deco hR hs 𝒜 hv hu M nv nu hfl.1 hx hsm
  obtain ⟨O, -, hO⟩ := exists_cutsOn hx hS (fun u hu => (he u hu).choose_spec.2.2) univ_mem
  have hxb : ∀ b, R.g (R.S.A.X.PObj.levelVal 1 (xb b)) = buildingClass δ ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorBlock (Nat.lt_succ_iff.1 (e b).2)) := fun b =>
    (congrArg R.g (VarGerm.cut_center b).symm).trans (hO.floor _ hO.mem rfl _ hx b (Nat.lt_succ_iff.1 (e b).2))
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
  refine ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e, S, hS, O, bv, bu, hface, 𝔓, hO, hsep, hv0, hu1, hfg, ⟨(𝔓.toPartGerm hR hs).valSpace, ?_⟩, 𝔓.mem_V, 𝔓.mem_Vb, hcar⟩
  exact (𝔓.toPartGerm hR hs).isTangentProduct_cut (𝔓.onto hR hs hl (hfl.1.iso f)) hF (supports_of_isProductAt 𝔓 hR hs hp) r.lin.some (fun b => (rb b).lin) hsm
    (fun b => (h.exists_level hR hF (hfl.2 _ _) (hxb b)).choose_spec.2.1) (isTame_rep R) (hasScPlusSectionsThrough_rep R) (degIndex_eq_top hx) r.ker (fun b => (rb b).ker) (fun b => (rb b).onto) r.index (fun b => (rb b).index) h0
    (isProductAlong_of_isProductAt 𝔓 hp) r.pos hS hdeg

end PerturbationOver

end SFT
