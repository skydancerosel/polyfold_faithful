import SFT.Invariance.AreaTriv
import SFT.Invariance.SphereOnto
import SFT.Perturbation.EndBlindFamilies

/-!
# Families of multisections which vanish on the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory*, Theorem 15.3.7 and Definition 13.2.10.

* `ChartTriv.exists_sphereSub`: values at `x` of sections which vanish on the marked sphere near `x` are dense in the vectors over `x` which vanish there;
* `mem_sphereFib_of_seed`: if the seeds of an atomic family vanish on the marked sphere, so do the vectors of positive weight;
* **`hasFamilies_sphereClass`**: the class `sphereClass R` has parameter families off the boundary. With `hasCutoffs_sphereClass` this gives the extension of a perturbation from the boundary without a perturbation on the marked sphere. The proof is that of `hasFamilies_ebClass`; the operators are onto modulo the
  vectors which vanish on the marked sphere (`exists_sub_mem_sphereFib`), so the parameter vectors can be taken among these.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev Polyfold.SBLocalization Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor
open Polyfold.GCT.VectorBundle StrongBundle MPolyfold

noncomputable section

namespace SFT

open BuildingDisks NodedSurface ChartData SFT.Perturbation StrongPolyfoldBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ}

/-! ## 1. Sections which vanish on the marked sphere -/

/-- Near `x` a building has a marked sphere if and only if the building over `x` has one. -/
theorem eventually_isMarked_bld {x : R.S.A.Obj} (T : ChartTriv R x) : ∀ᶠ y in 𝓝 x, ((T.bld y).IsMarked ↔ (T.bld x).IsMarked) := by
  have hc : ContinuousAt R.g x := (continuous_g R).continuousAt
  by_cases hm : (T.bld x).IsMarked
  · filter_upwards [hc.eventually (isClopen_markedSet.isOpen.mem_nhds (by rw [← buildingClass_bld T T.mem]; exact mem_markedSet.2 hm)), T.iso.base.isOpen_source.mem_nhds T.mem] with y h hy
    rw [← buildingClass_bld T hy] at h
    exact iff_of_true (mem_markedSet.1 h) hm
  · filter_upwards [hc.eventually (isClopen_markedSet.compl.isOpen.mem_nhds (by rw [← buildingClass_bld T T.mem]; exact fun h => hm (mem_markedSet.1 h))), T.iso.base.isOpen_source.mem_nhds T.mem] with y h hy
    rw [← buildingClass_bld T hy] at h
    exact iff_of_false (fun h' => h (mem_markedSet.2 h')) hm

/-- The marked points of the sphere of a building with a marked sphere lie on one part of the chart, for all buildings near the centre. -/
theorem ChartTriv.exists_markIndex {x : R.S.A.Obj} (T : ChartTriv R x) (hT : T.ψ x = T.i.X.centerPt) (hA : T.i.X.AreaNear) (hm : (T.bld x).IsMarked) : ∃ c₀ : T.i.X.I, ∀ᶠ y in 𝓝 x, ∀ ζ ∈ (T.bld y).data.sphereMark, ζ.1 = c₀ := by
  obtain ⟨z, -, -, hsp, -, -⟩ := hm.exists_sphere le_rfl (δ.δ 0).pos
  have h1 : ∀ ζ ∈ (T.bld x).data.sphereMark, ζ.1 = z.1 := fun ζ hζ => (NodedSurface.isClopen_fst z.1).connectedComponent_subset rfl (hsp.symm ▸ hζ : ζ ∈ (T.bld x).data.special ∩ connectedComponent z).2
  refine ⟨z.1, ?_⟩
  have hc : (T.pt x).1 = T.i.X.center := congrArg (fun q => q.down.1) hT
  have h3 : Tendsto (fun y => (T.pt y).1) (𝓝 x) (𝓝 T.i.X.center) := hc ▸ T.tendsto_pt
  have h4 := h3.eventually hA
  have h5 := h4.self_of_nhds
  filter_upwards [h4] with y hy ζ hζ
  obtain ⟨m, hmk, rfl⟩ := (sphereMark_glued (T.pt y).2 (hy _)).subset hζ
  exact h1 _ ((sphereMark_glued (T.pt x).2 (h5 _)).superset ⟨m, hmk, rfl⟩)

/-- **Values of sections which vanish on the marked sphere.** There is a subspace of the fibre over the centre `x`, consisting of values of sections `Γ(·, η)`, `η` a smooth form off the punctures and the nodal points, which vanish on the marked spheres near `x`; it is dense in the vectors over `x` which vanish on the marked sphere. -/
theorem ChartTriv.exists_sphereSub {x : R.S.A.Obj} (T : ChartTriv R x) (hT : T.ψ x = T.i.X.centerPt) (hA : T.i.X.AreaNear) (h0 : T.i.X.B.top = 0) :
    ∃ D : Submodule ℝ (R.S.A.P ⁻¹' {x}), (∀ d ∈ D, ∃ η, η ∈ T.i.X.offF ∧ T.offSec η x = d.1 ∧ ∀ᶠ y in 𝓝 x, T.offSec η y ∈ sphereVec R) ∧
      ∀ w ∈ sphereFib R x, (w : R.S.A.W) ∈ closure (Subtype.val '' (D : Set (R.S.A.P ⁻¹' {x}))) := by
  have hV := T.iso.base.isOpen_source.mem_nhds T.mem
  by_cases hm : (T.bld x).IsMarked
  · obtain ⟨c₀, hc₀⟩ := T.exists_markIndex hT hA hm
    refine ⟨T.offSubc c₀, fun d hd => ?_, fun w hw => T.mem_closure_offSubc hT c₀ w fun ζ hζ => ?_⟩
    · obtain ⟨η, hη, h1⟩ := (T.mem_offSubc_iff d).1 hd
      refine ⟨η, T.i.X.offFc_le c₀ hη, h1, ?_⟩
      have hc : ContinuousAt (fun y => (T.pt y).1) x := (continuous_subtype_val.comp continuous_uliftDown).continuousAt.comp (T.iso.base.isScSmoothOn.continuousOn.continuousAt hV)
      have h2 : (T.pt x).1 = T.i.X.center := congrArg (fun p : T.i.X.Space => p.down.1) hT
      have h3 := hc.eventually (p := fun p => hatRho T.i.X.𝓕.𝔅 T.i.X.hB T.i.X.hβ (hatPar p.1) 0 η = η) (by beta_reduce; rw [h2]; exact eventually_hatRho_eq h0 (T.i.X.offFc_le c₀ hη))
      filter_upwards [h3, hV, hc₀] with y h4 hy hcy
      refine (mem_sphereVec_iff hy ⟨T.offSec η y, T.isSection_offSec η y⟩).2 fun _ => sphereZero_iff.2 fun z hz ζ hζ => ?_
      exact T.form_offSec_eq_zero hη hy h4 _ rfl ζ ((NodedSurface.isClopen_fst c₀).connectedComponent_subset (hcy z hz) hζ)
    · obtain ⟨p, -, hp⟩ := hm.exists_piece_sphere
      obtain ⟨z, hz, -, hsp, hcs, -⟩ := hm.exists_sphere le_rfl (δ.δ 0).pos
      have h1 : ζ ∈ (T.bld x).connSet ((T.bld x).dom.pieceOf z) := (NodedSurface.pieceOf_sigma ζ z).2 (hζ.trans (hc₀.self_of_nhds z hz).symm)
      exact sphereZero_iff.1 ((mem_sphereVec_iff T.mem w).1 hw hm) z hz ζ (hcs ▸ h1)
  · refine ⟨T.offSub, fun d hd => ?_, fun w _ => T.mem_closure_offSub w⟩
    obtain ⟨η, hη, h1⟩ := (T.mem_offSub_iff d).1 hd
    refine ⟨η, hη, h1, ?_⟩
    filter_upwards [eventually_isMarked_bld T, hV] with y h2 hy
    exact (mem_sphereVec_iff hy ⟨T.offSec η y, T.isSection_offSec η y⟩).2 fun h => (hm (h2.1 h)).elim

theorem fiberZero_mem_sphereVec (y : R.S.A.Obj) : Polyfold.fiberZero R.S.A.P y ∈ sphereVec R := (sphereFib R y).zero_mem

theorem sectionSmul_mem_sphereVec {s : R.S.A.Obj → R.S.A.W} (hs : IsSection R.S.A.P s) {f : R.S.A.Obj → ℝ} {y : R.S.A.Obj} (h : s y ∈ sphereVec R) : sectionSmul R.S.A.P f s y ∈ sphereVec R := by
  rw [sectionSmul_apply hs]
  exact (sphereFib R y).smul_mem (f y) (x := ⟨s y, hs y⟩) h

theorem cutSec_mem_sphereVec {V : Set R.S.A.Obj} {f g : R.S.A.Obj → ℝ} {s : R.S.A.Obj → R.S.A.W} (hs : IsSection R.S.A.P s) {y : R.S.A.Obj} (h : y ∈ V → s y ∈ sphereVec R) : cutSec V f g s y ∈ sphereVec R := by
  unfold cutSec
  split_ifs with hy
  · exact sectionSmul_mem_sphereVec hs.sectionSmul (sectionSmul_mem_sphereVec hs (h hy))
  · exact fiberZero_mem_sphereVec y

/-- A vector of positive weight is the value of a branch. -/
theorem exists_branch_of_pos {A : SEP} {Λ : A.W → ℚ≥0} {O : Set A.Obj} {k : ℕ} {s : Fin k → A.Obj → A.W} {σ : Fin k → ℚ≥0} (h : IsLocalRepOn A Λ O s σ) {w : A.W} (hw : A.P w ∈ O) (h0 : 0 < Λ w) : ∃ i, s i (A.P w) = w := by
  by_contra hn
  rw [h.2.2.2 w hw, Finset.sum_eq_zero fun i _ => if_neg fun hi => hn ⟨i, hi.symm⟩] at h0
  exact lt_irrefl _ h0

/-- **If the seeds vanish on the marked sphere, so do the vectors of positive weight** of the atomic family. -/
theorem mem_sphereFib_of_seed (S : SeedData R.S.A) (h : ∀ j y, S.s j y ∈ sphereVec R) (t : Fin S.ℓ → ℝ) {y : R.S.A.Obj} (w : R.S.A.P ⁻¹' {y}) (hw : 0 < S.Λ t w) : w ∈ sphereFib R y := by
  have hs : ∀ y, paramSec S.s t y ∈ sphereVec R := fun y => by
    rw [paramSec_apply (fun j => (S.isScPlusSection j).1)]
    exact Submodule.sum_mem (sphereFib R y) fun j _ => Submodule.smul_mem _ _ (h j y)
  obtain ⟨w, rfl⟩ := w
  change w ∈ sphereVec R
  have key : ∀ v : R.S.A.W, R.S.A.P v ∈ S.R.U → 0 < S.Λ t v → v ∈ sphereVec R := fun v hv h0 => by
    obtain ⟨i, hi⟩ := exists_branch_of_pos (S.isLocalRepOn_branch t) hv h0
    rw [← hi]
    refine Eq.mp (congrArg (· ∈ sphereVec R) (natTerm_paramSec S.R (fun j => (S.isScPlusSection j).1) t _ hv)) ?_
    rw [EpStrongBundle.natTerm_of_mem S.R _ _ hv]
    exact μ_mem_sphereVec.2 (hs _)
  by_cases hr : R.S.A.P w ∈ R.S.A.X.saturation S.R.U
  · obtain ⟨y, hy, hyz⟩ := hr
    obtain ⟨φ, h1, h2⟩ := R.S.A.X.π_eq_π_iff.1 hyz.symm
    have h3 := (S.isScPlusMultisection_Λ t).1
    have h4 : R.S.A.P (R.S.A.E.μ ⟨(φ, w), h1.symm⟩) = y := (R.S.A.E.P_μ _).trans h2
    exact μ_mem_sphereVec.1 (key _ (h4.symm ▸ hy) ((h3 _).symm ▸ hw))
  · obtain ⟨i, hi⟩ := exists_branch_of_pos (S.isLocalRepOn_zero t) (fun h2 => hr ((S.atom t).saturation_closure_V_subset h2)) hw
    rw [← hi, paramSec_fiberZero]
    exact fiberZero_mem_sphereVec _

theorem SphereNear.mono_near {Λ Λ' : R.S.A.W → ℚ≥0} {x : R.S.A.Obj} (h : SphereNear R Λ x) {P : Set R.S.A.Obj} (hP : P ∈ 𝓝 x) (he : ∀ w, R.S.A.P w ∈ P → Λ' w = Λ w) : SphereNear R Λ' x := by
  filter_upwards [h, hP] with y h1 h2 w hw
  exact h1 w (by rwa [he w.1 (by rw [show R.S.A.P w.1 = y from w.2]; exact h2)] at hw)

/-! ## 2. The families -/

set_option maxHeartbeats 1000000 in
/-- **The class of the multisections without perturbation on the marked sphere has parameter families off the boundary**, for every representative of the Cauchy–Riemann section on the space of stable buildings. -/
theorem hasFamilies_sphereClass (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) : (sphereClass R).HasFamilies R.F R.S.A.X.PObj.boundary := by
  obtain ⟨hf, hft⟩ := isTameFredholm_rep hn hR
  have hX : R.S.A.X.IsTame := (((crBundle (buildingsData δ) holdsForSmall_true fibreTransitions).isTame_iff).1 (isTame_crBundle _ _ _) R.S R.hS)
  have hbump : R.S.A.X.PObj.AdmitsBumpFunctions := ((crBundle (buildingsData δ) holdsForSmall_true fibreTransitions).polyfold.definition_16_1_5_one).1 (admitsBumpFunctions_crBundle _ _ _) _ (congrArg StrongPolyfoldBundle.polyfold R.hS)
  intro V Λ C hV hVs hΛ _ hC hCV x hxC hxZ hpos
  have hsec : IsSection R.S.A.P R.F := hft.isScSmooth.1
  have hZ : IsClosed R.S.A.X.PObj.boundary := R.S.A.X.PObj.isClosed_boundary
  have hZs : R.S.A.X.IsSaturated R.S.A.X.PObj.boundary := isSaturated_boundary
  obtain ⟨ψ, hψ, hψφ, -, hψV, P, hPo, hPs, hCP, hPV, hψ1⟩ := exists_cutoff_functor hbump hV hVs hC hCV
  set Λ₀ := multisectionSmulFun ψ Λ with hΛ₀def
  have hΛ₀ : IsScPlusMultisection R.S.A Λ₀ := isScPlusMultisection_cutoff hVs hΛ.1 (fun y hy => (ebClass R).hasRepNear (hΛ.2 y hy).1) hψ hψφ hψV
  have hΛ₀P : ∀ w, R.S.A.P w ∈ P → Λ₀ w = Λ w := fun w hw => by
    rw [hΛ₀def]
    unfold multisectionSmulFun
    rw [hψ1 _ hw, multisectionSmul_one]
  set y₀ := R.S.A.X.PObj.levelVal 1 x with hy₀
  have hpos₀ : 0 < Λ₀ (R.F y₀) := by rw [hΛ₀P _ (by rw [hsec]; exact hCP hxC)]; exact hpos
  -- the vectors
  obtain ⟨ℓ₀, S₀, hS₀, W₀, -, hxW₀, hW₀⟩ := exists_preSeedRel hX (MPolyfold.AdmitsBumpFunctions.hasScPlusSectionsThrough hbump) hf hft hΛ₀ hpos₀
  obtain ⟨T, hT, hA⟩ := exists_triv_area_at R y₀
  have hT0 := T.top_eq_zero hT
  obtain ⟨D, hD, hD'⟩ := T.exists_sphereSub hT hA (hT0 hxZ)
  have hnear₀ : SphereNear R Λ₀ y₀ := (hΛ.2 y₀ (hCV hxC)).2.mono_near (hPo.mem_nhds (hCP hxC)) hΛ₀P
  obtain ⟨ℓ, d, hd, hd'⟩ := exists_isParamOntoVecRel_of_closure hf hΛ₀ (hW₀ x hxW₀ hpos₀) (D := D) fun L hL φ hφ hx m W T' hT' w =>
    let ⟨u, hu, h⟩ := exists_sub_mem_sphereFib hn hR hxZ hnear₀ hpos₀ L hL φ hφ hx m W T' hT' w
    ⟨u, hu, hD' _ h⟩
  choose η hη hηd hηs using fun j => hD (d j) (hd j)
  obtain ⟨N₀, hN₀, hN₀o, hxN₀⟩ := eventually_nhds_iff.1 (eventually_all.2 hηs)
  obtain ⟨N, hNo, hxN, hNT, hN⟩ := T.exists_blindNear_offSec hT (hT0 hxZ) hη
  have hNo' := hNo.inter hN₀o
  -- the neighbourhoods and the cut-off functions
  have hW₁ : IsOpen (V ∩ (R.S.A.X.PObj.boundary)ᶜ ∩ (N ∩ N₀)) := (hV.inter hZ.isOpen_compl).inter hNo'
  obtain ⟨Rn, V', hprop, hRU, hVo, hxV, hVinv, hVcl⟩ := exists_atomicNbhd y₀ hW₁ ⟨⟨hCV hxC, hxZ⟩, hxN, hxN₀⟩
  have hVN' : V' ⊆ N ∩ N₀ := (subset_closure.trans hVcl).trans (hRU.trans inter_subset_right)
  have hVN : V' ⊆ N := hVN'.trans inter_subset_left
  have hsatO : IsOpen (R.S.A.X.saturation V') := (R.S.A.X.proposition_7_1_8 V' hVo).preimage R.S.A.X.continuous_π
  have hsatS : R.S.A.X.IsSaturated (R.S.A.X.saturation V') := EpGroupoid.isSaturated_preimage_π _ _
  obtain ⟨Vχ, χ, hVχ, hVχs, hCχ, -, hχ, -, ⟨O, hO, hDO, hχO⟩, O', -, hDO', hχO'⟩ := exists_cutoff_ebClass R hC (D₀ := (R.S.A.X.saturation V')ᶜ) (D₁ := R.S.A.X.π ⁻¹' {R.S.A.X.π y₀})
    (EpGroupoid.isSaturated_compl _ hsatS) hsatO.isClosed_compl (EpGroupoid.isSaturated_preimage_π _ _) (isClosed_singleton.preimage R.S.A.X.continuous_π)
    (disjoint_left.2 fun z hz hz' => hz ⟨y₀, hxV, (show R.S.A.X.π z = R.S.A.X.π y₀ from hz').symm⟩)
  have hχs : R.S.A.X.PObj.IsScSmoothOn realPolyfold χ Vχ := MPolyfold.IsScSmoothOn.of_locally hVχ fun z hz => by
    obtain ⟨T', -⟩ := exists_triv_centered R z
    obtain ⟨L, V₁, h1, h2, h3⟩ := (ebClass_fn_iff T' T'.i.X.isDiscs_chart).1 (hχ z hz).1
    exact ⟨_, h1.inter hVχ, ⟨h2, hz⟩, inter_subset_right, h3.smooth.mono (h1.inter hVχ) inter_subset_left⟩
  obtain ⟨ψ₁, hψ₁, -, -, hψ₁V, Q₁, hQ₁o, hQ₁s, hCQ₁, hQ₁V, hψ₁1⟩ := exists_cutoff_functor hbump hVχ hVχs hC hCχ
  have hVO : closure V' \ V' ⊆ O := fun z hz => hDO fun hzs => by
    have h1 : z ∈ (R.S.A.X.saturation V' \ V') ∩ Rn.U := ⟨⟨hzs, hz.2⟩, hVcl hz.1⟩
    rw [EpGroupoid.saturation_diff_inter_eq_empty Rn (subset_closure.trans hVcl) hVinv] at h1
    exact h1
  -- the seeds
  have hσ := fun j => T.isSection_offSec (η j)
  have hseed := fun j => isScPlusSection_cutSec (f := ψ₁) hVo hVχ hO (hVN.trans hNT) (hσ j) (T.isScPlusSectionOn_offSec (offF_smooth (hη j))) hψ₁ hψ₁V hχs hχO hVO
  let S : SeedData R.S.A := ⟨y₀, Rn, hprop, V', hVo, hxV, hVinv, hVcl, ℓ, fun j => cutSec V' ψ₁ χ (T.offSec (η j)), fun j => (hseed j).1, fun j => (hseed j).2⟩
  have hUsat : R.S.A.X.saturation S.R.U ⊆ V ∩ (R.S.A.X.PObj.boundary)ᶜ :=
    EpGroupoid.saturation_subset_of_isSaturated (X := R.S.A.X) (EpGroupoid.isSaturated_inter hVs (EpGroupoid.isSaturated_compl _ hZs)) (hRU.trans inter_subset_left)
  have hblind : ∀ (t : Fin S.ℓ → ℝ), ∀ y ∈ S.R.U ∩ Q₁, BlindNear R y (paramSec S.s t) := fun t y hy => by
    by_cases hyV : y ∈ V'
    · have h1 : BlindNear R y (sectionSmul R.S.A.P χ (T.offSec (∑ j, t j • η j))) := (hN t y (hVN hyV)).smul (T.isSection_offSec _) (hχ y (hQ₁V hy.2)).1
      refine h1.congr (hVo.inter hQ₁o) ⟨hyV, hy.2⟩ fun z hz => ?_
      have h2 : ∀ j, S.s j z = sectionSmul R.S.A.P χ (T.offSec (η j)) z := fun j =>
        (cutSec_eqOn V' ψ₁ χ (T.offSec (η j)) hz.1).trans (sectionSmul_of_one (hσ j).sectionSmul (hψ₁1 z hz.2))
      refine (paramSec_congr_pt (fun j => (S.isScPlusSection j).1) (fun j => (hσ j).sectionSmul) t h2).trans ((congrFun (paramSec_sectionSmul hσ χ t) z).trans ?_)
      have h3 := T.paramSec_offSec η t (hNT (hVN hz.1))
      rw [sectionSmul_apply (isSection_paramSec _ _), sectionSmul_apply (T.isSection_offSec _)]
      exact congrArg (fun v : R.S.A.P ⁻¹' {z} => ((χ z • v : R.S.A.P ⁻¹' {z}) : R.S.A.W)) (Subtype.ext h3)
    · obtain ⟨N₁, h1, h2, h3⟩ : ∃ N₁ : Set R.S.A.Obj, IsOpen N₁ ∧ y ∈ N₁ ∧ ∀ z ∈ N₁, ∀ j, S.s j z = Polyfold.fiberZero R.S.A.P z := by
        have hy' : y ∈ (⋃ j, sectionSupport R.S.A.P (S.s j))ᶜ := fun h => hyV (let ⟨j, hj⟩ := mem_iUnion.1 h; S.support_subset j hj)
        refine ⟨_, (isClosed_iUnion_of_finite fun j => isClosed_closure).isOpen_compl, hy', fun z hz j => ?_⟩
        by_contra hne
        exact hz (mem_iUnion.2 ⟨j, subset_closure hne⟩)
      refine (BlindNear.fiberZero y).congr h1 h2 fun z hz => ?_
      rw [paramSec_congr_pt (fun j => (S.isScPlusSection j).1) (fun _ => isSection_fiberZero) t (h3 z hz), paramSec_fiberZero]
  -- the seeds are `0` on the marked sphere
  have hsph : ∀ j y, S.s j y ∈ sphereVec R := fun j y => cutSec_mem_sphereVec (hσ j) fun hy => hN₀ y (hVN' hy).2 j
  -- the values at `x`
  have hval : ∀ j, S.s j y₀ = (d j).1 := fun j => by
    have h1 : χ y₀ = 1 := hχO' y₀ ⟨hDO' rfl, hCχ hxC⟩
    refine (cutSec_eqOn V' ψ₁ χ (T.offSec (η j)) hxV).trans ((sectionSmul_of_one (hσ j).sectionSmul (hψ₁1 y₀ (hCQ₁ hxC))).trans ((sectionSmul_of_one (hσ j) h1).trans (hηd j)))
  have hW : ∀ y : R.S.A.X.PObj.Level 1, R.S.A.X.PObj.levelVal 1 y ∈ ({y₀} : Set R.S.A.Obj) → 0 < Λ₀ (R.F (R.S.A.X.PObj.levelVal 1 y)) →
      IsParamOntoVecRel R.F Λ₀ y (fun j => ⟨S.s j (R.S.A.X.PObj.levelVal 1 y), (S.isScPlusSection j).1 _⟩) := fun y hy _ => by
    obtain rfl : y = x := R.S.A.X.PObj.levelVal_injective 1 hy
    have h1 : (fun j => (⟨S.s j (R.S.A.X.PObj.levelVal 1 y), (S.isScPlusSection j).1 _⟩ : R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 y})) = d := funext fun j => Subtype.ext (hval j)
    rw [h1]; exact hd'
  have hxQ' : y₀ ∈ ⋂ k, S.R.U ∩ S.R.Φ k ⁻¹' {y₀} := mem_iInter.2 fun k => ⟨S.R.mem_U, S.R.Φ_self k⟩
  refine ⟨V ∩ Q₁, S.ℓ, S.Λ, hV.inter hQ₁o, EpGroupoid.isSaturated_inter hVs hQ₁s, subset_inter hCV hCQ₁, inter_subset_left,
    fun t => ⟨(S.isScPlusMultisection_Λ t).1.isWFunctorOn _, fun z hz => ⟨ebClass_mem_seed S t hQ₁s (hblind t) hz.2, Eventually.of_forall fun y => mem_sphereFib_of_seed S hsph t⟩⟩, fun y _ => S.isLinearFamily y, fun t => ?_,
    (S.isParamOntoAtRel hf hΛ₀ hW x hxQ' hpos₀).congr hf (hΛ₀.hasRepNear _) (EqNear.symm ⟨P, hPo, hCP hxC, hΛ₀P⟩) ⟨univ, isOpen_univ, mem_univ _, fun _ _ _ => rfl⟩⟩
  exact disjoint_left.2 fun z hz hzZ => (hUsat (S.domSupp_Λ_subset t hz)).2 hzZ.2

end SFT
