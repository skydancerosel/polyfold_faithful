import SFT.Marked.BranchNearby
import SFT.Marked.BranchSigns
import SFT.Marked.ChartOrientation
import SFT.Marked.CutDeco

/-!
# The weighted oriented branches near a solution with two floors, for all ends

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1, 15.4 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 9.3.8, 12.5.4, Theorem 15.1.1.

Let `x` lie over a solution `join v u M` with two floors, let `cut_u`, `cut_v` be the cut maps on a neighbourhood of `x`, and let `d`, `d'` be decorations of `v`, `u` which fit to `M`. The ends may lie over bad orbits, and an odd orbit may occur several times. Then the orientations for the lists of the ends are in general not
invariant under the morphisms. In the charts around `x_u = cut_u(x)`, `x_v = cut_v(x)` the decorations are continued, and `chartOr` is the orientation for the continued decorations. It is continuous.

* `exists_mor_repOr_chartOr`: an isomorphism from the building over `z` to the one over `y'` belongs to a morphism `y' → z`, which carries the orientation for the image of a continued decoration to `chartOr`;
* **`PerturbationOver.eventually_isBranchProduct_deco`**: at all solutions `a` of the face near `x` the weighted oriented branches are the products of those at `cut_u(a)` and `cut_v(a)`, with the orientations `chartOr` and the sign `(-1)^{ind u} · faceSign`, which is the same at all `a`, through the derivatives of the cut maps followed by the derivatives of automorphisms of `cut_u(a)` and `cut_v(a)`. Through the derivatives of the cut maps alone this holds with this sign or the opposite one.

If the automorphisms of `cut_u(a)` and `cut_v(a)` act trivially on the images of `T^R_aX`, the first relation is the one for the cut maps: `IsBranchProduct.congr`.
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

/-! ## 1. Morphisms and continued decorations -/

/-- **A morphism for an isomorphism of the floors.** Let `d₁` over `z` belong to `d` in the chart `T`, and let `f` be an isomorphism from the building over `z` to the one over `y'`. There is a morphism `ρ : y' → z` which carries the orientation for `f d₁` to `chartOr` for `d`. -/
theorem exists_mor_repOr_chartOr {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x₀ x : R.S.A.Obj} {T : ChartTriv R x₀} {hx : x ∈ T.V} {d : Deco 𝔉.basePoint (T.bld x)} {z : R.S.A.Obj} {y y' : R.S.A.X.PObj.Level 1} (hz : z = R.S.A.X.PObj.levelVal 1 y) (hzV : z ∈ T.V)
    (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) (hs' : R.S.A.X.PObj.levelVal 1 y' ∈ R.S.A.X.PObj.smoothSet) {d₁ : Deco 𝔉.basePoint (T.bld z)} (hp : T.Par d d₁) (T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 y')) (f : Building.Iso (T.bld z) (T'.bld (R.S.A.X.PObj.levelVal 1 y'))) :
    ∃ (ρ : R.S.A.Mor) (h1 : R.S.A.X.src ρ = R.S.A.X.PObj.levelVal 1 y') (h2 : R.S.A.X.tgt ρ = R.S.A.X.PObj.levelVal 1 y),
      R.S.A.E.orMor (isTameFredholm_rep hn hR).1 (hasScPlusSectionsThrough_rep R) ρ h1 h2 hs' hs (repOr hn hR 𝔉 y' T' (d₁.map f) hs') = chartOr hn hR 𝔉 T hx d _ hs := by
  subst hz
  obtain ⟨ψ, h3, h4, h5⟩ := ChartTriv.exists_morIso_eq (T := T.move hzV) (T' := T') hzV T'.mem f
  refine ⟨R.S.A.X.inv ψ, (R.S.A.X.src_inv ψ).trans h4, (R.S.A.X.tgt_inv ψ).trans h3, ?_⟩
  have h6 := limDeco_map (hd := hR) (hX := isTame_rep R) (hF := (isTameFredholm_rep hn hR).1) (hft := (isTameFredholm_rep hn hR).2) (hsec := hasScPlusSectionsThrough_rep R) (hn := hn) (hb := 𝔉.isBased_basePoint) (centreContinuous_rep hn hR 𝔉) (T.move hzV) T' ψ h3 h4 d₁ hs hs'
  rw [h5] at h6
  have h7 := R.S.A.E.orMor_inv (isTameFredholm_rep hn hR).1 (hasScPlusSectionsThrough_rep R) h3 h4 hs hs'
  rw [h7, Equiv.symm_apply_eq]
  exact h6.symm.trans (congrArg _ (chartOr_eq hn hR hzV hs hp).symm)

/-- `T(ρ ∘ σ⁻¹) ∘ Tσ = Tρ`. -/
theorem tangentMorCLE_comp_inv {y y₁ y₂ : R.S.A.X.PObj.Level 1} {ρ σ : R.S.A.Mor} (hρ : ρ ∈ R.S.A.X.PMor.levelSet 1) (hσ : σ ∈ R.S.A.X.PMor.levelSet 1) (hφ : R.S.A.X.comp ρ (R.S.A.X.inv σ) ∈ R.S.A.X.PMor.levelSet 1) (a1 : R.S.A.X.PObj.levelVal 1 y = R.S.A.X.src ρ) (a2 : R.S.A.X.PObj.levelVal 1 y₂ = R.S.A.X.tgt ρ)
    (b1 : R.S.A.X.PObj.levelVal 1 y = R.S.A.X.src σ) (b2 : R.S.A.X.PObj.levelVal 1 y₁ = R.S.A.X.tgt σ) (c1 : R.S.A.X.PObj.levelVal 1 y₁ = R.S.A.X.src (R.S.A.X.comp ρ (R.S.A.X.inv σ))) (c2 : R.S.A.X.PObj.levelVal 1 y₂ = R.S.A.X.tgt (R.S.A.X.comp ρ (R.S.A.X.inv σ))) (α : R.S.A.X.PObj.tangentFiber y) :
    R.S.A.X.tangentMorCLE hφ c1 c2 (R.S.A.X.tangentMorCLE hσ b1 b2 α) = R.S.A.X.tangentMorCLE hρ a1 a2 α := by
  have hα : R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.tangentProj α.1) = R.S.A.X.src σ := (congrArg (R.S.A.X.PObj.levelVal 1) α.2).trans b1
  refine Subtype.ext ?_
  rw [tangentMorCLE_apply, tangentMorCLE_apply, tangentMorCLE_apply, R.S.A.X.tangentMor_comp (R.S.A.X.inv_mem_levelSet_one hσ) (by rw [R.S.A.X.tgt_inv]; exact a1.symm.trans b1), R.S.A.X.tangentMor_inv_tangentMor hσ hα]
  rw [R.S.A.X.levelVal_tangentProj_tangentMor hσ hα, R.S.A.X.src_inv]

/-! ## 2. The solutions of the face near `x` -/

namespace PerturbationOver

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)}
  {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} {S : ScOperator 𝔤.c.φ.model.E 𝔤.V} {e : 𝒥 ≃ Fin ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top + 1)}
  {O : Set R.S.A.Obj} {bv bu : 𝒥}

set_option maxHeartbeats 8000000 in
include h in
/-- **The weighted oriented branches at all solutions of the face near `x`, through the same cut maps, for all ends.** Let `x` lie over the solution `join v u M` with two floors, let `S` give the cut maps `cut_b` of a germ at `x` which carries the decorations `d`, `d'` along, and let `b_v`, `b_u` be the parts over the lower and the upper floor. Let `o` be an orientation over
a neighbourhood of `x` which belongs to the lists of the orbits at `N_u' N_v` and `P_u P_v'`; at `x_u`, `x_v` take the orientations `chartOr` for the decorations `f_u d'`, `f_v d` continued in the charts. No condition on the ends of `v`, `u` is needed.
Then for all solutions `a` near `x` with `d(a) = 1`:
(1) there are automorphisms `φ_u`, `φ_v` of `cut_u(a)`, `cut_v(a)`, such that the weighted oriented branches at `a` are the products of those at `cut_u(a)`, `cut_v(a)` through `Tφ_u ∘ T cut_u`, `Tφ_v ∘ T cut_v`, with the sign `(-1)^k · faceSign`, `k = ind u`; the sign is the same at all `a`;
(2) through `T cut_u`, `T cut_v` they are the products with this sign or the opposite one. -/
theorem eventually_isBranchProduct_deco (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (𝒜 : Ambient J Φ) (nu : ∀ z, ¬ u.data.IsTrivialCyl z) (hα : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hsp : SplitsAtFloors 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M))
    (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hS : 𝔤.IsCut S) (hO : CutsOn 𝔤 S (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) e O) (hbv : (e bv).1 = 0) (hbu : (e bu).1 = 1)
    (hT : ∀ w ∈ 𝔤.U, 𝔤.pt w ∈ T.V) (hTb : ∀ b, ∀ w ∈ 𝔤.U, 𝔤.ptb b w ∈ (Tb b).V) {d : Deco 𝔉.basePoint v} {d' : Deco 𝔉.basePoint u} {fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))} {fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))}
    (hc : CarriesDeco M d d' T Tb 𝔤 bv bu fv fu) {V : Set R.S.A.Obj} (hV : IsOpen V) (hxV : R.S.A.X.PObj.levelVal 1 x ∈ V)
    {o : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy} (ho : IsListOrientation R hn hR 𝔉 V ((freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit) (d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit) o) {k : ℕ} (hk : HasInd R u k) :
    ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), R.S.A.X.PObj.degIndex a = 1 → 0 < pullΛ R Λ (R.F a) → ∀ (y yu yv : R.S.A.X.PObj.Level 1) (_ : R.S.A.X.PObj.levelVal 1 y = a) (hyS : R.S.A.X.PObj.levelVal 1 y ∈ 𝔤.cutDom S) (hyu : 𝔤.cut S bu (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 yu)
      (hyv : 𝔤.cut S bv (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 yv) (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) (hsu : R.S.A.X.PObj.levelVal 1 yu ∈ R.S.A.X.PObj.smoothSet) (hsv : R.S.A.X.PObj.levelVal 1 yv ∈ R.S.A.X.PObj.smoothSet),
      (∃ (φu φv : R.S.A.Mor) (hφu : φu ∈ R.S.A.X.PMor.levelSet 1) (hφv : φv ∈ R.S.A.X.PMor.levelSet 1) (iu : R.S.A.X.PObj.levelVal 1 yu = R.S.A.X.src φu) (ju : R.S.A.X.PObj.levelVal 1 yu = R.S.A.X.tgt φu) (iv : R.S.A.X.PObj.levelVal 1 yv = R.S.A.X.src φv) (jv : R.S.A.X.PObj.levelVal 1 yv = R.S.A.X.tgt φv),
        IsBranchProduct (isTameFredholm_rep hn hR).1.2 (pullΛ R Λ) ((R.S.A.X.tangentMorCLE hφu iu ju : R.S.A.X.PObj.tangentFiber yu →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yu) ∘ₗ (tangentMapOnCLM (hS.isScSmoothOn_cut bu) hyS hyu : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yu))
          ((R.S.A.X.tangentMorCLE hφv iv jv : R.S.A.X.PObj.tangentFiber yv →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yv) ∘ₗ (tangentMapOnCLM (hS.isScSmoothOn_cut bv) hyS hyv : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yv))
          (o _ hs) (chartOr hn hR 𝔉 (Tb bu) (Tb bu).mem (d'.map fu) _ hsu) (chartOr hn hR 𝔉 (Tb bv) (Tb bv).mem (d.map fv) _ hsv) ((-1) ^ k * faceSign M d d' 𝔉.orbPar)) ∧
      ∃ s : ℚ, (s = (-1) ^ k * faceSign M d d' 𝔉.orbPar ∨ s = -((-1) ^ k * faceSign M d d' 𝔉.orbPar)) ∧
        IsBranchProduct (isTameFredholm_rep hn hR).1.2 (pullΛ R Λ) (tangentMapOnCLM (hS.isScSmoothOn_cut bu) hyS hyu : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yu)
          (tangentMapOnCLM (hS.isScSmoothOn_cut bv) hyS hyv : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yv) (o _ hs) (chartOr hn hR 𝔉 (Tb bu) (Tb bu).mem (d'.map fu) _ hsu) (chartOr hn hR 𝔉 (Tb bv) (Tb bv).mem (d.map fv) _ hsv) s := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  have hs₀ : IsSection R.S.A.P R.F := hF.1.1.1
  have hfl := hsp.self.solution_iff.1 hα
  have hdx : R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) = 1 := degIndex_eq_top hx
  have hcut : ∀ {b : 𝒥} {N : Set R.S.A.Obj}, IsOpen N → R.S.A.X.PObj.levelVal 1 (xb b) ∈ N → ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), 𝔤.cut S b a ∈ N := fun {b N} hN hb =>
    ((hS.isScSmoothOn_cut b).continuousOn.continuousAt ((𝔤.isOpen_cutDom S).mem_nhds (𝔤.mem_cutDom S))).eventually (by rw [VarGerm.cut_center]; exact hN.mem_nhds hb)
  have hus : IsSolutionFor 𝒰 Λ u := (hfl.2 1 le_rfl).iso (floorBlock_join_upp hv hu M nu)
  have hzu : R.g (R.S.A.X.PObj.levelVal 1 (xb bu)) = buildingClass δ u := by
    rw [← VarGerm.cut_center (𝔤 := 𝔤) (S := S) bu, hO.floor _ hO.mem rfl _ hx bu (Nat.lt_succ_iff.1 (e bu).2)]
    have key : ∀ (i : ℕ) (hi : i ≤ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top), i = 1 → buildingClass δ ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorBlock hi) = buildingClass δ u := by
      rintro i hi rfl
      exact buildingClass_eq.2 (floorBlock_join_upp hv hu M nu)
    exact key _ _ hbu
  have hzi : R.S.A.X.PObj.levelVal 1 (xb bu) ∈ indexPart R.S.A R.F ((k : ℤ) - 1) := (mem_indexPart_iff (admitsBumpFunctions_rep R) hft (h.exists_level hR hF hus hzu).choose_spec.2.1).2 (h.isIndexAt_of_hasInd hR hF hus hk hzu)
  have hU : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), R.g a ∈ 𝒰 := (R.isOpen_over h.isOpen).mem_nhds (show R.g _ ∈ 𝒰 from hx ▸ hα.1)
  filter_upwards [hS.eventually_pt, hO.isOpen.mem_nhds hO.mem, hV.mem_nhds hxV, hcut (isOpen_indexPart _) hzi, hU, hsp.eventually_splits hx] with a h1 haO haV hai haU hsa hda hpos y yu yv hy hyS hyu hyv hs hsu hsv
  subst hy
  have hsol : ∀ γ : Building H 3 (δ.δ 0).δ, R.g (R.S.A.X.PObj.levelVal 1 y) = buildingClass δ γ → IsSolutionFor 𝒰 Λ γ := fun γ hγ => ⟨hγ ▸ haU, by rw [← pullΛ_section hR hs₀ Λ hγ]; exact hpos⟩
  have hw : 𝔤.coord S (R.S.A.X.PObj.levelVal 1 y) ∈ 𝔤.U := h1.1.2
  have hpt : 𝔤.pt (𝔤.coord S (R.S.A.X.PObj.levelVal 1 y)) = R.S.A.X.PObj.levelVal 1 y := h1.2 (hda.trans hdx.symm)
  have hcyl : (T.bld (𝔤.pt (𝔤.coord S (R.S.A.X.PObj.levelVal 1 y)))).CylHolomorphic := by
    have h3 := (congrArg R.g hpt.symm).trans (buildingClass_bld T (hT _ hw)).symm
    exact ((hsa _ h3 ((degIndex_eq_top h3).symm.trans hda)).self.solution_iff.1 (hsol _ h3)).1
  -- the continued decorations at `a`
  obtain ⟨d₁, p₁⟩ := ChartTriv.exists_par (T := Tb bv) (𝔤.ptb bv (𝔤.coord S (R.S.A.X.PObj.levelVal 1 y))) (d.map fv)
  obtain ⟨d₁', p₁'⟩ := ChartTriv.exists_par (T := Tb bu) (𝔤.ptb bu (𝔤.coord S (R.S.A.X.PObj.levelVal 1 y))) (d'.map fu)
  obtain ⟨hv₁, hu₁, M₁, nv₁, nu₁, ⟨f₁⟩, hd₁, hsgn, l1, l2, l3, l4⟩ := hc _ hw hcyl d₁ d₁' p₁ p₁'
  have hγ : R.g (R.S.A.X.PObj.levelVal 1 y) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv₁ hu₁ M₁) := ((congrArg R.g hpt.symm).trans (buildingClass_bld T (hT _ hw)).symm).trans (buildingClass_eq.2 ⟨f₁.symm⟩)
  have hα₁ := hsol _ hγ
  have hsp₁ := hsa _ hγ rfl
  have hfl₁ := hsp₁.self.solution_iff.1 hα₁
  have hk₁ : HasInd R ((Tb bu).bld (𝔤.ptb bu (𝔤.coord S (R.S.A.X.PObj.levelVal 1 y)))) k := by
    have hus₁ : IsSolutionFor 𝒰 Λ ((Tb bu).bld (𝔤.ptb bu (𝔤.coord S (R.S.A.X.PObj.levelVal 1 y)))) := (hfl₁.2 1 le_rfl).iso (floorBlock_join_upp hv₁ hu₁ M₁ nu₁)
    have h3 := (buildingClass_bld (Tb bu) (hTb bu _ hw)).symm
    exact ⟨_, h3, isIndexAt_of_mem_indexPart hai (h.exists_level hR hF hus₁ h3).choose_spec.2.1⟩
  obtain ⟨𝒥', h𝒥', T', xb', Tb', 𝔤', e', S', hS', O', bv', bu', -, -, hO', -, hred, hdeg, hbv', hbu', -, h2⟩ := h.exists_isBranchProduct hn hR 𝔉 𝒜 hv₁ hu₁ M₁ nv₁ nu₁ hα₁ hsp₁ hγ
  obtain ⟨fv', fu', e₁, hN, hP, h3⟩ := h2 d₁ d₁' hd₁
  obtain ⟨σu, hσu, iu, ju, ku⟩ := hO.exists_mor_tangentMap_cut hO' hS hS' haO (hda.trans hdx.symm) hred hdeg (hbu.trans hbu'.symm) hyS hyu
  obtain ⟨σv, hσv, iv, jv, kv⟩ := hO.exists_mor_tangentMap_cut hO' hS hS' haO (hda.trans hdx.symm) hred hdeg (hbv.trans hbv'.symm) hyS hyv
  have hxb : ∀ b, R.g (R.S.A.X.PObj.levelVal 1 (xb' b)) = buildingClass δ ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv₁ hu₁ M₁).floorBlock (Nat.lt_succ_iff.1 (e' b).2)) := fun b =>
    (congrArg R.g (VarGerm.cut_center b).symm).trans (hO'.floor _ hO'.mem rfl _ hγ b (Nat.lt_succ_iff.1 (e' b).2))
  have hsb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) ∈ R.S.A.X.PObj.smoothSet := fun b => (h.exists_level hR hF (hfl₁.2 _ _) (hxb b)).choose_spec.2.1
  have hlin : ∀ b, Nonempty (LocalLinData R.S.A (pullΛ R Λ) (xb' b)) := fun b => h.nonempty_localLinData (hxb b ▸ (hfl₁.2 _ _).1)
  -- the orientations at the floors of the germ at `a`
  obtain ⟨ρu, ru1, ru2, ru3⟩ := exists_mor_repOr_chartOr hn hR (hx := (Tb bu).mem) hyu (hTb bu _ hw) hsu (hsb bu') p₁' (Tb' bu') fu'
  obtain ⟨ρv, rv1, rv2, rv3⟩ := exists_mor_repOr_chartOr hn hR (hx := (Tb bv).mem) hyv (hTb bv _ hw) hsv (hsb bv') p₁ (Tb' bv') fv'
  have hρu : ρu ∈ R.S.A.X.PMor.levelSet 1 := R.S.A.X.mem_levelSet_one_of_src (ru1 ▸ hsb bu')
  have hρv : ρv ∈ R.S.A.X.PMor.levelSet 1 := R.S.A.X.mem_levelSet_one_of_src (rv1 ▸ hsb bv')
  have h4 := h3 hs (hsb bu') (hsb bv') hk₁
  have k0 : repOr hn hR 𝔉 y T' e₁ hs = o _ hs := ho T' T'.mem haV hs e₁.num ⟨by rw [← l1, ← l2]; exact hN, by rw [← l3, ← l4]; exact hP⟩
  rw [k0, hsgn] at h4
  constructor
  · have cu : R.S.A.X.src ρu = R.S.A.X.tgt (R.S.A.X.inv σu) := by rw [R.S.A.X.tgt_inv, ru1, iu]
    have cv : R.S.A.X.src ρv = R.S.A.X.tgt (R.S.A.X.inv σv) := by rw [R.S.A.X.tgt_inv, rv1, iv]
    have su : R.S.A.X.PObj.levelVal 1 yu = R.S.A.X.src (R.S.A.X.comp ρu (R.S.A.X.inv σu)) := by rw [R.S.A.X.src_comp _ _ cu, R.S.A.X.src_inv, ← ju]
    have sv : R.S.A.X.PObj.levelVal 1 yv = R.S.A.X.src (R.S.A.X.comp ρv (R.S.A.X.inv σv)) := by rw [R.S.A.X.src_comp _ _ cv, R.S.A.X.src_inv, ← jv]
    have tu : R.S.A.X.PObj.levelVal 1 yu = R.S.A.X.tgt (R.S.A.X.comp ρu (R.S.A.X.inv σu)) := by rw [R.S.A.X.tgt_comp _ _ cu, ru2]
    have tv : R.S.A.X.PObj.levelVal 1 yv = R.S.A.X.tgt (R.S.A.X.comp ρv (R.S.A.X.inv σv)) := by rw [R.S.A.X.tgt_comp _ _ cv, rv2]
    have hφu : R.S.A.X.comp ρu (R.S.A.X.inv σu) ∈ R.S.A.X.PMor.levelSet 1 := R.S.A.X.mem_levelSet_one_of_src (su ▸ hsu)
    have hφv : R.S.A.X.comp ρv (R.S.A.X.inv σv) ∈ R.S.A.X.PMor.levelSet 1 := R.S.A.X.mem_levelSet_one_of_src (sv ▸ hsv)
    refine ⟨_, _, hφu, hφv, su, tu, sv, tv, ?_⟩
    have h5 := h4.of_mor hF (hasScPlusSectionsThrough_rep R) isWFunctor_pullΛ hρu hρv ru1.symm ru2.symm rv1.symm rv2.symm (hx₀ := hsu) (hx₁ := hsv) (hlin bu') (hlin bv')
      (τ₀ := (R.S.A.X.tangentMorCLE hφu su tu : R.S.A.X.PObj.tangentFiber yu →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yu) ∘ₗ (tangentMapOnCLM (hS.isScSmoothOn_cut bu) hyS hyu : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yu))
      (τ₁ := (R.S.A.X.tangentMorCLE hφv sv tv : R.S.A.X.PObj.tangentFiber yv →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yv) ∘ₗ (tangentMapOnCLM (hS.isScSmoothOn_cut bv) hyS hyv : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yv))
      (fun α hα' => (congrArg (R.S.A.X.tangentMorCLE hφu su tu) (ku α hα')).trans (tangentMorCLE_comp_inv hρu hσu hφu _ _ _ _ _ _ _))
      (fun α hα' => (congrArg (R.S.A.X.tangentMorCLE hφv sv tv) (kv α hα')).trans (tangentMorCLE_comp_inv hρv hσv hφv _ _ _ _ _ _ _))
    exact (congrArg₂ (fun p q => IsBranchProduct hF.2 (pullΛ R Λ) _ _ (o _ hs) p q ((-1) ^ k * faceSign M d d' 𝔉.orbPar)) ru3 rv3).mp h5
  · have h5 := h4.of_mor hF (hasScPlusSectionsThrough_rep R) isWFunctor_pullΛ hσu hσv iu ju iv jv (hx₀ := hsu) (hx₁ := hsv) (hlin bu') (hlin bv') ku kv
    exact h5.exists_sign _ _

end PerturbationOver

end SFT
