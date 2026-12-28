import SFT.Marked.BranchCentre
import SFT.Marked.CutCompare
import SFT.Marked.NearbyJoin

/-!
# The weighted oriented branches at all solutions of a face near a solution with two floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 9.3.8, 12.5.4, Theorem 15.1.1.

Let `x` lie over a solution `join v u M` with two floors, and let `cut_u`, `cut_v` be cut maps on a neighbourhood of `x`.

* `CutsOn.exists_mor_tangentMap_cut`: if `a` is an object of the face near `x`, and `cut'` are the cut maps of a germ at `a`, then `cut` and `cut'` have the same derivatives on `T^R_aX`, up to one morphism between the floors;
* **`PerturbationOver.eventually_isBranchProduct`**: at all solutions `a` of the face near `x` the weighted oriented branches are the products of those at `cut_u(a)` and `cut_v(a)`, through the derivatives of the same cut maps, with one sign `(-1)^{ind u} · faceSign`.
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

universe u₁

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

variable (h : PerturbationOver R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

/-! ## 1. Two germs at an object of the face -/

/-- The invariance of an orientation, for objects which are equal to the source and the target of a morphism. -/
theorem orMor_eq_of_isOrientationOver {A : SEP.{u₁}} {f : A.Obj → A.W} {hX : A.X.PObj.IsTame} {hF : A.E.IsScFredholmSectionFunctor f} {hft : A.B.IsScFredholmSectionTame f} {hsec : A.B.HasScPlusSectionsThrough} {V : Set A.Obj} {o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hF.2 y hy}
    (h : IsOrientationOver hX hF hft hsec V o) (φ : A.Mor) {y y' : A.Obj} (hy : A.X.src φ = y) (hy' : A.X.tgt φ = y') (hV : y ∈ V) (hs : y ∈ A.X.PObj.smoothSet) (hs' : y' ∈ A.X.PObj.smoothSet) : A.E.orMor hF hsec φ hy hy' hs hs' (o _ hs) = o _ hs' := by
  subst hy hy'
  exact h.invariant φ hV hs hs'

section Compare

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {α α' : Building H 3 (δ.δ 0).δ} {x a : R.S.A.X.PObj.Level 1} {𝒥 𝒥' : Type} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 a)}
  {xb : 𝒥 → R.S.A.X.PObj.Level 1} {xb' : 𝒥' → R.S.A.X.PObj.Level 1} {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} {𝔤' : VarGerm R.S.A a xb' fun _ : CylPt (T'.bld (R.S.A.X.PObj.levelVal 1 a)) => valSp ι'}
  {S : ScOperator 𝔤.c.φ.model.E 𝔤.V} {S' : ScOperator 𝔤'.c.φ.model.E 𝔤'.V} {e : 𝒥 ≃ Fin (α.data.top + 1)} {e' : 𝒥' ≃ Fin (α'.data.top + 1)} {O O' : Set R.S.A.Obj}

/-- **The cut maps of two germs, at an object `a` of the face.** Let `cut_b` be a cut map near `x`, let `a` be near `x` with the same degeneracy index, and let `cut'_{b'}` be a cut map near `a` for the same floor. There is a morphism `σ : cut'_{b'}(a) → cut_b(a)` with `T cut_b = Tσ ∘ T cut'_{b'}` on `T^R_aX`. -/
theorem CutsOn.exists_mor_tangentMap_cut (hO : CutsOn 𝔤 S α e O) (hO' : CutsOn 𝔤' S' α' e' O') (hS : 𝔤.IsCut S) (hS' : 𝔤'.IsCut S') (ha : R.S.A.X.PObj.levelVal 1 a ∈ O) (hda : R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 a) = R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x))
    (hred : ∀ α : R.S.A.X.PObj.tangentFiber a, α ∈ R.S.A.X.PObj.redFiber a ↔ ∃ v, fiberCoord 𝔤'.c.isChart 𝔤'.mem α = scDeriv 𝔤'.U 𝔤'.g 0 v) (hdeg : ∀ᶠ u in 𝓝 (0 : 𝔤'.V 0), R.S.A.X.PObj.degIndex (𝔤'.pt u) = R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 a))
    {b : 𝒥} {b' : 𝒥'} (hb : (e b).1 = (e' b').1) (haS : R.S.A.X.PObj.levelVal 1 a ∈ 𝔤.cutDom S) {ab : R.S.A.X.PObj.Level 1} (hab : 𝔤.cut S b (R.S.A.X.PObj.levelVal 1 a) = R.S.A.X.PObj.levelVal 1 ab) :
    ∃ (σ : R.S.A.Mor) (hσ : σ ∈ R.S.A.X.PMor.levelSet 1) (h1 : R.S.A.X.PObj.levelVal 1 (xb' b') = R.S.A.X.src σ) (h2 : R.S.A.X.PObj.levelVal 1 ab = R.S.A.X.tgt σ), ∀ α ∈ R.S.A.X.PObj.redFiber a,
      tangentMapOnCLM (hS.isScSmoothOn_cut b) haS hab α = R.S.A.X.tangentMorCLE hσ h1 h2 (tangentMapOnCLM (hS'.isScSmoothOn_cut b') (𝔤'.mem_cutDom S') (VarGerm.cut_center b') α) := by
  have hpt := 𝔤'.continuousAt_pt.tendsto
  rw [𝔤'.pt_zero] at hpt
  have e1 : ∀ᶠ u in 𝓝 (0 : 𝔤'.V 0), 𝔤'.pt u ∈ O := hpt.eventually (hO.isOpen.mem_nhds ha)
  have e2 : ∀ᶠ u in 𝓝 (0 : 𝔤'.V 0), 𝔤'.pt u ∈ O' := hpt.eventually (hO'.isOpen.mem_nhds hO'.mem)
  have hmor : ∀ᶠ u in 𝓝 (0 : 𝔤'.V 0), ∃ ψ : R.S.A.Mor, R.S.A.X.src ψ = 𝔤'.cut S' b' (𝔤'.pt u) ∧ R.S.A.X.tgt ψ = 𝔤.cut S b (𝔤'.pt u) ∧ True := by
    filter_upwards [e1, e2, hdeg] with u h1 h2 h3
    obtain ⟨T₁⟩ := ChartTriv.nonempty R (𝔤'.pt u)
    have h4 := (buildingClass_bld T₁ T₁.mem).symm
    have h5 : (e b).1 ≤ (T₁.bld (𝔤'.pt u)).data.top := by rw [hO.top_eq _ h1 (h3.trans hda) _ h4]; exact Nat.lt_succ_iff.1 (e b).2
    have h6 : (e' b').1 ≤ (T₁.bld (𝔤'.pt u)).data.top := hb ▸ h5
    have h7 : R.g (𝔤'.cut S' b' (𝔤'.pt u)) = R.g (𝔤.cut S b (𝔤'.pt u)) := by
      rw [hO.floor _ h1 (h3.trans hda) _ h4 b h5, hO'.floor _ h2 h3 _ h4 b' h6]
      have key : ∀ (i j : ℕ) (hi : i ≤ (T₁.bld (𝔤'.pt u)).data.top) (hj : j ≤ (T₁.bld (𝔤'.pt u)).data.top), i = j → buildingClass δ ((T₁.bld (𝔤'.pt u)).floorBlock hi) = buildingClass δ ((T₁.bld (𝔤'.pt u)).floorBlock hj) := by
        rintro i j hi hj rfl; rfl
      exact key _ _ _ _ hb.symm
    obtain ⟨ψ, h8, h9⟩ := R.S.A.X.π_eq_π_iff.1 ((g_eq_iff R).1 h7)
    exact ⟨ψ, h8, h9, trivial⟩
  obtain ⟨σ, hσ, h1, h2, -, h3⟩ := R.S.A.X.exists_mor_tangentMap_eq (hS.isScSmoothOn_cut b) (hS'.isScSmoothOn_cut b') haS (𝔤'.mem_cutDom S') hab (VarGerm.cut_center b') 𝔤'.c.isChart 𝔤'.mem 𝔤'.isOpen 𝔤'.zero_mem 𝔤'.smooth_g 𝔤'.maps_g 𝔤'.g_zero (C := fun _ _ => True) hmor
  exact ⟨σ, hσ, h1, h2, fun α hα => ((hred α).1 hα).elim fun v hv => h3 α v hv⟩

end Compare

/-! ## 2. The solutions of the face near `x` -/

namespace PerturbationOver

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)}
  {xb : 𝒥 → R.S.A.X.PObj.Level 1} {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} {S : ScOperator 𝔤.c.φ.model.E 𝔤.V} {e : 𝒥 ≃ Fin ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top + 1)} {O : Set R.S.A.Obj} {bv bu : 𝒥}

include h hn hR in
/-- **What is known at the solutions of the face near `x`.** Let `d`, `d'` be decorations which fit to `M`. All solutions `a` of the face near `x` lie over solutions `join v₁ u₁ M₁` with floors without trivial cylinders, `u₁` has the index of `u`, and there are decorations of `v₁`, `u₁` which fit to `M₁`, with the same sign and the same orbits at the ends. -/
theorem eventually_exists_join (𝒜 : Ambient J Φ) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z) (hα : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hsp : SplitsAtFloors 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M))
    (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) {bp : orbits H → Q} {d : Deco bp v} {d' : Deco bp u} (hd : Fits M d d') {k : ℕ} (hk : HasInd R u k) :
    ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), R.S.A.X.PObj.degIndex a = 1 → 0 < pullΛ R Λ (R.F a) →
      ∃ (v₁ u₁ : Building H 3 (δ.δ 0).δ) (hv₁ : v₁.data.top = 0) (hu₁ : u₁.data.top = 0) (M₁ : PMatching v₁ u₁) (d₁ : Deco bp v₁) (d₁' : Deco bp u₁), (∀ z, ¬ v₁.data.IsTrivialCyl z) ∧ (∀ z, ¬ u₁.data.IsTrivialCyl z) ∧
        IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv₁ hu₁ M₁) ∧ R.g a = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv₁ hu₁ M₁) ∧ HasInd R u₁ k ∧ Fits M₁ d₁ d₁' ∧ (∀ par, faceSign M₁ d₁ d₁' par = faceSign M d d' par) ∧
          ((freeNeg M₁ d₁').map u₁.data.orbit = (freeNeg M d').map u.data.orbit ∧ d₁.N.map v₁.data.orbit = d.N.map v.data.orbit ∧ d₁'.P.map u₁.data.orbit = d'.P.map u.data.orbit ∧ (freePos M₁ d₁).map v₁.data.orbit = (freePos M d).map v.data.orbit) ∧
            d₁'.N.map u₁.data.orbit = d'.N.map u.data.orbit ∧ d₁.P.map v₁.data.orbit = d.P.map v.data.orbit := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  have hs : IsSection R.S.A.P R.F := hF.1.1.1
  have hfl := hsp.self.solution_iff.1 hα
  obtain ⟨-, -, hsm, -⟩ := h.exists_level hR hF hα hx
  obtain ⟨zu, hzu, hnear⟩ := exists_nearby_join hR hs 𝒜 hv hu M nv nu hfl.1 hx hsm hd
  have hus : IsSolutionFor 𝒰 Λ u := (hfl.2 1 le_rfl).iso (floorBlock_join_upp hv hu M nu)
  have hzs : zu ∈ R.S.A.X.PObj.smoothSet := (h.exists_level hR hF hus hzu).choose_spec.2.1
  have hzi : zu ∈ indexPart R.S.A R.F ((k : ℤ) - 1) := (mem_indexPart_iff (admitsBumpFunctions_rep R) hft hzs).2 (h.isIndexAt_of_hasInd hR hF hus hk hzu)
  have hU : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), R.g a ∈ 𝒰 := (R.isOpen_over h.isOpen).mem_nhds (show R.g _ ∈ 𝒰 from hx ▸ hα.1)
  filter_upwards [hnear _ ((isOpen_indexPart _).mem_nhds hzi), hU, hsp.eventually_splits hx] with a h1 h2 hsa hda hpos
  have hsol : ∀ γ : Building H 3 (δ.δ 0).δ, R.g a = buildingClass δ γ → IsSolutionFor 𝒰 Λ γ := fun γ hγ => ⟨hγ ▸ h2, by rw [← pullΛ_section hR hs Λ hγ]; exact hpos⟩
  obtain ⟨v₁, u₁, hv₁, hu₁, M₁, d₁, d₁', nv₁, nu₁, hγ, ⟨z, hz, hzu₁⟩, hd₁, h3, h4, h5⟩ := h1 hda fun γ hγ => ((hsa γ hγ ((degIndex_eq_top hγ).symm.trans hda)).self.solution_iff.1 (hsol γ hγ)).1
  have hs₁ := hsol _ hγ
  have hus₁ : IsSolutionFor 𝒰 Λ u₁ := (((hsa _ hγ rfl).self.solution_iff.1 hs₁).2 1 le_rfl).iso (floorBlock_join_upp hv₁ hu₁ M₁ nu₁)
  exact ⟨v₁, u₁, hv₁, hu₁, M₁, d₁, d₁', nv₁, nu₁, hs₁, hγ, ⟨z, hzu₁, isIndexAt_of_mem_indexPart hz (h.exists_level hR hF hus₁ hzu₁).choose_spec.2.1⟩, hd₁, h3, h4, h5⟩

set_option maxHeartbeats 4000000 in
include h in
/-- **The weighted oriented branches at all solutions of the face near `x`, through the same cut maps.** Let `x` lie over the solution `join v u M` with two floors, let `S` give the cut maps `cut_b` of a germ at `x` on the neighbourhood `O`, and let `b_v`, `b_u` be the parts over the lower and the upper floor. Let `d`, `d'` be decorations which fit to `M`, and let `o`, `o_u`, `o_v` be orientations over neighbourhoods of `x`, `x_u`, `x_v` which belong to the lists of the orbits at `N_u' N_v` and `P_u P_v'`, at the ends of `d'`, and at the ends of `d`; `o_u` and `o_v` are invariant under the morphisms.
Then for all solutions `a` near `x` with `d(a) = 1` the weighted oriented branches at `a` are the products of those at `cut_u(a)` and `cut_v(a)`, through the derivatives at `a` of these cut maps, with the sign `(-1)^k · faceSign`, `k = ind u`. The sign is the same at all `a`. -/
theorem eventually_isBranchProduct (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (𝒜 : Ambient J Φ) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z) (hα : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hsp : SplitsAtFloors 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M))
    (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hS : 𝔤.IsCut S) (hO : CutsOn 𝔤 S (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) e O) (hbv : (e bv).1 = 0) (hbu : (e bu).1 = 1)
    {d : Deco 𝔉.basePoint v} {d' : Deco 𝔉.basePoint u} (hd : Fits M d d') {V Vu Vv : Set R.S.A.Obj} (hV : IsOpen V) (hxV : R.S.A.X.PObj.levelVal 1 x ∈ V) (hxu : R.S.A.X.PObj.levelVal 1 (xb bu) ∈ Vu) (hxv : R.S.A.X.PObj.levelVal 1 (xb bv) ∈ Vv)
    {o ou ov : ∀ y (hy : y ∈ R.S.A.X.PObj.smoothSet), Orx R.F (isTameFredholm_rep hn hR).1.2 y hy} (ho : IsListOrientation R hn hR 𝔉 V ((freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit) (d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit) o)
    (hou : IsListOrientation R hn hR 𝔉 Vu (d'.N.map u.data.orbit) (d'.P.map u.data.orbit) ou) (hov : IsListOrientation R hn hR 𝔉 Vv (d.N.map v.data.orbit) (d.P.map v.data.orbit) ov)
    (hou' : IsOrientationOver (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) Vu ou) (hov' : IsOrientationOver (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) Vv ov) {k : ℕ} (hk : HasInd R u k) :
    ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), R.S.A.X.PObj.degIndex a = 1 → 0 < pullΛ R Λ (R.F a) → ∀ (y yu yv : R.S.A.X.PObj.Level 1) (_ : R.S.A.X.PObj.levelVal 1 y = a) (hyS : R.S.A.X.PObj.levelVal 1 y ∈ 𝔤.cutDom S) (hyu : 𝔤.cut S bu (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 yu)
      (hyv : 𝔤.cut S bv (R.S.A.X.PObj.levelVal 1 y) = R.S.A.X.PObj.levelVal 1 yv) (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) (hsu : R.S.A.X.PObj.levelVal 1 yu ∈ R.S.A.X.PObj.smoothSet) (hsv : R.S.A.X.PObj.levelVal 1 yv ∈ R.S.A.X.PObj.smoothSet),
      IsBranchProduct (isTameFredholm_rep hn hR).1.2 (pullΛ R Λ) (tangentMapOnCLM (hS.isScSmoothOn_cut bu) hyS hyu : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yu)
        (tangentMapOnCLM (hS.isScSmoothOn_cut bv) hyS hyv : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yv) (o _ hs) (ou _ hsu) (ov _ hsv) ((-1) ^ k * faceSign M d d' 𝔉.orbPar) := by
  have hF := (isTameFredholm_rep hn hR).1
  have hdx : R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) = 1 := degIndex_eq_top hx
  have hcut : ∀ {b : 𝒥} {N : Set R.S.A.Obj}, IsOpen N → R.S.A.X.PObj.levelVal 1 (xb b) ∈ N → ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), 𝔤.cut S b a ∈ N := fun {b N} hN hb =>
    ((hS.isScSmoothOn_cut b).continuousOn.continuousAt ((𝔤.isOpen_cutDom S).mem_nhds (𝔤.mem_cutDom S))).eventually (by rw [VarGerm.cut_center]; exact hN.mem_nhds hb)
  filter_upwards [h.eventually_exists_join hn hR 𝒜 nv nu hα hsp hx hd hk, hsp.eventually_splits hx, hO.isOpen.mem_nhds hO.mem, hV.mem_nhds hxV, hcut hou'.isOpen hxu, hcut hov'.isOpen hxv] with a h1 hsa haO haV hau hav hda hpos y yu yv hy hyS hyu hyv hs hsu hsv
  subst hy
  obtain ⟨v₁, u₁, hv₁, hu₁, M₁, d₁, d₁', nv₁, nu₁, hα₁, hγ, hk₁, hd₁, hsgn, ⟨l1, l2, l3, l4⟩, l5, l6⟩ := h1 hda hpos
  obtain ⟨𝒥', h𝒥', T', xb', Tb', 𝔤', e', S', hS', O', bv', bu', -, -, hO', -, hred, hdeg, hbv', hbu', -, h2⟩ := h.exists_isBranchProduct_lists hn hR 𝔉 𝒜 hv₁ hu₁ M₁ nv₁ nu₁ hα₁ (hsa _ hγ rfl) hγ
  obtain ⟨σu, hσu, iu, ju, ku⟩ := hO.exists_mor_tangentMap_cut hO' hS hS' haO (hda.trans hdx.symm) hred hdeg (hbu.trans hbu'.symm) hyS hyu
  obtain ⟨σv, hσv, iv, jv, kv⟩ := hO.exists_mor_tangentMap_cut hO' hS hS' haO (hda.trans hdx.symm) hred hdeg (hbv.trans hbv'.symm) hyS hyv
  have mu : R.S.A.X.PObj.levelVal 1 (xb' bu') ∈ Vu := by
    rw [iu, ← R.S.A.X.tgt_inv]
    refine R.S.A.X.isSaturated_iff.1 hou'.saturated _ ?_
    rw [R.S.A.X.src_inv, ← ju, ← hyu]; exact hau
  have mv : R.S.A.X.PObj.levelVal 1 (xb' bv') ∈ Vv := by
    rw [iv, ← R.S.A.X.tgt_inv]
    refine R.S.A.X.isSaturated_iff.1 hov'.saturated _ ?_
    rw [R.S.A.X.src_inv, ← jv, ← hyv]; exact hav
  have hfl := (hsa _ hγ rfl).self.solution_iff.1 hα₁
  have hxb : ∀ b, R.g (R.S.A.X.PObj.levelVal 1 (xb' b)) = buildingClass δ ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv₁ hu₁ M₁).floorBlock (Nat.lt_succ_iff.1 (e' b).2)) := fun b =>
    (congrArg R.g (VarGerm.cut_center b).symm).trans (hO'.floor _ hO'.mem rfl _ hγ b (Nat.lt_succ_iff.1 (e' b).2))
  have hsb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) ∈ R.S.A.X.PObj.smoothSet := fun b => (h.exists_level hR hF (hfl.2 _ _) (hxb b)).choose_spec.2.1
  have hlin : ∀ b, Nonempty (LocalLinData R.S.A (pullΛ R Λ) (xb' b)) := fun b => h.nonempty_localLinData (hxb b ▸ (hfl.2 _ _).1)
  have h3 := h2 d₁ d₁' hd₁ haV mu mv (by rw [l1, l2, l3, l4]; exact ho) (by rw [l5, l3]; exact hou) (by rw [l2, l6]; exact hov) hs (hsb bu') (hsb bv') hk₁
  have h4 := h3.of_mor hF (hasScPlusSectionsThrough_rep R) isWFunctor_pullΛ hσu hσv iu ju iv jv (hx₀ := hsu) (hx₁ := hsv) (hlin bu') (hlin bv') ku kv
  rw [hsgn] at h4
  have e1 := orMor_eq_of_isOrientationOver hou' σu iu.symm ju.symm mu (hsb bu') hsu
  have e2 := orMor_eq_of_isOrientationOver hov' σv iv.symm jv.symm mv (hsb bv') hsv
  exact (congrArg₂ (fun p q => IsBranchProduct hF.2 (pullΛ R Λ) (tangentMapOnCLM (hS.isScSmoothOn_cut bu) hyS hyu : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yu)
    (tangentMapOnCLM (hS.isScSmoothOn_cut bv) hyS hyv : R.S.A.X.PObj.tangentFiber y →ₗ[ℝ] R.S.A.X.PObj.tangentFiber yv) (o _ hs) p q ((-1) ^ k * faceSign M d d' 𝔉.orbPar)) e1 e2).mp h4

end PerturbationOver

end SFT
