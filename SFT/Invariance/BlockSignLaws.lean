import SFT.Invariance.BlockGluing
import SFT.Invariance.DecoOrientationLaws

/-!
# The laws of the signs at the blocks

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 15; HWZ, *Polyfold and Fredholm Theory* (2021), Definition 9.3.8.

The sign `blockSignOf hΦ o` compares the orientation of the kernel of an operator with the orientation of `T_{q₀} Q`, by the derivative of the value of the marked sphere. For orientations `o` with the laws `IsLawful` it has the laws which the counts of the blocks need.

* `IsOppositeAt.frameDeg_eq`, `IsOppositeAt.bdDeg_eq`: the opposite orientation of the kernel has the opposite sign, if the map is injective on the kernel, or on its part in the reduced tangent space;
* `frameDeg_push`, `bdDeg_push`: the signs of an invariant map are carried by the morphisms;
* `MarkedPerturbation.rigid_all`, `MarkedPerturbation.operator_at_block`: at a regular value the derivative of the value is injective on the kernel, at every object over a rigid block;
* **`IsLawful.branchSigns`**: signs formed from orientations with the laws `IsLawful` satisfy the laws `BranchSigns`;
* `MarkedPerturbation.blockSignOf_unit`, `blockSignOf_ne`, `blockSignOf_mor`;
* **`MarkedPerturbation.blockBranchSigns`**: the signs `blockSignOf hΦ o` as `BranchSigns` at the rigid blocks and at the boundary points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

/-! ## 1. The opposite orientation -/

section Opposite

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {m : ℕ} {y : X} {T : P.TangentSpace → EuclideanSpace ℝ (Fin m)}

/-- Two orientations of one tangent space `L` which do not have a certain frame in common give opposite signs, if `T` is injective on `L`. -/
theorem degSign_opposite (hm : 0 < m) {L : Set P.TangentSpace} {O O' : Set (Fin m → P.TangentSpace)} (hO : P.IsOrientedAt y ⟨m, L, O⟩) (hO' : P.IsOrientedAt y ⟨m, L, O'⟩) {φ : MChart X} (hφ : P.IsChart φ) (hyφ : y ∈ φ.source)
    {Λ : φ.model.E 0 →L[ℝ] EuclideanSpace ℝ (Fin m)} (hΛ : ∀ α, P.levelVal 1 (P.tangentProj α) = y → Λ (chartVec hφ α) = T α) (hT : InjOn T L) {v : Fin m → P.TangentSpace} (hv : v ∈ O) (hv' : v ∉ O') :
    degSign T O' = -degSign T O := by
  classical
  have hvL : ∀ k, v k ∈ L := fun k => hO.mem_carrier hv k
  have h0 : (stdVol m fun k => T (v k)) ≠ 0 := by
    obtain ⟨N₀, hN₀, hfin, hrank, or₀, hOeq⟩ := hO.isChartOrientation hφ hyφ
    have hmem : ∀ α ∈ L, chartVec hφ α ∈ N₀ := fun α hα => by rw [← SetLike.mem_coe, hN₀]; exact ⟨α, hα, rfl⟩
    have hker : LinearMap.ker ((Λ : φ.model.E 0 →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).comp N₀.subtype) = ⊥ := by
      refine LinearMap.ker_eq_bot.2 fun a b hab => ?_
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      have ha' := ha
      have hb' := hb
      rw [← SetLike.mem_coe, hN₀] at ha' hb'
      obtain ⟨α, hα, rfl⟩ := ha'
      obtain ⟨β, hβ, rfl⟩ := hb'
      have h1 : Λ (chartVec hφ α) = Λ (chartVec hφ β) := hab
      rw [hΛ α (hO.1 α hα), hΛ β (hO.1 β hβ)] at h1
      rw [Subtype.mk.injEq, hT hα hβ h1]
    have hli := hO.linearIndependent_chartVec hφ hyφ hv
    have hli' : LinearIndependent ℝ fun k => (⟨chartVec hφ (v k), hmem _ (hvL k)⟩ : N₀) := LinearIndependent.of_comp N₀.subtype hli
    have h2 := hli'.map' _ hker
    have h3 : LinearIndependent ℝ fun k => T (v k) := by
      have h5 : (fun k => T (v k)) = ((Λ : φ.model.E 0 →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).comp N₀.subtype) ∘ fun k => (⟨chartVec hφ (v k), hmem _ (hvL k)⟩ : N₀) := funext fun k => (hΛ _ (hO.1 _ (hvL k))).symm
      rw [h5]
      exact h2
    rw [stdVol_apply]
    have h4 : Submodule.span ℝ (range fun k => T (v k)) = ⊤ := h3.span_eq_top_of_card_eq_finrank' (by simp)
    exact ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis.is_basis_iff_det.1 ⟨h3, h4⟩).ne_zero
  have h1 := degSign_eq hm hO hφ hyφ (fun α hα => hΛ α (hO.1 α hα)) hT hvL h0 (Classical.propDecidable _)
  have h2 := degSign_eq hm hO' hφ hyφ (fun α hα => hΛ α (hO'.1 α hα)) hT hvL h0 (Classical.propDecidable _)
  rw [if_pos hv, one_mul] at h1
  rw [if_neg hv', neg_one_mul, ← h1] at h2
  exact_mod_cast h2

variable (hT : ∀ {φ : MChart X} (hφ : P.IsChart φ), y ∈ φ.source → ∃ Λ : φ.model.E 0 →L[ℝ] EuclideanSpace ℝ (Fin m), ∀ α, P.levelVal 1 (P.tangentProj α) = y → Λ (chartVec hφ α) = T α)

include hT in
/-- **The opposite orientation has the opposite sign**, for a map which is linear in the charts and injective on the tangent space. -/
theorem _root_.Polyfold.MPolyfold.IsOppositeAt.frameDeg_eq (hm : 0 < m) {g g' : OrTangent P} (h : IsOppositeAt y g g') (hd : g.dim = m) (hi : InjOn T g.carrier) : frameDeg T g' = -frameDeg T g := by
  obtain ⟨d, L, φ, hφ, N, s₀, hL, hy, hN, hfin, hrank, rfl, rfl⟩ := h
  obtain rfl : d = m := hd
  have hO : ∀ s', P.IsOrientedAt y ⟨d, L, chartFrames hφ L N s'⟩ := fun s' => ⟨hL, φ, hφ, hy, N, hN, hfin, hrank, s', rfl⟩
  obtain ⟨v, hv⟩ := (hO s₀).exists_mem_frames hm
  obtain ⟨Λ, hΛ⟩ := hT hφ hy
  rw [frameDeg_mk, frameDeg_mk]
  refine degSign_opposite hm (hO s₀) (hO (-s₀)) hφ hy hΛ hi hv fun h1 => ?_
  obtain ⟨hvL, b, hb, -⟩ := id hv
  exact (mem_chartFrames_neg_iff hφ s₀ hvL b hb).1 h1 hv

include hT in
/-- **The opposite orientation has the opposite boundary sign**, for a map which is linear in the charts and injective on the part of the tangent space in the reduced tangent space. -/
theorem _root_.Polyfold.MPolyfold.IsOppositeAt.bdDeg_eq (hm : 0 < m) {g g' : OrTangent P} (h : IsOppositeAt y g g') (hd : g.dim = m + 1) (hadm : P.IsBoundaryAdmissible y g) (hi : InjOn T (P.boundaryCarrier g.carrier)) : bdDeg T g' = -bdDeg T g := by
  obtain ⟨d, L, φ, hφ, N, s₀, hL, hy, hN, hfin, hrank, rfl, rfl⟩ := h
  obtain rfl : d = m + 1 := hd
  have hO : ∀ s', P.IsOrientedAt y ⟨m + 1, L, chartFrames hφ L N s'⟩ := fun s' => ⟨hL, φ, hφ, hy, N, hN, hfin, hrank, s', rfl⟩
  have hadm' : ∀ s', P.IsBoundaryAdmissible y ⟨m + 1, L, chartFrames hφ L N s'⟩ := fun _ => hadm
  obtain ⟨e, he, heo⟩ := hadm.exists_outward (hO s₀)
  have h1 : ∀ s', P.boundaryOp ⟨m + 1, L, chartFrames hφ L N s'⟩ = ⟨m, P.boundaryCarrier L, boundaryFrames (chartFrames hφ L N s') (P.boundaryCarrier L) e⟩ := fun s' => boundaryOp_eq (hO s') (hadm' s') he heo
  have hO' : ∀ s', P.IsOrientedAt y ⟨m, P.boundaryCarrier L, boundaryFrames (chartFrames hφ L N s') (P.boundaryCarrier L) e⟩ := fun s' => h1 s' ▸ isOrientedAt_boundaryOp (hO s') (hadm' s')
  obtain ⟨v, hv⟩ := (hO' s₀).exists_mem_frames hm
  obtain ⟨Λ, hΛ⟩ := hT hφ hy
  rw [bdDeg_eq_degSign (h1 s₀), bdDeg_eq_degSign (h1 (-s₀))]
  refine degSign_opposite hm (hO' s₀) (hO' (-s₀)) hφ hy hΛ hi hv fun h2 => ?_
  obtain ⟨hvL, b, hb, -⟩ := id hv.2
  exact (mem_chartFrames_neg_iff hφ s₀ hvL b hb).1 h2.2 hv.2

lemma frameDeg_eq_one_or (T : P.TangentSpace → EuclideanSpace ℝ (Fin m)) (g : OrTangent P) : frameDeg T g = 1 ∨ frameDeg T g = -1 := by
  unfold frameDeg
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl]

lemma bdDeg_eq_one_or (T : P.TangentSpace → EuclideanSpace ℝ (Fin m)) (g : OrTangent P) : bdDeg T g = 1 ∨ bdDeg T g = -1 := by
  unfold bdDeg
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl]

/-- The sign of a map which is invariant under `t`. -/
theorem degSign_image {t : P.TangentSpace → P.TangentSpace} {O : Set (Fin m → P.TangentSpace)} (h : ∀ v ∈ O, ∀ k, T (t (v k)) = T (v k)) : degSign T ((fun v => t ∘ v) '' O) = degSign T O := by
  classical
  unfold degSign
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨_, ⟨v, hv, rfl⟩, h1⟩
    refine ⟨v, hv, ?_⟩
    rwa [show (fun k => T ((t ∘ v) k)) = fun k => T (v k) from funext (h v hv)] at h1
  · rintro ⟨v, hv, h1⟩
    refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
    rwa [show (fun k => T ((t ∘ v) k)) = fun k => T (v k) from funext (h v hv)]

theorem frameDeg_push {t : P.TangentSpace → P.TangentSpace} (h : ∀ α, T (t α) = T α) {g : OrTangent P} (hd : g.dim = m) : frameDeg T (g.push t) = frameDeg T g := by
  obtain ⟨d, L, O⟩ := g
  obtain rfl : d = m := hd
  exact (frameDeg_mk T _ _).trans ((degSign_image fun v _ k => h _).trans (frameDeg_mk T _ _).symm)

end Opposite

/-- **The boundary sign of an invariant map is carried by the morphisms.** -/
theorem bdDeg_push {A : SEP} {m : ℕ} {T : A.X.PObj.TangentSpace → EuclideanSpace ℝ (Fin m)} {φ : A.Mor} (hφ : φ ∈ A.X.PMor.levelSet 1) (h : ∀ α, T (A.X.tangentMor φ α) = T α) {g : A.X.PObj.OrTangent} (hg : A.X.PObj.IsOrientedAt (A.X.src φ) g) (hd : g.dim = m + 1) :
    bdDeg T (g.push (A.X.tangentMor φ)) = bdDeg T g := by
  obtain ⟨d, L, O⟩ := g
  obtain rfl : d = m + 1 := hd
  have h2 : ∀ α ∈ L, A.X.tangentMor φ α = tangentMapOn (A.X.isScDiffeoOn_hat φ).isScSmoothOn α := fun α hα => A.X.tangentMor_eq_tangentMapOn_hat hφ (hg.1 α hα)
  have h1 : (⟨m + 1, L, O⟩ : A.X.PObj.OrTangent).push (A.X.tangentMor φ) = (⟨m + 1, L, O⟩ : A.X.PObj.OrTangent).map (tangentMapOn (A.X.isScDiffeoOn_hat φ).isScSmoothOn) :=
    orTangent_mk_ext (image_congr h2) (image_congr fun v hv => funext fun i => h2 _ (hg.mem_carrier hv i))
  have h3 := boundaryOp_map_tangentMapOn (A.X.isScDiffeoOn_hat φ) (EpStrongBundle.mem_srcSet rfl) hg
  rw [h1]
  rw [boundaryOp_succ] at h3
  rw [bdDeg_eq_degSign h3, bdDeg_eq_degSign (boundaryOp_succ L O)]
  exact degSign_image fun v hv k => by rw [← h2 _ (hv.1 k).1, h]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} {par : orbits H → ZMod 2} {bp : orbits H → Q} {q₀ : Q} {m : ℕ}

theorem IsBlockPoint.iso {α β : Building H 3 (δ.δ 0).δ} (h : IsBlockPoint R 𝒰 Λ q₀ α) (f : Building.Iso α β) : IsBlockPoint R 𝒰 Λ q₀ β := h.imp (fun h => h.iso f) fun h => h.iso f

/-! ## 2. Signs from orientations with the three laws -/

/-- **Signs `s` which are formed from orientations `o` with the laws `IsLawful` satisfy the laws `BranchSigns`**, at the buildings with a property `P`, if they are `±1`, if a morphism which carries the orientations carries the signs, and if the other orientation has the opposite sign. -/
def IsLawful.branchSigns {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough} {o : DecoOrientation hF bp} (ho : IsLawful hsec par o) {P : Building H 3 (δ.δ 0).δ → Prop} (hP : ∀ {α β : Building H 3 (δ.δ 0).δ}, P α → Building.Iso α β → P β)
    (hsm : ∀ {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)}, P (T.bld (R.S.A.X.PObj.levelVal 1 x)) → R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (s : SignFn R bp)
    (unit : ∀ {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)}, P (T.bld (R.S.A.X.PObj.levelVal 1 x)) → ∀ d, ∀ L ∈ branchOps R Λ x, s x T d L = 1 ∨ s x T d L = -1)
    (mor : ∀ {x x' : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x')}, P (T.bld (R.S.A.X.PObj.levelVal 1 x)) → ∀ (φ : R.S.A.Mor) (h1 : R.S.A.X.src φ = R.S.A.X.PObj.levelVal 1 x) (h2 : R.S.A.X.tgt φ = R.S.A.X.PObj.levelVal 1 x')
      (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hys' : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet) (d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))) (d' : Deco bp (T'.bld (R.S.A.X.PObj.levelVal 1 x'))),
        R.S.A.E.orMor hF hsec φ h1 h2 hys hys' (o x T d hys) = o x' T' d' hys' → ∀ L ∈ branchOps R Λ x, s x' T' d' (conjOp φ (mem_levelSet_one_of_src h1.symm) h1.symm h2.symm L) = s x T d L)
    (ne : ∀ {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)}, P (T.bld (R.S.A.X.PObj.levelVal 1 x)) → ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (d d' : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))),
      o x T d' hys ≠ o x T d hys → ∀ L ∈ branchOps R Λ x, s x T d' L = -s x T d L)
    (eq : ∀ {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (d d' : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))), o x T d' hys = o x T d hys → ∀ L, s x T d' L = s x T d L) :
    BranchSigns R Λ par bp P where
  sgn := s
  unit _ _ d hT := unit hT d
  natural {x x'} T T' f d d' hd hT := by
    have hys := hsm hT
    have hys' := hsm (hP hT f)
    obtain ⟨φ, h1, h2, h3⟩ := ChartTriv.exists_morIso_eq (T := T) (T' := T') T.mem T'.mem f
    exact ⟨φ, h1.symm, h2.symm, mor hT φ h1 h2 hys hys' d d' (ho.act T T' φ h1 h2 d d' hys hys' (h3 ▸ hd))⟩
  renumber x T d d' hT hr L hL := by
    have hys := hsm hT
    have h1 := ho.renumber T d d' hys hr
    have h2 : Weyl.koszul (fun z => Building.ptPar par (T.bld (R.S.A.X.PObj.levelVal 1 x)) z = 1) (d.P ++ d.N) (d'.P ++ d'.N) = Weyl.χ (Weyl.koszulExp (Building.ptPar par (T.bld (R.S.A.X.PObj.levelVal 1 x))) d.ends d'.ends) := by
      classical
      rw [Weyl.koszul_eq]
      refine congrArg Weyl.χ (koszulExp_congr fun z _ => ?_)
      by_cases h3 : Building.ptPar par (T.bld (R.S.A.X.PObj.levelVal 1 x)) z = 1
      · rw [if_pos h3, h3]
      · rw [if_neg h3]
        exact ((by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) _ h3).symm
    rw [h2]
    by_cases h3 : Weyl.koszulExp (Building.ptPar par (T.bld (R.S.A.X.PObj.levelVal 1 x))) d.ends d'.ends = 0
    · rw [h3, Weyl.χ_zero, one_mul]
      exact eq hys d d' (h1.2 h3) L
    · rw [(by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ h3, Weyl.χ_one, neg_one_mul]
      exact ne hT hys d d' (mt h1.1 h3) L hL
  rotate x T d d' z P hT hN hP hz hzP h0 hzr L hL := by
    classical
    have hys := hsm hT
    have h1 := ho.rotate T d d' hys z P hN hP hz hzP h0 hzr
    by_cases h3 : IsBad H P.1
    · rw [if_pos h3, neg_one_mul]
      exact ne hT hys d d' (fun e => h1.1 e h3) L hL
    · rw [if_neg h3, one_mul]
      exact eq hys d d' (h1.2 h3) L

/-! ## 3. The operators at a rigid block -/

namespace MarkedPerturbation

variable (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ)

include h in
/-- **At a regular value the condition at a rigid block holds at every object over it.** -/
theorem rigid_all (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hq : IsRegularValue R 𝒰 Λ q₀) {β : Building H 3 (δ.δ 0).δ} (hβ : IsRigidBlock R 𝒰 Λ q₀ β) {y : R.S.A.X.PObj.Level 1} (hy : R.g (R.S.A.X.PObj.levelVal 1 y) = buildingClass δ β) {L : Op R y} (hL : L ∈ branchOps R Λ y) :
    ValueInjOn R (kerCarrier L) := by
  classical
  obtain ⟨x, hx, hreg⟩ := hq.rigid β hβ
  obtain ⟨φ, h3, h4⟩ := (GroupoidStr.π_eq_π_iff _).1 ((g_eq_iff R).1 (hx.trans hy.symm))
  have h5 := h.nonempty_localLinData (x := x) (hx ▸ hβ.1.1)
  have h1 := linearization_functor_of_rep hF (fun q => by rw [pullΛ, pullΛ, EpStrongBundle.π_μ]) φ h5 h3.symm h4.symm
  rw [branchOps, h1] at hL
  obtain ⟨L', hL', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hL)
  rw [kerCarrier_conjOp]
  exact (hreg L' hL').image φ

variable (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hreg : IsRegularValue R 𝒰 Λ q₀)
  {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) {ℓ : E ≃L[ℝ] EuclideanSpace ℝ (Fin m)} (hΦq : ∀ᶠ q in 𝓝 q₀, Φ q = ℓ (extChartAt 𝓘(ℝ, E) q₀ q))
  {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

include h hn hR in
/-- The dimension and the carrier of the oriented kernel of an operator of a branch. -/
theorem linOr_branch {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {k : ℕ} (hi : HasInd R α (k + 1)) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet)
    (o : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 x) hys) {L : Op R x} (hL : L ∈ branchOps R Λ x) : (linOr hF.2 hys o L).dim = k ∧ (linOr hF.2 hys o L).carrier = kerCarrier L := by
  let p := orPt R.S.A.B _ hys
  obtain ⟨S, hS, hr, hs, hk⟩ := h.reads_branch hn hR hα hi hx p hL
  have hfin := p.finiteDimensional_of_mem_linSet hF.2 hS rfl
  refine ⟨congrArg (fun g => g.dim) (linOr_eq_mk hF.2 hys o hS hr hs (finrank_map_ker hF.2 hS hk.symm)), linOr_carrier hF.2 hys o hS hr ?_⟩
  obtain ⟨h1, h2⟩ := h.generalPos _ (hx ▸ hα.1) (by rw [pullΛ_section hR hF.1.1.1 Λ hx]; exact hα.2)
  rw [show R.S.A.X.PObj.levelMk 1 (R.S.A.X.PObj.levelVal 1 x) h1 = x from R.S.A.X.PObj.levelVal_injective 1 (R.S.A.X.PObj.levelVal_levelMk 1 _ h1)] at h2
  obtain ⟨c⟩ := R.S.A.X.PObj.nonempty_presentedChart (R.S.A.X.PObj.levelVal 1 x)
  exact fun w => let ⟨b, hb⟩ := h2 L hL c.φ c.isChart c.mem_source c.n c.W c.T c.hT w; ⟨b.1, hb⟩

include h hn hR hreg hΦq in
/-- **The operators at a rigid block over a regular value**: the derivative of `Φ(value)` is injective on the kernel. -/
theorem operator_at_block (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {β : Building H 3 (δ.δ 0).δ} (hβ : IsRigidBlock R 𝒰 Λ q₀ β) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ β) {L : Op R x} (hL : L ∈ branchOps R Λ x) :
    InjOn (dMark R hΦ) (kerCarrier L) := by
  have hm := value_dim H ℓ
  have hys := h.mem_smoothSet hR hF hβ.1 hx
  obtain ⟨K, hKU, hKd⟩ := h.exists_sheets hn hR (k := m) hβ.1 ((show (2 * n : ℤ) = m + 1 by exact_mod_cast hm.symm) ▸ hβ.2.1) hx
  obtain ⟨j, hj, hjL⟩ := exists_sheet_of_mem_support hF K K.mem_U hys hL
  have hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun q => ℓ.symm (Φ q) := ℓ.symm.contDiff.contMDiff.comp hΦ
  have hsub : kerCarrier L ⊆ R.S.A.X.PObj.submanifoldTangent (K.M j) (R.S.A.X.PObj.levelVal 1 x) := hjL.ge
  have h4 := h.injOn_of_valueInjOn hR K hKU hj hx hβ.1 hβ.2.2 hF hΨ (mem_chart_source E q₀) (hΦq.mono fun q hq => by rw [hq, ℓ.symm_apply_apply]) hsub (h.rigid_all hF hreg hβ hx hL)
  intro α hα α' hα' he
  refine h4 hα hα' ?_
  rw [h.dMark_eq_of_eventually_comp hR K hKU hj hx hβ.1 hβ.2.2 hF hΦ hΨ (ℓ.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] E).hasFDerivAt (Eventually.of_forall fun _ => rfl) (hsub hα), h.dMark_eq_of_eventually_comp hR K hKU hj hx hβ.1 hβ.2.2 hF hΦ hΨ (ℓ.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] E).hasFDerivAt (Eventually.of_forall fun _ => rfl) (hsub hα'), he]

/-! ## 4. The laws -/

variable {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)}

include h hR in
/-- An object over a block is smooth. -/
theorem smooth_of_blockPoint (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hT : IsBlockPoint R 𝒰 Λ q₀ (T.bld (R.S.A.X.PObj.levelVal 1 x))) : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet :=
  hT.elim (fun h1 => h.mem_smoothSet hR hF h1.1 (class_bld T)) fun h1 => h.mem_smoothSet hR hF h1.1 (class_bld T)

/-- The two cases of the sign. -/
theorem blockSignOf_eq (o : DecoOrientation hF bp) {d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))} (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (L : Op R x) :
    ((linOr hF.2 hys (o x T d hys) L).dim = m → blockSignOf hΦ o x T d L = frameDeg (dMark R hΦ) (linOr hF.2 hys (o x T d hys) L)) ∧ ((linOr hF.2 hys (o x T d hys) L).dim ≠ m → blockSignOf hΦ o x T d L = valueSign hΦ hF.2 hys (o x T d hys) L) := by
  classical
  unfold blockSignOf
  rw [dif_pos hys]
  exact ⟨fun h1 => if_pos h1, fun h1 => if_neg h1⟩

include h hR in
/-- **The signs are `±1`.** -/
theorem blockSignOf_unit (o : DecoOrientation hF bp) (hT : IsBlockPoint R 𝒰 Λ q₀ (T.bld (R.S.A.X.PObj.levelVal 1 x))) (d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))) (L : Op R x) : blockSignOf hΦ o x T d L = 1 ∨ blockSignOf hΦ o x T d L = -1 := by
  have hys := h.smooth_of_blockPoint hR hF hT
  obtain ⟨h1, h2⟩ := blockSignOf_eq (T := T) (d := d) hΦ o hys L
  by_cases h3 : (linOr hF.2 hys (o x T d hys) L).dim = m
  · rw [h1 h3]; exact frameDeg_eq_one_or _ _
  · rw [h2 h3]; exact bdDeg_eq_one_or _ _

include h hn hR hreg hΦq in
/-- **The other orientation has the opposite sign**, at the rigid blocks and at the boundary points over a regular value. -/
theorem blockSignOf_ne (o : DecoOrientation hF bp) (hT : IsBlockPoint R 𝒰 Λ q₀ (T.bld (R.S.A.X.PObj.levelVal 1 x))) {d d' : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))} (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hne : o x T d' hys ≠ o x T d hys)
    {L : Op R x} (hL : L ∈ branchOps R Λ x) : blockSignOf hΦ o x T d' L = -blockSignOf hΦ o x T d L := by
  have hm := value_dim H ℓ
  have hm0 : 0 < m := by omega
  have hsec := hasScPlusSectionsThrough_rep R
  have hlin : ∀ {φ : MChart R.S.A.Obj} (hφ : R.S.A.X.PObj.IsChart φ), R.S.A.X.PObj.levelVal 1 x ∈ φ.source → ∃ Λ : φ.model.E 0 →L[ℝ] EuclideanSpace ℝ (Fin m), ∀ α, R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.tangentProj α) = R.S.A.X.PObj.levelVal 1 x → Λ (chartVec hφ α) = dMark R hΦ α :=
    fun hφ hy => exists_clm_imageVec_fiber (isScSmoothMap_markVal (R := R) hΦ) hφ hy
  obtain ⟨h1, h2⟩ := blockSignOf_eq (T := T) (d := d) hΦ o hys L
  obtain ⟨h1', h2'⟩ := blockSignOf_eq (T := T) (d := d') hΦ o hys L
  rcases hT with hT | hT
  · have hd := fun w => h.linOr_branch hn hR (hF := hF) hT.1 (k := m) ((show (2 * n : ℤ) = m + 1 by exact_mod_cast hm.symm) ▸ hT.2.1) (class_bld T) hys w hL
    rw [h1 (hd _).1, h1' (hd _).1]
    refine ((linOr_opposite hF.2 hys hne L).resolve_right fun e => hm0.ne' ?_).frameDeg_eq hlin hm0 (hd _).1 ?_
    · rw [← (hd (o x T d hys)).1, e.1]
    · rw [(hd _).2]
      exact h.operator_at_block hn hR hreg hΦ hΦq hF hT (class_bld T) hL
  · have hd := fun w => h.linOr_branch hn hR (hF := hF) hT.1 (k := m + 1) ((show (2 * n + 1 : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 by rw [hm]; push_cast; ring) ▸ hT.2.1) (class_bld T) hys w hL
    have hop := h.operator_at_face hn hR hΦ hΦq (hF := hF) hreg hT (class_bld T) hys (o x T d hys) hL (χ := fun _ => 0) (contMDiff_const.prodMk_space hΦ)
    rw [h2 (by rw [(hd _).1]; omega), h2' (by rw [(hd _).1]; omega)]
    have hO := (isOrientedAt_linOr hF.2 hys hsec (o x T d hys) L).resolve_right fun e => Nat.succ_ne_zero m ((hd (o x T d hys)).1.symm.trans (congrArg (fun g => g.dim) e))
    refine ((linOr_opposite hF.2 hys hne L).resolve_right fun e => Nat.succ_ne_zero m ((hd (o x T d hys)).1.symm.trans (congrArg (fun g => g.dim) e.1))).bdDeg_eq hlin hm0 (hd _).1 (isBoundaryAdmissible_of_degIndex ((degIndex_eq_top (class_bld T)).trans hT.2.2.1) hO hop.1) ?_
    rw [hop.2.1]
    exact hop.2.2.2

include h hn hR in
/-- **The signs are carried by the morphisms**, if the orientations are. -/
theorem blockSignOf_mor (hℓ : m + 1 = 2 * n) (o : DecoOrientation hF bp) (hT : IsBlockPoint R 𝒰 Λ q₀ (T.bld (R.S.A.X.PObj.levelVal 1 x))) {x' : R.S.A.X.PObj.Level 1} {T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x')} (φ : R.S.A.Mor) (hφ : φ ∈ R.S.A.X.PMor.levelSet 1)
    (hx : R.S.A.X.PObj.levelVal 1 x = R.S.A.X.src φ) (hy : R.S.A.X.PObj.levelVal 1 x' = R.S.A.X.tgt φ) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hys' : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet) {d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))}
    {d' : Deco bp (T'.bld (R.S.A.X.PObj.levelVal 1 x'))} (ho : R.S.A.E.orMor hF (hasScPlusSectionsThrough_rep R) φ hx.symm hy.symm hys hys' (o x T d hys) = o x' T' d' hys') {L : Op R x} (hL : L ∈ branchOps R Λ x) :
    blockSignOf hΦ o x' T' d' (conjOp φ hφ hx hy L) = blockSignOf hΦ o x T d L := by
  have hsec := hasScPlusSectionsThrough_rep R
  have hc := linOr_conjOp hF hsec φ hφ hx hy hys hys' (o x T d hys) L
  rw [ho] at hc
  obtain ⟨h1, h2⟩ := blockSignOf_eq (T := T) (d := d) hΦ o hys L
  obtain ⟨h1', h2'⟩ := blockSignOf_eq (T := T') (d := d') hΦ o hys' (conjOp φ hφ hx hy L)
  have hdim : (linOr hF.2 hys' (o x' T' d' hys') (conjOp φ hφ hx hy L)).dim = (linOr hF.2 hys (o x T d hys) L).dim := by rw [hc]; rfl
  by_cases h3 : (linOr hF.2 hys (o x T d hys) L).dim = m
  · rw [h1 h3, h1' (hdim.trans h3), hc]
    exact frameDeg_push (dMark_tangentMor hΦ φ) h3
  · have hd : (linOr hF.2 hys (o x T d hys) L).dim = m + 1 := by
      rcases hT with hT | hT
      · exact absurd (h.linOr_branch hn hR (hF := hF) hT.1 (k := m) ((show (2 * n : ℤ) = m + 1 by exact_mod_cast hℓ.symm) ▸ hT.2.1) (class_bld T) hys _ hL).1 h3
      · exact (h.linOr_branch hn hR (hF := hF) hT.1 (k := m + 1) ((show (2 * n + 1 : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 by rw [hℓ]; push_cast; ring) ▸ hT.2.1) (class_bld T) hys _ hL).1
    rw [h2 h3, h2' (hdim.trans_ne h3)]
    unfold valueSign
    rw [hc]
    refine bdDeg_push hφ (dMark_tangentMor hΦ φ) ?_ hd
    rw [← hx]
    exact (isOrientedAt_linOr hF.2 hys hsec (o x T d hys) L).resolve_right fun e => Nat.succ_ne_zero m (hd.symm.trans (congrArg (fun g => g.dim) e))

/-- **The signs at the rigid blocks and at the boundary points** over a regular value `q₀`, for orientations `o` with the laws `IsLawful`. -/
def blockBranchSigns {o : DecoOrientation hF bp} (ho : IsLawful (hasScPlusSectionsThrough_rep R) par o) : BranchSigns R Λ par bp (IsBlockPoint R 𝒰 Λ q₀) :=
  ho.branchSigns (fun h1 f => h1.iso f) (fun hT => h.smooth_of_blockPoint hR hF hT) (blockSignOf hΦ o) (fun hT d L _ => h.blockSignOf_unit hR hΦ o hT d L)
    (fun hT φ h1 h2 hys hys' _ _ e _ hL => h.blockSignOf_mor hn hR hΦ (value_dim H ℓ) o hT φ _ h1.symm h2.symm hys hys' e hL)
    (fun hT hys _ _ hne _ hL => h.blockSignOf_ne hn hR hreg hΦ hΦq o hT hys hne hL)
    (fun hys _ _ e _ => by
      unfold blockSignOf
      rw [dif_pos hys, dif_pos hys, e])

end MarkedPerturbation

end SFT
