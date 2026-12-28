import SFT.Invariance.UnionCentreSign
import SFT.Invariance.UnionSetupSign
import SFT.Invariance.UnionKernel
import SFT.Invariance.HbarHamiltonianTheorem

/-!
# The sign rule of a union at all rigid blocks

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), Sections 1.8, 1.9 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14, 15.2 and 18.3.

* `HasUnionSign`: the conclusion for one building and one object. `UnionSetup.hasUnionSign`: it holds for each system of compatible charts.
* `isBlockUnionAt_limDeco`: the sign rule of a union with a common marked sphere, for the orientations `limDeco`, at every building with a marked sphere and one floor. Nodes are allowed.
* **`hasBlockUnions_repOr`**: the sign rule `HasBlockUnions` for the orientations `repOr hn hR 𝔉`, for every perturbation of the buildings with a marked sphere. There is no hypothesis on the signs.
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

section Rule

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {bp : orbits H → Q} {m : ℕ} {par : orbits H → ZMod 2}

/-- A building isomorphic to one without punctures has no punctures. -/
theorem Building.Iso.ends_empty {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) (d : Deco bp α) (hN : α.data.neg = ∅) (hP : α.data.pos = ∅) : β.data.neg = ∅ ∧ β.data.pos = ∅ := by
  have h1 : (d.map f).N = [] := (Deco.Along.map f d).N.trans (by rw [show d.N = [] from List.eq_nil_iff_forall_not_mem.2 fun z hz => notMem_empty z (hN.subset ((d.memN z).1 hz))]; rfl)
  have h2 : (d.map f).P = [] := (Deco.Along.map f d).P.trans (by rw [show d.P = [] from List.eq_nil_iff_forall_not_mem.2 fun z hz => notMem_empty z (hP.subset ((d.memP z).1 hz))]; rfl)
  exact ⟨eq_empty_of_forall_notMem fun z hz => List.not_mem_nil (h1 ▸ ((d.map f).memN z).2 hz), eq_empty_of_forall_notMem fun z hz => List.not_mem_nil (h2 ▸ ((d.map f).memP z).2 hz)⟩

/-- The decoration along a composition. -/
theorem Building.Deco.map_trans_eqv {α β γ : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) (g : Building.Iso β γ) (d : Deco bp α) : ((d.map f).map g).Eqv (d.map (f.trans g)) := by
  refine ⟨((Deco.Along.map (f.trans g) d).N).trans (((Deco.Along.map f d).trans (Deco.Along.map g _)).N).symm, ((Deco.Along.map (f.trans g) d).P).trans (((Deco.Along.map f d).trans (Deco.Along.map g _)).P).symm, fun x _ => ⟨1, one_pos, ?_⟩⟩
  obtain ⟨y, hy⟩ := (f.trans g).φ.φ.surjective x
  have h0 := Deco.map_ray (f.trans g) d y
  have h1 := Deco.map_ray g (d.map f) (f.φ.φ y)
  rw [Deco.map_ray f d y] at h1
  have h2 : (f.trans g).φ.D y (d.ray y) = g.φ.D (f.φ.φ y) (f.φ.D y (d.ray y)) := DFunLike.congr_fun (NodedSurface.Iso.D_trans f.φ g.φ y) (d.ray y)
  rw [one_smul, ← hy]
  exact h0.trans (h2.trans h1.symm)

set_option maxHeartbeats 1600000 in
-- the types of the operators in the charts are large
variable (par) in
/-- The conclusion of `IsBlockUnionAt` for one building, its parts and one object. -/
def HasUnionSign {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} (o : DecoOrientation hF bp) {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) {α : Building H 3 (δ.δ 0).δ} {W₁ W₂ : Set α.dom.S} (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (hc : α.data.IsPart (W₁ ∩ W₂) 0 0) (d₁ : Deco bp (Building.part h₁)) (d₂ : Deco bp (Building.part h₂)) (dc : Deco bp (Building.part hc)) (x : R.S.A.X.PObj.Level 1) : Prop :=
      ∃ (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : Fin 3 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (Y : Type) (G : Y → ScBanach) (𝔤 : PartGerm R.S.A R.F x xb G) (_ : IsCommonGerm h₁ h₂ hc T Tb 𝔤.toVarGerm)
        (f₁ : Building.Iso (Building.part h₁) ((Tb 0).bld (R.S.A.X.PObj.levelVal 1 (xb 0)))) (f₂ : Building.Iso (Building.part h₂) ((Tb 1).bld (R.S.A.X.PObj.levelVal 1 (xb 1)))) (fc : Building.Iso (Building.part hc) ((Tb 2).bld (R.S.A.X.PObj.levelVal 1 (xb 2)))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))),
          e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d₂.N.map (Building.part h₂).data.orbit ++ d₁.N.map (Building.part h₁).data.orbit ∧ e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d₂.P.map (Building.part h₂).data.orbit ++ d₁.P.map (Building.part h₁).data.orbit ∧
            ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet) (L : Op R x) (Lb : ∀ b, Op R (xb b)), 𝔤.toVarGerm.Related L Lb →
              (∃ S ∈ (𝔤.point hys).linSet R.F, Polyfold.SBLocalization.Reads (𝔤.point hys) L S) → (∀ b, ∃ S ∈ (𝔤.pointb hyb b).linSet R.F, Polyfold.SBLocalization.Reads (𝔤.pointb hyb b) (Lb b) S) → (∀ b, Surjective (Lb b)) → (∀ b, Module.finrank ℝ (LinearMap.ker (Lb b)) = m) → (∀ b, dMark R hΦ '' kerCarrier (Lb b) = univ) →
                blockSignOf hΦ o x T e L = faceSign (emptyMatching _ _) d₁ d₂ par * blockSignOf hΦ o (xb 0) (Tb 0) (d₁.map f₁) (Lb 0) * blockSignOf hΦ o (xb 1) (Tb 1) (d₂.map f₂) (Lb 1) * blockSignOf hΦ o (xb 2) (Tb 2) (dc.map fc) (Lb 2)

set_option maxHeartbeats 3200000 in
-- the types of the operators in the charts are large
/-- The sign rule for a given system of compatible charts. -/
theorem UnionSetup.hasUnionSign (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
    {𝔉 : SFT.Orientation.OrbitFrames (δ.δ 0) (2 + 0)} (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) (hm : 0 < m)
    {α : Building H 3 (δ.δ 0).δ} (h0 : α.data.top = 0) (hα : α.IsMarked) {W₁ W₂ : Set α.dom.S} (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (hc : α.data.IsPart (W₁ ∩ W₂) 0 0) (hcov : W₁ ∪ W₂ = univ) (hN : (Building.part hc).data.neg = ∅) (hP : (Building.part hc).data.pos = ∅)
    (d₁ : Deco bp (Building.part h₁)) (d₂ : Deco bp (Building.part h₂)) (dc : Deco bp (Building.part hc)) {x : R.S.A.X.PObj.Level 1} (F : UnionSetup R x (Fin 3)) (g : Building.Iso (bld F.hB) α) (hg : ∀ k, g.φ.φ '' range (F.e k) = commonParts W₁ W₂ k) {U : Set (F.X.Var 0)} (G : F.GermDom U) : HasUnionSign (czParity J) (limDeco ha hX hF hft hsec hn hb) hΦ h₁ h₂ hc d₁ d₂ dc x := by
  have := paracompactSpace_rn_prod R.S.A.X.PObj
  have := paracompactSpace_rn_pullback R.S.A.B
  have := paracompactSpace_rn_rn_prod R.S.A.X.PObj
  have := paracompactSpace_rn_rn_pullback R.S.A.B
  have hlaw := isLawful_limDeco (centreContinuous_all ha hX hF hft hsec hn hb)
  obtain ⟨c0, c1, C⟩ := F.isCommonGerm h₁ h₂ hc hcov g hg G
  obtain ⟨i⟩ := C.iso
  obtain ⟨i₁⟩ := C.iso₁
  obtain ⟨i₂⟩ := C.iso₂
  obtain ⟨ic⟩ := C.isoc
  let D : ∀ k, Deco bp ((F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (F.xb k))) := fun k => match k with
    | 0 => d₁.map i₁
    | 1 => d₂.map i₂
    | 2 => dc.map ic
  have he := ic.ends_empty dc hN hP
  obtain ⟨θ, e, eN, eP, key⟩ := UnionSetup.exists_sign_centre ha hX hF hft hsec hn hb hΦ (isBlockUnionSetup_limDeco ha hX hF hft hsec hn hb hm hΦ) G c1 c0 (hα.iso i le_rfl (δ.δ 0).pos (δ.δ 0).lt) he.1 he.2 D
  refine ⟨F.T, F.xb, F.Tb, _, _, UnionSetup.partGerm G ha hF.2.isScSmooth.1, C, i₁.trans (θ 0), i₂.trans (θ 1), ic.trans (θ 2), e, ?_, ?_, ?_⟩
  · exact eN.trans (congrArg₂ _ (Deco.Along.map i₂ d₂).orbits.1 (Deco.Along.map i₁ d₁).orbits.1)
  · exact eP.trans (congrArg₂ _ (Deco.Along.map i₂ d₂).orbits.2 (Deco.Along.map i₁ d₁).orbits.2)
  intro hys hyb L Lb hrel hL hLb hsur hdim hval
  have hne : (range (F.e 0) ∩ range (F.e 1)).Nonempty := c1.symm ▸ (F.Xb 2).nonempty_srf.elim fun y => ⟨_, mem_range_self y⟩
  have K := kernel_union (hF := hF) hn ha hΦ hm hα h0 hcov (𝔤 := UnionSetup.partGerm G ha hF.2.isScSmooth.1) C ⟨i⟩ hys hyb (UnionSetup.dg_surjective_union G ha hF.2.isScSmooth.1) (fun w hw hw' => UnionSetup.dg_eq_zero_of_restr hys hyb c0 hne hw hw') hrel hL hLb hsur hdim hval
  have main := key hys hyb L Lb hrel hL hLb K hsur hdim hval
  have sf := faceSign_empty_congr (par := czParity J) (d := d₁) (d' := d₂) (e := d₁.map i₁) (e' := d₂.map i₂) (Deco.Along.map i₁ d₁).orbits.2 (Deco.Along.map i₂ d₂).orbits.1
  have s0 := hlaw.blockSignOf_eqv hΦ (x := F.xb 0) (hyb 0) (T := F.Tb 0) (Deco.map_trans_eqv i₁ (θ 0) d₁) (Lb 0)
  have s1 := hlaw.blockSignOf_eqv hΦ (x := F.xb 1) (hyb 1) (T := F.Tb 1) (Deco.map_trans_eqv i₂ (θ 1) d₂) (Lb 1)
  have s2 := hlaw.blockSignOf_eqv hΦ (x := F.xb 2) (hyb 2) (T := F.Tb 2) (Deco.map_trans_eqv ic (θ 2) dc) (Lb 2)
  rw [s0, s1, s2, ← sf]
  exact main

set_option maxHeartbeats 3200000 in
-- the types of the operators in the charts are large
/-- **The sign rule of a union with a common marked sphere, at every object**, for the orientations `limDeco`, for buildings with a marked sphere and one floor. Nodes are allowed. -/
theorem isBlockUnionAt_limDeco (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hX : R.S.A.X.PObj.IsTame) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hft : R.S.A.B.IsScFredholmSectionTame R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough)
    {𝔉 : SFT.Orientation.OrbitFrames (δ.δ 0) (2 + 0)} (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) (hm : 0 < m)
    {Cls : Building H 3 (δ.δ 0).δ → Prop} (hCls : ∀ β, Cls β → β.IsMarked) : IsBlockUnionAt (czParity J) hΦ Cls (limDeco ha hX hF hft hsec hn hb) := by
  intro α h0 hα hcyl W₁ W₂ h₁ h₂ hc hcov hN hP d₁ d₂ dc x hx x₀ T₀ hT hf
  exact Exists.elim (exists_commonSetup hx T₀ hT hf.some h0 hcyl h₁ h₂ hc hcov) fun F K => Exists.elim K fun g K => Exists.elim (F.exists_germDom univ_mem) fun U G =>
    UnionSetup.hasUnionSign ha hX hF hft hsec hn hb hΦ hm h0 (hCls α hα) h₁ h₂ hc hcov hN hP d₁ d₂ dc F g K.1 G.1

/-- The buildings in the open set of a perturbation which are solutions lie under smooth objects. -/
theorem MarkedPerturbation.isUnderSmooth {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) : IsUnderSmooth R α := by
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
  have h1 := h.mem_smoothSet hR hF hα hx
  have h2 := R.S.A.X.PObj.levelVal_levelMk 1 x (mem_iInter.1 h1 1)
  obtain ⟨T⟩ := ChartTriv.nonempty R (R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.levelMk 1 x (mem_iInter.1 h1 1)))
  exact ⟨_, h2.symm ▸ h1, _, T, T.mem, buildingClass_eq.1 (hx.symm.trans ((congrArg R.g h2).symm.trans (class_bld T)))⟩

/-- **The sign rule of a union holds at the rigid blocks**, for the orientations `repOr hn hR 𝔉` and every perturbation of the buildings with a marked sphere. -/
theorem hasBlockUnions_repOr (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : SFT.Orientation.OrbitFrames (δ.δ 0) (2 + 0)) {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) :
    HasBlockUnions R 𝒰 Λ (repOr hn hR 𝔉) := by
  intro q₀ _ _ m Φ hΦ ℓ _
  have hm : 0 < m := by
    have h1 := ℓ.toLinearEquiv.finrank_eq
    rw [H.dim, finrank_euclideanSpace_fin] at h1
    omega
  intro α h0 hα
  exact (IsBlockUnionAt.isBlockUnion (isBlockUnionAt_limDeco hR (isTame_rep R) (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) hn 𝔉.isBased_basePoint hΦ hm fun β (hβ : IsRigidBlock R 𝒰 Λ q₀ β) => h.isMarked hβ.1) fun β (hβ : IsRigidBlock R 𝒰 Λ q₀ β) => h.isUnderSmooth hR (isTameFredholm_rep hn hR).1 hβ.1) h0 hα

end Rule

end SFT
