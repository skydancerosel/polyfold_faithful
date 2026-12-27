import SFT.Perturbation.EndBlindChart
import Polyfold.Chapter10.LocalRegularityGerm

/-!
# Local isomorphisms of the bundles of two charts are given by transitions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.1; HWZ, *Polyfold and Fredholm Theory*, Definitions 16.3.1, 16.3.3.

* `EpStrongBundle.exists_family_of_isLocalIso₂`: in a strong bundle over an ep-groupoid with the local regularity property, a local strong bundle isomorphism which preserves the classes is, near every point, the action of a
  continuous family of morphisms.
* **`exists_trans_of_isLocalIso₂`**: for the charts of a strong bundle construction, a local strong bundle isomorphism between the bundles of two charts which preserves the classes is, near every point `p₀`, the action of transitions
  close to one transition over `p₀`. For two trivializations `Φ`, `Φ'` of one representative of the bundle this applies to `Φ ∘ Φ'⁻¹`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff

namespace Polyfold

universe u v

namespace EpStrongBundle

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {Y : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle Y.PObj P}

/-- **A local strong bundle isomorphism `Φ` with `|Φ(w)| = |w|` is, near every point, the action of a continuous family of morphisms**, if the bundle has the local regularity property. -/
theorem exists_family_of_isLocalIso₂ {E : EpStrongBundle Y B} (hE : E.IsLRLocal) {f g : Obj → Obj} {Φ Ψ : W → W} {U U' : Set Obj} (h : B.IsLocalIso₂ B f g Φ Ψ U U')
    (hπ : ∀ w, P w ∈ U → E.toGroupoidStr.π (Φ w) = E.toGroupoidStr.π w) {x : Obj} (hx : x ∈ U) :
    ∃ (N : Set Obj) (α : Obj → Mor), IsOpen N ∧ x ∈ N ∧ N ⊆ U ∧ ContinuousOn α N ∧ ∀ z ∈ N, Y.src (α z) = z ∧ Y.tgt (α z) = f z ∧ ∀ w, P w = z → E.lrAct (α z) w = Φ w := by
  -- the base map preserves the classes
  have hπb : ∀ y ∈ U, Y.π (f y) = Y.π y := fun y hy => by
    have hw : P (fiberZero P y) ∈ U := by rw [isSection_fiberZero (P := P) y]; exact hy
    obtain ⟨ψ, hs, ht⟩ := exists_mor_base_of_π_eq (E := E) (h.covers hw) (hπ _ hw)
    rw [isSection_fiberZero (P := P) y] at hs ht
    exact (Y.π_eq_π_iff.2 ⟨ψ, hs, ht⟩).symm
  obtain ⟨ψ₀, hs₀, ht₀⟩ := Y.π_eq_π_iff.1 (hπb x hx)
  obtain ⟨T, -⟩ := EpFunctor.exists_transportChart (F := EpFunctor.id Y) (MPolyfold.isLocalScDiffeo_id) hs₀ ht₀
  have hfx : f x ∈ U' := h.base.mapsTo hx
  have hW' := h.base.isOpen_target.inter T.isScDiffeoOn_Q.isOpen_source
  have hT := isLocalIso₂_lrAct (E := E) T.isScSmoothOn_ψ T.src_ψ T.tgt_ψ T.isScDiffeoOn_Q
  have hC := (hT.restrict_image hW' inter_subset_right).comp (h.restrict_target hW' inter_subset_left)
  have hUo : IsOpen (U ∩ f ⁻¹' (U' ∩ T.W)) := hC.base.isOpen_source
  obtain ⟨R, hRU, hR⟩ := hE x _ hUo ⟨hx, hfx, T.mem_W⟩
  have hCR := hC.restrict_image R.isOpen_U hRU
  obtain ⟨himg, -⟩ := Y.lemma_7_4_20 R hCR.base (T.Q_self) fun y hy => by
    have hy' := hRU hy
    exact (T.π_Q hy'.2.2).trans (hπb y hy'.1)
  rw [himg] at hCR
  obtain ⟨k, hk⟩ := hR _ _ hCR.isLocalIsoOn fun w hw => by
    have hw' := hRU hw
    exact (π_lrAct (by rw [h.covers hw'.1]; exact (T.src_ψ _ hw'.2.2).symm)).trans (hπ w hw'.1)
  have hkey : ∀ z ∈ R.U, ∀ w, P w = z → E.lrAct (T.ψ (f z)) (Φ w) = E.lrAct (R.Γ k z) w := by
    rintro z hz w rfl
    have h1 := hk w hz
    rw [natLift_eq_lrAct] at h1
    rw [← h.covers (hRU hz).1]
    exact h1
  have hQz : ∀ z ∈ R.U, R.Φ k z = T.Q (f z) := fun z hz => by
    have hz' := hRU hz
    have h0 : P (fiberZero P z) = z := isSection_fiberZero (P := P) z
    have h1 := congrArg P (hkey z hz (fiberZero P z) h0)
    rw [P_lrAct (E := E) (by rw [h.covers (by rw [h0]; exact hz'.1), h0]; exact (T.src_ψ _ hz'.2.2).symm), T.tgt_ψ _ hz'.2.2, P_lrAct (E := E) (by rw [h0, R.src_Γ k _ hz]), R.tgt_Γ k _ hz] at h1
    exact h1.symm
  have hc : ∀ z ∈ R.U, Y.src (Y.inv (T.ψ (f z))) = Y.tgt (R.Γ k z) := fun z hz => by
    rw [Y.src_inv, T.tgt_ψ _ (hRU hz).2.2, R.tgt_Γ k _ hz, hQz z hz]
  have hfs : Y.PObj.IsScSmoothOn Y.PObj f R.U := h.base.isScSmoothOn.mono R.isOpen_U fun z hz => (hRU hz).1
  have hαs : Y.PObj.IsScSmoothOn Y.PMor (fun z => Y.comp (Y.inv (T.ψ (f z))) (R.Γ k z)) R.U :=
    Y.isScSmoothOn_comp_of (MPolyfold.IsScSmoothOn.comp Y.isScSmoothMap_inv (MPolyfold.IsScSmoothOn.comp T.isScSmoothOn_ψ hfs fun z hz => (hRU hz).2.2) (mapsTo_univ _ _)) (R.isScSmoothOn_Γ k) hc
  refine ⟨R.U, _, R.isOpen_U, R.mem_U, fun z hz => (hRU hz).1, hαs.continuousOn, fun z hz => ⟨?_, ?_, fun w hw => ?_⟩⟩
  · rw [Y.src_comp _ _ (hc z hz), R.src_Γ k _ hz]
  · rw [Y.tgt_comp _ _ (hc z hz), Y.tgt_inv, T.src_ψ _ (hRU hz).2.2]; rfl
  · have h1 : P w = Y.src (R.Γ k z) := by rw [hw, R.src_Γ k _ hz]
    have h2 : P (Φ w) = Y.src (T.ψ (f z)) := by
      rw [h.covers (by rw [hw]; exact (hRU hz).1), hw]; exact (T.src_ψ _ (hRU hz).2.2).symm
    rw [lrAct_comp h1 (hc z hz), ← hkey z hz w hw, lrAct_inv_lrAct h2]

end EpStrongBundle

end Polyfold

noncomputable section

namespace SFT

open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GCT.VectorBundle Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.SBLocalization
open GWMemoir GWMemoir.General Polyfold

section Family

variable {C : GCT.{1}} {μ : BanachFunctor C.toGroupoidalCategory} {S : C.PolyfoldConstruction} {κ : Type*} {Ψ : κ → S.Unif} {D : ∀ i, BundleChartOver μ (Ψ i).1}
  (hB : IsBundleTrans D) (hcov : IsCovering Ψ) (hZ : S.IsZhou) (hE : S.IsEffective) (hF : ∀ i q, (Ψ i).1 ∈ S.F ((Ψ i).1.obj q))

include hB hcov hZ hE hF in
/-- **A local strong bundle isomorphism between the bundles of two charts which preserves the classes is, near every point, the action of transitions**: there is a transition `a₀` over `p₀` such that for every neighbourhood `N` of `a₀` and all `q` near `p₀` it is over `q` the action of a transition `b ∈ N` with source `q`. -/
theorem exists_trans_of_isLocalIso₂ {i j : κ} {f : (Ψ i).1.O → (Ψ j).1.O} {g : (Ψ j).1.O → (Ψ i).1.O} {Φ : (D i).K → (D j).K} {Φ' : (D j).K → (D i).K} {U : Set (Ψ i).1.O} {U' : Set (Ψ j).1.O}
    (h : (D i).B.IsLocalIso₂ (D j).B f g Φ Φ' U U') (hπ : ∀ k, (D i).p k ∈ U → mapE D j (Φ k) = mapE D i k) {p₀ : (Ψ i).1.O} (hp : p₀ ∈ U) :
    ∃ a₀ : S.Tr (Ψ i) (Ψ j), a₀.src = p₀ ∧ a₀.tgt = f p₀ ∧ ∀ N ∈ 𝓝 a₀, ∀ᶠ q in 𝓝 p₀, q ∈ U ∧ ∃ b ∈ N, b.src = q ∧ b.tgt = f q ∧ ∀ (k : (D i).K) (hk : (D i).p k = b.src), Φ k = BundleChartOver.trans (D i) (D j) b k hk := by
  let c₀ := (exists_bundleCoveringFamily (bundlePre D hB hcov) (hasBundleUniformizersOnClasses hB hcov hF)).some
  let ui : (bundlePre D hB hcov).Unif := ⟨bundleUnif D hB hcov i, _, i, rfl, hF i p₀⟩
  let uj : (bundlePre D hB hcov).Unif := ⟨bundleUnif D hB hcov j, _, j, rfl, hF j (f p₀)⟩
  let F : Option (Option c₀.ι) → (bundlePre D hB hcov).Unif := fun o => match o with
    | none => ui
    | some none => uj
    | some (some k) => c₀.Ψ k
  let c : (bundlePre D hB hcov).BundleCoveringFamily := ⟨Option (Option c₀.ι), F, by
    have h := c₀.cover
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 ((show (⋃ i, _) = univ from h).symm ▸ mem_univ z)
    exact mem_iUnion.2 ⟨some (some k), hk⟩⟩
  have hLR := StrongPolyfoldBundleConstruction.isLRLocal_of_isEffective hZ hE c
  obtain ⟨g₁, Φ₁, h1⟩ := (isStrongBundleIsoOn_sigmaMk (fun i => (c.Ψ i).1.B) none p₀).exists_isLocalIso₂
  obtain ⟨g₂, Φ₂, h2⟩ := (isStrongBundleIsoOn_sigmaMk (fun i => (c.Ψ i).1.B) (some none) (f p₀)).exists_isLocalIso₂
  have hUo := h.base.isOpen_source
  have k1 : ∀ q, g₁ ⟨none, q⟩ = q := fun q => h1.base.left_inv q (mem_univ _)
  have k2 : ∀ k, Φ₁ ⟨none, k⟩ = k := fun k => h1.left_inv (mem_univ _)
  have hH := ((h2.restrict_image h.base.isOpen_target (subset_univ _)).comp h).comp (h1.restrict_image hUo (subset_univ _)).symm
  obtain ⟨N₁, α, n1, n2, n3, n4, n5⟩ := EpStrongBundle.exists_family_of_isLocalIso₂ (E := ((bundlePre D hB hcov).modelSEP c.Ψ).E) hLR hH (fun w hw => by
    obtain ⟨o, k⟩ := w
    obtain ⟨q, hq, e⟩ := hw
    obtain rfl : none = o := congrArg Sigma.fst e
    have hq' : (D i).p k ∈ U := by
      have : q = (D i).p k := eq_of_heq (Sigma.mk.inj_iff.1 e).2
      exact this ▸ hq
    refine ((bundlePre D hB hcov).bundleModelOrbitHomeomorph c).injective ?_
    change mapE D j (Φ (Φ₁ ⟨none, k⟩)) = mapE D i k
    rw [k2]; exact hπ k hq') (x := ⟨none, p₀⟩) ⟨p₀, hp, rfl⟩
  -- the morphism at `p₀`
  have hin : Continuous fun q : (Ψ i).1.O => (⟨none, q⟩ : S.ModelObj ((bundlePre D hB hcov).modelBase c.Ψ)) := continuous_sigmaMk (σ := fun k => (((bundlePre D hB hcov).modelBase c.Ψ) k).1.O) (i := none)
  obtain ⟨m1, m2, -⟩ := n5 _ n2
  obtain ⟨a₀, ha₀, ha₁, ha₂⟩ : ∃ a₀ : S.Tr (Ψ i) (Ψ j), (⟨(none, some none), a₀⟩ : S.ModelMor ((bundlePre D hB hcov).modelBase c.Ψ)) = α ⟨none, p₀⟩ ∧ a₀.src = p₀ ∧ a₀.tgt = f p₀ := by
    generalize α ⟨none, p₀⟩ = m at m1 m2
    obtain ⟨⟨o, o'⟩, b⟩ := m
    obtain rfl : o = none := congrArg Sigma.fst m1
    obtain rfl : o' = some none := congrArg Sigma.fst m2
    refine ⟨b, rfl, eq_of_heq (Sigma.mk.inj_iff.1 m1).2, (eq_of_heq (Sigma.mk.inj_iff.1 m2).2).trans ?_⟩
    exact congrArg f (k1 p₀)
  refine ⟨a₀, ha₁, ha₂, fun N hN => ?_⟩
  have c1 : ContinuousAt (fun q : (Ψ i).1.O => α ⟨none, q⟩) p₀ := (n4.continuousAt (n1.mem_nhds n2)).comp (f := fun q : (Ψ i).1.O => (⟨none, q⟩ : S.ModelObj ((bundlePre D hB hcov).modelBase c.Ψ))) hin.continuousAt
  have c2 : (Sigma.mk (β := fun p : c.ι × c.ι => S.Tr ((bundlePre D hB hcov).modelBase c.Ψ p.1) ((bundlePre D hB hcov).modelBase c.Ψ p.2)) (none, some none)) '' N ∈ 𝓝 (α ⟨none, p₀⟩) := by
    rw [← ha₀]; exact isOpenMap_sigmaMk.image_mem_nhds hN
  filter_upwards [c1.eventually c2, hin.continuousAt.eventually (n1.mem_nhds n2), hUo.mem_nhds hp] with q q1 q2 q3
  obtain ⟨b, hb, e⟩ := q1
  obtain ⟨r1, r2, r3⟩ := n5 _ q2
  rw [← e] at r1 r2 r3
  refine ⟨q3, b, hb, eq_of_heq (Sigma.mk.inj_iff.1 r1).2, (eq_of_heq (Sigma.mk.inj_iff.1 r2).2).trans (congrArg f (k1 q)), fun k hk => ?_⟩
  have hbq : b.src = q := eq_of_heq (Sigma.mk.inj_iff.1 r1).2
  have r4 := r3 ⟨none, k⟩ (congrArg (Sigma.mk none) (hk.trans hbq))
  have r5 := eq_of_heq (Sigma.mk.inj_iff.1 ((EpStrongBundle.lrAct_eq (E := ((bundlePre D hB hcov).modelSEP c.Ψ).E) (m := ⟨(none, some none), b⟩) (w := ⟨none, k⟩) (congrArg (Sigma.mk none) hk)).symm.trans r4)).2
  exact ((congrArg Φ (k2 k)).symm.trans r5.symm)

end Family

end SFT
