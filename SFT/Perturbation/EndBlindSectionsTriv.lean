import SFT.Perturbation.EndBlindSections
import SFT.Perturbation.EndBlindAlong

/-!
# End-blind sections near an object without interfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.1 and §18.3; HWZ, *Polyfold and Fredholm Theory*, Definition 13.2.9 and Lemma 5.3.3.

Let `a` be a representative with the strong bundle `A`, and `T` a trivialization of `A` near `x` by a chart centred at `x`, whose centre has no interfaces.

* `exists_triv_centered`: every object has a trivialization centred there.
* `ChartTriv.offSec T η`: the section `y ↦ Φ⁻¹(ψ(y), Γ(ψ(y), η))` over the domain of `T`, zero elsewhere, for a form `η` on the surface of the centre; its form at `y` is `offForm η (ψ(y))`, linear in `η`.
* `isScPlusSectionOn_offSec`: it is an sc⁺-section over the domain of `T` for smooth `η`.
* **`exists_blindNear_offSec`**: for finitely many `η_j` which vanish near the punctures and the nodal points there is a neighbourhood `N` of `x` such that all sections of the forms `∑ t_j η_j` are end-blind near every point of `N`.
* **`offSub`, `mem_closure_offSub`**: the values at `x` of these sections form a dense subspace of the fibre over `x`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable {X : ChartData δ}

/-- The punctures and the nodal points are the points with ends. -/
theorem freePts_subset_pts : X.freePts ⊆ X.Wt.pts := fun _ hz => ((X.hB.mem_pts X.hB.finite_punct).2 (Or.inl (hz.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h))))

theorem nodalPts_subset_pts : X.Srf.nodalPts ⊆ X.Wt.pts := fun _ hz => ((X.hB.mem_pts X.hB.finite_punct).2 (Or.inr hz))

namespace FormData

variable (D : X.FormData)

/-- `η ↦ Γ(p, η)` as forms along `Ψ(p)`, linear in `η`. -/
def offFormL (p : X.O) : X.Fm 0 →ₗ[ℝ] (glued p.1 p.2).mu δ 0 where
  toFun η := D.offForm η p
  map_add' η η' := by
    refine (congrArg (D.fibreEquiv₀ p (m := 0) (Nat.zero_le 1)) (Subtype.ext ?_)).trans (map_add _ _ _)
    exact map_add (D.model.fibMap p) η η'
  map_smul' r η := by
    refine (congrArg (D.fibreEquiv₀ p (m := 0) (Nat.zero_le 1)) (Subtype.ext ?_)).trans (map_smul _ _ _)
    exact map_smul (D.model.fibMap p) r η

theorem toForms_of_eq {η : X.Fm 0} {x : X.Space} {k : D.Total} (hk : k = D.model.retSec η x) (h : D.proj k = x) : D.toForms x ⟨k, h⟩ = D.offForm η x.down := by
  subst hk; rfl

theorem proj_retSec (η : X.Fm 0) (x : X.Space) : D.proj (D.model.retSec η x) = x := rfl

end FormData

end ChartData

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

variable (a) in
/-- **Every object has a trivialization by a chart centred there**; the centre has as many interfaces as the building. -/
theorem exists_triv_centered (y : a.S.A.Obj) : ∃ T : ChartTriv a y, T.ψ y = T.i.X.centerPt ∧ (y ∉ a.S.A.X.PObj.boundary → T.i.X.B.top = 0) := by
  obtain ⟨α, hy⟩ := exists_building (a := a) y
  obtain ⟨X, ⟨hX, h1, ⟨D⟩⟩, -, ⟨e⟩⟩ := (h𝒞.and holdsForSmall_crData).exists_chart α
  obtain ⟨Φ, -⟩ := X.exists_isoCenter
  let i : CRChart δ 𝒞 := ⟨X, hX, h1, D⟩
  have h2 : zcls a y = clsAt 𝒬 i i.X.centerPt := by
    obtain ⟨j, q, h2, ⟨e'⟩⟩ := hy
    exact h2.trans (clsAt_eq_iff.2 ⟨(e'.symm.trans e.symm).trans Φ⟩)
  obtain ⟨T, hT⟩ := exists_triv_of_mem h2
  refine ⟨T, ?_, fun hb => ?_⟩
  · have h3 := T.zcls_eq T.mem
    revert h3
    generalize T.ψ y = p
    revert p
    rw [hT]
    intro p h3
    obtain ⟨g, hg⟩ := clsAt_eq (h2.symm.trans h3)
    rw [← hg]; exact smul_centerPt _ g
  · rw [hT]
    have h3 : ¬ 0 < α.data.top := fun h => hb (hy.mem_boundary_iff.2 h)
    have h4 : X.B.top = α.data.top := e.top.symm
    exact h4.trans (by omega)

namespace ChartTriv

variable {x : a.S.A.Obj} (T : ChartTriv a x)

/-! ## 1. The sections -/

theorem P_Φinv {k : T.i.D.Total} (hk : T.i.D.proj k ∈ T.V') : a.S.A.P (T.Φinv k) = T.ψinv (T.i.D.proj k) := T.iso.covers_inv hk

theorem P_offSec_aux (η : T.i.X.Fm 0) {y : a.S.A.Obj} (hy : y ∈ T.V) : a.S.A.P (T.Φinv (T.i.D.model.retSec η (T.ψ y))) = y :=
  (T.P_Φinv (k := T.i.D.model.retSec η (T.ψ y)) (T.iso.base.mapsTo hy)).trans (T.iso.base.left_inv y hy)

open Classical in
/-- **The section `y ↦ Φ⁻¹(ψ(y), Γ(ψ(y), η))`** over the domain of the trivialization, zero elsewhere. -/
def offSec (η : T.i.X.Fm 0) (y : a.S.A.Obj) : a.S.A.W := if y ∈ T.V then T.Φinv (T.i.D.model.retSec η (T.ψ y)) else fiberZero a.S.A.P y

theorem offSec_of_mem (η : T.i.X.Fm 0) {y : a.S.A.Obj} (hy : y ∈ T.V) : T.offSec η y = T.Φinv (T.i.D.model.retSec η (T.ψ y)) := if_pos hy

theorem isSection_offSec (η : T.i.X.Fm 0) : IsSection a.S.A.P (T.offSec η) := fun y => by
  by_cases hy : y ∈ T.V
  · rw [T.offSec_of_mem η hy]; exact T.P_offSec_aux η hy
  · rw [offSec, if_neg hy]; exact proj_fiberZero _ _

theorem Φ_offSec (η : T.i.X.Fm 0) {y : a.S.A.Obj} (hy : y ∈ T.V) : T.Φ (T.offSec η y) = T.i.D.model.retSec η (T.ψ y) := by
  rw [T.offSec_of_mem η hy]
  exact T.iso.zero.right_inv _ (show T.i.D.proj (T.i.D.model.retSec η (T.ψ y)) ∈ T.V' from T.iso.base.mapsTo hy)

/-- **The form of the section.** -/
theorem form_offSec (η : T.i.X.Fm 0) {y : a.S.A.Obj} (hy : y ∈ T.V) (w : a.S.A.P ⁻¹' {y}) (hw : w.1 = T.offSec η y) : T.form y w = T.i.D.offForm η (T.pt y) := by
  have h1 : T.Φ w.1 = T.i.D.model.retSec η (T.ψ y) := by rw [hw]; exact T.Φ_offSec η hy
  exact (T.form_apply hy w ((congrArg T.i.D.proj h1).trans (T.i.D.proj_retSec η _))).trans (T.i.D.toForms_of_eq h1 _)

/-- The form determines the vector. -/
theorem form_injective {y : a.S.A.Obj} (hy : y ∈ T.V) : Function.Injective (T.form y) := fun w w' h => by
  have h1 : ∀ w : a.S.A.P ⁻¹' {y}, T.i.D.proj (T.Φ w) = T.ψ y := fun w => (T.iso.covers (by rw [show a.S.A.P w.1 = y from w.2]; exact hy)).trans (congrArg T.ψ w.2)
  rw [T.form_apply hy w (h1 w), T.form_apply hy w' (h1 w')] at h
  have h2 : T.Φ w = T.Φ w' := congrArg Subtype.val ((T.i.D.toForms (T.ψ y)).injective h)
  refine Subtype.ext ?_
  rw [← T.iso.zero.left_inv w.1 (show a.S.A.P w.1 ∈ T.V by rw [show a.S.A.P w.1 = y from w.2]; exact hy), h2, T.iso.zero.left_inv w'.1 (show a.S.A.P w'.1 ∈ T.V by rw [show a.S.A.P w'.1 = y from w'.2]; exact hy)]

/-- **The sections are linear in `η`.** -/
theorem paramSec_offSec {ℓ : ℕ} (η : Fin ℓ → T.i.X.Fm 0) (t : Fin ℓ → ℝ) : EqOn (paramSec (fun j => T.offSec (η j)) t) (T.offSec (∑ j, t j • η j)) T.V := fun y hy => by
  rw [paramSec_apply (fun j => T.isSection_offSec (η j)) t y]
  refine congrArg Subtype.val (T.form_injective hy (a₁ := ∑ j, t j • ⟨T.offSec (η j) y, T.isSection_offSec (η j) y⟩) (a₂ := ⟨T.offSec (∑ j, t j • η j) y, T.isSection_offSec _ y⟩) ?_)
  rw [T.form_offSec _ hy ⟨T.offSec (∑ j, t j • η j) y, T.isSection_offSec _ y⟩ rfl, map_sum]
  refine Eq.trans ?_ (map_sum (T.i.D.offFormL (T.pt y)) (fun j => t j • η j) Finset.univ).symm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, T.form_offSec (η j) hy ⟨T.offSec (η j) y, T.isSection_offSec (η j) y⟩ rfl]; rfl

/-- **They are sc⁺-sections.** -/
theorem isScPlusSectionOn_offSec {η : T.i.X.Fm 0} (hη : η ∈ T.i.X.Fm.smooth) : IsScPlusSectionOn a.S.A (T.offSec η) T.V := by
  refine ⟨fun y _ => T.isSection_offSec η y, ?_⟩
  have hsp : T.i.D.bundle.IsScPlusSection (T.i.D.model.retSec η) := T.i.D.model.isScPlusSection_retSec ⟨_, T.i.X.center_mem⟩ hη
  obtain ⟨-, g, hg, hgs⟩ := (StrongBundle.isScPlusSection_iff _ _).1 hsp
  obtain ⟨Φ₁, Ψ₁, -, b₁, c₁⟩ := T.iso.one
  have hm : ∀ y ∈ T.V, g (T.ψ y) ∈ (T.i.D.proj ∘ T.i.D.bundle.oneVal) ⁻¹' T.V' := fun y hy => by
    have h1 : T.i.D.bundle.oneVal (g (T.ψ y)) = T.i.D.model.retSec η (T.ψ y) := congrFun hg (T.ψ y)
    rw [mem_preimage, Function.comp_apply, h1]
    exact T.iso.base.mapsTo hy
  refine ⟨fun y => Ψ₁ (g (T.ψ y)), fun y hy => ?_, ?_⟩
  · rw [b₁ _ (hm y hy), T.offSec_of_mem η hy]
    exact congrArg T.Φinv (congrFun hg (T.ψ y))
  · have h1 : a.S.A.X.PObj.IsScSmoothOn T.i.D.bundle.toMPolyfold1 (fun y => g (T.ψ y)) T.V := MPolyfold.IsScSmoothOn.comp hgs T.iso.base.isScSmoothOn (mapsTo_univ _ _)
    exact MPolyfold.IsScSmoothOn.comp c₁.isScSmoothOn_inv h1 hm

/-! ## 2. They are end-blind near `x` -/

theorem isBlind_recentre_iff {z : a.S.A.Obj} (hz : z ∈ T.V) {d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ} {L : ℝ} {V : Set a.S.A.Obj} (hV : V ⊆ T.V) {s : a.S.A.Obj → a.S.A.W} (hs : ∀ y ∈ V, a.S.A.P (s y) = y) :
    (T.recentre hz).IsBlind d L V s ↔ BlindSet T.i.D.toFormData d L (T.pt z).1 ((fun y => T.Φ (s y)) '' V) := (T.recentre hz).isBlind_iff hV hs

theorem blindNear_offSec {η : T.i.X.Fm 0} (hη : η ∈ T.i.X.offF) {N : Set a.S.A.Obj} (hN : IsOpen N) (hNV : N ⊆ T.V)
    (h : ∀ y ∈ N, hatRho T.i.X.𝓕.𝔅 T.i.X.hB T.i.X.hβ (hatPar (T.pt y).1.1) 0 η = η) {z : a.S.A.Obj} (hz : z ∈ N) : BlindNear a z (T.offSec η) := by
  have hd := T.i.X.isDiscs_chart
  set W : Set T.i.X.Srf.S := {y | ∀ᶠ z in 𝓝 y, evF 0 z η = 0} with hW
  have hWo : IsOpen W := isOpen_setOfPred_eventually_nhds
  have hW0 : ∀ y ∈ W, evF 0 y η = 0 := fun y hy => hy.self_of_nhds
  have hWp : T.i.X.Wt.pts ⊆ W := fun y hy => offF_zero hη y hy
  obtain ⟨L, hL⟩ := exists_discPart_subset_open T.i.X.finite_freePts hd hWo (freePts_subset_pts.trans hWp)
  refine BlindNear.of_isBlind (T.recentre (hNV hz)) hd hN hz (L := L + 1) ((T.isBlind_recentre_iff (hNV hz) hNV fun y _ => T.isSection_offSec η y).2 ?_)
  have h1 : BlindSet T.i.D.toFormData T.i.X.𝓕.𝔅.chart (L + 1) (T.pt z).1 ((fun y => T.i.D.model.retSec η (T.ψ y)) '' N) := by
    refine ⟨?_, ?_, W, hWo, inter_subset_left.trans (nodalPts_subset_pts.trans hWp), ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact T.i.D.offForm_vanish (h y hy) fun y' hy' => hW0 y' (hL (by simpa using hy'))
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ ha
      exact T.i.D.offForm_same (h y hy) (fun y' hy' => hW0 y' (hL (discPart_anti _ _ (by linarith) hy'))) ha
    · rintro _ ⟨y, hy, rfl⟩
      exact T.i.D.offForm_vanish (h y hy) hW0
  refine h1.mono ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, hy, (T.Φ_offSec η (hNV hy)).symm⟩

/-- **For finitely many `η_j` the sections of all `∑ t_j η_j` are end-blind near all points of one neighbourhood.** -/
theorem exists_blindNear_offSec (hT : T.ψ x = T.i.X.centerPt) (h0 : T.i.X.B.top = 0) {ℓ : ℕ} {η : Fin ℓ → T.i.X.Fm 0} (hη : ∀ j, η j ∈ T.i.X.offF) :
    ∃ N : Set a.S.A.Obj, IsOpen N ∧ x ∈ N ∧ N ⊆ T.V ∧ ∀ t : Fin ℓ → ℝ, ∀ z ∈ N, BlindNear a z (T.offSec (∑ j, t j • η j)) := by
  have h1 : ∀ᶠ p : T.i.X.Sp 0 in 𝓝 T.i.X.center, ∀ j, hatRho T.i.X.𝓕.𝔅 T.i.X.hB T.i.X.hβ (hatPar p.1) 0 (η j) = η j := eventually_all.2 fun j => eventually_hatRho_eq h0 (hη j)
  have hc : ContinuousAt (fun y => (T.pt y).1) x := (continuous_subtype_val.comp continuous_uliftDown).continuousAt.comp (T.iso.base.isScSmoothOn.continuousOn.continuousAt (T.iso.base.isOpen_source.mem_nhds T.mem))
  have h2 : (T.pt x).1 = T.i.X.center := congrArg (fun p : T.i.X.Space => p.down.1) hT
  have h3 := hc.eventually (p := fun p => ∀ j, hatRho T.i.X.𝓕.𝔅 T.i.X.hB T.i.X.hβ (hatPar p.1) 0 (η j) = η j) (by beta_reduce; rw [h2]; exact h1)
  obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1 (h3.and (T.iso.base.isOpen_source.mem_nhds T.mem))
  refine ⟨N, hNo, hxN, fun y hy => (hN y hy).2, fun t z hz => T.blindNear_offSec (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hη j)) hNo (fun y hy => (hN y hy).2) (fun y hy => ?_) hz⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, (hN y hy).1 j]

/-! ## 3. The values at `x` are dense -/

/-- **The values at `x`** of the sections of the forms which vanish near the punctures and the nodal points. -/
def offSub : Submodule ℝ (a.S.A.P ⁻¹' {x}) := (T.i.X.offF.map (T.i.D.offFormL (T.pt x))).comap (T.form x)

theorem mem_offSub_iff (w : a.S.A.P ⁻¹' {x}) : w ∈ T.offSub ↔ ∃ η ∈ T.i.X.offF, T.offSec η x = w.1 := by
  constructor
  · rintro ⟨η, hη, h⟩
    refine ⟨η, hη, congrArg Subtype.val (T.form_injective T.mem (a₁ := ⟨T.offSec η x, T.isSection_offSec η x⟩) (a₂ := w) ?_)⟩
    rw [T.form_offSec η T.mem _ rfl]; exact h
  · rintro ⟨η, hη, h⟩
    exact ⟨η, hη, (T.form_offSec η T.mem w h.symm).symm⟩

/-- **They are dense in the fibre over `x`.** -/
theorem mem_closure_offSub (w : a.S.A.P ⁻¹' {x}) : (w : a.S.A.W) ∈ closure (Subtype.val '' (T.offSub : Set (a.S.A.P ⁻¹' {x}))) := by
  have hw : a.S.A.P w.1 = x := w.2
  have h1 : T.i.D.proj (T.Φ w) = T.ψ x := (T.iso.covers (by rw [hw]; exact T.mem)).trans (congrArg T.ψ hw)
  have hret : Continuous fun ξ : T.i.X.Fm 0 => T.i.D.model.retSec ξ (T.ψ x) :=
    continuous_uliftUp.comp ((continuous_const.prodMk (T.i.D.model.fibMap (T.ψ x).down).continuous).subtype_mk _)
  have hcont : Continuous fun ξ : T.i.X.Fm 0 => T.Φinv (T.i.D.model.retSec ξ (T.ψ x)) :=
    T.iso.zero.isScSmoothOn_inv.continuousOn.comp_continuous hret fun ξ => T.iso.base.mapsTo T.mem
  set ξ : T.i.X.Fm 0 := (T.Φ w).down.1.2 with hξ
  have h2 : T.i.D.model.retSec ξ (T.ψ x) = T.Φ w := by
    have h3 : ∀ k : T.i.D.Total, T.i.D.model.retSec k.down.1.2 (T.i.D.proj k) = k := fun k => by
      refine ULift.ext _ _ (Subtype.ext (Prod.ext rfl ?_))
      exact T.i.D.model.mem_fib.1 ((T.i.D.model.mem_K_iff_fib k.down.2.1).1 k.down.2)
    rw [← h1]; exact h3 _
  have h4 : T.Φinv (T.i.D.model.retSec ξ (T.ψ x)) = w := by rw [h2]; exact T.iso.zero.left_inv w.1 (show a.S.A.P w.1 ∈ T.V by rw [hw]; exact T.mem)
  rw [← h4]
  refine closure_mono ?_ (hcont.continuousWithinAt.mem_closure_image (dense_offF ξ))
  rintro _ ⟨η, hη, rfl⟩
  exact ⟨⟨T.offSec η x, T.isSection_offSec η x⟩, (T.mem_offSub_iff _).2 ⟨η, hη, rfl⟩, T.offSec_of_mem η T.mem⟩

end ChartTriv

end SFT
