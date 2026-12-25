import SFT.Filler.SectionFibre

/-!
# The strong bundle of the forms along the building at the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 11.2; *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 3.4;
HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Proposition 2.6.8 and Definition 8.10.

Over the retract of `SecCoord.exists_bundle`, in the parameters `((r, a, k), v)`, `k ∈ ker conOp`, the fibres of the strong bundle are changed by the family `A` of `FibreChange`. The new fibres consist of forms of
`mapBundle`, that is of `(0,1)`-forms along the building `ũ₀` at the centre.

* `FibreChange.mem_glued_iff`: the image of the fibre over `p` consists of the forms `η` such that `B(p) η` is fixed by the hat retraction of the necks, and `η = 0` at the points not used for the glued surface.
* **`SecCoord.exists_bundle_center`**: the strong bundle retraction with fibres in `mapBundle`, the isomorphism with the bundle of `exists_bundle`, and the Cauchy–Riemann section in the new fibres.
* `Building.exists_fibreChange`: the data exist at every building over a closed manifold which is in all levels; `exists_fibreChange_height_two`: an example of height two.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck (IsCutoff)
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

namespace FibreChange

variable (Fc : FibreChange C) (D : X.CRData) {p : X.Sp 0} (hp : p ∈ X.O ∩ Fc.𝒱)
include hp

/-- `B(p) η` has values in the image of `T(ℝ × Q)` along the glued map. -/
theorem pr_B (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ (endSystem δ X.hB).pts) (hyk : y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1)) (v : E2) :
    D.Pr (wAt X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) p.1 X.β y) (evF 0 y (Fc.B p η) v) = evF 0 y (Fc.B p η) v := by
  have hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb := D.proper.contMDiff.mdifferentiable (by simp)
  obtain ⟨q, hq⟩ := wAt_mem hp.1 y hy hyk
  -- the vectors `(P z, -K z)` are fixed
  have h1 : ∀ {u : Cx (RN X.N)} {z}, crdL X.N u = upC 𝒜.aP 𝒜.aK (wC X p y) z → D.Pr (wAt X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) p.1 X.β y) u = u := fun {u z} hu => by
    rw [wC, ← hq] at hu
    obtain ⟨v, hv⟩ := exists_embC hφ 𝒜 q z
    rw [(crdL X.N).injective (hu.trans hv), ← hq]
    exact D.isCxProj.self q v
  have hd : ∀ x ∈ (endSystem δ X.hB).pts, (endSystem δ X.hB).IsDisk (X.𝓕.𝔅.chart x) x := fun x hx => X.𝓕.𝔅.isDisk X.hB hx
  rcases polar_or hd hy with h4 | ⟨x, hx, z, hz, rfl⟩
  · exact h1 (Fc.B_core p hp η y hy hyk (Fc.cut.core y hy h4) v)
  · have h2 := h1 (Fc.B_disc p hp η x hx z hz _ rfl hyk)
    have hz0 : 0 ≤ z.1 := by linarith
    have h0 : X.𝓕.𝔅.chart x ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart x) z) ≠ 0 := by rw [(hd x hx).apply_polar hz0]; exact expPolar_ne_zero z
    have h5 := congrArg (fun L => L v) (antiForm_eq (EndBundle.ev_mem_forms (B := (endSystem δ X.hB).cxBundle (RN X.N)) (hℓ := le_rfl) (Fc.B p η)).1 hy (hd x hx).hol ((hd x hx).polar_mem hz0) h0)
    have h6 : ∀ u : Cx (RN X.N), D.Pr (wAt X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) p.1 X.β ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart x) z)) u = u →
        D.Pr (wAt X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) p.1 X.β ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart x) z)) (((endSystem δ X.hB).cxBundle (RN X.N)).antiForm (X.𝓕.𝔅.chart x) ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart x) z) u v) =
          ((endSystem δ X.hB).cxBundle (RN X.N)).antiForm (X.𝓕.𝔅.chart x) ((NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart x) z) u v := fun u hu => by
      rw [antiForm_apply, map_sub, map_smul, map_smul]
      change _ • D.Pr _ u - _ • D.Pr _ (mulI _ u) = _
      rw [D.isCxProj.mulI, hu]; rfl
    have h7 := h6 _ h2
    exact (congrArg _ h5).symm.trans (h7.trans h5)

/-- **On the fibre over `p` the inverse of `A(p)` is `B(p)`.** -/
theorem B_A_fib {ξ : X.Fm 0} (hξ : ξ ∈ D.model.fib ⟨p, hp.1⟩) : Fc.B p (Fc.A p ξ) = ξ := by
  have hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb := D.proper.contMDiff.mdifferentiable (by simp)
  obtain ⟨h1, h2⟩ := (D.mem_fib_iff ⟨p, hp.1⟩ ξ).1 hξ
  refine Fc.B_A p hp ξ h1 fun y hy hyk v => ?_
  obtain ⟨q, hq⟩ := wAt_mem hp.1 y hy hyk
  have h3 := h2 y hy hyk v
  rw [← hq] at h3
  obtain ⟨w, hw⟩ := D.isCxProj.into q (evF 0 y ξ v)
  rw [wC, ← hq, ← h3, hw]
  exact ⟨_, crdL_embC hφ 𝒜 q w⟩

/-- **The image of the fibre over `p`**: the forms `η` along the building at the centre such that `B(p) η` is fixed by the hat retraction `ρ_a` of the necks, and which vanish at the points not used for
the glued surface. -/
theorem mem_glued_iff (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) : (Fc.B p η ∈ D.model.fib ⟨p, hp.1⟩ ∧ Fc.A p (Fc.B p η) = η) ↔
    hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar p.1) 0 (Fc.B p η) = Fc.B p η ∧ ∀ y ∉ (endSystem δ X.hB).pts, y ∉ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1) → evM 𝒜 h y η = 0 := by
  have h0 : hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar p.1) 0 (Fc.B p η) = Fc.B p η → ∀ y ∉ (endSystem δ X.hB).pts, y ∉ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1) → evM 𝒜 h y (Fc.A p (Fc.B p η)) = 0 := fun h1 y hy hyk =>
    Fc.zero_A p (mem_tgtSet hp.1) _ y hy ((X.𝓕.𝔅.necks X.hB).ev_eq_zero mulI_mulI (crdCx X.N) X.hβ (hatPar_mem (mem_hatDom hp.1)) h1 hyk)
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := ((D.mem_fib_iff ⟨p, hp.1⟩ _).1 h1).1
    exact ⟨h3, fun y hy hyk => by rw [← h2]; exact h0 h3 y hy hyk⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(D.mem_fib_iff ⟨p, hp.1⟩ _).2 ⟨h1, fun y hy hyk v => Fc.pr_B D hp η hy hyk v⟩, (mapBundle 𝒜 h).ev_inj (hℓ := le_rfl) (m := 0) fun y => ?_⟩
    by_cases hy : y ∈ (endSystem δ X.hB).pts
    · rw [(EndBundle.ev_mem_forms _ (Fc.A p (Fc.B p η))).1.zero y hy, (EndBundle.ev_mem_forms _ η).1.zero y hy]
    · by_cases hyk : y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1)
      · exact Fc.A_B p hp η y hy hyk
      · exact (h0 h1 y hy hyk).trans (h2 y hy hyk).symm

end FibreChange

/-! ## 2. The bundle over the retract in `ker conOp` -/

/-- **The strong bundle with the fibres along the building at the centre.** Let `F = fwd ∘ inclK` be the chart by sections, and `R`, `𝓑` the retraction and the strong bundle of `exists_bundle`. There is a strong
bundle retraction `𝓜` over the same retract, with fibres in the forms of `mapBundle`, such that:
the fibre over `p` consists of the forms `η` along `ũ₀` such that `B(F p) η` is fixed by the hat retraction of the necks and `η = 0` at the points not used for the glued surface;
`(p, ξ) ↦ (p, A(F p) ξ)` is a strong bundle isomorphism from `𝓑` onto it, with the inverse `B(F p)`;
and `p ↦ A(F p) s(F p)`, for the Cauchy–Riemann section `s`, is an sc-smooth section of it. -/
theorem SecCoord.exists_bundle_center (Fc : FibreChange C) (D : X.CRData) {𝒱' : Set (X.Sp 0)} (h𝒱 : 𝒱' ∈ 𝓝 X.center) :
    ∃ (R : ScRetraction (KSrc X 𝒜 h) (kquad X 𝒜 h)) (𝒱 : Set (X.Sp 0)) (𝓑 : RetractBundle (KSrc X 𝒜 h) X.Fm (kquad X 𝒜 h) R.retract)
      (𝓜 : RetractBundle (KSrc X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl) (kquad X 𝒜 h) R.retract) (hO : ∀ p ∈ R.retract, C.fwd (inclK p) ∈ X.O ∩ Fc.𝒱),
      R.IsTame ∧ (∀ p, R p = C.kret p) ∧ R.retract = R.U ∩ C.kcore ∧ kcen X 𝒜 h ∈ R.retract ∧ IsOpen 𝒱 ∧ X.center ∈ 𝒱 ∧ 𝒱 ⊆ 𝒱' ∩ Fc.𝒱 ∧ C.fwd (inclK (kcen X 𝒜 h)) = X.center ∧
      (∀ p ∈ R.retract, C.fwd (inclK p) ∈ 𝒱 ∧ projK (C.inv (C.fwd (inclK p))) = p) ∧ (∀ w ∈ 𝒱 ∩ X.O, projK (C.inv w) ∈ R.retract ∧ C.fwd (inclK (projK (C.inv w))) = w) ∧
      (∀ p : R.retract, 𝓑.fib p = D.model.fib ⟨_, (hO p.1 p.2).1⟩) ∧ 𝓑.IsLocIsoOver D.model (fun p => C.fwd (inclK p)) 𝒱 ∧ 𝓑.IsSmoothSec (fun p => D.s (C.fwd (inclK p))) ∧
      (∀ (p : R.retract) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0), η ∈ 𝓜.fib p ↔
        hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar (C.fwd (inclK p.1)).1) 0 (Fc.B (C.fwd (inclK p.1)) η) = Fc.B (C.fwd (inclK p.1)) η ∧
          ∀ y ∉ (endSystem δ X.hB).pts, y ∉ (X.𝓕.𝔅.necks X.hB).kept (hatPar (C.fwd (inclK p.1)).1) → evM 𝒜 h y η = 0) ∧
      𝓑.IsFibIso 𝓜 (fun p => Fc.A (C.fwd (inclK p))) (fun p => Fc.B (C.fwd (inclK p))) ∧ 𝓜.IsSmoothSec (fun p => Fc.A (C.fwd (inclK p)) (D.s (C.fwd (inclK p)))) := by
  obtain ⟨R, 𝒱, 𝓑, hO, r1, r2, r3, r4, v1, v2, v3, f1, f2, f3, f4, f5, b1, b2, b3, s1, b4, b5, -⟩ := C.exists_bundle D (inter_mem h𝒱 Fc.nhds)
  have hO' : ∀ p ∈ R.retract, C.fwd (inclK p) ∈ X.O ∩ Fc.𝒱 := fun p hp => ⟨hO p hp, (v3 (f4 p hp).1).2⟩
  have hF : IsScSmooth (E := KSrc X 𝒜 h) (F := X.Sp) 𝓑.U fun p => C.fwd (inclK (𝓑.base p)) :=
    IsScSmooth.comp 𝓑.relOpen.isScDomain R.isScDomain f2 𝓑.base.isScSmooth fun p hp => b1 ▸ 𝓑.base.mapsTo hp
  have hm : MapsTo (fun p => C.fwd (inclK (𝓑.base p))) 𝓑.U X.tgtSet := fun p hp => mem_tgtSet (hO _ (𝓑.base_mem hp))
  have hA : ScFibMap 𝓑.U fun p => Fc.A (C.fwd (inclK (𝓑.base p))) :=
    (ScFibMap.comp 𝓑.relOpen relOpen_tgtSet hF hm Fc.smooth_A (ScFibMap.const 𝓑.relOpen (ScOperator.id X.Fm))).congr 𝓑.relOpen fun _ _ => ContinuousLinearMap.ext fun _ => rfl
  have hB : ScFibMap 𝓑.U fun p => Fc.B (C.fwd (inclK (𝓑.base p))) :=
    (ScFibMap.comp 𝓑.relOpen relOpen_tgtSet hF hm Fc.smooth_B (ScFibMap.const 𝓑.relOpen (ScOperator.id _))).congr 𝓑.relOpen fun _ _ => ContinuousLinearMap.ext fun _ => rfl
  have hBA : ∀ (p : R.retract), ∀ ξ ∈ 𝓑.fib p, Fc.B (C.fwd (inclK p.1)) (Fc.A (C.fwd (inclK p.1)) ξ) = ξ := fun p ξ hξ => Fc.B_A_fib D (hO' p.1 p.2) (by rw [b2] at hξ; exact hξ)
  refine ⟨R, 𝒱, 𝓑, 𝓑.conj (A := fun p => Fc.A (C.fwd (inclK p))) (B := fun p => Fc.B (C.fwd (inclK p))) hA hB hBA, hO', r1, r2, r3, r4, v1, v2, v3, f1, f4, f5, b2, b4, b5, fun p η => ?_,
    𝓑.conj_isFibIso hA hB hBA, ?_⟩
  · refine (𝓑.mem_conj_fib hA hB hBA).trans ((and_congr_left fun _ => ?_).trans (Fc.mem_glued_iff D (hO' p.1 p.2) η))
    rw [b2]
  · obtain ⟨hs, -⟩ := b5
    refine 𝓑.conj_isSmoothSec hA hB hBA (s := fun p => D.s (C.fwd (inclK p))) hs ?_
    have h1 := IsScSmooth.comp 𝓑.relOpen.isScDomain R.isScDomain s1 𝓑.base.isScSmooth fun p hp => (b1 ▸ 𝓑.base.mapsTo hp : 𝓑.base p ∈ R.U)
    refine h1.congr 𝓑.relOpen.isScDomain fun p hp => ?_
    exact congrArg (fun q => D.s (C.fwd (inclK q))) (R.apply_eq_self_of_mem_retract (𝓑.base_mem hp))

/-! ## 3. Existence -/

/-- **At every building over a closed manifold which is in all levels all data exist.** -/
theorem _root_.SFT.Building.exists_fibreChange [CompactSpace Q] (hn : 2 ≤ n) (α : Building H 3 (δ.δ 0).δ) (hl : ∀ m, α.IsLevel δ m) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (X : ChartData δ) (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (C : SecCoord X 𝒜 h), X.IsFull ∧ X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α) ∧
      X.B.top = α.data.top ∧ Nonempty X.CRData ∧ Nonempty (FibreChange C) := by
  obtain ⟨X, 𝒜, h, h1, h2, ⟨e⟩, h4, ⟨C⟩, h5⟩ := α.exists_secCoord_crData hn hl hβ
  have hl' : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ := fun m => e.isLevel (hl m)
  exact ⟨X, 𝒜, h, C, h1, h2, ⟨e⟩, h4, h5, SFT.Filler.exists_fibreChange C (center_mem_smooth X.h₀ hl')⟩

open Ellipsoid in
/-- **An example**: a building of height two over an ellipsoid, with an interface pair, for which all data of `SecCoord.exists_bundle_center` exist. -/
theorem exists_fibreChange_height_two {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (X : ChartData δ) (𝒜 : Ambient (ellCJ hb) (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap (ellCJ hb).Jtilde X.B.a X.B.u) (C : SecCoord X 𝒜 h),
      X.B.top = 1 ∧ Nonempty (IfacePair X.B) ∧ Nonempty X.CRData ∧ Nonempty (FibreChange C) := by
  obtain ⟨δ, α, z, z', -, -, -, -, h1, h2, -, h3, -⟩ := SFT.Building.exists_sectionChart_height_two hb hirr
  obtain ⟨X, 𝒜, h, C, -, -, ⟨e⟩, h4, h5, h6⟩ := α.exists_fibreChange le_rfl h3 Neck.isCutoff_stdCutoff
  obtain ⟨x, rfl⟩ := e.φ.surjective z
  obtain ⟨x', rfl⟩ := e.φ.surjective z'
  exact ⟨δ, X, 𝒜, h, C, h4.trans h1, ⟨⟨(x, x'), ((e.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt).isIface x x').2 h2⟩⟩, h5, h6⟩

end SFT.Filler
