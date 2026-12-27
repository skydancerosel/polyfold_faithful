import SFT.SectionIndex.GermIndex
import SFT.Filler.SectionFredholmCR

/-!
# The index of the Cauchy–Riemann section at the centre of a chart is the one of the filled section

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.7, 3.1.11, 6.2.1.

`SFT/Filler/SectionFredholmGerm.lean` and `SFT/Filler/SectionFredholmCR.lean` show that the Cauchy–Riemann section is an sc-Fredholm germ at the centre, if the filled section minus an sc⁺-section is conjugate to a basic germ. The steps are a
filled version, a translation, and strong bundle isomorphisms; none of them changes the basic germ. So the index of the germ is the one of the filled section.

* `RetractBundle.hasGermIndex_tr`, **`RetractBundle.hasGermIndex_of_filled`**: the index of a section of a strong bundle over a retract at a point.
* `RetractBundle.HasIndexAt`, `IsFibIso.hasIndexAt`, `IsLocIsoOver.hasIndexAt`: the invariance under the changes of the fibres and of the base.
* `GaugeOps.hasConjIndex`: the change `Θ` of the target.
* `IsFilledSection.hasIndexAt_hat`, **`IsFilledSection.hasGermIndex_model`**: the index of the Cauchy–Riemann section over the space `X.O` of the chart at `X.center`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

namespace RetractBundle

/-! ## 1. A strong bundle over a retract -/

section Translate

variable {E F : ScBanach} {C O : Set (E 0)} (D : RetractBundle E F C O) (r : ScRetraction E C) {c : E 0} (hc : c ∈ E.smooth) (hC : ∀ v, c + v ∈ C ↔ v ∈ C) (hrO : r.retract ⊆ O)
  (hcr : c ∈ r.retract) (hrU : r.U ∩ O ⊆ r.retract) (o₀ : O)
  {s : E 0 → F 0} (hs : ∀ u ∈ O, D.R (u, s u) = (u, s u))
  {f : E 0 → F 0} (hf : IsScSmooth r.U f) (heq : ∀ p ∈ r.retract, f p = s p)
  (hfix : ∀ p ∈ r.U, D.gam (r p) (f p) = f p → p ∈ r.retract) (hker : ∀ v, scDeriv (trRetr r hc hC).U (trRetr r hc hC) (0 : E 1) v = 0 → v = 0) (hfib : ∀ ξ, D.gam c ξ = ξ)
  {s₁ : E 0 → F 1} (hs₁ : IsScSmooth (E := E) (F := F.shift) (trRetr r hc hC).U s₁) (h01 : F.toBase 1 (s₁ 0) = f c)
  {i : ℤ} (hconj : HasConjIndex (trRetr r hc hC).U (fun v => f (c + v) - F.toBase 1 (s₁ v)) i)

include hf heq hfix hker hfib hcr hs hs₁ h01 hconj in
/-- **The index of the germ in the centred coordinates.** -/
theorem hasGermIndex_tr : ((D.tr r hc hC hrO).bundle (trZero r hc hC hcr)).HasGermIndex ((D.tr r hc hC hrO).sec (D.tr_sec r hc hC hrO hs)) (ULift.up (trZero r hc hC hcr)) i := by
  have h0 : (0 : E 0) ∈ (trRetr r hc hC).U := zero_mem_trRetr r hc hC hcr
  have hz : (0 : E 0) ∈ E.smooth := E.mem_smooth_iff.2 fun m => ⟨0, map_zero _⟩
  let ch := (D.tr r hc hC hrO).chart (trZero r hc hC hcr)
  have hfill : IsFilledVersion ch.relOpen ch.isRetraction h0 (ch.principal ((D.tr r hc hC hrO).sec (D.tr_sec r hc hC hrO hs))) fun v : E 0 => f (c + v) := by
    refine D.isFilledVersion_tr r hc hC hrO hcr hs hf heq hfix hker hfib h0 fun v hv => ?_
    have h1 : (saURetractChart (D.tr r hc hC hrO).isScRetract (trZero r hc hC hcr)).toPartialEquiv.symm v = ULift.up ⟨v, hv⟩ := dif_pos hv
    change (((D.tr r hc hC hrO).sec (D.tr_sec r hc hC hrO hs) ((saURetractChart (D.tr r hc hC hrO).isScRetract (trZero r hc hC hcr)).toPartialEquiv.symm v)).down : E 0 × F 0).2 = _
    rw [h1]; rfl
  exact ⟨(MPolyfold.mem_smoothSet_iff_of_isChart ((saUPolyR _ _).isChart_of_mem (mem_singleton _)) (mem_univ _)).2 hz, ch, (D.tr r hc hC hrO).isChart_chart (trZero r hc hC hcr), mem_univ _, rfl, h0,
    fun v : E 0 => f (c + v), s₁, hfill.isFillingGerm ch.relOpen ch.isRetraction h0,
    ⟨ScNbhdGerm.ofSet ch.relOpen.relOpen h0, fun _ hu => hu, hs₁.isScSmoothGerm ch.isQuadrantLike ch.relOpen.relOpen h0⟩, h01.trans (congrArg f (add_zero c).symm), hconj⟩

include hf heq hfix hker hfib hs hs₁ h01 hconj hrU in
/-- **The index of the germ at a point** (HWZ, Definitions 3.1.11 and 6.2.1) of a section `s` of a strong bundle `K → O` over a retract: under the hypotheses of `isScFredholmGermTame_of_filled` it is the index of the basic germ to
which `v ↦ f(c + v) - s₁(v)` is conjugate. -/
theorem hasGermIndex_of_filled (hOC : O ⊆ C) : (D.bundle o₀).HasGermIndex (D.sec hs) (ULift.up ⟨c, hrO hcr⟩) i := by
  have h1 := D.hasGermIndex_tr r hc hC hrO hcr hs hf heq hfix hker hfib hs₁ h01 hconj
  let L := (D.mbLocIso_tr r hc hC hrO hcr hrU o₀ hOC).toLocalIso (D.fibLin_tr r hc hC hrO hcr hrU)
  have hx : (ULift.up ⟨c, hrO hcr⟩ : ULift.{1} O) ∈ trDom (O := O) r := r.retract_subset hcr
  refine L.hasGermIndex (g2c_eqOn_of_comm L (fun _ => rfl) (D.trTot_sec r hc hC hrO hcr hrU hs)) (fun _ => rfl) hx ?_
  have h2 : L.ϕ (ULift.up ⟨c, hrO hcr⟩) = ULift.up (trZero r hc hC hcr) := ULift.ext _ _ (Subtype.ext ((trMap_down r hc hC hcr hrU hx).trans (sub_self c)))
  rw [h2]
  exact h1

end Translate

section Iso

variable {E E' F F' : ScBanach} {C O : Set (E 0)} {C' O' : Set (E' 0)} {D : RetractBundle E F C O} {i : ℤ}

variable (D) in
/-- **The section `u ↦ (u, s(u))` of `K → O` has the index `i` at `c`.** -/
def HasIndexAt (s : E 0 → F 0) (c : E 0) (i : ℤ) : Prop :=
  ∃ (hs : ∀ u ∈ O, D.R (u, s u) = (u, s u)) (hc : c ∈ O), ∀ o : O, (D.bundle o).HasGermIndex (D.sec hs) (ULift.up ⟨c, hc⟩) i

/-- **Invariance under a change of the fibres.** -/
theorem IsFibIso.hasIndexAt {D₂ : RetractBundle E F' C O} {A : E 0 → F 0 →L[ℝ] F' 0} {B : E 0 → F' 0 →L[ℝ] F 0} (hi : D.IsFibIso D₂ A B) {s : E 0 → F 0} (hs : ∀ u ∈ O, D.R (u, s u) = (u, s u)) {c : E 0}
    (h : D₂.HasIndexAt (fun u => A u (s u)) c i) : D.HasIndexAt s c i := by
  obtain ⟨hs', hc, h⟩ := h
  refine ⟨hs, hc, fun o => ?_⟩
  obtain ⟨M, m1, -, -, m4⟩ := hi o
  have hM : IsFibRead D D₂ id A M univ := fun k _ => m1 k
  let L := m4.toLocalIso (fibLin_of_isFibRead hM)
  refine L.hasGermIndex (g2c_eqOn_of_comm L (fun _ => rfl) fun x _ => ?_) (fun _ => rfl) (mem_univ _) (h o)
  exact ULift.ext _ _ (Subtype.ext (m1 (D.sec hs x)))

/-- **Invariance under a local isomorphism over a change of the base.** -/
theorem IsLocIsoOver.hasIndexAt {D₂ : RetractBundle E' F C' O'} {g : E' 0 → E 0} {V : Set (E 0)} (hi : D₂.IsLocIsoOver D g V) {s : E 0 → F 0} (hs : ∀ u ∈ O, D.R (u, s u) = (u, s u)) {c : E' 0}
    (hc₀ : g c ∈ O) (h : D₂.HasIndexAt (fun p => s (g p)) c i) : D.HasIndexAt s (g c) i := by
  obtain ⟨hs', hc, h⟩ := h
  refine ⟨hs, hc₀, fun o₀ => ?_⟩
  obtain ⟨τ, Θ, t1, t2, t3⟩ := hi ⟨c, hc⟩ o₀
  have hM : IsFibRead D₂ D τ (fun _ => ContinuousLinearMap.id ℝ (F 0)) Θ univ := fun k _ => by rw [t2 k, t1]; rfl
  let L := t3.toLocalIso (fibLin_of_isFibRead hM)
  let x : ULift.{1} O' := ULift.up ⟨c, hc⟩
  have hx : L.ϕ x = ULift.up ⟨g c, hc₀⟩ := ULift.ext _ _ (Subtype.ext (t1 x))
  have hcm : ∀ x ∈ (univ : Set (ULift.{1} O')), L.Φ (D₂.sec hs' x) = D.sec hs (L.ϕ x) := fun x _ => by
    refine ULift.ext _ _ (Subtype.ext ((t2 _).trans ?_))
    change (g x.down.1, s (g x.down.1)) = ((τ x).down.1, s (τ x).down.1)
    rw [t1]
  have h1 := g2c_comm_symm L (fun _ => rfl) hcm
  have hV := L.base.mapsTo (mem_univ x)
  have h2 : L.symm.ϕ (L.ϕ x) = x := L.base.left_inv x (mem_univ _)
  rw [← hx]
  refine L.symm.hasGermIndex (g2c_eqOn_of_comm L.symm (fun _ => rfl) h1) (fun _ => rfl) hV ?_
  rw [h2]
  exact h ⟨c, hc⟩

end Iso

end RetractBundle

namespace Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord RetractBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}
  {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W W₀ : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} {i : ℤ}

/-! ## 2. The change of the target -/

/-- **The index does not change under the change `Θ` of the target.** -/
theorem GaugeOps.hasConjIndex (G : GaugeOps Fc) {S : ℝ} {Ct U : Set ((KSrc X 𝒜 h) 0)} {c : (KSrc X 𝒜 h) 0} (hW : IsOpen W) (hS : Fc.s₀ + 3 ≤ S) (hd : ∀ p ∈ W ∩ kquad X 𝒜 h, GaugeDom C S p)
    (hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) Ct U) (h0 : (0 : (KSrc X 𝒜 h) 0) ∈ U)
    (hc : c ∈ (KSrc X 𝒜 h).smooth) (hm : MapsTo (fun v => c + v) U (W ∩ kquad X 𝒜 h)) {s : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0}
    (hg : HasConjIndex (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U (fun v => G.tgtInv (c + v) 0 (f (c + v)) - s v) i) :
    HasConjIndex (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U (fun v => f (c + v) - G.tgt (c + v) 0 (s v)) i := by
  have hq := isRelOpen_kquad (X := X) (𝒜 := 𝒜) (h := h) hW
  have hd' : ∀ p ∈ W ∩ kquad X 𝒜 h, DomK C p := fun p hp => (hd p hp).1
  have ht := GaugeOps.isScSmooth_trans hU hc
  refine hg.family (T := fun v => G.tgt (c + v)) (T' := fun v => G.tgtInv (c + v)) hU h0 ((G.isSmoothFam_tgt hq hd').comp hq hU ht hm) ((G.isSmoothFam_tgtInv hq hd').comp hq hU ht hm)
    (fun v hv y => G.tgtInv_tgt hS (hd _ (hm hv)) y) (fun v hv y => G.tgt_tgtInv hS (hd _ (hm hv)) y) (fun v hv => ?_)
  rw [map_sub, G.tgtInv_tgt hS (hd _ (hm hv))]

/-! ## 3. The Cauchy–Riemann section -/

/-- **The index of the Cauchy–Riemann section at the centre, in the coordinates by sections**; the hypotheses are those of `IsFilledSection.isScFredholmGermTame_hat`. -/
theorem IsFilledSection.hasIndexAt_hat (hf : IsFilledSection Fc D f W s₂) (G : GaugeOps Fc) (hW₀ : IsOpen W₀) (hcW₀ : kcen X 𝒜 h ∈ W₀)
    {s₁ : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl).shift 0} (hs₁ : IsScSmooth (E := KSrc X 𝒜 h) (F := ((mapBundle 𝒜 h).sp 2 le_rfl).shift) ({v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h) s₁)
    (h01 : ((mapBundle 𝒜 h).sp 2 le_rfl).toBase 1 (s₁ 0) = f (kcen X 𝒜 h))
    (hg : HasConjIndex (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h)
      (fun v => G.tgtInv (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h + v)) - ((mapBundle 𝒜 h).sp 2 le_rfl).toBase 1 (s₁ v)) i)
    {V O : Set ((KSrc X 𝒜 h) 0)} (hV : IsOpen V) (hO : O = V ∩ kquad X 𝒜 h ∩ C.kcore) (hc : kcen X 𝒜 h ∈ O) (𝓜 : RetractBundle (KSrc X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl) (kquad X 𝒜 h) O)
    (hfib : ∀ (p : O) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0), η ∈ 𝓜.fib p ↔
      ∀ i, hatPar (C.fwd (inclK p.1)).1 i ≠ 0 → HatEq X.β (hatPar (C.fwd (inclK p.1)).1 i) (side C i true η) (side C i false η))
    (hs : ∀ u ∈ O, 𝓜.R (u, Fc.A (C.fwd (inclK u)) (D.s (C.fwd (inclK u)))) = (u, Fc.A (C.fwd (inclK u)) (D.s (C.fwd (inclK u))))) :
    𝓜.HasIndexAt (fun p => Fc.A (C.fwd (inclK p)) (D.s (C.fwd (inclK p)))) (kcen X 𝒜 h) i := by
  obtain ⟨W₁, a1, a2, a3⟩ := exists_gaugeDom C (Fc.s₀ + 3)
  obtain ⟨W₂, b1, b2, b3, b4⟩ := hf.exists_mem_kcore
  have hcV : kcen X 𝒜 h ∈ V := by rw [hO] at hc; exact hc.1.1
  have hW₃ := hW₀.inter a1
  obtain ⟨r, Wr, r1, r2, r3, r4, r5, -, r7, r8, -⟩ := exists_retraction_fix (C := C) (((hW₃.inter b2).inter hV).mem_nhds ⟨⟨⟨hcW₀, a2⟩, b3⟩, hcV⟩)
  have hrO : r.retract ⊆ O := fun p hp => by
    rw [r8, r2] at hp
    rw [hO]; exact ⟨⟨(r4 hp.1.1).2, hp.1.2⟩, hp.2⟩
  have hrU : r.U ∩ O ⊆ r.retract := fun p hp => by
    rw [r8]; have h1 := hp.2; rw [hO] at h1; exact ⟨hp.1, h1.2⟩
  have hU : (trRetr r kcen_mem_smooth kcen_add_mem).U ⊆ {v | kcen X 𝒜 h + v ∈ W₀ ∩ W₁} ∩ kquad X 𝒜 h := fun v hv => by
    have h1 : kcen X 𝒜 h + v ∈ r.U := hv
    rw [r2] at h1
    exact ⟨(r4 h1.1).1.1, (kcen_add_mem v).1 h1.2⟩
  have h0 := zero_mem_trRetr r kcen_mem_smooth kcen_add_mem r7
  have hr0 := (trRetr r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen
  -- the conjugation
  obtain ⟨q1, q2⟩ := GaugeOps.isRelOpen_kcen (X := X) (𝒜 := 𝒜) (h := h) hW₀
  obtain ⟨q3, q4⟩ := GaugeOps.isRelOpen_kcen (X := X) (𝒜 := 𝒜) (h := h) hW₃
  have hz : ∀ {S : Set ((KSrc X 𝒜 h) 0)}, kcen X 𝒜 h ∈ S → (0 : (KSrc X 𝒜 h) 0) ∈ {v | kcen X 𝒜 h + v ∈ S} ∩ kquad X 𝒜 h := fun hS => ⟨(congrArg (· ∈ _) (add_zero (kcen X 𝒜 h))).mpr hS, fun _ => le_rfl⟩
  have hd : ∀ p ∈ (W₀ ∩ W₁) ∩ kquad X 𝒜 h, GaugeDom C (Fc.s₀ + 3) p := fun p hp => a3 p ⟨hp.1.2, hp.2⟩
  have g1 := hg.of_subset q1 (hz hcW₀) q3 (fun v hv => ⟨hv.1.1, hv.2⟩) (hz ⟨hcW₀, a2⟩)
  have g2 := (G.hasConjIndex hW₃ le_rfl hd q3 (hz ⟨hcW₀, a2⟩) kcen_mem_smooth q4 g1).of_subset q3 (hz ⟨hcW₀, a2⟩) hr0 hU h0
  -- the sc⁺-section
  have hU' : (trRetr r kcen_mem_smooth kcen_add_mem).U ⊆ {v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h := fun v hv => ⟨(hU hv).1.1, (hU hv).2⟩
  have hs₂ := G.isScSmooth_tgt_one (c := kcen X 𝒜 h) hW₃ (fun p hp => (hd p hp).1) hr0 kcen_mem_smooth (fun v hv => q4 (hU hv)) (hs₁.of_subset hr0.isScDomain hU')
  have hcomm : ∀ v, ((mapBundle 𝒜 h).sp 2 le_rfl).toBase 1 (G.tgt (kcen X 𝒜 h + v) 1 (s₁ v)) = G.tgt (kcen X 𝒜 h + v) 0 (((mapBundle 𝒜 h).sp 2 le_rfl).toBase 1 (s₁ v)) := fun v => (G.tgt _).toBase_comm 1 (s₁ v)
  refine ⟨hs, hc, fun o₀ => 𝓜.hasGermIndex_of_filled r kcen_mem_smooth kcen_add_mem hrO r7 hrU o₀ hs (f := f) (hf.smooth.of_subset r.isScDomain fun p hp => ?_) (fun p hp => ?_) (fun p hp e => ?_)
    (scDeriv_kfix_injective r r1 r2 r5 r8 r7) (fun ξ => ?_) hs₂ ?_ ?_ (fun p hp => ?_)⟩
  · rw [r2] at hp; exact ⟨b1 (r4 hp.1).1.2, hp.2⟩
  · rw [r8, r2] at hp; exact hf.eq_sec p ⟨b1 (r4 hp.1.1).1.2, hp.2⟩
  · have h1 : r p ∈ O := hrO (r.apply_mem_retract hp)
    have h2 : f p ∈ 𝓜.fib ⟨r p, h1⟩ := by have h3 := 𝓜.gam_mem' h1 (f p); rwa [e] at h3
    have h3 := (hfib _ _).1 h2
    have hp' : p ∈ Wr ∩ kquad X 𝒜 h := by rw [← r2]; exact hp
    rw [r8]
    refine ⟨hp, b4 p ⟨(r4 hp'.1).1.2, hp'.2⟩ fun i hi => ?_⟩
    have h4 : hatPar (C.fwd (inclK (r p))).1 i = hatPar (C.fwd (inclK p)).1 i := by rw [hatPar_eq_aK, hatPar_eq_aK, r5 p]; exact (neckG_kfix p _).1
    have h5 := h3 i (by change hatPar (C.fwd (inclK (r p))).1 i ≠ 0; rw [h4]; exact hi)
    change HatEq X.β (hatPar (C.fwd (inclK (r p))).1 i) _ _ at h5
    rwa [h4] at h5
  · exact 𝓜.gam_fib (u := ⟨kcen X 𝒜 h, hc⟩) ((hfib _ _).2 fun i hi => absurd ((hatPar_eq_aK i _).trans (aK_kcen _)) hi)
  · rw [hcomm, add_zero, h01]; exact (G.tgt_kcen 0 _).1
  · simp only [hcomm]; exact g2
  · rw [hO] at hp; exact hp.1.2

/-- **The index of the Cauchy–Riemann section at the centre** (HWZ, Definitions 3.1.11 and 6.2.1; Fish–Hofer, §18.3), as a section of the strong bundle over the space `X.O` of the chart: if for a filled section `f` and `g = Θ' f` and
an sc⁺-section `s₁` with `s₁(0) = f(c)` the map `v ↦ g(c + v) - s₁(v)` is conjugate to a basic germ of index `i` near `0` in the partial quadrant `{r ≥ 0}`, then the index is `i`. -/
theorem IsFilledSection.hasGermIndex_model (hf : IsFilledSection Fc D f W s₂) (G : GaugeOps Fc) (hW₀ : IsOpen W₀) (hcW₀ : kcen X 𝒜 h ∈ W₀)
    {s₁ : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl).shift 0} (hs₁ : IsScSmooth (E := KSrc X 𝒜 h) (F := ((mapBundle 𝒜 h).sp 2 le_rfl).shift) ({v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h) s₁)
    (h01 : ((mapBundle 𝒜 h).sp 2 le_rfl).toBase 1 (s₁ 0) = f (kcen X 𝒜 h))
    (hg : HasConjIndex (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h)
      (fun v => G.tgtInv (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h + v)) - ((mapBundle 𝒜 h).sp 2 le_rfl).toBase 1 (s₁ v)) i) (o₀ : X.O) :
    (D.model.bundle o₀).HasGermIndex (D.model.sec D.model_sec) (ULift.up ⟨X.center, X.center_mem⟩) i := by
  obtain ⟨R, 𝒱, 𝓑, 𝓜, hO, -, -, r3, r4, -, -, -, v4, -, -, -, b2, b3, m1, m2, m3⟩ := C.exists_bundle_hat Fc D (Filter.univ_mem)
  obtain ⟨-, V, hV, eV⟩ := R.relOpen
  have h1 := hf.hasIndexAt_hat G hW₀ hcW₀ hs₁ h01 hg hV (by rw [r3, eV]) r4 𝓜 m1 m3.choose
  have h2 := m2.hasIndexAt b3.choose h1
  have h3 := b2.hasIndexAt D.model_sec (c := kcen X 𝒜 h) (by rw [v4]; exact X.center_mem) h2
  rw [v4] at h3
  obtain ⟨_, _, h4⟩ := h3
  exact h4 o₀

end Filler
end SFT
