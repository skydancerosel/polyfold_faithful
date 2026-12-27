import SFT.Filler.SectionGaugeOp

/-!
# The filled section after the change of the target

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.7 and 3.1.11.

The filled section `f` is read on the necks as `Θ_a (fillLvl)` (`IsFilledSection`). After the change of the target, `g(p) = Θ'(p) f(p)` is read as `fillLvl` (`IsReadSection`), which is the form used for the estimates.

* **`IsFilledSection.isReadSection`**: `IsReadSection` holds for `g = Θ' f` on a neighbourhood of the centre.
* **`exists_isReadSection`**: the change of the target and the section `g` for a given filled section, with the strong bundle isomorphism.
* **`GaugeOps.isConjugateToBasicGerm`**: near a point `c`, if `v ↦ g(c + v) - s(c + v)` is conjugate to a basic germ, then so is `v ↦ f(c + v) - Θ(c + v) s(c + v)`; `GaugeOps.isScSmooth_tgt_one`: `Θ s` is an sc⁺-section if `s` is; **`GaugeOps.isConjugateToBasicGerm_kcen`**: the case of the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient OrbitChart k_ne_zero)
open SFT.Orbit (vecE)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}
  {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

/-- A reading for `s ≥ s₂` is one for `s ≥ S ≥ s₂`. -/
lemma ReadsPair.mono {j : Pr X.B} {S : ℝ} (hS : s₂ ≤ S) {η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {δ' : ℕ → ℝ} {h0 : 0 ≤ δ' 0} {hmono : StrictMono δ'} {x : (pairSc 2 δ' h0 hmono (Option (Fin (finrank ℝ E)))) 0}
    (hr : ReadsPair C j s₂ η x) : ReadsPair C j S η x := fun hk g hg b s t hst => hr hk g hg b s t (hS.trans hst)

/-- **The filled section after the change of the target**: `g(p) = Θ'(p) f(p)` satisfies the conditions `IsReadSection`, on every neighbourhood `W' ⊆ W` of the centre with `W' ∩ {r ≥ 0} ⊆ GaugeDom S`, `S ≥ s₂`, `S ≥ s₀ + 3`. -/
theorem IsFilledSection.isReadSection (hf : IsFilledSection Fc D f W s₂) (G : GaugeOps Fc) {S : ℝ} (hS : Fc.s₀ + 3 ≤ S) (hS' : s₂ ≤ S) {W' : Set ((KSrc X 𝒜 h) 0)} (hO : IsOpen W') (hc : kcen X 𝒜 h ∈ W') (hW : W' ⊆ W)
    (hd : ∀ p ∈ W' ∩ kquad X 𝒜 h, GaugeDom C S p) : IsReadSection Fc D (fun p => G.tgtInv p 0 (f p)) W' S where
  isOpen := hO
  cen_mem := hc
  smooth := (G.isSmoothFam_tgtInv (isRelOpen_kquad hO) fun p hp => (hd p hp).1).section_zero (isRelOpen_kquad hO) (hf.smooth.of_subset (isRelOpen_kquad hO).isScDomain (inter_subset_inter_left _ hW))
  eq_core p hp y hy hc := by
    refine (G.evM_tgtInv (hd p hp).1 _ hy fun j b z _ e ha => ?_).trans (hf.eq_core p ⟨hW hp.1, hp.2⟩ y hy hc)
    obtain ⟨i, b', h1, h2⟩ := exists_side (C := C) j b
    rw [← h2 p] at ha ⊢
    exact hc i b' z (e.trans (h1 z).symm) ha
  iface z := by
    obtain ⟨P, γ, c, A, hA, i1, i2, i3, i4, i5, h1⟩ := hf.iface z
    refine ⟨P, γ, c, A, hA, i1, i2, i3, i4, i5, fun p₀ p hp v hv => ?_⟩
    have h2 := (h1 p₀ p ⟨hW hp.1, hp.2⟩ v hv).mono hS'
    have hT : perOf X.B z.1.1 = P.1.T := by rw [perOf, i1]; rfl
    have h3 := (hd p hp).1.2 (.inl z)
    have h4 : vIf C z p ∈ corePar P.1.T := by have h5 : vIf C z p ∈ corePar (perOf X.B z.1.1) := h3.1; rwa [hT] at h5
    have hv' : cenPar p₀ v = vIf C z p := hv
    have h5 : v ∈ (c.neck γ.2 hA (k_ne_zero P.1) P.1.T p₀).D ∩ (c.neck γ.2 hA (k_ne_zero P.1) P.1.T p₀).C := by
      refine ⟨?_, ?_⟩
      · change cenPar p₀ v ∈ corePar _
        rw [hv']; exact h4
      · change 0 ≤ (cenPar p₀ v).1
        rw [hv']; exact hp.2 _
    have h6 : (c.neck γ.2 hA (k_ne_zero P.1) P.1.T p₀).a v = aK C (.inl z) p := by
      change coreGl P.1.T (cenPar p₀ v) = coreGl (perOf X.B z.1.1) (vIf C z p)
      rw [hv', hT]
    rw [fillLvlH_eq _ _ _ _ _ _ _ _ _ h5, h6] at h2
    exact G.readsPair_tgtInv hS (hd p hp) h2
  node e := by
    obtain ⟨A, hA, i1, i2, h1⟩ := hf.node e
    refine ⟨A, hA, i1, i2, fun p hp => ?_⟩
    have h2 := (h1 p ⟨hW hp.1, hp.2⟩).mono hS'
    have h5 : vNd C e p ∈ (nodeVarNeck hA 0).D ∩ (nodeVarNeck hA 0).C := ⟨mem_ball_zero_iff.2 ((hd p hp).1.2 (.inr e)), mem_univ _⟩
    change ReadsPair C (.inr e) S _ (fillLvlH _ _ _ _ _ _ _ _ _ (vNd C e p) _) at h2
    rw [fillLvlH_eq _ _ _ _ _ _ _ _ _ h5] at h2
    exact G.readsPair_tgtInv hS (hd p hp) h2

/-- **The change of the target for a filled section**: there are a neighbourhood `W' ⊆ W` of the centre and `S`, such that `(p, η) ↦ (p, Θ(p) η)` is a strong bundle isomorphism over `W' ∩ {r ≥ 0}`, and `Θ' f` satisfies `IsReadSection` there. -/
theorem exists_isReadSection (hf : IsFilledSection Fc D f W s₂) (G : GaugeOps Fc) : ∃ W' ⊆ W, ∃ S, Fc.s₀ + 3 ≤ S ∧ (∀ p ∈ W' ∩ kquad X 𝒜 h, GaugeDom C S p) ∧ IsReadSection Fc D (fun p => G.tgtInv p 0 (f p)) W' S ∧
    IsStrongBundleIso (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (E' := KSrc X 𝒜 h) (F' := (mapBundle 𝒜 h).sp 2 le_rfl) (W' ∩ kquad X 𝒜 h) (W' ∩ kquad X 𝒜 h)
      (fun q => (q.1, G.tgt q.1 0 q.2)) fun q => (q.1, G.tgtInv q.1 0 q.2) := by
  obtain ⟨W₁, w1, w2, w3⟩ := exists_gaugeDom C (max (Fc.s₀ + 3) s₂)
  have hd : ∀ p ∈ W ∩ W₁ ∩ kquad X 𝒜 h, GaugeDom C (max (Fc.s₀ + 3) s₂) p := fun p hp => w3 p ⟨hp.1.2, hp.2⟩
  have hO := hf.isOpen.inter w1
  exact ⟨W ∩ W₁, inter_subset_left, _, le_max_left _ _, hd, hf.isReadSection G (le_max_left _ _) (le_max_right _ _) hO ⟨hf.cen_mem, w2⟩ inter_subset_left hd, G.isStrongBundleIso_tgt (isRelOpen_kquad hO) (le_max_left _ _) hd⟩

/-! ## Conjugation to a basic germ -/

namespace GaugeOps

variable (G : GaugeOps Fc) {S : ℝ} {Ct U : Set ((KSrc X 𝒜 h) 0)} {c : (KSrc X 𝒜 h) 0}

/-- The translation by a smooth point is sc-smooth. -/
lemma isScSmooth_trans (hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) Ct U) (hc : c ∈ (KSrc X 𝒜 h).smooth) : IsScSmooth (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) U fun v => c + v :=
  (isScSmooth_const_of_mem_smooth hU.isScDomain hc).add hU.isScDomain ((ScOperator.id _).isScSmooth hU.isScDomain)

/-- `Θ(c + v) s(v)` is an sc⁺-section if `s` is. -/
theorem isScSmooth_tgt_one (hW : IsOpen W) (hd : ∀ p ∈ W ∩ kquad X 𝒜 h, DomK C p) (hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) Ct U) (hc : c ∈ (KSrc X 𝒜 h).smooth) (hm : MapsTo (fun v => c + v) U (W ∩ kquad X 𝒜 h))
    {s : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl).shift 0} (hs : IsScSmooth (E := KSrc X 𝒜 h) (F := ((mapBundle 𝒜 h).sp 2 le_rfl).shift) U s) :
    IsScSmooth (E := KSrc X 𝒜 h) (F := ((mapBundle 𝒜 h).sp 2 le_rfl).shift) U fun v => G.tgt (c + v) 1 (s v) :=
  ((G.isSmoothFam_tgt (isRelOpen_kquad hW) hd).comp (isRelOpen_kquad hW) hU (isScSmooth_trans hU hc) hm).section_one hU hs

/-- **The conjugation to a basic germ may be proved after the change of the target.** Let `c` be a smooth point and `U` a neighbourhood of `0` in a partial quadrant with `c + U ⊆ W ∩ {r ≥ 0}`. If `v ↦ Θ'(c + v) f(c + v) - s(v)` is
conjugate to a basic germ, then so is `v ↦ f(c + v) - Θ(c + v) s(v)`. -/
theorem isConjugateToBasicGerm (hW : IsOpen W) (hS : Fc.s₀ + 3 ≤ S) (hd : ∀ p ∈ W ∩ kquad X 𝒜 h, GaugeDom C S p) (hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) Ct U) (h0 : (0 : (KSrc X 𝒜 h) 0) ∈ U)
    (hc : c ∈ (KSrc X 𝒜 h).smooth) (hm : MapsTo (fun v => c + v) U (W ∩ kquad X 𝒜 h)) {s : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0}
    (hg : IsConjugateToBasicGerm (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U fun v => G.tgtInv (c + v) 0 (f (c + v)) - s v) :
    IsConjugateToBasicGerm (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U fun v => f (c + v) - G.tgt (c + v) 0 (s v) := by
  have hq := isRelOpen_kquad (X := X) (𝒜 := 𝒜) (h := h) hW
  have hd' : ∀ p ∈ W ∩ kquad X 𝒜 h, DomK C p := fun p hp => (hd p hp).1
  have ht := isScSmooth_trans hU hc
  refine isConjugateToBasicGerm_family (T := fun v => G.tgt (c + v)) (T' := fun v => G.tgtInv (c + v)) hU h0 ((G.isSmoothFam_tgt hq hd').comp hq hU ht hm) ((G.isSmoothFam_tgtInv hq hd').comp hq hU ht hm)
    (fun v hv y => G.tgtInv_tgt hS (hd _ (hm hv)) y) (fun v hv y => G.tgt_tgtInv hS (hd _ (hm hv)) y) (fun v hv => ?_) hg
  rw [map_sub, G.tgtInv_tgt hS (hd _ (hm hv))]

/-- The neighbourhood of `0` in `{r ≥ 0}` which corresponds to a neighbourhood `W` of the centre. -/
lemma isRelOpen_kcen (hW : IsOpen W) : IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) ({v | kcen X 𝒜 h + v ∈ W} ∩ kquad X 𝒜 h) ∧ MapsTo (fun v => kcen X 𝒜 h + v) ({v | kcen X 𝒜 h + v ∈ W} ∩ kquad X 𝒜 h) (W ∩ kquad X 𝒜 h) := by
  refine ⟨isRelOpen_kquad (hW.preimage (continuous_const.add continuous_id)), fun v hv => ⟨hv.1, fun m => ?_⟩⟩
  have h1 : (kcen X 𝒜 h + v).1.1 m = 0 + v.1.1 m := rfl
  rw [h1, zero_add]; exact hv.2 m

/-- At the centre the target is not changed. -/
lemma tgt_kcen (m : ℕ) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) m) : G.tgt (kcen X 𝒜 h) m η = η ∧ G.tgtInv (kcen X 𝒜 h) m η = η := G.tgt_of_zero (fun j => aK_kcen j) m η

/-- **At the centre**, if it is a smooth point: let `g = Θ' f`, so that `g = f` at the centre `c`. If `v ↦ g(c + v) - g(c)` is conjugate to a basic germ, then so is `v ↦ f(c + v) - Θ(c + v) f(c)`. If `f(c)` is a smooth point,
the second term is an sc⁺-section (`isScSmooth_tgt_one`) with the value `f(c)` at `v = 0`. -/
theorem isConjugateToBasicGerm_kcen (hW : IsOpen W) (hcW : kcen X 𝒜 h ∈ W) (hS : Fc.s₀ + 3 ≤ S) (hd : ∀ p ∈ W ∩ kquad X 𝒜 h, GaugeDom C S p) (hc : kcen X 𝒜 h ∈ (KSrc X 𝒜 h).smooth)
    (hg : IsConjugateToBasicGerm (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W} ∩ kquad X 𝒜 h)
      fun v => G.tgtInv (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h + v)) - G.tgtInv (kcen X 𝒜 h) 0 (f (kcen X 𝒜 h))) :
    IsConjugateToBasicGerm (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W} ∩ kquad X 𝒜 h) fun v => f (kcen X 𝒜 h + v) - G.tgt (kcen X 𝒜 h + v) 0 (f (kcen X 𝒜 h)) := by
  obtain ⟨h1, h2⟩ := isRelOpen_kcen (X := X) (𝒜 := 𝒜) (h := h) hW
  rw [(G.tgt_kcen 0 _).2] at hg
  exact G.isConjugateToBasicGerm hW hS hd h1 ⟨by change kcen X 𝒜 h + 0 ∈ W; rw [add_zero]; exact hcW, fun _ => le_rfl⟩ hc h2 hg

end GaugeOps

end SFT.Filler
