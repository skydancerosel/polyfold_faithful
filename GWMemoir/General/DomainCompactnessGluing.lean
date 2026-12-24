import GWMemoir.General.BubbleTreeSphereGluing
import GWMemoir.General.DomainFamilyHolomorphic

/-!
# Recognition of a glued noded surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, pp. 13–15 and Theorem 2.2.  A
noded surface `Y` is isomorphic to the glued surface `S_c` if there is a map from `S° ⊆ S` onto `Y` which is
holomorphic and whose fibres are the classes of the gluing relation `z_x z_y = c`.

* `holMapAt_symm_homeomorph`: the inverse of a holomorphic homeomorphism is holomorphic.
* `exists_holChart_of_injOn`: an injective holomorphic map of an open subset of `ℂ` is the inverse of a
  holomorphic chart.
* **`exists_gluedIso`**: the recognition theorem.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X X' Y : NodalSurface m}

/-! ## 1. Injective holomorphic maps -/

/-- **The inverse of a holomorphic homeomorphism is holomorphic.** -/
theorem holMapAt_symm_homeomorph (F : X.S ≃ₜ X'.S) (h : ∀ x, HolMapAt X X' F x) (y : X'.S) :
    HolMapAt X' X F.symm y := by
  obtain ⟨x, rfl⟩ := F.surjective y
  obtain ⟨φ, ψ, hφ, hψ, hx, hs, ha⟩ := (h x).exists_read
  set e : OpenPartialHomeomorph ℂ ℂ := (φ.symm.trans F.toOpenPartialHomeomorph).trans ψ with he
  have hes : φ x ∈ e.source := by
    rw [he, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    refine ⟨⟨φ.map_source hx, trivial⟩, ?_⟩
    change F (φ.symm (φ x)) ∈ ψ.source
    rwa [φ.left_inv hx]
  have hea : AnalyticAt ℂ e (φ x) := ha
  have hne := areaQ_deriv_ne_zero hea (e.open_source.mem_nhds hes) e.injOn
  have hex : e (φ x) = ψ (F x) := by
    change ψ (F (φ.symm (φ x))) = _
    rw [φ.left_inv hx]
  have ht : ψ (F x) ∈ e.target := hex ▸ e.map_source hes
  have hsx : e.symm (ψ (F x)) = φ x := by rw [← hex, e.left_inv hes]
  have hsa : AnalyticAt ℂ e.symm (ψ (F x)) := by
    have h1 : ContDiffAt ℂ ⊤ e.symm (ψ (F x)) :=
      e.contDiffAt_symm_deriv (f₀' := deriv e (φ x)) hne ht
        (by rw [hsx]; exact hea.differentiableAt.hasDerivAt) (by rw [hsx]; exact hea.contDiffAt)
    refine (Complex.analyticAt_iff_eventually_differentiableAt).2 ?_
    have h2 := (h1.of_le (show (1 : WithTop ℕ∞) ≤ ⊤ from le_top)).eventually (by simp)
    exact h2.mono fun w hw => hw.differentiableAt (by simp)
  have hc : ContinuousAt (fun z => F.symm (ψ.symm z)) (ψ (F x)) :=
    F.symm.continuous.continuousAt.comp (ψ.continuousAt_symm (ψ.map_source hs))
  have hx' : F.symm (ψ.symm (ψ (F x))) = x := by rw [ψ.left_inv hs, F.symm_apply_apply]
  refine ⟨ψ, hψ, hs, hc, φ, hφ, by change F.symm (ψ.symm (ψ (F x))) ∈ _; rwa [hx'], ?_⟩
  exact hsa

/-- **An injective holomorphic map on an open set is the inverse of a holomorphic chart.** -/
theorem exists_holChart_of_injOn {g : ℂ → X.S} {O : Set ℂ} (hO : IsOpen O)
    (hg : ∀ z ∈ O, HolInto X g z) (hi : InjOn g O) :
    ∃ φ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X φ ∧ φ.target = O ∧ φ.source = g '' O ∧
      (∀ z, φ.symm z = g z) ∧ ∀ z ∈ O, φ (g z) = z := by
  have hc : ContinuousOn g O := fun z hz => (hg z hz).1.continuousWithinAt
  have hopen : ∀ U ⊆ O, IsOpen U → IsOpen (g '' U) := fun U hU hUo => by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo z hz
    have h1 := nhds_le_map_of_injOn (hg z (hU hz)) hr (hi.mono (hrU.trans hU))
    exact h1 (mem_of_superset (image_mem_map (hUo.mem_nhds hz)) subset_rfl)
  let ψ : OpenPartialHomeomorph ℂ X.S := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hi.toPartialEquiv g O) hc (by
      intro V hV
      obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
      have : (hi.toPartialEquiv g O).source.domRestrict (hi.toPartialEquiv g O) ''
          (Subtype.val ⁻¹' W) = g '' (O ∩ W) := by
        ext x
        constructor
        · rintro ⟨q, hq, rfl⟩; exact ⟨q, ⟨q.2, hq⟩, rfl⟩
        · rintro ⟨q, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨q, h1⟩, h2, rfl⟩
      rw [this]
      exact hopen _ inter_subset_left (hO.inter hW)) hO
  have hψ : ∀ z, ψ z = g z := fun z => rfl
  refine ⟨ψ.symm, ?_, rfl, rfl, fun z => hψ z, fun z hz => ψ.left_inv hz⟩
  -- holomorphic
  have hinv : ∀ y ∈ g '' O, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ ψ.symm y ∧ ∀ v,
      X.areaMD ψ.symm y (X.j.J y v) = Complex.I * X.areaMD ψ.symm y v := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hcz, κ, hκ, hzκ, ha⟩ := hg z hz
    set e : OpenPartialHomeomorph ℂ ℂ := ψ.trans κ with he
    have hes : z ∈ e.source := by
      rw [he, OpenPartialHomeomorph.trans_source]; exact ⟨hz, hzκ⟩
    have hea : AnalyticAt ℂ e z := ha
    have hne' := areaQ_deriv_ne_zero hea (e.open_source.mem_nhds hes) e.injOn
    have ht : κ (g z) ∈ e.target := e.map_source hes
    have hsx : e.symm (κ (g z)) = z := e.left_inv hes
    have hsC : ContDiffAt ℂ ∞ e.symm (κ (g z)) :=
      e.contDiffAt_symm_deriv (f₀' := deriv e z) hne' ht
        (by rw [hsx]; exact hea.differentiableAt.hasDerivAt) (by rw [hsx]; exact hea.contDiffAt)
    have hev : (fun y => e.symm (κ y)) =ᶠ[𝓝 (g z)] ψ.symm := by
      filter_upwards [κ.open_source.mem_nhds hzκ] with y hy
      change ψ.symm (κ.symm (κ y)) = _
      rw [κ.left_inv hy]
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ ψ.symm (g z) :=
      ((hsC.restrict_scalars ℝ).contMDiffAt.comp (g z) (hκ.smooth _ hzκ)).congr_of_eventuallyEq
        hev.symm
    refine ⟨h1, fun v => ?_⟩
    have h2 : HasFDerivAt e.symm ((fderiv ℂ e.symm (κ (g z))).restrictScalars ℝ) (κ (g z)) :=
      (hsC.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
    have h3 := h2.hasMFDerivAt.comp (g z) (hκ.mdiff hzκ).hasMFDerivAt
    have h4 := (h3.congr_of_eventuallyEq hev.symm).mfderiv
    have h5 : ∀ w, X.areaMD ψ.symm (g z) w =
        fderiv ℂ e.symm (κ (g z)) (X.areaMD κ (g z) w) := fun w =>
      congrArg (fun T : E2 →L[ℝ] ℂ => T w) h4
    rw [h5, h5, hκ.holo _ hzκ, ← smul_eq_mul, map_smul, smul_eq_mul]
  refine ⟨fun y hy => (hinv y hy).1, fun z hz => ?_, fun y hy => (hinv y hy).2⟩
  obtain ⟨hcz, κ, hκ, hzκ, ha⟩ := hg z hz
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (fun w => κ.symm (κ (g w))) z :=
    ContMDiffAt.comp z (hκ.smooth_symm _ (κ.map_source hzκ))
      (ha.contDiffAt.restrict_scalars ℝ).contMDiffAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hcz.eventually (κ.open_source.mem_nhds hzκ)] with w hw
  exact (κ.left_inv hw).symm

/-! ## 2. The recognition theorem -/

section Glued

variable {𝒟 : SmallDiskStructure X} {c : PlumbingPar X} {k : AlmostComplexStructure E2 X.S}
  (hk : 𝒟.AgreesOn k) {P : X.S → Y.S}

/-- A map of the glued surface is holomorphic if it is holomorphic on `S`. -/
lemma holMapAt_glued {f : 𝒟.Glued c → Y.S} {p : X.S} (hp : p ∈ 𝒟.dom c)
    (h : HolMapAt (withJ X k) Y (fun q => f (𝒟.proj c q)) p) :
    HolMapAt (𝒟.glueC c k hk) Y f (𝒟.proj c p) := by
  obtain ⟨φ, hφ, hx, hh⟩ := h
  obtain ⟨U, hU, hpU, hUd, hUi⟩ := GluingRel.exists_injOn (G := 𝒟.plumb c) hp
  set φ₁ := φ.restrOpen U hU with hφ₁
  have hφ₁h : P1soHolChart (withJ X k) φ₁ := SmallDiskStructure.P1soHolChart_restrOpen hφ hU
  have hs : φ₁.source = φ.source ∩ U := OpenPartialHomeomorph.restrOpen_source _ _ _
  have hd : φ₁.source ⊆ 𝒟.dom c := fun q hq => hUd (hs ▸ hq).2
  have hi : InjOn (𝒟.proj c) φ₁.source := hUi.mono fun q hq => (hs ▸ hq).2
  have hp₁ : p ∈ φ₁.source := hs ▸ ⟨hx, hpU⟩
  refine ⟨SmallDiskStructure.pushChart φ₁ hd hi, SmallDiskStructure.pushChart_hol hd hi hk hφ₁h, ?_, ?_⟩
  · rw [SmallDiskStructure.pushChart_source]; exact ⟨p, hp₁, rfl⟩
  · rw [SmallDiskStructure.pushChart_proj hd hi hp₁]
    exact hh

/-- **The recognition of a glued surface.**  Let `P : S° → Y` be holomorphic for the structure `k`, onto,
with the classes of the gluing relation as fibres, and compatible with the marked points and the nodal
pairs.  Then `P` induces an isomorphism of `S_c` with `Y`. -/
theorem exists_gluedIso (hol : ∀ p ∈ 𝒟.dom c, HolMapAt (withJ X k) Y P p)
    (surj : ∀ y, ∃ p ∈ 𝒟.dom c, P p = y)
    (fib : ∀ p ∈ 𝒟.dom c, ∀ q ∈ 𝒟.dom c, P p = P q ↔ p = q ∨ ∃ x, 𝒟.RelAt c x p q)
    (marked : ∀ i, P (X.marked i) = Y.marked i)
    (nodes : ∀ e, e ∈ Y.nodes ↔ ∃ x : nodalPts X, c.at' x = 0 ∧ e = s(P x.1, P (partner x).1)) :
    ∃ Φ : (𝒟.glueC c k hk).Iso Y, ∀ p ∈ 𝒟.dom c, Φ.φ (𝒟.proj c p) = P p := by
  have hrel : ∀ p q, (𝒟.plumb c).rel p q → P p = P q := fun p q hpq =>
    (fib p ((𝒟.plumb c).mem_dom hpq) q ((𝒟.plumb c).mem_dom_right hpq)).2 (Or.inr hpq)
  set f : 𝒟.Glued c → Y.S := (𝒟.plumb c).lift P with hf
  have hfp : ∀ p ∈ 𝒟.dom c, f (𝒟.proj c p) = P p := fun p hp =>
    GluingRel.lift_proj (G := 𝒟.plumb c) hrel hp
  have hhol : ∀ w, HolMapAt (𝒟.glueC c k hk) Y f w := fun w => by
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) w
    refine holMapAt_glued hk hp ?_
    obtain ⟨φ, hφ, hx, hh⟩ := hol p hp
    refine ⟨φ, hφ, hx, hh.congr ?_⟩
    have h1 : ContinuousAt φ.symm (φ p) := φ.continuousAt_symm (φ.map_source hx)
    have h3 : 𝒟.dom c ∈ 𝓝 (φ.symm (φ p)) := by
      rw [φ.left_inv hx]; exact (SmallDiskStructure.isOpen_dom (𝒟 := 𝒟) (c := c)).mem_nhds hp
    have h2 : ∀ᶠ z in 𝓝 (φ p), φ.symm z ∈ 𝒟.dom c := h1.eventually h3
    filter_upwards [h2] with z hz using (hfp _ hz).symm
  have hbij : Bijective f := by
    constructor
    · intro w w' hw
      obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) w
      obtain ⟨q, hq, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) w'
      have h1 : P p = P q := by rw [← hfp p hp, ← hfp q hq]; exact hw
      exact (SmallDiskStructure.proj_eq_iff hp hq).2 ((fib p hp q hq).1 h1)
    · intro y
      obtain ⟨p, hp, rfl⟩ := surj y
      exact ⟨𝒟.proj c p, hfp p hp⟩
  let F : 𝒟.Glued c ≃ₜ Y.S := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)
    (continuous_iff_continuousAt.2 fun w => (hhol w).continuousAt)
  have hF : ∀ w, F w = f w := fun w => rfl
  refine ⟨isoOfHol (X := 𝒟.glueC c k hk) F hhol
    (holMapAt_symm_homeomorph (X := 𝒟.glueC c k hk) F hhol) (fun i => ?_) ?_,
    fun p hp => hfp p hp⟩
  · exact (hfp _ (SmallDiskStructure.marked_mem_dom i)).trans (marked i)
  · ext e
    have hn : ∀ x : nodalPts X, c.at' x = 0 → f (𝒟.proj c x.1) = P x.1 := fun x h0 =>
      hfp _ ((SmallDiskStructure.nodal_mem_dom_iff x).2 h0)
    rw [nodes]
    constructor
    · rintro ⟨_, ⟨x, h0, rfl⟩, rfl⟩
      refine ⟨x, h0, ?_⟩
      change s(f _, f _) = _
      rw [hn x h0, hn _ (by rwa [c.at_partner])]
    · rintro ⟨x, h0, rfl⟩
      refine ⟨_, ⟨x, h0, rfl⟩, ?_⟩
      change s(f _, f _) = _
      rw [hn x h0, hn _ (by rwa [c.at_partner])]

end Glued

end GWMemoir.General
