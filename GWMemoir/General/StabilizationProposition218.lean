import GWMemoir.General.ForgetfulMap
import GWMemoir.General.DomainFamilyUniformizing
import GWMemoir.General.StabilizationComplexLinearity
import GWMemoir.General.StabilizationMapFamily
import GWMemoir.General.StableCurvesTopology

/-!
# Proposition 2.18 and Lemma 2.17

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 2.1, pp. 24-25.

The map `forget_ℓ` forgets the marked point with the label `ℓ` and removes the unstable component, if there is one.  In the
memoir Proposition 2.18, that this map is holomorphic, is quoted from the classical theory; here it is deduced from the
properties of the uniformizing families.  By the existence of the stabilization in families the map is represented by a smooth germ
`o ↦ μ(o)` between the parameters.  The parameters at which all the nodes are glued are dense.  At such a parameter the surface has one
component, which remains stable, so `μ` comes together with a family of isomorphisms, and the derivative of `μ` is complex linear by
the complex linearity of the partial Kodaira differentials.  By continuity the derivative is complex linear at all parameters near the
given one, so `μ` is holomorphic.

The families are short, `F.Short .logarithmic`: the gluing parameters are smaller than `1/4`.  This is the condition under which the
universal property is available for the logarithmic gluing profile, and the families of Theorem 2.13 used in the proof of
Lemma 2.17 satisfy it.

## Main results

* `contDiffAt_complex_of_fderiv_smul_I`: a smooth map with complex linear derivatives is holomorphic.
* `IsContraction.isStable_of_single`, **`forgets_mk_iff`**: `forget_ℓ` and the stabilization.
* **`exists_forgets`**, **`forgets_unique`**: `forget_ℓ` is defined, and it has one value.
* `exists_forgets_germ`: `forget_ℓ` is represented by smooth germs.
* `exists_eraseSet_germ`: the universal property for the surfaces without some of the marked points.
* `exists_fderiv_smul_I_near`: near every parameter there are parameters at which the derivative is complex linear.
* **`exists_forgets_holomorphic`**: `forget_ℓ` is represented by holomorphic germs.
* **`Proposition_2_18`**, **`proposition_2_18`**: Proposition 2.18 for short families.
* **`lemma_2_17_smooth`**: Lemma 2.17, without further hypotheses.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure LocalFamily MarkedSurface

variable {L : Type}

/-! ## 1. A criterion for holomorphic maps -/

section Complex

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- **A smooth map with complex linear derivatives is holomorphic.** -/
theorem contDiffAt_complex_of_fderiv_smul_I {f : E → G} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (h : ∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ f y (I • v) = I • fderiv ℝ f y v) : ContDiffAt ℂ ∞ f x := by
  classical
  refine contDiffAt_infty.2 fun n => ?_
  induction n generalizing f with
  | zero =>
    obtain ⟨u, hu, h1⟩ := (contDiffAt_zero (𝕜 := ℝ)).1 (hf.of_le (m := 0) (by simp))
    exact contDiffAt_zero.2 ⟨u, hu, h1⟩
  | succ n ih =>
    let D : E → E →L[ℂ] G := fun y => if hy : ∀ v, fderiv ℝ f y (I • v) = I • fderiv ℝ f y v then
      ⟨{ toFun := fderiv ℝ f y
         map_add' := map_add _
         map_smul' := fun c v => by
          have e : c • v = c.re • v + c.im • (I • v) := by
            conv_lhs => rw [← re_add_im c]
            rw [add_smul, mul_smul]; rfl
          change fderiv ℝ f y (c • v) = c • fderiv ℝ f y v
          rw [e, map_add, map_smul, map_smul, hy]
          conv_rhs => rw [← re_add_im c, add_smul, mul_smul]
          rfl }, (fderiv ℝ f y).cont⟩ else 0
    have hD : ∀ᶠ y in 𝓝 x, ∀ v, D y v = fderiv ℝ f y v := h.mono fun y hy v => by
      simp only [D, dif_pos hy]; rfl
    have hdiff : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := (hf.of_le (m := 2) (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eventually (by simp)
    refine contDiffAt_succ_iff_hasFDerivAt.2 ⟨D, ⟨_, hD.and hdiff, fun y hy => ?_⟩, ?_⟩
    · refine hasFDerivAt_of_restrictScalars ℝ ((hy.2.differentiableAt (by simp)).hasFDerivAt) ?_
      exact ContinuousLinearMap.ext fun v => hy.1 v
    · have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
      have key : ∀ v, ContDiffAt ℂ n (fun y => fderiv ℝ f y v) x := fun v => by
        refine ih (hfd.clm_apply contDiffAt_const) ?_
        filter_upwards [hdiff, h.eventually_nhds] with y hy hy' u
        have hd : DifferentiableAt ℝ (fderiv ℝ f) y := (hy.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
        have hsym : ∀ v w, fderiv ℝ (fderiv ℝ f) y v w = fderiv ℝ (fderiv ℝ f) y w v := fun v w =>
          (hy.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])).eq v w
        have e1 : ∀ w u, fderiv ℝ (fun y => fderiv ℝ f y w) y u = fderiv ℝ (fderiv ℝ f) y u w := fun w u =>
          congrArg (fun T : E →L[ℝ] G => T u) (hd.hasFDerivAt.clm_apply (hasFDerivAt_const w y)).fderiv |>.trans (by simp)
        have e2 : ∀ w v, fderiv ℝ (fderiv ℝ f) y w (I • v) = I • fderiv ℝ (fderiv ℝ f) y w v := fun w v => by
          rw [← e1, ← e1]
          have h3 : (fun y => fderiv ℝ f y (I • v)) =ᶠ[𝓝 y] fun y => I • fderiv ℝ f y v := hy'.mono fun z hz => hz v
          rw [h3.fderiv_eq]
          have h4 : HasFDerivAt (fun y => fderiv ℝ f y v) (fderiv ℝ (fun y => fderiv ℝ f y v) y) y :=
            (hd.clm_apply (differentiableAt_const v)).hasFDerivAt
          exact congrArg (fun T : E →L[ℝ] G => T w) (h4.const_smul I).fderiv
        rw [e1, e1, hsym, e2, hsym]
      have hDc : ∀ v, ContDiffAt ℂ n (fun y => D y v) x := fun v => (key v).congr_of_eventuallyEq (hD.mono fun y hy => hy v)
      let d := Module.finrank ℂ E
      have hd : d = Module.finrank ℂ (Fin d → ℂ) := (Module.finrank_fin_fun ℂ).symm
      let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
      let e₂ := (e₁.arrowCongr (1 : G ≃L[ℂ] G)).trans (ContinuousLinearEquiv.piRing (Fin d))
      have h5 : ContDiffAt ℂ n (e₂ ∘ D) x := contDiffAt_pi.2 fun i => hDc _
      exact (e₂.comp_contDiffAt_iff).1 h5

end Complex

/-! ## 2. The map `forget_ℓ` -/

section Forget

/-- **The contraction after one marked point is forgotten is stable.** -/
theorem IsContraction.isStable_of_single {α β : MarkedSurface L} {l : L} {z : α.X.S} {C : Set α.X.S} {E : β.X.S → α.X.S}
    (h : IsContraction (α.eraseSet {l}) β C E) (hα : α.Admissible) (hst : α.IsStable) (hz : α.P l = {z}) : β.IsStable := by
  have hα' := hα.eraseSet {l}
  obtain ⟨y, Φ, h1, h2⟩ := h.exists_attach hα'
  refine (isStable_of_attachMarked hα hst hz h2 Φ ?_).2
  -- the point `z` lies on the component
  have hzC : z ∈ C := by
    by_contra hcon
    obtain ⟨x, rfl⟩ := h.comp
    refine hasStableComponents_of_isStable hα hst x ?_
    have hx := h.unstable
    have e : (α.marks ∪ α.X.nodalPts) ∩ connectedComponent x =
        ((α.eraseSet {l}).marks ∪ α.X.nodalPts) ∩ connectedComponent x := by
      ext p
      constructor
      · rintro ⟨hp | hp, hpx⟩
        · obtain ⟨l', hl'⟩ := mem_iUnion.1 hp
          by_cases h : l' ∈ ({l} : Set L)
          · obtain rfl : l' = l := h
            rw [hz] at hl'
            obtain rfl : p = z := hl'
            exact absurd hpx hcon
          · exact ⟨Or.inl (mem_iUnion.2 ⟨l', mem_eraseSet.2 ⟨h, hl'⟩⟩), hpx⟩
        · exact ⟨Or.inr hp, hpx⟩
      · rintro ⟨hp | hp, hpx⟩
        · exact ⟨Or.inl (marks_eraseSet_subset hp), hpx⟩
        · exact ⟨Or.inr hp, hpx⟩
    change IsUnstableOn α.X α.marks (connectedComponent x)
    rw [IsUnstableOn, e]; exact hx
  obtain ⟨a, ha⟩ : ∃ a, Φ.φ a = z := Φ.φ.surjective z
  refine ⟨a, ?_, ha⟩
  rcases a with q | t
  · have h3 : z ∈ range E := ⟨q, (h1 q).symm.trans ha⟩
    exact absurd hzC ((Set.ext_iff.1 h.range_eq z).1 h3)
  · exact ⟨t, rfl⟩

/-- **`forget_ℓ` and the stabilization.** -/
theorem forgets_mk_iff {ℓ : L} {α γ : MarkedSurface L} {h : α.Admissible} {h' : α.IsStable} {k : γ.Admissible}
    {k' : γ.IsStable} : Forgets ℓ (Moduli.mk α h h') (Moduli.mk γ k k') ↔
      (∃ z, α.P ℓ = {z}) ∧ ∃ E, StabilizesTo (α.eraseSet {ℓ}) γ E := by
  constructor
  · rintro ⟨β, γ', j, j', i, i', e1, e2, ⟨z, hz⟩, h1⟩
    obtain ⟨φ⟩ := Moduli.mk_eq_iff.1 e1
    obtain ⟨ψ⟩ := Moduli.mk_eq_iff.1 e2
    refine ⟨⟨φ.symm.φ z, by rw [← φ.symm.2 ℓ, hz]; exact image_singleton⟩, ?_⟩
    have h2 : ∃ E, StabilizesTo (β.eraseSet {ℓ}) γ' E := by
      rw [← erase_eq_eraseSet]
      rcases h1 with ⟨⟨g⟩⟩ | ⟨C, E, hE⟩
      · exact ⟨_, .iso g.symm⟩
      · exact ⟨_, .step hE (.iso (MarkedSurface.Iso.refl _))⟩
    obtain ⟨E, hE⟩ := h2
    exact ⟨_, (hE.iso_left (φ.symm.eraseSet {ℓ})).iso_right ψ⟩
  · rintro ⟨⟨z, hz⟩, E, hE⟩
    cases hE with
    | iso g => exact ⟨α, γ, h, h', k, k', rfl, rfl, ⟨z, hz⟩, Or.inl (by rw [erase_eq_eraseSet]; exact ⟨g.symm⟩)⟩
    | @step _ β _ C E₁ E₂ h1 h2 =>
      have hβ := h1.isStable_of_single h h' hz
      have hβ' := h1.admissible (h.eraseSet {ℓ})
      obtain ⟨ψ, -, -⟩ := h2.existsUnique_iso (StabilizesTo.iso (MarkedSurface.Iso.refl β)) hβ' k' hβ (MarkedSurface.Iso.refl β)
      exact ⟨α, β, h, h', hβ', hβ, rfl, Moduli.mk_eq_iff.2 ⟨ψ⟩, ⟨z, hz⟩, Or.inr
        (by rw [erase_eq_eraseSet]; exact ⟨C, E₁, h1⟩)⟩

/-- **`forget_ℓ` is defined.** -/
theorem exists_forgets (ℓ : L) {α : MarkedSurface L} (h : α.Admissible) (h' : α.IsStable) (hz : ∃ z, α.P ℓ = {z})
    (h4 : 4 ≤ 2 * α.X.arithGenus + α.marks.ncard) : ∃ q', Forgets ℓ (Moduli.mk α h h') q' := by
  obtain ⟨z, hz⟩ := hz
  have h1 : α.marks.ncard ≤ (α.eraseSet {ℓ}).marks.ncard + 1 := by
    refine (ncard_le_ncard (t := insert z (α.eraseSet {ℓ}).marks) (fun p hp => ?_)
      ((h.eraseSet {ℓ}).finite.insert z)).trans (ncard_insert_le _ _)
    obtain ⟨l', hl'⟩ := mem_iUnion.1 hp
    by_cases h : l' ∈ ({ℓ} : Set L)
    · obtain rfl : l' = ℓ := h
      rw [hz] at hl'; exact Or.inl hl'
    · exact Or.inr (mem_iUnion.2 ⟨l', mem_eraseSet.2 ⟨h, hl'⟩⟩)
  obtain ⟨γ, E, e1, e2, e3⟩ := exists_stabilizesTo (h.eraseSet {ℓ}) (by
    change (3 : ℤ) ≤ 2 * α.X.arithGenus + _
    omega)
  exact ⟨Moduli.mk γ e2 e3, forgets_mk_iff.2 ⟨⟨z, hz⟩, E, e1⟩⟩

/-- **`forget_ℓ` has one value.** -/
theorem forgets_unique {ℓ : L} {q q' q'' : Moduli L} (h : Forgets ℓ q q') (h' : Forgets ℓ q q'') : q' = q'' := by
  obtain ⟨α, k, k', rfl⟩ := q.exists_rep
  obtain ⟨γ, i, i', rfl⟩ := q'.exists_rep
  obtain ⟨γ', j, j', rfl⟩ := q''.exists_rep
  obtain ⟨-, E, hE⟩ := forgets_mk_iff.1 h
  obtain ⟨-, E', hE'⟩ := forgets_mk_iff.1 h'
  obtain ⟨ψ, -, -⟩ := hE.existsUnique_iso hE' (k.eraseSet {ℓ}) i' j' (MarkedSurface.Iso.refl _)
  exact Moduli.mk_eq_iff.2 ⟨ψ⟩

end Forget

/-! ## 3. The smooth germs -/

section Germ

variable {κ : GluingProfile} {α β : MarkedSurface L} {F : LocalFamily α} {F' : LocalFamily β}

/-- **`forget_ℓ` is represented by a smooth germ `μ`** between short uniformizing families: near `o₀` the surface `α'_{μ(o)}` is the
stabilization of the surface `α_o` without the marked point with the label `ℓ`. -/
theorem exists_forgets_germ {ℓ : L} (h : IsUniformizing .logarithmic F) (h' : IsUniversalFamily .logarithmic F')
    (hs : F.Short .logarithmic) {o₀ : F.O} {o₀' : F'.O}
    (h0 : Forgets ℓ (F.cls _ h.adm h.stable o₀) (F'.cls _ h'.adm h'.stable o₀')) :
    ∃ μ : F.O → F'.O, μ o₀ = o₀' ∧ ∀ᶠ o in 𝓝 o₀, ContinuousAt μ o ∧
      (∃ m : F.Param → F'.Param, ContDiffAt ℝ ∞ m o.1 ∧ ∀ᶠ o' in 𝓝 o, (μ o').1 = m o'.1) ∧
      ∃ E, StabilizesTo ((F.surf .logarithmic o).eraseSet {ℓ}) (F'.surf .logarithmic (μ o)) E := by
  have hU := hasUniversalFamilies L .logarithmic
  obtain ⟨-, E, hE⟩ := forgets_mk_iff.1 h0
  have hα₁ := F.admissible h.adm .logarithmic o₀
  have hγ := F'.admissible h'.adm .logarithmic o₀'
  obtain ⟨F₁, hF₁⟩ := hU _ hα₁ (h.stable o₀)
  obtain ⟨T, f₁, a1, -, a2⟩ := exists_familyTransition h.adm hF₁.universal (hs o₀) (F₁.isoZero .logarithmic)
  -- the germ at the centre of the new family
  have hG : ∃ (γ : MarkedSurface L) (F₂ : LocalFamily γ), IsUniversalFamily .logarithmic F₂ ∧
      HasStabilizationGerm .logarithmic F₁ F₂ {ℓ} := by
    obtain ⟨β', γ', j, j', i, i', e1, e2, ⟨z, hz⟩, h1⟩ := h0
    obtain ⟨φ⟩ := Moduli.mk_eq_iff.1 (show Moduli.mk (F.surf .logarithmic o₀) hα₁ (h.stable o₀) = _ from e1)
    rcases h1 with ⟨⟨g⟩⟩ | ⟨C, E, hE⟩
    · have hst : ((F.surf .logarithmic o₀).eraseSet {ℓ}).IsStable := i'.of_iso
        ((φ.eraseSet {ℓ}).trans (by rw [← erase_eq_eraseSet]; exact g)).symm
      obtain ⟨F₂, hF₂⟩ := hU _ (hα₁.eraseSet {ℓ}) hst
      exact ⟨_, F₂, hF₂, hasStabilizationGerm_of_isStable hα₁ hF₂.universal⟩
    · obtain ⟨C, E, hE⟩ : ∃ C E, IsContraction (β'.eraseSet {ℓ}) γ' C E := by
        rw [← erase_eq_eraseSet]; exact ⟨C, E, hE⟩
      obtain ⟨y, Φ, -, -⟩ := hE.exists_attach (j.eraseSet {ℓ})
      obtain ⟨F₂, hF₂⟩ := hU _ i i'
      exact ⟨_, F₂, hF₂, hasStabilizationGerm_of_attach i i' (Φ.trans (φ.symm.eraseSet {ℓ})) hF₂.universal⟩
  obtain ⟨γ, F₂, hF₂, μ₁, E₁, b1, b2⟩ := hG
  obtain ⟨b3, b4, b5, -⟩ := b2.self_of_nhds
  obtain ⟨E₂, b5⟩ : ∃ E₂, StabilizesTo ((F₁.surf .logarithmic 0).eraseSet {ℓ}) (F₂.surf .logarithmic 0) E₂ := by
    rw [← b1]; exact ⟨_, b5⟩
  have hE₁ := b5.iso_left ((F₁.isoZero .logarithmic).symm.eraseSet {ℓ})
  obtain ⟨ψ, -, -⟩ := hE₁.existsUnique_iso hE (hα₁.eraseSet {ℓ}) (hF₂.stable 0) (h'.stable o₀') (MarkedSurface.Iso.refl _)
  obtain ⟨T', f₂, c1, -, c2⟩ := exists_familyTransition hF₂.adm h'.universal (hF₂.short 0) ψ
  have hT := a2.self_of_nhds.continuousAt
  have h1 : ContinuousAt μ₁ (T o₀) := by rw [a1]; exact b3
  refine ⟨fun o => T' (μ₁ (T o)), by beta_reduce; rw [a1, b1, c1], ?_⟩
  have hT0 : Tendsto T (𝓝 o₀) (𝓝 0) := by have := hT.tendsto; rwa [a1] at this
  have hμ0 : Tendsto μ₁ (𝓝 0) (𝓝 0) := by have := b3.tendsto; rwa [b1] at this
  filter_upwards [a2, hT0.eventually b2, (hμ0.comp hT0).eventually c2] with o d1 ⟨d2, ⟨m, d3, d4⟩, d5, _⟩ d6
  have hc := ContinuousAt.comp (g := μ₁) d2 d1.continuousAt
  refine ⟨ContinuousAt.comp (g := T') d6.continuousAt hc, ?_, ?_⟩
  · obtain ⟨m₁, e1, e2⟩ := d1.smooth
    obtain ⟨m₂, f1, f2⟩ := d6.smooth
    refine ⟨m₂ ∘ m ∘ m₁, ?_, ?_⟩
    · refine ContDiffAt.comp _ ?_ (ContDiffAt.comp _ ?_ e1)
      · change ContDiffAt ℝ ∞ m₂ (m (m₁ o.1))
        rw [← e2.self_of_nhds, ← d4.self_of_nhds]; exact f1
      · rw [← e2.self_of_nhds]; exact d3
    · filter_upwards [e2, d1.continuousAt.eventually d4, hc.eventually f2] with o' g1 g2 g3
      refine g3.trans ?_
      change m₂ (μ₁ (T o')).1 = m₂ (m (m₁ o'.1))
      rw [g2, g1]
  · obtain ⟨φ₁, -⟩ := d1.iso
    obtain ⟨φ₂, -⟩ := d6.iso
    exact ⟨_, (d5.iso_left (φ₁.symm.eraseSet {ℓ})).iso_right φ₂.symm⟩

/-! ## 4. The parameters at which all nodes are glued -/

/-- A surface `α_o` without gluing parameters `0` has no nodes. -/
lemma nodes_surf_eq_empty {o : F.O} (h0 : ∀ e, o.1.1 e ≠ 0) : (F.surf .logarithmic o).X.nodes = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
  induction p with
  | h a b =>
    obtain ⟨y, h1, -⟩ := (mem_nodalPts_glueC (F.agreesOn o)).1 (⟨_, hp, Sym2.mem_mk_left _ _⟩ : a ∈ nodalPts (F.surf .logarithmic o).X)
    exact h0 (nodeOf y) ((GluingProfile.logarithmic.par_val (F.a o) (nodeOf y)).symm.trans h1)

/-- The gluing parameters of a surface without nodes are not `0`. -/
lemma ne_zero_of_nodes_eq_empty {o : F.O} (h : (F.surf .logarithmic o).X.nodes = ∅) (e : α.X.nodes) : o.1.1 e ≠ 0 := by
  obtain ⟨y, rfl⟩ : ∃ y : nodalPts α.X, nodeOf y = e := by
    obtain ⟨e, he⟩ := e
    induction e with
    | h a b => exact ⟨⟨a, _, he, Sym2.mem_mk_left _ _⟩, Subtype.ext (eq_nodeOf he (Sym2.mem_mk_left _ _)).symm⟩
  intro he
  obtain ⟨p, hp, -⟩ := (mem_nodalPts_glueC (F.agreesOn o)).2
    ⟨y, (GluingProfile.logarithmic.par_val (F.a o) (nodeOf y)).trans he, rfl⟩
  have hp' : p ∈ (F.surf .logarithmic o).X.nodes := hp
  rw [h] at hp'; exact hp'

/-- **The stabilization of a surface without nodes** is isomorphic to the surface. -/
lemma MarkedSurface.StabilizesTo.nonempty_iso {α γ : MarkedSurface L} {E : γ.X.S → α.X.S} (h : StabilizesTo α γ E)
    (hα : α.Admissible) (hn : α.X.nodes = ∅) : Nonempty (MarkedSurface.Iso α γ) := by
  cases h with
  | iso g => exact ⟨g.symm⟩
  | step h _ =>
    have := (h.invariants hα).2.2.2
    rw [hn, ncard_empty] at this
    exact absurd this (Nat.not_lt_zero _)

/-- The parameters with all gluing parameters different from `0` are dense. -/
lemma dense_ne_zero : Dense {o : F.O | ∀ e, o.1.1 e ≠ 0} := by
  have h1 : Dense {x : F.Param | ∀ e, x.1 e ≠ 0} := by
    have h2 : Dense (Set.pi univ fun _ : α.X.nodes => ({0}ᶜ : Set ℂ)) := dense_pi univ fun _ _ => dense_compl_singleton 0
    have h3 : Dense ((Prod.fst : F.Param → _) ⁻¹' (Set.pi univ fun _ : α.X.nodes => ({0}ᶜ : Set ℂ))) :=
      h2.preimage isOpenMap_fst
    refine h3.mono ?_
    intro x hx e
    exact mem_pi.1 (mem_preimage.1 hx) e (mem_univ e)
  exact h1.preimage F.isOpen_O.isOpenMap_subtype_val

/-- **The universal property for the surfaces without some of the marked points.** -/
theorem exists_eraseSet_germ (hα : α.Admissible) (hu : ShortUniversalProperty κ F') {S : Set L} {o₀ : F.O}
    (hs : IsShort twoScale (F.c κ o₀)) {o₀' : F'.O} (ψ : MarkedSurface.Iso ((F.surf κ o₀).eraseSet S) (F'.surf κ o₀')) :
    ∃ (μ : F.O → F'.O) (f : ∀ o, F.𝒟.Glued (F.c κ o) → F'.𝒟.Glued (F'.c κ (μ o))), ∀ᶠ o in 𝓝 o₀,
      ContinuousAt μ o ∧ (∃ m : F.Param → F'.Param, ContDiffAt ℝ ∞ m o.1 ∧ ∀ᶠ o' in 𝓝 o, (μ o').1 = m o'.1) ∧
      (∃ φ : MarkedSurface.Iso ((F.surf κ o).eraseSet S) (F'.surf κ (μ o)), ∀ ζ, φ.φ ζ = f o ζ) ∧
      CoreSmoothAt F.𝒟 F'.𝒟 (Subtype.val : F.O → F.Param) (F.c κ) (fun o => F'.c κ (μ o)) f o := by
  have hβ := hα.eraseSet S
  have : Finite (α.eraseSet S).marks := hβ.finite
  let r : (α.eraseSet S).marks → α.marks := fun i => ⟨i.1, marks_eraseSet_subset i.2⟩
  let T : F.O → DomainPar (X' := α.X) F.𝒟 (α.eraseSet S).marks :=
    fun o => (F.a o, ⟨F.𝔡.j o.1.2, F.agreesOn o⟩, Subtype.val)
  have hT : ∀ o, SmoothVia (Subtype.val : F.O → F.Param) T o := fun o => by
    obtain ⟨τ, h1, h2⟩ := F.smoothVia o
    exact ⟨fun w => ((τ w).1, (τ w).2.1, fun i => (τ w).2.2 (r i)), ⟨h1.par, h1.cpx, fun i => h1.points (r i)⟩,
      h2.mono fun t ht => congrArg (fun s : DomainPar F.𝒟 α.marks =>
        ((s.1, s.2.1, fun i => s.2.2 (r i)) : DomainPar (X' := α.X) F.𝒟 (α.eraseSet S).marks)) ht⟩
  have hI : ∀ o, ∃ φ : MarkedSurface.Iso (domSurf κ (markLabel (α.eraseSet S)) (T o)) ((F.surf κ o).eraseSet S),
      ∀ ζ, φ.φ ζ = ζ := fun o => by
    refine ⟨⟨NodalSurface.Iso.refl _, fun l => ?_⟩, fun _ => rfl⟩
    change (fun ζ => ζ) '' (F.𝒟.proj (F.c κ o) '' (Subtype.val '' {i | markLabel (α.eraseSet S) i = l})) = _
    refine (image_id' _).trans ((congrArg (fun A : Set α.X.S => F.𝒟.proj (F.c κ o) '' A) (image_markLabel hβ l)).trans ?_)
    by_cases hl : l ∈ S
    · exact ((congrArg (fun A : Set α.X.S => F.𝒟.proj (F.c κ o) '' A) (eraseSet_P_of_mem hl)).trans (image_empty _)).trans
        (eraseSet_P_of_mem (α := F.surf κ o) hl).symm
    · exact (congrArg (fun A : Set α.X.S => F.𝒟.proj (F.c κ o) '' A) (eraseSet_P_of_notMem hl)).trans
        (eraseSet_P_of_notMem (α := F.surf κ o) hl).symm
  have hg : GoodPoints κ (T o₀) := by
    have h1 := F.goodPoints (κ := κ) hα o₀
    exact ⟨fun i => h1.mem_dom (r i), fun i => h1.not_nodal (r i), fun i j hij =>
      Subtype.ext (congrArg (fun x : α.marks => x.1) (h1.injective (a₁ := r i) (a₂ := r j) hij))⟩
  obtain ⟨φ₀, -⟩ := hI o₀
  obtain ⟨μ, f, -, _, h3⟩ := hu α.X F.𝒟 _ (markLabel (α.eraseSet S)) (T o₀) hg hs o₀' (φ₀.trans ψ)
  have hsc : ∀ o, ContinuousAt T o := fun o => (hT o).continuousAt continuousAt_subtype_val
  refine ⟨fun o => μ (T o), fun o => f (T o), ?_⟩
  filter_upwards [(hsc o₀).eventually h3] with o ho
  obtain ⟨a1, a2⟩ := ho.coreSmoothAt (hT o) continuousAt_subtype_val
  obtain ⟨φ, hφ⟩ := ho.iso
  obtain ⟨φ₁, hφ₁⟩ := hI o
  refine ⟨ContinuousAt.comp (g := μ) ho.continuousAt (hsc o), a1, ⟨φ₁.symm.trans φ, fun ζ => ?_⟩, a2⟩
  refine Eq.trans (congrArg φ.φ (?_ : φ₁.symm.φ ζ = ζ)) (hφ ζ)
  exact (hφ₁ _).symm.trans (φ₁.apply_symm_apply ζ)

/-- **Near every parameter there are parameters at which the derivative is complex linear.** -/
theorem exists_fderiv_smul_I_near (h : IsUniformizing .logarithmic F) (h' : IsUniformizing .logarithmic F')
    (hs : F.Short .logarithmic) (hs' : F'.Short .logarithmic) (hF : F.𝔡.IsComplex) (hF' : F'.𝔡.IsComplex) {S : Set L}
    {μ : F.O → F'.O} {U : Set F.O} (hU : IsOpen U) (hne : U.Nonempty) (hμ : ∀ o ∈ U, ContinuousAt μ o)
    {m : F.Param → F'.Param} (hm : ∀ o ∈ U, ContDiffAt ℝ ∞ m o.1 ∧ (μ o).1 = m o.1)
    (hst : ∀ o ∈ U, ∃ E, StabilizesTo ((F.surf .logarithmic o).eraseSet S) (F'.surf .logarithmic (μ o)) E) :
    ∃ o ∈ U, ∀ v, fderiv ℝ m o.1 (I • v) = I • fderiv ℝ m o.1 v := by
  -- a parameter at which all nodes are glued
  obtain ⟨o₁, h1U, h1⟩ := (dense_ne_zero (F := F)).inter_open_nonempty U hU hne
  have hiso : ∀ o ∈ U, (∀ e, o.1.1 e ≠ 0) →
      Nonempty (MarkedSurface.Iso ((F.surf .logarithmic o).eraseSet S) (F'.surf .logarithmic (μ o))) := fun o ho ho' => by
    obtain ⟨E, hE⟩ := hst o ho
    exact hE.nonempty_iso ((F.admissible h.adm _ o).eraseSet S) (nodes_surf_eq_empty ho')
  obtain ⟨ψ⟩ := hiso o₁ h1U h1
  obtain ⟨ν, f, hν⟩ := exists_eraseSet_germ h.adm (shortUniversalProperty_of_isUniformizing h' hs') (hs o₁) ψ
  have hopen : IsOpen {o : F.O | ∀ e, o.1.1 e ≠ 0} := by
    have : Finite α.X.nodes := α.X.finite_nodes
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun e => isOpen_compl_singleton.preimage
      ((continuous_apply e).comp (continuous_fst.comp continuous_subtype_val))
  obtain ⟨V, hV, hVo, h1V⟩ := eventually_nhds_iff.1 (hν.and ((hU.eventually_mem h1U).and (hopen.eventually_mem h1)))
  -- the two maps differ locally by automorphisms
  have hfin : Finite β.Aut := h'.stable_center
  have hbO : BaireSpace F.O := F.isOpen_O.baireSpace
  have hbV : BaireSpace V := hVo.baireSpace
  have hneV : Nonempty V := ⟨⟨o₁, h1V⟩⟩
  have hcV : ∀ {g : F.O → F'.O}, (∀ o ∈ V, ContinuousAt g o) → Continuous fun x : V => g x.1 := fun hg =>
    continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (hg x.1 x.2) continuousAt_subtype_val
  obtain ⟨g, x, hx⟩ := nonempty_interior_of_iUnion_of_closed (f := fun g : β.Aut => {x : V | μ x.1 = g • ν x.1})
    (fun g => isClosed_eq (hcV fun o ho => hμ o (hV o ho).2.1)
      ((F'.continuous_smul g).comp (hcV fun o ho => (hV o ho).1.1))) (by
      refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      obtain ⟨⟨-, -, ⟨φ, -⟩, -⟩, b1, b2⟩ := hV x.1 x.2
      obtain ⟨φ'⟩ := hiso x.1 b1 b2
      obtain ⟨g, hg, -⟩ := h'.iso _ _ (φ.symm.trans φ')
      exact ⟨g, hg⟩)
  obtain ⟨⟨c1, ⟨m₁, c2, c3⟩, ⟨φ, hφ⟩, c4⟩, hxU, hx0⟩ := hV x.1 x.2
  refine ⟨x.1, hxU, fun v => ?_⟩
  have hev : ∀ᶠ o in 𝓝 x.1, o ∈ V ∧ μ o = g • ν o := by
    have h2 : ∀ᶠ y in 𝓝 x, μ y.1 = g • ν y.1 := mem_interior_iff_mem_nhds.1 hx
    have h3 : 𝓝 x.1 = map Subtype.val (𝓝 x) := (hVo.isOpenEmbedding_subtypeVal.map_nhds_eq x).symm
    rw [h3]
    exact eventually_map.2 (h2.mono fun y hy => ⟨y.2, hy⟩)
  have hcan := isTransition_canon .logarithmic F' g (ν x.1)
  obtain ⟨T, hT, hTc⟩ := h.kodaira x.1
  obtain ⟨T', hT', hTc'⟩ := h'.kodaira (g • ν x.1)
  refine fderiv_smul_I_of_isomorphisms (E := S) (μ := fun o => g • ν o)
    (f := fun o ζ => (F'.canon .logarithmic g (ν o)).φ (f o ζ)) h.adm h'.adm T T' (hTc rfl hF) (hTc' rfl hF') hT'.1
    ((F'.continuous_smul g).continuousAt.comp c1)
    (hm x.1 hxU).1 ?_ ?_ ?_ hx0 ?_ v
  · filter_upwards [hev] with o ho
    exact (congrArg Subtype.val ho.2).symm.trans (hm o (hV o ho.1).2.1).2
  · filter_upwards [hev] with o ho
    obtain ⟨⟨-, -, ⟨φ, hφ⟩, -⟩, -⟩ := hV o ho.1
    exact ⟨φ.trans (F'.canon .logarithmic g (ν o)), fun ζ => congrArg (F'.canon .logarithmic g (ν o)).φ (hφ ζ)⟩
  · have k1 := (hcan.coreSmooth.pullback (s := ν) c1).mono (θ' := (Subtype.val : F.O → F.Param)) (τ := m₁) c2 c3
    exact k1.comp' c4 continuousAt_subtype_val
  · refine ne_zero_of_nodes_eq_empty ?_
    rw [← (φ.trans (F'.canon .logarithmic g (ν x.1))).1.nodes]
    have : ((F.surf .logarithmic x.1).eraseSet S).X.nodes = ∅ := nodes_surf_eq_empty hx0
    rw [this, image_empty]

end Germ

/-! ## 5. Proposition 2.18 -/

section Main

variable {α β : MarkedSurface L} {F : LocalFamily α} {F' : LocalFamily β}

/-- **`forget_ℓ` is holomorphic**: between short uniformizing families with complex deformations, for the logarithmic gluing profile, it
is represented by holomorphic germs. -/
theorem exists_forgets_holomorphic (ℓ : L) (h : IsUniformizing .logarithmic F) (h' : IsUniformizing .logarithmic F')
    (hs : F.Short .logarithmic) (hs' : F'.Short .logarithmic) (hF : F.𝔡.IsComplex) (hF' : F'.𝔡.IsComplex) (o₀ : F.O)
    (o₀' : F'.O) (h0 : Forgets ℓ (F.cls _ h.adm h.stable o₀) (F'.cls _ h'.adm h'.stable o₀')) :
    ∃ (μ : F.O → F'.O) (m : F.Param → F'.Param), μ o₀ = o₀' ∧ ContDiffAt ℂ ∞ m o₀.1 ∧
      ∀ᶠ o in 𝓝 o₀, (μ o).1 = m o.1 ∧
        Forgets ℓ (F.cls _ h.adm h.stable o) (F'.cls _ h'.adm h'.stable (μ o)) := by
  obtain ⟨μ, h1, h2⟩ := exists_forgets_germ h (h'.isUniversalFamily hs') hs h0
  obtain ⟨z, hz⟩ := (forgets_mk_iff.1 h0).1
  obtain ⟨-, ⟨m, hm, hme⟩, -⟩ := h2.self_of_nhds
  have hmap : ∀ o : F.O, 𝓝 o.1 = map Subtype.val (𝓝 o) := fun o => (F.isOpen_O.isOpenEmbedding_subtypeVal.map_nhds_eq o).symm
  -- `m` is smooth near `o₀`
  have h3 : ∀ᶠ o in 𝓝 o₀, ContinuousAt μ o ∧ (ContDiffAt ℝ ∞ m o.1 ∧ (μ o).1 = m o.1) ∧
      ∃ E, StabilizesTo ((F.surf .logarithmic o).eraseSet {ℓ}) (F'.surf .logarithmic (μ o)) E := by
    filter_upwards [h2, hme.eventually_nhds] with o ⟨a1, ⟨m', a2, a3⟩, a4⟩ a5
    refine ⟨a1, ⟨a2.congr_of_eventuallyEq ?_, a5.self_of_nhds⟩, a4⟩
    change ∀ᶠ x in 𝓝 o.1, m x = m' x
    rw [hmap o]
    exact eventually_map.2 ((a3.and a5).mono fun o' b => b.2.symm.trans b.1)
  obtain ⟨U, hU, hUo, h0U⟩ := _root_.eventually_nhds_iff.1 h3
  -- the derivatives are complex linear
  have h4 : ∀ o ∈ U, ∀ v, fderiv ℝ m o.1 (I • v) = I • fderiv ℝ m o.1 v := by
    intro o ho v
    by_contra hne
    have c1 : ContinuousAt (fderiv ℝ m) o.1 := ((hU o ho).2.1.1.fderiv_right (m := 0) (by simp)).continuousAt
    have c2 : ContinuousAt (fun o' : F.O => fderiv ℝ m o'.1) o := ContinuousAt.comp (g := fderiv ℝ m) c1 continuousAt_subtype_val
    have c3 : ∀ᶠ o' in 𝓝 o, fderiv ℝ m o'.1 (I • v) - I • fderiv ℝ m o'.1 v ≠ 0 :=
      ((c2.clm_apply continuousAt_const).sub ((c2.clm_apply continuousAt_const).const_smul I)).eventually_ne (sub_ne_zero.2 hne)
    obtain ⟨V, hV, hVo, hoV⟩ := _root_.eventually_nhds_iff.1 (c3.and (hUo.eventually_mem ho))
    obtain ⟨o', d1, d2⟩ := exists_fderiv_smul_I_near h h' hs hs' hF hF' (S := {ℓ}) hVo ⟨o, hoV⟩
      (fun x hx => (hU x (hV x hx).2).1) (fun x hx => (hU x (hV x hx).2).2.1) (fun x hx => (hU x (hV x hx).2).2.2)
    exact (hV o' d1).1 (sub_eq_zero.2 (d2 v))
  refine ⟨μ, m, h1, contDiffAt_complex_of_fderiv_smul_I hm ?_, ?_⟩
  · rw [hmap o₀]
    exact eventually_map.2 (eventually_of_mem (hUo.mem_nhds h0U) h4)
  · filter_upwards [hUo.eventually_mem h0U] with o ho
    refine ⟨(hU o ho).2.1.2, forgets_mk_iff.2 ⟨?_, (hU o ho).2.2⟩⟩
    -- one marked point has the label `ℓ`
    obtain ⟨p, hp⟩ := (hz ▸ mem_singleton z : z ∈ (F.surf .logarithmic o₀).P ℓ)
    have hp1 : ∀ q ∈ α.P ℓ, q = p := fun q hq => by
      have e1 : F.𝒟.proj (F.c .logarithmic o₀) q = z :=
        mem_singleton_iff.1 (hz ▸ mem_image_of_mem _ hq : F.𝒟.proj (F.c .logarithmic o₀) q ∈ ({z} : Set _))
      exact MarkedSurface.injOn_marks F.off_marks (mem_iUnion_of_mem ℓ hq) (mem_iUnion_of_mem ℓ hp.1) (e1.trans hp.2.symm)
    have hp2 : α.P ℓ = {p} := eq_singleton_iff_unique_mem.2 ⟨hp.1, hp1⟩
    exact ⟨F.𝒟.proj (F.c .logarithmic o) p, 
      (congrArg (fun A : Set α.X.S => F.𝒟.proj (F.c .logarithmic o) '' A) hp2).trans image_singleton⟩

end Main

variable (L) in
/-- **Memoir Proposition 2.18, for short families**: the map `forget_ℓ` is defined on the classes with one marked point of the
label `ℓ` for which `2g + m ≥ 3` holds without this point, it has one value, and it is holomorphic: between short good complex uniformizing
families for the logarithmic gluing profile it is represented by germs of holomorphic maps. -/
structure Proposition_2_18 : Prop where
  exists_forgets : ∀ (ℓ : L) (α : MarkedSurface L) (h : α.Admissible) (h' : α.IsStable),
    (∃ z, α.P ℓ = {z}) → 4 ≤ 2 * α.X.arithGenus + α.marks.ncard → ∃ q', Forgets ℓ (Moduli.mk α h h') q'
  unique : ∀ (ℓ : L) (q q' q'' : Moduli L), Forgets ℓ q q' → Forgets ℓ q q'' → q' = q''
  holomorphic : ∀ (ℓ : L) (α β : MarkedSurface L) (F : LocalFamily α) (F' : LocalFamily β)
    (h : IsUniformizing .logarithmic F) (h' : IsUniformizing .logarithmic F'), F.Short .logarithmic → F'.Short .logarithmic →
    F.𝔡.IsComplex → F'.𝔡.IsComplex → ∀ (o₀ : F.O) (o₀' : F'.O),
    Forgets ℓ (F.cls _ h.adm h.stable o₀) (F'.cls _ h'.adm h'.stable o₀') →
      ∃ (μ : F.O → F'.O) (m : F.Param → F'.Param), μ o₀ = o₀' ∧ ContDiffAt ℂ ∞ m o₀.1 ∧
        ∀ᶠ o in 𝓝 o₀, (μ o).1 = m o.1 ∧
          Forgets ℓ (F.cls _ h.adm h.stable o) (F'.cls _ h'.adm h'.stable (μ o))

/-- **Memoir Proposition 2.18** for short families. -/
theorem proposition_2_18 (L : Type) : Proposition_2_18 L where
  exists_forgets ℓ _ h h' hz h4 := General.exists_forgets ℓ h h' hz h4
  unique _ _ _ _ h h' := forgets_unique h h'
  holomorphic ℓ _ _ _ _ h h' hs hs' hF hF' o₀ o₀' h0 := exists_forgets_holomorphic ℓ h h' hs hs' hF hF' o₀ o₀' h0

/-- **Memoir Proposition 2.18**, in the form used in `ForgetfulMap`. -/
theorem prop_2_18 (L : Type) : Prop_2_18 L :=
  ⟨(proposition_2_18 L).exists_forgets, (proposition_2_18 L).unique, (proposition_2_18 L).holomorphic⟩

/-! ## 6. Lemma 2.17 -/

section Lemma217

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **A smooth germ with values in a uniformizing family, followed by the maps `forget_ℓ`** for the labels in a list. -/
theorem exists_smooth_forgetsAll_short (ls : List L) :
    ∀ {α β : MarkedSurface L} {F : LocalFamily α} {F' : LocalFamily β}
      (h : IsUniformizing .logarithmic F) (h' : IsUniformizing .logarithmic F'),
      F.Short .logarithmic → F'.Short .logarithmic → F.𝔡.IsComplex → F'.𝔡.IsComplex → ∀ {ν : W → F.O} {w₀ : W},
      ContDiffAt ℝ ∞ (fun w => (ν w).1) w₀ → ∀ {o₀' : F'.O},
      ForgetsAll ls (F.cls _ h.adm h.stable (ν w₀)) (F'.cls _ h'.adm h'.stable o₀') →
        ∃ μ : W → F'.O, μ w₀ = o₀' ∧ ContDiffAt ℝ ∞ (fun w => (μ w).1) w₀ ∧
          ∀ᶠ w in 𝓝 w₀, ForgetsAll ls (F.cls _ h.adm h.stable (ν w)) (F'.cls _ h'.adm h'.stable (μ w)) := by
  induction ls with
  | nil =>
    intro α β F F' h h' hs hs' _ _ ν w₀ hν o₀' h0
    have hνc : ContinuousAt ν w₀ := Topology.IsInducing.subtypeVal.continuousAt_iff.2 hν.continuousAt
    obtain ⟨ψ⟩ := Moduli.mk_eq_iff.1 (show F.cls _ h.adm h.stable (ν w₀) = _ from h0)
    obtain ⟨μ, h1, ⟨m, hm, hm'⟩, h3⟩ := exists_smooth_classifying h.adm hs
      (shortUniversalProperty_of_isUniformizing h' hs') ψ
    refine ⟨fun w => μ (ν w), h1, ?_, ?_⟩
    · exact (ContDiffAt.comp w₀ (g := m) hm hν).congr_of_eventuallyEq (hνc.eventually hm')
    · filter_upwards [hνc.eventually h3] with w ⟨φ⟩
      exact Moduli.mk_eq_iff.2 ⟨φ⟩
  | cons ℓ ls ih =>
    intro α β F F' h h' hs hs' hF hF' ν w₀ hν o₀' h0
    have hνc : ContinuousAt ν w₀ := Topology.IsInducing.subtypeVal.continuousAt_iff.2 hν.continuousAt
    obtain ⟨q, h1, h2⟩ := h0
    obtain ⟨γ, hγ, hγ', rfl⟩ := q.exists_rep
    obtain ⟨𝔡, h𝔡⟩ := prop_2_7 L γ hγ hγ'
    obtain ⟨G, hG, -⟩ := exists_gluingData hγ hγ' 𝔡 isOpen_univ (subset_univ _)
    obtain ⟨F₁, hF₁, hs₁, k⟩ := exists_isUniformizing_logarithmic (continuousClasses L _) hγ hγ' G (by rw [hG]; exact h𝔡)
    have hF₁c : F₁.𝔡.IsComplex := by
      have e : F₁.𝔡 = 𝔡 := (congrArg GluingData.𝔡 hF₁).trans hG
      rw [e]; exact h𝔡.isComplex
    rw [← k.cls_zero] at h1 h2
    obtain ⟨μ, m, a1, a2, a3⟩ := (proposition_2_18 L).holomorphic ℓ α γ F F₁ h k hs hs₁ hF hF₁c (ν w₀) 0 h1
    have a4 : ContDiffAt ℝ ∞ (fun w => (μ (ν w)).1) w₀ :=
      (ContDiffAt.comp w₀ (g := m) (a2.restrict_scalars ℝ) hν).congr_of_eventuallyEq
        ((hνc.eventually a3).mono fun w hw => hw.1)
    obtain ⟨μ', b1, b2, b3⟩ := ih k h' hs₁ hs' hF₁c hF' (ν := fun w => μ (ν w)) a4 (o₀' := o₀') (by rw [a1]; exact h2)
    refine ⟨μ', b1, b2, ?_⟩
    filter_upwards [hνc.eventually a3, b3] with w c1 c2
    exact ⟨_, c1.2, c2⟩

/-- **Memoir Lemma 2.17.**  Let `w ↦ (b, k, σ)(w)` be a smooth family of parameters for the exponential gluing profile, such that
the surface at `w₀` is stable with all its marked points `M ∪ M*`.  Forgetting the marked points `M*`, with the labels in the list
`ls`, defines a map into the Deligne–Mumford space which is smooth for the structure of the logarithmic gluing profile: in a short
good complex uniformizing family `F'` for this profile it is represented by a smooth germ `μ`. -/
theorem lemma_2_17_smooth [FiniteDimensional ℝ W] {X' : NodalSurface 0} {𝒟' : SmallDiskStructure X'} {I : Type} [Finite I]
    (ℓ : I → L) {τ : W → DomainPar 𝒟' I} {w₀ : W} (hτ : SmoothInto τ w₀)
    (hg : GoodPoints .exponential (τ w₀)) (ha : (domSurf .exponential ℓ (τ w₀)).Admissible)
    (hs : (domSurf .exponential ℓ (τ w₀)).IsStable) (ls : List L) {β : MarkedSurface L}
    {F' : LocalFamily β} (h' : IsUniformizing .logarithmic F') (hs' : F'.Short .logarithmic)
    (hF' : F'.𝔡.IsComplex) {o₀' : F'.O}
    (h0 : ForgetsAll ls (Moduli.mk _ ha hs) (F'.cls _ h'.adm h'.stable o₀')) :
    ∃ μ : W → F'.O, μ w₀ = o₀' ∧ ContDiffAt ℝ ∞ (fun w => (μ w).1) w₀ ∧
      ∀ᶠ w in 𝓝 w₀, ∃ k k', ForgetsAll ls (Moduli.mk (domSurf .exponential ℓ (τ w)) k k')
        (F'.cls _ h'.adm h'.stable (μ w)) := by
  obtain ⟨𝔡, h𝔡⟩ := prop_2_7 L _ ha hs
  obtain ⟨G, hG, -⟩ := exists_gluingData ha hs 𝔡 isOpen_univ (subset_univ _)
  obtain ⟨F, hF, hsF, h⟩ := exists_isUniformizing_logarithmic (continuousClasses L _) ha hs G (by rw [hG]; exact h𝔡)
  have hFc : F.𝔡.IsComplex := by
    have e : F.𝔡 = 𝔡 := (congrArg GluingData.𝔡 hF).trans hG
    rw [e]; exact h𝔡.isComplex
  obtain ⟨μ, f, h1, -, h3⟩ := shortUniversalProperty_of_isUniformizing h hsF X' 𝒟' I ℓ
    (toLogPar (τ w₀)) hg.toLogPar (isShort_exponential (τ w₀).1) 0 (F.isoZero .logarithmic)
  have hτ' := hτ.toLogPar
  obtain ⟨h4, -⟩ := h3.self_of_nhds.smooth W _ w₀ rfl hτ'
  obtain ⟨μ', b1, b2, b3⟩ := exists_smooth_forgetsAll_short ls h h' hsF hs' hFc hF'
    (ν := fun w => μ (toLogPar (τ w))) h4 (o₀' := o₀') (by rw [h1, h.cls_zero]; exact h0)
  refine ⟨μ', b1, b2, ?_⟩
  filter_upwards [b3, hτ'.continuousAt.eventually h3] with w c1 c2
  obtain ⟨φ, -⟩ := c2.iso
  have d1 := (h.stable (μ (toLogPar (τ w)))).of_iso φ.symm
  have d2 := (F.admissible h.adm .logarithmic (μ (toLogPar (τ w)))).of_iso φ.symm
  refine ⟨d2, d1, ?_⟩
  have e : Moduli.mk (domSurf .exponential ℓ (τ w)) d2 d1 =
    F.cls _ h.adm h.stable (μ (toLogPar (τ w))) := Moduli.mk_eq_iff.2 ⟨φ⟩
  rw [e]; exact c1

end Lemma217

end GWMemoir.General
