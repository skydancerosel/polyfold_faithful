import SFT.Building.TransitionPunctures
import SFT.Building.StraightenPieceGerm
import SFT.Perturbation.CutGluing

/-!
# The transition between two families of one marked surface

Source: HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.19; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3 and 10.

`F`, `F'` are uniformizing families of the same marked surface `α`, with discs and deformations which need not be related.

* `centreIso`: the members at `0` are both `α`.
* **`exists_familyTransition`**: there is a smooth map `μ` of the parameters near `0`, `μ(0) = 0`, and there are isomorphisms `Φ_o : α_o → α'_{μ(o)}` which are near the identity on neighbourhoods of given finitely many points. At a marked point `i`, with coordinates
  `φ` for `F` and `ψ` for `F'`, the inverse of `Φ_o` is `z ↦ f_i(o, z)`, where `f_i` is smooth and holomorphic in `z`.
* **`exists_familyTransition_inv`**: `μ` has a smooth left inverse near `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

open NodedSurface

variable {L : Type} {α : MarkedSurface L}

theorem par_centre (F : LocalFamily α) : F.c .exponential 0 = 0 := PlumbingPar.ext' fun _ => gluingConst_zero

/-- The member at `0` is `α`. -/
theorem exists_centre (F : LocalFamily α) : ∃ e : α.X.Iso (F.surf .exponential 0).X, ∀ p, e.φ p = F.𝒟.proj (F.c .exponential 0) p := by
  have key : ∀ (k : AlmostComplexStructure E2 α.X.S) (hk : F.𝒟.AgreesOn k) (a : PlumbingPar α.X), k = α.X.j → a = 0 → ∃ e : α.X.Iso (F.𝒟.glueC a k hk), ∀ p, e.φ p = F.𝒟.proj a p := by
    rintro _ hk _ rfl rfl; exact ⟨glueZeroIso hk, fun _ => rfl⟩
  exact key _ (F.agreesOn 0) _ F.𝔡.j_zero (par_centre F)

/-- **The members at `0` are isomorphic**, by `[p] ↦ [p]`. -/
theorem exists_centreChange (F F' : LocalFamily α) : ∃ χ : (F.surf .exponential 0).X.Iso (F'.surf .exponential 0).X, ∀ p, χ.φ (F.𝒟.proj (F.c .exponential 0) p) = F'.𝒟.proj (F'.c .exponential 0) p := by
  obtain ⟨e, he⟩ := exists_centre F
  obtain ⟨e', he'⟩ := exists_centre F'
  exact ⟨e.symm.trans e', fun p => by rw [← he, ← he']; exact congrArg e'.φ (e.φ.symm_apply_apply p)⟩

theorem mem_dom_centre (F : LocalFamily α) (p : α.X.S) : p ∈ F.𝒟.dom (F.c .exponential 0) := fun x hx => absurd (by rw [par_centre]; rfl) hx

/-- **The transition between two families of one marked surface.** -/
theorem exists_familyTransition [Finite α.marks] {F F' : LocalFamily α} (hF' : IsUniformizing .exponential F') {φ ψ : α.marks → OpenPartialHomeomorph α.X.S ℂ} {M : Set α.marks}
    (hφ : ∀ i ∈ M, i.1 ∉ F.𝒟.union ∧ P1soHolChart α.X (φ i) ∧ i.1 ∈ (φ i).source ∧ φ i i.1 = 0 ∧ ∀ᶠ p in 𝓝 i.1, ∀ v ∈ F.𝔡.V, (F.𝔡.j v).J p = α.X.j.J p)
    (hψ : ∀ i ∈ M, P1soHolChart α.X (ψ i) ∧ i.1 ∈ (ψ i).source ∧ ψ i i.1 = 0 ∧ ∀ᶠ p in 𝓝 i.1, ∀ v ∈ F'.𝔡.V, (F'.𝔡.j v).J p = α.X.j.J p) :
    ∃ (μ : F.Param → F'.O) (f : α.marks → F.Param × ℂ → ℂ), (μ 0).1 = 0 ∧ (∀ᶠ o in 𝓝 (0 : F.Param), ContDiffAt ℝ ∞ (fun o => (μ o).1) o) ∧
      (∀ i ∈ M, (∀ᶠ q in 𝓝 ((0 : F.Param), (0 : ℂ)), ContDiffAt ℝ ∞ (f i) q) ∧ (∀ᶠ q : F.Param × ℂ in 𝓝 (0, 0), DifferentiableAt ℂ (fun z => f i (q.1, z)) q.2) ∧ (∀ᶠ o in 𝓝 (0 : F.Param), f i (o, 0) = 0) ∧
        deriv (fun z => f i (0, z)) 0 ≠ 0) ∧
      ∀ (T : Finset α.X.S) (V : α.X.S → Set α.X.S), (∀ p ∈ T, p ∉ nodalPts α.X ∧ V p ∈ 𝓝 p) → ∃ U : α.X.S → Set α.X.S, (∀ p ∈ T, U p ∈ 𝓝 p) ∧ ∀ᶠ o in 𝓝 (0 : F.Param), ∀ ho : o ∈ F.O, ∃ Φ : MarkedSurface.Iso (F.surf .exponential ⟨o, ho⟩) (F'.surf .exponential (μ o)),
        (∀ p ∈ T, ∀ z ∈ U p, ∃ q ∈ V p, Φ.φ (F.𝒟.proj (F.c .exponential ⟨o, ho⟩) z) = F'.𝒟.proj (F'.c .exponential (μ o)) q) ∧
        ∀ i ∈ M, ∀ᶠ z in 𝓝 (0 : ℂ), Φ.φ (F.𝒟.proj (F.c .exponential ⟨o, ho⟩) ((φ i).symm (f i (o, z)))) = F'.𝒟.proj (F'.c .exponential (μ o)) ((ψ i).symm z) := by
  classical
  have := Fintype.ofFinite α.marks
  obtain ⟨χ, hχ⟩ := exists_centreChange F F'
  let y : α.marks → α.X.S := fun i => i.1
  have hy : IsStartPt χ y := ⟨fun i => mem_dom_centre F _, fun i h => disjoint_left.1 hF'.adm.off_nodes i.2 h, fun i => hχ _⟩
  obtain ⟨g⟩ := exists_ptGerm hF' hy
  have hw : Tendsto (fun o : F.Param => (o, ptZero y)) (𝓝 0) (𝓝 (((0 : F.O)).1, ptZero y)) := (Continuous.prodMk_left (ptZero y)).tendsto _
  have hwz : Tendsto (fun q : F.Param × ℂ => ((q.1, ptZero y), q.2)) (𝓝 (0, 0)) (𝓝 (((0 : F.O).1, ptZero y), 0)) := by
    have : Continuous fun q : F.Param × ℂ => ((q.1, ptZero y), q.2) := by fun_prop
    exact this.tendsto _
  choose! f h1 h2 h3 h4 h5 using fun i (hi : i ∈ M) => g.exists_fixedRead hy i (hφ i hi).1 (hφ i hi).2.1 (hφ i hi).2.2.1 (hφ i hi).2.2.2.1 (hψ i hi).1 (hψ i hi).2.1 (hψ i hi).2.2.1 (hφ i hi).2.2.2.2 (hψ i hi).2.2.2
  have hsm := PtGerm.eventually_smoothInto (α' := α) y (0 : F.O)
  have e0 := ptTau_zero F y (0 : F.O)
  refine ⟨fun o => g.μ (ptTau F y (o, ptZero y)), fun i q => f i ((q.1, ptZero y), q.2), ?_, ?_, fun i hi => ⟨?_, ?_, ?_, h4 i hi⟩, fun T V hT => ?_⟩
  · have e0 : ptTau F y ((0 : F.Param), ptZero y) = ptPar F 0 y := ptTau_zero F y 0
    change (g.μ (ptTau F y ((0 : F.Param), ptZero y))).1 = 0
    rw [e0, g.start]; rfl
  · exact (hw.eventually g.contDiffAt_μ).mono fun o h => ContDiffAt.comp (g := fun w => (g.μ (ptTau F y w)).1) o h (contDiffAt_id.prodMk contDiffAt_const)
  · exact (hwz.eventually (h1 i hi)).mono fun q h => ContDiffAt.comp (g := f i) q h ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)
  · exact (hwz.eventually (h2 i hi)).mono fun q h => h
  · exact (hw.eventually (h3 i hi)).mono fun q h => h
  · -- the lifts at the test points
    have b : ∀ p ∈ T, ∃ U ∈ 𝓝 p, ∀ᶠ o in 𝓝 (0 : F.Param), ∀ z ∈ U, ∃ q ∈ V p, F'.𝒟.proj (F'.c .exponential (g.μ (ptTau F y (o, ptZero y)))) q =
        g.φ (ptTau F y (o, ptZero y)) (F.𝒟.proj (GluingProfile.exponential.par (ptTau F y (o, ptZero y)).1) z) := fun p hp => by
      have h2 := g.eventually_smooth.self_of_nhds.smooth _ _ ((0 : F.O).1, ptZero y) rfl hsm.self_of_nhds
      have key : ∀ t : DomainPar F.𝒟 α.marks, t = ptPar F 0 y → p ∈ F.𝒟.dom (GluingProfile.exponential.par t.1) ∧
          F'.𝒟.proj (F'.c .exponential (g.μ t)) p = g.φ t (F.𝒟.proj (GluingProfile.exponential.par t.1) p) := by
        rintro _ rfl
        exact ⟨mem_dom_centre F p, (g.start_φ _ p (mem_dom_centre F' p) (hχ p)).symm⟩
      have key2 : ∀ t : DomainPar F.𝒟 α.marks, t = ptPar F 0 y → p ∈ F'.𝒟.dom (F'.c .exponential (g.μ t)) := by
        rintro _ rfl; rw [g.start]; exact mem_dom_centre F' p
      obtain ⟨b1, b3⟩ := key _ e0
      have hpar : SmoothPar id (fun w => F'.c .exponential (g.μ (ptTau F y w))) ((0 : F.O).1, ptZero y) := by
        refine SmoothGluingPar.par (κ := .exponential) (a := fun w => F'.a (g.μ (ptTau F y w))) ?_
        exact ⟨fun w => (g.μ (ptTau F y w)).1.1, contDiffAt_fst.comp _ h2.1, Eventually.of_forall fun _ => rfl⟩
      obtain ⟨Φ, c1, c2, c3⟩ := h2.2.exists_lift continuousAt_id hpar b1 (hT p hp).1 (key2 _ e0) b3
      have hι : Tendsto (fun o : F.Param × α.X.S => ((o.1, ptZero y), o.2)) (𝓝 (0, p)) (𝓝 (((0 : F.O).1, ptZero y), p)) := by
        have : Continuous fun o : F.Param × α.X.S => ((o.1, ptZero y), o.2) := by fun_prop
        exact this.tendsto _
      have c4 := (c1.continuousAt.tendsto.comp hι).eventually (show ∀ᶠ q in 𝓝 (Φ (((0 : F.O).1, ptZero y), p)), q ∈ V p from c2.symm ▸ (hT p hp).2)
      have c5 := c4.and (hι.eventually c3)
      rw [nhds_prod_eq, eventually_prod_iff] at c5
      obtain ⟨pa, h3, pb, h4, h5⟩ := c5
      exact ⟨{z | pb z}, h4, h3.mono fun o ho z hz => ⟨_, (h5 ho hz).1, (h5 ho hz).2.2⟩⟩
    choose! U hU b using b
    refine ⟨U, hU, ?_⟩
    have hM : ∀ᶠ o in 𝓝 (0 : F.Param), ∀ i ∈ M, ∀ᶠ z in 𝓝 (0 : ℂ), F.𝒟.proj (GluingProfile.exponential.par (ptTau F y (o, ptZero y)).1) ((φ i).symm (f i ((o, ptZero y), z))) =
        g.inv (ptTau F y (o, ptZero y)) (F'.𝒟.proj (F'.c .exponential (g.μ (ptTau F y (o, ptZero y)))) ((ψ i).symm z)) := by
      refine eventually_all.2 fun i => ?_
      by_cases hi : i ∈ M
      · filter_upwards [(hwz.eventually (h5 i hi)).curry_nhds] with o h _ using h.mono fun z hz => (hz rfl).2
      · exact Eventually.of_forall fun _ h => absurd h hi
    filter_upwards [(Finset.eventually_all T).2 b, hM, hw.eventually g.eventually_smooth] with o d1 d2 d3 ho
    have key : ∀ t : DomainPar F.𝒟 α.marks, t = ptPar F ⟨o, ho⟩ y → IsSmoothGermAt .exponential (markLabel α) F' g.μ g.φ t →
        (∀ p ∈ T, ∀ z ∈ U p, ∃ q ∈ V p, F'.𝒟.proj (F'.c .exponential (g.μ t)) q = g.φ t (F.𝒟.proj (GluingProfile.exponential.par t.1) z)) →
        (∀ i ∈ M, ∀ᶠ z in 𝓝 (0 : ℂ), F.𝒟.proj (GluingProfile.exponential.par t.1) ((φ i).symm (f i ((o, ptZero y), z))) = g.inv t (F'.𝒟.proj (F'.c .exponential (g.μ t)) ((ψ i).symm z))) →
        ∃ Φ : MarkedSurface.Iso (F.surf .exponential ⟨o, ho⟩) (F'.surf .exponential (g.μ t)),
          (∀ p ∈ T, ∀ z ∈ U p, ∃ q ∈ V p, Φ.φ (F.𝒟.proj (F.c .exponential ⟨o, ho⟩) z) = F'.𝒟.proj (F'.c .exponential (g.μ t)) q) ∧
          ∀ i ∈ M, ∀ᶠ z in 𝓝 (0 : ℂ), Φ.φ (F.𝒟.proj (F.c .exponential ⟨o, ho⟩) ((φ i).symm (f i ((o, ptZero y), z)))) = F'.𝒟.proj (F'.c .exponential (g.μ t)) ((ψ i).symm z) := by
      rintro _ rfl k1 k2 k3
      obtain ⟨Φ, hΦ⟩ := k1.iso
      refine ⟨⟨Φ.1, fun l => ?_⟩, fun p hp z hz => ?_, fun i hi => (k3 i hi).mono fun z hz => ?_⟩
      · have h := Φ.2 l
        have e : (domSurf .exponential (markLabel α) (ptPar F ⟨o, ho⟩ y)).P l = (F.surf .exponential ⟨o, ho⟩).P l := by
          change F.𝒟.proj _ '' (y '' {i | markLabel α i = l}) = F.𝒟.proj _ '' α.P l
          rw [← image_markLabel hF'.adm l]
        rw [← e]; exact h
      · obtain ⟨q, hq, h⟩ := k2 p hp z hz
        exact ⟨q, hq, (hΦ _).trans h.symm⟩
      · refine (hΦ _).trans ?_
        refine (congrArg (g.φ _) hz).trans ((g.inv_apply k1).2 _)
    exact key _ (ptTau_zero F y ⟨o, ho⟩) d3 d1 d2

/-- **The transition has a smooth left inverse**, by the uniqueness of the isomorphisms near the identity. -/
theorem exists_familyTransition_inv [Finite α.marks] {F F' : LocalFamily α} (hF : IsUniformizing .exponential F) (hF' : IsUniformizing .exponential F') (hst : α.IsStable) {φ ψ : α.marks → OpenPartialHomeomorph α.X.S ℂ} {M : Set α.marks}
    (hφ : ∀ i ∈ M, i.1 ∉ F.𝒟.union ∧ P1soHolChart α.X (φ i) ∧ i.1 ∈ (φ i).source ∧ φ i i.1 = 0 ∧ ∀ᶠ p in 𝓝 i.1, ∀ v ∈ F.𝔡.V, (F.𝔡.j v).J p = α.X.j.J p)
    (hψ : ∀ i ∈ M, P1soHolChart α.X (ψ i) ∧ i.1 ∈ (ψ i).source ∧ ψ i i.1 = 0 ∧ ∀ᶠ p in 𝓝 i.1, ∀ v ∈ F'.𝔡.V, (F'.𝔡.j v).J p = α.X.j.J p) :
    ∃ (μ : F.Param → F'.O) (f : α.marks → F.Param × ℂ → ℂ) (κ : F'.Param → F.Param), (μ 0).1 = 0 ∧ (∀ᶠ o in 𝓝 (0 : F.Param), ContDiffAt ℝ ∞ (fun o => (μ o).1) o) ∧
      ContDiffAt ℝ ∞ κ 0 ∧ (∀ᶠ o in 𝓝 (0 : F.Param), κ (μ o).1 = o) ∧
      (∀ i ∈ M, (∀ᶠ q in 𝓝 ((0 : F.Param), (0 : ℂ)), ContDiffAt ℝ ∞ (f i) q) ∧ (∀ᶠ q : F.Param × ℂ in 𝓝 (0, 0), DifferentiableAt ℂ (fun z => f i (q.1, z)) q.2) ∧ (∀ᶠ o in 𝓝 (0 : F.Param), f i (o, 0) = 0) ∧
        deriv (fun z => f i (0, z)) 0 ≠ 0) ∧
      ∀ (T : Finset α.X.S) (V : α.X.S → Set α.X.S), (∀ p ∈ T, p ∉ nodalPts α.X ∧ V p ∈ 𝓝 p) → ∃ U : α.X.S → Set α.X.S, (∀ p ∈ T, U p ∈ 𝓝 p) ∧ ∀ᶠ o in 𝓝 (0 : F.Param), ∀ ho : o ∈ F.O, ∃ Φ : MarkedSurface.Iso (F.surf .exponential ⟨o, ho⟩) (F'.surf .exponential (μ o)),
        (∀ p ∈ T, ∀ z ∈ U p, ∃ q ∈ V p, Φ.φ (F.𝒟.proj (F.c .exponential ⟨o, ho⟩) z) = F'.𝒟.proj (F'.c .exponential (μ o)) q) ∧
        ∀ i ∈ M, ∀ᶠ z in 𝓝 (0 : ℂ), Φ.φ (F.𝒟.proj (F.c .exponential ⟨o, ho⟩) ((φ i).symm (f i (o, z)))) = F'.𝒟.proj (F'.c .exponential (μ o)) ((ψ i).symm z) := by
  classical
  obtain ⟨T₁, V₁, hT₁, N, hN, h1⟩ := exists_testPoints hF hst
  obtain ⟨μ₁, f₁, h2, h3, -, h4'⟩ := exists_familyTransition (F := F') (F' := F) (φ := ψ) (ψ := φ) (M := ∅) hF (fun _ h => h.elim) (fun _ h => h.elim)
  obtain ⟨U₁, hU₁, h4⟩ := h4' T₁ V₁ hT₁
  obtain ⟨μ, f, k1, k2, k3, k4'⟩ := exists_familyTransition hF' hφ hψ
  obtain ⟨U, hU, k4⟩ := k4' T₁ U₁ fun p hp => ⟨(hT₁ p hp).1, hU₁ p hp⟩
  have t : Tendsto (fun o => (μ o).1) (𝓝 0) (𝓝 0) := by
    have := k2.self_of_nhds.continuousAt.tendsto; rwa [k1] at this
  have t1 : Tendsto (fun o => (μ₁ o).1) (𝓝 0) (𝓝 0) := by
    have := h3.self_of_nhds.continuousAt.tendsto; rwa [h2] at this
  refine ⟨μ, f, fun o => (μ₁ o).1, k1, k2, h3.self_of_nhds, ?_, k3, k4'⟩
  have hO : ∀ᶠ o in 𝓝 (0 : F.Param), o ∈ F.O := F.isOpen_O.mem_nhds (0 : F.O).2
  filter_upwards [k4, t.eventually h4, hO, hN, (t1.comp t).eventually hN] with o a1 a2 ho a3 a4
  obtain ⟨Φ, b1, -⟩ := a1 ho
  obtain ⟨Φ', b2, -⟩ := a2 (μ o).2
  refine congrArg Subtype.val (h1 ⟨o, ho⟩ (μ₁ (μ o).1) a3 a4 (Φ.trans Φ') fun p hp => ⟨p, mem_of_mem_nhds (hT₁ p hp).2, ?_⟩).1
  obtain ⟨q, hq, e1⟩ := b1 p hp p (mem_of_mem_nhds (hU p hp))
  obtain ⟨q', hq', e2⟩ := b2 p hp q hq
  exact ⟨q', hq', (congrArg Φ'.φ e1).trans e2⟩

end SFT
