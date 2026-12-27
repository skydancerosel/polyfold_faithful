import SFT.Perturbation.InductionSolutionsVanish
import SFT.Perturbation.EndBlindIndependent

/-!
# Multisections which do not see the ends, at two buildings with the same domain

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, condition (EB) of 5.2, D1.4, D1.7, D1.8.

Let `Λ` satisfy the condition (EB) for the set `U`, and let `X` be a chart centred at a building `p` with `[p] ∈ U`. The sets of (EB) are given by charts with other centres. Here the condition is carried to `X`:

* `SameValues X Λ S z z'`: the forms `e` over `Ψ(z)` with `Λ(e) > 0` vanish on `S` and have a partner over `Ψ(z')`, and `Λ(e) = Λ(e')` for forms which agree along `[y] ↦ [y]`.
* **`EndBlind.exists_sameValues`**: there are a depth `ℓ` and a neighbourhood of the centre of `X`, such that this holds for all `z`, `z'` in the neighbourhood with the same domain which agree to depth `ℓ` at the free punctures. The depth does not depend on `z`, `z'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. Forms which agree along `[y] ↦ [y]` -/

section Same

variable {X : ChartData δ}

/-- The isomorphism `[y] ↦ [y]` is unique. -/
theorem ChartData.iso_unique {z z' : X.O} {e e' : (glued z.1 z.2).dom.Iso (glued z'.1 z'.2).dom} (h : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.1.1), e.φ (pr z.1 y) = pr z'.1 y)
    (h' : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.1.1), e'.φ (pr z.1 y) = pr z'.1 y) : e = e' := NodedSurface.Iso.ext fun ζ => by
  obtain ⟨y, hy, rfl⟩ := exists_pr z.1 ζ
  exact (h y hy).trans (h' y hy).symm

/-- One isomorphism `[y] ↦ [y]` is enough. -/
theorem ChartData.sameForm_of {z z' : X.O} {η : (glued z.1 z.2).mu δ 0} {η' : (glued z'.1 z'.2).mu δ 0} {e : (glued z.1 z.2).dom.Iso (glued z'.1 z'.2).dom}
    (h : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.1.1), e.φ (pr z.1 y) = pr z'.1 y) (h1 : ∀ ζ v, η'.1 (e.φ ζ) (e.D ζ v) = η.1 ζ v) : SameForm η η' := fun e' h' => by
  obtain rfl := iso_unique h h'; exact h1

theorem ChartData.SameForm.unique_right {z z' : X.O} {η : (glued z.1 z.2).mu δ 0} {η' η'' : (glued z'.1 z'.2).mu δ 0} {e : (glued z.1 z.2).dom.Iso (glued z'.1 z'.2).dom}
    (h : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.1.1), e.φ (pr z.1 y) = pr z'.1 y) (h1 : SameForm η η') (h2 : SameForm η η'') : η' = η'' := by
  refine Subtype.ext (funext fun ζ => ContinuousLinearMap.ext fun v => ?_)
  have k1 : e.φ (e.symm.φ ζ) = ζ := e.symm.symm_φ_apply ζ
  have k2 : e.D (e.symm.φ ζ) (e.symm.D ζ v) = v := e.symm.D_symm_apply ζ v
  have h3 := (h1 e h (e.symm.φ ζ) (e.symm.D ζ v)).trans (h2 e h (e.symm.φ ζ) (e.symm.D ζ v)).symm
  exact (congrArg₂ (fun z u => η'.1 z u) k1 k2).symm.trans (h3.trans (congrArg₂ (fun z u => η''.1 z u) k1 k2))

theorem ChartData.SameForm.unique_left {z z' : X.O} {η η₁ : (glued z.1 z.2).mu δ 0} {η' : (glued z'.1 z'.2).mu δ 0} {e : (glued z.1 z.2).dom.Iso (glued z'.1 z'.2).dom}
    (h : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.1.1), e.φ (pr z.1 y) = pr z'.1 y) (h1 : SameForm η η') (h2 : SameForm η₁ η') : η = η₁ :=
  Subtype.ext (funext fun ζ => ContinuousLinearMap.ext fun v => (h1 e h ζ v).symm.trans (h2 e h ζ v))

variable (X) in
/-- **`Λ` has the same values at `z` and `z'`**, and the forms with `Λ > 0` over `Ψ(z)` vanish on `S`. -/
structure SameValues (Λ : FormSpace δ → ℚ≥0) (S : Set X.Srf.S) (z z' : X.O) : Prop where
  vanish : ∀ η : (glued z.1 z.2).mu δ 0, 0 < Λ (formClass (glued z.1 z.2) (Building.Forms.up _ η)) → VanishesOn S η ∧ ∃ η' : (glued z'.1 z'.2).mu δ 0, SameForm η η'
  same : ∀ (η : (glued z.1 z.2).mu δ 0) (η' : (glued z'.1 z'.2).mu δ 0), SameForm η η' → Λ (formClass (glued z.1 z.2) (Building.Forms.up _ η)) = Λ (formClass (glued z'.1 z'.2) (Building.Forms.up _ η'))

theorem SameValues.mono {Λ : FormSpace δ → ℚ≥0} {S S' : Set X.Srf.S} {z z' : X.O} (h : SameValues X Λ S z z') (hS : S' ⊆ S) : SameValues X Λ S' z z' :=
  ⟨fun η hη => ⟨(h.vanish η hη).1.mono hS, (h.vanish η hη).2⟩, h.same⟩

end Same

/-! ## 2. The chart of the section structure -/

section Triv

variable {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x)

/-- In the chart of a trivialization, for a section structure which does not see the necks. -/
theorem ChartTriv.sameValues {Λ : FormSpace δ → ℚ≥0} {d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ} {L : ℝ} {O : Set R.S.A.Obj} {k : ℕ} {s : Fin k → R.S.A.Obj → R.S.A.W} {σ : Fin k → ℚ≥0} (hs : IsLocalRepOn R.S.A (pullΛ R Λ) O s σ)
    (hb : ∀ j, IsNeckBlind T d L O (s j)) {y y' : R.S.A.Obj} (hy : y ∈ T.V ∩ O) (hy' : y' ∈ T.V ∩ O) (ha : ChartData.AgreesToDepthNeck d L (T.pt y) (T.pt y')) : SameValues T.i.X Λ (discPart d T.i.X.B.punct (L - 1)) (T.pt y) (T.pt y') := by
  classical
  obtain ⟨-, e, he, -⟩ := id ha
  have hsec : ∀ j, ∀ y ∈ O, R.S.A.P (s j y) = y := fun j y hy => (hs.2.1 j).1 y hy
  have hval : ∀ {y : R.S.A.Obj} (hy : y ∈ T.V ∩ O) (w : R.S.A.P ⁻¹' {y}), Λ (formClass (glued (T.pt y).1 (T.pt y).2) (Building.Forms.up _ (T.form y w))) = ∑ j, if w.1 = s j y then σ j else 0 := fun {y} hy w => by
    have hw : R.S.A.P w.1 = y := w.2
    rw [← hw] at hy
    refine (T.pullΛ_form Λ (by rw [← hw]; exact hy.1) w).symm.trans ((hs.2.2.2 w.1 hy.2).trans ?_)
    rw [hw]
  constructor
  · intro η hη
    obtain ⟨w, rfl⟩ := T.form_surjective hy.1 η
    obtain ⟨j, hj⟩ := exists_sec_of_pos hs hy.2 w (by rw [T.pullΛ_form Λ hy.1 w]; exact hη)
    exact ⟨((hb j).vanish y hy.2 w hj).mono subset_union_left, _, (hb j).same y hy.2 y' hy'.2 ha w ⟨s j y', hsec j y' hy'.2⟩ hj rfl⟩
  · intro η η' h
    obtain ⟨w, rfl⟩ := T.form_surjective hy.1 η
    obtain ⟨w', rfl⟩ := T.form_surjective hy'.1 η'
    refine (hval hy w).trans (Eq.trans (Finset.sum_congr rfl fun j _ => if_congr ⟨fun hj => ?_, fun hj => ?_⟩ rfl rfl) (hval hy' w').symm)
    · have h1 := (hb j).same y hy.2 y' hy'.2 ha w ⟨s j y', hsec j y' hy'.2⟩ hj rfl
      exact congrArg Subtype.val (T.form_injective hy'.1 (h.unique_right he h1))
    · have h1 := (hb j).same y hy.2 y' hy'.2 ha ⟨s j y, hsec j y hy.2⟩ w' rfl hj
      exact congrArg Subtype.val (T.form_injective hy.1 (h.unique_left he h1))

end Triv

/-! ## 3. Change of the chart -/

section Change

variable {X X' : ChartData δ} {hX : X.IsFull} {hX' : X'.IsFull}

/-- Under a pair of transitions which is given by the same map of the domains. -/
theorem SameValues.of_trans {Λ : FormSpace δ → ℚ≥0} {b b' : (X.uniformizer hX).Trans (X'.uniformizer hX')} {W R : Set X.Srf.S} {R' : Set X'.Srf.S} (hs : SameOff W b b') (hR : R ⊆ W) (hm : MapsDeep (trIso b) R R')
    (ha : AgreesOff R (trSrc b).down (trSrc b').down) (h : SameValues X' Λ R' (trTgt b).down (trTgt b').down) : SameValues X Λ R (trSrc b).down (trSrc b').down := by
  have hv : ∀ (b : (X.uniformizer hX).Trans (X'.uniformizer hX')) (η : (glued (trSrc b).down.1 (trSrc b).down.2).mu δ 0), Λ (formClass (glued (trTgt b).down.1 (trTgt b).down.2) (Building.Forms.up _ ((trIso b).act 0 η))) =
      Λ (formClass (glued (trSrc b).down.1 (trSrc b).down.2) (Building.Forms.up _ η)) := fun b η => congrArg Λ (formClass_iso (trIso b) (Building.Forms.up _ η))
  have ha' := ha.mono hR
  constructor
  · intro η hη
    rw [← hv b η] at hη
    obtain ⟨h1, η₁, h2⟩ := h.vanish _ hη
    refine ⟨VanishesOn.of_act hm h1, (trIso b').symm.act 0 η₁, SameForm.of_act hs ha' ?_⟩
    rwa [show (trIso b').act 0 ((trIso b').symm.act 0 η₁) = η₁ from LinearEquiv.apply_symm_apply _ _]
  · intro η η' h1
    rw [← hv b η, ← hv b' η']
    refine h.same _ _ ?_
    obtain ⟨-, e, he, -⟩ := id ha'
    refine sameForm_of (e := ((trIso b).symm.φ.trans e).trans (trIso b').φ) (fun y _ => (hs ha').2 e he y) fun ζ v => ?_
    have k1 : (trIso b).φ.φ ((trIso b).φ.symm.φ ζ) = ζ := (trIso b).φ.symm.symm_φ_apply ζ
    have k2 : (trIso b).φ.D ((trIso b).φ.symm.φ ζ) ((trIso b).φ.symm.D ζ v) = v := (trIso b).φ.symm.D_symm_apply ζ v
    obtain ⟨m1, m2⟩ := conj_apply (trIso b).φ (trIso b').φ e ((trIso b).φ.symm.φ ζ) ((trIso b).φ.symm.D ζ v)
    rw [k1, k2] at m2
    rw [k1] at m1
    refine (congrArg₂ (fun z u => ((trIso b').act 0 η').1 z u) m1 m2).trans (((trIso b').act_apply_φ η' _ _).trans ((h1 e he _ _).trans ?_))
    exact ((trIso b).act_apply_φ η _ _).symm.trans (congrArg₂ (fun z u => ((trIso b).act 0 η).1 z u) k1 k2)

end Change

/-- **A multisection with (EB) has the same values at buildings with the same domain which agree to a large depth.** Let `X` be a full chart whose centre represents a point of `U`. There is a depth `ℓ` such that for all `z`, `z'` near the centre with the same domain, which agree to the depth `ℓ` in the discs of `X` at the free punctures: the forms `e` over `Ψ(z)` with `Λ(e) > 0` vanish at depth `> ℓ` in these discs
and have a partner over `Ψ(z')`, and `Λ(e) = Λ(e')` for forms `e`, `e'` which agree along `[y] ↦ [y]`. -/
theorem EndBlind.exists_sameValues {R : CRRep δ} {D : ClassData δ} {K : Type} [DataKeys δ K] {a : K} (h : EndBlind R D a) {X : ChartData δ} (hX : X.IsFull) (hp : buildingClass δ (X.glued X.center X.center_mem) ∈ D.U) :
    ∃ ℓ : ℝ, ∃ N ∈ 𝓝 X.center, ∀ z z' : X.O, z.1 ∈ N → z'.1 ∈ N → AgreesToDepth X.𝓕.𝔅.chart ℓ z z' → SameValues X D.Λ (discPart X.𝓕.𝔅.chart X.freePts ℓ) z z' := by
  obtain ⟨m, C, -, hC⟩ := h
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hC hp)
  obtain ⟨T, V, hV, hchart, d, hd, L, k, s, σ, hs, hb, hpV⟩ : ∃ (T : ChartTriv R (C i).x) (V : Set (BldSpace δ)) (_ : IsOpen V) (_ : ∀ z ∈ V, ∃ y ∈ T.V, R.g y = z) (d : T.i.X.Srf.S → OpenPartialHomeomorph T.i.X.Srf.S ℂ) (_ : ∀ z ∈ T.i.X.B.punct, T.i.X.Srf.IsHolChart (d z) z)
      (L : ℝ) (k : ℕ) (s : Fin k → R.S.A.Obj → R.S.A.W) (σ : Fin k → ℚ≥0) (_ : IsLocalRepOn R.S.A (pullΛ R D.Λ) (T.V ∩ R.over V) s σ) (_ : ∀ j, IsNeckBlind T d L (T.V ∩ R.over V) (s j)), buildingClass δ (X.glued X.center X.center_mem) ∈ V := by
    obtain ⟨k, s, σ, h1, h2⟩ := (C i).rep
    exact ⟨(C i).T, (C i).V, (C i).isOpen_V, (C i).chart, (C i).d, (C i).isDisc, (C i).L, k, s, σ, h1, h2, (C i).sub hi⟩
  obtain ⟨y₁, hy₁, hg⟩ := hchart _ hpV
  -- the germ of transitions
  have h2 : (buildings δ).π (ChartData.obj X.centerPt) = (buildings δ).π (ChartData.obj (T.ψ y₁)) :=
    (namedBuildings_π_eq_iff _ _ _ _ _).2 (buildingClass_eq.1 (hg.symm.trans (buildingClass_bld T hy₁).symm))
  obtain ⟨φ, h3, h4⟩ := (GroupoidStr.π_eq_π_iff _).1 h2
  let b₀ : (X.uniformizer hX).Trans (T.i.X.uniformizer T.i.full) := ⟨X.centerPt, φ, T.ψ y₁, h3, h4⟩
  obtain ⟨S, Φ, W, c1, c2, c3, c4, c5, c6, c7, c8⟩ := exists_smoothGerm_sameOff b₀
  have c2 : X.centerPt ∈ S := c2
  have c3 : Φ X.centerPt = b₀ := c3
  have hf : T.i.X.freePts ⊆ T.i.X.B.punct := fun z hz => hz.elim (fun h => .inr (.inl h)) fun h => .inl (.inl h)
  obtain ⟨W₂, W₁, a1, a2, -, -, a5⟩ := c5.exists_deep c2 (isOpen_discPart d T.i.X.freePts L) (subset_discPart (fun z hz => hd z (hf hz)) L) isOpen_univ (subset_univ _)
  obtain ⟨ℓ, hℓ⟩ := exists_discPart_subset_open X.finite_freePts X.isDiscs_chart (a1.inter c6) (subset_inter a2 c7)
  -- the points of the model
  have hT' : T.ψ y₁ ∈ T.V' := T.iso.base.mapsTo hy₁
  have e2 : trTgt (Φ X.centerPt) = T.ψ y₁ := by rw [c3]
  have e1 : Tendsto (fun q => trTgt (Φ q)) (𝓝 X.centerPt) (𝓝 (T.ψ y₁)) := by
    have h := (c5.continuousAt_tgt c1 c2).tendsto
    simp only [e2] at h; exact h
  have e3 : ContinuousAt T.ψinv (T.ψ y₁) := T.iso.base.isScSmoothOn_inv.continuousOn.continuousAt (T.iso.base.isOpen_target.mem_nhds hT')
  have e4 : ∀ᶠ z in 𝓝 (T.ψ y₁), z ∈ T.V' ∧ T.ψinv z ∈ T.V ∩ R.over V := (T.iso.base.isOpen_target.eventually_mem hT').and
    (e3.eventually (by rw [T.iso.base.left_inv _ hy₁]; exact (T.iso.base.isOpen_source.inter (R.isOpen_over hV)).mem_nhds ⟨hy₁, by change R.g y₁ ∈ V; rw [hg]; exact hpV⟩))
  have e5 : ∀ᶠ q in 𝓝 X.centerPt, q ∈ S ∧ MapsDeep (trIso (Φ q)) W₂ (discPart d T.i.X.freePts L) ∧ trTgt (Φ q) ∈ T.V' ∧ T.ψinv (trTgt (Φ q)) ∈ T.V ∩ R.over V :=
    (c1.eventually_mem c2).and ((a5.mono fun q hq => hq.1).and (e1.eventually e4))
  have e6 : ∀ᶠ r : X.O in 𝓝 ⟨X.center, X.center_mem⟩, _ := (continuous_uliftUp.tendsto _).eventually e5
  rw [nhds_subtype_eq_comap, eventually_comap] at e6
  refine ⟨ℓ, _, e6, fun z z' hz hz' ha => ?_⟩
  obtain ⟨f1, f2, f3, f4⟩ := hz z rfl
  obtain ⟨g1, -, g3, g4⟩ := hz' z' rfl
  have k1 : T.pt (T.ψinv (trTgt (Φ (ULift.up z)))) = (trTgt (Φ (ULift.up z))).down := by rw [ChartTriv.pt, T.iso.base.right_inv _ f3]
  have k2 : T.pt (T.ψinv (trTgt (Φ (ULift.up z')))) = (trTgt (Φ (ULift.up z'))).down := by rw [ChartTriv.pt, T.iso.base.right_inv _ g3]
  have k3 : (trSrc (Φ (ULift.up z))).down = z := by rw [c4 _ f1]
  have k4 : (trSrc (Φ (ULift.up z'))).down = z' := by rw [c4 _ g1]
  have hm : MapsDeep (trIso (Φ (ULift.up z))) (discPart X.𝓕.𝔅.chart X.freePts ℓ) (discPart d T.i.X.freePts L) := f2.mono (hℓ.trans inter_subset_left) subset_rfl
  have hW : discPart X.𝓕.𝔅.chart X.freePts ℓ ⊆ W := hℓ.trans inter_subset_right
  have ha' : AgreesOff (discPart X.𝓕.𝔅.chart X.freePts ℓ) (trSrc (Φ (ULift.up z))).down (trSrc (Φ (ULift.up z'))).down := by rw [k3, k4]; exact ha
  have h5 := (c8 _ f1 _ g1).agreesOff hW hm ha'
  have h6 := T.sameValues hs hb ⟨f4.1, f4⟩ ⟨g4.1, g4⟩ (by rw [k1, k2]; exact h5.mono (discPart_mono d hf L))
  rw [k1, k2] at h6
  have h7 := (h6.mono ((discPart_mono d hf L).trans (discPart_anti d _ (by linarith)))).of_trans (c8 _ f1 _ g1) hW hm ha'
  rwa [k3, k4] at h7

end SFT
