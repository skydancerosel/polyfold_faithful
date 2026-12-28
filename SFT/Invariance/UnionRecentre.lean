import SFT.Invariance.UnionPieces

/-!
# Compatible charts at another object, with the same parts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14 and 15; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §12.5 and §13.5.

Let `F` be a system of compatible charts at `x` and at parts of its building, and let `x₁` be a smooth object in the domain of the chart at `x`. Then there is a system `F'` of compatible charts which is centred at `x₁`, such that over `x₁` the parts of `F'` are those of `F`, for the isomorphism which belongs to the unit of `x₁`.

* `ChartData.exists_iso_of_eq`: the identity between the buildings over two equal points of a chart.
* **`TrivAt.exists_along`**: a trivialization centred at `y`, carried along a morphism `φ : y → y'`; in the two trivializations `φ` belongs to the identity.
* **`UnionSetup.exists_recentre`**: the system `F'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

/-- The identity between the buildings over two equal points of a chart, and its action on the forms. -/
theorem ChartData.exists_iso_of_eq (i : CRChart δ 𝒞) {p q : i.X.Space} (h : p = q) : ∃ j : Building.Iso (ChartData.glued p.down.1 p.down.2) (ChartData.glued q.down.1 q.down.2), (∀ ζ, j.φ.φ (ChartData.pr p.down.1 ζ) = ChartData.pr q.down.1 ζ) ∧
    ∀ (k k' : i.D.Total) (_ : k' = k) (h1 : i.D.proj k = p) (h2 : i.D.proj k' = q), i.D.toForms q ⟨k', h2⟩ = j.act 0 (i.D.toForms p ⟨k, h1⟩) := by
  subst h
  exact ⟨Building.Iso.refl _, fun _ => rfl, fun k k' e h1 h2 => by subst e; rw [Building.Iso.act_refl]⟩

private theorem exists_isoCenter_at (X : ChartData δ) {p : X.Sp 0} (hp : p ∈ X.O) (h : p = X.center) : ∃ c : Building.Iso (bld X.hB) (X.glued p hp), ∀ y, c.φ.φ y = ChartData.pr p y := by
  subst h
  exact X.exists_isoCenter

/-- **Two trivializations by the same chart `i`, centred at `s(φ)` and at `t(φ)`**, in which `φ` acts on the vectors as the identity: then `φ` belongs to the identity `[ζ] ↦ [ζ]` of the building at the centre. -/
theorem TrivAt.exists_iso_of_same {i : CRChart δ 𝒞} {φ : a.S.A.Mor} (t : TrivAt a i (a.S.A.X.src φ)) (t' : TrivAt a i (a.S.A.X.tgt φ)) (hΦ : ∀ (w : a.S.A.W) (h : a.S.A.P w = a.S.A.X.src φ), t'.Φ (a.S.A.E.μ ⟨(φ, w), h⟩) = t.Φ w) :
    ∃ j : Building.Iso (t.toTriv.bld (a.S.A.X.src φ)) (t'.toTriv.bld (a.S.A.X.tgt φ)), (∀ ζ, j.φ.φ (ChartData.pr (X := i.X) (t.toTriv.pt (a.S.A.X.src φ)).1 ζ) = ChartData.pr (X := i.X) (t'.toTriv.pt (a.S.A.X.tgt φ)).1 ζ) ∧
      j = ChartTriv.morIso (T := t.toTriv) (T' := t'.toTriv) φ rfl rfl t.mem t'.mem := by
  obtain ⟨j, j1, j2⟩ := ChartData.exists_iso_of_eq i (p := t.ψ (a.S.A.X.src φ)) (q := t'.ψ (a.S.A.X.tgt φ)) (t.center.trans t'.center.symm)
  exact ⟨j, j1, ChartTriv.eq_morIso_of_forms (T := t.toTriv) (T' := t'.toTriv) t.mem t'.mem j fun w h h' hw => by
    have h5 := j2 _ _ (hΦ w h) h' hw
    refine Eq.trans ?_ (h5.trans ?_)
    · with_reducible_and_instances rfl
    · with_reducible_and_instances rfl⟩

/-- **A trivialization centred at `y`, carried along `φ : y → y'`.** In the two trivializations `φ` belongs to the identity `[ζ] ↦ [ζ]`. -/
theorem TrivAt.exists_along {i : CRChart δ 𝒞} {y y' : a.S.A.Obj} (t : TrivAt a i y) (φ : a.S.A.Mor) (h1 : a.S.A.X.src φ = y) (h2 : a.S.A.X.tgt φ = y') :
    ∃ (t' : TrivAt a i y') (j : Building.Iso (t.toTriv.bld y) (t'.toTriv.bld y')), (∀ ζ, j.φ.φ (ChartData.pr (X := i.X) (t.toTriv.pt y).1 ζ) = ChartData.pr (X := i.X) (t'.toTriv.pt y').1 ζ) ∧ j = ChartTriv.morIso (T := t.toTriv) (T' := t'.toTriv) φ h1 h2 t.mem t'.mem := by
  subst h1 h2
  obtain ⟨t', ht'⟩ : ∃ t' : TrivAt a i (a.S.A.X.tgt φ), t'.Φ = t.Φ ∘ (a.S.A.E.morIso φ).Φ :=
    ⟨⟨(t.toTriv.along φ).ψ, (t.toTriv.along φ).ψinv, (t.toTriv.along φ).Φ, (t.toTriv.along φ).Φinv, (t.toTriv.along φ).V, (t.toTriv.along φ).V', (t.toTriv.along φ).iso, (t.toTriv.along φ).mem, (t.toTriv.along φ).orbit, (t.toTriv.along_ψ_tgt φ).trans t.center⟩, rfl⟩
  exact ⟨t', t.exists_iso_of_same t' fun w h => (congrFun ht' _).trans (t.toTriv.along_Φ_μ (a.S.A.X.mem_sheetAt φ) h)⟩

namespace UnionSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒦 : Type}

set_option maxHeartbeats 1600000 in
-- the buildings are those of the trivializations
/-- The part `k` over the centre of the system. -/
theorem partSet_centre (F : UnionSetup a x 𝒦) (k : 𝒦) {c : Building.Iso (bld F.hB) (F.T.bld (a.S.A.X.PObj.levelVal 1 x))} (hc : ∀ ζ, c.φ.φ ζ = ChartData.pr (X := F.X) (F.T.pt (a.S.A.X.PObj.levelVal 1 x)).1 ζ) : c.φ.φ '' range (F.e k) = F.partSet k (a.S.A.X.PObj.levelVal 1 x) := by
  ext z
  rw [F.mem_partSet_iff]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, (congrArg Sigma.fst (hc (F.e k w))).symm⟩
  · rintro ⟨w, h⟩
    obtain ⟨ζ, rfl⟩ := c.φ.φ.surjective z
    refine ⟨ζ, (F.mem_range_iff_fst k ζ).2 ⟨w, h.trans (congrArg Sigma.fst (hc ζ))⟩, rfl⟩

set_option maxHeartbeats 1600000 in
-- the buildings are those of the trivializations
/-- **Compatible charts centred at another object `x₁`**, whose parts over `x₁` are the parts of the given system. The building at the centre is the building over `x₁` in the given chart, by an isomorphism `g` which maps the parts to the parts. -/
theorem exists_recentre [Finite 𝒦] (F : UnionSetup a x 𝒦) {x₁ : a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x₁ ∈ a.S.A.X.PObj.smoothSet) (hV : a.S.A.X.PObj.levelVal 1 x₁ ∈ F.T.V) (hcyl : ∀ z, ¬ (F.T.bld (a.S.A.X.PObj.levelVal 1 x₁)).data.IsTrivialCyl z)
    (hp : ∀ k, (F.T.bld (a.S.A.X.PObj.levelVal 1 x₁)).data.IsPart (F.partSet k (a.S.A.X.PObj.levelVal 1 x₁)) 0 0) :
    ∃ (F' : UnionSetup a x₁ 𝒦) (g : Building.Iso (bld F'.hB) (F.T.bld (a.S.A.X.PObj.levelVal 1 x₁))), (∀ k, g.φ.φ '' range (F'.e k) = F.partSet k (a.S.A.X.PObj.levelVal 1 x₁)) ∧
      ∀ k, (ChartTriv.unitIso F'.T F.T F'.T.mem hV).φ.φ '' F'.partSet k (a.S.A.X.PObj.levelVal 1 x₁) = F.partSet k (a.S.A.X.PObj.levelVal 1 x₁) := by
  obtain ⟨F₀, g, hg⟩ := exists_unionSetup hx F.T hV (Building.Iso.refl _) (F.bld_top _) hcyl hp fun z => F.exists_mem_partSet z
  -- the parts at the centre
  have hgr : ∀ k, g.φ.φ '' range (F₀.e k) = F.partSet k (a.S.A.X.PObj.levelVal 1 x₁) := fun k => by
    obtain ⟨gk, hk⟩ := hg k
    refine Eq.trans ?_ ((F.T.bld (a.S.A.X.PObj.levelVal 1 x₁)).dom.range_incl (hp k).clopen)
    exact (range_comp _ _).symm.trans ((congrArg range (funext fun y => (hk y).symm)).trans (gk.φ.φ.surjective.range_comp (Building.partIncl (hp k))))
  obtain ⟨c, hc⟩ := exists_isoCenter_at F₀.X (F₀.T.pt (a.S.A.X.PObj.levelVal 1 x₁)).2 F₀.centred
  -- the automorphism belongs to a morphism
  obtain ⟨φ, h1, h2, h3⟩ := ChartTriv.exists_morIso_eq (T := F₀.T) (T' := F.T) F₀.T.mem hV (c.symm.trans g)
  obtain ⟨t', j, j1, j2⟩ := F₀.t.exists_along φ h1 h2
  let F' : UnionSetup a x₁ 𝒦 := { F₀ with t := t' }
  refine ⟨F', g, hgr, fun k => ?_⟩
  have h4 : j.trans (ChartTriv.unitIso F'.T F.T F'.T.mem hV) = c.symm.trans g := by
    rw [← h3]
    refine ChartTriv.IsMorIso.eq_morIso fun w h k1 k2 => ?_
    have h5 := ChartTriv.isMorIso_morIso (T := F₀.T) (T' := F'.T) (h1 := h1) (h2 := h2) (hy := F₀.T.mem) (hy' := F'.T.mem) w h k1 k2
    rw [Building.Iso.act_trans, j2]
    exact (congrArg _ h5).trans (ChartTriv.unitIso_act F'.T.mem hV _)
  have hc' : ∀ ζ, (c.trans j).φ.φ ζ = ChartData.pr (X := F'.X) (F'.T.pt (a.S.A.X.PObj.levelVal 1 x₁)).1 ζ := fun ζ => (congrArg j.φ.φ (hc ζ)).trans (j1 ζ)
  rw [← F'.partSet_centre k hc', ← hgr k, ← image_comp]
  refine congrArg (· '' range (F₀.e k)) (funext fun ζ => ?_)
  have h5 := congrArg (fun f : Building.Iso _ _ => f.φ.φ (c.φ.φ ζ)) h4
  exact h5.trans (congrArg g.φ.φ (c.φ.φ.symm_apply_apply ζ))

end UnionSetup

end SFT
