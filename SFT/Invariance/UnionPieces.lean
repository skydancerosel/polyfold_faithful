import SFT.Invariance.UnionSetup
import SFT.Invariance.BlockUnion
import SFT.Invariance.MarkedOpen
import SFT.Invariance.FloorGermCompare
import SFT.Lift.MorphismGerm

/-!
# The parts of a building in two systems of compatible charts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14 and 15; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 7.1.3 and §13.5.

Over an object `y` near `x₁` there are the buildings of two charts, and one isomorphism between them, which belongs to the unit of `y`. These isomorphisms are a core-smooth family; so the bijection of the pieces is constant near `x₁`.

* `ChartTriv.unitIso`: the isomorphism between the buildings over `y` in two trivializations.
* **`ChartTriv.exists_pieces_unitIso`**: near `x₁` it maps the piece `c` to the piece `e(c)`, with a constant `e`.
* `UnionSetup.mem_partSet_iff`: a part of the building over `y` is a union of pieces, which do not depend on `y`.
* **`UnionSetup.eventually_image_partSet`**: if the isomorphism maps the part `k` of one system to the part `k` of the other one at `x₁`, then it does so near `x₁`.
* `Building.restrIso`: the restriction of an isomorphism to a part. **`RestrictsToPart.exists_mor`**: two restrictions to the same part differ by a morphism.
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

/-! ## 1. The restriction of an isomorphism to a part -/

namespace Building

variable {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) {W : Set α.dom.S} {W' : Set β.dom.S} (hp : α.data.IsPart W 0 0) (hp' : β.data.IsPart W' 0 0) (hW : f.φ.φ '' W = W')

include hW in
private theorem image_restr : (fun y => f.φ.φ (partIncl hp y)) '' univ = range (partIncl hp') := by
  refine image_univ.trans ((range_comp f.φ.φ _).trans ((congrArg (image f.φ.φ) (α.dom.range_incl hp.clopen)).trans (hW.trans (β.dom.range_incl hp'.clopen).symm)))

/-- **The restriction of an isomorphism to a part.** -/
def restrIso : Iso (part hp) (part hp') := isoOfAgree (agree_part hp) (agree_part hp') f (image_restr f hp hp' hW)

theorem restrIso_apply (y : (part hp).dom.S) : partIncl hp' ((restrIso f hp hp' hW).φ.φ y) = f.φ.φ (partIncl hp y) := isoOfAgree_apply _ _ _ _ y

theorem restrIso_D (y : (part hp).dom.S) (v : E2) : (restrIso f hp hp' hW).φ.D y v = f.φ.D (partIncl hp y) v := by
  set g := restrIso f hp hp' hW
  have hA := agree_part hp
  have hA' := agree_part hp'
  have a1 := tm_comp (X := (part hp).dom) (Y := (part hp').dom) (Z := β.dom) (g := partIncl hp') (f := g.φ.φ) (x := y) (hA'.emb.mdiff _) (g.φ.φ.contMDiff.mdifferentiableAt (by simp)) v
  have a2 := tm_comp (X := (part hp).dom) (Y := α.dom) (Z := β.dom) (g := f.φ.φ) (f := partIncl hp) (x := y) (f.φ.φ.contMDiff.mdifferentiableAt (by simp)) (hA.emb.mdiff _) v
  have a3 : (fun y => partIncl hp' (g.φ.φ y)) = fun y => f.φ.φ (partIncl hp y) := funext (restrIso_apply f hp hp' hW)
  have a4 : tm (part hp').dom β.dom (partIncl hp') (g.φ.φ y) (g.φ.D y v) = g.φ.D y v := congrArg (fun L : E2 →L[ℝ] E2 => L (g.φ.D y v)) (NodedSurface.tm_incl β.dom hp'.clopen (g.φ.φ y))
  have a5 : tm (part hp).dom α.dom (partIncl hp) y v = v := congrArg (fun L : E2 →L[ℝ] E2 => L v) (NodedSurface.tm_incl α.dom hp.clopen y)
  rw [a3] at a1
  rw [a5] at a2
  exact a4.symm.trans (a1.symm.trans a2)

/-- **The restriction of the forms commutes with the isomorphisms.** -/
theorem restrIso_act (e : α.mu δ 0) : (restrIso f hp hp' hW).act 0 (partForm hp e) = partForm hp' (f.act 0 e) := by
  refine Subtype.ext (funext fun z => ContinuousLinearMap.ext fun w => ?_)
  obtain ⟨y, rfl⟩ := (restrIso f hp hp' hW).φ.φ.surjective z
  obtain ⟨v, rfl⟩ : ∃ v, (restrIso f hp hp' hW).φ.D y v = w := (LinearMap.injective_iff_surjective (f := ((restrIso f hp hp' hW).φ.D y : E2 →ₗ[ℝ] E2))).1 ((restrIso f hp hp' hW).φ.D_injective y) w
  refine ((restrIso f hp hp' hW).act_apply_φ (partForm hp e) y v).trans ?_
  have e1 : (partForm hp e).1 y v = e.1 (partIncl hp y) v := rfl
  have e2 : (partForm hp' (f.act 0 e)).1 ((restrIso f hp hp' hW).φ.φ y) ((restrIso f hp hp' hW).φ.D y v) = (f.act 0 e).1 (partIncl hp' ((restrIso f hp hp' hW).φ.φ y)) ((restrIso f hp hp' hW).φ.D y v) := rfl
  refine e1.trans (Eq.trans ?_ e2.symm)
  rw [restrIso_D f hp hp' hW y v]
  exact (f.act_apply_φ e (partIncl hp y) v).symm.trans (congrArg (fun z => (f.act 0 e).1 z (f.φ.D (partIncl hp y) v)) (restrIso_apply f hp hp' hW y).symm)

end Building

/-! ## 2. The isomorphism of the unit -/

namespace ChartTriv

/-- **The isomorphism between the buildings over `y` in two trivializations.** -/
def unitIso {x₀ x₀' : a.S.A.Obj} (T : ChartTriv a x₀) (T' : ChartTriv a x₀') {y : a.S.A.Obj} (hy : y ∈ T.V) (hy' : y ∈ T'.V) : (T.bld y).Iso (T'.bld y) :=
  morIso (T := T) (T' := T') (a.S.A.X.unit y) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) hy hy'

/-- The isomorphism carries the forms of a vector to each other. -/
theorem unitIso_act {x₀ x₀' : a.S.A.Obj} {T : ChartTriv a x₀} {T' : ChartTriv a x₀'} {y : a.S.A.Obj} (hy : y ∈ T.V) (hy' : y ∈ T'.V) (w : a.S.A.P ⁻¹' {y}) : (unitIso T T' hy hy').act 0 (T.form y w) = T'.form y w := by
  have h1 : a.S.A.P w.1 = a.S.A.X.src (a.S.A.X.unit y) := w.2.trans (a.S.A.X.src_unit y).symm
  have h2 : a.S.A.E.μ ⟨(a.S.A.X.unit y, w.1), h1⟩ = w.1 := by
    have h3 : a.S.A.E.μ ⟨(a.S.A.X.unit (a.S.A.P w.1), w.1), (a.S.A.X.src_unit _).symm⟩ = w.1 := a.S.A.E.μ_unit w.1
    exact (a.S.A.E.μ_congr (q := ⟨(a.S.A.X.unit y, w.1), h1⟩) (q' := ⟨(a.S.A.X.unit (a.S.A.P w.1), w.1), (a.S.A.X.src_unit _).symm⟩) (Prod.ext (congrArg a.S.A.X.unit w.2.symm) rfl)).trans h3
  exact (isMorIso_morIso (T := T) (T' := T') (h1 := a.S.A.X.src_unit y) (h2 := a.S.A.X.tgt_unit y) (hy := hy) (hy' := hy') w.1 h1 w.2 ((congrArg a.S.A.P h2).trans w.2)).trans (congrArg (T'.form y) (Subtype.ext h2))

/-- **Near `x₁` the isomorphisms map the piece `c` to the piece `e(c)`**, with one bijection `e`. -/
theorem exists_pieces_unitIso {x₀ x₀' x₁ : a.S.A.Obj} (T : ChartTriv a x₀) (T' : ChartTriv a x₀') (hx : x₁ ∈ T.V) (hx' : x₁ ∈ T'.V) :
    ∃ e : T.i.X.I ≃ T'.i.X.I, ∀ᶠ y in 𝓝 x₁, ∀ (hy : y ∈ T.V) (hy' : y ∈ T'.V) (z : (T.bld y).dom.S), ((unitIso T T' hy hy').φ.φ z).1 = e z.1 := by
  have key : ∀ σ : a.S.A.Mor, ∀ (h1 : a.S.A.X.src σ ∈ T.V) (h2 : a.S.A.X.tgt σ ∈ T'.V), ∃ e : T.i.X.I ≃ T'.i.X.I, ∀ᶠ φ in 𝓝 σ, ∀ (y y' : a.S.A.Obj) (e₁ : a.S.A.X.src φ = y) (e₂ : a.S.A.X.tgt φ = y') (hy : y ∈ T.V) (hy' : y' ∈ T'.V) (z : (T.bld y).dom.S),
      ((morIso (T := T) (T' := T') φ e₁ e₂ hy hy').φ.φ z).1 = e z.1 := by
    intro σ h1 h2
    obtain ⟨S, Φ, hS, hxS, hs, hΦ, hev⟩ := exists_morGerm T T' h1 h2
    obtain ⟨N, hN, hxN, -, P, i1, i2, i3, θ, hθ, hiso⟩ := hΦ _ hxS
    obtain ⟨e, he, -⟩ := smoothFamilyAt_iff (hp := fun x => (trSrc (Φ x)).down.2) (hp' := fun x => (trTgt (Φ x)).down.2) (Φ := fun x => trIso (Φ x)) |>.1 (hiso _ hxS hxN)
    refine ⟨e, ?_⟩
    have hc : ContinuousAt (fun φ => T.ψ (a.S.A.X.src φ)) σ :=
      (T.iso.base.isScSmoothOn.continuousOn.continuousAt (T.iso.base.isOpen_source.mem_nhds h1)).comp (f := a.S.A.X.src) a.S.A.X.continuous_src.continuousAt
    filter_upwards [hc.eventually he, hev] with φ b1 b2 y y' e₁ e₂ hy hy' z
    subst e₁ e₂
    rw [b2 hy hy'] at b1
    obtain ⟨c, ζ, rfl⟩ := exists_incl (T.pt (a.S.A.X.src φ)).2 z
    obtain ⟨ζ', h3⟩ := b1 c ζ
    exact congrArg Sigma.fst h3
  obtain ⟨e, he⟩ := key (a.S.A.X.unit x₁) (by rw [a.S.A.X.src_unit]; exact hx) (by rw [a.S.A.X.tgt_unit]; exact hx')
  exact ⟨e, (a.S.A.X.continuous_unit.continuousAt.eventually he).mono fun y hy h1 h2 z => hy y y (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) h1 h2 z⟩

end ChartTriv

/-! ## 3. The parts as unions of pieces -/

/-- Every piece of the glued surface has a point. -/
theorem exists_point_piece {X : ChartData δ} (p : X.Sp 0) (c : X.I) : ∃ z : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S, z.1 = c :=
  ⟨ChartData.incl p c (pj p c (dom_nonempty (𝒟 := X.disks c) (c := (gpar p c).toPlumbing)).some), rfl⟩

namespace UnionSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒦 : Type}

/-- The image of a part consists of whole pieces. -/
theorem mem_range_iff_fst (F : UnionSetup a x 𝒦) (k : 𝒦) (ζ : (NodedSurface.sigma F.Y).S) : ζ ∈ range (F.e k) ↔ ∃ w, (F.e k w).1 = ζ.1 := by
  refine ⟨fun ⟨w, h⟩ => ⟨w, congrArg Sigma.fst h⟩, fun ⟨w, h⟩ => ?_⟩
  have hi : ((F.𝔮 k).i : ℕ) = 0 := by have := (F.𝔮 k).i.2; have := F.top; omega
  have hA : BuildingData.Agree (F.e k) (bld (F.hC k)).data (bld F.hB).data 0 := by
    have h1 := (F.𝔮 k).agree
    rw [hi] at h1
    exact h1
  exact mem_range_of_pieceOf (α := bld F.hB) (a := bld (F.hC k)) hA F.top ((pieceOf_sigma (F.e k w) ζ).2 h)

/-- **The part `k` of the building over `y` is a union of pieces**, which do not depend on `y`. -/
theorem mem_partSet_iff (F : UnionSetup a x 𝒦) (k : 𝒦) {y : a.S.A.Obj} (z : (F.T.bld y).dom.S) : z ∈ F.partSet k y ↔ ∃ w, (F.e k w).1 = z.1 := by
  constructor
  · rintro ⟨ζ, ⟨⟨w, rfl⟩, -⟩, rfl⟩
    exact ⟨w, rfl⟩
  · rintro ⟨w, h⟩
    obtain ⟨ζ, hζ, rfl⟩ := F.X.exists_pr (F.T.pt y).1 z
    exact ⟨ζ, ⟨(F.mem_range_iff_fst k ζ).2 ⟨w, h⟩, hζ⟩, rfl⟩

set_option maxHeartbeats 1600000 in
-- the buildings are those of the trivializations
/-- **The parts of two systems of charts correspond to each other near `x₁`, if they do at `x₁`.** -/
theorem eventually_image_partSet {x' : a.S.A.X.PObj.Level 1} (F : UnionSetup a x 𝒦) (F' : UnionSetup a x' 𝒦) {x₁ : a.S.A.Obj} (hx : x₁ ∈ F.T.V) (hx' : x₁ ∈ F'.T.V) {k : 𝒦} (h : (ChartTriv.unitIso F.T F'.T hx hx').φ.φ '' F.partSet k x₁ = F'.partSet k x₁) :
    ∀ᶠ y in 𝓝 x₁, ∀ (hy : y ∈ F.T.V) (hy' : y ∈ F'.T.V), (ChartTriv.unitIso F.T F'.T hy hy').φ.φ '' F.partSet k y = F'.partSet k y := by
  obtain ⟨e, he⟩ := ChartTriv.exists_pieces_unitIso F.T F'.T hx hx'
  have h0 := he.self_of_nhds hx hx'
  -- the bijection maps the pieces of the part to the pieces of the part
  have hI : ∀ c : F.X.I, (∃ w, (F.e k w).1 = c) ↔ ∃ w, (F'.e k w).1 = e c := fun c => by
    obtain ⟨z, rfl⟩ := exists_point_piece (F.T.pt x₁).1 c
    rw [← F.mem_partSet_iff k z, ← h0 z]
    refine Iff.trans ?_ (F'.mem_partSet_iff k _)
    rw [← h]
    exact ((ChartTriv.unitIso F.T F'.T hx hx').φ.φ.injective.mem_set_image).symm
  filter_upwards [he] with y hy h1 h2
  ext z'
  obtain ⟨z, rfl⟩ := (ChartTriv.unitIso F.T F'.T h1 h2).φ.φ.surjective z'
  refine ((ChartTriv.unitIso F.T F'.T h1 h2).φ.φ.injective.mem_set_image).trans ?_
  rw [F.mem_partSet_iff, hI, ← hy h1 h2 z]
  exact (F'.mem_partSet_iff k _).symm

end UnionSetup

/-! ## 4. Two restrictions to the same part -/

/-- **Two restrictions to the same part differ by a morphism.** Let the vectors over `y` be restricted to the part `W` in one trivialization and to `W'` in the other one, where `W'` is the image of `W` under the isomorphism of the unit. Then there is a morphism `z' → z` which carries the second restriction of each vector to the first one. -/
theorem RestrictsToPart.exists_mor {x₀ x₀' x₁ x₁' : a.S.A.Obj} {T : ChartTriv a x₀} {T' : ChartTriv a x₀'} {T₁ : ChartTriv a x₁} {T₁' : ChartTriv a x₁'} {y z z' : a.S.A.Obj} (hy : y ∈ T.V) (hy' : y ∈ T'.V) (hz : z ∈ T₁.V) (hz' : z' ∈ T₁'.V) {W : Set (T.bld y).dom.S} {W' : Set (T'.bld y).dom.S}
    (hW : (ChartTriv.unitIso T T' hy hy').φ.φ '' W = W') {Rel Rel' : a.S.A.W → a.S.A.W → Prop} (h : RestrictsToPart T T₁ y z W Rel) (h' : RestrictsToPart T' T₁' y z' W' Rel') :
    ∃ φ : a.S.A.Mor, a.S.A.X.src φ = z' ∧ a.S.A.X.tgt φ = z ∧ ∀ w, a.S.A.P w = y → ∃ (w₁ w₂ : a.S.A.W) (h2 : a.S.A.P w₂ = a.S.A.X.src φ), Rel w w₁ ∧ Rel' w w₂ ∧ a.S.A.E.μ ⟨(φ, w₂), h2⟩ = w₁ := by
  obtain ⟨hs, f, hf⟩ := h
  obtain ⟨hs', f', hf'⟩ := h'
  let g := ChartTriv.unitIso T T' hy hy'
  let k := restrIso g hs hs' hW
  obtain ⟨φ, h1, h2, h3⟩ := ChartTriv.exists_morIso_eq (T := T₁') (T' := T₁) hz' hz (f'.symm.trans (k.symm.trans f))
  refine ⟨φ, h1, h2, fun w hw => ?_⟩
  obtain ⟨w₁, r1, e1⟩ := hf ⟨w, hw⟩
  obtain ⟨w₂, r2, e2⟩ := hf' ⟨w, hw⟩
  have h4 : a.S.A.P w₂.1 = a.S.A.X.src φ := w₂.2.trans h1.symm
  have h5 : a.S.A.P (a.S.A.E.μ ⟨(φ, w₂.1), h4⟩) = z := (a.S.A.E.P_μ _).trans h2
  refine ⟨w₁.1, w₂.1, h4, r1, r2, congrArg Subtype.val (T₁.form_injective hz (a₁ := ⟨_, h5⟩) (a₂ := w₁) ?_)⟩
  have h6 := ChartTriv.isMorIso_morIso (T := T₁') (T' := T₁) (h1 := h1) (h2 := h2) (hy := hz') (hy' := hz) w₂.1 h4 w₂.2 h5
  rw [h3] at h6
  refine h6.symm.trans (Eq.trans ?_ e1.symm)
  have h7 : T₁'.form z' ⟨w₂.1, w₂.2⟩ = f'.act 0 (k.act 0 (partForm hs (T.form y ⟨w, hw⟩))) :=
    e2.trans (congrArg (f'.act 0) ((congrArg (partForm hs') (ChartTriv.unitIso_act hy hy' ⟨w, hw⟩).symm).trans (restrIso_act g hs hs' hW _).symm))
  rw [h7, Iso.act_trans, Iso.act_trans, Iso.act_symm, Iso.act_symm, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

end SFT
