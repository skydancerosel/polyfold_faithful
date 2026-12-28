import SFT.Invariance.FloorGermCompare
import SFT.Invariance.JoinFloors
import SFT.Invariance.FloorGermStab
import SFT.Perturbation.ProductPositionCylVar

/-!
# The isomorphisms of the floors which belong to a germ of variations

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.6–1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14 and 18.3.

A germ of variations of a building with two floors relates the forms over the building to the forms over its parts. Let `i` be the inclusion of a building `w` as a floor of the building over `x`. The germ determines one isomorphism `f` of `w` with the building over the part: the one for which the vector over the part which is related to a vector over `x` has the form
`f_*(i^* ε)`. An automorphism of the part which acts trivially on all `(0,1)`-forms is the identity, so `f` is unique.

* `Building.partForm_surjective`: every form over a part is a restriction.
* `IsFloorIso`: the condition on `f`. **`IsFloorIso.unique`**, **`RestrictsToFloor.exists_isFloorIso`**: there is exactly one.
* **`IsFloorIso.change`**: the isomorphisms which belong to two germs differ by the morphism `σ` of the change of the germs.
* **`IsFloorGerm.exists_isFloorIso`**: for a germ whose parts are the floors, and an isomorphism `Φ` of the joined building with the building over `x`, the isomorphisms `f_v`, `f_u` of the floors which belong to the germ and to `Φ`. They do not depend on a functional on the tangent space.
* **`IsFloorIso.eq_trans_v`**, **`IsFloorIso.eq_trans_u`**: for every change `Δ` of the germs, `f_v = f_v' σ_v` and `f_u = f_u' σ_u`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Restrictions of forms -/

/-- **Every form over a part is the restriction of a form over the building**, for instance of its extension by `0`. -/
theorem Building.partForm_surjective {α : Building H 3 (δ.δ 0).δ} {W : Set α.dom.S} {l h : ℕ} (hp : α.data.IsPart W l h) : Surjective (partForm hp) := by
  intro e
  let U : TopologicalSpace.Opens α.dom.S := ⟨W, hp.clopen.2⟩
  have hU : IsClosed (U : Set α.dom.S) := hp.clopen.1
  have hap : ∀ y, EndSystem.EmbCompat.ext0 (X := α.dom) (pval (U := U) hU) e.1 (pval (U := U) hU y) = e.1 y := fun y => EndSystem.EmbCompat.ext0_apply pval_injective e.1 y
  have hoff : ∀ z ∉ U, EndSystem.EmbCompat.ext0 (X := α.dom) (pval (U := U) hU) e.1 z = 0 := fun z hz => EndSystem.EmbCompat.ext0_off e.1 (by rintro ⟨y, rfl⟩; exact hz (pval_mem y))
  suffices hm : EndSystem.EmbCompat.ext0 (X := α.dom) (pval (U := U) hU) e.1 ∈ α.mu δ 0 from ⟨⟨_, hm⟩, Subtype.ext (funext hap)⟩
  refine mem_along_of_local (W := (α.restrict le_rfl (δ.δ 0).pos hp).ends δ) (u := (α.restrict le_rfl (δ.δ 0).pos hp).data.u) e.2 (fun y hy => ?_) fun y => ?_
  · by_cases hyU : y ∈ U
    · obtain ⟨y, rfl⟩ := exists_pval (hU := hU) hyU
      exact (hap y).trans (e.2.1.zero y ((mem_pts_restrict hp y).2 hy))
    · exact hoff y hyU
  · by_cases hyU : y ∈ U
    · obtain ⟨y, rfl⟩ := exists_pval (hU := hU) hyU
      obtain ⟨Θ, t1, t2⟩ := exists_partInv (hU := hU) y
      have hn : ∀ᶠ z in 𝓝 (pval hU y), z ∈ U := U.isOpen.mem_nhds (pval_mem y)
      refine Or.inr ⟨Θ, (t2 y).1, by rw [t1]; exact mem_pts_restrict hp y, fun _ => by rw [t1]; rfl, hn.mono fun z hz _ => ?_, hn.mono fun z hz => ?_⟩
      · obtain ⟨z, rfl⟩ := exists_pval (hU := hU) hz
        rw [t1]; rfl
      · obtain ⟨z, rfl⟩ := exists_pval (hU := hU) hz
        exact (hap z).trans (((congrArg (fun L : E2 →L[ℝ] E2 => (e.1 (Θ (pval hU z))).comp L) (t2 z).2).trans ((ContinuousLinearMap.comp_id _).trans (congrArg e.1 (t1 z)))).symm)
    · exact Or.inl ((show ∀ᶠ z in 𝓝 y, z ∉ U from hU.isOpen_compl.mem_nhds hyU).mono hoff)

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ}

/-! ## 2. The isomorphism which belongs to a relation of the forms -/

section Def

variable {x x' y y' : R.S.A.Obj} {w : Building H 3 (δ.δ 0).δ}

/-- **The isomorphism `f` of `w` belongs to the inclusion `i` of `w` as the floor `s` and to the relation `Rel`**: every vector over `y` with the form `ε` is related to a vector over `y'` with the form `f_*(i^* ε)`. Here `i^* ε` is the restriction to the floor, without its trivial cylinders, carried to `w` by the isomorphism `g` which is induced by `i`. -/
def IsFloorIso (T : ChartTriv R x) (T' : ChartTriv R x') (y y' : R.S.A.Obj) (s : ℕ) (Rel : R.S.A.W → R.S.A.W → Prop) (i : w.dom.S → (T.bld y).dom.S) (f : Building.Iso w (T'.bld y')) : Prop :=
  ∃ (hs : s ≤ (T.bld y).data.top) (g : Building.Iso w ((T.bld y).floorBlock hs)), (∀ z, Building.partIncl ((T.bld y).isPart_floorPart hs) (g.φ.φ z) = i z) ∧
    ∀ a : R.S.A.P ⁻¹' {y}, ∃ a' : R.S.A.P ⁻¹' {y'}, Rel a a' ∧ T'.form y' a' = f.act 0 (g.symm.act 0 (partForm ((T.bld y).isPart_floorPart hs) (T.form y a)))

variable {T : ChartTriv R x} {T' : ChartTriv R x'} {s : ℕ} {Rel : R.S.A.W → R.S.A.W → Prop} {i : w.dom.S → (T.bld y).dom.S}

/-- **It exists** if the vectors are related by the restriction to the floor `s`, and `i` is the composition of the inclusion `i₁` of `w` as the floor `s` of a building `β` with an isomorphism `Φ` of `β` with the building over `y`. -/
theorem RestrictsToFloor.exists_isFloorIso (h : RestrictsToFloor T T' y y' s Rel) {β : Building H 3 (δ.δ 0).δ} {i₁ : w.dom.S → β.dom.S} (hi : BuildingData.Agree i₁ w.data β.data s) (Φ : Building.Iso β (T.bld y)) (hr : range (fun z => Φ.φ.φ (i₁ z)) = (T.bld y).floorPart s) :
    ∃ f : Building.Iso w (T'.bld y'), IsFloorIso T T' y y' s Rel (fun z => Φ.φ.φ (i₁ z)) f := by
  obtain ⟨hs, f₀, h₀⟩ := h
  have hr' : (fun z => Φ.φ.φ (i₁ z)) '' univ = range (Building.partIncl ((T.bld y).isPart_floorPart hs)) := image_univ.trans (hr.trans ((T.bld y).dom.range_incl ((T.bld y).isPart_floorPart hs).clopen).symm)
  refine ⟨(isoOfAgree hi (agree_part ((T.bld y).isPart_floorPart hs)) Φ hr').trans f₀, hs, isoOfAgree hi (agree_part ((T.bld y).isPart_floorPart hs)) Φ hr',
    isoOfAgree_apply hi (agree_part ((T.bld y).isPart_floorPart hs)) Φ hr', fun a => ?_⟩
  obtain ⟨a', h1, h2⟩ := h₀ a
  refine ⟨a', h1, h2.trans ?_⟩
  rw [Iso.act_trans, Iso.act_symm, LinearEquiv.apply_symm_apply]

/-- **It is unique** if a vector over `y` is related to one vector over `y'` only. -/
theorem IsFloorIso.unique (hy : y ∈ T.V) (hR : ∀ (a : R.S.A.P ⁻¹' {y}) (b b' : R.S.A.P ⁻¹' {y'}), Rel a b → Rel a b' → b = b') {f f' : Building.Iso w (T'.bld y')} (h : IsFloorIso T T' y y' s Rel i f) (h' : IsFloorIso T T' y y' s Rel i f') : f = f' := by
  obtain ⟨hs, g, hg, h1⟩ := h
  obtain ⟨hs', g', hg', h1'⟩ := h'
  obtain rfl : g = g' := Building.Iso.ext (NodedSurface.Iso.ext fun z => (agree_part ((T.bld y).isPart_floorPart hs)).emb.injective ((hg z).trans (hg' z).symm))
  refine Building.Iso.eq_of_act fun e => ?_
  obtain ⟨e₁, he₁⟩ := Building.partForm_surjective ((T.bld y).isPart_floorPart hs) (g.act 0 e)
  obtain ⟨a, rfl⟩ := ChartTriv.exists_form_eq hy e₁
  have h2 : g.symm.act 0 (partForm ((T.bld y).isPart_floorPart hs) (T.form y a)) = e := by
    rw [he₁, Iso.act_symm, LinearEquiv.symm_apply_apply]
  obtain ⟨b, r1, e1⟩ := h1 a
  obtain ⟨b', r2, e2⟩ := h1' a
  rw [h2] at e1 e2
  rw [← e1, ← e2, hR a b b' r1 r2]

/-- **The change of the relation.** Let `Rel'` be another relation, with the trivialization `T₁` at `y`, and let `σ : y₁' → y'` carry each vector which is `Rel'`-related to `a` to one which is `Rel`-related to `a`. If `f'` belongs to `Rel'`, then `f'` followed by the isomorphism of `σ` belongs to `Rel`. -/
theorem IsFloorIso.change {x₁ x₁' y₁' : R.S.A.Obj} {T₁ : ChartTriv R x₁} {T₁' : ChartTriv R x₁'} {Rel' : R.S.A.W → R.S.A.W → Prop} (hy : y ∈ T.V) (hy₁ : y ∈ T₁.V) {f' : Building.Iso w (T₁'.bld y₁')}
    (h : IsFloorIso T₁ T₁' y y₁' s Rel' (fun z => (ChartTriv.morIso (T := T) (T' := T₁) (R.S.A.X.unit y) (R.S.A.X.src_unit y) (R.S.A.X.tgt_unit y) hy hy₁).φ.φ (i z)) f')
    {σ : R.S.A.Mor} (h1 : R.S.A.X.src σ = y₁') (h2 : R.S.A.X.tgt σ = y') (hz : y₁' ∈ T₁'.V) (hz' : y' ∈ T'.V)
    (hσ : ∀ (a : R.S.A.P ⁻¹' {y}) (b : R.S.A.P ⁻¹' {y₁'}) (hb : R.S.A.P b.1 = R.S.A.X.src σ), Rel' a b → Rel a (R.S.A.E.μ ⟨(σ, b.1), hb⟩)) :
    IsFloorIso T T' y y' s Rel i (f'.trans (ChartTriv.morIso (T := T₁') (T' := T') σ h1 h2 hz hz')) := by
  obtain ⟨hs₁, g₁, hg₁, h3⟩ := h
  set t := ChartTriv.morIso (T := T) (T' := T₁) (R.S.A.X.unit y) (R.S.A.X.src_unit y) (R.S.A.X.tgt_unit y) hy hy₁ with ht
  have hs : s ≤ (T.bld y).data.top := hs₁.trans t.top.le
  have htf : ∀ w : R.S.A.P ⁻¹' {y}, t.act 0 (T.form y w) = T₁.form y w := fun w => by
    have h1 : R.S.A.P w.1 = R.S.A.X.src (R.S.A.X.unit y) := w.2.trans (R.S.A.X.src_unit y).symm
    have h2 : R.S.A.E.μ ⟨(R.S.A.X.unit y, w.1), h1⟩ = w.1 := by
      have h3 : R.S.A.E.μ ⟨(R.S.A.X.unit (R.S.A.P w.1), w.1), (R.S.A.X.src_unit _).symm⟩ = w.1 := R.S.A.E.μ_unit w.1
      exact (R.S.A.E.μ_congr (q := ⟨(R.S.A.X.unit y, w.1), h1⟩) (q' := ⟨(R.S.A.X.unit (R.S.A.P w.1), w.1), (R.S.A.X.src_unit _).symm⟩) (Prod.ext (congrArg R.S.A.X.unit w.2.symm) rfl)).trans h3
    exact (ChartTriv.isMorIso_morIso (T := T) (T' := T₁) (h1 := R.S.A.X.src_unit y) (h2 := R.S.A.X.tgt_unit y) (hy := hy) (hy' := hy₁) w.1 h1 w.2 ((congrArg R.S.A.P h2).trans w.2)).trans (congrArg (T₁.form y) (Subtype.ext h2))
  let k := floorIso t hs hs₁
  refine ⟨hs, g₁.trans k.symm, fun z => ?_, fun a => ?_⟩
  · refine t.φ.φ.injective ((floorIso_apply t hs hs₁ (k.symm.φ.φ (g₁.φ.φ z))).symm.trans ?_)
    exact (congrArg (Building.partIncl ((T₁.bld y).isPart_floorPart hs₁)) (k.φ.φ_symm_apply (g₁.φ.φ z))).trans (hg₁ z)
  · obtain ⟨b, r1, e1⟩ := h3 a
    have hb : R.S.A.P b.1 = R.S.A.X.src σ := b.2.trans h1.symm
    have hb' : R.S.A.P (R.S.A.E.μ ⟨(σ, b.1), hb⟩) = y' := (R.S.A.E.P_μ _).trans h2
    refine ⟨⟨_, hb'⟩, hσ a b hb r1, ?_⟩
    have h6 := ChartTriv.isMorIso_morIso (T := T₁') (T' := T') (h1 := h1) (h2 := h2) (hy := hz) (hy' := hz') b.1 hb b.2 hb'
    refine h6.symm.trans ?_
    rw [Iso.act_trans]
    refine congrArg _ (e1.trans (congrArg (f'.act 0) ?_))
    have h7 : (g₁.trans k.symm).symm.act 0 (partForm ((T.bld y).isPart_floorPart hs) (T.form y a)) = g₁.symm.act 0 (k.act 0 (partForm ((T.bld y).isPart_floorPart hs) (T.form y a))) := by
      rw [Iso.act_symm, LinearEquiv.symm_apply_eq, Iso.act_trans, Iso.act_symm, Iso.act_symm, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
    rw [h7]
    exact congrArg (g₁.symm.act 0) ((congrArg (partForm ((T₁.bld y).isPart_floorPart hs₁)) (htf a).symm).trans (floorIso_act t hs hs₁ _).symm)

end Def

/-! ## 3. The isomorphisms which belong to a germ -/

section Germ

variable {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {x : R.S.A.X.PObj.Level 1} {T T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝒥 𝒥' : Type} {xb : 𝒥 → R.S.A.X.PObj.Level 1} {xb' : 𝒥' → R.S.A.X.PObj.Level 1}
  {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Tb' : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb' b))} {Y Y' : Type} {G : Y → ScBanach} {G' : Y' → ScBanach} {bv bu : 𝒥} {bv' bu' : 𝒥'}

/-- **The relation of the vectors over `x` with those over the part `x_b`** at the parameter `0` of the germ: the coordinate of `a'` is `n_b(0)` of the coordinate of `a`. -/
def VarGermRel (𝔤 : VarGerm R.S.A x xb G) (b : 𝒥) (a a' : R.S.A.W) : Prop := ((𝔤.cb b) a').2 = 𝔤.n b 0 (𝔤.c a).2

theorem VarGermRel.unique {𝔤 : VarGerm R.S.A x xb G} {b : 𝒥} (a : R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}) (c c' : R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 (xb b)}) (h : VarGermRel 𝔤 b a c) (h' : VarGermRel 𝔤 b a c') : c = c' :=
  (𝔤.cb b).fiberLin_injective (𝔤.memb b) (h.trans h'.symm)

/-- At the parameter `0` the germ restricts the forms over `x` to the floor. -/
theorem restrictsToFloor_zero {𝔤 : VarGerm R.S.A x xb G} {b : 𝒥} {s : ℕ} (h : ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), RestrictsToFloor T (Tb b) (𝔤.pt w) (𝔤.ptb b w) s fun a a' => ((𝔤.cb b) a').2 = 𝔤.n b w (𝔤.c a).2) :
    RestrictsToFloor T (Tb b) (R.S.A.X.PObj.levelVal 1 x) (R.S.A.X.PObj.levelVal 1 (xb b)) s (VarGermRel 𝔤 b) := by
  have h1 := h.self_of_nhds
  rw [𝔤.pt_zero, 𝔤.ptb_zero] at h1
  exact h1

/-- **The isomorphisms of the floors which belong to a germ whose parts are the floors, and to an isomorphism `Φ` of the joined building with the building over `x`.** For given `Φ` they are the only ones (`IsFloorIso.unique_germ`). -/
theorem IsFloorGerm.exists_isFloorIso {𝔤 : VarGerm R.S.A x xb G} (hg : IsFloorGerm hv hu M T Tb 𝔤 bv bu) (Φ : Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (T.bld (R.S.A.X.PObj.levelVal 1 x))) :
    ∃ (fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))) (fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))),
      IsFloorIso T (Tb bv) _ _ 0 (VarGermRel 𝔤 bv) (inLow Φ) fv ∧ IsFloorIso T (Tb bu) _ _ 1 (VarGermRel 𝔤 bu) (inUpp Φ) fu := by
  obtain ⟨fv, h1⟩ := (restrictsToFloor_zero hg.low).exists_isFloorIso (agree_joinLow hv hu M) Φ (range_inLow hg.nv Φ)
  obtain ⟨fu, h2⟩ := (restrictsToFloor_zero hg.upp).exists_isFloorIso (agree_joinUpp hv hu M) Φ (range_inUpp hg.nu Φ)
  exact ⟨fv, fu, h1, h2⟩

/-- **There is only one isomorphism which belongs to the germ.** -/
theorem IsFloorIso.unique_germ {𝔤 : VarGerm R.S.A x xb G} {b : 𝒥} {s : ℕ} {w : Building H 3 (δ.δ 0).δ} {i : w.dom.S → (T.bld (R.S.A.X.PObj.levelVal 1 x)).dom.S} {f f' : Building.Iso w ((Tb b).bld (R.S.A.X.PObj.levelVal 1 (xb b)))}
    (h : IsFloorIso T (Tb b) _ _ s (VarGermRel 𝔤 b) i f) (h' : IsFloorIso T (Tb b) _ _ s (VarGermRel 𝔤 b) i f') : f = f' := h.unique T.mem VarGermRel.unique h'

/-! ## 4. The change of the germ -/

variable {F : R.S.A.Obj → R.S.A.W} {𝔤 : PartGerm R.S.A F x xb G} {𝔤' : PartGerm R.S.A F x xb' G'} {hx : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {hxb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet} {hxb' : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) ∈ R.S.A.X.PObj.smoothSet}

/-- **A morphism which carries the restrictions of the forms of `𝔤'` to those of `𝔤` carries the relations to each other.** -/
theorem VarGermRel.push {b : 𝒥} {b' : 𝒥'} {σ : R.S.A.Mor} (h1 : R.S.A.X.src σ = R.S.A.X.PObj.levelVal 1 (xb' b')) (h2 : R.S.A.X.tgt σ = R.S.A.X.PObj.levelVal 1 (xb b))
    (hres : ∀ k, 𝔤.res hx hxb b ((𝔤'.point hx).transferK (𝔤.point hx) k) = crossK R.S.A.E σ h1 h2 (hxb' b') (hxb b) (𝔤'.pointb hxb' b') (𝔤.pointb hxb b) (𝔤'.res hx hxb' b' k))
    (a : R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 x}) (c : R.S.A.P ⁻¹' {R.S.A.X.PObj.levelVal 1 (xb' b')}) (hc : R.S.A.P c.1 = R.S.A.X.src σ) (h : VarGermRel 𝔤'.toVarGerm b' a c) : VarGermRel 𝔤.toVarGerm b a (R.S.A.E.μ ⟨(σ, c.1), hc⟩) := by
  have hk : ((𝔤'.point hx).c a.1).2 ∈ (𝔤'.point hx).K := (fiberMap_snd (𝔤'.point hx) (𝔤'.point hx) a.2).1
  have e1 := congrArg Subtype.val (hres ⟨_, hk⟩)
  have e2 := transferK_of_fibre (𝔤'.point hx) (𝔤.point hx) (w := a.1) a.2 (k := ⟨_, hk⟩) rfl
  have e3 := crossK_snd R.S.A.E σ h1 h2 (hxb' b') (hxb b) (𝔤'.pointb hxb' b') (𝔤.pointb hxb b) hc (𝔤'.res hx hxb' b' ⟨_, hk⟩) h.symm
  exact ((congrArg (𝔤.n b 0) e2).trans (e1.trans e3)).symm

variable {ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ} {ρ' : ↥(𝔤'.point hx).T →L[ℝ] ℝ}

/-- The transition of the trivializations at `x`, from `T` to `T'`. -/
def trivIso (T T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) : Building.Iso (T.bld (R.S.A.X.PObj.levelVal 1 x)) (T'.bld (R.S.A.X.PObj.levelVal 1 x)) := ChartTriv.morIso (T := T) (T' := T') (R.S.A.X.unit _) (R.S.A.X.src_unit _) (R.S.A.X.tgt_unit _) T.mem T'.mem

/-- **The isomorphisms of the lower floor for two germs differ by the morphism `σ_v` of every change of the germs.** Here `f_v` belongs to `𝔤`, `T` and `Φ`, and `f_v'` to `𝔤'`, `T'` and the same `Φ`, read in `T'`. -/
theorem IsFloorIso.eq_trans_v (Δ : GermChange 𝔤 𝔤' hx hxb hxb' ρ ρ' bu bv bu' bv') {Φ : Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (T.bld (R.S.A.X.PObj.levelVal 1 x))} {fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))} {fv' : Building.Iso v ((Tb' bv').bld (R.S.A.X.PObj.levelVal 1 (xb' bv')))}
    (h : IsFloorIso T (Tb bv) _ _ 0 (VarGermRel 𝔤.toVarGerm bv) (inLow Φ) fv) (h' : IsFloorIso T' (Tb' bv') _ _ 0 (VarGermRel 𝔤'.toVarGerm bv') (inLow (Φ.trans (trivIso T T'))) fv') :
    fv = fv'.trans (ChartTriv.morIso (T := Tb' bv') (T' := Tb bv) Δ.σv Δ.srcv Δ.tgtv (Tb' bv').mem (Tb bv).mem) :=
  h.unique_germ (IsFloorIso.change T.mem T'.mem h' Δ.srcv Δ.tgtv (Tb' bv').mem (Tb bv).mem (VarGermRel.push Δ.srcv Δ.tgtv Δ.res_v))

/-- **The same for the upper floor.** -/
theorem IsFloorIso.eq_trans_u (Δ : GermChange 𝔤 𝔤' hx hxb hxb' ρ ρ' bu bv bu' bv') {Φ : Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (T.bld (R.S.A.X.PObj.levelVal 1 x))} {fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))} {fu' : Building.Iso u ((Tb' bu').bld (R.S.A.X.PObj.levelVal 1 (xb' bu')))}
    (h : IsFloorIso T (Tb bu) _ _ 1 (VarGermRel 𝔤.toVarGerm bu) (inUpp Φ) fu) (h' : IsFloorIso T' (Tb' bu') _ _ 1 (VarGermRel 𝔤'.toVarGerm bu') (inUpp (Φ.trans (trivIso T T'))) fu') :
    fu = fu'.trans (ChartTriv.morIso (T := Tb' bu') (T' := Tb bu) Δ.σu Δ.srcu Δ.tgtu (Tb' bu').mem (Tb bu).mem) :=
  h.unique_germ (IsFloorIso.change T.mem T'.mem h' Δ.srcu Δ.tgtu (Tb' bu').mem (Tb bu).mem (VarGermRel.push Δ.srcu Δ.tgtu Δ.res_u))

end Germ

end SFT
