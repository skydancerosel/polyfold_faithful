import SFT.Lift.IsoForms
import SFT.Lift.OrderedDeco
import SFT.Lift.ChartMarkers
import SFT.Lift.DecoratedOrientation
import SFT.Perturbation.ProductPositionVariations

/-!
# The decorations of the buildings in the model of a representative

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Sections 15.1–15.5; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 8.3.1, 12.5.1, 12.5.4.

`a` is a representative of `∂̄_J̃`: a section functor of a strong bundle `W → X` over an ep-groupoid. In a trivialization `T` of `W` near an object, by a chart of the bundle `ℰ_J`, there is a building `T.bld y` over each object `y`.
A decoration at the object `y` is a decoration of this building. For the orientations one has to know how the morphisms of `X` act on the decorations, and to choose them continuously near an object.

* **`ChartTriv.existsUnique_iso`**: a morphism `φ : y → y'` of `X` belongs to exactly one isomorphism of the buildings `T.bld y → T'.bld y'`, for which `μ(φ, ·)` is the action on the forms. The uniqueness holds since the isomorphisms act
  effectively on the forms; an object has in general several isomorphisms which are the same on the objects near it.
* `ChartTriv.morIso`, `morIso_unit`, `morIso_comp`; `ChartTriv.decoIso`: the action on the decorations.
* `modelTriv a x`: a chosen trivialization near each object `x`. **`ModelDeco a bp x`**: the classes of the decorations at `x`. **`ModelDeco.act`**, `act_unit`, `act_comp`: the action of the morphisms.
* **`ModelDeco.loc T d y`**: the decoration at `y` near `x` which comes from the decoration `d` at `x` by the transport in the chart of `T`. `loc_self`.
* `ModelDeco.IsOrdered`, `exists_isOrdered`, `isOrdered_act_iff`, `isOrdered_loc_iff`: the lists in a fixed order of the orbits.
* **`isDecoratedOrientation_of_modelDeco`**: a function `o(x, d)` on the ordered decorations satisfies `IsDecoratedOrientation` as soon as (a) `φ_* o(x, d) = o(y, φ_* d)`, (b) `y ↦ o(y, d(y))` is continuous near `x`, `d(y)` the transport of a
  decoration at `x`, (c) `o(x, d)` does not depend on `d`.

The function `o` is not constructed here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold Polyfold.SBLocalization ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

/-! ## 1. The isomorphism of a morphism -/

namespace ChartTriv

variable {x x' x'' y y' y'' : a.S.A.Obj} (T : ChartTriv a x) (T' : ChartTriv a x') (T'' : ChartTriv a x'')

/-- **`f` is the isomorphism of the buildings which belongs to `φ : y → y'`**: its action on the forms is `μ(φ, ·)`. -/
def IsMorIso (φ : a.S.A.Mor) (f : (T.bld y).Iso (T'.bld y')) : Prop :=
  ∀ (w : a.S.A.W) (h : a.S.A.P w = a.S.A.X.src φ) (h1 : a.S.A.P w = y) (h2 : a.S.A.P (a.S.A.E.μ ⟨(φ, w), h⟩) = y'), f.act 0 (T.form y ⟨w, h1⟩) = T'.form y' ⟨a.S.A.E.μ ⟨(φ, w), h⟩, h2⟩

variable {T T' T''}

/-- **A morphism belongs to exactly one isomorphism.** For each single vector there is an isomorphism by the definition of the bundle; the isomorphisms are finitely many, and a real vector space is not a finite union of proper subspaces. -/
theorem existsUnique_iso {φ : a.S.A.Mor} (h1 : a.S.A.X.src φ = y) (h2 : a.S.A.X.tgt φ = y') (hy : y ∈ T.V) (hy' : y' ∈ T'.V) : ∃! f : (T.bld y).Iso (T'.bld y'), T.IsMorIso T' φ f := by
  subst h1 h2
  have hfin : Finite ((T.bld (a.S.A.X.src φ)).Iso (T'.bld (a.S.A.X.tgt φ))) := Building.finite_iso le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt _ _
  let G : a.S.A.P ⁻¹' {a.S.A.X.src φ} →ₗ[ℝ] a.S.A.P ⁻¹' {a.S.A.X.tgt φ} := (a.S.A.E.fiberMor φ).toLinearMap
  let p : (T.bld (a.S.A.X.src φ)).Iso (T'.bld (a.S.A.X.tgt φ)) → Submodule ℝ (a.S.A.P ⁻¹' {a.S.A.X.src φ}) := fun f =>
    LinearMap.eqLocus ((f.act 0).toLinearMap.comp (T.form (a.S.A.X.src φ))) ((T'.form (a.S.A.X.tgt φ)).comp G)
  have hcov : ⋃ f, (p f : Set (a.S.A.P ⁻¹' {a.S.A.X.src φ})) = univ := eq_univ_of_forall fun w => by
    have h3 := (π_form hy w).symm.trans (((congrArg a.S.Γ (a.S.A.E.π_μ ⟨(φ, w.1), w.2⟩)).symm).trans (π_form hy' (G w)))
    obtain ⟨f, hf⟩ := Building.exists_iso_of_π_pair h3
    exact mem_iUnion.2 ⟨f, hf⟩
  obtain ⟨f, hf⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
  have hf' : T.IsMorIso T' φ f := fun w h h1 h2 => by
    have h4 : (⟨w, h1⟩ : a.S.A.P ⁻¹' {a.S.A.X.src φ}) ∈ p f := hf ▸ Submodule.mem_top
    exact h4
  refine ⟨f, hf', fun g hg => Building.Iso.eq_of_act fun e => ?_⟩
  obtain ⟨w, rfl⟩ := exists_form_eq hy e
  have h5 := (G w).2
  exact (hg w.1 w.2 w.2 h5).trans (hf' w.1 w.2 w.2 h5).symm

/-- The isomorphism which belongs to a morphism. -/
def morIso (φ : a.S.A.Mor) (h1 : a.S.A.X.src φ = y) (h2 : a.S.A.X.tgt φ = y') (hy : y ∈ T.V) (hy' : y' ∈ T'.V) : (T.bld y).Iso (T'.bld y') := (existsUnique_iso h1 h2 hy hy').choose

variable {φ ψ : a.S.A.Mor} {h1 : a.S.A.X.src φ = y} {h2 : a.S.A.X.tgt φ = y'} {hy : y ∈ T.V} {hy' : y' ∈ T'.V} {hy'' : y'' ∈ T''.V}

theorem isMorIso_morIso : T.IsMorIso T' φ (morIso φ h1 h2 hy hy') := (existsUnique_iso h1 h2 hy hy').choose_spec.1

theorem IsMorIso.eq_morIso {f : (T.bld y).Iso (T'.bld y')} (h : T.IsMorIso T' φ f) : f = morIso φ h1 h2 hy hy' := (existsUnique_iso h1 h2 hy hy').choose_spec.2 f h

/-- The unit belongs to the identity. -/
theorem morIso_unit (hy : y ∈ T.V) : morIso (T := T) (T' := T) (a.S.A.X.unit y) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) hy hy = Iso.refl (T.bld y) := by
  refine (IsMorIso.eq_morIso fun w h h1 h2 => ?_).symm
  rw [Iso.act_refl]
  refine congrArg (T.form y) (Subtype.ext ?_)
  refine (a.S.A.E.μ_unit w).symm.trans (a.S.A.E.μ_congr ?_)
  change (a.S.A.X.unit (a.S.A.P w), w) = (a.S.A.X.unit y, w)
  rw [h1]

/-- The composition of morphisms belongs to the composition of the isomorphisms. -/
theorem morIso_comp (h3 : a.S.A.X.src ψ = y') (h4 : a.S.A.X.tgt ψ = y'') (h5 : a.S.A.X.src (a.S.A.X.comp ψ φ) = y) (h6 : a.S.A.X.tgt (a.S.A.X.comp ψ φ) = y'') :
    morIso (T := T) (T' := T'') (a.S.A.X.comp ψ φ) h5 h6 hy hy'' = (morIso (T' := T') φ h1 h2 hy hy').trans (morIso ψ h3 h4 hy' hy'') := by
  have hc : a.S.A.X.src ψ = a.S.A.X.tgt φ := h3.trans h2.symm
  refine (IsMorIso.eq_morIso fun w h h7 h8 => ?_).symm
  have h9 : a.S.A.P w = a.S.A.X.src φ := h7.trans h1.symm
  have h10 : a.S.A.P (a.S.A.E.μ ⟨(φ, w), h9⟩) = a.S.A.X.tgt φ := a.S.A.E.P_μ _
  have h11 := a.S.A.E.μ_comp ψ φ w h9 hc
  rw [Iso.act_trans, isMorIso_morIso w h9 h7 (h10.trans h2), isMorIso_morIso _ (h10.trans hc.symm) (h10.trans h2) (h11 ▸ h8)]
  exact congrArg (T''.form y'') (Subtype.ext h11.symm)

variable {bp : orbits H → Q}

/-- **The action of a morphism on the decorations**, in two trivializations. -/
def decoIso (bp : orbits H → Q) (φ : a.S.A.Mor) (h1 : a.S.A.X.src φ = y) (h2 : a.S.A.X.tgt φ = y') (hy : y ∈ T.V) (hy' : y' ∈ T'.V) : DecoClass bp (T.bld y) ≃ DecoClass bp (T'.bld y') :=
  DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt (morIso φ h1 h2 hy hy')

theorem decoIso_unit (hy : y ∈ T.V) (d : DecoClass bp (T.bld y)) : decoIso (T := T) (T' := T) bp (a.S.A.X.unit y) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) hy hy d = d := by
  rw [decoIso, morIso_unit]; exact DecoClass.mapIso_refl _ _ _ d

theorem decoIso_comp (h3 : a.S.A.X.src ψ = y') (h4 : a.S.A.X.tgt ψ = y'') (h5 : a.S.A.X.src (a.S.A.X.comp ψ φ) = y) (h6 : a.S.A.X.tgt (a.S.A.X.comp ψ φ) = y'') (d : DecoClass bp (T.bld y)) :
    decoIso (T := T) (T' := T'') bp (a.S.A.X.comp ψ φ) h5 h6 hy hy'' d = decoIso bp ψ h3 h4 hy' hy'' (decoIso (T' := T') bp φ h1 h2 hy hy' d) := by
  rw [decoIso, morIso_comp (T' := T') (h1 := h1) (h2 := h2) (hy := hy) (hy' := hy') (hy'' := hy'') h3 h4]; exact DecoClass.mapIso_trans _ _ _ _ _ d

variable (bp) in
/-- **The transport in the chart** from the building over `y` to the building over `y'`. -/
def decoTrans (T : ChartTriv a x) (y y' : a.S.A.Obj) : DecoClass bp (T.bld y) ≃ DecoClass bp (T.bld y') := (transport bp (T.pt y).2).symm.trans (transport bp (T.pt y').2)

theorem decoTrans_self (d : DecoClass bp (T.bld y)) : T.decoTrans bp y y d = d := (transport bp (T.pt y).2).apply_symm_apply d

theorem decoTrans_trans (d : DecoClass bp (T.bld y)) : T.decoTrans bp y' y'' (T.decoTrans bp y y' d) = T.decoTrans bp y y'' d :=
  congrArg (transport bp (T.pt y'').2) ((transport bp (T.pt y').2).symm_apply_apply _)

variable {r : orbits H → orbits H → Prop}

theorem isOrdered_decoIso_iff {d : DecoClass bp (T.bld y)} : (decoIso bp φ h1 h2 hy hy' d).IsOrdered r ↔ d.IsOrdered r := DecoClass.isOrdered_mapIso_iff _ _ _ _

theorem isOrdered_transport_iff {X : ChartData δ} {p : X.Sp 0} (hp : p ∈ X.O) {d : DecoClass bp (SFT.bld X.hB)} : (transport bp hp d).IsOrdered r ↔ d.IsOrdered r := (decoMap bp hp).isOrdered_map_iff

theorem isOrdered_decoTrans_iff {d : DecoClass bp (T.bld y)} : (T.decoTrans bp y y' d).IsOrdered r ↔ d.IsOrdered r := by
  have h := (isOrdered_transport_iff (r := r) (T.pt y).2 (d := (transport bp (T.pt y).2).symm d)).symm
  rw [Equiv.apply_symm_apply] at h
  exact (isOrdered_transport_iff _).trans h

end ChartTriv

/-! ## 2. The decorations at the objects of the model -/

variable (a) in
/-- A trivialization near `x`. -/
def modelTriv (x : a.S.A.Obj) : ChartTriv a x := (ChartTriv.nonempty a x).some

variable (a) in
/-- **The classes of the decorations at the object `x`**: of the building over `x` in the chosen trivialization. -/
def ModelDeco (bp : orbits H → Q) (x : a.S.A.Obj) : Type := DecoClass bp ((modelTriv a x).bld x)

namespace ModelDeco

variable {bp : orbits H → Q} {x₀ x y z : a.S.A.Obj}

/-- The decoration at `y` in another trivialization. -/
def inTriv (T : ChartTriv a x) (hy : y ∈ T.V) : ModelDeco a bp y ≃ DecoClass bp (T.bld y) :=
  ChartTriv.decoIso (T := modelTriv a y) (T' := T) bp (a.S.A.X.unit y) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) (modelTriv a y).mem hy

/-- **The action `φ_*` of a morphism `φ : x → y` on the decorations.** -/
def act (bp : orbits H → Q) (φ : a.S.A.Mor) (h1 : a.S.A.X.src φ = x) (h2 : a.S.A.X.tgt φ = y) : ModelDeco a bp x ≃ ModelDeco a bp y :=
  ChartTriv.decoIso (T := modelTriv a x) (T' := modelTriv a y) bp φ h1 h2 (modelTriv a x).mem (modelTriv a y).mem

theorem act_unit (d : ModelDeco a bp x) : act bp (a.S.A.X.unit x) (a.S.A.X.src_unit x) (a.S.A.X.tgt_unit x) d = d := ChartTriv.decoIso_unit _ d

theorem act_comp {φ ψ : a.S.A.Mor} (h1 : a.S.A.X.src φ = x) (h2 : a.S.A.X.tgt φ = y) (h3 : a.S.A.X.src ψ = y) (h4 : a.S.A.X.tgt ψ = z) (h5 : a.S.A.X.src (a.S.A.X.comp ψ φ) = x) (h6 : a.S.A.X.tgt (a.S.A.X.comp ψ φ) = z)
    (d : ModelDeco a bp x) : act bp (a.S.A.X.comp ψ φ) h5 h6 d = act bp ψ h3 h4 (act bp φ h1 h2 d) := ChartTriv.decoIso_comp h3 h4 h5 h6 d

/-- **The action can be read in all trivializations.** -/
theorem inTriv_act {x₁ x₂ : a.S.A.Obj} {φ : a.S.A.Mor} (h1 : a.S.A.X.src φ = x) (h2 : a.S.A.X.tgt φ = y) (T : ChartTriv a x₁) (T' : ChartTriv a x₂) (h : x ∈ T.V) (h' : y ∈ T'.V) (d : ModelDeco a bp x) :
    inTriv T' h' (act bp φ h1 h2 d) = ChartTriv.decoIso (T := T) (T' := T') bp φ h1 h2 h h' (inTriv T h d) := by
  subst h1 h2
  have e1 : a.S.A.X.comp (a.S.A.X.unit (a.S.A.X.tgt φ)) φ = φ := a.S.A.X.unit_comp φ
  have e2 : a.S.A.X.comp φ (a.S.A.X.unit (a.S.A.X.src φ)) = φ := a.S.A.X.comp_unit φ
  have h1 := ChartTriv.decoIso_comp (T := modelTriv a (a.S.A.X.src φ)) (T' := modelTriv a (a.S.A.X.tgt φ)) (T'' := T') (bp := bp) (φ := φ) (h1 := rfl) (h2 := rfl)
    (hy := (modelTriv a _).mem) (hy' := (modelTriv a _).mem) (hy'' := h') (a.S.A.X.src_unit _) (a.S.A.X.tgt_unit _) (by rw [e1]) (by rw [e1]) d
  have h2 := ChartTriv.decoIso_comp (T := modelTriv a (a.S.A.X.src φ)) (T' := T) (T'' := T') (bp := bp) (ψ := φ) (h1 := a.S.A.X.src_unit (a.S.A.X.src φ)) (h2 := a.S.A.X.tgt_unit _)
    (hy := (modelTriv a _).mem) (hy' := h) (hy'' := h') rfl rfl (by rw [e2]) (by rw [e2]) d
  refine h1.symm.trans (Eq.trans ?_ h2)
  congr 2
  exact e1.trans e2.symm

/-- **The local choice** `y ↦ T_y d`: the decoration `d` at `x`, transported in the chart of `T` to the building over `y`. -/
def loc (T : ChartTriv a x₀) (hx : x ∈ T.V) (d : ModelDeco a bp x) (hy : y ∈ T.V) : ModelDeco a bp y := (inTriv T hy).symm (T.decoTrans bp x y (inTriv T hx d))

variable {T : ChartTriv a x₀} {hx : x ∈ T.V} {hy : y ∈ T.V} {hz : z ∈ T.V}

theorem loc_self (d : ModelDeco a bp x) : loc T hx d hx = d := by
  rw [loc, ChartTriv.decoTrans_self]; exact (inTriv T hx).symm_apply_apply d

theorem loc_loc (d : ModelDeco a bp x) : loc T hy (loc T hx d hy) hz = loc T hx d hz := by
  rw [loc, loc, Equiv.apply_symm_apply, ChartTriv.decoTrans_trans]; rfl

/-- Every decoration at `y` comes from one at `x`. -/
theorem bijective_loc : Bijective fun d : ModelDeco a bp x => loc T hx d hy := (((inTriv T hx).trans (T.decoTrans bp x y)).trans (inTriv T hy).symm).bijective

/-! ### The fixed order -/

/-- The lists of punctures are in the order `r` of the orbits. -/
def IsOrdered (r : orbits H → orbits H → Prop) (d : ModelDeco a bp x) : Prop := DecoClass.IsOrdered r d

variable {r : orbits H → orbits H → Prop} {d : ModelDeco a bp x}

theorem isOrdered_inTriv_iff : (inTriv T hx d).IsOrdered r ↔ d.IsOrdered r := ChartTriv.isOrdered_decoIso_iff

/-- The morphisms preserve the order. -/
theorem isOrdered_act_iff {φ : a.S.A.Mor} {h1 : a.S.A.X.src φ = x} {h2 : a.S.A.X.tgt φ = y} : (act bp φ h1 h2 d).IsOrdered r ↔ d.IsOrdered r := ChartTriv.isOrdered_decoIso_iff

/-- The transport in a chart preserves the order. -/
theorem isOrdered_loc_iff : (loc T hx d hy).IsOrdered r ↔ d.IsOrdered r := by
  rw [← isOrdered_inTriv_iff (T := T) (hx := hy), loc, Equiv.apply_symm_apply, ChartTriv.isOrdered_decoTrans_iff, isOrdered_inTriv_iff]

/-- **There are ordered decorations at every object.** -/
theorem exists_isOrdered [Std.Total r] [IsTrans _ r] (hbp : IsBase H bp) (x : a.S.A.Obj) : ∃ d : ModelDeco a bp x, d.IsOrdered r :=
  Building.exists_isOrdered le_rfl (δ.δ 0).pos (δ.δ 0).lt hbp _

end ModelDeco

/-! ## 3. Orientations with values in the decorations -/

variable {hX : a.S.A.X.PObj.IsTame} {hF : a.S.A.E.IsScFredholmSectionFunctor a.F} {hft : a.S.A.B.IsScFredholmSectionTame a.F} {hsec : a.S.A.B.HasScPlusSectionsThrough}

/-- **The conditions on `o` alone.** Let `r` be a total order of the orbits, `V` an open saturated set of objects, and `o(x, d)` an orientation at each smooth `x` for each decoration `d` at `x`, such that for the ordered decorations over `V`
(a) `φ_* o(x, d) = o(y, φ_* d)` for the morphisms `φ : x → y`;
(b) for each `x ∈ V` there are a trivialization `T`, an ordered decoration `d` at `x` and a neighbourhood of `x` on which `y ↦ o(y, T_y d)` is continuous;
(c) `o(x, d)` does not depend on `d`.
Then `o`, on the ordered decorations, is an orientation over `V` with values in the decorations. -/
theorem isDecoratedOrientation_of_modelDeco {bp : orbits H → Q} (hbp : IsBase H bp) {r : orbits H → orbits H → Prop} [Std.Total r] [IsTrans _ r] {V : Set a.S.A.Obj} (hV : IsOpen V) (hs : a.S.A.X.IsSaturated V)
    {o : ∀ y (hy : y ∈ a.S.A.X.PObj.smoothSet), ModelDeco a bp y → Orx a.F hF.2 y hy}
    (ha : ∀ φ : a.S.A.Mor, a.S.A.X.src φ ∈ V → ∀ (hs : a.S.A.X.src φ ∈ a.S.A.X.PObj.smoothSet) (hs' : a.S.A.X.tgt φ ∈ a.S.A.X.PObj.smoothSet) (d : ModelDeco a bp (a.S.A.X.src φ)), d.IsOrdered r →
      a.S.A.E.orMor hF hsec φ rfl rfl hs hs' (o _ hs d) = o _ hs' (ModelDeco.act bp φ rfl rfl d))
    (hb : ∀ x ∈ V, ∃ (T : ChartTriv a x) (d : ModelDeco a bp x) (N : Set a.S.A.Obj) (hN : N ⊆ T.V) (o' : ∀ y (hy : y ∈ a.S.A.X.PObj.smoothSet), Orx a.F hF.2 y hy), d.IsOrdered r ∧ x ∈ N ∧
      (∀ y (hyN : y ∈ N) hy, o' y hy = o y hy (ModelDeco.loc T T.mem d (hN hyN))) ∧ (orLocalTransportLoc hX hft).IsContOn N fun y hy => orxLocEquiv hft hsec y hy (o' y hy))
    (hc : ∀ x ∈ V, ∀ (hx : x ∈ a.S.A.X.PObj.smoothSet) (d d' : ModelDeco a bp x), d.IsOrdered r → d'.IsOrdered r → o x hx d = o x hx d') :
    IsDecoratedOrientation hX hF hft hsec V (fun x => {d : ModelDeco a bp x // d.IsOrdered r}) fun y hy d => o y hy d.1 where
  isOpen := hV
  saturated := hs
  nonempty x _ := by
    obtain ⟨d, hd⟩ := ModelDeco.exists_isOrdered (r := r) hbp x
    exact ⟨⟨d, hd⟩⟩
  natural φ hφ hs hs' d := ⟨⟨_, ModelDeco.isOrdered_act_iff.2 d.2⟩, ha φ hφ hs hs' d.1 d.2⟩
  continuous x hx := by
    obtain ⟨T, d, N, hN, o', hd, hxN, h1, h2⟩ := hb x hx
    exact ⟨N ∩ V, ⟨hxN, hx⟩, inter_subset_right, fun y hy => ⟨ModelDeco.loc T T.mem d (hN hy.1), ModelDeco.isOrdered_loc_iff.2 hd⟩, o', fun y hy hys => h1 y hy.1 hys, h2.mono (h2.1.inter hV) inter_subset_left⟩
  indep x hx hxs d d' := hc x hx hxs d.1 d'.1 d.2 d'.2

end SFT
