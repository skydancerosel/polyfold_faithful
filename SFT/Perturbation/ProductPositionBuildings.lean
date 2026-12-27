import SFT.Perturbation.ProductPositionCyl

/-!
# Products are in general position at a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3 and 14.1, §18.1 and §18.3; HWZ, *Polyfold and Fredholm Theory*, Definition 15.3.5.

`A` is the strong bundle of a representative of the section `∂̄_J̃`, `x` an object of level `1` over a building `α`, and `x_b`, `b ∈ B`, objects over the pieces of the floors of `α` which are not trivial cylinders. `Λ` is an sc⁺-multisection near `x`, and `Θ` one near the `x_b`.

* `IsProductNear T Λ Θ`: near `x`, over objects with the same degeneracy index as `x` (no gluing at the interfaces), `Λ(w) > 0` implies that the form of `w` vanishes on the trivial cylinders, and that its restrictions to the pieces have positive weight for `Θ`.
  This is the part of the formula `Λ = ∏ Θ(e|_{piece})` which is used here.
* `PieceVariations`: **the input on the charts**. A germ of variations of `x` with the same degeneracy index together with the variations of its pieces (`VarGerm`), such that `n_b(u)` is the restriction of forms to a piece (up to isomorphism), `n_z(0)` is the value of the form at the
  point `z` of a trivial cylinder; the variations of the pieces are independent of each other (`onto_pieces`), and on a trivial cylinder every pair of asymptotic constants and a section of class `(3, δ₀)` is a variation, with fixed pieces, along which the values of `∂̄_J̃` have the derivative
  given by the linearized operator (`onto_cyl`).
* **`PieceVariations.isReducedOntoAtPt`**: if `(∂̄_J̃, Θ)` is in general position at all pieces, then `(∂̄_J̃, Λ)` is in general position at `x`, in the sense of Definition 15.3.5 at one point (`IsReducedOntoAtPt`). The trivial cylinders contribute no condition, because they are regular
  (`Building.cyl_regular_component`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

/-- The vector `w'` is a vector over an object of the class of the building `β`, with the form `e`. -/
def IsPair (a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)) (w' : a.S.A.W) (β : Building H 3 (δ.δ 0).δ) (e : β.mu δ 0) : Prop :=
  ∃ m, a.S.Γ (a.S.A.E.toEpGroupoid.π w') = (formsFunctor δ).groupoid.π (Building.pair β m e)

/-- **`Λ` is near `x` a product over the pieces**, on the objects with the degeneracy index of `x`: a vector of positive weight has a form which vanishes on the trivial cylinders, and the restrictions of the form to the pieces have positive weight for `Θ`. -/
def IsProductNear [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] {x : a.S.A.X.PObj.Level 1} (T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)) (Λ Θ : a.S.A.W → ℚ≥0) : Prop :=
  ∀ᶠ y in 𝓝 (a.S.A.X.PObj.levelVal 1 x), a.S.A.X.PObj.degIndex y = a.S.A.X.PObj.degIndex (a.S.A.X.PObj.levelVal 1 x) → ∀ w : a.S.A.P ⁻¹' {y}, 0 < Λ w →
    VanishesOnCyl (Forms.up _ (T.form y w)) ∧ ∀ (c : (T.bld y).floorPieces) (w' : a.S.A.W), IsPair a w' (pieceBuilding le_rfl (δ.δ 0).pos c) (pieceForm c (T.form y w)) → 0 < Θ w'

theorem IsProductNear.vanishes [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] {x : a.S.A.X.PObj.Level 1} {T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)} {Λ Θ : a.S.A.W → ℚ≥0} (h : IsProductNear T Λ Θ) {w : a.S.A.W} (hw : w ∈ a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x}) (h0 : 0 < Λ w) :
    VanishesOnCyl (Forms.up _ (T.form (a.S.A.X.PObj.levelVal 1 x) ⟨w, hw⟩)) := (mem_of_mem_nhds (show _ ∈ 𝓝 _ from h) rfl ⟨w, hw⟩ h0).1

/-- The space of the values of a form at a point. -/
abbrev valSp (ι : Type) [Fintype ι] : ScBanach := ScBanach.const (E2 →L[ℝ] ℝ × (ι → ℝ))

/-- **The relation `R` is the restriction to the piece `c`**: up to an isomorphism `f` of the piece `c` of the building over `y` with the building over `y'`, every vector over `y` is related to a vector over `y'` whose form is the restriction to the piece. -/
def RestrictsTo [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] {x x' : a.S.A.Obj} (T : ChartTriv a x) (T' : ChartTriv a x') (y y' : a.S.A.Obj) (c : (T.bld y).floorPieces) (R : a.S.A.W → a.S.A.W → Prop) : Prop :=
  ∃ f : (pieceBuilding le_rfl (δ.δ 0).pos c).Iso (T'.bld y'), ∀ w : a.S.A.P ⁻¹' {y}, ∃ w' : a.S.A.P ⁻¹' {y'}, R w w' ∧ T'.form y' w' = f.act 0 (pieceForm c (T.form y w))

omit [HasProperEmbedding E Q] [CompactSpace Q] [DecidableEq ι] in
theorem eq_zero_of_hatV_comp (𝒜 : Ambient J Φ) {q : Q} {L : E2 →L[ℝ] ℝ × E} (h : hatV E Φ q ∘L L = 0) : L = 0 :=
  ContinuousLinearMap.ext fun v => 𝒜.emb.hatV_injective q ((congrArg (fun L : E2 →L[ℝ] ℝ × (ι → ℝ) => L v) h).trans (map_zero _).symm)

/-- A form which vanishes on the trivial cylinders and on all other pieces is `0`. -/
theorem Building.eq_zero_of_pieces {α : Building H 3 (δ.δ 0).δ} [α.Partition] {e : α.mu δ 0} (h : VanishesOnCyl (Forms.up _ e)) (h' : ∀ c : α.floorPieces, ∀ z ∈ pieceSet c, e.1 z = 0) : e = 0 := by
  refine Subtype.ext (funext fun z => ?_)
  by_cases hz : α.data.IsTrivialCyl z
  · exact h z hz
  · obtain ⟨c, hc⟩ := exists_pieceSet hz
    exact h' c z hc

/-- The restriction to a piece, from an isomorphism of a part with the points of the piece. -/
theorem RestrictsTo.of_part [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] {x x' : a.S.A.Obj} {T : ChartTriv a x} {T' : ChartTriv a x'} {y y' : a.S.A.Obj} {c : (T.bld y).floorPieces} {R : a.S.A.W → a.S.A.W → Prop} {W : Set (T.bld y).dom.S} {l : ℕ}
    (hW : (T.bld y).data.IsPart W l l) (h : pieceSet c = W) (f : ((T.bld y).restrict le_rfl (δ.δ 0).pos hW).Iso (T'.bld y')) (hf : ∀ w : a.S.A.P ⁻¹' {y}, ∃ w' : a.S.A.P ⁻¹' {y'}, R w w' ∧ T'.form y' w' = f.act 0 (partForm hW (T.form y w))) : RestrictsTo T T' y y' c R := by
  have h' : pieceFloor c = l := by
    obtain ⟨z, hz, hzl, -⟩ := hW.nontrivial l le_rfl le_rfl
    exact (floor_of_mem_pieceSet (h.symm.subset hz)).symm.trans hzl
  subst h h'
  exact ⟨f, hf⟩

namespace RestrictsTo

variable [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] {x x' : a.S.A.Obj} {T : ChartTriv a x} {T' : ChartTriv a x'} {y y' : a.S.A.Obj} {c : (T.bld y).floorPieces} {R : a.S.A.W → a.S.A.W → Prop}

/-- The restriction to a piece carries `∂̄_J̃` to `∂̄_J̃`. -/
theorem section_rel (h : RestrictsTo T T' y y' c R) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (hy : y ∈ T.V) (hy' : y' ∈ T'.V) : R (a.F y) (a.F y') := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨w', h1, h2⟩ := hf ⟨a.F y, hF y⟩
  have h3 : T'.form y' w' = T'.form y' ⟨a.F y', hF y'⟩ := by
    rw [h2, ChartTriv.form_section ha hy (hF y), pieceForm_crSection, act_crSection, ChartTriv.form_section ha hy' (hF y')]
  rw [ChartTriv.form_injective hy' h3] at h1
  exact h1

/-- If a vector over `y` is related to `0` only, its form vanishes on the piece. -/
theorem form_eq_zero (h : RestrictsTo T T' y y' c R) {w : a.S.A.P ⁻¹' {y}} (hw : ∀ w' : a.S.A.P ⁻¹' {y'}, R w w' → w' = 0) {z : (T.bld y).dom.S} (hz : z ∈ pieceSet c) : (T.form y w).1 z = 0 := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨w', h1, h2⟩ := hf w
  rw [hw w' h1, map_zero] at h2
  exact eq_zero_of_pieceForm ((f.act 0).injective (h2.symm.trans (map_zero _).symm)) hz

/-- The same, for a relation which is given by a linear map `ν` in charts of the bundle. -/
theorem form_eq_zero_of_chart {c₁ c₂ : StrongBundleChart a.S.A.X.PObj a.S.A.P} {ν : c₁.F 0 →ₗ[ℝ] c₂.F 0} (h : RestrictsTo T T' y y' c fun w w' => (c₂ w').2 = ν (c₁ w).2) (hy' : y' ∈ c₂.φ.source)
    {w : a.S.A.P ⁻¹' {y}} (hw : ν (c₁ w.1).2 = 0) {z : (T.bld y).dom.S} (hz : z ∈ pieceSet c) : (T.form y w).1 z = 0 := by
  refine h.form_eq_zero (fun w' h1 => c₂.fiberLin_injective hy' ?_) hz
  have h3 : c₂.fiberLin hy' w' = 0 := h1.trans hw
  exact h3.trans (map_zero _).symm

/-- The vector to which `w` is related is a pair of the piece and the restriction of the form. -/
theorem exists_isPair (h : RestrictsTo T T' y y' c R) (hy' : y' ∈ T'.V) (w : a.S.A.P ⁻¹' {y}) : ∃ w' : a.S.A.P ⁻¹' {y'}, R w w' ∧ IsPair a w' (pieceBuilding le_rfl (δ.δ 0).pos c) (pieceForm c (T.form y w)) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨w', h1, h2⟩ := hf w
  refine ⟨w', h1, name (T'.pt y').1, ?_⟩
  rw [ChartTriv.π_form hy' w', h2]
  exact (π_pair_act f _ _ _).symm

end RestrictsTo

/-- **The variations of a building together with its pieces.** `𝔤` is a germ of variations of `x` and of the `x_b`. For the objects `y_u`, `y_{b,u}` over which `g(u)`, `g_b(u)` lie:

* `degIndex`: the degeneracy index of `y_u` is that of `x`: the interfaces are not glued;
* `piece`: `y_{b,u}` is an object over a piece of the building over `y_u`, and `n_b(u)` is the restriction of the forms to this piece;
* `cover`: for `u = 0` every piece occurs;
* `value`, `value_zero`: `n_z(u)` vanishes on the forms which vanish on the trivial cylinders, and `n_z(0)` is the value of the form at `z`, in the coordinates `Φ`;
* `onto_pieces`: all tangent vectors at the `x_b` together are attained by a variation; its derivative on the trivial cylinders is the value of a form;
* `onto_cyl`: for a trivial cylinder `U`, all asymptotic constants at its two ends and all sections of class `(3, δ₀)` over `U` are variations which do not change the pieces, and the derivative of the values of `∂̄_J̃` is given by the linearized operator over `U`, and is `0` on the
  other cylinders. -/
structure PieceVariations [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] {x : a.S.A.X.PObj.Level 1} (T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)) {B : Type} (xb : B → a.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv a (a.S.A.X.PObj.levelVal 1 (xb b))) (𝒜 : Ambient J Φ)
    (𝔤 : VarGerm a.S.A x xb fun _ : CylPt (T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι) : Prop where
  mem_V : ∀ u ∈ 𝔤.U, 𝔤.pt u ∈ T.V
  mem_Vb : ∀ b, ∀ u ∈ 𝔤.U, 𝔤.ptb b u ∈ (Tb b).V
  degIndex : ∀ u ∈ 𝔤.U, a.S.A.X.PObj.degIndex (𝔤.pt u) = a.S.A.X.PObj.degIndex (a.S.A.X.PObj.levelVal 1 x)
  piece : ∀ b, ∀ u ∈ 𝔤.U, ∃ c : (T.bld (𝔤.pt u)).floorPieces, RestrictsTo T (Tb b) (𝔤.pt u) (𝔤.ptb b u) c fun w w' => ((𝔤.cb b) w').2 = 𝔤.n b u (𝔤.c w).2
  cover : ∀ c : (T.bld (a.S.A.X.PObj.levelVal 1 x)).floorPieces, ∃ b, RestrictsTo T (Tb b) (a.S.A.X.PObj.levelVal 1 x) (a.S.A.X.PObj.levelVal 1 (xb b)) c fun w w' => ((𝔤.cb b) w').2 = 𝔤.n b 0 (𝔤.c w).2
  value : ∀ u ∈ 𝔤.U, ∀ w : a.S.A.P ⁻¹' {𝔤.pt u}, VanishesOnCyl (Forms.up _ (T.form _ w)) → ∀ z, 𝔤.nY z u (𝔤.c w.1).2 = 0
  value_zero : ∀ (w : a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x}) z, 𝔤.nY z 0 (𝔤.c w.1).2 = hatV E Φ ((T.bld (a.S.A.X.PObj.levelVal 1 x)).data.u z.1) ∘L (T.form _ w).1 z.1
  onto_pieces : ∀ τ : ∀ b, a.S.A.X.PObj.tangentFiber (xb b), ∃ v : 𝔤.V 0, (∀ b, scDeriv 𝔤.U (𝔤.gb b) 0 v = fiberCoord (𝔤.cb b).isChart (𝔤.memb b) (τ b)) ∧
    ∃ e₁ : (T.bld (a.S.A.X.PObj.levelVal 1 x)).mu δ 0, ∀ z, 𝔤.dY a.F z v = hatV E Φ ((T.bld (a.S.A.X.PObj.levelVal 1 x)).data.u z.1) ∘L e₁.1 z.1
  onto_cyl : ∀ d : CylDatum (T.bld (a.S.A.X.PObj.levelVal 1 x)) 𝒜, ∃ v : 𝔤.V 0, (∀ b, scDeriv 𝔤.U (𝔤.gb b) 0 v = 0) ∧ d.IsValue fun z => 𝔤.dY a.F z v

namespace PieceVariations

variable [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] {x : a.S.A.X.PObj.Level 1} {T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)} {B : Type} {xb : B → a.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv a (a.S.A.X.PObj.levelVal 1 (xb b))} {𝒜 : Ambient J Φ}
  {𝔤 : VarGerm a.S.A x xb fun _ : CylPt (T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι}

/-- **The restriction to the pieces carries `∂̄_J̃` to `∂̄_J̃`.** -/
theorem n_f (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (b : B) {u : 𝔤.V 0} (hu : u ∈ 𝔤.U) : 𝔤.n b u (𝔤.c.principal a.F (𝔤.g u)) = (𝔤.cb b).principal a.F (𝔤.gb b u) := by
  obtain ⟨c, h⟩ := 𝔓.piece b u hu
  exact (h.section_rel ha hF (𝔓.mem_V u hu) (𝔓.mem_Vb b u hu)).symm

/-- If the restriction to the part `b` is `0`, the form vanishes on the corresponding piece. -/
theorem form_eq_zero_of_n (w : a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x}) {b : B} (hb : 𝔤.n b 0 (𝔤.c w.1).2 = 0) {c : (T.bld (a.S.A.X.PObj.levelVal 1 x)).floorPieces}
    (h : RestrictsTo T (Tb b) (a.S.A.X.PObj.levelVal 1 x) (a.S.A.X.PObj.levelVal 1 (xb b)) c fun w w' => ((𝔤.cb b) w').2 = 𝔤.n b 0 (𝔤.c w).2) {z : (T.bld (a.S.A.X.PObj.levelVal 1 x)).dom.S} (hc : z ∈ pieceSet c) :
    (T.form (a.S.A.X.PObj.levelVal 1 x) w).1 z = 0 := h.form_eq_zero_of_chart (𝔤.memb b) hb hc

/-- A form which vanishes on all pieces and on all trivial cylinders is `0`. -/
theorem inj (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) (w : a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x}) (hb : ∀ b, 𝔤.n b 0 (𝔤.c.fiberLin 𝔤.mem w) = 0) (hy : ∀ z, 𝔤.nY z 0 (𝔤.c.fiberLin 𝔤.mem w) = 0) : w = 0 := by
  refine ChartTriv.form_injective T.mem (Eq.trans ?_ (map_zero _).symm)
  exact Building.eq_zero_of_pieces (fun z hz => eq_zero_of_hatV_comp 𝒜 ((𝔓.value_zero w ⟨z, hz⟩).symm.trans (hy ⟨z, hz⟩))) fun c z hc => Exists.elim (𝔓.cover c) fun b h => form_eq_zero_of_n w (hb b) h hc

/-- For `u = 0` the restrictions are vectors over the pieces. -/
theorem n_fib (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) (b : B) (w : a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 x}) :
    ∃ w' : a.S.A.P ⁻¹' {a.S.A.X.PObj.levelVal 1 (xb b)}, (𝔤.cb b).fiberLin (𝔤.memb b) w' = 𝔤.n b 0 (𝔤.c.fiberLin 𝔤.mem w) := by
  obtain ⟨c, f, hf⟩ := 𝔓.piece b 0 𝔤.zero_mem
  obtain ⟨w', h1, -⟩ := hf ⟨w.1, (show a.S.A.P w.1 = _ from w.2).trans 𝔤.pt_zero.symm⟩
  exact ⟨⟨w'.1, (show a.S.A.P w'.1 = _ from w'.2).trans (𝔤.ptb_zero b)⟩, h1⟩

/-- The germ is compatible with the section `∂̄_J̃`. -/
def toPartGerm (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) : PartGerm a.S.A a.F x xb fun _ : CylPt (T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι :=
  { 𝔤 with
    n_fib := 𝔓.n_fib
    n_f := fun b _ hu => 𝔓.n_f ha hF b hu
    inj := 𝔓.inj }

/-- **`Λ` is carried by the pieces along the germ**, if it is near `x` a product over the pieces. -/
theorem supports (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) {Λ Θ : a.S.A.W → ℚ≥0} (hΛ : IsProductNear T Λ Θ) : (𝔓.toPartGerm ha hF).Supports Λ fun _ => Θ := by
  have h0 : Tendsto 𝔤.pt (𝓝 0) (𝓝 (a.S.A.X.PObj.levelVal 1 x)) := by
    have h2 := 𝔤.continuousAt_pt.tendsto
    rwa [𝔤.pt_zero] at h2
  filter_upwards [h0.eventually hΛ, 𝔤.isOpen.mem_nhds 𝔤.zero_mem] with u hu hU w hw hpos
  obtain ⟨h1, h2⟩ := hu (𝔓.degIndex u hU) ⟨w, hw⟩ hpos
  refine ⟨fun b => ?_, fun z => 𝔓.value u hU ⟨w, hw⟩ h1 z⟩
  exact Exists.elim (𝔓.piece b u hU) fun c h => Exists.elim (h.exists_isPair (𝔓.mem_Vb b u hU) ⟨w, hw⟩) fun w' h3 => ⟨w'.1, w'.2, h2 c w'.1 h3.2, h3.1⟩

omit [HasProperEmbedding E Q] [CompactSpace Q] [DecidableEq ι] in
theorem hatV_comp_add_sub {α : Building H 3 (δ.δ 0).δ} (e₁ e : α.mu δ 0) (z : α.dom.S) : hatV E Φ (α.data.u z) ∘L e₁.1 z + hatV E Φ (α.data.u z) ∘L (e - e₁).1 z = hatV E Φ (α.data.u z) ∘L e.1 z := by
  rw [← ContinuousLinearMap.comp_add]
  exact congrArg _ (add_sub_cancel (e₁.1 z) (e.1 z))

/-- Every form is on the trivial cylinders the derivative of the values of `∂̄_J̃` along a variation which does not change the pieces. -/
theorem exists_cyl (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) (hl : ∀ m, (T.bld (a.S.A.X.PObj.levelVal 1 x)).IsLevel δ m)
    (h0 : ∀ z, (T.bld (a.S.A.X.PObj.levelVal 1 x)).data.IsTrivialCyl z → (T.bld (a.S.A.X.PObj.levelVal 1 x)).crSection δ z = 0) (ε : (T.bld (a.S.A.X.PObj.levelVal 1 x)).mu δ 0) :
    ∃ v : 𝔤.V 0, (∀ b, scDeriv 𝔤.U (𝔤.gb b) 0 v = 0) ∧ ∀ z : CylPt (T.bld (a.S.A.X.PObj.levelVal 1 x)), 𝔤.dY a.F z v = hatV E Φ ((T.bld (a.S.A.X.PObj.levelVal 1 x)).data.u z.1) ∘L ε.1 z.1 := by
  refine Exists.elim (exists_cylData (𝒜 := 𝒜) hl h0 ε) fun I h1 => Exists.elim h1 fun hI h2 => Exists.elim h2 fun d hd => ?_
  choose v hv hv' using fun i => 𝔓.onto_cyl (d i)
  refine ⟨∑ i, v i, fun b => ?_, fun z => ?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => hv i b
  · rw [map_sum]
    exact hd _ hv' z

/-- **The variations are independent**: `Onto`. The trivial cylinders contribute by `Building.exists_cylData`. -/
theorem onto (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (hl : ∀ m, (T.bld (a.S.A.X.PObj.levelVal 1 x)).IsLevel δ m)
    (h0 : ∀ z, (T.bld (a.S.A.X.PObj.levelVal 1 x)).data.IsTrivialCyl z → (T.bld (a.S.A.X.PObj.levelVal 1 x)).crSection δ z = 0) : (𝔓.toPartGerm ha hF).Onto := by
  intro τ w
  refine Exists.elim (𝔓.onto_pieces τ) fun v₁ h₁ => Exists.elim h₁.2 fun e₁ he₁ => ?_
  refine Exists.elim (𝔓.exists_cyl hl h0 (T.form _ w - e₁)) fun v₂ h₂ => ⟨v₁ + v₂, fun b => ?_, fun z => ?_⟩
  · exact (map_add _ _ _).trans ((congrArg₂ (· + ·) (h₁.1 b) (h₂.1 b)).trans (add_zero _))
  · exact ((map_add (𝔤.dY a.F z) _ _).trans (congrArg₂ (· + ·) (he₁ z) (h₂.2 z))).trans ((hatV_comp_add_sub e₁ (T.form _ w) z.1).trans (𝔓.value_zero w z).symm)

theorem hf_section (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) : IsSection a.S.A.P a.F := hF.1.1.1

theorem crSection_eq_zero_of_vanishes {x : a.S.A.Obj} {T : ChartTriv a x} {y : a.S.A.Obj} (hy : y ∈ T.V) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (h : a.F y ∈ a.S.A.P ⁻¹' {y}) (h1 : VanishesOnCyl (Forms.up _ (T.form y ⟨a.F y, h⟩))) :
    ∀ z, (T.bld y).data.IsTrivialCyl z → (T.bld y).crSection δ z = 0 := by
  rw [ChartTriv.form_section ha hy h] at h1
  exact h1

/-- If `Λ(∂̄_J̃(x)) > 0`, the building over `x` is holomorphic on its trivial cylinders. -/
theorem vanishes_of_pos (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hs : IsSection a.S.A.P a.F) {Λ Θ : a.S.A.W → ℚ≥0} (hΛ : IsProductNear T Λ Θ) (h : 0 < Λ (a.F (a.S.A.X.PObj.levelVal 1 x))) :
    ∀ z, (T.bld (a.S.A.X.PObj.levelVal 1 x)).data.IsTrivialCyl z → (T.bld (a.S.A.X.PObj.levelVal 1 x)).crSection δ z = 0 := by
  exact crSection_eq_zero_of_vanishes T.mem ha (hs _) (hΛ.vanishes (hs _) h)

/-- **Products are in general position.** Let `x` be an object over a building of level `m` for all `m`, `𝔤` a germ of variations of the building together with its pieces, and `Λ` near `x` a product over the pieces. If `(∂̄_J̃, Θ)` is in general position at every piece, then `(∂̄_J̃, Λ)` is in general position at `x`. The trivial
cylinders of the building contribute no condition. -/
theorem isReducedOntoAtPt (𝔓 : PieceVariations T xb Tb 𝒜 𝔤) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hl : ∀ m, (T.bld (a.S.A.X.PObj.levelVal 1 x)).IsLevel δ m) {Λ Θ : a.S.A.W → ℚ≥0}
    (hΛ : IsProductNear T Λ Θ) (hΘ : ∀ b, Nonempty (LocalLinData a.S.A Θ (xb b))) (hgp : ∀ b, IsReducedOntoAtPt a.F Θ (xb b)) : IsReducedOntoAtPt a.F Λ x := by
  have hs : IsSection a.S.A.P a.F := hf_section hF
  by_cases h : Λ (a.F (a.S.A.X.PObj.levelVal 1 x)) = 0
  · intro L hL
    rw [linearization_eq_zero hF h] at hL
    simp at hL
  · have h0 := vanishes_of_pos ha hs hΛ (pos_iff_ne_zero.2 h)
    exact (𝔓.toPartGerm ha hs).isReducedOntoAtPt hF (𝔓.supports ha hs hΛ) (𝔓.onto ha hs hl h0) hΘ hgp

end PieceVariations

end SFT
