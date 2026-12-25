import SFT.Building.GluedEvaluation
import SFT.Building.GoodData

/-!
# The glued building of `p = (r, a_D, ũ, v)` as a member of the family of surfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10; HWZ, *Applications of Polyfold Theory I*, Theorem 3.13.

* `optO`, `BuildingFamily.parO`: the parameter `(ã(p), v)` of the family of surfaces, defined for all `p`.
* **`BuildingFamily.gluePar_eq`**: the parameters of the necks of the glued building are those of the member `(ã(p), v)`.
* `BuildingFamily.gval`: the glued map `w_p` on the pieces of the member, `gval_proj`.
* `BuildingFamily.exists_memberIso`: the domain of the glued building is the member.
* **`BuildingFamily.StartIso`**: isomorphisms `Φ₀ : Ψ(p₀) → Ψ'(p₀')` of the glued buildings, as isomorphisms of the members. **`exists_startIso`**: every isomorphism of the buildings
  gives one. The two embeddings of `Q` may be different; `Θ` is a smooth map with `Θ ∘ φ = φ'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

/-! ## 1. Parameters of the family -/

open Classical in
/-- The parameter `q = (a, v)` as an element of `O`; it is `0` off the set `O`. -/
def optO {L : Type} {α : MarkedSurface L} (F : LocalFamily α) (q : F.Param) : F.O := if h : q ∈ F.O then ⟨q, h⟩ else 0

theorem optO_eq {L : Type} {α : MarkedSurface L} (F : LocalFamily α) {q : F.Param} (h : q ∈ F.O) : optO F q = ⟨q, h⟩ := dif_pos h

theorem optO_val {L : Type} {α : MarkedSurface L} (F : LocalFamily α) {q : F.Param} (h : q ∈ F.O) : (optO F q).1 = q := congrArg Subtype.val (optO_eq F h)

theorem moveO_eq_optO {L : Type} {α : MarkedSurface L} (F : LocalFamily α) (w : MoveSpace F) : moveO F w = optO F w.1 := rfl

/-- Glued surfaces for equal data. -/
theorem exists_castIso {I : Type} [Finite I] {Y : I → NodalSurface 0} {𝒟 𝒟' : MultiDisks Y} (h1 : 𝒟 = 𝒟') {a a' : MultiPar Y} (h2 : a = a')
    {k k' : ∀ c, AlmostComplexStructure E2 (Y c).S} (h3 : k = k') (hk : ∀ c, (𝒟 c).AgreesOn (k c)) (hk' : ∀ c, (𝒟' c).AgreesOn (k' c)) :
    ∃ e : (𝒟.glued a hk).Iso (𝒟'.glued a' hk'), ∀ p, e.φ (𝒟.proj a hk p) = 𝒟'.proj a' hk' p := by
  subst h1; subst h2; subst h3; exact ⟨NodedSurface.Iso.refl _, fun _ => rfl⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section OneSide

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}

namespace BuildingFamily

variable (𝓕 : BuildingFamily B P F₀)

/-- **The parameter of the member** which belongs to `p`. -/
def parO (p : (𝓕.PSp N hB) 0) : 𝓕.T.Par := fun c => optO (𝓕.T.F c) (𝓕.famPar p c)

variable {𝓕} in
/-- **The parameters of the necks of the glued building** are those of the member of the family. -/
theorem gluePar_eq {p : (𝓕.PSp N hB) 0} (h : GlueReg p.1) (hO : ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O) : gluePar p.1 = 𝓕.T.plumb (𝓕.parO p) := funext fun c => by
  refine Subtype.ext (funext fun e => ?_)
  have h1 : (𝓕.T.plumb (𝓕.parO p) c).1 e = gluingConst ((𝓕.parO p c).1.1 e) := rfl
  rw [h1, show (𝓕.parO p c).1 = 𝓕.famPar p c from optO_val _ (hO c)]
  exact if_pos ((h.lt _).trans (by norm_num))

theorem discs_eq : 𝓕.𝔅.𝒟 = 𝓕.T.discs := funext 𝓕.discs

variable (L : BaseLoops B N) (β : ℝ → ℝ)

/-- **The glued map `w_p`** on the piece `c` of the member. -/
def gval (p : (𝓕.PSp N hB) 0) (c : I) : (𝓕.S.G c).𝒟.Glued (𝓕.T.plumb (𝓕.parO p) c) → Tgt N :=
  vecGlue (𝓕.S.G c).𝒟 _ β fun y => shiftedMap 𝓕.𝔅 L p.1 ⟨c, y⟩

variable {𝓕 L β}

theorem gval_proj (hβ : IsCutoff β) {p : (𝓕.PSp N hB) 0} (h : GlueReg p.1) (hO : ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O) {c : I} {y : (Y c).S}
    (hy : y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p) c)) : 𝓕.gval L β p c ((𝓕.S.G c).𝒟.proj _ y) = repVal 𝓕.𝔅 L β p.1 ⟨c, y⟩ := by
  refine (vecGlue_proj hβ hy).trans ?_
  have h1 : ∀ (𝒟 𝒟' : SmallDiskStructure (Y c)) (a a' : PlumbingPar (Y c)), 𝒟 = 𝒟' → a = a' →
      preVec 𝒟 a β (fun y => shiftedMap 𝓕.𝔅 L p.1 ⟨c, y⟩) y = preVec 𝒟' a' β (fun y => shiftedMap 𝓕.𝔅 L p.1 ⟨c, y⟩) y := by
    rintro _ _ _ _ rfl rfl; rfl
  exact h1 _ _ _ _ (𝓕.discs c).symm (congrFun (gluePar_eq h hO) c).symm

/-- `S°` for the building and for the member. -/
theorem mem_dom_iff_member {p : (𝓕.PSp N hB) 0} (h : GlueReg p.1) (hO : ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O) {c : I} {y : (Y c).S} :
    y ∈ (𝓕.𝔅.𝒟 c).dom (gluePar p.1 c) ↔ y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p) c) := by
  rw [𝓕.discs c, congrFun (gluePar_eq h hO) c]; rfl

theorem agrees_parO (p : (𝓕.PSp N hB) 0) (c : I) : (𝓕.𝔅.𝒟 c).AgreesOn ((𝓕.S.G c).𝔡.j (𝓕.parO p c).1.2) := 𝓕.agrees_nodal (𝓕.parO p) c

/-- **The domain of the glued building is the member of the family.** -/
theorem exists_memberIso {p : (𝓕.PSp N hB) 0} (h : GlueReg p.1) (hO : ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O) :
    ∃ e : (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p)).Iso (multi (𝓕.T.member (𝓕.parO p))),
      ∀ c y, e.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, y⟩) = 𝓕.T.pr (𝓕.parO p) c y := by
  obtain ⟨e, he⟩ := exists_castIso 𝓕.discs_eq (gluePar_eq h hO) rfl (𝓕.agrees_parO p) (𝓕.T.agrees (𝓕.parO p))
  exact ⟨e, fun c y => he ⟨c, y⟩⟩

end BuildingFamily

end OneSide

/-! ## 2. Isomorphisms of glued buildings -/

section TwoSides

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}

namespace BuildingFamily

variable (𝓕 : BuildingFamily B P F₀) (𝓕' : BuildingFamily B' P' F₀') (L : BaseLoops B N) (L' : BaseLoops B' N') (β β' : ℝ → ℝ) (Θ : RN N → RN N')

/-- **An isomorphism `Φ₀ : Ψ(p₀) → Ψ'(p₀')` of the glued buildings**, as an isomorphism of the members of the families: it preserves the punctures and marked points with their labels, the
floors, and the maps up to a shift on every floor. The values in `ℝᴺ` and `ℝᴺ'` are compared by `Θ`. -/
structure StartIso (p₀ : (𝓕.PSp N hB) 0) (p₀' : (𝓕'.PSp N' hB') 0) where
  ψ : (multi (𝓕.T.member (𝓕.parO p₀))).Iso (multi (𝓕'.T.member (𝓕'.parO p₀')))
  marks : ∀ l, l ≠ PointLabel.extra → ψ.φ '' multiMarks (𝓕.T.member (𝓕.parO p₀)) l = multiMarks (𝓕'.T.member (𝓕'.parO p₀')) l
  floor : ∀ c, ∀ y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p₀) c), ∀ c', ∀ y' ∈ (𝓕'.S.G c').𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') c'),
    ψ.φ (𝓕.T.pr (𝓕.parO p₀) c y) = 𝓕'.T.pr (𝓕'.parO p₀') c' y' → floorIndex p₀'.1.1 (B'.floor ⟨c', y'⟩) = floorIndex p₀.1.1 (B.floor ⟨c, y⟩)
  punct : ∀ c, ∀ y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p₀) c), ∀ c', ∀ y' ∈ (𝓕'.S.G c').𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') c'),
    ψ.φ (𝓕.T.pr (𝓕.parO p₀) c y) = 𝓕'.T.pr (𝓕'.parO p₀') c' y' → ((⟨c', y'⟩ : (NodedSurface.sigma Y').S) ∈ B'.punct ↔ (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∈ B.punct)
  val : ∃ s : ℕ → ℝ, ∀ c, ∀ y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p₀) c), ∀ c', ∀ y' ∈ (𝓕'.S.G c').𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') c'),
    ψ.φ (𝓕.T.pr (𝓕.parO p₀) c y) = 𝓕'.T.pr (𝓕'.parO p₀') c' y' → (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∉ B.punct →
      repVal 𝓕'.𝔅 L' β' p₀'.1 ⟨c', y'⟩ = ((repVal 𝓕.𝔅 L β p₀.1 ⟨c, y⟩).1 + s (floorIndex p₀.1.1 (B.floor ⟨c, y⟩)), Θ (repVal 𝓕.𝔅 L β p₀.1 ⟨c, y⟩).2)

variable {𝓕 𝓕' L L' β β' Θ}

/-- The punctures are preserved by isomorphisms. -/
theorem _root_.SFT.Building.Iso.punct_iff {k : ℕ} {δ₀ : OrbitsStar H → ℝ} {α α' : Building H k δ₀} (f : Building.Iso α α') (x : α.dom.S) : f.φ.φ x ∈ α'.data.punct ↔ x ∈ α.data.punct := by
  have h1 := f.rel.punct
  rw [BuildingData.punct_pull] at h1
  exact Set.ext_iff.1 h1 x

/-- **Every isomorphism of the glued buildings gives a `StartIso`.** The values of the two glued maps lie in `φ(Q)` and `φ'(Q)`. -/
theorem exists_startIso (hβ : IsCutoff β) (hβ' : IsCutoff β') (hΘ : ∀ q, Θ (L.emb q) = L'.emb q) {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0}
    (hp : p₀.1 ∈ glueDom hB) (hp' : p₀'.1 ∈ glueDom hB') (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hO' : ∀ c, 𝓕'.famPar p₀' c ∈ (𝓕'.T.F c).O)
    (hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p₀) p₀.1).IsBuilding 3 (δ.δ 0).δ) (hb' : (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_parO p₀') p₀'.1).IsBuilding 3 (δ.δ 0).δ)
    (hv : ∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p₀) p₀.1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p₀) p₀.1 ζ).2 ∈ range L.emb)
    (hv' : ∀ ζ ∉ (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_parO p₀') p₀'.1).punct, (glueMap β' 𝓕'.𝔅 L' (𝓕'.agrees_parO p₀') p₀'.1 ζ).2 ∈ range L'.emb)
    (Φ : Building.Iso ⟨_, _, hb⟩ ⟨_, _, hb'⟩) :
    ∃ S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀', ∀ c, ∀ y c' y', Φ.φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p₀.1) (𝓕.agrees_parO p₀) ⟨c, y⟩) =
      MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p₀'.1) (𝓕'.agrees_parO p₀') ⟨c', y'⟩ ↔ S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c y) = 𝓕'.T.pr (𝓕'.parO p₀') c' y' := by
  obtain ⟨e, he⟩ := exists_memberIso (GlueReg.of_mem hp) hO
  obtain ⟨e', he'⟩ := exists_memberIso (GlueReg.of_mem hp') hO'
  let ψ : (multi (𝓕.T.member (𝓕.parO p₀))).Iso (multi (𝓕'.T.member (𝓕'.parO p₀'))) := (e.symm.trans Φ.φ).trans e'
  have h1 : ∀ c y, ψ.φ (𝓕.T.pr (𝓕.parO p₀) c y) = e'.φ (Φ.φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p₀.1) (𝓕.agrees_parO p₀) ⟨c, y⟩)) := fun c y =>
    congrArg (fun z => e'.φ (Φ.φ.φ z)) ((congrArg e.symm.φ (he c y).symm).trans (e.symm_φ_apply _))
  have h2 : ∀ c, ∀ y c' y', Φ.φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p₀.1) (𝓕.agrees_parO p₀) ⟨c, y⟩) =
      MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p₀'.1) (𝓕'.agrees_parO p₀') ⟨c', y'⟩ ↔ ψ.φ (𝓕.T.pr (𝓕.parO p₀) c y) = 𝓕'.T.pr (𝓕'.parO p₀') c' y' := fun c y c' y' =>
    ⟨fun h => (h1 c y).trans ((congrArg e'.φ h).trans (he' c' y')), fun h => e'.φ.injective ((h1 c y).symm.trans (h.trans (he' c' y').symm))⟩
  have hd : ∀ c y, y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p₀) c) → (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p₀.1) := fun c y hy =>
    (mem_dom_iff_member (GlueReg.of_mem hp) hO).2 hy
  have hd' : ∀ c y, y ∈ (𝓕'.S.G c).𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') c) → (⟨c, y⟩ : (NodedSurface.sigma Y').S) ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar p₀'.1) := fun c y hy =>
    (mem_dom_iff_member (GlueReg.of_mem hp') hO').2 hy
  have p1 : ∀ c y, y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p₀) c) → (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p₀.1) (𝓕.agrees_parO p₀) ⟨c, y⟩ ∈ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p₀) p₀.1).punct ↔
      (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∈ B.punct) := fun c y hy =>
    (isShape_withAngles 𝓕.𝔅 p₀.1.2.2).proj_mem_glue_punct (𝓕.agrees_parO p₀) (admissible_withAngles hp) (𝓕.𝔅.free_subset_core _) (hd c y hy)
  have p1' : ∀ c y, y ∈ (𝓕'.S.G c).𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') c) → (MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p₀'.1) (𝓕'.agrees_parO p₀') ⟨c, y⟩ ∈
      (glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_parO p₀') p₀'.1).punct ↔ (⟨c, y⟩ : (NodedSurface.sigma Y').S) ∈ B'.punct) := fun c y hy =>
    (isShape_withAngles 𝓕'.𝔅 p₀'.1.2.2).proj_mem_glue_punct (𝓕'.agrees_parO p₀') (admissible_withAngles hp') (𝓕'.𝔅.free_subset_core _) (hd' c y hy)
  have hpu : ∀ c, ∀ y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p₀) c), ∀ c', ∀ y' ∈ (𝓕'.S.G c').𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') c'),
      ψ.φ (𝓕.T.pr (𝓕.parO p₀) c y) = 𝓕'.T.pr (𝓕'.parO p₀') c' y' → ((⟨c', y'⟩ : (NodedSurface.sigma Y').S) ∈ B'.punct ↔ (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∈ B.punct) :=
    fun c y hy c' y' hy' h => by
      rw [← p1 c y hy, ← p1' c' y' hy', ← (h2 c y c' y').2 h]; exact Φ.punct_iff _
  have hfl : ∀ c, ∀ y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p₀) c),
      (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p₀) p₀.1).floor (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p₀.1) (𝓕.agrees_parO p₀) ⟨c, y⟩) = floorIndex p₀.1.1 (B.floor ⟨c, y⟩) :=
    fun c y hy => glueBuilding_floor (𝓕.agrees_parO p₀) hp (hd c y hy)
  -- marked points
  have m1 : ∀ l (S : Set (NodedSurface.sigma Y).S), S = multiMarks (markedPieces B P) l →
      e.φ '' (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p₀.1) (𝓕.agrees_parO p₀) '' S) = multiMarks (𝓕.T.member (𝓕.parO p₀)) l := by
    rintro l _ rfl
    exact (image_image _ _ _).trans ((image_congr fun z _ => he z.1 z.2).trans (𝓕.T.multiMarks_member (𝓕.parO p₀) l).symm)
  have m1' : ∀ l (S : Set (NodedSurface.sigma Y').S), S = multiMarks (markedPieces B' P') l →
      e'.φ '' (MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p₀'.1) (𝓕'.agrees_parO p₀') '' S) = multiMarks (𝓕'.T.member (𝓕'.parO p₀')) l := by
    rintro l _ rfl
    exact (image_image _ _ _).trans ((image_congr fun z _ => he' z.1 z.2).trans (𝓕'.T.multiMarks_member (𝓕'.parO p₀') l).symm)
  have m2 : ∀ l (S : Set (NodedSurface.sigma Y).S) (S' : Set (NodedSurface.sigma Y').S), S = multiMarks (markedPieces B P) l → S' = multiMarks (markedPieces B' P') l →
      Φ.φ.φ '' (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p₀.1) (𝓕.agrees_parO p₀) '' S) = MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p₀'.1) (𝓕'.agrees_parO p₀') '' S' →
      ψ.φ '' multiMarks (𝓕.T.member (𝓕.parO p₀)) l = multiMarks (𝓕'.T.member (𝓕'.parO p₀')) l := fun l S S' hS hS' h => by
    refine (congrArg (ψ.φ '' ·) (m1 l S hS).symm).trans (Eq.trans ?_ ((congrArg (e'.φ '' ·) h).trans (m1' l S' hS')))
    refine (image_image _ _ _).trans (Eq.trans ?_ (image_image _ _ _).symm)
    exact image_congr fun z _ => congrArg (fun z => e'.φ (Φ.φ.φ z)) (e.symm_φ_apply z)
  obtain ⟨s, hs⟩ := Φ.comm_a
  refine ⟨⟨ψ, fun l hl => ?_, fun c y hy c' y' hy' h => ?_, hpu, s, fun c y hy c' y' hy' h hyp => ?_⟩, h2⟩
  · cases l with
    | neg => exact m2 .neg B.neg B'.neg rfl rfl Φ.neg
    | mark => exact m2 .mark B.mark B'.mark rfl rfl Φ.mark
    | pos => exact m2 .pos B.pos B'.pos rfl rfl Φ.pos
    | extra => exact absurd rfl hl
  · rw [← hfl c y hy, ← Φ.floor, (h2 c y c' y').2 h]
    exact (glueBuilding_floor (𝓕'.agrees_parO p₀') hp' (hd' c' y' hy')).symm
  · have k1 := (p1 c y hy).not.2 hyp
    have k2 := (p1' c' y' hy').not.2 fun h' => hyp ((hpu c y hy c' y' hy' h).1 h')
    have k3 : glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p₀) p₀.1 (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p₀.1) (𝓕.agrees_parO p₀) ⟨c, y⟩) = repVal 𝓕.𝔅 L β p₀.1 ⟨c, y⟩ :=
      glueMap_proj 𝓕.𝔅 L (𝓕.agrees_parO p₀) hβ p₀.1 (hd c y hy)
    have k3' : glueMap β' 𝓕'.𝔅 L' (𝓕'.agrees_parO p₀') p₀'.1 (MultiDisks.proj 𝓕'.𝔅.𝒟 (gluePar p₀'.1) (𝓕'.agrees_parO p₀') ⟨c', y'⟩) = repVal 𝓕'.𝔅 L' β' p₀'.1 ⟨c', y'⟩ :=
      glueMap_proj 𝓕'.𝔅 L' (𝓕'.agrees_parO p₀') hβ' p₀'.1 (hd' c' y' hy')
    have k4 := Φ.comm_u _ k1
    have k5 := hs _ k1
    rw [(h2 c y c' y').2 h] at k4 k5
    have k6 := emb_glueQ (𝓕.agrees_parO p₀) (hv _ k1)
    have k6' := emb_glueQ (𝓕'.agrees_parO p₀') (hv' _ k2)
    refine Prod.ext ?_ ?_
    · refine (congrArg Prod.fst k3').symm.trans (k5.trans ?_)
      exact congrArg₂ (fun (a : ℝ) i => a + s i) (congrArg Prod.fst k3) (hfl c y hy)
    · refine (congrArg Prod.snd k3').symm.trans (k6'.symm.trans ?_)
      refine (congrArg L'.emb k4).trans ((hΘ _).symm.trans (congrArg Θ ?_))
      exact k6.trans (congrArg Prod.snd k3)

end BuildingFamily

end TwoSides

end SFT
