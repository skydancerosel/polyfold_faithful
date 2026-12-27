import SFT.Perturbation.PieceFormsChange
import SFT.Building.SideRules
import SFT.Building.StraightenPieceOps

/-!
# The members of a uniformizing family as glued surfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 11.3; blueprint for the consistent perturbations, D1.7 (κ4).

* `CenterFam.Nice p`: the conditions on `p` for the gluing of forms; **`CenterFam.eventually_nice`**: they hold for all `p ∈ O` near the centre; `nice_toFam`: they hold at all points of a chart.
* **`CenterFam.side`**: the domain of `Ψ(p)`, glued along the necks of the surface at the centre.
* `CenterFam.neck_piece`: the discs and parameters of the necks on the pieces.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace CenterFam

variable (A : CenterFam δ)

/-- The surface before gluing. -/
abbrev Srf : NodedSurface := NodedSurface.sigma A.Y

/-- The points with weights. -/
abbrev Wt : EndSystem A.Srf := endSystem δ A.hB

/-- The necks. -/
abbrev Nk : A.Wt.Necks A.Srf.nodes := A.𝓕.𝔅.necks A.hB

/-- The complex structures `j(v)` on the pieces, `v` the parameter of `p`. -/
abbrev str (p : A.Sp 0) : ∀ c, AlmostComplexStructure E2 (A.Y c).S := fun c => (A.𝓕.S.G c).𝔡.j (A.𝓕.parO p c).1.2

/-- **The conditions on `p`** which are used for the forms along `Ψ(p)`. -/
structure Nice (p : A.Sp 0) : Prop where
  mem : p ∈ A.O
  hat : p.1 ∈ hatDom A.hB
  par : ∀ c, A.𝓕.famPar p c ∈ (A.𝓕.T.F c).O
  good : IsGoodStructure A.B (A.str p)

variable {A}

theorem Nice.reg {p : A.Sp 0} (h : A.Nice p) : GlueReg p.1 := .of_mem (hatDom_subset A.hB h.hat)

/-- **The parameters are nice near the centre.** -/
theorem eventually_nice (A : CenterFam δ) : ∀ᶠ p in 𝓝 A.center, p ∈ A.O → A.Nice p := by
  have h1 := A.𝓕.eventually_famPar_mem_of_mem (p := A.center) A.center_dom.1 A.center_param
  obtain ⟨O₁, o1, o2⟩ := (isRelOpen_hatDom (N := A.N) A.hB).relOpen
  have h2 : ∀ᶠ p in 𝓝 A.center, p.1 ∈ O₁ := by
    have h3 : A.center.1 ∈ hatDom A.hB := mem_hatDom_zero A.v₀
    rw [o2] at h3
    exact (continuous_fst.tendsto A.center).eventually (o1.mem_nhds h3.1)
  have h3 : ∀ᶠ p in 𝓝 A.center, (∀ c, A.𝓕.famPar p c ∈ (A.𝓕.T.F c).O) → IsGoodStructure A.B (A.str p) := by
    have h4 : ∀ c, ∀ᶠ p : A.Sp 0 in 𝓝 A.center, PreservesOrientation (A.Y c) ((A.𝓕.S.G c).𝔡.j (p.2 c)) := fun c => by
      have h5 := eventually_preservesOrientation (X := A.Y c) ((A.𝓕.S.G c).𝔡.smooth 0 (A.𝓕.S.G c).𝔡.zero_mem) (A.𝓕.S.G c).𝔡.j_zero
      have h6 : Tendsto (fun p : A.Sp 0 => p.2 c) (𝓝 A.center) (𝓝 0) := ((continuous_apply c).comp continuous_snd).tendsto A.center
      exact h6.eventually h5
    filter_upwards [eventually_all.2 h4] with p hp hO
    refine A.𝓕.isGoodStructure (A.𝓕.parO p) fun c => ?_
    have e : (A.𝓕.parO p c).1.2 = p.2 c := congrArg Prod.snd (optO_val _ (hO c))
    rw [e]; exact hp c
  filter_upwards [h1, h2, h3] with p a1 a2 a3 hp
  refine ⟨hp, ?_, a1, a3 a1⟩
  rw [o2]; exact ⟨a2, hp.1⟩

/-- The points of a chart are nice. -/
theorem nice_toFam {X : ChartData δ} (D : X.FormData) {p : X.Sp 0} (hp : p ∈ X.O) : X.toFam.Nice p := ⟨(mem_toFam hp).choose, ChartData.mem_hatDom hp, (ChartData.goodAt hp).param, D.good p hp⟩

theorem str_eq {p : A.Sp 0} (h : ∀ c, A.𝓕.famPar p c ∈ (A.𝓕.T.F c).O) : (MultiDisks.withK (A.str p)).j = A.𝓕.strF p.2 := by
  have h1 : A.str p = fun c => (A.𝓕.S.G c).𝔡.j (p.2 c) := funext fun c => congrArg (fun q : (A.𝓕.S.G c).Param => (A.𝓕.S.G c).𝔡.j q.2) (optO_val _ (h c))
  rw [h1]; rfl

theorem dom_eq {p : A.Sp 0} (h : A.Nice p) : A.Nk.below (hatPar p.1) (fun i => glLength (hatPar p.1 i)) = MultiDisks.dom A.𝓕.𝔅.𝒟 (gluePar p.1) := below_eq_dom A.𝓕.𝔅 A.hB h.hat

/-- The points of a piece which are used for the glued surface. -/
theorem mem_dom_piece {p : A.Sp 0} (h : A.Nice p) {c : A.I} {y : (A.Y c).S} :
    inPiece A.Y c y ∈ A.Nk.below (hatPar p.1) (fun i => glLength (hatPar p.1 i)) ↔ y ∈ (A.𝓕.S.G c).𝒟.dom (A.𝓕.T.plumb (A.𝓕.parO p) c) := by
  rw [dom_eq h]; exact BuildingFamily.mem_dom_iff_member h.reg h.par

/-- **The discs and the parameter at a point of a neck**, on the piece which contains it. -/
theorem neck_piece (q : A.Srf.nodes × Bool) {c : A.I} (x : nodalPts (A.Y c)) (h : A.Nk.pt q = ⟨c, x.1⟩) :
    (∀ z, (A.Nk.φ q).symm z = inPiece A.Y c ((A.𝓕.S.G c).𝒟.pt x z)) ∧ ∀ p, A.Nice p → (A.𝓕.T.plumb (A.𝓕.parO p) c).at' x = gluingConst (hatPar p.1 q.1) := by
  have hf : (⟨c, x.1⟩ : A.Srf.S) ∉ A.B.neg ∪ A.B.pos := fun h => Set.disjoint_left.1 A.hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 x.2)
  refine ⟨fun z => ?_, fun p hp => ?_⟩
  · have h1 : A.Nk.φ q = sigmaChart c ((A.𝓕.𝔅.𝒟 c).chart x) := (congrArg A.𝓕.𝔅.chart h).trans (chart_nodal' x hf)
    rw [h1, sigmaChart_symm, A.𝓕.discs c]; rfl
  · have h0 : (A.𝓕.parO p c).1.1 = (A.𝓕.famPar p c).1 := congrArg Prod.fst (optO_val _ (hp.par c))
    have h2 : (A.𝓕.parO p c).1.1 (nodeOf x) = hatPar p.1 q.1 := by
      rw [h0]
      have h3 : Sym2.map (Sigma.mk c) (nodeOf x).1 = q.1.1 := by
        have h4 : (⟨c, x.1⟩ : A.Srf.S) ∈ q.1.1 := h ▸ nodePt_mem A.hB q
        have h5 : Sym2.map (Sigma.mk c) (nodeOf x).1 = s((⟨c, x.1⟩ : A.Srf.S), ⟨c, (partner x).1⟩) := by rw [nodeOf_eq]; rfl
        rw [h5]
        exact A.Srf.disjoint _ (mem_nodes_sigma.2 ⟨c, x, rfl, rfl⟩) _ q.1.2 _ (Sym2.mem_mk_left _ _) h4
      exact congrArg (glPar p.1) h3
    exact congrArg gluingConst h2

theorem exists_neck_eq (A : CenterFam δ) {y : A.Srf.S} (hy : y ∈ A.Srf.nodalPts) : ∃ q, A.Nk.pt q = y := by
  obtain ⟨i, hi, h⟩ := hy
  have h1 := necks_pair A.hB A.𝓕.𝔅 ⟨i, hi⟩
  change i = _ at h1
  rw [h1, Sym2.mem_iff] at h
  rcases h with h | h
  · exact ⟨_, h.symm⟩
  · exact ⟨_, h.symm⟩

/-- **The domain of the glued building `Ψ(p)`**, glued along the necks of the surface at the centre. -/
def side (p : A.Sp 0) (h : A.Nice p) : NeckSide A.Nk where
  a := hatPar p.1
  ha := hatPar_mem h.hat
  κ := (MultiDisks.withK (A.str p)).j
  S₁ := (A.glued p h.mem).dom
  W₁ := (A.glued p h.mem).ends δ
  π := A.pr p
  G := neckGluing_building A.𝓕.𝔅 A.L A.hB (A.𝓕.agrees_parO p) h.hat h.good.free h.mem.2.choose
  inj := h.good.inj
  disc q := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨c, y, hy⟩ : ∃ c, ∃ y : nodalPts (A.Y c), A.Nk.pt q = ⟨c, y.1⟩ := ⟨_, ⟨_, mem_nodalPts_sigma.1 (nodePt_nodal A.hB q)⟩, rfl⟩
    rw [(neck_piece q y hy).1]
    have h4 := A.𝓕.agrees_parO p c
    rw [A.𝓕.discs c] at h4
    exact h4 y _ (SmallDiskStructure.pt_mem_cdisk (mem_closedBall_zero_iff.1 hz) (mem_closedBall_zero_iff.1 hz))

end CenterFam

end SFT.Perturbation
