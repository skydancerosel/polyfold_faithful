import SFT.Perturbation.DiscField
import SFT.Building.FamilyConverge

/-!
# Families of the domain of a building, and their transitions into a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12 and Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.19.

The pieces of a building near `p` are given by the parameters of a family of the domain of one piece of `p`.  Such a family is obtained by restriction from the family of a chart at `p`; it is in general not
a part of a chart at the piece.  Here `CenterFam` is a uniformizing family of the domain of a building with a centre, and nothing else.  The transition from it into a chart `X'` exists
(`ChartData.hasTransitionMap`), and functions which satisfy `LevelSmoothOn` in the chart `X'` are functions of the same kind of the parameters of the family.

* `CenterFam`, `CenterFam.O` (the parameters whose glued data are a building), `CenterFam.glued`; `ChartData.toFam`: the family of a chart.
* `FamChange`, `FamChange.nonempty`: the transition; `FamChange.eventually_iso`.
* **`FamChange.exists_pull`**: a function of level form in `X'` is of this form in the parameters of the family.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

attribute [local instance] marksFintype

/-! ## 1. Families with a centre -/

/-- **A uniformizing family of the domain of a building** `B`, with ambient loops, a cut-off function, and a parameter `v₀` of the maps which describes the map of `B`. -/
structure CenterFam (δ : WeightSequence J) : Type 1 where
  I : Type
  [fintypeI : Fintype I]
  Y : I → NodalSurface 0
  B : BuildingData H (NodedSurface.sigma Y)
  hB : B.IsBuilding 3 (δ.δ 0).δ
  N : ℕ
  L : BaseLoops B N
  P : Set (NodedSurface.sigma Y).S
  F₀ : Set (NodedSurface.sigma Y).S
  𝓕 : BuildingFamily B P F₀
  v₀ : (ZSp δ hB N) 0
  h₀ : IsCenter 𝓕.𝔅 L v₀
  β : ℝ → ℝ
  hβ : IsCutoff β

attribute [instance] CenterFam.fintypeI

/-- The family of a chart. -/
def _root_.SFT.ChartData.toFam (X : ChartData δ) : CenterFam δ := ⟨X.I, X.Y, X.B, X.hB, X.N, X.L, X.P, _, X.𝓕, X.v₀, X.h₀, X.β, X.hβ⟩

namespace CenterFam

variable (A : CenterFam δ)

/-- The space of the parameters `p = ((r, a, ũ), v)`. -/
abbrev Sp : ScBanach := A.𝓕.PSp A.N A.hB

/-- The centre. -/
def center : A.Sp 0 := A.𝓕.pZero A.N A.hB A.v₀

/-- **The parameters with `r ≥ 0` for which the glued data are a building** with values in the hypersurface. -/
def O : Set (A.Sp 0) := {p | (∀ m, 0 ≤ p.1.1 m) ∧ ∃ _ : (glueBuilding A.β A.𝓕.𝔅 A.L (A.𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ,
  ∀ ζ ∉ (glueBuilding A.β A.𝓕.𝔅 A.L (A.𝓕.agrees_parO p) p.1).punct, (glueMap A.β A.𝓕.𝔅 A.L (A.𝓕.agrees_parO p) p.1 ζ).2 ∈ range A.L.emb}

/-- The glued building. -/
def glued (p : A.Sp 0) (hp : p ∈ A.O) : Building H 3 (δ.δ 0).δ := ⟨_, _, hp.2.choose⟩

/-- The point of the glued surface which belongs to `y`. -/
def pr (p : A.Sp 0) (y : (NodedSurface.sigma A.Y).S) : (MultiDisks.glued A.𝓕.𝔅.𝒟 (gluePar p.1) (A.𝓕.agrees_parO p)).S := MultiDisks.proj A.𝓕.𝔅.𝒟 (gluePar p.1) (A.𝓕.agrees_parO p) y

/-- The parameters `(ã, v)`. -/
abbrev Par : Type := ∀ c, (A.𝓕.S.G c).Param

/-- The maps on the surface of the centre. -/
abbrev CoreMap : Type := (NodedSurface.sigma A.Y).S → ℝ × RN A.N

/-- The map `ũ` of the parameter `p = ((r, a, ũ), v)`. -/
def uOf (p : A.Sp 0) : A.CoreMap := mapOf δ A.𝓕.𝔅 A.L A.hB p.1.2.2

/-- A compact set of points which are neither punctures nor nodal points. -/
def Core (K : Set (NodedSurface.sigma A.Y).S) : Prop := IsCompact K ∧ ∀ x ∈ K, x ∉ A.B.punct ∪ (NodedSurface.sigma A.Y).nodalPts

theorem center_dom : A.center.1 ∈ glueDom A.hB := mem_glueDom_of_zero rfl rfl

theorem center_param : ∀ c, A.𝓕.famPar A.center c ∈ (A.𝓕.T.F c).O := (FamConv.exists_center_member (𝓕 := A.𝓕) A.hβ A.h₀).1

theorem center_mem : A.center ∈ A.O := by
  obtain ⟨-, hb, hv, -⟩ := FamConv.exists_center_member (𝓕 := A.𝓕) A.hβ A.h₀
  exact ⟨fun _ => le_rfl, hb, hv⟩

/-- **The member at the centre is the building.** -/
theorem exists_isoCenter : Nonempty (Building.Iso (bld A.hB) (A.glued A.center A.center_mem)) := by
  obtain ⟨-, hb, hv, h⟩ := FamConv.exists_center_member (𝓕 := A.𝓕) A.hβ A.h₀
  exact h

end CenterFam

theorem CenterFam.Core.union {A : CenterFam δ} {K K' : Set (NodedSurface.sigma A.Y).S} (h : A.Core K) (h' : A.Core K') : A.Core (K ∪ K') := ⟨h.1.union h'.1, fun x hx => hx.elim (h.2 x) (h'.2 x)⟩

/-- The parameters of a chart are parameters of its family, with the same glued buildings. -/
theorem mem_toFam {X : ChartData δ} {p : X.Sp 0} (hp : p ∈ X.O) : ∃ h : p ∈ X.toFam.O, X.toFam.glued p h = X.glued p hp := ⟨⟨r_nonneg hp, isBuilding hp, mem_range hp⟩, rfl⟩

variable {A : CenterFam δ} {X' : ChartData δ}

theorem CenterFam.gluePar_center_zero (A : CenterFam δ) : gluePar A.center.1 = 0 := gluePar_center A.v₀

/-- **Near the centre the glued maps are `ũ` on every compact part of the core.** -/
theorem CenterFam.visible_center {K : Set (NodedSurface.sigma A.Y).S} (hK : A.Core K) :
    ∀ᶠ p in 𝓝 A.center, ∀ x ∈ K, x ∈ MultiDisks.dom A.𝓕.𝔅.𝒟 (gluePar p.1) ∧ repVal A.𝓕.𝔅 A.L A.β p.1 x = tShift (gluedShift p.1.1 (flo A.hB x)) (A.uOf p x) := by
  refine (hK.1.eventually_forall_of_forall_eventually (P := fun (p : A.Sp 0) x => x ∈ MultiDisks.dom A.𝓕.𝔅.𝒟 (gluePar p.1) ∧
    repVal A.𝓕.𝔅 A.L A.β p.1 x = tShift (gluedShift p.1.1 (flo A.hB x)) (A.uOf p x)) fun x₀ hx₀ => ?_).mono fun p h => h
  obtain ⟨c, q₀⟩ := x₀
  have hn := hK.2 _ hx₀
  refine nhds_piece (p := fun z : A.Sp 0 × (NodedSurface.sigma A.Y).S => z.2 ∈ MultiDisks.dom A.𝓕.𝔅.𝒟 (gluePar z.1.1) ∧
    repVal A.𝓕.𝔅 A.L A.β z.1.1 z.2 = tShift (gluedShift z.1.1.1 (flo A.hB z.2)) (A.uOf z.1 z.2)) ?_
  have cx : ContinuousAt (fun z : A.Sp 0 × (A.Y c).S => z.1.1) (A.center, q₀) := (continuous_fst.comp continuous_fst).continuousAt
  have h1 := eventually_repVal_eq (𝔅 := A.𝓕.𝔅) (L := A.L) (hB := A.hB) A.hβ (Z := A.Sp 0 × (A.Y c).S) (x := fun z => z.1.1) (z₀ := (A.center, q₀)) (v₀ := A.v₀) cx rfl (c := c) (q := fun z => z.2)
    continuousAt_snd hn (f := flo A.hB ⟨c, q₀⟩) rfl
  have cq : Tendsto (fun z : A.Sp 0 × (A.Y c).S => (⟨c, z.2⟩ : (NodedSurface.sigma A.Y).S)) (𝓝 (A.center, q₀)) (𝓝 ⟨c, q₀⟩) :=
    ((isOpenEmbedding_pieceMk (Y := A.Y) c).continuous.comp continuous_snd).tendsto (A.center, q₀)
  let _ := A.hB.fintypeFree
  have h2 := cq.eventually (flo_near (hB := A.hB) ⟨c, q₀⟩)
  -- the domain
  have hg : GlueReg A.center.1 := .of_mem A.center_dom
  have hC : Tendsto (fun z : A.Sp 0 × (A.Y c).S => (gluePar z.1.1 c, z.2)) (𝓝 (A.center, q₀)) (𝓝 (gluePar A.center.1 c, q₀)) := by
    refine Tendsto.prodMk_nhds (tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun e => ?_)) (continuous_snd.tendsto _)
    obtain ⟨y, rfl⟩ := exists_nodeOf e
    change Tendsto (fun z : A.Sp 0 × (A.Y c).S => (gluePar z.1.1 c).at' y) _ (𝓝 ((gluePar A.center.1 c).at' y))
    have h3 : ContinuousAt (fun z : A.Sp 0 × (A.Y c).S => glPar z.1.1 s((⟨c, y.1⟩ : (NodedSurface.sigma A.Y).S), ⟨c, (partner y).1⟩)) (A.center, q₀) :=
      ContinuousAt.comp (g := fun x : (GSp δ A.hB A.N) 0 => glPar x s((⟨c, y.1⟩ : (NodedSurface.sigma A.Y).S), ⟨c, (partner y).1⟩)) (contDiffAt_glPar A.hB 0 (x := A.center.1) hg.mem _).continuousAt cx
    refine (contDiff_gluingConst.continuous.continuousAt.comp h3).congr ?_ |>.tendsto
    filter_upwards [cx.eventually hg.eventually] with z a using (a.at_eq c y).symm
  have hq₀ : q₀ ∈ (A.𝓕.𝔅.𝒟 c).dom (gluePar A.center.1 c) := by rw [CenterFam.gluePar_center_zero]; exact fun x hx => absurd rfl hx
  have h4 := hC.eventually (eventually_mem_dom hq₀ fun h => hn (Or.inr (mem_nodalPts_sigma.2 h)))
  filter_upwards [h1, h2, h4] with z a b d
  refine ⟨d, ?_⟩
  rw [b]
  refine Eq.trans ?_ (congrArg (tShift (gluedShift z.1.1.1 (flo A.hB ⟨c, q₀⟩))) a)
  exact Prod.ext (by simp only [tShift]; ring) rfl

/-! ## 2. The transition -/

/-- **The data of the transition** from the centre of `X` to the point `p₀'` of `X'`, over the isomorphism `Φ₀`. -/
structure FamChange (A : CenterFam δ) (X' : ChartData δ) {p₀' : X'.Sp 0} (hp' : p₀' ∈ X'.O) (Φ₀ : Building.Iso (A.glued A.center A.center_mem) (X'.glued p₀' hp')) where
  Θ : RN A.N → RN X'.N
  smooth_Θ : ContDiff ℝ ∞ Θ
  Θ_emb : ∀ q, Θ (A.L.emb q) = X'.L.emb q
  S : StartIso A.𝓕 X'.𝓕 A.L X'.L A.β X'.β Θ A.center p₀'
  D : MoveData S
  start : ∀ c y c' y', Φ₀.φ.φ (A.pr A.center ⟨c, y⟩) = X'.pr p₀' ⟨c', y'⟩ ↔ S.ψ.φ (A.𝓕.T.pr (A.𝓕.parO A.center) c y) = X'.𝓕.T.pr (X'.𝓕.parO p₀') c' y'
  M : MovedPoints D X'.K X'.pts_subset
  T : M.Heights X'.lam
  O : Set (A.Sp 0)
  /-- the map between the parameters -/
  f : A.Sp 0 → X'.Sp 0
  tr : IsTransitionMap T O f

/-- **The data exist.** -/
theorem FamChange.nonempty [CompactSpace Q] {p₀' : X'.Sp 0} (hp' : p₀' ∈ X'.O) (Φ₀ : Building.Iso (A.glued A.center A.center_mem) (X'.glued p₀' hp')) : Nonempty (FamChange A X' hp' Φ₀) := by
  have hO := A.center_param
  obtain ⟨-, hb, hv⟩ := A.center_mem
  obtain ⟨Θ, -, h1, -, h2, -⟩ := exists_contDiff_change (IsProperEmbedding.of_compactSpace A.L.smooth A.L.embedding.injective A.L.immersion : IsProperEmbedding E A.L.emb) X'.isProperEmbedding
  obtain ⟨S, h3⟩ := BuildingFamily.exists_startIso A.hβ X'.hβ h2 A.center_dom (mem_glueDom hp') hO (goodAt hp').param hb (isBuilding hp') hv (mem_range hp') Φ₀
  obtain ⟨D⟩ := BuildingFamily.exists_moveData S
  obtain ⟨M, -⟩ := D.exists_movedPoints X'.pts_subset A.hβ X'.hβ h1 (.of_mem A.center_dom) hO (.of_mem (mem_glueDom hp')) (goodAt hp') X'.anchor_off (sat hp') (G := fun _ => True) (Eventually.of_forall fun _ => trivial)
  obtain ⟨T⟩ := M.exists_heights X'.lam A.hβ X'.hβ h1 (.of_mem A.center_dom) hO (.of_mem (mem_glueDom hp')) (r_nonneg hp') (goodAt hp') Φ₀.top.symm X'.anchor_off (level_eq hp')
  obtain ⟨O, f, h4⟩ := X'.hasTransitionMap A.𝓕 A.L A.hβ A.center_dom hO hb hv hp' Φ₀ h1 h2 h3 T
  exact ⟨⟨Θ, h1, h2, S, D, h3, M, T, O, f, h4⟩⟩

namespace FamChange

variable {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (A.glued A.center A.center_mem) (X'.glued p₀' hp')} (C : FamChange A X' hp' Φ₀)

/-- The parameters `((ã, v), ξ)`. -/
abbrev Par : Type := ConPar C.D X'.K

/-- The base point. -/
def b₀ : C.Par := bas C.D X'.K X'.pts_subset

/-- The parameters of `p`. -/
def parAt (p : A.Sp 0) : C.Par := (A.𝓕.famPar p, C.M.x p)

theorem f_center : C.f A.center = p₀' := C.tr.start

theorem parAt_center : C.parAt A.center = C.b₀ := Prod.ext rfl C.M.start

theorem tendsto_parAt : Tendsto C.parAt (𝓝 A.center) (𝓝 C.b₀) := by
  have h1 : Tendsto A.𝓕.famPar (𝓝 A.center) (𝓝 (A.𝓕.famPar A.center)) := tendsto_pi_nhds.2 fun c => (A.𝓕.continuousAt_famPar (p := A.center) A.center_dom.1 c)
  have h2 : Tendsto C.M.x (𝓝 A.center) (𝓝 (C.D.xi0 X'.K X'.pts_subset)) := by
    have a1 : ContinuousAt C.M.x A.center := ((C.M.contDiffOn 0).continuousOn A.center C.M.mem_U).continuousAt (C.M.isOpen_U.mem_nhds C.M.mem_U)
    rw [ContinuousAt, C.M.start] at a1; exact a1
  exact h1.prodMk_nhds h2

/-- The map `f` is continuous at the centre, on `O`. -/
theorem tendsto_f : Tendsto C.f (𝓝[A.O] A.center) (𝓝 p₀') := by
  have h5 := continuousOn_of_isScSmooth C.tr.smooth A.center ⟨C.tr.mem, A.center_mem.1⟩
  have h6 : ContinuousWithinAt C.f {p | ∀ m, 0 ≤ p.1.1 m} A.center := (continuousWithinAt_inter' (mem_nhdsWithin_of_mem_nhds (C.tr.isOpen.mem_nhds C.tr.mem))).1 (by rwa [inter_comm] at h5)
  have h7 : ContinuousWithinAt C.f A.O A.center := h6.mono fun p hp => hp.1
  rw [ContinuousWithinAt, C.f_center] at h7; exact h7

/-- **An isomorphism `Ψ(p) → Ψ'(f(p))` which is over the map of the parameters**: it is the one given by the family of isomorphisms of the surfaces. -/
def Over {p : A.Sp 0} (hp : p ∈ A.O) (hq : C.f p ∈ X'.O) (Ψ : Building.Iso (A.glued p hp) (X'.glued (C.f p) hq)) : Prop := ∀ c y q,
    Ψ.φ.φ (A.pr p ⟨c, y⟩) = X'.pr (C.f p) ⟨C.D.e c, q⟩ ↔ (C.D.g c).inv (C.D.tau X'.K (p, C.M.x p) c) (C.M.tgtPr p c q) = (A.𝓕.S.G c).𝒟.proj (A.𝓕.T.plumb (A.𝓕.parO p) c) y

/-- **The isomorphisms over `f`.** -/
theorem eventually_iso : ∀ᶠ p in 𝓝 A.center, ∀ hp : p ∈ A.O, p ∈ C.O ∧ p ∈ C.M.U ∧ ∃ (hq : C.f p ∈ X'.O) (Ψ : Building.Iso (A.glued p hp) (X'.glued (C.f p) hq)), C.Over hp hq Ψ := by
  obtain ⟨O₁, n1, n2, n3, n4⟩ := C.tr.exists_iso A.hβ C.Θ_emb A.center_dom
  filter_upwards [n1.mem_nhds n2, C.M.isOpen_U.mem_nhds C.M.mem_U] with p h1 h2 hp
  exact ⟨n3 h1, h2, n4 p h1 (hp.1) (hp.2.choose) (hp.2.choose_spec)⟩

/-- At the centre there is no gluing. -/
theorem _root_.SFT.Perturbation.CenterFam.plumb_center (A : CenterFam δ) (c : A.I) (x : nodalPts (A.Y c)) : (A.𝓕.T.plumb (A.𝓕.parO A.center) c).at' x = 0 := by
  have h1 := gluePar_eq (𝓕 := A.𝓕) (.of_mem A.center_dom) (A.center_param)
  rw [CenterFam.gluePar_center_zero] at h1
  rw [← h1]; rfl

/-- **The lifts at the base point**: floors and punctures correspond. -/
theorem lift_center {x : (NodedSurface.sigma X'.Y).S} {s : (NodedSurface.sigma A.Y).S} (hx : x ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1)) (h : LiftAt C.D X'.K C.b₀ x s) :
    (x ∈ X'.B.punct ↔ s ∈ A.B.punct) ∧ floorIndex p₀'.1.1 (X'.B.floor x) = A.B.floor s := by
  obtain ⟨c, q, y, rfl, rfl, h1, h2⟩ := h
  have hq := Change.mem_dom' hp' hx
  obtain ⟨⟨c₁, ζ⟩, hζ⟩ := C.S.ψ.φ.surjective (X'.𝓕.T.pr (X'.𝓕.parO p₀') (C.D.e c) q)
  obtain ⟨y₁, hy₁, rfl⟩ := GluingRel.exists_rep (G := (A.𝓕.S.G c₁).𝒟.plumb _) ζ
  obtain rfl : c₁ = c := C.D.e.injective (congrArg Sigma.fst ((C.D.eq c₁ _).symm.trans hζ))
  have h3 := C.D.start_apply (K' := X'.K) X'.pts_subset (A.center_param) c₁ (y := y₁) (q := q) hq hζ
  have h4 : (C.D.g c₁).inv (tauB C.D X'.K C.b₀ c₁) ((X'.𝓕.S.G (C.D.e c₁)).𝒟.proj ((X'.𝓕.T.F (C.D.e c₁)).c .exponential ((C.D.g c₁).μ (tauB C.D X'.K C.b₀ c₁))) q) = (A.𝓕.S.G c₁).𝒟.proj _ y₁ := by
    have h5 := (PtGerm.inv_apply (C.D.g c₁) (C.M.germ A.center C.M.mem_U _ (C.M.mem_V _ C.M.mem_U) c₁)).1
    rw [C.M.start] at h5
    exact (congrArg _ h3).symm.trans (h5 _)
  have hz : ∀ x, (GluingProfile.exponential.par (tauB C.D X'.K C.b₀ c₁).1).at' x = 0 := fun x => CenterFam.plumb_center A c₁ x
  obtain rfl : y = y₁ := (proj_inj_zero hz).1 (h2.trans h4)
  refine ⟨C.S.punct c₁ y hy₁ _ q hq hζ, (C.S.floor c₁ y hy₁ _ q hq hζ).trans ?_⟩
  exact floorIndex_const_zero (A.hB.floor_le _)

/-! ## 3. The change of the domain -/

/-- **The maps `θ_b` on a compact part of the core of `X'`**, with values in a compact part of the core of `X`. -/
theorem exists_coreLift {C' : Set (NodedSurface.sigma X'.Y).S} (hC' : Core X' C') (hd : ∀ x ∈ C', x ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1)) :
    ∃ (θ : C.Par → (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma A.Y).S) (V : Set C.Par) (K₀ : Set (NodedSurface.sigma A.Y).S), IsOpen V ∧ C.b₀ ∈ V ∧ A.Core K₀ ∧
      (∀ x ∈ C', floorIndex p₀'.1.1 (X'.B.floor x) = A.B.floor (θ C.b₀ x)) ∧
      ∀ b ∈ V, ∀ x ∈ C', ContMDiffAt (𝓘(ℝ, C.Par).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : C.Par × (NodedSurface.sigma X'.Y).S => θ z.1 z.2) (b, x) ∧ LiftAt C.D X'.K b x (θ b x) ∧ θ b x ∈ K₀ ∧
        A.B.floor (θ b x) = A.B.floor (θ C.b₀ x) := by
  obtain ⟨θ, h1, h2⟩ := exists_liftMap (D := C.D) (K' := X'.K) X'.pts_subset (A.center_param) (CenterFam.plumb_center A) hC'.1 fun x hx => ⟨Change.mem_dom' hp' (hd x hx), fun h => hC'.2 x hx (Or.inr (mem_nodalPts_sigma.2 h))⟩
  change ∀ x ∈ C', θ C.b₀ x ∉ _ at h1
  change ∀ᶠ b in 𝓝 C.b₀, _ at h2
  have h0 := h2.self_of_nhds
  have hoff : ∀ x ∈ C', θ C.b₀ x ∉ A.B.punct ∪ (NodedSurface.sigma A.Y).nodalPts := fun x hx h => h.elim (fun h => hC'.2 x hx (Or.inl ((C.lift_center (hd x hx) (h0 x hx).2).1.2 h))) (h1 x hx)
  have hc : ∀ x ∈ C', Tendsto (fun z : C.Par × (NodedSurface.sigma X'.Y).S => θ z.1 z.2) (𝓝 (C.b₀, x)) (𝓝 (θ C.b₀ x)) := fun x hx => (h0 x hx).1.continuousAt
  have hc' : ∀ x ∈ C', Tendsto (θ C.b₀) (𝓝 x) (𝓝 (θ C.b₀ x)) := fun x hx => (hc x hx).comp ((Continuous.prodMk_right C.b₀).tendsto x)
  have hK : IsCompact (θ C.b₀ '' C') := hC'.1.image_of_continuousOn fun x hx => (show ContinuousAt _ x from hc' x hx).continuousWithinAt
  have hG : IsOpen (A.B.punct ∪ (NodedSurface.sigma A.Y).nodalPts)ᶜ := (A.hB.finite_punct.isClosed.union (NodedSurface.sigma A.Y).finite_nodalPts.isClosed).isOpen_compl
  obtain ⟨K₀, k1, k2, k3⟩ := exists_compact_between hK hG (by rintro _ ⟨x, hx, rfl⟩; exact hoff x hx)
  have key : ∀ᶠ b in 𝓝 C.b₀, ∀ x ∈ C', θ b x ∈ K₀ ∧ A.B.floor (θ b x) = A.B.floor (θ C.b₀ x) := by
    refine hC'.1.eventually_forall_of_forall_eventually (P := fun b x => θ b x ∈ K₀ ∧ A.B.floor (θ b x) = A.B.floor (θ C.b₀ x)) fun x₀ hx₀ => ?_
    have f1 := (IsLocallyConstant.iff_eventually_eq _).1 A.hB.floor_const (θ C.b₀ x₀)
    filter_upwards [(hc x₀ hx₀).eventually (mem_interior_iff_mem_nhds.1 (k2 ⟨x₀, hx₀, rfl⟩)), (hc x₀ hx₀).eventually f1,
      (continuous_snd.tendsto (C.b₀, x₀)).eventually ((hc' x₀ hx₀).eventually f1)] with z a1 a2 a3 using ⟨a1, a2.trans a3.symm⟩
  obtain ⟨V, v1, v2, v3⟩ := _root_.mem_nhds_iff.1 (h2.and key)
  exact ⟨θ, V, K₀, v2, v3, ⟨k1, k3⟩, fun x hx => (C.lift_center (hd x hx) (h0 x hx).2).2, fun b hb x hx => ⟨((v1 hb).1 x hx).1, ((v1 hb).1 x hx).2, (v1 hb).2 x hx⟩⟩

/-- The averages over the points `θ_b(υ)`, `υ` an anchor of `X'` on the floor `j`. -/
def avg (θ : C.Par → (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma A.Y).S) (b : C.Par) (u : A.CoreMap) (j : Fin (X'.B.top + 1)) : ℝ :=
  ((X'.A.Υ j).card : ℝ)⁻¹ * ∑ υ ∈ X'.A.Υ j, (u (θ b υ)).1

/-- **The map of the second chart**, on the core: `ũ ∘ θ_b` in the ambient space of `X'`, shifted such that the averages over the anchors are those of `X'`. -/
def newU (θ : C.Par → (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma A.Y).S) (b : C.Par) (u : A.CoreMap) : CoreMap X' := fun x =>
  ((u (θ b x)).1 - C.avg θ b u (flo X'.hB x) + X'.lam (flo X'.hB x), C.Θ (u (θ b x)).2)

section Values

variable {C' : Set (NodedSurface.sigma X'.Y).S} {θ : C.Par → (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma A.Y).S} {V : Set C.Par} {K₀ : Set (NodedSurface.sigma A.Y).S}

/-- The glued map of `X` at the point `φ_p⁻¹(x)`. -/
theorem oldVal_eq' {p : A.Sp 0} (hpU : p ∈ C.M.U) (hvis : ∀ x ∈ K₀, x ∈ MultiDisks.dom A.𝓕.𝔅.𝒟 (gluePar p.1) ∧ repVal A.𝓕.𝔅 A.L A.β p.1 x = tShift (gluedShift p.1.1 (flo A.hB x)) (A.uOf p x))
    {c : A.I} {q : (X'.Y (C.D.e c)).S} {s : (NodedSurface.sigma A.Y).S} (hs : s ∈ K₀) (hl : LiftAt C.D X'.K (C.parAt p) ⟨C.D.e c, q⟩ s) :
    C.M.oldVal p c q = tShift (gluedShift p.1.1 (flo A.hB s)) (A.uOf p s) := by
  obtain ⟨y, rfl, h1, h2⟩ := LiftAt.iff.1 hl
  exact (C.M.oldVal_eq A.hβ hpU h1 h2.symm).trans (hvis _ hs).2

/-- **The map `ũ'(f(p))` on a compact part of the core.** -/
theorem eventually_uOf {K' : Set (NodedSurface.sigma X'.Y).S} (hK' : Core X' K') (hv : Visible X' K' p₀') (hV : IsOpen V) (hb : C.b₀ ∈ V) (hK₀ : A.Core K₀)
    (hfl : ∀ x ∈ K' ∪ Change.anchorSet X', floorIndex p₀'.1.1 (X'.B.floor x) = A.B.floor (θ C.b₀ x))
    (hθ : ∀ b ∈ V, ∀ x ∈ K' ∪ Change.anchorSet X', LiftAt C.D X'.K b x (θ b x) ∧ θ b x ∈ K₀ ∧ A.B.floor (θ b x) = A.B.floor (θ C.b₀ x)) :
    ∀ᶠ p in 𝓝 A.center, p ∈ A.O → ∀ x ∈ K', uOf (C.f p) x = C.newU θ (C.parAt p) (A.uOf p) x := by
  filter_upwards [CenterFam.visible_center hK₀, C.tendsto_parAt.eventually (hV.mem_nhds hb), C.eventually_iso, eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually hv)] with p a1 a2 a3 a4 hp x hx
  obtain ⟨b1, b2, hq, -⟩ := a3 hp
  obtain ⟨d1, d2⟩ := a4 hp hq x hx
  have hr := hp.1
  have hθ := hθ _ a2
  -- the average
  have hmean : C.D.mean X'.A (p, C.M.x p) (flo X'.hB x) = C.avg θ (C.parAt p) (A.uOf p) (flo X'.hB x) + gluedShift p.1.1 (flo A.hB (θ (C.parAt p) x)) := by
    have hc : ((X'.A.Υ (flo X'.hB x)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (X'.A.nonempty _))
    have h1 : ∀ υ ∈ X'.A.Υ (flo X'.hB x), (C.M.oldVal p (preC C.D.e υ) (preQ C.D.e υ)).1 = (A.uOf p (θ (C.parAt p) υ)).1 + gluedShift p.1.1 (flo A.hB (θ (C.parAt p) x)) := fun υ hυ => by
      have hυ' : υ ∈ K' ∪ Change.anchorSet X' := Or.inr (mem_iUnion.2 ⟨_, hυ⟩)
      obtain ⟨e1, e2, e3⟩ := hθ υ hυ'
      have e4 : LiftAt C.D X'.K (C.parAt p) ⟨C.D.e (preC C.D.e υ), preQ C.D.e υ⟩ (θ (C.parAt p) υ) := by rw [pre_eq]; exact e1
      have e5 : flo A.hB (θ (C.parAt p) υ) = flo A.hB (θ (C.parAt p) x) := Fin.ext (by
        change A.B.floor _ = A.B.floor _
        rw [e3, (hθ x (Or.inl hx)).2.2, ← hfl υ hυ', ← hfl x (Or.inl hx), X'.A.floor _ υ hυ]; rfl)
      rw [C.oldVal_eq' b2 a1 e2 e4, e5]; rfl
    have h2 : C.D.mean X'.A (p, C.M.x p) (flo X'.hB x) = ((X'.A.Υ (flo X'.hB x)).card : ℝ)⁻¹ * ∑ υ ∈ X'.A.Υ (flo X'.hB x), (C.M.oldVal p (preC C.D.e υ) (preQ C.D.e υ)).1 := rfl
    rw [h2, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hc]; rfl
  obtain ⟨c, q, rfl⟩ := exists_pre C.D.e x
  obtain ⟨e1, e2, -⟩ := hθ _ (Or.inl hx)
  have hold := C.oldVal_eq' b2 a1 e2 e1
  -- the values of the glued map
  have hval := C.tr.val_eq p b1 hr c q d1 fun h => hK'.2 _ hx (Or.inl h)
  have hglue : glueAt X'.β X'.𝓕.𝔅 X'.L (X'.𝓕.agrees_parO (C.f p)) (C.f p).1 ⟨C.D.e c, q⟩ = repVal X'.𝓕.𝔅 X'.L X'.β (C.f p).1 ⟨C.D.e c, q⟩ :=
    vecGlue_proj (U := fun y => shiftedMap X'.𝓕.𝔅 X'.L (C.f p).1 ⟨C.D.e c, y⟩) X'.hβ d1
  rw [hglue, d2, C.tr.r_eq p b1 hr] at hval
  have h3 : uOf (C.f p) ⟨C.D.e c, q⟩ = ((C.M.newVal X'.lam p c q).1, C.Θ (C.M.newVal X'.lam p c q).2) :=
    have h4 : (uOf (C.f p) ⟨C.D.e c, q⟩).2 = C.Θ (C.M.newVal X'.lam p c q).2 := congrArg Prod.snd hval
    Prod.ext (add_right_cancel (congrArg Prod.fst hval)) h4
  rw [h3, MovedPoints.newVal, hold]
  refine Prod.ext ?_ rfl
  simp only [tShift, MovedPoints.lev, newU]
  rw [hmean]; ring

end Values

/-! ## 4. The change of the chart -/

/-- The parameters `(ã', v')` of the isomorphic surface. -/
def newPar (b : C.Par) : ParOf X' := fun c' => (C.D.germ.total (fun c => tauB C.D X'.K b c) c').1

theorem newPar_apply (b : C.Par) (c : A.I) : C.newPar b (C.D.e c) = ((C.D.g c).μ (ptTau (A.𝓕.T.F c) (C.D.y c) (wB C.D X'.K b c))).1 := congrArg Subtype.val (C.D.germ.total_apply _ c)

theorem eventually_contDiffAt_newPar : ∀ᶠ b in 𝓝 C.b₀, ContDiffAt ℝ ∞ C.newPar b := by
  have h1 : ∀ᶠ b in 𝓝 C.b₀, ∀ c, ContDiffAt ℝ ∞ (fun w => ((C.D.g c).μ (ptTau (A.𝓕.T.F c) (C.D.y c) w)).1) (wB C.D X'.K b c) :=
    eventually_all.2 fun c => (tendsto_wB X'.K X'.pts_subset (A.center_param) c).eventually (C.D.g c).contDiffAt_μ
  filter_upwards [h1] with b hb
  refine contDiffAt_pi.2 fun c' => ?_
  obtain ⟨c, rfl⟩ := C.D.e.surjective c'
  have h2 := ContDiffAt.comp (g := fun w => ((C.D.g c).μ (ptTau (A.𝓕.T.F c) (C.D.y c) w)).1) (f := fun b => wB C.D X'.K b c) b (hb c) (contDiff_wB c).contDiffAt
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun b => C.newPar_apply b c)

theorem eventually_famPar : ∀ᶠ p in 𝓝 A.center, p ∈ A.O → X'.𝓕.famPar (C.f p) = C.newPar (C.parAt p) := by
  filter_upwards [C.eventually_iso] with p a1 hp
  obtain ⟨b1, -, hq, -⟩ := a1 hp
  funext c'
  have h1 : (X'.𝓕.parO (C.f p) c').1 = (C.M.par p c').1 := congrArg Subtype.val (congrFun (C.tr.par_eq p b1 (hp.1)) c')
  exact (optO_val _ ((goodAt hq).param c')).symm.trans h1

variable (A) in
/-- The parameters and the maps of the family form families of class `C^1` near the centre. -/
theorem _root_.SFT.Perturbation.CenterFam.isFam_uOf {K : Set (NodedSurface.sigma A.Y).S} (hK : A.Core K) : IsFam K 1 (fun p : A.Sp 0 => A.𝓕.famPar p) (fun p => A.uOf p) A.center :=
  isFam_chart A.𝓕 A.L 0 hK.2 (p := A.center) A.center_dom.1

variable (A) in
theorem _root_.SFT.Perturbation.CenterFam.eventually_mem {K : Set (NodedSurface.sigma A.Y).S} (hK : A.Core K) {𝒰 : Set (A.Par × A.CoreMap)} (h : IsDom K 𝒰) (hm : (A.𝓕.famPar A.center, A.uOf A.center) ∈ 𝒰) :
    ∀ᶠ p in 𝓝 A.center, (A.𝓕.famPar p, A.uOf p) ∈ 𝒰 := h.isOpen (A.isFam_uOf hK) hm

/-- **The positions of the additional points.** -/
theorem exists_moved : ∃ (K : Set (NodedSurface.sigma A.Y).S) (𝒰 : Set (A.Par × A.CoreMap)) (Ξ : A.Par → A.CoreMap → (X'.K.pts → E2)), A.Core K ∧ LevelSmoothOn K 𝒰 Ξ ∧
    ∀ᶠ p in 𝓝 A.center, (A.𝓕.famPar p, A.uOf p) ∈ 𝒰 ∧ C.M.x p = Ξ (A.𝓕.famPar p) (A.uOf p) := by
  obtain ⟨K, 𝒰, Ξ, h1, h2, h3, h4⟩ := exists_levelSmooth_moved C.M (v₀ := A.v₀) rfl A.hβ X'.hβ C.smooth_Θ (.of_mem (mem_glueDom hp')) (goodAt hp') X'.anchor_off (sat hp')
  exact ⟨K, 𝒰, Ξ, ⟨h1, h2⟩, h3, h4⟩

/-- **The parameters `(ã, v, ξ)` of the isomorphisms** are smooth on every level. -/
theorem exists_theta (c : A.I) : ∃ (K : Set (NodedSurface.sigma A.Y).S) (𝒰 : Set (A.Par × A.CoreMap)) (F : A.Par → A.CoreMap → C.D.WSp c), A.Core K ∧ LevelSmoothOn K 𝒰 F ∧
    ∀ᶠ p in 𝓝 A.center, (A.𝓕.famPar p, A.uOf p) ∈ 𝒰 ∧ C.M.theta p c = F (A.𝓕.famPar p) (A.uOf p) := by
  obtain ⟨K, 𝒰, Ξ, h1, h2, h3⟩ := C.exists_moved
  have h4 : LevelSmoothOn K 𝒰 fun (b : A.Par) (u : A.CoreMap) => ((b, Ξ b u) : C.Par) := ((levelSmoothOn_param isOpen_univ contDiffOn_id).mono h2.dom fun _ _ => mem_univ _).prodMk h2
  refine ⟨K, 𝒰, _, h1, h4.smooth_comp (g := fun b => wB C.D X'.K b c) fun _ _ _ => (contDiff_wB c).contDiffAt, h3.mono fun p hp => ⟨hp.1, ?_⟩⟩
  change C.D.w X'.K (p, C.M.x p) c = _
  rw [hp.2]; rfl

/-- The map which gives `ũ'` from the values of `ũ`. -/
def valMap (z : (A.Par × ((X'.K.pts → E2) × (Fin (X'.B.top + 1) → ℝ))) × ((NodedSurface.sigma X'.Y).S × (ℝ × RN A.N))) : ℝ × RN X'.N :=
  (z.2.2.1 - z.1.2.2 (flo X'.hB z.2.1) + X'.lam (flo X'.hB z.2.1), C.Θ z.2.2.2)

theorem contMDiffAt_valMap (z : (A.Par × ((X'.K.pts → E2) × (Fin (X'.B.top + 1) → ℝ))) × ((NodedSurface.sigma X'.Y).S × (ℝ × RN A.N))) :
    ContMDiffAt (𝓘(ℝ, A.Par × ((X'.K.pts → E2) × (Fin (X'.B.top + 1) → ℝ))).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ × RN A.N))) 𝓘(ℝ, ℝ × RN X'.N) ∞ C.valMap z := by
  let _ := X'.hB.fintypeFree
  set j := flo X'.hB z.2.1 with hj
  let g : (A.Par × ((X'.K.pts → E2) × (Fin (X'.B.top + 1) → ℝ))) × (ℝ × RN A.N) → ℝ × RN X'.N := fun y => (y.2.1 - y.1.2.2 j + X'.lam j, C.Θ y.2.2)
  have hg : ContDiff ℝ ∞ g := by
    refine ContDiff.prodMk ?_ (C.smooth_Θ.comp (contDiff_snd.comp contDiff_snd))
    exact ((contDiff_fst.comp contDiff_snd).sub ((contDiff_apply ℝ ℝ j).comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))).add contDiff_const
  have h1 : ContMDiffAt (𝓘(ℝ, A.Par × ((X'.K.pts → E2) × (Fin (X'.B.top + 1) → ℝ))).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ × RN A.N))) 𝓘(ℝ, (A.Par × ((X'.K.pts → E2) × (Fin (X'.B.top + 1) → ℝ))) × (ℝ × RN A.N)) ∞
      (fun z : (A.Par × ((X'.K.pts → E2) × (Fin (X'.B.top + 1) → ℝ))) × ((NodedSurface.sigma X'.Y).S × (ℝ × RN A.N)) => (z.1, z.2.2)) z :=
    contMDiffAt_fst.prodMk_space (contMDiffAt_snd.comp z contMDiffAt_snd)
  refine (ContMDiffAt.comp (I' := 𝓘(ℝ, (A.Par × ((X'.K.pts → E2) × (Fin (X'.B.top + 1) → ℝ))) × (ℝ × RN A.N))) z hg.contMDiff.contMDiffAt h1).congr_of_eventuallyEq ?_
  have h2 : Tendsto (fun z : (A.Par × ((X'.K.pts → E2) × (Fin (X'.B.top + 1) → ℝ))) × ((NodedSurface.sigma X'.Y).S × (ℝ × RN A.N)) => z.2.1) (𝓝 z) (𝓝 z.2.1) := (continuous_fst.comp continuous_snd).tendsto z
  filter_upwards [h2.eventually (flo_near (hB := X'.hB) z.2.1)] with y hy
  simp only [valMap, comp_apply, g]
  rw [hy]

/-- **Functions which are smooth on every level, in another chart.**  Let `F'` satisfy `LevelSmoothOn` in the chart `X'` near `p₀'`, for a compact part `K'` of the core on which the maps are visible near `p₀'`.
Then `F'((ã', v'), ũ')` at `f(p)` is a function `F((ã(p), v), ũ)` which satisfies `LevelSmoothOn` in the chart `X`. -/
theorem exists_pull {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {K' : Set (NodedSurface.sigma X'.Y).S} (hK' : Core X' K') (hv : Visible X' K' p₀') {𝒰' : Set (ParOf X' × CoreMap X')}
    {F' : ParOf X' → CoreMap X' → W} (hF : LevelSmoothOn K' 𝒰' F') (hm : (X'.𝓕.famPar p₀', uOf p₀') ∈ 𝒰') :
    ∃ (K : Set (NodedSurface.sigma A.Y).S) (𝒰 : Set (A.Par × A.CoreMap)) (F : A.Par → A.CoreMap → W), A.Core K ∧ LevelSmoothOn K 𝒰 F ∧
      ∀ᶠ p in 𝓝 A.center, p ∈ A.O → (A.𝓕.famPar p, A.uOf p) ∈ 𝒰 ∧ (X'.𝓕.famPar (C.f p), uOf (C.f p)) ∈ 𝒰' ∧ F' (X'.𝓕.famPar (C.f p)) (uOf (C.f p)) = F (A.𝓕.famPar p) (A.uOf p) := by
  have hdom : ∀ x ∈ K' ∪ Change.anchorSet X', x ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1) := fun x hx => hx.elim (fun hx => (hv.self_of_nhds hp' x hx).1) (Change.anchorSet_dom hp' x)
  obtain ⟨θ, V, K₀, hV, hbV, hK₀, hfl, hθ⟩ := C.exists_coreLift (hK'.union (Change.core_anchorSet X')) hdom
  obtain ⟨V₁, v1, v2, v3⟩ := _root_.mem_nhds_iff.1 ((hV.eventually_mem hbV).and C.eventually_contDiffAt_newPar)
  obtain ⟨K₁, 𝒰₁, Ξ, hK₁, hΞ, hx⟩ := C.exists_moved
  set K := K₁ ∪ K₀ with hKd
  have hKc : A.Core K := hK₁.union hK₀
  have hΞ' : LevelSmoothOn K 𝒰₁ Ξ := hΞ.superset subset_union_left
  -- the averages
  have hυ : ∀ j, ∀ υ ∈ X'.A.Υ j, υ ∈ K' ∪ Change.anchorSet X' := fun j υ h => Or.inr (mem_iUnion.2 ⟨j, h⟩)
  have hA : LevelSmoothOn (B := C.Par) K {q | q.1 ∈ V₁} fun b u => C.avg θ b u := by
    refine LevelSmoothOn.pi (isDom_par v2) fun j => LevelSmoothOn.mul ((levelSmoothOn_const _).mono (isDom_par v2) fun _ _ => mem_univ _) (LevelSmoothOn.sum _ (isDom_par v2) fun υ h => ?_)
    refine (levelSmoothOn_eval v2 (x := fun b => θ b υ) (fun b hb => ?_) fun b hb => Or.inr (hθ b (v1 hb).1 υ (hυ j υ h)).2.2.1).clm_comp (ContinuousLinearMap.fst ℝ ℝ (RN A.N))
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, C.Par).prod 𝓘(ℝ, E2)) (g := fun z : C.Par × (NodedSurface.sigma X'.Y).S => θ z.1 z.2) (f := fun b => (b, υ)) b (hθ b (v1 hb).1 υ (hυ j υ h)).1 (contMDiffAt_id.prodMk contMDiffAt_const)
  have hAΞ := hA.subst hΞ'
  have hζ := (hΞ'.mono hAΞ.dom fun _ h => h.1).prodMk hAΞ
  -- the composition
  let B₂ : Type := A.Par × ((X'.K.pts → E2) × (Fin (X'.B.top + 1) → ℝ))
  let π : B₂ → C.Par := fun b => (b.1, b.2.1)
  have hπ : ContDiff ℝ ∞ π := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hO₂ : IsOpen (π ⁻¹' V₁) := v2.preimage hπ.continuous
  have hG := hF.comp_map (K' := K) hO₂ (c := fun b => C.newPar (π b)) (fun b hb => ((v1 hb).2.comp b hπ.contDiffAt).contDiffWithinAt) (θ := fun b x => θ (π b) x)
    (fun b hb x hx => ContMDiffAt.comp (I' := 𝓘(ℝ, C.Par).prod 𝓘(ℝ, E2)) (g := fun z : C.Par × (NodedSurface.sigma X'.Y).S => θ z.1 z.2) (f := fun z : B₂ × (NodedSurface.sigma X'.Y).S => (π z.1, z.2)) (b, x)
      (hθ (π b) (v1 hb).1 x (Or.inl hx)).1 ((ContMDiffAt.comp (I' := 𝓘(ℝ, B₂)) (b, x) hπ.contMDiff.contMDiffAt contMDiffAt_fst).prodMk contMDiffAt_snd))
    (fun b hb x hx => Or.inr (hθ (π b) (v1 hb).1 x (Or.inl hx)).2.2.1) (q := C.valMap) (fun b _ x _ w => C.contMDiffAt_valMap (b, (x, w)))
  have hfin := hG.subst hζ
  refine ⟨K, _, _, hKc, hfin, ?_⟩
  have hV' : ∀ b ∈ V₁, ∀ x ∈ K' ∪ Change.anchorSet X', LiftAt C.D X'.K b x (θ b x) ∧ θ b x ∈ K₀ ∧ A.B.floor (θ b x) = A.B.floor (θ C.b₀ x) := fun b hb x hx => (hθ b (v1 hb).1 x hx).2
  filter_upwards [hx, C.tendsto_parAt.eventually (v2.mem_nhds v3), C.eventually_uOf hK' hv v2 v3 hK₀ hfl hV', C.eventually_famPar,
    eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually (Change.eventually_mem_dom_level X' hK' hp' hF.dom hm))] with p a1 a2 a3 a4 a5 hp
  have e1 : C.parAt p = (A.𝓕.famPar p, Ξ (A.𝓕.famPar p) (A.uOf p)) := Prod.ext rfl a1.2
  have a5 := a5 hp
  rw [e1] at a2 a3
  have a4 := a4 hp
  rw [e1] at a4
  rw [a4] at a5
  have e2 : EqOn (uOf (C.f p)) (C.newU θ (A.𝓕.famPar p, Ξ (A.𝓕.famPar p) (A.uOf p)) (A.uOf p)) K' := a3 hp
  have m1 := hF.dom.congr a5 e2
  refine ⟨⟨⟨a1.1, a2⟩, a2, m1⟩, by rw [a4]; exact a5, ?_⟩
  rw [a4]
  exact hF.eq_of_eqOn a5 e2

end FamChange

end SFT.Perturbation
