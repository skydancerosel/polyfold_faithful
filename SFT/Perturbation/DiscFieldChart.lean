import SFT.Perturbation.DiscFieldLift
import SFT.Building.TransitionMember
import SFT.Building.Fullness
import SFT.Building.StraightenDomain

/-!
# Functions which are smooth on every level, in two charts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12 and Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.19.

Let `X`, `X'` be charts of the space of buildings, `p₀' ∈ O'`, and let `Φ₀ : Ψ(p₀) → Ψ'(p₀')` be an isomorphism, `p₀` the centre of `X`.  The transition is a map `f` from `O` near `p₀` to `O'`.  A function
`F'((ã', v'), ũ')` which satisfies `LevelSmoothOn` and depends on the values of `ũ'` on a compact part of the core of `X'` is, in the chart `X`, again a function of this kind of `((ã, v), ũ)`:
the map `ũ'` is `ũ ∘ θ`, up to the change of the ambient space and the shifts of the floors, where `θ` depends smoothly on `(ã, v)` and on the positions `ξ` of the additional points, and `ξ` is a function
of this kind by `exists_levelSmooth_moved`.

* `Core`, `Visible`: compact parts of the core on which the glued map is `ũ`; `visible_center`.
* `Change`: the data of the transition; `Change.nonempty`.
* **`Change.exists_pull`**: the statement above; `Change.exists_theta`: the parameters `(ã, v, ξ)` of the isomorphisms are of this kind.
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

/-! ## 1. The core of a chart -/

/-- The marked points of the pieces of a chart are a finite set. -/
@[instance_reducible] def marksFintype (X : ChartData δ) (c : X.I) : Fintype (markedPieces X.B X.P c).marks := Fintype.ofFinite _

attribute [local instance] marksFintype

/-- The parameters `(ã, v)` of a chart. -/
abbrev ParOf (X : ChartData δ) : Type := ∀ c, (X.𝓕.S.G c).Param

/-- The maps on the surface of the centre. -/
abbrev CoreMap (X : ChartData δ) : Type := (NodedSurface.sigma X.Y).S → ℝ × RN X.N

/-- The map `ũ` of the parameter `p = ((r, a, ũ), v)`. -/
def uOf {X : ChartData δ} (p : X.Sp 0) : CoreMap X := mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2

/-- A compact set of points which are neither punctures nor nodal points. -/
def Core (X : ChartData δ) (K : Set (NodedSurface.sigma X.Y).S) : Prop := IsCompact K ∧ ∀ x ∈ K, x ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts

/-- **The glued maps are `ũ` on `K`**, up to the shifts of the floors, for all `p ∈ O` near `p₀`; the points of `K` remain in the glued surfaces. -/
def Visible (X : ChartData δ) (K : Set (NodedSurface.sigma X.Y).S) (p₀ : X.Sp 0) : Prop :=
  ∀ᶠ p in 𝓝 p₀, p ∈ X.O → ∀ x ∈ K, x ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) ∧ repVal X.𝓕.𝔅 X.L X.β p.1 x = tShift (gluedShift p.1.1 (flo X.hB x)) (uOf p x)

variable {X X' : ChartData δ}

theorem Core.union {K K' : Set (NodedSurface.sigma X.Y).S} (h : Core X K) (h' : Core X K') : Core X (K ∪ K') := ⟨h.1.union h'.1, fun x hx => hx.elim (h.2 x) (h'.2 x)⟩

theorem core_empty (X : ChartData δ) : Core X ∅ := ⟨isCompact_empty, fun _ h => h.elim⟩

theorem visible_empty (p₀ : X.Sp 0) : Visible X ∅ p₀ := Eventually.of_forall fun _ _ _ h => h.elim

theorem Visible.union {K K' : Set (NodedSurface.sigma X.Y).S} {p₀ : X.Sp 0} (h : Visible X K p₀) (h' : Visible X K' p₀) : Visible X (K ∪ K') p₀ := by
  filter_upwards [h, h'] with p a b hp x hx using hx.elim (a hp x) (b hp x)

/-- A property of the points of the surface near a point, on its piece. -/
theorem nhds_piece {Z : Type*} [TopologicalSpace Z] {I : Type} [Finite I] {Y : I → NodalSurface 0} {z₀ : Z} {c : I} {q₀ : (Y c).S} {p : Z × (NodedSurface.sigma Y).S → Prop}
    (h : ∀ᶠ z : Z × (Y c).S in 𝓝 (z₀, q₀), p (z.1, ⟨c, z.2⟩)) : ∀ᶠ z in 𝓝 (z₀, (⟨c, q₀⟩ : (NodedSurface.sigma Y).S)), p z := by
  have h1 := (IsOpenEmbedding.id.prodMap (isOpenEmbedding_pieceMk (Y := Y) c)).map_nhds_eq ((z₀, q₀) : Z × (Y c).S)
  change ∀ᶠ z in 𝓝 (Prod.map id (pieceMk (Y := Y) c) (z₀, q₀)), p z
  rw [← h1, eventually_map]; exact h

theorem gluePar_center_zero (X : ChartData δ) : gluePar X.center.1 = 0 := gluePar_center X.v₀

/-- **Near the centre the glued maps are `ũ` on every compact part of the core.** -/
theorem visible_center {K : Set (NodedSurface.sigma X.Y).S} (hK : Core X K) : Visible X K X.center := by
  refine (hK.1.eventually_forall_of_forall_eventually (P := fun (p : X.Sp 0) x => x ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) ∧
    repVal X.𝓕.𝔅 X.L X.β p.1 x = tShift (gluedShift p.1.1 (flo X.hB x)) (uOf p x)) fun x₀ hx₀ => ?_).mono fun p h _ => h
  obtain ⟨c, q₀⟩ := x₀
  have hn := hK.2 _ hx₀
  refine nhds_piece (p := fun z : X.Sp 0 × (NodedSurface.sigma X.Y).S => z.2 ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.1.1) ∧
    repVal X.𝓕.𝔅 X.L X.β z.1.1 z.2 = tShift (gluedShift z.1.1.1 (flo X.hB z.2)) (uOf z.1 z.2)) ?_
  have cx : ContinuousAt (fun z : X.Sp 0 × (X.Y c).S => z.1.1) (X.center, q₀) := (continuous_fst.comp continuous_fst).continuousAt
  have h1 := eventually_repVal_eq (𝔅 := X.𝓕.𝔅) (L := X.L) (hB := X.hB) X.hβ (Z := X.Sp 0 × (X.Y c).S) (x := fun z => z.1.1) (z₀ := (X.center, q₀)) (v₀ := X.v₀) cx rfl (c := c) (q := fun z => z.2)
    continuousAt_snd hn (f := flo X.hB ⟨c, q₀⟩) rfl
  have cq : Tendsto (fun z : X.Sp 0 × (X.Y c).S => (⟨c, z.2⟩ : (NodedSurface.sigma X.Y).S)) (𝓝 (X.center, q₀)) (𝓝 ⟨c, q₀⟩) :=
    ((isOpenEmbedding_pieceMk (Y := X.Y) c).continuous.comp continuous_snd).tendsto (X.center, q₀)
  let _ := X.hB.fintypeFree
  have h2 := cq.eventually (flo_near (hB := X.hB) ⟨c, q₀⟩)
  -- the domain
  have hg : GlueReg X.center.1 := .of_mem (mem_glueDom X.center_mem)
  have hC : Tendsto (fun z : X.Sp 0 × (X.Y c).S => (gluePar z.1.1 c, z.2)) (𝓝 (X.center, q₀)) (𝓝 (gluePar X.center.1 c, q₀)) := by
    refine Tendsto.prodMk_nhds (tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun e => ?_)) (continuous_snd.tendsto _)
    obtain ⟨y, rfl⟩ := exists_nodeOf e
    change Tendsto (fun z : X.Sp 0 × (X.Y c).S => (gluePar z.1.1 c).at' y) _ (𝓝 ((gluePar X.center.1 c).at' y))
    have h3 : ContinuousAt (fun z : X.Sp 0 × (X.Y c).S => glPar z.1.1 s((⟨c, y.1⟩ : (NodedSurface.sigma X.Y).S), ⟨c, (partner y).1⟩)) (X.center, q₀) :=
      ContinuousAt.comp (g := fun x : (GSp δ X.hB X.N) 0 => glPar x s((⟨c, y.1⟩ : (NodedSurface.sigma X.Y).S), ⟨c, (partner y).1⟩)) (contDiffAt_glPar X.hB 0 (x := X.center.1) hg.mem _).continuousAt cx
    refine (contDiff_gluingConst.continuous.continuousAt.comp h3).congr ?_ |>.tendsto
    filter_upwards [cx.eventually hg.eventually] with z a using (a.at_eq c y).symm
  have hq₀ : q₀ ∈ (X.𝓕.𝔅.𝒟 c).dom (gluePar X.center.1 c) := by rw [gluePar_center_zero]; exact fun x hx => absurd rfl hx
  have h4 := hC.eventually (eventually_mem_dom hq₀ fun h => hn (Or.inr (mem_nodalPts_sigma.2 h)))
  filter_upwards [h1, h2, h4] with z a b d
  refine ⟨d, ?_⟩
  rw [b]
  refine Eq.trans ?_ (congrArg (tShift (gluedShift z.1.1.1 (flo X.hB ⟨c, q₀⟩))) a)
  exact Prod.ext (by simp only [tShift]; ring) rfl

/-! ## 2. The transition -/

/-- **The data of the transition** from the centre of `X` to the point `p₀'` of `X'`, over the isomorphism `Φ₀`. -/
structure Change (X X' : ChartData δ) {p₀' : X'.Sp 0} (hp' : p₀' ∈ X'.O) (Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')) where
  Θ : RN X.N → RN X'.N
  smooth_Θ : ContDiff ℝ ∞ Θ
  Θ_emb : ∀ q, Θ (X.L.emb q) = X'.L.emb q
  S : StartIso X.𝓕 X'.𝓕 X.L X'.L X.β X'.β Θ X.center p₀'
  D : MoveData S
  start : ∀ c y c' y', Φ₀.φ.φ (X.pr X.center ⟨c, y⟩) = X'.pr p₀' ⟨c', y'⟩ ↔ S.ψ.φ (X.𝓕.T.pr (X.𝓕.parO X.center) c y) = X'.𝓕.T.pr (X'.𝓕.parO p₀') c' y'
  M : MovedPoints D X'.K X'.pts_subset
  T : M.Heights X'.lam
  O : Set (X.Sp 0)
  /-- the map between the parameters -/
  f : X.Sp 0 → X'.Sp 0
  tr : IsTransitionMap T O f

/-- **The data exist.** -/
theorem Change.nonempty [CompactSpace Q] {p₀' : X'.Sp 0} (hp' : p₀' ∈ X'.O) (Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')) : Nonempty (Change X X' hp' Φ₀) := by
  have hp := X.center_mem
  obtain ⟨Θ, S, D, h1, h2, h3, M, ⟨T⟩⟩ := exists_movedPoints_heights hp hp' Φ₀
  obtain ⟨O, f, h4⟩ := X'.hasTransitionMap X.𝓕 X.L X.hβ (mem_glueDom hp) (goodAt hp).param (isBuilding hp) (mem_range hp) hp' Φ₀ h1 h2 h3 T
  exact ⟨⟨Θ, h1, h2, S, D, h3, M, T, O, f, h4⟩⟩

namespace Change

variable {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')} (C : Change X X' hp' Φ₀)

/-- The parameters `((ã, v), ξ)`. -/
abbrev Par : Type := ConPar C.D X'.K

/-- The base point. -/
def b₀ : C.Par := bas C.D X'.K X'.pts_subset

/-- The parameters of `p`. -/
def parAt (p : X.Sp 0) : C.Par := (X.𝓕.famPar p, C.M.x p)

theorem f_center : C.f X.center = p₀' := C.tr.start

theorem parAt_center : C.parAt X.center = C.b₀ := Prod.ext rfl C.M.start

theorem hO (X : ChartData δ) : ∀ c, X.𝓕.famPar X.center c ∈ (X.𝓕.T.F c).O := (goodAt X.center_mem).param

theorem tendsto_parAt : Tendsto C.parAt (𝓝 X.center) (𝓝 C.b₀) := by
  have h1 : Tendsto X.𝓕.famPar (𝓝 X.center) (𝓝 (X.𝓕.famPar X.center)) := tendsto_pi_nhds.2 fun c => (X.𝓕.continuousAt_famPar (p := X.center) (mem_glueDom X.center_mem).1 c)
  have h2 : Tendsto C.M.x (𝓝 X.center) (𝓝 (C.D.xi0 X'.K X'.pts_subset)) := by
    have a1 : ContinuousAt C.M.x X.center := ((C.M.contDiffOn 0).continuousOn X.center C.M.mem_U).continuousAt (C.M.isOpen_U.mem_nhds C.M.mem_U)
    rw [ContinuousAt, C.M.start] at a1; exact a1
  exact h1.prodMk_nhds h2

/-- The map `f` is continuous at the centre, on `O`. -/
theorem tendsto_f : Tendsto C.f (𝓝[X.O] X.center) (𝓝 p₀') := by
  have h5 := continuousOn_of_isScSmooth C.tr.smooth X.center ⟨C.tr.mem, r_nonneg X.center_mem⟩
  have h6 : ContinuousWithinAt C.f {p | ∀ m, 0 ≤ p.1.1 m} X.center := (continuousWithinAt_inter' (mem_nhdsWithin_of_mem_nhds (C.tr.isOpen.mem_nhds C.tr.mem))).1 (by rwa [inter_comm] at h5)
  have h7 : ContinuousWithinAt C.f X.O X.center := h6.mono fun p hp => r_nonneg hp
  rw [ContinuousWithinAt, C.f_center] at h7; exact h7

/-- **The isomorphisms over `f`.** -/
theorem eventually_iso : ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, p ∈ C.O ∧ p ∈ C.M.U ∧ ∃ (hq : C.f p ∈ X'.O) (Ψ : Building.Iso (X.glued p hp) (X'.glued (C.f p) hq)), ∀ c y q,
    Ψ.φ.φ (X.pr p ⟨c, y⟩) = X'.pr (C.f p) ⟨C.D.e c, q⟩ ↔ (C.D.g c).inv (C.D.tau X'.K (p, C.M.x p) c) (C.M.tgtPr p c q) = (X.𝓕.S.G c).𝒟.proj (X.𝓕.T.plumb (X.𝓕.parO p) c) y := by
  obtain ⟨O₁, n1, n2, n3, n4⟩ := C.tr.exists_iso X.hβ C.Θ_emb (mem_glueDom X.center_mem)
  filter_upwards [n1.mem_nhds n2, C.M.isOpen_U.mem_nhds C.M.mem_U] with p h1 h2 hp
  exact ⟨n3 h1, h2, n4 p h1 (r_nonneg hp) (isBuilding hp) (mem_range hp)⟩

/-- At the centre there is no gluing. -/
theorem plumb_center (X : ChartData δ) (c : X.I) (x : nodalPts (X.Y c)) : (X.𝓕.T.plumb (X.𝓕.parO X.center) c).at' x = 0 := by
  have h1 := gluePar_eq (𝓕 := X.𝓕) (.of_mem (mem_glueDom X.center_mem)) (hO X)
  rw [gluePar_center_zero] at h1
  rw [← h1]; rfl

/-- The points of `S'` in the glued surface of `p₀'`, in the two forms. -/
theorem mem_dom' {p : X'.Sp 0} (hp : p ∈ X'.O) {x : (NodedSurface.sigma X'.Y).S} (hx : x ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p.1)) : x.2 ∈ (X'.𝓕.S.G x.1).𝒟.dom (X'.𝓕.T.plumb (X'.𝓕.parO p) x.1) :=
  (mem_dom_iff_member (.of_mem (mem_glueDom hp)) (goodAt hp).param).1 hx

/-- **The lifts at the base point**: floors and punctures correspond. -/
theorem lift_center {x : (NodedSurface.sigma X'.Y).S} {s : (NodedSurface.sigma X.Y).S} (hx : x ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1)) (h : LiftAt C.D X'.K C.b₀ x s) :
    (x ∈ X'.B.punct ↔ s ∈ X.B.punct) ∧ floorIndex p₀'.1.1 (X'.B.floor x) = X.B.floor s := by
  obtain ⟨c, q, y, rfl, rfl, h1, h2⟩ := h
  have hq := mem_dom' hp' hx
  obtain ⟨⟨c₁, ζ⟩, hζ⟩ := C.S.ψ.φ.surjective (X'.𝓕.T.pr (X'.𝓕.parO p₀') (C.D.e c) q)
  obtain ⟨y₁, hy₁, rfl⟩ := GluingRel.exists_rep (G := (X.𝓕.S.G c₁).𝒟.plumb _) ζ
  obtain rfl : c₁ = c := C.D.e.injective (congrArg Sigma.fst ((C.D.eq c₁ _).symm.trans hζ))
  have h3 := C.D.start_apply (K' := X'.K) X'.pts_subset (hO X) c₁ (y := y₁) (q := q) hq hζ
  have h4 : (C.D.g c₁).inv (tauB C.D X'.K C.b₀ c₁) ((X'.𝓕.S.G (C.D.e c₁)).𝒟.proj ((X'.𝓕.T.F (C.D.e c₁)).c .exponential ((C.D.g c₁).μ (tauB C.D X'.K C.b₀ c₁))) q) = (X.𝓕.S.G c₁).𝒟.proj _ y₁ := by
    have h5 := (PtGerm.inv_apply (C.D.g c₁) (C.M.germ X.center C.M.mem_U _ (C.M.mem_V _ C.M.mem_U) c₁)).1
    rw [C.M.start] at h5
    exact (congrArg _ h3).symm.trans (h5 _)
  have hz : ∀ x, (GluingProfile.exponential.par (tauB C.D X'.K C.b₀ c₁).1).at' x = 0 := fun x => plumb_center X c₁ x
  obtain rfl : y = y₁ := (proj_inj_zero hz).1 (h2.trans h4)
  refine ⟨C.S.punct c₁ y hy₁ _ q hq hζ, (C.S.floor c₁ y hy₁ _ q hq hζ).trans ?_⟩
  exact floorIndex_const_zero (X.hB.floor_le _)

/-! ## 3. The change of the domain -/

/-- **The maps `θ_b` on a compact part of the core of `X'`**, with values in a compact part of the core of `X`. -/
theorem exists_coreLift {C' : Set (NodedSurface.sigma X'.Y).S} (hC' : Core X' C') (hd : ∀ x ∈ C', x ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1)) :
    ∃ (θ : C.Par → (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma X.Y).S) (V : Set C.Par) (K₀ : Set (NodedSurface.sigma X.Y).S), IsOpen V ∧ C.b₀ ∈ V ∧ Core X K₀ ∧
      (∀ x ∈ C', floorIndex p₀'.1.1 (X'.B.floor x) = X.B.floor (θ C.b₀ x)) ∧
      ∀ b ∈ V, ∀ x ∈ C', ContMDiffAt (𝓘(ℝ, C.Par).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : C.Par × (NodedSurface.sigma X'.Y).S => θ z.1 z.2) (b, x) ∧ LiftAt C.D X'.K b x (θ b x) ∧ θ b x ∈ K₀ ∧
        X.B.floor (θ b x) = X.B.floor (θ C.b₀ x) := by
  obtain ⟨θ, h1, h2⟩ := exists_liftMap (D := C.D) (K' := X'.K) X'.pts_subset (hO X) (plumb_center X) hC'.1 fun x hx => ⟨mem_dom' hp' (hd x hx), fun h => hC'.2 x hx (Or.inr (mem_nodalPts_sigma.2 h))⟩
  change ∀ x ∈ C', θ C.b₀ x ∉ _ at h1
  change ∀ᶠ b in 𝓝 C.b₀, _ at h2
  have h0 := h2.self_of_nhds
  have hoff : ∀ x ∈ C', θ C.b₀ x ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := fun x hx h => h.elim (fun h => hC'.2 x hx (Or.inl ((C.lift_center (hd x hx) (h0 x hx).2).1.2 h))) (h1 x hx)
  have hc : ∀ x ∈ C', Tendsto (fun z : C.Par × (NodedSurface.sigma X'.Y).S => θ z.1 z.2) (𝓝 (C.b₀, x)) (𝓝 (θ C.b₀ x)) := fun x hx => (h0 x hx).1.continuousAt
  have hc' : ∀ x ∈ C', Tendsto (θ C.b₀) (𝓝 x) (𝓝 (θ C.b₀ x)) := fun x hx => (hc x hx).comp ((Continuous.prodMk_right C.b₀).tendsto x)
  have hK : IsCompact (θ C.b₀ '' C') := hC'.1.image_of_continuousOn fun x hx => (show ContinuousAt _ x from hc' x hx).continuousWithinAt
  have hG : IsOpen (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts)ᶜ := (X.hB.finite_punct.isClosed.union (NodedSurface.sigma X.Y).finite_nodalPts.isClosed).isOpen_compl
  obtain ⟨K₀, k1, k2, k3⟩ := exists_compact_between hK hG (by rintro _ ⟨x, hx, rfl⟩; exact hoff x hx)
  have key : ∀ᶠ b in 𝓝 C.b₀, ∀ x ∈ C', θ b x ∈ K₀ ∧ X.B.floor (θ b x) = X.B.floor (θ C.b₀ x) := by
    refine hC'.1.eventually_forall_of_forall_eventually (P := fun b x => θ b x ∈ K₀ ∧ X.B.floor (θ b x) = X.B.floor (θ C.b₀ x)) fun x₀ hx₀ => ?_
    have f1 := (IsLocallyConstant.iff_eventually_eq _).1 X.hB.floor_const (θ C.b₀ x₀)
    filter_upwards [(hc x₀ hx₀).eventually (mem_interior_iff_mem_nhds.1 (k2 ⟨x₀, hx₀, rfl⟩)), (hc x₀ hx₀).eventually f1,
      (continuous_snd.tendsto (C.b₀, x₀)).eventually ((hc' x₀ hx₀).eventually f1)] with z a1 a2 a3 using ⟨a1, a2.trans a3.symm⟩
  obtain ⟨V, v1, v2, v3⟩ := _root_.mem_nhds_iff.1 (h2.and key)
  exact ⟨θ, V, K₀, v2, v3, ⟨k1, k3⟩, fun x hx => (C.lift_center (hd x hx) (h0 x hx).2).2, fun b hb x hx => ⟨((v1 hb).1 x hx).1, ((v1 hb).1 x hx).2, (v1 hb).2 x hx⟩⟩

/-- The averages over the points `θ_b(υ)`, `υ` an anchor of `X'` on the floor `j`. -/
def avg (θ : C.Par → (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma X.Y).S) (b : C.Par) (u : CoreMap X) (j : Fin (X'.B.top + 1)) : ℝ :=
  ((X'.A.Υ j).card : ℝ)⁻¹ * ∑ υ ∈ X'.A.Υ j, (u (θ b υ)).1

/-- **The map of the second chart**, on the core: `ũ ∘ θ_b` in the ambient space of `X'`, shifted such that the averages over the anchors are those of `X'`. -/
def newU (θ : C.Par → (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma X.Y).S) (b : C.Par) (u : CoreMap X) : CoreMap X' := fun x =>
  ((u (θ b x)).1 - C.avg θ b u (flo X'.hB x) + X'.lam (flo X'.hB x), C.Θ (u (θ b x)).2)

/-- The set of the anchors of a chart. -/
def anchorSet (X : ChartData δ) : Set (NodedSurface.sigma X.Y).S := ⋃ i, ↑(X.A.Υ i)

theorem core_anchorSet (X : ChartData δ) : Core X (anchorSet X) :=
  ⟨isCompact_iUnion fun i => (X.A.Υ i).finite_toSet.isCompact, fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    refine fun h => h.elim (X.A.off i x hi) fun h => X.anchor_off i x hi ?_
    exact mem_union.2 ⟨⟨x.2, mem_nodalPts_sigma.1 h⟩, self_mem_cdisk ⟨x.2, mem_nodalPts_sigma.1 h⟩ zero_le_one⟩⟩

theorem anchorSet_dom {p : X'.Sp 0} (hp : p ∈ X'.O) : ∀ x ∈ anchorSet X', x ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p.1) := fun x hx => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact (mem_dom_iff_member (.of_mem (mem_glueDom hp)) (goodAt hp).param).2 (mem_dom_of_not_mem fun y hy => X'.anchor_off i x hi (mem_union.2 ⟨y, disk_subset_cdisk _ _ hy⟩))

section Values

variable {C' : Set (NodedSurface.sigma X'.Y).S} {θ : C.Par → (NodedSurface.sigma X'.Y).S → (NodedSurface.sigma X.Y).S} {V : Set C.Par} {K₀ : Set (NodedSurface.sigma X.Y).S}

/-- The glued map of `X` at the point `φ_p⁻¹(x)`. -/
theorem oldVal_eq' {p : X.Sp 0} (hpU : p ∈ C.M.U) (hvis : ∀ x ∈ K₀, x ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) ∧ repVal X.𝓕.𝔅 X.L X.β p.1 x = tShift (gluedShift p.1.1 (flo X.hB x)) (uOf p x))
    {c : X.I} {q : (X'.Y (C.D.e c)).S} {s : (NodedSurface.sigma X.Y).S} (hs : s ∈ K₀) (hl : LiftAt C.D X'.K (C.parAt p) ⟨C.D.e c, q⟩ s) :
    C.M.oldVal p c q = tShift (gluedShift p.1.1 (flo X.hB s)) (uOf p s) := by
  obtain ⟨y, rfl, h1, h2⟩ := LiftAt.iff.1 hl
  exact (C.M.oldVal_eq X.hβ hpU h1 h2.symm).trans (hvis _ hs).2

/-- **The map `ũ'(f(p))` on a compact part of the core.** -/
theorem eventually_uOf {K' : Set (NodedSurface.sigma X'.Y).S} (hK' : Core X' K') (hv : Visible X' K' p₀') (hV : IsOpen V) (hb : C.b₀ ∈ V) (hK₀ : Core X K₀)
    (hfl : ∀ x ∈ K' ∪ anchorSet X', floorIndex p₀'.1.1 (X'.B.floor x) = X.B.floor (θ C.b₀ x))
    (hθ : ∀ b ∈ V, ∀ x ∈ K' ∪ anchorSet X', LiftAt C.D X'.K b x (θ b x) ∧ θ b x ∈ K₀ ∧ X.B.floor (θ b x) = X.B.floor (θ C.b₀ x)) :
    ∀ᶠ p in 𝓝 X.center, p ∈ X.O → ∀ x ∈ K', uOf (C.f p) x = C.newU θ (C.parAt p) (uOf p) x := by
  filter_upwards [visible_center hK₀, C.tendsto_parAt.eventually (hV.mem_nhds hb), C.eventually_iso, eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually hv)] with p a1 a2 a3 a4 hp x hx
  obtain ⟨b1, b2, hq, -⟩ := a3 hp
  have a1 := a1 hp
  obtain ⟨d1, d2⟩ := a4 hp hq x hx
  have hr := r_nonneg hp
  have hθ := hθ _ a2
  -- the average
  have hmean : C.D.mean X'.A (p, C.M.x p) (flo X'.hB x) = C.avg θ (C.parAt p) (uOf p) (flo X'.hB x) + gluedShift p.1.1 (flo X.hB (θ (C.parAt p) x)) := by
    have hc : ((X'.A.Υ (flo X'.hB x)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (X'.A.nonempty _))
    have h1 : ∀ υ ∈ X'.A.Υ (flo X'.hB x), (C.M.oldVal p (preC C.D.e υ) (preQ C.D.e υ)).1 = (uOf p (θ (C.parAt p) υ)).1 + gluedShift p.1.1 (flo X.hB (θ (C.parAt p) x)) := fun υ hυ => by
      have hυ' : υ ∈ K' ∪ anchorSet X' := Or.inr (mem_iUnion.2 ⟨_, hυ⟩)
      obtain ⟨e1, e2, e3⟩ := hθ υ hυ'
      have e4 : LiftAt C.D X'.K (C.parAt p) ⟨C.D.e (preC C.D.e υ), preQ C.D.e υ⟩ (θ (C.parAt p) υ) := by rw [pre_eq]; exact e1
      have e5 : flo X.hB (θ (C.parAt p) υ) = flo X.hB (θ (C.parAt p) x) := Fin.ext (by
        change X.B.floor _ = X.B.floor _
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

theorem newPar_apply (b : C.Par) (c : X.I) : C.newPar b (C.D.e c) = ((C.D.g c).μ (ptTau (X.𝓕.T.F c) (C.D.y c) (wB C.D X'.K b c))).1 := congrArg Subtype.val (C.D.germ.total_apply _ c)

theorem eventually_contDiffAt_newPar : ∀ᶠ b in 𝓝 C.b₀, ContDiffAt ℝ ∞ C.newPar b := by
  have h1 : ∀ᶠ b in 𝓝 C.b₀, ∀ c, ContDiffAt ℝ ∞ (fun w => ((C.D.g c).μ (ptTau (X.𝓕.T.F c) (C.D.y c) w)).1) (wB C.D X'.K b c) :=
    eventually_all.2 fun c => (tendsto_wB X'.K X'.pts_subset (hO X) c).eventually (C.D.g c).contDiffAt_μ
  filter_upwards [h1] with b hb
  refine contDiffAt_pi.2 fun c' => ?_
  obtain ⟨c, rfl⟩ := C.D.e.surjective c'
  have h2 := ContDiffAt.comp (g := fun w => ((C.D.g c).μ (ptTau (X.𝓕.T.F c) (C.D.y c) w)).1) (f := fun b => wB C.D X'.K b c) b (hb c) (contDiff_wB c).contDiffAt
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun b => C.newPar_apply b c)

theorem eventually_famPar : ∀ᶠ p in 𝓝 X.center, p ∈ X.O → X'.𝓕.famPar (C.f p) = C.newPar (C.parAt p) := by
  filter_upwards [C.eventually_iso] with p a1 hp
  obtain ⟨b1, -, hq, -⟩ := a1 hp
  funext c'
  have h1 : (X'.𝓕.parO (C.f p) c').1 = (C.M.par p c').1 := congrArg Subtype.val (congrFun (C.tr.par_eq p b1 (r_nonneg hp)) c')
  exact (optO_val _ ((goodAt hq).param c')).symm.trans h1

variable (X) in
/-- The parameters and the maps of a chart form families of class `C^1`. -/
theorem isFam_uOf {K : Set (NodedSurface.sigma X.Y).S} (hK : Core X K) {p₀ : X.Sp 0} (hp : p₀ ∈ X.O) : IsFam K 1 (fun p : X.Sp 0 => X.𝓕.famPar p) (fun p => uOf p) p₀ :=
  isFam_chart X.𝓕 X.L 0 hK.2 (p := p₀) (mem_glueDom hp).1

variable (X) in
theorem eventually_mem_dom_level {K : Set (NodedSurface.sigma X.Y).S} (hK : Core X K) {p₀ : X.Sp 0} (hp : p₀ ∈ X.O) {𝒰 : Set (ParOf X × CoreMap X)} (h : IsDom K 𝒰) (hm : (X.𝓕.famPar p₀, uOf p₀) ∈ 𝒰) :
    ∀ᶠ p in 𝓝 p₀, (X.𝓕.famPar p, uOf p) ∈ 𝒰 := h.isOpen (isFam_uOf X hK hp) hm

/-- **The positions of the additional points.** -/
theorem exists_moved : ∃ (K : Set (NodedSurface.sigma X.Y).S) (𝒰 : Set (ParOf X × CoreMap X)) (Ξ : ParOf X → CoreMap X → (X'.K.pts → E2)), Core X K ∧ LevelSmoothOn K 𝒰 Ξ ∧
    ∀ᶠ p in 𝓝 X.center, (X.𝓕.famPar p, uOf p) ∈ 𝒰 ∧ C.M.x p = Ξ (X.𝓕.famPar p) (uOf p) := by
  obtain ⟨K, 𝒰, Ξ, h1, h2, h3, h4⟩ := exists_levelSmooth_moved C.M (v₀ := X.v₀) rfl X.hβ X'.hβ C.smooth_Θ (.of_mem (mem_glueDom hp')) (goodAt hp') X'.anchor_off (sat hp')
  exact ⟨K, 𝒰, Ξ, ⟨h1, h2⟩, h3, h4⟩

/-- **The parameters `(ã, v, ξ)` of the isomorphisms** are smooth on every level. -/
theorem exists_theta (c : X.I) : ∃ (K : Set (NodedSurface.sigma X.Y).S) (𝒰 : Set (ParOf X × CoreMap X)) (F : ParOf X → CoreMap X → C.D.WSp c), Core X K ∧ LevelSmoothOn K 𝒰 F ∧
    ∀ᶠ p in 𝓝 X.center, (X.𝓕.famPar p, uOf p) ∈ 𝒰 ∧ C.M.theta p c = F (X.𝓕.famPar p) (uOf p) := by
  obtain ⟨K, 𝒰, Ξ, h1, h2, h3⟩ := C.exists_moved
  have h4 : LevelSmoothOn K 𝒰 fun (b : ParOf X) (u : CoreMap X) => ((b, Ξ b u) : C.Par) := ((levelSmoothOn_param isOpen_univ contDiffOn_id).mono h2.dom fun _ _ => mem_univ _).prodMk h2
  refine ⟨K, 𝒰, _, h1, h4.smooth_comp (g := fun b => wB C.D X'.K b c) fun _ _ _ => (contDiff_wB c).contDiffAt, h3.mono fun p hp => ⟨hp.1, ?_⟩⟩
  change C.D.w X'.K (p, C.M.x p) c = _
  rw [hp.2]; rfl

/-- The map which gives `ũ'` from the values of `ũ`. -/
def valMap (z : (ParOf X × ((X'.K.pts → E2) × (Fin (X'.B.top + 1) → ℝ))) × ((NodedSurface.sigma X'.Y).S × (ℝ × RN X.N))) : ℝ × RN X'.N :=
  (z.2.2.1 - z.1.2.2 (flo X'.hB z.2.1) + X'.lam (flo X'.hB z.2.1), C.Θ z.2.2.2)

theorem contMDiffAt_valMap (z : (ParOf X × ((X'.K.pts → E2) × (Fin (X'.B.top + 1) → ℝ))) × ((NodedSurface.sigma X'.Y).S × (ℝ × RN X.N))) :
    ContMDiffAt (𝓘(ℝ, ParOf X × ((X'.K.pts → E2) × (Fin (X'.B.top + 1) → ℝ))).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ × RN X.N))) 𝓘(ℝ, ℝ × RN X'.N) ∞ C.valMap z := by
  let _ := X'.hB.fintypeFree
  set j := flo X'.hB z.2.1 with hj
  let g : (ParOf X × ((X'.K.pts → E2) × (Fin (X'.B.top + 1) → ℝ))) × (ℝ × RN X.N) → ℝ × RN X'.N := fun y => (y.2.1 - y.1.2.2 j + X'.lam j, C.Θ y.2.2)
  have hg : ContDiff ℝ ∞ g := by
    refine ContDiff.prodMk ?_ (C.smooth_Θ.comp (contDiff_snd.comp contDiff_snd))
    exact ((contDiff_fst.comp contDiff_snd).sub ((contDiff_apply ℝ ℝ j).comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))).add contDiff_const
  have h1 : ContMDiffAt (𝓘(ℝ, ParOf X × ((X'.K.pts → E2) × (Fin (X'.B.top + 1) → ℝ))).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, ℝ × RN X.N))) 𝓘(ℝ, (ParOf X × ((X'.K.pts → E2) × (Fin (X'.B.top + 1) → ℝ))) × (ℝ × RN X.N)) ∞
      (fun z : (ParOf X × ((X'.K.pts → E2) × (Fin (X'.B.top + 1) → ℝ))) × ((NodedSurface.sigma X'.Y).S × (ℝ × RN X.N)) => (z.1, z.2.2)) z :=
    contMDiffAt_fst.prodMk_space (contMDiffAt_snd.comp z contMDiffAt_snd)
  refine (ContMDiffAt.comp (I' := 𝓘(ℝ, (ParOf X × ((X'.K.pts → E2) × (Fin (X'.B.top + 1) → ℝ))) × (ℝ × RN X.N))) z hg.contMDiff.contMDiffAt h1).congr_of_eventuallyEq ?_
  have h2 : Tendsto (fun z : (ParOf X × ((X'.K.pts → E2) × (Fin (X'.B.top + 1) → ℝ))) × ((NodedSurface.sigma X'.Y).S × (ℝ × RN X.N)) => z.2.1) (𝓝 z) (𝓝 z.2.1) := (continuous_fst.comp continuous_snd).tendsto z
  filter_upwards [h2.eventually (flo_near (hB := X'.hB) z.2.1)] with y hy
  simp only [valMap, comp_apply, g]
  rw [hy]

/-- **Functions which are smooth on every level, in another chart.**  Let `F'` satisfy `LevelSmoothOn` in the chart `X'` near `p₀'`, for a compact part `K'` of the core on which the maps are visible near `p₀'`.
Then `F'((ã', v'), ũ')` at `f(p)` is a function `F((ã(p), v), ũ)` which satisfies `LevelSmoothOn` in the chart `X`. -/
theorem exists_pull {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {K' : Set (NodedSurface.sigma X'.Y).S} (hK' : Core X' K') (hv : Visible X' K' p₀') {𝒰' : Set (ParOf X' × CoreMap X')}
    {F' : ParOf X' → CoreMap X' → W} (hF : LevelSmoothOn K' 𝒰' F') (hm : (X'.𝓕.famPar p₀', uOf p₀') ∈ 𝒰') :
    ∃ (K : Set (NodedSurface.sigma X.Y).S) (𝒰 : Set (ParOf X × CoreMap X)) (F : ParOf X → CoreMap X → W), Core X K ∧ LevelSmoothOn K 𝒰 F ∧
      ∀ᶠ p in 𝓝 X.center, p ∈ X.O → (X.𝓕.famPar p, uOf p) ∈ 𝒰 ∧ (X'.𝓕.famPar (C.f p), uOf (C.f p)) ∈ 𝒰' ∧ F' (X'.𝓕.famPar (C.f p)) (uOf (C.f p)) = F (X.𝓕.famPar p) (uOf p) := by
  have hdom : ∀ x ∈ K' ∪ anchorSet X', x ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1) := fun x hx => hx.elim (fun hx => (hv.self_of_nhds hp' x hx).1) (anchorSet_dom hp' x)
  obtain ⟨θ, V, K₀, hV, hbV, hK₀, hfl, hθ⟩ := C.exists_coreLift (hK'.union (core_anchorSet X')) hdom
  obtain ⟨V₁, v1, v2, v3⟩ := _root_.mem_nhds_iff.1 ((hV.eventually_mem hbV).and C.eventually_contDiffAt_newPar)
  obtain ⟨K₁, 𝒰₁, Ξ, hK₁, hΞ, hx⟩ := C.exists_moved
  set K := K₁ ∪ K₀ with hKd
  have hKc : Core X K := hK₁.union hK₀
  have hΞ' : LevelSmoothOn K 𝒰₁ Ξ := hΞ.superset subset_union_left
  -- the averages
  have hυ : ∀ j, ∀ υ ∈ X'.A.Υ j, υ ∈ K' ∪ anchorSet X' := fun j υ h => Or.inr (mem_iUnion.2 ⟨j, h⟩)
  have hA : LevelSmoothOn (B := C.Par) K {q | q.1 ∈ V₁} fun b u => C.avg θ b u := by
    refine LevelSmoothOn.pi (isDom_par v2) fun j => LevelSmoothOn.mul ((levelSmoothOn_const _).mono (isDom_par v2) fun _ _ => mem_univ _) (LevelSmoothOn.sum _ (isDom_par v2) fun υ h => ?_)
    refine (levelSmoothOn_eval v2 (x := fun b => θ b υ) (fun b hb => ?_) fun b hb => Or.inr (hθ b (v1 hb).1 υ (hυ j υ h)).2.2.1).clm_comp (ContinuousLinearMap.fst ℝ ℝ (RN X.N))
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, C.Par).prod 𝓘(ℝ, E2)) (g := fun z : C.Par × (NodedSurface.sigma X'.Y).S => θ z.1 z.2) (f := fun b => (b, υ)) b (hθ b (v1 hb).1 υ (hυ j υ h)).1 (contMDiffAt_id.prodMk contMDiffAt_const)
  have hAΞ := hA.subst hΞ'
  have hζ := (hΞ'.mono hAΞ.dom fun _ h => h.1).prodMk hAΞ
  -- the composition
  let B₂ : Type := ParOf X × ((X'.K.pts → E2) × (Fin (X'.B.top + 1) → ℝ))
  let π : B₂ → C.Par := fun b => (b.1, b.2.1)
  have hπ : ContDiff ℝ ∞ π := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hO₂ : IsOpen (π ⁻¹' V₁) := v2.preimage hπ.continuous
  have hG := hF.comp_map (K' := K) hO₂ (c := fun b => C.newPar (π b)) (fun b hb => ((v1 hb).2.comp b hπ.contDiffAt).contDiffWithinAt) (θ := fun b x => θ (π b) x)
    (fun b hb x hx => ContMDiffAt.comp (I' := 𝓘(ℝ, C.Par).prod 𝓘(ℝ, E2)) (g := fun z : C.Par × (NodedSurface.sigma X'.Y).S => θ z.1 z.2) (f := fun z : B₂ × (NodedSurface.sigma X'.Y).S => (π z.1, z.2)) (b, x)
      (hθ (π b) (v1 hb).1 x (Or.inl hx)).1 ((ContMDiffAt.comp (I' := 𝓘(ℝ, B₂)) (b, x) hπ.contMDiff.contMDiffAt contMDiffAt_fst).prodMk contMDiffAt_snd))
    (fun b hb x hx => Or.inr (hθ (π b) (v1 hb).1 x (Or.inl hx)).2.2.1) (q := C.valMap) (fun b _ x _ w => C.contMDiffAt_valMap (b, (x, w)))
  have hfin := hG.subst hζ
  refine ⟨K, _, _, hKc, hfin, ?_⟩
  have hV' : ∀ b ∈ V₁, ∀ x ∈ K' ∪ anchorSet X', LiftAt C.D X'.K b x (θ b x) ∧ θ b x ∈ K₀ ∧ X.B.floor (θ b x) = X.B.floor (θ C.b₀ x) := fun b hb x hx => (hθ b (v1 hb).1 x hx).2
  filter_upwards [hx, C.tendsto_parAt.eventually (v2.mem_nhds v3), C.eventually_uOf hK' hv v2 v3 hK₀ hfl hV', C.eventually_famPar,
    eventually_nhdsWithin_iff.1 (C.tendsto_f.eventually (eventually_mem_dom_level X' hK' hp' hF.dom hm))] with p a1 a2 a3 a4 a5 hp
  have e1 : C.parAt p = (X.𝓕.famPar p, Ξ (X.𝓕.famPar p) (uOf p)) := Prod.ext rfl a1.2
  have a5 := a5 hp
  rw [e1] at a2 a3
  have a4 := a4 hp
  rw [e1] at a4
  rw [a4] at a5
  have e2 : EqOn (uOf (C.f p)) (C.newU θ (X.𝓕.famPar p, Ξ (X.𝓕.famPar p) (uOf p)) (uOf p)) K' := a3 hp
  have m1 := hF.dom.congr a5 e2
  refine ⟨⟨⟨a1.1, a2⟩, a2, m1⟩, by rw [a4]; exact a5, ?_⟩
  rw [a4]
  exact hF.eq_of_eqOn a5 e2

end Change

end SFT.Perturbation
