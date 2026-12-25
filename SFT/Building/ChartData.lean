import SFT.Building.LocalModel
import SFT.Building.GluedMember

/-!
# The choices for a chart at a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.4 and 9; blueprint for the stable buildings, 9.2 and 9.4.

* **`ChartData δ`**: all choices for a chart: a building `B` on a finite family of nodal surfaces, base parametrizations `L`, a retraction `R` onto `Q`, anchors `A`, additional points `P` with
  constraints `K`, a uniformizing family `𝓕` of the domain, the centre `v₀`, a cut-off function `β`, the germs `g` which move the additional points, and an open set `U` of parameters.
* `ChartData.lam = ℓ(v₀)`: the levels of the centre at the anchors. **`ChartData.O`**: the parameters of the chart, the slice `ℓ = lam` of the local model for `U`. `mem_O_iff`.
* **`ChartData.glued p hp`**: the glued building `Ψ(p)`, for `p ∈ O`;
  `exists_isoCenter`: `Ψ(p₀)` is the building at the centre. `eq_of_glued`: `Ψ` is injective, up to shifts of the floors.
* `ChartData.act_mem`: `O` is invariant under the group `G` of automorphisms of the building. `level_act`: `ℓ(g ∗ ũ) = ℓ(ũ)`.
* **`ChartData.IsFull`**: every isomorphism `Ψ(p) → Ψ(p')` is `[y] ↦ [f(y)]` for an `f ∈ G` with `p' = f ∗ p` (9.2 (3)). It is not part of the data.
* **`Building.exists_chartData`**: for every building `α` over a closed manifold and every cut-off function there are such data with `Ψ(p₀) ≅ α`, and the open set `U` may be taken arbitrarily small
  (`ChartData.exists_withU`). `ChartData.isTame`: `O` is a tame M-polyfold. `exists_chartData_ellipsoid`: an example of height two.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-! ## 1. The structure -/

/-- **The choices for a chart at a building** (9.2). The parameters are `p = ((r, a, ũ), v)`. -/
structure ChartData [T2Space Q] (δ : WeightSequence J) : Type 1 where
  I : Type
  [fintypeI : Fintype I]
  Y : I → NodalSurface 0
  /-- the building at the centre -/
  B : BuildingData H (NodedSurface.sigma Y)
  hB : B.IsBuilding 3 (δ.δ 0).δ
  N : ℕ
  L : BaseLoops B N
  R : TargetProj L
  /-- the anchors `Υ` -/
  A : Anchors B
  /-- the additional points `Ξ` -/
  P : Set (NodedSurface.sigma Y).S
  𝓕 : BuildingFamily B P (⋃ i, A.Υ i)
  K : Constraints (E := E) 𝓕.𝔅 A L.emb R.toFun
  v₀ : (ZSp δ hB N) 0
  h₀ : IsCenter 𝓕.𝔅 L v₀
  pts_eq : (K.pts : Set (NodedSurface.sigma Y).S) = P
  hP : ∀ f : Building.Iso (bld hB) (bld hB), f.φ.φ '' P = P
  hL : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z'
  anchor_spec : ∀ i, ∀ x ∈ A.Υ i, ¬ B.IsTrivialCyl x ∧ x ∉ B.special
  stable : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)
  con : ∀ z ∈ K.pts, z ∉ B.special ∧ (∀ i, z ∉ A.Υ i) ∧ ConstraintAt A hB (K.type z) z ∧
    ((K.type z).lev = none → B.u z ∉ B.circles ∧ B.u z ∉ B.u '' B.special)
  hK : ∀ f : Building.Iso (bld hB) (bld hB), K.IsInv f.φ
  center_dom : v₀ ∈ K.dom L hB
  center_kap : K.kap L hB v₀ = v₀
  β : ℝ → ℝ
  hβ : IsCutoff β
  /-- the germs which move the additional points -/
  g : ∀ c, MovingGerm (𝓕.T.F c)
  U : Set ((𝓕.PSp N hB) 0)
  isOpen_U : IsOpen U
  center_mem_U : 𝓕.pZero N hB v₀ ∈ U
  invariant_U : 𝓕.IsInvariant h₀ hP U
  near : 𝓕.IsNear hβ R K v₀ U
  /-- (1), (2), (T) of 9.2 -/
  good : ∀ p ∈ U, 𝓕.GoodAt K β g p
  /-- the data glued with the structure `j(v)` are a building over the points of the local model -/
  building : ∀ p ∈ U, (∀ m, 0 ≤ p.1.1 m) → tgt hβ 𝓕.𝔅 R hB p.1 = p.1 → (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ

attribute [instance] ChartData.fintypeI

namespace ChartData

variable [T2Space Q] {δ : WeightSequence J} (X : ChartData δ)

/-- The group `G` of the automorphisms of the building at the centre. -/
abbrev Aut : Type := Building.Iso (bld X.hB) (bld X.hB)

/-- The space of the parameters `p = ((r, a, ũ), v)`. -/
abbrev Sp : ScBanach := X.𝓕.PSp X.N X.hB

theorem anchorsOff : AnchorsOffAll X.𝓕.𝔅 X.A := fun i y hy _ hx => X.𝓕.notMem_disc hx (Or.inl (mem_iUnion.2 ⟨i, hy⟩)) (X.anchor_spec i y hy).2

/-- The levels `ℓ(ũ)` at the anchors. -/
def level (p : X.Sp 0) : Fin (X.B.top + 1) → ℝ := anchorLevel X.𝓕.𝔅 X.L X.hB X.A p.1.2.2

/-- **The levels `ℓ(v₀)` of the centre.** -/
def lam : Fin (X.B.top + 1) → ℝ := anchorLevel X.𝓕.𝔅 X.L X.hB X.A X.v₀

/-- The centre `p₀ = ((0, 0, v₀), 0)`. -/
def center : X.Sp 0 := X.𝓕.pZero X.N X.hB X.v₀

/-- The retraction onto the parameters of the chart. -/
def retr : ScRetraction X.Sp {p | ∀ m, 0 ≤ p.1.1 m} := X.𝓕.sliceModel (hβ := X.hβ) (R := X.R) (K := X.K) X.anchorsOff X.isOpen_U X.lam

/-- **The parameters of the chart**: the points `p` of `U` with `P(p) = p`, `κ(p) = p` and `ℓ(p) = ℓ(v₀)`. -/
def O : Set (X.Sp 0) := X.retr.retract

variable {X}

theorem mem_O_iff {p : X.Sp 0} : p ∈ X.O ↔ (p ∈ X.U ∧ p.1 ∈ tgtDom X.hβ X.𝓕.𝔅 X.R X.hB ∧ p.1.2.2 ∈ X.K.dom X.L X.hB ∧ tgt X.hβ X.𝓕.𝔅 X.R X.hB p.1 = p.1 ∧
    X.K.kap X.L X.hB p.1.2.2 = p.1.2.2) ∧ X.level p = X.lam :=
  (X.𝓕.mem_sliceModel_iff _ _ _).trans (and_congr_left fun _ => X.𝓕.mem_model_iff _ _)

theorem mem_model {p : X.Sp 0} (hp : p ∈ X.O) : p ∈ (X.𝓕.model (hβ := X.hβ) (R := X.R) (K := X.K) X.anchorsOff X.isOpen_U).retract := ((X.𝓕.mem_sliceModel_iff _ _ _).1 hp).1

theorem O_subset {p : X.Sp 0} (hp : p ∈ X.O) : p ∈ X.U := (mem_O_iff.1 hp).1.1

theorem tgtDom_of_mem {p : X.Sp 0} (hp : p ∈ X.O) : p.1 ∈ tgtDom X.hβ X.𝓕.𝔅 X.R X.hB := (mem_O_iff.1 hp).1.2.1

theorem r_nonneg {p : X.Sp 0} (hp : p ∈ X.O) (m : Fin X.B.top) : 0 ≤ p.1.1 m := sub_of_relOpen (isRelOpen_tgtDom X.hβ X.𝓕.𝔅 X.R X.hB) (tgtDom_of_mem hp) m

theorem goodAt {p : X.Sp 0} (hp : p ∈ X.O) : X.𝓕.GoodAt X.K X.β X.g p := X.good p (O_subset hp)

theorem mem_glueDom {p : X.Sp 0} (hp : p ∈ X.O) : p.1 ∈ glueDom X.hB := mem_glueDom_of_tauDom (tgtDom_of_mem hp).1.1

/-- **The levels are the same on `O`**: `ℓ(p) = ℓ(v₀)`. -/
theorem level_eq {p : X.Sp 0} (hp : p ∈ X.O) : X.level p = X.lam := (mem_O_iff.1 hp).2

variable (X) in
/-- **The centre lies in `O`.** -/
theorem center_mem : X.center ∈ X.O :=
  (X.𝓕.mem_sliceModel_iff _ _ _).2 ⟨X.𝓕.pZero_mem_model _ _ X.h₀ X.center_dom X.center_kap X.center_mem_U, rfl⟩

/-! ## 2. The glued buildings -/

theorem isBuilding {p : X.Sp 0} (hp : p ∈ X.O) : (glueBuilding X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ :=
  X.building p (O_subset hp) (r_nonneg hp) (mem_O_iff.1 hp).1.2.2.2.1

/-- **The glued building `Ψ(p)`** with the structure `j(v)`. -/
def glued (p : X.Sp 0) (hp : p ∈ X.O) : Building H 3 (δ.δ 0).δ := ⟨_, _, isBuilding hp⟩

/-- The point of the glued surface which belongs to `y`. -/
def pr (p : X.Sp 0) (y : (NodedSurface.sigma X.Y).S) : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S := MultiDisks.proj X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y

theorem exists_pr (p : X.Sp 0) (ζ : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S) : ∃ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), pr p y = ζ := MultiDisks.exists_rep _ ζ

/-! ## 3. The action of the group -/

/-- `f ∗ p`. -/
def act (f : X.Aut) (p : X.Sp 0) : X.Sp 0 := X.𝓕.smulP X.h₀ f (X.hP f) p

/-- **The levels are invariant**: `ℓ(f ∗ p) = ℓ(p)`. -/
theorem level_act (f : X.Aut) (p : X.Sp 0) : X.level (act f p) = X.level p :=
  anchorLevel_pull X.𝓕.𝔅 X.L X.hB X.A (X.hK f.symm).Υ (X.𝓕.smulP_isPullOf X.h₀ f (X.hP f) p)

/-- **`O` is invariant under the group.** -/
theorem act_mem (f : X.Aut) {p : X.Sp 0} (hp : p ∈ X.O) : act f p ∈ X.O :=
  X.𝓕.isInvariant_sliceModel X.anchorsOff X.isOpen_U X.lam X.h₀ X.hP X.hK X.hL X.invariant_U X.near f p hp

variable (X) in
/-- **The parameter space `O` is a tame M-polyfold**, and its degeneracy index is the number of the `m` with `r_m = 0`. -/
theorem isTame : (X.retr.toLocalModel.toMPolyfold ⟨_, X.center_mem⟩).IsTame ∧
    ∀ p, (X.retr.toLocalModel.toMPolyfold ⟨_, X.center_mem⟩).degIndex p = (Finset.univ.filter fun m => p.1.1.1 m = 0).card :=
  X.𝓕.sliceModel_isTame X.anchorsOff X.isOpen_U X.lam ⟨_, X.center_mem⟩

theorem act_refl (p : X.Sp 0) : act (Building.Iso.refl _) p = p := X.𝓕.smulP_refl X.h₀ _ p

theorem act_trans (f f' : X.Aut) (p : X.Sp 0) : act (f.trans f') p = act f' (act f p) := X.𝓕.smulP_trans X.h₀ f f' _ _ _ p

theorem act_center (f : X.Aut) : act f X.center = X.center := X.𝓕.smulP_center X.h₀ f _

theorem isScSmooth_act (f : X.Aut) : IsScSmooth (E := X.Sp) (F := X.Sp) univ (act f) := X.𝓕.isScSmooth_smulP X.h₀ f _

variable (X) in
/-- **Fullness** (9.2 (3), 11.1): every isomorphism `Φ : Ψ(p) → Ψ(p')`, `p, p' ∈ O`, is given by an automorphism `f` of the building at the centre: `p' = f ∗ p` and `Φ([y]) = [f(y)]`. -/
def IsFull : Prop := ∀ (p p' : X.Sp 0) (hp : p ∈ X.O) (hp' : p' ∈ X.O) (Φ : Building.Iso (glued p hp) (glued p' hp')),
  ∃ f : X.Aut, p' = act f p ∧ ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), Φ.φ.φ (pr p y) = pr p' (f.φ.φ y)

/-! ## 4. The injectivity -/

/-- **Two points of `O` with the same glued building up to shifts of the floors are equal, and the shifts are `0`.** The glued surfaces are the same: `v' = v`, and the gluing parameters agree. -/
theorem eq_of_glued {p p' : X.Sp 0} (hp : p ∈ X.O) (hp' : p' ∈ X.O) {k : ∀ c, AlmostComplexStructure E2 (X.Y c).S} (hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (k c)) (hv : p'.2 = p.2)
    (ha : ∀ e, glPar p'.1 e = glPar p.1 e) (hϑ : ∀ z : IfacePair X.B, p.1.1 (ifaceIdx X.hB z) = 0 → angleOf δ X.𝓕.𝔅 X.hB p'.1.2.2 z.1.1 z.1.2 = angleOf δ X.𝓕.𝔅 X.hB p.1.2.2 z.1.1 z.1.2)
    {c : ℕ → ℝ} (hf : ∀ i ≤ X.B.top, floorIndex p'.1.1 i = floorIndex p.1.1 i)
    (h : ∀ q ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), q ∉ X.B.punct → glueAt X.β X.𝓕.𝔅 X.L hk p'.1 q = tShift (c (floorIndex p.1.1 (X.B.floor q))) (glueAt X.β X.𝓕.𝔅 X.L hk p.1 q)) :
    p' = p ∧ ∀ i ≤ X.B.top, c (floorIndex p.1.1 i) = 0 :=
  X.𝓕.sliceModel_injective X.anchorsOff X.isOpen_U X.lam X.near hp hp' hk hv ha hϑ hf h

variable (X) in
/-- **`O` contains points with all `r_m > 0`**, arbitrarily close to the centre. -/
theorem exists_pos_mem {W : Set (X.Sp 0)} (hW : W ∈ 𝓝 X.center) : ∃ p ∈ X.O, p ∈ W ∧ ∀ m, 0 < p.1.1 m :=
  X.𝓕.exists_pos_mem_sliceModel X.anchorsOff X.isOpen_U X.center_mem hW

/-! ## 5. Smaller parameter sets -/

variable (X) in
/-- The data with a smaller open set `U`. -/
def withU (U : Set (X.Sp 0)) (h1 : IsOpen U) (h2 : X.center ∈ U) (h3 : X.𝓕.IsInvariant X.h₀ X.hP U) (h4 : U ⊆ X.U) : ChartData δ :=
  { X with
    U := U
    isOpen_U := h1
    center_mem_U := h2
    invariant_U := h3
    near := fun p hp => X.near p (h4 hp)
    good := fun p hp => X.good p (h4 hp)
    building := fun p hp => X.building p (h4 hp) }

theorem withU_O {U : Set (X.Sp 0)} (h1 : IsOpen U) (h2 : X.center ∈ U) (h3 : X.𝓕.IsInvariant X.h₀ X.hP U) (h4 : U ⊆ X.U) : (X.withU U h1 h2 h3 h4).O = X.O ∩ U := by
  ext p
  refine (mem_O_iff (X := X.withU U h1 h2 h3 h4)).trans ?_
  refine Iff.trans ?_ (and_congr_left fun _ => mem_O_iff (X := X)).symm
  exact ⟨fun h => ⟨⟨⟨h4 h.1.1, h.1.2⟩, h.2⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩⟩

/-- **Every neighbourhood of the centre contains the parameters of smaller data**; the new parameter set is open in the old one. -/
theorem exists_withU {W : Set (X.Sp 0)} (hW : W ∈ 𝓝 X.center) :
    ∃ (U : Set (X.Sp 0)) (h1 : IsOpen U) (h2 : X.center ∈ U) (h3 : X.𝓕.IsInvariant X.h₀ X.hP U) (h4 : U ⊆ X.U), U ⊆ W ∧ (X.withU U h1 h2 h3 h4).O = X.O ∩ U := by
  obtain ⟨U, h1, h2, h3, h4⟩ := X.𝓕.exists_invariant_nhds X.h₀ X.hP (inter_mem hW (X.isOpen_U.mem_nhds X.center_mem_U))
  exact ⟨U, h2, h3, h4, fun p hp => (h1 hp).2, fun p hp => (h1 hp).1, withU_O _ _ _ _⟩

end ChartData

/-! ## 6. Existence -/

private theorem floorIndex_zero'' {m i : ℕ} (hi : i ≤ m) : floorIndex (0 : Fin m → ℝ) i = i := floorIndex_const_zero hi

/-- **For `a = 0`, `r = 0` the glued building is isomorphic to `B`**, by `p ↦ [p]`, if the maps are those of `B` off the punctures. -/
theorem exists_centerIso [T2Space Q] {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {κ : ℕ} {δ' : OrbitsStar H → ℝ} (hB : B.IsBuilding κ δ')
    (𝒟 : MultiDisks Y) {a : MultiPar Y} {r : Fin B.top → ℝ} (h0 : a = 0) (hr : r = 0) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hkj : k = fun c => (Y c).j) (hk : ∀ c, (𝒟 c).AgreesOn (k c))
    {a' : (𝒟.glued a hk).S → ℝ} {u' : (𝒟.glued a hk).S → Q}
    (ha' : ∀ p ∉ B.punct, a' (𝒟.proj a hk p) = B.a p) (hu' : ∀ p ∉ B.punct, u' (𝒟.proj a hk p) = B.u p) (hG : (B.glue 𝒟 a r hk a' u').IsBuilding κ δ') :
    ∃ Φ : Building.Iso (⟨_, _, hB⟩ : Building H κ δ') ⟨_, _, hG⟩, ∀ p, Φ.φ.φ p = 𝒟.proj a hk p := by
  subst hkj h0 hr
  have hc : 𝒟.core 0 = univ := eq_univ_of_forall fun p x hx => absurd rfl hx
  have hd : 𝒟.dom 0 = univ := eq_univ_of_forall fun p => MultiDisks.core_subset_dom (hc ▸ mem_univ p)
  have hBs := hB.isShape
  have ha : B.Admissible (0 : MultiPar Y) (0 : Fin B.top → ℝ) := ⟨fun _ => le_rfl, fun z z' h m _ => by
    obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 h.1
    rw [MultiPar.at_mk]
    exact ⟨fun _ => rfl, fun _ => rfl⟩⟩
  let e : (NodedSurface.sigma Y).Iso (𝒟.glued 0 hk) := 𝒟.gluedZeroIso hk
  have he : ∀ p, e.φ p = 𝒟.proj 0 hk p := fun p => rfl
  have himg : ∀ A : Set (NodedSurface.sigma Y).S, e.φ ⁻¹' (𝒟.proj 0 hk '' A) = A := fun A => preimage_image_eq A e.injective
  refine ⟨Building.Iso.ofRel (β := ⟨_, _, hG⟩) e ⟨himg _, himg _, himg _, funext fun p => ?_, funext fun p => funext fun p' => ?_, fun p hp => hu' p hp, 0, fun p hp => (ha' p hp).trans (add_zero _).symm⟩, fun p => rfl⟩
  · exact (hBs.glue_floor (a' := a') (u' := u') hk ha (hd ▸ mem_univ p)).trans (floorIndex_zero'' (hB.floor_le p))
  · ext w
    constructor
    · rintro ⟨z, z', -, -, h2, h3, w', h4, h5⟩
      obtain rfl : z = p := e.injective h2
      obtain rfl : z' = p' := e.injective h3
      obtain rfl : w' = w := ((e.D_injective z).prodMap (e.D_injective z')) h5
      exact h4
    · intro hw
      have h2 : B.IsIface p p' := by
        by_contra h2
        rw [show B.angle p p' = ∅ from hBs.angle_empty p p' h2] at hw
        exact hw
      have h3 : (0 : MultiPar Y).at' p = 0 := by
        obtain ⟨c, x, rfl, -⟩ := mem_nodes_sigma.1 h2.1
        rw [MultiPar.at_mk]
        rfl
      exact ⟨p, p', h2, h3, rfl, rfl, w, hw, rfl⟩

namespace ChartData

variable [T2Space Q] {δ : WeightSequence J} (X : ChartData δ)

/-- **`Ψ(p₀)` is the building at the centre**, by `y ↦ [y]`. -/
theorem exists_isoCenter : ∃ Φ : Building.Iso (bld X.hB) (glued X.center X.center_mem), ∀ y, Φ.φ.φ y = pr X.center y := by
  have h1 : withAngles δ X.B X.𝓕.𝔅 X.hB X.v₀ = X.B := by
    have h2 : angleOf δ X.𝓕.𝔅 X.hB X.v₀ = X.B.angle := funext fun z => funext fun z' => X.h₀.2 z z'
    unfold withAngles
    rw [h2]
  have hj : (fun c => (X.𝓕.S.G c).𝔡.j (X.𝓕.parO X.center c).1.2) = fun c => (X.Y c).j := funext fun c => by
    have h3 : (X.𝓕.parO X.center c).1 = 0 := (optO_val _ ((goodAt X.center_mem).param c)).trans (X.𝓕.famPar_zero X.v₀ c)
    rw [h3]; exact (X.𝓕.S.G c).𝔡.j_zero
  have key : ∀ D : BuildingData H (NodedSurface.sigma X.Y), ∀ e : D = X.B, ∀ r : Fin D.top → ℝ, r = 0 →
      ∀ hG : (D.glue X.𝓕.𝔅.𝒟 (gluePar X.center.1) r (X.𝓕.agrees_parO X.center) (fun ζ => (glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO X.center) _ ζ).1) (glueQ X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO X.center) _)).IsBuilding 3 (δ.δ 0).δ,
      ∃ Φ : Building.Iso (bld X.hB) ⟨_, _, hG⟩, ∀ p, Φ.φ.φ p = pr X.center p := by
    rintro D rfl r hr hG
    refine exists_centerIso X.hB X.𝓕.𝔅.𝒟 (gluePar_center X.v₀) hr hj (X.𝓕.agrees_parO X.center) (fun p hp => ?_) (fun p hp => ?_) hG
    · exact (congrArg Prod.fst (glueMap_zero (X.𝓕.agrees_parO X.center) X.hβ X.v₀ hp)).trans (congrArg Prod.fst (X.h₀.1 p hp))
    · exact glueQ_eq _ ((congrArg Prod.snd (glueMap_zero (X.𝓕.agrees_parO X.center) X.hβ X.v₀ hp)).trans (congrArg Prod.snd (X.h₀.1 p hp)))
  have h5 : X.center.1.1 = 0 := rfl
  have h6 := isBuilding X.center_mem
  have h7 := key (withAngles δ X.B X.𝓕.𝔅 X.hB X.v₀) h1 X.center.1.1 h5 h6
  exact h7

end ChartData

/-- **Every building over a closed manifold has data for a chart** (9.2, 9.3, 8.4): for every cut-off function there are such data with `Ψ(p₀) ≅ α`. By `ChartData.exists_withU` the parameter set may be
made arbitrarily small. -/
theorem Building.exists_chartData [T2Space Q] [CompactSpace Q] (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ X : ChartData δ, X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top := by
  obtain ⟨I, hI, Y, e, hB, hall⟩ := α.exists_goodData δ
  obtain ⟨V, hV, hbd⟩ := exists_isBuilding_model hB
  obtain ⟨N, L, ℛ, O₁, A, P, 𝓕, K, v₀, h₀, hP, hL, hsm, h1, ⟨r1, r2, r3, r4, r5⟩, h3, h4, h5, hKi, hv, hv', hgood⟩ := hall V hV
  let R : TargetProj L := ⟨ℛ, O₁, r1, r2, r3, r4, r5⟩
  have hA : AnchorsOffAll 𝓕.𝔅 A := fun i y hy x hx => 𝓕.notMem_disc hx (Or.inl (mem_iUnion.2 ⟨i, hy⟩)) (h3 i y hy).2
  let g : ∀ c, MovingGerm (𝓕.T.F c) := 𝓕.T.movingGerm
  obtain ⟨D⟩ := hgood β hβ g univ (mem_univ _) fun _ _ _ => mem_univ _
  have hD : D.O ∈ 𝓝 (𝓕.pZero N hB v₀) := by
    obtain ⟨V', h6, h7⟩ := D.isOpen
    rw [univ_inter] at h7
    exact h7 ▸ h6.mem_nhds (h7 ▸ D.mem)
  obtain ⟨U, u1, u2, u3, u4, u5⟩ := 𝓕.exists_isNear hβ R (K := K) h₀ hP hv (inter_mem hD (hbd 𝓕 hsm L R hβ h₀))
  have key : ∀ (p : (𝓕.PSp N hB) 0) (o o' : 𝓕.T.Par), o = o' → (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_nodal o) p.1).IsBuilding 3 (δ.δ 0).δ → (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_nodal o') p.1).IsBuilding 3 (δ.δ 0).δ := by
    rintro p o _ rfl h; exact h
  refine ⟨{
      I := I, fintypeI := hI, Y := Y, B := _, hB := hB, N := N, L := L, R := R, A := A, P := P, 𝓕 := 𝓕, K := K, v₀ := v₀, h₀ := h₀, pts_eq := (by rw [h1]), hP := hP, hL := hL, anchor_spec := h3,
      stable := h4, con := fun z hz => ?_, hK := hKi, center_dom := hv, center_kap := hv', β := β, hβ := hβ, g := g, U := U, isOpen_U := u2, center_mem_U := u3, invariant_U := u4, near := u5,
      good := fun p hp => D.good p (u1 hp).1, building := fun p hp hr ht => ?_ }, rfl, ⟨α.transportIso le_rfl (δ.δ 0).pos _ e⟩, rfl⟩
  · exact h5 z (h1 ▸ hz)
  · obtain ⟨b1, b2⟩ := (u1 hp).2 hr
    exact key p _ _ (funext fun c => (optO_eq _ (b1 c)).symm) (b2 ht)

open Ellipsoid in
/-- **An example**: a building of height two over the ellipsoid `S³` with an irrational parameter and with one interface pair. Its parameter space `O` contains, besides the centre, a point with
`r_m > 0` for all `m`; the glued building there has height one. -/
theorem exists_chartData_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (X : ChartData δ), X.B.top = 1 ∧ Nonempty (IfacePair X.B) ∧ X.center ∈ X.O ∧
      ∃ (p : X.Sp 0) (hp : p ∈ X.O), (∀ m, 0 < p.1.1 m) ∧ (X.glued p hp).data.top = 0 := by
  obtain ⟨δ, α, z, z', -, -, htop, hi, -⟩ := exists_building_transversal hb hirr
  obtain ⟨X, -, ⟨e⟩, h1⟩ := α.exists_chartData δ Neck.isCutoff_stdCutoff
  obtain ⟨p, hp, -, hr⟩ := X.exists_pos_mem univ_mem
  obtain ⟨x, rfl⟩ := e.φ.surjective z
  obtain ⟨x', rfl⟩ := e.φ.surjective z'
  refine ⟨δ, X, h1.trans htop, ⟨⟨(x, x'), ((e.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt).isIface x x').2 hi⟩⟩, X.center_mem, p, hp, hr, ?_⟩
  change floorIndex p.1.1 X.B.top = 0
  refine (floorIndex_last (n := X.B.top) (r := p.1.1)).trans ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun m _ => (hr m).ne'

end SFT
