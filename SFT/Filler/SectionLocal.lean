import SFT.Filler.SectionRetract
import SFT.Filler.SectionExist

/-!
# The charts near a smooth building in the coordinates by sections

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.3, 8.4, 9.2 and 11.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorems 3.20 and 3.28.

`X` is the data of a chart (`ChartData`) at a building which is in all levels. The parameters of the chart are the points `p = ((r, a, ũ), v)` of `X.O`. Here they are written by sections `h` of
`ũ₀^* T(ℝ × Q)`: a point is `((r, a, (n, h)), v)` with

* `r ≥ 0`, and `π_a(h_z) = h_z` for the readings `h_z` of `h` at the interface pairs and the nodal pairs (`crE`); for `a = 0` this is no condition;
* `conOp (n, h) = 0`, a linear condition: the averages over the anchors, and the constraints at the additional points.

* `SecCoord.exists_neck`, `SecCoord.crE_node_iff`: the projections `π_a` are the ones of the necks `OrbitChart.neck` and `Node.neck`, on which the filled Cauchy–Riemann operators are defined.
* `conOp`: the linear conditions as an sc-operator to a finite dimensional space.
* `SecCoord`: the choices, i.e. the charts `κ_z`, the maps `e_y`, the coordinates `Θ` and the readings; `SecCoord.core`: the set above.
* **`SecCoord.exists_local`**: there are open neighbourhoods `𝒰`, `𝒱` of the centres and maps `F`, `G`, sc-smooth on `𝒰 ∩ {r ≥ 0}` and on `𝒱`, which preserve `r`, `a` and `v`, such that
  `F : 𝒰 ∩ core → 𝒱 ∩ X.O` and `G : 𝒱 ∩ X.O → 𝒰 ∩ core` are inverse to each other.
* **`exists_secCoord`**: the choices exist over every closed manifold, and `Building.exists_secCoord`: for every building in all levels there are data `X` of a chart at it with such choices.
* `Building.Iso.isLevel`: the property to be in the level `m` is invariant under isomorphisms.
* `exists_secCoord_height_two`: an example, a building of height two over an ellipsoid.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (fstSc sndSc expProfile glLength glTwist IsCutoff HalfP HalfN)
open SFT.Fredholm (Ambient tanMap OrbitChart k_ne_zero)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

/-- A bounded linear map from the level `0` to a finite dimensional space, on all levels. -/
def _root_.Polyfold.ScOperator.ofBase {G : ScBanach} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (A : G 0 →L[ℝ] V) : ScOperator G (ScBanach.const V) where
  lvl m := A.comp (G.toBase m)
  incl_comm _ _ := rfl

namespace SFT

/-! ## 0. Levels and isomorphisms -/

section Level

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- **The levels of a building are invariant under isomorphisms.** -/
theorem Building.Iso.isLevel {α α' : Building H 3 (δ.δ 0).δ} (f : Building.Iso α α') {m : ℕ} (h : α'.IsLevel δ m) : α.IsLevel δ m := by
  have h1 : (α'.data.pull f.φ).IsBuilding (2 + m + 1) (δ.δ m).δ := h.pull f.φ (by omega) (δ.δ m).pos
  have h0 : (α'.data.pull f.φ).IsBuilding 3 (δ.δ 0).δ := α'.isBuilding.pull f.φ le_rfl (δ.δ 0).pos
  have ho : α.data.orbit = (α'.data.pull f.φ).orbit := funext fun x => (f.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt).orbit x
  exact h1.congr (fun o => ((δ.δ m).pos o).le) f.rel.symm ho (h0.top_eq α.isBuilding f.rel.symm)

end Level

namespace Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-! ## 1. The linear conditions on all levels -/

section Con

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {A : Anchors B} {ℛ : RN N → RN N}

/-- **The linear conditions as an sc-operator**: on the level `m` it is `conMap` for the element of the level `0`. -/
def conOp (𝒜 : Ambient J (emC L)) (h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u) (K : Constraints 𝔅 A L.emb ℛ) :
    ScOperator (SecSp 𝒜 h) (ScBanach.const ((Fin (B.top + 1) → ℝ) × ((z : K.pts) → RN (K.type z).d × ℝ))) := ScOperator.ofBase (conMap 𝒜 h K)

theorem conOp_apply (𝒜 : Ambient J (emC L)) (h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u) (K : Constraints 𝔅 A L.emb ℛ) (m : ℕ) (ξ : (SecSp 𝒜 h) m) :
    conOp 𝒜 h K m ξ = conMap 𝒜 h K ((SecSp 𝒜 h).toBase m ξ) := rfl

theorem conOp_zero (𝒜 : Ambient J (emC L)) (h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u) (K : Constraints 𝔅 A L.emb ℛ) (ξ : (SecSp 𝒜 h) 0) :
    conOp 𝒜 h K 0 ξ = conMap 𝒜 h K ξ := rfl

end Con

/-! ## 2. The choices -/

variable [T2Space Q] {δ : WeightSequence J}

/-- The free punctures are finitely many. -/
@[reducible] def fintypeFreeX (X : ChartData δ) : Fintype (FreePunct X.B) := X.hB.fintypeFree

attribute [local instance] fintypeFreeX

/-- **The choices for the coordinates by sections** on the discs and the data of `X`. -/
structure SecCoord (X : ChartData δ) (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) where
  /-- the charts `κ_z` -/
  κ : (NodedSurface.sigma X.Y).S → OpenPartialHomeomorph Q (Fin (finrank ℝ E) → ℝ)
  P : Finset (NodedSurface.sigma X.Y).S
  /-- the maps `e_y` -/
  S : SectionChart E (endSystem δ X.hB) P (emC X.L) X.B.u κ
  D : ParField X.𝓕.𝔅 S X.v₀
  Λ : PairLink D
  /-- the coordinates `Θ`, `Θ⁻` -/
  M : SecMap D 𝒜 h
  /-- the readings at the pairs -/
  T : SecSplice Λ (toRN (finrank ℝ E)) 𝒜 h
  /-- at a puncture `κ_z` is a chart along the periodic orbit in which `J̃` is of the form of `OrbitChart.Extends` -/
  orbit : ∀ x ∈ X.B.punct, ∃ P : orbits H, X.B.orbit x = some P ∧ ∀ γ ∈ P.1.reps, ∃ (c : OrbitChart E (γ.1 : S¹ → Q) (Fin (finrank ℝ E)))
    (A : (Fin (finrank ℝ E) → ℝ) → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))), (κ x).source = c.U ∧ ⇑(κ x) = c.Φ ∧ ContDiff ℝ ∞ A ∧ c.Extends J A
  /-- the slice and the constraints are linear -/
  con : ∀ᶠ p in 𝓝 (SecSp.cen 𝒜 h X.v₀), (anchorLevel X.𝓕.𝔅 X.L X.hB X.A (M.fwd p) = anchorLevel X.𝓕.𝔅 X.L X.hB X.A X.v₀ ∧ X.K.Sat X.L X.hB (M.fwd p)) ↔ conMap 𝒜 h X.K p = 0

namespace SecCoord

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h)

variable (X 𝒜 h) in
/-- The space of the parameters `((r, a, (n, h)), v)`. -/
abbrev PSrc : ScBanach := (Src 𝒜 h).prod (ScBanach.const X.𝓕.DefPar)

variable (X 𝒜 h) in
/-- The partial quadrant `{r ≥ 0}`. -/
def quad : Set ((PSrc X 𝒜 h) 0) := {p | ∀ m, 0 ≤ p.1.1 m}

variable (X 𝒜 h) in
/-- The centre `((0, 0, (n₀, 0)), 0)`. -/
def cen : (PSrc X 𝒜 h) 0 := (srcCen X.v₀ 𝒜 h, 0)

/-- **The model**: `r ≥ 0`, `π_a h_z = h_z` at the pairs, and the linear conditions. -/
def core : Set ((PSrc X 𝒜 h) 0) := {p | (∀ m, 0 ≤ p.1.1 m) ∧ (∀ j, crE C.Λ (toRN (finrank ℝ E)) X.hβ p.1.1 p.1.2.1 j (C.T.rd j p.1.2.2)) ∧ conOp 𝒜 h X.K 0 p.1.2.2 = 0}

/-- **The map `F`.** -/
def fwd (p : (PSrc X 𝒜 h) 0) : X.Sp 0 := (C.T.toG X.hβ C.M p.1, p.2)

/-- **The map `G`.** -/
def inv (w : X.Sp 0) : (PSrc X 𝒜 h) 0 := (C.T.ofG X.hβ C.M w.1, w.2)

theorem fwd_cen : C.fwd (cen X 𝒜 h) = X.center := Prod.ext (C.T.toG_cen X.hβ C.M X.h₀) rfl

theorem inv_cen : C.inv X.center = cen X 𝒜 h := Prod.ext (C.T.ofG_cen X.hβ C.M X.h₀) rfl

/-- **For `a = 0`, `r = 0` the condition `π_a h_z = h_z` is empty.** -/
theorem crE_zero (ξ : (SecSp 𝒜 h) 0) (j : Pr X.B) : crE C.Λ (toRN (finrank ℝ E)) X.hβ (0 : Fin X.B.top → ℝ) (0 : FloorNode X.B → ℂ) j (C.T.rd j ξ) :=
  (liE_eq_self_iff X.hβ (fun _ => le_rfl) (C.T.rd_cen ξ j)).1 (liE_zero X.hβ (fun _ => le_rfl) (C.T.rd_cen ξ j) (C.T.glE_zero ξ j))

/-- **The centre lies in the model.** -/
theorem cen_mem_core : cen X 𝒜 h ∈ C.core := by
  refine ⟨fun _ => le_rfl, fun j => ?_, (conMap_eq_zero_iff X.K _).2 ⟨fun i => ?_, fun z _ => ?_⟩⟩
  · exact C.crE_zero _ j
  · rw [meanL_apply]
    change _ * ∑ x ∈ _, (SecSp.val (SecSp.cen 𝒜 h X.v₀) x).1 = 0
    rw [Finset.sum_eq_zero fun x _ => by rw [SecSp.val_cen]; rfl, mul_zero]
  · have h1 : SecSp.val (cen X 𝒜 h).1.2.2 z = 0 := SecSp.val_cen (𝒜 := 𝒜) (h := h) (v₀ := X.v₀) z
    rw [h1]
    exact ⟨map_zero _, fun _ _ => rfl⟩

/-! ## 3. The maps near the centres -/

lemma isRelOpen_quad {W : Set ((PSrc X 𝒜 h) 0)} (hW : IsOpen W) : IsRelOpenInQuadrant (PSrc X 𝒜 h) (quad X 𝒜 h) (W ∩ quad X 𝒜 h) := by
  have h1 : IsPartialQuadrant (PSrc X 𝒜 h) (quad X 𝒜 h) := by
    have h2 := (SecSplice.isPartialQuadrant_srcQ (𝒜 := 𝒜) (h := h)).prod_univ (ScBanach.const X.𝓕.DefPar)
    have h3 : (srcQ 𝒜 h) ×ˢ (univ : Set ((ScBanach.const X.𝓕.DefPar) 0)) = quad X 𝒜 h := Set.ext fun p => ⟨fun hp => hp.1, fun hp => ⟨hp, mem_univ _⟩⟩
    rwa [h3] at h2
  exact ⟨h1, W, hW, rfl⟩

/-- **Near the centre `F` maps the model into `X.O`, and `G F = id`.** -/
theorem eventually_fwd : ∀ᶠ p in 𝓝[quad X 𝒜 h] (cen X 𝒜 h), p.1 ∈ C.T.domF X.hβ C.M ∧ (p ∈ C.core → C.fwd p ∈ X.O ∧ C.inv (C.fwd p) = p) := by
  have ht : Tendsto (fun p : (PSrc X 𝒜 h) 0 => p.1) (𝓝[quad X 𝒜 h] (cen X 𝒜 h)) (𝓝[srcQ 𝒜 h] (srcCen X.v₀ 𝒜 h)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto (cen X 𝒜 h)).mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with p hp; exact hp⟩
  have h1 := (C.T.tendsto_toG X.hβ C.M X.h₀).comp ht
  have h2 : Tendsto (fun p : (PSrc X 𝒜 h) 0 => p.2) (𝓝[quad X 𝒜 h] (cen X 𝒜 h)) (𝓝 0) := (continuous_snd.tendsto (cen X 𝒜 h)).mono_left nhdsWithin_le_nhds
  have hF : Tendsto C.fwd (𝓝[quad X 𝒜 h] (cen X 𝒜 h)) (𝓝 X.center) := h1.prodMk_nhds h2
  have hd : ∀ᶠ p in 𝓝 X.center, p.1.2.2 ∈ X.K.dom X.L X.hB :=
    ((continuous_snd.comp (continuous_snd.comp continuous_fst)).tendsto X.center).eventually ((X.K.isOpen_dom X.L X.hB).mem_nhds X.center_dom)
  filter_upwards [ht.eventually (C.T.eventually_mem_domF X.hβ C.M X.h₀), ht.eventually (C.T.eventually_ofG_toG X.hβ C.M X.h₀), ht.eventually (C.T.eventually_tgt_toG X.hβ C.M X.h₀ X.R),
    ht.eventually (nhdsWithin_le_nhds (C.T.eventually_con_toG X.hβ C.M X.anchorsOff X.K C.con)), hF.eventually (X.isOpen_U.mem_nhds X.center_mem_U), hF.eventually hd] with p a1 a2 a3 a4 a5 a6
  refine ⟨a1, fun hp => ⟨?_, Prod.ext (a2 hp.2.1) rfl⟩⟩
  obtain ⟨b1, b2⟩ := a4.2 hp.2.2
  exact ChartData.mem_O_iff.2 ⟨⟨a5, a3.1, a6, a3.2, X.K.kap_eq_of_sat a6 b2⟩, b1⟩

/-- **Near the centre `G` maps `X.O` into the model, and `F G = id`.** -/
theorem eventually_inv : ∀ᶠ w in 𝓝 X.center, w.1 ∈ C.T.domG C.M ∧ (w ∈ X.O → C.inv w ∈ C.core ∧ C.fwd (C.inv w) = w) := by
  have ht : Tendsto (fun w : X.Sp 0 => w.1) (𝓝 X.center) (𝓝 (ctr X.v₀)) := continuous_fst.tendsto X.center
  filter_upwards [ht.eventually ((C.T.isOpen_domG C.M).mem_nhds (C.T.cen_mem_domG C.M)), ht.eventually (C.T.eventually_toG_ofG X.hβ C.M X.h₀ X.R),
    ((C.T.tendsto_ofG X.hβ C.M X.h₀).comp ht).eventually (C.T.eventually_con_toG X.hβ C.M X.anchorsOff X.K C.con)] with w a1 a2 a3
  refine ⟨a1, fun hw => ?_⟩
  obtain ⟨⟨-, b1, b2, b3, b4⟩, b5⟩ := ChartData.mem_O_iff.1 hw
  obtain ⟨c1, c2⟩ := a2 b1 b3
  refine ⟨⟨ChartData.r_nonneg hw, c1, a3.1 ?_⟩, Prod.ext c2 rfl⟩
  change anchorLevel _ _ _ _ (C.T.toG X.hβ C.M (C.T.ofG X.hβ C.M w.1)).2.2 = _ ∧ X.K.Sat _ _ (C.T.toG X.hβ C.M (C.T.ofG X.hβ C.M w.1)).2.2
  rw [c2]
  exact ⟨b5, by rw [← b4]; exact X.K.sat_kap b2⟩

theorem isScSmooth_fwd {U : Set ((PSrc X 𝒜 h) 0)} (hU : IsScDomain (PSrc X 𝒜 h) U) (h1 : ∀ p ∈ U, p.1 ∈ C.T.domF X.hβ C.M) : IsScSmooth (E := PSrc X 𝒜 h) (F := X.Sp) U C.fwd := by
  have r1 : IsScSmooth (E := PSrc X 𝒜 h) (F := Src 𝒜 h) U fun p => p.1 := (fstSc _ _).isScSmooth hU
  have r2 : IsScSmooth (E := PSrc X 𝒜 h) (F := ScBanach.const X.𝓕.DefPar) U fun p => p.2 := (sndSc _ _).isScSmooth hU
  exact (IsScSmooth.comp hU (C.T.isRelOpen_domF X.hβ C.M).isScDomain (C.T.isScSmooth_toG X.hβ C.M) r1 h1).scPair hU r2

theorem isScSmooth_inv {U : Set (X.Sp 0)} (hU : IsScDomain X.Sp U) (h1 : ∀ p ∈ U, p.1 ∈ C.T.domG C.M) : IsScSmooth (E := X.Sp) (F := PSrc X 𝒜 h) U C.inv := by
  have r1 : IsScSmooth (E := X.Sp) (F := GSp δ X.hB X.N) U fun p => p.1 := (fstSc _ _).isScSmooth hU
  have r2 : IsScSmooth (E := X.Sp) (F := ScBanach.const X.𝓕.DefPar) U fun p => p.2 := (sndSc _ _).isScSmooth hU
  exact (IsScSmooth.comp hU (Orbit.isScDomain_of_isOpen (C.T.isOpen_domG C.M)) (C.T.isScSmooth_ofG X.hβ C.M) r1 h1).scPair hU r2

/-- **The chart near the centre in the coordinates by sections** (Theorem 3.28 for the domain, `a = 0` included). There are open neighbourhoods `𝒰` and `𝒱` of the centres, inside of any given ones, such that
`F` and `G` are sc-smooth on `𝒰 ∩ {r ≥ 0}` and on `𝒱`, preserve `(r, a)` and `v`, map the centres to each other, and give inverse bijections between `𝒰 ∩ {r ≥ 0, π_a h = h, conOp = 0}` and `𝒱 ∩ X.O`. -/
theorem exists_local {𝒰' : Set ((PSrc X 𝒜 h) 0)} (h𝒰 : 𝒰' ∈ 𝓝 (cen X 𝒜 h)) {𝒱' : Set (X.Sp 0)} (h𝒱 : 𝒱' ∈ 𝓝 X.center) :
    ∃ (𝒰 : Set ((PSrc X 𝒜 h) 0)) (𝒱 : Set (X.Sp 0)), IsOpen 𝒰 ∧ cen X 𝒜 h ∈ 𝒰 ∧ 𝒰 ⊆ 𝒰' ∧ IsOpen 𝒱 ∧ X.center ∈ 𝒱 ∧ 𝒱 ⊆ 𝒱' ∧
      IsRelOpenInQuadrant (PSrc X 𝒜 h) (quad X 𝒜 h) (𝒰 ∩ quad X 𝒜 h) ∧
      IsScSmooth (E := PSrc X 𝒜 h) (F := X.Sp) (𝒰 ∩ quad X 𝒜 h) C.fwd ∧ IsScSmooth (E := X.Sp) (F := PSrc X 𝒜 h) 𝒱 C.inv ∧
      (∀ p, (C.fwd p).1.1 = p.1.1 ∧ (C.fwd p).1.2.1 = p.1.2.1 ∧ (C.fwd p).2 = p.2) ∧ (∀ w, (C.inv w).1.1 = w.1.1 ∧ (C.inv w).1.2.1 = w.1.2.1 ∧ (C.inv w).2 = w.2) ∧
      C.fwd (cen X 𝒜 h) = X.center ∧ C.inv X.center = cen X 𝒜 h ∧
      (∀ p ∈ 𝒰 ∩ C.core, C.fwd p ∈ 𝒱 ∩ X.O ∧ C.inv (C.fwd p) = p) ∧ ∀ w ∈ 𝒱 ∩ X.O, C.inv w ∈ 𝒰 ∩ C.core ∧ C.fwd (C.inv w) = w := by
  obtain ⟨U₀, u1, u2, u3⟩ := _root_.mem_nhds_iff.1 (inter_mem h𝒰 (eventually_nhdsWithin_iff.1 C.eventually_fwd))
  obtain ⟨V₀, w1, w2, w3⟩ := _root_.mem_nhds_iff.1 (inter_mem h𝒱 C.eventually_inv)
  have r1 : IsScSmooth (E := PSrc X 𝒜 h) (F := X.Sp) (U₀ ∩ quad X 𝒜 h) C.fwd := C.isScSmooth_fwd (isRelOpen_quad u2).isScDomain fun p hp => ((u1 hp.1).2 hp.2).1
  have r2 : IsScSmooth (E := X.Sp) (F := PSrc X 𝒜 h) V₀ C.inv := C.isScSmooth_inv (Orbit.isScDomain_of_isOpen w2) fun p hp => (w1 hp).2.1
  obtain ⟨u, s1, s2⟩ := continuousOn_iff'.1 ((r1 1).isSc0.continuousOn_base) V₀ w2
  have s3 : IsOpen (V₀ ∩ C.inv ⁻¹' U₀) := ((r2 1).isSc0.continuousOn_base).isOpen_inter_preimage w2 u2
  have hc : cen X 𝒜 h ∈ quad X 𝒜 h := fun _ => le_rfl
  have k0 : cen X 𝒜 h ∈ C.fwd ⁻¹' V₀ ∩ (U₀ ∩ quad X 𝒜 h) := ⟨by change C.fwd _ ∈ V₀; rw [C.fwd_cen]; exact w3, u3, hc⟩
  have k1 : cen X 𝒜 h ∈ u := (s2.subset k0).1
  have k2 := isRelOpen_quad (s1.inter u2)
  have k3 : IsOpen (V₀ ∩ C.inv ⁻¹' U₀) := s3
  have k5 : X.center ∈ V₀ ∩ C.inv ⁻¹' U₀ := ⟨w3, by change C.inv _ ∈ U₀; rw [C.inv_cen]; exact u3⟩
  have k6 : (u ∩ U₀) ∩ quad X 𝒜 h ⊆ U₀ ∩ quad X 𝒜 h := fun p hp => ⟨hp.1.2, hp.2⟩
  have r3 : IsScSmooth (E := PSrc X 𝒜 h) (F := X.Sp) ((u ∩ U₀) ∩ quad X 𝒜 h) C.fwd := r1.of_subset k2.isScDomain k6
  have r4 : IsScSmooth (E := X.Sp) (F := PSrc X 𝒜 h) (V₀ ∩ C.inv ⁻¹' U₀) C.inv := r2.of_subset (Orbit.isScDomain_of_isOpen k3) inter_subset_left
  refine ⟨u ∩ U₀, V₀ ∩ C.inv ⁻¹' U₀, s1.inter u2, ⟨k1, u3⟩, fun p hp => (u1 hp.2).1, s3, k5, fun p hp => (w1 hp.1).1, k2,
    r3, r4, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, C.fwd_cen, C.inv_cen,
    fun p hp => ?_, fun w hw => ?_⟩
  · obtain ⟨a1, a2⟩ := ((u1 hp.1.2).2 hp.2.1).2 hp.2
    have k4 : p ∈ u ∩ (U₀ ∩ quad X 𝒜 h) := ⟨hp.1.1, hp.1.2, hp.2.1⟩
    exact ⟨⟨⟨(s2.symm.subset k4).1, by change C.inv (C.fwd p) ∈ U₀; rw [a2]; exact hp.1.2⟩, a1⟩, a2⟩
  · obtain ⟨a1, a2⟩ := (w1 hw.1.1).2.2 hw.2
    have k4 : C.inv w ∈ C.fwd ⁻¹' V₀ ∩ (U₀ ∩ quad X 𝒜 h) := ⟨by change C.fwd (C.inv w) ∈ V₀; rw [a2]; exact hw.1.1, hw.1.2, a1.1⟩
    exact ⟨⟨⟨(s2.subset k4).1, hw.1.2⟩, a1⟩, a2⟩

/-! ## 4. The projections are those of the necks -/

lemma linProj_congr {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β) {γ : C(S¹, RN N)} (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (B : PhaseNorm γ)
    {k k' : ℤ} (hk : k ≠ 0) (hk' : k' ≠ 0) {T T' : ℝ} (e : k = k') (e' : T = T') (v : ℝ × Par4) (x : (orbitSc N δ h0 hmono) 0) :
    linProj hβ hγ B hk T v x = linProj hβ hγ B hk' T' v x := by
  subst e e'; rfl

/-- **At an interface pair `π_a` is the projection of the neck of the periodic orbit** (`OrbitChart.neck`), for a chart `c` along the orbit with `c.Φ = κ_z` and `J̃` in the form of `OrbitChart.Extends`: the
neck for which the filled Cauchy–Riemann operator is defined. -/
theorem exists_neck (z : IfacePair X.B) : ∃ (P : orbits H) (γ : EmbeddedLoop E Q) (c : OrbitChart E (γ.1 : S¹ → Q) (Fin (finrank ℝ E)))
    (A : (Fin (finrank ℝ E) → ℝ) → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))) (hA : ContDiff ℝ ∞ A),
    X.B.orbit z.1.1 = some P ∧ γ ∈ P.1.reps ∧ X.L.γ z.1.1 = γ.1 ∧ ⇑(C.κ z.1.1) = c.Φ ∧ c.Extends J A ∧
      ∀ (ρ : Fin X.B.top → ℝ) (a : FloorNode X.B → ℂ) (x : El C.Λ (toRN (finrank ℝ E)) (.inl z)) (p₀ : Par4) (v : ℝ × Par4), cenPar p₀ v = (ρ (ifaceIdx X.hB z), x.1) →
        v ∈ (c.neck γ.2 hA (k_ne_zero P.1) P.1.T p₀).D → 0 ≤ v.1 →
        (crE C.Λ (toRN (finrank ℝ E)) X.hβ ρ a (.inl z) x ↔ swapSc (finrank ℝ E) (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) 0
          ((c.neck γ.2 hA (k_ne_zero P.1) P.1.T p₀).projOp (ℓ := 3) (by norm_num) (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) X.hβ v 0 (unswapSc (finrank ℝ E) _ _ _ 0 x.2)) = x.2) := by
  obtain ⟨P, hP, hc⟩ := C.orbit z.1.1 (iface_punct z).1
  obtain ⟨γ, hγ, hγ'⟩ := X.L.mem z.1.1 P hP
  obtain ⟨c, A, -, hΦ, hA, hE⟩ := hc γ hγ
  refine ⟨P, γ, c, A, hA, hP, hγ, hγ', hΦ, hE, fun ρ a x p₀ v hv hvD hv0 => ?_⟩
  have hT : perOf X.B z.1.1 = P.1.T := by rw [perOf, hP]; rfl
  have hk : covOf X.B z.1.1 = P.1.k := by rw [covOf, hP]; rfl
  have hloop : kLoop C.Λ (toRN (finrank ℝ E)) z = hatLoop c := funext fun θ => by
    have h1 : C.κ z.1.1 = C.Λ.ch (.inl z) := C.Λ.ch_eq (.inl z, false)
    rw [kLoop, hatLoop, ← h1, hΦ, hγ']; rfl
  have hvel : ∀ u : ℝ, loopVel (orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) u = toRN (finrank ℝ E) (deriv c.hat u) := fun u => by
    rw [← deriv_hatLoop c γ.2 u, ← hloop]; rfl
  have hG : velG (orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) 0 = c.energy := by
    rw [velG, OrbitChart.energy, intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [velAverage_zero, add_zero]
    rw [hvel, PiLp.inner_apply]
    rfl
  have hcore : IsCoreLoops (kB C.Λ (toRN (finrank ℝ E)) z) (c.loops γ.2 hA P.1.k) := by
    have hB : (kB C.Λ (toRN (finrank ℝ E)) z).ρ 0 = c.energy⁻¹ := by
      have h1 := (kB C.Λ (toRN (finrank ℝ E)) z).eq 0 (by rw [abs_zero]; exact (kB C.Λ (toRN (finrank ℝ E)) z).η_pos)
      rw [hG] at h1
      exact eq_inv_of_mul_eq_one_left h1
    refine ⟨fun i u => ?_, fun i u => ?_, fun i u => ?_, fun i u => ?_⟩
    · cases i <;> rfl
    · rw [hvel]; cases i <;> rfl
    · cases i <;> rfl
    · rw [hvel, hB]
      cases i with
      | none => exact (mul_zero _).symm
      | some i => rfl
  have hk0 : ((P.1.k : ℕ) : ℤ) ≠ 0 := by exact_mod_cast k_ne_zero P.1
  have key := linProj_eq_orbitNeck X.hβ (contDiff_orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) (kB C.Λ (toRN (finrank ℝ E)) z) hk0 P.1.T hcore p₀ hvD hv0 x.2
  rw [hv] at key
  refine Eq.congr_left (Eq.trans ?_ key)
  exact linProj_congr X.hβ _ _ _ _ (congrArg Nat.cast hk) hT _ _

/-- **At a nodal pair `π_a` is the projection of the neck of the node** (`Node.neck`), for every family `𝒥`, `b` and every gluing parameter `g(v) = a`. -/
theorem crE_node_iff (e : FloorNode X.B) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {𝒥 : V × (Fin (finrank ℝ E) → ℝ) → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))}
    (hJ : ContDiff ℝ ∞ 𝒥) {b : V → Fin (finrank ℝ E) → ℝ} (hb : ContDiff ℝ ∞ b) {O : Set V} (hO : IsOpen O) {g : V → ℂ} (hg : ContDiffOn ℝ ∞ g O) (hg4 : ∀ p ∈ O, ‖g p‖ < 1 / 4) {v : V} (hv : v ∈ O)
    (ρ : Fin X.B.top → ℝ) (a : FloorNode X.B → ℂ) (ha : a e = g v) (x : El C.Λ (toRN (finrank ℝ E)) (.inr e)) :
    crE C.Λ (toRN (finrank ℝ E)) X.hβ ρ a (.inr e) x ↔ swapSc (finrank ℝ E) (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _) 0
      ((Node.neck hJ hb hO hg hg4).projOp (ℓ := 3) (by norm_num) (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _) X.hβ v 0 (unswapSc (finrank ℝ E) _ _ _ 0 x.2)) = x.2 :=
  Eq.congr_left (projOp_congr X.hβ (Node.neck hJ hb hO hg hg4) (ndNeck (finrank ℝ E)) (p := v) (p' := a e) ⟨hv, mem_univ _⟩ (mem_ndNeck (ha ▸ hg4 v hv)) ha
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) x.2)

/-- **The model contains points with all `r_m > 0`**, arbitrarily close to the centre. -/
theorem exists_pos_mem_core {W : Set ((PSrc X 𝒜 h) 0)} (hW : W ∈ 𝓝 (cen X 𝒜 h)) : ∃ p ∈ C.core, p ∈ W ∧ ∀ m, 0 < p.1.1 m := by
  obtain ⟨𝒰, 𝒱, -, -, h1, h2, h3, -, -, -, -, -, h4, -, -, -, h5⟩ := C.exists_local hW univ_mem
  obtain ⟨w, hw, hw', hr⟩ := X.exists_pos_mem (h2.mem_nhds h3)
  obtain ⟨a1, -⟩ := h5 w ⟨hw', hw⟩
  exact ⟨_, a1.2, h1 a1.1, hr⟩

end SecCoord

/-! ## 5. Existence -/

/-- Over a closed manifold the embedding of `BaseLoops` is proper. -/
theorem isProperEmbedding_emC [CompactSpace Q] {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} (L : BaseLoops B N) : IsProperEmbedding E (emC L) := by
  refine IsProperEmbedding.of_compactSpace ((crdN N).contDiff.contMDiff.comp L.smooth) ((crdN N).injective.comp L.embedding.injective) fun q => ?_
  have h1 := (crdN N).toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp q ((L.smooth q).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin N → ℝ) (fun q => crdN N (L.emb q)) q = (crdN N).toContinuousLinearMap.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN N) L.emb q) := h1.mfderiv
  change Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin N → ℝ) (fun q => crdN N (L.emb q)) q)
  rw [h2]
  exact (crdN N).injective.comp (L.immersion q)

/-- **The choices exist** for every `X` whose building is in all levels, for the discs, the anchors and the constraints of `X`. -/
theorem exists_secCoord (hn : 2 ≤ n) (X : ChartData δ) (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (hl : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) :
    Nonempty (SecCoord X 𝒜 h) := by
  classical
  have hK : ∀ z ∈ X.K.pts, ConstraintAt X.A X.hB (X.K.type z) z := fun z hz => (X.con z hz).2.2.1
  obtain ⟨ψ, hψ⟩ := exists_goodChart (ι' := Fin (finrank ℝ E)) (hB := X.hB) (by simp) X.K hK
  have hoff : ∀ z ∈ X.K.pts, z ∉ (endSystem δ X.hB).pts := fun z hz hc => X.K.off_disc hz ((mem_pts_iff X.hB).1 hc) (X.𝓕.𝔅.mem_disc ((mem_pts_iff X.hB).1 hc))
  obtain ⟨κ, k1, k0, -, k2, k3, k4, ⟨S⟩⟩ := SFT.Building.exists_sectionChart (α := ⟨NodedSurface.sigma X.Y, X.B, X.hB⟩) (d := δ) (ι' := Fin (finrank ℝ E)) hn 𝒜 hl (by simp) X.K.pts hoff ψ
    fun z hz => ⟨(hψ z hz).1, (hψ z hz).2.1⟩
  have hd : ∀ x ∈ (open Classical in (endSystem δ X.hB).finite_pts.toFinset ∪ X.K.pts), IsDiffeoChart E (κ x) := fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · exact k1 x ((endSystem δ X.hB).finite_pts.mem_toFinset.1 hx)
    · rw [k2 x hx]; exact (hψ x hx).1
  have hs := center_mem_smooth X.h₀ fun l => hl l
  obtain ⟨D, ⟨Λ⟩⟩ := exists_pairLink X.h₀ 𝒜.emb hd S k3 k4
  obtain ⟨M⟩ := exists_secMap D X.h₀ hs 𝒜 h
  obtain ⟨T⟩ := exists_secSplice Λ (toRN (finrank ℝ E)) 𝒜 h X.h₀ hs
  have hzP : ∀ z ∈ X.K.pts, z ∈ (open Classical in (endSystem δ X.hB).finite_pts.toFinset ∪ X.K.pts) := fun z hz => Finset.mem_union_right _ hz
  refine ⟨⟨κ, _, S, D, Λ, M, T, k0, M.eventually_constraints X.h₀ X.anchorsOff X.K hK fun z hz => ?_⟩⟩
  obtain ⟨-, -, a1, a2⟩ := hψ z hz
  exact ⟨hzP z hz, hd z (hzP z hz), by rw [k2 z hz]; exact a1, by rw [k2 z hz]; exact a2⟩

/-- **At every building over a closed manifold which is in all levels there are data of a chart with coordinates by sections.** -/
theorem _root_.SFT.Building.exists_secCoord [CompactSpace Q] (hn : 2 ≤ n) (α : Building H 3 (δ.δ 0).δ) (hl : ∀ m, α.IsLevel δ m) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (X : ChartData δ) (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u), X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧
      Nonempty (SecCoord X 𝒜 h) := by
  obtain ⟨X, h1, ⟨e⟩, h2⟩ := α.exists_chartData δ hβ
  have hl' : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ := fun m => e.isLevel (hl m)
  have h := BuildingData.IsBuilding.isSmoothCylMap hl' X.hB.finite_punct
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (isProperEmbedding_emC X.L)
  exact ⟨X, 𝒜, h, h1, ⟨e⟩, h2, SFT.Filler.exists_secCoord hn X 𝒜 h hl'⟩

open Ellipsoid in
/-- **An example**: a building of height two over an ellipsoid, with an interface pair, for which the choices exist. -/
theorem exists_secCoord_height_two {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (X : ChartData δ) (𝒜 : Ambient (ellCJ hb) (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap (ellCJ hb).Jtilde X.B.a X.B.u),
      X.B.top = 1 ∧ Nonempty (IfacePair X.B) ∧ Nonempty (SecCoord X 𝒜 h) := by
  obtain ⟨δ, α, z, z', -, -, -, -, h1, h2, -, h3, -⟩ := SFT.Building.exists_sectionChart_height_two hb hirr
  obtain ⟨X, 𝒜, h, -, ⟨e⟩, h4, h5⟩ := α.exists_secCoord le_rfl h3 Neck.isCutoff_stdCutoff
  obtain ⟨x, rfl⟩ := e.φ.surjective z
  obtain ⟨x', rfl⟩ := e.φ.surjective z'
  exact ⟨δ, X, 𝒜, h, h4.trans h1, ⟨⟨(x, x'), ((e.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt).isIface x x').2 h2⟩⟩, h5⟩

end Filler

end SFT
