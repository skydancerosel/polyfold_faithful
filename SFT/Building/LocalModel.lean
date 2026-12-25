import SFT.Building.RetractionEquivariance
import SFT.Building.GoodData
import SFT.Building.GluedTarget
import SFT.Building.GluedCenter
import SFT.Orbit.ImprintingTame

/-!
# The local model `𝒪` at a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.3 and 8.4; *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorem 3.28; blueprint for the
stable buildings, 8.4.

The parameters are `p = ((r, a, ũ), v)` with `r ∈ [0, ∞)^k`, the gluing parameters `a` of the nodal pairs inside the floors, the map `ũ` and the parameter `v` of the structures `j(v)` of the
domain. The retraction is `R = κ ∘ P`: `P` is the retraction for the gluing with values in `ℝ × Q` (`tgt`), `κ` the one for the constraints at the additional points (`kap`).

* `isTame_of_coord`: a retraction of `[0, ∞)^n × W × F` which preserves the coordinates in `[0, ∞)^n` gives a tame M-polyfold, and `d(p) = #{i | r_i = 0}`.
* **`BuildingFamily.model`**: `R` as an sc-smooth retraction on a relatively open set, for every open set `U` of parameters; **`mem_model_iff`**: its image `𝒪` consists of the `p ∈ U` in the
  domain with `P(p) = p` and `κ(p) = p`. **`BuildingFamily.sliceModel`**, `mem_sliceModel_iff`: the same with the condition `ℓ = lam` on the levels at the anchors. `model_isTame`, `sliceModel_isTame`.
* **`BuildingFamily.isInvariant_model`**: `𝒪` is invariant under the automorphisms of the building; **`BuildingFamily.model_injective`**: the gluing is injective on `𝒪`. Both for open sets `U`
  which satisfy `IsNear`; `exists_isNear`: there are arbitrarily small ones which are invariant.
* **`exists_isBuilding_model`**: the data glued with the structure `j(v)` are a building, for all points of `𝒪` near the centre.
* **`Building.exists_localModel`**: all this for every building over a closed manifold; `exists_localModel_ellipsoid`: an example of height two.

The slice for `lam = ℓ(v₀)` contains the centre. For the shifted building one can take `lam = 0`; the slices for different `lam` are identified by a shift of the floors.
**`BuildingFamily.sliceModel_injective`**: two points of the slice whose glued buildings agree up to shifts of the floors are equal, and the shifts are `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General
open GWMemoir.Neck (fstSc sndSc expProfile glLength glTwist IsCutoff)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

/-! ## 1. Retractions which preserve the coordinates of the quadrant -/

section Tame

variable {n : ℕ} {W F : ScBanach}

lemma sub_of_relOpen {E : ScBanach} {C U : Set (E 0)} (h : IsRelOpenInQuadrant E C U) : U ⊆ C := by
  obtain ⟨-, V, -, h1⟩ := h
  rw [h1]; exact inter_subset_right

/-- `(ℝⁿ × W) × F = ℝⁿ × (W × F)`. -/
def assocIso (n : ℕ) (W F : ScBanach) : ScIso (((ScBanach.const (Fin n → ℝ)).prod W).prod F) ((ScBanach.const (Fin n → ℝ)).prod (W.prod F)) where
  lvl m := ContinuousLinearEquiv.prodAssoc ℝ ((ScBanach.const (Fin n → ℝ)) m) (W m) (F m)
  incl_comm _ _ := rfl

lemma quadrant_assoc : {p : (((ScBanach.const (Fin n → ℝ)).prod W).prod F) 0 | ∀ i, 0 ≤ p.1.1 i} = (assocIso n W F) 0 ⁻¹' quadrant n (W.prod F) 0 := rfl

lemma degIndex_assoc {p : (((ScBanach.const (Fin n → ℝ)).prod W).prod F) 0} (hp : ∀ i, 0 ≤ p.1.1 i) :
    degIndex (((ScBanach.const (Fin n → ℝ)).prod W).prod F) {p | ∀ i, 0 ≤ p.1.1 i} p = (Finset.univ.filter fun i => p.1.1 i = 0).card :=
  degIndex_eq (assocIso n W F) quadrant_assoc hp

/-- **A retraction which preserves the coordinates in `[0, ∞)ⁿ` is tame.** -/
theorem isTameWith_of_coord (R : ScRetraction (((ScBanach.const (Fin n → ℝ)).prod W).prod F) {p | ∀ i, 0 ≤ p.1.1 i}) (h : ∀ x ∈ R.U, (R x).1.1 = x.1.1) :
    R.IsTameWith (assocIso n W F) := by
  let γ : ScRetraction (((ScBanach.const (Fin n → ℝ)).prod W).prod F) {p | ∀ i, 0 ≤ p.1.1 i} :=
    ⟨R.U, id, R.relOpen, mapsTo_id _, (ScIso.refl _).toScOperator.isScSmooth R.isScDomain, fun _ _ => rfl⟩
  have hγ : γ.IsTameWith (assocIso n W F) := by
    refine isTameWith_of_range_le (fun _ _ => rfl) fun o ho _ v => ?_
    have h1 : scDeriv γ.U γ o v = v := congrArg (fun T => T v) ((ScIso.refl (((ScBanach.const (Fin n → ℝ)).prod W).prod F)).toScOperator.scDeriv_eq R.isScDomain (γ.lvlSet_retract_subset 1 ho))
    rw [h1, sub_self]; exact Submodule.zero_mem _
  refine isTameWith_of_range_le (fun x hx => ?_) fun o ho hs v => range_id_sub_le_of_coord (R := R) quadrant_assoc hγ rfl ?_ (fun x hx => h x hx) ho hs v
  · have h1 : ∀ i, 0 ≤ x.1.1 i := sub_of_relOpen R.relOpen hx
    rw [degIndex_assoc h1, degIndex_assoc (sub_of_relOpen R.relOpen (R.mapsTo hx)), h x hx]
  · exact fun x hx => ⟨x, R.retract_subset hx, rfl⟩

/-- **The M-polyfold of such a retraction is tame, and `d(p) = #{i | r_i = 0}`.** -/
theorem isTame_of_coord (R : ScRetraction (((ScBanach.const (Fin n → ℝ)).prod W).prod F) {p | ∀ i, 0 ≤ p.1.1 i}) (h : ∀ x ∈ R.U, (R x).1.1 = x.1.1) (hne : R.retract.Nonempty) :
    (R.toLocalModel.toMPolyfold hne).IsTame ∧ ∀ x : R.retract, (R.toLocalModel.toMPolyfold hne).degIndex x = (Finset.univ.filter fun i => x.1.1.1 i = 0).card := by
  have h1 := isTameWith_of_coord R h
  refine ⟨⟨_, MAtlas.Equiv.refl _, fun φ hφ => ?_⟩, fun x => (proposition_2_5_6_degIndex quadrant_assoc h1 hne x).trans (degIndex_assoc (R.retract_subset_C x.2))⟩
  rw [mem_singleton_iff.1 hφ]
  exact ⟨R, rfl, h1.isTame quadrant_assoc⟩

end Tame

/-! ## 2. The retraction `R = κ ∘ P` -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

section Retr

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {𝔅 : BuildingDisks B} {L : BaseLoops B N} (R : TargetProj L) (hB : B.IsBuilding 3 (δ.δ 0).δ) {A : Anchors B} (K : Constraints 𝔅 A L.emb R.toFun)

/-- `R = κ ∘ P` on the triples `(r, a, ũ)`. -/
def retG (x : (GSp δ hB N) 0) : (GSp δ hB N) 0 := kapG L hB K (tgt hβ 𝔅 R hB x)

/-- The points in the domains of `P` and `κ`. -/
def retVal : Set ((GSp δ hB N) 0) := {x | x ∈ tgtDom hβ 𝔅 R hB ∧ x.2.2 ∈ K.dom L hB}

variable {hβ R hB K} {x : (GSp δ hB N) 0} (hA : AnchorsOffAll 𝔅 A)

@[simp] lemma retG_r (x : (GSp δ hB N) 0) : (retG hβ R hB K x).1 = x.1 := rfl
@[simp] lemma retG_a (x : (GSp δ hB N) 0) : (retG hβ R hB K x).2.1 = x.2.1 := rfl

lemma kapG_kapG {x : (GSp δ hB N) 0} (hv : x.2.2 ∈ K.dom L hB) : kapG L hB K (kapG L hB K x) = kapG L hB K x := by
  simp only [kapG]
  rw [Constraints.kap_eq_of_sat (Constraints.kap_mem_dom hv) (Constraints.sat_kap hv)]

include hA in
/-- **The fixed points of `R` are the common fixed points of `P` and `κ`.** -/
theorem retG_eq_iff (hx : x ∈ retVal hβ R hB K) : retG hβ R hB K x = x ↔ tgt hβ 𝔅 R hB x = x ∧ K.kap L hB x.2.2 = x.2.2 := by
  have hk : ∀ c, (𝔅.𝒟 c).AgreesOn (Y c).j := fun _ => SmallDiskStructure.agreesOn_j
  constructor
  · intro h
    have h1 := kap_tgt (hβ := hβ) hA hx.2
    have h2 : tgt hβ 𝔅 R hB x = x := by
      have h3 := kap_tgt (hβ := hβ) hA h1.1
      conv_lhs => rw [← h]
      rw [retG, ← h3.2, tgt_tgt hk hx.1]
      exact h
    have h4 : kapG L hB K x = x := (congrArg (kapG L hB K) h2).symm.trans h
    exact ⟨h2, congrArg (fun y : (GSp δ hB N) 0 => y.2.2) h4⟩
  · rintro ⟨h1, h2⟩
    rw [retG, h1, kapG, h2]

include hA in
/-- **`R ∘ R = R`.** -/
theorem retG_retG (hx : x ∈ retVal hβ R hB K) : retG hβ R hB K (retG hβ R hB K x) = retG hβ R hB K x := by
  have hk : ∀ c, (𝔅.𝒟 c).AgreesOn (Y c).j := fun _ => SmallDiskStructure.agreesOn_j
  have h1 := kap_tgt (hβ := hβ) hA hx.2
  have h2 : tgt hβ 𝔅 R hB (retG hβ R hB K x) = retG hβ R hB K x := by
    have h3 := kap_tgt (hβ := hβ) hA h1.1
    rw [retG, ← h3.2, tgt_tgt hk hx.1]
  conv_lhs => rw [retG, h2, retG]
  exact kapG_kapG h1.1

include hA in
/-- `ℓ ∘ R = ℓ`. -/
theorem anchorLevel_retG (hx : x ∈ retVal hβ R hB K) : anchorLevel 𝔅 L hB A (retG hβ R hB K x).2.2 = anchorLevel 𝔅 L hB A x.2.2 :=
  (Constraints.anchorLevel_kap (kap_tgt (hβ := hβ) hA hx.2).1).trans (anchorLevel_tgt hA x)

variable (hβ R hB K) in
theorem isRelOpen_retVal : IsRelOpenInQuadrant (GSp δ hB N) {x | ∀ m, 0 ≤ x.1 m} (retVal hβ R hB K) :=
  (isRelOpen_tgtDom hβ 𝔅 R hB).inter_preimage (continuous_of_isScSmooth isScSmooth_gV).continuousOn (K.isOpen_dom L hB)

include hA in
theorem isScSmooth_retG : IsScSmooth (E := GSp δ hB N) (F := GSp δ hB N) (retVal hβ R hB K) (retG hβ R hB K) := by
  have hd := (isRelOpen_retVal hβ R hB K).isScDomain
  have hu := isScDomain_univ (GSp δ hB N)
  have h1 : IsScSmooth (E := GSp δ hB N) (F := GSp δ hB N) (retVal hβ R hB K) (tgt hβ 𝔅 R hB) := IsScSmooth.of_subset hd (fun _ hx => hx.1.1) (isScSmooth_tgt hβ 𝔅 R hB)
  have h2 := IsScSmooth.comp hd hu isScSmooth_gR h1 (mapsTo_univ _ _)
  have h3 := IsScSmooth.comp hd hu isScSmooth_gA h1 (mapsTo_univ _ _)
  have h4 := IsScSmooth.comp hd hu isScSmooth_gV h1 (mapsTo_univ _ _)
  exact h2.scPair hd (h3.scPair hd (IsScSmooth.comp hd (K.isScDomain_dom L hB) (K.isScSmooth_kap L hB) h4 fun _ hx => (kap_tgt (hβ := hβ) hA hx.2).1))

end Retr

/-! ## 3. The local model -/

namespace BuildingFamily

variable {P F₀ : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F₀) {β : ℝ → ℝ} (hβ : IsCutoff β) {L : BaseLoops B N} (R : TargetProj L)
  (hB : B.IsBuilding 3 (δ.δ 0).δ) {A : Anchors B} (K : Constraints 𝓕.𝔅 A L.emb R.toFun)

/-- **`R = κ ∘ P`**, the identity in `v`. -/
def mRet (p : (𝓕.PSp N hB) 0) : (𝓕.PSp N hB) 0 := (retG hβ R hB K p.1, p.2)

/-- The domain for the open set `U`: the points of `U` in the domains of `P` and `κ` with `R(p)` in the same set. -/
def mDom (U : Set ((𝓕.PSp N hB) 0)) : Set ((𝓕.PSp N hB) 0) := {p | (p.1 ∈ retVal hβ R hB K ∧ p ∈ U) ∧ (𝓕.mRet hβ R hB K p).1 ∈ retVal hβ R hB K ∧ 𝓕.mRet hβ R hB K p ∈ U}

variable {hβ R hB K} (hA : AnchorsOffAll 𝓕.𝔅 A) {U : Set ((𝓕.PSp N hB) 0)} (hU : IsOpen U)

include hA in
theorem mRet_mRet {p : (𝓕.PSp N hB) 0} (hp : p.1 ∈ retVal hβ R hB K) : 𝓕.mRet hβ R hB K (𝓕.mRet hβ R hB K p) = 𝓕.mRet hβ R hB K p := Prod.ext (retG_retG hA hp) rfl

theorem isRelOpen_valP : IsRelOpenInQuadrant (𝓕.PSp N hB) {p | ∀ m, 0 ≤ p.1.1 m} {p | p.1 ∈ retVal hβ R hB K} := by
  have h1 := (isRelOpen_retVal hβ R hB K).prod_univ (ScBanach.const 𝓕.DefPar)
  have e1 : ({x : (GSp δ hB N) 0 | ∀ m, 0 ≤ x.1 m} ×ˢ (univ : Set 𝓕.DefPar) : Set ((𝓕.PSp N hB) 0)) = {p | ∀ m, 0 ≤ p.1.1 m} := by ext p; exact iff_of_eq (and_true _)
  have e2 : (retVal hβ R hB K ×ˢ (univ : Set 𝓕.DefPar) : Set ((𝓕.PSp N hB) 0)) = {p | p.1 ∈ retVal hβ R hB K} := by ext p; exact iff_of_eq (and_true _)
  rw [← e1, ← e2]; exact h1

include hA in
theorem isScSmooth_mRet : IsScSmooth (E := 𝓕.PSp N hB) (F := 𝓕.PSp N hB) {p | p.1 ∈ retVal hβ R hB K} (𝓕.mRet hβ R hB K) := by
  have hd := (𝓕.isRelOpen_valP (hβ := hβ) (R := R) (hB := hB) (K := K)).isScDomain
  exact IsScSmooth.scPair hd (IsScSmooth.comp hd (isRelOpen_retVal hβ R hB K).isScDomain (g := retG hβ R hB K) (f := fun p : (𝓕.PSp N hB) 0 => p.1) (isScSmooth_retG hA) ((fstSc _ _).isScSmooth hd) fun _ hx => hx) ((sndSc _ _).isScSmooth hd)

include hA hU in
theorem isRelOpen_mDom : IsRelOpenInQuadrant (𝓕.PSp N hB) {p | ∀ m, 0 ≤ p.1.1 m} (𝓕.mDom hβ R hB K U) := by
  have h0 := 𝓕.isRelOpen_valP (hβ := hβ) (R := R) (hB := hB) (K := K)
  obtain ⟨V, hV, h1⟩ := h0.relOpen
  have h2 := (h0.inter_preimage continuous_id.continuousOn hU).inter_preimage (((𝓕.isScSmooth_mRet hA).isSc1.isSc0.continuousOn_base).mono inter_subset_left) (hV.inter hU)
  have h3 : 𝓕.mDom hβ R hB K U = ({p | p.1 ∈ retVal hβ R hB K} ∩ id ⁻¹' U) ∩ 𝓕.mRet hβ R hB K ⁻¹' (V ∩ U) := by
    ext p
    have h4 : (𝓕.mRet hβ R hB K p).1 ∈ retVal hβ R hB K ↔ 𝓕.mRet hβ R hB K p ∈ V ∩ {p | ∀ m, 0 ≤ p.1.1 m} := Set.ext_iff.1 h1 (𝓕.mRet hβ R hB K p)
    constructor
    · exact fun h => ⟨h.1, (h4.1 h.2.1).1, h.2.2⟩
    · exact fun h => ⟨h.1, h4.2 ⟨h.2.1, fun m => sub_of_relOpen h0 h.1.1 m⟩, h.2.2⟩
  rw [h3]; exact h2

/-- **The retraction of the local model** (8.4). -/
def model : ScRetraction (𝓕.PSp N hB) {p | ∀ m, 0 ≤ p.1.1 m} where
  U := 𝓕.mDom hβ R hB K U
  toFun := 𝓕.mRet hβ R hB K
  relOpen := 𝓕.isRelOpen_mDom hA hU
  mapsTo p hp := ⟨hp.2, by rw [𝓕.mRet_mRet hA hp.1.1]; exact hp.2⟩
  isScSmooth := IsScSmooth.of_subset (𝓕.isRelOpen_mDom hA hU).isScDomain (fun _ hp => hp.1.1) (𝓕.isScSmooth_mRet hA)
  idem _ hp := 𝓕.mRet_mRet hA hp.1.1

/-- **The local model `𝒪`** consists of the points of `U` in the domains of `P` and `κ` which are fixed by `P` and `κ`. -/
theorem mem_model_iff {p : (𝓕.PSp N hB) 0} : p ∈ (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).retract ↔ p ∈ U ∧ p.1 ∈ tgtDom hβ 𝓕.𝔅 R hB ∧ p.1.2.2 ∈ K.dom L hB ∧
    tgt hβ 𝓕.𝔅 R hB p.1 = p.1 ∧ K.kap L hB p.1.2.2 = p.1.2.2 := by
  constructor
  · intro hp
    have h1 : 𝓕.mRet hβ R hB K p = p := (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).apply_eq_self_of_mem_retract hp
    have h2 : p ∈ 𝓕.mDom hβ R hB K U := (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).retract_subset hp
    exact ⟨h2.1.2, h2.1.1.1, h2.1.1.2, (retG_eq_iff hA h2.1.1).1 (congrArg Prod.fst h1)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have h5 : 𝓕.mRet hβ R hB K p = p := Prod.ext ((retG_eq_iff hA ⟨h2, h3⟩).2 h4) rfl
    exact ⟨p, ⟨⟨⟨h2, h3⟩, h1⟩, by rw [h5]; exact ⟨⟨h2, h3⟩, h1⟩⟩, h5⟩

/-- **`𝒪` is a tame M-polyfold and `d(p) = #{m | r_m = 0}`.** -/
theorem model_isTame (hne : (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).retract.Nonempty) :
    ((𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).toLocalModel.toMPolyfold hne).IsTame ∧
      ∀ p, ((𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).toLocalModel.toMPolyfold hne).degIndex p = (Finset.univ.filter fun m => p.1.1.1 m = 0).card :=
  isTame_of_coord (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU) (fun _ _ => rfl) hne

/-! ### The slice `ℓ = lam` -/

/-- `ũ ↦ (lam - ℓ(ũ)) ∗ ũ`. -/
def _root_.SFT.levelRetr (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ) (A : Anchors B) (lam : Fin (B.top + 1) → ℝ) (v : (ZSp δ hB N) 0) : (ZSp δ hB N) 0 :=
  zShift 𝔅 L hB (lam - anchorLevel 𝔅 L hB A v) v

lemma _root_.SFT.anchorLevel_levelRetr (𝔅 : BuildingDisks B) (L : BaseLoops B N) (A : Anchors B) (lam : Fin (B.top + 1) → ℝ) (v : (ZSp δ hB N) 0) :
    anchorLevel 𝔅 L hB A (levelRetr 𝔅 L hB A lam v) = lam := by
  rw [levelRetr, anchorLevel_zShift, add_sub_cancel]

lemma _root_.SFT.levelRetr_eq {𝔅 : BuildingDisks B} {L : BaseLoops B N} {lam : Fin (B.top + 1) → ℝ} {v : (ZSp δ hB N) 0} (h : anchorLevel 𝔅 L hB A v = lam) :
    levelRetr 𝔅 L hB A lam v = v := by
  rw [levelRetr, h, sub_self, zShift_zero]

theorem _root_.SFT.isScSmooth_levelRetr (𝔅 : BuildingDisks B) (L : BaseLoops B N) (A : Anchors B) (lam : Fin (B.top + 1) → ℝ) :
    IsScSmooth (E := ZSp δ hB N) (F := ZSp δ hB N) univ (levelRetr 𝔅 L hB A lam) := by
  have hu := isScDomain_univ (ZSp δ hB N)
  have h1 : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (Fin (B.top + 1) → ℝ)) univ fun v => lam - anchorLevel 𝔅 L hB A v :=
    isScSmooth_smooth_comp (isScSmooth_anchorLevel 𝔅 L hB A) (contDiff_const.sub contDiff_id)
  exact IsScSmooth.comp hu (isScDomain_univ _) (isScSmooth_zShift 𝔅 L hB) (IsScSmooth.scPair hu h1 (isScSmooth_id hu)) (mapsTo_univ _ _)

variable (lam : Fin (B.top + 1) → ℝ)

variable (hB A) in
/-- `(r, a, ũ, v) ↦ (r, a, (lam - ℓ(ũ)) ∗ ũ, v)`. -/
def sRet (p : (𝓕.PSp N hB) 0) : (𝓕.PSp N hB) 0 := ((p.1.1, p.1.2.1, levelRetr 𝓕.𝔅 L hB A lam p.1.2.2), p.2)

theorem isScSmooth_sRet : IsScSmooth (E := 𝓕.PSp N hB) (F := 𝓕.PSp N hB) univ (𝓕.sRet (L := L) hB A lam) := by
  have hu := isScDomain_univ (𝓕.PSp N hB)
  have hr : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const (Fin B.top → ℝ)) univ fun p => p.1.1 := ((fstSc _ _).comp (fstSc (GSp δ hB N) _)).isScSmooth hu
  have ha : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const (FloorNode B → ℂ)) univ fun p => p.1.2.1 := ((fstSc _ _).comp ((sndSc _ _).comp (fstSc (GSp δ hB N) _))).isScSmooth hu
  have hv : IsScSmooth (E := 𝓕.PSp N hB) (F := ZSp δ hB N) univ fun p => p.1.2.2 := ((sndSc _ _).comp ((sndSc _ _).comp (fstSc (GSp δ hB N) _))).isScSmooth hu
  exact IsScSmooth.scPair hu (IsScSmooth.scPair hu hr (IsScSmooth.scPair hu ha (IsScSmooth.comp hu (isScDomain_univ _) (isScSmooth_levelRetr 𝓕.𝔅 L A lam) hv (mapsTo_univ _ _))))
    ((sndSc _ _).isScSmooth hu)

lemma sRet_eq {p : (𝓕.PSp N hB) 0} (h : anchorLevel 𝓕.𝔅 L hB A p.1.2.2 = lam) : 𝓕.sRet (L := L) hB A lam p = p := by
  rw [sRet, levelRetr_eq h]

/-- **The retraction onto the slice `ℓ = lam` of the local model.** -/
def sliceModel : ScRetraction (𝓕.PSp N hB) {p | ∀ m, 0 ≤ p.1.1 m} where
  U := {p | 𝓕.sRet (L := L) hB A lam p ∈ 𝓕.mDom hβ R hB K U}
  toFun p := 𝓕.mRet hβ R hB K (𝓕.sRet (L := L) hB A lam p)
  relOpen := by
    obtain ⟨h1, V, hV, h2⟩ := 𝓕.isRelOpen_mDom (hβ := hβ) (R := R) (K := K) hA hU
    refine ⟨h1, _, hV.preimage (continuous_of_isScSmooth (𝓕.isScSmooth_sRet (L := L) (hB := hB) (A := A) lam)), ?_⟩
    rw [h2]; rfl
  mapsTo p hp := by
    have h1 := (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).mapsTo hp
    have h2 : 𝓕.sRet (L := L) hB A lam (𝓕.mRet hβ R hB K (𝓕.sRet (L := L) hB A lam p)) = 𝓕.mRet hβ R hB K (𝓕.sRet (L := L) hB A lam p) :=
      𝓕.sRet_eq lam ((anchorLevel_retG hA hp.1.1).trans (anchorLevel_levelRetr 𝓕.𝔅 L A lam _))
    change 𝓕.sRet (L := L) hB A lam (𝓕.mRet hβ R hB K (𝓕.sRet (L := L) hB A lam p)) ∈ 𝓕.mDom hβ R hB K U
    rw [h2]; exact h1
  isScSmooth := by
    obtain ⟨h1, V, hV, h2⟩ := 𝓕.isRelOpen_mDom (hβ := hβ) (R := R) (K := K) hA hU
    have h3 : IsScDomain (𝓕.PSp N hB) {p | 𝓕.sRet (L := L) hB A lam p ∈ 𝓕.mDom hβ R hB K U} := IsRelOpenInQuadrant.isScDomain (E := 𝓕.PSp N hB) (C := {p | ∀ m, 0 ≤ p.1.1 m})
      ⟨h1, _, hV.preimage (continuous_of_isScSmooth (𝓕.isScSmooth_sRet (L := L) (hB := hB) (A := A) lam)), by rw [h2]; rfl⟩
    exact IsScSmooth.comp h3 (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).isScDomain (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).isScSmooth
      (IsScSmooth.of_subset h3 (subset_univ _) (𝓕.isScSmooth_sRet (L := L) (hB := hB) (A := A) lam)) fun _ hp => hp
  idem p hp := by
    have h2 : 𝓕.sRet (L := L) hB A lam (𝓕.mRet hβ R hB K (𝓕.sRet (L := L) hB A lam p)) = 𝓕.mRet hβ R hB K (𝓕.sRet (L := L) hB A lam p) :=
      𝓕.sRet_eq lam ((anchorLevel_retG hA hp.1.1).trans (anchorLevel_levelRetr 𝓕.𝔅 L A lam _))
    simp only [h2]
    exact 𝓕.mRet_mRet hA hp.1.1

/-- **The slice consists of the points of `𝒪` with `ℓ = lam`.** -/
theorem mem_sliceModel_iff {p : (𝓕.PSp N hB) 0} : p ∈ (𝓕.sliceModel (hβ := hβ) (R := R) (K := K) hA hU lam).retract ↔
    p ∈ (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).retract ∧ anchorLevel 𝓕.𝔅 L hB A p.1.2.2 = lam := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨_, hq, rfl⟩, (anchorLevel_retG hA hq.1.1).trans (anchorLevel_levelRetr 𝓕.𝔅 L A lam _)⟩
  · rintro ⟨h1, h2⟩
    have h3 := 𝓕.sRet_eq lam h2
    refine ⟨p, ?_, ?_⟩
    · change 𝓕.sRet (L := L) hB A lam p ∈ 𝓕.mDom hβ R hB K U
      rw [h3]; exact (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).retract_subset h1
    · change 𝓕.mRet hβ R hB K (𝓕.sRet (L := L) hB A lam p) = p
      rw [h3]; exact (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).apply_eq_self_of_mem_retract h1

/-- **The slice is a tame M-polyfold with the same degeneracy index.** -/
theorem sliceModel_isTame (hne : (𝓕.sliceModel (hβ := hβ) (R := R) (K := K) hA hU lam).retract.Nonempty) :
    ((𝓕.sliceModel (hβ := hβ) (R := R) (K := K) hA hU lam).toLocalModel.toMPolyfold hne).IsTame ∧
      ∀ p, ((𝓕.sliceModel (hβ := hβ) (R := R) (K := K) hA hU lam).toLocalModel.toMPolyfold hne).degIndex p = (Finset.univ.filter fun m => p.1.1.1 m = 0).card :=
  isTame_of_coord (𝓕.sliceModel (hβ := hβ) (R := R) (K := K) hA hU lam) (fun _ _ => rfl) hne

/-! ## 4. The centre, the symmetries and the glued buildings -/

section Center

variable {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀)

/-- Two points of `nearPar v₀` with the same `r`, `a`, the same map and the same angles are equal. -/
theorem _root_.SFT.eq_of_same_of_near {𝔅 : BuildingDisks B} {x x' : (GSp δ hB N) 0} (hn : x ∈ nearPar v₀) (hn' : x' ∈ nearPar v₀) (hr : x'.1 = x.1) (ha : x'.2.1 = x.2.1)
    (h : (∀ y ∉ B.punct, mapOf δ 𝔅 L hB x'.2.2 y = mapOf δ 𝔅 L hB x.2.2 y) ∧ ∀ z z', angleOf δ 𝔅 hB x'.2.2 z z' = angleOf δ 𝔅 hB x.2.2 z z') : x' = x := by
  obtain ⟨l, hl⟩ := (same_iff hB).1 h
  have h1 : ZSp.par x'.2.2 = ZSp.par x.2.2 + l.vec := by rw [hl, ZSp.par_mk]
  have key : ∀ {a b c : ℝ} {j : ℤ}, b = a + j → |a - c| < 1 / 2 → |b - c| < 1 / 2 → j = 0 := fun {a b c j} e h2 h3 => by
    have h4 : |(j : ℝ)| < 1 := by rw [abs_lt] at h2 h3 ⊢; constructor <;> linarith
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
  have h2 : l = 0 := by
    refine Prod.ext (funext fun z => Prod.ext ?_ ?_) (funext fun z => ?_)
    · exact key (congrArg (fun m : NPar B => (m.1 z).2.2.1) h1) (hn.1 z).1 (hn'.1 z).1
    · exact key (congrArg (fun m : NPar B => (m.1 z).2.2.2) h1) (hn.1 z).2 (hn'.1 z).2
    · exact key (congrArg (fun m : NPar B => (m.2 z).2) h1) (hn.2 z) (hn'.2 z)
  have h3 : l.vec = 0 := by
    rw [h2]; simp only [Latt.vec, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.cast_zero]; rfl
  rw [h3, add_zero] at hl
  exact Prod.ext hr (Prod.ext ha (hl.trans rfl))

include h₀ in
lemma center_mem_tgtSet : v₀ ∈ tgtSet 𝓕.𝔅 L hB (range L.emb) := fun y hy => by rw [h₀.1 y hy]; exact mem_range_self _

include h₀ in
/-- **The centre lies in `𝒪`.** -/
theorem pZero_mem_model (hv : v₀ ∈ K.dom L hB) (hv' : K.kap L hB v₀ = v₀) (h0 : 𝓕.pZero N hB v₀ ∈ U) : 𝓕.pZero N hB v₀ ∈ (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).retract := by
  obtain ⟨h1, h2⟩ := tgt_center (hβ := hβ) (R := R) (𝓕.center_mem_tgtSet h₀)
  exact (𝓕.mem_model_iff hA hU).2 ⟨h0, h1, hv, h2, hv'⟩

variable (hβ R K) in
/-- The conditions on the open set `U` under which `𝒪` is invariant and the gluing is injective on `𝒪`: the points of `U` with `r ≥ 0` lie in the domains of `P` and `κ`, and the phases
and angles of `p` and `R(p)` differ from those of the centre by less than `1/2`. -/
def IsNear (v₀ : (ZSp δ hB N) 0) (U : Set ((𝓕.PSp N hB) 0)) : Prop :=
  ∀ p ∈ U, (∀ m, 0 ≤ p.1.1 m) → p.1 ∈ retVal hβ R hB K ∧ p.1 ∈ nearPar v₀ ∧ retG hβ R hB K p.1 ∈ nearPar v₀

include h₀ in
theorem eventually_isNear (hv : v₀ ∈ K.dom L hB) :
    ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), (∀ m, 0 ≤ p.1.1 m) → p.1 ∈ retVal hβ R hB K ∧ p.1 ∈ nearPar v₀ ∧ retG hβ R hB K p.1 ∈ nearPar v₀ := by
  have h1 := eventually_tgtDom (hβ := hβ) (R := R) (𝓕.center_mem_tgtSet h₀) ((isOpen_nearPar v₀).mem_nhds (mem_nearPar v₀ (x := (0, 0, v₀)) rfl))
  have h2 : ∀ᶠ x in 𝓝 ((0, 0, v₀) : (GSp δ hB N) 0), x.2.2 ∈ K.dom L hB :=
    (continuous_of_isScSmooth (isScSmooth_gV (δ := δ) (hB := hB) (N := N))).continuousAt.eventually ((K.isOpen_dom L hB).mem_nhds hv)
  have h3 : ∀ᶠ x in 𝓝 ((0, 0, v₀) : (GSp δ hB N) 0), x ∈ nearPar v₀ := (isOpen_nearPar v₀).mem_nhds (mem_nearPar v₀ rfl)
  have hc : ContinuousAt (fun p : (𝓕.PSp N hB) 0 => p.1) (𝓕.pZero N hB v₀) := continuous_fst.continuousAt
  filter_upwards [hc.eventually h1, hc.eventually h2, hc.eventually h3] with p a1 a2 a3 hr
  exact ⟨⟨(a1 hr).1, a2⟩, a3, (a1 hr).2⟩

variable [T2Space Q] (hP : ∀ f : Building.Iso (bld hB) (bld hB), f.φ.φ '' P = P)

variable (hβ R) in
include h₀ in
/-- **There are arbitrarily small open sets `U` which are invariant and satisfy these conditions.** -/
theorem exists_isNear (hv : v₀ ∈ K.dom L hB) {W : Set ((𝓕.PSp N hB) 0)} (hW : W ∈ 𝓝 (𝓕.pZero N hB v₀)) :
    ∃ U ⊆ W, IsOpen U ∧ 𝓕.pZero N hB v₀ ∈ U ∧ 𝓕.IsInvariant h₀ hP U ∧ 𝓕.IsNear hβ R K v₀ U := by
  obtain ⟨U, h1, h2, h3, h4⟩ := 𝓕.exists_invariant_nhds h₀ hP (inter_mem hW (𝓕.eventually_isNear (hβ := hβ) (R := R) (K := K) h₀ hv))
  exact ⟨U, fun p hp => (h1 hp).1, h2, h3, h4, fun p hp => (h1 hp).2⟩

variable (hKi : ∀ f : Building.Iso (bld hB) (bld hB), K.IsInv f.φ) (hL : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z')
  (hUi : 𝓕.IsInvariant h₀ hP U) (hUn : 𝓕.IsNear hβ R K v₀ U)

include hKi hL hUi hUn in
/-- **`𝒪` is invariant under the automorphisms of the building.** -/
theorem isInvariant_model : 𝓕.IsInvariant h₀ hP (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).retract := fun f p hp => by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (𝓕.mem_model_iff hA hU).1 hp
  have hr : ∀ m, 0 ≤ p.1.1 m := fun m => sub_of_relOpen (isRelOpen_tgtDom hβ 𝓕.𝔅 R hB) h2 m
  obtain ⟨θ, hθ, hpl⟩ := 𝓕.exists_pulled hP h₀ f
  set q := 𝓕.smulP h₀ f (hP f) p with hq
  have h6 : q ∈ U := hUi f p h1
  obtain ⟨k1, k2, k3⟩ := hUn q h6 hr
  have hc : CombIso f.symm.φ B B := f.symm.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have hγ : ∀ z : IfacePair B, L.γ (f.symm.φ.φ z.1.1) = L.γ z.1.1 := fun z =>
    (hL _ _ (hc.orbit z.1.1) (Option.isSome_iff_ne_none.2 fun h => (hB.orbit_none _).1 h (iface_punct z).1)).symm
  have a1 := (hpl p).tgt (hβ := hβ) (R := R) hc hθ hγ h2.1 k1.1.1
  have a2 := a1.kap (K := K) (hKi f.symm) hc (by rw [h4]; exact h3)
  have a3 : retG hβ R hB K p.1 = p.1 := (retG_eq_iff hA ⟨h2, h3⟩).2 ⟨h4, h5⟩
  have a4 : Pulled 𝓕.𝔅 L hB f.symm.φ θ (retG hβ R hB K q.1) p.1 := by
    have := a2
    rwa [show kapG L hB K (tgt hβ 𝓕.𝔅 R hB p.1) = p.1 from a3] at this
  have a5 : retG hβ R hB K q.1 = q.1 := eq_of_same_of_near k2 k3 rfl rfl (a4.pull.same (hpl p).pull)
  exact (𝓕.mem_model_iff hA hU).2 ⟨h6, k1.1, k1.2, (retG_eq_iff hA k1).1 a5⟩

include hKi hL hUi hUn in
/-- The slice `ℓ = lam` is invariant as well, for every `lam`: `ℓ(g ∗ ũ) = ℓ(ũ)`. -/
theorem isInvariant_sliceModel : 𝓕.IsInvariant h₀ hP (𝓕.sliceModel (hβ := hβ) (R := R) (K := K) hA hU lam).retract := fun f p hp => by
  obtain ⟨h1, h2⟩ := (𝓕.mem_sliceModel_iff hA hU lam).1 hp
  exact (𝓕.mem_sliceModel_iff hA hU lam).2 ⟨𝓕.isInvariant_model hA hU h₀ hP hKi hL hUi hUn f p h1, (anchorLevel_pull 𝓕.𝔅 L hB A (hKi f.symm).Υ (𝓕.smulP_isPullOf h₀ f (hP f) p)).trans h2⟩

omit [T2Space Q] in
include hUn in
/-- **The gluing is injective on `𝒪`**: two points of `𝒪` with the same `r`, `v`, the same gluing parameters, the same angles at the interfaces with `r_m = 0` and the same glued map
are equal. -/
theorem model_injective {p p' : (𝓕.PSp N hB) 0} (hp : p ∈ (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).retract) (hp' : p' ∈ (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).retract)
    {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝓕.𝔅.𝒟 c).AgreesOn (k c)) (hr : p'.1.1 = p.1.1) (hv : p'.2 = p.2) (ha : ∀ e, glPar p'.1 e = glPar p.1 e)
    (hϑ : ∀ z : IfacePair B, p.1.1 (ifaceIdx hB z) = 0 → angleOf δ 𝓕.𝔅 hB p'.1.2.2 z.1.1 z.1.2 = angleOf δ 𝓕.𝔅 hB p.1.2.2 z.1.1 z.1.2)
    (h : ∀ q ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1), q ∉ B.punct → glueAt β 𝓕.𝔅 L hk p'.1 q = glueAt β 𝓕.𝔅 L hk p.1 q) : p' = p := by
  obtain ⟨h1, h2, -, h4, -⟩ := (𝓕.mem_model_iff hA hU).1 hp
  obtain ⟨h1', h2', -, h4', -⟩ := (𝓕.mem_model_iff hA hU).1 hp'
  have n1 := (hUn p h1 fun m => sub_of_relOpen (isRelOpen_tgtDom hβ 𝓕.𝔅 R hB) h2 m).2.1
  have n2 := (hUn p' h1' fun m => sub_of_relOpen (isRelOpen_tgtDom hβ 𝓕.𝔅 R hB) h2' m).2.1
  exact Prod.ext (eq_of_glueAt_eq_of_near hβ hk n1 n2 h2.1.1 h2'.1.1 ((tgt_eq_iff hk h2.1).1 h4).1 ((tgt_eq_iff hk h2'.1).1 h4').1 hr ha hϑ h) hv

omit [T2Space Q] in
include hUn in
/-- **Points of the slice with the same glued building up to shifts of the floors are equal**, and the shifts are `0`: here the two points have the same `v` and the same gluing parameters, and
the same angles at the interfaces with `r_m = 0`, and the two glued buildings have the same floors. The parameters `r` need not be the same in advance; they are determined by the levels at
the anchors. -/
theorem sliceModel_injective {p p' : (𝓕.PSp N hB) 0} (hp : p ∈ (𝓕.sliceModel (hβ := hβ) (R := R) (K := K) hA hU lam).retract) (hp' : p' ∈ (𝓕.sliceModel (hβ := hβ) (R := R) (K := K) hA hU lam).retract)
    {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝓕.𝔅.𝒟 c).AgreesOn (k c)) (hv : p'.2 = p.2) (ha : ∀ e, glPar p'.1 e = glPar p.1 e)
    (hϑ : ∀ z : IfacePair B, p.1.1 (ifaceIdx hB z) = 0 → angleOf δ 𝓕.𝔅 hB p'.1.2.2 z.1.1 z.1.2 = angleOf δ 𝓕.𝔅 hB p.1.2.2 z.1.1 z.1.2) {c : ℕ → ℝ}
    (hf : ∀ i ≤ B.top, floorIndex p'.1.1 i = floorIndex p.1.1 i)
    (h : ∀ q ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1), q ∉ B.punct → glueAt β 𝓕.𝔅 L hk p'.1 q = tShift (c (floorIndex p.1.1 (B.floor q))) (glueAt β 𝓕.𝔅 L hk p.1 q)) :
    p' = p ∧ ∀ i ≤ B.top, c (floorIndex p.1.1 i) = 0 := by
  obtain ⟨h1, l1⟩ := (𝓕.mem_sliceModel_iff hA hU lam).1 hp
  obtain ⟨h2, l2⟩ := (𝓕.mem_sliceModel_iff hA hU lam).1 hp'
  have g1 : p.1 ∈ glueDom hB := mem_glueDom_of_tauDom ((𝓕.mem_model_iff hA hU).1 h1).2.1.1.1
  have g2 : p'.1 ∈ glueDom hB := mem_glueDom_of_tauDom ((𝓕.mem_model_iff hA hU).1 h2).2.1.1.1
  have hoff := hA.anchorsOff hB
  have h0 : ∀ m, p.1.1 m = 0 ↔ p'.1.1 m = 0 := fun m => by
    have e1 := hf m m.2.le
    have e2 := hf (m + 1) m.2
    constructor <;> intro h3 <;> by_contra h4
    · rw [floorIndex_succ_of_eq h3, floorIndex_succ_of_ne h4] at e2; omega
    · rw [floorIndex_succ_of_eq h3, floorIndex_succ_of_ne h4] at e2; omega
  have hb : ∀ i : Fin (B.top + 1), floorBottom p'.1.1 i = floorBottom p.1.1 i := fun i => by
    have hf' : ∀ j : Fin (B.top + 1), floorIndex p'.1.1 j = floorIndex p.1.1 j := fun j => hf j (Nat.lt_succ_iff.1 j.2)
    refine le_antisymm (floorBottom_le_of_eq ?_) (floorBottom_le_of_eq ?_)
    · rw [hf', hf', floorIndex_bottom]
    · rw [← hf', ← hf', floorIndex_bottom]
  have key : ∀ i : Fin (B.top + 1), gluedShift p'.1.1 i = gluedShift p.1.1 i + c (floorIndex p.1.1 i) := fun i => by
    have e1 := glueLevel_glueMap (L := L) hk hβ hoff p'.1 i
    have e2 := glueLevel_glueMap (L := L) hk hβ hoff p.1 i
    have e3 : glueLevel A 𝓕.𝔅.𝒟 (gluePar p'.1) hk (glueMap β 𝓕.𝔅 L hk p'.1) i = glueLevel A 𝓕.𝔅.𝒟 (gluePar p.1) hk (glueMap β 𝓕.𝔅 L hk p.1) i + c (floorIndex p.1.1 i) := by
      have hn : ((A.Υ i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (A.nonempty i))
      have e4 : ∀ q ∈ A.Υ i, (glueMap β 𝓕.𝔅 L hk p'.1 (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p'.1) hk q)).1 =
          (glueMap β 𝓕.𝔅 L hk p.1 (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) hk q)).1 + c (floorIndex p.1.1 i) := fun q hq => by
        have e5 := congrArg Prod.fst (h q (MultiDisks.core_subset_dom fun y _ h' => hoff i q hq q.1 y ⟨q.2, h', rfl⟩) (A.off i q hq))
        rw [A.floor i q hq] at e5
        exact e5
      rw [glueLevel, glueLevel, Finset.sum_congr rfl e4, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hn]
    rw [e1, e2, l1, l2] at e3
    linarith
  have hc : ∀ i : Fin (B.top + 1), c (floorIndex p.1.1 i) = 0 := fun i => by
    have e1 := key (floorBottom p.1.1 i)
    rw [gluedShift_bottom, ← hb, gluedShift_bottom, hb, floorIndex_bottom, zero_add] at e1
    exact e1.symm
  have hr : p'.1.1 = p.1.1 := (eq_of_gluedShift_eq (fun m => g1.2 m) (fun m => g2.2 m) h0 (funext fun i => by rw [key, hc, add_zero])).symm
  refine ⟨𝓕.model_injective hA hU hUn h1 h2 hk hr hv ha hϑ fun q hq hq' => ?_, fun i hi => hc ⟨i, Nat.lt_succ_of_le hi⟩⟩
  rw [h q hq hq', hc ⟨B.floor q, Nat.lt_succ_of_le (hB.floor_le q)⟩]
  exact Prod.ext (add_zero _) rfl

end Center

/-! ## 5. The glued buildings, and the existence -/

/-- **Over the points of `𝒪` near the centre the glued data with the structure `j(v)` are a building**, if the discs are small. -/
theorem _root_.SFT.exists_isBuilding_model [T2Space Q] [CompactSpace Q] (hB : B.IsBuilding 3 (δ.δ 0).δ) :
    ∃ V : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S, (∀ z, V z ∈ 𝓝 z) ∧
      ∀ {P F₀ : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F₀) (_ : ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z)
        {N : ℕ} (L : BaseLoops B N) (R : TargetProj L) {β : ℝ → ℝ} (hβ : IsCutoff β) {v₀ : (ZSp δ hB N) 0} (_ : IsCenter 𝓕.𝔅 L v₀),
        ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), (∀ m, 0 ≤ p.1.1 m) → ∃ hO : ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O, tgt hβ 𝓕.𝔅 R hB p.1 = p.1 →
          (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_nodal fun c => ⟨_, hO c⟩) p.1).IsBuilding 3 (δ.δ 0).δ := by
  obtain ⟨V, hV, h⟩ := exists_isBuilding_glueBuilding hB
  refine ⟨V, hV, fun {P F₀} 𝓕 h𝔅 {N} L R {β} hβ {v₀} h₀ => ?_⟩
  have h1 := h 𝓕.𝔅 h𝔅 L R hβ (v₀ := v₀) fun y hy => congrArg Prod.snd (h₀.1 y hy)
  have hc : ContinuousAt (fun p : (𝓕.PSp N hB) 0 => p.1) (𝓕.pZero N hB v₀) := continuous_fst.continuousAt
  have h2 : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O := eventually_all.2 fun c =>
    (𝓕.tendsto_famPar (hB := hB) v₀ c).eventually ((𝓕.T.F c).isOpen_O.mem_nhds (𝓕.T.F c).zero_mem)
  have h3 : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ c, PreservesOrientation (Y c) ((𝓕.S.G c).𝔡.j (p.2 c)) := eventually_all.2 fun c => by
    have h4 := eventually_preservesOrientation (X := Y c) ((𝓕.S.G c).𝔡.smooth 0 (𝓕.S.G c).𝔡.zero_mem) (𝓕.S.G c).𝔡.j_zero
    have h5 : ContinuousAt (fun p : (𝓕.PSp N hB) 0 => p.2 c) (𝓕.pZero N hB v₀) := ((continuous_apply c).comp continuous_snd).continuousAt
    exact h5.eventually h4
  filter_upwards [hc.eventually h1, h2, h3] with p a1 a2 a3 hr
  exact ⟨a2, fun ht => (a1 hr).2 ht _ a3 fun z hz => 𝓕.agrees_free (fun c => ⟨_, a2 c⟩) hz⟩

/-- A retract which preserves `r` contains points with all `r_m > 0`, arbitrarily close to each of its points `(0, 0, v₀, 0)`. -/
theorem exists_pos_mem_retract {v₀ : (ZSp δ hB N) 0} (ρ : ScRetraction (𝓕.PSp N hB) {p | ∀ m, 0 ≤ p.1.1 m}) (hρ : ∀ p, (ρ p).1.1 = p.1.1) (h : 𝓕.pZero N hB v₀ ∈ ρ.retract)
    {W : Set ((𝓕.PSp N hB) 0)} (hW : W ∈ 𝓝 (𝓕.pZero N hB v₀)) : ∃ p ∈ ρ.retract, p ∈ W ∧ ∀ m, 0 < p.1.1 m := by
  have h1 : 𝓕.pZero N hB v₀ ∈ ρ.U := ρ.retract_subset h
  have h2 : ρ (𝓕.pZero N hB v₀) = 𝓕.pZero N hB v₀ := ρ.apply_eq_self_of_mem_retract h
  have h3 : ∀ᶠ p in 𝓝[ρ.U] (𝓕.pZero N hB v₀), ρ p ∈ W := (ρ.isScSmooth.isSc1.isSc0.continuousOn_base _ h1).eventually (by rw [h2]; exact hW)
  obtain ⟨V, hV, h4⟩ := ρ.relOpen.relOpen
  have hc : Continuous fun s : ℝ => (((fun _ => s, 0, v₀), 0) : (𝓕.PSp N hB) 0) := ((continuous_pi fun _ => continuous_id).prodMk continuous_const).prodMk continuous_const
  have h5 : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), (∀ m, 0 ≤ p.1.1 m) → p ∈ ρ.U ∧ ρ p ∈ W := by
    filter_upwards [eventually_nhdsWithin_iff.1 h3, hV.mem_nhds (h4 ▸ h1 : 𝓕.pZero N hB v₀ ∈ V ∩ _).1] with p a1 a2 a3
    have a4 : p ∈ ρ.U := h4.symm ▸ ⟨a2, a3⟩
    exact ⟨a4, a1 a4⟩
  obtain ⟨s, h6, hs⟩ := (((hc.tendsto 0).eventually h5).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  obtain ⟨h7, h8⟩ := h6 fun _ => le_of_lt hs
  exact ⟨_, ρ.apply_mem_retract h7, h8, fun m => by rw [hρ]; exact hs⟩

/-- `𝒪` contains points with all `r_m > 0`, arbitrarily close to the centre. -/
theorem exists_pos_mem_model {v₀ : (ZSp δ hB N) 0} (h : 𝓕.pZero N hB v₀ ∈ (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).retract) {W : Set ((𝓕.PSp N hB) 0)} (hW : W ∈ 𝓝 (𝓕.pZero N hB v₀)) :
    ∃ p ∈ (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).retract, p ∈ W ∧ ∀ m, 0 < p.1.1 m := 𝓕.exists_pos_mem_retract _ (fun _ => rfl) h hW

/-- **The slice through the centre** also contains points with all `r_m > 0`, arbitrarily close to the centre. -/
theorem exists_pos_mem_sliceModel {v₀ : (ZSp δ hB N) 0} {lam : Fin (B.top + 1) → ℝ} (h : 𝓕.pZero N hB v₀ ∈ (𝓕.sliceModel (hβ := hβ) (R := R) (K := K) hA hU lam).retract)
    {W : Set ((𝓕.PSp N hB) 0)} (hW : W ∈ 𝓝 (𝓕.pZero N hB v₀)) :
    ∃ p ∈ (𝓕.sliceModel (hβ := hβ) (R := R) (K := K) hA hU lam).retract, p ∈ W ∧ ∀ m, 0 < p.1.1 m := 𝓕.exists_pos_mem_retract _ (fun _ => rfl) h hW

end BuildingFamily

/-- **The local model exists for every building over a closed manifold** (8.4). The building is written on a finite family of nodal surfaces, with the data of `exists_goodData`. For every
cut-off function and every neighbourhood `W` of the centre there is an open set `U ⊆ W` such that the image `𝒪` of the retraction `κ ∘ P` has the following properties:
* it contains the centre, it is invariant under the automorphisms of the building, and it contains points with all `r_m > 0`;
* it is a tame M-polyfold, and `d(p) = #{m | r_m = 0}`;
* for all `p ∈ 𝒪` the data glued with the structure `j(v)` are a building;
* two points of `𝒪` with the same `r`, `v`, gluing parameters, angles where `r_m = 0`, and glued map are equal;
* there are good data in `𝒪`. -/
theorem Building.exists_localModel [T2Space Q] [CompactSpace Q] (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) :
    ∃ (I : Type) (_ : Fintype I) (Y : I → NodalSurface 0) (e : (NodedSurface.sigma Y).Iso α.dom) (hB : (α.data.pull e).IsBuilding 3 (δ.δ 0).δ) (N : ℕ)
      (L : BaseLoops (α.data.pull e) N) (R : TargetProj L) (A : Anchors (α.data.pull e)) (P : Set (NodedSurface.sigma Y).S)
      (𝓕 : BuildingFamily (α.data.pull e) P (⋃ i, A.Υ i)) (K : Constraints 𝓕.𝔅 A L.emb R.toFun) (v₀ : (ZSp δ hB N) 0) (h₀ : IsCenter 𝓕.𝔅 L v₀)
      (hP : ∀ f : Building.Iso (bld hB) (bld hB), f.φ.φ '' P = P) (hA : AnchorsOffAll 𝓕.𝔅 A), (K.pts : Set (NodedSurface.sigma Y).S) = P ∧ (∀ f : Building.Iso (bld hB) (bld hB), K.IsInv f.φ) ∧
      ∀ (β : ℝ → ℝ) (hβ : IsCutoff β), ∀ W ∈ 𝓝 (𝓕.pZero N hB v₀), ∃ (U : Set ((𝓕.PSp N hB) 0)) (hU : IsOpen U)
        (hne : (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).retract.Nonempty), U ⊆ W ∧
        𝓕.pZero N hB v₀ ∈ (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).retract ∧
        𝓕.IsInvariant h₀ hP (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).retract ∧
        (∀ lam, 𝓕.IsInvariant h₀ hP (𝓕.sliceModel (hβ := hβ) (R := R) (K := K) hA hU lam).retract) ∧
        (∃ p ∈ (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).retract, ∀ m, 0 < p.1.1 m) ∧
        ((𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).toLocalModel.toMPolyfold hne).IsTame ∧
        (∀ p, ((𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).toLocalModel.toMPolyfold hne).degIndex p = (Finset.univ.filter fun m => p.1.1.1 m = 0).card) ∧
        (∀ p ∈ (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).retract, ∃ hO : ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O,
          (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_nodal fun c => ⟨_, hO c⟩) p.1).IsBuilding 3 (δ.δ 0).δ) ∧
        (∀ p ∈ (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).retract, ∀ p' ∈ (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).retract,
          ∀ {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝓕.𝔅.𝒟 c).AgreesOn (k c)), p'.1.1 = p.1.1 → p'.2 = p.2 → (∀ q, glPar p'.1 q = glPar p.1 q) →
          (∀ z : IfacePair (α.data.pull e), p.1.1 (ifaceIdx hB z) = 0 → angleOf δ 𝓕.𝔅 hB p'.1.2.2 z.1.1 z.1.2 = angleOf δ 𝓕.𝔅 hB p.1.2.2 z.1.1 z.1.2) →
          (∀ q ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1), q ∉ (α.data.pull e).punct → glueAt β 𝓕.𝔅 L hk p'.1 q = glueAt β 𝓕.𝔅 L hk p.1 q) → p' = p) ∧
        ∀ g : ∀ c, MovingGerm (𝓕.T.F c), Nonempty (𝓕.GoodData K β g h₀ hP (𝓕.model (hβ := hβ) (R := R) (K := K) hA hU).retract) := by
  obtain ⟨I, hI, Y, e, hB, hall⟩ := α.exists_goodData δ
  obtain ⟨V, hV, hbd⟩ := exists_isBuilding_model hB
  obtain ⟨N, L, ℛ, O₁, A, P, 𝓕, K, v₀, h₀, hP, hL, hsm, h1, ⟨r1, r2, r3, r4, r5⟩, h3, -, -, hKi, hv, hv', hgood⟩ := hall V hV
  let R : TargetProj L := ⟨ℛ, O₁, r1, r2, r3, r4, r5⟩
  have hA : AnchorsOffAll 𝓕.𝔅 A := fun i y hy x hx => 𝓕.notMem_disc hx (Or.inl (mem_iUnion.2 ⟨i, hy⟩)) (h3 i y hy).2
  refine ⟨I, hI, Y, e, hB, N, L, R, A, P, 𝓕, K, v₀, h₀, hP, hA, by rw [h1], hKi, fun β hβ W hW => ?_⟩
  obtain ⟨U, u1, u2, u3, u4, u5⟩ := 𝓕.exists_isNear hβ R (K := K) h₀ hP hv (inter_mem hW (hbd 𝓕 hsm L R hβ h₀))
  have hc := 𝓕.pZero_mem_model (hβ := hβ) (R := R) (K := K) hA u2 h₀ hv hv' u3
  have hinv := 𝓕.isInvariant_model (hβ := hβ) (R := R) (K := K) hA u2 h₀ hP hKi hL u4 u5
  obtain ⟨t1, t2⟩ := 𝓕.model_isTame (hβ := hβ) (R := R) (K := K) hA u2 ⟨_, hc⟩
  refine ⟨U, u2, ⟨_, hc⟩, fun p hp => (u1 hp).1, hc, hinv, fun lam => 𝓕.isInvariant_sliceModel (hβ := hβ) (R := R) (K := K) hA u2 lam h₀ hP hKi hL u4 u5, ?_, t1, t2, fun p hp => ?_,
    fun p hp p' hp' k hk e1 e2 e3 e4 e5 => 𝓕.model_injective hA u2 u5 hp hp' hk e1 e2 e3 e4 e5, fun g => hgood β hβ g _ hc hinv⟩
  · obtain ⟨p, a1, -, a2⟩ := 𝓕.exists_pos_mem_model hA u2 hc univ_mem
    exact ⟨p, a1, a2⟩
  · obtain ⟨a1, a2, -, a3, -⟩ := (𝓕.mem_model_iff hA u2).1 hp
    obtain ⟨b1, b2⟩ := (u1 a1).2 fun m => sub_of_relOpen (isRelOpen_tgtDom hβ 𝓕.𝔅 R hB) a2 m
    exact ⟨b1, b2 a3⟩

/-! ## 6. An example -/

open Ellipsoid in
/-- **An example**: a building of height two over the ellipsoid `S³` with an irrational parameter, with one interface pair at the double cover of an orbit. Its local model contains a point
with `r_m > 0` for all `m`; the glued building there has height one. -/
theorem exists_localModel_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (I : Type) (_ : Fintype I) (Y : I → NodalSurface 0) (B : BuildingData (ellSH hb) (NodedSurface.sigma Y)) (hB : B.IsBuilding 3 (δ.δ 0).δ) (N : ℕ)
      (L : BaseLoops B N) (R : TargetProj L) (A : Anchors B) (P F₀ : Set (NodedSurface.sigma Y).S) (𝓕 : BuildingFamily B P F₀) (K : Constraints 𝓕.𝔅 A L.emb R.toFun)
      (hA : AnchorsOffAll 𝓕.𝔅 A) (v₀ : (ZSp δ hB N) 0) (U : Set ((𝓕.PSp N hB) 0)) (hU : IsOpen U),
      B.top = 1 ∧ Nonempty (IfacePair B) ∧ 𝓕.pZero N hB v₀ ∈ (𝓕.model (hβ := Neck.isCutoff_stdCutoff) (R := R) (K := K) hA hU).retract ∧
      ∃ p ∈ (𝓕.model (hβ := Neck.isCutoff_stdCutoff) (R := R) (K := K) hA hU).retract, (∀ m, 0 < p.1.1 m) ∧ ∃ hO : ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O,
        (glueBuilding Neck.stdCutoff 𝓕.𝔅 L (𝓕.agrees_nodal fun c => ⟨_, hO c⟩) p.1).IsBuilding 3 (δ.δ 0).δ ∧
        (glueBuilding Neck.stdCutoff 𝓕.𝔅 L (𝓕.agrees_nodal fun c => ⟨_, hO c⟩) p.1).top = 0 := by
  obtain ⟨δ, α, z, z', -, -, htop, hi, -⟩ := exists_building_transversal hb hirr
  obtain ⟨I, hI, Y, e, hB, N, L, R, A, P, 𝓕, K, v₀, h₀, hP, hA, -, -, hall⟩ := α.exists_localModel δ
  obtain ⟨U, hU, -, -, h1, -, -, ⟨p, hp, hr⟩, -, -, h2, -⟩ := hall Neck.stdCutoff Neck.isCutoff_stdCutoff univ univ_mem
  obtain ⟨x, rfl⟩ := e.surjective z
  obtain ⟨x', rfl⟩ := e.surjective z'
  obtain ⟨hO, h3⟩ := h2 p hp
  refine ⟨δ, I, hI, Y, _, hB, N, L, R, A, P, _, 𝓕, K, hA, v₀, U, hU, htop, ⟨⟨(x, x'), (α.data.isIface_pull e x x').2 hi⟩⟩, h1, p, hp, hr, hO, h3, ?_⟩
  change floorIndex p.1.1 (α.data.pull e).top = 0
  refine (floorIndex_last (n := (α.data.pull e).top) (r := p.1.1)).trans ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun m _ => (hr m).ne'

end SFT
