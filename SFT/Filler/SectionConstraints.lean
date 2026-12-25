import SFT.Filler.SectionMap
import SFT.Filler.SectionSlice
import SFT.Building.ConstraintsExist
import SFT.Building.ConstraintsRetraction

/-!
# The constraints in the coordinates by sections

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorem 3.20.

The local model of the space of stable buildings is cut out of the space of maps by the slice `ℓ(ũ) = ℓ(ũ₀)`, `ℓ_i` the averages of the `ℝ`-component over the anchors `Υ_i`, and by the constraints at the additional
points `z`: `u(z) ∈ H_z`, for the second kind also `a(z) - ℓ_i(ũ) = ā_z`. In the coordinates `Θ(n, h)` these are linear conditions on `h`, if the charts `κ_z` at the points `z` are taken so that `H_z` is linear in them
(`Transversal.exists_chart`).

* **`SecMap.anchorLevel_fwd`**: `ℓ_i(Θ(n, h)) = ℓ_i(ũ₀) + ℓ_i(h)`.
* `conMap`: the linear map `h ↦ (ℓ_i(h_ℝ), Dh_z(u(z)) h_Q(z), h_ℝ(z))` with values in a finite-dimensional space, the last component for the constraints of the second kind.
* **`SecMap.eventually_constraints`**: for `(n, h)` near `(n₀, 0)`, the map `Θ(n, h)` is in the slice and satisfies the constraints if and only if `conMap h = 0`.
* **`exists_goodChart`**: charts at the points `z` for which this holds.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {v₀ : (ZSp δ hB N) 0}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Finset (NodedSurface.sigma Y).S}
  {κ : (NodedSurface.sigma Y).S → OpenPartialHomeomorph Q F}
  {𝒜 : Ambient J (emC L)} {h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u}

lemma emC_embedding (L : BaseLoops B N) (hΦ : IsProperEmbedding E (emC L)) : Injective L.emb := fun _ _ hq => hΦ.injective (congrArg (crdN N) hq)

/-! ## 1. The linear conditions -/

/-- The average of the `ℝ`-component of the section over the anchors `Υ_i`. -/
def meanL (𝒜 : Ambient J (emC L)) (h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u) (A : Anchors B) (i : Fin (B.top + 1)) : (SecSp 𝒜 h) 0 →L[ℝ] ℝ :=
  ((A.Υ i).card : ℝ)⁻¹ • ∑ x ∈ A.Υ i, (ContinuousLinearMap.fst ℝ ℝ (Fin N → ℝ)).comp (SecSp.valL 𝒜 h x)

lemma meanL_apply (A : Anchors B) (i : Fin (B.top + 1)) (p : (SecSp 𝒜 h) 0) : meanL 𝒜 h A i p = ((A.Υ i).card : ℝ)⁻¹ * ∑ x ∈ A.Υ i, (SecSp.val p x).1 := by
  simp [meanL]

/-- The equation of `H_z` as a linear map of the ambient space. -/
def trL (hΦ : IsProperEmbedding E (emC L)) {d : ℕ} (T : Transversal E Q d) (q : Q) : (Fin N → ℝ) →L[ℝ] RN d := (exists_transLin hΦ T q).choose

lemma trL_tan (hΦ : IsProperEmbedding E (emC L)) {d : ℕ} (T : Transversal E Q d) (q : Q) (v : E) : trL hΦ T q (tanMap E (emC L) q v) = T.der q v := (exists_transLin hΦ T q).choose_spec v

variable {A : Anchors B} {ℛ : RN N → RN N}

/-- **The linear conditions**: the averages over the anchors, `Dh_z(u(z)) h_Q(z)`, and `h_ℝ(z)` for the constraints of the second kind. -/
def conMap (𝒜 : Ambient J (emC L)) (h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u) (K : Constraints 𝔅 A L.emb ℛ) :
    (SecSp 𝒜 h) 0 →L[ℝ] (Fin (B.top + 1) → ℝ) × ((z : K.pts) → RN (K.type z).d × ℝ) :=
  (ContinuousLinearMap.pi fun i => meanL 𝒜 h A i).prod (ContinuousLinearMap.pi fun z =>
    (((trL 𝒜.emb (K.type z).H (B.u z)).comp (ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ))).prod
      ((if (K.type z).lev.isSome then (1 : ℝ) else 0) • ContinuousLinearMap.fst ℝ ℝ (Fin N → ℝ))).comp (SecSp.valL 𝒜 h z))

theorem conMap_eq_zero_iff (K : Constraints 𝔅 A L.emb ℛ) (p : (SecSp 𝒜 h) 0) : conMap 𝒜 h K p = 0 ↔ (∀ i, meanL 𝒜 h A i p = 0) ∧
    ∀ z ∈ K.pts, trL 𝒜.emb (K.type z).H (B.u z) (SecSp.val p z).2 = 0 ∧ ∀ r, (K.type z).lev = some r → (SecSp.val p z).1 = 0 := by
  rw [Prod.ext_iff, funext_iff, funext_iff]
  refine and_congr Iff.rfl ?_
  rw [Subtype.forall]
  refine forall₂_congr fun z hz => ?_
  rw [Prod.ext_iff]
  refine and_congr Iff.rfl ?_
  change (if (K.type z).lev.isSome then (1 : ℝ) else 0) * (SecSp.val p z).1 = 0 ↔ _
  rcases hl : (K.type z).lev with _ | r
  · simp
  · simp

/-! ## 2. The conditions for `Θ(n, h)` -/

/-- The points at which the constraints are given are off the discs and are no punctures. -/
lemma _root_.SFT.Constraints.off_disc (K : Constraints 𝔅 A L.emb ℛ) {z : (NodedSurface.sigma Y).S} (hz : z ∈ K.pts) {x : (NodedSurface.sigma Y).S} (hx : x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) :
    z ∉ (𝔅.chart x).symm '' closedBall 0 1 := fun hc =>
  disjoint_left.1 (K.core z hz x hx) (subset_tsupport _ (by rw [mem_support, K.one z hz]; exact one_ne_zero)) hc

lemma _root_.SFT.Constraints.off_punct (K : Constraints 𝔅 A L.emb ℛ) {z : (NodedSurface.sigma Y).S} (hz : z ∈ K.pts) : z ∉ B.punct := fun hc =>
  K.off_disc hz (Or.inl hc) (𝔅.mem_disc (Or.inl hc))

namespace SecMap

variable [Fintype (FreePunct B)] {S : SectionChart E (endSystem δ hB) P (emC L) B.u κ} {D : ParField 𝔅 S v₀} (M : SecMap D 𝒜 h)

/-- Off the discs `Θ(n, h) = e(h)`. -/
theorem mapOf_fwd_off (p : (SecSp 𝒜 h) 0) (hp : SecSp.par p ∈ M.O) {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) (hy' : ∀ x ∈ B.punct, y ∉ (𝔅.chart x).symm '' closedBall 0 1) :
    mapOf δ 𝔅 L hB (M.fwd p) y = cvT N (S.map B.a y (SecSp.val p y)) := by
  rw [M.mapOf_fwd p hp y hy, D.fld_off 𝒜 _ fun e => hy' _ e.pt_mem, zero_add]

/-- **`ℓ_i(Θ(n, h)) = ℓ_i(ũ₀) + ℓ_i(h)`.** -/
theorem anchorLevel_fwd (h₀ : IsCenter 𝔅 L v₀) (hA : AnchorsOffAll 𝔅 A) (p : (SecSp 𝒜 h) 0) (hp : SecSp.par p ∈ M.O) (i : Fin (B.top + 1)) :
    anchorLevel 𝔅 L hB A (M.fwd p) i = anchorLevel 𝔅 L hB A v₀ i + meanL 𝒜 h A i p := by
  rw [anchorLevel, anchorLevel, meanL_apply, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun x hx => ?_)
  rw [M.mapOf_fwd_off p hp (A.off i x hx) fun y hy => hA i x hx y (Or.inl hy), h₀.1 x (A.off i x hx)]
  rfl

/-- **The slice and the constraints are linear conditions on `h`**, for `(n, h)` near the centre. -/
theorem eventually_constraints (h₀ : IsCenter 𝔅 L v₀) (hA : AnchorsOffAll 𝔅 A) (K : Constraints 𝔅 A L.emb ℛ) (hK : ∀ z ∈ K.pts, ConstraintAt A hB (K.type z) z)
    (hP : ∀ z ∈ K.pts, z ∈ P ∧ IsDiffeoChart E (κ z) ∧ (κ z).source ⊆ (K.type z).H.dom ∧ ∃ l : F →L[ℝ] RN (K.type z).d, ∀ q ∈ (κ z).source, (K.type z).H.h q = l (κ z q)) :
    ∀ᶠ p in 𝓝 (SecSp.cen 𝒜 h v₀), (anchorLevel 𝔅 L hB A (M.fwd p) = anchorLevel 𝔅 L hB A v₀ ∧ K.Sat L hB (M.fwd p)) ↔ conMap 𝒜 h K p = 0 := by
  have hφ : Injective L.emb := emC_embedding L 𝒜.emb
  have hO : ∀ᶠ p in 𝓝 (SecSp.cen 𝒜 h v₀), SecSp.par p ∈ M.O := (M.eventually_sum one_pos).mono fun p hp => hp.1
  have hz0 : ∀ z ∈ K.pts, (K.type z).H.h (B.u z) = 0 := fun z hz => by rw [← (hK z hz).center]; exact (K.type z).H.h_center
  have h1 : ∀ᶠ p in 𝓝 (SecSp.cen 𝒜 h v₀), ∀ z ∈ K.pts, (mapOf δ 𝔅 L hB (M.fwd p) z).2 ∈ (K.type z).C.ψ.source := by
    refine (Filter.eventually_all_finset _).2 fun z hz => ?_
    have hzp := K.off_punct hz
    have h2 : ∀ᶠ v in 𝓝 v₀, (mapOf δ 𝔅 L hB v z).2 ∈ (K.type z).C.ψ.source := by
      have hc : ContinuousAt (fun v : (ZSp δ hB N) 0 => (mapOf δ 𝔅 L hB v z).2) v₀ :=
        continuous_snd.continuousAt.comp (ContinuousAt.comp (f := fun v : (ZSp δ hB N) 0 => (v, z)) (g := fun q : (ZSp δ hB N) 0 × (NodedSurface.sigma Y).S => mapOf δ 𝔅 L hB q.1 q.2)
          (continuousAt_mapOf 𝔅 (L := L) hB hzp v₀) (Continuous.prodMk_left z).continuousAt)
      refine hc.eventually_mem ((K.type z).C.ψ.open_source.mem_nhds ?_)
      rw [h₀.1 z hzp, ← (hK z hz).center]
      exact (K.type z).C.center
    have h3 := M.continuousAt_fwd
    rw [ContinuousAt, M.fwd_cen h₀] at h3
    exact h3.eventually h2
  have h2 : ∀ᶠ p in 𝓝 (SecSp.cen 𝒜 h v₀), ∀ z ∈ K.pts, ((mapOf δ 𝔅 L hB (M.fwd p) z).2 ∈ L.emb '' (K.type z).H.carrier ↔ trL 𝒜.emb (K.type z).H (B.u z) (SecSp.val p z).2 = 0) := by
    refine (Filter.eventually_all_finset _).2 fun z hz => ?_
    obtain ⟨hzP, hκ, hd, l, hl⟩ := hP z hz
    have hzp := K.off_punct hz
    obtain ⟨ρ, hρ, h3⟩ := S.mem_carrier_iff (a := B.a) 𝒜.emb.injective hzP hzp hκ (K.type z).H (hz0 z hz) hl hd
    filter_upwards [hO, SecSp.eventually_val (𝒜 := 𝒜) (h := h) (v₀ := v₀) hρ] with p hp hpv
    obtain ⟨v, hv⟩ := SecSp.val_tan p z
    have h4 : SecSp.val p z = ((SecSp.val p z).1, tanMap E (emC L) (B.u z) v) := Prod.ext rfl hv
    have h5 : ‖tanMap E (emC L) (B.u z) v‖ < ρ := by rw [← hv]; exact (norm_snd_le _).trans_lt (hpv z)
    rw [hv, trL_tan, ← h3 (SecSp.val p z).1 v h5, ← h4, M.mapOf_fwd_off p hp hzp fun x hx => K.off_disc hz (Or.inl hx), cvT_apply]
    constructor
    · rintro ⟨q, hq, h6⟩
      exact ⟨q, hq, by rw [emC, h6]; exact (crdN N).apply_symm_apply _⟩
    · rintro ⟨q, hq, h6⟩
      exact ⟨q, hq, by rw [← h6]; exact ((crdN N).symm_apply_apply _).symm⟩
  filter_upwards [hO, h1, h2, M.eventually_mem_tgtSet] with p hp h3 h4 h5
  have h6 : anchorLevel 𝔅 L hB A (M.fwd p) = anchorLevel 𝔅 L hB A v₀ ↔ ∀ i, meanL 𝒜 h A i p = 0 := by
    rw [funext_iff]
    exact forall_congr' fun i => by rw [M.anchorLevel_fwd h₀ hA p hp i, add_eq_left]
  rw [conMap_eq_zero_iff, h6, and_congr_right_iff]
  intro h7
  have h8 := h6.2 h7
  rw [K.sat_iff hφ h3 fun z hz => h5 z (K.off_punct hz), h8]
  refine forall₂_congr fun z hz => and_congr (h4 z hz) (forall₂_congr fun r hr => ?_)
  have h9 := ((hK z hz).second r hr).2.1
  rw [M.mapOf_fwd_off p hp (K.off_punct hz) fun x hx => K.off_disc hz (Or.inl hx), anchorLevel_center h₀]
  change B.a z + (SecSp.val p z).1 - _ = r ↔ _
  constructor <;> intro h10 <;> linarith

end SecMap

/-- **Charts at the additional points in which the submanifolds `H_z` are linear.** -/
theorem exists_goodChart {ι' : Type} [Fintype ι'] (hι : Fintype.card ι' = finrank ℝ E) (K : Constraints 𝔅 A L.emb ℛ) (hK : ∀ z ∈ K.pts, ConstraintAt A hB (K.type z) z) :
    ∃ ψ : (NodedSurface.sigma Y).S → OpenPartialHomeomorph Q (ι' → ℝ), ∀ z ∈ K.pts, IsDiffeoChart E (ψ z) ∧ B.u z ∈ (ψ z).source ∧ (ψ z).source ⊆ (K.type z).H.dom ∧
      ∃ l : (ι' → ℝ) →L[ℝ] RN (K.type z).d, ∀ q ∈ (ψ z).source, (K.type z).H.h q = l (ψ z q) := by
  choose ψ l h1 h2 h3 h4 using fun z => (K.type z).H.exists_chart hι
  exact ⟨ψ, fun z hz => ⟨h1 z, (hK z hz).center ▸ h2 z, h3 z, l z, h4 z⟩⟩

end SFT.Filler
