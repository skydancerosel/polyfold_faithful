import SFT.Building.RestrictMaps
import SFT.Building.FormAction
import SFT.Building.GluedFibre

/-!
# The restriction of the forms to a part of a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 14, §18.3.

Let the building `C` lie in `B` by the embedding `e` of its domain.

* `EmbCompat.comp_form_mem`: `ξ ↦ ξ ∘ Te` carries forms on the surface of `B` to forms on the surface of `C`, on every level;
* **`BuildingData.IsRestr.resF`**: this map as an sc-operator between the spaces of forms before gluing. It has no parameters: `ev_resF`, `(resF ξ)(y) = ξ(e y) ∘ T_y e`;
* **`BuildingData.IsRestr.hatRho_resF`**: the hat retractions commute with the restriction, `ρ_{a'} (ξ ∘ Te) = (ρ_a ξ) ∘ Te`, if the discs of `C` are those of `B`, and no pair of `B` with exactly one point in `C` is glued.

There is no hypothesis on the number of floors of `C`, and `C` may contain trivial cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glLength)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

/-! ## 1. Composition with an embedding -/

namespace NodedSurface.IsEmb

variable {X Y : NodedSurface} {ι : Y.S → X.S} (h : NodedSurface.IsEmb (X := X) (Y := Y) ι)
include h

/-- A coordinate pushed forward, with its polar coordinates and its vector fields. -/
theorem exists_push_coord {y₀ : Y.S} {φ : OpenPartialHomeomorph Y.S ℂ} (hφ : Y.IsHolChart φ y₀) :
    ∃ φ' : OpenPartialHomeomorph X.S ℂ, X.IsHolChart φ' (ι y₀) ∧ (∀ w, φ'.symm w = ι (φ.symm w)) ∧ (∀ z, φ' (ι z) = φ z) ∧ φ'.target = φ.target ∧ (∀ p, X.polar φ' p = ι (Y.polar φ p)) ∧ (∀ y ∈ φ.source, ι y ∈ φ'.source) ∧
      ∀ y ∈ φ.source, (∀ c, tm Y X ι y (Y.vec φ y c) = X.vec φ' (ι y) c) ∧ tm Y X ι y (Y.ds φ y) = X.ds φ' (ι y) := by
  obtain ⟨φ', h1, h2, h3, h4⟩ := h.exists_push hφ
  have hsrc : ∀ y ∈ φ.source, ι y ∈ φ'.source := fun y hy => by
    have h5 := φ'.map_target (h3 ▸ φ.map_source hy : φ y ∈ φ'.target)
    rwa [h4, φ.left_inv hy] at h5
  have hvec : ∀ y ∈ φ.source, ∀ c, tm Y X ι y (Y.vec φ y c) = X.vec φ' (ι y) c := fun y hy c => by
    have h5 := (h.mdiff (φ.symm (φ y))).hasMFDerivAt.comp (φ y) (hφ.hasMFDerivAt_symm hy)
    have h6 : ι ∘ φ.symm = φ'.symm := funext fun w => (h4 w).symm
    rw [h6] at h5
    have h7 := h5.mfderiv
    rw [φ.left_inv hy] at h7
    have h8 : X.vec φ' (ι y) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ'.symm (φ y) := by rw [vec, ← h2 y]
    rw [h8, h7]; rfl
  refine ⟨φ', h1, h4, fun z => (h2 z).symm, h3, fun p => h4 _, hsrc, fun y hy => ⟨hvec y hy, ?_⟩⟩
  rw [ds, ds, hvec y hy, h2 y]

/-- The class `H^k_loc` under the embedding. -/
theorem hloc_comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : X.S → F} {y : Y.S} (hf : SobInvHloc k f (ι y)) : SobInvHloc k (fun z => f (ι z)) y := by
  obtain ⟨φ, hφ⟩ := Y.exists_isHolChart y
  obtain ⟨φ', h1, h2, h3, -⟩ := h.exists_push_coord hφ
  rw [NodedSurface.hloc_iff_chart hφ hφ.1]
  rw [NodedSurface.hloc_iff_chart h1 h1.1, h3] at hf
  exact SobInvAt.congr hf (Eventually.of_forall fun w => congrArg f (h2 w))

end NodedSurface.IsEmb

namespace EndSystem.EmbCompat

variable {X Y : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ℓ : ℕ} {m : ℕ} {ι : Y.S → X.S} {W' : EndSystem Y} {W : EndSystem X} (h : EmbCompat ι W' W)
  {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v)
include h

/-- **`ξ ↦ ξ ∘ Tι`** on forms. -/
theorem comp_form_mem {η : X.S → E2 →L[ℝ] F} (hη : η ∈ (EndBundle.const W J₀ hJ).forms ℓ m) : (fun y => (η (ι y)).comp (tm Y X ι y)) ∈ (EndBundle.const W' J₀ hJ).forms ℓ m := by
  refine ⟨⟨fun y hy v => ?_, fun y hy => ?_⟩, fun y hy => ?_, fun y hy => ?_⟩
  · change η (ι y) (tm Y X ι y (Y.j.J y v)) = -J₀ (η (ι y) (tm Y X ι y v))
    rw [h.emb.holo]
    exact hη.1.anti _ (fun h' => hy (h.pts y h')) _
  · rw [hη.1.zero _ (h.mem_pts hy), ContinuousLinearMap.zero_comp]
  · obtain ⟨φ, hφ⟩ := Y.exists_isHolChart y
    obtain ⟨φ', h1, h2, h3, -, h4, h5, h6⟩ := h.emb.exists_push_coord hφ
    refine ⟨φ, hφ, ?_⟩
    rw [h.w m y hy]
    obtain ⟨s, h7⟩ := hφ.exists_polar_mem (U := univ) univ_mem
    refine (EndBundle.forms_end hη (h.mem_pts hy) h1).congr (s₁ := s) fun p hp => ?_
    have h8 : Y.polar φ p ∈ φ.source := φ.map_target (h7 p hp).1
    rw [h4, ← (h6 _ h8).2]; rfl
  · obtain ⟨φ, hφ⟩ := Y.exists_isHolChart y
    obtain ⟨φ', h1, h2, h3, -, h4, h5, h6⟩ := h.emb.exists_push_coord hφ
    refine ⟨φ, hφ, NodedSurface.hloc_congr (h.emb.hloc_comp (EndBundle.forms_hloc hη (fun h' => hy (h.pts y h')) h1 h1.1 (c := fun _ => 1) (Eventually.of_forall fun _ => contMDiffAt_const))) ?_⟩
    filter_upwards [φ.open_source.mem_nhds hφ.1] with z hz
    rw [ContinuousLinearMap.comp_apply, (h6 z hz).1]

/-- **The restriction of forms** is an sc-operator. -/
theorem exists_formOp (hℓ : 2 ≤ ℓ) : ∃ T : ScOperator ((EndBundle.const W J₀ hJ).sp ℓ hℓ) ((EndBundle.const W' J₀ hJ).sp ℓ hℓ),
    ∀ m v y, (EndBundle.const W' J₀ hJ).ev hℓ m y (T m v) = ((EndBundle.const W J₀ hJ).ev hℓ m (ι y) v).comp (tm Y X ι y) := by
  obtain ⟨T, hT⟩ := (EndBundle.const W' J₀ hJ).exists_opForm (hℓ := hℓ) (E := (EndBundle.const W J₀ hJ).sp ℓ hℓ)
    (fun y => ((ContinuousLinearMap.compL ℝ E2 E2 F).flip (tm Y X ι y)).comp ((EndBundle.const W J₀ hJ).ev hℓ 0 (ι y))) fun m v => by
      have h1 := h.comp_form_mem hJ (EndBundle.ev_mem_forms (EndBundle.const W J₀ hJ) v)
      refine Eq.mpr (congrArg (· ∈ _) (funext fun y => ?_)) h1
      exact congrArg (fun T : E2 →L[ℝ] F => T.comp (tm Y X ι y)) (EndBundle.ev_base _ v _)
  exact ⟨T, fun m v y => (hT m v y).trans (congrArg (fun T : E2 →L[ℝ] F => T.comp (tm Y X ι y)) (EndBundle.ev_base _ v _))⟩

end EndSystem.EmbCompat

/-! ## 2. The restriction for buildings -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

variable {I I' : Type} [Finite I] [Finite I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')}
  {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} {N : ℕ}

namespace BuildingData.IsRestr

variable (hR : C.IsRestr B e) (hC : C.IsBuilding 3 (δ.δ 0).δ) (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-- **The restriction of the forms** `ξ ↦ ξ ∘ Te`. -/
def resF (N : ℕ) : ScOperator (formSc N δ hB) (formSc N δ hC) := ((hR.embCompat hC hB).exists_formOp mulI_mulI le_rfl).choose

theorem ev_resF (m : ℕ) (ξ : (formSc N δ hB) m) (y : (NodedSurface.sigma Y').S) : evF m y (hR.resF hC hB N m ξ) = (evF m (e y) ξ).comp (tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e y) :=
  ((hR.embCompat hC hB).exists_formOp mulI_mulI le_rfl).choose_spec m ξ y

/-! ## 3. The necks -/

section Necks

variable {hC hB} {𝔅' : BuildingDisks C} {𝔅 : BuildingDisks B} (hD : DiscRestr 𝔅' 𝔅 e) (hN : ∀ y y', s(e y, e y') ∈ (NodedSurface.sigma Y).nodes ↔ s(y, y') ∈ (NodedSurface.sigma Y').nodes)

/-- The nodal pair of `B` given by a nodal pair of `C`. -/
def mapPair (i : (NodedSurface.sigma Y').nodes) : (NodedSurface.sigma Y).nodes := ⟨Sym2.map e i.1, by
  obtain ⟨⟨u, v⟩, h⟩ := i
  exact (hN u v).2 h⟩

/-- The points of the pair, in one of the two orders. -/
theorem pt_mapPair (i : (NodedSurface.sigma Y').nodes) (b : Bool) : ∃ b', (𝔅.necks hB).pt (mapPair hN i, b') = e ((𝔅'.necks hC).pt (i, b)) ∧ (𝔅.necks hB).pt (mapPair hN i, !b') = e ((𝔅'.necks hC).pt (i, !b)) := by
  have h1 : (mapPair hN i).1 = s(e ((𝔅'.necks hC).pt (i, true)), e ((𝔅'.necks hC).pt (i, false))) := by
    change Sym2.map e i.1 = _
    rw [necks_pair hC 𝔅' i, Sym2.map_mk]
  rcases Sym2.eq_iff.1 ((necks_pair hB 𝔅 (mapPair hN i)).symm.trans h1) with h | h
  · refine ⟨b, ?_⟩
    cases b
    exacts [⟨h.2, h.1⟩, ⟨h.1, h.2⟩]
  · refine ⟨!b, ?_⟩
    cases b
    exacts [⟨h.1, h.2⟩, ⟨h.2, h.1⟩]

include hD

/-- `e` in polar coordinates on the necks. -/
theorem polar_restr {q : (NodedSurface.sigma Y').nodes × Bool} {q' : (NodedSurface.sigma Y).nodes × Bool} (hq : (𝔅.necks hB).pt q' = e ((𝔅'.necks hC).pt q)) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    e ((NodedSurface.sigma Y').polar ((𝔅'.necks hC).φ q) (s, t)) = (NodedSurface.sigma Y).polar ((𝔅.necks hB).φ q') (s, t) := by
  rw [necks_φ, necks_φ, hq]
  exact hD _ (Or.inr (nodePt_nodal hC q)) _ (by rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_one_iff]; nlinarith [Real.pi_pos])

include hR in
/-- **`e` preserves the vector fields `∂_s` on the necks.** -/
theorem ds_restr {q : (NodedSurface.sigma Y').nodes × Bool} {q' : (NodedSurface.sigma Y).nodes × Bool} (hq : (𝔅.necks hB).pt q' = e ((𝔅'.necks hC).pt q)) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e ((NodedSurface.sigma Y').polar ((𝔅'.necks hC).φ q) (s, t)) ((NodedSurface.sigma Y').ds ((𝔅'.necks hC).φ q) ((NodedSurface.sigma Y').polar ((𝔅'.necks hC).φ q) (s, t))) =
      (NodedSurface.sigma Y).ds ((𝔅.necks hB).φ q') ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ q') (s, t)) := by
  have h1 := Necks.hasMFDerivAt_polar (N := 𝔅'.necks hC) (X' := NodedSurface.sigma Y) (π := e) q hs (t := t) (hR.emb.mdiff _)
  have h2 := Necks.hasMFDerivAt_polar (N := 𝔅.necks hB) (X' := NodedSurface.sigma Y) (π := id) q' hs (t := t) mdifferentiableAt_id
  have h3 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun u : ℝ => e ((NodedSurface.sigma Y').polar ((𝔅'.necks hC).φ q) (u, t))) (Ici 0) s _ :=
    h2.hasMFDerivWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun u hu => polar_restr hD hq hu t) (polar_restr hD hq hs t)
  have h4 := (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Ici (0 : ℝ) s hs)).eq h1.hasMFDerivWithinAt h3
  have h5 := DFunLike.congr_fun h4 (1 : ℝ)
  have h6 : ∀ a b : E2, ContinuousLinearMap.toSpanSingleton ℝ a (1 : ℝ) = ContinuousLinearMap.toSpanSingleton ℝ b (1 : ℝ) → a = b := fun a b h => by simpa using h
  refine (h6 _ _ h5).trans ?_
  exact congrArg (fun T : E2 →L[ℝ] E2 => T _) (mfderiv_id (I := 𝓘(ℝ, E2)) (M := (NodedSurface.sigma Y).S))

/-- **The values of the restriction on the necks.** -/
theorem neckVal_resF {q : (NodedSurface.sigma Y').nodes × Bool} {q' : (NodedSurface.sigma Y).nodes × Bool} (hq : (𝔅.necks hB).pt q' = e ((𝔅'.necks hC).pt q)) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (m : ℕ) (ξ : (formSc N δ hB) m) :
    (𝔅'.necks hC).neckVal q (fun y => evF m y (hR.resF hC hB N m ξ)) (s, t) = (𝔅.necks hB).neckVal q' (fun y => evF m y ξ) (s, t) := by
  change evF m _ (hR.resF hC hB N m ξ) ((NodedSurface.sigma Y').ds _ _) = evF m _ ξ ((NodedSurface.sigma Y).ds _ _)
  rw [hR.ev_resF, ContinuousLinearMap.comp_apply, hR.ds_restr hD hq hs t, polar_restr hD hq hs t]

variable {a' : (NodedSurface.sigma Y').nodes → ℂ} {a : (NodedSurface.sigma Y).nodes → ℂ} (ha : a ∈ polydisc (NodedSurface.sigma Y).nodes) (ha' : a' ∈ polydisc (NodedSurface.sigma Y').nodes) (haa : ∀ i, a (mapPair hN i) = a' i)
  (hcl : ∀ i : (NodedSurface.sigma Y).nodes, a i ≠ 0 → ∀ y, e y ∈ i.1 → ∃ y', s(e y, e y') = i.1)
include hR haa hcl

omit haa in
/-- A point of `C` in a glued disc of `B` is in the corresponding disc of `C`, with the same coordinates. -/
theorem exists_polar_restr {y : (NodedSurface.sigma Y').S} {i : (NodedSurface.sigma Y).nodes} (h0 : a i ≠ 0) {b : Bool} (hb : e y ∈ (𝔅.necks hB).disc (i, b)) (hy : y ∉ (endSystem δ hC).pts) :
    ∃ (i' : (NodedSurface.sigma Y').nodes) (b' : Bool) (s t : ℝ), mapPair hN i' = i ∧ 0 ≤ s ∧ y = (NodedSurface.sigma Y').polar ((𝔅'.necks hC).φ (i', b')) (s, t) ∧ e y = (NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, b)) (s, t) := by
  have h2 : IsPreconnected ((𝔅.necks hB).disc (i, b)) := (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (((𝔅.necks hB).φ (i, b)).continuousOn_symm.mono ((𝔅.necks hB).disk (i, b)).target)
  have h3 : (𝔅.necks hB).pt (i, b) ∈ (𝔅.necks hB).disc (i, b) := ⟨0, mem_closedBall_self zero_le_one, by
    have h4 := ((𝔅.necks hB).φ (i, b)).left_inv ((𝔅.necks hB).disk (i, b)).hol.1
    rwa [((𝔅.necks hB).disk (i, b)).hol.2.1] at h4⟩
  obtain ⟨y₀, hy₀⟩ := h2.subset_isClopen hR.emb.isClopen_range ⟨_, hb, y, rfl⟩ h3
  have h4 : e y₀ ∈ i.1 := by
    rw [necks_pair hB 𝔅 i, hy₀]
    cases b
    exacts [Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _]
  obtain ⟨y₁, h5⟩ := hcl i h0 y₀ h4
  have h6 : s(y₀, y₁) ∈ (NodedSurface.sigma Y').nodes := (hN _ _).1 (h5 ▸ i.2)
  obtain rfl : mapPair hN ⟨s(y₀, y₁), h6⟩ = i := Subtype.ext h5
  obtain ⟨b', hb'⟩ : ∃ b', (𝔅'.necks hC).pt (⟨s(y₀, y₁), h6⟩, b') = y₀ := by
    have h7 : y₀ ∈ s((𝔅'.necks hC).pt (⟨s(y₀, y₁), h6⟩, true), (𝔅'.necks hC).pt (⟨s(y₀, y₁), h6⟩, false)) := by
      rw [← necks_pair hC 𝔅' ⟨s(y₀, y₁), h6⟩]; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 h7 with h7 | h7
    exacts [⟨true, h7.symm⟩, ⟨false, h7.symm⟩]
  have hq : (𝔅.necks hB).pt (mapPair hN ⟨s(y₀, y₁), h6⟩, b) = e ((𝔅'.necks hC).pt (⟨s(y₀, y₁), h6⟩, b')) := by rw [hb', hy₀]
  have hne : e y ≠ (𝔅.necks hB).pt (mapPair hN ⟨s(y₀, y₁), h6⟩, b) := by
    rw [hq]
    intro h8
    exact hy (hR.emb.injective h8 ▸ (𝔅'.necks hC).mem _)
  obtain ⟨⟨s, t⟩, hs, h8⟩ := (𝔅.necks hB).exists_polar hb hne
  exact ⟨_, b', s, t, rfl, hs, hR.emb.injective (h8.symm.trans (polar_restr hD hq hs t).symm), h8.symm⟩

theorem mem_active_of_restr {y : (NodedSurface.sigma Y').S} (h : e y ∈ (𝔅.necks hB).active a) (hy : y ∉ (endSystem δ hC).pts) : y ∈ (𝔅'.necks hC).active a' := by
  obtain ⟨i, h0, h1⟩ := mem_iUnion₂.1 h
  obtain ⟨b, hb⟩ : ∃ b, e y ∈ (𝔅.necks hB).disc (i, b) := h1.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  obtain ⟨i', b', s, t, rfl, hs, rfl, -⟩ := hR.exists_polar_restr hD hN hcl h0 hb hy
  refine mem_iUnion₂.2 ⟨i', by rwa [← haa], ?_⟩
  have h9 : (NodedSurface.sigma Y').polar ((𝔅'.necks hC).φ (i', b')) (s, t) ∈ (𝔅'.necks hC).disc (i', b') := SFT.polar_mem_disc _ hs
  cases b'
  exacts [Or.inr h9, Or.inl h9]

include ha ha' in
/-- The points with `s < R/2 + 1` correspond. -/
theorem mem_mid_of_restr {y : (NodedSurface.sigma Y').S} (h : y ∈ (𝔅'.necks hC).mid a') (hy : y ∉ (endSystem δ hC).pts) : e y ∈ (𝔅.necks hB).mid a := by
  intro i h0 b hb
  have h1 : e y ∈ (𝔅.necks hB).disc (i, b) := image_mono (closedBall_subset_closedBall (EndSystem.Necks.exp_le_one (Necks.NeckGluing.mid_pos ha i h0))) hb
  obtain ⟨i', b', s, t, rfl, hs, rfl, h2⟩ := hR.exists_polar_restr hD hN hcl h0 h1 hy
  have h3 : a' i' ≠ 0 := by rwa [← haa]
  have h4 := (Necks.polar_mem_below (N := 𝔅'.necks hC) (p := (s, t)) h3 b' hs (Necks.NeckGluing.mid_pos ha')).1 h
  have h5 := (Necks.polar_mem_below (N := 𝔅.necks hB) (p := (s, t)) h0 b hs (Necks.NeckGluing.mid_pos ha)).2 (by simpa only [haa] using h4)
  rw [← h2] at h5
  exact h5 _ h0 b hb

include ha ha' in
/-- **The hat retractions commute with the restriction**: `ρ_{a'} (ξ ∘ Te) = (ρ_a ξ) ∘ Te`. -/
theorem hatRho_resF {β : ℝ → ℝ} (hβ : IsCutoff β) (ξ : (formSc N δ hB) 0) : hatRho 𝔅' hC hβ a' 0 (hR.resF hC hB N 0 ξ) = hR.resF hC hB N 0 (hatRho 𝔅 hB hβ a 0 ξ) := by
  refine evF_ext fun y hy => ?_
  by_cases hz : y ∈ (𝔅'.necks hC).active a'
  · obtain ⟨i, h0, h1⟩ := mem_iUnion₂.1 hz
    obtain ⟨b, hb⟩ : ∃ b, y ∈ (𝔅'.necks hC).disc (i, b) := h1.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
    obtain ⟨⟨s, t⟩, hs, rfl⟩ := (𝔅'.necks hC).exists_polar hb (by
      rintro rfl
      exact hy ((𝔅'.necks hC).mem _))
    change 0 ≤ s at hs
    obtain ⟨b', hb1, hb2⟩ := pt_mapPair (hB := hB) (hC := hC) (𝔅 := 𝔅) (𝔅' := 𝔅') hN i b
    have h0' : a (mapPair hN i) ≠ 0 := by rwa [haa]
    have k1 := (𝔅'.necks hC).hat_neck mulI_mulI (crdCx N) hβ ha' h0 b (hR.resF hC hB N 0 ξ) (t := t) hs
    have k2 := (𝔅.necks hB).hat_neck mulI_mulI (crdCx N) hβ ha h0' b' ξ (t := t) hs
    have key : (𝔅'.necks hC).neckVal (i, b) (fun y => evF 0 y (hatRho 𝔅' hC hβ a' 0 (hR.resF hC hB N 0 ξ))) (s, t) = (𝔅'.necks hC).neckVal (i, b) (fun y => evF 0 y (hR.resF hC hB N 0 (hatRho 𝔅 hB hβ a 0 ξ))) (s, t) := by
      rw [hR.neckVal_resF hD hb1 hs t 0]
      rw [haa] at k2
      rcases le_total s (glLength (a' i)) with h | h
      · refine (k1.1 h).trans (Eq.trans ?_ (k2.1 h).symm)
        refine congrArg _ ?_
        unfold EndSystem.Necks.hatPlus
        rw [haa, hR.neckVal_resF hD hb1 hs t 0, hR.neckVal_resF hD hb2 (sub_nonneg.2 h) _ 0]
      · have := ten_lt ha' h0
        exact (k1.2 (by linarith)).trans (k2.2 (by linarith)).symm
    have hd := (𝔅'.necks hC).disk (i, b)
    have hsrc : (NodedSurface.sigma Y').polar ((𝔅'.necks hC).φ (i, b)) (s, t) ∈ ((𝔅'.necks hC).φ (i, b)).source :=
      ((𝔅'.necks hC).φ _).map_target (hd.target (by rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_one_iff]; nlinarith [Real.pi_pos]))
    have hne : ((𝔅'.necks hC).φ (i, b)) ((NodedSurface.sigma Y').polar ((𝔅'.necks hC).φ (i, b)) (s, t)) ≠ 0 := by
      rw [(𝔅'.necks hC).chart_polar _ hs]; exact expPolar_ne_zero _
    refine (EndBundle.antiForm_eq (EndBundle.ev_mem_forms _ _).1 hy hd.hol hsrc hne).symm.trans (Eq.trans ?_ (EndBundle.antiForm_eq (EndBundle.ev_mem_forms _ _).1 hy hd.hol hsrc hne))
    exact congrArg _ key
  · have hz' : e y ∉ (𝔅.necks hB).active a := fun h => hz (hR.mem_active_of_restr hD hN haa hcl h hy)
    have e1 : evF 0 y (hatRho 𝔅' hC hβ a' 0 (hR.resF hC hB N 0 ξ)) = evF 0 y (hR.resF hC hB N 0 ξ) := (𝔅'.necks hC).hatOp_off _ le_rfl (crdCx N) hβ a' 0 _ hz
    have e2 : evF 0 (e y) (hatRho 𝔅 hB hβ a 0 ξ) = evF 0 (e y) ξ := (𝔅.necks hB).hatOp_off _ le_rfl (crdCx N) hβ a 0 _ hz'
    rw [e1, hR.ev_resF, hR.ev_resF, e2]

end Necks

end BuildingData.IsRestr

end SFT
