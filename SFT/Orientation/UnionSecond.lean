import SFT.Orientation.UnionBlocks
import SFT.Orientation.FloorCoordRead

/-!
# The equality of the second parts of two block forms

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 17, §18.3–18.4.

The building `b₁ ⊔ b₂ ⊔ c` has the part `b₁ ⊔ c`, and the building `b₂ ⊔ c` has the part `c`. In both cases the other components are `b₂`. The operators of the second factors of the two block forms are the same, up to the choices for `b₂`, with their orientations.

* `isRelatedStrict_of_varRel`: two descriptions of the same variation without a shift are strictly related.
* `UnionData.shift_true`: the shift of a variation which is constant on the first part.
* **`exists_glue_second`**: the isomorphisms of the second factors, which take the operators and the orientations into each other.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks CylEnd NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition ChartData SFT.Orientation Filler SecCoord RetractBundle Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

/-! ## 1. Strict relations -/

section Strict

variable {𝒜 : Ambient J Φ} {X Y : NodedSurface} {e : X.Iso Y} {W : EndSystem X} {W' : EndSystem Y} (hc : CompatOn e W W') {a : X.S → ℝ} {u : X.S → Q} {a' : Y.S → ℝ} {u' : Y.S → Q} {c : X.S → ℝ}
  (hl : IsLocallyConstant c) (ha : ∀ y ∉ W.pts, a y = a' (e.φ y) + c y) (hu : ∀ y ∉ W.pts, u y = u' (e.φ y)) (h : W.IsSmoothCylMap J.Jtilde a u) (h' : W'.IsSmoothCylMap J.Jtilde a' u') [Fintype W.Γ] [Fintype W'.Γ]
  {D₀ : PunctChoice W J a u} {D₁ : PunctChoice W' J a' u'} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ} [Nonempty X.S] {Z₀ Z : Set X.S} {Z₀' Z' : Set Y.S} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V']
  {𝒱 : DomainVar X.j Z V} {𝒱' : DomainVar Y.j Z' V'}

include 𝒜 hc hl ha hu h h' in
/-- **The description of a variation on an isomorphic surface.** -/
theorem VarRel.pull_iso (hZZ : e.φ ⁻¹' Z₀' = Z₀) {φ φ' : Y.S → ℝ × (ι → ℝ)} {A A' : Omega01 Y.j} {r : ℝ} (h1 : VarRel Φ W'.pts a' u' Z₀' φ A φ' A' r) :
    VarRel Φ W.pts a u Z₀ (fun y => φ (e.φ y)) ((isoHol e).pullΩ A) (fun y => φ' (e.φ y)) ((isoHol e).pullΩ A') r := by
  refine h1.emb (isoHol e) (fun y hy h2 => hy ((hc.pts y).2 h2)) (fun y hy => (Set.ext_iff.1 hZZ y).2 hy) fun y hy v => ?_
  have hy' : e.φ y ∉ W'.pts := fun h2 => hy ((hc.pts y).2 h2)
  have e1 := tanG_d (e := e) 𝒜 𝒜 hl ha hu h' hy hy' v
  have e2 := tanG_self (e := e) 𝒜 𝒜 hu hy (aP_d_ambMap 𝒜 ((h.smooth y hy).1.mdifferentiableAt (by simp)) ((h.smooth y hy).2.mdifferentiableAt (by simp)) v)
  exact e1.symm.trans e2

include hc hl ha hu in
/-- **Two descriptions of the same variation** without a shift are strictly related. -/
theorem isRelatedStrict_of_varRel (hZZ : e.φ ⁻¹' Z₀' = Z₀) {w : V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w' : V' × Dom (W'.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h') hℓ} {φ : X.S → ℝ × (ι → ℝ)} {φ' : Y.S → ℝ × (ι → ℝ)} {A : Omega01 X.j} {A' : Omega01 Y.j} {r r' : ℝ}
    (h1 : VarRel Φ W.pts a u Z₀ (fun y => fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w.2) (𝒱.A w.1) φ A r) (h2 : VarRel Φ W'.pts a' u' Z₀' (fun y => fullEv m (isMatched_mapBundle 𝒜 h') (D₁.fields 𝒜 h') hℓ y w'.2) (𝒱'.A w'.1) φ' A' r')
    (hφ : ∀ y ∉ W.pts, φ' (e.φ y) = φ y + (r' - r, 0)) (hA : A = (isoHol e).pullΩ A') : IsRelatedStrict 𝒜 𝒜 e h h' D₀ D₁ hℓ m Z₀ 𝒱 𝒱' w w' := by
  have k := (h1.trans (VarRel.of_shift (φ' := fun y => φ' (e.φ y)) hA hφ)).trans (h2.pull_iso (𝒜 := 𝒜) hc hl ha hu h h' hZZ).symm
  rw [add_sub_cancel, add_neg_cancel] at k
  obtain ⟨η, k1, k2, k3, k4⟩ := k
  refine ⟨η, k1, k2, k3, fun y hy => ?_⟩
  have hy' : e.φ y ∉ W'.pts := fun h2 => hy ((hc.pts y).2 h2)
  have e1 : fullEv m (isMatched_mapBundle 𝒜 h') (D₁.fields 𝒜 h') hℓ (e.φ y) w'.2 = fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ y w.2 + tanField Φ a u η y := (k4 y hy).trans (congrArg _ (add_zero (tanField Φ a u η y)))
  rw [← e1]
  exact (tanG_self (e := e) 𝒜 𝒜 hu hy (by rw [hu y hy]; exact aP_fullEv 𝒜 h' hℓ m D₁ w'.2 hy')).symm

end Strict

/-! ## 2. The parts without anchors -/

section Loose

attribute [local instance] Classical.propDecidable

variable {𝒜 : Ambient J Φ} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ} {X : NodedSurface} {W : EndSystem X} [Fintype W.Γ] {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) (D₀ : PunctChoice W J a u)
  (𝒰 : W.Partition Bool) [∀ i, Fintype (𝒰.sys i).Γ] {Z₀ Z : Set X.S} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] (𝒱 : DomainVar (𝒰.surf false).j (𝒰.val false ⁻¹' Z) V)
  {Y : NodedSurface} {W₁ : EndSystem Y} [Fintype W₁.Γ] {a₁ : Y.S → ℝ} {u₁ : Y.S → Q} (h₁ : W₁.IsSmoothCylMap J.Jtilde a₁ u₁) (D₁ : PunctChoice W₁ J a₁ u₁)
  (𝒰₁ : W₁.Partition Bool) [∀ i, Fintype (𝒰₁.sys i).Γ] {V₁' : Bool → Type} [∀ i, NormedAddCommGroup (V₁' i)] [∀ i, NormedSpace ℝ (V₁' i)] [∀ i, FiniteDimensional ℝ (V₁' i)] [∀ i, CompleteSpace (V₁' i)]
  {Z₀' Z' : Set Y.S} (p : ∀ i, (𝒰.surf i).S) (p₁ : ∀ i, (𝒰₁.surf i).S) (𝒱₁ : DomainVar (𝒰₁.surf false).j (𝒰₁.val false ⁻¹' Z') (V₁' false))
  {K₁ : Type} [Fintype K₁] {P₁ : Type} [Fintype P₁] {N₁ : P₁ → Type} [∀ p, NormedAddCommGroup (N₁ p)] [∀ p, NormedSpace ℝ (N₁ p)] [∀ p, FiniteDimensional ℝ (N₁ p)] [∀ p, CompleteSpace (N₁ p)] {𝓁₁ : FloorLevels W₁ K₁} (𝒦₁ : PointCon 𝓁₁ ι P₁ N₁)
  {e : (𝒰.surf false).Iso (𝒰₁.surf false)} (hc : CompatOn e (𝒰.sys false) (𝒰₁.sys false)) {c : (𝒰.surf false).S → ℝ} (hl : IsLocallyConstant c) (ha : ∀ y ∉ (𝒰.sys false).pts, a (𝒰.val false y) = a₁ (𝒰₁.val false (e.φ y)) + c y) (hu : ∀ y ∉ (𝒰.sys false).pts, u (𝒰.val false y) = u₁ (𝒰₁.val false (e.φ y)))

set_option maxHeartbeats 1600000 in
include hc hl ha hu p p₁ in
/-- **Uniqueness of the strictly related element** of `{e = 0}` on the part without anchors. -/
theorem strict_eq_part (𝒪₁ : OrbitData W₁ J a₁ u₁) (ht₁ : 𝒦₁.IsTransversal Φ a₁ u₁) (hcyl₁ : ∀ q, 𝒦₁.pt q ∈ 𝒰₁.U false → 𝒦₁.pt q ∉ 𝓁₁.cyl)
    (hZ₀' : Z₀'.Finite) (hWZ' : W₁.pts ⊆ Z₀') (hZZ : ∀ y, 𝒰₁.val false (e.φ y) ∈ Z₀' ↔ 𝒰.val false y ∈ Z₀) (hZ' : Z' = Z₀' ∪ range 𝒦₁.pt) (hol' : holFields Y.j Z' = ⊥)
    {w₁ : V × Dom ((𝒰.sys false).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h false)) hℓ} {w w' : V₁' false × Dom ((𝒰₁.sys false).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰₁.restr_map h₁ false)) hℓ}
    (e1 : cylConV 𝒜 h₁ D₁ hℓ m 𝒰₁ V₁' 𝒦₁ w = 0) (e2 : cylConV 𝒜 h₁ D₁ hℓ m 𝒰₁ V₁' 𝒦₁ w' = 0)
    (h1 : IsRelatedStrict 𝒜 𝒜 e (𝒰.restr_map h false) (𝒰₁.restr_map h₁ false) (𝒰.choice D₀ false) (𝒰₁.choice D₁ false) hℓ m (𝒰.val false ⁻¹' Z₀) 𝒱 𝒱₁ w₁ w) (h2 : IsRelatedStrict 𝒜 𝒜 e (𝒰.restr_map h false) (𝒰₁.restr_map h₁ false) (𝒰.choice D₀ false) (𝒰₁.choice D₁ false) hℓ m (𝒰.val false ⁻¹' Z₀) 𝒱 𝒱₁ w₁ w') : w = w' := by
  have : Nonempty (𝒰.surf false).S := ⟨p false⟩
  have : Nonempty (𝒰₁.surf false).S := ⟨p₁ false⟩
  obtain ⟨y₁, hy₁, hy₁'⟩ := exists_loose_anchor 𝒰₁ p₁ 𝒦₁ hZ₀' hWZ'
  have hy : e.φ.symm y₁ ∉ (𝒰.sys false).pts := fun h1 => hy₁ (by have := (hc.pts _).1 h1; rwa [e.φ.apply_symm_apply] at this)
  exact IsRelatedStrict.eq (𝓁 := FloorLevels.oneAnchor (𝒰.sys false) hy) (𝓁' := FloorLevels.oneAnchor (𝒰₁.sys false) hy₁) (𝒦' := 𝒦₁.loose hcyl₁ hy₁ hy₁') (Z₀' := 𝒰₁.val false ⁻¹' Z₀') hc hl ha hu (𝒰₁.orbits 𝒪₁ false).hasOrbitEnds rfl (Set.ext fun y => hZZ y) (fun _ => rfl) (part_points 𝒰₁ p₁ 𝒦₁ hZ') (holFields_part 𝒰₁ p₁ false hol')
    (𝒦₁.isPtTransversal_ptAt 𝒜 h₁ 𝒰₁ ht₁ false) ((conV_loose 𝒜 hℓ m h₁ D₁ hcyl₁ hy₁ hy₁' w).trans e1) ((conV_loose 𝒜 hℓ m h₁ D₁ hcyl₁ hy₁ hy₁' w').trans e2) h1 h2

end Loose

/-! ## 3. The shift -/

section Data

attribute [local instance 10] Classical.propDecidable

variable {X : NodedSurface} {W : EndSystem X} [Fintype W.Γ] [DecidableEq W.Γ] {a : X.S → ℝ} {u : X.S → Q} {𝒜 : Ambient J Φ} {h : W.IsSmoothCylMap J.Jtilde a u} {D₀ : PunctChoice W J a u} {𝒰 : W.Partition Bool} [∀ i, Fintype (𝒰.sys i).Γ] [∀ i, DecidableEq (𝒰.sys i).Γ] {Z₀ : Set X.S}

/-- **The shift of a variation which is constant on the part `true`** is this constant. -/
theorem UnionData.shift_true (U : UnionData 𝒜 h D₀ 𝒰 Z₀) (𝒪 : OrbitData W J a u) (hW : W.pts ⊆ Z₀) (w : U.LT × U.X₁) (hw : w.1 = 0) {φ : (𝒰.surf true).S → ℝ × (ι → ℝ)} {A : Omega01 (𝒰.surf true).j} {r r₀ : ℝ}
    (h4 : VarRel Φ (𝒰.sys true).pts (fun y => a (𝒰.val true y)) (fun y => u (𝒰.val true y)) (𝒰.val true ⁻¹' Z₀) (U.vals true (U.qP 𝒪 hW w true)) ((U.part true).A (U.qP 𝒪 hW w true).1) φ A r) (hφ : ∀ y ∉ (𝒰.sys true).pts, φ y = (r₀, 0)) (hA : A = 0) : r = r₀ := by
  have : Nonempty (𝒰.surf true).S := ⟨U.p true⟩
  have q0 : U.qP 𝒪 hW w true = 0 := by
    change U.qT 𝒪 hW w.1 = 0
    rw [hw, UnionData.qT, map_zero, map_zero]
  have h5 : VarRel Φ (𝒰.sys true).pts (fun y => a (𝒰.val true y)) (fun y => u (𝒰.val true y)) (𝒰.val true ⁻¹' Z₀) (U.vals true (U.qP 𝒪 hW w true)) ((U.part true).A (U.qP 𝒪 hW w true).1) φ A r₀ :=
    VarRel.of_shift (by rw [q0, hA]; exact map_zero _) fun y hy => by
      rw [q0, hφ y hy]
      exact ((congrArg (· + ((r₀, 0) : ℝ × (ι → ℝ))) (map_zero (fullEv 0 (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) ((𝒰.choice D₀ true).fields 𝒜 (𝒰.restr_map h true)) (le_refl 2) y))).trans (zero_add _)).symm
  have h6 := h4.trans h5.symm
  have h7 := (VarRel.eq_of_floor (𝒰.orbits 𝒪 true).hasOrbitEnds rfl (pts_part 𝒰 (U.pts_subset hW) true) (part_points_true 𝒰 U.𝒦 U.hΥ Z₀) (holFields_part 𝒰 U.p true U.hol) (U.𝒦.isTransversal_onPart 𝒰 𝒜 h U.hΥ U.ht) h6).2
  linarith

end Data

/-! ## 4. The second factors -/

/-- The value of a pair of forms on the part `false`. -/
theorem ev_formU {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {X : NodedSurface} {W : EndSystem X} [Fintype W.Γ] {𝒰 : W.Partition Bool} [∀ i, Fintype (𝒰.sys i).Γ] {B : EndBundle W F} {B' : ∀ i, EndBundle (𝒰.sys i) F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}
    {A' : ∀ i, (𝒰.surf i).S → F →L[ℝ] E2 →L[ℝ] F} (a : Partition.IsSplit 𝒰 B B' A A') {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) (g) (y : (𝒰.surf false).S) : B.ev hℓ m (𝒰.val false y) (a.formU hℓ m g) = (B' false).ev hℓ m y g.2 :=
  a.formS_apply (hℓ := hℓ) (m := m) _ false y

section Main

attribute [local instance 10] Classical.propDecidable
attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {R : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : R.S.A.X.PObj.Level 1} {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} (S : CentreSetup R 𝔉 bp hys)
  {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)} {X₀ : NodedSurface} {W₀ : EndSystem X₀} {𝒜 : Ambient J Φ} {u₀ : X₀.S → Q} (e : X₀.Iso S.T.i.X.Srf) [Fintype W₀.Γ] [DecidableEq W₀.Γ] {a₀ : X₀.S → ℝ} {h₀ : W₀.IsSmoothCylMap J.Jtilde a₀ u₀}
  {𝒰 : W₀.Partition Bool} [∀ i, Fintype (𝒰.sys i).Γ]
  -- the second building
  {x₁ : R.S.A.X.PObj.Level 1} {hy₁ : R.S.A.X.PObj.levelVal 1 x₁ ∈ R.S.A.X.PObj.smoothSet} (S₁ : CentreSetup R 𝔉 bp hy₁)
  {p₁ : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x₁)} {Y₀ : NodedSurface} {W₁ : EndSystem Y₀} {u₁ : Y₀.S → Q} (e₁ : Y₀.Iso S₁.T.i.X.Srf) [Fintype W₁.Γ] [DecidableEq W₁.Γ] {a₁ : Y₀.S → ℝ} {h₁ : W₁.IsSmoothCylMap J.Jtilde a₁ u₁}
  {𝒰₁ : W₁.Partition Bool} [∀ i, Fintype (𝒰₁.sys i).Γ]
  -- the isomorphism of the parts `false`
  {ε : (𝒰.surf false).Iso (𝒰₁.surf false)}

variable (h₀ h₁ 𝒰 𝒰₁ ε) in
/-- **The vector `t` at the first building vanishes on the part `true`, and `t₁` is its restriction to the second building**: the values are constant on the parts `true`, the values and the variations on the parts `false` are the same up to a shift, and the forms of `T t` and `T₁ t₁` are the same on the parts `false`. -/
def CentreSetup.IsLooseRestr (pt : ∀ i, (𝒰.surf i).S) (pt₁ : ∀ i, (𝒰₁.surf i).S) (T : ↥p.T →L[ℝ] ↥p.K) (T₁ : ↥p₁.T →L[ℝ] ↥p₁.K) (t : ↥p.T) (t₁ : ↥p₁.T) : Prop :=
  (∃ (φ : X₀.S → ℝ × (ι → ℝ)) (A : Omega01 X₀.j) (φ₁ : Y₀.S → ℝ × (ι → ℝ)) (A₁ : Omega01 Y₀.j) (r₀ s : ℝ), S.Reads W₀ 𝒜 u₀ e t φ A ∧ S₁.Reads W₁ 𝒜 u₁ e₁ t₁ φ₁ A₁ ∧
    ((∀ y ∉ (𝒰.sys true).pts, φ (𝒰.val true y) = (r₀, 0)) ∧ (𝒰.emb pt true).pullΩ A = 0) ∧ ((∀ y ∉ (𝒰₁.sys true).pts, φ₁ (𝒰₁.val true y) = (r₀ + s, 0)) ∧ (𝒰₁.emb pt₁ true).pullΩ A₁ = 0) ∧
    (∀ y ∉ (𝒰.sys false).pts, φ₁ (𝒰₁.val false (ε.φ y)) = φ (𝒰.val false y) + (s, 0)) ∧ (𝒰.emb pt false).pullΩ A = (isoHol ε).pullΩ ((𝒰₁.emb pt₁ false).pullΩ A₁)) ∧
  ∀ ζ ζ₁, S.IsReadK 𝒜 h₀ e p (T t) ζ → S₁.IsReadK 𝒜 h₁ e₁ p₁ (T₁ t₁) ζ₁ → ∀ y ∉ (𝒰.sys false).pts, ∀ v, (mapBundle 𝒜 h₁).ev (le_refl 2) 0 (𝒰₁.val false (ε.φ y)) ζ₁ (ε.D y v) = (mapBundle 𝒜 h₀).ev (le_refl 2) 0 (𝒰.val false y) ζ v

variable {S S₁ e e₁}
variable (hc : CompatOn ε (𝒰.sys false) (𝒰₁.sys false)) {c : (𝒰.surf false).S → ℝ} (hl : IsLocallyConstant c) (ha : ∀ y ∉ (𝒰.sys false).pts, a₀ (𝒰.val false y) = a₁ (𝒰₁.val false (ε.φ y)) + c y) (hu : ∀ y ∉ (𝒰.sys false).pts, u₀ (𝒰.val false y) = u₁ (𝒰₁.val false (ε.φ y)))

set_option maxHeartbeats 4000000 in
include hc hl ha hu in
/-- **The second factors of two block forms** with isomorphic parts `false` are the same, with their orientations. -/
theorem exists_glue_second {D₀ : PunctChoice W₀ J a₀ u₀} (U : UnionData 𝒜 h₀ D₀ 𝒰 (e.φ ⁻¹' S.T.i.X.B.special)) (hW : W₀.pts ⊆ e.φ ⁻¹' S.T.i.X.B.special) {D₁ : PunctChoice W₁ J a₁ u₁} (U₁ : UnionData 𝒜 h₁ D₁ 𝒰₁ (e₁.φ ⁻¹' S₁.T.i.X.B.special)) (hW₁ : W₁.pts ⊆ e₁.φ ⁻¹' S₁.T.i.X.B.special)
    (hZZ : ∀ y, e₁.φ (𝒰₁.val false (ε.φ y)) ∈ S₁.T.i.X.B.special ↔ e.φ (𝒰.val false y) ∈ S.T.i.X.B.special) {𝒪 : OrbitData W₀ J a₀ u₀} (hU : 𝒪.Uses 𝔉 0) {𝒪₁ : OrbitData W₁ J a₁ u₁} (hU₁ : 𝒪₁.Uses 𝔉 0)
    {l : List (𝒰.sys false).Γ} (hn : l.Nodup) (hn' : ∀ x, x ∈ l) {l' : List (𝒰₁.sys false).Γ} (el : l' = l.map (along_map hc 𝒜 hl ha hu (𝒰.restr_map h₀ false) (𝒰₁.restr_map h₁ false)).pt) (hm : l'.Nodup) (hm' : ∀ x, x ∈ l')
    (hϑ : ∀ x, Angle ((𝒰.orbits 𝒪 false).φ x) (ε.chart ((𝒰₁.orbits 𝒪₁ false).φ ((along_map hc 𝒜 hl ha hu (𝒰.restr_map h₀ false) (𝒰₁.restr_map h₁ false)).pt x))) 0)
    {T : ↥p.T →L[ℝ] ↥p.K} {T₁ : ↥p₁.T →L[ℝ] ↥p₁.K}
    {A : ↥p.T ≃L[ℝ] U.LT × U.X₁} {Γ : ↥p.K ≃L[ℝ] ((mapBundle 𝒜 (𝒰.restr_map h₀ true)).sp 2 (le_refl 2)) 0 × ((mapBundle 𝒜 (𝒰.restr_map h₀ false)).sp 2 (le_refl 2)) 0}
    (b₁ : ∀ (t : ↥p.T) φ A', S.Reads W₀ 𝒜 u₀ e t φ A' → ∃ r, ∀ i, VarRel Φ (𝒰.sys i).pts (fun y => a₀ (𝒰.val i y)) (fun y => u₀ (𝒰.val i y)) (𝒰.val i ⁻¹' (e.φ ⁻¹' S.T.i.X.B.special)) (U.vals i (U.qP 𝒪 hW (A t) i)) ((U.part i).A (U.qP 𝒪 hW (A t) i).1) (fun y => φ (𝒰.val i y)) ((𝒰.emb U.p i).pullΩ A') r)
    (b₂ : ∀ k, S.IsReadK 𝒜 h₀ e p k ((isSplit_map 𝒜 h₀ 𝒰).formU (le_refl 2) 0 (Γ k)))
    {A₁ : ↥p₁.T ≃L[ℝ] U₁.LT × U₁.X₁} {Γ₁ : ↥p₁.K ≃L[ℝ] ((mapBundle 𝒜 (𝒰₁.restr_map h₁ true)).sp 2 (le_refl 2)) 0 × ((mapBundle 𝒜 (𝒰₁.restr_map h₁ false)).sp 2 (le_refl 2)) 0}
    (b₁' : ∀ (t : ↥p₁.T) φ A', S₁.Reads W₁ 𝒜 u₁ e₁ t φ A' → ∃ r, ∀ i, VarRel Φ (𝒰₁.sys i).pts (fun y => a₁ (𝒰₁.val i y)) (fun y => u₁ (𝒰₁.val i y)) (𝒰₁.val i ⁻¹' (e₁.φ ⁻¹' S₁.T.i.X.B.special)) (U₁.vals i (U₁.qP 𝒪₁ hW₁ (A₁ t) i)) ((U₁.part i).A (U₁.qP 𝒪₁ hW₁ (A₁ t) i).1) (fun y => φ (𝒰₁.val i y)) ((𝒰₁.emb U₁.p i).pullΩ A') r)
    (b₂' : ∀ k, S₁.IsReadK 𝒜 h₁ e₁ p₁ k ((isSplit_map 𝒜 h₁ 𝒰₁).formU (le_refl 2) 0 (Γ₁ k)))
    (hcor : ∀ t, (A t).1 = 0 → ∃ t₁, (A₁ t₁).1 = 0 ∧ CentreSetup.IsLooseRestr (𝒜 := 𝒜) S e h₀ 𝒰 S₁ e₁ h₁ 𝒰₁ ε U.p U₁.p T T₁ t t₁) :
    ∃ (Θ : U.X₁ ≃L[ℝ] U₁.X₁) (Λ : ((mapBundle 𝒜 (𝒰.restr_map h₀ false)).sp 2 (le_refl 2)) 0 ≃L[ℝ] ((mapBundle 𝒜 (𝒰₁.restr_map h₁ false)).sp 2 (le_refl 2)) 0) (k : Orientation.Near Θ Λ (U.opF 𝒪 hW) (U₁.opF 𝒪₁ hW₁)),
      glue k (partOr (𝒪 := 𝒪) 𝒜 h₀ D₀ (le_refl 2) 0 𝒰 U.p U.𝒱 U.κ U.hκ (U.pts_subset hW) U.𝒦 U.ht U.c₁ (mapOr 𝒜 (𝒰.restr_map h₀ false) (le_refl 2) (hU.part false) hn hn')) =
        partOr (𝒪 := 𝒪₁) 𝒜 h₁ D₁ (le_refl 2) 0 𝒰₁ U₁.p U₁.𝒱 U₁.κ U₁.hκ (U₁.pts_subset hW₁) U₁.𝒦 U₁.ht U₁.c₁ (mapOr 𝒜 (𝒰₁.restr_map h₁ false) (le_refl 2) (hU₁.part false) hm hm') ∧
      ∀ t t', (A t).1 = 0 → (A₁ t').1 = 0 → (A₁ t').2 = Θ (A t).2 → (Γ₁ (T₁ t')).2 = Λ (Γ (T t)).2 := by
  have H := exists_glue_partOr (m := 0) (hℓ := le_refl 2) 𝒜 h₀ D₀ hU 𝒰 U.p U.𝒱 U.κ U.hκ (U.pts_subset hW) U.𝒦 h₁ D₁ hU₁ 𝒰₁ U₁.p U₁.𝒱 U₁.κ U₁.hκ (U₁.pts_subset hW₁) U₁.𝒦 ε hc hl ha hu U.c₁ U₁.c₁ U.ht U₁.ht (fun _ _ => notMem_empty _) (fun _ _ => notMem_empty _)
    (S.T.i.X.hB.finite_special.preimage e.φ.injective.injOn) (S₁.T.i.X.hB.finite_special.preimage e₁.φ.injective.injOn) hW hW₁ hZZ rfl rfl U.notMem U₁.notMem U.hol U₁.hol hn hn' el hm hm' hϑ
  refine Exists.elim H fun Θ G => ?_
  refine Exists.elim G fun Λ G => ?_
  refine Exists.elim G fun k G => ?_
  refine ⟨Θ, Λ, k, G.2.2, fun t t' h1 h2 h3 => ?_⟩
  refine Exists.elim (hcor t h1) fun t₁ hc₁ => ?_
  have hx : U₁.c₁.incl (Θ (A t).2) = U₁.c₁.incl (A₁ t₁).2 := by
    refine Exists.elim hc₁.2.1 fun φ N => Exists.elim N fun B N => Exists.elim N fun φ₁ N => Exists.elim N fun B₁ N => Exists.elim N fun r₀ N => Exists.elim N fun s N => ?_
    refine Exists.elim (b₁ t φ B N.1) fun r hr => Exists.elim (b₁' t₁ φ₁ B₁ N.2.1) fun r₁ hr₁ => ?_
    have e1 : r = r₀ := U.shift_true 𝒪 hW (A t) h1 (hr true) N.2.2.1.1 N.2.2.1.2
    have e2 : r₁ = r₀ + s := U₁.shift_true 𝒪₁ hW₁ (A₁ t₁) hc₁.1 (hr₁ true) N.2.2.2.1.1 N.2.2.2.1.2
    have : Nonempty (𝒰.surf false).S := ⟨U.p false⟩
    have h4 := isRelatedStrict_of_varRel (Z₀ := 𝒰.val false ⁻¹' (e.φ ⁻¹' S.T.i.X.B.special)) (Z₀' := 𝒰₁.val false ⁻¹' (e₁.φ ⁻¹' S₁.T.i.X.B.special)) (𝒱 := U.part false) (𝒱' := U₁.part false) hc hl ha hu (𝒰.restr_map h₀ false) (𝒰₁.restr_map h₁ false) (Set.ext fun y => hZZ y) (hr false) (hr₁ false) (fun y hy => (N.2.2.2.2.1 y hy).trans (by rw [e1, e2, add_sub_cancel_left])) N.2.2.2.2.2
    exact strict_eq_part (Z₀ := e.φ ⁻¹' S.T.i.X.B.special) h₀ D₀ 𝒰 (U.part false) h₁ D₁ 𝒰₁ U.p U₁.p (U₁.part false) U₁.𝒦 hc hl ha hu 𝒪₁ U₁.ht (fun _ _ => notMem_empty _) (S₁.T.i.X.hB.finite_special.preimage e₁.φ.injective.injOn) hW₁ hZZ rfl U₁.hol (U₁.c₁.e_incl _) (U₁.c₁.e_incl _) (G.1 (A t).2) h4
  have ht : t₁ = t' := A₁.injective (Prod.ext (hc₁.1.trans h2.symm) ((U₁.c₁.incl_injective hx).symm.trans h3.symm))
  refine (congrArg (fun q => (Γ₁ (T₁ q)).2) ht).symm.trans (BunMap.ev_ext (B := mapBundle 𝒜 (𝒰₁.restr_map h₁ false)) fun y' hy' v' => ?_)
  have key : ∀ y ∉ (𝒰.sys false).pts, ∀ v, (mapBundle 𝒜 (𝒰₁.restr_map h₁ false)).ev (le_refl 2) 0 (ε.φ y) (Γ₁ (T₁ t₁)).2 (ε.D y v) = (mapBundle 𝒜 (𝒰₁.restr_map h₁ false)).ev (le_refl 2) 0 (ε.φ y) (Λ (Γ (T t)).2) (ε.D y v) := fun y hy v => by
    have h5 := hc₁.2.2 _ _ (b₂ (T t)) (b₂' (T₁ t₁)) y hy v
    have h6 := congrArg (fun L : E2 →L[ℝ] ℝ × (ι → ℝ) => L (ε.D y v)) (ev_formU (isSplit_map 𝒜 h₁ 𝒰₁) (le_refl 2) 0 (Γ₁ (T₁ t₁)) (ε.φ y))
    have h7 := congrArg (fun L : E2 →L[ℝ] ℝ × (ι → ℝ) => L v) (ev_formU (isSplit_map 𝒜 h₀ 𝒰) (le_refl 2) 0 (Γ (T t)) y)
    have h8 := (G.2.1 (Γ (T t)).2 y hy v).trans (tanG_self 𝒜 𝒜 (W := 𝒰.sys false) (u := fun y => u₀ (𝒰.val false y)) hu hy (BunMap.ev_P (B := mapBundle 𝒜 (𝒰.restr_map h₀ false)) (Γ (T t)).2 hy v))
    exact (h6.symm.trans (h5.trans h7)).trans h8.symm
  have h9 := key (ε.φ.symm y') (fun h => hy' (by have := (hc.pts _).1 h; rwa [ε.φ.apply_symm_apply] at this))
  rw [ε.φ.apply_symm_apply] at h9
  refine Exists.elim ((LinearMap.injective_iff_surjective (f := (ε.D (ε.φ.symm y') : E2 →ₗ[ℝ] E2))).1 (ε.D_injective _) v') fun v hv => ?_
  exact hv ▸ h9 v

end Main

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["pull_iso", "isRelatedStrict_of_varRel", "strict_eq_part", "shift_true", "ev_formU", "IsLooseRestr", "exists_glue_second"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
