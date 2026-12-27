import SFT.Perturbation.StraightMembersId
import SFT.Perturbation.DecompositionGluedValue
import SFT.Perturbation.PieceMapOne
import SFT.Perturbation.ProductPositionPart

/-!
# The map of a member of a chart, straightened at the free punctures

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12 and 13.

The construction of the maps of the pieces is applied to the building of the chart itself, with unchanged coordinates at the nodal points (`VaryGluing.idn`).

* `mval q y`: the value `(a, u)` of the glued building of `q` at the point `[y]`.
* `eventually_sumVal_idn`: off the discs of the free punctures the map of the piece is that of `q`.
* **`eventually_pieceVal_idn`**: in the disc of a free puncture it is that of `q`, straightened at the depth `ℓ` in the given coordinate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {X : ChartData δ}

/-- The value of the glued building at `[y]`. -/
def mval (q : X.Sp 0) (hq : q ∈ X.O) (y : (NodedSurface.sigma X.Y).S) : ℝ × Q := ((X.glued q hq).data.a (X.pr q y), (X.glued q hq).data.u (X.pr q y))

theorem repVal_eq_mval {q : X.Sp 0} (hq : q ∈ X.O) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q.1)) (hp : y ∉ X.B.punct) : repVal X.𝓕.𝔅 X.L X.β q.1 y = X.L.tgt (mval q hq y) := by
  have h1 : glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO q) q.1 (X.pr q y) = repVal X.𝓕.𝔅 X.L X.β q.1 y := vecGlue_proj (U := fun y' => shiftedMap X.𝓕.𝔅 X.L q.1 ⟨y.1, y'⟩) X.hβ hy
  obtain ⟨u, hu⟩ := mem_range hq (X.pr q y) fun h => hp ((glueBuilding_mem_punct (mem_glueDom hq) hy).1 h)
  have h2 : (X.glued q hq).data.u (X.pr q y) = u := glueQ_eq (X.𝓕.agrees_parO q) hu.symm
  rw [← h1]
  refine Prod.ext rfl ?_
  rw [← hu]
  exact congrArg X.L.emb h2.symm

/-- The closed discs at the free punctures lie in the domain. -/
theorem disc_mem_dom (q : X.Sp 0) {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : (X.𝓕.𝔅.free z hz).symm ζ ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q.1) :=
  MultiDisks.core_subset_dom (MultiDisks.subset_core_of_disjoint (X.𝓕.𝔅.free_nodal z hz) ⟨ζ, mem_closedBall_zero_iff.2 hζ, rfl⟩)

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)} (hOΛ : ∀ c, IsOpen (OΛ c)) {τ₀ : Λ} (h₀ : ∀ c, (τ₀, 0) ∈ OΛ c)

variable (X) in
/-- The unchanged surfaces. -/
abbrev idnS : ∀ c, VaryGluing (X.𝓕.T.F c) (NodalDiscs.idDiscs (X.Y c) (OΛ c)) τ₀ := fun c => VaryGluing.idn _ (hOΛ c) (h₀ c)

/-- **The maps `u_z` are the glued maps**, for all points which represent a point of the glued surface. -/
theorem eventually_sumVal_idn : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.2.1),
    sumVal X.L X.β (idnS X hOΛ h₀) (fun _ => univ) z y = tShift (-gluedShift z.2.1.1 (flo X.hB y)) (repVal X.𝓕.𝔅 X.L X.β z.2.1 y) ∧
    splitVal X.L X.β (idnS X hOΛ h₀ y.1) (flo X.hB y) z y.2 = tShift (-gluedShift z.2.1.1 (flo X.hB y)) (repVal X.𝓕.𝔅 X.L X.β z.2.1 y) := by
  have cs : ∀ c, Tendsto (splitPar (Λ := Λ) X.𝓕 c) (𝓝 (τ₀, X.center)) (𝓝 (τ₀, 0)) := fun c => by
    have h1 := (continuousAt_splitPar (Λ := Λ) (c := c) (τ₀ := τ₀) (center_glueReg (𝓕 := X.𝓕) (hB := X.hB) X.v₀).mem).tendsto
    rwa [show splitPar X.𝓕 c (τ₀, X.𝓕.pZero X.N X.hB X.v₀) = (τ₀, 0) from Prod.ext rfl (X.𝓕.famPar_zero X.v₀ c)] at h1
  filter_upwards [eventually_all.2 fun c => eventually_splitVal (L := X.L) (β := X.β) (idnS X hOΛ h₀ c) X.hβ (center_glueReg (𝓕 := X.𝓕) X.v₀) (center_famPar (𝓕 := X.𝓕) (hB := X.hB) X.v₀) (X.𝓕.famPar_zero X.v₀ c),
    eventually_all.2 fun c => (cs c).eventually (VaryId.const_eventually (F := X.𝓕.T.F c) (ε := (1 / 2) ^ 2) (by norm_num) τ₀)] with z a b y hy
  obtain ⟨c, y⟩ := y
  obtain ⟨a1, a2, a3, a4⟩ := a c
  have hd : y ∈ (X.𝓕.T.F c).𝒟.dom ((X.𝓕.T.F c).c .exponential ((idnS X hOΛ h₀ c).o (splitPar X.𝓕 c z))) := by
    have e1 : (X.𝓕.𝔅.𝒟 c).dom (gluePar z.2.1 c) = (X.𝓕.T.F c).𝒟.dom ((X.𝓕.T.F c).c .exponential ((idnS X hOΛ h₀ c).o (splitPar X.𝓕 c z))) := by
      rw [gluePar_eq a1 a2, X.𝓕.discs c, a3]; rfl
    rw [← e1]; exact hy
  have h2 := a4 (flo X.hB ⟨c, y⟩) y y hd rfl
  refine ⟨Eq.trans ?_ h2, h2⟩
  exact congrArg _ (congrArg _ (VaryGluing.idn_partMap (X.𝓕.T.F c) (hOΛ c) (h₀ c) (a2 c) (b c) y))

variable [CompactSpace Q] [HasProperEmbedding E Q] [Nonempty Q] {Θ : RN X.N → RN (stdChoice E Q).N} (hΘ : ∀ q, Θ (X.L.emb q) = (stdChoice E Q).emb q)
  {Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} (hΓ : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z)

/-- `(τ, v)` at the component `c`. -/
abbrev vpar (z : Λ × X.Sp 0) (c : X.I) : Λ × (X.𝓕.T.F c).𝔡.E := (z.1, (X.𝓕.famPar z.2 c).2)

theorem tendsto_vpar (c : X.I) : Tendsto (fun z : Λ × X.Sp 0 => vpar z c) (𝓝 (τ₀, X.center)) (𝓝 (τ₀, 0)) := by
  have h1 := (continuousAt_splitPar (Λ := Λ) (c := c) (τ₀ := τ₀) (center_glueReg (𝓕 := X.𝓕) (hB := X.hB) X.v₀).mem).tendsto
  rw [show splitPar X.𝓕 c (τ₀, X.𝓕.pZero X.N X.hB X.v₀) = (τ₀, 0) from Prod.ext rfl (X.𝓕.famPar_zero X.v₀ c)] at h1
  exact ((by fun_prop : Continuous fun y : Λ × (X.𝓕.T.F c).Param => (y.1, y.2.2)).tendsto (τ₀, 0)).comp h1

include hΘ hΓ in
/-- **The map of the piece for the building of the chart.** `off`: off the discs of the free punctures it is the map of `q`. `on`: at the point `h_w⁻¹(Γ'(ζ))` it is the map of `q` in the coordinate `ζ`, straightened at the depth `ℓ`. -/
theorem eventually_pieceVal_idn (hr : X.B.top = 0) : ∃ ℓ₀ : ℝ, ∀ ℓ ≥ ℓ₀, ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ hz : z.2 ∈ X.O,
    (∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.2.1), y ∉ X.B.punct → (∀ w : FreePunct X.B, y ∉ X.𝓕.𝔅.disc w.1) →
      pieceVal X.L X.β (idnS X hOΛ h₀) (fun _ => univ) (fun P => stdLoop P.1) Θ Γf Γf' X.𝓕.𝔅 id ℓ z y = X.L.tgt (mval z.2 hz y)) ∧
    ∀ (w : (NodedSurface.sigma X.Y).S) (hw : w ∈ X.B.neg ∪ X.B.pos), ∃ v : ℂ → ℝ × Q, (∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ 1 → v ζ = mval z.2 hz ((X.𝓕.𝔅.free w hw).symm ((Γf' w.1 w.2).G (vpar z w.1, ζ)))) ∧
      ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ 1 → pieceVal X.L X.β (idnS X hOΛ h₀) (fun _ => univ) (fun P => stdLoop P.1) Θ Γf Γf' X.𝓕.𝔅 id ℓ z ((X.𝓕.𝔅.free w hw).symm ((Γf' w.1 w.2).G (vpar z w.1, ζ))) =
        X.L.tgt (rhoZ (fun P => stdLoop P.1) (X.B.orbit w) (endSgn X.B w) ℓ v ζ) := by
  classical
  have hW : ∀ c, ∃ W ∈ 𝓝 (τ₀, (0 : (X.𝓕.T.F c).𝔡.E)), W ⊆ OΛ c ∧ IsCompact W := fun c => local_compact_nhds ((hOΛ c).mem_nhds (h₀ c))
  choose W₀ hW₀ hWO hWc using hW
  let _ := X.hB.fintypeFree
  choose ℓw hℓw using fun w : FreePunct X.B => (Γf w.1.1 w.1.2).exists_bound (hWc w.1.1) (hWO w.1.1) 1
  obtain ⟨ℓ₀, hℓ₀⟩ := (Set.finite_range ℓw).bddAbove
  refine ⟨ℓ₀, fun ℓ hℓ => ?_⟩
  have hsh : ∀ (z : Λ × X.Sp 0) (i : Fin (X.B.top + 1)), gluedShift z.2.1.1 i = 0 := fun z i => gluedShift_of_zero (fun j => absurd j.2 (by omega)) i
  filter_upwards [eventually_sumVal_idn hOΛ h₀, eventually_all.2 fun c => (tendsto_vpar (X := X) (τ₀ := τ₀) c).eventually_mem (hW₀ c)] with z a b hz
  have key : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.2.1), y ∉ X.B.punct → sumVal X.L X.β (idnS X hOΛ h₀) (fun _ => univ) z y = X.L.tgt (mval z.2 hz y) ∧ splitVal X.L X.β (idnS X hOΛ h₀ y.1) (flo X.hB y) z y.2 = X.L.tgt (mval z.2 hz y) := fun y hy hp => by
    have h1 := a y hy
    rwa [hsh, neg_zero, tShift_zero, repVal_eq_mval hz hy hp] at h1
  refine ⟨fun y hy hp hw => (freeCorr_of_notMem hw).trans (key y hy hp).1, fun w hw => ?_⟩
  obtain ⟨c, x⟩ := w
  have hv : vpar z c ∈ OΛ c := hWO c (b c)
  have pts : ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ 1 → ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ expPolar p = (Γf' c x).G (vpar z c, ζ) ∧ (⟨c, (pieceChart c (X.𝓕.𝔅.free _ hw)).symm (expPolar p)⟩ : (NodedSurface.sigma X.Y).S) = (X.𝓕.𝔅.free _ hw).symm (expPolar p) := fun ζ h0 h1 => by
    obtain ⟨p, hp, hpe⟩ := (Γf' c x).exists_polar hv h0 h1
    exact ⟨p, hp, hpe, (pieceChart_free_symm X.𝓕.𝔅 hw (expPolar_mem_ball hp)).2⟩
  have vals : ∀ p : ℝ × ℝ, 0 ≤ p.1 → splitVal X.L X.β (idnS X hOΛ h₀ c) (flo X.hB ⟨c, x⟩) z ((pieceChart c (X.𝓕.𝔅.free _ hw)).symm (expPolar p)) = X.L.tgt (mval z.2 hz ⟨c, (pieceChart c (X.𝓕.𝔅.free _ hw)).symm (expPolar p)⟩) := fun p hp => by
    obtain ⟨-, -, h1, h2⟩ := freePt X.𝓕 X.hB hw hp
    have h3 := pieceChart_free_symm X.𝓕.𝔅 hw (expPolar_mem_ball hp)
    have h4 := (key ⟨c, (pieceChart c (X.𝓕.𝔅.free _ hw)).symm (expPolar p)⟩ (by rw [h3.2]; exact disc_mem_dom _ hw (mem_closedBall_zero_iff.1 (expPolar_mem_ball hp))) fun h => h1 (Or.inl h)).2
    rwa [h2] at h4
  have hfv : ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ 1 → freeVal X.L X.β (idnS X hOΛ h₀ c) (stdChoice E Q) Θ (flo X.hB ⟨c, x⟩) (pieceChart c (X.𝓕.𝔅.free _ hw)) (Γf' c x) z ζ = mval z.2 hz ((X.𝓕.𝔅.free _ hw).symm ((Γf' c x).G (vpar z c, ζ))) := fun ζ h0 h1 => by
    obtain ⟨p, hp, h2, h3⟩ := pts ζ h0 h1
    have h4 := vals p hp
    rw [h3, h2] at h4
    refine (congrArg (fun w : ℝ × RN X.N => (w.1, (stdChoice E Q).ret (Θ w.2))) h4).trans (Prod.ext rfl ?_)
    exact (congrArg _ (hΘ _)).trans ((stdChoice E Q).ret_emb _)
  refine ⟨_, hfv, fun ζ h0 h1 => ?_⟩
  obtain ⟨p, hp, h2, h3⟩ := pts ζ h0 h1
  have h5 : (X.𝓕.𝔅.free _ hw).symm ((Γf' c x).G (vpar z c, ζ)) = (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart ⟨c, x⟩) p := by
    rw [← h2, chart_free hw]; rfl
  have h6 : strVal X.L X.β (idnS X hOΛ h₀) (fun P => stdLoop P.1) Θ Γf Γf' ℓ z ⟨c, x⟩ (expPolar p) =
      X.L.tgt (rhoZ (fun P => stdLoop P.1) (X.B.orbit ⟨c, x⟩) (endSgn X.B ⟨c, x⟩) ℓ (freeVal X.L X.β (idnS X hOΛ h₀ c) (stdChoice E Q) Θ (flo X.hB ⟨c, x⟩) (pieceChart c (X.𝓕.𝔅.free _ hw)) (Γf' c x) z) ζ) := by
    refine (dif_pos hw).trans ?_
    rw [h2]
    exact congrArg (fun t => X.L.tgt (rhoZ (fun P => stdLoop P.1) (X.B.orbit ⟨c, x⟩) (endSgn X.B ⟨c, x⟩) ℓ _ t)) (hΓ c x _ hv ζ).1
  rw [h5]
  refine (freeCorr_polar_eq ⟨_, hw⟩ hp fun hp1 => ?_).trans h6
  have h7 : ((Γf c x).G (vpar z c, expPolar p)) = ζ := by rw [h2]; exact (hΓ c x _ hv ζ).1
  have h8 := hℓw ⟨_, hw⟩ ℓ ((hℓ₀ ⟨⟨_, hw⟩, rfl⟩).trans hℓ) _ (b c) p hp hp1
  rw [h7] at h8
  refine h6.trans ?_
  rw [rhoZ_of_le _ _ _ _ h8, hfv ζ h0 h1, h5]
  refine (key _ ?_ ?_).1.symm
  · rw [← h5]; exact disc_mem_dom _ hw ((Γf' c x).norm_le_one hv h1)
  · exact polar_notMem_punct X.𝓕.𝔅 (.inr (.inr ⟨_, hw⟩)) hp

end SFT.Perturbation
