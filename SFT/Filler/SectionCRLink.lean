import SFT.Filler.SectionCRPair

/-!
# The derivatives of the charts near the compact sets

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3. The data `PairLink` prescribe the map `Θ'_j` on `ℝᴺ` as the inverse of `Dκ_j` on the compact set `K_j`. The change of the fibres uses `Θ'_j(w)` at the
values `w` of maps near the building, which are near `K_j`. So the readings of the Cauchy–Riemann section need `Θ'_j = (Dκ_j)⁻¹` on a neighbourhood of `K_j`.

* **`LinkNear`**: this condition on the data `SecCoord`.
* `exists_pairLink_near`, **`exists_secCoord_near`**: for every `X` there are data with this condition (the ones constructed in `exists_pairLink`, `exists_secCoord`).
* `exists_isGood`: a radius and a length `s₂` so that all points which are near a value of `u₀` with `s ≥ s₂` on a half-cylinder of a pair are in the domain where `Θ'_j` and the extension of `J̃` are as prescribed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)
open SFT.Fredholm (Ambient tanMap)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

section Links

open SFT BuildingDisks NodedSurface EndSystem EndBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {v₀ : (ZSp δ hB N) 0}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Finset (NodedSurface.sigma Y).S}
  {κ : (NodedSurface.sigma Y).S → OpenPartialHomeomorph Q F}


/-- **Existence of the links with `Θ'_j = (Dκ_j)⁻¹` near `K_j`** (the links of `exists_pairLink`). -/
theorem exists_pairLink_near [Fintype (FreePunct B)] (h₀ : IsCenter 𝔅 L v₀) (hΦ : IsProperEmbedding E (emC L)) (hκ : ∀ x ∈ P, IsDiffeoChart E (κ x))
    (S : SectionChart E (endSystem δ hB) P (emC L) B.u κ) (h1 : ∀ x y, B.IsIface x y → κ x = κ y) (h2 : ∀ x y, s(x, y) ∈ (endSystem δ hB).D → κ x = κ y) :
    ∃ (D : ParField 𝔅 S v₀) (Λ : PairLink D), ∀ j, ∀ q ∈ Λ.K j, ∀ᶠ q' in 𝓝 q, q' ∈ (Λ.ch j).source ∧ ∀ v : E, Λ.Θ' j (emC L q') (chartD (F := F) E (Λ.ch j) q' v) = tanMap E (emC L) q' v := by
  classical
  have hptP : ∀ q : Pr B × Bool, pairPt q ∈ P := fun q => S.sub _ ((mem_pts_iff hB).2 (pairPt_mem q))
  have hP : ∀ e : PEnd B, e.pt ∈ P := fun e => S.sub _ (Or.inl e.pt_mem)
  choose Kx k1 k2 k3 k4 using fun x : P => S.near x.1 x.2
  have hch : ∀ q : Pr B × Bool, κ (pairPt q) = κ (pairPt (q.1, false)) := by
    rintro ⟨z | e, _ | _⟩
    · rfl
    · exact (h1 _ _ z.2).symm
    · rfl
    · exact (h2 _ _ ⟨node_mem e, fun z hz => by rw [node_mk] at hz; exact e.2.2 z hz⟩).symm
  let K : Pr B → Set Q := fun j => Kx ⟨pairPt (j, false), hptP _⟩ ∪ Kx ⟨pairPt (j, true), hptP _⟩
  have hK : ∀ j, IsCompact (K j) := fun j => (k2 _).union (k2 _)
  have hsub : ∀ q : Pr B × Bool, Kx ⟨pairPt q, hptP q⟩ ⊆ K q.1 := by
    rintro ⟨j, _ | _⟩
    · exact subset_union_left
    · exact subset_union_right
  have hKs : ∀ j, K j ⊆ (κ (pairPt (j, false))).source := fun j => union_subset (k1 _) (by rw [← hch (j, true)]; exact k1 ⟨pairPt (j, true), hptP _⟩)
  choose g g1 g2 using fun j : Pr B => (hκ _ (hptP (j, false))).exists_ext hΦ (hK j) (hKs j)
  choose U Θ Θ' a1 a2 a3 a4 a5 a6 a7 a8 a9 using fun j : Pr B => exists_chartLink hΦ (hκ _ (hptP (j, false))) (hK j) (hKs j)
  choose Ue Θe Θe' b1 b2 b3 b4 b5 b6 b7 b8 b9 using fun e : FreePunct B => exists_chartLink hΦ (hκ _ (hP (.inr (.inr e)))) (k2 ⟨_, hP (.inr (.inr e))⟩) (k1 _)
  let link : PEnd B → (Fin N → ℝ) → F →L[ℝ] (Fin N → ℝ) := fun e => match e with
    | .inl z => Θ' (.inl z)
    | .inr (.inl z) => Θ' (.inl z)
    | .inr (.inr z) => Θe' z
  have hex : ∀ j, ∀ q ∈ K j, ∀ z, ∃ v : E, Θ' j (emC L q) z = tanMap E (emC L) q v ∧ chartD (F := F) E (κ (pairPt (j, false))) q v = z := fun j q hq z => by
    obtain ⟨v, hv⟩ := a9 j q (a2 j hq) z
    exact ⟨v, hv, by rw [← a6 j q (a2 j hq), ← hv, a8 j q (a2 j hq)]⟩
  have hup : ∀ z : IfacePair B, κ z.1.2 = κ z.1.1 := fun z => (h1 _ _ z.2).symm
  obtain ⟨D, hD, -⟩ := exists_parField_of h₀ hκ S (fun e => Kx ⟨e.pt, hP e⟩) (fun e => k1 _) (fun e => k2 _) (fun e => k3 _) (fun e => k4 _) link
    (by rintro (z | z | z); exacts [a5 _, a5 _, b5 _])
    (by
      rintro (z | z | z) q hq w
      · exact hex (.inl z) q (hsub (.inl z, false) hq) w
      · obtain ⟨v, e1, e2⟩ := hex (.inl z) q (hsub (.inl z, true) hq) w
        exact ⟨v, e1, by change chartD (F := F) E (κ z.1.2) q v = w; rw [hup]; exact e2⟩
      · obtain ⟨v, hv⟩ := b9 z q (b2 z hq) w
        exact ⟨v, hv, by rw [← b6 z q (b2 z hq), ← hv, b8 z q (b2 z hq)]⟩)
    (by
      rintro (z | z | z) q hq v
      · exact a7 (.inl z) q (a2 _ (hsub (.inl z, false) hq)) v
      · change Θ' (.inl z) (emC L q) (chartD (F := F) E (κ z.1.2) q v) = _
        rw [hup]; exact a7 (.inl z) q (a2 _ (hsub (.inl z, true) hq)) v
      · exact b7 z q (b2 z hq) v)
  refine ⟨D, ⟨fun j => κ (pairPt (j, false)), hch, fun j => hκ _ (hptP _), K, fun q => Kx ⟨pairPt q, hptP q⟩, hsub, hKs, fun q => k3 _, fun z θ => ?_, g, Θ, Θ', g1, a4, a5, g2,
    fun j q hq v => a6 j q (a2 j hq) v, hex, fun j q hq v => a7 j q (a2 j hq) v, fun z b => ?_, fun q => ?_⟩,
    fun j q hq => Filter.mem_of_superset ((a1 j).mem_nhds (a2 j hq)) fun q' hq' => ⟨a3 j hq', a7 j q' hq'⟩⟩
  · exact Or.inl (loop_mem h₀ (.inl z) (k2 ⟨z.1.1, hptP (.inl z, false)⟩) (k3 ⟨z.1.1, hptP (.inl z, false)⟩) θ)
  · rw [hD]; cases b <;> rfl
  · have := k4 ⟨pairPt q, hptP q⟩
    simp only [hch q] at this
    exact this


end Links

/-! ## 2. The data of a chart -/

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

/-- **`Θ'_j` is the inverse of `Dκ_j` near `K_j`**, for all pairs `j`. -/
def LinkNear {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h) : Prop := ∀ j, ∀ q ∈ C.Λ.K j, ∀ᶠ q' in 𝓝 q, LinkAt C j q'

/-- **The choices exist, with `Θ'_j = (Dκ_j)⁻¹` near `K_j`**, for every `X` whose building is in all levels, for the discs, the anchors and the constraints of `X`. -/
theorem exists_secCoord_near (hn : 2 ≤ n) (X : ChartData δ) (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (hl : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) :
    ∃ C : SecCoord X 𝒜 h, LinkNear C := by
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
  obtain ⟨D, Λ, hΛ⟩ := exists_pairLink_near X.h₀ 𝒜.emb hd S k3 k4
  obtain ⟨M⟩ := exists_secMap D X.h₀ hs 𝒜 h
  obtain ⟨T⟩ := exists_secSplice Λ (toRN (finrank ℝ E)) 𝒜 h X.h₀ hs
  have hzP : ∀ z ∈ X.K.pts, z ∈ (open Classical in (endSystem δ X.hB).finite_pts.toFinset ∪ X.K.pts) := fun z hz => Finset.mem_union_right _ hz
  refine ⟨⟨κ, _, S, D, Λ, M, T, k0, M.eventually_constraints X.h₀ X.anchorsOff X.K hK fun z hz => ?_⟩, hΛ⟩
  obtain ⟨-, -, a1, a2⟩ := hψ z hz
  exact ⟨hzP z hz, hd z (hzP z hz), by rw [k2 z hz]; exact a1, by rw [k2 z hz]; exact a2⟩


/-- **At every building over a closed manifold which is in all levels there are such data.** -/
theorem _root_.SFT.Building.exists_secCoord_near [CompactSpace Q] (hn : 2 ≤ n) (α : Building H 3 (δ.δ 0).δ) (hl : ∀ m, α.IsLevel δ m) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (X : ChartData δ) (𝒜 : Ambient J (emC X.L)) (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u), X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧
      ∃ C : SecCoord X 𝒜 h, LinkNear C := by
  obtain ⟨X, h1, ⟨e⟩, h2⟩ := α.exists_chartData δ hβ
  have hl' : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ := fun m => e.isLevel (hl m)
  have h := BuildingData.IsBuilding.isSmoothCylMap hl' X.hB.finite_punct
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (isProperEmbedding_emC X.L)
  exact ⟨X, 𝒜, h, h1, ⟨e⟩, h2, SFT.Filler.exists_secCoord_near hn X 𝒜 h hl'⟩


/-! ## 3. The points near the ends of the half-cylinders -/

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h} (𝒵 : ∀ z, IfaceChart C z) (𝒩 : ∀ e, NodeChart C e)

/-- **The points near the values of `u₀` far out on the half-cylinders are in the good domains.** -/
theorem exists_isGood (hL : LinkNear C) : ∃ r > 0, ∃ s₂ : ℝ, ∀ (j : Pr X.B) (b : Bool) (z : ℝ × ℝ), s₂ ≤ z.1 → ∀ q₀ : Q, dist (emC X.L q₀) (emC X.L (X.B.u (pairPol X j b z))) < r →
    LinkAt C j q₀ ∧ ∀ α, IsChartJ J (C.Λ.ch j) (chA 𝒵 𝒩 α j) q₀ := by
  classical
  let _ : Fintype (Pr X.B) := Fintype.ofFinite _
  have key : ∀ j : Pr X.B, ∃ 𝒦 O : Set Q, IsCompact 𝒦 ∧ IsOpen O ∧ 𝒦 ⊆ O ∧ (∀ q₀ ∈ O, LinkAt C j q₀ ∧ ∀ α, IsChartJ J (C.Λ.ch j) (chA 𝒵 𝒩 α j) q₀) ∧
      ∀ U, IsOpen U → 𝒦 ⊆ U → ∀ b, ∀ᶠ y in 𝓝[≠] (pairPt (j, b)), X.B.u y ∈ U := by
    rintro (z | e)
    · set Z := 𝒵 z
      have hΦ : ⇑(C.Λ.ch (.inl z)) = Z.c.Φ := by rw [← Z.chart]; exact congrArg _ (C.Λ.ch_eq (.inl z, false)).symm
      refine ⟨range Z.γ.1, interior {q | LinkAt C (.inl z) q} ∩ Z.c.U, isCompact_range Z.γ.2.continuous, isOpen_interior.inter Z.c.isOpen, ?_, fun q hq => ⟨(interior_subset (s := {q | LinkAt C (.inl z) q}) hq.1 : _), fun α a ξ => ?_⟩, fun U hU hU' b => ?_⟩
      · rintro _ ⟨θ, rfl⟩
        exact ⟨mem_interior_iff_mem_nhds.2 (hL _ _ (by have := C.Λ.loop z θ; rwa [Z.loop] at this)), Z.c.mem θ⟩
      · have h1 := Z.ext q hq.2 a ξ
        rw [← hΦ] at h1; exact h1
      · have h1 := X.hB.isRegular.isEndMapOf X.hB.isShape
        have h2 : X.B.orbit (pairPt (.inl z, b)) = some Z.P := by
          cases b
          · exact Z.orbit
          · exact (X.hB.orbit_iface _ _ z.2).symm.trans Z.orbit
        have h3 : pairPt (.inl z, b) ∈ X.B.punct := by cases b; exacts [(iface_punct z).1, (iface_punct z).2]
        exact h1.eventually_mem X.hB.isShape le_rfl (δ.δ 0).pos h3 h2 Z.rep hU hU'
    · set Z := 𝒩 e
      have h1 : X.B.u (nodeL e) ∈ C.Λ.K (.inr e) := C.Λ.sub (.inr e, false) ((C.Λ.near (.inr e, false)).self_of_nhds (nodeL_notMem e))
      have h2 : ∀ᶠ q in 𝓝 (X.B.u (nodeL e)), LinkAt C (.inr e) q ∧ ∀ α, IsChartJ J (C.Λ.ch (.inr e)) (chA 𝒵 𝒩 α (.inr e)) q := by
        filter_upwards [hL _ _ h1, Z.near] with q a1 a2
        refine ⟨a1, fun α => ?_⟩
        have := a2 (α e)
        rwa [show C.κ (nodeL e) = C.Λ.ch (.inr e) from C.Λ.ch_eq (.inr e, false)] at this
      refine ⟨{X.B.u (nodeL e)}, interior {q | LinkAt C (.inr e) q ∧ ∀ α, IsChartJ J (C.Λ.ch (.inr e)) (chA 𝒵 𝒩 α (.inr e)) q}, isCompact_singleton, isOpen_interior, singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 h2),
        fun q hq => (interior_subset (s := {q | LinkAt C (.inr e) q ∧ ∀ α, IsChartJ J (C.Λ.ch (.inr e)) (chA 𝒵 𝒩 α (.inr e)) q}) hq : _), fun U hU hU' b => nhdsWithin_le_nhds ?_⟩
      have h3 : pairPt (.inr e, b) ∉ X.B.punct := by cases b; exacts [nodeL_notMem e, nodeR_notMem e]
      have h4 : X.B.u (pairPt (.inr e, b)) = X.B.u (nodeL e) := by
        cases b
        · rfl
        · have a1 : X.B.IsNode (nodeL e) (nodeR e) := ⟨node_mem e, ((X.hB.floor_node _ _ (node_mem e)).resolve_right fun h => h.elim
            (fun h => nodeL_notMem e (iface_punct ⟨(_, _), h⟩).1) fun h => nodeL_notMem e (iface_punct ⟨(_, _), h⟩).2)⟩
          exact ((X.hB.nodal _ _ a1).2.2.2).symm
      have h5 : ContinuousAt X.B.u (pairPt (.inr e, b)) := X.hB.continuousOn_u.continuousAt (X.hB.finite_punct.isClosed.isOpen_compl.mem_nhds h3)
      exact h5 (hU.mem_nhds (by rw [h4]; exact hU' rfl))
  choose 𝒦 O k1 k2 k3 k4 k5 using key
  have hcl := 𝒜.emb.isClosedEmbedding
  have h1 : ∀ j, ∃ r > 0, thickening (r + r) (emC X.L '' 𝒦 j) ⊆ (emC X.L '' (O j)ᶜ)ᶜ := fun j => by
    have a1 : IsOpen (emC X.L '' (O j)ᶜ)ᶜ := (hcl.isClosedMap _ (k2 j).isClosed_compl).isOpen_compl
    have a2 : emC X.L '' 𝒦 j ⊆ (emC X.L '' (O j)ᶜ)ᶜ := by
      rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
      exact hq' (𝒜.emb.injective e ▸ k3 j hq)
    obtain ⟨r, r0, hr⟩ := ((k1 j).image hcl.continuous).exists_thickening_subset_open a1 a2
    exact ⟨r / 2, by linarith, by rwa [add_halves]⟩
  choose r r0 hr using h1
  have h2 : ∀ j b, ∃ s : ℝ, ∀ z : ℝ × ℝ, s ≤ z.1 → X.B.u (pairPol X j b z) ∈ emC X.L ⁻¹' thickening (r j) (emC X.L '' 𝒦 j) := fun j b => by
    have a1 := k5 j _ (isOpen_thickening.preimage hcl.continuous) (fun q hq => self_subset_thickening (r0 j) _ (mem_image_of_mem _ hq)) b
    obtain ⟨s, hs⟩ := (chart_hol (𝔅 := X.𝓕.𝔅) (pairPt (j, b))).exists_polar_mem a1
    exact ⟨s, fun z hz => (hs z hz).2⟩
  choose s hs using h2
  obtain ⟨r', hr', hr''⟩ : ∃ r' > 0, ∀ j, r' ≤ r j := by
    rcases isEmpty_or_nonempty (Pr X.B) with hE | hE
    · exact ⟨1, one_pos, fun j => hE.elim j⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty r, (Finset.lt_inf'_iff _).2 fun j _ => r0 j, fun j => Finset.inf'_le _ (Finset.mem_univ j)⟩
  refine ⟨r', hr', ∑ j, ∑ b, |s j b|, fun j b z hz q₀ hq => k4 j q₀ ?_⟩
  have h3 : s j b ≤ z.1 := by
    refine le_trans ((le_abs_self _).trans ?_) hz
    exact (Finset.single_le_sum (f := fun b => |s j b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun j => ∑ b, |s j b|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  obtain ⟨w, hw, hd⟩ := mem_thickening_iff.1 (hs j b z h3)
  have h4 : emC X.L q₀ ∈ thickening (r j + r j) (emC X.L '' 𝒦 j) := mem_thickening_iff.2 ⟨w, hw, (dist_triangle _ _ _).trans_lt (add_lt_add (hq.trans_le (hr'' j)) hd)⟩
  by_contra hc
  exact hr j h4 (mem_image_of_mem _ hc)

end SFT.Filler
