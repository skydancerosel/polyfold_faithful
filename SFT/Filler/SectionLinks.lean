import SFT.Filler.SectionMap
import SFT.Building.BuildingRetraction

/-!
# The charts at the interface pairs and the nodal pairs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 8.3 and 11.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Proposition 3.9 and Theorem 3.20.

The maps `e_y` of `SectionChart` are linear in a chart `κ_x` near every special point `x`, and the charts at the two points of an interface pair or of a nodal pair are the same. Here are the data with
which the ends of a building and of the sections along it are read in these charts.

* `IsDiffeoChart.exists_ext`: a smooth map on the ambient space which extends the chart.
* **`PairLink`**, **`exists_pairLink`**: for every pair `j` a smooth extension of `κ_j`, and smooth maps `Θ_j`, `Θ'_j` which extend `Dκ_j` and its inverse, compatible with the field `E_n` of `ParField`.
* `exists_mulOp`: the multiplication of a map in the weighted spaces by a smooth function of `u(y)` is sc-smooth.
* `isLoopEmbedding_chart`: the periodic orbit in the chart is a smoothly embedded loop.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

/-! ## 1. Extension of a chart -/

section Ext

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {ι : Type} [Fintype ι] {Φ : Q → ι → ℝ}

/-- **A chart is the restriction of a smooth map of the ambient space**, near a compact part of its domain. -/
theorem IsDiffeoChart.exists_ext (hΦ : IsProperEmbedding E Φ) {κ : OpenPartialHomeomorph Q F} (hκ : IsDiffeoChart E κ) {K : Set Q} (hK : IsCompact K) (hKs : K ⊆ κ.source) :
    ∃ g : (ι → ℝ) → F, ContDiff ℝ ∞ g ∧ ∀ q ∈ K, g (Φ q) = κ q := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · exact ⟨0, contDiff_const, by simp⟩
  have : Nonempty Q := ⟨q₀⟩
  obtain ⟨O, π, hO, a1, a2, a3⟩ := exists_open_retraction hΦ
  set O' : Set (ι → ℝ) := O ∩ π ⁻¹' κ.source with hO'
  have hO'o : IsOpen O' := a3.continuousOn.isOpen_inter_preimage hO κ.open_source
  have hKO : Φ '' K ⊆ O' := by rintro _ ⟨q, hq, rfl⟩; exact ⟨a1 q, by change π (Φ q) ∈ κ.source; rw [a2]; exact hKs hq⟩
  obtain ⟨χ, O₁, b1, b2, b3, b4, b5, b6, -⟩ := exists_contDiff_cutoff (hK.image hΦ.contMDiff.continuous).isClosed hO'o hKO
  have c1 : ContDiffOn ℝ ∞ (fun z => κ (π z)) O' := (hκ.smooth.comp (a3.mono inter_subset_left) fun z hz => hz.2).contDiffOn
  exact ⟨fun z => χ z • κ (π z), contDiff_cutoff_smul b1 hO'o b6 c1, fun q hq => by simp only [b5 _ (b3 (mem_image_of_mem _ hq)), one_smul, a2]⟩

end Ext

open SFT BuildingDisks NodedSurface EndSystem EndBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {v₀ : (ZSp δ hB N) 0}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Finset (NodedSurface.sigma Y).S}
  {κ : (NodedSurface.sigma Y).S → OpenPartialHomeomorph Q F}

/-! ## 2. The links -/

/-- The field `E_n` for given links. -/
theorem exists_parField_of [Fintype (FreePunct B)] (h₀ : IsCenter 𝔅 L v₀) (hκ : ∀ x ∈ P, IsDiffeoChart E (κ x)) (S : SectionChart E (endSystem δ hB) P (emC L) B.u κ)
    (K : PEnd B → Set Q) (hK1 : ∀ e, K e ⊆ (κ e.pt).source) (hK2 : ∀ e, IsCompact (K e)) (hK3 : ∀ e, ∀ᶠ y in 𝓝 e.pt, y ∉ B.punct → B.u y ∈ K e)
    (hK4 : ∀ e, ∃ ρ > 0, ∀ q ∈ K e, ∀ v : E, ‖tanMap E (emC L) q v‖ < ρ → κ e.pt q + chartD E (κ e.pt) q v ∈ (κ e.pt).target ∧
      S.F.e (S.χ e.pt, emC L q, tanMap E (emC L) q v) = emC L ((κ e.pt).symm (κ e.pt q + chartD E (κ e.pt) q v)))
    (link : PEnd B → (Fin N → ℝ) → F →L[ℝ] (Fin N → ℝ)) (hl : ∀ e, ContDiff ℝ ∞ (link e))
    (h1 : ∀ e, ∀ q ∈ K e, ∀ z, ∃ v : E, link e (emC L q) z = tanMap E (emC L) q v ∧ chartD (F := F) E (κ e.pt) q v = z)
    (h2 : ∀ e, ∀ q ∈ K e, ∀ v : E, link e (emC L q) (chartD (F := F) E (κ e.pt) q v) = tanMap E (emC L) q v) :
    ∃ D : ParField 𝔅 S v₀, D.link = link ∧ D.K = K := by
  classical
  have hP : ∀ e : PEnd B, e.pt ∈ P := fun e => S.sub _ (Or.inl e.pt_mem)
  have hloop : ∀ e θ, L.γ e.pt θ ∈ K e := fun e θ => loop_mem h₀ e (hK2 e) (hK3 e) θ
  have hsm : ∀ e : PEnd B, ContDiff ℝ ∞ fun t : ℝ => κ e.pt (L.γ e.pt (t : S¹)) := fun e => by
    obtain ⟨P', γ, -, -, h1, -⟩ := L.exists_rep (z := e.pt) fun h => (hB.orbit_none _).1 h e.pt_mem
    have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ fun t : ℝ => L.γ e.pt (t : S¹) := by rw [h1]; exact γ.2.smooth
    exact contMDiff_iff_contDiff.1 (contMDiffOn_univ.1 ((hκ e.pt (hP e)).smooth.comp h2.contMDiffOn fun t _ => hK1 e (hloop e _)))
  obtain ⟨A, hA⟩ := exists_loopFam (hB := hB) (𝔅 := 𝔅) (V := PEnd B → F) (g := fun e θ => Pi.single e (κ e.pt (L.γ e.pt θ))) fun e =>
    (ContinuousLinearMap.single ℝ (fun _ : PEnd B => F) e).contDiff.comp (hsm e)
  refine ⟨⟨K, hK1, hK2, hK3, hloop, hK4, link, hl, h1, h2, fun m y => A m y - A (ZSp.par v₀) y, ?_⟩, rfl, rfl⟩
  convert hA.sub (hA.param (c := fun _ => ZSp.par v₀) contDiff_const) using 3 with e q
  rw [← Pi.single_sub]; rfl

/-- The pairs: the interface pairs and the nodal pairs inside the floors. -/
abbrev Pr (B : BuildingData H (NodedSurface.sigma Y)) := IfacePair B ⊕ FloorNode B

/-- The two punctures of an interface pair. -/
def pEnd (z : IfacePair B) : Bool → PEnd B
  | false => .inl z
  | true => .inr (.inl z)

lemma pt_pEnd (z : IfacePair B) (b : Bool) : (pEnd z b).pt = pairPt (.inl z, b) := by cases b <;> rfl

/-- **The charts at the pairs**: for a pair `j` with the chart `κ_j`, compact sets `K_j` and `K_{(j, b)} ⊆ K_j` of its domain which contain the values of `u` near the points of the pair, smooth maps on
`ℝᴺ` which on `K_j` are `κ_j`, `Dκ_j` and the inverse of `Dκ_j`, and the linear form of `e_y` in `κ_j`. -/
structure PairLink [Fintype (FreePunct B)] {S : SectionChart E (endSystem δ hB) P (emC L) B.u κ} (D : ParField 𝔅 S v₀) where
  /-- the chart `κ_j` -/
  ch : Pr B → OpenPartialHomeomorph Q F
  ch_eq : ∀ q : Pr B × Bool, κ (pairPt q) = ch q.1
  diffeo : ∀ j, IsDiffeoChart E (ch j)
  K : Pr B → Set Q
  K' : Pr B × Bool → Set Q
  sub : ∀ q, K' q ⊆ K q.1
  source : ∀ j, K j ⊆ (ch j).source
  near : ∀ q, ∀ᶠ y in 𝓝 (pairPt q), y ∉ B.punct → B.u y ∈ K' q
  loop : ∀ z θ, L.γ z.1.1 θ ∈ K (.inl z)
  /-- the extension of `κ_j` -/
  ext : Pr B → (Fin N → ℝ) → F
  /-- the extension of `Dκ_j` -/
  Θ : Pr B → (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] F
  /-- the extension of the inverse of `Dκ_j` -/
  Θ' : Pr B → (Fin N → ℝ) → F →L[ℝ] (Fin N → ℝ)
  smooth_ext : ∀ j, ContDiff ℝ ∞ (ext j)
  smooth_Θ : ∀ j, ContDiff ℝ ∞ (Θ j)
  smooth_Θ' : ∀ j, ContDiff ℝ ∞ (Θ' j)
  ext_eq : ∀ j, ∀ q ∈ K j, ext j (emC L q) = ch j q
  Θ_tan : ∀ j, ∀ q ∈ K j, ∀ v : E, Θ j (emC L q) (tanMap E (emC L) q v) = chartD (F := F) E (ch j) q v
  Θ'_ex : ∀ j, ∀ q ∈ K j, ∀ z, ∃ v : E, Θ' j (emC L q) z = tanMap E (emC L) q v ∧ chartD (F := F) E (ch j) q v = z
  Θ'_chartD : ∀ j, ∀ q ∈ K j, ∀ v : E, Θ' j (emC L q) (chartD (F := F) E (ch j) q v) = tanMap E (emC L) q v
  link_eq : ∀ z b, D.link (pEnd z b) = Θ' (.inl z)
  linear : ∀ q, ∃ ρ > 0, ∀ x ∈ K' q, ∀ v : E, ‖tanMap E (emC L) x v‖ < ρ → ch q.1 x + chartD E (ch q.1) x v ∈ (ch q.1).target ∧
    S.F.e (S.χ (pairPt q), emC L x, tanMap E (emC L) x v) = emC L ((ch q.1).symm (ch q.1 x + chartD E (ch q.1) x v))

/-- **Existence of the links and of the field `E_n`**, if the charts at the two points of every pair agree. -/
theorem exists_pairLink [Fintype (FreePunct B)] (h₀ : IsCenter 𝔅 L v₀) (hΦ : IsProperEmbedding E (emC L)) (hκ : ∀ x ∈ P, IsDiffeoChart E (κ x))
    (S : SectionChart E (endSystem δ hB) P (emC L) B.u κ) (h1 : ∀ x y, B.IsIface x y → κ x = κ y) (h2 : ∀ x y, s(x, y) ∈ (endSystem δ hB).D → κ x = κ y) :
    ∃ D : ParField 𝔅 S v₀, Nonempty (PairLink D) := by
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
  refine ⟨D, ⟨⟨fun j => κ (pairPt (j, false)), hch, fun j => hκ _ (hptP _), K, fun q => Kx ⟨pairPt q, hptP q⟩, hsub, hKs, fun q => k3 _, fun z θ => ?_, g, Θ, Θ', g1, a4, a5, g2,
    fun j q hq v => a6 j q (a2 j hq) v, hex, fun j q hq v => a7 j q (a2 j hq) v, fun z b => ?_, fun q => ?_⟩⟩⟩
  · exact Or.inl (loop_mem h₀ (.inl z) (k2 ⟨z.1.1, hptP (.inl z, false)⟩) (k3 ⟨z.1.1, hptP (.inl z, false)⟩) θ)
  · rw [hD]; cases b <;> rfl
  · have := k4 ⟨pairPt q, hptP q⟩
    simp only [hch q] at this
    exact this

/-! ## 3. Multiplication by functions of `u(y)` -/

/-- **`f ↦ M(Φ u(y)) f(y)` is sc-smooth on the weighted spaces.** -/
theorem exists_mulOp (h₀ : IsCenter 𝔅 L v₀) (hs : ZSp.rest v₀ ∈ ((endSystem δ hB).sp (ℝ × RN N) 3 (Nat.le_succ 2)).smooth) {G G' : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G'] {M : (Fin N → ℝ) → G →L[ℝ] G'} (hM : ContDiff ℝ ∞ M) :
    ∃ T : ((endSystem δ hB).sp G 3 (Nat.le_succ 2)) 0 → ((endSystem δ hB).sp G' 3 (Nat.le_succ 2)) 0,
      IsScSmooth (E := (endSystem δ hB).sp G 3 (Nat.le_succ 2)) (F := (endSystem δ hB).sp G' 3 (Nat.le_succ 2)) univ T ∧
      ∀ f, ∀ y ∉ B.punct, (endSystem δ hB).ev G' (Nat.le_succ 2) 0 y (T f) = M (emC L (B.u y)) ((endSystem δ hB).ev G (Nat.le_succ 2) 0 y f) := by
  let _ := hB.fintypeFree
  have h2 : 2 ≤ 3 := Nat.le_succ 2
  have hstd := (isStdFam_stdMap (𝔅 := 𝔅) hB L).clm (crdN N).toContinuousLinearMap
  have h00 : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V], IsStdFam 𝔅 (fun _ _ => (0 : V)) fun _ _ => 0 := fun V _ _ => by
    have := hstd.clm (0 : (Fin N → ℝ) →L[ℝ] V); simpa using this
  obtain ⟨T, hT, hTv⟩ := exists_superStd hB (δ := δ) h2 (hstd.prodMk (h00 G)) (h00 G') (g := fun p : (Fin N → ℝ) × G => M p.1 p.2) ((hM.comp contDiff_fst).clm_apply contDiff_snd) isOpen_univ
    fun e m _ t => map_zero _
  obtain ⟨l₁, hl₁⟩ := (endSystem δ hB).exists_clmOp h2 ((ContinuousLinearMap.inl ℝ (Fin N → ℝ) G).comp ((crdN N).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (RN N))))
  obtain ⟨l₂, hl₂⟩ := (endSystem δ hB).exists_clmOp h2 (ContinuousLinearMap.inr ℝ (Fin N → ℝ) G)
  have hu := isScDomain_univ ((endSystem δ hB).sp G 3 h2)
  refine ⟨fun f => T (ZSp.par v₀, l₁ 0 (ZSp.rest v₀) + l₂ 0 f), ?_, fun f y hy => ?_⟩
  · refine IsScSmooth.comp hu (Neck.isScDomain_famDom isOpen_univ) hT (IsScSmooth.scPair (F := ScBanach.const (NPar B)) hu ?_ ((isScSmooth_const' hu (op_mem_smooth l₁ hs)).add hu (l₂.isScSmooth hu))) fun f _ => mem_univ _
    exact isScSmooth_const' (H := ScBanach.const (NPar B)) hu ((ScBanach.const (NPar B)).mem_smooth_iff.2 fun m => ⟨ZSp.par v₀, ScBanach.const_toBase _ m _⟩)
  · rw [hTv _ (mem_univ _) _ y hy, map_add, hl₁, hl₂, sub_zero]
    have h3 : emC L (B.u y) = crdN N (stdMap 𝔅 L (ZSp.par v₀) y).2 + crdN N ((endSystem δ hB).ev (ℝ × RN N) h2 0 y (ZSp.rest v₀)).2 := by
      rw [emC_center h₀ hy, mapOf_eq, Prod.snd_add, map_add, add_comm]
    rw [h3]
    change M (_ + (_ + 0)) (0 + (0 + _)) = _
    rw [add_zero, zero_add, zero_add]; rfl

/-! ## 4. The orbit in the chart -/

include hB in
/-- **The orbit at an interface pair in the chart is a smoothly embedded loop.** -/
theorem isLoopEmbedding_chart {d : ℕ} {φ : OpenPartialHomeomorph Q F} (hφ : IsDiffeoChart E φ) (c : F ≃L[ℝ] RN d) {z : (NodedSurface.sigma Y).S} (hz : z ∈ B.punct) (h : ∀ θ, L.γ z θ ∈ φ.source) :
    IsLoopEmbedding 𝓘(ℝ, RN d) (fun θ => c (φ (L.γ z θ))) := by
  obtain ⟨P, γ, -, -, h1, -⟩ := L.exists_rep (z := z) fun h => (hB.orbit_none z).1 h hz
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ fun t : ℝ => φ (L.γ z (t : S¹)) := by
    have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ fun t : ℝ => L.γ z (t : S¹) := by rw [h1]; exact γ.2.smooth
    exact contMDiffOn_univ.1 (hφ.smooth.comp h2.contMDiffOn fun t _ => h _)
  refine ⟨(c.contDiff.comp hs.contDiff).contMDiff, fun a b hab => ?_, fun t h3 => γ.2.immersion t ?_⟩
  · have h4 : L.γ z a = L.γ z b := φ.injOn (h a) (h b) (c.injective hab)
    rw [h1] at h4
    exact γ.2.inj h4
  · have m1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ.1 (t : S¹)) t (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ.1 (t : S¹)) t) := (γ.2.smooth.mdifferentiableAt (by simp)).hasMFDerivAt
    have hq : γ.1 (t : S¹) ∈ φ.source := by rw [← h1]; exact h _
    have m2 := (hφ.hasMFDerivAt hq).comp t m1
    have m3 := (c.toContinuousLinearMap.hasFDerivAt (x := φ (γ.1 (t : S¹)))).hasMFDerivAt.comp t m2
    have e1 : (fun t : ℝ => c (φ (L.γ z (t : S¹)))) = c.toContinuousLinearMap ∘ φ ∘ fun t : ℝ => γ.1 (t : S¹) := by rw [h1]; rfl
    rw [e1, m3.mfderiv] at h3
    refine ContinuousLinearMap.ext fun v => ?_
    have h5 := congrArg (fun T : ℝ →L[ℝ] RN d => T v) h3
    have h6 : chartD (F := F) E φ (γ.1 (t : S¹)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ.1 (t : S¹)) t v) = 0 := c.injective (h5.trans (map_zero c).symm)
    have h7 := (hφ.chartD_symm hq).2 (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ.1 (t : S¹)) t v)
    rw [h6] at h7
    exact h7.symm.trans (map_zero (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) φ.symm (φ (γ.1 (t : S¹))) : F →L[ℝ] E))

end SFT.Filler
