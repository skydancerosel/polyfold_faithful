import SFT.Filler.SectionSplice

/-!
# The two maps between the sections and the maps after gluing are inverse to each other

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 7.4, 8.3 and 11.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorems 3.20 and 3.28.

`(ρ, α)` are the gluing parameters, `F(ξ) = τ(ρ, α, Θ(coS ξ))`, `G(ũ) = liS(Θ⁻ ũ)`. The statements are for elements which satisfy explicit smallness conditions.

* `tot_md_same`, `tot_coS`, `tot_liS`: the changed sections agree with the old ones off the discs of the glued pairs and for `s ≤ R/2 - 1`.
* `VisPt`: the points off the discs of the glued pairs and the points of these discs with `s ≤ R/2 + 1`. `mapOf_vis_mem`, `fwd_inv_vis`: for `ũ` in the image of the retraction `P` the values
  at these points are in `ℝ × Q`, and there `Θ Θ⁻ ũ = ũ`.
* **`glueAt_fwd_inv`**: the glued maps of `F(G(ũ))` and `ũ` are the same.
* **`liS_inv_tau`**: `G(F(ξ)) = ξ` for `ξ` in the splicing core.
* **`crE_liS`**: the image of `G` lies in the splicing core.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (fstSc sndSc expProfile glLength glTwist IsCutoff HalfP HalfN)
open SFT.Fredholm (Ambient tanMap)

local notation "β₀" => Real.smoothTransition
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {v₀ : (ZSp δ hB N) 0}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Finset (NodedSurface.sigma Y).S}
  {κ : (NodedSurface.sigma Y).S → OpenPartialHomeomorph Q F} [inst : Fintype (FreePunct B)] {S : SectionChart E (endSystem δ hB) P (emC L) B.u κ} {D : ParField 𝔅 S v₀}
  {Λ : PairLink D} {d : ℕ} {c : F ≃L[ℝ] RN d} {𝒜 : Ambient J (emC L)} {h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u}
  {β : ℝ → ℝ} (hβ : IsCutoff β)


local notation "pl[" 𝔅 ", " q ", " p "]" => NodedSurface.polar (NodedSurface.sigma _) (BuildingDisks.chart 𝔅 (pairPt q)) p


section Points

lemma polar_notMem_punct' (𝔅 : BuildingDisks B) (q : Pr B × Bool) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : pl[𝔅, q, p] ∉ B.punct := fun h => by
  have h1 : expPolar p ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by rw [norm_expPolar', Real.exp_le_one_iff]; nlinarith [Real.pi_pos])
  have h0 := pairPt_mem q
  have h2 : 𝔅.chart (pairPt q) pl[𝔅, q, p] = expPolar p := (𝔅.chart (pairPt q)).right_inv ((𝔅.isHolChart h0).2 h1)
  have h3 : pl[𝔅, q, p] = pairPt q := by
    by_contra hne
    exact Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inl h) h0 hne) (𝔅.mem_disc (Or.inl h)) ⟨_, h1, rfl⟩
  rw [h3, (𝔅.isHolChart h0).1.2.1] at h2
  exact expPolar_ne_zero' p h2.symm

/-- A point off the discs of the glued pairs, or a point of such a disc with `s ≤ R/2 + 1`. -/
def VisPt (𝔅 : BuildingDisks B) (x : (GSp δ hB N) 0) (y : (NodedSurface.sigma Y).S) : Prop :=
  OffGlued 𝔅 x y ∨ ∃ j b, ∃ p : ℝ × ℝ, pairGl x j ≠ 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ glLength (pairGl x j) / 2 + 1 ∧ y = pl[𝔅, (j, b), p]

/-- The gluing parameters are determined by the ones of the pairs. -/
lemma glPar_congr {x x' : (GSp δ hB N) 0} (e : ∀ j, pairGl x' j = pairGl x j) (p : Sym2 (NodedSurface.sigma Y).S) : glPar x' p = glPar x p := by
  by_cases h : ∃ z : IfacePair B, s(z.1.1, z.1.2) = p
  · obtain ⟨z, rfl⟩ := h
    rw [glPar_iface, glPar_iface]; exact e (.inl z)
  · by_cases h' : p ∈ (NodedSurface.sigma Y).nodes ∧ ∀ y ∈ p, y ∉ B.punct
    · exact (glPar_node x' ⟨p, h'⟩).trans ((e (.inr ⟨p, h'⟩)).trans (glPar_node x ⟨p, h'⟩).symm)
    · rw [glPar, glPar, dif_neg h, dif_neg h', dif_neg h, dif_neg h']

variable {x : (GSp δ hB N) 0} (hx : x ∈ tauDom hβ 𝔅 L hB) (ht : tauV hβ 𝔅 L hB x = x.2.2)
include hx ht

/-- In the image of `τ` the halves are the glued map for `s ≤ R/2 + 1`. -/
lemma half_eq_tn {j : Pr B} (h0 : pairGl x j ≠ 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength (pairGl x j) / 2 + 1) :
    mapOf δ 𝔅 L hB x.2.2 pl[𝔅, (j, false), p] = tn 𝔅 L β x j p ∧
      tShift (shE hB x.1 j) (mapOf δ 𝔅 L hB x.2.2 pl[𝔅, (j, true), p]) = tn 𝔅 L β x j (glLength (pairGl x j) - p.1, glTwist (pairGl x j) - p.2) := by
  have := mapOf_tau_half hβ hx h0 hp hp'; rwa [ht] at this

/-- **In the image of the retraction the values at these points are in `ℝ × Q`.** -/
theorem mapOf_vis_mem {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))
    (hQ : ∀ q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), q ∉ B.punct → (glueAt β 𝔅 L hk x q).2 ∈ range L.emb) {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) (hv : VisPt 𝔅 x y) :
    (mapOf δ 𝔅 L hB x.2.2 y).2 ∈ range L.emb := by
  have hg := mem_glueDom_of_tauDom hx
  rcases hv with h | ⟨j, b, p, h0, hp, hp', rfl⟩
  · have h1 := hQ y (MultiDisks.core_subset_dom ((offGlued_iff hg).1 h)) hy
    rwa [glueAt_off hβ hk hg h hy] at h1
  · have hR := three_lt_half h0 (norm_pairGl hβ hx j)
    have h1 := hQ _ (polar_mem_dom hg (b := b) h0 hp (by linarith)) hy
    have h2 := glueAt_pair hβ (L := L) hk hg h0 hp (by linarith)
    have h3 := half_eq_tn hβ hx ht h0 hp hp'
    cases b
    · rw [h2.1, ← h3.1] at h1; exact h1
    · rw [h2.2, ← h3.2] at h1; exact h1

end Points

namespace SecSplice

variable (M : SecMap D 𝒜 h) (T : SecSplice Λ c 𝒜 h) {ρ : Fin B.top → ℝ} {α : FloorNode B → ℂ}

/-! ## 1. Where the sections do not change -/

/-- If the reading at a pair is the given map, then the section does not change in the discs of the pair. -/
theorem tot_md_same (x : ∀ j, El Λ c j) (ξ : (SecSp 𝒜 h) 0) {j : Pr B} (e : x j = T.rd j ξ) (b : Bool) {y : (NodedSurface.sigma Y).S} (hy : y ∈ 𝔅.disc (pairPt (j, b))) (hy' : y ∉ B.punct) :
    SecSp.tot D (T.md x ξ) y = SecSp.tot D ξ y := by
  have h1 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → SecSp.tot D (T.md x ξ) pl[𝔅, (j, b), p] = SecSp.tot D ξ pl[𝔅, (j, b), p] := fun p hp =>
    T.tot_md_eq x ξ j b hp (polar_notMem_punct' 𝔅 _ hp) (by rw [e])
  rcases disc_cases 𝔅 hy with rfl | ⟨p, hp, rfl⟩
  · rcases j with z | e'
    · exact absurd (by cases b; exacts [(iface_punct z).1, (iface_punct z).2]) hy'
    · have h2 : ∀ (ξ : (SecSp 𝒜 h) 0), ∀ y ∈ 𝔅.disc (pairPt (.inr e', b)), SecSp.tot D ξ y = SecSp.val ξ y := fun ξ y hy => by rw [SecSp.tot, fld_node e' b _ hy, zero_add]
      have hc : ∀ ξ : (SecSp 𝒜 h) 0, Continuous (SecSp.val ξ) := fun ξ => (EndSystem.mem_maps.1 (sev_mem (isMatched_mapBundle 𝒜 h) (SecSp.sect ξ)).1).1
      have hpol : Tendsto (fun s : ℝ => pl[𝔅, (.inr e', b), (s, 0)]) atTop (𝓝 (pairPt (.inr e', b))) := fun U hU => by
        obtain ⟨s, hs⟩ := (chart_hol (𝔅 := 𝔅) (pairPt (.inr e', b))).exists_polar_nhds hU
        exact mem_map.2 (mem_atTop_sets.2 ⟨s, fun s' hs' => (hs (s', 0) hs').2⟩)
      rw [h2 _ _ hy, h2 _ _ hy]
      refine tendsto_nhds_unique (((hc _).tendsto _).comp hpol) ((((hc ξ).tendsto _).comp hpol).congr' ?_)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      have h3 := h1 (s, 0) hs
      rw [h2 _ _ (polar_mem_disc _ hs), h2 _ _ (polar_mem_disc _ hs)] at h3
      exact h3.symm
  · exact h1 p hp

section Dom

variable (hρ : ∀ m, 0 ≤ ρ m) {ξ : (SecSp 𝒜 h) 0} (hd : ∀ j, T.rd j ξ ∈ dmE Λ c ρ α j)
include hρ hd

/-- **The coretraction with the average does not change the section** off the discs of the glued pairs and for `s ≤ R/2 - 1`. -/
theorem tot_coS {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) (hv : (∀ j, glE Λ c ρ α j (T.rd j ξ) ≠ 0 → ∀ b, y ∉ 𝔅.disc (pairPt (j, b))) ∨
    ∃ j b, ∃ p : ℝ × ℝ, glE Λ c ρ α j (T.rd j ξ) ≠ 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ glLength (glE Λ c ρ α j (T.rd j ξ)) / 2 - 1 ∧ y = pl[𝔅, (j, b), p]) : SecSp.tot D (T.coS hβ ρ α ξ) y = SecSp.tot D ξ y := by
  rcases hv with h1 | ⟨j, b, p, h0, hp, hp', rfl⟩
  · by_cases h2 : ∃ q, y ∈ 𝔅.disc (pairPt (B := B) q)
    · obtain ⟨⟨j, b⟩, h2⟩ := h2
      have h3 : glE Λ c ρ α j (T.rd j ξ) = 0 := by_contra fun h3 => h1 j h3 b h2
      exact T.tot_md_same _ ξ (coE_zero hβ hρ (hd j) h3) b h2 hy
    · exact T.tot_md_off _ _ y hy fun q hq => h2 ⟨q, hq⟩
  · refine T.tot_md_eq _ ξ j b hp hy ?_
    have h1 := hlf_coE hβ hρ (hd j) h0 hp (by linarith)
    cases b
    · exact h1.1.trans (nk_low hβ _ _ _ _ hp')
    · exact tShift_injective _ (h1.2.trans (nk_up hβ _ _ _ _ hp'))

/-- **The coretraction of the splicing does not change the section** off the discs of the glued pairs and for `s ≤ R/2 - 1`. -/
theorem tot_liS {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) (hv : (∀ j, glE Λ c ρ α j (T.rd j ξ) ≠ 0 → ∀ b, y ∉ 𝔅.disc (pairPt (j, b))) ∨
    ∃ j b, ∃ p : ℝ × ℝ, glE Λ c ρ α j (T.rd j ξ) ≠ 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ glLength (glE Λ c ρ α j (T.rd j ξ)) / 2 - 1 ∧ y = pl[𝔅, (j, b), p]) : SecSp.tot D (T.liS hβ ρ α ξ) y = SecSp.tot D ξ y := by
  rcases hv with h1 | ⟨j, b, p, h0, hp, hp', rfl⟩
  · by_cases h2 : ∃ q, y ∈ 𝔅.disc (pairPt (B := B) q)
    · obtain ⟨⟨j, b⟩, h2⟩ := h2
      have h3 : glE Λ c ρ α j (T.rd j ξ) = 0 := by_contra fun h3 => h1 j h3 b h2
      exact T.tot_md_same _ ξ (liE_zero hβ hρ (hd j) h3) b h2 hy
    · exact T.tot_md_off _ _ y hy fun q hq => h2 ⟨q, hq⟩
  · exact T.tot_md_eq _ ξ j b hp hy (hlf_liE hβ hρ (hd j) h0 b hp hp')

/-- **The image of `G` lies in the splicing core.** -/
theorem crE_liS (j : Pr B) (hs : glE Λ c ρ α j (T.rd j ξ) ≠ 0 → T.s₁ ≤ glLength (glE Λ c ρ α j (T.rd j ξ)) / 2 - 1) (hd' : T.rd j (T.liS hβ ρ α ξ) ∈ dmE Λ c ρ α j) :
    crE Λ c hβ ρ α j (T.rd j (T.liS hβ ρ α ξ)) := by
  refine crE_local hβ hρ (x := liE Λ c hβ ρ α j (T.rd j ξ)) hd' (fun z e => ?_) (zero_le_one.trans T.one_le) (by rw [glE_liE]; exact hs) (fun b p hp => T.hlf_md _ _ j b hp) (crE_liE hβ hρ (hd j))
  subst e
  exact (T.rd_par z _).trans (congrFun (congrArg Prod.fst (T.par_md _ ξ)) z)

end Dom

/-- `Θ(ξ)(y)` depends only on `E_n(y) + h(y)`. -/
lemma mapOf_fwd_congr {ξ ξ' : (SecSp 𝒜 h) 0} (h1 : SecSp.par ξ ∈ M.O) (h2 : SecSp.par ξ' ∈ M.O) {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) (e : SecSp.tot D ξ y = SecSp.tot D ξ' y) :
    mapOf δ 𝔅 L hB (M.fwd ξ) y = mapOf δ 𝔅 L hB (M.fwd ξ') y := by
  rw [M.mapOf_fwd _ h1 _ hy, M.mapOf_fwd _ h2 _ hy]
  exact congrArg (fun w => cvT N (S.map B.a y w)) e

/-! ## 2. `F ∘ G = id` -/

section FG

variable {ρ₀ r₀ : ℝ}
  (hkv : ∀ ξ, SecSp.par ξ ∈ M.O → ∀ j b, ∀ p : ℝ × ℝ, T.s₁ ≤ p.1 → ‖(SecSp.tot D ξ pl[𝔅, (j, b), p]).2‖ < ρ₀ →
    c.symm (hlf Λ c j b (T.rd j ξ) p).2 ∈ (Λ.ch j).target ∧ mapOf δ 𝔅 L hB (M.fwd ξ) pl[𝔅, (j, b), p] = kv Λ c j (hlf Λ c j b (T.rd j ξ) p))
  (hri : ∀ v, ZSp.par v ∈ M.O → ∀ y ∉ B.punct, (mapOf δ 𝔅 L hB v y).2 ∈ range L.emb → ‖crdN N (mapOf δ 𝔅 L hB v y).2 - emC L (B.u y)‖ < r₀ →
    mapOf δ 𝔅 L hB (M.fwd (M.inv v)) y = mapOf δ 𝔅 L hB v y)
  {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {v : (ZSp δ hB N) 0} (hx : (ρ, α, v) ∈ tauDom hβ 𝔅 L hB) (ht : tauV hβ 𝔅 L hB (ρ, α, v) = v)
  (hQ : ∀ q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar (δ := δ) (hB := hB) (N := N) (ρ, α, v)), q ∉ B.punct → (glueAt β 𝔅 L hk (ρ, α, v) q).2 ∈ range L.emb)
  (hvO : ZSp.par v ∈ M.O) (hn : ∀ y ∉ B.punct, ‖crdN N (mapOf δ 𝔅 L hB v y).2 - emC L (B.u y)‖ < r₀)

include hri hx ht hQ hvO hn in
/-- **`Θ Θ⁻ ũ = ũ`** at the points off the discs of the glued pairs and at the points of these discs with `s ≤ R/2 + 1`. -/
theorem fwd_inv_vis {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) (hv : VisPt (δ := δ) (hB := hB) (N := N) 𝔅 (ρ, α, v) y) : mapOf δ 𝔅 L hB (M.fwd (M.inv v)) y = mapOf δ 𝔅 L hB v y :=
  hri v hvO y hy (mapOf_vis_mem hβ hx ht hk hQ hy hv) (hn y hy)

include hkv hri hx ht hQ hvO hn in
/-- **The glued maps of `Θ(coS(liS(Θ⁻ ũ)))` and `ũ` are the same.** -/
theorem glueAt_fwd_inv (hd : ∀ j, T.rd j (M.inv v) ∈ dmE Λ c ρ α j) (hd' : ∀ j, T.rd j (T.liS hβ ρ α (M.inv v)) ∈ dmE Λ c ρ α j)
    (hs : ∀ j, glE Λ c ρ α j (T.rd j (M.inv v)) ≠ 0 → T.s₁ ≤ glLength (glE Λ c ρ α j (T.rd j (M.inv v))) / 2 - 1)
    (hO : SecSp.par (T.coS hβ ρ α (T.liS hβ ρ α (M.inv v))) ∈ M.O) (hsm : ∀ y ∉ B.punct, ‖(SecSp.tot D (T.coS hβ ρ α (T.liS hβ ρ α (M.inv v))) y).2‖ < ρ₀)
    (hsm' : ∀ y ∉ B.punct, ‖(SecSp.tot D (M.inv v) y).2‖ < ρ₀) (hx' : (ρ, α, M.fwd (T.coS hβ ρ α (T.liS hβ ρ α (M.inv v)))) ∈ tauDom hβ 𝔅 L hB)
    {q : (NodedSurface.sigma Y).S} (hq : q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar (δ := δ) (hB := hB) (N := N) (ρ, α, v))) (hqp : q ∉ B.punct) :
    glueAt β 𝔅 L hk (ρ, α, M.fwd (T.coS hβ ρ α (T.liS hβ ρ α (M.inv v)))) q = glueAt β 𝔅 L hk (ρ, α, v) q := by
  have hρ : ∀ m, 0 ≤ ρ m := hx.2
  set η := M.inv v with hη
  set χ := T.liS hβ ρ α η with hχ
  set ζ := T.coS hβ ρ α χ with hζ
  have hηO : SecSp.par η ∈ M.O := by rw [hη, M.par_inv]; exact hvO
  have g1 : ∀ j, pairGl (δ := δ) (hB := hB) (N := N) (ρ, α, v) j = glE Λ c ρ α j (T.rd j η) := T.pairGl_eq_glE (by rw [hη, M.par_inv])
  have g2 : ∀ j, glE Λ c ρ α j (T.rd j χ) = glE Λ c ρ α j (T.rd j η) := fun j => by rw [hχ, liS, glE_rd_md, glE_liE]
  have g3 : ∀ j, pairGl (δ := δ) (hB := hB) (N := N) (ρ, α, M.fwd ζ) j = glE Λ c ρ α j (T.rd j η) := fun j => by rw [hζ, pairGl_coS, g2]
  have hg := mem_glueDom_of_tauDom hx
  have hg' := mem_glueDom_of_tauDom hx'
  -- the values where nothing changes
  have k1 : ∀ y ∉ B.punct, ((∀ j, glE Λ c ρ α j (T.rd j η) ≠ 0 → ∀ b, y ∉ 𝔅.disc (pairPt (j, b))) ∨
      ∃ j b, ∃ p : ℝ × ℝ, glE Λ c ρ α j (T.rd j η) ≠ 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ glLength (glE Λ c ρ α j (T.rd j η)) / 2 - 1 ∧ y = pl[𝔅, (j, b), p]) → mapOf δ 𝔅 L hB (M.fwd ζ) y = mapOf δ 𝔅 L hB v y :=
    fun y hy hv => by
      have e1 : SecSp.tot D ζ y = SecSp.tot D η y := (T.tot_coS hβ hρ hd' hy (by simpa only [g2] using hv)).trans (T.tot_liS hβ hρ hd hy hv)
      rw [mapOf_fwd_congr M hO hηO hy e1]
      refine fwd_inv_vis hβ M hri hk hx ht hQ hvO hn hy ?_
      rcases hv with h1 | ⟨j, b, p, h0, hp, hp', rfl⟩
      · exact Or.inl fun j hj => h1 j (by rwa [g1] at hj)
      · exact Or.inr ⟨j, b, p, by rwa [g1], hp, by rw [g1]; linarith, rfl⟩
  -- the glued maps on the necks
  have k2 : ∀ j, glE Λ c ρ α j (T.rd j η) ≠ 0 → ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ glLength (glE Λ c ρ α j (T.rd j η)) → tn 𝔅 L β (ρ, α, M.fwd ζ) j p = tn 𝔅 L β (ρ, α, v) j p := fun j h0 p hp hp' => by
    have hs1 := T.one_le
    rcases le_total p.1 T.s₁ with h1 | h1
    · have h2 : p.1 ≤ glLength (glE Λ c ρ α j (T.rd j η)) / 2 - 1 := h1.trans (hs j h0)
      rw [tn, tn, g1, g3, nk_low hβ _ _ _ _ h2, nk_low hβ _ _ _ _ h2]
      exact k1 _ (polar_notMem_punct' 𝔅 _ hp) (Or.inr ⟨j, false, p, h0, hp, h2, rfl⟩)
    rcases le_total p.1 (glLength (glE Λ c ρ α j (T.rd j η)) - T.s₁) with h2 | h2
    · refine Eq.trans ?_ (T.tn_inv hβ M hkv (η := η) (v := v) hηO hsm' (j := j) (fun p hp hp' => ?_) (fun b p hp hp' => ?_) h1 h2).symm
      · have e1 := T.tn_coS hβ M hρ hkv (ξ := χ) hO hsm (hd' j) (by rwa [g2]) (p := p) h1 (by rwa [g2])
        rw [e1]
        refine congrArg _ ?_
        have e2 := nkE_liE hβ hρ (hd j) h0 hp hp'
        refine Eq.trans ?_ e2
        change nk β (glE Λ c ρ α j (T.rd j χ)) _ _ _ p = nk β (glE Λ c ρ α j (liE Λ c hβ ρ α j (T.rd j η))) _ _ _ p
        rw [g2, glE_liE]
        exact nk_congr (T.hlf_md _ _ j false h1) (T.hlf_md _ _ j true (by simp only; linarith))
      · have := half_eq_tn hβ hx ht (j := j) (by rwa [g1]) hp (by rwa [g1]); rwa [g1] at this
      · exact fwd_inv_vis hβ M hri hk hx ht hQ hvO hn (polar_notMem_punct' 𝔅 _ hp) (Or.inr ⟨j, b, p, by rwa [g1], hp, by rwa [g1], rfl⟩)
    · obtain ⟨p', rfl⟩ : ∃ p' : ℝ × ℝ, p = (glLength (glE Λ c ρ α j (T.rd j η)) - p'.1, glTwist (glE Λ c ρ α j (T.rd j η)) - p'.2) :=
        ⟨(glLength (glE Λ c ρ α j (T.rd j η)) - p.1, glTwist (glE Λ c ρ α j (T.rd j η)) - p.2), by simp⟩
      simp only at h2 hp'
      have h3 : p'.1 ≤ glLength (glE Λ c ρ α j (T.rd j η)) / 2 - 1 := by linarith [hs j h0]
      rw [tn, tn, g1, g3, nk_up hβ _ _ _ _ h3, nk_up hβ _ _ _ _ h3]
      refine congrArg _ (k1 _ (polar_notMem_punct' 𝔅 _ (by linarith)) (Or.inr ⟨j, true, p', h0, by linarith, h3, rfl⟩))
  rcases dom_cases hg hq with h1 | ⟨j, b, p, h0, hp, hp', rfl⟩
  · rw [glueAt_off hβ hk hg h1 hqp, glueAt_off hβ hk hg' (fun j hj => h1 j (by rw [g1, ← g3]; exact hj)) hqp]
    exact congrArg _ (k1 q hqp (Or.inl fun j hj => h1 j (by rwa [g1])))
  · have e1 := glueAt_pair hβ (L := L) hk hg h0 hp hp'
    rw [g1] at h0 hp'
    have e2 := glueAt_pair hβ (L := L) hk hg' (j := j) (by rwa [g3]) hp (by rwa [g3])
    rw [g3] at e2; rw [g1] at e1
    cases b
    · exact e2.1.trans ((congrArg _ (k2 j h0 p hp hp'.le)).trans e1.1.symm)
    · exact e2.2.trans ((congrArg _ (k2 j h0 (_, _) (sub_nonneg.2 hp'.le) (sub_le_self _ hp))).trans e1.2.symm)

end FG

/-! ## 3. `G ∘ F = id` -/

section GF

variable {ρ₀ ρ₁ : ℝ}
  (hkv : ∀ ξ, SecSp.par ξ ∈ M.O → ∀ j b, ∀ p : ℝ × ℝ, T.s₁ ≤ p.1 → ‖(SecSp.tot D ξ pl[𝔅, (j, b), p]).2‖ < ρ₀ →
    c.symm (hlf Λ c j b (T.rd j ξ) p).2 ∈ (Λ.ch j).target ∧ mapOf δ 𝔅 L hB (M.fwd ξ) pl[𝔅, (j, b), p] = kv Λ c j (hlf Λ c j b (T.rd j ξ) p))
  (hle : ∀ p v, SecSp.par p ∈ M.O → ZSp.par v ∈ M.O → ∀ y ∉ B.punct, ‖(D.fld 𝒜 (SecSp.par p) y + SecSp.val p y).2‖ < ρ₁ → mapOf δ 𝔅 L hB v y = mapOf δ 𝔅 L hB (M.fwd p) y →
    D.fld 𝒜 (ZSp.par v) y + SecSp.val (M.inv v) y = D.fld 𝒜 (SecSp.par p) y + SecSp.val p y)
  {ξ : (SecSp 𝒜 h) 0} (hx : (ρ, α, M.fwd (T.coS hβ ρ α ξ)) ∈ tauDom hβ 𝔅 L hB) (hd : ∀ j, T.rd j ξ ∈ dmE Λ c ρ α j)
  (hs : ∀ j, glE Λ c ρ α j (T.rd j ξ) ≠ 0 → T.s₁ ≤ glLength (glE Λ c ρ α j (T.rd j ξ)) / 2 - 1)
  (hO : SecSp.par (T.coS hβ ρ α ξ) ∈ M.O) (hsm : ∀ y ∉ B.punct, ‖(SecSp.tot D (T.coS hβ ρ α ξ) y).2‖ < ρ₀)

include hkv hx hd hs hO hsm in
/-- **`τ` does not change `Θ(coS ξ)`** at the points off the discs of the glued pairs and at the points of these discs with `s ≤ R/2 + 1`. -/
theorem mapOf_tau_vis {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) (hv : VisPt (δ := δ) (hB := hB) (N := N) 𝔅 (ρ, α, M.fwd (T.coS hβ ρ α ξ)) y) :
    mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB (ρ, α, M.fwd (T.coS hβ ρ α ξ))) y = mapOf δ 𝔅 L hB (M.fwd (T.coS hβ ρ α ξ)) y := by
  rcases hv with h1 | ⟨j, b, p, h0, hp, hp', rfl⟩
  · exact mapOf_tau_offGlued hβ hx h1 hy
  · have hR := three_lt_half h0 (norm_pairGl hβ hx j)
    rcases le_total p.1 T.s₁ with h2 | h2
    · exact mapOf_tau_low hβ hx j b hp fun h0 => by
        have := hs j (by rwa [pairGl_coS] at h0); rw [pairGl_coS]; linarith
    · have h3 := mapOf_tau_half hβ hx h0 hp hp'
      rw [pairGl_coS] at h0 hp' hR h3
      have h4 := T.mapOf_coS hβ M hx.2 hkv hO hsm (hd j) h0 h2 hp'
      have hs1 := hs j h0
      cases b
      · rw [h3.1, h4.1]
        exact T.tn_coS hβ M hx.2 hkv hO hsm (hd j) h0 h2 (by linarith)
      · refine tShift_injective (shE hB ρ j) (h3.2.trans (Eq.trans ?_ h4.2.symm))
        exact T.tn_coS hβ M hx.2 hkv hO hsm (hd j) h0 (p := (_, _)) (by simp only; linarith) (by simp only; linarith)

variable (hsm₁ : ∀ y ∉ B.punct, ‖(SecSp.tot D (T.coS hβ ρ α ξ) y).2‖ < ρ₁) (hVO : ZSp.par (tauV hβ 𝔅 L hB (ρ, α, M.fwd (T.coS hβ ρ α ξ))) ∈ M.O)

include hkv hle hx hd hs hO hsm hsm₁ hVO in
/-- The section `Θ⁻ τ Θ(coS ξ)` is `coS ξ` at these points. -/
theorem tot_inv_tau {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) (hv : VisPt (δ := δ) (hB := hB) (N := N) 𝔅 (ρ, α, M.fwd (T.coS hβ ρ α ξ)) y) :
    SecSp.tot D (M.inv (tauV hβ 𝔅 L hB (ρ, α, M.fwd (T.coS hβ ρ α ξ)))) y = SecSp.tot D (T.coS hβ ρ α ξ) y := by
  have h1 := hle (T.coS hβ ρ α ξ) _ hO hVO y hy (hsm₁ y hy) (T.mapOf_tau_vis hβ M hkv hx hd hs hO hsm hy hv)
  rwa [← M.par_inv] at h1

include hkv hle hx hd hs hO hsm hsm₁ hVO in
/-- **`G(F(ξ)) = ξ`** for `ξ` in the splicing core, if the parameters `m`, `ϑ` of the two sides are close. -/
theorem liS_inv_tau (hcr : ∀ j, crE Λ c hβ ρ α j (T.rd j ξ)) (hd' : ∀ j, T.rd j (M.inv (tauV hβ 𝔅 L hB (ρ, α, M.fwd (T.coS hβ ρ α ξ)))) ∈ dmE Λ c ρ α j)
    (hnp : ∀ z, |((SecSp.par (T.liS hβ ρ α (M.inv (tauV hβ 𝔅 L hB (ρ, α, M.fwd (T.coS hβ ρ α ξ)))))).1 z).2.2.1 - ((SecSp.par ξ).1 z).2.2.1| < 1 ∧
      |((SecSp.par (T.liS hβ ρ α (M.inv (tauV hβ 𝔅 L hB (ρ, α, M.fwd (T.coS hβ ρ α ξ)))))).1 z).2.2.2 - ((SecSp.par ξ).1 z).2.2.2| < 1) :
    T.liS hβ ρ α (M.inv (tauV hβ 𝔅 L hB (ρ, α, M.fwd (T.coS hβ ρ α ξ)))) = ξ := by
  have hρ : ∀ m, 0 ≤ ρ m := hx.2
  have hvis := fun y hy hv => T.tot_inv_tau hβ M hkv hle hx hd hs hO hsm hsm₁ hVO (y := y) hy hv
  have g0 : ∀ j, pairGl (δ := δ) (hB := hB) (N := N) (ρ, α, M.fwd (T.coS hβ ρ α ξ)) j = glE Λ c ρ α j (T.rd j ξ) := T.pairGl_coS hβ M ξ
  set V := tauV hβ 𝔅 L hB (ρ, α, M.fwd (T.coS hβ ρ α ξ)) with hV
  set η := M.inv V with hη
  have g1 : ∀ j, glE Λ c ρ α j (T.rd j η) = glE Λ c ρ α j (T.rd j ξ) := fun j => by
    rw [← T.pairGl_eq_glE (v := V) (by rw [hη, M.par_inv]), ← g0]
    exact pairGl_tau hβ (x := (ρ, α, M.fwd (T.coS hβ ρ α ξ))) j
  have hli : ∀ j, liE Λ c hβ ρ α j (T.rd j ξ) = T.rd j ξ := fun j => (liE_eq_self_iff hβ hρ (hd j)).2 (hcr j)
  -- the glued maps of the readings
  have k1 : ∀ j, glE Λ c ρ α j (T.rd j ξ) ≠ 0 → ∀ b, ∀ p : ℝ × ℝ, T.s₁ ≤ p.1 → p.1 ≤ glLength (glE Λ c ρ α j (T.rd j ξ)) / 2 + 1 → hlf Λ c j b (T.rd j η) p = hlf Λ c j b (coE Λ c hβ ρ α j (T.rd j ξ)) p :=
    fun j h0 b p hp hp' => by
      rw [T.hlf_rd j b η p hp, hvis _ (T.near (j, b) p hp).1 (Or.inr ⟨j, b, p, by rwa [g0], T.nonneg hp, by rwa [g0], rfl⟩), ← T.hlf_rd j b _ p hp]
      exact T.hlf_md _ _ j b hp
  have k2 : ∀ j, glE Λ c ρ α j (T.rd j ξ) ≠ 0 → ∀ p : ℝ × ℝ, T.s₁ ≤ p.1 → p.1 ≤ glLength (glE Λ c ρ α j (T.rd j ξ)) - T.s₁ → nkE Λ c ρ α β j (T.rd j ξ) p = nkE Λ c ρ α β j (T.rd j η) p := fun j h0 p hp hp' => by
    refine (Eq.trans (by rw [nkE, g1]) (nk_eq hβ (glE Λ c ρ α j (T.rd j ξ)) (shE hB ρ j) (hlf Λ c j false (T.rd j η)) (hlf Λ c j true (T.rd j η)) (p := p) (fun h1 => ?_) fun h1 => ?_)).symm
    · rw [k1 j h0 false p hp h1]
      exact (hlf_coE hβ hρ (hd j) h0 (T.nonneg hp) h1).1
    · have hq : T.s₁ ≤ (glLength (glE Λ c ρ α j (T.rd j ξ)) - p.1, glTwist (glE Λ c ρ α j (T.rd j ξ)) - p.2).1 := by simp only; linarith
      have hq' : (glLength (glE Λ c ρ α j (T.rd j ξ)) - p.1, glTwist (glE Λ c ρ α j (T.rd j ξ)) - p.2).1 ≤ glLength (glE Λ c ρ α j (T.rd j ξ)) / 2 + 1 := by simp only; linarith
      rw [k1 j h0 true _ hq hq']
      have := (hlf_coE hβ hρ (hd j) h0 (T.nonneg hq) hq').2
      simp only [sub_sub_cancel] at this
      exact this
  have k3 := fun j h0 => liE_local hβ hρ (hd j) (hd' j) h0 (g1 j) (zero_le_one.trans T.one_le) (hs j h0) (k2 j h0)
  -- the parameters
  have hc : ∀ a b : ℝ, ((a : ℝ) : S¹) = ((b : ℝ) : S¹) → |a - b| < 1 → a = b := fun a b h1 h2 => by
    have h3 : ((a - b : ℝ) : S¹) = 0 := by rw [AddCircle.coe_sub, h1, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h3
    rw [zsmul_eq_mul, mul_one] at hm
    have h4 : m = 0 := int_eq_zero (by rwa [hm])
    rw [h4, Int.cast_zero] at hm
    linarith
  have hpar : SecSp.par (T.liS hβ ρ α η) = SecSp.par ξ := by
    have p1 : SecSp.par (T.coS hβ ρ α ξ) = (fun z => (coE Λ c hβ ρ α (.inl z) (T.rd (.inl z) ξ)).1, (SecSp.par ξ).2) := T.par_md _ ξ
    have p2 : SecSp.par (T.liS hβ ρ α η) = (fun z => (liE Λ c hβ ρ α (.inl z) (T.rd (.inl z) η)).1, (SecSp.par η).2) := T.par_md _ η
    have p3 : SecSp.par η = (fun z => (ifOut hβ 𝔅 L hB z (ρ, α, M.fwd (T.coS hβ ρ α ξ))).1, (SecSp.par (T.coS hβ ρ α ξ)).2) := by
      rw [hη, M.par_inv, hV, par_tauV]
      exact congrArg (fun q : NPar B => ((fun z => (ifOut hβ 𝔅 L hB z (ρ, α, M.fwd (T.coS hβ ρ α ξ))).1, q.2) : NPar B)) (M.par_fwd _)
    refine Prod.ext (funext fun z => ?_) ?_
    · by_cases h0 : glE Λ c ρ α (.inl z) (T.rd (.inl z) ξ) = 0
      · have hr : ρ (ifaceIdx hB z) = 0 := by_contra fun h2 => glE_iface_ne' hρ (hd (.inl z)) h2 h0
        have e1 : (SecSp.par (T.liS hβ ρ α η)).1 z = (SecSp.par η).1 z := by
          rw [p2, ← T.rd_par z η]
          exact congrArg Prod.fst (liE_zero hβ hρ (hd' (.inl z)) ((g1 _).trans h0))
        have e2 : (SecSp.par η).1 z = (SecSp.par (T.coS hβ ρ α ξ)).1 z := by
          refine (congrFun (congrArg Prod.fst p3) z).trans ((congrArg Prod.fst (ifOut_zero (hβ := hβ) (x := (ρ, α, M.fwd (T.coS hβ ρ α ξ))) hr)).trans ?_)
          exact congrFun (congrArg Prod.fst (M.par_fwd _)) z
        have e3 : (SecSp.par (T.coS hβ ρ α ξ)).1 z = (SecSp.par ξ).1 z := by
          rw [p1, ← T.rd_par z ξ]
          exact congrArg Prod.fst (coE_zero hβ hρ (hd (.inl z)) h0)
        exact e1.trans (e2.trans e3)
      · obtain ⟨r1, r2, r3, r4⟩ := (k3 (.inl z) h0).1 z rfl
        have e1 : (liE Λ c hβ ρ α (.inl z) (T.rd (.inl z) ξ)).1 = (SecSp.par ξ).1 z := (congrArg Prod.fst (hli (.inl z))).trans (T.rd_par z ξ)
        have e2 : (liE Λ c hβ ρ α (.inl z) (T.rd (.inl z) η)).1 = (SecSp.par (T.liS hβ ρ α η)).1 z := (congrFun (congrArg Prod.fst p2) z).symm
        simp only [e1, e2] at r1 r2 r3 r4
        rw [smul_zero, add_zero] at r3
        rw [sub_zero, sub_zero] at r4
        exact Prod.ext r1 (Prod.ext r2 (Prod.ext (hc _ _ r3 (hnp z).1) (hc _ _ r4 (hnp z).2)))
    · rw [p2, p3, p1]
  refine SecSp.ext_tot (D := D) hpar fun y hy => ?_
  have hy' : y ∉ B.punct := fun h => hy (Or.inl h)
  have low : ((∀ j, glE Λ c ρ α j (T.rd j ξ) ≠ 0 → ∀ b, y ∉ 𝔅.disc (pairPt (j, b))) ∨
      ∃ j b, ∃ p : ℝ × ℝ, glE Λ c ρ α j (T.rd j ξ) ≠ 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ glLength (glE Λ c ρ α j (T.rd j ξ)) / 2 - 1 ∧ y = pl[𝔅, (j, b), p]) → SecSp.tot D (T.liS hβ ρ α η) y = SecSp.tot D ξ y := fun hv => by
    refine (T.tot_liS hβ hρ hd' hy' (by simpa only [g1] using hv)).trans ((hvis y hy' ?_).trans (T.tot_coS hβ hρ hd hy' hv))
    rcases hv with h1 | ⟨j, b, p, h0, hp, hp', rfl⟩
    · exact Or.inl fun j hj => h1 j (by rwa [g0] at hj)
    · exact Or.inr ⟨j, b, p, by rwa [g0], hp, by rw [g0]; linarith, rfl⟩
  by_cases h1 : ∀ j, glE Λ c ρ α j (T.rd j ξ) ≠ 0 → ∀ b, y ∉ 𝔅.disc (pairPt (j, b))
  · exact low (Or.inl h1)
  push Not at h1
  obtain ⟨j, h0, b, h1⟩ := h1
  rcases disc_cases 𝔅 h1 with rfl | ⟨p, hp, rfl⟩
  · exact absurd (pairPt_mem (j, b)) hy
  rcases le_total p.1 T.s₁ with h2 | h2
  · exact low (Or.inr ⟨j, b, p, h0, hp, h2.trans (hs j h0), rfl⟩)
  · obtain ⟨n1, n2, -⟩ := T.near (j, b) p h2
    refine kn_inj (c := c) (Λ.sub _ n2) 𝒜 (SecSp.tot_tan _ _) (SecSp.tot_tan _ _) ?_
    rw [← T.hlf_rd j b _ p h2, ← T.hlf_rd j b _ p h2, liS, T.hlf_md _ _ j b h2, (k3 j h0).2 b p h2, hli]

end GF

end SecSplice

end SFT.Filler
