import SFT.Perturbation.StraightMembersPoint
import SFT.Perturbation.StraightMembersChart
import SFT.Perturbation.CollarExistsInput
import SFT.Perturbation.DiscFamilyScale

/-!
# Every chart contains the straightened members

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12 and 13.

**`hasStraightMembers`**: for every chart `X` and every field of discs `d`, for large scales `σ` and large depths `L`, every member `q` near the centre has an exact decomposition into one piece, which is a member `q'` of `X` near the centre, for the discs `d(q')` normalized with the scale `σ`, and `q'` agrees with `q` to a given depth.

The coordinates at the free punctures are `Γ(λ(q), h_w)`, where `Γ(λ, ζ) = ζ exp(G(λ, ζ) - G(λ, 0))` near `0` and `ζ exp G(λ(q), ζ)` gives the disc `d(q)` at `w`. The numbers `λ(q)` depend on `ũ` only through its values on a compact part `K` of the core, where the maps of `q` and `q'` agree; so `λ(q') = λ(q)`.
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

attribute [local instance] freeFintype

section Families

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {O : Set Λ} (hO : IsOpen O) (Γ : (X.B.neg ∪ X.B.pos : Set (NodedSurface.sigma X.Y).S) → DiscFamily Λ O)

open Classical in
/-- The families at the free punctures, as families for all points; at the other points the coordinate is not changed. -/
def extFam (c : X.I) (x : (X.Y c).S) : DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (Prod.fst ⁻¹' O) :=
  if h : (⟨c, x⟩ : (NodedSurface.sigma X.Y).S) ∈ X.B.neg ∪ X.B.pos then (Γ ⟨_, h⟩).compPar Prod.fst (hO.preimage continuous_fst) contDiff_fst.contDiffOn (fun _ h => h) else .idFam _

/-- The change of the coordinate for the parameter `τ`. -/
def extMap (τ : Λ) (w : (NodedSurface.sigma X.Y).S) (ζ : ℂ) : ℂ := (extFam hO Γ w.1 w.2).G ((τ, 0), ζ)

variable {hO Γ}

theorem extFam_eq (τ : Λ) (c : X.I) (x : (X.Y c).S) (v : (X.𝓕.T.F c).𝔡.E) (ζ : ℂ) : (extFam hO Γ c x).G ((τ, v), ζ) = extMap hO Γ τ ⟨c, x⟩ ζ := by
  unfold extMap extFam
  split_ifs <;> rfl

theorem extMap_free (τ : Λ) {w : (NodedSurface.sigma X.Y).S} (hw : w ∈ X.B.neg ∪ X.B.pos) (ζ : ℂ) : extMap hO Γ τ w ζ = (Γ ⟨w, hw⟩).G (τ, ζ) := by
  obtain ⟨c, x⟩ := w
  exact congrArg (fun F : DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (Prod.fst ⁻¹' O) => F.G ((τ, 0), ζ)) (dif_pos hw)

theorem extMap_of_notMem (τ : Λ) {w : (NodedSurface.sigma X.Y).S} (hw : w ∉ X.B.neg ∪ X.B.pos) (ζ : ℂ) : extMap hO Γ τ w ζ = ζ := by
  obtain ⟨c, x⟩ := w
  exact congrArg (fun F : DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (Prod.fst ⁻¹' O) => F.G ((τ, 0), ζ)) (dif_neg hw)

variable {Γ' : (X.B.neg ∪ X.B.pos : Set (NodedSurface.sigma X.Y).S) → DiscFamily Λ O} (hΓ : ∀ x, ∀ w ∈ O, ∀ z, (Γ x).G (w, (Γ' x).G (w, z)) = z ∧ (Γ' x).G (w, (Γ x).G (w, z)) = z)
include hΓ

theorem extMap_inv {τ : Λ} (hτ : τ ∈ O) (w : (NodedSurface.sigma X.Y).S) (ζ : ℂ) : extMap hO Γ τ w (extMap hO Γ' τ w ζ) = ζ ∧ extMap hO Γ' τ w (extMap hO Γ τ w ζ) = ζ := by
  by_cases hw : w ∈ X.B.neg ∪ X.B.pos
  · simp only [extMap_free _ hw]
    exact hΓ _ τ hτ ζ
  · simp only [extMap_of_notMem _ hw, and_self]

theorem extFam_inv (c : X.I) (x : (X.Y c).S) (w : Λ × (X.𝓕.T.F c).𝔡.E) (hw : w ∈ Prod.fst ⁻¹' O) (z : ℂ) :
    (extFam hO Γ c x).G (w, (extFam hO Γ' c x).G (w, z)) = z ∧ (extFam hO Γ' c x).G (w, (extFam hO Γ c x).G (w, z)) = z := by
  obtain ⟨τ, v⟩ := w
  simp only [extFam_eq]
  exact extMap_inv hΓ hw _ _

/-- **The changes of the coordinates satisfy the conditions for the charts**, for all small `ρ` and `τ` near `τ₀`. -/
theorem exists_coordChange {τ₀ : Λ} (hτ₀ : τ₀ ∈ O) : ∃ ρ₀ > 0, ρ₀ ≤ 1 ∧ ∀ᶠ τ in 𝓝 τ₀, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → CoordChange X (extMap hO Γ τ) (extMap hO Γ' τ) ρ := by
  choose r₀ h1 h2 using fun x => DiscFamily.exists_holo (Γ := Γ x) (Γ' := Γ' x) hO (fun w hw z => (hΓ x w hw z).2) hτ₀
  obtain ⟨ρ₀, hρ₀, hρr⟩ : ∃ ρ > 0, ∀ x, ρ ≤ r₀ x := by
    have : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x, ρ ≤ r₀ x := eventually_all.2 fun x => nhdsWithin_le_nhds ((eventually_lt_nhds (h1 x)).mono fun _ a => a.le)
    obtain ⟨ρ, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ρ, b, a⟩
  refine ⟨min 1 ρ₀, lt_min one_pos hρ₀, min_le_left _ _, ?_⟩
  filter_upwards [eventually_all.2 h2, hO.mem_nhds hτ₀] with τ a hτ ρ hρ hρ1
  have cont : ∀ (Γ : (X.B.neg ∪ X.B.pos : Set (NodedSurface.sigma X.Y).S) → DiscFamily Λ O) w, Continuous (extMap hO Γ τ w) := fun Γ w =>
    DiscFamily.continuous_slice (extFam hO Γ w.1 w.2) (show ((τ, 0) : Λ × (X.𝓕.T.F w.1).𝔡.E) ∈ Prod.fst ⁻¹' O from hτ)
  refine ⟨hρ, cont Γ, cont Γ', fun w ζ => (extMap_inv hΓ hτ w ζ).2, fun w ζ => (extMap_inv hΓ hτ w ζ).1, fun w => (extFam hO Γ w.1 w.2).zero _ hτ, fun w ζ hζ => ⟨?_, ?_⟩⟩
  · by_contra h
    push Not at h
    have h3 : extMap hO Γ τ w ζ = ζ := (extFam hO Γ w.1 w.2).eq_self _ hτ ζ (le_trans (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])) h)
    rw [h3] at hζ
    exact absurd (hζ.trans_le (hρ1.trans (min_le_left _ _))) (not_lt.2 h)
  · by_cases hw : w ∈ X.B.neg ∪ X.B.pos
    · have h3 : extMap hO Γ τ w = fun z => (Γ ⟨w, hw⟩).G (τ, z) := funext (extMap_free τ hw)
      rw [h3]
      refine a ⟨w, hw⟩ ζ ?_
      rw [← extMap_free (hO := hO) τ hw]
      exact hζ.trans_le ((hρ1.trans (min_le_right _ _)).trans (hρr _))
    · rw [show extMap hO Γ τ w = id from funext (extMap_of_notMem τ hw)]
      exact differentiableAt_id

end Families

/-- The scale `ρ = e^{-2πa}` is a translation in `s`. -/
theorem scale_expPolar (a : ℝ) (p : ℝ × ℝ) : ((Real.exp (-2 * Real.pi * a) : ℝ) : ℂ) * expPolar p = expPolar (p.1 + a, p.2) := by
  simp only [expPolar]
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The signs of the free punctures of a member with one floor. -/
theorem endSign_glued (hr : X.B.top = 0) {q : X.Sp 0} (hq : q ∈ X.O) {w : (NodedSurface.sigma X.Y).S} (hw : w ∈ X.B.neg ∪ X.B.pos) : endSign (X.glued q hq).data (X.pr q w) = endSgn X.B w := by
  have := isEmpty_ifacePair hr
  have h1 : X.pr q w ∈ (X.glued q hq).data.neg ↔ w ∈ X.B.neg := by
    constructor
    · rintro ⟨w', hw', he⟩
      exact MultiDisks.injOn_core _ (free_mem_core (Or.inl hw') q) (free_mem_core hw q) he ▸ hw'
    · exact fun h => ⟨w, h, rfl⟩
  have h2 : w ∈ X.B.posAll ↔ w ∉ X.B.neg := by
    constructor
    · rintro (h | ⟨z', h⟩) h'
      · exact Set.disjoint_left.1 X.hB.neg_pos h' h
      · exact isEmptyElim (⟨(w, z'), h⟩ : IfacePair X.B)
    · exact fun h => Or.inl (hw.resolve_left h)
  unfold endSign endSgn
  by_cases h : w ∈ X.B.neg
  · exact (if_pos (h1.2 h)).trans (if_neg fun h' => h2.1 h' h).symm
  · exact (if_neg fun h' => h (h1.1 h')).trans (if_pos (h2.2 h)).symm

variable [CompactSpace Q] [HasProperEmbedding E Q]

set_option maxHeartbeats 1600000 in
/-- **The straightened members belong to the chart** (κ6), for every chart and every field of discs. -/
theorem hasStraightMembers (X : ChartData δ) (d : DiscFam δ) : HasStraightMembers X d := by
  classical
  by_cases hfree : X.B.neg ∪ X.B.pos = ∅
  · exact hasStraightMembers_of_closed X d hfree
  obtain ⟨w₀, hw₀⟩ := nonempty_iff_ne_empty.2 hfree
  have : Nonempty Q := ⟨X.B.u w₀⟩
  intro V hd hV hpl
  have hr : X.B.top = 0 := by
    obtain ⟨Φ, -⟩ := X.exists_isoCenter
    exact Φ.symm.top.trans hpl.top
  obtain ⟨m, K, 𝒰, l, G, k1, -, k3, k4, k5, k6⟩ := HasDiscForm.exists_common (hd.form X hV)
  set τ₀ := l (X.𝓕.famPar X.center) (uOf X.center) with hτ₀def
  have hG : ∀ x, IsHolFam (fun q : (∀ i, Fin (m i) → ℝ) × ℂ => G x q - G x (q.1, 0)) τ₀ := fun x => (k5 x).sub (IsHolFam.of_par (k5 x).at_zero)
  obtain ⟨O, Γ, Γ', r, hO, hτ₀, hr0, hinv, hgerm⟩ := exists_discFamilies_full hG
  obtain ⟨Θ, -, hΘs, -, hΘ, -⟩ := exists_contDiff_change (IsProperEmbedding.of_compactSpace X.L.smooth X.L.embedding.injective X.L.immersion : IsProperEmbedding E X.L.emb) (stdChoice E Q).isEmb
  have hOΛ : ∀ c, IsOpen (Prod.fst ⁻¹' O : Set ((∀ i, Fin (m i) → ℝ) × (X.𝓕.T.F c).𝔡.E)) := fun c => hO.preimage continuous_fst
  have h₀ : ∀ c, (τ₀, (0 : (X.𝓕.T.F c).𝔡.E)) ∈ (Prod.fst ⁻¹' O : Set ((∀ i, Fin (m i) → ℝ) × (X.𝓕.T.F c).𝔡.E)) := fun c => hτ₀
  have hΓ := fun c x => extFam_inv (X := X) (hO := hO) hinv c x
  obtain ⟨ρ₀, hρ₀, -, hcc⟩ := exists_coordChange (X := X) (hO := hO) hinv hτ₀
  obtain ⟨W, hW, hWO, hWc⟩ := local_compact_nhds (hO.mem_nhds hτ₀)
  -- the parameters depend continuously on the member
  have hfam := Change.isFam_uOf X k1 X.center_mem
  have tl : Tendsto (fun p : X.Sp 0 => l (X.𝓕.famPar p) (uOf p)) (𝓝 X.center) (𝓝 τ₀) := (k3.contDiffAt le_rfl hfam k4).continuousAt
  have h𝒰 : ∀ᶠ p : X.Sp 0 in 𝓝 X.center, (X.𝓕.famPar p, uOf p) ∈ 𝒰 := k3.dom.isOpen hfam k4
  have han : ∀ᶠ τ in 𝓝 τ₀, ∀ x, AnalyticAt ℂ (fun z => G x (τ, z)) 0 := eventually_all.2 fun x => (k5 x).analyticAt
  have hσ : ∀ᶠ σ : ℝ in atTop, Real.exp (-σ) ≤ ρ₀ := ((Real.tendsto_exp_neg_atTop_nhds_zero).eventually (gt_mem_nhds hρ₀)).mono fun _ a => a.le
  filter_upwards [hσ, eventually_ge_atTop 0] with σ hσ hσ0 ℓ U hU
  set a : ℝ := σ / (2 * Real.pi) with ha
  have ha0 : 0 ≤ a := div_nonneg hσ0 (by positivity)
  have hρa : Real.exp (-σ) = Real.exp (-2 * Real.pi * a) := by
    congr 1; rw [ha]; field_simp
  have hUn : U ∩ ({p : X.Sp 0 | (X.𝓕.famPar p, uOf p) ∈ 𝒰} ∩ {p | ∀ hp : p ∈ X.O, ∀ z : (X.B.neg ∪ X.B.pos : Set _), Reads X p z.2 (d (X.glued p hp)) fun ζ => ζ * Complex.exp (G z (l (X.𝓕.famPar p) (uOf p), ζ))}) ∈ 𝓝 X.center :=
    inter_mem hU (inter_mem h𝒰 k6)
  obtain ⟨ℓ₀, hval⟩ := eventually_pieceVal_idn (X := X) hOΛ h₀ hΘ hΓ hr
  choose ℓ₁ hℓ₁ using fun x => (Γ x).exists_bound hWc hWO (max ℓ 0)
  have tL : Tendsto (fun L : ℝ => L + a) atTop atTop := tendsto_atTop_add_const_right _ a tendsto_id
  filter_upwards [tL.eventually (exists_straightPoint (X := X) hOΛ h₀ hΘs hΘ hΓ hr k1 hUn), tL.eventually_ge_atTop ℓ₀, eventually_all.2 fun x => tL.eventually_ge_atTop (ℓ₁ x), eventually_gt_atTop 0] with L b1 b2 b3 hL
  have tq : Tendsto (fun q : X.Sp 0 => (l (X.𝓕.famPar q) (uOf q), q)) (𝓝 X.center) (𝓝 (τ₀, X.center)) := tl.prodMk_nhds tendsto_id
  filter_upwards [tq.eventually b1, tq.eventually (hval _ b2), tl.eventually hW, tl.eventually hcc, tl.eventually han] with q c1 c2 c3 c4 c5 hq
  obtain ⟨q', hq', ⟨hU', h𝒰', hread⟩, e1, e2, e3, hu, hv⟩ := c1 hq
  set τ := l (X.𝓕.famPar q) (uOf q) with hτ
  have hτO : τ ∈ O := hWO c3
  have hτ' : l (X.𝓕.famPar q') (uOf q') = τ := by
    rw [k3.eq_of_eqOn h𝒰' hu, @famPar_congr_a _ _ _ _ _ _ _ _ _ _ _ _ _ X (isEmpty_ifacePair hr) q q' e2 e3]
  have hIf := isEmpty_ifacePair hr
  have hg : CoordChange X (extMap hO Γ τ) (extMap hO Γ' τ) (Real.exp (-σ)) := c4 _ (Real.exp_pos _) hσ
  obtain ⟨φ, hφ⟩ := exists_scaledCharts hq' hg
  obtain ⟨e, he⟩ := exists_surfIso (q := q) (q' := q') e2 e3
  obtain ⟨e', he'⟩ := exists_surfIso (q := q') (q' := q) e2.symm e3.symm
  have hdom : MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q'.1) = MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q.1) := by rw [gluePar_congr_a e2]
  have hnorm : ∀ (w : (NodedSurface.sigma X.Y).S) {ζ : ℂ}, ‖ζ‖ ≤ 1 → ‖extMap hO Γ τ w ζ‖ ≤ 1 ∧ ‖extMap hO Γ' τ w ζ‖ ≤ 1 := fun w ζ h =>
    ⟨(extFam hO Γ w.1 w.2).norm_le_one hτO h, (extFam hO Γ' w.1 w.2).norm_le_one hτO h⟩
  have htgt : Injective X.L.tgt := fun v w h => by
    have h1 : (X.L.tgt v).1 = (X.L.tgt w).1 := congrArg Prod.fst h
    have h2 : (X.L.tgt v).2 = (X.L.tgt w).2 := congrArg Prod.snd h
    exact Prod.ext h1 (X.L.embedding.injective h2)
  -- the straightened map in the disc of a free puncture
  have hin : ∀ (w : (NodedSurface.sigma X.Y).S) (hw : w ∈ X.B.neg ∪ X.B.pos), ∃ v : ℂ → ℝ × Q, (∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ 1 → v ζ = mval q hq ((X.𝓕.𝔅.free w hw).symm (extMap hO Γ' τ w ζ))) ∧
      ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ 1 → mval q' hq' ((X.𝓕.𝔅.free w hw).symm (extMap hO Γ' τ w ζ)) = rhoZ (fun P => stdLoop P.1) (X.B.orbit w) (endSgn X.B w) (L + a) v ζ := fun w hw => by
    obtain ⟨v, v1, v2⟩ := (c2 hq).2 w hw
    have hE : ∀ ζ, (extFam hO Γ' w.1 w.2).G (vpar (τ, q) w.1, ζ) = extMap hO Γ' τ w ζ := extFam_eq τ w.1 w.2 _
    simp only [hE] at v1 v2
    refine ⟨v, v1, fun ζ h0 h1 => htgt ?_⟩
    rw [← v2 ζ h0 h1]
    have h3 := (hnorm w h1).2
    refine hv _ (disc_mem_dom q' hw h3) fun h4 => ?_
    have h6 : extMap hO Γ' τ w ζ ≠ 0 := fun h7 => h0 (by have := hg.right w ζ; rwa [h7, hg.zero, eq_comm] at this)
    obtain ⟨p, hp⟩ := General.exists_expPolar h6
    have h8 : 0 ≤ p.1 := by
      rw [← hp, General.norm_expPolar', Real.exp_le_one_iff] at h3
      nlinarith [Real.pi_pos]
    have h9 := polar_notMem_punct X.𝓕.𝔅 (.inr (.inr ⟨w, hw⟩)) h8
    refine h9 ?_
    change (X.𝓕.𝔅.chart w).symm (expPolar p) ∈ X.B.punct
    rw [chart_free hw, hp]; exact h4
  -- where the maps agree
  have hsame : ∀ x ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q'.1), x ∉ X.B.punct → (∀ w (hw : w ∈ X.B.neg ∪ X.B.pos) (ζ : ℂ), ‖ζ‖ ≤ 1 → x = (X.𝓕.𝔅.free w hw).symm ζ → Real.exp (-2 * Real.pi * (L + a + 1)) ≤ ‖extMap hO Γ τ w ζ‖) →
      mval q' hq' x = mval q hq x := fun x hx hp h => by
    by_cases hD : ∃ w : FreePunct X.B, x ∈ X.𝓕.𝔅.disc w.1
    · obtain ⟨⟨w, hw⟩, ζ, hζ, rfl⟩ := hD
      rw [mem_closedBall_zero_iff] at hζ
      rw [chart_free hw] at hp h ⊢
      have h1 := h w hw ζ hζ rfl
      obtain ⟨v, v1, v2⟩ := hin w hw
      have h0 : extMap hO Γ τ w ζ ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le h1)
      have h2 := v2 _ h0 (hnorm w hζ).1
      rw [rhoZ_of_le _ _ _ _ h1, v1 _ h0 (hnorm w hζ).1, hg.left] at h2
      exact h2
    · push Not at hD
      exact htgt ((hv x hx hp).trans ((c2 hq).1 x (hdom ▸ hx) hp hD))
  -- the coordinates
  have hcoord : ∀ y ∈ (X.glued q' hq').data.neg ∪ (X.glued q' hq').data.pos, ∃ hz : (X.glued q' hq').dom.IsHolChart (φ y) y, CoordAt.ofChart hz ∈ normDiscs X d σ q' hq' y := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := (mem_free_iff hq').1 hy
    have h1 := hread hq' ⟨w, hw⟩
    rw [hτ'] at h1
    refine ⟨(hφ w hw).1, hφ.mem_normDiscs hg rfl hw (c5 ⟨w, hw⟩) h1 ?_⟩
    filter_upwards [closedBall_mem_nhds (0 : ℂ) hr0] with ζ hζ
    rw [extMap_free τ hw]
    exact hgerm ⟨w, hw⟩ τ hτO ζ (mem_closedBall_zero_iff.1 hζ)
  have hρL : Real.exp (-2 * Real.pi * (L + a + 1)) ≤ Real.exp (-σ) := by
    rw [hρa]; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have hmap : ∀ y ∉ (X.glued q' hq').data.punct, (∀ z ∈ (X.glued q' hq').data.neg ∪ (X.glued q' hq').data.pos, ¬ (y ∈ (φ z).source ∧ ‖φ z y‖ < 1)) →
      (X.glued q' hq').data.u y = (X.glued q hq).data.u (e.φ y) ∧ (X.glued q' hq').data.a y = (X.glued q hq).data.a (e.φ y) := fun y hy h => by
    obtain ⟨x, hx, rfl⟩ := X.exists_pr q' y
    have h1 := hsame x hx (fun h' => hy ((glueBuilding_mem_punct (mem_glueDom hq') hx).2 h')) fun w hw ζ hζ hxζ => by
      by_contra h2
      push Not at h2
      exact h _ ((mem_free_iff hq').2 ⟨w, hw, rfl⟩) ((hφ.mem_disc hg hw).2 ⟨ζ, h2.trans_le hρL, by rw [hxζ]⟩)
    rw [he]
    have h2 := congrArg Prod.snd h1
    have h3 := congrArg Prod.fst h1
    exact ⟨h2, h3⟩
  have hend : ∀ z ∈ (X.glued q' hq').data.neg ∪ (X.glued q' hq').data.pos, ∀ s t : ℝ, 0 < s → ((X.glued q' hq').data.a ((X.glued q' hq').dom.polar (φ z) (s, t)), (X.glued q' hq').data.u ((X.glued q' hq').dom.polar (φ z) (s, t))) =
      stdRho ((X.glued q' hq').data.orbit z) (endSign (X.glued q' hq').data z) L (fun p => ((X.glued q hq).data.a (e.φ ((X.glued q' hq').dom.polar (φ z) p)), (X.glued q hq).data.u (e.φ ((X.glued q' hq').dom.polar (φ z) p)))) (s, t) := fun z hz s t hs => by
    obtain ⟨w, hw, rfl⟩ := (mem_free_iff hq').1 hz
    have hpol : ∀ p : ℝ × ℝ, (X.glued q' hq').dom.polar (φ (X.pr q' w)) p = X.pr q' ((X.𝓕.𝔅.free w hw).symm (extMap hO Γ' τ w (expPolar (p.1 + a, p.2)))) := fun p => by
      rw [NodedSurface.polar, (hφ w hw).2.2.2, hρa, scale_expPolar]
    simp only [hpol, he]
    obtain ⟨v, v1, v2⟩ := hin w hw
    have hζ : ∀ p : ℝ × ℝ, 0 < p.1 → ‖expPolar (p.1 + a, p.2)‖ ≤ 1 := fun p hp => by
      rw [General.norm_expPolar']; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    obtain ⟨P, hP⟩ := X.hB.exists_orbit (mem_punct_of_free hw)
    have ho : (X.glued q' hq').data.orbit (X.pr q' w) = some P := (glueBuilding_orbit (MultiDisks.core_subset_dom (free_mem_core hw q'))).trans hP
    rw [ho, endSign_glued hr hq' hw]
    have h1 := v2 (expPolar (s + a, t)) (expPolar_ne_zero' _) (hζ (s, t) hs)
    rw [hP, rhoZ_scale P (endSgn X.B w) L a v (s, t)] at h1
    refine h1.trans (stdRho_congr_pos _ _ hL (fun p hp _ => ?_) hs)
    exact v1 _ (expPolar_ne_zero' _) (hζ p hp)
  have hAlong : BuildingData.AgreesAlong e (X.glued q' hq').data (X.glued q hq).data univ := agreesAlong_surfIso (q := q) (q' := q') hq hq' e1 e he (fun y _ _ h => absurd (mem_univ _) h) hdom
  have hdi := hφ.isDiscs hg
  have hco : ∀ z ∈ (X.glued q' hq').data.neg ∪ (X.glued q' hq').data.pos, ∃ hz : (X.glued q' hq').dom.IsHolChart (φ z) z, d (X.glued q' hq') z = Perturbation.DiscAt.mk (CoordAt.ofChart hz) := fun z hz => let ⟨h1, h2⟩ := hcoord z hz; ⟨h1, h2.1⟩
  have hex := Decomposition.ofIso_isExact (α := X.glued q hq) (β := X.glued q' hq') (S := univ) (N := normDiscs X d σ q' hq') stdRho L d e hAlong φ hdi hco hmap hend hcoord fun z hz y hy h1 h2 => hφ.clean hg hz hy h1 h2
  refine ⟨q', hq', hU', ⟨hdom.symm, e', fun y _ => he' y, ?_⟩, Decomposition.ofIso stdRho L d e hAlong φ hdi hco hmap hend,
    hex, fun y _ => he y⟩
  -- the agreement to the depth `ℓ`
  refine agreesAlong_surfIso (q := q') (q' := q) hq' hq e1.symm e' he' (fun y hy hp hy' => ?_) hdom.symm
  have hy₂ : ∃ y₂ ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q.1), X.pr q y₂ = X.pr q y ∧ y₂ ∉ discPart (X := X.Srf) X.𝓕.𝔅.chart (X.B.neg ∪ X.B.pos) ℓ := by
    by_contra h
    push Not at h
    exact hy' fun y₂ h1 h2 => h y₂ h1 h2
  obtain ⟨y₂, h1, h2, h3⟩ := hy₂
  have hp₂ : y₂ ∉ X.B.punct := fun h => hp ((glueBuilding_mem_punct (mem_glueDom hq) hy).1 ((congrArg (· ∈ (X.glued q hq).data.punct) h2).mp ((glueBuilding_mem_punct (mem_glueDom hq) h1).2 h)))
  have h4 := hsame y₂ (hdom ▸ h1) hp₂ fun w hw ζ hζ hyζ => by
    have hζ0 : ζ ≠ 0 := fun h => hp₂ (by rw [hyζ, h, free_symm_zero]; exact mem_punct_of_free hw)
    obtain ⟨p, rfl⟩ := General.exists_expPolar hζ0
    have h5 : Real.exp (-2 * Real.pi * ℓ) ≤ ‖expPolar p‖ := by
      by_contra h6
      push Not at h6
      have h7 := X.𝓕.𝔅.free_target w hw (mem_closedBall_zero_iff.2 hζ)
      refine h3 ⟨w, hw, ?_, ?_⟩
      · rw [chart_free hw, hyζ]; exact (X.𝓕.𝔅.free w hw).map_target h7
      · rw [chart_free hw, hyζ, (X.𝓕.𝔅.free w hw).right_inv h7]; exact h6
    rw [General.norm_expPolar', Real.exp_le_exp] at h5
    rw [General.norm_expPolar', Real.exp_le_one_iff] at hζ
    rw [extMap_free τ hw]
    exact hℓ₁ ⟨w, hw⟩ (L + a) (b3 _) τ c3 p (by nlinarith [Real.pi_pos]) (le_max_of_le_left (by nlinarith [Real.pi_pos]))
  have h5 : X.pr q' y₂ = X.pr q' y := by rw [← he', ← he', h2]
  have h6 : mval q' hq' y = mval q hq y := by
    have g1 : mval q' hq' y₂ = mval q' hq' y := by unfold mval; rw [h5]
    have g2 : mval q hq y₂ = mval q hq y := by unfold mval; rw [h2]
    rw [← g1, ← g2, h4]
  have g3 := congrArg Prod.snd h6
  have g4 := congrArg Prod.fst h6
  exact ⟨g3, g4⟩

end SFT.Perturbation
