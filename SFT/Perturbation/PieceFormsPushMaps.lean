import SFT.Perturbation.PieceFormsDepth
import SFT.Perturbation.PieceFormsFibre
import SFT.Perturbation.PieceFormsReadChange

/-!
# The push-forward of forms from the pieces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2, 11.3, 12.3 and 13; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6; blueprint for the consistent perturbations, D1.7 (κ4).

* `Decomposition.exists_pushFun`: if a vector `v` reads the multiples `c η` of a form `η` at the images of the points of a core, and vanishes off this image, then it reads a function `θ`, and every form with the values of `θ` is the form `η`, cut off in the core.
* `PieceInput.mem_zone_of_partner`: the set on which a form along a piece is needed.
* **`PieceInput.hasPushMaps`**: the operators `P_b(τ, x)` from the forms along the pieces to the fibre over `x`; the form of `P_b(τ, x) v` is the push-forward of the form which is read by `v`, cut off in the core beyond the depth `ℓ`.
* **`hasPieceForms`** (κ4): the transport of forms from the pieces, for all buildings and all fields of discs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q]

/-! ## 1. The function which is read -/

/-- **The function which is read by a push-forward.** Let `v` read `c(t) η(t)` at the image of a point `t` of the core of `β_b`, `c(t) = 1` at depth `≤ ℓ`, and let `v` vanish off the image of the core. Then `v` reads a function `θ` along `α`, which is `0` at the punctures and nodal points, and every form with the values of `θ` is
`η`, cut off in the core. -/
theorem _root_.SFT.Decomposition.exists_pushFun {K : Type} {L ℓ : ℝ} {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} (A : CenterFam δ) {p : A.Sp 0} (h : A.Nice p) (D : Decomposition stdRho L d β (A.glued p h.mem)) (hℓ : ℓ ≤ L) (b : K) (η : (β b).Forms) {N : ℕ} {emb : Q → RN N}
    (he : IsProperEmbedding E emb) (v : (A.Wt.cform (mulI_mulI (V := RN N)) 2 le_rfl) 0) (hs : ∀ t ∈ D.core b, Surjective (tm (β b).dom (A.glued p h.mem).dom (fun y => D.Θ ⟨b, y⟩) t))
    (h1 : ∀ t ∈ D.core b, ∃ c : ℝ, (t ∈ D.depthLE ℓ b → c = 1) ∧ (c ≠ 0 → (t ∈ ((β b).ends δ).pts ↔ D.Θ ⟨b, t⟩ ∈ (A.side p h).W₁.pts)) ∧
      ∀ y' ∈ (A.side p h).mid, A.pr p y' = D.Θ ⟨b, t⟩ → y' ∉ A.Wt.pts → ∀ w w', (A.side p h).Dπ y' w' = tm (β b).dom (A.glued p h.mem).dom (fun y => D.Θ ⟨b, y⟩) t w →
        evLin mulI_mulI A.Wt 2 le_rfl 0 v y' (shiftJ A.Srf.j (A.side p h).κ y' w') = c • embC emb J.Jtilde ((β b).data.u t) (η.down.1 t w))
    (h2 : ∀ y' ∈ (A.side p h).mid, (∀ t ∈ D.core b, D.Θ ⟨b, t⟩ ≠ A.pr p y') → evLin mulI_mulI A.Wt 2 le_rfl 0 v y' = 0) :
    ∃ θ : (A.glued p h.mem).dom.S → E2 →L[ℝ] ℝ × E, (∀ t ∈ (A.side p h).W₁.pts, θ t = 0) ∧ ReadsOn A h emb univ v θ ∧ ∀ θ' : (A.glued p h.mem).Forms, (∀ t w, θ'.eval t w = θ t w) → D.IsPushForm b ℓ η θ' := by
  have hpts : ∀ y' ∈ (A.side p h).mid, (A.pr p y' ∈ (A.side p h).W₁.pts ↔ y' ∈ A.Wt.pts) := fun y' hy' => (A.side p h).G.pts y' ((A.side p h).mid_subset hy')
  have hη : ∀ t ∈ ((β b).ends δ).pts, η.down.1 t = 0 := η.down.2.1.zero
  have hu : ∀ t ∈ D.core b, t ∉ ((β b).ends δ).pts → (β b).data.u t = (A.glued p h.mem).data.u (D.Θ ⟨b, t⟩) := fun t ht htp => D.u_eq ht fun h => htp (((β b).mem_pts_ends).2 (Or.inl h))
  have key : ∀ x : (A.glued p h.mem).dom.S, ∃ T : E2 →L[ℝ] ℝ × E, (x ∈ (A.side p h).W₁.pts → T = 0) ∧ ∀ y' ∈ (A.side p h).mid, y' ∉ A.Wt.pts → A.pr p y' = x → ∀ w',
      evLin mulI_mulI A.Wt 2 le_rfl 0 v y' (shiftJ A.Srf.j (A.side p h).κ y' w') = embC emb J.Jtilde ((A.glued p h.mem).data.u x) (T ((A.side p h).Dπ y' w')) := fun x => by
    by_cases hx : x ∈ (A.side p h).W₁.pts
    · exact ⟨0, fun _ => rfl, fun y' hy' hyp hπ => absurd ((hpts y' hy').1 (hπ ▸ hx)) hyp⟩
    by_cases hex : ∃ t ∈ D.core b, D.Θ ⟨b, t⟩ = x
    · obtain ⟨t, ht, rfl⟩ := hex
      obtain ⟨c, -, c2, c3⟩ := h1 t ht
      obtain ⟨r, hr⟩ := (tm (β b).dom (A.glued p h.mem).dom (fun y => D.Θ ⟨b, y⟩) t).toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (hs t ht))
      have hr' : ∀ w, tm (β b).dom (A.glued p h.mem).dom (fun y => D.Θ ⟨b, y⟩) t (r w) = w := fun w => LinearMap.congr_fun hr w
      refine ⟨c • (η.down.1 t ∘L r.toContinuousLinearMap), fun h => absurd h hx, fun y' hy' hyp hπ w' => ?_⟩
      rw [c3 y' hy' hπ hyp (r ((A.side p h).Dπ y' w')) w' (hr' _).symm]
      by_cases htp : t ∈ ((β b).ends δ).pts
      · have hc : c = 0 := by
          by_contra hc
          exact hx ((c2 hc).1 htp)
        rw [hc]; simp
      · rw [hu t ht htp, ← map_smul]; rfl
    · push Not at hex
      refine ⟨0, fun _ => rfl, fun y' hy' _ hπ w' => ?_⟩
      rw [h2 y' hy' fun t ht => hπ.symm ▸ hex t ht]; simp
  choose θ t1 t2 using key
  refine ⟨θ, t1, fun y' _ hyp hy' w' => t2 _ y' hy' hyp rfl w', fun θ' hθ' => ?_⟩
  -- the values at the image of the core
  have hval : ∀ t ∈ D.core b, D.Θ ⟨b, t⟩ ∉ (A.side p h).W₁.pts → ∀ c : ℝ, (c ≠ 0 → (t ∈ ((β b).ends δ).pts ↔ D.Θ ⟨b, t⟩ ∈ (A.side p h).W₁.pts)) → (∀ y' ∈ (A.side p h).mid, A.pr p y' = D.Θ ⟨b, t⟩ → y' ∉ A.Wt.pts → ∀ w w', (A.side p h).Dπ y' w' = tm (β b).dom (A.glued p h.mem).dom (fun y => D.Θ ⟨b, y⟩) t w →
      evLin mulI_mulI A.Wt 2 le_rfl 0 v y' (shiftJ A.Srf.j (A.side p h).κ y' w') = c • embC emb J.Jtilde ((β b).data.u t) (η.down.1 t w)) → ∀ w, θ (D.Θ ⟨b, t⟩) (tm (β b).dom (A.glued p h.mem).dom (fun y => D.Θ ⟨b, y⟩) t w) = c • η.down.1 t w := fun t ht hx c c2 c3 w => by
    obtain ⟨y', hy', hπ⟩ := ((A.side p h).G.cover_mid (A.side p h).ha).surj (D.Θ ⟨b, t⟩)
    have hπ' : A.pr p y' = D.Θ ⟨b, t⟩ := hπ
    have hyp : y' ∉ A.Wt.pts := fun h' => hx (hπ' ▸ (hpts y' hy').2 h')
    obtain ⟨w', hw'⟩ := ((A.side p h).Dπ_bijective ((A.side p h).mid_subset hy')).2 (tm (β b).dom (A.glued p h.mem).dom (fun y => D.Θ ⟨b, y⟩) t w)
    have a1 := (t2 _ y' hy' hyp hπ' w').symm.trans (c3 y' hy' hπ' hyp w w' hw')
    rw [hw'] at a1
    refine embC_injective he _ _ (a1.trans ?_)
    by_cases htp : t ∈ ((β b).ends δ).pts
    · have hc : c = 0 := by
        by_contra hc
        exact hx ((c2 hc).1 htp)
      rw [hc]; simp
    · rw [hu t ht htp, map_smul]
  refine ⟨fun t ht w => ?_, fun t ht => ?_, fun x hx w => ?_⟩
  · have ht' : t ∈ D.core b := D.depthLE_mono hℓ b ht
    obtain ⟨c, c1, c2, c3⟩ := h1 t ht'
    obtain rfl := c1 ht
    refine (hθ' _ _).trans ?_
    by_cases hx : D.Θ ⟨b, t⟩ ∈ (A.side p h).W₁.pts
    · have e1 : η.eval t w = 0 := by
        change η.down.1 t w = 0
        rw [hη t ((c2 one_ne_zero).2 hx)]; rfl
      rw [t1 _ hx, e1]; rfl
    · exact (hval t ht' hx 1 c2 c3 w).trans (one_smul _ _)
  · obtain ⟨c, -, c2, c3⟩ := h1 t ht
    by_cases hx : D.Θ ⟨b, t⟩ ∈ (A.side p h).W₁.pts
    · refine ⟨0, fun w => (hθ' _ _).trans ?_⟩
      rw [t1 _ hx, zero_smul]; rfl
    · exact ⟨c, fun w => (hθ' _ _).trans (hval t ht hx c c2 c3 w)⟩
  · refine (hθ' _ _).trans ?_
    by_cases hxp : x ∈ (A.side p h).W₁.pts
    · rw [t1 _ hxp]; rfl
    obtain ⟨y', hy', hπ⟩ := ((A.side p h).G.cover_mid (A.side p h).ha).surj x
    have hπ' : A.pr p y' = x := hπ
    obtain ⟨w', rfl⟩ := ((A.side p h).Dπ_bijective ((A.side p h).mid_subset hy')).2 w
    refine embC_injective he _ _ ((t2 x y' hy' (fun h' => hxp (hπ' ▸ (hpts y' hy').2 h')) hπ' w').symm.trans ?_)
    rw [h2 y' hy' fun t ht => hπ'.symm ▸ hx t ht]; simp

/-! ## 2. The points at which a form along a piece is needed -/

namespace PieceInput

section Zone

variable {X : ChartData δ} {K : Type} {𝔛 : PieceInput X K} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ} {Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀}
  {z : Λ × X.Sp 0} [Nonempty Q] [Finite K]

/-- The discs at the nodal points of a piece lie in every zone: they do not meet the discs at the ends of the piece. -/
theorem mem_zone_of_neck (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hO : ∀ c, rawPar S z c ∈ OΛ c) {b : K} (e : (𝔛.fam b).Srf.nodes × Bool) {ζ : ℂ} (hζ : ‖ζ‖ < 1) (r : ℝ) : 𝔛.e b (((𝔛.fam b).Nk.φ e).symm ζ) ∈ 𝔛.zone Γf S b 𝔛.outer z r := by
  obtain ⟨c', x', h1⟩ : ∃ c', ∃ x' : nodalPts (𝔛.Y' b c'), (𝔛.fam b).Nk.pt e = ⟨c', x'.1⟩ := by
    have h : (𝔛.fam b).Nk.pt e ∈ (𝔛.fam b).Srf.nodalPts := nodePt_nodal (𝔛.hC b) e
    exact ⟨_, ⟨_, mem_nodalPts_sigma.1 h⟩, rfl⟩
  have h2 : ((𝔛.fam b).Nk.φ e).symm ζ = ((𝔛.𝓕' b).𝔅.chart (RawEnd.pt (.inl ⟨c', x'⟩ : RawEnd (𝔛.C b)))).symm ζ := congrArg (fun v => ((𝔛.𝓕' b).𝔅.chart v).symm ζ) h1
  have h3 : ((𝔛.fam b).Nk.φ e).symm ζ ∈ (𝔛.pieceDiscs b).D (.inl ⟨c', x'⟩) := (mem_discsAt_iff RawEnd.pt_mem).2 ⟨ζ, hζ, h2.symm⟩
  obtain ⟨i, x, -, h4, -⟩ := RawEnd.map_inl (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) X.hB x'
  have h4' : RawEnd.map (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) (.inl ⟨c', x'⟩) = .inl ⟨i, x⟩ := h4
  have h5 := (disc_inner (S := S) h𝔇 hO ⟨c', x'⟩ _).1.2 h3
  rw [h4'] at h5
  exact zone'_subset_zone ((disc_subset_zone' (S := S) (r := r) h𝔇 hO (fun h => h ⟨b, _, h4'⟩) h5 ⟨_, rfl⟩).1 h5)

/-- **The other representatives of a point in the zone lie in the zone.** -/
theorem mem_zone_of_partner (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hO : ∀ c, rawPar S z c ∈ OΛ c) {b : K} {q : (𝔛.fam b).Sp 0} (hq : (𝔛.fam b).Nice q) {r : ℝ} {y y₁ : (𝔛.fam b).Srf.S} (hy : y ∈ ((𝔛.fam b).side q hq).dom) (hy₁ : y₁ ∈ ((𝔛.fam b).side q hq).dom)
    (h : 𝔛.e b y₁ ∈ 𝔛.zone Γf S b 𝔛.outer z r) (hπ : (𝔛.fam b).pr q y₁ = (𝔛.fam b).pr q y) : 𝔛.e b y ∈ 𝔛.zone Γf S b 𝔛.outer z r := by
  rcases ((𝔛.fam b).side q hq).G.inj y₁ hy₁ y hy hπ with h1 | ⟨i, hi, β, s, t, s1, s2, p1, p2⟩
  · exact h1 ▸ h
  have p2' : y = ((𝔛.fam b).Nk.φ (i, !β)).symm (expPolar (glLength (hatPar q.1 i) - s, glTwist (hatPar q.1 i) - t)) := p2
  have s2' : s < glLength (hatPar q.1 i) := s2
  rw [p2']
  exact mem_zone_of_neck h𝔇 hO _ (by rw [GWMemoir.norm_expPolar]; exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])) r

/-- The zone of the piece for `r > 0` contains no free puncture. -/
theorem notMem_free_of_zone (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hO : ∀ c, rawPar S z c ∈ OΛ c) {b : K} {r : ℝ} (hr : 0 < r) {y : (𝔛.fam b).Srf.S} (hy : 𝔛.e b y ∈ 𝔛.zone Γf S b 𝔛.outer z r) : y ∉ (𝔛.C b).neg ∪ (𝔛.C b).pos := fun hyf => by
  have hcent := isCentre_discsAt (𝔅 := X.𝓕.𝔅) (RawEnd.pt_mem (B := X.B)) (isDiscMap_raw (𝓕 := X.𝓕) (D := D) Γf Γf' hO h𝔇.inv)
  obtain ⟨x, hx⟩ := RawEnd.exists_pt (B := X.B) (IsRestr_mem (𝔛.hC b) (𝔛.hR b) (𝔛.hI b) (Or.inl (mem_punct_of_free hyf)))
  have h2 := hy.2 x (outer_of_free hyf hx) (hx ▸ hcent.1 x (mem_univ _))
  have h3 : (rawDiscs S Γf z).h x x.pt = 0 := hcent.2 x (mem_univ _)
  rw [← hx, h3, norm_zero] at h2
  exact absurd h2 (not_le.2 hr)

/-- The map of the surfaces which is given by the representatives has bijective differentials. -/
theorem PiecePt.tm_surjective {b : K} {V : Set (𝔛.fam b).Srf.S} {R : ℝ} (t : 𝔛.PiecePt Γf S b V R) (ht : t.emb.V = (𝔛.fam b).pr t.q '' {y | y ∈ V ∧ 𝔛.e b y ∈ (rawPairs X.B (rawConst S t.z)).dom (rawDiscs S Γf t.z) R univ}) {q : (𝔛.fam b).Sp 0} (h : t.q = q) (hz : X.toFam.Nice t.z.2) (hq : (𝔛.fam b).Nice q)
    (Θ : ((𝔛.fam b).side q hq).S₁.S → (X.toFam.side t.z.2 hz).S₁.S) (hΘ : ∀ y, 𝔛.e b y ∈ (rawPairs X.B (rawConst S t.z)).dom (rawDiscs S Γf t.z) R univ → ∀ y', RawTo S t.z (𝔛.e b y) y' → Θ ((𝔛.fam b).pr q y) = X.toFam.pr t.z.2 y')
    {y : (𝔛.fam b).Srf.S} (hy : 𝔛.e b y ∈ (rawPairs X.B (rawConst S t.z)).dom (rawDiscs S Γf t.z) R univ) (hyV : y ∈ V) : Surjective (tm ((𝔛.fam b).side q hq).S₁ (X.toFam.side t.z.2 hz).S₁ Θ ((𝔛.fam b).pr q y)) := by
  subst h
  have h1 : (𝔛.fam b).pr t.q y ∈ t.emb.V := by rw [ht]; exact ⟨y, ⟨hyV, hy⟩, rfl⟩
  have h2 : Θ =ᶠ[𝓝 ((𝔛.fam b).pr t.q y)] t.emb.Θ := by
    filter_upwards [t.emb.isOpen.mem_nhds h1] with s hs
    rw [ht] at hs
    obtain ⟨y₁, ⟨g1, g2⟩, rfl⟩ := hs
    obtain ⟨y', hy'⟩ := exists_rawTo (S := S) t.z (𝔛.e b y₁)
    exact (hΘ y₁ g2 y' hy').trans (t.raw y₁ g1 g2 y' hy').2.2.symm
  exact ((t.emb.isLocalHolIso h1).congr h2).tm_surjective

/-- **The map `Θ` is a local isomorphism on the zones**, for `z = (τ, p)` near `(τ₀, centre)`. -/
theorem eventually_tm_surjective (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (b : K) {R r : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) (hRS : ∀ c, R ≤ (S c).r) (hr : 0 < r) (hr1 : r ≤ 1) : ∀ᶠ z in 𝓝 (τ₀, X.center), z.2 ∈ X.O → ∀ (hz : X.toFam.Nice z.2) (q : ∀ b, (𝔛.fam b).Sp 0), 𝔛.IsPar S z q → ∀ (hq : (𝔛.fam b).Nice (q b))
    (Θ : ((𝔛.fam b).side (q b) hq).S₁.S → (X.toFam.side z.2 hz).S₁.S), (∀ y, 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ → ∀ y', RawTo S z (𝔛.e b y) y' → Θ ((𝔛.fam b).pr (q b) y) = X.toFam.pr z.2 y') →
      ∀ y, 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ → 𝔛.e b y ∈ 𝔛.zone Γf S b 𝔛.outer z r → Surjective (tm ((𝔛.fam b).side (q b) hq).S₁ (X.toFam.side z.2 hz).S₁ Θ ((𝔛.fam b).pr (q b) y)) := by
  have h0 : ∀ c, rawPar S (τ₀, X.center) c ∈ OΛ c := (eventually_rawPar_mem S).self_of_nhds
  let V : Set (𝔛.fam b).Srf.S := 𝔛.e b ⁻¹' 𝔛.zone' Γf S b 𝔛.outer (τ₀, X.center) (r / 2)
  have hV : IsOpen V := (isOpen_zone' (S := S) h𝔇 h0 (by linarith)).preimage (𝔛.hR b).emb.continuous
  have hVf : ∀ y ∈ closure V, y ∉ (𝔛.C b).neg ∪ (𝔛.C b).pos := fun y hy => by
    have h1 : closure V ⊆ 𝔛.e b ⁻¹' 𝔛.zone Γf S b 𝔛.outer (τ₀, X.center) (r / 2) := closure_minimal (preimage_mono zone'_subset_zone) ((isClosed_zone (S := S) h𝔇 h0).preimage (𝔛.hR b).emb.continuous)
    exact notMem_free_of_zone h𝔇 h0 (half_pos hr) (h1 hy)
  filter_upwards [eventually_piecePt (S := S) h𝔇 hV hVf hR0 hR1 hRS, eventually_zone (S := S) (r' := 3 / 4 * r) (r := r) h𝔇 (by linarith)] with z a1 a2 hp hz q hq hnq Θ hΘ y hy hyz
  obtain ⟨t, rfl, t2, t3⟩ := a1 hp q hq hnq
  exact t.tm_surjective t3 t2 hz hnq Θ hΘ hy (zone_subset_zone' (by linarith) ((a2 b _).1 hyz))

end Zone

/-! ## 3. The operators -/

section Main

variable {X : ChartData δ} {K : Type} (𝔛 : PieceInput X K)

set_option maxHeartbeats 1600000 in
/-- **The push-forward of forms from the pieces** (`HasPushMaps`), for every chart `X` with data for the bundle of forms and with families at the pieces of its centre. The operators `P_b(τ, x)` are the operators of `exists_pushCore` for the radii `r₂ = ρ e^{-2πℓ}`, `r₁ = ρ e^{-2π(ℓ+1)}`, `r₀ = ρ e^{-2πL}`, `ρ = e^{-σ}`, `ℓ ≥ 0`,
followed by the operators onto the fibres. The set `K₁`, on which a form along a piece is needed, is the set `|h_x| ≥ r₁` for the parameter `(τ₀, centre)`. -/
theorem hasPushMaps [Finite K] [Nonempty Q] (DX : X.FormData) {R : ∀ b, (NodedSurface.sigma (𝔛.fam b).Y).S → (NodedSurface.sigma X.Y).S → Prop}
    (hR : ∀ b y, y ∉ (𝔛.C b).punct ∪ (NodedSurface.sigma (𝔛.Y' b)).nodalPts → R b y (𝔛.e b y)) : HasPushMaps stdRho X DX 𝔛.fam R := by
  intro Λ _ _ _ G τ₀ hG
  obtain ⟨OΛ, D, Γf, Γf', S, 𝒞, Ec, h𝔇, -, -, -, hev⟩ := 𝔛.exists_pieceMaps_par hR hG
  choose R₀ hR₀ _ hpush using fun b => exists_pushCore (S := S) h𝔇 b
  obtain ⟨rS, hrS, hrS'⟩ : ∃ r > 0, ∀ c, r ≤ (S c).r := by
    have : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c, r ≤ (S c).r := eventually_all.2 fun c => nhdsWithin_le_nhds ((eventually_lt_nhds (S c).r_pos).mono fun _ a => a.le)
    obtain ⟨r, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨r, b, a⟩
  have h0 : ∀ c, rawPar S (τ₀, X.center) c ∈ OΛ c := (eventually_rawPar_mem S).self_of_nhds
  filter_upwards [hev, Real.tendsto_exp_neg_atTop_nhds_zero.eventually ((eventually_lt_nhds hrS).and (eventually_all.2 fun b => eventually_lt_nhds (hR₀ b))), eventually_ge_atTop 0] with σ ⟨M, hM⟩ ⟨hσ1, hσ2⟩ hσ0
  refine ⟨M, fun ℓ 𝒩 => ?_⟩
  have hρ := Real.exp_pos (-σ)
  have hρ1 : Real.exp (-σ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  generalize Real.exp (-σ) = ρ at hM hσ1 hσ2 hρ hρ1
  have hℓ0 : 0 ≤ max ℓ 0 := le_max_right _ _
  have hr₁ : 0 < ρ * Real.exp (-2 * Real.pi * (max ℓ 0 + 1)) := by positivity
  have hr₁₂ : ρ * Real.exp (-2 * Real.pi * (max ℓ 0 + 1)) < ρ * Real.exp (-2 * Real.pi * max ℓ 0) := mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])) hρ
  have hr₂ : ρ * Real.exp (-2 * Real.pi * max ℓ 0) ≤ 1 := mul_le_one₀ hρ1 (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))
  refine ⟨fun b => 𝔛.e b ⁻¹' 𝔛.zone Γf S b 𝔛.outer (τ₀, X.center) (ρ * Real.exp (-2 * Real.pi * (max ℓ 0 + 1))),
    fun b => ⟨(isClosed_zone (S := S) h𝔇 h0).preimage (𝔛.hR b).emb.continuous, fun y hy => notMem_free_of_zone h𝔇 h0 hr₁ hy⟩, ?_⟩
  filter_upwards [hM 𝒩, eventually_ge_atTop (max ℓ 0 + 1), eventually_all.2 fun b => M.near b _ (𝔛.fam b).eventually_nice] with L c1 hL c2
  have hL0 : 0 ≤ L := by linarith
  have hr₀ : 0 < ρ * Real.exp (-2 * Real.pi * L) := by positivity
  have hr₀₁ : ρ * Real.exp (-2 * Real.pi * L) ≤ ρ * Real.exp (-2 * Real.pi * (max ℓ 0 + 1)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])) hρ.le
  choose N B n1 n2 n3 n4 using fun b => hpush b (1 / 2 * ρ) (by positivity) (by linarith [hσ2 b]) _ _ _ hr₀ hr₀₁ hr₁₂ hr₂ (mulI_mulI (V := RN X.N))
  obtain ⟨N₀, P₀, p1, p2, p3, p4⟩ := DX.exists_fibreOp
  have hRS : ∀ c, 1 / 2 * ρ ≤ (S c).r := fun c => by linarith [hrS' c]
  obtain ⟨O, o1, o2, o3⟩ := _root_.mem_nhds_iff.1 (c1.and ((eventually_all.2 c2).and ((eventually_all.2 fun b => (n1 b).mem_nhds (n2 b)).and ((eventually_isValued (Γf := Γf) S h𝔇 hρ hRS L).and
    ((eventually_all.2 fun b => eventually_tm_surjective (S := S) h𝔇 b (R := 1 / 2 * ρ) (by positivity) (by linarith) hRS hr₀ (hr₀₁.trans (hr₁₂.le.trans hr₂))).and
      ((continuous_snd.tendsto (τ₀, X.center)).eventually (p1.mem_nhds p2)))))))
  have hquad : ∀ {O : Set (Λ × X.Sp 0)}, IsOpen O → IsRelOpenInQuadrant ((ScBanach.const Λ).prod X.Sp) {q | ∀ m, 0 ≤ q.2.1.1 m} (O ∩ {q | ∀ m, 0 ≤ q.2.1.1 m}) := fun {O} hO => by
    have h1 := (isPartialQuadrant_univ (ScBanach.const Λ)).prod (X.𝓕.isPartialQuadrant_PSp (N := X.N) (hB := X.hB))
    have e : ((univ : Set Λ) ×ˢ {p : X.Sp 0 | ∀ m, 0 ≤ p.1.1 m} : Set (Λ × X.Sp 0)) = {q | ∀ m, 0 ≤ q.2.1.1 m} := by ext q; exact and_iff_right (mem_univ _)
    rw [← e]
    exact ⟨h1, O, hO, rfl⟩
  have hquad₀ : IsRelOpenInQuadrant X.Sp {x | ∀ m, 0 ≤ x.1.1 m} (N₀ ∩ {x | ∀ m, 0 ≤ x.1.1 m}) := ⟨X.𝓕.isPartialQuadrant_PSp (N := X.N) (hB := X.hB), N₀, p1, rfl⟩
  refine ⟨O, fun b z => (P₀ z.2).comp (B b z), o2, o3, fun b => ?_, fun z hz hp => ?_⟩
  · have r1 : IsRelOpenInQuadrant ((ScBanach.const Λ).prod X.Sp) univ (N b) := ⟨isPartialQuadrant_univ _, N b, n1 b, (inter_univ _).symm⟩
    have s1 : ScFibMap (E := (ScBanach.const Λ).prod X.Sp) (F := (𝔛.fam b).Wt.cform (mulI_mulI (V := RN X.N)) 2 le_rfl) (F' := X.Fm) (O ∩ {q | ∀ m, 0 ≤ q.2.1.1 m}) fun z => (B b z).comp (ContinuousLinearMap.id ℝ _) :=
      ScFibMap.comp (hquad o2) r1 (isScSmooth_id (hquad o2).isScDomain) (fun z hz => (o1 hz.1).2.2.1 b) (n3 b) (ScFibMap.const (hquad o2) (ScOperator.id _))
    exact ScFibMap.comp (hquad o2) hquad₀ (IsScSmooth.snd (hquad o2).isScDomain (isScSmooth_id (hquad o2).isScDomain)) (fun z hz => ⟨(o1 hz.1).2.2.2.2.2, hz.2⟩) p3 s1
  · obtain ⟨⟨hpar, hO, e1⟩, e2, e3, e4, e5, -⟩ := o1 hz
    obtain ⟨hqO, m, φ, SG, hφ, -, -, e6⟩ := e1 hp
    have hnz : X.toFam.Nice z.2 := CenterFam.nice_toFam DX hp
    have hnq : ∀ b, (𝔛.fam b).Nice (M.Q L b z) := fun b => e2 b (hqO b)
    refine ⟨hnq, fun d hd => ?_⟩
    obtain ⟨-, Dec, f1, f2, f3, -, f4⟩ := e6 d hd
    refine ⟨Dec, f1, f2, fun b η v hv => ?_⟩
    have V := e4 hp SG.Θr SG.raw SG.rawGluing
    have hφ' : IsRawCharts Γf S ρ z (fun b => M.Q L b z) Dec.φ := f4 ▸ hφ
    -- the ends of the members
    have hfree : ∀ {e : Σ b, ((𝔛.fam b).surf (M.Q L b z)).S}, e ∈ rawFree (𝔛 := 𝔛) (fun b => M.Q L b z) ↔ e ∈ freeEnds (fun b => (𝔛.fam b).glued (M.Q L b z) (hnq b).mem) := fun {e} => by
      obtain ⟨b, t⟩ := e
      change _ ↔ t ∈ ((𝔛.fam b).glued (M.Q L b z) (hnq b).mem).data.neg ∪ ((𝔛.fam b).glued (M.Q L b z) (hnq b).mem).data.pos
      rw [CenterFam.free_glued]
      constructor
      · rintro ⟨b', y, hy, h⟩
        obtain ⟨rfl, h⟩ := Sigma.mk.inj h
        obtain rfl := eq_of_heq h
        exact mem_image_of_mem _ hy
      · rintro ⟨y, hy, rfl⟩
        exact ⟨b, y, hy, rfl⟩
    have hrep : ∀ M₀, 0 ≤ M₀ → M₀ ≤ L → ∀ t ∈ Dec.depthLE M₀ b, ∃ y, 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) (1 / 2 * ρ) univ ∧ 𝔛.e b y ∈ 𝔛.zone Γf S b 𝔛.outer z (ρ * Real.exp (-2 * Real.pi * M₀)) ∧ (𝔛.fam b).pr (M.Q L b z) y = t := fun M₀ h1 h2 t ht =>
      𝔛.exists_zoneRep_of_depth h𝔇 V hρ hρ1 hL0 hpar hφ' h1 h2 b fun e he => ht e (hfree.1 he)
    have hcore : ∀ y, 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) (1 / 2 * ρ) univ → 𝔛.e b y ∈ 𝔛.zone Γf S b 𝔛.outer z (ρ * Real.exp (-2 * Real.pi * L)) → (𝔛.fam b).pr (M.Q L b z) y ∈ Dec.core b := fun y h1 h2 e he =>
      𝔛.depth_of_zone h𝔇 hO hρ hρ1 hpar hφ' h1 h2 e (hfree.2 he)
    let Θ : ((𝔛.fam b).side (M.Q L b z) (hnq b)).S₁.S → (X.toFam.side z.2 hnz).S₁.S := fun t => Dec.Θ ⟨b, t⟩
    have hΘ : ∀ y, 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) (1 / 2 * ρ) univ → ∀ y', RawTo S z (𝔛.e b y) y' → Θ ((𝔛.fam b).pr (M.Q L b z) y) = X.toFam.pr z.2 y' := fun y hy y' hy' =>
      (f3 b _).trans ((SG.eq b y hy).2.trans (SG.raw _ _ hy'))
    let ζ : ((𝔛.fam b).side (M.Q L b z) (hnq b)).S₁.S → E2 →L[ℝ] Cx (RN X.N) := fun x => embC X.L.emb J.Jtilde (((𝔛.fam b).glued (M.Q L b z) (hnq b).mem).data.u x) ∘L η.down.1 x
    have hζ : ∀ x w, ζ x (((𝔛.fam b).side (M.Q L b z) (hnq b)).S₁.j.J x w) = -mulI (RN X.N) (ζ x w) := fun x w => by
      have h1 : η.down.1 x (((𝔛.fam b).glued (M.Q L b z) (hnq b).mem).dom.j.J x w) = -J.Jtilde (((𝔛.fam b).glued (M.Q L b z) (hnq b).mem).data.u x) (η.down.1 x w) := by
        by_cases hx : x ∈ (((𝔛.fam b).glued (M.Q L b z) (hnq b).mem).ends δ).pts
        · have h0 : η.down.1 x = 0 := η.down.2.1.zero x hx
          rw [h0]; simp
        · exact η.down.2.1.anti x hx w
      let u := ((𝔛.fam b).glued (M.Q L b z) (hnq b).mem).data.u x
      exact (congrArg (embC X.L.emb J.Jtilde u) h1).trans ((map_neg _ _).trans (congrArg Neg.neg (embC_apply_J X.L.emb (J := J.Jtilde) J.toCylJ.sq u (η.down.1 x w))))
    obtain ⟨g1, g2⟩ := n4 b z (e3 b) hp hnz (fun b => M.Q L b z) hpar (hnq b) Θ hΘ v ζ hζ fun y hyp hym ⟨y₁, k1, k2, k3⟩ w =>
      hv y (mem_zone_of_partner h𝔇 h0 (hnq b) (((𝔛.fam b).side (M.Q L b z) (hnq b)).mid_subset hym) k1 k2 k3) hyp hym w
    obtain ⟨θ, t1, t2, t3⟩ := Dec.exists_pushFun X.toFam hnz (ℓ := ℓ) (by linarith [le_max_left ℓ 0]) b η DX.proper (B b z v)
      (fun t ht => by
        obtain ⟨y, k1, k2, rfl⟩ := hrep L hL0 le_rfl t ht
        exact e5 b hp hnz (fun b => M.Q L b z) hpar (hnq b) Θ hΘ y k1 k2)
      (fun t ht => by
        obtain ⟨y, k1, k2, k3, k4⟩ : ∃ y, 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) (1 / 2 * ρ) univ ∧ 𝔛.e b y ∈ 𝔛.zone Γf S b 𝔛.outer z (ρ * Real.exp (-2 * Real.pi * L)) ∧ (𝔛.fam b).pr (M.Q L b z) y = t ∧
            (t ∈ Dec.depthLE ℓ b → 𝔛.e b y ∈ 𝔛.zone Γf S b 𝔛.outer z (ρ * Real.exp (-2 * Real.pi * max ℓ 0))) := by
          by_cases hℓ : t ∈ Dec.depthLE ℓ b
          · obtain ⟨y, k1, k2, k3⟩ := hrep _ hℓ0 (by linarith) t (Dec.depthLE_mono (le_max_left ℓ 0) b hℓ)
            exact ⟨y, k1, zone'_subset_zone (zone_subset_zone' (hr₀₁.trans_lt hr₁₂) k2), k3, fun _ => k2⟩
          · obtain ⟨y, k1, k2, k3⟩ := hrep L hL0 le_rfl t ht
            exact ⟨y, k1, k2, k3, fun h => absurd h hℓ⟩
        subst k3
        obtain ⟨c, c1, c2, c3⟩ := g1 y k1 k2
        exact ⟨c, fun h => c1 (k4 h), c2, c3⟩)
      (fun y' hy' h => g2 y' hy' fun y k1 k2 => h _ (hcore y k1 k2))
    obtain ⟨hf, w1⟩ := p4 z.2 hp hnz (B b z v) θ t1 t2
    exact ⟨hf, t3 _ w1⟩

end Main

end PieceInput

/-! ## 4. The transport of forms from the pieces -/

/-- **The transport of forms from the pieces to the buildings near `p`** (κ4): `HasPieceForms` holds for all buildings `p` and all fields of discs `d_b` near the pieces of `p`. -/
theorem hasPieceForms (p : Building H 3 (δ.δ 0).δ) [p.Partition] (db : p.floorPieces → DiscFam δ) : HasPieceForms p db :=
  hasPieceForms_of_pushMaps' (fun p _ _ DX _ 𝔛 _ _ h => by
    have := nonempty_of_building p
    exact 𝔛.hasPushMaps DX.toFormData fun b y _ => (h b y _).2 rfl) p db

end SFT.Perturbation
