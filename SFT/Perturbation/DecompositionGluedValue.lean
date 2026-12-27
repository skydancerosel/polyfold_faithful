import SFT.Perturbation.DecompositionCoord

/-!
# The maps of the pieces and the map of the glued building

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13.

* `eventually_splitV_raw`: `u_z(y)` is the value of the glued map of `p` at `Θ(y)`, shifted by the height of the floor.
* `eventually_raw_notMem`: `Θ(y)` is no puncture, if `y` is none.
* `orbRho_translate`, `stdRho_congr_pos`: the straightening in a multiple of the coordinate, and its dependence on the map for `0 < s ≤ L + 3` only.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

/-! ## 1. The straightening -/

namespace SFT

section Rho

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]

section Orb

variable {C : StdChoice E Q} {P : PeriodicOrbit E Q} {G : StdLoop C P} {ε : ℤ} {L : ℝ} {w w' : ℝ × ℝ → ℝ × Q}

theorem strDom_translate (a : ℝ) : (StrDom G ε L fun p => w (p.1 + a, p.2)) ↔ StrDom G ε (L + a) w :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- **The straightening commutes with the translations in `s`**, if the depth is changed accordingly. -/
theorem orbRho_translate (a : ℝ) (p : ℝ × ℝ) : orbRho G ε L (fun p => w (p.1 + a, p.2)) p = orbRho G ε (L + a) w (p.1 + a, p.2) := by
  by_cases hd : StrDom G ε (L + a) w
  · have h1 : endCyl G ε L (fun p => w (p.1 + a, p.2)) p = endCyl G ε (L + a) w (p.1 + a, p.2) := by
      refine Prod.ext ?_ rfl
      change ε * P.T * p.1 + (sliceMean (L + a) w - ε * P.T * L) = ε * P.T * (p.1 + a) + (sliceMean (L + a) w - ε * P.T * (L + a))
      ring
    rw [orbRho_of_dom ((strDom_translate a).2 hd), orbRho_of_dom hd, joinCyl, h1, joinCyl]
    simp only [show p.1 + a - (L + a) - 2 = p.1 - L - 2 by ring]
  · rw [orbRho, orbRho, if_neg hd, if_neg fun h => hd ((strDom_translate a).1 h)]
    simp only [show min (p.1 + a) (L + a + 1) = min p.1 (L + 1) + a by rw [← min_add_add_right]; congr 1; ring]

theorem orbRho_congr_pos (hL : 0 < L) (h : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ≤ L + 3 → w p = w' p) {p : ℝ × ℝ} (hp : 0 < p.1) : orbRho G ε L w p = orbRho G ε L w' p := by
  have h0 : ∀ t : ℝ, w (L, t) = w' (L, t) := fun t => h _ hL (by change L ≤ L + 3; linarith)
  obtain ⟨h1, h2, h3⟩ := slice_congr (G := G) (ε := ε) h0
  have h4 := (slice_congr (G := G) (ε := ε) fun t => (h0 t).symm).2.2
  by_cases hd : StrDom G ε L w
  · rw [orbRho_of_dom hd, orbRho_of_dom (h3 hd), joinCyl, joinCyl, endCyl, endCyl, h1, h2]
    rcases le_total p.1 (L + 3) with hp' | hp'
    · rw [h p hp hp']
    · simp only [C.isCutoff.zero_of_ge (show 1 ≤ p.1 - L - 2 by linarith), zero_mul, zero_smul]
  · rw [orbRho, orbRho, if_neg hd, if_neg fun h => hd (h4 h)]
    exact h _ (lt_min hp (by linarith)) ((min_le_right _ _).trans (by linarith))

end Orb

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} [HasProperEmbedding E Q] {H : StableHamiltonian E Q n}

/-- **`ρ_L(w)` depends for `s > 0` on `w` for `0 < s ≤ L + 3` only.** -/
theorem stdRho_congr_pos (o : OrbitsStar H) (ε : ℤ) {L : ℝ} (hL : 0 < L) {w w' : ℝ × ℝ → ℝ × Q} (h : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ≤ L + 3 → w p = w' p) {p : ℝ × ℝ} (hp : 0 < p.1) : stdRho o ε L w p = stdRho o ε L w' p := by
  have := nonempty_of_map w
  rcases o with _ | P
  · exact h _ (lt_min hp (by linarith)) ((min_le_right _ _).trans (by linarith))
  · exact orbRho_congr_pos hL h hp

/-- **The straightening in the coordinate `ζ/e^{-2πa}`**: `ρ_{L + a}` in `ζ` is `ρ_L` in the multiple. -/
theorem rhoZ_scale [Nonempty Q] (P : orbits H) (ε : ℤ) (L a : ℝ) (v : ℂ → ℝ × Q) (p : ℝ × ℝ) :
    rhoZ (fun P => stdLoop P.1) (some P : OrbitsStar H) ε (L + a) v (expPolar (p.1 + a, p.2)) = stdRho (some P : OrbitsStar H) ε L (fun p => v (expPolar (p.1 + a, p.2))) p := by
  rw [stdRho_some, orbRho_translate (w := fun p => v (expPolar p))]
  exact orbRhoZ_expPolar _ _ _ _ _

end Rho

end SFT

/-! ## 2. The values of the glued map -/

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {X : ChartData δ} {K : Type} {𝔛 : PieceInput X K} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ} {Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} (S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀)

/-- The glued map of `p`, with values in `ℝ × ℝᴺ`. -/
abbrev gmap (X : ChartData δ) (p : X.Sp 0) : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S → Tgt X.N := glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1

/-- **`u_z(y)` is the value of the glued map at `Θ(y)`**, shifted by the height of the floor of `y`. -/
theorem eventually_splitV_raw : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ (hp : z.2 ∈ X.O) (Θ : (NodedSurface.sigma X.Y).S → (X.glued z.2 hp).dom.S), IsRaw S z hp Θ → ∀ y : (NodedSurface.sigma X.Y).S,
    (∃ q ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.2.1), RawTo S z y q ∧ Θ y = X.pr z.2 q) ∧ splitV X.L X.β S z y = tShift (-gluedShift z.2.1.1 (flo X.hB y)) (gmap X z.2 (Θ y)) := by
  filter_upwards [eventually_all.2 fun c => eventually_splitVal (L := X.L) (β := X.β) (S c) X.hβ (center_glueReg (𝓕 := X.𝓕) X.v₀) (center_famPar (𝓕 := X.𝓕) (hB := X.hB) X.v₀) (X.𝓕.famPar_zero X.v₀ c)] with z a hp Θ hΘ y
  obtain ⟨c, y⟩ := y
  obtain ⟨a1, a2, a3, a4⟩ := a c
  obtain ⟨q, hq, h1⟩ := GluingRel.exists_rep (G := (X.𝓕.T.F c).𝒟.plumb ((X.𝓕.T.F c).c .exponential ((S c).o (splitPar X.𝓕 c z)))) ((S c).map (splitPar X.𝓕 c z) y)
  have hr : RawTo S z ⟨c, y⟩ ⟨c, q⟩ := ⟨c, y, q, rfl, rfl, h1⟩
  have hd : (⟨c, q⟩ : (NodedSurface.sigma X.Y).S) ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.2.1) := by
    have e1 : (X.𝓕.𝔅.𝒟 c).dom (gluePar z.2.1 c) = (X.𝓕.T.F c).𝒟.dom ((X.𝓕.T.F c).c .exponential ((S c).o (splitPar X.𝓕 c z))) := by
      rw [gluePar_eq a1 a2, X.𝓕.discs c, a3]; rfl
    change q ∈ (X.𝓕.𝔅.𝒟 c).dom (gluePar z.2.1 c)
    rw [e1]; exact hq
  refine ⟨⟨_, hd, hr, hΘ _ _ hr⟩, ?_⟩
  rw [hΘ _ _ hr]
  refine (a4 _ y q hq h1).trans (congrArg (tShift _) ?_)
  exact (vecGlue_proj (U := fun y => shiftedMap X.𝓕.𝔅 X.L z.2.1 ⟨c, y⟩) X.hβ hd).symm

variable (Γf) in
/-- **`Θ(y)` is no puncture, if `y` is none.** -/
theorem eventually_raw_notMem {R : ℝ} (h𝔇 : PieceDiscs 𝔛 D Γf Γf') : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ (hp : z.2 ∈ X.O) (Θ : (NodedSurface.sigma X.Y).S → (X.glued z.2 hp).dom.S), IsRaw S z hp Θ →
    IsEndGluing R univ (rawDiscs S Γf z) (rawPairs X.B (rawConst S z)) Θ univ → ∀ y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ, y ∉ X.B.punct → Θ y ∉ (X.glued z.2 hp).data.punct := by
  have hB := X.hB
  filter_upwards [eventually_splitV_raw S, eventually_rawTo_mark (𝓕 := X.𝓕) S X.v₀, eventually_rawTo_node (𝓕 := X.𝓕) S X.v₀, eventually_rawConst_iff (𝓕 := X.𝓕) S X.v₀,
    eventually_all.2 fun c => (tendsto_rawPar (𝓕 := X.𝓕) S X.v₀ c).eventually ((h𝔇.isOpen c).mem_nhds (by have h := parO_center_mem (S c); rw [h.2] at h; exact h.1))] with z a1 a2 a3 a4 a5 hp Θ hΘ G y hy hyp hm
  obtain ⟨⟨q, hq, -, h1⟩, -⟩ := a1 hp Θ hΘ y
  have hqp : q ∈ X.B.punct := (pr_mem_punct hp hq).1 (h1 ▸ hm)
  have hgm := isDiscMap_raw (𝓕 := X.𝓕) (D := D) Γf Γf' a5 h𝔇.inv
  have hdisc := isDiscs_discsAt (𝔅 := X.𝓕.𝔅) (RawEnd.pt_mem (B := X.B)) (RawEnd.pt_injective hB) hgm
  have hcent := isCentre_discsAt (𝔅 := X.𝓕.𝔅) (RawEnd.pt_mem (B := X.B)) hgm
  obtain ⟨x, hx⟩ := RawEnd.exists_pt (B := X.B) (Or.inl hqp)
  -- `q` is not moved
  have h2 : RawTo S z q q ∧ (rawPairs X.B (rawConst S z)).c x = 0 := by
    rcases x with ⟨c, x⟩ | x
    · have h3 : (gluePar z.2.1).at' q = 0 := (MultiDisks.nodal_mem_dom_iff (hx ▸ mem_nodalPts_sigma.2 x.2)).1 hq
      have h4 : (gluePar z.2.1 c).at' x = 0 := (MultiPar.at_mk _ x).symm.trans ((congrArg (gluePar z.2.1).at' hx).trans h3)
      exact ⟨hx ▸ a3 c x h4, (a4 c x).2 h4⟩
    · exact ⟨a2 q (hx ▸ x.2.elim (fun h => Or.inl (Or.inl h)) Or.inr), rfl⟩
  have h3 : Θ q = X.pr z.2 q := hΘ _ _ h2.1
  have hqx : ∀ x', q ∈ (rawDiscs S Γf z).D x' → x' = x := fun x' h => hdisc.disj _ (mem_univ _) _ (mem_univ _) q h (hx ▸ (hcent.1 x (mem_univ _)))
  have hqd : q ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ := ⟨mem_univ _, fun x' _ h0 h => absurd (hqx x' h ▸ h2.2) h0⟩
  rcases (G.eq_iff y hy q hqd).1 (h1.trans h3.symm) with h4 | ⟨x', hx', b1, -, b2, -⟩
  · exact hyp (h4 ▸ hqp)
  · have h5 := hqx _ b2.1
    rw [← G.pairs.c_σ x' hx', h5] at b1
    exact b1 h2.2

/-- **The values `u_z(y)` lie in `ℝ × Q`**, and are given by the map of `Ψ(p)`. -/
theorem splitV_eq {z : Λ × X.Sp 0} {hp : z.2 ∈ X.O} {t : (X.glued z.2 hp).dom.S} (ht : t ∉ (X.glued z.2 hp).data.punct) :
    gmap X z.2 t = ((X.glued z.2 hp).data.a t, X.L.emb ((X.glued z.2 hp).data.u t)) :=
  Prod.ext rfl (emb_glueQ (X.𝓕.agrees_parO z.2) (ChartData.mem_range hp t ht)).symm

end SFT.Perturbation
