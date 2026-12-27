import SFT.Building.StraightenSplitOps
import SFT.Building.StraightenSplitCyl
import SFT.Building.StraightenPieceVal
import SFT.Building.StraightenAssembly
import SFT.Building.StraightenPieceDepth
import SFT.Building.FamilyConverge

/-!
# Decomposition of glued surfaces, 9: the glued domain as a gluing at all nodal points

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7.

`B` is a building on the surface `⨆ Y_c` with a uniformizing family `𝓕`, and `ϑ_c` are the motions (`VaryGluing`) for new coordinates `h_x` at the nodal points and at the free punctures.

* `IsDiscMap`: the properties of the coordinate changes of the unit disc which are used.
* `discsAt`: the discs of `B` at the nodal points and punctures, with the new coordinates; they are disjoint, bijective onto `{|z| < 1}`, open, and the ends are the centres.
* `RawEnd`: the ends, that is the nodal points and the free punctures.
* **`exists_rawGluing`**: the domain of the glued building `Ψ(p)` is glued from `⨆ Y_c` at all nodal pairs `h_x h_{x'} = c(b_x)`, by the maps `ϑ_c`; these are holomorphic for the structures `j(v')`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily

/-! ## 1. Discs with new coordinates -/

/-- **A change of the coordinate of the unit disc**: a homeomorphism of the closed disc, which preserves `0` and the boundary. -/
structure IsDiscMap (g : ℂ → ℂ) : Prop where
  cont : Continuous g
  zero : g 0 = 0
  lt : ∀ z, ‖z‖ < 1 → ‖g z‖ < 1
  bd : ∀ z, ‖z‖ = 1 → ‖g z‖ = 1
  onto : ∀ z, ‖z‖ < 1 → ∃ z', ‖z'‖ < 1 ∧ g z' = z
  inj : Injective g

theorem isDiscMap_id : IsDiscMap fun z => z := ⟨continuous_id, rfl, fun _ h => h, fun _ h => h, fun z h => ⟨z, h, rfl⟩, fun _ _ h => h⟩

theorem DiscFamily.isDiscMap {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set W} {Γ Γ' : DiscFamily W O} {w : W} (hw : w ∈ O)
    (h : ∀ z, Γ.G (w, Γ'.G (w, z)) = z ∧ Γ'.G (w, Γ.G (w, z)) = z) : IsDiscMap fun z => Γ.G (w, z) where
  cont := continuous_iff_continuousAt.2 fun z => ContinuousAt.comp (f := fun z : ℂ => (w, z)) (Γ.smooth w hw z).continuousAt (by fun_prop)
  zero := Γ.zero w hw
  lt _ hz := Γ.norm_lt_one hw hz
  bd z hz := by rw [Γ.eq_self w hw z (by rw [hz]; exact radS_four_lt_one.le), hz]
  onto z hz := ⟨_, Γ'.norm_lt_one hw hz, (h z).1⟩
  inj z z' hzz := by
    have h1 := congrArg (fun u => Γ'.G (w, u)) hzz
    exact (h z).2.symm.trans (h1.trans (h z').2)

section Discs

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E₀ Q] [IsManifold 𝓘(ℝ, E₀) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E₀ Q n} {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)}
  (𝔅 : BuildingDisks B) {E : Type} (pt : E → (NodedSurface.sigma Y).S) (g : E → ℂ → ℂ)

/-- **The discs `{|z_e| < 1}` at the points `pt e`** with the coordinates `g_e(z_e)`. -/
def discsAt : EndDiscs (NodedSurface.sigma Y).S E :=
  ⟨fun e => {y | y ∈ (𝔅.chart (pt e)).source ∧ ‖𝔅.chart (pt e) y‖ < 1}, fun e y => g e (𝔅.chart (pt e) y)⟩

variable {𝔅 pt g} (hpt : ∀ e, pt e ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) (hinj : Injective pt) (hg : ∀ e, IsDiscMap (g e))
include hpt

theorem mem_discsAt_iff {e : E} {y : (NodedSurface.sigma Y).S} : y ∈ (discsAt 𝔅 pt g).D e ↔ ∃ z : ℂ, ‖z‖ < 1 ∧ (𝔅.chart (pt e)).symm z = y := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨_, h2, (𝔅.chart (pt e)).left_inv h1⟩
  · rintro ⟨z, hz, rfl⟩
    have h1 := (𝔅.isHolChart (hpt e)).2 (mem_closedBall_zero_iff.2 hz.le)
    exact ⟨(𝔅.chart (pt e)).map_target h1, by rw [(𝔅.chart (pt e)).right_inv h1]; exact hz⟩

theorem discsAt_h {e : E} {z : ℂ} (hz : ‖z‖ ≤ 1) : (discsAt 𝔅 pt g).h e ((𝔅.chart (pt e)).symm z) = g e z :=
  congrArg (g e) ((𝔅.chart (pt e)).right_inv ((𝔅.isHolChart (hpt e)).2 (mem_closedBall_zero_iff.2 hz)))

include hg in
theorem isCentre_discsAt : (discsAt 𝔅 pt g).IsCentre univ pt := by
  have h : ∀ e, pt e ∈ (𝔅.chart (pt e)).source ∧ 𝔅.chart (pt e) (pt e) = 0 := fun e => ⟨(𝔅.isHolChart (hpt e)).1.1, (𝔅.isHolChart (hpt e)).1.2.1⟩
  exact ⟨fun e _ => ⟨(h e).1, by rw [(h e).2, norm_zero]; exact one_pos⟩, fun e _ => (congrArg (g e) (h e).2).trans (hg e).zero⟩

include hinj hg

theorem isDiscs_discsAt : (discsAt 𝔅 pt g).IsDiscs univ univ where
  sub _ _ := subset_univ _
  lt e _ p hp := (hg e).lt _ hp.2
  onto e _ z hz := by
    obtain ⟨z', h1, h2⟩ := (hg e).onto z hz
    exact ⟨_, (mem_discsAt_iff hpt).2 ⟨z', h1, rfl⟩, (discsAt_h hpt h1.le).trans h2⟩
  inj e _ p hp q hq h := (𝔅.chart (pt e)).injOn hp.1 hq.1 ((hg e).inj h)
  disj e _ e' _ p hp hp' := by
    by_contra hne
    obtain ⟨z, hz, rfl⟩ := (mem_discsAt_iff hpt).1 hp
    obtain ⟨z', hz', h⟩ := (mem_discsAt_iff hpt).1 hp'
    exact Set.disjoint_left.1 (𝔅.disjoint_disc (hpt e) (hpt e') (hinj.ne hne)) ⟨z, mem_closedBall_zero_iff.2 hz.le, rfl⟩ ⟨z', mem_closedBall_zero_iff.2 hz'.le, h⟩

theorem isTop_discsAt : (discsAt 𝔅 pt g).IsTop univ where
  isOpen e _ := (𝔅.chart (pt e)).isOpen_inter_preimage (isOpen_lt continuous_norm continuous_const)
  isClosed e _ ρ hρ := by
    have h1 : {p | p ∈ (discsAt 𝔅 pt g).D e ∧ ‖(discsAt 𝔅 pt g).h e p‖ ≤ ρ} = (𝔅.chart (pt e)).symm '' (closedBall 0 1 ∩ {z | ‖g e z‖ ≤ ρ}) := by
      ext p
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨z, hz, rfl⟩ := (mem_discsAt_iff hpt).1 h1
        rw [discsAt_h hpt hz.le] at h2
        exact ⟨z, ⟨mem_closedBall_zero_iff.2 hz.le, h2⟩, rfl⟩
      · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
        have h1 := mem_closedBall_zero_iff.1 h1
        have h3 : ‖z‖ < 1 := lt_of_le_of_ne h1 fun h4 => by
          have h2 : ‖g e z‖ ≤ ρ := h2
          rw [(hg e).bd z h4] at h2; exact absurd h2 (not_le.2 hρ)
        exact ⟨(mem_discsAt_iff hpt).2 ⟨z, h3, rfl⟩, by rw [discsAt_h hpt h1]; exact h2⟩
    rw [h1]
    refine IsCompact.isClosed (IsCompact.image_of_continuousOn ((isCompact_closedBall _ _).inter_right (isClosed_le (hg e).cont.norm continuous_const)) ?_)
    exact (𝔅.chart (pt e)).continuousOn_symm.mono fun z hz => (𝔅.isHolChart (hpt e)).2 hz.1
  cont e _ := (hg e).cont.comp_continuousOn ((𝔅.chart (pt e)).continuousOn.mono fun _ h => h.1)

end Discs

/-- The discs on a part of the set, if they lie in this part. -/
theorem EndDiscs.IsDiscs.pull_of_subset {S S' E : Type} {𝔇 : EndDiscs S E} {U : Set S} {A A' : Set E} (h : 𝔇.IsDiscs U A) {m : S' → S} (hm : Injective m) (hA : A' ⊆ A) (hr : ∀ e ∈ A', 𝔇.D e ⊆ range m) : (𝔇.pull m).IsDiscs univ A' where
  sub _ _ := subset_univ _
  lt e he p hp := h.lt e (hA he) _ hp
  onto e he z hz := by
    obtain ⟨p, hp, h1⟩ := h.onto e (hA he) z hz
    obtain ⟨p, rfl⟩ := hr e he hp
    exact ⟨p, hp, h1⟩
  inj e he p hp q hq hpq := hm (h.inj e (hA he) hp hq hpq)
  disj e he e' he' p hp hp' := h.disj e (hA he) e' (hA he') _ hp hp'

/-! ## 2. The ends -/

section Ends

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E₀ Q] [IsManifold 𝓘(ℝ, E₀) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E₀ Q n} {I : Type} [Finite I] {Y : I → NodalSurface 0} (B : BuildingData H (NodedSurface.sigma Y))

/-- **The ends**: the nodal points and the free punctures. -/
abbrev RawEnd : Type := (Σ c, nodalPts (Y c)) ⊕ FreePunct B

variable {B}

/-- The point. -/
def RawEnd.pt : RawEnd B → (NodedSurface.sigma Y).S
  | .inl x => ⟨x.1, x.2.1⟩
  | .inr z => z.1

theorem RawEnd.pt_mem : ∀ e : RawEnd B, e.pt ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts
  | .inl x => Or.inr (mem_nodalPts_sigma.2 x.2.2)
  | .inr z => Or.inl (FreePunct.mem_punct z)

theorem RawEnd.pt_injective {k : ℕ} {δ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ) : Injective (RawEnd.pt (B := B)) := by
  have h1 : ∀ (x : Σ c, nodalPts (Y c)) (z : FreePunct B), (⟨x.1, x.2.1⟩ : (NodedSurface.sigma Y).S) ≠ z.1 := fun x z h =>
    Set.disjoint_left.1 hB.free_nodal (h ▸ z.2.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 x.2.2)
  rintro (⟨c, x, hx⟩ | z) (⟨c', x', hx'⟩ | z') h
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj h; obtain rfl := eq_of_heq h; rfl
  · exact (h1 _ _ h).elim
  · exact (h1 _ _ h.symm).elim
  · exact congrArg Sum.inr (Subtype.ext h)

/-- **All nodal pairs**, with the constants `c`. -/
def rawPairs (B : BuildingData H (NodedSurface.sigma Y)) (c : ∀ c, (Y c).nodes → ℂ) : EndPairs (RawEnd B) where
  A := range Sum.inl
  σ := Sum.map (fun x => ⟨x.1, partner x.2⟩) id
  c := Sum.elim (fun x => c x.1 (nodeOf x.2)) fun _ => 0

theorem isPairing_raw {c : ∀ c, (Y c).nodes → ℂ} {r : ℝ} (hc : ∀ i e, ‖c i e‖ < r ^ 2) : (rawPairs B c).IsPairing r where
  mem := by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩
  invol := by rintro _ ⟨x, rfl⟩; exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (partner_partner x.2)))
  ne := by
    rintro _ ⟨x, rfl⟩ h
    exact partner_ne x.2 (eq_of_heq (Sigma.mk.inj (Sum.inl_injective h)).2)
  c_σ := by rintro _ ⟨x, rfl⟩; exact congrArg (c x.1) (nodeOf_partner x.2)
  c_lt := by rintro _ ⟨x, rfl⟩; exact hc _ _

end Ends

theorem mem_sigmaDisk {I : Type} [Finite I] {Y : I → NodalSurface 0} {c c' : I} (φ : OpenPartialHomeomorph (Y c).S ℂ) {y : (Y c').S} :
    ((⟨c', y⟩ : (NodedSurface.sigma Y).S) ∈ (sigmaChart c φ).source ∧ ‖sigmaChart c φ ⟨c', y⟩‖ < 1) ↔ ∃ h : c' = c, h ▸ y ∈ φ.source ∧ ‖φ (h ▸ y)‖ < 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨y', h3, h4⟩ := (sigmaChart_source c φ) ▸ h1
    obtain ⟨rfl, h4⟩ := Sigma.mk.inj h4
    obtain rfl := eq_of_heq h4
    exact ⟨rfl, h3, (congrArg norm (sigmaChart_apply _ φ _)).symm.trans_lt h2⟩
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨(sigmaChart_source _ φ) ▸ ⟨y, h1, rfl⟩, (congrArg norm (sigmaChart_apply _ φ _)).trans_lt h2⟩

/-! ## 3. The gluing -/

section Glue

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E₀ Q] [IsManifold 𝓘(ℝ, E₀) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E₀ Q n} {J : H.CompatibleJ} {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}
  {𝓕 : BuildingFamily B P F₀} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (Y c) (Λ × (𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ}
  (S : ∀ c, VaryGluing (𝓕.T.F c) (D c) τ₀) (Γf Γf' : ∀ c, (Y c).S → DiscFamily (Λ × (𝓕.T.F c).𝔡.E) (OΛ c))

/-- **The coordinate changes at the ends**, for the parameters `w_c = (τ, v'_c)`. -/
def rawMap (D : ∀ c, NodalDiscs (Y c) (Λ × (𝓕.T.F c).𝔡.E) (OΛ c)) (w : ∀ c, Λ × (𝓕.T.F c).𝔡.E) : RawEnd B → ℂ → ℂ
  | .inl x, z => ((D x.1).Γ x.2).G (w x.1, z)
  | .inr y, z => (Γf y.1.1 y.1.2).G (w y.1.1, z)

theorem isDiscMap_raw {w : ∀ c, Λ × (𝓕.T.F c).𝔡.E} (hw : ∀ c, w c ∈ OΛ c)
    (hΓ : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z) : ∀ e, IsDiscMap (rawMap Γf D w e)
  | .inl x => DiscFamily.isDiscMap (hw x.1) fun z => ⟨(D x.1).right x.2 _ (hw _) z, (D x.1).left x.2 _ (hw _) z⟩
  | .inr y => DiscFamily.isDiscMap (hw y.1.1) fun z => hΓ y.1.1 y.1.2 _ (hw _) z

/-- The parameters `(τ, v')` of the components. -/
def rawPar (z : Λ × (𝓕.PSp N hB) 0) (c : I) : Λ × (𝓕.T.F c).𝔡.E := (z.1, (S c).v (splitPar 𝓕 c z))

/-- The discs with the coordinates `h_x`. -/
def rawDiscs (z : Λ × (𝓕.PSp N hB) 0) : EndDiscs (NodedSurface.sigma Y).S (RawEnd B) := discsAt 𝓕.𝔅 RawEnd.pt (rawMap Γf D (rawPar S z))

/-- The constants `c(b_x)`. -/
def rawConst (z : Λ × (𝓕.PSp N hB) 0) (c : I) (e : (Y c).nodes) : ℂ := (S c).cst (splitPar 𝓕 c z) e

include hB in
theorem chart_rawEnd {c : I} (x : nodalPts (Y c)) : 𝓕.𝔅.chart ⟨c, x.1⟩ = sigmaChart c ((𝓕.S.G c).𝒟.chart x) := by
  rw [chart_nodal' x fun h => Set.disjoint_left.1 hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 x.2), 𝓕.discs c]

include hB in
theorem mem_rawDiscs {w : ∀ c, Λ × (𝓕.T.F c).𝔡.E} {c c' : I} {x : nodalPts (Y c)} {y : (Y c').S} :
    (⟨c', y⟩ : (NodedSurface.sigma Y).S) ∈ (discsAt 𝓕.𝔅 RawEnd.pt (rawMap (B := B) Γf D w)).D (.inl ⟨c, x⟩) ↔ ∃ h : c' = c, h ▸ y ∈ (𝓕.S.G c).𝒟.disk x 1 := by
  change ((⟨c', y⟩ : (NodedSurface.sigma Y).S) ∈ (𝓕.𝔅.chart ⟨c, x.1⟩).source ∧ ‖𝓕.𝔅.chart ⟨c, x.1⟩ ⟨c', y⟩‖ < 1) ↔ _
  rw [chart_rawEnd (hB := hB) x]
  exact mem_sigmaDisk _

include hB in
theorem rawDiscs_h {w : ∀ c, Λ × (𝓕.T.F c).𝔡.E} {c : I} {x : nodalPts (Y c)} {y : (Y c).S} :
    (discsAt 𝓕.𝔅 RawEnd.pt (rawMap (B := B) Γf D w)).h (.inl ⟨c, x⟩) ⟨c, y⟩ = (D c).coord (𝓕.S.G c).𝒟 (w c) x y := by
  change ((D c).Γ x).G (w c, 𝓕.𝔅.chart ⟨c, x.1⟩ ⟨c, y⟩) = _
  rw [chart_rawEnd (hB := hB) x]
  exact congrArg (fun u => ((D c).Γ x).G (w c, u)) (sigmaChart_apply c _ y)

theorem iso_intertwines {X X' : NodedSurface} (f : X.Iso X') (y : X.S) : Intertwines X.j X'.j f.φ y := ⟨f.D y, (f.mdiff y).hasMFDerivAt, f.D_J y⟩

/-- **The domain of `Ψ(p)` as a gluing at all nodal pairs.** For `z = (τ, p)` near `(τ₀, centre)` the maps `ϑ_c` give a map `Θ` of `⨆ Y_c` onto the domain of the glued building, which identifies exactly the points
`h_x(p) h_{x'}(q) = c(b_x) ≠ 0`, and is holomorphic for the structures `j(v'_c)`. -/
theorem exists_rawGluing (v₀ : (ZSp δ hB N) 0) (hΓ : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z)
    {r : ℝ} (hr : 0 < r) (hrS : ∀ c, r ≤ (S c).r) :
    ∀ᶠ z in 𝓝 (τ₀, 𝓕.pZero N hB v₀), (∀ c, rawPar S z c ∈ OΛ c) ∧ ∃ Θ : (NodedSurface.sigma Y).S → (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar z.2.1) (𝓕.agrees_parO z.2)).S,
      IsEndGluing r univ (rawDiscs S Γf z) (rawPairs B (rawConst S z)) Θ univ ∧
      (∀ c q q', (𝓕.T.F c).𝒟.proj ((𝓕.T.F c).c .exponential ((S c).o (splitPar 𝓕 c z))) q' = (S c).map (splitPar 𝓕 c z) q → Θ ⟨c, q⟩ = 𝓕.prP z.2 ⟨c, q'⟩) ∧
      ∀ c q, (⟨c, q⟩ : (NodedSurface.sigma Y).S) ∈ (rawPairs B (rawConst S z)).dom (rawDiscs S Γf z) r univ →
        Intertwines ((𝓕.T.F c).𝔡.j ((S c).v (splitPar 𝓕 c z))) (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar z.2.1) (𝓕.agrees_parO z.2)).j (fun q => Θ ⟨c, q⟩) q := by
  have cs : ∀ c, Tendsto (splitPar (Λ := Λ) 𝓕 c) (𝓝 (τ₀, 𝓕.pZero N hB v₀)) (𝓝 (τ₀, 0)) := fun c => by
    have e0 : splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀) = (τ₀, 0) := Prod.ext rfl (𝓕.famPar_zero v₀ c)
    have := (continuousAt_splitPar (Λ := Λ) (c := c) (τ₀ := τ₀) (center_glueReg (𝓕 := 𝓕) v₀).mem).tendsto
    rwa [e0] at this
  have hg : ∀ᶠ z : Λ × (𝓕.PSp N hB) 0 in 𝓝 (τ₀, 𝓕.pZero N hB v₀), GlueReg z.2.1 := ((continuous_fst.comp continuous_snd).tendsto (τ₀, 𝓕.pZero N hB v₀)).eventually (center_glueReg v₀).eventually
  filter_upwards [hg, eventually_all.2 fun c => (cs c).eventually ((S c).o_val.and ((S c).mem.and ((S c).surj.and ((S c).eq_iff.and ((S c).hol.and ((S c).const_lt.and ((S c).eventually_cst_lt (sq_pos_of_pos hr))))))))] with z hreg h
  have hOw : ∀ c, rawPar S z c ∈ OΛ c := fun c => (h c).2.1.1
  have hO : ∀ c, 𝓕.famPar z.2 c ∈ (𝓕.T.F c).O := fun c => by
    have h1 := ((S c).o (splitPar 𝓕 c z)).2; rw [(h c).1] at h1; exact h1
  have ho : (fun c => (S c).o (splitPar 𝓕 c z)) = 𝓕.parO z.2 := funext fun c => Subtype.ext ((h c).1.trans (optO_val _ (hO c)).symm)
  have hd := isDiscs_discsAt (𝔅 := 𝓕.𝔅) (RawEnd.pt_mem (B := B)) (RawEnd.pt_injective hB) (isDiscMap_raw (D := D) Γf Γf' hOw hΓ)
  refine ⟨hOw, ?_⟩
  obtain ⟨e, he⟩ := exists_castIso (𝓕.discs_eq.symm) (a := fun c => (𝓕.T.F c).c .exponential ((S c).o (splitPar 𝓕 c z))) (a' := gluePar z.2.1)
    ((congrArg 𝓕.T.plumb ho).trans (gluePar_eq hreg hO).symm) (k := fun c => (𝓕.S.G c).𝔡.j ((S c).o (splitPar 𝓕 c z)).1.2) (k' := fun c => (𝓕.S.G c).𝔡.j (𝓕.parO z.2 c).1.2) (by rw [← ho]) (fun c => (𝓕.T.F c).agreesOn _) (𝓕.agrees_parO z.2)
  let τ : ∀ c, (𝓕.T.F c).𝒟.Glued ((𝓕.T.F c).c .exponential ((S c).o (splitPar 𝓕 c z))) → (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar z.2.1) (𝓕.agrees_parO z.2)).S := fun c ζ => e.φ ⟨c, ζ⟩
  let Θ : (NodedSurface.sigma Y).S → (MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar z.2.1) (𝓕.agrees_parO z.2)).S := fun p => τ p.1 ((S p.1).map (splitPar 𝓕 p.1 z) p.2)
  have hdom : ∀ c q, (⟨c, q⟩ : (NodedSurface.sigma Y).S) ∈ (rawPairs B (rawConst S z)).dom (rawDiscs S Γf z) r univ → q ∈ (D c).dom (𝓕.T.F c).𝒟 (S c).r ((S c).b (splitPar 𝓕 c z)) ((splitPar 𝓕 c z).1, (S c).v (splitPar 𝓕 c z)) := fun c q hq x hx hxd => by
    have h1 := hq.2 (.inl ⟨c, x⟩) ⟨_, rfl⟩ ((S c).cst_ne.2 hx) ((mem_rawDiscs (hB := hB) (D := D) (w := rawPar S z) Γf).2 ⟨rfl, hxd⟩)
    refine h1.trans_le ?_
    refine (mul_le_mul_of_nonneg_right (hrS c) (norm_nonneg _)).trans_eq ?_
    exact congrArg (fun u => (S c).r * ‖u‖) (rawDiscs_h (hB := hB) Γf)
  refine ⟨Θ, ?_, fun c q q' h1 => ?_, fun c q hq => ?_⟩
  · have key : ∀ c, IsEndGluing r univ ((rawDiscs S Γf z).pull (Sigma.mk c)) ((rawPairs B (rawConst S z)).only (range fun x : nodalPts (Y c) => (Sum.inl ⟨c, x⟩ : RawEnd B))) ((S c).map (splitPar 𝓕 c z)) univ := fun c => by
      have hdisc : ((rawDiscs S Γf z).pull (Sigma.mk c)).IsDiscs univ (range fun x : nodalPts (Y c) => (Sum.inl ⟨c, x⟩ : RawEnd B)) := by
        refine hd.pull_of_subset (sigma_mk_injective (β := fun c => (Y c).S)) (subset_univ _) ?_
        rintro _ ⟨x, rfl⟩ ⟨c', y⟩ hy
        obtain ⟨rfl, -⟩ := (mem_rawDiscs (hB := hB) (D := D) (w := rawPar S z) Γf).1 hy
        exact ⟨y, rfl⟩
      have hD : ∀ x y, y ∈ ((rawDiscs S Γf z).pull (Sigma.mk c)).D (.inl ⟨c, x⟩) ↔ y ∈ (𝓕.T.F c).𝒟.disk x 1 := fun x y => (mem_rawDiscs (hB := hB) (D := D) (w := rawPar S z) Γf).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩
      have hh : ∀ x y, ((rawDiscs S Γf z).pull (Sigma.mk c)).h (.inl ⟨c, x⟩) y = (D c).coord (𝓕.T.F c).𝒟 ((splitPar 𝓕 c z).1, (S c).v (splitPar 𝓕 c z)) x y := fun x y => rawDiscs_h (hB := hB) Γf
      have hdo : ∀ q, q ∈ ((rawPairs B (rawConst S z)).only (range fun x : nodalPts (Y c) => (Sum.inl ⟨c, x⟩ : RawEnd B))).dom ((rawDiscs S Γf z).pull (Sigma.mk c)) (S c).r univ ↔
          q ∈ (D c).dom (𝓕.T.F c).𝒟 (S c).r ((S c).b (splitPar 𝓕 c z)) ((splitPar 𝓕 c z).1, (S c).v (splitPar 𝓕 c z)) := fun q => by
        constructor
        · intro hq x hx hxd
          have h1 := hq.2 (.inl ⟨c, x⟩) ⟨x, rfl⟩ ((S c).cst_ne.2 hx) ((hD x q).2 hxd)
          exact h1.trans_eq (congrArg (fun u => (S c).r * ‖u‖) (hh x q))
        · refine fun hq => ⟨mem_univ _, ?_⟩
          rintro _ ⟨x, rfl⟩ hx hxd
          exact (hq x ((S c).cst_ne.1 hx) ((hD x q).1 hxd)).trans_eq (congrArg (fun u => (S c).r * ‖u‖) (hh x q).symm)
      have big : IsEndGluing (S c).r univ ((rawDiscs S Γf z).pull (Sigma.mk c)) ((rawPairs B (rawConst S z)).only (range fun x : nodalPts (Y c) => (Sum.inl ⟨c, x⟩ : RawEnd B))) ((S c).map (splitPar 𝓕 c z)) univ := by
        obtain ⟨-, -, a3, a4, -, a6, -⟩ := h c
        refine ⟨hdisc, ⟨?_, ?_, ?_, ?_, ?_⟩, fun t => ⟨fun _ => ?_, fun _ => mem_univ _⟩, fun p hp q hq => ?_⟩
        · rintro _ ⟨x, rfl⟩; exact ⟨partner x, rfl⟩
        · rintro _ ⟨x, rfl⟩; exact congrArg (fun x => (Sum.inl ⟨c, x⟩ : RawEnd B)) (partner_partner x)
        · rintro _ ⟨x, rfl⟩ h1; exact partner_ne x (eq_of_heq (Sigma.mk.inj (Sum.inl_injective h1)).2)
        · rintro _ ⟨x, rfl⟩; exact congrArg ((S c).cst (splitPar 𝓕 c z)) (nodeOf_partner x)
        · rintro _ ⟨x, rfl⟩; exact a6 _
        · obtain ⟨p, hp, h1⟩ := a3 t
          exact ⟨p, (hdo p).2 hp, h1⟩
        · refine (a4 p ((hdo p).1 hp) q ((hdo q).1 hq)).trans (or_congr Iff.rfl ⟨?_, ?_⟩)
          · rintro ⟨x, b1, b2, b3, b4⟩
            refine ⟨.inl ⟨c, x⟩, ⟨x, rfl⟩, (S c).cst_ne.2 b1, ⟨(hD x p).2 b2.1, (congrArg norm (hh x p)).trans_lt b2.2⟩, ⟨(hD (partner x) q).2 b3.1, ?_⟩, ?_⟩
            · exact (congrArg norm (hh (partner x) q)).trans_lt b3.2
            · exact (congrArg₂ (· * ·) (hh x p) (hh (partner x) q)).trans b4
          · rintro ⟨_, ⟨x, rfl⟩, b1, b2, b3, b4⟩
            refine ⟨x, (S c).cst_ne.1 b1, ⟨(hD x p).1 b2.1, (congrArg norm (hh x p)).symm.trans_lt b2.2⟩, ⟨(hD (partner x) q).1 b3.1, (congrArg norm (hh (partner x) q)).symm.trans_lt b3.2⟩, ?_⟩
            exact (congrArg₂ (· * ·) (hh x p) (hh (partner x) q)).symm.trans b4
      refine big.shrink (S c).r_lt.le hr (hrS c) ?_
      rintro _ ⟨x, rfl⟩
      exact (h c).2.2.2.2.2.2 _
    have hu := IsEndGluing.union (M := (NodedSurface.sigma Y).S) (𝔇 := rawDiscs S Γf z) (𝔓 := rawPairs B (rawConst S z)) (fun c => Sigma.mk c) (fun x y h1 => h1) (Aj := fun c => range fun x : nodalPts (Y c) => (Sum.inl ⟨c, x⟩ : RawEnd B)) (fun e => ⟨?_, ?_⟩) (fun c => ?_)
      key τ (fun x y h1 => e.φ.injective h1) (Θ := Θ) (fun c p => rfl) (fun p hp => (hp p.1 ⟨p.2, rfl⟩).elim) (fun p hp => (hp p.1 ⟨p.2, rfl⟩).elim)
    · refine cast (congrArg (IsEndGluing r univ _ _ Θ) (eq_univ_of_forall fun t => Or.inl ?_)) hu
      obtain ⟨⟨c, ζ⟩, h1⟩ := e.φ.surjective t
      exact ⟨⟨c, ζ⟩, h1⟩
    · rintro ⟨⟨c, x⟩, rfl⟩; exact ⟨c, x, rfl⟩
    · rintro ⟨c, x, rfl⟩; exact ⟨⟨c, x⟩, rfl⟩
    · rintro _ ⟨x, rfl⟩ ⟨c', y⟩ hy
      obtain ⟨rfl, -⟩ := (mem_rawDiscs (hB := hB) (D := D) (w := rawPar S z) Γf).1 hy
      exact ⟨y, rfl⟩
  · change e.φ ⟨c, (S c).map (splitPar 𝓕 c z) q⟩ = _
    rw [← h1]; exact he ⟨c, q'⟩
  · have h1 := (h c).2.2.2.2.1 q (hdom c q hq)
    have h2 := intertwines_sigmaMk (Z := fun c => (𝓕.T.F c).𝒟.glueC ((𝓕.T.F c).c .exponential ((S c).o (splitPar 𝓕 c z))) _ ((𝓕.T.F c).agreesOn _)) (fun c => ((𝓕.T.F c).surf .exponential ((S c).o (splitPar 𝓕 c z))).X.j) c ((S c).map (splitPar 𝓕 c z) q)
    have h3 : Intertwines ((𝓕.T.F c).𝔡.j ((S c).v (splitPar 𝓕 c z))) (𝓕.T.discs.glued (fun c => (𝓕.T.F c).c .exponential ((S c).o (splitPar 𝓕 c z))) fun c => (𝓕.T.F c).agreesOn _).j (fun q => (⟨c, (S c).map (splitPar 𝓕 c z) q⟩ : (𝓕.T.discs.glued (fun c => (𝓕.T.F c).c .exponential ((S c).o (splitPar 𝓕 c z))) fun c => (𝓕.T.F c).agreesOn _).S)) q := h2.comp h1
    exact Intertwines.comp (χ := e.φ) (θ := fun q => (⟨c, (S c).map (splitPar 𝓕 c z) q⟩ : (𝓕.T.discs.glued (fun c => (𝓕.T.F c).c .exponential ((S c).o (splitPar 𝓕 c z))) fun c => (𝓕.T.F c).agreesOn _).S))
      (iso_intertwines e ⟨c, (S c).map (splitPar 𝓕 c z) q⟩) h3

end Glue

end SFT
