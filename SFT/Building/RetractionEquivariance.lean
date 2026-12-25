import SFT.Building.ConstraintsRetraction
import SFT.Building.PairRotation
import SFT.Building.ParamAction

/-!
# The retractions commute with the automorphisms

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.3 and 8.4; blueprint for the stable buildings, 8.4.

Let `e` be an isomorphism of the domain with itself which preserves the punctures, the floors and the periodic orbits, and which maps the discs at the nodal points to the discs at the
images; there it is a rotation, `(s, t) ↦ (s, t + θ_z)` (`IsRot`). Let `x' = (r, a', ũ ∘ e)` be the point obtained from `x = (r, a, ũ)` by `e` (`Pulled`).

* **`Pulled.tau`**, `Pulled.push`, **`Pulled.tgt`**, `Pulled.kap`: then `τ(x')`, `P(x')`, `κ(x')` are obtained from `τ(x)`, `P(x)`, `κ(x)` by `e`.

The averaging coordinate of the coretraction at an interface pair is chosen for the base parametrization `γ_z`. So one needs `γ_{e(z)} = γ_z`. This holds if `γ_z` depends only on the
periodic orbit of `z`.

* **`BuildingFamily.exists_isRot`**, **`BuildingFamily.exists_pulled`**: the automorphisms of the building are of this kind, and `(r, g ∗ a, ũ ∘ g⁻¹)` is obtained from `(r, a, ũ)` by `g⁻¹`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General
open GWMemoir.Neck (fstSc sndSc expProfile glLength glTwist IsCutoff)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

/-! ## 1. The coretraction with the standard choices -/

section Std

variable {N : ℕ} {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- The averaging coordinate chosen for a parametrization of a periodic orbit. -/
def stdAvg {o : WOrbitRN N} {γ₀ : S¹ → RN N} (hγ₀ : γ₀ ∈ o.cls) : AveragingCoordinate (orbitLoop hγ₀) := (o.toEmbeddedOrbit.nonempty_averagingCoordinate hγ₀).some

lemma stdAvg_good {o : WOrbitRN N} {γ₀ : S¹ → RN N} (hγ₀ : γ₀ ∈ o.cls) : (stdAvg hγ₀).GoodRadius (stdAvg hγ₀).exists_goodRadius.choose := (stdAvg hγ₀).exists_goodRadius.choose_spec

lemma WOrbitRN.congr {g g' : S¹ → RN N} (hg : IsLoopEmbedding 𝓘(ℝ, RN N) g) (hg' : IsLoopEmbedding 𝓘(ℝ, RN N) g') {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    {d d' : ℕ → ℝ} (h0 : 0 < d 0) (h0' : 0 < d' 0) (hm : StrictMono d) (hm' : StrictMono d') (eg : g = g') (eT : T = T') (ek : k = k') (ed : d = d') :
    ({ toEmbeddedOrbit := EmbeddedOrbit.mk' hg hT hk, δ := d, δ_pos := h0, δ_mono := hm } : WOrbitRN N) =
      { toEmbeddedOrbit := EmbeddedOrbit.mk' hg' hT' hk', δ := d', δ_pos := h0', δ_mono := hm' } := by
  subst eg eT ek ed; rfl

/-- `ifCo_rotate` for two pairs with the same weighted orbit and the same base parametrization. -/
theorem ifCo_rotate' {o o' : WOrbitRN N} {γ₀ γ₀' : S¹ → RN N} (eo : o' = o) (eγ : γ₀' = γ₀) (hγ₀ : γ₀ ∈ o.cls) (hγ₀' : γ₀' ∈ o'.cls) {r r' : ℝ} (er : r' = r) (hr : 0 ≤ r) {P P' : W4}
    {h : (WeightedOrbit.sc o) 0} {h' : (WeightedOrbit.sc o') 0} {θ θ' : ℝ} (hP : (r, P) ∈ corePar o.T)
    (hX : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ifX o' γ₀' P' h' p = ifX o γ₀ P h (p.1, p.2 + θ)) (hY : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ifY o' γ₀' P' h' p = ifY o γ₀ P h (p.1, p.2 + θ'))
    (hϑ : ((P'.2.2.2 : ℝ) : S¹) = (P.2.2.2 : ℝ) - θ - θ') {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    ifX o' γ₀' (ifCo hγ₀' hβ (stdAvg_good hγ₀') r' P' h').1 (ifCo hγ₀' hβ (stdAvg_good hγ₀') r' P' h').2 p =
        ifX o γ₀ (ifCo hγ₀ hβ (stdAvg_good hγ₀) r P h).1 (ifCo hγ₀ hβ (stdAvg_good hγ₀) r P h).2 (p.1, p.2 + θ) ∧
      ifY o' γ₀' (ifCo hγ₀' hβ (stdAvg_good hγ₀') r' P' h').1 (ifCo hγ₀' hβ (stdAvg_good hγ₀') r' P' h').2 p =
        ifY o γ₀ (ifCo hγ₀ hβ (stdAvg_good hγ₀) r P h).1 (ifCo hγ₀ hβ (stdAvg_good hγ₀) r P h).2 (p.1, p.2 + θ') := by
  subst eo eγ er
  exact ifCo_rotate hγ₀ hβ (stdAvg_good hγ₀) hr hP hX hY hϑ hp

end Std

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

/-! ## 2. Rotations of the discs -/

section Rot

/-- **`e` maps the discs at the nodal points to the discs at their images by rotations.** -/
structure IsRot (𝔅 : BuildingDisks B) (e : (NodedSurface.sigma Y).Iso (NodedSurface.sigma Y)) (θ : (NodedSurface.sigma Y).S → ℝ) : Prop where
  polar : ∀ z ∈ (NodedSurface.sigma Y).nodalPts, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
    e.φ ((NodedSurface.sigma Y).polar (𝔅.chart z) p) = (NodedSurface.sigma Y).polar (𝔅.chart (e.φ z)) (p.1, p.2 + θ z)
  dφ : ∀ z ∈ (NodedSurface.sigma Y).nodalPts, ∀ v, (NodedSurface.sigma Y).dφ (𝔅.chart (e.φ z)) (e.φ z) (e.D z v) =
    Complex.exp (-2 * Real.pi * θ z * Complex.I) * (NodedSurface.sigma Y).dφ (𝔅.chart z) z v

variable {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y).Iso (NodedSurface.sigma Y)} {θ : (NodedSurface.sigma Y).S → ℝ}

lemma polar_congr {X : NodedSurface} (φ : OpenPartialHomeomorph X.S ℂ) (s : ℝ) {t t' : ℝ} (h : ((t : ℝ) : S¹) = t') : X.polar φ (s, t) = X.polar φ (s, t') := by
  obtain ⟨m, hm⟩ := circle_eq_iff.1 h
  have h1 : expPolar (s, t) = expPolar (s, t') := by
    rw [← expPolar_fract, ← expPolar_fract (s, t')]
    simp only [hm, Int.fract_add_intCast]
  rw [NodedSurface.polar, NodedSurface.polar, h1]

variable (𝔅 L hB e θ) in
/-- **`x'` is obtained from `x` by `e`**: `r' = r`, `ũ' = ũ ∘ e` with the angles transported, and `a_{e(u) e(v)} = e^{-2πi(θ_u + θ_v)} a'_{uv}` at the nodal pairs inside the floors. -/
structure Pulled (x' x : (GSp δ hB N) 0) : Prop where
  r : x'.1 = x.1
  a : ∀ (p p' : FloorNode B) (u v : (NodedSurface.sigma Y).S), p.1 = s(u, v) → p'.1 = s(e.φ u, e.φ v) →
    x.2.1 p' = Complex.exp (-2 * Real.pi * (θ u + θ v) * Complex.I) * x'.2.1 p
  pull : IsPullOf e 𝔅 𝔅 L L x'.2.2 x.2.2

theorem pairPt_nodal (q : (IfacePair B ⊕ FloorNode B) × Bool) : pairPt q ∈ (NodedSurface.sigma Y).nodalPts := by
  obtain ⟨c, y, h1, -⟩ := mem_nodes_sigma.1 (pairPt_nodes' (B := B) q.1 q.2)
  rw [show pairPt q = ⟨c, y.1⟩ from h1]
  exact mem_nodalPts_sigma.2 y.2

variable (hc : CombIso e B B) (hθ : IsRot 𝔅 e θ)

/-- **The angle of the pulled back map**: `ϑ'_z = ϑ_{e(z)} - θ_z - θ_{z'}` in `S¹`. -/
theorem Pulled.angle {x' x : (GSp δ hB N) 0} (h : Pulled 𝔅 L hB e θ x' x) (hθ : IsRot 𝔅 e θ) (z : IfacePair B) :
    (((ifPar hB z x'.2.2).2.2.2 : ℝ) : S¹) = ((ifPar hB (hc.iface z) x.2.2).2.2.2 : ℝ) - θ z.1.1 - θ z.1.2 := by
  obtain ⟨w₁, hw₁⟩ := (chart_hol (𝔅 := 𝔅) z.1.1).dφ_surjective 1
  obtain ⟨w₂, hw₂⟩ := (chart_hol (𝔅 := 𝔅) z.1.2).dφ_surjective (Complex.exp (-2 * Real.pi * ((ZSp.par x'.2.2).1 z).2.2.2 * Complex.I))
  have h1 : ((w₁, w₂) : E2 × E2) ∈ angleOf δ 𝔅 hB x'.2.2 z.1.1 z.1.2 :=
    (mem_angleOf _).2 ⟨z.2, 1, one_pos, by rw [hw₁, hw₂, one_mul, Complex.ofReal_one, one_mul]⟩
  rw [h.pull.2] at h1
  obtain ⟨_, r, hr, h2⟩ := (mem_angleOf _).1 h1
  have d1 := hθ.dφ z.1.1 (pairPt_nodal (.inl z, false)) w₁
  have d2 := hθ.dφ z.1.2 (pairPt_nodal (.inl z, true)) w₂
  simp only at h2
  rw [d1, d2, hw₁, hw₂, mul_one, ← Complex.exp_add, ← Complex.exp_add] at h2
  have h3 := ray_eq (ϑ := θ z.1.1 + θ z.1.2 + ((ZSp.par x'.2.2).1 z).2.2.2) (ϑ' := ((ZSp.par x.2.2).1 (hc.iface z)).2.2.2) one_pos hr (by
    rw [Complex.ofReal_one, one_mul]; refine Eq.trans ?_ h2; congr 1; push_cast; ring)
  simp only [AddCircle.coe_add] at h3
  change ((((ZSp.par x'.2.2).1 z).2.2.2 : ℝ) : S¹) = (((ZSp.par x.2.2).1 (hc.iface z)).2.2.2 : ℝ) - θ z.1.1 - θ z.1.2
  refine Eq.trans ?_ (congrArg (fun t : S¹ => t - θ z.1.1 - θ z.1.2) h3)
  abel

end Rot

/-! ## 3. `τ` -/

section Tau

variable {β : ℝ → ℝ} {hβ : IsCutoff β} {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y).Iso (NodedSurface.sigma Y)}
  {θ : (NodedSurface.sigma Y).S → ℝ} {x x' : (GSp δ hB N) 0}

/-- **The map after `τ` on the disc at a nodal point**, in terms of the maps on the two discs of the pair, in either order. -/
theorem mapOf_tau_cut (hx : x ∈ tauDom hβ 𝔅 L hB) {p : FloorNode B} {u v : (NodedSurface.sigma Y).S} (hp : p.1 = s(u, v)) (h0 : x.2.1 p ≠ 0) {q : ℝ × ℝ} (hq : 0 ≤ q.1) :
    mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) ((NodedSurface.sigma Y).polar (𝔅.chart u) q) =
      nodeCut β (x.2.1 p) (fun q => mapOf δ 𝔅 L hB x.2.2 ((NodedSurface.sigma Y).polar (𝔅.chart u) q))
        (fun q => mapOf δ 𝔅 L hB x.2.2 ((NodedSurface.sigma Y).polar (𝔅.chart v) q)) q := by
  have hR := six_lt h0 (hx.1.2.1 p)
  have e1 : ∀ q : ℝ × ℝ, 0 ≤ q.1 → mapOf δ 𝔅 L hB x.2.2 ((NodedSurface.sigma Y).polar (𝔅.chart (nodeL p)) q) = nodeX (ndIn 𝔅 L hB p x).1 (ndIn 𝔅 L hB p x).2 (q.1, q.2 + 0) := fun q hq => by
    rw [add_zero]; exact mapOf_nodeX 𝔅 L (node_mem p) (nodeL_notMem p) x.2.2 hq
  have e2 : ∀ q : ℝ × ℝ, 0 ≤ q.1 → mapOf δ 𝔅 L hB x.2.2 ((NodedSurface.sigma Y).polar (𝔅.chart (nodeR p)) q) = nodeY (ndIn 𝔅 L hB p x).1 (ndIn 𝔅 L hB p x).2 (q.1, q.2 + 0) := fun q hq => by
    rw [add_zero]; exact mapOf_nodeY 𝔅 L (node_mem p) (nodeL_notMem p) x.2.2 hq
  have ht : ((glTwist (x.2.1 p) : ℝ) : S¹) = (glTwist (x.2.1 p) : ℝ) - ((0 : ℝ) : S¹) - ((0 : ℝ) : S¹) := by simp
  rw [← node_mk] at hp
  rcases Sym2.eq_iff.1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [nodeCut_rotate hβ hR rfl ht (isPerSnd_nodeX _ _) (isPerSnd_nodeY _ _) e1 e2 hq, add_zero]
    exact (mapOf_tau_nodeL hx p hq).trans (nodeX_cut hβ h0 (hx.1.2.1 p) _ _ hq)
  · rw [nodeCut_rotate hβ hR rfl ht (isPerSnd_nodeY _ _) (isPerSnd_nodeX _ _) e2 e1 hq, add_zero]
    exact (mapOf_tau_nodeR hx p hq).trans (nodeY_cut hβ h0 (hx.1.2.1 p) _ _ hq)

variable (hc : CombIso e B B) (hθ : IsRot 𝔅 e θ) (hγ : ∀ z : IfacePair B, L.γ (e.φ z.1.1) = L.γ z.1.1) (h : Pulled 𝔅 L hB e θ x' x)
  (hx : x ∈ tauDom hβ 𝔅 L hB) (hx' : x' ∈ tauDom hβ 𝔅 L hB)

include hc in
/-- The image of a nodal pair inside a floor. -/
theorem exists_floorNode_map (p : FloorNode B) {u v : (NodedSurface.sigma Y).S} (hp : p.1 = s(u, v)) : ∃ p' : FloorNode B, p'.1 = s(e.φ u, e.φ v) := by
  refine ⟨⟨s(e.φ u, e.φ v), (e.mem_nodes_iff u v).2 (hp ▸ p.2.1), fun y hy => ?_⟩, rfl⟩
  have hu : u ∉ B.punct := p.2.2 _ (hp ▸ Sym2.mem_mk_left _ _)
  have hv : v ∉ B.punct := p.2.2 _ (hp ▸ Sym2.mem_mk_right _ _)
  rcases Sym2.mem_iff.1 hy with rfl | rfl
  · exact fun h => hu ((hc.mem_punct u).2 h)
  · exact fun h => hv ((hc.mem_punct v).2 h)

include hc hθ hγ h hx hx'

/-- **On the discs of the pairs.** -/
theorem Pulled.tau_polar (j : IfacePair B ⊕ FloorNode B) (b : Bool) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x') ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p) =
      mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) (e.φ ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p)) := by
  have hpull : ∀ (q : (IfacePair B ⊕ FloorNode B) × Bool) (p : ℝ × ℝ), 0 ≤ p.1 → mapOf δ 𝔅 L hB x'.2.2 ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt q)) p) =
      mapOf δ 𝔅 L hB x.2.2 ((NodedSurface.sigma Y).polar (𝔅.chart (e.φ (pairPt q))) (p.1, p.2 + θ (pairPt q))) := fun q p hp => by
    rw [h.pull.1 _ (polar_pair_notMem (hB := hB) q.1 q.2 hp), hθ.polar _ (pairPt_nodal q) p hp]
  rw [hθ.polar _ (pairPt_nodal (j, b)) p hp]
  rcases j with z | z
  · have ho : B.orbit z.1.1 = B.orbit (hc.iface z).1.1 := hc.orbit _
    have eo : ifaceOrb δ L hB z = ifaceOrb δ L hB (hc.iface z) :=
      WOrbitRN.congr _ _ _ _ _ _ _ _ _ _ (congrArg (L.emb ∘ ·) (hγ z).symm) (by simp only [perOf, ho])
        (by simp only [covOf, ho]) (congrArg δ.wt ho)
    have er : x'.1 (ifaceIdx hB z) = x.1 (ifaceIdx hB (hc.iface z)) := by
      rw [h.r]; exact congrArg x.1 (Fin.ext (hc.floor _))
    have hX : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ifX (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (ifPar hB z x'.2.2) (ifaceH 𝔅 L hB z x'.2.2) p =
        ifX (ifaceOrb δ L hB (hc.iface z)) (L.emb ∘ L.γ (hc.iface z).1.1) (ifPar hB (hc.iface z) x.2.2) (ifaceH 𝔅 L hB (hc.iface z) x.2.2) (p.1, p.2 + θ z.1.1) := fun p hp =>
      (mapOf_lower 𝔅 L z x'.2.2 hp).symm.trans ((hpull (.inl z, false) p hp).trans (mapOf_lower 𝔅 L (hc.iface z) x.2.2 (p := (p.1, p.2 + θ z.1.1)) hp))
    have hY : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ifY (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (ifPar hB z x'.2.2) (ifaceH 𝔅 L hB z x'.2.2) p =
        ifY (ifaceOrb δ L hB (hc.iface z)) (L.emb ∘ L.γ (hc.iface z).1.1) (ifPar hB (hc.iface z) x.2.2) (ifaceH 𝔅 L hB (hc.iface z) x.2.2) (p.1, p.2 + θ z.1.2) := fun p hp =>
      (mapOf_upper 𝔅 L z x'.2.2 hp).symm.trans ((hpull (.inl z, true) p hp).trans (mapOf_upper 𝔅 L (hc.iface z) x.2.2 (p := (p.1, p.2 + θ z.1.2)) hp))
    have key := ifCo_rotate' hβ eo (congrArg (L.emb ∘ ·) (hγ z).symm) (mem_ifaceOrb δ L hB (hc.iface z)) (mem_ifaceOrb δ L hB z) er (hx.2 _)
      (mem_corePar hx (hc.iface z)) hX hY (h.angle hc hθ z) hp
    cases b
    · exact (mapOf_tau_lower hx' z hp).trans (key.1.trans (mapOf_tau_lower hx (hc.iface z) (p := (p.1, p.2 + θ z.1.1)) hp).symm)
    · exact (mapOf_tau_upper hx' z hp).trans (key.2.trans (mapOf_tau_upper hx (hc.iface z) (p := (p.1, p.2 + θ z.1.2)) hp).symm)
  · -- the two points of the pair, the first one the centre of the disc in question
    obtain ⟨u, v, hu, huv, hv⟩ : ∃ u v, u = pairPt (B := B) (.inr z, b) ∧ z.1 = s(u, v) ∧ v = pairPt (B := B) (.inr z, !b) := by
      cases b
      · exact ⟨_, _, rfl, (node_mk z).symm, rfl⟩
      · exact ⟨_, _, rfl, (node_mk z).symm.trans Sym2.eq_swap, rfl⟩
    obtain ⟨z', hz'⟩ := exists_floorNode_map hc z huv
    have ha := h.a z z' u v huv hz'
    have hpu := fun p hp => hpull (.inr z, b) p hp
    have hpv := fun p hp => hpull (.inr z, !b) p hp
    rw [← hu] at hpu ⊢
    rw [← hv] at hpv
    have hn1 : ‖Complex.exp (-2 * Real.pi * (θ u + θ v) * Complex.I)‖ = 1 := by
      rw [show (-2 * Real.pi * (θ u + θ v) * Complex.I : ℂ) = ((-2 * Real.pi * (θ u + θ v) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hn : ‖x'.2.1 z‖ = ‖x.2.1 z'‖ := by rw [ha, norm_mul, hn1, one_mul]
    by_cases h0 : x'.2.1 z = 0
    · have h0' : x.2.1 z' = 0 := by rw [ha, h0, mul_zero]
      obtain ⟨b', hb'⟩ : ∃ b', pairPt (B := B) (.inr z', b') = e.φ u := by
        rcases Sym2.eq_iff.1 ((node_mk z').trans hz') with ⟨h1, -⟩ | ⟨-, h1⟩
        · exact ⟨false, h1⟩
        · exact ⟨true, h1⟩
      have e1 := mapOf_tau_low hβ hx' (.inr z) b hp fun h1 => absurd h0 h1
      have e2 := mapOf_tau_low hβ hx (.inr z') b' (p := (p.1, p.2 + θ u)) hp fun h1 => absurd h0' h1
      rw [← hu] at e1
      rw [hb'] at e2
      rw [e1, e2, hpu p hp]
    · have h0' : x.2.1 z' ≠ 0 := by rw [← norm_ne_zero_iff, ← hn]; exact norm_ne_zero_iff.2 h0
      rw [mapOf_tau_cut hx' huv h0 hp, mapOf_tau_cut hx hz' h0' (q := (p.1, p.2 + θ u)) hp]
      have hper : ∀ w, IsPerSnd fun q => mapOf δ 𝔅 L hB x.2.2 ((NodedSurface.sigma Y).polar (𝔅.chart w) q) := fun w s t t' _ ht =>
        congrArg (mapOf δ 𝔅 L hB x.2.2) (polar_congr _ s ht)
      refine nodeCut_rotate hβ (six_lt h0' (hx.1.2.1 z')) (congrArg expProfile hn) (θ := θ u) (θ' := θ v) ?_ (hper _) (hper _) hpu hpv hp
      have ht : ((glTwist (x.2.1 z') : ℝ) : S¹) = (glTwist (x'.2.1 z) : ℝ) + ((θ u + θ v : ℝ) : S¹) := by
        refine glTwist_eq_of_eq h0' ?_
        rw [← hn, neg_add, cis_add, ← mul_assoc, ← eq_mul_cis_glTwist, ← AddCircle.coe_neg, cis_coe, ha, mul_comm]
        congr 2; push_cast; ring
      rw [ht, AddCircle.coe_add]; abel

/-- **`τ(x')` is obtained from `τ(x)` by `e`.** -/
theorem Pulled.tau : Pulled 𝔅 L hB e θ (tau hβ 𝔅 L hB x') (tau hβ 𝔅 L hB x) := by
  refine ⟨h.r, h.a, fun y hy => ?_, fun z z' => ?_⟩
  · change mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x') y = mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) (e.φ y)
    by_cases hd : ∃ q, y ∈ 𝔅.disc (pairPt (B := B) q)
    · obtain ⟨⟨j, b⟩, hd⟩ := hd
      rcases disc_cases hd with rfl | ⟨p, hp, rfl⟩
      · have hy' : e.φ (pairPt (j, b)) ∉ B.punct := fun h1 => hy ((hc.mem_punct _).2 h1)
        have h1 := (chart_hol (𝔅 := 𝔅) (pairPt (j, b))).tendsto_polar 0
        have c1 := ((continuousAt_mapOf 𝔅 (L := L) hB hy (tauV hβ 𝔅 L hB x')).tendsto.comp (tendsto_const_nhds.prodMk_nhds h1))
        have c2 := ((continuousAt_mapOf 𝔅 (L := L) hB hy' (tauV hβ 𝔅 L hB x)).tendsto.comp (tendsto_const_nhds.prodMk_nhds ((e.φ.continuous.tendsto _).comp h1)))
        refine tendsto_nhds_unique (c1.congr' ?_) c2
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
        exact h.tau_polar hc hθ hγ hx hx' j b (p := (s, 0)) hs
      · exact h.tau_polar hc hθ hγ hx hx' j b hp
    · push Not at hd
      rw [mapOf_tau_off hd, h.pull.1 y hy, mapOf_tau_off]
      intro q hq
      obtain ⟨w, hw⟩ := e.surjective (pairPt q)
      have hn : s(w, e.φ.symm (pairPt (q.1, !q.2))) ∈ (NodedSurface.sigma Y).nodes := by
        rw [← e.mem_nodes_iff, hw, e.φ.apply_symm_apply]
        exact pairPt_nodes' q.1 q.2
      obtain ⟨j, b, hj, -⟩ := exists_pair (hB := hB) hn
      rcases disc_cases hq with h1 | ⟨p, hp, h1⟩
      · have h2 : y = pairPt (j, b) := e.φ.injective (by change e.φ y = e.φ _; rw [hj, hw, h1])
        exact hd (j, b) (by rw [h2]; exact 𝔅.mem_disc (pairPt_mem (j, b)))
      · have h2 : y = (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) (p.1, p.2 - θ (pairPt (j, b))) := by
          refine e.φ.injective ?_
          change e.φ y = e.φ _
          have h3 := hθ.polar _ (pairPt_nodal (j, b)) (p.1, p.2 - θ (pairPt (j, b))) hp
          rw [h3, hj, hw, sub_add_cancel, h1]
        exact hd (j, b) (by rw [h2]; exact polar_mem_disc _ (p := (_, _)) hp)
  · have e1 : ∀ (y : (GSp δ hB N) 0) (z z' : (NodedSurface.sigma Y).S), angleOf δ 𝔅 hB (SFT.tau hβ 𝔅 L hB y).2.2 z z' = angleOf δ 𝔅 hB y.2.2 z z' := fun y z z' => by
      have h1 : ∀ z, ((ZSp.par (tauV hβ 𝔅 L hB y)).1 z).2.2.2 = ((ZSp.par y.2.2).1 z).2.2.2 := fun z => by rw [par_tauV]; rfl
      simp only [angleOf, SFT.tau, h1]
    rw [e1, h.pull.2, e1]

end Tau

/-! ## 4. `P` and `κ` -/

section Rest

variable {β : ℝ → ℝ} {hβ : IsCutoff β} {𝔅 : BuildingDisks B} {L : BaseLoops B N} {R : TargetProj L} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {e : (NodedSurface.sigma Y).Iso (NodedSurface.sigma Y)} {θ : (NodedSurface.sigma Y).S → ℝ} {x x' : (GSp δ hB N) 0}

lemma angleOf_congr {v v' : (ZSp δ hB N) 0} (h : ZSp.par v' = ZSp.par v) (z z' : (NodedSurface.sigma Y).S) : angleOf δ 𝔅 hB v' z z' = angleOf δ 𝔅 hB v z z' := by
  simp only [angleOf, h]

theorem Pulled.push (hc : CombIso e B B) (h : Pulled 𝔅 L hB e θ x' x) : Pulled 𝔅 L hB e θ (pushG 𝔅 R hB x') (pushG 𝔅 R hB x) := by
  refine ⟨h.r, h.a, fun y hy => ?_, fun z z' => ?_⟩
  · change mapOf δ 𝔅 L hB (pushV 𝔅 R hB x'.2.2) y = mapOf δ 𝔅 L hB (pushV 𝔅 R hB x.2.2) (e.φ y)
    rw [mapOf_pushV 𝔅 R hB _ hy, mapOf_pushV 𝔅 R hB _ fun h1 => hy ((hc.mem_punct _).2 h1), h.pull.1 y hy]
  · change angleOf δ 𝔅 hB (pushV 𝔅 R hB x'.2.2) z z' = {w | _ ∈ angleOf δ 𝔅 hB (pushV 𝔅 R hB x.2.2) _ _}
    rw [angleOf_congr (par_pushV 𝔅 R hB _), h.pull.2, angleOf_congr (par_pushV 𝔅 R hB _)]

/-- **`P(x')` is obtained from `P(x)` by `e`.** -/
theorem Pulled.tgt (hc : CombIso e B B) (hθ : IsRot 𝔅 e θ) (hγ : ∀ z : IfacePair B, L.γ (e.φ z.1.1) = L.γ z.1.1) (h : Pulled 𝔅 L hB e θ x' x)
    (hx : x ∈ tgtVal hβ 𝔅 R hB) (hx' : x' ∈ tgtVal hβ 𝔅 R hB) : Pulled 𝔅 L hB e θ (tgt hβ 𝔅 R hB x') (tgt hβ 𝔅 R hB x) :=
  ((h.tau hc hθ hγ hx.1 hx'.1).push hc).tau hc hθ hγ (pushG_mem hx) (pushG_mem hx')

variable {A : Anchors B} {K : Constraints 𝔅 A L.emb R.toFun}

/-- **`κ(x')` is obtained from `κ(x)` by `e`**, if the constraints are invariant. -/
theorem Pulled.kap (hK : K.IsInv e) (hc : CombIso e B B) (h : Pulled 𝔅 L hB e θ x' x) (hx : x.2.2 ∈ K.dom L hB) :
    Pulled 𝔅 L hB e θ (kapG L hB K x') (kapG L hB K x) :=
  ⟨h.r, h.a, (Constraints.isPullOf_kap hK hc h.pull hx).2, h.pull.2⟩

end Rest

/-! ## 5. The automorphisms of the building -/

section Aut

variable [T2Space Q] {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}
  (𝓕 : BuildingFamily B P F₀)

lemma exp_mul_expPolar (θ : ℝ) (p : ℝ × ℝ) : Complex.exp (-2 * Real.pi * θ * Complex.I) * expPolar p = expPolar (p.1, p.2 + θ) := by
  rw [expPolar, expPolar, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- If `e` is a rotation in polar coordinates, then its differential at `z` is the rotation. -/
theorem dφ_of_polar {𝔅 : BuildingDisks B} {e : (NodedSurface.sigma Y).Iso (NodedSurface.sigma Y)} {z : (NodedSurface.sigma Y).S} {θ : ℝ}
    (h : ∀ p : ℝ × ℝ, 0 ≤ p.1 → e.φ ((NodedSurface.sigma Y).polar (𝔅.chart z) p) = (NodedSurface.sigma Y).polar (𝔅.chart (e.φ z)) (p.1, p.2 + θ)) (ht : closedBall 0 1 ⊆ (𝔅.chart (e.φ z)).target) (v : E2) :
    (NodedSurface.sigma Y).dφ (𝔅.chart (e.φ z)) (e.φ z) (e.D z v) = Complex.exp (-2 * Real.pi * θ * Complex.I) * (NodedSurface.sigma Y).dφ (𝔅.chart z) z v := by
  have hφ := chart_hol (𝔅 := 𝔅) z
  have hψ := chart_hol (𝔅 := 𝔅) (e.φ z)
  set ρ := Complex.exp (-2 * Real.pi * θ * Complex.I) with hρ
  have ev : (e.chart (𝔅.chart (e.φ z)) : (NodedSurface.sigma Y).S → ℂ) =ᶠ[𝓝 z] fun q => ρ * 𝔅.chart z q := by
    have h5 : (𝔅.chart z) ⁻¹' ball 0 1 ∈ 𝓝 z := ((𝔅.chart z).continuousAt hφ.1).preimage_mem_nhds (by rw [hφ.2.1]; exact ball_mem_nhds _ one_pos)
    filter_upwards [h5, (𝔅.chart z).open_source.mem_nhds hφ.1] with y hy hys
    by_cases h0 : 𝔅.chart z y = 0
    · obtain rfl : y = z := (𝔅.chart z).injOn hys hφ.1 (h0.trans hφ.2.1.symm)
      rw [h0, mul_zero]; exact hψ.2.1
    · obtain ⟨p, hp, -⟩ := exists_expPolar_eq h0
      have hy1 := mem_ball_zero_iff.1 hy
      rw [← hp, GWMemoir.norm_expPolar, Real.exp_lt_one_iff] at hy1
      have hp1 : 0 ≤ p.1 := by nlinarith [Real.pi_pos]
      have hy2 : y = (NodedSurface.sigma Y).polar (𝔅.chart z) p := by rw [NodedSurface.polar, hp, (𝔅.chart z).left_inv hys]
      change 𝔅.chart (e.φ z) (e.φ y) = ρ * 𝔅.chart z y
      rw [← hp, hρ, exp_mul_expPolar, hy2, h p hp1]
      exact (𝔅.chart (e.φ z)).right_inv (ht (expPolar_mem_ball (p := (p.1, p.2 + θ)) hp1))
  have h3 := (hφ.2.2 z hφ.1).1
  have h4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun q => ρ * 𝔅.chart z q) z ((ContinuousLinearMap.mul ℝ ℂ ρ).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (𝔅.chart z) z)) :=
    (ContinuousLinearMap.mul ℝ ℂ ρ).hasMFDerivAt.comp z h3.hasMFDerivAt
  have h5 := (e.mfderiv_chart (hψ.2.2 (e.φ z) hψ.1).1).symm.trans (ev.mfderiv_eq.trans h4.mfderiv)
  exact congrArg (fun T : E2 →L[ℝ] ℂ => T v) h5

lemma BuildingFamily.restrPar_eq (o : ∀ c, (𝓕.S.G c).Param) {q : FloorNode B} {c : I} {e : (Y c).nodes} (h : q.1 = Sym2.map (Sigma.mk c) e.1) :
    (𝓕.restrPar o).1 q = (o c).1 e := by
  obtain ⟨q, hq⟩ := q
  obtain rfl : q = _ := h
  exact 𝓕.restrPar_apply o hq

variable {𝓕} in
theorem BuildingFamily.exists_isRot (g : Building.Iso (bld hB) (bld hB)) (hg : g.φ.φ '' P = P) : ∃ θ : (NodedSurface.sigma Y).S → ℝ, IsRot 𝓕.𝔅 g.φ θ ∧
    ∀ (c c' : I) (h : (isoMulti g hg).perm c = c') (x : nodalPts (Y c)),
      rot ((isoMulti g hg).pieceTo h).1 (𝓕.S.G c).𝒟 (𝓕.S.G c').𝒟 x = Complex.exp (-2 * Real.pi * θ ⟨c, x.1⟩ * Complex.I) := by
  classical
  let θ : (NodedSurface.sigma Y).S → ℝ := fun z => if h : z.2 ∈ nodalPts (Y z.1) then glTwist (rot ((isoMulti g hg).pieceTo (c := z.1) rfl).1 (𝓕.S.G z.1).𝒟 (𝓕.S.G _).𝒟 ⟨z.2, h⟩) else 0
  have hθ : ∀ (c c' : I) (h : (isoMulti g hg).perm c = c') (x : nodalPts (Y c)),
      rot ((isoMulti g hg).pieceTo h).1 (𝓕.S.G c).𝒟 (𝓕.S.G c').𝒟 x = Complex.exp (-2 * Real.pi * θ ⟨c, x.1⟩ * Complex.I) := by
    rintro c _ rfl x
    have h1 : θ ⟨c, x.1⟩ = glTwist (rot ((isoMulti g hg).pieceTo (c := c) rfl).1 (𝓕.S.G c).𝒟 (𝓕.S.G _).𝒟 x) := dif_pos x.2
    have h2 := Neck.glTwist_spec (rot ((isoMulti g hg).pieceTo (c := c) rfl).1 (𝓕.S.G c).𝒟 (𝓕.S.G _).𝒟 x)
    have hn := (𝓕.S.mapsDisks ((isoMulti g hg).pieceTo (c := c) rfl)).norm_rot x
    refine h2.trans ?_
    rw [h1]
    refine (congrArg (fun t : ℝ => (t : ℂ) * _) hn).trans ?_
    rw [Complex.ofReal_one, one_mul]
    congr 1; ring
  have hpol : ∀ z ∈ (NodedSurface.sigma Y).nodalPts, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      g.φ.φ ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z) p) = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart (g.φ.φ z)) (p.1, p.2 + θ z) := by
    rintro ⟨c, y⟩ hz p hp
    let x : nodalPts (Y c) := ⟨y, mem_nodalPts_sigma.1 hz⟩
    set G := (isoMulti g hg).pieceTo (c := c) rfl with hG
    have h1 : ∀ q : (Y c).S, g.φ.φ ⟨c, q⟩ = ⟨_, G.φ q⟩ := fun q => (isoMulti g hg).app_eq_pieceTo rfl q
    have h2 := polar_chart (𝔅 := 𝓕.𝔅) x p hB
    have h3 := polar_chart (𝔅 := 𝓕.𝔅) (nodalMap G.1 x) (p.1, p.2 + θ ⟨c, y⟩) hB
    have h4 : g.φ.φ ⟨c, y⟩ = ⟨_, (nodalMap G.1 x).1⟩ := h1 y
    refine (congrArg g.φ.φ h2).trans ((h1 _).trans (Eq.trans (congrArg (Sigma.mk _) ?_) (h3.symm.trans
      (congrArg (fun w => (NodedSurface.sigma Y).polar (𝓕.𝔅.chart w) (p.1, p.2 + θ ⟨c, y⟩)) h4.symm))))
    rw [𝓕.discs, 𝓕.discs, ← exp_mul_expPolar, ← hθ c _ rfl x]
    exact (𝓕.S.mapsDisks G).apply_pt x (mem_closedBall_zero_iff.1 (expPolar_mem_ball hp))
  refine ⟨θ, ⟨hpol, fun z hz => dφ_of_polar (hpol z hz) (𝓕.𝔅.isHolChart (Or.inr ?_)).2⟩, hθ⟩
  exact ((g.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt).mem_nodalPts z).1 hz

variable (hP : ∀ f : Building.Iso (bld hB) (bld hB), f.φ.φ '' P = P) {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀)

/-- **`(r, g ∗ a, ũ ∘ g⁻¹)` is obtained from `(r, a, ũ)` by `g⁻¹`.** -/
theorem BuildingFamily.exists_pulled (f : Building.Iso (bld hB) (bld hB)) : ∃ θ : (NodedSurface.sigma Y).S → ℝ, IsRot 𝓕.𝔅 f.symm.φ θ ∧
    ∀ p : (𝓕.PSp N hB) 0, Pulled 𝓕.𝔅 L hB f.symm.φ θ (𝓕.smulP h₀ f (hP f) p).1 p.1 := by
  obtain ⟨θ, h1, h2⟩ := exists_isRot (𝓕 := 𝓕) f.symm (hP f.symm)
  refine ⟨θ, h1, fun p => ⟨rfl, fun q q' u v hq hq' => ?_, 𝓕.smulP_isPullOf h₀ f (hP f) p⟩⟩
  set a' := 𝓕.smulAV f (hP f) (p.1.2.1, p.2) with ha'
  have h3 : 𝓕.smulAV f.symm (hP f.symm) a' = (p.1.2.1, p.2) := by
    rw [ha', ← 𝓕.smulAV_trans f f.symm (hP f) (hP f.symm) (hP _)]
    have h4 : f.trans f.symm = Building.Iso.refl (bld hB) := Building.Iso.ext (NodedSurface.Iso.ext fun x => f.φ.φ.symm_apply_apply x)
    simp only [h4]
    exact 𝓕.smulAV_refl _ _
  obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 (hq ▸ q.2.1)
  set g := isoMulti f.symm (hP f.symm) with hg
  set G := g.pieceTo (c := c) rfl with hG
  have h5 : ∀ y : (Y c).S, f.symm.φ.φ ⟨c, y⟩ = ⟨_, G.φ y⟩ := fun y => g.app_eq_pieceTo rfl y
  have e1 : ∀ (d : I) (y : nodalPts (Y d)), Sym2.map (Sigma.mk d) (nodeOf y).1 = s((⟨d, y.1⟩ : (NodedSurface.sigma Y).S), ⟨d, (partner y).1⟩) := fun d y => by rw [nodeOf_eq]; rfl
  have e2 : q.1 = Sym2.map (Sigma.mk c) (nodeOf x).1 := hq.trans (e1 c x).symm
  have e3 : q'.1 = Sym2.map (Sigma.mk (g.perm c)) (nodeOf (nodalMap G.1 x)).1 := by
    have e4 : (partner (nodalMap G.1 x)).1 = G.φ (partner x).1 := congrArg Subtype.val (nodalMap_partner G.1 x).symm
    refine hq'.trans (Eq.trans ?_ (e1 _ (nodalMap G.1 x)).symm)
    exact congrArg₂ (fun a b => s(a, b)) (h5 x.1) ((h5 (partner x).1).trans (congrArg (Sigma.mk _) e4.symm))
  have e5 : p.1.2.1 q' = (𝓕.S.smulAll g (𝓕.fullPar a') (g.perm c)).1 (nodeOf (nodalMap G.1 x)) := (congrFun (congrArg Prod.fst h3) q').symm.trans (𝓕.restrPar_eq _ e3)
  have e6 : a'.1 q = (𝓕.fullPar a' c).1 (nodeOf x) := (congrFun (congrArg Prod.fst (𝓕.restrPar_fullPar a')) q).symm.trans (𝓕.restrPar_eq _ e2)
  refine e5.trans (Eq.trans ?_ (congrArg (_ * ·) e6.symm))
  rw [GluingSystem.smulAll_eq g _ rfl]
  refine (mapN_apply G.1 _ x).trans (congrArg (· * _) ?_)
  refine (congrArg₂ (· * ·) (h2 c _ rfl x) (h2 c _ rfl (partner x))).trans ?_
  rw [← Complex.exp_add]
  congr 1; ring

end Aut

end SFT
