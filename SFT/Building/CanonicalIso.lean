import SFT.Building.RetractionEquivariance
import SFT.Building.GluedMember

/-!
# The canonical isomorphisms `Ψ(f, p) : Ψ(p) → Ψ(f ∗ p)` of the glued buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.3 and 10; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 18; blueprint
for the stable buildings, 9.4.

Let `f` be an automorphism of the building which preserves `Ξ`, and `p = ((r, a, ũ), v)`.

* **`Pulled.glPar`**: the gluing parameters at all nodal pairs, the interfaces included, change by the rotations of the discs.
* **`BuildingFamily.famPar_smulP`**: `(ã, v)(f ∗ p) = f ∗ (ã, v)(p)`.
* `BuildingFamily.mem_dom_smulP`, **`BuildingFamily.glueMap_smulP`**: `w_{f ∗ p}(f(y)) = w_p(y)`.
* **`BuildingFamily.exists_canonIso`**, `canonIso`, `canonIso_proj`: the isomorphism `Ψ(f, p)` of the glued buildings, `[y] ↦ [f(y)]`. `iso_ext_proj`, `canon_trans`: it is determined by
  this formula, and `Ψ(f', f ∗ p) ∘ Ψ(f, p) = Ψ(f' ∘ f, p)`; **`canon_faithful`**: `Ψ(f, p) = Id` on the core only for `f = Id`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

/-! ## 1. The glued map and isomorphisms which map discs to discs -/

section Transport

variable {X Y : NodalSurface 0} {g : X.Iso Y} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y} {c : PlumbingPar X} {c' : PlumbingPar Y}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {β : ℝ → ℝ} {U : X.S → F} {U' : Y.S → F}

/-- **The formula for the glued map commutes with isomorphisms** which map discs to discs. -/
theorem preVec_transports (hg : MapsDisks g 𝒟 𝒟') (hc : Transports g 𝒟 𝒟' c c') {p : X.S} (hp : p ∈ 𝒟.dom c) (h1 : U' (g.φ p) = U p) (h2 : ∀ x q, 𝒟.RelAt c x p q → U' (g.φ q) = U q) :
    preVec 𝒟' c' β U' (g.φ p) = preVec 𝒟 c β U p := by
  by_cases h : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1
  · obtain ⟨x, h0, hx⟩ := h
    have h3 := relAt_trans h0 hx ((mem_dom_iff (disk_subset_cdisk x 1 hx)).1 hp h0)
    have h4 := (hc.relAt_iff hg x p _).2 h3
    have h5 : weight β (c'.at' (nodalMap g x)) (𝒟'.chart (nodalMap g x) (g.φ p)) = weight β (c.at' x) (𝒟.chart x p) := by
      rw [weight, weight, radius, radius, radius, radius, hc.norm_at hg, hg.norm_chart_apply x (disk_subset_cdisk _ _ hx)]
    rw [preVec_of_mem h0 hx, preVec_of_mem h4.1 h4.2.1, ← h4.eq_trans, h5, h1, h2 x _ h3]
  · rw [preVec_of_notMem fun x h0 hx => h ⟨x, h0, hx⟩, preVec_of_notMem fun y h0 hy => ?_, h1]
    obtain ⟨x, rfl⟩ := nodalMap_surjective g y
    exact h ⟨x, mt (hc.at_eq_zero hg x).2 h0, (hg.apply_mem_disk_iff x).1 hy⟩

end Transport

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 2. The gluing parameters -/

section Par

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y).Iso (NodedSurface.sigma Y)} {θ : (NodedSurface.sigma Y).S → ℝ}

/-- A nodal pair is an interface pair, in one of the two orders, or a pair inside a floor. -/
theorem node_cases (hB : B.IsBuilding 3 (δ.δ 0).δ) {u v : (NodedSurface.sigma Y).S} (h : s(u, v) ∈ (NodedSurface.sigma Y).nodes) :
    B.IsIface u v ∨ B.IsIface v u ∨ ∀ y ∈ s(u, v), y ∉ B.punct := by
  rcases hB.floor_node u v h with h1 | h1 | h1
  · have key : ∀ y y', s(y, y') = s(u, v) → B.floor y = B.floor y' → y ∉ B.punct := fun y y' hy hf hp => by
      have hn : s(y, y') ∈ (NodedSurface.sigma Y).nodes := hy ▸ h
      have hp' : ∀ z, s(y, z) ∈ (NodedSurface.sigma Y).nodes → z = y' := fun z hz => by
        have h2 := (NodedSurface.sigma Y).disjoint _ hz _ hn y (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        exact Sym2.congr_right.1 h2
      have hfree : y ∉ B.neg ∪ B.pos := fun hf => Set.disjoint_left.1 hB.free_nodal (hf.elim (fun h => Or.inl (Or.inl h)) Or.inr) ⟨_, hn, Sym2.mem_mk_left _ _⟩
      rcases hp with (hp | ⟨z, hz⟩) | (hp | ⟨z, hz⟩)
      · exact hfree (Or.inr hp)
      · have h3 := hz.2; rw [hp' z hz.1] at h3; omega
      · exact hfree (Or.inl hp)
      · have h3 := hz.2; rw [hp' z (Sym2.eq_swap ▸ hz.1)] at h3; omega
    refine Or.inr (Or.inr fun y hy => ?_)
    rcases Sym2.mem_iff.1 hy with rfl | rfl
    · exact key _ _ rfl h1
    · exact key _ _ Sym2.eq_swap h1.symm
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)

variable (hc : CombIso e B B) (hθ : IsRot 𝔅 e θ) (hγ : ∀ z : IfacePair B, L.γ (e.φ z.1.1) = L.γ z.1.1) {x' x : (GSp δ hB N) 0} (h : Pulled 𝔅 L hB e θ x' x)
include hc hθ hγ h

/-- The constants of the maps at an interface pair are preserved. -/
theorem Pulled.ifPar (z : IfacePair B) : (ifPar hB (hc.iface z) x.2.2).1 = (SFT.ifPar hB z x'.2.2).1 ∧ (SFT.ifPar hB (hc.iface z) x.2.2).2.1 = (SFT.ifPar hB z x'.2.2).2.1 := by
  have hpull : ∀ (q : (IfacePair B ⊕ FloorNode B) × Bool) (p : ℝ × ℝ), 0 ≤ p.1 → mapOf δ 𝔅 L hB x'.2.2 ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt q)) p) =
      mapOf δ 𝔅 L hB x.2.2 ((NodedSurface.sigma Y).polar (𝔅.chart (e.φ (pairPt q))) (p.1, p.2 + θ (pairPt q))) := fun q p hp => by
    rw [h.pull.1 _ (polar_pair_notMem (hB := hB) q.1 q.2 hp), hθ.polar _ (pairPt_nodal q) p hp]
  have ho : B.orbit z.1.1 = B.orbit (hc.iface z).1.1 := hc.orbit _
  have eo : ifaceOrb δ L hB z = ifaceOrb δ L hB (hc.iface z) :=
    WOrbitRN.congr _ _ _ _ _ _ _ _ _ _ (congrArg (L.emb ∘ ·) (hγ z).symm) (by simp only [perOf, ho]) (by simp only [covOf, ho]) (congrArg δ.wt ho)
  have hX : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ifX (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (SFT.ifPar hB z x'.2.2) (ifaceH 𝔅 L hB z x'.2.2) p =
      ifX (ifaceOrb δ L hB (hc.iface z)) (L.emb ∘ L.γ (hc.iface z).1.1) (SFT.ifPar hB (hc.iface z) x.2.2) (ifaceH 𝔅 L hB (hc.iface z) x.2.2) (p.1, p.2 + θ z.1.1) := fun p hp =>
    (mapOf_lower 𝔅 L z x'.2.2 hp).symm.trans ((hpull (.inl z, false) p hp).trans (mapOf_lower 𝔅 L (hc.iface z) x.2.2 (p := (p.1, p.2 + θ z.1.1)) hp))
  have hY : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ifY (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (SFT.ifPar hB z x'.2.2) (ifaceH 𝔅 L hB z x'.2.2) p =
      ifY (ifaceOrb δ L hB (hc.iface z)) (L.emb ∘ L.γ (hc.iface z).1.1) (SFT.ifPar hB (hc.iface z) x.2.2) (ifaceH 𝔅 L hB (hc.iface z) x.2.2) (p.1, p.2 + θ z.1.2) := fun p hp =>
    (mapOf_upper 𝔅 L z x'.2.2 hp).symm.trans ((hpull (.inl z, true) p hp).trans (mapOf_upper 𝔅 L (hc.iface z) x.2.2 (p := (p.1, p.2 + θ z.1.2)) hp))
  -- the two weighted orbits and base parametrizations are equal
  have key : ∀ {o o' : WOrbitRN N} {γ₀ γ₀' : S¹ → RN N} (_ : o' = o) (_ : γ₀' = γ₀) (_ : γ₀ ∈ o.cls) {P P' : W4} {h : (WeightedOrbit.sc o) 0} {h' : (WeightedOrbit.sc o') 0} {a b : ℝ},
      (∀ p : ℝ × ℝ, 0 ≤ p.1 → ifX o' γ₀' P' h' p = ifX o γ₀ P h (p.1, p.2 + a)) → (∀ p : ℝ × ℝ, 0 ≤ p.1 → ifY o' γ₀' P' h' p = ifY o γ₀ P h (p.1, p.2 + b)) →
      P.1 = P'.1 ∧ P.2.1 = P'.2.1 := by
    rintro o _ γ₀ _ rfl rfl hγ₀ P P' h h' a b h1 h2
    exact ⟨(ifX_params hγ₀ h1).1.symm, (ifY_params hγ₀ h2).symm⟩
  exact key eo (congrArg (L.emb ∘ ·) (hγ z).symm) (mem_ifaceOrb δ L hB (hc.iface z)) hX hY

/-- **The gluing parameters of `x' = x ∘ e` at all nodal pairs**: `ã_{e(u) e(v)}(x) = e^{-2πi(θ_u + θ_v)} ã_{uv}(x')`. -/
theorem Pulled.glPar {u v : (NodedSurface.sigma Y).S} (huv : s(u, v) ∈ (NodedSurface.sigma Y).nodes) :
    glPar x s(e.φ u, e.φ v) = Complex.exp (-2 * Real.pi * (θ u + θ v) * Complex.I) * SFT.glPar x' s(u, v) := by
  have key : ∀ z : IfacePair B, SFT.glPar x s(e.φ z.1.1, e.φ z.1.2) = Complex.exp (-2 * Real.pi * (θ z.1.1 + θ z.1.2) * Complex.I) * SFT.glPar x' s(z.1.1, z.1.2) := fun z => by
    obtain ⟨h1, h2⟩ := h.ifPar hc hθ hγ z
    have h3 := h.angle hc hθ z
    have h4 := glPar_iface x (hc.iface z)
    have hT : perOf B (hc.iface z).1.1 = perOf B z.1.1 := (perOf_congr (hc.orbit z.1.1)).1.symm
    have er : x.1 (ifaceIdx hB (hc.iface z)) = x'.1 (ifaceIdx hB z) := by rw [h.r]; exact congrArg x.1 (Fin.ext (hc.floor _).symm)
    refine h4.trans ?_
    rw [glPar_iface, parGl, parGl, hT]
    change orbitGluing _ (x.1 _) ((SFT.ifPar hB (hc.iface z) x.2.2).2.1 - (SFT.ifPar hB (hc.iface z) x.2.2).1) (SFT.ifPar hB (hc.iface z) x.2.2).2.2.2 =
      _ * orbitGluing _ (x'.1 _) ((SFT.ifPar hB z x'.2.2).2.1 - (SFT.ifPar hB z x'.2.2).1) (SFT.ifPar hB z x'.2.2).2.2.2
    rw [er, h1, h2, orbitGluing, orbitGluing, mul_left_comm, ← Complex.exp_add]
    refine congrArg (_ * ·) ?_
    obtain ⟨m, hm⟩ := circle_eq_iff.1 (show (((SFT.ifPar hB (hc.iface z) x.2.2).2.2.2 : ℝ) : S¹) = ((((SFT.ifPar hB z x'.2.2).2.2.2 + θ z.1.1 + θ z.1.2 : ℝ)) : S¹) by
      rw [AddCircle.coe_add, AddCircle.coe_add, h3]; abel)
    rw [Complex.exp_eq_exp_iff_exists_int]
    have hm' := congrArg (fun t : ℝ => (t : ℂ)) hm
    push_cast at hm'
    exact ⟨-m, by push_cast; linear_combination (-2 * Real.pi * Complex.I) * hm'⟩
  rcases node_cases hB huv with h1 | h1 | h1
  · exact key ⟨(u, v), h1⟩
  · have h2 := key ⟨(v, u), h1⟩
    rw [Sym2.eq_swap, h2, add_comm, Sym2.eq_swap]
  · let q : FloorNode B := ⟨s(u, v), huv, h1⟩
    obtain ⟨q', hq'⟩ := exists_floorNode_map hc q rfl
    rw [← hq', glPar_node]
    exact (h.a q q' u v rfl hq').trans (congrArg (_ * ·) (glPar_node x' q).symm)

/-- `x ∈ glueDom` if `x' = x ∘ e` is. -/
theorem Pulled.mem_glueDom (hx : x' ∈ glueDom hB) : x ∈ glueDom hB := by
  obtain ⟨h1, h2, h3⟩ := mem_glueDom_iff.1 hx
  refine mem_glueDom_iff.2 ⟨fun p' => ?_, h.r ▸ h2, fun z' => ?_⟩
  · obtain ⟨p, hp⟩ : ∃ p : FloorNode B, p'.1 = s(e.φ (nodeL p), e.φ (nodeR p)) := by
      obtain ⟨u, hu⟩ := e.φ.surjective (nodeL p')
      obtain ⟨v, hv⟩ := e.φ.surjective (nodeR p')
      have hn : s(u, v) ∈ (NodedSurface.sigma Y).nodes := (e.mem_nodes_iff _ _).1 (by rw [show e.φ u = _ from hu, show e.φ v = _ from hv]; exact node_mem p')
      have hq : ∀ y ∈ s(u, v), y ∉ B.punct := fun y hy hp => by
        rcases Sym2.mem_iff.1 hy with rfl | rfl
        · exact nodeL_notMem p' (hu ▸ (hc.mem_punct _).1 hp)
        · exact nodeR_notMem p' (hv ▸ (hc.mem_punct _).1 hp)
      refine ⟨⟨s(u, v), hn, hq⟩, ?_⟩
      have h4 := congrArg (Sym2.map e.φ) (node_mk (B := B) ⟨s(u, v), hn, hq⟩)
      rw [Sym2.map_mk, Sym2.map_mk] at h4
      refine Eq.trans ?_ h4.symm
      rw [show e.φ u = _ from hu, show e.φ v = _ from hv, node_mk]
    rw [h.a p p' _ _ (node_mk p).symm hp, norm_mul]
    refine lt_of_le_of_lt (le_of_eq ?_) (h1 p)
    rw [Complex.norm_exp]
    simp
  · obtain ⟨u, hu⟩ := e.φ.surjective z'.1.1
    obtain ⟨v, hv⟩ := e.φ.surjective z'.1.2
    have hz : B.IsIface u v := (hc.isIface u v).2 (by rw [show e.φ u = _ from hu, show e.φ v = _ from hv]; exact z'.2)
    obtain rfl : z' = hc.iface ⟨(u, v), hz⟩ := Subtype.ext (Prod.ext hu.symm hv.symm)
    obtain ⟨h4, h5⟩ := h.ifPar hc hθ hγ ⟨(u, v), hz⟩
    have hT : perOf B (hc.iface ⟨(u, v), hz⟩).1.1 = perOf B u := (perOf_congr (hc.orbit u)).1.symm
    have er : x.1 (ifaceIdx hB (hc.iface ⟨(u, v), hz⟩)) = x'.1 (ifaceIdx hB ⟨(u, v), hz⟩) := by rw [h.r]; exact congrArg x.1 (Fin.ext (hc.floor _).symm)
    rw [er, hT]
    have h6 := h3 ⟨(u, v), hz⟩
    change _ ∨ _ < _ + ((SFT.ifPar hB _ x.2.2).2.1 - (SFT.ifPar hB _ x.2.2).1)
    rw [h4, h5]
    exact h6

end Par

/-! ## 3. The action on the parameters of the surfaces -/

section Rot

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {𝔅 : BuildingDisks B} {e : (NodedSurface.sigma Y).Iso (NodedSurface.sigma Y)}

/-- The rotations are determined by `e`. -/
theorem IsRot.exp_eq {θ θ' : (NodedSurface.sigma Y).S → ℝ} (h : IsRot 𝔅 e θ) (h' : IsRot 𝔅 e θ') {z : (NodedSurface.sigma Y).S} (hz : z ∈ (NodedSurface.sigma Y).nodalPts) :
    Complex.exp (-2 * Real.pi * θ z * Complex.I) = Complex.exp (-2 * Real.pi * θ' z * Complex.I) := by
  obtain ⟨w, hw⟩ := (chart_hol (𝔅 := 𝔅) z).dφ_surjective 1
  have h1 := (h.dφ z hz w).symm.trans (h'.dφ z hz w)
  rwa [hw, mul_one, mul_one] at h1

end Rot

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S}

namespace BuildingFamily

variable [T2Space Q] {𝓕 : BuildingFamily B P F₀} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) (hP : ∀ f : Building.Iso (bld hB) (bld hB), f.φ.φ '' P = P)
  (hL : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z')

/-- `f⁻¹ ∗ (f ∗ p) = p`. -/
theorem smulP_symm (f : Building.Iso (bld hB) (bld hB)) (p : (𝓕.PSp N hB) 0) : 𝓕.smulP h₀ f.symm (hP _) (𝓕.smulP h₀ f (hP f) p) = p := by
  rw [← 𝓕.smulP_trans h₀ f f.symm (hP f) (hP f.symm) (hP _)]
  have h4 : f.trans f.symm = Building.Iso.refl (bld hB) := Building.Iso.ext (NodedSurface.Iso.ext fun x => f.φ.φ.symm_apply_apply x)
  simp only [h4]
  exact 𝓕.smulP_refl h₀ _ _

/-- `p` is obtained from `f ∗ p` by `f`. -/
theorem exists_pulled' (f : Building.Iso (bld hB) (bld hB)) : ∃ θ : (NodedSurface.sigma Y).S → ℝ, IsRot 𝓕.𝔅 f.φ θ ∧
    ∀ p : (𝓕.PSp N hB) 0, Pulled 𝓕.𝔅 L hB f.φ θ p.1 (𝓕.smulP h₀ f (hP f) p).1 := by
  obtain ⟨θ, h1, h2⟩ := 𝓕.exists_pulled hP h₀ f.symm
  refine ⟨θ, h1, fun p => ?_⟩
  have h3 := h2 (𝓕.smulP h₀ f (hP f) p)
  rwa [smulP_symm h₀ hP f p] at h3

include hL in
theorem base_eq (f : Building.Iso (bld hB) (bld hB)) (z : IfacePair B) : L.γ (f.φ.φ z.1.1) = L.γ z.1.1 :=
  have hc : CombIso f.φ B B := f.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt
  (hL _ _ (hc.orbit z.1.1) (Option.isSome_iff_ne_none.2 fun h => (hB.orbit_none _).1 h (iface_punct z).1)).symm

include hL in
/-- **`(ã, v)(f ∗ p) = f ∗ (ã, v)(p)`**, on all pieces and at all nodal pairs. -/
theorem famPar_smulP (f : Building.Iso (bld hB) (bld hB)) (p : (𝓕.PSp N hB) 0) :
    𝓕.famPar (𝓕.smulP h₀ f (hP f) p) = 𝓕.S.smulAll (isoMulti f (hP f)) (𝓕.famPar p) := funext fun c' => by
  have hc : CombIso f.φ B B := f.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt
  set g := isoMulti f (hP f) with hg
  obtain ⟨c, h⟩ := g.perm.surjective c'
  obtain ⟨θ, h1, h2⟩ := exists_pulled' h₀ hP f
  obtain ⟨θ', h1', h2'⟩ := exists_isRot (𝓕 := 𝓕) f (hP f)
  rw [GluingSystem.smulAll_eq g _ h]
  set G := g.pieceTo h with hG
  have h5 : ∀ y : (Y c).S, f.φ.φ ⟨c, y⟩ = ⟨c', G.φ y⟩ := fun y => g.app_eq_pieceTo h y
  refine Prod.ext (funext fun e => ?_) ?_
  · obtain ⟨x', rfl⟩ := exists_nodeOf e
    obtain ⟨x, rfl⟩ := nodalMap_surjective G.1 x'
    have e1 : ∀ (d : I) (y : nodalPts (Y d)), Sym2.map (Sigma.mk d) (nodeOf y).1 = s((⟨d, y.1⟩ : (NodedSurface.sigma Y).S), ⟨d, (partner y).1⟩) := fun d y => by rw [nodeOf_eq]; rfl
    have e4 : (partner (nodalMap G.1 x)).1 = G.φ (partner x).1 := congrArg Subtype.val (nodalMap_partner G.1 x).symm
    have e5 : (⟨c', (partner (nodalMap G.1 x)).1⟩ : (NodedSurface.sigma Y).S) = f.φ.φ ⟨c, (partner x).1⟩ :=
      (congrArg (fun y : (Y c').S => (⟨c', y⟩ : (NodedSurface.sigma Y).S)) e4).trans (h5 (partner x).1).symm
    have e3 : Sym2.map (Sigma.mk c') (nodeOf (nodalMap G.1 x)).1 = s(f.φ.φ ⟨c, x.1⟩, f.φ.φ ⟨c, (partner x).1⟩) :=
      (e1 c' (nodalMap G.1 x)).trans (congrArg₂ (fun a b => s(a, b)) (h5 x.1).symm e5)
    have n1 : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ (NodedSurface.sigma Y).nodalPts := mem_nodalPts_sigma.2 (show x.1 ∈ General.nodalPts (Y c) from x.2)
    have n2 : (⟨c, (partner x).1⟩ : (NodedSurface.sigma Y).S) ∈ (NodedSurface.sigma Y).nodalPts := mem_nodalPts_sigma.2 (show (partner x).1 ∈ General.nodalPts (Y c) from (partner x).2)
    refine ((congrArg (glPar _) e3).trans ((h2 p).glPar hc h1 (base_eq hL f) (mem_nodes_sigma.2 ⟨c, x, rfl, rfl⟩))).trans ?_
    refine Eq.trans ?_ (mapN_apply G.1 _ x).symm
    refine congrArg₂ (· * ·) ?_ (congrArg (glPar p.1) (e1 c x).symm)
    refine Eq.trans ?_ (congrArg₂ (· * ·) (h2' c _ h x) (h2' c _ h (partner x))).symm
    refine Eq.trans ?_ (congrArg₂ (· * ·) (h1.exp_eq h1' n1) (h1.exp_eq h1' n2))
    have e7 : ∀ a b : ℝ, Complex.exp (-2 * Real.pi * (a + b) * Complex.I) = Complex.exp (-2 * Real.pi * a * Complex.I) * Complex.exp (-2 * Real.pi * b * Complex.I) := fun a b => by
      rw [← Complex.exp_add]; congr 1; ring
    exact e7 _ _
  · have e6 := congrArg Prod.snd (GluingSystem.smulAll_eq g (𝓕.fullPar (p.1.2.1, p.2)) h)
    exact e6

include hL in
theorem famPar_smulP_mem (f : Building.Iso (bld hB) (bld hB)) {p : (𝓕.PSp N hB) 0} (hO : ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O) (c : I) :
    𝓕.famPar (𝓕.smulP h₀ f (hP f) p) c ∈ (𝓕.T.F c).O := by
  rw [famPar_smulP h₀ hP hL]
  exact (((isoMulti f (hP f)) • (fun c => (⟨_, hO c⟩ : (𝓕.T.F c).O)) : 𝓕.T.Par) c).2

include hL in
/-- The parameter of the member of the family: `o(f ∗ p) = f ∗ o(p)`. -/
theorem parO_smulP (f : Building.Iso (bld hB) (bld hB)) {p : (𝓕.PSp N hB) 0} (hO : ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O) :
    𝓕.parO (𝓕.smulP h₀ f (hP f) p) = isoMulti f (hP f) • 𝓕.parO p := funext fun c => by
  have h1 : (fun c => (𝓕.parO p c).1) = 𝓕.famPar p := funext fun c => optO_val _ (hO c)
  refine Subtype.ext ((optO_val _ (famPar_smulP_mem h₀ hP hL f hO c)).trans ?_)
  refine (congrFun (famPar_smulP h₀ hP hL f p) c).trans ?_
  rw [← h1]
  exact (congrFun (GluingSystem.smulAll_par (isoMulti f (hP f)) (𝓕.parO p)) c).symm

end BuildingFamily

/-! ## 4. Isomorphisms of glued buildings from isomorphisms of the unglued one -/

section Glued

variable [T2Space Q] {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {β : ℝ → ℝ}
  {k k' : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) (hk' : ∀ c, (𝔅.𝒟 c).AgreesOn (k' c))

/-- **An isomorphism of the glued surfaces over an automorphism `f` of the building is an isomorphism of the glued buildings**, if it preserves the values of the glued maps, and the
angles are transported by `f`. -/
theorem exists_iso_of_dom (f : Building.Iso (bld hB) (bld hB)) {x' x : (GSp δ hB N) 0} (hx' : x' ∈ glueDom hB) (hx : x ∈ glueDom hB) (hr : x'.1 = x.1)
    (hϑ : ∀ z z', angleOf δ 𝔅 hB x'.2.2 z z' = {w | (f.φ.D z w.1, f.φ.D z' w.2) ∈ angleOf δ 𝔅 hB x.2.2 (f.φ.φ z) (f.φ.φ z')})
    (φ : (MultiDisks.glued 𝔅.𝒟 (gluePar x') hk').Iso (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk))
    (hdom : ∀ y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x'), f.φ.φ y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x))
    (hφ : ∀ y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x'), φ.φ (MultiDisks.proj 𝔅.𝒟 (gluePar x') hk' y) = MultiDisks.proj 𝔅.𝒟 (gluePar x) hk (f.φ.φ y))
    (hval : ∀ y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x'), y ∉ B.punct →
      glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk (f.φ.φ y)) = glueMap β 𝔅 L hk' x' (MultiDisks.proj 𝔅.𝒟 (gluePar x') hk' y))
    (hv : ∀ ζ ∉ (glueBuilding β 𝔅 L hk' x').punct, (glueMap β 𝔅 L hk' x' ζ).2 ∈ range L.emb)
    (hb' : (glueBuilding β 𝔅 L hk' x').IsBuilding 3 (δ.δ 0).δ) (hb : (glueBuilding β 𝔅 L hk x).IsBuilding 3 (δ.δ 0).δ) :
    ∃ Ψ : Building.Iso (⟨_, _, hb'⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb⟩, Ψ.φ = φ := by
  have hc : CombIso f.φ B B := f.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have hfree : ∀ {y}, y ∈ B.neg ∪ B.mark ∪ B.pos → y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x') := fun h => MultiDisks.core_subset_dom (𝔅.free_subset_core _ h)
  have him : ∀ s : Set (NodedSurface.sigma Y).S, s ⊆ MultiDisks.dom 𝔅.𝒟 (gluePar x') → f.φ.φ '' s = s →
      φ.φ '' (MultiDisks.proj 𝔅.𝒟 (gluePar x') hk' '' s) = MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' s := fun s h1 h2 => by
    conv_rhs => rw [← h2]
    rw [image_image, image_image]
    exact image_congr fun y hy => hφ y (h1 hy)
  have hvals : ∀ ζ ∉ (glueBuilding β 𝔅 L hk' x').punct, glueMap β 𝔅 L hk x (φ.φ ζ) = glueMap β 𝔅 L hk' x' ζ := fun ζ hζ => by
    obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk' ζ
    rw [hφ y hy]
    refine hval y hy fun hp => hζ ?_
    rw [glueBuilding_punct hk' hx']
    exact ⟨y, ⟨hp, hy⟩, rfl⟩
  have hD : ∀ y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x'), ∀ v : E2, (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ.φ (MultiDisks.proj 𝔅.𝒟 (gluePar x') hk' y)) (MultiDisks.D 𝔅.𝒟 (gluePar x') hk' y v) =
      MultiDisks.D 𝔅.𝒟 (gluePar x) hk (f.φ.φ y) (f.φ.D y v) := fun y hy v => by
    have h1 := MultiDisks.mfderiv_comp_proj hk' (f := φ.φ) hy (φ.φ.contMDiff.mdifferentiableAt (by simp)) v
    refine h1.symm.trans ?_
    have h2 : (φ.φ ∘ MultiDisks.proj 𝔅.𝒟 (gluePar x') hk') =ᶠ[𝓝 y] MultiDisks.proj 𝔅.𝒟 (gluePar x) hk ∘ f.φ.φ :=
      Filter.mem_of_superset (MultiDisks.isOpen_dom.mem_nhds hy) fun q hq => hφ q hq
    refine (congrArg (fun T : E2 →L[ℝ] E2 => T v) h2.mfderiv_eq).trans ?_
    exact congrArg (fun T : E2 →L[ℝ] E2 => T v) (mfderiv_comp y (MultiDisks.mdifferentiableAt_proj hk (hdom y hy)) (f.φ.φ.contMDiff.mdifferentiableAt (by simp)))
  have h0 : ∀ {z z'}, B.IsIface z z' → ((gluePar x').at' z = 0 ↔ (gluePar x).at' (f.φ.φ z) = 0) := fun {z z'} h => by
    have h1 : B.floor z < B.top := by have := hB.floor_le z'; have := h.2; omega
    rw [(admissible_gluePar hx').iface z z' h ⟨_, h1⟩ rfl, (admissible_gluePar hx).iface _ _ ((hc.isIface z z').1 h) ⟨B.floor z, h1⟩ (hc.floor z), hr]
  refine ⟨⟨φ, him _ (fun y h => hfree (Or.inl (Or.inl h))) f.neg, him _ (fun y h => hfree (Or.inl (Or.inr h))) f.mark, him _ (fun y h => hfree (Or.inr h)) f.pos, fun ζ => ?_, fun ζ ζ' => ?_,
    fun ζ hζ => ?_, fun _ => 0, fun ζ hζ => (congrArg Prod.fst (hvals ζ hζ)).trans (add_zero _).symm⟩, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk' ζ
    change (glueBuilding β 𝔅 L hk x).floor (φ.φ _) = (glueBuilding β 𝔅 L hk' x').floor _
    rw [hφ y hy, glueBuilding_floor hk hx (hdom y hy), glueBuilding_floor hk' hx' hy, hr]
    exact congrArg _ (hc.floor y).symm
  · -- the angles
    ext w
    constructor
    · rintro ⟨z, z', h1, h2, h3, h4, ⟨w₀, h5, rfl⟩⟩
      obtain ⟨z, rfl⟩ := f.φ.φ.surjective z
      obtain ⟨z', rfl⟩ := f.φ.φ.surjective z'
      have h6 : B.IsIface z z' := (hc.isIface _ _).2 h1
      have h7 := (h0 h6).2 h2
      obtain ⟨m, m'⟩ := BuildingData.mem_core_of_nodes (𝒟 := 𝔅.𝒟) h6.1 h7
      have m := MultiDisks.core_subset_dom m
      have m' := MultiDisks.core_subset_dom m'
      have e1 : MultiDisks.proj 𝔅.𝒟 (gluePar x') hk' z = ζ := φ.φ.injective ((hφ z m).trans h3)
      have e2 : MultiDisks.proj 𝔅.𝒟 (gluePar x') hk' z' = ζ' := φ.φ.injective ((hφ z' m').trans h4)
      obtain ⟨u, hu⟩ : ∃ u, f.φ.D z u = w₀.1 := ⟨_, f.φ.D_apply_symm z w₀.1⟩
      obtain ⟨u', hu'⟩ : ∃ u, f.φ.D z' u = w₀.2 := ⟨_, f.φ.D_apply_symm z' w₀.2⟩
      have h8 : (u, u') ∈ angleOf δ 𝔅 hB x'.2.2 z z' := by
        rw [hϑ]
        change (f.φ.D z u, f.φ.D z' u') ∈ angleOf δ 𝔅 hB x.2.2 (f.φ.φ z) (f.φ.φ z')
        rw [hu, hu']; exact h5
      refine ⟨_, ⟨z, z', h6, h7, e1, e2, ⟨_, h8, rfl⟩⟩, ?_⟩
      subst e1 e2
      refine Prod.ext ((hD z m u).trans ?_) ((hD z' m' u').trans ?_)
      · exact congrArg _ hu
      · exact congrArg _ hu'
    · rintro ⟨_, ⟨z, z', h1, h2, rfl, rfl, ⟨w₀, h5, rfl⟩⟩, rfl⟩
      obtain ⟨m, m'⟩ := BuildingData.mem_core_of_nodes (𝒟 := 𝔅.𝒟) h1.1 h2
      have m := MultiDisks.core_subset_dom m
      have m' := MultiDisks.core_subset_dom m'
      refine ⟨f.φ.φ z, f.φ.φ z', (hc.isIface _ _).1 h1, (h0 h1).1 h2, (hφ z m).symm, (hφ z' m').symm, ⟨(f.φ.D z w₀.1, f.φ.D z' w₀.2), ?_, ?_⟩⟩
      · have h6 : w₀ ∈ angleOf δ 𝔅 hB x'.2.2 z z' := h5
        rw [hϑ] at h6; exact h6
      · exact Prod.ext (hD z m w₀.1).symm (hD z' m' w₀.2).symm
  · have h1 := congrArg Prod.snd (hvals ζ hζ)
    exact glueQ_eq hk (h1.trans (emb_glueQ hk' (hv ζ hζ)).symm)

end Glued

/-! ## 5. The canonical isomorphisms -/

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S}

namespace BuildingFamily

variable [T2Space Q] {𝓕 : BuildingFamily B P F₀} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) (hP : ∀ f : Building.Iso (bld hB) (bld hB), f.φ.φ '' P = P)
  (hL : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z') (f : Building.Iso (bld hB) (bld hB))
  {p : (𝓕.PSp N hB) 0} (hp : p.1 ∈ glueDom hB) (hO : ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O) {β : ℝ → ℝ}

include hL hp in
theorem smulP_mem_glueDom : (𝓕.smulP h₀ f (hP f) p).1 ∈ glueDom hB := by
  obtain ⟨θ, h1, h2⟩ := exists_pulled' h₀ hP f
  exact (h2 p).mem_glueDom (f.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt) h1 (base_eq hL f) hp

include hL hp hO in
/-- `f(y)` lies in the domain of the projection for `f ∗ p` if and only if `y` lies in the one for `p`. -/
theorem mem_dom_smulP (y : (NodedSurface.sigma Y).S) :
    f.φ.φ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (𝓕.smulP h₀ f (hP f) p).1) ↔ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1) := by
  obtain ⟨c, y⟩ := y
  set g := isoMulti f (hP f) with hg
  have h5 : f.φ.φ ⟨c, y⟩ = ⟨g.perm c, (g.pieceTo rfl).φ y⟩ := g.app_eq_pieceTo rfl y
  rw [h5]
  refine (mem_dom_iff_member (GlueReg.of_mem (smulP_mem_glueDom h₀ hP hL f hp)) (famPar_smulP_mem h₀ hP hL f hO)).trans (Iff.trans ?_ (mem_dom_iff_member (GlueReg.of_mem hp) hO).symm)
  rw [parO_smulP h₀ hP hL f hO]
  exact ParamSystem.mem_dom_iff (T := 𝓕.T.toParamSystem) (g.pieceTo rfl) (ParamSystem.smul_eq g (𝓕.parO p) rfl) y

omit hP hO hp [T2Space Q] in
/-- The formula for the glued map with the data of the family. -/
theorem repVal_mk [T2Space Q] {p : (𝓕.PSp N hB) 0} (h : GlueReg p.1) (hO : ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O) (c : I) (y : (Y c).S) :
    repVal 𝓕.𝔅 L β p.1 ⟨c, y⟩ = preVec (𝓕.S.G c).𝒟 (𝓕.T.plumb (𝓕.parO p) c) β (fun q => shiftedMap 𝓕.𝔅 L p.1 ⟨c, q⟩) y := by
  have h1 : repVal 𝓕.𝔅 L β p.1 ⟨c, y⟩ = preVec (𝓕.𝔅.𝒟 c) (gluePar p.1 c) β (fun q => shiftedMap 𝓕.𝔅 L p.1 ⟨c, q⟩) y := rfl
  rw [h1, gluePar_eq h hO, 𝓕.discs]
  rfl

include hL hp hO in
/-- **The values of the glued maps**: `w_{f ∗ p}(f(y)) = w_p(y)`. -/
theorem repVal_smulP {y : (NodedSurface.sigma Y).S} (hy : y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1)) (hy' : y ∉ B.punct) :
    repVal 𝓕.𝔅 L β (𝓕.smulP h₀ f (hP f) p).1 (f.φ.φ y) = repVal 𝓕.𝔅 L β p.1 y := by
  have hc : CombIso f.φ B B := f.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt
  obtain ⟨c, y⟩ := y
  set g := isoMulti f (hP f) with hg
  have h5 : ∀ y : (Y c).S, f.φ.φ ⟨c, y⟩ = ⟨g.perm c, (g.pieceTo rfl).φ y⟩ := fun y => g.app_eq_pieceTo rfl y
  obtain ⟨θ, h1, h2⟩ := exists_pulled' h₀ hP f
  have hU : ∀ q : (Y c).S, (⟨c, q⟩ : (NodedSurface.sigma Y).S) ∉ B.punct →
      shiftedMap 𝓕.𝔅 L (𝓕.smulP h₀ f (hP f) p).1 ⟨g.perm c, (g.pieceTo rfl).φ q⟩ = shiftedMap 𝓕.𝔅 L p.1 ⟨c, q⟩ := fun q hq => by
    rw [← h5 q, shiftedMap_apply _ _ _ hq, shiftedMap_apply _ _ _ fun h => hq ((hc.mem_punct _).2 h), ← (h2 p).r, (h2 p).pull.1 _ hq]
    rw [show flo hB (f.φ.φ ⟨c, q⟩) = flo hB ⟨c, q⟩ from Fin.ext (hc.floor _).symm]
  have hq : ∀ x q, (𝓕.S.G c).𝒟.RelAt (𝓕.T.plumb (𝓕.parO p) c) x y q → (⟨c, q⟩ : (NodedSurface.sigma Y).S) ∉ B.punct := fun x q h h' => by
    have h3 := h.symm.2.1
    have h4 := h.symm.chart_ne_zero
    rw [← 𝓕.discs c] at h3 h4
    exact disk_notMem_punct 𝓕.𝔅 h3 h4 (Or.inl h')
  rw [h5]
  have hy2 := (mem_dom_iff_member (GlueReg.of_mem hp) hO).1 hy
  refine (repVal_mk (GlueReg.of_mem (smulP_mem_glueDom h₀ hP hL f hp)) (famPar_smulP_mem h₀ hP hL f hO) _ _).trans (Eq.trans ?_ (repVal_mk (GlueReg.of_mem hp) hO c y).symm)
  have h6 : (𝓕.parO (𝓕.smulP h₀ f (hP f) p) (g.perm c)).1 = 𝓕.S.act (g.pieceTo rfl) (𝓕.parO p c).1 :=
    (congrArg Subtype.val (congrFun (parO_smulP h₀ hP hL f hO) (g.perm c))).trans (ParamSystem.smul_eq g (𝓕.parO p) rfl)
  exact preVec_transports (𝓕.S.mapsDisks (g.pieceTo rfl)) (ParamSystem.transports (T := 𝓕.T.toParamSystem) (g.pieceTo rfl) h6) hy2 (hU y hy') fun x q h => hU q (hq x q h)

variable (hβ : IsCutoff β) (hv : ∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 ζ).2 ∈ range L.emb)
  (hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ)
  (hb' : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO (𝓕.smulP h₀ f (hP f) p)) (𝓕.smulP h₀ f (hP f) p).1).IsBuilding 3 (δ.δ 0).δ)

include hL hp hO hβ in
/-- The same on the glued surfaces. -/
theorem glueMap_smulP {y : (NodedSurface.sigma Y).S} (hy : y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1)) (hy' : y ∉ B.punct) :
    glueMap β 𝓕.𝔅 L (𝓕.agrees_parO (𝓕.smulP h₀ f (hP f) p)) (𝓕.smulP h₀ f (hP f) p).1 (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar (𝓕.smulP h₀ f (hP f) p).1) (𝓕.agrees_parO _) (f.φ.φ y)) =
      glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) y) :=
  (glueMap_proj 𝓕.𝔅 L _ hβ _ ((mem_dom_smulP h₀ hP hL f hp hO y).2 hy)).trans ((repVal_smulP h₀ hP hL f hp hO hy hy').trans (glueMap_proj 𝓕.𝔅 L _ hβ _ hy).symm)

include hL hp hO hβ hv in
/-- **The canonical isomorphism** `Ψ(f, p) : Ψ(p) → Ψ(f ∗ p)`, `[y] ↦ [f(y)]`. -/
theorem exists_canonIso : ∃ Ψ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb'⟩,
    ∀ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1), Ψ.φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) y) =
      MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar (𝓕.smulP h₀ f (hP f) p).1) (𝓕.agrees_parO _) (f.φ.φ y) := by
  set g := isoMulti f (hP f) with hg
  have hp' := smulP_mem_glueDom h₀ hP hL f hp
  have hO' := famPar_smulP_mem h₀ hP hL f hO
  obtain ⟨θ, h1, h2⟩ := exists_pulled' h₀ hP f
  obtain ⟨e, he⟩ := exists_memberIso (GlueReg.of_mem hp) hO
  obtain ⟨e', he'⟩ := exists_memberIso (GlueReg.of_mem hp') hO'
  have key : ∀ o' : 𝓕.T.Par, o' = g • 𝓕.parO p → ∃ ψ : (multi (𝓕.T.member (𝓕.parO p))).Iso (multi (𝓕.T.member o')), ∀ c, ∀ y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p) c),
      ψ.φ (𝓕.T.pr (𝓕.parO p) c y) = 𝓕.T.pr o' (g.perm c) ((g.pieceTo rfl).φ y) := by
    rintro _ rfl
    exact ⟨(ParamSystem.canon (T := 𝓕.T.toParamSystem) g (𝓕.parO p)).1, fun c y hy => ParamSystem.canon_pr (T := 𝓕.T.toParamSystem) g (𝓕.parO p) hy (g.app_eq_pieceTo rfl y)⟩
  obtain ⟨ψ, hψ⟩ := key _ (parO_smulP h₀ hP hL f hO)
  have hφ : ∀ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1), ((e.trans ψ).trans e'.symm).φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) y) =
      MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar (𝓕.smulP h₀ f (hP f) p).1) (𝓕.agrees_parO _) (f.φ.φ y) := by
    rintro ⟨c, y⟩ hy
    have h5 : f.φ.φ ⟨c, y⟩ = ⟨g.perm c, (g.pieceTo rfl).φ y⟩ := g.app_eq_pieceTo rfl y
    rw [h5]
    refine (congrArg e'.symm.φ ((congrArg ψ.φ (he c y)).trans (hψ c y ((mem_dom_iff_member (GlueReg.of_mem hp) hO).1 hy)))).trans ?_
    exact (congrArg e'.symm.φ (he' _ _).symm).trans (e'.φ.symm_apply_apply _)
  obtain ⟨Ψ, hΨ⟩ := exists_iso_of_dom (β := β) (L := L) (𝓕.agrees_parO (𝓕.smulP h₀ f (hP f) p)) (𝓕.agrees_parO p) f hp hp' (h2 p).r (h2 p).pull.2 ((e.trans ψ).trans e'.symm)
    (fun y hy => (mem_dom_smulP h₀ hP hL f hp hO y).2 hy) hφ (fun y hy hy' => glueMap_smulP h₀ hP hL f hp hO hβ hy hy') hv hb hb'
  exact ⟨Ψ, fun y hy => by rw [hΨ]; exact hφ y hy⟩

/-- An isomorphism of glued buildings is determined by its values on the domain of the projection. -/
theorem iso_ext_proj {k : ∀ c, AlmostComplexStructure E2 (Y c).S} {hk : ∀ c, (𝓕.𝔅.𝒟 c).AgreesOn (k c)} {x : (GSp δ hB N) 0} {hb : (glueBuilding β 𝓕.𝔅 L hk x).IsBuilding 3 (δ.δ 0).δ}
    {C : Building H 3 (δ.δ 0).δ} {Ψ Ψ' : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) C}
    (h : ∀ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar x), Ψ.φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar x) hk y) = Ψ'.φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar x) hk y)) : Ψ = Ψ' := by
  refine Building.Iso.ext (NodedSurface.Iso.ext fun ζ => ?_)
  obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk ζ
  exact h y hy

/-- **The canonical isomorphism**; it depends only on `f`, `p`. -/
def canonIso : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb'⟩ := (exists_canonIso h₀ hP hL f hp hO hβ hv hb hb').choose

theorem canonIso_proj {y : (NodedSurface.sigma Y).S} (hy : y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1)) :
    (canonIso h₀ hP hL f hp hO hβ hv hb hb').φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) y) =
      MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar (𝓕.smulP h₀ f (hP f) p).1) (𝓕.agrees_parO _) (f.φ.φ y) := (exists_canonIso h₀ hP hL f hp hO hβ hv hb hb').choose_spec y hy

include hL in
/-- **Composition**: isomorphisms over `f : p → p'` and `f' : p' → p''` compose to an isomorphism over `f' ∘ f : p → p''`. With `canonIso_proj` and `iso_ext_proj` this is
`Ψ(f', f ∗ p) ∘ Ψ(f, p) = Ψ(f' ∘ f, p)`. -/
theorem canon_trans {f f' : Building.Iso (bld hB) (bld hB)} {p p' p'' : (𝓕.PSp N hB) 0} (hp : p.1 ∈ glueDom hB) (hO : ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O) (h : p' = 𝓕.smulP h₀ f (hP f) p) (h' : p'' = 𝓕.smulP h₀ f' (hP f') p')
    {hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ} {hb' : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p') p'.1).IsBuilding 3 (δ.δ 0).δ}
    {hb'' : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p'') p''.1).IsBuilding 3 (δ.δ 0).δ}
    {Φ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb'⟩} {Φ' : Building.Iso (⟨_, _, hb'⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb''⟩}
    (hΦ : ∀ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1), Φ.φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) y) = MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p'.1) (𝓕.agrees_parO p') (f.φ.φ y))
    (hΦ' : ∀ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p'.1), Φ'.φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p'.1) (𝓕.agrees_parO p') y) = MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p''.1) (𝓕.agrees_parO p'') (f'.φ.φ y)) :
    p'' = 𝓕.smulP h₀ (f.trans f') (hP _) p ∧ ∀ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1),
      (Φ.trans Φ').φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) y) = MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p''.1) (𝓕.agrees_parO p'') ((f.trans f').φ.φ y) := by
  subst h
  exact ⟨h'.trans (𝓕.smulP_trans h₀ f f' (hP f) (hP f') (hP _) p).symm, fun y hy =>
    (congrArg Φ'.φ.φ (hΦ y hy)).trans (hΦ' _ ((mem_dom_smulP h₀ hP hL f hp hO y).2 hy))⟩

include hP in
/-- **An automorphism is determined by the canonical isomorphism**, already on the images of the points off the discs; in particular `Ψ(f, p)` is the identity there only for `f = Id`. -/
theorem canon_faithful {f f' : Building.Iso (bld hB) (bld hB)} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝓕.𝔅.𝒟 c).AgreesOn (k c))
    (h : ∀ c, ∀ y ∉ (𝓕.S.G c).𝒟.union, MultiDisks.proj 𝓕.𝔅.𝒟 a hk (f.φ.φ ⟨c, y⟩) = MultiDisks.proj 𝓕.𝔅.𝒟 a hk (f'.φ.φ ⟨c, y⟩)) : f = f' := by
  have hcore : ∀ (g : Building.Iso (bld hB) (bld hB)) c, ∀ y ∉ (𝓕.S.G c).𝒟.union, g.φ.φ ⟨c, y⟩ ∈ MultiDisks.core 𝓕.𝔅.𝒟 a := fun g c y hy => by
    set G := isoMulti g (hP g) with hG
    have h5 : g.φ.φ ⟨c, y⟩ = ⟨G.perm c, (G.pieceTo rfl).φ y⟩ := G.app_eq_pieceTo rfl y
    rw [h5]
    intro x _ hx
    rw [𝓕.discs] at hx
    have h6 : (G.pieceTo rfl).φ y ∈ (𝓕.S.G (G.perm c)).𝒟.union := mem_union.2 ⟨x, hx⟩
    rw [← 𝓕.S.mapsDisks (G.pieceTo rfl)] at h6
    obtain ⟨y', hy', h7⟩ := h6
    exact hy ((G.pieceTo rfl).φ.injective h7 ▸ hy')
  exact isoMulti_injective (hf := hP f) (hg := hP f') (ParamSystem.eq_of_eqOn_core (S := 𝓕.S) (g := isoMulti f (hP f)) (h := isoMulti f' (hP f')) fun c y hy =>
    MultiDisks.injOn_core hk (hcore f c y hy) (hcore f' c y hy) (h c y hy))

end BuildingFamily

end SFT
