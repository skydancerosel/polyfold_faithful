import SFT.Building.MapPush

/-!
# Superposition for families of maps with asymptotic loops

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 8.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Proposition 3.9 and Section 3.8.

The elements of the space of maps are sums `q_n + h` of a standard map, which depends on the parameters `n`, and a map `h` in the weighted space. In the coordinates of the maps near a building by sections
along it several such families occur together: the building itself, the standard maps, and the loops at the punctures in coordinates of the target.

* `IsStdFam 𝔅 A r`: a family of maps `A_n : S → V`, smooth in `(n, y)` off the punctures, zero off the discs, and equal to `β(s) r_e(n, t)` in the disc at the puncture `e`, where `r_e(n, ·)` is a loop.
  `IsStdFam.clm`, `.add`, `.param`: linear maps, sums, change of the parameter. **`isStdFam_loop`**: the family `β(s) g_e(ε(k t) + m)` for smooth loops `g_e`, and
  **`isStdFam_stdMap`**: the component of `q_n` in `ℝᴺ`.
* **`exists_superStd`**: let `g : V → G` be smooth, and `g(r_e(n, t)) = r'_e(n, t)` for the loops of two families `A`, `A'` and `n` in an open set `O`. Then `(n, f) ↦ g(A_n + f) - A'_n` is an sc-smooth map on
  `O × H(V)` with values in `H(G)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

local notation "β₀" => Real.smoothTransition
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem
open SFT.Orbit (SobModel)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  {𝔅 : BuildingDisks B} (hB : B.IsBuilding 3 (δ.δ 0).δ)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [Fintype (FreePunct B)]

/-! ## 1. Families with asymptotic loops -/

/-- **A family of maps with asymptotic loops**, cut off by `β(s)` in the discs at the punctures. -/
structure IsStdFam (𝔅 : BuildingDisks B) (A : NPar B → (NodedSurface.sigma Y).S → V) (r : PEnd B → NPar B × ℝ → V) : Prop where
  smooth : ∀ q : NPar B × (NodedSurface.sigma Y).S, q.2 ∉ B.punct →
    ContMDiffAt (𝓘(ℝ, NPar B).prod 𝓘(ℝ, E2)) 𝓘(ℝ, V) ∞ (fun q : NPar B × (NodedSurface.sigma Y).S => A q.1 q.2) q
  loop : ∀ e, ContDiff ℝ ∞ (r e)
  per : ∀ e m t, r e (m, t + 1) = r e (m, t)
  polar : ∀ m e (p : ℝ × ℝ), 0 ≤ p.1 → A m ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) p) = β₀ p.1 • r e (m, p.2)
  off : ∀ m y, (∀ e : PEnd B, y ∉ (𝔅.chart e.pt).symm '' closedBall 0 1) → A m y = 0

namespace IsStdFam

variable {A A₁ : NPar B → (NodedSurface.sigma Y).S → V} {r r₁ : PEnd B → NPar B × ℝ → V}

theorem clm (h : IsStdFam 𝔅 A r) (l : V →L[ℝ] V') : IsStdFam 𝔅 (fun m y => l (A m y)) fun e q => l (r e q) where
  smooth q hq := l.contDiff.contMDiff.contMDiffAt.comp q (h.smooth q hq)
  loop e := l.contDiff.comp (h.loop e)
  per e m t := by rw [h.per]
  polar m e p hp := by rw [h.polar m e p hp, map_smul]
  off m y hy := by rw [h.off m y hy, map_zero]

theorem add (h : IsStdFam 𝔅 A r) (h₁ : IsStdFam 𝔅 A₁ r₁) : IsStdFam 𝔅 (fun m y => A m y + A₁ m y) fun e q => r e q + r₁ e q where
  smooth q hq := (h.smooth q hq).add (h₁.smooth q hq)
  loop e := (h.loop e).add (h₁.loop e)
  per e m t := by rw [h.per, h₁.per]
  polar m e p hp := by rw [h.polar m e p hp, h₁.polar m e p hp, smul_add]
  off m y hy := by rw [h.off m y hy, h₁.off m y hy, add_zero]

/-- A smooth change of the parameter, for example a constant one. -/
theorem param (h : IsStdFam 𝔅 A r) {c : NPar B → NPar B} (hc : ContDiff ℝ ∞ c) : IsStdFam 𝔅 (fun m y => A (c m) y) fun e q => r e (c q.1, q.2) where
  smooth q hq := by
    have h1 : ContMDiffAt (𝓘(ℝ, NPar B).prod 𝓘(ℝ, E2)) (𝓘(ℝ, NPar B).prod 𝓘(ℝ, E2)) ∞ (fun q : NPar B × (NodedSurface.sigma Y).S => (c q.1, q.2)) q :=
      (hc.contMDiff.contMDiffAt.comp q contMDiffAt_fst).prodMk contMDiffAt_snd
    exact ContMDiffAt.comp (g := fun q : NPar B × (NodedSurface.sigma Y).S => A q.1 q.2) q (h.smooth (c q.1, q.2) hq) h1
  loop e := (h.loop e).comp ((hc.comp contDiff_fst).prodMk contDiff_snd)
  per e m t := h.per e _ t
  polar m e p hp := h.polar _ e p hp
  off m y hy := h.off _ y hy

theorem sub (h : IsStdFam 𝔅 A r) (h₁ : IsStdFam 𝔅 A₁ r₁) : IsStdFam 𝔅 (fun m y => A m y - A₁ m y) fun e q => r e q - r₁ e q := by
  have h2 := h.add (h₁.clm (-ContinuousLinearMap.id ℝ V))
  refine ⟨fun q hq => ?_, fun e => (h.loop e).sub (h₁.loop e), fun e m t => by rw [h.per, h₁.per], fun m e p hp => ?_, fun m y hy => ?_⟩
  · exact (h.smooth q hq).sub (h₁.smooth q hq)
  · rw [h.polar m e p hp, h₁.polar m e p hp, smul_sub]
  · rw [h.off m y hy, h₁.off m y hy, sub_zero]

theorem prodMk {A' : NPar B → (NodedSurface.sigma Y).S → V'} {r' : PEnd B → NPar B × ℝ → V'} (h : IsStdFam 𝔅 A r) (h' : IsStdFam 𝔅 A' r') :
    IsStdFam 𝔅 (fun m y => (A m y, A' m y)) fun e q => (r e q, r' e q) where
  smooth q hq := (h.smooth q hq).prodMk_space (h'.smooth q hq)
  loop e := (h.loop e).prodMk (h'.loop e)
  per e m t := by rw [h.per, h'.per]
  polar m e p hp := by rw [h.polar m e p hp, h'.polar m e p hp]; rfl
  off m y hy := by rw [h.off m y hy, h'.off m y hy]; rfl

theorem pi {ι : Type} [Fintype ι] {A : ι → NPar B → (NodedSurface.sigma Y).S → V} {r : ι → PEnd B → NPar B × ℝ → V} (h : ∀ i, IsStdFam 𝔅 (A i) (r i)) :
    IsStdFam 𝔅 (fun m y i => A i m y) fun e q i => r i e q where
  smooth q hq := contMDiffAt_pi_space.2 fun i => (h i).smooth q hq
  loop e := contDiff_pi.2 fun i => (h i).loop e
  per e m t := funext fun i => (h i).per e m t
  polar m e p hp := funext fun i => (h i).polar m e p hp
  off m y hy := funext fun i => (h i).off m y hy

/-- The family vanishes near the nodes. -/
theorem node (h : IsStdFam 𝔅 A r) {x : (NodedSurface.sigma Y).S} (hx : x ∈ (NodedSurface.sigma Y).nodalPts) (hxp : x ∉ B.punct) (m : NPar B)
    {y : (NodedSurface.sigma Y).S} (hy : y ∈ (𝔅.chart x).symm '' closedBall 0 1) : A m y = 0 :=
  h.off m y fun e he => Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inr hx) (Or.inl e.pt_mem) fun h => hxp (h ▸ e.pt_mem)) hy he

end IsStdFam

/-! ## 2. The families given by loops -/

include hB in
/-- **The component of the standard map in `ℝᴺ`.** -/
theorem isStdFam_stdMap (L : BaseLoops B N) : IsStdFam 𝔅 (fun m y => (stdMap 𝔅 L m y).2) (punctLoop L) where
  smooth q hq := ContMDiffAt.comp (g := (ContinuousLinearMap.snd ℝ ℝ (RN N))) q (ContinuousLinearMap.snd ℝ ℝ (RN N)).contDiff.contMDiff.contMDiffAt (contMDiffAt_stdMap hB hq)
  loop e := contDiff_punctLoop L hB e
  per e m t := punctLoop_per L e m t
  polar m e p hp := by rw [stdMap_polar hB m e hp]; rfl
  off m y hy := by
    rw [stdMap_of_notMem m fun z hz => ?_]; rfl
    obtain ⟨e, rfl⟩ := PEnd.exists_pt hz
    exact hy e

/-- The family `β(s) g_e(ε k t + m)`. -/
def loopFam (𝔅 : BuildingDisks B) {M : ℕ} (g : PEnd B → S¹ → RN M) (m : NPar B) (y : (NodedSurface.sigma Y).S) : RN M :=
  haveI := Fintype.ofFinite (IfacePair B)
  ∑ e : PEnd B, (endTerm (𝔅.chart e.pt) e.sgn (perOf B e.pt) (covOf B e.pt) (g e) (e.cst m) (e.phase m) y).2

include hB in
/-- **The families given by smooth loops** at the punctures. -/
theorem isStdFam_loop {M : ℕ} {g : PEnd B → S¹ → RN M} (hg : ∀ e, ContDiff ℝ ∞ fun t : ℝ => g e (t : S¹)) :
    IsStdFam 𝔅 (loopFam 𝔅 g) fun e q => g e ((e.sgn * covOf B e.pt * q.2 + e.phase q.1 : ℝ) : S¹) := by
  have h1 : ∀ (m : NPar B) (e : PEnd B) y, y ∈ (𝔅.chart e.pt).symm '' closedBall 0 1 → loopFam 𝔅 g m y =
      (endTerm (𝔅.chart e.pt) e.sgn (perOf B e.pt) (covOf B e.pt) (g e) (e.cst m) (e.phase m) y).2 := fun m e y hy => by
    refine Finset.sum_eq_single e (fun e' _ he => ?_) fun h => absurd (Finset.mem_univ _) h
    rw [endTerm_eq_zero fun hy' => Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inl e'.pt_mem) (Or.inl e.pt_mem) fun h => he (PEnd.pt_injective hB h)) hy' hy]; rfl
  refine ⟨fun q hq => ?_, fun e => (hg e).comp ((contDiff_const.mul contDiff_snd).add (e.contDiff_phase.comp contDiff_fst)), fun e m t => ?_, fun m e p hp => ?_, fun m y hy => ?_⟩
  · refine ContMDiffAt.sum fun e _ => ?_
    have h2 := 𝔅.isHolChart (Or.inl e.pt_mem)
    exact ContMDiffAt.comp (g := (ContinuousLinearMap.snd ℝ ℝ (RN M))) q (ContinuousLinearMap.snd ℝ ℝ (RN M)).contDiff.contMDiff.contMDiffAt
      (contMDiffAt_endTerm e.isEndSign h2.1 h2.2 (hg e) e.contDiff_cst e.contDiff_phase fun h => hq (h ▸ e.pt_mem))
  · exact congrArg Prod.snd (stdVal_add_one (T := perOf B e.pt) (k := covOf B e.pt) (g := g e) e.isEndSign (e.cst m) (e.phase m) 0 t)
  · rw [h1 m e _ (polar_mem_disc' e hp), endTerm_polar e.isEndSign ((𝔅.isHolChart (Or.inl e.pt_mem)).2 (mem_closedBall_zero_iff.2 (by
      rw [GWMemoir.norm_expPolar, Real.exp_le_one_iff]; nlinarith [Real.pi_pos])))]; rfl
  · refine Finset.sum_eq_zero fun e _ => ?_
    rw [endTerm_eq_zero (hy e)]; rfl

/-! ## 3. Superposition -/

variable [FiniteDimensional ℝ V] {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {ℓ : ℕ}

section Cut

variable {A : NPar B → (NodedSurface.sigma Y).S → V} {r : PEnd B → NPar B × ℝ → V}

/-- **`(1 - Σ β(s - σ)) A_n` in the space of maps.** -/
theorem IsStdFam.exists_cut (h : IsStdFam 𝔅 A r) (hℓ : 2 ≤ ℓ) {σ : ℝ} (hσ : 0 ≤ σ) : ∃ T : NPar B → ((endSystem δ hB).sp V ℓ hℓ) 0,
    IsScSmooth (E := ScBanach.const (NPar B)) (F := (endSystem δ hB).sp V ℓ hℓ) univ T ∧ ∀ m y, (endSystem δ hB).ev V hℓ 0 y (T m) = oCut 𝔅 σ y • A m y := by
  have h0 : ∀ e : PEnd B, oCut 𝔅 σ e.pt = 0 := fun e => by
    rw [oCut_of_mem hB hσ (𝔅.mem_disc (Or.inl e.pt_mem)), pCut_pt hB σ, sub_self]
  have hsn : ∀ x ∈ (endSystem δ hB).pts, x ∉ B.punct → ∀ m : NPar B, ∀ y ∈ (𝔅.chart x).symm '' closedBall 0 1, A m y = 0 := fun x hx hxp m y hy =>
    h.node (((mem_pts_iff hB).1 hx).resolve_left hxp) hxp m hy
  obtain ⟨T, hT, hv⟩ := (endSystem δ hB).exists_family_decay V hℓ isOpen_univ (f := fun m y => oCut 𝔅 σ y • A m y)
    (fun m _ y hy => (((contMDiff_oCut hB hσ).comp contMDiff_snd).contMDiffAt).smul (h.smooth (m, y) fun h => hy ((mem_pts_iff hB).2 (Or.inl h))))
    (fun m _ y hy => by
      by_cases hyp : y ∈ B.punct
      · obtain ⟨e, rfl⟩ := PEnd.exists_pt hyp
        rw [h0, zero_smul]
      · rw [hsn y hy hyp m y (𝔅.mem_disc ((mem_pts_iff hB).1 hy)), smul_zero])
    fun x hx => ⟨𝔅.chart x, 𝔅.isDisk hB hx, 0, contDiffOn_const, fun _ _ _ _ => rfl, fun _ _ _ => rfl, max 0 (σ + 1), fun m _ q hq => by
      have hq0 : 0 ≤ q.1 := (le_max_left _ _).trans hq
      by_cases hyp : x ∈ B.punct
      · obtain ⟨e, rfl⟩ := PEnd.exists_pt hyp
        rw [oCut_of_mem hB hσ (polar_mem_disc' e hq0), pCut_polar hB σ e hq0,
          Real.smoothTransition.one_of_one_le (by linarith [(le_max_right 0 (σ + 1)).trans hq]), sub_self, zero_smul]; rfl
      · have h1 : (NodedSurface.sigma Y).polar (𝔅.chart x) q ∈ (𝔅.chart x).symm '' closedBall 0 1 := ⟨_, mem_closedBall_zero_iff.2 (by
          rw [GWMemoir.norm_expPolar, Real.exp_le_one_iff]; nlinarith [Real.pi_pos]), rfl⟩
        rw [hsn x hx hyp m _ h1, smul_zero]; rfl⟩
  exact ⟨T, hT, fun m y => hv m (mem_univ _) y⟩

end Cut

/-- The cut-off `1 - Σ β(s - σ)` as an operator. -/
theorem exists_oCutOp (hℓ : 2 ≤ ℓ) {σ : ℝ} (hσ : 0 ≤ σ) : ∃ K : ScOperator (ScBanach.const ℝ) ((endSystem δ hB).sp ℝ ℓ hℓ),
    ∀ m (v : ℝ) y, (endSystem δ hB).ev ℝ hℓ m y (K m v) = oCut 𝔅 σ y * v := by
  set W := endSystem δ hB
  obtain ⟨K, hK⟩ := W.exists_constOp (F := ℝ) hℓ (V := ℝ) (fun y => oCut 𝔅 σ y • ContinuousLinearMap.id ℝ ℝ)
    (fun v => ((contMDiff_oCut hB hσ).smul contMDiff_const))
    (fun x hx => by
      have h1 : ∀ᶠ y in 𝓝 x, ∀ e : PEnd B, pCut 𝔅 σ e y = pCut 𝔅 σ e x := Filter.eventually_all.2 fun e =>
        (isDisk_pt hB e).eventually_extFn_const (isCut_far hB hσ e) hx
      filter_upwards [h1] with y hy
      rw [oCut, oCut, Finset.sum_congr rfl fun e _ => hy e])
    (fun x hx => by
      obtain ⟨e, rfl⟩ := PEnd.exists_pt (B := B) hx
      rw [oCut_of_mem hB hσ (𝔅.mem_disc (Or.inl e.pt_mem)), pCut_pt hB, sub_self, zero_smul])
    fun x y hxy => by
      have key : ∀ z ∈ s(x, y), oCut 𝔅 σ z = 1 := fun z hz => oCut_of_notMem hB hσ fun e he => by
        have h3 : z ∈ (NodedSurface.sigma Y).nodalPts := ⟨_, W.sub hxy, hz⟩
        exact Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inr h3) (Or.inl e.pt_mem) fun h => W.disj _ hxy z hz (h ▸ e.pt_mem)) (𝔅.mem_disc (Or.inr h3)) he
      rw [key x (Sym2.mem_mk_left _ _), key y (Sym2.mem_mk_right _ _)]
  exact ⟨K, fun m v y => by rw [hK]; rfl⟩

/-- **Superposition for families with asymptotic loops**: if `g` maps the loops of `A` to the loops of `A'`, then `(m, f) ↦ g(A_m + f) - A'_m` is sc-smooth. -/
theorem exists_superStd (hℓ : 2 ≤ ℓ) {A : NPar B → (NodedSurface.sigma Y).S → V} {r : PEnd B → NPar B × ℝ → V} (hA : IsStdFam 𝔅 A r)
    {A' : NPar B → (NodedSurface.sigma Y).S → G} {r' : PEnd B → NPar B × ℝ → G} (hA' : IsStdFam 𝔅 A' r') {g : V → G} (hg : ContDiff ℝ ∞ g) {O : Set (NPar B)} (hO : IsOpen O)
    (h : ∀ e, ∀ m ∈ O, ∀ t, g (r e (m, t)) = r' e (m, t)) :
    ∃ T : NPar B × ((endSystem δ hB).sp V ℓ hℓ) 0 → ((endSystem δ hB).sp G ℓ hℓ) 0,
      IsScSmooth (E := (ScBanach.const (NPar B)).prod ((endSystem δ hB).sp V ℓ hℓ)) (F := (endSystem δ hB).sp G ℓ hℓ) (famDom ((endSystem δ hB).sp V ℓ hℓ) O) T ∧
      ∀ m ∈ O, ∀ f, ∀ y ∉ B.punct, (endSystem δ hB).ev G hℓ 0 y (T (m, f)) = g (A m y + (endSystem δ hB).ev V hℓ 0 y f) - A' m y := by
  classical
  set W := endSystem δ hB with hW
  set X := W.sp V ℓ hℓ with hX
  have hD : IsScDomain ((ScBanach.const (NPar B)).prod X) (famDom X O) := Neck.isScDomain_famDom hO
  have hpar : IsScSmooth (E := (ScBanach.const (NPar B)).prod X) (F := ScBanach.const (NPar B)) (famDom X O) fun v => v.1 := (ScBanach.prodFstOp (ScBanach.const (NPar B)) X).isScSmooth hD
  have hrest : IsScSmooth (E := (ScBanach.const (NPar B)).prod X) (F := X) (famDom X O) fun v => v.2 := (ScBanach.prodSndOp (ScBanach.const (NPar B)) X).isScSmooth hD
  -- the part off the ends `{s ≥ 2}`
  obtain ⟨S, hS, hSv⟩ := hA.exists_cut (δ := δ) hB hℓ (zero_le_two (α := ℝ))
  obtain ⟨S', hS', hSv'⟩ := hA'.exists_cut (δ := δ) hB hℓ (zero_le_one (α := ℝ))
  obtain ⟨K, hK⟩ := exists_oCutOp (𝔅 := 𝔅) hB (δ := δ) hℓ (zero_le_one (α := ℝ))
  obtain ⟨i₁, hi₁⟩ := W.exists_clmOp hℓ (ContinuousLinearMap.inl ℝ ℝ V)
  obtain ⟨i₂, hi₂⟩ := W.exists_clmOp hℓ (ContinuousLinearMap.inr ℝ ℝ V)
  obtain ⟨N₁, hN₁, hNv⟩ := W.exists_superpose hℓ (P := NPar B) (F := ℝ × V) (Φ := fun q : NPar B × ℝ × V => q.2.1 • g q.2.2)
    ((contDiff_fst.comp contDiff_snd).smul (hg.comp (contDiff_snd.comp contDiff_snd))) fun _ p => zero_smul _ _
  let c : NPar B × X 0 → X 0 := fun v => v.2 + S v.1
  have hc : IsScSmooth (E := (ScBanach.const (NPar B)).prod X) (F := X) (famDom X O) c := hrest.add hD (IsScSmooth.comp hD (isScDomain_univ _) hS hpar (mapsTo_univ _ _))
  let C : NPar B × X 0 → (W.sp G ℓ hℓ) 0 := fun v => N₁ (v.1, i₁ 0 (K 0 1) + i₂ 0 (c v))
  have hC : IsScSmooth (E := (ScBanach.const (NPar B)).prod X) (F := W.sp G ℓ hℓ) (famDom X O) C := by
    refine IsScSmooth.comp hD (isScDomain_univ _) hN₁ (hpar.scPair hD (IsScSmooth.add hD ?_
      (IsScSmooth.comp hD (isScDomain_univ _) (i₂.isScSmooth (isScDomain_univ _)) hc (mapsTo_univ _ _)))) (mapsTo_univ _ _)
    have h1 : IsScSmooth (E := (ScBanach.const (NPar B)).prod X) (F := ScBanach.const ℝ) (famDom X O) fun _ => (1 : ℝ) :=
      IsScSmooth.comp hD (isScDomain_univ (ScBanach.const (NPar B))) (IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) contDiffOn_const) hpar (mapsTo_univ _ _)
    exact IsScSmooth.comp hD (isScDomain_univ _) (i₁.isScSmooth (isScDomain_univ _)) (IsScSmooth.comp hD (isScDomain_univ _) (K.isScSmooth (isScDomain_univ _)) h1
      (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hCv : ∀ v y, W.ev G hℓ 0 y (C v) = oCut 𝔅 1 y • g (W.ev V hℓ 0 y v.2 + oCut 𝔅 2 y • A v.1 y) := fun v y => by
    rw [hNv, map_add, hi₁, hi₂, hK, map_add, hSv]
    simp
  -- the parts at the ends
  have key : ∀ e : PEnd B, ∃ T : NPar B × X 0 → (W.sp G ℓ hℓ) 0, IsScSmooth (E := (ScBanach.const (NPar B)).prod X) (F := W.sp G ℓ hℓ) (famDom X O) T ∧
      ∀ m ∈ O, ∀ f, ∀ y ∉ B.punct, W.ev G hℓ 0 y (T (m, f)) = pCut 𝔅 1 e y • (g (A m y + W.ev V hℓ 0 y f) - A' m y) := fun e => by
    have hx := (mem_pts_iff hB).2 (Or.inl e.pt_mem)
    set w : ℕ → ℝ := fun m => W.w m e.pt
    have hw0 : 0 ≤ w 0 := W.w_nonneg 0 _
    let ι := Fin (finrank ℝ V)
    let ι' := Fin (finrank ℝ G)
    let b : V ≃L[ℝ] (ι → ℝ) := (finBasis ℝ V).equivFun.toContinuousLinearEquiv
    let b' : G ≃L[ℝ] (ι' → ℝ) := (finBasis ℝ G).equivFun.toContinuousLinearEquiv
    have hk : ∀ m, 2 ≤ (SobModel.restr ℓ w hw0 (W.mono e.pt) (Ioi 0) measurableSet_Ioi).k m := fun m => show 2 ≤ ℓ + m by omega
    obtain ⟨R, hR⟩ := EndSystem.exists_resOp (isDisk_pt (𝔅 := 𝔅) hB e) isSide_pos (M := SobModel.restr ℓ w hw0 (W.mono e.pt) (Ioi 0) measurableSet_Ioi) hk b hℓ hx (fun m => le_rfl) fun m => le_rfl
    obtain ⟨η, hη, hη'⟩ := exists_extOp (isDisk_pt (𝔅 := 𝔅) hB e) isSide_pos hk b' hℓ (isCut_far hB (zero_le_one (α := ℝ)) e) (fun m => le_rfl) fun m _ => le_rfl
    let Ψ : NPar B × ℝ × (ι → ℝ) → G := fun q => g (r e (q.1, q.2.1) + b.symm q.2.2) - r' e (q.1, q.2.1)
    have hΨ : ContDiff ℝ ∞ Ψ := by
      have h1 : ContDiff ℝ ∞ fun q : NPar B × ℝ × (ι → ℝ) => ((q.1, q.2.1) : NPar B × ℝ) := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
      exact (hg.comp (((hA.loop e).comp h1).add (b.symm.contDiff.comp (contDiff_snd.comp contDiff_snd)))).sub ((hA'.loop e).comp h1)
    obtain ⟨M, hM, hMv⟩ := exists_comp_fnC (P := NPar B) (κ := ι') (ι := ι) halfPos measurableSet_Ioi hℓ (δ := w) (h0 := hw0) (hmono := W.mono e.pt) hO
      (Ψ := fun j q => b' (Ψ q) j) (fun j => ((contDiff_apply ℝ ℝ j).comp (b'.contDiff.comp hΨ)).contDiffOn)
      (fun j p _ t z => by simp only [Ψ, hA.per, hA'.per]) fun j p hp t => by simp only [Ψ, map_zero, add_zero, h e p hp t, sub_self, Pi.zero_apply]
    refine ⟨fun v => η 0 (M (v.1, R 0 v.2)), IsScSmooth.comp hD (isScDomain_univ _) (η.isScSmooth (isScDomain_univ _)) (IsScSmooth.comp hD
      (Neck.isScDomain_famDom hO) hM (hpar.scPair hD (IsScSmooth.comp hD (isScDomain_univ _) (R.isScSmooth (isScDomain_univ _)) hrest (mapsTo_univ _ _))) fun q hq => hq) (mapsTo_univ _ _),
      fun m hm f y hy => ?_⟩
    by_cases hyd : y ∈ (𝔅.chart e.pt).symm '' closedBall 0 1
    · obtain ⟨p, hp, rfl⟩ : ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ y = (NodedSurface.sigma Y).polar (𝔅.chart e.pt) p := by
        rcases pt_cases (𝔅 := 𝔅) y with h5 | ⟨e', h5 | ⟨p, hp, h5⟩⟩
        · exact absurd hyd (h5 e)
        · exact absurd (h5 ▸ e'.pt_mem) hy
        · obtain rfl : e' = e := by
            by_contra hne
            exact Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inl e'.pt_mem) (Or.inl e.pt_mem) fun h => hne (PEnd.pt_injective hB h)) (h5 ▸ polar_mem_disc' e' hp) hyd
          exact ⟨p, hp, h5⟩
      rw [pCut_polar hB 1 e hp]
      refine b'.injective (funext fun j => (hη 0 _ p hp j).trans ?_)
      rw [farCut_expPolar, map_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hp1 : p.1 ≤ 1
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
      refine congrArg _ ((hMv m hm (R 0 f) j ⟨1 * p.1, (isSide_pos.mem _).2 hp⟩ (1 * p.2)).trans ?_)
      have h3 : (fun i => fnC (Ici 0) (SobModel.restr ℓ w hw0 (W.mono e.pt) (Ioi 0) measurableSet_Ioi) (m := 0) hℓ (R 0 f i) (⟨1 * p.1, (isSide_pos.mem _).2 hp⟩, ((1 * p.2 : ℝ) : S1))) =
          b (W.ev V hℓ 0 ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) p) f) := funext fun i => by
        refine (hR 0 f i ⟨1 * p.1, (isSide_pos.mem _).2 hp⟩ (1 * p.2)).trans ?_
        have h4 : W.ev V hℓ 0 e.pt f = 0 := (EndSystem.ev_mem f).2.1 _ e.pt_mem
        rw [h4, sub_zero]
        simp only [one_mul]
        rfl
      rw [h3, hA.polar m e p hp, hA'.polar m e p hp, Real.smoothTransition.one_of_one_le (not_le.1 hp1).le, one_smul, one_smul]
      simp only [Ψ, one_mul, b.symm_apply_apply]
    · rw [pCut_eq_zero hB zero_le_one hyd, zero_smul]
      refine hη' 0 _ y fun hys => ?_
      by_contra h5
      push Not at h5
      exact hyd ⟨_, mem_closedBall_zero_iff.2 h5.1.le, (𝔅.chart e.pt).left_inv hys⟩
  choose T hT hTv using key
  refine ⟨fun v => (C v - S' v.1) + ∑ e : PEnd B, T e v, ((hC.sub hD (IsScSmooth.comp hD (isScDomain_univ _) hS' hpar (mapsTo_univ _ _))).add hD
    (IsScSmooth.finsetSum hD Finset.univ fun e _ => hT e)), fun m hm f y hy => ?_⟩
  have h3 : W.ev G hℓ 0 y (C (m, f)) = oCut 𝔅 1 y • g (A m y + W.ev V hℓ 0 y f) := by
    rw [hCv]
    by_cases h4 : oCut 𝔅 2 y = 1
    · rw [h4, one_smul, add_comm]
    · suffices h5 : oCut 𝔅 1 y = 0 by rw [h5, zero_smul, zero_smul]
      rcases pt_cases (𝔅 := 𝔅) y with h5 | ⟨e, rfl | ⟨p, hp, rfl⟩⟩
      · exact absurd (oCut_of_notMem hB zero_le_two h5) h4
      · exact absurd e.pt_mem hy
      · rw [oCut_of_mem hB zero_le_two (polar_mem_disc' e hp), pCut_polar hB 2 e hp] at h4
        rw [oCut_of_mem hB zero_le_one (polar_mem_disc' e hp), pCut_polar hB 1 e hp]
        have h6 : 2 < p.1 := by
          by_contra h6
          exact h4 (by rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero])
        rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  have h5 : ∑ e : PEnd B, pCut 𝔅 1 e y = 1 - oCut 𝔅 1 y := by rw [oCut, sub_sub_cancel]
  rw [map_add, map_sub, map_sum, h3, hSv', Finset.sum_congr rfl fun e _ => hTv e m hm f y hy, ← Finset.sum_smul, h5, ← smul_sub, ← add_smul, add_sub_cancel, one_smul]

end SFT.Filler
