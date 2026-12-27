import SFT.Building.MapAssembly

/-!
# Assembly of a map over a building without interface pairs

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.1 and 13.

A building `C` which is a piece of one floor has free punctures and nodal pairs, but no interface pairs. Then a family of maps on its surface, given off the free punctures, with given coordinates at the nodal pairs, and with given values on the discs
of the free punctures which are orbit cylinders plus a remainder, is the family of the glued maps of sc-smooth parameters.

* `freeCorr`: the map which has the given values `U` on the discs of the free punctures for `s ≥ 1`, and is interpolated with the map `v` for `0 ≤ s ≤ 1`. If `U` and `v` agree there, it is `U` on the discs.
* **`exists_pieceAssembly`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

local notation "β₀" => Real.smoothTransition

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

open Classical in
/-- The map which is `β(s) U_y(ζ) + (1 - β(s)) v`, `ζ = e^{-2π(s + it)}` the coordinate, on the discs of the free punctures `y`, and is `v` elsewhere. -/
def freeCorr (𝔅 : BuildingDisks B) (v : (NodedSurface.sigma Y).S → Tgt N) (U : FreePunct B → ℂ → Tgt N) (q : (NodedSurface.sigma Y).S) : Tgt N :=
  if h : ∃ y : FreePunct B, q ∈ 𝔅.disc y.1 then β₀ (-Real.log ‖𝔅.chart h.choose.1 q‖ / (2 * Real.pi)) • U h.choose (𝔅.chart h.choose.1 q) + (1 - β₀ (-Real.log ‖𝔅.chart h.choose.1 q‖ / (2 * Real.pi))) • v q else v q

variable {𝔅 : BuildingDisks B} {v : (NodedSurface.sigma Y).S → Tgt N} {U : FreePunct B → ℂ → Tgt N}

theorem FreePunct.mem_punct (y : FreePunct B) : y.1 ∈ B.punct := PEnd.pt_mem (.inr (.inr y))

theorem freeCorr_of_notMem {q : (NodedSurface.sigma Y).S} (h : ∀ y : FreePunct B, q ∉ 𝔅.disc y.1) : freeCorr 𝔅 v U q = v q := dif_neg fun h1 => h _ h1.choose_spec

theorem freeCorr_polar (y : FreePunct B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    freeCorr 𝔅 v U ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p) = β₀ p.1 • U y (expPolar p) + (1 - β₀ p.1) • v ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p) := by
  have h : ∃ y' : FreePunct B, (NodedSurface.sigma Y).polar (𝔅.chart y.1) p ∈ 𝔅.disc y'.1 := ⟨y, polar_mem_disc _ hp⟩
  have h1 : h.choose = y := by
    by_contra h2
    exact Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inl h.choose.mem_punct) (Or.inl y.mem_punct) fun h3 => h2 (Subtype.ext h3)) h.choose_spec (polar_mem_disc _ hp)
  have h2 : 𝔅.chart y.1 ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p) = expPolar p := (𝔅.chart y.1).right_inv ((𝔅.isHolChart (Or.inl y.mem_punct)).2 (expPolar_mem_ball hp))
  have h3 : -Real.log ‖expPolar p‖ / (2 * Real.pi) = p.1 := by
    rw [General.norm_expPolar', Real.log_exp]; field_simp
  rw [freeCorr, dif_pos h, h1, h2, h3]

/-- If the values agree for `s ≤ 1`, the map is `U` on the discs. -/
theorem freeCorr_polar_eq (y : FreePunct B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (h : p.1 ≤ 1 → U y (expPolar p) = v ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p)) :
    freeCorr 𝔅 v U ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p) = U y (expPolar p) := by
  rw [freeCorr_polar y hp]
  rcases le_total p.1 1 with h1 | h1
  · rw [h h1, ← add_smul, add_sub_cancel, one_smul]
  · rw [Real.smoothTransition.one_of_one_le h1, one_smul, sub_self, zero_smul, add_zero]

/-- **The assembly over a building without interface pairs.** `v_z` is sc-smooth near all points which are neither punctures nor nodal points, has the coordinates `(a_e, hn_e)` on the discs of the nodal pairs, and the values `U_y(z)` are
orbit cylinders with the constants `(c_y, m_y)` plus `hf_y`. Then there are sc-smooth `V(z)` such that the glued map of `(0, a, V)` is `v`, joined with the values `U` on the discs of the free punctures. -/
theorem exists_pieceAssembly [IsEmpty (IfacePair B)] (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ) {β : ℝ → ℝ} (hβ : IsCutoff β) {Z : ScBanach} {x₀ : Z 0} {O : Set (Z 0)} (hO : IsOpen O) (hx₀ : x₀ ∈ O) {w : ℕ → ℝ} {w0 : 0 ≤ w 0} {wmono : StrictMono w}
    {v : Z 0 → (NodedSurface.sigma Y).S → Tgt N} (hv : ∀ y ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts, SurfScAt (A := E2) (E := Tgt N) w w0 wmono v x₀ y) {U : Z 0 → FreePunct B → ℂ → Tgt N}
    {a : Z 0 → FloorNode B → ℂ} (ha : ∀ x ∈ O, ∀ e, ‖a x e‖ < 1 / 2)
    {hn : FloorNode B → Z 0 → (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0} (hhn : ∀ e, IsScSmooth O (hn e))
    (hN : ∀ x ∈ O, ∀ e, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (a x e ≠ 0 → p.1 < glLength (a x e)) → v x ((NodedSurface.sigma Y).polar (𝔅.chart (nodeL e)) p) = nodeLow β (a x e) (hn e x).1 (hn e x).2 p ∧
      v x ((NodedSurface.sigma Y).polar (𝔅.chart (nodeR e)) p) = nodeUp β (a x e) (hn e x).1 (hn e x).2 p)
    (hN0 : ∀ x ∈ O, ∀ e, a x e = 0 → v x (nodeL e) = (hn e x).1 ∧ v x (nodeR e) = (hn e x).1)
    {c m : FreePunct B → Z 0 → ℝ} (hc : ∀ y, IsScSmooth (F := ScBanach.const ℝ) O (c y)) (hm : ∀ y, IsScSmooth (F := ScBanach.const ℝ) O (m y)) {hf : ∀ y : FreePunct B, Z 0 → (frSc N δ B y.1) 0} (hhf : ∀ y, IsScSmooth O (hf y))
    (hU : ∀ x ∈ O, ∀ y, ∀ p : ℝ × ℝ, 0 ≤ p.1 → U x y (expPolar p) = frStd L y.1 (c y x, m y x) p + halfP (hf y x) (upP p)) :
    ∃ O₁ : Set (Z 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧ ∃ V : Z 0 → (ZSp δ hB N) 0, IsScSmooth O₁ V ∧ ∀ x ∈ O₁,
      (∃ (P : NPar B) (hi : ∀ z : IfacePair B, (WeightedOrbit.sc (ifaceOrb δ L hB z)) 0), P.2 = (fun y => (c y x, m y x)) ∧ IsAssembled 𝔅 L hB (V x) (freeCorr 𝔅 (v x) (U x)) P hi (fun e => hn e x) fun y => freeH 𝔅 L hB y (V x)) ∧
      (∀ y : FreePunct B, ∀ p : ℝ × ℝ, 0 ≤ p.1 → mapOf δ 𝔅 L hB (V x) ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p) = freeCorr 𝔅 (v x) (U x) ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p)) ∧
      ((((0 : Fin B.top → ℝ), a x, V x) : (GSp δ hB N) 0) ∈ glueDom hB) ∧
      ∀ (k : ∀ c, AlmostComplexStructure E2 (Y c).S) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)), ∀ q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar (((0 : Fin B.top → ℝ), a x, V x) : (GSp δ hB N) 0)), q ∉ B.punct →
        glueAt β 𝔅 L hk (((0 : Fin B.top → ℝ), a x, V x) : (GSp δ hB N) 0) q = freeCorr 𝔅 (v x) (U x) q := by
  classical
  let _ := hB.fintypeFree
  have hd := isScDomain_open (X := Z) hO
  let P : Z 0 → NPar B := fun x => (fun i => isEmptyElim i, fun y => (c y x, m y x))
  have hP : IsScSmooth (E := Z) (F := ScBanach.const (NPar B)) O P := isScSmooth_pairConst hd (isScSmooth_pi_const hd fun z => isEmptyElim z) (isScSmooth_pi_const hd fun y => isScSmooth_pairConst hd (hc y) (hm y))
  obtain ⟨O₁, hO₁, hx₁, hs, V, hV, key⟩ := exists_assembled 𝔅 L hB hO hx₀ (v := v) (fun y h _ => hv y fun h1 => h ((mem_pts_iff hB).2 h1)) hP (hi := fun z => isEmptyElim z) (fun z => isEmptyElim z) hhn hhf
  have hm : ∀ z ∈ B.punct, ∃ y : FreePunct B, y.1 = z := fun z hz => by
    obtain ⟨z | z | z, rfl⟩ := PEnd.exists_pt hz
    exacts [isEmptyElim z, isEmptyElim z, ⟨z, rfl⟩]
  refine ⟨O₁, hO₁, hx₁, hs, V, hV, fun x hx => ?_⟩
  have h0 := hs hx
  have node : ∀ z ∈ (NodedSurface.sigma Y).nodalPts, z ∉ B.punct → ∀ q ∈ 𝔅.disc z, freeCorr 𝔅 (v x) (U x) q = v x q := fun z hz hz' q hq =>
    freeCorr_of_notMem fun y hy => Set.disjoint_left.1 (𝔅.disjoint_disc (Or.inl y.mem_punct) (Or.inr hz) fun h => hz' (h ▸ y.mem_punct)) hy hq
  have nL : ∀ e : FloorNode B, nodeL e ∈ (NodedSurface.sigma Y).nodalPts := fun e => ⟨_, node_mem e, Sym2.mem_mk_left _ _⟩
  have nR : ∀ e : FloorNode B, nodeR e ∈ (NodedSurface.sigma Y).nodalPts := fun e => ⟨_, node_mem e, Sym2.mem_mk_right _ _⟩
  have hfr : ∀ y : FreePunct B, ∀ p : ℝ × ℝ, 0 ≤ p.1 → mapOf δ 𝔅 L hB (V x) ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p) = freeCorr 𝔅 (v x) (U x) ((NodedSurface.sigma Y).polar (𝔅.chart y.1) p) := fun y p hp => by
    rw [(key x hx).free y p hp, freeCorr_polar y hp, hU x h0 y p hp]
  have hA : IsAssembled 𝔅 L hB (V x) (freeCorr 𝔅 (v x) (U x)) (P x) (fun z => isEmptyElim z) (fun e => hn e x) fun y => freeH 𝔅 L hB y (V x) := by
    have h := key x hx
    refine ⟨h.par, fun y hy => ?_, fun z => isEmptyElim z, fun z => isEmptyElim z, fun e p hp => ?_, fun e p hp => ?_, h.node, fun y p hp => ?_⟩
    · rw [h.off y hy, freeCorr_of_notMem]
      intro y' hy'
      refine hy (mem_iUnion₂.2 ⟨y'.1, (endSystem δ hB).finite_pts.mem_toFinset.2 ((mem_pts_iff hB).2 (Or.inl y'.mem_punct)), ?_⟩)
      rwa [mul_zero, Real.exp_zero]
    · rw [h.ndL e p hp, node _ (nL e) (nodeL_notMem e) _ (polar_mem_disc _ hp)]
    · rw [h.ndR e p hp, node _ (nR e) (nodeR_notMem e) _ (polar_mem_disc _ hp)]
    · have h1 := (hfr y p hp).symm.trans (mapOf_free 𝔅 L hB y (V x) hp)
      rw [h.par] at h1
      rw [← h1, ← add_smul, add_sub_cancel, one_smul]
      exact hfr y p hp
  have hD : (((0 : Fin B.top → ℝ), a x, V x) : (GSp δ hB N) 0) ∈ glueDom hB := mem_glueDom_zero (ha x h0) _
  refine ⟨⟨P x, _, rfl, hA⟩, hfr, hD, fun k hk q hq hqp => ?_⟩
  refine ((hA.glueAt_eq hβ (x := (((0 : Fin B.top → ℝ), a x, V x) : (GSp δ hB N) 0)) hD (fun z => isEmptyElim z) (fun e p hp hp' => ?_) (fun e he => ?_) fun y p hp => ?_).2.2 k hk q hq hqp).trans ?_
  · rw [node _ (nL e) (nodeL_notMem e) _ (polar_mem_disc _ hp), node _ (nR e) (nodeR_notMem e) _ (polar_mem_disc _ hp)]
    exact hN x h0 e p hp hp'
  · rw [node _ (nL e) (nodeL_notMem e) _ (𝔅.mem_disc (Or.inr (nL e))), node _ (nR e) (nodeR_notMem e) _ (𝔅.mem_disc (Or.inr (nR e)))]
    exact hN0 x h0 e he
  · rw [← hfr y p hp, mapOf_free 𝔅 L hB y (V x) hp, hA.par]
  · have h1 : ∀ i, gluedShift (0 : Fin B.top → ℝ) i = 0 := fun i => congrFun gluedShift_zero_fun i
    change tShift (gluedShift (0 : Fin B.top → ℝ) _) _ = _
    rw [h1, tShift_zero]

end SFT
