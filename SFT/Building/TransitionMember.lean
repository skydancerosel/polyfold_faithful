import SFT.Building.TransitionPoint
import SFT.Building.TransitionAssembly

/-!
# The transition between two charts: `f(p) ∈ O'`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 10; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.19 and Theorem 3.13;
blueprint for the stable buildings, 12.1 (Steps 1, 5).

The right side is a chart `X'`, the left side is a uniformizing family with ambient loops, not necessarily a chart.

* `MovedPoints.punct_iff`: the isomorphisms `φ_p` preserve the punctures.
* `MovedPoints.anchorLevel_eq`, `MovedPoints.sat_of_mapOf`: a point `p'` whose map is `(Id × Θ)(newMap p)` outside the discs lies in the slice `ℓ' = λ'` and satisfies the constraints of `Ψ'`.
* **`ChartData.mem_O_of_transition`**: such a point lies in `O'`, if the values of `w_p` lie in `ℝ × Q`.
* **`ChartData.exists_transition`**: the transition map `f`, with `f(p₀) = p₀'`, sc-smooth on `{r ≥ 0}` near `p₀`, with its parameters and its glued map, and `f(p) ∈ O'`.
* **`ChartData.hasTransitionMap`, `ChartData.hasTransition`, `ChartData.hasFamilyTransition`**: the transitions for all charts, without further hypotheses.
* **`buildings_polyfoldData`**: the data of the polyfold of stable buildings over a closed manifold.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}

namespace BuildingFamily

variable {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F₀'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0}

namespace MovedPoints

variable [T2Space Q] {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} {D : MoveData S} {A' : Anchors B'} {ℛ' : RN N' → RN N'} {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} {hP : ↑K'.pts ⊆ P'}
  [∀ c, Fintype (markedPieces B' P' c).marks] {M : MovedPoints D K' hP} {lam' : Fin (B'.top + 1) → ℝ}

/-! ## 1. The parameters -/

/-- The parameters of `p'` are `(ã', v')(p)`. -/
theorem famPar_eq {p : (𝓕.PSp N hB) 0} {p' : (𝓕'.PSp N' hB') 0} (hv : ∀ c', p'.2 c' = (M.par p c').1.2)
    (hg : ∀ c (y : nodalPts (Y' (D.e c))), glPar p'.1 s((⟨D.e c, y.1⟩ : (NodedSurface.sigma Y').S), ⟨D.e c, (partner y).1⟩) = M.nodePar p c y) (c' : I') : 𝓕'.famPar p' c' = (M.par p c').1 := by
  obtain ⟨c, rfl⟩ := D.e.surjective c'
  refine Prod.ext (funext fun e => ?_) (hv _)
  obtain ⟨y, rfl⟩ : ∃ y : nodalPts (Y' (D.e c)), nodeOf y = e := exists_nodeOf e
  refine Eq.trans ?_ (hg c y)
  change glPar p'.1 (Sym2.map (Sigma.mk (D.e c)) (nodeOf y).1) = _
  rw [nodeOf_eq]; rfl

theorem famPar_mem {p : (𝓕.PSp N hB) 0} {p' : (𝓕'.PSp N' hB') 0} (h : ∀ c', 𝓕'.famPar p' c' = (M.par p c').1) (c' : I') : 𝓕'.famPar p' c' ∈ (𝓕'.T.F c').O := by
  rw [h]; exact (M.par p c').2

theorem parO_eq {p : (𝓕.PSp N hB) 0} {p' : (𝓕'.PSp N' hB') 0} (h : ∀ c', 𝓕'.famPar p' c' = (M.par p c').1) : 𝓕'.parO p' = M.par p := funext fun c' =>
  Subtype.ext ((optO_val (𝓕'.T.F c') (famPar_mem h c')).trans (h c'))

/-! ## 2. The punctures -/

/-- **`φ_p` preserves the punctures**, if it preserves the floors of the glued buildings. -/
theorem punct_iff {p : (𝓕.PSp N hB) 0} (hpU : p ∈ M.U) (hp : p.1 ∈ glueDom hB) {p' : (𝓕'.PSp N' hB') 0} (hp' : p'.1 ∈ glueDom hB') (hO' : ∀ c, 𝓕'.famPar p' c ∈ (𝓕'.T.F c).O)
    (hr : p'.1.1 = M.newR lam' p) (hpar : 𝓕'.parO p' = M.par p)
    (hfl : ∀ c, ∀ y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p) c), ∀ q ∈ (𝓕'.S.G (D.e c)).𝒟.dom ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p, M.x p) c))),
      (D.g c).inv (D.tau K' (p, M.x p) c) (M.tgtPr p c q) = (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) y → floorIndex p.1.1 (B.floor ⟨c, y⟩) = floorIndex (M.newR lam' p) (B'.floor ⟨D.e c, q⟩))
    {c : I} {x : (Y c).S} {q : (Y' (D.e c)).S} (hx : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1))
    (hq : (⟨D.e c, q⟩ : (NodedSurface.sigma Y').S) ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar p'.1)) (h : (D.g c).inv (D.tau K' (p, M.x p) c) (M.tgtPr p c q) = (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) x) :
    (⟨D.e c, q⟩ : (NodedSurface.sigma Y').S) ∈ B'.punct ↔ (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.punct := by
  have hO := M.param p hpU
  obtain ⟨φ, h1, h2, h3⟩ := M.exists_surfIso hpU (.of_mem hp') hO' hpar
  have hd' : ∀ c q, (⟨D.e c, q⟩ : (NodedSurface.sigma Y').S) ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar p'.1) →
      q ∈ (𝓕'.S.G (D.e c)).𝒟.dom ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p, M.x p) c))) := fun c q hq => by
    have := (mem_dom_iff_member (GlueReg.of_mem hp') hO').1 hq
    rw [hpar] at this
    have e : 𝓕'.T.plumb (M.par p) (D.e c) = (𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p, M.x p) c)) := congrArg ((𝓕'.T.F (D.e c)).c .exponential) (M.par_apply p c)
    rwa [e] at this
  set b := glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1
  set b' := glueBuilding β' 𝓕'.𝔅 L' (𝓕'.agrees_parO p') p'.1
  have hf : ∀ ζ, b'.floor (φ.φ ζ) = b.floor ζ := fun ζ => by
    obtain ⟨⟨c, y⟩, hy, rfl⟩ := MultiDisks.exists_rep (𝓕.agrees_parO p) ζ
    obtain ⟨⟨c', y'⟩, hy', h⟩ := MultiDisks.exists_rep (𝓕'.agrees_parO p') (φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, y⟩))
    obtain rfl := h2 _ _ _ _ h.symm
    rw [← h]
    refine (glueBuilding_floor (𝓕'.agrees_parO p') hp' hy').trans (Eq.trans ?_ (glueBuilding_floor (𝓕.agrees_parO p) hp hy).symm)
    rw [hr]
    exact (hfl c y ((mem_dom_iff_member (GlueReg.of_mem hp) hO).1 hy) y' (hd' c y' hy') ((h1 c y y').1 h.symm)).symm
  have hif : ∀ ζ ζ', b'.IsIface (φ.φ ζ) (φ.φ ζ') ↔ b.IsIface ζ ζ' := fun ζ ζ' => by
    refine and_congr ⟨fun h => ?_, fun h => φ.nodes ▸ ⟨_, h, rfl⟩⟩ (by rw [hf, hf])
    rw [← φ.nodes] at h
    obtain ⟨e, he, h1⟩ := h
    rwa [← Sym2.map.injective φ.φ.injective (h1.trans (Sym2.map_mk _ _ _).symm)]
  have hset : ∀ A A' (_ : φ.φ '' A = A') ζ, φ.φ ζ ∈ A' ↔ ζ ∈ A := fun A A' h ζ => by rw [← h]; exact φ.φ.injective.mem_set_image
  have hex : ∀ R : (MultiDisks.glued 𝓕'.𝔅.𝒟 (gluePar p'.1) (𝓕'.agrees_parO p')).S → Prop, (∃ ζ', R ζ') ↔ ∃ ζ, R (φ.φ ζ) := fun R => φ.φ.surjective.exists
  have hpu : ∀ ζ, φ.φ ζ ∈ b'.punct ↔ ζ ∈ b.punct := fun ζ => by
    refine or_congr (or_congr (hset _ _ (h3 .pos (by simp)) ζ) ?_) (or_congr (hset _ _ (h3 .neg (by simp)) ζ) ?_)
    · exact (hex _).trans (exists_congr fun ζ' => hif _ _)
    · exact (hex _).trans (exists_congr fun ζ' => hif _ _)
  have h5 := (h1 c x q).2 h
  refine (glueBuilding_mem_punct (β := β') (L := L') (hk := 𝓕'.agrees_parO p') hp' hq).symm.trans (Iff.trans ?_ (glueBuilding_mem_punct (β := β) (L := L) (hk := 𝓕.agrees_parO p) hp hx))
  rw [← h5]; exact hpu _

/-! ## 3. The levels and the constraints -/

/-- The new map at a point of `Ψ'`. -/
theorem newMap_eq (p : (𝓕.PSp N hB) 0) (υ : (NodedSurface.sigma Y').S) : M.newMap lam' p υ = tShift (-M.lev lam' p (flo hB' υ)) (M.oldVal p (preC D.e υ) (preQ D.e υ)) := by
  have h := M.newMap_mk lam' p (preC D.e υ) (preQ D.e υ)
  rw [newVal, pre_eq] at h
  exact h

/-- **The levels**: if the map of `p'` is `(Id × Θ)(newMap p)` at the anchors, then `ℓ'(p') = λ'`. -/
theorem anchorLevel_eq {p : (𝓕.PSp N hB) 0} {v : (ZSp δ hB' N') 0} (h : ∀ i, ∀ υ ∈ A'.Υ i, (mapOf δ 𝓕'.𝔅 L' hB' v υ).1 = (M.newMap lam' p υ).1) : anchorLevel 𝓕'.𝔅 L' hB' A' v = lam' := funext fun j => by
  have hc : ((A'.Υ j).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (A'.nonempty _))
  have h1 : ∀ υ ∈ A'.Υ j, (mapOf δ 𝓕'.𝔅 L' hB' v υ).1 = (M.oldVal p (preC D.e υ) (preQ D.e υ)).1 + -M.lev lam' p j := fun υ hυ => by
    rw [h j υ hυ, newMap_eq, show flo hB' υ = j from Fin.ext (A'.floor j υ hυ)]; rfl
  rw [anchorLevel, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hc]
  have h2 : ((A'.Υ j).card : ℝ)⁻¹ * ∑ υ ∈ A'.Υ j, (M.oldVal p (preC D.e υ) (preQ D.e υ)).1 = D.mean A' (p, M.x p) j := rfl
  rw [h2, lev]; ring

/-- **The constraints**: if the map of `p'` is `(Id × Θ)(newMap p)` at the points of `Ξ'` and `ℓ'(p') = λ'`, then it satisfies the constraints of `Ψ'`. -/
theorem sat_of_mapOf {p : (𝓕.PSp N hB) 0} (hp : p ∈ M.U) {v : (ZSp δ hB' N') 0} (hl : anchorLevel 𝓕'.𝔅 L' hB' A' v = lam')
    (h : ∀ z ∈ K'.pts, mapOf δ 𝓕'.𝔅 L' hB' v z = ((M.newMap lam' p z).1, Θ (M.newMap lam' p z).2)) : K'.Sat L' hB' v := fun z hz => by
  have hV := M.mem_V p hp
  set w := 𝓕.gval L β p (preC D.e z) ((𝓕.S.G _).𝒟.proj _ (D.pt K' hP (M.x p) ⟨z, hz⟩)) with hw
  have h1 : M.oldVal p (preC D.e z) (preQ D.e z) = w := by
    have a1 := M.apply p hp _ hV (preC D.e z) (D.idx K' hP ⟨z, hz⟩)
    rw [D.ptOf_idx K' hP (M.x p) ⟨z, hz⟩] at a1
    have a2 := (PtGerm.inv_apply (D.g _) (M.germ p hp _ hV (preC D.e z))).1 ((𝓕.S.G _).𝒟.proj _ (D.pt K' hP (M.x p) ⟨z, hz⟩))
    rw [a1] at a2
    exact congrArg (𝓕.gval L β p (preC D.e z)) a2
  have h2 : (K'.type z).eqn (w.1, Θ w.2) (D.mean A' (p, M.x p) (flo hB' z)) = 0 := ((K'.type z).sat_iff_eqn (M.src p hp _ hV ⟨z, hz⟩)).1 (M.sat hp ⟨z, hz⟩)
  rw [h z hz, newMap_eq, h1, hl]
  refine ((K'.type z).sat_iff_eqn (M.src p hp _ hV ⟨z, hz⟩)).2 ?_
  rw [← h2, ← (K'.type z).eqn_shift (w.1, Θ w.2) _ (-M.lev lam' p (flo hB' z))]
  congr 1
  rw [lev]; ring

end MovedPoints

end BuildingFamily

/-! ## 4. Charts -/

namespace ChartData

open BuildingFamily

variable [T2Space Q] {X' : ChartData δ} {𝓕 : BuildingFamily B P F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {Θ : RN N → RN X'.N} {p₀ : (𝓕.PSp N hB) 0} {p₀' : X'.Sp 0}
  {S : StartIso 𝓕 X'.𝓕 L X'.L β X'.β Θ p₀ p₀'} {D : MoveData S} [∀ c, Fintype (markedPieces X'.B X'.P c).marks] {M : MovedPoints D X'.K X'.pts_subset}

theorem offGlued (X' : ChartData δ) {x : (GSp δ X'.hB X'.N) 0} {q : (NodedSurface.sigma X'.Y).S} (h : q ∈ (⋃ i, (X'.A.Υ i : Set _)) ∪ X'.P) (hs : q ∉ X'.B.special) : OffGlued X'.𝓕.𝔅 x q :=
  fun _ _ _ => X'.𝓕.notMem_disc (pairPt_mem _) h hs

theorem notMem_punct (X' : ChartData δ) {q : (NodedSurface.sigma X'.Y).S} (h : q ∈ (⋃ i, (X'.A.Υ i : Set _)) ∪ X'.P) (hs : q ∉ X'.B.special) : q ∉ X'.B.punct := fun hq =>
  X'.𝓕.notMem_disc (Or.inl hq) h hs (X'.𝓕.𝔅.mem_disc (Or.inl hq))

/-- **The points with the parameters and the map of the transition lie in `O'`**, if they lie in the open domains of the retractions and the values of `w_p` lie in `ℝ × Q`. -/
theorem mem_O_of_transition (hβ : IsCutoff β) (hΘL : ∀ q, Θ (L.emb q) = X'.L.emb q) {p : (𝓕.PSp N hB) 0} (hpU : p ∈ M.U) (hp : p.1 ∈ glueDom hB)
    (hfl : ∀ c, ∀ y ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p) c), ∀ q ∈ (X'.𝓕.S.G (D.e c)).𝒟.dom ((X'.𝓕.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau X'.K (p, M.x p) c))),
      (D.g c).inv (D.tau X'.K (p, M.x p) c) (M.tgtPr p c q) = (𝓕.S.G c).𝒟.proj (𝓕.T.plumb (𝓕.parO p) c) y →
        floorIndex p.1.1 (B.floor ⟨c, y⟩) = floorIndex (M.newR X'.lam p) (X'.B.floor ⟨D.e c, q⟩))
    {p' : X'.Sp 0} (hU : p' ∈ X'.U) (htg : p'.1 ∈ tgtDom X'.hβ X'.𝓕.𝔅 X'.R X'.hB) (hK : p'.1.2.2 ∈ X'.K.dom X'.L X'.hB) (ht : tau X'.hβ X'.𝓕.𝔅 X'.L X'.hB p'.1 = p'.1)
    (hr : p'.1.1 = M.newR X'.lam p) (hfam : ∀ c', X'.𝓕.famPar p' c' = (M.par p c').1)
    (hval : ∀ q ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p'.1), q ∉ X'.B.punct → glueAt X'.β X'.𝓕.𝔅 X'.L (X'.𝓕.agrees_parO p') p'.1 q =
      ((M.newMap X'.lam p q).1 + gluedShift (M.newR X'.lam p) (flo X'.hB q), Θ (M.newMap X'.lam p q).2))
    (hv : ∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 ζ).2 ∈ range L.emb) : p' ∈ X'.O := by
  have hp' : p'.1 ∈ glueDom X'.hB := mem_glueDom_of_tauDom htg.1.1
  have hO' := MovedPoints.famPar_mem hfam
  have hmap : ∀ q, q ∈ (⋃ i, (X'.A.Υ i : Set _)) ∪ X'.P → q ∉ X'.B.special → mapOf δ X'.𝓕.𝔅 X'.L X'.hB p'.1.2.2 q = ((M.newMap X'.lam p q).1, Θ (M.newMap X'.lam p q).2) := fun q h1 h2 => by
    have a1 := X'.offGlued (x := p'.1) h1 h2
    have a2 := X'.notMem_punct h1 h2
    have a3 := (glueAt_off X'.hβ (X'.𝓕.agrees_parO p') hp' a1 a2).symm.trans (hval q (MultiDisks.core_subset_dom ((offGlued_iff hp').1 a1)) a2)
    rw [hr] at a3
    exact tShift_injective _ a3
  have hl : anchorLevel X'.𝓕.𝔅 X'.L X'.hB X'.A p'.1.2.2 = X'.lam := MovedPoints.anchorLevel_eq (M := M) (p := p) fun i υ hυ =>
    congrArg Prod.fst (hmap υ (Or.inl (mem_iUnion.2 ⟨i, hυ⟩)) (X'.anchor_spec i υ hυ).2)
  refine mem_O_iff.2 ⟨⟨hU, htg, hK, tgt_eq_self (X'.𝓕.agrees_parO p') htg.1 ht fun q hq hqp => ?_, Constraints.kap_eq_of_sat hK (MovedPoints.sat_of_mapOf hpU hl fun z hz =>
    hmap z (Or.inr (X'.pts_subset hz)) (X'.con z hz).1)⟩, hl⟩
  rw [hval q hq hqp]
  obtain ⟨c', y⟩ := q
  obtain ⟨c, rfl⟩ := D.e.surjective c'
  obtain ⟨x, hx, e⟩ := 𝓕.T.exists_rep (𝓕.parO p) c ((D.g c).inv (D.tau X'.K (p, M.x p) c) (M.tgtPr p c y))
  have hx' : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1) := (mem_dom_iff_member (GlueReg.of_mem hp) (M.param p hpU)).2 hx
  have h1 := fun h => hqp ((M.punct_iff hpU hp hp' hO' hr (MovedPoints.parO_eq hfam) hfl hx' hq e.symm).2 h)
  obtain ⟨u, hu⟩ := hv (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) ⟨c, x⟩) fun h => h1 ((glueBuilding_mem_punct hp hx').1 h)
  rw [glueMap_proj 𝓕.𝔅 L (𝓕.agrees_parO p) hβ p.1 hx'] at hu
  have h2 : (M.newMap X'.lam p ⟨D.e c, y⟩).2 = L.emb u := by
    rw [MovedPoints.newMap_mk]
    exact (congrArg Prod.snd (M.oldVal_eq hβ hpU hx e.symm)).trans hu.symm
  exact ⟨u, ((congrArg Θ h2).trans (hΘL u)).symm⟩

/-- **The transition map into a chart** (12.1). Let `p₀` be a parameter of the family `𝓕`, `p₀' ∈ O'`, and let `Φ₀ : Ψ(p₀) → Ψ'(p₀')` be an isomorphism, which corresponds to `S`. There is an open
neighbourhood `O` of `p₀` and a map `f`, sc-smooth on `O ∩ {r ≥ 0}`, with `f(p₀) = p₀'`. For `p ∈ O`, `r(p) ≥ 0`, the parameters of `f(p)` are `(r'(p), ã'(p), v'(p))`, its glued map is
`s'(p) ∗ (Id × Θ)(newMap p)`, at the interfaces with `r'_j(p₀') = 0` the angles correspond under `φ_p⁻¹`, and `f(p) ∈ O'` if the values of the glued map of `p` lie in `ℝ × Q`. -/
theorem exists_transition (T : M.Heights X'.lam) (hβ : IsCutoff β) (hΘ : ContDiff ℝ ∞ Θ) (hΘL : ∀ q, Θ (L.emb q) = X'.L.emb q) (hp : p₀.1 ∈ glueDom hB) (hp' : p₀' ∈ X'.O)
    {hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p₀) p₀.1).IsBuilding 3 (δ.δ 0).δ} (Φ₀ : Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (X'.glued p₀' hp'))
    (hS : ∀ c y c' y', Φ₀.φ.φ (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p₀.1) (𝓕.agrees_parO p₀) ⟨c, y⟩) = MultiDisks.proj X'.𝓕.𝔅.𝒟 (gluePar p₀'.1) (X'.𝓕.agrees_parO p₀') ⟨c', y'⟩ ↔
      S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c y) = X'.𝓕.T.pr (X'.𝓕.parO p₀') c' y') :
    ∃ O : Set ((𝓕.PSp N hB) 0), IsOpen O ∧ p₀ ∈ O ∧ O ⊆ T.W ∧ ∃ f : (𝓕.PSp N hB) 0 → X'.Sp 0, f p₀ = p₀' ∧
      IsScSmooth (E := 𝓕.PSp N hB) (F := X'.Sp) (O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) f ∧
      (∀ (c : I) (y : nodalPts (X'.Y (D.e c))) (hI : X'.B.IsIface ⟨D.e c, y.1⟩ ⟨D.e c, (partner y).1⟩), p₀'.1.1 (ifaceIdx X'.hB ⟨(_, _), hI⟩) = 0 →
        ∃ (x : nodalPts (Y c)) (hJ : B.IsIface ⟨c, x.1⟩ ⟨c, (partner x).1⟩), ifaceMatch p₀.1.1 p₀'.1.1 (ifaceIdx X'.hB ⟨(_, _), hI⟩) = some (ifaceIdx hB ⟨(_, _), hJ⟩) ∧
          ((𝓕.T.plumb (𝓕.parO p₀) c).at' x = 0 ∧ S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c x.1) = X'.𝓕.T.pr (X'.𝓕.parO p₀') (D.e c) y.1) ∧
          ∀ p ∈ O, IsNeckAngle (X'.𝓕.S.G (D.e c)).𝒟 (𝓕.S.G c).𝒟 (D.psi c (M.theta p c)) y x (ifPar X'.hB ⟨(_, _), hI⟩ (f p).1.2.2).2.2.2 (ifPar hB ⟨(_, _), hJ⟩ p.1.2.2).2.2.2) ∧
      ∀ p ∈ O, (∀ l, 0 ≤ p.1.1 l) → (f p).1 ∈ tauDom X'.hβ X'.𝓕.𝔅 X'.L X'.hB ∧ tau X'.hβ X'.𝓕.𝔅 X'.L X'.hB (f p).1 = (f p).1 ∧ (f p).1.1 = M.newR X'.lam p ∧
        (∀ c', X'.𝓕.famPar (f p) c' = (M.par p c').1) ∧ X'.𝓕.parO (f p) = M.par p ∧
        (∀ (k : ∀ c, AlmostComplexStructure E2 (X'.Y c).S) (hk : ∀ c, (X'.𝓕.𝔅.𝒟 c).AgreesOn (k c)), ∀ q ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (f p).1), q ∉ X'.B.punct →
          glueAt X'.β X'.𝓕.𝔅 X'.L hk (f p).1 q = ((M.newMap X'.lam p q).1 + gluedShift (M.newR X'.lam p) (flo X'.hB q), Θ (M.newMap X'.lam p q).2)) ∧
        ((∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 ζ).2 ∈ range L.emb) → f p ∈ X'.O) := by
  have hO := M.param p₀ M.mem_U
  have good := goodAt hp'
  have hpg' := mem_glueDom hp'
  have htg := tgtDom_of_mem hp'
  have htp := (tgt_eq_iff (X'.𝓕.agrees_parO p₀') htg.1).1 (mem_O_iff.1 hp').1.2.2.2.1
  obtain ⟨O₁, o1, o2, o3, f, f0, fs, fa, key⟩ := T.exists_transition hβ X'.hβ hΘ hΘL hp hO htg.1.1 htp.1 good X'.anchor_off (level_eq hp')
    (fun c x y hx hy h => by
      have h1 := (mem_dom_iff_member (.of_mem hp) hO).2 hx
      have h2 := (mem_dom_iff_member (.of_mem hpg') good.param).2 hy
      have h3 := Φ₀.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p₀.1) (𝓕.agrees_parO p₀) ⟨c, x⟩)
      rw [(hS _ _ _ _).2 h] at h3
      exact (glueBuilding_orbit (p := ⟨D.e c, y⟩) h2).symm.trans (h3.trans (glueBuilding_orbit (p := ⟨c, x⟩) h1)))
    (fun c y hI x hJ h0 _ _ ϑ' hN => by
      obtain ⟨j, hj⟩ := M.exists_int_of_iso hp hO hpg' good.param (M.par_start hO).symm Φ₀ (fun y q h => (hS _ _ _ _).2 (M.start_inv h.symm)) hI hJ h0 hN
      exact circle_eq_iff.2 ⟨-j, by rw [hj]; push_cast; ring⟩)
  -- the open conditions
  obtain ⟨V, hV, hV'⟩ := (isRelOpen_tgtDom X'.hβ X'.𝓕.𝔅 X'.R X'.hB).relOpen
  have hWo : IsOpen {p' : X'.Sp 0 | p' ∈ X'.U ∧ p'.1 ∈ V ∧ p'.1.2.2 ∈ X'.K.dom X'.L X'.hB} :=
    X'.isOpen_U.inter ((hV.preimage continuous_fst).inter ((X'.K.isOpen_dom X'.L X'.hB).preimage (continuous_snd.comp (continuous_snd.comp continuous_fst))))
  obtain ⟨V₁, hV₁, hVe⟩ := (_root_.continuousOn_iff'.1 fs.isSc1.isSc0.continuousOn_base) _ hWo
  obtain ⟨O₂, h2, o4, o5⟩ := _root_.mem_nhds_iff.1 T.eventually_floor
  have o4' : IsOpen (O₂ ∩ {p : (𝓕.PSp N hB) 0 | p.1 ∈ glueOpen hB}) := o4.inter ((isOpen_glueOpen hB).preimage continuous_fst)
  have hm0 := (mem_O_iff.1 hp').1
  have h00 : p₀ ∈ f ⁻¹' {p' : X'.Sp 0 | p' ∈ X'.U ∧ p'.1 ∈ V ∧ p'.1.2.2 ∈ X'.K.dom X'.L X'.hB} := by
    rw [mem_preimage, f0]; exact ⟨hm0.1, (hV'.subset htg).1, hm0.2.2.1⟩
  have hp₀V : p₀ ∈ V₁ := by
    have h01 : p₀ ∈ V₁ ∩ (O₁ ∩ {p | ∀ m, 0 ≤ p.1.1 m}) := by rw [← hVe]; exact ⟨h00, o2, hp.2⟩
    exact h01.1
  have hsub : ((O₁ ∩ V₁) ∩ (O₂ ∩ {p : (𝓕.PSp N hB) 0 | p.1 ∈ glueOpen hB})) ∩ {p | ∀ m, 0 ≤ p.1.1 m} ⊆ O₁ ∩ {p | ∀ m, 0 ≤ p.1.1 m} := fun p hp => ⟨hp.1.1.1, hp.2⟩
  refine ⟨(O₁ ∩ V₁) ∩ (O₂ ∩ {p | p.1 ∈ glueOpen hB}), (o1.inter hV₁).inter o4', ⟨⟨o2, hp₀V⟩, o5, hp.1⟩, fun p hp => o3 hp.1.1, f, f0,
    IsScSmooth.of_subset (𝓕.isScDomain_inter ((o1.inter hV₁).inter o4')) hsub fs, fun c y hI h0 => ?_, fun p hpO hr => ?_⟩
  · obtain ⟨x, hJ, h3, h4, h5⟩ := fa c y hI h0
    exact ⟨x, hJ, h3, h4, fun p hp => h5 p hp.1.1⟩
  · obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key p hpO.1.1 hr
    have hfam := MovedPoints.famPar_eq (M := M) k4 k5
    refine ⟨k1, k2, k3, hfam, MovedPoints.parO_eq hfam, k6, fun hv => ?_⟩
    have hpU := T.sub (o3 hpO.1.1)
    have hpg : p.1 ∈ glueDom hB := ⟨hpO.2.2, hr⟩
    have h02 : p ∈ V₁ ∩ (O₁ ∩ {p | ∀ m, 0 ≤ p.1.1 m}) := ⟨hpO.1.2, hpO.1.1, hr⟩
    rw [← hVe] at h02
    obtain ⟨hU, hVm, hK⟩ := h02.1
    exact mem_O_of_transition hβ hΘL hpU hpg (h2 hpO.2.1 hpg) hU (hV'.symm.subset ⟨hVm, k1.2⟩) hK k2 k3 hfam (k6 _ _) hv

/-- **The maps `f` of 12.1 exist** for every chart `X'` on the right side. -/
theorem hasTransitionMap (X' : ChartData δ) : X'.HasTransitionMap := by
  intro I _ Y B hB P F₀ 𝓕 N L β _ hβ p₀ hp _ hb _ p₀' hp' Φ₀ Θ hΘ hΘL S D hS M T
  obtain ⟨O, o1, o2, o3, f, f0, fs, fa, key⟩ := exists_transition T hβ hΘ hΘL hp hp' Φ₀ hS
  refine ⟨O, f, o1, o2, o3, f0, fs, fun c y hI h0 => ?_, fun p hp hr => (key p hp hr).2.2.1, fun p hp hr => (key p hp hr).2.2.2.2.1, fun p hp hr c q hq hqp => ?_, fun p hp hr => (key p hp hr).2.2.2.2.2.2⟩
  · obtain ⟨x, hJ, -, -, h⟩ := fa c y hI h0
    exact ⟨x, hJ, h⟩
  · refine ((key p hp hr).2.2.2.2.2.1 _ _ _ hq hqp).trans ?_
    rw [M.newMap_mk]

/-- **The germs of transitions between any two charts** (12.1): through every isomorphism `Φ₀ : Ψ(p₀) → Ψ'(p₀')`. -/
theorem hasTransition [CompactSpace Q] {X X' : ChartData δ} {p₀ : X.Sp 0} {p₀' : X'.Sp 0} (hp : p₀ ∈ X.O) (hp' : p₀' ∈ X'.O) (Φ₀ : Building.Iso (X.glued p₀ hp) (X'.glued p₀' hp')) :
    HasTransition hp hp' Φ₀ := HasTransitionMap.hasTransition X'.hasTransitionMap hp hp' Φ₀

/-- **The transitions with a uniformizing family on the left side** (12.1), for every chart. -/
theorem hasFamilyTransition [CompactSpace Q] (X' : ChartData δ) : X'.HasFamilyTransition := HasTransitionMap.hasFamilyTransition X'.hasTransitionMap

end ChartData

/-- **The data of the polyfold of stable buildings** over a closed manifold, for the full charts with a condition `𝒞` which holds for all small parameter sets. -/
theorem buildings_polyfoldData [T2Space Q] [CompactSpace Q] {𝒞 : ChartData δ → Prop} (h𝒞 : HoldsForSmall 𝒞) : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞) :=
  polyfoldData_of_maps h𝒞 fun X _ _ => X.hasTransitionMap

end SFT
