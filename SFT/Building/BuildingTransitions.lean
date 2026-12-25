import SFT.Building.TransitionInterface
import SFT.Building.MapAssembly
import SFT.Building.TransitionOrbits

/-!
# The transition between two charts: the new map

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 10; blueprint for the stable buildings, 12.1 (Steps 3, 4, 5).

Let `φ_p : S_{ã(p)} → S'_{ã'(p)}` be the isomorphisms of `MovedPoints`, `r'(p)` the new parameters, and `newVal` the map `(-d) ∗ w_p ∘ φ_p⁻¹` on every floor, with the shifts `s'_j(p)` removed. The
coordinates of `newVal` on the core, at the interfaces, the nodal pairs and the free punctures are known from `TransitionCore`, `TransitionInterface`, `TransitionNodes`, `TransitionPunctures`.

* `MovedPoints.newMap`: `newVal` as a function on the disjoint union of the pieces.
* **`Heights.exists_newPoint`**: there is an sc-smooth map `p ↦ x'(p) = (r'(p), a'(p), ṽ(p))` near `p₀`, with values in the space of the second building, for the ambient space of the first embedding, such
  that for `r(p) ≥ 0` the point `x'(p)` lies in the domain of the gluing, its gluing parameters are those of the new surface, and its glued map is `s'(p) ∗ newVal`.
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

/-! ## 0. Preparations -/

/-- Only the values at the points `expPolar p` are used in `IsIfaceVal`. -/
theorem IsIfaceVal.congr {N : ℕ} {β : ℝ → ℝ} {o : WOrbitRN N} {γ₀ : AddCircle (1 : ℝ) → RN N} {r : ℝ} {P : W4} {h : (WeightedOrbit.sc o) 0} {vx vy vx' vy' : ℂ → Tgt N} (H : IsIfaceVal β o γ₀ r P h vx vy)
    (h1 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → vx' (expPolar p) = vx (expPolar p)) (h2 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → vy' (expPolar p) = vy (expPolar p)) : IsIfaceVal β o γ₀ r P h vx' vy' where
  zero h0 p hp := by rw [h1 p hp, h2 p hp]; exact H.zero h0 p hp
  neck h0 p hp hp' := by rw [h1 p hp]; exact H.neck h0 p hp hp'
  rev h0 p hp hp' := by rw [h1 p hp.le, h2 _ (by simp only; linarith)]; exact H.rev h0 p hp hp'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- A family on a piece, as a family on the disjoint union. -/
lemma surfScAt_sigma {I : Type} [Finite I] {Y : I → NodalSurface 0} {N : ℕ} {w : ℕ → ℝ} {w0 : 0 ≤ w 0} {wmono : StrictMono w} {Z : ScBanach} {O : Set (Z 0)} {x₀ : Z 0} (hO : IsOpen O) (hx₀ : x₀ ∈ O)
    {F : Z 0 → (NodedSurface.sigma Y).S → Tgt N} {c : I} {q : (Y c).S}
    (hF : SurfScAt (A := E2) (E := Tgt N) w w0 wmono (fun x q => F x ⟨c, q⟩) x₀ q) : SurfScAt (A := E2) (E := Tgt N) w w0 wmono F x₀ ⟨c, q⟩ := by
  have h1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y : (Y c).S => (⟨c, y⟩ : (NodedSurface.sigma Y).S)) := contMDiff_sigmaMk (M := fun c => (Y c).S) (J₀ := 𝓘(ℝ, E2)) c
  have hop : ∀ᶠ y : (NodedSurface.sigma Y).S in 𝓝 ⟨c, q⟩, ∃ y', (⟨c, y'⟩ : (NodedSurface.sigma Y).S) = y := (isOpenMap_sigmaMk (σ := fun c => (Y c).S) (i := c)).range_mem_nhds q
  have h2 := hF.comp (A₁ := E2) hO hx₀ (θ := fun _ => (0 : ℝ)) (isScSmooth_const_val (isScDomain_open hO) (0 : ℝ)) (G := fun y : ℝ × (NodedSurface.sigma Y).S => pieceRetr Y c y.2) (y₁ := ⟨c, q⟩)
    (Φ := fun y => y.2) (Eventually.of_forall fun y => ContMDiffAt.comp y (contMDiff_pieceRetr c).contMDiffAt contMDiffAt_snd) (pieceRetr_mk c q)
    (injective_mfderiv_of_leftInverse (σ := fun y : (Y c).S => (⟨c, y⟩ : (NodedSurface.sigma Y).S)) ((contMDiff_pieceRetr c).contMDiffAt.mdifferentiableAt (by simp)) (h1.contMDiffAt.mdifferentiableAt (by simp))
      (by filter_upwards [hop] with y hy; obtain ⟨y', rfl⟩ := hy; rw [pieceRetr_mk])) (Eventually.of_forall fun _ => contMDiffAt_snd)
  refine h2.congr ?_
  filter_upwards [(continuous_snd.tendsto (x₀, (⟨c, q⟩ : (NodedSurface.sigma Y).S))).eventually hop] with y hy
  obtain ⟨y', hy'⟩ := hy
  simp only [← hy', pieceRetr_mk]

section Discs

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (𝔅 : BuildingDisks B) (hB : B.IsBuilding 3 (δ.δ 0).δ)

include hB in
/-- A disc lies in one piece. -/
theorem disc_piece {z : (NodedSurface.sigma Y).S} (hz : z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) {q : (NodedSurface.sigma Y).S} (hq : q ∈ 𝔅.disc z) :
    ∃ y' : (Y z.1).S, (⟨z.1, y'⟩ : (NodedSurface.sigma Y).S) = q := by
  have hd := 𝔅.isDisk hB ((mem_pts_iff hB).2 hz)
  have h1 : IsPreconnected (𝔅.disc z) := (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ ((𝔅.chart z).continuousOn_symm.mono hd.target)
  have h2 : IsClopen (range (fun y : (Y z.1).S => (⟨z.1, y⟩ : (NodedSurface.sigma Y).S))) := isClopen_range_sigmaMk (X := fun c => (Y c).S) (i := z.1)
  exact h1.subset_isClopen h2 ⟨z, 𝔅.mem_disc hz, z.2, rfl⟩ hq

include hB in
/-- The points which do not lie in the smaller discs belong to the domain. -/
theorem mem_dom_of_disc {a : MultiPar Y} {ρ : ℝ} (hρ : ρ ≤ 1) (h : ∀ c (x : nodalPts (Y c)), ‖(a c).at' x‖ ≤ ρ) {c : I} {y : (Y c).S}
    (hy : ∀ x : nodalPts (Y c), (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∉ (𝔅.chart ⟨c, x.1⟩).symm '' closedBall 0 ρ) : y ∈ (𝔅.𝒟 c).dom (a c) := fun x _ hyx => by
  have h1 := cdisk_mono (h c x) hyx
  rw [cdisk_eq_image hρ] at h1
  obtain ⟨z, hz, rfl⟩ := h1
  have hf : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∉ B.neg ∪ B.pos := fun h =>
    Set.disjoint_left.1 hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 x.2)
  exact hy x ⟨z, hz, by rw [chart_nodal' x hf, sigmaChart_symm]; rfl⟩

end Discs

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}

namespace BuildingFamily

variable {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F₀'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0}

namespace MovedPoints

variable {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} {D : MoveData S} {A' : Anchors B'} {ℛ' : RN N' → RN N'} {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} {hP : ↑K'.pts ⊆ P'}
  [∀ c, Fintype (markedPieces B' P' c).marks] (M : MovedPoints D K' hP) (lam' : Fin (B'.top + 1) → ℝ)

/-! ## 1. The new map on the disjoint union -/

/-- **The new map on the disjoint union** of the pieces of the second building. -/
def newMap (p : (𝓕.PSp N hB) 0) (y : (NodedSurface.sigma Y').S) : Tgt N :=
  (Equiv.piCongrLeft (fun c' => (Y' c').S → Tgt N) D.e) (fun c => M.newVal lam' p c) y.1 y.2

@[simp] theorem newMap_mk (p : (𝓕.PSp N hB) 0) (c : I) (y : (Y' (D.e c)).S) : M.newMap lam' p ⟨D.e c, y⟩ = M.newVal lam' p c y :=
  congrFun (Equiv.piCongrLeft_apply_apply (fun c' => (Y' c').S → Tgt N) D.e (fun c => M.newVal lam' p c) c) y

/-- The parameter depends only on the nodal pair. -/
theorem nodePar_congr (p : (𝓕.PSp N hB) 0) {c c₁ : I} {y : nodalPts (Y' (D.e c))} {y₁ : nodalPts (Y' (D.e c₁))}
    (h : s((⟨D.e c, y.1⟩ : (NodedSurface.sigma Y').S), ⟨D.e c, (partner y).1⟩) = s((⟨D.e c₁, y₁.1⟩ : (NodedSurface.sigma Y').S), ⟨D.e c₁, (partner y₁).1⟩)) : M.nodePar p c y = M.nodePar p c₁ y₁ := by
  have key : ∀ {y₂ : nodalPts (Y' (D.e c₁))}, (⟨D.e c, y.1⟩ : (NodedSurface.sigma Y').S) = ⟨D.e c₁, y₂.1⟩ → M.nodePar p c y = M.nodePar p c₁ y₂ := fun {y₂} h => by
    obtain rfl : c = c₁ := D.e.injective (congrArg Sigma.fst h)
    obtain rfl : y = y₂ := Subtype.ext (sigma_mk_injective (β := fun c => (Y' c).S) h)
    rfl
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact key h1
  · refine (key h1).trans ?_
    exact congrArg (fun e => ((𝓕'.T.F (D.e c₁)).a (M.par p (D.e c₁))).1 e) (nodeOf_partner (X := Y' (D.e c₁)) y₁)

variable {M lam'} in
/-- **The new map as one element.** -/
theorem Heights.exists_newPoint (T : M.Heights lam') (hβ : IsCutoff β) (hβ' : IsCutoff β') (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hO' : ∀ c, 𝓕'.famPar p₀' c ∈ (𝓕'.T.F c).O)
    (hp' : p₀'.1 ∈ hatDom hB') (L₁ : BaseLoops B' N) (hL₁ : L₁.emb = L.emb)
    (horb : ∀ c x y, x ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p₀) c) → y ∈ (𝓕'.S.G (D.e c)).𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)) →
      S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c x) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) y → B'.orbit ⟨D.e c, y⟩ = B.orbit ⟨c, x⟩) :
    ∃ O : Set ((𝓕.PSp N hB) 0), IsOpen O ∧ p₀ ∈ O ∧ O ⊆ T.W ∧ ∃ g : (𝓕.PSp N hB) 0 → (GSp δ hB' N) 0, IsScSmooth (E := 𝓕.PSp N hB) (F := GSp δ hB' N) O g ∧
      (∀ z : IfacePair B', p₀'.1.1 (ifaceIdx hB' z) ≠ 0 → ifPar hB' z (g p₀).2.2 = ifPar hB' z p₀'.1.2.2) ∧
      (∀ (c : I) (y : nodalPts (Y' (D.e c))) (hI : B'.IsIface ⟨D.e c, y.1⟩ ⟨D.e c, (partner y).1⟩), p₀'.1.1 (ifaceIdx hB' ⟨(_, _), hI⟩) = 0 →
        ∃ (x : nodalPts (Y c)) (hJ : B.IsIface ⟨c, x.1⟩ ⟨c, (partner x).1⟩), ifaceMatch p₀.1.1 p₀'.1.1 (ifaceIdx hB' ⟨(_, _), hI⟩) = some (ifaceIdx hB ⟨(_, _), hJ⟩) ∧
          ((𝓕.T.plumb (𝓕.parO p₀) c).at' x = 0 ∧ S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c x.1) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) y.1) ∧
          ∀ p ∈ O, IsNeckAngle (𝓕'.S.G (D.e c)).𝒟 (𝓕.S.G c).𝒟 (D.psi c (M.theta p c)) y x (ifPar hB' ⟨(_, _), hI⟩ (g p).2.2).2.2.2 (ifPar hB ⟨(_, _), hJ⟩ p.1.2.2).2.2.2) ∧
      ∀ p ∈ O, (∀ l, 0 ≤ p.1.1 l) → g p ∈ hatDom hB' ∧ (g p).1 = M.newR lam' p ∧
        (∀ c (y : nodalPts (Y' (D.e c))), glPar (g p) s((⟨D.e c, y.1⟩ : (NodedSurface.sigma Y').S), ⟨D.e c, (partner y).1⟩) = M.nodePar p c y) ∧
        ∀ (k : ∀ c, AlmostComplexStructure E2 (Y' c).S) (hk : ∀ c, (𝓕'.𝔅.𝒟 c).AgreesOn (k c)), ∀ q ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar (g p)), q ∉ B'.punct →
          glueAt β' 𝓕'.𝔅 L₁ hk (g p) q = tShift (gluedShift (M.newR lam' p) (flo hB' q)) (M.newMap lam' p q) := by
  classical
  have hreg : GlueReg p₀'.1 := .of_mem hp'.1
  have hds := 𝓕'.discs
  -- the points off the smaller discs belong to the domain at `p₀'`
  have hsmall : ∀ c (x : nodalPts (Y' c)), ‖(gluePar p₀'.1 c).at' x‖ ≤ Real.exp (-2 * Real.pi * 2) := fun c x => by
    rw [gluePar_at hp'.1 c x]
    by_cases h0 : glPar p₀'.1 s((⟨c, x.1⟩ : (NodedSurface.sigma Y').S), ⟨c, (partner x).1⟩) = 0
    · rw [h0, gluingConst_zero, norm_zero]; exact (Real.exp_pos _).le
    · rw [norm_gluingConst h0]
      exact Real.exp_le_exp.2 (by nlinarith [Neck.four_lt_glLength h0 (hreg.lt _), Real.pi_pos])
  have hdom : ∀ c (y : (Y' c).S), (∀ x : nodalPts (Y' c), (⟨c, y⟩ : (NodedSurface.sigma Y').S) ∉ (𝓕'.𝔅.chart ⟨c, x.1⟩).symm '' closedBall 0 (Real.exp (-2 * Real.pi * 2))) →
      y ∈ (𝓕'.S.G c).𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') c) := fun c y hy => by
    have := mem_dom_of_disc 𝓕'.𝔅 hB' (Necks.exp_le_one (by norm_num)) hsmall hy
    rwa [hds, congrFun (gluePar_eq hreg hO') c] at this
  have hsub : ∀ z, (𝓕'.𝔅.chart z).symm '' closedBall 0 (Real.exp (-2 * Real.pi * 2)) ⊆ 𝓕'.𝔅.disc z := fun z => image_mono (closedBall_subset_closedBall (Necks.exp_le_one (by norm_num)))
  -- the interfaces
  have cI : ∀ z : IfacePair B', ∃ (c : I) (y : nodalPts (Y' (D.e c))), z.1.1 = ⟨D.e c, y.1⟩ ∧ z.1.2 = ⟨D.e c, (partner y).1⟩ ∧
      ∃ O : Set ((𝓕.PSp N hB) 0), IsOpen O ∧ p₀ ∈ O ∧ O ⊆ T.W ∧ ∃ P' : (𝓕.PSp N hB) 0 → W4, IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const W4) O P' ∧
        (p₀'.1.1 (ifaceIdx hB' z) ≠ 0 → P' p₀ = ifPar hB' z p₀'.1.2.2) ∧
        (∀ (c : I) (y : nodalPts (Y' (D.e c))) (_ : z.1.1 = ⟨D.e c, y.1⟩), p₀'.1.1 (ifaceIdx hB' z) = 0 →
          ∃ (x : nodalPts (Y c)) (hJ : B.IsIface ⟨c, x.1⟩ ⟨c, (partner x).1⟩), ifaceMatch p₀.1.1 p₀'.1.1 (ifaceIdx hB' z) = some (ifaceIdx hB ⟨(_, _), hJ⟩) ∧
            ((𝓕.T.plumb (𝓕.parO p₀) c).at' x = 0 ∧ S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c x.1) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) y.1) ∧
            ∀ p ∈ O, IsNeckAngle (𝓕'.S.G (D.e c)).𝒟 (𝓕.S.G c).𝒟 (D.psi c (M.theta p c)) y x (P' p).2.2.2 (ifPar hB ⟨(_, _), hJ⟩ p.1.2.2).2.2.2) ∧
        ∃ h' : (𝓕.PSp N hB) 0 → (WeightedOrbit.sc (ifaceOrb δ L₁ hB' z)) 0, IsScSmooth (E := 𝓕.PSp N hB) O h' ∧ ∀ p ∈ O, (∀ l, 0 ≤ p.1.1 l) →
          M.newR lam' p (ifaceIdx hB' z) < 1 ∧ (M.newR lam' p (ifaceIdx hB' z), P' p) ∈ parOpen (perOf B' z.1.1) ∧
          M.nodePar p c y = parGl (perOf B' z.1.1) (M.newR lam' p (ifaceIdx hB' z), P' p) ∧
          IsIfaceVal β' (ifaceOrb δ L₁ hB' z) (L₁.emb ∘ L₁.γ z.1.1) (M.newR lam' p (ifaceIdx hB' z)) (P' p) (h' p)
            (fun ζ => M.newMap lam' p ((𝓕'.𝔅.chart z.1.1).symm ζ)) (fun ζ => M.newMap lam' p ((𝓕'.𝔅.chart z.1.2).symm ζ)) := by
    rintro ⟨⟨z1, z2⟩, hI⟩
    obtain ⟨c', y, h1, h2⟩ := mem_nodes_sigma.1 (show s(z1, z2) ∈ _ from hI.1)
    obtain ⟨c, rfl⟩ := D.e.surjective c'
    subst h1 h2
    obtain ⟨O, a1, a2, a3, P', a4, a5, a8, h', a6, a7⟩ := T.exists_ifaceCoord hβ hβ' hO hO' hp'.1 L₁ hL₁ hI fun h0 x hx hxy => horb c x y.1 hx ((nodal_mem_dom_iff _).2 (by
      rw [← congrFun (gluePar_eq hreg hO') (D.e c)]
      refine (gluePar_at hp'.1 (D.e c) y).trans (gluingConst_eq_zero_iff.2 ((glPar_iface p₀'.1 ⟨(_, _), hI⟩).trans ?_))
      rw [h0]; exact orbitGluing_zero _ _ _)) hxy
    refine ⟨c, y, rfl, rfl, O, a1, a2, a3, P', a4, a5, fun c₁ y₁ he h0 => ?_, h', a6, fun p hp hr => ?_⟩
    · obtain rfl : c = c₁ := D.e.injective (congrArg Sigma.fst he)
      obtain rfl : y = y₁ := Subtype.ext (sigma_mk_injective (β := fun c => (Y' c).S) he)
      exact a8 h0
    obtain ⟨b1, b2, b3, b4⟩ := a7 p hp hr
    have key : ∀ (y : nodalPts (Y' (D.e c))) (q : ℝ × ℝ), M.newMap lam' p ((𝓕'.𝔅.chart ⟨D.e c, y.1⟩).symm (expPolar q)) = M.newVal lam' p c ((𝓕'.S.G (D.e c)).𝒟.pt y (expPolar q)) := fun y q => by
      have := polar_chart (𝔅 := 𝓕'.𝔅) y q hB'
      rw [hds] at this
      exact (congrArg (M.newMap lam' p) this).trans (M.newMap_mk lam' p c _)
    exact ⟨b1, b2, b3, b4.congr (fun q _ => key y q) fun q _ => key (partner y) q⟩
  choose cz yz z1 z2 Oz oz1 oz2 oz3 Pz sPz startz angz hz shz keyz using cI
  -- the nodes
  choose ce ye e1 e2 Oe oe1 oe2 oe3 ve sve keye keye0 using fun e : FloorNode B' => T.exists_floorNodeCoord hβ hβ' hreg hO' e
  -- the free punctures
  have cF : ∀ z : FreePunct B', ∃ O : Set ((𝓕.PSp N hB) 0), IsOpen O ∧ p₀ ∈ O ∧ O ⊆ T.W ∧ ∃ v : (𝓕.PSp N hB) 0 → ℝ × ℝ, IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const (ℝ × ℝ)) O v ∧
      ∃ h' : (𝓕.PSp N hB) 0 → (frSc N δ B' z.1) 0, IsScSmooth (E := 𝓕.PSp N hB) (F := frSc N δ B' z.1) O h' ∧ ∀ p ∈ O, ∀ q : ℝ × ℝ, 0 ≤ q.1 →
        M.newMap lam' p ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart z.1) q) = frStd L₁ z.1 (v p) q + halfP (h' p) (upP q) := by
    rintro ⟨⟨c', y⟩, hzf⟩
    obtain ⟨c, rfl⟩ := D.e.surjective c'
    have hzp : (⟨D.e c, y⟩ : (NodedSurface.sigma Y').S) ∈ B'.punct := PEnd.pt_mem (.inr (.inr ⟨_, hzf⟩))
    have hnn : (⟨D.e c, y⟩ : (NodedSurface.sigma Y').S) ∉ (NodedSurface.sigma Y').nodalPts := fun h => Set.disjoint_left.1 hB'.free_nodal (hzf.elim (fun h => Or.inl (Or.inl h)) Or.inr) h
    obtain ⟨O, a1, a2, a3, v, a4, h', a5, a6⟩ := T.exists_freeCoord' hβ L₁ hL₁ ⟨_, hzf⟩ (c := c) (y := y) rfl fun x hx hxy => horb c x y hx (hdom _ _ fun x hx => by
      have hxn : (⟨D.e c, x.1⟩ : (NodedSurface.sigma Y').S) ∈ (NodedSurface.sigma Y').nodalPts := mem_nodalPts_sigma.2 x.2
      exact Set.disjoint_left.1 (𝓕'.𝔅.disjoint_disc (Or.inl hzp) (Or.inr hxn) fun h => hnn (h ▸ hxn)) (𝓕'.𝔅.mem_disc (Or.inl hzp)) (hsub _ hx)) hxy
    refine ⟨O, a1, a2, a3, v, a4, h', a5, fun p hp q hq => ?_⟩
    obtain ⟨y', hy'⟩ := disc_piece 𝓕'.𝔅 hB' (Or.inl hzp) (polar_mem_disc (𝓕'.𝔅.chart ⟨D.e c, y⟩) (p := q) hq)
    exact ((congrArg (M.newMap lam' p) hy').symm.trans (M.newMap_mk lam' p c y')).trans (a6 p hp q hq y' hy')
  choose Of of1 of2 of3 vf svf hf shf keyf using cF
  let _ := hB'.fintypeFree
  let _ : Fintype (IfacePair B') := Fintype.ofFinite _
  let _ : Fintype (FloorNode B') := Fintype.ofFinite _
  -- a common neighbourhood
  set O : Set ((𝓕.PSp N hB) 0) := T.W ∩ ((⋂ z, Oz z) ∩ ((⋂ e, Oe e) ∩ ⋂ z, Of z)) with hOd
  have oO : IsOpen O := T.isOpen_W.inter ((isOpen_iInter_of_finite oz1).inter ((isOpen_iInter_of_finite oe1).inter (isOpen_iInter_of_finite of1)))
  have mO : p₀ ∈ O := ⟨T.mem_W, mem_iInter.2 oz2, mem_iInter.2 oe2, mem_iInter.2 of2⟩
  have dO := isScDomain_open (X := 𝓕.PSp N hB) oO
  have sz : ∀ z, O ⊆ Oz z := fun z x hx => mem_iInter.1 hx.2.1 z
  have se : ∀ e, O ⊆ Oe e := fun e x hx => mem_iInter.1 hx.2.2.1 e
  have sf : ∀ z, O ⊆ Of z := fun z x hx => mem_iInter.1 hx.2.2.2 z
  let PP : (𝓕.PSp N hB) 0 → NPar B' := fun p => (fun z => Pz z p, fun z => vf z p)
  have hPP : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const (NPar B')) O PP := by
    have h1 : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const (IfacePair B' → W4)) O fun p z => Pz z p := isScSmooth_pi_const dO fun z => IsScSmooth.of_subset dO (sz z) (sPz z)
    have h2 : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const (FreePunct B' → ℝ × ℝ)) O fun p z => vf z p := isScSmooth_pi_const dO fun z => IsScSmooth.of_subset dO (sf z) (svf z)
    have h3 := (isScSmooth_contDiff_comp dO h1 (g := fun a : IfacePair B' → W4 => ((a, 0) : NPar B')) (contDiff_id.prodMk contDiff_const)).add dO
      (isScSmooth_contDiff_comp dO h2 (g := fun a : FreePunct B' → ℝ × ℝ => ((0, a) : NPar B')) (contDiff_const.prodMk contDiff_id))
    exact h3.congr dO fun p _ => Prod.ext (add_zero _) (zero_add _)
  obtain ⟨O₁, o1, o2, o3, V, hV, hVA⟩ := exists_assembled 𝓕'.𝔅 L₁ hB' oO mO (w := fun k => k + 1) (w0 := by positivity) (wmono := fun a b h => by simpa using h) (v := M.newMap lam') (fun y hy hyd => by
      obtain ⟨c', y⟩ := y
      obtain ⟨c, rfl⟩ := D.e.surjective c'
      refine surfScAt_sigma oO mO ?_
      simp only [newMap_mk]
      refine T.surfScAt_newVal hβ (hdom _ _ fun x hx => hyd ?_) fun h => hy ((mem_pts_iff hB').2 h)
      exact mem_iUnion₂.2 ⟨_, (endSystem δ hB').finite_pts.mem_toFinset.2 ((mem_pts_iff hB').2 (Or.inr (mem_nodalPts_sigma.2 x.2))), hx⟩)
    hPP (hi := hz) (fun z => IsScSmooth.of_subset dO (sz z) (shz z)) (hn := ve) (fun e => IsScSmooth.of_subset dO (se e) (sve e)) (hf := hf) (fun z => IsScSmooth.of_subset dO (sf z) (shf z))
  have dO₁ := isScDomain_open (X := 𝓕.PSp N hB) o1
  -- the parameters at the nodes
  have sN : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const (FloorNode B' → ℂ)) O₁ fun p e => M.nodePar p (ce e) (ye e) :=
    isScSmooth_pi_const dO₁ fun e => IsScSmooth.of_subset dO₁ (o3.trans (inter_subset_left.trans T.sub)) (M.isScSmooth_nodePar (ce e) (ye e))
  have hN0 : ∀ e : FloorNode B', M.nodePar p₀ (ce e) (ye e) = p₀'.1.2.1 e := fun e => by
    rw [M.nodePar_start hO hO', ← glPar_node p₀'.1 e]
    refine congrArg (glPar p₀'.1) ?_
    rw [← e1, ← e2]; exact node_mk e
  have cN : ContinuousAt (fun p e => M.nodePar p (ce e) (ye e)) p₀ := continuousAt_of_isScSmooth o1 o2 sN
  have cR : ∀ m, ContinuousAt (fun p => M.newR lam' p m) p₀ := fun m => (continuous_apply m).continuousAt.comp (continuousAt_of_isScSmooth T.isOpen_W T.mem_W T.isScSmooth_newR)
  obtain ⟨O₂, o2s, o21, o22⟩ := _root_.mem_nhds_iff.1 (((o1.eventually_mem o2).and (eventually_all.2 fun m => (cR m).eventually (gt_mem_nhds (by beta_reduce; rw [T.start]; exact hp'.1.1.2.1 m : _ < (1 : ℝ))))).and (eventually_all.2 fun e =>
    ((continuous_apply e).continuousAt.comp cN).norm.eventually (gt_mem_nhds (by simp only [comp_apply]; rw [hN0 e]; exact hp'.2 e : _ < (1 / 4 : ℝ)))))
  have dO₂ := isScDomain_open (X := 𝓕.PSp N hB) o21
  have s21 : O₂ ⊆ O₁ := fun p hp => (o2s hp).1.1
  let g : (𝓕.PSp N hB) 0 → (GSp δ hB' N) 0 := fun p => (M.newR lam' p, fun e => M.nodePar p (ce e) (ye e), V p)
  have hg : IsScSmooth (E := 𝓕.PSp N hB) (F := GSp δ hB' N) O₂ g :=
    IsScSmooth.scPair dO₂ (IsScSmooth.of_subset dO₂ (s21.trans (o3.trans inter_subset_left)) T.isScSmooth_newR) (IsScSmooth.scPair dO₂ (IsScSmooth.of_subset dO₂ s21 sN) (IsScSmooth.of_subset dO₂ s21 hV))
  have hpar : ∀ p ∈ O₂, ∀ z, ifPar hB' z (g p).2.2 = Pz z p := fun p hp z => congrFun (congrArg Prod.fst (hVA p (s21 hp)).par) z
  refine ⟨O₂, o21, o22, s21.trans (o3.trans inter_subset_left), g, hg, fun z h0 => (hpar p₀ o22 z).trans (startz z h0), fun c y hI h0 => ?_, fun p hp hr => ?_⟩
  · obtain ⟨x, hJ, h1, h2, h3⟩ := angz ⟨(_, _), hI⟩ c y rfl h0
    exact ⟨x, hJ, h1, h2, fun p hp => by rw [hpar p hp]; exact h3 p (sz _ (o3 (s21 hp)))⟩
  have hpO : p ∈ O := o3 (s21 hp)
  have hgd : g p ∈ glueDom hB' := by
    refine ⟨⟨fun e => ((o2s hp).2 e).trans (by norm_num), fun m => ?_, fun z => ?_⟩, fun m => T.newR_nonneg hpO.1 hr m⟩
    · exact (o2s hp).1.2 m
    · rw [hpar p hp z]; exact (keyz z p (sz z hpO) hr).2.1
  refine ⟨⟨hgd, fun e => (o2s hp).2 e⟩, rfl, fun c y => ?_, fun k hk q hq hqp => ?_⟩
  · obtain ⟨j, b, h1, h2⟩ := exists_pair (hB := hB') (mem_nodes_sigma.2 ⟨_, y, rfl, rfl⟩)
    rcases j with z | e
    · have h3 : s((⟨D.e c, y.1⟩ : (NodedSurface.sigma Y').S), ⟨D.e c, (partner y).1⟩) = s(z.1.1, z.1.2) := by
        rw [← h1, ← h2]; cases b
        · rfl
        · exact Sym2.eq_swap
      refine (congrArg (glPar (g p)) h3).trans ((glPar_iface _ z).trans ?_)
      rw [hpar p hp z]
      exact (keyz z p (sz z hpO) hr).2.2.1.symm.trans (M.nodePar_congr p ((congrArg₂ (fun a b => s(a, b)) (z1 z) (z2 z)).symm.trans h3.symm))
    · have h3 : s((⟨D.e c, y.1⟩ : (NodedSurface.sigma Y').S), ⟨D.e c, (partner y).1⟩) = s(nodeL e, nodeR e) := by
        rw [← h1, ← h2]; cases b
        · rfl
        · exact Sym2.eq_swap
      have h4 : glPar (g p) s(nodeL e, nodeR e) = M.nodePar p (ce e) (ye e) := (congrArg (glPar (g p)) (node_mk e)).trans (glPar_node (g p) e)
      exact (congrArg (glPar (g p)) h3).trans (h4.trans (M.nodePar_congr p ((congrArg₂ (fun a b => s(a, b)) (e1 e) (e2 e)).symm.trans h3.symm)))
  · refine ((hVA p (s21 hp)).glueAt_eq hβ' hgd (fun z => (keyz z p (sz z hpO) hr).2.2.2) (fun e q hq hq' => ?_) (fun e h0 => ?_) (fun z q hq => keyf z p (sf z hpO) q hq)).2.2 k hk q hq hqp
    · obtain ⟨h1, h2⟩ := keye e p (se e hpO) q hq hq'
      have key : ∀ y : nodalPts (Y' (D.e (ce e))), M.newMap lam' p ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart ⟨D.e (ce e), y.1⟩) q) = M.newVal lam' p (ce e) ((𝓕'.S.G (D.e (ce e))).𝒟.pt y (expPolar q)) := fun y => by
        have := polar_chart (𝔅 := 𝓕'.𝔅) y q hB'
        rw [hds] at this
        exact (congrArg (M.newMap lam' p) this).trans (M.newMap_mk lam' p _ _)
      rw [e1, e2]
      exact ⟨(key _).trans h1, (key _).trans h2⟩
    · obtain ⟨h1, h2⟩ := keye0 e p (se e hpO) h0
      rw [e1, e2]
      exact ⟨(M.newMap_mk lam' p _ _).trans h1, (M.newMap_mk lam' p _ _).trans h2⟩

end MovedPoints

end BuildingFamily

end SFT
