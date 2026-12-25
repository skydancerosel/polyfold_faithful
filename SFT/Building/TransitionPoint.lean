import SFT.Building.TransitionStart
import SFT.Building.BuildingTransitions

/-!
# The transition between two charts: the map `f` of the parameters

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 10; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.19 and Theorem 3.13;
blueprint for the stable buildings, 12.1 (Step 5) and 12.4.

Let `x'(p)` be the point of `Heights.exists_newPoint`, for the first embedding. The change of the embedding gives `y(p)`, whose glued map is `Θ ∘ (glued map of x'(p))`. After the addition of integers to
the representatives of the angles, `y(p)` lies in the domain of `τ`, and `f(p) = (τ(y(p)), v'(p))`.

* `Heights.start_repVal`: at `p₀` the new glued map is the glued map of `p₀'`.
* **`Heights.exists_transition`**: the map `f`, sc-smooth on a neighbourhood of `p₀` in `{r ≥ 0}`, with `f(p₀) = p₀'`, its parameters and its glued map.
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

/-- The angles are determined modulo `ℤ`. -/
theorem IsNeckAngle.add_int {m n : ℕ} {X : NodalSurface m} {X' : NodalSurface n} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure X'} {c' : PlumbingPar X'} {c : PlumbingPar X}
    {ψ : 𝒟'.Glued c' → 𝒟.Glued c} {x' : nodalPts X'} {x : nodalPts X} {ϑ' ϑ : ℝ} (h : IsNeckAngle 𝒟' 𝒟 ψ x' x ϑ' ϑ) (l : ℤ) : IsNeckAngle 𝒟' 𝒟 ψ x' x (ϑ' + l) ϑ := by
  obtain ⟨α, β, V, ρ, j, h1, h2, h3, h4, h5⟩ := h
  exact ⟨α, β, V, ρ, j + l, h1, h2, h3, h4, by rw [h5]; push_cast; ring⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section Transl

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ}

/-- The addition of integers is sc-smooth. -/
theorem isScSmooth_translG (l : Latt B) : IsScSmooth (E := GSp δ hB N) (F := GSp δ hB N) univ (translG l) := by
  have hu := isScDomain_univ (GSp δ hB N)
  have h1 := IsScSmooth.comp hu (isScDomain_univ _) (isScSmooth_translate (N := N) hB (-l.vec)) isScSmooth_gV (mapsTo_univ _ _)
  refine (isScSmooth_gR.scPair hu (isScSmooth_gA.scPair hu h1)).congr hu fun x _ => ?_
  rw [translG, sub_eq_add_neg]; rfl

end Transl

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}

namespace BuildingFamily

theorem isPartialQuadrant_PSp (𝓕 : BuildingFamily B P F₀) : IsPartialQuadrant (𝓕.PSp N hB) {p | ∀ m, 0 ≤ p.1.1 m} := by
  have h1 := ((isRelOpen_glueDom (δ := δ) (N := N) hB).prod_univ (ScBanach.const 𝓕.DefPar)).isPartialQuadrant
  have e1 : ({x : (GSp δ hB N) 0 | ∀ m, 0 ≤ x.1 m} ×ˢ (univ : Set 𝓕.DefPar) : Set ((𝓕.PSp N hB) 0)) = {p | ∀ m, 0 ≤ p.1.1 m} := by ext p; exact iff_of_eq (and_true _)
  rwa [e1] at h1

theorem isScDomain_inter (𝓕 : BuildingFamily B P F₀) {O : Set ((𝓕.PSp N hB) 0)} (hO : IsOpen O) : IsScDomain (𝓕.PSp N hB) (O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) :=
  IsRelOpenInQuadrant.isScDomain ⟨𝓕.isPartialQuadrant_PSp, O, hO, rfl⟩

variable {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F₀'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0}

namespace MovedPoints

variable [T2Space Q] {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} {D : MoveData S} {A' : Anchors B'} {ℛ' : RN N' → RN N'} {K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ'} {hP : ↑K'.pts ⊆ P'}
  [∀ c, Fintype (markedPieces B' P' c).marks] {M : MovedPoints D K' hP} {lam' : Fin (B'.top + 1) → ℝ} {g' : ∀ c, MovingGerm (𝓕'.T.F c)}

/-- **At `p₀` the new glued map is that of `p₀'`.** -/
theorem Heights.start_repVal (T : M.Heights lam') (hβ : IsCutoff β) (hβ' : IsCutoff β') (hΘ : ContDiff ℝ ∞ Θ) (hp : p₀.1 ∈ glueDom hB) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O)
    (hp' : p₀'.1 ∈ glueDom hB') (good : 𝓕'.GoodAt K' β' g' p₀') (hA : ∀ i, ∀ υ ∈ A'.Υ i, υ.2 ∉ (𝓕'.S.G υ.1).𝒟.union) (hlam : anchorLevel 𝓕'.𝔅 L' hB' A' p₀'.1.2.2 = lam')
    {q : (NodedSurface.sigma Y').S} (hq : q ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar p₀'.1)) (hqp : q ∉ B'.punct) :
    ((M.newMap lam' p₀ q).1 + gluedShift (M.newR lam' p₀) (flo hB' q), Θ (M.newMap lam' p₀ q).2) = repVal 𝓕'.𝔅 L' β' p₀'.1 q := by
  obtain ⟨c', y⟩ := q
  obtain ⟨c, rfl⟩ := D.e.surjective c'
  have hy : y ∈ (𝓕'.S.G (D.e c)).𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)) := (mem_dom_iff_member (.of_mem hp') good.param).1 hq
  obtain ⟨x, hx, e⟩ := GluingRel.exists_rep (G := (𝓕.S.G c).𝒟.plumb (𝓕.T.plumb (𝓕.parO p₀) c))
    ((D.g c).inv (D.tau K' (p₀, M.x p₀) c) ((𝓕'.S.G (D.e c)).𝒟.proj ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (D.tau K' (p₀, M.x p₀) c))) y))
  have h1 := M.start_inv e
  have h2 := M.oldVal_eq hβ M.mem_U hx e.symm
  have h3 := T.newVal_shift T.mem_W hp.2 c y
  obtain ⟨s, hs⟩ := S.val
  have hxp : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∉ B.punct := fun h => hqp ((S.punct _ _ hx _ _ hy h1).2 h)
  have h4 := hs _ _ hx _ _ hy h1 hxp
  have h5 := S.floor _ _ hx _ _ hy h1
  have h6 := D.mean_start hP hβ hβ' hΘ (.of_mem hp) hO (.of_mem hp') good hA hs (floorBottom p₀'.1.1 (flo hB' ⟨D.e c, y⟩))
  rw [hlam, gluedShift_bottom, zero_add, floorIndex_bottom, ← M.start] at h6
  have h7 : -M.lev lam' p₀ (floorBottom p₀'.1.1 (flo hB' ⟨D.e c, y⟩)) = s (floorIndex p₀.1.1 (B.floor ⟨c, x⟩)) := by
    rw [lev, ← h5]
    have h8 : floorIndex p₀'.1.1 (B'.floor ⟨D.e c, y⟩) = floorIndex p₀'.1.1 (flo hB' ⟨D.e c, y⟩) := rfl
    rw [h8]; linarith
  rw [h4, newMap_mk]
  rw [T.start] at h3 ⊢
  rw [h2, h7] at h3
  have h9 := congrArg (fun w : Tgt N => w.1) h3
  have h10 := congrArg (fun w : Tgt N => w.2) h3
  exact Prod.ext h9 (congrArg Θ h10)

/-- **The transition map `f`.** Near `p₀`, on `{r ≥ 0}`, there is an sc-smooth map `f` with `f(p₀) = p₀'`, whose values have the parameters `(r'(p), ã'(p), v'(p))` and lie in the image of `τ`, and the glued map
of `f(p)` is `s'(p) ∗ (Id × Θ)(newMap p)`. At the interfaces with `r'_j(p₀') = 0` the angle of `f(p)` corresponds to that of `p` under `φ_p⁻¹`. The hypothesis `hang` is the same statement for the angles at `p₀`. -/
theorem Heights.exists_transition (T : M.Heights lam') (hβ : IsCutoff β) (hβ' : IsCutoff β') (hΘ : ContDiff ℝ ∞ Θ) (hΘL : ∀ q, Θ (L.emb q) = L'.emb q) (hp : p₀.1 ∈ glueDom hB)
    (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hp' : p₀'.1 ∈ tauDom hβ' 𝓕'.𝔅 L' hB') (ht : tau hβ' 𝓕'.𝔅 L' hB' p₀'.1 = p₀'.1) (good : 𝓕'.GoodAt K' β' g' p₀')
    (hA : ∀ i, ∀ υ ∈ A'.Υ i, υ.2 ∉ (𝓕'.S.G υ.1).𝒟.union) (hlam : anchorLevel 𝓕'.𝔅 L' hB' A' p₀'.1.2.2 = lam')
    (horb : ∀ c x y, x ∈ (𝓕.S.G c).𝒟.dom (𝓕.T.plumb (𝓕.parO p₀) c) → y ∈ (𝓕'.S.G (D.e c)).𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') (D.e c)) →
      S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c x) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) y → B'.orbit ⟨D.e c, y⟩ = B.orbit ⟨c, x⟩)
    (hang : ∀ (c : I) (y : nodalPts (Y' (D.e c))) (hI : B'.IsIface ⟨D.e c, y.1⟩ ⟨D.e c, (partner y).1⟩) (x : nodalPts (Y c)) (hJ : B.IsIface ⟨c, x.1⟩ ⟨c, (partner x).1⟩),
      p₀'.1.1 (ifaceIdx hB' ⟨(_, _), hI⟩) = 0 → (𝓕.T.plumb (𝓕.parO p₀) c).at' x = 0 → S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c x.1) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) y.1 →
      ∀ ϑ' : ℝ, IsNeckAngle (𝓕'.S.G (D.e c)).𝒟 (𝓕.S.G c).𝒟 (D.psi c (M.theta p₀ c)) y x ϑ' (ifPar hB ⟨(_, _), hJ⟩ p₀.1.2.2).2.2.2 →
        (ϑ' : AddCircle (1 : ℝ)) = (ifPar hB' ⟨(_, _), hI⟩ p₀'.1.2.2).2.2.2) :
    ∃ O : Set ((𝓕.PSp N hB) 0), IsOpen O ∧ p₀ ∈ O ∧ O ⊆ T.W ∧ ∃ f : (𝓕.PSp N hB) 0 → (𝓕'.PSp N' hB') 0, f p₀ = p₀' ∧
      IsScSmooth (E := 𝓕.PSp N hB) (F := 𝓕'.PSp N' hB') (O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) f ∧
      (∀ (c : I) (y : nodalPts (Y' (D.e c))) (hI : B'.IsIface ⟨D.e c, y.1⟩ ⟨D.e c, (partner y).1⟩), p₀'.1.1 (ifaceIdx hB' ⟨(_, _), hI⟩) = 0 →
        ∃ (x : nodalPts (Y c)) (hJ : B.IsIface ⟨c, x.1⟩ ⟨c, (partner x).1⟩), ifaceMatch p₀.1.1 p₀'.1.1 (ifaceIdx hB' ⟨(_, _), hI⟩) = some (ifaceIdx hB ⟨(_, _), hJ⟩) ∧
          ((𝓕.T.plumb (𝓕.parO p₀) c).at' x = 0 ∧ S.ψ.φ (𝓕.T.pr (𝓕.parO p₀) c x.1) = 𝓕'.T.pr (𝓕'.parO p₀') (D.e c) y.1) ∧
          ∀ p ∈ O, IsNeckAngle (𝓕'.S.G (D.e c)).𝒟 (𝓕.S.G c).𝒟 (D.psi c (M.theta p c)) y x (ifPar hB' ⟨(_, _), hI⟩ (f p).1.2.2).2.2.2 (ifPar hB ⟨(_, _), hJ⟩ p.1.2.2).2.2.2) ∧
      ∀ p ∈ O, (∀ l, 0 ≤ p.1.1 l) → (f p).1 ∈ tauDom hβ' 𝓕'.𝔅 L' hB' ∧ tau hβ' 𝓕'.𝔅 L' hB' (f p).1 = (f p).1 ∧ (f p).1.1 = M.newR lam' p ∧ (∀ c', (f p).2 c' = (M.par p c').1.2) ∧
        (∀ c (y : nodalPts (Y' (D.e c))), glPar (f p).1 s((⟨D.e c, y.1⟩ : (NodedSurface.sigma Y').S), ⟨D.e c, (partner y).1⟩) = M.nodePar p c y) ∧
        ∀ (k : ∀ c, AlmostComplexStructure E2 (Y' c).S) (hk : ∀ c, (𝓕'.𝔅.𝒟 c).AgreesOn (k c)), ∀ q ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar (f p).1), q ∉ B'.punct →
          glueAt β' 𝓕'.𝔅 L' hk (f p).1 q = ((M.newMap lam' p q).1 + gluedShift (M.newR lam' p) (flo hB' q), Θ (M.newMap lam' p q).2) := by
  have hO' := good.param
  have hpg' := mem_glueDom_of_tauDom hp'
  obtain ⟨O₁, o1, o2, o3, g, hg, hg0, hga, key⟩ := T.exists_newPoint hβ hβ' hO hO' (tauDom_subset_hatDom 𝓕'.𝔅 L' hB' hβ' hp') (L'.withEmb L) rfl horb
  -- the change of the embedding
  obtain ⟨G, hG, hGp, -, hGv⟩ := exists_changeEmb 𝓕'.𝔅 (L'.withEmb L) L' hB' hβ' hβ' hΘ (fun z _ t => hΘL _) (isRelOpen_hatDom (δ := δ) (N := N) hB').isScDomain Subset.rfl
  have hdo := fun {O : Set ((𝓕.PSp N hB) 0)} (hO : IsOpen O) => 𝓕.isScDomain_inter (N := N) (hB := hB) hO
  have hd₁ := hdo o1
  have hgd : IsScSmooth (E := 𝓕.PSp N hB) (F := GSp δ hB' N) (O₁ ∩ {p | ∀ m, 0 ≤ p.1.1 m}) g := IsScSmooth.of_subset hd₁ inter_subset_left hg
  let y : (𝓕.PSp N hB) 0 → (GSp δ hB' N') 0 := fun p => withMap hB' (g p) (G (g p))
  have hy : IsScSmooth (E := 𝓕.PSp N hB) (F := GSp δ hB' N') (O₁ ∩ {p | ∀ m, 0 ≤ p.1.1 m}) y := by
    have hu := isScDomain_univ (GSp δ hB' N)
    have h1 := IsScSmooth.comp hd₁ hu isScSmooth_gR hgd (mapsTo_univ _ _)
    have h2 := IsScSmooth.comp hd₁ hu isScSmooth_gA hgd (mapsTo_univ _ _)
    have h3 := IsScSmooth.comp hd₁ (isRelOpen_hatDom (δ := δ) (N := N) hB').isScDomain hG hgd fun p hp => (key p hp.1 hp.2).1
    exact h1.scPair hd₁ (h2.scPair hd₁ h3)
  have hyp : ∀ p (z : IfacePair B'), ifPar hB' z (y p).2.2 = ifPar hB' z (g p).2.2 := fun p z => congrFun (congrArg Prod.fst (hGp (g p))) z
  have hyg : ∀ p s, glPar (y p) s = glPar (g p) s := fun p s => glPar_withMap (hGp _) s
  have hyG : ∀ p, gluePar (y p) = gluePar (g p) := fun p => gluePar_withMap (hGp _)
  have hyv : ∀ p ∈ O₁, (∀ l, 0 ≤ p.1.1 l) → ∀ (k : ∀ c, AlmostComplexStructure E2 (Y' c).S) (hk : ∀ c, (𝓕'.𝔅.𝒟 c).AgreesOn (k c)), ∀ q ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar (y p)), q ∉ B'.punct →
      glueAt β' 𝓕'.𝔅 L' hk (y p) q = ((M.newMap lam' p q).1 + gluedShift (M.newR lam' p) (flo hB' q), Θ (M.newMap lam' p q).2) := fun p hp hr k hk q hq hqp => by
    rw [hyG] at hq
    obtain ⟨a1, -, -, a4⟩ := key p hp hr
    refine (hGv (g p) a1 k hk q hq hqp).trans ?_
    rw [a4 k hk q hq hqp]
    rfl
  -- the point `p₀`
  obtain ⟨b1, b2, b3, -⟩ := key p₀ o2 hp.2
  have hy0 : y p₀ ∈ glueDom hB' := withMap_mem_glueDom (hGp _) b1.1
  have hr0 : (y p₀).1 = p₀'.1.1 := b2.trans T.start
  have hgl0 : ∀ c (y' : nodalPts (Y' c)), glPar (y p₀) s((⟨c, y'.1⟩ : (NodedSurface.sigma Y').S), ⟨c, (partner y').1⟩) = glPar p₀'.1 s((⟨c, y'.1⟩ : (NodedSurface.sigma Y').S), ⟨c, (partner y').1⟩) := fun c' y' => by
    obtain ⟨c, rfl⟩ := D.e.surjective c'
    rw [hyg, b3, M.nodePar_start hO hO']
  have ha0 : (y p₀).2.1 = p₀'.1.2.1 := funext fun e => by
    obtain ⟨c, y', h1, h2⟩ := mem_nodes_sigma.1 (show s(nodeL e, nodeR e) ∈ (NodedSurface.sigma Y').nodes from (node_mk e).symm ▸ e.2.1)
    have h3 := hgl0 c y'
    rw [← glPar_node (y p₀) e, ← glPar_node p₀'.1 e, ← node_mk e, h1, h2]
    exact h3
  have hgP : gluePar (y p₀) = gluePar p₀'.1 := funext fun c => Subtype.ext (funext fun e => by
    obtain ⟨y', rfl⟩ : ∃ y' : nodalPts (Y' c), nodeOf y' = e := exists_nodeOf e
    exact (gluePar_at hy0 c y').trans ((congrArg gluingConst (hgl0 c y')).trans (gluePar_at hpg' c y').symm))
  have hv0 : ∀ q ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar p₀'.1), q ∉ B'.punct → glueAt β' 𝓕'.𝔅 L' (𝓕'.agrees_parO p₀') (y p₀) q = glueAt β' 𝓕'.𝔅 L' (𝓕'.agrees_parO p₀') p₀'.1 q := fun q hq hqp =>
    (hyv p₀ o2 hp.2 _ _ q (hgP ▸ hq) hqp).trans ((T.start_repVal hβ hβ' hΘ hp hO hpg' good hA hlam hq hqp).trans (vecGlue_proj hβ' (hq : q.2 ∈ (𝓕'.𝔅.𝒟 q.1).dom (gluePar p₀'.1 q.1))).symm)
  obtain ⟨l, hl1, hl2⟩ := exists_translG_tau_eq hβ' (𝓕'.agrees_parO p₀') hp' ht hy0 hr0 ha0 (fun z h0 => (hyp p₀ z).trans (hg0 z h0)) (fun z h0 => by
    obtain ⟨⟨z1, z2⟩, hI⟩ := z
    obtain ⟨c', y', h1, h2⟩ := mem_nodes_sigma.1 (show s(z1, z2) ∈ _ from hI.1)
    obtain ⟨c, rfl⟩ := D.e.surjective c'
    subst h1 h2
    obtain ⟨x, hJ, -, ⟨h3, h4⟩, h5⟩ := hga c y' hI h0
    rw [hyp]
    exact hang c y' hI x hJ h0 h3 h4 _ (h5 p₀ o2)) hv0
  -- the translate
  let y₁ : (𝓕.PSp N hB) 0 → (GSp δ hB' N') 0 := fun p => translG l (y p)
  have hy₁ : IsScSmooth (E := 𝓕.PSp N hB) (F := GSp δ hB' N') (O₁ ∩ {p | ∀ m, 0 ≤ p.1.1 m}) y₁ := IsScSmooth.comp hd₁ (isScDomain_univ _) (isScSmooth_translG l) hy (mapsTo_univ _ _)
  obtain ⟨V, hV, hVe⟩ := (_root_.continuousOn_iff'.1 hy₁.isSc1.isSc0.continuousOn_base) _ (isOpen_tauOpen hβ' 𝓕'.𝔅 L' hB')
  have o4 : IsOpen (O₁ ∩ V) := o1.inter hV
  have hm : ∀ p ∈ O₁ ∩ V, (∀ m, 0 ≤ p.1.1 m) → y₁ p ∈ tauDom hβ' 𝓕'.𝔅 L' hB' := fun p hp hr => by
    refine ⟨(hVe.symm.subset ⟨hp.2, hp.1, hr⟩ : p ∈ y₁ ⁻¹' _ ∩ _).1, fun m => ?_⟩
    have h1 : (y₁ p).1 = M.newR lam' p := (key p hp.1 hr).2.1
    rw [h1]; exact T.newR_nonneg (o3 hp.1) hr m
  have hd₂ := hdo o4
  have hs₂ : (O₁ ∩ V) ∩ {p | ∀ m, 0 ≤ p.1.1 m} ⊆ O₁ ∩ {p | ∀ m, 0 ≤ p.1.1 m} := fun p hp => ⟨hp.1.1, hp.2⟩
  let f : (𝓕.PSp N hB) 0 → (𝓕'.PSp N' hB') 0 := fun p => (tau hβ' 𝓕'.𝔅 L' hB' (y₁ p), fun c' => (M.par p c').1.2)
  have hθ : ∀ p z, (ifPar hB' z (f p).1.2.2).2.2.2 = (ifPar hB' z (g p).2.2).2.2.2 + ((-(l.1 z).2 : ℤ) : ℝ) := fun p z => by
    have h1 : (ifPar hB' z (tauV hβ' 𝓕'.𝔅 L' hB' (y₁ p))).2.2.2 = (ifPar hB' z (y₁ p).2.2).2.2.2 := by
      change ((ZSp.par (tauV hβ' 𝓕'.𝔅 L' hB' (y₁ p))).1 z).2.2.2 = _
      rw [par_tauV]; rfl
    refine h1.trans ?_
    rw [← hyp]; push_cast; rfl
  refine ⟨O₁ ∩ V, o4, ⟨o2, (hVe.subset ⟨hl1.1, o2, hp.2⟩ : p₀ ∈ V ∩ _).1⟩, inter_subset_left.trans o3, f, Prod.ext hl2 (funext fun c' => ?_), ?_, fun c y' hI h0 => ?_, fun p hp hr => ?_⟩
  · change (M.par p₀ c').1.2 = _
    rw [M.par_start hO]
    exact congrArg Prod.snd (optO_val (𝓕'.T.F c') (hO' c'))
  · have h1 := IsScSmooth.comp hd₂ (isRelOpen_tauDom hβ' 𝓕'.𝔅 L' hB').isScDomain (isScSmooth_tau hβ' 𝓕'.𝔅 L' hB') (IsScSmooth.of_subset hd₂ hs₂ hy₁) fun p hp => hm p hp.1 hp.2
    have h2 : IsScSmooth (E := 𝓕.PSp N hB) (F := ScBanach.const 𝓕'.DefPar) ((O₁ ∩ V) ∩ {p | ∀ m, 0 ≤ p.1.1 m}) fun p c' => (M.par p c').1.2 :=
      isScSmooth_contDiff_comp (P := ∀ c', (𝓕'.S.G c').Param) (P' := ∀ c', (𝓕'.S.G c').𝔡.E) hd₂ (IsScSmooth.of_subset hd₂ (fun p hp => T.sub (o3 hp.1.1)) M.isScSmooth_par) (g := fun a c' => (a c').2)
        (contDiff_pi.2 fun c' => contDiff_snd.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun c' => (𝓕'.S.G c').Param) c').contDiff)
    exact h1.scPair hd₂ h2
  · obtain ⟨x, hJ, h1, h2, h3⟩ := hga c y' hI h0
    exact ⟨x, hJ, h1, h2, fun p hp => by rw [hθ]; exact (h3 p hp.1).add_int _⟩
  · obtain ⟨c1, c2, c3, -⟩ := key p hp.1 hr
    have hmp := hm p hp hr
    refine ⟨tau_mem hmp, tau_tau hmp, c2, fun _ => rfl, fun c y' => ?_, fun k hk q hq hqp => ?_⟩
    · exact (glPar_tau hβ' _).trans ((glPar_translG l _ _).trans ((hyg p _).trans (c3 c y')))
    · have h1 : gluePar (f p).1 = gluePar (y p) := (gluePar_tau hβ').trans (gluePar_translG l _)
      rw [h1] at hq
      exact (glueAt_tau hβ' hk hmp ((gluePar_translG l (y p)).symm ▸ hq) hqp).trans ((glueAt_translG hk l _ q).trans (hyv p hp.1 hr k hk q hq hqp))

end MovedPoints

end BuildingFamily

end SFT
