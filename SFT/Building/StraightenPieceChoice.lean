import SFT.Building.StraightenPieceDepth

/-!
# The parameters of a piece, chosen for all depths

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13, and Section 17.

`B` is a building with a uniformizing family `𝓕` of its domain, `C'` a building without interface pairs which lies in `B` by an embedding `e`, `𝓕'` a family of the domain of `C'` whose discs are those of `𝓕` in the embedding, and
`λ` a linear map between the parameters of the deformations.

* `pieceDef`, `PieceMapAt`: the member `q(z)` of `𝓕'` for the depth `ℓ`: `r = 0`, the gluing parameters `b(z)`, the deformation `λ(v'(z))`, and the map `pieceVal`.
* `exists_pieceMapAt`: these members exist for all large `ℓ`, and at the centre they are near the centre of `𝓕'`.
* **`exists_pieceChoice`**: a choice `Q_ℓ` for all `ℓ`, such that `Q_ℓ` is near the centre for large `ℓ`, and such that on every compact part of the core the values of `Q_ℓ(τ, p)` are those of the family, for `τ` and `p` in neighbourhoods which do not depend on `ℓ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glLength glTwist)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem

/-- Families of sc-smooth maps into finitely many finite-dimensional spaces. -/
theorem isScSmooth_piDep_const {Z : ScBanach} {U : Set (Z 0)} (hU : IsScDomain Z U) {κ : Type} [Fintype κ] {V : κ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
    {f : Z 0 → ∀ i, V i} (hf : ∀ i, IsScSmooth (E := Z) (F := ScBanach.const (V i)) U fun p => f p i) : IsScSmooth (E := Z) (F := ScBanach.const (∀ i, V i)) U f := by
  classical
  let S : ∀ i, V i →L[ℝ] (∀ i, V i) := fun i => ContinuousLinearMap.single ℝ V i
  have h1 : f = fun x => ∑ i, S i (f x i) := funext fun x => (Finset.univ_sum_single (f x)).symm
  rw [h1]
  exact IsScSmooth.finsetSum (F := ScBanach.const (∀ i, V i)) hU Finset.univ fun i _ =>
    isScSmooth_contDiffOn_comp hU (hf i) isOpen_univ (S i).contDiff.contDiffOn fun _ _ => mem_univ _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}
  {𝓕 : BuildingFamily B P F₀} {L : BaseLoops B N} {β β' : ℝ → ℝ} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (Y c) (Λ × (𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ}
  {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {C' : BuildingData H (NodedSurface.sigma Y')} {P' F₀' : Set (NodedSurface.sigma Y').S} {𝓕' : BuildingFamily C' P' F₀'} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}
  (S : ∀ c, VaryGluing (𝓕.T.F c) (D c) τ₀) {A : ∀ c, Set (Y c).nodes} (lam : 𝓕.DefPar →L[ℝ] 𝓕'.DefPar)
  {C : StdChoice E Q} (G : ∀ P : orbits H, StdLoop C P.1) (Θ : RN N → RN C.N) (Γf Γf' : ∀ c, (Y c).S → DiscFamily (Λ × (𝓕.T.F c).𝔡.E) (OΛ c))

/-- The deformation `λ(v'(z))` of the piece. -/
def pieceDef (z : Λ × (𝓕.PSp N hB) 0) : 𝓕'.DefPar := lam fun c => (S c).v (splitPar 𝓕 c z)

theorem pieceDef_center (v₀ : (ZSp δ hB N) 0) : pieceDef S lam (τ₀, 𝓕.pZero N hB v₀) = 0 := by
  have h : (fun c => (S c).v (splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀))) = 0 := funext fun c => by
    rw [show splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀) = (τ₀, 0) from Prod.ext rfl (𝓕.famPar_zero v₀ c)]; exact (parO_center_mem (S c)).2
  exact (congrArg lam h).trans (map_zero lam)

theorem nodeB_center [IsEmpty (IfacePair C')] {k₁ : ℕ} {δ₁ : OrbitsStar H → ℝ} (hC : C'.IsBuilding k₁ δ₁) (hR : C'.IsRestr B e) (v₀ : (ZSp δ hB N) 0) :
    nodeB S e (τ₀, 𝓕.pZero N hB v₀) = (0 : FloorNode C' → ℂ) := funext fun k => by
  obtain ⟨c, x, h1, -, -⟩ := exists_nodeImage hC hR k
  rw [nodeB_eq S _ k h1, show splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀) = (τ₀, 0) from Prod.ext rfl (𝓕.famPar_zero v₀ c)]
  exact ((S c).b_eq_zero_iff.self_of_nhds _).2 rfl

/-- The deformations are sc-smooth near the centre, and the parameters `(τ, v')` lie in given neighbourhoods. -/
theorem exists_isScSmooth_pieceDef (v₀ : (ZSp δ hB N) 0) {W₀ : ∀ c, Set (Λ × (𝓕.T.F c).𝔡.E)} (hW₀ : ∀ c, W₀ c ∈ 𝓝 (τ₀, 0)) :
    ∃ O : Set (Λ × (𝓕.PSp N hB) 0), IsOpen O ∧ (τ₀, 𝓕.pZero N hB v₀) ∈ O ∧ (∀ z ∈ O, ∀ c, (z.1, (S c).v (splitPar 𝓕 c z)) ∈ W₀ c) ∧
      IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const 𝓕'.DefPar) O (pieceDef S lam) := by
  have one : ∀ c, ∃ O : Set (Λ × (𝓕.PSp N hB) 0), IsOpen O ∧ (τ₀, 𝓕.pZero N hB v₀) ∈ O ∧ (∀ z ∈ O, (z.1, (S c).v (splitPar 𝓕 c z)) ∈ W₀ c) ∧
      IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const (𝓕.T.F c).𝔡.E) O fun z => (S c).v (splitPar 𝓕 c z) := fun c => by
    have e0 : splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀) = (τ₀, 0) := Prod.ext rfl (𝓕.famPar_zero v₀ c)
    have hsm : ∀ᶠ y in 𝓝 (τ₀, (0 : (𝓕.T.F c).Param)), ContDiffAt ℝ ∞ (S c).v y := by
      filter_upwards [(S c).smooth] with y hy
      exact contDiff_snd.contDiffAt.comp y hy
    have hmem : ∀ᶠ y in 𝓝 (τ₀, (0 : (𝓕.T.F c).Param)), (y.1, (S c).v y) ∈ W₀ c := by
      have h1 : ContinuousAt (fun y : Λ × (𝓕.T.F c).Param => (y.1, (S c).v y)) (τ₀, 0) := continuousAt_fst.prodMk hsm.self_of_nhds.continuousAt
      exact h1.eventually_mem (by rw [(parO_center_mem (S c)).2]; exact hW₀ c)
    obtain ⟨U, hUs, hU, hU₀⟩ := _root_.mem_nhds_iff.1 (hsm.and hmem)
    have cs := (continuousAt_splitPar (Λ := Λ) (c := c) (τ₀ := τ₀) (center_glueReg (𝓕 := 𝓕) v₀).mem).tendsto
    rw [e0] at cs
    have hg : ∀ᶠ z : Λ × (𝓕.PSp N hB) 0 in 𝓝 (τ₀, 𝓕.pZero N hB v₀), GlueReg z.2.1 := ((continuous_fst.comp continuous_snd).tendsto (τ₀, 𝓕.pZero N hB v₀)).eventually (center_glueReg v₀).eventually
    obtain ⟨O, hOs, hO, hO₀⟩ := _root_.mem_nhds_iff.1 (hg.and (cs.eventually (hU.mem_nhds hU₀)))
    have hd := isScDomain_open (X := 𝓕.TSp Λ N hB) hO
    exact ⟨O, hO, hO₀, fun z hz => (hUs (hOs hz).2).2, isScSmooth_contDiffOn_comp hd (isScSmooth_splitPar hO fun z hz => (hOs hz).1) hU (g := (S c).v) (fun y hy => (hUs hy).1.contDiffWithinAt) fun z hz => (hOs hz).2⟩
  choose O h1 h2 h3 h4 using one
  have hO : IsOpen (⋂ k, O k) := isOpen_iInter_of_finite h1
  have hd := isScDomain_open (X := 𝓕.TSp Λ N hB) hO
  have hv : IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const 𝓕.DefPar) (⋂ k, O k) fun z c => (S c).v (splitPar 𝓕 c z) :=
    isScSmooth_piDep_const (V := fun c => (𝓕.S.G c).𝔡.E) hd fun k => IsScSmooth.of_subset hd (iInter_subset _ k) (h4 k)
  exact ⟨_, hO, mem_iInter.2 h2, fun z hz k => h3 k z (mem_iInter.1 hz k), isScSmooth_contDiff_comp (P := 𝓕.DefPar) hd hv (g := fun v : 𝓕.DefPar => lam v) lam.contDiff⟩

variable (L β A) in
/-- **The members of the family of the piece for the depth `ℓ`**, on the open set `O`. -/
structure PieceMapAt (hC : C'.IsBuilding 3 (δ.δ 0).δ) (L' : BaseLoops C' N) (β' : ℝ → ℝ) (W₀ : ∀ c, Set (Λ × (𝓕.T.F c).𝔡.E)) (ℓ : ℝ) (O : Set (Λ × (𝓕.PSp N hB) 0)) (q : Λ × (𝓕.PSp N hB) 0 → (𝓕'.PSp N hC) 0) : Prop where
  isOpen : IsOpen O
  smooth : IsScSmooth (E := 𝓕.TSp Λ N hB) (F := 𝓕'.PSp N hC) O q
  r : ∀ z ∈ O, (q z).1.1 = 0
  a : ∀ z ∈ O, (q z).1.2.1 = nodeB S e z
  v : ∀ z ∈ O, (q z).2 = pieceDef S lam z
  dom : ∀ z ∈ O, (q z).1 ∈ glueDom hC
  mem : ∀ z ∈ O, ∀ c, (z.1, (S c).v (splitPar 𝓕 c z)) ∈ W₀ c
  /-- the map on the discs of the free punctures, where it is straightened -/
  free : ∀ z ∈ O, ∀ y : FreePunct C', ∀ p : ℝ × ℝ, 0 ≤ p.1 → mapOf δ 𝓕'.𝔅 L' hC (q z).1.2.2 ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart y.1) p) = pieceVal L β S A G Θ Γf Γf' 𝓕'.𝔅 e ℓ z ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart y.1) p)
  /-- the glued map -/
  glue : ∀ z ∈ O, ∀ (k : ∀ c, AlmostComplexStructure E2 (Y' c).S) (hk : ∀ c, (𝓕'.𝔅.𝒟 c).AgreesOn (k c)), ∀ y ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar (q z).1), y ∉ C'.punct → glueAt β' 𝓕'.𝔅 L' hk (q z).1 y = pieceVal L β S A G Θ Γf Γf' 𝓕'.𝔅 e ℓ z y
  /-- the map on the part `{s ≤ ℓ}` of the core -/
  core : ∀ z ∈ O, ∀ y ∈ coreSet hC 𝓕'.𝔅 ∅ ℓ, mapOf δ 𝓕'.𝔅 L' hC (q z).1.2.2 y = pieceVal L β S A G Θ Γf Γf' 𝓕'.𝔅 e ℓ z y

variable {v₀ : (ZSp δ hB N) 0}

/-- **The members exist for all large `ℓ`.** -/
theorem exists_pieceMapAt [T2Space Q] [CompactSpace Q] [IsEmpty (IfacePair C')] (hC : C'.IsBuilding 3 (δ.δ 0).δ) (hR : C'.IsRestr B e) (hD : DiscRestr 𝓕'.𝔅 𝓕.𝔅 e) {L' : BaseLoops C' N} (hL : LoopRestr L' L e)
    (hA : ∀ c, ∀ x : nodalPts (Y c), nodeOf x ∈ A c → ∀ w ∈ OΛ c, ∀ z, ((D c).Γ x).G (w, z) = z) (hAn : ∀ (k : FloorNode C') c (x : nodalPts (Y c)), e (nodeL k) = ⟨c, x.1⟩ → nodeOf x ∈ A c)
    (hβ : IsCutoff β) (hβ' : IsCutoff β') (h₀ : IsCenter 𝓕.𝔅 L v₀) (hΘs : ContDiff ℝ ∞ Θ) (hΘ : ∀ q, Θ (L.emb q) = C.emb q) (hOΛ : ∀ c, IsOpen (OΛ c))
    (hΓ : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z)
    {v₁ : (ZSp δ hC N) 0} (h₁ : IsCenter 𝓕'.𝔅 L' v₁) {W₀ : ∀ c, Set (Λ × (𝓕.T.F c).𝔡.E)} (hW₀ : ∀ c, W₀ c ∈ 𝓝 (τ₀, 0)) {U : Set ((𝓕'.PSp N hC) 0)} (hU : U ∈ 𝓝 (𝓕'.pZero N hC v₁)) :
    ∀ᶠ ℓ : ℝ in atTop, ∃ (O : Set (Λ × (𝓕.PSp N hB) 0)) (q : Λ × (𝓕.PSp N hB) 0 → (𝓕'.PSp N hC) 0), PieceMapAt L β S (A := A) lam G Θ Γf Γf' (e := e) hC L' β' W₀ ℓ O q ∧ (τ₀, 𝓕.pZero N hB v₀) ∈ O ∧ q (τ₀, 𝓕.pZero N hB v₀) ∈ U := by
  let ι : (ZSp δ hC N) 0 → (𝓕'.PSp N hC) 0 := fun v => (((0 : Fin C'.top → ℝ), (0 : FloorNode C' → ℂ), v), 0)
  have hι : Continuous ι := (continuous_const.prodMk (continuous_const.prodMk continuous_id)).prodMk continuous_const
  have hW : ι ⁻¹' U ∈ 𝓝 v₁ := hι.continuousAt.preimage_mem_nhds hU
  obtain ⟨O₁, g1, g2, g3, g4⟩ := exists_isScSmooth_pieceDef (𝓕' := 𝓕') S lam v₀ hW₀
  filter_upwards [exists_pieceMap S G Θ Γf Γf' hC hR hD hL hA hAn hβ hβ' h₀ hΘs hΘ hOΛ hΓ h₁ hW, eventually_ge_atTop 0] with ℓ ⟨O, hO, hO₀, V, hV, hVW, hb, key⟩ hℓ0
  let q : Λ × (𝓕.PSp N hB) 0 → (𝓕'.PSp N hC) 0 := fun z => (((0 : Fin C'.top → ℝ), nodeB S e z, V z), pieceDef S lam z)
  have hO2 : IsOpen (O ∩ O₁) := hO.inter g1
  have hd := isScDomain_open (X := 𝓕.TSp Λ N hB) hO2
  have hq : IsScSmooth (E := 𝓕.TSp Λ N hB) (F := 𝓕'.PSp N hC) (O ∩ O₁) q :=
    IsScSmooth.scPair hd (IsScSmooth.scPair hd (isScSmooth_const_val hd (0 : Fin C'.top → ℝ)) (IsScSmooth.scPair hd (IsScSmooth.of_subset hd inter_subset_left hb) (IsScSmooth.of_subset hd inter_subset_left hV))) (IsScSmooth.of_subset hd inter_subset_right g4)
  have hq₀ : q (τ₀, 𝓕.pZero N hB v₀) = ι (V (τ₀, 𝓕.pZero N hB v₀)) := by
    change (((0 : Fin C'.top → ℝ), nodeB S e (τ₀, 𝓕.pZero N hB v₀), _), pieceDef S lam (τ₀, 𝓕.pZero N hB v₀)) = _
    rw [nodeB_center S hC hR v₀, pieceDef_center]
  have hqc : ContinuousAt q (τ₀, 𝓕.pZero N hB v₀) := (continuousOn_of_isScSmooth hq).continuousAt (hO2.mem_nhds ⟨hO₀, g2⟩)
  have hvis := eventually_visible 𝓕'.𝔅 L' hβ' (x := fun z => (q z).1) (z₀ := (τ₀, 𝓕.pZero N hB v₀)) (v₀ := V (τ₀, 𝓕.pZero N hB v₀)) (continuous_fst.continuousAt.comp hqc) (congrArg Prod.fst hq₀)
    (isCompact_coreSet (hB := hC) 𝓕'.𝔅 hℓ0) fun q hq => coreSet_notMem hq
  obtain ⟨O₂, k1, k2, k3⟩ := _root_.mem_nhds_iff.1 hvis
  have hO3 : IsOpen ((O ∩ O₁) ∩ O₂) := hO2.inter k2
  refine ⟨(O ∩ O₁) ∩ O₂, q, ⟨hO3, IsScSmooth.of_subset (isScDomain_open (X := 𝓕.TSp Λ N hB) hO3) inter_subset_left hq, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun z hz => (key z hz.1.1).1, fun z hz => g3 z hz.1.2,
    fun z hz => (key z hz.1.1).2.2.1, fun z hz => (key z hz.1.1).2.2.2, fun z hz y hy => ?_⟩, ⟨⟨hO₀, g2⟩, k3⟩, ?_⟩
  · have hk : ∀ c, (𝓕'.𝔅.𝒟 c).AgreesOn (Y' c).j := fun _ => SmallDiskStructure.agreesOn_j
    obtain ⟨a1, a2⟩ := k1 hz.2 y hy
    refine Eq.trans ?_ ((a2 _ hk).symm.trans ((key z hz.1.1).2.2.2 _ hk y a1 fun h => coreSet_notMem hy (Or.inl h)))
    exact Prod.ext (by change _ = _ + gluedShift (0 : Fin C'.top → ℝ) _; rw [gluedShift_zero_fun, Pi.zero_apply, add_zero]) rfl
  · rw [hq₀]; exact hVW

/-- **The choice of the members for all depths.** `near`: for large `ℓ` they are near the centre. `core`: on every compact part `K` of the core there are neighbourhoods of `τ₀` and of the centre, which do not depend on `ℓ`, on which the parameters and the values on `K` are the given ones, for all large `ℓ`. -/
theorem exists_pieceChoice [T2Space Q] [CompactSpace Q] [IsEmpty (IfacePair C')] (hC : C'.IsBuilding 3 (δ.δ 0).δ) (hR : C'.IsRestr B e) (hD : DiscRestr 𝓕'.𝔅 𝓕.𝔅 e) {L' : BaseLoops C' N} (hL : LoopRestr L' L e)
    (hA : ∀ c, ∀ x : nodalPts (Y c), nodeOf x ∈ A c → ∀ w ∈ OΛ c, ∀ z, ((D c).Γ x).G (w, z) = z) (hAn : ∀ (k : FloorNode C') c (x : nodalPts (Y c)), e (nodeL k) = ⟨c, x.1⟩ → nodeOf x ∈ A c)
    (hβ : IsCutoff β) (hβ' : IsCutoff β') (h₀ : IsCenter 𝓕.𝔅 L v₀) (hΘs : ContDiff ℝ ∞ Θ) (hΘ : ∀ q, Θ (L.emb q) = C.emb q) (hOΛ : ∀ c, IsOpen (OΛ c))
    (hΓ : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z)
    {v₁ : (ZSp δ hC N) 0} (h₁ : IsCenter 𝓕'.𝔅 L' v₁) :
    ∃ (W₀ : ∀ c, Set (Λ × (𝓕.T.F c).𝔡.E)) (Q₀ : ℝ → Λ × (𝓕.PSp N hB) 0 → (𝓕'.PSp N hC) 0), (∀ c, W₀ c ∈ 𝓝 (τ₀, 0) ∧ W₀ c ⊆ OΛ c) ∧
      (∀ U ∈ 𝓝 (𝓕'.pZero N hC v₁), ∀ᶠ ℓ : ℝ in atTop, ∀ᶠ z in 𝓝 (τ₀, 𝓕.pZero N hB v₀), Q₀ ℓ z ∈ U) ∧
      (∀ᶠ ℓ : ℝ in atTop, ∃ O, (τ₀, 𝓕.pZero N hB v₀) ∈ O ∧ PieceMapAt L β S (A := A) lam G Θ Γf Γf' (e := e) hC L' β' W₀ ℓ O (Q₀ ℓ)) ∧
      ∀ K : Set (NodedSurface.sigma Y').S, IsCompact K → (∀ q ∈ K, q ∉ C'.punct ∪ (NodedSurface.sigma Y').nodalPts) → ∃ T ∈ 𝓝 τ₀, ∃ M ∈ 𝓝 (𝓕.pZero N hB v₀), ∀ᶠ ℓ : ℝ in atTop, ∀ τ ∈ T, ∀ p ∈ M,
        (Q₀ ℓ (τ, p)).1.1 = 0 ∧ (Q₀ ℓ (τ, p)).1.2.1 = nodeB S e (τ, p) ∧ (Q₀ ℓ (τ, p)).2 = pieceDef S lam (τ, p) ∧ (∀ c, (τ, (S c).v (splitPar 𝓕 c (τ, p))) ∈ W₀ c) ∧
          ∀ y ∈ K, mapOf δ 𝓕'.𝔅 L' hC (Q₀ ℓ (τ, p)).1.2.2 y = mixVal L β S A (C := C) Θ 𝓕'.𝔅 e (τ, p) y := by
  classical
  set z₀ : Λ × (𝓕.PSp N hB) 0 := (τ₀, 𝓕.pZero N hB v₀) with hz₀
  have hmem : ∀ c, OΛ c ∈ 𝓝 (τ₀, (0 : (𝓕.T.F c).𝔡.E)) := fun c => (hOΛ c).mem_nhds (by have h := parO_center_mem (S c); rw [h.2] at h; exact h.1)
  have hW : ∀ c, ∃ W ∈ 𝓝 (τ₀, (0 : (𝓕.T.F c).𝔡.E)), W ⊆ OΛ c ∧ IsCompact W := fun c => local_compact_nhds (hmem c)
  choose W₀ hW₀ hWO hWc using hW
  obtain ⟨U, hU⟩ := (𝓝 (𝓕'.pZero N hC v₁)).exists_antitone_basis
  let R : ℕ → ℝ → Set (Λ × (𝓕.PSp N hB) 0) → (Λ × (𝓕.PSp N hB) 0 → (𝓕'.PSp N hC) 0) → Prop := fun n ℓ O q => PieceMapAt L β S (A := A) lam G Θ Γf Γf' (e := e) hC L' β' W₀ ℓ O q ∧ z₀ ∈ O ∧ q z₀ ∈ U n
  have hR' : ∀ n, ∀ᶠ ℓ : ℝ in atTop, ∃ O q, R n ℓ O q := fun n => exists_pieceMapAt S lam G Θ Γf Γf' hC hR hD hL hA hAn hβ hβ' h₀ hΘs hΘ hOΛ hΓ h₁ hW₀ (hU.1.mem_of_mem trivial)
  -- the best index for each depth
  let nn : ℝ → ℕ := fun ℓ => Nat.findGreatest (fun n => ∃ O q, R n ℓ O q) ⌊ℓ⌋₊
  have hch : ∀ ℓ : ℝ, ∃ (O : Set (Λ × (𝓕.PSp N hB) 0)) (q : Λ × (𝓕.PSp N hB) 0 → (𝓕'.PSp N hC) 0), (∃ O q, R 0 ℓ O q) → R (nn ℓ) ℓ O q := fun ℓ => by
    by_cases h : ∃ O q, R 0 ℓ O q
    · obtain ⟨O, q, h1⟩ := Nat.findGreatest_spec (P := fun n => ∃ O q, R n ℓ O q) (Nat.zero_le ⌊ℓ⌋₊) h
      exact ⟨O, q, fun _ => h1⟩
    · exact ⟨∅, fun _ => 0, fun h' => absurd h' h⟩
  choose O q hOq using hch
  let good : ℝ → Λ × (𝓕.PSp N hB) 0 → Prop := fun ℓ z => (∃ O q, R 0 ℓ O q) ∧ z ∈ O ℓ
  let jj : ℝ → Λ × (𝓕.PSp N hB) 0 → ℕ := fun ℓ z => Nat.findGreatest (fun j : ℕ => good j z) ⌊ℓ⌋₊
  let Q₀ : ℝ → Λ × (𝓕.PSp N hB) 0 → (𝓕'.PSp N hC) 0 := fun ℓ z => if good ℓ z then q ℓ z else q (jj ℓ z) z
  have hQ : ∀ ℓ, (∃ O q, R 0 ℓ O q) → EqOn (q ℓ) (Q₀ ℓ) (O ℓ) := fun ℓ h z hz => (if_pos (show good ℓ z from ⟨h, hz⟩)).symm
  refine ⟨W₀, Q₀, fun c => ⟨hW₀ c, hWO c⟩, fun U₁ hU₁ => ?_, ?_, fun K hK hKn => ?_⟩
  · obtain ⟨m, -, hm⟩ := hU.1.mem_iff.1 (interior_mem_nhds.2 hU₁)
    filter_upwards [hR' 0, hR' m, eventually_ge_atTop (m : ℝ)] with ℓ h0 h1 h2
    have h3 : m ≤ nn ℓ := Nat.le_findGreatest (Nat.le_floor h2) h1
    obtain ⟨a1, a2, a3⟩ := hOq ℓ h0
    have hc : ContinuousAt (q ℓ) z₀ := (continuousOn_of_isScSmooth a1.smooth).continuousAt (a1.isOpen.mem_nhds a2)
    filter_upwards [a1.isOpen.mem_nhds a2, hc.eventually (isOpen_interior.mem_nhds (hm (hU.2 h3 a3)))] with z b1 b2
    rw [← hQ ℓ h0 b1]; exact interior_subset b2
  · filter_upwards [hR' 0] with ℓ h0
    obtain ⟨a1, a2, a3⟩ := hOq ℓ h0
    have h1 := hQ ℓ h0
    exact ⟨O ℓ, a2, { a1 with
      smooth := a1.smooth.congr (isScDomain_open (X := 𝓕.TSp Λ N hB) a1.isOpen) h1
      r := fun z hz => by rw [← h1 hz]; exact a1.r z hz
      a := fun z hz => by rw [← h1 hz]; exact a1.a z hz
      v := fun z hz => by rw [← h1 hz]; exact a1.v z hz
      dom := fun z hz => by rw [← h1 hz]; exact a1.dom z hz
      free := fun z hz => by rw [← h1 hz]; exact a1.free z hz
      glue := fun z hz => by rw [← h1 hz]; exact a1.glue z hz
      core := fun z hz => by rw [← h1 hz]; exact a1.core z hz }⟩
  · obtain ⟨M₁, hM₁⟩ := exists_coreSet (hB := hC) 𝓕'.𝔅 hK hKn
    obtain ⟨ℓ₁, hℓ₁⟩ := exists_pieceVal_eq (L := L) (β := β) (A := A) S G Θ Γf Γf' hC hR hD hΓ hWc hWO hK hKn
    obtain ⟨ℓ₂, hℓ₂⟩ := eventually_atTop.1 (hR' 0)
    obtain ⟨j₀, hj₀⟩ := exists_nat_ge (max M₁ (max ℓ₁ ℓ₂))
    have g1 : M₁ ≤ j₀ := (le_max_left _ _).trans hj₀
    have g2 : ℓ₁ ≤ j₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hj₀
    have g3 : ℓ₂ ≤ j₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hj₀
    -- the values for one depth
    have one : ∀ ℓ : ℝ, (j₀ : ℝ) ≤ ℓ → ∀ z, good ℓ z → (q ℓ z).1.1 = 0 ∧ (q ℓ z).1.2.1 = nodeB S e z ∧ (q ℓ z).2 = pieceDef S lam z ∧ (∀ c, (z.1, (S c).v (splitPar 𝓕 c z)) ∈ W₀ c) ∧
        ∀ y ∈ K, mapOf δ 𝓕'.𝔅 L' hC (q ℓ z).1.2.2 y = mixVal L β S A (C := C) Θ 𝓕'.𝔅 e z y := fun ℓ hℓ z hz => by
      obtain ⟨a1, a2, a3⟩ := hOq ℓ hz.1
      exact ⟨a1.r z hz.2, a1.a z hz.2, a1.v z hz.2, a1.mem z hz.2, fun y hy => (a1.core z hz.2 y (hM₁ ℓ (g1.trans hℓ) hy)).trans (hℓ₁ ℓ (g2.trans hℓ) z (a1.mem z hz.2) y hy)⟩
    obtain ⟨a1, a2, -⟩ := hOq j₀ (hℓ₂ _ g3)
    obtain ⟨T, hT, M, hM, hTM⟩ := mem_nhds_prod_iff.1 (a1.isOpen.mem_nhds a2)
    refine ⟨T, hT, M, hM, (eventually_ge_atTop (j₀ : ℝ)).mono fun ℓ hℓ τ hτ p hp => ?_⟩
    have hg : good j₀ (τ, p) := ⟨hℓ₂ _ g3, hTM ⟨hτ, hp⟩⟩
    by_cases h : good ℓ (τ, p)
    · rw [show Q₀ ℓ (τ, p) = q ℓ (τ, p) from if_pos h]; exact one ℓ hℓ _ h
    · rw [show Q₀ ℓ (τ, p) = q (jj ℓ (τ, p)) (τ, p) from if_neg h]
      have h1 : j₀ ≤ ⌊ℓ⌋₊ := Nat.le_floor hℓ
      exact one _ (Nat.cast_le.2 (Nat.le_findGreatest (P := fun j : ℕ => good j (τ, p)) h1 hg)) _ (Nat.findGreatest_spec (P := fun j : ℕ => good j (τ, p)) h1 hg)

end SFT
