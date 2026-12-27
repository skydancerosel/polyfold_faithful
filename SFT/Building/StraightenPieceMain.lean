import SFT.Building.StraightenPieceMap
import SFT.Building.StraightenNearPiece
import SFT.Building.GluedCenter

/-!
# The parameters of a piece are sc-smooth

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13, and Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6.

`B` is a building with a uniformizing family `𝓕` of its domain, `C'` a building without interface pairs which lies in `B` by an embedding `e`, with discs `𝔅'` which are those of `𝓕` in the embedding.

* `nodeB`: the gluing parameters `b_x(y)` at the nodes of `C'`; `pieceVal`: the map of the piece, `u_z ∘ e` off the discs of the free punctures and `ρ_ℓ(u_z)` on these discs.
* **`exists_pieceMap`**: for all large `ℓ` there are sc-smooth `V(τ, p)`, defined near `(τ₀, centre)`, also at `r = 0`, and near the centre of `C'` at `(τ₀, centre)`, such that `pieceVal` is the glued map of `(0, b(y), V(τ, p))`.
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

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}
  {𝓕 : BuildingFamily B P F₀} {L : BaseLoops B N} {β β' : ℝ → ℝ} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (Y c) (Λ × (𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ}
  {I' : Type} [Finite I'] {Y' : I' → NodalSurface 0} {C' : BuildingData H (NodedSurface.sigma Y')} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}

open Classical in
/-- **The gluing parameter `b_x(y)`** at the node of `B` which corresponds to a node of `C'`. -/
def nodeB (S : ∀ c, VaryGluing (𝓕.T.F c) (D c) τ₀) (e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (z : Λ × (𝓕.PSp N hB) 0) (k : FloorNode C') : ℂ :=
  if h : (e (nodeL k)).2 ∈ nodalPts (Y (e (nodeL k)).1) then (S (e (nodeL k)).1).b (splitPar 𝓕 (e (nodeL k)).1 z) (nodeOf ⟨(e (nodeL k)).2, h⟩) else 0

variable (S : ∀ c, VaryGluing (𝓕.T.F c) (D c) τ₀) {A : ∀ c, Set (Y c).nodes} {v₀ : (ZSp δ hB N) 0}
  {C : StdChoice E Q} (G : ∀ P : orbits H, StdLoop C P.1) (Θ : RN N → RN C.N) (Γf Γf' : ∀ c, (Y c).S → DiscFamily (Λ × (𝓕.T.F c).𝔡.E) (OΛ c))

variable (L β A) in
/-- **The map of the piece**: `u_z ∘ e` off the discs of the free punctures of `C'`, and the straightened map on these discs. -/
def pieceVal (𝔅' : BuildingDisks C') (e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (ℓ : ℝ) (z : Λ × (𝓕.PSp N hB) 0) : (NodedSurface.sigma Y').S → Tgt N :=
  freeCorr 𝔅' (fun q => sumVal L β S A z (e q)) fun y ζ => strVal L β S G Θ Γf Γf' ℓ z (e y.1) ζ

/-- The two points of a node of `C'` in the surface of `B`. -/
theorem exists_nodeImage {k₁ : ℕ} {δ₁ : OrbitsStar H → ℝ} (hC : C'.IsBuilding k₁ δ₁) (hR : C'.IsRestr B e) (k : FloorNode C') : ∃ (c : I) (x : nodalPts (Y c)), e (nodeL k) = ⟨c, x.1⟩ ∧ e (nodeR k) = ⟨c, (partner x).1⟩ ∧ (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∉ B.punct := by
  have h1 := nodeL_notMem k
  obtain ⟨c, x, h2, h3⟩ := mem_nodes_sigma.1 (hR.node _ _ ⟨node_mem k, (notMem_punct_of_node hC (node_mem k) h1).2⟩).1
  exact ⟨c, x, h2, h3, fun h4 => h1 ((hR.punct _).1 (h2 ▸ h4))⟩

theorem nodeB_eq (S : ∀ c, VaryGluing (𝓕.T.F c) (D c) τ₀) (z : Λ × (𝓕.PSp N hB) 0) (k : FloorNode C') {c : I} {x : nodalPts (Y c)} (h : e (nodeL k) = ⟨c, x.1⟩) : nodeB S e z k = (S c).b (splitPar 𝓕 c z) (nodeOf x) := by
  have key : ∀ y : (NodedSurface.sigma Y).S, y = ⟨c, x.1⟩ → ∀ h : y.2 ∈ nodalPts (Y y.1), (S y.1).b (splitPar 𝓕 y.1 z) (nodeOf ⟨y.2, h⟩) = (S c).b (splitPar 𝓕 c z) (nodeOf x) := by
    rintro _ rfl h; rfl
  have h1 : (e (nodeL k)).2 ∈ nodalPts (Y (e (nodeL k)).1) := by rw [h]; exact x.2
  rw [nodeB, dif_pos h1]
  exact key _ h h1

/-- The maps `u_z` on the discs of the nodal points. -/
theorem sumVal_disc (hB : B.IsBuilding 3 (δ.δ 0).δ) (z : Λ × (𝓕.PSp N hB) 0) {c : I} (x : nodalPts (Y c)) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    sumVal L β S A z ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart ⟨c, x.1⟩) p) = partVal L β (S c) (A c) (flo hB ⟨c, x.1⟩) z ((𝓕.T.F c).𝒟.pt x (expPolar p)) := by
  have hd : 𝓕.𝔅.𝒟 c = (𝓕.T.F c).𝒟 := 𝓕.discs c
  have h1 := polar_chart 𝓕.𝔅 x p hB
  have h2 := flo_pt 𝓕.𝔅 x (norm_expPolar_le hp) hB
  rw [hd] at h1 h2
  rw [h1]
  exact congrArg (fun i => partVal L β (S c) (A c) i z ((𝓕.T.F c).𝒟.pt x (expPolar p))) h2

/-- `b(y)` is sc-smooth near the centre, and `0` at the centre. -/
theorem exists_isScSmooth_nodeB {k₁ : ℕ} {δ₁ : OrbitsStar H → ℝ} (hC : C'.IsBuilding k₁ δ₁) (hR : C'.IsRestr B e) (v₀ : (ZSp δ hB N) 0) :
    ∃ O : Set (Λ × (𝓕.PSp N hB) 0), IsOpen O ∧ (τ₀, 𝓕.pZero N hB v₀) ∈ O ∧ (∀ z ∈ O, ∀ k, ‖nodeB (C' := C') S e z k‖ < 1 / 2) ∧ IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const (FloorNode C' → ℂ)) O (nodeB S e) := by
  have one : ∀ k : FloorNode C', ∃ O : Set (Λ × (𝓕.PSp N hB) 0), IsOpen O ∧ (τ₀, 𝓕.pZero N hB v₀) ∈ O ∧ (∀ z ∈ O, ‖nodeB S e z k‖ < 1 / 2) ∧ IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const ℂ) O fun z => nodeB S e z k := fun k => by
    obtain ⟨c, x, h1, -, -⟩ := exists_nodeImage hC hR k
    have e0 : splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀) = (τ₀, 0) := Prod.ext rfl (𝓕.famPar_zero v₀ c)
    have hb0 : (S c).b (τ₀, 0) (nodeOf x) = 0 := ((S c).b_eq_zero_iff.self_of_nhds _).2 rfl
    have hsm : ∀ᶠ y in 𝓝 (τ₀, (0 : (𝓕.T.F c).Param)), ContDiffAt ℝ ∞ (fun y => (S c).b y (nodeOf x)) y := by
      filter_upwards [(S c).smooth] with y hy
      exact ((contDiff_apply ℝ ℂ (nodeOf x)).comp contDiff_fst).contDiffAt.comp y (show ContDiffAt ℝ ∞ (fun y => ((S c).b y, (S c).v y)) y from hy)
    have hsmall : ∀ᶠ y in 𝓝 (τ₀, (0 : (𝓕.T.F c).Param)), ‖(S c).b y (nodeOf x)‖ < 1 / 2 := by
      refine hsm.self_of_nhds.continuousAt.norm.eventually (gt_mem_nhds ?_)
      simp only [hb0, norm_zero]; norm_num
    obtain ⟨U, hUs, hU, hU₀⟩ := _root_.mem_nhds_iff.1 (hsm.and hsmall)
    have cs := (continuousAt_splitPar (Λ := Λ) (c := c) (τ₀ := τ₀) (center_glueReg (𝓕 := 𝓕) v₀).mem).tendsto
    rw [e0] at cs
    have hg : ∀ᶠ z : Λ × (𝓕.PSp N hB) 0 in 𝓝 (τ₀, 𝓕.pZero N hB v₀), GlueReg z.2.1 := ((continuous_fst.comp continuous_snd).tendsto (τ₀, 𝓕.pZero N hB v₀)).eventually (center_glueReg v₀).eventually
    obtain ⟨O, hOs, hO, hO₀⟩ := _root_.mem_nhds_iff.1 (hg.and (cs.eventually (hU.mem_nhds hU₀)))
    have hd := isScDomain_open (X := 𝓕.TSp Λ N hB) hO
    refine ⟨O, hO, hO₀, fun z hz => by rw [nodeB_eq S z k h1]; exact (hUs (hOs hz).2).2, ?_⟩
    refine (isScSmooth_contDiffOn_comp hd (isScSmooth_splitPar hO fun z hz => (hOs hz).1) hU (g := fun y : Λ × (𝓕.T.F c).Param => (S c).b y (nodeOf x)) (fun y hy => (show ContDiffAt ℝ ∞ (fun y => (S c).b y (nodeOf x)) y from (hUs hy).1).contDiffWithinAt)
      fun z hz => (hOs hz).2).congr hd fun z _ => (nodeB_eq S z k h1).symm
  choose O h1 h2 h3 h4 using one
  have hO : IsOpen (⋂ k, O k) := isOpen_iInter_of_finite h1
  have hd := isScDomain_open (X := 𝓕.TSp Λ N hB) hO
  exact ⟨_, hO, mem_iInter.2 h2, fun z hz k => h3 k z (mem_iInter.1 hz k), isScSmooth_pi_const hd fun k => IsScSmooth.of_subset hd (iInter_subset _ k) (h4 k)⟩

/-- **The straightened maps at the centre** are the given map for `s ≤ 1`. -/
theorem strVal_base (hβ : IsCutoff β) (h₀ : IsCenter 𝓕.𝔅 L v₀) (hΘ : ∀ q, Θ (L.emb q) = C.emb q)
    (hΓ : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {y : (NodedSurface.sigma Y).S} (hy : y ∈ B.punct) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp1 : p.1 ≤ 1)
    (hn : (NodedSurface.sigma Y).polar (𝓕.𝔅.chart y) p ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts) :
    strVal L β S G Θ Γf Γf' ℓ (τ₀, 𝓕.pZero N hB v₀) y (expPolar p) = mapOf δ 𝓕.𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart y) p) := by
  classical
  obtain ⟨c, x⟩ := y
  have e0 : splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀) = (τ₀, 0) := Prod.ext rfl (𝓕.famPar_zero v₀ c)
  have hw : (τ₀, (S c).v (splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀))) ∈ OΛ c := by rw [e0]; exact (parO_center_mem (S c)).1
  have hr : radS 4 ≤ ‖expPolar p‖ := by
    rw [General.norm_expPolar', radS]; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have hG : endCoord D Γf c x (τ₀, (S c).v (splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀))) (expPolar p) = expPolar p := by
    unfold endCoord
    split_ifs
    exacts [(Γf c x).eq_self _ hw _ hr, ((D c).Γ ⟨x, ‹_›⟩).eq_self _ hw _ hr, rfl]
  obtain ⟨q, hq⟩ : ∃ q : (Y c).S, (⟨c, q⟩ : (NodedSurface.sigma Y).S) = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart ⟨c, x⟩) p ∧ flo hB (⟨c, x⟩ : (NodedSurface.sigma Y).S) = flo hB ⟨c, q⟩ := by
    by_cases h1 : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos
    · obtain ⟨-, h2, -, h3⟩ := freePt 𝓕 hB h1 hp
      exact ⟨_, h2, h3.symm⟩
    · have hx : x ∈ nodalPts (Y c) := by
        rcases hy with (h2 | ⟨z', h2⟩) | (h2 | ⟨z', h2⟩)
        exacts [absurd (Or.inr h2) h1, mem_nodalPts_sigma.1 h2.mem_nodalPts.1, absurd (Or.inl h2) h1, mem_nodalPts_sigma.1 h2.mem_nodalPts.2]
      exact ⟨_, (polar_chart 𝓕.𝔅 ⟨x, hx⟩ p hB).symm, (flo_pt 𝓕.𝔅 ⟨x, hx⟩ (norm_expPolar_le hp) hB).symm⟩
  rw [strVal_eq S G Θ Γf Γf' hB hΓ hy hw hp (by
    rw [hG, General.norm_expPolar']; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])) hq.1, splitVal_center (S c) hβ (hq.1 ▸ hn) hq.2, hq.1, h₀.1 _ fun h => hn (Or.inl h)]
  exact Prod.ext rfl (congrArg L.emb (by rw [hΘ, C.ret_emb]))

theorem mem_dom_gluePar_zero {𝔅' : BuildingDisks C'} {hC : C'.IsBuilding 3 (δ.δ 0).δ} (v : (ZSp δ hC N) 0) (q : (NodedSurface.sigma Y').S) :
    q ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar (((0 : Fin C'.top → ℝ), (0 : FloorNode C' → ℂ), v) : (GSp δ hC N) 0)) := by
  let _ := Fintype.ofFinite I'
  rw [gluePar_center]
  exact MultiDisks.core_subset_dom (𝒟 := 𝔅'.𝒟) (a := 0) fun _ hx => absurd rfl hx

/-- **The parameters of a piece are sc-smooth**, and at the centre near the element of the piece. -/
theorem exists_pieceMap [T2Space Q] [CompactSpace Q] [IsEmpty (IfacePair C')] (hC : C'.IsBuilding 3 (δ.δ 0).δ) (hR : C'.IsRestr B e) {𝔅' : BuildingDisks C'} (hD : DiscRestr 𝔅' 𝓕.𝔅 e) {L' : BaseLoops C' N} (hL : LoopRestr L' L e)
    (hA : ∀ c, ∀ x : nodalPts (Y c), nodeOf x ∈ A c → ∀ w ∈ OΛ c, ∀ z, ((D c).Γ x).G (w, z) = z) (hAn : ∀ (k : FloorNode C') c (x : nodalPts (Y c)), e (nodeL k) = ⟨c, x.1⟩ → nodeOf x ∈ A c)
    (hβ : IsCutoff β) (hβ' : IsCutoff β') (h₀ : IsCenter 𝓕.𝔅 L v₀) (hΘs : ContDiff ℝ ∞ Θ) (hΘ : ∀ q, Θ (L.emb q) = C.emb q) (hOΛ : ∀ c, IsOpen (OΛ c))
    (hΓ : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z)
    {v₁ : (ZSp δ hC N) 0} (h₁ : IsCenter 𝔅' L' v₁) {W : Set ((ZSp δ hC N) 0)} (hW : W ∈ 𝓝 v₁) :
    ∀ᶠ ℓ : ℝ in atTop, ∃ O : Set (Λ × (𝓕.PSp N hB) 0), IsOpen O ∧ (τ₀, 𝓕.pZero N hB v₀) ∈ O ∧ ∃ V : Λ × (𝓕.PSp N hB) 0 → (ZSp δ hC N) 0, IsScSmooth (E := 𝓕.TSp Λ N hB) O V ∧ V (τ₀, 𝓕.pZero N hB v₀) ∈ W ∧
      IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const (FloorNode C' → ℂ)) O (nodeB S e) ∧ ∀ z ∈ O,
      ((((0 : Fin C'.top → ℝ), nodeB S e z, V z) : (GSp δ hC N) 0) ∈ glueDom hC) ∧
      (∃ (P : NPar C') (hi : ∀ z : IfacePair C', (WeightedOrbit.sc (ifaceOrb δ L' hC z)) 0) (hn : FloorNode C' → (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0),
        IsAssembled 𝔅' L' hC (V z) (pieceVal L β S A G Θ Γf Γf' 𝔅' e ℓ z) P hi hn fun y => freeH 𝔅' L' hC y (V z)) ∧
      (∀ y : FreePunct C', ∀ p : ℝ × ℝ, 0 ≤ p.1 → mapOf δ 𝔅' L' hC (V z) ((NodedSurface.sigma Y').polar (𝔅'.chart y.1) p) = pieceVal L β S A G Θ Γf Γf' 𝔅' e ℓ z ((NodedSurface.sigma Y').polar (𝔅'.chart y.1) p)) ∧
      ∀ (k : ∀ c, AlmostComplexStructure E2 (Y' c).S) (hk : ∀ c, (𝔅'.𝒟 c).AgreesOn (k c)), ∀ q ∈ MultiDisks.dom 𝔅'.𝒟 (gluePar (((0 : Fin C'.top → ℝ), nodeB S e z, V z) : (GSp δ hC N) 0)), q ∉ C'.punct →
        glueAt β' 𝔅' L' hk (((0 : Fin C'.top → ℝ), nodeB S e z, V z) : (GSp δ hC N) 0) q = pieceVal L β S A G Θ Γf Γf' 𝔅' e ℓ z q := by
  classical
  let _ := Fintype.ofFinite I'
  let _ := hC.fintypeFree
  have hreg := center_glueReg (𝓕 := 𝓕) (hB := hB) v₀
  have hfam := center_famPar (𝓕 := 𝓕) (hB := hB) v₀
  have hz : ∀ c, 𝓕.famPar (𝓕.pZero N hB v₀) c = 0 := 𝓕.famPar_zero v₀
  have hdisc : ∀ y ∈ C'.punct ∪ (NodedSurface.sigma Y').nodalPts, ∀ p : ℝ × ℝ, 0 ≤ p.1 → e ((NodedSurface.sigma Y').polar (𝔅'.chart y) p) = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart (e y)) p := fun y hy p hp => hD y hy _ (expPolar_mem_ball hp)
  have hstd : ∀ (y : FreePunct C') (p : ℝ × ℝ) (k m : ℝ), stdEnd (loopR (L.emb ∘ L.γ (e y.1))) (endSgn B (e y.1) * perOf B (e y.1)) (endSgn B (e y.1) * covOf B (e y.1)) k m p = frStd L' y.1 (k, m) p := fun y p k m => by
    rw [frStd, hL.emb, hL.γ]
    obtain ⟨t1, t2⟩ := perOf_congr (hR.orbit y.1)
    have hs : e y.1 ∈ B.posAll ↔ y.1 ∈ C'.pos := (hR.posAll _).trans ⟨fun h => h.resolve_right fun ⟨z', h'⟩ => isEmptyElim (⟨(_, _), h'⟩ : IfacePair C'), Or.inl⟩
    by_cases h : y.1 ∈ C'.pos
    · rw [frPer, frCov, if_pos h, if_pos h, endSgn, if_pos (hs.2 h), t1, t2, Int.cast_one, one_mul, one_mul]
    · rw [frPer, frCov, if_neg h, if_neg h, endSgn, if_neg fun h' => h (hs.1 h'), t1, t2, Int.cast_neg, Int.cast_one, neg_one_mul, neg_one_mul]
  have hnp : ∀ (z : (NodedSurface.sigma Y).S) (x : nodalPts (Y z.1)), z.2 = x.1 → z ∈ (NodedSurface.sigma Y).nodalPts := by
    rintro ⟨c, q⟩ x h
    exact mem_nodalPts_sigma.2 ((show q = x.1 from h) ▸ x.2)
  -- the centre
  have cen : ∀ q ∉ C'.punct ∪ (NodedSurface.sigma Y').nodalPts, mapOf δ 𝓕.𝔅 L hB v₀ (e q) = mapOf δ 𝔅' L' hC v₁ q := fun q hq => by
    rw [h₀.1 _ fun h => hq (hR.of_mem_ends hB (Or.inl h)), h₁.1 _ fun h => hq (Or.inl h), hR.a, hR.u, hL.emb]
  have cen2 : ∀ q ∉ C'.punct ∪ (NodedSurface.sigma Y').nodalPts, sumVal L β S A (τ₀, 𝓕.pZero N hB v₀) (e q) = mapOf δ 𝔅' L' hC v₁ q := fun q hq => by
    have h1 : e q ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts := fun h => hq (hR.of_mem_ends hB h)
    rw [← cen q hq, sumVal, (eventually_partVal_eq (S (e q).1) (hA (e q).1) hreg.mem (hz (e q).1) (fun x h => h1 (Or.inr (hnp (e q) x h))) _).self_of_nhds]
    exact splitVal_center (q := (e q).2) (S (e q).1) hβ h1 rfl
  obtain ⟨W', hW', hWW⟩ := exists_nhds_of_free 𝔅' L' v₁ hW
  -- the ends
  have ends : ∀ y : FreePunct C', ∀ᶠ ℓ : ℝ in atTop, _ := fun y => exists_endData_near (L := L) S G Θ Γf Γf' (δ.wt_pos (C'.orbit y.1)) (δ.wt_mono (C'.orbit y.1)) (δ.wt_lt (C'.orbit y.1)) hβ h₀ hΘs hΘ hOΛ hΓ ((hR.punct y.1).2 y.mem_punct)
    (fun p hp => by
      rw [hstd, ← hdisc _ (Or.inl y.mem_punct) p hp, cen _ (polar_notMem_special 𝔅' (Or.inl y.mem_punct) hp)]
      exact mapOf_free 𝔅' L' hC y v₁ hp) (hW' y)
  filter_upwards [eventually_all.2 ends, eventually_ge_atTop 0] with ℓ hℓ hℓ0
  choose Oe hOe hOe₀ kk mm rr hkk hmm hrr hnear hend using hℓ
  -- the nodes
  choose cn xn hxL hxR hxp using exists_nodeImage (B := B) hC hR
  have nodes : ∀ k : FloorNode C', _ := fun k => exists_partNode (hB := hB) (L := L) (β' := β') (S (cn k)) (hA (cn k)) hβ hβ' hreg hfam (hz (cn k)) (xn k) (hAn k _ _ (hxL k)) (hxp k)
  choose On hOn hOn₀ vn hvn hnd hnd0 using nodes
  have hb : ∀ (z : Λ × (𝓕.PSp N hB) 0) (k : FloorNode C'), nodeB S e z k = (S (cn k)).b (splitPar 𝓕 (cn k) z) (nodeOf (xn k)) := fun z k => nodeB_eq S z k (hxL k)
  obtain ⟨O, hO, hO₀, hOs, hOb⟩ : ∃ O : Set (Λ × (𝓕.PSp N hB) 0), IsOpen O ∧ (τ₀, 𝓕.pZero N hB v₀) ∈ O ∧ (∀ z ∈ O, (∀ y, z ∈ Oe y) ∧ (∀ k, z ∈ On k) ∧ ∀ k, ‖nodeB S e z k‖ < 1 / 2) ∧
      IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const (FloorNode C' → ℂ)) O (nodeB S e) := by
    obtain ⟨O, g1, g2, g3, g4⟩ := exists_isScSmooth_nodeB (C' := C') S hC hR v₀
    have hO : IsOpen (O ∩ ((⋂ y, Oe y) ∩ ⋂ k, On k)) := g1.inter ((isOpen_iInter_of_finite hOe).inter (isOpen_iInter_of_finite hOn))
    exact ⟨_, hO, ⟨g2, mem_iInter.2 hOe₀, mem_iInter.2 hOn₀⟩, fun z hz => ⟨mem_iInter.1 hz.2.1, mem_iInter.1 hz.2.2, g3 z hz.1⟩, IsScSmooth.of_subset (isScDomain_open (X := 𝓕.TSp Λ N hB) hO) inter_subset_left g4⟩
  have mL : ∀ k : FloorNode C', nodeL k ∈ C'.punct ∪ (NodedSurface.sigma Y').nodalPts := fun k => Or.inr ⟨_, node_mem k, Sym2.mem_mk_left _ _⟩
  have mR : ∀ k : FloorNode C', nodeR k ∈ C'.punct ∪ (NodedSurface.sigma Y').nodalPts := fun k => Or.inr ⟨_, node_mem k, Sym2.mem_mk_right _ _⟩
  have hfl : ∀ k, flo hB ⟨cn k, (partner (xn k)).1⟩ = flo hB ⟨cn k, (xn k).1⟩ := fun k => Fin.ext (notMem_punct_of_node hB (mem_nodes_sigma.2 ⟨cn k, xn k, rfl, rfl⟩) (hxp k)).2.symm
  have hd := isScDomain_open (X := 𝓕.TSp Λ N hB) hO
  obtain ⟨O₁, hO₁, hx₁, hs, V, hV, key⟩ := exists_pieceAssembly (𝔅 := 𝔅') L' hC hβ' (Z := 𝓕.TSp Λ N hB) hO hO₀ (w := δ.wt none) (w0 := (δ.wt_pos _).le) (wmono := δ.wt_mono _) (v := fun z q => sumVal L β S A z (e q))
    (U := fun z y ζ => strVal L β S G Θ Γf Γf' ℓ z (e y.1) ζ) (a := nodeB S e) (hn := vn) (c := kk) (m := mm) (hf := rr)
    (fun y hy => surfScAt_sumVal S hR.emb hA hβ hreg hfam hz fun h => hy (hR.of_mem_ends hB h)) (fun z hz k => (hOs z hz).2.2 k)
    (fun k => IsScSmooth.of_subset hd (fun z hz => (hOs z hz).2.1 k) (hvn k))
    (fun z hz k p hp hp' => by
      have h1 := hnd k z ((hOs z hz).2.1 k) p hp
      rw [← hb] at h1
      rw [hdisc _ (mL k) p hp, hdisc _ (mR k) p hp, hxL, hxR, sumVal_disc S hB z _ hp, sumVal_disc S hB z _ hp, hfl]
      exact h1 hp') (fun z hz k h => by
      have h1 := hnd0 k z ((hOs z hz).2.1 k) (by rw [← hb]; exact h)
      rw [hxL, hxR]
      exact ⟨h1.1, (congrArg (fun i => partVal L β (S (cn k)) (A (cn k)) i z (partner (xn k)).1) (hfl k)).trans h1.2⟩)
    (fun y => IsScSmooth.of_subset hd (fun z hz => (hOs z hz).1 y) (hkk y)) (fun y => IsScSmooth.of_subset hd (fun z hz => (hOs z hz).1 y) (hmm y)) (fun y => IsScSmooth.of_subset hd (fun z hz => (hOs z hz).1 y) (hrr y))
    (fun z hz y p hp => by
      rw [hend y z ((hOs z hz).1 y) p hp, hstd])
  refine ⟨O₁, hO₁, hx₁, V, hV, ?_, IsScSmooth.of_subset (isScDomain_open (X := 𝓕.TSp Λ N hB) hO₁) hs hOb, fun z hz => ⟨(key z hz).2.2.1, by
    obtain ⟨P, hi, -, h⟩ := (key z hz).1
    exact ⟨P, hi, _, h⟩, (key z hz).2.1, (key z hz).2.2.2⟩⟩

  -- the element at the centre
  obtain ⟨⟨P, hi, hP, hV1⟩, hV2, -⟩ := key _ hx₁
  have hU1 : ∀ (y : FreePunct C') (p : ℝ × ℝ), 0 ≤ p.1 → p.1 ≤ 1 → strVal L β S G Θ Γf Γf' ℓ (τ₀, 𝓕.pZero N hB v₀) (e y.1) (expPolar p) = mapOf δ 𝔅' L' hC v₁ ((NodedSurface.sigma Y').polar (𝔅'.chart y.1) p) := fun y p hp hp1 => by
    have hn := polar_notMem_special 𝔅' (Or.inl y.mem_punct) hp
    have h2 : e y.1 ∈ B.punct := (hR.punct y.1).2 y.mem_punct
    have h1 : e ((NodedSurface.sigma Y').polar (𝔅'.chart y.1) p) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts := fun h => hn (hR.of_mem_ends hB h)
    rw [← cen _ hn]
    rw [hdisc _ (Or.inl y.mem_punct) p hp] at h1 ⊢
    exact strVal_base S G Θ Γf Γf' hβ h₀ hΘ hΓ hℓ0 h2 hp hp1 h1
  have hV3 : ∀ (y : FreePunct C') (p : ℝ × ℝ), 0 ≤ p.1 → mapOf δ 𝔅' L' hC (V (τ₀, 𝓕.pZero N hB v₀)) ((NodedSurface.sigma Y').polar (𝔅'.chart y.1) p) = strVal L β S G Θ Γf Γf' ℓ (τ₀, 𝓕.pZero N hB v₀) (e y.1) (expPolar p) := fun y p hp =>
    (hV2 y p hp).trans (freeCorr_polar_eq y hp fun hp1 => (hU1 y p hp hp1).trans (cen2 _ (polar_notMem_special 𝔅' (Or.inl y.mem_punct) hp)).symm)
  refine hWW _ (fun q hq hd => ?_) (fun y p hp hp1 => (hV3 y p hp).trans (hU1 y p hp hp1)) fun y => ?_
  · have hb0 : nodeB S e (τ₀, 𝓕.pZero N hB v₀) = (0 : FloorNode C' → ℂ) := funext fun k => by
      rw [nodeB_eq S _ k (hxL k), show splitPar 𝓕 (cn k) (τ₀, 𝓕.pZero N hB v₀) = (τ₀, 0) from Prod.ext rfl (𝓕.famPar_zero v₀ (cn k))]
      exact ((S (cn k)).b_eq_zero_iff.self_of_nhds _).2 rfl
    have hk : ∀ c, (𝔅'.𝒟 c).AgreesOn (Y' c).j := fun _ => SmallDiskStructure.agreesOn_j
    have h1 := (key _ hx₁).2.2.2 _ hk q (by
      rw [hb0]
      exact mem_dom_gluePar_zero _ q) fun h => hq (Or.inl h)
    rw [hb0] at h1
    exact ((glueMap_zero hk hβ' _ fun h => hq (Or.inl h)).symm.trans h1).trans ((freeCorr_of_notMem hd).trans (cen2 q hq))
  · have e1 : (ZSp.par (V (τ₀, 𝓕.pZero N hB v₀))).2 y = (kk y (τ₀, 𝓕.pZero N hB v₀), mm y (τ₀, 𝓕.pZero N hB v₀)) := by rw [hV1.par, hP]
    have e2 : freeH 𝔅' L' hC y (V (τ₀, 𝓕.pZero N hB v₀)) = rr y (τ₀, 𝓕.pZero N hB v₀) := halfP_injective (funext fun q => by
      obtain ⟨p, hp, rfl, -⟩ := exists_upP q
      have h1 := (mapOf_free 𝔅' L' hC y (V (τ₀, 𝓕.pZero N hB v₀)) hp).symm.trans ((hV3 y p hp).trans (hend y _ (hOe₀ y) p hp))
      rw [hstd, e1] at h1
      exact add_left_cancel h1)
    rw [e1, e2]
    exact hnear y

end SFT
