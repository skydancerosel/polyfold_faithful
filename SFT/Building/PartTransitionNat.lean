import SFT.Building.PartGlueMap
import SFT.Building.PartTransition
import SFT.Building.RestrictTransition
import SFT.Building.NaturalCharts
import SFT.Building.BuildingConvergeFamily

/-!
# The part of a glued building is a glued building of a chart at the part

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 2.4, Lectures 3.1 to 3.4, Theorem 3.12, Lecture 8.4.

* `exists_isBuilding_values`: for small discs the glued data near the centre are a building, if the glued map has values in `ℝ × Q`.
* `BuildingFamily.exists_part_transition`: let `𝓕` be a natural family of `B` with small discs, `W` a part of `B`, and `X'` a chart at `B|_W`. The parameters `p` near the centre for which the floors of `W` are separated from the others have a restriction, and the part of the glued building
  which comes from `W` is isomorphic to `Ψ'(f(p))`, with a map `f` which is continuous at the centre.
* **`exists_part_nhds`**, **`Building.exists_part_chartData`**: charts with natural families and small discs have the property `ChartData.HasPartTransition`; every building over a closed manifold is the centre of such a chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Glued data with values in `ℝ × Q` are a building -/

section Values

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)}

/-- The structure of the glued surface at `p` is `j(v)`. -/
theorem BuildingFamily.parO_snd {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F) {p : (𝓕.PSp N hB) 0} {c : I} (h : 𝓕.famPar p c ∈ (𝓕.T.F c).O) : (𝓕.parO p c).1.2 = p.2 c :=
  congrArg Prod.snd (optO_val _ h)

/-- **For small discs the glued data near the centre are a stable building, if the glued map has values in `ℝ × Q`.** The point `p` need not be a fixed point of the retraction `P`; `P` does not change such a glued map. -/
theorem exists_isBuilding_values [T2Space Q] [CompactSpace Q] (hB : B.IsBuilding 3 (δ.δ 0).δ) :
    ∃ V : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S, (∀ z, V z ∈ 𝓝 z) ∧
      ∀ {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F) (_ : ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z)
        {N : ℕ} (L : BaseLoops B N) (_ : TargetProj L) {β : ℝ → ℝ} (_ : IsCutoff β) {v₀ : (ZSp δ hB N) 0} (_ : IsCenter 𝓕.𝔅 L v₀),
        ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), (∀ m, 0 ≤ p.1.1 m) →
          (∀ q ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1), q ∉ B.punct → (glueAt β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 q).2 ∈ range L.emb) → (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ := by
  obtain ⟨V, hV, h⟩ := exists_isBuilding_glueBuilding hB
  refine ⟨V, hV, fun {P F} 𝓕 h𝔅 {N} L R {β} hβ {v₀} h₀ => ?_⟩
  have hv : v₀ ∈ tgtSet 𝓕.𝔅 L hB (range L.emb) := fun y hy => ⟨B.u y, (congrArg Prod.snd (h₀.1 y hy)).symm⟩
  have h1 := eventually_tgtDom (hβ := hβ) (𝔅 := 𝓕.𝔅) (R := R) (hB := hB) hv (h 𝓕.𝔅 h𝔅 L R hβ (v₀ := v₀) fun y hy => congrArg Prod.snd (h₀.1 y hy))
  have hc : ContinuousAt (fun p : (𝓕.PSp N hB) 0 => p.1) (𝓕.pZero N hB v₀) := continuous_fst.continuousAt
  have h2 : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O := eventually_all.2 fun c =>
    (𝓕.tendsto_famPar (hB := hB) v₀ c).eventually ((𝓕.T.F c).isOpen_O.mem_nhds (𝓕.T.F c).zero_mem)
  have h3 : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ c, PreservesOrientation (Y c) ((𝓕.S.G c).𝔡.j (p.2 c)) := eventually_all.2 fun c => by
    have h4 := eventually_preservesOrientation (X := Y c) ((𝓕.S.G c).𝔡.smooth 0 (𝓕.S.G c).𝔡.zero_mem) (𝓕.S.G c).𝔡.j_zero
    have h5 : ContinuousAt (fun p : (𝓕.PSp N hB) 0 => p.2 c) (𝓕.pZero N hB v₀) := ((continuous_apply c).comp continuous_snd).continuousAt
    exact h5.eventually h4
  filter_upwards [hc.eventually h1, h2, h3] with p a1 a2 a3 hr hval
  obtain ⟨b1, b2⟩ := a1 hr
  have hk := 𝓕.agrees_parO p
  have b3 := (b2 hr).2 (tgt_tgt hk b1) hk (fun c => by rw [𝓕.parO_snd (a2 c)]; exact a3 c) fun z hz => 𝓕.agrees_free (𝓕.parO p) hz
  have hx := mem_glueDom_of_tauDom b1.1.1
  refine (BuildingData.exists_glueIso (fun o => ((δ.δ 0).pos o).le) B (A := angleOf δ 𝓕.𝔅 hB p.1.2.2) (A' := angleOf δ 𝓕.𝔅 hB (tgt hβ 𝓕.𝔅 R hB p.1).2.2)
    (funext fun z => funext fun z' => (angleOf_tgt p.1 z z').symm) (isShape_withAngles 𝓕.𝔅 p.1.2.2) 𝓕.𝔅.𝒟 (gluePar_tgt p.1).symm (tgt_r p.1).symm (admissible_withAngles hx)
    ((Set.union_subset_iff.1 (𝓕.𝔅.free_subset_core _)) |> fun h => Set.union_subset h.1 h.2) rfl hk hk (fun q hq hqp => ?_) b3).choose
  have b4 : glueAt β 𝓕.𝔅 L hk (tgt hβ 𝓕.𝔅 R hB p.1) q = glueAt β 𝓕.𝔅 L hk p.1 q := by
    obtain ⟨s, hs⟩ := hval q hq hqp
    refine (glueAt_tgt hk b1.1 hq hqp).trans (Prod.ext rfl ?_)
    change R.toFun _ = _
    rw [← hs, R.apply_emb]
  refine ⟨(congrArg Prod.fst b4).symm, ?_⟩
  obtain ⟨s, hs⟩ := hval q hq hqp
  exact (glueQ_eq hk hs.symm).trans (glueQ_eq hk ((congrArg Prod.snd b4).trans hs.symm)).symm

end Values

/-! ## 2. The embeddings of the pieces -/

section Pieces

variable {I I' : Type} [Finite I] [Finite I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}

/-- The differential of `e` on a piece. -/
theorem PieceEmbs.tm_eq (𝔭 : PieceEmbs e) (c' : I') (y : (Y' c').S) (w : E2) : tm (NodedSurface.sigma Y') (NodedSurface.sigma Y) e ⟨c', y⟩ w = tf (𝔭.f c').f y w := by
  have h1 := mfderiv_sigma (M := fun c => (Y' c).S) (J₀ := 𝓘(ℝ, E2)) (J₁ := 𝓘(ℝ, E2)) e c' y
  have h2 : (fun x => e ⟨c', x⟩) = (fun x => (⟨𝔭.κ c', x⟩ : (NodedSurface.sigma Y).S)) ∘ (𝔭.f c').f := funext fun x => 𝔭.spec c' x
  have h3 := mfderiv_comp (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (I'' := 𝓘(ℝ, E2)) y (g := fun x => (⟨𝔭.κ c', x⟩ : (NodedSurface.sigma Y).S)) (f := (𝔭.f c').f)
    (((contMDiff_sigmaMk (M := fun c => (Y c).S) (𝔭.κ c') : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ _) ((𝔭.f c').f y)).mdifferentiableAt (by simp)) (((𝔭.f c').smooth y).mdifferentiableAt (by simp))
  have h4 := mfderiv_sigmaMk (M := fun c => (Y c).S) (J₀ := 𝓘(ℝ, E2)) (𝔭.κ c') ((𝔭.f c').f y)
  have h5 := congrArg (fun f : (Y' c').S → (NodedSurface.sigma Y).S => (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y)) h2
  have h6 := h1.trans (h5.trans h3)
  refine (congrArg (fun T : E2 →L[ℝ] E2 => T w) h6).trans ?_
  exact congrArg (fun T : E2 →L[ℝ] E2 => T (tf (𝔭.f c').f y w)) h4

/-- The part on an isomorphic surface. -/
theorem BuildingData.Agree.pullIso {X Y Z : NodedSurface} {C : BuildingData H Y} {B : BuildingData H X} {ι : Y.S → X.S} {s : ℕ} (h : BuildingData.Agree ι C B s) (φ : Z.Iso Y) : BuildingData.Agree (fun z => ι (φ.φ z)) (C.pull φ) B s where
  emb := h.emb.comp (NodedSurface.isEmb_iso φ)
  floor z := h.floor _
  nodes z z' := (h.nodes _ _).trans (φ.mem_nodes_iff z z')
  node_mem z x hx := by
    obtain ⟨y, rfl⟩ := h.node_mem _ x hx
    obtain ⟨z', rfl⟩ := φ.surjective y
    exact ⟨z', rfl⟩
  mark z := h.mark _
  pos z := (h.pos _).trans (by rw [posAll_pull]; rfl)
  neg z := (h.neg _).trans (by rw [negAll_pull]; rfl)
  orbit z := h.orbit _
  a z := h.a _
  u z := h.u _
  angle z z' := by
    change Prod.map (φ.D z) (φ.D z') ⁻¹' C.angle (φ.φ z) (φ.φ z') = _
    rw [h.angle]
    ext v
    have h1 := h.emb.tm_comp (NodedSurface.isEmb_iso φ) z v.1
    have h2 := h.emb.tm_comp (NodedSurface.isEmb_iso φ) z' v.2
    exact (congrArg (· ∈ B.angle (ι (φ.φ z)) (ι (φ.φ z'))) (Prod.ext h1 h2)).symm.to_iff

end Pieces

/-! ## 3. The transition of the part -/

section Part

variable [T2Space Q] [CompactSpace Q] {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)}

/-- **The part of a glued building near the centre.** Let `W` be a part of `B` with the floors `l, …, h`. For a natural family of `B` with small discs and every chart `X'` at `B|_W` there is a map `f` of the parameters, which maps the centre to the centre and is continuous there on the
parameters with `r ≥ 0` and `r = 0` at the interfaces below `l` and above `h`, such that for these `p` near the centre the points over `W` are a part of the glued building, and it is isomorphic to `Ψ'(f(p))`. -/
theorem BuildingFamily.exists_part_transition (hB : B.IsBuilding 3 (δ.δ 0).δ) {W : Set (NodedSurface.sigma Y).S} {l h : ℕ} (hW : (bld hB).data.IsPart W l h) :
    ∃ U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S, (∀ z, U z ∈ 𝓝 z) ∧
      ∀ {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F) {ρ : ℝ} (_ : 𝓕.IsNat ρ) (_ : P.Finite) (_ : Disjoint P B.special) (_ : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c))
        (_ : ∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ U z)
        {N : ℕ} (L : BaseLoops B N) (_ : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z') (R : TargetProj L) {β : ℝ → ℝ} (hβ : IsCutoff β) {v₀ : (ZSp δ hB N) 0} (_ : IsCenter 𝓕.𝔅 L v₀)
        (X' : ChartData δ) (_ : Building.Iso ((bld hB).restrict le_rfl (δ.δ 0).pos hW) (bld X'.hB)),
        ∃ f : (𝓕.PSp N hB) 0 → X'.Sp 0, f (𝓕.pZero N hB v₀) = X'.center ∧
          ContinuousWithinAt f {p | (∀ m, 0 ≤ p.1.1 m) ∧ ∀ m : Fin B.top, (m : ℕ) + 1 = l ∨ (m : ℕ) = h → p.1.1 m = 0} (𝓕.pZero N hB v₀) ∧
          ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), p.1 ∈ tgtDom hβ 𝓕.𝔅 R hB → tgt hβ 𝓕.𝔅 R hB p.1 = p.1 → (∀ m : Fin B.top, (m : ℕ) + 1 = l ∨ (m : ℕ) = h → p.1.1 m = 0) →
            ∀ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ,
            ∃ (hp' : f p ∈ X'.O) (hWp : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsPart (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p.1) (𝓕.agrees_parO p) '' (W ∩ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1))) (floorIndex p.1.1 l) (floorIndex p.1.1 h)),
              Nonempty (Building.Iso ((⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ).restrict le_rfl (δ.δ 0).pos hWp) (X'.glued (f p) hp')) := by
  have hW' : B.IsPart W l h := hW
  obtain ⟨I₁, hI₁, Y₁, φ, hC, hR, hq⟩ := exists_sigma_part hB hW'
  set C := (B.restrict hW'.clopen l h).pull φ with hCdef
  set e : (NodedSurface.sigma Y₁).S → (NodedSurface.sigma Y).S := fun z => (NodedSurface.sigma Y).incl hW'.clopen (φ.φ z) with he
  have hA : BuildingData.Agree e C B l := hW'.agree.pullIso φ
  have hre : range e = W := by
    rw [← (NodedSurface.sigma Y).range_incl hW'.clopen]
    exact φ.surjective.range_comp _
  have hht : h ≤ B.top := by
    obtain ⟨x, -, h1, -⟩ := hW'.nontrivial h hW'.le le_rfl
    exact h1 ▸ hB.floor_le x
  have hCt : C.top = h - l := rfl
  have hle := hW'.le
  have htop : C.top + l ≤ B.top := by omega
  have hlh : l + C.top = h := by omega
  obtain ⟨V, hV, hgood⟩ := exists_isBuilding_values hC
  refine ⟨fun z => {q | ∀ y, e y = z → q ∈ e '' V y}, fun z => ?_, ?_⟩
  · by_cases hz : ∃ y, e y = z
    · obtain ⟨y, rfl⟩ := hz
      refine mem_of_superset (hA.emb.emb.isOpenMap.image_mem_nhds (hV y)) fun q hq y' hy' => ?_
      rwa [hA.emb.injective hy']
    · exact mem_of_superset univ_mem fun q _ y hy => absurd ⟨y, hy⟩ hz
  intro P F 𝓕 ρ h𝓕 hP hPs hst hdisc N L hL R β hβ v₀ h₀ X' Φ
  obtain ⟨𝔭, 𝓕', κ, lam, -, hD, -, hκ, hcent, hVd, hhol⟩ := h𝓕.exists_restriction hB hC hP hPs hst hR hq L hL h₀
  obtain rfl : κ = 0 := funext fun z => hκ z ((hA.isIface_iff _ _).2 z.2)
  set L' := L.restr hL hR hC with hL'
  have hLr : LoopRestr L' L e := L.loopRestr hL hR hC
  let R' : TargetProj L' := ⟨R.toFun, R.nhd, R.smooth, R.isOpen_nhd, R.range_subset, R.apply_emb, R.mem_range⟩
  have hdisc' : ∀ z ∈ C.punct ∪ (NodedSurface.sigma Y₁).nodalPts, (𝓕'.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z := fun z hz => by
    rintro _ ⟨w, hw, rfl⟩
    have h1 := hdisc (e z) (hR.mem_ends hC hz) ⟨w, hw, rfl⟩ z rfl
    rw [← hD z hz w hw] at h1
    exact (hA.emb.injective.mem_set_image).1 h1
  have hgood' := hgood 𝓕' hdisc' L' R' hβ hcent
  obtain ⟨O, g, hO, hO₀, hg₀, hgs, hg⟩ := 𝓕'.exists_transition_center L' hβ hcent X' (((bld hB).restrict le_rfl (δ.δ 0).pos hW).transportIso le_rfl (δ.δ 0).pos _ φ |>.trans Φ)
  -- the restriction of the parameters
  let res : (𝓕.PSp N hB) 0 → (𝓕'.PSp N hC) 0 := fun p => (hA.resG hC hB htop hR p.1, lam p.2)
  have hres₀ : res (𝓕.pZero N hB v₀) = 𝓕'.pZero N hC (hR.resZ hC hB 0 v₀) := Prod.ext rfl (map_zero lam)
  have hresc : Continuous res := by
    have h1 : Continuous fun p : (𝓕.PSp N hB) 0 => hR.resZ hC hB 0 p.1.2.2 := (continuous_of_isScSmooth (hR.isScSmooth_resZ hC hB 0)).comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
    have h2 : Continuous fun p : (𝓕.PSp N hB) 0 => p.1.1 := continuous_fst.comp continuous_fst
    have h3 : Continuous fun p : (𝓕.PSp N hB) 0 => p.1.2.1 := continuous_fst.comp (continuous_snd.comp continuous_fst)
    exact ((continuous_pi fun m => (continuous_apply _).comp h2).prodMk ((continuous_pi fun p => (continuous_apply _).comp h3).prodMk h1)).prodMk (lam.continuous.comp continuous_snd)
  have ht : Tendsto res (𝓝 (𝓕.pZero N hB v₀)) (𝓝 (𝓕'.pZero N hC (hR.resZ hC hB 0 v₀))) := hres₀ ▸ hresc.tendsto _
  refine ⟨g ∘ res, (congrArg g hres₀).trans hg₀, ?_, ?_⟩
  · have h1 : ContinuousWithinAt g (O ∩ {p | ∀ m, 0 ≤ p.1.1 m}) (res (𝓕.pZero N hB v₀)) := by
      rw [hres₀]
      exact (IsSck.isSc0 (hgs 0)).continuousOn_base _ ⟨hO₀, fun _ => le_rfl⟩
    have h2 : ContinuousWithinAt g {p | ∀ m, 0 ≤ p.1.1 m} (res (𝓕.pZero N hB v₀)) := by
      rw [inter_comm] at h1
      exact (continuousWithinAt_inter (hO.mem_nhds (hres₀ ▸ hO₀))).1 h1
    exact h2.comp hresc.continuousWithinAt fun p hp m => hp.1 _
  have hO1 : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O := eventually_all.2 fun c =>
    (𝓕.tendsto_famPar (hB := hB) v₀ c).eventually ((𝓕.T.F c).isOpen_O.mem_nhds (𝓕.T.F c).zero_mem)
  have hO2 : ∀ᶠ p in 𝓝 (𝓕'.pZero N hC (hR.resZ hC hB 0 v₀)), ∀ c, 𝓕'.famPar p c ∈ (𝓕'.T.F c).O := eventually_all.2 fun c =>
    (𝓕'.tendsto_famPar (hB := hC) _ c).eventually ((𝓕'.T.F c).isOpen_O.mem_nhds (𝓕'.T.F c).zero_mem)
  have hV1 : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), (∀ c, p.2 c ∈ (𝓕.S.G c).𝔡.V) ∧ ∀ c', lam p.2 c' ∈ (𝓕'.S.G c').𝔡.V :=
    (continuous_snd.tendsto (𝓕.pZero N hB v₀)).eventually hVd
  filter_upwards [hO1, ht.eventually hO2, hV1, ht.eventually hgood', ht.eventually (hO.mem_nhds hO₀)] with p a1 a2 a3 a4 a5 hpt hpe hcut hb
  have hx : p.1 ∈ glueDom hB := mem_glueDom_of_tauDom hpt.1.1
  have h0 : BuildingData.Agree.Uncut C l p.1.1 := fun m hm => hcut m (hm.imp_right fun h => h.trans hlh)
  have hk := 𝓕.agrees_parO p
  have hk' := 𝓕'.agrees_parO (res p)
  have hW'' : B.IsPart (range e) l (l + C.top) := by rw [hre, hlh]; exact hW'
  have hho : ∀ (y : (NodedSurface.sigma Y₁).S) (v : E2), tm (NodedSurface.sigma Y₁) (NodedSurface.sigma Y) e y (((𝓕'.S.G y.1).𝔡.j (𝓕'.parO (res p) y.1).1.2).J y.2 v) =
      ((𝓕.S.G (e y).1).𝔡.j (𝓕.parO p (e y).1).1.2).J (e y).2 (tm (NodedSurface.sigma Y₁) (NodedSurface.sigma Y) e y v) := by
    rintro ⟨c', y⟩ v
    have h1 := hhol p.2 a3.1 a3.2 c' y v
    rw [𝔭.tm_eq, 𝔭.tm_eq]
    have h2 := congrArg (fun s : (NodedSurface.sigma Y).S => ((𝓕.S.G s.1).𝔡.j (𝓕.parO p s.1).1.2).J s.2 (tf (𝔭.f c').f y v)) (𝔭.spec c' y)
    refine Eq.trans ?_ h2.symm
    simp only
    rw [𝓕'.parO_snd (a2 c'), 𝓕.parO_snd (a1 (𝔭.κ c'))]
    exact h1
  have hgE := hA.glueEmb (hC := hC) (k' := fun c => (𝓕'.S.G c).𝔡.j (𝓕'.parO (res p) c).1.2) (k := fun c => (𝓕.S.G c).𝔡.j (𝓕.parO p c).1.2) htop hR hW'' hD hho hx h0
  have hvq : ∀ q ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1), q ∉ B.punct → (glueAt β 𝓕.𝔅 L hk p.1 q).2 ∈ range L.emb := fun q hq hqp => by
    have h1 := glueAt_tgt_mem hk hpt.1 hq hqp
    rwa [hpe] at h1
  have hvζ : ∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L hk p.1).punct, (glueMap β 𝓕.𝔅 L hk p.1 ζ).2 ∈ range L.emb := fun ζ hζ => by
    obtain ⟨q, hq, rfl⟩ := MultiDisks.exists_rep hk ζ
    refine hvq q hq fun h1 => hζ ?_
    rw [glueBuilding_punct hk hx]; exact ⟨q, ⟨h1, hq⟩, rfl⟩
  have hvq' : ∀ y ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar (res p).1), y ∉ C.punct → (glueAt β 𝓕'.𝔅 L' hk' (res p).1 y).2 ∈ range L'.emb := fun y hy hyp => by
    have h1 := hA.glueMap_resG htop hR hβ hD hLr hk' hk hgE h0 hy hyp
    have h2 := hvq (e y) ((hgE.mem_dom_iff y).2 hy) fun h3 => hyp ((hR.punct y).1 h3)
    exact (congrArg (fun t : Tgt N => t.2 ∈ range L'.emb) h1).mpr h2
  have hr' : ∀ m, 0 ≤ (res p).1.1 m := fun m => hx.2 _
  have hb' := a4 hr' hvq'
  have hxd : (res p).1 ∈ glueDom hC := hA.resG_mem_glueDom htop hR hx
  have hvζ' : ∀ ζ ∉ (glueBuilding β 𝓕'.𝔅 L' hk' (res p).1).punct, (glueMap β 𝓕'.𝔅 L' hk' (res p).1 ζ).2 ∈ range L'.emb := fun ζ hζ => by
    obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk' ζ
    refine hvq' y hy fun h1 => hζ ?_
    rw [glueBuilding_punct hk' hxd]; exact ⟨y, ⟨h1, hy⟩, rfl⟩
  obtain ⟨hp', ⟨i2⟩⟩ := hg (res p) a5 hr' hb' hvζ'
  have h6 := hA.exists_glued_part htop hR hβ hD hLr hk' hk hx hgE h0 hb hb' hvζ
  rw [hre, hlh] at h6
  obtain ⟨hWp, ⟨i1⟩⟩ := h6
  exact ⟨hp', hWp, ⟨i1.trans i2⟩⟩

end Part

/-! ## 4. The charts -/

section Charts

variable [T2Space Q] [CompactSpace Q]

/-- There are finitely many open and closed sets. -/
theorem finite_isClopen {S : Type} [TopologicalSpace S] [Finite (ConnectedComponents S)] : Finite {W : Set S // IsClopen W} := by
  refine Finite.of_injective (fun W : {W : Set S // IsClopen W} => ((↑) '' W.1 : Set (ConnectedComponents S))) fun W W' h => Subtype.ext ?_
  have key : ∀ W : {W : Set S // IsClopen W}, ((↑) : S → ConnectedComponents S) ⁻¹' ((↑) '' W.1) = W.1 := fun W => by
    ext x
    constructor
    · rintro ⟨y, hy, h1⟩
      exact W.2.connectedComponent_subset hy (ConnectedComponents.coe_eq_coe'.1 h1.symm)
    · exact fun hx => ⟨x, hx, rfl⟩
  rw [← key W, ← key W']
  exact congrArg _ h

/-- **Charts with natural families and small discs have the transition property for all parts**: for every building on a surface `⨆ Y` there are neighbourhoods `U z`, such that it holds if the discs lie in them. -/
theorem exists_part_nhds (δ : WeightSequence J) : ∃ U : ∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (_ : B.IsBuilding 3 (δ.δ 0).δ), (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S,
    (∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ) z, U hB z ∈ 𝓝 z) ∧
      ∀ X : ChartData δ, (∃ ρ, X.𝓕.IsNat ρ) → (∀ z ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts, (X.𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ U X.hB z) → X.HasPartTransition := by
  classical
  have key : ∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ), ∃ U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S, (∀ z, U z ∈ 𝓝 z) ∧
      ∀ {W : Set (NodedSurface.sigma Y).S} {l h : ℕ} (hW : (bld hB).data.IsPart W l h), ∀ z, U z ⊆ (BuildingFamily.exists_part_transition hB hW).choose z := fun {I _ Y B} hB => by
    have : Finite (ConnectedComponents (NodedSurface.sigma Y).S) := inferInstance
    have := finite_isClopen (S := (NodedSurface.sigma Y).S)
    let T := {W : Set (NodedSurface.sigma Y).S // IsClopen W} × Fin (B.top + 1) × Fin (B.top + 1)
    refine ⟨fun z => ⋂ t : T, if hW : (bld hB).data.IsPart t.1.1 t.2.1 t.2.2 then (BuildingFamily.exists_part_transition hB hW).choose z else univ, fun z => iInter_mem.2 fun t => ?_, fun {W l h} hW z => ?_⟩
    · split_ifs with hW
      · exact (BuildingFamily.exists_part_transition hB hW).choose_spec.1 z
      · exact univ_mem
    · have hht : h ≤ B.top := by
        obtain ⟨x, -, h1, -⟩ := hW.nontrivial h hW.le le_rfl
        exact h1 ▸ hB.floor_le x
      refine (iInter_subset _ (⟨⟨W, hW.clopen⟩, ⟨l, by have := hW.le; omega⟩, ⟨h, by omega⟩⟩ : T)).trans ?_
      rw [dif_pos hW]
  choose U hU hU' using @key
  refine ⟨@fun I _ Y B hB => U hB, @fun I _ Y B hB z => hU hB z, fun X ⟨ρ, hρ⟩ hdisc W l h hW X' Φ => ?_⟩
  obtain ⟨f, h1, h2, h3⟩ := (BuildingFamily.exists_part_transition X.hB hW).choose_spec.2 X.𝓕 hρ (X.pts_eq ▸ X.K.pts.finite_toSet) (disjoint_left.2 fun z hz => (X.con z (Finset.mem_coe.1 (X.pts_eq.symm.subset hz))).1) X.stable
    (fun z hz => (hdisc z hz).trans (hU' X.hB hW z)) X.L X.hL X.R X.hβ X.h₀ X' Φ
  refine ⟨f, h1, h2, h3.mono fun p hp hpO hpu => ?_⟩
  exact hp (ChartData.tgtDom_of_mem hpO) (ChartData.mem_O_iff.1 hpO).1.2.2.2.1 hpu.2 (ChartData.isBuilding hpO)

/-- **Charts with natural families and discs in given neighbourhoods**, which may depend on the building on `⨆ Y`. -/
theorem Building.exists_nat_chartData_discs (δ : WeightSequence J) (V' : ∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (_ : B.IsBuilding 3 (δ.δ 0).δ), (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S)
    (hV' : ∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ) z, V' hB z ∈ 𝓝 z) (α : Building H 3 (δ.δ 0).δ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ X : ChartData δ, X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧ (∃ ρ, X.𝓕.IsNat ρ) ∧ ∀ z ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts, (X.𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V' X.hB z := by
  obtain ⟨I, hI, Y, e, hB, hall⟩ := α.exists_nat_family δ
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨V, hV, hbd⟩ := exists_isBuilding_model hB
  obtain ⟨N, L, ℛ, O₁, A, P, 𝓕, K, v₀, ρ, hsp, hL, hsm, h1, ⟨r1, r2, r3, r4, r5⟩, h3, h₀, h4, h5, h7, hv, hv'⟩ := hall (fun z => V z ∩ V' hB z) fun z => inter_mem (hV z) (hV' hB z)
  have hP : ∀ f : Building.Iso (bld hB) (bld hB), f.φ.φ '' (P : Set (NodedSurface.sigma Y).S) = P := fun f => (h7 f).2
  let R : TargetProj L := ⟨ℛ, O₁, r1, r2, r3, r4, r5⟩
  let g : ∀ c, MovingGerm (𝓕.T.F c) := 𝓕.T.movingGerm
  have hfin : ∀ c, Finite (markedPieces (α.data.pull e) (P : Set (NodedSurface.sigma Y).S) c).marks := fun c =>
    (admissible_markedPieces hB P.finite_toSet (disjoint_left.2 fun z hz => (h5 z hz).1) c).finite
  let _ : ∀ c, Fintype (markedPieces (α.data.pull e) (P : Set (NodedSurface.sigma Y).S) c).marks := fun c => Fintype.ofFinite _
  obtain ⟨D⟩ := 𝓕.nonempty_goodData K β g h₀ hP (mem_univ _) (fun _ _ _ => mem_univ _) (𝓕.eventually_goodAt K g hβ (𝓕.anchor_notMem_union hB fun i x hx => (h3 i x hx).2) hsp.split
    (fun z hz => (h5 z (h1 ▸ hz)).2.2.1) (fun i υ hυ => (h3 i υ hυ).1) h₀)
  have hD : D.O ∈ 𝓝 (𝓕.pZero N hB v₀) := by
    obtain ⟨V', h6, h7⟩ := D.isOpen
    rw [univ_inter] at h7
    exact h7 ▸ h6.mem_nhds (h7 ▸ D.mem)
  obtain ⟨U, u1, u2, u3, u4, u5⟩ := 𝓕.exists_isNear hβ R (K := K) h₀ hP hv (inter_mem hD (hbd 𝓕 (fun z hz => (hsm z hz).trans inter_subset_left) L R hβ h₀))
  have key : ∀ (p : (𝓕.PSp N hB) 0) (o o' : 𝓕.T.Par), o = o' → (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_nodal o) p.1).IsBuilding 3 (δ.δ 0).δ → (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_nodal o') p.1).IsBuilding 3 (δ.δ 0).δ := by
    rintro p o _ rfl h; exact h
  refine ⟨{
      I := I, fintypeI := inferInstance, Y := Y, B := _, hB := hB, N := N, L := L, R := R, A := A, P := P, 𝓕 := 𝓕, K := K, v₀ := v₀, h₀ := h₀, pts_eq := (by rw [h1]), hP := hP, hL := hL, anchor_spec := h3,
      stable := h4, con := fun z hz => ?_, hK := fun f => (h7 f).1, center_dom := hv, center_kap := hv', β := β, hβ := hβ, g := g, U := U, isOpen_U := u2, center_mem_U := u3, invariant_U := u4, near := u5,
      good := fun p hp => D.good p (u1 hp).1, building := fun p hp hr ht => ?_ }, rfl, ⟨α.transportIso le_rfl (δ.δ 0).pos _ e⟩, rfl, ⟨ρ, hsp⟩, fun z hz => (hsm z hz).trans inter_subset_right⟩
  · exact h5 z (h1 ▸ hz)
  · obtain ⟨b1, b2⟩ := (u1 hp).2 hr
    exact key p _ _ (funext fun c => (optO_eq _ (b1 c)).symm) (b2 ht)

/-- **Every building over a closed manifold is the centre of a full chart with a natural family and the transition property for all parts.** -/
theorem Building.exists_part_chartData (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ X : ChartData δ, X.β = β ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧ X.IsFull ∧ (∃ ρ, X.𝓕.IsNat ρ) ∧ X.HasPartTransition := by
  obtain ⟨V, hV, hall⟩ := exists_part_nhds (H := H) δ
  obtain ⟨X, h1, h2, h3, ⟨ρ, hρ⟩, h4⟩ := Building.exists_nat_chartData_discs δ V hV α hβ
  obtain ⟨U, a1, a2, a3, a4, -, -, h5⟩ := X.exists_isFull univ_mem
  exact ⟨X.withU U a1 a2 a3 a4, h1, h2, h3, h5, ⟨ρ, hρ⟩, hall (X.withU U a1 a2 a3 a4) ⟨ρ, hρ⟩ h4⟩

end Charts

end SFT
