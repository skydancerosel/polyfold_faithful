import SFT.Hamiltonian.IndexFace
import SFT.Perturbation.ProductPositionAssembly
import SFT.Hamiltonian.ConstVarValue

/-!
# The values of the forms on the trivial cylinders determine the forms there

Fish–Hofer, Lectures on Polyfolds and Symplectic Field Theory (arXiv 1808.07147), the trivial cylinders of a building. The maps `Λ_z` of `ChartData.exists_cylMaps` read the forms at the points of the trivial cylinders of the building at the centre of a chart. Here they are chosen such that they determine the forms also over other points.

* **`ChartData.exists_cylMaps_inj`**: `Λ_z ξ = 0` for all `z` implies that the form of `ξ` is `0` on the trivial cylinders, for `ξ` over every point with `r = 0` at which the map is on the trivial cylinders the one at the centre. The nodes of the floors may be opened at this point.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold Linearization15
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndSystem.EndBundle Building SFT.Filler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable {X : ChartData δ}

/-- The points with weights of `Ψ(p)` on the trivial cylinders, for `r = 0`; the nodes may be opened. -/
theorem pr_mem_pts_cyl (K : X.FormData) {p : X.Sp 0} (hp : p ∈ X.O) (hr : ∀ m, p.1.1 m = 0) {y : (NodedSurface.sigma X.Y).S} (ht : X.B.IsTrivialCyl y) : X.pr p y ∈ ((X.glued p hp).ends δ).pts ↔ y ∈ (endSystem δ X.hB).pts := by
  have G := neckGluing_building X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) (mem_hatDom hp) (K.good p hp).free (isBuilding hp)
  exact G.pts y (Necks.NeckGluing.mid_subset (hatPar_mem (mem_hatDom hp)) (cyl_mem_mid hp hr ht))

/-- **The value of a form at a point `[y]`**, in coordinates `Φ` which are an immersion: as in `ChartData.exists_eval`; moreover `Λ ξ = 0` implies `ξ(y) = 0`, for `ξ` with values in the image of `T_q`. -/
theorem exists_eval_inj (hX : IsProperEmbedding E X.L.emb) {ι : Type} [Fintype ι] (Φ : Q → ι → ℝ) (p : X.Sp 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) (q : Q) (hΦ : Injective (hatV E Φ q))
    (hsh : Surjective (shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str p)).j y)) :
    ∃ Λ : X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ), (∀ (ξ : X.Fm 0) (e : E2 →L[ℝ] ℝ × E),
      (∀ w, evF 0 y ξ (shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str p)).j y w) = embC X.L.emb J.Jtilde q (e (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y w))) → Λ ξ = hatV E Φ q ∘L e) ∧
      ∀ ξ : X.Fm 0, (∀ w, ∃ e, evF 0 y ξ w = embC X.L.emb J.Jtilde q e) → Λ ξ = 0 → evF 0 y ξ = 0 := by
  have hDb := MultiDisks.D_bijective (X.𝓕.agrees_parO p) hy
  obtain ⟨D', hD'⟩ := (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y).toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hDb.2)
  obtain ⟨l, hl⟩ := (hatV E X.L.emb q).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (hX.hatV_injective q))
  let D₁ : E2 →L[ℝ] E2 := LinearMap.toContinuousLinearMap D'
  let l₁ : ℝ × RN X.N →L[ℝ] ℝ × E := LinearMap.toContinuousLinearMap l
  let A : Cx (RN X.N) →L[ℝ] ℝ × (ι → ℝ) := (hatV E Φ q).comp (l₁.comp (ContinuousLinearMap.fst ℝ _ _))
  let M : E2 →L[ℝ] E2 := (shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str p)).j y).comp D₁
  refine ⟨(ContinuousLinearMap.precomp (ℝ × (ι → ℝ)) M).comp ((ContinuousLinearMap.postcomp E2 A).comp (evF 0 y)), fun ξ e h => ContinuousLinearMap.ext fun v => ?_, fun ξ h h0 => ContinuousLinearMap.ext fun w => ?_⟩
  · change hatV E Φ q (l (evF 0 y ξ (shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str p)).j y (D' v))).1) = hatV E Φ q (e v)
    rw [h, embC_apply]
    have h1 : MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y (D' v) = v := DFunLike.congr_fun hD' v
    rw [h1]
    exact congrArg _ (DFunLike.congr_fun hl (e v))
  · obtain ⟨w, rfl⟩ := hsh w
    have h1 : D' (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y w) = w := hDb.1 (DFunLike.congr_fun hD' _)
    have h2 : hatV E Φ q (l (evF 0 y ξ (shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str p)).j y (D' (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y w)))).1) = 0 := DFunLike.congr_fun h0 _
    rw [h1] at h2
    obtain ⟨e, he⟩ := h (shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str p)).j y w)
    have h3 : l (hatV E X.L.emb q e) = e := DFunLike.congr_fun hl e
    have h4 := hΦ (h2.trans (map_zero _).symm)
    rw [he, embC_apply, h3] at h4
    rw [he, h4, map_zero]
    rfl

set_option maxHeartbeats 400000 in
/-- **The values at the points of the trivial cylinders**, as in `ChartData.exists_cylEval`; moreover they determine the form on the trivial cylinders, over all points of the chart with `r = 0` and the same map on the trivial cylinders. -/
theorem exists_cylEval_inj (K₀ : X.FormData) (hX : IsProperEmbedding E X.L.emb) {ι : Type} [Fintype ι] (Φ : Q → ι → ℝ) (hΦ : ∀ q, Injective (hatV E Φ q)) :
    ∃ Λ : Building.CylPt (X.glued X.center X.center_mem) → X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ),
      (∀ (K : X.FormData) (p : X.Sp 0) (hp : p ∈ X.O), (∀ m, p.1.1 m = 0) → (∀ y, X.B.IsTrivialCyl y → (X.glued p hp).data.IsTrivialCyl (pr p y)) → ∀ ξ : X.Fm.levelSub (K.model.fib ⟨p, hp⟩) 0,
        (∀ z, (X.glued p hp).data.IsTrivialCyl z → (K.fibreEquiv₀ ⟨p, hp⟩ (m := 0) (Nat.zero_le 1) ξ).1 z = 0) → ∀ z, Λ z ξ.1 = 0) ∧
      (∀ (K : X.FormData) (ξ : X.Fm.levelSub (K.model.fib ⟨X.center, X.center_mem⟩) 0) z, Λ z ξ.1 = hatV E Φ ((X.glued X.center X.center_mem).data.u z.1) ∘L (K.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) ξ).1 z.1) ∧
      (∀ (K : X.CRData) (v : X.Var 0) (e : Building.CylPt (X.glued X.center X.center_mem) → E2 →L[ℝ] ℝ × E), CylValue K v e → ∀ z,
        (z.1 ∉ ((X.glued X.center X.center_mem).ends δ).pts → Λ z (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 v) = hatV E Φ ((X.glued X.center X.center_mem).data.u z.1) ∘L e z) ∧
        (z.1 ∈ ((X.glued X.center X.center_mem).ends δ).pts → Λ z (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 v) = 0)) ∧
      ∀ (K : X.FormData) (p : X.Sp 0) (hp : p ∈ X.O), (∀ m, p.1.1 m = 0) → (∀ y, X.B.IsTrivialCyl y → y ∉ (endSystem δ X.hB).pts → (X.glued p hp).data.u (pr p y) = (X.glued X.center X.center_mem).data.u (pr X.center y)) → ∀ ξ : X.Fm.levelSub (K.model.fib ⟨p, hp⟩) 0,
        (∀ z, Λ z ξ.1 = 0) → ∀ y, X.B.IsTrivialCyl y → (K.fibreEquiv₀ ⟨p, hp⟩ (m := 0) (Nat.zero_le 1) ξ).1 (pr p y) = 0 := by
  classical
  have key : ∀ z : Building.CylPt (X.glued X.center X.center_mem), ∃ Λ : X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ), (z.1 ∈ ((X.glued X.center X.center_mem).ends δ).pts → Λ = 0) ∧
      (z.1 ∉ ((X.glued X.center X.center_mem).ends δ).pts → ∃ y, pr X.center y = z.1 ∧ X.B.IsTrivialCyl y ∧ y ∉ (endSystem δ X.hB).pts ∧ (∀ (ξ : X.Fm 0) (e : E2 →L[ℝ] ℝ × E),
        (∀ w, evF 0 y ξ (shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str X.center)).j y w) = embC X.L.emb J.Jtilde ((X.glued X.center X.center_mem).data.u z.1) (e (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center) y w))) →
          Λ ξ = hatV E Φ ((X.glued X.center X.center_mem).data.u z.1) ∘L e) ∧
        ∀ ξ : X.Fm 0, (∀ w, ∃ e, evF 0 y ξ w = embC X.L.emb J.Jtilde ((X.glued X.center X.center_mem).data.u z.1) e) → Λ ξ = 0 → evF 0 y ξ = 0) := fun z => by
    by_cases hz : z.1 ∈ ((X.glued X.center X.center_mem).ends δ).pts
    · exact ⟨0, fun _ => rfl, fun h => absurd hz h⟩
    · obtain ⟨y, hy, hyz⟩ := exists_pr X.center z.1
      obtain ⟨Λ, hΛ, hΛ'⟩ := exists_eval_inj hX Φ X.center hy ((X.glued X.center X.center_mem).data.u z.1) (hΦ _) (K₀.shiftJ_surjective X.center_mem y)
      exact ⟨Λ, fun h => absurd h hz, fun _ => ⟨y, hyz, (cyl_center y).1 (Eq.mpr (congrArg _ hyz) z.2), fun h => hz (Eq.mp (congrArg (· ∈ ((X.glued X.center X.center_mem).ends δ).pts) hyz) ((mem_pts_center y).2 h)), hΛ, hΛ'⟩⟩
  choose Λ h0 h1 using key
  refine ⟨Λ, fun K p hp hr hcyl ξ hξ z => ?_, fun K ξ z => ?_, fun K v e he z => ⟨fun hz => ?_, fun hz => by rw [h0 z hz]; rfl⟩, fun K p hp hr hu ξ hξ y hy => ?_⟩
  · by_cases hz : z.1 ∈ ((X.glued X.center X.center_mem).ends δ).pts
    · rw [h0 z hz]; rfl
    · obtain ⟨y, hyz, ht, -, h2, -⟩ := h1 z hz
      refine (h2 ξ.1 0 fun w => ?_).trans (ContinuousLinearMap.comp_zero _)
      rw [K.evF_eq_zero hp hr ht ξ (hξ _ (hcyl y ht))]
      exact (map_zero _).symm
  · by_cases hz : z.1 ∈ ((X.glued X.center X.center_mem).ends δ).pts
    · have h3 : (K.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) ξ).1 z.1 = 0 := (K.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) ξ).2.1.zero _ hz
      rw [h0 z hz, h3]
      exact (ContinuousLinearMap.comp_zero _).symm
    · obtain ⟨y, hyz, ht, -, h2, -⟩ := h1 z hz
      refine h2 ξ.1 _ fun w => ?_
      rw [← hyz]
      exact (K.fibreEquiv_apply ⟨X.center, X.center_mem⟩ Building.isLevel_zero (Nat.zero_le 1) ξ (cyl_mem_mid X.center_mem X.center_r ht) w).symm
  · obtain ⟨y, hyz, ht, hy, h2, -⟩ := h1 z hz
    exact h2 _ _ (he z y hy hyz)
  · by_cases hyp : y ∈ (endSystem δ X.hB).pts
    · exact (K.fibreEquiv₀ ⟨p, hp⟩ (m := 0) (Nat.zero_le 1) ξ).2.1.zero _ ((pr_mem_pts_cyl K hp hr hy).2 hyp)
    let z : Building.CylPt (X.glued X.center X.center_mem) := ⟨pr X.center y, (cyl_center y).2 hy⟩
    obtain ⟨y', hyz, -, -, -, h3⟩ := h1 z fun h => hyp ((mem_pts_center y).1 h)
    obtain rfl : y' = y := by
      obtain ⟨f, hf⟩ := X.exists_isoCenter
      exact f.φ.injective ((hf y').trans (hyz.trans (hf y).symm))
    have hfe := fun w => K.fibreEquiv_apply ⟨p, hp⟩ Building.isLevel_zero (Nat.zero_le 1) ξ (cyl_mem_mid hp hr hy) w
    have hu' := hu y' hy hyp
    have h4 : evF 0 y' ξ.1 = 0 := h3 ξ.1 (fun w => by
      obtain ⟨v, rfl⟩ := K.shiftJ_surjective hp y' w
      exact ⟨_, (hfe v).symm.trans (congrArg (fun q => embC X.L.emb J.Jtilde q _) hu')⟩) (hξ z)
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := (MultiDisks.D_bijective (X.𝓕.agrees_parO p) (cyl_mem_dom hp hr hy)).2 w
    have h5 := (hfe v).trans (DFunLike.congr_fun h4 _)
    exact hX.hatV_injective _ ((congrArg Prod.fst h5).trans (map_zero _).symm)

end ChartData

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} {D : PreChart δ B hB L R} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- **The values of the forms at the points of the trivial cylinders**, as in `ChartData.exists_cylMaps`; moreover they determine the form on the trivial cylinders, over all points of the chart with `r = 0` and the same map on the trivial cylinders. -/
theorem ChartData.exists_cylMaps_inj {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) (S : D.Dom hβ) (K : (D.chart S).CRData) (hs : (D.chart S).v₀ ∈ (ZSp δ (D.chart S).hB (D.chart S).N).smooth) (p : (D.chart S).O) (hpc : p = ⟨(D.chart S).center, (D.chart S).center_mem⟩) :
    ∃ Λ : CylPt ((D.chart S).glued p.1 p.2) → (D.chart S).Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ),
      (∀ q : (D.chart S).O, (∀ m, q.1.1.1 m = 0) → (∀ y, B.IsTrivialCyl y → ((D.chart S).glued q.1 q.2).data.IsTrivialCyl (ChartData.pr (X := D.chart S) q.1 y)) → ∀ ξ : (D.chart S).Fm.levelSub (K.model.fib q) 0,
        (∀ z, ((D.chart S).glued q.1 q.2).data.IsTrivialCyl z → (K.fibreEquiv₀ q (m := 0) (Nat.zero_le 1) ξ).1 z = 0) → ∀ z, Λ z ξ.1 = 0) ∧
      (∀ (ξ : (D.chart S).Fm.levelSub (K.model.fib p) 0) z, Λ z ξ.1 = hatV E Φ (((D.chart S).glued p.1 p.2).data.u z.1) ∘L (K.fibreEquiv₀ p (m := 0) (Nat.zero_le 1) ξ).1 z.1) ∧
      ((∀ z, ((D.chart S).glued p.1 p.2).data.IsTrivialCyl z → ((D.chart S).glued p.1 p.2).crSection δ z = 0) → ∀ v : (D.chart S).Var 0, ∃ e₁ : ((D.chart S).glued p.1 p.2).mu δ 0,
        ∀ z, Λ z (scDeriv (E := (D.chart S).Var) (F := (D.chart S).Fm) (D.chart S).varDom (fun u => K.s ((D.chart S).var u)) 0 v) = hatV E Φ (((D.chart S).glued p.1 p.2).data.u z.1) ∘L e₁.1 z.1) ∧
      (S.OntoCyl K 𝒜 → ∀ d : CylDatum ((D.chart S).glued p.1 p.2) 𝒜, ∃ v : (D.chart S).Var 0,
        (∀ (I' : Type) (_ : Fintype I') (Y' : I' → NodalSurface 0) (C : BuildingData H (NodedSurface.sigma Y')) (hC : C.IsBuilding 3 (δ.δ 0).δ) (ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (𝔮 : D.Part hC ε) (S' : 𝔮.D'.Dom hβ),
          scDeriv (E := (D.chart S).Var) (F := (𝔮.D'.chart S').Sp) (𝔮.varbDom S S') (𝔮.varb S S') 0 v = 0) ∧
        d.IsValue fun z => Λ z (scDeriv (E := (D.chart S).Var) (F := (D.chart S).Fm) (D.chart S).varDom (fun u => K.s ((D.chart S).var u)) 0 v)) ∧
      ∀ q : (D.chart S).O, (∀ m, q.1.1.1 m = 0) → (∀ y, B.IsTrivialCyl y → y ∉ (endSystem δ (D.chart S).hB).pts → ((D.chart S).glued q.1 q.2).data.u (ChartData.pr (X := D.chart S) q.1 y) = ((D.chart S).glued (D.chart S).center (D.chart S).center_mem).data.u (ChartData.pr (X := D.chart S) (D.chart S).center y)) →
        ∀ ξ : (D.chart S).Fm.levelSub (K.model.fib q) 0, (∀ z, Λ z ξ.1 = 0) → ∀ y, B.IsTrivialCyl y → (K.fibreEquiv₀ q (m := 0) (Nat.zero_le 1) ξ).1 (ChartData.pr (X := D.chart S) q.1 y) = 0 := by
  subst hpc
  obtain ⟨Λ, h1, h2, h3, h5⟩ := ChartData.exists_cylEval_inj (X := D.chart S) K.toFormData K.proper Φ fun q => 𝒜.emb.hatV_injective q
  refine ⟨Λ, fun q hr ht ξ hξ => h1 K.toFormData q.1 q.2 hr ht ξ hξ, fun ξ z => h2 K.toFormData ξ z, fun h0 v => ?_, fun hO d => ?_, fun q hr hu ξ hξ => h5 K.toFormData q.1 q.2 hr hu ξ hξ⟩
  · obtain ⟨e₁, he⟩ := K.exists_cylValue hs h0 v
    refine ⟨e₁, fun z => ?_⟩
    by_cases hz : z.1 ∈ (((D.chart S).glued (D.chart S).center (D.chart S).center_mem).ends δ).pts
    · rw [(h3 K v _ he z).2 hz, e₁.2.1.zero _ hz]
      exact (ContinuousLinearMap.comp_zero _).symm
    · exact (h3 K v _ he z).1 hz
  · obtain ⟨v, hv, e, he, hd⟩ := hO d
    exact ⟨v, hv, hd.of_off (fun z hz => (h3 K v e he z).1 hz) fun z hz => (h3 K v e he z).2 hz⟩

end SFT
