import SFT.Lift.LocallyConstant
import SFT.Perturbation.VisibleLimitsLift
import SFT.Perturbation.VisibleLimitsFinal
import SFT.Perturbation.CollarExistsRatio
import SFT.Building.IndexGlueC1

/-!
# The isomorphism of visible limits, on points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 12.3 and §18.1.

* `exists_iso_tau`: the glued buildings of `x` and `τ(x)` are isomorphic by `[y] ↦ [y]`.
* **`ChartData.exists_iso_of_visible_points`**: the isomorphism `F` of `ChartData.exists_iso_of_visible` for given maps `e_n`, with its values: for points `v_n → v`, `v` off the discs and not a puncture, there are points `y_n → y`
  with `e_n[y_n] = [v_n]` and `F[y] = [v]`, and the points `[y_n]` are not in the hidden parts.
* `ChartData.SmoothFamilyAt.exists_tendsto`, `ChartData.IsSmoothGerm.exists_tendsto`: along a core-smooth family `Φ_t` and for `t_n → t₀`, `y_n → y`, `y` not nodal, `Φ_{t_n}[y_n] = [y'_n]` with `y'_n → y'`, `Φ_{t₀}[y] = [y']`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

section Tau

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0}

/-- `glue_congr` with the isomorphism `[q] ↦ [q]`. -/
theorem glue_congr_points {𝒟 : MultiDisks Y} (B₀ : BuildingData H (NodedSurface.sigma Y)) {a a' : MultiPar Y} (e : a' = a) {r : Fin B₀.top → ℝ} {k : ∀ c, AlmostComplexStructure E2 (Y c).S}
    (hk : ∀ c, (𝒟 c).AgreesOn (k c)) {f : (𝒟.glued a hk).S → ℝ} {u : (𝒟.glued a hk).S → Q} {f' : (𝒟.glued a' hk).S → ℝ} {u' : (𝒟.glued a' hk).S → Q}
    (h : ∀ q ∈ 𝒟.dom a, 𝒟.proj a hk q ∉ (B₀.glue 𝒟 a r hk f u).punct → f' (𝒟.proj a' hk q) = f (𝒟.proj a hk q) ∧ u' (𝒟.proj a' hk q) = u (𝒟.proj a hk q)) :
    ∃ F : (𝒟.glued a hk).Iso (𝒟.glued a' hk), (B₀.glue 𝒟 a r hk f u).Rel ((B₀.glue 𝒟 a' r hk f' u').pull F) ∧ ∀ q, F.φ (𝒟.proj a hk q) = 𝒟.proj a' hk q := by
  subst e
  have key : ∀ ζ ∉ (B₀.glue 𝒟 a' r hk f u).punct, f' ζ = f ζ ∧ u' ζ = u ζ := fun ζ hζ => by
    obtain ⟨q, hq, rfl⟩ := MultiDisks.exists_rep hk ζ
    exact h q hq hζ
  have r1 : (B₀.glue 𝒟 a' r hk f u).Rel (B₀.glue 𝒟 a' r hk f' u') :=
    ⟨rfl, rfl, rfl, rfl, rfl, fun ζ hζ => (key ζ hζ).2, 0, fun ζ hζ => (key ζ hζ).1.trans (add_zero _).symm⟩
  exact ⟨NodedSurface.Iso.refl _, by rw [BuildingData.pull_refl]; exact r1, fun _ => rfl⟩

variable {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {𝔅 : BuildingDisks B} {L : BaseLoops B N}

/-- **The glued buildings of `x` and `τ(x)` are isomorphic by `[q] ↦ [q]`**, if the glued map of `x` has values in `ℝ × Q`. -/
theorem exists_iso_tau {β : ℝ → ℝ} {hβ : IsCutoff β} {x : (GSp δ hB N) 0} (hx : x ∈ tauDom hβ 𝔅 L hB) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))
    (hv : ∀ ζ ∉ (glueBuilding β 𝔅 L hk x).punct, (glueMap β 𝔅 L hk x ζ).2 ∈ range L.emb) {y : (GSp δ hB N) 0} (hy : y = tau hβ 𝔅 L hB x) :
    ∃ F : (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).Iso (MultiDisks.glued 𝔅.𝒟 (gluePar y) hk), (glueBuilding β 𝔅 L hk x).Rel ((glueBuilding β 𝔅 L hk y).pull F) ∧ ∀ q, F.φ (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk q) = MultiDisks.proj 𝔅.𝒟 (gluePar y) hk q := by
  subst hy
  have hx' := mem_glueDom_of_tauDom hx
  have hϑ : angleOf δ 𝔅 hB (tau hβ 𝔅 L hB x).2.2 = angleOf δ 𝔅 hB x.2.2 := by
    have h1 : ∀ z, ((ZSp.par (tauV hβ 𝔅 L hB x)).1 z).2.2.2 = ((ZSp.par x.2.2).1 z).2.2.2 := fun z => by rw [par_tauV]; rfl
    funext z z'
    simp only [angleOf, tau_v, h1]
  have hB₀ : withAngles δ B 𝔅 hB (tau hβ 𝔅 L hB x).2.2 = withAngles δ B 𝔅 hB x.2.2 := by rw [withAngles, withAngles, hϑ]
  have key : ∀ B₀ : BuildingData H (NodedSurface.sigma Y), ∀ e : B₀ = withAngles δ B 𝔅 hB x.2.2, ∀ r : Fin B₀.top → ℝ, HEq r x.1 →
      ∃ F : (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).Iso (MultiDisks.glued 𝔅.𝒟 (gluePar (tau hβ 𝔅 L hB x)) hk), (glueBuilding β 𝔅 L hk x).Rel
        ((B₀.glue 𝔅.𝒟 (gluePar (tau hβ 𝔅 L hB x)) r hk (fun ζ => (glueMap β 𝔅 L hk (tau hβ 𝔅 L hB x) ζ).1) (glueQ β 𝔅 L hk (tau hβ 𝔅 L hB x))).pull F) ∧
        ∀ q, F.φ (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk q) = MultiDisks.proj 𝔅.𝒟 (gluePar (tau hβ 𝔅 L hB x)) hk q := by
    rintro _ rfl r hr
    obtain rfl := eq_of_heq hr
    refine glue_congr_points _ (gluePar_tau hβ) hk (fun q hq hq' => ?_)
    have h1 : q ∉ B.punct := fun h => hq' ((glueBuilding_mem_punct hx' hq).2 h)
    have h2 := glueAt_tau hβ hk (L := L) hx hq h1
    exact ⟨congrArg Prod.fst h2, glueQ_eq hk ((congrArg Prod.snd h2).trans (emb_glueQ hk (hv _ hq')).symm)⟩
  exact key _ hB₀ x.1 HEq.rfl

end Tau

namespace ChartData

variable {X X' : ChartData δ}

theorem mem_nodalPts_pr {p : X.Sp 0} {c : X.I} {y : (X.Y c).S} (hy : y ∈ General.nodalPts (X.Y c)) (h0 : (gluePar p.1 c).at' ⟨y, hy⟩ = 0) :
    pr p ⟨c, y⟩ ∈ (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).nodalPts := by
  exact mem_nodalPts_sigma.2 ((mem_nodalPts_glueC (X.𝓕.agrees_parO p c)).2 ⟨⟨y, hy⟩, h0, rfl⟩)

/-- **The isomorphism of `exists_iso_of_visible`, with its values**: if the maps `e_n : Ψ(p_n) → Ψ'(p'_n)` agree off the parts of depth `ℓ_n → ∞`, then for points `v_n → v`, `v` off the discs and not a puncture, there are points `y_n → y` with
`e_n[y_n] = [v_n]` and `F[y] = [v]`; the points `[y_n]` are not in the hidden parts. -/
theorem exists_iso_of_visible_points [CompactSpace Q] {ι : Type} {𝒰 : Ultrafilter ι} {p : ι → X.Sp 0} (hp : ∀ n, p n ∈ X.O) {q : X.Sp 0} (hq : q ∈ X.O) (hl : Tendsto p 𝒰 (𝓝 q))
    {p' : ι → X'.Sp 0} (hp' : ∀ n, p' n ∈ X'.O) {q' : X'.Sp 0} (hq' : q' ∈ X'.retr.U) (h : GlueTendsto 𝒰 (fun n => (p' n).1) q'.1) (h' : Tendsto (fun n => (p' n).2) 𝒰 (𝓝 q'.2))
    {ℓ : ι → ℝ} (hℓ : Tendsto ℓ 𝒰 atTop) (e : ∀ n, (glued (p n) (hp n)).dom.Iso (glued (p' n) (hp' n)).dom)
    (hi : ∀ᶠ n in 𝒰, BuildingData.AgreesAlong (e n) (glued (p n) (hp n)).data (glued (p' n) (hp' n)).data (hidden (p n) (ℓ n)))
    (hO : X'.retr q' ∈ X'.O) (hinv : (glued (X'.retr q') hO).inv = (glued q hq).inv) :
    ∃ F : Building.Iso (glued q hq) (glued (X'.retr q') hO), ∀ c' (v : (X'.Y c').S), v ∉ (X'.𝓕.S.G c').𝒟.union → (⟨c', v⟩ : (NodedSurface.sigma X'.Y).S) ∉ X'.B.punct → ∀ v' : ι → (X'.Y c').S, Tendsto v' 𝒰 (𝓝 v) →
      ∃ (c : X.I) (y : (X.Y c).S) (y' : ι → (X.Y c).S), (⟨c, y⟩ : (NodedSurface.sigma X.Y).S) ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar q.1) ∧ y ∉ General.nodalPts (X.Y c) ∧ Tendsto y' 𝒰 (𝓝 y) ∧
        F.φ.φ (pr q ⟨c, y⟩) = pr (X'.retr q') ⟨c', v⟩ ∧ ∀ᶠ n in 𝒰, (e n).φ (pr (p n) ⟨c, y' n⟩) = pr (p' n) ⟨c', v' n⟩ ∧ pr (p n) ⟨c, y' n⟩ ∉ hidden (p n) (ℓ n) := by
  obtain ⟨h1, h2, h3, h4⟩ := retr_eq_tau hp' hq' h
  have h5 : X'.𝓕.famPar (X'.retr q') = X'.𝓕.famPar q' := funext fun c => Prod.ext (funext fun e => by
    change glPar (X'.retr q').1 _ = glPar q'.1 _
    rw [h3]; exact glPar_tau X'.hβ _) (by rw [h3]; rfl)
  have S' := glueSeq_of_weak hp' h1 h5 (mem_glueDom_of_tauDom h2) h h' (h4 _)
  obtain ⟨T, hT, hTv⟩ := exists_iso_tau h2 (X'.𝓕.agrees_parO (X'.retr q')) (h4 _) (congrArg Prod.fst h3)
  have hb' : (glueBuilding X'.β X'.𝓕.𝔅 X'.L (X'.𝓕.agrees_parO (X'.retr q')) q'.1).IsBuilding 3 (δ.δ 0).δ := by
    obtain ⟨h, -⟩ := glueBuilding_tau h2 (X'.𝓕.agrees_parO (X'.retr q')) (h4 _) (by
      have h6 := isBuilding h1
      have h7 : (X'.retr q').1 = tau X'.hβ X'.𝓕.𝔅 X'.L X'.hB q'.1 := congrArg Prod.fst h3
      rwa [h7] at h6)
    exact h
  let Φ' : Building.Iso (⟨_, _, hb'⟩ : Building H 3 (δ.δ 0).δ) (glued (X'.retr q') hO) := Building.Iso.ofRel (α := ⟨_, _, hb'⟩) (β := glued (X'.retr q') hO) T hT
  have h8 := Building.partInv_eq_of_inv ((Building.inv_iso Φ' le_rfl (δ.δ 0).pos (δ.δ 0).lt).symm.trans hinv)
  obtain ⟨F, hF, hFv⟩ := (glueSeq_of_tendsto hp hq hl).exists_iso_of_visible_lift X.hβ X'.hβ S' (isBuilding hq) hb' hℓ e (hi.mono fun n he => ⟨isBuilding (hp n), isBuilding (hp' n), he⟩) h8.1 h8.2
  refine ⟨(Building.Iso.ofRel (α := glued q hq) (β := ⟨_, _, hb'⟩) F hF).trans Φ', fun c' v hv hvp v' hv' => ?_⟩
  have hdom : (⟨c', v⟩ : (NodedSurface.sigma X'.Y).S) ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar q'.1) := MultiDisks.core_subset_dom (mem_dom_of_core hv q')
  have hv2 : v ∉ (X'.𝓕.𝔅.𝒟 c').union := by rw [X'.𝓕.discs]; exact hv
  have hn : (X'.𝓕.𝔅.𝒟 c').proj (gluePar q'.1 c') v ∉ General.nodalPts ((X'.𝓕.𝔅.𝒟 c').glueC (gluePar q'.1 c') _ (X'.𝓕.agrees_parO (X'.retr q') c')) := fun h => by
    obtain ⟨x, h0, hx⟩ := (mem_nodalPts_glueC _).1 h
    have h9 : (⟨c', v⟩ : (NodedSurface.sigma X'.Y).S) = ⟨c', x.1⟩ := MultiDisks.eq_of_proj_eq (X'.𝓕.agrees_parO (X'.retr q')) (mem_dom_of_core hv q') ((nodal_mem_dom_iff x).2 h0) (congrArg (Sigma.mk c') hx.symm)
    exact hv2 (mem_union.2 ⟨x, (sigma_mk_injective (β := fun c => (X'.Y c).S) h9) ▸ self_mem_cdisk x zero_le_one⟩)
  obtain ⟨c, t, ξ, y, y', k1, k2, k3⟩ := hFv c' _ _ v v' (isLift_of_notMem_union (𝒰 := 𝒰) (a := gluePar q'.1 c') (aa := fun n => gluePar (p' n).1 c') hv2 hv') hn (fun h => hvp ((glueBuilding_mem_punct (mem_glueDom_of_tauDom h2) hdom).1 h))
  have k4 : pr q ⟨c, y⟩ = ⟨c, ξ⟩ := congrArg (Sigma.mk c) k3.proj
  have k7 : T.φ (F.φ (pr q ⟨c, y⟩)) = pr (X'.retr q') ⟨c', v⟩ := (congrArg T.φ ((congrArg F.φ k4).trans k2)).trans (hTv ⟨c', v⟩)
  have k8 : (⟨c, y⟩ : (NodedSurface.sigma X.Y).S) ∉ X.B.punct := fun hy => by
    have m1 := (pr_mem_punct hq k3.dom).2 hy
    have m2 := (((Building.Iso.ofRel (α := glued q hq) (β := ⟨_, _, hb'⟩) F hF).trans Φ').punct_iff _).2 m1
    have m3 : pr (X'.retr q') ⟨c', v⟩ ∈ (glued (X'.retr q') hO).data.punct := k7 ▸ m2
    exact hvp ((pr_mem_punct hO (MultiDisks.core_subset_dom (mem_dom_of_core hv (X'.retr q')))).1 m3)
  obtain ⟨K, hK, hKc, hKs⟩ := exists_mem_nhds_isClosed_subset (X.hB.finite_punct.isClosed.isOpen_compl.mem_nhds k8)
  obtain ⟨ℓ₀, hℓ₀⟩ := Perturbation.exists_discPart_disjoint (X := X.Srf) X.hB.finite_punct (fun z _ => X.isHolChart_discs z) hKc fun z hz h => hKs h hz
  have k9 : Tendsto (fun n => (⟨c, y' n⟩ : (NodedSurface.sigma X.Y).S)) 𝒰 (𝓝 ⟨c, y⟩) := ((continuous_sigmaMk (σ := fun c => (X.Y c).S) (i := c)).tendsto y).comp k3.lim
  refine ⟨c, y, y', k3.dom, fun hy => ?_, k3.lim, k7, ?_⟩
  · have k5 := mem_nodalPts_pr (p := q) hy (k3.node ⟨y, hy⟩ rfl).1
    rw [k4] at k5
    have k6 : F.φ _ ∈ NodedSurface.nodalPts _ := (Set.ext_iff.1 F.preimage_nodalPts _).2 k5
    rw [k2] at k6
    exact hn (mem_nodalPts_sigma.1 k6)
  · filter_upwards [k1, k3.eq, k3.mem, k9.eventually hK, hℓ.eventually_ge_atTop ℓ₀] with n a1 a2 a3 a4 a5
    exact ⟨(congrArg (e n).φ (congrArg (Sigma.mk c) a2.symm)).trans a1, fun h => hℓ₀ _ a4 (discPart_anti _ _ a5 (h _ a3 rfl))⟩

/-- **The values of a core-smooth family of isomorphisms are continuous**, on points which are not nodal: if `t_n → t₀` and `y_n → y`, then `Φ_{t_n}[y_n] = [y'_n]` with `y'_n → y'` and `Φ_{t₀}[y] = [y']`. -/
theorem SmoothFamilyAt.exists_tendsto {T : Type*} [TopologicalSpace T] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {θ : T → W} {t₀ : T}
    {p : T → X.Sp 0} {p' : T → X'.Sp 0} {hp : ∀ t, p t ∈ X.O} {hp' : ∀ t, p' t ∈ X'.O} {Φ : ∀ t, Building.Iso (glued (p t) (hp t)) (glued (p' t) (hp' t))}
    (h : SmoothFamilyAt θ p p' (isoRel Φ) t₀) (hθ : ContinuousAt θ t₀) {c : X.I} {y : (X.Y c).S} (hy : (⟨c, y⟩ : (NodedSurface.sigma X.Y).S) ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (p t₀).1)) (hn : y ∉ General.nodalPts (X.Y c)) :
    ∃ (c' : X'.I) (y' : (X'.Y c').S), (⟨c', y'⟩ : (NodedSurface.sigma X'.Y).S) ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (p' t₀).1) ∧ (Φ t₀).φ.φ (pr (p t₀) ⟨c, y⟩) = pr (p' t₀) ⟨c', y'⟩ ∧
      ∀ {ι : Type} {𝒰 : Filter ι} {t : ι → T} {q : ι → (X.Y c).S}, Tendsto t 𝒰 (𝓝 t₀) → Tendsto q 𝒰 (𝓝 y) → ∃ q' : ι → (X'.Y c').S, Tendsto q' 𝒰 (𝓝 y') ∧
        ∀ᶠ n in 𝒰, (⟨c', q' n⟩ : (NodedSurface.sigma X'.Y).S) ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (p' (t n)).1) ∧ (Φ (t n)).φ.φ (pr (p (t n)) ⟨c, q n⟩) = pr (p' (t n)) ⟨c', q' n⟩ := by
  obtain ⟨e, h1, h2⟩ := smoothFamilyAt_iff.1 h
  obtain ⟨F, a1, a2, a3⟩ := (h2 c).lifts y ((mem_dom_piece (hp t₀)).1 hy) hn
  let G : W × (X.Y c).S → (NodedSurface.sigma X'.Y).S := fun q => ⟨e c, F q⟩
  have hG : ∀ᶠ q in 𝓝 (t₀, y), G (θ q.1, q.2) ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (p' q.1).1) ∧ isoRel Φ q.1 ⟨c, q.2⟩ (G (θ q.1, q.2)) := by
    filter_upwards [a3, (continuousAt_fst (p := (t₀, y))).eventually h1] with q b1 b2
    exact lift_spec (b2 c) b1.1 b1.2
  have hF : Tendsto F (𝓝 (θ t₀, y)) (𝓝 (F (θ t₀, y))) := a1.self_of_nhds.continuousAt.tendsto
  refine ⟨e c, F (θ t₀, y), hG.self_of_nhds.1, hG.self_of_nhds.2, ?_⟩
  intro ι 𝒰 t q ht hq
  have h4 : Tendsto (fun n => (t n, q n)) 𝒰 (𝓝 (t₀, y)) := ht.prodMk_nhds hq
  have h5 : Tendsto (fun n => (θ (t n), q n)) 𝒰 (𝓝 (θ t₀, y)) := (hθ.tendsto.comp ht).prodMk_nhds hq
  exact ⟨fun n => F (θ (t n), q n), hF.comp h5, h4.eventually hG⟩

/-- The same for the germs of transitions. -/
theorem IsSmoothGerm.exists_tendsto {hX : X.IsFull} {hX' : X'.IsFull} {Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')} {S : Set X.Space} (h : IsSmoothGerm hX hX' Φ S) {x₀ : X.Space} (hx : x₀ ∈ S)
    {c : X.I} {y : (X.Y c).S} (hy : (⟨c, y⟩ : (NodedSurface.sigma X.Y).S) ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (trSrc (Φ x₀)).down.1.1)) (hn : y ∉ General.nodalPts (X.Y c)) :
    ∃ (c' : X'.I) (y' : (X'.Y c').S), (⟨c', y'⟩ : (NodedSurface.sigma X'.Y).S) ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (trTgt (Φ x₀)).down.1.1) ∧
      (trIso (Φ x₀)).φ.φ (pr (trSrc (Φ x₀)).down.1 ⟨c, y⟩) = pr (trTgt (Φ x₀)).down.1 ⟨c', y'⟩ ∧
      ∀ {ι : Type} {𝒰 : Filter ι} {t : ι → X.Space} {q : ι → (X.Y c).S}, Tendsto t 𝒰 (𝓝 x₀) → Tendsto q 𝒰 (𝓝 y) → ∃ q' : ι → (X'.Y c').S, Tendsto q' 𝒰 (𝓝 y') ∧
        ∀ᶠ n in 𝒰, (⟨c', q' n⟩ : (NodedSurface.sigma X'.Y).S) ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar (trTgt (Φ (t n))).down.1.1) ∧
          (trIso (Φ (t n))).φ.φ (pr (trSrc (Φ (t n))).down.1 ⟨c, q n⟩) = pr (trTgt (Φ (t n))).down.1 ⟨c', q' n⟩ := by
  obtain ⟨N, hN, hxN, -, P, i1, i2, i3, θ, hθ, h3⟩ := h x₀ hx
  have hc : ContinuousAt (fun x : X.Space => θ x.down.1) x₀ := continuousAt_of_quad hN (continuousOn_of_isScSmooth hθ) hxN
  exact SmoothFamilyAt.exists_tendsto (Φ := fun x => trIso (Φ x)) (h3 x₀ hx hxN) hc hy hn

end ChartData

end SFT
