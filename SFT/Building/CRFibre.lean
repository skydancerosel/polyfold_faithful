import SFT.Building.CRBuilding

/-!
# The section and the Cauchy–Riemann forms of the glued buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.4, 11.1 to 11.3 and §18.3; blueprint for the stable buildings, 15.1 and 15.2.

* `ExtendsJ L J 𝒥`: `𝒥` extends `J̃` from `ℝ × Q`; **`exists_isCRField`**: there is a smooth extension, and the trivial cylinders at the punctures are solutions for it.
* `d_gluedAt`: where the glued map has values in `ℝ × Q`, `T w_x = T(id × Φ) ∘ T ũ ∘ Tπ`, `ũ` the map of the glued building, `π` the projection to the glued surface.
* **`gluedCR_shiftJ`**: with `g = χ⁻¹` the values of `exists_crSection` at `χ(v)` are those of `½ (T ũ + J̃ T ũ j)` at `Tπ(v)`.
* **`mem_gluedFib_of_ev`**, **`fibreEquiv_eq_crSection`**: a form with these values is in the fibre of the model bundle over `x`, and `fibreEquiv` maps it to the Cauchy–Riemann form
  of the glued building.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

/-! ## 1. The extension of `J̃` -/

variable (J) in
/-- **`𝒥` extends `J̃`**: `𝒥(Φ(q)) v̂ = (J̃ v)^` for `v ∈ ℝ × T_qQ`. -/
def ExtendsJ (L : BaseLoops B N) (𝒥 : RN N → Tgt N →L[ℝ] Tgt N) : Prop := ∀ q v, 𝒥 (L.emb q) (hatV E L.emb q v) = hatV E L.emb q (J.Jtilde q v)

variable (J) in
/-- **There is a smooth extension of `J̃`, and the trivial cylinders at the punctures are solutions for it.** -/
theorem exists_isCRField {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀) (L : BaseLoops B N) (hΦ : IsProperEmbedding E L.emb) :
    ∃ 𝒥 : RN N → Tgt N →L[ℝ] Tgt N, IsCRField L 𝒥 ∧ ExtendsJ J L 𝒥 := by
  obtain ⟨𝒥, h1, h2, h3⟩ := IsReebOrbit.exists_extension J hΦ
  refine ⟨𝒥, ⟨h1, fun z hz u => ?_⟩, fun q v => by rw [hatV_apply, hatV_apply]; exact h2 q v.1 v.2⟩
  obtain ⟨P, hP⟩ := hB.exists_orbit hz
  obtain ⟨γ, hγ, e⟩ := L.mem z P hP
  have h4 := h3 P.1 P.2 γ hγ u
  have e1 : perOf B z = P.1.T := by rw [perOf, hP]; rfl
  have e2 : covOf B z = P.1.k := by rw [covOf, hP]; rfl
  rw [e, e1, e2]
  exact h4

lemma ExtendsJ.sq {L : BaseLoops B N} {𝒥 : RN N → Tgt N →L[ℝ] Tgt N} (h : ExtendsJ J L 𝒥) (q : Q) (v : ℝ × E) :
    𝒥 (L.emb q) (𝒥 (L.emb q) (hatV E L.emb q v)) = -hatV E L.emb q v := by
  rw [h, h]
  exact (congrArg _ (J.toCylJ.sq q v)).trans (map_neg _ _)

/-- The Cauchy–Riemann form is anti-linear. -/
lemma crSection_anti {α : Building H 3 (δ.δ 0).δ} {y : α.dom.S} (h1 : y ∉ α.data.punct) (h2 : y ∉ α.dom.nodalPts) (v : E2) :
    α.crSection δ y (α.dom.j.J y v) = -J.Jtilde (α.data.u y) (α.crSection δ y v) := by
  rw [Building.crSection_apply h1 h2, Building.crSection_apply h1 h2, EndBundle.J_J, map_neg, map_neg, map_smul, map_add]
  refine Eq.trans ?_ (congrArg (fun z => -((1 / 2 : ℝ) • (J.Jtilde (α.data.u y) (α.dom.tmap α.data.a α.data.u y v) + z))) (J.toCylJ.sq (α.data.u y) _).symm)
  rw [← smul_neg]
  congr 1; abel

/-! ## 2. The derivative of the glued map -/

section Glued

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))
  {x : (GSp δ hB N) 0} (hx : x ∈ hatDom hB) (hkg : IsGoodStructure B k) (h : (glueBuilding β 𝔅 L hk x).IsBuilding 3 (δ.δ 0).δ)
  (hA : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → wAt 𝔅 L hB hk x β y ∈ range L.emb)

include hx hkg h in
/-- The images of the points off the points with weights are such points. -/
lemma proj_notMem {y : (NodedSurface.sigma Y).S} (hy : y ∉ (endSystem δ hB).pts) (hym : y ∈ (𝔅.necks hB).mid (hatPar x)) :
    MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y ∉ (glueBuilding β 𝔅 L hk x).punct ∧ MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y ∉ (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).nodalPts := by
  have G := neckGluing_building 𝔅 L hB hk hx hkg.free h
  have h1 := fun h1 => hy ((G.pts y (Necks.NeckGluing.mid_subset (hatPar_mem hx) hym)).1 h1)
  exact not_or.1 fun h2 => h1 ((h.mem_pts _).2 h2)

include hx hkg h hA in
/-- **`T w_x = T(id × Φ) ∘ T ũ ∘ Tπ`** at the points with `s < R/2 + 1`. -/
theorem d_gluedAt {y : (NodedSurface.sigma Y).S} (hy : y ∉ (endSystem δ hB).pts) (hym : y ∈ (𝔅.necks hB).mid (hatPar x)) (v : E2) :
    (NodedSurface.sigma Y).d (gluedAt 𝔅 L hB β hk x) y v = hatV E L.emb (glueQ β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y))
      ((MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).tmap (glueBuilding β 𝔅 L hk x).a (glueBuilding β 𝔅 L hk x).u (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) (MultiDisks.D 𝔅.𝒟 (gluePar x) hk y v)) := by
  let _ := hB.fintypeFree
  set π := MultiDisks.proj 𝔅.𝒟 (gluePar x) hk with hπ
  obtain ⟨h1, h2⟩ := proj_notMem (β := β) 𝔅 L hB hk hx hkg h hy hym
  have hd : y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) := below_eq_dom 𝔅 hB hx ▸ Necks.NeckGluing.mid_subset (hatPar_mem hx) hym
  have h3 := (h.contMDiffAt_a le_rfl h1 h2).mdifferentiableAt one_ne_zero
  have h4 := (h.contMDiffAt_u le_rfl h1 h2).mdifferentiableAt one_ne_zero
  obtain ⟨h5, h6⟩ := d_emb L.smooth h3 h4
  have h7 : gluedAt 𝔅 L hB β hk x =ᶠ[𝓝 y] (fun ζ => ((glueBuilding β 𝔅 L hk x).a ζ, L.emb ((glueBuilding β 𝔅 L hk x).u ζ))) ∘ π := by
    filter_upwards [(Necks.isOpen_below (Necks.NeckGluing.mid_pos (hatPar_mem hx))).mem_nhds hym, (endSystem δ hB).finite_pts.isClosed.isOpen_compl.mem_nhds hy] with y' h8 h9
    exact Prod.ext rfl (emb_glueQ hk (hA y' h9 (mid_subset_kept 𝔅 hB hx h8))).symm
  have h8 : (NodedSurface.sigma Y).d (gluedAt 𝔅 L hB β hk x) y = _ := (Filter.EventuallyEq.mfderiv_eq h7).trans (mfderiv_comp y h5 (MultiDisks.mdifferentiableAt_proj hk hd))
  exact (DFunLike.congr_fun h8 v).trans (DFunLike.congr_fun h6 _)

variable {𝒥 : RN N → Tgt N →L[ℝ] Tgt N} (hE : ExtendsJ J L 𝒥)

include hx hkg h hA hE in
/-- Hence `𝒥(w_x)² = -1` on the image of `T w_x`. -/
theorem sq_gluedAt {y : (NodedSurface.sigma Y).S} (hy : y ∉ (endSystem δ hB).pts) (hym : y ∈ (𝔅.necks hB).mid (hatPar x)) (v : E2) :
    𝒥 (gluedAt 𝔅 L hB β hk x y).2 (𝒥 (gluedAt 𝔅 L hB β hk x y).2 ((NodedSurface.sigma Y).d (gluedAt 𝔅 L hB β hk x) y v)) = -(NodedSurface.sigma Y).d (gluedAt 𝔅 L hB β hk x) y v := by
  have h1 : L.emb (glueQ β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)) = (gluedAt 𝔅 L hB β hk x y).2 := emb_glueQ hk (hA y hy (mid_subset_kept 𝔅 hB hx hym))
  rw [d_gluedAt 𝔅 L hB hk hx hkg h hA hy hym, ← h1, hE.sq]

/-! ## 3. The Cauchy–Riemann form of the glued building -/

include hx hkg h hA hE in
/-- **The values at `χ(v)`, for `g = χ⁻¹`**, are the values of `½ (T ũ + J̃ T ũ j)` at `Tπ(v)`, read in `(ℝ × ℝᴺ) ⊗ ℂ`. -/
theorem gluedCR_shiftJ {g : (NodedSurface.sigma Y).S → E2 →L[ℝ] E2} {y : (NodedSurface.sigma Y).S} (hg : ∀ v, g y (shiftJ (NodedSurface.sigma Y).j (MultiDisks.withK k).j y v) = v)
    (hy : y ∉ (endSystem δ hB).pts) (hym : y ∈ (𝔅.necks hB).mid (hatPar x)) (v : E2) :
    cxPair (X := NodedSurface.sigma Y) y (gluedCR 𝔅 L hB 𝒥 β hk g x y) (shiftJ (NodedSurface.sigma Y).j (MultiDisks.withK k).j y v) =
      embC L.emb J.Jtilde (glueQ β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y))
        ((gluedB 𝔅 L hB hk h).crSection δ (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) (MultiDisks.D 𝔅.𝒟 (gluePar x) hk y v)) := by
  set χ := shiftJ (NodedSurface.sigma Y).j (MultiDisks.withK k).j y with hχ
  obtain ⟨h1, h2⟩ := proj_notMem (β := β) 𝔅 L hB hk hx hkg h hy hym
  have hd : y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) := below_eq_dom 𝔅 hB hx ▸ Necks.NeckGluing.mid_subset (hatPar_mem hx) hym
  have hw : L.emb (glueQ β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y)) = (gluedAt 𝔅 L hB β hk x y).2 := emb_glueQ hk (hA y hy (mid_subset_kept 𝔅 hB hx hym))
  -- `g j χ = k`
  have e0 : ∀ v, (NodedSurface.sigma Y).j.J y (χ v) = χ ((MultiDisks.withK k).j.J y v) := fun v => (shiftJ_comp (j := (NodedSurface.sigma Y).j) (κ := (MultiDisks.withK k).j) y v).symm
  have e1 : ∀ v, g y ((NodedSurface.sigma Y).j.J y (χ v)) = (MultiDisks.withK k).j.J y v := fun v => (congrArg _ (e0 v)).trans (hg _)
  have e2 : ∀ v, gluedCR 𝔅 L hB 𝒥 β hk g x y (χ v) = hatV E L.emb (glueQ β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y))
      ((gluedB 𝔅 L hB hk h).crSection δ (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) (MultiDisks.D 𝔅.𝒟 (gluePar x) hk y v)) := fun v => by
    rw [gluedCR, crForm_apply, e1, hg, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, d_gluedAt 𝔅 L hB hk hx hkg h hA hy hym, d_gluedAt 𝔅 L hB hk hx hkg h hA hy hym,
      ← hw, hE, MultiDisks.D_J hk hd, Building.crSection_apply h1 h2, map_smul, map_add]
    rfl
  rw [cxPair_apply, e0, e2, e2, embC_apply]
  have e3 := crSection_anti (α := gluedB 𝔅 L hB hk h) h1 h2 (MultiDisks.D 𝔅.𝒟 (gluePar x) hk y v)
  refine Prod.ext rfl ((congrArg (hatV E L.emb _) ?_).trans (map_neg _ _))
  exact (congrArg _ (MultiDisks.D_J hk hd v)).trans e3

variable {Pr : RN N → Cx (RN N) →L[ℝ] Cx (RN N)} (hP : IsCxProj J.Jtilde L.emb Pr) {ξ : (formSc N δ hB) 0} (hρ : hatRho 𝔅 hB hβ (hatPar x) 0 ξ = ξ)
  {g : (NodedSurface.sigma Y).S → E2 →L[ℝ] E2} (hg : ∀ y v, g y (shiftJ (NodedSurface.sigma Y).j (MultiDisks.withK k).j y v) = v)
  (hξ : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).mid (hatPar x) → evF 0 y ξ = cxPair (X := NodedSurface.sigma Y) y (gluedCR 𝔅 L hB 𝒥 β hk g x y))

include hx hkg h hA hE hρ hg hξ

/-- The hat gluing of the form is the Cauchy–Riemann form of the glued building. -/
theorem ev_glueForms {ζ : (gluedB 𝔅 L hB hk h).dom.S} (hζ : ζ ∉ ((gluedB 𝔅 L hB hk h).ends δ).pts) (v : E2) :
    (((gluedB 𝔅 L hB hk h).ends δ).cxBundle (RN N)).ev le_rfl 0 ζ (glueForms hβ 𝔅 L hB hk hx hkg h 0 ξ) v = embC L.emb J.Jtilde (glueQ β 𝔅 L hk x ζ) ((gluedB 𝔅 L hB hk h).crSection δ ζ v) := by
  have G := neckGluing_building 𝔅 L hB hk hx hkg.free h
  obtain ⟨y, hy, rfl⟩ := (G.cover_mid (hatPar_mem hx)).surj ζ
  have hd : y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) := below_eq_dom 𝔅 hB hx ▸ Necks.NeckGluing.mid_subset (hatPar_mem hx) hy
  have hyp : y ∉ (endSystem δ hB).pts := fun hp => hζ ((G.pts y (Necks.NeckGluing.mid_subset (hatPar_mem hx) hy)).2 hp)
  obtain ⟨v, rfl⟩ := (G.cover_mid (hatPar_mem hx)).tm_bijective hy |>.2 v
  refine (isHatGlue_glueForms hβ 𝔅 L hB hk hx hkg h ξ y hy v).trans ?_
  refine Eq.trans ?_ (gluedCR_shiftJ 𝔅 L hB hk hx hkg h hA hE (hg y) hyp hy v)
  rw [← hξ y hyp hy]
  exact congrArg (fun ζ => evF 0 y ζ (shiftJ (NodedSurface.sigma Y).j (MultiDisks.withK k).j y v)) hρ

include hP in
/-- **15.1: the form is in the fibre of the model bundle over `x`.** -/
theorem mem_gluedFib_of_ev : ξ ∈ gluedFib hβ 𝔅 L hB hk Pr x := by
  refine (glueForms_mem_iff hβ 𝔅 L hB hk hx hkg h hP hA ξ hρ).1 fun ζ hζ v => ?_
  have h1 : ∀ v, (((gluedB 𝔅 L hB hk h).ends δ).cxBundle (RN N)).ev le_rfl 0 ζ (((gluedB 𝔅 L hB hk h).formSp δ (RN N)).toBase 0 (glueForms hβ 𝔅 L hB hk hx hkg h 0 ξ)) v = _ := fun v =>
    (DFunLike.congr_fun (EndBundle.ev_base _ _ _) v).trans (ev_glueForms hβ 𝔅 L hB hk hx hkg h hA hE hρ hg hξ hζ v)
  exact (congrArg (fun z => Pr (L.emb (glueQ β 𝔅 L hk x ζ)) z) (h1 v)).trans ((hP.self _ _).trans (h1 v).symm)

/-- **15.2, the identification: `fibreEquiv` maps the form to the Cauchy–Riemann form `½ (T ũ + J̃ T ũ j)` of the glued building.** -/
theorem fibreEquiv_eq_crSection (hΦ : IsProperEmbedding E L.emb) (hξ' : ξ ∈ gluedFib hβ 𝔅 L hB hk Pr x) {m₀ : ℕ} (hl : (gluedB 𝔅 L hB hk h).IsLevel δ m₀) :
    (fibreEquiv hβ 𝔅 L hB hk hx hkg h hΦ hP hA hl (Nat.zero_le (m₀ + 1)) ⟨ξ, hξ'⟩).1 = (gluedB 𝔅 L hB hk h).crSection δ := by
  set e := fibreEquiv hβ 𝔅 L hB hk hx hkg h hΦ hP hA hl (Nat.zero_le (m₀ + 1)) ⟨ξ, hξ'⟩
  funext ζ
  by_cases hζ : ζ ∈ ((gluedB 𝔅 L hB hk h).ends δ).pts
  · exact (e.2.1.zero ζ hζ).trans (crForm_of_mem hζ).symm
  refine ContinuousLinearMap.ext fun v => embC_injective hΦ J.Jtilde (glueQ β 𝔅 L hk x ζ) ?_
  refine Eq.trans ?_ (ev_glueForms hβ 𝔅 L hB hk hx hkg h hA hE hρ hg hξ hζ v)
  exact DFunLike.congr_fun (Building.fibEquiv_apply hΦ hP hl (Nat.zero_le (m₀ + 1)) (fibGlue hβ 𝔅 L hB hk hx hkg h hP hA 0 ⟨ξ, hξ'⟩) ζ) v

end Glued

end SFT
