import SFT.Perturbation.ProductPositionPart

/-!
# The parameters of a part, put into the chart of the building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 8.4 and 9.3, §18.3.

Let `C` be a part of `B` with one floor and `X`, `X'` compatible charts at the two buildings, with the centres `p₀`, `p₀'`.

* `PreChart.Part.put`: a parameter `q` of `C` gives a parameter of `B`, which is `p₀` off `C` and whose restriction to `C` is `q`: `res_put`, `res_put_of_disjoint`.
* `level_put`, `sat_put`, `range_put`: for `q ∈ O'` it satisfies the conditions of the chart.
* **`PreChart.Part.retr_res_retr_put`**: the restriction of `X.retr (put q)` to `C`, retracted into the chart of `C`, is `q`; the one to every part which is disjoint from `C` is the centre.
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
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  [T2Space Q] {I I' I₁ : Type} [Fintype I] [Fintype I'] [Fintype I₁] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {Y₁ : I₁ → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {C₁ : BuildingData H (NodedSurface.sigma Y₁)}
  {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}

namespace PreChart.Part

variable {D : PreChart δ B hB L R} {hC : C.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e)
  {hC₁ : C₁.IsBuilding 3 (δ.δ 0).δ} {e₁ : (NodedSurface.sigma Y₁).S → (NodedSurface.sigma Y).S} (𝔮₁ : D.Part hC₁ e₁)
  {β : ℝ → ℝ} {hβ : IsCutoff β} (S : D.Dom hβ) (S' : 𝔮.D'.Dom hβ) (S₁ : 𝔮₁.D'.Dom hβ) (σ : 𝔮.D'.𝓕.DefPar →L[ℝ] D.𝓕.DefPar)

/-- **The parameters of `B` which are `q` on `C`** and those of the centre off `C`; `σ` is a right inverse of the restriction `λ` of the deformation parameters. -/
def put (q : (𝔮.D'.𝓕.PSp N hC) 0) : (D.𝓕.PSp N hB) 0 := ((0, 𝔮.agree.extA q.1.2.1, D.v₀ + 𝔮.agree.extZ hC hB 𝔮.hR N 0 (q.1.2.2 - 𝔮.D'.v₀)), σ q.2)

theorem res_put (hσ : ∀ w, 𝔮.lam (σ w) = w) (q : (𝔮.D'.𝓕.PSp N hC) 0) : 𝔮.res (𝔮.put σ q) = q := by
  have hE : IsEmpty (Fin C.top) := by rw [𝔮.top]; infer_instance
  refine Prod.ext (Prod.ext (funext fun m => hE.elim m) (Prod.ext (funext fun z => 𝔮.agree.extA_resNode _ z) ?_)) (hσ _)
  change 𝔮.hR.resZ hC hB 0 (D.v₀ + 𝔮.agree.extZ hC hB 𝔮.hR N 0 (q.1.2.2 - 𝔮.D'.v₀)) = q.1.2.2
  rw [𝔮.agree.resZ_add_extZ hC hB 𝔮.hR 𝔮.top, ← 𝔮.restr.center, add_sub_cancel]

theorem res_put_of_disjoint (hd : Disjoint (range e₁) (range e)) (hσ : ∀ w, 𝔮₁.lam (σ w) = 0) (q : (𝔮.D'.𝓕.PSp N hC) 0) : 𝔮₁.res (𝔮.put σ q) = (𝔮₁.D'.chart S₁).center := by
  have hE : IsEmpty (Fin C₁.top) := by rw [𝔮₁.top]; infer_instance
  refine Prod.ext (Prod.ext (funext fun m => hE.elim m) (Prod.ext (funext fun z => ?_) ?_)) (hσ _)
  · obtain ⟨⟨a, b⟩, hz⟩ := z
    exact 𝔮.agree.extA_eq_zero _ (x := e₁ a) (Sym2.mem_map.2 ⟨a, Sym2.mem_mk_left _ _, rfl⟩) (disjoint_left.1 hd ⟨a, rfl⟩)
  · change 𝔮₁.hR.resZ hC₁ hB 0 (D.v₀ + 𝔮.agree.extZ hC hB 𝔮.hR N 0 (q.1.2.2 - 𝔮.D'.v₀)) = 𝔮₁.D'.v₀
    rw [𝔮.agree.resZ_add_extZ_of_disjoint hC hB 𝔮.hR 𝔮₁.agree 𝔮₁.hR hC₁ 𝔮₁.top hd, ← 𝔮₁.restr.center]

theorem mapOf_put_off (q : (𝔮.D'.𝓕.PSp N hC) 0) {x : (NodedSurface.sigma Y).S} (hx : x ∉ range e) : mapOf δ D.𝓕.𝔅 L hB (𝔮.put σ q).1.2.2 x = mapOf δ D.𝓕.𝔅 L hB D.v₀ x :=
  𝔮.agree.mapOf_add_extZ_off hC hB 𝔮.hR _ _ _ _ hx

/-- The map of a parameter at the points of the part. -/
theorem mapOf_res (p : (D.𝓕.PSp N hB) 0) {y : (NodedSurface.sigma Y').S} (hy : y ∉ C.punct) : mapOf δ 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) hC (𝔮.res p).1.2.2 y = mapOf δ D.𝓕.𝔅 L hB p.1.2.2 (e y) :=
  𝔮.hR.mapOf_resZ hC hB 𝔮.restr.disc (L.loopRestr D.hL 𝔮.hR hC) 0 _ hy

theorem floor_eq (y : (NodedSurface.sigma Y').S) : B.floor (e y) = 𝔮.i := by
  have h1 := 𝔮.agree.floor y
  have h2 := hC.floor_le y
  have h3 := 𝔮.top
  omega

/-- **The levels are those of the centre.** -/
theorem level_put (hσ : ∀ w, 𝔮.lam (σ w) = w) {q : (𝔮.D'.𝓕.PSp N hC) 0} (hq : q ∈ (𝔮.D'.chart S').O) : (D.chart S).level (𝔮.put σ q) = (D.chart S).lam := by
  classical
  let g : (NodedSurface.sigma Y).S → ℝ := fun x => (mapOf δ D.𝓕.𝔅 L hB (𝔮.put σ q).1.2.2 x).1 - (mapOf δ D.𝓕.𝔅 L hB D.v₀ x).1
  have hoff : ∀ x ∉ range e, g x = 0 := fun x hx => by simp only [g, 𝔮.mapOf_put_off σ q hx, sub_self]
  have key : ∀ j, ∑ x ∈ D.A.Υ j, g x = 0 := fun j => by
    by_cases hj : j = 𝔮.i
    · subst hj
      rw [← Finset.sum_preimage e (D.A.Υ 𝔮.i) 𝔮.hR.emb.injective.injOn g fun x _ hx => hoff x hx]
      have h1 : (D.A.Υ 𝔮.i).preimage e 𝔮.hR.emb.injective.injOn = 𝔮.D'.A.Υ 0 := Finset.ext fun y => (Finset.mem_preimage (hf := 𝔮.hR.emb.injective.injOn)).trans (𝔮.restr.anchor 0 y).symm
      rw [h1]
      have h2 : ∀ y ∈ 𝔮.D'.A.Υ 0, g (e y) = (mapOf δ 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) hC q.1.2.2 y).1 - (mapOf δ 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) hC 𝔮.D'.v₀ y).1 := fun y hy => by
        have h3 : y ∉ C.punct := 𝔮.D'.A.off 0 y hy
        have h4 := 𝔮.mapOf_res (𝔮.put σ q) h3
        have h5 := 𝔮.mapOf_res (D.chart S).center h3
        rw [𝔮.res_put σ hσ] at h4
        rw [𝔮.res_center S S'] at h5
        exact congrArg₂ (fun a b : Tgt N => a.1 - b.1) h4.symm h5.symm
      rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, sub_eq_zero]
      have h6 := congrFun (ChartData.level_eq hq) 0
      have h7 : (((𝔮.D'.A.Υ 0).card : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_pos.2 (𝔮.D'.A.nonempty 0)).ne')
      exact mul_left_cancel₀ h7 h6
    · refine Finset.sum_eq_zero fun x hx => hoff x ?_
      rintro ⟨y, rfl⟩
      exact hj (Fin.ext ((D.A.floor j _ hx).symm.trans (𝔮.floor_eq y)))
  funext j
  have h1 : ∑ x ∈ D.A.Υ j, (mapOf δ D.𝓕.𝔅 L hB (𝔮.put σ q).1.2.2 x).1 = ∑ x ∈ D.A.Υ j, (mapOf δ D.𝓕.𝔅 L hB D.v₀ x).1 := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    exact key j
  exact congrArg (fun t => ((D.A.Υ j).card : ℝ)⁻¹ * t) h1

theorem toLevel_put (hσ : ∀ w, 𝔮.lam (σ w) = w) {q : (𝔮.D'.𝓕.PSp N hC) 0} (hq : q ∈ (𝔮.D'.chart S').O) : (D.chart S).toLevel (𝔮.put σ q) = 𝔮.put σ q :=
  ChartData.toLevel_eq (𝔮.level_put S S' σ hσ hq)

include S in
/-- **The constraints are satisfied.** On the part all of them are of the first kind. -/
theorem sat_put (hσ : ∀ w, 𝔮.lam (σ w) = w) {q : (𝔮.D'.𝓕.PSp N hC) 0} (hq : q ∈ (𝔮.D'.chart S').O) : D.K.Sat L hB (𝔮.put σ q).1.2.2 := by
  intro z hz
  have h0 := ChartData.sat_of_mem (X := D.chart S) (D.chart S).center_mem z hz
  have hl : anchorLevel D.𝓕.𝔅 L hB D.A (𝔮.put σ q).1.2.2 = anchorLevel D.𝓕.𝔅 L hB D.A D.v₀ := 𝔮.level_put S S' σ hσ hq
  rw [hl]
  by_cases h : z ∈ range e
  · obtain ⟨y, rfl⟩ := h
    have h1 : (D.K.type (e y)).lev = none := by
      by_contra h2
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 h2
      exact 𝔮.not_cyl y ((D.con _ hz).2.2.1.second r hr).1
    have hy : y ∈ 𝔮.D'.K.pts := by
      have h2 : e y ∈ D.P := D.pts_eq.subset hz
      have h3 : y ∈ 𝔮.D'.P := 𝔮.restr.pts.symm.subset h2
      exact Finset.mem_coe.1 (𝔮.D'.pts_eq.symm.subset h3)
    have hy' : y ∉ C.punct := ChartData.notMem_punct (𝔮.D'.chart S') (Or.inr (𝔮.D'.pts_eq.subset hy)) (𝔮.D'.con y hy).1
    have h4 := ChartData.sat_of_mem hq y hy
    have h5 := 𝔮.mapOf_res (𝔮.put σ q) hy'
    rw [𝔮.res_put σ hσ] at h5
    have h6 : (D.K.type (e y)).Sat (mapOf δ 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) hC q.1.2.2 y) (anchorLevel 𝔮.D'.𝓕.𝔅 (L.restr D.hL 𝔮.hR hC) hC 𝔮.D'.A q.1.2.2 (flo hC y)) := 𝔮.restr.type y ▸ h4
    rw [h5] at h6
    refine ⟨h6.1, h6.2.1, ?_⟩
    rw [ConstraintType.dev, h1]; rfl
  · rw [𝔮.mapOf_put_off σ q h]
    exact h0

/-- Off the part nothing is glued. -/
theorem offGlued_put {q : (𝔮.D'.𝓕.PSp N hC) 0} (hd : (𝔮.put σ q).1 ∈ glueDom hB) {x : (NodedSurface.sigma Y).S} (hx : x ∉ range e) : OffGlued D.𝓕.𝔅 (𝔮.put σ q).1 x := by
  rintro (z | z) h0 b hb
  · refine h0 ((glPar_iface _ z).symm.trans ((glPar_iface_eq_zero_iff hd z).2 rfl))
  · have h1 : pairPt (B := B) (.inr z, b) ∈ z.1 := by
      cases b
      · exact nodeL_mem z
      · exact nodeR_mem z
    have h2 : pairPt (B := B) (.inr z, b) ∈ range e := by
      by_contra h3
      exact h0 (𝔮.agree.extA_eq_zero _ h1 h3)
    have h3 : IsPreconnected ((D.𝓕.𝔅.chart (pairPt (B := B) (.inr z, b))).symm '' closedBall 0 1) :=
      (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ ((D.𝓕.𝔅.chart _).continuousOn_symm.mono (D.𝓕.𝔅.isHolChart (pairPt_mem _)).2)
    exact hx (h3.subset_isClopen 𝔮.hR.emb.isClopen_range ⟨_, D.𝓕.𝔅.mem_disc (pairPt_mem _), h2⟩ hb)

include S in
/-- **The glued map has values in `ℝ × Q`.** -/
theorem range_put (hσ : ∀ w, 𝔮.lam (σ w) = w) {q : (𝔮.D'.𝓕.PSp N hC) 0} (hq : q ∈ (𝔮.D'.chart S').O) (hd : (𝔮.put σ q).1 ∈ glueDom hB) {x : (NodedSurface.sigma Y).S}
    (hx : x ∈ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar (𝔮.put σ q).1)) (hx' : x ∉ B.punct) : (glueAt β D.𝓕.𝔅 L D.agrees_zero (𝔮.put σ q).1 x).2 ∈ range L.emb := by
  by_cases h : x ∈ range e
  · obtain ⟨y, rfl⟩ := h
    have hr : (𝔮.agree.resG hC hB 𝔮.htop 𝔮.hR (𝔮.put σ q).1) = q.1 := congrArg Prod.fst (𝔮.res_put σ hσ q)
    have h1 := ((𝔮.glueEmb hd fun _ => rfl).mem_dom_iff y).1 hx
    have hy' : y ∉ C.punct := fun h => hx' ((𝔮.hR.punct y).2 h)
    have h2 := 𝔮.glueAt_res D.agrees_zero 𝔮.D'.agrees_zero hβ hd (fun _ => rfl) h1 hy'
    rw [hr] at h1 h2
    rw [← h2]
    exact ChartData.glueAt_mem_range hq 𝔮.D'.agrees_zero h1 hy'
  · have h0 := ChartData.glueAt_eq_mapOf (X := D.chart S) hd (fun _ => rfl) D.agrees_zero (𝔮.offGlued_put σ hd h) hx'
    refine (congrArg (fun t : Tgt N => t.2 ∈ range L.emb) h0).mpr ?_
    have h1 := 𝔮.mapOf_put_off σ q h
    rw [D.h₀.1 x hx'] at h1
    exact (congrArg (fun t : Tgt N => t.2 ∈ range L.emb) h1).mpr ⟨_, rfl⟩

/-- `X.retr (put q)` has the glued map of `put q`. -/
theorem glueAt_retr_put (hσ : ∀ w, 𝔮.lam (σ w) = w) {q : (𝔮.D'.𝓕.PSp N hC) 0} (hq : q ∈ (𝔮.D'.chart S').O) (hU : 𝔮.put σ q ∈ (D.chart S).retr.U) :
    (𝔮.put σ q).1 ∈ glueDom hB ∧ ∀ x ∈ MultiDisks.dom D.𝓕.𝔅.𝒟 (gluePar (𝔮.put σ q).1), x ∉ B.punct →
      glueAt β D.𝓕.𝔅 L D.agrees_zero ((D.chart S).retr (𝔮.put σ q)).1 x = glueAt β D.𝓕.𝔅 L D.agrees_zero (𝔮.put σ q).1 x := by
  have hl := 𝔮.toLevel_put S S' σ hσ hq
  have hd : (𝔮.put σ q).1 ∈ glueDom hB := by
    have h3 : (D.chart S).toLevel (𝔮.put σ q) ∈ (D.chart S).𝓕.mDom (D.chart S).hβ (D.chart S).R (D.chart S).hB (D.chart S).K (D.chart S).U := hU
    rw [hl] at h3
    exact mem_glueDom_of_tauDom h3.1.1.1.1.1
  refine ⟨hd, fun x hx hx' => ?_⟩
  have h1 := ChartData.glueAt_retr hU (by rw [hl]; exact 𝔮.sat_put S S' σ hσ hq) D.agrees_zero (by rw [hl]; exact fun y hy hy' => 𝔮.range_put S S' σ hσ hq hd hy hy') (y := x) (by rw [hl]; exact hx) hx'
  rw [hl] at h1
  exact h1

/-- **The restriction of `X.retr (put q)`**, retracted into the chart of a part, is the restriction of `put q`, if this lies in the chart: it is `q` for the part `C`, and the centre for a part which is disjoint from `C`. -/
theorem retr_res_retr_put (hσ : ∀ w, 𝔮.lam (σ w) = w) {q : (𝔮.D'.𝓕.PSp N hC) 0} (hq : q ∈ (𝔮.D'.chart S').O) (hU : 𝔮.put σ q ∈ (D.chart S).retr.U)
    (hU₁ : 𝔮₁.res ((D.chart S).retr (𝔮.put σ q)) ∈ (𝔮₁.D'.chart S₁).retr.U) (hO : 𝔮₁.res (𝔮.put σ q) ∈ (𝔮₁.D'.chart S₁).O) :
    (𝔮₁.D'.chart S₁).retr (𝔮₁.res ((D.chart S).retr (𝔮.put σ q))) = 𝔮₁.res (𝔮.put σ q) := by
  obtain ⟨hd, hg⟩ := 𝔮.glueAt_retr_put S S' σ hσ hq hU
  exact 𝔮₁.retr_res S S₁ hd (ChartData.mem_glueDom ((D.chart S).retr.apply_mem_retract hU)) (fun _ => rfl) rfl rfl rfl hg hU₁ hO

theorem retr_res_retr_put_self (hσ : ∀ w, 𝔮.lam (σ w) = w) {q : (𝔮.D'.𝓕.PSp N hC) 0} (hq : q ∈ (𝔮.D'.chart S').O) (hU : 𝔮.put σ q ∈ (D.chart S).retr.U)
    (hU₁ : 𝔮.res ((D.chart S).retr (𝔮.put σ q)) ∈ (𝔮.D'.chart S').retr.U) : (𝔮.D'.chart S').retr (𝔮.res ((D.chart S).retr (𝔮.put σ q))) = q := by
  have h := 𝔮.retr_res_retr_put 𝔮 S S' S' σ hσ hq hU hU₁ (by rw [𝔮.res_put σ hσ]; exact hq)
  rwa [𝔮.res_put σ hσ] at h

theorem retr_res_retr_put_of_disjoint (hd : Disjoint (range e₁) (range e)) (hσ : ∀ w, 𝔮.lam (σ w) = w) (hσ₁ : ∀ w, 𝔮₁.lam (σ w) = 0) {q : (𝔮.D'.𝓕.PSp N hC) 0} (hq : q ∈ (𝔮.D'.chart S').O) (hU : 𝔮.put σ q ∈ (D.chart S).retr.U)
    (hU₁ : 𝔮₁.res ((D.chart S).retr (𝔮.put σ q)) ∈ (𝔮₁.D'.chart S₁).retr.U) : (𝔮₁.D'.chart S₁).retr (𝔮₁.res ((D.chart S).retr (𝔮.put σ q))) = (𝔮₁.D'.chart S₁).center := by
  have h := 𝔮.retr_res_retr_put 𝔮₁ S S' S₁ σ hσ hq hU hU₁ (by rw [𝔮.res_put_of_disjoint 𝔮₁ S₁ σ hd hσ₁]; exact (𝔮₁.D'.chart S₁).center_mem)
  rwa [𝔮.res_put_of_disjoint 𝔮₁ S₁ σ hd hσ₁] at h

end PreChart.Part

end SFT
