import GWMemoir.General.LiftedFormNeckTransition
import GWMemoir.General.LiftedFormTransition

/-!
# The values of the solution `ξ'` in the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.6, the proof of Proposition 3.39.
The values on `∂_s`, in the necks, of the forms which occur in `Ξ'(q', ξ') ∘ TΦ = Ξ(q, ξ)`.

* `transportNegJ`, `contMDiffAt_transportNegJ`: the map `e ↦ -Γ(J e)`, which is the coefficient of `∂_t`;
* `GoodData.pullForm_lift_neck`: `Ξ(q, ξ) = Γ ∘ ⊕̂_a(ξ)` in the coordinate discs, where `δ(v) = id`;
* `GoodData.pullForm_glued_I`: `⊕̂_a(ξ)` is anti-linear, `⊕̂_a(ξ)(∂_t) = -J ⊕̂_a(ξ)(∂_s)`;
* `GoodData.formVal_eq_glued`: for `ρ_a ξ = ξ` the value of `ξ` is `(β_a/γ_a) ⊕̂_a(ξ)`;
* **`GoodData.formVal_transition`**: the value of `ξ'` in a neck is given by `neckTransition`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Module
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck GWMemoir.Comp51

noncomputable section

namespace GWMemoir.General

open HolAtlas GWMemoir.P1soHolChart SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α α' : StableMap om m 3 (δ 0)}

/-! ## 1. `Γ` on `∂_t` -/

/-- The map `e ↦ -Γ(J e)`. -/
def transportNegJ (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) (t : TangentBundle 𝓘(ℝ, E) Q) :
    E →L[ℝ] E := (transportMap J L t).comp (-(J.J t.proj))

theorem contMDiffAt_transportNegJ (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)
    {t₀ : TangentBundle 𝓘(ℝ, E) Q} (h : t₀ ∈ L.O) :
    ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTC (fun t : TangentBundle 𝓘(ℝ, E) Q => t.proj) L.ex (transportNegJ J L) t₀) t₀ := by
  have hex := contMDiffAt_ex_of_mem L h
  have h1 := contMDiffAt_transport L J h
  have h0 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTC (fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) (fun x => x.proj) (fun x => J.J x.proj) t₀) t₀ :=
    (J.smooth t₀.proj).comp t₀ contMDiff_proj.contMDiffAt
  refine ((h1.clm_comp h0).neg).congr_of_eventuallyEq ?_
  have hp : ContinuousAt (fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) t₀ :=
    continuous_proj'.continuousAt
  filter_upwards [eventually_mem_chart (E := E) hp, eventually_mem_chart (E := E) hex.continuousAt] with t a1 a2
  have k := inTC_comp (N := TangentBundle 𝓘(ℝ, E) Q) (f := fun x => x.proj) (g := fun x => x.proj) (h := L.ex)
    (φ := fun x => J.J x.proj) (ψ := transportMap J L) (x₀ := t₀) a1 a1 a2
  refine Eq.trans ?_ (congrArg Neg.neg k)
  simp only [inTC, inTangentCoordinates_eq _ _ _ a1 a2, transportNegJ]
  ext v
  simp

namespace GoodData

variable {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β} {J : AlmostComplexStructure E Q}
  {q : D.params o hβ} {x : nodalPts α.dom} {p : ℝ × ℝ}

/-! ## 2. The values at the nodal points and in the necks -/

/-- The vector `⊕_a η` at a point of `S°`. -/
def gvec (q : D.params o hβ) (y : α.dom.S) : TangentBundle 𝓘(ℝ, E) Q := ⟨gmap q y, (gsec q y : E)⟩

lemma gvec_mem (hU : D.IsShort J) (q : D.params o hβ) (y : α.dom.S) : gvec q y ∈ transportUnits D.L J :=
  glueSection_mem_transportUnits hU q _

/-- The vector `η` at a nodal point which is not smoothed. -/
lemma gvec_node (h0 : (gl q).toPlumbing.at' x = 0) :
    gvec q x.1 = (⟨α.u x.1, D.secOf q.1 x.1⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
  have hc : ∀ x', (gl q).toPlumbing.at' x' ≠ 0 → x.1 ∉ D.𝒟.disk x' 1 := fun x' h1 h2 => by
    obtain rfl := SmallDiskStructure.eq_of_mem (disk_subset_cdisk _ _ h2)
      (disk_subset_cdisk _ _ (SmallDiskStructure.self_mem_disk x one_pos))
    exact h1 h0
  have g1 : gsec q x.1 = D.secOf q.1 x.1 :=
    glueSection_core (η := D.secOf q.1) D.isGluingData hβ D.centre.smooth.continuous
      (D.isContSection_sec _) (D.isMatching_sec _) ((HolAtlas.mem_glueCore_iff_disk D.isGluingData).2 hc)
  have g2 : gmap q x.1 = α.u x.1 := gluedMap_core hβ D.isGluingData.glueCharts hc
  rw [gvec, g1, g2]

/-- **`Ξ(q, ξ) = Γ ∘ ⊕̂_a(ξ)` in the coordinate discs**, where `j(v) = j`. -/
lemma pullForm_lift_neck (hT : SmallDiskStructure.TorusConstituents α.dom) (w : D.Fu J 0) (hp : 0 < p.1)
    (h : (gl q).toPlumbing.at' x ≠ 0 → p.1 < neckLen q x) (v : E2) :
    D.𝒟.pullForm (gl q).toPlumbing (liftForm hT q w) (D.A.neckPt x p) v =
      transportMap J D.L (gvec q (D.A.neckPt x p))
        (D.𝒟.pullForm (gl q).toPlumbing (gluedOf q w) (D.A.neckPt x p) v) := by
  rw [pullForm_liftForm hT q w (neckPt_mem_dom hp h)]
  have hv : shiftJ α.dom.j (str q) (D.A.neckPt x p) v = v :=
    shiftJ_eq_id (agreesOn_str q x _ (disk_subset_cdisk _ _ (neckPt_mem_disk hp).1)) v
  simp only [ContinuousLinearMap.comp_apply]
  exact congrArg (fun v => transportMap J D.L (gvec q (D.A.neckPt x p))
    (D.𝒟.pullForm (gl q).toPlumbing (gluedOf q w) (D.A.neckPt x p) v)) hv

/-- **`⊕̂_a(ξ)(∂_t) = -J ⊕̂_a(ξ)(∂_s)`.** -/
lemma pullForm_glued_I (w : D.Fu J 0) (hp : 0 < p.1) (h : (gl q).toPlumbing.at' x ≠ 0 → p.1 < neckLen q x) (c : ℂ) :
    D.𝒟.pullForm (gl q).toPlumbing (gluedOf q w) (D.A.neckPt x p) (Dsymm (D.A.neck x) (expPolar p) (Complex.I * c)) =
      -(J.J (gmap q (D.A.neckPt x p)) (D.𝒟.pullForm (gl q).toPlumbing (gluedOf q w) (D.A.neckPt x p)
        (Dsymm (D.A.neck x) (expPolar p) c))) := by
  have hd := neckPt_mem_dom hp h
  have hn : D.A.neckPt x p ∉ nodalPts α.dom := fun hn => by
    have e := eq_of_nodal_mem (𝒟 := D.𝒟) (y := ⟨_, hn⟩) (disk_subset_cdisk _ _ (neckPt_mem_disk hp).1)
    have e2 : D.𝒟.chart x (D.A.neckPt x p) = D.𝒟.chart x x.1 := congrArg (fun u => D.𝒟.chart x u.1) e
    rw [D.𝒟.zero, (neckPt_mem_disk hp).2] at e2
    exact expPolar_ne_zero p e2
  have h1 := isAnti_descForm (JW := ComplexAlong.of (X := D.𝒟.glue (gl q) α.dom.j agreesOn_j) J
      (contMDiff_gluedMap_of D.isGluingData hβ D.centre.smooth)) D.isGluingData hβ
    (isGluedForm_hatTotalGlue hβ D.isGluingData.disjointNecks (gl q).2 D.centre.smooth D.centre.sep (D.isForm_formOf J w))
    (fun _ _ e => by
      change J.J _ = J.J _
      rw [e]) (z := D.𝒟.proj (gl q).toPlumbing (D.A.neckPt x p)) (fun h' => hn ((proj_mem_nodalPts_iff hd).1 h'))
  have h2 := (isAnti_proj_iff hd).1 h1 (Dsymm (D.A.neck x) (expPolar p) c)
  rw [(D.A.neck_hol x).Dsymm_I (D.A.mem_neck_target hp.le)]
  exact h2

/-- **For `ρ_a ξ = ξ` the value of `ξ` in a neck is that of `⊕̂_a ξ`, times `β_a/γ_a`.** -/
theorem formVal_eq_glued {i : ℕ} {w : D.Fu J 0} (hw : w ∈ hatFibre J q i) (hp : 1 ≤ p.1)
    (h : (gl q).toPlumbing.at' x ≠ 0 → p.1 < neckLen q x) :
    D.A.formVal (D.formOf J w) x p =
      (if (gl q).1 (nodeOf x) = 0 then (1 : ℝ) else F3 (β (p.1 - neckLen q x / 2))) •
        rd (D.A.neckQ x) (gmap q (D.A.neckPt x p)) (D.𝒟.pullForm (gl q).toPlumbing (gluedOf q w) (D.A.neckPt x p)
          (Dsymm (D.A.neck x) (expPolar p) (dPolar p))) := by
  have hp0 : 0 < p.1 := by linarith
  by_cases h0 : (gl q).toPlumbing.at' x = 0
  · have h1 : (gl q).1 (nodeOf x) = 0 := by by_contra h1; exact at_ne_zero_iff.2 h1 h0
    rw [if_pos h1, one_smul, form_on_neck w (M := 0) hp fun h => absurd h0 h, wideGlue, if_pos h1, formBlock,
      Real.smoothTransition.one_of_one_le hp, one_smul]
  · have h1 := at_ne_zero_iff.1 h0
    obtain ⟨hd, hch⟩ := neckPt_mem_disk (D := D) (x := x) hp0
    have k := nval_of_fixed_dom (JW := ComplexAlong.of (X := D.𝒟.glue (gl q) α.dom.j agreesOn_j) J
        (contMDiff_gluedMap_of D.isGluingData hβ D.centre.smooth)) D.isGluingData hβ D.centre.smooth D.centre.sep
      (D.isForm_formOf J w) (hatUnglue_of_mem_hatFibre hw) h0 hd (neckPt_mem_dom hp0 h)
    rw [nval_neckPt _ x hp0.le, hch, weight, radius_expPolar, radius_at h0] at k
    have e : D.A.neck x = D.𝒟.chart x := D.isGluingData.neck x
    rw [if_neg h1, k, e]
    rfl

/-! ## 3. The equation in the necks -/

variable {D' : GoodData α'} {o' : NodeOrder α'.dom} {β' : ℝ → ℝ} {hβ' : IsCutoff β'} {q' : D'.params o' hβ'}
  {x' : nodalPts α'.dom}

/-- **The value of `ξ'` on `∂_s` in a neck**, for the solution of `Ξ'(q', ξ') ∘ TΦ = Ξ(q, ξ)`, `⊖̂_{a'} ξ' = 0`.
`σ` is the map `Φ⁻¹` in the coordinates `(s, t)` of the necks at `x'` and `x`; `Φ₁`, `Φ₂` are the coefficients of `Γ`
on `∂_s`, `∂_t`, and `Φ₃` those of the inverse of `Γ'`. -/
theorem formVal_transition (hT : SmallDiskStructure.TorusConstituents α.dom)
    (hT' : SmallDiskStructure.TorusConstituents α'.dom) (hU' : D'.IsShort J) {i : ℕ} {w : D.Fu J 0}
    {w' : D'.Fu J 0} (hw' : w' ∈ hatFibre J q' i) (Φ : StableMap.Iso (fam hT q) (fam hT' q'))
    (hΦ : liftForm hT' q' w' = Φ.φ.symm.pullbackForm (liftForm hT q w)) {σ : ℝ × ℝ → ℝ × ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hp : 1 ≤ p.1) (hp' : (gl q').toPlumbing.at' x' ≠ 0 → p.1 < neckLen q' x' / 2 + 1 ∧ M + 1 ≤ neckLen q' x' / 2)
    (hσ1 : 1 ≤ (σ p).1) (hσ2 : (gl q).toPlumbing.at' x ≠ 0 → (σ p).1 ≤ neckLen q x / 2 + M ∧ M + 1 ≤ neckLen q x / 2)
    (hσ : DifferentiableAt ℝ σ p)
    (he : ∀ᶠ t in 𝓝 p, D.𝒟.proj (gl q).toPlumbing (D.A.neckPt x (σ t)) =
      Φ.φ.symm.φ (D'.𝒟.proj (gl q').toPlumbing (D'.A.neckPt x' t)))
    {χ : OpenPartialHomeomorph Q E} {Φ₁ Φ₂ Φ₃ : E × E → E →L[ℝ] E}
    (c1 : ∀ e, Φ₁ (D.A.neckQ x (gmap q (D.A.neckPt x (σ p))),
        rd (D.A.neckQ x) (gmap q (D.A.neckPt x (σ p))) (gsec q (D.A.neckPt x (σ p))))
      (rd (D.A.neckQ x) (gmap q (D.A.neckPt x (σ p))) e) = rd χ (D.L.ex (gvec q (D.A.neckPt x (σ p))))
        (transportMap J D.L (gvec q (D.A.neckPt x (σ p))) e))
    (c2 : ∀ e, Φ₂ (D.A.neckQ x (gmap q (D.A.neckPt x (σ p))),
        rd (D.A.neckQ x) (gmap q (D.A.neckPt x (σ p))) (gsec q (D.A.neckPt x (σ p))))
      (rd (D.A.neckQ x) (gmap q (D.A.neckPt x (σ p))) e) = rd χ (D.L.ex (gvec q (D.A.neckPt x (σ p))))
        (transportNegJ J D.L (gvec q (D.A.neckPt x (σ p))) e))
    (c3 : ∀ e, Φ₃ (D'.A.neckQ x' (gmap q' (D'.A.neckPt x' p)),
        rd (D'.A.neckQ x') (gmap q' (D'.A.neckPt x' p)) (gsec q' (D'.A.neckPt x' p)))
      (rd χ (D'.L.ex (gvec q' (D'.A.neckPt x' p))) e) = rd (D'.A.neckQ x') (gmap q' (D'.A.neckPt x' p))
        (transportInv J D'.L (gvec q' (D'.A.neckPt x' p)) e)) :
    D'.A.formVal (D'.formOf J w') x' p =
      (if (gl q').1 (nodeOf x') = 0 then (1 : ℝ) else F3 (β' (p.1 - neckLen q' x' / 2))) •
        neckTransition β β' M ((gl q).1 (nodeOf x)) ((gl q').1 (nodeOf x')) (D.A.neckPairConst (D.secOf q.1) x)
          (D'.A.neckPairConst (D'.secOf q'.1) x') (D.A.neckPairRem (D.secOf q.1) x)
          (D.A.neckPairRem (D.secOf q.1) (partner x)) (D'.A.neckPairRem (D'.secOf q'.1) x')
          (D'.A.neckPairRem (D'.secOf q'.1) (partner x')) Φ₁ Φ₂ Φ₃ σ (formBlock w x)
          (fun r => -formBlock w (partner x) r) p := by
  have hp0 : 0 < p.1 := by linarith
  have hs0 : 0 < (σ p).1 := by linarith
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have l' : (gl q').toPlumbing.at' x' ≠ 0 → p.1 < neckLen q' x' := fun h => by linarith [hp' h]
  have l : (gl q).toPlumbing.at' x ≠ 0 → (σ p).1 < neckLen q x := fun h => by linarith [hσ2 h]
  have e1 := pair_on_neck (q := q) (x := x) (M := M) hs0 fun h => ⟨(hσ2 h).1, by linarith [hσ2 h]⟩
  have e2 := pair_on_neck (q := q') (x := x') (M := M) hp0 fun h => ⟨by linarith [hp' h], by linarith [hp' h]⟩
  have e3 := form_on_neck (q := q) (x := x) w (M := M) hσ1 hσ2
  rw [formVal_eq_glued hw' hp l']
  congr 1
  have a8 := fun (T : E →L[ℝ] E) (r₁ r₂ : ℝ) (V₁ V₂ : E) =>
    show r₁ • T V₁ + r₂ • T V₂ = T (r₁ • V₁ + r₂ • V₂) by rw [map_add, map_smul, map_smul]
  rw [neckTransition, ← e1, ← e2, ← e3, c1, c2, a8]
  -- the two sides over `S_a` and `S'_{a'}`
  set y := D.A.neckPt x (σ p)
  set y' := D'.A.neckPt x' p with hy'
  have hd := neckPt_mem_dom hs0 l
  have hd' := neckPt_mem_dom hp0 l'
  have k := pullForm_neckPt (A := D.A) (A' := D'.A) (liftForm hT q w) (Z' := liftForm hT' q' w') hp0.le hs0.le hd hd'
    (Φ.φ.symm.φ.contMDiff.mdifferentiable (by simp) _) (by rw [hΦ]; rfl) hσ he
  have hpt : D.L.ex (gvec q y) = D'.L.ex (gvec q' y') := by
    have a1 : D.L.ex (gvec q y) = (fam hT q).u (D.𝒟.proj (gl q).toPlumbing y) := (fam_u_eq hT q _).symm
    have a2 : D'.L.ex (gvec q' y') = (fam hT' q').u (D'.𝒟.proj (gl q').toPlumbing y') := (fam_u_eq hT' q' _).symm
    rw [a1, a2, he.self_of_nhds, ← Φ.comm]
    exact congrArg _ (Φ.φ.φ.apply_symm_apply _)
  rw [pullForm_lift_neck hT' w' hp0 l', pullForm_lift_neck hT w hs0 l, pullForm_lift_neck hT w hs0 l,
    pullForm_glued_I w hs0 l] at k
  have k2 : transportNegJ J D.L (gvec q y) (D.𝒟.pullForm (gl q).toPlumbing (gluedOf q w) y
      (Dsymm (D.A.neck x) (expPolar (σ p)) (dPolar (σ p)))) = transportMap J D.L (gvec q y)
        (-(J.J (gmap q y) (D.𝒟.pullForm (gl q).toPlumbing (gluedOf q w) y
          (Dsymm (D.A.neck x) (expPolar (σ p)) (dPolar (σ p)))))) := rfl
  rw [k2, ← k, hpt, c3]
  have k3 := congrArg (fun T : E →L[ℝ] E => T (D'.𝒟.pullForm (gl q').toPlumbing (gluedOf q' w') y'
    (Dsymm (D'.A.neck x') (expPolar p) (dPolar p)))) (transportInv_comp (gvec_mem hU' q' y'))
  exact congrArg _ k3.symm

end GoodData

end GWMemoir.General
