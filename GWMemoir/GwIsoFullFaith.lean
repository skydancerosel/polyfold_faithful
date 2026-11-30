import GWMemoir.GwIsoFullUnif
import GWMemoir.GwIsoUnifFaith

/-!
# Local and tangent faithfulness of the uniformizer over the full core

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and
Proposition 3.12 (pp. 67–69), with the faithfulness conditions `IsLocallyFaithful` and
`IsTangentFaithfulAt` of `GWMemoir.ReductionsRegularity`, for the uniformizer `gwIsoF_unif` of
`GWMemoir.GwIsoFullUnif` (the sphere with one nodal pair, `u ≡ 0`, the full core over
`|a| < a₁`, isotropy `ℤ/2 = {1, R}`).

* `gwIsoF_exists_moved`: for `E ≠ 0`, on every atlas with stereographic neck charts and
  `gwIsoKI_Far`, there is `w ∈ SE₀` with `R w ≠ w` lying in every fibre `{v : π_a v = v}`,
  `|a| < a₁` (`gwIsoKD_moved_of`).
* **`gwIsoF_isLocallyFaithful`**: no `g ≠ 1` is the identity near a point `(a, v)` of the core:
  the line `t ↦ (a, v + t w)` lies in the core.
* `gwIsoF_scDeriv_retr`: the derivative of the retraction `r(a, v) = (a, π_a v)` of a splicing
  at a level-`1` point, in a direction `(0, w)` of level `1`, is `(0, π_a w)`.
* **`gwIsoF_isTangentFaithfulAt`**: at every smooth point `(a, v)`, `Tg = id` on `T_{(a,v)} O`
  forces `g = 1`: the vectors `(0, π_a w)` are tangent, so `R π_a = π_a` on a dense subspace,
  hence everywhere, which `w` above rules out for `g ≠ 1`.
* **`gwIsoF_witness`**: for every `E ≠ 0`, every symplectic form and every cut-off there are an
  atlas, an `R`-symmetry, a neck and weights with all hypotheses; the uniformizer over the full
  core is centred at the constant map, `ℤ/2` moves a point over `a ≠ 0`, and the uniformizer is
  locally and tangent faithful.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.MPolyfold

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The derivative of the retraction of a splicing -/

section Retr

variable {W E : ScBanach} {C : Set (W 0)} (S : ScSplicing W E C)

/-- **`Dr(x)(0, w) = (0, π_a w)`** for the retraction `r(a, v) = (a, π_a v)` of a splicing, at a
level-`1` point `x` over `a` and a level-`1` vector `w`: `r` is linear along the lines
`t ↦ x + t (0, w)`, which stay in the domain `V ⊕ E`. -/
theorem gwIsoF_scDeriv_retr {x : (W.prod E) 1}
    (hx : x ∈ (W.prod E).lvlSet S.retraction.U 1) (w : E 1) :
    scDeriv S.retraction.U S.retraction x ((W.prod E).toBase 1 ((0, w) : (W.prod E) 1)) =
      ((0, S.proj ((W.prod E).toBase 1 x).1 (E.toBase 1 w)) : (W.prod E) 0) := by
  set ι := (W.prod E).toBase 1
  set p : (W.prod E) 1 := ((0, w) : (W.prod E) 1)
  have h1 := (S.retraction.isSc1.isSc1With_scDeriv).hasFDerivWithinAt x hx
  have hιp : ι p = ((0, E.toBase 1 w) : (W.prod E) 0) := by
    rw [ScBanach.prod_toBase]
    exact Prod.ext (map_zero _) rfl
  have hfst : ∀ t : ℝ, (ι (x + t • p)).1 = (ι x).1 := fun t => by
    rw [map_add, map_smul, hιp]
    change (ι x).1 + t • (0 : W 0) = (ι x).1
    rw [smul_zero, add_zero]
  have hmaps : MapsTo (fun t : ℝ => x + t • p) univ ((W.prod E).lvlSet S.retraction.U 1) :=
    fun t _ => by
      rw [ScBanach.mem_lvlSet, ScSplicing.retraction_U]
      refine ⟨?_, mem_univ _⟩
      rw [hfst t]
      exact (hx : ι x ∈ S.V ×ˢ univ).1
  have hl : HasDerivAt (fun t : ℝ => x + t • p) p 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add x
  have h2 := HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (0 : ℝ) h1
    (hl.hasDerivWithinAt (s := univ)) hmaps (by simp)
  set a := (ι x).1
  have hf : ((S.retraction ∘ ι) ∘ fun t : ℝ => x + t • p) =
      fun t : ℝ => S.retraction (ι x) + t • ((0, S.proj a (E.toBase 1 w)) : (W.prod E) 0) := by
    funext t
    simp only [comp_apply]
    rw [ScSplicing.retraction_apply, ScSplicing.retraction_apply, hfst t]
    refine Prod.ext ?_ ?_
    · change a = a + t • (0 : W 0)
      rw [smul_zero, add_zero]
    · change S.proj a (ι (x + t • p)).2 = S.proj a (ι x).2 + t • S.proj a (E.toBase 1 w)
      rw [map_add, map_smul, hιp]
      change S.proj a ((ι x).2 + t • E.toBase 1 w) = _
      rw [map_add, map_smul]
  rw [hf] at h2
  have h3 : HasDerivAt (fun t : ℝ =>
      S.retraction (ι x) + t • ((0, S.proj a (E.toBase 1 w)) : (W.prod E) 0))
      ((0, S.proj a (E.toBase 1 w)) : (W.prod E) 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      ((0, S.proj a (E.toBase 1 w)) : (W.prod E) 0)).const_add (S.retraction (ι x))
  exact (h2.hasDerivAt univ_mem).unique h3

end Retr

/-! ## 2. Local and tangent faithfulness -/

section Faith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "KK" => ScSplicing.core (gwIsoKS_splicing S j hβ hF hD hδ0)
local notation "ΨF" => gwIsoF_unif om S j hD hS hF hδ0 hδ hβ

include hS hδ in
/-- **A vector moved by `R` in every fibre of the core**: for `E ≠ 0` there is `w ∈ SE₀` with
`R w ≠ w` and `(a, w)` in the core for every `|a| < a₁`. -/
theorem gwIsoF_exists_moved [Nontrivial E] :
    ∃ w : SE 0, gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 w ≠ w ∧
      ∀ a : ℂ, ‖a‖ < gwIsoKP_a1 A hF → (a, w) ∈ KK := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  obtain ⟨v, hv, -, -, hTne, hP⟩ := gwIsoKD_moved_of A S j hS hF e he δ h0 hmono hδ hβ
  let x : SE 0 := ⟨v, (ScBanach.mem_levelSub _).2 hv⟩
  have hgx := gwIsoU_actG_val S hD (g := Multiplicative.ofAdd 1) rfl x
  refine ⟨x, fun h => hTne ?_, fun a ha => ⟨ha, Subtype.ext ?_⟩⟩
  · rw [← hgx, h]
  · change (gwIsoKS_proj S j hβ hF hD a x).1 = v
    exact (gwIsoKS_proj_val S j hβ hF hD a x).trans (hP a ha).1

include hS hδ in
/-- **The uniformizer over the full core is locally faithful** (`hLF`), for `E ≠ 0`: no
`g ≠ 1` of `ℤ/2` is the identity near a point `(a, v)` of the core, since the line
`t ↦ (a, v + t w)` lies in the core and `R w ≠ w`. -/
theorem gwIsoF_isLocallyFaithful [Nontrivial E] : IsLocallyFaithful (ΨF) := by
  intro g q hq
  obtain ⟨w, hwm, hwK⟩ := gwIsoF_exists_moved S j hD hS hF hδ0 hδ hβ
  set a : ℂ := q.down.1.1
  set v : SE 0 := q.down.1.2
  have ha : ‖a‖ < gwIsoKP_a1 A hF := q.down.2.1
  have hKv : gwIsoKS_proj S j hβ hF hD a v = v := q.down.2.2
  have hKw : gwIsoKS_proj S j hβ hF hD a w = w := (hwK a ha).2
  let e : ℝ → (ΨF).O := fun t => ULift.up ⟨(a, v + t • w), ha, by
    change gwIsoKS_proj S j hβ hF hD a (v + t • w) = v + t • w
    rw [map_add, map_smul, hKv, hKw]⟩
  have he : Continuous e := continuous_uliftUp.comp
    ((continuous_const.prodMk
      (continuous_const.add (continuous_id.smul continuous_const))).subtype_mk _)
  have he0 : e 0 = q := ULift.ext _ _ (Subtype.ext (Prod.ext rfl (by
    change v + (0 : ℝ) • w = v
    rw [zero_smul, add_zero])))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (ΨF).act.smul g (e t) = e t := by
    have := he.tendsto 0
    rw [he0] at this
    exact this.eventually hq
  have hlin : ∀ᶠ t in 𝓝 (0 : ℝ),
      gwIso_actG A S δ h0 hmono g.down 0 (v + t • w) = v + t • w :=
    hev.mono fun t ht => congrArg (fun p : (ΨF).O => p.down.1.2) ht
  have e0 : v + (0 : ℝ) • w = v := by rw [zero_smul, add_zero]
  have hv0 : gwIso_actG A S δ h0 hmono g.down 0 v = v :=
    (congrArg (gwIso_actG A S δ h0 hmono g.down 0) e0.symm).trans (hlin.self_of_nhds.trans e0)
  obtain ⟨t, ht, ht0⟩ := ((hlin.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)) (a := 0))).exists
  have e3 : gwIso_actG A S δ h0 hmono g.down 0 (v + t • w) =
      gwIso_actG A S δ h0 hmono g.down 0 v + t • gwIso_actG A S δ h0 hmono g.down 0 w :=
    (map_add (gwIso_actG A S δ h0 hmono g.down 0) v (t • w)).trans
      (congrArg (fun z => gwIso_actG A S δ h0 hmono g.down 0 v + z)
        (map_smul (gwIso_actG A S δ h0 hmono g.down 0) t w))
  have h3 := (congrArg (fun z => z + t • gwIso_actG A S δ h0 hmono g.down 0 w) hv0).symm.trans
    (e3.symm.trans ht)
  have hw : gwIso_actG A S δ h0 hmono g.down 0 w = w :=
    smul_right_injective (SE 0) (ht0 : t ≠ 0) 
      (add_left_cancel (G := (sectionScale A δ h0 hmono).lvl 0) h3)
  exact ULift.ext _ _ (gwIsoU_eq_one_of_moved S hD hwm hw)

/-- `g ∈ ℤ/2` on `ℂ ⊕ SE` as the sc-operator `(a, v) ↦ (a, g v)`. -/
def gwIsoF_opP (g : Multiplicative (ZMod 2)) :
    ScOperator ((ScBanach.const ℂ).prod SE) ((ScBanach.const ℂ).prod SE) :=
  (ScOperator.id (ScBanach.const ℂ)).prodMap (gwIsoU_op S hD g)

include hS hδ in
/-- **The uniformizer over the full core is tangent-faithful at every smooth point** (`hTF`),
for `E ≠ 0`.  In the single chart of the retract, `Tg` is `(g, g)` with `g(a, v) = (a, g v)`
(`tangentChartMap_tangentMap_of_linear`); the tangent space at `(a, v)` contains
`Dr(a, v)(0, w) = (0, π_a w)` for all `w` of level `1` (`gwIsoF_scDeriv_retr`), so `Tg = id`
gives `g π_a = π_a` on a dense subspace and hence on `SE₀`; for the vector `w` of
`gwIsoF_exists_moved`, `π_a w = w`, so `g w = w` and `g = 1`. -/
theorem gwIsoF_isTangentFaithfulAt [Nontrivial E] (y : (ΨF).P.SmoothLevel) :
    IsTangentFaithfulAt (ΨF) y := by
  intro g _ hT
  obtain ⟨w, hwm, hwK⟩ := gwIsoF_exists_moved S j hD hS hF hδ0 hδ hβ
  set SP := gwIsoKS_splicing S j hβ hF hD hδ0
  let χ := saURetractChart (gwIsoKS_isScRetract_core S j hβ hF hD hδ0)
    (gwIsoF_o0 S j hD hF hδ0 hβ)
  have hχ : (ΨF).P.IsChart χ := (gwIsoF_poly S j hD hF hδ0 hβ).isChart_of_mem (mem_singleton _)
  let x₀ := (ΨF).P.levelVal 1 ((ΨF).P.smoothIncl y 1)
  have hx₀ : x₀ ∈ (ΨF).P.levelSet 1 := ((ΨF).P.smoothIncl y 1).2
  set X : ((ScBanach.const ℂ).prod SE) 1 := levelLift χ 1 x₀
  have hXb : ((ScBanach.const ℂ).prod SE).toBase 1 X = x₀.down.1 :=
    (ΨF).P.toBase_levelLift hχ (mem_univ _) hx₀
  have hXr : X ∈ ((ScBanach.const ℂ).prod SE).lvlSet SP.retraction.retract 1 := by
    rw [ScBanach.mem_lvlSet, SP.retraction_retract, hXb]
    exact x₀.down.2
  set a : ℂ := (((ScBanach.const ℂ).prod SE).toBase 1 X).1
  -- `g π_a w₁ = π_a w₁` for every `w₁` of level `1`.
  have hfix : ∀ w₁ : SE 1, gwIso_actG A S δ h0 hmono g.down 0
      (SP.proj a ((SE).toBase 1 w₁)) = SP.proj a ((SE).toBase 1 w₁) := by
    intro w₁
    set u : ((ScBanach.const ℂ).prod SE) 0 :=
      (((0 : (ScBanach.const ℂ) 0), SP.proj a ((SE).toBase 1 w₁)) : ((ScBanach.const ℂ).prod SE) 0)
    have hu : (X, u) ∈ retractTangent χ.model.E χ.model.C χ.model.O := by
      change ((X, u) : ((ScBanach.const ℂ).prod SE).tangent 0) ∈
        retractTangent ((ScBanach.const ℂ).prod SE) (univ ×ˢ univ) SP.core
      rw [← SP.retraction_retract, retractTangent_eq, SP.retraction.mem_tangent_iff_mem_range hXr]
      exact ⟨_, gwIsoF_scDeriv_retr SP (SP.retraction.lvlSet_retract_subset 1 hXr) w₁⟩
    let α : (ΨF).P.TangentSpace := TangentSpace.mk (TangentPre.ofVec hχ hu)
    have hα : α ∈ (ΨF).P.tangentFiber ((ΨF).P.smoothIncl y 1) := by
      refine MPolyfold.level_ext ?_
      change χ.symm (χ.model.E.toBase 1 (levelLift χ 1 x₀)) = x₀
      exact (congrArg χ.symm ((ΨF).P.toBase_levelLift hχ (mem_univ _) hx₀)).trans
        (χ.symm_apply_apply (mem_univ _))
    have hαχ : α ∈ tangentChartSet χ := mem_univ _
    have hL := tangentChartMap_tangentMap_of_linear ((ΨF).smooth_smul g) hχ hχ
      (gwIsoF_opP S hD g.down) (fun _ _ => mem_univ _) (fun _ _ => rfl) hαχ
    rw [show tangentMap ((ΨF).smooth_smul g) α = α from hT α hα] at hL
    have e1 : (tangentChartMap hχ α).2 = u := congrArg Prod.snd (tangentChartMap_mk_ofVec hχ hu)
    have e2 : (tangentChartMap hχ α).2 =
        gwIsoF_opP S hD g.down 0 (tangentChartMap hχ α).2 := congrArg Prod.snd hL
    rw [e1] at e2
    exact (congrArg Prod.snd e2).symm
  -- So `g π_a = π_a` on `SE₀`.
  have hd : Dense (Submodule.span ℝ (range ((SE).toBase 1)) : Set (SE 0)) :=
    Dense.mono Submodule.subset_span ((SE).denseRange_inclK 0 1)
  have hall : (gwIso_actG A S δ h0 hmono g.down 0).comp (SP.proj a) = SP.proj a := by
    refine ContinuousLinearMap.ext_on hd ?_
    rintro _ ⟨w₁, rfl⟩
    exact hfix w₁
  have ha : ‖a‖ < gwIsoKP_a1 A hF := by
    have h1 : (((ScBanach.const ℂ).prod SE).toBase 1 X) ∈ SP.core := by
      rw [hXb]; exact x₀.down.2
    exact h1.1
  have hwa : SP.proj a w = w := (hwK a ha).2
  have h2 : gwIso_actG A S δ h0 hmono g.down 0 w = w :=
    (congrArg (gwIso_actG A S δ h0 hmono g.down 0) hwa.symm).trans
      ((congrArg (fun L : SE 0 →L[ℝ] SE 0 => L w) hall).trans hwa)
  exact ULift.ext _ _ (gwIsoU_eq_one_of_moved S hD hwm h2)

end Faith

/-! ## 3. Witness -/

section Witness

/-- **Witness for the uniformizer over the full core**: for every `E ≠ 0`, every symplectic form
`ω` on `E` and every cut-off `β` there are an atlas with an `R`-symmetry, stereographic neck
charts and `gwIsoKI_Far`, a neck `j`, and weights `δ_m = π - 1/(m+2)` with the density of the
smooth sections, such that the uniformizer `gwIsoF_unif` over the full core is centred at the
constant map `nodalStableMap`, its group `ℤ/2` has an element `g ≠ 1` moving a point `(a, w)`
of the core with `a ≠ 0`, and it is locally faithful and tangent-faithful at every smooth
point. -/
theorem gwIsoF_witness {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (om : SymplecticForm E E) {β : ℝ → ℝ}
    (hβ : IsCutoff β) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A),
      (gwIsoF_center om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ).1 =
          nodalStableMap om (0 : E) 3 (nodeWeights 0) ∧
        (gwIsoF_unif om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ).IsCentredAt
          (gwIsoF_center om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ) ∧
        (∃ (g : (gwIsoF_unif om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ).G)
          (q : (gwIsoF_unif om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ).O),
          g ≠ 1 ∧ g • q ≠ q ∧ q.down.1.1 ≠ 0) ∧
        IsLocallyFaithful (gwIsoF_unif om S j hD hS hF nodeWeights_spec.1
          (nodeWeights_spec.2.2 0) hβ) ∧
        ∀ y, IsTangentFaithfulAt (gwIsoF_unif om S j hD hS hF nodeWeights_spec.1
          (nodeWeights_spec.2.2 0) hβ) y := by
  obtain ⟨A, -, ⟨S⟩, hS, hF⟩ := gwIsoKW_exists_atlas (E := E) (fun _ => (0 : E))
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  have hD := gwIsoKD_sectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hF hS
  have hδ := nodeWeights_spec.2.2 0
  have hδ0 := nodeWeights_spec.1
  refine ⟨A, S, j, hD, hS, hF, gwIsoF_center_val om S j hD hS hF hδ0 hδ hβ,
    gwIsoF_unif_isCentredAt om S j hD hS hF hδ0 hδ hβ, ?_,
    gwIsoF_isLocallyFaithful om S j hD hS hF hδ0 hδ hβ,
    gwIsoF_isTangentFaithfulAt om S j hD hS hF hδ0 hδ hβ⟩
  obtain ⟨w, hwm, hwK⟩ := gwIsoF_exists_moved S j hD hS hF hδ0 hδ hβ
  have ha1 := gwIsoKP_a1_pos (A := A) hF
  set a : ℂ := ((gwIsoKP_a1 A hF / 2 : ℝ) : ℂ)
  have hna : ‖a‖ = gwIsoKP_a1 A hF / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hlt : ‖a‖ < gwIsoKP_a1 A hF := by rw [hna]; linarith
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at hna; linarith
  refine ⟨ULift.up (Multiplicative.ofAdd 1), ULift.up ⟨(a, w), hwK a hlt⟩,
    fun h => gwIso_one_ne_zero (congrArg (fun g : GwIsoUG => Multiplicative.toAdd g.down) h),
    fun h => hwm (congrArg (fun p : gwIsoF_O S j hD hF hδ0 hβ => p.down.1.2) h), ha0⟩

end Witness

end GWMemoir
