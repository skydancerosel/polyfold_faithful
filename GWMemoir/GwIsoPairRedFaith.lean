import GWMemoir.GwIsoPairClosed

/-!
# Local and tangent faithfulness of `Ψ'` and of the members of `F = {Ψ, Ψ'}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and
Proposition 3.12 (pp. 67–69), with the faithfulness conditions `IsLocallyFaithful` and
`IsTangentFaithfulAt` of `GWMemoir.ReductionsRegularity`, for the uniformizer
`Ψ' = gwIsoO_unif` at the glued torus `S_{a₀}` (`GWMemoir.GwIsoIsoUnif`), and for the family
`F = {Ψ, Ψ'}` on `gwIsoPb_cat` (`GWMemoir.GwIsoPairLCat`).  The arguments are those of
`GWMemoir.GwIsoLenFaith`: the core of `Ψ'` is `{(b, v) : |b| < 1/4, π_{a₀} v = v}`, and the
vector `w` of `gwIsoLF_exists_moved` satisfies `π_{a₀} w = w` and `R w ≠ w`.

* **`gwIsoO_unif_isLocallyFaithful`**, **`gwIsoO_unif_isTangentFaithfulAt`**: for `E ≠ 0`.
* `gwIsoPr_liftU_locallyFaithful`, `gwIsoPr_liftU_tangentFaithful`: both conditions pass to
  `gwIsoPa_liftU`, which keeps `O`, `G` and the action.
* **`gwIsoPr_tangentFaithful`**, **`gwIsoPr_locallyFaithful`**: the faithfulness hypotheses of
  `memoir_polyfold_structure` for `gwIsoPb_UC`, for `E ≠ 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.MPolyfold

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Faithfulness of `Ψ' = gwIsoO_unif` -/

section FaithO

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "ΨO'" => gwIsoO_unif om S j hD hS hF hδ0 hβ ha0 ha1

include hS hδ hδ0 ha1 in
/-- **A vector moved by `R` in the fibre of `O''`**: for `E ≠ 0` there is `w ∈ SE₀` with
`R w ≠ w` and `π_{a₀} w = w`. -/
theorem gwIsoPr_exists_moved [Nontrivial E] :
    ∃ w : SE 0, gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 w ≠ w ∧
      gwIsoLS_proj S j hβ hF hD a₀ w = w := by
  obtain ⟨w, hwm, hwK⟩ := gwIsoLF_exists_moved S j hD hS hF hδ0 hδ hβ
  exact ⟨w, hwm, (hwK a₀ ha1).2⟩

include hS hδ in
/-- **`Ψ'` is locally faithful**, for `E ≠ 0`: no `g ≠ 1` of `ℤ/2` is the identity near a
point `(b, v)` of `O''`, since the line `t ↦ (b, v + t w)` lies in `O''` and `R w ≠ w`. -/
theorem gwIsoO_unif_isLocallyFaithful [Nontrivial E] : IsLocallyFaithful (ΨO') := by
  intro g q hq
  obtain ⟨w, hwm, hKw⟩ := gwIsoPr_exists_moved S j hD hS hF hδ0 hδ hβ ha1
  set b : ℂ := q.down.1.1
  set v : SE 0 := q.down.1.2
  have hb : ‖b‖ < 1 / 4 := q.down.2.1
  have hKv : gwIsoLS_proj S j hβ hF hD a₀ v = v := q.down.2.2
  let e : ℝ → (ΨO').O := fun t => ULift.up ⟨(b, v + t • w), hb, by
    change gwIsoLS_proj S j hβ hF hD a₀ (v + t • w) = v + t • w
    rw [map_add, map_smul, hKv, hKw]⟩
  have he : Continuous e := continuous_uliftUp.comp
    ((continuous_const.prodMk
      (continuous_const.add (continuous_id.smul continuous_const))).subtype_mk _)
  have he0 : e 0 = q := ULift.ext _ _ (Subtype.ext (Prod.ext rfl (by
    change v + (0 : ℝ) • w = v
    rw [zero_smul, add_zero])))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (ΨO').act.smul g (e t) = e t := by
    have := he.tendsto 0
    rw [he0] at this
    exact this.eventually hq
  have hlin : ∀ᶠ t in 𝓝 (0 : ℝ),
      gwIso_actG A S δ h0 hmono g.down 0 (v + t • w) = v + t • w :=
    hev.mono fun t ht => congrArg (fun p : (ΨO').O => p.down.1.2) ht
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

include hS hδ in
/-- **`Ψ'` is tangent-faithful at every smooth point**, for `E ≠ 0`.  In the single chart of
the retract `O''`, `Tg` is `(g, g)` with `g(b, v) = (b, g v)`; the tangent space at `(b, v)`
contains `Dr(b, v)(0, w) = (0, π_{a₀} w)` for all `w` of level `1` (`gwIsoF_scDeriv_retr`), so
`Tg = id` gives `g π_{a₀} = π_{a₀}` on a dense subspace and hence on `SE₀`; for the vector `w`
of `gwIsoPr_exists_moved`, `π_{a₀} w = w`, so `g w = w` and `g = 1`. -/
theorem gwIsoO_unif_isTangentFaithfulAt [Nontrivial E] (y : (ΨO').P.SmoothLevel) :
    IsTangentFaithfulAt (ΨO') y := by
  intro g _ hT
  obtain ⟨w, hwm, hwK⟩ := gwIsoPr_exists_moved S j hD hS hF hδ0 hδ hβ ha1
  set SP := gwIsoIU_splicing S j hD hF hδ0 hβ ha1
  let χ := saURetractChart (gwIsoIU_isScRetract_core S j hD hF hδ0 hβ ha1)
    (gwIsoIU_o0 S j hD hF hδ0 hβ ha1)
  have hχ : (ΨO').P.IsChart χ :=
    (gwIsoIU_poly S j hD hF hδ0 hβ ha1).isChart_of_mem (mem_singleton _)
  let x₀ := (ΨO').P.levelVal 1 ((ΨO').P.smoothIncl y 1)
  have hx₀ : x₀ ∈ (ΨO').P.levelSet 1 := ((ΨO').P.smoothIncl y 1).2
  set X : ((ScBanach.const ℂ).prod SE) 1 := levelLift χ 1 x₀
  have hXb : ((ScBanach.const ℂ).prod SE).toBase 1 X = x₀.down.1 :=
    (ΨO').P.toBase_levelLift hχ (mem_univ _) hx₀
  have hXr : X ∈ ((ScBanach.const ℂ).prod SE).lvlSet SP.retraction.retract 1 := by
    rw [ScBanach.mem_lvlSet, SP.retraction_retract, hXb]
    exact x₀.down.2
  set a : ℂ := (((ScBanach.const ℂ).prod SE).toBase 1 X).1
  -- `g π_{a₀} w₁ = π_{a₀} w₁` for every `w₁` of level `1`.
  have hkeep : ∀ w₁ : SE 1, gwIso_actG A S δ h0 hmono g.down 0
      (SP.proj a ((SE).toBase 1 w₁)) = SP.proj a ((SE).toBase 1 w₁) := by
    intro w₁
    set u : ((ScBanach.const ℂ).prod SE) 0 :=
      (((0 : (ScBanach.const ℂ) 0), SP.proj a ((SE).toBase 1 w₁)) :
        ((ScBanach.const ℂ).prod SE) 0)
    have hu : (X, u) ∈ retractTangent χ.model.E χ.model.C χ.model.O := by
      change ((X, u) : ((ScBanach.const ℂ).prod SE).tangent 0) ∈
        retractTangent ((ScBanach.const ℂ).prod SE) (univ ×ˢ univ) SP.core
      rw [← SP.retraction_retract, retractTangent_eq, SP.retraction.mem_tangent_iff_mem_range hXr]
      exact ⟨_, gwIsoF_scDeriv_retr SP (SP.retraction.lvlSet_retract_subset 1 hXr) w₁⟩
    let α : (ΨO').P.TangentSpace := TangentSpace.mk (TangentPre.ofVec hχ hu)
    have hα : α ∈ (ΨO').P.tangentFiber ((ΨO').P.smoothIncl y 1) := by
      refine MPolyfold.level_ext ?_
      change χ.symm (χ.model.E.toBase 1 (levelLift χ 1 x₀)) = x₀
      exact (congrArg χ.symm ((ΨO').P.toBase_levelLift hχ (mem_univ _) hx₀)).trans
        (χ.symm_apply_apply (mem_univ _))
    have hαχ : α ∈ tangentChartSet χ := mem_univ _
    have hL := tangentChartMap_tangentMap_of_linear ((ΨO').smooth_smul g) hχ hχ
      (gwIsoF_opP S hD g.down) (fun _ _ => mem_univ _) (fun _ _ => rfl) hαχ
    rw [show tangentMap ((ΨO').smooth_smul g) α = α from hT α hα] at hL
    have e1 : (tangentChartMap hχ α).2 = u := congrArg Prod.snd (tangentChartMap_mk_ofVec hχ hu)
    have e2 : (tangentChartMap hχ α).2 =
        gwIsoF_opP S hD g.down 0 (tangentChartMap hχ α).2 := congrArg Prod.snd hL
    rw [e1] at e2
    exact (congrArg Prod.snd e2).symm
  -- So `g π_{a₀} = π_{a₀}` on `SE₀`.
  have hd : Dense (Submodule.span ℝ (range ((SE).toBase 1)) : Set (SE 0)) :=
    Dense.mono Submodule.subset_span ((SE).denseRange_inclK 0 1)
  have hall : (gwIso_actG A S δ h0 hmono g.down 0).comp (SP.proj a) = SP.proj a := by
    refine ContinuousLinearMap.ext_on hd ?_
    rintro _ ⟨w₁, rfl⟩
    exact hkeep w₁
  have hwa : SP.proj a w = w := hwK
  have h2 : gwIso_actG A S δ h0 hmono g.down 0 w = w :=
    (congrArg (gwIso_actG A S δ h0 hmono g.down 0) hwa.symm).trans
      ((congrArg (fun L : SE 0 →L[ℝ] SE 0 => L w) hall).trans hwa)
  exact ULift.ext _ _ (gwIsoU_eq_one_of_moved S hD hwm h2)

end FaithO

/-! ## 2. Transfer through `gwIsoPa_liftU` -/

section Lift

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {om : SymplecticForm E E}
  {k : ℕ} {d : ℝ} {Ob Ob' : Set (StableMap om 1 k d)}
  {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}
  {hfin' : ∀ α ∈ Ob', ∀ β ∈ Ob', Finite (StableMap.Iso α β)}

/-- Local faithfulness passes to `gwIsoPa_liftU`: the same `O`, `G` and action. -/
theorem gwIsoPr_liftU_locallyFaithful (h : Ob ⊆ Ob') {Ψ : (gwSub Ob hfin).Uniformizer}
    (hΨ : IsLocallyFaithful Ψ) : IsLocallyFaithful (gwIsoPa_liftU (hfin' := hfin') h Ψ) :=
  hΨ

/-- Tangent faithfulness passes to `gwIsoPa_liftU`: the same `O`, `P`, `G` and action. -/
theorem gwIsoPr_liftU_tangentFaithful (h : Ob ⊆ Ob') {Ψ : (gwSub Ob hfin).Uniformizer}
    {y : Ψ.P.SmoothLevel} (hΨ : IsTangentFaithfulAt Ψ y) :
    IsTangentFaithfulAt (gwIsoPa_liftU (hfin' := hfin') h Ψ) y :=
  hΨ

end Lift

/-! ## 3. The faithfulness hypotheses for `F = {Ψ, Ψ'}` -/

section Pair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "CP" => gwIsoPb_cat om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "UP" => gwIsoPb_UC om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨF" => gwIsoPb_PsiF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨO" => gwIsoPb_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1

include hS hδ in
/-- **`Ψ` on `gwIsoPb_cat` is locally faithful**, for `E ≠ 0`. -/
theorem gwIsoPr_PsiF_locallyFaithful [Nontrivial E] : IsLocallyFaithful (ΨF) :=
  gwIsoPr_liftU_locallyFaithful _ (gwIsoLF_isLocallyFaithful om S j hD hS hF hδ0 hδ hβ)

include hS hδ in
/-- **`Ψ'` on `gwIsoPb_cat` is locally faithful**, for `E ≠ 0`. -/
theorem gwIsoPr_PsiO_locallyFaithful [Nontrivial E] : IsLocallyFaithful (ΨO) :=
  gwIsoPr_liftU_locallyFaithful _
    (gwIsoO_unif_isLocallyFaithful om S j hD hS hF hδ0 hδ hβ ha0 ha1)

include hS hδ in
/-- **`Ψ` on `gwIsoPb_cat` is tangent-faithful at every smooth point**, for `E ≠ 0`. -/
theorem gwIsoPr_PsiF_tangentFaithful [Nontrivial E] (y : (ΨF).P.SmoothLevel) :
    IsTangentFaithfulAt (ΨF) y :=
  gwIsoPr_liftU_tangentFaithful _ (gwIsoLF_isTangentFaithfulAt om S j hD hS hF hδ0 hδ hβ y)

include hS hδ in
/-- **`Ψ'` on `gwIsoPb_cat` is tangent-faithful at every smooth point**, for `E ≠ 0`. -/
theorem gwIsoPr_PsiO_tangentFaithful [Nontrivial E] (y : (ΨO).P.SmoothLevel) :
    IsTangentFaithfulAt (ΨO) y :=
  gwIsoPr_liftU_tangentFaithful _
    (gwIsoO_unif_isTangentFaithfulAt om S j hD hS hF hδ0 hδ hβ ha0 ha1 y)

include hS hδ in
/-- **The tangent-faithfulness hypothesis of `memoir_polyfold_structure`** for `gwIsoPb_UC`,
for `E ≠ 0`. -/
theorem gwIsoPr_tangentFaithful [Nontrivial E] :
    ∀ (α : (CP).Obj), ∀ Ψ ∈ (UP).F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := by
  rintro α Ψ ⟨rfl | rfl, -⟩ y
  · exact gwIsoPr_PsiF_tangentFaithful om S j hD hS hF hδ0 hδ hβ ha0 ha1 y
  · exact gwIsoPr_PsiO_tangentFaithful om S j hD hS hF hδ0 hδ hβ ha0 ha1 y

include hS hδ in
/-- **The local-faithfulness hypothesis of `memoir_polyfold_structure`** for `gwIsoPb_UC`, for
`E ≠ 0`. -/
theorem gwIsoPr_locallyFaithful [Nontrivial E] :
    ∀ (α : (CP).Obj), ∀ Ψ ∈ (UP).F α, IsLocallyFaithful Ψ := by
  rintro α Ψ ⟨rfl | rfl, -⟩
  · exact gwIsoPr_PsiF_locallyFaithful om S j hD hS hF hδ0 hδ hβ ha0 ha1
  · exact gwIsoPr_PsiO_locallyFaithful om S j hD hS hF hδ0 hδ hβ ha0 ha1

end Pair

end GWMemoir
