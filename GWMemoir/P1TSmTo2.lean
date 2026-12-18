import GWMemoir.P1TSmTo1
import GWMemoir.P1EvMove2
import GWMemoir.P1CornerEv

/-!
# The charts at `D₁₂₃` and the smooth chart: the evaluation and the `Conf₃` component

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 and
Lemma 3.17 (pp. 70–74), for Theorem 1.12 (p. 9) with genus `0`, three marked points and
`Q = ℙ¹ = S²`: on a chart `T` at the stratum `D₁₂₃` (`p1t1Unif`) the values at the three marked
points of the ghost, `q = (λ, a, η) ↦ (M_c(ex(e₂, η(zᵢ(κ₀ + λ)))))ᵢ`, form an sc-smooth map into
`(S²)³`, although the third point `χ⁻¹(λκ)` moves with `κ = κ₀ + λ`.  On the overlap with the
smooth chart it is the `Conf₃` component of the chart map `τ` (`GWMemoir.P1TSmTo1`).

* **`p1tst_retract_sc`**, **`p1tst_retract_comp`**: on the M-polyfold of an sc-smooth retract
  `O`, a map `F` into a finite-dimensional space which is sc-smooth on an sc-domain `D ⊇ O`,
  followed by a `C^∞` map into a finite-dimensional manifold, is sc-smooth (the case of a
  continuous linear `F` is `p1cev_retract_comp`);
* **`p1tst_eta_incl`**: the section `η` of the ghost-bubble set of `twoSpheres` of a point
  `x ∈ E_c` of the tree chart is the section `p1teSec C x` represented by `x`;
* `p1tstMk` (the evaluations at the three marked points of the ghost, sc-smooth on the domain
  `p1trcDom` by `p1te_D123_sc`: **`p1tst_mk_isScSmooth`**), `p1tstG` (`C^∞`);
  **`p1tst_ev_eq`**: `p1tstEv = p1tstG ∘ p1tstMk`;
* **`p1tst_ev_isScSmooth`**: the evaluation at the three marked points of the ghost is
  sc-smooth on `p1t1Poly`;
* **`p1tst_tau_fst_isScSmooth`**: the `Conf₃` component of `τ` is the restriction to the
  overlap of an sc-smooth map on the chart `T`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. Maps from the M-polyfold of a retract, sc-smooth on a larger domain -/

section Retract

variable {W : ScBanach} {C O : Set (W 0)} (hO : IsScRetract W C O) (o₀ : O)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **On the M-polyfold of a retract `O`, a map into `V` which is sc-smooth on an sc-domain
`D ⊇ O` is sc-smooth.** -/
theorem p1tst_retract_sc {D : Set (W 0)} (hD : IsScDomain W D) (hOD : O ⊆ D) {F : W 0 → V}
    (hF : IsScSmooth (E := W) (F := ScBanach.const V) D F) :
    (saUPolyR hO o₀).IsScSmoothMap (p1cevVPoly V) fun z => F z.down.1 := by
  have hc : Continuous fun z : ULift.{1} O => F z.down.1 :=
    (hF 0).isSc0.continuousOn_base.comp_continuous
      (continuous_subtype_val.comp continuous_uliftDown) fun z => hOD z.down.2
  refine MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ hc.continuousOn fun x _ => ?_
  set ψ := manifoldChart 𝓘(ℝ, V) (Homeomorph.refl V) (chartAt V (F x.down.1)) with hψ
  have hsrc : ∀ v : V, v ∈ ψ.source := fun v => by
    rw [hψ, manifoldChart_source, chartAt_self_eq]
    exact mem_univ _
  have hψa : ∀ v : V, ψ v = v := fun v => by
    change (chartAt V (F x.down.1)).extend 𝓘(ℝ, V) v = v
    rw [chartAt_self_eq]
    rfl
  have himg : (saURetractChart hO o₀) '' univ = O := by
    ext w
    constructor
    · rintro ⟨z, -, rfl⟩; exact z.down.2
    · intro hw; exact ⟨ULift.up ⟨w, hw⟩, mem_univ _, rfl⟩
  refine ⟨saURetractChart hO o₀, ψ, univ, (saUPolyR hO o₀).isChart_of_mem (mem_singleton _),
    isChart_manifoldChart_chartAt _ _, isOpen_univ, mem_univ _,
    fun _ _ => ⟨mem_univ _, mem_univ _⟩, fun z _ => hsrc _, ?_⟩
  rw [himg]
  have hO' := hO
  obtain ⟨R, hR⟩ := hO'
  refine (isScSmoothRetractMap_iff_exists hO).2 ⟨fun y _ => ψ.mapsTo_model _ (hsrc _), R, hR, ?_⟩
  refine (hF.comp R.isScDomain hD R.isScSmooth fun y hy =>
    hOD (hR ▸ R.apply_mem_retract hy)).congr R.isScDomain fun y hy => ?_
  have hRy : R y ∈ O := hR ▸ R.apply_mem_retract hy
  classical
  change F (R y) = ψ (F ((if h : R y ∈ O then ULift.up.{1} (⟨R y, h⟩ : O) else ULift.up o₀).down.1))
  rw [dif_pos hRy, hψa]

variable {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F' H'} [I'.Boundaryless]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {X' : Type*} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] (h' : X' ≃ₜ M')

/-- **The same map followed by a `C^∞` map into a finite-dimensional manifold.** -/
theorem p1tst_retract_comp {D : Set (W 0)} (hD : IsScDomain W D) (hOD : O ⊆ D) {F : W 0 → V}
    (hF : IsScSmooth (E := W) (F := ScBanach.const V) D F) {G : V → X'}
    (hG : ContMDiff 𝓘(ℝ, V) I' ∞ (h' ∘ G)) :
    (saUPolyR hO o₀).IsScSmoothMap (manifoldMPolyfold I' M' h') fun z => G (F z.down.1) :=
  (p1ev_isScSmoothMap_of_contMDiff (Homeomorph.refl V) h' (f := G) hG).comp
    (p1tst_retract_sc hO o₀ hD hOD hF)

end Retract

/-! ## 2. The section of a point of the tree chart, read on `twoSpheres` -/

section Bridge

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C)

/-- **The section `η_x` of the ghost-bubble set of `twoSpheres` of a point `x ∈ E_c`** is the
section `p1teSec C x` represented by `x` along `ntCentre2.fold = p1NFold`. -/
theorem p1tst_eta_incl (x : (ntEuSc C) 0) :
    p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nbIncl C hle x) =
      p1teSec C x := by
  have h1 : IsContSection p1NFold (p1teSec C x) := p1nb_isContSection_iff.1 (p1teSec_spec C x).1
  have h2 : IsRep (A := p1NAtlas (ntA2 C) (p1nb_isStdNeck C)) (δ := C.δ) (h0 := C.h0)
      (hmono := C.hmono) (p1teSec C x) x.1 := (p1nb_isRep_iff (C := C)).1 (p1teSec_spec C x).2.2
  have h3 : IsRep (A := p1NAtlas (ntA2 C) (p1nb_isStdNeck C)) (δ := C.δ) (h0 := C.h0)
      (hmono := C.hmono) (p1teSec C x) (p1nbIncl C hle x).1 := by
    rw [p1nbIncl_val]
    exact h2
  exact p1NEta_eq (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) h1 h3

end Bridge

/-! ## 3. The evaluations at the three marked points of the ghost -/

/-- The three coordinates of `(ℝ²)³ = ℝ² × ℝ² × ℝ²`. -/
def p1tstPr (i : Fin 3) : E2 × E2 × E2 →L[ℝ] E2 :=
  ![ContinuousLinearMap.fst ℝ E2 (E2 × E2),
    (ContinuousLinearMap.fst ℝ E2 E2).comp (ContinuousLinearMap.snd ℝ E2 (E2 × E2)),
    (ContinuousLinearMap.snd ℝ E2 E2).comp (ContinuousLinearMap.snd ℝ E2 (E2 × E2))] i

/-- **The values at the three marked points of the ghost of `M_c ∘ exp_{u₀}(w)`**:
`w ↦ (M_c(ex(e₂, wᵢ)))ᵢ`. -/
def p1tstG (c : p1Conf3) (w : E2 × E2 × E2) : Fin 3 → S2 :=
  fun i => p1Mob c (p1NLoc.ex ⟨pt 2, p1tstPr i w⟩)

/-- **`p1tstG` is `C^∞`** from `(ℝ²)³` into `(S²)³`. -/
theorem contMDiff_p1tstG (c : p1Conf3) :
    ContMDiff 𝓘(ℝ, E2 × E2 × E2) (powModel E2 3) ∞ (p1tstG c) :=
  p1ev_contMDiff_pi fun i =>
    (contMDiff_p1Mob_left c).comp ((p1cev_contMDiff_ex (pt 2)).comp (p1tstPr i).contDiff.contMDiff)

section Mk

variable (C : NTChart sphTree2 ntCentre2)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The evaluations at the three marked points of the ghost**, `χ⁻¹(λ), -e₂, χ⁻¹(λκ)`,
`κ = κ₀ + λ`, on the chart domain: `z = (λ, a, x) ↦ (η_x(zᵢ(κ)))ᵢ`. -/
def p1tstMk (l κ₀ : ℂ) (z : (parDom (ℂ × V) (ntEuSc C)) 0) : E2 × E2 × E2 :=
  (p1teMark C l (p1TripLab 0) κ₀ z, p1teMark C l (p1TripLab 1) κ₀ z,
    p1teMark C l (p1TripLab 2) κ₀ z)

lemma p1tstPr_mk (l κ₀ : ℂ) (z : (parDom (ℂ × V) (ntEuSc C)) 0) (i : Fin 3) :
    p1tstPr i (p1tstMk C l κ₀ z) = p1teSec C z.2 (Sum.inr (p1tstGh l (κ₀ + z.1.1) i)) := by
  have e : p1tstPr i (p1tstMk C l κ₀ z) = p1teMark C l (p1TripLab i) κ₀ z := by
    fin_cases i <;> rfl
  rw [e]
  change p1teEv C (p1TripMarked l (κ₀ + z.1.1) (p1TripLab i)) z.2 = _
  rw [p1tstGh_lab]
  rfl

/-- **The evaluations at the three marked points of the ghost are sc-smooth** on the domain
`{κ₀ + λ ∈ Λ₀} × U` (`p1te_D123_sc`). -/
theorem p1tst_mk_isScSmooth (l : ℂ) {Λ₀ : Set ℂ} (hΛ : IsOpen Λ₀)
    (hΛl : Λ₀ ⊆ {κ | P1TripLam l κ}) (κ₀ : ℂ) {U : Set ((parDom V (ntEuSc C)) 0)}
    (hU : IsOpen U) :
    IsScSmooth (E := parDom (ℂ × V) (ntEuSc C)) (F := ScBanach.const (E2 × E2 × E2))
      (p1trcDom Λ₀ κ₀ U) (p1tstMk C l κ₀) := by
  have hD := p1trcDom_isScDomain (V := V) (E := ntEuSc C) (κ₀ := κ₀) hU hΛ
  obtain ⟨h, -, -⟩ := p1te_D123_sc C (V := V) l hΛ hΛl κ₀ hU
  have hp := (h (p1TripLab 0)).scPair hD ((h (p1TripLab 1)).scPair hD (h (p1TripLab 2)))
  exact (p1cev_clm_isScSmooth (W := (ScBanach.const E2).prod
    ((ScBanach.const E2).prod (ScBanach.const E2))) (ContinuousLinearMap.id ℝ (E2 × E2 × E2))).comp
      hD (isScDomain_univ _) hp (mapsTo_univ _ _)

end Mk

/-! ## 4. The evaluation on the chart at `D₁₂₃` -/

section Ev

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The values at the three marked points of the ghost are `p1tstG ∘ p1tstMk`.** -/
theorem p1tst_ev_eq (l κ₀ : ℂ) (c : p1Conf3)
    (z : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) :
    p1tstEv (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) l (κ₀ + z.1.1) c
        (p1nbIncl C hle z.2) = p1tstG c (p1tstMk C l κ₀ z) := by
  funext i
  unfold p1tstEv p1NMap0
  rw [p1tst_eta_incl C hle, p1tstG, p1tstPr_mk]
  rfl

/-- **The evaluation at the three marked points of the ghost is sc-smooth on the chart at
`D₁₂₃`**: `z = (λ, a, η) ↦ (M_c(ex(e₂, η(zᵢ(κ₀ + λ)))))ᵢ` from `p1t1Poly` into `(S²)³`. -/
theorem p1tst_ev_isScSmooth {l : ℂ} {Λ₀ : Set ℂ} (hΛo : IsOpen Λ₀)
    (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) {κ₀ : ℂ} (hκ : κ₀ ∈ Λ₀) (c : p1Conf3) {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) :
    (p1t1Poly C hβ hΛo hκ hr hρ).IsScSmoothMap (powMPolyfold E2 S2 3) fun z =>
      (ULift.up (p1tstEv (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) l
        (κ₀ + z.down.1.1.1) c (p1nbIncl C hle z.down.1.2)) : ULift.{1} (Fin 3 → S2)) := by
  have hU : IsOpen (ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) ρ {x | ‖x‖ < r}) :=
    isOpen_ppDom (isOpen_lt continuous_norm continuous_const)
  have e : (fun z : ULift.{1} (p1t1O C hβ Λ₀ κ₀ r ρ) =>
      (ULift.up (p1tstEv (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) l
        (κ₀ + z.down.1.1.1) c (p1nbIncl C hle z.down.1.2)) : ULift.{1} (Fin 3 → S2))) =
      fun z => ULift.up (p1tstG c (p1tstMk C l κ₀ z.down.1)) :=
    funext fun z => congrArg ULift.up (p1tst_ev_eq C hle l κ₀ c z.down.1)
  rw [e]
  exact p1tst_retract_comp (p1t1_isScRetract C hβ hΛo κ₀ r ρ) (p1t1O0 C hβ hκ hr hρ)
    Homeomorph.ulift (p1trcDom_isScDomain hU hΛo) (p1t1O_sub_cr C hβ le_rfl le_rfl)
    (p1tst_mk_isScSmooth C l hΛo hΛ κ₀ hU) (G := fun w => ULift.up (p1tstG c w))
    (contMDiff_p1tstG c)

end Ev

/-! ## 5. The `Conf₃` component of the chart map -/

section Tau

variable {C : NTChart sphTree2 ntCentre2} {hle : P1NBLe C} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {l : ℂ} {Λ₀ : Set ℂ} {hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}} {κ₀ : ℂ} {c : p1Conf3} {r ρ : ℝ}
  {hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r}
  {hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r}
  {hE : P1TripObjE0 C} {h1 : ∀ j, (ntA2 C).s0 j = 1} {hΛo : IsOpen Λ₀} {hκ : κ₀ ∈ Λ₀}
  {hρ : 0 < ρ}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hT : p1t1Ob C hle hβ hΛ κ₀ ρ hR ⊆ ⋃ i, Ob i}
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦT" => p1tstT C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- **The `Conf₃` component of `τ` is the restriction to the overlap of an sc-smooth map** on
the chart `T` at `D₁₂₃` into `(S²)³`. -/
theorem p1tst_tau_fst_isScSmooth :
    ∃ F : (ΦT).O → ULift.{1} (Fin 3 → S2), (ΦT).P.IsScSmoothMap (powMPolyfold E2 S2 3) F ∧
      ∀ q ∈ p1nstV ΦT Φs, F q = ULift.up (p1Pt (p1nstTau ΦT Φs q).1) :=
  ⟨fun z => ULift.up (p1tstEv (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) l
      (κ₀ + z.down.1.1.1) c (p1nbIncl C hle z.down.1.2)),
    p1tst_ev_isScSmooth C hle hβ hΛo hΛ hκ c hR.pos hρ,
    fun _ hq => congrArg ULift.up (p1tst_tau_fst hr' hrR' h₂ hq).symm⟩

end Tau

end GWMemoir
