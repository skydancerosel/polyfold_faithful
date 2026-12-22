import GWMemoir.P1NCa18

/-!
# The transitions near a map with one node: ambient maps between the charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73) and
Proposition 3.39, for the transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a nodal map with
one node, whose ghost sphere carries two marked points.

* `P1ncRadN`, `P1ncRadC`: the conditions on the radii, with **`p1nc1_exists_radN`**,
  **`p1nc1_exists_radC`**;
* **`p1nc1_to_C`**, **`p1nc1_to_N`**: from an isomorphism of the objects at a point of a source
  family with `a = 0`, the lift with values in a corner chart and in a chart with one node;
* `p1nc1_srcN`, `p1nc1_srcC`: the charts themselves as source families.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The radii -/

/-- **The derivative condition at `e_i`** for a map `M_κ ∘ exp(η_x)` on the first sphere. -/
def P1ncNd {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
    {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
    (κ : p1Conf3) (i : Fin 3) (x : (p1NEuSc hA δ h0 hmono hD) 0) : Prop :=
  ∃ (z : S2) (k : E2), (extChartAt 𝓘(ℝ, E2) z).symm k = pt i ∧
    Injective (fderiv ℝ (p1nnF z κ (p1Pt κ i) x) k)

section RadN

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)

/-- **`R` is a radius function for a chart with one node.** -/
def P1ncRadN (R : p1Conf3 → ℝ) : Prop :=
  (∀ κ, 0 < R κ) ∧ ∀ κ x, ‖x‖ < R κ → (∃ ζ : twoSpheres.S → E2,
    P1NGluNeck 1 (δ 0) (p1NEta hA δ h0 hmono hD x) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4) ∧ P1ncNd κ 1 x

theorem p1nc1_exists_radN (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1) :
    ∃ R, P1ncRadN hA hD R := by
  have key : ∀ κ : p1Conf3, ∃ r > 0, ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r →
      (∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (p1NEta hA δ h0 hmono hD x) ζ ∧
        ∀ z, ‖ζ z‖ ≤ 1 / 4) ∧ P1ncNd κ 1 x := fun κ => by
    obtain ⟨r, hr, z, k, hk, hnd⟩ := p1tt_nondeg_pt hA δ h0 hmono hD 1
      (p1nl_pt1_not_mem_N hG hs1) κ
    obtain ⟨r', hr', h'⟩ := p1ng1_exists_neck hA δ h0 hmono hD fun j => (hs1 j).ge
    exact ⟨min r r', lt_min hr hr', fun x hx => ⟨h' x (hx.trans_le (min_le_right _ _)),
      z, k, hk, hnd x (hx.trans_le (min_le_left _ _))⟩⟩
  choose R hR H using key
  exact ⟨R, hR, H⟩

end RadN

section RadC

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1)
  (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)

/-- **`R` is a radius function for a corner chart** near the points with `a₁ ≠ 0`, `a₂ = 0`. -/
def P1ncRadC (R : p1Conf3 → ℝ) : Prop :=
  (∀ κ, 0 < R κ) ∧ ∃ N₂ : Set ((p1ccE2 C) 0), IsOpen N₂ ∧
    (∀ v ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (C.δ 0) (p1ccEt2 C v) ζ ∧
      ∀ z, ‖ζ z‖ ≤ 1 / 4) ∧
    ∀ κ ξ, ‖ξ‖ < R κ → p1ccPB h1 ξ ∈ N₂ ∧ ∀ i : Fin 3, i ≠ 2 → P1ncNd κ i (p1ccOA hσ 0 ξ)

theorem p1nc1_exists_radC : ∃ R, P1ncRadC C h1 hσ R := by
  obtain ⟨ρ, hρ, N₁, N₂, -, hN₂, -, hadm, h⟩ := p1cc_exists_adm (C := C) hσ h1
  have hOc : Continuous fun x : (ntEuSc C) 0 => p1ccOA hσ 0 x := (p1ccOA hσ 0).continuous
  have key : ∀ κ : p1Conf3, ∃ r > 0, ∀ ξ : (ntEuSc C) 0, ‖ξ‖ < r →
      p1ccPB h1 ξ ∈ N₂ ∧ ∀ i : Fin 3, i ≠ 2 → P1ncNd κ i (p1ccOA hσ 0 ξ) := fun κ => by
    obtain ⟨r, hr, z, k, hk, hnd⟩ := p1tt_nondeg_pt (p1csA1_isStdNeck C) C.δ C.h0 C.hmono
      (p1ccD1 C) 0 (p1tt_pt0_not_mem_N (p1csA1_glueCharts C) (p1cc_s0A1 h1)) κ
    obtain ⟨r', hr', z', k', hk', hnd'⟩ := p1tt_nondeg_pt (p1csA1_isStdNeck C) C.δ C.h0 C.hmono
      (p1ccD1 C) 1 (p1nl_pt1_not_mem_N (p1csA1_glueCharts C) (p1cc_s0A1 h1)) κ
    obtain ⟨ρ₃, hρ₃, h₃⟩ := Metric.eventually_nhds_iff.1
      ((hOc.norm.continuousAt (x := 0)).eventually
        (gt_mem_nhds (by rw [map_zero, norm_zero]; exact lt_min hr hr' :
          ‖p1ccOA hσ 0 (0 : (ntEuSc C) 0)‖ < min r r')))
    refine ⟨min ρ ρ₃, lt_min hρ hρ₃, fun ξ hξ => ⟨(h ξ (hξ.trans_le (min_le_left _ _))).2.1,
      fun i hi => ?_⟩⟩
    have h4 := h₃ (y := ξ) (by rw [dist_zero_right]; exact hξ.trans_le (min_le_right _ _))
    fin_cases i
    · exact ⟨z, k, hk, hnd _ (h4.trans_le (min_le_left _ _))⟩
    · exact ⟨z', k', hk', hnd' _ (h4.trans_le (min_le_right _ _))⟩
    · exact absurd rfl hi
  choose R hR H using key
  exact ⟨R, hR, N₂, hN₂, hadm, H⟩

end RadC

/-! ## 2. The lifts from an isomorphism -/

section To

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1) {κw Dw : ℝ}

/-- The source map with the ghost map in another form. -/
lemma p1nc1_ghost_eq {X : Type} {θ : X → S2 → E2} {u : X → S2 → S2}
    (hu : ∀ s y, u s y = (φp).symm (θ s y)) : (fun s y => (φp).symm (θ s y)) = u :=
  funext fun s => funext fun y => (hu s y).symm

include hG hs1 in
/-- **The lift with values in a corner chart** from an isomorphism at a point with `a = 0`. -/
theorem p1nc1_to_C {C : NTChart chain3 ntCentre3} (h1 : ∀ j, C.A.s0 j = 1)
    (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) (hL : C.L = p1NLoc)
    {hD : P1NDense hA C.δ C.h0 C.hmono} (hW : P1ndtWt C.δ κw Dw) {R : p1Conf3 → ℝ}
    (hR : P1ncRadC C h1 hσ R) {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V u : S 0 → S2 → S2}
    {θ : S 0 → S2 → E2} {a c : S 0 → ℂ} {x : S 0 → (p1NEuSc hA C.δ C.h0 C.hmono hD) 0}
    (HS : P1ncSrc hA C.δ C.h0 C.hmono hD U s₀ V θ a c x)
    (hu : ∀ s y, u s y = (φp).symm (θ s y)) {κ κ' : p1Conf3} {l : Fin 3 → Fin 3}
    {τ : Equiv.Perm (Fin 3)} {r' : ℝ} {q₀' : (parDom (ℂ × ℂ) (ntEuSc C)) 0}
    (hq₀' : q₀' ∈ p1cuO C isCutoff_stdCutoff r') (h₁ : q₀'.1.1 ≠ 0) (hq' : ‖q₀'.2‖ < R κ')
    {d : ℝ} {α α' : StableMap omS2 3 3 d}
    (H : P1ncNF stdCutoff κ (a s₀) (P1ncPair (V s₀) (u s₀) (c s₀)) l α)
    (H' : P1ncNF stdCutoff κ' q₀'.1.2 (P1ncPair (p1nc1V q₀'.1.1 q₀'.2) (p1nc1U q₀'.2)
      (nodeSa_c q₀'.1.1)) τ α') (hiso : Nonempty (α.Iso α')) :
    q₀'.1.2 = 0 ∧ ∃ e f V₁ P Q, V₁ ⊆ U ∧ P1ncLab f l τ ∧
      P1ncLiftC C κ κ' r' V₁ s₀ a c V u e f q₀' P Q := by
  obtain ⟨-, N₂, hN₂, hadm, hN⟩ := hR
  obtain ⟨h₂, e, f, he2, hf2, hcc, hl, rV, ru⟩ := p1nc1_base_of_iso (HS.c_ne s₀ HS.far.mem)
    (nodeSa_c_ne_zero _) τ.surjective H H' HS.a_zero hiso
  obtain ⟨V₁, P, Q, hV₁, L⟩ := p1nc1_liftC hA hG hs1 h1 hσ hL hD hW HS he2 hf2
    (hl.cases τ.surjective) hq₀' h₁ h₂ hcc rV (fun y => by rw [ru y, hu])
    (hN κ' _ hq').2 hN₂ (fun v hv => (hadm v hv).imp fun _ h => h.1) (hN κ' _ hq').1
  rw [p1nc1_ghost_eq hu] at L
  exact ⟨h₂, e, f, V₁, P, Q, hV₁, hl, L⟩

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hB : IsStdNeck B}
  {hDB : P1NDense hB δ h0 hmono} (hGC : GlueCharts B) (hσD : P1NSigDisc B)
  (hsB : ∀ j, B.s0 j = 1) (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  (hW : P1ndtWt δ κw Dw)

include hG hs1 hsB hδ0 hδ hW in
/-- **The lift with values in a chart with one node** from an isomorphism at a point with
`a = 0`. -/
theorem p1nc1_to_N {R : p1Conf3 → ℝ} (hR : P1ncRadN hB hDB R) {S : ScBanach} {U : Set (S 0)}
    {s₀ : S 0} {V u : S 0 → S2 → S2} {θ : S 0 → S2 → E2} {a c : S 0 → ℂ}
    {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0} (HS : P1ncSrc hA δ h0 hmono hD U s₀ V θ a c x)
    (hu : ∀ s y, u s y = (φp).symm (θ s y)) {κ κ' : p1Conf3} {l l' : Fin 3 → Fin 3}
    (hl' : Surjective l') {r' : ℝ} (hr' : r' ≤ R κ') {a₀' : ℂ}
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0} (hx' : ‖x₀'‖ < r') {d : ℝ}
    {α α' : StableMap omS2 3 3 d}
    (H : P1ncNF stdCutoff κ (a s₀) (P1ncPair (V s₀) (u s₀) (c s₀)) l α)
    (H' : P1ncNF stdCutoff κ' a₀' (p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB x₀')) l' α')
    (hiso : Nonempty (α.Iso α')) :
    a₀' = 0 ∧ ∃ e f V₁ P X, V₁ ⊆ U ∧ P1ncLab f l l' ∧
      P1ncLiftN hB hDB hGC hσD κ κ' {x | ‖x‖ < r'} V₁ s₀ a c V u e f x₀' P X := by
  obtain ⟨h₂, e, f, he2, hf2, hcc, hl, rV, ru⟩ := p1nc1_base_of_iso (HS.c_ne s₀ HS.far.mem)
    one_ne_zero hl' H (H'.congr rfl (p1ncPair_one _).symm) HS.a_zero hiso
  obtain ⟨V₁, P, X, hV₁, L⟩ := p1nc1_liftN hA hG hs1 hD hB hDB hGC hσD hsB hδ0 hδ hW HS he2 hf2
    hcc (hl.cases hl') rV (fun y => by rw [ru y, hu]) (hR.2 κ' _ (hx'.trans_le hr')).2
    (N₂ := {x | ‖x‖ < r'}) (isOpen_lt continuous_norm continuous_const)
    (fun v hv => (hR.2 κ' v (lt_of_lt_of_le hv hr')).1.imp fun _ h => h.1) hx'
  rw [p1nc1_ghost_eq hu] at L
  exact ⟨h₂, e, f, V₁, P, X, hV₁, hl, L⟩

end To

/-! ## 3. The charts as source families -/

section SrcN

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}

/-- **A chart with one node as a source family** near a point with `a = 0`. -/
theorem p1nc1_srcN {R : p1Conf3 → ℝ} (hR : P1ncRadN hA hD R) (κ : p1Conf3)
    {z₀ : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0} (ha : z₀.1 = 0)
    (hz : ‖z₀.2‖ < R κ) :
    P1ncSrc (S := (ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) hA δ h0 hmono hD
      {z | ‖z.2‖ < R κ} z₀
      (fun z y => p1NPre p1NLoc (p1NEta hA δ h0 hmono hD z.2) (Sum.inl y))
      (fun z y => p1NEta hA δ h0 hmono hD z.2 (Sum.inr y)) (fun z => z.1) (fun _ => 1)
      fun z => z.2 := by
  have hU : IsOpen {z : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 | ‖z.2‖ < R κ} :=
    isOpen_lt continuous_snd.norm continuous_const
  exact p1nc1_src_N hU hz
    ((ScBanach.prodFstOp (ScBanach.const ℂ) (p1NEuSc hA δ h0 hmono hD)).isScSmooth
      (p1nsi_isScDomain hU)) ha
    ((ScBanach.prodSndOp (ScBanach.const ℂ) (p1NEuSc hA δ h0 hmono hD)).isScSmooth
      (p1nsi_isScDomain hU)) fun z hz => (hR.2 κ _ hz).1

end SrcN

section SrcC

variable {C : NTChart chain3 ntCentre3} (h1 : ∀ j, C.A.s0 j = 1)
  (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)

include hσ in
/-- **A corner chart as a source family** near a point with `a₁ ≠ 0`, `a₂ = 0`. -/
theorem p1nc1_srcC {R : p1Conf3 → ℝ} (hR : P1ncRadC C h1 hσ R) (κ : p1Conf3)
    {q₀ : (parDom (ℂ × ℂ) (ntEuSc C)) 0} (h₁ : q₀.1.1 ∈ t4kΛ) (h₂ : q₀.1.2 = 0)
    (hq : ‖q₀.2‖ < R κ) :
    P1ncSrc (S := parDom (ℂ × ℂ) (ntEuSc C)) (p1csA2_isStdNeck C) C.δ C.h0 C.hmono (p1ccD2 C)
      {q | q.1.1 ∈ t4kΛ ∧ ‖q.2‖ < R κ} q₀ (fun q => p1nc1V q.1.1 q.2) (fun q => p1nc1Th q.2)
      (fun q => q.1.2) (fun q => sdnl_cZ q.1.1) fun q => p1ccPB h1 q.2 := by
  obtain ⟨-, N₂, -, hadm, hN⟩ := hR
  have hU : IsOpen {q : (parDom (ℂ × ℂ) (ntEuSc C)) 0 | q.1.1 ∈ t4kΛ ∧ ‖q.2‖ < R κ} :=
    (isOpen_t4kΛ.preimage (continuous_fst.comp continuous_fst)).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  exact p1nc1_src_C h1 hσ hU ⟨h₁, hq⟩
    (((ScBanach.const (ℂ × ℂ)).prodFstOp (ntEuSc C)).isScSmooth (p1nsi_isScDomain hU))
    (fun q hq => hq.1) h₂
    (((ScBanach.const (ℂ × ℂ)).prodSndOp (ntEuSc C)).isScSmooth (p1nsi_isScDomain hU))
    fun q hq => hadm _ (hN κ _ hq.2).1

end SrcC

end GWMemoir
