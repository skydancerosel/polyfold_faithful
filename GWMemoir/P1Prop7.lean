import GWMemoir.P1Prop6
import GWMemoir.P1Glob2Cov

/-!
# Theorem 3.22 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: a covering family with the field `ends`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) and
Theorem 3.22 (the chart family is Hausdorff and proper), for the families `P1GData2`.

The field `ends` of `P1G2Proper` (`GWMemoir.P1Glob2T3`) holds at the charts `T_j`
(`p1prop_ends_T_all`) and `C_{s,j}` (`p1prop6_ends_C`) at every point of the smooth chart, and at
the charts `N_{s,j}` when the middle value `c₁` of the centre is more than `εN` away from `c₀`
(`p1prop_ends_N_all`).  The covering family of `GWMemoir.P1Glob2Cov` takes the middle value of
its ghost-bubble centres `(X, Z, Y)` as any third point `Z`; here `Z` is chosen with
`d(Z, X) > 1/2` (`p1prop7_exists_mid`: of `e₀, e₁, e₂`, at most one is within `1/2` of `X`, as
`d(eᵢ, eⱼ) = √2 > 1`, and at most one is `Y`).  Since `d₀ ≤ d(X, Y) ≤ 2`, `εN = d₀/4 ≤ 1/2`, so the
condition holds at every ghost-bubble centre.

## Main results

* `p1prop7_dist_pt_lt`, **`p1prop7_exists_mid`**, `p1prop7Centre`, `p1prop7CK`,
  `p1prop7CK_mid`;
* `p1prop7_N_cover`: the finite choice of the ghost-bubble centres `p1prop7CK`;
* **`p1prop7_exists_cover`**: for every `nT` a family `D : P1GData2 nN nT nC` with `P1G2Cover D`
  and `εN < d(c₁, c₀)` at every centre of a ghost-bubble chart;
* **`p1prop7_ends`**: the field `ends` of `P1G2Proper` for such a family;
* **`p1prop7_exists_cover_ends`**: for every `nT` a covering family with the field `ends`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. A middle point away from the main value -/

/-- `d(e_i, e_j) > 1` for `i ≠ j` (it is `√2`). -/
lemma p1prop7_dist_pt_lt {i j : Fin 3} (hij : i ≠ j) : 1 < dist (pt i) (pt j) := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq]
  have : (1 : ℝ) < ∑ k, dist ((pt i : E3) k) ((pt j : E3) k) ^ 2 := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [pt, Real.dist_eq]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < _ := Real.sqrt_lt_sqrt zero_le_one this

/-- `d(x, y) ≤ 2` on the unit sphere. -/
lemma p1prop7_dist_le_two (x y : S2) : dist x y ≤ 2 := by
  rw [Subtype.dist_eq]
  have hx : dist (x : E3) 0 = 1 := by rw [dist_zero_right]; exact norm_eq_of_mem_sphere x
  have hy : dist (0 : E3) (y : E3) = 1 := by
    rw [dist_comm, dist_zero_right]; exact norm_eq_of_mem_sphere y
  linarith [dist_triangle (x : E3) 0 y]

/-- **A third point away from `x`**: for `x, y ∈ S²` one of `e₀, e₁, e₂` is not `y` and is more
than `1/2` away from `x`. -/
lemma p1prop7_exists_mid (x y : S2) : ∃ m : S2, m ≠ y ∧ 1 / 2 < dist m x := by
  by_contra H
  push Not at H
  have h01 := p1prop7_dist_pt_lt (by decide : (0 : Fin 3) ≠ 1)
  have h02 := p1prop7_dist_pt_lt (by decide : (0 : Fin 3) ≠ 2)
  have h12 := p1prop7_dist_pt_lt (by decide : (1 : Fin 3) ≠ 2)
  have hne : ∀ i j : Fin 3, i ≠ j → (pt i : S2) ≠ pt j := fun i j h e => h (pt_injective e)
  by_cases e0 : (pt 0 : S2) = y
  · have d1 := H _ (fun e => hne 1 0 (by decide) (e.trans e0.symm))
    have d2 := H _ (fun e => hne 2 0 (by decide) (e.trans e0.symm))
    linarith [dist_triangle_right (pt 1 : S2) (pt 2) x]
  · have d0 := H _ e0
    by_cases e1 : (pt 1 : S2) = y
    · have d2 := H _ (fun e => hne 2 1 (by decide) (e.trans e1.symm))
      linarith [dist_triangle_right (pt 0 : S2) (pt 2) x]
    · have d1 := H _ e1
      linarith [dist_triangle_right (pt 0 : S2) (pt 1) x]

/-- **The centre `(x, m, y)`** for `x ≠ y`, with `m ≠ y` and `d(m, x) > 1/2`. -/
def p1prop7Centre (x y : S2) (h : x ≠ y) : p1Conf3 :=
  ⟨(x, (p1prop7_exists_mid x y).choose, y),
    ⟨fun e => by
      have hd := (p1prop7_exists_mid x y).choose_spec.2
      change x = (p1prop7_exists_mid x y).choose at e
      rw [← e, dist_self] at hd
      linarith, h, (p1prop7_exists_mid x y).choose_spec.1⟩⟩

/-- **The centre `(X, m, Y)` of a pair at distance `≥ d`.** -/
def p1prop7CK {d : ℝ} (hd : 0 < d) (q : P1g2K d) : p1Conf3 :=
  p1prop7Centre q.1.1 q.1.2 (q.ne hd)

/-- **The middle value is more than `d/4` away from the main value** at every centre
`p1prop7CK q`: `d ≤ d(X, Y) ≤ 2`. -/
lemma p1prop7CK_mid {d : ℝ} (hd : 0 < d) (q : P1g2K d) :
    d / 4 < dist (p1Pt (p1prop7CK hd q) 1) (p1Pt (p1prop7CK hd q) 0) := by
  have h1 := (p1prop7_exists_mid q.1.1 q.1.2).choose_spec.2
  have h2 := q.2
  have h3 := p1prop7_dist_le_two q.1.1 q.1.2
  change d / 4 < dist (p1prop7_exists_mid q.1.1 q.1.2).choose q.1.1
  linarith

/-! ## 2. The ghost-bubble centres -/

section Node

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (h1 : ∀ j, A.s0 j = 1)

/-- **Finitely many ghost-bubble centres `p1prop7CK q` reach every `(X, Y)` with
`d(X, Y) ≥ d₀`** (as `p1g2_N_cover`). -/
theorem p1prop7_N_cover (hδ : δ 0 < 2 * Real.pi) {d₀ : ℝ} (hd₀ : 0 < d₀) (rN : P1g2K d₀ → ℝ)
    (hR : ∀ q, P1NFRad hA δ h0 hmono hD (p1prop7CK hd₀ q) (rN q))
    (hS : ∀ q, P1NPSig hA δ h0 hmono hD (rN q)) :
    ∃ t : Finset (P1g2K d₀), ∀ X Y : S2, d₀ ≤ dist X Y → ∃ q ∈ t, ∀ s : Fin 3,
      ∃ z : (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s (hR q) (hS q) h1).O, ∀ i,
        ((p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s (hR q) (hS q) h1).obj z).1.u
          (((p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s (hR q) (hS q) h1).obj z).1.dom.marked i) =
          if i = p1NMain s then X else Y := by
  have hev : ∀ q : P1g2K d₀, ∀ᶠ q' : S2 × S2 in 𝓝 q.1, ∀ s : Fin 3,
      ∃ z : (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s (hR q) (hS q) h1).O, ∀ i,
        ((p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s (hR q) (hS q) h1).obj z).1.u
          (((p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s (hR q) (hS q) h1).obj z).1.dom.marked i) =
          if i = p1NMain s then q'.1 else q'.2 := fun q =>
    eventually_all.2 fun s => p1gn_local hA δ h0 hmono hD hG hσ hδ0 hβ s (hR q) (hS q) h1 hδ
  choose U hUp hUo hUm using fun q => _root_.eventually_nhds_iff.1 (hev q)
  set K : Set (S2 × S2) := {q | d₀ ≤ dist q.1 q.2} with hK
  have hKc : IsCompact K :=
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
  have hKU : K ⊆ ⋃ q, U q := fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, hUm ⟨q, hq⟩⟩
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover U hUo hKU
  refine ⟨t, fun X Y hXY => ?_⟩
  obtain ⟨q, hq, hU⟩ := mem_iUnion₂.1 (ht (show (X, Y) ∈ K from hXY))
  exact ⟨q, hq, hUp q _ hU⟩

end Node

/-! ## 3. The covering family -/

/-- **A covering family of charts whose ghost-bubble centres have the middle value more than
`εN` away from the main value**: for every `nT` there are `nN`, `nC` and `D : P1GData2 nN nT nC`
with `P1G2Cover D` and `εN < d(c₁, c₀)` for every centre `c = cN s j` (the construction of
`p1g2_exists_cover` with the centres `p1prop7CK`). -/
theorem p1prop7_exists_cover (nT : ℕ) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0) := by
  obtain ⟨As, hAs, hcov⟩ := exists_atlas_openCores
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto As rfl
  obtain ⟨CT, hT1, -, -, -, hδT, -, hle, hiff, -, -⟩ := p1nb_D123
  have hE : P1TripObjE0 CT := fun v hv => ((hiff v).1 hv).2
  have hEc : P1TripEc CT := fun v hv hη => (hiff v).2 ⟨hv, hη⟩
  have hs1T : ∀ j, 1 ≤ (ntA2 CT).s0 j := fun j => (hT1 j).ge
  -- the corner chart and the corner centres
  obtain ⟨CC₀, hC1, hL, -, -, hδC, ⟨e, hσe⟩, -, -, HC⟩ := p1corner_exists_chart
  have hCC : p1gCC CC₀ CT = CC₀ := p1gCC_eq (hδC.trans hδT.symm)
  have hσC : P1gcSig (p1gCC CC₀ CT) := by rw [hCC]; exact p1gc_sig_of_eq e hσe
  have hC1' : ∀ j, (p1gCC CC₀ CT).A.s0 j = 1 := by rw [hCC]; exact hC1
  have hL' : (p1gCC CC₀ CT).L = p1NLoc := by rw [hCC]; exact hL
  have HC' : ∀ y : S2, ∃ r, ∃ (_ : P1coRad (p1gCC CC₀ CT) (p1g2CentreD y) r),
      P1csgRad (p1gCC CC₀ CT) r := fun y => by
    obtain ⟨r, -, hR, hD, -⟩ := HC (p1g2CentreD y) isCutoff_stdCutoff
    rw [hCC]
    exact ⟨r, hR, hD⟩
  choose rC hRC hDC using HC'
  obtain ⟨tC, d₀, hd₀, Hcor⟩ := p1g2_C_cover (p1gCC CC₀ CT) hσC hC1' hL' isCutoff_stdCutoff
    rC hRC hDC
  have hε : (0 : ℝ) < d₀ / 4 := by positivity
  -- the charts at `D₁₂₃`
  obtain ⟨r₁, hR₁, hS₁⟩ := p1trip_exists_rad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono
    (p1nb_dense CT) hs1T CT.hδ0 (CT.hδ 0) p1Std
  obtain ⟨ρ', hρ', hET⟩ := p1es_exists_tRad (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono
    (p1nb_dense CT) hs1T p1Std hε
  have hrT : 0 < min r₁ ρ' := lt_min hR₁.pos hρ'
  have hRT := hR₁.rad.mono hrT (min_le_left _ _)
  have hST := p1es_sgSig_mono hS₁ (min_le_left r₁ ρ')
  have hET' := hET.mono (min_le_right r₁ ρ')
  -- the ghost-bubble charts
  obtain ⟨A, hA, h1, hG, -, -, hσ⟩ := p1n_exists_atlas
  have hDN : P1NDense hA CT.δ CT.h0 CT.hmono := p1n_dense hA CT.δ CT.h0 CT.hmono hG CT.hδ CT.hδ0
  have hs1 : ∀ j, 1 ≤ A.s0 j := fun j => (h1 j).ge
  have hs0 : ∀ j, 0 ≤ A.s0 j := fun j => by rw [h1 j]; norm_num
  obtain ⟨r₂, hr₂, hS₂⟩ := p1np_exists_sigRad hA CT.δ CT.h0 CT.hmono hDN hs0
  have HN : ∀ q : P1g2K d₀, ∃ r, P1NFRad hA CT.δ CT.h0 CT.hmono hDN (p1prop7CK hd₀ q) r ∧
      P1NPSig hA CT.δ CT.h0 CT.hmono hDN r ∧
      P1esNRad hA CT.δ CT.h0 CT.hmono hDN (p1prop7CK hd₀ q) r (d₀ / 4) := fun q => by
    obtain ⟨r₀, hR₀⟩ := p1nf_exists_rad hA CT.δ CT.h0 CT.hmono hDN hs1 CT.hδ0 (CT.hδ 0)
      (p1prop7CK hd₀ q)
    obtain ⟨ρ, hρ, hEN⟩ := p1es_exists_nRad hA CT.δ CT.h0 CT.hmono hDN hs0 (p1prop7CK hd₀ q) hε
    have hr : 0 < min r₀ (min r₂ ρ) := lt_min hR₀.pos (lt_min hr₂ hρ)
    exact ⟨min r₀ (min r₂ ρ), hR₀.mono hr (min_le_left _ _),
      hS₂.mono ((min_le_right _ _).trans (min_le_left _ _)),
      hEN.mono ((min_le_right _ _).trans (min_le_right _ _))⟩
  choose rN hRN hSN hEN using HN
  obtain ⟨tN, Hnod⟩ := p1prop7_N_cover hA CT.δ CT.h0 CT.hmono hDN hG hσ CT.hδ0 isCutoff_stdCutoff h1
    (CT.hδ 0) hd₀ rN hRN hSN
  have hmid : ∀ q : P1g2K d₀, d₀ / 4 < dist (p1Pt (p1prop7CK hd₀ q) 1) (p1Pt (p1prop7CK hd₀ q) 0) :=
    fun q => p1prop7CK_mid hd₀ q
  -- the indices
  set fC : Fin tC.card → S2 := fun j => (tC.equivFin.symm j).1 with hfC
  set fN : Fin tN.card → P1g2K d₀ := fun j => (tN.equivFin.symm j).1 with hfN
  have hdN : ∀ j, 2 * (d₀ / 4) + 2 * (d₀ / 4) ≤
      dist (p1Pt (p1prop7CK hd₀ (fN j)) 0) (p1Pt (p1prop7CK hd₀ (fN j)) 2) := fun j => by
    have := (fN j).2
    change d₀ ≤ dist (fN j).1.1 (fN j).1.2 at this
    change _ ≤ dist (fN j).1.1 (fN j).1.2
    linarith
  let D : P1GData2 tN.card nT tC.card := {
    As := As, hAs := hAs, hcov := hcov, GS := GS, δs := CT.δ, h0s := CT.h0,
    hmonos := CT.hmono, hδs := CT.hδ0, CT := CT, hle := hle, hE := hE, hEc := hEc,
    hT1 := hT1, A := A, hA := hA, hDN := hDN, hG := hG, hσ := hσ, h1 := h1,
    cN := fun _ j => p1prop7CK hd₀ (fN j), rN := fun _ j => rN (fN j),
    hRN := fun _ j => hRN (fN j), hSN := fun _ j => hSN (fN j),
    lT := fun _ => 1, ΛT := fun _ => (p1trcLam : Set ℂ),
    hΛT := fun _ => p1tu_lam_sub, κT := fun _ => -1, cT := fun _ => p1Std,
    rT := fun _ => min r₁ ρ', ρT := fun _ => 1, hRT := fun _ => hRT, hST := fun _ => hST,
    hΛo := fun _ => p1trcLam.isOpen, hκT := fun _ => p1trcLam_mem, hρT := fun _ => one_pos,
    CC₀ := CC₀, hC1 := hC1', hL := hL', κC := fun _ j => p1g2CentreD (fC j),
    rC := fun _ j => rC (fC j), hRC := fun _ j => hRC (fC j), hDC := fun _ j => hDC (fC j),
    εN := d₀ / 4, εT := d₀ / 4, hEN := fun _ j => hEN (fN j), hET := fun _ => hET',
    hdNN := fun _ j => hdN j, hdNT := fun _ j => hdN j }
  refine ⟨tN.card, tC.card, D, (p1g2_cover_iff D).2 fun p hp => ?_, fun _ j => hmid (fN j)⟩
  obtain ⟨m, X, Y, rfl⟩ := p1g2_eq_cfg_of_not_conf hp
  by_cases hXY : dist X Y < d₀
  · -- a corner chart
    obtain ⟨y, hy, H⟩ := Hcor X Y hXY
    obtain ⟨j, hfj⟩ : ∃ j, fC j = y :=
      ⟨tC.equivFin ⟨y, hy⟩, by
        change (tC.equivFin.symm (tC.equivFin ⟨y, hy⟩)).1 = y
        rw [Equiv.symm_apply_apply]⟩
    subst hfj
    obtain ⟨z, hz⟩ := H m
    exact ⟨.C m j, by simp, z, p1g2_objEv_of hz⟩
  · -- a ghost-bubble chart
    obtain ⟨q, hq, H⟩ := Hnod X Y (not_lt.1 hXY)
    obtain ⟨j, hfj⟩ : ∃ j, fN j = q :=
      ⟨tN.equivFin ⟨q, hq⟩, by
        change (tN.equivFin.symm (tN.equivFin ⟨q, hq⟩)).1 = q
        rw [Equiv.symm_apply_apply]⟩
    subst hfj
    obtain ⟨s, hs⟩ := p1g2_main_surj m
    subst hs
    obtain ⟨z, hz⟩ := H s
    exact ⟨.N s j, by simp, z, p1g2_objEv_of hz⟩

/-! ## 4. The field `ends` -/

section Ends

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **The field `ends` of `P1G2Proper`** for a family whose ghost-bubble centres have
`εN < d(c₁, c₀)`: at `N_{s,j}` by `p1prop_ends_N_all`, at `T_j` by `p1prop_ends_T_all`, at
`C_{s,j}` by `p1prop6_ends_C`. -/
theorem p1prop7_ends (hmid : ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) :
    ∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
      o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U := by
  intro i hi o
  cases i with
  | sm => exact absurd rfl hi
  | N s j => exact p1prop_ends_N_all D s j o fun _ => hmid s j
  | T j => exact p1prop_ends_T_all D j o
  | C s j => exact p1prop6_ends_C D s j o

/-- **A covering family with the field `ends` of `P1G2Proper`**, for every number `nT` of charts
at `D₁₂₃`. -/
theorem p1prop7_exists_cover_ends (nT : ℕ) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      ∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U := by
  obtain ⟨nN, nC, D, hc, hmid⟩ := p1prop7_exists_cover nT
  exact ⟨nN, nC, D, hc, p1prop7_ends D hmid⟩

end Ends

end GWMemoir
