import GWMemoir.P1NSmInv10

/-!
# The inverse chart map `Ψ_sm → N_s`: block multipliers into the nodal atlas

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66: the norms of
`H^{3,δ₀}_c(S, u*TQ)` as finite sums of semi-norms) and Lemma 3.17 (pp. 72–74), for the inverse
of the chart map `τ : N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.

The section `η` of the inverse is assembled from sections of trivial bundles (constant atlases
`p1nsCst`), for which the transfers and the Möbius families of the four-point torus are
available.  This file gives the three linear readings, as block multipliers (`p1nsMul`):

* `p1nseMi`: from the blocks of an atlas of `sphere3` at `u = id` to those of the constant atlas
  with values in `ℝ³`; it maps the representatives of `ξ` to those of `y ↦ ι_y ξ(y)`
  (**`p1nseMi_isRep`**);
* `p1nseMp`: from the blocks of the constant atlas of `twoSpheres` with values in `ℝ³` to those of
  `p1NAtlas`; on the first sphere it reads `ℝ³` in the charts at the centres (`lbM`), so that a
  section `ι_y F(y)` of the first sphere vanishing near the node is mapped to `F`
  (**`p1nseMp_isRep`**);
* `p1nseMt`: from the blocks of the constant atlas of `twoSpheres` with values in `ℝ²` to those of
  `p1NAtlas`, `θ Γ_{e₂ → y}` on the first sphere, the identity on the second sphere and on the
  necks; it maps the representatives of `ζ` to those of `p1nseZinv θ ζ` (**`p1nseMt_isRep`**), for
  `θ` vanishing at height `≤ -1/2` and equal to `1` at height `≥ 9/10`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. From `sphere3` at `u = id` to `S² × ℝ³` -/

section Mi

variable (As : SectionAtlas (E := E2) sphere3 ncMU) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- The coefficient of the reading in `ℝ³` on the disc `i`: `χ(p) e_k*(D(φ_z⁻¹)(φ_z y_p) e_l)`. -/
def p1nseMic (o : SIx (p1nsCst E3 As)) (t : SIx As) (p : ℝ × ℝ) : ℝ :=
  if o.1.val = t.1.val then chiP p *
    crd o.2 (fderiv ℝ (chartInv (As.center o.1)) (p1nsPl (As.center o.1) (As.ε o.1) p)
      (Module.finBasis ℝ E2 t.2))
  else 0

lemma contDiff_p1nseMic (o : SIx (p1nsCst E3 As)) (t : SIx As) :
    ContDiff ℝ ∞ (p1nseMic As o t) := by
  unfold p1nseMic
  split_ifs
  · exact contDiff_chiP.mul (p1ns_contDiff_dchart _ _ o.2 t.2)
  · exact contDiff_const

lemma tsupport_p1nseMic (o : SIx (p1nsCst E3 As)) (t : SIx As) :
    tsupport (p1nseMic As o t) ⊆ KP := by
  refine (closure_mono ?_ : tsupport _ ⊆ tsupport chiP).trans tsupport_chiP
  intro p hp
  rw [Function.mem_support] at hp ⊢
  intro h0
  apply hp
  unfold p1nseMic
  split_ifs <;> simp [h0]

/-- **The reading in `ℝ³`** on the blocks of `sphere3`. -/
def p1nseMi : ScOperator (blocks As δ h0 hmono) (blocks (p1nsCst E3 As) δ h0 hmono) :=
  p1nsMul δ h0 hmono (p1nseMic As) (contDiff_p1nseMic As) (tsupport_p1nseMic As)

/-- The disc representative of an atlas of `sphere3` at `u = id`. -/
lemma p1nse_discRep_id (i : Fin As.nd) (l : Fin (Module.finrank ℝ E2)) (ξ : Section E2 sphere3)
    (p : ℝ × ℝ) :
    discRep As i l ξ p = discCut p * crd l (tangentCoordChange 𝓘(ℝ, E2)
      (p1nsDp (As.center i) (As.ε i) p) (As.center i) (p1nsDp (As.center i) (As.ε i) p)
        (ξ (p1nsDp (As.center i) (As.ε i) p))) := rfl

/-- The disc representative of the constant atlas of `sphere3`. -/
lemma p1nse_discRep_cst {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] (i : Fin As.nd) (k : Fin (Module.finrank ℝ E'))
    (w : Section E' sphere3) (p : ℝ × ℝ) :
    discRep (p1nsCst E' As) i k w p = discCut p * crd k (w (p1nsDp (As.center i) (As.ε i) p)) := by
  change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E') (0 : E') (0 : E') (0 : E') _) = _
  rw [tangentCoordChange_self (mem_extChartAt_source _)]
  rfl

/-- **The reading in `ℝ³` maps the representatives of `ξ` to those of `ι ξ`.** -/
theorem p1nseMi_isRep {ξ : Section E2 sphere3} {v : (blocks As δ h0 hmono) 0}
    (hv : IsRep (A := As) ξ v) :
    IsRep (A := p1nsCst E3 As) (fun y => incD y (ξ y)) (p1nseMi As δ h0 hmono 0 v) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl (p1nsCst E3 As)).elim j⟩
  filter_upwards [coeFn_p1nsMul (A := As) (A' := p1nsCst E3 As) (p1nseMic As)
    (contDiff_p1nseMic As) (tsupport_p1nseMic As) v (i, k),
    ae_all_iff.2 fun t : SIx As => hv.1 t.1 t.2] with p h1 h2
  change (H.val ((p1nsMul δ h0 hmono (p1nseMic As) (contDiff_p1nseMic As)
    (tsupport_p1nseMic As) 0 v).1 (i, k)) : ℝ × ℝ → ℝ) p = _
  rw [h1]
  simp only [discBlock] at h2
  simp only [h2]
  have e : ∀ t : SIx As, p1nseMic As (i, k) t p * discRep As t.1 t.2 ξ p =
      if i.val = t.1.val then chiP p * crd k (fderiv ℝ (chartInv (As.center i))
        (p1nsPl (As.center i) (As.ε i) p) (Module.finBasis ℝ E2 t.2)) *
          discRep As t.1 t.2 ξ p else 0 := fun t => by
    unfold p1nseMic; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun t _ => e t]
  refine (p1ns_sum_diag (n := As.nd) (m := Module.finrank ℝ E2) i
    (fun t : Fin As.nd × Fin (Module.finrank ℝ E2) => chiP p * crd k (fderiv ℝ
      (chartInv (As.center i)) (p1nsPl (As.center i) (As.ε i) p) (Module.finBasis ℝ E2 t.2)) *
        discRep As t.1 t.2 ξ p)).trans ?_
  rw [p1nse_discRep_cst]
  simp only [p1nse_discRep_id]
  set z : S2 := As.center i
  set x : S2 := p1nsDp z (As.ε i) p with hx
  have e1 : ∀ l, chiP p * crd k (fderiv ℝ (chartInv z) (p1nsPl z (As.ε i) p)
      (Module.finBasis ℝ E2 l)) * (discCut p * crd l (tangentCoordChange 𝓘(ℝ, E2) x z x (ξ x))) =
      discCut p * (crd k (fderiv ℝ (chartInv z) (p1nsPl z (As.ε i) p) (Module.finBasis ℝ E2 l)) *
        crd l (tangentCoordChange 𝓘(ℝ, E2) x z x (ξ x))) := fun l => by
    have := discCut_mul_chiP p
    calc _ = (discCut p * chiP p) * (crd k (fderiv ℝ (chartInv z) (p1nsPl z (As.ε i) p)
          (Module.finBasis ℝ E2 l)) * crd l (tangentCoordChange 𝓘(ℝ, E2) x z x (ξ x))) := by ring
      _ = _ := by rw [this]
  simp only [e1, ← Finset.mul_sum]
  erw [p1ns_sum_crd]
  have hxs : x ∈ (extChartAt 𝓘(ℝ, E2) z).source := p1nsDp_mem_source z _ p
  have e2 : incD x (tangentCoordChange 𝓘(ℝ, E2) z x x
      (tangentCoordChange 𝓘(ℝ, E2) x z x (ξ x))) =
      fderiv ℝ (chartInv z) (p1nsPl z (As.ε i) p) (tangentCoordChange 𝓘(ℝ, E2) x z x (ξ x)) :=
    incD_tcc z (p1nsPl z (As.ε i) p) _
  rw [← e2, tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hxs⟩,
    mem_extChartAt_source x⟩, tangentCoordChange_self (mem_extChartAt_source x)]

end Mi

/-! ## 2. From `twoSpheres × ℝ³` to `p1NAtlas` -/

section Mp

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The coefficient of the reading of `ℝ³` on a disc centred at `c`: on the first sphere,
`χ(p) e_k*(lbM z (φ_z y_p) e_l)`; `0` on the second sphere. -/
def p1nseMpc (c : S22) (ε : ℝ) (k : Fin (Module.finrank ℝ E2)) (l : Fin (Module.finrank ℝ E3))
    (p : ℝ × ℝ) : ℝ :=
  Sum.elim (fun z => chiP p * crd k (lbM z (p1nsPl z ε p) (Module.finBasis ℝ E3 l)))
    (fun _ => 0) c

variable (A) in
/-- The coefficients of the reading of `ℝ³`, diagonal in the discs. -/
def p1nseMpa (o : SIx (p1NAtlas A hA)) (t : SIx (p1nsCst E3 A)) (p : ℝ × ℝ) : ℝ :=
  if o.1.val = t.1.val then p1nseMpc (A.center o.1) (A.ε o.1) o.2 t.2 p else 0

lemma contDiff_p1nseMpa (o : SIx (p1NAtlas A hA)) (t : SIx (p1nsCst E3 A)) :
    ContDiff ℝ ∞ (p1nseMpa A hA o t) := by
  unfold p1nseMpa
  split_ifs
  · unfold p1nseMpc
    rcases A.center o.1 with z | z
    · exact contDiff_chiP.mul ((contDiff_crd o.2).comp (((contDiff_lbM z).comp
        (contDiff_p1nsPl z _)).clm_apply contDiff_const))
    · exact contDiff_const
  · exact contDiff_const

lemma tsupport_p1nseMpa (o : SIx (p1NAtlas A hA)) (t : SIx (p1nsCst E3 A)) :
    tsupport (p1nseMpa A hA o t) ⊆ KP := by
  refine (closure_mono ?_ : tsupport _ ⊆ tsupport chiP).trans tsupport_chiP
  intro p hp
  rw [Function.mem_support] at hp ⊢
  intro h0
  apply hp
  unfold p1nseMpa
  split_ifs
  · unfold p1nseMpc; rcases A.center o.1 with z | z <;> simp [h0]
  · rfl

/-- **The reading of `ℝ³` into `p1NAtlas`.** -/
def p1nseMp : ScOperator (blocks (p1nsCst E3 A) δ h0 hmono) (blocks (p1NAtlas A hA) δ h0 hmono) :=
  p1nsMul δ h0 hmono (p1nseMpa A hA) (contDiff_p1nseMpa hA) (tsupport_p1nseMpa hA)

/-- The section `ι_y F(y)` on the first sphere, `0` on the second. -/
def p1nseIF (F : S2 → E2) : Section E3 twoSpheres :=
  (Sum.elim (fun y => incD y (F y)) 0 : S22 → E3)

/-- The section `F` on the first sphere, `0` on the second. -/
def p1nseF0 (F : S2 → E2) : Section E2 twoSpheres := (Sum.elim F 0 : S22 → E2)

@[simp] lemma p1nseIF_inl (F : S2 → E2) (y : S2) :
    p1nseIF F (Sum.inl y) = incD y (F y) := rfl
@[simp] lemma p1nseIF_inr (F : S2 → E2) (y : S2) : p1nseIF F (Sum.inr y) = 0 := rfl
@[simp] lemma p1nseF0_inl (F : S2 → E2) (y : S2) : p1nseF0 F (Sum.inl y) = F y := rfl
@[simp] lemma p1nseF0_inr (F : S2 → E2) (y : S2) : p1nseF0 F (Sum.inr y) = 0 := rfl

/-- **The reading of `ℝ³` maps the representatives of `ι F` to those of `F`**: for `W` equal to
`ι_y F(y)` on the first sphere and to `0` on the second, `F` vanishing at the points `χ⁻¹(w)`,
`|w| ≤ e^{-2π}` (with `s₀ = 1`). -/
theorem p1nseMp_isRep (hs : ∀ j, A.s0 j = 1) {F : S2 → E2}
    (hF0 : ∀ w : ℂ, ‖w‖ ≤ Real.exp (-2 * Real.pi) → F (nodeU_chart.symm w) = 0)
    {v : (blocks (p1nsCst E3 A) δ h0 hmono) 0}
    (hv : IsRep (A := p1nsCst E3 A) (p1nseIF F) v) :
    IsRep (A := p1NAtlas A hA) (p1nseF0 F) (p1nseMp hA δ h0 hmono 0 v) := by
  refine ⟨fun (i : Fin A.nd) k => ?_, fun (j : Fin A.nn) k => ?_⟩
  · filter_upwards [coeFn_p1nsMul (A := p1nsCst E3 A) (A' := p1NAtlas A hA) (p1nseMpa A hA)
      (contDiff_p1nseMpa hA) (tsupport_p1nseMpa hA) v (i, k),
      ae_all_iff.2 fun t : SIx (p1nsCst E3 A) => hv.1 t.1 t.2] with p h1 h2
    change (H.val ((p1nsMul δ h0 hmono (p1nseMpa A hA) (contDiff_p1nseMpa hA)
      (tsupport_p1nseMpa hA) 0 v).1 (i, k)) : ℝ × ℝ → ℝ) p = _
    rw [h1]
    simp only [discBlock] at h2
    simp only [h2]
    have e : ∀ t : SIx (p1nsCst E3 A), p1nseMpa A hA (i, k) t p *
        discRep (p1nsCst E3 A) t.1 t.2 (p1nseIF F) p =
        if i.val = t.1.val then p1nseMpc (A.center i) (A.ε i) k t.2 p *
          discRep (p1nsCst E3 A) t.1 t.2 (p1nseIF F) p
        else 0 := fun t => by
      unfold p1nseMpa; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun t _ => e t]
    refine (p1ns_sum_diag (n := A.nd) (m := Module.finrank ℝ E3) i
      (fun t : Fin A.nd × Fin (Module.finrank ℝ E3) => p1nseMpc (A.center i) (A.ε i) k t.2 p *
        discRep (p1nsCst E3 A) t.1 t.2 (p1nseIF F) p)).trans ?_
    simp only [p1ns_discRep_cst]
    rcases hc : A.center i with z | z
    · rw [p1ns_discRep_inl hA hc]
      simp only [p1nseMpc, p1ns_discPt_inl, p1nseIF_inl, p1nseF0_inl]
      dsimp only [Sum.elim]
      set x : S2 := p1nsDp z (A.ε i) p with hx
      have e1 : ∀ l, chiP p * crd k (lbM z (p1nsPl z (A.ε i) p) (Module.finBasis ℝ E3 l)) *
          (discCut p * crd l (incD x (F x))) = discCut p *
            (crd k (lbM z (p1nsPl z (A.ε i) p) (Module.finBasis ℝ E3 l)) *
              crd l (incD x (F x))) := fun l => by
        have := discCut_mul_chiP p
        calc _ = (discCut p * chiP p) * (crd k (lbM z (p1nsPl z (A.ε i) p)
              (Module.finBasis ℝ E3 l)) * crd l (incD x (F x))) := by ring
          _ = _ := by rw [this]
      simp only [e1, ← Finset.mul_sum]
      erw [p1ns_sum_crd]
      have e2 := lbM_incD z (p1nsPl z (A.ε i) p) (F x)
      rw [← p1nsDp_eq] at e2
      erw [e2]
    · rw [p1ns_discRep_inr hA hc]
      simp only [p1nseMpc, p1ns_discPt_inr, p1nseIF_inr, p1nseF0_inr]
      dsimp only [Sum.elim]
      simp
  · have hneck : neckBlock (p1nseMp hA δ h0 hmono 0 v) j k = (0, 0) := by
      change (p1nsMul δ h0 hmono (p1nseMpa A hA) (contDiff_p1nseMpa hA)
        (tsupport_p1nseMpa hA) 0 v).2 (j, k) = (0, 0)
      rw [p1nsMul_neck (A := p1nsCst E3 A) (A' := p1NAtlas A hA) (δ := δ) (h0 := h0)
        (hmono := hmono) (p1nseMpa A hA) (contDiff_p1nseMpa hA) (tsupport_p1nseMpa hA) v]
      rfl
    have hF2 : F (pt 2) = 0 := by
      rw [← p1ns_pt2_eq]; exact hF0 0 (by rw [norm_zero]; positivity)
    have hnode : p1nseF0 F (A.node j) = 0 := by
      rcases p1ns_node_cases j with h | h
      · rw [h]; exact hF2
      · rw [h]; rfl
    rw [hneck]
    refine ⟨?_, ?_⟩
    · change (0 : ℝ) = crd k (p1nseF0 F (A.node j))
      rw [hnode, map_zero]
    · have e0 : H.val (0 : H 3 (Neck.δ_nonneg δ h0 hmono 0)) = 0 :=
        map_zero (valCLM 3 (Neck.δ_nonneg δ h0 hmono 0))
      change (H.val (0 : H 3 (Neck.δ_nonneg δ h0 hmono 0)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
      rw [e0]
      filter_upwards [Lp.coeFn_zero ℝ 2 cyl] with p hp
      rw [hp, Pi.zero_apply]
      change (0 : ℝ) = Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2)
        (p1NFold (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2))) (p1NFold (A.node j))
        (p1NFold (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)))
        (p1nseF0 F (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)))) -
        crd k (p1nseF0 F (A.node j)))
      rw [hnode, map_zero, sub_zero]
      rcases le_or_gt p.1 0 with hp1 | hp1
      · rw [Real.smoothTransition.zero_of_nonpos hp1, zero_mul]
      · obtain ⟨w, hw, h | h⟩ := p1ns_polar_eq hA hs j hp1.le
        · rw [h.2, p1nseF0_inl, hF0 w hw, map_zero, map_zero, mul_zero]
        · rw [h.2, p1nseF0_inr, map_zero, map_zero, mul_zero]

end Mp

/-! ## 3. From `twoSpheres × ℝ²` to `p1NAtlas` -/

section Mt

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The coefficient of the transfer from the chart at `e₂` on a disc centred at `c`: on the first
sphere `χ(p) θ(y_p) e_k*(Γ_{e₂ → z}(y_p) e_l)`; on the second sphere `χ(p) δ_{kl}`. -/
def p1nseMtc (θ : S2 → ℝ) (c : S22) (ε : ℝ) (k l : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) : ℝ :=
  Sum.elim (fun z => chiP p * θ (p1nsDp z ε p) *
    crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z (p1nsDp z ε p) (Module.finBasis ℝ E2 l)))
    (fun _ => chiP p * if k = l then 1 else 0) c

variable (A) in
/-- The coefficients of the transfer from the chart at `e₂`, diagonal in the discs. -/
def p1nseMta (θ : S2 → ℝ) (o : SIx (p1NAtlas A hA)) (t : SIx (p1nsCst E2 A)) (p : ℝ × ℝ) : ℝ :=
  if o.1.val = t.1.val then p1nseMtc θ (A.center o.1) (A.ε o.1) o.2 t.2 p else 0

variable {θ : S2 → ℝ} (hθ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ θ)
  (hθ0 : ∀ y, p1nsHt y ≤ -1 / 2 → θ y = 0)

include hθ hθ0 in
lemma contDiff_p1nseMta (o : SIx (p1NAtlas A hA)) (t : SIx (p1nsCst E2 A)) :
    ContDiff ℝ ∞ (p1nseMta A hA θ o t) := by
  unfold p1nseMta
  split_ifs
  · unfold p1nseMtc
    rcases A.center o.1 with z | z
    · have hθd : ContDiff ℝ ∞ fun p => θ (p1nsDp z (A.ε o.1) p) :=
        contMDiff_iff_contDiff.1 (hθ.comp (contMDiff_p1nsDp z (A.ε o.1)))
      have hht : Continuous fun p => p1nsHt (p1nsDp z (A.ε o.1) p) :=
        contMDiff_p1nsHt.continuous.comp (contMDiff_p1nsDp z (A.ε o.1)).continuous
      refine contDiff_mul_of_compact (contDiff_chiP.mul hθd)
        (K := {p | -1 / 2 ≤ p1nsHt (p1nsDp z (A.ε o.1) p)})
        (U := {p | p1nsDp z (A.ε o.1) p ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source ∩
          (extChartAt 𝓘(ℝ, E2) z).source})
        (fun p hp => by
          simp only [Set.mem_ofPred_eq, not_le] at hp
          rw [hθ0 _ hp.le, mul_zero])
        (isClosed_le continuous_const hht)
        (((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).preimage
          (contMDiff_p1nsDp z (A.ε o.1)).continuous)
        (fun p hp => ⟨p1ns_mem_source_pt2 (by
          simp only [Set.mem_ofPred_eq] at hp; linarith), p1nsDp_mem_source z _ p⟩)
        (p1ns_contDiffOn_tcc (pt 2) z (contMDiff_p1nsDp z (A.ε o.1)) o.2 t.2)
    · exact contDiff_chiP.mul contDiff_const
  · exact contDiff_const

lemma tsupport_p1nseMta (o : SIx (p1NAtlas A hA)) (t : SIx (p1nsCst E2 A)) :
    tsupport (p1nseMta A hA θ o t) ⊆ KP := by
  refine (closure_mono ?_ : tsupport _ ⊆ tsupport chiP).trans tsupport_chiP
  intro p hp
  rw [Function.mem_support] at hp ⊢
  intro h0
  apply hp
  by_cases h : o.1.val = t.1.val
  · simp only [p1nseMta, if_pos h, p1nseMtc]
    rcases A.center o.1 with z | z <;> simp [h0]
  · simp only [p1nseMta, if_neg h]

/-- The identity on the neck blocks, from the blocks of the constant atlas with values in `ℝ²` to
those of `p1NAtlas` (the two have the same type). -/
def p1nseNeck : ScOperator (blocks (p1nsCst E2 A) δ h0 hmono) (blocks (p1NAtlas A hA) δ h0 hmono)
    where
  lvl := (p1nsNeck (p1NAtlas A hA) δ h0 hmono).lvl
  incl_comm := (p1nsNeck (p1NAtlas A hA) δ h0 hmono).incl_comm

/-- **The transfer from the chart at `e₂` into `p1NAtlas`**: the coefficients `p1nseMta` on the
discs, the identity on the necks. -/
def p1nseMt : ScOperator (blocks (p1nsCst E2 A) δ h0 hmono) (blocks (p1NAtlas A hA) δ h0 hmono) :=
  p1nsMul δ h0 hmono (p1nseMta A hA θ) (contDiff_p1nseMta hA hθ hθ0) (tsupport_p1nseMta hA) +
    p1nseNeck hA δ h0 hmono

/-- The section `θ Γ_{e₂ → y} ζ` on the first sphere, `ζ` on the second. -/
def p1nseZinv (θ : S2 → ℝ) (ζ : Section E2 twoSpheres) : Section E2 twoSpheres :=
  Sum.elim (fun y => θ y • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y (ζ (Sum.inl y)))
    fun y => ζ (Sum.inr y)

include hθ hθ0 in
/-- **The transfer from the chart at `e₂` maps the representatives of `ζ` to those of
`p1nseZinv θ ζ`**, for `θ` equal to `1` at height `≥ 9/10` (with `s₀ = 1`). -/
theorem p1nseMt_isRep (hs : ∀ j, A.s0 j = 1) (hθ1 : ∀ y, 9 / 10 ≤ p1nsHt y → θ y = 1)
    {ζ : Section E2 twoSpheres} {v : (blocks (p1nsCst E2 A) δ h0 hmono) 0}
    (hv : IsRep (A := p1nsCst E2 A) ζ v) :
    IsRep (A := p1NAtlas A hA) (p1nseZinv θ ζ) (p1nseMt hA δ h0 hmono hθ hθ0 0 v) := by
  refine ⟨fun (i : Fin A.nd) k => ?_, fun (j : Fin A.nn) k => ?_⟩
  · filter_upwards [coeFn_p1nsMul (A := p1nsCst E2 A) (A' := p1NAtlas A hA) (p1nseMta A hA θ)
      (contDiff_p1nseMta hA hθ hθ0) (tsupport_p1nseMta hA) v (i, k),
      ae_all_iff.2 fun t : SIx (p1nsCst E2 A) => hv.1 t.1 t.2] with p h1 h2
    have hd : (p1nseMt hA δ h0 hmono hθ hθ0 0 v).1 = (p1nsMul δ h0 hmono (p1nseMta A hA θ)
        (contDiff_p1nseMta hA hθ hθ0) (tsupport_p1nseMta hA) 0 v).1 := add_zero _
    change (H.val ((p1nseMt hA δ h0 hmono hθ hθ0 0 v).1 (i, k)) : ℝ × ℝ → ℝ) p = _
    rw [hd, h1]
    simp only [discBlock] at h2
    simp only [h2]
    have e : ∀ t : SIx (p1nsCst E2 A), p1nseMta A hA θ (i, k) t p *
        discRep (p1nsCst E2 A) t.1 t.2 ζ p = if i.val = t.1.val then
          p1nseMtc θ (A.center i) (A.ε i) k t.2 p * discRep (p1nsCst E2 A) t.1 t.2 ζ p
        else 0 := fun t => by
      unfold p1nseMta; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun t _ => e t]
    refine (p1ns_sum_diag (n := A.nd) (m := Module.finrank ℝ E2) i
      (fun t : Fin A.nd × Fin (Module.finrank ℝ E2) => p1nseMtc θ (A.center i) (A.ε i) k t.2 p *
        discRep (p1nsCst E2 A) t.1 t.2 ζ p)).trans ?_
    simp only [p1ns_discRep_cst]
    rcases hc : A.center i with z | z
    · rw [p1ns_discRep_inl hA hc]
      simp only [p1nseMtc, p1ns_discPt_inl, p1nseZinv]
      dsimp only [Sum.elim]
      set x : S2 := p1nsDp z (A.ε i) p with hx
      have e1 : ∀ l, chiP p * θ x * crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z x
          (Module.finBasis ℝ E2 l)) * (discCut p * crd l (ζ (Sum.inl x))) =
          discCut p * θ x * (crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z x
            (Module.finBasis ℝ E2 l)) * crd l (ζ (Sum.inl x))) := fun l => by
        have := discCut_mul_chiP p
        calc _ = (discCut p * chiP p) * θ x * (crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
              z x (Module.finBasis ℝ E2 l)) * crd l (ζ (Sum.inl x))) := by ring
          _ = _ := by rw [this]
      simp only [e1, ← Finset.mul_sum]
      erw [p1ns_sum_crd]
      rw [map_smul, map_smul, smul_eq_mul]
      by_cases hx2 : x ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source
      · rw [tangentCoordChange_comp ⟨⟨hx2, mem_extChartAt_source x⟩, p1nsDp_mem_source z _ p⟩]
        ring
      · have h0 : θ x = 0 := hθ0 x (by
          by_contra h
          exact hx2 (p1ns_mem_source_pt2 (by linarith [not_le.1 h])))
        rw [h0]; ring
    · rw [p1ns_discRep_inr hA hc]
      simp only [p1nseMtc, p1ns_discPt_inr, p1nseZinv]
      dsimp only [Sum.elim]
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [← mul_assoc, mul_comm (chiP p), discCut_mul_chiP]
  · have hneck : neckBlock (p1nseMt hA δ h0 hmono hθ hθ0 0 v) j k = neckBlock v j k := by
      change (p1nsMul δ h0 hmono (p1nseMta A hA θ) (contDiff_p1nseMta hA hθ hθ0)
        (tsupport_p1nseMta hA) 0 v).2 (j, k) + v.2 (j, k) = v.2 (j, k)
      rw [p1nsMul_neck (A := p1nsCst E2 A) (A' := p1NAtlas A hA) (δ := δ)
        (h0 := h0) (hmono := hmono) (p1nseMta A hA θ) (contDiff_p1nseMta hA hθ hθ0)
        (tsupport_p1nseMta hA) v]
      exact zero_add _
    have hnode : p1nseZinv θ ζ (A.node j) = ζ (A.node j) := by
      rcases p1ns_node_cases j with h | h
      · rw [h]
        simp only [p1nseZinv]
        dsimp only [Sum.elim]
        rw [hθ1 _ (by rw [p1nsHt_pt2]; norm_num), one_smul,
          tangentCoordChange_self (mem_extChartAt_source _)]
      · rw [h]; rfl
    have hrep : ∀ p, neckRep (p1NAtlas A hA) j k (p1nseZinv θ ζ) p =
        neckRep (p1nsCst E2 A) j k ζ p := fun p => by
      rw [p1ns_neckRep_cst]
      change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2)
        (p1NFold (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2))) (p1NFold (A.node j))
        (p1NFold (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)))
        (p1nseZinv θ ζ (twoSpheres.polar (A.hol j) (p.1 + A.s0 j, p.2)))) -
          crd k (p1nseZinv θ ζ (A.node j))) = _
      rw [hnode]
      rcases le_or_gt p.1 0 with hp1 | hp1
      · rw [Real.smoothTransition.zero_of_nonpos hp1, zero_mul, zero_mul]
      · obtain ⟨w, hw, h | h⟩ := p1ns_polar_eq hA hs j hp1.le
        · rw [h.2, h.1]
          simp only [p1nseZinv]
          dsimp only [Sum.elim]
          rw [hθ1 _ (p1ns_ht_neck hw), one_smul]
          have hy : nodeU_chart.symm w ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
            p1ns_mem_source_pt2 (by linarith [p1ns_ht_neck hw])
          change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2)
            (nodeU_chart.symm w) (pt 2 : S2) (nodeU_chart.symm w)
            (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm w)
              (nodeU_chart.symm w) (ζ (Sum.inl (nodeU_chart.symm w))))) - _) = _
          rw [tangentCoordChange_comp ⟨⟨hy, mem_extChartAt_source _⟩, hy⟩,
            tangentCoordChange_self hy]
        · rw [h.2, h.1]
          simp only [p1nseZinv]
          dsimp only [Sum.elim]
          change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
            (pt 2 : S2) (pt 2 : S2) _) - _) = _
          rw [tangentCoordChange_self (mem_extChartAt_source _)]
    rw [hneck]
    refine ⟨(hv.2 j k).1.trans ?_, ?_⟩
    · change crd k (ζ (A.node j)) = crd k (p1nseZinv θ ζ (A.node j))
      rw [hnode]
    · filter_upwards [(hv.2 j k).2] with p hp
      rw [hp, hrep]

end Mt

end GWMemoir
