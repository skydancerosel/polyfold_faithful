import GWMemoir.P1NCYZero

/-!
# The second identity of the patching of the filled section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and
Propositions 4.7, 4.23, 4.25 (pp. 102, 118, 121), for genus `0`, three marked points,
`Q = ℙ¹ = S²`, `J = jStd`, for the filled section `f̃ = p1ncbFill e` of the chart of a stratum
`D_{ij}` and the patching data of `GWMemoir.P1NCTFill`.

The part of the gluing parameter is `Θ⁺ (T_a − T_0)(e + Θ⁻ x)`, with `Θ^± = χ Γ^{±1}` for the
cut-off `χ = p1ncgChi` at the node, while the second model uses `R₂ = Q₂ = χ₄ Γ⁻¹`.

* **`p1ncy_Q2_up`**: `Q₂ Θ⁺ z = z` for every `z` in the fibre at the constant map without disc
  blocks: the neck representatives are unchanged by `χ Γ` and `χ₄ Γ⁻¹` (both cut-offs are `1`
  on the necks), and `(T_a − T_0)(·)` has no disc blocks (`GWMemoir.p1ncd_filled_isFar`);
* **`p1ncy_neck_Dn_R2`**: `Θ⁻ x` and `R₂ x` have the same neck blocks;
* `P1NCYNeckFree`: `T_a w = T_0 w` for `|a| < a₀` and the sections `w` along the constant map
  without neck blocks.  `T_a − T_0` reads `w` only through its neck blocks and through the
  neck rows of `T_0 w` in the far part `s > σ` of the necks (`glKL`, `glTheta`), and the neck
  rows of `T_0 w` coming from the disc blocks of `w` are carried by the disc charts read in the
  necks, `s ≤ σ` (`GWMemoir.FarBound`); `p1ncy_neckFree_zero`, `p1ncy_neckFree_zero_sec`: the
  statement holds at `a = 0` and for `w = 0`;
* **`p1ncy_glue2`**: `P1NCTGlue2 e` under `P1NCYNeckFree`;
* **`p1ncy_I2`**: `P1NCTI2 e` under `P1NCYNeckFree`, with `K₂ = D R₂ − Q₂ D'`;
* **`p1ncy_core`**: `P1NCFCore … f̃ (d + 2)` from `P1NCTQFred`, `P1NCYNeckFree` and the Fredholm
  property of index `d` of `S_a + D N(x)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Glue

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (G : GlueDataN A) (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0)
  (hs0 : ∀ j, 1 ≤ A.s0 j)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "SE" => secScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "TT" => glueFam jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
local notation "FU" => p1ncgFib hA δ h0 hmono hG hδ hδ0
local notation "R2" => p1ncrR2 hA δ h0 hmono hD G hG hδ hδ0 hs0
local notation "Q2" => p1ncrQ2 hA δ h0 hmono G hG hδ hδ0 hs0
local notation "DN" => p1ncgDn hA δ h0 hmono hD G hG hδ hδ0
local notation "UPF" => p1ncgUpF hA δ h0 hmono G hG hδ hδ0

/-! ## 1. `Q₂ Θ⁺` on the forms without disc blocks -/

/-- **`Q₂ Θ⁺ z = z`** for every `z` in the fibre at the constant map without disc blocks. -/
theorem p1ncy_Q2_up {z : SF 0} (hz : (z.1 : fibreBlocks A δ h0 hmono 0).1 = 0) :
    Q2 0 (UPF 0 z) = z := by
  have hχ := p1ncgChi_cut hA
  have h4c := p1ncrChi4_cut hA hs0
  have hmem : (z.1 : fibreBlocks A δ h0 hmono 0) ∈ formsSub jStd A δ h0 hmono :=
    (fibreSpace_eq_formsSub jStd A δ h0 hmono) ▸ z.2
  obtain ⟨ζ, -, hr⟩ := hmem
  have h1 := p1ncgUp_isFormRep hχ hA δ h0 hmono (p1ncgChi_smooth hA) hr
  have h2 := p1ncgDown_isFormRep h4c hA δ h0 hmono p1ncsChi4_smooth h1
  have h3 : IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono)
      (p1ncgDown p1ncsChi4 (p1ncgUp (p1ncgChi hA) ζ)) z.1 := by
    refine ⟨fun i d l => ?_, fun j k => ?_⟩
    · have hd : ∀ l', formDiscRep A i d l' ζ =ᵐ[cyl] 0 := fun l' => by
        refine (hr.1 i d l').symm.trans ?_
        filter_upwards [val_zero_ae (k := 2 + 0) (hd := Neck.δ_nonneg δ h0 hmono 0)] with p hp
        change H.val ((z.1 : fibreBlocks A δ h0 hmono 0).1 (i, d, l')) p = 0
        rw [hz]
        exact hp
      filter_upwards [val_zero_ae (k := 2 + 0) (hd := Neck.δ_nonneg δ h0 hmono 0),
        ae_all_iff.2 hd] with p hp hp'
      change H.val ((z.1 : fibreBlocks A δ h0 hmono 0).1 (i, d, l)) p = _
      rw [hz, p1ncgDown_formDiscRep h4c hA]
      change H.val (0 : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)) p = _
      rw [hp]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      rw [p1ncgUp_formDiscRep hχ hA]
      simp only [hp', Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    · rw [p1ncgDown_formNeckRep h4c hA, p1ncgUp_formNeckRep hχ hA]
      exact hr.2 j k
  refine Subtype.ext ?_
  rw [p1ncrQ2, p1ncsDnF_coe, p1ncgUpF_coe]
  exact h2.unique h3

/-! ## 2. `Θ⁻` and `R₂` on the necks -/

/-- **`Θ⁻ x` and `R₂ x` have the same neck blocks**: both cut-offs are `1` on the necks. -/
theorem p1ncy_neck_Dn_R2 (x : EU 0) :
    ((DN 0 x - R2 0 x).1 : blocks A δ h0 hmono 0).2 = 0 := by
  obtain ⟨-, -, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  set η := p1NEta hA δ h0 hmono hD x with hη
  have hχ := p1ncgChi_cut hA
  have h4c := p1ncrChi4_cut hA hs0
  have h1 := p1ndDown_isRep hχ hA δ h0 hmono (p1ncgChi_smooth hA) hr
  have h2 := p1ndDown_isRep h4c hA δ h0 hmono p1ncsChi4_smooth hr
  have e1 : ((DN 0 x).1 : blocks A δ h0 hmono 0) =
      p1ndThDown hχ δ h0 hmono (p1ncgChi_smooth hA) 0 x.1 := p1ncgDn_coe hA δ h0 hmono hD G hG hδ hδ0 x
  have e2 : ((R2 0 x).1 : blocks A δ h0 hmono 0) =
      p1ndThDown h4c δ h0 hmono p1ncsChi4_smooth 0 x.1 :=
    p1ncsDn_coe hA δ h0 hmono hD G hG hδ hδ0 h4c p1ncsChi4_smooth x
  have key : ((DN 0 x).1 : blocks A δ h0 hmono 0).2 = ((R2 0 x).1 : blocks A δ h0 hmono 0).2 := by
    rw [e1, e2]
    funext jk
    obtain ⟨j, k⟩ := jk
    refine Prod.ext ?_ (H_ext_ae ?_)
    · change (neckBlock _ j k).1 = (neckBlock _ j k).1
      rw [(h1.2 j k).1, (h2.2 j k).1]
      change crd k (p1ndDown (p1ncgChi hA) η (A.node j)) = crd k (p1ndDown p1ncsChi4 η (A.node j))
      rw [p1ndDown_nodal hχ η (p1n_node_nodal j), p1ndDown_nodal h4c η (p1n_node_nodal j)]
    · refine (h1.2 j k).2.trans ((EventuallyEq.of_eq ?_).trans (h2.2 j k).2.symm)
      rw [p1ndDown_neckRep hχ hA, p1ndDown_neckRep h4c hA]
  change ((DN 0 x).1 : blocks A δ h0 hmono 0).2 - ((R2 0 x).1 : blocks A δ h0 hmono 0).2 = 0
  rw [key, sub_self]

/-! ## 3. The statement on the sections without neck blocks -/

/-- **`T_a` agrees with `T_0` on the sections without neck blocks**, for `|a| < a₀`. -/
def P1NCYNeckFree : Prop :=
  ∀ a : ℂ, ‖a‖ < glA0 hG → ∀ w : SE 0, ((w.1 : blocks A δ h0 hmono 0)).2 = 0 → TT a 0 w = DD 0 w

/-- `P1NCYNeckFree` holds at `a = 0`. -/
lemma p1ncy_neckFree_zero (w : SE 0) : TT 0 0 w = DD 0 w :=
  fGlue_zero jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG w

/-- `P1NCYNeckFree` holds for `w = 0`. -/
lemma p1ncy_neckFree_zero_sec (a : ℂ) : TT a 0 0 = DD 0 0 := by
  rw [map_zero, map_zero]

/-! ## 4. The second identity -/

/-- **`Q₂` recovers the part of the gluing parameter**, under `P1NCYNeckFree`. -/
theorem p1ncy_glue2 (hN : P1NCYNeckFree hA δ h0 hmono G hG hδ hδ0) (e : SE 0) :
    P1NCTGlue2 hA δ h0 hmono hD G hG hδ hδ0 hs0 e := by
  rintro ⟨a, x⟩ hp
  have ha0 : ‖a‖ < glA0 hG := hp.1
  by_cases ha : a = 0
  · subst ha
    exact p1nct_glue2_zero hA δ h0 hmono hD G hG hδ hδ0 hs0 e x
  set w := e + DN 0 x with hw
  have hTf : TT a 0 w = filledOp jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG
      ha ha0 0 w :=
    fGlue_of_ne jStd (neckSmooth_of_isStdNeck hA) G δ h0 hmono hA hδ hδ0 hG ha ha0 w
  have hfar := p1ncd_filled_isFar hA δ h0 hmono G hG hδ hδ0 ha ha0
    (σ := Neck.glLength a / 2 - ∑ j, |A.s0 j| - 3) (fun j => by
      have hj : |A.s0 j| ≤ ∑ j, |A.s0 j| :=
        Finset.single_le_sum (f := fun j => |A.s0 j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)
      linarith [neg_abs_le (A.s0 j)]) w
  rw [← hTf] at hfar
  have hg : p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 e (a, x) = UPF 0 (TT a 0 w - DD 0 w) := rfl
  change Q2 0 (p1ncgGlue hA δ h0 hmono hD G hG hδ hδ0 e (a, x)) =
    TT a 0 (e + R2 0 x) - DD 0 (e + R2 0 x)
  rw [hg, p1ncy_Q2_up hA δ h0 hmono G hG hδ hδ0 hs0 hfar.1]
  have hz := hN a ha0 (DN 0 x - R2 0 x) (p1ncy_neck_Dn_R2 hA δ h0 hmono hD G hG hδ hδ0 hs0 x)
  have hsplit : w = (e + R2 0 x) + (DN 0 x - R2 0 x) := by rw [hw]; abel
  rw [hsplit, map_add, map_add (DD 0), hz]
  abel

/-- **`P1NCTI2 e`**: `T_a(e + R₂ x) = Q₂ f̃(a, x) + K₂ x + T₀ e` on the domain, with
`K₂ = D R₂ − Q₂ D'`, under `P1NCYNeckFree`. -/
theorem p1ncy_I2 (hN : P1NCYNeckFree hA δ h0 hmono G hG hδ hδ0) (e : SE 0) :
    P1NCTI2 hA δ h0 hmono hD G hG hδ hδ0 hs0 e :=
  p1nct_I2_of hA δ h0 hmono hD G hG hδ hδ0 hs0
    ⟨p1ncyK2 hA δ h0 hmono hD G hG hδ hδ0 hs0, fun _ hx =>
      p1ncy_I2_zero hA δ h0 hmono hD G hG hδ hδ0 hs0 e
        (p1nct_sub_ball hA δ h0 hmono hD hs0 hx)⟩
    (p1ncy_glue2 hA δ h0 hmono hD G hG hδ hδ0 hs0 hN e)

/-- **Propositions 4.7, 4.23 and 4.25 for the filled section of the chart**, with the
identities of the patching proved: for a smooth point `e`, under `P1NCTQFred`,
`P1NCYNeckFree`, and when the operators `S_a + D N(x)` on level `0` are Fredholm of index `d`
at the smooth points of the domain, `P1NCFCore … f̃ (d + 2)` holds on
`{|a| < a₀} × {‖x‖ < p1nctRad}`. -/
theorem p1ncy_core {e : SE 0} (he : e ∈ (SE).smooth) (hQ : P1NCTQFred hA δ h0 hmono hs0)
    (hN : P1NCYNeckFree hA δ h0 hmono G hG hδ hδ0) {d : ℤ}
    (HF : ∀ a : ℂ, ‖a‖ < glA0 hG → ∀ x : EU 0, ‖x‖ < p1nctRad hA δ h0 hmono hD hs0 →
      x ∈ (EU).smooth →
      (p1ncpOp (p1ncpS hA δ h0 hmono hD G hG hδ hδ0 hs0)
        (p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0) 0 a x).IsFredholm ∧
      fredholmIndex (p1ncpOp (p1ncpS hA δ h0 hmono hD G hG hδ hδ0 hs0)
        (p1ncbN hA δ h0 hmono hD hG hδ hδ0 hs0) 0 a x) = d) :
    P1NCFCore (p1ncgDom hA δ h0 hmono hD hG {x : EU 0 | ‖x‖ < p1nctRad hA δ h0 hmono hD hs0})
      (p1ncbFill hA δ h0 hmono hD G hG hδ hδ0 hs0 e) (d + 2) :=
  p1nct_core hA δ h0 hmono hD G hG hδ hδ0 hs0 he hQ
    (p1ncy_I1 hA δ h0 hmono hD G hG hδ hδ0 hs0 e)
    (p1ncy_I2 hA δ h0 hmono hD G hG hδ hδ0 hs0 hN e) HF

end Glue

end GWMemoir
