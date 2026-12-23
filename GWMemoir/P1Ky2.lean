import GWMemoir.P1Ky1

/-!
# The gluing of the forms on the chain over two gluing parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 and §4.4, for the domain
which is a chain of three spheres `A ∼ B ∼ C` and the gluing parameters `a = (a₁, a₂)`.

A form on the glued surface is described by three forms `(Ω_A, Ω_B, Ω_C)` with
`Ω_B = I_{a₁}^* Ω_A` for `a₁ ≠ 0` and `Ω_C = I_{a₂}^* r^* Ω_B` for `a₂ ≠ 0` (`P1kyCpt`).

* `P1kyGl a U Φ Ω`: the form `Φ` along `U` on the chain, glued at both nodes, is `Ω`;
* `P1kyGl.add`, `P1kyGl.congr`; `p1kyCut`, **`P1kyGl.mul`**: the gluing of a sum and of the product
  with a function which is constant near the nodes.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. One node -/

section One

variable {b : ℂ} {W : twoSpheres.S → S2} {Φ Φ' : Form E2 twoSpheres}

/-- Where the second sphere enters the glueing, the point is high. -/
lemma p1ky_high (hR : 10 ≤ glLength b) {z : S2} (h : zyB b z ≠ 1) :
    999 / 1000 < p1nsHt z := by
  have hn : z ≠ -pt 2 := fun hn => h (by rw [hn]; exact t4kG_neg _)
  by_cases h0 : nodeU_chart z = 0
  · rw [(nodeSa_chi_eq_zero_iff hn).1 h0, p1nsHt_pt2]; norm_num
  · obtain ⟨p, rfl, -⟩ := p1bz11_exists_PS hn h0
    have e := zyB_PS b (p.1 - 1) p.2
    rw [show ((p.1 - 1 + 1, p.2) : ℝ × ℝ) = p from Prod.ext (by ring) rfl] at e
    rw [p1bx17_ht_PS]
    refine p1ky_Hs ?_
    by_contra hc
    exact h (e.trans (isCutoff_stdCutoff.one_of_le _ (by linarith)))

/-- Where the first sphere enters the glueing, the image under `I_b` is high. -/
lemma p1ky_high' (hb : b ∈ t4kΛ) (hR : 10 ≤ glLength b) {z : S2} (h : zyB b z ≠ 0) :
    999 / 1000 < p1nsHt (t4kI b z) := by
  by_cases hn : z = -pt 2
  · have e : t4kI b z = pt 2 := by rw [hn, ← t4kI_pt2 hb, t4kI_invol hb]
    rw [e, p1nsHt_pt2]; norm_num
  · have h0 : nodeU_chart z ≠ 0 := fun h0 => h (by
      rw [(nodeSa_chi_eq_zero_iff hn).1 h0]; exact t4kG_pt2 _)
    obtain ⟨p, rfl, -⟩ := p1bz11_exists_PS hn h0
    have e := zyB_PS b (p.1 - 1) p.2
    rw [show ((p.1 - 1 + 1, p.2) : ℝ × ℝ) = p from Prod.ext (by ring) rfl] at e
    rw [zyI_PS hb, p1bx17_ht_PS]
    refine p1ky_Hs ?_
    by_contra hc
    refine h (e.trans ?_)
    have k := isCutoff_stdCutoff.symm (p.1 - 1 - glLength b / 2)
    simp only at hc
    rw [isCutoff_stdCutoff.one_of_le _ (by linarith)] at k
    change stdCutoff (p.1 - 1 - glLength b / 2) = 0
    linarith

lemma p1ky_pull_apply (N : Diffeomorph 𝐈 𝐈 S2 S2 ∞) (ξ : Form E2 sphere3) (z : S2) :
    zwPull N ξ z = (ξ (N z)).comp (mfderiv 𝐈 𝐈 N z : E2 →L[ℝ] E2) := rfl

lemma p1ky_Pf_add (z : S2) : p1bucPf b W (Φ + Φ') z = p1bucPf b W Φ z + p1bucPf b W Φ' z := by
  by_cases h : b = 0 ∨ zyB b z = 1
  · rw [p1buc6_far h, p1buc6_far h, p1buc6_far h]; rfl
  · obtain ⟨h0, h⟩ := not_or.1 h
    rw [p1buc6_ne h0 h, p1buc6_ne h0 h, p1buc6_ne h0 h, ← ContinuousLinearMap.comp_add]
    congr 1
    have e1 : p1bucTp W (Φ + Φ') z = p1bucTp W Φ z + p1bucTp W Φ' z :=
      ContinuousLinearMap.comp_add _ _ _
    have e2 : p1bucTm W (Φ + Φ') = p1bucTm W Φ + p1bucTm W Φ' :=
      funext fun w : S2 => ContinuousLinearMap.comp_add _ _ _
    have e3 : zwPull (t4kI b) (p1bucTm W (Φ + Φ')) z =
        zwPull (t4kI b) (p1bucTm W Φ) z + zwPull (t4kI b) (p1bucTm W Φ') z := by
      rw [e2, zwPull_add]; rfl
    rw [e1, e3, smul_add, smul_add]
    abel

lemma p1ky_Mf_add (w : S2) : p1bucMf b W (Φ + Φ') w = p1bucMf b W Φ w + p1bucMf b W Φ' w := by
  by_cases h : b = 0
  · rw [p1buc6_Mf0 h, p1buc6_Mf0 h, p1buc6_Mf0 h]; rfl
  · rw [p1buc6_Mf1 h, p1buc6_Mf1 h, p1buc6_Mf1 h, p1ky_pull_apply, p1ky_Pf_add]
    exact ContinuousLinearMap.add_comp _ _ _

lemma p1ky_Pf_smul (c : ℝ) (z : S2) : p1bucPf b W (c • Φ) z = c • p1bucPf b W Φ z := by
  by_cases h : b = 0 ∨ zyB b z = 1
  · rw [p1buc6_far h, p1buc6_far h]; rfl
  · obtain ⟨h0, h⟩ := not_or.1 h
    rw [p1buc6_ne h0 h, p1buc6_ne h0 h, ← ContinuousLinearMap.comp_smul]
    congr 1
    have e1 : p1bucTp W (c • Φ) z = c • p1bucTp W Φ z := ContinuousLinearMap.comp_smul _ _ _
    have e2 : zwPull (t4kI b) (p1bucTm W (c • Φ)) z = c • zwPull (t4kI b) (p1bucTm W Φ) z := by
      have e3 : p1bucTm W (c • Φ) (t4kI b z) = c • p1bucTm W Φ (t4kI b z) :=
        ContinuousLinearMap.comp_smul _ _ _
      rw [p1ky_pull_apply, p1ky_pull_apply, e3]
      exact ContinuousLinearMap.smul_comp _ _ _
    rw [e1, e2, smul_add, smul_comm c, smul_comm c]

/-- **The glueing of a product** with functions which are the same constant near the node, on the
first sphere. -/
lemma p1ky_Pf_mul (hb : ‖b‖ < 1 / 2) (hR : b ≠ 0 → 10 ≤ glLength b) {χ₁ χ₂ : S2 → ℝ} {c : ℝ}
    (h₁ : ∀ y, 999 / 1000 ≤ p1nsHt y → χ₁ y = c) (h₂ : ∀ y, 999 / 1000 ≤ p1nsHt y → χ₂ y = c)
    {Ψ : Form E2 twoSpheres} (e₁ : ∀ z : S2, Ψ (Sum.inl z) = χ₁ z • Φ (Sum.inl z))
    (e₂ : ∀ z : S2, Ψ (Sum.inr z) = χ₂ z • Φ (Sum.inr z)) {z : S2} (hz : z ∈ p1bxWp b) :
    p1bucPf b W Ψ z = χ₁ z • p1bucPf b W Φ z := by
  by_cases h : b = 0 ∨ zyB b z = 1
  · rw [p1buc6_far h, p1buc6_far h, e₁]
  · obtain ⟨h0, h1⟩ := not_or.1 h
    have hz' := hz.resolve_left h0
    rw [h₁ z (p1ky_high (hR h0) h1).le, ← p1ky_Pf_smul]
    refine p1buc6_congr hb rfl ?_ fun _ _ => ⟨rfl, ?_⟩
    · rw [e₁, h₁ z (p1ky_high (hR h0) h1).le]; rfl
    · rw [e₂, h₂ _ (p1ky_high' ⟨h0, hb⟩ (hR h0) hz').le]; rfl

/-- The same on the second sphere. -/
lemma p1ky_Mf_mul (hb : ‖b‖ < 1 / 2) (hR : b ≠ 0 → 10 ≤ glLength b) {χ₁ χ₂ : S2 → ℝ} {c : ℝ}
    (h₁ : ∀ y, 999 / 1000 ≤ p1nsHt y → χ₁ y = c) (h₂ : ∀ y, 999 / 1000 ≤ p1nsHt y → χ₂ y = c)
    {Ψ : Form E2 twoSpheres} (e₁ : ∀ z : S2, Ψ (Sum.inl z) = χ₁ z • Φ (Sum.inl z))
    (e₂ : ∀ z : S2, Ψ (Sum.inr z) = χ₂ z • Φ (Sum.inr z))
    (hW : ∀ w : S2, W (Sum.inr w) ∈ (φp).source) {w : S2} (hw : w ∈ p1bxWm b) :
    p1bucMf b W Ψ w = χ₂ w • p1bucMf b W Φ w := by
  by_cases h : b = 0 ∨ zyB b (t4kI b w) = 0
  · rw [p1buc6_far' hb (hW w) h, p1buc6_far' hb (hW w) h, e₂]
  · obtain ⟨h0, h1⟩ := not_or.1 h
    have hw' := hw.resolve_left h0
    have hb' : b ∈ t4kΛ := ⟨h0, hb⟩
    have k1 := (p1ky_high (hR h0) hw').le
    have k2 := (p1ky_high' hb' (hR h0) h1).le
    rw [t4kI_invol hb'] at k2
    rw [p1buc6_Mf1 h0, p1buc6_Mf1 h0, p1ky_pull_apply, p1ky_pull_apply,
      p1ky_Pf_mul hb hR h₁ h₂ e₁ e₂ (Or.inr h1), h₁ _ k1, h₂ _ k2]
    rfl

/-- The glueing of forms which vanish near the point. -/
lemma p1ky_Pf_zero {z : S2} (h1 : Φ (Sum.inl z) = 0)
    (h2 : b ≠ 0 → zyB b z ≠ 1 → Φ (Sum.inr (t4kI b z)) = 0) : p1bucPf b W Φ z = 0 := by
  by_cases h : b = 0 ∨ zyB b z = 1
  · rw [p1buc6_far h, h1]
  · obtain ⟨h0, h⟩ := not_or.1 h
    have e1 : p1bucTp W Φ z = 0 := by unfold p1bucTp; rw [h1]; exact ContinuousLinearMap.comp_zero _
    have e2 : zwPull (t4kI b) (p1bucTm W Φ) z = 0 := by
      have e3 : p1bucTm W Φ (t4kI b z) = 0 := by
        unfold p1bucTm; rw [h2 h0 h]; exact ContinuousLinearMap.comp_zero _
      rw [p1ky_pull_apply, e3]; exact ContinuousLinearMap.zero_comp _
    rw [p1buc6_ne h0 h, e1, e2, smul_zero, smul_zero, add_zero]
    exact ContinuousLinearMap.comp_zero _

end One

/-! ## 2. The chain -/

/-- **The gluing parameters are small**: the two necks are long. -/
structure P1kyLg (a : ℂ × ℂ) : Prop where
  half₁ : ‖a.1‖ < 1 / 2
  half₂ : ‖a.2‖ < 1 / 2
  len₁ : a.1 ≠ 0 → 10 ≤ glLength a.1
  len₂ : a.2 ≠ 0 → 10 ≤ glLength a.2

/-- **Three forms which define a form on the glued surface.** -/
structure P1kyCpt (a : ℂ × ℂ) (Ω : Form E2 chain3.X) : Prop where
  c₁ : a.1 ≠ 0 → p1byCmp 1 Ω = zwPull (t4kI a.1) (p1byCmp 0 Ω)
  c₂ : a.2 ≠ 0 → p1byCmp 2 Ω = zwPull (t4kI a.2) (p1byRot (p1byCmp 1 Ω))

/-- **The form `Φ` along `U`, glued at both nodes, is `Ω`.**  On the middle sphere each node is
used at height `≥ -1/2`, seen from this node. -/
structure P1kyGl (a : ℂ × ℂ) (U : chain3.X.S → S2) (Φ Ω : Form E2 chain3.X) : Prop where
  A : ∀ z ∈ p1bxWp a.1, p1bucPf a.1 (p1cgW1 U) (p1byPull0 Φ) z = p1byCmp 0 Ω z
  B₁ : ∀ w ∈ p1bxWm a.1, -1 / 2 ≤ p1nsHt w →
    p1bucMf a.1 (p1cgW1 U) (p1byPull0 Φ) w = p1byCmp 1 Ω w
  B₂ : ∀ z ∈ p1bxWp a.2, -1 / 2 ≤ p1nsHt z →
    p1bucPf a.2 (p1cgW2 U) (p1byPull1 Φ) z = p1byRot (p1byCmp 1 Ω) z
  C : ∀ w ∈ p1bxWm a.2, p1bucMf a.2 (p1cgW2 U) (p1byPull1 Φ) w = p1byCmp 2 Ω w

/-- Two forms agree on the parts of the spheres which are used. -/
structure P1kyEq (a : ℂ × ℂ) (Ω Ω' : Form E2 chain3.X) : Prop where
  A : ∀ z ∈ p1bxWp a.1, p1byCmp 0 Ω z = p1byCmp 0 Ω' z
  B₁ : ∀ w ∈ p1bxWm a.1, -1 / 2 ≤ p1nsHt w → p1byCmp 1 Ω w = p1byCmp 1 Ω' w
  B₂ : ∀ z ∈ p1bxWp a.2, -1 / 2 ≤ p1nsHt z → p1byRot (p1byCmp 1 Ω) z = p1byRot (p1byCmp 1 Ω') z
  C : ∀ w ∈ p1bxWm a.2, p1byCmp 2 Ω w = p1byCmp 2 Ω' w

section Chain

variable {a : ℂ × ℂ} {U : chain3.X.S → S2} {Φ Φ' Ω Ω' : Form E2 chain3.X}

lemma P1kyGl.congr (h : P1kyGl a U Φ Ω) (e : P1kyEq a Ω Ω') : P1kyGl a U Φ Ω' :=
  ⟨fun z hz => (h.A z hz).trans (e.A z hz), fun w hw hh => (h.B₁ w hw hh).trans (e.B₁ w hw hh),
    fun z hz hh => (h.B₂ z hz hh).trans (e.B₂ z hz hh), fun w hw => (h.C w hw).trans (e.C w hw)⟩

lemma p1ky_rot_add (ξ ζ : Form E2 sphere3) : p1byRot (ξ + ζ) = p1byRot ξ + p1byRot ζ :=
  zwPull_add _ _ _

lemma p1ky_pull1_add (Φ Φ' : Form E2 chain3.X) :
    p1byPull1 (Φ + Φ') = p1byPull1 Φ + p1byPull1 Φ' := by
  refine funext fun x : S2 ⊕ S2 => ?_
  rcases x with x | x
  · exact congrFun (p1ky_rot_add (p1byCmp 1 Φ) (p1byCmp 1 Φ')) x
  · rfl

lemma p1ky_pull0_add (Φ Φ' : Form E2 chain3.X) :
    p1byPull0 (Φ + Φ') = p1byPull0 Φ + p1byPull0 Φ' := by
  refine funext fun x : S2 ⊕ S2 => ?_
  rcases x with x | x <;> rfl

lemma P1kyGl.add (h : P1kyGl a U Φ Ω) (h' : P1kyGl a U Φ' Ω') : P1kyGl a U (Φ + Φ') (Ω + Ω') where
  A z hz := by rw [p1ky_pull0_add, p1ky_Pf_add, h.A z hz, h'.A z hz]; rfl
  B₁ w hw hh := by rw [p1ky_pull0_add, p1ky_Mf_add, h.B₁ w hw hh, h'.B₁ w hw hh]; rfl
  B₂ z hz hh := by
    rw [p1ky_pull1_add, p1ky_Pf_add, h.B₂ z hz hh, h'.B₂ z hz hh]
    exact (congrFun (p1ky_rot_add (p1byCmp 1 Ω) (p1byCmp 1 Ω')) z).symm
  C w hw := by rw [p1ky_pull1_add, p1ky_Mf_add, h.C w hw, h'.C w hw]; rfl

lemma P1kyCpt.add (h : P1kyCpt a Ω) (h' : P1kyCpt a Ω') : P1kyCpt a (Ω + Ω') where
  c₁ h0 := by
    have e : ∀ v, p1byCmp v (Ω + Ω') = p1byCmp v Ω + p1byCmp v Ω' := fun _ => rfl
    rw [e, e, h.c₁ h0, h'.c₁ h0, zwPull_add]
  c₂ h0 := by
    have e : ∀ v, p1byCmp v (Ω + Ω') = p1byCmp v Ω + p1byCmp v Ω' := fun _ => rfl
    rw [e, e, h.c₂ h0, h'.c₂ h0, p1ky_rot_add, zwPull_add]

/-! ### The product with a function -/

open Classical in
/-- **The product of `Ω` with `(c, χ, c')`**, as a form on the glued surface. -/
def p1kyCut (a : ℂ × ℂ) (c : ℝ) (χ : S2 → ℝ) (c' : ℝ) (Ω : Form E2 chain3.X) : Form E2 chain3.X :=
  p1byMk (if a.1 = 0 then zwM (fun _ => c) (p1byCmp 0 Ω) else zwPull (t4kI a.1) (zwM χ (p1byCmp 1 Ω)))
    (zwM χ (p1byCmp 1 Ω))
    (if a.2 = 0 then zwM (fun _ => c') (p1byCmp 2 Ω) else
      zwPull (t4kI a.2) (p1byRot (zwM χ (p1byCmp 1 Ω))))

variable {c c' : ℝ} {χ : S2 → ℝ}

lemma p1ky_cut_cpt (L : P1kyLg a) : P1kyCpt a (p1kyCut a c χ c' Ω) where
  c₁ h := by
    change zwM χ (p1byCmp 1 Ω) = zwPull (t4kI a.1) (if a.1 = 0 then _ else _)
    rw [if_neg h, zwPull_I_I ⟨h, L.half₁⟩]
  c₂ h := by
    change (if a.2 = 0 then _ else _) = _
    rw [if_neg h]; rfl

variable (H : P1kyChi c χ c')

include H in
/-- The product on the first sphere. -/
lemma p1ky_cut_A (L : P1kyLg a) (h : P1kyCpt a Ω) {z : S2} (hz : z ∈ p1bxWp a.1) :
    p1byCmp 0 (p1kyCut a c χ c' Ω) z = c • p1byCmp 0 Ω z := by
  change (if a.1 = 0 then _ else _ : Form E2 sphere3) z = _
  by_cases h0 : a.1 = 0
  · rw [if_pos h0]; rfl
  · have ha : a.1 ∈ t4kΛ := ⟨h0, L.half₁⟩
    rw [if_neg h0, h.c₁ h0]
    have e : zwPull (t4kI a.1) (zwM χ (zwPull (t4kI a.1) (p1byCmp 0 Ω))) z =
        χ (t4kI a.1 z) • zwPull (t4kI a.1) (zwPull (t4kI a.1) (p1byCmp 0 Ω)) z := by
      rw [zwPull_zwMul]; rfl
    rw [e, zwPull_I_I ha, H.fst _ (p1ky_high' ha (L.len₁ h0) (hz.resolve_left h0)).le]

include H in
/-- The product on the last sphere. -/
lemma p1ky_cut_C (L : P1kyLg a) (h : P1kyCpt a Ω) {w : S2} (hw : w ∈ p1bxWm a.2) :
    p1byCmp 2 (p1kyCut a c χ c' Ω) w = c' • p1byCmp 2 Ω w := by
  change (if a.2 = 0 then _ else _ : Form E2 sphere3) w = _
  by_cases h0 : a.2 = 0
  · rw [if_pos h0]; rfl
  · have ha : a.2 ∈ t4kΛ := ⟨h0, L.half₂⟩
    rw [if_neg h0, h.c₂ h0, p1bv_rot_mul]
    have e : zwPull (t4kI a.2) (zwM (χ ∘ gwIso_R) (p1byRot (p1byCmp 1 Ω))) w =
        χ (gwIso_R (t4kI a.2 w)) • zwPull (t4kI a.2) (p1byRot (p1byCmp 1 Ω)) w := by
      rw [zwPull_zwMul]; rfl
    rw [e, H.snd _ (p1ky_high (L.len₂ h0) (hw.resolve_left h0)).le]

lemma p1ky_cut_B (z : S2) : p1byCmp 1 (p1kyCut a c χ c' Ω) z = χ z • p1byCmp 1 Ω z := rfl

lemma p1ky_cut_rB (z : S2) : p1byRot (p1byCmp 1 (p1kyCut a c χ c' Ω)) z =
    χ (gwIso_R z) • p1byRot (p1byCmp 1 Ω) z :=
  congrFun (p1bv_rot_mul χ (p1byCmp 1 Ω)) z

include H in
/-- **The gluing of a product.** -/
theorem P1kyGl.mul (L : P1kyLg a) (hB : ∀ w, p1cgCmp U 1 w ∈ (φp).source)
    (hC : ∀ w, p1cgCmp U 2 w ∈ (φp).source) (hΩ : P1kyCpt a Ω) (h : P1kyGl a U Φ Ω) :
    P1kyGl a U (p1kyMul c χ c' Φ) (p1kyCut a c χ c' Ω) where
  A z hz := by
    rw [p1ky_cut_A H L hΩ hz, ← h.A z hz]
    exact p1ky_Pf_mul (χ₁ := fun _ => c) (χ₂ := χ) L.half₁ L.len₁ (fun _ _ => rfl) H.fst
      (fun _ => rfl) (fun _ => rfl) hz
  B₁ w hw hh := by
    rw [p1ky_cut_B, ← h.B₁ w hw hh]
    exact p1ky_Mf_mul (χ₁ := fun _ => c) (χ₂ := χ) L.half₁ L.len₁ (fun _ _ => rfl) H.fst
      (fun _ => rfl) (fun _ => rfl) hB hw
  B₂ z hz hh := by
    rw [p1ky_cut_rB, ← h.B₂ z hz hh]
    exact p1ky_Pf_mul (χ₁ := χ ∘ gwIso_R) (χ₂ := fun _ => c') L.half₂ L.len₂ H.snd
      (fun _ _ => rfl) (fun z => congrFun (p1bv_rot_mul χ (p1byCmp 1 Φ)) z) (fun _ => rfl) hz
  C w hw := by
    rw [p1ky_cut_C H L hΩ hw, ← h.C w hw]
    exact p1ky_Mf_mul (χ₁ := χ ∘ gwIso_R) (χ₂ := fun _ => c') L.half₂ L.len₂ H.snd
      (fun _ _ => rfl) (fun z => congrFun (p1bv_rot_mul χ (p1byCmp 1 Φ)) z) (fun _ => rfl) hC hw

/-- **The three products add up to `Ω`.** -/
theorem p1ky_cut_sum (L : P1kyLg a) (hΩ : P1kyCpt a Ω) :
    P1kyEq a (p1kyCut a 1 p1kyX1 0 Ω + p1kyCut a 0 p1kyX2 1 Ω + p1kyCut a 0 p1kyX3 0 Ω) Ω := by
  have key : ∀ (y : S2) (T : E2 →L[ℝ] E2), p1kyX1 y • T + p1kyX2 y • T + p1kyX3 y • T = T :=
    fun y T => by rw [← add_smul, ← add_smul, p1kyX_sum, one_smul]
  have e : ∀ (Ω Ω' : Form E2 chain3.X) (v) (z : S2),
      p1byCmp v (Ω + Ω') z = p1byCmp v Ω z + p1byCmp v Ω' z := fun _ _ _ _ => rfl
  have er : ∀ (Ω Ω' : Form E2 chain3.X) (z : S2), p1byRot (p1byCmp 1 (Ω + Ω')) z =
      p1byRot (p1byCmp 1 Ω) z + p1byRot (p1byCmp 1 Ω') z := fun Ω Ω' z =>
    congrFun (p1ky_rot_add (p1byCmp 1 Ω) (p1byCmp 1 Ω')) z
  refine ⟨fun z hz => ?_, fun w hw _ => ?_, fun z hz _ => ?_, fun w hw => ?_⟩
  · rw [e, e, p1ky_cut_A p1kyChi1 L hΩ hz, p1ky_cut_A p1kyChi2 L hΩ hz, p1ky_cut_A p1kyChi3 L hΩ hz,
      one_smul, zero_smul, add_zero, add_zero]
  · rw [e, e]; exact key w _
  · rw [er, er, p1ky_cut_rB, p1ky_cut_rB, p1ky_cut_rB]; exact key _ _
  · rw [e, e, p1ky_cut_C p1kyChi1 L hΩ hw, p1ky_cut_C p1kyChi2 L hΩ hw, p1ky_cut_C p1kyChi3 L hΩ hw,
      one_smul, zero_smul, add_zero, zero_add]

end Chain

end GWMemoir
