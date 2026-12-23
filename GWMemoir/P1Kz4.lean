import GWMemoir.P1Kz3

/-!
# The memoir's bundle charts for a compatible `J` at every stable map which is smooth on the spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.6 and 3.9 and
formula (3.9), for the target `(S², J)`, with `ψ : (S², jStd) → (S², J)` biholomorphic.

* **`p1kzS_J`**, **`p1kzN_J`**, **`p1kzT_J`**, **`p1kzC_J`**: for all data in terms of `J` at the
  centres `ψ ∘ u`, `u` normalized, the family `GWMemoir.p1kzFam` contains charts whose images are
  the memoir's bundle charts for these data;
* `P1kzIdx.IsJ`: the image of the chart of an index is a memoir's bundle chart for `J`;
* **`p1kz_exists_J`**: at every stable map `β` of `Z` which is `C^∞` on the spheres, for every
  trivialisation `Γ` for `J` and every bound of the radii, the family has a chart whose image is a
  memoir's bundle chart for `J` with a centre isomorphic to `β`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)

variable {B : P1hiBase} {Q : P1hiExt B} {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J)
  (hJ : P1jcTame J)

/-! ## 1. The charts for all data in terms of `J` -/

/-- The charts of the types `S`, `N` of `GWMemoir.p1kwFam` belong to the family. -/
lemma p1kz_of_kw : ∀ j : P1kwIdx B Q, ∃ i : P1kzIdx B Q, p1kzFam i = p1kwFam j
  | .S L T u r hr hle => ⟨.S L T u r hr hle, rfl⟩
  | .N j r s hr hs hr' hs' => ⟨.N j r s hr hs hr' hs', rfl⟩

/-- **Data in terms of `J`, type `S`.** -/
theorem p1kzS_J {L : LocalAddition E2 S2} (T : P1kwTrJ J L) (u : P1hsSm) :
    ∃ ε > 0, ∀ r, 0 < r → r ≤ ε → ∃ i : P1kzIdx B Q, P1kzRepS Q U hJ T u r (p1kzFam i) := by
  obtain ⟨ε, hε, H⟩ := p1kwS_J (B := B) (Q := Q) U T u
  refine ⟨ε, hε, fun r hr hle => ?_⟩
  obtain ⟨j, k⟩ := H r hr hle
  obtain ⟨i, e⟩ := p1kz_of_kw j
  exact ⟨i, e ▸ P1kwChartS.toJ U hJ T u k⟩

/-- **Data in terms of `J`, type `N`**: the local addition `L`, the frame `dψ ∘ Θ`, the chart `χ` at
the nodal value, the trivialisation `X`, and the centre `ψ ∘ u`, where `u` is normalized. -/
theorem p1kzN_J (hQ : P1kdEx Q) (X : P1kwGJ J) {L : LocalAddition E2 S2} {u : twoSpheres.S → S2}
    {Θ : twoSpheres.S → E2 →L[ℝ] E2} {χ : OpenPartialHomeomorph S2 E2}
    (hC : P1kjCen L (U.pu u) (U.pf u Θ) χ) (hcu : Continuous u) (lab : Fin 3) {w : S2}
    (hu : (⟨u, hcu⟩ : C(twoSpheres.S, S2)) ∈ p1hiGoodN (B.CN.δ 0) w) :
    ∃ (D : P1hfDat) (h : P1hiNok B D) (hc : P1hiNc B D.r)
      (y₀ : (p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)) 0)
      (S : ℝ), D.lab = lab ∧ ∃ ε > 0, ∀ r s, 0 < r → 0 < s → r ≤ ε → s ≤ ε →
        ∃ i : P1kzIdx B Q, P1kzRepN Q U hJ h hc X L u Θ χ y₀ S r s (p1kzFam i) := by
  obtain ⟨D, h, hc, y₀, S, hl, ε, hε, H⟩ := p1kwN_J (B := B) (Q := Q) U hQ X hC hcu lab hu
  refine ⟨D, h, hc, y₀, S, hl, ε, hε, fun r s hr hs hr' hs' => ?_⟩
  obtain ⟨h2, j, k⟩ := H r s hr hs hr' hs'
  obtain ⟨i, e⟩ := p1kz_of_kw j
  exact ⟨i, e ▸ k.toJ U hJ h2⟩

/-- **Data in terms of `J`, type `T`**: as for the type `N`, with the modulus `κ₀`. -/
theorem p1kzT_J (hQ : P1kdEx Q) (X : P1kwGJ J) {L : LocalAddition E2 S2} {u : twoSpheres.S → S2}
    {Θ : twoSpheres.S → E2 →L[ℝ] E2} {χ : OpenPartialHomeomorph S2 E2}
    (hC : P1kjCen L (U.pu u) (U.pf u Θ) χ) (hcu : Continuous u) {l κ₀ : ℂ} (hl : P1TripLam l κ₀)
    {w₀ w₁ : S2} (hu : (⟨u, hcu⟩ : C(twoSpheres.S, S2)) ∈ p1hiGoodT (B.CT.δ 0) w₀ w₁) :
    ∃ (D : P1hgDat) (h : P1hiTok B D) (hc : P1hiTc B D.r D.t) (y₀ : (ntEuSc B.CT) 0) (S : ℝ),
      D.l = l ∧ D.κ₀ = κ₀ ∧ ∃ ε > 0, ∀ t r s, 0 < t → 0 < r → 0 < s → t ≤ ε → r ≤ ε → s ≤ ε →
        ∃ i : P1kzIdx B Q, P1kzRepT Q U hJ h hc X L u Θ χ y₀ S t r s (p1kzFam i) := by
  obtain ⟨D, h, hc, y₀, S, e1, e2, ε, hε, H⟩ := p1kxT_J (B := B) (Q := Q) U hQ X hC hcu hl hu
  refine ⟨D, h, hc, y₀, S, e1, e2, ε, hε, fun t r s ht hr hs ht' hr' hs' => ?_⟩
  obtain ⟨j, hρ, k⟩ := H t r s ht hr hs ht' hr' hs'
  exact ⟨.T j t r s hρ, P1kxChartT.toJ U hJ k⟩

/-- **Data in terms of `J`, type `C`**: the charts `χ₁`, `χ₂` at the two nodal values. -/
theorem p1kzC_J (X : P1kwGJ J) {L : LocalAddition E2 S2} {u : chain3.X.S → S2}
    {Θ : chain3.X.S → E2 →L[ℝ] E2} {χ₁ χ₂ : OpenPartialHomeomorph S2 E2}
    (hC : P1kjCenC L (U.pu u) (U.pf u Θ) χ₁ χ₂) (hcu : Continuous u) (m : Fin 3) {w₀ w₁ : S2}
    (hu : (⟨u, hcu⟩ : C(chain3.X.S, S2)) ∈ p1hiGoodC (B.CC.δ 0) w₀ w₁) :
    ∃ (D : P1hhDat) (h : P1hhOK B.CC D) (hc : P1hiCc B D.r) (y₀ : (ntEuSc B.CC) 0) (S₁ S₂ : ℝ),
      D.lab = p1cdTau m ∧ ∃ ε > 0, ∀ r s, 0 < r → 0 < s → r ≤ ε → s ≤ ε →
        ∃ i : P1kzIdx B Q, P1kzRepC Q U hJ h hc X L u Θ χ₁ χ₂ y₀ S₁ S₂ r s (p1kzFam i) := by
  obtain ⟨D, h, hc, y₀, S₁, S₂, e1, ε, hε, H⟩ := p1kyC_J (B := B) (Q := Q) U X hC hcu m hu
  refine ⟨D, h, hc, y₀, S₁, S₂, e1, ε, hε, fun r s hr hs hr' hs' => ?_⟩
  obtain ⟨j, hρ, k⟩ := H r s hr hs hr' hs'
  exact ⟨.C j r s hρ, P1kyChartC.toJ U hJ k⟩

/-! ## 2. Every smooth stable map -/

/-- **The image of the chart of the index `j` is a memoir's bundle chart for `J`** with the
trivialisation `X` and the centre `ψ ∘ u`, where `u` is the centre of `j`: for some local addition
`L` and charts at the nodal values, in which `L` is affine and which are compatible with the frame
(`P1kjCen`, `P1kjCenC`). -/
def P1kzIdx.IsJ (X : P1kwGJ J) : P1kzIdx B Q → Prop
  | .S L Γ u r hr hle => ∃ L' : LocalAddition E2 S2,
      P1kzRepS Q U hJ (X.tr L') u r (p1kzFam (.S L Γ u r hr hle))
  | .N j r s hr hs hr' hs' => ∃ (L : LocalAddition E2 S2) (χ : OpenPartialHomeomorph S2 E2),
      P1kjCen L (U.pu j.u) (U.pf j.u j.Θ) χ ∧
      P1kzRepN Q U hJ j.h j.hc X L j.u j.Θ χ j.y₀ j.S r s (p1kzFam (.N j r s hr hs hr' hs'))
  | .T j t r s hρ => ∃ (L : LocalAddition E2 S2) (χ : OpenPartialHomeomorph S2 E2),
      P1kjCen L (U.pu j.u) (U.pf j.u j.Θ) χ ∧
      P1kzRepT Q U hJ j.h j.hc X L j.u j.Θ χ j.y₀ j.S t r s (p1kzFam (.T j t r s hρ))
  | .C j r s hρ => ∃ (L : LocalAddition E2 S2) (χ₁ χ₂ : OpenPartialHomeomorph S2 E2),
      P1kjCenC L (U.pu j.u) (U.pf j.u j.Θ) χ₁ χ₂ ∧
      P1kzRepC Q U hJ j.h j.hc X L j.u j.Θ χ₁ χ₂ j.y₀ j.S₁ j.S₂ r s (p1kzFam (.C j r s hρ))

lemma p1kz_lin_pc (χ : OpenPartialHomeomorph S2 E2) (R : E2 ≃L[ℝ] E2) :
    p1kjLin (U.pc χ) R = U.pc (p1kjLin χ R) := OpenPartialHomeomorph.trans_assoc _ _ _

lemma p1kz_pc_zero {χ : OpenPartialHomeomorph S2 E2} {q : S2}
    (h : U.ψ q ∈ χ.source ∧ χ (U.ψ q) = 0) : q ∈ (U.pc χ).source ∧ U.pc χ q = 0 :=
  ⟨(U.pc_source χ q).2 h.1, h.2⟩

/-- **The memoir's bundle charts for `J` exist at every stable map of `Z` which is `C^∞` on the
spheres.**  For every such `β`, every trivialisation `Γ = X` which is complex linear for `J`, and
every `e > 0` the family has an index `j` with radii at most `e` such that the image of its chart is
a memoir's bundle chart for `J` with the trivialisation `X`, and the image `ψ ∘ u` of its centre
`u`, an object of the image chart, is isomorphic to `β`. -/
theorem p1kz_exists_J (hQ : P1kdEx Q) (X : P1kwGJ J) (β : p1hmZCat.Obj)
    (hs : ContMDiff 𝐈 𝐈 ∞ β.1.u) {e : ℝ} (he : 0 < e) :
    ∃ j : P1kzIdx B Q, j.IsJ U hJ X ∧ j.Le e ∧
      ∃ q : (p1kzFam j).1.O, j.Cen ((p1kzFam j).1.obj q).1 ∧
        Nonempty (β.1.Iso (p1hqPush U hJ ((p1kzFam j).1.obj q).1)) := by
  obtain ⟨α, ⟨F⟩, -⟩ := p1ks_exists_push U hJ β
  have hα : ContMDiff 𝐈 𝐈 ∞ α.1.u :=
    (U.smooth_symm.comp (p1kz_smooth_of_iso F hs)).congr fun z =>
      (U.ψ.symm_apply_apply (α.1.u z)).symm
  suffices h : ∃ j : P1kzIdx B Q, j.IsJ U hJ X ∧ j.Le e ∧
      ∀ γ : StableMap omS2 3 3 p1zfd, j.Cen γ → Nonempty (α.1.Iso γ) by
    obtain ⟨j, h1, h2, h3⟩ := h
    obtain ⟨q, hq⟩ := p1kz_cen_mem j
    obtain ⟨G⟩ := h3 _ hq
    exact ⟨j, h1, h2, q, hq, ⟨F.trans (p1ksIso U hJ G)⟩⟩
  obtain ⟨t, ht⟩ := p1kz_form α
  cases t with
  | sm =>
    obtain ⟨u, H⟩ := p1kzS_norm ht hα
    set T := (X.tr ncM_localAddition).pull U with hT
    have h0 := p1kwεS_pos (B := B) (Q := Q) T u
    refine ⟨.S _ T u (min e (p1kwεS B Q T u)) (lt_min he h0) (min_le_right _ _),
      ⟨ncM_localAddition, ?_⟩, min_le_left _ _, fun γ h => H γ h.1 h.2⟩
    exact P1kwChartS.toJ U hJ _ u (p1kwFam_S T u (lt_min he h0) (min_le_right _ _))
  | nod s =>
    obtain ⟨u', H, K⟩ := p1kzN_all (B := B) hQ ht hα
    obtain ⟨L, χ, h1, h2, h3⟩ := p1kj_exists_aff (U.ψ (u' (Sum.inl (pt 2))))
    obtain ⟨Θ, R, hC, j, e1, e2, e3, e4, e5, e6⟩ := K (X.pull U) (U.pullL L) (U.pc χ)
      (U.pc_atlas h1) (p1kz_pc_zero U h2) (p1kyJ_aff U h3)
    rw [p1kz_lin_pc] at hC e6
    have h0 := lt_min he (p1kwεN_pos j)
    have hle : min e (p1kwεN j) ≤ p1kwεN j := min_le_right _ _
    refine ⟨.N j _ _ h0 h0 hle hle, ⟨L, p1kjLin χ R, ?_, ?_⟩,
      ⟨min_le_left _ _, min_le_left _ _⟩, fun γ h => H γ (h.1.trans (by rw [e1])) ?_⟩
    · rw [e4, e5]
      exact U.cen_push hC (p1kjLin_atlas R h1) (p1kjLin_aff R h1 h3)
    · have k := p1kwFam_N j h0 h0 hle hle
      rw [e2, e3, e6] at k
      exact k.toJ U hJ (hle.trans (min_le_right _ _))
    · exact h.2.trans (heq_of_eq e4)
  | trip =>
    obtain ⟨l, κ, hl, u', H, K⟩ := p1kzT_all (B := B) hQ ht hα
    obtain ⟨L, χ, h1, h2, h3⟩ := p1kj_exists_aff (U.ψ (u' (Sum.inl (pt 2))))
    obtain ⟨Θ, R, hC, j, e0, e1, e2, e3, e4, e5, e6⟩ := K (X.pull U) (U.pullL L) (U.pc χ)
      (U.pc_atlas h1) (p1kz_pc_zero U h2) (p1kyJ_aff U h3)
    rw [p1kz_lin_pc] at hC e6
    have h0 := lt_min he (p1kxεT_pos j)
    have hle : min e (p1kxεT j) ≤ p1kxεT j := min_le_right _ _
    refine ⟨.T j _ _ _ ⟨h0, h0, h0, hle, hle, hle⟩, ⟨L, p1kjLin χ R, ?_, ?_⟩,
      ⟨min_le_left _ _, min_le_left _ _, min_le_left _ _⟩, fun γ h => ?_⟩
    · rw [e4, e5]
      exact U.cen_push hC (p1kjLin_atlas R h1) (p1kjLin_aff R h1 h3)
    · have k := p1kxFamT_spec j ⟨h0, h0, h0, hle, hle, hle⟩
      rw [e2, e3, e6] at k
      exact P1kxChartT.toJ U hJ k
    · obtain ⟨h', g1, g2⟩ := h
      subst e0 e1
      exact H γ g1 (g2.trans (heq_of_eq e4))
  | chain m =>
    obtain ⟨u', H, K⟩ := p1kzC_all (B := B) (Q := Q) ht hα
    obtain ⟨L, χ₁, χ₂, a1, a2, b1, b2, c1, c2⟩ :=
      p1kv_exists_affAny (U.ψ (p1cgCmp u' 0 (pt 2))) (U.ψ (p1cgCmp u' 2 (pt 2)))
    obtain ⟨Θ, R₁, R₂, hC, j, e1, e2, e3, e4, e5, e6, e7⟩ := K (X.pull U) (U.pullL L) (U.pc χ₁)
      (U.pc χ₂) (U.pc_atlas a1) (U.pc_atlas a2) (p1kz_pc_zero U b1) (p1kz_pc_zero U b2)
      (p1kyJ_aff U c1) (p1kyJ_aff U c2)
    rw [p1kz_lin_pc, p1kz_lin_pc] at hC
    rw [p1kz_lin_pc] at e6 e7
    have h0 := lt_min he (p1kyεC_pos j)
    have hle : min e (p1kyεC j) ≤ p1kyεC j := min_le_right _ _
    refine ⟨.C j _ _ ⟨h0, h0, hle, hle⟩, ⟨L, p1kjLin χ₁ R₁, p1kjLin χ₂ R₂, ?_, ?_⟩,
      ⟨min_le_left _ _, min_le_left _ _⟩, fun γ h => H γ (h.1.trans (by rw [e1])) ?_⟩
    · rw [e4, e5]
      exact U.cenC_push hC (p1kjLin_atlas R₁ a1) (p1kjLin_atlas R₂ a2) (p1kjLin_aff R₁ a1 c1)
        (p1kjLin_aff R₂ a2 c2)
    · have k := p1kyFamC_spec j ⟨h0, h0, hle, hle⟩
      rw [e2, e3, e6, e7] at k
      exact P1kyChartC.toJ U hJ k
    · exact h.2.trans (heq_of_eq e4)

end GWMemoir
