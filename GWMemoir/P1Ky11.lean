import GWMemoir.P1Ky10

/-!
# The memoir's bundle at a chain of three spheres: the vectors of the fibre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, formula (3.9)
and §4.4, for two nodes.

* `p1ky_reset`, `p1ky_exists_full`: the values of the representatives at the nodal points;
* `P1kyNa.glue`: the form `F ↦ h_a(Γ F)` on the glued surface determines `F - τ_a F`, which is
  represented by `ρ_a w`;
* `p1ky_exists_proj`: `w` and `ρ_a w` have the same glued form;
* `P1kyNa.cov`: the parts of the three spheres which are used cover the glued surface;
* `P1kyHy.dom`, `P1kyHy.left`: the domain of `Γ`, and `Ω` determines `Q`;
* **`p1ky_rp_exists`**, **`P1kyRp.inj`**: every vector represents a form, and the form determines the
  vector in the fibre over `a`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The values at the nodal points -/

section Reset

variable (C : NTChart chain3 ntCentre3)

local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- `F₂` is `F₀` away from the nodal points and `F` at the nodal points. -/
structure P1kyRs (F₀ F F₂ : Form E2 chain3.X) : Prop where
  A : ∀ z : S2, z ≠ pt 2 → p1byCmp 0 F₂ z = p1byCmp 0 F₀ z
  B : ∀ w : S2, w ≠ pt 2 → w ≠ -pt 2 → p1byCmp 1 F₂ w = p1byCmp 1 F₀ w
  C : ∀ w : S2, w ≠ pt 2 → p1byCmp 2 F₂ w = p1byCmp 2 F₀ w
  nA : p1byCmp 0 F₂ (pt 2) = p1byCmp 0 F (pt 2)
  nB : p1byCmp 1 F₂ (pt 2) = p1byCmp 1 F (pt 2)
  nB' : p1byCmp 1 F₂ (-pt 2) = p1byCmp 1 F (-pt 2)
  nC : p1byCmp 2 F₂ (pt 2) = p1byCmp 2 F (pt 2)

open Classical in
/-- **The values at the nodal points** may be changed. -/
theorem p1ky_reset {F₀ F : Form E2 chain3.X} (h : IsAntiOff jStd chain3.X ntCentre3.fold F₀)
    (hF : P1kyFull F) {v : (fibreBlocks C.ntAtlas C.δ C.h0 C.hmono) 0} (hr : repC F₀ v) :
    ∃ F₂, P1kyFull F₂ ∧ repC F₂ v ∧ P1kyRs F₀ F F₂ := by
  obtain ⟨F₂, hF₂⟩ : ∃ F₂ : Form E2 chain3.X, ∀ x, F₂ x =
      if ∃ q ∈ chain3.X.nodes, x ∈ q then F x else F₀ x := ⟨_, fun _ => rfl⟩
  have key : ∀ (v : Fin (chain3.k + 1)) (x : S2), (v = 1 → x ≠ -pt 2) → x ≠ pt 2 →
      ¬∃ q ∈ chain3.X.nodes, NTSph.comp chain3.k v x ∈ q := fun v x hv hx ⟨q, hq, hm⟩ => by
    have h := p1cs_comp_nodal ⟨q, hq, hm⟩
    rcases h.2 with h2 | h2
    · exact hx h2
    · by_cases h1 : v = 1
      · exact hv h1 h2
      · exact hx (h.1 h1)
  have hR : P1kyRs F₀ F F₂ :=
    ⟨fun z hz => (hF₂ _).trans (if_neg (key 0 z (fun h => absurd h (by decide)) hz)),
      fun w hw hw' => (hF₂ _).trans (if_neg (key 1 w (fun _ => hw') hw)),
      fun w hw => (hF₂ _).trans (if_neg (key 2 w (fun h => absurd h (by decide)) hw)),
      (hF₂ _).trans (if_pos ⟨_, p1cs_mem_nodes₁, Sym2.mem_mk_left _ _⟩),
      (hF₂ _).trans (if_pos ⟨_, p1cs_mem_nodes₁, Sym2.mem_mk_right _ _⟩),
      (hF₂ _).trans (if_pos ⟨_, p1cs_mem_nodes₂, Sym2.mem_mk_left _ _⟩),
      (hF₂ _).trans (if_pos ⟨_, p1cs_mem_nodes₂, Sym2.mem_mk_right _ _⟩)⟩
  obtain ⟨a0, a1, a2⟩ := p1bvc_anti3.1 h
  refine ⟨F₂, ⟨fun z => ?_, fun w => ?_, fun w => ?_⟩, ?_, hR⟩
  · by_cases hz : z = pt 2
    · rw [hz, hR.nA]; exact hF.A _
    · rw [hR.A z hz]; exact a0 z hz
  · by_cases hw : w = pt 2
    · rw [hw, hR.nB]; exact hF.B _
    · by_cases hw' : w = -pt 2
      · rw [hw', hR.nB']; exact hF.B _
      · rw [hR.B w hw hw']; exact p1bvc_anti_pt.2 (a1 w hw hw')
  · by_cases hw : w = pt 2
    · rw [hw, hR.nC]; exact hF.C _
    · rw [hR.C w hw]; exact p1bvc_anti_pt.2 (a2 w hw)
  · exact p1kw_formRep_off (X := chain3.X) (A := C.ntAtlas)
      (SphTree.ntPolar_offNode chain3 C.hA C.hG)
      (fun x hx => (hF₂ x).trans (if_neg fun ⟨q, hq, hm⟩ => hx q hq hm)) hr

lemma p1ky_full_zero : P1kyFull 0 :=
  ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩

/-- **Every vector of the fibre is represented by a form which is anti-linear at every point.** -/
theorem p1ky_exists_full (w : (ntFib C) 0) : ∃ F, P1kyFull F ∧ repC F w.1 := by
  obtain ⟨F, h1, h2⟩ := (ntFib_mem_iff C 0 w.1).1 w.2
  rw [(fibreBlocks C.ntAtlas C.δ C.h0 C.hmono).toBase_zero] at h2
  obtain ⟨F', h3, h4, -⟩ := p1ky_reset C h1 p1ky_full_zero h2
  exact ⟨F', h3, h4⟩

end Reset

/-! ## 2. The glued form and the vector -/

section Glue

/-- `J F = -F j` at every point. -/
lemma P1kyFull.J {F : Form E2 chain3.X} (h : P1kyFull F) :
    p1byJv ntCentre3.fold F = -(p1byDj F) := by
  funext x
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp x
  rcases p1cec_fin3 v with rfl | rfl | rfl
  · change (jStd.J (ntCentre3.fold (NTSph.comp chain3.k 0 z))).comp _ = _
    rw [p1ci_fold_main]
    exact h.A z
  · change (jStd.J (ntCentre3.fold (NTSph.comp chain3.k 1 z))).comp _ = _
    rw [p1ci_fold_ghost (by decide)]
    exact h.B z
  · change (jStd.J (ntCentre3.fold (NTSph.comp chain3.k 2 z))).comp _ = _
    rw [p1ci_fold_ghost (by decide)]
    exact h.C z

/-- A complex linear and additive gluing preserves anti-linear forms. -/
lemma p1ky_H_anti {m : ℕ} {X : NodalSurface m} {G : X.S → S2}
    {H : Form E2 chain3.X → Form E2 X}
    (HJ : ∀ F, H (p1byJv ntCentre3.fold F) = p1byJv G (H F)) (Hj : ∀ F, H (p1byDj F) = p1byDj (H F))
    (Hn : ∀ F, H (-F) = -H F) {F : Form E2 chain3.X} (h : P1kyFull F) (y : X.S) :
    H F y ∈ X.antiLinearForms jStd (G y) y := by
  have k : p1byJv G (H F) = -p1byDj (H F) := by rw [← HJ, h.J, Hn, Hj]
  exact congrFun k y

variable {T : P1hdTw chain3.X} {τ : Equiv.Perm (Fin 3)} {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2}
  {a : ℂ × ℂ} {N : P1kyNf}

/-- **The glued form determines `F - τ_a F`**, which has the same glued form. -/
theorem P1kyNa.glue (h : P1kyNa T τ ψ₁ ψ₂ a N) (hh₁ : ‖a.1‖ < 1 / 2) (hh₂ : ‖a.2‖ < 1 / 2)
    (η : Section E2 chain3.X) {a' : Fin chain3.k → ℂ} (e₁ : a' p1ccrMG = a.1)
    (e₂ : a' p1ccrGG = a.2) : ∃ B : Form E2 N.Y → Form E2 chain3.X,
      (∀ F, B (N.own (p1byU η) (p1bucL η F)) = F - p1byTau a' F) ∧
      (∀ F, N.own (p1byU η) (p1bucL η (F - p1byTau a' F)) = N.own (p1byU η) (p1bucL η F)) ∧
      ∀ F, P1kyFull F → IsAntiOff jStd chain3.X ntCentre3.fold (F - p1byTau a' F) := by
  have hu := p1bvC_isUnit η
  cases h with
  | n00 h₁ h₂ =>
    have t : ∀ F, F - p1byTau a' F = F := fun F => by
      rw [p1byTau, if_pos (e₁.trans h₁), if_pos (e₂.trans h₂), add_zero, sub_zero]
    refine ⟨fun h y => (p1byLi η y).comp (h y), fun F => ?_, fun F => by rw [t], fun F hF => by
      rw [t]; exact hF.off⟩
    rw [t]
    funext y
    change (p1byLi η y).comp ((p1byLg η y).comp (F y)) = F y
    rw [← ContinuousLinearMap.comp_assoc, p1byLi_Lg hu, ContinuousLinearMap.id_comp]
  | n01 h₁ h₂ hm =>
    have ha : a.2 ∈ t4kΛ := ⟨h₂, hh₂⟩
    have t : ∀ F, p1byB01 hu ha (p1byH01 hu ha F) = F - p1byTau a' F := fun F =>
      (p1by_BH01 _ _ F).trans (by
        rw [p1byTau, if_pos (e₁.trans h₁), if_neg (by rw [e₂]; exact h₂), zero_add, e₂])
    have hH : ∀ F, (p1kyNf01 T τ ψ₂ a hm).own (p1byU η) (p1bucL η F) = p1byH01 hu ha F :=
      fun F => (p1buc8_H01 hu ha F).symm
    refine ⟨p1byB01 hu ha, fun F => ?_, fun F => ?_, fun F hF => ?_⟩
    · exact (congrArg _ (hH F)).trans (t F)
    · refine (hH _).trans (Eq.trans ?_ (hH F).symm)
      rw [← t, p1by_HB01]
    · rw [← t]
      exact p1buc14_antiB01 hu ha (p1ky_H_anti (X := twoSpheres) (p1by_H01_J hu ha)
        (p1by_H01_j hu ha) (p1by_H01_neg hu ha) hF)
  | n10 h₁ h₂ hm =>
    have ha : a.1 ∈ t4kΛ := ⟨h₁, hh₁⟩
    have t : ∀ F, p1byB10 hu ha (p1byH10 hu ha F) = F - p1byTau a' F := fun F =>
      (p1by_BH10 _ _ F).trans (by
        rw [p1byTau, if_neg (by rw [e₁]; exact h₁), if_pos (e₂.trans h₂), add_zero, e₁])
    have hH : ∀ F, (p1kyNf10 T τ ψ₁ a hm).own (p1byU η) (p1bucL η F) = p1byH10 hu ha F :=
      fun F => (p1buc8_H10 hu ha F).symm
    refine ⟨p1byB10 hu ha, fun F => ?_, fun F => ?_, fun F hF => ?_⟩
    · exact (congrArg _ (hH F)).trans (t F)
    · refine (hH _).trans (Eq.trans ?_ (hH F).symm)
      rw [← t, p1by_HB10]
    · rw [← t]
      exact p1buc14_antiB10 hu ha (p1ky_H_anti (X := twoSpheres) (p1by_H10_J hu ha)
        (p1by_H10_j hu ha) (p1by_H10_neg hu ha) hF)
  | n11 h₁ h₂ hm =>
    have ha : a.1 ∈ t4kΛ := ⟨h₁, hh₁⟩
    have hb : a.2 ∈ t4kΛ := ⟨h₂, hh₂⟩
    have t : ∀ F, p1byB11 hu ha hb (p1byH11 hu ha hb F) = F - p1byTau a' F := fun F =>
      (p1by_BH11 _ _ _ F).trans (by
        rw [p1byTau, if_neg (by rw [e₁]; exact h₁), if_neg (by rw [e₂]; exact h₂), e₁, e₂,
          sub_sub])
    have hH : ∀ F, (p1kyNf11 T τ ψ₁ ψ₂ a hm).own (p1byU η) (p1bucL η F) = p1byH11 hu ha hb F :=
      fun F => (p1buc8_H11 hu ha hb F).symm
    refine ⟨p1byB11 hu ha hb, fun F => ?_, fun F => ?_, fun F hF => ?_⟩
    · exact (congrArg _ (hH F)).trans (t F)
    · refine (hH _).trans (Eq.trans ?_ (hH F).symm)
      rw [← t, p1by_HB11]
    · rw [← t]
      exact p1buc14_antiB11 hu ha hb (p1ky_H_anti (X := sphere3) (p1by_H11_J hu ha hb)
        (p1by_H11_j hu ha hb) (p1by_H11_neg hu ha hb) hF)

/-- Two forms glued from the same form agree. -/
lemma P1kyGl.eq {U : chain3.X.S → S2} {Φ Ω Ω' : Form E2 chain3.X} (h : P1kyGl a U Φ Ω)
    (h' : P1kyGl a U Φ Ω') : P1kyEq a Ω Ω' :=
  ⟨fun z hz => (h.A z hz).symm.trans (h'.A z hz),
    fun w hw hh => (h.B₁ w hw hh).symm.trans (h'.B₁ w hw hh),
    fun z hz hh => (h.B₂ z hz hh).symm.trans (h'.B₂ z hz hh),
    fun w hw => (h.C w hw).symm.trans (h'.C w hw)⟩

/-- The glued form at a point depends on the values at the two points which are glued there. -/
lemma p1ky_Pf_pt {b : ℂ} {W : twoSpheres.S → S2} {Φ Φ' : Form E2 twoSpheres} {z : S2}
    (h : ¬(b = 0 ∨ zyB b z = 1)) (e1 : Φ (Sum.inl z) = Φ' (Sum.inl z))
    (e2 : Φ (Sum.inr (t4kI b z)) = Φ' (Sum.inr (t4kI b z))) :
    p1bucPf b W Φ z = p1bucPf b W Φ' z := by
  obtain ⟨h0, hz⟩ := not_or.1 h
  rw [p1buc6_ne h0 hz, p1buc6_ne h0 hz]
  have k1 : p1bucTp W Φ z = p1bucTp W Φ' z := by unfold p1bucTp; rw [e1]
  have k2 : zwPull (t4kI b) (p1bucTm W Φ) z = zwPull (t4kI b) (p1bucTm W Φ') z := by
    change (p1bucTm W Φ (t4kI b z)).comp _ = (p1bucTm W Φ' (t4kI b z)).comp _
    unfold p1bucTm; rw [e2]
  rw [k1, k2]

lemma p1ky_Mf_pt {b : ℂ} (hb : ‖b‖ < 1 / 2) {W : twoSpheres.S → S2} {Φ Φ' : Form E2 twoSpheres}
    {w : S2} (hw : w ∈ p1bxWm b) (h : b ≠ 0) (e1 : Φ (Sum.inl (t4kI b w)) = Φ' (Sum.inl (t4kI b w)))
    (e2 : Φ (Sum.inr w) = Φ' (Sum.inr w)) : p1bucMf b W Φ w = p1bucMf b W Φ' w := by
  rw [p1buc6_Mf1 h, p1buc6_Mf1 h]
  exact p1ky_pull_eq (p1ky_Pf_pt (not_or.2 ⟨h, hw.resolve_left h⟩) e1
    (by rw [t4kI_invol ⟨h, hb⟩]; exact e2))

/-- Points which are glued are not nodal. -/
lemma p1ky_off {b : ℂ} (hb : ‖b‖ < 1 / 2) (hR : b ≠ 0 → 10 ≤ glLength b) (h0 : b ≠ 0) {z : S2}
    (hz : zyB b z ≠ 0) (hz' : zyB b z ≠ 1) :
    (z ≠ pt 2 ∧ z ≠ -pt 2) ∧ t4kI b z ≠ pt 2 ∧ t4kI b z ≠ -pt 2 := by
  have ha : b ∈ t4kΛ := ⟨h0, hb⟩
  have h2 : zyB b (pt 2) = 0 := t4kG_pt2 _
  have h3 : zyB b (-pt 2) = 1 := t4kG_neg _
  refine ⟨⟨fun e => hz (by rw [e, h2]), fun e => hz' (by rw [e, h3])⟩, fun e => hz' ?_, fun e =>
    hz ?_⟩
  · have e2 : z = -pt 2 := by rw [← t4kI_invol ha z, e]; exact t4kI_pt2 ha
    rw [e2, h3]
  · have e2 : z = pt 2 := by rw [← t4kI_invol ha z, e, ← t4kI_pt2 ha]; exact t4kI_invol ha _
    rw [e2, h2]

/-- **The glued form does not see the change at the nodal points.** -/
theorem P1kyGl.reset (L : P1kyLg a) (η : Section E2 chain3.X) {F₀ F F₂ Q : Form E2 chain3.X}
    (g : P1kyGl a (p1byU η) (p1bucL η F) Q) (g₀ : P1kyGl a (p1byU η) (p1bucL η F₀) Q)
    (h : P1kyRs F₀ F F₂) : P1kyGl a (p1byU η) (p1bucL η F₂) Q := by
  have lg : ∀ (v : Fin (chain3.k + 1)) {F F' : Form E2 chain3.X} {z : S2},
      p1byCmp v F z = p1byCmp v F' z → p1byCmp v (p1bucL η F) z = p1byCmp v (p1bucL η F') z :=
    fun v {F F' z} e => congrArg (fun K : E2 →L[ℝ] E2 =>
      (p1byLg η (NTSph.comp chain3.k v z)).comp K) e
  have rt : ∀ {F F' : Form E2 chain3.X} {z : S2}, p1byCmp 1 F (gwIso_R z) = p1byCmp 1 F' (gwIso_R z) →
      p1byPull1 (p1bucL η F) (Sum.inl z) = p1byPull1 (p1bucL η F') (Sum.inl z) :=
    fun {F F' z} e => p1ky_rot_eq (lg 1 e)
  have hsB : ∀ w, p1cgCmp (p1byU η) 1 w ∈ (φp).source := fun w => p1by_src_ghost _ (by decide) w
  have hsC : ∀ w, p1cgCmp (p1byU η) 2 w ∈ (φp).source := fun w => p1by_src_ghost _ (by decide) w
  have n2 : p1nsHt (-pt 2 : S2) = -1 := p1nsHt_neg_two
  have r2 : gwIso_R (pt 2) = -pt 2 := gwIso_R_pt2
  have nR : ∀ z : S2, z ≠ pt 2 → gwIso_R z ≠ -pt 2 := fun z hz e => hz (by
    rw [← gwIso_R_R z, e, ← r2, gwIso_R_R])
  have nR' : ∀ z : S2, z ≠ -pt 2 → gwIso_R z ≠ pt 2 := fun z hz e => hz (by
    rw [← gwIso_R_R z, e, r2])
  refine ⟨fun z hz => ?_, fun w hw hh => ?_, fun z hz hh => ?_, fun w hw => ?_⟩
  · by_cases hf : a.1 = 0 ∨ zyB a.1 z = 1
    · by_cases hp : z = pt 2
      · rw [← g.A z hz, p1buc6_far hf, p1buc6_far hf, hp]
        exact lg 0 h.nA
      · rw [← g₀.A z hz, p1buc6_far hf, p1buc6_far hf]
        exact lg 0 (h.A z hp)
    · obtain ⟨h0, h1⟩ := not_or.1 hf
      obtain ⟨⟨m1, -⟩, m2, m3⟩ := p1ky_off L.half₁ L.len₁ h0 (hz.resolve_left h0) h1
      rw [← g₀.A z hz]
      exact p1ky_Pf_pt hf (lg 0 (h.A z m1)) (lg 1 (h.B _ m2 m3))
  · have hn : w ≠ -pt 2 := fun e => by rw [e, n2] at hh; norm_num at hh
    by_cases hf : a.1 = 0 ∨ zyB a.1 (t4kI a.1 w) = 0
    · by_cases hp : w = pt 2
      · rw [← g.B₁ w hw hh, p1buc6_far' L.half₁ (hsB w) hf, p1buc6_far' L.half₁ (hsB w) hf, hp]
        exact lg 1 h.nB
      · rw [← g₀.B₁ w hw hh, p1buc6_far' L.half₁ (hsB w) hf, p1buc6_far' L.half₁ (hsB w) hf]
        exact lg 1 (h.B w hp hn)
    · obtain ⟨h0, h1⟩ := not_or.1 hf
      obtain ⟨⟨m1, -⟩, m2, m3⟩ := p1ky_off L.half₁ L.len₁ h0 h1 (hw.resolve_left h0)
      rw [t4kI_invol ⟨h0, L.half₁⟩] at m2 m3
      rw [← g₀.B₁ w hw hh]
      exact p1ky_Mf_pt L.half₁ hw h0 (lg 0 (h.A _ m1)) (lg 1 (h.B _ m2 m3))
  · have hn : z ≠ -pt 2 := fun e => by rw [e, n2] at hh; norm_num at hh
    by_cases hf : a.2 = 0 ∨ zyB a.2 z = 1
    · by_cases hp : z = pt 2
      · rw [← g.B₂ z hz hh, p1buc6_far hf, p1buc6_far hf, hp]
        exact rt (by rw [r2]; exact h.nB')
      · rw [← g₀.B₂ z hz hh, p1buc6_far hf, p1buc6_far hf]
        exact rt (h.B _ (nR' z hn) (nR z hp))
    · obtain ⟨h0, h1⟩ := not_or.1 hf
      obtain ⟨⟨m1, m4⟩, m2, m3⟩ := p1ky_off L.half₂ L.len₂ h0 (hz.resolve_left h0) h1
      rw [← g₀.B₂ z hz hh]
      exact p1ky_Pf_pt hf (rt (h.B _ (nR' z m4) (nR z m1))) (lg 2 (h.C _ m2))
  · by_cases hf : a.2 = 0 ∨ zyB a.2 (t4kI a.2 w) = 0
    · by_cases hp : w = pt 2
      · rw [← g.C w hw, p1buc6_far' L.half₂ (hsC w) hf, p1buc6_far' L.half₂ (hsC w) hf, hp]
        exact lg 2 h.nC
      · rw [← g₀.C w hw, p1buc6_far' L.half₂ (hsC w) hf, p1buc6_far' L.half₂ (hsC w) hf]
        exact lg 2 (h.C w hp)
    · obtain ⟨h0, h1⟩ := not_or.1 hf
      obtain ⟨⟨m1, m4⟩, m2, -⟩ := p1ky_off L.half₂ L.len₂ h0 h1 (hw.resolve_left h0)
      rw [t4kI_invol ⟨h0, L.half₂⟩] at m2
      rw [← g₀.C w hw]
      exact p1ky_Mf_pt L.half₂ hw h0 (rt (h.B _ (nR' _ m4) (nR _ m1))) (lg 2 (h.C _ m2))

end Glue

/-! ## 3. The parts which are used cover the glued surface -/

section Cov

variable {T : P1hdTw chain3.X} {τ : Equiv.Perm (Fin 3)} {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2}
  {a : ℂ × ℂ} {N : P1kyNf}

/-- **The parts of the three spheres which are used cover the glued surface.** -/
theorem P1kyNa.cov (h : P1kyNa T τ ψ₁ ψ₂ a N) (L : P1kyLg a) {P : N.Y.S → Prop}
    (hA : ∀ z ∈ p1bxWp a.1, P (N.pA z)) (hB : ∀ w ∈ p1bxWm a.1, -1 / 2 ≤ p1nsHt w → P (N.pB w))
    (hR : ∀ z ∈ p1bxWp a.2, -1 / 2 ≤ p1nsHt z → P (N.pB (gwIso_R z)))
    (hC : ∀ w ∈ p1bxWm a.2, P (N.pC w)) (y : N.Y.S) : P y := by
  have flip : ∀ {w : S2}, ¬(-1 / 2 ≤ p1nsHt w) → -1 / 2 ≤ p1nsHt (gwIso_R w) := fun {w} hw => by
    have := p1bv_ht_R w; linarith
  have w1 : ∀ {b : ℂ}, ‖b‖ < 1 / 2 → b ≠ 0 → ∀ {y : S2}, y ∉ p1bxWm b → t4kI b y ∈ p1bxWp b :=
    fun {b} _ _ {y} hy => Or.inr (by
      obtain ⟨-, k⟩ := not_or.1 hy
      rw [not_not.1 k]; exact one_ne_zero)
  have w2 : ∀ {b : ℂ}, ‖b‖ < 1 / 2 → b ≠ 0 → ∀ {y : S2}, y ∉ p1bxWp b → t4kI b y ∈ p1bxWm b :=
    fun {b} hb h0 {y} hy => Or.inr (by
      obtain ⟨-, k⟩ := not_or.1 hy
      rw [t4kI_invol ⟨h0, hb⟩, not_not.1 k]; exact zero_ne_one)
  cases h with
  | n00 h₁ h₂ =>
    obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · exact hA z (Or.inl h₁)
    · by_cases hw : -1 / 2 ≤ p1nsHt z
      · exact hB z (Or.inl h₁) hw
      · have k := hR (gwIso_R z) (Or.inl h₂) (flip hw)
        rw [gwIso_R_R] at k; exact k
    · exact hC z (Or.inl h₂)
  | n01 h₁ h₂ hm =>
    rcases y with y | w
    · exact hA y (Or.inl h₁)
    · by_cases hw : -1 / 2 ≤ p1nsHt w
      · exact hB w (Or.inl h₁) hw
      · by_cases hz : gwIso_R w ∈ p1bxWp a.2
        · have k := hR (gwIso_R w) hz (flip hw)
          rw [gwIso_R_R] at k; exact k
        · have k := hC _ (w2 L.half₂ h₂ hz)
          change P (Sum.inr (gwIso_R (t4kI a.2 (t4kI a.2 (gwIso_R w))))) at k
          rwa [t4kI_invol ⟨h₂, L.half₂⟩, gwIso_R_R] at k
  | n10 h₁ h₂ hm =>
    rcases y with y | w
    · by_cases hw : -1 / 2 ≤ p1nsHt (gwIso_R y)
      · by_cases hz : gwIso_R y ∈ p1bxWm a.1
        · have k := hB _ hz hw
          change P (Sum.inl (gwIso_R (gwIso_R y))) at k
          rwa [gwIso_R_R] at k
        · have k := hA _ (w1 L.half₁ h₁ hz)
          change P (Sum.inl (gwIso_R (t4kI a.1 (t4kI a.1 (gwIso_R y))))) at k
          rwa [t4kI_invol ⟨h₁, L.half₁⟩, gwIso_R_R] at k
      · have k := hR _ (Or.inl h₂) (flip hw)
        change P (Sum.inl (gwIso_R (gwIso_R (gwIso_R (gwIso_R y))))) at k
        rwa [gwIso_R_R, gwIso_R_R] at k
    · exact hC w (Or.inl h₂)
  | n11 h₁ h₂ hm =>
    change S2 at y
    by_cases hw : -1 / 2 ≤ p1nsHt (gwIso_R y)
    · by_cases hz : gwIso_R y ∈ p1bxWm a.1
      · have k := hB _ hz hw
        change P (gwIso_R (gwIso_R y) : S2) at k
        rwa [gwIso_R_R] at k
      · have k := hA _ (w1 L.half₁ h₁ hz)
        change P (gwIso_R (t4kI a.1 (t4kI a.1 (gwIso_R y))) : S2) at k
        rwa [t4kI_invol ⟨h₁, L.half₁⟩, gwIso_R_R] at k
    · have hf := flip hw
      rw [gwIso_R_R] at hf
      by_cases hz : y ∈ p1bxWp a.2
      · have k := hR _ hz hf
        change P (gwIso_R (gwIso_R y) : S2) at k
        rwa [gwIso_R_R] at k
      · have k := hC _ (w2 L.half₂ h₂ hz)
        change P (t4kI a.2 (t4kI a.2 y) : S2) at k
        rwa [t4kI_invol ⟨h₂, L.half₂⟩] at k

/-- **The hat gluing is anti-linear** along the glued centre. -/
theorem P1kyNa.hat_anti (h : P1kyNa T τ ψ₁ ψ₂ a N) {u : chain3.X.S → S2} {ξ : Form E2 chain3.X}
    {Ξ : Form E2 N.Y} (hh : N.hat u ξ Ξ)
    (hξ : ∀ v (z : S2), p1byCmp v ξ z ∈ sphere3.antiLinearForms jStd (p1cgCmp u v z) z)
    (y : N.Y.S) : Ξ y ∈ N.Y.antiLinearForms jStd (N.gl u y) y := by
  cases h with
  | n00 h₁ h₂ =>
    obtain rfl : Ξ = ξ := hh
    obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · exact hξ 0 z
    · exact hξ 1 z
    · exact hξ 2 z
  | n01 h₁ h₂ hm =>
    obtain ⟨Ξ₂, k, rfl⟩ := hh
    rcases y with y | w
    · exact hξ 0 y
    · exact p1ky_rot_anti (k.anti (gwIso_R w))
  | n10 h₁ h₂ hm =>
    obtain ⟨Ξ₁, k, rfl⟩ := hh
    rcases y with y | w
    · exact zy_anti_pull jStd _ (p1byS2 a.1) (sdlJ_scale_holo _) (k.anti (p1byS2 a.1 y))
    · exact hξ 2 w
  | n11 h₁ h₂ hm =>
    obtain ⟨Ξ₁, -, k⟩ := hh
    exact k.anti y

end Cov

/-! ## 4. The domain of `Γ`, and the vectors of the fibre -/

section Vec

variable {C : NTChart chain3 ntCentre3} {hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e}
  {h1 : ∀ j, C.A.s0 j = 1} {X : P1kwG} {T : P1hdTw chain3.X} {τ : Equiv.Perm (Fin 3)}
  {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2} {y₀ : (ntEuSc C) 0} {S₁ S₂ ε₁ ε₂ : ℝ}
  {f₁ f₁' f₂ f₂' : E2 × E2 × ℝ → E2 →L[ℝ] E2}
  (D₁ : P1kwSt (p1bucC1 C h1) (p1csA1_isStdNeck C) (p1ccD1 C) X (p1hhT1 T) ψ₁ (p1ccOA hσ 0 y₀) S₁
    ε₁ f₁ f₁')
  (D₂ : P1kwSt (p1bucC2 C h1) (p1csA2_isStdNeck C) (p1ccD2 C) X (p1hhT2 T) ψ₂ (p1ccPB h1 y₀) S₂
    ε₂ f₂ f₂')
  {a : ℂ × ℂ} {x₁ x₂ : (ntEuSc C) 0} {V : chain3.X.S → S2}
  (Y : P1kyHy C hσ h1 X T τ ψ₁ ψ₂ y₀ S₁ S₂ ε₁ ε₂ a x₁ x₂ V) {d : ℝ} {α : StableMap omS2 3 3 d}

local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- **The domain of `Γ` and the invertible coefficients** on the parts which are used. -/
structure P1kyDm (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
    (h1 : ∀ j, C.A.s0 j = 1) (X : P1kwG) (T : P1hdTw chain3.X) (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2)
    (y₀ : (ntEuSc C) 0) (S₁ S₂ : ℝ) (a : ℂ × ℂ) (U₁ U₂ : chain3.X.S → S2) : Prop where
  A : ∀ z ∈ p1bxWp a.1, (p1Mob ((p1hhT1 T).c (Sum.inl z)) (p1bucPm a.1 (p1cgW1 U₁) z),
      p1Mob ((p1hhT1 T).c (Sum.inl z)) (p1bucPm a.1 (p1cgW1 U₂) z)) ∈ X.D ∧
    (p1nnHs S₁ < p1nsHt z → p1bucPm a.1 (p1cgW1 U₁) z ∈ (φp).source ∧
      IsUnit (p1kwAr (p1kyN1 C hσ h1 T ψ₁ y₀) (p1bxTh (S₁ + 1) z) (φp (p1bucPm a.1 (p1cgW1 U₁) z))))
  B₁ : ∀ w ∈ p1bxWm a.1, -1 / 2 ≤ p1nsHt w →
    (p1Mob ((p1hhT1 T).c (Sum.inr w)) (p1bucMm a.1 (p1cgW1 U₁) w),
      p1Mob ((p1hhT1 T).c (Sum.inr w)) (p1bucMm a.1 (p1cgW1 U₂) w)) ∈ X.D ∧
    (p1nnHs S₁ < p1nsHt w → p1bucMm a.1 (p1cgW1 U₁) w ∈ (φp).source ∧
      IsUnit (p1kwAr (p1kyN1 C hσ h1 T ψ₁ y₀) (p1bxTh (S₁ + 1) w) (φp (p1bucMm a.1 (p1cgW1 U₁) w))))
  B₂ : ∀ z ∈ p1bxWp a.2, -1 / 2 ≤ p1nsHt z →
    (p1Mob ((p1hhT2 T).c (Sum.inl z)) (p1bucPm a.2 (p1cgW2 U₁) z),
      p1Mob ((p1hhT2 T).c (Sum.inl z)) (p1bucPm a.2 (p1cgW2 U₂) z)) ∈ X.D ∧
    (p1nnHs S₂ < p1nsHt z → p1bucPm a.2 (p1cgW2 U₁) z ∈ (φp).source ∧
      IsUnit (p1kwAr (p1kyN2 C h1 T ψ₂ y₀) (p1bxTh (S₂ + 1) z) (φp (p1bucPm a.2 (p1cgW2 U₁) z))))
  C : ∀ w ∈ p1bxWm a.2, (p1Mob ((p1hhT2 T).c (Sum.inr w)) (p1bucMm a.2 (p1cgW2 U₁) w),
      p1Mob ((p1hhT2 T).c (Sum.inr w)) (p1bucMm a.2 (p1cgW2 U₂) w)) ∈ X.D ∧
    (p1nnHs S₂ < p1nsHt w → p1bucMm a.2 (p1cgW2 U₁) w ∈ (φp).source ∧
      IsUnit (p1kwAr (p1kyN2 C h1 T ψ₂ y₀) (p1bxTh (S₂ + 1) w) (φp (p1bucMm a.2 (p1cgW2 U₁) w))))

include D₁ D₂ Y in
theorem P1kyHy.dom : P1kyDm C hσ h1 X T ψ₁ ψ₂ y₀ S₁ S₂ a (p1kyU C x₁) (p1kyU C x₂) := by
  have L := Y.lg
  have G₁ := Y.g₁
  have G₂ := Y.g₂
  have hS₂ : 1 ≤ S₂ := by linarith [D₂.two]
  refine ⟨fun z hz => ?_, fun w hw hh => ?_, fun z hz hh => ?_, fun w hw => ?_⟩
  · have k1 : (p1Mob ((p1hhT1 T).c (Sum.inl z)) (p1bucPm a.1 (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x₁))) z),
      p1Mob ((p1hhT1 T).c (Sum.inl z)) (p1bucPm a.1 (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x₂))) z)) ∈
        X.D := G₁.dP z hz
    have k2 : p1nnHs S₁ < p1nsHt z →
      p1bucPm a.1 (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x₁))) z ∈ (φp).source ∧
      IsUnit (p1kwAr (p1kyN1 C hσ h1 T ψ₁ y₀) (p1bxTh (S₁ + 1) z)
        (φp (p1bucPm a.1 (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x₁))) z))) := fun hh =>
      D₁.invP G₁ hz hh
    rw [p1ky_m1P hσ x₁ L hz] at k1 k2
    rw [p1ky_m1P hσ x₂ L hz] at k1
    exact ⟨k1, k2⟩
  · have k1 : (p1Mob ((p1hhT1 T).c (Sum.inr w)) (p1bucMm a.1 (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x₁))) w),
      p1Mob ((p1hhT1 T).c (Sum.inr w)) (p1bucMm a.1 (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x₂))) w)) ∈
        X.D := G₁.dM w hw
    have k2 : p1nnHs S₁ < p1nsHt w →
      p1bucMm a.1 (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x₁))) w ∈ (φp).source ∧
      IsUnit (p1kwAr (p1kyN1 C hσ h1 T ψ₁ y₀) (p1bxTh (S₁ + 1) w)
        (φp (p1bucMm a.1 (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x₁))) w))) := fun hh =>
      D₁.invM G₁ hw hh
    rw [p1ky_m1M hσ x₁ L hw hh] at k1 k2
    rw [p1ky_m1M hσ x₂ L hw hh] at k1
    exact ⟨k1, k2⟩
  · by_cases hz4 : 399 / 400 ≤ p1nsHt z
    · have k1 : (p1Mob ((p1hhT2 T).c (Sum.inl z))
          (p1bucPm a.2 (p1bxPre (p1ccEt2 C (p1ccPB h1 x₁))) z),
        p1Mob ((p1hhT2 T).c (Sum.inl z)) (p1bucPm a.2 (p1bxPre (p1ccEt2 C (p1ccPB h1 x₂))) z)) ∈
          X.D := G₂.dP z hz
      have k2 : p1nnHs S₂ < p1nsHt z →
        p1bucPm a.2 (p1bxPre (p1ccEt2 C (p1ccPB h1 x₁))) z ∈ (φp).source ∧
        IsUnit (p1kwAr (p1kyN2 C h1 T ψ₂ y₀) (p1bxTh (S₂ + 1) z)
          (φp (p1bucPm a.2 (p1bxPre (p1ccEt2 C (p1ccPB h1 x₁))) z))) := fun hh =>
        D₂.invP G₂ hz hh
      rw [p1ky_m2P h1 x₁ L hz hz4] at k1 k2
      rw [p1ky_m2P h1 x₂ L hz hz4] at k1
      exact ⟨k1, k2⟩
    · have k5 : p1nsHt z ≤ 999 / 1000 := by linarith
      have k3 := p1bv_ht_R z
      have k := Y.g₃ z hh
      rw [p1ky_m3' x₁ L.len₂ k5, p1ky_m3' x₂ L.len₂ k5,
        Y.cx.mid (gwIso_R z) (abs_le.2 ⟨by linarith, by linarith⟩)]
      exact ⟨k, fun hS => absurd hS (not_lt.2 (k5.trans (p1ky_Hs hS₂).le))⟩
  · have k1 : (p1Mob ((p1hhT2 T).c (Sum.inr w)) (p1bucMm a.2 (p1bxPre (p1ccEt2 C (p1ccPB h1 x₁))) w),
      p1Mob ((p1hhT2 T).c (Sum.inr w)) (p1bucMm a.2 (p1bxPre (p1ccEt2 C (p1ccPB h1 x₂))) w)) ∈
        X.D := G₂.dM w hw
    have k2 : p1nnHs S₂ < p1nsHt w →
      p1bucMm a.2 (p1bxPre (p1ccEt2 C (p1ccPB h1 x₁))) w ∈ (φp).source ∧
      IsUnit (p1kwAr (p1kyN2 C h1 T ψ₂ y₀) (p1bxTh (S₂ + 1) w)
        (φp (p1bucMm a.2 (p1bxPre (p1ccEt2 C (p1ccPB h1 x₁))) w))) := fun hh =>
      D₂.invM G₂ hw hh
    rw [p1ky_m2M h1 x₁ L hw] at k1 k2
    rw [p1ky_m2M h1 x₂ L hw] at k1
    exact ⟨k1, k2⟩

/-- `Ω` determines `Q` at one point. -/
lemma P1kyPt.left_uniq {S : ℝ} {M : E2 → E2 →L[ℝ] E2} {c : p1Conf3} {z p₁ p₂ : S2}
    {Q Q' Ω : E2 →L[ℝ] E2} (hS : 1 ≤ S)
    (hD : (p1Mob c p₁, p1Mob c p₂) ∈ X.D ∧
      (p1nnHs S < p1nsHt z → p₁ ∈ (φp).source ∧ IsUnit (p1kwAr M (p1bxTh (S + 1) z) (φp p₁))))
    (h : P1kyPt X S M c z p₁ p₂ Q Ω) (h' : P1kyPt X S M c z p₁ p₂ Q' Ω) : Q = Q' := by
  have k := h.add (h'.smul (-1))
  rw [neg_one_smul, neg_one_smul, add_neg_cancel] at k
  exact add_neg_eq_zero.1 (k.left_zero hS hD.1 hD.2)

include D₁ D₂ Y in
/-- **`Ω` determines `Q`.** -/
theorem P1kyHy.left {Q Q' Ω : Form E2 chain3.X} (cQ : P1kyCpt a Q) (cQ' : P1kyCpt a Q')
    (h : P1kyRl C hσ h1 X T ψ₁ ψ₂ y₀ S₁ S₂ a (p1kyU C x₁) (p1kyU C x₂) Q Ω)
    (h' : P1kyRl C hσ h1 X T ψ₁ ψ₂ y₀ S₁ S₂ a (p1kyU C x₁) (p1kyU C x₂) Q' Ω) : Q = Q' := by
  have hS₁ : 1 ≤ S₁ := by linarith [D₁.two]
  have hS₂ : 1 ≤ S₂ := by linarith [D₂.two]
  have k := Y.dom D₁ D₂
  exact p1ky_eq_of Y.lg cQ cQ' ⟨fun z hz => (h.A z hz).left_uniq hS₁ (k.A z hz) (h'.A z hz),
    fun w hw hh => (h.B₁ w hw hh).left_uniq hS₁ (k.B₁ w hw hh) (h'.B₁ w hw hh),
    fun z hz hh => (h.B₂ z hz hh).left_uniq hS₂ (k.B₂ z hz hh) (h'.B₂ z hz hh),
    fun w hw => (h.C w hw).left_uniq hS₂ (k.C w hw) (h'.C w hw)⟩

include D₁ D₂ Y in
/-- **The pairs `(⊕_a u, ⊕_a V)` lie in the domain of `Γ`.** -/
theorem P1kyHy.domY {N : P1kyNf} (hN : P1kyNa T τ ψ₁ ψ₂ a N) (y : N.Y.S) :
    (N.gl (p1kyCen C T y₀) y, N.gl V y) ∈ X.D := by
  have L := Y.lg
  have k := Y.dom D₁ D₂
  have mc := hN.mp_c L Y.tg
  have m1 := hN.mp_G L (p1kyU_srcB x₁) (p1kyU_srcC x₁)
  have m2 := hN.mp_G L (p1kyU_srcB x₂) (p1kyU_srcC x₂)
  have e : ∀ {c c' : p1Conf3} {p p' q q' : S2}, c = c' → p = p' → q = q' →
      (p1Mob c' p', p1Mob c' q') ∈ X.D → (p1Mob c p, p1Mob c q) ∈ X.D := by
    rintro c _ p _ q _ rfl rfl rfl h; exact h
  rw [← Y.cen N hN, ← Y.map N hN]
  exact hN.cov L (P := fun y => (p1Mob (N.c y) (N.G (p1kyU C x₁) y),
      p1Mob (N.c y) (N.G (p1kyU C x₂) y)) ∈ X.D)
    (fun z hz => e (mc.A z hz) (m1.A z hz) (m2.A z hz) (k.A z hz).1)
    (fun w hw hh => e (mc.B₁ w hw hh) (m1.B₁ w hw hh) (m2.B₁ w hw hh) (k.B₁ w hw hh).1)
    (fun z hz hh => e (mc.B₂ z hz hh) (m1.B₂ z hz hh) (m2.B₂ z hz hh) (k.B₂ z hz hh).1)
    (fun w hw => e (mc.C w hw) (m1.C w hw) (m2.C w hw) (k.C w hw).1) y

/-- A complex linear map carries anti-linear maps to anti-linear maps. -/
lemma p1ky_G_anti {n : ℕ} {Z : NodalSurface n} {y : Z.S} {p q : S2} {G K : E2 →L[ℝ] E2}
    (hG : G.comp (jStdMap p) = (jStdMap q).comp G) (h : K ∈ Z.antiLinearForms jStd p y) :
    G.comp K ∈ Z.antiLinearForms jStd q y := by
  rw [NodalSurface.mem_antiLinearForms] at h ⊢
  intro v
  have h2 : jStdMap p (K v) = -(K (Z.j.J y v)) := h v
  have h3 : G (jStdMap p (K v)) = jStdMap q (G (K v)) :=
    congrArg (fun T : E2 →L[ℝ] E2 => T (K v)) hG
  change jStdMap q (G (K v)) = -(G (K _))
  rw [← h3, h2, map_neg]

include D₁ D₂ Y in
/-- **Every vector represents a form**, if the object is `⊕_a V`. -/
theorem p1ky_rp_exists (w : (ntFib C) 0) {N : P1kyNf} (hN : P1kyNa T τ ψ₁ ψ₂ a N)
    (φ : N.Y.Iso α.dom) (hφ : ∀ y, α.u (φ.φ y) = N.gl V y) :
    ∃ ζ, P1kyRp C hσ h1 X T τ ψ₁ ψ₂ y₀ S₁ S₂ a V w α ζ := by
  obtain ⟨F, k1, k2⟩ := p1ky_exists_full C w
  obtain ⟨ξ, hξ⟩ := p1ky_exists_xi (C := C) (hσ := hσ) (h1 := h1) (T := T) (ψ₁ := ψ₁) (ψ₂ := ψ₂)
    (y₀ := y₀) D₁.two D₂.two k1
  obtain ⟨Ξ, hh⟩ := p1ky_exists_hat' D₁ D₂ Y hN hξ
  obtain ⟨ζ, k3, k4⟩ := p1kw_push φ hφ
    (fun y => (X.G (N.gl (p1kyCen C T y₀) y) (N.gl V y)).comp (Ξ y)) fun y =>
      p1ky_G_anti (X.comp_J _ _ (Y.domY D₁ D₂ hN y).1) (hN.hat_anti hh (p1ky_xi_anti hξ) y)
  exact ⟨ζ, k3, N, hN, F, ξ, Ξ, k1, k2, hξ, hh, φ, hφ, k4⟩

/-- The gluing parameters as a function on the two nodes. -/
structure P1kyPa (C : NTChart chain3 ntCentre3) (a : ℂ × ℂ) (a' : Fin chain3.k → ℂ) : Prop where
  e₁ : a' p1ccrMG = a.1
  e₂ : a' p1ccrGG = a.2
  lt : ‖a'‖ < ntSpA1 C
  half : ∀ j, ‖a' j‖ < 1 / 2

variable {a' : Fin chain3.k → ℂ} (hp : P1kyPa C a a')

include h1 hp in
/-- **The projection to the fibre over `a`** does not change the glued form. -/
theorem p1ky_exists_proj (L : P1kyLg a) {N : P1kyNf} (hN : P1kyNa T τ ψ₁ ψ₂ a N) (x : (ntEuSc C) 0)
    {F Q : Form E2 chain3.X} {w : (ntFib C) 0} (hF : P1kyFull F) (hr : repC F w.1)
    (g : P1kyGl a (p1kyU C x) (p1kyL C x F) Q) : ∃ F₂, P1kyFull F₂ ∧
      repC F₂ (p1b3Rho C a' 0 w).1 ∧ P1kyGl a (p1kyU C x) (p1kyL C x F₂) Q := by
  obtain ⟨B, -, b2, b3⟩ := hN.glue L.half₁ L.half₂ (ntKEta C x) hp.e₁ hp.e₂
  obtain ⟨F₂, k1, k2, k3⟩ := p1ky_reset C (b3 F hF) hF (p1by_rho_rep C h1 hp.lt hp.half hr)
  refine ⟨F₂, k1, k2, P1kyGl.reset L (ntKEta C x) g ?_ k3⟩
  have g1 := hN.gl_own L (p1kyU_srcB x) (p1kyU_srcC x) (p1kyL C x F)
  have g2 := hN.gl_own L (p1kyU_srcB x) (p1kyU_srcC x) (p1kyL C x (F - p1byTau a' F))
  have e : N.own (p1kyU C x) (p1kyL C x (F - p1byTau a' F)) = N.own (p1kyU C x) (p1kyL C x F) :=
    b2 F
  rw [e] at g2
  exact g2.congr (g1.eq g)

include h1 hp in
/-- **The glued form determines the vector** in the fibre over `a`. -/
theorem p1ky_vec_uniq (L : P1kyLg a) {N : P1kyNf} (hN : P1kyNa T τ ψ₁ ψ₂ a N) (x : (ntEuSc C) 0)
    {F F' Q : Form E2 chain3.X} {w w' : (ntFib C) 0} (hr : repC F w.1) (hr' : repC F' w'.1)
    (cQ : P1kyCpt a Q) (g : P1kyGl a (p1kyU C x) (p1kyL C x F) Q)
    (g' : P1kyGl a (p1kyU C x) (p1kyL C x F') Q) : p1b3Rho C a' 0 w = p1b3Rho C a' 0 w' := by
  obtain ⟨B, b1, -, -⟩ := hN.glue L.half₁ L.half₂ (ntKEta C x) hp.e₁ hp.e₂
  have k : ∀ {F}, P1kyGl a (p1kyU C x) (p1kyL C x F) Q → F - p1byTau a' F = B (N.tf Q) :=
    fun {F} g => by
      have e := p1ky_eq_of L (hN.cpt L _) cQ
        ((hN.gl_own L (p1kyU_srcB x) (p1kyU_srcC x) (p1kyL C x F)).eq g)
      have e2 := hN.tc (N.own (p1kyU C x) (p1kyL C x F))
      rw [e] at e2
      rw [e2]; exact (b1 F).symm
  have m := p1by_rho_rep C h1 hp.lt hp.half hr
  have m' := p1by_rho_rep C h1 hp.lt hp.half hr'
  rw [k g] at m
  rw [k g'] at m'
  exact Subtype.ext (m.unique m')

/-! ## 5. The reading of a form -/

lemma p1ky_inj_d {c : p1Conf3} {q : S2} {K K' : E2 →L[ℝ] E2}
    (e : ((p1MobAut c).d q).comp K = ((p1MobAut c).d q).comp K') : K = K' :=
  ContinuousLinearMap.ext fun v => p1kw_d_inj c q (congrArg (fun T : E2 →L[ℝ] E2 => T v) e)

/-- **The reading of a form is unique.** -/
lemma P1kyRd.uniq (haut : ∀ g g' : α.Iso α, g = g') (L : P1kyLg a) {U : chain3.X.S → S2}
    {ζ : Form E2 α.dom} {Ω Ω' : Form E2 chain3.X} (h : P1kyRd T τ ψ₁ ψ₂ a U α ζ Ω)
    (h' : P1kyRd T τ ψ₁ ψ₂ a U α ζ Ω') : Ω = Ω' := by
  obtain ⟨c, N, hN, φ, k1, k2⟩ := h
  obtain ⟨c', N', hN', φ', k1', k2'⟩ := h'
  obtain rfl := hN.uniq hN'
  obtain rfl := p1kw_iso_uniq haut φ φ' fun y => (k1 y).trans (k1' y).symm
  have e : N.tf Ω = N.tf Ω' := funext fun y => p1ky_inj_d ((k2 y).symm.trans (k2' y))
  rw [← hN.ct L c, e, hN.ct L c']

/-- **The reading of an anti-linear form is anti-linear.** -/
lemma P1kyRd.anti (L : P1kyLg a) (x : (ntEuSc C) 0) {ζ : Form E2 α.dom} {Ω : Form E2 chain3.X}
    (h : P1kyRd T τ ψ₁ ψ₂ a (p1kyU C x) α ζ Ω)
    (hanti : ∀ y, ζ y ∈ α.dom.antiLinearForms jStd (α.u y) y) : P1kyAn a (p1kyU C x) Ω := by
  obtain ⟨c, N, hN, φ, k1, k2⟩ := h
  have m := hN.mp_G L (p1kyU_srcB x) (p1kyU_srcC x)
  have key : ∀ y, N.tf Ω y ∈ N.Y.antiLinearForms jStd (N.G (p1kyU C x) y) y := fun y => by
    have k := φ.pullbackForm_mem jStd (x := y) (hanti (φ.φ y))
    rw [k1 y] at k
    have k3 := p1htDi_anti (c := N.c) (u := N.G (p1kyU C x)) k
    rwa [k2 y, p1ka3_Di_d (c := N.c) (u := N.G (p1kyU C x)) (y := y)] at k3
  rw [← hN.ct L c]
  refine ⟨fun z hz => ?_, fun w hw hh => ?_, fun z hz hh => ?_, fun w hw => ?_⟩
  · rw [← m.A z hz]; exact (hN.anti z _).1 (key _)
  · rw [← m.B₁ w hw hh]; exact (hN.anti w _).2.1 (key _)
  · rw [← m.B₂ z hz hh]
    exact p1ky_rot_anti (ξ := p1byCmp 1 (N.cp (N.tf Ω))) ((hN.anti (gwIso_R z) _).2.1 (key _))
  · rw [← m.C w hw]; exact (hN.anti w _).2.2 (key _)

include D₁ D₂ Y h1 hp in
/-- **The form determines the vector in the fibre over `a`.** -/
theorem P1kyRp.inj (haut : ∀ g g' : α.Iso α, g = g') {w w' : (ntFib C) 0} {ζ : Form E2 α.dom}
    (e : p1b3Rho C a' 0 w = w) (e' : p1b3Rho C a' 0 w' = w')
    (h : P1kyRp C hσ h1 X T τ ψ₁ ψ₂ y₀ S₁ S₂ a V w α ζ)
    (h' : P1kyRp C hσ h1 X T τ ψ₁ ψ₂ y₀ S₁ S₂ a V w' α ζ) : w = w' := by
  obtain ⟨N, hN, -⟩ := h.ex
  obtain ⟨F, Q, Ω, -, k2, k3, k4, k5, k6⟩ := h.mem D₁ D₂ Y
  obtain ⟨F', Q', Ω', -, k2', k3', k4', k5', k6'⟩ := h'.mem D₁ D₂ Y
  obtain rfl := k5.uniq haut Y.lg k5'
  obtain rfl := Y.left D₁ D₂ k3 k3' k6 k6'
  rw [← e, ← e']
  exact p1ky_vec_uniq (h1 := h1) hp Y.lg hN x₁ k2 k2' k3 k4 k4'

end Vec

end GWMemoir
