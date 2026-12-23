import GWMemoir.P1Ky4

/-!
# The relation between forms along two maps of the chain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and §4.4, for
the domain which is a chain of three spheres `A ∼ B ∼ C` and the gluing parameters `a = (a₁, a₂)`.

* `P1kyRel`: a form `Q` along the glued map of `U₁` and a form `Ω` along the glued map of `U₂` are
  related if they are at every point, with the data of the first node on `A` and on `B` at height
  `≥ -1/2`, and with the data of the second node on `B` (turned by `r`) at height `≥ -1/2` and on
  `C`; `P1kyRel.add`, `P1kyRel.cut`: sums and products with functions;
* `P1kyRel.nd1`, `P1kyRel.nd2`, `P1kyRel.nd3` and `p1ky_rel1`, `p1ky_rel2`, `p1ky_rel3`: the relation
  on the chain and the relation at one node, for forms supported near this node;
* `P1kyFull`: forms on the chain which are anti-linear at every point.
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

/-- The twist of the second node with the two spheres exchanged. -/
def p1kyT3 (T : P1hdTw chain3.X) : P1hdTw twoSpheres :=
  p1hhTw2 (p1hhCmp T 2) (fun y => p1hhCmp T 1 (rotS ntFlip y)) (p1hhCmp_smooth T 2)
    (p1hhCmp_flip_smooth T) (by obtain ⟨c, a, b⟩ := p1hh_node1 T; exact ⟨c, b, a⟩)

/-! ## 1. The relation -/

section Rel

/-- **The relation between two forms on the glued surface**, the first along the glued map of `U₁`,
the second along the glued map of `U₂`. -/
structure P1kyRel (X : P1kwG) (T : P1hdTw chain3.X) (S₁ : ℝ) (N₁ : E2 → E2 →L[ℝ] E2) (S₂ : ℝ)
    (N₂ : E2 → E2 →L[ℝ] E2) (a : ℂ × ℂ) (U₁ U₂ : chain3.X.S → S2) (Q Ω : Form E2 chain3.X) :
    Prop where
  A : ∀ z ∈ p1bxWp a.1, P1kyPt X S₁ N₁ ((p1hhT1 T).c (Sum.inl z)) z (p1bucPm a.1 (p1cgW1 U₁) z)
    (p1bucPm a.1 (p1cgW1 U₂) z) (p1byCmp 0 Q z) (p1byCmp 0 Ω z)
  B₁ : ∀ w ∈ p1bxWm a.1, -1 / 2 ≤ p1nsHt w → P1kyPt X S₁ N₁ ((p1hhT1 T).c (Sum.inr w)) w
    (p1bucMm a.1 (p1cgW1 U₁) w) (p1bucMm a.1 (p1cgW1 U₂) w) (p1byCmp 1 Q w) (p1byCmp 1 Ω w)
  B₂ : ∀ z ∈ p1bxWp a.2, -1 / 2 ≤ p1nsHt z → P1kyPt X S₂ N₂ ((p1hhT2 T).c (Sum.inl z)) z
    (p1bucPm a.2 (p1cgW2 U₁) z) (p1bucPm a.2 (p1cgW2 U₂) z) (p1byRot (p1byCmp 1 Q) z)
    (p1byRot (p1byCmp 1 Ω) z)
  C : ∀ w ∈ p1bxWm a.2, P1kyPt X S₂ N₂ ((p1hhT2 T).c (Sum.inr w)) w (p1bucMm a.2 (p1cgW2 U₁) w)
    (p1bucMm a.2 (p1cgW2 U₂) w) (p1byCmp 2 Q w) (p1byCmp 2 Ω w)

variable {X : P1kwG} {T : P1hdTw chain3.X} {S₁ S₂ : ℝ} {N₁ N₂ : E2 → E2 →L[ℝ] E2} {a : ℂ × ℂ}
  {U₁ U₂ : chain3.X.S → S2} {Q Q' Ω Ω' : Form E2 chain3.X}

lemma P1kyRel.add (h : P1kyRel X T S₁ N₁ S₂ N₂ a U₁ U₂ Q Ω)
    (h' : P1kyRel X T S₁ N₁ S₂ N₂ a U₁ U₂ Q' Ω') :
    P1kyRel X T S₁ N₁ S₂ N₂ a U₁ U₂ (Q + Q') (Ω + Ω') where
  A z hz := (h.A z hz).add (h'.A z hz)
  B₁ w hw hh := (h.B₁ w hw hh).add (h'.B₁ w hw hh)
  B₂ z hz hh := by
    have e : ∀ Q Q' : Form E2 chain3.X, p1byRot (p1byCmp 1 (Q + Q')) z =
        p1byRot (p1byCmp 1 Q) z + p1byRot (p1byCmp 1 Q') z := fun Q Q' =>
      congrFun (p1ky_rot_add (p1byCmp 1 Q) (p1byCmp 1 Q')) z
    rw [e, e]; exact (h.B₂ z hz hh).add (h'.B₂ z hz hh)
  C w hw := (h.C w hw).add (h'.C w hw)

lemma P1kyRel.congr (h : P1kyRel X T S₁ N₁ S₂ N₂ a U₁ U₂ Q Ω) (e : P1kyEq a Ω Ω') :
    P1kyRel X T S₁ N₁ S₂ N₂ a U₁ U₂ Q Ω' where
  A z hz := by rw [← e.A z hz]; exact h.A z hz
  B₁ w hw hh := by rw [← e.B₁ w hw hh]; exact h.B₁ w hw hh
  B₂ z hz hh := by rw [← e.B₂ z hz hh]; exact h.B₂ z hz hh
  C w hw := by rw [← e.C w hw]; exact h.C w hw

lemma P1kyRel.cut {c c' : ℝ} {χ : S2 → ℝ} (H : P1kyChi c χ c') (L : P1kyLg a) (hQ : P1kyCpt a Q)
    (hΩ : P1kyCpt a Ω) (h : P1kyRel X T S₁ N₁ S₂ N₂ a U₁ U₂ Q Ω) :
    P1kyRel X T S₁ N₁ S₂ N₂ a U₁ U₂ (p1kyCut a c χ c' Q) (p1kyCut a c χ c' Ω) where
  A z hz := by rw [p1ky_cut_A H L hQ hz, p1ky_cut_A H L hΩ hz]; exact (h.A z hz).smul c
  B₁ w hw hh := by rw [p1ky_cut_B, p1ky_cut_B]; exact (h.B₁ w hw hh).smul _
  B₂ z hz hh := by rw [p1ky_cut_rB, p1ky_cut_rB]; exact (h.B₂ z hz hh).smul _
  C w hw := by rw [p1ky_cut_C H L hQ hw, p1ky_cut_C H L hΩ hw]; exact (h.C w hw).smul c'

/-- **A form along the glued map is anti-linear**, at the points which are used. -/
structure P1kyAn (a : ℂ × ℂ) (U : chain3.X.S → S2) (Ω : Form E2 chain3.X) : Prop where
  A : ∀ z ∈ p1bxWp a.1, p1byCmp 0 Ω z ∈ sphere3.antiLinearForms jStd (p1bucPm a.1 (p1cgW1 U) z) z
  B₁ : ∀ w ∈ p1bxWm a.1, -1 / 2 ≤ p1nsHt w →
    p1byCmp 1 Ω w ∈ sphere3.antiLinearForms jStd (p1bucMm a.1 (p1cgW1 U) w) w
  B₂ : ∀ z ∈ p1bxWp a.2, -1 / 2 ≤ p1nsHt z →
    p1byRot (p1byCmp 1 Ω) z ∈ sphere3.antiLinearForms jStd (p1bucPm a.2 (p1cgW2 U) z) z
  C : ∀ w ∈ p1bxWm a.2, p1byCmp 2 Ω w ∈
    sphere3.antiLinearForms jStd (p1bucMm a.2 (p1cgW2 U) w) w

end Rel

/-! ## 2. Forms which are anti-linear everywhere -/

/-- The form is anti-linear along the centre at every point, the nodal points included. -/
structure P1kyFull (F : Form E2 chain3.X) : Prop where
  A : ∀ z : S2, p1byCmp 0 F z ∈ sphere3.antiLinearForms jStd z z
  B : ∀ w : S2, p1byCmp 1 F w ∈ sphere3.antiLinearForms jStd (pt 2 : S2) w
  C : ∀ w : S2, p1byCmp 2 F w ∈ sphere3.antiLinearForms jStd (pt 2 : S2) w

section Full

variable {F F' : Form E2 chain3.X} {μ : Form E2 twoSpheres}

lemma P1kyFull.off (h : P1kyFull F) : IsAntiOff jStd chain3.X ntCentre3.fold F :=
  p1bvc_anti3.2 ⟨fun z _ => h.A z, fun w _ _ => p1bvc_anti_pt.1 (h.B w),
    fun w _ => p1bvc_anti_pt.1 (h.C w)⟩

lemma P1kyFull.add (h : P1kyFull F) (h' : P1kyFull F') : P1kyFull (F + F') :=
  ⟨fun z => Submodule.add_mem _ (h.A z) (h'.A z), fun z => Submodule.add_mem _ (h.B z) (h'.B z),
    fun z => Submodule.add_mem _ (h.C z) (h'.C z)⟩

lemma P1kyFull.mul (h : P1kyFull F) (c : ℝ) (χ : S2 → ℝ) (c' : ℝ) : P1kyFull (p1kyMul c χ c' F) :=
  ⟨fun z => Submodule.smul_mem _ _ (h.A z), fun z => Submodule.smul_mem _ _ (h.B z),
    fun z => Submodule.smul_mem _ _ (h.C z)⟩

lemma p1ky_Fr_anti {z : S2} (hz : 1 / 2 ≤ p1nsHt z) {L : E2 →L[ℝ] E2}
    (h : L ∈ sphere3.antiLinearForms jStd (pt 2 : S2) z) :
    (p1bxFr z).comp L ∈ sphere3.antiLinearForms jStd z z := by
  refine p1kw_anti_iff.2 fun v => (p1bx13_tcc_J (p1bu1_source hz) (L v)).trans ?_
  have k2 : p1ncJ0 (L v) = jStdMap (pt 2 : S2) (L v) := (p1ncg_j_pt _).symm
  rw [k2, p1kw_anti_iff.1 h v, map_neg]; rfl

lemma p1ky_To_anti {ζ : Form E2 sphere3} {z : S2} (hz : 1 / 2 ≤ p1nsHt z)
    (h : ζ z ∈ sphere3.antiLinearForms jStd z z) :
    (p1bxTo z).comp (ζ z) ∈ sphere3.antiLinearForms jStd (pt 2 : S2) z :=
  p1kw_anti_iff.2 fun v => (p1ncg_j_pt _).trans (p1kw_To_at (p1bu1_source hz) h v)

lemma P1kyFull.I1 (h : P1kyFull F) : P1kwFull (p1bucI1 F) :=
  ⟨h.A, fun w => Submodule.smul_mem _ _ (h.B w)⟩

/-- The first component of `U (α, β)`. -/
lemma p1ky_U_anti {α : Form E2 sphere3} (h : ∀ z, α z ∈ sphere3.antiLinearForms jStd (pt 2 : S2) z)
    (z : S2) : p1bu1Chi3 z • (p1bxFr z).comp (α z) ∈ sphere3.antiLinearForms jStd z z := by
  by_cases hz : 1 / 2 ≤ p1nsHt z
  · exact Submodule.smul_mem _ _ (p1ky_Fr_anti hz (h z))
  · have e : p1bu1Chi3 z = 0 := p1nsCut_eq_zero (by norm_num) (by linarith)
    rw [e, zero_smul]; exact Submodule.zero_mem _

lemma P1kyFull.I2 (h : P1kyFull F) : P1kwFull (p1bucI2 F) :=
  ⟨fun z => p1ky_U_anti (α := zwM p1csTh1 (p1byRot (p1byCmp 1 F)))
    (fun _ => Submodule.smul_mem _ _ (p1ky_rot_anti (h.B _))) z, h.C⟩

lemma P1kyFull.I3 (h : P1kyFull F) : P1kwFull (p1bucI3 F) :=
  ⟨p1ky_U_anti h.C, fun _ => Submodule.smul_mem _ _ (p1ky_rot_anti (h.B _))⟩

lemma p1ky_full_O1 (h : P1kwFull μ) : P1kyFull (p1bucO1 μ) :=
  ⟨h.inl, fun w => Submodule.smul_mem _ _ (h.inr w), fun _ => Submodule.zero_mem _⟩

lemma p1ky_Q_anti (h : P1kwFull μ) (z : S2) :
    p1byL (p1bvQf μ) z ∈ sphere3.antiLinearForms jStd (pt 2 : S2) z := by
  rw [p1ky_Q_inl]
  by_cases hz : 1 / 2 ≤ p1nsHt z
  · exact Submodule.smul_mem _ _ (p1ky_To_anti (ζ := fun z => μ (Sum.inl z)) hz (h.inl z))
  · have e : p1bu1Chi z = 0 := p1nsCut_eq_zero (by norm_num) (by linarith)
    rw [e]
    exact (zero_smul ℝ ((p1bxTo z).comp (μ (Sum.inl z)))).symm ▸ Submodule.zero_mem _

lemma p1ky_full_O2 (h : P1kwFull μ) : P1kyFull (p1bucO2 μ) :=
  ⟨fun _ => Submodule.zero_mem _, fun _ => p1ky_rot_anti (ξ := zwM p1csTh1 (p1byL (p1bvQf μ)))
    (Submodule.smul_mem _ _ (p1ky_Q_anti h _)), h.inr⟩

lemma p1ky_full_O3 (h : P1kwFull μ) : P1kyFull (p1bucO3 μ) :=
  ⟨fun _ => Submodule.zero_mem _, fun _ => p1ky_rot_anti (ξ := zwM p1csTh1 fun z => μ (Sum.inr z))
    (Submodule.smul_mem _ _ (h.inr _)), p1ky_Q_anti h⟩

end Full

/-! ## 3. The relation on the chain and at one node -/

section Nd

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) {X : P1kwG} {T : P1hdTw chain3.X} {ψ₁ ψ₂ ψ₃ : OpenPartialHomeomorph S2 E2}
  (y₀ x₁ x₂ : (ntEuSc C) 0) {S₁ S₂ S₃ : ℝ} {a : ℂ × ℂ} (L : P1kyLg a)

/-- The factor `N` of the first node. -/
abbrev p1kyN1 (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
    (h1 : ∀ j, C.A.s0 j = 1) (T : P1hdTw chain3.X) (ψ : OpenPartialHomeomorph S2 E2)
    (y₀ : (ntEuSc C) 0) : E2 → E2 →L[ℝ] E2 :=
  p1kwN0 (p1bucC1 C h1) (p1csA1_isStdNeck C) (p1ccD1 C) (p1hhT1 T) ψ (p1ccOA hσ 0 y₀)

/-- The factor `N` of the second node. -/
abbrev p1kyN2 (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (T : P1hdTw chain3.X)
    (ψ : OpenPartialHomeomorph S2 E2) (y₀ : (ntEuSc C) 0) : E2 → E2 →L[ℝ] E2 :=
  p1kwN0 (p1bucC2 C h1) (p1csA2_isStdNeck C) (p1ccD2 C) (p1hhT2 T) ψ (p1ccPB h1 y₀)

/-- The relation at the first node. -/
abbrev P1kyNd1 (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
    (h1 : ∀ j, C.A.s0 j = 1) (X : P1kwG) (T : P1hdTw chain3.X) (ψ : OpenPartialHomeomorph S2 E2)
    (y₀ : (ntEuSc C) 0) (S : ℝ) (a : ℂ) (x₁ x₂ : (ntEuSc C) 0) :=
  P1kyNd (p1bucC1 C h1) (p1csA1_isStdNeck C) (p1ccD1 C) X (p1hhT1 T) ψ (p1ccOA hσ 0 y₀) S a
    (p1ccOA hσ 0 x₁) (p1ccOA hσ 0 x₂)

/-- The relation at the second node. -/
abbrev P1kyNd2 (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (X : P1kwG)
    (T : P1hdTw chain3.X) (ψ : OpenPartialHomeomorph S2 E2) (y₀ : (ntEuSc C) 0) (S : ℝ) (a : ℂ)
    (x₁ x₂ : (ntEuSc C) 0) :=
  P1kyNd (p1bucC2 C h1) (p1csA2_isStdNeck C) (p1ccD2 C) X (p1hhT2 T) ψ (p1ccPB h1 y₀) S a
    (p1ccPB h1 x₁) (p1ccPB h1 x₂)

/-- The relation on the spheres `(C, B)`, without gluing. -/
abbrev P1kyNd3 (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (X : P1kwG)
    (T : P1hdTw chain3.X) (ψ : OpenPartialHomeomorph S2 E2) (y₀ : (ntEuSc C) 0) (S : ℝ)
    (x₁ x₂ : (ntEuSc C) 0) :=
  P1kyNd (p1bucC3 C h1) (p1buc3_A3_std C) (p1bucD3 C) X (p1kyT3 T) ψ (p1bucOC h1 0 y₀) S 0
    (p1bucOC h1 0 x₁) (p1bucOC h1 0 x₂)

variable {y₀ x₁ x₂} {Q Ω : Form E2 chain3.X}

local notation "RR" => P1kyRel X T S₁ (p1kyN1 C hσ h1 T ψ₁ y₀) S₂ (p1kyN2 C h1 T ψ₂ y₀) a
  (p1kyU C x₁) (p1kyU C x₂)

include L in
theorem P1kyRel.nd1 (h : RR Q Ω) (hQ : ∀ w, p1nsHt w ≤ -1 / 4 → p1byCmp 1 Q w = 0)
    (hΩ : ∀ w, p1nsHt w ≤ -1 / 4 → p1byCmp 1 Ω w = 0) :
    P1kyNd1 C hσ h1 X T ψ₁ y₀ S₁ a.1 x₁ x₂ (p1byCmp 0 Q) (p1byCmp 1 Q) (p1byCmp 0 Ω)
      (p1byCmp 1 Ω) where
  P z hz := by
    have k := h.A z hz
    rw [← p1ky_m1P hσ x₁ L hz, ← p1ky_m1P hσ x₂ L hz] at k
    exact k
  M w hw := by
    by_cases hh : -1 / 2 ≤ p1nsHt w
    · have k := h.B₁ w hw hh
      rw [← p1ky_m1M hσ x₁ L hw hh, ← p1ky_m1M hσ x₂ L hw hh] at k
      exact k
    · rw [hQ w (by linarith), hΩ w (by linarith)]; exact P1kyPt.zero

include L in
theorem P1kyRel.nd2 (h : RR Q Ω) (hQ : ∀ w, -(399 / 400) ≤ p1nsHt w → p1byCmp 1 Q w = 0)
    (hΩ : ∀ w, -(399 / 400) ≤ p1nsHt w → p1byCmp 1 Ω w = 0) :
    P1kyNd2 C h1 X T ψ₂ y₀ S₂ a.2 x₁ x₂ (p1byRot (p1byCmp 1 Q)) (p1byCmp 2 Q)
      (p1byRot (p1byCmp 1 Ω)) (p1byCmp 2 Ω) where
  P z hz := by
    by_cases hh : 399 / 400 ≤ p1nsHt z
    · have k := h.B₂ z hz (by linarith)
      rw [← p1ky_m2P h1 x₁ L hz hh, ← p1ky_m2P h1 x₂ L hz hh] at k
      exact k
    · have h4 : -(399 / 400) ≤ p1nsHt (gwIso_R z) := by rw [p1bv_ht_R]; linarith
      rw [p1ky_rot_zero (hQ _ h4), p1ky_rot_zero (hΩ _ h4)]; exact P1kyPt.zero
  M w hw := by
    have k := h.C w hw
    rw [← p1ky_m2M h1 x₁ L hw, ← p1ky_m2M h1 x₂ L hw] at k
    exact k

/-- The value of the map of the third chart. -/
lemma p1ky_m3 (x : (ntEuSc C) 0) {z : S2} (hz : -1 / 2 ≤ p1nsHt z) :
    p1bucMm 0 (p1bxPre (p1bucEt3 C (p1bucOC h1 0 x))) z = p1cgCmp (p1kyU C x) 1 (gwIso_R z) := by
  rw [p1buc6_Mm0 rfl]
  refine (p1buc9_v3 h1 x 0 hz).1.trans ?_
  rw [p1cg_R_eq_flip]; rfl

lemma p1ky_m3' (x : (ntEuSc C) 0) (hR : a.2 ≠ 0 → 10 ≤ glLength a.2) {z : S2}
    (hz : p1nsHt z ≤ 999 / 1000) :
    p1bucPm a.2 (p1cgW2 (p1kyU C x)) z = p1cgCmp (p1kyU C x) 1 (gwIso_R z) := by
  rw [p1buc6_mfar (p1ky_lowP hR hz), p1cg_R_eq_flip]; rfl

include L in
theorem P1kyRel.nd3 (hS₂ : 1 ≤ S₂) (hS₃ : 1 ≤ S₃) (hy : ∀ w, |p1nsHt w| ≤ 999 / 1000 →
      p1cgCmp (p1kyU C x₁) 1 w = p1cgCmp (p1kyU C y₀) 1 w) (h : RR Q Ω)
    (hQ : ∀ w, 1 / 4 ≤ p1nsHt w ∨ p1nsHt w ≤ -(999 / 1000) → p1byCmp 1 Q w = 0)
    (hΩ : ∀ w, 1 / 4 ≤ p1nsHt w ∨ p1nsHt w ≤ -(999 / 1000) → p1byCmp 1 Ω w = 0) :
    P1kyNd3 C h1 X T ψ₃ y₀ S₃ y₀ x₂ 0 (p1byRot (p1byCmp 1 Q)) 0 (p1byRot (p1byCmp 1 Ω)) where
  P z _ := P1kyPt.zero
  M z _ := by
    by_cases hh : 1 / 4 ≤ p1nsHt (gwIso_R z) ∨ p1nsHt (gwIso_R z) ≤ -(999 / 1000)
    · rw [p1ky_rot_zero (hQ _ hh), p1ky_rot_zero (hΩ _ hh)]; exact P1kyPt.zero
    · obtain ⟨k1, k2⟩ := not_or.1 hh
      have k3 := p1bv_ht_R z
      have k4 : -1 / 2 ≤ p1nsHt z := by linarith
      have k5 : p1nsHt z ≤ 999 / 1000 := by linarith
      have k := h.B₂ z (p1ky_lowP_mem L.len₂ k5) k4
      rw [p1ky_m3' x₁ L.len₂ k5, p1ky_m3' x₂ L.len₂ k5,
        hy _ (abs_le.2 ⟨by linarith, by linarith⟩), p1ky_pt_far hS₂ k5] at k
      have e1 := p1ky_m3 h1 y₀ k4
      have e2 := p1ky_m3 h1 x₂ k4
      have k' := (p1ky_pt_far (N := p1kwN0 (p1bucC3 C h1) (p1buc3_A3_std C) (p1bucD3 C) (p1kyT3 T)
        ψ₃ (p1bucOC h1 0 y₀)) hS₃ k5).2 k
      rw [← e1, ← e2] at k'
      exact k'

/-! ### From one node to the chain -/

include L in
lemma p1ky_nd1P {α β γ δ : Form E2 sphere3} (h : P1kyNd1 C hσ h1 X T ψ₁ y₀ S₁ a.1 x₁ x₂ α β γ δ)
    {z : S2} (hz : z ∈ p1bxWp a.1) :
    P1kyPt X S₁ (p1kyN1 C hσ h1 T ψ₁ y₀) ((p1hhT1 T).c (Sum.inl z)) z
      (p1bucPm a.1 (p1cgW1 (p1kyU C x₁)) z) (p1bucPm a.1 (p1cgW1 (p1kyU C x₂)) z) (α z) (γ z) := by
  have k : P1kyPt X S₁ (p1kyN1 C hσ h1 T ψ₁ y₀) ((p1hhT1 T).c (Sum.inl z)) z
    (p1bucPm a.1 (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x₁))) z)
    (p1bucPm a.1 (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x₂))) z) (α z) (γ z) := h.P z hz
  rw [p1ky_m1P hσ x₁ L hz, p1ky_m1P hσ x₂ L hz] at k
  exact k

include L in
lemma p1ky_nd1M {α β γ δ : Form E2 sphere3} (h : P1kyNd1 C hσ h1 X T ψ₁ y₀ S₁ a.1 x₁ x₂ α β γ δ)
    {w : S2} (hw : w ∈ p1bxWm a.1) (hh : -1 / 2 ≤ p1nsHt w) :
    P1kyPt X S₁ (p1kyN1 C hσ h1 T ψ₁ y₀) ((p1hhT1 T).c (Sum.inr w)) w
      (p1bucMm a.1 (p1cgW1 (p1kyU C x₁)) w) (p1bucMm a.1 (p1cgW1 (p1kyU C x₂)) w) (β w) (δ w) := by
  have k : P1kyPt X S₁ (p1kyN1 C hσ h1 T ψ₁ y₀) ((p1hhT1 T).c (Sum.inr w)) w
    (p1bucMm a.1 (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x₁))) w)
    (p1bucMm a.1 (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x₂))) w) (β w) (δ w) := h.M w hw
  rw [p1ky_m1M hσ x₁ L hw hh, p1ky_m1M hσ x₂ L hw hh] at k
  exact k

include L in
lemma p1ky_nd2P {α β γ δ : Form E2 sphere3} (h : P1kyNd2 C h1 X T ψ₂ y₀ S₂ a.2 x₁ x₂ α β γ δ)
    {z : S2} (hz : z ∈ p1bxWp a.2) (hh : 399 / 400 ≤ p1nsHt z) :
    P1kyPt X S₂ (p1kyN2 C h1 T ψ₂ y₀) ((p1hhT2 T).c (Sum.inl z)) z
      (p1bucPm a.2 (p1cgW2 (p1kyU C x₁)) z) (p1bucPm a.2 (p1cgW2 (p1kyU C x₂)) z) (α z) (γ z) := by
  have k : P1kyPt X S₂ (p1kyN2 C h1 T ψ₂ y₀) ((p1hhT2 T).c (Sum.inl z)) z
    (p1bucPm a.2 (p1bxPre (p1ccEt2 C (p1ccPB h1 x₁))) z)
    (p1bucPm a.2 (p1bxPre (p1ccEt2 C (p1ccPB h1 x₂))) z) (α z) (γ z) := h.P z hz
  rw [p1ky_m2P h1 x₁ L hz hh, p1ky_m2P h1 x₂ L hz hh] at k
  exact k

include L in
lemma p1ky_nd2M {α β γ δ : Form E2 sphere3} (h : P1kyNd2 C h1 X T ψ₂ y₀ S₂ a.2 x₁ x₂ α β γ δ)
    {w : S2} (hw : w ∈ p1bxWm a.2) :
    P1kyPt X S₂ (p1kyN2 C h1 T ψ₂ y₀) ((p1hhT2 T).c (Sum.inr w)) w
      (p1bucMm a.2 (p1cgW2 (p1kyU C x₁)) w) (p1bucMm a.2 (p1cgW2 (p1kyU C x₂)) w) (β w) (δ w) := by
  have k : P1kyPt X S₂ (p1kyN2 C h1 T ψ₂ y₀) ((p1hhT2 T).c (Sum.inr w)) w
    (p1bucMm a.2 (p1bxPre (p1ccEt2 C (p1ccPB h1 x₁))) w)
    (p1bucMm a.2 (p1bxPre (p1ccEt2 C (p1ccPB h1 x₂))) w) (β w) (δ w) := h.M w hw
  rw [p1ky_m2M h1 x₁ L hw, p1ky_m2M h1 x₂ L hw] at k
  exact k

lemma p1ky_nd3M {α β γ δ : Form E2 sphere3} (h : P1kyNd3 C h1 X T ψ₃ y₀ S₃ y₀ x₂ α β γ δ)
    {z : S2} (hz : -1 / 2 ≤ p1nsHt z) :
    P1kyPt X S₃ (p1kwN0 (p1bucC3 C h1) (p1buc3_A3_std C) (p1bucD3 C) (p1kyT3 T) ψ₃ (p1bucOC h1 0 y₀))
      ((p1hhT2 T).c (Sum.inl z)) z (p1cgCmp (p1kyU C y₀) 1 (gwIso_R z))
      (p1cgCmp (p1kyU C x₂) 1 (gwIso_R z)) (β z) (δ z) := by
  have k : P1kyPt X S₃
    (p1kwN0 (p1bucC3 C h1) (p1buc3_A3_std C) (p1bucD3 C) (p1kyT3 T) ψ₃ (p1bucOC h1 0 y₀))
    ((p1hhT2 T).c (Sum.inl z)) z (p1bucMm 0 (p1bxPre (p1bucEt3 C (p1bucOC h1 0 y₀))) z)
    (p1bucMm 0 (p1bxPre (p1bucEt3 C (p1bucOC h1 0 x₂))) z) (β z) (δ z) := h.M z (Or.inl rfl)
  rw [p1ky_m3 h1 y₀ hz, p1ky_m3 h1 x₂ hz] at k
  exact k

/-- The form on the glued surface with the given values on `A` and `B`. -/
def p1kyE1 (a₂ : ℂ) (α β : Form E2 sphere3) : Form E2 chain3.X :=
  p1byMk α β (if a₂ = 0 then 0 else zwPull (t4kI a₂) (p1byRot β))

/-- The form on the glued surface with the given values on `B` and `C`. -/
def p1kyE2 (a₁ : ℂ) (β γ : Form E2 sphere3) : Form E2 chain3.X :=
  p1byMk (if a₁ = 0 then 0 else zwPull (t4kI a₁) β) β γ

/-- The form on the glued surface with the given values on `B`. -/
def p1kyE3 (a : ℂ × ℂ) (β : Form E2 sphere3) : Form E2 chain3.X :=
  p1byMk (if a.1 = 0 then 0 else zwPull (t4kI a.1) β) β
    (if a.2 = 0 then 0 else zwPull (t4kI a.2) (p1byRot β))

lemma p1ky_pull_zero {b : ℂ} {β : Form E2 sphere3} {z : S2} (h : β (t4kI b z) = 0) :
    zwPull (t4kI b) β z = 0 := by
  rw [p1ky_pull_apply, h]; exact ContinuousLinearMap.zero_comp _

lemma p1ky_ite_zero {b : ℂ} {β : Form E2 sphere3} {z : S2} (h : b ≠ 0 → β (t4kI b z) = 0) :
    (if b = 0 then 0 else zwPull (t4kI b) β : Form E2 sphere3) z = 0 := by
  by_cases h0 : b = 0
  · rw [if_pos h0]; rfl
  · rw [if_neg h0]; exact p1ky_pull_zero (h h0)

include L in
lemma p1ky_E_C {β : Form E2 sphere3} (hβ : ∀ w, p1nsHt w ≤ -(999 / 1000) → β w = 0) {w : S2}
    (hw : w ∈ p1bxWm a.2) :
    (if a.2 = 0 then 0 else zwPull (t4kI a.2) (p1byRot β) : Form E2 sphere3) w = 0 :=
  p1ky_ite_zero fun h0 => p1ky_rot_zero (hβ _ (by
    have k := p1ky_high (L.len₂ h0) (hw.resolve_left h0)
    rw [p1bv_ht_R]; linarith))

include L in
lemma p1ky_E_A {β : Form E2 sphere3} (hβ : ∀ w, 999 / 1000 ≤ p1nsHt w → β w = 0) {z : S2}
    (hz : z ∈ p1bxWp a.1) :
    (if a.1 = 0 then 0 else zwPull (t4kI a.1) β : Form E2 sphere3) z = 0 :=
  p1ky_ite_zero fun h0 => hβ _ (p1ky_high' ⟨h0, L.half₁⟩ (L.len₁ h0) (hz.resolve_left h0)).le

include L in
lemma p1ky_cpt1 {α β : Form E2 sphere3} (h : a.1 ≠ 0 → β = zwPull (t4kI a.1) α) :
    P1kyCpt a (p1kyE1 a.2 α β) := ⟨h, fun h0 => if_neg h0⟩

include L in
lemma p1ky_cpt2 {β γ : Form E2 sphere3} (h : a.2 ≠ 0 → γ = zwPull (t4kI a.2) (p1byRot β)) :
    P1kyCpt a (p1kyE2 a.1 β γ) := ⟨fun h0 => by
      change β = zwPull (t4kI a.1) (if a.1 = 0 then 0 else _)
      rw [if_neg h0, zwPull_I_I ⟨h0, L.half₁⟩], h⟩

include L in
lemma p1ky_cpt3 (β : Form E2 sphere3) : P1kyCpt a (p1kyE3 a β) := ⟨fun h0 => by
      change β = zwPull (t4kI a.1) (if a.1 = 0 then 0 else _)
      rw [if_neg h0, zwPull_I_I ⟨h0, L.half₁⟩], fun h0 => if_neg h0⟩

/-- The twist on `B`, seen from the two nodes. -/
lemma p1ky_twB (T : P1hdTw chain3.X) (z : S2) :
    (p1hhT1 T).c (Sum.inr (gwIso_R z)) = (p1hhT2 T).c (Sum.inl z) := by
  rw [p1cg_R_eq_flip]; rfl

include L in
theorem p1ky_rel1 (hS₁ : 1 ≤ S₁) (hS₂ : 1 ≤ S₂) {α β : Form E2 sphere3}
    (h : P1kyNd1 C hσ h1 X T ψ₁ y₀ S₁ a.1 x₁ x₂ α β (p1byCmp 0 Ω) (p1byCmp 1 Ω))
    (hβ : ∀ w, p1nsHt w ≤ -1 / 4 → β w = 0) (hΩ : ∀ w, p1nsHt w ≤ -1 / 4 → p1byCmp 1 Ω w = 0)
    (hC : ∀ w ∈ p1bxWm a.2, p1byCmp 2 Ω w = 0) : RR (p1kyE1 a.2 α β) Ω where
  A _ hz := p1ky_nd1P hσ h1 L h hz
  B₁ _ hw hh := p1ky_nd1M hσ h1 L h hw hh
  B₂ z hz hh := by
    have k3 := p1bv_ht_R z
    by_cases h4 : 1 / 4 ≤ p1nsHt z
    · rw [p1ky_rot_zero (hΩ _ (by linarith)),
        p1ky_rot_zero (ξ := p1byCmp 1 (p1kyE1 a.2 α β)) (hβ _ (by linarith))]
      exact P1kyPt.zero
    · have k5 : p1nsHt z ≤ 999 / 1000 := by linarith
      have k6 : p1nsHt (gwIso_R z) ≤ 999 / 1000 := by linarith
      have k := p1ky_nd1M hσ h1 L h (p1ky_lowM_mem L.half₁ L.len₁ k6) (by linarith)
      rw [p1buc6_mfar' L.half₁ (p1kyU_srcB x₁ _) (p1ky_lowM L.half₁ L.len₁ k6),
        p1buc6_mfar' L.half₁ (p1kyU_srcB x₂ _) (p1ky_lowM L.half₁ L.len₁ k6), p1ky_twB] at k
      rw [p1ky_m3' x₁ L.len₂ k5, p1ky_m3' x₂ L.len₂ k5]
      exact P1kyPt.rot hS₁ hS₂ k5 k6 k
  C w hw := by
    rw [hC w hw]
    have e : p1byCmp 2 (p1kyE1 a.2 α β) w = 0 := p1ky_E_C L (fun w hw => hβ w (by linarith)) hw
    rw [e]; exact P1kyPt.zero

include L in
theorem p1ky_rel2 {β γ : Form E2 sphere3}
    (h : P1kyNd2 C h1 X T ψ₂ y₀ S₂ a.2 x₁ x₂ (p1byRot β) γ (p1byRot (p1byCmp 1 Ω)) (p1byCmp 2 Ω))
    (hβ : ∀ w, -(399 / 400) ≤ p1nsHt w → β w = 0)
    (hΩ : ∀ w, -(399 / 400) ≤ p1nsHt w → p1byCmp 1 Ω w = 0)
    (hA : ∀ z ∈ p1bxWp a.1, p1byCmp 0 Ω z = 0) : RR (p1kyE2 a.1 β γ) Ω where
  A z hz := by
    rw [hA z hz]
    have e : p1byCmp 0 (p1kyE2 a.1 β γ) z = 0 := p1ky_E_A L (fun w hw => hβ w (by linarith)) hz
    rw [e]; exact P1kyPt.zero
  B₁ w hw hh := by
    have e : p1byCmp 1 (p1kyE2 a.1 β γ) w = 0 := hβ w (by linarith)
    rw [hΩ w (by linarith), e]; exact P1kyPt.zero
  B₂ z hz hh := by
    by_cases h4 : 399 / 400 ≤ p1nsHt z
    · exact p1ky_nd2P h1 L h hz h4
    · have h5 : -(399 / 400) ≤ p1nsHt (gwIso_R z) := by rw [p1bv_ht_R]; linarith
      rw [p1ky_rot_zero (hΩ _ h5), p1ky_rot_zero (ξ := p1byCmp 1 (p1kyE2 a.1 β γ)) (hβ _ h5)]
      exact P1kyPt.zero
  C _ hw := p1ky_nd2M h1 L h hw

include L in
theorem p1ky_rel3 (hS₁ : 1 ≤ S₁) (hS₂ : 1 ≤ S₂) (hS₃ : 1 ≤ S₃)
    (hy : ∀ w, |p1nsHt w| ≤ 999 / 1000 → p1cgCmp (p1kyU C x₁) 1 w = p1cgCmp (p1kyU C y₀) 1 w)
    {β : Form E2 sphere3} {κ κ' : Form E2 sphere3}
    (h : P1kyNd3 C h1 X T ψ₃ y₀ S₃ y₀ x₂ κ (p1byRot β) κ' (p1byRot (p1byCmp 1 Ω)))
    (hβ : ∀ w, 1 / 4 ≤ p1nsHt w ∨ p1nsHt w ≤ -(999 / 1000) → β w = 0)
    (hΩ : ∀ w, 1 / 4 ≤ p1nsHt w ∨ p1nsHt w ≤ -(999 / 1000) → p1byCmp 1 Ω w = 0)
    (hA : ∀ z ∈ p1bxWp a.1, p1byCmp 0 Ω z = 0) (hC : ∀ w ∈ p1bxWm a.2, p1byCmp 2 Ω w = 0) :
    RR (p1kyE3 a β) Ω := by
  -- the relation in between, from the second node
  have key : ∀ z : S2, ¬(1 / 4 ≤ p1nsHt (gwIso_R z) ∨ p1nsHt (gwIso_R z) ≤ -(999 / 1000)) →
      ∀ {S : ℝ} {N}, 1 ≤ S → P1kyPt X S N ((p1hhT2 T).c (Sum.inl z)) z
        (p1cgCmp (p1kyU C x₁) 1 (gwIso_R z)) (p1cgCmp (p1kyU C x₂) 1 (gwIso_R z)) (p1byRot β z)
        (p1byRot (p1byCmp 1 Ω) z) := fun z hh S N hS => by
    obtain ⟨k1, k2⟩ := not_or.1 hh
    have k3 := p1bv_ht_R z
    have k4 : -1 / 2 ≤ p1nsHt z := by linarith
    have k5 : p1nsHt z ≤ 999 / 1000 := by linarith
    have k' := (p1ky_pt_far (N := N) hS k5).2 ((p1ky_pt_far hS₃ k5).1 (p1ky_nd3M h1 h k4))
    rw [hy _ (abs_le.2 ⟨by linarith, by linarith⟩)]
    exact k'
  refine ⟨fun z hz => ?_, fun w hw hh => ?_, fun z hz hh => ?_, fun w hw => ?_⟩
  · have e : p1byCmp 0 (p1kyE3 a β) z = 0 :=
      p1ky_E_A L (fun w hw => hβ w (Or.inl (by linarith))) hz
    rw [hA z hz, e]; exact P1kyPt.zero
  · by_cases h4 : 1 / 4 ≤ p1nsHt w ∨ p1nsHt w ≤ -(999 / 1000)
    · have e : p1byCmp 1 (p1kyE3 a β) w = 0 := hβ w h4
      rw [hΩ w h4, e]; exact P1kyPt.zero
    · have k := key (gwIso_R w) (by rwa [gwIso_R_R]) hS₁ (N := p1kyN1 C hσ h1 T ψ₁ y₀)
      obtain ⟨k1, k2⟩ := not_or.1 h4
      have k3 := p1bv_ht_R w
      have k6 : p1nsHt w ≤ 999 / 1000 := by linarith
      have r := P1kyPt.rot (z := w) (S' := S₁) (N' := p1kyN1 C hσ h1 T ψ₁ y₀)
        (ξ := p1byRot β) (ζ := p1byRot (p1byCmp 1 Ω)) hS₁ hS₁ k6 (by linarith) k
      rw [p1byRot_rot, p1byRot_rot, gwIso_R_R, ← p1ky_twB, gwIso_R_R] at r
      rw [p1buc6_mfar' L.half₁ (p1kyU_srcB x₁ _) (p1ky_lowM L.half₁ L.len₁ k6),
        p1buc6_mfar' L.half₁ (p1kyU_srcB x₂ _) (p1ky_lowM L.half₁ L.len₁ k6)]
      exact r
  · by_cases h4 : 1 / 4 ≤ p1nsHt (gwIso_R z) ∨ p1nsHt (gwIso_R z) ≤ -(999 / 1000)
    · rw [p1ky_rot_zero (hΩ _ h4), p1ky_rot_zero (ξ := p1byCmp 1 (p1kyE3 a β)) (hβ _ h4)]
      exact P1kyPt.zero
    · have k3 := p1bv_ht_R z
      have k5 : p1nsHt z ≤ 999 / 1000 := by
        obtain ⟨-, k2⟩ := not_or.1 h4
        linarith
      rw [p1ky_m3' x₁ L.len₂ k5, p1ky_m3' x₂ L.len₂ k5]
      exact key z h4 hS₂
  · have e : p1byCmp 2 (p1kyE3 a β) w = 0 := p1ky_E_C L (fun w hw => hβ w (Or.inr hw)) hw
    rw [hC w hw, e]; exact P1kyPt.zero

end Nd

end GWMemoir
