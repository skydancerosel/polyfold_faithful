import GWMemoir.P1Ky5

/-!
# The fibre maps over a centre which is a chain of three spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and §4.4, for
the domain which is a chain of three spheres `A ∼ B ∼ C` and the gluing parameters `a = (a₁, a₂)`.

The form along the first glued map is multiplied by three functions with sum `1`; each product is
treated at one node, by `GWMemoir.p1ky_node`, and the results are added.

* `P1kyNod`: the data of one node; `P1kyCx`: the first map is the glued centre;
* `P1kyDirect`, `P1kyReverse`: the fibre maps carry related forms to each other;
* **`p1ky_maps`**: families of such fibre maps exist near `(0, y₀, y₀)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)

/-- **The data of one node**: the height, the coefficients, and the condition on the section at the
centre. -/
structure P1kyNod (C : NTChart sphTree2 ntCentre2)
    {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
    (hD : P1NDense hA C.δ C.h0 C.hmono) (X : P1kwG) (T : P1hdTw twoSpheres)
    (ψ : OpenPartialHomeomorph S2 E2) (y₀ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0) (S ε : ℝ)
    (f f' : E2 × E2 × ℝ → E2 →L[ℝ] E2) : Prop where
  st : P1kwSt C hA hD X T ψ y₀ S ε f f'
  smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
    (p1bxPre (p1NEta hA C.δ C.h0 C.hmono hD y₀) : twoSpheres.S → S2)
  rad : P1kyRad C hA hD y₀

section Maps

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) (X : P1kwG) (T : P1hdTw chain3.X) (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2)
  (y₀ : (ntEuSc C) 0) (S₁ S₂ : ℝ)

/-- **`x₁` gives the glued centre**, at both nodes and in between. -/
structure P1kyCx (a : ℂ × ℂ) (x₁ : (ntEuSc C) 0) : Prop where
  one : P1kwCx (p1bucC1 C h1) (p1csA1_isStdNeck C) (p1ccD1 C) (p1hhT1 T) ψ₁ (p1ccOA hσ 0 y₀) a.1
    (p1ccOA hσ 0 x₁)
  two : P1kwCx (p1bucC2 C h1) (p1csA2_isStdNeck C) (p1ccD2 C) (p1hhT2 T) ψ₂ (p1ccPB h1 y₀) a.2
    (p1ccPB h1 x₁)
  mid : ∀ w, |p1nsHt w| ≤ 999 / 1000 → p1cgCmp (p1kyU C x₁) 1 w = p1cgCmp (p1kyU C y₀) 1 w

/-- The relation on the chain with the factors of the two nodes. -/
abbrev P1kyRl (a : ℂ × ℂ) (U₁ U₂ : chain3.X.S → S2) (Q Ω : Form E2 chain3.X) : Prop :=
  P1kyRel X T S₁ (p1kyN1 C hσ h1 T ψ₁ y₀) S₂ (p1kyN2 C h1 T ψ₂ y₀) a U₁ U₂ Q Ω

local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- **The first direction**: a vector `w` whose form, glued along `exp(η_{x₁})`, is related to `Ω`
goes to a vector whose form, glued along `exp(η_{x₂})`, is `Ω`. -/
def P1kyDirect (a : ℂ × ℂ) (x₁ x₂ : (ntEuSc C) 0) (U : (ntFib C) 0 →L[ℝ] (ntFib C) 0) : Prop :=
  ∀ (w : (ntFib C) 0) (F Q Ω : Form E2 chain3.X), P1kyFull F → repC F w.1 → P1kyCpt a Q →
    P1kyCpt a Ω → P1kyGl a (p1kyU C x₁) (p1kyL C x₁ F) Q →
    P1kyRl C hσ h1 X T ψ₁ ψ₂ y₀ S₁ S₂ a (p1kyU C x₁) (p1kyU C x₂) Q Ω →
    ∃ F' : Form E2 chain3.X, repC F' (U w).1 ∧ P1kyGl a (p1kyU C x₂) (p1kyL C x₂ F') Ω

/-- **The second direction.** -/
def P1kyReverse (a : ℂ × ℂ) (x₁ x₂ : (ntEuSc C) 0) (U : (ntFib C) 0 →L[ℝ] (ntFib C) 0) : Prop :=
  ∀ (w : (ntFib C) 0) (F' Ω : Form E2 chain3.X), IsAntiOff jStd chain3.X ntCentre3.fold F' →
    repC F' w.1 → P1kyCpt a Ω → P1kyAn a (p1kyU C x₂) Ω →
    P1kyGl a (p1kyU C x₂) (p1kyL C x₂ F') Ω →
    ∃ F Q : Form E2 chain3.X, P1kyFull F ∧ repC F (U w).1 ∧ P1kyCpt a Q ∧
      P1kyGl a (p1kyU C x₁) (p1kyL C x₁ F) Q ∧
      P1kyRl C hσ h1 X T ψ₁ ψ₂ y₀ S₁ S₂ a (p1kyU C x₁) (p1kyU C x₂) Q Ω

end Maps

/-! ## 1. Linearity -/

section Lin

variable {C : NTChart chain3 ntCentre3}

lemma p1ky_L_add (x : (ntEuSc C) 0) (F F' : Form E2 chain3.X) :
    p1kyL C x (F + F') = p1kyL C x F + p1kyL C x F' := funext fun _ =>
  ContinuousLinearMap.comp_add _ _ _

lemma p1ky_L_mul (x : (ntEuSc C) 0) (c : ℝ) (χ : S2 → ℝ) (c' : ℝ) (F : Form E2 chain3.X) :
    p1kyL C x (p1kyMul c χ c' F) = p1kyMul c χ c' (p1kyL C x F) := p1by_ext fun v => by
  refine funext fun z : S2 => ?_
  rcases p1cec_fin3 v with rfl | rfl | rfl <;> exact ContinuousLinearMap.comp_smul _ _ _

lemma p1ky_gl_mul {c c' : ℝ} {χ : S2 → ℝ} (H : P1kyChi c χ c') {a : ℂ × ℂ} (L : P1kyLg a)
    (x : (ntEuSc C) 0) {F Q : Form E2 chain3.X} (hQ : P1kyCpt a Q)
    (h : P1kyGl a (p1kyU C x) (p1kyL C x F) Q) :
    P1kyGl a (p1kyU C x) (p1kyL C x (p1kyMul c χ c' F)) (p1kyCut a c χ c' Q) := by
  rw [p1ky_L_mul]
  exact h.mul H L (p1kyU_srcB x) (p1kyU_srcC x) hQ

lemma P1kyAn.cut {a : ℂ × ℂ} {U : chain3.X.S → S2} {Ω : Form E2 chain3.X} (h : P1kyAn a U Ω)
    {c c' : ℝ} {χ : S2 → ℝ} (H : P1kyChi c χ c') (L : P1kyLg a) (hΩ : P1kyCpt a Ω) :
    P1kyAn a U (p1kyCut a c χ c' Ω) where
  A z hz := by rw [p1ky_cut_A H L hΩ hz]; exact Submodule.smul_mem _ _ (h.A z hz)
  B₁ w hw hh := by rw [p1ky_cut_B]; exact Submodule.smul_mem _ _ (h.B₁ w hw hh)
  B₂ z hz hh := by rw [p1ky_cut_rB]; exact Submodule.smul_mem _ _ (h.B₂ z hz hh)
  C w hw := by rw [p1ky_cut_C H L hΩ hw]; exact Submodule.smul_mem _ _ (h.C w hw)

/-! The supports of the three products. -/

variable {a : ℂ × ℂ} {Ω : Form E2 chain3.X} {F : Form E2 chain3.X}

lemma p1ky_mulB {c c' : ℝ} {χ : S2 → ℝ} {w : S2} (h : χ w = 0) :
    p1byCmp 1 (p1kyMul c χ c' F) w = 0 := by
  change χ w • p1byCmp 1 F w = 0
  rw [h, zero_smul]

lemma p1ky_cutB {c c' : ℝ} {χ : S2 → ℝ} {w : S2} (h : χ w = 0) :
    p1byCmp 1 (p1kyCut a c χ c' Ω) w = 0 := by
  rw [p1ky_cut_B, h, zero_smul]

lemma p1ky_s1 {w : S2} (h : p1nsHt w ≤ -1 / 4) : p1kyX1 w = 0 := p1kyX1_zero h
lemma p1ky_s2 {w : S2} (h : -(399 / 400) ≤ p1nsHt w) : p1kyX2 w = 0 := p1kyX2_zero h
lemma p1ky_s3 {w : S2} (h : 1 / 4 ≤ p1nsHt w ∨ p1nsHt w ≤ -(999 / 1000)) : p1kyX3 w = 0 :=
  h.elim p1kyX3_zero p1kyX3_zero'

lemma p1ky_cutA0 {c' : ℝ} {χ : S2 → ℝ} (H : P1kyChi 0 χ c') (L : P1kyLg a) (hΩ : P1kyCpt a Ω) :
    ∀ z ∈ p1bxWp a.1, p1byCmp 0 (p1kyCut a 0 χ c' Ω) z = 0 := fun z hz => by
  rw [p1ky_cut_A H L hΩ hz, zero_smul]

lemma p1ky_cutC0 {c : ℝ} {χ : S2 → ℝ} (H : P1kyChi c χ 0) (L : P1kyLg a) (hΩ : P1kyCpt a Ω) :
    ∀ w ∈ p1bxWm a.2, p1byCmp 2 (p1kyCut a c χ 0 Ω) w = 0 := fun w hw => by
  rw [p1ky_cut_C H L hΩ hw, zero_smul]

lemma p1ky_rot_R (β : Form E2 sphere3) (z : S2) (h : p1byRot β z = 0) : β (gwIso_R z) = 0 := by
  have k : p1byRot (p1byRot β) (gwIso_R z) = 0 := p1ky_rot_zero (by rw [gwIso_R_R]; exact h)
  rwa [p1byRot_rot] at k

lemma p1ky_U_off {α : Form E2 sphere3} {z : S2}
    (h : 1 / 2 ≤ p1nsHt z → α z ∈ sphere3.antiLinearForms jStd (pt 2 : S2) z) :
    p1bu1Chi3 z • (p1bxFr z).comp (α z) ∈ sphere3.antiLinearForms jStd z z := by
  by_cases hz : 1 / 2 ≤ p1nsHt z
  · exact Submodule.smul_mem _ _ (p1ky_Fr_anti hz (h hz))
  · have e : p1bu1Chi3 z = 0 := p1nsCut_eq_zero (by norm_num) (by linarith)
    rw [e, zero_smul]; exact Submodule.zero_mem _

lemma p1ky_B_off (h : IsAntiOff jStd chain3.X ntCentre3.fold F) {w : S2} (hw : w ≠ pt 2) :
    p1csTh1 w • p1byRot (p1byCmp 1 F) w ∈ sphere3.antiLinearForms jStd (pt 2 : S2) w := by
  by_cases h2 : w = -pt 2
  · rw [h2, p1csTh1_zero (by rw [← gwIso_R_pt2, p1bv_ht_R, p1nsHt_pt2]; norm_num), zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (p1ky_rot_anti (p1bvc_anti_pt.2
      ((p1bvc_anti3.1 h).2.1 _ (p1bvc_R_ne' h2) (p1bvc_R_ne hw))))

lemma p1ky_I2_off (h : IsAntiOff jStd chain3.X ntCentre3.fold F) :
    IsAntiOff jStd sphTree2.X ntCentre2.fold (p1bucI2 F : Form E2 sphTree2.X) :=
  p1bvc_anti2.2 ⟨fun _ hz => p1ky_U_off (α := zwM p1csTh1 (p1byRot (p1byCmp 1 F)))
    fun _ => p1ky_B_off h hz, (p1bvc_anti3.1 h).2.2⟩

lemma p1ky_I3_off (h : IsAntiOff jStd chain3.X ntCentre3.fold F) :
    IsAntiOff jStd sphTree2.X ntCentre2.fold (p1bucI3 F : Form E2 sphTree2.X) :=
  p1bvc_anti2.2 ⟨fun z hz => p1ky_U_off (α := p1byCmp 2 F) fun _ =>
    p1bvc_anti_pt.2 ((p1bvc_anti3.1 h).2.2 z hz), fun _ hw => p1bvc_anti_pt.1 (p1ky_B_off h hw)⟩

end Lin

/-! ## 2. The families -/

section Fam

variable {C : NTChart chain3 ntCentre3} {hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e}
  {h1 : ∀ j, C.A.s0 j = 1} {X : P1kwG} {T : P1hdTw chain3.X}
  {ψ₁ ψ₂ ψ₃ : OpenPartialHomeomorph S2 E2} {y₀ : (ntEuSc C) 0} {S₁ S₂ S₃ ε₁ ε₂ ε₃ : ℝ}
  {f₁ f₁' f₂ f₂' f₃ f₃' : E2 × E2 × ℝ → E2 →L[ℝ] E2}
  (D₁ : P1kyNod (p1bucC1 C h1) (p1csA1_isStdNeck C) (p1ccD1 C) X (p1hhT1 T) ψ₁ (p1ccOA hσ 0 y₀) S₁
    ε₁ f₁ f₁')
  (D₂ : P1kyNod (p1bucC2 C h1) (p1csA2_isStdNeck C) (p1ccD2 C) X (p1hhT2 T) ψ₂ (p1ccPB h1 y₀) S₂
    ε₂ f₂ f₂')
  (D₃ : P1kyNod (p1bucC3 C h1) (p1buc3_A3_std C) (p1bucD3 C) X (p1kyT3 T) ψ₃ (p1bucOC h1 0 y₀) S₃
    ε₃ f₃ f₃')
  (hys : y₀ ∈ (ntEuSc C).smooth)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}

local notation "SS" => (parDom V W) 0
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

include D₁ D₂ D₃ hys in
/-- **The fibre maps on the chain**, in both directions, over the parameters `(b, x₁, x₂)` near
`(0, y₀, y₀)` for which `x₁` gives the glued centre. -/
theorem p1ky_maps {G : Set SS} (hGo : IsOpen G) {s₀ : SS} (hs₀ : s₀ ∈ G) {b : SS → ℂ × ℂ}
    (hb₁ : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) G fun q => (b q).1)
    (hb₂ : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) G fun q => (b q).2)
    (h0 : b s₀ = 0) {x₁ x₂ : SS → (ntEuSc C) 0}
    (hx₁ : IsScSmooth (E := parDom V W) (F := ntEuSc C) G x₁)
    (hx₂ : IsScSmooth (E := parDom V W) (F := ntEuSc C) G x₂) (e₁ : x₁ s₀ = y₀) (e₂ : x₂ s₀ = y₀) :
    ∃ (G' : Set SS) (U U' : SS → (ntFib C) 0 →L[ℝ] (ntFib C) 0), IsOpen G' ∧ s₀ ∈ G' ∧ G' ⊆ G ∧
      P1BvFib (V := V) (W := W) (X := ntFib C) (Y := ntFib C) G' U ∧
      P1BvFib (V := V) (W := W) (X := ntFib C) (Y := ntFib C) G' U' ∧
      ∀ q ∈ G', P1kyCx C hσ h1 T ψ₁ ψ₂ y₀ (b q) (x₁ q) →
        P1kwGp (p1bucC1 C h1) (p1csA1_isStdNeck C) (p1ccD1 C) X (p1hhT1 T) ψ₁ (p1ccOA hσ 0 y₀) S₁
          ε₁ (b q).1 (p1ccOA hσ 0 (x₁ q)) (p1ccOA hσ 0 (x₂ q)) ∧
        P1kwGp (p1bucC2 C h1) (p1csA2_isStdNeck C) (p1ccD2 C) X (p1hhT2 T) ψ₂ (p1ccPB h1 y₀) S₂
          ε₂ (b q).2 (p1ccPB h1 (x₁ q)) (p1ccPB h1 (x₂ q)) ∧
        (∀ z, -1 / 2 ≤ p1nsHt z → (p1Mob ((p1hhT2 T).c (Sum.inl z)) (p1cgCmp (p1kyU C y₀) 1 (gwIso_R z)),
          p1Mob ((p1hhT2 T).c (Sum.inl z)) (p1cgCmp (p1kyU C (x₂ q)) 1 (gwIso_R z))) ∈ X.D) ∧
        P1kyDirect C hσ h1 X T ψ₁ ψ₂ y₀ S₁ S₂ (b q) (x₁ q) (x₂ q) (U q) ∧
        P1kyReverse C hσ h1 X T ψ₁ ψ₂ y₀ S₁ S₂ (b q) (x₁ q) (x₂ q) (U' q) := by
  have hGd : IsScDomain (parDom V W) G := p1nsi_isScDomain hGo
  have hu : IsScDomain (ntEuSc C) univ := isScDomain_univ _
  have cA : ∀ {x : SS → (ntEuSc C) 0}, IsScSmooth (E := parDom V W) (F := ntEuSc C) G x →
      IsScSmooth (E := parDom V W) (F := p1ccE1 C) G fun q => p1ccOA hσ 0 (x q) := fun h =>
    IsScSmooth.comp hGd hu ((p1ccOA hσ).isScSmooth hu) h (mapsTo_univ _ _)
  have cB : ∀ {x : SS → (ntEuSc C) 0}, IsScSmooth (E := parDom V W) (F := ntEuSc C) G x →
      IsScSmooth (E := parDom V W) (F := p1ccE2 C) G fun q => p1ccPB h1 (x q) := fun h =>
    IsScSmooth.comp hGd hu (p1ccPB_smooth h1 hu) h (mapsTo_univ _ _)
  have cC : ∀ {x : SS → (ntEuSc C) 0}, IsScSmooth (E := parDom V W) (F := ntEuSc C) G x →
      IsScSmooth (E := parDom V W) (F := p1bucE3 C) G fun q => p1bucOC h1 0 (x q) := fun h =>
    IsScSmooth.comp hGd hu ((p1bucOC h1).isScSmooth hu) h (mapsTo_univ _ _)
  have cy : IsScSmooth (E := parDom V W) (F := p1bucE3 C) G fun _ => p1bucOC h1 0 y₀ :=
    isScSmooth_const_of_mem_smooth hGd ((p1bucE3 C).mem_smooth_iff.2 fun m => by
      obtain ⟨y, hy⟩ := (ntEuSc C).mem_smooth_iff.1 hys m
      exact ⟨p1bucOC h1 m y, by rw [(p1bucOC h1).toBase_comm, hy]⟩)
  have c0 : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) G fun _ => (0 : ℂ) :=
    isScSmooth_const_of_mem_smooth hGd
      ((ScBanach.const ℂ).mem_smooth_iff.2 fun m => ⟨0, map_zero _⟩)
  obtain ⟨G₁, U₁, U₁', a1, a2, a3, a4, a5, a6⟩ := p1ky_node (C := p1bucC1 C h1)
    (fun j => p1cc_s0A1 h1 j) (p1csA1_glueCharts C) (fun j => p1cc_s0A1 h1 j) D₁.st D₁.smooth
    D₁.rad hGo hs₀ hb₁ (by rw [h0]; rfl) (cA hx₁) (cA hx₂) (congrArg (p1ccOA hσ 0) e₁)
    (congrArg (p1ccOA hσ 0) e₂)
  obtain ⟨G₂, U₂, U₂', b1, b2, b3, b4, b5, b6⟩ := p1ky_node (C := p1bucC2 C h1)
    (fun j => p1cc_s0A2 h1 j) (p1csA2_glueCharts C) (fun j => p1cc_s0A2 h1 j) D₂.st D₂.smooth
    D₂.rad hGo hs₀ hb₂ (by rw [h0]; rfl) (cB hx₁) (cB hx₂) (congrArg (p1ccPB h1) e₁)
    (congrArg (p1ccPB h1) e₂)
  obtain ⟨G₃, U₃, U₃', d1, d2, d3, d4, d5, d6⟩ := p1ky_node (C := p1bucC3 C h1)
    (fun j => p1buc3_A3_s0 C h1 j) (p1buc3_A3_glue C) (fun j => p1buc3_A3_s0 C h1 j) D₃.st D₃.smooth
    D₃.rad hGo hs₀ c0 rfl cy (cC hx₂) rfl (congrArg (p1bucOC h1 0) e₂)
  obtain ⟨M₁, m1⟩ := p1ky_exists_mul C p1kyChi1
  obtain ⟨M₂, m2⟩ := p1ky_exists_mul C p1kyChi2
  obtain ⟨M₃, m3⟩ := p1ky_exists_mul C p1kyChi3
  obtain ⟨I₁, i1⟩ := p1buc5_in1 C h1
  obtain ⟨I₂, i2⟩ := p1buc5_in2 C h1
  obtain ⟨I₃, i3⟩ := p1buc5_in3 C h1
  obtain ⟨O₁, o1⟩ := p1buc5_out1 C h1
  obtain ⟨O₂, o2⟩ := p1buc5_out2 C h1
  obtain ⟨O₃, o3⟩ := p1buc5_out3 C h1
  have hOo : IsOpen (G₁ ∩ G₂ ∩ G₃) := (a1.inter b1).inter d1
  have s1 : G₁ ∩ G₂ ∩ G₃ ⊆ G₁ := fun q hq => hq.1.1
  have s2 : G₁ ∩ G₂ ∩ G₃ ⊆ G₂ := fun q hq => hq.1.2
  have s3 : G₁ ∩ G₂ ∩ G₃ ⊆ G₃ := fun q hq => hq.2
  have fib : ∀ {C' : NTChart sphTree2 ntCentre2} (O : ScOperator (ntFib C') (ntFib C))
      (I : ScOperator (ntFib C) (ntFib C')) (M : ScOperator (ntFib C) (ntFib C))
      {U : SS → (ntFib C') 0 →L[ℝ] (ntFib C') 0},
      P1BvFib (V := V) (W := W) (X := ntFib C') (Y := ntFib C') (G₁ ∩ G₂ ∩ G₃) U →
      P1BvFib (V := V) (W := W) (X := ntFib C) (Y := ntFib C) (G₁ ∩ G₂ ∩ G₃) fun q =>
        (O 0 : (ntFib C') 0 →L[ℝ] (ntFib C) 0).comp ((U q).comp
          ((I 0 : (ntFib C) 0 →L[ℝ] (ntFib C') 0).comp (M 0 : (ntFib C) 0 →L[ℝ] (ntFib C) 0))) :=
    fun O I M _ hU => P1BvFib.comp hOo (P1BvFib.op hOo O)
      (P1BvFib.comp hOo hU (P1BvFib.comp hOo (P1BvFib.op hOo I) (P1BvFib.op hOo M)))
  refine ⟨G₁ ∩ G₂ ∩ G₃, _, _, hOo, ⟨⟨a2, b2⟩, d2⟩, fun q hq => a3 hq.1.1,
    ((fib O₁ I₁ M₁ (a4.mono hOo s1)).add hOo (fib O₂ I₂ M₂ (b4.mono hOo s2))).add hOo
      (fib O₃ I₃ M₃ (d4.mono hOo s3)),
    ((fib O₁ I₁ M₁ (a5.mono hOo s1)).add hOo (fib O₂ I₂ M₂ (b5.mono hOo s2))).add hOo
      (fib O₃ I₃ M₃ (d5.mono hOo s3)), fun q hq hcx => ?_⟩
  obtain ⟨g1, l1, p1, r1⟩ := a6 q hq.1.1 hcx.one
  obtain ⟨g2, l2, p2, r2⟩ := b6 q hq.1.2 hcx.two
  obtain ⟨g3, l3, p3, r3⟩ := d6 q hq.2 ⟨fun _ _ => rfl, fun h => absurd rfl h⟩
  have L : P1kyLg (b q) := ⟨g1.half, g2.half, fun h => by have := g1.len h; linarith [D₁.st.two],
    fun h => by have := g2.len h; linarith [D₂.st.two]⟩
  have hS₁ : 1 ≤ S₁ := by linarith [D₁.st.two]
  have hS₂ : 1 ≤ S₂ := by linarith [D₂.st.two]
  have hS₃ : 1 ≤ S₃ := by linarith [D₃.st.two]
  refine ⟨g1, g2, fun z hz => ?_, fun w F Q Ω hF hr cQ cΩ hg hR => ?_,
    fun w F' Ω hF hr cΩ aΩ hg => ?_⟩
  · have k : (p1Mob ((p1hhT2 T).c (Sum.inl z)) (p1bucMm 0 (p1bxPre (p1bucEt3 C (p1bucOC h1 0 y₀))) z),
        p1Mob ((p1hhT2 T).c (Sum.inl z))
          (p1bucMm 0 (p1bxPre (p1bucEt3 C (p1bucOC h1 0 (x₂ q)))) z)) ∈ X.D := g3.dM z (Or.inl rfl)
    rw [p1ky_m3 h1 y₀ hz, p1ky_m3 h1 (x₂ q) hz] at k
    exact k
  · -- the first node
    obtain ⟨F₁, k1, k2, k3⟩ : ∃ F₁ : Form E2 twoSpheres, _ ∧ _ ∧ _ := by
      have hg1 := p1ky_gl_mul p1kyChi1 L (x₁ q) cQ hg
      have hi := p1ky_in1 hσ (x₁ q) L hg1 (fun w hw => p1ky_mulB (p1ky_s1 hw))
        fun w hw => p1ky_cutB (p1ky_s1 hw)
      have hn := (hR.cut p1kyChi1 L cQ cΩ).nd1 hσ h1 L (fun w hw => p1ky_cutB (p1ky_s1 hw))
        fun w hw => p1ky_cutB (p1ky_s1 hw)
      exact p1 _ _ _ _ _ _ (hF.mul 1 p1kyX1 0).I1 (i1 _ _ (m1 _ _ hr)) hi.1 hi.2 hn
        (p1ky_cut_cpt L).c₁
    have t1 := p1ky_out1 hσ (x₂ q) L (fun z _ => congrFun k2 z) (fun z _ => congrFun k3 z)
      (fun w hw => p1ky_cutB (p1ky_s1 hw)) (p1ky_cutC0 p1kyChi1 L cΩ)
    -- the second node
    obtain ⟨F₂, k4, k5, k6⟩ : ∃ F₂ : Form E2 twoSpheres, _ ∧ _ ∧ _ := by
      have hg1 := p1ky_gl_mul p1kyChi2 L (x₁ q) cQ hg
      have hi := p1ky_in2 h1 (x₁ q) L hg1 (fun w hw => p1ky_mulB (p1ky_s2 hw))
        fun w hw => p1ky_cutB (p1ky_s2 hw)
      have hn := (hR.cut p1kyChi2 L cQ cΩ).nd2 hσ h1 L (fun w hw => p1ky_cutB (p1ky_s2 hw))
        fun w hw => p1ky_cutB (p1ky_s2 hw)
      exact p2 _ _ _ _ _ _ (hF.mul 0 p1kyX2 1).I2 (i2 _ _ (m2 _ _ hr)) hi.1 hi.2 hn
        (p1ky_cut_cpt L).c₂
    have t2 := p1ky_out2 h1 (x₂ q) L (fun z _ => congrFun k5 z) (fun z _ => congrFun k6 z)
      (fun w hw => p1ky_cutB (p1ky_s2 hw)) (p1ky_cutA0 p1kyChi2 L cΩ)
    -- in between
    obtain ⟨F₃, k7, k8, k9⟩ : ∃ F₃ : Form E2 twoSpheres, _ ∧ _ ∧ _ := by
      have hg1 := p1ky_gl_mul p1kyChi3 L (x₁ q) cQ hg
      have hi := p1ky_in3 h1 (x₁ q) L y₀ (fun w hw => (hcx.mid w hw).symm) hg1
        (fun w => zero_smul ℝ _) (fun w hw => p1ky_mulB (p1ky_s3 hw))
        fun w hw => p1ky_cutB (p1ky_s3 hw)
      have hn := (hR.cut p1kyChi3 L cQ cΩ).nd3 (ψ₃ := ψ₃) hσ h1 L hS₂ hS₃ hcx.mid
        (fun w hw => p1ky_cutB (p1ky_s3 hw)) fun w hw => p1ky_cutB (p1ky_s3 hw)
      exact p3 _ _ _ _ _ _ (hF.mul 0 p1kyX3 0).I3 (i3 _ _ (m3 _ _ hr))
        (fun z _ => (p1buc6_far (Or.inl rfl)).trans (hi.1 z))
        (fun z _ => (congrFun (p1buc6_Mf0 rfl) z).trans (hi.2 z)) hn fun h => absurd rfl h
    have t3 := p1ky_out3 h1 (x₂ q) L (x₂ q) (fun _ _ => rfl)
      (fun z => (p1buc6_far (b := 0) (Or.inl rfl)).symm.trans (congrFun k8 z))
      (fun z => (congrFun (p1buc6_Mf0 (b := 0) rfl) z).symm.trans (congrFun k9 z))
      (fun w hw => p1ky_cutB (p1ky_s3 hw)) (p1ky_cutA0 p1kyChi3 L cΩ) (p1ky_cutC0 p1kyChi3 L cΩ)
    refine ⟨p1bucO1 F₁ + p1bucO2 F₂ + p1bucO3 F₃,
      ((o1 _ _ k1).add (o2 _ _ k4)).add (o3 _ _ k7), ?_⟩
    rw [p1ky_L_add, p1ky_L_add]
    exact ((t1.add t2).add t3).congr (p1ky_cut_sum L cΩ)
  · -- the first node
    obtain ⟨F₁, Q₁, q1, q2, q3, q4, q5⟩ : ∃ F₁ Q₁ : Form E2 chain3.X, P1kyFull F₁ ∧
        repC F₁ (O₁ 0 (U₁' q (I₁ 0 (M₁ 0 w)))).1 ∧ P1kyCpt (b q) Q₁ ∧
        P1kyGl (b q) (p1kyU C (x₁ q)) (p1kyL C (x₁ q) F₁) Q₁ ∧
        P1kyRl C hσ h1 X T ψ₁ ψ₂ y₀ S₁ S₂ (b q) (p1kyU C (x₁ q)) (p1kyU C (x₂ q)) Q₁
          (p1kyCut (b q) 1 p1kyX1 0 Ω) := by
      have hg1 := p1ky_gl_mul p1kyChi1 L (x₂ q) cΩ hg
      have hi := p1ky_in1 hσ (x₂ q) L hg1 (fun w hw => p1ky_mulB (p1ky_s1 hw))
        fun w hw => p1ky_cutB (p1ky_s1 hw)
      have an := aΩ.cut p1kyChi1 L cΩ
      obtain ⟨μ, v1, v2, v3, v4, v5⟩ := r1 (I₁ 0 (M₁ 0 w)) (p1bucI1 (p1kyMul 1 p1kyX1 0 F')) _ _
        (p1buc5_I1_anti (p1ky_mul_anti hF)) (i1 _ _ (m1 _ _ hr)) rfl rfl
        (fun z hz => by
          have k := an.A z hz
          rw [← p1ky_m1P hσ (x₂ q) L hz, ← hi.1 z hz] at k
          exact k)
        (fun w hw => by
          by_cases hh : -1 / 2 ≤ p1nsHt w
          · have k := an.B₁ w hw hh
            rw [← p1ky_m1M hσ (x₂ q) L hw hh, ← hi.2 w hw] at k
            exact k
          · have k := (hi.2 w hw).trans (p1ky_cutB (p1ky_s1 (by linarith)))
            exact k.symm ▸ Submodule.zero_mem _)
      have hβ : ∀ w, p1nsHt w ≤ -1 / 4 → p1bucMf (b q).1 (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 (x₁ q))))
          (p1bucOm (p1ccEt1 C (p1ccOA hσ 0 (x₁ q))) μ) w = 0 := fun w hw =>
        v5 w (p1ky_lowM_mem L.half₁ L.len₁ (by linarith))
          ((hi.2 w (p1ky_lowM_mem L.half₁ L.len₁ (by linarith))).trans (p1ky_cutB (p1ky_s1 hw)))
      refine ⟨p1bucO1 μ, p1kyE1 (b q).2 _ _, p1ky_full_O1 v1, o1 _ _ v2,
        p1ky_cpt1 L fun h => p1buc6_Mf1 h,
        p1ky_out1 hσ (x₁ q) L (fun z _ => rfl) (fun w _ => rfl) hβ
          fun w hw => p1ky_E_C L (fun w hw => hβ w (by linarith)) hw,
        p1ky_rel1 hσ h1 L hS₁ hS₂ ⟨fun z hz => ?_, fun w hw => ?_⟩ hβ
          (fun w hw => p1ky_cutB (p1ky_s1 hw)) (p1ky_cutC0 p1kyChi1 L cΩ)⟩
      · rw [← hi.1 z hz]; exact v3.P z hz
      · rw [← hi.2 w hw]; exact v3.M w hw
    -- the second node
    obtain ⟨F₂, Q₂, q6, q7, q8, q9, q10⟩ : ∃ F₂ Q₂ : Form E2 chain3.X, P1kyFull F₂ ∧
        repC F₂ (O₂ 0 (U₂' q (I₂ 0 (M₂ 0 w)))).1 ∧ P1kyCpt (b q) Q₂ ∧
        P1kyGl (b q) (p1kyU C (x₁ q)) (p1kyL C (x₁ q) F₂) Q₂ ∧
        P1kyRl C hσ h1 X T ψ₁ ψ₂ y₀ S₁ S₂ (b q) (p1kyU C (x₁ q)) (p1kyU C (x₂ q)) Q₂
          (p1kyCut (b q) 0 p1kyX2 1 Ω) := by
      have hg1 := p1ky_gl_mul p1kyChi2 L (x₂ q) cΩ hg
      have hi := p1ky_in2 h1 (x₂ q) L hg1 (fun w hw => p1ky_mulB (p1ky_s2 hw))
        fun w hw => p1ky_cutB (p1ky_s2 hw)
      have an := aΩ.cut p1kyChi2 L cΩ
      have low : ∀ z, p1nsHt z ≤ 399 / 400 →
          p1byRot (p1byCmp 1 (p1kyCut (b q) 0 p1kyX2 1 Ω)) z = 0 := fun z hz =>
        p1ky_rot_zero (p1ky_cutB (p1ky_s2 (by rw [p1bv_ht_R]; linarith)))
      obtain ⟨μ, v1, v2, v3, v4, v5⟩ := r2 (I₂ 0 (M₂ 0 w)) (p1bucI2 (p1kyMul 0 p1kyX2 1 F')) _ _
        (p1ky_I2_off (p1ky_mul_anti hF)) (i2 _ _ (m2 _ _ hr)) rfl rfl
        (fun z hz => by
          by_cases hh : 399 / 400 ≤ p1nsHt z
          · have k := an.B₂ z hz (by linarith)
            rw [← p1ky_m2P h1 (x₂ q) L hz hh, ← hi.1 z hz] at k
            exact k
          · have k := (hi.1 z hz).trans (low z (by linarith))
            exact k.symm ▸ Submodule.zero_mem _)
        (fun w hw => by
          have k := an.C w hw
          rw [← p1ky_m2M h1 (x₂ q) L hw, ← hi.2 w hw] at k
          exact k)
      obtain ⟨β, eβ⟩ : ∃ β : Form E2 sphere3, p1byRot β =
          p1bucPf (b q).2 (p1bxPre (p1ccEt2 C (p1ccPB h1 (x₁ q))))
            (p1bucOm (p1ccEt2 C (p1ccPB h1 (x₁ q))) μ) := ⟨_, p1byRot_rot _⟩
      have hβ : ∀ w, -(399 / 400) ≤ p1nsHt w → β w = 0 := fun w hw => by
        have k := p1bv_ht_R w
        have k2 := p1ky_lowP_mem (z := gwIso_R w) L.len₂ (by linarith)
        have k3 := v4 _ k2 ((hi.1 _ k2).trans (low _ (by linarith)))
        have k4 := p1ky_rot_R β (gwIso_R w) ((congrFun eβ _).trans k3)
        rwa [gwIso_R_R] at k4
      refine ⟨p1bucO2 μ, p1kyE2 (b q).1 β _, p1ky_full_O2 v1, o2 _ _ v2,
        p1ky_cpt2 L fun h => (p1buc6_Mf1 h).trans (congrArg _ eβ.symm),
        p1ky_out2 h1 (x₁ q) L (fun z _ => (congrFun eβ z).symm) (fun w _ => rfl) hβ
          fun w hw => p1ky_E_A L (fun w hw => hβ w (by linarith)) hw,
        p1ky_rel2 hσ h1 L ⟨fun z hz => ?_, fun w hw => ?_⟩ hβ
          (fun w hw => p1ky_cutB (p1ky_s2 hw)) (p1ky_cutA0 p1kyChi2 L cΩ)⟩
      · rw [eβ, ← hi.1 z hz]; exact v3.P z hz
      · rw [← hi.2 w hw]; exact v3.M w hw
    -- in between
    obtain ⟨F₃, Q₃, q11, q12, q13, q14, q15⟩ : ∃ F₃ Q₃ : Form E2 chain3.X, P1kyFull F₃ ∧
        repC F₃ (O₃ 0 (U₃' q (I₃ 0 (M₃ 0 w)))).1 ∧ P1kyCpt (b q) Q₃ ∧
        P1kyGl (b q) (p1kyU C (x₁ q)) (p1kyL C (x₁ q) F₃) Q₃ ∧
        P1kyRl C hσ h1 X T ψ₁ ψ₂ y₀ S₁ S₂ (b q) (p1kyU C (x₁ q)) (p1kyU C (x₂ q)) Q₃
          (p1kyCut (b q) 0 p1kyX3 0 Ω) := by
      have hg1 := p1ky_gl_mul p1kyChi3 L (x₂ q) cΩ hg
      have hi := p1ky_in3 h1 (x₂ q) L (x₂ q) (fun _ _ => rfl) hg1
        (fun w => zero_smul ℝ _) (fun w hw => p1ky_mulB (p1ky_s3 hw))
        fun w hw => p1ky_cutB (p1ky_s3 hw)
      have an := aΩ.cut p1kyChi3 L cΩ
      have low : ∀ z, 1 / 4 ≤ p1nsHt (gwIso_R z) ∨ p1nsHt (gwIso_R z) ≤ -(999 / 1000) →
          p1byRot (p1byCmp 1 (p1kyCut (b q) 0 p1kyX3 0 Ω)) z = 0 := fun z hz =>
        p1ky_rot_zero (p1ky_cutB (p1ky_s3 hz))
      have hP : ∀ z, p1bucPf 0 (p1bxPre (p1bucEt3 C (p1bucOC h1 0 (x₂ q))))
          (p1bucOm (p1bucEt3 C (p1bucOC h1 0 (x₂ q))) (p1bucI3 (p1kyMul 0 p1kyX3 0 F'))) z = 0 :=
        fun z => (p1buc6_far (Or.inl rfl)).trans (hi.1 z)
      have hM : ∀ z, p1bucMf 0 (p1bxPre (p1bucEt3 C (p1bucOC h1 0 (x₂ q))))
          (p1bucOm (p1bucEt3 C (p1bucOC h1 0 (x₂ q))) (p1bucI3 (p1kyMul 0 p1kyX3 0 F'))) z =
            p1byRot (p1byCmp 1 (p1kyCut (b q) 0 p1kyX3 0 Ω)) z :=
        fun z => (congrFun (p1buc6_Mf0 rfl) z).trans (hi.2 z)
      obtain ⟨μ, v1, v2, v3, v4, v5⟩ := r3 (I₃ 0 (M₃ 0 w)) (p1bucI3 (p1kyMul 0 p1kyX3 0 F')) _ _
        (p1ky_I3_off (p1ky_mul_anti hF)) (i3 _ _ (m3 _ _ hr)) rfl rfl
        (fun z _ => (hP z).symm ▸ Submodule.zero_mem _)
        (fun z _ => by
          by_cases hh : 1 / 4 ≤ p1nsHt (gwIso_R z) ∨ p1nsHt (gwIso_R z) ≤ -(999 / 1000)
          · exact ((hM z).trans (low z hh)).symm ▸ Submodule.zero_mem _
          · obtain ⟨k1, k2⟩ := not_or.1 hh
            have k3 := p1bv_ht_R z
            have k5 : p1nsHt z ≤ 999 / 1000 := by linarith
            have k := an.B₂ z (p1ky_lowP_mem L.len₂ k5) (by linarith)
            rw [p1ky_m3' (x₂ q) L.len₂ k5, ← p1ky_m3 h1 (x₂ q) (by linarith), ← hM z] at k
            exact k)
      obtain ⟨β, eβ⟩ : ∃ β : Form E2 sphere3, p1byRot β =
          p1bucMf 0 (p1bxPre (p1bucEt3 C (p1bucOC h1 0 y₀)))
            (p1bucOm (p1bucEt3 C (p1bucOC h1 0 y₀)) μ) := ⟨_, p1byRot_rot _⟩
      have hβ : ∀ w, 1 / 4 ≤ p1nsHt w ∨ p1nsHt w ≤ -(999 / 1000) → β w = 0 := fun w hw => by
        have k3 := v5 (gwIso_R w) (Or.inl rfl) ((hM _).trans (low _ (by rwa [gwIso_R_R])))
        have k4 := p1ky_rot_R β (gwIso_R w) ((congrFun eβ _).trans k3)
        rwa [gwIso_R_R] at k4
      refine ⟨p1bucO3 μ, p1kyE3 (b q) β, p1ky_full_O3 v1, o3 _ _ v2, p1ky_cpt3 L β,
        p1ky_out3 h1 (x₁ q) L y₀ (fun w hw => (hcx.mid w hw).symm)
          (fun z => (p1buc6_far (b := 0) (Or.inl rfl)).symm.trans (v4 z (Or.inl rfl) (hP z)))
          (fun z => (congrFun (p1buc6_Mf0 (b := 0) rfl) z).symm.trans (congrFun eβ z).symm) hβ
          (fun w hw => p1ky_E_A L (fun w hw => hβ w (Or.inl (by linarith))) hw)
          (fun w hw => p1ky_E_C L (fun w hw => hβ w (Or.inr hw)) hw),
        p1ky_rel3 (ψ₃ := ψ₃) hσ h1 L hS₁ hS₂ hS₃ hcx.mid (κ := _) (κ' := _)
          ⟨v3.P, fun w hw => ?_⟩ hβ (fun w hw => p1ky_cutB (p1ky_s3 hw))
          (p1ky_cutA0 p1kyChi3 L cΩ) (p1ky_cutC0 p1kyChi3 L cΩ)⟩
      rw [eβ, ← hM w]; exact v3.M w hw
    refine ⟨F₁ + F₂ + F₃, Q₁ + Q₂ + Q₃, (q1.add q6).add q11, (q2.add q7).add q12,
      (q3.add q8).add q13, ?_, ((q5.add q10).add q15).congr (p1ky_cut_sum L cΩ)⟩
    rw [p1ky_L_add, p1ky_L_add]
    exact (q4.add q9).add q14

end Fam

end GWMemoir
