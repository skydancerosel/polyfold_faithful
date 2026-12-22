import GWMemoir.P1BunR5
import GWMemoir.P1BunU9
import GWMemoir.P1BunWa7

/-!
# The part near the node for the two kinds of charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §3.1 (p. 66: the level norms do not depend on the choices) and Theorem 1.12.

* `p1brcCh C₀ δ`: the chart on two spheres with the atlas of `C₀` and the weights `δ`;
* `p1brc6_tr`, `p1brc6_cast`: the change of the chart on two spheres for the forms near the node;
* the pairs: `p1brcFN η F` for a chart with one node, `p1brcWC`, `p1brcFC` for a corner chart with
  `a₁ ≠ 0`;
* **`p1brc_in_N`, `p1brc_ou_N`, `p1brc_in_C`, `p1brc_ou_C`**: the interfaces `P1brcIn`, `P1brcOu`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The change of the chart on two spheres -/

/-- **The chart with the atlas of `C₀` and the weights `δ`.** -/
def p1brcCh (C₀ : NTChart sphTree2 ntCentre2) {δ : ℕ → ℝ} (hδ0 : 0 < δ 0) (hmono : StrictMono δ)
    (hδ : ∀ m, δ m < 2 * Real.pi) : NTChart sphTree2 ntCentre2 :=
  { C₀ with δ := δ, hδ0 := hδ0, hmono := hmono, hδ := hδ }

/-- `U Q F`: the form `F` near `e₂` and on the second sphere. -/
lemma p1brc6_UQ_inl (F : Form E2 twoSpheres) {z : S2} (hz : 399 / 400 ≤ p1nsHt z) :
    p1bvUf (p1bvQf F) (Sum.inl z) = F (Sum.inl z) := by
  have h3 : p1bu1Chi3 z = 1 := p1nsCut_eq_one (by norm_num) (by linarith)
  have h1 : p1bu1Chi z = 1 := p1nsCut_eq_one (by norm_num) (by linarith)
  change p1bu1Chi3 z • (p1bxFr z).comp (p1bu1Chi z • (p1bxTo z).comp (F (Sum.inl z))) = _
  rw [h3, h1, one_smul, one_smul, ← ContinuousLinearMap.comp_assoc,
    p1bxFr_To (p1bu1_source (by linarith)), ContinuousLinearMap.id_comp]

lemma p1brc6_UQ_inr (F : Form E2 twoSpheres) (w : S2) :
    p1bvUf (p1bvQf F) (Sum.inr w) = F (Sum.inr w) := rfl

section Tr

variable (As : SectionAtlas (E := E2) sphere3 ncMU)
  (C : NTChart sphTree2 ntCentre2) (C₀ : NTChart sphTree2 ntCentre2)
  (h1 : ∀ o, C.A.s0 o = 1) (h0 : ∀ o, C₀.A.s0 o = 1)

include As h1 h0 in
/-- **The change of the chart on two spheres**, for anti-linear forms. -/
theorem p1brc6_tr : ∃ T : ScOperator (ntFib C) (ntFib (p1brcCh C₀ C.hδ0 C.hmono C.hδ)),
    ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
      IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (F : Form E2 sphTree2.X) w.1 →
      IsFormRep (A := (p1brcCh C₀ C.hδ0 C.hmono C.hδ).ntAtlas) (δ := C.δ) (h0 := C.h0)
        (hmono := C.hmono) (p1bvUf (p1bvQf F) : Form E2 sphTree2.X) (T 0 w).1 := by
  set C' := p1brcCh C₀ C.hδ0 C.hmono C.hδ with hC'
  obtain ⟨Dn, hDn⟩ := p1bv_exists_dn C
  obtain ⟨Up, hUp⟩ := p1bv_exists_up C'
  obtain ⟨Tr, hTr⟩ := p1bwt_exists_transfer (A := p1bvA0 C) (A' := p1bvA0 C') (p1bvA0_std C)
    (p1bvA0_glue C) (p1bvA0_std C') (p1bvA0_glue C') (fun j => h1 j) (fun j => h0 j)
    C.δ C.h0 C.hmono As
  have hm : ∀ w : (ntFib C) 0, (Tr.comp Dn) 0 w ∈
      fibreSpace p1bvJ0 (p1bvA0 C') C.δ C.h0 C.hmono := fun w => by
    obtain ⟨ξ, ha, hr⟩ := p1bz9_ex_form w.2
    exact formsSub_le p1bvJ0 (p1bvA0 C') C.δ C.h0 C.hmono
      ⟨_, p1bvQf_anti ha, hTr _ _ (p1bvQf_anti ha) (hDn ξ w hr)⟩
  exact ⟨Up.comp (scCodRestrict (p1bv_cst_dense C') (Tr.comp Dn) hm), fun F w hF hr =>
    hUp _ _ (hTr _ _ (p1bvQf_anti hF) (hDn F w hr))⟩

/-- **The chart with equal weights.** -/
theorem p1brc6_cast {δ : ℕ → ℝ} (hδ0 : 0 < δ 0) (hmono : StrictMono δ)
    (hδ : ∀ m, δ m < 2 * Real.pi) (h : δ = C.δ) :
    (∃ T : ScOperator (ntFib C) (ntFib (p1brcCh C hδ0 hmono hδ)),
      ∀ (F : Form E2 sphTree2.X) (w : (ntFib C) 0),
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) F w.1 →
        IsFormRep (A := (p1brcCh C hδ0 hmono hδ).ntAtlas) (δ := δ) (h0 := hδ0.le) (hmono := hmono)
          F (T 0 w).1) ∧
    ∃ T : ScOperator (ntFib (p1brcCh C hδ0 hmono hδ)) (ntFib C),
      ∀ (F : Form E2 sphTree2.X) (w : (ntFib (p1brcCh C hδ0 hmono hδ)) 0),
        IsFormRep (A := (p1brcCh C hδ0 hmono hδ).ntAtlas) (δ := δ) (h0 := hδ0.le) (hmono := hmono)
          F w.1 →
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) F (T 0 w).1 := by
  obtain ⟨A, hA, hG, hs0, G, hK, L, ρ, hL, δ', hδ0', hmono', hδ', s, σ, a1, a2, a3, a4, a5, a6⟩ := C
  change δ = δ' at h
  subst h
  exact ⟨⟨ScOperator.id _, fun F w hr => hr⟩, ScOperator.id _, fun F w hr => hr⟩

end Tr

/-! ## 2. Charts with one node -/

section N

variable (As : SectionAtlas (E := E2) sphere3 ncMU) (CN C₀ : NTChart sphTree2 ntCentre2) (hN1 : ∀ o, CN.A.s0 o = 1)
  (h01 : ∀ o, C₀.A.s0 o = 1) {δ : ℕ → ℝ} (hδ0 : 0 < δ 0) (hmono : StrictMono δ)
  (hδ : ∀ m, δ m < 2 * Real.pi) (h : δ = CN.δ)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA δ hδ0.le hmono)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}

include As hN1 h01 h in
/-- **The source interface near the node for a chart with one node.** -/
theorem p1brc_in_N : ∃ In : ScOperator (ntFib CN) (ntFib (p1brcCh C₀ hδ0 hmono hδ)),
    ∀ (G : Set ((parDom V W) 0)) (x : (parDom V W) 0 → (p1NEuSc hA δ hδ0.le hmono hD) 0),
      P1brcIn (V := V) (W := W) (X := sphTree2.X) (p1brcCh C₀ hδ0 hmono hδ) hA hD (ntFib CN)
        (fun F w => IsFormRep (A := CN.ntAtlas) (δ := CN.δ) (h0 := CN.h0) (hmono := CN.hmono) F w.1)
        (fun F => IsAntiOff jStd sphTree2.X ntCentre2.fold F) G
        (fun q => p1bxPre (p1NEta hA δ hδ0.le hmono hD (x q)))
        (fun q F => p1bucOm (p1NEta hA δ hδ0.le hmono hD (x q)) F) x In := by
  obtain ⟨⟨T₁, hT₁⟩, -⟩ := p1brc6_cast CN hδ0 hmono hδ h
  obtain ⟨T₂, hT₂⟩ := p1brc6_tr As (p1brcCh CN hδ0 hmono hδ) C₀ hN1 h01
  refine ⟨T₂.comp T₁, fun G x => ⟨fun q _ z _ => rfl, fun q _ w => rfl, fun F w hF hw => ?_⟩⟩
  refine ⟨p1bvUf (p1bvQf F), p1bvUf_anti (p1bvQf_anti hF), hT₂ F _ hF (hT₁ F w hw),
    fun q _ => ⟨fun z hz => ?_, fun w => rfl⟩⟩
  exact congrArg (fun L : E2 →L[ℝ] E2 => (p1bu1M (p1NEta hA δ hδ0.le hmono hD (x q)) z).comp L)
    (p1brc6_UQ_inl F hz).symm

include h in
/-- **The target interface near the node for a chart with one node.** -/
theorem p1brc_ou_N : ∃ Out : ScOperator (ntFib (p1brcCh CN hδ0 hmono hδ)) (ntFib CN),
    ∀ (G : Set ((parDom V W) 0)) (x : (parDom V W) 0 → (p1NEuSc hA δ hδ0.le hmono hD) 0),
      P1brcOu (V := V) (W := W) (X := sphTree2.X) (p1brcCh CN hδ0 hmono hδ) hA hD (ntFib CN)
        (fun F w => IsFormRep (A := CN.ntAtlas) (δ := CN.δ) (h0 := CN.h0) (hmono := CN.hmono) F w.1)
        G (fun q => p1bxPre (p1NEta hA δ hδ0.le hmono hD (x q)))
        (fun q F => p1bucOm (p1NEta hA δ hδ0.le hmono hD (x q)) F) x Out := by
  obtain ⟨-, T, hT⟩ := p1brc6_cast CN hδ0 hmono hδ h
  refine ⟨T, fun G x => ⟨fun q _ z _ => rfl, fun q _ w => rfl, fun μ w hw => ?_⟩⟩
  refine ⟨μ, hT μ w hw, fun q _ => ⟨fun z hz => rfl, fun z hz => ?_, fun w => rfl⟩⟩
  change (p1bu1M _ z).comp (μ (Sum.inl z)) = 0
  rw [hz, ContinuousLinearMap.comp_zero]

end N

/-! ## 3. Corner charts at `a₁ ≠ 0` -/

section C

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1)

/-- The map on the two spheres `A ∪ B`, `C` of a corner chart. -/
abbrev p1brcWC (q : (parDom (ℂ × ℂ) (ntEuSc C)) 0) : twoSpheres.S → S2 :=
  p1bucG q.1.1 (p1byU (ntKEta C q.2))

/-- The form along it. -/
abbrev p1brcFC (q : (parDom (ℂ × ℂ) (ntEuSc C)) 0) (F : Form E2 chain3.X) : Form E2 twoSpheres :=
  p1bucGf q.1.1 (p1byU (ntKEta C q.2)) (p1bucL (ntKEta C q.2) F)

variable {C}

lemma p1brc6_near_W {a₁ : ℂ} (ha : a₁ ∈ t4kΛ) {U : chain3.X.S → S2}
    (hB : ∀ w, U (NTSph.comp chain3.k 1 w) ∈ (φp).source) (Φ : Form E2 chain3.X) {z : S2}
    (hz : P1byNr z) : p1bucG a₁ U (Sum.inl z) = p1cgW2 U (Sum.inl z) ∧
      p1bucGf a₁ U Φ (Sum.inl z) = p1byPull1 Φ (Sum.inl z) := by
  have hb : zyB a₁ (t4kI a₁ (gwIso_R z)) = 0 := by
    rw [← p1buc7_S_pt ha]; exact p1by_b_S ha hz
  constructor
  · have h := p1buc6_mfar' (W := p1cgW1 U) ha.2 (w := gwIso_R z) (hB _) (Or.inr hb)
    rw [p1buc6_Mm1 ha.1, ← p1buc7_S_pt ha] at h
    change p1NGl stdCutoff a₁ (p1cgW1 U) (p1byS2 a₁ z) = p1cgCmp U 1 (rotS ntFlip z)
    rw [h, p1cg_R_eq_flip]; rfl
  · change zwPull (p1byS2 a₁) (p1bucPf a₁ (p1cgW1 U) (p1byPull0 Φ)) z = p1byRot (p1byCmp 1 Φ) z
    have h := p1buc6_far' (W := p1cgW1 U) (Φ := p1byPull0 Φ) ha.2 (w := gwIso_R z) (hB _)
      (Or.inr hb)
    rw [p1buc7_S ha, ← p1buc6_Mf1 ha.1]
    exact congrArg (fun L : E2 →L[ℝ] E2 => L.comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z : E2 →L[ℝ] E2)) h

/-- The gluing of the zero form. -/
lemma p1brc6_Pf_zero {b : ℂ} {W : twoSpheres.S → S2} (z : S2) :
    p1bucPf b W (0 : Form E2 twoSpheres) z = 0 := by
  by_cases h : b = 0 ∨ zyB b z = 1
  · rw [p1buc6_far h]; rfl
  · obtain ⟨h0, h⟩ := not_or.1 h
    rw [p1buc6_ne h0 h]
    have e1 : p1bucTp W (0 : Form E2 twoSpheres) z = 0 := ContinuousLinearMap.comp_zero _
    have e2 : zwPull (t4kI b) (p1bucTm W (0 : Form E2 twoSpheres)) z = 0 := by
      have : p1bucTm W (0 : Form E2 twoSpheres) (t4kI b z) = 0 := ContinuousLinearMap.comp_zero _
      refine (congrArg (fun L : E2 →L[ℝ] E2 => L.comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI b) z : E2 →L[ℝ] E2)) this).trans ?_
      exact ContinuousLinearMap.zero_comp _
    rw [e1, e2, smul_zero, smul_zero, add_zero, ContinuousLinearMap.comp_zero]

/-- **A form with `F_A = 0` and `F_B = 0` at `r z`** has glued form `0` at `M_{c₁} z`. -/
lemma p1brc6_Gf_zero {a₁ : ℂ} (ha : a₁ ∈ t4kΛ) {U : chain3.X.S → S2} {Φ : Form E2 chain3.X}
    {z : S2} (hA : ∀ y : S2, Φ (NTSph.comp chain3.k 0 y) = 0)
    (hB : Φ (NTSph.comp chain3.k 1 (gwIso_R z)) = 0) : p1bucGf a₁ U Φ (Sum.inl z) = 0 := by
  have h : p1bucPf a₁ (p1cgW1 U) (p1byPull0 Φ) (p1byS2 a₁ z) = 0 := by
    rw [← p1brc6_Pf_zero (b := a₁) (W := p1cgW1 U) (p1byS2 a₁ z)]
    refine p1buc6_congr ha.2 rfl (hA _) fun _ _ => ⟨rfl, ?_⟩
    rw [p1by_I_S ha]; exact hB
  refine (congrArg (fun L : E2 →L[ℝ] E2 => L.comp
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1byS2 a₁) z : E2 →L[ℝ] E2)) h).trans ?_
  exact ContinuousLinearMap.zero_comp _

/-- The section on two spheres and the pair of the corner chart near the second node. -/
lemma p1brc6_C_vals {q : (parDom (ℂ × ℂ) (ntEuSc C)) 0} (ha : q.1.1 ∈ t4kΛ)
    (F : Form E2 chain3.X) :
    (∀ z : S2, 399 / 400 ≤ p1nsHt z →
      p1bxPre (p1ccEt2 C (p1ccPB h1 q.2)) (Sum.inl z) = p1brcWC C q (Sum.inl z) ∧
      p1brcFC C q F (Sum.inl z) =
        (p1bu1M (p1ccEt2 C (p1ccPB h1 q.2)) z).comp (p1bucI2 F (Sum.inl z))) ∧
    ∀ w : S2, p1bxPre (p1ccEt2 C (p1ccPB h1 q.2)) (Sum.inr w) = p1brcWC C q (Sum.inr w) ∧
      p1brcFC C q F (Sum.inr w) =
        (p1bxKM (p1ccEt2 C (p1ccPB h1 q.2)) w).comp (p1bucI2 F (Sum.inr w)) := by
  refine ⟨fun z hz => ?_, fun w => ?_⟩
  · obtain ⟨e1, e2⟩ := p1buc9_v2B h1 q.2 F hz
    obtain ⟨e3, e4⟩ := p1brc6_near_W ha (U := p1byU (ntKEta C q.2))
      (fun w => p1by_src_ghost _ (by decide) w) (p1bucL (ntKEta C q.2) F)
      (p1by_nr_ht (y := z) (by linarith))
    exact ⟨e1.trans e3.symm, e4.trans e2.symm⟩
  · obtain ⟨e1, e2⟩ := p1buc9_v2C q.2 F (p1ccEt2 C (p1ccPB h1 q.2))
      (fun w => p1ccUx_PB_inr h1 q.2 w) w
    exact ⟨e1, e2.symm⟩

variable (C)

/-- **The source interface near the second node for a corner chart** at `a₁ ≠ 0`. -/
theorem p1brc_in_C (As : SectionAtlas (E := E2) sphere3 ncMU) (C₀ : NTChart sphTree2 ntCentre2) (h01 : ∀ o, C₀.A.s0 o = 1) :
    ∃ In : ScOperator (ntFib C) (ntFib (p1brcCh C₀ C.hδ0 C.hmono C.hδ)),
      ∀ G : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0), (∀ q ∈ G, q.1.1 ∈ t4kΛ) →
      P1brcIn (V := ℂ × ℂ) (W := ntEuSc C) (X := chain3.X) (p1brcCh C₀ C.hδ0 C.hmono C.hδ)
        (p1csA2_isStdNeck C) (p1ccD2 C) (ntFib C)
        (fun F w => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) F w.1)
        (fun F => IsAntiOff jStd chain3.X ntCentre3.fold F) G (p1brcWC C) (p1brcFC C)
        (fun q => p1ccPB h1 q.2) In := by
  obtain ⟨T₁, hT₁⟩ := p1buc5_in2 C h1
  obtain ⟨T₂, hT₂⟩ := p1brc6_tr As (p1bucC2 C h1) C₀ (p1cc_s0A2 h1) h01
  refine ⟨T₂.comp T₁, fun G hG => ⟨fun q hq z hz => ?_, fun q hq w => ?_, fun F w hF hw => ?_⟩⟩
  · exact ((p1brc6_C_vals h1 (hG q hq) 0).1 z hz).1
  · exact ((p1brc6_C_vals h1 (hG q hq) 0).2 w).1
  have ha : IsAntiOff jStd sphTree2.X ntCentre2.fold (p1bucI2 F : Form E2 sphTree2.X) :=
    p1bvUf_anti (p1buc5_I2_anti hF)
  refine ⟨p1bvUf (p1bvQf (p1bucI2 F)), p1bvUf_anti (p1bvQf_anti ha), hT₂ _ _ ha (hT₁ F w hw),
    fun q hq => ⟨fun z hz => ?_, fun w => ?_⟩⟩
  · rw [p1brc6_UQ_inl _ hz]
    exact ((p1brc6_C_vals h1 (hG q hq) F).1 z hz).2
  · rw [p1brc6_UQ_inr]
    exact ((p1brc6_C_vals h1 (hG q hq) F).2 w).2

/-- The values of `p1bucI2 (p1bucO2 μ)` near `e₂`. -/
lemma p1brc6_IO (μ : Form E2 twoSpheres) {z : S2} (hz : 399 / 400 ≤ p1nsHt z) :
    p1bucI2 (p1bucO2 μ) (Sum.inl z) = μ (Sum.inl z) := by
  have hth : p1csTh1 z = 1 := p1csTh1_one (by linarith)
  have e : p1bucI2 (p1bucO2 μ) (Sum.inl z) = p1bvUf (p1bvQf μ) (Sum.inl z) := by
    change p1bu1Chi3 z • (p1bxFr z).comp
      (p1csTh1 z • p1byRot (p1byRot (zwM p1csTh1 (p1byL (p1bvQf μ)))) z) = _
    rw [p1byRot_rot, hth, one_smul]
    change p1bu1Chi3 z • (p1bxFr z).comp (p1csTh1 z • p1bvQf μ (Sum.inl z)) = _
    rw [hth, one_smul]; rfl
  rw [e, p1brc6_UQ_inl _ hz]

/-- **The target interface near the second node for a corner chart** at `a₁ ≠ 0`. -/
theorem p1brc_ou_C : ∃ Out : ScOperator (ntFib (p1bucC2 C h1)) (ntFib C),
    ∀ G : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0), (∀ q ∈ G, q.1.1 ∈ t4kΛ) →
      P1brcOu (V := ℂ × ℂ) (W := ntEuSc C) (X := chain3.X) (p1bucC2 C h1)
        (p1csA2_isStdNeck C) (p1ccD2 C) (ntFib C)
        (fun F w => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) F w.1)
        G (p1brcWC C) (p1brcFC C) (fun q => p1ccPB h1 q.2) Out := by
  obtain ⟨T, hT⟩ := p1buc5_out2 C h1
  refine ⟨T, fun G hG => ⟨fun q hq z hz => ?_, fun q hq w => ?_, fun μ w hw => ?_⟩⟩
  · exact ((p1brc6_C_vals h1 (hG q hq) 0).1 z hz).1
  · exact ((p1brc6_C_vals h1 (hG q hq) 0).2 w).1
  refine ⟨p1bucO2 μ, hT μ w hw, fun q hq => ⟨fun z hz => ?_, fun z hz => ?_, fun w => ?_⟩⟩
  · rw [← p1brc6_IO μ hz]
    exact ((p1brc6_C_vals h1 (hG q hq) (p1bucO2 μ)).1 z hz).2
  · refine p1brc6_Gf_zero (hG q hq) (fun y => ContinuousLinearMap.comp_zero _) ?_
    have e : p1bucO2 μ (NTSph.comp chain3.k 1 (gwIso_R z)) = 0 := by
      have e1 : p1bvQf μ (Sum.inl (gwIso_R (gwIso_R z))) = 0 := by
        rw [gwIso_R_R]
        change p1bu1Chi z • (p1bxTo z).comp (μ (Sum.inl z)) = 0
        rw [hz, ContinuousLinearMap.comp_zero, smul_zero]
      change (p1csTh1 (gwIso_R (gwIso_R z)) • p1bvQf μ (Sum.inl (gwIso_R (gwIso_R z)))).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R (gwIso_R z) : E2 →L[ℝ] E2) = 0
      rw [e1, smul_zero]
      exact ContinuousLinearMap.zero_comp _
    change (p1byLg _ _).comp (p1bucO2 μ (NTSph.comp chain3.k 1 (gwIso_R z))) = 0
    rw [e, ContinuousLinearMap.comp_zero]
  · exact ((p1brc6_C_vals h1 (hG q hq) (p1bucO2 μ)).2 w).2

end C

end GWMemoir
