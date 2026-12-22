import GWMemoir.P1BunWa5
import GWMemoir.P1BunWa9
import GWMemoir.P1BunX27
import GWMemoir.P1TCa17

/-!
# The fibre maps between the charts at `D₁₂₃`, the corner charts and the one-node normal form

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §3.1 (pp. 63–70) and Lemma 3.17 (pp. 72–74).

* `P1bwtRadD`, **`p1bwt_exists_radD`**: two radii below which the fibre maps of
  `GWMemoir.p1bwt_exists_core` exist for the pairs (`T`, `C`), (`C`, `T`), (`C`, `C`), on the
  chosen charts;
* **`p1bwt_srcC`**: near a point with `a₂ ≠ 0` the gluing of fibre vectors at `B ∼ C` is an
  sc-smooth family of maps from the fibre of the corner chart to the fibre of the tree chart,
  which takes representatives to representatives in the one-node normal form;
* **`p1bwt_tgtC`**: the same for the splitting at `B ∼ C`, in the other direction;
* `p1bwt_x_smooth`: the glued section of a corner chart is sc-smooth in the point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The radii -/

section Rad

variable (CT : NTChart sphTree2 ntCentre2) (C₀ : NTChart chain3 ntCentre3)
  (hC1 : ∀ j, (p1gCC C₀ CT).A.s0 j = 1)

/-- **The radii of the fibre maps**: below `r` (charts at `D₁₂₃`) and `r'` (corner charts) the
sections are small enough for the fibre maps along the lifts. -/
def P1bwtRadD (r r' : ℝ) : Prop :=
  ∃ ε > 0,
    P1bwtCore CT (p1nb_isStdNeck CT) (p1nb_dense CT) (p1csA1_isStdNeck (p1gCC C₀ CT))
      (p1ccD1 (p1gCC C₀ CT)) (p1csA1_glueCharts (p1gCC C₀ CT))
      (p1n_sigDisc_of_one (p1csA1_isStdNeck (p1gCC C₀ CT)) (p1cc_s0A1 hC1)) ε ∧
    P1bwtCore CT (p1csA1_isStdNeck (p1gCC C₀ CT)) (p1ccD1 (p1gCC C₀ CT)) (p1nb_isStdNeck CT)
      (p1nb_dense CT) (p1nb_glueCharts CT) (p1nb_sigDisc CT) ε ∧
    P1bwtCore CT (p1csA1_isStdNeck (p1gCC C₀ CT)) (p1ccD1 (p1gCC C₀ CT))
      (p1csA1_isStdNeck (p1gCC C₀ CT)) (p1ccD1 (p1gCC C₀ CT)) (p1csA1_glueCharts (p1gCC C₀ CT))
      (p1n_sigDisc_of_one (p1csA1_isStdNeck (p1gCC C₀ CT)) (p1cc_s0A1 hC1)) ε ∧
    (∀ x : (p1NEuSc (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT)) 0, ‖x‖ < r →
      P1bwtC0 (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) x ε ∧
        P1bwtNk (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) x (1 / 8)) ∧
    ∀ (ξ : (ntEuSc (p1gCC C₀ CT)) 0) (a : ℂ) (v : (p1ccE1 (p1gCC C₀ CT)) 0), ‖ξ‖ < r' →
      p1ccEt1 (p1gCC C₀ CT) v = p1tcGs a (ntocEta (p1gCC C₀ CT) ξ) →
      P1bwtC0 (p1csA1_isStdNeck (p1gCC C₀ CT)) CT.δ CT.h0 CT.hmono (p1ccD1 (p1gCC C₀ CT)) v ε ∧
        P1bwtNk (p1csA1_isStdNeck (p1gCC C₀ CT)) CT.δ CT.h0 CT.hmono (p1ccD1 (p1gCC C₀ CT)) v
          (1 / 8)

variable {CT C₀}

lemma P1bwtCore.mono {A B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    {hA : IsStdNeck A} {hD : P1NDense hA CT.δ CT.h0 CT.hmono} {hB : IsStdNeck B}
    {hDB : P1NDense hB CT.δ CT.h0 CT.hmono} {hGC : GlueCharts B} {hσD : P1NSigDisc B} {ε ε' : ℝ}
    (H : P1bwtCore CT hA hD hB hDB hGC hσD ε') (h : ε ≤ ε') :
    P1bwtCore CT hA hD hB hDB hGC hσD ε := by
  intro V _ _ _ W m c c' N₂ a x w s₀ x₀' e f K₀ V₁ P K X L ha hx ha0 h1 h2 h3
  exact H L ha hx ha0 (h1.mono hA hD h) h2 (h3.mono hB hDB h)

/-- **The radii exist.** -/
theorem p1bwt_exists_radD₀ (hCT : ∀ o, CT.A.s0 o = 1) (hL : CT.L = p1NLoc)
    (hT1 : ∀ j, (ntA2 CT).s0 j = 1) (hδ : ∀ m, CT.δ m < 2 * Real.pi)
    (hσ : ∃ e : (p1gCC C₀ CT).s = 2, (p1gCC C₀ CT).σ = ntSig3 ∘ Fin.cast e)
    {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) :
    ∃ r > 0, ∃ r' > 0, P1bwtRadD CT C₀ hC1 r r' := by
  have hs := p1cc_s0A1 hC1
  have hG := p1csA1_glueCharts (p1gCC C₀ CT)
  obtain ⟨ε₁, hε₁, H₁⟩ := p1bwt_exists_core CT (p1nb_isStdNeck CT) (p1nb_dense CT)
    (p1csA1_isStdNeck (p1gCC C₀ CT)) (p1ccD1 (p1gCC C₀ CT)) hG
    (p1n_sigDisc_of_one (p1csA1_isStdNeck (p1gCC C₀ CT)) hs) hCT hL hAs (p1nb_glueCharts CT) hT1
    hs hδ
  obtain ⟨ε₂, hε₂, H₂⟩ := p1bwt_exists_core CT (p1csA1_isStdNeck (p1gCC C₀ CT))
    (p1ccD1 (p1gCC C₀ CT)) (p1nb_isStdNeck CT) (p1nb_dense CT) (p1nb_glueCharts CT)
    (p1nb_sigDisc CT) hCT hL hAs hG hs hT1 hδ
  obtain ⟨ε₃, hε₃, H₃⟩ := p1bwt_exists_core CT (p1csA1_isStdNeck (p1gCC C₀ CT))
    (p1ccD1 (p1gCC C₀ CT)) (p1csA1_isStdNeck (p1gCC C₀ CT)) (p1ccD1 (p1gCC C₀ CT)) hG
    (p1n_sigDisc_of_one (p1csA1_isStdNeck (p1gCC C₀ CT)) hs) hCT hL hAs hG hs hs hδ
  have hε : 0 < min ε₁ (min ε₂ ε₃) := lt_min hε₁ (lt_min hε₂ hε₃)
  obtain ⟨r₁, hr₁, h₁⟩ := p1bwt_C0_of_norm (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT)
    hε
  obtain ⟨r₂, hr₂, h₂⟩ := p1bwt_exists_neck (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono
    (p1nb_dense CT) (fun j => (hT1 j).ge) (ε := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨r', hr', h'⟩ := p1bwt_small_Gs (p1gCC C₀ CT) hσ hC1 hε
  exact ⟨min r₁ r₂, lt_min hr₁ hr₂, r', hr', _, hε, H₁.mono (min_le_left _ _),
    H₂.mono ((min_le_right _ _).trans (min_le_left _ _)),
    H₃.mono ((min_le_right _ _).trans (min_le_right _ _)),
    fun x hx => ⟨h₁ x (hx.trans_le (min_le_left _ _)), h₂ x (hx.trans_le (min_le_right _ _))⟩, h'⟩

/-- **One pair of radii for all families on the charts `p1mob8CT`, `p1mob8CC`.** -/
theorem p1bwt_exists_radD : ∃ r > 0, ∃ r' > 0, ∀ {nN nT nC : ℕ} (D : P1GData2 nN nT nC),
    D.CT = p1mob8CT → D.CC₀ = p1mob8CC →
      (∀ o, D.CT.A.s0 o = 1) ∧ P1bwtRadD D.CT D.CC₀ D.hC1 r r' := by
  obtain ⟨hs1, hL, -, -, -, hσ, -⟩ := p1corner_exists_chart.choose_spec
  have hδ : p1mob8CT.δ = nodeWeights := p1nb_D123.choose_spec.2.2.2.2.1
  have hδ2 : ∀ m, p1mob8CT.δ m < 2 * Real.pi := by rw [hδ]; exact nodeWeights_spec.2.2
  obtain ⟨F₀, hF₀⟩ := p1fa_exists_fit p1faOne
  have hC1 : ∀ j, (p1gCC p1mob8CC p1mob8CT).A.s0 j = 1 := hs1
  have hσ' : ∃ e : (p1gCC p1mob8CC p1mob8CT).s = 2,
      (p1gCC p1mob8CC p1mob8CT).σ = ntSig3 ∘ Fin.cast e := hσ
  obtain ⟨r, hr, r', hr', H⟩ := p1bwt_exists_radD₀ (C₀ := p1mob8CC) hC1 p1mob9_hs0T p1mob9_hLT
    p1nb_D123.choose_spec.1 hδ2 hσ' F₀.D.hAs
  refine ⟨r, hr, r', hr', fun {nN nT nC} D h h' => ?_⟩
  have key : ∀ (CT : NTChart sphTree2 ntCentre2) (C₀ : NTChart chain3 ntCentre3),
      CT = p1mob8CT → C₀ = p1mob8CC → ∀ hC : ∀ j, (p1gCC C₀ CT).A.s0 j = 1,
        (∀ o, CT.A.s0 o = 1) ∧ P1bwtRadD CT C₀ hC r r' := by
    rintro _ _ rfl rfl _
    exact ⟨p1mob9_hs0T, H⟩
  exact key _ _ h h' _

end Rad

/-! ## 2. The glued section of a corner chart -/

section Sec

variable (C : NTChart chain3 ntCentre3)

/-- The two descriptions of the glued section agree. -/
theorem p1bwt_eta_Gs (a₂ : ℂ) (ξ : (ntEuSc C) 0) :
    p1bvcEta a₂ (ntKEta C ξ) = p1tcGs a₂ (ntocEta C ξ) := by
  funext y
  rcases y with y | y
  · rfl
  · have h1 := p1bvc_pre_inr (ntKEta C ξ) a₂ y
    have h2 := p1tc1_pre_Gs (C := C) a₂ ξ (Sum.inr y)
    have he : ∀ b : E2, φp (p1NLoc.ex (⟨pt 2, b⟩ : TangentBundle 𝓘(ℝ, E2) S2)) =
        φp (pt 2) + b := fun b => by
      rw [(p1by_add_ghost b).2, p1by_tcc_self]
      exact (φp).right_inv (by rw [S2_target]; exact mem_univ _)
    have h3 : p1NLoc.ex (⟨pt 2, (p1bvcEta a₂ (ntKEta C ξ) (Sum.inr y) : E2)⟩ :
        TangentBundle 𝓘(ℝ, E2) S2) =
        p1NLoc.ex ⟨pt 2, (p1tcGs a₂ (ntocEta C ξ) (Sum.inr y) : E2)⟩ := h1.trans h2.symm
    have h4 := congrArg φp h3
    rw [he, he] at h4
    exact add_left_cancel h4

/-- A point of `E_{u₀}` is determined by its section. -/
lemma p1bwt_eta_inj {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    (hA : IsStdNeck A) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    (hD : P1NDense hA δ h0 hmono) {x x' : (p1NEuSc hA δ h0 hmono hD) 0}
    (h : p1NEta hA δ h0 hmono hD x = p1NEta hA δ h0 hmono hD x') : x = x' := by
  have h1 := (p1NEta_spec hA δ h0 hmono hD x).2.2.1
  have h2 := (p1NEta_spec hA δ h0 hmono hD x').2.2.1
  rw [h] at h1
  exact Subtype.ext (secRep_unique (A := p1NAtlas A hA) h1 h2)

variable {C} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) (hs1 : ∀ j, C.A.s0 j = 1)

include hσ hs1 in
/-- **The glued section is sc-smooth in the point.** -/
theorem p1bwt_x_smooth {R' : p1Conf3 → ℝ} (hR : P1tcRadC C R') (c : p1Conf3)
    {V : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0)} (hV : IsOpen V)
    {q₀ : (parDom (ℂ × ℂ) (ntEuSc C)) 0} (hq₀ : q₀ ∈ V) (h₂ : q₀.1.2 ∈ t4kΛ)
    (hq : ‖q₀.2‖ < R' c) {x : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → (p1ccE1 C) 0}
    (hx : ∀ q ∈ V, p1ccEt1 C (x q) = p1tcGs q.1.2 (ntocEta C q.2)) :
    ∃ V' : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0), IsOpen V' ∧ q₀ ∈ V' ∧ V' ⊆ V ∧
      IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ScBanach.const ℂ) V' (fun q => q.1.1) ∧
      IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := p1ccE1 C) V' x := by
  obtain ⟨Us, x₁, hUo, hUq, ha, hx₁, -, HU⟩ :=
    p1tc1_src_C C hσ hs1 (Equiv.refl _) c (hR.2 c) h₂ hq
  have ho := hUo.inter hV
  have hd := p1nsi_isScDomain ho
  refine ⟨Us ∩ V, ho, ⟨hUq, hq₀⟩, inter_subset_right, ha.of_subset hd inter_subset_left, ?_⟩
  refine IsScSmooth.congr hd (fun q hq => ?_) (hx₁.of_subset hd inter_subset_left)
  exact p1bwt_eta_inj _ _ (((HU q hq.1).2.2).trans (hx q hq.2).symm)

end Sec

/-! ## 3. The corner charts as sources and as targets -/

section C

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D) (hCT : ∀ o, D.CT.A.s0 o = 1)

local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)

set_option hygiene false in
local notation "RC" => p1bz13At (NF := NF) (TF := TF) CF In h322 hrN hrT hrC (p1byCor CF In h322 hrC)

/-- The one-node section of a point of `C_{s,j}`. -/
abbrev p1bwtEC (D : P1GData2 nN nT nC) (q : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0) :
    Section E2 twoSpheres := p1tcGs q.1.2 (ntocEta D.CC q.2)

include hCT in
/-- **The corner chart as a source.** -/
theorem p1bwt_srcC {q₀ : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0} (h₂ : q₀.1.2 ∈ t4kΛ) :
    ∃ (G : Set ((parDom (ℂ × ℂ) (ntEuSc D.CC)) 0))
      (R : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0 → (ntFib D.CC) 0 →L[ℝ] (ntFib D.CT) 0),
      IsOpen G ∧ q₀ ∈ G ∧
      P1BvFib (V := ℂ × ℂ) (W := ntEuSc D.CC) (X := ntFib D.CC) (Y := ntFib D.CT) G R ∧
      ∀ (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O), x.down.1 ∈ G →
        ∀ (v : (p1bcCB CF In h322 s j).rep.L x) (ζ : Form E2 (p1bz7Ob D (.C s j) x).dom),
          (RC (.C s j) x).Rep v ζ →
          P1bwtOut D.CT (D.κC s j) x.down.1.1.1 (p1bwtEC D x.down.1)
            (p1tcMC (p1cdTau s) (nodeSa_c x.down.1.1.2)) (p1bz7Ob D (.C s j) x)
            (R x.down.1 v.1.down) ζ := by
  obtain ⟨B, hBo, hB₀, hBΛ, T, hT, HT⟩ := p1bwt_exists_dnFam D.CC₀ D.CT D.As D.hC1 hCT h₂
  have hG : IsOpen {q : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0 | q.1 ∈ B} :=
    hBo.preimage continuous_fst
  refine ⟨{q | q.1 ∈ B}, fun q => T q.1 0, hG, hB₀, P1BvFib.fam hG hBo hT fun u hu => hu,
    fun s j x hx v ζ hv => ?_⟩
  have h := p1bwt_C_out CF In h322 hrC hrN hrT (hBΛ _ hx) hv
    (U := (T x.down.1.1 0 v.1.down : (ntFib D.CT) 0)) fun F hF hr => HT _ hx F _ hF hr
  rwa [p1bwt_eta_Gs] at h

include hCT in
/-- **The corner chart as a target.** -/
theorem p1bwt_tgtC {q₀ : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0} (h₂ : q₀.1.2 ∈ t4kΛ)
    (hr₀ : ‖q₀.1‖ < (ΦC).r) :
    ∃ (G : Set ((parDom (ℂ × ℂ) (ntEuSc D.CC)) 0))
      (E : (parDom (ℂ × ℂ) (ntEuSc D.CC)) 0 → (ntFib D.CT) 0 →L[ℝ] (ntFib D.CC) 0),
      IsOpen G ∧ q₀ ∈ G ∧
      P1BvFib (V := ℂ × ℂ) (W := ntEuSc D.CC) (X := ntFib D.CT) (Y := ntFib D.CC) G E ∧
      (∀ q ∈ G, ∀ u, (ΦC).P q.1 0 (E q u) = E q u) ∧
      ∀ (s : Fin 3) (j : Fin nC) (x : (p1gbΨ D In h322 (.C s j)).O), x.down.1 ∈ G →
        ∀ (v : (p1bcCB CF In h322 s j).rep.L x) (ζ : Form E2 (p1bz7Ob D (.C s j) x).dom)
          (u : (ntFib D.CT) 0), (v.1.down : (ntFib D.CC) 0) = E x.down.1 u →
          P1bwtInt D.CT (D.κC s j) x.down.1.1.1 (p1bwtEC D x.down.1)
            (p1tcMC (p1cdTau s) (nodeSa_c x.down.1.1.2)) (p1bz7Ob D (.C s j) x) u ζ →
          (RC (.C s j) x).Rep v ζ := by
  obtain ⟨B, hBo, hB₀, hBΛ, T, hT, HT⟩ := p1bwt_exists_upFam D.CC₀ D.CT D.As D.hC1 hCT h₂
  set G : Set ((parDom (ℂ × ℂ) (ntEuSc D.CC)) 0) := {q | q.1 ∈ B ∧ ‖q.1‖ < (ΦC).r} with hGdef
  have hG : IsOpen G := (hBo.preimage continuous_fst).inter
    (isOpen_lt continuous_fst.norm continuous_const)
  have hP := p1by_fib_P (V' := ℂ × ℂ) (W := ntEuSc D.CC) (ΦC) hG (b := fun q => q.1)
    (((ScBanach.const (ℂ × ℂ)).prodFstOp (ntEuSc D.CC)).isScSmooth (p1nsi_isScDomain hG))
    fun q hq => hq.2
  refine ⟨G, fun q => (((ΦC).P q.1 0 : (ntFib D.CC) 0 →L[ℝ] (ntFib D.CC) 0)).comp (T q.1 0), hG,
    ⟨hB₀, hr₀⟩, P1BvFib.comp hG hP (P1BvFib.fam hG hBo hT fun u hu => hu.1),
    fun q hq u => (ΦC).idem q.1 hq.2 _, fun s j x hx v ζ u hv hI => ?_⟩
  refine p1bwt_C_int CF In h322 hrC hrN hrT (hBΛ _ hx.1) (U := u)
    (V' := (T x.down.1.1 0 u : (ntFib D.CC) 0)) (fun ν hν hr => HT _ hx.1 ν _ hν hr) hv ?_
  rwa [p1bwt_eta_Gs]

end C

end GWMemoir
