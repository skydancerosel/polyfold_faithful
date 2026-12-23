import GWMemoir.P1Zb2
import GWMemoir.P1BunR16

/-!
# Families on the chosen tree charts, without the covering conditions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 (p. 72) and
Proposition 3.39 (p. 98), for families `P1GData2` of charts on the chosen tree charts.

The statements on families of small size (`GWMemoir.P1faSmall`) concern families which cover the
solutions.  To compare two families, auxiliary families with a few charts of each are used; these
need not cover.  Here the conditions on the radii are stated without covering conditions.

* `P1zbFam`: a family on the chosen tree charts with the radii of the bundle charts; `P1zbFam.NF`,
  `TF`, `CF`: the fits; `P1zbSz`, `P1zbFit`, `P1zbSmall`: sizes and small properties;
* **`p1zb_small_ok`**: the conditions of `GWMemoir.P1zfAdm`, except the one on `ε_N`, are small.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The families -/

/-- The bound of the radii of the ghost-bubble charts. -/
def p1zbRN : ℝ := min (ntIdxRad p1mob8CN ntNodeDiscs_centre2)
  (p1bzRad p1mob8CN p1mob9_hLN p1mob9_hs0N)

/-- The bound of the radii of the charts at `D₁₂₃`. -/
def p1zbRT : ℝ := min (ntIdxRad p1mob8CT ntNodeDiscs_centre2)
  (p1bzRad p1mob8CT p1mob9_hLT p1mob9_hs0T)

/-- The bound of the radii of the corner charts. -/
def p1zbRC : ℝ := min (ntIdxRad (p1gCC p1mob8CC p1mob8CT) ntNodeDiscs_centre3)
  (min (p1bwRad (p1gCC p1mob8CC p1mob8CT) ntNodeDiscs_centre3
    (ntCapBall_p1NLoc _ p1mob9_hLC _)) (p1bw12R7 (p1gCC p1mob8CC p1mob8CT)))

lemma p1zbRN_pos : 0 < p1zbRN := lt_min (ntIdxRad_pos _ _) (p1bzRad_pos _ _ _)
lemma p1zbRT_pos : 0 < p1zbRT := lt_min (ntIdxRad_pos _ _) (p1bzRad_pos _ _ _)
lemma p1zbRC_pos : 0 < p1zbRC :=
  lt_min (ntIdxRad_pos _ _) (lt_min (p1bwRad_pos _ _ _) (p1bw12R7_pos _))

lemma p1zb_hδ : p1mob8CT.δ = p1mob8CN.δ := by
  have h1 : p1mob8CT.δ = nodeWeights := p1nb_D123.choose_spec.2.2.2.2.1
  have h2 : p1mob8CN.δ = nodeWeights := p1gb10_chart.choose_spec.2.2.2.2.1
  rw [h1, h2]

lemma p1zb_hE : ntEu p1mob8CN = p1NEu (p1nb_isStdNeck p1mob8CN) p1mob8CN.δ p1mob8CN.h0
    p1mob8CN.hmono := p1gb10_chart.choose_spec.2.2.2.2.2.1

lemma p1zb_hmain : ∀ {e : Fin sphTree2.k → (sectionSc p1mob8CN.A p1mob8CN.δ p1mob8CN.h0
      p1mob8CN.hmono (ntPart_secDense p1mob8CN)) 0},
    (∀ j, e j ∈ (sectionSc p1mob8CN.A p1mob8CN.δ p1mob8CN.h0 p1mob8CN.hmono
      (ntPart_secDense p1mob8CN)).smooth) →
    NTFinMainOf p1mob8CN ntNodeDiscs_centre2 (ntFillG p1mob8CN ntNodeDiscs_centre2 e) 6 6 4 := by
  obtain ⟨F₀, hF₀⟩ := p1fa_exists_fit p1faOne
  have key : ∀ (C : NTChart sphTree2 ntCentre2), F₀.NF.C = C →
      ∀ {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
        (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
        NTFinMainOf C ntNodeDiscs_centre2 (ntFillG C ntNodeDiscs_centre2 e) 6 6 4 := by
    rintro _ rfl
    exact F₀.NF.hmain
  exact fun {e} he => key _ hF₀.CN he

lemma p1zb_hsT : p1mob8CT.s = 2 := by
  obtain ⟨F₀, hF₀⟩ := p1fa_exists_fit p1faOne
  have h := F₀.TF.hs
  rwa [hF₀.CT] at h

lemma p1zb_hsC : (p1gCC p1mob8CC p1mob8CT).s = 2 := by
  obtain ⟨F₀, hF₀⟩ := p1fa_exists_fit p1faOne
  have h := F₀.CF.hs
  change (p1gCC F₀.D.CC₀ F₀.D.CT).s = 2 at h
  rwa [hF₀.CT, hF₀.CC₀] at h

lemma p1zb_sig : ∃ e : p1mob8CC.s = 2, p1mob8CC.σ = ntSig3 ∘ Fin.cast e := by
  obtain ⟨F₀, hF₀⟩ := p1fa_exists_fit p1faOne
  have h := F₀.sig
  rwa [hF₀.CC₀] at h

/-- **A family of charts on the chosen tree charts** with the radii of the bundle charts. -/
structure P1zbFam extends P1zfPack where
  hN : ∀ s j, D.rN s j ≤ p1zbRN
  hT : ∀ j, D.rT j ≤ p1zbRT
  hC : ∀ s j, D.rC s j ≤ p1zbRC
  hΛ : ∀ j, ∀ κ ∈ D.ΛT j, ‖κ - D.κT j‖ < 1

namespace P1zbFam

variable (X : P1zbFam)

/-- The family with the chosen tree charts put in. -/
abbrev F : P1GData2 X.nN X.nT X.nC := X.E

/-- The fit of the ghost-bubble charts. -/
def NF : P1GBNFit X.F where
  C := p1mob8CN
  hA := rfl
  hδ := p1zb_hδ
  hs0 := p1mob9_hs0N
  hL := p1mob9_hLN
  hE := p1zb_hE
  hrR s j := (X.hN s j).trans (min_le_left _ _)
  hmain := @p1zb_hmain

/-- The fit of the charts at `D₁₂₃`. -/
theorem TF : P1GBTFit X.F where
  hL := p1mob9_hLT
  hs := p1zb_hsT
  hrT j := (X.hT j).trans (min_le_left _ _)
  hΛ := X.hΛ

/-- The fit of the corner charts. -/
theorem CF : P1GBCFit X.F where
  hs := p1zb_hsC
  hrC s j := (X.hC s j).trans (min_le_left _ _)

theorem hrN : ∀ s j, X.F.rN s j ≤ p1bzRadF X.NF := fun s j =>
  (X.hN s j).trans (min_le_right _ _)

theorem hrT : ∀ j, X.F.rT j ≤ p1bwTRad X.TF := fun j => (X.hT j).trans (min_le_right _ _)

theorem hrC : ∀ s j, X.F.rC s j ≤ p1bw12Rad X.F := fun s j => (X.hC s j).trans (min_le_right _ _)

theorem sig : ∃ e : X.F.CC₀.s = 2, X.F.CC₀.σ = ntSig3 ∘ Fin.cast e := p1zb_sig

end P1zbFam

/-! ## 2. Sizes -/

/-- **Positive functions of the centres** that bound the radii. -/
structure P1zbSz where
  N : p1Conf3 → ℝ
  T : p1Conf3 → ℝ
  C : p1Conf3 → ℝ
  hN : ∀ c, 0 < N c
  hT : ∀ c, 0 < T c
  hC : ∀ c, 0 < C c

/-- The sizes `1`. -/
def p1zbOne : P1zbSz := ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => one_pos, fun _ => one_pos,
  fun _ => one_pos⟩

/-- **The radii of the family lie below `σ` at the centres.** -/
structure P1zbFit (σ : P1zbSz) (X : P1zfPack) : Prop where
  rN : ∀ s j, X.D.rN s j ≤ σ.N (X.D.cN s j)
  rT : ∀ j, X.D.rT j ≤ σ.T (X.D.cT j)
  rC : ∀ s j, X.D.rC s j ≤ σ.C (X.D.κC s j)

/-- **Small properties of families**, covering or not. -/
def P1zbSmall (P : P1zbFam → Prop) : Prop :=
  ∃ σ : P1zbSz, ∀ X : P1zbFam, P1zbFit σ X.toP1zfPack → P X

theorem P1zbSmall.mono {P Q : P1zbFam → Prop} (h : P1zbSmall P) (H : ∀ F, P F → Q F) :
    P1zbSmall Q := by
  obtain ⟨ρ, hρ⟩ := h
  exact ⟨ρ, fun F hF => H F (hρ F hF)⟩

theorem P1zbSmall.and {P Q : P1zbFam → Prop} (h : P1zbSmall P) (h' : P1zbSmall Q) :
    P1zbSmall fun F => P F ∧ Q F := by
  obtain ⟨ρ, hρ⟩ := h
  obtain ⟨ρ', hρ'⟩ := h'
  exact ⟨⟨fun c => min (ρ.N c) (ρ'.N c), fun c => min (ρ.T c) (ρ'.T c),
    fun c => min (ρ.C c) (ρ'.C c), fun c => lt_min (ρ.hN c) (ρ'.hN c),
    fun c => lt_min (ρ.hT c) (ρ'.hT c), fun c => lt_min (ρ.hC c) (ρ'.hC c)⟩,
    fun F hF => ⟨hρ F ⟨fun s j => (hF.rN s j).trans (min_le_left _ _),
      fun j => (hF.rT j).trans (min_le_left _ _), fun s j => (hF.rC s j).trans (min_le_left _ _)⟩,
      hρ' F ⟨fun s j => (hF.rN s j).trans (min_le_right _ _),
      fun j => (hF.rT j).trans (min_le_right _ _), fun s j => (hF.rC s j).trans (min_le_right _ _)⟩⟩⟩

/-! ## 3. The conditions of the comparison of the spaces -/

/-- The conditions of `GWMemoir.P1zfAdm` except the one on `ε_N`. -/
structure P1zbOK (ρ : P1zfRho) (X : P1zbFam) : Prop where
  ok : P1zfOK ρ X.F
  charts : P1zfCharts X.F
  cls : ∀ i q, (p1zfo X.F i q).dom.arithGenus = 0 ∧ P1soClass (p1zfo X.F i q).dom (p1zfo X.F i q).u

/-- The condition on `ε_N`. -/
def P1zbMid (X : P1zbFam) : Prop :=
  ∀ s j, X.F.εN < dist (p1Pt (X.F.cN s j) 1) (p1Pt (X.F.cN s j) 0)

lemma P1zbOK.adm {ρ : P1zfRho} {X : P1zbFam} (h : P1zbOK ρ X) (hm : P1zbMid X) : P1zfAdm ρ X.E :=
  ⟨h.ok, h.charts, hm, h.cls⟩

theorem p1zb_small_charts : P1zbSmall fun X => P1zfCharts X.F := by
  have h1N' := p1mob9_h1N
  have hT1' := p1mob9_hT1
  obtain ⟨r₃, hr₃, hY₃⟩ := p1g18_exists_rad p1mob9_hA p1mob8CT.δ p1mob8CT.h0
    p1mob8CT.hmono p1mob9_hDN h1N'
  obtain ⟨r₄, hr₄, hR₄⟩ := p1g39_exists_rad0 (p1nb_isStdNeck p1mob8CT) p1mob8CT.δ p1mob8CT.h0
    p1mob8CT.hmono (p1nb_dense p1mob8CT) hT1'
  obtain ⟨r₅, hr₅, hR₅⟩ := p1g39_exists_rad1 (p1nb_isStdNeck p1mob8CT) p1mob8CT.δ p1mob8CT.h0
    p1mob8CT.hmono (p1nb_dense p1mob8CT) hT1'
  obtain ⟨r₆, hr₆, hC₀, hC₁⟩ := p1g59_exists_radC
  refine ⟨⟨fun _ => r₃, fun _ => min r₄ r₅, fun _ => r₆, fun _ => hr₃, fun _ => lt_min hr₄ hr₅,
    fun _ => hr₆⟩, fun X hF => ?_⟩
  rintro (_ | ⟨s, j⟩ | j | ⟨s, j⟩) q hg
  · exact p1zf_sm_chartAt_D X.F q
  · obtain ⟨C, R, z, -, hz⟩ := p1g8_N_rep (hβ := isCutoff_stdCutoff) s (X.F.hRN s j) q.down hg
      X.F.δs X.F.h0s X.F.hmonos
    exact p1g34_chartAt_N X.F s j (p1g47_rad18 hY₃ X.F.CT X.F.A X.F.hA X.F.hDN rfl rfl _
      (hF.rN s j)) q ⟨C, R, z, hz⟩
  · obtain ⟨C, R, z, -, hz⟩ := p1g8_T_rep (p1tuLam (X.F.hΛT j) (p1t1In q.down)) (X.F.hRT j)
      (p1off2Pt X.F.CT X.F.hle isCutoff_stdCutoff q.down) hg X.F.δs X.F.h0s X.F.hmonos
    exact p1g46_chartAt_T X.F j (hR₄.mono ((hF.rT j).trans (min_le_left _ _)))
      (hR₅.mono ((hF.rT j).trans (min_le_right _ _))) q ⟨C, R, z, hz⟩
  · obtain ⟨C, R, z, -, hz⟩ := p1g8_C_rep (X.F.hRC s j) isCutoff_stdCutoff (p1cdTau s)
      (p1cuPt q.down) hg.1 hg.2 X.F.δs X.F.h0s X.F.hmonos
    exact p1g58_chartAt_C X.F X.sig s j (hC₀.mono (hF.rC s j)) (hC₁.mono (hF.rC s j)) q
      ⟨C, R, z, hz⟩

theorem p1zb_small_near : P1zbSmall fun X => ∀ i, ∀ α ∈ p1g2Ob X.F i, P1zfNear α := by
  obtain ⟨r₁, hr₁, H₁⟩ := p1zf_near_N p1mob9_hA p1mob8CT.δ p1mob8CT.h0
    p1mob8CT.hmono p1mob9_hDN
  obtain ⟨r₂, hr₂, H₂⟩ := p1zf_near_T (p1nb_isStdNeck p1mob8CT) p1mob8CT.δ p1mob8CT.h0
    p1mob8CT.hmono (p1nb_dense p1mob8CT)
  obtain ⟨r₃, hr₃, H₃⟩ := p1zf_near_C (p1gCC p1mob8CC p1mob8CT)
  refine ⟨⟨fun _ => r₁, fun _ => r₂, fun _ => r₃, fun _ => hr₁, fun _ => hr₂, fun _ => hr₃⟩,
    fun X hF => ?_⟩
  rintro (_ | ⟨s, j⟩ | j | ⟨s, j⟩) α ⟨z, rfl⟩
  · exact p1zf_near_sm X.F.hAs X.F.δs X.F.h0s X.F.hmonos _ _ _ _
  · exact H₁ s (X.F.hRN s j) z.down ((p1to_lt z.down).trans_le (hF.rN s j))
  · exact H₂ (p1tuLam (X.F.hΛT j) (p1t1In z.down)) (X.F.hRT j)
      (p1off2Pt X.F.CT X.F.hle isCutoff_stdCutoff z.down)
      ((p1to_lt (p1off2Pt X.F.CT X.F.hle isCutoff_stdCutoff z.down)).trans_le (hF.rT j))
  · exact H₃ (X.F.hRC s j) isCutoff_stdCutoff (p1cuPt z.down) (p1cdTau s)
      ((p1co_lt (p1cuPt z.down)).trans_le (hF.rC s j))

/-- **There is one system of radius functions** for all families of small size. -/
theorem p1zb_small_ok : ∃ ρ : P1zfRho, P1zbSmall (P1zbOK ρ) := by
  obtain ⟨N₁, hN₁, H₁⟩ := p1ng1_exists_rhoN
  obtain ⟨T₁, hT₁, H₂⟩ := p1tt_exists_rhoT
  obtain ⟨T₂, C₂, hT₂, hC₂, H₃⟩ := p1tc1_exists_rho
  obtain ⟨N₃, C₃, hN₃, hC₃, H₄⟩ := p1nc1_exists_rho
  obtain ⟨C₄, hC₄, H₅⟩ := p1cc_exists_rhoC
  have h : P1zbSmall fun X => P1zfOK ⟨N₁, T₁, T₂, C₂, N₃, C₃, C₄⟩ X.F := by
    refine ⟨⟨fun c => min (N₁ c) (N₃ c), fun c => min (T₁ c) (T₂ c),
      fun c => min (C₂ c) (min (C₃ c) (C₄ c)), fun c => lt_min (hN₁ c) (hN₃ c),
      fun c => lt_min (hT₁ c) (hT₂ c), fun c => lt_min (hC₂ c) (lt_min (hC₃ c) (hC₄ c))⟩,
      fun F hF => ?_⟩
    exact ⟨H₁ F.F F.NF rfl rfl, H₂ F.F rfl, H₃ F.F rfl rfl, H₄ F.F F.NF rfl rfl rfl,
      H₅ F.F rfl rfl,
      fun s j => (hF.rN s j).trans (min_le_left _ _),
      fun s j => (hF.rN s j).trans (min_le_right _ _),
      fun j => (hF.rT j).trans (min_le_left _ _),
      fun j => (hF.rT j).trans (min_le_right _ _),
      fun s j => (hF.rC s j).trans (min_le_left _ _),
      fun s j => (hF.rC s j).trans ((min_le_right _ _).trans (min_le_left _ _)),
      fun s j => (hF.rC s j).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  exact ⟨_, (h.and (p1zb_small_charts.and p1zb_small_near)).mono fun F H =>
    ⟨H.1, H.2.1, fun i q => (H.2.2 i _ ((p1g2Unif F.F i).obj q).2).genus_class
      F.F.CT.hδ0 (F.F.CT.hδ 0).le⟩⟩

end GWMemoir
