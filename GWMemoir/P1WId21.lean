import GWMemoir.P1WId20

/-!
# The fibres over the points of the corner charts with one gluing parameter `0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2, §2.4 and Section 4.

At the points `(a₁, 0)` and `(0, a₂)` of a corner chart the domain is a pair of spheres with one
node, and the fibre is the splicing core `{v | ρ_a v = v}`.

* `p1wi_class_Q`: the class of the memoir on a surface with components, read at the points of `S²`;
* **`p1wi_at_glu`**: a realisation given by a gluing `Q : P1byGl` whose two maps `H`, `B` keep the
  class `(2, δ₀)` is a linear bijection of `{v | ρ_a v = v}` onto the forms of class `(2, δ₀)`;
* **`p1wi_H10`**, **`p1wi_B10`**, **`p1wi_H01`**, **`p1wi_B01`**: the gluings of types `10` and `01`
  and their inverses keep the class `(2, δ₀)`;
* **`p1wi_at_C10`**, **`p1wi_at_C01`**: the fibres over `(a₁, 0)` and `(0, a₂)` are the forms of
  class `(2, δ₀)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff stdCutoff glLength glTwist)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The class at the points of the components -/

section ClassQ

variable {m : ℕ} {X : NodalSurface m} {ι : Type} {c : ι → S2 → X.S} (hC : P1WiComps c)
  (hJ : ∀ w z, X.j.J (c w z) = jStdMap z) {u : X.S → S2} {δ : ℝ} {ξ : Form E2 X}

include hC hJ in
theorem p1wi_class_Q (hB : P1WiBase c u) (hδ : 0 ≤ δ) : P1WiClass X u δ ξ ↔
    (∀ w z, c w z ∉ X.nodalPts →
      (jStdMap (u (c w z))).comp (ξ (c w z)) = -((ξ (c w z)).comp (jStdMap z))) ∧
    ∀ w z, P1WiQ (c w z ∈ X.nodalPts) δ (u ∘ c w) (fun y => ξ (c w y)) z := by
  rw [p1wi_class_iff hC hJ hB hδ]
  constructor
  · rintro ⟨h, h0⟩
    exact ⟨h.anti, fun w z => ⟨fun hn => ⟨h.node w z hn, h0 _ hn⟩, fun hn => h.reg w z hn⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun w z hz => (h2 w z).2 hz, fun w z hz => ((h2 w z).1 hz).1⟩, fun x hx => ?_⟩
    obtain ⟨w, z, rfl⟩ := hC.surj x
    exact ((h2 w z).1 hx).2

lemma P1WiBase.vq (hB : P1WiBase c u) (w : ι) (z : S2) :
    P1WiVQ (c w z ∈ X.nodalPts) (u ∘ c w) z :=
  ⟨fun hn ψ hψ hs h0 => hB.node w z hn ψ hψ hs h0, fun hn => hB.reg w z hn⟩

lemma P1WiTrs.lq {v : X.S → S2} {L : X.S → E2 →L[ℝ] E2} (hL : P1WiTrs c u v L) (w : ι) (z : S2) :
    P1WiLQ (c w z ∈ X.nodalPts) (u ∘ c w) (v ∘ c w) (fun y => L (c w y)) z :=
  ⟨fun hn => hL.node w z hn, fun hn => hL.reg w z hn⟩

end ClassQ

/-! ## 2. Realisations given by a gluing -/

section Glu

variable {C : NTChart chain3 ntCentre3}

local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- **The realisation given by a gluing whose maps keep the class `(2, δ₀)`** is a linear
bijection onto the forms of class `(2, δ₀)`. -/
theorem p1wi_at_glu {a : Fin chain3.k → ℂ} {m : ℕ} {X : NodalSurface m} {G : X.S → S2}
    {ι : Type} {c : ι → S2 → X.S} (hC : P1WiComps c) (hJ : ∀ w z, X.j.J (c w z) = jStdMap z)
    (hB : P1WiBase c G) (h1 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C) (hh : ∀ j, ‖a j‖ < 1 / 2)
    {s : (ntFib C) 0} (Q : P1byGl C a X G s)
    (hQH : ∀ F, P1WiClass chain3.X ntCentre3.fold (C.δ 0) F → P1WiClass X G (C.δ 0) (Q.H F))
    (hQB : ∀ g, P1WiClass X G (C.δ 0) g → P1WiClass chain3.X ntCentre3.fold (C.δ 0) (Q.B g))
    (hQa : ∀ g g', Q.B (g + g') = Q.B g + Q.B g') (hQs : ∀ (r : ℝ) g, Q.B (r • g) = r • Q.B g)
    (N : HolAutS2) {L : Type 1} [AddCommGroup L] [Module ℝ L] (rd : L →ₗ[ℝ] (ntFib C) 0)
    (hfix : ∀ v, p1b3Rho C a 0 (rd v) = rd v)
    (hrd : ∀ w, p1b3Rho C a 0 w = w → ∃ v, rd v = w) {Rep : L → Form E2 X → Prop}
    (hRep : ∀ v ζ, Rep v ζ ↔
      (∀ y : X.S, (jStd.J (N.φ (G y))).comp (ζ y) = -((ζ y).comp (X.j.J y))) ∧
        repC (Q.B (p1byDi N G ζ)) (rd v).1) :
    P1WiAt X (N.φ ∘ G) (C.δ 0) Rep := by
  have hBN : P1WiBase c (N.φ ∘ G) := hB.map N.smooth_φ
  have hK := p1wiComps_comp chain3.k
  have hKJ : ∀ w z, chain3.X.j.J (NTSph.comp chain3.k w z) = jStdMap z := NTSph.ntJ_comp chain3.k
  have hF := p1wi_base_fold (c := ntCentre3)
  have hA := p1wi_atl_tree C
  have hT := p1wi_trs_d N hB
  have hd : ∀ y, (N.d (G y)).comp
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ (N.φ (G y)) : E2 →L[ℝ] E2) = ContinuousLinearMap.id ℝ E2 :=
    fun y => ContinuousLinearMap.ext fun w => by
      have h := N.d_dψ (N.φ (G y)) w
      rwa [N.left] at h
  have hd' : ∀ y, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ (N.φ (G y)) : E2 →L[ℝ] E2).comp (N.d (G y)) =
      ContinuousLinearMap.id ℝ E2 := fun y => ContinuousLinearMap.ext fun w => N.dψ_d (G y) w
  have hdJ : ∀ y, (N.d (G y)).comp (jStd.J (G y)) = (jStd.J (N.φ (G y))).comp (N.d (G y)) :=
    fun y => p1bz10_d_J N (G y)
  have hback : ∀ {ζ}, P1WiClass X (N.φ ∘ G) (C.δ 0) ζ →
      P1WiClass X G (C.δ 0) (p1byDi N G ζ) := fun {ζ} h =>
    p1wi_val_back (u₀ := G) (u := N.φ ∘ G) (𝓛 := fun y => N.d (G y))
      (𝓛i := fun y => (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ (N.φ (G y)) : E2 →L[ℝ] E2))
      hC hJ hB hBN hd hd' hdJ hT C.h0 h
  have hdDi : ∀ ζ : Form E2 X, (fun y => (N.d (G y)).comp (p1byDi N G ζ y)) = ζ := fun ζ =>
    funext fun y => ContinuousLinearMap.ext fun w =>
      congrArg (fun L : E2 →L[ℝ] E2 => L (ζ y w)) (hd y)
  have hanti : ∀ {ζ : Form E2 X}, P1WiClass X (N.φ ∘ G) (C.δ 0) ζ →
      ∀ y : X.S, (jStd.J (N.φ (G y))).comp (ζ y) = -((ζ y).comp (X.j.J y)) := fun {ζ} h y =>
    ContinuousLinearMap.ext ((NodalSurface.mem_antiLinearForms ..).1 (h.anti_all y))
  have hDa : ∀ ζ ζ' : Form E2 X, p1byDi N G (ζ + ζ') = p1byDi N G ζ + p1byDi N G ζ' :=
    fun ζ ζ' => funext fun y => ContinuousLinearMap.comp_add _ _ _
  have hDs : ∀ (r : ℝ) (ζ : Form E2 X), p1byDi N G (r • ζ) = r • p1byDi N G ζ :=
    fun r ζ => funext fun y => ContinuousLinearMap.comp_smul _ _ _
  refine ⟨fun h h' => p1wi_class_add hC hJ hBN C.h0 h h', fun r _ h =>
    p1wi_class_smul hC hJ hBN C.h0 r h, fun v => ?_, fun ζ h => ?_,
    fun {v ζ ζ'} h h' hv hv' => ?_, fun {v w ζ ζ'} h h' hv hw => ?_, fun r {v ζ} h hv => ?_⟩
  · obtain ⟨F, e1, e2⟩ := p1wi_fib_to (h0 := C.h0) (hmono := C.hmono) hK hKJ hF hA (rd v).2
    have h3 : P1WiClass X (N.φ ∘ G) (C.δ 0) fun y => (N.d (G y)).comp (Q.H F y) :=
      p1wi_val_forth hC hJ hB hBN hdJ hT C.h0 (hQH F e1)
    refine ⟨_, h3, (hRep _ _).2 ⟨hanti h3, ?_⟩⟩
    rw [p1by_Di_d]
    exact p1by_BH_rep h1 hs hh Q (hfix v) e2
  · have e1 := hQB _ (hback h)
    obtain ⟨w, hw, hr⟩ := p1wi_fib_from (h0 := C.h0) (hmono := C.hmono) hK hKJ hF hA e1
    have e2 : p1b3Rho C a 0 ⟨w, hw⟩ = ⟨w, hw⟩ := by
      have h3 := p1by_rho_rep C h1 hs hh (w := ⟨w, hw⟩) hr
      rw [← Q.BH, Q.HB] at h3
      exact Subtype.ext (h3.unique hr)
    obtain ⟨v, hv⟩ := hrd _ e2
    refine ⟨v, (hRep _ _).2 ⟨hanti h, ?_⟩⟩
    rw [hv]; exact hr
  · have e := p1wi_fib_inj (h0 := C.h0) (hmono := C.hmono) hK hKJ hF hA (hQB _ (hback h))
      (hQB _ (hback h')) ((hRep _ _).1 hv).2 ((hRep _ _).1 hv').2
    have e' := congrArg Q.H e
    rw [Q.HB, Q.HB] at e'
    rw [← hdDi ζ, ← hdDi ζ', e']
  · refine (hRep _ _).2 ⟨hanti (p1wi_class_add hC hJ hBN C.h0 h h'), ?_⟩
    rw [hDa, hQa, map_add]
    exact ((hRep _ _).1 hv).2.add ((hRep _ _).1 hw).2
  · refine (hRep _ _).2 ⟨hanti (p1wi_class_smul hC hJ hBN C.h0 r h), ?_⟩
    rw [hDs, hQs, map_smul]
    exact ((hRep _ _).1 hv).2.smul r

end Glu

/-! ## 3. The splittings are linear -/

section Lin

variable {a : ℂ} (T : P1Bu1Tr E2 a)

lemma p1wi_B_add (g h : Form E2 sphere3) : T.B (g + h) = T.B g + T.B h := by
  funext x
  rcases x with z | w
  · change T.B (g + h) (Sum.inl z) = T.B g (Sum.inl z) + T.B h (Sum.inl z)
    by_cases hc : T.χ z = 1
    · rw [T.B_inl_of_eq hc, T.B_inl_of_eq hc, T.B_inl_of_eq hc]
      refine ContinuousLinearMap.ext fun v => ?_
      change T.Γi z (Neck.F3 (zyB a z) • T.Ki z (g z v + h z v)) =
        T.Γi z (Neck.F3 (zyB a z) • T.Ki z (g z v)) + T.Γi z (Neck.F3 (zyB a z) • T.Ki z (h z v))
      rw [map_add, smul_add, map_add]
    · rw [T.B_inl_of_ne hc, T.B_inl_of_ne hc, T.B_inl_of_ne hc]
      exact ContinuousLinearMap.ext fun v => map_add (T.Mi z) (g z v) (h z v)
  · refine ContinuousLinearMap.ext fun v => ?_
    change T.B (g + h) (Sum.inr w) v = T.B g (Sum.inr w) v + T.B h (Sum.inr w) v
    rw [p1by_B_inr, p1by_B_inr, p1by_B_inr, ← smul_add, ← map_add]; rfl

lemma p1wi_B_smul (r : ℝ) (g : Form E2 sphere3) : T.B (r • g) = r • T.B g := by
  funext x
  rcases x with z | w
  · change T.B (r • g) (Sum.inl z) = r • T.B g (Sum.inl z)
    by_cases hc : T.χ z = 1
    · rw [T.B_inl_of_eq hc, T.B_inl_of_eq hc]
      refine ContinuousLinearMap.ext fun v => ?_
      exact (congrArg (fun e : E2 => T.Γi z (Neck.F3 (zyB a z) • e))
        (map_smul (T.Ki z) r (g z v))).trans ((congrArg (T.Γi z) (smul_comm _ r _)).trans
          (map_smul (T.Γi z) r _))
    · rw [T.B_inl_of_ne hc, T.B_inl_of_ne hc]
      exact ContinuousLinearMap.ext fun v => map_smul (T.Mi z) r (g z v)
  · refine ContinuousLinearMap.ext fun v => ?_
    change T.B (r • g) (Sum.inr w) v = r • T.B g (Sum.inr w) v
    rw [p1by_B_inr, p1by_B_inr]
    exact (congrArg (fun e : E2 => Neck.F4 (zyB a (t4kI a w)) • e)
      (map_smul (T.Ki (t4kI a w)) r _)).trans (smul_comm _ r _)

lemma p1wi_pull_add (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (g h : Form E2 sphere3) :
    zwPull N (g + h) = zwPull N g + zwPull N h := rfl

lemma p1wi_pull_smul (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (r : ℝ) (g : Form E2 sphere3) :
    zwPull N (r • g) = r • zwPull N g := rfl

/-- `B` after a pull-back. -/
lemma p1wi_B_pull_add (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (g h : Form E2 sphere3) :
    T.B (zwPull N (g + h)) = T.B (zwPull N g) + T.B (zwPull N h) := by
  rw [p1wi_pull_add, p1wi_B_add]

lemma p1wi_B_pull_smul (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (r : ℝ)
    (g : Form E2 sphere3) : T.B (zwPull N (r • g)) = r • T.B (zwPull N g) := by
  rw [p1wi_pull_smul, p1wi_B_smul]

variable {η : Section E2 chain3.X} (hη : ∀ y, IsUnit (p1byLg η y)) {b : ℂ} (hb : b ∈ t4kΛ)

lemma p1wi_B10_add (g h : Form E2 twoSpheres) :
    p1byB10 hη hb (g + h) = p1byB10 hη hb g + p1byB10 hη hb h := by
  have e : (p1byT0 hη hb).B (zwPull (p1byS2 b).symm (p1byL (g + h))) =
      (p1byT0 hη hb).B (zwPull (p1byS2 b).symm (p1byL g)) +
        (p1byT0 hη hb).B (zwPull (p1byS2 b).symm (p1byL h)) :=
    p1wi_B_pull_add (p1byT0 hη hb) (p1byS2 b).symm (p1byL g) (p1byL h)
  rw [p1byB10, e]
  exact p1by_ext3 rfl rfl (funext fun z => ContinuousLinearMap.comp_add _ _ _)

lemma p1wi_B10_smul (r : ℝ) (g : Form E2 twoSpheres) :
    p1byB10 hη hb (r • g) = r • p1byB10 hη hb g := by
  have e : (p1byT0 hη hb).B (zwPull (p1byS2 b).symm (p1byL (r • g))) =
      r • (p1byT0 hη hb).B (zwPull (p1byS2 b).symm (p1byL g)) :=
    p1wi_B_pull_smul (p1byT0 hη hb) (p1byS2 b).symm r (p1byL g)
  rw [p1byB10, e]
  exact p1by_ext3 rfl rfl (funext fun z => ContinuousLinearMap.comp_smul _ _ _)

lemma p1wi_B01_add (g h : Form E2 twoSpheres) :
    p1byB01 hη hb (g + h) = p1byB01 hη hb g + p1byB01 hη hb h := by
  have e : (p1byT1 hη hb).B (p1byRot (p1byR (g + h))) =
      (p1byT1 hη hb).B (p1byRot (p1byR g)) + (p1byT1 hη hb).B (p1byRot (p1byR h)) :=
    p1wi_B_pull_add (p1byT1 hη hb) gwIso_R (p1byR g) (p1byR h)
  rw [p1byB01, e]
  exact p1by_ext3 (funext fun z => ContinuousLinearMap.comp_add _ _ _) rfl rfl

lemma p1wi_B01_smul (r : ℝ) (g : Form E2 twoSpheres) :
    p1byB01 hη hb (r • g) = r • p1byB01 hη hb g := by
  have e : (p1byT1 hη hb).B (p1byRot (p1byR (r • g))) =
      r • (p1byT1 hη hb).B (p1byRot (p1byR g)) :=
    p1wi_B_pull_smul (p1byT1 hη hb) gwIso_R r (p1byR g)
  rw [p1byB01, e]
  exact p1by_ext3 (funext fun z => ContinuousLinearMap.comp_smul _ _ _) rfl rfl

end Lin

/-! ## 4. The nodal points -/

section Nod

lemma p1wi_ch_nodal {x : chain3.X.S} : x ∈ chain3.X.nodalPts ↔
    (x = NTSph.comp chain3.k 0 (pt 2) ∨ x = NTSph.comp chain3.k 1 (pt 2)) ∨
      x = NTSph.comp chain3.k 1 (-pt 2) ∨ x = NTSph.comp chain3.k 2 (pt 2) := by
  constructor
  · rintro ⟨q, hq, hx⟩
    rw [chain3_nodes] at hq
    rcases hq with rfl | rfl
    · exact Or.inl (Sym2.mem_iff.1 hx)
    · exact Or.inr (Sym2.mem_iff.1 hx)
  · rintro (h | h)
    · exact ⟨_, by rw [chain3_nodes]; exact Or.inl rfl, Sym2.mem_iff.2 h⟩
    · exact ⟨_, by rw [chain3_nodes]; exact Or.inr rfl, Sym2.mem_iff.2 h⟩

lemma p1wi_ch0 {z : S2} : NTSph.comp chain3.k 0 z ∈ chain3.X.nodalPts ↔ z = pt 2 := by
  rw [p1wi_ch_nodal]
  refine ⟨fun h => ?_, fun h => Or.inl (Or.inl (by rw [h]))⟩
  rcases h with (h | h) | h | h
  · exact (NTSph.comp_inj.1 h).2
  all_goals exact absurd (NTSph.comp_inj.1 h).1 (by decide)

lemma p1wi_ch1 {z : S2} : NTSph.comp chain3.k 1 z ∈ chain3.X.nodalPts ↔ z = -pt 2 ∨ z = pt 2 := by
  rw [p1wi_ch_nodal]
  refine ⟨fun h => ?_, fun h => h.elim (fun h => Or.inr (Or.inl (by rw [h])))
    fun h => Or.inl (Or.inr (by rw [h]))⟩
  rcases h with (h | h) | h | h
  · exact absurd (NTSph.comp_inj.1 h).1 (by decide)
  · exact Or.inr (NTSph.comp_inj.1 h).2
  · exact Or.inl (NTSph.comp_inj.1 h).2
  · exact absurd (NTSph.comp_inj.1 h).1 (by decide)

lemma p1wi_ch2 {z : S2} : NTSph.comp chain3.k 2 z ∈ chain3.X.nodalPts ↔ z = pt 2 := by
  rw [p1wi_ch_nodal]
  refine ⟨fun h => ?_, fun h => Or.inr (Or.inr (by rw [h]))⟩
  rcases h with (h | h) | h | h
  pick_goal 4
  · exact (NTSph.comp_inj.1 h).2
  all_goals exact absurd (NTSph.comp_inj.1 h).1 (by decide)

/-- The two components of `twoSpheres`. -/
def p1wiTc (w : Bool) : S2 → twoSpheres.S := if w then Sum.inl else Sum.inr

lemma p1wiTc_comps : P1WiComps p1wiTc where
  cmp w := by
    cases w
    · exact p1wiCmp_id.inr
    · exact p1wiCmp_inl
  surj x := by
    rcases x with z | z
    · exact ⟨true, z, rfl⟩
    · exact ⟨false, z, rfl⟩
  inj {w w' z z'} h := by
    cases w <;> cases w'
    · exact ⟨rfl, Sum.inr_injective h⟩
    · exact absurd h Sum.inr_ne_inl
    · exact absurd h Sum.inl_ne_inr
    · exact ⟨rfl, Sum.inl_injective h⟩

lemma p1wiTc_J (w : Bool) (z : S2) : twoSpheres.j.J (p1wiTc w z) = jStdMap z := by
  cases w <;> rfl

lemma p1wi_tw {w : Bool} {z : S2} : p1wiTc w z ∈ twoSpheres.nodalPts ↔ z = pt 2 := by
  constructor
  · intro h
    rcases twoSpheres_nodal_cases h with h | h <;> cases w
    · exact absurd h Sum.inr_ne_inl
    · exact Sum.inl_injective h
    · exact Sum.inr_injective h
    · exact absurd h Sum.inl_ne_inr
  · rintro rfl
    refine ⟨_, rfl, Sym2.mem_iff.2 ?_⟩
    cases w
    · exact Or.inr rfl
    · exact Or.inl rfl

end Nod

/-! ## 5. The gluings of types `10` and `01` keep the class -/

section Types

lemma p1wi_hd_S (a : ℂ) : P1WiHd (p1byS2 a) := fun y v =>
  (congrArg (fun L : E2 →L[ℝ] E2 => L v) (sdlJ_scale_holo (nodeSa_c_ne_zero a) y)).symm

lemma p1wi_hd_S' (a : ℂ) : P1WiHd (p1byS2 a).symm := fun y v =>
  (congrArg (fun L : E2 →L[ℝ] E2 => L v)
    (zr_holo_symm (X := sphere3) (N := p1byS2 a) (sdlJ_scale_holo (nodeSa_c_ne_zero a)) y)).symm

lemma p1wi_hd_R : P1WiHd gwIso_R := fun y v =>
  (congrArg (fun L : E2 →L[ℝ] E2 => L v) (gwIso_R_holo y)).symm

lemma p1wi_R_pt2 {z : S2} : gwIso_R z = pt 2 ↔ z = -pt 2 :=
  ⟨fun h => by rw [← gwIso_R_R z, h, gwIso_R_pt2], fun h => by rw [h, gwIso_R_neg_pt2]⟩

lemma p1wi_R_neg {z : S2} : gwIso_R z = -pt 2 ↔ z = pt 2 :=
  ⟨fun h => by rw [← gwIso_R_R z, h, gwIso_R_neg_pt2], fun h => by rw [h, gwIso_R_pt2]⟩

lemma p1wi_S_pt2 {a : ℂ} {z : S2} : p1byS2 a z = pt 2 ↔ z = pt 2 :=
  ⟨fun h => (p1byS2 a).injective (h.trans (p1cgSc_pt2 a).symm), fun h => by
    rw [h]; exact p1cgSc_pt2 a⟩

lemma p1wi_S_symm_pt2 {a : ℂ} {z : S2} : (p1byS2 a).symm z = pt 2 ↔ z = pt 2 := by
  rw [← p1wi_S_pt2 (a := a), Diffeomorph.apply_symm_apply]

lemma p1wi_fold0 : ntCentre3.fold ∘ NTSph.comp chain3.k 0 = (id : S2 → S2) :=
  funext p1ci_fold_main

lemma p1wi_fold1 : ntCentre3.fold ∘ NTSph.comp chain3.k 1 = fun _ : S2 => (pt 2 : S2) :=
  funext (p1ci_fold_ghost (by decide))

lemma p1wi_fold2 : ntCentre3.fold ∘ NTSph.comp chain3.k 2 = fun _ : S2 => (pt 2 : S2) :=
  funext (p1ci_fold_ghost (by decide))

variable {η : Section E2 chain3.X} (hη : ∀ y, IsUnit (p1byLg η y))
  (hE : P1WiBase (X := chain3.X) (NTSph.comp chain3.k) (p1byU η)) {δ : ℝ} (hδ : 0 ≤ δ)

include hE in
lemma p1wi_trs_Lg : P1WiTrs (X := chain3.X) (NTSph.comp chain3.k) ntCentre3.fold (p1byU η)
    (p1byLg η) :=
  p1wi_trs_N (p1wi_base_fold (c := ntCentre3)) hE η fun _ => rfl

include hη hE in
lemma p1wi_trs_Li : P1WiTrs (X := chain3.X) (NTSph.comp chain3.k) (p1byU η) ntCentre3.fold
    (p1byLi η) :=
  (p1wi_trs_Lg hE).inv (p1wi_base_fold (c := ntCentre3)) hE (p1byLi_Lg hη) (p1byLg_Li hη)

/-- The forms of the class are anti-linear at every point. -/
lemma p1wi_anti_Jv {F : Form E2 chain3.X} (h : P1WiClass chain3.X ntCentre3.fold δ F) :
    p1byJv ntCentre3.fold F = -p1byDj F := funext fun y => ContinuousLinearMap.ext
  ((NodalSurface.mem_antiLinearForms ..).1 (h.anti_all y))

section T10

variable {a₁ : ℂ} (ha₁ : a₁ ∈ t4kΛ)
  (hG : P1WiBase (X := twoSpheres) p1wiTc (p1cgGl10 (p1byU η) stdCutoff a₁))

include hG in
lemma p1wi_vq10 (z : S2) : P1WiVQ (False ∧ z = -pt 2 ∨ True ∧ z = pt 2)
    (p1NGl stdCutoff a₁ (p1cgW1 (p1byU η))) z := by
  have h := (hG.vq true ((p1byS2 a₁).symm z)).pull (p1byS2 a₁).symm (p1wi_hd_S' a₁)
  refine (h.congr (Eventually.of_forall fun y => ?_)).imp ?_
  · change p1NGl stdCutoff a₁ (p1cgW1 (p1byU η)) (p1byS2 a₁ ((p1byS2 a₁).symm y)) = _
    rw [Diffeomorph.apply_symm_apply]
  · rw [p1wi_tw, p1wi_S_symm_pt2]
    simp

include hE in
lemma p1wi_W10 (z : S2) (hz : z ≠ pt 2) :
    P1WiVQ (False ∧ z = -pt 2) (fun y => p1cgW1 (p1byU η) (Sum.inl y)) z :=
  (hE.vq 0 z).imp ⟨fun h => absurd (p1wi_ch0.1 h) hz, fun h => h.1.elim⟩

include hE hδ hG in
/-- **The gluing of type `10` keeps the class `(2, δ)`.** -/
theorem p1wi_H10 {F : Form E2 chain3.X} (h : P1WiClass chain3.X ntCentre3.fold δ F) :
    P1WiClass twoSpheres (p1cgGl10 (p1byU η) stdCutoff a₁) δ (p1byH10 hη ha₁ F) := by
  have hq := ((p1wi_class_Q (p1wiComps_comp chain3.k) (NTSph.ntJ_comp chain3.k)
    (p1wi_base_fold (c := ntCentre3)) hδ).1 h).2
  refine (p1wi_class_Q p1wiTc_comps p1wiTc_J hG hδ).2 ⟨fun w z _ => ?_, fun w z => ?_⟩
  · have h1 := p1by_H10_J hη ha₁ F
    rw [p1wi_anti_Jv h, p1by_H10_neg, p1by_H10_j] at h1
    have h2 := (congrFun h1 (p1wiTc w z)).symm
    cases w <;> exact h2
  · cases w
    · have h1 := (hq 2 z).mul ((p1wi_trs_Lg hE).lq 2 z)
      exact h1.imp (p1wi_ch2.trans p1wi_tw.symm)
    · have h1 := p1wi_tr_H (v₁ := id) (N₁ := False) (N₂ := True) (δ := δ) ha₁ (p1byFr0 hη)
        (p1wi_vq10 hG) (p1wi_W10 hE)
        (fun z hz => ((p1wi_fold0 ▸ (p1wi_trs_Lg hE).lq 0 z :
          P1WiLQ _ id _ _ z)).imp ⟨fun h => absurd (p1wi_ch0.1 h) hz, fun h => h.1.elim⟩)
        (F := p1byPull0 F)
        (fun z hz => ((p1wi_fold0 ▸ hq 0 z : P1WiQ _ δ id _ z)).imp
          ⟨fun h => absurd (p1wi_ch0.1 h) hz, fun h => h.1.elim⟩)
        (fun z hz => ((p1wi_fold1 ▸ hq 1 z : P1WiQ _ δ (fun _ => pt 2) _ z)).imp
          (p1wi_ch1.trans ⟨fun h => ⟨trivial, h.resolve_right hz⟩, fun h => Or.inl h.2⟩))
        (p1byS2 a₁ z)
      refine (h1.pull (p1byS2 a₁) (p1wi_hd_S a₁)).imp ?_
      rw [p1wi_tw, p1wi_S_pt2]
      simp

include hE hδ hG in
/-- **The splitting of type `10` keeps the class `(2, δ)`.** -/
theorem p1wi_B10 {g : Form E2 twoSpheres}
    (h : P1WiClass twoSpheres (p1cgGl10 (p1byU η) stdCutoff a₁) δ g) :
    P1WiClass chain3.X ntCentre3.fold δ (p1byB10 hη ha₁ g) := by
  have hq := ((p1wi_class_Q p1wiTc_comps p1wiTc_J hG hδ).1 h).2
  have hg : ∀ z, P1WiQ (False ∧ z = -pt 2 ∨ True ∧ z = pt 2) δ
      (p1NGl stdCutoff a₁ (p1cgW1 (p1byU η))) (zwPull (p1byS2 a₁).symm (p1byL g)) z := fun z => by
    have h1 := (hq true ((p1byS2 a₁).symm z)).pull (p1byS2 a₁).symm (p1wi_hd_S' a₁)
    refine (h1.congr (Eventually.of_forall fun y => ?_) (EventuallyEq.refl _ _)).imp ?_
    · change p1NGl stdCutoff a₁ (p1cgW1 (p1byU η)) (p1byS2 a₁ ((p1byS2 a₁).symm y)) = _
      rw [Diffeomorph.apply_symm_apply]
    · rw [p1wi_tw, p1wi_S_symm_pt2]
      simp
  refine (p1wi_class_Q (p1wiComps_comp chain3.k) (NTSph.ntJ_comp chain3.k)
    (p1wi_base_fold (c := ntCentre3)) hδ).2 ⟨fun w z hz => ?_, fun w z => ?_⟩
  · have h1 := p1buc14_antiB10 hη ha₁ (h := g) h.anti_all _ ((p1wi_off_iff _).2 hz)
    have e : chain3.X.j.J (NTSph.comp chain3.k w z) = jStdMap z := NTSph.ntJ_comp chain3.k w z
    rw [NodalSurface.mem_antiLinearForms, e] at h1
    exact ContinuousLinearMap.ext h1
  · fin_cases w
    · have h1 := p1wi_tr_B_inl (v₁ := id) (N₁ := False) (N₂ := True) ha₁ (p1byFr0 hη) hδ
        (p1wi_vq10 hG) (p1wi_W10 hE)
        (fun z hz => ((p1wi_fold0 ▸ (p1wi_trs_Li hη hE).lq 0 z :
          P1WiLQ _ _ id _ z)).imp ⟨fun h => absurd (p1wi_ch0.1 h) hz, fun h => h.1.elim⟩) hg z
      have h2 := h1.imp (n' := NTSph.comp chain3.k 0 z ∈ chain3.X.nodalPts)
        (by rw [p1wi_ch0]; simp)
      exact p1wi_fold0 ▸ h2
    · have h1 := p1wi_tr_B_inr (N₁ := False) (N₂ := True) ha₁ (p1byFr0 hη) hδ
        (p1wi_vq10 hG) hg z
      have h2 := h1.imp (n' := NTSph.comp chain3.k 1 z ∈ chain3.X.nodalPts)
        (by rw [p1wi_ch1]; simp)
      exact p1wi_fold1 ▸ h2
    · have h1 := (hq false z).mul (((p1wi_trs_Li hη hE).lq 2 z).imp (p1wi_ch2.trans p1wi_tw.symm))
      exact h1.imp (p1wi_tw.trans p1wi_ch2.symm)

end T10

section T01

variable {a₂ : ℂ} (ha₂ : a₂ ∈ t4kΛ)
  (hG : P1WiBase (X := twoSpheres) p1wiTc (p1cgGl01 (p1byU η) stdCutoff a₂))

include hG in
lemma p1wi_vq01 (z : S2) : P1WiVQ (True ∧ z = -pt 2 ∨ False ∧ z = pt 2)
    (p1NGl stdCutoff a₂ (p1cgW2 (p1byU η))) z := by
  have h := (hG.vq false (gwIso_R z)).pull gwIso_R p1wi_hd_R
  refine (h.congr (Eventually.of_forall fun y => ?_)).imp ?_
  · change p1NGl stdCutoff a₂ (p1cgW2 (p1byU η)) (gwIso_R (gwIso_R y)) = _
    rw [gwIso_R_R]
  · rw [p1wi_tw, p1wi_R_pt2]
    simp

lemma p1wi_ch1_R {z : S2} (hz : z ≠ pt 2) :
    NTSph.comp chain3.k 1 (gwIso_R z) ∈ chain3.X.nodalPts ↔ True ∧ z = -pt 2 := by
  rw [p1wi_ch1, p1wi_R_neg, p1wi_R_pt2]
  exact ⟨fun h => ⟨trivial, h.resolve_left hz⟩, fun h => Or.inr h.2⟩

include hE in
lemma p1wi_W01 (z : S2) (hz : z ≠ pt 2) :
    P1WiVQ (True ∧ z = -pt 2) (fun y => p1cgW2 (p1byU η) (Sum.inl y)) z := by
  refine (((hE.vq 1 (gwIso_R z)).pull gwIso_R p1wi_hd_R).congr
    (Eventually.of_forall fun y => ?_)).imp (p1wi_ch1_R hz)
  change p1byU η (NTSph.comp chain3.k 1 (gwIso_R y)) =
    p1byU η (NTSph.comp chain3.k 1 (rotS ntFlip y))
  rw [p1cg_R_eq_flip]

include hE hδ hG in
/-- **The gluing of type `01` keeps the class `(2, δ)`.** -/
theorem p1wi_H01 {F : Form E2 chain3.X} (h : P1WiClass chain3.X ntCentre3.fold δ F) :
    P1WiClass twoSpheres (p1cgGl01 (p1byU η) stdCutoff a₂) δ (p1byH01 hη ha₂ F) := by
  have hq := ((p1wi_class_Q (p1wiComps_comp chain3.k) (NTSph.ntJ_comp chain3.k)
    (p1wi_base_fold (c := ntCentre3)) hδ).1 h).2
  refine (p1wi_class_Q p1wiTc_comps p1wiTc_J hG hδ).2 ⟨fun w z _ => ?_, fun w z => ?_⟩
  · have h1 := p1by_H01_J hη ha₂ F
    rw [p1wi_anti_Jv h, p1by_H01_neg, p1by_H01_j] at h1
    have h2 := (congrFun h1 (p1wiTc w z)).symm
    cases w <;> exact h2
  · cases w
    · have h1 := p1wi_tr_H (v₁ := fun _ => pt 2) (N₁ := True) (N₂ := False) (δ := δ) ha₂
        (p1byFr1 hη) (p1wi_vq01 hG) (p1wi_W01 hE)
        (fun z hz => by
          have h1 := ((p1wi_fold1 ▸ (p1wi_trs_Lg hE).lq 1 (gwIso_R z) :
            P1WiLQ _ (fun _ => pt 2) _ _ (gwIso_R z))).pull gwIso_R p1wi_hd_R
          refine (h1.congr (EventuallyEq.refl _ _) (Eventually.of_forall fun y => ?_)
            (Eventually.of_forall fun y => ?_)).imp (p1wi_ch1_R hz)
          · exact congrArg (fun q : S2 => p1byU η (NTSph.comp chain3.k 1 q)) (p1cg_R_eq_flip y)
          · exact congrArg (fun q : S2 => p1byLg η (NTSph.comp chain3.k 1 q)) (p1cg_R_eq_flip y))
        (F := p1byPull1 F)
        (fun z hz => (((p1wi_fold1 ▸ hq 1 (gwIso_R z) :
          P1WiQ _ δ (fun _ => pt 2) _ (gwIso_R z))).pull gwIso_R p1wi_hd_R).imp (p1wi_ch1_R hz))
        (fun z hz => ((p1wi_fold2 ▸ hq 2 z : P1WiQ _ δ (fun _ => pt 2) _ z)).imp
          ⟨fun h => absurd (p1wi_ch2.1 h) hz, fun h => h.1.elim⟩)
        (gwIso_R z)
      refine (h1.pull gwIso_R p1wi_hd_R).imp ?_
      rw [p1wi_tw, p1wi_R_neg]
      simp
    · have h1 := (hq 0 z).mul ((p1wi_trs_Lg hE).lq 0 z)
      exact h1.imp (p1wi_ch0.trans p1wi_tw.symm)

include hE hδ hG in
/-- **The splitting of type `01` keeps the class `(2, δ)`.** -/
theorem p1wi_B01 {g : Form E2 twoSpheres}
    (h : P1WiClass twoSpheres (p1cgGl01 (p1byU η) stdCutoff a₂) δ g) :
    P1WiClass chain3.X ntCentre3.fold δ (p1byB01 hη ha₂ g) := by
  have hq := ((p1wi_class_Q p1wiTc_comps p1wiTc_J hG hδ).1 h).2
  have hg : ∀ z, P1WiQ (True ∧ z = -pt 2 ∨ False ∧ z = pt 2) δ
      (p1NGl stdCutoff a₂ (p1cgW2 (p1byU η))) (p1byRot (p1byR g)) z := fun z => by
    have h1 := (hq false (gwIso_R z)).pull gwIso_R p1wi_hd_R
    refine (h1.congr (Eventually.of_forall fun y => ?_) (EventuallyEq.refl _ _)).imp ?_
    · change p1NGl stdCutoff a₂ (p1cgW2 (p1byU η)) (gwIso_R (gwIso_R y)) = _
      rw [gwIso_R_R]
    · rw [p1wi_tw, p1wi_R_pt2]
      simp
  refine (p1wi_class_Q (p1wiComps_comp chain3.k) (NTSph.ntJ_comp chain3.k)
    (p1wi_base_fold (c := ntCentre3)) hδ).2 ⟨fun w z hz => ?_, fun w z => ?_⟩
  · have h1 := p1buc14_antiB01 hη ha₂ (h := g) h.anti_all _ ((p1wi_off_iff _).2 hz)
    have e : chain3.X.j.J (NTSph.comp chain3.k w z) = jStdMap z := NTSph.ntJ_comp chain3.k w z
    rw [NodalSurface.mem_antiLinearForms, e] at h1
    exact ContinuousLinearMap.ext h1
  · fin_cases w
    · have h1 := (hq true z).mul (((p1wi_trs_Li hη hE).lq 0 z).imp (p1wi_ch0.trans p1wi_tw.symm))
      exact h1.imp (p1wi_tw.trans p1wi_ch0.symm)
    · have h1 := p1wi_tr_B_inl (v₁ := fun _ => pt 2) (N₁ := True) (N₂ := False) ha₂
        (p1byFr1 hη) hδ (p1wi_vq01 hG) (p1wi_W01 hE)
        (fun z hz => by
          have h1 := ((p1wi_fold1 ▸ (p1wi_trs_Li hη hE).lq 1 (gwIso_R z) :
            P1WiLQ _ _ (fun _ => pt 2) _ (gwIso_R z))).pull gwIso_R p1wi_hd_R
          refine (h1.congr (Eventually.of_forall fun y => ?_) (EventuallyEq.refl _ _)
            (Eventually.of_forall fun y => ?_)).imp (p1wi_ch1_R hz)
          · exact congrArg (fun q : S2 => p1byU η (NTSph.comp chain3.k 1 q)) (p1cg_R_eq_flip y)
          · exact congrArg (fun q : S2 => p1byLi η (NTSph.comp chain3.k 1 q)) (p1cg_R_eq_flip y))
        hg (gwIso_R z)
      have h2 := (h1.pull gwIso_R p1wi_hd_R).imp
        (n' := NTSph.comp chain3.k 1 z ∈ chain3.X.nodalPts)
        (by rw [p1wi_ch1, p1wi_R_neg, p1wi_R_pt2]; simp [or_comm])
      exact p1wi_fold1 ▸ h2
    · have h1 := p1wi_tr_B_inr (N₁ := True) (N₂ := False) ha₂ (p1byFr1 hη) hδ
        (p1wi_vq01 hG) hg z
      have h2 := h1.imp (n' := NTSph.comp chain3.k 2 z ∈ chain3.X.nodalPts)
        (by rw [p1wi_ch2]; simp)
      exact p1wi_fold2 ▸ h2

end T01

end Types

/-! ## 6. The corner charts -/

section C

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (CF : P1GBCFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (s : Fin 3) (j : Fin nC)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D) (x : (p1gbΨ D In h322 (.C s j)).O)

/-- The map of the chart over `(0, 0)` is of the class `3`. -/
lemma p1wi_C_baseE : P1WiBase (X := chain3.X) (NTSph.comp chain3.k)
    (p1byU (ntKEta D.CC x.down.1.2)) := by
  have h := p1wi_base_of_stable (p1wi_d_nonneg D) (α := p1bucOb00 (x := x))
    (c := NTSph.comp chain3.k) (p1wiComps_comp chain3.k) (NTSph.ntJ_comp chain3.k)
  rw [p1buc16_u00] at h
  have h1 := P1WiBase.map (X := chain3.X) (p1MobAut (D.κC s j)).smooth_ψ
    (⟨h.cont, h.reg, h.node⟩ : P1WiBase (X := chain3.X) (NTSph.comp chain3.k)
      ((p1MobAut (D.κC s j)).φ ∘ p1byU (ntKEta D.CC x.down.1.2)))
  have e : (p1MobAut (D.κC s j)).ψ ∘ ((p1MobAut (D.κC s j)).φ ∘
      p1byU (ntKEta D.CC x.down.1.2)) = p1byU (ntKEta D.CC x.down.1.2) :=
    funext fun y => (p1MobAut (D.κC s j)).left _
  rwa [e] at h1

/-- The class `3` for the glued maps, from the stable maps with domain `twoSpheres`. -/
lemma p1wi_base_glu {n : ℕ} {z : Fin n → S22} {hz : P1NMarkAdm z} {N : HolAutS2}
    {U G : twoSpheres.S → S2} {hr : P1NReg0 D.d U} {har : P1NArea0 U}
    {α : StableMap omS2 n 3 D.d} (_ : α = p1NObjM D.d U z hz hr har) (e : U = N.φ ∘ G) :
    P1WiBase (X := twoSpheres) p1wiTc G := by
  have h := p1wi_base_of_stable (p1wi_d_nonneg D) (α := p1NObjM D.d U z hz hr har)
    (c := p1wiTc) p1wiTc_comps p1wiTc_J
  have h1 := P1WiBase.map (X := twoSpheres) N.smooth_ψ
    (⟨h.cont, h.reg, h.node⟩ : P1WiBase (X := twoSpheres) p1wiTc U)
  have e' : N.ψ ∘ U = G := funext fun y => by rw [e]; exact N.left _
  rwa [e'] at h1

/-- The fibre of the corner chart at `x`, read in the forms of the chart, is
`{w | ρ_a w = w}`. -/
def p1wiRdC : (p1bcCB CF In h322 s j).rep.L x →ₗ[ℝ] (ntFib D.CC) 0 where
  toFun v := v.1.down
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma p1wiRdC_surj (w : (ntFib D.CC) 0)
    (hw : p1b3Rho D.CC (p1bcCL D.CC 0 x.down.1).1 0 w = w) :
    ∃ v, p1wiRdC CF In h322 s j x v = w := ⟨⟨⟨w⟩, (p1f_mem_LU _).2 hw⟩, rfl⟩

/-- **The fibres of `C_{s,j}` over `(a₁, 0)`**, `a₁ ≠ 0`. -/
theorem p1wi_at_C10 (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 = 0) :
    P1WiAt (p1bz7Ob D (.C s j) x).dom (p1bz7Ob D (.C s j) x).u D.d
      (p1byAt10 CF In h322 hrC s j x h1 h2).Rep := by
  have hE := p1wi_C_baseE In h322 s j x
  have hd := p1bw11_data CF In h322 s j x
  have hr := p1by_regC In h322 hrC s j x
  have ha : x.down.1.1.1 ∈ t4kΛ := ⟨h1, p1by_half In h322 s j x p1ccrMG⟩
  have hG : P1WiBase (X := twoSpheres) p1wiTc
      (p1cgGl10 (p1byU (ntKEta D.CC x.down.1.2)) stdCutoff x.down.1.1.1) :=
    p1wi_base_glu (D := D) (α := p1bucOb10 (x := x) h1) rfl (p1buc16_u10 In h322 x h1)
  have h3 := p1wi_at_glu p1wiTc_comps p1wiTc_J hG D.hC1 hd.2.1 (p1by_half In h322 s j x)
    (p1byA10 D.hL D.hC1 p1bcC_capBall hd.1 hd.2.1 hd.2.2 hr.1 (p1by_half In h322 s j x) hr.2 h1 h2)
    (fun F h => p1wi_H10 _ hE D.CC.h0 ha hG h) (fun g h => p1wi_B10 _ hE D.CC.h0 ha hG h)
    (p1wi_B10_add _ ha) (p1wi_B10_smul _ ha) (p1MobAut (D.κC s j)) (p1wiRdC CF In h322 s j x)
    (p1byC_fix CF In h322 s j x) (p1wiRdC_surj CF In h322 s j x)
    (Rep := (p1bucCP10 CF In h322 hrC x h1 h2).Rep) fun v ζ => Iff.rfl
  exact p1wi_at_forget (X := (p1bz13ObC In h322 s j x).dom) _
    (p1wi_at_eq (p1CObj_of_10 _ _ _ h1 h2) _ (p1wi_at_map (p1buc16_u10 In h322 x h1)
      (p1bucCP10 CF In h322 hrC x h1 h2) (p1wi_at_set (X := twoSpheres) _ _ _ h3)))

/-- **The fibres of `C_{s,j}` over `(0, a₂)`**, `a₂ ≠ 0`. -/
theorem p1wi_at_C01 (h1 : x.down.1.1.1 = 0) (h2 : x.down.1.1.2 ≠ 0) :
    P1WiAt (p1bz7Ob D (.C s j) x).dom (p1bz7Ob D (.C s j) x).u D.d
      (p1byAt01 CF In h322 hrC s j x h1 h2).Rep := by
  have hE := p1wi_C_baseE In h322 s j x
  have hd := p1bw11_data CF In h322 s j x
  have hr := p1by_regC In h322 hrC s j x
  have ha : x.down.1.1.2 ∈ t4kΛ := ⟨h2, p1by_half In h322 s j x p1ccrGG⟩
  have hG : P1WiBase (X := twoSpheres) p1wiTc
      (p1cgGl01 (p1byU (ntKEta D.CC x.down.1.2)) stdCutoff x.down.1.1.2) :=
    p1wi_base_glu (D := D) (α := p1bwtOb01 In h322 h2) rfl (p1bwtCP01_u In h322 h2)
  have h3 := p1wi_at_glu p1wiTc_comps p1wiTc_J hG D.hC1 hd.2.1 (p1by_half In h322 s j x)
    (p1byA01 D.hL D.hC1 p1bcC_capBall hd.1 hd.2.1 hd.2.2 hr.1 (p1by_half In h322 s j x) hr.2 h1 h2)
    (fun F h => p1wi_H01 _ hE D.CC.h0 ha hG h) (fun g h => p1wi_B01 _ hE D.CC.h0 ha hG h)
    (p1wi_B01_add _ ha) (p1wi_B01_smul _ ha) (p1MobAut (D.κC s j)) (p1wiRdC CF In h322 s j x)
    (p1byC_fix CF In h322 s j x) (p1wiRdC_surj CF In h322 s j x)
    (Rep := (p1bwtCP01 CF In h322 hrC h1 h2).Rep) fun v ζ => Iff.rfl
  exact p1wi_at_forget (X := (p1bz13ObC In h322 s j x).dom) _
    (p1wi_at_eq (p1CObj_of_01 _ _ _ h1 h2) _ (p1wi_at_map (p1bwtCP01_u In h322 h2)
      (p1bwtCP01 CF In h322 hrC h1 h2) (p1wi_at_set (X := twoSpheres) _ _ _ h3)))

end C

end GWMemoir
