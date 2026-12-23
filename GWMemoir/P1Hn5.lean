import GWMemoir.P1Hn4
import GWMemoir.P1BunR2

/-!
# The part of the fibre maps near a node, for a target map depending on the point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.55,
pp. 57–60), Lemma 3.17 (pp. 72–74) and §4 (pp. 101–121), for charts at the centres
`y ↦ M_{c(y)}(u₀(y))`.

The statement of `GWMemoir.P1BunR2` for a family `G_{λ,w}` of automorphisms of the target on the
second sphere, equal to `g` near the node.  On the first sphere the relation is used near `e₂` only,
where the target map is `g`.

* `P1hnRMix`, `p1hn5_inl`, `p1hn5_inl_zero`, `p1hn5_inr`: the pointwise relations;
* `P1hnRTr`: the data of `GWMemoir.P1brcTr` with this family; `p1hnRTr_const`;
* **`p1hn5_exists_near`**: the family of fibre maps with the values `θ · dg ∘ D^*W⁺` on the first
  sphere and `dG_w ∘ C^*W⁻` on the second.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The pointwise relations -/

/-- **The relations near the node** between the source `(b, η)`, the target `(b', η')`, the maps
`D`, `C`, `g`, `g⁻`, the cut-off `θ = p1bxTh S` and the fixed parameter `c`. -/
structure P1hnRMix (gM : S2 → HolAutS2) (g : HolAutS2) (D C : S2D) (b b' c : ℂ)
    (η η' : Section E2 twoSpheres)
    (S : ℝ) : Prop where
  one_le : 1 ≤ S
  high : 399 / 400 ≤ p1nnHs S
  lt : ‖b‖ < 1 / 2
  lt' : ‖b'‖ < 1 / 2
  mem : c ∈ t4kΛ
  relP : ∀ z ∈ p1bxWp b', p1nnHs S ≤ p1nsHt z → p1bxMP b' η' z = g.φ (p1bxMP b η (D z))
  relM : ∀ w ∈ p1bxWm b', p1bxMM b' η' w = (gM w).φ (p1bxMM b η (C w))
  nearM : ∀ w ∈ p1bxWm b', p1bxTh S w ≠ 0 → gM w = g
  farM : ∀ w, p1bxTh S w ≠ 1 → zyB c (t4kI c w) = 0 ∧ zyB c (t4kI c (C w)) = 0 ∧
    (b = 0 ∨ zyB b (t4kI b (C w)) = 0) ∧ (b' = 0 ∨ zyB b' (t4kI b' w) = 0)

section Mix

variable {gM : S2 → HolAutS2} {g : HolAutS2} {D C : S2D} {b b' c : ℂ}
    {η η' : Section E2 twoSpheres} {S : ℝ}
  (M : P1hnRMix gM g D C b b' c η η' S) (F : Form E2 twoSpheres)

include M

/-- `I_c^* G₂ = (1 - θ) R⁻`. -/
lemma p1hn5_G2 (w : S2) : zwPull (t4kI c) (p1hnG2 gM C M.mem η S F) w =
    (1 - p1bxTh S w) • p1hnOmM gM C b η F w := by
  have hI : t4kI c (t4kI c w) = w := t4kI_invol M.mem w
  have e0 : zwPull (t4kI c) (p1hnG2 gM C M.mem η S F) w =
      ((1 - p1bxTh S (t4kI c (t4kI c w))) • (gM (t4kI c (t4kI c w))).d (p1bu1G c η (p1bxHat c C
          (t4kI c w)))).comp
        (zwPull (t4kI c) (zwPull (p1bxHat c C) ((p1bu1TrN M.mem η (p1bu1_hU η)).H F)) w) :=
    ContinuousLinearMap.ext fun v => rfl
  have e1 : p1bxHat c C (t4kI c w) = t4kI c (C w) := by
    change t4kI c (C (t4kI c (t4kI c w))) = _; rw [hI]
  have e2 : zwPull (t4kI c) (zwPull (p1bxHat c C) ((p1bu1TrN M.mem η (p1bu1_hU η)).H F)) =
      zwPull C (zwPull (t4kI c) ((p1bu1TrN M.mem η (p1bu1_hU η)).H F)) := by
    rw [p1bxHat, zwPull_trans, zwPull_trans, zwPull_I_I M.mem]
  rw [e0, e1, e2, hI]
  by_cases h : p1bxTh S w = 1
  · refine ContinuousLinearMap.ext fun v => ?_
    change ((1 - p1bxTh S w) • _ : E2) = ((1 - p1bxTh S w) • _ : E2)
    rw [h, sub_self, zero_smul, zero_smul]
  · obtain ⟨-, h2, h3, -⟩ := M.farM w h
    refine ContinuousLinearMap.ext fun v => ?_
    change (1 - p1bxTh S w) • (gM w).d (p1bu1G c η (t4kI c (C w)))
        (zwPull (t4kI c) ((p1bu1TrN M.mem η (p1bu1_hU η)).H F) (C w)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) C w v)) =
      (1 - p1bxTh S w) • (gM w).d (p1bxMM b η (C w)) (p1bxWM b η F (C w)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) C w v))
    rw [p1bx10_G_zero M.mem η h2, p1bx10_H_zero M.mem η h2 F, p1bx11_MM_far η M.lt h3,
      p1bx11_WM_far η M.lt h3 F]

lemma p1hn5_G2_zero {z : S2} (h : p1bxTh S (t4kI c z) = 1) :
    p1hnG2 gM C M.mem η S F z = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  change ((1 - p1bxTh S (t4kI c z)) • _ : E2) = 0
  rw [h, sub_self, zero_smul]

lemma p1hn5_B2_inl (z : S2) :
    (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1hnG2 gM C M.mem η S F) (Sum.inl z) = 0 := by
  by_cases h : p1bxTh S (t4kI c z) = 1
  · exact p1bx10_B_van M.mem η' (p1hn5_G2_zero M F h)
  · refine p1bx10_B_van' M.mem η' ?_ _
    have := (M.farM _ h).1
    rwa [t4kI_invol M.mem] at this

/-- `K' (B G₂)₂ = (1 - θ) R⁻`. -/
lemma p1hn5_B2_inr (w : S2) : (p1bxKM η' w).comp
      ((p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1hnG2 gM C M.mem η S F) (Sum.inr w)) =
    (1 - p1bxTh S w) • p1hnOmM gM C b η F w := by
  by_cases h : p1bxTh S w = 1
  · rw [p1bx10_B_van2 M.mem η' (Or.inl (p1hn5_G2_zero M F (by
      rw [t4kI_invol M.mem]; exact h))), h, sub_self, zero_smul, ContinuousLinearMap.comp_zero]
  · rw [p1bx10_B_zero M.mem η' (M.farM w h).1, p1hn5_G2 M F w]

/-- `g E⁻ = E'⁻` where the ghost part is used, in the glued form for `c`. -/
lemma p1hn5_rel (y : S2) (h : 1 - p1bxTh S (t4kI c y) ≠ 0) :
    (gM (t4kI c y)).φ (p1bu1G c η (p1bxHat c C y)) = p1bu1G c η' y := by
  obtain ⟨h1, h2, h3, h4⟩ := M.farM (t4kI c y) fun h' => h (by rw [h', sub_self])
  have hW : t4kI c y ∈ p1bxWm b' := h4.imp_right fun h => by rw [h]; exact zero_ne_one
  have e := M.relM _ hW
  rw [p1bx11_MM_far η' M.lt' h4, p1bx11_MM_far η M.lt h3] at e
  have e1 := p1bx10_G_zero M.mem η' h1
  rw [t4kI_invol M.mem] at e1
  have e2 : p1bu1G c η (p1bxHat c C y) = p1bxPre η (Sum.inr (C (t4kI c y))) :=
    p1bx10_G_zero M.mem η h2
  rw [e1, e2, e]

/-- **The pair over the target near the node.** -/
def p1hnRF' (gM : S2 → HolAutS2) (C : S2D) (hc : c ∈ t4kΛ) (η η' : Section E2 twoSpheres) (S : ℝ)
    (F ν : Form E2 twoSpheres) : Form E2 twoSpheres :=
  (p1bu1TrN hc η' (p1bu1_hU η')).B (p1hnG2 gM C hc η S F) + p1bvUf ν

variable {F} {ν : Form E2 twoSpheres}

lemma p1hn5_inl_eq (z : S2) : p1hnRF' gM C M.mem η η' S F ν (Sum.inl z) =
    p1bu1Chi3 z • (p1bxFr z).comp (ν (Sum.inl z)) := by
  change (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1hnG2 gM C M.mem η S F) (Sum.inl z) + _ = _
  rw [p1hn5_B2_inl M F z, zero_add]
  rfl

variable (hP : ∀ z ∈ p1bxWp b', ν (Sum.inl z) = p1bxTh S z • p1bxGaP g D b η F z)
  (hM : ∀ w ∈ p1bxWm b', ν (Sum.inr w) = p1bxTh S w • p1bxGaM g C b η F w)

include hP in
/-- **The first sphere** where the cut-off vanishes. -/
theorem p1hn5_inl_zero {z : S2} (hz : z ∈ p1bxWp b') (h : p1bxTh S z = 0) :
    p1hnRF' gM C M.mem η η' S F ν (Sum.inl z) = 0 := by
  rw [p1hn5_inl_eq M, hP z hz, h, zero_smul, ContinuousLinearMap.comp_zero, smul_zero]

lemma p1hn5_ht {z : S2} (h : p1bxTh S z ≠ 0) : p1nnHs S < p1nsHt z := by
  by_contra hc
  exact h (p1bxTh_zero (not_lt.1 hc))

include hP in
/-- **The first sphere** at height `≥ 1/2`: `To_z F'₁ = θ To_{E'} (dg D^*W⁺)`. -/
theorem p1hn5_inl {z : S2} (hz : z ∈ p1bxWp b') (h : 1 / 2 ≤ p1nsHt z) :
    (p1bxTo z).comp (p1hnRF' gM C M.mem η η' S F ν (Sum.inl z)) =
      p1bxTh S z • (p1bxTo (p1bxMP b' η' z)).comp (p1bxOmP g D b η F z) := by
  by_cases ht : p1bxTh S z = 0
  · rw [p1hn5_inl_zero M hP hz ht, ht, zero_smul, ContinuousLinearMap.comp_zero]
  · have h8 := p1hn5_ht M ht
    have h9 := M.high.trans_lt h8
    have h3 : p1bu1Chi3 z = 1 := p1bu1Chi3_eq fun h0 => by
      have := p1bu1Chi_ht' (y := z) (by rw [h0]; exact zero_ne_one)
      linarith
    rw [p1hn5_inl_eq M, hP z hz, h3, one_smul, ← ContinuousLinearMap.comp_assoc,
      p1bxTo_Fr (p1bu1_source h), ContinuousLinearMap.id_comp, M.relP z hz h8.le]
    rfl

include hM in
/-- **The second sphere.** -/
theorem p1hn5_inr {w : S2} (hw : w ∈ p1bxWm b') :
    p1hnRF' gM C M.mem η η' S F ν (Sum.inr w) =
      (p1bxTo (p1bxMM b' η' w)).comp (p1hnOmM gM C b η F w) := by
  have e1 : (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1hnG2 gM C M.mem η S F) (Sum.inr w) =
      (1 - p1bxTh S w) • (p1bxTo (p1bxMM b' η' w)).comp (p1hnOmM gM C b η F w) := by
    by_cases ht : p1bxTh S w = 1
    · rw [p1bx10_B_van2 M.mem η' (Or.inl (p1hn5_G2_zero M F (by
        rw [t4kI_invol M.mem]; exact ht))), ht, sub_self, zero_smul]
    · have e2 := p1hn5_B2_inr (η' := η') M F w
      have e3 := congrArg (fun T : E2 →L[ℝ] E2 => (p1bxKMi η' w).comp T) e2
      rw [← ContinuousLinearMap.comp_assoc, p1bxKMi_KM, ContinuousLinearMap.id_comp] at e3
      rw [e3, ContinuousLinearMap.comp_smul, p1bx11_MM_far η' M.lt' (M.farM w ht).2.2.2]
      rfl
  change (p1bu1TrN M.mem η' (p1bu1_hU η')).B (p1hnG2 gM C M.mem η S F) (Sum.inr w) +
    ν (Sum.inr w) = _
  rw [e1, hM w hw]
  have e2 : p1bxTh S w • p1bxGaM g C b η F w =
      p1bxTh S w • (p1bxTo (p1bxMM b' η' w)).comp (p1hnOmM gM C b η F w) := by
    by_cases ht : p1bxTh S w = 0
    · rw [ht, zero_smul, zero_smul]
    · rw [M.relM w hw,
        show p1hnOmM gM C b η F w = p1bxOmM (gM w) C b η F w from rfl, M.nearM w hw ht]
      rfl
  rw [e2, ← add_smul, sub_add_cancel, one_smul]

end Mix

/-! ## 2. The data -/

section Tr

variable (C : NTChart sphTree2 ntCentre2)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono)
  {Bt : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck Bt)
  (hDB : P1NDense hB C.δ C.h0 C.hmono)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
  {P Pn : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Pn] [NormedSpace ℝ Pn] [FiniteDimensional ℝ Pn]
  {Pg : Type} [NormedAddCommGroup Pg] [NormedSpace ℝ Pg] [FiniteDimensional ℝ Pg]

set_option hygiene false in
local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "EB" => p1NEuSc hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "ηB" => p1NEta hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "SS" => (parDom V W) 0

/-- **A family of domain maps `(D, C)`** with neck data over `G`,
for the change `g` of the target near the node and `G_{λ,w}` on the second sphere:
`a`, `x` are the gluing parameter and the section of the source, `a'`, `x'` those of the target; the
relation on the first sphere is required at height `≥ Hr` only. -/
structure P1hnRTr (G : Set SS) (a a' : SS → ℂ) (x : SS → (EA) 0) (x' : SS → (EB) 0) (g : HolAutS2)
    (Gg : Pg → S2 → HolAutS2) (Λg : Set Pg) (lf : SS → Pg)
    (Λ : Set P) (Dm Cm : P → S2D) (Nd Nc : P × S2 → S2) (κf : SS → P) (κn : SS → Pn)
    (B : Set Pn) (N : ℕ) (h₁ : ℝ)
    (Ψp Ψm : Pn × (ℝ × ℝ) → ℝ × ℝ) (Hr : ℝ) : Prop where
  isOpen : IsOpen G
  a_smooth : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) G a
  a'_smooth : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) G a'
  smooth : IsScSmooth (E := parDom V W) (F := EA) G x
  smooth' : IsScSmooth (E := parDom V W) (F := EB) G x'
  neck : P1bxNeck G κn a a' (fun q => Dm (κf q))
    (fun q => Cm (κf q)) B N h₁ Ψp Ψm
  κn_smooth : IsScSmooth (E := parDom V W) (F := ScBanach.const Pn) G κn
  κf_smooth : IsScSmooth (E := parDom V W) (F := ScBanach.const P) G κf
  Λ_open : IsOpen Λ
  maps : MapsTo κf G Λ
  Nd_smooth : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nd (κ, y)
  Nc_smooth : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nc (κ, y)
  Nd_eq : ∀ κ ∈ Λ, ∀ y, Dm κ y = Nd (κ, y)
  Nc_eq : ∀ κ ∈ Λ, ∀ y, Cm κ y = Nc (κ, y)
  holD : ∀ κ ∈ Λ, ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Dm κ) y).comp (jStdMap y) =
    (jStdMap (Dm κ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Dm κ) y)
  holC : ∀ κ ∈ Λ, ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Cm κ) y).comp (jStdMap y) =
    (jStdMap (Cm κ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Cm κ) y)
  target : P1hnNear g Gg Gg Λg
  lf_smooth : IsScSmooth (E := parDom V W) (F := ScBanach.const Pg) G lf
  lf_maps : MapsTo lf G Λg
  relP : ∀ q ∈ G, ∀ z ∈ p1bxWp (a' q), Hr ≤ p1nsHt z →
    p1bxMP (a' q) (ηB (x' q)) z = g.φ (p1bxMP (a q) (ηA (x q)) (Dm (κf q) z))
  relM : ∀ q ∈ G, ∀ w ∈ p1bxWm (a' q),
    p1bxMM (a' q) (ηB (x' q)) w = (Gg (lf q) w).φ (p1bxMM (a q) (ηA (x q)) (Cm (κf q) w))

variable {C hA hD hB hDB} {G : Set SS} {a a' : SS → ℂ} {x : SS → (EA) 0} {x' : SS → (EB) 0}
  {g : HolAutS2} {Gg : Pg → S2 → HolAutS2} {Λg : Set Pg} {lf : SS → Pg} {Λ : Set P} {Dm Cm : P →
      S2D}
  {Nd Nc : P × S2 → S2} {κf : SS → P} {κn : SS → Pn} {B : Set Pn} {N : ℕ} {h₁ : ℝ}
  {Ψp Ψm : Pn × (ℝ × ℝ) → ℝ × ℝ} {Hr : ℝ}
  (H : P1hnRTr C hA hD hB hDB G a a' x x' g Gg Λg lf Λ Dm Cm Nd Nc κf κn B N h₁ Ψp Ψm Hr)

include H

lemma P1hnRTr.zero {q : SS} (hq : q ∈ G) (h : (a q) = 0) : (a' q) = 0 := (H.neck.zero_iff q hq).2 h

/-- Over a map with a node `D` fixes `e₂`. -/
theorem P1hnRTr.fixD {q : SS} (hq : q ∈ G) (h : (a q) = 0) : Dm (κf q) (pt 2) = pt 2 := by
  refine p1bx17_eq_pt2 fun S => ?_
  have h1 := p1bwt_tendsto 1 (h₁ + 1) 0 rfl
  have h2 : Tendsto (fun s : ℝ => p1nsHt (Dm (κf q) (zyPS (1 * s + (h₁ + 1), 0)))) atTop
      (𝓝 (p1nsHt (Dm (κf q) (pt 2)))) :=
    ((p1bx17_cont.comp (Dm (κf q)).continuous).tendsto _).comp h1
  refine ge_of_tendsto h2 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (S + N)] with s hs hs'
  have e := H.neck.main q hq s 0 hs (Or.inl h)
  have e2 : ((1 * s + (h₁ + 1), 0) : ℝ × ℝ) = (s + h₁ + 1, 0) := Prod.ext (by
    change 1 * s + (h₁ + 1) = s + h₁ + 1; ring) rfl
  rw [e2]
  change p1nnHs S ≤ p1nsHt (Dm (κf q) _)
  rw [show Dm (κf q) (zyPS (s + h₁ + 1, 0)) = _ from e, p1bx17_ht_PS]
  refine p1nnHs_mono' ?_
  have := abs_le.1 (H.neck.dispP _ (H.neck.maps hq) (s, 0))
  change S ≤ (Ψp (κn q, (s, 0))).1 + 1
  linarith [this.1]

/-- Over a map with a node `C` fixes `e₂`. -/
theorem P1hnRTr.fixC {q : SS} (hq : q ∈ G) (h : (a q) = 0) : Cm (κf q) (pt 2) = pt 2 := by
  refine p1bx17_eq_pt2 fun S => ?_
  have h1 := p1bwt_tendsto 1 (h₁ + 1) 0 rfl
  have h2 : Tendsto (fun s : ℝ => p1nsHt (Cm (κf q) (zyPS (1 * s + (h₁ + 1), 0)))) atTop
      (𝓝 (p1nsHt (Cm (κf q) (pt 2)))) :=
    ((p1bx17_cont.comp (Cm (κf q)).continuous).tendsto _).comp h1
  refine ge_of_tendsto h2 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (S + N)] with s hs hs'
  have e := H.neck.ghost q hq (-s) 0 (by linarith) (Or.inl h)
  have e2 : ((1 * s + (h₁ + 1), 0) : ℝ × ℝ) = (h₁ - -s + 1, -0) := Prod.ext (by
    change 1 * s + (h₁ + 1) = h₁ - -s + 1; ring) (by change (0 : ℝ) = -0; simp)
  rw [e2]
  change p1nnHs S ≤ p1nsHt (Cm (κf q) _)
  rw [show Cm (κf q) (zyPS (h₁ - -s + 1, -0)) = _ from e, p1bx17_ht_PS]
  refine p1nnHs_mono' ?_
  have := abs_le.1 (H.neck.dispM _ (H.neck.maps hq) (-s, 0))
  change S ≤ 1 - (Ψm (κn q, (-s, 0))).1
  have h3 : (Ψm (κn q, (-s, 0))).1 - -s ≤ N := this.2
  linarith

/-- **The readings on the necks lie in a set where `g` is given in the chart at `e₂`.**  Only the
nodal value of the second sphere is used. -/
theorem P1hnRTr.exists_reg (hs0 : ∀ j, 1 ≤ A.s0 j) {u₀ : SS} (hu₀ : u₀ ∈ G) (h0 : (a u₀) = 0) :
    ∃ (O : Set E2) (Ge : E2 → E2) (S₀ : ℝ), P1bxTg g.φ O Ge ∧ 1 ≤ S₀ ∧ ∀ᶠ x in 𝓝 (x u₀),
      P1bxSmN C.δ C.h0 C.hmono hA hD x → ∀ a : ℂ, ‖a‖ < 1 / 2 → P1bxReg O S₀ a (ηA x) := by
  have h0' := H.zero hu₀ h0
  have hKs : ∀ v ∈ ({φp (p1NPre p1NLoc (ηA (x u₀)) (Sum.inr (pt 2)))} : Set E2),
      g.φ ((φp).symm v) ∈ (φp).source := by
    rintro _ rfl
    have h1 : (φp).symm (φp (p1NPre p1NLoc (ηA (x u₀)) (Sum.inr (pt 2)))) = _ :=
      (φp).left_inv (p1ng1_inr_source _ _)
    have h2 := H.relM u₀ hu₀ (pt 2) (Or.inl h0')
    rw [(H.target.near.self_of_nhds _ (H.lf_maps hu₀)).2, p1bxMM, if_pos h0', p1bxMM, if_pos h0,
      H.fixC hu₀ h0] at h2
    rw [h1]
    change g.φ (p1bxPre (ηA (x u₀)) (Sum.inr (pt 2))) ∈ _
    rw [← h2]
    exact p1ng1_inr_source _ _
  obtain ⟨O, Ge, hO, hKO, hGe, hsrc, heq⟩ := p1ng1_exists_ext g.smooth_φ isCompact_singleton hKs
  obtain ⟨S₁, hS₁, hev⟩ := p1he_exists_nbhd hA C.δ C.h0 C.hmono hD hs0 hO (x u₀) (hKO rfl)
  refine ⟨O, Ge, S₁ + 1, ⟨hO, hGe, hsrc, heq⟩, by linarith, ?_⟩
  filter_upwards [hev] with x hx hsm a ha
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨ζ, d, hζ, -⟩ := hsm
  have hh : ∀ s t : ℝ, S₁ + 1 ≤ s → 1 / 2 ≤ p1nsHt (zyPS (s + 1, t)) := fun s t hs => by
    linarith [p1bx11_ht' (s := s) (by linarith) t]
  have hl : ∀ s t : ℝ, S₁ + 1 ≤ s → p1nsHt (p1ng1Pt S₁ 0) < p1nsHt (zyPS (s + 1, t)) :=
    fun s t hs => (p1ng1_ht_pt_lt 0 t).2 (by linarith)
  have key : ∀ s t : ℝ, S₁ + 1 ≤ s → (a ≠ 0 ∧ s ≤ glLength a - (S₁ + 1)) →
      p1bu1G a (ηA x) (zyPS (s + 1, t)) ∈ (φp).source ∧
        φp (p1bu1G a (ηA x) (zyPS (s + 1, t))) ∈ O := fun s t hs h =>
    ⟨p1bu1G_source _ (hh s t hs),
      (x3 stdCutoff isCutoff_stdCutoff a d ζ hζ s (by linarith) (by linarith [h.2]) t).2⟩
  constructor
  · intro s t hs h
    by_cases ha0 : a = 0
    · rw [p1bxMP, if_pos ha0]
      exact ⟨p1bxPre_inl_source _ (hh s t hs), (x2 _ (hl s t hs)).2⟩
    · rw [p1bxMP, if_neg ha0]
      exact key s t hs ⟨ha0, h.resolve_left ha0⟩
  · intro s t hs h
    by_cases ha0 : a = 0
    · rw [p1bxMM, if_pos ha0]
      refine ⟨p1bxPre_inr_source _ _, x1 _ ?_⟩
      rw [show ((1 - s, -t) : ℝ × ℝ) = (-s + 1, -t) from Prod.ext (by
        change 1 - s = -s + 1; ring) rfl]
      exact hl _ _ (by linarith)
    · rw [p1bxMM, if_neg ha0, zyI_PS (p1bx11_mem ha ha0)]
      have e : ((glLength a + 2 - (1 - s, -t).1, glTwist a - (1 - s, -t).2) : ℝ × ℝ) =
          ((glLength a + s) + 1, glTwist a - -t) := Prod.ext (by
        change glLength a + 2 - (1 - s) = glLength a + s + 1; ring) rfl
      rw [e]
      exact key _ _ (by linarith [h.resolve_left ha0]) ⟨ha0, by linarith⟩

/-- **The relations `P1hnRMix`** for small parameters, and the values away from the neck. -/
theorem P1hnRTr.mix {q : SS} (hq : q ∈ G) {S S' ε : ℝ} (hS : 1 ≤ S) (hS4 : 399 / 400 ≤ p1nnHs S)
    (hSr : Hr ≤ p1nnHs S)
    (hSS : S + 1 ≤ S')
    {Sg : ℝ} (hSg : Sg ≤ S) (hg : ∀ y, p1nnHs Sg < p1nsHt y → ∀ l ∈ Λg, Gg l y = g ∧ Gg l y = g)
    (hε : ∀ b ∈ t4kΛ, ‖b‖ < ε → (∀ z, p1nsHt z ≤ p1nnHs S' → zyB b z = 1) ∧
      ∀ w, p1nsHt w ≤ p1nnHs S' → zyB b (t4kI b w) = 0) {c : ℂ} (hc : c ∈ t4kΛ) (hcε : ‖c‖ < ε)
    (hq1 : ‖a q‖ < ε) (hq2 : ‖a' q‖ < ε)
    (hd : ∀ z, p1nsHt z ≤ p1nnHs (S + 1) → p1nsHt (Dm (κf q) z) ≤ p1nnHs S')
    (hcm : ∀ z, p1nsHt z ≤ p1nnHs (S + 1) → p1nsHt (Cm (κf q) z) ≤ p1nnHs S') :
    P1hnRMix (Gg (lf q)) g (Dm (κf q)) (Cm (κf q)) (a q) (a' q) c (ηA (x q)) (ηB (x' q)) S ∧
      ∀ z, p1bxTh S z ≠ 1 → (a q = 0 ∨ zyB (a q) (Dm (κf q) z) = 1) ∧
        (a' q = 0 ∨ zyB (a' q) z = 1) := by
  have hlow : ∀ z, p1bxTh S z ≠ 1 → p1nsHt z ≤ p1nnHs (S + 1) := fun z hz => by
    by_contra hh
    exact hz (p1bxTh_one (not_le.1 hh).le)
  have hup : ∀ z, p1bxTh S z ≠ 0 → p1nnHs Sg < p1nsHt z := fun z hz => by
    by_contra hh
    exact hz (p1bxTh_zero ((not_lt.1 hh).trans (p1nnHs_mono' hSg)))
  have hlow' : ∀ z, p1nsHt z ≤ p1nnHs (S + 1) → p1nsHt z ≤ p1nnHs S' := fun z hz =>
    hz.trans (p1nnHs_mono' hSS)
  have b1 := H.neck.lt_half q hq
  have b2 := H.neck.lt_half' q hq
  refine ⟨⟨hS, hS4, b1, b2, hc, fun z hz h => H.relP q hq z hz (hSr.trans h),
    H.relM q hq,
    fun w _ ht => (hg w (hup w ht) _ (H.lf_maps hq)).1, fun w hw => ?_⟩, fun z hz => ?_⟩
  rotate_left
  · have h1 := hlow z hz
    refine ⟨?_, ?_⟩
    · by_cases h : (a q) = 0
      · exact Or.inl h
      · exact Or.inr ((hε _ (p1bx11_mem b1 h) hq1).1 _ (hd z h1))
    · by_cases h : (a' q) = 0
      · exact Or.inl h
      · exact Or.inr ((hε _ (p1bx11_mem b2 h) hq2).1 _ (hlow' z h1))
  · have h1 := hlow w hw
    refine ⟨(hε c hc hcε).2 w (hlow' w h1), (hε c hc hcε).2 _ (hcm w h1), ?_, ?_⟩
    · by_cases h : (a q) = 0
      · exact Or.inl h
      · exact Or.inr ((hε _ (p1bx11_mem b1 h) hq1).2 _ (hcm w h1))
    · by_cases h : (a' q) = 0
      · exact Or.inl h
      · exact Or.inr ((hε _ (p1bx11_mem b2 h) hq2).2 _ (hlow' w h1))

end Tr

/-- **For one automorphism of the target** the data are those of `GWMemoir.P1brcTr`. -/
theorem p1hnRTr_const {C : NTChart sphTree2 ntCentre2}
    {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
    {hD : P1NDense hA C.δ C.h0 C.hmono}
    {Bt : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hB : IsStdNeck Bt}
    {hDB : P1NDense hB C.δ C.h0 C.hmono}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
    {P Pn : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Pn] [NormedSpace ℝ Pn] [FiniteDimensional ℝ Pn]
    {G : Set ((parDom V W) 0)} {a a' : (parDom V W) 0 → ℂ}
    {x : (parDom V W) 0 → (p1NEuSc hA C.δ C.h0 C.hmono hD) 0}
    {x' : (parDom V W) 0 → (p1NEuSc hB C.δ C.h0 C.hmono hDB) 0} {g : HolAutS2} {Λ : Set P}
    {Dm Cm : P → S2D} {Nd Nc : P × S2 → S2} {κf : (parDom V W) 0 → P} {κn : (parDom V W) 0 → Pn}
    {B : Set Pn} {N : ℕ} {h₁ : ℝ} {Ψp Ψm : Pn × (ℝ × ℝ) → ℝ × ℝ} {Hr : ℝ}
    (H : P1brcTr C hA hD hB hDB G a a' x x' g Λ Dm Cm Nd Nc κf κn B N h₁ Ψp Ψm Hr) :
    P1hnRTr C hA hD hB hDB G a a' x x' g (fun (_ : P) _ => g) univ κf Λ Dm Cm Nd Nc
      κf κn B N h₁ Ψp Ψm Hr where
  isOpen := H.isOpen
  a_smooth := H.a_smooth
  a'_smooth := H.a'_smooth
  smooth := H.smooth
  smooth' := H.smooth'
  neck := H.neck
  κn_smooth := H.κn_smooth
  κf_smooth := H.κf_smooth
  Λ_open := H.Λ_open
  maps := H.maps
  Nd_smooth := H.Nd_smooth
  Nc_smooth := H.Nc_smooth
  Nd_eq := H.Nd_eq
  Nc_eq := H.Nc_eq
  holD := H.holD
  holC := H.holC
  target := p1hnNear_const g
  lf_smooth := H.κf_smooth
  lf_maps := mapsTo_univ _ _
  relP := H.relP
  relM := H.relM

/-! ## 3. The fibre maps -/

section Main

variable (C : NTChart sphTree2 ntCentre2) (hC1 : ∀ o, C.A.s0 o = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {Bt : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck Bt)
  (hDB : P1NDense hB C.δ C.h0 C.hmono) (hGB : GlueCharts Bt) (hsB : ∀ j, Bt.s0 j = 1)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
  {P Pn : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Pn] [NormedSpace ℝ Pn] [FiniteDimensional ℝ Pn]
  {Pg : Type} [NormedAddCommGroup Pg] [NormedSpace ℝ Pg] [FiniteDimensional ℝ Pg]

set_option hygiene false in
local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "EB" => p1NEuSc hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "ηB" => p1NEta hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "SS" => (parDom V W) 0
set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

variable {G : Set SS} {a a' : SS → ℂ} {x : SS → (EA) 0} {x' : SS → (EB) 0}
  {g : HolAutS2} {Gg : Pg → S2 → HolAutS2} {Λg : Set Pg} {lf : SS → Pg} {Λ : Set P}
  {Dm Cm : P → S2D} {Nd Nc : P × S2 → S2} {κf : SS → P} {κn : SS → Pn} {B : Set Pn} {N : ℕ}
  {h₁ : ℝ} {Ψp Ψm : Pn × (ℝ × ℝ) → ℝ × ℝ} {Hr : ℝ}

include hC1 hAs hG hs1 hGB hsB in
/-- **The fibre maps near a node**: `θ · dg ∘ D^*W⁺` on the first and `dG_w ∘ C^*W⁻` on
the second sphere, for a cut-off `θ = p1bxTh S`, `S` as large as wanted. -/
theorem p1hn5_exists_near (H : P1hnRTr C hA hD hB hDB G a a' x x' g Gg Λg lf Λ Dm Cm Nd Nc κf κn
      B N h₁ Ψp Ψm Hr)
    {b₀ : (p1ndtD2 C.δ C.h0 C.hmono) 0} (hb₀ : P1bxBg C.δ C.h0 C.hmono b₀)
    (hbs : b₀ ∈ (p1ndtD2 C.δ C.h0 C.hmono).smooth)
    {r : ℝ} (hr0 : 0 < r) {u₀ : SS} (hu₀ : u₀ ∈ G) (h0 : a u₀ = 0)
    (hr : P1bwtRad hA C.δ C.h0 C.hmono hD As (x u₀) r)
    (hr' : P1bwtRad hB C.δ C.h0 C.hmono hDB As (x' u₀) r)
    (hsm : ∀ᶠ y in 𝓝 (x u₀), P1bxSmN C.δ C.h0 C.hmono hA hD y) (hHr : Hr < 1) (Sm : ℝ) :
    ∃ (S S' : ℝ) (G' : Set SS) (T : SS → (ntFib C) 0 →L[ℝ] (ntFib C) 0), Sm ≤ S ∧ 1 ≤ S ∧
      399 / 400 ≤ p1nnHs S ∧ IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧
      P1BvFib (V := V) (W := W) (X := ntFib C) (Y := ntFib C) G' T ∧
      ∀ q ∈ G', (∀ z, p1bxTh S z ≠ 1 → p1nsHt (Dm (κf q) z) ≤ p1nnHs S' ∧
        (a q = 0 ∨ zyB (a q) (Dm (κf q) z) = 1) ∧ (a' q = 0 ∨ zyB (a' q) z = 1)) ∧
      ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
        IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
        repC (F : Form E2 sphTree2.X) w.1 → ∃ F' : Form E2 twoSpheres,
          repC (F' : Form E2 sphTree2.X) (T q w).1 ∧
          (∀ z ∈ p1bxWp (a' q), p1bxTh S z = 0 → F' (Sum.inl z) = 0) ∧
          (∀ z ∈ p1bxWp (a' q), 1 / 2 ≤ p1nsHt z → (p1bxTo z).comp (F' (Sum.inl z)) =
            p1bxTh S z • (p1bxTo (p1bxMP (a' q) (ηB (x' q)) z)).comp
              (p1bxOmP g (Dm (κf q)) (a q) (ηA (x q)) F z)) ∧
          ∀ z ∈ p1bxWm (a' q), F' (Sum.inr z) = (p1bxTo (p1bxMM (a' q) (ηB (x' q)) z)).comp
            (p1hnOmM (Gg (lf q)) (Cm (κf q)) (a q) (ηA (x q)) F z) := by
  classical
  have hGo := H.isOpen
  have h0' := H.zero hu₀ h0
  obtain ⟨O, Ge, S₀, Tg, hS₀, hreg⟩ := H.exists_reg (fun j => (hs1 j).ge) hu₀ h0
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h₁1 := H.neck.one_le
  obtain ⟨Sg, hSg⟩ := H.target.exists_ht
  obtain ⟨S₄, hS₄'⟩ := p1brc2_high (max_lt (by norm_num : (399 / 400 : ℝ) < 1) hHr)
  have hS₄ := (le_max_left _ _).trans hS₄'
  obtain ⟨S, hS', hdisc⟩ := p1bx9_exists_S (p1bvA0 C) (p1bvA0_glue C)
    (max (S₀ + 1 + h₁ + N) (max (max Sm Sg) S₄))
  have hS : S₀ + 1 + h₁ + N ≤ S := (le_max_left _ _).trans hS'
  have hSmg : max Sm Sg ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans hS'
  have hSm : Sm ≤ S := (le_max_left _ _).trans hSmg
  have hS4 : 399 / 400 ≤ p1nnHs S :=
    hS₄.trans (p1nnHs_mono' (((le_max_right _ _).trans (le_max_right _ _)).trans hS'))
  have hSr : Hr ≤ p1nnHs S := ((le_max_right _ _).trans hS₄').trans
    (p1nnHs_mono' (((le_max_right _ _).trans (le_max_right _ _)).trans hS'))
  have hS1 : 1 ≤ S := by linarith
  obtain ⟨S₁, hS₁, hd⟩ := p1bx17_maps H.Λ_open H.Nd_smooth H.Nd_eq (H.maps hu₀) (H.fixD hu₀ h0)
    (S + 1)
  obtain ⟨S₂, hS₂, hcm⟩ := p1bx17_maps H.Λ_open H.Nc_smooth H.Nc_eq (H.maps hu₀) (H.fixC hu₀ h0)
    (S + 1)
  set S' := max S₁ S₂ with hS'd
  obtain ⟨ε, hε, hεb⟩ := p1bx17_small_b S'
  -- the fixed parameter
  set m : ℝ := min (min ε r) (min (ntSpA1 C) (1 / 2)) with hm
  have hm0 : 0 < m := lt_min (lt_min hε hr0) (lt_min (ntSpA1_pos C) (by norm_num))
  set c : ℂ := ((m / 2 : ℝ) : ℂ) with hc
  have hcn : ‖c‖ = m / 2 := by
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hcm' : ‖c‖ < m := by rw [hcn]; linarith
  have hcε : ‖c‖ < ε := hcm'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hcr : ‖c‖ < r := hcm'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hcA : ‖c‖ < ntSpA1 C := hcm'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hcΛ : c ∈ t4kΛ := ⟨fun h => by rw [h, norm_zero] at hcn; linarith,
    hcm'.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  -- the neighbourhood
  have hκc : ContinuousAt κf u₀ :=
    (H.κf_smooth.isSc1.isSc0.continuousOn_base).continuousAt (hGo.mem_nhds hu₀)
  have c1 : ContinuousAt (fun q : SS => a q) u₀ :=
    (H.a_smooth.isSc1.isSc0.continuousOn_base).continuousAt (hGo.mem_nhds hu₀)
  have c2 : ContinuousAt (fun q : SS => x q) u₀ :=
    (H.smooth.isSc1.isSc0.continuousOn_base).continuousAt (hGo.mem_nhds hu₀)
  have c3 : ContinuousAt (fun q : SS => a' q) u₀ :=
    (H.a'_smooth.isSc1.isSc0.continuousOn_base).continuousAt (hGo.mem_nhds hu₀)
  have ev : ∀ᶠ q in 𝓝 u₀, q ∈ G ∧ ‖a q‖ < ε ∧ ‖a' q‖ < ε ∧ P1bxSmN C.δ C.h0 C.hmono hA hD (x q) ∧
      (∀ z, p1nsHt z ≤ p1nnHs (S + 1) → p1nsHt (Dm (κf q) z) ≤ p1nnHs S₁) ∧
      (∀ z, p1nsHt z ≤ p1nnHs (S + 1) → p1nsHt (Cm (κf q) z) ≤ p1nnHs S₂) ∧
      (P1bxSmN C.δ C.h0 C.hmono hA hD (x q) → ∀ a : ℂ, ‖a‖ < 1 / 2 → P1bxReg O S₀ a (ηA (x q))) ∧
      (a q ≠ 0 → 4 * N + 2 + 2 * S₀ ≤ glLength (a q)) := by
    have e1 : ∀ᶠ q in 𝓝 u₀, ‖a q‖ < ε :=
      c1.norm.eventually (gt_mem_nhds (by change ‖a u₀‖ < ε; rw [h0, norm_zero]; exact hε))
    have e2 : ∀ᶠ q in 𝓝 u₀, ‖a' q‖ < ε :=
      c3.norm.eventually (gt_mem_nhds (by change ‖a' u₀‖ < ε; rw [h0', norm_zero]; exact hε))
    have e3 := c2.eventually hsm
    have e4 : ∀ᶠ q in 𝓝 u₀, a q ≠ 0 → 4 * (N : ℝ) + 2 + 2 * S₀ ≤ glLength (a q) := by
      have := eventually_le_glLength (4 * (N : ℝ) + 2 + 2 * S₀)
      have h5 : Tendsto (fun q : SS => a q) (𝓝 u₀) (𝓝 (0 : ℂ)) := h0 ▸ c1
      exact h5.eventually this
    filter_upwards [hGo.mem_nhds hu₀, e1, e2, e3, hκc.eventually hd, hκc.eventually hcm,
      c2.eventually hreg, e4] with q q1 q2 q3 q4 q5 q6 q7 q8
    exact ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩
  obtain ⟨G₁, hG₁, hG₁o, hu₁⟩ := _root_.mem_nhds_iff.1 ev
  have hG₁G : G₁ ⊆ G := fun q hq => (hG₁ hq).1
  have hd₁ : IsScDomain (parDom V W) G₁ := (relOpen_of_isOpen hG₁o).isScDomain
  have hmix : ∀ q ∈ G₁, P1hnRMix (Gg (lf q)) g (Dm (κf q)) (Cm (κf q)) (a q) (a' q) c (ηA (x q))
      (ηB (x' q)) S ∧ ∀ z, p1bxTh S z ≠ 1 → (a q = 0 ∨ zyB (a q) (Dm (κf q) z) = 1) ∧
        (a' q = 0 ∨ zyB (a' q) z = 1) :=
    fun q hq => by
      obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hG₁ hq
      exact H.mix q1 hS1 hS4 hSr (hS₁.trans (le_max_left _ _)) ((le_max_right _ _).trans hSmg) hSg
        hεb hcΛ hcε q2 q3
        (fun z hz => (q5 z hz).trans (p1nnHs_mono' (le_max_left _ _)))
        fun z hz => (q6 z hz).trans (p1nnHs_mono' (le_max_right _ _))
  -- the second sphere away from the neck
  have hΩ₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun z => 1 - p1bxTh S (t4kI c z) :=
    contMDiff_const.sub ((contMDiff_p1bxTh S).comp (t4kI c).contMDiff)
  obtain ⟨G₃, hG₃o, hu₃, hG₃, -, T₂, hT₂, hT₂s⟩ := p1hn2_exists_far C hAs C.δ C.h0 C.hmono hA hD hG
    hs1 hB hDB hGB hsB hC1 hG₁o hu₁
    (H.smooth.of_subset hd₁ hG₁G) (H.smooth'.of_subset hd₁ hG₁G) hr hr' hcΛ hcr hcA
    H.target.isOpen (H.target.ghost.comp_pt (t4kI c).contMDiff)
    (Ω := fun q => 1 - p1bxTh S (t4kI c q.2))
    (fun b _ y => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := fun z => 1 - p1bxTh S (t4kI c z)) (b, y)
      (hΩ₂ y) contMDiffAt_snd) (H.lf_smooth.of_subset hd₁ hG₁G) (H.lf_maps hu₀) H.Λ_open
    (Nf := fun p => t4kI c (Nc (p.1, t4kI c p.2)))
    (fun κ hκ y => by
      have h1 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) ∞
          (fun p : P × S2 => (p.1, t4kI c p.2)) (κ, y) :=
        contMDiffAt_fst.prodMk ((t4kI c).contMDiff.contMDiffAt.comp (κ, y) contMDiffAt_snd)
      exact (t4kI c).contMDiff.contMDiffAt.comp (κ, y)
        (ContMDiffAt.comp (κ, y) (H.Nc_smooth κ hκ (t4kI c y)) h1))
    (D := fun κ => p1bxHat c (Cm κ))
    (fun κ hκ y => congrArg (t4kI c) (H.Nc_eq κ hκ (t4kI c y)))
    (fun κ hκ => p1bx17_holo_trans (p1bx17_holo_trans (p1bx17_I_holo c) (H.holC κ hκ))
      (p1bx17_I_holo c))
    (H.κf_smooth.of_subset hd₁ hG₁G) (H.maps hu₀)
  -- the neck part
  have hd₄ : IsOpen G₃ := hG₃o
  have h4G₁ : G₃ ⊆ G₁ := hG₃
  have h4G : G₃ ⊆ G := h4G₁.trans hG₁G
  have hd₅ : IsScDomain (parDom V W) G₃ := (relOpen_of_isOpen hd₄).isScDomain
  obtain ⟨T₃, hT₃, hT₃s⟩ := p1bwt_exists_neckPart C hC1 hA hD hs1 (H.neck.mono h4G) hb₀ Tg hS₀ hS
    hd₄ (H.a_smooth.of_subset hd₅ h4G) (H.smooth.of_subset hd₅ h4G) hbs
    (H.κn_smooth.of_subset hd₅ h4G) hdisc
    (fun q hq => (hG₁ (h4G₁ hq)).2.2.2.1)
    (fun q hq => (hG₁ (h4G₁ hq)).2.2.2.2.2.2.1 (hG₁ (h4G₁ hq)).2.2.2.1 _
      (H.neck.lt_half q (h4G hq)))
    (fun q hq => (hG₁ (h4G₁ hq)).2.2.2.2.2.2.2)
    (fun q hq => H.holD _ (H.maps (h4G hq))) (fun q hq => H.holC _ (H.maps (h4G hq)))
  refine ⟨S, S', G₃, fun q => T₂ q + T₃ q, hSm, hS1, hS4, hd₄, hu₃, h4G, hT₂.add hd₄ hT₃, ?_⟩
  intro q hq
  obtain ⟨M, M'⟩ := hmix q (h4G₁ hq)
  refine ⟨fun z hz => ⟨((hG₁ (h4G₁ hq)).2.2.2.2.1 z ?_).trans (p1nnHs_mono' (le_max_left _ _)),
    M' z hz⟩, fun F w hF hw => ?_⟩
  · by_contra hh
    exact hz (p1bxTh_one (not_le.1 hh).le)
  · obtain ⟨ν, -, n2, n3, n4⟩ := hT₃s q hq F w hF hw
    have r2 := hT₂s q hq (p1hn5_rel M) F w hF hw
    exact ⟨p1hnRF' (Gg (lf q)) (Cm (κf q)) M.mem (ηA (x q)) (ηB (x' q)) S F ν, r2.add n2,
      fun z hz h => p1hn5_inl_zero M n3 hz h, fun z hz h => p1hn5_inl M n3 hz h,
      fun z hz => p1hn5_inr M n4 hz⟩

end Main

end GWMemoir
