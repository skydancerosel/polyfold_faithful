import GWMemoir.P1Hn3
import GWMemoir.P1He4

/-!
# The fibre maps across a node for a target map depending on the point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), Theorem 2.57 (pp. 57–58), Theorem 5.1 (pp. 135–147) and Lemma 3.17
(pp. 72–74), for charts at the centres `y ↦ M_{c(y)}(u₀(y))`.

The statement of `GWMemoir.P1BunWa2` for two families `G¹_{λ,y}`, `G²_{λ,y}` of automorphisms of the
target, for the two spheres, equal to one automorphism `g` near the node.

* `P1hnNear`: the two families; `p1hnNear_const`: one automorphism; `p1hnNear_of`: families
  `M_{c'(λ,y)}⁻¹ ∘ M_{c(λ,y)}` with `c`, `c'` constant near the node;
* `P1hnTr`: the data; `P1hnTr.exists_reg`, `P1hnTr.mix`; `p1hnTr_const`: the case of one
  automorphism;
* `P1hnGoal`: the relation of the forms;
* **`p1hn_exists`**: the fibre maps near a map with a node.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "NN" => Fin (Module.finrank ℝ E2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. Families equal to one automorphism near the node -/

section Near

variable {Pg : Type} [NormedAddCommGroup Pg] [NormedSpace ℝ Pg]

/-- **Two families of automorphisms of the target**, for the two spheres, which are `g` near the
node. -/
structure P1hnNear (g : HolAutS2) (Gm Gg : Pg → S2 → HolAutS2) (Λ : Set Pg) : Prop where
  isOpen : IsOpen Λ
  main : P1hnTg Λ Gm
  ghost : P1hnTg Λ Gg
  near : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ l ∈ Λ, Gm l y = g ∧ Gg l y = g

/-- One automorphism. -/
theorem p1hnNear_const (g : HolAutS2) :
    P1hnNear g (fun (_ : Pg) _ => g) (fun _ _ => g) univ where
  isOpen := isOpen_univ
  main := p1hnTg_const _ g
  ghost := p1hnTg_const _ g
  near := Eventually.of_forall fun _ _ _ => ⟨rfl, rfl⟩

/-- **The families `M_{c'(λ,y)}⁻¹ ∘ M_{c(λ,y)}`**, for parameters which are constant near the
node. -/
theorem p1hnNear_of {Λ : Set Pg} (hΛ : IsOpen Λ) {cm cm' cg cg' : Pg → S2 → p1Conf3}
    {p p' : p1Conf3}
    (hm : ∀ l ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pg).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun q : Pg × S2 => cm q.1 q.2) (l, y))
    (hm' : ∀ l ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pg).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun q : Pg × S2 => cm' q.1 q.2) (l, y))
    (hg : ∀ l ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pg).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun q : Pg × S2 => cg q.1 q.2) (l, y))
    (hg' : ∀ l ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pg).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun q : Pg × S2 => cg' q.1 q.2) (l, y))
    (hn : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ l ∈ Λ, cm l y = p ∧ cm' l y = p' ∧ cg l y = p ∧ cg' l y = p') :
    P1hnNear (p1hnAut p p') (fun l y => p1hnAut (cm l y) (cm' l y))
      (fun l y => p1hnAut (cg l y) (cg' l y)) Λ where
  isOpen := hΛ
  main := p1hnTg_of hm hm'
  ghost := p1hnTg_of hg hg'
  near := by
    filter_upwards [hn] with y h l hl
    obtain ⟨h1, h2, h3, h4⟩ := h l hl
    exact ⟨by rw [h1, h2], by rw [h3, h4]⟩

lemma p1hn_exists_Hs {H : ℝ} (hH : H < 1) : ∃ S : ℝ, H < p1nnHs S := by
  have h1 := p1bwt_tendsto 1 0 0 rfl
  have h2 := (p1bx17_cont.tendsto (pt 2 : S2)).comp h1
  rw [p1nsHt_pt2] at h2
  obtain ⟨s, hs⟩ := (h2.eventually (lt_mem_nhds hH)).exists
  exact ⟨_, hs.trans_eq (p1bx17_ht_PS _)⟩

/-- **The families are `g` above some height.** -/
theorem P1hnNear.exists_ht {g : HolAutS2} {Gm Gg : Pg → S2 → HolAutS2} {Λ : Set Pg}
    (H : P1hnNear g Gm Gg Λ) : ∃ S₀ : ℝ, ∀ y, p1nnHs S₀ < p1nsHt y → ∀ l ∈ Λ,
      Gm l y = g ∧ Gg l y = g := by
  obtain ⟨h, h1, h2⟩ := p1ng1_ht_nhds H.near
  obtain ⟨S₀, hS⟩ := p1hn_exists_Hs h1
  exact ⟨S₀, fun y hy => h2 y (hS.trans hy)⟩

end Near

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

/-- **A family of domain maps `(D, C)`** with neck data over `G`, for the changes `G¹`,
`G²` of the target:
`a`, `x` are the gluing parameter and the section of the source, `a'`, `x'` those of the target. -/
structure P1hnTr (G : Set SS) (a a' : SS → ℂ) (x : SS → (EA) 0) (x' : SS → (EB) 0) (g : HolAutS2)
    (Gm Gg : Pg → S2 → HolAutS2) (Λg : Set Pg) (lf : SS → Pg)
    (Λ : Set P) (Dm Cm : P → S2D) (Nd Nc : P × S2 → S2) (κf : SS → P) (κn : SS → Pn)
    (B : Set Pn) (N : ℕ) (h₁ : ℝ)
    (Ψp Ψm : Pn × (ℝ × ℝ) → ℝ × ℝ) : Prop where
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
  target : P1hnNear g Gm Gg Λg
  lf_smooth : IsScSmooth (E := parDom V W) (F := ScBanach.const Pg) G lf
  lf_maps : MapsTo lf G Λg
  relP : ∀ q ∈ G, ∀ z ∈ p1bxWp (a' q),
    p1bxMP (a' q) (ηB (x' q)) z =
      (p1hnGP (a' q) (Gm (lf q)) (Gg (lf q)) z).φ (p1bxMP (a q) (ηA (x q)) (Dm (κf q) z))
  relM : ∀ q ∈ G, ∀ w ∈ p1bxWm (a' q),
    p1bxMM (a' q) (ηB (x' q)) w =
      (p1hnGM (a' q) (Gm (lf q)) (Gg (lf q)) w).φ (p1bxMM (a q) (ηA (x q)) (Cm (κf q) w))
  conj : ∀ q ∈ G, a q ≠ 0 → ∀ w, Cm (κf q) w = t4kI (a q) (Dm (κf q) (t4kI (a' q) w))

variable {C hA hD hB hDB} {G : Set SS} {a a' : SS → ℂ} {x : SS → (EA) 0} {x' : SS → (EB) 0}
  {g : HolAutS2} {Gm Gg : Pg → S2 → HolAutS2} {Λg : Set Pg} {lf : SS → Pg} {Λ : Set P} {Dm Cm : P →
      S2D}
  {Nd Nc : P × S2 → S2} {κf : SS → P} {κn : SS → Pn} {B : Set Pn} {N : ℕ} {h₁ : ℝ}
  {Ψp Ψm : Pn × (ℝ × ℝ) → ℝ × ℝ}
  (H : P1hnTr C hA hD hB hDB G a a' x x' g Gm Gg Λg lf Λ Dm Cm Nd Nc κf κn B N h₁ Ψp Ψm)

include H

lemma P1hnTr.zero {q : SS} (hq : q ∈ G) (h : (a q) = 0) : (a' q) = 0 := (H.neck.zero_iff q hq).2 h

/-- Over a map with a node `D` fixes `e₂`. -/
theorem P1hnTr.fixD {q : SS} (hq : q ∈ G) (h : (a q) = 0) : Dm (κf q) (pt 2) = pt 2 := by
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
theorem P1hnTr.fixC {q : SS} (hq : q ∈ G) (h : (a q) = 0) : Cm (κf q) (pt 2) = pt 2 := by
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
theorem P1hnTr.exists_reg (hs0 : ∀ j, 1 ≤ A.s0 j) {u₀ : SS} (hu₀ : u₀ ∈ G) (h0 : (a u₀) = 0) :
    ∃ (O : Set E2) (Ge : E2 → E2) (S₀ : ℝ), P1bxTg g.φ O Ge ∧ 1 ≤ S₀ ∧ ∀ᶠ x in 𝓝 (x u₀),
      P1bxSmN C.δ C.h0 C.hmono hA hD x → ∀ a : ℂ, ‖a‖ < 1 / 2 → P1bxReg O S₀ a (ηA x) := by
  have h0' := H.zero hu₀ h0
  have hKs : ∀ v ∈ ({φp (p1NPre p1NLoc (ηA (x u₀)) (Sum.inr (pt 2)))} : Set E2),
      g.φ ((φp).symm v) ∈ (φp).source := by
    rintro _ rfl
    have h1 : (φp).symm (φp (p1NPre p1NLoc (ηA (x u₀)) (Sum.inr (pt 2)))) = _ :=
      (φp).left_inv (p1ng1_inr_source _ _)
    have h2 := H.relM u₀ hu₀ (pt 2) (Or.inl h0')
    rw [p1hnGM_far (H.neck.lt_half' u₀ hu₀) (Or.inl h0'),
      (H.target.near.self_of_nhds _ (H.lf_maps hu₀)).2, p1bxMM, if_pos h0', p1bxMM, if_pos h0,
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

/-- **The relations `P1hnMix`** for small parameters. -/
theorem P1hnTr.mix {q : SS} (hq : q ∈ G) {S S' ε : ℝ} (hS : 1 ≤ S) (hSS : S + 1 ≤ S')
    {Sg : ℝ} (hSg : Sg ≤ S) (hg : ∀ y, p1nnHs Sg < p1nsHt y → ∀ l ∈ Λg, Gm l y = g ∧ Gg l y = g)
    (hε : ∀ b ∈ t4kΛ, ‖b‖ < ε → (∀ z, p1nsHt z ≤ p1nnHs S' → zyB b z = 1) ∧
      ∀ w, p1nsHt w ≤ p1nnHs S' → zyB b (t4kI b w) = 0) {c : ℂ} (hc : c ∈ t4kΛ) (hcε : ‖c‖ < ε)
    (hq1 : ‖a q‖ < ε) (hq2 : ‖a' q‖ < ε)
    (hd : ∀ z, p1nsHt z ≤ p1nnHs (S + 1) → p1nsHt (Dm (κf q) z) ≤ p1nnHs S')
    (hcm : ∀ z, p1nsHt z ≤ p1nnHs (S + 1) → p1nsHt (Cm (κf q) z) ≤ p1nnHs S') :
    P1hnMix (p1hnGP (a' q) (Gm (lf q)) (Gg (lf q))) (p1hnGM (a' q) (Gm (lf q)) (Gg (lf q))) g
      (Dm (κf q)) (Cm (κf q)) (a q) (a' q) c (ηA (x q)) (ηB (x' q)) S := by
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
  refine ⟨hS, b1, b2, hc, H.neck.zero_iff q hq, H.relP q hq, H.relM q hq, H.conj q hq,
    fun h w => p1hnGM_ne h w,
    fun z hz ht => p1hnGP_near b2 (fun y hy => (hg y hy _ (H.lf_maps hq)).1)
      (fun y hy => (hg y hy _ (H.lf_maps hq)).2) (fun h w hw => (hε _ (p1bx11_mem b2 h) hq2).2 w
        (hw.trans (p1nnHs_mono' (by linarith)))) hz (hup z ht),
    fun w hw ht => p1hnGM_near b2 (fun y hy => (hg y hy _ (H.lf_maps hq)).2) hw (hup w ht),
    fun z hz => ?_, fun w hw => ?_⟩
  · have h1 := hlow z hz
    refine ⟨(hε c hc hcε).1 z (hlow' z h1), (hε c hc hcε).1 _ (hd z h1), ?_, ?_⟩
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

/-- **For one automorphism of the target** the data are those of `GWMemoir.P1bwtTr`. -/
theorem p1hnTr_const {C : NTChart sphTree2 ntCentre2}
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
    {B : Set Pn} {N : ℕ} {h₁ : ℝ} {Ψp Ψm : Pn × (ℝ × ℝ) → ℝ × ℝ}
    (H : P1bwtTr C hA hD hB hDB G a a' x x' g Λ Dm Cm Nd Nc κf κn B N h₁ Ψp Ψm) :
    P1hnTr C hA hD hB hDB G a a' x x' g (fun (_ : P) _ => g) (fun _ _ => g) univ κf Λ Dm Cm Nd Nc
      κf κn B N h₁ Ψp Ψm where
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
  relP := fun q hq z hz => by rw [p1hnGP_const]; exact H.relP q hq z hz
  relM := fun q hq w hw => by rw [p1hnGM_const]; exact H.relM q hq w hw
  conj := H.conj

/-! ## 3. The fibre maps -/

section Goal

variable (C : NTChart sphTree2 ntCentre2)

set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- **What the fibre maps do**: `a`, `η` belong to the source, `a'`, `η'` to the target; `g⁺`, `g⁻`
are the changes of the target on the two spheres. -/
def P1hnGoal (gP gM : S2 → HolAutS2) (D Cd : S2D) (a a' : ℂ) (η η' : Section E2 twoSpheres)
    (w w' : (ntFib C) 0) : Prop :=
  ∀ F : Form E2 twoSpheres,
    IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
    repC (F : Form E2 sphTree2.X) w.1 → ∃ F' : Form E2 twoSpheres,
      repC (F' : Form E2 sphTree2.X) w'.1 ∧
      (a' = 0 →
        (∀ z, (p1bu1M η' z).comp (F' (Sum.inl z)) = p1hnOmP gP D a η F z) ∧
        ∀ z, (p1bxKM η' z).comp (F' (Sum.inr z)) = p1hnOmM gM Cd a η F z) ∧
      ∀ ha' : a' ∈ t4kΛ, (p1bu1TrN ha' η' (p1bu1_hU _)).H F' = p1hnOmP gP D a η F

/-- For one automorphism it is `GWMemoir.P1bxGoal`. -/
theorem p1hnGoal_const {g : HolAutS2} {D Cd : S2D} {a a' : ℂ} {η η' : Section E2 twoSpheres}
    {w w' : (ntFib C) 0} :
    P1hnGoal C (fun _ => g) (fun _ => g) D Cd a a' η η' w w' ↔ P1bxGoal C g D Cd a a' η η' w w' :=
  Iff.rfl

end Goal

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

variable {G : Set SS} {a a' : SS → ℂ} {x : SS → (EA) 0} {x' : SS → (EB) 0}
  {g : HolAutS2} {Gm Gg : Pg → S2 → HolAutS2} {Λg : Set Pg} {lf : SS → Pg} {Λ : Set P}
  {Dm Cm : P → S2D} {Nd Nc : P × S2 → S2} {κf : SS → P} {κn : SS → Pn} {B : Set Pn} {N : ℕ}
  {h₁ : ℝ} {Ψp Ψm : Pn × (ℝ × ℝ) → ℝ × ℝ}

include hC1 hAs hG hs1 hGB hsB in
/-- **The fibre maps near a map with a node.** -/
theorem p1hn_exists (H : P1hnTr C hA hD hB hDB G a a' x x' g Gm Gg Λg lf Λ Dm Cm Nd Nc κf κn B N h₁
    Ψp Ψm)
    {b₀ : (p1ndtD2 C.δ C.h0 C.hmono) 0} (hb₀ : P1bxBg C.δ C.h0 C.hmono b₀)
    (hbs : b₀ ∈ (p1ndtD2 C.δ C.h0 C.hmono).smooth)
    {r : ℝ} (hr0 : 0 < r) {u₀ : SS} (hu₀ : u₀ ∈ G) (h0 : a u₀ = 0)
    (hr : P1bwtRad hA C.δ C.h0 C.hmono hD As (x u₀) r)
    (hr' : P1bwtRad hB C.δ C.h0 C.hmono hDB As (x' u₀) r)
    (hsm : ∀ᶠ y in 𝓝 (x u₀), P1bxSmN C.δ C.h0 C.hmono hA hD y) :
    ∃ (G' : Set SS) (T : SS → (ntFib C) 0 →L[ℝ] (ntFib C) 0), IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧
      P1BvFib (V := V) (W := W) (X := ntFib C) (Y := ntFib C) G' T ∧
      ∀ q ∈ G', ∀ w, P1hnGoal C (p1hnGP (a' q) (Gm (lf q)) (Gg (lf q)))
        (p1hnGM (a' q) (Gm (lf q)) (Gg (lf q))) (Dm (κf q)) (Cm (κf q)) (a q) (a' q) (ηA (x q)) (ηB
            (x' q))
        w (T q w) := by
  classical
  have hGo := H.isOpen
  have h0' := H.zero hu₀ h0
  obtain ⟨O, Ge, S₀, Tg, hS₀, hreg⟩ := H.exists_reg (fun j => (hs1 j).ge) hu₀ h0
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h₁1 := H.neck.one_le
  obtain ⟨Sg, hSg⟩ := H.target.exists_ht
  obtain ⟨S, hS', hdisc⟩ := p1bx9_exists_S (p1bvA0 C) (p1bvA0_glue C) (max (S₀ + 1 + h₁ + N) Sg)
  have hS : S₀ + 1 + h₁ + N ≤ S := (le_max_left _ _).trans hS'
  have hS1 : 1 ≤ S := by linarith
  obtain ⟨S₁, hS₁, hd⟩ := p1bx17_maps H.Λ_open H.Nd_smooth H.Nd_eq (H.maps hu₀) (H.fixD hu₀ h0)
    (S + 1)
  obtain ⟨S₂, hS₂, hcm⟩ := p1bx17_maps H.Λ_open H.Nc_smooth H.Nc_eq (H.maps hu₀) (H.fixC hu₀ h0)
    (S + 1)
  set S' := max S₁ S₂ with hS''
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
  have hmix : ∀ q ∈ G₁, P1hnMix (p1hnGP (a' q) (Gm (lf q)) (Gg (lf q)))
      (p1hnGM (a' q) (Gm (lf q)) (Gg (lf q))) g (Dm (κf q)) (Cm (κf q)) (a q) (a' q) c (ηA (x q))
          (ηB (x' q)) S :=
    fun q hq => by
      obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hG₁ hq
      exact H.mix q1 hS1 (hS₁.trans (le_max_left _ _))
          ((le_max_right _ _).trans hS') hSg hεb hcΛ hcε q2 q3
        (fun z hz => (q5 z hz).trans (p1nnHs_mono' (le_max_left _ _)))
        fun z hz => (q6 z hz).trans (p1nnHs_mono' (le_max_right _ _))
  -- the far parts
  have hΩ₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun z => 1 - p1bxTh S z :=
    contMDiff_const.sub (contMDiff_p1bxTh S)
  have hΩ₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun z => 1 - p1bxTh S (t4kI c z) :=
    contMDiff_const.sub ((contMDiff_p1bxTh S).comp (t4kI c).contMDiff)
  obtain ⟨G₂, hG₂o, hu₂, hG₂, -, T₁, hT₁, hT₁s⟩ := p1hn2_exists_far C hAs C.δ C.h0 C.hmono hA hD hG
    hs1 hB hDB hGB hsB hC1 hG₁o hu₁
    (H.smooth.of_subset hd₁ hG₁G) (H.smooth'.of_subset hd₁ hG₁G) hr hr' hcΛ hcr hcA
    H.target.isOpen H.target.main (Ω := fun q => 1 - p1bxTh S q.2)
    (fun b _ y => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := fun z => 1 - p1bxTh S z) (b, y) (hΩ₁ y)
      contMDiffAt_snd) (H.lf_smooth.of_subset hd₁ hG₁G) (H.lf_maps hu₀) H.Λ_open
    H.Nd_smooth H.Nd_eq H.holD (H.κf_smooth.of_subset hd₁ hG₁G) (H.maps hu₀)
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
  have hd₄ : IsOpen (G₂ ∩ G₃) := hG₂o.inter hG₃o
  have h4G₁ : G₂ ∩ G₃ ⊆ G₁ := fun q hq => hG₂ hq.1
  have h4G : G₂ ∩ G₃ ⊆ G := h4G₁.trans hG₁G
  have hd₅ : IsScDomain (parDom V W) (G₂ ∩ G₃) := (relOpen_of_isOpen hd₄).isScDomain
  obtain ⟨T₃, hT₃, hT₃s⟩ := p1bwt_exists_neckPart C hC1 hA hD hs1 (H.neck.mono h4G) hb₀ Tg hS₀ hS
    hd₄ (H.a_smooth.of_subset hd₅ h4G) (H.smooth.of_subset hd₅ h4G) hbs
    (H.κn_smooth.of_subset hd₅ h4G) hdisc
    (fun q hq => (hG₁ (h4G₁ hq)).2.2.2.1)
    (fun q hq => (hG₁ (h4G₁ hq)).2.2.2.2.2.2.1 (hG₁ (h4G₁ hq)).2.2.2.1 _
      (H.neck.lt_half q (h4G hq)))
    (fun q hq => (hG₁ (h4G₁ hq)).2.2.2.2.2.2.2)
    (fun q hq => H.holD _ (H.maps (h4G hq))) (fun q hq => H.holC _ (H.maps (h4G hq)))
  refine ⟨G₂ ∩ G₃, fun q => T₁ q + T₂ q + T₃ q, hd₄, ⟨hu₂, hu₃⟩, h4G,
    ((hT₁.mono hd₄ inter_subset_left).add hd₄ (hT₂.mono hd₄ inter_subset_right)).add hd₄ hT₃, ?_⟩
  intro q hq w F hF hw
  have M := hmix q (h4G₁ hq)
  obtain ⟨ν, -, n2, n3, n4⟩ := hT₃s q hq F w hF hw
  have eP : ∀ y, 1 - p1bxTh S y ≠ 0 →
      Gm (lf q) y = p1hnGP (a' q) (Gm (lf q)) (Gg (lf q)) y := fun y hy =>
    (p1hnGP_far (M.farP y fun h' => hy (by rw [h', sub_self])).2.2.2).symm
  have eM : ∀ y, 1 - p1bxTh S (t4kI c y) ≠ 0 →
      Gg (lf q) (t4kI c y) = p1hnGM (a' q) (Gm (lf q)) (Gg (lf q)) (t4kI c y) := fun y hy =>
    (p1hnGM_far M.lt' ((M.farM _ fun h' => hy (by rw [h', sub_self])).2.2.2.imp_right fun h => by
      rw [h]; exact zero_ne_one)).symm
  have r1 := hT₁s q hq.1 (fun y hy => by rw [eP y hy]; exact p1hn3_rel1 M y hy) F w hF hw
  have r2 := hT₂s q hq.2 (fun y hy => by rw [eM y hy]; exact p1hn3_rel2 M y hy) F w hF hw
  rw [p1hn8G_congr hcΛ F eP] at r1
  rw [p1hn8G_congr hcΛ F eM] at r2
  refine ⟨p1hnF' (p1hnGP (a' q) (Gm (lf q)) (Gg (lf q)))
    (p1hnGM (a' q) (Gm (lf q)) (Gg (lf q))) (Dm (κf q)) (Cm (κf q)) M.mem (ηA (x q)) (ηB
        (x' q)) S F ν,
    (r1.add r2).add n2, fun h => p1hn3_zero M n3 n4 h, fun ha' => p1hn3_ne M n3 n4 ha'.1 ha'⟩

end Main

end GWMemoir
