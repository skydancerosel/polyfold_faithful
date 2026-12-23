import GWMemoir.P1Kj19
import GWMemoir.P1Kj13

/-!
# The memoir's charts at all smooth centres with two nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, for the chain
`A – B – C`.

* **`p1kjc_exists_cen`**: every smooth centre in a twisted chart has a frame, for all charts `ψ₁`,
  `ψ₂` at the nodal values in which `exp` is affine, after linear changes of `ψ₁`, `ψ₂`;
* `p1kjc_exists_D`: a normalized map on the chain lies in a chart of the family of small radius;
* **`p1kjC_exists`**, **`p1kjC_all`**: the memoir's charts exist for all small radii at all smooth
  centres with two nodes.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The frame -/

section Frame

variable {C : NTChart chain3 ntCentre3}

/-- The section of a smooth map `U_x`, on a component. -/
theorem p1kjc_sec_smooth {x : (ntEuSc C) 0} (hx : ∀ i, ContMDiff 𝐈 𝐈 ∞ (p1cgCmp (p1ccUx x) i))
    (i : Fin (chain3.k + 1)) :
    ContMDiff 𝐈 𝓘(ℝ, E3) ∞ fun y => incD (p1kjcBs i y) (p1kjcE x i y) := by
  have hx' : ContMDiff 𝐈 𝐈 ∞ (p1ccUx x) := fun z => by
    obtain ⟨i, y, rfl⟩ := NTSph.exists_comp z
    exact (NTSph.contMDiffAt_comp_iff chain3.k i _ y).2 (hx i y)
  have hs : P1kjSm ntCentre3.fold (p1hiSec ntCentre3.fold (p1ccUx x)) :=
    p1kj_sec_smooth ntCentre3.contMDiff_fold hx' fun y => p1NLocEx_mem_img _ _
  have he : p1hiSec ntCentre3.fold (p1ccUx x) = ntocEta C x := funext fun y => p1NLocInv_ex _ _
  rw [he] at hs
  exact (contMDiff_p1l_incD.comp hs).comp (NTSph.contMDiff_comp chain3.k i)

/-- The map `U_{y₀}` of a smooth centre `u = T · U_{y₀}` is smooth. -/
lemma p1kjc_y0_smooth {u : chain3.X.S → S2} (hs : ∀ i, ContMDiff 𝐈 𝐈 ∞ (p1cgCmp u i))
    (T : P1hdTw chain3.X) {y₀ : (ntEuSc C) 0} (hu : ∀ z, p1Mob (T.c z) (p1ccUx y₀ z) = u z)
    (i : Fin (chain3.k + 1)) : ContMDiff 𝐈 𝐈 ∞ (p1cgCmp (p1ccUx y₀) i) := by
  have e : p1cgCmp (p1ccUx y₀) i = fun y => p1Mob (p1hdInv (p1hhCmp T i y)) (p1cgCmp u i y) :=
    funext fun y => by
      have k : p1Mob (p1hhCmp T i y) (p1cgCmp (p1ccUx y₀) i y) = p1cgCmp u i y := hu _
      rw [← k, p1Mob_p1hdInv, p1MobInv_p1Mob]
  rw [e]
  intro z
  exact ContMDiffAt.comp (g := fun q : p1Conf3 × S2 => p1Mob q.1 q.2)
    (f := fun z => (p1hdInv (p1hhCmp T i z), p1cgCmp u i z)) z (contMDiff_p1Mob _)
    ((p1hdInv_smoothAt (p1hhCmp_smooth T i z)).prodMk (hs i z))

/-- The derivative of the changed chart, in terms of the derivative of `ψ`. -/
lemma p1kjc_lin_near {ψ : OpenPartialHomeomorph S2 E2} (hψ : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2)
    {v v' : S2 → S2} (hv : ∀ y, v' y = v y) (hc : Continuous v) {p : S2} (hp : v p ∈ ψ.source)
    {Θ : S2 → E2 →L[ℝ] E2} {S : S2 → E2 → E2} {R' : E2 →L[ℝ] E2} {R : E2 ≃L[ℝ] E2}
    (hR : ∀ v, R v = R' v)
    (h : ∀ᶠ y in 𝓝 p, ∀ w : E2, (mfderiv 𝐈 𝐈 ψ (v' y) (Θ y w) : E2) = R' (S y w)) :
    ∀ᶠ y in 𝓝 p, ∀ w : E2, (mfderiv 𝐈 𝐈 (p1kjLin ψ R) (v y) (Θ y w) : E2) = S y w := by
  have hsn : ∀ᶠ y in 𝓝 p, v y ∈ ψ.source :=
    hc.continuousAt.eventually (ψ.open_source.mem_nhds hp)
  have hkey : ∀ {q q' : S2}, q = q' → ∀ X : E2,
      (mfderiv 𝐈 𝐈 ψ q X : E2) = (mfderiv 𝐈 𝐈 ψ q' X : E2) := by rintro q _ rfl X; rfl
  filter_upwards [h, hsn] with y hy hy' w
  exact (p1kjLin_mfderiv R hψ hy' _).trans (R.symm_apply_eq.2
    ((hkey (hv y).symm _).trans ((hy w).trans (hR _).symm)))

set_option maxHeartbeats 1000000 in
-- the frames of the three components
/-- **A smooth centre `u = T · U_{y₀}` with two nodes has a frame**, for all charts `ψ₁`, `ψ₂` at
the nodal values in which `exp` is affine, after linear changes of `ψ₁`, `ψ₂`. -/
theorem p1kjc_exists_cen {L : LocalAddition E2 S2} {u : chain3.X.S → S2}
    (hs : ∀ i, ContMDiff 𝐈 𝐈 ∞ (p1cgCmp u i)) (n₁ : p1cgCmp u 0 (pt 2) = p1cgCmp u 1 (pt 2))
    (n₂ : p1cgCmp u 1 (-pt 2) = p1cgCmp u 2 (pt 2)) (T : P1hdTw chain3.X) {y₀ : (ntEuSc C) 0}
    (hu : ∀ z, p1Mob (T.c z) (p1ccUx y₀ z) = u z) {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2}
    (hψ₁ : ψ₁ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2) (hψ₂ : ψ₂ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2)
    (h₁ : p1cgCmp u 0 (pt 2) ∈ ψ₁.source ∧ ψ₁ (p1cgCmp u 0 (pt 2)) = 0)
    (h₂ : p1cgCmp u 2 (pt 2) ∈ ψ₂.source ∧ ψ₂ (p1cgCmp u 2 (pt 2)) = 0)
    (ha₁ : P1kjAff L ψ₁) (ha₂ : P1kjAff L ψ₂) :
    ∃ (Θ : chain3.X.S → E2 →L[ℝ] E2) (R₁ R₂ : E2 ≃L[ℝ] E2),
      P1kjCenC L u Θ (p1kjLin ψ₁ R₁) (p1kjLin ψ₂ R₂) := by
  have m1 := Finset.mem_singleton_self (pt 2 : S2)
  have m2 : (pt 2 : S2) ∈ ({pt 2, -pt 2} : Finset S2) := Finset.mem_insert_self _ _
  have m3 : (-pt 2 : S2) ∈ ({pt 2, -pt 2} : Finset S2) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hE := p1kjc_sec_smooth (p1kjc_y0_smooth hs T hu)
  have hT := p1hhCmp_smooth T
  obtain ⟨t0, t1, t1', t2, te, te'⟩ := p1kjc_twist_near T
  obtain ⟨y₁, y₂⟩ := p1kjc_match C y₀
  have e : ∀ i y, p1Mob (p1hhCmp T i y) (p1NLoc.ex ⟨p1kjcBs i y, p1kjcE y₀ i y⟩) = p1cgCmp u i y :=
    fun i y => hu _
  have hB1 : p1cgCmp u 1 (pt 2) ∈ ψ₁.source := by rw [← n₁]; exact h₁.1
  have hB2 : p1cgCmp u 1 (-pt 2) ∈ ψ₂.source := by rw [n₂]; exact h₂.1
  obtain ⟨Θ₀, a1, a2, a3⟩ := p1kj_frame (p1kjcBs_smooth 0) (hE 0) (hT 0) {pt 2}
    (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact t0)
    (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact p1kjcBs_node)
    (ψ := fun _ => ψ₁) (fun _ _ => hψ₁)
    (fun p hp => by rw [Finset.mem_singleton.1 hp, e]; exact h₁.1)
  obtain ⟨Θ₁, b1, b2, b3⟩ := p1kj_frame (p1kjcBs_smooth 1) (hE 1) (hT 1) {pt 2, -pt 2}
    (fun p hp => by
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact t1
      · rw [Finset.mem_singleton.1 hp]; exact t1')
    (fun p hp => p1kjcBs_ghost (by decide) p) (ψ := p1kjcSel ψ₁ ψ₂)
    (fun p hp => by
      rcases Finset.mem_insert.1 hp with rfl | hp
      · rw [p1kjcSel_pt2]; exact hψ₁
      · rw [Finset.mem_singleton.1 hp, p1kjcSel_neg]; exact hψ₂)
    (fun p hp => by
      rcases Finset.mem_insert.1 hp with rfl | hp
      · rw [p1kjcSel_pt2, e]; exact hB1
      · rw [Finset.mem_singleton.1 hp, p1kjcSel_neg, e]; exact hB2)
  obtain ⟨Θ₂, c1, c2, c3⟩ := p1kj_frame (p1kjcBs_smooth 2) (hE 2) (hT 2) {pt 2}
    (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact t2)
    (fun p hp => p1kjcBs_ghost (by decide) p) (ψ := fun _ => ψ₂) (fun _ _ => hψ₂)
    (fun p hp => by rw [Finset.mem_singleton.1 hp, e]; exact h₂.1)
  have a3 := a3 _ m1
  have b3₁ := b3 _ m2
  have b3₂ := b3 _ m3
  have c3 := c3 _ m1
  have ex1 : p1NLoc.ex ⟨p1kjcBs 1 (pt 2), p1kjcE y₀ 1 (pt 2)⟩ =
      p1NLoc.ex ⟨p1kjcBs 0 (pt 2), p1kjcE y₀ 0 (pt 2)⟩ := y₁.symm
  have ex2 : p1NLoc.ex ⟨p1kjcBs 1 (-pt 2), p1kjcE y₀ 1 (-pt 2)⟩ =
      p1NLoc.ex ⟨p1kjcBs 2 (pt 2), p1kjcE y₀ 2 (pt 2)⟩ := y₂
  rw [p1kjcSel_pt2, ex1, ← te] at b3₁
  rw [p1kjcSel_neg, ex2, te'] at b3₂
  obtain ⟨R₁, hR₁⟩ := p1kj_exists_equiv (p1kjRn_inj (p1kjcBs_smooth 0) (hE 0) (hT 0) hψ₁
    (p := pt 2) p1kjcBs_node (by rw [e]; exact h₁.1))
  obtain ⟨R₂, hR₂⟩ := p1kj_exists_equiv (p1kjRn_inj (p1kjcBs_smooth 2) (hE 2) (hT 2) hψ₂
    (p := pt 2) p1kjcBs_node (by rw [e]; exact h₂.1))
  have n0 := p1kjc_lin_near hψ₁ (e 0) (hs 0).continuous h₁.1 hR₁ a3
  have n1 := p1kjc_lin_near hψ₁ (e 1) (hs 1).continuous hB1 hR₁ b3₁
  have n1' := p1kjc_lin_near hψ₂ (e 1) (hs 1).continuous hB2 hR₂ b3₂
  have n2 := p1kjc_lin_near hψ₂ (e 2) (hs 2).continuous h₂.1 hR₂ c3
  simp only [e] at a1 b1 c1
  have eB : ∀ i : Fin (chain3.k + 1), i ≠ 0 → p1kjcBs i = fun _ => pt 2 := fun i hi =>
    funext fun y => p1kjcBs_ghost hi y
  have eA : p1kjcBs 0 = fun y => y := funext p1kjcBs_zero
  rw [eA] at a1
  rw [eB 1 (by decide)] at b1
  rw [eB 2 (by decide)] at c1
  set Θ : chain3.X.S → E2 →L[ℝ] E2 := fun z => (![Θ₀, Θ₁, Θ₂] : Fin 3 → S2 → E2 →L[ℝ] E2)
    (NTSph.proj chain3.k z).1 (NTSph.proj chain3.k z).2 with hΘ
  have hΘc : ∀ i : Fin (chain3.k + 1), p1kjFr Θ i = (![Θ₀, Θ₁, Θ₂] : Fin 3 → S2 → E2 →L[ℝ] E2) i :=
    fun i => funext fun y => by
      change Θ (NTSph.comp chain3.k i y) = _
      rw [hΘ]; simp only [NTSph.proj_comp]
  have r0 : p1kjFr Θ 0 = Θ₀ := hΘc 0
  have r1 : p1kjFr Θ 1 = Θ₁ := hΘc 1
  have r2 : p1kjFr Θ 2 = Θ₂ := hΘc 2
  refine ⟨Θ, R₁, R₂,
    { smooth := hs
      node₁ := n₁
      node₂ := n₂
      frame_main := by rw [r0]; exact a1
      frame_ghost := fun i hi => ?_
      frame_inj := fun z => ?_
      atlas₁ := p1kjLin_atlas R₁ hψ₁
      atlas₂ := p1kjLin_atlas R₂ hψ₂
      chart₁ := ⟨by rw [p1kjLin_source]; exact h₁.1, by rw [p1kjLin_apply, h₁.2, map_zero]⟩
      chart₂ := ⟨by rw [p1kjLin_source]; exact h₂.1, by rw [p1kjLin_apply, h₂.2, map_zero]⟩
      affine₁ := p1kjLin_aff R₁ hψ₁ ha₁
      affine₂ := p1kjLin_aff R₂ hψ₂ ha₂
      near_main := by
        rw [r0]
        filter_upwards [n0] with y hy w
        rw [hy w, p1kjcBs_zero]
      near_mid₁ := by
        rw [r1]
        filter_upwards [n1] with y hy w
        rw [hy w, p1kjcBs_ghost (by decide)]
      near_mid₂ := by
        rw [r1]
        filter_upwards [n1'] with y hy w
        rw [hy w, p1kjcBs_ghost (by decide)]
      near_end := by
        rw [r2]
        filter_upwards [n2] with y hy w
        rw [hy w, p1kjcBs_ghost (by decide)] }⟩
  · have key : ∀ i : Fin 3, i ≠ 0 → ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun y =>
        p1wiHat (pt 2) (p1cgCmp u i y) (p1kjFr Θ i y) := by
      intro i hi
      fin_cases i
      · exact absurd rfl hi
      · change ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun y =>
          p1wiHat (pt 2) (p1cgCmp u 1 y) (p1kjFr Θ 1 y)
        rw [r1]; exact b1
      · change ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun y =>
          p1wiHat (pt 2) (p1cgCmp u 2 y) (p1kjFr Θ 2 y)
        rw [r2]; exact c1
    exact key i hi
  · obtain ⟨i, y, rfl⟩ := NTSph.exists_comp z
    have key : ∀ i : Fin 3, Injective (p1kjFr Θ i y) := by
      intro i
      fin_cases i
      · change Injective (p1kjFr Θ 0 y); rw [r0]; exact a2 y
      · change Injective (p1kjFr Θ 1 y); rw [r1]; exact b2 y
      · change Injective (p1kjFr Θ 2 y); rw [r2]; exact c2 y
    exact key i

end Frame

/-! ## 2. The charts -/

section Fam

variable (B : P1hiBase) (Q : P1hiExt B)

/-- A normalized map on the chain lies in a chart of the family over `a = 0`, with radius at most
`ρ`. -/
theorem p1kjc_exists_D {ρ : ℝ} (hρ : 0 < ρ) (m : Fin 3) {w₀ w₁ : S2} {u : C(chain3.X.S, S2)}
    (hu : u ∈ p1hiGoodC (B.CC.δ 0) w₀ w₁) : ∃ D : P1hhDat, P1hhOK B.CC D ∧ P1hiCc B D.r ∧
      D.r ≤ ρ ∧ Q.QC D ∧ D.lab = p1cdTau m ∧ ∃ y : (ntEuSc B.CC) 0, ‖y‖ < D.r ∧
        ∀ z, p1Mob (D.A.c z) (p1ccUx y z) = u z := by
  obtain ⟨rC, hrC, hCc⟩ := p1hi_exists_Cc B
  have qC := (p1hiSmC_of_rad B.CC (Q := fun r => P1hiCc B r ∧ r ≤ ρ) (lt_min hrC hρ) fun r _ h =>
    ⟨hCc r (h.trans (min_le_left _ _)), h.trans (min_le_right _ _)⟩).and _ Q.smC
  obtain ⟨T, -, hT⟩ := p1hi_countable_goodC B.CC B.C_hL B.C_hσ qC (p1cdTau m) w₀ w₁
  obtain ⟨⟨D, ⟨h1, ⟨h2, h3⟩, h4⟩, h5⟩, -, y, hy, he⟩ := hT u hu
  refine ⟨D, h1, h2, h3, h4, h5, y, hy, fun z => ?_⟩
  rw [← p1hv2_U B.C_hL y]
  exact congrFun he z

variable {L : LocalAddition E2 S2} {u : chain3.X.S → S2} {Θ : chain3.X.S → E2 →L[ℝ] E2}
  {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2}

/-- **The memoir's chart with two nodes exists for all small radii**, at every normalized smooth
centre. -/
theorem p1kjC_exists (hC : P1kjCenC L u Θ ψ₁ ψ₂) (hc : Continuous u) (m : Fin 3) {w₀ w₁ : S2}
    (hu : (⟨u, hc⟩ : C(chain3.X.S, S2)) ∈ p1hiGoodC (B.CC.δ 0) w₀ w₁) :
    ∃ ε > 0, ∀ r s, 0 < r → 0 < s → r ≤ ε → s ≤ ε →
      ∃ Ψ, P1kjChartC Q L u Θ ψ₁ ψ₂ (p1cdTau m) r s Ψ := by
  obtain ⟨r₀, hr₀, HE⟩ := p1kjc_two_emb B.C_hσ B.C_h1 B.C_hL
    (p1hi_ndtWt : P1ndtWt B.CC.δ 1 Real.pi)
  obtain ⟨D, h, hCc, hD, hq, hl, y, hy, he⟩ := p1kjc_exists_D B Q hr₀ m hu
  obtain ⟨ε, hε, H⟩ := HE hC hD hy he
  refine ⟨ε, hε, fun r s hr hs hrε hsε => ?_⟩
  obtain ⟨τ, g, hd, -, hτ⟩ := H r s hr hs hrε hsε
  have hinj : Injective τ := fun x x' e => by
    rw [← hd.left_inv x (mem_univ _), e, hd.left_inv x' (mem_univ _)]
  have hU := fun x => p1hv2_U B.C_hL x
  refine ⟨_, D, h, ⟨m, hl⟩, hCc, hq, hr, hs, τ, hinj, rfl, ⟨g, hd⟩, fun q => ?_⟩
  obtain ⟨e0, k00, k10, k01, k11⟩ := hτ q
  have ea1 : (τ q).down.1.1.1 = q.down.1.1.1 := congrArg Prod.fst e0
  have ea2 : (τ q).down.1.1.2 = q.down.1.1.2 := congrArg Prod.snd e0
  refine ⟨fun a1 a2 => ?_, fun a1 a2 => ?_, fun a2 a1 => ?_, fun a1 a2 => ?_⟩
  · obtain ⟨k1, k2⟩ := p1hhObj_dom_u_00 (h := h) (q := (τ q).down) (ea1.trans a1) (ea2.trans a2)
    rw [hl] at k1
    refine ⟨k1, k2.trans (heq_of_eq ?_)⟩
    rw [hU]; exact k00 a1 a2
  · have a1' : (τ q).down.1.1.1 ≠ 0 := fun h => a1 (ea1.symm.trans h)
    obtain ⟨k1, k2⟩ := p1hhObj_dom_u_10 (h := h) (q := (τ q).down) a1' (ea2.trans a2)
    have hh := p1hh_half₁ (τ q).down
    rw [hl] at k1
    have key : ∀ (a' a : ℂ) (h1 : a' ≠ 0) (h2 : ‖a'‖ < 1 / 2) (h3 : a ≠ 0) (e : a' = a),
        ∃ ha : ‖a‖ < 1 / 2, p1CDom10F (p1cdTau m) a' h1 h2 = p1CDom10F (p1cdTau m) a h3 ha := by
      rintro a' _ h1 h2 h3 rfl; exact ⟨h2, rfl⟩
    obtain ⟨ha, k3⟩ := key _ _ a1' hh a1 ea1
    refine ⟨ha, k1.trans k3, k2.trans (heq_of_eq ?_)⟩
    rw [hU, ea1]; exact k10 a1 a2
  · have a2' : (τ q).down.1.1.2 ≠ 0 := fun h => a2 (ea2.symm.trans h)
    obtain ⟨k1, k2⟩ := p1hhObj_dom_u_01 (h := h) (q := (τ q).down) (ea1.trans a1) a2'
    have hh := p1hh_half₂ (τ q).down
    rw [hl] at k1
    have key : ∀ (a' a : ℂ) (h1 : a' ≠ 0) (h2 : ‖a'‖ < 1 / 2) (h3 : a ≠ 0) (e : a' = a),
        ∃ ha : ‖a‖ < 1 / 2, p1CDom01F (p1cdTau m) a' h1 h2 = p1CDom01F (p1cdTau m) a h3 ha := by
      rintro a' _ h1 h2 h3 rfl; exact ⟨h2, rfl⟩
    obtain ⟨ha, k3⟩ := key _ _ a2' hh a2 ea2
    refine ⟨ha, k1.trans k3, k2.trans (heq_of_eq ?_)⟩
    rw [hU, ea2]; exact k01 a1 a2
  · have a1' : (τ q).down.1.1.1 ≠ 0 := fun h => a1 (ea1.symm.trans h)
    have a2' : (τ q).down.1.1.2 ≠ 0 := fun h => a2 (ea2.symm.trans h)
    obtain ⟨k1, k2⟩ := p1hhObj_dom_u_11 (h := h) (q := (τ q).down) a1' a2'
    have hh := p1hh_half₁ (τ q).down
    have hh' := p1hh_half₂ (τ q).down
    rw [hl] at k1
    have key : ∀ (a' a c' c : ℂ) (h1 : a' ≠ 0) (h2 : ‖a'‖ < 1 / 2) (h1' : c' ≠ 0)
        (h2' : ‖c'‖ < 1 / 2) (h3 : a ≠ 0) (h3' : c ≠ 0) (e : a' = a) (e' : c' = c),
        ∃ (ha : ‖a‖ < 1 / 2) (hc : ‖c‖ < 1 / 2), p1CDom11F (p1cdTau m) a' c' h1 h2 h1' h2' =
          p1CDom11F (p1cdTau m) a c h3 ha h3' hc := by
      rintro a' _ c' _ h1 h2 h1' h2' h3 h3' rfl rfl; exact ⟨h2, h2', rfl⟩
    obtain ⟨ha, hc, k3⟩ := key _ _ _ _ a1' hh a2' hh' a1 a2 ea1 ea2
    refine ⟨ha, hc, k1.trans k3, k2.trans (heq_of_eq ?_)⟩
    rw [hU, ea1, ea2]; exact k11 a1 a2

/-- **The memoir's charts at all smooth centres with two nodes**: the statement `P1kjCAll`.  Let `u`
be the map of a stable map on the chain, of the class `[ℙ¹]`, smooth on the three spheres.  There is
an automorphism `f` of the domain such that for `u' = u ∘ f` and every local addition `L` which is
affine in charts `ψ₁`, `ψ₂` at the two nodal values there are a frame `Θ` of `u'^*TS²`, linear
changes of `ψ₁`, `ψ₂`, and a bound `ε` such that the memoir's chart `(a₁, a₂, η) ↦ ⊕_a exp_{u'}(Θη)`
exists for all radii `r, s ≤ ε`. -/
theorem p1kjC_all : P1kjCAll B Q := by
  intro m u hreg hm hA0 hA1 hA2 hs
  obtain ⟨w₀, -, w₁, -, u', hu', f, hf⟩ := p1hi_norm_chain B.CC.hδ0 (B.CC.hδ 0).le dense_univ
    (p1cdTau m) hreg hm hA0 hA1 hA2
  have hu : ContMDiff 𝐈 𝐈 ∞ u := fun z => by
    obtain ⟨i, y, rfl⟩ := NTSph.exists_comp z
    exact (NTSph.contMDiffAt_comp_iff chain3.k i _ y).2 (hs i y)
  have hs' : ∀ i, ContMDiff 𝐈 𝐈 ∞ (p1cgCmp (fun z : chain3.X.S => u' z) i) := fun i => by
    have e : (fun z : chain3.X.S => u' z) = fun z => u (f.φ z) := funext hf
    rw [e]
    exact (hu.comp f.φ.contMDiff).comp (NTSph.contMDiff_comp chain3.k i)
  refine ⟨u', f, hf, fun L ψ₁ ψ₂ hψ₁ hψ₂ h₁ h₂ ha₁ ha₂ => ?_⟩
  obtain ⟨n₁, n₂⟩ := p1cg_matching_nodes (u := fun z : chain3.X.S => u' z) hu'.2.1
  obtain ⟨D, -, -, -, -, -, y, -, he⟩ := p1kjc_exists_D B Q one_pos m hu'
  obtain ⟨Θ, R₁, R₂, hC⟩ := p1kjc_exists_cen hs' n₁ n₂ D.A he hψ₁ hψ₂ h₁ h₂ ha₁ ha₂
  exact ⟨Θ, R₁, R₂, hC, p1kjC_exists B Q hC u'.continuous m hu'⟩

end Fam

end GWMemoir
