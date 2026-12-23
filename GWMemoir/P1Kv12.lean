import GWMemoir.P1Kv11

/-!
# The memoir's charts at a triple point cover the stable maps of this type

* `p1kvT_emb`: coordinate changes on two spheres which keep the sections vanishing at `e₀` give an
  open sc-embedding of the parameter sets with a modulus;
* **`p1kvT_cover`**: every stable map with one node and with the three marked points on the sphere
  of area `0` (type `T`) is isomorphic to a stable map over `a = 0` in one of the memoir's charts of
  `p1kjFam`; the centre of this chart is `C^∞` on both spheres.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

section Emb

variable {C : NTChart sphTree2 ntCentre2} {hle : P1NBLe C} (hE : P1TripObjE0 C) (hEc : P1TripEc C)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EU2" => p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
local notation "ηC" => p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
local notation "𝐎" => p1hfO (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
  (p1nb_sigDisc C) C.hδ0 hβ
set_option quotPrecheck false in
local notation "EN" => (ScBanach.const ℂ).prod EU2
set_option quotPrecheck false in
local notation "ET" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)

set_option maxHeartbeats 1000000 in
-- the maps `F`, `G` are restricted to the sections vanishing at `e₀`
include hE hEc in
/-- **The coordinate change with the modulus.** -/
theorem p1kvT_emb {D : P1hgDat} {t r s : ℝ} (ht : 0 < t) (hr : 0 < r) (hs : 0 < s) (hte : t ≤ D.t)
    {V V' : Set (EN 0)} {F G : EN 0 → EN 0} (hV : IsOpen V) (hF : IsScSmooth V F) (hV' : IsOpen V')
    (hG : IsScSmooth V' G) (k1 : 𝐎 (D.nod.cut hr hs) ⊆ V)
    (k2 : ∀ x ∈ 𝐎 (D.nod.cut hr hs), F x ∈ 𝐎 D.nod ∧ F x ∈ V')
    (k3 : ∀ y ∈ V', y ∈ 𝐎 D.nod → G y ∈ 𝐎 (D.nod.cut hr hs))
    (k4 : ∀ x ∈ 𝐎 (D.nod.cut hr hs), G (F x) = x) (k5 : ∀ y ∈ V', y ∈ 𝐎 D.nod → F (G y) = y)
    (k7 : ∀ x ∈ 𝐎 (D.nod.cut hr hs), (F x).1 = x.1)
    (z1 : ∀ x ∈ V, ηC x.2 (Sum.inl (pt 0)) = 0 → ηC (F x).2 (Sum.inl (pt 0)) = 0)
    (z2 : ∀ x ∈ V', ηC x.2 (Sum.inl (pt 0)) = 0 → ηC (G x).2 (Sum.inl (pt 0)) = 0) :
    ∃ (τ : p1hgOU C hβ (D.cut ht hr hs) → p1hgOU C hβ D)
      (g : p1hgOU C hβ D → p1hgOU C hβ (D.cut ht hr hs)),
      (p1hgPoly C hβ (D.cut ht hr hs)).IsScDiffeoOn (p1hgPoly C hβ D) τ g univ (τ '' univ) ∧
      ∀ q, (τ q).down.1.1.1 = q.down.1.1.1 ∧
        p1ttJ C hle q.down.1 ∈ 𝐎 (D.nod.cut hr hs) ∧
        p1ttJ C hle (τ q).down.1 = F (p1ttJ C hle q.down.1) := by
  have hz : ∀ z : ET 0, ηC (p1ttJ C hle z).2 (Sum.inl (pt 0)) = 0 := fun z =>
    p1to_eta_zero C hle hE z.2
  have hEF : ∀ z ∈ p1ttJ C hle ⁻¹' V, p1ttFv C hle F z ∈ ntEu C := fun z hzV =>
    p1kj_mem_ntEu hEc (z1 _ hzV (hz z))
  have hEG : ∀ z ∈ p1ttJ C hle ⁻¹' V', p1ttFv C hle G z ∈ ntEu C := fun z hzV =>
    p1kj_mem_ntEu hEc (z2 _ hzV (hz z))
  obtain ⟨oF, sF⟩ := p1kjTm_smooth hV hF hEF
  obtain ⟨oG, sG⟩ := p1kjTm_smooth hV' hG hEG
  have oG' : IsOpen (p1ttJ C hle ⁻¹' V' ∩ {z : ET 0 | D.κ₀ + z.1.1 ∈ ball D.κ₀ t}) :=
    oG.inter (isOpen_ball.preimage (continuous_const.add (continuous_fst.comp continuous_fst)))
  have m : ∀ z : ET 0, z ∈ p1hgO C hβ (D.cut ht hr hs) ↔ D.κ₀ + z.1.1 ∈ ball D.κ₀ t ∧
      p1ttJ C hle z ∈ 𝐎 (D.nod.cut hr hs) ∧ ‖(p1ttJ C hle z).1‖ < ntSpA1 C := fun z =>
    mem_p1kjT hle hβ
  obtain ⟨τ, g, hτ, hd⟩ := p1kj_emb (p1hg_isScRetract C hβ (D.cut ht hr hs))
    (p1hgO0 C hβ (D.cut ht hr hs)) (p1hg_isScRetract C hβ D) (p1hgO0 C hβ D)
    univ_prod_univ univ_prod_univ oF sF oG' (sG.of_subset (p1nsi_isScDomain oG') inter_subset_left)
    (fun z hz => k1 ((m z).1 hz).2.1)
    (fun z hz => by
      obtain ⟨a, b, c⟩ := (m z).1 hz
      obtain ⟨l1, l2⟩ := k2 _ b
      have e := p1kjTm_J (hEF z (k1 b))
      refine ⟨(mem_p1kjT hle hβ).2 ⟨ball_subset_ball hte a, ?_, ?_⟩, ?_, a⟩
      · rw [e]; exact l1
      · rw [e, k7 _ b]; exact c
      · rw [mem_preimage, e]; exact l2)
    (fun z hz hzO => by
      obtain ⟨a, b, c⟩ := (mem_p1kjT hle hβ).1 hzO
      have l := k3 _ hz.1 b
      have e := p1kjTm_J (hEG z hz.1)
      refine (m _).2 ⟨hz.2, ?_, ?_⟩
      · rw [e]; exact l
      · rw [e, ← k7 _ l, k5 _ hz.1 b]; exact c)
    (fun z hz => by
      obtain ⟨-, b, -⟩ := (m z).1 hz
      have e := p1kjTm_J (hEF z (k1 b))
      have hV2 : p1kjTm C hle F z ∈ p1ttJ C hle ⁻¹' V' := by
        rw [mem_preimage, e]; exact (k2 _ b).2
      exact p1kjT_ext (hle := hle) rfl (by rw [p1kjTm_J (hEG _ hV2), e, k4 _ b]))
    (fun z hz hzO => by
      obtain ⟨-, b, -⟩ := (mem_p1kjT hle hβ).1 hzO
      have e := p1kjTm_J (hEG z hz.1)
      have hV2 : p1kjTm C hle G z ∈ p1ttJ C hle ⁻¹' V := by
        rw [mem_preimage, e]; exact k1 (k3 _ hz.1 b)
      exact p1kjT_ext (hle := hle) rfl (by rw [p1kjTm_J (hEF _ hV2), e, k5 _ hz.1 b]))
  refine ⟨τ, g, hd, fun q => ?_⟩
  obtain ⟨-, b, -⟩ := (m q.down.1).1 q.down.2
  have e := p1kjTm_J (hEF q.down.1 (k1 b))
  exact ⟨by rw [hτ]; rfl, b, by rw [hτ]; exact e⟩

lemma p1kvT_mem0 {D : P1hfDat} {w : EU2 0} (h : ‖w‖ < D.r) : ((0:ℂ), w) ∈ 𝐎 D :=
  (mem_p1kjO _ _ _ _ _ _ _ _ _).2 ⟨by rw [norm_zero]; exact saA1_pos _,
      p1NProj_zero _ _ _ _ _ _ _ _ _, h,
      by rw [norm_zero]; exact D.spos⟩

lemma p1kvT_mem1 {D : P1hfDat} {x : EN 0} (ha : x.1 = 0) (h : ‖x.2‖ < D.r) : x ∈ 𝐎 D := by
  obtain ⟨a, w⟩ := x
  dsimp only at ha
  subst ha
  exact p1kvT_mem0 hβ h

variable (hle) in
lemma p1kvT_mem2 {D : P1hgDat} {z : ET 0} (ha : z.1.2 p1nbJ = 0) (h : ‖p1nbIncl C hle z.2‖ < D.r) :
    p1ttJ C hle z ∈ 𝐎 D.nod :=
  p1kvT_mem1 hβ (D := D.nod) (x := p1ttJ C hle z) ha h

variable (hle) in
lemma p1kvT_mem3 {z : ET 0} (ha : z.1.2 p1nbJ = 0) : ‖(p1ttJ C hle z).1‖ < ntSpA1 C := by
  have e : (p1ttJ C hle z).1 = 0 := (p1ttJ_fst _).trans ha
  have e' : ‖(p1ttJ C hle z).1‖ = 0 := norm_eq_zero.2 e
  exact e'.trans_lt (ntSpA1_pos _)

lemma p1kvT_mem4 {D : P1hgDat} {l : ℂ} (hl : ‖l‖ < D.t) : D.κ₀ + l ∈ ball D.κ₀ D.t := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hl

variable (hle) in
/-- The points `(λ, 0, x)`, `|λ| < t`, `‖x‖ < r`, lie in the set `O` of the chart. -/
lemma p1kvT_mem {D : P1hgDat} {z : ET 0} (ha : z.1.2 p1nbJ = 0) (hl : ‖z.1.1‖ < D.t)
    (h : ‖p1nbIncl C hle z.2‖ < D.r) :
    z ∈ p1hgO C hβ D :=
  (mem_p1kjT hle hβ).2 ⟨p1kvT_mem4 hl, p1kvT_mem2 hle hβ ha h, p1kvT_mem3 hle ha⟩
end Emb

section Fam

variable {B : P1hiBase} {Q : P1hiExt B}

local notation "ηT" => p1NEta (p1nb_isStdNeck B.CT) B.CT.δ B.CT.h0 B.CT.hmono (p1nb_dense B.CT)

/-- **A chart of the type `T` from the coordinate change.** -/
theorem p1kvT_chart {D : P1hgDat} (h : P1hiTok B D) (hTc : P1hiTc B D.r D.t) (hq : Q.QT D)
    {L : LocalAddition E2 S2} {u : twoSpheres.S → S2} {Θ : twoSpheres.S → E2 →L[ℝ] E2}
    {ψ : OpenPartialHomeomorph S2 E2} {t r s : ℝ} (ht : 0 < t) (hr : 0 < r) (hs : 0 < s)
    (H : ∃ (τ : p1hgOU B.CT isCutoff_stdCutoff (D.cut ht hr hs) → p1hgOU B.CT isCutoff_stdCutoff D)
      (g : p1hgOU B.CT isCutoff_stdCutoff D → p1hgOU B.CT isCutoff_stdCutoff (D.cut ht hr hs)),
      (p1hgPoly B.CT isCutoff_stdCutoff (D.cut ht hr hs)).IsScDiffeoOn
        (p1hgPoly B.CT isCutoff_stdCutoff D) τ g univ (τ '' univ) ∧
      ∀ q, (τ q).down.1.1.1 = q.down.1.1.1 ∧
        (p1ttJ B.CT B.T_hle (τ q).down.1).1 = (p1ttJ B.CT B.T_hle q.down.1).1 ∧
        P1kjSameMap D.A stdCutoff L u Θ ψ (p1ttJ B.CT B.T_hle q.down.1).1
          (ηT (p1ttJ B.CT B.T_hle q.down.1).2) (ηT (p1ttJ B.CT B.T_hle (τ q).down.1).2)) :
    ∃ Ψ, P1kjChartT Q L u Θ ψ D.l D.κ₀ t r s Ψ := by
  obtain ⟨τ, g, hd, hτ⟩ := H
  have hinj : Injective τ := fun x x' e => by
    rw [← hd.left_inv x (mem_univ _), e, hd.left_inv x' (mem_univ _)]
  refine ⟨_, D, h, hTc, hq, ht, hr, hs, τ, hinj, rfl, rfl, ⟨g, hd⟩, fun q => ?_⟩
  obtain ⟨e0, e1, e2, e3⟩ := hτ q
  set p := p1hgParC (hβ := isCutoff_stdCutoff) B.T_hle B.T_hE (τ q).down with hp
  have hκ : p.κ = D.κ₀ + q.down.1.1.1 := by
    change D.κ₀ + (τ q).down.1.1.1 = _; rw [e0]
  have hlam := p1hgOK_lam h p
  have hdom0 : ∀ κ (hk : P1TripLam D.l p.κ), p.κ = κ → ∃ hk' : P1TripLam D.l κ,
      p1TripDom0F D.l p.κ hk = p1TripDom0F D.l κ hk' := by rintro _ hk rfl; exact ⟨hk, rfl⟩
  refine ⟨fun a0 => ?_, fun a0 => ?_⟩
  · have a0' : p.x.1.1 = 0 := e1.trans a0
    obtain ⟨k1, k2⟩ := p1hgObj_zero_dom_u h p a0'
    obtain ⟨hk', k3⟩ := hdom0 _ hlam hκ
    exact ⟨hk', k1.trans k3, k2.trans (heq_of_eq (e2 a0))⟩
  · have a0' : p.x.1.1 ≠ 0 := fun h => a0 (e1.symm.trans h)
    obtain ⟨k1, k2⟩ := p1hgObj_ne_dom_u h p a0'
    have key : ∀ (a' a κ' κ : ℂ) (h1 : a' ≠ 0) (h2 : ‖a'‖ < 1 / 2) (h3 : a ≠ 0)
        (h4 : P1TripLam D.l κ') (_ : a' = a) (_ : κ' = κ),
        ∃ (ha : ‖a‖ < 1 / 2) (hk : P1TripLam D.l κ),
          p1TripDomSaF a' D.l κ' h1 h2 h4 = p1TripDomSaF a D.l κ h3 ha hk := by
      rintro a' _ κ' _ h1 h2 h3 h4 rfl rfl; exact ⟨h2, h4, rfl⟩
    obtain ⟨ha, hk, k3⟩ := key _ _ _ _ a0' (p1hg_a_half p) a0 hlam e1 hκ
    refine ⟨ha, hk, k1.trans k3, k2.trans (heq_of_eq (funext fun x => ?_))⟩
    have k4 := congrFun (e3 a0) (nodeSa_mobInv (nodeSa_c (p1kjJT B q)) x)
    refine Eq.trans ?_ k4
    have e1' : p.x.1.1 = p1kjJT B q := e1
    unfold p1hfMapSa
    rw [e1']
    rfl

/-- **The objects of a chart of the type `T` over `a = 0`** are determined by the centre. -/
theorem p1kvT_obj {L : LocalAddition E2 S2} {u : twoSpheres.S → S2} {Θ : twoSpheres.S → E2 →L[ℝ] E2}
    {ψ : OpenPartialHomeomorph S2 E2} {l κ₀ : ℂ} {t r s : ℝ} {Ψ : p1hmZCat.Uniformizer}
    (h : P1kjChartT Q L u Θ ψ l κ₀ t r s Ψ) {lam : ℂ} (hlam : ‖lam‖ < t) {x : (ntEuSc B.CT) 0}
    (hx : ‖x‖ < r) : ∃ (q : Ψ.O) (hk : P1TripLam l (κ₀ + lam)),
      (Ψ.obj q).1.dom = p1TripDom0F l (κ₀ + lam) hk ∧
      HEq (Ψ.obj q).1.u (p1kjM L u Θ (ηT (p1nbIncl B.CT B.T_hle x))) := by
  obtain ⟨D, h, hTc, hq, ht, hr, hs, τ, hτ, rfl, rfl, -, H⟩ := h
  set z : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc B.CT)) 0 :=
    ((lam, fun _ => (0 : ℂ)), x) with hz
  have hm : z ∈ p1hgO B.CT isCutoff_stdCutoff (D.cut ht hr hs) :=
    p1kvT_mem B.T_hle isCutoff_stdCutoff (D := D.cut ht hr hs) rfl hlam
      ((p1nb_norm_incl B.CT B.T_hle x).trans_lt hx)
  obtain ⟨hk, k1, k2⟩ := (H (ULift.up ⟨z, hm⟩)).1 (p1ttJ_fst _)
  exact ⟨ULift.up ⟨z, hm⟩, hk, k1, k2⟩

/-- **The memoir's charts of the type `T` cover the stable maps of the type `T`**, over `a = 0`,
with centres which are `C^∞` on both spheres. -/
theorem p1kvT_cover (α : p1hmZCat.Obj) (hα : P1hcForm .trip α.1) :
    ∃ (L : LocalAddition E2 S2) (u : twoSpheres.S → S2) (Θ : twoSpheres.S → E2 →L[ℝ] E2)
      (ψ : OpenPartialHomeomorph S2 E2) (_ : P1kjCen L u Θ ψ) (l κ₀ : ℂ) (t r s : ℝ),
      (∃ Ψ, P1kjChartT Q L u Θ ψ l κ₀ t r s Ψ) ∧ ∀ Ψ, P1kjChartT Q L u Θ ψ l κ₀ t r s Ψ →
        ∃ q : Ψ.O, Nonempty (StableMap.Iso α.1 (Ψ.obj q).1) := by
  obtain ⟨rT, hrT, hTc⟩ := p1hi_exists_Tc B
  have qT := (p1hiSmT_of_rad B.CT (Q := P1hiTc B) hrT one_pos fun r t _ h _ h' =>
    hTc r h t h').and _ Q.smT
  obtain ⟨TT, -, okT, covT⟩ := p1hi_countable_trip B.CT B.T_hle B.T_hσ B.T_hE B.T_h1
    isCutoff_stdCutoff qT
  obtain ⟨D, hD, h, z, hz0, ⟨f⟩⟩ := covT hα
  obtain ⟨-, hc, hq⟩ := okT D hD
  set y₀ : (ntEuSc B.CT) 0 := z.1.2 with hy₀
  obtain ⟨hzt, hzO, -⟩ := (mem_p1kjT B.T_hle isCutoff_stdCutoff).1 z.2
  have hyr : ‖p1nbIncl B.CT B.T_hle y₀‖ < D.r := ((mem_p1kjO _ _ _ _ _ _ _ _ _).1 hzO).2.2.1
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left] at hzt
  obtain ⟨L, c₀, e, he, r, hr, H⟩ := p1kvN_amb (p1nb_isStdNeck B.CT) B.CT.δ B.CT.h0 B.CT.hmono
    (p1nb_dense B.CT) (p1nb_glueCharts B.CT) (p1nb_sigDisc B.CT) B.T_h1 B.CT.hδ0 B.CT.hδ
    isCutoff_stdCutoff (D := D.nod) hc.rad.neck le_rfl hyr
  obtain ⟨y, hy, hf⟩ := p1hi_dense_tree B.CT y₀ he
  have ey : ηT (p1nbIncl B.CT B.T_hle y) = ntocEta B.CT y := p1hi_eta_tree2 B.CT B.T_hle y
  have hf' : P1hiFlat twoSpheres p1NFold (ηT (p1nbIncl B.CT B.T_hle y)) := by
    rw [ey, ← ntCentre2_fold]
    have hn : sphTree2.X.nodalPts = NodalSurface.nodalPts twoSpheres := by
      unfold NodalSurface.nodalPts; rw [p1nb_nodes]; rfl
    exact ⟨fun x hx => hf.smooth x (by rw [hn]; exact hx),
      fun p hp => hf.flat p (by rw [p1nb_nodes]; exact hp)⟩
  have hys : P1kjSm p1NFold (ηT (p1nbIncl B.CT B.T_hle y)) :=
    (p1kj_flat_sm (p1hi_at_two (p1nb_isStdNeck B.CT) (p1nb_glueCharts B.CT)) contMDiff_p1NFold hf'
      fun p hp z hz => by
      have hp' : p = s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := hp
      rw [hp'] at hz
      rcases Sym2.mem_iff.1 hz with rfl | rfl <;> rfl).1
  obtain ⟨hC, x₀, hx₀, s₁, hs₁, HL⟩ := H _ hys (by
    have e1 : p1nbIncl B.CT B.T_hle y - p1nbIncl B.CT B.T_hle y₀ =
      p1nbIncl B.CT B.T_hle (y - y₀) := rfl
    rw [e1, p1nb_norm_incl, norm_sub_rev]; exact hy)
  obtain ⟨V, V', F, G, hV, hF, hV', hG', k1, k2, k3, k4, k5, k6, k7, k8⟩ := HL s₁ hs₁ le_rfl
  obtain ⟨z1, z2⟩ := k8 (p1to_eta_zero B.CT B.T_hle B.T_hE y)
  have hm₀ : ((0 : ℂ), x₀) ∈ p1hfO (p1nb_isStdNeck B.CT) B.CT.δ B.CT.h0 B.CT.hmono
      (p1nb_dense B.CT) (p1nb_glueCharts B.CT) (p1nb_sigDisc B.CT) B.CT.hδ0 isCutoff_stdCutoff
      (D.nod.cut hr hs₁) := p1kvT_mem0 isCutoff_stdCutoff (D := D.nod.cut hr hs₁) hx₀
  have e6 : (F ((0 : ℂ), x₀)).2 = p1nbIncl B.CT B.T_hle y₀ := congrArg Prod.snd k6
  have hx₀0 : ηT x₀ (Sum.inl (pt 0)) = 0 := by
    have h1 := z2 _ (k2 _ hm₀).2 (by rw [e6]; exact p1to_eta_zero B.CT B.T_hle B.T_hE y₀)
    have h2 : (G (F ((0 : ℂ), x₀))).2 = x₀ := congrArg Prod.snd (k4 _ hm₀)
    rwa [h2] at h1
  set x₁ : (ntEuSc B.CT) 0 := ⟨x₀.1, p1kj_mem_ntEu B.T_hEc hx₀0⟩ with hx₁
  have ex : p1nbIncl B.CT B.T_hle x₁ = x₀ := Subtype.ext rfl
  obtain ⟨τ, g, hd, hτ⟩ := p1kvT_emb B.T_hE B.T_hEc isCutoff_stdCutoff (hle := B.T_hle) D.tpos hr
    hs₁
    le_rfl hV hF hV' hG' k1 k2 k3 k4 k5 (fun x hx => (k7 x hx).1) z1 z2
  refine ⟨L, _, _, _, hC, D.l, D.κ₀, D.t, r, s₁, p1kvT_chart h hc hq D.tpos hr hs₁
    ⟨τ, g, hd, fun q => ?_⟩, fun Ψ hΨ => ?_⟩
  · obtain ⟨j1, j2, j3⟩ := hτ q
    obtain ⟨j4, j5⟩ := k7 _ j2
    rw [j3]
    exact ⟨j1, j4, j5⟩
  · obtain ⟨q, hk, q1, q2⟩ := p1kvT_obj hΨ hzt (x := x₁)
      (by rw [← p1nb_norm_incl B.CT B.T_hle, ex]; exact hx₀)
    obtain ⟨-, k8, -⟩ := k7 _ hm₀
    have k9 := k8 rfl
    rw [e6] at k9
    rw [ex] at q2
    obtain ⟨j1, j2⟩ := p1hgObj_zero_dom_u h (p1hgParC B.T_hle B.T_hE z) (congrFun hz0 p1nbJ)
    have e : p1hgObj h (p1hgParC B.T_hle B.T_hE z) = (Ψ.obj q).1 :=
      p1kv_stable_ext (j1.trans q1.symm) (j2.trans ((heq_of_eq k9).trans q2.symm))
    exact ⟨q, ⟨e ▸ f⟩⟩

end Fam

end GWMemoir
