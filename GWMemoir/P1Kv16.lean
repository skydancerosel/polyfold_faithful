import GWMemoir.P1Kv15

/-!
# The memoir's chart near a given map, two nodes: the ambient maps

* **`p1kvC_amb`**: for a point `y₀` of the twisted chart `D` on the chain there are a local addition
  and radii `e`, `r > 0` such that for every `y` with `‖y - y₀‖ < e` whose section is `C^∞` the
  coordinate change from the memoir's chart at the centre `A · ex(η_y)`, with the radius `r`, to `D`
  is defined, and `y₀` lies in its image.  Here, if the map takes the same value at the two nodes,
  the Möbius maps of the twist at the two nodes map `-e₂` to the same point (`P1kvPole`); then one
  local addition is affine in both charts.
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

/-- The Möbius maps of the twist at the two nodes map `-e₂` to the same point. -/
def P1kvPole (T : P1hdTw chain3.X) : Prop :=
  p1Mob (p1hhCmp T 0 (pt 2)) (-pt 2) = p1Mob (p1hhCmp T 2 (pt 2)) (-pt 2)

section Two

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)

local notation "ET" => parDom (ℂ × ℂ) (ntEuSc C)
local notation "𝐎" => p1hhO C isCutoff_stdCutoff

variable (C) in
/-- A point with a smooth section is a smooth point. -/
theorem p1kvc_smooth_pt {x : (ntEuSc C) 0} (hs : P1kjSm ntCentre3.fold (ntocEta C x)) :
    x ∈ (ntEuSc C).smooth := by
  obtain ⟨v, hv, hl⟩ := p1kj_smooth_rep (p1hi_at_tree C) (p1hi_cap_tree C)
    ntCentre3.contMDiff_fold hs C.h0 C.hmono C.hδ
  have hr := (ntocEta_spec C x).2.2.1
  have hvx : v = x.1 := Prod.ext
    (funext fun ik => H_ext_ae ((hv.1 ik.1 ik.2).trans (hr.1 ik.1 ik.2).symm))
    (funext fun jk => Prod.ext ((hv.2 jk.1 jk.2).1.trans (hr.2 jk.1 jk.2).1.symm)
      (H_ext_ae (((hv.2 jk.1 jk.2).2).trans ((hr.2 jk.1 jk.2).2).symm)))
  exact p1kjc_mem_smooth (hvx ▸ hl)

lemma p1kvc_src (x : (ntEuSc C) 0) : P1kvSrc (p1ccUx x) := fun y =>
  ⟨p1cc_Ux_ne x (by decide) y, p1cc_Ux_ne x (by decide) y⟩

lemma p1kvc_U_inj {x x' : (ntEuSc C) 0} {z : chain3.X.S} (h : p1ccUx x z = p1ccUx x' z) :
    ntocEta C x z = ntocEta C x' z := p1ng1_ex_inj (ntCentre3.fold z) h

lemma p1kvc_U_congr {x x' : (ntEuSc C) 0} {z : chain3.X.S} (h : ntocEta C x z = ntocEta C x' z) :
    p1ccUx x z = p1ccUx x' z := congrArg (fun v : E2 => p1NLoc.ex ⟨ntCentre3.fold z, v⟩) h

lemma p1kvc_eta_add (x x' : (ntEuSc C) 0) (z : chain3.X.S) :
    ntocEta C (x + x') z = ntocEta C x z + ntocEta C x' z := congrFun (p1kjc_eta_add x x') z

/-- The projection `π_a` of the splicing. -/
def p1kvcPi (C : NTChart chain3 ntCentre3) (a : ℂ × ℂ) : (ntEuSc C) 0 →L[ℝ] (ntEuSc C) 0 :=
  ntProj C isCutoff_stdCutoff (p1ccrPar a)

lemma p1kvcPi_zero (x : (ntEuSc C) 0) : p1kvcPi C 0 x = x := by
  rw [p1kvcPi, map_zero, ntProj_zero]

/-- The points `x`, `x'` have the same glued maps. -/
def P1kvcSm (C : NTChart chain3 ntCentre3) (a : ℂ × ℂ) (x x' : (ntEuSc C) 0) : Prop :=
  P1kjcSame stdCutoff a (p1ccUx x) (p1ccUx x')

lemma p1kv_piS_C : P1kvPiS (E := ntEuSc C) (p1kvcPi C) (ntSpA1 C) := fun V hV X hX hVs => by
  have h := p1kjc_proj_smooth (C := C) isCutoff_stdCutoff hV hX hVs
  exact IsScSmooth.comp (p1nsi_isScDomain hV) (isScDomain_univ _)
    ((ScBanach.prodSndOp (ScBanach.const (ℂ × ℂ)) (ntEuSc C)).isScSmooth (isScDomain_univ _)) h
    (mapsTo_univ _ _)

lemma p1kv_O_C {D : P1hhDat} :
    𝐎 D = p1kvO (E := ntEuSc C) (p1kvcPi C) (ntSpA1 C) D.r (min D.s (p1cuRho C)) := by
  ext x
  exact mem_p1kjcO isCutoff_stdCutoff

/-- The value of the chart point at a nodal point lies in the domain of `φ`. -/
lemma p1kvc_nodal_src (T : P1hdTw chain3.X) (y : (ntEuSc C) 0) {i : Fin (chain3.k + 1)}
    (hi : i = 0 ∨ i = 2) :
    p1Mob (p1hdInv (p1hhCmp T i (pt 2))) (p1kvcU C T y (NTSph.comp chain3.k i (pt 2))) ∈
      (φ₂).source := by
  have e : p1Mob (p1hdInv (p1hhCmp T i (pt 2))) (p1kvcU C T y (NTSph.comp chain3.k i (pt 2))) =
      p1cgCmp (p1ccUx y) i (pt 2) := by
    rw [p1Mob_p1hdInv]; exact p1MobInv_p1Mob _ _
  rw [e]
  rcases hi with rfl | rfl
  · rw [(p1kjc_match C y).1]; exact p1ns_mem_source ((p1kvc_src y) _).1
  · exact p1ns_mem_source ((p1kvc_src y) _).2

include hL in
/-- The nodal values of the centre depend continuously on the point. -/
lemma p1kvc_node_near (T : P1hdTw chain3.X) (y₀ : (ntEuSc C) 0) (z : chain3.X.S) {p : S2 → Prop}
    (h : ∀ᶠ q in 𝓝 (p1kvcU C T y₀ z), p q) :
    ∃ e > 0, ∀ y : (ntEuSc C) 0, ‖y - y₀‖ < e → p (p1kvcU C T y z) := by
  have h2 := ((contMDiff_p1Mob_left (T.c z)).continuous.continuousAt
    (x := p1ccUx y₀ z)).eventually h
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
  obtain ⟨r, hr, h4⟩ := p1kjc_near C hL (p1kv_sec_C y₀) hε
  refine ⟨r, hr, fun y hy => h3 ?_⟩
  have := h4 (y - y₀) hy z
  rwa [sub_add_cancel] at this

include hL in
/-- **One local addition for the two charts**, for all centres near `y₀`. -/
theorem p1kvc_exists_L (T : P1hdTw chain3.X) (y₀ : (ntEuSc C) 0)
    (hP : p1kvcU C T y₀ (NTSph.comp chain3.k 0 (pt 2)) =
      p1kvcU C T y₀ (NTSph.comp chain3.k 2 (pt 2)) → P1kvPole T) :
    ∃ L : LocalAddition E2 S2, P1kvInvd L ∧ ∃ e > 0, ∀ y : (ntEuSc C) 0, ‖y - y₀‖ < e →
      P1kjAff L (p1kvcPs C T 0 y) ∧ P1kjAff L (p1kvcPs C T 2 y) := by
  have s0 := p1kvc_nodal_src T y₀ (Or.inl rfl)
  have s2 := p1kvc_nodal_src T y₀ (Or.inr rfl)
  by_cases hz : p1kvcU C T y₀ (NTSph.comp chain3.k 0 (pt 2)) =
      p1kvcU C T y₀ (NTSph.comp chain3.k 2 (pt 2))
  · obtain ⟨L, hO, h⟩ := p1kv_exists_affMob_one s0
    obtain ⟨e₁, he₁, H₁⟩ := p1kvc_node_near hL T y₀ _ h
    obtain ⟨e₂, he₂, H₂⟩ := p1kvc_node_near hL T y₀ (NTSph.comp chain3.k 2 (pt 2)) (hz ▸ h)
    refine ⟨L, hO, min e₁ e₂, lt_min he₁ he₂, fun y hy =>
      ⟨H₁ y (hy.trans_le (min_le_left _ _)), ?_⟩⟩
    refine p1kv_aff_pole ?_ (p1kvc_nodal_src T y (Or.inr rfl))
      (H₂ y (hy.trans_le (min_le_right _ _)))
    have e : ∀ c w, p1MobInv (p1hdInv c) w = p1Mob c w := fun c w => by
      refine p1Mob_injective (p1hdInv c) ?_
      rw [p1Mob_p1MobInv, p1Mob_p1hdInv, p1MobInv_p1Mob]
    rw [e, e]
    exact (hP hz).symm
  · obtain ⟨L, hO, h, h'⟩ := p1kv_exists_affMob hz s0 s2
    obtain ⟨e₁, he₁, H₁⟩ := p1kvc_node_near hL T y₀ _ h
    obtain ⟨e₂, he₂, H₂⟩ := p1kvc_node_near hL T y₀ _ h'
    exact ⟨L, hO, min e₁ e₂, lt_min he₁ he₂, fun y hy =>
      ⟨H₁ y (hy.trans_le (min_le_left _ _)), H₂ y (hy.trans_le (min_le_right _ _))⟩⟩

include hσ hs1 hL in
/-- **The operators on the chain.** -/
theorem p1kvc_ops {L : LocalAddition E2 S2} (hLi : P1kvInvd L) (T : P1hdTw chain3.X)
    {y₀ : (ntEuSc C) 0} (ha0 : P1kjAff L (p1kvcPs C T 0 y₀)) (ha2 : P1kjAff L (p1kvcPs C T 2 y₀)) :
    ∃ N M : ((ntEuSc C).prod (ntEuSc C)) 0 → (ntEuSc C) 0, IsScSmooth univ N ∧ IsScSmooth univ M ∧
      N (y₀, 0) = 0 ∧ M (y₀, 0) = 0 ∧
      (∀ z₀ ∈ p1kvF3, ∀ᶠ z in 𝓝 z₀, ∀ q, ntocEta C (N q) z = 0) ∧
      ∃ ρ > 0, ∀ y, ‖y - y₀‖ < ρ →
        (∀ e, ‖e‖ < ρ → ∀ z, L.ex ⟨p1kvB ntCentre3.fold T.c z (incD (ntCentre3.fold z)
          (ntocEta C y z)), p1kvTh ntCentre3.fold T.c z (ntocEta C y z) (ntocEta C e z)⟩ =
            p1kvB ntCentre3.fold T.c z (incD (ntCentre3.fold z)
              (ntocEta C (p1kvX (E := ntEuSc C) N y e) z))) ∧
        ∀ x, ‖x - y‖ < ρ → p1kvX (E := ntEuSc C) N y (p1kvY (E := ntEuSc C) M y x) = x := by
  have hF : ∀ z₀ ∈ p1kvF3, ntCentre3.fold z₀ = pt 2 ∧ ∃ c₀, (∀ᶠ z in 𝓝 z₀, T.c z = c₀) ∧
      P1kjAff L (p1kvPsi (p1hdInv c₀) (φ₂ (p1Mob (p1hdInv c₀)
        (p1kvB ntCentre3.fold T.c z₀ (incD (ntCentre3.fold z₀) (ntocEta C y₀ z₀)))))) := by
    intro z hz
    obtain ⟨i, hi, hfz, hc, e⟩ := p1kvc_at C T y₀ hz
    refine ⟨hfz, p1hhCmp T i (pt 2), hc, ?_⟩
    have ha : P1kjAff L (p1kvcPs C T i y₀) := by
      rcases hi with rfl | rfl
      · exact ha0
      · exact ha2
    exact (congrArg (fun q => P1kjAff L (p1kvPsi (p1hdInv (p1hhCmp T i (pt 2)))
      (φ₂ (p1Mob (p1hdInv (p1hhCmp T i (pt 2))) q)))) ((p1kvcB C T y₀ z).trans e)).mpr ha
  obtain ⟨N, M, h1, h2, h3, h4, h5, -, ρ, hρ, h6⟩ := p1kv_ops ntCentre3.contMDiff_fold T.smooth
    (L := L) (E := ntEuSc C) (η := ntocEta C) p1kvc_eta_add
    (fun x x' h => p1ci_eta_inj C h) p1kv_sec_C
    (fun ε hε => p1kv_small_C hL hε) hLi p1kvF3 (p1kv_sup_C hσ hs1) (y₀ := y₀) hF
  exact ⟨N, M, h1, h2, h3, h4, h5, ρ, hρ, h6⟩

set_option maxHeartbeats 1600000 in
-- the operators, the splicing and the glueing are combined
include hσ hs1 hL in
/-- **The coordinate change to the twisted chart on the chain, with a radius which does not depend
on the centre.** -/
theorem p1kvC_amb {D : P1hhDat} {y₀ : (ntEuSc C) 0} (hyr : ‖y₀‖ < D.r)
    (hP : p1kvcU C D.A y₀ (NTSph.comp chain3.k 0 (pt 2)) =
      p1kvcU C D.A y₀ (NTSph.comp chain3.k 2 (pt 2)) → P1kvPole D.A) :
    ∃ (L : LocalAddition E2 S2), ∃ e > 0, ∃ (r : ℝ) (hr : 0 < r), ∀ y : (ntEuSc C) 0,
      P1kjSm ntCentre3.fold (ntocEta C y) → ‖y - y₀‖ < e →
      P1kjCenC L (p1kvcU C D.A y) (p1kvcTf C D.A y) (p1kvcPs C D.A 0 y) (p1kvcPs C D.A 2 y) ∧
      ∃ x₀ : (ntEuSc C) 0, ‖x₀‖ < r ∧ ∃ s₁ > 0, s₁ ≤ p1cuRho C ∧ ∀ (s : ℝ) (hs : 0 < s), s ≤ s₁ →
      ∃ (V V' : Set ((ET) 0)) (F G : (ET) 0 → (ET) 0), IsOpen V ∧ IsScSmooth V F ∧ IsOpen V' ∧
        IsScSmooth V' G ∧ 𝐎 (D.cut hr hs) ⊆ V ∧ (∀ x ∈ 𝐎 (D.cut hr hs), F x ∈ 𝐎 D ∧ F x ∈ V') ∧
        (∀ y ∈ V', y ∈ 𝐎 D → G y ∈ 𝐎 (D.cut hr hs)) ∧ (∀ x ∈ 𝐎 (D.cut hr hs), G (F x) = x) ∧
        (∀ y ∈ V', y ∈ 𝐎 D → F (G y) = y) ∧
        F ((0 : ℂ × ℂ), x₀) = ((0 : ℂ × ℂ), y₀) ∧
        (∀ x ∈ 𝐎 (D.cut hr hs), (F x).1 = x.1 ∧
          P1kjcSameMap D.A L (p1kvcU C D.A y) (p1kvcTf C D.A y) (p1kvcPs C D.A 0 y)
            (p1kvcPs C D.A 2 y) x.1 (ntocEta C x.2) (p1ccUx (F x).2)) := by
  set T := D.A with hT
  have hf := ntCentre3.contMDiff_fold
  obtain ⟨L, hLi, e₁, he₁, HL⟩ := p1kvc_exists_L hL T y₀ hP
  obtain ⟨ha0, ha2⟩ := HL y₀ (by rw [sub_self, norm_zero]; exact he₁)
  -- the operators
  obtain ⟨N, M, hNs, hMs, hN0, hM0, hNn, ρ, hρ, HO⟩ := p1kvc_ops hσ hs1 hL hLi T ha0 ha2
  -- the uniform radius
  obtain ⟨e₂, he₂, r, hr, hrρ, HU⟩ := p1kv_uniform (E := ntEuSc C) (π := p1kvcPi C) (N := N)
    (M := M) (c := ntSpA1 C) (ntSpA1_pos C)
    p1kvcPi_zero
    (fun a ha x => p1kjc_idem C isCutoff_stdCutoff ha x)
    p1kv_piS_C hNs hMs
    (Sm := P1kvcSm C) (fun h => P1kjcSame.symm h)
    (fun h h' => P1kjcSame.trans h h') (r₀ := D.r)
    (fun ha _ _ _ _ h => p1kjc_same_proj_eq C hs1 hL isCutoff_stdCutoff ha h)
    (fun ha _ _ => p1kjc_same_proj C hs1 isCutoff_stdCutoff ha _)
    le_rfl (lt_min D.spos (p1cuRho_pos C)) hyr hN0 hM0 hρ (fun y x hy hx => (HO y hy).2 x hx)
  obtain ⟨sg, hsg, Hg⟩ := p1kvc_sameMap T
  have hcc := fun i => NTSph.continuous_comp chain3.k i
  have hU2 : {y : S2 | ∀ q, ntocEta C (N q) (NTSph.comp chain3.k 0 y) = 0 ∧
      ntocEta C (N q) (NTSph.comp chain3.k 1 y) = 0 ∧
      ntocEta C (N q) (NTSph.comp chain3.k 1 (rotS ntFlip y)) = 0 ∧
      ntocEta C (N q) (NTSph.comp chain3.k 2 y) = 0} ∈ 𝓝 (pt 2 : S2) := by
    have k0 := (hcc 0).continuousAt.eventually (hNn _ (mem_p1kvF3.2 (Or.inl rfl)))
    have k1 := (hcc 1).continuousAt.eventually (hNn _ (mem_p1kvF3.2 (Or.inr (Or.inl rfl))))
    have k2 := (hcc 1).continuousAt.eventually
      (hNn _ (mem_p1kvF3.2 (Or.inr (Or.inr (Or.inl rfl)))))
    have k3 := (hcc 2).continuousAt.eventually
      (hNn _ (mem_p1kvF3.2 (Or.inr (Or.inr (Or.inr rfl)))))
    have hR : ContinuousAt gwIso_R (pt 2 : S2) := gwIso_R.contMDiff.continuous.continuousAt
    have k2' := hR.eventually (p := fun y => ∀ q, ntocEta C (N q) (NTSph.comp chain3.k 1 y) = 0)
      (by rw [gwIso_R_pt2]; exact k2)
    filter_upwards [k0, k1, k2', k3] with y a0 a1 a2 a3 q
    have a2' := a2 q
    rw [p1cg_R_eq_flip] at a2'
    exact ⟨a0 q, a1 q, a2', a3 q⟩
  obtain ⟨sm, hsm, Hm⟩ := p1kvc_same_of isCutoff_stdCutoff hU2
  refine ⟨L, min ρ (min e₁ e₂), by positivity, r, hr, fun y hys hy => ?_⟩
  have y1 := hy.trans_le (min_le_left _ _)
  have y2 := hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have y3 := hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hyE : y ∈ (ntEuSc C).smooth := p1kvc_smooth_pt C hys
  obtain ⟨HO1, -⟩ := HO y y1
  have hXn : ∀ (η : (ntEuSc C) 0) z, ntocEta C (N (y, η)) z = 0 →
      p1ccUx (p1kvX (E := ntEuSc C) N y η) z = p1ccUx (η + y) z :=
    fun η z h => p1kvc_U_congr (by
      rw [p1kvX, p1kvc_eta_add, p1kvc_eta_add, p1kvc_eta_add, h, add_zero, add_comm])
  have hB1 : ∀ (η : (ntEuSc C) 0) (z : chain3.X.S),
      p1kjMC L (p1kvcU C T y) (p1kvcTf C T y) (ntocEta C η) z =
        L.ex ⟨p1kvB ntCentre3.fold T.c z (incD (ntCentre3.fold z)
          (ntocEta C y z)), p1kvTh ntCentre3.fold T.c z (ntocEta C y z) (ntocEta C η z)⟩ :=
    fun η z => congrArg (fun q : S2 => L.ex ⟨q, (p1kvTh ntCentre3.fold T.c z (ntocEta C y z)
      (ntocEta C η z) : E2)⟩) (p1kvcB C T y z).symm
  -- the relation for the pair `(L, Θ)`
  have hrel : ∀ η : (ntEuSc C) 0, ‖η‖ < ρ → ∀ z, p1kjMC L (p1kvcU C T y) (p1kvcTf C T y)
      (ntocEta C η) z = p1Mob (T.c z) (p1ccUx (p1kvX (E := ntEuSc C) N y η) z) :=
    fun η hη z => (hB1 η z).trans ((HO1 η hη z).trans (p1kvcB C T _ z))
  have key : ∀ η η' : (ntEuSc C) 0, ‖η‖ < ρ → ‖η'‖ < ρ → ∀ z,
      (ntocEta C η z = ntocEta C η' z ↔ p1ccUx (p1kvX (E := ntEuSc C) N y η) z =
        p1ccUx (p1kvX (E := ntEuSc C) N y η') z) :=
    fun η η' hη hη' z => by
      have k1 := hrel η hη z
      have k2 := hrel η' hη' z
      constructor
      · intro h
        have h2 : p1kjMC L (p1kvcU C T y) (p1kvcTf C T y) (ntocEta C η) z =
            p1kjMC L (p1kvcU C T y) (p1kvcTf C T y) (ntocEta C η') z := by
          rw [p1kjMC, p1kjMC, h]
        exact p1Mob_injective (T.c z) (k1.symm.trans (h2.trans k2))
      · intro h
        have k3 := k1.trans ((congrArg (p1Mob (T.c z)) h).trans k2.symm)
        exact p1kv_ex_inj hf T.smooth hLi (z := z) (p := ntocEta C y z)
          ((hB1 η z).symm.trans (k3.trans (hB1 η' z)))
  have hC : ∀ (a : ℂ × ℂ) (η η' : (ntEuSc C) 0), ‖a‖ < sm → ‖η‖ < ρ → ‖η'‖ < ρ →
      (P1kjcSame stdCutoff a (p1ccUx (η + y)) (p1ccUx (η' + y)) ↔
        P1kjcSame stdCutoff a (p1ccUx (p1kvX (E := ntEuSc C) N y η))
          (p1ccUx (p1kvX (E := ntEuSc C) N y η'))) := by
    intro a η η' ha hη hη'
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine Hm a ha _ (p1ccUx (η + y)) _ (p1ccUx (η' + y)) (p1kvc_src _) (p1kvc_src _)
        (p1kvc_src _) (p1kvc_src _) (fun z hz => (key η η' hη hη' z).1 ?_) (fun w hw => ?_)
        (fun w hw => ?_) h
      · have := p1kvc_U_inj hz
        rw [p1kvc_eta_add, p1kvc_eta_add] at this
        exact add_right_cancel this
      · obtain ⟨b0, b1, b2, b3⟩ := hw (y, η)
        exact ⟨(hXn _ _ b0).symm, (hXn _ _ b1).symm, (hXn _ _ b2).symm, (hXn _ _ b3).symm⟩
      · obtain ⟨b0, b1, b2, b3⟩ := hw (y, η')
        exact ⟨(hXn _ _ b0).symm, (hXn _ _ b1).symm, (hXn _ _ b2).symm, (hXn _ _ b3).symm⟩
    · refine Hm a ha _ (p1ccUx (p1kvX (E := ntEuSc C) N y η)) _
        (p1ccUx (p1kvX (E := ntEuSc C) N y η')) (p1kvc_src _) (p1kvc_src _)
        (p1kvc_src _) (p1kvc_src _) (fun z hz => ?_) (fun w hw => ?_) (fun w hw => ?_) h
      · refine p1kvc_U_congr ?_
        rw [p1kvc_eta_add, p1kvc_eta_add, (key η η' hη hη' z).2 hz]
      · obtain ⟨b0, b1, b2, b3⟩ := hw (y, η)
        exact ⟨hXn _ _ b0, hXn _ _ b1, hXn _ _ b2, hXn _ _ b3⟩
      · obtain ⟨b0, b1, b2, b3⟩ := hw (y, η')
        exact ⟨hXn _ _ b0, hXn _ _ b1, hXn _ _ b2, hXn _ _ b3⟩
  obtain ⟨u1, u2, s₁, hs₁, H⟩ := HU y hyE y3 ⟨sm, hsm, hC⟩
  obtain ⟨hL0, hL2⟩ := HL y y2
  refine ⟨p1kv_cen_C C T hys hL0 hL2, p1kvY (E := ntEuSc C) M y y₀, u1,
    min (min s₁ sg) (p1cuRho C), lt_min (lt_min hs₁ hsg) (p1cuRho_pos C), min_le_right _ _,
    fun s hs hse => ?_⟩
  have hs1' := hse.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsg' := hse.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨V', hV'o, hV'c, k1, k2, k3, k4⟩ := H s hs hs1'
  have hO1 : 𝐎 (D.cut hr hs) = p1kvO (E := ntEuSc C) (p1kvcPi C) (ntSpA1 C) r s := by
    refine p1kv_O_C.trans ?_
    change p1kvO (E := ntEuSc C) (p1kvcPi C) (ntSpA1 C) r (min s (p1cuRho C)) = _
    rw [min_eq_left (hse.trans (min_le_right _ _))]
  have hO2 : 𝐎 D = p1kvO (E := ntEuSc C) (p1kvcPi C) (ntSpA1 C) D.r (min D.s (p1cuRho C)) :=
      p1kv_O_C
  have hπs := p1kv_piS_C (C := C)
  rw [hO1, hO2]
  refine ⟨{x | ‖x.1‖ < ntSpA1 C}, V', p1kvFm (E := ntEuSc C) (p1kvcPi C) N y,
    p1kvGm (E := ntEuSc C) (p1kvcPi C) M y, isOpen_p1kvC (E := ntEuSc C) (ℂ × ℂ) _,
    p1kvFm_smooth hπs hNs hyE, hV'o,
    (p1kvGm_smooth hπs hMs hyE).of_subset (p1nsi_isScDomain hV'o) hV'c, fun x hx => hx.1,
    fun x hx => ⟨(k1 x hx).1, (k1 x hx).2.1⟩, k2, k3, k4, ?_, fun x hx => ⟨rfl, ?_⟩⟩
  · change ((0 : ℂ × ℂ), p1kvcPi C 0
      (p1kvX (E := ntEuSc C) N y (p1kvY (E := ntEuSc C) M y y₀))) = _
    rw [p1kvcPi_zero, u2]
  · obtain ⟨m1, m2, m3, m4⟩ := hx
    exact Hg x.1 (m4.trans_le hsg') L _ _ _ _ _ (p1ccUx (p1kvX (E := ntEuSc C) N y x.2)) _
      (p1kvc_src _) (funext (hrel x.2 (m3.trans_le hrρ)))
      (p1kjc_same_proj C hs1 isCutoff_stdCutoff m1 _)

end Two

end GWMemoir
