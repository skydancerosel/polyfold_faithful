import GWMemoir.P1Kv9
import GWMemoir.P1Kj8

/-!
# The memoir's chart near a given map, one node: the ambient maps

* **`p1kvN_amb`**: for a point `y₀` of the twisted chart `D` there are a local addition and radii
  `e`, `r > 0` such that for every `y` with `‖y - y₀‖ < e` whose section is `C^∞` the coordinate
  change from the memoir's chart at the centre `A · ex(η_y)`, with the radius `r`, to `D` is
  defined, and `y₀` lies in its image.
-/

set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

section Two

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (h1 : ∀ j, A.s0 j = 1)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "SS" => ScBanach.prod (ScBanach.const ℂ) EU
local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "𝐖" => p1kjW hA δ h0 hmono hD
local notation "π𝐬" => p1NProj hA δ h0 hmono hD hG hσ hβ
local notation "𝐎" => p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ

lemma p1kv_W_inj {x x' : EU 0} {z : twoSpheres.S} (h : 𝐖 x z = 𝐖 x' z) : ηA x z = ηA x' z := by
  have h1 : p1NLocInv (p1NFold z) (p1NLoc.ex ⟨p1NFold z, ηA x z⟩) = ηA x z := p1NLocInv_ex _ _
  have h2 : p1NLocInv (p1NFold z) (p1NLoc.ex ⟨p1NFold z, ηA x' z⟩) = ηA x' z := p1NLocInv_ex _ _
  have h3 : p1NLoc.ex ⟨p1NFold z, ηA x z⟩ = p1NLoc.ex ⟨p1NFold z, ηA x' z⟩ := h
  rw [h3] at h1
  exact h1.symm.trans h2

lemma p1kv_W_congr {x x' : EU 0} {z : twoSpheres.S} (h : ηA x z = ηA x' z) : 𝐖 x z = 𝐖 x' z :=
  congrArg (fun v : E2 => p1NLoc.ex ⟨p1NFold z, v⟩) h

lemma p1kv_eta_add (x x' : EU 0) (z : twoSpheres.S) : ηA (x + x') z = ηA x z + ηA x' z :=
  congrFun (p1NEta_add hA δ h0 hmono hD x x') z

lemma p1kv_eta_zero {x x' : EU 0} {z : twoSpheres.S} (h : ηA x z = 0) (h' : ηA x' z = 0) :
    ηA (x + x') z = 0 := by rw [p1kv_eta_add, h, h', add_zero]

include hδ0 in
lemma p1kv_piS_N : P1kvPiS (E := EU) (fun a : ℂ => π𝐬 a) (saA1 hG) := fun _ hV _ hX hVs =>
  p1kj_proj_smooth hA δ h0 hmono hD hG hσ hδ0 hβ hV hX hVs

lemma p1kv_O_N {D : P1hfDat} : 𝐎 D = p1kvO (E := EU) (fun a : ℂ => π𝐬 a) (saA1 hG) D.r D.s := by
  ext x
  exact mem_p1kjO hA δ h0 hmono hD hG hσ hδ0 hβ

include h1 in
/-- **The projection does not change the value at `e₀`.** -/
lemma p1kv_pi_pt0 {r : ℝ} (hr : 0 < r) (hN : P1hkNeck hA δ h0 hmono hD r) {a : ℂ}
    (ha : ‖a‖ < saA1 hG) {x : EU 0} (hx : ηA x (Sum.inl (pt 0)) = 0) :
    ηA (π𝐬 a x) (Sum.inl (pt 0)) = 0 := by
  set K := 1 + ‖x‖ + ‖π𝐬 a x‖ with hK
  have hK0 : 0 < K := by positivity
  set t := r / (2 * K) with ht
  have ht0 : 0 < t := by positivity
  have hb : ∀ v : EU 0, ‖v‖ ≤ K → ‖t • v‖ < r := fun v hv => by
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    calc t * ‖v‖ ≤ t * K := mul_le_mul_of_nonneg_left hv ht0.le
      _ = r / 2 := by rw [ht]; field_simp
      _ < r := by linarith
  have h2 := p1kj_same_proj hA δ h0 hmono hD hG hσ h1 hβ hN ha (x := t • x)
    (hb _ (by rw [hK]; linarith [norm_nonneg (π𝐬 a x), norm_nonneg x]))
    (by rw [map_smul]; exact hb _ (by rw [hK]; linarith [norm_nonneg (π𝐬 a x), norm_nonneg x]))
  have h3 : P1kjRel β a (fun _ w => w) (fun _ w => w) (𝐖 (t • x)) (𝐖 (π𝐬 a (t • x))) :=
    ⟨fun e y => ⟨congrFun (h2.1 e) _, congrFun (h2.1 e) _⟩, fun e y =>
      ⟨fun _ => congrFun (h2.2 e) y, fun _ => congrFun (h2.2 e) y⟩⟩
  have h4 := p1kv_W_inj hA δ h0 hmono hD (p1kj_rel_pt0 hG hβ ha h3)
  rw [map_smul, p1NEta_smul, p1NEta_smul] at h4
  have h5 : t • ηA (π𝐬 a x) (Sum.inl (pt 0)) = t • ηA x (Sum.inl (pt 0)) := h4
  rw [hx] at h5
  exact smul_right_injective _ ht0.ne' h5

/-- The nodal value of the centre depends continuously on the point. -/
lemma p1kv_node_near (T : P1hdTw twoSpheres) (y₀ : EU 0) {p : S2 → Prop}
    (h : ∀ᶠ q in 𝓝 (p1kvU hA δ h0 hmono hD T y₀ (Sum.inl (pt 2))), p q) :
    ∃ e > 0, ∀ y : EU 0, ‖y - y₀‖ < e → p (p1kvU hA δ h0 hmono hD T y (Sum.inl (pt 2))) := by
  have h2 := ((contMDiff_p1Mob_left (T.c (Sum.inl (pt 2)))).continuous.continuousAt
    (x := 𝐖 y₀ (Sum.inl (pt 2)))).eventually h
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
  obtain ⟨r, hr, h4⟩ := p1kj_W_near hA δ h0 hmono hD (p1kv_sec_N hA δ h0 hmono hD y₀) hε
  refine ⟨r, hr, fun y hy => h3 ?_⟩
  have := h4 (y - y₀) hy (Sum.inl (pt 2))
  rwa [sub_add_cancel] at this

set_option maxHeartbeats 1600000 in
-- the operators, the splicing and the glueing are combined
include hG hσ h1 hδ0 hδ hβ in
/-- **The coordinate change to the twisted chart, with a radius which does not depend on the
centre.** -/
theorem p1kvN_amb {r₀ : ℝ} (hN : P1hkNeck hA δ h0 hmono hD r₀) {D : P1hfDat} (hDr : D.r ≤ r₀)
    {y₀ : EU 0} (hyr : ‖y₀‖ < D.r) :
    ∃ (L : LocalAddition E2 S2) (c₀ : p1Conf3), ∃ e > 0, ∃ (r : ℝ) (hr : 0 < r), ∀ y : EU 0,
      P1kjSm p1NFold (ηA y) → ‖y - y₀‖ < e →
      P1kjCen L (p1kvU hA δ h0 hmono hD D.A y) (p1kvTf hA δ h0 hmono hD D.A y)
        (p1kvPs hA δ h0 hmono hD D.A c₀ y) ∧
      ∃ x₀ : EU 0, ‖x₀‖ < r ∧ ∃ s₁ > 0, ∀ (s : ℝ) (hs : 0 < s), s ≤ s₁ →
      ∃ (V V' : Set ((SS) 0)) (F G : (SS) 0 → (SS) 0), IsOpen V ∧ IsScSmooth V F ∧ IsOpen V' ∧
        IsScSmooth V' G ∧ 𝐎 (D.cut hr hs) ⊆ V ∧ (∀ x ∈ 𝐎 (D.cut hr hs), F x ∈ 𝐎 D ∧ F x ∈ V') ∧
        (∀ y ∈ V', y ∈ 𝐎 D → G y ∈ 𝐎 (D.cut hr hs)) ∧ (∀ x ∈ 𝐎 (D.cut hr hs), G (F x) = x) ∧
        (∀ y ∈ V', y ∈ 𝐎 D → F (G y) = y) ∧ F ((0 : ℂ), x₀) = ((0 : ℂ), y₀) ∧
        (∀ x ∈ 𝐎 (D.cut hr hs), (F x).1 = x.1 ∧
          P1kjSameMap D.A β L (p1kvU hA δ h0 hmono hD D.A y) (p1kvTf hA δ h0 hmono hD D.A y)
            (p1kvPs hA δ h0 hmono hD D.A c₀ y) x.1 (ηA x.2) (ηA (F x).2)) ∧
        (ηA y (Sum.inl (pt 0)) = 0 →
          (∀ x ∈ V, ηA x.2 (Sum.inl (pt 0)) = 0 → ηA (F x).2 (Sum.inl (pt 0)) = 0) ∧
          ∀ x ∈ V', ηA x.2 (Sum.inl (pt 0)) = 0 → ηA (G x).2 (Sum.inl (pt 0)) = 0) := by
  set T := D.A with hT
  have hr₀ : 0 < r₀ := D.pos.trans_le hDr
  -- the twist near the nodal points
  obtain ⟨c₀, hc₀⟩ := T.const _ (mem_singleton _)
  have hc : ∀ z ∈ p1kvF2, ∀ᶠ y in 𝓝 z, T.c y = c₀ := fun z hz => by
    rcases mem_p1kvF2.1 hz with rfl | rfl
    · exact hc₀ _ (Sym2.mem_mk_left _ _)
    · exact hc₀ _ (Sym2.mem_mk_right _ _)
  have t1 := (continuous_inl (X := S2) (Y := S2)).continuousAt.eventually
    (hc₀ (Sum.inl (pt 2)) (Sym2.mem_mk_left _ _))
  have t2 := (continuous_inr (X := S2) (Y := S2)).continuousAt.eventually
    (hc₀ (Sum.inr (pt 2)) (Sym2.mem_mk_right _ _))
  -- the local addition
  have hsrc : p1Mob (p1hdInv c₀) (p1kvU hA δ h0 hmono hD T y₀ (Sum.inl (pt 2))) ∈ (φ₂).source := by
    have e : p1kvU hA δ h0 hmono hD T y₀ (Sum.inl (pt 2)) = p1Mob c₀ (𝐖 y₀ (Sum.inr (pt 2))) := by
      change p1Mob _ _ = _
      rw [t1.self_of_nhds, p1kjW_node]
    rw [e, p1Mob_p1hdInv, p1MobInv_p1Mob]
    exact p1kjW_src hA δ h0 hmono hD y₀ _
  obtain ⟨L, hL, hLa⟩ := p1kv_exists_affMob_one hsrc
  have hB : ∀ (x : EU 0) z, p1kvB p1NFold T.c z (incD (p1NFold z) (ηA x z)) =
      p1kvU hA δ h0 hmono hD T x z := fun x z => p1kvB_incD z _
  -- the operators
  obtain ⟨N, M, hNs, hMs, hN0, hM0, hNn, hNz, ρ, hρ, HO⟩ := p1kv_ops contMDiff_p1NFold T.smooth
    (L := L) (E := EU) (η := ηA) (p1kv_eta_add hA δ h0 hmono hD)
    (fun x x' h => p1kj_eta_inj hA δ h0 hmono hD h) (p1kv_sec_N hA δ h0 hmono hD)
    (fun ε hε => p1kv_small_N hA δ h0 hmono hD hε) hL p1kvF2 (p1kv_sup_N hA δ h0 hmono hD hG h1)
    (y₀ := y₀) (fun z hz => by
      have e : p1kvU hA δ h0 hmono hD T y₀ z = p1kvU hA δ h0 hmono hD T y₀ (Sum.inl (pt 2)) := by
        rcases mem_p1kvF2.1 hz with rfl | rfl
        · rfl
        · change p1Mob _ _ = p1Mob _ _
          rw [t1.self_of_nhds, t2.self_of_nhds, p1kjW_node]
      refine ⟨by rcases mem_p1kvF2.1 hz with rfl | rfl <;> rfl, c₀, hc z hz, ?_⟩
      exact (congrArg (fun q => P1kjAff L (p1kvPsi (p1hdInv c₀) (φ₂ (p1Mob (p1hdInv c₀) q))))
        ((hB y₀ z).trans e)).mpr hLa.self_of_nhds)
  obtain ⟨e₁, he₁, HL⟩ := p1kv_node_near hA δ h0 hmono hD T y₀ hLa
  -- the uniform radius
  obtain ⟨e₂, he₂, r, hr, hrρ, HU⟩ := p1kv_uniform (E := EU) (π := fun a : ℂ => π𝐬 a) (N := N)
    (M := M) (c := saA1 hG) (saA1_pos hG) (fun x => p1NProj_zero hA δ h0 hmono hD hG hσ hβ x)
    (fun a ha x => congrArg (fun T : EU 0 →L[ℝ] EU 0 => T x)
      (p1NProj_idem hA δ h0 hmono hD hG hσ hβ ha))
    (p1kv_piS_N hA δ h0 hmono hD hG hσ hδ0 hβ) hNs hMs
    (Sm := fun a x x' => P1kjSame β a (𝐖 x) (𝐖 x')) (fun h => h.symm) (fun h h' => h.trans h')
    (r₀ := r₀) (fun ha a1 a2 a3 a4 h =>
      p1kj_same_proj_eq hA δ h0 hmono hD hG hσ h1 hβ hN ha a1 a2 a3 a4 h)
    (fun ha a1 a2 => p1kj_same_proj hA δ h0 hmono hD hG hσ h1 hβ hN ha a1 a2)
    hDr D.spos hyr hN0 hM0 hρ (fun y x hy hx => (HO y hy).2 x hx)
  obtain ⟨sg, hsg, Hg⟩ := p1kv_glue hβ T t1 t2
  have hU2 : ∀ᶠ y in 𝓝 (pt 2 : S2), (∀ q, ηA (N q) (Sum.inl y) = 0) ∧
      ∀ q, ηA (N q) (Sum.inr y) = 0 :=
    ((continuous_inl (X := S2) (Y := S2)).continuousAt.eventually
      (hNn (Sum.inl (pt 2)) (mem_p1kvF2.2 (Or.inl rfl)))).and
      ((continuous_inr (X := S2) (Y := S2)).continuousAt.eventually
      (hNn (Sum.inr (pt 2)) (mem_p1kvF2.2 (Or.inr rfl))))
  obtain ⟨sm, hsm, Hm⟩ := p1kv_same_of hβ hU2
  refine ⟨L, c₀, min ρ (min e₁ e₂), by positivity, r, hr, fun y hys hy => ?_⟩
  have y1 := hy.trans_le (min_le_left _ _)
  have y2 := hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have y3 := hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hyE : y ∈ (EU).smooth :=
    (p1kj_smooth_pt hA δ h0 hmono hD hG hδ (contMDiff_p1NLocEx.comp hys)).1
  obtain ⟨HO1, -⟩ := HO y y1
  have hXn : ∀ (η : EU 0) z, ηA (N (y, η)) z = 0 → 𝐖 (p1kvX (E := EU) N y η) z = 𝐖 (η + y) z :=
    fun η z h => p1kv_W_congr hA δ h0 hmono hD (by
      rw [p1kvX, p1kv_eta_add, p1kv_eta_add, p1kv_eta_add, h, add_zero, add_comm])
  have hB1 : ∀ (η : EU 0) (z : twoSpheres.S), p1kjM L (p1kvU hA δ h0 hmono hD T y)
      (p1kvTf hA δ h0 hmono hD T y) (ηA η) z = L.ex ⟨p1kvB p1NFold T.c z (incD (p1NFold z)
        (ηA y z)), p1kvTh p1NFold T.c z (ηA y z) (ηA η z)⟩ := fun η z =>
    congrArg (fun q : S2 => L.ex ⟨q, (p1kvTh p1NFold T.c z (ηA y z) (ηA η z) : E2)⟩) (hB y z).symm
  -- the relation for the pair `(L, Θ)`
  have hrel : ∀ η : EU 0, ‖η‖ < ρ → ∀ z, p1kjM L (p1kvU hA δ h0 hmono hD T y)
      (p1kvTf hA δ h0 hmono hD T y) (ηA η) z = p1Mob (T.c z) (𝐖 (p1kvX (E := EU) N y η) z) :=
    fun η hη z => (hB1 η z).trans ((HO1 η hη z).trans (hB _ z))
  have key : ∀ η η' : EU 0, ‖η‖ < ρ → ‖η'‖ < ρ → ∀ z,
      (ηA η z = ηA η' z ↔ 𝐖 (p1kvX (E := EU) N y η) z = 𝐖 (p1kvX (E := EU) N y η') z) :=
    fun η η' hη hη' z => by
      have k1 := hrel η hη z
      have k2 := hrel η' hη' z
      constructor
      · intro h
        have h2 : p1kjM L (p1kvU hA δ h0 hmono hD T y) (p1kvTf hA δ h0 hmono hD T y) (ηA η) z =
            p1kjM L (p1kvU hA δ h0 hmono hD T y) (p1kvTf hA δ h0 hmono hD T y) (ηA η') z := by
          rw [p1kjM, p1kjM, h]
        exact p1Mob_injective (T.c z) (k1.symm.trans (h2.trans k2))
      · intro h
        rw [← h] at k2
        have k3 := k1.trans k2.symm
        exact p1kv_ex_inj contMDiff_p1NFold T.smooth hL (z := z) (p := ηA y z)
          ((hB1 η z).symm.trans (k3.trans (hB1 η' z)))
  have hC : ∀ (a : ℂ) (η η' : EU 0), ‖a‖ < sm → ‖η‖ < ρ → ‖η'‖ < ρ →
      (P1kjSame β a (𝐖 (η + y)) (𝐖 (η' + y)) ↔
        P1kjSame β a (𝐖 (p1kvX (E := EU) N y η)) (𝐖 (p1kvX (E := EU) N y η'))) := by
    intro a η η' ha hη hη'
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine Hm a ha _ (𝐖 (η + y)) _ (𝐖 (η' + y)) (p1kjW_src hA δ h0 hmono hD _)
        (p1kjW_src hA δ h0 hmono hD _) (p1kjW_src hA δ h0 hmono hD _) (p1kjW_src hA δ h0 hmono hD _)
        (fun z hz => (key η η' hη hη' z).1 ?_) (fun w hw => ?_) h
      · have := p1kv_W_inj hA δ h0 hmono hD hz
        rw [p1kv_eta_add, p1kv_eta_add] at this
        exact add_right_cancel this
      · exact ⟨(hXn _ _ (hw.1 _)).symm, (hXn _ _ (hw.2 _)).symm, (hXn _ _ (hw.1 _)).symm,
          (hXn _ _ (hw.2 _)).symm⟩
    · refine Hm a ha _ (𝐖 (p1kvX (E := EU) N y η)) _ (𝐖 (p1kvX (E := EU) N y η'))
        (p1kjW_src hA δ h0 hmono hD _) (p1kjW_src hA δ h0 hmono hD _) (p1kjW_src hA δ h0 hmono hD _)
        (p1kjW_src hA δ h0 hmono hD _) (fun z hz => ?_) (fun w hw => ?_) h
      · refine p1kv_W_congr hA δ h0 hmono hD ?_
        rw [p1kv_eta_add, p1kv_eta_add, (key η η' hη hη' z).2 hz]
      · exact ⟨hXn _ _ (hw.1 _), hXn _ _ (hw.2 _), hXn _ _ (hw.1 _), hXn _ _ (hw.2 _)⟩
  obtain ⟨u1, u2, s₁, hs₁, H⟩ := HU y hyE y3 ⟨sm, hsm, hC⟩
  refine ⟨p1kv_cen_N hA δ h0 hmono hD T hc hys (HL y y2), p1kvY (E := EU) M y y₀, u1, min s₁ sg,
    lt_min hs₁ hsg, fun s hs hse => ?_⟩
  obtain ⟨V', hV'o, hV'c, k1, k2, k3, k4⟩ := H s hs (hse.trans (min_le_left _ _))
  have hO1 : 𝐎 (D.cut hr hs) = p1kvO (E := EU) (fun a : ℂ => π𝐬 a) (saA1 hG) r s :=
    p1kv_O_N hA δ h0 hmono hD hG hσ hδ0 hβ
  have hO2 : 𝐎 D = p1kvO (E := EU) (fun a : ℂ => π𝐬 a) (saA1 hG) D.r D.s :=
    p1kv_O_N hA δ h0 hmono hD hG hσ hδ0 hβ
  have hπs := p1kv_piS_N hA δ h0 hmono hD hG hσ hδ0 hβ
  rw [hO1, hO2]
  refine ⟨{x | ‖x.1‖ < saA1 hG}, V', p1kvFm (E := EU) (fun a : ℂ => π𝐬 a) N y,
    p1kvGm (E := EU) (fun a : ℂ => π𝐬 a) M y, isOpen_p1kvC (E := EU) ℂ _, p1kvFm_smooth hπs hNs hyE,
    hV'o, (p1kvGm_smooth hπs hMs hyE).of_subset (p1nsi_isScDomain hV'o) hV'c, fun x hx => hx.1,
    fun x hx => ⟨(k1 x hx).1, (k1 x hx).2.1⟩, k2, k3, k4, ?_, fun x hx => ⟨rfl, ?_⟩, fun hy0 =>
      ⟨fun x hx hx0 => ?_, fun x hx hx0 => ?_⟩⟩
  · change ((0 : ℂ), π𝐬 0 (p1kvX (E := EU) N y (p1kvY (E := EU) M y y₀))) = _
    rw [p1NProj_zero, u2]
  · obtain ⟨-, -, n1, n2⟩ := k1 x hx
    obtain ⟨m1, m2, m3, m4⟩ := hx
    have hη : ‖x.2‖ < ρ := m3.trans_le hrρ
    have hs' := p1kj_same_proj hA δ h0 hmono hD hG hσ h1 hβ hN m1 n1 n2
    have hfun : p1kjM L (p1kvU hA δ h0 hmono hD T y) (p1kvTf hA δ h0 hmono hD T y) (ηA x.2) =
        fun z => p1Mob (T.c z) (𝐖 (p1kvX (E := EU) N y x.2) z) := funext (hrel x.2 hη)
    refine ⟨fun a0 => ?_, fun a0 => ?_⟩
    · rw [hfun]
      funext z
      change p1Mob (T.c z) (𝐖 (π𝐬 x.1 (p1kvX (E := EU) N y x.2)) z) = _
      rw [congrFun (hs'.1 a0) z]
    · rw [hfun]
      funext w
      have g1 := Hg x.1 a0 (m4.trans_le (hse.trans (min_le_right _ _)))
        (φ₂ (p1Mob (p1hdInv c₀) (p1kvU hA δ h0 hmono hD T y (Sum.inl (pt 2)))))
        (𝐖 (p1kvX (E := EU) N y x.2)) (p1kjW_src hA δ h0 hmono hD _) w
      refine Eq.trans ?_ g1.symm
      change p1Mob _ (p1NGl β x.1 (𝐖 (π𝐬 x.1 (p1kvX (E := EU) N y x.2))) w) = p1Mob _ _
      rw [congrFun (hs'.2 a0) w]
  · refine p1kv_pi_pt0 hA δ h0 hmono hD hG hσ h1 hβ hr₀ hN hx ?_
    exact p1kv_eta_zero hA δ h0 hmono hD (p1kv_eta_zero hA δ h0 hmono hD hy0 hx0)
      (hNz _ (y, x.2) hy0 hx0).1
  · refine p1kv_pi_pt0 hA δ h0 hmono hD hG hσ h1 hβ hr₀ hN (hV'c hx) ?_
    have e1 : ηA (x.2 - y) (Sum.inl (pt 0)) = 0 := by
      have := p1kv_eta_add hA δ h0 hmono hD (x.2 - y) y (Sum.inl (pt 0))
      rw [sub_add_cancel, hx0, hy0, add_zero] at this
      exact this.symm
    exact p1kv_eta_zero hA δ h0 hmono hD e1 (hNz _ (y, x.2 - y) hy0 e1).2

end Two

end GWMemoir
