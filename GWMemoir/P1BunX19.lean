import GWMemoir.P1BunX18

/-!
# The fibre maps along the lifts between two nodal charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), Theorem 2.57 (pp. 57–58), Proposition 2.4 and Theorem 5.1
(pp. 135–147).

* `p1bx19_tr`: a lift between two nodal charts with its neck maps gives the data
  `GWMemoir.P1bxTr`;
* `p1bx19_exists`: the fibre maps along the lift;
* **`p1bx_exists_liftPre`**: `P1bxLiftPre NF rb` for some `rb > 0`;
* **`p1bx_exists_liftFib`**: `P1byLiftFib NF rb` for some `0 < rb ≤ p1bzRadF NF`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The maps -/

/-- **The change of the target** `g = M_{c'}⁻¹ ∘ M_c`. -/
def p1bxTg (c c' : p1Conf3) : HolAutS2 := p1MAutComp (p1MobAut c) (p1MobAut c').symm

lemma p1bxTg_φ (c c' : p1Conf3) : (p1bxTg c c').φ = p1ng1Tg c c' := rfl

/-- The Möbius map of a triple as a diffeomorphism. -/
def p1bxMd (e : p1Conf3) : S2D := p1MAutDiffeo (p1MobAut e)

lemma p1bxMd_apply (e : p1Conf3) (y : S2) : p1bxMd e y = p1Mob e y := rfl

lemma p1bxMd_holo (e : p1Conf3) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bxMd e) y).comp (jStdMap y) =
      (jStdMap (p1bxMd e y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bxMd e) y) :=
  ContinuousLinearMap.ext fun v => ((p1MobAut e).holo y v).symm

/-- `I_a(χ⁻¹ z) = χ⁻¹(c / z)`. -/
lemma p1bx19_I {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) :
    t4kI a y = nodeSaMfd_mob 0 (sdnl_cZ a) 1 0 y := by
  rw [t4kI, t4kN_apply (t4kI_ok ha), sdnl_cZ_eq ha.1, ← t4kc_eq ha.1]
  rfl

/-- `dM_{c'} ∘ dg = dM_c`. -/
lemma p1bx19_dg (c c' : p1Conf3) (y : S2) :
    ((p1MobAut c').d ((p1bxTg c c').φ y)).comp ((p1bxTg c c').d y) = (p1MobAut c).d y := by
  have e : (p1MobAut c').φ ∘ (p1bxTg c c').φ = (p1MobAut c).φ := funext fun y =>
    p1Mob_p1MobInv c' (p1Mob c y)
  have h := mfderiv_comp y ((p1MobAut c').smooth_φ.mdifferentiableAt (by simp))
    ((p1bxTg c c').smooth_φ.mdifferentiableAt (x := y) (by simp))
  rw [e] at h
  exact h.symm

/-! ## 2. The data of a lift -/

section Lift

variable (C : NTChart sphTree2 ntCentre2)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (hG : GlueCharts A) (hσ : P1NSigDisc A)

set_option hygiene false in
local notation "EU" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "ηe" => p1NEta hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "QQ" => (parDom ℂ EU) 0

variable {c c' : p1Conf3} {N₂ : Set (EU 0)} {x₀ x₀' : EU 0} {h : ℂ × ℂ → ℂ} {z₀ : ℂ} {ρ : ℝ}
  {Z : E2 → ℂ} {v : EU 0 → E2} {V : Set QQ} {F : QQ → QQ}
  (L : P1ng1Lift hA hD hG hσ isCutoff_stdCutoff c c' N₂ x₀ x₀' h z₀ ρ Z v V F)

/-- The parameter set of the domain maps. -/
def p1bx19L (h : ℂ × ℂ → ℂ) (Z : E2 → ℂ) (z₀ : ℂ) (ρ : ℝ) : Set (ℂ × E2) :=
  p1nf4LamC h Z (Metric.ball ((0 : ℂ), z₀) ρ) ∩ p1ng1LamG h Z z₀ ρ

include L

/-- **A lift with its neck maps gives the data `P1bxTr`.** -/
theorem p1bx19_tr {h₁ : ℝ} {G : Set QQ} {B : Set (ℂ × E2)} {N : ℕ}
    {Ψp Ψm : (ℂ × E2) × (ℝ × ℝ) → ℝ × ℝ}
    (K : P1byNeckAt hA hD h Z v x₀ V 1 h₁ G B N Ψp Ψm) :
    P1bxTr C hA hD G F (p1bxTg c c') (p1bx19L h Z z₀ ρ) (fun κ => p1bxMd (p1nf4Cf h Z κ))
      (fun κ => p1bxMd (p1ng1Cg h Z κ)) (fun p => p1Mob (p1nf4Cf h Z p.1) p.2)
      (fun p => p1Mob (p1ng1Cg h Z p.1) p.2) (p1nexPar Z v) (p1byKn hA hD Z v h₁) B N h₁ Ψp Ψm := by
  have hGd : IsScDomain (parDom ℂ EU) G := (relOpen_of_isOpen K.isOpen).isScDomain
  have hcf := p1nf4_cf_hcf (h := h) (Z := Z) isOpen_ball L.h_smooth L.Z_smooth
  have hcg := p1ng1_cg_hcg L.inv L.Z_smooth
  have hl' : ∀ q ∈ G, ‖(F q).1‖ < 1 / 2 := fun q hq =>
    (L.fst_lt q (K.sub hq)).trans_le (saA1_le_half hG)
  have hlen : ∀ q ∈ G, q.1 ≠ 0 →
      glLength (p1byKn hA hD Z v h₁ q).1 = glLength (F q).1 - 2 * h₁ := fun q hq h => by
    rw [K.len_shift q hq h, L.fst q (K.sub hq)]
  have hconj : ∀ q ∈ G, q.1 ≠ 0 → ∀ w, p1Mob (p1ng1Cg h Z (p1nexPar Z v q)) w =
      t4kI q.1 (p1Mob (p1nf4Cf h Z (p1nexPar Z v q)) (t4kI (F q).1 w)) := fun q hq h0 w => by
    have hb := p1bx11_mem (K.lt_half q hq) h0
    have hb' := p1bx11_mem (hl' q hq) fun h => h0 ((L.zero_iff q (K.sub hq)).2 h)
    rw [p1bx19_I hb' w, L.conj q (K.sub hq) h0 w, ← p1bx19_I hb, t4kI_invol hb]
  exact
  { isOpen := K.isOpen
    smooth := IsScSmooth.of_subset hGd K.sub L.smooth
    neck :=
    { one_le := K.one_le
      maps := K.maps
      mapP := K.mapP
      mapM := K.mapM
      dispP := K.dispP
      dispM := K.dispM
      lt_half := K.lt_half
      lt_half' := hl'
      zero_iff := fun q hq => (L.zero_iff q (K.sub hq)).symm
      len := fun q hq h => by rw [← hlen q hq h]; exact K.len q hq h
      main := fun q hq s t hs hc => K.main q hq s t hs (by
        by_cases h : q.1 = 0
        · exact Or.inl h
        · right; rw [hlen q hq h]; exact hc.resolve_left h)
      ghost := fun q hq s t hs hc => by
        refine (K.ghost q hq s t hs ?_).trans ?_
        · by_cases h : q.1 = 0
          · exact Or.inl h
          · right; rw [hlen q hq h]; exact hc.resolve_left h
        · exact congrArg zyPS (Prod.ext (by
            change -(Ψm (p1byKn hA hD Z v h₁ q, (s, t))).1 + 1 = 1 - _; ring) rfl) }
    κn_smooth := K.smooth
    κf_smooth := IsScSmooth.of_subset hGd K.sub L.par_smooth
    Λ_open := hcf.1.inter hcg.1
    maps := fun q hq => ⟨L.memD q (K.sub hq), L.memC q (K.sub hq)⟩
    Nd_smooth := fun κ hκ y => p1bv_cmdAt_mob (I := 𝓘(ℝ, ℂ × E2).prod 𝓘(ℝ, E2))
      (f := fun p : (ℂ × E2) × S2 => p1nf4Cf h Z p.1)
      (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × E2)) (g := p1nf4Cf h Z) (f := Prod.fst) (κ, y)
        (hcf.2 κ hκ.1) contMDiffAt_fst) contMDiffAt_snd
    Nc_smooth := fun κ hκ y => p1bv_cmdAt_mob (I := 𝓘(ℝ, ℂ × E2).prod 𝓘(ℝ, E2))
      (f := fun p : (ℂ × E2) × S2 => p1ng1Cg h Z p.1)
      (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × E2)) (g := p1ng1Cg h Z) (f := Prod.fst) (κ, y)
        (hcg.2 κ hκ.2) contMDiffAt_fst) contMDiffAt_snd
    Nd_eq := fun _ _ _ => rfl
    Nc_eq := fun _ _ _ => rfl
    holD := fun _ _ => p1bxMd_holo _
    holC := fun _ _ => p1bxMd_holo _
    relP := fun q hq z _ => by
      by_cases h0 : q.1 = 0
      · have h0' := (L.zero_iff q (K.sub hq)).1 h0
        rw [p1bxMP, if_pos h0', p1bxMP, if_pos h0]
        exact L.rel_zero_main q (K.sub hq) h0 z
      · have h0' : (F q).1 ≠ 0 := fun h => h0 ((L.zero_iff q (K.sub hq)).2 h)
        rw [p1bxMP, if_neg h0', p1bxMP, if_neg h0]
        exact L.rel_ne q (K.sub hq) h0 z
    relM := fun q hq w _ => by
      by_cases h0 : q.1 = 0
      · have h0' := (L.zero_iff q (K.sub hq)).1 h0
        rw [p1bxMM, if_pos h0', p1bxMM, if_pos h0]
        have e : p1bxMd (p1ng1Cg h Z (p1nexPar Z v q)) w = w := L.ghost_zero q (K.sub hq) h0 w
        rw [e]
        exact L.rel_zero_ghost q (K.sub hq) h0 w
      · have h0' : (F q).1 ≠ 0 := fun h => h0 ((L.zero_iff q (K.sub hq)).2 h)
        have hb := p1bx11_mem (K.lt_half q hq) h0
        rw [p1bxMM, if_neg h0', p1bxMM, if_neg h0]
        have e : t4kI q.1 (p1bxMd (p1ng1Cg h Z (p1nexPar Z v q)) w) =
            p1Mob (p1nf4Cf h Z (p1nexPar Z v q)) (t4kI (F q).1 w) := by
          rw [p1bxMd_apply, hconj q hq h0 w, t4kI_invol hb]
        rw [e]
        exact L.rel_ne q (K.sub hq) h0 _
    conj := hconj }

end Lift

/-- **The fibre maps exist along the lifts at sections of norm `< rb`**, for a tree chart `C` and
the data `A`, `δ` of the nodal charts. -/
def P1bxLiftRad (C : NTChart sphTree2 ntCentre2)
    {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
    {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
    (hG : GlueCharts A) (hσ : P1NSigDisc A) (rb : ℝ) : Prop :=
  ∀ {c c' : p1Conf3} {N₂ : Set (p1NEuSc hA δ h0 hmono hD 0)}
    {x₀ x₀' : p1NEuSc hA δ h0 hmono hD 0} {h : ℂ × ℂ → ℂ} {z₀ : ℂ} {ρ : ℝ} {Z : E2 → ℂ}
    {v : p1NEuSc hA δ h0 hmono hD 0 → E2} {V : Set ((parDom ℂ (p1NEuSc hA δ h0 hmono hD)) 0)}
    {F : (parDom ℂ (p1NEuSc hA δ h0 hmono hD)) 0 → (parDom ℂ (p1NEuSc hA δ h0 hmono hD)) 0},
    P1ng1Lift hA hD hG hσ isCutoff_stdCutoff c c' N₂ x₀ x₀' h z₀ ρ Z v V F →
    ‖x₀‖ < rb → ‖x₀'‖ < rb →
    ∃ (G : Set ((parDom ℂ (p1NEuSc hA δ h0 hmono hD)) 0))
      (T : (parDom ℂ (p1NEuSc hA δ h0 hmono hD)) 0 → (ntFib C) 0 →L[ℝ] (ntFib C) 0),
      IsOpen G ∧ ((0 : ℂ), x₀) ∈ G ∧ G ⊆ V ∧
      P1BvFib (V := ℂ) (W := p1NEuSc hA δ h0 hmono hD) (X := ntFib C) (Y := ntFib C) G T ∧
      ∀ q ∈ G, ‖q.1‖ < 1 / 2 ∧ ‖(F q).1‖ < 1 / 2 ∧
        (q.1 = 0 → p1bxMd (p1nf4Cf h Z (p1nexPar Z v q)) (pt 2) = pt 2) ∧
        ∀ w, P1bxGoal C (p1bxTg c c') (p1bxMd (p1nf4Cf h Z (p1nexPar Z v q)))
          (p1bxMd (p1ng1Cg h Z (p1nexPar Z v q))) q.1 (F q).1 (p1NEta hA δ h0 hmono hD q.2)
          (p1NEta hA δ h0 hmono hD (F q).2) w (T q w)

/-- **The fibre maps along a lift**, for weights `δ` equal to those of the fibre. -/
theorem p1bx19_exists (C : NTChart sphTree2 ntCentre2) (hC1 : ∀ o, C.A.s0 o = 1)
    {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
    {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
    {δ : ℕ → ℝ} (e : δ = C.δ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    (hδ : ∀ m, δ m < 2 * Real.pi) (hD : P1NDense hA δ h0 hmono)
    (hG : GlueCharts A) (hσ : P1NSigDisc A) (hs1 : ∀ j, A.s0 j = 1) :
    ∃ rb > 0, P1bxLiftRad C hA hD hG hσ rb := by
  subst e
  have hge : ∀ j, 1 ≤ A.s0 j := fun j => (hs1 j).ge
  obtain ⟨r₁, hr₁, -, Hr⟩ := p1bx6_exists_rad (As := As) hA C.δ h0 hmono hD
  obtain ⟨r₂, hr₂, Hn⟩ := p1ng1_exists_neck hA C.δ h0 hmono hD hge
  obtain ⟨b₀, hbs, hb₀, -⟩ := p1ng1_exists_bg hA C.δ h0 hmono (hs1 _) (hs1 _) hδ
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun {c c' N₂ x₀ x₀' h z₀ ρ Z v V F} L hx hx' => ?_⟩
  obtain ⟨h₁, G, B, N, Ψp, Ψm, K⟩ := p1by_exists_neckAt hA hD hG hσ isCutoff_stdCutoff L le_rfl
  have H := p1bx19_tr C hA hD hG hσ L K
  have hrad : P1bx6Rad hA C.δ C.h0 C.hmono hD As (min r₁ r₂) := fun a ha har x hxr =>
    Hr a ha (har.trans_le (min_le_left _ _)) x (hxr.trans_le (min_le_left _ _))
  have hsm : ∀ x : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0, ‖x‖ < min r₁ r₂ →
      P1bxSmN C.δ C.h0 C.hmono hA hD x := fun x hxr => by
    obtain ⟨ζ, h1, h2⟩ := Hn x (hxr.trans_le (min_le_right _ _))
    exact ⟨ζ, _, h1, h2⟩
  obtain ⟨G', T, hG', hu, hGG, hT, HT⟩ := p1bx18_exists C hC1 hAs hA hD hG hs1 H hb₀ hbs hrad hsm
    (u₀ := ((0 : ℂ), x₀)) K.mem rfl hx (by rw [L.base]; exact hx')
  refine ⟨G', T, hG', hu, hGG.trans K.sub, hT, fun q hq => ⟨K.lt_half q (hGG hq),
    H.neck.lt_half' q (hGG hq), H.fixD (hGG hq), HT q hq⟩⟩

/-! ## 3. The conditions on the forms -/

section Red

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D)

set_option hygiene false in
local notation "EUD" => p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN
set_option hygiene false in
local notation "QD" => (((ScBanach.const ℂ).prod EUD) 0)
set_option hygiene false in
local notation "ηD" => p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN

/-- `𝓛` on the first sphere. -/
lemma p1bx19_LZ_inl (c : p1Conf3) (x : (EUD) 0) (z : S2) (u : E2) :
    p1byLZ NF c x (Sum.inl z) u =
      (p1MobAut c).d (p1bxPre (ηD x) (Sum.inl z)) (p1bu1M (ηD x) z u) := by
  have key : ∀ (L : LocalAddition E2 S2) (_ : L = p1NLoc) (η' : Section E2 twoSpheres)
      (_ : η' = ηD x) (y : S2) (_ : y = z), (p1MobAut c).d (L.ex ⟨y, η' (Sum.inl z)⟩)
        (L.transport jStd y (η' (Sum.inl z)) u) =
      (p1MobAut c).d (p1bxPre (ηD x) (Sum.inl z)) (p1bu1M (ηD x) z u) := by
    rintro _ rfl _ rfl _ rfl; rfl
  exact key _ NF.hL _ (p1bz_kEta NF x).symm _ (ntg4_fold_inl z)

/-- The transport on the second sphere. -/
lemma p1bx19_KM (η : Section E2 twoSpheres) (w : S2) :
    p1NLoc.transport jStd (pt 2 : S2) (η (Sum.inr w)) = p1bxKM η w := by
  have h2 : (1 / 2 : ℝ) ≤ p1nsHt (pt 2) := by rw [p1nsHt_pt2]; norm_num
  have h := nt_transport_chart (L := p1NLoc) (x := (pt 2 : S2))
    (v := η (Sum.inr w)) (Eventually.of_forall fun v =>
      ⟨mem_extChartAt_source _, p1NLoc_chart (mem_extChartAt_source _) (p1ns_cen_eq h2) v⟩)
  refine h.trans (ContinuousLinearMap.ext fun v => ?_)
  exact congrArg (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bxPre η (Sum.inr w))
    (p1bxPre η (Sum.inr w))) (tangentCoordChange_self (mem_extChartAt_source _))

/-- `𝓛` on the second sphere. -/
lemma p1bx19_LZ_inr (c : p1Conf3) (x : (EUD) 0) (w : S2) (u : E2) :
    p1byLZ NF c x (Sum.inr w) u =
      (p1MobAut c).d (p1bxPre (ηD x) (Sum.inr w)) (p1bxKM (ηD x) w u) := by
  have key : ∀ (L : LocalAddition E2 S2) (_ : L = p1NLoc) (η' : Section E2 twoSpheres)
      (_ : η' = ηD x) (y : S2) (_ : y = pt 2), (p1MobAut c).d (L.ex ⟨y, η' (Sum.inr w)⟩)
        (L.transport jStd y (η' (Sum.inr w)) u) =
      (p1MobAut c).d (p1bxPre (ηD x) (Sum.inr w)) (p1bxKM (ηD x) w u) := by
    rintro _ rfl _ rfl _ rfl
    rw [p1bx19_KM]; rfl
  exact key _ NF.hL _ (p1bz_kEta NF x).symm _ (ntg4_fold_inr w)

lemma p1bx19_OmP {a : ℂ} (ha : a = 0) (g : HolAutS2) (N : S2D) (η : Section E2 twoSpheres)
    (F : Form E2 twoSpheres) (z : S2) (u : E2) : p1bxOmP g N a η F z u =
      g.d (p1bxPre η (Sum.inl (N z))) (p1bu1M η (N z) (F (Sum.inl (N z))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N z u))) := by
  change g.d (p1bxMP a η (N z)) (p1bxWP a η F (N z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N z u)) = _
  rw [p1bxMP, if_pos ha, p1bx11_WP_far η (by rw [ha, norm_zero]; norm_num) (Or.inl ha)]
  rfl

lemma p1bx19_OmM {a : ℂ} (ha : a = 0) (g : HolAutS2) (N : S2D) (η : Section E2 twoSpheres)
    (F : Form E2 twoSpheres) (z : S2) (u : E2) : p1bxOmM g N a η F z u =
      g.d (p1bxPre η (Sum.inr (N z))) (p1bxKM η (N z) (F (Sum.inr (N z))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N z u))) := by
  change g.d (p1bxMM a η (N z)) (p1bxWM a η F (N z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N z u)) = _
  rw [p1bxMM, if_pos ha, p1bx11_WM_far η (by rw [ha, norm_zero]; norm_num) (Or.inl ha)]
  rfl

/-- **The condition over `a ≠ 0`.** -/
theorem p1bx19_preN {c c' f fg : p1Conf3} {q q' : QD} {w w' : (ntFib NF.C) 0} (ha : q.1 ≠ 0)
    (H : P1bxGoal NF.C (p1bxTg c c') (p1bxMd f) (p1bxMd fg) q.1 q'.1 (ηD q.2) (ηD q'.2) w w') :
    P1bxPreN NF c c' f q q' w w' := by
  intro hb hb' F hF hr
  obtain ⟨F', hF', -, h⟩ := H F hF hr
  refine ⟨F', hF', (h hb').trans (funext fun z => ?_)⟩
  change ((p1bxTg c c').d (p1bxMP q.1 (ηD q.2) (p1bxMd f z))).comp
    (zwPull (p1bxMd f) (p1bxWP q.1 (ηD q.2) F) z) = _
  rw [p1bxMP, if_neg ha, p1bxWP, dif_pos hb]
  rfl

/-- **The condition over `a = 0`.** -/
theorem p1bx19_preZ {c c' f fg : p1Conf3} {q q' : QD} {w w' : (ntFib NF.C) 0} (ha : q.1 = 0)
    (ha' : q'.1 = 0) {Q : S2} (hQ0 : Q ≠ pt 0) (hQ2 : Q ≠ pt 2)
    (hf : ∀ y, p1Mob f y = p1nnMu Q hQ0 hQ2 y) (hfg : ∀ y, p1Mob fg y = y)
    (hrel : ∀ y, p1NPre p1NLoc (ηD q'.2) (Sum.inl y) =
      p1ng1Tg c c' (p1NPre p1NLoc (ηD q.2) (Sum.inl (p1Mob f y))))
    (hrel' : ∀ y, p1NPre p1NLoc (ηD q'.2) (Sum.inr y) =
      p1ng1Tg c c' (p1NPre p1NLoc (ηD q.2) (Sum.inr y)))
    (H : P1bxGoal NF.C (p1bxTg c c') (p1bxMd f) (p1bxMd fg) q.1 q'.1 (ηD q.2) (ηD q'.2) w w') :
    P1bxPreZ NF c c' q.2 q'.2 w w' := by
  have ef : p1bxMd f = p1nnMuD Q hQ0 hQ2 := Diffeomorph.ext hf
  have efg : p1bxMd fg = Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞ := Diffeomorph.ext hfg
  refine ⟨Q, hQ0, hQ2, ⟨fun y => ?_, fun y => ?_⟩, fun F hF hr => ?_⟩
  · change p1Mob c' (p1NPre p1NLoc (ηD q'.2) (Sum.inl y)) =
      p1Mob c (p1NPre p1NLoc (ηD q.2) (Sum.inl (p1nnMu Q hQ0 hQ2 y)))
    rw [hrel y, hf y]
    exact p1Mob_p1MobInv c' _
  · change p1Mob c' (p1NPre p1NLoc (ηD q'.2) (Sum.inr y)) =
      p1Mob c (p1NPre p1NLoc (ηD q.2) (Sum.inr y))
    rw [hrel' y]
    exact p1Mob_p1MobInv c' _
  obtain ⟨F', hF', h, -⟩ := H F hF hr
  obtain ⟨h1, h2⟩ := h ha'
  refine ⟨F', hF', ?_⟩
  rintro (z | z)
  · refine ContinuousLinearMap.ext fun u => ?_
    have k1 := (congrArg (fun T : E2 →L[ℝ] E2 => T u) (h1 z)).trans
      (p1bx19_OmP ha (p1bxTg c c') (p1bxMd f) (ηD q.2) F z u)
    have e2 : p1bxPre (ηD q'.2) (Sum.inl z) =
        (p1bxTg c c').φ (p1bxPre (ηD q.2) (Sum.inl (p1bxMd f z))) := hrel z
    have e3 := (p1bx19_LZ_inl NF c' q'.2 z (F' (Sum.inl z) u)).trans
      (congrArg ((p1MobAut c').d (p1bxPre (ηD q'.2) (Sum.inl z))) k1)
    rw [e2] at e3
    refine e3.trans ((congrArg (fun T : E2 →L[ℝ] E2 => T _) (p1bx19_dg c c' _)).trans ?_)
    refine (p1bx19_LZ_inl NF c q.2 (p1bxMd f z) _).symm.trans ?_
    rw [ef]
    exact congrArg (fun T : E2 →L[ℝ] E2 => p1byLZ NF c q.2 (Sum.inl (p1nnMuD Q hQ0 hQ2 z))
      (F (Sum.inl (p1nnMuD Q hQ0 hQ2 z)) (T u)))
      (nodeProp24_mfderiv_sum_inl (p1nnMuD Q hQ0 hQ2) (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞) z).symm
  · refine ContinuousLinearMap.ext fun u => ?_
    have k1 := (congrArg (fun T : E2 →L[ℝ] E2 => T u) (h2 z)).trans
      (p1bx19_OmM ha (p1bxTg c c') (p1bxMd fg) (ηD q.2) F z u)
    have e2 : p1bxPre (ηD q'.2) (Sum.inr z) =
        (p1bxTg c c').φ (p1bxPre (ηD q.2) (Sum.inr (p1bxMd fg z))) := by
      have : p1bxMd fg z = z := hfg z
      rw [this]; exact hrel' z
    have e3 := (p1bx19_LZ_inr NF c' q'.2 z (F' (Sum.inr z) u)).trans
      (congrArg ((p1MobAut c').d (p1bxPre (ηD q'.2) (Sum.inr z))) k1)
    rw [e2] at e3
    refine e3.trans ((congrArg (fun T : E2 →L[ℝ] E2 => T _) (p1bx19_dg c c' _)).trans ?_)
    refine (p1bx19_LZ_inr NF c q.2 (p1bxMd fg z) _).symm.trans ?_
    rw [efg]
    exact congrArg (fun T : E2 →L[ℝ] E2 =>
      p1byLZ NF c q.2 (Sum.inr (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞ z))
      (F (Sum.inr (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞ z)) (T u)))
      (nodeProp24_mfderiv_sum_inr (p1nnMuD Q hQ0 hQ2) (Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞) z).symm

/-! ## 4. The nodal charts -/

/-- **The operators along the lifts between two nodal charts**, with the conditions on the forms,
from `P1bxLiftRad`. -/
theorem p1bx_liftPre_of_rad {rb : ℝ} (H : P1bxLiftRad NF.C D.hA D.hDN D.hG D.hσ rb) :
    P1bxLiftPre NF rb := by
  intro c c' N₂ x₀ x₀' h z₀ ρ Z v V F L hx hx'
  obtain ⟨G, T, hG, hu, hGV, hT, HT⟩ := H L hx hx'
  refine ⟨G, T, hG, hu, hGV, hT, fun q hq w _ => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨-, -, hfix, Hw⟩ := HT q hq
    have hqV := hGV hq
    have ha' := (L.zero_iff q hqV).1 ha
    have hP0 : (p1nexPar Z v q).1 = 0 := by rw [← L.fst q hqV]; exact ha'
    have e : p1nexPar Z v q = ((0 : ℂ), (p1nexPar Z v q).2) := Prod.ext hP0 rfl
    have hκ : ((0 : ℂ), (p1nexPar Z v q).2) ∈ p1nf4LamC h Z (Metric.ball ((0 : ℂ), z₀) ρ) := by
      rw [← e]; exact L.memD q hqV
    obtain ⟨f0, f2⟩ := p1ng1_cf_zero_fix L.inv hκ
    rw [← e] at f0 f2
    obtain ⟨hQ0, hQ2, hQ⟩ := p1nn_holAut_eq_mu (p1MobAut (p1nf4Cf h Z (p1nexPar Z v q))) f0 f2
    exact p1bx19_preZ NF ha ha' hQ0 hQ2 (fun y => congrFun hQ y) (L.ghost_zero q hqV ha)
      (L.rel_zero_main q hqV ha) (L.rel_zero_ghost q hqV ha) (Hw w)
  · exact p1bx19_preN NF ha ((HT q hq).2.2.2 w)

/-- **The operators along the lifts between two nodal charts exist**, with the conditions on the
forms, for lifts at small sections. -/
theorem p1bx_exists_liftPre (hδ : ∀ m, D.CT.δ m < 2 * Real.pi) :
    ∃ rb : ℝ, 0 < rb ∧ rb ≤ p1bzRadF NF ∧ P1bxLiftPre NF rb := by
  obtain ⟨r, hr, H⟩ := p1bx19_exists NF.C NF.hs0 D.hAs D.hA NF.hδ D.CT.h0 D.CT.hmono hδ D.hDN
    D.hG D.hσ D.h1
  exact ⟨min r (p1bzRadF NF), lt_min hr (p1bzRad_pos NF.C NF.hL NF.hs0), min_le_right _ _,
    p1bx_liftPre_of_rad NF fun L hx hx' => H L (hx.trans_le (min_le_left _ _))
      (hx'.trans_le (min_le_left _ _))⟩

/-- **The fibre maps along the lifts between two nodal charts exist.** -/
theorem p1bx_exists_liftFib (hδ : ∀ m, D.CT.δ m < 2 * Real.pi) :
    ∃ rb : ℝ, 0 < rb ∧ rb ≤ p1bzRadF NF ∧ P1byLiftFib NF rb := by
  obtain ⟨rb, h1, h2, H⟩ := p1bx_exists_liftPre NF hδ
  exact ⟨rb, h1, h2, p1bx_liftFib_of_pre h2 H⟩

end Red

end GWMemoir
