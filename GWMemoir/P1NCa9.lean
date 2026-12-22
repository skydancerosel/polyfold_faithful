import GWMemoir.P1NCa8

/-!
# The new section towards a corner chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4–2.6 and Lemmas 3.14–3.17,
for the transitions from a chart of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a nodal map with one node to a corner
chart, near a point with `a₁ ≠ 0`, `a₂ = 0`.

The source is a family `V(s) : S² → S²`, `θ(s) : S² → ℝ²` as in `GWMemoir.P1ncFar`.  The point
`T(s) ∈ E_c` of the corner chart glues at the parameter `a₁′(s)` to `g ∘ V(s) ∘ D_A` away from the
node, and its map on the third sphere is `g ∘ exp(θ(s)) ∘ D_C`.

* `p1nc1_continuous_Zh`: the reading at the node is continuous;
* **`p1nc1_farC`**: the section `T(s)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

lemma p1nc1Zh_eq_phi (H H₁ : ℝ) (ζ : Section E2 twoSpheres) (y : S2) :
    p1nc1Zh H H₁ ζ y = (p1ccHi H H₁ y * p1nc1Up y) • φp (p1NPre p1NLoc ζ (Sum.inl y)) := by
  by_cases h : p1nsHt y ≤ 1 / 2
  · rw [p1nc1Zh, p1nc1Up_zero h, mul_zero, zero_smul, zero_smul]
  · have e : p1NPre p1NLoc ζ (Sum.inl y) = (φp).symm
        (φp y + tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (ζ (Sum.inl y))) :=
      p1nc1_ex_chart (not_le.1 h).le _
    rw [p1nc1Zh, e, p1ng_phi_symm]

/-- **The reading at the node is continuous.** -/
lemma p1nc1_continuous_Zh (H H₁ : ℝ) {ζ : Section E2 twoSpheres} (hc : IsContSection p1NFold ζ) :
    Continuous (p1nc1Zh H H₁ ζ) := by
  have hθ : Continuous fun y : S2 => p1ccHi H H₁ y * p1nc1Up y :=
    (p1ccHi H H₁).contMDiff.continuous.mul (contMDiff_p1nsCut _ _).continuous
  have hex : Continuous fun y : S2 => p1NPre p1NLoc ζ (Sum.inl y) :=
    (p1ng1_continuous_pre hc).comp continuous_inl
  have key : Continuous fun y : S2 =>
      (p1ccHi H H₁ y * p1nc1Up y) • φp (p1NPre p1NLoc ζ (Sum.inl y)) := by
    refine continuous_iff_continuousAt.2 fun y₀ => ?_
    by_cases hy : p1nsHt y₀ < 1 / 2
    · refine (continuousAt_const (y := (0 : E2))).congr ?_
      filter_upwards [contMDiff_p1nsHt.continuous.continuousAt.eventually
        (gt_mem_nhds hy)] with y hy'
      rw [p1nc1Up_zero (le_of_lt hy'), mul_zero, zero_smul]
    · refine hθ.continuousAt.smul (ContinuousAt.comp (g := fun z : S2 => φp z) (f := fun y : S2 =>
        p1NPre p1NLoc ζ (Sum.inl y)) (p1nc1_continuousAt_phi ?_) hex.continuousAt)
      have e : p1NPre p1NLoc ζ (Sum.inl y₀) = (φp).symm
          (φp y₀ + tangentCoordChange 𝓘(ℝ, E2) y₀ (pt 2 : S2) y₀ (ζ (Sum.inl y₀))) :=
        p1nc1_ex_chart (not_lt.1 hy) _
      rw [e]
      exact p1ng_symm_ne _
  exact key.congr fun y => (p1nc1Zh_eq_phi H H₁ ζ y).symm

/-- A continuous section is continuous on the second sphere. -/
lemma p1nc1_ghost_cont {η : Section E2 twoSpheres} (hc : IsContSection p1NFold η) :
    Continuous fun y : S2 => η (Sum.inr y) := by
  have h : Continuous fun y : S2 => φp (p1NPre p1NLoc η (Sum.inr y)) :=
    (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) (pt 2 : S2)).comp_continuous
      ((p1ng1_continuous_pre hc).comp continuous_inr) fun y => p1ng1_inr_source _ y
  exact h.congr fun y => p1ng1_loc_inr _ _

section FarC

/-- **The section on the second sphere of a chart with one node**, with a cut-off at the node. -/
theorem p1nc1_exists_inG {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    (hA : IsStdNeck A) (hG : GlueCharts A) (hA1 : ∀ j, A.s0 j = 1) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
    (As : SectionAtlas (E := E2) sphere3 ncMU) {lo hi : ℝ} (h : lo < hi) (h' : hi < 1) :
    ∃ X : ScOperator (p1NEuSc hA δ h0 hmono hD) (blocks (p1nsCst E2 As) δ h0 hmono),
      ∀ x, ∃ ξ : S2 → E2, IsRep (A := p1nsCst E2 As) ξ (X 0 x) ∧
        ∀ y, p1nsHt y ≤ lo → ξ y = p1NEta hA δ h0 hmono hD x (Sum.inr y) := by
  obtain ⟨X, hX⟩ := t4kk_transOut_side (p1nsCst E2 As) δ h0 hmono (p1nsCst E2 A) δ h0
    hmono (p1nsCst_isStdNeck hA) (p1nsCst_glueCharts hG) false (p1ccHi lo hi) (p1ccHi_near h h')
  have hs : ∀ y, p1nsHt y ≤ -1 / 2 → p1nc1Up y = 0 := fun y hy => p1nc1Up_zero (by linarith)
  refine ⟨(X.comp (p1nsMul2 hA δ h0 hmono (χt := p1nc1Up) (contMDiff_p1nsCut _ _) hs)).comp
    (p1n_isScSubspace_Eu hA δ h0 hmono hD).inclOp, fun x => ⟨_, hX _ _ (p1ns_mul2_isRep hA δ h0
      hmono (χt := p1nc1Up) (contMDiff_p1nsCut _ _) hs hA1 (fun y hy => p1nc1Up_one (by linarith))
      (p1NEta_spec hA δ h0 hmono hD x).2.2.1), fun y hy => ?_⟩⟩
  rw [p1ccHi_one h hy, one_smul, sub_self, zero_smul, add_zero]
  rfl

variable {C : NTChart chain3 ntCentre3} (h1 : ∀ j, C.A.s0 j = 1)
  (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hG : GlueCharts A) (hA1 : ∀ j, A.s0 j = 1) (hD : P1NDense hA C.δ C.h0 C.hmono)
  {Λ Λg : Set Pa} (hΛ : IsOpen Λ) (hΛg : IsOpen Λg) {cf cg : Pa → p1Conf3}
  (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ)
  (hcg : ∀ κ ∈ Λg, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cg κ)
  {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g) {O : Set E2}
  {Ge : E2 → E2} (hOo : IsOpen O) (hGe : ContDiff ℝ ∞ Ge)
  (hOs : ∀ v ∈ O, g ((φp).symm v) ∈ (φp).source) (hO : ∀ v ∈ O, Ge v = φp (g ((φp).symm v)))

set_option maxHeartbeats 1600000 in
-- the three parts of the new section on the chain are assembled in one statement
include hG hA1 h1 hσ hΛ hΛg hcf hcg hg hOo hGe hOs hO in
/-- **The new section towards a corner chart**, sc-smooth in `s`: glued at `a₁′(s)` it is
`g ∘ V(s) ∘ M_{cf(κ(s))}` at height `≤ τ`, and on the third sphere it is
`g ∘ exp(θ(s)) ∘ M_{cg(κ(s))}` there. -/
theorem p1nc1_farC {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2}
    {θ : S 0 → S2 → E2} (HV : P1ncFar hA C.δ C.h0 C.hmono hD U s₀ V θ)
    {x : S 0 → (p1NEuSc hA C.δ C.h0 C.hmono hD) 0} (hxs : IsScSmooth U x)
    (hgh : ∀ s ∈ U, ∀ y, p1NEta hA C.δ C.h0 C.hmono hD (x s) (Sum.inr y) = θ s y)
    {κf : S 0 → Pa} (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) (hκ₀ : κf s₀ ∈ Λ)
    (hκg : κf s₀ ∈ Λg) (hf2 : ∀ y, p1Mob (cf (κf s₀)) y = pt 2 ↔ y = pt 2)
    (hg2 : ∀ y, p1Mob (cg (κf s₀)) y = pt 2 → y = pt 2)
    (himg : ∀ y, g (V s₀ (p1Mob (cf (κf s₀)) y)) ∈ p1NLocImg y)
    (hz0 : ∀ s ∈ U, g (V s (p1Mob (cf (κf s)) (pt 0))) = pt 0)
    (hz1 : ∀ s ∈ U, g (V s (p1Mob (cf (κf s)) (pt 1))) = pt 1)
    (hθO : ∀ y, θ s₀ y ∈ O)
    {a' : S 0 → ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) U a') (ha' : a' s₀ ∈ t4kΛ)
    {τ : ℝ} (hτ : τ < 1) :
    ∃ V₁ : Set (S 0), IsOpen V₁ ∧ s₀ ∈ V₁ ∧ V₁ ⊆ U ∧ ∃ T : S 0 → (ntEuSc C) 0,
      IsScSmooth V₁ T ∧ ∀ s ∈ V₁, a' s ∈ t4kΛ ∧
        (∀ y, p1nsHt y ≤ τ → p1nc1V (a' s) (T s) y = g (V s (p1Mob (cf (κf s)) y))) ∧
        ∀ y, p1nsHt y ≤ τ → p1nc1U (T s) y = g ((φp).symm (θ s (p1Mob (cg (κf s)) y))) := by
  have hUo := HV.isOpen
  have hs₀ := HV.mem
  have hUd : IsScDomain S U := p1nsi_isScDomain hUo
  have hκc : ContinuousOn κf U := hκs.isSc1.isSc0.continuousOn_base
  have hxc : ContinuousOn x U := hxs.isSc1.isSc0.continuousOn_base
  -- the heights
  set τ₁ : ℝ := max τ (19 / 20) with hτ₁
  have hτ₁1 : τ₁ < 1 := max_lt hτ (by norm_num)
  have hτ₁2 : 19 / 20 ≤ τ₁ := le_max_right _ _
  obtain ⟨τ₂, h12, hτ₂⟩ := exists_between hτ₁1
  obtain ⟨H₂, hH₂1, hH₂⟩ := p1ng1_exists_height (f := p1Mob (cg (κf s₀)))
    (p1nf4Mu cg (κf s₀)).continuous (fun y hy => hg2 y hy) hτ₂
  obtain ⟨Hh, hHh, hHh1⟩ := exists_between hH₂1
  obtain ⟨Hi, hHi, hHi1⟩ := exists_between hHh1
  set χ := p1ccHi τ₁ τ₂ with hχ
  have hχn : ∀ᶠ y in 𝓝 (pt 2), χ y = 0 := p1ccHi_near h12 hτ₂
  have hχ1 : ∀ y, p1nsHt y ≤ τ₁ → χ y = 1 := fun y hy => p1ccHi_one h12 hy
  have hχH : ∀ y, χ y ≠ 0 → p1nsHt y ≤ τ₂ := fun y hy => p1ccHi_ht h12 hy
  -- the part on the first sphere
  obtain ⟨V₁, hV₁o, hs₁, hV₁U, T₁, hT₁s, hT₁⟩ := p1nc1_far (Gf := fun _ => 0) (cg := cf) hG hA1
    (p1csA1_isStdNeck C) (p1cc_s0A1 h1) (p1ccD1 C) hΛ hΛ hcf hcf hg contDiff_const HV hκs hκ₀ hκ₀
    hf2 (fun y hy => (hf2 y).1 hy) himg hz1 hτ₁1 hτ₁2
  -- the parts on the second and third sphere
  obtain ⟨B, hBo, haB, hBΛ, Y, hYs, hY⟩ := p1nc1_exists_opB C h1 h12 hτ₂ ha'
  obtain ⟨As⟩ := ncM_sectionAtlas
  obtain ⟨XC, hXC⟩ := p1nc1_exists_inG hA hG hA1 C.δ C.h0 C.hmono hD As hHi hHi1
  obtain ⟨YC, hYC⟩ := p1cc_exists_outC (C := C) As χ hχn
  obtain ⟨V₃, hV₃o, hs₃, hV₃U, WC, hWCs, hWC⟩ := p1cc_moved As C.δ C.h0 C.hmono hΛg hcg
    XC YC hGe hUo hκc hκs hxs hs₀ hκg
  -- the open conditions
  have hκat : ContinuousAt κf s₀ := hκc.continuousAt (hUo.mem_nhds hs₀)
  have hxat : ContinuousAt x s₀ := hxc.continuousAt (hUo.mem_nhds hs₀)
  have haat : ContinuousAt a' s₀ :=
    (has.isSc1.isSc0.continuousOn_base : ContinuousOn a' U).continuousAt (hUo.mem_nhds hs₀)
  have hnO : ∀ᶠ z in 𝓝 (x s₀), ∀ y, p1NEta hA C.δ C.h0 C.hmono hD z (Sum.inr y) ∈ O := by
    obtain ⟨_, -, h⟩ := p1ng1_exists_nbhd hA C.δ C.h0 C.hmono hD (fun j => (hA1 j).ge) hOo (x s₀)
      (fun y => by rw [p1ng1_loc_inr, hgh s₀ hs₀]; exact hθO y)
    filter_upwards [h] with z hz y
    have := hz.1 y
    rwa [p1ng1_loc_inr] at this
  have e1 := hκat.eventually (p1ng1_ht_near hcg hκg (H' := τ₂) (H := Hh)
    fun y hy => (hH₂ y hy).trans hHh)
  obtain ⟨V₄, hV₄s, hV₄o, hs₄⟩ := mem_nhds_iff.1 ((e1.and (hxat.eventually hnO)).and
    (haat.eventually (hBo.mem_nhds haB)))
  set W₁ := V₁ ∩ (V₃ ∩ V₄) with hW₁
  have hVo : IsOpen W₁ := hV₁o.inter (hV₃o.inter hV₄o)
  have hVd : IsScDomain S W₁ := p1nsi_isScDomain hVo
  have hWU : W₁ ⊆ U := fun s hs => hV₁U hs.1
  have haΛ : ∀ s ∈ W₁, a' s ∈ t4kΛ := fun s hs => hBΛ (hV₄s hs.2.2).2
  -- the sections
  let Z : S 0 → Section E2 chain3.X := fun s =>
    p1ciMk (fun y => p1ccEt1 C (T₁ s) (Sum.inl y))
      (fun y => p1nc1Zh τ₁ τ₂ (p1ccEt1 C (T₁ s)) (p1cgTheta (a' s) y))
      (fun y => χ y • Ge (θ s (p1Mob (cg (κf s)) y)))
  let W : S 0 → (blocks C.ntAtlas C.δ C.h0 C.hmono) 0 := fun s =>
    ((p1ciTr1 C).comp (p1ccIn1 C)) 0 (T₁ s) + Y (a' s, T₁ s) + WC s
  have hT₁s' : IsScSmooth W₁ T₁ := hT₁s.of_subset hVd inter_subset_left
  have hWs : IsScSmooth W₁ W := by
    refine ((IsScSmooth.comp hVd (isScDomain_univ _)
      (((p1ciTr1 C).comp (p1ccIn1 C)).isScSmooth (isScDomain_univ _))
      hT₁s' (mapsTo_univ _ _)).add hVd ?_).add hVd (hWCs.of_subset hVd fun s hs => hs.2.1)
    exact IsScSmooth.comp hVd (Neck.isScDomain_famDom hBo) hYs
      ((has.of_subset hVd hWU).scPair hVd hT₁s') fun s hs => (hV₄s hs.2.2).2
  have hinr : ∀ s ∈ W₁, ∀ y, p1ccEt1 C (T₁ s) (Sum.inr y) = 0 := fun s hs y => by
    refine ((hT₁ s hs.1).2.2 y).trans ?_
    exact smul_zero _
  have hsA : ∀ s ∈ W₁, p1ccEt1 C (T₁ s) (Sum.inl (pt 2)) = 0 := fun s hs => (hT₁ s hs.1).1
  have hZr : ∀ s ∈ W₁, IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (Z s) (W s) := by
    intro s hs
    obtain ⟨⟨f1, f2⟩, f3⟩ := hV₄s hs.2.2
    have r1 := p1ciTr1_isRep (p1NEta_spec _ _ _ _ (p1ccD1 C) (T₁ s)).2.2.1
    have r2 := hY (a' s, T₁ s) f3 (hsA s hs)
    obtain ⟨-, ρ', hρ', hρr'⟩ := hWC s hs.2.1
    obtain ⟨fx, r0, hfx⟩ := hXC (x s)
    have r3 := hYC _ _ (hρr' _ r0)
    rw [← hρ'] at r3
    refine p1ns_isRep_congr ?_ ((r1.add r2).add r3)
    funext w
    obtain ⟨v, y, rfl⟩ := NTSph.exists_comp w
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · change p1ccEt1 C (T₁ s) (Sum.inl y) + 0 + 0 = _
      rw [add_zero, add_zero]; rfl
    · change p1nsChit y • p1ccEt1 C (T₁ s) (Sum.inr y) + p1nc1Zh τ₁ τ₂ _ _ + 0 = _
      rw [hinr s hs, smul_zero, zero_add, add_zero]; rfl
    · change 0 + 0 + χ y • Ge (fx (p1nf4Mu cg (κf s) y)) = χ y • Ge (θ s (p1Mob (cg (κf s)) y))
      rw [add_zero, zero_add]
      by_cases hy : χ y = 0
      · rw [hy, zero_smul, zero_smul]
      · have e : fx (p1nf4Mu cg (κf s) y) = θ s (p1Mob (cg (κf s)) y) :=
          (hfx _ (f1 y (hχH y hy)).le).trans (hgh s (hWU hs) _)
        rw [e]
  have hχ2 : χ (pt 2) = 0 := hχn.self_of_nhds
  have hΘc : ∀ a : ℂ, Continuous (p1cgTheta a) := fun a =>
    (sdlJ_scale _ (nodeSa_c_ne_zero a)).continuous.comp gwIso_R.continuous
  have hZc : ∀ s ∈ W₁, IsContSection ntCentre3.fold (Z s) := by
    intro s hs
    have hc1 := (p1NEta_spec _ _ _ _ (p1ccD1 C) (T₁ s)).1
    have hcx := p1nc1_ghost_cont (p1NEta_spec hA C.δ C.h0 C.hmono hD (x s)).1
    refine p1ci_isContSection (fun z => ?_) ?_ ?_
    · exact (Topology.IsOpenEmbedding.inl.continuousAt_iff).2 (hc1 (Sum.inl z))
    · exact (p1nc1_continuous_Zh τ₁ τ₂ hc1).comp (hΘc _)
    · have e : θ s = fun y => p1NEta hA C.δ C.h0 C.hmono hD (x s) (Sum.inr y) :=
        funext fun y => (hgh s (hWU hs) y).symm
      change Continuous fun y => χ y • Ge (θ s (p1Mob (cg (κf s)) y))
      rw [e]
      exact χ.contMDiff.continuous.smul (hGe.continuous.comp
        (hcx.comp (p1mx_continuous_mob _)))
  have hAval : ∀ s ∈ W₁, ∀ y, p1nsHt y ≤ τ₁ →
      p1NPre p1NLoc (p1ccEt1 C (T₁ s)) (Sum.inl y) = g (V s (p1Mob (cf (κf s)) y)) :=
    fun s hs => (hT₁ s hs.1).2.1
  have hfixz : ∀ {y : S2} {v : E2}, p1NLoc.ex ⟨y, v⟩ = y → v = 0 := fun {y v} h =>
    p1ng1_ex_inj y (h.trans (p1NLocEx_zero y).symm)
  have hmem : ∀ s ∈ W₁, W s ∈ ntEu C := by
    intro s hs
    refine p1cc_mem_ntEu hσ (hZc s hs) (p1cc_matching ?_ ?_) (hZr s hs) ?_ ?_
    · change p1ccEt1 C (T₁ s) (Sum.inl (pt 2)) = p1nc1Zh τ₁ τ₂ _ (p1cgTheta (a' s) (pt 2))
      rw [hsA s hs]
      refine (not_not.1 fun h => absurd (p1nc1Zh_ne h12 h).1 ?_).symm
      rw [p1cgTheta_pt2, p1nsHt_neg_two]; norm_num
    · change p1nc1Zh τ₁ τ₂ _ (p1cgTheta (a' s) (-pt 2)) = χ (pt 2) • _
      rw [hχ2, zero_smul]
      refine not_not.1 fun h => absurd (p1nc1Zh_ne h12 h).2 ?_
      have e : p1cgTheta (a' s) (-pt 2) = pt 2 := by
        rw [p1cgTheta, show gwIso_R (-pt 2) = pt 2 by rw [← gwIso_R_pt2, gwIso_R_R]]
        exact p1cgSc_pt2 _
      rw [e, p1nsHt_pt2]; exact not_le.2 hτ₂
    · exact hfixz ((hAval s hs (pt 0) (by rw [p1nsHt_pt0]; linarith)).trans (hz0 s (hWU hs)))
    · exact hfixz ((hAval s hs (pt 1) (by rw [p1nsHt_pt1]; linarith)).trans (hz1 s (hWU hs)))
  refine ⟨W₁, hVo, ⟨hs₁, hs₃, hs₄⟩, hWU,
    scCod (nt_isScSubspace_Eu C) W, isScSmooth_scCod _ hVo hWs hmem, fun s hs => ⟨haΛ s hs, ?_⟩⟩
  have hval : ntocEta C (scCod (nt_isScSubspace_Eu C) W s) = Z s := by
    refine p1cc_eta_eq (hZc s hs) ?_
    have e := scCod_val (nt_isScSubspace_Eu C) (f := W) (hmem s hs)
    exact e.symm ▸ hZr s hs
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · refine (p1nc1_glue_of (ζ := p1ccEt1 C (T₁ s)) (haΛ s hs) h12 (fun y _ => ?_) (fun y => ?_)
      (hy.trans (le_max_left _ _))).trans (hAval s hs y (hy.trans (le_max_left _ _)))
    · rw [hval]; rfl
    · rw [hval]; rfl
  · change p1ccUx _ _ = _
    rw [p1ccUx_gh _ (by decide), hval]
    change (φp).symm (χ y • Ge (θ s (p1Mob (cg (κf s)) y))) = _
    have h := (hV₄s hs.2.2).1.2 (p1Mob (cg (κf s)) y)
    rw [hgh s (hWU hs)] at h
    rw [hχ1 y (hy.trans (le_max_left _ _)), one_smul, hO _ h, (φp).left_inv (hOs _ h)]

end FarC

end GWMemoir
