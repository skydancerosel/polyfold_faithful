import GWMemoir.P1He8

/-!
# The lift to a corner chart, for target maps depending on the parameter and on the point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 and Lemmas 3.14–3.17, for
the transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a nodal map with one node, towards a
chart at a map with two nodes.

* **`p1he_ncfarC`**: the statement of `GWMemoir.p1nc1_farC` with the target maps `g_{κ,y}` on the
  first and `G_{κ,y}` on the second sphere;
* **`p1he_toC`**: the lift to a corner chart, `c′ = c(a₁′)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)
open Neck.Trans257

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The new section -/

section FarC

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]
variable {C : NTChart chain3 ntCentre3} (h1 : ∀ j, C.A.s0 j = 1)
  (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hG : GlueCharts A) (hA1 : ∀ j, A.s0 j = 1) (hD : P1NDense hA C.δ C.h0 C.hmono)
  {Λ Λg : Set Pa} (hΛ : IsOpen Λ) (hΛg : IsOpen Λg) {cf cg : Pa → p1Conf3}
  (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ)
  (hcg : ∀ κ ∈ Λg, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cg κ)
  {gf gh : Pa → S2 → S2 → S2}
  (hg : ∀ κ ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
    (fun q : Pa × S2 × S2 => gf q.1 q.2.1 q.2.2) (κ, y, w))
  (hgh' : ∀ κ ∈ Λg, ∀ y w, ContMDiffAt (𝓘(ℝ, Pa).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
    (fun q : Pa × S2 × S2 => gh q.1 q.2.1 q.2.2) (κ, y, w))

set_option maxHeartbeats 1600000 in
-- the three parts of the new section on the chain are assembled in one statement
include hG hA1 h1 hσ hΛ hΛg hcf hcg hg hgh' in
/-- **The new section towards a corner chart**, sc-smooth in `s`: glued at `a₁′(s)` it is
`g_{κ(s),·} ∘ V(s) ∘ M_{cf(κ(s))}` at height `≤ τ`, and on the third sphere it is
`G_{κ(s),·} ∘ exp(θ(s)) ∘ M_{cg(κ(s))}` there. -/
theorem p1he_ncfarC {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2}
    {θ : S 0 → S2 → E2} (HV : P1ncFar hA C.δ C.h0 C.hmono hD U s₀ V θ)
    {x : S 0 → (p1NEuSc hA C.δ C.h0 C.hmono hD) 0} (hxs : IsScSmooth U x)
    (hgh : ∀ s ∈ U, ∀ y, p1NEta hA C.δ C.h0 C.hmono hD (x s) (Sum.inr y) = θ s y)
    {κf : S 0 → Pa} (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) (hκ₀ : κf s₀ ∈ Λ)
    (hκg : κf s₀ ∈ Λg) (hf2 : ∀ y, p1Mob (cf (κf s₀)) y = pt 2 ↔ y = pt 2)
    (hg2 : ∀ y, p1Mob (cg (κf s₀)) y = pt 2 → y = pt 2)
    (himg : ∀ y, gf (κf s₀) y (V s₀ (p1Mob (cf (κf s₀)) y)) ∈ p1NLocImg y)
    (hz0 : ∀ s ∈ U, gf (κf s) (pt 0) (V s (p1Mob (cf (κf s)) (pt 0))) = pt 0)
    (hz1 : ∀ s ∈ U, gf (κf s) (pt 1) (V s (p1Mob (cf (κf s)) (pt 1))) = pt 1)
    (hθs : ∀ y, gh (κf s₀) y ((φp).symm (θ s₀ (p1Mob (cg (κf s₀)) y))) ∈ (φp).source)
    {a' : S 0 → ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) U a') (ha' : a' s₀ ∈ t4kΛ)
    {τ : ℝ} (hτ : τ < 1) :
    ∃ V₁ : Set (S 0), IsOpen V₁ ∧ s₀ ∈ V₁ ∧ V₁ ⊆ U ∧ ∃ T : S 0 → (ntEuSc C) 0,
      IsScSmooth V₁ T ∧ ∀ s ∈ V₁, a' s ∈ t4kΛ ∧
        (∀ y, p1nsHt y ≤ τ → p1nc1V (a' s) (T s) y =
          gf (κf s) y (V s (p1Mob (cf (κf s)) y))) ∧
        ∀ y, p1nsHt y ≤ τ → p1nc1U (T s) y =
          gh (κf s) y ((φp).symm (θ s (p1Mob (cg (κf s)) y))) := by
  have hUo := HV.isOpen
  have hs₀ := HV.mem
  have hUd : IsScDomain S U := p1nsi_isScDomain hUo
  have hκc : ContinuousOn κf U := hκs.isSc1.isSc0.continuousOn_base
  have hxc : ContinuousOn x U := hxs.isSc1.isSc0.continuousOn_base
  have hθc : Continuous (θ s₀) :=
    (p1nc1_ghost_cont (p1NEta_spec hA C.δ C.h0 C.hmono hD (x s₀)).1).congr fun y => hgh s₀ hs₀ y
  obtain ⟨O, Ge, hOo, hO₀, hGe, hOG⟩ := p1he_exists_ext hΛg hgh' hκg
    (θ := fun y => θ s₀ (p1Mob (cg (κf s₀)) y)) (hθc.comp (p1nf4Mu cg (κf s₀)).continuous) hθs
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
  obtain ⟨V₁, hV₁o, hs₁, hV₁U, T₁, hT₁s, hT₁⟩ := p1he_ncfar (Gf := fun _ _ _ => 0) (cg := cf) hG hA1
    (p1csA1_isStdNeck C) (p1cc_s0A1 h1) (p1ccD1 C) hΛ hΛ hcf hcf hg
    (fun _ _ _ _ => contMDiffAt_const) HV hκs hκ₀ hκ₀
    hf2 (fun y hy => (hf2 y).1 hy) himg hz1 hτ₁1 hτ₁2
  -- the parts on the second and third sphere
  obtain ⟨B, hBo, haB, hBΛ, Y, hYs, hY⟩ := p1nc1_exists_opB C h1 h12 hτ₂ ha'
  obtain ⟨As⟩ := ncM_sectionAtlas
  obtain ⟨XC, hXC⟩ := p1nc1_exists_inG hA hG hA1 C.δ C.h0 C.hmono hD As hHi hHi1
  obtain ⟨YC, hYC⟩ := p1cc_exists_outC (C := C) As χ hχn
  obtain ⟨V₃, hV₃o, hs₃, hV₃U, WC, hWCs, hWC⟩ := p1he_moved As C.δ C.h0 C.hmono hΛg hcg
    XC YC (fun κ _ y v => hGe (κ, y, v)) hUo hκc hκs hxs hs₀ hκg
  -- the open conditions
  have hκat : ContinuousAt κf s₀ := hκc.continuousAt (hUo.mem_nhds hs₀)
  have hxat : ContinuousAt x s₀ := hxc.continuousAt (hUo.mem_nhds hs₀)
  have haat : ContinuousAt a' s₀ :=
    (has.isSc1.isSc0.continuousOn_base : ContinuousOn a' U).continuousAt (hUo.mem_nhds hs₀)
  have hnO : ∀ᶠ s in 𝓝 s₀, ∀ y, (κf s, y, p1NEta hA C.δ C.h0 C.hmono hD (x s)
      (Sum.inr (p1Mob (cg (κf s)) y))) ∈ O := by
    filter_upwards [(hκat.prodMk hxat).eventually (p1he_near_O hA C.δ C.h0 C.hmono hD
      (fun j => (hA1 j).ge) hcg hκg hOo fun y => by
        rw [p1ng1_loc_inr, hgh s₀ hs₀]; exact hO₀ y)] with s hs y
    have := hs y
    rwa [p1ng1_loc_inr] at this
  have e1 := hκat.eventually (p1ng1_ht_near hcg hκg (H' := τ₂) (H := Hh)
    fun y hy => (hH₂ y hy).trans hHh)
  obtain ⟨V₄, hV₄s, hV₄o, hs₄⟩ := mem_nhds_iff.1 ((e1.and hnO).and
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
      (fun y => χ y • Ge (κf s) y (θ s (p1Mob (cg (κf s)) y)))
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
    · change 0 + 0 + χ y • Ge (κf s) y (fx (p1nf4Mu cg (κf s) y)) =
        χ y • Ge (κf s) y (θ s (p1Mob (cg (κf s)) y))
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
      change Continuous fun y => χ y • Ge (κf s) y (θ s (p1Mob (cg (κf s)) y))
      rw [e]
      exact χ.contMDiff.continuous.smul (hGe.continuous.comp
        (continuous_const.prodMk (continuous_id.prodMk (hcx.comp (p1mx_continuous_mob _)))))
  have hAval : ∀ s ∈ W₁, ∀ y, p1nsHt y ≤ τ₁ →
      p1NPre p1NLoc (p1ccEt1 C (T₁ s)) (Sum.inl y) = gf (κf s) y (V s (p1Mob (cf (κf s)) y)) :=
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
    change (φp).symm (χ y • Ge (κf s) y (θ s (p1Mob (cg (κf s)) y))) = _
    have h := (hV₄s hs.2.2).1.2 y
    rw [hgh s (hWU hs)] at h
    obtain ⟨-, o2, o3⟩ := hOG _ h
    rw [hχ1 y (hy.trans (le_max_left _ _)), one_smul]
    exact (congrArg (φp).symm o3).trans ((φp).left_inv o2)

end FarC

/-! ## 2. The lift -/

section Lift

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {g : S2 → S2} {GA GC : Q → S2 → S2 → S2} {Λq : Set Q} (HG : P1heNear g GA GC Λq)
  {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2} {θ : S 0 → S2 → E2}
  {a c : S 0 → ℂ} {l : S 0 → Q} {P : S 0 → ℂ × W} {bf K1 K2 Dp Dm : ℂ × W → ℂ} {M : ℝ} {Vw : Set W}
  {Λ : Set (ℂ × W)} {cA : ℂ × W → p1Conf3}

section ToC

variable {C : NTChart chain3 ntCentre3} (h1 : ∀ j, C.A.s0 j = 1)
  (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)

variable (hD : P1NDense hA C.δ C.h0 C.hmono) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)

set_option maxHeartbeats 1600000 in
-- the far part and the neck step are combined
include hG hs1 h1 hσ hW HG in
/-- **The lift to a corner chart** near a point with `a₁′ ≠ 0`, `a₂′ = 0`: an sc-smooth `ξ(s)` such
that the glued map at `(a₁′(s), a₂′(s))` is
`(G_A ∘ V(s), G_C ∘ exp θ(s))` in the sense of `P1heNcRel`. -/
theorem p1he_toC {x : S 0 → (p1NEuSc hA C.δ C.h0 C.hmono hD) 0} {c' a₁' : S 0 → ℂ}
    (HS : P1ncSrc hA C.δ C.h0 C.hmono hD U s₀ V θ a c x)
    (HP : P1ncPar U s₀ a c c' P bf K1 K2 Dp Dm M Vw Λ cA)
    (ha₁s : IsScSmooth (F := ScBanach.const ℂ) U a₁') (ha₁ : ∀ s ∈ U, a₁' s ∈ t4kΛ)
    (hac : ∀ s ∈ U, c' s = nodeSa_c (a₁' s))
    (hls : IsScSmooth (F := ScBanach.const Q) U l) (hlΛ : ∀ s ∈ U, l s ∈ Λq)
    (hz0 : ∀ s ∈ U, GA (l s) (pt 0) (V s (p1Mob (cA (P s)) (pt 0))) = pt 0)
    (hz1 : ∀ s ∈ U, GA (l s) (pt 1) (V s (p1Mob (cA (P s)) (pt 1))) = pt 1)
    {N₂ : Set ((p1ccE2 C) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (C.δ 0) (p1ccEt2 C x) ζ)
    {ξ₀' : (ntEuSc C) 0} (hx₀' : p1ccPB h1 ξ₀' ∈ N₂)
    (hx₀V : ∀ y, p1nc1V (a₁' s₀) ξ₀' y = GA (l s₀) y (V s₀ (p1Mob (cA (P s₀)) y)))
    (hx₀u : ∀ y, p1nc1U ξ₀' y =
      GC (l s₀) y ((φp).symm (θ s₀ (p1Mob (p1ttCg K1 K2 Dm (P s₀)) y)))) :
    ∃ V₁ : Set (S 0), IsOpen V₁ ∧ s₀ ∈ V₁ ∧ V₁ ⊆ U ∧
      ∃ ξ : S 0 → (ntEuSc C) 0, IsScSmooth V₁ ξ ∧
        P1tc1NeckForm bf K1 K2 Dp Dm M Vw P V₁ ∧
        ∀ s ∈ V₁,
          sdnl_cZ (a s) = Complex.exp (2 * Real.pi * (Dm (P s) - Dp (P s))) * sdnl_cZ (P s).1 ∧
          P1heNcRel stdCutoff (GA (l s)) (GC (l s)) (p1Mob (cA (P s)))
            (p1Mob (p1ttCf K1 K2 Dp (P s)))
            (p1Mob (p1ttCg K1 K2 Dm (P s))) (a s) (P s).1 (c s) (nodeSa_c (a₁' s)) (V s)
            (fun y => (φp).symm (θ s y)) (p1nc1V (a₁' s) (ξ s)) (p1nc1U (ξ s)) := by
  obtain ⟨hΛ', -, hcg⟩ := p1tt_families HP.coef.k1_smooth HP.coef.k2_smooth HP.coef.dp_smooth
    HP.coef.dm_smooth
  have hs₀ := HP.mem
  have ha₁₀ := ha₁ s₀ hs₀
  obtain ⟨σ, τ, hσ1, hτ1, hστ, hSτ, hcore⟩ := p1he_nccore hA hD hs1 (p1csA2_isStdNeck C) (p1ccD2 C)
    (p1csA2_glueCharts C) (p1cc_s0A2 (C := C) h1) C.hδ0 C.hδ hW HG
    HS HP hlΛ hN₂o hadm₂ hx₀' (fun y hy => by
      rw [← hx₀V, hac s₀ hs₀, p1nc1_V_S ha₁₀ _ hy]; exact p1ccUx_PB_inl h1 _ hy)
      (fun y => (p1ccUx_PB_inr h1 _ y).trans (hx₀u y))
  have hUd := p1nsi_isScDomain HP.isOpen
  obtain ⟨V₁, hV₁o, hs₁, hV₁U, T, hTs, hT⟩ := p1he_ncfarC h1 hσ hA hG hs1 hD
    (Λ := Λ ×ˢ Λq) (Λg := p1ttLa K1 K2 ×ˢ Λq) (HP.Λ_open.prod HG.isOpen) (hΛ'.prod HG.isOpen)
    (cf := fun q : (ℂ × W) × Q => cA q.1) (cg := fun q : (ℂ × W) × Q => p1ttCg K1 K2 Dm q.1)
    (fun κ hκ' => p1he_smooth_fst (HP.cA_smooth _ hκ'.1))
    (fun κ hκ' => p1he_smooth_fst (hcg _ hκ'.1))
    (gf := fun q : (ℂ × W) × Q => GA q.2) (gh := fun q : (ℂ × W) × Q => GC q.2)
    (fun κ hκ' y w => p1he_smooth_snd (HG.main_smooth _ hκ'.2 y w))
    (fun κ hκ' y w => p1he_smooth_snd (HG.ghost_smooth _ hκ'.2 y w))
    HS.far HS.x_smooth HS.ghost (κf := fun s => (P s, l s)) (HP.P_smooth.scPair hUd hls)
    ⟨HP.P_mem s₀ hs₀, hlΛ s₀ hs₀⟩ ⟨HP.P_la s₀ hs₀, hlΛ s₀ hs₀⟩ HP.cA_iff
    (fun y hy => p1tc1_cg_zero_pt2 HP.P_zero hy)
    (fun y => by
      have h : GA (l s₀) y (V s₀ (p1Mob (cA (P s₀)) y)) ∈ p1NLocImg y := by
        rw [← hx₀V]; exact p1nc1_V_img h1 hσ ha₁₀ _ _
      exact h) hz0 hz1
    (fun y => by
      have h : GC (l s₀) y ((φp).symm (θ s₀ (p1Mob (p1ttCg K1 K2 Dm (P s₀)) y))) ∈
          (φp).source := by
        rw [← hx₀u, p1nc1_U_eq]; exact p1he_symm_mem _
      exact h) ha₁s ha₁₀ hτ1
  have hV₁d := p1nsi_isScDomain hV₁o
  -- the readings of `T(s)` near the node of `B`
  have hTV : ∀ s ∈ V₁, ∀ y, 399 / 400 ≤ p1nsHt y →
      p1NPre p1NLoc (p1ccEt2 C (p1ccPB h1 (T s))) (Sum.inl y) =
        p1nc1V (a₁' s) (T s) (p1nc1Sc (c' s) y) := fun s hs y hy => by
    rw [hac s (hV₁U hs), p1nc1_V_S (hT s hs).1 _ hy]; exact p1ccUx_PB_inl h1 _ hy
  have hlow : P1mxLow (p1ccEt2 C (p1ccPB h1 ξ₀')) (p1ccEt2 C (p1ccPB h1 (T s₀))) (σ + 1) := by
    obtain ⟨-, t1, t2⟩ := hT s₀ hs₁
    refine p1nc1_low h1 ha₁₀ (fun y hy => ?_) fun y hy =>
      (t2 y (hy.le.trans hστ)).trans (hx₀u y).symm
    rw [hx₀V, ← hac s₀ hs₀]
    exact t1 _ (hSτ y hy.le)
  obtain ⟨V₂, hV₂o, hs₂, hV₂U, X, hXs, hX0, hXn, hX⟩ := hcore hV₁o hs₁ hV₁U
    (T := fun s => p1ccPB h1 (T s))
    (IsScSmooth.comp hV₁d (isScDomain_univ _) (p1ccPB_smooth h1 (isScDomain_univ _)) hTs
      (mapsTo_univ _ _))
    (VT := fun s => p1nc1V (a₁' s) (T s)) hTV (fun s hs => (hT s hs).2.1)
    (fun s hs y hy => (p1ccUx_PB_inr h1 _ y).trans ((hT s hs).2.2 y hy))
    hlow
  have hV₂d := p1nsi_isScDomain hV₂o
  have hTs' := hTs.of_subset hV₂d hV₂U
  have hOAs : IsScSmooth V₂ fun s => p1ccOA hσ 0 (T s) :=
    IsScSmooth.comp hV₂d (isScDomain_univ _) ((p1ccOA hσ).isScSmooth (isScDomain_univ _)) hTs'
      (mapsTo_univ _ _)
  have hξs := p1ccIns_smooth hσ h1 hV₂d hTs' hOAs hXs
  have hrel : ∀ s ∈ V₂,
      sdnl_cZ (a s) = Complex.exp (2 * Real.pi * (Dm (P s) - Dp (P s))) * sdnl_cZ (P s).1 ∧
      P1heNcRel stdCutoff (GA (l s)) (GC (l s)) (p1Mob (cA (P s))) (p1Mob (p1ttCf K1 K2 Dp (P s)))
        (p1Mob (p1ttCg K1 K2 Dm (P s))) (a s) (P s).1 (c s) (nodeSa_c (a₁' s)) (V s)
        (fun y => (φp).symm (θ s y))
        (p1nc1V (a₁' s) (p1ccIns hσ h1 (T s) (p1ccOA hσ 0 (T s)) (X s)))
        (p1nc1U (p1ccIns hσ h1 (T s) (p1ccOA hσ 0 (T s)) (X s))) := by
    intro s hs
    obtain ⟨-, -, x3, x4, x5⟩ := hX s hs
    have hsU := hV₁U (hV₂U hs)
    have L₁ : P1mxLow (p1ccEt1 C (p1ccOA hσ 0 (T s))) (p1ccEt1 C (p1ccOA hσ 0 (T s))) (σ + 1) :=
      fun _ _ => ⟨rfl, rfl⟩
    have hσ0 : 0 ≤ σ + 1 := by linarith
    refine ⟨x3, ?_⟩
    have hcc := hac s hsU
    have r1 : ∀ y, 399 / 400 ≤ p1nsHt y → p1NPre p1NLoc (p1ccEt2 C (X s)) (Sum.inl y) =
        p1nc1V (a₁' s) (p1ccIns hσ h1 (T s) (p1ccOA hσ 0 (T s)) (X s)) (p1nc1Sc (c' s) y) :=
      fun y hy => by rw [hcc, p1nc1_V_S (ha₁ s hsU) _ hy, p1ccIns_Bl hσ0 L₁ x4 hy]
    have r2 : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) →
        p1nc1V (a₁' s) (p1ccIns hσ h1 (T s) (p1ccOA hσ 0 (T s)) (X s)) (p1nc1Sc (c' s) y) =
          p1nc1V (a₁' s) (T s) (p1nc1Sc (c' s) y) := fun y hy => by
      rw [hcc]; exact p1nc1_ins_V h1 hσ (by linarith) x4 _ hy
    have r4 : ∀ y, p1NPre p1NLoc (p1ccEt2 C (X s)) (Sum.inr y) =
        p1nc1U (p1ccIns hσ h1 (T s) (p1ccOA hσ 0 (T s)) (X s)) y := fun y => by
      unfold p1nc1U
      rw [p1ccIns_C hσ0 x4 y]
    have r3 := x5 (p1nc1_V_continuous h1 hσ (ha₁ s hsU) _) (p1nc1_U_continuous hσ _)
      (p1nc1_U_ne _) r1 r4 r2
    rw [hcc] at r3
    exact r3
  exact ⟨V₂, hV₂o, hs₂, fun s hs => hV₁U (hV₂U hs), _, hξs, hXn, hrel⟩

end ToC

end Lift

end GWMemoir
