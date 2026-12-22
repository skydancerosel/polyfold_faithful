import GWMemoir.P1TCa11
import GWMemoir.P1CCa19
import GWMemoir.P1TTa8
import GWMemoir.P1Off2TT

/-!
# Objects on two spheres and their glued objects, in one normal form

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17
(pp. 73–77), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* `P1tcNF β c a v w α`: the stable map `α` is, up to an isomorphism, the map `M_c ∘ v` on two
  spheres with the three marked points `1/w_i` on the ghost sphere (`a = 0`), or the glued map
  `M_c ∘ ⊕_a v` on the sphere with the marked points `I_{c(a)}(1/w_i)` (`a ≠ 0`);
* **`p1tc1_iso_of_rel`**: the relations of the maps and of the marks give an isomorphism;
* **`p1tc1_rel_of_iso`**: over `a = 0` an isomorphism gives the relations, with Möbius maps on both
  spheres;
* **`p1tc1_nf_T`**: the objects of a chart at `D₁₂₃`, with the marks `p1tcMT λ κ`;
* **`p1tc1_nf_C`**: the objects of a corner chart with `a₂ ≠ 0`, with the marks `p1tcMC τ c(a₂)`;
  for `a₁ ≠ 0` through `⊕_{a₂}(⊕_{a₁}(u_A, u_B), u_C)(y/c₁) = ⊕_{a₁}(u_A, ⊕_{a₂}(u_B, u_C))(y)`
  (**`p1tc1_gl11`**).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The normal form -/

/-- **The normal form.** -/
def P1tcNF (β : ℝ → ℝ) (c : p1Conf3) (a : ℂ) (v : twoSpheres.S → S2) (w : Fin 3 → ℂ) {d : ℝ}
    (α : StableMap omS2 3 3 d) : Prop :=
  (a = 0 → ∃ (hz : P1NMarkAdm fun i => (Sum.inr (p1ttU (w i)) : S22))
    (f : (p1NDomM _ hz).Iso α.dom), ∀ y : S22, α.u (f.φ y) = p1Mob c (v y)) ∧
  (a ≠ 0 → ∃ (hQ : Injective fun i => p1ng1Inv (nodeSa_c a) (p1ttU (w i)))
    (f : (p1nmSph _ hQ).Iso α.dom), ∀ y : S2, α.u (f.φ y) = p1Mob c (p1NGl β a v y))

section Iso

variable {β : ℝ → ℝ} {c c' : p1Conf3} {a a' : ℂ} {v v' : twoSpheres.S → S2} {w w' : Fin 3 → ℂ}
  {d : ℝ} {α α' : StableMap omS2 3 3 d}

/-- **The relations give an isomorphism.** -/
theorem p1tc1_iso_of_rel (H : P1tcNF β c a v w α) (H' : P1tcNF β c' a' v' w' α')
    (ha : a = 0 ↔ a' = 0) {e f : p1Conf3} (hm : ∀ i, p1Mob f (p1ttU (w' i)) = p1ttU (w i))
    (h0 : a = 0 → p1Mob e (pt 2) = pt 2 ∧ p1Mob f (pt 2) = pt 2 ∧
      (∀ y, v' (Sum.inl y) = p1ng1Tg c c' (v (Sum.inl (p1Mob e y)))) ∧
      ∀ y, v' (Sum.inr y) = p1ng1Tg c c' (v (Sum.inr (p1Mob f y))))
    (h1 : a ≠ 0 → (∀ y, p1NGl β a' v' y = p1ng1Tg c c' (p1NGl β a v (p1Mob e y))) ∧
      ∀ y, p1Mob e (p1ng1Inv (nodeSa_c a') y) = p1ng1Inv (nodeSa_c a) (p1Mob f y)) :
    Nonempty (α.Iso α') := by
  have hg : ∀ p, p1Mob c' (p1ng1Tg c c' p) = p1Mob c p := fun p => p1Mob_p1MobInv c' _
  suffices h : Nonempty (α'.Iso α) by obtain ⟨g⟩ := h; exact ⟨g.symm⟩
  by_cases h : a = 0
  · obtain ⟨hz, F, hF⟩ := H.1 h
    obtain ⟨hz', F', hF'⟩ := H'.1 (ha.1 h)
    obtain ⟨he, hf, r1, r2⟩ := h0 h
    let M := p1ccIsoTwo hz hz' he hf (Function.Embedding.refl (Fin 3)) fun i =>
      congrArg Sum.inr (hm i)
    let M' : (p1NDomM _ hz').Iso (p1NDomM _ hz) :=
      ⟨M.φ, M.holo, M.marked, M.nodes⟩
    refine ⟨⟨F'.symm.trans (M'.trans F), fun x => ?_⟩⟩
    obtain ⟨y, rfl⟩ : ∃ y : S22, F'.φ y = x := ⟨F'.φ.symm x, F'.φ.apply_symm_apply x⟩
    refine (congrArg (fun z => α.u (F.φ (M.φ z))) (F'.φ.symm_apply_apply y)).trans ?_
    refine (hF _).trans (Eq.trans ?_ (hF' y).symm)
    rcases y with y | y
    · exact ((congrArg (p1Mob c') (r1 y)).trans (hg _)).symm
    · exact ((congrArg (p1Mob c') (r2 y)).trans (hg _)).symm
  · obtain ⟨hz, F, hF⟩ := H.2 h
    obtain ⟨hz', F', hF'⟩ := H'.2 fun h' => h (ha.2 h')
    obtain ⟨r1, r2⟩ := h1 h
    let M := p1tdSphIso (hu := hz') (hv := hz) (p1MAutDiffeo (p1MobAut e)) (p1tt_mob_holo e)
      fun i => (r2 _).trans (congrArg _ (hm i))
    refine ⟨⟨F'.symm.trans (M.trans F), fun x => ?_⟩⟩
    obtain ⟨y, rfl⟩ : ∃ y : S2, F'.φ y = x := ⟨F'.φ.symm x, F'.φ.apply_symm_apply x⟩
    refine (congrArg (fun z => α.u (F.φ (M.φ z))) (F'.φ.symm_apply_apply y)).trans ?_
    refine (hF _).trans (Eq.trans ?_ (hF' y).symm)
    exact ((congrArg (p1Mob c') (r1 y)).trans (hg _)).symm

/-- **Over `a = 0` an isomorphism gives the relations.** -/
theorem p1tc1_rel_of_iso (H : P1tcNF β c a v w α) (H' : P1tcNF β c' a' v' w' α') (ha : a = 0)
    (g : α.Iso α') : a' = 0 ∧ ∃ e f : p1Conf3, p1Mob e (pt 2) = pt 2 ∧ p1Mob f (pt 2) = pt 2 ∧
      (∀ i, p1Mob f (p1ttU (w' i)) = p1ttU (w i)) ∧
      (∀ y, p1Mob c' (v' (Sum.inl y)) = p1Mob c (v (Sum.inl (p1Mob e y)))) ∧
      ∀ y, p1Mob c' (v' (Sum.inr y)) = p1Mob c (v (Sum.inr (p1Mob f y))) := by
  obtain ⟨hz, F, hF⟩ := H.1 ha
  have ha' : a' = 0 := by
    by_contra h
    obtain ⟨hz', F', -⟩ := H'.2 h
    have hn := p1cd_nodes_ncard (F.trans (g.φ.trans F'.symm))
    have h1 : (p1NDomM _ hz).nodes.ncard = 1 := Set.ncard_singleton _
    have h2 : (p1nmSph _ hz').nodes.ncard = 0 := Set.ncard_empty _
    rw [h1, h2] at hn
    exact absurd hn one_ne_zero
  refine ⟨ha', ?_⟩
  obtain ⟨hz', F', hF'⟩ := H'.1 ha'
  let G : (p1NDomM _ hz').Iso (p1NDomM _ hz) := F'.trans (g.φ.symm.trans F.symm)
  have hG : ∀ y : S22, p1Mob c (v (G.φ y)) = p1Mob c' (v' y) := fun y =>
    (hF _).symm.trans (((congrArg α.u (F.φ.apply_symm_apply _)).trans
      (g.symm.comm (F'.φ y))).trans (hF' y))
  let G' : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S22 S22 ∞ := G.φ
  have hm : ∀ i, G' (Sum.inr (p1ttU (w' i))) = Sum.inr (p1ttU (w i)) := G.marked
  have hR := hm 0
  have hnode : G' (Sum.inr (pt 2)) = Sum.inr (pt 2) := p1crs_node_inr G' hR G.nodes
  have hL : G' (Sum.inl (pt 2)) = Sum.inl (pt 2) := by
    have hmem : s(G' (Sum.inl (pt 2)), G' (Sum.inr (pt 2))) ∈ (p1NDomM _ hz).nodes := by
      rw [← G.nodes]; exact ⟨_, rfl, rfl⟩
    have hpair : s(G' (Sum.inl (pt 2)), G' (Sum.inr (pt 2))) =
        s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := hmem
    rcases Sym2.eq_iff.1 hpair with e | e
    · exact e.1
    · exact absurd (e.2.symm.trans hnode) Sum.inl_ne_inr
  -- a Möbius map from a holomorphic diffeomorphism
  have key : ∀ μ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞,
      (∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) μ x).comp (jStdMap x) =
        (jStdMap (μ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) μ x)) →
      ∃ e : p1Conf3, ∀ y, p1Mob e y = μ y := fun μ hol => by
    let Φ : HolAutS2 := ⟨μ, μ.symm, μ.contMDiff, μ.symm.contMDiff, μ.symm_apply_apply,
      μ.apply_symm_apply, fun y v => (congrArg (fun L : E2 →L[ℝ] E2 => L v) (hol y)).symm⟩
    exact ⟨p1nf4TrOf Φ, fun y => p1nf4_mob_trOf Φ y⟩
  obtain ⟨e, he⟩ := key (p1off2RestrL G' hL) (p1off2RestrL_holo G' hL G.holo)
  obtain ⟨f, hf⟩ := key (p1crsRestrR G' hR) (p1crsRestrR_holo G' hR G.holo)
  have sL : ∀ y, G' (Sum.inl y) = Sum.inl (p1Mob e y) := fun y => by
    rw [he]; exact p1off2RestrL_spec G' hL y
  have sR : ∀ y, G' (Sum.inr y) = Sum.inr (p1Mob f y) := fun y => by
    rw [hf]; exact p1crs_g_inr G' hR y
  refine ⟨e, f, Sum.inl_injective ((sL _).symm.trans hL),
    Sum.inr_injective ((sR _).symm.trans hnode),
    fun i => Sum.inr_injective ((sR _).symm.trans (hm i)), fun y => ?_, fun y => ?_⟩
  · rw [← sL]; exact (hG _).symm
  · rw [← sR]; exact (hG _).symm

end Iso

/-! ## 2. Tools -/

lemma p1tc1_inv_U (c w : ℂ) : p1ng1Inv c (p1ttU w) = nodeU_chart.symm (c * w) := by
  by_cases hw : w = 0
  · rw [hw, p1ttU_zero, p1ng1_inv_neg, mul_zero, nodeSa_chi_symm_zero]
  · rw [p1ttU_of hw, p1ng1_inv_of _ (nodeSa_chi_symm_ne _)
      (by rw [nodeSa_chi_chi_symm]; exact one_div_ne_zero hw), nodeSa_chi_chi_symm]
    congr 1; field_simp

/-- Distinct marks on the ghost sphere, off the node, are admissible. -/
theorem p1tc1_adm {w : Fin 3 → ℂ} (hw : Injective w) :
    P1NMarkAdm fun i => (Sum.inr (p1ttU (w i)) : S22) := by
  have hj : Injective fun i => (Sum.inr (p1ttU (w i)) : S22) :=
    Sum.inr_injective.comp (p1ttU_injective.comp hw)
  refine P1NMarkAdm.of_ghost_two hj (fun i p hp => ?_) (i := 0) (j := 1) rfl rfl
    (fun h => absurd (hw (p1ttU_injective h)) (by decide)) (p1ttU_ne _) (p1ttU_ne _)
  obtain rfl : p = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hp
  intro h
  rcases Sym2.mem_iff.1 h with h | h
  · exact absurd h (by simp)
  · exact p1ttU_ne _ (Sum.inr_injective h)

lemma p1tc1_inj_of {n : ℕ} {z : Fin n → S22} (hz : Injective z) (lab : Fin 3 ↪ Fin n)
    {w : Fin 3 → ℂ} (h : ∀ i, z (lab i) = Sum.inr (p1ttU (w i))) : Injective w := fun i j e =>
  lab.injective (hz (by rw [h, h, e]))

/-- The normal form of an object on two spheres with some marked points forgotten. -/
theorem p1tc1_nf_two {β : ℝ → ℝ} {c : p1Conf3} {a : ℂ} {v : twoSpheres.S → S2} {w : Fin 3 → ℂ}
    {d : ℝ} {n : ℕ} {z : Fin n → S22} {hz : P1NMarkAdm z} {u : twoSpheres.S → S2}
    {hr : P1NReg0 d u} {har : P1NArea0 u} (lab : Fin 3 ↪ Fin n) (ha : a = 0)
    (h : ∀ i, z (lab i) = Sum.inr (p1ttU (w i))) (hu : ∀ y, u y = p1Mob c (v y)) (hs) :
    P1tcNF β c a v w ((p1NObjM d u z hz hr har).forgetMarked lab hs) := by
  refine ⟨fun _ => ⟨p1tc1_adm (p1tc1_inj_of hz.inj lab h), ⟨Diffeomorph.refl _ _ _, ?_, ?_, ?_⟩,
    fun y => hu y⟩, fun h' => absurd ha h'⟩
  · exact (NodalSurface.Iso.refl (p1NDomM z hz)).holo
  · exact fun i => (h i).symm
  · exact (NodalSurface.Iso.refl (p1NDomM z hz)).nodes

/-! ## 3. The objects at `D₁₂₃` -/

section T

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {l κ : ℂ} (h : P1TripLam l κ) {c : p1Conf3} {r : ℝ}
  (hR : P1NFRad hA δ h0 hmono hD c r) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)

lemma p1tcMT_U (hl : l ≠ 0) (hκ : κ ≠ 0) : p1ttU (p1tcMT l κ 0) = nodeU_chart.symm l ∧
    p1ttU (p1tcMT l κ 1) = -pt 2 ∧ p1ttU (p1tcMT l κ 2) = nodeU_chart.symm (l * κ) := by
  refine ⟨?_, p1ttU_zero, ?_⟩
  · change p1ttU (1 / l) = _
    rw [p1ttU_of (one_div_ne_zero hl), one_div_one_div]
  · change p1ttU (1 / (l * κ)) = _
    rw [p1ttU_of (one_div_ne_zero (mul_ne_zero hl hκ)), one_div_one_div]

/-- **The normal form of the objects at `D₁₂₃`.** -/
theorem p1tc1_nf_T : P1tcNF β c x.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x.1.2)) (p1tcMT l κ)
    (p1TripObjF h hR x) := by
  have hl := p1tco_lam_ne_zero h
  obtain ⟨m0, m1, m2⟩ := p1tcMT_U hl h.1
  by_cases ha : x.1.1 = 0
  · have key : ∀ (α : StableMap omS2 5 3 (δ 0)),
        α = p1toObj0 h (δ 0) (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2))
          (hR.zero x.1.2 (p1to_lt x)).1 (hR.zero x.1.2 (p1to_lt x)).2 →
        ∀ hs, P1tcNF β c x.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x.1.2)) (p1tcMT l κ)
          (α.forgetMarked p1TripLab hs) := by
      rintro _ rfl hs
      refine p1tc1_nf_two p1TripLab ha (fun i => ?_) (fun y => rfl) hs
      fin_cases i
      · exact congrArg Sum.inr m0.symm
      · exact congrArg Sum.inr m1.symm
      · exact congrArg Sum.inr m2.symm
    exact key _ (p1TripObj_of_zero h hR x ha) (p1TripObj_forget_stable h hR x)
  · have hs := p1to_half x
    have key : ∀ (α : StableMap omS2 5 3 (δ 0)),
        α = p1toObjSa h ha hs (δ 0) (p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2))
          ((hR.glu x.1.2 (p1to_lt x)).regSa hβ p1NLoc_affine c ha hs
            (p1ng_small_of p1nf_small ha hs))
          ((hR.glu x.1.2 (p1to_lt x)).areaSa hβ p1NLoc_affine c ha hs
            (p1ng_small_of p1nf_small ha hs)) →
        ∀ hs, P1tcNF β c x.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x.1.2)) (p1tcMT l κ)
          (α.forgetMarked p1TripLab hs) := by
      rintro _ rfl hs'
      refine ⟨fun h' => absurd h' ha, fun _ => ?_⟩
      obtain ⟨q0, q1, q2⟩ := p1ttQ_eq x.1.1 h
      have hQ : (fun i => p1ng1Inv (nodeSa_c x.1.1) (p1ttU (p1tcMT l κ i))) = p1ttQ x.1.1 h := by
        funext i
        fin_cases i
        · exact (congrArg _ m0).trans q0.symm
        · exact (congrArg _ m1).trans q1.symm
        · exact (congrArg _ m2).trans q2.symm
      have main : ∀ Q : Fin 3 → S2, Q = p1ttQ x.1.1 h → ∃ (hQ : Injective Q)
          (f : (p1nmSph Q hQ).Iso (p1TripDomSaF x.1.1 l κ ha hs h)), ∀ y : S2,
          p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2) (f.φ y) =
            p1Mob c (p1NGl β x.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x.1.2)) y) := by
        rintro _ rfl
        refine ⟨p1ttQ_injective ha hs h, p1ttNm ha hs h, fun y => ?_⟩
        have e1 : (p1ttNm ha hs h).φ y = nodeSa_mob (nodeSa_c x.1.1) y :=
          nodeSaMfd_mobC_apply (nodeSa_c_ne_one ha hs) (nodeSa_c_ne_I ha hs) y
        refine (congrArg (p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2)) e1).trans ?_
        change p1Mob c (p1NGl β x.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x.1.2))
          (nodeSa_mobInv (nodeSa_c x.1.1) (nodeSa_mob (nodeSa_c x.1.1) y))) = _
        rw [nodeSa_mobInv_mob (nodeSa_c_ne_one ha hs) (nodeSa_c_ne_I ha hs)]
      exact main _ hQ
    exact key _ (p1TripObj_of_ne h hR x ha) (p1TripObj_forget_stable h hR x)

end T

/-! ## 4. The objects of a corner chart with `a₂ ≠ 0` -/

/-- **The two orders of gluing agree**:
`⊕_{a₂}(⊕_{a₁}(u_A, u_B), u_C)(y/c₁) = ⊕_{a₁}(u_A, ⊕_{a₂}(u_B, u_C))(y)`. -/
theorem p1tc1_gl11 {β : ℝ → ℝ} (hβ : IsCutoff β) (u : chain3.X.S → S2) {a₁ a₂ : ℂ}
    (ha₁ : a₁ ≠ 0) (h₁ : ‖a₁‖ < 1 / 2) (ha₂ : a₂ ≠ 0) (h₂ : ‖a₂‖ < 1 / 2)
    (hB : ∀ y, p1cgCmp u 1 y ≠ -pt 2) (hBC : ∀ y, p1cgGl01 u β a₂ (Sum.inr y) ≠ -pt 2) {y : S2} :
    p1cgGl11 u β a₁ a₂ y = p1NGl β a₁ (p1cgGl01 u β a₂) (p1cgSc a₁ y) := by
  by_cases h : y = -pt 2 ∨ Real.exp (-Real.pi * glLength a₂) ≤ ‖nodeU_chart y‖
  · rw [p1cg11_eq_10 _ hβ h, p1cgGl10_inl]
    refine p1cc_gl_congr β a₁ rfl ?_
    rw [p1cgTheta_Sc, p1cgGl01_inr, gwIso_R_R, p1cg_gl_far hβ a₂ _ h, p1cg_R_eq_flip]
    rfl
  · simp only [not_or, not_le] at h
    obtain ⟨hy, hlt⟩ := h
    have h1 : ‖nodeU_chart y‖ ≤ 1 := (hlt.trans (p1cg_exp_lt_one ha₂ h₂)).le
    have hθ := p1cgTheta_Sc a₁ y
    rw [p1cg11_eq_01 u hβ ha₁ h₁ hy h1 (hB _), p1cg_gl_inner hβ a₁ _ (p1cgSc_ne a₁ hy) ?_
      (hBC _), hθ]
    rw [p1cgSc_chi_apply a₁ hy, norm_mul, nodeSa_norm_c]
    refine le_trans ?_ (p1cg_exp_le' ha₁ h₁)
    calc Real.exp (-2 * Real.pi * (glLength a₁ + 2)) * ‖nodeU_chart y‖
        ≤ Real.exp (-2 * Real.pi * (glLength a₁ + 2)) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ _ := by rw [mul_one]; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

section C

variable {C : NTChart chain3 ntCentre3} (hL : C.L = p1NLoc) {κ : p1Conf3} {r : ℝ}
  (hR : P1coRad C κ r) (q : p1coO C r) (τ : Equiv.Perm (Fin 3))

include hL in
/-- **The normal form of the objects of a corner chart with `a₂ ≠ 0`.** -/
theorem p1tc1_nf_C (h₂ : q.1.1.2 ≠ 0) :
    P1tcNF stdCutoff κ q.1.1.1 (p1NPre p1NLoc (p1tcGs q.1.1.2 (ntocEta C q.1.2)))
      (p1tcMC τ (nodeSa_c q.1.1.2)) (p1CObjF hR isCutoff_stdCutoff q τ) := by
  have hv : p1NPre p1NLoc (p1tcGs q.1.1.2 (ntocEta C q.1.2)) =
      p1cgGl01 (p1ccUx q.1.2) stdCutoff q.1.1.2 := funext fun p => p1tc1_pre_Gs _ _ _ p
  have hu : ntExp ntCentre3 C.L (ntocEta C q.1.2) = p1ccUx q.1.2 := by rw [hL]; rfl
  have hc := nodeSa_c_ne_zero q.1.1.2
  have hI := Complex.I_ne_zero
  by_cases h₁ : q.1.1.1 = 0
  · have key : ∀ (α : StableMap omS2 5 3 (C.δ 0)),
        α = p1CObj01 (hR.adm _ (p1co_lt q)) isCutoff_stdCutoff κ h₂ (p1co_half₂ q) →
        ∀ hs, P1tcNF stdCutoff κ q.1.1.1 (p1NPre p1NLoc (p1tcGs q.1.1.2 (ntocEta C q.1.2)))
          (p1tcMC τ (nodeSa_c q.1.1.2)) (α.forgetMarked (p1cdLab τ) hs) := by
      rintro _ rfl hs
      refine p1tc1_nf_two (p1cdLab τ) h₁ (fun i => ?_) (fun y => ?_) hs
      · rw [p1cdLab_apply, p1tcMC]
        generalize τ i = j
        fin_cases j
        · change Sum.inr (p1cdP _) = (Sum.inr (p1ttU (nodeSa_c q.1.1.2)) : S22)
          rw [p1ttU_of hc]; rfl
        · change Sum.inr (p1cdQ _) = (Sum.inr (p1ttU (-Complex.I * nodeSa_c q.1.1.2)) : S22)
          rw [p1ttU_of (mul_ne_zero (neg_ne_zero.2 hI) hc), p1cdQ]
          congr 2
          rw [div_eq_div_iff hc (mul_ne_zero (neg_ne_zero.2 hI) hc)]
          linear_combination -(nodeSa_c q.1.1.2) * Complex.I_sq
        · change Sum.inr (pt 0) = (Sum.inr (p1ttU 1) : S22)
          rw [p1ttU_one]
      · rw [hv, ← hu]; rfl
    exact key _ (p1CObj_of_01 hR isCutoff_stdCutoff q h₁ h₂)
      (p1CObj_forget hR isCutoff_stdCutoff q τ)
  · have key : ∀ (α : StableMap omS2 5 3 (C.δ 0)),
        α = p1CObj11 (hR.adm _ (p1co_lt q)) isCutoff_stdCutoff κ h₁ (p1co_half₁ q) h₂
          (p1co_half₂ q) →
        ∀ hs, P1tcNF stdCutoff κ q.1.1.1 (p1NPre p1NLoc (p1tcGs q.1.1.2 (ntocEta C q.1.2)))
          (p1tcMC τ (nodeSa_c q.1.1.2)) (α.forgetMarked (p1cdLab τ) hs) := by
      rintro _ rfl hs
      refine ⟨fun h' => absurd h' h₁, fun _ => ?_⟩
      have hc₁ := nodeSa_c_ne_zero q.1.1.1
      have hμ := inv_ne_zero hc₁
      have hSc : ∀ y, p1cgSc q.1.1.1 (p1ttSc hμ y) = y := fun y => by
        by_cases hy : y = -pt 2
        · rw [hy, p1ttSc_neg, p1cgSc_neg]
        · rw [← nodeSa_chi_symm_chi hy, p1ttSc_chi, p1cgSc_chi, mul_inv_cancel_left₀ hc₁]
      have hm : ∀ i, p1ttSc hμ (p1ng1Inv (nodeSa_c q.1.1.1)
          (p1ttU (p1tcMC τ (nodeSa_c q.1.1.2) i))) =
            p1cdW (nodeSa_c q.1.1.1) (nodeSa_c q.1.1.2) (p1cdLab τ i) := fun i => by
        rw [p1tc1_inv_U, p1ttSc_chi, inv_mul_cancel_left₀ hc₁, p1cdW, p1cdLab_apply, p1cdV_lab]
        rfl
      have hinj := (p1cdW_injective (p1cdPar_c h₁ (p1co_half₁ q))
        (p1cdPar_c h₂ (p1co_half₂ q))).comp (p1cdLab τ).injective
      have hQ : Injective fun i => p1ng1Inv (nodeSa_c q.1.1.1)
          (p1ttU (p1tcMC τ (nodeSa_c q.1.1.2) i)) := fun i j e => hinj (by
        have e' := congrArg (p1ttSc hμ) e
        exact (hm i).symm.trans (e'.trans (hm j)))
      let f := p1tdSphIso (hu := hQ) (hv := hinj) (p1ttSc hμ) (p1ttSc_holo hμ) hm
      refine ⟨hQ, ⟨f.φ, f.holo, f.marked, f.nodes⟩, fun y => ?_⟩
      change p1Mob κ (p1cgGl11 (ntExp ntCentre3 C.L (ntocEta C q.1.2)) stdCutoff q.1.1.1 q.1.1.2
        (p1ttSc hμ y)) = _
      rw [hu, hv, p1tc1_gl11 isCutoff_stdCutoff (p1ccUx q.1.2) h₁ (p1co_half₁ q) h₂ (p1co_half₂ q)
        (fun z => p1cc_Ux_ne q.1.2 (by decide) z) (fun z => ?_), hSc]
      rw [← hv]
      intro e
      have h := p1ng1_inr_source (p1tcGs q.1.1.2 (ntocEta C q.1.2)) z
      rw [e, extChartAt_source] at h
      change -pt 2 ∈ (stereographic' 2 (-(pt 2 : S2))).source at h
      rw [stereographic'_source] at h
      exact h rfl
    exact key _ (p1CObj_of_11 hR isCutoff_stdCutoff q h₁ h₂)
      (p1CObj_forget hR isCutoff_stdCutoff q τ)

end C

end GWMemoir
