import GWMemoir.P1Hk3
import GWMemoir.P1Hf5
import GWMemoir.P1NCa15
import GWMemoir.P1Zf8

/-!
# The charts at twisted nodal centres: isomorphisms and the local comparison

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and
Proposition 3.12.

* **`P1hkNF F E a l α`**: the stable map `α` is, up to isomorphism, the map `F` on two spheres with
  one node for `a = 0`, and the map `E` on the glued sphere for `a ≠ 0`, with the three marked
  points at the positions `l`.  No target normalization enters.
* **`p1hk4_iso_of_rel`**, **`p1hk4_rel_of_iso`**: isomorphisms and relations of the maps by Möbius
  maps of the domain;
* **`p1hk4_nf_N`**: the objects of the charts at twisted nodal centres in normal form;
* `p1hk4_smoothOn`: sc-smooth maps between sc-smooth retracts;
* **`p1hk4_locAt`**: two charts on retracts, with sc-smooth lifts of the isomorphisms in both
  directions, are locally comparable (`P1zfLocAt`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The normal form -/

/-- **The normal form**: `α` is the map `F` on the two spheres for `a = 0`, and the map `E` on the
glued sphere for `a ≠ 0`, with the marked points `l`. -/
def P1hkNF (F : twoSpheres.S → S2) (E : S2 → S2) (a : ℂ) (l : Fin 3 → Fin 3) {d : ℝ}
    (α : StableMap omS2 3 3 d) : Prop :=
  (a = 0 → ∃ (hz : P1NMarkAdm fun i => p1ncZ (l i)) (f : (p1NDomM _ hz).Iso α.dom),
    ∀ y : S22, α.u (f.φ y) = F y) ∧
  (a ≠ 0 → ∃ (hQ : Injective fun i => p1ncQ a (l i)) (f : (p1nmSph _ hQ).Iso α.dom),
    ∀ y : S2, α.u (f.φ y) = E y)

section Iso

variable {a a' : ℂ} {F F' : twoSpheres.S → S2} {E E' : S2 → S2} {l l' : Fin 3 → Fin 3}
  {d : ℝ} {α α' : StableMap omS2 3 3 d}

/-- **The relations give an isomorphism**, `D_B` on the first sphere and `D_C` on the second. -/
theorem p1hk4_iso_of_rel (H : P1hkNF F E a l α) (H' : P1hkNF F' E' a' l' α')
    (ha : a = 0 ↔ a' = 0) {f DB DC : p1Conf3} (hl : P1ncLab f l l')
    (hB0 : p1Mob DB (pt 0) = pt 0) (hC0 : p1Mob DC (pt 0) = p1Mob f (pt 0))
    (hC1 : p1Mob DC (pt 1) = p1Mob f (pt 1))
    (h0 : a = 0 → p1Mob DB (pt 2) = pt 2 ∧ p1Mob DC (pt 2) = pt 2 ∧
      (∀ y, F' (Sum.inl y) = F (Sum.inl (p1Mob DB y))) ∧
      ∀ y, F' (Sum.inr y) = F (Sum.inr (p1Mob DC y)))
    (h1 : a ≠ 0 → (∀ y, E' y = E (p1Mob DB y)) ∧
      ∀ y, p1Mob DB (p1ng1Inv (nodeSa_c a') y) = p1ng1Inv (nodeSa_c a) (p1Mob DC y)) :
    Nonempty (α.Iso α') := by
  have hCi : ∀ j : Fin 3, j ≠ 2 → p1Mob DC (pt j) = p1Mob f (pt j) := fun j hj => by
    fin_cases j
    · exact hC0
    · exact hC1
    · exact absurd rfl hj
  suffices h : Nonempty (α'.Iso α) by obtain ⟨g⟩ := h; exact ⟨g.symm⟩
  by_cases h : a = 0
  · obtain ⟨hz, G, hG⟩ := H.1 h
    obtain ⟨hz', G', hG'⟩ := H'.1 (ha.1 h)
    obtain ⟨he, hf, r1, r2⟩ := h0 h
    let M := p1ccIsoTwo hz hz' he hf (Function.Embedding.refl (Fin 3)) fun i => by
      change Sum.map (p1Mob DB) (p1Mob DC) (p1ncZ (l' i)) = p1ncZ (l i)
      rcases hl i with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
      · rw [e1, e2]; exact congrArg Sum.inl hB0
      · rw [p1ncZ_ghost e1, p1ncZ_ghost e2]
        exact congrArg Sum.inr ((hCi _ e1).trans e3)
    let M' : (p1NDomM _ hz').Iso (p1NDomM _ hz) := ⟨M.φ, M.holo, M.marked, M.nodes⟩
    refine ⟨⟨G'.symm.trans (M'.trans G), fun x => ?_⟩⟩
    obtain ⟨y, rfl⟩ : ∃ y : S22, G'.φ y = x := ⟨G'.φ.symm x, G'.φ.apply_symm_apply x⟩
    refine (congrArg (fun z => α.u (G.φ (M.φ z))) (G'.φ.symm_apply_apply y)).trans ?_
    refine (hG _).trans (Eq.trans ?_ (hG' y).symm)
    rcases y with y | y
    · exact (r1 y).symm
    · exact (r2 y).symm
  · obtain ⟨hz, G, hG⟩ := H.2 h
    obtain ⟨hz', G', hG'⟩ := H'.2 fun h' => h (ha.2 h')
    obtain ⟨r1, r2⟩ := h1 h
    let M := p1tdSphIso (hu := hz') (hv := hz) (p1MAutDiffeo (p1MobAut DB)) (p1tt_mob_holo DB)
      fun i => by
        change p1Mob DB (p1ncQ a' (l' i)) = p1ncQ a (l i)
        rcases hl i with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
        · rw [e1, e2]; exact hB0
        · rw [p1ncQ_ghost _ e1, p1ncQ_ghost _ e2, r2, hCi _ e1, e3]
    refine ⟨⟨G'.symm.trans (M.trans G), fun x => ?_⟩⟩
    obtain ⟨y, rfl⟩ : ∃ y : S2, G'.φ y = x := ⟨G'.φ.symm x, G'.φ.apply_symm_apply x⟩
    refine (congrArg (fun z => α.u (G.φ (M.φ z))) (G'.φ.symm_apply_apply y)).trans ?_
    refine (hG _).trans (Eq.trans ?_ (hG' y).symm)
    exact (r1 y).symm

/-- **Over `a = 0` an isomorphism gives the domain maps and the relations.** -/
theorem p1hk4_rel_of_iso (hls' : Surjective l') (H : P1hkNF F E a l α)
    (H' : P1hkNF F' E' a' l' α') (ha : a = 0) (g : α.Iso α') :
    a' = 0 ∧ ∃ e f : p1Conf3, p1Mob e (pt 2) = pt 2 ∧ p1Mob f (pt 2) = pt 2 ∧
      p1Mob e (pt 0) = pt 0 ∧ P1ncLab f l l' ∧
      (∀ y, F' (Sum.inl y) = F (Sum.inl (p1Mob e y))) ∧
      ∀ y, F' (Sum.inr y) = F (Sum.inr (p1Mob f y)) := by
  obtain ⟨hz, G, hG⟩ := H.1 ha
  have ha' : a' = 0 := by
    by_contra h
    obtain ⟨hz', G', -⟩ := H'.2 h
    have hn := p1cd_nodes_ncard (G.trans (g.φ.trans G'.symm))
    have h1 : (p1NDomM _ hz).nodes.ncard = 1 := Set.ncard_singleton _
    have h2 : (p1nmSph _ hz').nodes.ncard = 0 := Set.ncard_empty _
    rw [h1, h2] at hn
    exact absurd hn one_ne_zero
  refine ⟨ha', ?_⟩
  obtain ⟨hz', G', hG'⟩ := H'.1 ha'
  let K : (p1NDomM _ hz').Iso (p1NDomM _ hz) := G'.trans (g.φ.symm.trans G.symm)
  have hK : ∀ y : S22, F (K.φ y) = F' y := fun y =>
    (hG _).symm.trans (((congrArg α.u (G.φ.apply_symm_apply _)).trans
      (g.symm.comm (G'.φ y))).trans (hG' y))
  let K' : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S22 S22 ∞ := K.φ
  have hm : ∀ i, K' (p1ncZ (l' i)) = p1ncZ (l i) := K.marked
  have hpair : s(K' (Sum.inl (pt 2)), K' (Sum.inr (pt 2))) =
      s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := by
    have hmem : s(K' (Sum.inl (pt 2)), K' (Sum.inr (pt 2))) ∈ (p1NDomM _ hz).nodes := by
      rw [← K.nodes]; exact ⟨_, rfl, rfl⟩
    exact hmem
  -- the spheres are not exchanged: two marked points lie on the ghost sphere
  have hside : ∃ y z : S2, K' (Sum.inr y) = Sum.inr z := by
    by_contra hno
    push Not at hno
    obtain ⟨i, hi⟩ := hls' 0
    obtain ⟨j, hj⟩ := hls' 1
    have key : ∀ i, l' i ≠ 2 → l i = 2 := fun i h' => by
      by_contra h
      have h3 := hm i
      rw [p1ncZ_ghost h', p1ncZ_ghost h] at h3
      exact hno _ _ h3
    have h3 := (key i (by rw [hi]; decide)).trans (key j (by rw [hj]; decide)).symm
    have h4 := (hz.inj (a₁ := i) (a₂ := j) (congrArg p1ncZ h3))
    rw [h4, hj] at hi
    exact absurd hi (by decide)
  obtain ⟨y₀, z₀, hR⟩ := hside
  have hnode : K' (Sum.inr (pt 2)) = Sum.inr (pt 2) := p1crs_node_inr K' hR K.nodes
  have hL : K' (Sum.inl (pt 2)) = Sum.inl (pt 2) := by
    rcases Sym2.eq_iff.1 hpair with e | e
    · exact e.1
    · exact absurd (e.2.symm.trans hnode) Sum.inl_ne_inr
  have key : ∀ μ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞,
      (∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) μ x).comp (jStdMap x) =
        (jStdMap (μ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) μ x)) →
      ∃ e : p1Conf3, ∀ y, p1Mob e y = μ y := fun μ hol => by
    let Φ : HolAutS2 := ⟨μ, μ.symm, μ.contMDiff, μ.symm.contMDiff, μ.symm_apply_apply,
      μ.apply_symm_apply, fun y v => (congrArg (fun L : E2 →L[ℝ] E2 => L v) (hol y)).symm⟩
    exact ⟨p1nf4TrOf Φ, fun y => p1nf4_mob_trOf Φ y⟩
  obtain ⟨e, he⟩ := key (p1off2RestrL K' hL) (p1off2RestrL_holo K' hL K.holo)
  obtain ⟨f, hf⟩ := key (p1crsRestrR K' hR) (p1crsRestrR_holo K' hR K.holo)
  have sL : ∀ y, K' (Sum.inl y) = Sum.inl (p1Mob e y) := fun y => by
    rw [he]; exact p1off2RestrL_spec K' hL y
  have sR : ∀ y, K' (Sum.inr y) = Sum.inr (p1Mob f y) := fun y => by
    rw [hf]; exact p1crs_g_inr K' hR y
  have hlab : ∀ i, (l' i = 2 ∧ l i = 2 ∧ p1Mob e (pt 0) = pt 0) ∨
      (l' i ≠ 2 ∧ l i ≠ 2 ∧ p1Mob f (pt (l' i)) = pt (l i)) := fun i => by
    have h := hm i
    by_cases h' : l' i = 2
    · have e1 : p1ncZ (l' i) = Sum.inl (pt 0) := by rw [h']; rfl
      rw [e1, sL] at h
      by_cases h2 : l i = 2
      · have e2 : p1ncZ (l i) = Sum.inl (pt 0) := by rw [h2]; rfl
        rw [e2] at h
        exact Or.inl ⟨h', h2, Sum.inl_injective h⟩
      · rw [p1ncZ_ghost h2] at h; exact absurd h Sum.inl_ne_inr
    · rw [p1ncZ_ghost h', sR] at h
      by_cases h2 : l i = 2
      · have e2 : p1ncZ (l i) = Sum.inl (pt 0) := by rw [h2]; rfl
        rw [e2] at h; exact absurd h Sum.inr_ne_inl
      · rw [p1ncZ_ghost h2] at h
        exact Or.inr ⟨h', h2, Sum.inr_injective h⟩
  refine ⟨e, f, Sum.inl_injective ((sL _).symm.trans hL),
    Sum.inr_injective ((sR _).symm.trans hnode), ?_,
    fun i => (hlab i).imp (fun h => ⟨h.1, h.2.1⟩) id, fun y => ?_, fun y => ?_⟩
  · obtain ⟨i, hi⟩ := hls' 2
    rcases hlab i with h | h
    · exact h.2.2
    · exact absurd hi h.1
  · rw [← sL]; exact (hK _).symm
  · rw [← sR]; exact (hK _).symm

end Iso

/-! ## 2. The labels of the charts with one node -/

/-- The labels match only for equal positions of the marked point on the main sphere, and then the
ghost map fixes `e₀` and `e₁`. -/
theorem p1hk4_lab {s s' : Fin 3} {f : p1Conf3} (H : P1ncLab f (p1ncLN s) (p1ncLN s')) :
    s = s' ∧ p1Mob f (pt 0) = pt 0 ∧ p1Mob f (pt 1) = pt 1 := by
  have h2 : ∀ i, p1ncLN s' i = 2 ↔ p1ncLN s i = 2 := fun i => by
    rcases H i with h | h
    · exact ⟨fun _ => h.2, fun _ => h.1⟩
    · exact ⟨fun e => absurd e h.1, fun e => absurd e h.2.1⟩
  have key : ∀ s s' : Fin 3, (∀ i, p1ncLN s' i = 2 ↔ p1ncLN s i = 2) → s = s' := by decide
  have hs := key s s' h2
  subst hs
  refine ⟨rfl, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := p1ncLN_surj s 0
    rcases H i with h | h
    · rw [hi] at h; exact absurd h.1 (by decide)
    · have := h.2.2; rwa [hi] at this
  · obtain ⟨i, hi⟩ := p1ncLN_surj s 1
    rcases H i with h | h
    · rw [hi] at h; exact absurd h.1 (by decide)
    · have := h.2.2; rwa [hi] at this

/-- **The sphere model of `S_a`** in the coordinates before the normalization. -/
theorem p1hk4_domSa (s : Fin 3) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    ∃ (hQ : Injective fun i => p1ncQ a (p1ncLN s i))
      (f : (p1nmSph _ hQ).Iso (p1NDomSa s a ha0 ha)),
      ∀ y : S2, f.φ y = nodeSa_mob (nodeSa_c a) y := by
  have hc1 := nodeSa_c_ne_one ha0 ha
  have hcI := nodeSa_c_ne_I ha0 ha
  set b := nodeSa_c a with hb
  have hm : ∀ i, nodeSaMfd_mobC hc1 hcI (p1ncQ a (p1ncLN s i)) =
      (p1NDomSa s a ha0 ha).marked i := fun i => by
    obtain ⟨p1, p2⟩ := p1cc_V_eq (c := b)
    have hlt : ‖b‖ < 1 / 4 := nodeSa_norm_c_lt ha0 ha
    have hbm : b ≠ -1 := fun e => by rw [e, norm_neg, norm_one] at hlt; norm_num at hlt
    have hbi : -Complex.I * b ≠ Complex.I := fun e =>
      hbm (mul_left_cancel₀ Complex.I_ne_zero (by linear_combination -e))
    have hM : ∀ z : ℂ, z ≠ Complex.I →
        nodeSa_mob b (nodeU_chart.symm z) = nodeU_chart.symm (nodeSa_M b z) := fun z hz => by
      rw [nodeSa_mob_of (nodeSa_chi_symm_ne _) (fun e => hz (by
        rw [← nodeSa_chi_chi_symm z, e, nodeU_chart_pt1])), nodeSa_chi_chi_symm]
    have hZ : ∀ j : Fin 3, nodeSa_mob b (p1ncQ a j) =
        (![pt 2, nodeU_chart.symm (nodeSa_kappa b), pt 0] : Fin 3 → S2) j := fun j => by
      fin_cases j
      · change nodeSa_mob b (p1ng1Inv b (pt 0)) = pt 2
        rw [← p1, hM _ hcI, nodeSa_M_self hc1, nodeSa_chi_symm_zero]
      · change nodeSa_mob b (p1ng1Inv b (pt 1)) = nodeU_chart.symm (nodeSa_kappa b)
        rw [← p2, hM _ hbi, nodeSa_M_neg_I_mul hc1 hbm]
      · change nodeSa_mob b (pt 0) = pt 0
        rw [← nodeSa_chi_symm_one, hM _ (fun e => by simpa using congrArg Complex.im e),
          nodeSa_M_one hc1]
    rw [nodeSaMfd_mobC_apply, hZ]
    change _ = nodeSa_marked a (p1NLab s i)
    fin_cases s <;> fin_cases i <;> rfl
  have hQ : Injective fun i => p1ncQ a (p1ncLN s i) := fun i j e =>
    (p1NDomSa s a ha0 ha).marked.injective (by rw [← hm, ← hm]; exact congrArg _ e)
  let f := p1tdSphIso (hu := hQ) (hv := (p1NDomSa s a ha0 ha).marked.injective)
    (nodeSaMfd_mobC hc1 hcI) (nodeSaMfd_mobC_holo _ _) hm
  exact ⟨hQ, ⟨f.φ, f.holo, f.marked, f.nodes⟩, fun y => nodeSaMfd_mobC_apply hc1 hcI y⟩

section N

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {D : P1hfDat} (h : P1hfOK hA δ h0 hmono hD D)
  (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D)

/-- **The normal form of the objects of the chart at a twisted nodal centre.** -/
theorem p1hk4_nf_N : P1hkNF (p1hfMap0 D.A (p1NEta hA δ h0 hmono hD x.1.2))
    (p1hfGl D.A β x.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x.1.2))) x.1.1 (p1ncLN D.lab)
    (p1hfObj h x) := by
  by_cases ha : x.1.1 = 0
  · refine ⟨fun _ => ?_, fun h' => absurd ha h'⟩
    rw [p1hfObj_of_zero h x ha]
    have hz := p1ncZ_adm (p1ncLN_surj D.lab)
    refine ⟨hz, ⟨Diffeomorph.refl _ _ _, ?_, ?_, ?_⟩, fun y => rfl⟩
    · exact (NodalSurface.Iso.refl (p1NDomM _ hz)).holo
    · exact fun i => p1ncLN_lab D.lab i
    · exact (NodalSurface.Iso.refl (p1NDomM _ hz)).nodes
  · refine ⟨fun h' => absurd h' ha, fun _ => ?_⟩
    rw [p1hfObj_of_ne h x ha]
    obtain ⟨hQ, f, hf⟩ := p1hk4_domSa D.lab ha (p1hf_a_half x)
    refine ⟨hQ, f, fun y => ?_⟩
    change p1hfMapSa D.A β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2) (f.φ y) = _
    rw [hf]
    change p1hfGl D.A β x.1.1 _ (nodeSa_mobInv _ (nodeSa_mob _ y)) = _
    rw [nodeSa_mobInv_mob (nodeSa_c_ne_one ha (p1hf_a_half x)) (nodeSa_c_ne_I ha (p1hf_a_half x))]

end N

/-! ## 3. Charts on sc-smooth retracts -/

section Retract

variable {W₁ W₂ : ScBanach} {C₁ O₁ : Set (W₁ 0)} {C₂ O₂ : Set (W₂ 0)}
  (hO₁ : IsScRetract W₁ C₁ O₁) (o₁ : O₁) (hO₂ : IsScRetract W₂ C₂ O₂) (o₂ : O₂)

open Classical in
/-- The map between the retracts of a map of the ambient spaces. -/
def p1hk4G (q₀' : ULift.{1} O₂) (F : W₁ 0 → W₂ 0) (q : ULift.{1} O₁) : ULift.{1} O₂ :=
  if hq : F q.down.1 ∈ O₂ then ULift.up ⟨_, hq⟩ else q₀'

lemma p1hk4G_val {q₀' : ULift.{1} O₂} {F : W₁ 0 → W₂ 0} {q : ULift.{1} O₁}
    (hq : F q.down.1 ∈ O₂) : (p1hk4G q₀' F q).down.1 = F q.down.1 := by
  have e : p1hk4G q₀' F q = ULift.up ⟨_, hq⟩ := dif_pos hq
  rw [e]

/-- **The map between the retracts is sc-smooth**, if the map of the ambient spaces is. -/
theorem p1hk4_smoothOn (hC₁ : C₁ = univ) (q₀' : ULift.{1} O₂) {V : Set (W₁ 0)} (hVo : IsOpen V)
    {F : W₁ 0 → W₂ 0} (hF : IsScSmooth V F) (hFO : ∀ x ∈ V, x ∈ O₁ → F x ∈ O₂) :
    (saUPolyR hO₁ o₁).IsScSmoothOn (saUPolyR hO₂ o₂) (p1hk4G q₀' F)
      {q : ULift.{1} O₁ | q.down.1 ∈ V} := by
  subst hC₁
  have hc : Continuous fun q : ULift.{1} O₁ => q.down.1 :=
    continuous_subtype_val.comp continuous_uliftDown
  have hUo : IsOpen {q : ULift.{1} O₁ | q.down.1 ∈ V} := hVo.preimage hc
  have hcont : ContinuousOn (p1hk4G q₀' F) {q : ULift.{1} O₁ | q.down.1 ∈ V} := by
    have hind : Topology.IsInducing (fun z : ULift.{1} O₂ => z.down.1) :=
      Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
    refine hind.continuousOn_iff.2 ?_
    exact ((hF 0).continuousOn_base.comp hc.continuousOn fun q hq => hq).congr fun q hq =>
      p1hk4G_val (hFO _ hq q.down.2)
  refine MPolyfold.IsScSmoothOn.of_exists_charts hUo hcont fun q hq => ?_
  set φ := saURetractChart hO₁ o₁
  set ψ := saURetractChart hO₂ o₂
  have hφ : (saUPolyR hO₁ o₁).IsChart φ := (saUPolyR hO₁ o₁).isChart_of_mem (mem_singleton _)
  have hψ : (saUPolyR hO₂ o₂).IsChart ψ := (saUPolyR hO₂ o₂).isChart_of_mem (mem_singleton _)
  refine ⟨φ, ψ, {q : ULift.{1} O₁ | q.down.1 ∈ V}, hφ, hψ, hUo, hq, fun p hp => ⟨hp, trivial⟩,
    fun _ _ => mem_univ _, ?_⟩
  obtain ⟨R, hR⟩ := hO₁
  have himg : φ '' {q : ULift.{1} O₁ | q.down.1 ∈ V} = O₁ ∩ V := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.down.2, hp⟩
    · rintro ⟨hx, hxV⟩
      exact ⟨ULift.up ⟨x, hx⟩, hxV, rfl⟩
  have hRr : (R.restrict hVo).retract = φ '' {q : ULift.{1} O₁ | q.down.1 ∈ V} := by
    rw [ScRetraction.restrict_retract, hR, himg]
  refine (isScSmoothRetractMap_iff_exists ⟨R.restrict hVo, hRr⟩).2
    ⟨fun _ _ => (p1hk4G q₀' F _).down.2, R.restrict hVo, hRr, ?_⟩
  have hdom := (R.restrict hVo).isScDomain
  have hmem : ∀ x ∈ (R.restrict hVo).U, R.restrict hVo x ∈ O₁ ∩ V := fun x hx => by
    rw [← himg, ← hRr]; exact mem_image_of_mem _ hx
  have h2 := hF.comp hdom (p1nsi_isScDomain hVo) (R.restrict hVo).isScSmooth
    fun x hx => (hmem x hx).2
  refine IsScSmooth.congr hdom (fun x hx => ?_) h2
  obtain ⟨p, hp, hpx⟩ := himg.symm ▸ hmem x hx
  change F (R.restrict hVo x) = (p1hk4G q₀' F (φ.symm (R.restrict hVo x))).down.1
  rw [← hpx, φ.symm_apply_apply (mem_univ p)]
  exact (p1hk4G_val (hFO _ hp p.down.2)).symm

/-- **The local comparison from lifts in both directions.**  Two charts on sc-smooth retracts, each
injective on isomorphism classes, and sc-smooth maps `F`, `G` of the ambient spaces near `q` and
`q'` with isomorphic objects at `x`, `F x` and at `y`, `G y`. -/
theorem p1hk4_locAt {d : ℝ} {ob₁ : ULift.{1} O₁ → StableMap omS2 3 3 d}
    {ob₂ : ULift.{1} O₂ → StableMap omS2 3 3 d} (hC₁ : C₁ = univ) (hC₂ : C₂ = univ)
    (hi₁ : ∀ x x', Nonempty (StableMap.Iso (ob₁ x) (ob₁ x')) → x = x')
    (hi₂ : ∀ x x', Nonempty (StableMap.Iso (ob₂ x) (ob₂ x')) → x = x')
    {q : ULift.{1} O₁} {q' : ULift.{1} O₂}
    {V : Set (W₁ 0)} (hV : IsOpen V) (hq : q.down.1 ∈ V) {F : W₁ 0 → W₂ 0} (hF : IsScSmooth V F)
    (hFq : F q.down.1 = q'.down.1) (hFO : ∀ x ∈ V, x ∈ O₁ → F x ∈ O₂)
    (hFi : ∀ x x', x.down.1 ∈ V → x'.down.1 = F x.down.1 →
      Nonempty (StableMap.Iso (ob₁ x) (ob₂ x')))
    {V' : Set (W₂ 0)} (hV' : IsOpen V') (hq' : q'.down.1 ∈ V') {G : W₂ 0 → W₁ 0}
    (hG : IsScSmooth V' G) (hGO : ∀ x ∈ V', x ∈ O₂ → G x ∈ O₁)
    (hGi : ∀ x x', x.down.1 ∈ V' → x'.down.1 = G x.down.1 →
      Nonempty (StableMap.Iso (ob₂ x) (ob₁ x'))) :
    P1zfLocAt (saUPolyR hO₁ o₁) ob₁ (saUPolyR hO₂ o₂) ob₂ q q' := by
  set τ := p1hk4G (O₁ := O₁) q' F with hτ
  set g := p1hk4G (O₁ := O₂) q G with hg
  set N : Set (ULift.{1} O₁) := {x | x.down.1 ∈ V} with hN
  set N' : Set (ULift.{1} O₂) := {x | x.down.1 ∈ V'} with hN'
  have hτs := p1hk4_smoothOn hO₁ o₁ hO₂ o₂ hC₁ q' hV hF hFO
  have hgs := p1hk4_smoothOn hO₂ o₂ hO₁ o₁ hC₂ q hV' hG hGO
  have hτv : ∀ x ∈ N, (τ x).down.1 = F x.down.1 := fun x hx => p1hk4G_val (hFO _ hx x.down.2)
  have hgv : ∀ x ∈ N', (g x).down.1 = G x.down.1 := fun x hx => p1hk4G_val (hGO _ hx x.down.2)
  have hτi : ∀ x ∈ N, Nonempty (StableMap.Iso (ob₁ x) (ob₂ (τ x))) := fun x hx =>
    hFi x _ hx (hτv x hx)
  have hgi : ∀ x ∈ N', Nonempty (StableMap.Iso (ob₂ x) (ob₁ (g x))) := fun x hx =>
    hGi x _ hx (hgv x hx)
  have hτq : τ q = q' := ULift.ext _ _ (Subtype.ext ((hτv q hq).trans hFq))
  have l1 : ∀ x ∈ N, τ x ∈ N' → g (τ x) = x := fun x hx hx' => by
    obtain ⟨f⟩ := hτi x hx
    obtain ⟨f'⟩ := hgi _ hx'
    exact (hi₁ _ _ ⟨f.trans f'⟩).symm
  have l2 : ∀ y ∈ N', g y ∈ N → τ (g y) = y := fun y hy hy' => by
    obtain ⟨f⟩ := hgi y hy
    obtain ⟨f'⟩ := hτi _ hy'
    exact (hi₂ _ _ ⟨f.trans f'⟩).symm
  have hNo : IsOpen N := hV.preimage (continuous_subtype_val.comp continuous_uliftDown)
  have hNo' : IsOpen N' := hV'.preimage (continuous_subtype_val.comp continuous_uliftDown)
  have oM : IsOpen (N ∩ τ ⁻¹' N') := hτs.continuousOn.isOpen_inter_preimage hNo hNo'
  have oM' : IsOpen (N' ∩ g ⁻¹' N) := hgs.continuousOn.isOpen_inter_preimage hNo' hNo
  have eM : τ '' (N ∩ τ ⁻¹' N') = N' ∩ g ⁻¹' N := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx.2, by rw [mem_preimage, l1 x hx.1 hx.2]; exact hx.1⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨g y, ⟨hy', by rw [mem_preimage, l2 y hy hy']; exact hy⟩, l2 y hy hy'⟩
  refine ⟨N ∩ τ ⁻¹' N', τ, g, oM, ⟨hq, by rw [mem_preimage, hτq]; exact hq'⟩, hτq,
    fun x hx => hτi x hx.1, ?_⟩
  rw [eM]
  exact
    { isScSmoothOn := hτs.mono oM inter_subset_left
      isScSmoothOn_inv := hgs.mono oM' inter_subset_left
      mapsTo := fun x hx => eM ▸ mem_image_of_mem τ hx
      mapsTo_inv := fun y hy => ⟨hy.2, by rw [mem_preimage, l2 y hy.1 hy.2]; exact hy.1⟩
      left_inv := fun x hx => l1 x hx.1 hx.2
      right_inv := fun y hy => l2 y hy.1 hy.2 }

end Retract

end GWMemoir
