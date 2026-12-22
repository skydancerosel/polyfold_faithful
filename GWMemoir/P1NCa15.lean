import GWMemoir.P1NCa14
import GWMemoir.P1TCa12

/-!
# Objects near a map with one node and one marked point on the main sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73) and
Lemmas 3.14–3.17, for the charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a nodal map with one node, whose ghost
sphere carries two marked points.

In the coordinates of the node the marked points are `e₀`, `e₁` on the ghost sphere and `e₀` on the
main sphere; the labels are given by an injective map `l : Fin 3 → Fin 3`, the value `2` being the
point of the main sphere.

* `P1ncNF`: the normal form of an object with gluing parameter `a` and map `F` on two spheres;
* **`p1nc1_iso_of_rel`**: maps related by `P1ncRel`, with matching labels, give isomorphic objects;
* **`p1nc1_rel_of_iso`**: over `a = 0` isomorphisms give the two domain maps and the relations;
* **`p1nc1_nf_N`**, **`p1nc1_nf_C`**: the normal forms for the charts with one node, and for the
  corner charts with `a₁ ≠ 0`.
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

/-- The marked points on two spheres, in the coordinates of the node. -/
def p1ncZ : Fin 3 → S22 := ![Sum.inr (pt 0), Sum.inr (pt 1), Sum.inl (pt 0)]

/-- The marked points on the glued sphere. -/
def p1ncQ (a : ℂ) : Fin 3 → S2 :=
  ![p1ng1Inv (nodeSa_c a) (pt 0), p1ng1Inv (nodeSa_c a) (pt 1), pt 0]

/-- The marked points are admissible. -/
lemma p1ncZ_adm {l : Fin 3 → Fin 3} (hl : Surjective l) : P1NMarkAdm fun i => p1ncZ (l i) := by
  have hZ : Injective p1ncZ := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [p1ncZ, pt_injective.eq_iff] at h ⊢
  have hz : Injective fun i => p1ncZ (l i) := hZ.comp (Finite.injective_iff_surjective.2 hl)
  obtain ⟨i, hi⟩ := hl 0
  obtain ⟨j, hj⟩ := hl 1
  have ne : ∀ {i j : Fin 3}, i ≠ j → (pt i : S2) ≠ pt j := fun h e => h (pt_injective e)
  refine P1NMarkAdm.of_ghost_two hz (fun i p hp => ?_) (i := i) (j := j) (a := pt 0) (b := pt 1)
    (by change p1ncZ (l i) = _; rw [hi]; rfl) (by change p1ncZ (l j) = _; rw [hj]; rfl)
    (ne (by decide)) (ne (by decide)) (ne (by decide))
  obtain rfl : p = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hp
  intro h
  change p1ncZ (l i) ∈ _ at h
  generalize l i = k at h
  rcases Sym2.mem_iff.1 h with h | h <;> fin_cases k <;>
    simp [p1ncZ, pt_injective.eq_iff] at h

/-- **The normal form.** -/
def P1ncNF (β : ℝ → ℝ) (κ : p1Conf3) (a : ℂ) (F : twoSpheres.S → S2) (l : Fin 3 → Fin 3) {d : ℝ}
    (α : StableMap omS2 3 3 d) : Prop :=
  (a = 0 → ∃ (hz : P1NMarkAdm fun i => p1ncZ (l i)) (f : (p1NDomM _ hz).Iso α.dom),
    ∀ y : S22, α.u (f.φ y) = p1Mob κ (F y)) ∧
  (a ≠ 0 → ∃ (hQ : Injective fun i => p1ncQ a (l i)) (f : (p1nmSph _ hQ).Iso α.dom),
    ∀ y : S2, α.u (f.φ y) = p1Mob κ (p1NGl β a F y))

lemma P1ncNF.congr {β : ℝ → ℝ} {κ : p1Conf3} {a a' : ℂ} {F F' : twoSpheres.S → S2}
    {l : Fin 3 → Fin 3} {d : ℝ} {α : StableMap omS2 3 3 d} (H : P1ncNF β κ a F l α) (ha : a = a')
    (hF : F = F') : P1ncNF β κ a' F' l α := by
  subst ha hF; exact H

/-- The labels match under the ghost map `f`. -/
def P1ncLab (f : p1Conf3) (l l' : Fin 3 → Fin 3) : Prop :=
  ∀ i, (l' i = 2 ∧ l i = 2) ∨
    (l' i ≠ 2 ∧ l i ≠ 2 ∧ p1Mob f (pt (l' i)) = pt (l i))

section Iso

variable {β : ℝ → ℝ} {κ κ' : p1Conf3} {a a' : ℂ} {F F' : twoSpheres.S → S2} {l l' : Fin 3 → Fin 3}
  {d : ℝ} {α α' : StableMap omS2 3 3 d}

lemma p1ncZ_ghost {j : Fin 3} (hj : j ≠ 2) : p1ncZ j = Sum.inr (pt j) := by
  fin_cases j
  · rfl
  · rfl
  · exact absurd rfl hj

lemma p1ncQ_ghost (a : ℂ) {j : Fin 3} (hj : j ≠ 2) :
    p1ncQ a j = p1ng1Inv (nodeSa_c a) (pt j) := by
  fin_cases j
  · rfl
  · rfl
  · exact absurd rfl hj

/-- **The relations give an isomorphism**, `D_B` on the first sphere and `D_C` on the second. -/
theorem p1nc1_iso_of_rel (H : P1ncNF β κ a F l α) (H' : P1ncNF β κ' a' F' l' α')
    (ha : a = 0 ↔ a' = 0) {f DB DC : p1Conf3} (hl : P1ncLab f l l')
    (hB0 : p1Mob DB (pt 0) = pt 0) (hC0 : p1Mob DC (pt 0) = p1Mob f (pt 0))
    (hC1 : p1Mob DC (pt 1) = p1Mob f (pt 1))
    (h0 : a = 0 → p1Mob DB (pt 2) = pt 2 ∧ p1Mob DC (pt 2) = pt 2 ∧
      (∀ y, F' (Sum.inl y) = p1ng1Tg κ κ' (F (Sum.inl (p1Mob DB y)))) ∧
      ∀ y, F' (Sum.inr y) = p1ng1Tg κ κ' (F (Sum.inr (p1Mob DC y))))
    (h1 : a ≠ 0 → (∀ y, p1NGl β a' F' y = p1ng1Tg κ κ' (p1NGl β a F (p1Mob DB y))) ∧
      ∀ y, p1Mob DB (p1ng1Inv (nodeSa_c a') y) = p1ng1Inv (nodeSa_c a) (p1Mob DC y)) :
    Nonempty (α.Iso α') := by
  have hg : ∀ p, p1Mob κ' (p1ng1Tg κ κ' p) = p1Mob κ p := fun p => p1Mob_p1MobInv κ' _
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
    · exact ((congrArg (p1Mob κ') (r1 y)).trans (hg _)).symm
    · exact ((congrArg (p1Mob κ') (r2 y)).trans (hg _)).symm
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
    exact ((congrArg (p1Mob κ') (r1 y)).trans (hg _)).symm

/-- **Over `a = 0` an isomorphism gives the domain maps and the relations.** -/
theorem p1nc1_rel_of_iso (hls' : Surjective l') (H : P1ncNF β κ a F l α)
    (H' : P1ncNF β κ' a' F' l' α') (ha : a = 0) (g : α.Iso α') :
    a' = 0 ∧ ∃ e f : p1Conf3, p1Mob e (pt 2) = pt 2 ∧ p1Mob f (pt 2) = pt 2 ∧
      p1Mob e (pt 0) = pt 0 ∧ P1ncLab f l l' ∧
      (∀ y, F' (Sum.inl y) = p1ng1Tg κ κ' (F (Sum.inl (p1Mob e y)))) ∧
      ∀ y, F' (Sum.inr y) = p1ng1Tg κ κ' (F (Sum.inr (p1Mob f y))) := by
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
  have hK : ∀ y : S22, p1Mob κ (F (K.φ y)) = p1Mob κ' (F' y) := fun y =>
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
  have hg : ∀ {p q : S2}, p1Mob κ' q = p1Mob κ p → q = p1ng1Tg κ κ' p := fun {p q} h => by
    rw [p1ng1Tg, ← h, p1MobInv_p1Mob]
  refine ⟨e, f, Sum.inl_injective ((sL _).symm.trans hL),
    Sum.inr_injective ((sR _).symm.trans hnode), ?_,
    fun i => (hlab i).imp (fun h => ⟨h.1, h.2.1⟩) id, fun y => hg ?_, fun y => hg ?_⟩
  · obtain ⟨i, hi⟩ := hls' 2
    rcases hlab i with h | h
    · exact h.2.2
    · exact absurd hi h.1
  · rw [← sL]; exact (hK _).symm
  · rw [← sR]; exact (hK _).symm

end Iso

/-- The marked points of a ghost map with matching labels: the identity or the exchange. -/
theorem P1ncLab.cases {f : p1Conf3} {l l' : Fin 3 → Fin 3} (H : P1ncLab f l l')
    (hl' : Surjective l') : (p1Mob f (pt 0) = pt 0 ∧ p1Mob f (pt 1) = pt 1) ∨
      (p1Mob f (pt 0) = pt 1 ∧ p1Mob f (pt 1) = pt 0) := by
  have key : ∀ j : Fin 3, j ≠ 2 → p1Mob f (pt j) = pt 0 ∨ p1Mob f (pt j) = pt 1 := fun j hj => by
    obtain ⟨i, rfl⟩ := hl' j
    rcases H i with h | ⟨-, h1, h2⟩
    · exact absurd h.1 hj
    · rw [h2]
      generalize l i = k at h1 ⊢
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl h1
  have hne : p1Mob f (pt 0) ≠ p1Mob f (pt 1) := fun h =>
    absurd (pt_injective (p1Mob_injective f h)) (by decide)
  rcases key 0 (by decide) with h0 | h0 <;> rcases key 1 (by decide) with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · exact absurd (h0.trans h1.symm) hne

/-! ## 2. The charts with one node -/

/-- The labels of the charts with one node. -/
def p1ncLN : Fin 3 → Fin 3 → Fin 3 := ![![0, 1, 2], ![0, 2, 1], ![2, 0, 1]]

lemma p1ncLN_surj (s : Fin 3) : Surjective (p1ncLN s) := by revert s; decide

lemma p1ncLN_lab (s i : Fin 3) : p1ncZ (p1ncLN s i) = markedTwo (p1NLab s i) := by
  fin_cases s <;> fin_cases i <;> rfl

section N

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (s : Fin 3) {c : p1Conf3} {r : ℝ} (h : P1NFRad hA δ h0 hmono hD c r)
  (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)

/-- **The normal form for the charts with one node.** -/
theorem p1nc1_nf_N : P1ncNF β c x.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x.1.2)) (p1ncLN s)
    (p1nfObj s h x) := by
  by_cases ha : x.1.1 = 0
  · refine ⟨fun _ => ?_, fun h' => absurd ha h'⟩
    rw [p1nfObj_of_zero s h x ha]
    have hz := p1ncZ_adm (p1ncLN_surj s)
    refine ⟨hz, ⟨Diffeomorph.refl _ _ _, ?_, ?_, ?_⟩, fun y => rfl⟩
    · exact (NodalSurface.Iso.refl (p1NDomM _ hz)).holo
    · exact fun i => p1ncLN_lab s i
    · exact (NodalSurface.Iso.refl (p1NDomM _ hz)).nodes
  · refine ⟨fun h' => absurd h' ha, fun _ => ?_⟩
    rw [p1nfObj_of_ne s h x ha]
    have hs := saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).1
    have hc1 := nodeSa_c_ne_one ha hs
    have hcI := nodeSa_c_ne_I ha hs
    set b := nodeSa_c x.1.1 with hb
    have hm : ∀ i, nodeSaMfd_mobC hc1 hcI (p1ncQ x.1.1 (p1ncLN s i)) =
        (p1NDomSa s x.1.1 ha hs).marked i := fun i => by
      obtain ⟨p1, p2⟩ := p1cc_V_eq (c := b)
      have hlt : ‖b‖ < 1 / 4 := nodeSa_norm_c_lt ha hs
      have hbm : b ≠ -1 := fun e => by rw [e, norm_neg, norm_one] at hlt; norm_num at hlt
      have hbi : -Complex.I * b ≠ Complex.I := fun e =>
        hbm (mul_left_cancel₀ Complex.I_ne_zero (by linear_combination -e))
      have hM : ∀ z : ℂ, z ≠ Complex.I →
          nodeSa_mob b (nodeU_chart.symm z) = nodeU_chart.symm (nodeSa_M b z) := fun z hz => by
        rw [nodeSa_mob_of (nodeSa_chi_symm_ne _) (fun e => hz (by
          rw [← nodeSa_chi_chi_symm z, e, nodeU_chart_pt1])), nodeSa_chi_chi_symm]
      have hZ : ∀ j : Fin 3, nodeSa_mob b (p1ncQ x.1.1 j) =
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
      change _ = nodeSa_marked x.1.1 (p1NLab s i)
      fin_cases s <;> fin_cases i <;> rfl
    have hQ : Injective fun i => p1ncQ x.1.1 (p1ncLN s i) := fun i j e =>
      (p1NDomSa s x.1.1 ha hs).marked.injective (by rw [← hm, ← hm]; exact congrArg _ e)
    let f := p1tdSphIso (hu := hQ) (hv := (p1NDomSa s x.1.1 ha hs).marked.injective)
      (nodeSaMfd_mobC hc1 hcI) (nodeSaMfd_mobC_holo _ _) hm
    refine ⟨hQ, ⟨f.φ, f.holo, f.marked, f.nodes⟩, fun y => ?_⟩
    change p1NMapSa p1NLoc c β x.1.1 (p1NEta hA δ h0 hmono hD x.1.2) (nodeSaMfd_mobC hc1 hcI y) = _
    rw [nodeSaMfd_mobC_apply]
    change p1Mob c (p1NGl β x.1.1 _ (nodeSa_mobInv b (nodeSa_mob b y))) = _
    rw [nodeSa_mobInv_mob hc1 hcI]

end N

/-! ## 3. The corner charts with `a₁ ≠ 0` -/

section C

variable {C : NTChart chain3 ntCentre3} (hL : C.L = p1NLoc) {κ : p1Conf3} {r : ℝ}
  (hR : P1coRad C κ r) (q : p1coO C r) (τ : Equiv.Perm (Fin 3))

include hL in
/-- **The normal form of the objects of a corner chart with `a₁ ≠ 0`.** -/
theorem p1nc1_nf_C (h₁ : q.1.1.1 ≠ 0) :
    P1ncNF stdCutoff κ q.1.1.2 (P1ncPair (p1nc1V q.1.1.1 q.1.2) (p1nc1U q.1.2)
      (nodeSa_c q.1.1.1)) τ (p1CObjF hR isCutoff_stdCutoff q τ) := by
  rw [p1nc1_pair_eq]
  have hu : ntExp ntCentre3 C.L (ntocEta C q.1.2) = p1ccUx q.1.2 := by rw [hL]; rfl
  by_cases h₂ : q.1.1.2 = 0
  · refine ⟨fun _ => ?_, fun h' => absurd h₂ h'⟩
    have key : ∀ (α : StableMap omS2 5 3 (C.δ 0)),
        α = p1CObj10 (hR.adm _ (p1co_lt q)) isCutoff_stdCutoff κ h₁ (p1co_half₁ q) →
        ∀ hs, ∃ (hz : P1NMarkAdm fun i => p1ncZ (τ i)) (f : (p1NDomM _ hz).Iso
          (α.forgetMarked (p1cdLab τ) hs).dom), ∀ y : S22,
          (α.forgetMarked (p1cdLab τ) hs).u (f.φ y) =
            p1Mob κ (p1cgGl10 (p1ccUx q.1.2) stdCutoff q.1.1.1 y) := by
      rintro _ rfl hs
      have hm : ∀ i, p1ncZ (τ i) = p1cdZ10 (nodeSa_c q.1.1.1) (p1cdLab τ i) := fun i => by
        rw [p1cdLab_apply]
        generalize τ i = j
        fin_cases j <;> rfl
      have hz := p1ncZ_adm τ.surjective
      refine ⟨hz, ⟨Diffeomorph.refl _ _ _, ?_, ?_, ?_⟩, fun y => ?_⟩
      · exact (NodalSurface.Iso.refl (p1NDomM _ hz)).holo
      · exact hm
      · exact (NodalSurface.Iso.refl (p1NDomM _ hz)).nodes
      · rw [← hu]; rfl
    exact key _ (p1CObj_of_10 hR isCutoff_stdCutoff q h₁ h₂)
      (p1CObj_forget hR isCutoff_stdCutoff q τ)
  · refine ⟨fun h' => absurd h' h₂, fun _ => ?_⟩
    have key : ∀ (α : StableMap omS2 5 3 (C.δ 0)),
        α = p1CObj11 (hR.adm _ (p1co_lt q)) isCutoff_stdCutoff κ h₁ (p1co_half₁ q) h₂
          (p1co_half₂ q) →
        ∀ hs, ∃ (hQ : Injective fun i => p1ncQ q.1.1.2 (τ i)) (f : (p1nmSph _ hQ).Iso
          (α.forgetMarked (p1cdLab τ) hs).dom), ∀ y : S2,
          (α.forgetMarked (p1cdLab τ) hs).u (f.φ y) =
            p1Mob κ (p1NGl stdCutoff q.1.1.2 (p1cgGl10 (p1ccUx q.1.2) stdCutoff q.1.1.1) y) := by
      rintro _ rfl hs
      have hm : ∀ i, p1ncQ q.1.1.2 (τ i) =
          p1cdW (nodeSa_c q.1.1.1) (nodeSa_c q.1.1.2) (p1cdLab τ i) := fun i => by
        rw [p1cdLab_apply, p1cdW, p1cdV_lab]
        obtain ⟨p1, p2⟩ := p1cc_V_eq (c := nodeSa_c q.1.1.2)
        generalize τ i = j
        fin_cases j
        · exact p1.symm
        · exact p2.symm
        · exact nodeSa_chi_symm_one.symm
      have hinj := (p1cdW_injective (p1cdPar_c h₁ (p1co_half₁ q))
        (p1cdPar_c h₂ (p1co_half₂ q))).comp (p1cdLab τ).injective
      have hQ : Injective fun i => p1ncQ q.1.1.2 (τ i) := fun i j e =>
        hinj ((hm i).symm.trans (Eq.trans e (hm j)))
      refine ⟨hQ, ⟨Diffeomorph.refl _ _ _, ?_, hm, ?_⟩, fun y => ?_⟩
      · exact (NodalSurface.Iso.refl (p1nmSph _ hQ)).holo
      · exact (NodalSurface.Iso.refl (p1nmSph _ hQ)).nodes
      · rw [← hu]; rfl
    exact key _ (p1CObj_of_11 hR isCutoff_stdCutoff q h₁ h₂)
      (p1CObj_forget hR isCutoff_stdCutoff q τ)

end C

end GWMemoir
