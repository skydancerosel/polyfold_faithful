import GWMemoir.P1Hn11

/-!
# The pull-back of forms along the isomorphisms of objects near two nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §3.1 (pp. 63–70) and Theorem 1.12 (p. 9), for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])` at the centres `y ↦ M_{c(y)}(u₀(y))`.

The objects are read on the chain of three spheres, on two spheres and on one sphere, with a
parameter `c` on the domain (`GWMemoir.P1hnOut`).  The forms related by `P1hnCond` are carried to
each other by the pull-back along the isomorphism of the objects:

* **`p1hn12_geo00`**: over `(0, 0)`, with the domain map `D_A ⊔ id ⊔ id`;
* **`p1hn12_geo01`**: over `(0, a₂)`, with `D_A ⊔ D_B`;
* **`p1hn12_geo10`**: over `(a₁, 0)`, with `E ⊔ D_C`;
* **`p1hn12_geo11`**: over `(a₁, a₂)`, with `E`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

lemma p1hn12_PmB {b : ℂ} (hb : b = 0) (U : chain3.X.S → S2) (z : S2) :
    p1bucPm b (p1cgW2 U) (gwIso_R z) = U (NTSph.comp chain3.k 1 z) := by
  rw [p1buc6_Pm0 hb]
  change U (NTSph.comp chain3.k 1 (rotS ntFlip (gwIso_R z))) = _
  rw [← p1cg_R_eq_flip, gwIso_R_R]

lemma p1hn12_PfB {b : ℂ} (hb : b = 0) (W : twoSpheres.S → S2) (Ψ : Form E2 chain3.X) :
    p1byRot (p1bucPf b W (p1byPull1 Ψ)) = p1byCmp 1 Ψ := by
  have e : p1bucPf b W (p1byPull1 Ψ) = p1byRot (p1byCmp 1 Ψ) :=
    funext fun z => p1buc6_far (Or.inl hb)
  rw [e]
  change zwPull gwIso_R (zwPull gwIso_R (p1byCmp 1 Ψ)) = _
  rw [← zwPull_trans]
  exact p1buc15_id (D := gwIso_R.trans gwIso_R) (fun y => gwIso_R_R y) _

lemma p1hn12_Pf0 {b : ℂ} (hb : b = 0) (W : twoSpheres.S → S2) (Ψ : Form E2 twoSpheres) (z : S2) :
    p1bucPf b W Ψ z = Ψ (Sum.inl z) := p1buc6_far (Or.inl hb)

section Geo

variable {d : ℝ} {α α' : StableMap omS2 3 3 d} (huniq : ∀ g g' : α.Iso α', g = g')
  {gA gB gE gC : S2 → HolAutS2} {eA eB eC eE : p1Conf3} {a a' : ℂ × ℂ} {U U' : chain3.X.S → S2}
  {Φ Φ' : Form E2 chain3.X} (Gc : P1hnGcp gA gB gE gC a')
  (H : P1hnCond gA gB gE gC (p1bxMd eA) (p1bxMd eB) (p1bxMd eC) (p1bxMd eE) a a' U U' Φ Φ')
  (hB : ∀ w, U (NTSph.comp chain3.k 1 w) ∈ (φp).source)
  (hB' : ∀ w, U' (NTSph.comp chain3.k 1 w) ∈ (φp).source)
  (hC' : ∀ w, U' (NTSph.comp chain3.k 2 w) ∈ (φp).source)
  (Q : P1bucGeo (p1bxMd eA) (p1bxMd eB) (p1bxMd eC) (p1bxMd eE) a a')

include huniq Gc H hB hB' hC' Q in
/-- **Over `(0, 0)`**: the pull-back along the isomorphism with domain map `D_A ⊔ id ⊔ id`. -/
theorem p1hn12_geo00 (h₁ : a.1 = 0) (h₂ : a.2 = 0) (τ : Equiv.Perm (Fin 3))
    (hA2 : p1Mob eA (pt 2) = pt 2) (iB : ∀ y, p1Mob eB y = y) (iC : ∀ y, p1Mob eC y = y)
    {c c' : chain3.X.S → p1Conf3}
    (fA : ∀ z, gA z = p1hnAut (c (NTSph.comp chain3.k 0 (p1Mob eA z)))
      (c' (NTSph.comp chain3.k 0 z)))
    (fB : ∀ z, gE (gwIso_R z) = p1hnAut (c (NTSph.comp chain3.k 1 z))
      (c' (NTSph.comp chain3.k 1 z)))
    (fC : ∀ z, gC z = p1hnAut (c (NTSph.comp chain3.k 2 z)) (c' (NTSph.comp chain3.k 2 z)))
    (hV : ∀ x, p1Mob (c' x) (U' x) =
      p1Mob (c (p1clsChainD (p1MobAut eA) x)) (U (p1clsChainD (p1MobAut eA) x)))
    {ζ : Form E2 α.dom} (hζ : P1hnOut (chain3Dom τ) c U α Φ ζ) (g : α.Iso α') :
    P1hnInt (chain3Dom τ) c' U' α' Φ' (g.symm.φ.pullbackForm ζ) := by
  have v0 : ∀ z, p1Mob (c' (NTSph.comp chain3.k 0 z)) (U' (NTSph.comp chain3.k 0 z)) =
      p1Mob (c (NTSph.comp chain3.k 0 (p1Mob eA z))) (U (NTSph.comp chain3.k 0 (p1Mob eA z))) :=
    fun z => hV (NTSph.comp chain3.k 0 z)
  have vg : ∀ {v : Fin (chain3.k + 1)} (_ : v ≠ 0) (z : S2),
      p1Mob (c' (NTSph.comp chain3.k v z)) (U' (NTSph.comp chain3.k v z)) =
      p1Mob (c (NTSph.comp chain3.k v z)) (U (NTSph.comp chain3.k v z)) := fun {v} hv z => by
    have h := hV (NTSph.comp chain3.k v z)
    rwa [p1clsChainD_comp, if_neg hv] at h
  have dId : ∀ {D : S2D} (_ : ∀ y, D y = y) (z : S2),
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D z : E2 →L[ℝ] E2) = ContinuousLinearMap.id ℝ E2 :=
    fun {D} hD z => by
      have e : (D : S2 → S2) = id := funext hD
      rw [e]; exact mfderiv_id
  refine p1hn10_geo huniq (p1clsChainIso τ (p1MobAut eA) hA2) hV (fun x => ?_) hζ g
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) x
  let f : chain3.X.S → E2 →L[ℝ] E2 := fun x => ((p1MobAut (c x)).d (U x)).comp (Φ x)
  have h0 : ∀ x : chain3.X.S, (p1clsChainIso τ (p1MobAut eA) hA2).pullbackForm f x =
      (f (p1clsChainD (p1MobAut eA) x)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1clsChainD (p1MobAut eA)) x : E2 →L[ℝ] E2) := fun x => rfl
  refine Eq.trans ?_ (h0 _).symm
  by_cases hv : v = 0
  · subst hv
    rw [p1buc15_chain0]
    exact p1hn11_A H Q h₁ (fA z) (v0 z)
  · rw [p1buc15_chain1 _ hv]
    refine Eq.trans ?_ (ContinuousLinearMap.comp_id _).symm
    rw [p1clsChainD_comp, if_neg hv]
    fin_cases v
    · exact absurd rfl hv
    · have iB' : p1bxMd eB z = z := iB z
      have h := p1hn11_BC_rot Gc H hB hB' Q h₁ (fB z) (by
        rw [p1hn12_PmB (Q.z₂.2 h₂), p1hn12_PmB h₂, iB']
        exact vg (v := 1) (by decide) z)
      rw [p1hn12_PfB (Q.z₂.2 h₂), p1hn12_PfB h₂, p1hn12_PmB (Q.z₂.2 h₂), p1hn12_PmB h₂, iB',
        dId iB z] at h
      exact h.trans (ContinuousLinearMap.comp_id _)
    · have iC' : p1bxMd eC z = z := iC z
      have h := p1hn11_C H hC' Q h₂ (fC z) (by rw [iC']; exact vg (v := 2) (by decide) z)
      rw [iC', dId iC z] at h
      exact h.trans (ContinuousLinearMap.comp_id _)

include huniq Gc H hB hB' Q in
/-- **Over `(0, a₂)`**: the pull-back along the isomorphism with domain map `D_A ⊔ D_B`. -/
theorem p1hn12_geo01 (h₁ : a.1 = 0) (h₂ : a.2 ≠ 0) {m m' : Fin 3 → S22} (hm : P1NMarkAdm m)
    (hm' : P1NMarkAdm m') (hA2 : p1Mob eA (pt 2) = pt 2) (hB2 : p1Mob eB (pt 2) = pt 2)
    (hmk : ∀ i, Sum.map (p1Mob eA) (p1Mob eB) (m' i) = m i) {c c' : twoSpheres.S → p1Conf3}
    (fA : ∀ z, gA z = p1hnAut (c (Sum.inl (p1Mob eA z))) (c' (Sum.inl z)))
    (fB : ∀ z, gE (gwIso_R z) = p1hnAut (c (Sum.inr (p1Mob eB z))) (c' (Sum.inr z)))
    (hl : ∀ z, p1Mob (c' (Sum.inl z)) (p1cgGl01 U' stdCutoff a'.2 (Sum.inl z)) =
      p1Mob (c (Sum.inl (p1Mob eA z))) (p1cgGl01 U stdCutoff a.2 (Sum.inl (p1Mob eA z))))
    (hr : ∀ z, p1Mob (c' (Sum.inr z)) (p1cgGl01 U' stdCutoff a'.2 (Sum.inr z)) =
      p1Mob (c (Sum.inr (p1Mob eB z))) (p1cgGl01 U stdCutoff a.2 (Sum.inr (p1Mob eB z))))
    {ζ : Form E2 α.dom} (hζ : P1hnOut (p1NDomM m hm) c (p1cgGl01 U stdCutoff a.2) α
      (p1byTwo (p1byCmp 0 Φ) (p1byRot (p1bucPf a.2 (p1cgW2 U) (p1byPull1 Φ)))) ζ)
    (g : α.Iso α') :
    P1hnInt (p1NDomM m' hm') c' (p1cgGl01 U' stdCutoff a'.2) α'
      (p1byTwo (p1byCmp 0 Φ') (p1byRot (p1bucPf a'.2 (p1cgW2 U') (p1byPull1 Φ'))))
      (g.symm.φ.pullbackForm ζ) := by
  have h₂' : a'.2 ≠ 0 := fun e => h₂ (Q.z₂.1 e)
  let M := p1ccIsoTwo hm hm' hA2 hB2 (Function.Embedding.refl (Fin 3)) hmk
  let G : (p1NDomM _ hm').Iso (p1NDomM _ hm) := ⟨M.φ, M.holo, M.marked, M.nodes⟩
  have hG : G.φ = Diffeomorph.sumCongr (p1bxMd eA) (p1bxMd eB) := rfl
  refine p1hn10_geo huniq G ?_ ?_ hζ g
  · rintro (z | z)
    · exact hl z
    · exact hr z
  · rintro (z | z)
    · refine (p1hn11_A H Q h₁ (fA z) (hl z)).trans ?_
      refine Eq.trans ?_ (congrFun (p1bwt_pull_two G hG _) (Sum.inl z)).symm
      exact congrArg (fun L : E2 →L[ℝ] E2 => (((p1MobAut (c (Sum.inl (p1Mob eA z)))).d
        (U (NTSph.comp chain3.k 0 (p1Mob eA z)))).comp (p1byCmp 0 Φ (p1Mob eA z))).comp L)
        (nodeProp24_mfderiv_sum_inl (p1bxMd eA) (p1bxMd eB) z).symm
    · have h := p1hn11_BC_rot Gc H hB hB' Q h₁ (fB z) (by
        rw [p1buc6_Pm1 h₂', p1buc6_Pm1 h₂]; exact hr z)
      rw [p1buc6_Pm1 h₂', p1buc6_Pm1 h₂] at h
      refine h.trans ?_
      refine Eq.trans ?_ (congrFun (p1bwt_pull_two G hG _) (Sum.inr z)).symm
      exact congrArg (fun L : E2 →L[ℝ] E2 => (((p1MobAut (c (Sum.inr (p1Mob eB z)))).d
        (p1NGl stdCutoff a.2 (p1cgW2 U) (gwIso_R (p1Mob eB z)))).comp
        (p1byRot (p1bucPf a.2 (p1cgW2 U) (p1byPull1 Φ)) (p1Mob eB z))).comp L)
        (nodeProp24_mfderiv_sum_inr (p1bxMd eA) (p1bxMd eB) z).symm

include huniq Gc H hB hB' hC' Q in
/-- **Over `(a₁, 0)`**: the pull-back along the isomorphism with domain map `E ⊔ D_C`. -/
theorem p1hn12_geo10 (h₁ : a.1 ≠ 0) (h₂ : a.2 = 0) {m m' : Fin 3 → S22} (hm : P1NMarkAdm m)
    (hm' : P1NMarkAdm m') (hE2 : p1Mob eE (pt 2) = pt 2) (hC2 : p1Mob eC (pt 2) = pt 2)
    (hmk : ∀ i, Sum.map (p1Mob eE) (p1Mob eC) (m' i) = m i) {c c' : twoSpheres.S → p1Conf3}
    (fE : ∀ z, p1hnGT gA gE a'.1 z = p1hnAut (c (Sum.inl (p1Mob eE z))) (c' (Sum.inl z)))
    (fC : ∀ z, gC z = p1hnAut (c (Sum.inr (p1Mob eC z))) (c' (Sum.inr z)))
    (hl : ∀ z, p1Mob (c' (Sum.inl z)) (p1cgGl10 U' stdCutoff a'.1 (Sum.inl z)) =
      p1Mob (c (Sum.inl (p1Mob eE z))) (p1cgGl10 U stdCutoff a.1 (Sum.inl (p1Mob eE z))))
    (hr : ∀ z, p1Mob (c' (Sum.inr z)) (p1cgGl10 U' stdCutoff a'.1 (Sum.inr z)) =
      p1Mob (c (Sum.inr (p1Mob eC z))) (p1cgGl10 U stdCutoff a.1 (Sum.inr (p1Mob eC z))))
    {ζ : Form E2 α.dom} (hζ : P1hnOut (p1NDomM m hm) c (p1cgGl10 U stdCutoff a.1) α
      (p1bucGf a.1 U Φ) ζ) (g : α.Iso α') :
    P1hnInt (p1NDomM m' hm') c' (p1cgGl10 U' stdCutoff a'.1) α' (p1bucGf a'.1 U' Φ')
      (g.symm.φ.pullbackForm ζ) := by
  have h₂' : a'.2 = 0 := Q.z₂.2 h₂
  let M := p1ccIsoTwo hm hm' hE2 hC2 (Function.Embedding.refl (Fin 3)) hmk
  let G : (p1NDomM _ hm').Iso (p1NDomM _ hm) := ⟨M.φ, M.holo, M.marked, M.nodes⟩
  have hG : G.φ = Diffeomorph.sumCongr (p1bxMd eE) (p1bxMd eC) := rfl
  refine p1hn10_geo huniq G ?_ ?_ hζ g
  · rintro (z | z)
    · exact hl z
    · exact hr z
  · rintro (z | z)
    · have h := p1hn11_AB Gc H hB hB' Q h₁ (fE z) (by
        rw [p1buc6_Pm0 h₂', p1buc6_Pm0 h₂]; exact hl z)
      rw [p1buc6_Pm0 h₂', p1buc6_Pm0 h₂, p1bucGl, p1bucGl, p1hn12_Pf0 h₂', p1hn12_Pf0 h₂] at h
      refine h.trans ?_
      refine Eq.trans ?_ (congrFun (p1bwt_pull_two G hG _) (Sum.inl z)).symm
      exact congrArg (fun L : E2 →L[ℝ] E2 => (((p1MobAut (c (Sum.inl (p1Mob eE z)))).d
        (p1cgGl10 U stdCutoff a.1 (Sum.inl (p1Mob eE z)))).comp
        (p1bucGf a.1 U Φ (Sum.inl (p1Mob eE z)))).comp L)
        (nodeProp24_mfderiv_sum_inl (p1bxMd eE) (p1bxMd eC) z).symm
    · refine (p1hn11_C H hC' Q h₂ (fC z) (hr z)).trans ?_
      refine Eq.trans ?_ (congrFun (p1bwt_pull_two G hG _) (Sum.inr z)).symm
      exact congrArg (fun L : E2 →L[ℝ] E2 => (((p1MobAut (c (Sum.inr (p1Mob eC z)))).d
        (U (NTSph.comp chain3.k 2 (p1Mob eC z)))).comp (p1byCmp 2 Φ (p1Mob eC z))).comp L)
        (nodeProp24_mfderiv_sum_inr (p1bxMd eE) (p1bxMd eC) z).symm

include huniq Gc H hB hB' Q in
/-- **Over `(a₁, a₂)`**: the pull-back along the isomorphism with domain map `E`. -/
theorem p1hn12_geo11 (h₁ : a.1 ≠ 0) (h₂ : a.2 ≠ 0) {m m' : Fin 3 → S2} (hm : Injective m)
    (hm' : Injective m') (hmk : ∀ i, p1Mob eE (m' i) = m i) {c c' : S2 → p1Conf3}
    (fE : ∀ z, p1hnGT gA gE a'.1 z = p1hnAut (c (p1Mob eE z)) (c' z))
    (hV : ∀ z, p1Mob (c' z) (p1cgGl11 U' stdCutoff a'.1 a'.2 z) =
      p1Mob (c (p1Mob eE z)) (p1cgGl11 U stdCutoff a.1 a.2 (p1Mob eE z)))
    {ζ : Form E2 α.dom} (hζ : P1hnOut (p1nmSph m hm) c (p1cgGl11 U stdCutoff a.1 a.2) α
      (p1bucGl a.1 a.2 U Φ) ζ) (g : α.Iso α') :
    P1hnInt (p1nmSph m' hm') c' (p1cgGl11 U' stdCutoff a'.1 a'.2) α' (p1bucGl a'.1 a'.2 U' Φ')
      (g.symm.φ.pullbackForm ζ) := by
  have h₂' : a'.2 ≠ 0 := fun e => h₂ (Q.z₂.1 e)
  let G := p1tdSphIso (hu := hm') (hv := hm) (p1bxMd eE) (p1bxMd_holo eE) hmk
  have key : ∀ z : S2, ((p1MobAut (c' z)).d (p1cgGl11 U' stdCutoff a'.1 a'.2 z)).comp
      (p1bucGl a'.1 a'.2 U' Φ' z) = (((p1MobAut (c (p1Mob eE z))).d
        (p1cgGl11 U stdCutoff a.1 a.2 (p1Mob eE z))).comp (p1bucGl a.1 a.2 U Φ (p1Mob eE z))).comp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bxMd eE) z : E2 →L[ℝ] E2) := fun z => by
    have h := p1hn11_AB Gc H hB hB' Q h₁ (fE z) (by
      rw [p1buc6_Pm1 h₂', p1buc6_Pm1 h₂]; exact hV z)
    rw [p1buc6_Pm1 h₂', p1buc6_Pm1 h₂] at h
    exact h
  refine p1hn10_geo huniq G hV (fun z => ?_) hζ g
  exact (key z).trans (congrFun (p1bwt_pull_one G rfl (fun x => ((p1MobAut (c x)).d
    (p1cgGl11 U stdCutoff a.1 a.2 x)).comp (p1bucGl a.1 a.2 U Φ x) : Form E2 sphere3)) z).symm

end Geo

end GWMemoir
