import GWMemoir.P1Kv9
import GWMemoir.P1Kj19

/-!
# Superposition with two sections on the chain of three spheres

For a smooth `n(z, P, V)` on the chain `A – B – C` which vanishes for `z` near the nodal points, the
map `(p, v) ↦ n(z, p(z), v(z))` from `E_c × E_c` to `E_c` is sc-smooth.

* `p1kvF3`: the four nodal points;
* **`p1kv_sup_C`**: the statement;
* `p1kv_sec_C`, `p1kv_small_C`: continuity and smallness of the sections of `E_c`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)

section Chain

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)

/-- The nodal points of the chain. -/
def p1kvF3 : Finset chain3.X.S :=
  open Classical in {NTSph.comp chain3.k 0 (pt 2), NTSph.comp chain3.k 1 (pt 2),
    NTSph.comp chain3.k 1 (-pt 2), NTSph.comp chain3.k 2 (pt 2)}

lemma mem_p1kvF3 {z : chain3.X.S} : z ∈ p1kvF3 ↔ z = NTSph.comp chain3.k 0 (pt 2) ∨
    z = NTSph.comp chain3.k 1 (pt 2) ∨ z = NTSph.comp chain3.k 1 (-pt 2) ∨
      z = NTSph.comp chain3.k 2 (pt 2) := by
  classical
  unfold p1kvF3
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]

/-- The section of a point is continuous in `ℝ³`. -/
lemma p1kv_sec_C (x : (ntEuSc C) 0) :
    Continuous fun z => incD (ntCentre3.fold z) (ntocEta C x z) :=
  p1kv_hat_cont ntCentre3.contMDiff_fold.continuous (ntocEta_spec C x).1

include hL in
/-- Sections of small norm are small. -/
lemma p1kv_small_C {ε : ℝ} (hε : 0 < ε) : ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r →
    ∀ z, ‖incD (ntCentre3.fold z) (ntocEta C x z)‖ < ε := by
  obtain ⟨e, he, h⟩ := p1kv_small hε
  have h0 : ∀ z, p1ccUx (0 : (ntEuSc C) 0) z = ntCentre3.fold z := fun z => by
    have k : ntocEta C (0 : (ntEuSc C) 0) = 0 := by
      have := p1kjc_eta_add (C := C) 0 0
      rw [add_zero] at this
      exact left_eq_add.1 this
    change p1NLoc.ex ⟨ntCentre3.fold z, ntocEta C 0 z⟩ = _
    rw [k]; exact p1NLocEx_zero _
  obtain ⟨r, hr, H⟩ := p1kjc_near C hL (b := (0 : (ntEuSc C) 0)) (p1kv_sec_C 0) he
  refine ⟨r, hr, fun x hx z => h _ _ ?_⟩
  have := H x hx z
  rw [add_zero, h0] at this
  exact this

set_option maxHeartbeats 1600000 in
-- the three components are treated at once
include hσ hs1 in
/-- **The superposition theorem on the chain.** -/
theorem p1kv_sup_C : P1kvSup (E := ntEuSc C) ntCentre3.fold p1kvF3 (ntocEta C) := by
  intro n hn hnz hn0
  obtain ⟨As⟩ := ncM_sectionAtlas
  have hcc := fun i => NTSph.continuous_comp chain3.k i
  have hR2 : gwIso_R (pt 2) = -pt 2 := gwIso_R_pt2
  -- the heights
  have e0 : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ w, n (NTSph.comp chain3.k 0 y, w) = 0 :=
    (hcc 0).continuousAt.eventually (hnz _ (mem_p1kvF3.2 (Or.inl rfl)))
  have e1 : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ w, n (NTSph.comp chain3.k 1 y, w) = 0 :=
    (hcc 1).continuousAt.eventually (hnz _ (mem_p1kvF3.2 (Or.inr (Or.inl rfl))))
  have e1' : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ w, n (NTSph.comp chain3.k 1 (gwIso_R y), w) = 0 := by
    have h1 : ∀ᶠ y in 𝓝 (-pt 2 : S2), ∀ w, n (NTSph.comp chain3.k 1 y, w) = 0 :=
      (hcc 1).continuousAt.eventually (hnz _ (mem_p1kvF3.2 (Or.inr (Or.inr (Or.inl rfl)))))
    exact (gwIso_R.contMDiff.continuous.continuousAt (x := (pt 2 : S2))).eventually
      (by rw [hR2]; exact h1)
  have e2 : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ w, n (NTSph.comp chain3.k 2 y, w) = 0 :=
    (hcc 2).continuousAt.eventually (hnz _ (mem_p1kvF3.2 (Or.inr (Or.inr (Or.inr rfl)))))
  obtain ⟨H, hH, k⟩ := p1kv_height ((e0.and e1).and (e1'.and e2))
  have k0 : ∀ y, H < p1nsHt y → ∀ w, n (NTSph.comp chain3.k 0 y, w) = 0 := fun y h => (k y h).1.1
  have k1 : ∀ y, H < p1nsHt y → ∀ w, n (NTSph.comp chain3.k 1 y, w) = 0 := fun y h => (k y h).1.2
  have k1' : ∀ y, p1nsHt y < -H → ∀ w, n (NTSph.comp chain3.k 1 y, w) = 0 := fun y h w => by
    have := (k (gwIso_R y) (by rw [p1nsHt_R]; linarith)).2.1 w
    rwa [gwIso_R_R] at this
  have k2 : ∀ y, H < p1nsHt y → ∀ w, n (NTSph.comp chain3.k 2 y, w) = 0 := fun y h => (k y h).2.2
  obtain ⟨hi, h2, h3⟩ := exists_between hH
  set χ := p1ccHi H hi with hχ
  have hχn : ∀ᶠ y in 𝓝 (pt 2), χ y = 0 := p1ccHi_near h2 h3
  -- the operators
  have hd : IsScDomain ((ntEuSc C).prod (ntEuSc C)) univ := isScDomain_univ _
  have hu := fun E : ScBanach => isScDomain_univ E
  have hcomp : ∀ i, ContMDiff 𝐈 𝐈 ∞ (NTSph.comp chain3.k i) := fun i =>
    NTSph.contMDiff_comp chain3.k i
  set g : twoSpheres.S → chain3.X.S := fun z => Sum.elim (NTSph.comp chain3.k 0)
    (fun _ : S2 => NTSph.comp chain3.k 0 (pt 2)) (show S2 ⊕ S2 from z) with hg
  have hgs : ContMDiff 𝐈 𝐈 ∞ g := ContMDiff.sumElim (hcomp 0) contMDiff_const
  have hn₁ : ContMDiff (𝐈.prod 𝓘(ℝ, E3 × E3)) 𝓘(ℝ, E3) ∞
      fun q : twoSpheres.S × (E3 × E3) => n (g q.1, q.2) :=
    hn.comp ((hgs.comp contMDiff_fst).prodMk contMDiff_snd)
  have hnode : ∀ w, n (NTSph.comp chain3.k 0 (pt 2), w) = 0 := e0.self_of_nhds
  obtain ⟨NA, sA, rA⟩ := p1kv_sup_two (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1csA1_glueCharts C)
    (p1cc_s0A1 hs1) As (p1ccD1 C) hn₁ hH (fun b y hy w => by
      cases b
      · exact hnode w
      · exact k0 y hy w) (hn0 _)
  have hnb : ∀ i, ContMDiff (𝐈.prod 𝓘(ℝ, E3 × E3)) 𝓘(ℝ, E3) ∞
      fun q : S2 × (E3 × E3) => n (NTSph.comp chain3.k i q.1, q.2) := fun i =>
    hn.comp (((hcomp i).comp contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨-, NB, sB, rB⟩ := p1kv_exists_sup As C.δ C.h0 C.hmono (hnb 1)
  obtain ⟨-, NC, sC, rC⟩ := p1kv_exists_sup As C.δ C.h0 C.hmono (hnb 2)
  obtain ⟨XB, hXB⟩ := p1cc_exists_inB C As h2 h3
  obtain ⟨XC, hXC⟩ := p1cc_exists_inC C As h2 h3
  obtain ⟨J, hJ⟩ := p1kv_exists_mat As C.δ C.h0 C.hmono (M := fun _ => incD (pt 2)) contMDiff_const
  obtain ⟨YB, hYB⟩ := p1cc_exists_outB As hs1 χ hχn
  obtain ⟨YC, hYC⟩ := p1cc_exists_outC (C := C) As χ hχn
  have hin : ∀ X : ScOperator (blocks C.ntAtlas C.δ C.h0 C.hmono)
      (blocks (p1nsCst E2 As) C.δ C.h0 C.hmono),
      IsScSmooth (E := (ntEuSc C).prod (ntEuSc C)) univ
        (scPair (fun q => J 0 (X 0 q.1.1)) fun q => J 0 (X 0 q.2.1)) := fun X =>
    ((((J.comp X).comp (p1ccIn C)).comp (ScBanach.prodFstOp _ _)).isScSmooth hd).scPair hd
      ((((J.comp X).comp (p1ccIn C)).comp (ScBanach.prodSndOp _ _)).isScSmooth hd)
  have hinA : IsScSmooth (E := (ntEuSc C).prod (ntEuSc C)) univ
      (scPair (fun q => p1ccOA hσ 0 q.1) fun q => p1ccOA hσ 0 q.2) :=
    (((p1ccOA hσ).comp (ScBanach.prodFstOp _ _)).isScSmooth hd).scPair hd
      (((p1ccOA hσ).comp (ScBanach.prodSndOp _ _)).isScSmooth hd)
  set W₁ : ((ntEuSc C).prod (ntEuSc C)) 0 → (blocks C.ntAtlas C.δ C.h0 C.hmono) 0 := fun q =>
    p1ciTr1 C 0 (NA (p1ccOA hσ 0 q.1, p1ccOA hσ 0 q.2)).1 with hW₁
  set W₂ : ((ntEuSc C).prod (ntEuSc C)) 0 → (blocks C.ntAtlas C.δ C.h0 C.hmono) 0 := fun q =>
    YB 0 (NB (J 0 (XB 0 q.1.1), J 0 (XB 0 q.2.1))) with hW₂
  set W₃ : ((ntEuSc C).prod (ntEuSc C)) 0 → (blocks C.ntAtlas C.δ C.h0 C.hmono) 0 := fun q =>
    YC 0 (NC (J 0 (XC 0 q.1.1), J 0 (XC 0 q.2.1))) with hW₃
  have s0 : IsScSmooth (F := p1ccE1 C) univ fun q : ((ntEuSc C).prod (ntEuSc C)) 0 =>
      NA (p1ccOA hσ 0 q.1, p1ccOA hσ 0 q.2) :=
    IsScSmooth.comp hd (hu _) sA hinA (mapsTo_univ _ _)
  have s1 : IsScSmooth univ W₁ := IsScSmooth.comp hd (hu (p1ccE1 C))
    (g := fun x : (p1ccE1 C) 0 => ((p1ciTr1 C).comp (p1ccIn1 C)) 0 x)
    (((p1ciTr1 C).comp (p1ccIn1 C)).isScSmooth (hu _)) s0 (mapsTo_univ _ _)
  have s2 : IsScSmooth univ W₂ := IsScSmooth.comp hd (hu _) (YB.isScSmooth (hu _))
    (IsScSmooth.comp hd (hu _) sB (hin XB) (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have s3 : IsScSmooth univ W₃ := IsScSmooth.comp hd (hu _) (YC.isScSmooth (hu _))
    (IsScSmooth.comp hd (hu _) sC (hin XC) (mapsTo_univ _ _)) (mapsTo_univ _ _)
  set S : ((ntEuSc C).prod (ntEuSc C)) 0 → Section E2 chain3.X := fun q z =>
    retrD (ntCentre3.fold z) (n (z, (incD (ntCentre3.fold z) (ntocEta C q.1 z),
      incD (ntCentre3.fold z) (ntocEta C q.2 z)))) with hS
  have hf0 : ∀ y, ntCentre3.fold (NTSph.comp chain3.k 0 y) = y := p1c7_fold_main
  have hf1 : ∀ (i : Fin (chain3.k + 1)), i ≠ 0 → ∀ y, ntCentre3.fold (NTSph.comp chain3.k i y) =
      pt 2 := fun i hi y => p1kjcBs_ghost hi y
  have hrep : ∀ q, IsRep (A := C.ntAtlas) (S q) (W₁ q + W₂ q + W₃ q) := fun q => by
    have v1 := (ntocEta_spec C q.1).2.2.1
    have v2 := (ntocEta_spec C q.2).2.2.1
    have a1 := p1ciTr1_isRep (p1NEta_spec (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C)
      (NA (p1ccOA hσ 0 q.1, p1ccOA hσ 0 q.2))).2.2.1
    obtain ⟨ξ₁, r1, t1⟩ := hXB _ _ v1
    obtain ⟨ξ₂, r2, t2⟩ := hXB _ _ v2
    obtain ⟨ζ₁, r3, t3⟩ := hXC _ _ v1
    obtain ⟨ζ₂, r4, t4⟩ := hXC _ _ v2
    have a2 := hYB _ _ (rB _ _ (J 0 (XB 0 q.1.1), J 0 (XB 0 q.2.1)) (hJ _ _ r1) (hJ _ _ r2))
    have a3 := hYC _ _ (rC _ _ (J 0 (XC 0 q.1.1), J 0 (XC 0 q.2.1)) (hJ _ _ r3) (hJ _ _ r4))
    refine p1ns_isRep_congr ?_ ((a1.add a2).add a3)
    funext z
    obtain ⟨v, y, rfl⟩ := NTSph.exists_comp z
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · change p1ccEt1 C (NA (p1ccOA hσ 0 q.1, p1ccOA hσ 0 q.2)) (Sum.inl y) + 0 + 0 = _
      rw [add_zero, add_zero]
      refine (rA _ _).trans ?_
      change retrD y (n (NTSph.comp chain3.k 0 y, (incD y (p1ccEt1 C (p1ccOA hσ 0 q.1) (Sum.inl y)),
        incD y (p1ccEt1 C (p1ccOA hσ 0 q.2) (Sum.inl y))))) = _
      rw [p1ccOA_eta, p1ccOA_eta, p1ccZA_inl, p1ccZA_inl]
      change _ = retrD _ (n (_, (incD (ntCentre3.fold (NTSph.comp chain3.k 0 y)) _,
        incD (ntCentre3.fold (NTSph.comp chain3.k 0 y)) _)))
      rw [hf0]
    · change p1nsChit y • p1ccEt1 C (NA (p1ccOA hσ 0 q.1, p1ccOA hσ 0 q.2)) (Sum.inr y) +
        (p1nsChit y * χ y + (1 - p1nsChit y) * χ (gwIso_R y)) •
          retrD (pt 2) (n (NTSph.comp chain3.k 1 y, (incD (pt 2) (ξ₁ y), incD (pt 2) (ξ₂ y)))) + 0 =
            _
      have e : p1ccEt1 C (NA (p1ccOA hσ 0 q.1, p1ccOA hσ 0 q.2)) (Sum.inr y) = 0 := by
        refine (rA _ _).trans ?_
        exact (congrArg _ (hnode _)).trans (map_zero _)
      rw [e, smul_zero, zero_add, add_zero]
      change _ = retrD (ntCentre3.fold (NTSph.comp chain3.k 1 y))
        (n (_, (incD (ntCentre3.fold (NTSph.comp chain3.k 1 y)) _,
          incD (ntCentre3.fold (NTSph.comp chain3.k 1 y)) _)))
      rw [hf1 1 (by decide)]
      by_cases hy : H < p1nsHt y
      · rw [k1 y hy, k1 y hy, map_zero, smul_zero]
      by_cases hy' : p1nsHt y < -H
      · rw [k1' y hy', k1' y hy', map_zero, smul_zero]
      · have l1 := not_lt.1 hy
        have l2 := not_lt.1 hy'
        rw [t1 y l1 l2, t2 y l1 l2, hχ, p1ccHi_one h2 l1,
          p1ccHi_one h2 (y := gwIso_R y) (by rw [p1nsHt_R]; linarith), mul_one, mul_one,
          add_sub_cancel, one_smul]
    · change (0 : E2) + 0 + χ y • retrD (pt 2) (n (NTSph.comp chain3.k 2 y,
        (incD (pt 2) (ζ₁ y), incD (pt 2) (ζ₂ y)))) = _
      rw [add_zero, zero_add]
      change _ = retrD (ntCentre3.fold (NTSph.comp chain3.k 2 y))
        (n (_, (incD (ntCentre3.fold (NTSph.comp chain3.k 2 y)) _,
          incD (ntCentre3.fold (NTSph.comp chain3.k 2 y)) _)))
      rw [hf1 2 (by decide)]
      by_cases hy : H < p1nsHt y
      · rw [k2 y hy, k2 y hy, map_zero, smul_zero]
      · have l1 := not_lt.1 hy
        rw [t3 y l1, t4 y l1, hχ, p1ccHi_one h2 l1, one_smul]
  have hcs : ∀ q, IsContSection ntCentre3.fold (S q) := fun q =>
    p1kv_retrD_cont ntCentre3.contMDiff_fold.continuous (hn.continuous.comp
      (continuous_id.prodMk ((p1kv_sec_C q.1).prodMk (p1kv_sec_C q.2))))
  have hS0 : ∀ q, ∀ z ∈ p1kvF3, S q z = 0 := fun q z hz => by
    change retrD _ (n (z, _)) = _
    rw [(hnz z hz).self_of_nhds]; exact map_zero _
  have hmem : ∀ q, W₁ q + W₂ q + W₃ q ∈ ntEu C := fun q => by
    refine (mem_ntEu_iff C).2 ⟨_, hcs q, fun x y hxy => ?_, hrep q, fun l => ?_⟩
    · have hx : x ∈ p1kvF3 ∧ y ∈ p1kvF3 := by
        rw [chain3_nodes] at hxy
        rcases hxy with h | h
        · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨mem_p1kvF3.2 (Or.inl rfl), mem_p1kvF3.2 (Or.inr (Or.inl rfl))⟩
          · exact ⟨mem_p1kvF3.2 (Or.inr (Or.inl rfl)), mem_p1kvF3.2 (Or.inl rfl)⟩
        · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨mem_p1kvF3.2 (Or.inr (Or.inr (Or.inl rfl))),
              mem_p1kvF3.2 (Or.inr (Or.inr (Or.inr rfl)))⟩
          · exact ⟨mem_p1kvF3.2 (Or.inr (Or.inr (Or.inr rfl))),
              mem_p1kvF3.2 (Or.inr (Or.inr (Or.inl rfl)))⟩
      rw [hS0 q x hx.1, hS0 q y hx.2]
    · change retrD _ (n (_, (incD _ (ntocEta C q.1 (C.σ l)), incD _ (ntocEta C q.2 (C.σ l))))) = 0
      rw [(ntocEta_spec C q.1).2.2.2 l, (ntocEta_spec C q.2).2.2.2 l, map_zero, hn0, map_zero]
  refine ⟨scCod (nt_isScSubspace_Eu C) (fun q => W₁ q + W₂ q + W₃ q),
    isScSmooth_scCod _ isOpen_univ ((s1.add hd s2).add hd s3) fun q _ => hmem q, fun q z => ?_⟩
  have e := scCod_val (nt_isScSubspace_Eu C) (f := fun q => W₁ q + W₂ q + W₃ q) (hmem q)
  exact congrFun (p1cc_eta_eq (hcs q) (e.symm ▸ hrep q)) z

end Chain

end GWMemoir
