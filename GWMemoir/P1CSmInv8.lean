import GWMemoir.P1CSmInv7

/-!
# The inverse of the corner chart map into the smooth chart: the splicing core

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 and
Lemma 3.17 (pp. 56, 72–74), for the inverse of the chart map `τ_C : C → Ψ_sm` of
`GWMemoir.P1CSmTo1`.

The vector `Tr₁ v₁ + Tr₂ v₂` of `GWMemoir.P1CSmInv6` has, at the two necks of the first node of
the chain, the neck blocks of `v₁` at the two necks of `p1csA1 C`, and at the two necks of the
second node those of `v₂` at the two necks of `p1csA2 C` (`p1ciTr1_snd_JA`, …).  Hence its node
pairs are those of `v₁` and `v₂` (`p1ci_pair_zero`, `p1ci_pair_one`), and when `v₁`, `v₂` lie in
the splicing cores over `a₁`, `a₂` the vector is fixed by the splicing projection of the chain
over `(a₁, a₂)` (**`p1ci_proj`**, by `ntProj_eq_self_iff`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

section Core

variable {C : NTChart chain3 ntCentre3}

lemma p1ci_J_ne {j j' : Fin C.A.nn} (h : C.A.node j ≠ C.A.node j') : j ≠ j' :=
  fun e => h (congrArg _ e)

lemma p1ci_comp_ne {v v' : Fin (chain3.k + 1)} {z z' : S2} (h : v ≠ v' ∨ z ≠ z') :
    NTSph.comp chain3.k v z ≠ NTSph.comp chain3.k v' z' := fun e => by
  obtain ⟨h1, h2⟩ := NTSph.comp_inj.1 e
  rcases h with h | h
  exacts [h h1, h h2]

lemma p1ci_JA_JB : p1csJA C ≠ p1csJB C := p1ci_J_ne (by
  rw [p1csJA_node, p1csJB_node]; exact p1ci_comp_ne (Or.inl (by decide)))
lemma p1ci_JB'_JC : p1csJB' C ≠ p1csJC C := p1ci_J_ne (by
  rw [p1csJB'_node, p1csJC_node]; exact p1ci_comp_ne (Or.inl (by decide)))
lemma p1ci_JB'_JA : p1csJB' C ≠ p1csJA C := p1ci_J_ne (by
  rw [p1csJB'_node, p1csJA_node]; exact p1ci_comp_ne (Or.inl (by decide)))
lemma p1ci_JB'_JB : p1csJB' C ≠ p1csJB C := p1ci_J_ne (by
  rw [p1csJB'_node, p1csJB_node]; exact p1ci_comp_ne (Or.inr (pt_ne_neg 2).symm))
lemma p1ci_JC_JA : p1csJC C ≠ p1csJA C := p1ci_J_ne (by
  rw [p1csJC_node, p1csJA_node]; exact p1ci_comp_ne (Or.inl (by decide)))
lemma p1ci_JC_JB : p1csJC C ≠ p1csJB C := p1ci_J_ne (by
  rw [p1csJC_node, p1csJB_node]; exact p1ci_comp_ne (Or.inl (by decide)))

lemma p1ci_nodeX_zero : ntNodeX C.A (0 : Fin 2) = p1csJA C :=
  p1cs_node_injective C ((p1ccr_nodeX_zero C.A).trans (p1csJA_node C).symm)
lemma p1ci_nodeY_zero : ntNodeY C.A (0 : Fin 2) = p1csJB C :=
  p1cs_node_injective C ((p1ccr_nodeY_zero C.A).trans (p1csJB_node C).symm)
lemma p1ci_nodeX_one : ntNodeX C.A (1 : Fin 2) = p1csJB' C :=
  p1cs_node_injective C ((p1ccr_nodeX_one C.A).trans (p1csJB'_node C).symm)
lemma p1ci_nodeY_one : ntNodeY C.A (1 : Fin 2) = p1csJC C :=
  p1cs_node_injective C ((p1ccr_nodeY_one C.A).trans (p1csJC_node C).symm)

/-- The necks of the atlas at a node: `inl e₂ ↦ 0`, `inr e₂ ↦ 1`. -/
lemma p1ci_two_node {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    (hA : A.nn = 2) (hn : ∀ j : Fin A.nn, A.node j = p1csNd (Fin.cast hA j)) :
    Fin.cast hA (glNodeX A) = 0 ∧ Fin.cast hA (glNodeY A) = 1 := by
  have hX := glNodeX_spec (A := A)
  have hY := glNodeY_spec (A := A)
  rw [hn] at hX hY
  constructor
  · generalize Fin.cast hA (glNodeX A) = i at hX ⊢
    fin_cases i
    · rfl
    · simp at hX
  · generalize Fin.cast hA (glNodeY A) = i at hY ⊢
    fin_cases i
    · simp at hY
    · rfl

lemma p1ci_glX1 : glNodeX (p1csA1 C) = (0 : Fin 2) :=
  (p1ci_two_node (A := p1csA1 C) rfl fun _ => rfl).1
lemma p1ci_glY1 : glNodeY (p1csA1 C) = (1 : Fin 2) :=
  (p1ci_two_node (A := p1csA1 C) rfl fun _ => rfl).2

lemma p1ci_glX2 : glNodeX (p1csA2 C) = (0 : Fin 2) :=
  (p1ci_two_node (A := p1csA2 C) rfl fun _ => rfl).1
lemma p1ci_glY2 : glNodeY (p1csA2 C) = (1 : Fin 2) :=
  (p1ci_two_node (A := p1csA2 C) rfl fun _ => rfl).2

/-! ### The neck blocks of the transfers -/

lemma p1ciTr1_snd (v : (blocks (p1ciA1 C) C.δ C.h0 C.hmono) 0) (j : Fin C.A.nn)
    (k : Fin (Module.finrank ℝ E2)) :
    (p1ciTr1 C 0 v).2 (j, k) =
      p1csTrONk (p1ciA1 C) C.ntAtlas C.δ C.h0 C.hmono (p1ciPi1 C) 0 (j, k) v := by
  unfold p1ciTr1
  erw [p1csTrO_zero]
  rfl

lemma p1ciTr2_snd (v : (blocks (p1ciA2 C) C.δ C.h0 C.hmono) 0) (j : Fin C.A.nn)
    (k : Fin (Module.finrank ℝ E2)) :
    (p1ciTr2 C 0 v).2 (j, k) =
      p1csTrONk (p1ciA2 C) C.ntAtlas C.δ C.h0 C.hmono (p1ciPi2 C) 0 (j, k) v := by
  unfold p1ciTr2
  erw [p1csTrO_zero]
  rfl

variable (v₁ : (blocks (p1ciA1 C) C.δ C.h0 C.hmono) 0)
  (v₂ : (blocks (p1ciA2 C) C.δ C.h0 C.hmono) 0) (k : Fin (Module.finrank ℝ E2))

lemma p1ciTr1_snd_JA : (p1ciTr1 C 0 v₁).2 (p1csJA C, k) = v₁.2 ((0 : Fin 2), k) := by
  refine (p1ciTr1_snd _ _ k).trans ?_; unfold p1csTrONk; rw [p1ciPi1]; dsimp only
  split_ifs with h1 h2 <;> first | rfl | exact absurd rfl h1
lemma p1ciTr1_snd_JB : (p1ciTr1 C 0 v₁).2 (p1csJB C, k) = v₁.2 ((1 : Fin 2), k) := by
  refine (p1ciTr1_snd _ _ k).trans ?_; unfold p1csTrONk; rw [p1ciPi1]; dsimp only
  split_ifs with h1 h2
  · exact absurd h1 p1ci_JA_JB.symm
  · rfl
  · exact absurd rfl h2
lemma p1ciTr1_snd_JB' : (p1ciTr1 C 0 v₁).2 (p1csJB' C, k) = 0 := by
  refine (p1ciTr1_snd _ _ k).trans ?_; unfold p1csTrONk; rw [p1ciPi1]; dsimp only
  split_ifs with h1 h2
  · exact absurd h1 p1ci_JB'_JA
  · exact absurd h2 p1ci_JB'_JB
  · rfl
lemma p1ciTr1_snd_JC : (p1ciTr1 C 0 v₁).2 (p1csJC C, k) = 0 := by
  refine (p1ciTr1_snd _ _ k).trans ?_; unfold p1csTrONk; rw [p1ciPi1]; dsimp only
  split_ifs with h1 h2
  · exact absurd h1 p1ci_JC_JA
  · exact absurd h2 p1ci_JC_JB
  · rfl

lemma p1ciTr2_snd_JB' : (p1ciTr2 C 0 v₂).2 (p1csJB' C, k) = v₂.2 ((0 : Fin 2), k) := by
  refine (p1ciTr2_snd _ _ k).trans ?_; unfold p1csTrONk; rw [p1ciPi2]; dsimp only
  split_ifs with h1 h2 <;> first | rfl | exact absurd rfl h1
lemma p1ciTr2_snd_JC : (p1ciTr2 C 0 v₂).2 (p1csJC C, k) = v₂.2 ((1 : Fin 2), k) := by
  refine (p1ciTr2_snd _ _ k).trans ?_; unfold p1csTrONk; rw [p1ciPi2]; dsimp only
  split_ifs with h1 h2
  · exact absurd h1 p1ci_JB'_JC.symm
  · rfl
  · exact absurd rfl h2
lemma p1ciTr2_snd_JA : (p1ciTr2 C 0 v₂).2 (p1csJA C, k) = 0 := by
  refine (p1ciTr2_snd _ _ k).trans ?_; unfold p1csTrONk; rw [p1ciPi2]; dsimp only
  split_ifs with h1 h2
  · exact absurd h1 p1ci_JB'_JA.symm
  · exact absurd h2 p1ci_JC_JA.symm
  · rfl
lemma p1ciTr2_snd_JB : (p1ciTr2 C 0 v₂).2 (p1csJB C, k) = 0 := by
  refine (p1ciTr2_snd _ _ k).trans ?_; unfold p1csTrONk; rw [p1ciPi2]; dsimp only
  split_ifs with h1 h2
  · exact absurd h1 p1ci_JB'_JB.symm
  · exact absurd h2 p1ci_JC_JB.symm
  · rfl

/-! ### The node pairs and the core -/

/-- The node pair of the first node of the chain is that of `v₁`. -/
lemma p1ci_pair_zero :
    ntPairE C.δ C.h0 C.hmono (ntNodeX C.A (0 : Fin 2)) (ntNodeY C.A (0 : Fin 2)) 0 k
        (p1ciTr1 C 0 v₁ + p1ciTr2 C 0 v₂) =
      saPair (A := p1csA1 C) C.δ C.h0 C.hmono k v₁ := by
  have e1 : ∀ (jx jy : Fin C.A.nn) (w : (blocks C.A C.δ C.h0 C.hmono) 0),
      ntPairE C.δ C.h0 C.hmono jx jy 0 k w = ((w.2 (jx, k)).1,
        (qPo 3 C.δ C.h0 C.hmono 0 (w.2 (jx, k)).2,
          qNo 3 C.δ C.h0 C.hmono 0 (reflH 0 0 (w.2 (jy, k)).2))) := fun _ _ _ => rfl
  have e2 : saPair (A := p1csA1 C) C.δ C.h0 C.hmono k v₁ =
      ((v₁.2 (glNodeX (p1csA1 C), k)).1, (qPo 3 C.δ C.h0 C.hmono 0 (v₁.2 (glNodeX (p1csA1 C), k)).2,
        qNo 3 C.δ C.h0 C.hmono 0 (reflH 0 0 (v₁.2 (glNodeY (p1csA1 C), k)).2))) := rfl
  have hx : (p1ciTr1 C 0 v₁ + p1ciTr2 C 0 v₂).2 (p1csJA C, k) = v₁.2 ((0 : Fin 2), k) := by
    change (p1ciTr1 C 0 v₁).2 (p1csJA C, k) + (p1ciTr2 C 0 v₂).2 (p1csJA C, k) = _
    rw [p1ciTr1_snd_JA, p1ciTr2_snd_JA, add_zero]
  have hy : (p1ciTr1 C 0 v₁ + p1ciTr2 C 0 v₂).2 (p1csJB C, k) = v₁.2 ((1 : Fin 2), k) := by
    change (p1ciTr1 C 0 v₁).2 (p1csJB C, k) + (p1ciTr2 C 0 v₂).2 (p1csJB C, k) = _
    rw [p1ciTr1_snd_JB, p1ciTr2_snd_JB, add_zero]
  erw [e1]
  rw [e2, p1ci_nodeX_zero, p1ci_nodeY_zero]
  erw [hx, hy]
  rw [p1ci_glX1, p1ci_glY1]

/-- The node pair of the second node of the chain is that of `v₂`. -/
lemma p1ci_pair_one :
    ntPairE C.δ C.h0 C.hmono (ntNodeX C.A (1 : Fin 2)) (ntNodeY C.A (1 : Fin 2)) 0 k
        (p1ciTr1 C 0 v₁ + p1ciTr2 C 0 v₂) =
      saPair (A := p1csA2 C) C.δ C.h0 C.hmono k v₂ := by
  have e1 : ∀ (jx jy : Fin C.A.nn) (w : (blocks C.A C.δ C.h0 C.hmono) 0),
      ntPairE C.δ C.h0 C.hmono jx jy 0 k w = ((w.2 (jx, k)).1,
        (qPo 3 C.δ C.h0 C.hmono 0 (w.2 (jx, k)).2,
          qNo 3 C.δ C.h0 C.hmono 0 (reflH 0 0 (w.2 (jy, k)).2))) := fun _ _ _ => rfl
  have e2 : saPair (A := p1csA2 C) C.δ C.h0 C.hmono k v₂ =
      ((v₂.2 (glNodeX (p1csA2 C), k)).1, (qPo 3 C.δ C.h0 C.hmono 0 (v₂.2 (glNodeX (p1csA2 C), k)).2,
        qNo 3 C.δ C.h0 C.hmono 0 (reflH 0 0 (v₂.2 (glNodeY (p1csA2 C), k)).2))) := rfl
  have hx : (p1ciTr1 C 0 v₁ + p1ciTr2 C 0 v₂).2 (p1csJB' C, k) = v₂.2 ((0 : Fin 2), k) := by
    change (p1ciTr1 C 0 v₁).2 (p1csJB' C, k) + (p1ciTr2 C 0 v₂).2 (p1csJB' C, k) = _
    rw [p1ciTr1_snd_JB', p1ciTr2_snd_JB', zero_add]
  have hy : (p1ciTr1 C 0 v₁ + p1ciTr2 C 0 v₂).2 (p1csJC C, k) = v₂.2 ((1 : Fin 2), k) := by
    change (p1ciTr1 C 0 v₁).2 (p1csJC C, k) + (p1ciTr2 C 0 v₂).2 (p1csJC C, k) = _
    rw [p1ciTr1_snd_JC, p1ciTr2_snd_JC, zero_add]
  erw [e1]
  rw [e2, p1ci_nodeX_one, p1ci_nodeY_one]
  erw [hx, hy]
  rw [p1ci_glX2, p1ci_glY2]

variable {v₁ v₂}

/-- **The vector is fixed by the splicing projection over `(a₁, a₂)`** when `v₁`, `v₂` lie in
the splicing cores over `a₁`, `a₂`. -/
theorem p1ci_proj {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ)
    (h : ‖p1ccrPar (a₁, a₂)‖ < ntSpA1 C) (x : (ntEuSc C) 0)
    (hx : x.1 = p1ciTr1 C 0 v₁ + p1ciTr2 C 0 v₂)
    (hK₁ : SaK (p1csA1 C) C.δ C.h0 C.hmono isCutoff_stdCutoff a₁ v₁)
    (hK₂ : SaK (p1csA2 C) C.δ C.h0 C.hmono isCutoff_stdCutoff a₂ v₂) :
    ntProj C isCutoff_stdCutoff (p1ccrPar (a₁, a₂)) x = x := by
  refine (ntProj_eq_self_iff C isCutoff_stdCutoff h x).2 fun j ha k => ?_
  have hPK : ntSpPair C j k 0 x =
      ntPairE C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j) 0 k x.1 := rfl
  change saAntiL C.δ C.h0 C.hmono isCutoff_stdCutoff ha _ (ntSpPair C j k 0 x) = 0
  rw [hPK, hx]
  fin_cases j
  · erw [p1ci_pair_zero]
    have hk := hK₁ k
    rw [piSc_of_mem isCutoff_stdCutoff ⟨ha₁.1, ha₁.2⟩] at hk
    exact (Neck.piLvl_eq_self_iff C.δ C.h0 C.hmono isCutoff_stdCutoff _ _ 0 _).1 hk
  · erw [p1ci_pair_one]
    have hk := hK₂ k
    rw [piSc_of_mem isCutoff_stdCutoff ⟨ha₂.1, ha₂.2⟩] at hk
    exact (Neck.piLvl_eq_self_iff C.δ C.h0 C.hmono isCutoff_stdCutoff _ _ 0 _).1 hk

end Core

end GWMemoir
