import GWMemoir.P1Hn12
import GWMemoir.P1Hh1

/-!
# The changes of target near two nodes, for the parameters of the glued surfaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §3.1 (pp. 63–70) and Theorem 1.12 (p. 9), for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])` at the centres `y ↦ M_{A(y)}(u₀(y))`.

`A`, `A'` are the parameters of two charts on the chain of three spheres.  On each of the three
spheres the change of target is `M_{A'(y)}⁻¹ M_{A(M_e y)}`.  For the parameters `p1hhC10`,
`p1hhC01`, `p1hhC11` on the glued surfaces the changes of target of the fibre maps are the ones
needed in `GWMemoir.p1hn12_geo00`, `p1hn12_geo01`, `p1hn12_geo10`, `p1hn12_geo11`:

* `p1hn13G`: the change of target on one sphere;
* `p1hn13_GT`: the change of target over `a₁ ≠ 0` as one family;
* `p1hn13_00A`, `p1hn13_00B`, `p1hn13_00C`: over `(0, 0)`;
* **`p1hn13_01`**: on the glued sphere `B ∼ C` over `a₁ = 0`;
* **`p1hn13_10`**, **`p1hn13_11`**: over `a₁ ≠ 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-- **The change of target on the sphere `v`**: `M_{A'(y)}⁻¹ M_{A(M_e y)}`. -/
def p1hn13G (A A' : P1hdTw chain3.X) (v : Fin (chain3.k + 1)) (e : p1Conf3) (y : S2) : HolAutS2 :=
  p1hnAut (p1hhCmp A v (p1Mob e y)) (p1hhCmp A' v y)

section Fam

variable {GA GB GC : S2 → HolAutS2} {a' : ℂ × ℂ}

/-- **The change of target over `a₁ ≠ 0`** is `g_A` read through the scaling on the part of the
first two spheres, and `G_C` beyond the second neck. -/
lemma p1hn13_GT (h : a'.1 ≠ 0) (l₁ : ‖a'.1‖ < 1 / 2) (l₂ : ‖a'.2‖ < 1 / 2) (z : S2) :
    p1hnGT (p1hnGP a'.1 GA GB) (p1hnGP a'.2 (fun z => GB (gwIso_R z)) GC) a'.1 z =
      p1hnGP a'.2 (fun y => p1hnGP a'.1 GA GB (p1byS2 a'.1 y)) GC z := by
  unfold p1hnGT
  split_ifs with hz
  · have hr : p1nsHt (gwIso_R z) = -p1nsHt z := p1bv_ht_R z
    have e : GB (gwIso_R z) = p1hnGP a'.1 GA GB (p1byS2 a'.1 z) := by
      rw [p1buc7_S_pt ⟨h, l₁⟩, ← p1hnGM_ne h]
      refine (p1hnGM_far l₁ (Or.inr ?_)).symm
      rw [(p1bz11_far_ht ⟨h, l₁⟩ (z := gwIso_R z) (by linarith)).2]
      exact zero_ne_one
    unfold p1hnGP at e ⊢
    split_ifs with k
    · exact e
    · rfl
  · rw [p1hnGP_far (p1buc10_far l₂ (by linarith [not_le.1 hz]))]

end Fam

section Values

variable {A A' : P1hdTw chain3.X} {ρ ρ' r : ℝ} (hA : P1hhFlat A ρ) (hA' : P1hhFlat A' ρ')
  {eA eB eC eE : p1Conf3} {a a' : ℂ × ℂ}

/-- Over `(0, 0)`, on `A`. -/
lemma p1hn13_00A (h : a'.1 = 0) (z : S2) :
    p1hnGP a'.1 (p1hn13G A A' 0 eA) (p1hn13G A A' 1 eB) z =
      p1hnAut (A.c (NTSph.comp chain3.k 0 (p1Mob eA z))) (A'.c (NTSph.comp chain3.k 0 z)) := by
  rw [p1hnGP_far (Or.inl h)]; rfl

/-- Over `(0, 0)`, on `B`, for a domain map which is the identity. -/
lemma p1hn13_00B (h : a'.2 = 0) (iB : ∀ y, p1Mob eB y = y) (z : S2) :
    p1hnGP a'.2 (fun y => p1hn13G A A' 1 eB (gwIso_R y)) (p1hn13G A A' 2 eC) (gwIso_R z) =
      p1hnAut (A.c (NTSph.comp chain3.k 1 z)) (A'.c (NTSph.comp chain3.k 1 z)) := by
  rw [p1hnGP_far (Or.inl h), gwIso_R_R, p1hn13G, iB]; rfl

/-- Over `a₂ = 0`, on `C`. -/
lemma p1hn13_00C (h : a'.2 = 0) (l₂ : ‖a'.2‖ < 1 / 2) (z : S2) :
    p1hnGM a'.2 (fun y => p1hn13G A A' 1 eB (gwIso_R y)) (p1hn13G A A' 2 eC) z =
      p1hnAut (A.c (NTSph.comp chain3.k 2 (p1Mob eC z))) (A'.c (NTSph.comp chain3.k 2 z)) := by
  rw [p1hnGM_far l₂ (Or.inl h)]; rfl

section Two

variable (hD : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ r →
    p1Mob eE y ≠ -pt 2 ∧ ‖nodeU_chart (p1Mob eE y)‖ ≤ ρ)
  (hD₂ : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ r →
    p1Mob eC y ≠ -pt 2 ∧ ‖nodeU_chart (p1Mob eC y)‖ ≤ ρ)
  (hc₂ : ∀ y, p1Mob eE (p1ng1Inv (nodeSa_c a'.2) y) = p1ng1Inv (nodeSa_c a.2) (p1Mob eC y))
  (hE : ∀ y, p1Mob eE (gwIso_R y) = gwIso_R (p1Mob eB y))

include hA hA' hD hD₂ hc₂ hE in
/-- **On the glued sphere `B ∼ C` over `a₁ = 0`**, in the coordinate of `B`. -/
theorem p1hn13_01 (h0' : a'.2 ≠ 0) (hh' : ‖a'.2‖ < 1 / 2)
    (h : Real.exp (-Real.pi * glLength a.2) ≤ ρ) (h' : Real.exp (-Real.pi * glLength a'.2) ≤ ρ')
    (hr : Real.exp (-Real.pi * glLength a'.2) ≤ r) (z : S2) :
    p1hnGP a'.2 (fun y => p1hn13G A A' 1 eB (gwIso_R y)) (p1hn13G A A' 2 eC) (gwIso_R z) =
      p1hnAut (p1hhC01 A a.2 (Sum.inr (p1Mob eB z))) (p1hhC01 A' a'.2 (Sum.inr z)) := by
  have hE' : ∀ y, gwIso_R (p1Mob eE y) = p1Mob eB (gwIso_R y) := fun y => by
    have k := hE (gwIso_R y)
    rw [gwIso_R_R] at k
    rw [k, gwIso_R_R]
  have e : (fun y => p1hn13G A A' 1 eB (gwIso_R y)) = fun y =>
      p1hnAut ((p1hhT2 A).c (Sum.inl (p1Mob eE y))) ((p1hhT2 A').c (Sum.inl y)) :=
    funext fun y => by
    rw [p1hhT2_inl, p1hhT2_inl, ← p1cg_R_eq_flip, ← p1cg_R_eq_flip, hE']; rfl
  rw [e]
  refine (p1hn10_GP hA.snd hA'.snd h0' hh' h h' hr hD hD₂ hc₂ (gwIso_R z)).trans ?_
  rw [p1hhC01_inr, p1hhC01_inr, hE]

variable {r₁ : ℝ} (hd : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ r₁ →
    p1Mob eA y ≠ -pt 2 ∧ ‖nodeU_chart (p1Mob eA y)‖ ≤ ρ)
  (hd₂ : ∀ y : S2, y ≠ -pt 2 → ‖nodeU_chart y‖ ≤ r₁ →
    p1Mob eB y ≠ -pt 2 ∧ ‖nodeU_chart (p1Mob eB y)‖ ≤ ρ)
  (hc₁ : ∀ y, p1Mob eA (p1ng1Inv (nodeSa_c a'.1) y) = p1ng1Inv (nodeSa_c a.1) (p1Mob eB y))
  (n₁ : a.1 ≠ 0) (n₁' : a'.1 ≠ 0) (l₁ : ‖a.1‖ < 1 / 2) (l₁' : ‖a'.1‖ < 1 / 2)
  (s₁ : Real.exp (-Real.pi * glLength a.1) ≤ ρ) (s₁' : Real.exp (-Real.pi * glLength a'.1) ≤ ρ')
  (sr₁ : Real.exp (-Real.pi * glLength a'.1) ≤ r₁)

include hc₁ hE n₁ n₁' l₁ l₁' in
/-- The domain maps on the first two spheres and the scalings. -/
lemma p1hn13_Sc (y : S2) : p1Mob eA (p1byS2 a'.1 y) = p1byS2 a.1 (p1Mob eE y) := by
  have k1 : gwIso_R (p1Mob eE y) = p1Mob eB (gwIso_R y) := by
    have k := hE (gwIso_R y)
    rw [gwIso_R_R] at k
    rw [k, gwIso_R_R]
  rw [p1buc7_S_pt ⟨n₁', l₁'⟩, p1buc7_S_pt ⟨n₁, l₁⟩, k1, p1bx19_I ⟨n₁', l₁'⟩, p1bx19_I ⟨n₁, l₁⟩,
    sdnl_cZ_eq n₁, sdnl_cZ_eq n₁', hc₁]

include hA hA' hd hd₂ hc₁ hE n₁ n₁' l₁ l₁' s₁ s₁' sr₁ in
/-- The change of target on the first sphere over `a₁ ≠ 0`, for the parameters `p1hhC10`. -/
lemma p1hn13_A10 (y : S2) :
    p1hnGP a'.1 (p1hn13G A A' 0 eA) (p1hn13G A A' 1 eB) (p1byS2 a'.1 y) =
      p1hnAut (p1hhC10 A a.1 (Sum.inl (p1Mob eE y))) (p1hhC10 A' a'.1 (Sum.inl y)) := by
  refine (p1hn10_GP hA.fst hA'.fst n₁' l₁' s₁ s₁' sr₁ hd hd₂ hc₁ (p1byS2 a'.1 y)).trans ?_
  rw [p1hn13_Sc hE hc₁ n₁ n₁' l₁ l₁']; rfl

include hA hA' hd hd₂ hc₁ hE n₁ n₁' l₁ l₁' s₁ s₁' sr₁ in
/-- **On the first sphere over `(a₁, 0)`.** -/
theorem p1hn13_10 (h0 : a'.2 = 0) (l₂ : ‖a'.2‖ < 1 / 2) (z : S2) :
    p1hnGT (p1hnGP a'.1 (p1hn13G A A' 0 eA) (p1hn13G A A' 1 eB))
        (p1hnGP a'.2 (fun y => p1hn13G A A' 1 eB (gwIso_R y)) (p1hn13G A A' 2 eC)) a'.1 z =
      p1hnAut (p1hhC10 A a.1 (Sum.inl (p1Mob eE z))) (p1hhC10 A' a'.1 (Sum.inl z)) := by
  rw [p1hn13_GT n₁' l₁' l₂, p1hnGP_far (Or.inl h0)]
  exact p1hn13_A10 hA hA' hE hd hd₂ hc₁ n₁ n₁' l₁ l₁' s₁ s₁' sr₁ z

/-- `|c(b)| ≤ 1`. -/
lemma p1hn13_c_le {b : ℂ} (h0 : b ≠ 0) (hb : ‖b‖ < 1 / 2) : ‖nodeSa_c b‖ ≤ 1 := by
  refine (p1hf_norm_c_lt b).le.trans ?_
  have h : Real.exp (-Real.pi * glLength b) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := four_lt_glLength h0 hb
    nlinarith [Real.pi_pos]
  exact pow_le_one₀ (Real.exp_pos _).le h

include hA hA' hD hD₂ hc₂ hd hd₂ hc₁ hE n₁ n₁' l₁ l₁' s₁ s₁' sr₁ in
/-- **On the sphere over `(a₁, a₂)`.** -/
theorem p1hn13_11 (h0' : a'.2 ≠ 0) (l₂ : ‖a'.2‖ < 1 / 2)
    (h : Real.exp (-Real.pi * glLength a.2) ≤ ρ) (h' : Real.exp (-Real.pi * glLength a'.2) ≤ ρ')
    (hr : Real.exp (-Real.pi * glLength a'.2) ≤ r) (z : S2) :
    p1hnGT (p1hnGP a'.1 (p1hn13G A A' 0 eA) (p1hn13G A A' 1 eB))
        (p1hnGP a'.2 (fun y => p1hn13G A A' 1 eB (gwIso_R y)) (p1hn13G A A' 2 eC)) a'.1 z =
      p1hnAut (p1hhC11 A a.1 a.2 (p1Mob eE z)) (p1hhC11 A' a'.1 a'.2 z) := by
  rw [p1hn13_GT n₁' l₁' l₂]
  have e : (fun y => p1hnGP a'.1 (p1hn13G A A' 0 eA) (p1hn13G A A' 1 eB) (p1byS2 a'.1 y)) = fun y =>
      p1hnAut ((p1hhT10 hA s₁).c (Sum.inl (p1Mob eE y))) ((p1hhT10 hA' s₁').c (Sum.inl y)) :=
    funext fun y => p1hn13_A10 hA hA' hE hd hd₂ hc₁ n₁ n₁' l₁ l₁' s₁ s₁' sr₁ y
  rw [e, p1hhC11_eq hA s₁, p1hhC11_eq hA' s₁']
  exact p1hn10_GP (p1hh_flat10 hA s₁ (p1hn13_c_le n₁ l₁))
    (p1hh_flat10 hA' s₁' (p1hn13_c_le n₁' l₁')) h0' l₂ h h' hr hD hD₂ hc₂ z

end Two

end Values

end GWMemoir
