import GWMemoir.GwIsoKWit

/-!
# The reinsertion `L_k` at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the space
`E = ℝ ⊕ H^{3+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{3+m,δ_m}(ℝ⁻ × S¹)`, pp. 49–50) and §3.1 (p. 68), for the
sphere with one nodal pair `{e₂, -e₂}` (`sphereNode`) and its automorphism `R(z) = 1/z`.

The node pair `P_k = gwIsoK_pair S j` reads the neck `j` in positive and the neck `πj` in negative
polar coordinates.  The reinsertion `L_k = gwIsoKI_ins S j` puts, for `x = (c, [u⁺], [u⁻])`,

* at the neck `j`, coordinate `k`: the block `(c, χ u⁺ - c (β - χ))` (`saLamX`);
* at the neck `πj`, coordinate `k`: the block `(c, χ u⁻(-s, -t) - c (β - χ))` (`saLamY`), the
  second half reflected back to positive coordinates;
* `0` at the disc blocks and at the other coordinates.

Here `χ(s) = β(s - σ)`, `β` the smooth transition.  Both necks lie on the one sphere and `j ≠ πj`
(`gwIsoKI_πn_ne`).

* `gwIsoKI_pair_ins`: `P_k(L_k x) = (c, [χ u⁺ - c (β - χ)], [(χ u⁻(-s,-t) - c (β - χ))(-s, -t)])`;
  `P_{k'}(L_k x) = 0` for `k' ≠ k`.
* **`gwIsoKI_anti_ins`**: for `R/2 ≥ σ + 3`, `⊖_a(P_k(L_k x)) = ⊖_a x` (the analogue of
  `saAnti_saIns`): `L_k` changes the node pair only on `s ≤ σ + 1`, resp. `s ≥ -σ - 1`.
* **`gwIsoKI_T_ins`**: `T(L_k x) = L_k(swap x)`, `T` the action of `R` on the blocks
  (`gwIso_Tlvl`) and `swap` the exchange of the two half-cylinders (`gwIsoK_swap`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff reflH Phi Van mulHL)

/-! ## 1. The two necks of the nodal pair -/

section Necks

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E} {A : SectionAtlas (E := E) sphereNode u}

omit [FiniteDimensional ℝ E] in
lemma gwIsoKI_node_cases (j : Fin A.nn) : A.node j = pt 2 ∨ A.node j = -pt 2 := by
  obtain ⟨q, hq, hx⟩ := A.node_nodal j
  rw [show q = s(pt 2, -pt 2) from hq] at hx
  exact Sym2.mem_iff.1 hx

omit [FiniteDimensional ℝ E] in
/-- `R` moves the nodal points: `x_{πj} = R x_j ≠ x_j`. -/
lemma gwIsoKI_node_πn_ne (S : gwIso_Sym A) (j : Fin A.nn) : A.node (S.πn j) ≠ A.node j := by
  rw [S.node_π]
  rcases gwIsoKI_node_cases j with h | h <;> rw [h]
  · rw [gwIso_R_pt2]; exact (pt_ne_neg 2).symm
  · rw [gwIso_R_neg_pt2]; exact pt_ne_neg 2

omit [FiniteDimensional ℝ E] in
lemma gwIsoKI_πn_ne (S : gwIso_Sym A) (j : Fin A.nn) : S.πn j ≠ j := fun h =>
  gwIsoKI_node_πn_ne S j (congrArg A.node h)

omit [FiniteDimensional ℝ E] in
/-- With injective nodal points, every neck is `j` or `πj`. -/
lemma gwIsoKI_neck_cases (S : gwIso_Sym A) (hinj : Injective A.node) (j j' : Fin A.nn) :
    j' = j ∨ j' = S.πn j := by
  have h1 := gwIsoKI_node_cases j'
  have h2 := gwIsoKI_node_cases j
  have h3 := gwIsoKI_node_cases (S.πn j)
  have h4 := gwIsoKI_node_πn_ne S j
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (hinj (h1.trans h2.symm))
  · rcases h3 with h3 | h3
    · exact Or.inr (hinj (h1.trans h3.symm))
    · exact absurd (h3.trans h2.symm) h4
  · rcases h3 with h3 | h3
    · exact absurd (h3.trans h2.symm) h4
    · exact Or.inr (hinj (h1.trans h3.symm))
  · exact Or.inl (hinj (h1.trans h2.symm))

end Necks

/-! ## 2. The reinsertion -/

section Ins

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E} {A : SectionAtlas (E := E) sphereNode u} (S : gwIso_Sym A) (j : Fin A.nn)
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {σ : ℝ} (hσ : 0 ≤ σ)
  (n : ℕ) (k : Fin (Module.finrank ℝ E))

/-- The neck block `(j', k')` of the reinsertion of coordinate `k`: `saLamX` at `j`, `saLamY` at
`πj`, `0` elsewhere. -/
def gwIsoKI_blk (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (Neck.scPair δ h0 hmono) n →L[ℝ] (Neck.scCylC δ h0 hmono) n :=
  if jk.2 = k then
    (if jk.1 = j then saLamX δ h0 hmono hσ n
    else if jk.1 = S.πn j then saLamY δ h0 hmono hσ n
    else 0)
  else 0

/-- **The reinsertion `L_k` at the self-node**, level `n`: `0` on the disc blocks. -/
def gwIsoKI_ins : (Neck.scPair δ h0 hmono) n →L[ℝ] (blocks A δ h0 hmono) n :=
  (0 : (Neck.scPair δ h0 hmono) n →L[ℝ] _).prod
    (ContinuousLinearMap.pi fun jk => gwIsoKI_blk S j δ h0 hmono hσ n k jk)

variable {δ h0 hmono}

lemma gwIsoKI_ins_fst (x : (Neck.scPair δ h0 hmono) n) :
    (gwIsoKI_ins S j δ h0 hmono hσ n k x).1 = 0 := rfl

lemma gwIsoKI_ins_j (x : (Neck.scPair δ h0 hmono) n) :
    (gwIsoKI_ins S j δ h0 hmono hσ n k x).2 (j, k) = saLamX δ h0 hmono hσ n x := by
  change gwIsoKI_blk S j δ h0 hmono hσ n k (j, k) x = _
  rw [gwIsoKI_blk, if_pos rfl, if_pos rfl]

lemma gwIsoKI_ins_πj (x : (Neck.scPair δ h0 hmono) n) :
    (gwIsoKI_ins S j δ h0 hmono hσ n k x).2 (S.πn j, k) = saLamY δ h0 hmono hσ n x := by
  change gwIsoKI_blk S j δ h0 hmono hσ n k (S.πn j, k) x = _
  rw [gwIsoKI_blk, if_pos rfl, if_neg (gwIsoKI_πn_ne S j), if_pos rfl]

lemma gwIsoKI_ins_other {j' : Fin A.nn} {k' : Fin (Module.finrank ℝ E)}
    (h : ¬ (k' = k ∧ (j' = j ∨ j' = S.πn j))) (x : (Neck.scPair δ h0 hmono) n) :
    (gwIsoKI_ins S j δ h0 hmono hσ n k x).2 (j', k') = 0 := by
  change gwIsoKI_blk S j δ h0 hmono hσ n k (j', k') x = _
  rw [gwIsoKI_blk]
  by_cases hk : k' = k
  · rw [if_pos hk]
    have hx : j' ≠ j := fun hx => h ⟨hk, Or.inl hx⟩
    have hy : j' ≠ S.πn j := fun hy => h ⟨hk, Or.inr hy⟩
    rw [if_neg hx, if_neg hy]; rfl
  · rw [if_neg hk]; rfl

/-- **The node pair of the reinsertion.** -/
lemma gwIsoKI_pair_ins (x : (Neck.scPair δ h0 hmono) n) :
    gwIsoK_pair S j δ h0 hmono n k (gwIsoKI_ins S j δ h0 hmono hσ n k x) =
      (x.1, gwIsoK_qP δ h0 hmono n (saLX δ h0 hmono hσ n x.2.1 - x.1 • saEP δ h0 hmono hσ n),
        gwIsoK_qN δ h0 hmono n
          (reflH 0 0 (saLY δ h0 hmono hσ n x.2.2 - x.1 • saEP δ h0 hmono hσ n))) := by
  rw [gwIsoK_pair_apply, gwIsoKI_ins_j, gwIsoKI_ins_πj]
  rfl

/-- For another coordinate the reinsertion has node pair `0`. -/
lemma gwIsoKI_pair_ins_other {k' : Fin (Module.finrank ℝ E)} (hk : k' ≠ k)
    (x : (Neck.scPair δ h0 hmono) n) :
    gwIsoK_pair S j δ h0 hmono n k' (gwIsoKI_ins S j δ h0 hmono hσ n k x) = 0 := by
  rw [gwIsoK_pair_apply, gwIsoKI_ins_other S j hσ n k (fun h => hk h.1),
    gwIsoKI_ins_other S j hσ n k (fun h => hk h.1)]
  change ((0 : ℝ), gwIsoK_qP δ h0 hmono n 0, gwIsoK_qN δ h0 hmono n (reflH 0 0 0)) = 0
  rw [map_zero, map_zero, map_zero]; rfl

end Ins

/-! ## 3. The anti-gluing does not see the reinsertion -/

section Anti

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E} {A : SectionAtlas (E := E) sphereNode u} (S : gwIso_Sym A) (j : Fin A.nn)
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (k : Fin (Module.finrank ℝ E))

local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)

/-- **The anti-gluing does not see the reinsertion at the self-node**: for `R/2 ≥ σ + 3`,
`⊖_a(P_k(L_k x)) = ⊖_a x` (the analogue of `saAnti_saIns`). -/
theorem gwIsoKI_anti_ins (hR : σ + 3 ≤ R / 2) (x : (Neck.scPair δ h0 hmono) 0) :
    (Phi δ h0 hmono hβ hR2 ϑ 0
      (gwIsoK_pair S j δ h0 hmono 0 k (gwIsoKI_ins S j δ h0 hmono hσ 0 k x))).2 =
      (Phi δ h0 hmono hβ hR2 ϑ 0 x).2 := by
  obtain ⟨c, p, r⟩ := x
  obtain ⟨u, rfl⟩ : ∃ u : H0, Neck.qPo 3 δ h0 hmono 0 u = p := Submodule.mkQ_surjective _ p
  obtain ⟨w, rfl⟩ : ∃ w : H0, Neck.qNo 3 δ h0 hmono 0 w = r := Submodule.mkQ_surjective _ r
  have hX : Van (Ioi (σ + 1)) (valCLM _ _ ((saLX δ h0 hmono hσ 0 (Neck.qPo 3 δ h0 hmono 0 u) -
      c • saEP δ h0 hmono hσ 0) - u)) := by
    rw [saLX_mk]
    have e : (mulHL _ (mult_reinsCut σ (3 + 0)) u - c • saEP δ h0 hmono hσ 0) - u =
        (mulHL _ (mult_reinsCut σ (3 + 0)) u - u) + -(c • saEP δ h0 hmono hσ 0) := by abel
    rw [e, map_add, map_neg, map_smul]
    exact Neck.van_add (van_mulHL_sub_self _ (fun s hs => reinsCut_one (le_of_lt hs)) u)
      (Neck.van_neg (Neck.van_smul c (van_saEP hσ δ h0 hmono 0)))
  have hY : Van (Iio (-σ - 1)) (valCLM _ _ (reflH 0 0 (saLY δ h0 hmono hσ 0
      (Neck.qNo 3 δ h0 hmono 0 w) - c • saEP δ h0 hmono hσ 0) - w)) := by
    rw [saLY_mk]
    have e : reflH 0 0 (mulHL _ (mult_reinsCut σ (3 + 0)) (reflH 0 0 w) -
        c • saEP δ h0 hmono hσ 0) - w = reflH 0 0 ((mulHL _ (mult_reinsCut σ (3 + 0))
          (reflH 0 0 w) - reflH 0 0 w) + -(c • saEP δ h0 hmono hσ 0)) := by
      rw [map_add, map_sub, map_neg, map_sub, Neck.reflH_reflH]; abel
    rw [e]
    refine Neck.van_reflH ?_ 0 0 fun s hs => by
      rw [mem_Iio] at hs; change σ + 1 < 0 - s; linarith
    rw [map_add, map_neg, map_smul]
    exact Neck.van_add (van_mulHL_sub_self _ (fun s hs => reinsCut_one (le_of_lt hs)) _)
      (Neck.van_neg (Neck.van_smul c (van_saEP hσ δ h0 hmono 0)))
  have e := congrArg (fun z => (Phi δ h0 hmono hβ hR2 ϑ 0 z).2)
    (gwIsoKI_pair_ins S j hσ 0 k (c, Neck.qPo 3 δ h0 hmono 0 u, Neck.qNo 3 δ h0 hmono 0 w))
  refine e.trans ?_
  exact Prod.ext (congrArg₂ (· + ·) (saTP_eq δ h0 hmono hR2 (by linarith) hX)
      (saTN_eq δ h0 hmono hR2 (by linarith) hY))
    (congrArg₂ (· + ·) (saBP_eq δ h0 hmono hβ hR2 (by linarith) hX)
      (saBN_eq δ h0 hmono hβ hR2 ϑ (by linarith) hY))

/-- For another coordinate the anti-gluing part of the node pair of the reinsertion is `0`. -/
lemma gwIsoKI_anti_ins_other {k' : Fin (Module.finrank ℝ E)} (hk : k' ≠ k)
    (x : (Neck.scPair δ h0 hmono) 0) :
    (Phi δ h0 hmono hβ hR2 ϑ 0
      (gwIsoK_pair S j δ h0 hmono 0 k' (gwIsoKI_ins S j δ h0 hmono hσ 0 k x))).2 = 0 := by
  rw [gwIsoKI_pair_ins_other S j hσ 0 k hk x, map_zero]; rfl

end Anti

/-! ## 4. The reinsertion and the action of `R` -/

section Swap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E} {A : SectionAtlas (E := E) sphereNode u} (S : gwIso_Sym A) (j : Fin A.nn)
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ)
  (k : Fin (Module.finrank ℝ E))

lemma gwIsoKI_LX_rNP (p : (Neck.scHalfNeg δ h0 hmono) n) :
    saLX δ h0 hmono hσ n (gwIsoK_rNP δ h0 hmono n p) = saLY δ h0 hmono hσ n p := by
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ p
  exact (saLX_mk δ h0 hmono hσ n (reflH 0 0 w)).trans (saLY_mk δ h0 hmono hσ n w).symm

lemma gwIsoKI_LY_rPN (p : (Neck.scHalfPos δ h0 hmono) n) :
    saLY δ h0 hmono hσ n (gwIsoK_rPN δ h0 hmono n p) = saLX δ h0 hmono hσ n p := by
  obtain ⟨w, rfl⟩ : ∃ w : H (3 + n) (Neck.δ_nonneg δ h0 hmono n), gwIsoK_qP δ h0 hmono n w = p :=
    Submodule.mkQ_surjective _ p
  refine (saLY_mk δ h0 hmono hσ n (reflH 0 0 w)).trans ?_
  rw [Neck.reflH_reflH]
  exact (saLX_mk δ h0 hmono hσ n w).symm

/-- `saLamX ∘ swap = saLamY`. -/
lemma gwIsoKI_lamX_swap (x : (Neck.scPair δ h0 hmono) n) :
    saLamX δ h0 hmono hσ n (gwIsoK_swap δ h0 hmono n x) = saLamY δ h0 hmono hσ n x := by
  rw [saLamX_apply, saLamY_apply]
  refine Prod.ext rfl ?_
  change saLX δ h0 hmono hσ n (gwIsoK_rNP δ h0 hmono n x.2.2) - x.1 • saEP δ h0 hmono hσ n = _
  rw [gwIsoKI_LX_rNP]

/-- `saLamY ∘ swap = saLamX`. -/
lemma gwIsoKI_lamY_swap (x : (Neck.scPair δ h0 hmono) n) :
    saLamY δ h0 hmono hσ n (gwIsoK_swap δ h0 hmono n x) = saLamX δ h0 hmono hσ n x := by
  rw [saLamX_apply, saLamY_apply]
  refine Prod.ext rfl ?_
  change saLY δ h0 hmono hσ n (gwIsoK_rPN δ h0 hmono n x.2.1) - x.1 • saEP δ h0 hmono hσ n = _
  rw [gwIsoKI_LY_rPN]

/-- **The action of `R` on the reinsertion**: `T(L_k x) = L_k(swap x)`. -/
theorem gwIsoKI_T_ins (x : (Neck.scPair δ h0 hmono) n) :
    gwIso_Tlvl A S δ h0 hmono n (gwIsoKI_ins S j δ h0 hmono hσ n k x) =
      gwIsoKI_ins S j δ h0 hmono hσ n k (gwIsoK_swap δ h0 hmono n x) := by
  refine Prod.ext (funext fun o => ?_) (funext fun ⟨j', k'⟩ => ?_)
  · change (gwIso_cc (A.center o.1)).op (3 + n) (Neck.δ_nonneg δ h0 hmono n) gwIso_b_smooth
      gwIso_b_supp (Neck.δ_nonneg δ h0 hmono n) 0 = 0
    exact map_zero _
  change (gwIsoKI_ins S j δ h0 hmono hσ n k x).2 (S.πn j', k') = _
  by_cases hk : k' = k
  · subst hk
    by_cases h1 : j' = j
    · subst h1
      rw [gwIsoKI_ins_πj, gwIsoKI_ins_j, gwIsoKI_lamX_swap]
    by_cases h2 : j' = S.πn j
    · subst h2
      rw [S.πn_πn, gwIsoKI_ins_j, gwIsoKI_ins_πj, gwIsoKI_lamY_swap]
    have h3 : ¬ (k' = k' ∧ (S.πn j' = j ∨ S.πn j' = S.πn j)) := by
      rintro ⟨-, h | h⟩
      · exact h2 (by rw [← h, S.πn_πn])
      · exact h1 (by rw [← S.πn_πn j', h, S.πn_πn])
    have h4 : ¬ (k' = k' ∧ (j' = j ∨ j' = S.πn j)) := by tauto
    rw [gwIsoKI_ins_other S j hσ n k' h3, gwIsoKI_ins_other S j hσ n k' h4]
  · rw [gwIsoKI_ins_other S j hσ n k (fun h => hk h.1),
      gwIsoKI_ins_other S j hσ n k (fun h => hk h.1)]

end Swap

end GWMemoir
