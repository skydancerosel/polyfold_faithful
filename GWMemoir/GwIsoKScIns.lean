import GWMemoir.GwIsoKProjWit

/-!
# The node pair and the reinsertion at the self-node on every level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the space
`E = ℝ ⊕ H^{3+m,δ_m}(ℝ⁺ × S¹) ⊕ H^{3+m,δ_m}(ℝ⁻ × S¹)`, pp. 49–50) and §3.1 (p. 66), for the
sphere with one nodal pair `{e₂, -e₂}` (`sphereNode`) and `R(z) = 1/z`.

The node pair `P_k = gwIsoK_pair S j` and the reinsertion `L_k = gwIsoKI_ins S j` are defined on
every level `n` of the scales.  As at two spheres (`saIns_incl`, `nodePairE_incl`):

* `gwIsoKI_ins_incl`, `gwIsoKI_toBase_ins`: `L_k` commutes with the inclusions of the levels;
* `gwIsoK_pair_incl`, `gwIsoK_pair_toBase`: so does `P_k`;
* **`gwIsoKI_ins_mem_lvl`**: on an atlas with `gwIsoKI_Far` and for the cut `σ = gwIsoKI_sig`,
  `L_k` maps level `n` of `E` into level `n` of `H^{3,δ₀}_c`, i.e. into the sections of class
  `(3 + n, δ_n)` (`gwIsoKI_ins_mem` through the inclusions).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (reflH)

section Levels

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E} {A : SectionAtlas (E := E) sphereNode u} (S : gwIso_Sym A) (j : Fin A.nn)
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {σ : ℝ} (hσ : 0 ≤ σ)
  (k : Fin (Module.finrank ℝ E))

omit [FiniteDimensional ℝ E] in
lemma gwIsoKI_blocks_incl_snd (m : ℕ) (x : (blocks A δ h0 hmono) (m + 1))
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    ((blocks A δ h0 hmono).incl m x).2 jk = (Neck.scCylC δ h0 hmono).incl m (x.2 jk) :=
  rfl

/-- **The reinsertion at the self-node commutes with the inclusions.** -/
theorem gwIsoKI_ins_incl (m : ℕ) (x : (Neck.scPair δ h0 hmono) (m + 1)) :
    (blocks A δ h0 hmono).incl m (gwIsoKI_ins S j δ h0 hmono hσ (m + 1) k x) =
      gwIsoKI_ins S j δ h0 hmono hσ m k ((Neck.scPair δ h0 hmono).incl m x) := by
  refine Prod.ext ?_ (funext fun ⟨j', k'⟩ => ?_)
  · change ((finPiSc fun _ : Fin A.nd × Fin (Module.finrank ℝ E) =>
      Neck.scCyl δ h0 hmono).incl m) 0 = 0
    exact map_zero _
  rw [gwIsoKI_blocks_incl_snd]
  by_cases hk : k' = k
  · subst hk
    by_cases hx : j' = j
    · subst hx
      rw [gwIsoKI_ins_j, gwIsoKI_ins_j, saLamX_incl]
    by_cases hy : j' = S.πn j
    · subst hy
      rw [gwIsoKI_ins_πj, gwIsoKI_ins_πj, saLamY_incl]
    · have h : ¬ (k' = k' ∧ (j' = j ∨ j' = S.πn j)) := by tauto
      rw [gwIsoKI_ins_other S j hσ _ _ h, gwIsoKI_ins_other S j hσ _ _ h, map_zero]
  · have h : ¬ (k' = k ∧ (j' = j ∨ j' = S.πn j)) := fun h' => hk h'.1
    rw [gwIsoKI_ins_other S j hσ _ _ h, gwIsoKI_ins_other S j hσ _ _ h, map_zero]

/-- The reinsertion on level `n` lies over the reinsertion on level `0`. -/
theorem gwIsoKI_toBase_ins (n : ℕ) (x : (Neck.scPair δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (gwIsoKI_ins S j δ h0 hmono hσ n k x) =
      gwIsoKI_ins S j δ h0 hmono hσ 0 k ((Neck.scPair δ h0 hmono).toBase n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (blocks A δ h0 hmono).toBase n
        ((blocks A δ h0 hmono).incl n (gwIsoKI_ins S j δ h0 hmono hσ (n + 1) k x)) = _
    rw [gwIsoKI_ins_incl, ih]
    rfl

/-- **The node pair at the self-node commutes with the inclusions.** -/
theorem gwIsoK_pair_incl (m : ℕ) (y : (blocks A δ h0 hmono) (m + 1)) :
    (Neck.scPair δ h0 hmono).incl m (gwIsoK_pair S j δ h0 hmono (m + 1) k y) =
      gwIsoK_pair S j δ h0 hmono m k ((blocks A δ h0 hmono).incl m y) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change gwIsoK_qP δ h0 hmono m ((Neck.scCyl δ h0 hmono).incl m
        (gwIsoK_wL δ h0 hmono (m + 1) (j, k) y)) =
      gwIsoK_qP δ h0 hmono m (gwIsoK_wL δ h0 hmono m (j, k) ((blocks A δ h0 hmono).incl m y))
    exact congrArg _ (valCLM_injective rfl)
  · change gwIsoK_qN δ h0 hmono m ((Neck.scCyl δ h0 hmono).incl m
        (reflH 0 0 (gwIsoK_wL δ h0 hmono (m + 1) (S.πn j, k) y))) =
      gwIsoK_qN δ h0 hmono m (reflH 0 0 (gwIsoK_wL δ h0 hmono m (S.πn j, k)
        ((blocks A δ h0 hmono).incl m y)))
    exact congrArg _ (valCLM_injective rfl)

/-- The node pair on level `n` lies over the node pair on level `0`. -/
theorem gwIsoK_pair_toBase (n : ℕ) (y : (blocks A δ h0 hmono) n) :
    (Neck.scPair δ h0 hmono).toBase n (gwIsoK_pair S j δ h0 hmono n k y) =
      gwIsoK_pair S j δ h0 hmono 0 k ((blocks A δ h0 hmono).toBase n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Neck.scPair δ h0 hmono).toBase n
        ((Neck.scPair δ h0 hmono).incl n (gwIsoK_pair S j δ h0 hmono (n + 1) k y)) = _
    rw [gwIsoK_pair_incl, ih]
    rfl

variable (hF : gwIsoKI_Far A)

/-- **The reinsertion maps level `n` of `E` into level `n` of `H^{3,δ₀}_c`**, for the cut
`σ = gwIsoKI_sig`. -/
theorem gwIsoKI_ins_mem_lvl (n : ℕ) (x : (Neck.scPair δ h0 hmono) n) :
    gwIsoKI_ins S j δ h0 hmono (gwIsoKI_sig_nonneg hF) n k x ∈
      (blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n := by
  rw [ScBanach.mem_levelSub, gwIsoKI_toBase_ins]
  exact gwIsoKI_ins_mem S j hF k _

end Levels

end GWMemoir
