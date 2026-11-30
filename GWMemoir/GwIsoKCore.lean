import GWMemoir.GwIsoKSwap
import GWMemoir.GwIsoSc2Smooth

/-!
# The splicing core at the self-node and its `ℤ/2`-invariance

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the splicing core
`K = {(a, η) | π_a(η) = η}` of p. 68, the action of Definition 3.11) and §2.4 (Theorem 2.49), for
the sphere with one nodal pair `{e₂, -e₂}` (`sphereNode`) and its automorphism `R(z) = 1/z`.

Both half-cylinders of the nodal pair lie on the one sphere.  An atlas of semi-norms with an
`R`-symmetry (`gwIso_Sym`, witness `gwIso2_exists_atlas`) has its neck charts at `e₂` and `-e₂`
exchanged by `R`; we take positive polar coordinates at the neck `j` and read the neck `πj` in
negative ones, as the memoir does at a nodal pair (p. 43).

* `gwIsoK_pair S j n k`: the node pair `(c, r⁺, r⁻)` of a tuple, coordinate `k`: the constant of
  the neck `j`, its remainder on `ℝ⁺ × S¹`, and the remainder of the neck `πj` read at
  `(-s', -t')` on `ℝ⁻ × S¹`.  The existing gluing and anti-gluing operators act on it.
* `gwIsoK_K S j hβ`: **the splicing core** `{(a, v) | |a| < 1/2, v ∈ H^{3,δ₀}_c,
  π_a(P_k v) = P_k v for every k}`, `π_a` the projection of Theorem 2.49 on the node pair
  (`π₀ = id`).  For `a ≠ 0` its points are those with `⊖_a(P_k v) = 0` (`gwIsoK_K_iff_anti`).
* `gwIsoK_K_rev`: the core does not depend on which point of the nodal pair carries the
  positive coordinates.

## Invariance

`R` fixes the gluing parameter (`gwIso_chi_R`, Definition 3.11: `g ∗ (a, η) = (a, η ∘ g⁻¹)`), and
on the tuples it exchanges the two necks (`gwIso_Tlvl`).  So `P_k(T v) = swap(P_k v)` on
`H^{3,δ₀}_c` (`gwIsoK_pair_T`), and `π_a` commutes with the exchange (`gwIsoK_piSc_swap`):

* **`gwIsoK_piA_T`**: `π_a(P_k(T v)) = swap(π_a(P_k v))`;
* **`gwIsoK_K_T_iff`**, **`gwIsoK_K_actG`**: `(a, v) ∈ K ↔ (a, T v) ∈ K`, and every element of
  `ℤ/2` maps the core into itself through the action of `GWMemoir.GwIsoScOp`.

## Witnesses

* `gwIsoK_witness_zero`: over `a = 0` the core contains a vector `v ≠ 0` with `T v = -v ≠ v`;
* `gwIsoK_witness_const`: over every `a` with `|a| < 1/2`, `a ≠ 0` included, the constant
  sections are non-zero points of the core, fixed by `R`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff reflH reflH_reflH piSc piLvl Phi piLvl_eq_self_iff)

/-! ## 1. The node pair at the self-node -/

section Pair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E} {A : SectionAtlas (E := E) sphereNode u} (S : gwIso_Sym A) (j : Fin A.nn)
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The neck remainder `(j, k)` on level `n`. -/
def gwIsoK_wL (n : ℕ) (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.proj jk).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The neck constant `(j, k)` on level `n`. -/
def gwIsoK_cL (n : ℕ) (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.proj jk).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The node pair, typed in `ℝ × H(ℝ⁺ × S¹) × H(ℝ⁻ × S¹)`. -/
def gwIsoK_pairE (n : ℕ) (k : Fin (Module.finrank ℝ E)) : (blocks A δ h0 hmono) n →L[ℝ]
    ℝ × (Neck.scHalfPos δ h0 hmono) n × (Neck.scHalfNeg δ h0 hmono) n :=
  (gwIsoK_cL (A := A) δ h0 hmono n (j, k)).prod
    (((gwIsoK_qP δ h0 hmono n).comp (gwIsoK_wL (A := A) δ h0 hmono n (j, k))).prod
      ((gwIsoK_qN δ h0 hmono n).comp
        ((reflH 0 0).comp (gwIsoK_wL (A := A) δ h0 hmono n (S.πn j, k)))))

/-- **The node pair at the self-node**, level `n`, coordinate `k`: the constant of the neck `j`,
its remainder `r⁺` on `ℝ⁺ × S¹`, and `r⁻(s', t') = w_{πj,k}(-s', -t')` on `ℝ⁻ × S¹`. -/
def gwIsoK_pair (n : ℕ) (k : Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] (Neck.scPair δ h0 hmono) n :=
  gwIsoK_pairE S j δ h0 hmono n k

variable {δ h0 hmono}

lemma gwIsoK_pair_apply (n : ℕ) (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    gwIsoK_pair S j δ h0 hmono n k v = ((v.2 (j, k)).1, gwIsoK_qP δ h0 hmono n (v.2 (j, k)).2,
      gwIsoK_qN δ h0 hmono n (reflH 0 0 (v.2 (S.πn j, k)).2)) := rfl

/-- The pair of `T v` at `j` is the pair of `v` at `πj`. -/
lemma gwIsoK_pair_T_eq (n : ℕ) (k : Fin (Module.finrank ℝ E)) (v : (blocks A δ h0 hmono) n) :
    gwIsoK_pair S j δ h0 hmono n k (gwIso_Tlvl A S δ h0 hmono n v) =
      gwIsoK_pair S (S.πn j) δ h0 hmono n k v := by
  rw [gwIsoK_pair_apply, gwIsoK_pair_apply]
  change (((v.2 (S.πn j, k)).1, gwIsoK_qP δ h0 hmono n (v.2 (S.πn j, k)).2,
    gwIsoK_qN δ h0 hmono n (reflH 0 0 (v.2 (S.πn (S.πn j), k)).2)) : (Neck.scPair δ h0 hmono) n) =
    _
  rfl

/-- `{x_j, x_{πj}} = {e₂, -e₂}` is the nodal pair. -/
lemma gwIsoK_mem_nodes : s(A.node j, A.node (S.πn j)) ∈ sphereNode.nodes := by
  obtain ⟨q, hq, hx⟩ := A.node_nodal j
  have hq' : q = s(pt 2, -pt 2) := hq
  rw [hq'] at hx hq
  rw [S.node_π]
  rcases Sym2.mem_iff.1 hx with h | h
  · rw [h, gwIso_R_pt2]; exact hq
  · rw [h, gwIso_R_neg_pt2]
    have e : (s(-pt 2, pt 2) : Sym2 sphereNode.S) = s(pt 2, -pt 2) := Sym2.eq_swap
    rwa [e]

/-- **The two constants agree on `H^{3,δ₀}_c`** (the values at `e₂` and `-e₂` match). -/
theorem gwIsoK_const_eq {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono)
    (k : Fin (Module.finrank ℝ E)) : (v.2 (S.πn j, k)).1 = (v.2 (j, k)).1 := by
  have hc : IsClosed {v : (blocks A δ h0 hmono) 0 |
      gwIsoK_cL (A := A) δ h0 hmono 0 (S.πn j, k) v = gwIsoK_cL (A := A) δ h0 hmono 0 (j, k) v} :=
    isClosed_eq (gwIsoK_cL (A := A) δ h0 hmono 0 (S.πn j, k)).continuous
      (gwIsoK_cL (A := A) δ h0 hmono 0 (j, k)).continuous
  have hsub : (sectionsSub A δ h0 hmono : Set _) ⊆ {v : (blocks A δ h0 hmono) 0 |
      gwIsoK_cL (A := A) δ h0 hmono 0 (S.πn j, k) v =
        gwIsoK_cL (A := A) δ h0 hmono 0 (j, k) v} := by
    rintro w ⟨η, -, hm, hr⟩
    change (neckBlock w (S.πn j) k).1 = (neckBlock w j k).1
    rw [(hr.2 _ k).1, (hr.2 _ k).1]
    simp only [neckConst]
    rw [hm (A.node j) (A.node (S.πn j)) (gwIsoK_mem_nodes S j)]
  have hv' : v ∈ closure (sectionsSub A δ h0 hmono : Set _) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  exact closure_minimal hsub hc hv'

/-- **On `H^{3,δ₀}_c` the action of `R` exchanges the half-cylinders of the node pair**:
`P_k(T v) = swap(P_k v)`. -/
theorem gwIsoK_pair_T {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono)
    (k : Fin (Module.finrank ℝ E)) :
    gwIsoK_pair S j δ h0 hmono 0 k (gwIso_Tlvl A S δ h0 hmono 0 v) =
      gwIsoK_swap δ h0 hmono 0 (gwIsoK_pair S j δ h0 hmono 0 k v) := by
  rw [gwIsoK_pair_T_eq, gwIsoK_pair_apply, gwIsoK_pair_apply]
  refine Prod.ext (gwIsoK_const_eq S j hv k) (Prod.ext ?_ ?_)
  · exact congrArg (gwIsoK_qP δ h0 hmono 0) (reflH_reflH (m := 3 + 0)
      (hδ := Neck.δ_nonneg δ h0 hmono 0) 0 0 (v.2 (S.πn j, k)).2).symm
  · change gwIsoK_qN δ h0 hmono 0 (reflH 0 0 (v.2 (S.πn (S.πn j), k)).2) = _
    rw [S.πn_πn]
    rfl

end Pair

/-! ## 2. The splicing core -/

section Core

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {u : S2 → E} {A : SectionAtlas (E := E) sphereNode u} (S : gwIso_Sym A) (j : Fin A.nn)
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)

variable (δ h0 hmono) in
/-- **The splicing core at the self-node** (Memoir p. 68): `|a| < 1/2`, `v ∈ H^{3,δ₀}_c`, and
`π_a` is the identity on every node pair of `v`. -/
def gwIsoK_K : Set (ℂ × (blocks A δ h0 hmono) 0) :=
  {p | ‖p.1‖ < 1 / 2 ∧ p.2 ∈ sectionSpace A δ h0 hmono ∧
    ∀ k, piSc δ h0 hmono hβ (p.1, gwIsoK_pair S j δ h0 hmono 0 k p.2) =
      gwIsoK_pair S j δ h0 hmono 0 k p.2}

/-- Over `a = 0` (`π₀ = id`) the core is all of `H^{3,δ₀}_c`. -/
theorem gwIsoK_K_zero (v : (blocks A δ h0 hmono) 0) :
    ((0 : ℂ), v) ∈ gwIsoK_K S j δ h0 hmono hβ ↔ v ∈ sectionSpace A δ h0 hmono := by
  refine ⟨fun h => h.2.1, fun h => ⟨by norm_num, h, fun k => Neck.piSc_zero δ h0 hmono hβ _⟩⟩

/-- **For `0 < |a| < 1/2` the points of the core are those with `⊖_a(P_k v) = 0`.** -/
theorem gwIsoK_K_iff_anti {a : ℂ} (ha : a ≠ 0) (h2 : ‖a‖ < 1 / 2)
    (v : (blocks A δ h0 hmono) 0) :
    (a, v) ∈ gwIsoK_K S j δ h0 hmono hβ ↔ v ∈ sectionSpace A δ h0 hmono ∧
      ∀ k, (Phi δ h0 hmono hβ (Neck.two_le_glLength ha h2) (Neck.glTwist a) 0
        (gwIsoK_pair S j δ h0 hmono 0 k v)).2 = 0 := by
  have e : ∀ x, piSc δ h0 hmono hβ (a, x) =
      piLvl δ h0 hmono hβ (Neck.two_le_glLength ha h2) (Neck.glTwist a) 0 x := fun x => by
    simp only [piSc, dif_pos (show a ≠ 0 ∧ ‖a‖ < 1 / 2 from ⟨ha, h2⟩)]
  simp only [gwIsoK_K, mem_ofPred_eq, e, piLvl_eq_self_iff, and_iff_right h2]

/-- **The splicing projection commutes with the action of `R`**: `π_a(P_k(T v)) =
swap(π_a(P_k v))` for `v ∈ H^{3,δ₀}_c` and every `a`. -/
theorem gwIsoK_piA_T (a : ℂ) {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono)
    (k : Fin (Module.finrank ℝ E)) :
    piSc δ h0 hmono hβ (a, gwIsoK_pair S j δ h0 hmono 0 k (gwIso_Tlvl A S δ h0 hmono 0 v)) =
      gwIsoK_swap δ h0 hmono 0 (piSc δ h0 hmono hβ (a, gwIsoK_pair S j δ h0 hmono 0 k v)) := by
  rw [gwIsoK_pair_T S j hv, gwIsoK_piSc_swap]

/-- **The core is invariant under `R`.** -/
theorem gwIsoK_K_T {a : ℂ} {v : (blocks A δ h0 hmono) 0}
    (h : (a, v) ∈ gwIsoK_K S j δ h0 hmono hβ) :
    (a, gwIso_Tlvl A S δ h0 hmono 0 v) ∈ gwIsoK_K S j δ h0 hmono hβ := by
  obtain ⟨ha, hv, hk⟩ := h
  refine ⟨ha, gwIso_T_mem_space hv, fun k => ?_⟩
  change piSc δ h0 hmono hβ (a, gwIsoK_pair S j δ h0 hmono 0 k (gwIso_Tlvl A S δ h0 hmono 0 v)) =
    gwIsoK_pair S j δ h0 hmono 0 k (gwIso_Tlvl A S δ h0 hmono 0 v)
  rw [gwIsoK_pair_T S j hv, gwIsoK_piSc_swap_iff]
  exact hk k

theorem gwIsoK_K_T_iff (a : ℂ) {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    (a, gwIso_Tlvl A S δ h0 hmono 0 v) ∈ gwIsoK_K S j δ h0 hmono hβ ↔
      (a, v) ∈ gwIsoK_K S j δ h0 hmono hβ := by
  refine ⟨fun h => ?_, gwIsoK_K_T S j hβ⟩
  have := gwIsoK_K_T S j hβ h
  rwa [gwIso_T_T_space hv] at this

/-- **The core does not depend on which point of the nodal pair carries the positive
coordinates.** -/
theorem gwIsoK_K_rev : gwIsoK_K S (S.πn j) δ h0 hmono hβ = gwIsoK_K S j δ h0 hmono hβ := by
  ext ⟨a, v⟩
  refine ⟨fun ⟨ha, hv, hk⟩ => ⟨ha, hv, fun k => ?_⟩, fun ⟨ha, hv, hk⟩ => ⟨ha, hv, fun k => ?_⟩⟩
  · have := hk k
    change piSc δ h0 hmono hβ (a, gwIsoK_pair S (S.πn j) δ h0 hmono 0 k v) =
      gwIsoK_pair S (S.πn j) δ h0 hmono 0 k v at this
    rw [← gwIsoK_pair_T_eq, gwIsoK_pair_T S j hv, gwIsoK_piSc_swap_iff] at this
    exact this
  · change piSc δ h0 hmono hβ (a, gwIsoK_pair S (S.πn j) δ h0 hmono 0 k v) =
      gwIsoK_pair S (S.πn j) δ h0 hmono 0 k v
    rw [← gwIsoK_pair_T_eq, gwIsoK_pair_T S j hv, gwIsoK_piSc_swap_iff]
    exact hk k

/-- **Every element of `ℤ/2 = Aut(u)` maps the core into itself**, acting through
`gwIso_actG` on `H^{3,δ₀}_c` and trivially on `a`. -/
theorem gwIsoK_K_actG (g : Multiplicative (ZMod 2)) (a : ℂ)
    (x : (sectionScale A δ h0 hmono) 0) :
    (a, (gwIso_actG A S δ h0 hmono g 0 x).1) ∈ gwIsoK_K S j δ h0 hmono hβ ↔
      (a, x.1) ∈ gwIsoK_K S j δ h0 hmono hβ := by
  have hx : x.1 ∈ sectionSpace A δ h0 hmono := (ScBanach.mem_levelSub _).1 x.2
  rcases gwIso_actG_cases A S δ h0 hmono g 0 with ⟨-, eg⟩ | ⟨-, eg⟩
  · rw [eg]; rfl
  · rw [eg]
    have e : (gwIso_act A S δ h0 hmono 0 x).1 = gwIso_Tlvl A S δ h0 hmono 0 x.1 := by
      change gwIso_TSc A S δ h0 hmono 0 x.1 = _
      rw [gwIso_TSc_zero]
    rw [e]
    exact gwIsoK_K_T_iff S j hβ a hx

end Core

/-! ## 3. Witnesses -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma gwIsoK_exists_neck {u : S2 → E} (A : SectionAtlas (E := E) sphereNode u) :
    Nonempty (Fin A.nn) :=
  ⟨(A.nodal_node s(pt 2, -pt 2) rfl (pt 2) (Sym2.mem_mk_left _ _)).choose⟩

/-- **Witness over `a = 0`**: for every `u` and every cut-off, the core contains a vector `v ≠ 0`
moved by `R` (`T v = -v ≠ v`), together with `T v`. -/
theorem gwIsoK_witness_zero (u : S2 → E) (e : E) (he : e ≠ 0) :
    ∃ A : SectionAtlas (E := E) sphereNode u, ∃ S : gwIso_Sym A, ∃ j : Fin A.nn,
      ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ), δ 0 < 2 * Real.pi →
      ∀ {β : ℝ → ℝ} (hβ : IsCutoff β), ∃ v,
        ((0 : ℂ), v) ∈ gwIsoK_K S j δ h0 hmono hβ ∧ v ≠ 0 ∧
        ((0 : ℂ), gwIso_Tlvl A S δ h0 hmono 0 v) ∈ gwIsoK_K S j δ h0 hmono hβ ∧
        gwIso_Tlvl A S δ h0 hmono 0 v = -v ∧ gwIso_Tlvl A S δ h0 hmono 0 v ≠ v := by
  obtain ⟨A, S, hw⟩ := gwIso2_witness_moved u e he
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  refine ⟨A, S, j, fun δ h0 hmono hδ β hβ => ?_⟩
  obtain ⟨v, hv, hv0, hT, hne⟩ := hw δ h0 hmono hδ
  have hK : ((0 : ℂ), v) ∈ gwIsoK_K S j δ h0 hmono hβ := (gwIsoK_K_zero S j hβ v).2 hv
  exact ⟨v, hK, hv0, gwIsoK_K_T S j hβ hK, hT, hne⟩

/-- A pair with vanishing remainders has anti-gluing part `0`. -/
lemma gwIsoK_anti_of_const {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ}
    (hβ : IsCutoff β) {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ) (x : (Neck.scPair δ h0 hmono) 0)
    (hP : Neck.prP δ h0 hmono 0 x = 0) (hN : Neck.prN δ h0 hmono 0 x = 0) :
    (Phi δ h0 hmono hβ hR2 ϑ 0 x).2 = 0 := by
  change (((Neck.TP δ h0 hmono hR2 0).comp (Neck.prP δ h0 hmono 0) +
      (Neck.TN δ h0 hmono hR2 0).comp (Neck.prN δ h0 hmono 0)) x,
    ((Neck.BP δ h0 hmono hβ hR2 0).comp (Neck.prP δ h0 hmono 0) +
      (Neck.BN δ h0 hmono hβ hR2 ϑ 0).comp (Neck.prN δ h0 hmono 0)) x) = 0
  simp only [add_apply, ContinuousLinearMap.comp_apply, hP, hN, map_zero,
    add_zero]
  rfl

/-- **Witness for every `a`**: along the constant map, the constant section `e ≠ 0` gives a
non-zero point `(a, v)` of the core over every `a` with `|a| < 1/2`, and `R` fixes it. -/
theorem gwIsoK_witness_const (e : E) (he : e ≠ 0) :
    ∃ A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E)), ∃ S : gwIso_Sym A,
      ∃ j : Fin A.nn, ∀ (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
        {β : ℝ → ℝ} (hβ : IsCutoff β) (a : ℂ), ‖a‖ < 1 / 2 →
        (a, constBlocks A δ h0 hmono e) ∈ gwIsoK_K S j δ h0 hmono hβ ∧
        constBlocks A δ h0 hmono e ≠ 0 ∧
        gwIso_Tlvl A S δ h0 hmono 0 (constBlocks A δ h0 hmono e) = constBlocks A δ h0 hmono e := by
  obtain ⟨A, S, hw⟩ := gwIso_witness_scale e he
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  refine ⟨A, S, j, fun δ h0 hmono β hβ a ha => ?_⟩
  obtain ⟨hmem, hne, hT⟩ := hw δ h0 hmono
  refine ⟨?_, hne, hT⟩
  by_cases ha0 : a = 0
  · subst ha0
    exact (gwIsoK_K_zero S j hβ _).2 hmem
  refine (gwIsoK_K_iff_anti S j hβ ha0 ha _).2 ⟨hmem, fun k => gwIsoK_anti_of_const hβ _ _ _ ?_ ?_⟩
  · change gwIsoK_qP δ h0 hmono 0 0 = 0
    exact map_zero _
  · change gwIsoK_qN δ h0 hmono 0 (reflH 0 0 0) = 0
    rw [map_zero, map_zero]

end Witness

end GWMemoir
