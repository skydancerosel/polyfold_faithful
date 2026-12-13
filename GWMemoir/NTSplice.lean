import GWMemoir.NTSpliceOps
import GWMemoir.NTDenseF
import GWMemoir.NTParDom
import GWMemoir.P1NCRgAbs
import GWMemoir.P1NodeSplice

/-!
# The multi-parameter splicing on `E_c` of a tree chart and the retract `O`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.49 (p. 50), the
splicing of p. 31 and §3.1 (p. 68: the space `E_u`; Definition 3.9, p. 70: the set `O` of a good
uniformizing family), for genus `0` and `Q = ℙ¹ = S²`, on a tree chart `C : NTChart T c` of a
tree of spheres with `T.k` nodes; the generalization of `GWMemoir.P1NodeSplice` (one node of
`twoSpheres`) to `T.k` nodes with one gluing parameter `a_j` per node.

## The splicing

For the node `j` with its necks `(ntNodeX C.A j, ntNodeY C.A j)`, `P_{j,k}` is the node pair and
`L_{j,k}` the reinsertion (`ntPairE`, `ntIns`; the images of the `L_{j,k}` lie in `E_c`,
`ntIns_mem_ntEu`).  With `D_j(a) = ∑_k L_{j,k}(π_a - 1)P_{j,k}` (`ntSpD`):

* `ntProjAt C hβ j a = 1 + D_j(a)`: the one-node projection at the node `j`;
* **`ntSpD_comp_ntSpD`**: `D_j(a) D_{j'}(b) = 0` for `j ≠ j'` (the necks of distinct nodes are
  distinct, so `P_{j,k} L_{j',k'} = 0`); hence **`ntProjAt_comm`**: the one-node projections at
  distinct nodes commute;
* `ntProj C hβ a = 1 + ∑_j D_j(a_j)`, `a : Fin T.k → ℂ`; **`ntProj_eq_prod`**: it is the
  composition of the one-node projections `ntProjAt j (a_j)` in any order (a list running once
  through all nodes);
* **`ntProj_idem`**: `π_a ∘ π_a = π_a` for `‖a‖ < a₁` (sup norm), `ntProj_zero`: `π_0 = id`,
  **`ntProj_eq_self_iff`**: `π_a v = v` exactly when for every node `j` with `a_j ≠ 0` the node
  pairs of `v` at `j` have anti-gluing part `0`;
* **`ntProj_isScSmooth`**: `(a, v) ↦ π_a v` is sc-smooth on `{‖a‖ < a₁} ⊂ ℂ^{T.k} ⊕ E_c`;
* **`ntSplicing`**: the sc-smooth splicing `(π, E_c, {‖a‖ < a₁})`, parameters in `ℂ^{T.k}`;
* **`ntO C hβ r`**, **`nt_isScRetract`**: the set
  `O = {(a, η) | ‖a‖ < a₁, π_a η = η, ‖η‖ < r}`, an sc-smooth retract of `ℂ^{T.k} ⊕ E_c`;
  **`ntPoly`**: `O` as an M-polyfold.

## The inclusion of `E_c`

`ntIota C`: the inclusion `E_c → ` blocks as an sc-operator; **`ntIota_reflect`**: it reflects
the levels; **`ntIota_isClosedEmbedding`**: on every level it is a closed embedding.

## Witnesses

`nt_splice_sphTree2` (one parameter, as in step 7) and `nt_splice_chain3` (two parameters).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist stdCutoff isCutoff_stdCutoff)

/-! ## 1. The inclusion of an sc-subspace -/

/-- **The inclusion of an sc-subspace is a closed embedding on every level.** -/
theorem nt_incl_isClosedEmbedding {F : ScBanach} {B : Submodule ℝ (F 0)} (hB : F.IsScSubspace B)
    (m : ℕ) : Topology.IsClosedEmbedding (p1ncbIncl hB m) := by
  have hc : IsClosed ((F.levelSub B m : Submodule ℝ (F m)) : Set (F m)) :=
    hB.isClosed.preimage (F.toBase m).continuous
  exact hc.isClosedEmbedding_subtypeVal

section Iota

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- **The inclusion `ι : E_c → ` blocks** as an sc-operator. -/
def ntIota : ScOperator (ntEuSc C) (blocks C.A C.δ C.h0 C.hmono) :=
  p1ncbIncl (nt_isScSubspace_Eu C)

/-- **`ι` reflects the levels.** -/
theorem ntIota_reflect (n : ℕ) (x : (ntEuSc C) 0)
    (hx : ntIota C 0 x ∈ range ((blocks C.A C.δ C.h0 C.hmono).toBase n)) :
    x ∈ range ((ntEuSc C).toBase n) :=
  p1ncr_reflect_ofSubspace _ n x hx

/-- **`ι` is a closed embedding on every level.** -/
theorem ntIota_isClosedEmbedding (n : ℕ) : Topology.IsClosedEmbedding (ntIota C n) :=
  nt_incl_isClosedEmbedding _ n

end Iota

/-! ## 2. The node pairs of a tree -/

section Tree

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {T : SphTree m} {q : Q} (A : SectionAtlas (E := E) T.X (fun _ => q))

/-- **The two nodal points of a node of a tree form a nodal pair.** -/
theorem nt_pairClosed (j : Fin T.k) : NTPairClosed A (ntNodeX A j) (ntNodeY A j) := by
  intro x y hxy hx
  obtain ⟨j', hj'⟩ := hxy
  rw [ntNodeX_spec, ntNodeY_spec] at hx ⊢
  rcases Sym2.eq_iff.1 hj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases hx with hx | hx
    · have := (T.ends_inj (a := false) (a' := false) (h1.trans hx)).1
      subst this
      exact Or.inr h2.symm
    · exact absurd (T.ends_inj (a := false) (a' := true) (h1.trans hx)).2 (by decide)
  · rcases hx with hx | hx
    · exact absurd (T.ends_inj (a := true) (a' := false) (h2.trans hx)).2 (by decide)
    · have := (T.ends_inj (a := true) (a' := true) (h2.trans hx)).1
      subst this
      exact Or.inl h1.symm

/-- The necks of distinct nodes are distinct. -/
theorem nt_necks_disj {j j' : Fin T.k} (h : j ≠ j') :
    (ntNodeX A j' ≠ ntNodeX A j ∧ ntNodeX A j' ≠ ntNodeY A j) ∧
      (ntNodeY A j' ≠ ntNodeX A j ∧ ntNodeY A j' ≠ ntNodeY A j) :=
  ⟨⟨fun e => h (ntNodeX_inj A e).symm, ntNodeX_ne_ntNodeY' A j' j⟩,
    ⟨fun e => ntNodeX_ne_ntNodeY' A j j' e.symm, fun e => h (ntNodeY_inj A e).symm⟩⟩

end Tree

/-! ## 3. The reinsertion lands in `E_c` -/

section Chart

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

/-- The far bound of the atlas. -/
def ntSpFar : ℝ := (ntExists_farBound T.chartsOnto C.hG).choose

/-- **The reinsertion cut** `σ = |σ₁| + ∑_j |s₀(j)| + 1`, beyond the closed discs in every
neck. -/
def ntSpSig : ℝ := |ntSpFar C| + ∑ j, |C.A.s0 j| + 1

lemma ntSpSig_one : 1 ≤ ntSpSig C := by
  have : 0 ≤ ∑ j, |C.A.s0 j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [ntSpSig]; linarith [abs_nonneg (ntSpFar C)]

lemma ntSpSig_nonneg : 0 ≤ ntSpSig C := by linarith [ntSpSig_one C]

lemma ntSpSig_far (j : Fin C.A.nn) : ntSpFar C + 1 ≤ ntSpSig C + C.A.s0 j := by
  have hj : |C.A.s0 j| ≤ ∑ j, |C.A.s0 j| :=
    Finset.single_le_sum (f := fun j => |C.A.s0 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  simp only [ntSpSig]
  linarith [le_abs_self (ntSpFar C), neg_abs_le (C.A.s0 j)]

/-- **The reinsertion at the node `j` lies in `E_c`.** -/
theorem ntIns_mem_ntEu (j : Fin T.k) (k : Fin (Module.finrank ℝ E2))
    (x : (Neck.scPair C.δ C.h0 C.hmono) 0) :
    ntIns C.δ C.h0 C.hmono (ntSpSig_nonneg C) (ntNodeX C.A j) (ntNodeY C.A j) 0 k x ∈ ntEu C :=
  nt_mem_ntEu C (ntIns_mem_sectionSpace (ntSpSig_nonneg C) (ntNodeX_ne_ntNodeY C.A j) k C.hG
    T.chartsOnto (nt_pairClosed C.A j) (ntExists_farBound T.chartsOnto C.hG).choose_spec
    (ntSpSig_far C)
    (ntSpSig_one C) x) (ntIns_fst _ _ _ _ _ _ _ _ x)

local notation "EU" => ntEuSc C

/-- **`P_{j,k}`**: the node pair at the node `j`, coordinate `k`, as an sc-operator
`E_c → E`. -/
def ntSpPair (j : Fin T.k) (k : Fin (Module.finrank ℝ E2)) :
    ScOperator EU (Neck.scPair C.δ C.h0 C.hmono) where
  lvl n := (ntPairE C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j) n k).comp
    ((blocks C.A C.δ C.h0 C.hmono).levelSub (ntEu C) n).subtypeL
  incl_comm n x := ntPairE_incl C.δ C.h0 C.hmono _ _ k n x.1

/-- **`L_{j,k}`**: the reinsertion at the node `j`, coordinate `k`, as an sc-operator
`E → E_c`. -/
def ntSpIns (j : Fin T.k) (k : Fin (Module.finrank ℝ E2)) :
    ScOperator (Neck.scPair C.δ C.h0 C.hmono) EU where
  lvl n := (ntIns C.δ C.h0 C.hmono (ntSpSig_nonneg C) (ntNodeX C.A j) (ntNodeY C.A j) n
      k).codRestrict ((blocks C.A C.δ C.h0 C.hmono).levelSub (ntEu C) n) fun v => by
    rw [ScBanach.mem_levelSub, ntIns_toBase _ _ _ _ _ _ _ _ (ntNodeX_ne_ntNodeY C.A j)]
    exact ntIns_mem_ntEu C j k _
  incl_comm n v := Subtype.ext (ntIns_incl C.δ C.h0 C.hmono (ntSpSig_nonneg C) _ _ k
    (ntNodeX_ne_ntNodeY C.A j) n v)

local notation "PK" => ntSpPair C
local notation "LK" => ntSpIns C

lemma ntSpPair_apply (j : Fin T.k) (k : Fin (Module.finrank ℝ E2)) (v : EU 0) :
    PK j k 0 v = ntPairE C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j) 0 k v.1 := rfl

lemma ntSpIns_val (j : Fin T.k) (k : Fin (Module.finrank ℝ E2))
    (x : (Neck.scPair C.δ C.h0 C.hmono) 0) :
    (LK j k 0 x).1 =
      ntIns C.δ C.h0 C.hmono (ntSpSig_nonneg C) (ntNodeX C.A j) (ntNodeY C.A j) 0 k x := rfl

/-- **`P_{j',k'} L_{j,k} = 0` at distinct nodes.** -/
theorem ntSpPair_ins_ne {j j' : Fin T.k} (h : j ≠ j') (k k' : Fin (Module.finrank ℝ E2))
    (x : (Neck.scPair C.δ C.h0 C.hmono) 0) : PK j' k' 0 (LK j k 0 x) = 0 := by
  rw [ntSpPair_apply, ntSpIns_val]
  exact ntPairE_ntIns_disj _ _ _ _ _ _ _ _ (nt_necks_disj C.A h).1 (nt_necks_disj C.A h).2 k' x

/-- `P_{j,k'} L_{j,k} = 0` for `k' ≠ k`. -/
theorem ntSpPair_ins_other (j : Fin T.k) {k k' : Fin (Module.finrank ℝ E2)} (hk : k' ≠ k)
    (x : (Neck.scPair C.δ C.h0 C.hmono) 0) : PK j k' 0 (LK j k 0 x) = 0 := by
  rw [ntSpPair_apply, ntSpIns_val]
  exact ntPairE_ntIns_other _ _ _ _ _ _ _ _ hk x

/-! ## 4. The one-node projections and the splicing -/

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **`D_j(a) = ∑_k L_{j,k}(π_a - 1)P_{j,k}`** at the node `j`, with `π_a = spl249_proj a` on
`E` (`π_a = id` unless `0 < |a| < 1/2`). -/
def ntSpD (j : Fin T.k) (a : ℂ) : EU 0 →L[ℝ] EU 0 :=
  ∑ k, (LK j k 0).comp
    ((Neck.spl249_proj C.δ C.h0 C.hmono hβ a - ContinuousLinearMap.id ℝ _).comp (PK j k 0))

lemma ntSpD_apply (j : Fin T.k) (a : ℂ) (v : EU 0) :
    ntSpD C hβ j a v = ∑ k, LK j k 0
      (Neck.spl249_proj C.δ C.h0 C.hmono hβ a (PK j k 0 v) - PK j k 0 v) := by
  simp only [ntSpD, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply]

/-- **The one-node projection at the node `j`**: `1 + D_j(a)`. -/
def ntProjAt (j : Fin T.k) (a : ℂ) : EU 0 →L[ℝ] EU 0 :=
  ContinuousLinearMap.id ℝ _ + ntSpD C hβ j a

/-- **The splicing on `E_c`**: `π_a = 1 + ∑_j D_j(a_j)`, `a : Fin T.k → ℂ`. -/
def ntProj (a : Fin T.k → ℂ) : EU 0 →L[ℝ] EU 0 :=
  ContinuousLinearMap.id ℝ _ + ∑ j, ntSpD C hβ j (a j)

/-- `P_{j',k'} D_j = 0` at distinct nodes. -/
theorem ntSpPair_D_ne {j j' : Fin T.k} (h : j ≠ j') (k' : Fin (Module.finrank ℝ E2)) (a : ℂ)
    (v : EU 0) : PK j' k' 0 (ntSpD C hβ j a v) = 0 := by
  rw [ntSpD_apply, map_sum]
  exact Finset.sum_eq_zero fun k _ => ntSpPair_ins_ne C h k k' _

/-- **`D_j(a) D_{j'}(b) = 0` at distinct nodes.** -/
theorem ntSpD_comp_ntSpD {j j' : Fin T.k} (h : j ≠ j') (a b : ℂ) :
    (ntSpD C hβ j a).comp (ntSpD C hβ j' b) = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.comp_apply, ntSpD_apply, zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [ntSpPair_D_ne C hβ (Ne.symm h), map_zero, sub_zero, map_zero]

/-- **The one-node projections at distinct nodes commute**; their composition is
`1 + D_j(a) + D_{j'}(b)`. -/
theorem ntProjAt_comp {j j' : Fin T.k} (h : j ≠ j') (a b : ℂ) :
    (ntProjAt C hβ j a).comp (ntProjAt C hβ j' b) =
      ContinuousLinearMap.id ℝ _ + ntSpD C hβ j a + ntSpD C hβ j' b := by
  simp only [ntProjAt, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, ntSpD_comp_ntSpD C hβ h, add_zero]

theorem ntProjAt_comm {j j' : Fin T.k} (h : j ≠ j') (a b : ℂ) :
    (ntProjAt C hβ j a).comp (ntProjAt C hβ j' b) =
      (ntProjAt C hβ j' b).comp (ntProjAt C hβ j a) := by
  rw [ntProjAt_comp C hβ h, ntProjAt_comp C hβ (Ne.symm h)]
  abel

/-- The composition of the one-node projections along a list of distinct nodes. -/
theorem ntProjAt_list_prod (a : Fin T.k → ℂ) (l : List (Fin T.k)) (hl : l.Nodup) :
    (l.map fun j => ntProjAt C hβ j (a j)).prod =
      ContinuousLinearMap.id ℝ _ + (l.map fun j => ntSpD C hβ j (a j)).sum := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, List.map_nil, List.sum_nil, add_zero]; rfl
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ih hl.2, List.map_cons, List.sum_cons]
    have hz : (ntSpD C hβ j (a j)).comp (l.map fun j => ntSpD C hβ j (a j)).sum = 0 := by
      have : ∀ l' : List (Fin T.k), j ∉ l' →
          (ntSpD C hβ j (a j)).comp (l'.map fun j => ntSpD C hβ j (a j)).sum = 0 := by
        intro l' hl'
        induction l' with
        | nil => exact ContinuousLinearMap.comp_zero _
        | cons j' l' ih' =>
          rw [List.mem_cons, not_or] at hl'
          rw [List.map_cons, List.sum_cons, ContinuousLinearMap.comp_add,
            ntSpD_comp_ntSpD C hβ hl'.1, ih' hl'.2, add_zero]
      exact this l hl.1
    change (ntProjAt C hβ j (a j)).comp _ = _
    rw [ntProjAt, ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id, hz, add_zero]
    abel

/-- **`π_a` is the composition of the one-node projections `π_{a_j}` at the nodes, in any
order.** -/
theorem ntProj_eq_prod (a : Fin T.k → ℂ) (l : List (Fin T.k)) (hl : l.Nodup)
    (hall : ∀ j, j ∈ l) :
    ntProj C hβ a = (l.map fun j => ntProjAt C hβ j (a j)).prod := by
  rw [ntProjAt_list_prod C hβ a l hl, ntProj]
  congr 1
  have hs : l.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun j => List.mem_toFinset.2 (hall j)
  rw [← hs, List.sum_toFinset _ hl]

lemma ntProj_apply (a : Fin T.k → ℂ) (v : EU 0) :
    ntProj C hβ a v = v + ∑ j, ntSpD C hβ j (a j) v := by
  simp only [ntProj, add_apply, ContinuousLinearMap.id_apply, FunLike.coe_sum, Finset.sum_apply]

/-- The node pair of `π_a v` at the node `j'`: `P_{j',k'} v + P_{j',k'} D_{j'}(a_{j'}) v`. -/
lemma ntSpPair_proj (a : Fin T.k → ℂ) (v : EU 0) (j' : Fin T.k)
    (k' : Fin (Module.finrank ℝ E2)) :
    PK j' k' 0 (ntProj C hβ a v) = PK j' k' 0 v + PK j' k' 0 (ntSpD C hβ j' (a j') v) := by
  rw [ntProj_apply, map_add, map_sum, Finset.sum_eq_single j' (fun j _ h =>
    ntSpPair_D_ne C hβ h k' _ v) (fun h => absurd (Finset.mem_univ _) h)]

/-! ### Smallness -/

/-- `a₁ = min(½, 1/log(2σ + 6 + e + 1))`: for `0 < |a| < a₁`, `R/2 ≥ σ + 3`. -/
def ntSpA1 : ℝ := glSmall (2 * ntSpSig C + 6)

lemma ntSpA1_pos : 0 < ntSpA1 C := glSmall_pos _

lemma ntSpA1_le_half : ntSpA1 C ≤ 1 / 2 := min_le_left _ _

lemma ntSpA1_len {a : ℂ} (ha : a ≠ 0) (h : ‖a‖ < ntSpA1 C) : ntSpSig C + 3 ≤ glLength a / 2 := by
  have := lt_glLength ha h; linarith

lemma ntSpA1_half {a : ℂ} (h : ‖a‖ < ntSpA1 C) : ‖a‖ < 1 / 2 :=
  lt_of_lt_of_le h (ntSpA1_le_half C)

lemma ntSp_coord {a : Fin T.k → ℂ} (h : ‖a‖ < ntSpA1 C) (j : Fin T.k) : ‖a j‖ < ntSpA1 C :=
  lt_of_le_of_lt (norm_le_pi_norm a j) h

/-- **The node pairs at the node `j` of `D_j(a) v` undo the anti-gluing part**: for
`0 < |a| < a₁`, `⊖_a(P_{j,k}(v + D_j(a) v)) = 0`. -/
theorem ntAnti_D {a : ℂ} (ha : a ≠ 0) (h : ‖a‖ < ntSpA1 C) (v : EU 0) (j : Fin T.k)
    (k' : Fin (Module.finrank ℝ E2)) :
    saAntiL C.δ C.h0 C.hmono hβ ha (ntSpA1_half C h)
      (PK j k' 0 v + PK j k' 0 (ntSpD C hβ j a v)) = 0 := by
  set Tt := saAntiL C.δ C.h0 C.hmono hβ ha (ntSpA1_half C h) with hT
  set P := Neck.spl249_proj C.δ C.h0 C.hmono hβ a with hP
  have hPx : ∀ z, P z = Neck.piLvl C.δ C.h0 C.hmono hβ
      (Neck.two_le_glLength ha (ntSpA1_half C h)) (glTwist a) 0 z := fun z => by
    simp only [hP, Neck.spl249_proj, dif_pos (show a ≠ 0 ∧ ‖a‖ < 1 / 2 from
      ⟨ha, ntSpA1_half C h⟩)]
  have hR : ntSpSig C + 3 ≤ glLength a / 2 := ntSpA1_len C ha h
  have e2 : ∀ k, Tt (PK j k' 0 (LK j k 0 (P (PK j k 0 v) - PK j k 0 v))) =
      if k = k' then Tt (P (PK j k 0 v) - PK j k 0 v) else 0 := by
    intro k
    by_cases hk : k = k'
    · subst hk
      rw [if_pos rfl, ntSpPair_apply, ntSpIns_val]
      exact ntAnti_ntIns C.δ C.h0 C.hmono hβ _ _ (ntSpSig_nonneg C) _ _ k
        (ntNodeX_ne_ntNodeY C.A j) hR _
    · rw [if_neg hk, ntSpPair_ins_other C j (Ne.symm hk), map_zero]
  rw [ntSpD_apply, map_sum, map_add, map_sum]
  rw [← hP]
  simp only [e2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← map_add, add_sub_cancel, hPx]
  exact Neck.antiGlue_piLvl C.δ C.h0 C.hmono hβ _ _ 0 _

/-- **The node pairs at `j` of `π_a v` have anti-gluing part `0`** when `0 < |a_j|`,
`‖a‖ < a₁`. -/
theorem ntAnti_proj {a : Fin T.k → ℂ} (h : ‖a‖ < ntSpA1 C) {j : Fin T.k} (ha : a j ≠ 0)
    (v : EU 0) (k' : Fin (Module.finrank ℝ E2)) :
    saAntiL C.δ C.h0 C.hmono hβ ha (ntSpA1_half C (ntSp_coord C h j))
      (PK j k' 0 (ntProj C hβ a v)) = 0 := by
  rw [ntSpPair_proj]
  exact ntAnti_D C hβ ha (ntSp_coord C h j) v j k'

/-- `D_j(a) v = 0` when the node pairs of `v` at `j` have anti-gluing part `0`, or `a = 0`. -/
theorem ntSpD_eq_zero {a : ℂ} (h2 : ‖a‖ < 1 / 2) (v : EU 0) (j : Fin T.k)
    (hv : ∀ (ha : a ≠ 0) k, saAntiL C.δ C.h0 C.hmono hβ ha h2 (PK j k 0 v) = 0) :
    ntSpD C hβ j a v = 0 := by
  rw [ntSpD_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk : Neck.spl249_proj C.δ C.h0 C.hmono hβ a (PK j k 0 v) - PK j k 0 v = 0 := by
    by_cases ha : a = 0
    · subst ha; simp [Neck.spl249_proj]
    rw [sub_eq_zero]
    simp only [Neck.spl249_proj, dif_pos (show a ≠ 0 ∧ ‖a‖ < 1 / 2 from ⟨ha, h2⟩)]
    exact (Neck.piLvl_eq_self_iff C.δ C.h0 C.hmono hβ _ _ 0 _).2 (hv ha k)
  rw [hk, map_zero]

/-- `π_0 = id`. -/
theorem ntProj_zero (v : EU 0) : ntProj C hβ 0 v = v := by
  rw [ntProj_apply]
  have : ∀ j, ntSpD C hβ j ((0 : Fin T.k → ℂ) j) v = 0 := fun j =>
    ntSpD_eq_zero C hβ (by simp) v j fun ha => absurd rfl ha
  simp only [this, Finset.sum_const_zero, add_zero]

/-- **`π_a v = v` when, at every node `j` with `a_j ≠ 0`, the node pairs of `v` have
anti-gluing part `0`.** -/
theorem ntProj_of_anti {a : Fin T.k → ℂ} (h : ‖a‖ < ntSpA1 C) (v : EU 0)
    (hv : ∀ j (ha : a j ≠ 0) k,
      saAntiL C.δ C.h0 C.hmono hβ ha (ntSpA1_half C (ntSp_coord C h j)) (PK j k 0 v) = 0) :
    ntProj C hβ a v = v := by
  rw [ntProj_apply]
  have : ∀ j, ntSpD C hβ j (a j) v = 0 := fun j =>
    ntSpD_eq_zero C hβ (ntSpA1_half C (ntSp_coord C h j)) v j (hv j)
  simp only [this, Finset.sum_const_zero, add_zero]

/-- **`π_a ∘ π_a = π_a`** for `‖a‖ < a₁`. -/
theorem ntProj_idem {a : Fin T.k → ℂ} (h : ‖a‖ < ntSpA1 C) :
    (ntProj C hβ a).comp (ntProj C hβ a) = ntProj C hβ a := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.comp_apply]
  exact ntProj_of_anti C hβ h _ fun j ha k => ntAnti_proj C hβ h ha v k

/-- **The points of the core over `a`**: `π_a v = v` exactly when, at every node `j` with
`a_j ≠ 0`, the node pairs of `v` have anti-gluing part `0`. -/
theorem ntProj_eq_self_iff {a : Fin T.k → ℂ} (h : ‖a‖ < ntSpA1 C) (v : EU 0) :
    ntProj C hβ a v = v ↔ ∀ j (ha : a j ≠ 0) k,
      saAntiL C.δ C.h0 C.hmono hβ ha (ntSpA1_half C (ntSp_coord C h j)) (PK j k 0 v) = 0 := by
  constructor
  · intro hv j ha k
    rw [← hv]
    exact ntAnti_proj C hβ h ha v k
  · exact ntProj_of_anti C hβ h v

/-! ## 5. The sc-smooth splicing and the retract `O` -/

/-- The coordinate `(a, v) ↦ a_j` as an sc-operator. -/
def ntSpCoord (j : Fin T.k) : ScOperator (parDom (Fin T.k → ℂ) EU) (ScBanach.const ℂ) where
  lvl _ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T.k => ℂ) j).comp
    (ContinuousLinearMap.fst ℝ _ _)
  incl_comm _ _ := rfl

/-- The parameter ball `{‖a‖ < a₁}` in `ℂ^{T.k}`. -/
def ntSpBall : Set ((ScBanach.const (Fin T.k → ℂ)) 0) := {a | ‖a‖ < ntSpA1 C}

lemma ntSpBall_relOpen : IsRelOpenInQuadrant (ScBanach.const (Fin T.k → ℂ)) univ (ntSpBall C) :=
  ⟨isPartialQuadrant_univ _, ntSpBall C, isOpen_lt continuous_norm continuous_const,
    (inter_univ _).symm⟩

lemma ntSpBall_prod : (ntSpBall C) ×ˢ (univ : Set (EU 0)) = parU (Fin T.k → ℂ) EU (ntSpA1 C) := by
  ext p; simp [ntSpBall, parU]

include hβ in
/-- **`(a, v) ↦ π_a v` is sc-smooth** on `{‖a‖ < a₁} ⊂ ℂ^{T.k} ⊕ E_c`: it is
`v + ∑_{j,k} L_{j,k}(π_{a_j}(P_{j,k} v) - P_{j,k} v)` with `P_{j,k}`, `L_{j,k}` sc-operators and
`(a, x) ↦ π_a x` sc-smooth on `B_{1/2} ⊕ E` (`memoir_theorem_2_49_two`). -/
theorem ntProj_isScSmooth :
    IsScSmooth (parU (Fin T.k → ℂ) EU (ntSpA1 C)) fun p : (parDom (Fin T.k → ℂ) EU) 0 =>
      ntProj C hβ p.1 p.2 := by
  have hT := Neck.memoir_theorem_2_49_two C.δ C.h0 C.hmono hβ C.hδ0
  unfold Neck.MemoirTheorem249Two at hT
  have hU : IsScDomain (parDom (Fin T.k → ℂ) EU) (parU (Fin T.k → ℂ) EU (ntSpA1 C)) :=
    isScDomain_parU
  have hV : IsScDomain ((ScBanach.const ℂ).prod (Neck.scPair C.δ C.h0 C.hmono))
      {p | ‖p.1‖ < 1 / 2} := isScDomain_linFamU
  have hk : ∀ j k, IsScSmooth (parU (Fin T.k → ℂ) EU (ntSpA1 C))
      fun p : (parDom (Fin T.k → ℂ) EU) 0 =>
        LK j k 0 (Neck.piSc C.δ C.h0 C.hmono hβ ((p.1 : Fin T.k → ℂ) j, PK j k 0 p.2) -
          PK j k 0 p.2) := by
    intro j k
    have hP : IsScSmooth (parU (Fin T.k → ℂ) EU (ntSpA1 C))
        fun p : (parDom (Fin T.k → ℂ) EU) 0 => PK j k 0 p.2 :=
      ((PK j k).comp ((ScBanach.const (Fin T.k → ℂ)).prodSndOp EU)).isScSmooth hU
    have hfst := (ntSpCoord C j).isScSmooth hU
    have hpi := hT.comp hU hV (hfst.scPair hU hP) fun p hp =>
      ntSpA1_half C (ntSp_coord C (show ‖p.1‖ < ntSpA1 C from hp) j)
    have hsub := hpi.sub hU hP
    exact ((LK j k).isScSmooth (isScDomain_univ _)).comp hU (isScDomain_univ _) hsub
      (mapsTo_univ _ _)
  have hid : IsScSmooth (parU (Fin T.k → ℂ) EU (ntSpA1 C))
      fun p : (parDom (Fin T.k → ℂ) EU) 0 => p.2 :=
    ((ScBanach.const (Fin T.k → ℂ)).prodSndOp EU).isScSmooth hU
  refine (hid.add hU (IsScSmooth.finsetSum hU Finset.univ fun j _ =>
    IsScSmooth.finsetSum hU Finset.univ fun k _ => hk j k)).congr hU fun p _ => ?_
  rw [ntProj_apply]
  simp only [ntSpD_apply, Neck.spl249_proj_apply]

/-- **Theorem 2.49 on `E_c` with one parameter per node**: the splicing
`S = (π, E_c, {‖a‖ < a₁})`, parameters in `ℂ^{T.k}`. -/
def ntSplicing : ScSplicing (ScBanach.const (Fin T.k → ℂ)) EU univ where
  V := ntSpBall C
  proj := ntProj C hβ
  relOpen := ntSpBall_relOpen C
  idem a ha := ntProj_idem C hβ ha
  isScSmooth := by
    rw [ntSpBall_prod]
    exact ntProj_isScSmooth C hβ

/-- **The splicing core is an sc-smooth retract** of `ℂ^{T.k} ⊕ E_c`, `π_0 = id`, and over
`‖a‖ < a₁` the core consists of the `v` whose node pairs at the nodes with `a_j ≠ 0` have
anti-gluing part `0`. -/
theorem nt_theorem_2_49 :
    0 < ntSpA1 C ∧
    IsScRetract ((ScBanach.const (Fin T.k → ℂ)).prod EU) (univ ×ˢ univ)
      (ntSplicing C hβ).core ∧
    (∀ v, ntProj C hβ 0 v = v) ∧
    ∀ (a : Fin T.k → ℂ) (v : EU 0) (h : ‖a‖ < ntSpA1 C),
      ((a, v) ∈ (ntSplicing C hβ).core ↔ ∀ j (ha : a j ≠ 0) k,
        saAntiL C.δ C.h0 C.hmono hβ ha (ntSpA1_half C (ntSp_coord C h j)) (PK j k 0 v) = 0) := by
  refine ⟨ntSpA1_pos C, (ntSplicing C hβ).isScRetract_core, ntProj_zero C hβ,
    fun a v h => ?_⟩
  change (‖a‖ < ntSpA1 C ∧ ntProj C hβ a v = v) ↔ _
  rw [and_iff_right h]
  exact ntProj_eq_self_iff C hβ h v

/-- **The set `O`** of the chart: `{(a, η) ∈ ℂ^{T.k} ⊕ E_c | ‖a‖ < a₁, π_a η = η, ‖η‖ < r}`. -/
def ntO (r : ℝ) : Set (((ScBanach.const (Fin T.k → ℂ)).prod EU) 0) :=
  (ntSplicing C hβ).core ∩ {x | ‖x.2‖ < r}

/-- **`O` is an sc-smooth retract** (Proposition 2.3.1 (1)): an open subset of the splicing
core. -/
theorem nt_isScRetract (r : ℝ) :
    IsScRetract ((ScBanach.const (Fin T.k → ℂ)).prod EU) (univ ×ˢ univ) (ntO C hβ r) :=
  proposition_2_3_1_one (ntSplicing C hβ).isScRetract_core
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)

lemma ntO_mem_iff {r : ℝ} {x : ((ScBanach.const (Fin T.k → ℂ)).prod EU) 0} :
    x ∈ ntO C hβ r ↔ ‖x.1‖ < ntSpA1 C ∧ ntProj C hβ x.1 x.2 = x.2 ∧ ‖x.2‖ < r :=
  and_assoc

/-- The centre `(0, 0)` of `O`. -/
def ntO0 {r : ℝ} (hr : 0 < r) : ntO C hβ r :=
  ⟨(0, 0), (ntO_mem_iff C hβ).2 ⟨by simpa using ntSpA1_pos C, map_zero _, by simpa using hr⟩⟩

/-- **`O` as an M-polyfold**: the sc-smooth retract with its single chart, on `ULift O`. -/
abbrev ntPoly {r : ℝ} (hr : 0 < r) : MPolyfold (ULift.{1} (ntO C hβ r)) :=
  saUPolyR (nt_isScRetract C hβ r) (ntO0 C hβ hr)

end Chart

/-! ## 6. Witnesses -/

/-- **Witness on `sphTree2`** (one node, one gluing parameter, as in step 7): a chart with the
weights `nodeWeights`, the stabilization point `inl e₁`, and for every `r` the set `O` is an
sc-smooth retract of `ℂ^1 ⊕ E_c`; `ι` is a closed embedding reflecting the levels. -/
theorem nt_splice_sphTree2 :
    ∃ C : NTChart sphTree2 ntCentre2, C.δ = nodeWeights ∧
      (∃ e : C.s = 1, C.σ = ntSig2 ∘ Fin.cast e) ∧ sphTree2.k = 1 ∧
      (∀ r, IsScRetract ((ScBanach.const (Fin sphTree2.k → ℂ)).prod (ntEuSc C)) (univ ×ˢ univ)
        (ntO C isCutoff_stdCutoff r)) ∧
      ∀ n, Topology.IsClosedEmbedding (ntIota C n) := by
  obtain ⟨C, -, -, -, hδ, hσ⟩ := nt_exists_chart_sphTree2
  exact ⟨C, hδ, hσ, rfl, nt_isScRetract C isCutoff_stdCutoff, ntIota_isClosedEmbedding C⟩

/-- **Witness on `chain3`** (two nodes, two gluing parameters). -/
theorem nt_splice_chain3 :
    ∃ C : NTChart chain3 ntCentre3, C.δ = nodeWeights ∧
      (∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) ∧ chain3.k = 2 ∧
      (∀ r, IsScRetract ((ScBanach.const (Fin chain3.k → ℂ)).prod (ntEuSc C)) (univ ×ˢ univ)
        (ntO C isCutoff_stdCutoff r)) ∧
      ∀ n, Topology.IsClosedEmbedding (ntIota C n) := by
  obtain ⟨C, -, -, -, hδ, hσ⟩ := nt_exists_chart_chain3
  exact ⟨C, hδ, hσ, rfl, nt_isScRetract C isCutoff_stdCutoff, ntIota_isClosedEmbedding C⟩

end GWMemoir
