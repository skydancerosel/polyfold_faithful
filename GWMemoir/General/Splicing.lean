import GWMemoir.General.InsertedSplicing
import GWMemoir.General.HolAtlas
import GWMemoir.General.SectionSpace
import GWMemoir.General.DiskStructure
import GWMemoir.NTSpliceOps
import GWMemoir.Splicing249

/-!
# The splicing of all the nodes of a nodal surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.49) and §3.1,
p. 68.  Let `u : S → Q` be a map on an arbitrary nodal surface with an atlas `A : HolAtlas X u` of
discs and necks.  There is one gluing parameter `a_n ∈ ℂ` for each nodal pair `n = {x, y}`.

For each nodal pair an ordered pair `(x, y)` is chosen (`NodeOrder`, memoir p. 45).  The neck
blocks at `x`, `y` in the coordinate `k` form an element
`(c, r⁺, r⁻) ∈ E = ℝ ⊕ H^{3,δ₀}(ℝ⁺ × S¹) ⊕ H^{3,δ₀}(ℝ⁻ × S¹)`, where `r⁺ = w_x` and
`r⁻(s, t) = w_y(-s, -t)`; on `E` the projection `π_a` of Theorem 2.49 acts.  The implanted
projections commute and their product is `π_a`, `a ∈ (B_{1/2})^{#D}`.

## Main results

* `NodeOrder`, `NodeOrder.default`, `NodeOrder.swap`.
* `HolAtlas.nodePair`, `HolAtlas.nodeIns`: the pair of the blocks at a node and its reinsertion.
* `HolAtlas.sectionInsertion`: they form an `Insertion` of the splicing of Theorem 2.49.
* `HolAtlas.splicingProj`: the projection `π_a` on the blocks, with
  `splicingProj_eq_prod`, `splicingProj_proj`, `splicingProj_zero`, and
  `splicingProj_eq_self_iff`: `π_a v = v` exactly when `⊖_{a_n}` of the pair of `v` vanishes at
  each node with `a_n ≠ 0`.
* `HolAtlas.memoir_theorem_2_49_nodes`: `(a, v) ↦ π_a v` is sc-smooth.
* `HolAtlas.blockSplicing`, `HolAtlas.subspaceSplicing`: the splicings on the blocks and on an
  invariant sc-subspace, such as the space of the sections and the constrained space `E_u`.
* `HolAtlas.isScRetract_splicingCore`: open subsets of the splicing core
  `K = {(a, v, η) | π_a η = η}` are sc-smooth retracts; they are M-polyfolds without boundary
  (`HolAtlas.corePolyfold`, `boundary_corePolyfold`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff glLength glTwist reflH)

/-! ## 1. Ordered nodal pairs -/

section Order

variable {m : ℕ} (X : NodalSurface m)

/-- **An ordered pair `(x, y)` for each nodal pair `{x, y}`** (memoir p. 45). -/
structure NodeOrder where
  fst : X.nodes → nodalPts X
  snd : X.nodes → nodalPts X
  mk_eq : ∀ n, s((fst n).1, (snd n).1) = n.1

variable {X}

namespace NodeOrder

variable (o : NodeOrder X)

lemma fst_mem (n : X.nodes) : (o.fst n).1 ∈ n.1 := by rw [← o.mk_eq n]; exact Sym2.mem_mk_left _ _

lemma snd_mem (n : X.nodes) : (o.snd n).1 ∈ n.1 := by rw [← o.mk_eq n]; exact Sym2.mem_mk_right _ _

lemma mem_nodes (n : X.nodes) : s((o.fst n).1, (o.snd n).1) ∈ X.nodes := by
  rw [o.mk_eq n]; exact n.2

lemma fst_ne_snd (n : X.nodes) : o.fst n ≠ o.snd n := fun h =>
  X.not_diag _ (o.mem_nodes n) (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)

lemma node_unique {x : X.S} {n n' : X.nodes} (h : x ∈ n.1) (h' : x ∈ n'.1) : n = n' :=
  Subtype.ext (X.disjoint _ n.2 _ n'.2 x h h')

lemma fst_ne_fst {n n' : X.nodes} (h : n ≠ n') : o.fst n ≠ o.fst n' := fun e =>
  h (node_unique (o.fst_mem n) (e ▸ o.fst_mem n'))

lemma snd_ne_snd {n n' : X.nodes} (h : n ≠ n') : o.snd n ≠ o.snd n' := fun e =>
  h (node_unique (o.snd_mem n) (e ▸ o.snd_mem n'))

lemma fst_ne_snd' {n n' : X.nodes} (h : n ≠ n') : o.fst n ≠ o.snd n' := fun e =>
  h (node_unique (o.fst_mem n) (e ▸ o.snd_mem n'))

/-- Every nodal point is the first or the second point of its node. -/
lemma exists_eq (x : nodalPts X) : ∃ n, x = o.fst n ∨ x = o.snd n := by
  obtain ⟨p, hp, hx⟩ := x.2
  refine ⟨⟨p, hp⟩, ?_⟩
  have h := o.mk_eq ⟨p, hp⟩
  have hx' : x.1 ∈ s((o.fst ⟨p, hp⟩).1, (o.snd ⟨p, hp⟩).1) := by rw [h]; exact hx
  exact (Sym2.mem_iff.1 hx').imp Subtype.ext Subtype.ext

/-- The opposite order at every node. -/
def swap : NodeOrder X where
  fst := o.snd
  snd := o.fst
  mk_eq n := by rw [Sym2.eq_swap]; exact o.mk_eq n

/-- An order exists. -/
def default (X : NodalSurface m) : NodeOrder X where
  fst n := ⟨(Quot.out n.1).1, n.1, n.2, Sym2.out_fst_mem n.1⟩
  snd n := ⟨(Quot.out n.1).2, n.1, n.2, Sym2.out_snd_mem n.1⟩
  mk_eq n := by
    change Sym2.mk (Quot.out n.1).1 (Quot.out n.1).2 = n.1
    exact Quot.out_eq n.1

instance : Nonempty (NodeOrder X) := ⟨default X⟩

end NodeOrder

end Order

/-! ## 2. The pair of the blocks at two nodal points and its reinsertion -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

namespace HolAtlas

variable (A : HolAtlas (E := E) X u) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

section Pair

variable (n : ℕ)

/-- The remainder of the neck block `(x, k)` on level `n`. -/
def neckRem (x : nodalPts X) (k : Fin (finrank ℝ E)) :
    (A.blocks δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.proj (x, k)).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The constant of the neck block `(x, k)` on level `n`. -/
def neckCst (x : nodalPts X) (k : Fin (finrank ℝ E)) : (A.blocks δ h0 hmono) n →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.proj (x, k)).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The pair `(c_x, w_x, w_y(-s, -t))` on level `n`. -/
def nodePairL (x y : nodalPts X) (k : Fin (finrank ℝ E)) :
    (A.blocks δ h0 hmono) n →L[ℝ] (Neck.scPair δ h0 hmono) n :=
  (A.neckCst δ h0 hmono n x k).prod
    (((Neck.qPo 3 δ h0 hmono n).comp (A.neckRem δ h0 hmono n x k)).prod
      ((Neck.qNo 3 δ h0 hmono n).comp ((reflH 0 0).comp (A.neckRem δ h0 hmono n y k))))

open Classical in
/-- The neck block `j` of the reinsertion at `(x, y)`, coordinate `k`. -/
def nodeInsBlk (x y : nodalPts X) (k : Fin (finrank ℝ E)) (j : nodalPts X × Fin (finrank ℝ E)) :
    (Neck.scPair δ h0 hmono) n →L[ℝ] (Neck.scCylC δ h0 hmono) n :=
  if j = (x, k) then saLamX δ h0 hmono le_rfl n
  else if j = (y, k) then saLamY δ h0 hmono le_rfl n
  else 0

/-- **The reinsertion** `(c, r⁺, r⁻) ↦ ((c, β r⁺), (c, β r⁻(-s, -t)))` into the neck blocks at
`x`, `y`, coordinate `k`; the other blocks are `0`. -/
def nodeInsL (x y : nodalPts X) (k : Fin (finrank ℝ E)) :
    (Neck.scPair δ h0 hmono) n →L[ℝ] (A.blocks δ h0 hmono) n :=
  (0 : (Neck.scPair δ h0 hmono) n →L[ℝ] _).prod
    (ContinuousLinearMap.pi fun j => nodeInsBlk δ h0 hmono n x y k j)

end Pair

variable {δ h0 hmono} in
lemma nodeInsL_fst (n : ℕ) (x y : nodalPts X) (k : Fin (finrank ℝ E))
    (p : (Neck.scPair δ h0 hmono) n) : (A.nodeInsL δ h0 hmono n x y k p).1 = 0 := rfl

lemma nodeInsL_x (n : ℕ) (x y : nodalPts X) (k : Fin (finrank ℝ E))
    (p : (Neck.scPair δ h0 hmono) n) :
    (A.nodeInsL δ h0 hmono n x y k p).2 (x, k) = saLamX δ h0 hmono le_rfl n p := by
  change nodeInsBlk δ h0 hmono n x y k (x, k) p = _
  rw [nodeInsBlk, if_pos rfl]

lemma nodeInsL_y (n : ℕ) {x y : nodalPts X} (hxy : x ≠ y) (k : Fin (finrank ℝ E))
    (p : (Neck.scPair δ h0 hmono) n) :
    (A.nodeInsL δ h0 hmono n x y k p).2 (y, k) = saLamY δ h0 hmono le_rfl n p := by
  change nodeInsBlk δ h0 hmono n x y k (y, k) p = _
  rw [nodeInsBlk, if_neg (fun h => hxy (congrArg Prod.fst h).symm), if_pos rfl]

lemma nodeInsL_other (n : ℕ) {x y : nodalPts X} {k : Fin (finrank ℝ E)}
    {j : nodalPts X × Fin (finrank ℝ E)} (hx : j ≠ (x, k)) (hy : j ≠ (y, k))
    (p : (Neck.scPair δ h0 hmono) n) : (A.nodeInsL δ h0 hmono n x y k p).2 j = 0 := by
  change nodeInsBlk δ h0 hmono n x y k j p = _
  rw [nodeInsBlk, if_neg hx, if_neg hy]; rfl

lemma nodeInsBlk_incl (x y : nodalPts X) (k : Fin (finrank ℝ E))
    (j : nodalPts X × Fin (finrank ℝ E)) (n : ℕ) (p : (Neck.scPair δ h0 hmono) (n + 1)) :
    (Neck.scCylC δ h0 hmono).incl n (nodeInsBlk δ h0 hmono (n + 1) x y k j p) =
      nodeInsBlk δ h0 hmono n x y k j ((Neck.scPair δ h0 hmono).incl n p) := by
  unfold nodeInsBlk
  split_ifs
  · exact saLamX_incl δ h0 hmono le_rfl n p
  · exact saLamY_incl δ h0 hmono le_rfl n p
  · exact map_zero _

/-- **The pair of the neck blocks at `(x, y)`**, coordinate `k`, as an sc-operator. -/
def nodePair (x y : nodalPts X) (k : Fin (finrank ℝ E)) :
    ScOperator (A.blocks δ h0 hmono) (Neck.scPair δ h0 hmono) where
  lvl n := A.nodePairL δ h0 hmono n x y k
  incl_comm n v := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change Neck.qPo 3 δ h0 hmono n ((Neck.scCyl δ h0 hmono).incl n
          (A.neckRem δ h0 hmono (n + 1) x k v)) =
        Neck.qPo 3 δ h0 hmono n (A.neckRem δ h0 hmono n x k ((A.blocks δ h0 hmono).incl n v))
      exact congrArg _ (valCLM_injective rfl)
    · change Neck.qNo 3 δ h0 hmono n ((Neck.scCyl δ h0 hmono).incl n
          (reflH 0 0 (A.neckRem δ h0 hmono (n + 1) y k v))) =
        Neck.qNo 3 δ h0 hmono n (reflH 0 0 (A.neckRem δ h0 hmono n y k
          ((A.blocks δ h0 hmono).incl n v)))
      exact congrArg _ (valCLM_injective rfl)

/-- **The reinsertion** as an sc-operator. -/
def nodeIns (x y : nodalPts X) (k : Fin (finrank ℝ E)) :
    ScOperator (Neck.scPair δ h0 hmono) (A.blocks δ h0 hmono) where
  lvl n := A.nodeInsL δ h0 hmono n x y k
  incl_comm n p := by
    refine Prod.ext ?_ (funext fun j => nodeInsBlk_incl δ h0 hmono x y k j n p)
    change ((A.blocks δ h0 hmono).incl n (A.nodeInsL δ h0 hmono (n + 1) x y k p)).1 = 0
    exact map_zero ((finPiSc fun _ : A.ι × Fin (finrank ℝ E) => Neck.scCyl δ h0 hmono).incl n)

/-- The pair of a reinsertion vanishes where the reinsertion has no block. -/
lemma nodePair_nodeIns_zero {x y x' y' : nodalPts X} {k k' : Fin (finrank ℝ E)}
    (h : k' ≠ k ∨ (x' ≠ x ∧ x' ≠ y ∧ y' ≠ x ∧ y' ≠ y)) (p : (Neck.scPair δ h0 hmono) 0) :
    A.nodePair δ h0 hmono x' y' k' 0 (A.nodeIns δ h0 hmono x y k 0 p) = 0 := by
  have hj : ∀ {z z' : nodalPts X}, (k' ≠ k ∨ z ≠ z') → (z, k') ≠ (z', k) := fun h e => by
    rcases h with h | h
    · exact h (congrArg Prod.snd e)
    · exact h (congrArg Prod.fst e)
  have ex := A.nodeInsL_other δ h0 hmono 0 (hj (h.imp_right fun h => h.1))
    (hj (h.imp_right fun h => h.2.1)) p
  have ey := A.nodeInsL_other δ h0 hmono 0 (hj (h.imp_right fun h => h.2.2.1))
    (hj (h.imp_right fun h => h.2.2.2)) p
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change ((A.nodeInsL δ h0 hmono 0 x y k p).2 (x', k')).1 = 0
    rw [ex]; rfl
  · change Neck.qPo 3 δ h0 hmono 0 ((A.nodeInsL δ h0 hmono 0 x y k p).2 (x', k')).2 = 0
    rw [ex]; exact map_zero _
  · change Neck.qNo 3 δ h0 hmono 0
      (reflH 0 0 ((A.nodeInsL δ h0 hmono 0 x y k p).2 (y', k')).2) = 0
    rw [ey]
    change Neck.qNo 3 δ h0 hmono 0 (reflH 0 0 0) = 0
    rw [map_zero, map_zero]

/-- The pair of the reinsertion at the same nodal points. -/
lemma nodePair_nodeIns_self {x y : nodalPts X} (hxy : x ≠ y) (k : Fin (finrank ℝ E))
    (p : (Neck.scPair δ h0 hmono) 0) :
    A.nodePair δ h0 hmono x y k 0 (A.nodeIns δ h0 hmono x y k 0 p) =
      (p.1, Neck.qPo 3 δ h0 hmono 0
          (saLX δ h0 hmono le_rfl 0 p.2.1 - p.1 • saEP δ h0 hmono le_rfl 0),
        Neck.qNo 3 δ h0 hmono 0
          (reflH 0 0 (saLY δ h0 hmono le_rfl 0 p.2.2 - p.1 • saEP δ h0 hmono le_rfl 0))) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change ((A.nodeInsL δ h0 hmono 0 x y k p).2 (x, k)).1 = p.1
    rw [nodeInsL_x]; rfl
  · change Neck.qPo 3 δ h0 hmono 0 ((A.nodeInsL δ h0 hmono 0 x y k p).2 (x, k)).2 = _
    rw [nodeInsL_x]; rfl
  · change Neck.qNo 3 δ h0 hmono 0
      (reflH 0 0 ((A.nodeInsL δ h0 hmono 0 x y k p).2 (y, k)).2) = _
    rw [A.nodeInsL_y δ h0 hmono 0 hxy]; rfl

section Anti

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ)

local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)

open Neck in
/-- **The anti-gluing does not see the reinsertion**, for `R ≥ 4`: the reinsertion changes `r⁺`
only for `s ≤ 1` and `r⁻` only for `s ≥ -1`. -/
theorem antiGlue_nodePair_nodeIns (hR : 4 ≤ R) {x y : nodalPts X} (hxy : x ≠ y)
    (k : Fin (finrank ℝ E)) (p : (Neck.scPair δ h0 hmono) 0) :
    (Neck.Phi δ h0 hmono hβ hR2 ϑ 0
      (A.nodePair δ h0 hmono x y k 0 (A.nodeIns δ h0 hmono x y k 0 p))).2 =
      (Neck.Phi δ h0 hmono hβ hR2 ϑ 0 p).2 := by
  obtain ⟨c, p, r⟩ := p
  obtain ⟨v, rfl⟩ : ∃ v : H0, Neck.qPo 3 δ h0 hmono 0 v = p := Submodule.mkQ_surjective _ p
  obtain ⟨w, rfl⟩ : ∃ w : H0, Neck.qNo 3 δ h0 hmono 0 w = r := Submodule.mkQ_surjective _ r
  have hX : Van (Ioi ((0 : ℝ) + 1)) (valCLM _ _ ((saLX δ h0 hmono le_rfl 0
      (Neck.qPo 3 δ h0 hmono 0 v) - c • saEP δ h0 hmono le_rfl 0) - v)) := by
    rw [saLX_mk]
    have e : (mulHL _ (mult_reinsCut 0 (3 + 0)) v - c • saEP δ h0 hmono le_rfl 0) - v =
        (mulHL _ (mult_reinsCut 0 (3 + 0)) v - v) + -(c • saEP δ h0 hmono le_rfl 0) := by abel
    rw [e, map_add, map_neg, map_smul]
    exact Neck.van_add (van_mulHL_sub_self _ (fun s hs => reinsCut_one (le_of_lt hs)) v)
      (Neck.van_neg (Neck.van_smul c (van_saEP le_rfl δ h0 hmono 0)))
  have hY : Van (Iio (-(0 : ℝ) - 1)) (valCLM _ _ (reflH 0 0 (saLY δ h0 hmono le_rfl 0
      (Neck.qNo 3 δ h0 hmono 0 w) - c • saEP δ h0 hmono le_rfl 0) - w)) := by
    rw [saLY_mk]
    have e : reflH 0 0 (mulHL _ (mult_reinsCut 0 (3 + 0)) (reflH 0 0 w) -
        c • saEP δ h0 hmono le_rfl 0) - w = reflH 0 0 ((mulHL _ (mult_reinsCut 0 (3 + 0))
          (reflH 0 0 w) - reflH 0 0 w) + -(c • saEP δ h0 hmono le_rfl 0)) := by
      rw [map_add, map_sub, map_neg, map_sub, Neck.reflH_reflH]; abel
    rw [e]
    refine van_reflH ?_ 0 0 fun s hs => by
      rw [mem_Iio] at hs; change (0 : ℝ) + 1 < 0 - s; linarith
    rw [map_add, map_neg, map_smul]
    exact Neck.van_add (van_mulHL_sub_self _ (fun s hs => reinsCut_one (le_of_lt hs)) _)
      (Neck.van_neg (Neck.van_smul c (van_saEP le_rfl δ h0 hmono 0)))
  have e := congrArg (fun z => (Neck.Phi δ h0 hmono hβ hR2 ϑ 0 z).2)
    (A.nodePair_nodeIns_self δ h0 hmono hxy k
      (c, Neck.qPo 3 δ h0 hmono 0 v, Neck.qNo 3 δ h0 hmono 0 w))
  refine e.trans ?_
  exact Prod.ext (congrArg₂ (· + ·) (saTP_eq δ h0 hmono hR2 (by linarith) hX)
      (saTN_eq δ h0 hmono hR2 (by linarith) hY))
    (congrArg₂ (· + ·) (saBP_eq δ h0 hmono hβ hR2 (by linarith) hX)
      (saBN_eq δ h0 hmono hβ hR2 ϑ (by linarith) hY))

end Anti

/-! ## 3. The splicing on the blocks -/

variable (o : NodeOrder X) {β : ℝ → ℝ} (hβ : IsCutoff β) (hδ : 0 < δ 0)

/-- `π_a` fixes `x ∈ E` exactly when `⊖_a x = 0`, for `0 < |a| < 1/2`. -/
lemma spl249_eq_self_iff {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (x : (Neck.scPair δ h0 hmono) 0) :
    Neck.spl249_proj δ h0 hmono hβ a x = x ↔
      (Neck.Phi δ h0 hmono hβ (Neck.two_le_glLength ha0 ha) (glTwist a) 0 x).2 = 0 := by
  have e : Neck.spl249_proj δ h0 hmono hβ a =
      Neck.piLvl δ h0 hmono hβ (Neck.two_le_glLength ha0 ha) (glTwist a) 0 :=
    dif_pos (And.intro ha0 ha)
  rw [e]
  exact Neck.piLvl_eq_self_iff δ h0 hmono hβ _ _ 0 x

/-- **The insertion of the splicing of Theorem 2.49 at all the nodes**, in all the coordinates. -/
def sectionInsertion :
    Insertion (Neck.spl249_splicing δ h0 hmono hβ hδ) (A.blocks δ h0 hmono) X.nodes where
  ι := X.nodes × Fin (finrank ℝ E)
  node i := i.1
  pair i := A.nodePair δ h0 hmono (o.fst i.1) (o.snd i.1) i.2
  ins i := A.nodeIns δ h0 hmono (o.fst i.1) (o.snd i.1) i.2
  ball := rfl
  proj_zero x := by
    change Neck.spl249_proj δ h0 hmono hβ 0 x = x
    simp [Neck.spl249_proj]
  pair_ins_ne := by
    rintro ⟨n, k⟩ ⟨n', k'⟩ h x
    refine A.nodePair_nodeIns_zero δ h0 hmono ?_ x
    by_cases hk : k' = k
    · subst hk
      have hn : n' ≠ n := fun e => h (by rw [e])
      exact Or.inr ⟨o.fst_ne_fst hn, o.fst_ne_snd' hn, (o.fst_ne_snd' hn.symm).symm,
        o.snd_ne_snd hn⟩
    · exact Or.inl hk
  near i a ha x := by
    change Neck.spl249_proj δ h0 hmono hβ a _ = _
    by_cases h : a = 0
    · subst h; simp [Neck.spl249_proj]
    · rw [spl249_eq_self_iff δ h0 hmono hβ h ha, map_sub]
      exact sub_eq_zero.2 (A.antiGlue_nodePair_nodeIns δ h0 hmono hβ _ _
        (Neck.four_lt_glLength h ha).le (o.fst_ne_snd i.1) i.2 x)

/-- **The projection `π_a` of all the nodes on the blocks**, `a = (a_n)`. -/
def splicingProj (a : X.nodes → ℂ) : (A.blocks δ h0 hmono) 0 →L[ℝ] (A.blocks δ h0 hmono) 0 :=
  (A.sectionInsertion δ h0 hmono o hβ hδ).proj a

/-- The projection implanted at the node `n`. -/
def splicingProjAt (n : X.nodes) (a : ℂ) :
    (A.blocks δ h0 hmono) 0 →L[ℝ] (A.blocks δ h0 hmono) 0 :=
  (A.sectionInsertion δ h0 hmono o hβ hδ).projAt n a

/-- `π_a v = v + ∑_{n,k} L_{n,k}(π_{a_n}(P_{n,k} v) - P_{n,k} v)`. -/
lemma splicingProj_apply (a : X.nodes → ℂ) (v : (A.blocks δ h0 hmono) 0) :
    A.splicingProj δ h0 hmono o hβ hδ a v =
      v + ∑ i : X.nodes × Fin (finrank ℝ E),
        A.nodeIns δ h0 hmono (o.fst i.1) (o.snd i.1) i.2 0
          (Neck.spl249_proj δ h0 hmono hβ (a i.1)
              (A.nodePair δ h0 hmono (o.fst i.1) (o.snd i.1) i.2 0 v) -
            A.nodePair δ h0 hmono (o.fst i.1) (o.snd i.1) i.2 0 v) :=
  (A.sectionInsertion δ h0 hmono o hβ hδ).proj_apply a v

/-- **The projections of different nodes commute.** -/
theorem splicingProjAt_comm {n n' : X.nodes} (h : n ≠ n') (a b : ℂ)
    (v : (A.blocks δ h0 hmono) 0) :
    A.splicingProjAt δ h0 hmono o hβ hδ n a (A.splicingProjAt δ h0 hmono o hβ hδ n' b v) =
      A.splicingProjAt δ h0 hmono o hβ hδ n' b (A.splicingProjAt δ h0 hmono o hβ hδ n a v) :=
  (A.sectionInsertion δ h0 hmono o hβ hδ).projAt_comm h a b v

/-- **`π_a` is the product of the projections of the nodes, in any order.** -/
theorem splicingProj_eq_prod (a : X.nodes → ℂ) (l : List X.nodes) (hl : l.Nodup)
    (hall : ∀ n, n ∈ l) (v : (A.blocks δ h0 hmono) 0) :
    A.splicingProj δ h0 hmono o hβ hδ a v =
      l.foldr (fun n w => A.splicingProjAt δ h0 hmono o hβ hδ n (a n) w) v :=
  (A.sectionInsertion δ h0 hmono o hβ hδ).proj_eq_prod a l hl hall v

/-- **`π_0 = id`.** -/
theorem splicingProj_zero (v : (A.blocks δ h0 hmono) 0) :
    A.splicingProj δ h0 hmono o hβ hδ 0 v = v :=
  (A.sectionInsertion δ h0 hmono o hβ hδ).proj_zero' v

/-- **`π_a ∘ π_a = π_a`.** -/
theorem splicingProj_proj {a : X.nodes → ℂ} (ha : ∀ n, ‖a n‖ < 1 / 2)
    (v : (A.blocks δ h0 hmono) 0) :
    A.splicingProj δ h0 hmono o hβ hδ a (A.splicingProj δ h0 hmono o hβ hδ a v) =
      A.splicingProj δ h0 hmono o hβ hδ a v :=
  (A.sectionInsertion δ h0 hmono o hβ hδ).proj_proj ha v

/-- **The disc blocks are not changed.** -/
theorem splicingProj_fst (a : X.nodes → ℂ) (v : (A.blocks δ h0 hmono) 0) :
    (A.splicingProj δ h0 hmono o hβ hδ a v).1 = v.1 := by
  rw [splicingProj_apply]
  have h := map_sum (ContinuousLinearMap.fst ℝ
      ((finPiSc fun _ : A.ι × Fin (finrank ℝ E) => Neck.scCyl δ h0 hmono) 0)
      ((finPiSc fun _ : nodalPts X × Fin (finrank ℝ E) => Neck.scCylC δ h0 hmono) 0))
    (fun i : X.nodes × Fin (finrank ℝ E) => A.nodeIns δ h0 hmono (o.fst i.1) (o.snd i.1) i.2 0
      (Neck.spl249_proj δ h0 hmono hβ (a i.1)
          (A.nodePair δ h0 hmono (o.fst i.1) (o.snd i.1) i.2 0 v) -
        A.nodePair δ h0 hmono (o.fst i.1) (o.snd i.1) i.2 0 v)) Finset.univ
  refine (congrArg (v.1 + ·) (h.trans (Finset.sum_eq_zero fun i _ => rfl))).trans (add_zero _)

/-- **The fibre of the splicing core over `a`**: `π_a v = v` exactly when the anti-gluing
`⊖_{a_n}` of the pair of `v` vanishes at every node with `a_n ≠ 0`, in all the coordinates.  At a
node with `a_n = 0` there is no condition. -/
theorem splicingProj_eq_self_iff {a : X.nodes → ℂ} (ha : ∀ n, ‖a n‖ < 1 / 2)
    (v : (A.blocks δ h0 hmono) 0) :
    A.splicingProj δ h0 hmono o hβ hδ a v = v ↔ ∀ (n : X.nodes) (hn : a n ≠ 0) k,
      (Neck.Phi δ h0 hmono hβ (Neck.two_le_glLength hn (ha n)) (glTwist (a n)) 0
        (A.nodePair δ h0 hmono (o.fst n) (o.snd n) k 0 v)).2 = 0 := by
  refine ((A.sectionInsertion δ h0 hmono o hβ hδ).proj_eq_self_iff ha v).trans ?_
  constructor
  · intro h n hn k
    exact (spl249_eq_self_iff δ h0 hmono hβ hn (ha n) _).1 (h (n, k) hn)
  · rintro h ⟨n, k⟩ hn
    exact (spl249_eq_self_iff δ h0 hmono hβ hn (ha n) _).2 (h n hn k)

/-- **Theorem 2.49 for all the nodes at once**: `(a, v) ↦ π_a v` is sc-smooth on
`(B_{1/2})^{#D} ⊕ blocks`. -/
theorem memoir_theorem_2_49_nodes :
    IsScSmooth (parU (X.nodes → ℂ) (A.blocks δ h0 hmono) (1 / 2))
      fun p : (parDom (X.nodes → ℂ) (A.blocks δ h0 hmono)) 0 =>
        A.splicingProj δ h0 hmono o hβ hδ p.1 p.2 :=
  (A.sectionInsertion δ h0 hmono o hβ hδ).isScSmooth_proj

/-- **The splicing on the blocks**, with parameters in `(B_{1/2})^{#D}`. -/
def blockSplicing : ScSplicing (ScBanach.const (X.nodes → ℂ)) (A.blocks δ h0 hmono) univ :=
  (A.sectionInsertion δ h0 hmono o hβ hδ).splicing

/-! ## 4. The splicing on an invariant subspace and its core -/

/-- **`F` is invariant under `π_a` for `|a| < r`.** -/
def SplicingInvariant (F : Submodule ℝ ((A.blocks δ h0 hmono) 0)) (r : ℝ) : Prop :=
  ∀ a : X.nodes → ℂ, ‖a‖ < r → ∀ v ∈ F, A.splicingProj δ h0 hmono o hβ hδ a v ∈ F

variable {A δ h0 hmono o hβ hδ}

lemma SplicingInvariant.closure {F : Submodule ℝ ((A.blocks δ h0 hmono) 0)} {r : ℝ}
    (h : A.SplicingInvariant δ h0 hmono o hβ hδ F r) :
    A.SplicingInvariant δ h0 hmono o hβ hδ F.topologicalClosure r := fun a ha _ hv =>
  map_mem_closure (A.splicingProj δ h0 hmono o hβ hδ a).continuous hv fun w hw => h a ha w hw

section Sub

variable {F : Submodule ℝ ((A.blocks δ h0 hmono) 0)} (hF : (A.blocks δ h0 hmono).IsScSubspace F)
  {r : ℝ} (hr : r ≤ 1 / 2) (hinv : A.SplicingInvariant δ h0 hmono o hβ hδ F r)

/-- **The splicing on an invariant sc-subspace `F`**, for `|a| < r`. -/
def subspaceSplicing :
    ScSplicing (ScBanach.const (X.nodes → ℂ)) ((A.blocks δ h0 hmono).ofSubspace hF) univ :=
  (A.sectionInsertion δ h0 hmono o hβ hδ).restrict hF hr hinv

lemma subspaceSplicing_proj_val {a : X.nodes → ℂ} (ha : ‖a‖ < r)
    (v : ((A.blocks δ h0 hmono).ofSubspace hF) 0) :
    ((subspaceSplicing hF hr hinv).proj a v).1 = A.splicingProj δ h0 hmono o hβ hδ a v.1 :=
  (A.sectionInsertion δ h0 hmono o hβ hδ).projOn_val hF hinv ha v

variable (V : ScBanach)

/-- **The splicing core `K = {(a, v, η) | |a| < r, η ∈ F, π_a η = η}`** (memoir p. 68), with a
parameter `v ∈ V` on which `π` does not depend. -/
def splicingCore : Set ((((ScBanach.const (X.nodes → ℂ)).prod V).prod
    ((A.blocks δ h0 hmono).ofSubspace hF)) 0) :=
  ((subspaceSplicing hF hr hinv).withParam V).core

lemma mem_splicingCore {p : (((ScBanach.const (X.nodes → ℂ)).prod V).prod
    ((A.blocks δ h0 hmono).ofSubspace hF)) 0} :
    p ∈ splicingCore hF hr hinv V ↔
      ‖(p.1.1 : X.nodes → ℂ)‖ < r ∧
        A.splicingProj δ h0 hmono o hβ hδ p.1.1 p.2.1 = p.2.1 := by
  have h := (A.sectionInsertion δ h0 hmono o hβ hδ).mem_restrict_core hF hr hinv
    (p := (p.1.1, p.2))
  constructor
  · rintro ⟨h1, h2⟩; exact h.1 ⟨h1.1, h2⟩
  · intro hp; have := h.2 hp; exact ⟨⟨this.1, mem_univ _⟩, this.2⟩

/-- **The points over `a = 0`**: every `(0, v, η)` belongs to `K`. -/
lemma zero_mem_splicingCore (hr0 : 0 < r) (v : V 0)
    (η : ((A.blocks δ h0 hmono).ofSubspace hF) 0) :
    ((((0 : X.nodes → ℂ), v), η) : (((ScBanach.const (X.nodes → ℂ)).prod V).prod
      ((A.blocks δ h0 hmono).ofSubspace hF)) 0) ∈ splicingCore hF hr hinv V :=
  (mem_splicingCore hF hr hinv V).2
    ⟨by simpa using hr0, A.splicingProj_zero δ h0 hmono o hβ hδ _⟩

/-- **Every open subset `O` of the splicing core is an sc-smooth retract**, (3.1). -/
theorem isScRetract_splicingCore {U : Set ((((ScBanach.const (X.nodes → ℂ)).prod V).prod
    ((A.blocks δ h0 hmono).ofSubspace hF)) 0)} (hU : IsOpen U) :
    IsScRetract (((ScBanach.const (X.nodes → ℂ)).prod V).prod
      ((A.blocks δ h0 hmono).ofSubspace hF)) univ (splicingCore hF hr hinv V ∩ U) :=
  ((subspaceSplicing hF hr hinv).withParam V).isScRetract_core_inter hU

variable {U : Set ((((ScBanach.const (X.nodes → ℂ)).prod V).prod
    ((A.blocks δ h0 hmono).ofSubspace hF)) 0)} (hU : IsOpen U)
  (o₀ : ↥(splicingCore hF hr hinv V ∩ U))

/-- **The M-polyfold `O = K ∩ U`.** -/
def corePolyfold : MPolyfold (ULift.{1} ↥(splicingCore hF hr hinv V ∩ U)) :=
  retractPolyfold (isScRetract_splicingCore hF hr hinv V hU) o₀

/-- The degeneracy index of `O` vanishes. -/
theorem degIndex_corePolyfold (x : ULift.{1} ↥(splicingCore hF hr hinv V ∩ U)) :
    (corePolyfold hF hr hinv V hU o₀).degIndex x = 0 := degIndex_retractPolyfold _ _ x

/-- **`∂O = ∅`.** -/
theorem boundary_corePolyfold : (corePolyfold hF hr hinv V hU o₀).boundary = ∅ :=
  boundary_retractPolyfold _ _

end Sub

end HolAtlas

end GWMemoir.General
