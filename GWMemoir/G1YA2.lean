import GWMemoir.G1YA1
import GWMemoir.GwIsoQOutSc
import Polyfold.Chapter1.ExpositionLemmas

/-!
# Transport of glued maps between the tori, as sc-operators

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 45–47), §3.1
(the scale `H^{3+m,δ_m}_c`, p. 66), and Definitions 1.1.4, 1.1.6 of the book (sc-operators,
sc-subspaces), at the self-node of `sphereNode`, for the constant map into `Q = E`.

For `0 < |a|, |a'| < a₁` and a smooth local diffeomorphism `Φ` of `S¹ × S¹` (`G1yaLoc`), let
`w = P_Φ v` be the point of the core fibre `K_{a'}` with `⊕_{a'} η_w = (⊕_a η_v) ∘ Φ`.

* `g1ya_opL`, **`g1ya_op`**: `v ↦ P_Φ v` is an sc-operator of `H^{3,δ₀}_c` with values in
  `K_{a'}`: on level `0` by the closed graph theorem, since `⊕_a η_v` is pointwise continuous in
  `v` and `⊕_{a'}` is injective on `K_{a'}`; on level `m` by `gwIsoQOS_isScOperator_of_lvl`,
  since `w ∈ K_{a'}` is on level `m` exactly when `⊕_{a'} η_w ∈ H^{3+m}`.
* **`g1ya_op_G`**, `g1ya_op_proj`, **`g1ya_op_eq_iff`**: the defining relation.
* **`g1ya_op_comp`**: `P_Ψ ∘ P_Φ = P_{Φ ∘ Ψ}`; `g1ya_op_id_of_mem`: for `a = a'` and `Φ = 1` it is
  the identity on `K_a`.
* `g1ya_fib_isScSubspace`, `g1ya_K`: `K_a` is an sc-subspace of `H^{3,δ₀}_c`, and so an
  sc-Banach space; **`g1ya_iso`**: for `Φ`, `Ψ` inverse to each other, the sc-isomorphism
  `K_a → K_{a'}`, `v ↦ P_Φ v`; **`g1ya_iso_id`**: the sc-isomorphism `(⊕_{a'})⁻¹ ∘ ⊕_a`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Composition of local diffeomorphisms, sc-isomorphisms of sc-subspaces -/

section Gen

lemma G1yaLoc.comp {Φ Ψ : G1yaT → G1yaT} (hΦ : G1yaLoc Φ) (hΨ : G1yaLoc Ψ) :
    G1yaLoc (Φ ∘ Ψ) := fun p => by
  obtain ⟨ψ, φ, h⟩ := hΨ p
  obtain ⟨ψ', φ', h'⟩ := hΦ (ψ p)
  refine ⟨ψ' ∘ ψ, φ ∘ φ', ?_⟩
  have hc : ContinuousAt ψ p := h.self_of_nhds.1.continuousAt
  filter_upwards [h, hc.eventually h'] with q hq hq'
  refine ⟨hq'.1.comp q hq.1, ?_, ?_, ?_⟩
  · change φ (φ' (ψ' (ψ q))) = q
    rw [hq'.2.1, hq.2.1]
  · refine DifferentiableAt.comp _ ?_ hq'.2.2.1
    change DifferentiableAt ℝ φ (φ' (ψ' (ψ q)))
    rw [hq'.2.1]
    exact hq.2.2.1
  · change Φ (Ψ (g1ya_mk q)) = g1ya_mk (ψ' (ψ q))
    rw [hq.2.2.2, hq'.2.2.2]

variable {X : ScBanach} {A B : Submodule ℝ (X 0)}

/-- An sc-operator which maps `A` into `B`, on level `m` of the sc-subspaces. -/
def g1ya_subL (T : ScOperator X X) (hT : ∀ x ∈ A, T 0 x ∈ B) (m : ℕ) :
    X.levelSub A m →L[ℝ] X.levelSub B m :=
  ((T m).comp (X.levelSub A m).subtypeL).codRestrict (X.levelSub B m) fun x =>
    (ScBanach.mem_levelSub X).2 (by
      change X.toBase m (T m x.1) ∈ B
      rw [T.toBase_comm]
      exact hT _ x.2)

lemma g1ya_subL_inv (T T' : ScOperator X X) (hT : ∀ x ∈ A, T 0 x ∈ B)
    (hT' : ∀ x ∈ B, T' 0 x ∈ A) (h1 : ∀ x ∈ A, T' 0 (T 0 x) = x) (m : ℕ)
    (x : X.levelSub A m) : g1ya_subL T' hT' m (g1ya_subL T hT m x) = x :=
  Subtype.ext (X.toBase_injective m (by
    change X.toBase m (T' m (T m x.1)) = X.toBase m x.1
    rw [T'.toBase_comm, T.toBase_comm]
    exact h1 _ x.2))

/-- **The sc-isomorphism between two sc-subspaces** given by sc-operators which are inverse to
each other on them. -/
def g1ya_subIso (hA : X.IsScSubspace A) (hB : X.IsScSubspace B) (T T' : ScOperator X X)
    (hT : ∀ x ∈ A, T 0 x ∈ B) (hT' : ∀ x ∈ B, T' 0 x ∈ A)
    (h1 : ∀ x ∈ A, T' 0 (T 0 x) = x) (h2 : ∀ x ∈ B, T 0 (T' 0 x) = x) :
    ScIso (X.ofSubspace hA) (X.ofSubspace hB) where
  lvl m := ContinuousLinearEquiv.equivOfInverse (g1ya_subL T hT m) (g1ya_subL T' hT' m)
    (g1ya_subL_inv T T' hT hT' h1 m) (g1ya_subL_inv T' T hT' hT h2 m)
  incl_comm m x := Subtype.ext (T.incl_comm m x.1)

lemma g1ya_subIso_coe (hA : X.IsScSubspace A) (hB : X.IsScSubspace B) (T T' : ScOperator X X)
    (hT : ∀ x ∈ A, T 0 x ∈ B) (hT' : ∀ x ∈ B, T' 0 x ∈ A)
    (h1 : ∀ x ∈ A, T' 0 (T 0 x) = x) (h2 : ∀ x ∈ B, T 0 (T' 0 x) = x) (m : ℕ)
    (x : (X.ofSubspace hA) m) :
    (g1ya_subIso hA hB T T' hT hT' h1 h2 m x).1 = T m x.1 := rfl

lemma g1ya_subIso_symm_coe (hA : X.IsScSubspace A) (hB : X.IsScSubspace B)
    (T T' : ScOperator X X)
    (hT : ∀ x ∈ A, T 0 x ∈ B) (hT' : ∀ x ∈ B, T' 0 x ∈ A)
    (h1 : ∀ x ∈ A, T' 0 (T 0 x) = x) (h2 : ∀ x ∈ B, T 0 (T' 0 x) = x) (m : ℕ)
    (x : (X.ofSubspace hB) m) :
    ((g1ya_subIso hA hB T T' hT hT' h1 h2 m).symm x).1 = T' m x.1 := rfl

end Gen

/-! ## 2. The operator `P_Φ` -/

section Op

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a a' a'' : ℂ}
  (ha0 : a ≠ 0) (ha1 : ‖a‖ < gwIsoKP_a1 A hF)
  (ha0' : a' ≠ 0) (ha1' : ‖a'‖ < gwIsoKP_a1 A hF)
  (ha0'' : a'' ≠ 0) (ha1'' : ‖a''‖ < gwIsoKP_a1 A hF)
  {Φ Ψ : G1yaT → G1yaT} (hΦ : G1yaLoc Φ) (hΨ : G1yaLoc Ψ)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "GG" => g1ya_G hD β ha0 (gwIsoKP_a1_half hF ha1)
local notation "GG'" => g1ya_G hD β ha0' (gwIsoKP_a1_half hF ha1')
local notation "GG''" => g1ya_G hD β ha0'' (gwIsoKP_a1_half hF ha1'')

/-- `w = P_Φ v`: `w` lies in the core fibre `K_{a'}` and `⊕_{a'} η_w = (⊕_a η_v) ∘ Φ`. -/
def g1ya_rel (Φ : G1yaT → G1yaT) (v w : SE 0) : Prop :=
  gwIsoLS_proj S j hβ hF hD a' w = w ∧ GG' w = GG v ∘ Φ

include hS hδ0 hΦ in
lemma g1ya_rel_exists (v : SE 0) :
    ∃ w, g1ya_rel S j hD hF hβ ha0 ha1 ha0' ha1' Φ v w :=
  g1ya_G_exists S j hD hS hF hδ0 hβ ha0' ha1'
    (g1ya_Hk_comp hΦ (g1ya_G_mem hD hS hF hβ ha0 ha1 v))

include hS hδ0 in
lemma g1ya_rel_unique {v w w' : SE 0}
    (h : g1ya_rel S j hD hF hβ ha0 ha1 ha0' ha1' Φ v w)
    (h' : g1ya_rel S j hD hF hβ ha0 ha1 ha0' ha1' Φ v w') : w = w' :=
  g1ya_G_inj S j hD hS hF hδ0 hβ ha0' ha1' h.1 h'.1 (h.2.trans h'.2.symm)

/-- `v ↦ P_Φ v` as a linear map on level `0`. -/
def g1ya_opL : SE 0 →ₗ[ℝ] SE 0 where
  toFun v := (g1ya_rel_exists S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ v).choose
  map_add' v v' := by
    have r := fun v => (g1ya_rel_exists S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ v).choose_spec
    refine g1ya_rel_unique S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' (r (v + v')) ⟨?_, ?_⟩
    · rw [map_add, (r v).1, (r v').1]
    · rw [map_add, (r v).2, (r v').2, map_add]
      rfl
  map_smul' c v := by
    have r := fun v => (g1ya_rel_exists S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ v).choose_spec
    refine g1ya_rel_unique S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' (r (c • v)) ⟨?_, ?_⟩
    · rw [RingHom.id_apply, map_smul, (r v).1]
    · rw [RingHom.id_apply, map_smul, (r v).2, map_smul]
      rfl

lemma g1ya_opL_rel (v : SE 0) :
    g1ya_rel S j hD hF hβ ha0 ha1 ha0' ha1' Φ v
      (g1ya_opL S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ v) :=
  (g1ya_rel_exists S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ v).choose_spec

include hS hδ0 in
/-- The graph of `v ↦ P_Φ v` is closed: it is given by pointwise conditions. -/
theorem g1ya_opL_isClosed_graph :
    IsClosed ((g1ya_opL S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ).graph :
      Set (SE 0 × SE 0)) := by
  have e : ((g1ya_opL S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ).graph : Set (SE 0 × SE 0)) =
      {p | gwIsoLS_proj S j hβ hF hD a' p.2 = p.2} ∩
        ⋂ t, {p | GG' p.2 t = GG p.1 (Φ t)} := by
    ext p
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff]
    simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_iInter]
    constructor
    · intro h
      rw [h]
      have r := g1ya_opL_rel S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ p.1
      exact ⟨r.1, fun t => congrFun r.2 t⟩
    · rintro ⟨h1, h2⟩
      exact g1ya_rel_unique S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' ⟨h1, funext h2⟩
        (g1ya_opL_rel S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ p.1)
  rw [e]
  refine (isClosed_eq ((gwIsoLS_proj S j hβ hF hD a').continuous.comp continuous_snd)
    continuous_snd).inter (isClosed_iInter fun t => isClosed_eq ?_ ?_)
  · exact (g1ya_G_continuous hD ha0' _ t).comp continuous_snd
  · exact (g1ya_G_continuous hD ha0 _ (Φ t)).comp continuous_fst

/-- **`P_Φ` as a bounded operator on level `0`** (closed graph). -/
def g1ya_opC : SE 0 →L[ℝ] SE 0 :=
  ContinuousLinearMap.ofIsClosedGraph
    (g1ya_opL_isClosed_graph S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ)

lemma g1ya_opC_rel (v : SE 0) :
    g1ya_rel S j hD hF hβ ha0 ha1 ha0' ha1' Φ v
      (g1ya_opC S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ v) :=
  g1ya_opL_rel S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ v

/-- `P_Φ v` lies on level `m` when `v` does. -/
lemma g1ya_opC_lvl (m : ℕ) (v : SE m) :
    ∃ y : SE m, (sectionSc A δ h0 hmono hD).toBase m y =
      g1ya_opC S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ
        ((sectionSc A δ h0 hmono hD).toBase m v) := by
  have r := g1ya_opC_rel S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ
    ((sectionSc A δ h0 hmono hD).toBase m v)
  refine (g1ya_G_lvl_iff S j hD hS hF hδ0 hβ ha0' ha1' m r.1).2 ?_
  rw [r.2]
  exact g1ya_Hk_comp hΦ (g1ya_G_mem_lvl hD hS hF hβ ha0 ha1 ⟨v, rfl⟩)

/-- **The sc-operator `P_Φ : H^{3,δ₀}_c → H^{3,δ₀}_c`**, `⊕_{a'} η_{P_Φ v} = (⊕_a η_v) ∘ Φ`, with
values in the core fibre `K_{a'}`. -/
def g1ya_op : ScOperator SE SE :=
  IsScOperator.toScOperator (gwIsoQOS_isScOperator_of_lvl _
    (g1ya_opC_lvl S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ))

local notation "OP" => g1ya_op S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1'

lemma g1ya_op_rel (v : SE 0) : g1ya_rel S j hD hF hβ ha0 ha1 ha0' ha1' Φ v (OP hΦ 0 v) := by
  have e : OP hΦ 0 = g1ya_opC S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ :=
    IsScOperator.toScOperator_zero _
  rw [e]
  exact g1ya_opC_rel S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ v

/-- `P_Φ v` lies in the core fibre `K_{a'}`. -/
theorem g1ya_op_proj (v : SE 0) :
    gwIsoLS_proj S j hβ hF hD a' (OP hΦ 0 v) = OP hΦ 0 v :=
  (g1ya_op_rel S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ v).1

/-- **`⊕_{a'} η_{P_Φ v} = (⊕_a η_v) ∘ Φ`.** -/
theorem g1ya_op_G (v : SE 0) : GG' (OP hΦ 0 v) = GG v ∘ Φ :=
  (g1ya_op_rel S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ v).2

/-- **`P_Φ v` is the only point of `K_{a'}` with the glued map `(⊕_a η_v) ∘ Φ`.** -/
theorem g1ya_op_eq_iff (v w : SE 0) :
    OP hΦ 0 v = w ↔ gwIsoLS_proj S j hβ hF hD a' w = w ∧ GG' w = GG v ∘ Φ := by
  constructor
  · rintro rfl
    exact g1ya_op_rel S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ v
  · intro h
    exact g1ya_rel_unique S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1'
      (g1ya_op_rel S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ v) h

/-- **Composition**: `P_Ψ ∘ P_Φ = P_{Φ ∘ Ψ}`, for the three tori `S_a`, `S_{a'}`, `S_{a''}`. -/
theorem g1ya_op_comp :
    (g1ya_op S j hD hS hF hδ0 hβ ha0' ha1' ha0'' ha1'' hΨ).comp (OP hΦ) =
      g1ya_op S j hD hS hF hδ0 hβ ha0 ha1 ha0'' ha1'' (hΦ.comp hΨ) := by
  refine ScOperator.ext_base (ContinuousLinearMap.ext fun v => ?_)
  rw [ScOperator.comp_apply, g1ya_op_eq_iff]
  refine ⟨g1ya_op_proj S j hD hS hF hδ0 hβ ha0 ha1 ha0'' ha1'' _ v, ?_⟩
  rw [g1ya_op_G, g1ya_op_G]
  rfl

/-- The same on points. -/
lemma g1ya_op_op (v : SE 0) :
    g1ya_op S j hD hS hF hδ0 hβ ha0' ha1' ha0'' ha1'' hΨ 0 (OP hΦ 0 v) =
      g1ya_op S j hD hS hF hδ0 hβ ha0 ha1 ha0'' ha1'' (hΦ.comp hΨ) 0 v := by
  rw [← g1ya_op_comp S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' ha0'' ha1'' hΦ hΨ]
  rfl

/-- **For `a' = a` and a map `Φ` which is the identity, `P_Φ` is the identity on `K_a`.** -/
theorem g1ya_op_id_of_mem (h1 : ∀ t, Φ t = t) {v : SE 0}
    (hv : gwIsoLS_proj S j hβ hF hD a v = v) :
    g1ya_op S j hD hS hF hδ0 hβ ha0 ha1 ha0 ha1 hΦ 0 v = v :=
  (g1ya_op_eq_iff S j hD hS hF hδ0 hβ ha0 ha1 ha0 ha1 hΦ v v).2
    ⟨hv, funext fun t => congrArg (GG v) (h1 t).symm⟩

/-! ## 3. The core fibres as sc-Banach spaces, and the sc-isomorphisms between them -/

include hS hδ0 ha0 ha1 in
/-- **`K_a` is an sc-subspace of `H^{3,δ₀}_c`**: the range of the idempotent sc-operator
`v ↦ (⊕_a)⁻¹(⊕_a η_v)`. -/
theorem g1ya_fib_isScSubspace :
    (sectionSc A δ h0 hmono hD).IsScSubspace (gwIsoIC_fib S j hD hF hβ (a := a)) := by
  set P := g1ya_op S j hD hS hF hδ0 hβ ha0 ha1 ha0 ha1 g1ya_loc_id
  have hid : ∀ x, gwIsoLS_proj S j hβ hF hD a x = x → P 0 x = x := fun x hx =>
    g1ya_op_id_of_mem S j hD hS hF hδ0 hβ ha0 ha1 g1ya_loc_id (fun _ => rfl) hx
  have hpr := g1ya_op_proj S j hD hS hF hδ0 hβ ha0 ha1 ha0 ha1 g1ya_loc_id
  have e : LinearMap.range (P 0 : SE 0 →ₗ[ℝ] SE 0) = gwIsoIC_fib S j hD hF hβ (a := a) := by
    ext x
    rw [gwIsoIC_mem_fib]
    constructor
    · rintro ⟨y, rfl⟩
      exact hpr y
    · intro hx
      exact ⟨x, hid x hx⟩
  rw [← e]
  exact (ScBanach.isScSplitting_of_idem P fun x => hid _ (hpr x)).1

/-- **The sc-Banach space `K_a`**, with the levels `K_a ∩ H^{3+m,δ_m}_c`. -/
def g1ya_K : ScBanach :=
  (sectionSc A δ h0 hmono hD).ofSubspace (g1ya_fib_isScSubspace S j hD hS hF hδ0 hβ ha0 ha1)

/-- **The sc-isomorphism `K_a → K_{a'}`, `v ↦ P_Φ v`**, for a diffeomorphism `Φ` of `S¹ × S¹`
with inverse `Ψ`. -/
def g1ya_iso (h1 : ∀ t, Φ (Ψ t) = t) (h2 : ∀ t, Ψ (Φ t) = t) :
    ScIso (g1ya_K S j hD hS hF hδ0 hβ ha0 ha1) (g1ya_K S j hD hS hF hδ0 hβ ha0' ha1') :=
  g1ya_subIso _ _ (OP hΦ) (g1ya_op S j hD hS hF hδ0 hβ ha0' ha1' ha0 ha1 hΨ)
    (fun x _ => (gwIsoIC_mem_fib S j hD hF hβ _).2
      (g1ya_op_proj S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ x))
    (fun x _ => (gwIsoIC_mem_fib S j hD hF hβ _).2
      (g1ya_op_proj S j hD hS hF hδ0 hβ ha0' ha1' ha0 ha1 hΨ x))
    (fun x hx => (g1ya_op_op S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' ha0 ha1 hΦ hΨ x).trans
      (g1ya_op_id_of_mem S j hD hS hF hδ0 hβ ha0 ha1 _ h1
        ((gwIsoIC_mem_fib S j hD hF hβ _).1 hx)))
    (fun x hx => (g1ya_op_op S j hD hS hF hδ0 hβ ha0' ha1' ha0 ha1 ha0' ha1' hΨ hΦ x).trans
      (g1ya_op_id_of_mem S j hD hS hF hδ0 hβ ha0' ha1' _ h2
        ((gwIsoIC_mem_fib S j hD hF hβ _).1 hx)))

/-- On every level the sc-isomorphism is `P_Φ`. -/
lemma g1ya_iso_coe (h1 : ∀ t, Φ (Ψ t) = t) (h2 : ∀ t, Ψ (Φ t) = t) (m : ℕ)
    (x : (g1ya_K S j hD hS hF hδ0 hβ ha0 ha1) m) :
    (g1ya_iso S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' hΦ hΨ h1 h2 m x).1 = OP hΦ m x.1 := rfl

/-- **The sc-isomorphism `(⊕_{a'})⁻¹ ∘ ⊕_a : K_a → K_{a'}`**, for all `0 < |a|, |a'| < a₁`. -/
def g1ya_iso_id :
    ScIso (g1ya_K S j hD hS hF hδ0 hβ ha0 ha1) (g1ya_K S j hD hS hF hδ0 hβ ha0' ha1') :=
  g1ya_iso S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' g1ya_loc_id g1ya_loc_id (fun _ => rfl)
    fun _ => rfl

/-- **`⊕_{a'}` of the image is `⊕_a`.** -/
theorem g1ya_iso_id_G (x : (g1ya_K S j hD hS hF hδ0 hβ ha0 ha1) 0) :
    GG' (g1ya_iso_id S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' 0 x).1 = GG x.1 :=
  g1ya_op_G S j hD hS hF hδ0 hβ ha0 ha1 ha0' ha1' g1ya_loc_id x.1

end Op

end GWMemoir
