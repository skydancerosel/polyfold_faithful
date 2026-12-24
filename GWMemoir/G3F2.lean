import GWMemoir.G3F1
import GWMemoir.G3C4
import GWMemoir.G3D1
import GWMemoir.G3E3

/-!
# The perturbed solutions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 and Theorem 1.12, for
`g = 1`, `m = 1`, `A = 0` and the target `E / Λ`.  Data: auxiliary data `X`, the scalar data `N`,
`e₀ ≠ 0`, the branches `g3Br`, a function `β` on the charts with `β = 1` at the zeros of `∂̄_{J₀}`,
and `t ≠ 0`.

* **`g3f_node_zero`**: over an object with a node `∂̄_{J₀}(q) = r · value l` implies `r = 0`.
* **`g3f_smooth_zero`**: over an object without node it implies `∂̄_{J₀}(q) = 0`, and
  `r = 0` or `value l = 0`.
* `G3fOne`: this property of `β`; `g3f_cut_one`: a cut-off function around the solution set of
  `∂̄_{J₀}` has it.
* **`g3f_zero`**: if `∂̄_{J₀}(q) = t β(q) · value l`, then the object of `q` is a constant map,
  `β(q) = 1`, its domain has no node and is isomorphic to `T_{τs}`, and `value l = 0`;
  `g3f_shape`: the shapes `τ` with `C ≅ T_τ` are then those in the orbit of `τs`.
* `g3f_card_zero`: over an object with domain `≅ T_{τs}` two of the 24 values are `0`.
* **`g3f_pos_iff`**: for `b' = t β b` the weight `Λ_{b'}(∂̄_{J₀}(y))` is positive exactly at the
  points `y` of the model isomorphic to a point of the sheet `g3eSheet τs`;
  **`g3f_support`**: the same in the orbit space; **`g3f_weight`**: it is `2/24` there.
* **`g3f_branches`**: of 24 local sc⁺-sections representing `b'` near such a point exactly two pass
  through `∂̄_{J₀}(q)`, and these have the value `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT BasicConstruction GroupoidStr

noncomputable section

namespace GWMemoir

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] (L : TorusLattice E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {δ : ℕ → ℝ} {hmono : StrictMono δ} (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  (X : G2gAux E hδ0.le hmono) (N : G3Num) {e₀ : E} (he : e₀ ≠ 0)

local notation "CH" => g1yfCharts L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 (hδ 0)
  isCutoff_stdCutoff X.hc0 X.hc1 X.hsl
local notation "CF" => g2dFam L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 (hδ 0)
  isCutoff_stdCutoff X.hc0 X.hc1 X.hsl
local notation "BR" => g3Br L hsq hskew hδ0 hδ X N e₀
local notation "VV" => G2gAux.val L hsq hskew hδ0 hδ X
local notation "HH" => G2gAux.data L hsq hskew hδ0 hδ X
local notation "MM" => g2fMX (G2gAux.data L hsq hskew hδ0 hδ X)

/-! ## 1. One equation -/

theorem g3f_CR (i : Option X.ι) : G2dCR ((CF) i) (torusJ L J₀ hsq) ((VV) i) :=
  g2dFamCR_CR L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G X.hc0 X.hc1 X.hsl
    (fun _ => rfl) i

/-- `∂̄_{J₀}(q) = 0` exactly over the constant maps. -/
theorem g3f_val_zero_iff (i : Option X.ι) (q : ((CH) i).O) :
    (VV) i q = 0 ↔ ∃ x, (((CH) i).obj q).1.u = fun _ => x :=
  (g2gVal_eq_zero_iff L _ hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G X.hc0 X.hc1 X.hsl
    (fun _ => rfl) i q).trans (g2e_hol_iff hδ0.le ((CH) i |>.obj q).2)

include he in
/-- **Over an object with a node** `∂̄_{J₀}(q) = r · value l` implies `r = 0`. -/
theorem g3f_node_zero (i : Option X.ι) (q : ((CH) i).O) (hn : (((CH) i).obj q).1.dom.nodes ≠ ∅)
    (l : Fin 24) (r : ℝ) (h : (VV) i q = r • (BR).val i q l) : r = 0 := by
  match i, q with
  | some i, q => exact absurd rfl hn
  | none, z =>
    have hz : g1ydNa L X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff z = 0 :=
      (g3b_na_eq_zero_iff L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 (hδ 0) isCutoff_stdCutoff X.hc0
        X.hc1 X.hsl z).2 hn
    obtain ⟨θ, h1, h2⟩ := g3f_node_read L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0
      (hδ 0) isCutoff_stdCutoff X.hc0 X.hc1 X.hsl N e₀ z hz l
    have h3 := g3f_sg_smul L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0
      (hδ 0) isCutoff_stdCutoff X.hc0 X.hc1 X.hsl none z r _ h1
    have h4 : ((CF) none).sg z ((VV) none z).1.down = ⟨sphereNode, r • θ⟩ := by
      rw [h]; exact h3
    rw [(g3f_CR L hsq hskew hδ0 hδ X none).val z] at h4
    obtain ⟨x, rfl⟩ := g1ydNP_surjective L X.S X.j X.hD X.hF hδ0 isCutoff_stdCutoff z
    rw [g1ydNa_mk] at hz
    have hc : Continuous fun p : ℝ × ℝ => g3b_Pb N ⟨p.1, p.2⟩ :=
      (g3f_Pb_cont N).comp (Complex.equivRealProdCLM.symm.continuous.congr fun p => rfl)
    exact g3d_node_zero_obj L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 (hδ 0) isCutoff_stdCutoff x hz
      hc (fun p => g3f_Pb_nonneg N _) (x₀ := (0, 0)) (g3f_Pb_pos N) (by simp)
      (smul_ne_zero (g3bSg_ne N l) he) h2 r h4

include he in
/-- **Over an object without node** `∂̄_{J₀}(q) = r · value l` implies `∂̄_{J₀}(q) = 0`, and `r = 0`
or `value l = 0`. -/
theorem g3f_smooth_zero (i : Option X.ι) (q : ((CH) i).O)
    (hn : (((CH) i).obj q).1.dom.nodes = ∅) (l : Fin 24) (r : ℝ)
    (h : (VV) i q = r • (BR).val i q l) :
    (VV) i q = 0 ∧ (r = 0 ∨ (BR).val i q l = 0) := by
  obtain ⟨hnull, hdom⟩ := (((CH) i).obj q).2
  rcases hdom with ⟨⟨g⟩⟩ | ⟨τ, ⟨g⟩⟩
  · exact (g1yf_sphere_not_iso' hn g).elim
  obtain ⟨f, hf, ⟨e⟩⟩ := g1ye_exists_iso_of_nullhomotopic (L := L) (hsq := hsq)
    (hskew := hskew) (d := δ 0) g.symm
    ((g1ydNull_iff_nullhomotopic hn (((CH) i).obj q).1.continuous).1 hnull)
  obtain ⟨π, hπ⟩ := g3Br_read_zero L hsq hskew hδ0 hδ X N he i q e.φ
  have h3 := g3f_sg_smul L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0
    (hδ 0) isCutoff_stdCutoff X.hc0 X.hc1 X.hsl i q r _ (hπ l).1
  have h4 : ((CF) i).sg q ((VV) i q).1.down = ⟨(((CH) i).obj q).1.dom,
      r • e.φ.pullbackForm (g3Form N J₀ e₀ τ (π l))⟩ := by
    rw [h]; exact h3
  obtain ⟨h5, h6⟩ := g3d_chart_zero (g3f_CR L hsq hskew hδ0 hδ X i) N he τ (π l) r hf q
    ⟨_, _, e⟩ rfl rfl ⟨_, _, h4, rfl, g3f_pull_smul e.φ r _⟩
  exact ⟨h6, h5.imp id (hπ l).2.2⟩

/-! ## 2. The solutions of `∂̄_{J₀}(q) = t β(q) · value l` -/

variable (k' : ℕ) (δ' : ℝ)

/-- The zeros of `∂̄_{J₀}` over the charts lie over the solution set. -/
theorem g3f_cl_mem {i : Option X.ι} {q : ((CH) i).O} (h : (VV) i q = 0) :
    g3cCl (HH) i q ∈ (X.dbar L hsq hskew hδ0 hδ k' δ').1.solutionSet := by
  rw [X.solutionSet_eq L hsq hskew hδ0 hδ k' δ']
  exact ⟨_, (g3f_val_zero_iff L hsq hskew hδ0 hδ X i q).1 h, rfl⟩

/-- The invariant sc-smooth functions on the charts of `X`. -/
abbrev G3fFn := G3Fn (CH)

/-- **`β = 1` at the zeros of `∂̄_{J₀}`**, for a function `β` on the charts. -/
def G3fOne (β : G3Fn (CH)) : Prop := ∀ i q, (VV) i q = 0 → β.toFun i q = 1

/-- **A cut-off function around the solution set is `1` at the zeros of `∂̄_{J₀}`.** -/
theorem g3f_cut_one {U : Set (g3cZ (HH))} {β : G3Fn (CH)}
    (h : G3Cut (HH) (X.dbar L hsq hskew hδ0 hδ k' δ').1.solutionSet U β) :
    G3fOne L hsq hskew hδ0 hδ X β := fun _ _ hq =>
  h.one_of_mem (HH) (g3f_cl_mem L hsq hskew hδ0 hδ X k' δ' hq)

variable {β : G3fFn L hsq hskew hδ0 hδ X} (hβ : G3fOne L hsq hskew hδ0 hδ X β) {t : ℝ} (ht : t ≠ 0)

include he hβ ht in
/-- **The solutions of the perturbed equation**: if `∂̄_{J₀}(q) = t β(q) · value l`, then the object
of `q` is a constant map, `β(q) = 1`, its domain has no node and is isomorphic to `T_{τs}`,
`∂̄_{J₀}(q) = 0` and `value l = 0`. -/
theorem g3f_zero {i : Option X.ι} {q : ((CH) i).O} {l : Fin 24}
    (h : (VV) i q = (t * β.toFun i q) • (BR).val i q l) :
    (VV) i q = 0 ∧ (∃ x, (((CH) i).obj q).1.u = fun _ => x) ∧ β.toFun i q = 1 ∧
      (((CH) i).obj q).1.dom.nodes = ∅ ∧
      Nonempty ((g1yb_surf N.τs).Iso (((CH) i).obj q).1.dom) ∧ (BR).val i q l = 0 := by
  have h0 : (VV) i q = 0 := by
    by_cases hn : (((CH) i).obj q).1.dom.nodes = ∅
    · exact (g3f_smooth_zero L hsq hskew hδ0 hδ X N he i q hn l _ h).1
    · rw [h, g3f_node_zero L hsq hskew hδ0 hδ X N he i q hn l _ h, zero_smul]
  have hβ1 : β.toFun i q = 1 := hβ i q h0
  have hr : t * β.toFun i q ≠ 0 := by rwa [hβ1, mul_one]
  have hn : (((CH) i).obj q).1.dom.nodes = ∅ := by
    by_contra hn
    exact hr (g3f_node_zero L hsq hskew hδ0 hδ X N he i q hn l _ h)
  have hv := (g3f_smooth_zero L hsq hskew hδ0 hδ X N he i q hn l _ h).2.resolve_left hr
  refine ⟨h0, (g3f_val_zero_iff L hsq hskew hδ0 hδ X i q).1 h0, hβ1, hn, ?_, hv⟩
  rcases (((CH) i).obj q).2.2 with ⟨⟨g⟩⟩ | ⟨τ, ⟨g⟩⟩
  · exact (g1yf_sphere_not_iso' hn g).elim
  obtain ⟨π, hπ⟩ := g3Br_read_zero L hsq hskew hδ0 hδ X N he i q g.symm
  obtain ⟨M, hM⟩ := (N.br_zero τ).1 ⟨π l, (hπ l).2.1 hv⟩
  exact ⟨(g1yb_iso M hM).trans g⟩

/-- If `C ≅ T_{τs}`, the shapes `τ` with `C ≅ T_τ` are those in the orbit of `τs`. -/
theorem g3f_shape {C : NodalSurface 1} (g : (g1yb_surf N.τs).Iso C) (τ : G1ybSh) :
    Nonempty (C.Iso (g1yb_surf τ)) ↔ ∃ M : Matrix.SpecialLinearGroup (Fin 2) ℤ, M • N.τs = τ :=
  ⟨fun ⟨f⟩ => ⟨_, g1yb_mat_smul (g.trans f)⟩, fun ⟨M, hM⟩ => ⟨g.symm.trans (g1yb_iso M hM)⟩⟩

open Classical in
include he in
/-- **Over an object with domain isomorphic to `T_{τs}` two of the 24 values are `0`.** -/
theorem g3f_card_zero {i : Option X.ι} {q : ((CH) i).O}
    (g : (g1yb_surf N.τs).Iso (((CH) i).obj q).1.dom) :
    (Finset.univ.filter fun l => (BR).val i q l = 0).card = 2 := by
  obtain ⟨π, hπ⟩ := g3Br_read_zero L hsq hskew hδ0 hδ X N he i q g.symm
  have e : (Finset.univ.filter fun l => (BR).val i q l = 0).map π.toEmbedding =
      Finset.univ.filter fun l => N.br N.τs l = 0 := by
    ext l
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨l', h1, h2⟩ => h2 ▸ (hπ l').2.1 h1, fun h => ⟨π.symm l, (hπ _).2.2 (by
      rwa [Equiv.apply_symm_apply]), Equiv.apply_symm_apply π l⟩⟩
  rw [← Finset.card_map π.toEmbedding, e]
  convert N.br_card

open Classical in
include he hβ ht in
/-- **The solutions `q` with their number of indices**: over a constant map on a surface isomorphic
to `T_{τs}` exactly two of the 24 values satisfy the equation. -/
theorem g3f_card {i : Option X.ι} {q : ((CH) i).O} (hu : ∃ x, (((CH) i).obj q).1.u = fun _ => x)
    (g : (g1yb_surf N.τs).Iso (((CH) i).obj q).1.dom) :
    (Finset.univ.filter fun l => (VV) i q = (t * β.toFun i q) • (BR).val i q l).card = 2 := by
  have h0 := (g3f_val_zero_iff L hsq hskew hδ0 hδ X i q).2 hu
  have hβ1 : β.toFun i q = 1 := hβ i q h0
  rw [← g3f_card_zero L hsq hskew hδ0 hδ X N he g]
  refine congrArg _ (Finset.filter_congr fun l _ => ?_)
  rw [h0, hβ1, mul_one]
  exact ⟨fun h => (smul_eq_zero.1 h.symm).resolve_left ht, fun h => by rw [h, smul_zero]⟩

/-! ## 3. The weight function of `t β b` at `∂̄_{J₀}` -/

variable [Fact L.Cocompact]

local notation "FF" => g2fFF (HH) (G2gAux.sec L hsq hskew hδ0 hδ X) k' δ'
local notation "SH" => g3eSheet L hsq hskew hδ0 hδ X N.τs

/-- The points of the model with a perturbed solution, in terms of the object. -/
theorem g3f_pos_iff_obj (y : (MM).Obj) :
    0 < g3cLam (HH) ((BR).smul (β.scale t)) (FF y) ↔
      ∃ l, (VV) y.1.down.1 y.2 = (t * β.toFun y.1.down.1 y.2) • (BR).val y.1.down.1 y.2 l :=
  g3cLam_smul_g2fFF_pos_iff (HH) (BR) (G2gAux.sec L hsq hskew hδ0 hδ X) k' δ' (β.scale t)
    y.1.down y.2

include he hβ ht in
/-- **The perturbed solutions**: `Λ_{t β b}(∂̄_{J₀}(y)) > 0` exactly at the points `y` of the model
isomorphic to a point of the sheet of the constant maps on `T_{τs}`. -/
theorem g3f_pos_iff (y : (MM).Obj) :
    0 < g3cLam (HH) ((BR).smul (β.scale t)) (FF y) ↔
      ∃ x, (MM).X.π ((SH) x) = (MM).X.π y := by
  classical
  rw [g3f_pos_iff_obj, g3e_mem_sheet_iff]
  constructor
  · rintro ⟨l, h⟩
    have h1 := g3f_zero L hsq hskew hδ0 hδ X N he hβ ht h
    exact ⟨h1.2.1, h1.2.2.2.2.1⟩
  · rintro ⟨hu, ⟨g⟩⟩
    have h1 := g3f_card L hsq hskew hδ0 hδ X N he hβ ht (i := y.1.down.1) (q := y.2) hu g
    obtain ⟨l, hl⟩ := Finset.card_pos.1 (h1 ▸ two_pos)
    exact ⟨l, (Finset.mem_filter.1 hl).2⟩

include he hβ ht in
/-- **The perturbed solution set in the orbit space of the model** is the image of the sheet. -/
theorem g3f_support :
    (MM).X.π '' {y | 0 < g3cLam (HH) ((BR).smul (β.scale t)) (FF y)} =
      range fun x => (MM).X.π ((SH) x) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (g3f_pos_iff L hsq hskew hδ0 hδ X N he k' δ' hβ ht y).1 hy
  · rintro ⟨x, rfl⟩
    exact ⟨_, (g3f_pos_iff L hsq hskew hδ0 hδ X N he k' δ' hβ ht _).2 ⟨x, rfl⟩, rfl⟩

include he hβ ht in
/-- **The weight of a perturbed solution is `2/24`.** -/
theorem g3f_weight {y : (MM).Obj} (h : ∃ x, (MM).X.π ((SH) x) = (MM).X.π y) :
    g3cLam (HH) ((BR).smul (β.scale t)) (FF y) = 2 / 24 := by
  classical
  obtain ⟨hu, ⟨g⟩⟩ := (g3e_mem_sheet_iff L hsq hskew hδ0 hδ X N.τs y).1 h
  have h1 := g3f_card L hsq hskew hδ0 hδ X N he hβ ht (i := y.1.down.1) (q := y.2) hu g
  have h2 : g3cCount ((BR).smul (β.scale t)) y.1.down.1 y.2 ((VV) y.1.down.1 y.2) = 2 := by
    unfold g3cCount
    refine Eq.trans ?_ h1
    congr!
  refine (g3cLam_g2fFF (HH) ((BR).smul (β.scale t)) (G2gAux.sec L hsq hskew hδ0 hδ X) k' δ'
    y.1.down y.2).trans ?_
  rw [h2]
  norm_num

include he hβ ht in
/-- The weight at every point: `2/24` at the points isomorphic to one of the sheet, `0` at the
others. -/
theorem g3f_weight_eq (y : (MM).Obj) [Decidable (∃ x, (MM).X.π ((SH) x) = (MM).X.π y)] :
    g3cLam (HH) ((BR).smul (β.scale t)) (FF y) =
      if ∃ x, (MM).X.π ((SH) x) = (MM).X.π y then 2 / 24 else 0 := by
  split_ifs with h
  · exact g3f_weight L hsq hskew hδ0 hδ X N he k' δ' hβ ht h
  · by_contra h0
    exact h ((g3f_pos_iff L hsq hskew hδ0 hδ X N he k' δ' hβ ht y).1 (pos_iff_ne_zero.2 h0))

/-! ## 4. The local branches through `∂̄_{J₀}(q)` -/

include he hβ ht in
/-- **The local branches through a perturbed solution have the value `0`**: let `s_l`, `l < 24`, be
sections over `V ∋ q` with the values of `b`, up to the order.  If `t β s_l` passes through
`∂̄_{J₀}(q)`, then `s_l(q) = 0`, `β(q) = 1` and `∂̄_{J₀}(q) = 0`. -/
theorem g3f_branch_zero {i : Option X.ι} {V : Set ((CH) i).O}
    {s : Fin 24 → ((CH) i).O → ((CF) i).data.K}
    (hπ : ∀ q ∈ V, ∃ π : Equiv.Perm (Fin 24), ∀ l,
      s l q = ((CF) i).data.lift q ((BR).val i q (π l)))
    (hs : ∀ l, ((CF) i).data.B.IsScPlusSectionOn (s l) V) {q : ((CH) i).O} (hq : q ∈ V)
    {l : Fin 24} (h : g3cSmulSec (D := fun i => ((CF) i).data) (β.scale t) i V s l q =
      ((CF) i).data.lift q ((VV) i q)) :
    s l q = ((CF) i).data.lift q 0 ∧ β.toFun i q = 1 ∧ (VV) i q = 0 := by
  obtain ⟨π, h1⟩ := hπ q hq
  rw [g3cSmulSec_apply (β.scale t) i hs l hq (h1 l)] at h
  have h2 := g3f_zero L hsq hskew hδ0 hδ X N he hβ ht
    (g3c_lift_injective ((CF) i).data q h).symm
  exact ⟨by rw [h1 l, h2.2.2.2.2.2], h2.2.2.1, h2.1⟩

open Classical in
include he hβ ht in
/-- **Exactly two of the 24 local branches pass through a perturbed solution**, and these are the
branches with value `0` at `q`. -/
theorem g3f_branches {i : Option X.ι} {V : Set ((CH) i).O}
    {s : Fin 24 → ((CH) i).O → ((CF) i).data.K}
    (hπ : ∀ q ∈ V, ∃ π : Equiv.Perm (Fin 24), ∀ l,
      s l q = ((CF) i).data.lift q ((BR).val i q (π l)))
    (hs : ∀ l, ((CF) i).data.B.IsScPlusSectionOn (s l) V) {q : ((CH) i).O} (hq : q ∈ V)
    (hu : ∃ x, (((CH) i).obj q).1.u = fun _ => x)
    (g : (g1yb_surf N.τs).Iso (((CH) i).obj q).1.dom) :
    (∀ l, g3cSmulSec (D := fun i => ((CF) i).data) (β.scale t) i V s l q =
        ((CF) i).data.lift q ((VV) i q) ↔
      s l q = ((CF) i).data.lift q 0) ∧
    (Finset.univ.filter fun l =>
      g3cSmulSec (D := fun i => ((CF) i).data) (β.scale t) i V s l q =
        ((CF) i).data.lift q ((VV) i q)).card = 2 := by
  obtain ⟨π, h1⟩ := hπ q hq
  have h0 := (g3f_val_zero_iff L hsq hskew hδ0 hδ X i q).2 hu
  have key : ∀ l, g3cSmulSec (D := fun i => ((CF) i).data) (β.scale t) i V s l q =
      ((CF) i).data.lift q ((VV) i q) ↔
      s l q = ((CF) i).data.lift q 0 := fun l =>
    ⟨fun h => (g3f_branch_zero L hsq hskew hδ0 hδ X N he hβ ht hπ hs hq h).1, fun h => by
      rw [g3cSmulSec_apply (β.scale t) i hs l hq h, smul_zero, h0]⟩
  refine ⟨key, ?_⟩
  rw [← g3f_card_zero L hsq hskew hδ0 hδ X N he g, ← Finset.card_map π.toEmbedding]
  congr 1
  ext l
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, key, h1]
  constructor
  · rintro ⟨l', h2, rfl⟩
    exact g3c_lift_injective _ _ h2
  · intro h2
    refine ⟨π.symm l, ?_, Equiv.apply_symm_apply π l⟩
    rw [Equiv.apply_symm_apply, h2]

end GWMemoir
