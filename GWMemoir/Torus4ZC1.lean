import GWMemoir.Torus4ZB5

/-!
# Gromov compactness on `Z_{0,4}(T^{2n})`: the zeros, the ends and the nodal constants

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: the
solution set of `∂̄_J` is compact) and Remark 4.10, for `Z = Z_{0,4}(T^{2n})`, genus `0`, four
marked points and class `0`, with the strong bundle of `GWMemoir.Torus4ZB1`–`Torus4ZB5`.

The solution set is `T^{2n} × M̄_{0,4}` (`t4γ_sol_bijOn`).  Near an end of `M̄_{0,4} ≅ S²` the
smooth chart does not reach the limit, so compactness uses the nodal charts over `a ≠ 0` as well:
the constant section `η ≡ e` is a point `(a, e)` of `O_q` for every `|a| < a₂` (the splicing
core contains the constants, `t4ns_saK_cst`), whose object is the constant map `π(φ_q(q) + e)`
on `S_a`, with cross-ratio `t4γNode s a`.  Since `a ↦ λ(a)` is an open embedding of `B_{1/2}`
(`nodeDef212_q_isOpenEmbedding`), a small disc `|a| < r` reaches a full neighbourhood of each end.

## What is formalized

* `mb_dbarFunctor_eq_zero_iff`: for the strong bundle `mbFb` of finitely many charts, the model
  functor `F = ∂̄_J` vanishes at `(i, z)` exactly when the chart section `g_i(z)` vanishes.
* `t4zc_lam_nhds`: `λ(B_r)` is a neighbourhood of `0`; **`t4zc_end_cases`**: every `w ∈ S²` is
  either `χ⁻¹(κ)` with `κ` in a compact subset of `ℂ \ {0, 1}`, or `t4γNode s a` with `|a| < r`.
* `t4zcPt`: the point `(a, e)` of `O_q`; **`t4zc_obj_u`**: its object is the constant map
  `π(φ_q(q) + e)`, over `a = 0` and over `a ≠ 0`.
* `T4zcCover`: the closed balls `π(B̄(φ(q_j), ρ_j))`, `ρ_j` below the radius of `c_j`, cover
  `T^{2n}`; **`t4zc_exists_cover`**: on a compact torus such a common-atlas family exists.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction
open Neck (isCutoff_stdCutoff stdCutoff)

/-! ## 1. The zeros of the model functor of `mbFb` -/

section Generic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ} {Jt : AlmostComplexStructure E Q}

variable {C : GroupoidalCategory.{1}} {U : C.UniformizerConstruction} {CS : CSPred U}
  {h310 : U.HasClassUniformizers} {H : Theorem_3_13 U CS} {hCS : CSClosed U CS}
  {hPF : PointFinite U}
  {h322 : Theorem_3_22 U (gwTransitionData H hCS hPF)}
  {h16 : Theorem_1_6_sc U (gwTransitionData H hCS hPF) h310}

variable {ι : Type} {Ψ : ι → (gwGCT h310 H hCS hPF h322 h16).LocalUniformizer}
  (hcov : ∀ α : (gwGCT h310 H hCS hPF h322 h16).Obj, ∃ i x, (Ψ i).obj x = α)
  {F : ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)} (T : MBCocycle Ψ D)
  (hG : ∀ i, Subsingleton (Ψ i).G)
  (hmemS : ∀ i, ∃ α, Ψ i ∈ (gwPolyfoldConstruction h310 H hCS hPF h322 h16).F α)
  (hB : MBTrans T (gwPolyfoldConstruction h310 H hCS hPF h322 h16) hmemS)
  (Lb : StableMapLabel om m k δ C)
  (g : ∀ i x, (D i).rep.L x)
  (hg : ∀ i j x y, MBRel Ψ i x j y → T.T i j x y (g i x) = g j y)
  (hz0 : ∀ i x, (Lb.obj ((Ψ i).obj x)).dbar Jt = 0 → g i x = 0)
  (hz1 : ∀ i x, g i x = 0 → IsContForm (Lb.obj ((Ψ i).obj x)).u ((Lb.obj ((Ψ i).obj x)).dbar Jt) →
    (Lb.obj ((Ψ i).obj x)).dbar Jt = 0)

local notation "SG" => gwPolyfoldConstruction h310 H hCS hPF h322 h16
local notation "FB" => mbFb hcov T hG (SG) hmemS hB
local notation "H339" => mb_proposition_3_39 hcov T hG (SG) hmemS hB
local notation "CB" => mbCover hcov T hG (SG) hmemS hB

variable (k' : ℕ) (δ' : ℝ)

local notation "ιM" => mbFibRep hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ'
local notation "hdM" => mbFibRep_dbarInDom hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ'

include hg in
/-- **The zeros of `F = ∂̄_J` on the model `X_Ψ = Σ_i O_i`**: `F(i, z) = 0_{(i, z)}` exactly when
`g_i(z) = 0` (the transitions `T` carry `g_i` to `g_j`). -/
theorem mb_dbarFunctor_eq_zero_iff
    (x : ((ofProposition_3_39 (FB) (H339)).modelSEP (CB).Ψ).Obj) :
    dbarFunctor (FB) (H339) (ιM) (hdM) (CB) x =
        fiberZero ((ofProposition_3_39 (FB) (H339)).modelSEP (CB).Ψ).P x ↔
      g x.1.down x.2 = 0 := by
  refine (modelSection_eq_fiberZero_iff _ _ _ x).trans ?_
  change (ιM).dbar (hdM) ((Ψ x.1.down).obj x.2) = 0 ↔ _
  have hσ : (ιM).dbar (hdM) ((Ψ x.1.down).obj x.2) = mbDbar hcov g ((Ψ x.1.down).obj x.2) :=
    lineFibreRepW_dbar Lb (mbV hcov T hG (SG) hmemS hB).toBanachFunctor Jt (mbDbar hcov g)
      (mbDbar_natural hcov T g hg) (mbDbar_zero0 hcov Lb g hz0) (mbDbar_zero1 hcov Lb g hz1) k' δ' _
  rw [hσ]
  change g (mbH hcov ((Ψ x.1.down).obj x.2)) (mbQ hcov ((Ψ x.1.down).obj x.2)) = 0 ↔ _
  have hrel : MBRel Ψ (mbH hcov ((Ψ x.1.down).obj x.2)) (mbQ hcov ((Ψ x.1.down).obj x.2))
      x.1.down x.2 := by
    unfold MBRel; rw [mbQ_spec]
  constructor
  · intro h
    rw [← hg _ _ _ _ hrel, h, map_zero]
  · intro h
    rw [← hg _ _ _ _ hrel.symm, h, map_zero]

end Generic

/-! ## 2. The ends of `M̄_{0,4}` are reached by small `a` -/

/-- **`λ(B_r)` is a neighbourhood of `0`**: `a ↦ λ(a)` is an open embedding of `B_{1/2}` with
`λ(0) = 0` (`nodeDef212_q_isOpenEmbedding`). -/
theorem t4zc_lam_nhds {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ μ : ℂ, ‖μ‖ < ε → ∃ a : ℂ, ‖a‖ < r ∧ t4γLam a = μ := by
  set W : Set (ball (0 : ℂ) (1 / 2)) := {a | ‖(a : ℂ)‖ < r}
  have hW : IsOpen W := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  have hval : IsOpenEmbedding ((↑) : nodeDef212_K → ℂ) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  have hO : IsOpen (((↑) : nodeDef212_K → ℂ) '' (nodeDef212_q '' W)) :=
    hval.isOpenMap _ (nodeDef212_q_isOpenEmbedding.isOpenMap _ hW)
  have h0 : (0 : ℂ) ∈ ((↑) : nodeDef212_K → ℂ) '' (nodeDef212_q '' W) := by
    refine ⟨nodeDef212_q ⟨0, mem_ball_self (by norm_num)⟩, ⟨_, by simpa [W] using hr, rfl⟩, ?_⟩
    rw [nodeDef212_q_apply]
    change t4γLam 0 = 0
    exact t4γLam_zero
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO 0 h0
  refine ⟨ε, hε, fun μ hμ => ?_⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, he⟩ := hball (mem_ball_zero_iff.2 hμ)
  exact ⟨a, ha, he⟩

/-- **The ends are reached by the nodal charts**: for `r > 0` there is `ε > 0` such that every
`w ∈ S²` is either `χ⁻¹(κ)` with `ε ≤ |κ|`, `ε ≤ |κ - 1|` and `|κ| ≤ ε⁻¹`, or `t4γNode s a` for
some splitting `s` and `|a| < r` (near `0`, `∞`, `1` for `s = 12|34, 13|24, 14|23`). -/
theorem t4zc_end_cases {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ w : S2, (w ≠ -pt 2 ∧ ε ≤ ‖nodeU_chart w‖ ∧ ε ≤ ‖nodeU_chart w - 1‖ ∧
      ‖nodeU_chart w‖ ≤ ε⁻¹) ∨ ∃ (s : Fin 3) (a : ℂ), ‖a‖ < r ∧ t4γNode s a = w := by
  obtain ⟨ε, hε, h⟩ := t4zc_lam_nhds hr
  refine ⟨ε, hε, fun w => ?_⟩
  by_cases hw : w = -pt 2
  · refine Or.inr ⟨1, 0, by simpa using hr, ?_⟩
    rw [t4γNode_zero, hw]; rfl
  have hwc : nodeU_chart.symm (nodeU_chart w) = w := nodeSa_chi_symm_chi hw
  set κ := nodeU_chart w
  by_cases h0 : ‖κ‖ < ε
  · obtain ⟨a, ha, hl⟩ := h κ h0
    refine Or.inr ⟨0, a, ha, ?_⟩
    change nodeU_chart.symm (t4γLam a) = w
    rw [hl, hwc]
  by_cases h1 : ‖κ - 1‖ < ε
  · obtain ⟨a, ha, hl⟩ := h (1 - κ) (by rwa [norm_sub_rev])
    refine Or.inr ⟨2, a, ha, ?_⟩
    change nodeU_chart.symm (1 - t4γLam a) = w
    rw [hl, sub_sub_cancel, hwc]
  by_cases h2 : ε⁻¹ < ‖κ‖
  · have hκ0 : κ ≠ 0 := fun h => by rw [h, norm_zero] at h2; linarith [inv_pos.2 hε]
    have hi : ‖κ⁻¹‖ < ε := by
      rw [norm_inv]
      exact (inv_lt_comm₀ hε (norm_pos_iff.2 hκ0)).1 h2
    obtain ⟨a, ha, hl⟩ := h κ⁻¹ hi
    refine Or.inr ⟨1, a, ha, ?_⟩
    change sig.symm (t4γLam a) = w
    rw [hl, ← nodeSa_chi_symm_inv (inv_ne_zero hκ0), inv_inv, hwc]
  push Not at h0 h1 h2
  exact Or.inl ⟨hw, h0, h1, h2⟩

/-- **The smooth region** `K_ε = {κ : ε ≤ |κ|, ε ≤ |κ - 1|, |κ| ≤ ε⁻¹}`. -/
def t4zcK (ε : ℝ) : Set ℂ := {κ | ε ≤ ‖κ‖ ∧ ε ≤ ‖κ - 1‖ ∧ ‖κ‖ ≤ ε⁻¹}

theorem isCompact_t4zcK (ε : ℝ) : IsCompact (t4zcK ε) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      ((isClosed_le continuous_const
        (continuous_norm.comp (continuous_id.sub continuous_const))).inter
        (isClosed_le continuous_norm continuous_const))
  · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := ε⁻¹)).subset fun κ hκ =>
      mem_closedBall_zero_iff.2 hκ.2.2

lemma t4zcK_mem {ε : ℝ} (hε : 0 < ε) {κ : ℂ} (h : κ ∈ t4zcK ε) : κ ∈ torus4ΛStd := by
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · have := h.1; rw [h0, norm_zero] at this; linarith
  · have := h.2.1; rw [h1, sub_self, norm_zero] at this; linarith

/-! ## 3. The constant sections over `a`, `|a| < a₂` -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `nodeSec_G` of a constant section is the constant. -/
lemma t4zc_nodeSec_G_const (β : ℝ → ℝ) (a : ℂ) (e : E) (y : S2) :
    nodeSec_G β a (fun _ : twoSpheres.S => e) y = e := by
  unfold nodeSec_G
  split_ifs
  · rfl
  · rfl
  · rw [← add_smul, add_sub_cancel, one_smul]

section Torus

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))

/-- **The constant section `η ≡ e` over `a`, `|a| < a₂`, as a point of `O_q`**, for
`‖e‖ < ρ_c`: it lies in the splicing core (`fGlue(a, e) = 0`, `mem_saO_of_rho`). -/
def t4zcPt (c : T4gNode L) (a : ℂ) (e : E) (ha : ‖a‖ < saA2 c.hG)
    (he : ‖e‖ < t4pRad L J₀ hsq c) : t4gOQ L hsq c :=
  ⟨(a, t4pCN L hsq c e), ⟨(ha.trans_le (saA2_le_a1 c.hG)),
    ((mem_saO_iff _ c.hsm c.G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 c.hA
      nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG _).1
      (mem_saO_of_rho _ c.hsm c.G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 c.hA
        nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG (a, t4pCN L hsq c e) ha (by
          rw [t4ns_fGlue_cst]; exact map_zero _))).2⟩, t4pRad_spec L hsq c he⟩

variable {L hsq}

/-- **The section of `(a, e)` is the constant `e`.** -/
theorem t4zc_eta (c : T4gNode L) (a : ℂ) (e : E) (ha : ‖a‖ < saA2 c.hG)
    (he : ‖e‖ < t4pRad L J₀ hsq c) : saQEta (t4zcPt L hsq c a e ha he) = fun _ => e :=
  t4z_eq_of_isRep (t4p_eta_cont _) continuous_const (saQEta_spec _).2.2.1
    (isRep_constBlocks c.A e)

/-- **The object at `(a, e)` is the constant map `π(φ_q(q) + e)`**, over `a = 0`
(`torus4Node_glued0`) and over `a ≠ 0` (`torus4Node_gluedSa`, the glued map of a constant section
is constant). -/
theorem t4zc_obj_u (c : T4gNode L) (a : ℂ) (e : E) (ha : ‖a‖ < saA2 c.hG)
    (he : ‖e‖ < t4pRad L J₀ hsq c) :
    (saQObj (torusOmega L J₀ hsq hskew) (t4zcPt L hsq c a e ha he)).u =
      fun _ => torusPi L (nodeQ_c c.q + e) := by
  by_cases h0 : (t4zcPt L hsq c a e ha he).1.1 = 0
  · unfold saQObj
    rw [dif_pos h0]
    change nodeQ_glued0 c.q (saQEta (t4zcPt L hsq c a e ha he)) = _
    funext z
    have h := congrFun (torus4Node_glued0 L c.q (saQEta (t4zcPt L hsq c a e ha he))) z
    rw [h, t4zc_eta]
  · unfold saQObj
    rw [dif_neg h0]
    change nodeQ_u c.q stdCutoff (t4zcPt L hsq c a e ha he).1.1
      (saQEta (t4zcPt L hsq c a e ha he)) = _
    rw [torus4Node_gluedSa]
    have key : ∀ η : twoSpheres.S → E, η = (fun _ => e) →
        (fun y => torusPi L
          (nodeSec_u stdCutoff (t4zcPt L hsq c a e ha he).1.1 (nodeQ_c c.q) η y)) =
          fun _ => torusPi L (nodeQ_c c.q + e) := by
      rintro _ rfl
      funext y
      rw [nodeSec_u, t4zc_nodeSec_G_const]
    exact key _ (t4zc_eta c a e ha he)

/-! ## 4. The covering condition -/

variable (L J₀ hsq) in
/-- **The closed covering condition**: radii `ρ_j` below the radius `ρ_{c_j}` of the nodal chart
`c_j` such that every point of `T^{2n}` is `π(φ_{q_j}(q_j) + e)` with `‖e‖ ≤ ρ_j`. -/
def T4zcCover {N : ℕ} (c : Fin N → T4gNode L) : Prop :=
  ∃ ρ : Fin N → ℝ, (∀ j, ρ j < t4pRad L J₀ hsq (c j)) ∧
    ∀ x : TorusQ L, ∃ (j : Fin N) (e : E), ‖e‖ ≤ ρ j ∧ torusPi L (nodeQ_c (c j).q + e) = x

variable (hsq) in
/-- **On a compact torus a common-atlas family satisfies the closed covering condition**, for
every datum `c₀` (`ρ_j = ρ_{c_j} / 2`). -/
theorem t4zc_exists_cover [CompactSpace (TorusQ L)] (c₀ : T4gNode L) :
    ∃ (N : ℕ) (qs : Fin N → TorusQ L), T4zcCover L J₀ hsq (t4zFam L c₀ qs) := by
  set W : TorusQ L → Set (TorusQ L) := fun q =>
    torusPi L '' Metric.ball (nodeQ_c q) (t4pRad L J₀ hsq (c₀.t4zMove L q) / 2)
  have hWo : ∀ q, IsOpen (W q) := fun q => torus_isOpenMap_pi L _ Metric.isOpen_ball
  have hWq : ∀ q, q ∈ W q := fun q =>
    ⟨nodeQ_c q, Metric.mem_ball_self (half_pos (t4pRad_pos L hsq _)), t4p_pi_c L q⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo
    fun x _ => mem_iUnion.2 ⟨x, hWq x⟩
  refine ⟨t.card, fun i => (t.equivFin.symm i).1,
    fun j => t4pRad L J₀ hsq (c₀.t4zMove L (t.equivFin.symm j).1) / 2,
    fun j => half_lt_self (t4pRad_pos L hsq _), fun x => ?_⟩
  obtain ⟨q, hq, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨t.equivFin ⟨q, hq⟩, y - nodeQ_c q, ?_, ?_⟩
  · simp only [Equiv.symm_apply_apply]
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact hy.le
  · change torusPi L (nodeQ_c (t.equivFin.symm (t.equivFin ⟨q, hq⟩)).1 + (y - nodeQ_c q)) = _
    simp only [Equiv.symm_apply_apply, add_sub_cancel]

end Torus

end GWMemoir
