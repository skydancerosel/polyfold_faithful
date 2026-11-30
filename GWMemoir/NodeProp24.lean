import GWMemoir.NodeProp24Mob

/-!
# The basis `V(α, U, D, ε)` of Proposition 2.4 and the cross-ratio topology on `N'`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Proposition 2.4: the
sets

`V(α, U, D, ε) = {[S_a, k_a, M_a, D_a] | |a| < ε, k ∈ U, k = j on |D|}`

(`U` a `C^∞`-neighbourhood of `j`) form a basis of the DM topology.  `NodeDef212` gives the part
`N'` of `N` (the classes of the normal forms `S(κ)`, `κ ∉ {0, 1}`, and of `twoSpheres`) the
topology of the cross-ratio coordinate.  Here the two are compared.

## The reading of `U`

The library has no `C^∞` topology on complex structures.  In genus `0` a complex structure `k`
near `j` is `k = ψ^* j` for a diffeomorphism `ψ` near the identity (uniformization with
parameters).  Then `[S, ψ^* j, M, D] = [S, j, ψ(M), ψ(D)]`.  With `k = j` on the disks `|D|`, we
read `k ∈ U` as **moving the marked points `M` within a neighbourhood `W` of `M`, outside the
disks**, the nodal points and the disks being kept.  The identification of the two descriptions
(the uniformization with parameters) is not formalized.  Within this reading:

* at a smooth point `[S(κ)]` (`D = ∅`):
  `V(S(κ), W) = {[S², j, P, ∅] | P ∈ W}` (`nodeProp24_Vsm`), for `W` a neighbourhood of the marked
  points `e₀, -e₂, e₂, χ⁻¹(κ)`;
* at the node `[twoSpheres]` with the standard disks:
  `V(twoSpheres, W, ε) = {[twoSpheres with marked points P]} ∪ {[S_a, j(a), P_a] | 0 < |a| < ε}`
  (`nodeProp24_Vnode`), for `W` a neighbourhood of `e₀, e₁, e₀, e₁` with the points outside the
  disks.  Here `S_a` is read through `Φ_a` (`NodeSaMfd`): the points of the second sphere go to
  `χ⁻¹(c(a) σ(p))` (`nodeProp24_glue`).

## Results

* **`nodeProp24_nhds_sph`**: at every smooth point `[S(κ)]` of `N'`, the sets `V(S(κ), W)` form a
  basis of the neighbourhoods for the cross-ratio topology.
* **`nodeProp24_nhds_node`**: at `[twoSpheres]`, the sets `V(twoSpheres, W, ε)` form a basis of the
  neighbourhoods for the cross-ratio topology.
* **`memoir_proposition_2_4_cr`**: the cross-ratio topology is the only topology on `N'` in which
  these sets form neighbourhood bases at their centres.  So it is the topology of the basis of
  Proposition 2.4 within the reading above, and `memoir_definition_2_12_nodal_cr` holds for it
  (`memoir_definition_2_12_nodal_V`).

The proofs use the normal forms of `NodeProp24Mob` and the continuity of the cross-ratio at
`(e₀, -e₂, e₂, χ⁻¹(κ))`.  At the node they use its continuity at `(c, P) = (0, (e₀, e₁, e₀, e₁))`,
where the two points of the second sphere come together at `e₂` and the cross-ratio tends to
`0`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Points of `N'` -/

/-- The point of `N'` with cross-ratio coordinate `κ`. -/
def nodeProp24_pt (κ : nodeDef212_K) : nodeDef212_N' := nodeDef212_chart.symm κ

lemma nodeProp24_pt_val_zero (κ : nodeDef212_K) (h : (κ : ℂ) = 0) :
    (nodeProp24_pt κ : nodeDef212_N) = nodeDef212_class twoSpheres := by
  change nodeDef212_class (nodeDef212_std κ) = _
  rw [nodeDef212_std, dif_pos h]

lemma nodeProp24_pt_val_ne (κ : nodeDef212_K) (h : (κ : ℂ) ≠ 0) :
    (nodeProp24_pt κ : nodeDef212_N) = nodeDef212_class (nodeDef212_sph κ h κ.2) := by
  change nodeDef212_class (nodeDef212_std κ) = _
  rw [nodeDef212_std, dif_neg h]

/-- The point `[twoSpheres]`, coordinate `0`. -/
def nodeProp24_x0 : nodeDef212_N' := nodeProp24_pt ⟨0, zero_ne_one⟩

lemma nodeProp24_x0_val : (nodeProp24_x0 : nodeDef212_N) = nodeDef212_class twoSpheres :=
  nodeProp24_pt_val_zero _ rfl

lemma nodeProp24_class_sph_congr {κ κ' : ℂ} (h : κ = κ') (h0 : κ ≠ 0) (h1 : κ ≠ 1)
    (h0' : κ' ≠ 0) (h1' : κ' ≠ 1) :
    nodeDef212_class (nodeDef212_sph κ h0 h1) = nodeDef212_class (nodeDef212_sph κ' h0' h1') := by
  subst h; rfl

/-- **Neighbourhoods in the cross-ratio topology.** -/
theorem nodeProp24_mem_nhds_iff (κ : nodeDef212_K) (O : Set nodeDef212_N') :
    O ∈ 𝓝 (nodeProp24_pt κ) ↔
      ∃ δ > 0, ∀ κ' : nodeDef212_K, dist (κ' : ℂ) κ < δ → nodeProp24_pt κ' ∈ O := by
  rw [nodeProp24_pt, ← nodeDef212_chart.symm.map_nhds_eq, mem_map, Metric.mem_nhds_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun κ' hκ' => h (by rw [mem_ball, Subtype.dist_eq]; exact hκ')⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun κ' hκ' => h κ' (by rw [mem_ball, Subtype.dist_eq] at hκ'; exact hκ')⟩

/-- A class of a four-pointed sphere in normal position is a point of `N'`, with coordinate its
cross-ratio. -/
theorem nodeProp24_class_sphere {P : Fin 4 → S2} (hP : Injective P) (h0 : P 0 ≠ -pt 2)
    (h1 : P 1 ≠ pt 2) (h2 : P 2 ≠ -pt 2) (h3 : P 3 ≠ -pt 2) :
    ∃ hk1 : nodeProp24_crP P ≠ 1, nodeDef212_class (nodeProp24_sphere P hP) =
      (nodeProp24_pt ⟨nodeProp24_crP P, hk1⟩ : nodeDef212_N) := by
  obtain ⟨hk0, hk1, ⟨f⟩⟩ := nodeProp24_normalize hP h0 h1 h2 h3
  refine ⟨hk1, ?_⟩
  rw [nodeProp24_pt_val_ne _ hk0]
  exact nodeDef212_class_eq_iff.2 ⟨f⟩

/-! ## 2. Continuity of the cross-ratio -/

lemma nodeProp24_continuousAt_cr {z0 w1 z2 z3 : ℂ} (h : (z3 * w1 - 1) * (z0 - z2) ≠ 0) :
    ContinuousAt (fun v : ℂ × ℂ × ℂ × ℂ => nodeProp24_cr v.1 v.2.1 v.2.2.1 v.2.2.2)
      (z0, w1, z2, z3) := by
  unfold nodeProp24_cr
  exact ContinuousAt.div (by fun_prop) (by fun_prop) h

lemma nodeProp24_continuousAt_chi {y : S2} (hy : y ≠ -pt 2) : ContinuousAt nodeU_chart y :=
  nodeU_chart.continuousAt ((nodeSa_mem_chi_source_iff y).2 hy)

lemma nodeProp24_continuousAt_sig {y : S2} (hy : y ≠ pt 2) : ContinuousAt sig y :=
  sig.continuousAt ((mem_sig_source_iff y).2 hy)

lemma nodeProp24_continuous_chi_symm : Continuous (nodeU_chart.symm : ℂ → S2) :=
  (contMDiff_holChart_symm _ _).continuous

/-- `κ ↦ (e₀, -e₂, e₂, χ⁻¹(κ))` is continuous. -/
lemma nodeProp24_continuous_pts : Continuous nodeDef212_pts := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact nodeProp24_continuous_chi_symm

lemma nodeProp24_isOpen_ne (i : Fin 4) (y : S2) : IsOpen {P : Fin 4 → S2 | P i ≠ y} :=
  isOpen_ne_fun (continuous_apply i) continuous_const

/-- The cross-ratio is continuous at a configuration in normal position. -/
lemma nodeProp24_continuousAt_crP_of {P : Fin 4 → S2} (h0 : P 0 ≠ -pt 2) (h1 : P 1 ≠ pt 2)
    (h2 : P 2 ≠ -pt 2) (h3 : P 3 ≠ -pt 2)
    (hden : (nodeU_chart (P 3) * sig (P 1) - 1) * (nodeU_chart (P 0) - nodeU_chart (P 2)) ≠ 0) :
    ContinuousAt nodeProp24_crP P := by
  have c0 : ContinuousAt (fun Q : Fin 4 → S2 => nodeU_chart (Q 0)) P :=
    ContinuousAt.comp (f := fun Q : Fin 4 → S2 => Q 0) (nodeProp24_continuousAt_chi h0)
      (continuous_apply 0).continuousAt
  have c1 : ContinuousAt (fun Q : Fin 4 → S2 => sig (Q 1)) P :=
    ContinuousAt.comp (f := fun Q : Fin 4 → S2 => Q 1) (nodeProp24_continuousAt_sig h1)
      (continuous_apply 1).continuousAt
  have c2 : ContinuousAt (fun Q : Fin 4 → S2 => nodeU_chart (Q 2)) P :=
    ContinuousAt.comp (f := fun Q : Fin 4 → S2 => Q 2) (nodeProp24_continuousAt_chi h2)
      (continuous_apply 2).continuousAt
  have c3 : ContinuousAt (fun Q : Fin 4 → S2 => nodeU_chart (Q 3)) P :=
    ContinuousAt.comp (f := fun Q : Fin 4 → S2 => Q 3) (nodeProp24_continuousAt_chi h3)
      (continuous_apply 3).continuousAt
  exact ((c3.sub c2).mul ((c0.mul c1).sub continuousAt_const)).div
    (((c3.mul c1).sub continuousAt_const).mul (c0.sub c2)) hden

/-- The cross-ratio is continuous at the marked points of `S(κ)`, with value `κ`. -/
theorem nodeProp24_continuousAt_crP (κ : ℂ) :
    ContinuousAt nodeProp24_crP (nodeDef212_pts κ) ∧ nodeProp24_crP (nodeDef212_pts κ) = κ := by
  have e0 : nodeU_chart (nodeDef212_pts κ 0) = 1 := nodeU_chart_pt0
  have e1 : sig (nodeDef212_pts κ 1) = 0 := nodeSa_sig_neg_pt2
  have e2 : nodeU_chart (nodeDef212_pts κ 2) = 0 := holChart_neg_pt2
  have e3 : nodeU_chart (nodeDef212_pts κ 3) = κ := nodeSa_chi_chi_symm κ
  refine ⟨nodeProp24_continuousAt_crP_of (pt_ne_neg 0) nodeSa_pt2_ne_neg.symm nodeSa_pt2_ne_neg
    (nodeSa_chi_symm_ne κ) (by rw [e0, e1, e2, e3]; simp), ?_⟩
  rw [nodeProp24_crP, e0, e1, e2, e3, nodeProp24_cr]
  simp

/-! ## 3. The basis at the smooth points -/

/-- **The basis set `V(S(κ), W)` at a smooth point** (the reading of `U` by moving the marked
points within `W`): the classes of the spheres `(S², j, P, ∅)`, `P ∈ W`. -/
def nodeProp24_Vsm (W : Set (Fin 4 → S2)) : Set nodeDef212_N :=
  {x | ∃ P ∈ W, ∃ hP : Injective P, x = nodeDef212_class (nodeProp24_sphere P hP)}

/-- **At a smooth point `[S(κ)]`, the sets `V(S(κ), W)` form a neighbourhood basis for the
cross-ratio topology.** -/
theorem nodeProp24_nhds_sph (κ : nodeDef212_K) (hκ : (κ : ℂ) ≠ 0) :
    (𝓝 (nodeProp24_pt κ)).HasBasis (fun W : Set (Fin 4 → S2) => W ∈ 𝓝 (nodeDef212_pts κ))
      (fun W => Subtype.val ⁻¹' nodeProp24_Vsm W) := by
  refine ⟨fun O => ⟨fun hO => ?_, ?_⟩⟩
  · obtain ⟨δ, hδ, hO⟩ := (nodeProp24_mem_nhds_iff κ O).1 hO
    obtain ⟨hcont, hval⟩ := nodeProp24_continuousAt_crP (κ : ℂ)
    have hW : nodeProp24_crP ⁻¹' ball (κ : ℂ) δ ∈ 𝓝 (nodeDef212_pts κ) := by
      have := hcont.preimage_mem_nhds (ball_mem_nhds _ hδ)
      rwa [hval] at this
    have hW' : {P : Fin 4 → S2 | P 0 ≠ -pt 2} ∩ ({P | P 1 ≠ pt 2} ∩ ({P | P 2 ≠ -pt 2} ∩
        {P | P 3 ≠ -pt 2})) ∈ 𝓝 (nodeDef212_pts κ) :=
      IsOpen.mem_nhds ((nodeProp24_isOpen_ne 0 _).inter ((nodeProp24_isOpen_ne 1 _).inter
        ((nodeProp24_isOpen_ne 2 _).inter (nodeProp24_isOpen_ne 3 _))))
        ⟨pt_ne_neg 0, nodeSa_pt2_ne_neg.symm, nodeSa_pt2_ne_neg, nodeSa_chi_symm_ne _⟩
    refine ⟨_, inter_mem hW hW', ?_⟩
    rintro x ⟨P, ⟨hPδ, h0, h1, h2, h3⟩, hP, hx⟩
    obtain ⟨hk1, hcl⟩ := nodeProp24_class_sphere hP h0 h1 h2 h3
    have : x = nodeProp24_pt ⟨_, hk1⟩ := Subtype.ext (hx.trans hcl)
    rw [this]
    exact hO _ hPδ
  · rintro ⟨W, hW, hWO⟩
    refine mem_of_superset ?_ hWO
    rw [nodeProp24_mem_nhds_iff]
    have h1 : {z : ℂ | nodeDef212_pts z ∈ W} ∈ 𝓝 (κ : ℂ) :=
      nodeProp24_continuous_pts.continuousAt.preimage_mem_nhds hW
    have h2 : {z : ℂ | z ≠ 0} ∈ 𝓝 (κ : ℂ) := isOpen_ne.mem_nhds hκ
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 h2)
    refine ⟨δ, hδ, fun κ' hκ' => ?_⟩
    obtain ⟨hpW, hne⟩ := hball (show (κ' : ℂ) ∈ ball (κ : ℂ) δ from hκ')
    refine ⟨nodeDef212_pts κ', hpW, nodeDef212_pts_injective hne κ'.2, ?_⟩
    rw [nodeProp24_pt_val_ne _ hne]
    rfl

/-! ## 4. The basis at the node -/

/-- The marked points `e₀, e₁` of the two spheres. -/
def nodeProp24_M2 : Fin 4 → S2 := ![pt 0, pt 1, pt 0, pt 1]

/-- The points lie outside the disks `D_x`, `D_y` of the standard small disk structure. -/
def nodeProp24_InCore (P : Fin 4 → S2) : Prop := ∀ i, ¬ nodeSa_disc (P i)

lemma nodeProp24_core_ne {P : Fin 4 → S2} (hc : nodeProp24_InCore P) (i : Fin 4) : P i ≠ pt 2 :=
  fun h => hc i (h ▸ nodeSa_disc_pt2)

/-- **The marked points of `S_a`, read on `S²` through `Φ_a`**: the points of the first sphere
are kept, a point `p` of the second sphere goes to `χ⁻¹(c σ(p))`. -/
def nodeProp24_glue (c : ℂ) (P : Fin 4 → S2) : Fin 4 → S2 :=
  ![P 0, P 1, nodeU_chart.symm (c * sig (P 2)), nodeU_chart.symm (c * sig (P 3))]

lemma nodeProp24_norm_c_small {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    ‖nodeSa_c a‖ * Real.exp (2 * Real.pi) < Real.exp (-2 * Real.pi) := by
  rw [nodeSa_norm_c, ← Real.exp_add, Real.exp_lt_exp]
  have hR := four_lt_glLength ha0 ha
  nlinarith [Real.pi_pos]

/-- On the second core, `|c σ(p)| < e^{-2π}`. -/
lemma nodeProp24_norm_glue_lt {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {p : S2}
    (hp : ¬ nodeSa_disc p) : ‖nodeSa_c a * sig p‖ < Real.exp (-2 * Real.pi) := by
  have hp2 : p ≠ pt 2 := fun h => hp (h ▸ nodeSa_disc_pt2)
  rcases (nodeSa_not_disc_iff p).1 hp with h | ⟨hn, hlt⟩
  · rw [h, nodeSa_sig_neg_pt2, mul_zero, norm_zero]; exact Real.exp_pos _
  · have hs := nodeProp24_norm_c_small ha0 ha
    have hχ0 : 0 < ‖nodeU_chart p‖ := lt_trans (Real.exp_pos _) hlt
    rw [norm_mul, nodeSa_sig_eq_inv hn hp2, norm_inv]
    have h1 : ‖nodeU_chart p‖⁻¹ < Real.exp (2 * Real.pi) := by
      rw [inv_lt_comm₀ hχ0 (Real.exp_pos _), ← Real.exp_neg,
        show -(2 * Real.pi) = -2 * Real.pi by ring]
      exact hlt
    calc ‖nodeSa_c a‖ * ‖nodeU_chart p‖⁻¹ ≤ ‖nodeSa_c a‖ * Real.exp (2 * Real.pi) :=
          mul_le_mul_of_nonneg_left h1.le (norm_nonneg _)
      _ < _ := hs

lemma nodeProp24_core1_ne_glue {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {p p' : S2}
    (hp : ¬ nodeSa_disc p) (hp' : ¬ nodeSa_disc p') :
    p ≠ nodeU_chart.symm (nodeSa_c a * sig p') := by
  intro h
  rcases (nodeSa_not_disc_iff p).1 hp with h1 | ⟨hn, hlt⟩
  · exact nodeSa_chi_symm_ne _ (h ▸ h1)
  · have := congrArg nodeU_chart h
    rw [nodeSa_chi_chi_symm] at this
    have h2 := nodeProp24_norm_glue_lt ha0 ha hp'
    rw [← this] at h2
    linarith

/-- **The glued marked points are distinct.** -/
theorem nodeProp24_glue_injective {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {P : Fin 4 → S2}
    (hc : nodeProp24_InCore P) (h01 : P 0 ≠ P 1) (h23 : P 2 ≠ P 3) :
    Injective (nodeProp24_glue (nodeSa_c a) P) := by
  have h23' : nodeU_chart.symm (nodeSa_c a * sig (P 2)) ≠
      nodeU_chart.symm (nodeSa_c a * sig (P 3)) := by
    intro h
    have h1 := nodeU_chart_symm_injective h
    have h2 := mul_left_cancel₀ (nodeSa_c_ne_zero a) h1
    apply h23
    rw [← nodeProp24_sig_symm_sig (nodeProp24_core_ne hc 2),
      ← nodeProp24_sig_symm_sig (nodeProp24_core_ne hc 3), h2]
  have d02 := nodeProp24_core1_ne_glue ha0 ha (hc 0) (hc 2)
  have d03 := nodeProp24_core1_ne_glue ha0 ha (hc 0) (hc 3)
  have d12 := nodeProp24_core1_ne_glue ha0 ha (hc 1) (hc 2)
  have d13 := nodeProp24_core1_ne_glue ha0 ha (hc 1) (hc 3)
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd h h01 | exact absurd h.symm h01
    | exact absurd h h23' | exact absurd h.symm h23'
    | exact absurd h d02 | exact absurd h.symm d02
    | exact absurd h d03 | exact absurd h.symm d03
    | exact absurd h d12 | exact absurd h.symm d12
    | exact absurd h d13 | exact absurd h.symm d13

/-- **The glued surface `(S_a, j(a), P_a, ∅)` read on `S²`.** -/
def nodeProp24_glued (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (P : Fin 4 → S2)
    (hc : nodeProp24_InCore P) (h01 : P 0 ≠ P 1) (h23 : P 2 ≠ P 3) : NodalSurface 4 :=
  nodeProp24_sphere (nodeProp24_glue (nodeSa_c a) P) (nodeProp24_glue_injective ha0 ha hc h01 h23)

/-- **The basis set `V(twoSpheres, W, ε)` at the node** (the standard small disk structure, the
exponential gluing profile, and the reading of `U` by moving the marked points within `W` outside
the disks): the classes of `twoSpheres` with the marked points `P`, and of the glued surfaces
`(S_a, j(a), P_a, ∅)`, `0 < |a| < ε`. -/
def nodeProp24_Vnode (W : Set (Fin 4 → S2)) (ε : ℝ) : Set nodeDef212_N :=
  {x | ∃ P ∈ W, ∃ (hc : nodeProp24_InCore P) (h01 : P 0 ≠ P 1) (h23 : P 2 ≠ P 3),
    x = nodeDef212_class (nodeProp24_two P (nodeProp24_core_ne hc) h01 h23) ∨
    ∃ a, ∃ (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2), ‖a‖ < ε ∧
      x = nodeDef212_class (nodeProp24_glued a ha0 ha P hc h01 h23)}

lemma nodeProp24_M2_core : nodeProp24_InCore nodeProp24_M2 := by
  have h0 : ¬ nodeSa_disc (pt 0) := by
    rw [nodeSa_not_disc_iff, nodeU_chart_pt0, norm_one]
    exact Or.inr ⟨pt_ne_neg 0, by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith [Real.pi_pos])⟩
  have h1 : ¬ nodeSa_disc (pt 1) := by
    rw [nodeSa_not_disc_iff, nodeU_chart_pt1, Complex.norm_I]
    exact Or.inr ⟨pt_ne_neg 1, by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith [Real.pi_pos])⟩
  intro i; fin_cases i
  exacts [h0, h1, h0, h1]

lemma nodeProp24_pt01 : pt 0 ≠ pt 1 := fun h => absurd (pt_injective h) (by decide)

/-- The cross-ratio of the glued points: `F(c, P) = cr(χ(P₀), σ(P₁), c σ(P₂), c σ(P₃))`. -/
def nodeProp24_F (v : ℂ × (Fin 4 → S2)) : ℂ :=
  nodeProp24_cr (nodeU_chart (v.2 0)) (sig (v.2 1)) (v.1 * sig (v.2 2)) (v.1 * sig (v.2 3))

lemma nodeProp24_crP_glue (c : ℂ) (P : Fin 4 → S2) :
    nodeProp24_crP (nodeProp24_glue c P) = nodeProp24_F (c, P) := by
  change nodeProp24_cr (nodeU_chart (P 0)) (sig (P 1))
    (nodeU_chart (nodeU_chart.symm (c * sig (P 2))))
    (nodeU_chart (nodeU_chart.symm (c * sig (P 3)))) = _
  rw [nodeSa_chi_chi_symm, nodeSa_chi_chi_symm]
  rfl

/-- **At the standard marked points the cross-ratio of the glued points is `κ(c)`.** -/
lemma nodeProp24_F_M2 (c : ℂ) (hc : ‖c‖ < 1) :
    nodeProp24_F (c, nodeProp24_M2) = nodeSa_kappa c := by
  have e0 : nodeProp24_M2 0 = pt 0 := rfl
  have e1 : nodeProp24_M2 1 = pt 1 := rfl
  have e2 : nodeProp24_M2 2 = pt 0 := rfl
  have e3 : nodeProp24_M2 3 = pt 1 := rfl
  simp only [nodeProp24_F, e0, e1, e2, e3, nodeU_chart_pt0, nodeSa_sig_pt0, nodeSa_sig_pt1,
    nodeProp24_cr, nodeSa_kappa]
  have hD : ((c * -Complex.I) * -Complex.I - 1) * (1 - c * 1) ≠ 0 := by
    have e : ((c * -Complex.I) * -Complex.I - 1) * (1 - c * 1) = -(1 - c ^ 2) := by
      linear_combination (c * (1 - c)) * Complex.I_sq
    rw [e]; exact neg_ne_zero.2 (nodeSa_one_sub_sq_ne hc)
  rw [div_eq_div_iff hD (nodeSa_one_sub_sq_ne hc)]
  linear_combination (c * (1 - c ^ 2) + 2 * Complex.I * c ^ 2 * (1 - c)) * Complex.I_sq

/-- The cross-ratio of the glued points is continuous at `(0, (e₀, e₁, e₀, e₁))`, with value `0`:
the two points of the second sphere come together at `e₂`. -/
theorem nodeProp24_continuousAt_F :
    ContinuousAt nodeProp24_F (0, nodeProp24_M2) ∧ nodeProp24_F (0, nodeProp24_M2) = 0 := by
  have hs : ∀ i, nodeProp24_M2 i ≠ pt 2 := nodeProp24_core_ne nodeProp24_M2_core
  have e0 : nodeU_chart (nodeProp24_M2 0) = 1 := nodeU_chart_pt0
  have e1 : sig (nodeProp24_M2 1) = -Complex.I := nodeSa_sig_pt1
  have c0 : ContinuousAt (fun v : ℂ × (Fin 4 → S2) => nodeU_chart (v.2 0)) (0, nodeProp24_M2) :=
    ContinuousAt.comp (f := fun v : ℂ × (Fin 4 → S2) => v.2 0)
      (nodeProp24_continuousAt_chi (pt_ne_neg 0))
      ((continuous_apply 0).comp continuous_snd).continuousAt
  have c1 : ContinuousAt (fun v : ℂ × (Fin 4 → S2) => sig (v.2 1)) (0, nodeProp24_M2) :=
    ContinuousAt.comp (f := fun v : ℂ × (Fin 4 → S2) => v.2 1)
      (nodeProp24_continuousAt_sig (hs 1))
      ((continuous_apply 1).comp continuous_snd).continuousAt
  have c2 : ContinuousAt (fun v : ℂ × (Fin 4 → S2) => v.1 * sig (v.2 2)) (0, nodeProp24_M2) :=
    continuous_fst.continuousAt.mul (ContinuousAt.comp (f := fun v : ℂ × (Fin 4 → S2) => v.2 2)
      (nodeProp24_continuousAt_sig (hs 2))
      ((continuous_apply 2).comp continuous_snd).continuousAt)
  have c3 : ContinuousAt (fun v : ℂ × (Fin 4 → S2) => v.1 * sig (v.2 3)) (0, nodeProp24_M2) :=
    continuous_fst.continuousAt.mul (ContinuousAt.comp (f := fun v : ℂ × (Fin 4 → S2) => v.2 3)
      (nodeProp24_continuousAt_sig (hs 3))
      ((continuous_apply 3).comp continuous_snd).continuousAt)
  have hden : ((0 : ℂ) * sig (nodeProp24_M2 3) * sig (nodeProp24_M2 1) - 1) *
      (nodeU_chart (nodeProp24_M2 0) - 0 * sig (nodeProp24_M2 2)) ≠ 0 := by
    rw [e0]; simp
  refine ⟨((c3.sub c2).mul ((c0.mul c1).sub continuousAt_const)).div
    (((c3.mul c1).sub continuousAt_const).mul (c0.sub c2)) hden, ?_⟩
  simp [nodeProp24_F, nodeProp24_cr]

/-- The class of a glued surface is the point of `N'` with coordinate the cross-ratio of the glued
points. -/
theorem nodeProp24_class_glued {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {P : Fin 4 → S2}
    (hc : nodeProp24_InCore P) (h01 : P 0 ≠ P 1) (h23 : P 2 ≠ P 3) (hn : P 0 ≠ -pt 2) :
    ∃ hk1 : nodeProp24_F (nodeSa_c a, P) ≠ 1,
      nodeDef212_class (nodeProp24_glued a ha0 ha P hc h01 h23) =
        (nodeProp24_pt ⟨nodeProp24_F (nodeSa_c a, P), hk1⟩ : nodeDef212_N) := by
  have hg := nodeProp24_glue_injective ha0 ha hc h01 h23
  obtain ⟨hk1, h⟩ := nodeProp24_class_sphere hg hn (nodeProp24_core_ne hc 1)
    (nodeSa_chi_symm_ne _) (nodeSa_chi_symm_ne _)
  have e := nodeProp24_crP_glue (nodeSa_c a) P
  refine ⟨e ▸ hk1, ?_⟩
  refine h.trans ?_
  congr 2
  exact Subtype.ext e

/-- `α_a` belongs to `V(twoSpheres, W, ε)` for `|a| < ε`. -/
theorem nodeProp24_family_mem {W : Set (Fin 4 → S2)} (hW : nodeProp24_M2 ∈ W) {ε : ℝ}
    (a : ball (0 : ℂ) (1 / 2)) (haε : ‖(a : ℂ)‖ < ε) :
    (nodeDef212_p a : nodeDef212_N) ∈ nodeProp24_Vnode W ε := by
  have hc := nodeProp24_M2_core
  have h01 : nodeProp24_M2 0 ≠ nodeProp24_M2 1 := nodeProp24_pt01
  have h23 : nodeProp24_M2 2 ≠ nodeProp24_M2 3 := nodeProp24_pt01
  refine ⟨nodeProp24_M2, hW, hc, h01, h23, ?_⟩
  rw [nodeDef212_p_val]
  have ha := mem_ball_zero_iff.1 a.2
  by_cases h0 : (a : ℂ) = 0
  · left
    rw [nodeSa_family, dif_pos h0]
    have hn : ∀ i, nodeProp24_M2 i ≠ -pt 2 := by
      intro i; fin_cases i
      exacts [pt_ne_neg 0, pt_ne_neg 1, pt_ne_neg 0, pt_ne_neg 1]
    obtain ⟨f⟩ := nodeProp24_two_iso (nodeProp24_core_ne hc) hn h01 h23
    exact nodeDef212_class_eq_iff.2 ⟨f.symm⟩
  · right
    refine ⟨a, h0, ha, haε, ?_⟩
    rw [nodeSa_family, dif_neg h0]
    obtain ⟨hk1, hcl⟩ := nodeProp24_class_glued h0 ha hc h01 h23 (pt_ne_neg 0)
    rw [hcl]
    have hκ : nodeProp24_F (nodeSa_c a, nodeProp24_M2) = nodeSa_kappa (nodeSa_c a) :=
      nodeProp24_F_M2 _ (by linarith [nodeSa_norm_c_lt h0 ha])
    have hk0 : nodeProp24_F (nodeSa_c a, nodeProp24_M2) ≠ 0 := by
      rw [hκ]
      exact nodeSa_kappa_ne_zero (nodeSa_c_ne_zero a) (by linarith [nodeSa_norm_c_lt h0 ha])
    rw [nodeProp24_pt_val_ne _ hk0, nodeDef212_surf_eq h0 ha]
    exact (nodeProp24_class_sph_congr hκ _ _ _ _).symm

/-- **At `[twoSpheres]`, the sets `V(twoSpheres, W, ε)` form a neighbourhood basis for the
cross-ratio topology.** -/
theorem nodeProp24_nhds_node :
    (𝓝 nodeProp24_x0).HasBasis
      (fun Wε : Set (Fin 4 → S2) × ℝ => Wε.1 ∈ 𝓝 nodeProp24_M2 ∧ 0 < Wε.2)
      (fun Wε => Subtype.val ⁻¹' nodeProp24_Vnode Wε.1 Wε.2) := by
  have hx0 : nodeProp24_x0 = nodeDef212_p ⟨0, mem_ball_self (by norm_num)⟩ := by
    rw [nodeDef212_p_eq, comp_apply, nodeProp24_x0, nodeProp24_pt]
    congr 1
    apply Subtype.ext
    change (0 : ℂ) = nodeSa_kappa (nodeDef212_cc 0)
    rw [nodeDef212_cc_zero, nodeDef212_kappa_zero]
  refine ⟨fun O => ⟨fun hO => ?_, ?_⟩⟩
  · obtain ⟨δ, hδ, hO2⟩ := (nodeProp24_mem_nhds_iff _ O).1 hO
    obtain ⟨hcont, hval⟩ := nodeProp24_continuousAt_F
    have h1 : nodeProp24_F ⁻¹' ball 0 δ ∈ 𝓝 (0, nodeProp24_M2) := by
      have := hcont.preimage_mem_nhds (ball_mem_nhds _ hδ)
      rwa [hval] at this
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 h1
    obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.1 hU
    have hcc : nodeDef212_cc ⁻¹' ball 0 η ∈ 𝓝 (0 : ℂ) := by
      have := nodeDef212_continuous_cc.continuousAt.preimage_mem_nhds (x := (0 : ℂ))
        (ball_mem_nhds _ hη)
      rwa [nodeDef212_cc_zero] at this
    obtain ⟨ε, hε, hεcc⟩ := Metric.mem_nhds_iff.1 hcc
    have hW' : {P : Fin 4 → S2 | P 0 ≠ -pt 2} ∩ ({P | P 1 ≠ -pt 2} ∩ ({P | P 2 ≠ -pt 2} ∩
        {P | P 3 ≠ -pt 2})) ∈ 𝓝 nodeProp24_M2 :=
      IsOpen.mem_nhds ((nodeProp24_isOpen_ne 0 _).inter ((nodeProp24_isOpen_ne 1 _).inter
        ((nodeProp24_isOpen_ne 2 _).inter (nodeProp24_isOpen_ne 3 _))))
        ⟨pt_ne_neg 0, pt_ne_neg 1, pt_ne_neg 0, pt_ne_neg 1⟩
    refine ⟨(V ∩ _, ε), ⟨inter_mem hV hW', hε⟩, ?_⟩
    rintro x ⟨P, ⟨hPV, hn0, hn1, hn2, hn3⟩, hc, h01, h23, hx | ⟨a, ha0, ha, haε, hx⟩⟩
    · have hn : ∀ i, P i ≠ -pt 2 := by
        intro i; fin_cases i
        exacts [hn0, hn1, hn2, hn3]
      obtain ⟨f⟩ := nodeProp24_two_iso (nodeProp24_core_ne hc) hn h01 h23
      have : x = nodeProp24_x0 := Subtype.ext (by
        rw [hx, nodeProp24_x0_val]; exact nodeDef212_class_eq_iff.2 ⟨f⟩)
      rw [this]
      exact mem_of_mem_nhds hO
    · obtain ⟨hk1, hcl⟩ := nodeProp24_class_glued ha0 ha hc h01 h23 hn0
      have : x = nodeProp24_pt ⟨_, hk1⟩ := Subtype.ext (hx.trans hcl)
      rw [this]
      refine hO2 _ ?_
      have hcU : nodeSa_c a ∈ U := by
        refine hηU ?_
        have := hεcc (show a ∈ ball (0 : ℂ) ε by rwa [mem_ball_zero_iff])
        rwa [mem_preimage, nodeDef212_cc_of_ne ha0] at this
      have := hUV (mk_mem_prod hcU hPV)
      rw [mem_preimage, mem_ball, dist_zero_right] at this
      change dist (nodeProp24_F (nodeSa_c a, P)) 0 < δ
      rwa [dist_zero_right]
  · rintro ⟨⟨W, ε⟩, ⟨hW, hε⟩, hWO⟩
    refine mem_of_superset ?_ hWO
    rw [hx0]
    have hs : {a : ball (0 : ℂ) (1 / 2) | ‖(a : ℂ)‖ < ε} ∈
        𝓝 (⟨0, mem_ball_self (by norm_num)⟩ : ball (0 : ℂ) (1 / 2)) := by
      refine IsOpen.mem_nhds ?_ (by simpa using hε)
      exact (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
    refine mem_of_superset (nodeDef212_p_isOpenEmbedding.isOpenMap.image_mem_nhds hs) ?_
    rintro _ ⟨a, haε, rfl⟩
    exact nodeProp24_family_mem (mem_of_mem_nhds hW) a haε

/-! ## 5. Proposition 2.4 on `N'` -/

/-- The cross-ratio topology of `N'` (`NodeDef212`). -/
abbrev nodeProp24_crTop : TopologicalSpace nodeDef212_N' := inferInstance

/-- **Proposition 2.4 on `N'`, within the reading of `U` by moving the marked points**: the
cross-ratio topology is the only topology on `N'` in which the sets `V(twoSpheres, W, ε)` form a
neighbourhood basis of `[twoSpheres]` and the sets `V(S(κ), W)` form a neighbourhood basis of
every smooth point `[S(κ)]`. -/
theorem memoir_proposition_2_4_cr (τ : TopologicalSpace nodeDef212_N')
    (hnode : (@nhds _ τ nodeProp24_x0).HasBasis
      (fun Wε : Set (Fin 4 → S2) × ℝ => Wε.1 ∈ 𝓝 nodeProp24_M2 ∧ 0 < Wε.2)
      (fun Wε => Subtype.val ⁻¹' nodeProp24_Vnode Wε.1 Wε.2))
    (hsm : ∀ κ : nodeDef212_K, (κ : ℂ) ≠ 0 → (@nhds _ τ (nodeProp24_pt κ)).HasBasis
      (fun W : Set (Fin 4 → S2) => W ∈ 𝓝 (nodeDef212_pts κ))
      (fun W => Subtype.val ⁻¹' nodeProp24_Vsm W)) :
    τ = nodeProp24_crTop := by
  refine TopologicalSpace.ext_nhds fun x => ?_
  have hx : x = nodeProp24_pt (nodeDef212_coord.symm x) :=
    (nodeDef212_coord.apply_symm_apply x).symm
  by_cases h0 : (nodeDef212_coord.symm x : ℂ) = 0
  · have : x = nodeProp24_x0 := by
      rw [hx]; congr 1; exact Subtype.ext h0
    rw [this]
    exact hnode.eq_of_same_basis nodeProp24_nhds_node
  · rw [hx]
    exact (hsm _ h0).eq_of_same_basis (nodeProp24_nhds_sph _ h0)

/-- The cross-ratio topology has these neighbourhood bases. -/
theorem nodeProp24_cr_has_bases :
    (𝓝 nodeProp24_x0).HasBasis
      (fun Wε : Set (Fin 4 → S2) × ℝ => Wε.1 ∈ 𝓝 nodeProp24_M2 ∧ 0 < Wε.2)
      (fun Wε => Subtype.val ⁻¹' nodeProp24_Vnode Wε.1 Wε.2) ∧
    ∀ κ : nodeDef212_K, (κ : ℂ) ≠ 0 → (𝓝 (nodeProp24_pt κ)).HasBasis
      (fun W : Set (Fin 4 → S2) => W ∈ 𝓝 (nodeDef212_pts κ))
      (fun W => Subtype.val ⁻¹' nodeProp24_Vsm W) :=
  ⟨nodeProp24_nhds_node, nodeProp24_nhds_sph⟩

/-- **Definition 2.12, conditions 1–3, for the topology of the basis of Proposition 2.4** (within
the reading of `U` by moving the marked points): for every topology `τ` on `N'` in which the sets
`V(α, W, ε)` form neighbourhood bases at their centres, `U = {[α_a] | |a| < 1/2}` is open and
`a ↦ [α_a]` is a topological embedding; condition 3 is `memoir_definition_2_12_three_node`. -/
theorem memoir_definition_2_12_nodal_V (τ : TopologicalSpace nodeDef212_N')
    (hnode : (@nhds _ τ nodeProp24_x0).HasBasis
      (fun Wε : Set (Fin 4 → S2) × ℝ => Wε.1 ∈ 𝓝 nodeProp24_M2 ∧ 0 < Wε.2)
      (fun Wε => Subtype.val ⁻¹' nodeProp24_Vnode Wε.1 Wε.2))
    (hsm : ∀ κ : nodeDef212_K, (κ : ℂ) ≠ 0 → (@nhds _ τ (nodeProp24_pt κ)).HasBasis
      (fun W : Set (Fin 4 → S2) => W ∈ 𝓝 (nodeDef212_pts κ))
      (fun W => Subtype.val ⁻¹' nodeProp24_Vsm W)) :
    @IsOpen _ τ nodeDef212_U ∧ @Topology.IsEmbedding _ _ _ τ nodeDef212_p := by
  obtain rfl := memoir_proposition_2_4_cr τ hnode hsm
  exact ⟨(memoir_definition_2_12_nodal_cr).2.1, (memoir_definition_2_12_nodal_cr).2.2.1⟩

end GWMemoir
