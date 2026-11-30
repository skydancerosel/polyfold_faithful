import GWMemoir.NodeKTMob

/-!
# The Kodaira–Spencer map of the sphere with marked points moving, and its naturality

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (pp. 16–21).  For the
sphere `(S², j, P)` with `n` distinct marked points, a tangent vector to the configuration of
the points is a value `δ_i ∈ T_{P_i}S²` at each point, and the Kodaira–Spencer class of a
deformation moving the points with velocity `δ` is `[∂̄ξ] ∈ H¹(P)` for any smooth vector field
`ξ` with `ξ(P_i) = δ_i`.  Values are read in the chart at the point (`nodeKT_valO`).

## What is formalized (namespace `GWMemoir`)

* `nodeKT_ev P : Γ →ₗ[ℂ] ℂⁿ`, `ξ ↦ (ξ(P_i))_i`, with kernel `Γ₀(P)` (`nodeKT_mem_ker_ev`), onto
  for distinct points (`nodeKT_ev_surjective`, by bump vector fields at the points, including
  `∞`).
* **`nodeKT_KS P : ℂⁿ →ₗ[ℂ] H¹(P)`**, `ξ(P) ↦ [∂̄ξ]` (`nodeKT_KS_ev`), independent of the
  vector field chosen by construction.
* **`nodeKT_KS_natural`**: for a transport `T` (`GWMemoir.NodeKTMob`) mapping `P` to `P'`,
  `H¹(T) (KS_P δ) = KS_{P'} (T' δ)`, `(T' δ)_i = fac(P_i) δ_i` the derivative of the Möbius map
  at `P_i` in the charts; **`nodeKT_KS_normalize`**: the same along the normalizing map of
  `nodeProp24_normalize`.
* `nodeKT_KS_nodeKS`: the Kodaira–Spencer map `nodeKS_KS` of the normal forms `κ ↦ S(κ)` is
  `δ ↦ KS (0, 0, 0, 2iδ)`: the family moves the fourth point only, and the factor `2i` is that of
  `Dj = 2i ∂̄(β∂_z)` (`nodeKS_Dj_apply`).
* The frozen family moving all points, whose Kodaira differential has class `KS_P (2iδ)`, is in
  `GWMemoir.NodeKTFrozen`.
-/

set_option linter.unusedSectionVars false

open scoped Topology ContDiff Manifold
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. Vector fields given by a function vanishing near `∞` -/

/-- The vector field `f ∂_z`, with coefficient `-(w²) f(1/w)` in `σ` (`0` at `w = 0`). -/
def nodeKT_vfOf (f : ℂ → ℂ) : (ℂ → ℂ) × (ℂ → ℂ) :=
  (f, fun w => if w = 0 then 0 else -(w ^ 2) * f w⁻¹)

/-- `f` vanishes outside a ball. -/
def nodeKT_Far (f : ℂ → ℂ) : Prop := ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → f z = 0

lemma nodeKT_vfOf_snd_eventually {f : ℂ → ℂ} (hf : nodeKT_Far f) :
    (nodeKT_vfOf f).2 =ᶠ[𝓝 0] fun _ => 0 := by
  obtain ⟨R, hR, hfar⟩ := hf
  filter_upwards [ball_mem_nhds (0 : ℂ) (inv_pos.2 hR)] with w hw
  rw [mem_ball_zero_iff] at hw
  by_cases hw0 : w = 0
  · simp [nodeKT_vfOf, hw0]
  · have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hn : R ≤ ‖w⁻¹‖ := by
      rw [norm_inv]
      exact ((lt_inv_comm₀ hpos hR).1 hw).le
    simp [nodeKT_vfOf, hw0, hfar _ hn]

lemma nodeKT_vfOf_mem {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hfar : nodeKT_Far f) :
    nodeKT_vfOf f ∈ nodeKS_VF := by
  refine ⟨hf, ?_, fun w hw => by simp [nodeKT_vfOf, hw]⟩
  refine nodeKS_contDiff_of_eventually (nodeKT_vfOf_snd_eventually hfar) fun w hw => ?_
  have ev : (fun u => -(u ^ 2) * f u⁻¹) =ᶠ[𝓝 w] (nodeKT_vfOf f).2 := by
    filter_upwards [isOpen_ne.mem_nhds hw] with u hu
    simp [nodeKT_vfOf, hu]
  have hp : ContDiffAt ℝ ∞ (fun u : ℂ => -(u ^ 2)) w := by fun_prop
  exact (hp.mul (nodeKS_contDiffAt_comp_inv hf hw)).congr_of_eventuallyEq ev.symm

lemma nodeKT_bumpVF_eq {κ : ℂ} (h0 : κ ≠ 0) (h1 : κ ≠ 1) :
    nodeKS_bumpVF h0 h1 = nodeKT_vfOf fun z => (nodeKS_bump h0 h1 z : ℂ) := rfl

/-! ## 2. Bump vector fields at a point -/

/-- The bump at `z₀` of radius `1/(N+1)`. -/
def nodeKT_bump (z₀ : ℂ) (N : ℕ) : ContDiffBump z₀ where
  rIn := 1 / (N + 1) / 2
  rOut := 1 / (N + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by have : (0 : ℝ) < 1 / (N + 1) := by positivity
                    linarith

lemma nodeKT_bump_self (z₀ : ℂ) (N : ℕ) : nodeKT_bump z₀ N z₀ = 1 :=
  (nodeKT_bump z₀ N).one_of_mem_closedBall (mem_closedBall_self (by
    change (0 : ℝ) ≤ 1 / (N + 1) / 2; positivity))

lemma nodeKT_bump_far' (z₀ : ℂ) (N : ℕ) {z : ℂ} (hz : 1 / ((N : ℝ) + 1) ≤ dist z z₀) :
    nodeKT_bump z₀ N z = 0 :=
  (nodeKT_bump z₀ N).zero_of_le_dist hz

lemma nodeKT_contDiff_bump (z₀ : ℂ) (N : ℕ) :
    ContDiff ℝ ∞ fun z => (nodeKT_bump z₀ N z : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (nodeKT_bump z₀ N).contDiff

lemma nodeKT_far_bump (z₀ : ℂ) (N : ℕ) : nodeKT_Far fun z => (nodeKT_bump z₀ N z : ℂ) := by
  refine ⟨‖z₀‖ + 1, by positivity, fun z hz => ?_⟩
  change (nodeKT_bump z₀ N z : ℂ) = 0
  rw [nodeKT_bump_far' z₀ N, Complex.ofReal_zero]
  rw [dist_eq_norm]
  have := norm_sub_norm_le z z₀
  have : 1 / ((N : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  linarith

/-- The bump vector field at the point of extended coordinate `o`: `β ∂_z` at a finite point,
and its image under `z ↦ 1/z` (the bump at `0` in `σ`) at `∞`. -/
def nodeKT_ptVF (o : Option ℂ) (N : ℕ) : (ℂ → ℂ) × (ℂ → ℂ) :=
  match o with
  | none => ((nodeKT_vfOf fun z => (nodeKT_bump 0 N z : ℂ)).2,
      (nodeKT_vfOf fun z => (nodeKT_bump 0 N z : ℂ)).1)
  | some z₀ => nodeKT_vfOf fun z => (nodeKT_bump z₀ N z : ℂ)

lemma nodeKT_ptVF_mem (o : Option ℂ) (N : ℕ) : nodeKT_ptVF o N ∈ nodeKS_VF := by
  cases o with
  | none => exact nodeKT_swap_VF (nodeKT_vfOf_mem (nodeKT_contDiff_bump 0 N)
      (nodeKT_far_bump 0 N))
  | some z₀ => exact nodeKT_vfOf_mem (nodeKT_contDiff_bump z₀ N) (nodeKT_far_bump z₀ N)

lemma nodeKT_ptVF_self (o : Option ℂ) (N : ℕ) : nodeKT_valO (nodeKT_ptVF o N) o = 1 := by
  cases o with
  | none => simp [nodeKT_ptVF, nodeKT_valO, nodeKT_vfOf, nodeKT_bump_self]
  | some z₀ => simp [nodeKT_ptVF, nodeKT_valO, nodeKT_vfOf, nodeKT_bump_self]

lemma nodeKT_eventually_lt {d : ℝ} (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop, 1 / ((N : ℝ) + 1) ≤ d :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hd)).mono
    fun _ h => le_of_lt h

/-- The bump vector field at `o` vanishes at `o' ≠ o` for small radius. -/
lemma nodeKT_ptVF_other {o o' : Option ℂ} (h : o' ≠ o) :
    ∀ᶠ N : ℕ in atTop, nodeKT_valO (nodeKT_ptVF o N) o' = 0 := by
  cases o with
  | none =>
    cases o' with
    | none => exact absurd rfl h
    | some z =>
      by_cases hz : z = 0
      · exact Eventually.of_forall fun N => by simp [nodeKT_ptVF, nodeKT_valO, nodeKT_vfOf, hz]
      · have hd : 0 < ‖z⁻¹‖ := norm_pos_iff.2 (inv_ne_zero hz)
        filter_upwards [nodeKT_eventually_lt hd] with N hN
        have : nodeKT_bump 0 N z⁻¹ = 0 :=
          nodeKT_bump_far' 0 N (by rwa [dist_zero_right])
        simp [nodeKT_ptVF, nodeKT_valO, nodeKT_vfOf, hz, this]
  | some z₀ =>
    cases o' with
    | none => exact Eventually.of_forall fun N => by simp [nodeKT_ptVF, nodeKT_valO, nodeKT_vfOf]
    | some z =>
      have hz : z ≠ z₀ := fun e => h (by rw [e])
      filter_upwards [nodeKT_eventually_lt (dist_pos.2 hz)] with N hN
      simp [nodeKT_ptVF, nodeKT_valO, nodeKT_vfOf, nodeKT_bump_far' z₀ N hN]

/-! ## 3. Values at the marked points and the Kodaira–Spencer map -/

lemma nodeKT_valO_add (X Y : (ℂ → ℂ) × (ℂ → ℂ)) (o : Option ℂ) :
    nodeKT_valO (X + Y) o = nodeKT_valO X o + nodeKT_valO Y o := by
  cases o <;> rfl

lemma nodeKT_valO_smul (c : ℂ) (X : (ℂ → ℂ) × (ℂ → ℂ)) (o : Option ℂ) :
    nodeKT_valO (c • X) o = c * nodeKT_valO X o := by
  cases o <;> rfl

lemma nodeKT_valO_sum {ι : Type*} (s : Finset ι) (X : ι → (ℂ → ℂ) × (ℂ → ℂ)) (o : Option ℂ) :
    nodeKT_valO (∑ i ∈ s, X i) o = ∑ i ∈ s, nodeKT_valO (X i) o := by
  classical
  induction s using Finset.induction_on with
  | empty => cases o <;> rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, nodeKT_valO_add, ih]

variable {n : ℕ}

/-- **The values at the marked points**, `ξ ↦ (ξ(P_i))_i`, in the charts at the points. -/
def nodeKT_ev (P : Fin n → S2) : nodeKS_VF →ₗ[ℂ] (Fin n → ℂ) where
  toFun X i := nodeKT_valO X (nodeKT_co (P i))
  map_add' _ _ := funext fun _ => nodeKT_valO_add _ _ _
  map_smul' _ _ := funext fun _ => nodeKT_valO_smul _ _ _

lemma nodeKT_ev_apply (P : Fin n → S2) (X : nodeKS_VF) (i : Fin n) :
    nodeKT_ev P X i = nodeKT_valO X (nodeKT_co (P i)) := rfl

lemma nodeKT_mem_ker_ev (P : Fin n → S2) (X : nodeKS_VF) :
    X ∈ LinearMap.ker (nodeKT_ev P) ↔ (X : (ℂ → ℂ) × (ℂ → ℂ)) ∈ nodeKS_vanishing P := by
  rw [LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun i => (nodeKT_vanish_iff _ _).symm

/-- **The values at distinct points can be prescribed.** -/
theorem nodeKT_ev_surjective {P : Fin n → S2} (hP : Injective P) :
    Surjective (nodeKT_ev P) := by
  intro δ
  have hco : Injective (nodeKT_co ∘ P) := nodeKT_co_injective.comp hP
  have hev : ∀ᶠ N : ℕ in atTop, ∀ i j : Fin n, j ≠ i →
      nodeKT_valO (nodeKT_ptVF (nodeKT_co (P i)) N) (nodeKT_co (P j)) = 0 := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hji : j = i
    · exact Eventually.of_forall fun _ h => absurd hji h
    · exact (nodeKT_ptVF_other fun e => hji (hco e)).mono fun _ h _ => h
  obtain ⟨N, hN⟩ := hev.exists
  refine ⟨∑ i, δ i • ⟨nodeKT_ptVF (nodeKT_co (P i)) N, nodeKT_ptVF_mem _ N⟩, funext fun j => ?_⟩
  rw [nodeKT_ev_apply, Submodule.coe_sum, nodeKT_valO_sum,
    Finset.sum_eq_single j (fun i _ hij => by
      rw [Submodule.coe_smul, nodeKT_valO_smul, hN i j (Ne.symm hij), mul_zero])
      (fun h => absurd (Finset.mem_univ j) h),
    Submodule.coe_smul, nodeKT_valO_smul]
  change δ j * nodeKT_valO (nodeKT_ptVF (nodeKT_co (P j)) N) (nodeKT_co (P j)) = δ j
  rw [nodeKT_ptVF_self, mul_one]

/-- The class `[∂̄ξ] ∈ H¹(P)` of a vector field. -/
def nodeKT_ksV (P : Fin n → S2) : nodeKS_VF →ₗ[ℂ] nodeKS_H1 P :=
  (LinearMap.range (nodeKS_dbar0 P)).mkQ ∘ₗ nodeKS_dbarL

lemma nodeKT_ksV_ker (P : Fin n → S2) :
    LinearMap.ker (nodeKT_ev P) ≤ LinearMap.ker (nodeKT_ksV P) := by
  intro X hX
  rw [nodeKT_mem_ker_ev] at hX
  rw [LinearMap.mem_ker, nodeKT_ksV, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact ⟨⟨X, X.2, hX⟩, rfl⟩

/-- **The Kodaira–Spencer map of the moving points** `KS_P : ℂⁿ → H¹(P)`: `ξ(P) ↦ [∂̄ξ]`. -/
def nodeKT_KS (P : Fin n → S2) (hP : Injective P) : (Fin n → ℂ) →ₗ[ℂ] nodeKS_H1 P :=
  (LinearMap.ker (nodeKT_ev P)).liftQ (nodeKT_ksV P) (nodeKT_ksV_ker P) ∘ₗ
    ((nodeKT_ev P).quotKerEquivOfSurjective (nodeKT_ev_surjective hP)).symm.toLinearMap

/-- **`KS_P (ξ(P)) = [∂̄ξ]`** for every vector field `ξ`. -/
theorem nodeKT_KS_ev (P : Fin n → S2) (hP : Injective P) (X : nodeKS_VF) :
    nodeKT_KS P hP (nodeKT_ev P X) = Submodule.Quotient.mk (nodeKS_dbarL X) := by
  rw [nodeKT_KS, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  rfl

/-! ## 4. Naturality -/

/-- **Naturality of the Kodaira–Spencer map under transports**: for a transport `T` mapping `P`
to `P'`, `H¹(T) ∘ KS_P = KS_{P'} ∘ T'` with `(T' δ)_i = fac(P_i) δ_i`. -/
theorem nodeKT_KS_natural (T : nodeKT_Tr) {P P' : Fin n → S2} (hP : Injective P)
    (hP' : Injective P') (hPP : ∀ i, nodeKT_co (P' i) = T.g (nodeKT_co (P i)))
    (δ : Fin n → ℂ) :
    nodeKT_H1Equiv T hPP (nodeKT_KS P hP δ) =
      nodeKT_KS P' hP' (fun i => T.fac (nodeKT_co (P i)) * δ i) := by
  obtain ⟨X, rfl⟩ := nodeKT_ev_surjective hP δ
  have e : (fun i => T.fac (nodeKT_co (P i)) * nodeKT_ev P X i) = nodeKT_ev P' (T.V X) := by
    funext i
    rw [nodeKT_ev_apply, nodeKT_ev_apply, hPP, T.val]
  rw [e, nodeKT_KS_ev, nodeKT_KS_ev, nodeKT_H1Equiv_mk, T.comm]

/-- **The Kodaira–Spencer map along a Möbius map** `φ = nodeProp24_mobD`. -/
theorem nodeKT_KS_mob {p q r t : ℂ} (hd : p * t - q * r ≠ 0) {P : Fin n → S2}
    (hP : Injective P) (δ : Fin n → ℂ) :
    nodeKT_mobH1 hd P (nodeKT_KS P hP δ) =
      nodeKT_KS (fun i => nodeProp24_mobD hd (P i)) ((nodeProp24_mobD hd).injective.comp hP)
        (fun i => (nodeKT_mob hd).fac (nodeKT_co (P i)) * δ i) :=
  nodeKT_KS_natural _ hP _ _ δ

/-- **The Kodaira–Spencer map along the normalizing map of `nodeProp24_normalize`.** -/
theorem nodeKT_KS_normalize {P : Fin 4 → S2} (hP : Injective P) (h0 : P 0 ≠ -pt 2)
    (h1 : P 1 ≠ pt 2) (h2 : P 2 ≠ -pt 2) (h3 : P 3 ≠ -pt 2) (δ : Fin 4 → ℂ) :
    nodeKT_normalizeH1 hP h0 h1 h2 h3 (nodeKT_KS P hP δ) =
      nodeKT_KS (nodeDef212_pts (nodeProp24_crP P))
        (nodeDef212_pts_injective (nodeKT_crP_ne0 hP h0 h1 h2 h3)
          (nodeKT_crP_ne1 hP h0 h1 h2 h3))
        (fun i => (nodeKT_mob (nodeKT_nhd hP h0 h1 h2)).fac (nodeKT_co (P i)) * δ i) :=
  nodeKT_KS_natural _ hP _ _ δ

/-- The transport factors are nonzero, so `T'` is an isomorphism and `KS_{P'}` is onto iff
`KS_P` is. -/
lemma nodeKT_fac_bijective (T : nodeKT_Tr) (P : Fin n → S2) :
    Bijective fun δ : Fin n → ℂ => fun i => T.fac (nodeKT_co (P i)) * δ i := by
  refine ⟨fun δ δ' h => funext fun i => ?_, fun δ => ⟨fun i => (T.fac (nodeKT_co (P i)))⁻¹ * δ i,
    funext fun i => ?_⟩⟩
  · exact mul_left_cancel₀ (T.fac_ne _) (congr_fun h i)
  · simp only
    rw [← mul_assoc, mul_inv_cancel₀ (T.fac_ne _), one_mul]

/-- `KS_P` is onto `H¹(P)` (`∂̄ : Γ → Ω^{0,1}` is onto, `nodeKS_dbar_surjective`). -/
theorem nodeKT_KS_surjective {P : Fin n → S2} (hP : Injective P) :
    Surjective (nodeKT_KS P hP) := by
  intro c
  obtain ⟨η, rfl⟩ := Submodule.mkQ_surjective _ c
  obtain ⟨X, hX⟩ := nodeKS_dbar_surjective η
  exact ⟨nodeKT_ev P X, by rw [nodeKT_KS_ev, hX]; rfl⟩

/-! ## 5. Relation to the family of normal forms -/

lemma nodeKT_co_pts {κ : ℂ} (i : Fin 4) :
    nodeKT_co (nodeDef212_pts κ i) = ![some 1, none, some 0, some κ] i := by
  fin_cases i
  · change nodeKT_co (pt 0) = some 1
    rw [nodeKT_co_of_ne (pt_ne_neg 0), nodeU_chart_pt0]
  · exact nodeKT_co_neg
  · change nodeKT_co (pt 2) = some 0
    rw [nodeKT_co_of_ne nodeSa_pt2_ne_neg, holChart_neg_pt2]
  · exact nodeKT_co_chi_symm κ

/-- **`nodeKS_KS` is the Kodaira–Spencer map of the moving fourth point**:
`KS_κ(δ) = KS_{S(κ)} (0, 0, 0, 2iδ)`. -/
theorem nodeKT_KS_nodeKS {κ : ℂ} (h0 : κ ≠ 0) (h1 : κ ≠ 1) (δ : ℂ) :
    nodeKS_KS h0 h1 δ =
      nodeKT_KS (nodeDef212_pts κ) (nodeDef212_pts_injective h0 h1)
        (Pi.single 3 (2 * Complex.I * δ)) := by
  have hev : nodeKT_ev (nodeDef212_pts κ) ((2 * Complex.I * δ) • nodeKS_B h0 h1) =
      Pi.single 3 (2 * Complex.I * δ) := by
    rw [map_smul]
    funext i
    rw [Pi.smul_apply, nodeKT_ev_apply, nodeKT_co_pts, smul_eq_mul]
    fin_cases i <;>
      simp [nodeKT_valO, nodeKS_B, nodeKS_bumpVF, nodeKS_bump_one, nodeKS_bump_zero,
        nodeKS_bump_self]
  rw [← hev, nodeKT_KS_ev, nodeKS_KS_apply, map_smul, nodeKS_e]
  rfl

end GWMemoir
