import GWMemoir.Torus4ZS1

/-!
# `ev₁` on the nodal charts of `Z_{0,4}(T^{2n})`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: the
evaluation maps are sc-smooth), on the nodal charts `Ψ_{s, j}(a, η)` of `GWMemoir.Torus4Glob`
(the parameter set `O_q ⊆ ℂ ⊕ H^{3,δ₀}_c`, `GWMemoir.SaQFam`).

The first marked point `z₁ = e₀ ∈ S²₁` lies in the core of the glued surface for every `a`, so
`ev₁(Ψ_{s, j}(a, η)) = π(φ_q(q) + η(z₁))`.  The value `η(z₁)` of the section represented by a block
tuple `v` is linear in `v` and bounded by the sup bound `‖η‖ ≤ K ‖v‖` (`saQ_sup_bound`).

* `zsSndOp`: `(a, w) ↦ T w` on `ℂ ⊕ W` as an sc-operator into the constant sc-structure.
* **`zs_affine_isScSmoothMap`**: on the M-polyfold of a retract `O ⊆ ℂ ⊕ W`,
  `(a, w) ↦ π(c + T w)` is sc-smooth into `T^{2n}` for every `T : W₀ → E`.
* `zsEtaN`, `zsEvNL`: the section represented by `v ∈ H^{3,δ₀}_c` and its value at `z₁`, a
  continuous linear map; `zsEtaN_eq` (it is `η_p` on `O_q`).
* `zs_saQObj_ev1`: `u(z₁) = π(φ_q(q) + η_p(z₁))` for the object at `p ∈ O_q`, over `a = 0` and
  `a ≠ 0`; **`zs_ev1_node`** on the nodal chart of the splitting `s` (`σ_s(1) = 1`).
* **`zs_ev1_node_isScSmoothMap`**: `ev₁` is sc-smooth on every nodal chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. Affine maps on a retract of `ℂ ⊕ W` into `T^{2n}` -/

section Affine

/-- `(a, w) ↦ T w` on `ℂ ⊕ W` as an sc-operator into `const E`. -/
def zsSndOp {W : ScBanach} (T : W 0 →L[ℝ] E) :
    ScOperator ((ScBanach.const ℂ).prod W) (ScBanach.const E) where
  lvl m := (T.comp (W.toBase m)).comp (ContinuousLinearMap.snd ℝ ℂ (W m))
  incl_comm _ _ := rfl

lemma zsSndOp_zero {W : ScBanach} (T : W 0 →L[ℝ] E) (z : ((ScBanach.const ℂ).prod W) 0) :
    zsSndOp T 0 z = T z.2 := rfl

variable (L : TorusLattice E) [CompactSpace (TorusQ L)]
variable {W : ScBanach} {C O : Set (((ScBanach.const ℂ).prod W) 0)}

/-- **`(a, w) ↦ π(c + T w)` is sc-smooth** on the M-polyfold of a retract `O ⊆ ℂ ⊕ W`, into
`T^{2n}`: near `(a₀, w₀)` it reads the affine map `(a, w) ↦ c + T w + c'` in the chart of `T^{2n}`
at the image (an sc-operator followed by a translation). -/
theorem zs_affine_isScSmoothMap (hO : IsScRetract ((ScBanach.const ℂ).prod W) C O) (o₀ : O)
    (T : W 0 →L[ℝ] E) (c₀ : E) :
    (saUPolyR hO o₀).IsScSmoothMap (zsTPoly L) (fun x => torusPi L (c₀ + T x.down.1.2)) := by
  classical
  set F : ULift.{1} O → TorusQ L := fun x => torusPi L (c₀ + T x.down.1.2) with hFdef
  have hval : Continuous fun x : ULift.{1} O => x.down.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_uliftDown)
  have hcont : Continuous F :=
    (torus_continuous_pi L).comp (continuous_const.add (T.continuous.comp hval))
  refine MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ hcont.continuousOn fun y _ => ?_
  set w₀ : W 0 := y.down.1.2
  set S : Set (((ScBanach.const ℂ).prod W) 0) := {z | ‖T z.2 - T w₀‖ < 1 / 4} with hSdef
  have hSo : IsOpen S :=
    isOpen_lt (continuous_norm.comp ((T.continuous.comp continuous_snd).sub continuous_const))
      continuous_const
  set V : Set (ULift.{1} O) := {x | x.down.1 ∈ S} with hVdef
  have hVo : IsOpen V := hSo.preimage (continuous_subtype_val.comp continuous_uliftDown)
  set φ := saURetractChart hO o₀ with hφ
  set ψ := manifoldChart 𝓘(ℝ, E) (Homeomorph.refl (TorusQ L)) (chartAt E (F y)) with hψ
  set k : E := torusLift L (torusPi L (c₀ + T w₀)) - (c₀ + T w₀) with hk
  have hnear : ∀ z ∈ S, torusPi L (c₀ + T z.2) ∈ (chartAt E (F y)).source ∧
      ψ (torusPi L (c₀ + T z.2)) = c₀ + T z.2 + k := fun z hz => by
    have h1 : ‖(c₀ + T z.2) - (c₀ + T w₀)‖ < 1 / 4 := by
      rw [add_sub_add_left_eq_sub]; exact hz
    exact torus_chart_pi_near L (z₀ := c₀ + T w₀) (v := c₀ + T z.2) h1
  have himg : φ '' V = O ∩ S := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.down.2, hx⟩
    · rintro ⟨hz, hzS⟩; exact ⟨ULift.up ⟨z, hz⟩, hzS, rfl⟩
  have hsymm : ∀ z (hz : z ∈ O), φ.symm z = ULift.up ⟨z, hz⟩ := fun z hz => by
    change (if h : z ∈ O then ULift.up.{1} (⟨z, h⟩ : O) else ULift.up o₀) = _
    rw [dif_pos hz]
  refine ⟨φ, ψ, V, MPolyfold.isChart_of_mem _ (mem_singleton _),
    isChart_manifoldChart_chartAt _ _, hVo, ?_, fun x _ => ⟨mem_univ _, mem_univ _⟩,
    fun x hx => (hnear _ hx).1, ?_⟩
  · change ‖T w₀ - T w₀‖ < 1 / 4
    rw [sub_self, norm_zero]; norm_num
  rw [himg]
  -- the affine map `z ↦ c + T z.2 + k`
  have h1 : IsScSmoothRetractMap ((ScBanach.const ℂ).prod W) C O (ScBanach.const E) univ univ
      (zsSndOp T 0) := (zsSndOp T).isScSmoothRetractMap hO (mapsTo_univ _ _)
  have h2 : IsScSmoothRetractMap (ScBanach.const E) univ univ (ScBanach.const E) univ univ
      (fun v : E => c₀ + v + k) :=
    isScSmoothRetractMap_const_of_contDiffOn isOpen_univ
      ((contDiff_const.add contDiff_id).add contDiff_const).contDiffOn (mapsTo_univ _ _)
  have h3 := (h2.comp h1 (isScRetract_univ _)).restrict hO (W := S)
  refine IsScSmoothRetractMap.mono_target (h3.congr ?_) ?_
  · rintro z ⟨hz, hzS⟩
    change c₀ + T z.2 + k = ψ (F (φ.symm z))
    rw [hsymm z hz]
    exact (hnear z hzS).2.symm
  · rintro z ⟨hz, hzS⟩
    change ψ (F (φ.symm z)) ∈ ψ.model.O
    rw [hsymm z hz]
    exact ψ.mapsTo_model _ (hnear z hzS).1

end Affine

/-! ## 2. The value at `z₁` of the section represented by a block tuple -/

section EvalN

variable {c₀ : E} {J : AlmostComplexStructure E E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => c₀)} {hsm : NeckSmooth A}
  {G : GlueDataN A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}

local notation "WN" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **The section represented by `v ∈ H^{3,δ₀}_c`** (`saGood_of_mem`). -/
def zsEtaN (v : (WN) 0) : Section E twoSpheres :=
  (saGood_of_mem A δ h0 hmono hA ((ScBanach.mem_levelSub _).1 v.2)).choose

lemma zsEtaN_spec (v : (WN) 0) :
    Continuous (zsEtaN v) ∧ IsRep (zsEtaN v) v.1 := by
  obtain ⟨hc, -, hr, -⟩ :=
    (saGood_of_mem A δ h0 hmono hA ((ScBanach.mem_levelSub _).1 v.2)).choose_spec
  exact ⟨(nodeQ_isContSection_const (Q := E) c₀ _).1 hc, hr⟩

lemma zsEtaN_add (v w : (WN) 0) : zsEtaN (v + w) = zsEtaN v + zsEtaN w :=
  t4z_eq_of_isRep (zsEtaN_spec (v + w)).1 ((zsEtaN_spec v).1.add (zsEtaN_spec w).1)
    (zsEtaN_spec (v + w)).2 ((zsEtaN_spec v).2.add (zsEtaN_spec w).2)

lemma zsEtaN_smul (r : ℝ) (v : (WN) 0) : zsEtaN (r • v) = r • zsEtaN v :=
  t4z_eq_of_isRep (zsEtaN_spec (r • v)).1 ((zsEtaN_spec v).1.const_smul r)
    (zsEtaN_spec (r • v)).2 ((zsEtaN_spec v).2.smul r)

variable (J hsm G δ h0 hmono hA hδ hδ0 hG) in
/-- **The value at `z₁ = e₀ ∈ S²₁`**, `v ↦ η_v(z₁)`, as a continuous linear map
`H^{3,δ₀}_c → E` (sup bound `‖η_v‖ ≤ K ‖v‖`). -/
def zsEvNL : (WN) 0 →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun v => zsEtaN v (markedTwo 0)
      map_add' := fun v w => by rw [zsEtaN_add]; rfl
      map_smul' := fun r v => by rw [zsEtaN_smul]; rfl }
    (saQK E) fun v => by
      have h := saQ_sup_bound ((nodeQ_isContSection_const (Q := E) c₀ _).2 (zsEtaN_spec v).1)
        (zsEtaN_spec v).2 (markedTwo 0)
      exact h

lemma zsEvNL_apply (v : (WN) 0) :
    zsEvNL J hsm G δ h0 hmono hA hδ hδ0 hG v = zsEtaN v (markedTwo 0) := rfl

end EvalN

/-! ## 3. `ev₁` on the objects of `O_q` -/

section ObjN

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))

variable {q : TorusQ L} {J : AlmostComplexStructure E E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} {hsm : NeckSmooth A}
  {G : GlueDataN A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- On `O_q` the section `η_p` is the section represented by the block tuple of `p`. -/
lemma zsEtaN_eq (p : saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) :
    saQEta p = zsEtaN p.1.2 := rfl

/-- **`u(z₁) = π(φ_q(q) + η_p(z₁))`** for the object at `p ∈ O_q`: over `a = 0`, `u = π(φ_q(q) + η)`
on `S² ⊔ S²` (`torus4Node_glued0`); over `a ≠ 0` the marked point `z₁` is in the core of `S_a`,
where the glued map is `π(φ_q(q) + η)` (`nodeSec_u_Psi`, `nodeSa_Psi_marked`). -/
theorem zs_saQObj_ev1 (p : saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ) :
    (saQObj (torusOmega L J₀ hsq hskew) p).u ((saQObj (torusOmega L J₀ hsq hskew) p).dom.marked 0)
      = torusPi L (nodeQ_c q + saQEta p (markedTwo 0)) := by
  by_cases h : p.1.1 = 0
  · have e : saQObj (torusOmega L J₀ hsq hskew) p = nodeQHGlued0 3 (torusOmega L J₀ hsq hskew)
        le_rfl q (saQEta_spec p).2.2.2 hδ0 (hδ 0).le (saQ_small p)
        (saU_match (saQEta_spec p).2.1) := by rw [saQObj, dif_pos h]
    have key : ∀ α : StableMap (torusOmega L J₀ hsq hskew) 4 3 (δ 0),
        α = nodeQHGlued0 3 (torusOmega L J₀ hsq hskew) le_rfl q (saQEta_spec p).2.2.2 hδ0
          (hδ 0).le (saQ_small p) (saU_match (saQEta_spec p).2.1) →
        α.u (α.dom.marked 0) = torusPi L (nodeQ_c q + saQEta p (markedTwo 0)) := by
      rintro _ rfl
      exact torus4Node_exp L q _
    exact key _ e
  · have e : saQObj (torusOmega L J₀ hsq hskew) p = nodeQHGluedSa 3 (torusOmega L J₀ hsq hskew)
        hβ le_rfl q (saQEta_spec p).2.2.2 (saQ_small p) p.1.1 h (saQCore_half p) := by
      rw [saQObj, dif_neg h]
    have key : ∀ α : StableMap (torusOmega L J₀ hsq hskew) 4 3 (δ 0),
        α = nodeQHGluedSa 3 (torusOmega L J₀ hsq hskew) hβ le_rfl q (saQEta_spec p).2.2.2
          (saQ_small p) p.1.1 h (saQCore_half p) →
        α.u (α.dom.marked 0) = torusPi L (nodeQ_c q + saQEta p (markedTwo 0)) := by
      rintro _ rfl
      change nodeQ_u q β p.1.1 (saQEta p) (nodeSa_marked p.1.1 0) = _
      rw [← nodeSa_Psi_marked h (saQCore_half p) 0, torus4Node_gluedSa]
      change torusPi L (nodeSec_u β p.1.1 (nodeQ_c q) (saQEta p)
        (nodeSa_Psi p.1.1 (nodeU_markedSa nodeU_stdDisks (glLength p.1.1) 0))) = _
      rw [nodeSec_u_Psi hβ h (saQCore_half p)]
      rfl
    exact key _ e

end ObjN

/-! ## 4. `ev₁` on the nodal charts of `Z_{0,4}(T^{2n})` -/

section NodeZ

variable (L : TorusLattice E) [Fact L.Cocompact] {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)

local notation "PN" => t4gPN L hsq hskew As δs h0s hmonos c

/-- `σ_s` maps the first marked point to itself. -/
lemma zs_sigma_zero (s : Fin 3) : t4gSigma s 0 = 0 := by
  fin_cases s <;> rfl

/-- The value at `z₁` on the nodal chart of `q_j`. -/
abbrev zsEvNj (j : Fin N) :=
  zsEvNL (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG

/-- **`ev₁ ∘ Ψ_{s, j}(a, v) = π(φ_{q_j}(q_j) + η_v(z₁))`.** -/
theorem zs_ev1_node (s : Fin 3) (j : Fin N) (p : (PN s j).O) :
    t4γEv1Obj L hsq hskew As δs h0s hmonos c ((PN s j).obj p) =
      torusPi L (nodeQ_c (c j).q + zsEvNj L hsq c j p.down.1.2) := by
  have h := zs_saQObj_ev1 L hsq hskew p.down
  change (saQObj (torusOmega L J₀ hsq hskew) p.down).u
    ((saQObj (torusOmega L J₀ hsq hskew) p.down).dom.marked (t4gSigma s 0)) = _
  rw [zs_sigma_zero]
  exact h

/-- **`ev₁` is sc-smooth on the nodal chart `(s, j)`.** -/
theorem zs_ev1_node_isScSmoothMap (s : Fin 3) (j : Fin N) :
    (PN s j).P.IsScSmoothMap (zsTPoly L)
      (fun o => t4γEv1Obj L hsq hskew As δs h0s hmonos c ((PN s j).obj o)) := by
  have h := zs_affine_isScSmoothMap L (saQ_isScRetract (c j).q (torus4NodeJ J₀ hsq) (c j).hsm
      (c j).G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA
      nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG Neck.isCutoff_stdCutoff)
    (saQCore0 (c j).q (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
      nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
      nodeWeights_spec.1 (c j).hG Neck.isCutoff_stdCutoff) (zsEvNj L hsq c j) (nodeQ_c (c j).q)
  refine h.congr fun o _ => ?_
  exact (zs_ev1_node L hsq hskew As δs h0s hmonos c s j o).symm

end NodeZ

end GWMemoir
