import GWMemoir.Torus4ZK2

/-!
# The fibre charts `T4zFibCharts` from families of sc-operators on the forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.3 (Lemma 3.17,
pp. 72–74) with Theorem 2.55 (p. 56) for the fibres, and §3.6 (Proposition 3.39, p. 98), on the
charts of `GWMemoir.Torus4ZB4`: the smooth chart `none` and the nodal charts `some (s, j)`.

Over `a ≠ 0` the fibre chart of the nodal chart `(s, j)` is the fibre part of the chart map
`Ψ_a`: a map `Φ_{s,j}(a) : F → F₀` from the `(0,1)`-forms on the glued domain (the fibre `F` of
`K`, through `ρ_a`) to the `(0,1)`-forms `F₀` of the smooth chart, with a map
`Γ_{s,j}(a) : F₀ → F` back.  Given the two maps as families of sc-operators in the class
`IsScFam n` for every `n` near every parameter of a point isomorphic to a point of the smooth
chart (`T4zkForms`), with `ρ_a Γ Φ = id` on the fibre, `Φ ρ_a Γ = id`, and `Φ` carrying `fGlue`
to `Dξ` at isomorphic objects:

* `t4zkΦ`, `t4zkΦi`: the fibre charts `L_i(x) → F₀` and back;
* **`t4zk_fibN`**: `T4zfN`, the map `k ↦ (θ(p k), Φ(p k) k)` is a local strong bundle
  isomorphism along the chart map `τ` of `T4gNodeChart`, as the composite
  `ι*K → K → O × F₀ → O_q × F₀ → O_sm × F₀` of `t4zh_pb_iso`, `t4zk_A_locIso` and two changes
  of base `t4zk_pb_locIso`;
* **`t4zk_fibCharts`**: `T4zFibCharts` from `T4zkForms` and `T4zfU`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.StrongPolyfoldBundle
open Polyfold.PolyfoldClass GroupoidalCategory.BasicConstruction
open GCT.VectorBundle.StrongPolyfoldBundleConstruction GWMemoir.Neck
open Neck (isCutoff_stdCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Z

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)
  (hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos c i)
    (t4gZPsi L hsq hskew As δs h0s hmonos c j))
  (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos c) (gwTransitionData (t4g_theorem_3_13
    (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed t4g_pointFinite))

local notation "ΨZ" => t4zbΨ L hsq hskew As δs h0s hmonos c hL h322
local notation "DZ" => t4zbD L hsq hskew As δs h0s hmonos c hL h322
local notation "GZ" => t4zbG L hsq hskew As Gs δs h0s hmonos c hL h322
local notation "F0" => t4zbF L hsq As δs h0s hmonos c none

/-- The fibre `F₀` of the smooth chart, an sc-Banach space: the `(0,1)`-forms on the sphere. -/
abbrev t4zkFS := fibSc (torusJ L J₀ hsq) As δs h0s hmonos

/-- The base `E₀` of the smooth chart: the sections on the sphere. -/
abbrev t4zkES := secSc As δs h0s hmonos

/-! ## 1. The fibre charts -/

variable {L hsq hskew As Gs δs h0s hmonos c hL h322}

variable (Φf : ∀ (_ : Fin 3) (j : Fin N), ℂ → ScOperator (t4zfSF L hsq (c j))
    (t4zkFS L hsq As δs h0s hmonos))
  (Γf : ∀ (_ : Fin 3) (j : Fin N), ℂ → ScOperator (t4zkFS L hsq As δs h0s hmonos)
    (t4zfSF L hsq (c j)))

variable (L hsq hskew As δs h0s hmonos c hL h322) in
/-- **The fibre charts** `Φ(x) : L_i(x) → F₀`: the identity on the smooth chart, and
`ξ ↦ Φ_{s,j}(a) ξ` on the nodal chart `(s, j)` at `x = (a, η)`. -/
def t4zkΦ : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] F0
  | none, _ => Submodule.subtypeL _
  | some (s, j), x => ContinuousLinearEquiv.ulift.symm.toContinuousLinearMap.comp
      ((Φf s j x.down.1.1 0).comp (ContinuousLinearEquiv.ulift.toContinuousLinearMap.comp
        ((DZ (some (s, j))).rep.L x).subtypeL))

lemma t4zk_memL (s : Fin 3) (j : Fin N) (x : (ΨZ (some (s, j))).O)
    (ξ : t4zfSF L hsq (c j) 0) :
    (ULift.up (t4zhRho L hsq (c j) 0 x.down.1.1 ξ) : t4zbF L hsq As δs h0s hmonos c (some (s, j))) ∈
      (DZ (some (s, j))).rep.L x :=
  (t4nbData_mem_L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2 (saFLvl_idem _ _ _ _ _ _ _ _ _ _ _ _ _)

variable (L hsq hskew As δs h0s hmonos c hL h322) in
/-- **The inverse fibre charts** `Φ⁻¹(x) : F₀ → L_i(x)`: the identity on the smooth chart, and
`w ↦ ρ_a Γ_{s,j}(a) w` on the nodal chart `(s, j)` at `x = (a, η)`. -/
def t4zkΦi : ∀ i (x : (ΨZ i).O), F0 →L[ℝ] (DZ i).rep.L x
  | none, _ => (ContinuousLinearMap.id ℝ F0).codRestrict _ fun _ => Submodule.mem_top
  | some (s, j), x => (ContinuousLinearEquiv.ulift.symm.toContinuousLinearMap.comp
      ((t4zhRho L hsq (c j) 0 x.down.1.1).comp ((Γf s j x.down.1.1 0).comp
        ContinuousLinearEquiv.ulift.toContinuousLinearMap))).codRestrict _
      fun _ => t4zk_memL s j x _

lemma t4zkΦ_some (s : Fin 3) (j : Fin N) (x : (ΨZ (some (s, j))).O)
    (v : (DZ (some (s, j))).rep.L x) :
    (t4zkΦ L hsq hskew As δs h0s hmonos c hL h322 Φf (some (s, j)) x v).down =
      Φf s j x.down.1.1 0 v.1.down := rfl

lemma t4zkΦi_some (s : Fin 3) (j : Fin N) (x : (ΨZ (some (s, j))).O) (w : F0) :
    (t4zkΦi L hsq hskew As δs h0s hmonos c hL h322 Γf (some (s, j)) x w).1.down =
      t4zhRho L hsq (c j) 0 x.down.1.1 (Γf s j x.down.1.1 0 w.down) := rfl

/-- A point of a nodal chart is over `‖a‖ < a₂`. -/
lemma t4zk_norm_lt (s : Fin 3) (j : Fin N) (x : (ΨZ (some (s, j))).O) :
    ‖x.down.1.1‖ < saA2 (c j).hG :=
  by rw [t4nb_saA2_eq]; exact x.down.2.1.1

/-- The fibre `L_{s,j}(x)` is `{ξ : ρ_a ξ = ξ}`. -/
lemma t4zk_rho_of_memL (s : Fin 3) (j : Fin N) (x : (ΨZ (some (s, j))).O)
    (v : (DZ (some (s, j))).rep.L x) :
    t4zhRho L hsq (c j) 0 x.down.1.1 v.1.down = v.1.down := by
  have h : v.1 ∈ t4nbL (c j).q (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
      nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1
      (c j).hG (t4nbι (c j).q (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
        nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1
        (c j).hG x) := v.2
  have h2 := Submodule.mem_comap.1 h
  have h3 := (mem_saFib _ _ _ _ _ _ _ _ _ _).1 h2
  exact h3

/-! ## 2. The hypothesis on the families -/

variable (L hsq hskew As Gs δs h0s hmonos c hL h322) in
/-- **The fibre parts of the chart maps as families of sc-operators** (memoir Lemma 3.17 with
Theorem 2.55 for the fibres): for the nodal chart `(s, j)`, maps `Φ_{s,j}(a) : F → F₀` and
`Γ_{s,j}(a) : F₀ → F` with
* `ρ_a Γ(a) Φ(a) ξ = ξ` for `ρ_a ξ = ξ` and `Φ(a) ρ_a Γ(a) w = w`, at the parameters `a ≠ 0`
  of the points of the chart;
* `Φ(a)` carrying `fGlue(a, η)` to `Dξ` at isomorphic objects `Ψ_{s,j}(a, η) ≅ Ψ_{sm}(z)`;
* near the parameter `a` of every point isomorphic to a point of the smooth chart, an open set
  `B` of parameters `a ≠ 0` of points of the chart on which `Φ` and `Γ` are in the class `IsScFam n` for every
  `n`. -/
def T4zkForms : Prop :=
  (∀ s j (x : (ΨZ (some (s, j))).O), x.down.1.1 ≠ 0 → ∀ ξ,
    t4zhRho L hsq (c j) 0 x.down.1.1 ξ = ξ →
      t4zhRho L hsq (c j) 0 x.down.1.1 (Γf s j x.down.1.1 0 (Φf s j x.down.1.1 0 ξ)) = ξ) ∧
  (∀ s j (x : (ΨZ (some (s, j))).O), x.down.1.1 ≠ 0 → ∀ w,
    Φf s j x.down.1.1 0 (t4zhRho L hsq (c j) 0 x.down.1.1 (Γf s j x.down.1.1 0 w)) = w) ∧
  (∀ s j x z, MBRel (ΨZ) (some (s, j)) x none z →
    Φf s j x.down.1.1 0 (fGlue (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
      nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1
      (c j).hG x.down.1) = torus4CR L (torusJ L J₀ hsq) Gs δs h0s hmonos z) ∧
  (∀ s j x z, MBRel (ΨZ) (some (s, j)) x none z →
    ∃ B : Set ℂ, IsOpen B ∧ x.down.1.1 ∈ B ∧
      (∀ a ∈ B, ∃ y : (ΨZ (some (s, j))).O, y.down.1.1 = a ∧ a ≠ 0) ∧
      ∀ n, IsScFam n ℂ _ _ B (Φf s j) ∧ IsScFam n ℂ _ _ B (Γf s j))

/-! ## 3. The identities of `T4zFibCharts` -/

variable {Φf Γf}

lemma t4zk_inv1 (H : T4zkForms L hsq hskew As Gs δs h0s hmonos c hL h322 Φf Γf) (s : Fin 3)
    (j : Fin N) (x : (ΨZ (some (s, j))).O) (hx : x.down.1.1 ≠ 0)
    (v : (DZ (some (s, j))).rep.L x) :
    t4zkΦi L hsq hskew As δs h0s hmonos c hL h322 Γf (some (s, j)) x
      (t4zkΦ L hsq hskew As δs h0s hmonos c hL h322 Φf (some (s, j)) x v) = v :=
  Subtype.ext (ULift.ext _ _ (H.1 s j x hx _ (t4zk_rho_of_memL s j x v)))

lemma t4zk_inv2 (H : T4zkForms L hsq hskew As Gs δs h0s hmonos c hL h322 Φf Γf) (s : Fin 3)
    (j : Fin N) (x : (ΨZ (some (s, j))).O) (hx : x.down.1.1 ≠ 0) (w : F0) :
    t4zkΦ L hsq hskew As δs h0s hmonos c hL h322 Φf (some (s, j)) x
      (t4zkΦi L hsq hskew As δs h0s hmonos c hL h322 Γf (some (s, j)) x w) = w :=
  ULift.ext _ _ (H.2.1 s j x hx w.down)

lemma t4zk_sec (H : T4zkForms L hsq hskew As Gs δs h0s hmonos c hL h322 Φf Γf) (s : Fin 3)
    (j : Fin N) (x : (ΨZ (some (s, j))).O) (z : (ΨZ none).O)
    (hxz : MBRel (ΨZ) (some (s, j)) x none z) :
    t4zkΦ L hsq hskew As δs h0s hmonos c hL h322 Φf (some (s, j)) x (GZ (some (s, j)) x) =
      (GZ none z : F0) :=
  ULift.ext _ _ (H.2.2.1 s j x z hxz)

/-! ## 4. (N): the fibre chart as a local strong bundle isomorphism -/

set_option maxHeartbeats 1000000 in
/-- **(N) for the fibre charts `t4zkΦ`**: near a point `x` of the nodal chart `(s, j)`
isomorphic to a point of the smooth chart, `k ↦ (τ(p k), Φ(p k) k)` is a local strong bundle
isomorphism along the chart map `τ` of `T4gNodeChart`, as the composite
`ι*K → K → O × F₀ → O_q × F₀ → O_sm × F₀`. -/
theorem t4zk_fibN (HN : ∀ s j, T4gNodeChart L hsq hskew As δs h0s hmonos c s j)
    (H : T4zkForms L hsq hskew As Gs δs h0s hmonos c hL h322 Φf Γf) :
    T4zfN L hsq hskew As δs h0s hmonos c hL h322
      (t4zkΦ L hsq hskew As δs h0s hmonos c hL h322 Φf)
      (t4zkΦi L hsq hskew As δs h0s hmonos c hL h322 Γf) := by
  intro s j x z hxz
  obtain ⟨τ, g, hch⟩ := HN s j
  obtain ⟨B, hBo, hxB, hBa, hfam⟩ := H.2.2.2 s j x z hxz
  have hx0 : x.down.1.1 ≠ 0 := t4zf_ne_of_sm hxz
  set V : Set (ΨZ (some (s, j))).O :=
    t4gVs L hsq hskew As δs h0s hmonos c s j ∩ {y | y.down.1.1 ∈ B} with hVdef
  have hVo : IsOpen V := (isOpen_t4gVs L hsq hskew As δs h0s hmonos c s j).inter (hBo.preimage
    (continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown)))
  have hd := t4zh_ι_diffeo (c j).q (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
    nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1
    (c j).hG
  have h1 := (t4zh_pb_iso (t4zhB L hsq (c j)) (t4zhHι L hsq (c j)) hd x).restrict hVo
    (subset_univ _)
  have hBA : ∀ a ∈ B, ‖a‖ < glA0 (c j).hG := fun a ha => by
    obtain ⟨y, rfl, -⟩ := hBa a ha
    exact (t4zk_norm_lt s j y).trans_le (saA2_le_a0 _)
  have hinv1 : ∀ a ∈ B, ∀ ξ, t4zhRho L hsq (c j) 0 a ξ = ξ →
      t4zhRho L hsq (c j) 0 a (Γf s j a 0 (Φf s j a 0 ξ)) = ξ := fun a ha => by
    obtain ⟨y, rfl, hy⟩ := hBa a ha
    exact H.1 s j y hy
  have hinv2 : ∀ a ∈ B, ∀ w, Φf s j a 0 (t4zhRho L hsq (c j) 0 a (Γf s j a 0 w)) = w :=
    fun a ha => by
      obtain ⟨y, rfl, hy⟩ := hBa a ha
      exact H.2.1 s j y hy
  have hsub2 : t4zhι L hsq (c j) '' V ⊆ t4zkV (c j) B := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy.2
  have h2 := (t4zk_A_locIso (E' := t4zkES L As δs h0s hmonos) (F' := t4zkFS L hsq As δs h0s hmonos)
    hBo hBA (fun n => (hfam n).1) (fun n => (hfam n).2) hinv1 hinv2).restrict h1.isOpen' hsub2
  rw [image_id] at h2
  have hsub3 : t4zhι L hsq (c j) '' V ⊆ t4zhRc L hsq (c j) := by
    rintro _ ⟨y, -, rfl⟩
    exact hd.mapsTo (mem_univ y)
  have h3 := (t4zk_pb_locIso (B := iaBundle (t4zkES L As δs h0s hmonos)
    (t4zkFS L hsq As δs h0s hmonos)) (hf₁ := t4zk_f0_smooth L hsq (c j) (t4zkES L As δs h0s hmonos))
    (hf₂ := cp_isScSmoothMap_f (ΨZ (some (s, j))).toUniformizer (t4zkES L As δs h0s hmonos))
    hd.symm (fun _ => rfl) fun _ => rfl).restrict h1.isOpen' hsub3
  have hsub4 : t4zhS L hsq (c j) '' (t4zhι L hsq (c j) '' V) ⊆
      t4gVs L hsq hskew As δs h0s hmonos c s j := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have e : t4zhS L hsq (c j) (t4zhι L hsq (c j) y) = y := hd.left_inv y (mem_univ y)
    rw [e]
    exact hy.1
  have h4 := (t4zk_pb_locIso (B := iaBundle (t4zkES L As δs h0s hmonos)
    (t4zkFS L hsq As δs h0s hmonos))
    (hf₁ := cp_isScSmoothMap_f (ΨZ (some (s, j))).toUniformizer (t4zkES L As δs h0s hmonos))
    (hf₂ := cp_isScSmoothMap_f (ΨZ none).toUniformizer (t4zkES L As δs h0s hmonos))
    hch.diffeo (fun _ => rfl) fun _ => rfl).restrict h3.isOpen' hsub4
  have hc := h4.comp (h3.comp (h2.comp h1))
  refine ⟨V, _, τ, hVo, ⟨hx0, hxB⟩, fun y hy => (t4zt_rel_iff y (τ y)).2 (hch.iso y hy.1),
    hc.congr (fun y _ => congrArg τ (hd.left_inv y (mem_univ y))) fun k _ => ?_⟩
  have hk : t4zhP L hsq (c j) k.1.2 = t4zhι L hsq (c j) k.1.1 := k.2
  have ha : ((k.1.2 : linFamDom (t4zSE L hsq (c j)) 0 × t4zfSF L hsq (c j) 0).1).1 =
      k.1.1.down.1.1 := congrArg (fun y : t4zhO L hsq (c j) => y.1.1) hk
  have hb : t4zhS L hsq (c j) (t4zhP L hsq (c j) k.1.2) = k.1.1 := by
    rw [hk]; exact hd.left_inv _ (mem_univ _)
  refine Subtype.ext (Prod.ext (congrArg τ hb) (Prod.ext rfl ?_))
  exact congrArg (fun a => Φf s j a 0
    (k.1.2 : linFamDom (t4zSE L hsq (c j)) 0 × t4zfSF L hsq (c j) 0).2) ha

/-! ## 5. `T4zFibCharts` -/

variable {X : Type 1} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **`T4zFibCharts` from the families of sc-operators on the forms**: given the chart maps
`T4gNodeChart`, the families `T4zkForms`, and the compatibility `T4zfU` of the fibre charts
`t4zkΦ`, `t4zkΦi` with `T` between the charts of one splitting, the fibre charts satisfy
`T4zFibCharts`. -/
theorem t4zk_fibCharts (HN : ∀ s j, T4gNodeChart L hsq hskew As δs h0s hmonos c s j)
    (H : T4zkForms L hsq hskew As Gs δs h0s hmonos c hL h322 Φf Γf)
    {T : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] X}
    (hU : T4zfU L hsq hskew As δs h0s hmonos c hL h322
      (t4zkΦ L hsq hskew As δs h0s hmonos c hL h322 Φf)
      (t4zkΦi L hsq hskew As δs h0s hmonos c hL h322 Γf) T) :
    T4zFibCharts L hsq hskew As Gs δs h0s hmonos c hL h322 T :=
  ⟨t4zkΦ L hsq hskew As δs h0s hmonos c hL h322 Φf,
    t4zkΦi L hsq hskew As δs h0s hmonos c hL h322 Γf, fun _ _ => rfl, fun _ _ => rfl,
    fun s j x hx v => t4zk_inv1 H s j x hx v, fun s j x hx w => t4zk_inv2 H s j x hx w,
    fun s j x z hxz => t4zk_sec H s j x z hxz, t4zk_fibN HN H, hU⟩

end Z

end GWMemoir
