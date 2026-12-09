import GWMemoir.Torus4GlobN1
import GWMemoir.Torus4GlobM5c
import GWMemoir.Torus4GlobR3
import GWMemoir.Torus4Gamma3
import GWMemoir.Torus4GlobZ1

/-!
# The chart map of `12 | 34` into the smooth chart: the forward direction from a family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.3 (Lemma 3.17,
pp. 72–74) with Theorem 2.55 (p. 56), for the family of `GWMemoir.Torus4Glob`.

For `p = (a, v) ∈ O_q`, `a ≠ 0`, the lift `ξ_p` of `GWMemoir.Torus4GlobM1` is the element of
`E₀ = H^{3,δ₀}(S², E)` with section `φ_q(q) + ⊕_a η_v ∘ Ψ_a⁻¹`, where
`⊕_a η ∘ Ψ_a⁻¹ = nodeSec_G a η ∘ M_{c(a)}⁻¹` (`nodeSec_u`).  The analytic input is the
family form of Theorem 2.55 for this pull-back: near every `a₀ ≠ 0` a family of sc-operators
`F(a)` from the blocks of the nodal atlas to `E₀`, in the class `IsScFam n` for every `n`, with
`F(a) v` the element whose section is `nodeSec_G a η ∘ M_{c(a)}⁻¹` whenever `v` represents `η`
(`T4nFwdFam`).  The inverse direction uses the family form for a right inverse of the gluing
(`T4nInvFam`, `GWMemoir.Torus4GlobN3`, `GWMemoir.Torus4GlobN4`); the two are assembled in
`GWMemoir.Torus4GlobN5`.

* `t4n_isScSmoothOn_of_contMDiffOn`: a `C^∞` map of finite-dimensional manifolds on an open set
  is sc-smooth there;
* `t4nLamΛ`, `t4nLamΛ_contMDiffOn`: `a ↦ λ(a) ∈ Λ₀`, `C^∞` where `λ(a) ∈ Λ₀`
  (`t4γLam_contDiff`);
* `t4n_torusEta_add`, `t4n_torusEta_add_cst`, `t4n_torusEta_sub_cst`: the section of a sum;
* **`T4nFwdFam`**, **`T4nInvFam`**: the two family statements;
* **`t4n_xi_eq`**: `ξ_p = F(a) v + φ_q(q)` over the parameters of the family;
* `t4n_xi_isScSmoothOn`: `p ↦ ξ_p` is sc-smooth on `{p : a ∈ B}`;
* **`t4n_tau_isScSmoothOn`**: `τ(p) = (λ(a), [ξ_p])` is sc-smooth on `{p : a ∈ B}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Smooth maps of manifolds on open sets -/

section Manifold

variable {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {M M' : Type} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M]
  [ParacompactSpace M] [TopologicalSpace M'] [ChartedSpace F' M'] [IsManifold 𝓘(ℝ, F') ∞ M']
  [T2Space M'] [ParacompactSpace M']

/-- **A `C^∞` map of finite-dimensional manifolds on an open set `U` is sc-smooth on `U`**
between their M-polyfolds. -/
theorem t4n_isScSmoothOn_of_contMDiffOn {f : M → M'} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F') ∞ f U) :
    (manifoldMPolyfold 𝓘(ℝ, F) M (Homeomorph.refl M)).IsScSmoothOn
      (manifoldMPolyfold 𝓘(ℝ, F') M' (Homeomorph.refl M')) f U := by
  refine MPolyfold.IsScSmoothOn.of_exists_charts hU hf.continuousOn fun x hx => ?_
  set e := chartAt F x
  set e' := chartAt F' (f x)
  set φ := manifoldChart 𝓘(ℝ, F) (Homeomorph.refl M) e
  set ψ := manifoldChart 𝓘(ℝ, F') (Homeomorph.refl M') e'
  set V : Set M := (U ∩ e.source) ∩ f ⁻¹' e'.source
  have hVo : IsOpen V :=
    (hf.continuousOn.mono inter_subset_left).isOpen_inter_preimage (hU.inter e.open_source)
      e'.open_source
  have hVφ : V ⊆ φ.source := fun y hy => hy.1.2
  refine ⟨φ, ψ, V, isChart_manifoldChart_chartAt _ x, isChart_manifoldChart_chartAt _ (f x),
    hVo, ⟨⟨hx, mem_chart_source F x⟩, mem_chart_source F' (f x)⟩,
    fun y hy => ⟨hy.1.1, hy.1.2⟩, fun y hy => hy.2, ?_⟩
  obtain ⟨W, hW, hWeq⟩ := φ.exists_isOpen_image_eq hVφ hVo
  have hS : IsOpen (φ '' V) := by
    rw [hWeq]
    exact (e.isOpen_extend_target (I := 𝓘(ℝ, F))).inter hW
  have hc := (contMDiffOn_iff.1 hf).2 x (f x)
  refine isScSmoothRetractMap_const_of_contDiffOn (V := F) (V' := F') hS (hc.mono ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨(extChartAt 𝓘(ℝ, F) x).map_source (by rw [extChartAt_source]; exact hy.1.2), ?_⟩
    change (extChartAt 𝓘(ℝ, F) x).symm (extChartAt 𝓘(ℝ, F) x y) ∈
      U ∩ f ⁻¹' (extChartAt 𝓘(ℝ, F') (f x)).source
    rw [(extChartAt 𝓘(ℝ, F) x).left_inv (by rw [extChartAt_source]; exact hy.1.2),
      extChartAt_source]
    exact ⟨hy.1.1, hy.2⟩
  · rintro _ ⟨y, hy, rfl⟩
    change ψ (f (φ.symm (φ y))) ∈ ψ.model.O
    rw [φ.symm_apply_apply (hVφ hy)]
    exact ψ.mapsTo_model _ hy.2

end Manifold

/-! ## 2. `a ↦ λ(a) ∈ Λ₀` -/

section Lam

open Classical in
/-- `a ↦ λ(a)` as a map into `Λ₀ = ℂ \ {0, 1}` (the point `2` where `λ(a) ∉ Λ₀`). -/
def t4nLamΛ (a : ℂ) : torus4ΛStd :=
  if h : t4γLam a ∈ torus4ΛStd then ⟨t4γLam a, h⟩
  else ⟨2, show (2 : ℂ) ≠ 0 ∧ (2 : ℂ) ≠ 1 by norm_num⟩

/-- The open set `{a : λ(a) ∈ Λ₀}`. -/
def t4nLamU : Set ℂ := t4γLam ⁻¹' (torus4ΛStd : Set ℂ)

lemma isOpen_t4nLamU : IsOpen t4nLamU :=
  torus4ΛStd.isOpen.preimage t4γLam_contDiff.continuous

lemma t4nLamΛ_val {a : ℂ} (ha : a ∈ t4nLamU) : (t4nLamΛ a : ℂ) = t4γLam a := by
  have ha' : t4γLam a ∈ torus4ΛStd := ha
  unfold t4nLamΛ
  rw [dif_pos ha']

lemma mem_t4nLamU {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : a ∈ t4nLamU := by
  change t4γLam a ∈ torus4ΛStd
  rw [t4γLam_eq ha0]
  exact t4gLam_mem ha0 ha

/-- **`a ↦ λ(a) ∈ Λ₀` is `C^∞` on `{a : λ(a) ∈ Λ₀}`.** -/
theorem t4nLamΛ_contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ t4nLamΛ t4nLamU := by
  intro a ha
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [← contMDiffWithinAt_univ, ← ContMDiffWithinAt.subtypeVal_comp_iff, contMDiffWithinAt_univ]
  refine (t4γLam_contDiff.contDiffAt (x := a)).contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_t4nLamU.mem_nhds ha] with b hb
  exact t4nLamΛ_val hb

end Lam

/-! ## 3. Sections of sums in `E₀` -/

section Eta

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  {A : SectionAtlas (E := E) sphere3 (fun _ => q)} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
  {hmono : StrictMono δ}

/-- The section of a sum is the sum of the sections. -/
lemma t4n_torusEta_add (x x' : (secSc A δ h0 hmono) 0) :
    torusEta (x + x') = torusEta x + torusEta x' :=
  eq_of_isRep rfl (fun _ => rfl) (torusEta_spec _).1
    ((torusEta_spec x).1.add (torusEta_spec x').1) (torusEta_spec _).2.1
    ((torusEta_spec x).2.1.add (torusEta_spec x').2.1)

/-- The section of `x + c`, `c` a constant. -/
lemma t4n_torusEta_add_cst (x : (secSc A δ h0 hmono) 0) (c : E) :
    torusEta (x + cstSc0 δ h0 hmono c) = fun y => torusEta x y + c := by
  rw [t4n_torusEta_add, torusEta_cst]
  rfl

/-- The section of `x - c`, `c` a constant. -/
lemma t4n_torusEta_sub_cst (x : (secSc A δ h0 hmono) 0) (c : E) :
    torusEta (x - cstSc0 δ h0 hmono c) = fun y => torusEta x y - c := by
  have e : x - cstSc0 δ h0 hmono c = x + cstSc0 δ h0 hmono (-c) := by
    rw [map_neg, sub_eq_add_neg]
  rw [e, t4n_torusEta_add_cst]
  funext y
  rw [sub_eq_add_neg]

end Eta

/-! ## 4. The family statements and the forward map -/

section Fwd

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L) (j : Fin N)

local notation "OQ" => t4gOQ L hsq (c j)
local notation "E₀" => secSc As δs h0s hmonos
set_option quotPrecheck false in
local notation "BL" => blocks (c j).A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
set_option quotPrecheck false in
local notation "SE" => secScN (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
  nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1
  (c j).hG

/-- **The family form of Theorem 2.55 for the pull-back to the glued sphere** (forward
direction): near every `a₀` with `0 < |a₀| < a₁` there are an open `B ∋ a₀` in
`{0 < |a| < a₁}` and a family `F(a)` of sc-operators from the blocks of the nodal atlas to
`E₀ = H^{3,δ₀}(S², E)`, in the class `IsScFam n` for every `n`, such that `F(a) v` has the
section `⊕_a η ∘ Ψ_a⁻¹ = nodeSec_G a η ∘ M_{c(a)}⁻¹` whenever `v` represents a continuous
section `η` with matching nodal values. -/
def T4nFwdFam : Prop :=
  ∀ a₀ : ℂ, a₀ ≠ 0 → ‖a₀‖ < saA1 (c j).hG → ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧
    (∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < saA1 (c j).hG) ∧ ∃ F : ℂ → ScOperator (BL) (E₀),
      (∀ n, IsScFam n ℂ (BL) (E₀) B F) ∧
      ∀ a ∈ B, ∀ (v : (BL) 0) (η : Section E twoSpheres), IsRep η v → Continuous η →
        IsMatchingSection twoSpheres η →
          torusEta (F a 0 v) = fun y => nodeSec_G Neck.stdCutoff a η (nodeSa_mobInv (nodeSa_c a) y)

/-- **The family form of Theorem 2.55 for a right inverse of the gluing** (inverse direction):
near every `a₀` with `0 < |a₀| < a₁` there are an open `B ∋ a₀` in `{0 < |a| < a₁}` and a family
`Γ(a)` of sc-operators from `E₀` to the blocks of the nodal atlas, in the class `IsScFam n` for
every `n`, such that `Γ(a) x` represents a continuous section `η` with matching nodal values
whose glued map is the section of `x`: `nodeSec_G a η ∘ M_{c(a)}⁻¹ = ξ_x`. -/
def T4nInvFam : Prop :=
  ∀ a₀ : ℂ, a₀ ≠ 0 → ‖a₀‖ < saA1 (c j).hG → ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧
    (∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < saA1 (c j).hG) ∧ ∃ Γ : ℂ → ScOperator (E₀) (BL),
      (∀ n, IsScFam n ℂ (E₀) (BL) B Γ) ∧
      ∀ a ∈ B, ∀ x : (E₀) 0, ∃ η : Section E twoSpheres, IsRep η (Γ a 0 x) ∧ Continuous η ∧
        IsMatchingSection twoSpheres η ∧
          (fun y => nodeSec_G Neck.stdCutoff a η (nodeSa_mobInv (nodeSa_c a) y)) = torusEta x

variable {L hsq As δs h0s hmonos c j}

/-- The section `η_p` of a point of `O_q` is continuous. -/
lemma t4n_saQEta_continuous (p : OQ) : Continuous (saQEta p) :=
  (nodeQ_isContSection_const _ _).1 (saQEta_spec p).1

/-- **The lift through the forward family**: over the parameters of `F`,
`ξ_p = F(a) v + φ_q(q)`. -/
theorem t4n_xi_eq {B : Set ℂ} (hB : ∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < saA1 (c j).hG)
    {F : ℂ → ScOperator (BL) (E₀)}
    (hrep : ∀ a ∈ B, ∀ (v : (BL) 0) (η : Section E twoSpheres), IsRep η v → Continuous η →
      IsMatchingSection twoSpheres η →
        torusEta (F a 0 v) = fun y => nodeSec_G Neck.stdCutoff a η (nodeSa_mobInv (nodeSa_c a) y))
    (p : OQ) (hp : p.1.1 ∈ B) :
    t4mXi L hsq As δs h0s hmonos c j p =
      F p.1.1 0 p.1.2.1 + cstSc0 δs h0s hmonos (nodeQ_c (c j).q) := by
  refine torusEta_injective ?_
  rw [t4mXi_eta p (hB _ hp).1, t4n_torusEta_add_cst,
    hrep _ hp _ _ (saQEta_spec p).2.2.1 (t4n_saQEta_continuous p) (saQEta_spec p).2.1]
  funext y
  rw [nodeSec_u, add_comm]

/-- `τ` on `a ≠ 0`. -/
lemma t4n_tau_of_ne (ξ : OQ → (E₀) 0) (p : ULift.{1} OQ) (hp : p.down.1.1 ≠ 0) :
    t4gTau L hsq As δs h0s hmonos c j ξ p =
      (t4nLamΛ p.down.1.1, ULift.up (QuotientAddGroup.mk (ξ p.down))) := by
  unfold t4gTau
  rw [dif_neg hp]
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [t4nLamΛ_val (mem_t4nLamU hp (saQCore_half p.down)), t4γLam_eq hp]

variable (J₀) in
set_option quotPrecheck false in
local notation "PQ" => saQPoly (c j).q (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
  nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1
  (c j).hG Neck.isCutoff_stdCutoff
local notation "TP" => torus4Poly torus4ΛStd L As δs h0s hmonos

/-- **The lift is sc-smooth over the parameters of the family**: `p ↦ ξ_p ∈ E₀` on
`{p ∈ O_q : a ∈ B}`, the restriction of `(a, v) ↦ F(a) v + φ_q(q)`. -/
theorem t4n_xi_isScSmoothOn {B : Set ℂ} (hBo : IsOpen B)
    (hB : ∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < saA1 (c j).hG) {F : ℂ → ScOperator (BL) (E₀)}
    (hF : ∀ n, IsScFam n ℂ (BL) (E₀) B F)
    (hrep : ∀ a ∈ B, ∀ (v : (BL) 0) (η : Section E twoSpheres), IsRep η v → Continuous η →
      IsMatchingSection twoSpheres η →
        torusEta (F a 0 v) = fun y => nodeSec_G Neck.stdCutoff a η (nodeSa_mobInv (nodeSa_c a) y)) :
    (PQ).IsScSmoothOn (torusEPoly As δs h0s hmonos)
      (fun p : ULift.{1} OQ => (ULift.up ⟨t4mXi L hsq As δs h0s hmonos c j p.down, trivial⟩ :
        TorusE As δs h0s hmonos))
      {p : ULift.{1} OQ | p.down.1.1 ∈ B} := by
  have hU : IsOpen {p : ULift.{1} OQ | p.down.1.1 ∈ B} :=
    hBo.preimage (continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown))
  have hd := sectionsDense_twoSpheres (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
    nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1
    (c j).hG
  have hFs : IsScSmooth (famDom (SE) B)
      (famMap fun a => (ScOperator.id (E₀)).comp ((F a).comp hd.inclOp)) := fun n =>
    ((hF n).sandwich (ScOperator.id (E₀)) hd.inclOp).isSck hBo
  have hcs := cstSc0_mem_smooth As δs h0s hmonos (nodeQ_c (c j).q)
  have hFt := (isScSmooth_add_const hcs (isScDomain_univ (E₀))).comp (isScDomain_famDom hBo)
    (isScDomain_univ _) hFs (mapsTo_univ _ _)
  refine saC_isScSmoothOn_retract _ _ _ _ hU (isScDomain_famDom hBo) hFt (fun x hx => hx)
    fun x hx => ?_
  change t4mXi L hsq As δs h0s hmonos c j x.down = F x.down.1.1 0 x.down.1.2.1 + _
  exact t4n_xi_eq hB hrep x.down hx

/-- **The forward map is sc-smooth over the parameters of the family**: `τ(p) = (λ(a), [ξ_p])`
on `{p ∈ O_q : a ∈ B}`. -/
theorem t4n_tau_isScSmoothOn {B : Set ℂ} (hBo : IsOpen B)
    (hB : ∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < saA1 (c j).hG) {F : ℂ → ScOperator (BL) (E₀)}
    (hF : ∀ n, IsScFam n ℂ (BL) (E₀) B F)
    (hrep : ∀ a ∈ B, ∀ (v : (BL) 0) (η : Section E twoSpheres), IsRep η v → Continuous η →
      IsMatchingSection twoSpheres η →
        torusEta (F a 0 v) = fun y => nodeSec_G Neck.stdCutoff a η (nodeSa_mobInv (nodeSa_c a) y)) :
    (PQ).IsScSmoothOn (TP) (t4gTau L hsq As δs h0s hmonos c j (t4mXi L hsq As δs h0s hmonos c j))
      {p : ULift.{1} OQ | p.down.1.1 ∈ B} := by
  have hU : IsOpen {p : ULift.{1} OQ | p.down.1.1 ∈ B} :=
    hBo.preimage (continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown))
  have h2' := MPolyfold.IsScSmoothOn.comp (t4r_isScSmoothMap_torusP L)
    (t4n_xi_isScSmoothOn (hsq := hsq) hBo hB hF hrep) (mapsTo_univ _ _)
  have h1 := MPolyfold.IsScSmoothOn.comp
    (t4n_isScSmoothOn_of_contMDiffOn isOpen_t4nLamU t4nLamΛ_contMDiffOn)
    ((t4γ_fst_isScSmoothMap (saQ_isScRetract (c j).q (torus4NodeJ J₀ hsq) (c j).hsm (c j).G
      nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
      nodeWeights_spec.1 (c j).hG Neck.isCutoff_stdCutoff) (saQCore0 _ _ _ _ _ _ _ _ _ _ _ _)).mono
      hU (subset_univ _))
    (fun p hp => mem_t4nLamU (hB _ hp).1 (saA1_half (c j).hG (hB _ hp).2))
  refine (MPolyfold.IsScSmoothOn.prodMk h1 h2').congr fun p hp => ?_
  rw [t4n_tau_of_ne _ p (hB _ hp).1]
  rfl

end Fwd

end GWMemoir
