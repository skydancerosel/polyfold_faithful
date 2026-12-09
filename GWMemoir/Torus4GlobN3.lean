import GWMemoir.Torus4GlobN2

/-!
# The chart map of `12 | 34` into the smooth chart: the inverse from a family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.3 (Lemma 3.17,
pp. 72–74) with Theorem 2.55 (p. 56), for the family of `GWMemoir.Torus4Glob`.

Over the parameters of a right inverse `Γ(a)` of the gluing (`T4nInvFam`), the point of `O_q`
with gluing parameter `a` and lift `ξ` is `(a, π_a Γ(a)(ξ - φ_q(q)))`, `π_a` the splicing
projection on the blocks (`t4mPOp`).  This file proves the algebra of that inverse.

* `t4n_lam_localInv`: a `C^∞` local inverse `μ` of `λ` near every `a₀` with `0 < |a₀| < 1/2`
  (the inverse function theorem with `nodeProp24_q_fderiv_bijective`);
* `t4nPi`, **`t4nPi_isScFam`**: `a ↦ π_a ∘ Γ(a)` into `H^{3,δ₀}_c`, in the class `IsScFam n`
  for every `n`;
* **`t4n_pi_xi`**: `π_a Γ(a)(ξ_p - φ_q(q)) = v` for `p = (a, v)`;
* **`t4n_xi_pi`**: `ξ_p = x` for `p = (a, π_a Γ(a)(x - φ_q(q)))`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. A local inverse of `λ` -/

/-- **`λ` has a `C^∞` local inverse near every `a₀` with `0 < |a₀| < 1/2`**: open `S ∋ a₀` in
`{0 < |a| < 1/2}` and `T = λ(S)` with `μ : T → S` inverse to `λ`, `C^∞` on `T`. -/
theorem t4n_lam_localInv {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) :
    ∃ (S T : Set ℂ) (μ : ℂ → ℂ), IsOpen S ∧ IsOpen T ∧ a₀ ∈ S ∧
      (∀ a ∈ S, a ≠ 0 ∧ ‖a‖ < 1 / 2) ∧ MapsTo t4γLam S T ∧ MapsTo μ T S ∧
      (∀ a ∈ S, μ (t4γLam a) = a) ∧ (∀ κ ∈ T, t4γLam (μ κ) = κ) ∧ ContDiffOn ℝ ∞ μ T := by
  have hbij : ∀ {b : ℂ}, b ≠ 0 → ‖b‖ < 1 / 2 → Bijective (fderiv ℝ t4γLam b) :=
    fun hb0 hb => (nodeProp24_q_fderiv_bijective hb0 hb).2
  let e : ∀ {b : ℂ}, b ≠ 0 → ‖b‖ < 1 / 2 → ℂ ≃L[ℝ] ℂ := fun hb0 hb =>
    (LinearEquiv.ofBijective (fderiv ℝ t4γLam _ : ℂ →ₗ[ℝ] ℂ) (hbij hb0 hb)).toContinuousLinearEquiv
  have hcoe : ∀ {b : ℂ} (hb0 : b ≠ 0) (hb : ‖b‖ < 1 / 2),
      ((e hb0 hb : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) = fderiv ℝ t4γLam b := fun _ _ =>
    ContinuousLinearMap.ext fun _ => rfl
  have hs : ∀ b, HasStrictFDerivAt t4γLam (fderiv ℝ t4γLam b) b := fun b =>
    t4γLam_contDiff.contDiffAt.hasStrictFDerivAt (by simp)
  have hs0 : HasStrictFDerivAt t4γLam ((e ha0 ha : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) a₀ := by
    rw [hcoe ha0 ha]; exact hs a₀
  set D : Set ℂ := {b | b ≠ 0 ∧ ‖b‖ < 1 / 2}
  have hD : IsOpen D := isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  set h := (hs0.toOpenPartialHomeomorph t4γLam).restrOpen D hD
  have hh : (h : ℂ → ℂ) = t4γLam := rfl
  refine ⟨h.source, h.target, h.symm, h.open_source, h.open_target,
    ⟨hs0.mem_toOpenPartialHomeomorph_source, ha0, ha⟩, fun a ha' => ha'.2,
    fun a ha' => h.map_source ha', fun κ hκ => h.map_target hκ, fun a ha' => h.left_inv ha',
    fun κ hκ => h.right_inv hκ, fun κ hκ => ?_⟩
  have hb : h.symm κ ∈ D := (h.map_target hκ).2
  refine (h.contDiffAt_symm (f₀' := e hb.1 hb.2) hκ ?_ ?_).contDiffWithinAt
  · rw [hcoe hb.1 hb.2, hh]
    exact (hs _).hasFDerivAt
  · rw [hh]
    exact t4γLam_contDiff.contDiffAt

/-! ## 2. The inverse family `a ↦ π_a ∘ Γ(a)` -/

section Pi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {N : ℕ} {c : Fin N → T4gNode L} {j : Fin N}

local notation "OQ" => t4gOQ L hsq (c j)
local notation "E₀" => secSc As δs h0s hmonos
set_option quotPrecheck false in
local notation "BL" => blocks (c j).A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
set_option quotPrecheck false in
local notation "SE" => secScN (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
  nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1
  (c j).hG
set_option quotPrecheck false in
local notation "hd" => sectionsDense_twoSpheres (torus4NodeJ J₀ hsq) (c j).hsm (c j).G
  nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
  nodeWeights_spec.1 (c j).hG
set_option quotPrecheck false in
local notation "PO" => t4mPOp (A := (c j).A) nodeWeights nodeWeights_spec.1.le
  nodeWeights_spec.2.1 Neck.isCutoff_stdCutoff (c j).hG
set_option quotPrecheck false in
local notation "CST" => cstSc0 δs h0s hmonos (nodeQ_c (c j).q)

variable (As δs h0s hmonos c j) in
/-- **The representation property of a right inverse of the gluing** over `B`: `Γ(a) x`
represents a continuous matching section `η` with `⊕_a η ∘ M_{c(a)}⁻¹ = ξ_x`. -/
def T4nInvRep (B : Set ℂ) (Rf : ℂ → ScOperator (E₀) (BL)) : Prop :=
  ∀ a ∈ B, ∀ x : (E₀) 0, ∃ η : Section E twoSpheres, IsRep η (Rf a 0 x) ∧ Continuous η ∧
    IsMatchingSection twoSpheres η ∧
      (fun y => nodeSec_G Neck.stdCutoff a η (nodeSa_mobInv (nodeSa_c a) y)) = torusEta x

variable (J₀ hsq c j) in
/-- **`a ↦ π_a ∘ Γ(a)`** from `E₀` to `H^{3,δ₀}_c`. -/
def t4nPi (Rf : ℂ → ScOperator (E₀) (BL)) (a : ℂ) : ScOperator (E₀) (SE) :=
  famCodRestrict (hd) (fun a => (PO a).comp (Rf a)) a

/-- Over `B`, `π_a Γ(a) x` lies in `H^{3,δ₀}_c`. -/
lemma t4n_comp_mem {B : Set ℂ} {Rf : ℂ → ScOperator (E₀) (BL)} (hB : ∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < saA1 (c j).hG)
    (hrep : T4nInvRep As δs h0s hmonos c j B Rf) {a : ℂ} (ha : a ∈ B) (x : (E₀) 0) :
    (PO a).comp (Rf a) 0 x ∈ sectionSpace (c j).A nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 := by
  obtain ⟨η, hr, hc, hm, -⟩ := hrep a ha x
  exact (t4m_inv_lvl_core Neck.isCutoff_stdCutoff (hB a ha).1 (c j).hA (c j).h1 (c j).hG
    (hB a ha).2 0 (Rf a 0 x) η hr hc hm).1

/-- Over `B`, `π_a Γ(a) x` is the block of the spliced section of `⊕_a η`. -/
lemma t4n_pi_val {B : Set ℂ} {Rf : ℂ → ScOperator (E₀) (BL)} (hB : ∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < saA1 (c j).hG)
    (hrep : T4nInvRep As δs h0s hmonos c j B Rf) {a : ℂ} (ha : a ∈ B) (x : (E₀) 0) :
    (t4nPi J₀ hsq c j Rf a 0 x).1 = t4mP nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
      Neck.isCutoff_stdCutoff (c j).hG a 0 (Rf a 0 x) :=
  famCodRestrict_apply (hd) (T := fun a => (PO a).comp (Rf a)) (t4n_comp_mem hB hrep ha) 0 x

/-- **`a ↦ π_a ∘ Γ(a)` is in the class `IsScFam n` for every `n`.** -/
theorem t4nPi_isScFam {B : Set ℂ} {Rf : ℂ → ScOperator (E₀) (BL)} (hBo : IsOpen B) (hB : ∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < saA1 (c j).hG)
    (hΓ : ∀ n, IsScFam n ℂ (E₀) (BL) B Rf) (hrep : T4nInvRep As δs h0s hmonos c j B Rf)
    (n : ℕ) : IsScFam n ℂ (E₀) (SE) B (t4nPi J₀ hsq c j Rf) := by
  have hB2 : B ⊆ ballπ (ContinuousLinearMap.id ℝ ℂ) := fun a ha =>
    saA1_half (c j).hG (hB a ha).2
  exact IsScFam.codRestrict (hd) hBo (fun a ha x => t4n_comp_mem hB hrep ha x)
    (IsScFam.comp hBo ((t4mPOp_isScFam nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
      Neck.isCutoff_stdCutoff (c j).hG nodeWeights_spec.1 n).mono hB2) (hΓ n))

/-- The glued maps agree when they agree after `M_{c(a)}⁻¹`. -/
lemma t4n_G_eq_of_mobInv {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {η η' : Section E twoSpheres}
    (h : (fun y => nodeSec_G Neck.stdCutoff a η (nodeSa_mobInv (nodeSa_c a) y)) =
      fun y => nodeSec_G Neck.stdCutoff a η' (nodeSa_mobInv (nodeSa_c a) y)) :
    nodeSec_G Neck.stdCutoff a η = nodeSec_G Neck.stdCutoff a η' := by
  funext y
  have e := congrFun h (nodeSa_mob (nodeSa_c a) y)
  simpa only [nodeSa_mobInv_mob (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha)] using e

/-- **The inverse undoes the lift**: for `p = (a, v) ∈ O_q` over `B`,
`π_a Γ(a)(ξ_p - φ_q(q)) = v`. -/
theorem t4n_pi_xi {B : Set ℂ} {Rf : ℂ → ScOperator (E₀) (BL)}
    (hB : ∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < saA1 (c j).hG) (hrep : T4nInvRep As δs h0s hmonos c j B Rf)
    (p : OQ) (hp : p.1.1 ∈ B) :
    t4nPi J₀ hsq c j Rf p.1.1 0 (t4mXi L hsq As δs h0s hmonos c j p - CST) = p.1.2 := by
  obtain ⟨ha0, haA⟩ := hB _ hp
  have ha := saA1_half (c j).hG haA
  obtain ⟨η, hr, hc, hm, hG⟩ := hrep _ hp (t4mXi L hsq As δs h0s hmonos c j p - CST)
  have hx : torusEta (t4mXi L hsq As δs h0s hmonos c j p - CST) =
      fun y => nodeSec_G Neck.stdCutoff p.1.1 (saQEta p) (nodeSa_mobInv (nodeSa_c p.1.1) y) := by
    rw [t4n_torusEta_sub_cst, t4mXi_eta p ha0]
    funext y
    simp only [nodeSec_u, add_sub_cancel_left]
  have hGG := t4n_G_eq_of_mobInv ha0 ha (hG.trans hx)
  apply Subtype.ext
  rw [t4n_pi_val hB hrep hp, t4m5_inv_eq Neck.isCutoff_stdCutoff ha0 (c j).hA (c j).h1 (c j).hG
    haA hc hm hr]
  obtain ⟨-, hK, hc', hm', hr', hg'⟩ := t4mBlk_spec Neck.isCutoff_stdCutoff ha0 ha (c j).hA
    (c j).h1 _ (t4m5_G_hloc Neck.isCutoff_stdCutoff ha0 (c j).hA (ha := ha) hc hr)
  exact t4m_splice_inj Neck.isCutoff_stdCutoff ha0 ha (c j).hA (c j).h1 hK
    (saUCore_saK (saQToU p) ha0) hc' (t4n_saQEta_continuous p) hm' (saQEta_spec p).2.1 hr'
    (saQEta_spec p).2.2.1 (hg'.trans hGG)

/-- **The lift undoes the inverse**: for `p = (a, π_a Γ(a)(x - φ_q(q))) ∈ O_q` over `B`,
`ξ_p = x`. -/
theorem t4n_xi_pi {B : Set ℂ} {Rf : ℂ → ScOperator (E₀) (BL)}
    (hB : ∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < saA1 (c j).hG) (hrep : T4nInvRep As δs h0s hmonos c j B Rf)
    {a : ℂ} (ha : a ∈ B) (x : (E₀) 0) (p : OQ)
    (hp : p.1 = (a, t4nPi J₀ hsq c j Rf a 0 (x - CST))) :
    t4mXi L hsq As δs h0s hmonos c j p = x := by
  obtain ⟨ha0, haA⟩ := hB _ ha
  have ha2 := saA1_half (c j).hG haA
  obtain ⟨η, hr, hc, hm, hG⟩ := hrep _ ha (x - CST)
  obtain ⟨-, -, hc', -, hr', hg'⟩ := t4mBlk_spec Neck.isCutoff_stdCutoff ha0 ha2 (c j).hA
    (c j).h1 _ (t4m5_G_hloc Neck.isCutoff_stdCutoff ha0 (c j).hA (ha := ha2) hc hr)
  rcases p with ⟨⟨a', v⟩, hpm⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  have hv : (t4nPi J₀ hsq c j Rf a' 0 (x - CST)).1 = t4mBlk nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 Neck.isCutoff_stdCutoff ha0 ha2
      (t4m5_G_hloc Neck.isCutoff_stdCutoff ha0 (c j).hA (ha := ha2) hc hr) (c j).hA (c j).h1 := by
    rw [t4n_pi_val hB hrep ha, t4m5_inv_eq Neck.isCutoff_stdCutoff ha0 (c j).hA (c j).h1 (c j).hG
      haA hc hm hr]
  have hη : saQEta (⟨(a', t4nPi J₀ hsq c j Rf a' 0 (x - CST)), hpm⟩ : OQ) =
      t4mEta Neck.stdCutoff a' (nodeSec_G Neck.stdCutoff a' η) :=
    t4z_eq_of_isRep (t4n_saQEta_continuous _) hc' (saQEta_spec _).2.2.1 (hv ▸ hr')
  refine torusEta_injective ?_
  have e : x = (x - CST) + CST := (sub_add_cancel x CST).symm
  conv_rhs => rw [e]
  rw [t4mXi_eta _ ha0, t4n_torusEta_add_cst, ← hG]
  funext y
  simp only [nodeSec_u]
  rw [hη, hg', add_comm]

end Pi

end GWMemoir