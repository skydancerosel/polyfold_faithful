import GWMemoir.Torus4ZI5
import GWMemoir.Torus4ZJ1

/-!
# Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})` from the local sheet formula with a sign at each point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z = Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)` and `τ = vol_Λ ⊗ b`; read through the 2021 book,
Definition 9.3.5 (p. 426), (9.21) (p. 441), Theorem 9.5.4 (p. 438) and Definition 15.4.2
(p. 702).

* `t4zj_integral_congr` (generic): the integral of an oriented regular perturbation depends only on
  `Λ` and `T̂`; so it is the same for all control pairs `(n, U)` of the trivial perturbation.
* `continuousOn_t4ziPhi`: `Φ(e, κ) = |(t4ziR κ, [ξ_e])|` is continuous on `E × B(−1, 1)`, where
  `t4ziR κ = κ`.
* **`T4zjSmLocalPt`**: the local sheet formula at the smooth constant maps, with a sign
  `σ(e₀, κ₀) = ±1` at each point `(e₀, κ₀) ∈ E × B̄(−1, ½)` (`T4zjSmLocPt`), for every control
  pair.
* `t4zj_pt_of_smLocal`: `T4zjSmLocalPt` is weaker than `T4ziSmLocal ε`.
* **`t4zj_smLocal`**: `T4zjSmLocalPt` gives `T4ziSmLocal ε` for one `ε = ±1`, for every control
  pair (`t4zj_smLoc_of_pt`; the sign does not depend on the control pair, as `T̂` does not).
* **`t4zj_integral`**: the value `hint` of `memoir_theorem_1_12_torus4_zm`.
* **`memoir_theorem_1_12_torus4_zj`**: Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})` with `hint`
  replaced by `T4zjSmLocalPt`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

universe u

/-! ## 1. The integral depends only on `Λ` and `T̂` -/

section Congr

variable {A : SEP.{u}} {f : A.Obj → A.W} {m : ℕ}

/-- **The integral `∫_{(Λ ∘ f, T̂)} ω` depends only on `Λ` and `T̂`** (Definition 9.5.6): the
auxiliary norm `N` and the controlling set `U` do not enter. -/
theorem t4zj_integral_congr {P P' : OrientedRegularPerturbation A f m} (hΛ : P.Λ = P'.Λ)
    (hT : P.T = P'.T) (w : A.baseEP.epFormsInfty (m + 1)) : P.integral w = P'.integral w := by
  obtain ⟨N, U, Λ, hr, T, hb, hc, ho, hl⟩ := P
  obtain ⟨N', U', Λ', hr', T', hb', hc', ho', hl'⟩ := P'
  change Λ = Λ' at hΛ
  change T = T' at hT
  subst hΛ hT
  rfl

end Congr

/-! ## 2. The concrete model -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)
  (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos (t4zFam L c₀ qs) j)
  (hT : T4zBTrans L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
    (t4fH322s hskew H0))
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

local notation "TF" => t4fTF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "LF" => t4fLF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "FbZ" => t4zbFb L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) hT
local notation "PZ" => t4zb_proposition_3_39 L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (t4fHL hskew H0) (t4fH322s hskew H0) hT
local notation "ιZ" => t4zbFibRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) hT k' δ'
local notation "hdZ" => t4zbFibRep_dbarInDom L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ'
local notation "cZ" => t4zbCover L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) hT
local notation "hZ" => t4zb_crProps L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs
local notation "OZ" => zsOr L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs
local notation "EvZ" => zsEvZ L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT

variable (hor : T4zcModelOrientable L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs)

local notation "bumpZ" => t4f_admitsBumpFunctions (hL := t4fHL hskew H0)
  (h322 := t4fH322s hskew H0) (hTF := TF) (hLF := LF) (h339 := PZ) (cZ)
local notation "bdZ" => t4f_boundary (hL := t4fHL hskew H0) (h322 := t4fH322s hskew H0)
  (hTF := TF) (hLF := LF) (h339 := PZ) (cZ)
local notation "CIZ" => zs_canonicalInput L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs
local notation "TRZ" => t4zm_isTransversal_zs L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs
local notation "ΦZ" => t4ziPhi L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor
local notation "ωZ" => t4ziω L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor

/-- `B(−1, 1) ⊆ Λ₀ = ℂ \ {0, 1}`. -/
lemma t4zj_mem_Λ_of_ball {κ : ℂ} (hκ : κ ∈ Metric.ball (-1 : ℂ) 1) : κ ∈ torus4ΛStd := by
  rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hκ
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · rw [h0, zero_add, norm_one] at hκ; exact lt_irrefl _ hκ
  · rw [h1] at hκ
    have : ‖(1 : ℂ) + 1‖ = 2 := by norm_num
    rw [this] at hκ; norm_num at hκ

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`Φ` is continuous on `E × B(−1, 1)`**: there `t4ziR κ = κ`, and `(e, κ) ↦ |(κ, [ξ_e])|` is
continuous on `E × Λ₀` (`continuous_t4ziObj`). -/
theorem continuousOn_t4ziPhi : ContinuousOn (ΦZ) (univ ×ˢ Metric.ball (-1 : ℂ) 1) := by
  let Ψ : E × torus4ΛStd → (OZ hor).a.S.A.X.orbitSupp
      (t4ziΘ L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor) := fun q =>
    ⟨(OZ hor).a.S.A.X.π (t4ziObj L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT q.2 q.1),
      _, t4zi_obj_mem_supp L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor _ _, rfl⟩
  have hΨ : Continuous Ψ := ((OZ hor).a.S.A.X.continuous_π.comp
    (continuous_t4ziObj L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT)).subtype_mk _
  have hR : ContinuousOn (fun p : E × ℂ => t4ziR p.2) (univ ×ˢ Metric.ball (-1 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuous_snd.comp continuous_subtype_val).subtype_mk
      (fun q : (univ ×ˢ Metric.ball (-1 : ℂ) 1 : Set (E × ℂ)) =>
        t4zj_mem_Λ_of_ball q.2.2)).congr fun q => ?_
    exact (t4ziR_of_mem (t4zj_mem_Λ_of_ball q.2.2)).symm
  exact ContinuousOn.congr (f := fun p => Ψ (p.1, t4ziR p.2))
    (hΨ.comp_continuousOn (continuousOn_fst.prodMk hR)) fun p _ => by t4zi_krfl

/-! ## 3. The local sheet formula with a sign at each point, and Memoir Theorem 1.12 -/

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The local sheet formula at the smooth constant maps of `Z_{0,4}(T^{2n})`, with a sign at
each point** (Definition 9.3.5, (9.21)): for every control pair, at every `Φ(e₀, κ₀)`,
`κ₀ ∈ B̄(−1, ½)`, the formula of `T4ziSmLocal` with some sign `σ(e₀, κ₀) = ±1` (`T4zjSmLocPt`).
At each point the sheet `(e, κ) ↦ (κ, [ξ_e])` is oriented by `T̂`, and `σ` is the sign of the
frame `(ξ_b, ∂κ)` against it. -/
def T4zjSmLocalPt [Fact L.Cocompact] {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E) : Prop :=
  ∀ {n U'}
    (hcc : (dbarSection (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)).1.ControlsCompactness n U'),
    T4zjSmLocPt (t4ziP L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hcc) (ωZ) hm₀
      (ΦZ)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- `T4zjSmLocalPt` is weaker than `T4ziSmLocal ε` for `ε = ±1` (take `σ = ε` everywhere). -/
theorem t4zj_pt_of_smLocal [Fact L.Cocompact] {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hsm : T4ziSmLocal L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hm₀ ε) :
    T4zjSmLocalPt L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hm₀ := by
  intro _ _ hcc e₀ κ₀ hκ₀
  refine ⟨ε, hε, ?_⟩
  t4zi_kexact hsm hcc e₀ κ₀ hκ₀

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`T4zjSmLocalPt` gives the local sheet formula with one sign** at one control pair
(`t4zj_smLoc_of_pt`). -/
theorem t4zj_smLoc [Fact L.Cocompact] {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E) {n U'}
    (hcc : (dbarSection (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)).1.ControlsCompactness n U')
    (hpt : T4zjSmLocPt (t4ziP L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hcc)
      (ωZ) hm₀ (ΦZ)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      T4ziSmLoc (t4ziP L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hcc) (ωZ) hm₀ ε
        (ΦZ) := by
  t4zi_kexact t4zj_smLoc_of_pt
    (t4ziP L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hcc) (ωZ) hm₀ (ΦZ)
    (t4ziPhi_measurable L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor)
    (continuousOn_t4ziPhi L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor) hpt

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- The integral over the trivial perturbation is the same for all control pairs
(`t4zj_integral_congr`: `Λ = Λ₀` and `T̂` is the canonical orientation of `(F, o)`). -/
theorem t4zj_integral_eq [Fact L.Cocompact] {n U' n₀ U₀}
    (hcc : (dbarSection (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)).1.ControlsCompactness n U')
    (hcc₀ : (dbarSection (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)).1.ControlsCompactness n₀ U₀) :
    (trivialPerturbation (bumpZ) (bdZ) hcc.1 hcc.2.1 hcc (OZ hor) (CIZ hor) (TRZ hor)).integral
        (ωZ) =
      (trivialPerturbation (bumpZ) (bdZ) hcc₀.1 hcc₀.2.1 hcc₀ (OZ hor) (CIZ hor) (TRZ hor)).integral
        (ωZ) := by
  t4zi_kexact t4zj_integral_congr
    (P := trivialPerturbation (bumpZ) (bdZ) hcc.1 hcc.2.1 hcc (OZ hor) (CIZ hor) (TRZ hor))
    (P' := trivialPerturbation (bumpZ) (bdZ) hcc₀.1 hcc₀.2.1 hcc₀ (OZ hor) (CIZ hor) (TRZ hor))
    ?_ ?_ (ωZ)
  · t4zi_krfl
  · t4zi_krfl

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`∫_{S(∂̄_J, Λ₀)} ev^*τ = ε · covol(Λ) · 1` for one `ε = ±1` and every control pair**, the
hypothesis `hint` of `memoir_theorem_1_12_torus4_zm`, from `T4zjSmLocalPt`: the sign of one
control pair (`t4zj_smLoc`, `t4zi_integral`) serves for all (`t4zj_integral_eq`). -/
theorem t4zj_integral [Fact L.Cocompact] {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (hpt : T4zjSmLocalPt L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hm₀) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ n U'
      (hcc : (dbarSection (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)).1.ControlsCompactness n U'),
      (trivialPerturbation (bumpZ) (bdZ) hcc.1 hcc.2.1 hcc (OZ hor) (CIZ hor) (TRZ hor)).integral
        (ωZ) = ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) := by
  by_cases h : ∃ n U',
    (dbarSection (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)).1.ControlsCompactness n U'
  · obtain ⟨n₀, U₀, hcc₀⟩ := h
    obtain ⟨ε, hε, hsm⟩ :=
      t4zj_smLoc L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hm₀ hcc₀ (hpt hcc₀)
    refine ⟨ε, hε, fun n U' hcc => ?_⟩
    rw [t4zj_integral_eq L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hcc hcc₀]
    t4zi_kexact t4zi_integral L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hm₀ ε hcc₀
      hsm
  · exact ⟨1, Or.inl rfl, fun n U' hcc => absurd ⟨n, U', hcc⟩ h⟩

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`T4zjSmLocalPt` gives `T4ziSmLocal ε` for one `ε = ±1`.** -/
theorem t4zj_smLocal [Fact L.Cocompact] {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (hpt : T4zjSmLocalPt L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hm₀) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      T4ziSmLocal L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hm₀ ε := by
  by_cases h : ∃ n U',
    (dbarSection (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)).1.ControlsCompactness n U'
  · obtain ⟨n₀, U₀, hcc₀⟩ := h
    obtain ⟨ε, hε, hsm⟩ :=
      t4zj_smLoc L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hm₀ hcc₀ (hpt hcc₀)
    refine ⟨ε, hε, ?_⟩
    intro _ _ _
    t4zi_kexact hsm
  · exact ⟨1, Or.inl rfl, fun {n U'} hcc => absurd ⟨n, U', hcc⟩ h⟩

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)`, `τ = vol_Λ ⊗ b`** (p. 9), with
the value of `∫_{S(∂̄_J, Λ₀)} ev^*τ` proved from the local sheet formula at the smooth constant
maps with a sign at each point (`T4zjSmLocalPt`, `t4zj_integral`).  Then bump functions and
`∂Z = ∅` hold, and every admissible perturbation inherited from the orientation gives
`∫_{S(∂̄_{J₀}, P)} ev^*τ = ε · covol(Λ)`, which is not `0`. -/
theorem memoir_theorem_1_12_torus4_zj [Fact L.Cocompact]
    (hcov : T4zcCover L J₀ hsq (t4zFam L c₀ qs))
    {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (hpt : T4zjSmLocalPt L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hm₀) :
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.boundary = ∅ ∧
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      T4fValue L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
        (t4fH322s hskew H0) (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ) (OZ hor) (EvZ)
        (ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1)) ∧
      ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) ≠ 0 := by
  t4zi_kexact memoir_theorem_1_12_torus4_zm L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs
    hcov hor hm₀ ?_
  t4zi_kexact t4zj_integral L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hm₀ hpt

end GWMemoir
