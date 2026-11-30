import GWMemoir.GwIsoQIn
import GWMemoir.GwIsoMixLW
import GWMemoir.GwIsoQSc

/-!
# The reading `In` as an sc-operator

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the splicing
isomorphism, pp. 45–47), the scale of `H^{3,δ₀}_c` (p. 66) and Theorem 3.13 (pp. 69–70), at the
self-node of `sphereNode`, for the factorization `w(b, ·) = Out' ∘ Sh_{p(b)} ∘ In` of the
transition on every level.

The reading of `GWMemoir.GwIsoQIn` is placed on every level.  For `v` on level `m` of
`SE = H^{3+m,δ_m}_c` the section `η_v` is locally `H^{3+m}` off `±e₂` (`gwIsoMixL_eta_lvl`), so
the reading `Ĥ_v(ζ) = η_v(χ⁻¹(e^{-2πζ}))` is locally `H^{3+m}` on the strip, and the cut-off
coordinates `ρ_{S₁}(s) · e_k*(Ĥ_v(s + it))`, `1`-periodic in `t` and supported in
`|s| ≤ S₁ + 1`, lie in `H^{3+m,d}(ℝ × S¹)` for every weight `d ≥ 0` (`gwIsoIL_good_per`).  The
target is the scale `Zs δ' 3`, `(Zs δ' 3)_m = H^{3+m,δ'_m}(ℝ × S¹)`, for any strictly
increasing weights `δ'_m ≥ 0`: the scale of the shear family `gwIsoQ_ShSc`.

* `gwIsoQ_InF_exists_lvl`: the coordinates of the reading of a section locally `H^k` off `±e₂`
  lie in `H^{k,d}`.
* `gwIsoQ_InLvl`: the `k`-th coordinate of the reading on level `m`, a bounded operator
  `SE_m → H^{3+m,d}` (closed graph, `gwIsoQ_clmOfAe`).
* **`gwIsoQ_InSc`**: the `k`-th coordinate of the reading as an sc-operator `SE → Zs δ' 3`;
  `gwIsoQ_InSc_ae` (its values), `gwIsoQ_InSc_zero` (on level `0` it is `gwIsoQ_In`),
  `gwIsoQ_InSc_toBase`.
* **`gwIsoQ_ShScIn_isScFam`**, **`gwIsoQ_ShScIn_scSmooth`**: `b ↦ L ∘ Sh_{p(b)} ∘ In_k` is in
  `IsScFam n` on `W` for every sc-operator `L` out of `Zs δ' 3`, and `(b, v) ↦ L(Sh_{p(b)}(In_k v))`
  is sc-smooth on `W ⊕ SE`.
* `gwIsoQ_InSc_witness`: the hypotheses are satisfiable.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (δ_nonneg Zs famMap famDom IsScFam)

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The coordinates of the reading at order `k` -/

section Order

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "nE" => Module.finrank ℝ E

/-- **The coordinates of the reading of a section locally `H^k` off `±e₂` lie in
`H^{k,d}(ℝ × S¹)`**, for every `S₁` and every weight `d ≥ 0`. -/
theorem gwIsoQ_InF_exists_lvl (S₁ : ℝ) {k : ℕ} {η : S2 → E} (hη : GwIsoMixLSec k η)
    (i : Fin nE) {d : ℝ} (hd : 0 ≤ d) :
    ∃ u : H k hd, (valCLM k hd u : ℝ × ℝ → ℝ) =ᵐ[cyl] gwIsoQ_InF S₁ η i := by
  have hper : ∀ s t (n : ℤ), gwIsoQ_InF S₁ η i (s, t + n) = gwIsoQ_InF S₁ η i (s, t) := by
    intro s t n
    change gwIsoQ_rho S₁ s * crd i (gwIsoQ_Hhat η ⟨s, t + n⟩) =
      gwIsoQ_rho S₁ s * crd i (gwIsoQ_Hhat η ⟨s, t⟩)
    rw [gwIsoQ_Hhat_mk, gwIsoQ_Hhat_mk, expPolar_add_int]
  have hF0 : ∀ x : ℝ × ℝ, x.1 ∉ Icc (-(S₁ + 1)) (S₁ + 1) → gwIsoQ_InF S₁ η i x = 0 :=
    fun x hx => by rw [gwIsoQ_InF, gwIsoQ_rho_zero_of_notMem hx, zero_mul]
  have hF : ∀ z, SobInvAt saGL k (gwIsoQ_InF S₁ η i) z := fun z => by
    have hc : SobInvAt saGL k (fun q : ℝ × ℝ => gwIsoQ_Hhat η ⟨q.1, q.2⟩) z := by
      have := gwIsoIR_sobInvAt_expPolar (g := fun w => η (nodeU_chart.symm w))
        (gwIsoMixL_chi hη (expPolar_ne_zero z))
      refine this.congr (Eventually.of_forall fun q => ?_)
      simp only [comp_apply]
      rw [gwIsoQ_Hhat_mk]
    exact (gwIsoIR_sobInvAt_clm hc (crdL i)).smul
      (h := fun p : ℝ × ℝ => gwIsoQ_rho S₁ p.1)
      (Eventually.of_forall fun _ => ((gwIsoQ_rho_contDiff S₁).comp contDiff_fst).contDiffAt)
  exact gwIsoIL_good_per hper hF0 hF hd

end Order

/-! ## 2. The reading on level `m` -/

section Lvl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A)

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "nE" => Module.finrank ℝ E

lemma gwIsoQ_InSc_val_eq {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (u : H k hd) : H.val u = valCLM k hd u :=
  rfl

include hS in
/-- **On level `m` the coordinates of the reading lie in `H^{3+m,d}`.** -/
theorem gwIsoQ_InL_exists (S₁ : ℝ) (i : Fin nE) (m : ℕ) {d : ℝ} (hd : 0 ≤ d) (v : SE m) :
    ∃ u : H (3 + m) hd, (valCLM (3 + m) hd u : ℝ × ℝ → ℝ) =ᵐ[cyl]
      gwIsoQ_InF S₁ (gwIsoU_eta hD ((SE).toBase m v)) i :=
  gwIsoQ_InF_exists_lvl S₁ (gwIsoMixL_eta_lvl hD hS ⟨v, rfl⟩) i hd

/-- The chosen element of `H^{3+m,d}`. -/
def gwIsoQ_InLU (S₁ : ℝ) (i : Fin nE) (m : ℕ) {d : ℝ} (hd : 0 ≤ d) (v : SE m) :
    H (3 + m) hd :=
  (gwIsoQ_InL_exists hD hS S₁ i m hd v).choose

lemma gwIsoQ_InLU_ae (S₁ : ℝ) (i : Fin nE) (m : ℕ) {d : ℝ} (hd : 0 ≤ d) (v : SE m) :
    (valCLM (3 + m) hd (gwIsoQ_InLU hD hS S₁ i m hd v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      gwIsoQ_InF S₁ (gwIsoU_eta hD ((SE).toBase m v)) i :=
  (gwIsoQ_InL_exists hD hS S₁ i m hd v).choose_spec

/-- **Uniqueness** on level `m`. -/
lemma gwIsoQ_InLU_eq_of_ae (S₁ : ℝ) (i : Fin nE) (m : ℕ) {d : ℝ} (hd : 0 ≤ d) (v : SE m)
    {u : H (3 + m) hd}
    (hu : (valCLM (3 + m) hd u : ℝ × ℝ → ℝ) =ᵐ[cyl]
      gwIsoQ_InF S₁ (gwIsoU_eta hD ((SE).toBase m v)) i) :
    gwIsoQ_InLU hD hS S₁ i m hd v = u :=
  valCLM_injective (Lp.ext ((gwIsoQ_InLU_ae hD hS S₁ i m hd v).trans hu.symm))

/-- The `k`-th coordinate of the reading on level `m`, as a linear map. -/
def gwIsoQ_InLLin (S₁ : ℝ) (i : Fin nE) (m : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    SE m →ₗ[ℝ] H (3 + m) hd where
  toFun := gwIsoQ_InLU hD hS S₁ i m hd
  map_add' v v' := by
    refine gwIsoQ_InLU_eq_of_ae hD hS S₁ i m hd _ ((val_add_ae _ _).trans ?_)
    filter_upwards [gwIsoQ_InLU_ae hD hS S₁ i m hd v, gwIsoQ_InLU_ae hD hS S₁ i m hd v']
      with p h2 h3
    rw [gwIsoQ_InSc_val_eq, gwIsoQ_InSc_val_eq, h2, h3, map_add, gwIsoIC_eta_add hD]
    exact (gwIsoQ_InF_add S₁ _ _ i p).symm
  map_smul' c v := by
    refine gwIsoQ_InLU_eq_of_ae hD hS S₁ i m hd _ ((val_smul_ae _ _).trans ?_)
    filter_upwards [gwIsoQ_InLU_ae hD hS S₁ i m hd v] with p h2
    rw [gwIsoQ_InSc_val_eq, h2, RingHom.id_apply, map_smul, gwIsoIC_eta_smul hD c]
    exact (gwIsoQ_InF_smul S₁ c _ i p).symm

/-- **The `k`-th coordinate of the reading on level `m`**, a bounded operator
`SE_m → H^{3+m,d}` (closed graph through the point values `v ↦ η_v(y)` on level `0`). -/
def gwIsoQ_InLvl (S₁ : ℝ) (i : Fin nE) (m : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    SE m →L[ℝ] H (3 + m) hd :=
  gwIsoQ_clmOfAe (gwIsoQ_InLLin hD hS S₁ i m hd)
    (fun v => gwIsoQ_InF S₁ (gwIsoU_eta hD ((SE).toBase m v)) i)
    (fun v => gwIsoQ_InLU_ae hD hS S₁ i m hd v)
    (fun p => (gwIsoQ_InF_continuous hD S₁ i p).comp ((SE).toBase m).continuous)

lemma gwIsoQ_InLvl_ae (S₁ : ℝ) (i : Fin nE) (m : ℕ) {d : ℝ} (hd : 0 ≤ d) (v : SE m) :
    (valCLM (3 + m) hd (gwIsoQ_InLvl hD hS S₁ i m hd v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      gwIsoQ_InF S₁ (gwIsoU_eta hD ((SE).toBase m v)) i :=
  gwIsoQ_InLU_ae hD hS S₁ i m hd v

end Lvl

/-! ## 3. The reading as an sc-operator -/

section Sc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A)
  (δ' : ℕ → ℝ) (h0' : 0 ≤ δ' 0) (hmono' : StrictMono δ')

local notation "SE" => sectionSc A δ h0 hmono hD
local notation "nE" => Module.finrank ℝ E

/-- **The `k`-th coordinate of the reading as an sc-operator** `In_k : SE → Zs δ' 3`: on level
`m` it is `v ↦ ρ_{S₁} · e_k*(Ĥ_v)` from `H^{3+m,δ_m}_c` into `H^{3+m,δ'_m}(ℝ × S¹)`. -/
def gwIsoQ_InSc (S₁ : ℝ) (i : Fin nE) : ScOperator (SE) (Zs δ' h0' hmono' 3) where
  lvl m := gwIsoQ_InLvl hD hS S₁ i m (δ_nonneg δ' h0' hmono' m)
  incl_comm m x := by
    apply valCLM_injective
    refine Lp.ext ?_
    have h1 := gwIsoQ_InLvl_ae hD hS S₁ i (m + 1) (δ_nonneg δ' h0' hmono' (m + 1)) x
    have h2 := gwIsoQ_InLvl_ae hD hS S₁ i m (δ_nonneg δ' h0' hmono' m) ((SE).incl m x)
    rw [ScScale.toBase_succ] at h1
    exact h1.trans h2.symm

lemma gwIsoQ_InSc_apply (S₁ : ℝ) (i : Fin nE) (m : ℕ) (v : SE m) :
    gwIsoQ_InSc hD hS δ' h0' hmono' S₁ i m v =
      gwIsoQ_InLvl hD hS S₁ i m (δ_nonneg δ' h0' hmono' m) v := rfl

/-- **The values of `In_k` on level `m`**: almost everywhere they are the cut-off coordinates
of the reading of `η_v`. -/
theorem gwIsoQ_InSc_ae (S₁ : ℝ) (i : Fin nE) (m : ℕ) (v : SE m) :
    (valCLM (3 + m) (δ_nonneg δ' h0' hmono' m) (gwIsoQ_InSc hD hS δ' h0' hmono' S₁ i m v) :
        ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => gwIsoQ_rho S₁ p.1 * crd i (gwIsoQ_Hhat (gwIsoU_eta hD ((SE).toBase m v))
        ⟨p.1, p.2⟩) :=
  gwIsoQ_InLvl_ae hD hS S₁ i m _ v

/-- **On level `0`, `In_k` is the `k`-th coordinate of `gwIsoQ_In`** at the weight `δ'_0`. -/
theorem gwIsoQ_InSc_zero (S₁ : ℝ) (i : Fin nE) (v : SE 0) :
    gwIsoQ_InSc hD hS δ' h0' hmono' S₁ i 0 v =
      gwIsoQ_In hD hS S₁ (δ_nonneg δ' h0' hmono' 0) v i :=
  (gwIsoQ_InU_eq_of_ae hD hS S₁ (δ_nonneg δ' h0' hmono' 0) v i
    (gwIsoQ_InSc_ae hD hS δ' h0' hmono' S₁ i 0 v)).symm

/-- On level `0` as operators. -/
theorem gwIsoQ_InSc_zero_clm (S₁ : ℝ) (i : Fin nE) :
    gwIsoQ_InSc hD hS δ' h0' hmono' S₁ i 0 =
      gwIsoQ_InK hD hS S₁ (δ_nonneg δ' h0' hmono' 0) i :=
  ContinuousLinearMap.ext fun v => gwIsoQ_InSc_zero hD hS δ' h0' hmono' S₁ i v

/-- **Compatibility with the inclusions into level `0`**. -/
theorem gwIsoQ_InSc_toBase (S₁ : ℝ) (i : Fin nE) (m : ℕ) (v : SE m) :
    (Zs δ' h0' hmono' 3).toBase m (gwIsoQ_InSc hD hS δ' h0' hmono' S₁ i m v) =
      gwIsoQ_In hD hS S₁ (δ_nonneg δ' h0' hmono' 0) ((SE).toBase m v) i :=
  ((gwIsoQ_InSc hD hS δ' h0' hmono' S₁ i).toBase_comm m v).trans
    (gwIsoQ_InSc_zero hD hS δ' h0' hmono' S₁ i _)

/-! ## 4. The reading followed by the shear family -/

/-- **`b ↦ L ∘ Sh_{p(b)} ∘ In_k` is in the class `IsScFam n` on `W`**, for every sc-operator `L`
out of `Zs δ' 3` and every `n` (`IsScFam.sandwich`). -/
theorem gwIsoQ_ShScIn_isScFam {L₀ : ℝ} (ϑ₀ S : ℝ) {β ρ : ℝ → ℝ} (hL₀ : 0 < L₀)
    (hβ : ContDiff ℝ ∞ β) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (a₀ : ℂ)
    (S₁ : ℝ) (i : Fin nE) {Y : ScBanach} (L : ScOperator (Zs δ' h0' hmono' 3) Y) (n : ℕ) :
    IsScFam n ℂ (SE) Y (gwIsoPa_W a₀) (fun b => L.comp
      ((gwIsoQ_ShSc δ' h0' hmono' L₀ ϑ₀ S β ρ (gwIsoQ_pb a₀ b)).comp
        (gwIsoQ_InSc hD hS δ' h0' hmono' S₁ i))) :=
  (gwIsoQ_ShScB_isScFam δ' h0' hmono' ϑ₀ S hL₀ hβ hρ hρc a₀ n).sandwich L
    (gwIsoQ_InSc hD hS δ' h0' hmono' S₁ i)

/-- **`(b, v) ↦ L(Sh_{p(b)}(In_k v))` is sc-smooth on `W ⊕ SE`.** -/
theorem gwIsoQ_ShScIn_scSmooth {L₀ : ℝ} (ϑ₀ S : ℝ) {β ρ : ℝ → ℝ} (hL₀ : 0 < L₀)
    (hβ : ContDiff ℝ ∞ β) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (a₀ : ℂ)
    (S₁ : ℝ) (i : Fin nE) {Y : ScBanach} (L : ScOperator (Zs δ' h0' hmono' 3) Y) :
    IsScSmooth (famDom (SE) (gwIsoPa_W a₀)) (famMap fun b => L.comp
      ((gwIsoQ_ShSc δ' h0' hmono' L₀ ϑ₀ S β ρ (gwIsoQ_pb a₀ b)).comp
        (gwIsoQ_InSc hD hS δ' h0' hmono' S₁ i))) := fun n =>
  (gwIsoQ_ShScIn_isScFam hD hS δ' h0' hmono' ϑ₀ S hL₀ hβ hρ hρc a₀ S₁ i L n).isSck
    (gwIsoPa_isOpen_W a₀)

end Sc

/-! ## 5. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **All hypotheses are satisfiable**: for the atlas of `gwIsoMix_witness`, the weights
`δ = δ' = nodeWeights`, every `S₁`, every coordinate `k` and every `a₀ ≠ 0` with `|a₀| < 1/2`,
the sc-operator `In_k` has the reading as its values on every level, agrees with `gwIsoQ_In` on
level `0`, and `(b, v) ↦ Sh_{p(b)}(In_k v)` is sc-smooth on `W ⊕ H^{3+m,δ_m}_c`, with `a₀ ∈ W`. -/
theorem gwIsoQ_InSc_witness {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E)))
      (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1)
      (hS : gwIso2_IsStd A),
      a₀ ∈ gwIsoPa_W a₀ ∧
      ∀ (S₁ : ℝ) (i : Fin (Module.finrank ℝ E)),
        (∀ (m : ℕ) (v : sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD m),
          (valCLM (3 + m) (δ_nonneg nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 m)
            (gwIsoQ_InSc hD hS nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 S₁ i m v) :
              ℝ × ℝ → ℝ) =ᵐ[cyl]
            fun p => gwIsoQ_rho S₁ p.1 * crd i (gwIsoQ_Hhat (gwIsoU_eta hD
              ((sectionSc A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD).toBase
                m v)) ⟨p.1, p.2⟩)) ∧
        (∀ v, gwIsoQ_InSc hD hS nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 S₁ i 0 v =
          gwIsoQ_In hD hS S₁ (δ_nonneg nodeWeights nodeWeights_spec.1.le
            nodeWeights_spec.2.1 0) v i) ∧
        IsScSmooth (famDom (sectionSc A nodeWeights nodeWeights_spec.1.le
            nodeWeights_spec.2.1 hD) (gwIsoPa_W a₀))
          (famMap fun b => (ScOperator.id _).comp
            ((gwIsoQ_ShSc nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
              (gwIsoQ_pb a₀ a₀).1 (gwIsoQ_pb a₀ a₀).2 (glLength a₀ / 2 + 4) stdCutoff
              (gwIsoQ_satD 0) (gwIsoQ_pb a₀ b)).comp
              (gwIsoQ_InSc hD hS nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
                S₁ i))) := by
  obtain ⟨A, -, -, hD, hS, -⟩ := gwIsoMix_witness (E := E)
  refine ⟨A, hD, hS, gwIsoPa_mem_W ha0 ha, fun S₁ i => ⟨fun m v => ?_, fun v => ?_, ?_⟩⟩
  · exact gwIsoQ_InSc_ae hD hS _ _ _ S₁ i m v
  · exact gwIsoQ_InSc_zero hD hS _ _ _ S₁ i v
  · exact gwIsoQ_ShScIn_scSmooth hD hS _ _ _ _ _ (gwIsoQ_pb_self_pos ha0 ha)
      isCutoff_stdCutoff.smooth (gwIsoQ_contDiff_satD 0) (gwIsoQ_hasCompactSupport_satD 0) a₀
      S₁ i (ScOperator.id _)

end Witness

end GWMemoir
