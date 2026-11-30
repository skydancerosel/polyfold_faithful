import GWMemoir.SaSpliceOps
import GWMemoir.Splicing249

/-!
# Theorem 2.49 on all of `H^{3,δ₀}_c`: the splicing and its core

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.2 (splicings, p. 31),
§2.4 (Theorem 2.49, p. 50) and §3.1 (the space `H^{3,δ₀}_c(S, u*TQ)`, p. 66), at the constant map
`u ≡ q` from two spheres joined at a node (`twoSpheres`).

The memoir applies `π_a` to the pair `(h⁺, h⁻)` of a section on the two half-cylinders at the
node and keeps the section on the core.  On the tuples of `H^{3,δ₀}_c` (`secScN`), with the
node pair `P_k` and the reinsertion `L_k` of `GWMemoir.SaSpliceOps`,

  `π_a v = v + ∑_k L_k (π_a(P_k v) - P_k v)`   (`saProj`).

The change `π_a(P_k v) - P_k v` has the constant part `c'` (the plateau) and is carried by
`s ≥ R/2 - 1` otherwise; `L_k` reinserts it as the constant `c'` at the nodal point, carried by
`s ≥ σ` in the necks.  `L_k` changes the node pair only on `s ≤ σ + 1` (resp. `s ≥ -σ - 1`),
where the anti-gluing `⊖_a` does not look for `R/2 ≥ σ + 3` (`saAnti_saIns`).  So:

* `saAnti_saProj`: `⊖_a(P_k(π_a v)) = 0` for every `k`;
* `saProj_of_anti`: `π_a v = v` when `⊖_a(P_k v) = 0` for every `k`;
* `saProj_idem`: `π_a ∘ π_a = π_a`;
* `saProj_eq_self_iff`: `π_a v = v` exactly when `v` lies in the splicing core over `a`
  (`SaK`, `GWMemoir.SaSecLem317`);
* `saProj_sub`: `π_a v - v` is a combination of the plateau tuples plus a far tuple, i.e. `π_a`
  changes a section only on the far part `s ≥ σ` of the necks;
* **`memoir_theorem_2_49_sec`**: `S = (π, H^{3,δ₀}_c, {|a| < a₁})` is an sc-smooth splicing
  (Memoir p. 31; the sc-smoothness from `memoir_theorem_2_49_two` by the chain rule), its core
  is an sc-smooth retract, and its points over `a ≠ 0` are the `v` with `⊖_a(P_k v) = 0`;
* `memoir_theorem_2_49_sec_uncond`: for every `J`, `q`, the weights `δ_m = π - 1/(m+2)` and the
  standard cut-off there are an atlas and gluing data on which all of this holds, with
  parameters `0 < |a| < a₁`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (βa F3 F4 IsCutoff shH reflH mulHL Van van_shH van_reflH van_mulHL glLength glTwist
  stdCutoff isCutoff_stdCutoff)

/-! ## 1. The anti-gluing does not see the reinsertion -/

section Anti

lemma mult_reinsCutNeg (σ : ℝ) (m : ℕ) : Mult m fun s => reinsCut σ (-s) :=
  Neck.mult_of_deriv (χ := fun s => reinsCut σ (-s))
    ((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_neg.sub contDiff_const))
    (fun s => Neck.st_abs_le _)
    (Neck.hasCompactSupport_deriv_of_locConst (a := -σ - 1) (b := -σ) fun s hs => by
      simp only [mem_Icc, not_and_or, not_le] at hs
      rcases hs with hs | hs
      · have h1 : 1 < -s - σ := by linarith
        filter_upwards [((continuous_neg.sub continuous_const).tendsto s).eventually
          (Neck.st_ev_one h1)] with y hy
        change Real.smoothTransition (-y - σ) = 1 at hy
        simp only [reinsCut]
        rw [hy, Real.smoothTransition.one_of_one_le h1.le]
      · have h1 : -s - σ < 0 := by linarith
        filter_upwards [((continuous_neg.sub continuous_const).tendsto s).eventually
          (Neck.st_ev_zero h1)] with y hy
        change Real.smoothTransition (-y - σ) = 0 at hy
        simp only [reinsCut]
        rw [hy, Real.smoothTransition.zero_of_nonpos h1.le]) m

variable {m : ℕ} {d : ℝ} {hd : 0 ≤ d}

lemma van_mulHL_sub_self {χ : ℝ → ℝ} (hχ : Mult m χ) {J : Set ℝ} (hJ : ∀ s ∈ J, χ s = 1)
    (u : H m hd) : Van J (valCLM m hd (mulHL χ hχ u - u)) := by
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (valCLM m hd (mulHL χ hχ u)) (valCLM m hd u),
    Neck.val_mulHL χ hχ u] with x h1 h2 hx
  rw [h1, Pi.sub_apply, h2, hJ _ hx, one_mul, sub_self]

lemma van_saEP {σ : ℝ} (hσ : 0 ≤ σ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (n : ℕ) :
    Van (Ioi (σ + 1)) (valCLM _ _ (saEP δ h0 hmono hσ n)) :=
  Neck.van_of_ae (val_toH (m := 3 + n) (hδ := Neck.δ_nonneg δ h0 hmono n) (isTest_saEPsi hσ))
    fun _ hx =>
    saEPsi_zero hσ fun h => absurd h.2 (not_lt.2 (le_of_lt (mem_Ioi.1 hx)))

end Anti

section AntiPair

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ) {σ : ℝ}

local notation "H0" => H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)

/-- `[r⁺]_{R/2}` does not see `r⁺` on `s ≤ σ + 1` when `R/2 ≥ σ + 2`. -/
lemma saTP_eq (hR : σ + 2 ≤ R / 2) {a u : H0} (h : Van (Ioi (σ + 1)) (valCLM _ _ (a - u))) :
    Neck.TP δ h0 hmono hR2 0 (Neck.qPo 3 δ h0 hmono 0 a) =
      Neck.TP δ h0 hmono hR2 0 (Neck.qPo 3 δ h0 hmono 0 u) := by
  have e := map_sub (Neck.TP δ h0 hmono hR2 0) (Neck.qPo 3 δ h0 hmono 0 a)
    (Neck.qPo 3 δ h0 hmono 0 u)
  have e2 := map_sub (Neck.qPo 3 δ h0 hmono 0) a u
  have h3 : Neck.TP δ h0 hmono hR2 0 (Neck.qPo 3 δ h0 hmono 0 (a - u)) = 0 := by
    change (1 / 2 : ℝ) • Neck.trH (Neck.hm3 0) (R / 2) (a - u) = 0
    rw [Neck.trH_eq_zero_of_vanish (Neck.hm3 0) (R / 2) (mult_reinsCut (σ + 1) (3 + 0))
      (fun s hs => reinsCut_zero (not_lt.1 hs)) (reinsCut_one (by linarith)) h, smul_zero]
  exact sub_eq_zero.1 (e.symm.trans ((congrArg _ e2.symm).trans h3))

/-- `(β_a - 1) r⁺` does not see `r⁺` on `s ≤ σ + 1` when `R/2 ≥ σ + 2`. -/
lemma saBP_eq (hR : σ + 2 ≤ R / 2) {a u : H0} (h : Van (Ioi (σ + 1)) (valCLM _ _ (a - u))) :
    Neck.BP δ h0 hmono hβ hR2 0 (Neck.qPo 3 δ h0 hmono 0 a) =
      Neck.BP δ h0 hmono hβ hR2 0 (Neck.qPo 3 δ h0 hmono 0 u) := by
  have e := map_sub (Neck.BP δ h0 hmono hβ hR2 0) (Neck.qPo 3 δ h0 hmono 0 a)
    (Neck.qPo 3 δ h0 hmono 0 u)
  have e2 := map_sub (Neck.qPo 3 δ h0 hmono 0) a u
  have h3 : Neck.BP δ h0 hmono hβ hR2 0 (Neck.qPo 3 δ h0 hmono 0 (a - u)) = 0 := by
    change mulHL _ (Neck.m5 hβ R (3 + 0)) (a - u) = 0
    exact Neck.eq_zero_of_van_univ (van_mulHL h _ fun s _ hs => by
      simp only [mem_Ioi, not_lt] at hs
      rw [Neck.βa_one hβ (by linarith), sub_self])
  exact sub_eq_zero.1 (e.symm.trans ((congrArg _ e2.symm).trans h3))

/-- `[r⁻]_{-R/2}` does not see `r⁻` on `s ≥ -σ - 1` when `R/2 ≥ σ + 2`. -/
lemma saTN_eq (hR : σ + 2 ≤ R / 2) {b w : H0} (h : Van (Iio (-σ - 1)) (valCLM _ _ (b - w))) :
    Neck.TN δ h0 hmono hR2 0 (Neck.qNo 3 δ h0 hmono 0 b) =
      Neck.TN δ h0 hmono hR2 0 (Neck.qNo 3 δ h0 hmono 0 w) := by
  have e := map_sub (Neck.TN δ h0 hmono hR2 0) (Neck.qNo 3 δ h0 hmono 0 b)
    (Neck.qNo 3 δ h0 hmono 0 w)
  have e2 := map_sub (Neck.qNo 3 δ h0 hmono 0) b w
  have h3 : Neck.TN δ h0 hmono hR2 0 (Neck.qNo 3 δ h0 hmono 0 (b - w)) = 0 := by
    change (1 / 2 : ℝ) • Neck.trH (Neck.hm3 0) (-(R / 2)) (b - w) = 0
    rw [Neck.trH_eq_zero_of_vanish (Neck.hm3 0) (-(R / 2)) (mult_reinsCutNeg (σ + 1) (3 + 0))
      (fun s hs => reinsCut_zero (by simp only [mem_Iio, not_lt] at hs; linarith))
      (reinsCut_one (by linarith)) h, smul_zero]
  exact sub_eq_zero.1 (e.symm.trans ((congrArg _ e2.symm).trans h3))

/-- `β_a τ r⁻` does not see `r⁻` on `s ≥ -σ - 1` when `R/2 ≥ σ + 2`. -/
lemma saBN_eq (hR : σ + 2 ≤ R / 2) {b w : H0} (h : Van (Iio (-σ - 1)) (valCLM _ _ (b - w))) :
    Neck.BN δ h0 hmono hβ hR2 ϑ 0 (Neck.qNo 3 δ h0 hmono 0 b) =
      Neck.BN δ h0 hmono hβ hR2 ϑ 0 (Neck.qNo 3 δ h0 hmono 0 w) := by
  have e := map_sub (Neck.BN δ h0 hmono hβ hR2 ϑ 0) (Neck.qNo 3 δ h0 hmono 0 b)
    (Neck.qNo 3 δ h0 hmono 0 w)
  have e2 := map_sub (Neck.qNo 3 δ h0 hmono 0) b w
  have h3 : Neck.BN δ h0 hmono hβ hR2 ϑ 0 (Neck.qNo 3 δ h0 hmono 0 (b - w)) = 0 := by
    change mulHL _ (Neck.m1 hβ R (3 + 0)) (shH R ϑ (b - w)) = 0
    exact Neck.eq_zero_of_van_univ (van_mulHL (I := Iio (R - σ - 1))
      (van_shH h R ϑ fun s hs => by simp only [mem_Iio] at hs ⊢; linarith) _
      fun s _ hs => by
        simp only [mem_Iio, not_lt] at hs
        exact Neck.βa_zero hβ (by linarith))
  exact sub_eq_zero.1 (e.symm.trans ((congrArg _ e2.symm).trans h3))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hσ : 0 ≤ σ)
  (k : Fin (Module.finrank ℝ E))

/-- **The anti-gluing does not see the reinsertion**: for `R/2 ≥ σ + 3`,
`⊖_a(P_k(L_k x)) = ⊖_a x`. -/
theorem saAnti_saIns (hR : σ + 3 ≤ R / 2) (x : (Neck.scPair δ h0 hmono) 0) :
    (Neck.Phi δ h0 hmono hβ hR2 ϑ 0 (nodePairE δ h0 hmono 0 k (saIns A δ h0 hmono hσ 0 k x))).2 =
      (Neck.Phi δ h0 hmono hβ hR2 ϑ 0 x).2 := by
  obtain ⟨c, p, r⟩ := x
  obtain ⟨u, rfl⟩ : ∃ u : H0, Neck.qPo 3 δ h0 hmono 0 u = p := Submodule.mkQ_surjective _ p
  obtain ⟨w, rfl⟩ : ∃ w : H0, Neck.qNo 3 δ h0 hmono 0 w = r := Submodule.mkQ_surjective _ r
  have hX : Van (Ioi (σ + 1)) (valCLM _ _ ((saLX δ h0 hmono hσ 0 (Neck.qPo 3 δ h0 hmono 0 u) -
      c • saEP δ h0 hmono hσ 0) - u)) := by
    rw [saLX_mk]
    have e : (mulHL _ (mult_reinsCut σ (3 + 0)) u - c • saEP δ h0 hmono hσ 0) - u =
        (mulHL _ (mult_reinsCut σ (3 + 0)) u - u) + -(c • saEP δ h0 hmono hσ 0) := by abel
    rw [e, map_add, map_neg, map_smul]
    exact Neck.van_add (van_mulHL_sub_self _ (fun s hs => reinsCut_one (le_of_lt hs)) u)
      (Neck.van_neg (Neck.van_smul c (van_saEP hσ δ h0 hmono 0)))
  have hY : Van (Iio (-σ - 1)) (valCLM _ _ (reflH 0 0 (saLY δ h0 hmono hσ 0
      (Neck.qNo 3 δ h0 hmono 0 w) - c • saEP δ h0 hmono hσ 0) - w)) := by
    rw [saLY_mk]
    have e : reflH 0 0 (mulHL _ (mult_reinsCut σ (3 + 0)) (reflH 0 0 w) -
        c • saEP δ h0 hmono hσ 0) - w = reflH 0 0 ((mulHL _ (mult_reinsCut σ (3 + 0))
          (reflH 0 0 w) - reflH 0 0 w) + -(c • saEP δ h0 hmono hσ 0)) := by
      rw [map_add, map_sub, map_neg, map_sub, Neck.reflH_reflH]; abel
    rw [e]
    refine van_reflH ?_ 0 0 fun s hs => by
      rw [mem_Iio] at hs; change σ + 1 < 0 - s; linarith
    rw [map_add, map_neg, map_smul]
    exact Neck.van_add (van_mulHL_sub_self _ (fun s hs => reinsCut_one (le_of_lt hs)) _)
      (Neck.van_neg (Neck.van_smul c (van_saEP hσ δ h0 hmono 0)))
  have e := congrArg (fun z => (Neck.Phi δ h0 hmono hβ hR2 ϑ 0 z).2)
    (nodePairE_saIns_self (A := A) δ h0 hmono hσ 0 k
      (c, Neck.qPo 3 δ h0 hmono 0 u, Neck.qNo 3 δ h0 hmono 0 w))
  refine e.trans ?_
  exact Prod.ext (congrArg₂ (· + ·) (saTP_eq δ h0 hmono hR2 (by linarith) hX)
      (saTN_eq δ h0 hmono hR2 (by linarith) hY))
    (congrArg₂ (· + ·) (saBP_eq δ h0 hmono hβ hR2 (by linarith) hX)
      (saBN_eq δ h0 hmono hβ hR2 ϑ (by linarith) hY))

/-- For another coordinate the reinsertion has node pair `0`. -/
lemma saAnti_saIns_other {k' : Fin (Module.finrank ℝ E)} (hk : k' ≠ k)
    (x : (Neck.scPair δ h0 hmono) 0) :
    (Neck.Phi δ h0 hmono hβ hR2 ϑ 0 (nodePairE δ h0 hmono 0 k' (saIns A δ h0 hmono hσ 0 k x))).2
      = 0 := by
  have e := congrArg (fun z => (Neck.Phi δ h0 hmono hβ hR2 ϑ 0 z).2)
    (nodePairE_saIns_other (A := A) δ h0 hmono hσ 0 k hk x)
  exact e.trans (congrArg Prod.snd (map_zero (Neck.Phi δ h0 hmono hβ hR2 ϑ 0)))

end AntiPair

/-! ## 2. The splicing on `H^{3,δ₀}_c` -/

section Splice

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "PK" => saPairOp J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "LK" => saInsOp J hsm G δ h0 hmono hA hδ hδ0 hG

/-- `a₁ = min(½, 1/log(2σ + 6 + e + 1))`: for `0 < |a| < a₁`, `R/2 ≥ σ + 3`. -/
def saA1 : ℝ := glSmall (2 * saSig hG + 6)

lemma saA1_pos : 0 < saA1 hG := glSmall_pos _

lemma saA1_le_half : saA1 hG ≤ 1 / 2 := min_le_left _ _

lemma saA1_len {a : ℂ} (ha : a ≠ 0) (h : ‖a‖ < saA1 hG) : saSig hG + 3 ≤ glLength a / 2 := by
  have := lt_glLength ha h; linarith

lemma saA1_half {a : ℂ} (h : ‖a‖ < saA1 hG) : ‖a‖ < 1 / 2 :=
  lt_of_lt_of_le h (saA1_le_half hG)

/-- The anti-gluing part `⊖_a` on `E₀`, for `0 < |a| < 1/2`. -/
def saAntiL {a : ℂ} (ha : a ≠ 0) (h2 : ‖a‖ < 1 / 2) :
    (Neck.scPair δ h0 hmono) 0 →L[ℝ] ℝ × (Neck.scCyl δ h0 hmono) 0 :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    (Neck.Phi δ h0 hmono hβ (Neck.two_le_glLength ha h2) (glTwist a) 0)

/-- **The splicing on `H^{3,δ₀}_c`**: `π_a v = v + ∑_k L_k (π_a(P_k v) - P_k v)`, with
`π_a = spl249_proj a` on `E` (`π_a = id` unless `0 < |a| < 1/2`). -/
def saProj (a : ℂ) : SE 0 →L[ℝ] SE 0 :=
  ContinuousLinearMap.id ℝ _ + ∑ k, (LK k 0).comp
    ((Neck.spl249_proj δ h0 hmono hβ a - ContinuousLinearMap.id ℝ _).comp (PK k 0))

lemma saProj_apply (a : ℂ) (v : SE 0) :
    saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ a v =
      v + ∑ k, LK k 0 (Neck.spl249_proj δ h0 hmono hβ a (PK k 0 v) - PK k 0 v) := by
  simp only [saProj, add_apply, ContinuousLinearMap.id_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, sub_apply]

lemma saProj_val (a : ℂ) (v : SE 0) :
    (saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ a v).1 =
      v.1 + ∑ k, saIns A δ h0 hmono (saSig_nonneg hG) 0 k
        (Neck.spl249_proj δ h0 hmono hβ a (PK k 0 v) - PK k 0 v) := by
  rw [saProj_apply]
  let ι : SE 0 →L[ℝ] (blocks A δ h0 hmono) 0 :=
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) 0).subtypeL
  exact (map_add ι _ _).trans (congrArg (v.1 + ·) (map_sum ι _ _))

/-- The node pair on level `0`, typed in `E₀`. -/
def saN (k : Fin (Module.finrank ℝ E)) : (blocks A δ h0 hmono) 0 →L[ℝ] (Neck.scPair δ h0 hmono) 0 :=
  nodePairE δ h0 hmono 0 k

/-- **The node pairs of `π_a v` have anti-gluing part `0`**, for `0 < |a| < a₁`. -/
theorem saAnti_saProj {a : ℂ} (ha : a ≠ 0) (h : ‖a‖ < saA1 hG) (v : SE 0)
    (k' : Fin (Module.finrank ℝ E)) :
    saAntiL δ h0 hmono hβ ha (saA1_half hG h)
      (PK k' 0 (saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ a v)) = 0 := by
  set T := saAntiL δ h0 hmono hβ ha (saA1_half hG h) with hT
  set P := Neck.spl249_proj δ h0 hmono hβ a with hP
  have hPx : ∀ z, P z = Neck.piLvl δ h0 hmono hβ (Neck.two_le_glLength ha (saA1_half hG h))
      (glTwist a) 0 z := fun z => by
    simp only [hP, Neck.spl249_proj, dif_pos (show a ≠ 0 ∧ ‖a‖ < 1 / 2 from
      ⟨ha, saA1_half hG h⟩)]
  have hR : saSig hG + 3 ≤ glLength a / 2 := saA1_len hG ha h
  have e1 : PK k' 0 (saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ a v) =
      PK k' 0 v + ∑ k, saN δ h0 hmono k' (saIns A δ h0 hmono (saSig_nonneg hG) 0 k
        (P (PK k 0 v) - PK k 0 v)) := by
    change saN δ h0 hmono k' (saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ a v).1 = _
    rw [saProj_val, map_add, map_sum]
    rfl
  have e2 : ∀ k, T (saN δ h0 hmono k' (saIns A δ h0 hmono (saSig_nonneg hG) 0 k
      (P (PK k 0 v) - PK k 0 v))) = if k = k' then T (P (PK k 0 v) - PK k 0 v) else 0 := by
    intro k
    by_cases hk : k = k'
    · subst hk
      rw [if_pos rfl]
      exact saAnti_saIns δ h0 hmono hβ _ _ (saSig_nonneg hG) k hR _
    · rw [if_neg hk]
      exact saAnti_saIns_other δ h0 hmono hβ _ _ (saSig_nonneg hG) k (Ne.symm hk) _
  rw [e1, map_add, map_sum]
  simp only [e2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← map_add, add_sub_cancel, hPx]
  exact Neck.antiGlue_piLvl δ h0 hmono hβ _ _ 0 _

/-- **`π_a v = v` when the node pairs of `v` have anti-gluing part `0`.** -/
theorem saProj_of_anti {a : ℂ} (ha : a ≠ 0) (h2 : ‖a‖ < 1 / 2) (v : SE 0)
    (hv : ∀ k, saAntiL δ h0 hmono hβ ha h2 (PK k 0 v) = 0) :
    saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ a v = v := by
  rw [saProj_apply]
  have hk : ∀ k, Neck.spl249_proj δ h0 hmono hβ a (PK k 0 v) - PK k 0 v = 0 := fun k => by
    rw [sub_eq_zero]
    simp only [Neck.spl249_proj, dif_pos (show a ≠ 0 ∧ ‖a‖ < 1 / 2 from ⟨ha, h2⟩)]
    exact (Neck.piLvl_eq_self_iff δ h0 hmono hβ _ _ 0 _).2 (hv k)
  simp only [hk, map_zero, Finset.sum_const_zero, add_zero]

/-- `π_0 = id`. -/
theorem saProj_zero (v : SE 0) : saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ 0 v = v := by
  rw [saProj_apply]
  have hk : ∀ k, Neck.spl249_proj δ h0 hmono hβ 0 (PK k 0 v) - PK k 0 v = 0 := fun k => by
    simp [Neck.spl249_proj]
  simp only [hk, map_zero, Finset.sum_const_zero, add_zero]

/-- **`π_a ∘ π_a = π_a`** for `|a| < a₁`. -/
theorem saProj_idem {a : ℂ} (h : ‖a‖ < saA1 hG) :
    (saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ a).comp
      (saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ a) =
      saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ a := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.comp_apply]
  by_cases ha : a = 0
  · subst ha; rw [saProj_zero]
  · exact saProj_of_anti J hsm G δ h0 hmono hA hδ hδ0 hG hβ ha (saA1_half hG h) _
      fun k => saAnti_saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ ha h v k

/-- **The points of the core over `a ≠ 0`**: `π_a v = v` exactly when the node pairs of `v` have
anti-gluing part `0`, i.e. `π_a` is the identity on them. -/
theorem saProj_eq_self_iff {a : ℂ} (ha : a ≠ 0) (h : ‖a‖ < saA1 hG) (v : SE 0) :
    saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ a v = v ↔
      ∀ k, saAntiL δ h0 hmono hβ ha (saA1_half hG h) (PK k 0 v) = 0 := by
  constructor
  · intro hv k
    rw [← hv]
    exact saAnti_saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ ha h v k
  · exact saProj_of_anti J hsm G δ h0 hmono hA hδ hδ0 hG hβ ha (saA1_half hG h) v

/-- In terms of the splicing core `SaK` of `GWMemoir.SaSecLem317`. -/
theorem saProj_eq_self_iff_saK {a : ℂ} (ha : a ≠ 0) (h : ‖a‖ < saA1 hG) (v : SE 0) :
    saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ a v = v ↔ SaK A δ h0 hmono hβ a v.1 := by
  rw [saProj_eq_self_iff J hsm G δ h0 hmono hA hδ hδ0 hG hβ ha h]
  refine forall_congr' fun k => ?_
  rw [piSc_of_mem hβ ⟨ha, saA1_half hG h⟩]
  exact (Neck.piLvl_eq_self_iff δ h0 hmono hβ _ _ 0 _).symm

/-- **`π_a` changes a section only on the far part of the necks**: `π_a v - v` is a combination
of the plateau tuples (the constant `c'` at the nodal point) plus a tuple carried by `s ≥ σ`. -/
theorem saProj_sub (a : ℂ) (v : SE 0) :
    ∃ (c : Fin (Module.finrank ℝ E) → ℝ) (w : (blocks A δ h0 hmono) 0),
      SaFar A δ h0 hmono (saSig hG) w ∧
      (saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ a v).1 - v.1 =
        ∑ k, c k • saPlTup A δ h0 hmono (saSig_nonneg hG) (Module.finBasis ℝ E k) + w := by
  set y : Fin (Module.finrank ℝ E) → (Neck.scPair δ h0 hmono) 0 := fun k =>
    Neck.spl249_proj δ h0 hmono hβ a (PK k 0 v) - PK k 0 v
  refine ⟨fun k => (y k).1, ∑ k, (saIns A δ h0 hmono (saSig_nonneg hG) 0 k (y k) -
    (y k).1 • saPlTup A δ h0 hmono (saSig_nonneg hG) (Module.finBasis ℝ E k)), ?_, ?_⟩
  · have hz : SaFar A δ h0 hmono (saSig hG) 0 :=
      ⟨rfl, fun jk => ⟨rfl, by
        change Van (Iic _) (valCLM (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) 0)
        rw [map_zero]; exact Neck.van_zero _⟩⟩
    refine Finset.sum_induction _ (SaFar A δ h0 hmono (saSig hG)) (fun _ _ h1 h2 => h1.add h2)
      hz fun k _ => saIns_sub_saFar (saSig_nonneg hG) k hG (y k)
  · rw [saProj_val, add_sub_cancel_left, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => (add_sub_cancel _ _).symm

/-! ## 3. The sc-smooth splicing and its core -/

/-- The parameter disk `{|a| < a₁}`. -/
def saBall : Set ((ScBanach.const ℂ) 0) := {a | ‖a‖ < saA1 hG}

lemma saBall_relOpen : IsRelOpenInQuadrant (ScBanach.const ℂ) univ (saBall hG) :=
  ⟨isPartialQuadrant_univ _, saBall hG, isOpen_lt continuous_norm continuous_const,
    (inter_univ _).symm⟩

lemma saBall_prod : (saBall hG) ×ˢ (univ : Set (SE 0)) = linFamU SE (saA1 hG) := by
  ext p; simp [saBall, linFamU]

/-- **`(a, v) ↦ π_a v` is sc-smooth** on `{|a| < a₁} ⊂ ℂ ⊕ H^{3,δ₀}_c`: it is
`v + ∑_k L_k (π_a(P_k v) - P_k v)` with `P_k`, `L_k` sc-operators and `(a, x) ↦ π_a x`
sc-smooth on `B_{1/2} ⊕ E` (`memoir_theorem_2_49_two`). -/
theorem saProj_isScSmooth :
    IsScSmooth (linFamU SE (saA1 hG)) fun p : (linFamDom SE) 0 =>
      saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ p.1 p.2 := by
  have hT := Neck.memoir_theorem_2_49_two δ h0 hmono hβ hδ0
  unfold Neck.MemoirTheorem249Two at hT
  have hU : IsScDomain (linFamDom SE) (linFamU SE (saA1 hG)) := isScDomain_linFamU
  have hV : IsScDomain ((ScBanach.const ℂ).prod (Neck.scPair δ h0 hmono))
      {p | ‖p.1‖ < 1 / 2} := isScDomain_linFamU
  have hk : ∀ k, IsScSmooth (linFamU SE (saA1 hG)) fun p : (linFamDom SE) 0 =>
      LK k 0 (Neck.piSc δ h0 hmono hβ (p.1, PK k 0 p.2) - PK k 0 p.2) := fun k => by
    have hP : IsScSmooth (linFamU SE (saA1 hG)) fun p : (linFamDom SE) 0 => PK k 0 p.2 :=
      ((PK k).comp ((ScBanach.const ℂ).prodSndOp SE)).isScSmooth hU
    have hfst : IsScSmooth (linFamU SE (saA1 hG)) fun p : (linFamDom SE) 0 => p.1 :=
      ((ScBanach.const ℂ).prodFstOp SE).isScSmooth hU
    have hpi := hT.comp hU hV (hfst.scPair hU hP) fun p hp => saA1_half hG hp
    have hsub := hpi.sub hU hP
    exact ((LK k).isScSmooth (isScDomain_univ _)).comp hU (isScDomain_univ _) hsub
      (mapsTo_univ _ _)
  have hid : IsScSmooth (linFamU SE (saA1 hG)) fun p : (linFamDom SE) 0 => p.2 :=
    ((ScBanach.const ℂ).prodSndOp SE).isScSmooth hU
  refine (hid.add hU (IsScSmooth.finsetSum hU Finset.univ fun k _ => hk k)).congr hU
    fun p _ => ?_
  rw [saProj_apply]
  simp only [Neck.spl249_proj_apply]

/-- **Theorem 2.49 on `H^{3,δ₀}_c`**: the splicing `S = (π, H^{3,δ₀}_c, {|a| < a₁})`. -/
def saSplicing : ScSplicing (ScBanach.const ℂ) SE univ where
  V := saBall hG
  proj := saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ
  relOpen := saBall_relOpen hG
  idem a ha := saProj_idem J hsm G δ h0 hmono hA hδ hδ0 hG hβ ha
  isScSmooth := by
    rw [saBall_prod]
    exact saProj_isScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG hβ

/-- **Theorem 2.49 for the sections of class `(3, δ₀)` near the nodal constant map** (Memoir
p. 50, with the memoir's splicing of p. 31 and the space `H^{3,δ₀}_c` of p. 66): there is
`a₁ > 0` such that
(1) `S = (π, H^{3,δ₀}_c, {|a| < a₁})` is an sc-smooth splicing, with
    `π_a v = v + ∑_k L_k (π_a(P_k v) - P_k v)` (`π_a` of Theorem 2.49 on the node pairs) and
    `π_0 = id`;
(2) its splicing core is an sc-smooth retract of `ℂ ⊕ H^{3,δ₀}_c` (Definition 2.1.3 of the
    book);
(3) for `0 < |a| < a₁`, `(a, v)` lies in the core exactly when `π_a` is the identity on every
    node pair of `v` (`SaK a v`);
(4) `π_a v - v` is a combination of the plateau tuples plus a tuple carried by `s ≥ σ` in the
    necks: `π_a` changes a section only on the far part of the necks. -/
theorem memoir_theorem_2_49_sec :
    0 < saA1 hG ∧
    (∃ S : ScSplicing (ScBanach.const ℂ) SE univ, S.V = {a | ‖a‖ < saA1 hG} ∧
      (∀ a v, S.proj a v = saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ a v) ∧
      IsScRetract ((ScBanach.const ℂ).prod SE) (univ ×ˢ univ) S.core ∧
      ∀ a v, a ≠ 0 → ‖a‖ < saA1 hG → ((a, v) ∈ S.core ↔ SaK A δ h0 hmono hβ a v.1)) ∧
    (∀ v, saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ 0 v = v) ∧
    ∀ a v, ∃ (c : Fin (Module.finrank ℝ E) → ℝ) (w : (blocks A δ h0 hmono) 0),
      SaFar A δ h0 hmono (saSig hG) w ∧
      (saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ a v).1 - v.1 =
        ∑ k, c k • saPlTup A δ h0 hmono (saSig_nonneg hG) (Module.finBasis ℝ E k) + w := by
  refine ⟨saA1_pos hG, ⟨saSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ, rfl, fun _ _ => rfl,
    (saSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ).isScRetract_core, fun a v ha h => ?_⟩,
    saProj_zero J hsm G δ h0 hmono hA hδ hδ0 hG hβ,
    saProj_sub J hsm G δ h0 hmono hA hδ hδ0 hG hβ⟩
  change (‖a‖ < saA1 hG ∧ saProj J hsm G δ h0 hmono hA hδ hδ0 hG hβ a v = v) ↔ _
  rw [and_iff_right h]
  exact saProj_eq_self_iff_saK J hsm G δ h0 hmono hA hδ hδ0 hG hβ ha h v

end Splice

/-! ## 4. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **Witness for Theorem 2.49 on `H^{3,δ₀}_c`**: for every `J` and `q`, with the weights
`δ_m = π - 1/(m+2)` and the standard cut-off, there are an atlas with the standard neck charts
and gluing data and an sc-smooth splicing of `H^{3,δ₀}_c` over `{|a| < a₁}`, `a₁ > 0`, whose
projections are the `π_a` of the node pairs, whose core is an sc-smooth retract, and whose points
over `0 < |a| < a₁` are the `v` on whose node pairs `π_a` is the identity. -/
theorem memoir_theorem_2_49_sec_uncond (J : AlmostComplexStructure E Q) (q : Q) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (a₁ : ℝ), 0 < a₁ ∧
      ∃ S : ScSplicing (ScBanach.const ℂ) (secScN J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG) univ,
        S.V = {a | ‖a‖ < a₁} ∧
        IsScRetract ((ScBanach.const ℂ).prod (secScN J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG)) (univ ×ˢ univ)
          S.core ∧
        ∀ a v, a ≠ 0 → ‖a‖ < a₁ →
          ((a, v) ∈ S.core ↔ SaK A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
            isCutoff_stdCutoff a v.1) := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := E) q
  obtain ⟨hpos, ⟨S, hV, -, hR, hK⟩, -, -⟩ := memoir_theorem_2_49_sec J hsm G nodeWeights
    nodeWeights_spec.1.le nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
    isCutoff_stdCutoff
  exact ⟨A, hsm, G, hA, hG, _, hpos, S, hV, hR, hK⟩

end Witness

end GWMemoir
