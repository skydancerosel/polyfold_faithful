import GWMemoir.P1Hf7
import GWMemoir.P1NCa7
import GWMemoir.P1NCROnto
import GWMemoir.P1NN112

/-!
# The charts at a twisted nodal centre: the derivative at the stabilization point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 (the
stabilization) and Proposition 3.12 (the change of the good parametrizations).

Let `U_x(y) = M_{A(y)}(exp_y(η_x(y)))` be the map on the main sphere of a point `x` of the chart at
the twisted centre `V(y) = M_{A(y)}(y)`.  The condition `sig` of the chart says that on a fixed
disc around `e₁` the map `U_x` takes the value `V(e₁)` only at `e₁`, for **all** `‖x‖ < r`.

* `p1hk1_exists_field`: the vector fields `y ↦ λ(y) c`, projected to the tangent planes, with
  `λ(e₁) = 0`, are sections `η_b` of the space `E_{u₀}`, linear in `c ∈ ℝ³`;
* `p1hk1_solve`: for `q` near `e₁` and any `x` with `U_x(q)` near `V(e₁)` the section changed by
  such a field has the value `V(e₁)` at `q`, with `|c| ≤ K |V(e₁) - U_x(q)| / |λ(q)|`;
* `p1hk1_mdiff`: `U_x` is differentiable off the node;
* **`p1hk1_nondeg`**: hence `dU_x(e₁)` is injective for all `‖x‖ < r`: if `dU_x(e₁) v = 0`, then
  `U_x(q_τ) - V(e₁) = o(τ)` along `q_τ = e₁ + τ v`, and a small change of `x` gives a map with the
  value `V(e₁)` at `q_τ ≠ e₁`;
* `P1hfRad.ε_pos`, **`P1hfOK.nondeg`**: the statement for the charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The inverse of the local addition as a smooth function -/

section Inv

/-- `dσ_c(q)⁻¹(σ_c(w) - σ_c(q))`, `c = c(q)`, as a function on `ℝ³ × ℝ³`. -/
def p1hk1V (p : E3 × E3) : E3 :=
  fderiv ℝ (p1lSinv (p1lCen p.1)) (p1lS (p1lCen p.1) p.1)
    (p1lS (p1lCen p.1) p.2 - p1lS (p1lCen p.1) p.1)

lemma p1hk1_inv_eq (q w : S2) : p1NLocInv q w = retrD q (p1hk1V ((q : E3), (w : E3))) := rfl

/-- It is smooth near the points `(q, w)` with `w` in the image of `ex_q`. -/
theorem p1hk1V_smooth {q w : S2} (hw : w ∈ p1NLocImg q) :
    ContDiffAt ℝ ∞ p1hk1V ((q : E3), (w : E3)) := by
  set p₀ : E3 × E3 := ((q : E3), (w : E3)) with hp₀
  have hc : ContDiffAt ℝ ∞ (fun p : E3 × E3 => p1lCen p.1) p₀ :=
    ContDiffAt.comp (g := p1lCen) p₀ (contDiffAt_p1lCen q) contDiffAt_fst
  have hS1 : ContDiffAt ℝ ∞ (fun p : E3 × E3 => p1lS (p1lCen p.1) p.1) p₀ :=
    ContDiffAt.comp (g := fun r : E3 × E3 => p1lS r.1 r.2)
      (f := fun p : E3 × E3 => (p1lCen p.1, p.1)) p₀ (contDiffAt_p1lS (p1lCen_ne q))
      (hc.prodMk contDiffAt_fst)
  have hS2 : ContDiffAt ℝ ∞ (fun p : E3 × E3 => p1lS (p1lCen p.1) p.2) p₀ :=
    ContDiffAt.comp (g := fun r : E3 × E3 => p1lS r.1 r.2)
      (f := fun p : E3 × E3 => (p1lCen p.1, p.2)) p₀ (contDiffAt_p1lS hw)
      (hc.prodMk contDiffAt_snd)
  have hD : ContDiffAt ℝ ∞ (fun p : E3 × E3 =>
      fderiv ℝ (p1lSinv (p1lCen p.1)) (p1lS (p1lCen p.1) p.1)) p₀ := by
    have h1 : ContDiffAt ℝ ∞ (Function.uncurry fun (p : E3 × E3) (y : E3) =>
        p1lSinv (p1lCen p.1) y) (p₀, p1lS (p1lCen p₀.1) p₀.1) :=
      ContDiffAt.comp (g := fun r : E3 × E3 => p1lSinv r.1 r.2)
        (f := fun r : (E3 × E3) × E3 => (p1lCen r.1.1, r.2)) _ contDiff_p1lSinv.contDiffAt
        ((ContDiffAt.comp (g := fun p : E3 × E3 => p1lCen p.1) (p₀, p1lS (p1lCen p₀.1) p₀.1)
          hc contDiffAt_fst).prodMk contDiffAt_snd)
    exact ContDiffAt.fderiv h1 hS1 (by simp)
  exact hD.clm_apply (hS2.sub hS1)

end Inv

/-! ## 2. The fields `y ↦ λ(y) c` -/

section Fields

/-- The field `y ↦ λ(y) c`, projected to the tangent planes. -/
def p1hk1Fld (l : S2 → ℝ) (c : E3) (y : S2) : E2 := retrD y (l y • c)

lemma p1hk1_fld_read (l : S2 → ℝ) (c : E3) {x y : S2}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x).source) :
    tangentCoordChange 𝓘(ℝ, E2) y x y (p1hk1Fld l c y) =
      fderiv ℝ (fun w : E3 => extChartAt 𝓘(ℝ, E2) x (retr w)) (y : E3) (l y • c) := by
  have hr : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr (y : E3) :=
    (contMDiffAt_retr y).mdifferentiableAt (by simp)
  have hx : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) x) (retr (y : E3)) := by
    rw [retr_coe]
    exact (contMDiffAt_extChartAt' (n := ∞) (by
      rwa [← extChartAt_source 𝓘(ℝ, E2)])).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp (I' := 𝓘(ℝ, E2)) (y : E3) hx hr
  rw [mfderiv_eq_fderiv] at h1
  have h2 := congrArg (fun L : E3 →L[ℝ] E2 => L (l y • c)) h1
  refine Eq.trans ?_ h2.symm
  change _ = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) x) (retr (y : E3))
    (retrD y (l y • c))
  rw [p1hk1Fld]
  have key : ∀ q : S2, q = y → tangentCoordChange 𝓘(ℝ, E2) y x y (retrD y (l y • c)) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) x) q (retrD y (l y • c)) := by
    rintro q rfl
    rw [mfderiv_extChartAt_eq_tcc x hy]
    rfl
  exact key _ (retr_coe y)

/-- **The fields are smooth.** -/
theorem p1hk1_fld_sm {l : S2 → ℝ} (hl : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ l) (c : E3) :
    P1NCSm (p1hk1Fld l c) := by
  intro x y hy
  have hF : ContDiffAt ℝ ∞ (fun w : E3 => extChartAt 𝓘(ℝ, E2) x (retr w)) (y : E3) := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (y : E3)
      (g := extChartAt 𝓘(ℝ, E2) x) ?_ (contMDiffAt_retr y))
    rw [retr_coe]
    exact contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E2)])
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ (fun w : E3 => extChartAt 𝓘(ℝ, E2) x (retr w))) (y : E3) :=
    hF.fderiv_right (by simp)
  have hev : ContDiffAt ℝ ∞ (fun p : E3 × ℝ =>
      fderiv ℝ (fun w : E3 => extChartAt 𝓘(ℝ, E2) x (retr w)) p.1 (p.2 • c)) ((y : E3), l y) :=
    (ContDiffAt.comp (g := fderiv ℝ (fun w : E3 => extChartAt 𝓘(ℝ, E2) x (retr w)))
      ((y : E3), l y) hD contDiffAt_fst).clm_apply (contDiffAt_snd.smul contDiffAt_const)
  have hp : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3 × ℝ) ∞ (fun y : S2 => ((y : E3), l y)) y := by
    have h := ((contMDiff_coe_sphere (n := 2) (m := ∞) (E := E3)) y).prodMk_space (hl y)
    exact h
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y : S2 =>
      fderiv ℝ (fun w : E3 => extChartAt 𝓘(ℝ, E2) x (retr w)) (y : E3) (l y • c)) y :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E3 × ℝ)) y (contMDiffAt_iff_contDiffAt.2 hev) hp
  refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) x).mem_nhds hy] with z hz
  exact p1hk1_fld_read l c hz

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **The fields `λ c` as sections of `E_{u₀}`**, with a bound of the norm by `|c|`. -/
theorem p1hk1_exists_field (hδ0 : δ 0 < 2 * Real.pi) {l : S2 → ℝ}
    (hl : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ l) (hl1 : l (pt 1) = 0) :
    ∃ (b : E3 → EU 0) (K : ℝ), 0 ≤ K ∧ (∀ c, ‖b c‖ ≤ K * ‖c‖) ∧
      ∀ c, ∀ y : S2, ηe (b c) (Sum.inl y) = retrD y (l y • c) := by
  have hex : ∀ i : Fin 3, ∃ x : EU 0,
      ηe x = p1ncExt (p1hk1Fld l (EuclideanSpace.single i (1 : ℝ))) := fun i => by
    obtain ⟨x, hx, -⟩ := p1nc_exists_field hA δ h0 hmono hD hδ0
      (p1hk1_fld_sm hl (EuclideanSpace.single i (1 : ℝ)))
      (by rw [p1hk1Fld, hl1, zero_smul, map_zero])
    exact ⟨x, hx⟩
  choose b hb using hex
  refine ⟨fun c => c 0 • b 0 + (c 1 • b 1 + c 2 • b 2), ‖b 0‖ + (‖b 1‖ + ‖b 2‖), by positivity,
    fun c => ?_, fun c y => ?_⟩
  · have hc : ∀ i : Fin 3, ‖c i‖ ≤ ‖c‖ := fun i => PiLp.norm_apply_le c i
    have h1 : ∀ i, ‖c i • b i‖ ≤ ‖b i‖ * ‖c‖ := fun i => by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hc i) (norm_nonneg _)
    calc _ ≤ ‖c 0 • b 0‖ + (‖c 1 • b 1‖ + ‖c 2 • b 2‖) :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ ‖b 0‖ * ‖c‖ + (‖b 1‖ * ‖c‖ + ‖b 2‖ * ‖c‖) := by gcongr <;> exact h1 _
      _ = _ := by ring
  · rw [p1NEta_add, p1NEta_add, p1NEta_smul, p1NEta_smul, p1NEta_smul]
    simp only [hb]
    change c 0 • retrD y (l y • _) + (c 1 • retrD y (l y • _) + c 2 • retrD y (l y • _)) = _
    have e : c = c 0 • EuclideanSpace.single 0 (1 : ℝ) +
        (c 1 • EuclideanSpace.single 1 (1 : ℝ) + c 2 • EuclideanSpace.single 2 (1 : ℝ)) := by
      ext i; fin_cases i <;> simp
    conv_rhs => rw [e]
    simp only [smul_add, map_add, map_smul, smul_comm (l y)]

end Fields

/-! ## 3. The change of the section -/

section Solve

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD
local notation "φ₁" => extChartAt 𝓘(ℝ, E2) (pt 1 : S2)

/-- `c(X, p) = dσ⁻¹(M_{C(q)}⁻¹(p))` at `q = φ⁻¹(X)`: the vector which gives the value `p` at `q`. -/
def p1hk1Ph (C : S2 → p1Conf3) (p : E2 × E3) : E3 :=
  p1hk1V ((((φ₁).symm p.1 : S2) : E3), ((p1MobInv (C ((φ₁).symm p.1)) (retr p.2) : S2) : E3))

lemma p1hk1_symm_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (φ₁).symm := fun X =>
  (contMDiffOn_extChartAt_symm (n := ∞) (pt 1 : S2)).contMDiffAt
    ((isOpen_extChartAt_target _).mem_nhds (s2_mem_target _ X))

lemma p1hk1_symm_self : (φ₁).symm (φ₁ (pt 1 : S2)) = pt 1 := extChartAt_to_inv _

/-- The base point `(φ(e₁), M_{C(e₁)}(e₁))`. -/
def p1hk1P0 (C : S2 → p1Conf3) : E2 × E3 :=
  (φ₁ (pt 1 : S2), ((p1Mob (C (pt 1)) (pt 1) : S2) : E3))

lemma p1hk1_base (C : S2 → p1Conf3) :
    p1MobInv (C ((φ₁).symm (p1hk1P0 C).1)) (p1Mob (C (pt 1)) (pt 1)) = pt 1 := by
  have e1 : (φ₁).symm (p1hk1P0 C).1 = pt 1 := p1hk1_symm_self
  rw [e1, p1MobInv_p1Mob]

lemma p1hk1Ph_smooth {C : S2 → p1Conf3} (hC : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ C) :
    ContDiffAt ℝ ∞ (p1hk1Ph C) (p1hk1P0 C) := by
  have e0 : retr (p1hk1P0 C).2 = p1Mob (C (pt 1)) (pt 1) := retr_coe _
  have h1 : ContMDiffAt 𝓘(ℝ, E2 × E3) 𝓘(ℝ, E2) ∞ (fun p : E2 × E3 => (φ₁).symm p.1)
      (p1hk1P0 C) := (p1hk1_symm_smooth _).comp _ contDiff_fst.contMDiff.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, E2 × E3) 𝓘(ℝ, E2) ∞ (fun p : E2 × E3 => retr p.2) (p1hk1P0 C) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E3)) (g := retr) (f := fun p : E2 × E3 => p.2) (p1hk1P0 C)
      (contMDiffAt_retr (p1Mob (C (pt 1)) (pt 1))) contDiff_snd.contMDiff.contMDiffAt
  have h3 : ContMDiffAt 𝓘(ℝ, E2 × E3) p1I3 ∞ (fun p : E2 × E3 => C ((φ₁).symm p.1))
      (p1hk1P0 C) := ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := C) _ (hC _) h1
  have h4 : ContMDiffAt 𝓘(ℝ, E2 × E3) 𝓘(ℝ, E2) ∞
      (fun p : E2 × E3 => p1MobInv (C ((φ₁).symm p.1)) (retr p.2)) (p1hk1P0 C) :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) (g := fun q : p1Conf3 × S2 => p1MobInv q.1 q.2)
      (f := fun p : E2 × E3 => (C ((φ₁).symm p.1), retr p.2)) _ (contMDiff_p1MobInv _)
      (h3.prodMk h2)
  have hc : ∀ q : S2, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (Subtype.val : S2 → E3) q :=
    fun q => contMDiff_coe_sphere (n := 2) (m := ∞) q
  have h5 := (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) _ (hc _) h1).prodMk_space
    (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) _ (hc _) h4)
  have hw : p1MobInv (C ((φ₁).symm (p1hk1P0 C).1)) (retr (p1hk1P0 C).2) ∈
      p1NLocImg ((φ₁).symm (p1hk1P0 C).1) := by
    rw [e0, p1hk1_base]
    have e1 : (φ₁).symm (p1hk1P0 C).1 = pt 1 := p1hk1_symm_self
    rw [e1]; exact p1lCen_ne (pt 1)
  exact ContDiffAt.comp (g := p1hk1V) _ (p1hk1V_smooth hw) (contMDiffAt_iff_contDiffAt.1 h5)

/-- The value `M_{C(e₁)}(e₁)` is reached from every point near `e₁`. -/
lemma p1hk1_reach {C : S2 → p1Conf3} (hC : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ C) :
    ∀ᶠ p : E2 × E3 in 𝓝 (p1hk1P0 C),
      p1MobInv (C ((φ₁).symm p.1)) (p1Mob (C (pt 1)) (pt 1)) ∈ p1NLocImg ((φ₁).symm p.1) := by
  have hc : Continuous fun q : S2 => p1lCen (q : E3) := continuous_iff_continuousAt.2 fun q =>
    ContinuousAt.comp (g := p1lCen) (contDiffAt_p1lCen q).continuousAt
      continuous_subtype_val.continuousAt
  have h2 : Continuous fun q : S2 => ((p1MobInv (C q) (p1Mob (C (pt 1)) (pt 1)) : S2) : E3) := by
    have h3 : Continuous fun q : S2 => ((C q, p1Mob (C (pt 1)) (pt 1)) : p1Conf3 × S2) :=
      hC.continuous.prodMk continuous_const
    have h4 : Continuous ((fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) ∘
        fun q : S2 => ((C q, p1Mob (C (pt 1)) (pt 1)) : p1Conf3 × S2)) :=
      contMDiff_p1MobInv.continuous.comp h3
    exact continuous_subtype_val.comp h4
  have h4 : Continuous fun q : S2 => 1 + inner ℝ (p1lCen (q : E3))
      ((p1MobInv (C q) (p1Mob (C (pt 1)) (pt 1)) : S2) : E3) :=
    continuous_const.add (hc.inner h2)
  have hs : Continuous fun p : E2 × E3 => (φ₁).symm p.1 :=
    p1hk1_symm_smooth.continuous.comp continuous_fst
  have h5 := (h4.comp hs).continuousAt.eventually_ne (x := p1hk1P0 C) (y := 0) (by
    change 1 + inner ℝ (p1lCen (((φ₁).symm (p1hk1P0 C).1 : S2) : E3))
      ((p1MobInv (C ((φ₁).symm (p1hk1P0 C).1)) (p1Mob (C (pt 1)) (pt 1)) : S2) : E3) ≠ 0
    rw [p1hk1_base]
    have e1 : (φ₁).symm (p1hk1P0 C).1 = pt 1 := p1hk1_symm_self
    rw [e1]; exact p1lCen_ne (pt 1))
  exact h5

/-- **The change of the section.**  Near `e₁`: for every `x` with `U_x(q) = M_{C(q)}(exp_q η_x(q))`
near `t = M_{C(e₁)}(e₁)` and `λ(q) ≠ 0` there is `c ∈ ℝ³`, `|c| ≤ K |t - U_x(q)| / |λ(q)|`, such
that the section `η_x + λ c` gives the value `t` at `q`. -/
theorem p1hk1_solve {C : S2 → p1Conf3} (hC : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ C) {l : S2 → ℝ}
    {b : E3 → EU 0} (hb : ∀ c, ∀ y : S2, ηe (b c) (Sum.inl y) = retrD y (l y • c)) :
    ∃ (K : ℝ) (N : Set (E2 × E3)), 0 ≤ K ∧ IsOpen N ∧ p1hk1P0 C ∈ N ∧
      ∀ (x : EU 0) (X : E2) (q t u : S2), (φ₁).symm X = q → t = p1Mob (C (pt 1)) (pt 1) →
        u = p1Mob (C q) (p1NPre p1NLoc (ηe x) (Sum.inl q)) → l q ≠ 0 →
        (X, (t : E3)) ∈ N → (X, (u : E3)) ∈ N →
        ∃ c : E3, ‖c‖ ≤ K * ‖(t : E3) - (u : E3)‖ / |l q| ∧
          p1Mob (C q) (p1NPre p1NLoc (ηe (x + b c)) (Sum.inl q)) = t := by
  obtain ⟨K, U, hU, hLip⟩ := ((p1hk1Ph_smooth hC).of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
  obtain ⟨N, hNs, hNo, hN⟩ := _root_.mem_nhds_iff.1 (inter_mem hU (p1hk1_reach hC))
  refine ⟨K, N, K.2, hNo, hN, fun x X q t u hq ht hu hl h1 h2 => ?_⟩
  have hlip := hLip.dist_le_mul _ (hNs h1).1 _ (hNs h2).1
  have himg : p1MobInv (C q) t ∈ p1NLocImg q := by
    have h := (hNs h1).2
    rw [← hq, ht]; exact h
  have e1 : p1hk1Ph C (X, (t : E3)) = p1hk1V ((q : E3), ((p1MobInv (C q) t : S2) : E3)) := by
    simp only [p1hk1Ph, retr_coe, hq]
  have e2 : p1hk1Ph C (X, (u : E3)) =
      p1hk1V ((q : E3), ((p1NPre p1NLoc (ηe x) (Sum.inl q) : S2) : E3)) := by
    have h3 : p1MobInv (C q) u = p1NPre p1NLoc (ηe x) (Sum.inl q) := by
      rw [hu, p1MobInv_p1Mob]
    simp only [p1hk1Ph, retr_coe, hq, h3]
  generalize p1hk1Ph C (X, (t : E3)) = a₁ at hlip e1
  generalize p1hk1Ph C (X, (u : E3)) = a₂ at hlip e2
  refine ⟨(l q)⁻¹ • (a₁ - a₂), ?_, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_eq_abs, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [dist_eq_norm, dist_eq_norm] at hlip
    refine hlip.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) K.2)
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  · have h4 : p1NLocInv q (p1NPre p1NLoc (ηe x) (Sum.inl q)) = ηe x (Sum.inl q) :=
      p1NLocInv_ex q _
    have e3 : ηe (x + b ((l q)⁻¹ • (a₁ - a₂))) (Sum.inl q) = p1NLocInv q (p1MobInv (C q) t) := by
      rw [p1NEta_add]
      change ηe x (Sum.inl q) + ηe (b _) (Sum.inl q) = _
      rw [hb, smul_smul, mul_inv_cancel₀ hl, one_smul, map_sub, e1, e2, ← p1hk1_inv_eq,
        ← p1hk1_inv_eq, h4]
      abel
    change p1Mob (C q) (p1NLoc.ex ⟨q, ηe (x + b _) (Sum.inl q)⟩) = t
    rw [e3, p1NLoc_ex_inv himg, p1Mob_p1MobInv]

end Solve

/-! ## 4. The derivative at `e₁` -/

section Nondeg

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD
local notation "φ₁" => extChartAt 𝓘(ℝ, E2) (pt 1 : S2)

/-- **The map on the main sphere** `U_x(y) = M_{C(y)}(exp_y(η_x(y)))`. -/
def p1hk1U (C : S2 → p1Conf3) (x : EU 0) (y : S2) : S2 :=
  p1Mob (C y) (p1NPre p1NLoc (ηe x) (Sum.inl y))

lemma p1hk1U_sigma (C : S2 → p1Conf3) (x : EU 0) :
    p1hk1U hA δ h0 hmono hD C x (pt 1) = p1Mob (C (pt 1)) (pt 1) := by
  have h1 := (p1NEta_spec hA δ h0 hmono hD x).2.2.2
  have h2 : p1NPre p1NLoc (ηe x) (Sum.inl (pt 1)) = pt 1 := by
    change p1NLoc.ex ⟨pt 1, ηe x (Sum.inl (pt 1))⟩ = pt 1
    rw [h1]; exact p1NLoc.ex_zero _
  rw [p1hk1U, h2]

/-- **The derivative at `e₁` is injective**, if for all points of the ball the value at `e₁` is
taken on a fixed disc only at `e₁`. -/
theorem p1hk1_nondeg (hδ0 : δ 0 < 2 * Real.pi) {C : S2 → p1Conf3}
    (hC : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ C) {r ε : ℝ} (hε : 0 < ε)
    (hsig : ∀ x : EU 0, ‖x‖ < r → ∀ z : S2, dist z (pt 1) ≤ ε →
      p1hk1U hA δ h0 hmono hD C x z = p1Mob (C (pt 1)) (pt 1) → z = pt 1)
    {x : EU 0} (hx : ‖x‖ < r)
    (hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hk1U hA δ h0 hmono hD C x) (pt 1)) :
    Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1hk1U hA δ h0 hmono hD C x) (pt 1)) := by
  set U := p1hk1U hA δ h0 hmono hD C x with hU
  set X₀ : E2 := φ₁ (pt 1 : S2) with hX₀
  have hX1 : (φ₁).symm X₀ = pt 1 := p1hk1_symm_self
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  by_contra hv0
  -- the readings in `ℝ³`
  have hs : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁).symm X₀ :=
    (p1hk1_symm_smooth X₀).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁) (pt 1 : S2) :=
    (contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt (by simp)
  have hι : ∀ q : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) q :=
    fun q => (contMDiff_coe_sphere (n := 2) (m := ∞) q).mdifferentiableAt (by simp)
  set v' : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁) (pt 1 : S2) v with hv'
  have hback : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁).symm X₀ v' = v := by
    have hs' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁).symm (φ₁ (pt 1 : S2)) := hs
    have h1 := mfderiv_comp (I' := 𝓘(ℝ, E2)) (pt 1 : S2) hs' hf
    have h2 : (φ₁).symm ∘ (φ₁) =ᶠ[𝓝 (pt 1 : S2)] id := by
      filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) (pt 1 : S2)] with y hy
      exact (φ₁).left_inv hy
    rw [h2.mfderiv_eq, mfderiv_id] at h1
    exact (congrArg (fun L : E2 →L[ℝ] E2 => L v) h1).symm
  -- the curve
  have hγ : HasFDerivAt (fun X : E2 => (((φ₁).symm X : S2) : E3))
      ((incD ((φ₁).symm X₀)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁).symm X₀)) X₀ := by
    have h := ((hι _).comp X₀ hs).hasMFDerivAt
    rw [mfderiv_comp X₀ (hι _) hs] at h
    exact hasMFDerivAt_iff_hasFDerivAt.1 h
  have hdU : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) U ((φ₁).symm X₀) := by rw [hX1]; exact hd
  have hg : HasFDerivAt (fun X : E2 => ((U ((φ₁).symm X) : S2) : E3))
      ((incD (U ((φ₁).symm X₀))).comp ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) U ((φ₁).symm X₀)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁).symm X₀))) X₀ := by
    have h1 := hdU.comp X₀ hs
    have h := ((hι _).comp X₀ h1).hasMFDerivAt
    rw [mfderiv_comp X₀ (hι _) h1, mfderiv_comp X₀ hdU hs] at h
    exact hasMFDerivAt_iff_hasFDerivAt.1 h
  set w₀ : E3 := incD (pt 1) v with hw₀
  have hw0 : w₀ ≠ 0 := fun h => hv0
    ((retrD_incD (pt 1) v).symm.trans ((congrArg (retrD (pt 1)) h).trans (map_zero _)))
  -- the two derivatives along `v'`
  have hline : HasDerivAt (fun τ : ℝ => X₀ + τ • v') v' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v').const_add X₀
  have hl0 : X₀ + (0 : ℝ) • v' = X₀ := by rw [zero_smul, add_zero]
  have hγ1 : HasDerivAt (fun τ : ℝ => (((φ₁).symm (X₀ + τ • v') : S2) : E3)) w₀ 0 := by
    have hγ' := hγ
    rw [← hl0] at hγ'
    have h := hγ'.comp_hasDerivAt (0 : ℝ) hline
    refine h.congr_deriv ?_
    rw [hl0]
    change incD ((φ₁).symm X₀) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁).symm X₀ v') = _
    rw [hback, hX1]
  have hg1 : HasDerivAt (fun τ : ℝ => ((U ((φ₁).symm (X₀ + τ • v')) : S2) : E3)) 0 0 := by
    have hg' := hg
    rw [← hl0] at hg'
    have h := hg'.comp_hasDerivAt (0 : ℝ) hline
    refine h.congr_deriv ?_
    rw [hl0]
    change incD (U ((φ₁).symm X₀)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) U ((φ₁).symm X₀)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (φ₁).symm X₀ v')) = 0
    have e : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) U ((φ₁).symm X₀) v = 0 := by rw [hX1]; exact hv
    rw [hback]
    exact (congrArg (incD (U ((φ₁).symm X₀))) e).trans (map_zero _)
  -- the function `λ`
  set l : S2 → ℝ := fun y => inner ℝ w₀ (y : E3) with hl
  have hlsm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ l := fun y =>
    ContMDiffAt.comp (I' := 𝓘(ℝ, E3)) (g := fun p : E3 => inner ℝ w₀ p) y
      (contDiff_const.inner ℝ contDiff_id).contMDiff.contMDiffAt
      (contMDiff_coe_sphere (n := 2) (m := ∞) y)
  have hl1 : l (pt 1) = 0 := by
    rw [hl]; dsimp only
    rw [real_inner_comm]; exact inner_incD (pt 1) v
  obtain ⟨b, B, hB, hbn, hb⟩ := p1hk1_exists_field hA δ h0 hmono hD hδ0 hlsm hl1
  obtain ⟨K, N, hK, hNo, hN, hsol⟩ := p1hk1_solve hA δ h0 hmono hD hC hb
  set t : S2 := p1Mob (C (pt 1)) (pt 1) with ht
  have hU1 : U (pt 1) = t := p1hk1U_sigma hA δ h0 hmono hD C x
  -- the slopes
  have hsl : Tendsto (fun τ : ℝ => τ⁻¹ * l ((φ₁).symm (X₀ + τ • v'))) (𝓝[≠] 0)
      (𝓝 (inner ℝ w₀ w₀)) := by
    have h1 : HasDerivAt (fun τ : ℝ => l ((φ₁).symm (X₀ + τ • v'))) (inner ℝ w₀ w₀) 0 := by
      have h := (innerSL ℝ w₀).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ1
      exact h
    have h2 := h1.tendsto_slope_zero
    refine h2.congr fun τ => ?_
    rw [zero_add, zero_smul, add_zero, hX1, hl1, sub_zero, smul_eq_mul]
  have hsg : Tendsto (fun τ : ℝ => ‖τ⁻¹ • ((t : E3) - ((U ((φ₁).symm (X₀ + τ • v')) : S2) : E3))‖)
      (𝓝[≠] 0) (𝓝 0) := by
    have h2 := hg1.tendsto_slope_zero.norm
    rw [norm_zero] at h2
    refine h2.congr fun τ => ?_
    rw [zero_add, zero_smul, add_zero, hX1, hU1, ← norm_neg, ← smul_neg, neg_sub]
  have hww : (0 : ℝ) < inner ℝ w₀ w₀ := real_inner_self_pos.2 hw0
  have hquot : Tendsto (fun τ : ℝ => B * (K * ‖τ⁻¹ • ((t : E3) -
      ((U ((φ₁).symm (X₀ + τ • v')) : S2) : E3))‖ / |τ⁻¹ * l ((φ₁).symm (X₀ + τ • v'))|))
      (𝓝[≠] 0) (𝓝 0) := by
    have h := ((hsg.const_mul K).div hsl.abs (abs_pos.2 hww.ne').ne').const_mul B
    simpa using h
  -- a small `τ`
  have hlc : Continuous fun τ : ℝ => X₀ + τ • v' := by fun_prop
  have hqc : Continuous fun τ : ℝ => (φ₁).symm (X₀ + τ • v') :=
    p1hk1_symm_smooth.continuous.comp hlc
  have h1 : ∀ᶠ τ : ℝ in 𝓝[≠] 0, (X₀ + τ • v', (t : E3)) ∈ N := by
    refine nhdsWithin_le_nhds ?_
    refine (hlc.prodMk continuous_const).continuousAt.preimage_mem_nhds (hNo.mem_nhds ?_)
    change (X₀ + (0 : ℝ) • v', (t : E3)) ∈ N
    rw [hl0]; exact hN
  have h2 : ∀ᶠ τ : ℝ in 𝓝[≠] 0,
      (X₀ + τ • v', ((U ((φ₁).symm (X₀ + τ • v')) : S2) : E3)) ∈ N := by
    refine nhdsWithin_le_nhds ?_
    refine (hlc.continuousAt.prodMk hg1.continuousAt).preimage_mem_nhds (hNo.mem_nhds ?_)
    change (X₀ + (0 : ℝ) • v', ((U ((φ₁).symm (X₀ + (0 : ℝ) • v')) : S2) : E3)) ∈ N
    rw [hl0, hX1, hU1]; exact hN
  have h3 : ∀ᶠ τ : ℝ in 𝓝[≠] 0, dist ((φ₁).symm (X₀ + τ • v')) (pt 1) ≤ ε := by
    refine nhdsWithin_le_nhds ?_
    refine hqc.continuousAt.preimage_mem_nhds (closedBall_mem_nhds_of_mem ?_)
    rw [hl0, hX1]; exact mem_ball_self hε
  have h4 : ∀ᶠ τ : ℝ in 𝓝[≠] 0, 0 < τ⁻¹ * l ((φ₁).symm (X₀ + τ • v')) :=
    hsl.eventually (lt_mem_nhds hww)
  have h5 := hquot.eventually (gt_mem_nhds (sub_pos.2 hx))
  obtain ⟨τ, k1, k2, k3, k4, k5, k6⟩ := (h1.and (h2.and (h3.and (h4.and
    (h5.and self_mem_nhdsWithin))))).exists
  have hτ : τ ≠ 0 := k6
  set q := (φ₁).symm (X₀ + τ • v') with hq
  have hlq : l q ≠ 0 := fun h => by rw [h, mul_zero] at k4; exact lt_irrefl _ k4
  obtain ⟨c, hc, hval⟩ := hsol x (X₀ + τ • v') q t (U q) rfl rfl rfl hlq k1 k2
  have hcn : ‖b c‖ < r - ‖x‖ := by
    refine (hbn c).trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hc.trans (le_of_eq ?_)) hB)
      k5)
    rw [norm_smul, abs_mul, norm_inv, Real.norm_eq_abs, abs_inv]
    have hτ' : |τ| ≠ 0 := abs_ne_zero.2 hτ
    have hl' : |l q| ≠ 0 := abs_ne_zero.2 hlq
    field_simp
  have hq1 := hsig (x + b c) ((norm_add_le _ _).trans_lt (by linarith)) q k3 hval
  exact hlq (by rw [hq1]; exact hl1)

end Nondeg

end GWMemoir
