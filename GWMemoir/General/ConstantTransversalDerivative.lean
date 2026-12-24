import GWMemoir.General.CoreParametrixOperator
import GWMemoir.General.IndexOperatorSections
import GWMemoir.General.FiniteAutHolomorphic
import GWMemoir.General.DeformationFamily

/-!
# The derivative of the Cauchy–Riemann section at a constant map

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), §4.4, formula (4.13), and Theorem 1.12 (evaluation at the constant maps).

Let `exp_u(k)` be constant near a point `y`, with the value `q`. Then the derivative of the Cauchy–Riemann section
`η ↦ Γ⁻¹ ∘ ½ [T(exp_u η) + J ∘ T(exp_u η) ∘ j'] ∘ δ⁻¹` at `k` in the direction `v` is, at the point `y`,
`Γ⁻¹ ∘ ½ [Tξ + J(q) ∘ Tξ ∘ j'] ∘ δ⁻¹`, where `ξ(z) = T exp_{u(z)}(k(z)) v(z)` is a function with values in the fixed
space `T_qQ`. The terms of second order of `exp` cancel by the symmetry of the second derivative.

## Main results

* `fibreDer`: the function `ξ`;
* `hasDerivAt_factor`: the derivative of `ε ↦ T(p₀ + ε p₁)(h₀ + ε h₁)` for maps `T(p)` which factor through `Dg(p)`,
  with `Dg(p₀) h₀ = 0`;
* **`crDer_of_expMap_const`**, **`crDer_of_expMap_eq`**: the formula;
* `comm_of_crDer_eq_zero`: where the derivative vanishes `ξ` is holomorphic from `(S, j')` to `(T_qQ, J(q))`;
* **`eq_of_comm`**: a holomorphic function with values in `(T_qQ, J(q))` on a connected closed surface is constant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas _root_.GWMemoir.P1soHolChart LocalAddition

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-! ## 1. Maps which factor through a derivative -/

section Calculus

variable {V F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The derivative of `ε ↦ T(p₀ + ε p₁)(h₀ + ε h₁)`** where `T(p) = S(p) ∘ Dg(p)` and `Dg(p₀) h₀ = 0`. -/
theorem hasDerivAt_factor {g : V → F} {p₀ : V} (hg : ContDiffAt ℝ 2 g p₀) {T : V → V →L[ℝ] G}
    {S : V → F →L[ℝ] G} (hS : DifferentiableAt ℝ S p₀) (hT : ∀ᶠ p in 𝓝 p₀, T p = (S p).comp (fderiv ℝ g p))
    (p₁ h₁ : V) {h₀ : V} (h0 : fderiv ℝ g p₀ h₀ = 0) :
    HasDerivAt (fun ε : ℝ => T (p₀ + ε • p₁) (h₀ + ε • h₁))
      (S p₀ (fderiv ℝ (fderiv ℝ g) p₀ p₁ h₀ + fderiv ℝ g p₀ h₁)) 0 := by
  have hl : ∀ a b : V, HasDerivAt (fun ε : ℝ => a + ε • b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  have e0 : p₀ + (0 : ℝ) • p₁ = p₀ := by simp
  have hD : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) p₀) (p₀ + (0 : ℝ) • p₁) := by
    rw [e0]
    exact ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hS' : HasFDerivAt S (fderiv ℝ S p₀) (p₀ + (0 : ℝ) • p₁) := by rw [e0]; exact hS.hasFDerivAt
  have a1 : HasDerivAt (fun ε : ℝ => fderiv ℝ g (p₀ + ε • p₁)) (fderiv ℝ (fderiv ℝ g) p₀ p₁) 0 :=
    hD.comp_hasDerivAt (0 : ℝ) (hl p₀ p₁)
  have a2 : HasDerivAt (fun ε : ℝ => S (p₀ + ε • p₁)) (fderiv ℝ S p₀ p₁) 0 :=
    hS'.comp_hasDerivAt (0 : ℝ) (hl p₀ p₁)
  have h1 : HasDerivAt (fun ε : ℝ => fderiv ℝ g (p₀ + ε • p₁) (h₀ + ε • h₁))
      (fderiv ℝ (fderiv ℝ g) p₀ p₁ h₀ + fderiv ℝ g p₀ h₁) 0 := by
    have := a1.clm_apply (hl h₀ h₁)
    simpa only [zero_smul, add_zero] using this
  have h2 : HasDerivAt (fun ε : ℝ => S (p₀ + ε • p₁) (fderiv ℝ g (p₀ + ε • p₁) (h₀ + ε • h₁)))
      (S p₀ (fderiv ℝ (fderiv ℝ g) p₀ p₁ h₀ + fderiv ℝ g p₀ h₁)) 0 := by
    have := a2.clm_apply h1
    simpa only [zero_smul, add_zero, h0, map_zero, zero_add] using this
  refine h2.congr_of_eventuallyEq ?_
  have h3 : Tendsto (fun ε : ℝ => p₀ + ε • p₁) (𝓝 0) (𝓝 p₀) := by
    have := (hl p₀ p₁).continuousAt.tendsto; rwa [e0] at this
  filter_upwards [h3.eventually hT] with ε hε
  exact congrArg (fun A : V →L[ℝ] G => A (h₀ + ε • h₁)) hε

/-- **The derivative of `z ↦ Dg(P(z)) R(z)`** when `g ∘ P` is constant near the point: `D²g(R, DP e) + Dg(DR e)`. -/
theorem hasFDerivAt_fderiv_apply {g : V → F} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {P R : W → V}
    {z₀ : W} (hg : ContDiffAt ℝ 2 g (P z₀)) {P' R' : W →L[ℝ] V} (hP : HasFDerivAt P P' z₀)
    (hR : HasFDerivAt R R' z₀) :
    ∃ K : W →L[ℝ] F, HasFDerivAt (fun z => fderiv ℝ g (P z) (R z)) K z₀ ∧
      ∀ e, K e = fderiv ℝ (fderiv ℝ g) (P z₀) (R z₀) (P' e) + fderiv ℝ g (P z₀) (R' e) := by
  have hD : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (P z₀)) (P z₀) :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h1 := (hD.comp z₀ hP).clm_apply hR
  refine ⟨_, h1, fun e => ?_⟩
  have hs : IsSymmSndFDerivAt ℝ g (P z₀) := hg.isSymmSndFDerivAt (by simp)
  have h2 := hs.eq (R z₀) (P' e)
  rw [h2]
  simp [add_comm]

end Calculus

/-! ## 2. The formula -/

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)

variable (u) in
/-- `ξ(z) = T exp_{u(z)}(k(z)) v(z)`. -/
def fibreDer (k v : Section E X) : X.S → E := fun z => L.dex (u z) (k z) (v z)

/-- `Tψ' ∘ T(exp)` is the derivative of `exp` read in two charts. -/
private lemma fderiv_ex {ψ ψ' : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {p : E × E} (h1 : p.1 ∈ ψ.target) (hO : tvec ψ p ∈ L.O)
    (h2 : L.ex (tvec ψ p) ∈ ψ'.source) :
    ContDiffAt ℝ ∞ (fun p => ψ' (L.ex (tvec ψ p))) p ∧
      ∀ v, fderiv ℝ (fun p => ψ' (L.ex (tvec ψ p))) p v = rd ψ' (L.ex (tvec ψ p)) (dexAt L ψ p v) := by
  have h3 : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (fun p => L.ex (tvec ψ p)) p :=
    ContMDiffAt.comp (g := L.ex) p (contMDiffAt_ex_of_mem L hO) (contMDiffAt_tvec hψ h1)
  refine ⟨(((isSmoothChart_of_mem_maximalAtlas hψ').contMDiffAt h2).comp p h3).contDiffAt, fun v => ?_⟩
  have h4 := dAt_comp (g := ψ') (f := fun p => L.ex (tvec ψ p))
    ((isSmoothChart_of_mem_maximalAtlas hψ').mdiff h2) (h3.mdifferentiableAt (by simp))
  rw [dAt_eq_fderiv] at h4
  exact congrArg (fun T : E × E →L[ℝ] E => T v) h4

private lemma isUnit_rd {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {q : Q}
    (hq : q ∈ ψ.source) : IsUnit (rd ψ q) ∧ IsUnit (rdInv ψ q) := by
  have h1 : rd ψ q * rdInv ψ q = 1 := ContinuousLinearMap.ext fun v => rd_rdInv hψ hq v
  have h2 : rdInv ψ q * rd ψ q = 1 := ContinuousLinearMap.ext fun v => rdInv_rd hψ hq v
  exact ⟨⟨⟨_, _, h1, h2⟩, rfl⟩, ⟨⟨_, _, h2, h1⟩, rfl⟩⟩

private lemma inv_transport_congr' (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)
    (t : TangentBundle 𝓘(ℝ, E) Q) {q : Q} {w : E}
    (h : t = (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q)) (b : E) : Ring.inverse (L.transport J t.proj t.2) b =
      Ring.inverse (L.transport J q w) b := by subst h; rfl

variable {J L} {j' : AlmostComplexStructure E2 X.S} {k v : Section E X} {y : X.S} {q : Q}
  {φ : OpenPartialHomeomorph X.S ℂ} {ψ : OpenPartialHomeomorph Q E}

set_option maxHeartbeats 1600000 in -- the readings are unfolded
/-- **The derivative of the Cauchy–Riemann section at a section `k` with `exp_u(k) = q` near `y`** is
`Γ⁻¹ ∘ ½ [Tξ + J(q) ∘ Tξ ∘ j'] ∘ δ⁻¹`, with `ξ(z) = T exp_{u(z)}(k(z)) v(z)`. -/
theorem crDer_of_expMap_const (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hφ : P1soHolChart X φ)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hy : y ∈ φ.source) (hyn : y ∉ nodalPts X)
    (huy : u y ∈ ψ.source) (hO : vecAt u k y ∈ transportUnits L J) (hdex : IsUnit (L.dex (u y) (k y)))
    (hk : DifferentiableAt ℝ (fun z => secRead u ψ k (φ.symm z)) (φ y))
    (hv : DifferentiableAt ℝ (fun z => secRead u ψ v (φ.symm z)) (φ y))
    (hq : ∀ᶠ z in 𝓝 y, expMap L u k z = q) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fibreDer u L k v) y ∧
      ∀ c : ℂ, crDer u J L j' k v y (Dsymm φ (φ y) c) =
        Ring.inverse (L.transport J (u y) (k y)) ((1 / 2 : ℝ) •
          ((dAt (fibreDer u L k v) y : E2 →L[ℝ] E) (Dsymm φ (φ y) (strRead φ j' y c)) +
            J.J q ((dAt (fibreDer u L k v) y : E2 →L[ℝ] E) (Dsymm φ (φ y) (strRead φ j' y (Complex.I * c)))))) := by
  classical
  set χ : OpenPartialHomeomorph Q E := chartAt E q with hχdef
  have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem q
  have hqχ : q ∈ χ.source := mem_chart_source E q
  set g : E × E → E := fun p => χ (L.ex (tvec ψ p)) with hg
  set U : ℂ → E := fun z => ψ (u (φ.symm z)) with hU
  set K : ℂ → E := fun z => secRead u ψ k (φ.symm z) with hK
  set C : ℂ → E := fun z => secRead u ψ v (φ.symm z) with hC
  set p₀ : E × E := (ψ (u y), secRead u ψ k y) with hp₀
  have hφy : φ.symm (φ y) = y := φ.left_inv hy
  have hP0 : (U (φ y), K (φ y)) = p₀ := by simp only [hU, hK, hφy, hp₀]
  have hC0 : C (φ y) = secRead u ψ v y := by simp only [hC, hφy]
  have hUd : DifferentiableAt ℝ U (φ y) := by
    have hsm : SmoothNear (fun z => ψ (u z)) y := by
      filter_upwards [eventually_source hu.continuous huy] with z hz
      exact ((isSmoothChart_of_mem_maximalAtlas hψ).contMDiffAt hz).comp z (hu z)
    exact (hsm.read hφ hy).self_of_nhds.differentiableAt (by simp)
  have hcrd : p₀ ∈ crDom J L ψ := mem_crDom_of hψ huy hO
  have htv0 : tvec ψ p₀ = vecAt u k y := tvec_read hψ huy _
  have hex0 : L.ex (tvec ψ p₀) = q := by rw [htv0]; exact hq.self_of_nhds
  have hgat : ∀ p : E × E, p ∈ crDom J L ψ → L.ex (tvec ψ p) ∈ χ.source → ContDiffAt ℝ ∞ g p ∧
      ∀ v, fderiv ℝ g p v = rd χ (L.ex (tvec ψ p)) (dexAt L ψ p v) := fun p h1 h2 =>
    fderiv_ex L hψ hχ h1.1 h1.2.1 h2
  obtain ⟨hg0, hdg0⟩ := hgat p₀ hcrd (by rw [hex0]; exact hqχ)
  rw [hex0] at hdg0
  -- the points of `S` near `y`
  have hnear : ∀ᶠ z in 𝓝 y, z ∈ φ.source ∧ u z ∈ ψ.source ∧ expMap L u k z = q ∧ vecAt u k z ∈ L.O := by
    have h1 : ContinuousAt (fun z => (φ z)) y := φ.continuousAt hy
    have h2 : ContinuousAt (fun z => ((U z, K z) : E × E)) (φ y) := hUd.continuousAt.prodMk hk.continuousAt
    have h3 : ∀ᶠ z in 𝓝 y, (U (φ z), K (φ z)) ∈ crDom J L ψ :=
      (h2.comp_of_eq h1 rfl).preimage_mem_nhds (by
        change _ ∈ 𝓝 (U (φ y), K (φ y)); rw [hP0]; exact crDom_mem_nhds hψ hcrd)
    filter_upwards [φ.open_source.mem_nhds hy, eventually_source hu.continuous huy, hq, h3] with z a b c d
    refine ⟨a, b, c, ?_⟩
    have := d.2.1
    simp only [hU, hK, φ.left_inv a] at this
    rwa [secRead, tvec_read hψ b] at this
  -- the function `g` along the map
  have hP : HasFDerivAt (fun z => ((U z, K z) : E × E)) ((fderiv ℝ U (φ y)).prod (fderiv ℝ K (φ y))) (φ y) :=
    hUd.hasFDerivAt.prodMk hk.hasFDerivAt
  have hR : HasFDerivAt (fun z => (((0 : E), C z) : E × E)) ((0 : ℂ →L[ℝ] E).prod (fderiv ℝ C (φ y))) (φ y) :=
    (hasFDerivAt_const (0 : E) (φ y)).prodMk hv.hasFDerivAt
  have hsymm : Tendsto φ.symm (𝓝 (φ y)) (𝓝 y) := by
    have := φ.continuousAt_symm (φ.map_source hy)
    rwa [ContinuousAt, hφy] at this
  have hgP : (fun z => g (U z, K z)) =ᶠ[𝓝 (φ y)] fun _ => χ q := by
    filter_upwards [hsymm.eventually hnear] with z hz
    change χ (L.ex (tvec ψ (ψ (u (φ.symm z)), rd ψ (u (φ.symm z)) (k (φ.symm z))))) = χ q
    rw [tvec_read hψ hz.2.1]
    exact congrArg χ hz.2.2.1
  have hker : ∀ c, fderiv ℝ g p₀ (fderiv ℝ U (φ y) c, fderiv ℝ K (φ y) c) = 0 := fun c => by
    have h1 : HasFDerivAt g (fderiv ℝ g p₀) (U (φ y), K (φ y)) := by
      rw [hP0]; exact (hg0.differentiableAt (by simp)).hasFDerivAt
    have h2 := (h1.comp (φ y) hP).unique ((hasFDerivAt_const (χ q) (φ y)).congr_of_eventuallyEq hgP)
    exact congrArg (fun T : ℂ →L[ℝ] E => T c) h2
  obtain ⟨D, hD, hDe⟩ := hasFDerivAt_fderiv_apply (g := g) (P := fun z => (U z, K z)) (R := fun z => (0, C z))
    (z₀ := φ y) (by rw [hP0]; exact hg0.of_le (WithTop.coe_le_coe.2 le_top)) hP hR
  simp only [hP0, hC0] at hDe
  -- `ξ` in the chart
  have hξ : fibreDer u L k v =ᶠ[𝓝 y] fun z => rdInv χ q (fderiv ℝ g (U (φ z), K (φ z)) (0, C (φ z))) := by
    have h2 : ContinuousAt (fun z => ((U z, K z) : E × E)) (φ y) := hUd.continuousAt.prodMk hk.continuousAt
    have h3 : ∀ᶠ z in 𝓝 y, (U (φ z), K (φ z)) ∈ crDom J L ψ :=
      (h2.comp_of_eq (φ.continuousAt hy) rfl).preimage_mem_nhds (by
        change _ ∈ 𝓝 (U (φ y), K (φ y)); rw [hP0]; exact crDom_mem_nhds hψ hcrd)
    filter_upwards [hnear, h3] with z hz h3z
    have e1 : U (φ z) = ψ (u z) := by simp only [hU, φ.left_inv hz.1]
    have e2 : K (φ z) = rd ψ (u z) (k z) := by simp only [hK, φ.left_inv hz.1]; rfl
    have e3 : C (φ z) = rd ψ (u z) (v z) := by simp only [hC, φ.left_inv hz.1]; rfl
    have e4 : L.ex (tvec ψ (ψ (u z), rd ψ (u z) (k z))) = q := by
      rw [tvec_read hψ hz.2.1]; exact hz.2.2.1
    rw [e1, e2] at h3z ⊢
    rw [e3, (hgat _ h3z (by rw [e4]; exact hqχ)).2, e4, rdInv_rd hχ hqχ, dexAt_inr hψ hz.2.1 hz.2.2.2]
    rfl
  have hφd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y := hφ.mdiff hy
  have hDm : HasFDerivAt (fun z => rdInv χ q (fderiv ℝ g (U z, K z) (0, C z))) ((rdInv χ q).comp D) (φ y) :=
    (rdInv χ q).hasFDerivAt.comp (φ y) hD
  have hξd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fibreDer u L k v) y :=
    (MDifferentiableAt.comp (g := fun z => rdInv χ q (fderiv ℝ g (U z, K z) (0, C z))) y
      hDm.differentiableAt.mdifferentiableAt hφd).congr_of_eventuallyEq hξ
  have hφD : ∀ c, (dAt φ y : E2 →L[ℝ] ℂ) (Dsymm φ (φ y) c) = c := fun c => by
    have := hφ.D_Dsymm (φ.map_source hy) c
    rw [hφy] at this; exact this
  have hξD : ∀ c, (dAt (fibreDer u L k v) y : E2 →L[ℝ] E) (Dsymm φ (φ y) c) = rdInv χ q (D c) := fun c => by
    have h1 := dAt_comp (g := fun z => rdInv χ q (fderiv ℝ g (U z, K z) (0, C z))) (f := φ)
      hDm.differentiableAt.mdifferentiableAt hφd
    rw [dAt_congr hξ, h1, ContinuousLinearMap.comp_apply, hφD, dAt_eq_fderiv, hDm.fderiv]; rfl
  refine ⟨hξd, fun c => ?_⟩
  -- the factorization of the coefficients
  let A : E × E → E →L[ℝ] E := fun p => (fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ E E)
  have hAc : ContDiffAt ℝ ∞ A p₀ := (hg0.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
  have hAu : IsUnit (A p₀) := by
    have e : A p₀ = rd χ q * (L.dex (u y) (k y) * rdInv ψ (u y)) := ContinuousLinearMap.ext fun b => by
      change fderiv ℝ g p₀ (0, b) = rd χ q (L.dex (u y) (k y) (rdInv ψ (u y) b))
      rw [hdg0, ← dexAt_inr hψ huy hO.1, rd_rdInv hψ huy]; rfl
    rw [e]
    exact (isUnit_rd hχ hqχ).1.mul (hdex.mul (isUnit_rd hψ huy).2)
  have hAi : ContDiffAt ℝ ∞ (fun p => Ring.inverse (A p)) p₀ := by
    obtain ⟨w, hw⟩ := hAu
    have h2 : ContDiffAt ℝ ∞ Ring.inverse (A p₀) := by
      have := contDiffAt_ringInverse ℝ (n := ∞) w
      rwa [hw] at this
    exact ContDiffAt.comp (g := Ring.inverse) (f := A) p₀ h2 hAc
  have hAuv : ∀ᶠ p in 𝓝 p₀, p ∈ crDom J L ψ ∧ L.ex (tvec ψ p) ∈ χ.source ∧ IsUnit (A p) := by
    have h1 : ContinuousAt (fun p => L.ex (tvec ψ p)) p₀ :=
      (ContMDiffAt.comp (g := L.ex) p₀ (contMDiffAt_ex_of_mem L hcrd.2.1)
        (contMDiffAt_tvec hψ hcrd.1)).continuousAt
    filter_upwards [crDom_mem_nhds hψ hcrd,
      h1.preimage_mem_nhds (χ.open_source.mem_nhds (by rw [hex0]; exact hqχ)),
      hAc.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hAu)] with p a b c using ⟨a, b, c⟩
  have hfac : ∀ T : E × E → E × E →L[ℝ] E, (∀ p x x', dexAt L ψ p x = dexAt L ψ p x' → T p x = T p x') →
      ∀ᶠ p in 𝓝 p₀, T p = (((T p).comp (ContinuousLinearMap.inr ℝ E E)).comp (Ring.inverse (A p))).comp
        (fderiv ℝ g p) := fun T hT => by
    filter_upwards [hAuv] with p ⟨h1, h2, h3⟩
    refine ContinuousLinearMap.ext fun x => hT p _ _ ?_
    have h4 : A p (Ring.inverse (A p) (fderiv ℝ g p x)) = fderiv ℝ g p x :=
      congrArg (fun T : E →L[ℝ] E => T (fderiv ℝ g p x)) (Ring.mul_inverse_cancel _ h3)
    have h5 : fderiv ℝ g p (0, Ring.inverse (A p) (fderiv ℝ g p x)) = fderiv ℝ g p x := h4
    rw [(hgat p h1 h2).2, (hgat p h1 h2).2] at h5
    have h6 := rd_injective hχ h2 h5
    rw [← (hgat p h1 h2).2] at h6
    exact h6.symm
  have hcF : ∀ p x, crFst J L ψ p x = (1 / 2 : ℝ) • rd ψ (ψ.symm p.1)
      (Ring.inverse (trAt J L ψ p) (dexAt L ψ p x)) := fun p x => rfl
  have hcS : ∀ p x, crSnd J L ψ p x = (1 / 2 : ℝ) • rd ψ (ψ.symm p.1)
      (Ring.inverse (trAt J L ψ p) (J.J (L.ex (tvec ψ p)) (dexAt L ψ p x))) := fun p x => rfl
  have hval : ∀ (T : E × E → E × E →L[ℝ] E) (M : E → E), (∀ x, T p₀ x = M (dexAt L ψ p₀ x)) → ∀ e : E,
      ((T p₀).comp (ContinuousLinearMap.inr ℝ E E)).comp (Ring.inverse (A p₀)) e = M (rdInv χ q e) := by
    intro T M hT e
    have h4 : A p₀ (Ring.inverse (A p₀) e) = e :=
      congrArg (fun T : E →L[ℝ] E => T e) (Ring.mul_inverse_cancel _ hAu)
    have h5 : fderiv ℝ g p₀ (0, Ring.inverse (A p₀) e) = e := h4
    rw [hdg0] at h5
    change T p₀ (0, Ring.inverse (A p₀) e) = _
    rw [hT, ← h5, rdInv_rd hχ hqχ, h5]
  have hTd : ∀ T : E × E → E × E →L[ℝ] E, ContDiffAt ℝ ∞ T p₀ → DifferentiableAt ℝ
      (fun p => ((T p).comp (ContinuousLinearMap.inr ℝ E E)).comp (Ring.inverse (A p))) p₀ := fun T hT =>
    ((hT.clm_comp contDiffAt_const).clm_comp hAi).differentiableAt (by simp)
  -- the derivative of the reading
  set p₁ : E × E := (0, secRead u ψ v y) with hp₁
  have hline : ∀ (T : E × E → E × E →L[ℝ] E) (M : E → E), ContDiffAt ℝ ∞ T p₀ →
      (∀ p x x', dexAt L ψ p x = dexAt L ψ p x' → T p x = T p x') → (∀ x, T p₀ x = M (dexAt L ψ p₀ x)) →
      ∀ c, HasDerivAt (fun ε : ℝ => T (p₀ + ε • p₁)
        ((fderiv ℝ U (φ y) c, fderiv ℝ K (φ y) c) + ε • ((0, fderiv ℝ C (φ y) c) : E × E)))
        (M ((dAt (fibreDer u L k v) y : E2 →L[ℝ] E) (Dsymm φ (φ y) c))) 0 := by
    intro T M h1 h2 h3 c
    have h4 := hasDerivAt_factor (hg0.of_le (WithTop.coe_le_coe.2 le_top)) (hTd T h1) (hfac T h2) p₁
      (0, fderiv ℝ C (φ y) c) (hker c)
    rw [hval T M h3] at h4
    rw [hξD, hDe]
    exact h4
  have hinvT : ∀ b : E, Ring.inverse (trAt J L ψ p₀) b = Ring.inverse (L.transport J (u y) (k y)) b := fun b =>
    inv_transport_congr' J L (tvec ψ p₀) htv0 b
  have hψy : ψ.symm p₀.1 = u y := ψ.left_inv huy
  have hF := hline (crFst J L ψ) (fun e => (1 / 2 : ℝ) • rd ψ (u y) (Ring.inverse (L.transport J (u y) (k y)) e))
    (contDiffAt_crFst hψ hcrd) (fun p x x' h => by rw [hcF, hcF, h])
    (fun x => by rw [hcF, hinvT, hψy])
  have hS := hline (crSnd J L ψ)
    (fun e => (1 / 2 : ℝ) • rd ψ (u y) (Ring.inverse (L.transport J (u y) (k y)) (J.J q e)))
    (contDiffAt_crSnd hψ hcrd) (fun p x x' h => by rw [hcS, hcS, h])
    (fun x => by rw [hcS, hinvT, hψy, hex0])
  have hdom : ∀ᶠ ε : ℝ in 𝓝 0, vecAt u (k + ε • v) y ∈ L.O := by
    have h1 : Tendsto (fun ε : ℝ => p₀ + ε • p₁) (𝓝 0) (𝓝 p₀) := by
      have : Continuous fun ε : ℝ => p₀ + ε • p₁ := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [h1.eventually (crDom_mem_nhds hψ hcrd)] with ε hε
    have h3 := hε.2.1
    have e : p₀ + ε • p₁ = (ψ (u y), rd ψ (u y) ((k + ε • v) y)) := by
      refine Prod.ext (by simp [hp₀, hp₁]) ?_
      simp [hp₀, hp₁, secRead]
    rw [e, tvec_read hψ huy] at h3
    exact h3
  have hread : ∀ c, HasDerivAt
      (fun ε : ℝ => rd ψ (u y) (crSection u J L j' (k + ε • v) y (Dsymm φ (φ y) c)))
      ((1 / 2 : ℝ) • rd ψ (u y) (Ring.inverse (L.transport J (u y) (k y))
          ((dAt (fibreDer u L k v) y : E2 →L[ℝ] E) (Dsymm φ (φ y) (strRead φ j' y c)))) +
        (1 / 2 : ℝ) • rd ψ (u y) (Ring.inverse (L.transport J (u y) (k y))
          (J.J q ((dAt (fibreDer u L k v) y : E2 →L[ℝ] E)
            (Dsymm φ (φ y) (strRead φ j' y (Complex.I * c))))))) 0 := fun c => by
    refine ((hF (strRead φ j' y c)).add (hS (strRead φ j' y (Complex.I * c)))).congr_of_eventuallyEq ?_
    filter_upwards [hdom] with ε hε
    obtain ⟨h1, h2⟩ := jetRead_add_smul hk hv ε
    rw [crSection_read hu hφ hψ hy hyn huy h2 hε c]
    have h3 : secRead u ψ (k + ε • v) y = secRead u ψ k y + ε • secRead u ψ v y := congrArg Prod.fst h1
    have h4 : fderiv ℝ (fun z => secRead u ψ (k + ε • v) (φ.symm z)) (φ y) =
        fderiv ℝ K (φ y) + ε • fderiv ℝ C (φ y) := congrArg Prod.snd h1
    have h5 : ((ψ (u y), secRead u ψ (k + ε • v) y) : E × E) = p₀ + ε • p₁ := by
      rw [h3]; exact Prod.ext (by simp [hp₀, hp₁]) (by simp [hp₀, hp₁])
    have h6 : ∀ b, ((fderiv ℝ U (φ y) b, fderiv ℝ (fun z => secRead u ψ (k + ε • v) (φ.symm z)) (φ y) b) : E × E) =
        (fderiv ℝ U (φ y) b, fderiv ℝ K (φ y) b) + ε • ((0, fderiv ℝ C (φ y) b) : E × E) := fun b => by
      rw [h4]; exact Prod.ext (by simp) (by simp)
    rw [h5]
    change crFst J L ψ (p₀ + ε • p₁) (fderiv ℝ U (φ y) _, _) + crSnd J L ψ (p₀ + ε • p₁) (fderiv ℝ U (φ y) _, _) = _
    rw [h6, h6]
    rfl
  -- the reconstruction from the value on one vector
  let JJ : ComplexAlong (E := E) u := ComplexAlong.of J hu
  let R : E →L[ℝ] (E2 →L[ℝ] E) := (reconL φ y 1 (JJ.J y)).comp (rdInv ψ (u y))
  have e : ∀ ε : ℝ, crSection u J L j' (k + ε • v) y =
      R (rd ψ (u y) (crSection u J L j' (k + ε • v) y (Dsymm φ (φ y) 1))) := fun ε => by
    change _ = reconL φ y 1 (JJ.J y) (rdInv ψ (u y) (rd ψ (u y) _))
    rw [rdInv_rd hψ huy]
    exact (recon_eq (JJ := JJ) hφ hy one_ne_zero (crSection_anti j' _ y)).symm
  have hd : DifferentiableAt ℝ (fun ε : ℝ => crSection u J L j' (k + ε • v) y) 0 :=
    ((R.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hread 1)).congr_of_eventuallyEq
      (Eventually.of_forall e)).differentiableAt
  let T : (E2 →L[ℝ] E) →L[ℝ] E :=
    (rd ψ (u y)).comp (ContinuousLinearMap.apply ℝ E (Dsymm φ (φ y) c))
  have h7 : rd ψ (u y) (crDer u J L j' k v y (Dsymm φ (φ y) c)) = _ :=
    (T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd.hasDerivAt).unique (hread c)
  refine rd_injective hψ huy (h7.trans ?_)
  rw [map_smul, map_add, map_smul, map_add, smul_add]

/-! ## 3. Constant maps -/

/-- **The derivative of the Cauchy–Riemann section at a section `k` with `exp_u(k) = q`.** -/
theorem crDer_of_expMap_eq (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hk : IsCoreSection J L u k)
    (hq : ∀ z, expMap L u k z = q) (hyn : y ∉ nodalPts X) (hv : CROperator.DiffSec u v y) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fibreDer u L k v) y ∧
      ∀ t : E2, crDer u J L j' k v y t = Ring.inverse (L.transport J (u y) (k y)) ((1 / 2 : ℝ) •
        ((dAt (fibreDer u L k v) y : E2 →L[ℝ] E) (Ring.inverse (deltaMap X j' y) t) +
          J.J q ((dAt (fibreDer u L k v) y : E2 →L[ℝ] E) (j'.J y (Ring.inverse (deltaMap X j' y) t))))) := by
  obtain ⟨φ, hφ, hy, -⟩ := p1so_exists_holChart X y
  have hψ : chartAt E (u y) ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem (u y)
  have huy : u y ∈ (chartAt E (u y)).source := mem_chart_source E (u y)
  have h := crDer_of_expMap_const (J := J) (L := L) (j' := j') (k := k) (v := v) hu hφ hψ hy hyn huy (hk.units y) (hk.dex y)
    (((hk.smoothNear_read hu hψ huy).read hφ hy).self_of_nhds.differentiableAt (by simp))
    (hv φ hφ hy _ hψ huy) (Eventually.of_forall hq)
  refine ⟨h.1, fun t => ?_⟩
  have hφy : φ.symm (φ y) = y := φ.left_inv hy
  have hDD : ∀ w : E2, Dsymm φ (φ y) (X.areaMD φ y w) = w := fun w => by
    have := hφ.Dsymm_D (φ.map_source hy) w
    rwa [hφy] at this
  obtain ⟨c, rfl⟩ : ∃ c, Dsymm φ (φ y) c = t := ⟨_, hDD t⟩
  have e1 : ∀ c, Dsymm φ (φ y) (strRead φ j' y c) = Ring.inverse (deltaMap X j' y) (Dsymm φ (φ y) c) :=
    fun c => hDD _
  have e2 : Dsymm φ (φ y) (Complex.I * c) = X.j.J y (Dsymm φ (φ y) c) := by
    have := hφ.Dsymm_I (φ.map_source hy) c
    rwa [hφy] at this
  rw [h.2 c, e1, e1, e2, deltaMap_inverse_comp]

/-- **Where the derivative vanishes the function `ξ` is holomorphic** from `(S, j')` to `(T_qQ, J(q))`. -/
theorem comm_of_crDer_eq_zero (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hk : IsCoreSection J L u k)
    (hq : ∀ z, expMap L u k z = q) (hyn : y ∉ nodalPts X) (hv : CROperator.DiffSec u v y)
    (hun : IsUnit (deltaMap X j' y)) (h0 : crDer u J L j' k v y = 0) (s : E2) :
    (dAt (fibreDer u L k v) y : E2 →L[ℝ] E) (j'.J y s) = J.J q ((dAt (fibreDer u L k v) y : E2 →L[ℝ] E) s) := by
  have h := (crDer_of_expMap_eq (j' := j') hu hk hq hyn hv).2 (deltaMap X j' y s)
  have e : Ring.inverse (deltaMap X j' y) (deltaMap X j' y s) = s :=
    congrArg (fun T : E2 →L[ℝ] E2 => T s) (Ring.inverse_mul_cancel _ hun)
  rw [h0, e] at h
  set Γ := L.transport J (u y) (k y)
  have hΓ : ∀ b, Γ (Ring.inverse Γ b) = b := fun b =>
    congrArg (fun T : E →L[ℝ] E => T b) (Ring.mul_inverse_cancel _ (hk.units y).2)
  have h1 := congrArg Γ h
  rw [hΓ] at h1
  have h2 : (dAt (fibreDer u L k v) y : E2 →L[ℝ] E) s +
      J.J q ((dAt (fibreDer u L k v) y : E2 →L[ℝ] E) (j'.J y s)) = 0 := by
    have h3 : Γ ((0 : E2 →L[ℝ] E) (deltaMap X j' y s)) = 0 := map_zero Γ
    rw [h3] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left (by norm_num)
  have h4 := congrArg (J.J q) h2
  rw [map_add, target_sq, map_zero] at h4
  exact (add_neg_eq_zero.1 h4).symm

/-- **A holomorphic function on a connected closed surface with values in `(T_qQ, J(q))` is constant.** -/
theorem eq_of_comm [PreconnectedSpace X.S] {ξ : X.S → E}
    (hd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ξ y)
    (hc : ∀ y s, (dAt ξ y : E2 →L[ℝ] E) (j'.J y s) = J.J q ((dAt ξ y : E2 →L[ℝ] E) s)) (x y : X.S) : ξ x = ξ y := by
  -- a real functional is the real part of a complex one
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun l => ?_
  let a : E →L[ℝ] ℂ := Complex.ofRealCLM.comp l
  let b : E →L[ℝ] ℂ := Complex.ofRealCLM.comp (l.comp (J.J q))
  let F : E →L[ℝ] ℂ := a - Complex.I • b
  have hF : ∀ e, F (J.J q e) = Complex.I * F e := fun e => by
    change ((l (J.J q e) : ℝ) : ℂ) - Complex.I * ((l (J.J q (J.J q e)) : ℝ) : ℂ) =
      Complex.I * (((l e : ℝ) : ℂ) - Complex.I * ((l (J.J q e) : ℝ) : ℂ))
    rw [target_sq, map_neg]
    push_cast
    linear_combination ((l (J.J q e) : ℝ) : ℂ) * Complex.I_mul_I
  have hre : ∀ e, (F e).re = l e := fun e => by
    change (((l e : ℝ) : ℂ) - Complex.I * ((l (J.J q e) : ℝ) : ℂ)).re = l e
    simp
  let Y : NodalSurface m := withJ X j'
  have hY : ∀ z : X.S, P1uaHolAt Y (fun z => F (ξ z)) z := fun z => by
    obtain ⟨φ, hφ, hz, -⟩ := p1so_exists_holChart Y z
    refine ⟨φ, hφ, hz, ?_⟩
    refine DifferentiableOn.analyticAt (s := φ.target) (fun w hw => ?_) (φ.open_target.mem_nhds (φ.map_source hz))
    refine DifferentiableAt.differentiableWithinAt ?_
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm w := hφ.mdiff_symm hw
    have h2 := dAt_comp (g := ξ) (f := φ.symm) (hd _) h1
    have h3 : DifferentiableAt ℝ (fun w => ξ (φ.symm w)) w :=
      ((hd (φ.symm w)).comp w h1).differentiableAt
    rw [dAt_eq_fderiv] at h2
    have h4 : HasFDerivAt (fun w => F (ξ (φ.symm w))) (F.comp (fderiv ℝ (fun w => ξ (φ.symm w)) w)) w :=
      F.hasFDerivAt.comp w h3.hasFDerivAt
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h4.differentiableAt, ?_⟩
    rw [h4.fderiv, h2]
    have h5 : (dAt φ.symm w : ℂ →L[ℝ] E2) (Complex.I * 1) = j'.J (φ.symm w) ((dAt φ.symm w : ℂ →L[ℝ] E2) 1) :=
      hφ.Dsymm_I hw 1
    rw [mul_one] at h5
    change F ((dAt ξ (φ.symm w) : E2 →L[ℝ] E) ((dAt φ.symm w : ℂ →L[ℝ] E2) Complex.I)) =
      Complex.I * F ((dAt ξ (φ.symm w) : E2 →L[ℝ] E) ((dAt φ.symm w : ℂ →L[ℝ] E2) 1))
    rw [h5, hc, hF]
  have : PreconnectedSpace Y.S := ‹PreconnectedSpace X.S›
  have h1 : F (ξ x) = F (ξ y) := hol_const_on_component (X := Y) (f := fun z => F (ξ z)) (p := y) (fun z _ => hY z) x
    (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _)
  rw [← hre, ← hre, h1]

end GWMemoir.General
