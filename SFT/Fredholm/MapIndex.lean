import SFT.Fredholm.MapFrames

/-!
# The index of the linearized Cauchy–Riemann operator along a map

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §6.3 and §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*,
Proposition 1.7.1 (for a cylinder).  Let `ũ = (a, v) : ℝ × S¹ → ℝ × Q` be a smooth map which is asymptotic to the non-degenerate periodic orbits `P₊`, `P₋`
(`SFT.Fredholm.AsymMap`), and let the weights `0 < δ_0 < δ_1 < … < 2π` be admissible for `P₊` and `P₋`.

* `AsymMap.crop`: `D_u` on the sections of `u^* T(ℝ × Q)`, `h ↦ 𝐏(∂_s h + 𝐉 ∂_t h + (D𝐉 h) ∂_t ũ)`; `AsymMap.mem_tan`: the spaces are those of the maps
  `h ∈ H^{k,δ}(ℝ × S¹, ℝ × ℝ^ι)` with `h(x) ∈ T_{ũ(x)}(ℝ × Q)`.
* `AsymMap.field`: the asymptotic constants, `X_z = χ(s)(Re z₊ ∂_a + Im z₊ R) + χ(-s)(Re z₋ ∂_a + Im z₋ R)` along `ũ`, `z_± ∈ ℂ`.
* `AsymMap.op`: **`(h, z) ↦ D_u(h + X_z)`**, from `H^{k+1,δ_m} ⊕ ℂ ⊕ ℂ` to `H^{k,δ_m}`.
* **`AsymMap.index`**: this operator has a finite-dimensional kernel and a closed image of finite codimension, and its index is
  `μ^{φ₊}(P₊) - μ^{φ₋}(P₋) + 2 + 2 (μ_M(β₋) - μ_M(β₊))`, for every complex trivialization of `v^* ξ` which is asymptotic to those of `φ_±` twisted by `β_±`.
* **`AsymMap.index_chern`**: the same for every `ũ`, without a trivialization as datum: such trivializations exist (`AsymMap.exists_triv`), and
  `AsymMap.chern = μ_M(β₋) - μ_M(β₊)` does not depend on the choice (`AsymMap.chern_eq`).
* **`AsymMap.index_of_extends`**: if the trivializations given by `φ_±` extend over the cylinder, the index is `μ(P₊) - μ(P₋) + 2`.

## Conventions

The Lectures treat `H^{3+m,δ_m}`; this is `k = 2 + m`.  `EGH` count the maps up to the automorphisms of the cylinder, which lowers the dimension by `2`, and their
term `2 c₁` is `2 (μ_M(β₋) - μ_M(β₊))`.  The map `ũ` need not solve the Cauchy–Riemann equation; in general `D_u` depends on the projections `𝐏`, its index does
not.  The Lectures have a weight `δ_m(γ)` for each orbit `γ`; here the same `δ_m` is used at both ends, so it has to be admissible for `P₊` and for
`P₋`; the index with a weight for each orbit is in `SFT.Fredholm.MapIndexWeights`.
The formulation with a proper embedding of `Q` and pointwise decay is ours.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module MeasureTheory
open scoped Manifold RealInnerProductSpace ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck SFT.Orbit SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

theorem CROp.ext' {κ : Type} [Fintype κ] [DecidableEq κ] {T T' : CROp κ} (h1 : T.P = T'.P) (h2 : T.j = T'.j) (h3 : T.c = T'.c) : T = T' := by
  cases T; cases T'; cases h1; cases h2; cases h3; rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {Pm Pp : PeriodicOrbit E Q}
  {ι : Type} [Fintype ι] [DecidableEq ι]

section General

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : ComplexStr F} {φm φp : SpecialCoord J J₀}

namespace AsymMap

variable {Φ : Q → ι → ℝ} {δ : ℕ → ℝ} (u : AsymMap Φ δ φm Pm φp Pp) (𝒜 : Ambient J Φ)

include u in
theorem pos (m : ℕ) : 0 < δ m := u.lim_vp.pos m

/-- **`D_u` in the coordinates of `ℝ × ℝ^ι`.** -/
def crop : CROp (Option ι) where
  P x := ((vecE ι).symm : Tgt ι →L[ℝ] (Option ι → ℝ)).comp ((u.proj 𝒜 x).comp (vecE ι : (Option ι → ℝ) →L[ℝ] Tgt ι))
  j x := ((vecE ι).symm : Tgt ι →L[ℝ] (Option ι → ℝ)).comp ((𝒜.A (Φ (u.v x))).comp (vecE ι : (Option ι → ℝ) →L[ℝ] Tgt ι))
  c x := ((vecE ι).symm : Tgt ι →L[ℝ] (Option ι → ℝ)).comp ((u.zer 𝒜 x).comp (vecE ι : (Option ι → ℝ) →L[ℝ] Tgt ι))
  coef_P := isCoefL_of_endLim (vecE ι) (vecE ι) (u.lim_proj_p 𝒜) (u.lim_proj_m 𝒜) fun s t => by simp only [proj, u.per_v]
  coef_j := isCoefL_of_endLim (vecE ι) (vecE ι) (u.lim_vp.comp 𝒜.smooth_A) (u.lim_vm.comp 𝒜.smooth_A) fun s t => by simp only [u.per_v]
  coef_c := isCoefL_of_endLim (vecE ι) (vecE ι) (u.lim_zer_p 𝒜) (u.lim_zer_m 𝒜) fun s t => by simp only [zer, u.per_v, EndFrame.fderiv_per u.per_hat]
  proj x w := by
    have h : ∀ w : Tgt ι, u.proj 𝒜 x (u.proj 𝒜 x w) = u.proj 𝒜 x w := fun w => by
      obtain ⟨η, hη⟩ := 𝒜.pr_mem (u.v x) w.2
      simp only [proj, idProd_apply, hη, 𝒜.pr_tan]
    simp [h]

/-- **The sections**: `h(x) ∈ ℝ × TΦ(T_{v(x)} Q)` for almost all `x`. -/
theorem mem_tan {k : ℕ} {d : ℝ} {hd : 0 ≤ d} {h : Option ι → Polyfold.CylinderSobolev.H k hd} :
    h ∈ (u.crop 𝒜).Tan k hd ↔ ∀ᵐ x ∂cyl, ∃ (b : ℝ) (η : E), vecE ι (vl h x) = (b, tanMap E Φ (u.v x) η) := by
  rw [CROp.mem_Tan]
  refine eventually_congr (Eventually.of_forall fun x => ?_)
  have h1 : (u.crop 𝒜).P x (vl h x) = (vecE ι).symm (u.proj 𝒜 x (vecE ι (vl h x))) := rfl
  rw [h1]
  constructor
  · intro h2
    obtain ⟨η, hη⟩ := 𝒜.pr_mem (u.v x) (vecE ι (vl h x)).2
    refine ⟨(vecE ι (vl h x)).1, η, ?_⟩
    have h3 := congrArg (vecE ι) h2
    rw [ContinuousLinearEquiv.apply_symm_apply] at h3
    rw [← h3, proj, idProd_apply, hη]
  · rintro ⟨b, η, h2⟩
    rw [h2, proj, idProd_apply, 𝒜.pr_tan, ← h2, ContinuousLinearEquiv.symm_apply_apply]

/-- On functions, `crop` is `D_u`. -/
theorem fn_crop {h : ℝ × ℝ → Tgt ι} (hh : Differentiable ℝ h) (x : ℝ × ℝ) : (u.crop 𝒜).fn (fun x => (vecE ι).symm (h x)) x = (vecE ι).symm (u.lin 𝒜 h x) := by
  have h1 : ∀ w, fderiv ℝ (fun x => (vecE ι).symm (h x)) x w = (vecE ι).symm (fderiv ℝ h x w) := fun w => by
    have h2 : HasFDerivAt (fun x => (vecE ι).symm (h x)) _ x := ((vecE ι).symm : Tgt ι →L[ℝ] (Option ι → ℝ)).hasFDerivAt.comp x (hh x).hasFDerivAt
    rw [h2.fderiv]; rfl
  simp only [CROp.fn, h1, crop, lin]; simp

/-! ### The asymptotic constants -/

/-- `χ(s) z₊ + χ(-s) z₋`; `χ(s) = 0` for `s ≤ 0`, `χ(s) = 1` for `s ≥ 2`. -/
def cutZ (z : ℂ × ℂ) (x : ℝ × ℝ) : ℂ := stdCutoff (1 - x.1) • z.1 + stdCutoff (1 + x.1) • z.2

/-- **The asymptotic constant `z = (z₊, z₋)` as a section along `ũ`**: `Re w ∂_a + Im w R(v(x))`, `w = χ(s) z₊ + χ(-s) z₋`. -/
def field (z : ℂ × ℂ) (x : ℝ × ℝ) : Tgt ι := ((cutZ z x).re, tanMap E Φ (u.v x) ((cutZ z x).im • H.reeb (u.v x)))

theorem field_eq (z : ℂ × ℂ) (x : ℝ × ℝ) : u.field z x = mkFrame (F := F) (𝒜.A (Φ (u.v x)) (1, 0)).2 0 (asymVec F z x) := by
  have h : sumE F (asymVec F z x) = (cutZ z x, 0) := (sumE F).apply_symm_apply _
  rw [mkFrame_apply, 𝒜.A_one, h, field, map_smul]; simp

include 𝒜 in
theorem contDiff_field (z : ℂ × ℂ) : ContDiff ℝ ∞ (u.field z) := by
  have e : u.field z = fun x => mkFrame (F := F) (𝒜.A (Φ (u.v x)) (1, 0)).2 0 (asymVec F z x) := funext (u.field_eq 𝒜 z)
  rw [e]
  exact ((contDiff_mkFrame (F := F) (ι := ι)).comp (((contDiff_snd.comp (𝒜.smooth_A.clm_apply contDiff_const)).comp u.lim_vp.smooth).prodMk contDiff_const)).clm_apply (contDiff_asymVec z)

theorem per_field (z : ℂ × ℂ) (s t : ℝ) : u.field z (s, t + 1) = u.field z (s, t) := by simp only [field, cutZ, u.per_v]

/-- The constant section at the end is the frame of `φ` applied to `(z, 0)`. -/
theorem mkFrame_const (𝒜 : Ambient J Φ) {P : PeriodicOrbit E Q} {φ : SpecialCoord J J₀} (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (θ : ℝ) (t : ℝ) (z : ℂ) :
    mkFrame (F := F) (𝒜.A (Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) (1, 0)).2 0 ((sumE F).symm (z, 0)) =
      (𝒜.emb.orbitChart φ.loop).frameT P θ (UnitaryLoop.one J₀) t ((sumE F).symm (z, 0)) := by
  rw [← mkFrame_end 𝒜 hP hφ θ (UnitaryLoop.one J₀) t, mkFrame_apply, mkFrame_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero, map_zero]

/-- `D_u` of the constant sections over the orbit cylinder is `0`. -/
theorem end_const (𝒜 : Ambient J Φ) {P : PeriodicOrbit E Q} {φ : SpecialCoord J J₀} (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (θ : ℝ) (t : ℝ) (z : ℂ) :
    𝒜.A (Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) (deriv (fun t : ℝ => mkFrame (F := F) (𝒜.A (Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) (1, 0)).2 0 ((sumE F).symm (z, 0))) t) +
        𝒜.zerF (Φ (φ.loop ((P.k * t + θ : ℝ) : S¹)), (0, deriv (fun t : ℝ => Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) t))
          (mkFrame (F := F) (𝒜.A (Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) (1, 0)).2 0 ((sumE F).symm (z, 0))) = 0 := by
  have h1 := frameT_end (𝒜.emb.orbitChart φ.loop) hP hφ 𝒜.smooth_A (𝒜.isExt φ) (UnitaryLoop.isSmooth_one (J₀ := J₀)) (𝒜.contDiff_loop φ) t ((sumE F).symm (z, 0)) (θ := θ)
  have h2 : sumS (twOrbit hP hφ θ (UnitaryLoop.isSmooth_one (J₀ := J₀))).1 (t : S¹) ((sumE F).symm (z, 0)) = 0 :=
    (sumE F).injective (by rw [sumE_sumS, ContinuousLinearEquiv.apply_symm_apply, map_zero, map_zero]; rfl)
  rw [h2, map_zero] at h1
  have h3 : (fun t : ℝ => mkFrame (F := F) (𝒜.A (Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) (1, 0)).2 0 ((sumE F).symm (z, 0))) =
      fun t => (𝒜.emb.orbitChart φ.loop).frameT P θ (UnitaryLoop.one J₀) t ((sumE F).symm (z, 0)) := funext fun t => mkFrame_const 𝒜 hP hφ θ t z
  have h4 : deriv (fun t => (𝒜.emb.orbitChart φ.loop).frameT P θ (UnitaryLoop.one J₀) t ((sumE F).symm (z, 0))) t =
      deriv ((𝒜.emb.orbitChart φ.loop).frameT P θ (UnitaryLoop.one J₀)) t ((sumE F).symm (z, 0)) := by
    have h5 := (((𝒜.emb.orbitChart φ.loop).contDiff_frameT (P := P) θ (UnitaryLoop.isSmooth_one (J₀ := J₀))).differentiable (by simp) t).hasDerivAt.clm_apply
      (hasDerivAt_const t ((sumE F).symm (z, (0 : F))))
    simpa using h5.deriv
  rw [h3, h4, mkFrame_const 𝒜 hP hφ]
  exact h1

variable (hPm : IsReebOrbit H Pm) (hPp : IsReebOrbit H Pp) (hφm : φm.IsFor Pm) (hφp : φp.IsFor Pp)

include hPp hφp in
theorem lim_lin_p (z : ℂ × ℂ) : EndLim δ (Ici 0) (u.lin 𝒜 (u.field z)) fun _ => 0 := by
  have h0 := u.lim_vp.comp (𝓕 := fun y => (𝒜.A y (1, 0)).2) (contDiff_snd.comp (𝒜.smooth_A.clm_apply contDiff_const))
  have h1 : EndLim δ (Ici 0) (u.field z) _ :=
    ((((h0.prodMk (EndLim.const u.pos (0 : F →L[ℝ] (ι → ℝ)))).comp contDiff_mkFrame).clm_apply (endLim_asymVec_p u.pos z))).congr (funext (u.field_eq 𝒜 z)) rfl
  refine ((u.lim_proj_p 𝒜).clm_apply ((h1.ds.add ((u.lim_vp.comp 𝒜.smooth_A).clm_apply h1.dt)).add ((u.lim_zer_p 𝒜).clm_apply h1))).congr rfl (funext fun t => ?_)
  rw [zero_add]
  exact ((congrArg _ (end_const 𝒜 hPp hφp u.θp t z.1)).trans (map_zero _)).symm

include hPm hφm in
theorem lim_lin_m (z : ℂ × ℂ) : EndLim δ (Iic 0) (u.lin 𝒜 (u.field z)) fun _ => 0 := by
  have h0 := u.lim_vm.comp (𝓕 := fun y => (𝒜.A y (1, 0)).2) (contDiff_snd.comp (𝒜.smooth_A.clm_apply contDiff_const))
  have h1 : EndLim δ (Iic 0) (u.field z) _ :=
    ((((h0.prodMk (EndLim.const u.pos (0 : F →L[ℝ] (ι → ℝ)))).comp contDiff_mkFrame).clm_apply (endLim_asymVec_m u.pos z))).congr (funext (u.field_eq 𝒜 z)) rfl
  refine ((u.lim_proj_m 𝒜).clm_apply ((h1.ds.add ((u.lim_vm.comp 𝒜.smooth_A).clm_apply h1.dt)).add ((u.lim_zer_m 𝒜).clm_apply h1))).congr rfl (funext fun t => ?_)
  rw [zero_add]
  exact ((congrArg _ (end_const 𝒜 hPm hφm u.θm t z.2)).trans (map_zero _)).symm

theorem per_lin (z : ℂ × ℂ) (s t : ℝ) : u.lin 𝒜 (u.field z) (s, t + 1) = u.lin 𝒜 (u.field z) (s, t) := by
  simp only [lin, proj, zer, u.per_v, EndFrame.fderiv_per u.per_hat, EndFrame.fderiv_per (u.per_field z), u.per_field z]

/-- The fields `X_z` in coordinates, linear in `z`. -/
def fieldL : ℂ × ℂ →ₗ[ℝ] (ℝ × ℝ → Option ι → ℝ) where
  toFun z x := (vecE ι).symm (u.field z x)
  map_add' z z' := funext fun x => by
    have h : cutZ (z + z') x = cutZ z x + cutZ z' x := by simp only [cutZ, Prod.fst_add, Prod.snd_add, smul_add]; abel
    have h2 : u.field (z + z') x = u.field z x + u.field z' x := by
      simp only [field, h, Complex.add_re, Complex.add_im, add_smul, map_add]; rfl
    rw [h2, map_add]; rfl
  map_smul' r z := funext fun x => by
    have h : cutZ (r • z) x = r • cutZ z x := by simp only [cutZ, Prod.smul_fst, Prod.smul_snd, smul_add, smul_comm r]
    have h2 : u.field (r • z) x = r • u.field z x := by
      simp only [field, h, Complex.smul_re, Complex.smul_im, smul_assoc, map_smul]; rfl
    rw [h2, map_smul]; rfl

include 𝒜 in
theorem contDiff_fieldL (z : ℂ × ℂ) : ContDiff ℝ ∞ (u.fieldL z) := (vecE ι).symm.contDiff.comp (u.contDiff_field 𝒜 z)

include hPm hPp hφm hφp in
/-- **`D_u X_z` lies in `H^{k,δ_m}`** for all `k` and `m`. -/
theorem smoothW_field (hmono : StrictMono δ) (m : ℕ) (z : ℂ × ℂ) (i : Option ι) : SmoothW (δ m) fun x => (u.crop 𝒜).fn (u.fieldL z) x i := by
  have h : (fun x => (u.crop 𝒜).fn (u.fieldL z) x i) = fun x => (vecE ι).symm (u.lin 𝒜 (u.field z) x) i := funext fun x =>
    congrFun (u.fn_crop 𝒜 ((u.contDiff_field 𝒜 z).differentiable (by simp)) x) i
  have h𝓕 : ContDiff ℝ ∞ fun v : Tgt ι => (vecE ι).symm v i := (contDiff_apply ℝ ℝ i).comp (vecE ι).symm.contDiff
  rw [h]
  exact smoothW_of_endLim hmono (((u.lim_lin_p 𝒜 hPp hφp z).comp h𝓕).congr rfl (funext fun _ => by simp))
    (((u.lim_lin_m 𝒜 hPm hφm z).comp h𝓕).congr rfl (funext fun _ => by simp)) (fun s t => by simp only [u.per_lin]) m

/-- **The operator `(h, z) ↦ D_u(h + X_z)`**, `H^{k+1,δ_m}(u^* T(ℝ × Q)) ⊕ ℂ ⊕ ℂ → H^{k,δ_m}(u^* T(ℝ × Q))`. -/
def op (hmono : StrictMono δ) (k m : ℕ) : ((u.crop 𝒜).Tan (k + 1) (u.pos m).le × (ℂ × ℂ)) →L[ℝ] (u.crop 𝒜).Tan k (u.pos m).le :=
  (u.crop 𝒜).full k (u.pos m).le u.fieldL (u.contDiff_fieldL 𝒜) (u.smoothW_field 𝒜 hPm hPp hφm hφp hmono m)

/-- **The meaning of the operator** on smooth sections: `D_u(h + X_z) = 𝐏(∂_s + 𝐉 ∂_t + (D𝐉 ·) ∂_t ũ)(h + X_z)`. -/
theorem op_smooth (hmono : StrictMono δ) (k m : ℕ) {h : ℝ × ℝ → Tgt ι} (hh : ContDiff ℝ ∞ h) (hw : ∀ i, SmoothW (δ m) fun x => (vecE ι).symm (h x) i)
    (hP : mkN (k + 1) (u.pos m).le _ hw ∈ (u.crop 𝒜).Tan (k + 1) (u.pos m).le) (z : ℂ × ℂ) :
    ∀ᵐ x ∂cyl, vecE ι (vl (u.op 𝒜 hPm hPp hφm hφp hmono k m (⟨_, hP⟩, z) : Option ι → Polyfold.CylinderSobolev.H k (u.pos m).le) x) = u.lin 𝒜 (fun x => h x + u.field z x) x := by
  have e : (u.op 𝒜 hPm hPp hφm hφp hmono k m (⟨_, hP⟩, z) : Option ι → Polyfold.CylinderSobolev.H k (u.pos m).le) = ((u.crop 𝒜).crTan k (u.pos m).le ⟨_, hP⟩ : Option ι → Polyfold.CylinderSobolev.H k (u.pos m).le) +
      ((u.crop 𝒜).constSec k (u.pos m).le u.fieldL (u.contDiff_fieldL 𝒜) (u.smoothW_field 𝒜 hPm hPp hφm hφp hmono m) z : Option ι → Polyfold.CylinderSobolev.H k (u.pos m).le) := rfl
  rw [e]
  filter_upwards [vl_add ((u.crop 𝒜).crTan k (u.pos m).le ⟨_, hP⟩ : Option ι → Polyfold.CylinderSobolev.H k (u.pos m).le)
      ((u.crop 𝒜).constSec k (u.pos m).le u.fieldL (u.contDiff_fieldL 𝒜) (u.smoothW_field 𝒜 hPm hPp hφm hφp hmono m) z : Option ι → Polyfold.CylinderSobolev.H k (u.pos m).le),
    (u.crop 𝒜).crTan_smooth hw hP, (u.crop 𝒜).vl_constSec (k := k) (hd := (u.pos m).le) u.fieldL (u.contDiff_fieldL 𝒜) (u.smoothW_field 𝒜 hPm hPp hφm hφp hmono m) z] with x e1 e2 e3
  have e4 : (u.crop 𝒜).fn (u.fieldL z) x = (vecE ι).symm (u.lin 𝒜 (u.field z) x) := u.fn_crop 𝒜 ((u.contDiff_field 𝒜 z).differentiable (by simp)) x
  rw [e1, e2, e3, e4, u.fn_crop 𝒜 (hh.differentiable (by simp)), map_add, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  have h1 := (hh.differentiable (by simp) x).hasFDerivAt.add ((u.contDiff_field 𝒜 z).differentiable (by simp) x).hasFDerivAt
  have h2 : fderiv ℝ (fun x => h x + u.field z x) x = fderiv ℝ h x + fderiv ℝ (u.field z) x := h1.fderiv
  simp only [lin, h2, _root_.add_apply, map_add]; abel

/-! ### The index -/

variable {u} (𝓉 : u.Triv)

theorem Triv.toCROp_eq : (𝓉.endFrame 𝒜 hPm hPp hφm hφp).toCROp (vecE ι) = u.crop 𝒜 :=
  CROp.ext' (funext fun x => by simp only [EndFrame.toCROp, crop, 𝓉.endFrame_P]) rfl rfl

theorem Triv.asymL_eq : (𝓉.endFrame 𝒜 hPm hPp hφm hφp).asymL (vecE ι) = u.fieldL := LinearMap.ext fun z => funext fun x => by
  change (vecE ι).symm (𝓉.G 𝒜 x (asymVec F z x)) = (vecE ι).symm (u.field z x)
  have h : sumE F (asymVec F z x) = (cutZ z x, 0) := (sumE F).apply_symm_apply _
  rw [𝓉.G_apply, h, map_zero, add_zero]; rfl

end AsymMap

/-- **The gaps** for admissible weights. -/
theorem exists_gapEnds {δ : ℕ → ℝ} (hmono : StrictMono δ) (h2 : ∀ m, δ m < 2 * Real.pi) {Sm Sp : SmLoop F} (hm : ∀ m, ∀ μ ∈ specSet (asymOp J₀ Sm.1), δ m < |μ|)
    (hp : ∀ m, ∀ μ ∈ specSet (asymOp J₀ Sp.1), δ m < |μ|) : ∃ Δ, (∀ m, δ m < Δ) ∧ GapEnds (sumCS J₀) Δ (sumS Sm.1) (sumS Sp.1) := by
  have hb : BddAbove (range δ) := ⟨2 * Real.pi, by rintro _ ⟨m, rfl⟩; exact (h2 m).le⟩
  have h3 : ∀ m, δ m < ⨆ m, δ m := fun m => (hmono (Nat.lt_succ_self m)).trans_le (le_ciSup hb (m + 1))
  have key : ∀ S : SmLoop F, (∀ m, ∀ μ ∈ specSet (asymOp J₀ S.1), δ m < |μ|) → ∀ μ ∈ specSet (asymOp (sumCS J₀) (sumS S.1)), |μ| < ⨆ m, δ m → μ = 0 := fun S hS μ hμ h => by
    obtain ⟨m, hm⟩ := exists_lt_of_lt_ciSup h
    exact spec_sum (h2 m) (hS m) μ hμ hm.le
  refine ⟨⨆ m, δ m, h3, isSymm_sumS Sm.2.1, isSymm_sumS Sp.2.1, isLoopSmooth_sumS Sm.2.2, isLoopSmooth_sumS Sp.2.2, fun μ hμ h => ?_, fun μ hμ h => ?_⟩
  · exact h.1.ne' (key Sm hm μ hμ (by rw [abs_of_pos h.1]; exact h.2))
  · exact h.2.ne (key Sp hp μ hμ (by rw [abs_of_neg h.2]; linarith [h.1]))

namespace AsymMap

variable {Φ : Q → ι → ℝ} {δ : ℕ → ℝ} {u : AsymMap Φ δ φm Pm φp Pp} (𝒜 : Ambient J Φ) (hPm : IsReebOrbit H Pm) (hPp : IsReebOrbit H Pp) (hφm : φm.IsFor Pm) (hφp : φp.IsFor Pp)

/-- The index formula, with the condition on the weights written for the operators `L_{φ_±}`. -/
theorem index_aux [T2Space Q] (𝓉 : u.Triv) (hnm : Pm.IsNondegenerate H) (hnp : Pp.IsNondegenerate H) (hmono : StrictMono δ) (h2 : ∀ m, δ m < 2 * Real.pi)
    (hm : ∀ m, ∀ μ ∈ specSet (SFT.asymOp φm Pm), δ m < |μ|) (hp : ∀ m, ∀ μ ∈ specSet (SFT.asymOp φp Pp), δ m < |μ|) (ℓ m : ℕ) :
    HasFiniteIndex (u.op 𝒜 hPm hPp hφm hφp hmono (ℓ + m) m).toLinearMap ∧
      IsClosed ((u.op 𝒜 hPm hPp hφm hφp hmono (ℓ + m) m).range : Set ((u.crop 𝒜).Tan (ℓ + m) (u.pos m).le)) ∧
      fredholmIndex (u.op 𝒜 hPm hPp hφm hφp hmono (ℓ + m) m) =
        orbitIndex hPp hφp hnp - orbitIndex hPm hφm hnm + 2 + 2 * (maslov (spLoop 𝓉.βm) - maslov (spLoop 𝓉.βp)) := by
  obtain ⟨Ψm, a1, a2⟩ := exists_arc_twOrbit hPm hφm u.θm 𝓉.smooth_m hnm
  obtain ⟨Ψp, b1, b2⟩ := exists_arc_twOrbit hPp hφp u.θp 𝓉.smooth_p hnp
  obtain ⟨Δ, c1, c2⟩ := exists_gapEnds hmono h2 (Sm := twOrbit hPm hφm u.θm 𝓉.smooth_m) (Sp := twOrbit hPp hφp u.θp 𝓉.smooth_p)
    (fun m μ hμ => hm m μ (by rwa [spec_twOrbit] at hμ)) (fun m μ hμ => hp m μ (by rwa [spec_twOrbit] at hμ))
  have key := (𝓉.endFrame 𝒜 hPm hPp hφm hφp).index (vecE ι) hmono c1 c2 a1 b1 ℓ m
  have tr : ∀ (T : CROp (Option ι)) (hT : T = u.crop 𝒜) (X : ℂ × ℂ →ₗ[ℝ] (ℝ × ℝ → Option ι → ℝ)) (hX : X = u.fieldL) (h3 : ∀ z, ContDiff ℝ ∞ (X z))
      (h4 : ∀ z i, SmoothW (δ m) fun x => T.fn (X z) x i) (c : ℤ),
      (HasFiniteIndex (T.full (ℓ + m) (u.pos m).le X h3 h4).toLinearMap ∧ IsClosed ((T.full (ℓ + m) (u.pos m).le X h3 h4).range : Set (T.Tan (ℓ + m) (u.pos m).le)) ∧
        fredholmIndex (T.full (ℓ + m) (u.pos m).le X h3 h4) = c) →
      HasFiniteIndex (u.op 𝒜 hPm hPp hφm hφp hmono (ℓ + m) m).toLinearMap ∧
      IsClosed ((u.op 𝒜 hPm hPp hφm hφp hmono (ℓ + m) m).range : Set ((u.crop 𝒜).Tan (ℓ + m) (u.pos m).le)) ∧
      fredholmIndex (u.op 𝒜 hPm hPp hφm hφp hmono (ℓ + m) m) = c := by
    rintro _ rfl _ rfl h3 h4 c h; exact h
  have h5 := tr _ (𝓉.toCROp_eq 𝒜 hPm hPp hφm hφp) _ (𝓉.asymL_eq 𝒜 hPm hPp hφm hφp) _ _ _ key
  refine ⟨h5.1, h5.2.1, h5.2.2.trans ?_⟩
  rw [a2, b2]; ring

end AsymMap

end General

/-! ### The theorem -/

section Main

variable [T2Space Q] {φm φp : StdCoord J} {Φ : Q → ι → ℝ} {δ : ℕ → ℝ}

theorem spec_of_admissible {P : PeriodicOrbit E Q} (hP : IsReebOrbit H P) {φ : StdCoord J} (hφ : φ.IsFor P) {d : ℝ} (h : IsAdmissibleWeight J P d) :
    ∀ μ ∈ specSet (SFT.asymOp φ P), d < |μ| := fun μ hμ => by
  rw [← jSpectrum_eq hP hφ] at hμ
  by_contra hle
  exact (eq_empty_iff_forall_notMem.1 h.2) μ ⟨hμ, abs_le.1 (not_lt.1 hle)⟩

/-- **The index of the linearized Cauchy–Riemann operator along a map.**  Let `ũ : ℝ × S¹ → ℝ × Q` be smooth and asymptotic to `P₊` and `P₋`, with weights
`0 < δ_0 < δ_1 < … < 2π` which are admissible for `P₊` and `P₋`.  For every complex trivialization `𝓉` of `v^* ξ` which is asymptotic to the trivializations of the
special coordinates `φ_±`, twisted by `β_±`, and on all levels `H^{ℓ+m+1,δ_m} ⊕ ℂ² → H^{ℓ+m,δ_m}`, the operator `(h, z) ↦ D_u(h + X_z)` has a finite-dimensional
kernel, a closed image of finite codimension, and the index

  `μ^{φ₊}(P₊) - μ^{φ₋}(P₋) + 2 + 2 (μ_M(β₋) - μ_M(β₊))`. -/
theorem AsymMap.index {u : AsymMap Φ δ φm Pm φp Pp} (𝒜 : Ambient J Φ) (hPm : IsReebOrbit H Pm) (hPp : IsReebOrbit H Pp) (hφm : φm.IsFor Pm) (hφp : φp.IsFor Pp)
    (𝓉 : u.Triv) (hmono : StrictMono δ) (hδ : ∀ m, δ m < 2 * Real.pi) (hm : ∀ m, IsAdmissibleWeight J Pm (δ m)) (hp : ∀ m, IsAdmissibleWeight J Pp (δ m)) (ℓ m : ℕ) :
    HasFiniteIndex (u.op 𝒜 hPm hPp hφm hφp hmono (ℓ + m) m).toLinearMap ∧
      IsClosed ((u.op 𝒜 hPm hPp hφm hφp hmono (ℓ + m) m).range : Set ((u.crop 𝒜).Tan (ℓ + m) (u.pos m).le)) ∧
      fredholmIndex (u.op 𝒜 hPm hPp hφm hφp hmono (ℓ + m) m) =
        orbitIndex hPp hφp ((hp 0).isNondegenerate hPp) - orbitIndex hPm hφm ((hm 0).isNondegenerate hPm) + 2 +
          2 * (maslov (spLoop 𝓉.βm) - maslov (spLoop 𝓉.βp)) :=
  AsymMap.index_aux 𝒜 hPm hPp hφm hφp 𝓉 _ _ hmono hδ (fun m => spec_of_admissible hPm hφm (hm m)) (fun m => spec_of_admissible hPp hφp (hp m)) ℓ m

/-- **If the trivializations of `φ_±` extend over the cylinder** (`β_± = 1`), the index is `μ(P₊) - μ(P₋) + 2`. -/
theorem AsymMap.index_of_extends {u : AsymMap Φ δ φm Pm φp Pp} (𝒜 : Ambient J Φ) (hPm : IsReebOrbit H Pm) (hPp : IsReebOrbit H Pp) (hφm : φm.IsFor Pm) (hφp : φp.IsFor Pp)
    (𝓉 : u.Triv) (h1 : 𝓉.βm = UnitaryLoop.one _) (h2 : 𝓉.βp = UnitaryLoop.one _) (hmono : StrictMono δ) (hδ : ∀ m, δ m < 2 * Real.pi)
    (hm : ∀ m, IsAdmissibleWeight J Pm (δ m)) (hp : ∀ m, IsAdmissibleWeight J Pp (δ m)) (ℓ m : ℕ) :
    fredholmIndex (u.op 𝒜 hPm hPp hφm hφp hmono (ℓ + m) m) =
        orbitIndex hPp hφp ((hp 0).isNondegenerate hPp) - orbitIndex hPm hφm ((hm 0).isNondegenerate hPm) + 2 := by
  rw [(AsymMap.index 𝒜 hPm hPp hφm hφp 𝓉 hmono hδ hm hp ℓ m).2.2, h1, h2, UnitaryLoop.maslov_one]; ring

/-- **The relative first Chern number** of `v^* ξ` with respect to the trivializations of `φ_±` at the ends: `μ_M(β₋) - μ_M(β₊)` for a trivialization of `v^* ξ`
over the cylinder which is asymptotic to those of `φ_±` twisted by `β_±`.  By `AsymMap.chern_eq` it does not depend on the choice. -/
def AsymMap.chern (u : AsymMap Φ δ φm Pm φp Pp) : ℤ :=
  open Classical in if h : Nonempty u.Triv then maslov (spLoop h.some.βm) - maslov (spLoop h.some.βp) else 0

/-- **The index of the linearized Cauchy–Riemann operator along every map with asymptotic limits.**  Let `ũ : ℝ × S¹ → ℝ × Q` be smooth and asymptotic to `P₊`
and `P₋`, with weights `0 < δ_0 < δ_1 < … < 2π` which are admissible for `P₊` and `P₋`.  Then `(h, z) ↦ D_u(h + X_z)`, `H^{ℓ+m+1,δ_m} ⊕ ℂ² → H^{ℓ+m,δ_m}`, has a
finite-dimensional kernel, a closed image of finite codimension, and the index `μ^{φ₊}(P₊) - μ^{φ₋}(P₋) + 2 + 2 c₁(v^* ξ; φ₊, φ₋)`. -/
theorem AsymMap.index_chern (u : AsymMap Φ δ φm Pm φp Pp) (𝒜 : Ambient J Φ) (hPm : IsReebOrbit H Pm) (hPp : IsReebOrbit H Pp) (hφm : φm.IsFor Pm) (hφp : φp.IsFor Pp)
    (hmono : StrictMono δ) (hδ : ∀ m, δ m < 2 * Real.pi) (hm : ∀ m, IsAdmissibleWeight J Pm (δ m)) (hp : ∀ m, IsAdmissibleWeight J Pp (δ m)) (ℓ m : ℕ) :
    HasFiniteIndex (u.op 𝒜 hPm hPp hφm hφp hmono (ℓ + m) m).toLinearMap ∧
      IsClosed ((u.op 𝒜 hPm hPp hφm hφp hmono (ℓ + m) m).range : Set ((u.crop 𝒜).Tan (ℓ + m) (u.pos m).le)) ∧
      fredholmIndex (u.op 𝒜 hPm hPp hφm hφp hmono (ℓ + m) m) =
        orbitIndex hPp hφp ((hp 0).isNondegenerate hPp) - orbitIndex hPm hφm ((hm 0).isNondegenerate hPm) + 2 + 2 * u.chern := by
  have h : Nonempty u.Triv := ⟨(u.exists_triv 𝒜 hPp hφp).choose⟩
  rw [AsymMap.chern, dif_pos h]
  exact AsymMap.index 𝒜 hPm hPp hφm hφp h.some hmono hδ hm hp ℓ m

/-- The relative Chern number does not depend on the trivialization. -/
theorem AsymMap.chern_eq {u : AsymMap Φ δ φm Pm φp Pp} (𝒜 : Ambient J Φ) (hPm : IsReebOrbit H Pm) (hPp : IsReebOrbit H Pp) (hφm : φm.IsFor Pm) (hφp : φp.IsFor Pp)
    (hmono : StrictMono δ) (hδ : ∀ m, δ m < 2 * Real.pi) (hm : ∀ m, IsAdmissibleWeight J Pm (δ m)) (hp : ∀ m, IsAdmissibleWeight J Pp (δ m)) (𝓉 : u.Triv) :
    u.chern = maslov (spLoop 𝓉.βm) - maslov (spLoop 𝓉.βp) := by
  have h1 := (u.index_chern 𝒜 hPm hPp hφm hφp hmono hδ hm hp 0 0).2.2
  have h2 := (AsymMap.index 𝒜 hPm hPp hφm hφp 𝓉 hmono hδ hm hp 0 0).2.2
  linarith

end Main

end SFT.Fredholm
