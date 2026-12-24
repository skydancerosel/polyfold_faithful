import SFT.Fredholm.FrameIndex
import SFT.Fredholm.OrbitEnd
import SFT.Orbit.CauchyRiemannExtension
import SFT.Orbit.CauchyRiemannGluedLin

/-!
# The linearized Cauchy–Riemann operator along a map which is asymptotic to periodic orbits

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §6.3 and §18.3.  `ũ = (a, v) : ℝ × S¹ → ℝ × Q` is a smooth map which is asymptotic to the
periodic orbit `P₊` for `s → ∞` and to `P₋` for `s → -∞`:

  `a(s, t) - (T_± s + c_±) → 0`,  `v(s, t) → γ_±(k_± t + θ_±)`,

with all derivatives and faster than `e^{-δ_m |s|}` for every weight `δ_m` of the sequence (`AsymMap`).  This is the condition "asymptotic to the weighted
periodic orbits" of the Lectures for smooth maps, written with pointwise estimates; the pointwise form is ours.

## The operator

* `Ambient J Φ`: `Φ : Q → ℝ^ι` is a proper embedding, `𝐉` a smooth extension of `J̃` to `ℝ × ℝ^ι`, `𝐏` a smooth extension of a field of projections of `ℝ^ι` onto
  `T(Φ(Q))`.  **`exists_ambient`**: these data exist as soon as `Φ` does.
* `AsymMap.lin`: `D_u h = 𝐏(∂_s h + 𝐉 ∂_t h + (D𝐉 h) ∂_t ũ)` for `h` with values in `u^* T(ℝ × Q)`.  It is the derivative of `∂_s + 𝐉 ∂_t` at `ũ`
  (`lin_eq_linAt`), projected to the tangent space.  The projection is the choice of a connection; if `ũ` is `J̃`-holomorphic it does not change the operator on
  the tangential sections (`SFT.Fredholm.HolomorphicMap`).

## Frames

* `AsymMap.Triv`: a complex trivialization `e(s, t) : F → ξ_{v(s,t)}` which is asymptotic to `Tφ_±⁻¹(0, β_±(t) ·)`, where `φ_±` are special coordinates of the
  orbits and `β_±` smooth loops in the unitary group.  Together with `∂_a`, `R` it gives a frame of `u^* T(ℝ × Q)`.
* **`AsymMap.Triv.endFrame`**: in this frame `D_u` is `∂_s + (i ⊕ J₀) ∂_t + Z`, `Z → 0 ⊕ S_±^{β}` with all derivatives and with the decay `e^{-δ_m|s|}`.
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {Pm Pp : PeriodicOrbit E Q}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : ComplexStr F} {φm φp : SpecialCoord J J₀}
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### The data in the ambient space -/

/-- The tangent map of `Φ`, as a linear map `E → ℝ^ι` (`T_q Q = E`). -/
def tanMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] (Φ : Q → ι → ℝ) (q : Q) : E →L[ℝ] (ι → ℝ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) Φ q

/-- **The extensions of `J̃` and of a projection onto the tangent spaces.** -/
structure Ambient (J : H.CompatibleJ) (Φ : Q → ι → ℝ) where
  emb : IsProperEmbedding E Φ
  /-- the extension of `J̃` -/
  A : (ι → ℝ) → Tgt ι →L[ℝ] Tgt ι
  smooth_A : ContDiff ℝ ∞ A
  ext_A : ∀ (q : Q) (a : ℝ) (v : E), A (Φ q) (a, tanMap E Φ q v) = ((J.Jtilde q (a, v)).1, tanMap E Φ q (J.Jtilde q (a, v)).2)
  /-- the projections -/
  pr : (ι → ℝ) → (ι → ℝ) →L[ℝ] (ι → ℝ)
  smooth_pr : ContDiff ℝ ∞ pr
  pr_mem : ∀ q w, ∃ v : E, pr (Φ q) w = tanMap E Φ q v
  pr_tan : ∀ (q : Q) (v : E), pr (Φ q) (tanMap E Φ q v) = tanMap E Φ q v

/-- **The data exist** for every proper embedding. -/
theorem exists_ambient (J : H.CompatibleJ) {Φ : Q → ι → ℝ} (h : IsProperEmbedding E Φ) : Nonempty (Ambient J Φ) := by
  obtain ⟨A, h1, h2, -⟩ := J.toCylJ.exists_extension h
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · let p : (ι → ℝ) → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun _ => ContinuousLinearMap.id ℝ (ι → ℝ)
    have hp : ContDiff ℝ ∞ p := contDiff_const
    refine ⟨⟨h, A, h1, h2, p, hp, fun q => ?_, fun q => ?_⟩⟩
    · exact (hQ.false q).elim
    · exact (hQ.false q).elim
  obtain ⟨O, π, hO, a1, a2, a3⟩ := exists_open_retraction h
  obtain ⟨χ, O₁, b1, b2, b3, -, b5, b6, -⟩ := exists_contDiff_cutoff h.isClosed_range hO (range_subset_iff.2 a1)
  have c1 : ContDiffOn ℝ ∞ (fun y => Φ (π y)) O := (h.contMDiff.comp_contMDiffOn a3).contDiffOn
  have c2 : ContDiffOn ℝ ∞ (fderiv ℝ fun y => Φ (π y)) O := c1.fderiv_of_isOpen hO (by simp)
  have c3 : ∀ q, fderiv ℝ (fun y => Φ (π y)) (Φ q) = (tanMap E Φ q).comp (show (ι → ℝ) →L[ℝ] E from mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) π (Φ q)) := fun q => by
    have d1 : HasMFDerivAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) π (Φ q) (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) π (Φ q)) :=
      ((a3.contMDiffAt (hO.mem_nhds (a1 q))).mdifferentiableAt (by simp)).hasMFDerivAt
    have d2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) Φ (π (Φ q)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) Φ (π (Φ q))) :=
      ((h.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt
    have d3 : HasFDerivAt (fun y => Φ (π y)) ((tanMap E Φ (π (Φ q))).comp (show (ι → ℝ) →L[ℝ] E from mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) π (Φ q))) (Φ q) :=
      (d2.comp (Φ q) d1).hasFDerivAt
    rw [a2 q] at d3
    exact d3.fderiv
  refine ⟨⟨h, A, h1, h2, fun y => χ y • fderiv ℝ (fun y => Φ (π y)) y, contDiff_cutoff_smul b1 hO b6 c2, fun q w => ?_, fun q v => ?_⟩⟩
  · exact ⟨_, by simp only [b5 _ (b3 (mem_range_self q)), one_smul, c3]; rfl⟩
  · simp only [b5 _ (b3 (mem_range_self q)), one_smul]
    have d1 : HasFDerivAt (fun y => Φ (π y)) (fderiv ℝ (fun y => Φ (π y)) (Φ q)) (Φ q) :=
      ((c1.contDiffAt (hO.mem_nhds (a1 q))).differentiableAt (by simp)).hasFDerivAt
    have d2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) Φ q (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) Φ q) := ((h.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt
    have d3 := d1.hasMFDerivAt.comp q d2
    have d4 : (fun y => Φ (π y)) ∘ Φ = Φ := funext fun q => congrArg Φ (a2 q)
    rw [d4] at d3
    exact congrArg (fun L : E →L[ℝ] (ι → ℝ) => L v) (d3.mfderiv.symm : (fderiv ℝ (fun y => Φ (π y)) (Φ q)).comp (tanMap E Φ q) = tanMap E Φ q)

namespace Ambient

variable {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)

theorem injective_tan (𝒜 : Ambient J Φ) (q : Q) : Injective (tanMap E Φ q) := 𝒜.emb.injective_mfderiv q

theorem isExt (φ : SpecialCoord J J₀) : (𝒜.emb.orbitChart φ.loop).Extends J 𝒜.A := fun q _ a v => 𝒜.ext_A q a v

/-- `𝐉(1, 0) = (0, R)`. -/
theorem A_one (q : Q) : 𝒜.A (Φ q) (1, 0) = (0, tanMap E Φ q (H.reeb q)) := by
  have h := 𝒜.ext_A q 1 0
  rw [map_zero] at h
  have h1 := J.Jtilde_eq q 1 0 (Δ := 0) (Submodule.zero_mem _)
  simp only [zero_smul, add_zero, one_smul, map_zero, neg_zero] at h1
  rw [h, h1]

/-- `𝐉(0, R) = (-1, 0)`. -/
theorem A_reeb (q : Q) : 𝒜.A (Φ q) (0, tanMap E Φ q (H.reeb q)) = (-1, 0) := by
  have h1 := J.Jtilde_eq q 0 1 (Δ := 0) (Submodule.zero_mem _)
  simp only [zero_smul, add_zero, one_smul, map_zero] at h1
  rw [𝒜.ext_A, h1, map_zero]

/-- `𝐉 = J` on `ξ`. -/
theorem A_xi (q : Q) {η : E} (h : η ∈ H.xi q) : 𝒜.A (Φ q) (0, tanMap E Φ q η) = (0, tanMap E Φ q (J.J q η)) := by
  have h1 := J.Jtilde_eq q 0 0 h
  simp only [zero_smul, zero_add, neg_zero] at h1
  rw [𝒜.ext_A, h1]

end Ambient

/-! ### Maps with asymptotic limits -/

/-- **A smooth map `(a, v) : ℝ × S¹ → ℝ × Q` which is asymptotic to `P₊`, `P₋`**, with the weights `δ_m`; the orbits are parametrized by the special
coordinates `φ_±`. -/
structure AsymMap (Φ : Q → ι → ℝ) (δ : ℕ → ℝ) (φm : SpecialCoord J J₀) (Pm : PeriodicOrbit E Q) (φp : SpecialCoord J J₀) (Pp : PeriodicOrbit E Q) where
  a : ℝ × ℝ → ℝ
  v : ℝ × ℝ → Q
  smooth_a : ContDiff ℝ ∞ a
  smooth_v : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ v
  per_a : ∀ s t, a (s, t + 1) = a (s, t)
  per_v : ∀ s t, v (s, t + 1) = v (s, t)
  /-- the asymptotic constants and phases -/
  (rm rp θm θp : ℝ)
  lim_ap : EndLim δ (Ici 0) (fun x => a x - (Pp.T * x.1 + rp)) fun _ => 0
  lim_am : EndLim δ (Iic 0) (fun x => a x - (Pm.T * x.1 + rm)) fun _ => 0
  lim_vp : EndLim δ (Ici 0) (fun x => Φ (v x)) fun t => Φ (φp.loop ((Pp.k * t + θp : ℝ) : S¹))
  lim_vm : EndLim δ (Iic 0) (fun x => Φ (v x)) fun t => Φ (φm.loop ((Pm.k * t + θm : ℝ) : S¹))

namespace AsymMap

variable {Φ : Q → ι → ℝ} {δ : ℕ → ℝ} (u : AsymMap Φ δ φm Pm φp Pp) (𝒜 : Ambient J Φ)

/-- `ũ` as a map to `ℝ × ℝ^ι`. -/
def hat (x : ℝ × ℝ) : Tgt ι := (u.a x, Φ (u.v x))

theorem smooth_hat : ContDiff ℝ ∞ u.hat := u.smooth_a.prodMk u.lim_vp.smooth

theorem per_hat (s t : ℝ) : u.hat (s, t + 1) = u.hat (s, t) := by simp only [hat, u.per_a, u.per_v]

/-- The projection onto `T_{ũ(x)}(ℝ × Q)`. -/
def proj (x : ℝ × ℝ) : Tgt ι →L[ℝ] Tgt ι := idProd (𝒜.pr (Φ (u.v x)))

/-- The term `h ↦ (D𝐉(ũ) h) ∂_t ũ`. -/
def zer (x : ℝ × ℝ) : Tgt ι →L[ℝ] Tgt ι :=
  ((fderiv ℝ 𝒜.A (Φ (u.v x))).comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))).flip (fderiv ℝ u.hat x (0, 1))

theorem zer_apply (x : ℝ × ℝ) (h : Tgt ι) : u.zer 𝒜 x h = fderiv ℝ 𝒜.A (Φ (u.v x)) h.2 (fderiv ℝ u.hat x (0, 1)) := rfl

/-- **The linearized operator** `D_u h = 𝐏(∂_s h + 𝐉(ũ) ∂_t h + (D𝐉(ũ) h) ∂_t ũ)`. -/
def lin (h : ℝ × ℝ → Tgt ι) (x : ℝ × ℝ) : Tgt ι :=
  u.proj 𝒜 x (fderiv ℝ h x (1, 0) + 𝒜.A (Φ (u.v x)) (fderiv ℝ h x (0, 1)) + u.zer 𝒜 x (h x))

/-- `D_u h` is (twice) the derivative of `½(∂_s + 𝐉 ∂_t)` at `ũ` in the direction `h`, projected to the tangent space. -/
theorem lin_eq_linAt (h : ℝ × ℝ → Tgt ι) (x : ℝ × ℝ) : u.lin 𝒜 h x = u.proj 𝒜 x ((2 : ℝ) • SFT.Orbit.linAt 𝒜.A u.hat h x) := by
  rw [SFT.Orbit.linAt, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]; rfl

/-! ### Trivializations -/

/-- **A trivialization of `v^* ξ` over the cylinder** which is asymptotic to those of the special coordinates, twisted by unitary loops `β_±`. -/
structure Triv where
  /-- `e(x) : F → ξ_{v(x)}` -/
  e : ℝ × ℝ → F →L[ℝ] E
  mem : ∀ x w, e x w ∈ H.xi (u.v x)
  inj : ∀ x, Injective (e x)
  surj : ∀ x, ∀ η ∈ H.xi (u.v x), ∃ w, e x w = η
  complex : ∀ x w, J.J (u.v x) (e x w) = e x (J₀.J w)
  per : ∀ s t, e (s, t + 1) = e (s, t)
  (βm βp : UnitaryLoop J₀)
  smooth_m : βm.IsSmooth
  smooth_p : βp.IsSmooth
  lim_p : EndLim δ (Ici 0) (fun x => (tanMap E Φ (u.v x)).comp (e x)) fun t =>
    (tanMap E Φ (φp.loop ((Pp.k * t + θp u : ℝ) : S¹))).comp (((φp.D (Pp.k * t + θp u, 0)).comp (ContinuousLinearMap.inr ℝ ℝ F)).comp (βp.U (t : S¹)))
  lim_m : EndLim δ (Iic 0) (fun x => (tanMap E Φ (u.v x)).comp (e x)) fun t =>
    (tanMap E Φ (φm.loop ((Pm.k * t + θm u : ℝ) : S¹))).comp (((φm.D (Pm.k * t + θm u, 0)).comp (ContinuousLinearMap.inr ℝ ℝ F)).comp (βm.U (t : S¹)))

variable {u} (𝓉 : u.Triv)

/-- `(z, w) ↦ (Re z, (Im z) r + B w)`. -/
def _root_.SFT.Fredholm.mkFrame (r : ι → ℝ) (B : F →L[ℝ] (ι → ℝ)) : SumV F →L[ℝ] Tgt ι :=
  ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ F)).prod
    ((Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ F)).smulRight r + B.comp (ContinuousLinearMap.snd ℝ ℂ F))).comp (sumE F : SumV F →L[ℝ] ℂ × F)

theorem _root_.SFT.Fredholm.mkFrame_apply (r : ι → ℝ) (B : F →L[ℝ] (ι → ℝ)) (z : SumV F) :
    mkFrame r B z = ((sumE F z).1.re, (sumE F z).1.im • r + B (sumE F z).2) := rfl

theorem _root_.SFT.Fredholm.contDiff_mkFrame : ContDiff ℝ ∞ fun p : (ι → ℝ) × (F →L[ℝ] (ι → ℝ)) => mkFrame p.1 p.2 := by
  have h : (fun p : (ι → ℝ) × (F →L[ℝ] (ι → ℝ)) => mkFrame p.1 p.2) = fun p =>
      ((ContinuousLinearMap.inl ℝ ℝ (ι → ℝ)).comp (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ F)) + (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ)).comp
        ((Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ F)).smulRight p.1 + p.2.comp (ContinuousLinearMap.snd ℝ ℂ F))).comp (sumE F : SumV F →L[ℝ] ℂ × F) :=
    funext fun p => ContinuousLinearMap.ext fun z => Prod.ext (by simp [mkFrame_apply]) (by simp [mkFrame_apply])
  rw [h]
  exact (contDiff_const.add (contDiff_const.clm_comp ((contDiff_const.smulRight contDiff_fst).add (contDiff_snd.clm_comp contDiff_const)))).clm_comp contDiff_const

/-- **The frame of `u^* T(ℝ × Q)`**: `(z, w) ↦ (Re z, TΦ((Im z) R + e w))`. -/
def Triv.G (x : ℝ × ℝ) : SumV F →L[ℝ] Tgt ι := mkFrame (𝒜.A (Φ (u.v x)) (1, 0)).2 ((tanMap E Φ (u.v x)).comp (𝓉.e x))

theorem Triv.G_apply (x : ℝ × ℝ) (z : SumV F) : 𝓉.G 𝒜 x z =
    ((sumE F z).1.re, tanMap E Φ (u.v x) ((sumE F z).1.im • H.reeb (u.v x) + 𝓉.e x (sumE F z).2)) := by
  rw [Triv.G, mkFrame_apply, 𝒜.A_one, map_add, map_smul]; rfl

theorem Triv.injective_G (x : ℝ × ℝ) : Injective (𝓉.G 𝒜 x) := (injective_iff_map_eq_zero _).2 fun z hz => by
  rw [𝓉.G_apply] at hz
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hz
  have h3 : (sumE F z).1.im • H.reeb (u.v x) + 𝓉.e x (sumE F z).2 = 0 := 𝒜.injective_tan _ (h2.trans (map_zero _).symm)
  have h4 : (sumE F z).1.im = 0 := by
    have h5 := congrArg (fun w => H.lam (u.v x) ![w]) h3
    have h6 : H.lam (u.v x) ![(0 : E)] = 0 := H.mem_xi.1 (Submodule.zero_mem _)
    simp only [H.lam_add, H.lam_smul, H.lam_reeb, H.mem_xi.1 (𝓉.mem x _), mul_one, add_zero, h6] at h5
    exact h5
  rw [h4, zero_smul, zero_add] at h3
  exact sumV_ext (by rw [map_zero]; exact Complex.ext h1 h4) (by rw [map_zero]; exact 𝓉.inj x (h3.trans (map_zero _).symm))

/-- The image of the frame is `T_{ũ(x)}(ℝ × Q)`. -/
theorem Triv.exists_G (x : ℝ × ℝ) (a : ℝ) (η : E) : ∃ z, 𝓉.G 𝒜 x z = (a, tanMap E Φ (u.v x) η) := by
  have h1 : η - H.lam (u.v x) ![η] • H.reeb (u.v x) ∈ H.xi (u.v x) := by
    refine H.mem_xi.2 ?_
    have h2 : H.lam (u.v x) ![η] = H.lam (u.v x) ![(η - H.lam (u.v x) ![η] • H.reeb (u.v x)) + H.lam (u.v x) ![η] • H.reeb (u.v x)] := by rw [sub_add_cancel]
    rw [H.lam_add, H.lam_smul, H.lam_reeb, mul_one] at h2
    linarith
  obtain ⟨w, hw⟩ := 𝓉.surj x _ h1
  refine ⟨(sumE F).symm (⟨a, H.lam (u.v x) ![η]⟩, w), ?_⟩
  rw [𝓉.G_apply, ContinuousLinearEquiv.apply_symm_apply]
  simp only [hw]
  rw [add_sub_cancel]

theorem Triv.G_J (x : ℝ × ℝ) (z : SumV F) : 𝒜.A (Φ (u.v x)) (𝓉.G 𝒜 x z) = 𝓉.G 𝒜 x ((sumCS J₀).J z) := by
  have h1 : sumE F ((sumCS J₀).J z) = (iStr.J (sumE F z).1, J₀.J (sumE F z).2) := sumE_sumMap _ _ _
  have h2 : iStr.J (sumE F z).1 = Complex.I * (sumE F z).1 := rfl
  rw [𝓉.G_apply, 𝓉.G_apply, 𝒜.ext_A, J.Jtilde_eq _ _ _ (𝓉.mem x _), 𝓉.complex, h1, h2]
  simp

theorem frame_eq_tanMap (𝒜 : Ambient J Φ) {φ : SpecialCoord J J₀} {τ : ℝ} (hγ : SolvesReeb H φ.loop τ) (hτ : τ ≠ 0) (r : ℝ) (z : SumV F) :
    (𝒜.emb.orbitChart φ.loop).frame τ r z = ((sumE F z).1.re, tanMap E Φ (φ.loop (r : S¹)) ((sumE F z).1.im • H.reeb (φ.loop (r : S¹)) + φ.D (r, 0) (0, (sumE F z).2))) := by
  rw [OrbitChart.frame_eq, frameQ_eq hγ hτ]; rfl

/-- The frames at the ends. -/
theorem mkFrame_end (𝒜 : Ambient J Φ) {P : PeriodicOrbit E Q} {φ : SpecialCoord J J₀} (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (θ : ℝ) (β : UnitaryLoop J₀) (t : ℝ) :
    mkFrame (𝒜.A (Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) (1, 0)).2
      ((tanMap E Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))).comp (((φ.D (P.k * t + θ, 0)).comp (ContinuousLinearMap.inr ℝ ℝ F)).comp (β.U (t : S¹)))) =
    (𝒜.emb.orbitChart φ.loop).frameT P θ β t := ContinuousLinearMap.ext fun z => by
  have h : (𝒜.emb.orbitChart φ.loop).frameT P θ β t z = (𝒜.emb.orbitChart φ.loop).frame P.minPeriod (P.k * t + θ) (twMap β t z) := rfl
  rw [h, frame_eq_tanMap 𝒜 (hφ.solves hP) P.minPeriod_pos.ne', sumE_twMap, mkFrame_apply, 𝒜.A_one, map_add, map_smul]; rfl

variable (hPm : IsReebOrbit H Pm) (hPp : IsReebOrbit H Pp) (hφm : φm.IsFor Pm) (hφp : φp.IsFor Pp)

include hPp hφp in
theorem Triv.lim_Gp : EndLim δ (Ici 0) (𝓉.G 𝒜) ((𝒜.emb.orbitChart φp.loop).frameT Pp u.θp 𝓉.βp) :=
  (((u.lim_vp.comp (𝓕 := fun y => (𝒜.A y (1, 0)).2) (contDiff_snd.comp (𝒜.smooth_A.clm_apply contDiff_const))).prodMk 𝓉.lim_p).comp contDiff_mkFrame).congr rfl
    (funext fun t => (mkFrame_end 𝒜 hPp hφp u.θp 𝓉.βp t).symm)

include hPm hφm in
theorem Triv.lim_Gm : EndLim δ (Iic 0) (𝓉.G 𝒜) ((𝒜.emb.orbitChart φm.loop).frameT Pm u.θm 𝓉.βm) :=
  (((u.lim_vm.comp (𝓕 := fun y => (𝒜.A y (1, 0)).2) (contDiff_snd.comp (𝒜.smooth_A.clm_apply contDiff_const))).prodMk 𝓉.lim_m).comp contDiff_mkFrame).congr rfl
    (funext fun t => (mkFrame_end 𝒜 hPm hφm u.θm 𝓉.βm t).symm)

variable (u)

/-- `∂_t ũ` at the ends. -/
theorem lim_dt_p : EndLim δ (Ici 0) (fun x => fderiv ℝ u.hat x (0, 1)) fun t => (0, deriv (fun t : ℝ => Φ (φp.loop ((Pp.k * t + u.θp : ℝ) : S¹))) t) := by
  refine (u.lim_ap.dt.prodMk u.lim_vp.dt).congr (funext fun x => ?_) (funext fun t => by simp)
  have h1 := (u.smooth_a.differentiable (by simp) x).hasFDerivAt
  have h2 := h1.sub (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x)).const_mul Pp.T).add_const u.rp)
  have h3 := h1.prodMk (u.lim_vp.smooth.differentiable (by simp) x).hasFDerivAt
  have h2' : HasFDerivAt (fun x => u.a x - (Pp.T * x.1 + u.rp)) _ x := h2
  have h3' : HasFDerivAt u.hat _ x := h3
  rw [h2'.fderiv, h3'.fderiv]; simp

theorem lim_dt_m : EndLim δ (Iic 0) (fun x => fderiv ℝ u.hat x (0, 1)) fun t => (0, deriv (fun t : ℝ => Φ (φm.loop ((Pm.k * t + u.θm : ℝ) : S¹))) t) := by
  refine (u.lim_am.dt.prodMk u.lim_vm.dt).congr (funext fun x => ?_) (funext fun t => by simp)
  have h1 := (u.smooth_a.differentiable (by simp) x).hasFDerivAt
  have h2 := h1.sub (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x)).const_mul Pm.T).add_const u.rm)
  have h3 := h1.prodMk (u.lim_vm.smooth.differentiable (by simp) x).hasFDerivAt
  have h2' : HasFDerivAt (fun x => u.a x - (Pm.T * x.1 + u.rm)) _ x := h2
  have h3' : HasFDerivAt u.hat _ x := h3
  rw [h2'.fderiv, h3'.fderiv]; simp

/-- The term of order zero as a smooth function of `Φ ∘ v` and `∂_t ũ`. -/
def _root_.SFT.Fredholm.Ambient.zerF (𝒜 : Ambient J Φ) (p : (ι → ℝ) × Tgt ι) : Tgt ι →L[ℝ] Tgt ι :=
  ((fderiv ℝ 𝒜.A p.1).comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))).flip p.2

theorem _root_.SFT.Fredholm.Ambient.contDiff_zerF : ContDiff ℝ ∞ 𝒜.zerF := by
  have h1 : ContDiff ℝ ∞ fun p : (ι → ℝ) × Tgt ι => (fderiv ℝ 𝒜.A p.1).comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)) :=
    ((𝒜.smooth_A.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_comp contDiff_const
  exact ((ContinuousLinearMap.flipₗᵢ ℝ (Tgt ι) (Tgt ι) (Tgt ι)).contDiff.comp h1).clm_apply contDiff_snd

theorem contDiff_idProd' : ContDiff ℝ ∞ fun T : (ι → ℝ) →L[ℝ] (ι → ℝ) => idProd T :=
  contDiff_iff_contDiffAt.2 fun _ => contDiffAt_idProd contDiffAt_id

variable {u}

theorem _root_.SFT.Fredholm.Ambient.contDiff_loop (𝒜 : Ambient J Φ) (φ : SpecialCoord J J₀) : ContDiff ℝ ∞ fun t : ℝ => Φ (φ.loop (t : S¹)) :=
  contDiff_iff_contDiffAt.2 fun t => ContDiffAt.comp (g := (𝒜.emb.orbitChart φ.loop).psi) (f := fun t : ℝ => (t, (0 : F))) t
    ((𝒜.emb.orbitChart φ.loop).contDiffAt_psi ((𝒜.emb.orbitChart φ.loop).axis_mem t)) (contDiff_id.prodMk contDiff_const).contDiffAt

/-- `𝐏 G = G`. -/
theorem Triv.proj_G (x : ℝ × ℝ) (z : SumV F) : u.proj 𝒜 x (𝓉.G 𝒜 x z) = 𝓉.G 𝒜 x z := by
  rw [𝓉.G_apply, proj, idProd_apply, 𝒜.pr_tan]

theorem proj_frameT (𝒜 : Ambient J Φ) {P : PeriodicOrbit E Q} {φ : SpecialCoord J J₀} (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (θ : ℝ) (β : UnitaryLoop J₀) (t : ℝ) (z : SumV F) :
    idProd (𝒜.pr (Φ (φ.loop ((P.k * t + θ : ℝ) : S¹)))) ((𝒜.emb.orbitChart φ.loop).frameT P θ β t z) = (𝒜.emb.orbitChart φ.loop).frameT P θ β t z := by
  have h : (𝒜.emb.orbitChart φ.loop).frameT P θ β t z = (𝒜.emb.orbitChart φ.loop).frame P.minPeriod (P.k * t + θ) (twMap β t z) := rfl
  rw [h, frame_eq_tanMap 𝒜 (hφ.solves hP) P.minPeriod_pos.ne', idProd_apply, 𝒜.pr_tan]

variable (u) in
theorem lim_zer_p : EndLim δ (Ici 0) (u.zer 𝒜) fun t => 𝒜.zerF (Φ (φp.loop ((Pp.k * t + u.θp : ℝ) : S¹)), (0, deriv (fun t : ℝ => Φ (φp.loop ((Pp.k * t + u.θp : ℝ) : S¹))) t)) := by
  have h := (u.lim_vp.prodMk u.lim_dt_p).comp 𝒜.contDiff_zerF
  exact h

variable (u) in
theorem lim_zer_m : EndLim δ (Iic 0) (u.zer 𝒜) fun t => 𝒜.zerF (Φ (φm.loop ((Pm.k * t + u.θm : ℝ) : S¹)), (0, deriv (fun t : ℝ => Φ (φm.loop ((Pm.k * t + u.θm : ℝ) : S¹))) t)) := by
  have h := (u.lim_vm.prodMk u.lim_dt_m).comp 𝒜.contDiff_zerF
  exact h

/-- A choice of smooth left inverses. -/
irreducible_def linv : (SumV F →L[ℝ] Tgt ι) → Tgt ι →L[ℝ] SumV F := (exists_leftInv (SumV F) (Tgt ι)).choose_spec.choose

theorem linv_spec : ∃ U : Set (SumV F →L[ℝ] Tgt ι), IsOpen U ∧ (∀ A : SumV F →L[ℝ] Tgt ι, Injective A → A ∈ U) ∧ ContDiffOn ℝ ∞ (linv (F := F) (ι := ι)) U ∧
    ∀ A ∈ U, ∀ v, linv A (A v) = v := by
  simp only [linv]
  exact ⟨_, (exists_leftInv (SumV F) (Tgt ι)).choose_spec.choose_spec⟩

theorem linv_apply {A : SumV F →L[ℝ] Tgt ι} (h : Injective A) (v : SumV F) : linv A (A v) = v := by
  obtain ⟨U, -, h1, -, h2⟩ := linv_spec (F := F) (ι := ι)
  exact h2 A (h1 A h) v

theorem lim_linv {I : Set ℝ} (hI : IsClosed I) {G : ℝ × ℝ → SumV F →L[ℝ] Tgt ι} {g : ℝ → SumV F →L[ℝ] Tgt ι} (h : EndLim δ I G g) (hG : ∀ x, Injective (G x))
    (hg : ∀ t, Injective (g t)) : EndLim δ I (fun x => linv (G x)) fun t => linv (g t) := by
  obtain ⟨U, h0, h1, h2, -⟩ := linv_spec (F := F) (ι := ι)
  exact h.comp_on h0 h2 hI (fun x => h1 _ (hG x)) fun t => h1 _ (hg t)

theorem end_eq (𝒜 : Ambient J Φ) {P : PeriodicOrbit E Q} {φ : SpecialCoord J J₀} (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (θ : ℝ) {β : UnitaryLoop J₀} (h : β.IsSmooth)
    (t : ℝ) (z : SumV F) :
    ((linv ((𝒜.emb.orbitChart φ.loop).frameT P θ β t)).comp (idProd (𝒜.pr (Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))))))
      (𝒜.A (Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) (deriv ((𝒜.emb.orbitChart φ.loop).frameT P θ β) t z) +
        𝒜.zerF (Φ (φ.loop ((P.k * t + θ : ℝ) : S¹)), (0, deriv (fun t : ℝ => Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) t))
          ((𝒜.emb.orbitChart φ.loop).frameT P θ β t z)) = sumS (twOrbit hP hφ θ h).1 (t : S¹) z := by
  have h1 := frameT_end (𝒜.emb.orbitChart φ.loop) hP hφ 𝒜.smooth_A (𝒜.isExt φ) h (𝒜.contDiff_loop φ) t z (θ := θ)
  refine (congrArg (fun w => ((linv ((𝒜.emb.orbitChart φ.loop).frameT P θ β t)).comp (idProd (𝒜.pr (Φ (φ.loop ((P.k * t + θ : ℝ) : S¹)))))) w) h1).trans ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [proj_frameT 𝒜 hP hφ, linv_apply (OrbitChart.injective_frameT _ _ t)]

variable (u) in
theorem lim_proj_p : EndLim δ (Ici 0) (u.proj 𝒜) fun t => idProd (𝒜.pr (Φ (φp.loop ((Pp.k * t + u.θp : ℝ) : S¹)))) := by
  have h := u.lim_vp.comp (contDiff_idProd'.comp 𝒜.smooth_pr)
  exact h

variable (u) in
theorem lim_proj_m : EndLim δ (Iic 0) (u.proj 𝒜) fun t => idProd (𝒜.pr (Φ (φm.loop ((Pm.k * t + u.θm : ℝ) : S¹)))) := by
  have h := u.lim_vm.comp (contDiff_idProd'.comp 𝒜.smooth_pr)
  exact h

/-- **The frame with its limits**: in it, the linearized operator is `∂_s + (i ⊕ J₀) ∂_t + Z` with `Z → 0 ⊕ S_±^{β_±}`. -/
def Triv.endFrame : EndFrame J₀ (Tgt ι) δ (twOrbit hPm hφm u.θm 𝓉.smooth_m).1 (twOrbit hPp hφp u.θp 𝓉.smooth_p).1 where
  j x := 𝒜.A (Φ (u.v x))
  c := u.zer 𝒜
  G := 𝓉.G 𝒜
  L x := (linv (𝓉.G 𝒜 x)).comp (u.proj 𝒜 x)
  jp t := 𝒜.A (Φ (φp.loop ((Pp.k * t + u.θp : ℝ) : S¹)))
  jm t := 𝒜.A (Φ (φm.loop ((Pm.k * t + u.θm : ℝ) : S¹)))
  cp t := 𝒜.zerF (Φ (φp.loop ((Pp.k * t + u.θp : ℝ) : S¹)), (0, deriv (fun t : ℝ => Φ (φp.loop ((Pp.k * t + u.θp : ℝ) : S¹))) t))
  cm t := 𝒜.zerF (Φ (φm.loop ((Pm.k * t + u.θm : ℝ) : S¹)), (0, deriv (fun t : ℝ => Φ (φm.loop ((Pm.k * t + u.θm : ℝ) : S¹))) t))
  Gp := (𝒜.emb.orbitChart φp.loop).frameT Pp u.θp 𝓉.βp
  Gm := (𝒜.emb.orbitChart φm.loop).frameT Pm u.θm 𝓉.βm
  Lp t := (linv ((𝒜.emb.orbitChart φp.loop).frameT Pp u.θp 𝓉.βp t)).comp (idProd (𝒜.pr (Φ (φp.loop ((Pp.k * t + u.θp : ℝ) : S¹)))))
  Lm t := (linv ((𝒜.emb.orbitChart φm.loop).frameT Pm u.θm 𝓉.βm t)).comp (idProd (𝒜.pr (Φ (φm.loop ((Pm.k * t + u.θm : ℝ) : S¹)))))
  per_j s t := by simp only [u.per_v]
  per_c s t := by simp only [zer, u.per_v, EndFrame.fderiv_per u.per_hat]
  per_G s t := by simp only [Triv.G, u.per_v, 𝓉.per]
  per_L s t := by simp only [Triv.G, proj, u.per_v, 𝓉.per]
  lim_jp := u.lim_vp.comp 𝒜.smooth_A
  lim_jm := u.lim_vm.comp 𝒜.smooth_A
  lim_cp := u.lim_zer_p 𝒜
  lim_cm := u.lim_zer_m 𝒜
  lim_Gp := 𝓉.lim_Gp 𝒜 hPp hφp
  lim_Gm := 𝓉.lim_Gm 𝒜 hPm hφm
  lim_Lp := (lim_linv isClosed_Ici (𝓉.lim_Gp 𝒜 hPp hφp) (𝓉.injective_G 𝒜) (OrbitChart.injective_frameT _ _)).clm_comp (u.lim_proj_p 𝒜)
  lim_Lm := (lim_linv isClosed_Iic (𝓉.lim_Gm 𝒜 hPm hφm) (𝓉.injective_G 𝒜) (OrbitChart.injective_frameT _ _)).clm_comp (u.lim_proj_m 𝒜)
  left x z := by rw [ContinuousLinearMap.comp_apply, 𝓉.proj_G, linv_apply (𝓉.injective_G 𝒜 x)]
  complex x z := 𝓉.G_J 𝒜 x z
  end_p t z := end_eq 𝒜 hPp hφp u.θp 𝓉.smooth_p t z
  end_m t z := end_eq 𝒜 hPm hφm u.θm 𝓉.smooth_m t z

/-- The projection of the frame is the projection onto `u^* T(ℝ × Q)`. -/
theorem Triv.endFrame_P (x : ℝ × ℝ) : (𝓉.endFrame 𝒜 hPm hPp hφm hφp).P x = u.proj 𝒜 x := ContinuousLinearMap.ext fun w => by
  obtain ⟨η, hη⟩ := 𝒜.pr_mem (u.v x) w.2
  obtain ⟨z, hz⟩ := 𝓉.exists_G 𝒜 x w.1 η
  have h1 : u.proj 𝒜 x w = 𝓉.G 𝒜 x z := by rw [hz, proj, idProd_apply, hη]
  change 𝓉.G 𝒜 x (linv (𝓉.G 𝒜 x) (u.proj 𝒜 x w)) = _
  rw [h1, linv_apply (𝓉.injective_G 𝒜 x)]

/-- **The operator of the frame is `D_u`.** -/
theorem Triv.endFrame_fnW (h : ℝ × ℝ → Tgt ι) (x : ℝ × ℝ) : (𝓉.endFrame 𝒜 hPm hPp hφm hφp).fnW h x = u.lin 𝒜 h x := by
  rw [EndFrame.fnW, 𝓉.endFrame_P]; rfl

end AsymMap

end SFT.Fredholm
