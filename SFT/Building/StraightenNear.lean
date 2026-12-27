import SFT.Orbit.StraightenLimit
import SFT.Orbit.StraightenVary
import SFT.Orbit.StraightenExample
import SFT.Orbit.StraightenSwap
import SFT.Building.StraightenLarge
import SFT.Building.StraightenDomainDiscs
import SFT.Building.PiecesNearNeck
import SFT.Building.TransitionPunctures

/-!
# The straightened end is near the given end for large depths

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 11.2; *Polyfold and SFT Notes II* (arXiv 1808.04939), Propositions 3.9, 3.46 and 3.48.

A map `w` near a puncture is `(ε T s + c, e(γ(ε k t + m))) + h` with `h ∈ H^{3,δ₀}`, `ε = ± 1`.  It is straightened at the depth `ℓ` in another coordinate `Γ(z)` of the disc.

* `flipT`, `flipO`: the change of the sign of the first component, on the values and on the spaces; it reduces `ε = -1` to `ε = 1`.
* `exists_extRet`: a smooth map `F : ℝᴺ' → ℝᴺ`, equal to `e ∘ r` near `Q`, where `r` is the retraction to `Q`.
* **`eventually_straight_near`**: the straightened map is `(ε T s + c', e(γ(ε k t + m'))) + h'` with `(c', m', h')` near `(c, m, h)`, for all large `ℓ`; the third component in the norm of `H^{3,δ₀}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric MeasureTheory
open scoped Manifold ContDiff
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General
open GWMemoir.Neck (IsCutoff HalfP)

noncomputable section

namespace SFT

open PointedDisk DiskPair

local notation "S¹" => AddCircle (1 : ℝ)

/-! ## 1. The sign -/

section Flip

variable {N : ℕ}

/-- `(a, q) ↦ (ε a, q)`. -/
def flipT (ε : ℤ) (v : Tgt N) : Tgt N := ((ε : ℝ) * v.1, v.2)

theorem flipT_add (ε : ℤ) (v v' : Tgt N) : flipT ε (v + v') = flipT ε v + flipT ε v' := Prod.ext (mul_add _ _ _) rfl

theorem flipT_flipT {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (v : Tgt N) : flipT ε (flipT ε v) = v := by
  rcases hε with rfl | rfl <;> refine Prod.ext ?_ rfl <;> simp [flipT]

/-- The factors of the coordinates. -/
def flipC (N : ℕ) (ε : ℤ) : Option (Fin N) → ℝ
  | none => ε
  | some _ => 1

theorem crd_flipT (ε : ℤ) (v : Tgt N) (i : Option (Fin N)) : crd i (flipT ε v) = flipC N ε i * crd i v := by
  cases i with
  | none => rfl
  | some i => exact (one_mul _).symm

variable {w : ℕ → ℝ} {w0 : 0 ≤ w 0} {wmono : StrictMono w}

variable (N w w0 wmono) in
/-- `(ε h_a, h_u)`. -/
def flipO (ε : ℤ) : ScOperator (orbitSc N w w0 wmono) (orbitSc N w w0 wmono) := piOp fun i => (ScOperator.smulOp _ (flipC N ε i)).comp (projOp _ i)

theorem valP_flipO (ε : ℤ) (h : (orbitSc N w w0 wmono) 0) (p : HalfP) : valP (flipO N w w0 wmono ε 0 h) p = flipT ε (valP h p) := crd_ext fun i => by
  rw [crd_flipT, valP, valP, crd_ofCrd, crd_ofCrd]
  exact congrFun (congrArg Subtype.val (map_smul (fnEquiv (modP w w0 wmono) halfPos 0 (two_le_three_add 0)) (flipC N ε i) (h i).1)) p

/-- `t ↦ γ(ε t)`. -/
def signLoop {X : Type*} (ε : ℤ) (γ : S¹ → X) : S¹ → X := fun t => γ (ε • t)

theorem isLoopEmbedding_signLoop {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {γ : S¹ → RN N} (h : IsLoopEmbedding 𝓘(ℝ, RN N) γ) : IsLoopEmbedding 𝓘(ℝ, RN N) (signLoop ε γ) := by
  rcases hε with rfl | rfl
  · rwa [show signLoop 1 γ = γ from funext fun t => congrArg γ (one_zsmul t)]
  · rw [show signLoop (-1) γ = revLoop γ from funext fun t => congrArg γ (neg_one_zsmul t)]
    exact h.rev

theorem circleMean_sign {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {k : ℤ} {f : S¹ → S¹} (hf : ∃ ℓ : C(S¹, ℝ), ∀ t, (ℓ t : S¹) = f t - (ε * k) • t) : circleMean k (fun t => ε • f t) = ε • circleMean (ε * k) f := by
  obtain ⟨ℓ, h⟩ := hf
  have h1 : ∀ t, (((ε : ℝ) • ℓ : C(S¹, ℝ)) t : S¹) = ε • f t - k • t := fun t => by
    rw [ContinuousMap.smul_apply, smul_eq_mul, ← zsmul_eq_mul, AddCircle.coe_zsmul, h, smul_sub, smul_smul, ← mul_assoc]
    rcases hε with rfl | rfl <;> simp
  rw [circleMean_eq h1, circleMean_eq h, map_smul, smul_eq_mul, ← zsmul_eq_mul, AddCircle.coe_zsmul]

theorem exists_lift_of_hasDegree {f : S¹ → S¹} {k : ℤ} (h : HasDegree f k) : ∃ ℓ : C(S¹, ℝ), ∀ t, (ℓ t : S¹) = f t - k • t := by
  obtain ⟨F, hF, h1, h2⟩ := h
  have hp : Function.Periodic (fun t : ℝ => F t - k * t) 1 := fun t => by simp only [h2]; ring
  refine ⟨⟨hp.lift, continuous_quot_lift _ (hF.sub (continuous_const.mul continuous_id))⟩, fun t => ?_⟩
  obtain ⟨t, rfl⟩ := surjective_coeCircle t
  change ((hp.lift (t : S¹) : ℝ) : S¹) = _
  rw [hp.lift_coe, AddCircle.coe_sub, h1, ← zsmul_eq_mul, AddCircle.coe_zsmul]

end Flip

/-! ## 2. The retraction as a smooth map of the vector spaces -/

section Ext

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] {N : ℕ}

theorem exists_extRet [CompactSpace Q] (C : StdChoice E Q) {e : Q → RN N} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ e) :
    ∃ F : RN C.N → RN N, ContDiff ℝ ∞ F ∧ ∃ V : Set (RN C.N), IsOpen V ∧ (∀ q, C.emb q ∈ V) ∧ ∀ y ∈ V, F y = e (C.ret y) := by
  have hK : IsClosed (range C.emb) := (isCompact_range C.isEmb.contMDiff.continuous).isClosed
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, RN C.N) (n := ⊤) C.isOpen_tube.isClosed_compl hK (disjoint_compl_left_iff_subset.2 (by rintro _ ⟨q, rfl⟩; exact C.mem_tube q))
  have hs : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.1 f.contMDiff
  refine ⟨fun y => f y • e (C.ret y), contDiff_iff_contDiffAt.2 fun y => ?_, interior {y | f y = 1}, isOpen_interior, fun q => mem_interior_iff_mem_nhds.2 ((hf1.filter_mono (nhds_le_nhdsSet (mem_range_self q)))), fun y hy => ?_⟩
  · by_cases hy : y ∈ C.tube
    · exact hs.contDiffAt.smul (contMDiffAt_iff_contDiffAt.1 (he.contMDiffAt.comp y (C.contMDiffOn_ret.contMDiffAt (C.isOpen_tube.mem_nhds hy))))
    · have h1 : ∀ᶠ z in 𝓝 y, f z = 0 := hf0.filter_mono (nhds_le_nhdsSet hy)
      exact (contDiffAt_const (c := (0 : RN N))).congr_of_eventuallyEq (h1.mono fun z hz => by simp only [hz, zero_smul])
  · have h1 : f y = 1 := interior_subset (s := {y | f y = 1}) hy
    simp only [h1, one_smul]

end Ext

/-! ## 3. Maps between the spaces of the ends -/

section Push

variable {N M : ℕ} {D : DiskPair} {o : WOrbitRN N} {o' : WOrbitRN M}

/-- `v ↦ (Id × f) ∘ v`. -/
def pushX (F : OrbitMap o o') {γ₀ : S¹ → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (v : EndX D o) : EndX D o' := resX (F.mapZD D (fillX hγ₀ x₀ y₀ v))

theorem pushX_val (F : OrbitMap o o') {γ₀ : S¹ → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (v : EndX D o) (z : D.X.Punct) : (pushX F hγ₀ x₀ y₀ v).1 z = tmap F.f (v.1 z) := by
  conv_rhs => rw [← resX_fillX hγ₀ x₀ y₀ v]
  rfl

theorem continuous_pushX (F : OrbitMap o o') {γ₀ : S¹ → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) : Continuous (pushX F hγ₀ x₀ y₀) :=
  continuous_resX.comp ((continuousOn_univ.1 (F.proposition_3_9 D).continuousOn).comp (continuous_fillX hγ₀ x₀ y₀))

end Push

/-! ## 4. The limit for large depths -/

section Limit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {C : StdChoice E Q} {P : PeriodicOrbit E Q} {N : ℕ}

/-- The orbit `t ↦ γ(ε t)` in `ℝᴺ`, with the weights `w`. -/
def signOrb (P : PeriodicOrbit E Q) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {γ : S¹ → RN N} (hγ : IsLoopEmbedding 𝓘(ℝ, RN N) γ) {w : ℕ → ℝ} (w0 : 0 < w 0) (wmono : StrictMono w) : WOrbitRN N where
  toEmbeddedOrbit := EmbeddedOrbit.mk' (isLoopEmbedding_signLoop hε hγ) P.T_pos P.one_le
  δ := w
  δ_pos := w0
  δ_mono := wmono

theorem mem_signOrb {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {γ : S¹ → RN N} (hγ : IsLoopEmbedding 𝓘(ℝ, RN N) γ) {w : ℕ → ℝ} (w0 : 0 < w 0) (wmono : StrictMono w) : signLoop ε γ ∈ (signOrb P hε hγ w0 wmono).cls := ⟨0, shiftLoop_zero _⟩

theorem sign_smul_smul {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (t : S¹) : ε • ε • t = t := by rcases hε with rfl | rfl <;> simp

theorem sign_mul_self {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num

/-- The orbit cylinder with the sign. -/
theorem orbQ_signOrb {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {γ : S¹ → RN N} (hγ : IsLoopEmbedding 𝓘(ℝ, RN N) γ) {w : ℕ → ℝ} (w0 : 0 < w 0) (wmono : StrictMono w) (c m : ℝ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    orbQ (signOrb P hε hγ w0 wmono) (signLoop ε γ) c (m : S¹) (upP p).1.1 (upP p).2 = flipT ε (stdEnd (loopR γ) (ε * P.T) (ε * P.k : ℤ) (ε * c) (ε * m) p) := by
  have e1 : (upP p).1.1 = p.1 := max_eq_left hp
  refine Prod.ext ?_ ?_
  · change P.T * (upP p).1.1 + c = ε * (ε * P.T * p.1 + ε * c)
    rw [e1]; linear_combination (-(P.T * p.1) - c) * sign_mul_self hε
  · change γ (ε • (P.k • ((p.2 : ℝ) : S¹) + (m : S¹))) = γ ((((ε * P.k : ℤ) : ℝ) * p.2 + ε * m : ℝ) : S¹)
    congr 1
    rw [AddCircle.coe_add, ← zsmul_eq_mul, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_zsmul, smul_add, mul_smul, natCast_zsmul]

theorem continuous_upP' : Continuous upP :=
  (Continuous.subtype_mk (by fun_prop) _).prodMk ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd)

/-- **The straightened end is near the given end** for all large `ℓ`. -/
theorem eventually_straight_near [T2Space Q] [CompactSpace Q] (G : StdLoop C P) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {e : Q → RN N} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ e) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (hγe : IsLoopEmbedding 𝓘(ℝ, RN N) (e ∘ γ.1))
    {Θ : RN N → RN C.N} (hΘs : ContDiff ℝ ∞ Θ) (hΘ : ∀ q, Θ (e q) = C.emb q) {w : ℕ → ℝ} (w0 : 0 < w 0) (wmono : StrictMono w) (hw2 : ∀ m, w m < 2 * Real.pi) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {OW : Set W} (hOW : IsOpen OW)
    {Γ Γ' : DiscFamily W OW} {θ₀ : W} (hθ : θ₀ ∈ OW) (hΓ : ∀ z, Γ'.G (θ₀, Γ.G (θ₀, z)) = z) {v : ℂ → ℝ × Q} {c m : ℝ} {h : (posSc N w w0.le wmono) 0}
    (hv : ∀ p : ℝ × ℝ, 0 ≤ p.1 → (((v (expPolar p)).1, e (v (expPolar p)).2) : Tgt N) = stdEnd (loopR (e ∘ γ.1)) (ε * P.T) (ε * P.k : ℤ) c m p + halfP h (upP p)) {U : Set (ℝ × ℝ × (posSc N w w0.le wmono) 0)} (hU : U ∈ 𝓝 (c, m, h)) :
    ∀ᶠ ℓ : ℝ in atTop, ∃ x ∈ U, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (((orbRhoZ G ε ℓ (fun ζ => v (Γ'.G (θ₀, ζ))) (Γ.G (θ₀, expPolar p))).1, e (orbRhoZ G ε ℓ (fun ζ => v (Γ'.G (θ₀, ζ))) (Γ.G (θ₀, expPolar p))).2) : Tgt N) =
      stdEnd (loopR (e ∘ γ.1)) (ε * P.T) (ε * P.k : ℤ) x.1 x.2.1 p + halfP x.2.2 (upP p) := by
  classical
  -- the two orbits
  have hG : IsLoopEmbedding 𝓘(ℝ, RN C.N) (C.emb ∘ G.γ.1) :=
    isCircleEmbedding_iff_isLoopEmbedding.1 ((isCircleEmbedding_iff_isLoopEmbedding.2 ⟨G.γ.2.smooth, G.γ.2.inj, G.γ.2.immersion⟩).comp_isProperEmbedding C.isEmb)
  let o := signOrb P hε hγe w0 wmono
  let o' := signOrb P hε hG w0 wmono
  have hγ₀ : signLoop ε (e ∘ γ.1) ∈ o.cls := mem_signOrb hε hγe w0 wmono
  have hγ₁ : signLoop ε (C.emb ∘ G.γ.1) ∈ o'.cls := mem_signOrb hε hG w0 wmono
  obtain ⟨θ, hθγ⟩ := (P.mem_reps_iff G.mem).1 hγ
  have hsh : signLoop ε (C.emb ∘ γ.1) = shiftLoop (signLoop ε (C.emb ∘ G.γ.1)) (ε • θ) := funext fun t => by
    change C.emb (γ.1 (ε • t)) = C.emb (G.γ.1 (ε • (t + ε • θ)))
    rw [hθγ, smul_add, sign_smul_smul hε]
  have hsh' : signLoop ε (C.emb ∘ G.γ.1) = shiftLoop (signLoop ε (C.emb ∘ γ.1)) (-(ε • θ)) := funext fun t => by
    rw [hsh]; change _ = signLoop ε (C.emb ∘ G.γ.1) (t + -(ε • θ) + ε • θ)
    rw [neg_add_cancel_right]
  obtain ⟨F, hFs, V, hV, hKV, hF⟩ := exists_extRet C he
  have hFe : ∀ q, F (C.emb q) = e q := fun q => by rw [hF _ (hKV q), C.ret_emb]
  let FΘ : OrbitMap o o' := ⟨Θ, hΘs, rfl, rfl, rfl, _, hγ₀, ε • θ, by
    rw [← hsh]; exact funext fun t => (hΘ _).symm⟩
  let FF : OrbitMap o' o := ⟨F, hFs, rfl, rfl, rfl, _, hγ₁, -(ε • θ), by
    rw [hsh']; exact funext fun t => (hFe _).symm⟩
  let D : DiskPair := stdPair
  let x₀ : D.X.Dec := Classical.arbitrary _
  let y₀ : D.Y.Dec := Classical.arbitrary _
  -- the given end
  let p₀ : (zdSc o) 0 := ((ε * c, 0, ε * m, 0), flipO N w w0.le wmono ε 0 (posOp 0 h))
  let X₀ : EndX D o := resX (zdLift hγ₀ x₀ y₀ p₀)
  have hX₀ : ∀ p : ℝ × ℝ, 0 ≤ p.1 → X₀.1 (sigmaP x₀ (upP p)) = flipT ε ((v (expPolar p)).1, e (v (expPolar p)).2) := fun p hp => by
    rw [resX_zdLift, orbQ_signOrb hε hγe w0 wmono _ _ hp, hv p hp, flipT_add]
    refine congrArg₂ (· + ·) ?_ ((valP_flipO ε _ _).trans (congrArg _ (valP_posOp h _)))
    rw [← mul_assoc, ← mul_assoc, sign_mul_self hε, one_mul, one_mul]
  have mov : ∀ Γ : DiscFamily W OW, ∀ p : ℝ × ℝ, 0 ≤ p.1 → ∃ q : ℝ × ℝ, 0 ≤ q.1 ∧ discMov Γ θ₀ (upP p) = upP q ∧ expPolar q = Γ.G (θ₀, expPolar p) := fun Γ p hp => by
    refine ⟨logP (Γ.G (θ₀, expPolar p)), ?_, by rw [discMov, discZ_upP hp], expPolar_logP (Γ.ne_zero _ hθ _ (expPolar_ne_zero' p))⟩
    rw [le_logP (Γ.ne_zero _ hθ _ (expPolar_ne_zero' p)), radS, mul_zero, Real.exp_zero]
    refine Γ.norm_le_one hθ ?_
    rw [General.norm_expPolar', Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
  let Vv : ℝ × ℝ → ℝ × Q := fun p => v (Γ'.G (θ₀, expPolar p))
  let X₂ : EndX D o' := pushX FΘ hγ₀ x₀ y₀ (chg Γ' x₀ θ₀ X₀)
  have hX₂ : ∀ p : ℝ × ℝ, 0 ≤ p.1 → X₂.1 (sigmaP x₀ (upP p)) = flipT ε ((Vv p).1, C.emb (Vv p).2) := fun p hp => by
    obtain ⟨q, hq, h1, h2⟩ := mov Γ' p hp
    rw [pushX_val, chg_apply x₀ hOW hw2 hθ, h1, hX₀ q hq, h2]
    exact Prod.ext rfl (hΘ _)
  have lin : ∀ v : Tgt C.N, |(flipT ε v).1| = |v.1| := fun v => by
    rcases hε with rfl | rfl <;> simp [flipT]
  -- the map in the coordinate `Γ` is asymptotic to an orbit cylinder
  obtain ⟨p₂, hp₂⟩ := exists_endX_eq hγ₁ x₀ y₀ X₂
  have hV₂ : ∀ p : ℝ × ℝ, 0 ≤ p.1 → (((Vv p).1, C.emb (Vv p).2) : Tgt C.N) = stdEnd (loopR (C.emb ∘ G.γ.1)) (ε * P.T) (ε * P.k : ℤ) (ε * p₂.1.1) (ε * p₂.1.2.2.1) p + flipT ε (valP p₂.2 (upP p)) := fun p hp => by
    rw [← flipT_flipT hε ((Vv p).1, C.emb (Vv p).2), ← hX₂ p hp, ← hp₂, resX_zdLift, orbQ_signOrb hε hG w0 wmono _ _ hp, flipT_add, flipT_flipT hε]
  have cemb := C.isEmb.isClosedEmbedding.isEmbedding
  have hcV : ContinuousOn Vv {p | (0 : ℝ) ≤ p.1} := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => (((Vv p).1, C.emb (Vv p).2) : Tgt C.N)) {p | (0 : ℝ) ≤ p.1} := by
      have h2 : Continuous fun p : ℝ × ℝ => flipT ε (X₂.1 (sigmaP x₀ (upP p))) := by
        have h3 : Continuous fun p : ℝ × ℝ => X₂.1 (sigmaP x₀ (upP p)) := (continuous_endX x₀ X₂).comp continuous_upP'
        exact (continuous_const.mul (continuous_fst.comp h3)).prodMk (continuous_snd.comp h3)
      refine h2.continuousOn.congr fun p hp => ?_
      simp only [hX₂ p hp, flipT_flipT hε]
    exact (continuous_fst.comp_continuousOn h1).prodMk (cemb.isInducing.continuousOn_iff.2 (continuous_snd.comp_continuousOn h1))
  have hlim : ∀ η > 0, ∃ S, ∀ p : ℝ × ℝ, S ≤ p.1 → |(Vv p).1 - (ε * P.T * p.1 + ε * p₂.1.1)| < η ∧ ‖C.emb (Vv p).2 - C.emb (G.γ.1 ((ε * P.k : ℤ) • (p.2 : S¹) + ((ε * p₂.1.2.2.1 : ℝ) : S¹)))‖ < η := fun η hη => by
    obtain ⟨K, hK, hb⟩ := exists_weighted_bound (o := o')
    have h1 : Tendsto (fun s : ℝ => Real.exp (-(w 0 * s)) * (K * ‖p₂.2‖)) atTop (𝓝 (0 * (K * ‖p₂.2‖))) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop w0)).mul_const _
    rw [zero_mul] at h1
    obtain ⟨S, hS⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hη))
    refine ⟨max S 0, fun p hp => ?_⟩
    have hp0 : 0 ≤ p.1 := (le_max_right _ _).trans hp
    have h2 : ‖valP p₂.2 (upP p)‖ < η := by
      refine lt_of_le_of_lt ?_ (hS p.1 ((le_max_left _ _).trans hp))
      have h3 := hb p₂.2 (upP p)
      rw [show (upP p).1.1 = p.1 from max_eq_left hp0] at h3
      rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact h3
    have h4 := hV₂ p hp0
    have h5 := congrArg Prod.fst h4
    have h6 := congrArg Prod.snd h4
    constructor
    · refine lt_of_le_of_lt (le_of_eq ?_) ((norm_fst_le (valP p₂.2 (upP p))).trans_lt h2)
      rw [Real.norm_eq_abs, ← lin]
      congr 1
      change (Vv p).1 = ε * P.T * p.1 + ε * p₂.1.1 + (flipT ε (valP p₂.2 (upP p))).1 at h5
      rw [h5]; ring
    · refine lt_of_le_of_lt (le_of_eq ?_) ((norm_snd_le (valP p₂.2 (upP p))).trans_lt h2)
      change C.emb (Vv p).2 = C.emb (G.γ.1 ((((ε * P.k : ℤ) : ℝ) * p.2 + ε * p₂.1.2.2.1 : ℝ) : S¹)) + (valP p₂.2 (upP p)).2 at h6
      rw [h6, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, add_sub_cancel_left]
  have per : ∀ s, 0 ≤ s → ∀ t, Vv (s, t + 1) = Vv (s, t) := fun s _ t => by simp only [Vv, expPolar_add_one]
  -- the straightening in the space of the maps
  have hAapp : ∀ t, ε • G.avg.toFun (signLoop ε (C.emb ∘ G.γ.1) t) = t := fun t => by
    rw [show signLoop ε (C.emb ∘ G.γ.1) t = C.emb (G.γ.1 (ε • t)) from rfl, G.avg.apply_loop, sign_smul_smul hε]
  let A : AveragingCoordinate (orbitLoop hγ₁) := ⟨G.avg.domain, G.avg.isOpen_domain, fun q => ε • G.avg.toFun q,
    fun q hq => (contMDiffAt_circle_zsmul ε (G.avg.contMDiffOn.contMDiffAt (G.avg.isOpen_domain.mem_nhds hq))).contMDiffWithinAt, fun t => G.avg.mem_domain _, hAapp⟩
  let Y : ℝ → EndX D o := fun ℓ => chg Γ x₀ θ₀ (pushX FF hγ₁ x₀ y₀ (rhoX C.isCutoff hγ₁ A x₀ ℓ X₂))
  have hYlim : Tendsto Y atTop (𝓝 X₀) := by
    have h1 : Tendsto (fun ℓ : ℝ => rhoX C.isCutoff hγ₁ A x₀ ℓ X₂) atTop (𝓝 X₂) := (tendsto_rhoX C.isCutoff hγ₁ A x₀ X₂).comp (tendsto_id.prodMk tendsto_const_nhds)
    have h2 : Continuous fun X : EndX D o => chg Γ x₀ θ₀ X := continuous_iff_continuousAt.2 fun X => by
      have h3 := (isScSmoothOn_chg (D := D) (o := o) (Γ := Γ) x₀ hOW hw2).continuousOn.continuousAt ((hOW.preimage continuous_fst).mem_nhds (show ((θ₀, X) : W × EndX D o) ∈ Prod.fst ⁻¹' OW from hθ))
      exact ContinuousAt.comp (g := fun q : W × EndX D o => chg Γ x₀ q.1 q.2) (f := fun X => (θ₀, X)) h3 (Continuous.prodMk_right θ₀).continuousAt
    have h4 := ((h2.comp (continuous_pushX FF hγ₁ x₀ y₀)).tendsto X₂).comp h1
    have e1 : chg Γ x₀ θ₀ (pushX FF hγ₁ x₀ y₀ X₂) = X₀ := endX_ext x₀ fun q => by
      obtain ⟨p, hp, rfl, -⟩ := exists_upP q
      obtain ⟨q, hq, h1, h2⟩ := mov Γ p hp
      rw [chg_apply x₀ hOW hw2 hθ, h1, pushX_val, hX₂ q hq, hX₀ p hp]
      have : Vv q = v (expPolar p) := by change v (Γ'.G (θ₀, expPolar q)) = _; rw [h2, hΓ]
      rw [this]; exact Prod.ext rfl (hFe _)
    rw [← e1]; exact h4
  obtain ⟨κ, hκ, hκv⟩ := exists_param_near hγ₀ x₀ y₀ X₀
  -- the parameters at the centre
  obtain ⟨hc, hl, hr⟩ := valP_eq_of_orbQ_add_eq (γ₀ := signLoop ε (e ∘ γ.1)) (γ₁ := signLoop ε (e ∘ γ.1)) (c := (κ X₀).1.1) (c' := p₀.1.1) (m := ((κ X₀).1.2.2.1 : S¹)) (m' := (p₀.1.2.2.1 : S¹)) (w := (κ X₀).2) (w' := p₀.2) fun q => by
    rw [← resX_zdLift hγ₀ x₀ y₀, ← resX_zdLift hγ₀ x₀ y₀, hκv.self_of_nhds]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (κ X₀).1.2.2.1 = ε * m + n := by
    have h1 : ((κ X₀).1.2.2.1 : S¹) = ((ε * m : ℝ) : S¹) := by
      have h2 := (o.isLoopEmbedding hγ₀).inj (hl 0)
      rwa [smul_zero, zero_add, zero_add] at h2
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := (κ X₀).1.2.2.1 - ε * m)).1 (by rw [AddCircle.coe_sub, h1, sub_self])
    exact ⟨n, by rw [zsmul_eq_mul, mul_one] at hn; linarith⟩
  let Ψ : (zdSc o) 0 → ℝ × ℝ × (posSc N w w0.le wmono) 0 := fun p => (ε * p.1.1, ε * p.1.2.2.1 - ε * n, resP N w w0.le wmono 0 (flipO N w w0.le wmono ε 0 p.2))
  have hΨ : Continuous Ψ := by
    refine (continuous_const.mul (continuous_fst.comp continuous_fst)).prodMk (((continuous_const.mul (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))).sub continuous_const).prodMk ?_)
    exact ((resP N w w0.le wmono 0).continuous.comp (flipO N w w0.le wmono ε 0).continuous).comp continuous_snd
  have hΨ₀ : Ψ (κ X₀) = (c, m, h) := by
    refine Prod.ext ?_ (Prod.ext ?_ (halfP_injective (funext fun q => ?_)))
    · change ε * (κ X₀).1.1 = c
      rw [hc]; change ε * (ε * c) = c; rw [← mul_assoc, sign_mul_self hε, one_mul]
    · change ε * (κ X₀).1.2.2.1 - ε * n = m
      rw [hn]; linear_combination m * sign_mul_self hε
    · refine ((halfP_resP _ q).trans (valP_flipO ε _ q)).trans ((congrArg (fun f => flipT ε (f q)) hr).trans ?_)
      exact (congrArg (flipT ε) (valP_flipO ε (posOp 0 h) q)).trans ((flipT_flipT hε _).trans (valP_posOp h q))
  have hU' : ∀ᶠ ℓ in atTop, Ψ (κ (Y ℓ)) ∈ U := by
    have h1 : Tendsto (fun ℓ => Ψ (κ (Y ℓ))) atTop (𝓝 (c, m, h)) := by
      rw [← hΨ₀]; exact (hΨ.continuousAt.tendsto.comp hκ.tendsto).comp hYlim
    exact h1.eventually hU
  -- the joined values are near `Q`
  obtain ⟨η, hη, hηV⟩ := (isCompact_range cemb.continuous).exists_thickening_subset_open hV (by rintro _ ⟨q, rfl⟩; exact hKV q)
  filter_upwards [hU', hYlim.eventually hκv, SFT.eventually_strDom G ε hcV per hlim hη, eventually_gt_atTop 0] with ℓ h1 h2 h3 hℓ
  obtain ⟨hS, -, -, hj⟩ := h3
  refine ⟨_, h1, fun p hp => ?_⟩
  -- the values of `Y`
  have val : (Y ℓ).1 (sigmaP x₀ (upP p)) = flipT ε ((orbRhoZ G ε ℓ (fun ζ => v (Γ'.G (θ₀, ζ))) (Γ.G (θ₀, expPolar p))).1, e (orbRhoZ G ε ℓ (fun ζ => v (Γ'.G (θ₀, ζ))) (Γ.G (θ₀, expPolar p))).2) := by
    obtain ⟨q, hq, a1, a2⟩ := mov Γ p hp
    rw [chg_apply x₀ hOW hw2 hθ, a1, pushX_val, ← a2, orbRhoZ_expPolar, show orbRho G ε ℓ (fun p => v (Γ'.G (θ₀, expPolar p))) q = joinCyl G ε ℓ Vv q from congrFun (orbRho_of_dom hS) q]
    have hs : (upP q).1.1 = q.1 := max_eq_left hq
    have sl : ∀ t : ℝ, X₂.1 (sigmaP x₀ (posL ℓ, (t : S¹))) = flipT ε ((Vv (ℓ, t)).1, C.emb (Vv (ℓ, t)).2) := fun t => hX₂ (ℓ, t) hℓ.le
    have hmean : meanAt x₀ ℓ X₂ = ε * sliceMean ℓ Vv := by
      rw [meanAt, sliceMean, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => congrArg Prod.fst (sl t)
    have hloop : ∀ t : ℝ, loopAt x₀ ℓ X₂ (t : S¹) = C.emb (Vv (ℓ, t)).2 := fun t => congrArg Prod.snd (sl t)
    have hph : loopAverage A.toFun o'.k (loopAt x₀ ℓ X₂) = ε • slicePhase G ε ℓ Vv := by
      rw [slicePhase_eq hloop]
      obtain ⟨g, ⟨-, g1⟩, g2⟩ := hS.loop
      have g3 : g = loopAt x₀ ℓ X₂ := ContinuousMap.ext fun t => by
        obtain ⟨t, rfl⟩ := surjective_coeCircle t
        rw [g2, hloop]
      rw [g3] at g1
      exact circleMean_sign hε (exists_lift_of_hasDegree g1)
    rw [rhoX_apply C.isCutoff hγ₁ A x₀ hℓ X₂, hX₂ q hq, hmean, hph, hs]
    have hE : orbQ o' (signLoop ε (C.emb ∘ G.γ.1)) (ε * sliceMean ℓ Vv - o'.T * ℓ) (ε • slicePhase G ε ℓ Vv) q.1 (upP q).2 = flipT ε ((endCyl G ε ℓ Vv q).1, C.emb (endCyl G ε ℓ Vv q).2) := by
      refine Prod.ext ?_ ?_
      · change P.T * q.1 + (ε * sliceMean ℓ Vv - P.T * ℓ) = ε * (ε * P.T * q.1 + (sliceMean ℓ Vv - ε * P.T * ℓ))
        linear_combination (P.T * ℓ - P.T * q.1) * sign_mul_self hε
      · change C.emb (G.γ.1 (ε • (P.k • ((q.2 : ℝ) : S¹) + ε • slicePhase G ε ℓ Vv))) = C.emb (G.γ.1 ((ε * P.k : ℤ) • ((q.2 : ℝ) : S¹) + slicePhase G ε ℓ Vv))
        rw [smul_add, sign_smul_smul hε, mul_smul, natCast_zsmul]
    rw [hE]
    have hjV : joinVal G ε ℓ Vv q ∈ V := by
      rcases le_total q.1 (ℓ + 1) with h | h
      · rw [joinVal, C.isCutoff.one_of_le _ (by linarith), one_smul, add_sub_cancel]; exact hKV _
      rcases le_total q.1 (ℓ + 3) with h' | h'
      · exact hηV (mem_thickening_iff.2 ⟨_, ⟨(Vv q).2, rfl⟩, by rw [dist_eq_norm]; exact (hj q h h').2⟩)
      · rw [joinVal, C.isCutoff.zero_of_ge (by linarith), zero_smul, add_zero]; exact hKV _
    refine Prod.ext ?_ ?_
    · change ε * (endCyl G ε ℓ Vv q).1 + C.β (q.1 - ℓ - 2) * (ε * (Vv q).1 - ε * (endCyl G ε ℓ Vv q).1) = ε * ((endCyl G ε ℓ Vv q).1 + C.β (q.1 - ℓ - 2) * ((Vv q).1 - (endCyl G ε ℓ Vv q).1))
      ring
    · exact hF _ hjV
  have val' : (Y ℓ).1 (sigmaP x₀ (upP p)) = _ := (congrArg (fun X : EndX D o => X.1 (sigmaP x₀ (upP p))) h2).symm.trans (resX_zdLift hγ₀ x₀ y₀ _ _)
  rw [← flipT_flipT hε (((orbRhoZ G ε ℓ (fun ζ => v (Γ'.G (θ₀, ζ))) (Γ.G (θ₀, expPolar p))).1, e (orbRhoZ G ε ℓ (fun ζ => v (Γ'.G (θ₀, ζ))) (Γ.G (θ₀, expPolar p))).2) : Tgt N), ← val, val', orbQ_signOrb hε hγe w0 wmono _ _ hp, flipT_add, flipT_flipT hε]
  refine congrArg₂ (· + ·) (Prod.ext rfl ?_) ?_
  · refine congrArg (fun z => e (γ.1 z)) ?_
    change (((ε * P.k : ℤ) : ℝ) * p.2 + ε * (κ (Y ℓ)).1.2.2.1 : ℝ) = (((((ε * P.k : ℤ) : ℝ) * p.2 + (ε * (κ (Y ℓ)).1.2.2.1 - ε * n) : ℝ)) : S¹)
    have : ((((ε * P.k : ℤ) : ℝ) * p.2 + ε * (κ (Y ℓ)).1.2.2.1 : ℝ) : S¹) = ((((ε * P.k : ℤ) : ℝ) * p.2 + (ε * (κ (Y ℓ)).1.2.2.1 - ε * n) : ℝ) : S¹) + ((ε * n : ℤ) : ℝ) := by
      rw [← AddCircle.coe_add]; congr 1; push_cast; ring
    rw [this, show (((ε * n : ℤ) : ℝ) : S¹) = 0 from (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨ε * n, by simp⟩, add_zero]
  · exact ((halfP_resP _ (upP p)).trans (valP_flipO ε _ (upP p))).symm

/-- The constant, the phase modulo `ℤ` and the remainder are determined by the map. -/
theorem stdEnd_add_unique (P : PeriodicOrbit E Q) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {γ : S¹ → RN N} (hγ : IsLoopEmbedding 𝓘(ℝ, RN N) γ) {w : ℕ → ℝ} (w0 : 0 < w 0) (wmono : StrictMono w) {c m c' m' : ℝ} {h h' : (posSc N w w0.le wmono) 0}
    (H : ∀ p : ℝ × ℝ, 0 ≤ p.1 → stdEnd (loopR γ) (ε * P.T) (ε * P.k : ℤ) c m p + halfP h (upP p) = stdEnd (loopR γ) (ε * P.T) (ε * P.k : ℤ) c' m' p + halfP h' (upP p)) : c = c' ∧ (∃ j : ℤ, m = m' + j) ∧ h = h' := by
  let o := signOrb P hε hγ w0 wmono
  have hγ₀ : signLoop ε γ ∈ o.cls := mem_signOrb hε hγ w0 wmono
  have e2 : ∀ a : ℝ, ε * (ε * a) = a := fun a => by rw [← mul_assoc, sign_mul_self hε, one_mul]
  obtain ⟨h1, h2, h3⟩ := valP_eq_of_orbQ_add_eq (o := o) (γ₀ := signLoop ε γ) (γ₁ := signLoop ε γ) (c := ε * c) (c' := ε * c') (m := ((ε * m : ℝ) : S¹)) (m' := ((ε * m' : ℝ) : S¹)) (w := flipO N w w0.le wmono ε 0 (posOp 0 h)) (w' := flipO N w w0.le wmono ε 0 (posOp 0 h')) fun q => by
    obtain ⟨p, hp, rfl, -⟩ := exists_upP q
    rw [orbQ_signOrb hε hγ w0 wmono _ _ hp, orbQ_signOrb hε hγ w0 wmono _ _ hp, e2, e2, e2, e2]
    refine ((congrArg₂ (· + ·) rfl (valP_flipO ε (posOp 0 h) (upP p))).trans ?_).trans (congrArg₂ (· + ·) rfl (valP_flipO ε (posOp 0 h') (upP p))).symm
    rw [valP_posOp, valP_posOp, ← flipT_add, ← flipT_add, H p hp]
  refine ⟨by rw [← e2 c, h1, e2], ?_, halfP_injective (funext fun q => ?_)⟩
  · have h4 := (o.isLoopEmbedding hγ₀).inj (h2 0)
    rw [smul_zero, zero_add, zero_add] at h4
    obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := ε * m - ε * m')).1 (by rw [AddCircle.coe_sub, h4, sub_self])
    rw [zsmul_eq_mul, mul_one] at hj
    refine ⟨ε * j, ?_⟩
    push_cast
    linear_combination (m' - m) * sign_mul_self hε - ε * hj
  · have h4 := congrFun h3 q
    have h5 := ((valP_flipO ε (posOp 0 h) q).symm.trans h4).trans (valP_flipO ε (posOp 0 h') q)
    rw [valP_posOp, valP_posOp] at h5
    rw [← flipT_flipT hε (halfP h q), h5, flipT_flipT hε]

theorem stdEnd_loop_add_int (γ : S¹ → RN N) (τ : ℝ) (κ : ℤ) (c m : ℝ) (j : ℤ) (p : ℝ × ℝ) : stdEnd (loopR γ) τ κ c (m + j) p = stdEnd (loopR γ) τ κ c m p := by
  refine Prod.ext rfl (congrArg γ ?_)
  rw [← add_assoc, AddCircle.coe_add, show ((j : ℝ) : S¹) = 0 from (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨j, by simp⟩, add_zero]

/-- The straightened map on the disc depends on the map on the disc only. -/
theorem orbRhoZ_congr_disc (G : StdLoop C P) (ε : ℤ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {v v' : ℂ → ℝ × Q} (h : ∀ p : ℝ × ℝ, 0 ≤ p.1 → v (expPolar p) = v' (expPolar p)) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    orbRhoZ G ε ℓ v (expPolar p) = orbRhoZ G ε ℓ v' (expPolar p) := by
  have h0 : ∀ t : ℝ, v (expPolar (ℓ, t)) = v' (expPolar (ℓ, t)) := fun t => h _ hℓ
  obtain ⟨h1, h2, h3⟩ := slice_congr (G := G) (ε := ε) (w := fun p => v (expPolar p)) (w' := fun p => v' (expPolar p)) h0
  have h4 := (slice_congr (G := G) (ε := ε) (w := fun p => v' (expPolar p)) (w' := fun p => v (expPolar p)) fun t => (h0 t).symm).2.2
  rw [orbRhoZ_expPolar, orbRhoZ_expPolar]
  by_cases hd : StrDom G ε ℓ fun p => v (expPolar p)
  · rw [orbRho_of_dom hd, orbRho_of_dom (h3 hd), joinCyl, joinCyl, endCyl, endCyl, h1, h2, h p hp]
  · rw [orbRho, orbRho, if_neg hd, if_neg fun h => hd (h4 h)]
    exact h _ (le_min hp (by linarith))

end Limit

end SFT
