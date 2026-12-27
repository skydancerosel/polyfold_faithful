import SFT.Orientation.SurfaceRot
import SFT.Orientation.OrbitFrames
import SFT.Building.IndexGlueOrbit

/-!
# The ends over periodic orbits in other coordinates

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 and Remark 1.9.6 (asymptotic markers); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15 and §18.3.

* `endCast`: the same orientation for equal loops, complex structures and weights; `glue_mapE_refl`, `endCast_rot`.
* `glue_rot_nat`: the powers of a rotation.
* `lim_inFrames_one`: two frames with the same limits differ by a map which tends to the identity.
* **`OrbitEndAt.chart`**: an end over a periodic orbit of multiplicity `κ` in another holomorphic coordinate which differs by an angle in `κ⁻¹ ℤ`: the parametrization of the orbit is the same.
* `OrbitFrames.endLoop`, `OrbitFrames.endO`: the loop and the orientation at a positive or negative end; **`OrbitFrames.rot_endO`**: the rotation by `n / κ` acts by `(-1)^n` at a bad orbit, and trivially at a good one.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General
open SFT.Fredholm (SmLoop SumV sumCS sumSmLoop)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

/-! ## 1. Ends over periodic orbits -/

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} {x : X.S}

/-- **An end over a periodic orbit in another coordinate.** The angle `ϑ` between the coordinates is a multiple of `1/κ`. -/
theorem OrbitEndAt.chart {φ φ' : OpenPartialHomeomorph X.S ℂ} {ε c : ℝ} {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} (h : OrbitEndAt W J a u x φ ε c P γ) (hφ' : X.IsHolChart φ' x) {ϑ : ℝ} (hϑ : Orientation.Angle φ φ' ϑ)
    {j : ℤ} (hj : P.k * ϑ = j) : ∃ c', OrbitEndAt W J a u x φ' ε c' P γ := by
  have hφ := h.end_.hol
  have key : ∀ k m, 2 ≤ k → ∃ z : ℂ, deriv (fun w => φ (φ'.symm w)) 0 = Complex.exp (-2 * Real.pi * z) ∧ X.EndRep k (W.w m x) ε P a u φ' (c + ε * P.T * z.re) γ := fun k m hk2 => by
    have h1 : X.EndRep k (W.w m x) ε P a u φ c γ := ⟨h.end_.a_cls k m, fun f hf => h.end_.u_cls f hf k m⟩
    obtain ⟨z, h2, h3⟩ := h1.change h.sign hk2 (W.w_pos m x).le (W.lt m x) hφ hφ'
    refine ⟨z, h2, ?_⟩
    obtain ⟨N, hN⟩ := hϑ.exists_int h2
    have h8 : loopRot γ ((ε * P.k * z.im : ℝ) : S¹) = γ := by
      refine Subtype.ext (funext fun t => ?_)
      change γ.1 (t + ((ε * P.k * z.im : ℝ) : S¹)) = γ.1 t
      have h9 : ((ε * P.k * z.im : ℝ) : S¹) = 0 := by
        have h10 : ε * P.k * z.im = ε * (j - P.k * N) := by rw [hN]; linear_combination ε * hj
        rw [h10, AddCircle.coe_eq_zero_iff]
        rcases h.sign with he | he
        · exact ⟨j - P.k * N, by rw [he, zsmul_one]; push_cast; ring⟩
        · exact ⟨-(j - P.k * N), by rw [he, zsmul_one]; push_cast; ring⟩
      rw [h9, add_zero]
    rw [h8] at h3
    exact h3
  obtain ⟨z₀, e₀, -⟩ := key 2 0 le_rfl
  have hre : ∀ z : ℂ, deriv (fun w => φ (φ'.symm w)) 0 = Complex.exp (-2 * Real.pi * z) → z.re = z₀.re := fun z hz => by
    have h1 := congrArg (fun w : ℂ => Real.log ‖w‖) (hz.symm.trans e₀)
    simp only [Complex.norm_exp, Real.log_exp] at h1
    have h2 : ∀ w : ℂ, (-2 * Real.pi * w).re = -2 * Real.pi * w.re := fun w => by simp [Complex.mul_re]
    rw [h2, h2] at h1
    exact mul_left_cancel₀ (mul_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0) Real.pi_pos).ne h1
  have key' : ∀ k m, X.EndRep (k + 2) (W.w m x) ε P a u φ' (c + ε * P.T * z₀.re) γ := fun k m => by
    obtain ⟨z, h1, h2⟩ := key (k + 2) m (Nat.le_add_left 2 k)
    rwa [hre z h1] at h2
  exact ⟨c + ε * P.T * z₀.re, h.sign, h.reeb, h.mem, h.adm, hφ', h.end_.smooth, h.end_.per, h.end_.eq, fun k m => (key' k m).a_cls.mono (Nat.le_add_right k 2), fun f hf k m => ((key' k m).u_cls f hf).mono (Nat.le_add_right k 2)⟩

end SFT

namespace SFT.Orientation

/-! ## 2. Equal loops -/

section Cast

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {d d' : ℝ} {J₀ J₁ : ComplexStr V} {S S' : SmLoop V}

/-- The same orientation, for equal complex structures, equal loops and equal weights. -/
def endCast (a : CapGap J₀ S d) (b : CapGap J₁ S' d') (hJ : J₀ = J₁) (hS : S = S') (hd : d = d') (r : Or (capF a k)) : Or (capF b k) := by
  subst hJ hS hd; exact r

theorem endCast_sgn (a : CapGap J₀ S d) (b : CapGap J₁ S' d') (hJ : J₀ = J₁) (hS : S = S') (hd : d = d') (n : ℕ) (r : Or (capF a k)) : endCast a b hJ hS hd (sgn n r) = sgn n (endCast a b hJ hS hd r) := by
  subst hJ hS hd; rfl

theorem par_endCast (a : CapGap J₀ S d) (b : CapGap J₁ S' d') (hJ : J₀ = J₁) (hS : S = S') (hd : d = d') : par (capF a k) = par (capF b k) := by
  subst hJ hS hd; rfl

theorem endCast_endCast {J₂ : ComplexStr V} {S'' : SmLoop V} {d'' : ℝ} (a : CapGap J₀ S d) (b : CapGap J₁ S' d') (c : CapGap J₂ S'' d'') (hJ : J₀ = J₁) (hS : S = S') (hd : d = d') (hJ' : J₁ = J₂) (hS' : S' = S'') (hd' : d' = d'') (r : Or (capF a k)) :
    endCast b c hJ' hS' hd' (endCast a b hJ hS hd r) = endCast a c (hJ.trans hJ') (hS.trans hS') (hd.trans hd') r := by
  subst hJ hS hd hJ' hS' hd'; rfl

/-- The rotation and equal loops. -/
theorem endCast_rot {Sr Sr' : SmLoop V} {ϑ : ℝ} (a : CapGap J₀ S d) (b : CapGap J₁ S' d') (a' : CapGap J₀ Sr d) (b' : CapGap J₁ Sr' d') (e : Sr = rotS S ϑ) (e' : Sr' = rotS S' ϑ) (hJ : J₀ = J₁) (hS : S = S') (hS' : Sr = Sr') (hd : d = d') (r : Or (capF a k)) :
    glue (near_rtE b b' k e') (endCast a b hJ hS hd r) = endCast a' b' hJ hS' hd (glue (near_rtE a a' k e) r) := by
  subst hJ hS hd hS'; rfl

/-- The identity of the fibre. -/
theorem glue_mapE_refl (hk : 2 ≤ k) (a : CapGap J₀ S d) (b : CapGap J₁ S' d') (hJ : J₀ = J₁) (hS : S = S') (hd : d = d')
    (h : Near (mapE (show 2 ≤ k + 1 by omega) (.refl ℝ V) hd a.pos.le b.pos.le) (mapE hk (.refl ℝ V) hd a.pos.le b.pos.le) (capF a k) (capF b k)) (r : Or (capF a k)) : glue h r = endCast a b hJ hS hd r := by
  subst hJ hS hd
  exact (glue_congr _ (near_id _) (fun v => EndIso.mapE_one _ _ _ _ v) (fun v => EndIso.mapE_one _ _ _ _ v) _).trans (glue_refl _ _)

/-- **The rotation of a covering**: `κ S'(κ t)` is invariant under `t ↦ t + n/κ`. -/
theorem rotS_cover (S' : SmLoop V) {κ : ℕ} (hκ : 0 < κ) (n : ℕ) : S'.cover κ = rotS (S'.cover κ) (n * (κ : ℝ)⁻¹) := by
  refine Subtype.ext (ContinuousMap.ext fun x => ?_)
  change (κ : ℝ) • S'.1 (κ • x) = (κ : ℝ) • S'.1 (κ • (x + ((n * (κ : ℝ)⁻¹ : ℝ) : S¹)))
  have h1 : κ • ((n * (κ : ℝ)⁻¹ : ℝ) : S¹) = 0 := by
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    refine ⟨n, ?_⟩
    have : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hκ.ne'
    rw [zsmul_one, nsmul_eq_mul]; field_simp; push_cast; ring
  rw [smul_add, h1, add_zero]

/-- **The powers of a rotation.** -/
theorem glue_rot_nat (hk : 2 ≤ k) (a : CapGap J₀ S d) {ϑ : ℝ} (e₁ : S = rotS S ϑ) (e : ∀ n : ℕ, S = rotS S (n * ϑ)) {b : ℕ} {r : Or (capF a k)} (h1 : glue (near_rtE a a k e₁) r = sgn b r) (n : ℕ) : glue (near_rtE a a k (e n)) r = sgn (n * b) r := by
  induction n with
  | zero =>
    have h : ∀ {j : ℕ} (_ : 2 ≤ j) (v : Mdl.Sp V j a.pos.le), rtE _ j a.pos.le (((0 : ℕ) : ℝ) * ϑ) v = v := fun hj v => Mdl.val_injective hj fun p => by rw [val_rtE, Nat.cast_zero, zero_mul, add_zero]
    rw [zero_mul, sgn_of_even (by simp : Even 0)]
    exact (glue_congr _ (near_id _) (fun v => h (show 2 ≤ k + 1 by omega) v) (fun v => h hk v) r).trans (glue_refl _ r)
  | succ n ih =>
    have h : ∀ {j : ℕ} (_ : 2 ≤ j) (v : Mdl.Sp V j a.pos.le), rtE _ j a.pos.le (((n + 1 : ℕ) : ℝ) * ϑ) v = rtE _ j a.pos.le ϑ (rtE _ j a.pos.le (n * ϑ) v) := fun hj v => Mdl.val_injective hj fun p => by
      rw [val_rtE, val_rtE, val_rtE]; congr 2; push_cast; ring
    refine (glue_congr _ ((near_rtE a a k (e n)).trans (near_rtE a a k e₁)) (fun v => h (show 2 ≤ k + 1 by omega) v) (fun v => h hk v) r).trans ?_
    rw [← glue_glue (near_rtE a a k (e n)) (near_rtE a a k e₁), ih, glue_sgn, h1, sgn_sgn]
    congr 1; ring

end Cast

/-! ## 3. Frames with the same limits -/

open EndSystem EndSystem.EndBundle in
/-- **Two frames with the same limits**: the identity tends to the identity in these frames. -/
theorem lim_inFrames_one {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} (hB : B.IsMatched) {A A' : X.S → F →L[ℝ] E2 →L[ℝ] F} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {Φ : B.Frame V A} {Φ' : B.Frame V A'} (hφ : Φ'.φ = Φ.φ) (hx : Φ'.x = Φ.x) (hW : Φ.x ∈ W.pts) (hU : Φ.x ∈ Φ.U) {G : ℝ → V →L[ℝ] F} {L : ℝ → F →L[ℝ] V} (hG : ContDiff ℝ ∞ G) (hGp : ∀ t, G (t + 1) = G t) (hL : ContDiff ℝ ∞ L) (hLp : ∀ t, L (t + 1) = L t)
    (inv : ∀ t v, L t (G t v) = v) (h1 : ∀ k m, P1WiEnd k (W.w m Φ.x) fun p => Φ.Λ (X.polar Φ.φ p) - G p.2) (h2 : ∀ k m, P1WiEnd k (W.w m Φ.x) fun p => Φ'.Λ' (X.polar Φ.φ p) - L p.2) (k m : ℕ) :
    P1WiEnd k (W.w m Φ.x) fun p => (BunMap.one hB).inFrames Φ Φ' (X.polar Φ.φ p) - ContinuousLinearMap.id ℝ V := by
  have b2 : BddEnd fun p => Φ'.Λ' (X.polar Φ.φ p) := by have := Φ'.bdd' (hx ▸ hW); rwa [hφ] at this
  have a1 : Asy (fun m => W.w m Φ.x) (fun p => Φ.Λ (X.polar Φ.φ p)) fun p => G p.2 := ⟨Φ.bdd hW, bddEnd_loop hG hGp, h1⟩
  have a2 : Asy (fun m => W.w m Φ.x) (fun p => Φ'.Λ' (X.polar Φ.φ p)) fun p => L p.2 := ⟨b2, bddEnd_loop hL hLp, h2⟩
  obtain ⟨s, hs⟩ := Φ.exists_ge (Φ.isOpen.mem_nhds hU)
  refine ((a2.comp a1).cls k m).congr (s₁ := s) fun p hp => ?_
  obtain ⟨-, h3, h4⟩ := hs p hp
  ext v
  change Φ'.Λ' _ (Φ.Λ _ v) - L p.2 (G p.2 v) = Φ'.Λ' _ (B.P _ (Φ.Λ _ v)) - v
  rw [Φ.proj_frame h3 h4, inv]

/-! ## 4. The orientations of the ends -/

namespace OrbitFrames

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {d : WeightSelector J} {k : ℕ} (𝔉 : OrbitFrames d k) (s : Prop) [Decidable s] (P : orbits H)

/-- The loop of a positive end, if `s` holds, and of a negative end otherwise. -/
def endLoop : SmLoop (SumV (GWMemoir.StdE (n - 1))) := if s then sumSmLoop (𝔉.loop P) else (sumSmLoop (𝔉.loop P)).neg

theorem gapE : CapGap (sumCS (stdCS (n - 1))) (𝔉.endLoop s P) (d.δ (some P)) := by
  unfold endLoop; split_ifs
  exacts [𝔉.gapS P, 𝔉.gapS_neg P]

/-- **The orientation at a positive or negative end.** -/
def endO (hk : 2 ≤ k) : Or (capF (𝔉.gapE s P) k) :=
  if hs : s then endCast (𝔉.gapS P) (𝔉.gapE s P) rfl (if_pos hs).symm rfl (𝔉.pos hk P) else endCast (𝔉.gapS_neg P) (𝔉.gapE s P) rfl (if_neg hs).symm rfl (𝔉.neg hk P)

theorem endLoop_cover : 𝔉.endLoop s P = (𝔉.endLoop s (prime P)).cover P.1.k := by
  unfold endLoop; split_ifs
  · exact (congrArg sumSmLoop (𝔉.loop_cover P)).trans (sumSmLoop_cover _ _)
  · exact (congrArg (fun S => (sumSmLoop S).neg) (𝔉.loop_cover P)).trans ((congrArg SmLoop.neg (sumSmLoop_cover _ _)).trans (cover_neg _ _))

theorem endLoop_rot (j : ℕ) : 𝔉.endLoop s P = Orientation.rotS (𝔉.endLoop s P) (j * (P.1.k : ℝ)⁻¹) := by
  have h := rotS_cover (𝔉.endLoop s (prime P)) P.1.one_le j
  rwa [← 𝔉.endLoop_cover s P] at h

open Classical in
/-- **The rotation of the marker by `j/κ`** acts by `(-1)^j` if the orbit is bad, and trivially otherwise. -/
theorem rot_endO (hk : 2 ≤ k) (j : ℕ) : glue (near_rtE (𝔉.gapE s P) (𝔉.gapE s P) k (𝔉.endLoop_rot s P j)) (𝔉.endO s P hk) = sgn (j * if IsBad H P.1 then 1 else 0) (𝔉.endO s P hk) := by
  have e₁ : 𝔉.endLoop s P = Orientation.rotS (𝔉.endLoop s P) (P.1.k : ℝ)⁻¹ := by have h := 𝔉.endLoop_rot s P 1; rwa [Nat.cast_one, one_mul] at h
  refine glue_rot_nat hk (𝔉.gapE s P) e₁ (𝔉.endLoop_rot s P) ?_ j
  by_cases hs : s
  · have e : sumSmLoop (𝔉.loop P) = 𝔉.endLoop s P := (if_pos hs).symm
    have e₂ : sumSmLoop (𝔉.loop P) = Orientation.rotS (sumSmLoop (𝔉.loop P)) (P.1.k : ℝ)⁻¹ := by rw [e]; exact e₁
    rw [endO, dif_pos hs, endCast_rot (𝔉.gapS P) (𝔉.gapE s P) (𝔉.gapS P) (𝔉.gapE s P) e₂ e₁ rfl e e rfl, glue_eq_conjOr _ (𝔉.rotS P), 𝔉.rot_pos hk P, endCast_sgn]
  · have e : (sumSmLoop (𝔉.loop P)).neg = 𝔉.endLoop s P := (if_neg hs).symm
    have e₂ : (sumSmLoop (𝔉.loop P)).neg = Orientation.rotS (sumSmLoop (𝔉.loop P)).neg (P.1.k : ℝ)⁻¹ := by rw [e]; exact e₁
    rw [endO, dif_neg hs, endCast_rot (𝔉.gapS_neg P) (𝔉.gapE s P) (𝔉.gapS_neg P) (𝔉.gapE s P) e₂ e₁ rfl e e rfl, glue_eq_conjOr _ (𝔉.rotS_neg P), 𝔉.rot_neg hk P, endCast_sgn]

/-- The parity of the operator of an end is the parity of the orbit. -/
theorem par_endO (hk : 2 ≤ k) : (par (capF (𝔉.gapE s P) k) : ZMod 2) = orbitParity P.2 (𝔉.isFor P) (nondeg_orbit d P) := by
  by_cases hs : s
  · rw [← par_endCast (𝔉.gapS P) (𝔉.gapE s P) rfl (if_pos hs).symm rfl]; exact 𝔉.par_pos hk P
  · rw [← par_endCast (𝔉.gapS_neg P) (𝔉.gapE s P) rfl (if_neg hs).symm rfl]; exact 𝔉.par_neg hk P

/-- Another choice of the orientations. -/
theorem endO_sg (hk : 2 ≤ k) (m : orbits H → ℕ) : (𝔉.sg m).endO s P hk = sgn (m P) (𝔉.endO s P hk) := by
  by_cases hs : s
  · rw [endO, endO, dif_pos hs, dif_pos hs]
    exact (congrArg (endCast (𝔉.gapS P) (𝔉.gapE s P) rfl (if_pos hs).symm rfl) (𝔉.pos_sg hk m P)).trans (endCast_sgn _ _ _ _ _ _ _)
  · rw [endO, endO, dif_neg hs, dif_neg hs]
    exact (congrArg (endCast (𝔉.gapS_neg P) (𝔉.gapE s P) rfl (if_neg hs).symm rfl) (𝔉.neg_sg hk m P)).trans (endCast_sgn _ _ _ _ _ _ _)

end OrbitFrames

end SFT.Orientation
