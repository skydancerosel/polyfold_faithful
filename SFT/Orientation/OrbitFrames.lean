import SFT.Orientation.CapSum

/-!
# The choice of the orientations at the periodic orbits

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 and Remark 1.9.6 (an orientation is chosen for the operator of the end of every periodic orbit); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

The orientations of the solution spaces depend on a choice for every periodic orbit `P = ([γ], T, κ)`: an orientation `o_P` of the operator `C_P` of a positive end. The operator `C_P` depends on a unitary trivialization of the contact planes along the orbit. By `capTr_half_turn` the transport between two trivializations of the covers of an orbit can depend on the path between them. Therefore one trivialization is chosen for every simple orbit, and its covers use the trivialization which is pulled back.

* **`OrbitFrames d k`**: special coordinates for every simple orbit, and an orientation `o_P` for every periodic orbit, for the weights `d` and the class `k`.
* `OrbitFrames.exists_orbitFrames`: they exist for every weight selector.
* `OrbitFrames.loop_cover`: the loop of `P` is the `κ`-fold cover of the loop of the simple orbit.
* `OrbitFrames.pos P`, `OrbitFrames.neg P`: the orientations of the operators on `ℂ ⊕ ξ` of a positive and of a negative end at `P`.
* **`OrbitFrames.rot_pos`, `OrbitFrames.rot_neg`**: the rotation of the marker by `1/κ` acts by `-1` exactly if `P` is bad.
* `OrbitFrames.sg n`: another choice of the orientations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module Set Polyfold Topology SFT.Fredholm
open scoped ContDiff Manifold

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

/-! ## 1. Equal loops -/

section Cast

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {d : ℝ} {J₀ J₁ : ComplexStr V} {S S' : SmLoop V}

/-- The same orientation, for equal complex structures and equal loops. -/
def loopOr (h : CapGap J₀ S d) (h' : CapGap J₁ S' d) (hJ : J₀ = J₁) (hS : S = S') (r : Or (capF h k)) : Or (capF h' k) := by
  subst hJ hS; exact r

theorem loopOr_rfl (h : CapGap J₀ S d) (r : Or (capF h k)) : loopOr h h rfl rfl r = r := rfl

theorem loopOr_sgn (h : CapGap J₀ S d) (h' : CapGap J₁ S' d) (hJ : J₀ = J₁) (hS : S = S') (n : ℕ) (r : Or (capF h k)) : loopOr h h' hJ hS (sgn n r) = sgn n (loopOr h h' hJ hS r) := by
  subst hJ hS; rfl

theorem par_cast (h : CapGap J₀ S d) (h' : CapGap J₁ S' d) (hJ : J₀ = J₁) (hS : S = S') : par (capF h k) = par (capF h' k) := by
  subst hJ hS; rfl

/-- The rotation of the marker and equal loops. -/
theorem loopOr_rot (h : CapGap J₀ S d) (h' : CapGap J₁ S' d) (hJ : J₀ = J₁) (hS : S = S') {ϑ : ℝ} (e : ∀ u, (capF h k).1 (rtE _ (k + 1) h.pos.le ϑ u) = rtE _ k h.pos.le ϑ ((capF h k).1 u))
    (e' : ∀ u, (capF h' k).1 (rtE _ (k + 1) h'.pos.le ϑ u) = rtE _ k h'.pos.le ϑ ((capF h' k).1 u)) (r : Or (capF h k)) : conjOr _ _ e' (loopOr h h' hJ hS r) = loopOr h h' hJ hS (conjOr _ _ e r) := by
  subst hJ hS; rfl

/-- The reversed loop of `0 ⊕ S`. -/
theorem sumSmLoop_neg (S : SmLoop V) : sumSmLoop S.neg = (sumSmLoop S).neg := by
  refine Subtype.ext (ContinuousMap.ext fun t => ContinuousLinearMap.ext fun v => sumV_ext ?_ ?_)
  · rw [sumSmLoop, sumE_sumS]
    exact ((congrArg Prod.fst (map_neg (Fredholm.sumE V) _)).trans ((congrArg (fun q => -q) (congrArg Prod.fst (sumE_sumS (S := S.1) (-t) v))).trans neg_zero)).symm
  · rw [sumSmLoop, sumE_sumS]
    exact ((congrArg Prod.snd (map_neg (Fredholm.sumE V) _)).trans (congrArg (fun q => -q) (congrArg Prod.snd (sumE_sumS (S := S.1) (-t) v)))).symm

theorem sumSmLoop_cover (S : SmLoop V) (κ : ℕ) : sumSmLoop (S.cover κ) = (sumSmLoop S).cover κ := by
  refine Subtype.ext (ContinuousMap.ext fun t => ContinuousLinearMap.ext fun v => sumV_ext ?_ ?_)
  · rw [sumSmLoop, sumE_sumS]
    exact ((congrArg Prod.fst (map_smul (Fredholm.sumE V) (κ : ℝ) _)).trans ((congrArg (fun q => (κ : ℝ) • q) (congrArg Prod.fst (sumE_sumS (S := S.1) (κ • t) v))).trans (smul_zero _))).symm
  · rw [sumSmLoop, sumE_sumS]
    exact ((congrArg Prod.snd (map_smul (Fredholm.sumE V) (κ : ℝ) _)).trans (congrArg (fun q => (κ : ℝ) • q) (congrArg Prod.snd (sumE_sumS (S := S.1) (κ • t) v)))).symm

end Cast

/-! ## 2. The choice -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- The orientations of the operator of a positive end at `P`, on the contact plane, for special coordinates `ψ`. -/
def PosOr (d : WeightSelector J) (k : ℕ) (P : orbits H) {ψ : SpecialCoord J (stdCS (n - 1))} (hψ : ψ.IsFor P.1) : Type := Or (capF (capGap_orbS P.2 hψ (d.admissible P) (d.lt (some P))) k)

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- **The choice of the orientations at the periodic orbits**, for the weights `d` and the class `k`: special coordinates `ψ` for every simple orbit, used for all its covers, and for every periodic orbit `P` an orientation `o_P` of the operator of a positive end at `P`, on the contact plane. -/
structure OrbitFrames (d : WeightSelector J) (k : ℕ) where
  ψ : orbits H → SpecialCoord J (stdCS (n - 1))
  isFor : ∀ P, (ψ P).IsFor P.1
  /-- One trivialization for each simple orbit. -/
  cls : ∀ P P' : orbits H, P.1.cls = P'.1.cls → ψ P = ψ P'
  /-- The orientation `o_P`. -/
  o : ∀ P : orbits H, PosOr d k P (isFor P)

namespace OrbitFrames

variable {d : WeightSelector J} {k : ℕ}

variable (d k) in
/-- **The choice is possible for every weight selector.** -/
theorem exists_orbitFrames : Nonempty (OrbitFrames d k) := by
  have h0 : ∀ P : orbits H, ∃ ψ : SpecialCoord J (stdCS (n - 1)), ψ.IsFor P.1 := fun P => by
    obtain ⟨γ, hγ⟩ := P.1.reps_nonempty
    obtain ⟨ψ, h⟩ := lemma_18_13_std (J := J) P.2 γ hγ
    exact ⟨ψ, γ, hγ, h⟩
  choose ψ hψ using h0
  let r : orbits H → orbits H := fun P => (⟨P, rfl⟩ : ∃ P' : orbits H, P'.1.cls = P.1.cls).choose
  have hr : ∀ P, (r P).1.cls = P.1.cls := fun P => (⟨P, rfl⟩ : ∃ P' : orbits H, P'.1.cls = P.1.cls).choose_spec
  have key : ∀ (c c' : Quotient (loopSetoid E Q)) (_ : c = c') (h : ∃ P' : orbits H, P'.1.cls = c) (h' : ∃ P' : orbits H, P'.1.cls = c'), h.choose = h'.choose := by rintro c _ rfl h h'; rfl
  have hI : ∀ P, (ψ (r P)).IsFor P.1 := fun P => by
    obtain ⟨γ, h1, h2⟩ := hψ (r P)
    refine ⟨γ, ?_, h2⟩
    have h3 : (r P).1.reps = P.1.reps := by unfold PeriodicOrbit.reps; rw [hr P]
    exact h3 ▸ h1
  exact ⟨⟨fun P => ψ (r P), hI, fun P P' e => congrArg ψ (key _ _ e _ _), fun P => rayOfNeZero ℝ _ (stdVec_ne_zero _)⟩⟩

variable (𝔉 : OrbitFrames d k)

/-- The loop `S_P` on the contact plane, for the chosen trivialization. -/
def loop (P : orbits H) : SmLoop (GWMemoir.StdE (n - 1)) := orbS P.2 (𝔉.isFor P)

/-- The simple orbit below `P`. -/
def prime (P : orbits H) : orbits H := ⟨P.1.prime, IsReebOrbit.prime P.2⟩

/-- **The covers use the trivialization of the simple orbit**: `S_P(t) = κ S_{P'}(κ t)`. -/
theorem loop_cover (P : orbits H) : 𝔉.loop P = (𝔉.loop (prime P)).cover P.1.k := by
  have e : 𝔉.ψ (prime P) = 𝔉.ψ P := 𝔉.cls _ _ rfl
  have key : ∀ (ψ : SpecialCoord J (stdCS (n - 1))) (h : ψ.IsFor (prime P).1) (_ : ψ = 𝔉.ψ P), (orbS (prime P).2 h).cover P.1.k = 𝔉.loop P := by rintro _ h rfl; exact (orbS_cover P.2 (𝔉.isFor P)).symm
  exact (key _ _ e).symm

theorem spec (P : orbits H) : ∀ μ ∈ specSet (Fredholm.asymOp (stdCS (n - 1)) (𝔉.loop P).1), d.δ (some P) < |μ| := spec_orbS P.2 (𝔉.isFor P) (d.admissible P)

theorem gap (P : orbits H) : CapGap (stdCS (n - 1)) (𝔉.loop P) (d.δ (some P)) := capGap_orbS P.2 (𝔉.isFor P) (d.admissible P) (d.lt _)
theorem gap_neg (P : orbits H) : CapGap (stdCS (n - 1)) (𝔉.loop P).neg (d.δ (some P)) := capGap_orbS_neg P.2 (𝔉.isFor P) (d.admissible P) (d.lt _)
theorem spec_neg (P : orbits H) : ∀ μ ∈ specSet (Fredholm.asymOp (stdCS (n - 1)) (𝔉.loop P).neg.1), d.δ (some P) < |μ| := fun μ hμ => by
  have h := 𝔉.spec P (-μ) (neg_mem_spec hμ)
  rwa [abs_neg] at h

/-- The gap for the loop `0 ⊕ S_P` of a positive end on `ℂ ⊕ ξ`. -/
theorem gapS (P : orbits H) : CapGap (sumCS (stdCS (n - 1))) (sumSmLoop (𝔉.loop P)) (d.δ (some P)) := CapGap.sum (d.pos _) (d.lt _) (𝔉.spec P)
/-- The gap for the reversed loop of a negative end. -/
theorem gapS_neg (P : orbits H) : CapGap (sumCS (stdCS (n - 1))) (sumSmLoop (𝔉.loop P)).neg (d.δ (some P)) := sumSmLoop_neg (𝔉.loop P) ▸ CapGap.sum (d.pos _) (d.lt _) (𝔉.spec_neg P)

/-- **The orientation at a positive end**, on `ℂ ⊕ ξ`: `o_ℂ ⊕ o_P`. -/
def pos (hk : 2 ≤ k) (P : orbits H) : Or (capF (𝔉.gapS P) k) := sumOr hk (𝔉.gap P) _ (𝔉.o P)

/-- The orientation `o_P^-` on the contact plane. -/
def oNeg (hk : 2 ≤ k) (P : orbits H) : Or (capF (𝔉.gap_neg P) k) := negOr hk (𝔉.gap P) (𝔉.gap_neg P) (capGap_zero (d.pos _) (d.lt _)) (𝔉.spec P) (𝔉.o P)

/-- **The orientation at a negative end**, on `ℂ ⊕ ξ`: `o_ℂ ⊕ o_P^-`. -/
def neg (hk : 2 ≤ k) (P : orbits H) : Or (capF (𝔉.gapS_neg P) k) :=
  loopOr (CapGap.sum (d.pos _) (d.lt _) (𝔉.spec_neg P)) (𝔉.gapS_neg P) rfl (sumSmLoop_neg _) (sumOr hk (𝔉.gap_neg P) _ (𝔉.oNeg hk P))

/-! ## 3. The rotation of the marker -/

theorem rotS (P : orbits H) (u) : (capF (𝔉.gapS P) k).1 (rtE _ (k + 1) (𝔉.gapS P).pos.le (P.1.k : ℝ)⁻¹ u) = rtE _ k (𝔉.gapS P).pos.le (P.1.k : ℝ)⁻¹ ((capF (𝔉.gapS P) k).1 u) :=
  rot_capF_eq P.1.one_le ((congrArg sumSmLoop (𝔉.loop_cover P)).trans (sumSmLoop_cover _ _)) _ k u

theorem rotS_neg (P : orbits H) (u) : (capF (𝔉.gapS_neg P) k).1 (rtE _ (k + 1) (𝔉.gapS_neg P).pos.le (P.1.k : ℝ)⁻¹ u) = rtE _ k (𝔉.gapS_neg P).pos.le (P.1.k : ℝ)⁻¹ ((capF (𝔉.gapS_neg P) k).1 u) :=
  rot_capF_eq P.1.one_le ((congrArg (fun S => (sumSmLoop S).neg) (𝔉.loop_cover P)).trans ((congrArg SmLoop.neg (sumSmLoop_cover _ _)).trans (cover_neg _ _))) _ k u

/-- The orbits are nondegenerate. -/
theorem nondeg_orbit (d : WeightSelector J) (P : orbits H) : P.1.IsNondegenerate H := (d.admissible P).isNondegenerate P.2

open Classical in
/-- **The rotation of the marker by `1/κ` at a positive end** is `-1` if the orbit is bad, and trivial otherwise. -/
theorem rot_pos (hk : 2 ≤ k) (P : orbits H) : conjOr _ _ (𝔉.rotS P) (𝔉.pos hk P) = sgn (if IsBad H P.1 then 1 else 0) (𝔉.pos hk P) := by
  have h1 := rot_sumOr hk (𝔉.gap P) (𝔉.gapS P) (rot_capF_eq P.1.one_le (orbS_cover P.2 (𝔉.isFor P)) (𝔉.gap P) k) (𝔉.rotS P) (𝔉.o P)
  have h2 := rot_capF_orbit P.2 (𝔉.isFor P) (nondeg_orbit d P) (𝔉.gap P) k (𝔉.o P)
  exact h1.trans ((congrArg (sumOr hk (𝔉.gap P) (𝔉.gapS P)) h2).trans (sumOr_sgn _ _ _ _ _))

open Classical in
/-- **The rotation of the marker by `1/κ` at a negative end.** -/
theorem rot_neg (hk : 2 ≤ k) (P : orbits H) : conjOr _ _ (𝔉.rotS_neg P) (𝔉.neg hk P) = sgn (if IsBad H P.1 then 1 else 0) (𝔉.neg hk P) := by
  have g := CapGap.sum (J₀ := stdCS (n - 1)) (d.pos _) (d.lt _) (𝔉.spec_neg P)
  have e1 : sumSmLoop (𝔉.loop P).neg = (sumSmLoop (𝔉.loop (prime P)).neg).cover P.1.k :=
    (congrArg sumSmLoop ((congrArg SmLoop.neg (𝔉.loop_cover P)).trans (cover_neg _ _))).trans (sumSmLoop_cover _ _)
  have h0 := loopOr_rot g (𝔉.gapS_neg P) rfl (sumSmLoop_neg _) (rot_capF_eq P.1.one_le e1 g k) (𝔉.rotS_neg P) (sumOr hk (𝔉.gap_neg P) g (𝔉.oNeg hk P))
  have h1 := rot_sumOr hk (𝔉.gap_neg P) g (rot_capF_eq P.1.one_le (orbS_neg_cover P.2 (𝔉.isFor P)) (𝔉.gap_neg P) k) (rot_capF_eq P.1.one_le e1 g k) (𝔉.oNeg hk P)
  have h2 := rot_capF_orbit_neg P.2 (𝔉.isFor P) (nondeg_orbit d P) (𝔉.gap_neg P) k (𝔉.oNeg hk P)
  refine h0.trans ((congrArg (loopOr g (𝔉.gapS_neg P) rfl (sumSmLoop_neg _)) (h1.trans ((congrArg (sumOr hk (𝔉.gap_neg P) g) h2).trans (sumOr_sgn _ _ _ _ _)))).trans (loopOr_sgn _ _ _ _ _ _))

/-! ## 4. The parities, and another choice of the orientations -/

theorem par_pos (hk : 2 ≤ k) (P : orbits H) : (par (capF (𝔉.gapS P) k) : ZMod 2) = orbitParity P.2 (𝔉.isFor P) (nondeg_orbit d P) := by
  have h1 := (ZMod.natCast_eq_zero_iff_even).2 (par_sum_capF hk (𝔉.gap P) (𝔉.gapS P))
  rw [← par_capF_orbit P.2 (𝔉.isFor P) (nondeg_orbit d P) (𝔉.gap P) k]
  rw [Nat.cast_add] at h1
  exact (eq_neg_of_add_eq_zero_left h1).trans (ZMod.neg_eq_self_mod_two _)

theorem par_neg (hk : 2 ≤ k) (P : orbits H) : (par (capF (𝔉.gapS_neg P) k) : ZMod 2) = orbitParity P.2 (𝔉.isFor P) (nondeg_orbit d P) := by
  have g := CapGap.sum (J₀ := stdCS (n - 1)) (d.pos _) (d.lt _) (𝔉.spec_neg P)
  rw [← par_cast g (𝔉.gapS_neg P) rfl (sumSmLoop_neg _)]
  have h1 := (ZMod.natCast_eq_zero_iff_even).2 (par_sum_capF hk (𝔉.gap_neg P) g)
  rw [← par_capF_orbit_neg P.2 (𝔉.isFor P) (nondeg_orbit d P) (𝔉.gap_neg P) k]
  rw [Nat.cast_add] at h1
  exact (eq_neg_of_add_eq_zero_left h1).trans (ZMod.neg_eq_self_mod_two _)

/-- **Another choice of the orientations**, `(-1)^{n(P)} o_P`. -/
def sg (m : orbits H → ℕ) : OrbitFrames d k := ⟨𝔉.ψ, 𝔉.isFor, 𝔉.cls, fun P => sgn (m P) (𝔉.o P)⟩

theorem pos_sg (hk : 2 ≤ k) (m : orbits H → ℕ) (P : orbits H) : (𝔉.sg m).pos hk P = sgn (m P) (𝔉.pos hk P) := sumOr_sgn _ _ _ _ _

theorem neg_sg (hk : 2 ≤ k) (m : orbits H → ℕ) (P : orbits H) : (𝔉.sg m).neg hk P = sgn (m P) (𝔉.neg hk P) := by
  rw [neg, neg, ← loopOr_sgn, ← sumOr_sgn]
  exact congrArg (fun q => loopOr _ (𝔉.gapS_neg P) rfl (sumSmLoop_neg _) (sumOr hk (𝔉.gap_neg P) _ q)) (negOr_sgn _ _ _ _ _ _ _)

end OrbitFrames

end SFT.Orientation
