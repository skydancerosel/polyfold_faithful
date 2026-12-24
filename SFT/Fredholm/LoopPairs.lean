import SFT.Fredholm.LoopOps
import SFT.Fredholm.OrbitLoopClass
import SFT.PeriodicOrbitExamples

/-!
# Nodes and non-degenerate periodic orbits as pairs of a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11 and §18.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179,
§4.3–§4.5.

* **`PairLoop E ρ`**: the complex structure, the asymptotic constants and the loop at a pair of points.  `PairLoop.node`: a node; **`PairLoop.orbit`**: a
  periodic orbit with an admissible weight `ρ ≤ 2π`, in the frame `ℂ ⊕ F` of special coordinates.
* `PairPar X`: for every pair whether it is glued, the length, the twist and the phase of the loop.
* **`frozenFamily`**: the operators `½ (∂_s + J ∂_t + S(t + θ))` at the pairs of `X` for all these parameters, as a `LoopFamily`.
* **`exists_orbitOps`**: pairs of nodes and of non-degenerate orbits, in any combination: there is one bound `ρ > 0` for the weights, and with it an instance of
  `NeckOps` whose bounds are uniform in the lengths, the twists and the phases; `exists_orbitOps_hyp`: an example.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Real Manifold
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General
open GWMemoir.Neck (stdCutoff isCutoff_stdCutoff IsCutoff)

noncomputable section

namespace SFT.Fredholm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}

/-! ## 1. A pair of points -/

variable (E) in
/-- **The data at a pair of points**: a node, or two punctures over the same periodic orbit. -/
structure PairLoop (ρ : ℝ) where
  /-- The complex structure. -/
  J : E →L[ℝ] E
  /-- The projection onto the asymptotic constants. -/
  pr : E →L[ℝ] E
  /-- The class of the loops. -/
  loops : Set (ℝ → E →L[ℝ] E)
  cls : LoopClass J pr ρ loops
  refl : ∀ S ∈ loops, (fun t => -S (-t)) ∈ loops
  /-- The loop. -/
  S : ℝ → E →L[ℝ] E
  S_mem : S ∈ loops

namespace PairLoop

variable {ρ ρ' : ℝ}

/-- The same data with a smaller bound for the weights. -/
def mono (P : PairLoop E ρ) (h0 : 0 < ρ') (h : ρ' ≤ ρ) : PairLoop E ρ' := { P with cls := P.cls.mono h0 h }

/-- **A node**: `S = 0`, and all constants are admitted. -/
def node {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) : PairLoop E (2 * π) where
  J := J
  pr := 1
  loops := {fun _ => 0}
  cls := loopClass_zero hJ
  refl := by rintro _ rfl; exact funext fun t => neg_zero
  S := fun _ => 0
  S_mem := rfl

lemma refl' (P : PairLoop E ρ) (c : ℝ) : (fun t => -P.S (c - t)) ∈ P.loops := by
  have h := P.cls.rot _ (P.refl _ P.S_mem) (-c)
  have e : (fun t => -P.S (c - t)) = fun t => (fun t => -P.S (-t)) (t + -c) := funext fun t => by
    simp only [neg_add, neg_neg]; rw [neg_add_eq_sub]
  rwa [e]

section Orbit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace V Q] [IsManifold 𝓘(ℝ, V) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian V Q n} {J : H.CompatibleJ} {φ : StdCoord J} {P : PeriodicOrbit V Q}

/-- **A periodic orbit** with an admissible weight `ρ ≤ 2π`: the loop is that of the asymptotic operator, and the constants are those in `ℂ ⊕ 0`. -/
def orbit (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (hρ : IsAdmissibleWeight J P ρ) (h1 : ρ ≤ 2 * π) : PairLoop (SumV (StdE (n - 1))) ρ where
  J := (sumCS (stdCS (n - 1))).J
  pr := prC (StdE (n - 1))
  loops := loopRot (asymS φ P) ∪ reflSet (loopRot (asymS φ P))
  cls := loopClass_orbit hP hφ hρ h1
  refl := by
    rintro S (hS | hS)
    · refine Or.inr ?_
      change (fun t => -(-S (- -t))) ∈ loopRot (asymS φ P)
      simpa only [neg_neg] using hS
    · exact Or.inl hS
  S := fun t => asymS φ P (t : AddCircle (1 : ℝ))
  S_mem := Or.inl ⟨0, by simp only [add_zero]⟩

end Orbit

end PairLoop

/-! ## 2. The parameters -/

/-- **The parameters at the pairs of a surface**: whether a pair is glued, the length `R ≥ 14`, the twist `ϑ` and the phase `θ` of the loop. -/
structure PairPar (X : NodalSurface m) where
  /-- The pair is glued. -/
  gl : X.nodes → Prop
  /-- The length of the neck. -/
  R : X.nodes → ℝ
  R_ge : ∀ n, 14 ≤ R n
  /-- The twist. -/
  ϑ : X.nodes → ℝ
  /-- The phase of the loop. -/
  θ : X.nodes → ℝ

variable {X : NodalSurface m}

/-- One of the two points of a pair (at an orbit: the one in the upper level). -/
def IsFst (x : nodalPts X) : Prop := (Quot.out (nodeOf x).1).1 = x.1

lemma isFst_partner (x : nodalPts X) : IsFst (partner x) ↔ ¬IsFst x := by
  have h1 : s((Quot.out (nodeOf x).1).1, (Quot.out (nodeOf x).1).2) = s(x.1, (partner x).1) := by
    rw [← nodeOf_eq x]; exact Quot.out_eq (nodeOf x).1
  have h2 : (partner x).1 ≠ x.1 := fun h => partner_ne x (Subtype.ext h)
  rw [IsFst, IsFst, nodeOf_partner]
  rcases Sym2.eq_iff.1 h1 with h | h
  · rw [h.1]; exact ⟨fun h3 => absurd h3.symm h2, fun h3 => absurd rfl h3⟩
  · rw [h.1]; exact ⟨fun _ => h2, fun _ => rfl⟩

open Classical in
/-- The loops at the two points of a pair: `S(t + θ)` and `-S(ϑ - t + θ)`. -/
def pairS {ρ : ℝ} (P : X.nodes → PairLoop E ρ) (b : PairPar X) (x : nodalPts X) : ℝ → E →L[ℝ] E :=
  if IsFst x then fun t => (P (nodeOf x)).S (t + b.θ (nodeOf x)) else fun t => -(P (nodeOf x)).S (b.ϑ (nodeOf x) + b.θ (nodeOf x) - t)

lemma pairS_refl {ρ : ℝ} (P : X.nodes → PairLoop E ρ) (b : PairPar X) (x : nodalPts X) (t : ℝ) :
    pairS P b (partner x) (b.ϑ (nodeOf x) - t) = -pairS P b x t := by
  by_cases h : IsFst x
  · rw [pairS, pairS, if_neg fun h' => (isFst_partner x).1 h' h, if_pos h, nodeOf_partner]
    congr 2; ring
  · rw [pairS, pairS, if_pos ((isFst_partner x).2 h), if_neg h, nodeOf_partner, neg_neg]
    congr 1; ring

lemma uniSmooth_zero {ι : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : ι → ℝ × ℝ → ℝ} :
    UniSmooth w fun _ _ => (0 : F) :=
  ⟨fun _ => contDiff_const, fun _ _ _ => rfl, fun n => ⟨0, fun i x => by
    rw [zero_mul]
    exact (norm_le_zero_iff.2 (congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := ℝ × ℝ) (F := F)) x)).trans le_rfl⟩⟩

/-- **The operators `½ (∂_s + J ∂_t + S(t + θ))` at the pairs**, for all lengths, twists and phases. -/
def frozenFamily {ρ : ℝ} (P : X.nodes → PairLoop E ρ) : LoopFamily X E (PairPar X) where
  gl b := b.gl
  β := stdCutoff
  isCutoff := isCutoff_stdCutoff
  ρ := 1
  ρ_pos := one_pos
  J₀ n := (P n).J
  J₀_sq n := (P n).cls.J_sq
  R b x := b.R (nodeOf x)
  ϑ b x := b.ϑ (nodeOf x)
  R_ge b x _ := b.R_ge _
  R_partner b x := by rw [nodeOf_partner]
  ϑ_partner b x := by rw [nodeOf_partner]
  JJ _ x _ := (P (nodeOf x)).J
  J₁ _ x := (P (nodeOf x)).J
  N _ _ _ := 0
  JJ_sq _ x _ := (P (nodeOf x)).cls.J_sq
  J₁_le := by
    have := Fintype.ofFinite X.nodes
    exact ⟨∑ n, ‖(P n).J‖, fun _ x => Finset.single_le_sum (f := fun n => ‖(P n).J‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (nodeOf x))⟩
  close _ x p := by simp
  smooth_JJ := by simpa only [sub_self] using uniSmooth_zero
  smooth_N := uniSmooth_zero
  smooth_JJ' := by simpa only [sub_self] using uniSmooth_zero
  smooth_N' := uniSmooth_zero
  JJ_refl b x p _ := by rw [nodeOf_partner]
  N_refl _ _ _ _ := neg_zero.symm
  pr n := (P n).pr
  gap := ρ
  loops n := (P n).loops
  cls n := (P n).cls
  S := pairS P
  S_mem b x := by
    rw [pairS]
    split_ifs
    · exact (P _).cls.rot _ (P _).S_mem _
    · exact (P _).refl' _
  S_refl b x t _ := pairS_refl P b x t
  comm b x t v := by
    rw [(P (nodeOf x)).cls.J_sq, (P (nodeOf x)).cls.J_sq, map_neg]
  J₁_pr b x v := by rw [(P (nodeOf x)).cls.J_sq, map_neg, (P (nodeOf x)).cls.pr_pr]

/-- The operator at a pair which is not glued. -/
theorem frozenFamily_core_free {ρ : ℝ} (P : X.nodes → PairLoop E ρ) (b : PairPar X) {x : nodalPts X} (hx : ¬b.gl (nodeOf x))
    (h : nodalPts X → ℝ × ℝ → E) (p : ℝ × ℝ) :
    (frozenFamily P).core b h x p = dbarS (P (nodeOf x)).J (pairS P b x) (h x) p := by
  rw [LoopFamily.core, dif_neg (show ¬(frozenFamily P).gl b (nodeOf x) from hx)]
  change (1 / 2 : ℝ) • (_ + _) + (0 : E →L[ℝ] E) _ + _ = _
  rw [zero_apply, add_zero]
  rfl

/-! ## 3. Nodes and orbits -/

section Orbits

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Q : Type*} [TopologicalSpace Q] [T2Space Q] [ChartedSpace V Q] [IsManifold 𝓘(ℝ, V) ∞ Q] {n : ℕ}
  {H : StableHamiltonian V Q n} {J : H.CompatibleJ}

variable (J) in
/-- What there is at a pair: a node (`none`) or a non-degenerate periodic orbit with special coordinates. -/
abbrev PairKind : Type _ := Option {q : PeriodicOrbit V Q × StdCoord J // IsReebOrbit H q.1 ∧ q.1.IsNondegenerate H ∧ q.2.IsFor q.1}

/-- The loop at a pair of the given kind: `0`, or that of the asymptotic operator of the orbit. -/
def kindS : PairKind J → ℝ → SumV (StdE (n - 1)) →L[ℝ] SumV (StdE (n - 1))
  | none => fun _ => 0
  | some q => fun t => asymS q.1.2 q.1.1 (t : AddCircle (1 : ℝ))

/-- The projection onto the asymptotic constants at a pair of the given kind. -/
def kindPr : PairKind J → SumV (StdE (n - 1)) →L[ℝ] SumV (StdE (n - 1))
  | none => 1
  | some _ => prC (StdE (n - 1))

theorem exists_pairLoop (o : PairKind J) : ∃ (ρ : ℝ) (P : PairLoop (SumV (StdE (n - 1))) ρ), 0 < ρ ∧
    P.J = (sumCS (stdCS (n - 1))).J ∧ P.pr = kindPr o ∧ P.S = kindS o := by
  rcases o with - | ⟨⟨P, φ⟩, hP, hn, hφ⟩
  · exact ⟨_, PairLoop.node (sumCS (stdCS (n - 1))).sq, by positivity, rfl, rfl, rfl⟩
  · obtain ⟨ρ, h1, h2⟩ := exists_admissibleWeight (J := J) hP hn (show 0 < 2 * π by positivity)
    exact ⟨ρ, PairLoop.orbit hP hφ h2 h1.le, h2.1, rfl, rfl, rfl⟩

/-- **Nodes and non-degenerate periodic orbits in any combination**: there are a bound `ρ > 0` and an instance of `NeckOps` with the weights below `min(1, ρ)`
which consists of the filled operators `½ (∂_s + J ∂_t + S(t + θ))`, for all lengths, twists and phases. -/
theorem exists_orbitOps (o : X.nodes → PairKind J) : ∃ (ρ : ℝ) (P : X.nodes → PairLoop (SumV (StdE (n - 1))) ρ), 0 < ρ ∧
    (∀ x, (P x).J = (sumCS (stdCS (n - 1))).J ∧ (P x).pr = kindPr (o x) ∧ (P x).S = kindS (o x)) ∧
    (frozenFamily P).toOps.ρ = min 1 ρ := by
  choose ρ P h0 h1 using fun x => exists_pairLoop (o x)
  obtain ⟨r, hr, hr'⟩ : ∃ r, 0 < r ∧ ∀ x, r ≤ ρ x := by
    have := Fintype.ofFinite X.nodes
    rcases isEmpty_or_nonempty X.nodes with h | h
    · exact ⟨1, one_pos, fun x => h.elim x⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty ρ, (Finset.lt_inf'_iff _).2 fun x _ => h0 x, fun x => Finset.inf'_le _ (Finset.mem_univ x)⟩
  exact ⟨r, fun x => (P x).mono hr (hr' x), hr, h1, rfl⟩

end Orbits

/-- **Example**: every pair of `X` is a node or one of the hyperbolic orbits `([γ], k, k)`, `k ≥ 1`, of `hypSH j`. -/
theorem exists_orbitOps_hyp (j : ℤ) (o : X.nodes → ℕ) : ∃ (K : X.nodes → PairKind (hypCJ j)) (ρ : ℝ) (P : X.nodes → PairLoop (SumV (StdE 1)) ρ), 0 < ρ ∧
    (∀ x, o x = 0 → K x = none) ∧ (∀ (x) (h : 1 ≤ o x), ∃ q, K x = some q ∧ q.1.1 = LoopData.orb 1 (o x) h) ∧
    (∀ x, (P x).pr = kindPr (K x) ∧ (P x).S = kindS (K x)) ∧ (frozenFamily P).toOps.ρ = min 1 ρ := by
  let K : X.nodes → PairKind (hypCJ j) := fun x => if h : 1 ≤ o x then
    some ⟨(LoopData.orb 1 (o x) h, (hypData j).coord), (hypData j).isReebOrbit_orb _ h, isNondegenerate_orb j _ h, (hypData j).coord_isFor _ h⟩ else none
  obtain ⟨ρ, P, h0, h1, h2⟩ := exists_orbitOps K
  exact ⟨K, ρ, P, h0, fun x hx => dif_neg (by omega), fun x h => ⟨_, dif_pos h, rfl⟩, fun x => (h1 x).2, h2⟩

end SFT.Fredholm
