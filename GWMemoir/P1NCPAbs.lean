import GWMemoir.P1NCFCore
import GWMemoir.P1NCFPatch
import GWMemoir.LocAddCmpTransfer

/-!
# Propositions 4.7, 4.23 and 4.25 for a section patched from two models

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.23 (p. 118) and 4.25 (p. 121), for a filled section on `ℂ ⊕ E` of the form

  `f(a, x) = S_a x + N(x) + c(a)`   (`p1ncpMap S N c`)

with `S_a` sc-operators, `N` a map with `C^∞` level maps and `c(a)` smooth points.  The filled
section of a ghost-bubble chart of `Z_{0,3}(ℙ¹)` has this form: `N` is the part on the discs of
the main sphere, `S_a` the linear part near the node together with `Θ⁺ (T_a − T_0) Θ⁻`, and
`c(a) = Θ⁺ (T_a − T_0) e`.

## The derivative along `0 ⊕ E`

* **`p1ncp_levelDeriv_snd`**: `D f(a, x)(0, h) = S_a h + D N(x) h` on every level
  (`p1ncpOp S N m a x`).

## Statements which need no model

* **`p1ncp_prop_4_25`**: Proposition 4.25;
* **`p1ncp_prop_4_23_2`**: bullet (2) of Proposition 4.23;
* **`p1ncp_prop_4_23_3_of_seqCompact`**: bullet (3) of Proposition 4.23 for an sc-smooth map
  on `ℂ ⊕ E`, when the sequences of level operators `h ↦ D f(p_j)(0, h)` have the compactness
  property `P1NCFSeqCompact`;
* `p1ncp_seqCompact_of_sub_tendsto`: the compactness property passes to a sequence which
  differs by a sequence tending to `0` in the operator norm;
* **`p1ncp_prop_4_23_3`**: bullet (3) from the compactness property of the sequences
  `S_{a_j} + D N(y₀)`, `a_j → a₀`, `y₀` a smooth point.

## The two models

`P1NCPData E F E₁ F₁ E₂ F₂` collects `S`, `N`, `c` on `{|a| < r} × W`, a model `f₁` on `E₁` with
`C^∞` level maps, Proposition 4.7 and sc-Fredholm linearizations at smooth points, a model
family `T_a` on `E₂` (sc-Fredholm, sc-smooth, with the compactness property), and sc-operators
`R_i`, `S_i`, `Q_i` and sc⁺-operators `K_i` with `S₁ R₁ + S₂ R₂ = 1`,

  `f₁(R₁ x) = Q₁ f(a, x) + K₁ x + c₁`,   `T_a(e₂ + R₂ x) = Q₂ f(a, x) + K₂ x + c₂`.

* **`P1NCPData.prop_4_7`**, **`P1NCPData.prop_4_25`**;
* `P1NCPData.opI₁`, `P1NCPData.opI₂`: the identities for the level operators, by
  differentiation;
* **`P1NCPData.seqCompact`**, **`P1NCPData.prop_4_23_3`**;
* **`P1NCPData.derivOpAt_fredholm`**: if the operators `S_a + D N(x)` on level `0` are Fredholm
  of index `d` at the smooth points, the linearization of `f` at every smooth point is
  sc-Fredholm of index `d + 2`;
* **`P1NCPData.prop_4_23`**, **`P1NCPData.core`**: Proposition 4.23 and `P1NCFCore … (d + 2)`
  under that hypothesis;
* `p1ncp_lacLvl_op`, `p1ncp_lacLvl_comp`: sc-operators and composites have `C^∞` level maps.

Data of this kind exist: `GWMemoir.p1ncpDataGlue` in `GWMemoir.P1NCPFill`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff
open Set Function Filter Module
open Polyfold

noncomputable section

namespace GWMemoir

variable {E F : ScBanach}

/-! ## 1. The compactness property -/

/-- **The compactness property passes to a sequence which differs by a sequence tending to `0`
in the operator norm.** -/
theorem p1ncp_seqCompact_of_sub_tendsto {X Y : ScBanach} {m : ℕ} {L L' : ℕ → X m →L[ℝ] Y m}
    (h : P1NCFSeqCompact m L) (hLL : Tendsto (fun j => L' j - L j) atTop (𝓝 0)) :
    P1NCFSeqCompact m L' := by
  intro φ hφ g y z ⟨M, hM⟩ hL hy hz
  have h0 : Tendsto (fun j => (L' (φ j) - L (φ j)) (g j)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => ‖L' (φ j) - L (φ j)‖ * M) atTop (𝓝 (0 * M)) :=
      ((tendsto_zero_iff_norm_tendsto_zero.1 (hLL.comp hφ.tendsto_atTop))).mul_const M
    rw [zero_mul] at h1
    exact squeeze_zero_norm (fun j => ((L' (φ j) - L (φ j)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hM j) (norm_nonneg _))) h1
  refine h φ hφ g (fun j => y j - (L' (φ j) - L (φ j)) (g j)) z ⟨M, hM⟩ (fun j => ?_)
    (by simpa using hy.sub h0) hz
  have := hL j
  rw [_root_.sub_apply, this]
  abel

/-- **Bullet (3) of Proposition 4.23 from the compactness property** of the sequences of level
operators `h ↦ D f(p_j)(0, h)`. -/
theorem p1ncp_prop_4_23_3_of_seqCompact {U : Set ((linFamDom E) 0)} {f : (linFamDom E) 0 → F 0}
    (H : ∀ (K : Submodule ℝ ((linFamDom E) 0)), FiniteDimensional ℝ K → K ≤ linFamH E →
      K ≤ (linFamDom E).smooth → ∀ (m : ℕ) (p : ℕ → (linFamDom E) (m + 1))
      (p₀ : (linFamDom E) m),
      (∀ j, (linFamDom E).toBase (m + 1) (p j) ∈ linFamA E ⊔ K ∧
        p j ∈ (linFamDom E).lvlSet U (m + 1)) →
      (linFamDom E).toBase m p₀ ∈ U →
      Tendsto (fun j => (linFamDom E).incl m (p j)) atTop (𝓝 p₀) →
      P1NCFSeqCompact (X := E) (Y := F) m fun j =>
        (levelDeriv (scDeriv U f) m (p j)).comp (ContinuousLinearMap.inr ℝ ℂ (E m))) :
    ∀ (K : Submodule ℝ ((linFamDom E) 0)), FiniteDimensional ℝ K → K ≤ linFamH E →
      K ≤ (linFamDom E).smooth →
      ∀ (m : ℕ) (p : ℕ → (linFamDom E) (m + 1)) (p₀ : (linFamDom E) m)
        (h : ℕ → (linFamDom E) m) (y : ℕ → F m) (z : ℕ → F (m + 1)),
        (∀ j, (linFamDom E).toBase (m + 1) (p j) ∈ linFamA E ⊔ K ∧
          p j ∈ (linFamDom E).lvlSet U (m + 1)) →
        (linFamDom E).toBase m p₀ ∈ U →
        Tendsto (fun j => (linFamDom E).incl m (p j)) atTop (𝓝 p₀) →
        (∀ j, h j ∈ (linFamDom E).levelSub (linFamH E) m) → (∃ M : ℝ, ∀ j, ‖h j‖ ≤ M) →
        (∀ j, levelDeriv (scDeriv U f) m (p j) (h j) = y j + F.incl m (z j)) →
        Tendsto y atTop (𝓝 0) → (∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) →
        ∃ (h₀ : (linFamDom E) m) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 h₀) := by
  intro K hK hKH hKs m p p₀ h y z hp hp₀ hpt hh ⟨M, hM⟩ hD hy hz
  obtain ⟨g₀, ψ, hψ, hlim⟩ := H K hK hKH hKs m p p₀ hp hp₀ hpt id strictMono_id
    (fun j => (h j).2) y z ⟨M, fun j => (norm_snd_le (h j)).trans (hM j)⟩
    (fun j => by
      rw [← hD j]
      change levelDeriv (scDeriv U f) m (p j) ((0 : ℂ), (h j).2) = _
      rw [← eq_of_mem_H (hh j)]) hy hz
  refine ⟨((0 : ℂ), g₀), ψ, hψ, ?_⟩
  have e : h ∘ ψ = fun j => (((0 : ℂ), (h (ψ j)).2) : (linFamDom E) m) :=
    funext fun j => eq_of_mem_H (hh (ψ j))
  rw [e]
  exact (tendsto_const_nhds (x := (0 : ℂ))).prodMk_nhds hlim

/-! ## 2. The section `f(a, x) = S_a x + N(x) + c(a)` -/

/-- **The section** `f(a, x) = S_a x + N(x) + c(a)` on `ℂ ⊕ E`. -/
def p1ncpMap (S : ℂ → ScOperator E F) (N : E 0 → F 0) (c : ℂ → F 0)
    (p : (linFamDom E) 0) : F 0 :=
  S p.1 0 p.2 + N p.2 + c p.1

/-- **The level operator** `S_a + D N(y)` on level `m`. -/
def p1ncpOp (S : ℂ → ScOperator E F) (N : E 0 → F 0) (m : ℕ) (a : ℂ) (y : E m) :
    E m →L[ℝ] F m :=
  S a m + fderiv ℝ (levelMap N m) y

/-- The domain `{|a| < r} × W`. -/
def p1ncpDom (E : ScBanach) (r : ℝ) (W : Set (E 0)) : Set ((linFamDom E) 0) :=
  linFamU E r ∩ {p | p.2 ∈ W}

lemma isOpen_p1ncpDom {r : ℝ} {W : Set (E 0)} (hW : IsOpen W) : IsOpen (p1ncpDom E r W) :=
  isOpen_linFamU.inter (hW.preimage continuous_snd)

lemma mem_lvlSet_p1ncpDom {r : ℝ} {W : Set (E 0)} {m : ℕ} {p : (linFamDom E) m} :
    p ∈ (linFamDom E).lvlSet (p1ncpDom E r W) m ↔ ‖p.1‖ < r ∧ E.toBase m p.2 ∈ W := by
  rw [ScBanach.mem_lvlSet, linFamDom_toBase]; rfl

section Map

variable {S : ℂ → ScOperator E F} {N : E 0 → F 0} {c : ℂ → F 0} (hN : LacLvl N)

include hN in
/-- The derivatives of the level maps of `N` are compatible with the levels. -/
lemma p1ncp_toBase_fderiv (m : ℕ) (y h : E m) :
    F.toBase m (fderiv ℝ (levelMap N m) y h) = fderiv ℝ N (E.toBase m y) (E.toBase m h) := by
  have hc : (F.toBase m) ∘ levelMap N m = N ∘ E.toBase m := funext fun y => hN.toBase m y
  have h1 := (F.toBase m).hasFDerivAt.comp y (((hN.cd m).differentiable (by simp)) y).hasFDerivAt
  have h2 := ((hN.contDiff.differentiable (by simp)) (E.toBase m y)).hasFDerivAt.comp y
    (E.toBase m).hasFDerivAt
  rw [hc] at h1
  exact congrArg (fun L : E m →L[ℝ] F 0 => L h) (h1.unique h2)

variable {U : Set ((linFamDom E) 0)} (hU : IsOpen U) (hf : IsScSmooth U (p1ncpMap S N c))

include hN hU hf in
/-- **The derivative along `0 ⊕ E`** on level `0`: `D f(a, x)(0, h) = S_a h + D N(x) h`. -/
theorem p1ncp_scDeriv_snd {x : (linFamDom E) 1} (hx : x ∈ (linFamDom E).lvlSet U 1) (h : E 0) :
    scDeriv U (p1ncpMap S N c) x ((0 : ℂ), h) =
      S x.1 0 h + fderiv ℝ N (E.toBase 1 x.2) h := by
  set D := scDeriv U (p1ncpMap S N c) x
  have hfd : HasFDerivAt (p1ncpMap S N c ∘ (linFamDom E).toBase 1)
      (D.comp ((linFamDom E).toBase 1)) x :=
    (hf.isSc1.isSc1With_scDeriv.hasFDerivWithinAt x hx).hasFDerivAt
      ((ScBanach.isOpen_lvlSet _ hU 1).mem_nhds hx)
  have hk : ∀ k : E 1, D ((0 : ℂ), E.toBase 1 k) =
      S x.1 0 (E.toBase 1 k) + fderiv ℝ N (E.toBase 1 x.2) (E.toBase 1 k) := fun k => by
    have h1 := hasDerivAt_line hfd (((0 : ℂ), k) : (linFamDom E) 1)
    have e : (fun t : ℝ => (p1ncpMap S N c ∘ (linFamDom E).toBase 1) (x + t • ((0 : ℂ), k))) =
        fun t : ℝ => S x.1 0 (E.toBase 1 x.2 + t • E.toBase 1 k) +
          N (E.toBase 1 x.2 + t • E.toBase 1 k) + c x.1 := by
      funext t
      rw [Function.comp_apply, map_add, map_smul, linFamDom_toBase, linFamDom_toBase]
      simp [p1ncpMap]
    rw [e] at h1
    have hNd : HasFDerivAt N (fderiv ℝ N (E.toBase 1 x.2)) (E.toBase 1 x.2) :=
      ((hN.contDiff.differentiable (by simp)) _).hasFDerivAt
    have hSd : HasFDerivAt (S x.1 0) (S x.1 0) (E.toBase 1 x.2) := (S x.1 0).hasFDerivAt
    have h2 := ((hasDerivAt_line hSd (E.toBase 1 k)).add
      (hasDerivAt_line hNd (E.toBase 1 k))).add_const (c x.1)
    have := h1.unique h2
    rw [ContinuousLinearMap.comp_apply, linFamDom_toBase] at this
    exact this
  have hd : DenseRange (E.toBase 1) := E.denseRange_inclK 0 1
  have := hd.equalizer (g := fun h => D ((0 : ℂ), h))
    (h := fun h => S x.1 0 h + fderiv ℝ N (E.toBase 1 x.2) h)
    (D.continuous.comp (Continuous.prodMk continuous_const continuous_id))
    ((S x.1 0).continuous.add (fderiv ℝ N (E.toBase 1 x.2)).continuous) (funext hk)
  exact congrFun this h

include hN hU hf in
/-- **The level operators along `0 ⊕ E`**: `D f(a, x)(0, h) = S_a h + D N(x) h` on level
`m`. -/
theorem p1ncp_levelDeriv_snd {m : ℕ} {x : (linFamDom E) (m + 1)}
    (hx : x ∈ (linFamDom E).lvlSet U (m + 1)) (h : E m) :
    levelDeriv (scDeriv U (p1ncpMap S N c)) m x ((0 : ℂ), h) =
      p1ncpOp S N m x.1 (E.incl m x.2) h := by
  apply F.toBase_injective m
  rw [hf.isSc1.isSc1With_scDeriv.toBase_levelDeriv hx, linFamDom_toBase]
  have hx' : (linFamDom E).shift.toBase m x ∈ (linFamDom E).lvlSet U 1 :=
    (linFamDom E).mem_lvlSet_shift_toBase.2 hx
  change scDeriv U (p1ncpMap S N c) ((linFamDom E).shift.toBase m x) ((0 : ℂ), E.toBase m h) = _
  have h2 : E.toBase 1 ((linFamDom E).shift.toBase m x).2 = E.toBase m (E.incl m x.2) := by
    have h := (linFamDom E).shift_toBase m x
    rw [linFamDom_toBase, linFamDom_toBase] at h
    exact (congrArg Prod.snd h).symm
  rw [p1ncp_scDeriv_snd hN hU hf hx', shift_toBase_fst, h2]
  change _ = F.toBase m (S x.1 m h + fderiv ℝ (levelMap N m) (E.incl m x.2) h)
  rw [map_add, (S x.1).toBase_comm, p1ncp_toBase_fderiv hN]

include hN hU hf in
/-- **Proposition 4.25 for `f(a, x) = S_a x + N(x) + c(a)`**, `A = ℂ ⊕ 0`, `H = 0 ⊕ E`. -/
theorem p1ncp_prop_4_25 : Prop_4_25 U (p1ncpMap S N c) (linFamA E) (linFamH E) := by
  intro m lam hlam
  have hc : Continuous (fderiv ℝ (levelMap N m)) := (hN.cd m).continuous_fderiv (by simp)
  obtain ⟨r, hr, H⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := 0)) lam hlam
  refine ⟨r, hr, fun a ha _ haU η hη hηr haηU h hh => ?_⟩
  have ha2 : a.2 = 0 := snd_eq_zero_of_mem_A ha
  have hη1 : η.1 = 0 := fst_eq_zero_of_mem_H hη
  obtain ⟨b, k⟩ := h
  have hb : b = 0 := fst_eq_zero_of_mem_H hh
  subst hb
  rw [p1ncp_levelDeriv_snd hN hU hf haU, p1ncp_levelDeriv_snd hN hU hf haηU]
  have e1 : (a + η).1 = a.1 := by rw [Prod.fst_add, hη1, add_zero]
  have e2 : (a + η).2 = η.2 := by rw [Prod.snd_add, ha2, zero_add]
  rw [e1, e2, ha2, map_zero]
  unfold p1ncpOp
  rw [_root_.add_apply, _root_.add_apply, add_sub_add_left_eq_sub,
    ← _root_.sub_apply]
  have hd := H (x := E.incl m η.2) (by
    rw [dist_zero_right]
    exact lt_of_le_of_lt (norm_snd_le ((linFamDom E).incl m η)) hηr)
  rw [dist_eq_norm, norm_sub_rev] at hd
  exact ((fderiv ℝ (levelMap N m) 0 - fderiv ℝ (levelMap N m) (E.incl m η.2)).le_opNorm k).trans
    (mul_le_mul hd.le (norm_snd_le (((0 : ℂ), k) : (linFamDom E) m)) (norm_nonneg _) hlam.le)

include hN in
/-- **Bullet (2) of Proposition 4.23 for `f(a, x) = S_a x + N(x) + c(a)`**: for fixed `a`,
`x ↦ f(a, x)` is `C¹` on every level. -/
theorem p1ncp_prop_4_23_2 (hc : ∀ a, c a ∈ F.smooth) :
    ∀ m : ℕ, ∃ r > 0, ∀ a : (linFamDom E) m, (linFamDom E).toBase m a ∈ linFamA E →
      ‖(linFamDom E).toBase m a‖ < r →
      ContDiffOn ℝ 1 (fun η : (linFamDom E).levelSub (linFamH E) m =>
        levelMap (p1ncpMap S N c) m (a + η))
        {η | a + (η : (linFamDom E) m) ∈ (linFamDom E).lvlSet U m} := by
  intro m
  refine ⟨1, one_pos, fun a _ _ => ?_⟩
  obtain ⟨cm, hcm⟩ := F.mem_smooth_iff.1 (hc a.1) m
  have hin : ContDiff ℝ ∞ fun η : (linFamDom E).levelSub (linFamH E) m =>
      a.2 + (η : (linFamDom E) m).2 :=
    contDiff_const.add ((ContinuousLinearMap.snd ℝ ℂ (E m)).contDiff.comp
      ((linFamDom E).levelSub (linFamH E) m).subtypeL.contDiff)
  have hg : ContDiff ℝ ∞ fun η : (linFamDom E).levelSub (linFamH E) m =>
      S a.1 m (a.2 + (η : (linFamDom E) m).2) + levelMap N m (a.2 + (η : (linFamDom E) m).2) +
        cm :=
    (((S a.1 m).contDiff.comp hin).add ((hN.cd m).comp hin)).add contDiff_const
  have e : (fun η : (linFamDom E).levelSub (linFamH E) m =>
      levelMap (p1ncpMap S N c) m (a + η)) = fun η : (linFamDom E).levelSub (linFamH E) m =>
      S a.1 m (a.2 + (η : (linFamDom E) m).2) + levelMap N m (a.2 + (η : (linFamDom E) m).2) +
        cm := funext fun η => by
    refine levelMap_eq_of_toBase_eq ?_
    rw [map_add, map_add, (S a.1).toBase_comm, hN.toBase, hcm, linFamDom_toBase]
    simp only [p1ncpMap, Prod.fst_add, Prod.snd_add, fst_eq_zero_of_mem_H η.2, add_zero]
  rw [e]
  exact (hg.of_le (by simp)).contDiffOn

end Map

/-! ## 3. Bullet (3) of Proposition 4.23 -/

section Three

variable {S : ℂ → ScOperator E F} {N : E 0 → F 0} {c : ℂ → F 0} (hN : LacLvl N)
  {r : ℝ} {W : Set (E 0)} (hW : IsOpen W)
  (hf : IsScSmooth (p1ncpDom E r W) (p1ncpMap S N c))

include hN hW hf in
/-- **Bullet (3) of Proposition 4.23 for `f(a, x) = S_a x + N(x) + c(a)`** on
`{|a| < r} × W`, from the compactness property of the sequences `S_{a_j} + D N(y₀)` with
`a_j → a₀` and `y₀` a smooth point of `W`. -/
theorem p1ncp_prop_4_23_3
    (hcpt : ∀ (m : ℕ) (a : ℕ → ℂ) (a₀ : ℂ) (y₀ : E m), (∀ j, ‖a j‖ < r) → ‖a₀‖ < r →
      Tendsto a atTop (𝓝 a₀) → E.toBase m y₀ ∈ W → E.toBase m y₀ ∈ E.smooth →
      P1NCFSeqCompact m fun j => p1ncpOp S N m (a j) y₀) :
    ∀ (K : Submodule ℝ ((linFamDom E) 0)), FiniteDimensional ℝ K → K ≤ linFamH E →
      K ≤ (linFamDom E).smooth →
      ∀ (m : ℕ) (p : ℕ → (linFamDom E) (m + 1)) (p₀ : (linFamDom E) m)
        (h : ℕ → (linFamDom E) m) (y : ℕ → F m) (z : ℕ → F (m + 1)),
        (∀ j, (linFamDom E).toBase (m + 1) (p j) ∈ linFamA E ⊔ K ∧
          p j ∈ (linFamDom E).lvlSet (p1ncpDom E r W) (m + 1)) →
        (linFamDom E).toBase m p₀ ∈ p1ncpDom E r W →
        Tendsto (fun j => (linFamDom E).incl m (p j)) atTop (𝓝 p₀) →
        (∀ j, h j ∈ (linFamDom E).levelSub (linFamH E) m) → (∃ M : ℝ, ∀ j, ‖h j‖ ≤ M) →
        (∀ j, levelDeriv (scDeriv (p1ncpDom E r W) (p1ncpMap S N c)) m (p j) (h j) =
          y j + F.incl m (z j)) →
        Tendsto y atTop (𝓝 0) → (∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) →
        ∃ (h₀ : (linFamDom E) m) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 h₀) := by
  refine p1ncp_prop_4_23_3_of_seqCompact fun K hK hKH hKs m p p₀ hp hp₀ hpt => ?_
  have hU := isOpen_p1ncpDom (E := E) (r := r) hW
  have e : (fun j => (levelDeriv (scDeriv (p1ncpDom E r W) (p1ncpMap S N c)) m (p j)).comp
      (ContinuousLinearMap.inr ℝ ℂ (E m))) =
      fun j => p1ncpOp S N m (p j).1 (E.incl m (p j).2) := funext fun j =>
    ContinuousLinearMap.ext fun k => p1ncp_levelDeriv_snd hN hU hf (hp j).2 k
  rw [e]
  have hp₀' : ‖p₀.1‖ < r ∧ E.toBase m p₀.2 ∈ W := by
    rw [linFamDom_toBase] at hp₀; exact hp₀
  have hat : Tendsto (fun j => (p j).1) atTop (𝓝 p₀.1) := (continuous_fst.tendsto p₀).comp hpt
  have hxt : Tendsto (fun j => E.incl m (p j).2) atTop (𝓝 p₀.2) :=
    (continuous_snd.tendsto p₀).comp hpt
  -- the limit is a smooth point
  have hsm : E.toBase m p₀.2 ∈ E.smooth := by
    have := hK
    have hcl : IsClosed ((linFamA E ⊔ K : Submodule ℝ ((linFamDom E) 0)) :
        Set ((linFamDom E) 0)) :=
      Submodule.closed_of_finiteDimensional (linFamA E ⊔ K)
    have hlim : Tendsto (fun j => (linFamDom E).toBase m ((linFamDom E).incl m (p j))) atTop
        (𝓝 ((linFamDom E).toBase m p₀)) := (((linFamDom E).toBase m).continuous.tendsto p₀).comp hpt
    have hmem : (linFamDom E).toBase m p₀ ∈ linFamA E ⊔ K :=
      hcl.mem_of_tendsto hlim (Eventually.of_forall fun j => (hp j).1)
    have hle : linFamA E ⊔ K ≤ (linFamDom E).smooth := sup_le (fun q hq => by
      have hq2 : q.2 = 0 := (Submodule.mem_bot ℝ).1 hq.2
      have : q = ((q.1, 0) : (linFamDom E) 0) := Prod.ext rfl hq2
      rw [this]; exact mem_smooth_fst q.1) hKs
    have := p1ncf_snd_mem_smooth (hle hmem)
    rwa [linFamDom_toBase] at this
  have base := hcpt m (fun j => (p j).1) p₀.1 p₀.2
    (fun j => (mem_lvlSet_p1ncpDom.1 (hp j).2).1) hp₀'.1 hat hp₀'.2 hsm
  refine p1ncp_seqCompact_of_sub_tendsto base ?_
  have hc : Continuous (fderiv ℝ (levelMap N m)) := (hN.cd m).continuous_fderiv (by simp)
  have h1 : Tendsto (fun j => fderiv ℝ (levelMap N m) (E.incl m (p j).2) -
      fderiv ℝ (levelMap N m) p₀.2) atTop (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 ((hc.tendsto p₀.2).comp hxt)
  refine h1.congr fun j => ?_
  unfold p1ncpOp
  rw [add_sub_add_left_eq_sub]

end Three

/-! ## 4. The two models -/

/-- The inclusion `x ↦ (0, x)` of `E` into `ℂ ⊕ E`. -/
def p1ncpInr (E : ScBanach) : ScOperator E (linFamDom E) where
  lvl m := ContinuousLinearMap.inr ℝ ℂ (E m)
  incl_comm _ _ := rfl

/-- **A section `f(a, x) = S_a x + N(x) + c(a)` on `{|a| < r} × W` patched from two models**:
`f₁` on `E₁` with `C^∞` level maps, and the family `T_a` on `E₂`. -/
structure P1NCPData (E F E₁ F₁ E₂ F₂ : ScBanach) where
  /-- the linear family -/
  S : ℂ → ScOperator E F
  /-- the nonlinear part -/
  N : E 0 → F 0
  /-- the part of the parameter -/
  c : ℂ → F 0
  /-- the radius of the parameter -/
  r : ℝ
  /-- the domain of the sections -/
  W : Set (E 0)
  /-- the first model -/
  f₁ : E₁ 0 → F₁ 0
  /-- its domain -/
  U₁ : Set (E₁ 0)
  /-- the second model -/
  T : ℂ → ScOperator E₂ F₂
  R₁ : ScOperator E E₁
  R₂ : ScOperator E E₂
  S₁ : ScOperator E₁ E
  S₂ : ScOperator E₂ E
  Q₁ : ScOperator F F₁
  Q₂ : ScOperator F F₂
  K₁ : ScPlus E F₁
  K₂ : ScPlus E F₂
  e₂ : E₂ 0
  c₁ : F₁ 0
  c₂ : F₂ 0
  hr : 0 < r
  hW : IsOpen W
  hW0 : (0 : E 0) ∈ W
  hN : LacLvl N
  hc : ∀ a, c a ∈ F.smooth
  hf : IsScSmooth (p1ncpDom E r W) (p1ncpMap S N c)
  hf₁ : LacLvl f₁
  hU₁ : IsOpen U₁
  h47₁ : Prop_4_7 U₁ f₁
  h423₁ : ∀ (x : E₁ 1) (hx : x ∈ E₁.lvlSet U₁ 1) (hs : x ∈ E₁.smoothLvl 1),
    IsScFredholm (derivOpAt (hf₁.isScSmooth hU₁) hx hs)
  hT : ∀ a : ℂ, ‖a‖ < r → IsScFredholm (T a)
  hTs : IsScSmooth (linFamU E₂ r) (linFamMap T)
  hTc : LinFamCompact T r
  he₂ : e₂ ∈ E₂.smooth
  hc₁ : c₁ ∈ F₁.smooth
  hc₂ : c₂ ∈ F₂.smooth
  hS : ∀ x : E 0, S₁ 0 (R₁ 0 x) + S₂ 0 (R₂ 0 x) = x
  hW₁ : ∀ x ∈ W, R₁ 0 x ∈ U₁
  hI₁ : ∀ p ∈ p1ncpDom E r W,
    f₁ (R₁ 0 p.2) = Q₁ 0 (p1ncpMap S N c p) + K₁.toScOperator 0 p.2 + c₁
  hI₂ : ∀ p ∈ p1ncpDom E r W,
    T p.1 0 (e₂ + R₂ 0 p.2) = Q₂ 0 (p1ncpMap S N c p) + K₂.toScOperator 0 p.2 + c₂

namespace P1NCPData

variable {E₁ F₁ E₂ F₂ : ScBanach} (D : P1NCPData E F E₁ F₁ E₂ F₂)

/-- The section of the data. -/
abbrev f : (linFamDom E) 0 → F 0 := p1ncpMap D.S D.N D.c

/-- The domain of the data. -/
abbrev U : Set ((linFamDom E) 0) := p1ncpDom E D.r D.W

lemma isOpen_U : IsOpen D.U := isOpen_p1ncpDom D.hW

lemma zero_mem_U : (0 : (linFamDom E) 0) ∈ D.U :=
  ⟨by simpa [linFamU] using D.hr, D.hW0⟩

/-- **Proposition 4.7 for the patched section.** -/
theorem prop_4_7 : Prop_4_7 D.U D.f :=
  p1ncf_prop_4_7_patch (U₂ := linFamU E₂ D.r) (f₂ := linFamMap D.T) D.hf D.h47₁
    (prop_4_7_linFam D.hTs D.hT) D.R₁ D.R₂ D.S₁ D.S₂ D.Q₁ D.Q₂ D.K₁ D.K₂ D.he₂ D.hc₁ D.hc₂ D.hS
    (fun _ hp => D.hW₁ _ hp.2) (fun _ hp => hp.1) D.hI₁ D.hI₂

/-- **Proposition 4.25 for the patched section.** -/
theorem prop_4_25 : Prop_4_25 D.U D.f (linFamA E) (linFamH E) :=
  p1ncp_prop_4_25 D.hN D.isOpen_U D.hf

/-- `S₁ R₁ + S₂ R₂ = 1` on every level. -/
lemma hS_lvl (m : ℕ) (x : E m) : D.S₁ m (D.R₁ m x) + D.S₂ m (D.R₂ m x) = x := by
  apply E.toBase_injective m
  rw [map_add, D.S₁.toBase_comm, D.R₁.toBase_comm, D.S₂.toBase_comm, D.R₂.toBase_comm, D.hS]

/-- **The first identity for the level operators**:
`D f₁(R₁ y₀) R₁ = Q₁ (S_a + D N(y₀)) + K₁`. -/
theorem opI₁ (m : ℕ) {a : ℂ} (ha : ‖a‖ < D.r) {y₀ : E m} (hy : E.toBase m y₀ ∈ D.W)
    (h : E m) :
    fderiv ℝ (levelMap D.f₁ m) (D.R₁ m y₀) (D.R₁ m h) =
      D.Q₁ m (p1ncpOp D.S D.N m a y₀ h) + F₁.incl m (D.K₁ m h) := by
  obtain ⟨cm, hcm⟩ := F.mem_smooth_iff.1 (D.hc a) m
  obtain ⟨c1, hc1⟩ := F₁.mem_smooth_iff.1 D.hc₁ m
  set G₁ : E m → F₁ m := fun y => levelMap D.f₁ m (D.R₁ m y) with hG₁
  set G₂ : E m → F₁ m := fun y =>
    D.Q₁ m (D.S a m y + levelMap D.N m y + cm) + F₁.incl m (D.K₁ m y) + c1 with hG₂
  have hev : G₁ =ᶠ[𝓝 y₀] G₂ := by
    filter_upwards [(E.isOpen_lvlSet D.hW m).mem_nhds hy] with y hyW
    apply F₁.toBase_injective m
    have hI := D.hI₁ ((a, E.toBase m y) : (linFamDom E) 0) ⟨ha, hyW⟩
    have hK : F₁.toBase m (F₁.incl m (D.K₁ m y)) = D.K₁.toScOperator 0 (E.toBase m y) :=
      D.K₁.toScOperator.toBase_comm m y
    simp only [p1ncpMap, map_add] at hI
    rw [hG₁, hG₂]
    simp only [map_add, D.hf₁.toBase, D.R₁.toBase_comm, D.Q₁.toBase_comm, (D.S a).toBase_comm,
      D.hN.toBase, hcm, hK, hc1]
    exact hI
  have hNd : HasFDerivAt (levelMap D.N m) (fderiv ℝ (levelMap D.N m) y₀) y₀ :=
    (((D.hN.cd m).differentiable (by simp)) y₀).hasFDerivAt
  have h1 : HasFDerivAt G₁ ((fderiv ℝ (levelMap D.f₁ m) (D.R₁ m y₀)).comp (D.R₁ m)) y₀ :=
    (((D.hf₁.cd m).differentiable (by simp)) (D.R₁ m y₀)).hasFDerivAt.comp y₀
      (D.R₁ m).hasFDerivAt
  have h2 : HasFDerivAt G₂ ((D.Q₁ m).comp (D.S a m + fderiv ℝ (levelMap D.N m) y₀) +
      (F₁.incl m).comp (D.K₁ m)) y₀ :=
    (((D.Q₁ m).hasFDerivAt.comp y₀ (((D.S a m).hasFDerivAt.add hNd).add_const cm)).add
      ((F₁.incl m).hasFDerivAt.comp y₀ (D.K₁ m).hasFDerivAt)).add_const c1
  have := h1.unique (h2.congr_of_eventuallyEq hev)
  exact congrArg (fun L : E m →L[ℝ] F₁ m => L h) this

/-- **The second identity for the level operators**: `T_a R₂ = Q₂ (S_a + D N(y₀)) + K₂`. -/
theorem opI₂ (m : ℕ) {a : ℂ} (ha : ‖a‖ < D.r) {y₀ : E m} (hy : E.toBase m y₀ ∈ D.W)
    (h : E m) :
    D.T a m (D.R₂ m h) = D.Q₂ m (p1ncpOp D.S D.N m a y₀ h) + F₂.incl m (D.K₂ m h) := by
  obtain ⟨cm, hcm⟩ := F.mem_smooth_iff.1 (D.hc a) m
  obtain ⟨c2, hc2⟩ := F₂.mem_smooth_iff.1 D.hc₂ m
  obtain ⟨em, hem⟩ := E₂.mem_smooth_iff.1 D.he₂ m
  set G₁ : E m → F₂ m := fun y => D.T a m (em + D.R₂ m y) with hG₁
  set G₂ : E m → F₂ m := fun y =>
    D.Q₂ m (D.S a m y + levelMap D.N m y + cm) + F₂.incl m (D.K₂ m y) + c2 with hG₂
  have hev : G₁ =ᶠ[𝓝 y₀] G₂ := by
    filter_upwards [(E.isOpen_lvlSet D.hW m).mem_nhds hy] with y hyW
    apply F₂.toBase_injective m
    have hI := D.hI₂ ((a, E.toBase m y) : (linFamDom E) 0) ⟨ha, hyW⟩
    have hK : F₂.toBase m (F₂.incl m (D.K₂ m y)) = D.K₂.toScOperator 0 (E.toBase m y) :=
      D.K₂.toScOperator.toBase_comm m y
    simp only [p1ncpMap, map_add] at hI
    rw [hG₁, hG₂]
    simp only [map_add, (D.T a).toBase_comm, hem, D.R₂.toBase_comm, D.Q₂.toBase_comm,
      (D.S a).toBase_comm, D.hN.toBase, hcm, hK, hc2]
    exact hI
  have hNd : HasFDerivAt (levelMap D.N m) (fderiv ℝ (levelMap D.N m) y₀) y₀ :=
    (((D.hN.cd m).differentiable (by simp)) y₀).hasFDerivAt
  have h1 : HasFDerivAt G₁ ((D.T a m).comp (D.R₂ m)) y₀ :=
    (D.T a m).hasFDerivAt.comp y₀ ((D.R₂ m).hasFDerivAt.const_add em)
  have h2 : HasFDerivAt G₂ ((D.Q₂ m).comp (D.S a m + fderiv ℝ (levelMap D.N m) y₀) +
      (F₂.incl m).comp (D.K₂ m)) y₀ :=
    (((D.Q₂ m).hasFDerivAt.comp y₀ (((D.S a m).hasFDerivAt.add hNd).add_const cm)).add
      ((F₂.incl m).hasFDerivAt.comp y₀ (D.K₂ m).hasFDerivAt)).add_const c2
  have := h1.unique (h2.congr_of_eventuallyEq hev)
  exact congrArg (fun L : E m →L[ℝ] F₂ m => L h) this

/-- The linearization of the first model at `R₁ y₀`, for a smooth point `y₀` of `W`. -/
lemma exists_model_op {y : E 0} (hy : y ∈ D.W) (hys : y ∈ E.smooth) :
    ∃ L : ScOperator E₁ F₁, IsScFredholm L ∧ ∀ (m : ℕ) (z : E₁ m), E₁.toBase m z = D.R₁ 0 y →
      fderiv ℝ (levelMap D.f₁ m) z = L m := by
  have hsm : D.R₁ 0 y ∈ E₁.smooth := D.R₁.map_smooth hys
  set x₁ : E₁ 1 := lacLift hsm 1 with hx₁d
  have hb : E₁.toBase 1 x₁ = D.R₁ 0 y := toBase_lacLift hsm 1
  have hx₁ : x₁ ∈ E₁.lvlSet D.U₁ 1 := by
    rw [ScBanach.mem_lvlSet, hb]; exact D.hW₁ y hy
  have hs₁ : x₁ ∈ E₁.smoothLvl 1 := by
    change E₁.toBase 1 x₁ ∈ E₁.smooth
    rw [hb]; exact hsm
  exact ⟨derivOpAt (D.hf₁.isScSmooth D.hU₁) hx₁ hs₁, D.h423₁ x₁ hx₁ hs₁, fun m z hz =>
    D.hf₁.fderiv_levelMap D.hU₁ (D.hf₁.isScSmooth D.hU₁) hx₁ hs₁ m (hz.trans hb.symm)⟩

/-- **The compactness property of the sequences `S_{a_j} + D N(y₀)`**, `a_j → a₀`, `y₀` a smooth
point of `W`. -/
theorem seqCompact (m : ℕ) (a : ℕ → ℂ) (a₀ : ℂ) (y₀ : E m) (har : ∀ j, ‖a j‖ < D.r)
    (ha₀ : ‖a₀‖ < D.r) (hat : Tendsto a atTop (𝓝 a₀)) (hy : E.toBase m y₀ ∈ D.W)
    (hys : E.toBase m y₀ ∈ E.smooth) :
    P1NCFSeqCompact m fun j => p1ncpOp D.S D.N m (a j) y₀ := by
  obtain ⟨L, hL, hLe⟩ := D.exists_model_op hy hys
  have h₁ : P1NCFSeqCompact m fun _ : ℕ => fderiv ℝ (levelMap D.f₁ m) (D.R₁ m y₀) := by
    rw [hLe m (D.R₁ m y₀) (D.R₁.toBase_comm m y₀)]
    exact p1ncf_seqCompact_of_tendsto hL tendsto_const_nhds
  have h₂ : P1NCFSeqCompact m fun j => D.T (a j) m :=
    p1ncf_seqCompact_of_linFam (D.hTc a₀ ha₀) har hat m
  exact p1ncf_seqCompact_patch h₁ h₂ D.R₁ D.R₂ D.S₁ D.S₂ D.Q₁ D.Q₂ D.K₁ D.K₂ (D.hS_lvl m)
    (fun j x => D.opI₁ m (har j) hy x) (fun j x => D.opI₂ m (har j) hy x)

/-- **Bullet (3) of Proposition 4.23 for the patched section.** -/
theorem prop_4_23_3 :
    ∀ (K : Submodule ℝ ((linFamDom E) 0)), FiniteDimensional ℝ K → K ≤ linFamH E →
      K ≤ (linFamDom E).smooth →
      ∀ (m : ℕ) (p : ℕ → (linFamDom E) (m + 1)) (p₀ : (linFamDom E) m)
        (h : ℕ → (linFamDom E) m) (y : ℕ → F m) (z : ℕ → F (m + 1)),
        (∀ j, (linFamDom E).toBase (m + 1) (p j) ∈ linFamA E ⊔ K ∧
          p j ∈ (linFamDom E).lvlSet D.U (m + 1)) →
        (linFamDom E).toBase m p₀ ∈ D.U →
        Tendsto (fun j => (linFamDom E).incl m (p j)) atTop (𝓝 p₀) →
        (∀ j, h j ∈ (linFamDom E).levelSub (linFamH E) m) → (∃ M : ℝ, ∀ j, ‖h j‖ ≤ M) →
        (∀ j, levelDeriv (scDeriv D.U D.f) m (p j) (h j) = y j + F.incl m (z j)) →
        Tendsto y atTop (𝓝 0) → (∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) →
        ∃ (h₀ : (linFamDom E) m) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 h₀) :=
  p1ncp_prop_4_23_3 D.hN D.hW D.hf D.seqCompact

/-- **The linearization at a smooth point is sc-Fredholm of index `d + 2`**, when the operators
`S_a + D N(x)` on level `0` are Fredholm of index `d` at the smooth points. -/
theorem derivOpAt_fredholm {d : ℤ}
    (HF : ∀ a : ℂ, ‖a‖ < D.r → ∀ x ∈ D.W, x ∈ E.smooth →
      (p1ncpOp D.S D.N 0 a x).IsFredholm ∧ fredholmIndex (p1ncpOp D.S D.N 0 a x) = d)
    {x : (linFamDom E) 1} (hx : x ∈ (linFamDom E).lvlSet D.U 1)
    (hs : x ∈ (linFamDom E).smoothLvl 1) :
    IsScFredholm (derivOpAt D.hf hx hs) ∧ scIndex (derivOpAt D.hf hx hs) = d + 2 := by
  obtain ⟨hxr, hxW⟩ := mem_lvlSet_p1ncpDom.1 hx
  have hxs : E.toBase 1 x.2 ∈ E.smooth := by
    have := p1ncf_snd_mem_smooth (E := E) hs
    rwa [linFamDom_toBase] at this
  set L := derivOpAt D.hf hx hs with hL
  set P := p1ncpOp D.S D.N 0 x.1 (E.toBase 1 x.2) with hP
  set cc : ℂ →L[ℝ] F 0 := (L 0).comp (ContinuousLinearMap.inl ℝ ℂ (E 0)) with hcc
  have hsnd : ∀ h : E 0, L 0 ((0 : ℂ), h) = P h := fun h => by
    rw [hL, derivOpAt_zero, p1ncp_scDeriv_snd D.hN D.isOpen_U D.hf hx, hP, p1ncpOp,
      funext (levelMap_zero D.N)]
    rfl
  have hL0 : L 0 = P.comp (ContinuousLinearMap.snd ℝ ℂ (E 0)) +
      cc.comp (ContinuousLinearMap.fst ℝ ℂ (E 0)) := by
    refine ContinuousLinearMap.ext fun p => ?_
    have e : p = ((0 : ℂ), p.2) + (p.1, 0) := by ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, hsnd]
    simp [hcc]
  have hcomp : IsCompactOperator (cc.comp (ContinuousLinearMap.fst ℝ ℂ (E 0))) :=
    (isCompactOperator_of_finiteDimensional_range cc).comp_clm _
  obtain ⟨hF, hFi⟩ := HF x.1 hxr _ hxW hxs
  have hF0 : (L 0).IsFredholm := by
    rw [hL0]; exact isFredholm_add_isCompactOperator (isFredholm_comp_snd _ hF) hcomp
  have hsm : ∀ b, cc b ∈ F.smooth := fun b => L.map_smooth (mem_smooth_fst b)
  -- the restriction to `0 ⊕ E` is regularizing
  set T := L.comp (p1ncpInr E) with hT
  have hT0 : ∀ h : E 0, T 0 h = P h := fun h => hsnd h
  obtain ⟨L₁, hL₁, hL₁e⟩ := D.exists_model_op hxW hxs
  have hreg : T.IsRegularizing :=
    p1ncf_regularizing_patch hL₁.isRegularizing (D.hT x.1 hxr).isRegularizing
      D.R₁ D.R₂ D.S₁ D.S₂ D.Q₁ D.Q₂ D.K₁ D.K₂ D.hS
      (fun h => by
        rw [hT0, ← hL₁e 0 (D.R₁ 0 (E.toBase 1 x.2)) rfl]
        exact D.opI₁ 0 hxr (y₀ := E.toBase 1 x.2) hxW h)
      (fun h => by
        rw [hT0]
        exact D.opI₂ 0 hxr (y₀ := E.toBase 1 x.2) hxW h)
  refine ⟨isScFredholm_of_isRegularizing hF0 fun m e he => ?_, ?_⟩
  · have hc' : cc e.1 ∈ range (F.toBase m) := (ScScale.mem_smooth_iff _).1 (hsm e.1) m
    have hT' : T 0 e.2 ∈ range (F.toBase m) := by
      have h1 : L 0 e = P e.2 + cc e.1 := by rw [hL0]; rfl
      obtain ⟨y₁, hy₁⟩ := he
      obtain ⟨y₂, hy₂⟩ := hc'
      refine ⟨y₁ - y₂, ?_⟩
      rw [map_sub, hy₁, hy₂, h1, hT0]
      simp
    obtain ⟨y, hy⟩ := hreg m e.2 hT'
    exact ⟨((e.1, y) : (linFamDom E) m), by rw [linFamDom_toBase, hy]⟩
  · rw [scIndex_eq_fredholmIndex, hL0,
      fredholmIndex_add_isCompactOperator (isFredholm_comp_snd _ hF) hcomp,
      fredholmIndex_comp_snd _ hF, hFi]
    ring

/-- **Proposition 4.23 for the patched section**, when the operators `S_a + D N(x)` on level `0`
are Fredholm of index `d` at the smooth points. -/
theorem prop_4_23 {d : ℤ}
    (HF : ∀ a : ℂ, ‖a‖ < D.r → ∀ x ∈ D.W, x ∈ E.smooth →
      (p1ncpOp D.S D.N 0 a x).IsFredholm ∧ fredholmIndex (p1ncpOp D.S D.N 0 a x) = d) :
    Prop_4_23 D.U D.f (linFamA E) (linFamH E) D.hf :=
  ⟨⟨fun x hx hs => (D.derivOpAt_fredholm HF hx hs).1, fun x hx hs x' hx' hs' => by
      rw [(D.derivOpAt_fredholm HF hx hs).2, (D.derivOpAt_fredholm HF hx' hs').2]⟩,
    p1ncp_prop_4_23_2 D.hN D.hc, D.prop_4_23_3⟩

/-- **`P1NCFCore` for the patched section**, with the index `d + 2`. -/
theorem core {d : ℤ}
    (HF : ∀ a : ℂ, ‖a‖ < D.r → ∀ x ∈ D.W, x ∈ E.smooth →
      (p1ncpOp D.S D.N 0 a x).IsFredholm ∧ fredholmIndex (p1ncpOp D.S D.N 0 a x) = d) :
    P1NCFCore D.U D.f (d + 2) := by
  have h01 : (0 : (linFamDom E) 1) ∈ (linFamDom E).lvlSet D.U 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact D.zero_mem_U
  exact ⟨D.hf, D.prop_4_7, D.prop_4_23 HF, D.prop_4_25, 0, h01,
    (linFamDom E).zero_mem_smoothLvl_one,
    (D.derivOpAt_fredholm HF h01 (linFamDom E).zero_mem_smoothLvl_one).2⟩

end P1NCPData

/-! ## 5. Maps with `C^∞` level maps -/

/-- The level-`0` map of an sc-operator has `C^∞` level maps. -/
lemma p1ncp_lacLvl_op {X Y : ScBanach} (T : ScOperator X Y) : LacLvl (T 0) where
  mem m x := ⟨T m x, T.toBase_comm m x⟩
  cd m := by
    rw [show levelMap (T 0) m = T m from
      funext fun x => levelMap_eq_of_toBase_eq (T.toBase_comm m x)]
    exact (T m).contDiff

/-- A composite of maps with `C^∞` level maps has `C^∞` level maps. -/
lemma p1ncp_lacLvl_comp {X Y Z : ScBanach} {f : X 0 → Y 0} {g : Y 0 → Z 0} (hg : LacLvl g)
    (hf : LacLvl f) : LacLvl (g ∘ f) where
  mem m x := ⟨levelMap g m (levelMap f m x), by rw [hg.toBase, hf.toBase]; rfl⟩
  cd m := by
    rw [funext (hf.levelMap_comp hg m)]
    exact (hg.cd m).comp (hf.cd m)

end GWMemoir
