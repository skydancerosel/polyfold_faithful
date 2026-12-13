import GWMemoir.NTParDom
import GWMemoir.P1NCUAbs

/-!
# A section on `V ⊕ E` patched from two models: Propositions 4.7, 4.23, 4.25

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.23 (p. 118), 4.25 (p. 121) and 4.8 (p. 104), for a filled section on `V ⊕ E`
(`V` a finite-dimensional real normed space of gluing parameters) of the form

  `f(p, x) = S_p x + N(x) + c(p)`   (`ppMap S N c`),

with `S_p` sc-operators, `N` a map with `C^∞` level maps and `c(p)` smooth points.  This is
`GWMemoir.P1NCPAbs`, `GWMemoir.P1NCTAbs`, `GWMemoir.P1NCFCore` §1 and `GWMemoir.P1NCUAbs` §3
with the parameter `a ∈ ℂ` replaced by `p ∈ V`; the generic statements of those files on
sc-operators (`p1nct_regularizing_patch`, `p1nct_seqCompact_patch`, …) are used unchanged.

The memoir states Propositions 4.23 and 4.25 for a splitting `A ⊕ H` of the domain; the
definitions `GWMemoir.Prop_4_23`, `GWMemoir.Prop_4_25` take any two submodules `A`, `H`, and
`GWMemoir.memoir_proposition_4_8_of_4_23` asks for an sc-splitting with `A` finite-dimensional.
Here `A = V ⊕ 0`, `H = 0 ⊕ E` (`parA`, `parH`).

## Main results

* `pp_levelDeriv_snd`: `D f(p, x)(0, h) = S_p h + D N(x) h` on every level (`ppOp`);
* **`pp_prop_4_25`**, **`pp_prop_4_23_2`**, **`pp_prop_4_23_3`**: Proposition 4.25 and
  bullets (2), (3) of Proposition 4.23 for `ppMap`;
* `PFCore V U f n`: `f` sc-smooth, Propositions 4.7, 4.23, 4.25, and index `n` at one smooth
  point; **`PFCore.props`**: `PFCore V U f n` implies `P1NCProps U f (parA V E) (parH V E) n`;
* `PModel`, `PFam V`, `PPatchData V`: a nonlinear model, a family model over `V`, and the
  patching data (the fields of `GWMemoir.P1NCTData` over `V`);
* **`PPatchData.prop_4_7`**, **`PPatchData.prop_4_23`**, **`PPatchData.core`** (index
  `d + dim V`), **`PPatchData.core_restrict`**;
* `P1NCTData.toPP`: the data of `GWMemoir.P1NCTData` are data over `V = ℂ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff
open Set Function Filter Module Topology
open Polyfold

noncomputable section

namespace GWMemoir

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E F : ScBanach}

/-! ## 1. Bullet (3) of Proposition 4.23 from the compactness of the level operators -/

/-- **Bullet (3) of Proposition 4.23 from the compactness property** of the sequences of level
operators `h ↦ D f(p_j)(0, h)`. -/
theorem pp_prop_4_23_3_of_seqCompact {U : Set ((parDom V E) 0)} {f : (parDom V E) 0 → F 0}
    (H : ∀ (K : Submodule ℝ ((parDom V E) 0)), FiniteDimensional ℝ K → K ≤ parH V E →
      K ≤ (parDom V E).smooth → ∀ (m : ℕ) (p : ℕ → (parDom V E) (m + 1))
      (p₀ : (parDom V E) m),
      (∀ j, (parDom V E).toBase (m + 1) (p j) ∈ parA V E ⊔ K ∧
        p j ∈ (parDom V E).lvlSet U (m + 1)) →
      (parDom V E).toBase m p₀ ∈ U →
      Tendsto (fun j => (parDom V E).incl m (p j)) atTop (𝓝 p₀) →
      P1NCFSeqCompact (X := E) (Y := F) m fun j =>
        (levelDeriv (scDeriv U f) m (p j)).comp (ContinuousLinearMap.inr ℝ V (E m))) :
    ∀ (K : Submodule ℝ ((parDom V E) 0)), FiniteDimensional ℝ K → K ≤ parH V E →
      K ≤ (parDom V E).smooth →
      ∀ (m : ℕ) (p : ℕ → (parDom V E) (m + 1)) (p₀ : (parDom V E) m)
        (h : ℕ → (parDom V E) m) (y : ℕ → F m) (z : ℕ → F (m + 1)),
        (∀ j, (parDom V E).toBase (m + 1) (p j) ∈ parA V E ⊔ K ∧
          p j ∈ (parDom V E).lvlSet U (m + 1)) →
        (parDom V E).toBase m p₀ ∈ U →
        Tendsto (fun j => (parDom V E).incl m (p j)) atTop (𝓝 p₀) →
        (∀ j, h j ∈ (parDom V E).levelSub (parH V E) m) → (∃ M : ℝ, ∀ j, ‖h j‖ ≤ M) →
        (∀ j, levelDeriv (scDeriv U f) m (p j) (h j) = y j + F.incl m (z j)) →
        Tendsto y atTop (𝓝 0) → (∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) →
        ∃ (h₀ : (parDom V E) m) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 h₀) := by
  intro K hK hKH hKs m p p₀ h y z hp hp₀ hpt hh ⟨M, hM⟩ hD hy hz
  obtain ⟨g₀, ψ, hψ, hlim⟩ := H K hK hKH hKs m p p₀ hp hp₀ hpt id strictMono_id
    (fun j => (h j).2) y z ⟨M, fun j => (norm_snd_le (h j)).trans (hM j)⟩
    (fun j => by
      rw [← hD j]
      change levelDeriv (scDeriv U f) m (p j) ((0 : V), (h j).2) = _
      rw [← par_eq_of_mem_H (hh j)]) hy hz
  refine ⟨((0 : V), g₀), ψ, hψ, ?_⟩
  have e : h ∘ ψ = fun j => (((0 : V), (h (ψ j)).2) : (parDom V E) m) :=
    funext fun j => par_eq_of_mem_H (hh (ψ j))
  rw [e]
  exact (tendsto_const_nhds (x := (0 : V))).prodMk_nhds hlim

/-! ## 2. The section `f(p, x) = S_p x + N(x) + c(p)` -/

/-- **The section** `f(p, x) = S_p x + N(x) + c(p)` on `V ⊕ E`. -/
def ppMap (S : V → ScOperator E F) (N : E 0 → F 0) (c : V → F 0) (p : (parDom V E) 0) : F 0 :=
  S p.1 0 p.2 + N p.2 + c p.1

/-- **The level operator** `S_p + D N(y)` on level `m`. -/
def ppOp (S : V → ScOperator E F) (N : E 0 → F 0) (m : ℕ) (p : V) (y : E m) :
    E m →L[ℝ] F m :=
  S p m + fderiv ℝ (levelMap N m) y

variable (V) in
/-- The domain `{‖p‖ < r} × W`. -/
def ppDom (E : ScBanach) (r : ℝ) (W : Set (E 0)) : Set ((parDom V E) 0) :=
  parU V E r ∩ {p | p.2 ∈ W}

theorem ppMap_complex (S : ℂ → ScOperator E F) (N : E 0 → F 0) (c : ℂ → F 0) :
    ppMap S N c = p1ncpMap S N c := rfl

theorem ppOp_complex (S : ℂ → ScOperator E F) (N : E 0 → F 0) :
    ppOp S N = p1ncpOp S N := rfl

theorem ppDom_complex (E : ScBanach) (r : ℝ) (W : Set (E 0)) :
    ppDom ℂ E r W = p1ncpDom E r W := rfl

lemma isOpen_ppDom {r : ℝ} {W : Set (E 0)} (hW : IsOpen W) : IsOpen (ppDom V E r W) :=
  isOpen_parU.inter (hW.preimage continuous_snd)

lemma mem_lvlSet_ppDom {r : ℝ} {W : Set (E 0)} {m : ℕ} {p : (parDom V E) m} :
    p ∈ (parDom V E).lvlSet (ppDom V E r W) m ↔ ‖p.1‖ < r ∧ E.toBase m p.2 ∈ W := by
  rw [ScBanach.mem_lvlSet, parDom_toBase]; rfl

section Map

variable {S : V → ScOperator E F} {N : E 0 → F 0} {c : V → F 0} (hN : LacLvl N)
  {U : Set ((parDom V E) 0)} (hU : IsOpen U) (hf : IsScSmooth U (ppMap S N c))

include hN hU hf in
/-- **The derivative along `0 ⊕ E`** on level `0`: `D f(p, x)(0, h) = S_p h + D N(x) h`. -/
theorem pp_scDeriv_snd {x : (parDom V E) 1} (hx : x ∈ (parDom V E).lvlSet U 1) (h : E 0) :
    scDeriv U (ppMap S N c) x ((0 : V), h) =
      S x.1 0 h + fderiv ℝ N (E.toBase 1 x.2) h := by
  set D := scDeriv U (ppMap S N c) x
  have hfd : HasFDerivAt (ppMap S N c ∘ (parDom V E).toBase 1)
      (D.comp ((parDom V E).toBase 1)) x :=
    p1ncd_hasFDerivAt hU hf.isSc1 hx
  have hk : ∀ k : E 1, D ((0 : V), E.toBase 1 k) =
      S x.1 0 (E.toBase 1 k) + fderiv ℝ N (E.toBase 1 x.2) (E.toBase 1 k) := fun k => by
    have h1 := hasDerivAt_line hfd (((0 : V), k) : (parDom V E) 1)
    have e : (fun t : ℝ => (ppMap S N c ∘ (parDom V E).toBase 1) (x + t • ((0 : V), k))) =
        fun t : ℝ => S x.1 0 (E.toBase 1 x.2 + t • E.toBase 1 k) +
          N (E.toBase 1 x.2 + t • E.toBase 1 k) + c x.1 := by
      funext t
      rw [Function.comp_apply, map_add, map_smul, parDom_toBase, parDom_toBase]
      simp [ppMap]
    rw [e] at h1
    have hNd : HasFDerivAt N (fderiv ℝ N (E.toBase 1 x.2)) (E.toBase 1 x.2) :=
      ((hN.contDiff.differentiable (by simp)) _).hasFDerivAt
    have hSd : HasFDerivAt (S x.1 0) (S x.1 0) (E.toBase 1 x.2) := (S x.1 0).hasFDerivAt
    have h2 := ((hasDerivAt_line hSd (E.toBase 1 k)).add
      (hasDerivAt_line hNd (E.toBase 1 k))).add_const (c x.1)
    have := h1.unique h2
    rw [ContinuousLinearMap.comp_apply, parDom_toBase] at this
    exact this
  have hd : DenseRange (E.toBase 1) := E.denseRange_inclK 0 1
  have := hd.equalizer (g := fun h => D ((0 : V), h))
    (h := fun h => S x.1 0 h + fderiv ℝ N (E.toBase 1 x.2) h)
    (D.continuous.comp (Continuous.prodMk continuous_const continuous_id))
    ((S x.1 0).continuous.add (fderiv ℝ N (E.toBase 1 x.2)).continuous) (funext hk)
  exact congrFun this h

include hN hU hf in
/-- **The level operators along `0 ⊕ E`**: `D f(p, x)(0, h) = S_p h + D N(x) h` on level
`m`. -/
theorem pp_levelDeriv_snd {m : ℕ} {x : (parDom V E) (m + 1)}
    (hx : x ∈ (parDom V E).lvlSet U (m + 1)) (h : E m) :
    levelDeriv (scDeriv U (ppMap S N c)) m x ((0 : V), h) =
      ppOp S N m x.1 (E.incl m x.2) h := by
  apply F.toBase_injective m
  rw [hf.isSc1.isSc1With_scDeriv.toBase_levelDeriv hx, parDom_toBase]
  have hx' : (parDom V E).shift.toBase m x ∈ (parDom V E).lvlSet U 1 :=
    (parDom V E).mem_lvlSet_shift_toBase.2 hx
  change scDeriv U (ppMap S N c) ((parDom V E).shift.toBase m x) ((0 : V), E.toBase m h) = _
  rw [pp_scDeriv_snd hN hU hf hx', par_shift_toBase_fst, par_shift_toBase_snd]
  change _ = F.toBase m (S x.1 m h + fderiv ℝ (levelMap N m) (E.incl m x.2) h)
  rw [map_add, (S x.1).toBase_comm, p1ncp_toBase_fderiv hN]

include hN hU hf in
/-- **Proposition 4.25 for `f(p, x) = S_p x + N(x) + c(p)`**, `A = V ⊕ 0`, `H = 0 ⊕ E`. -/
theorem pp_prop_4_25 : Prop_4_25 U (ppMap S N c) (parA V E) (parH V E) := by
  intro m lam hlam
  have hc : Continuous (fderiv ℝ (levelMap N m)) := (hN.cd m).continuous_fderiv (by simp)
  obtain ⟨r, hr, H⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := 0)) lam hlam
  refine ⟨r, hr, fun a ha _ haU η hη hηr haηU h hh => ?_⟩
  have ha2 : a.2 = 0 := par_snd_eq_zero_of_mem_A ha
  have hη1 : η.1 = 0 := par_fst_eq_zero_of_mem_H hη
  obtain ⟨b, k⟩ := h
  have hb : b = 0 := par_fst_eq_zero_of_mem_H hh
  subst hb
  rw [pp_levelDeriv_snd hN hU hf haU, pp_levelDeriv_snd hN hU hf haηU]
  have e1 : (a + η).1 = a.1 := by rw [Prod.fst_add, hη1, add_zero]
  have e2 : (a + η).2 = η.2 := by rw [Prod.snd_add, ha2, zero_add]
  rw [e1, e2, ha2, map_zero]
  unfold ppOp
  rw [_root_.add_apply, _root_.add_apply, add_sub_add_left_eq_sub,
    ← _root_.sub_apply]
  have hd := H (x := E.incl m η.2) (by
    rw [dist_zero_right]
    exact lt_of_le_of_lt (norm_snd_le ((parDom V E).incl m η)) hηr)
  rw [dist_eq_norm, norm_sub_rev] at hd
  exact ((fderiv ℝ (levelMap N m) 0 - fderiv ℝ (levelMap N m) (E.incl m η.2)).le_opNorm k).trans
    (mul_le_mul hd.le (norm_snd_le (((0 : V), k) : (parDom V E) m)) (norm_nonneg _) hlam.le)

include hN in
/-- **Bullet (2) of Proposition 4.23 for `f(p, x) = S_p x + N(x) + c(p)`**: for fixed `p`,
`x ↦ f(p, x)` is `C¹` on every level. -/
theorem pp_prop_4_23_2 (hc : ∀ p, c p ∈ F.smooth) :
    ∀ m : ℕ, ∃ r > 0, ∀ a : (parDom V E) m, (parDom V E).toBase m a ∈ parA V E →
      ‖(parDom V E).toBase m a‖ < r →
      ContDiffOn ℝ 1 (fun η : (parDom V E).levelSub (parH V E) m =>
        levelMap (ppMap S N c) m (a + η))
        {η | a + (η : (parDom V E) m) ∈ (parDom V E).lvlSet U m} := by
  intro m
  refine ⟨1, one_pos, fun a _ _ => ?_⟩
  obtain ⟨cm, hcm⟩ := F.mem_smooth_iff.1 (hc a.1) m
  have hin : ContDiff ℝ ∞ fun η : (parDom V E).levelSub (parH V E) m =>
      a.2 + (η : (parDom V E) m).2 :=
    contDiff_const.add ((ContinuousLinearMap.snd ℝ V (E m)).contDiff.comp
      ((parDom V E).levelSub (parH V E) m).subtypeL.contDiff)
  have hg : ContDiff ℝ ∞ fun η : (parDom V E).levelSub (parH V E) m =>
      S a.1 m (a.2 + (η : (parDom V E) m).2) + levelMap N m (a.2 + (η : (parDom V E) m).2) +
        cm :=
    (((S a.1 m).contDiff.comp hin).add ((hN.cd m).comp hin)).add contDiff_const
  have e : (fun η : (parDom V E).levelSub (parH V E) m =>
      levelMap (ppMap S N c) m (a + η)) = fun η : (parDom V E).levelSub (parH V E) m =>
      S a.1 m (a.2 + (η : (parDom V E) m).2) + levelMap N m (a.2 + (η : (parDom V E) m).2) +
        cm := funext fun η => by
    refine levelMap_eq_of_toBase_eq ?_
    rw [map_add, map_add, (S a.1).toBase_comm, hN.toBase, hcm, parDom_toBase]
    simp only [ppMap, Prod.fst_add, Prod.snd_add, par_fst_eq_zero_of_mem_H η.2, add_zero]
  rw [e]
  exact (hg.of_le (by simp)).contDiffOn

end Map

section Three

variable {S : V → ScOperator E F} {N : E 0 → F 0} {c : V → F 0} (hN : LacLvl N)
  {r : ℝ} {W : Set (E 0)} (hW : IsOpen W)
  (hf : IsScSmooth (ppDom V E r W) (ppMap S N c))

include hN hW hf in
/-- **Bullet (3) of Proposition 4.23 for `f(p, x) = S_p x + N(x) + c(p)`** on
`{‖p‖ < r} × W`, from the compactness property of the sequences `S_{p_j} + D N(y₀)` with
`p_j → p₀` and `y₀` a smooth point of `W`. -/
theorem pp_prop_4_23_3
    (hcpt : ∀ (m : ℕ) (a : ℕ → V) (a₀ : V) (y₀ : E m), (∀ j, ‖a j‖ < r) → ‖a₀‖ < r →
      Tendsto a atTop (𝓝 a₀) → E.toBase m y₀ ∈ W → E.toBase m y₀ ∈ E.smooth →
      P1NCFSeqCompact m fun j => ppOp S N m (a j) y₀) :
    ∀ (K : Submodule ℝ ((parDom V E) 0)), FiniteDimensional ℝ K → K ≤ parH V E →
      K ≤ (parDom V E).smooth →
      ∀ (m : ℕ) (p : ℕ → (parDom V E) (m + 1)) (p₀ : (parDom V E) m)
        (h : ℕ → (parDom V E) m) (y : ℕ → F m) (z : ℕ → F (m + 1)),
        (∀ j, (parDom V E).toBase (m + 1) (p j) ∈ parA V E ⊔ K ∧
          p j ∈ (parDom V E).lvlSet (ppDom V E r W) (m + 1)) →
        (parDom V E).toBase m p₀ ∈ ppDom V E r W →
        Tendsto (fun j => (parDom V E).incl m (p j)) atTop (𝓝 p₀) →
        (∀ j, h j ∈ (parDom V E).levelSub (parH V E) m) → (∃ M : ℝ, ∀ j, ‖h j‖ ≤ M) →
        (∀ j, levelDeriv (scDeriv (ppDom V E r W) (ppMap S N c)) m (p j) (h j) =
          y j + F.incl m (z j)) →
        Tendsto y atTop (𝓝 0) → (∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) →
        ∃ (h₀ : (parDom V E) m) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 h₀) := by
  refine pp_prop_4_23_3_of_seqCompact fun K hK hKH hKs m p p₀ hp hp₀ hpt => ?_
  have hU := isOpen_ppDom (V := V) (E := E) (r := r) hW
  have e : (fun j => (levelDeriv (scDeriv (ppDom V E r W) (ppMap S N c)) m (p j)).comp
      (ContinuousLinearMap.inr ℝ V (E m))) =
      fun j => ppOp S N m (p j).1 (E.incl m (p j).2) := funext fun j =>
    ContinuousLinearMap.ext fun k => pp_levelDeriv_snd hN hU hf (hp j).2 k
  rw [e]
  have hp₀' : ‖p₀.1‖ < r ∧ E.toBase m p₀.2 ∈ W := by
    rw [parDom_toBase] at hp₀; exact hp₀
  have hat : Tendsto (fun j => (p j).1) atTop (𝓝 p₀.1) := (continuous_fst.tendsto p₀).comp hpt
  have hxt : Tendsto (fun j => E.incl m (p j).2) atTop (𝓝 p₀.2) :=
    (continuous_snd.tendsto p₀).comp hpt
  -- the limit is a smooth point
  have hsm : E.toBase m p₀.2 ∈ E.smooth := by
    have := hK
    have hcl : IsClosed ((parA V E ⊔ K : Submodule ℝ ((parDom V E) 0)) :
        Set ((parDom V E) 0)) :=
      Submodule.closed_of_finiteDimensional (parA V E ⊔ K)
    have hlim : Tendsto (fun j => (parDom V E).toBase m ((parDom V E).incl m (p j))) atTop
        (𝓝 ((parDom V E).toBase m p₀)) :=
      (((parDom V E).toBase m).continuous.tendsto p₀).comp hpt
    have hmem : (parDom V E).toBase m p₀ ∈ parA V E ⊔ K :=
      hcl.mem_of_tendsto hlim (Eventually.of_forall fun j => (hp j).1)
    have hle : parA V E ⊔ K ≤ (parDom V E).smooth := sup_le (fun q hq => by
      have hq2 : q.2 = 0 := (Submodule.mem_bot ℝ).1 hq.2
      have : q = ((q.1, 0) : (parDom V E) 0) := Prod.ext rfl hq2
      rw [this]; exact par_mem_smooth_fst q.1) hKs
    have := par_snd_mem_smooth (hle hmem)
    rwa [parDom_toBase] at this
  have base := hcpt m (fun j => (p j).1) p₀.1 p₀.2
    (fun j => (mem_lvlSet_ppDom.1 (hp j).2).1) hp₀'.1 hat hp₀'.2 hsm
  refine p1ncp_seqCompact_of_sub_tendsto base ?_
  have hc : Continuous (fderiv ℝ (levelMap N m)) := (hN.cd m).continuous_fderiv (by simp)
  have h1 : Tendsto (fun j => fderiv ℝ (levelMap N m) (E.incl m (p j).2) -
      fderiv ℝ (levelMap N m) p₀.2) atTop (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 ((hc.tendsto p₀.2).comp hxt)
  refine h1.congr fun j => ?_
  unfold ppOp
  rw [add_sub_add_left_eq_sub]

end Three

/-! ## 3. What has to be shown -/

variable (V) in
/-- **What has to be shown for the filled section of a chart with gluing parameters in `V`**:
`f` on `V ⊕ E` is sc-smooth, Propositions 4.7, 4.23 and 4.25 hold with `A = V ⊕ 0`,
`H = 0 ⊕ E`, and the linearization at one smooth point has index `n`. -/
def PFCore (U : Set ((parDom V E) 0)) (f : (parDom V E) 0 → F 0) (n : ℤ) : Prop :=
  ∃ hgs : IsScSmooth U f, Prop_4_7 U f ∧ Prop_4_23 U f (parA V E) (parH V E) hgs ∧
    Prop_4_25 U f (parA V E) (parH V E) ∧
    ∃ (x : (parDom V E) 1) (hx : x ∈ (parDom V E).lvlSet U 1)
      (hs : x ∈ (parDom V E).smoothLvl 1), scIndex (derivOpAt hgs hx hs) = n

theorem pfCore_complex (U : Set ((linFamDom E) 0)) (f : (linFamDom E) 0 → F 0) (n : ℤ) :
    PFCore ℂ U f n ↔ P1NCFCore U f n := Iff.rfl

/-- **`PFCore` implies `P1NCProps`**: Proposition 4.8 follows from Propositions 4.7, 4.23
and 4.25 (with `B = V ⊕ pr₂(ker D f(0))`), and the index is constant on the smooth points. -/
theorem PFCore.props {U : Set ((parDom V E) 0)} {f : (parDom V E) 0 → F 0} {n : ℤ}
    (h : PFCore V U f n) (hUo : IsOpen U) (h0 : (0 : (parDom V E) 0) ∈ U) :
    P1NCProps U f (parA V E) (parH V E) n := by
  obtain ⟨hgs, h47, h423, h425, x₀, hx₀, hs₀, hn⟩ := h
  have h01 : (0 : (parDom V E) 1) ∈ (parDom V E).lvlSet U 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  obtain ⟨s⟩ := h423.1.1 0 h01 (parDom V E).zero_mem_smoothLvl_one
  have := s.finite_K
  have hKs : s.K ≤ (parDom V E).smooth :=
    ((parDom V E).proposition_1_1_7_iff s.K).1 s.splitE.1
  set K' : Submodule ℝ (E 0) := s.K.map (LinearMap.snd ℝ V (E 0)) with hK'
  have hK'f : FiniteDimensional ℝ K' := by rw [hK']; infer_instance
  have hK's : K' ≤ E.smooth := by
    rintro v ⟨p, hp, rfl⟩
    exact par_snd_mem_smooth (hKs hp)
  obtain ⟨X', hX'⟩ := E.proposition_1_1_7 K' hK's
  have hB : FiniteDimensional ℝ ((⊤ : Submodule ℝ V).prod K') := by
    refine FiniteDimensional.of_injective
      ({ toFun := fun p => (p.1.1, (⟨p.1.2, p.2.2⟩ : K')), map_add' := fun _ _ => rfl,
         map_smul' := fun _ _ => rfl } : (⊤ : Submodule ℝ V).prod K' →ₗ[ℝ] V × K')
      fun p q h => ?_
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => (x.2 : E 0)) h
    exact Subtype.ext (Prod.ext h1 h2)
  have h48 : Prop_4_8 U f :=
    memoir_proposition_4_8_of_4_23 hUo h0 h47 h423 h425 par_isScSplitting
      (B := (⊤ : Submodule ℝ V).prod K') (X := (⊥ : Submodule ℝ V).prod X')
      (IsScSplitting.prod (ScBanach.const V).isScSplitting_bot_top.symm hX')
      (Submodule.prod_mono le_rfl bot_le) (Submodule.prod_mono le_rfl le_top) (by
        intro p hp
        have hp' : derivOpAt hgs h01 (parDom V E).zero_mem_smoothLvl_one 0 p = 0 := by
          rw [derivOpAt_zero]; exact hp
        have hpK : p ∈ s.K := by rw [s.ker_eq]; exact hp'
        exact ⟨Submodule.mem_top, ⟨p, hpK, rfl⟩⟩)
  exact ⟨hgs, h47, h423, h425, h48, fun x hx hs =>
    ⟨h423.1.1 x hx hs, by rw [h423.1.2 x hx hs x₀ hx₀ hs₀, hn]⟩⟩

/-- `P1NCProps` implies `PFCore` when `0 ∈ U`. -/
theorem P1NCProps.toPFCore {U : Set ((parDom V E) 0)} {f : (parDom V E) 0 → F 0} {n : ℤ}
    (h : P1NCProps U f (parA V E) (parH V E) n) (h0 : (0 : (parDom V E) 0) ∈ U) :
    PFCore V U f n := by
  obtain ⟨hgs, h47, h423, h425, -, hidx⟩ := h
  have h01 : (0 : (parDom V E) 1) ∈ (parDom V E).lvlSet U 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  exact ⟨hgs, h47, h423, h425, 0, h01, (parDom V E).zero_mem_smoothLvl_one,
    (hidx 0 h01 _).2⟩

/-! ## 4. Patching -/

section Prop47

variable {Eb E₁ F₁ E₂ F₂ : ScBanach}
  {U : Set ((parDom V E) 0)} {f : (parDom V E) 0 → F 0}
  {U₁ : Set (E₁ 0)} {f₁ : E₁ 0 → F₁ 0}
  {U₂ : Set ((parDom V E₂) 0)} {f₂ : (parDom V E₂) 0 → F₂ 0}

/-- **The regularizing clause of Proposition 4.7 for a patched section on `V ⊕ E`, in an
ambient space**: as `GWMemoir.p1nct_regularizing_clause`, with the parameter in `V`. -/
theorem pp_regularizing_clause (h₁ : Prop_4_7 U₁ f₁) (h₂ : Prop_4_7 U₂ f₂)
    (ι : ScOperator E Eb)
    (hι : ∀ (m : ℕ) (x : E 0), ι 0 x ∈ range (Eb.toBase m) → x ∈ range (E.toBase m))
    (R₁ : ScOperator E E₁) (R₂ : ScOperator E E₂) (S₁ : ScOperator E₁ Eb)
    (S₂ : ScOperator E₂ Eb) (Q₁ : ScOperator F F₁) (Q₂ : ScOperator F F₂) (K₁ : ScPlus E F₁)
    (K₂ : ScPlus E F₂) {e₂ : E₂ 0} (he₂ : e₂ ∈ E₂.smooth) {c₁ : F₁ 0} (hc₁ : c₁ ∈ F₁.smooth)
    {c₂ : F₂ 0} (hc₂ : c₂ ∈ F₂.smooth)
    (hS : ∀ x : E 0, S₁ 0 (R₁ 0 x) + S₂ 0 (R₂ 0 x) = ι 0 x)
    (hU₁ : ∀ p ∈ U, R₁ 0 p.2 ∈ U₁)
    (hU₂ : ∀ p ∈ U, ((p.1, e₂ + R₂ 0 p.2) : (parDom V E₂) 0) ∈ U₂)
    (hI₁ : ∀ p ∈ U, f₁ (R₁ 0 p.2) = Q₁ 0 (f p) + K₁.toScOperator 0 p.2 + c₁)
    (hI₂ : ∀ p ∈ U, f₂ ((p.1, e₂ + R₂ 0 p.2) : (parDom V E₂) 0) =
      Q₂ 0 (f p) + K₂.toScOperator 0 p.2 + c₂)
    (m : ℕ) (x : (parDom V E) m) (hx : x ∈ (parDom V E).lvlSet U m)
    (hfx : f ((parDom V E).toBase m x) ∈ range (F.toBase (m + 1))) :
    (parDom V E).toBase m x ∈ range ((parDom V E).toBase (m + 1)) := by
  have hp : (parDom V E).toBase m x = ((x.1, E.toBase m x.2) : (parDom V E) 0) :=
    parDom_toBase m x
  have hxU : ((x.1, E.toBase m x.2) : (parDom V E) 0) ∈ U := by
    rw [← hp]; exact hx
  rw [hp] at hfx ⊢
  have hx2 : E.toBase m x.2 ∈ range (E.toBase m) := ⟨x.2, rfl⟩
  -- the first model
  have a₁ : f₁ (E₁.toBase m (R₁ m x.2)) ∈ range (F₁.toBase (m + 1)) := by
    rw [R₁.toBase_comm, hI₁ _ hxU]
    exact p1ncf_mem_add (p1ncf_mem_add (p1ncf_mem_op Q₁ hfx)
      (K₁.toScOperator_mem_range_toBase_succ hx2)) (p1ncf_mem_smooth hc₁ _)
  have b₁ : R₁ m x.2 ∈ E₁.lvlSet U₁ m := by
    rw [ScBanach.mem_lvlSet, R₁.toBase_comm]
    exact hU₁ _ hxU
  obtain ⟨y₁, hy₁⟩ := h₁.2 m (R₁ m x.2) b₁ a₁
  rw [R₁.toBase_comm] at hy₁
  -- the second model
  obtain ⟨em, hem⟩ := p1ncf_mem_smooth he₂ m
  set q : (parDom V E₂) m := (x.1, em + R₂ m x.2) with hq
  have hqb : (parDom V E₂).toBase m q =
      ((x.1, e₂ + R₂ 0 (E.toBase m x.2)) : (parDom V E₂) 0) := by
    rw [parDom_toBase, hq]
    simp only [map_add, hem, R₂.toBase_comm]
  have a₂ : f₂ ((parDom V E₂).toBase m q) ∈ range (F₂.toBase (m + 1)) := by
    rw [hqb, hI₂ _ hxU]
    exact p1ncf_mem_add (p1ncf_mem_add (p1ncf_mem_op Q₂ hfx)
      (K₂.toScOperator_mem_range_toBase_succ hx2)) (p1ncf_mem_smooth hc₂ _)
  have b₂ : q ∈ (parDom V E₂).lvlSet U₂ m := by
    rw [ScBanach.mem_lvlSet, hqb]
    exact hU₂ _ hxU
  obtain ⟨q', hq'⟩ := h₂.2 m q b₂ a₂
  rw [hqb, parDom_toBase] at hq'
  have hq2 : E₂.toBase (m + 1) q'.2 = e₂ + R₂ 0 (E.toBase m x.2) := congrArg Prod.snd hq'
  obtain ⟨e', he'⟩ := p1ncf_mem_smooth he₂ (m + 1)
  have hy₂ : E₂.toBase (m + 1) (q'.2 - e') = R₂ 0 (E.toBase m x.2) := by
    rw [map_sub, hq2, he', add_sub_cancel_left]
  obtain ⟨z, hz⟩ := hι (m + 1) (E.toBase m x.2)
    ⟨S₁ (m + 1) y₁ + S₂ (m + 1) (q'.2 - e'), by
      rw [map_add, S₁.toBase_comm, S₂.toBase_comm, hy₁, hy₂, hS]⟩
  refine ⟨((x.1, z) : (parDom V E) (m + 1)), ?_⟩
  rw [parDom_toBase, hz]

end Prop47

/-- A family with `ParFamCompactAt` at `p₀` has the compactness property along every sequence
of parameters `p_j → p₀` in the ball. -/
theorem pp_seqCompact_of_parFam {X Y : ScBanach} {T : V → ScOperator X Y} {r : ℝ} {p₀ : V}
    (hT : ParFamCompactAt T r p₀) {a : ℕ → V} (har : ∀ j, ‖a j‖ < r)
    (ha : Tendsto a atTop (𝓝 p₀)) (m : ℕ) : P1NCFSeqCompact m fun j => T (a j) m :=
  fun φ hφ g y z hg hL hy hz =>
    hT m (a ∘ φ) g y z (fun _ => har _) (ha.comp hφ.tendsto_atTop) hg hL hy hz

/-- The inclusion `x ↦ (0, x)` of `E` into `V ⊕ E`. -/
def ppInr (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (E : ScBanach) : ScOperator E (parDom V E) where
  lvl m := ContinuousLinearMap.inr ℝ V (E m)
  incl_comm _ _ := rfl

/-! ## 5. The models and the data -/

/-- **A nonlinear model**: `f` on `E₁` with `C^∞` level maps on an open `U`, Proposition 4.7,
and sc-Fredholm linearizations at the smooth points. -/
structure PModel (E₁ F₁ : ScBanach) where
  /-- the map -/
  f : E₁ 0 → F₁ 0
  /-- its domain -/
  U : Set (E₁ 0)
  hf : LacLvl f
  hU : IsOpen U
  h47 : Prop_4_7 U f
  h423 : ∀ (x : E₁ 1) (hx : x ∈ E₁.lvlSet U 1) (hs : x ∈ E₁.smoothLvl 1),
    IsScFredholm (derivOpAt (hf.isScSmooth hU) hx hs)

/-- **A linear family model over `V`**: sc-operators `T_p : E₂ → F₂`, sc-Fredholm for
`‖p‖ < r`, with `(p, η) ↦ T_p η` sc-smooth and the compactness property. -/
structure PFam (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (E₂ F₂ : ScBanach) (r : ℝ) where
  /-- the family -/
  T : V → ScOperator E₂ F₂
  hT : ∀ p : V, ‖p‖ < r → IsScFredholm (T p)
  hTs : IsScSmooth (parU V E₂ r) (parMap T)
  hTc : ParFamCompact T r

/-- **A section `f(p, x) = S_p x + N(x) + c(p)` on `{‖p‖ < r} × W ⊂ V ⊕ E` patched from two
models, with the transfers `S_i` into an ambient space `Ē`**: the fields of
`GWMemoir.P1NCTData` over `V`, the two models bundled as `M₁ : PModel E₁ F₁` and
`M₂ : PFam V E₂ F₂ r`. -/
structure PPatchData (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (E F Eb E₁ F₁ E₂ F₂ : ScBanach) where
  /-- the linear family -/
  S : V → ScOperator E F
  /-- the nonlinear part -/
  N : E 0 → F 0
  /-- the part of the parameter -/
  c : V → F 0
  /-- the radius of the parameter -/
  r : ℝ
  /-- the domain of the sections -/
  W : Set (E 0)
  /-- the first model -/
  M₁ : PModel E₁ F₁
  /-- the second model -/
  M₂ : PFam V E₂ F₂ r
  /-- the inclusion in the ambient space -/
  ι : ScOperator E Eb
  R₁ : ScOperator E E₁
  R₂ : ScOperator E E₂
  S₁ : ScOperator E₁ Eb
  S₂ : ScOperator E₂ Eb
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
  hc : ∀ p, c p ∈ F.smooth
  hf : IsScSmooth (ppDom V E r W) (ppMap S N c)
  he₂ : e₂ ∈ E₂.smooth
  hc₁ : c₁ ∈ F₁.smooth
  hc₂ : c₂ ∈ F₂.smooth
  hι : ∀ (m : ℕ) (x : E 0), ι 0 x ∈ range (Eb.toBase m) → x ∈ range (E.toBase m)
  hιe : ∀ m, IsClosedEmbedding (ι m)
  hS : ∀ x : E 0, S₁ 0 (R₁ 0 x) + S₂ 0 (R₂ 0 x) = ι 0 x
  hW₁ : ∀ x ∈ W, R₁ 0 x ∈ M₁.U
  hI₁ : ∀ p ∈ ppDom V E r W,
    M₁.f (R₁ 0 p.2) = Q₁ 0 (ppMap S N c p) + K₁.toScOperator 0 p.2 + c₁
  hI₂ : ∀ p ∈ ppDom V E r W,
    M₂.T p.1 0 (e₂ + R₂ 0 p.2) = Q₂ 0 (ppMap S N c p) + K₂.toScOperator 0 p.2 + c₂

namespace PPatchData

variable {Eb E₁ F₁ E₂ F₂ : ScBanach} (D : PPatchData V E F Eb E₁ F₁ E₂ F₂)

/-- The section of the data. -/
abbrev f : (parDom V E) 0 → F 0 := ppMap D.S D.N D.c

/-- The domain of the data. -/
abbrev U : Set ((parDom V E) 0) := ppDom V E D.r D.W

lemma isOpen_U : IsOpen D.U := isOpen_ppDom D.hW

lemma zero_mem_U : (0 : (parDom V E) 0) ∈ D.U :=
  ⟨by simpa [parU] using D.hr, D.hW0⟩

/-- **Proposition 4.7 for the patched section.** -/
theorem prop_4_7 : Prop_4_7 D.U D.f :=
  ⟨D.hf, pp_regularizing_clause (U₂ := parU V E₂ D.r) (f₂ := parMap D.M₂.T) D.M₁.h47
    (par_prop_4_7 D.M₂.hTs D.M₂.hT) D.ι D.hι D.R₁ D.R₂ D.S₁ D.S₂ D.Q₁ D.Q₂ D.K₁ D.K₂ D.he₂
    D.hc₁ D.hc₂ D.hS (fun _ hp => D.hW₁ _ hp.2) (fun _ hp => hp.1) D.hI₁ D.hI₂⟩

/-- **Proposition 4.25 for the patched section.** -/
theorem prop_4_25 : Prop_4_25 D.U D.f (parA V E) (parH V E) :=
  pp_prop_4_25 D.hN D.isOpen_U D.hf

/-- `S₁ R₁ + S₂ R₂ = ι` on every level. -/
lemma hS_lvl (m : ℕ) (x : E m) : D.S₁ m (D.R₁ m x) + D.S₂ m (D.R₂ m x) = D.ι m x := by
  apply Eb.toBase_injective m
  rw [map_add, D.S₁.toBase_comm, D.R₁.toBase_comm, D.S₂.toBase_comm, D.R₂.toBase_comm, D.hS,
    D.ι.toBase_comm]

/-- **The first identity for the level operators**:
`D f₁(R₁ y₀) R₁ = Q₁ (S_p + D N(y₀)) + K₁`. -/
theorem opI₁ (m : ℕ) {a : V} (ha : ‖a‖ < D.r) {y₀ : E m} (hy : E.toBase m y₀ ∈ D.W)
    (h : E m) :
    fderiv ℝ (levelMap D.M₁.f m) (D.R₁ m y₀) (D.R₁ m h) =
      D.Q₁ m (ppOp D.S D.N m a y₀ h) + F₁.incl m (D.K₁ m h) := by
  obtain ⟨cm, hcm⟩ := F.mem_smooth_iff.1 (D.hc a) m
  obtain ⟨c1, hc1⟩ := F₁.mem_smooth_iff.1 D.hc₁ m
  set G₁ : E m → F₁ m := fun y => levelMap D.M₁.f m (D.R₁ m y) with hG₁
  set G₂ : E m → F₁ m := fun y =>
    D.Q₁ m (D.S a m y + levelMap D.N m y + cm) + F₁.incl m (D.K₁ m y) + c1 with hG₂
  have hev : G₁ =ᶠ[𝓝 y₀] G₂ := by
    filter_upwards [(E.isOpen_lvlSet D.hW m).mem_nhds hy] with y hyW
    apply F₁.toBase_injective m
    have hI := D.hI₁ ((a, E.toBase m y) : (parDom V E) 0) ⟨ha, hyW⟩
    have hK : F₁.toBase m (F₁.incl m (D.K₁ m y)) = D.K₁.toScOperator 0 (E.toBase m y) :=
      D.K₁.toScOperator.toBase_comm m y
    simp only [ppMap, map_add] at hI
    rw [hG₁, hG₂]
    simp only [map_add, D.M₁.hf.toBase, D.R₁.toBase_comm, D.Q₁.toBase_comm,
      (D.S a).toBase_comm, D.hN.toBase, hcm, hK, hc1]
    exact hI
  have hNd : HasFDerivAt (levelMap D.N m) (fderiv ℝ (levelMap D.N m) y₀) y₀ :=
    (((D.hN.cd m).differentiable (by simp)) y₀).hasFDerivAt
  have h1 : HasFDerivAt G₁ ((fderiv ℝ (levelMap D.M₁.f m) (D.R₁ m y₀)).comp (D.R₁ m)) y₀ :=
    (((D.M₁.hf.cd m).differentiable (by simp)) (D.R₁ m y₀)).hasFDerivAt.comp y₀
      (D.R₁ m).hasFDerivAt
  have h2 : HasFDerivAt G₂ ((D.Q₁ m).comp (D.S a m + fderiv ℝ (levelMap D.N m) y₀) +
      (F₁.incl m).comp (D.K₁ m)) y₀ :=
    (((D.Q₁ m).hasFDerivAt.comp y₀ (((D.S a m).hasFDerivAt.add hNd).add_const cm)).add
      ((F₁.incl m).hasFDerivAt.comp y₀ (D.K₁ m).hasFDerivAt)).add_const c1
  have := h1.unique (h2.congr_of_eventuallyEq hev)
  exact congrArg (fun L : E m →L[ℝ] F₁ m => L h) this

/-- **The second identity for the level operators**: `T_p R₂ = Q₂ (S_p + D N(y₀)) + K₂`. -/
theorem opI₂ (m : ℕ) {a : V} (ha : ‖a‖ < D.r) {y₀ : E m} (hy : E.toBase m y₀ ∈ D.W)
    (h : E m) :
    D.M₂.T a m (D.R₂ m h) = D.Q₂ m (ppOp D.S D.N m a y₀ h) + F₂.incl m (D.K₂ m h) := by
  obtain ⟨cm, hcm⟩ := F.mem_smooth_iff.1 (D.hc a) m
  obtain ⟨c2, hc2⟩ := F₂.mem_smooth_iff.1 D.hc₂ m
  obtain ⟨em, hem⟩ := E₂.mem_smooth_iff.1 D.he₂ m
  set G₁ : E m → F₂ m := fun y => D.M₂.T a m (em + D.R₂ m y) with hG₁
  set G₂ : E m → F₂ m := fun y =>
    D.Q₂ m (D.S a m y + levelMap D.N m y + cm) + F₂.incl m (D.K₂ m y) + c2 with hG₂
  have hev : G₁ =ᶠ[𝓝 y₀] G₂ := by
    filter_upwards [(E.isOpen_lvlSet D.hW m).mem_nhds hy] with y hyW
    apply F₂.toBase_injective m
    have hI := D.hI₂ ((a, E.toBase m y) : (parDom V E) 0) ⟨ha, hyW⟩
    have hK : F₂.toBase m (F₂.incl m (D.K₂ m y)) = D.K₂.toScOperator 0 (E.toBase m y) :=
      D.K₂.toScOperator.toBase_comm m y
    simp only [ppMap, map_add] at hI
    rw [hG₁, hG₂]
    simp only [map_add, (D.M₂.T a).toBase_comm, hem, D.R₂.toBase_comm, D.Q₂.toBase_comm,
      (D.S a).toBase_comm, D.hN.toBase, hcm, hK, hc2]
    exact hI
  have hNd : HasFDerivAt (levelMap D.N m) (fderiv ℝ (levelMap D.N m) y₀) y₀ :=
    (((D.hN.cd m).differentiable (by simp)) y₀).hasFDerivAt
  have h1 : HasFDerivAt G₁ ((D.M₂.T a m).comp (D.R₂ m)) y₀ :=
    (D.M₂.T a m).hasFDerivAt.comp y₀ ((D.R₂ m).hasFDerivAt.const_add em)
  have h2 : HasFDerivAt G₂ ((D.Q₂ m).comp (D.S a m + fderiv ℝ (levelMap D.N m) y₀) +
      (F₂.incl m).comp (D.K₂ m)) y₀ :=
    (((D.Q₂ m).hasFDerivAt.comp y₀ (((D.S a m).hasFDerivAt.add hNd).add_const cm)).add
      ((F₂.incl m).hasFDerivAt.comp y₀ (D.K₂ m).hasFDerivAt)).add_const c2
  have := h1.unique (h2.congr_of_eventuallyEq hev)
  exact congrArg (fun L : E m →L[ℝ] F₂ m => L h) this

/-- The linearization of the first model at `R₁ y₀`, for a smooth point `y₀` of `W`. -/
lemma exists_model_op {y : E 0} (hy : y ∈ D.W) (hys : y ∈ E.smooth) :
    ∃ L : ScOperator E₁ F₁, IsScFredholm L ∧ ∀ (m : ℕ) (z : E₁ m), E₁.toBase m z = D.R₁ 0 y →
      fderiv ℝ (levelMap D.M₁.f m) z = L m := by
  have hsm : D.R₁ 0 y ∈ E₁.smooth := D.R₁.map_smooth hys
  set x₁ : E₁ 1 := lacLift hsm 1 with hx₁d
  have hb : E₁.toBase 1 x₁ = D.R₁ 0 y := toBase_lacLift hsm 1
  have hx₁ : x₁ ∈ E₁.lvlSet D.M₁.U 1 := by
    rw [ScBanach.mem_lvlSet, hb]; exact D.hW₁ y hy
  have hs₁ : x₁ ∈ E₁.smoothLvl 1 := by
    change E₁.toBase 1 x₁ ∈ E₁.smooth
    rw [hb]; exact hsm
  exact ⟨derivOpAt (D.M₁.hf.isScSmooth D.M₁.hU) hx₁ hs₁, D.M₁.h423 x₁ hx₁ hs₁, fun m z hz =>
    D.M₁.hf.fderiv_levelMap D.M₁.hU (D.M₁.hf.isScSmooth D.M₁.hU) hx₁ hs₁ m (hz.trans hb.symm)⟩

/-- **The compactness property of the sequences `S_{p_j} + D N(y₀)`**, `p_j → p₀`, `y₀` a
smooth point of `W`. -/
theorem seqCompact (m : ℕ) (a : ℕ → V) (a₀ : V) (y₀ : E m) (har : ∀ j, ‖a j‖ < D.r)
    (ha₀ : ‖a₀‖ < D.r) (hat : Tendsto a atTop (𝓝 a₀)) (hy : E.toBase m y₀ ∈ D.W)
    (hys : E.toBase m y₀ ∈ E.smooth) :
    P1NCFSeqCompact m fun j => ppOp D.S D.N m (a j) y₀ := by
  obtain ⟨L, hL, hLe⟩ := D.exists_model_op hy hys
  have h₁ : P1NCFSeqCompact m fun _ : ℕ => fderiv ℝ (levelMap D.M₁.f m) (D.R₁ m y₀) := by
    rw [hLe m (D.R₁ m y₀) (D.R₁.toBase_comm m y₀)]
    exact p1ncf_seqCompact_of_tendsto hL tendsto_const_nhds
  have h₂ : P1NCFSeqCompact m fun j => D.M₂.T (a j) m :=
    pp_seqCompact_of_parFam (D.M₂.hTc a₀ ha₀) har hat m
  exact p1nct_seqCompact_patch h₁ h₂ D.ι (D.hιe m) D.R₁ D.R₂ D.S₁ D.S₂ D.Q₁ D.Q₂ D.K₁ D.K₂
    (D.hS_lvl m) (fun j x => D.opI₁ m (har j) hy x) (fun j x => D.opI₂ m (har j) hy x)

/-- **The linearization at a smooth point is sc-Fredholm of index `d + dim V`**, when the
operators `S_p + D N(x)` on level `0` are Fredholm of index `d` at the smooth points. -/
theorem derivOpAt_fredholm {d : ℤ}
    (HF : ∀ p : V, ‖p‖ < D.r → ∀ x ∈ D.W, x ∈ E.smooth →
      (ppOp D.S D.N 0 p x).IsFredholm ∧ fredholmIndex (ppOp D.S D.N 0 p x) = d)
    {x : (parDom V E) 1} (hx : x ∈ (parDom V E).lvlSet D.U 1)
    (hs : x ∈ (parDom V E).smoothLvl 1) :
    IsScFredholm (derivOpAt D.hf hx hs) ∧
      scIndex (derivOpAt D.hf hx hs) = d + finrank ℝ V := by
  obtain ⟨hxr, hxW⟩ := mem_lvlSet_ppDom.1 hx
  have hxs : E.toBase 1 x.2 ∈ E.smooth := by
    have := par_snd_mem_smooth (E := E) hs
    rwa [parDom_toBase] at this
  set L := derivOpAt D.hf hx hs with hL
  set P := ppOp D.S D.N 0 x.1 (E.toBase 1 x.2) with hP
  set cc : V →L[ℝ] F 0 := (L 0).comp (ContinuousLinearMap.inl ℝ V (E 0)) with hcc
  have hsnd : ∀ h : E 0, L 0 ((0 : V), h) = P h := fun h => by
    rw [hL, derivOpAt_zero, pp_scDeriv_snd D.hN D.isOpen_U D.hf hx, hP, ppOp,
      funext (levelMap_zero D.N)]
    rfl
  have hL0 : L 0 = P.comp (ContinuousLinearMap.snd ℝ V (E 0)) +
      cc.comp (ContinuousLinearMap.fst ℝ V (E 0)) := by
    refine ContinuousLinearMap.ext fun p => ?_
    have e : p = ((0 : V), p.2) + (p.1, 0) := by ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, hsnd]
    simp [hcc]
  have hcomp : IsCompactOperator (cc.comp (ContinuousLinearMap.fst ℝ V (E 0))) :=
    (isCompactOperator_of_finiteDimensional_range cc).comp_clm _
  obtain ⟨hF, hFi⟩ := HF x.1 hxr _ hxW hxs
  have hF0 : (L 0).IsFredholm := by
    rw [hL0]; exact isFredholm_add_isCompactOperator (par_isFredholm_comp_snd _ hF) hcomp
  have hsm : ∀ b, cc b ∈ F.smooth := fun b => L.map_smooth (par_mem_smooth_fst b)
  -- the restriction to `0 ⊕ E` is regularizing
  set T := L.comp (ppInr V E) with hT
  have hT0 : ∀ h : E 0, T 0 h = P h := fun h => hsnd h
  obtain ⟨L₁, hL₁, hL₁e⟩ := D.exists_model_op hxW hxs
  have hreg : T.IsRegularizing :=
    p1nct_regularizing_patch hL₁.isRegularizing (D.M₂.hT x.1 hxr).isRegularizing D.ι D.hι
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
    exact ⟨((e.1, y) : (parDom V E) m), by rw [parDom_toBase, hy]⟩
  · rw [scIndex_eq_fredholmIndex, hL0,
      fredholmIndex_add_isCompactOperator (par_isFredholm_comp_snd _ hF) hcomp,
      par_fredholmIndex_comp_snd _ hF, hFi]
    ring

/-- **Proposition 4.23 for the patched section**, when the operators `S_p + D N(x)` on level `0`
are Fredholm of index `d` at the smooth points. -/
theorem prop_4_23 {d : ℤ}
    (HF : ∀ p : V, ‖p‖ < D.r → ∀ x ∈ D.W, x ∈ E.smooth →
      (ppOp D.S D.N 0 p x).IsFredholm ∧ fredholmIndex (ppOp D.S D.N 0 p x) = d) :
    Prop_4_23 D.U D.f (parA V E) (parH V E) D.hf :=
  ⟨⟨fun x hx hs => (D.derivOpAt_fredholm HF hx hs).1, fun x hx hs x' hx' hs' => by
      rw [(D.derivOpAt_fredholm HF hx hs).2, (D.derivOpAt_fredholm HF hx' hs').2]⟩,
    pp_prop_4_23_2 D.hN D.hc, pp_prop_4_23_3 D.hN D.hW D.hf D.seqCompact⟩

/-- **`PFCore` for the patched section**, with the index `d + dim V`. -/
theorem core {d : ℤ}
    (HF : ∀ p : V, ‖p‖ < D.r → ∀ x ∈ D.W, x ∈ E.smooth →
      (ppOp D.S D.N 0 p x).IsFredholm ∧ fredholmIndex (ppOp D.S D.N 0 p x) = d) :
    PFCore V D.U D.f (d + finrank ℝ V) := by
  have h01 : (0 : (parDom V E) 1) ∈ (parDom V E).lvlSet D.U 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact D.zero_mem_U
  exact ⟨D.hf, D.prop_4_7, D.prop_4_23 HF, D.prop_4_25, 0, h01,
    (parDom V E).zero_mem_smoothLvl_one,
    (D.derivOpAt_fredholm HF h01 (parDom V E).zero_mem_smoothLvl_one).2⟩

/-- **The patching data on a smaller domain** `{‖p‖ < r} × W'`, `W' ⊆ W` open, `0 ∈ W'`. -/
def restrict {W' : Set (E 0)} (hW' : IsOpen W') (hW'0 : (0 : E 0) ∈ W') (hsub : W' ⊆ D.W) :
    PPatchData V E F Eb E₁ F₁ E₂ F₂ :=
  { D with
    W := W'
    hW := hW'
    hW0 := hW'0
    hf := D.hf.of_subset
      ((isScDomain_parU (V := V) (E := E) (r := D.r)).inter_isOpen
        (hW'.preimage continuous_snd))
      (show ppDom V E D.r W' ⊆ ppDom V E D.r D.W from fun _ hp => ⟨hp.1, hsub hp.2⟩)
    hW₁ := fun x hx => D.hW₁ x (hsub hx)
    hI₁ := fun p hp => D.hI₁ p ⟨hp.1, hsub hp.2⟩
    hI₂ := fun p hp => D.hI₂ p ⟨hp.1, hsub hp.2⟩ }

/-- **`PFCore` on a smaller domain**, when the operators `S_p + D N(x)` on level `0` are
Fredholm of index `d` at the smooth points of `W'`. -/
theorem core_restrict {W' : Set (E 0)} (hW' : IsOpen W') (hW'0 : (0 : E 0) ∈ W')
    (hsub : W' ⊆ D.W) {d : ℤ}
    (HF : ∀ p : V, ‖p‖ < D.r → ∀ x ∈ W', x ∈ E.smooth →
      (ppOp D.S D.N 0 p x).IsFredholm ∧ fredholmIndex (ppOp D.S D.N 0 p x) = d) :
    PFCore V (ppDom V E D.r W') D.f (d + finrank ℝ V) :=
  (D.restrict hW' hW'0 hsub).core HF

end PPatchData

/-- **The data of `GWMemoir.P1NCTData` are data over `V = ℂ`**, with the same section and
domain. -/
def P1NCTData.toPP {Eb E₁ F₁ E₂ F₂ : ScBanach} (D : P1NCTData E F Eb E₁ F₁ E₂ F₂) :
    PPatchData ℂ E F Eb E₁ F₁ E₂ F₂ where
  S := D.S
  N := D.N
  c := D.c
  r := D.r
  W := D.W
  M₁ := ⟨D.f₁, D.U₁, D.hf₁, D.hU₁, D.h47₁, D.h423₁⟩
  M₂ := ⟨D.T, D.hT, D.hTs, D.hTc⟩
  ι := D.ι
  R₁ := D.R₁
  R₂ := D.R₂
  S₁ := D.S₁
  S₂ := D.S₂
  Q₁ := D.Q₁
  Q₂ := D.Q₂
  K₁ := D.K₁
  K₂ := D.K₂
  e₂ := D.e₂
  c₁ := D.c₁
  c₂ := D.c₂
  hr := D.hr
  hW := D.hW
  hW0 := D.hW0
  hN := D.hN
  hc := D.hc
  hf := D.hf
  he₂ := D.he₂
  hc₁ := D.hc₁
  hc₂ := D.hc₂
  hι := D.hι
  hιe := D.hιe
  hS := D.hS
  hW₁ := D.hW₁
  hI₁ := D.hI₁
  hI₂ := D.hI₂

theorem P1NCTData.toPP_f {Eb E₁ F₁ E₂ F₂ : ScBanach} (D : P1NCTData E F Eb E₁ F₁ E₂ F₂) :
    D.toPP.f = D.f := rfl

theorem P1NCTData.toPP_U {Eb E₁ F₁ E₂ F₂ : ScBanach} (D : P1NCTData E F Eb E₁ F₁ E₂ F₂) :
    D.toPP.U = D.U := rfl

end GWMemoir
