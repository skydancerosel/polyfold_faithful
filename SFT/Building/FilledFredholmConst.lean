import SFT.Building.FilledFredholmRestrict
import SFT.Fredholm.ContractionPatching
import Polyfold.Chapter6.SmoothFiniteDimRanges

/-!
# Summands which depend only on the parameters of finite dimension

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.7 and 3.1.11.

A summand `p(c)` with values in the smooth points, where `c` are the variables of finite dimension, does not change the estimates of a basic germ: only the finite rank operator on `c` changes.

* `IsConstFamily.addConst`, `exists_constDeriv`.
* **`IsConstFamily.isConjugateToBasicGerm_of_subspace_add`**: `isConjugateToBasicGerm_of_subspace` for `f = g + p`, if the estimates hold for `g`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped ContDiff
open Polyfold

noncomputable section

namespace SFT.Fredholm

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {Ct : Set G} {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- A finite rank operator on `c` may be added to a family as in `IsConstFamily`. -/
theorem IsConstFamily.addConst {E F : ScBanach} (hCt : IsPartialQuadrant (ScBanach.const G) Ct) {T : G → ScOperator E F} {S : G → ScOperator ((ScBanach.const K).prod E) F} (hS : IsConstFamily Ct T S)
    (k' : ScOperator (ScBanach.const K) F) : IsConstFamily Ct T fun b => (S b).add (k'.comp (fstSc K E)) := by
  obtain ⟨O, hO, hO0, hs, hc⟩ := hS
  refine ⟨O, hO, hO0, ?_, fun q hq => ?_⟩
  · have hd := (isRelOpenInQuadrant_param hCt hO ((ScBanach.const K).prod E)).isScDomain
    let a : ScOperator (ScBanach.paramProd G ((ScBanach.const K).prod E)) (ScBanach.const K) := ⟨fun m => (ContinuousLinearMap.fst ℝ K (E m)).comp (ContinuousLinearMap.snd ℝ G (K × E m)), fun _ _ => rfl⟩
    exact hs.add hd ((k'.comp a).isScSmooth hd)
  · obtain ⟨Z, k, h⟩ := hc q hq
    refine ⟨Z, fun b => (k b).add k', fun m c => (h.cont m c).add tendsto_const_nhds, fun m c x => ?_, fun m => ?_⟩
    · change S q m (c, x) + k' m c = T q m x + Z.toScOperator m x + (k q m c + k' m c)
      rw [h.self, add_assoc]
    · obtain ⟨r, hr, h1⟩ := h.small m
      refine ⟨r, hr, h1.mono fun b hb c x => ?_⟩
      have e : (S b m (c, x) + k' m c) - (T b m x + Z.toScOperator m x + (k b m c + k' m c)) = S b m (c, x) - (T b m x + Z.toScOperator m x + k b m c) := by abel
      change ‖(S b m (c, x) + k' m c) - (T b m x + Z.toScOperator m x + (k b m c + k' m c))‖ ≤ _
      rw [e]; exact hb c x

/-- The derivatives at `0` on all levels of an sc-smooth map on a space of finite dimension form an sc-operator. -/
theorem exists_constDeriv {F : ScBanach} {p : K → F 0} (hp : IsScSmooth (E := ScBanach.const K) (F := F) univ p) :
    ∃ k' : ScOperator (ScBanach.const K) F, ∀ m, HasStrictFDerivAt (fun c : K => levelMap (E := ScBanach.const K) (F := F) p m c) (k' m) 0 := by
  have h1 : ∀ m, HasStrictFDerivAt (fun c : K => levelMap (E := ScBanach.const K) (F := F) p m c) (fderiv ℝ (fun c : K => levelMap (E := ScBanach.const K) (F := F) p m c) 0) 0 := fun m => by
    have h2 : ContDiffOn ℝ ∞ (fun c : K => levelMap (E := ScBanach.const K) (F := F) p m c) univ := (IsScSmooth.contDiffOn_levelMap_const (isScDomain_univ _) hp m).mono fun _ _ => mem_univ _
    exact (contDiffOn_univ.1 h2).contDiffAt.hasStrictFDerivAt (by simp)
  have h3 : ∀ m c, F.incl m (levelMap (E := ScBanach.const K) (F := F) p (m + 1) c) = levelMap (E := ScBanach.const K) (F := F) p m c := fun m c => by
    refine F.toBase_injective m ?_
    have h4 : ∀ m, F.toBase m (levelMap (E := ScBanach.const K) (F := F) p m c) = p c := fun m => ((hp 1).isSc0.toBase_levelMap (m := m) (x := (c : (ScBanach.const K) m)) (mem_univ _)).trans (congrArg p (ScBanach.const_toBase K m c))
    rw [← ScScale.toBase_succ]
    exact (h4 (m + 1)).trans (h4 m).symm
  refine ⟨⟨fun m => fderiv ℝ (fun c : K => levelMap (E := ScBanach.const K) (F := F) p m c) 0, fun m x => ?_⟩, h1⟩
  have h4 := (F.incl m).hasFDerivAt.comp (0 : K) (h1 (m + 1)).hasFDerivAt
  have h5 := h4.unique ((h1 m).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun c => h3 m c))
  exact congrArg (fun L : K →L[ℝ] F m => L x) h5

/-- **A summand `p(c)`, with values in the smooth points**, may be added in `IsConstFamily.isConjugateToBasicGerm_of_subspace`: the estimates hold for `g`, and `f` is `g_b(c, x) + p(c)` near `0`. -/
theorem IsConstFamily.isConjugateToBasicGerm_of_subspace_add {E E' F : ScBanach} (hCt : IsPartialQuadrant (ScBanach.const G) Ct)
    (h0 : (0 : G) ∈ Ct) {T : G → ScOperator E F} {O : Set G} (hO : IsOpen O) (hO0 : (0 : G) ∈ O) (H : HasParametrices (fun b : ↥Ct => T b) {b | b.1 ∈ O}) {S : G → ScOperator ((ScBanach.const K).prod E) F}
    (hS : IsConstFamily Ct T S) {p : K → F 0} (hp : IsScSmooth (E := ScBanach.const K) (F := F) univ p) (i : ScOperator E' ((ScBanach.const K).prod E)) (r : ScOperator ((ScBanach.const K).prod E) E') (hri : ∀ m x, r m (i m x) = x)
    (Z : ∀ m, ((ScBanach.const K).prod E) m →L[ℝ] ((ScBanach.const K).prod E) (m + 1)) (hZ : ∀ m x, ((ScBanach.const K).prod E).incl m (Z m x) = x - i m (r m x))
    {U : Set ((ScBanach.paramProd G E') 0)} (hU : IsRelOpenInQuadrant (ScBanach.paramProd G E') (Ct ×ˢ univ) U) (h0U : (0 : (ScBanach.paramProd G E') 0) ∈ U)
    {f : (ScBanach.paramProd G E') 0 → F 0} (hf : IsScSmooth U f) (g : ∀ m, ↥Ct → ((ScBanach.const K).prod E) m → F m) (hg : ∀ m, Contracts (g m) (fun b => S b m) ⟨0, h0⟩)
    (hfg : ∀ m, ∃ ε > 0, ∀ᶠ b in 𝓝 (⟨0, h0⟩ : ↥Ct), ∀ x : E' m, ‖x‖ < ε → levelMap (E := ScBanach.paramProd G E') (F := F) f m (b.1, x) = g m b (i m x) + levelMap (E := ScBanach.const K) (F := F) p m (i m x).1) :
    ∃ V : Set ((ScBanach.paramProd G E') 0), IsOpen V ∧ (0 : (ScBanach.paramProd G E') 0) ∈ V ∧ IsConjugateToBasicGerm (U ∩ V) fun u => f u - f 0 := by
  obtain ⟨k', hk'⟩ := exists_constDeriv hp
  refine ((hS.addConst hCt k').isConjugateToBasicGerm_of_subspace hCt h0 hO hO0 H i r hri Z hZ hU h0U hf (fun m b x => g m b x + levelMap (E := ScBanach.const K) (F := F) p m x.1) (fun m => ?_) hfg).2
  have h1 : HasStrictFDerivAt (fun x : K × E m => levelMap (E := ScBanach.const K) (F := F) p m x.1) ((k' m).comp (ContinuousLinearMap.fst ℝ K (E m))) 0 :=
    HasStrictFDerivAt.comp (g := fun c : K => levelMap (E := ScBanach.const K) (F := F) p m c) (0 : K × E m) (hk' m) (ContinuousLinearMap.fst ℝ K (E m)).hasStrictFDerivAt
  exact (hg m).add (contracts_const_iff.2 h1)

end SFT.Fredholm
