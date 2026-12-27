import SFT.Fredholm.BasicGerm
import SFT.Fredholm.UniformDerivative

/-!
# The conjugation to a basic germ on a subspace of finite codimension

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

In the chart of the space of maps near a building the sections satisfy finitely many linear conditions: the source is a subspace `E'` of finite codimension of the space `K ⊕ E` of all constants and sections.
The estimates are made on all of `K ⊕ E`, for the map `f(r(x))` with a projection `r : K ⊕ E → E'`. This map is constant along `ker r`, a space of finite dimension; its linearization has `ker r` in the kernel.
The extra kernel is not divided out afterwards. Instead the family of the linearized operators is restricted to `E'`: if `i : E' → K ⊕ E` is the inclusion and `1 - i r` raises the level
(it has a range of finite dimension in the smooth points), parametrices `G` of `S_b` give the parametrices `r G` of `S_b i`, and the estimate restricts to `E'`.

* `HasParametrices.restrict`: the parametrices of `S_b i`.
* `HasParametrices.hasSmoothInverses'`: smooth inverses for an sc-smooth family with parametrices, without constants.
* **`IsConstFamily.isConjugateToBasicGerm_of_subspace`**: a map `f` on `G ⊕ E'` which on every level is `g_b ∘ i` near `0`, where `g` has the estimate for the family `S`, is conjugate to a basic germ up to
  the constant `f(0)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Topology Filter Set Function Metric Polyfold
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Fredholm

variable {P : Type*} [TopologicalSpace P]

/-- **Parametrices on a subspace.** `r i = 1` and `1 - i r = incl ∘ Z`. -/
theorem HasParametrices.restrict {E E' F : ScBanach} {T : P → ScOperator E F} {V : Set P} (H : HasParametrices T V) (i : ScOperator E' E) (r : ScOperator E E') (hri : ∀ m x, r m (i m x) = x)
    (Z : ∀ m, E m →L[ℝ] E (m + 1)) (hZ : ∀ m x, E.incl m (Z m x) = x - i m (r m x)) : HasParametrices (fun p => (T p).comp i) V where
  left := fun q hq m => by
    obtain ⟨L⟩ := H.left q hq m
    refine ⟨⟨max (‖r m‖ * |L.C|) (max (‖r (m + 1)‖ * |L.C|) (‖r (m + 1)‖ * (|L.C| * ‖i m‖))), fun p => (r m).comp (L.G p), fun p => (r (m + 1)).comp (L.G' p), fun p => (r (m + 1)).comp ((L.K p).comp (i m)),
      fun p => (r m).comp ((L.S p).comp (i m)), ?_, ?_, ?_, ?_, ?_⟩⟩
    · filter_upwards [L.bound] with p ⟨h1, h2, h3⟩
      have a1 := h1.trans (le_abs_self L.C)
      have a2 := h2.trans (le_abs_self L.C)
      have a3 := h3.trans (le_abs_self L.C)
      refine ⟨((ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)).trans (le_max_left _ _), ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)).trans ((le_max_left _ _).trans (le_max_right _ _)),
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)) (norm_nonneg _))).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    · filter_upwards [L.incl_G] with p hp y
      change E'.incl m (r (m + 1) (L.G' p y)) = r m (L.G p (F.incl m y))
      rw [r.incl_comm, hp]
    · filter_upwards [L.left_inv] with p hp x
      change r m (L.G p (T p m (i m x))) = x + r m (L.S p (i m x)) + E'.incl m (r (m + 1) (L.K p (i m x)))
      rw [hp, map_add, map_add, hri, r.incl_comm]
    · refine squeeze_zero (fun _ => norm_nonneg _) (g := fun p => ‖r m‖ * (‖L.S p‖ * ‖i m‖)) (fun p => ?_) (by simpa using (L.small.mul_const ‖i m‖).const_mul ‖r m‖)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    · rw [L.small_self, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  right := fun q hq m => by
    obtain ⟨R⟩ := H.right q hq m
    obtain ⟨B, hB, hT⟩ := StrongAt.exists_bound (show StrongAt (fun p => T p (m + 1)) q from fun z => H.strongly q hq (m + 1) z)
    refine ⟨⟨max (‖r m‖ * |R.C|) (|R.C| + B * (‖Z m‖ * |R.C|)), fun p => (r m).comp (R.G p), fun p => R.K p - (T p (m + 1)).comp ((Z m).comp (R.G p)), R.S, ?_, ?_, R.small, R.small_self⟩⟩
    · filter_upwards [R.bound, hT] with p ⟨h1, h2⟩ h3
      have a1 := h1.trans (le_abs_self R.C)
      have a2 := h2.trans (le_abs_self R.C)
      refine ⟨((ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)).trans (le_max_left _ _), ((norm_sub_le _ _).trans (add_le_add a2 ?_)).trans (le_max_right _ _)⟩
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h3 ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)) (norm_nonneg _) hB.le)
    · filter_upwards [R.right_inv] with p hp y
      change T p m (i m (r m (R.G p y))) = y + R.S p y + F.incl m (R.K p y - T p (m + 1) (Z m (R.G p y)))
      have e : i m (r m (R.G p y)) = R.G p y - E.incl m (Z m (R.G p y)) := by rw [hZ, sub_sub_cancel]
      rw [e, map_sub, hp, map_sub, (T p).incl_comm]; abel
  strongly := fun q hq m => strongly_comp_const (H.strongly q hq m) (i m)

section Family

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {Ct : Set G}

/-- **Smooth inverses for an sc-smooth family with parametrices** at every parameter near `0`. -/
theorem HasParametrices.hasSmoothInverses' {E F : ScBanach} (hCt : IsPartialQuadrant (ScBanach.const G) Ct) (h0 : (0 : G) ∈ Ct) {S : G → ScOperator E F} {O : Set G} (hO : IsOpen O) (hO0 : (0 : G) ∈ O)
    (H : HasParametrices (fun b : ↥Ct => S b) {b | b.1 ∈ O}) (hs : IsScSmooth (E := ScBanach.paramProd G E) (F := F) ((O ∩ Ct) ×ˢ univ) fun p => S p.1 0 p.2) : HasSmoothInverses Ct S := by
  refine ⟨(H.isScFredholm (q := ⟨0, h0⟩) hO0).1, fun s => ?_⟩
  obtain ⟨V, L, a1, a2, -, a4, a5, a6, a7⟩ := exists_smooth_inverse_family hCt hO hO0 h0 H hs s
  exact ⟨V, L, a1, a2, a4, a5, a6, a7⟩

/-- **The conjugation to a basic germ on a subspace of finite codimension.** `T_b : E → F` has parametrices at every parameter near `0`, `S_b(c, x) = T_b x + Z x + K_b c + R_b(c, x)` is a family as in `IsConstFamily`
on `K ⊕ E`, `i : E' → K ⊕ E` has the left inverse `r`, and `1 - i r` raises the level. If the maps `g_b` on `K ⊕ E` have the estimate for `S` on every level, and the sc-smooth map `f` on `G ⊕ E'` is `g_b ∘ i` near `0` on
every level, then `S_0 i` is sc-Fredholm and `f - f(0)` is conjugate to a basic germ. -/
theorem IsConstFamily.isConjugateToBasicGerm_of_subspace {E E' F : ScBanach} {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (hCt : IsPartialQuadrant (ScBanach.const G) Ct)
    (h0 : (0 : G) ∈ Ct) {T : G → ScOperator E F} {O : Set G} (hO : IsOpen O) (hO0 : (0 : G) ∈ O) (H : HasParametrices (fun b : ↥Ct => T b) {b | b.1 ∈ O}) {S : G → ScOperator ((ScBanach.const K).prod E) F}
    (hS : IsConstFamily Ct T S) (i : ScOperator E' ((ScBanach.const K).prod E)) (r : ScOperator ((ScBanach.const K).prod E) E') (hri : ∀ m x, r m (i m x) = x)
    (Z : ∀ m, ((ScBanach.const K).prod E) m →L[ℝ] ((ScBanach.const K).prod E) (m + 1)) (hZ : ∀ m x, ((ScBanach.const K).prod E).incl m (Z m x) = x - i m (r m x))
    {U : Set ((ScBanach.paramProd G E') 0)} (hU : IsRelOpenInQuadrant (ScBanach.paramProd G E') (Ct ×ˢ univ) U) (h0U : (0 : (ScBanach.paramProd G E') 0) ∈ U)
    {f : (ScBanach.paramProd G E') 0 → F 0} (hf : IsScSmooth U f) (g : ∀ m, ↥Ct → ((ScBanach.const K).prod E) m → F m) (hg : ∀ m, Contracts (g m) (fun b => S b m) ⟨0, h0⟩)
    (hfg : ∀ m, ∃ ε > 0, ∀ᶠ b in 𝓝 (⟨0, h0⟩ : ↥Ct), ∀ x : E' m, ‖x‖ < ε → levelMap (E := ScBanach.paramProd G E') (F := F) f m (b.1, x) = g m b (i m x)) :
    IsScFredholm ((S 0).comp i) ∧ ∃ V : Set ((ScBanach.paramProd G E') 0), IsOpen V ∧ (0 : (ScBanach.paramProd G E') 0) ∈ V ∧ IsConjugateToBasicGerm (U ∩ V) fun u => f u - f 0 := by
  obtain ⟨O', hO', hO0', hs, hc⟩ := hS
  have H' : HasParametrices (fun b : ↥Ct => S b) {b | b.1 ∈ O ∩ O'} := HasParametrices.of_forall fun q hq => by
    obtain ⟨Z, k, h⟩ := hc q hq.2
    exact (H.mono (singleton_subset_iff.2 hq.1)).of_constPert h
  have H'' := H'.restrict i r hri Z hZ
  have hd := (isRelOpenInQuadrant_param hCt (hO.inter hO') E').isScDomain
  let ι : ScOperator (ScBanach.paramProd G E') (ScBanach.paramProd G ((ScBanach.const K).prod E)) :=
    ⟨fun m => (ContinuousLinearMap.id ℝ G).prodMap (i m), fun m x => Prod.ext rfl (i.incl_comm m x.2)⟩
  have hs' : IsScSmooth (E := ScBanach.paramProd G E') (F := F) (((O ∩ O') ∩ Ct) ×ˢ univ) fun p => ((S p.1).comp i) 0 p.2 :=
    IsScSmooth.comp hd (isRelOpenInQuadrant_param hCt hO' _).isScDomain hs (ι.isScSmooth hd) fun p hp => ⟨⟨hp.1.1.2, hp.1.2⟩, mem_univ _⟩
  have h1 := H''.hasSmoothInverses' (S := fun b => (S b).comp i) hCt h0 (hO.inter hO') ⟨hO0, hO0'⟩ hs'
  refine ⟨h1.1, h1.isConjugateToBasicGerm hCt h0 hU h0U hf fun m => ?_⟩
  have h2 := (hg m).comp (ContinuousLinearMap.id ℝ _) (i m)
  intro ε hε
  obtain ⟨ρ, hρ, h3⟩ := h2 ε hε
  obtain ⟨ρ', hρ', h4⟩ := hfg m
  refine ⟨min ρ ρ', lt_min hρ hρ', ?_⟩
  filter_upwards [h3, h4] with b b1 b2 x x' hx hx'
  rw [b2 x (hx.trans_le (min_le_right _ _)), b2 x' (hx'.trans_le (min_le_right _ _))]
  exact b1 x x' (hx.trans_le (min_le_left _ _)) (hx'.trans_le (min_le_left _ _))

end Family

end SFT.Fredholm
