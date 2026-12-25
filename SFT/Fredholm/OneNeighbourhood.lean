import SFT.Fredholm.ConstantSummand
import GWMemoir.General.CoreJoinAbstract
import Polyfold.Chapter3.BasicGermCriterionProof

/-!
# One neighbourhood for all levels

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.23 and 4.25; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Theorem 3.7.1, Lemmas 3.7.3 and 3.7.4;
Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Theorem 11.3 (stated there without proof).

The uniform inverses of `exists_uniform_inverse` hold near `p₀` in a neighbourhood which depends on the level `m`. The germ property needs one neighbourhood for all levels. This file obtains it from
parametrices *at every parameter `q` near `p₀`*, on every level, near `q` only.

Let `ker T_{p₀} ⊕ X = E`, `C ⊕ im T_{p₀} = F`.

* `stabOp_bijective_of_zero`: if `(x, c) ↦ T_q x + c`, `X ⊕ C → F`, is bijective on the level `0` and `T_q` is regularizing, it is bijective on every level.
* `exists_stabOp_lower`: if it is injective on the level `m`, there is a left parametrix at `q`, and `p ↦ T_p` is strongly continuous at `q`, then `‖(x, c)‖ ≤ B ‖T_p x + c‖` for `p` near `q`.
* `HasParametrices T V`: at every `q ∈ V` and on every level there are parametrices near `q`, and `T` is strongly continuous at `q`.
* **`exists_one_neighbourhood`**: there is one open neighbourhood `V` of `p₀` such that for `q ∈ V` the operators above are bijective on all levels, with lower bounds which are locally uniform on `V` on every
  level. **`exists_iso_family`**: the operators `P_Y T_p|_X : X → Y` are sc-isomorphisms `L_p` for `p ∈ V`, and on every compact subset of `V`, on every level, `c ‖h‖ ≤ ‖L_p h‖`.
* **`exists_smooth_inverse_family`**: over a partial quadrant in a space of finite dimension the family `(p, y) ↦ L_p⁻¹ y` is sc-smooth if `(p, x) ↦ T_p x` is. This is the form of the data of
  `theorem_3_7_1_of_family`.
* `HasParametrices.of_forall`, `comap`, `conj`, `prodConst`, `of_constPert`: the condition at one parameter; other parameters; other spaces; constants and small terms, as in `ConstPert`.
* `hasParametrices_example`: the hypotheses are satisfied by every family which is continuous in the operator norm on every level near an sc-Fredholm operator with sc-Fredholm neighbours.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Topology Filter Set Function Polyfold Module
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Fredholm

variable {P : Type*} [TopologicalSpace P] {E F : ScBanach} {T : P → ScOperator E F} {X : Submodule ℝ (E 0)} {C : Submodule ℝ (F 0)} {q : P} {m : ℕ}

/-! ## 1. From the level `0` to the level `m` -/

/-- The operators `(x, c) ↦ T_p x + c` on two levels. -/
lemma toBase_stabOp (p : P) (w : E.levelSub X m × F.levelSub C m) :
    F.toBase m (stabOp T X C m p w) = T p 0 (E.toBase m w.1) + F.toBase m w.2 := by
  rw [stabOp_apply, map_add, ScOperator.toBase_comm]

/-- **From the level `0` to the level `m`**: `T_q x + c = y ∈ F_m`, `c` smooth, gives `T_q x ∈ F_m`, so `x ∈ E_m`. -/
theorem stabOp_bijective_of_zero (hC : C ≤ F.smooth) (hr : (T q).IsRegularizing) (h0 : Bijective (stabOp T X C 0 q)) (m : ℕ) : Bijective (stabOp T X C m q) := by
  have hE : ∀ x : E 0, E.toBase 0 x = x := fun x => E.toBase_zero x
  have hF : ∀ x : F 0, F.toBase 0 x = x := fun x => F.toBase_zero x
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨x, c⟩ hw
    have h1 := toBase_stabOp (T := T) q (x, c)
    rw [hw, map_zero] at h1
    have h2 : stabOp T X C 0 q (⟨E.toBase m x, by change E.toBase 0 _ ∈ X; rw [hE]; exact x.2⟩, ⟨F.toBase m c, by change F.toBase 0 _ ∈ C; rw [hF]; exact c.2⟩) = 0 := by
      rw [stabOp_apply]; exact h1.symm
    have h3 := h0.1 (h2.trans (map_zero _).symm)
    have h4 : E.toBase m x = 0 := congrArg (fun w => (w.1 : E 0)) h3
    have h5 : F.toBase m c = 0 := congrArg (fun w => (w.2 : F 0)) h3
    exact Prod.ext (Subtype.ext (E.toBase_injective m (h4.trans (map_zero _).symm))) (Subtype.ext (F.toBase_injective m (h5.trans (map_zero _).symm)))
  · intro y
    obtain ⟨⟨x, c⟩, hw⟩ := h0.2 (F.toBase m y)
    rw [stabOp_apply] at hw
    have hc : (c : F 0) ∈ C := by have := c.2; change F.toBase 0 _ ∈ C at this; rwa [hF] at this
    obtain ⟨c', hc'⟩ := F.mem_smooth_iff.1 (hC hc) m
    have h1 : T q 0 x = F.toBase m (y - c') := by rw [map_sub, hc', ← hw]; exact (add_sub_cancel_right _ _).symm
    obtain ⟨x', hx'⟩ := hr m x ⟨y - c', h1.symm⟩
    have hx : (x : E 0) ∈ X := by have := x.2; change E.toBase 0 _ ∈ X at this; rwa [hE] at this
    refine ⟨(⟨x', by change E.toBase m x' ∈ X; rw [hx']; exact hx⟩, ⟨c', by change F.toBase m c' ∈ C; rw [hc']; exact hc⟩), F.toBase_injective m ?_⟩
    rw [toBase_stabOp]
    change T q 0 (E.toBase m x') + F.toBase m c' = _
    rw [hx', hc']; exact hw

lemma finite_levelSub' (F : ScBanach) (C : Submodule ℝ (F 0)) [FiniteDimensional ℝ C] (m : ℕ) : FiniteDimensional ℝ (F.levelSub C m) :=
  FiniteDimensional.of_injective ((F.toBase m : F m →ₗ[ℝ] F 0).restrict (p := F.levelSub C m) (q := C) fun _ hx => hx)
    fun _ _ hxy => Subtype.ext (F.toBase_injective m (congrArg Subtype.val hxy))

/-- **The lower bound near a parameter `q`** at which the operator is injective, from a left parametrix at `q`, by compactness. -/
theorem exists_stabOp_lower [FirstCountableTopology P] (hX : IsClosed (X : Set (E 0))) (hC : C ≤ F.smooth) [FiniteDimensional ℝ C] (L : LeftParametrixAt T q m)
    (hT : StronglyContAt (fun p => T p m) q) (hi : Injective (stabOp T X C m q)) : ∃ B, 0 < B ∧ ∀ᶠ p in 𝓝 q, ∀ w, ‖w‖ ≤ B * ‖stabOp T X C m p w‖ := by
  have fC := finite_levelSub' F C m
  -- the elements of `C` lie in the next level
  obtain ⟨j, hj⟩ : ∃ j : F.levelSub C m →L[ℝ] F (m + 1), ∀ c, F.incl m (j c) = c := by
    have h1 : ∀ c : F.levelSub C m, ∃ y : F (m + 1), F.incl m y = c := fun c => by
      obtain ⟨y, hy⟩ := F.mem_smooth_iff.1 (hC c.2) (m + 1)
      exact ⟨y, F.toBase_injective m hy⟩
    choose g hg using h1
    let gl : F.levelSub C m →ₗ[ℝ] F (m + 1) := ⟨⟨g, fun a b => F.incl_injective m (by rw [map_add, hg, hg, hg]; rfl)⟩,
      fun a b => F.incl_injective m (by rw [RingHom.id_apply, map_smul, hg, hg]; rfl)⟩
    exact ⟨LinearMap.toContinuousLinearMap gl, hg⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨U, hU⟩ := (𝓝 q).exists_antitone_basis
  have h1 : ∀ n : ℕ, ∃ p ∈ U n, ∃ w : E.levelSub X m × F.levelSub C m, ‖w‖ = 1 ∧ ‖stabOp T X C m p w‖ ≤ 1 / ((n : ℝ) + 1) := fun n => by
    have h2 := hcon ((n : ℝ) + 1) (by positivity)
    obtain ⟨p, hp, hpU⟩ := (h2.and_eventually (hU.1.mem_of_mem trivial)).exists
    obtain ⟨w, hw⟩ := hp
    have hw0 : 0 < ‖w‖ := (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * ‖stabOp T X C m p w‖).trans_lt hw
    refine ⟨p, hpU, ‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne'], ?_⟩
    rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, div_le_div_iff₀ hw0 (by positivity)]
    nlinarith
  choose p hp w hw hs using h1
  have tp : Tendsto p atTop (𝓝 q) := hU.tendsto hp
  have ts : Tendsto (fun n => stabOp T X C m (p n) (w n)) atTop (𝓝 0) := squeeze_zero_norm hs tendsto_one_div_add_atTop_nhds_zero_nat
  have w1 : ∀ n, ‖((w n).1 : E m)‖ ≤ 1 := fun n => (norm_fst_le (w n)).trans (hw n).le
  have w2 : ∀ n, ‖(w n).2‖ ≤ 1 := fun n => (norm_snd_le (w n)).trans (hw n).le
  obtain ⟨φ, hφ, x₀, hx₀⟩ := L.exists_subseq tp (h := fun n => ((w n).1 : E m)) (B := max 1 ‖j‖) (fun n => (w1 n).trans (le_max_left _ _)) ts (z := fun n => -j (w n).2)
    (fun n => by rw [norm_neg]; exact ((j.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (w2 n))).trans (le_max_right _ _))
    fun n => by rw [map_neg, hj, stabOp_apply]; exact (add_neg_cancel_right _ _).symm
  obtain ⟨c₀, -, ψ, hψ, hc₀⟩ := (isCompact_closedBall (0 : F.levelSub C m) 1).tendsto_subseq (x := fun n => (w (φ n)).2) fun n => mem_closedBall_zero_iff.2 (w2 _)
  have hx₁ : x₀ ∈ E.levelSub X m := (E.isClosed_levelSub hX m).mem_of_tendsto hx₀ (Eventually.of_forall fun n => (w (φ n)).1.2)
  have t1 : Tendsto (fun n => (w (φ (ψ n))).1) atTop (𝓝 (⟨x₀, hx₁⟩ : E.levelSub X m)) := tendsto_subtype_rng.2 (hx₀.comp hψ.tendsto_atTop)
  have t2 : Tendsto (fun n => w (φ (ψ n))) atTop (𝓝 ((⟨x₀, hx₁⟩, c₀) : E.levelSub X m × F.levelSub C m)) := t1.prodMk_nhds hc₀
  have tφ : Tendsto (fun n => φ (ψ n)) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have t3 := (stabOp_strong X C hT _).comp ((tp.comp tφ).prodMk_nhds t2)
  have h3 : stabOp T X C m q (⟨x₀, hx₁⟩, c₀) = 0 := tendsto_nhds_unique t3 (ts.comp tφ)
  have h4 := hi (h3.trans (map_zero _).symm)
  have h5 : Tendsto (fun n => ‖w (φ (ψ n))‖) atTop (𝓝 0) := by simpa [h4] using t2.norm
  simp only [hw] at h5
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h5)

/-- Strong continuity after a change of the parameter which is continuous at one point. -/
theorem _root_.GWMemoir.General.StronglyContAt.comap_at {P' : Type*} [TopologicalSpace P'] {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {S : P → V →L[ℝ] V'} {S' : P' → V →L[ℝ] V'} {θ : P' → P} {q' : P'} (h : StronglyContAt S (θ q')) (hθ : ContinuousAt θ q') (e : ∀ᶠ p in 𝓝 q', S' p = S (θ p)) : StronglyContAt S' q' := by
  intro x
  have h2 : Tendsto (fun r : P' × V => (θ r.1, r.2)) (𝓝 (q', x)) (𝓝 (θ q', x)) :=
    (hθ.tendsto.comp (continuous_fst.tendsto (q', x))).prodMk_nhds (continuous_snd.tendsto (q', x))
  have h3 := (h x).comp h2
  rw [show S (θ q') = S' q' from e.self_of_nhds.symm] at h3
  refine h3.congr' ?_
  filter_upwards [(continuous_fst.tendsto (q', x)).eventually e] with r hr
  simp only [comp_apply, hr]

/-! ## 2. One neighbourhood -/

/-- **Parametrices at every parameter of `V`**, on every level, each near its own parameter only; and strong continuity at every parameter of `V`. -/
structure HasParametrices (T : P → ScOperator E F) (V : Set P) : Prop where
  left : ∀ q ∈ V, ∀ m, Nonempty (LeftParametrixAt T q m)
  right : ∀ q ∈ V, ∀ m, Nonempty (RightParametrixAt T q m)
  strongly : ∀ q ∈ V, ∀ m, StronglyContAt (fun p => T p m) q

namespace HasParametrices

variable {V : Set P} {p₀ : P}

lemma mono (H : HasParametrices T V) {V' : Set P} (h : V' ⊆ V) : HasParametrices T V' :=
  ⟨fun q hq => H.left q (h hq), fun q hq => H.right q (h hq), fun q hq => H.strongly q (h hq)⟩

/-- **The operators of the family are sc-Fredholm**, with an index independent of the level. -/
theorem isScFredholm (H : HasParametrices T V) (hq : q ∈ V) : IsScFredholm (T q) ∧ ∀ m, (T q m).IsFredholm ∧ fredholmIndex (T q m) = fredholmIndex (T q 0) :=
  isScFredholm_of_parametrixAt (fun m => (H.left q hq m).some) (H.right q hq 0).some

/-- The index on every level is locally constant on `V`. -/
theorem fredholmIndex_eventually_eq (H : HasParametrices T V) (hq : q ∈ V) (m : ℕ) : ∀ᶠ p in 𝓝 q, (T p m).IsFredholm ∧ fredholmIndex (T p m) = fredholmIndex (T q m) := by
  obtain ⟨s⟩ := (H.isScFredholm hq).1
  exact General.fredholmIndex_eventually_eq s (H.left q hq m).some (H.right q hq m).some (H.strongly q hq m)

/-- **One neighbourhood for all levels.** Let `s` be a splitting of `T_{p₀}`. There is an open neighbourhood `V'` of `p₀`, the same for all levels, such that for `q ∈ V'` the operators `(x, c) ↦ T_q x + c` on
`X_m ⊕ C` are bijective for every `m`, and the bound of the inverses on the level `m` is locally uniform on `V'`. -/
theorem exists_one_neighbourhood [FirstCountableTopology P] (H : HasParametrices T V) (hV : V ∈ 𝓝 p₀) (s : ScFredholmSplitting (T p₀)) :
    ∃ V' : Set P, IsOpen V' ∧ p₀ ∈ V' ∧ V' ⊆ V ∧ (∀ q ∈ V', ∀ m, Bijective (stabOp T s.X s.C m q)) ∧
      ∀ q ∈ V', ∀ m, ∃ B, 0 < B ∧ ∀ᶠ p in 𝓝 q, ∀ w, ‖w‖ ≤ B * ‖stabOp T s.X s.C m p w‖ := by
  have hp : p₀ ∈ V := mem_of_mem_nhds hV
  have := s.finite_C
  have hC : s.C ≤ F.smooth := s.C_le_smooth
  obtain ⟨B, -, h1⟩ := General.exists_uniform_inverse s (H.left p₀ hp 0).some (H.right p₀ hp 0).some (H.strongly p₀ hp 0)
  obtain ⟨V', h2, h3, h4⟩ := mem_nhds_iff.1 (inter_mem h1 hV)
  have hb : ∀ q ∈ V', ∀ m, Bijective (stabOp T s.X s.C m q) := fun q hq m => by
    refine stabOp_bijective_of_zero hC (isRegularizing_of_leftParametrixAt fun m => (H.left q (h2 hq).2 m).some) ?_ m
    obtain ⟨e, he, -⟩ := (h2 hq).1
    have e1 : ⇑(stabOp T s.X s.C 0 q) = e := funext fun w => by rw [he, stabOp_apply]
    rw [e1]; exact e.bijective
  exact ⟨V', h3, h4, fun q hq => (h2 hq).2, hb, fun q hq m => exists_stabOp_lower s.splitE.2.1.1 hC (H.left q (h2 hq).2 m).some (H.strongly q (h2 hq).2 m) (hb q hq m).1⟩

end HasParametrices

namespace HasParametrices

variable {V : Set P}

/-- **The condition concerns one parameter at a time.** -/
theorem of_forall (h : ∀ q ∈ V, HasParametrices T {q}) : HasParametrices T V :=
  ⟨fun q hq => (h q hq).left q rfl, fun q hq => (h q hq).right q rfl, fun q hq => (h q hq).strongly q rfl⟩

/-- **Constants and small terms.** Near `q` let `S_p(c, x) = T_p x + A_p(c, x)` on `K ⊕ E`, `K` of finite dimension, `A_p` a remainder at `q` in the sense of `Nearly` on every level: a small part which vanishes
for `p = q` and a part which raises the level. The terms `K_p c` are of the second kind. -/
theorem prodConst {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {S : P → ScOperator ((ScBanach.const K).prod E) F} (H : HasParametrices T {q})
    (hS : ∀ m, StronglyContAt (fun p => S p m) q) (h : ∀ m, Nearly F m (fun p => S p m - (T p m).comp (sndSc K E m)) q) : HasParametrices S {q} where
  left := by
    rintro _ rfl m
    obtain ⟨L⟩ := (H.left _ rfl m).some.prodConst K
    exact L.of_nearly (h m)
  right := by
    rintro _ rfl m
    obtain ⟨R⟩ := (H.right _ rfl m).some.prodConst K
    exact R.of_nearly (h m)
  strongly := by rintro _ rfl m; exact hS m

/-- **A change of the parameter**, continuous at `q`. -/
theorem comap {P' : Type*} [TopologicalSpace P'] {θ : P' → P} {q' : P'} (hθ : ContinuousAt θ q') (H : HasParametrices T {θ q'}) {T' : P' → ScOperator E F} (h : ∀ᶠ p in 𝓝 q', T' p = T (θ p)) :
    HasParametrices T' {q'} where
  left := by
    rintro _ rfl m
    obtain ⟨L⟩ := H.left _ rfl m
    exact ⟨⟨L.C, L.G ∘ θ, L.G' ∘ θ, L.K ∘ θ, L.S ∘ θ, hθ.eventually L.bound, hθ.eventually L.incl_G, by filter_upwards [hθ.eventually L.left_inv, h] with p hp hp'; rw [hp']; exact hp,
      L.small.comp hθ, L.small_self⟩⟩
  right := by
    rintro _ rfl m
    obtain ⟨R⟩ := H.right _ rfl m
    exact ⟨⟨R.C, R.G ∘ θ, R.K ∘ θ, R.S ∘ θ, hθ.eventually R.bound, by filter_upwards [hθ.eventually R.right_inv, h] with p hp hp'; rw [hp']; exact hp, R.small.comp hθ, R.small_self⟩⟩
  strongly := by
    rintro _ rfl m
    exact (H.strongly _ rfl m).comap_at hθ (h.mono fun p hp => by rw [hp])

/-- **The operators read with fixed sc-isomorphisms** `Ψ : E → E'`, `Φ : F → F'`: `T'_p Ψ = Φ T_p`. In this way the condition at `q` may be verified in the spaces which belong to the parameter `q`. -/
theorem conj {E' F' : ScBanach} (Ψ : ScIso E E') (Φ : ScIso F F') {T' : P → ScOperator E' F'} (H : HasParametrices T' {q}) (h : ∀ p m x, T' p m (Ψ m x) = Φ m (T p m x)) : HasParametrices T {q} where
  left := by
    rintro _ rfl m
    exact leftParametrixAt_of_conj (Ψ := Ψ.toScOperator) (Ψ' := Ψ.symm.toScOperator) (Φ := Φ.toScOperator) (fun n x => (Ψ.lvl n).symm_apply_apply x) (Eventually.of_forall fun p x => h p m x) (H.left _ rfl m).some
  right := by
    rintro _ rfl m
    exact rightParametrixAt_of_conj (Ψ := Ψ.toScOperator) (Ψ' := Ψ.symm.toScOperator) (Φ := Φ.toScOperator) (Φ' := Φ.symm.toScOperator) (fun n x => (Ψ.lvl n).apply_symm_apply x)
      (fun n x => (Φ.lvl n).symm_apply_apply x) (Eventually.of_forall fun p x => h p m x) (H.right _ rfl m).some
  strongly := by
    intro r hr m
    rw [mem_singleton_iff.1 hr]
    intro x
    have h1 := H.strongly _ rfl m (Ψ m x)
    have h2 : Tendsto (fun r : P × E m => (r.1, Ψ m r.2)) (𝓝 (q, x)) (𝓝 (q, Ψ m x)) := (continuous_fst.prodMk ((Ψ.lvl m).continuous.comp continuous_snd)).tendsto (q, x)
    have h3 := ((Φ.lvl m).symm.continuous.tendsto _).comp (h1.comp h2)
    have e : ∀ p y, T p m y = (Φ.lvl m).symm (T' p m (Ψ m y)) := fun p y => by rw [h]; exact ((Φ.lvl m).symm_apply_apply _).symm
    simp only [e]; exact h3

/-- **The families with constants of `ConstPert`**, at `q`; the operator `Z` and the constants `K_p` may depend on `q`. -/
theorem of_constPert {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {Z : ScPlus E F} {k : P → ScOperator (ScBanach.const K) F}
    {S : P → ScOperator ((ScBanach.const K).prod E) F} (H : HasParametrices T {q}) (h : ConstPert T Z k S q) : HasParametrices S {q} where
  left := by rintro _ rfl m; exact (h.exists_parametrices (H.left _ rfl m).some (H.right _ rfl m).some).1
  right := by rintro _ rfl m; exact (h.exists_parametrices (H.left _ rfl m).some (H.right _ rfl m).some).2
  strongly := by rintro _ rfl m; exact h.strongly (H.strongly _ rfl m)

end HasParametrices

/-- **Example**: a family of sc-Fredholm operators which is continuous in the operator norm on every level. -/
theorem hasParametrices_example {V : Set P} (h : ∀ q ∈ V, IsScFredholm (T q)) (hT : ∀ q ∈ V, ∀ m, Tendsto (fun p => ‖T p m - T q m‖) (𝓝 q) (𝓝 0)) : HasParametrices T V where
  left q hq m := (exists_carriedPieces (h q hq) (hT q hq m)).some.exists_parametrices.1
  right q hq m := (exists_carriedPieces (h q hq) (hT q hq m)).some.exists_parametrices.2
  strongly q hq m := strongly_of_tendsto_norm (hT q hq m)

/-- A lower bound which is locally uniform is uniform on compact sets. -/
theorem exists_bound_compact {K : Set P} (hK : IsCompact K) {W : Type*} [NormedAddCommGroup W] {W' : Type*} [NormedAddCommGroup W'] {f : P → W → W'}
    (h : ∀ q ∈ K, ∃ B, 0 < B ∧ ∀ᶠ p in 𝓝 q, ∀ w, ‖w‖ ≤ B * ‖f p w‖) : ∃ c > 0, ∀ p ∈ K, ∀ w, c * ‖w‖ ≤ ‖f p w‖ := by
  choose! B hB hU using h
  obtain ⟨t, ht, hc⟩ := hK.elim_nhds_subcover (fun q => {p | ∀ w, ‖w‖ ≤ B q * ‖f p w‖}) hU
  refine ⟨(1 + ∑ q ∈ t, |B q|)⁻¹, by positivity, fun p hp w => ?_⟩
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hc hp)
  have h1 : B q ≤ 1 + ∑ q ∈ t, |B q| := (le_abs_self _).trans ((Finset.single_le_sum (f := fun q => |B q|) (fun _ _ => abs_nonneg _) hq).trans (by linarith))
  rw [inv_mul_le_iff₀ (by positivity)]
  exact (hpq w).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))

/-! ## 3. The family of isomorphisms -/

section Iso

variable {p₀ : P} {V : Set P} (s : ScFredholmSplitting (T p₀))

/-- The operator `P_Y T_p|_X`, `X → Y`. -/
def blockOp (p : P) : ScOperator (E.ofSubspace s.splitE.2.1) (F.ofSubspace s.splitF.2.1) :=
  (ScBanach.IsScSplitting.projOp s.splitF.symm).comp ((T p).comp (ScBanach.IsScSubspace.inclOp s.splitE.2.1))

/-- `T_p x = P_Y T_p x + c` with an element `c ∈ C`. -/
lemma blockOp_spec (p : P) (m : ℕ) (x : (E.ofSubspace s.splitE.2.1) m) : ∃ c : F.levelSub s.C m, (show F.levelSub s.Y m from blockOp s p m x).1 = stabOp T s.X s.C m p (x, c) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 ((s.splitF.2.2 m).sup_eq_top ▸ Submodule.mem_top : T p m (x : E.levelSub s.X m).1 ∈ F.levelSub s.C m ⊔ F.levelSub s.Y m)
  refine ⟨⟨-a, neg_mem ha⟩, ?_⟩
  have h1 : blockOp s p m x = ⟨b, hb⟩ := by
    change (ScBanach.IsScSplitting.proj s.splitF.symm m) (T p m (x : E.levelSub s.X m).1) = _
    rw [← hab, add_comm]; exact ScBanach.IsScSplitting.proj_add s.splitF.symm m hb ha
  rw [h1, stabOp_apply]
  change b = T p m (x : E.levelSub s.X m).1 + -a
  rw [← hab]; abel

lemma bijective_blockOp {p : P} {m : ℕ} (h : Bijective (stabOp T s.X s.C m p)) : Bijective (blockOp s p m) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c, hc⟩ := blockOp_spec s p m x
    rw [hx] at hc
    exact congrArg Prod.fst (h.1 (hc.symm.trans (map_zero _).symm))
  · intro y
    obtain ⟨⟨x, c⟩, hw⟩ := h.2 (y : F.levelSub s.Y m).1
    rw [stabOp_apply] at hw
    refine ⟨x, ?_⟩
    change (ScBanach.IsScSplitting.proj s.splitF.symm m) (T p m (x : E.levelSub s.X m).1) = _
    have e : T p m (x : E.levelSub s.X m).1 = (y : F.levelSub s.Y m).1 + -(c : F m) := by rw [← hw]; exact (add_neg_cancel_right _ _).symm
    rw [e]; exact ScBanach.IsScSplitting.proj_add s.splitF.symm m (y : F.levelSub s.Y m).2 (neg_mem c.2)

/-- The operators `P_Y T_p|_X` as sc-isomorphisms, for `p ∈ V`; for other `p` the one at `p₀`. -/
theorem exists_isos (hp : p₀ ∈ V) (h : ∀ p ∈ V, ∀ m, Bijective (stabOp T s.X s.C m p)) :
    ∃ L : P → ScIso (E.ofSubspace s.splitE.2.1) (F.ofSubspace s.splitF.2.1), ∀ p ∈ V, ∀ m x, L p m x = blockOp s p m x := by
  classical
  let iso : ∀ p ∈ V, ScIso (E.ofSubspace s.splitE.2.1) (F.ofSubspace s.splitF.2.1) := fun p hp =>
    { lvl := fun m => ContinuousLinearEquiv.ofBijective (blockOp s p m) (LinearMap.ker_eq_bot.2 (bijective_blockOp s (h p hp m)).1) (LinearMap.range_eq_top.2 (bijective_blockOp s (h p hp m)).2)
      incl_comm := fun m x => (blockOp s p).incl_comm m x }
  exact ⟨fun p => if hp' : p ∈ V then iso p hp' else iso p₀ hp, fun p hp' m x => by simp only [dif_pos hp']; rfl⟩

/-- **The family of sc-isomorphisms.** There is an open neighbourhood `V'` of `p₀`, the same for all levels, and there are sc-isomorphisms `L_p : X → Y` with `L_p = P_Y T_p|_X` for `p ∈ V'`; on
every compact `K ⊆ V'` and on every level there is `c > 0` with `c ‖h‖ ≤ ‖L_p h‖`. -/
theorem HasParametrices.exists_iso_family [FirstCountableTopology P] (H : HasParametrices T V) (hV : V ∈ 𝓝 p₀) :
    ∃ V' : Set P, IsOpen V' ∧ p₀ ∈ V' ∧ V' ⊆ V ∧ ∃ L : P → ScIso (E.ofSubspace s.splitE.2.1) (F.ofSubspace s.splitF.2.1), (∀ p ∈ V', ∀ m x, L p m x = blockOp s p m x) ∧
      ∀ K ⊆ V', IsCompact K → ∀ m, ∃ c > 0, ∀ p ∈ K, ∀ h, c * ‖h‖ ≤ ‖L p m h‖ := by
  obtain ⟨V', h1, h2, h3, h4, h5⟩ := H.exists_one_neighbourhood hV s
  obtain ⟨L, hL⟩ := exists_isos s h2 h4
  refine ⟨V', h1, h2, h3, L, hL, fun K hK hKc m => ?_⟩
  obtain ⟨c, hc, h6⟩ := exists_bound_compact hKc fun q hq => h5 q (hK hq) m
  refine ⟨c, hc, fun p hp x => ?_⟩
  obtain ⟨d, hd⟩ := blockOp_spec s p m x
  rw [hL p (hK hp)]
  calc c * ‖x‖ ≤ c * ‖((x, d) : E.levelSub s.X m × F.levelSub s.C m)‖ := mul_le_mul_of_nonneg_left (norm_fst_le (x, d)) hc.le
    _ ≤ ‖stabOp T s.X s.C m p (x, d)‖ := h6 p hp _
    _ = ‖blockOp s p m x‖ := by rw [← hd]; rfl

end Iso

/-! ## 4. The family over a partial quadrant, and the inverse family -/

section Quadrant

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {Ct : Set G} {T : G → ScOperator E F} {O : Set G}

/-- **The data of `theorem_3_7_1_of_family`.** Let `T_b`, `b` in a partial quadrant `C̃` of a space of finite dimension, have parametrices at every point of `O ∩ C̃`, `O` a neighbourhood of `0`, with respect to the
parameters in `C̃`, and let `(b, x) ↦ T_b x` be sc-smooth. There are an open neighbourhood `V` of `0`, the same for all levels, and sc-isomorphisms `L_b : X → Y`, `L_b = P_Y T_b|_X` for `b ∈ V ∩ C̃`, with
`c_m ‖h‖ ≤ ‖L_b h‖` on every level for all `b ∈ V ∩ C̃`; and `(b, y) ↦ L_b⁻¹ y` is sc-smooth. -/
theorem exists_smooth_inverse_family (hCt : IsPartialQuadrant (ScBanach.const G) Ct) (hO : IsOpen O) (hO0 : (0 : G) ∈ O) (h0 : (0 : G) ∈ Ct)
    (H : HasParametrices (fun b : Ct => T b) {b | b.1 ∈ O}) (hs : IsScSmooth (E := ScBanach.paramProd G E) (F := F) ((O ∩ Ct) ×ˢ univ) fun p => T p.1 0 p.2) (s : ScFredholmSplitting (T 0)) :
    ∃ (V : Set G) (L : G → ScIso (E.ofSubspace s.splitE.2.1) (F.ofSubspace s.splitF.2.1)), IsOpen V ∧ (0 : G) ∈ V ∧ V ∩ Ct ⊆ O ∧
      (∀ b ∈ V ∩ Ct, ∀ m (x : (E.ofSubspace s.splitE.2.1) m), L b m x = ScBanach.IsScSplitting.projOp s.splitF.symm m (T b m (x : E.levelSub s.X m).1)) ∧
      (∀ m, ∃ c > 0, ∀ b ∈ V ∩ Ct, ∀ h : (E.ofSubspace s.splitE.2.1) m, c * ‖h‖ ≤ ‖L b m h‖) ∧
      IsScSmooth (E := ScBanach.paramProd G (E.ofSubspace s.splitE.2.1)) (F := F.ofSubspace s.splitF.2.1) ((V ∩ Ct) ×ˢ univ) (famMap L) ∧
      IsScSmooth (E := ScBanach.paramProd G (F.ofSubspace s.splitF.2.1)) (F := E.ofSubspace s.splitE.2.1) ((V ∩ Ct) ×ˢ univ) (famInv L) := by
  classical
  have hcl : IsClosed Ct := by have := hCt.isClosed_lvlSet 0; rwa [ScBanach.lvlSet_zero] at this
  obtain ⟨V', h1, h2, h3, L, hL, hK⟩ := HasParametrices.exists_iso_family (T := fun b : Ct => T b) (p₀ := ⟨0, h0⟩) s H
    ((hO.preimage continuous_subtype_val).mem_nhds hO0)
  obtain ⟨V₁, hV₁, rfl⟩ := isOpen_induced_iff.1 h1
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV₁.mem_nhds h2)
  let L' : G → ScIso (E.ofSubspace s.splitE.2.1) (F.ofSubspace s.splitF.2.1) := fun b => if h : b ∈ Ct then L ⟨b, h⟩ else L ⟨0, h0⟩
  have hL' : ∀ b (h : b ∈ Ct), L' b = L ⟨b, h⟩ := fun b h => dif_pos h
  have hsub : ∀ b ∈ Metric.ball (0 : G) r, b ∈ V₁ := fun b hb => hrV (Metric.ball_subset_closedBall hb)
  have hsO : ∀ b ∈ Metric.ball (0 : G) r ∩ Ct, b ∈ O := fun b hb => h3 (show (⟨b, hb.2⟩ : Ct) ∈ Subtype.val ⁻¹' V₁ from hsub b hb.1)
  have e1 : ∀ b ∈ Metric.ball (0 : G) r ∩ Ct, ∀ m (x : (E.ofSubspace s.splitE.2.1) m), L' b m x = ScBanach.IsScSplitting.projOp s.splitF.symm m (T b m (x : E.levelSub s.X m).1) :=
    fun b hb m x => by rw [hL' b hb.2]; exact hL ⟨b, hb.2⟩ (hsub b hb.1) m x
  have hc : ∀ m, ∃ c > 0, ∀ b ∈ Metric.ball (0 : G) r ∩ Ct, ∀ h : (E.ofSubspace s.splitE.2.1) m, c * ‖h‖ ≤ ‖L' b m h‖ := fun m => by
    have hKc : IsCompact (Subtype.val ⁻¹' Metric.closedBall (0 : G) r : Set Ct) := hcl.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall _ _)
    obtain ⟨c, hc0, hc1⟩ := hK _ (preimage_mono hrV) hKc m
    exact ⟨c, hc0, fun b hb h => by rw [hL' b hb.2]; exact hc1 ⟨b, hb.2⟩ (Metric.ball_subset_closedBall hb.1) h⟩
  have hd := isRelOpenInQuadrant_param hCt Metric.isOpen_ball (Vo := Metric.ball (0 : G) r)
  have hdO : ∀ X : ScBanach, IsRelOpenInQuadrant (ScBanach.paramProd G X) (Ct ×ˢ univ) ((O ∩ Ct) ×ˢ univ) := fun X => isRelOpenInQuadrant_param hCt hO X
  have sm : IsScSmooth (E := ScBanach.paramProd G (E.ofSubspace s.splitE.2.1)) (F := F.ofSubspace s.splitF.2.1) ((Metric.ball (0 : G) r ∩ Ct) ×ˢ univ) (famMap L') := by
    let ιX : ScOperator (ScBanach.paramProd G (E.ofSubspace s.splitE.2.1)) (ScBanach.paramProd G E) :=
      ⟨fun m => (ContinuousLinearMap.fst ℝ G ((E.ofSubspace s.splitE.2.1) m)).prod ((ScBanach.IsScSubspace.inclOp s.splitE.2.1 m).comp (ContinuousLinearMap.snd ℝ G ((E.ofSubspace s.splitE.2.1) m))),
        fun m x => rfl⟩
    have g1 := IsScSmooth.comp (hd _).isScDomain (hdO E).isScDomain hs (ιX.isScSmooth (hd _).isScDomain) (fun p hp => ⟨⟨hsO _ hp.1, hp.1.2⟩, mem_univ _⟩)
    have g2 := IsScSmooth.comp (hd _).isScDomain (isScDomain_univ _) ((ScBanach.IsScSplitting.projOp s.splitF.symm).isScSmooth (isScDomain_univ _)) g1 (mapsTo_univ _ _)
    exact g2.congr (hd _).isScDomain fun p hp => (e1 p.1 hp.1 0 p.2).symm
  exact ⟨Metric.ball 0 r, L', Metric.isOpen_ball, Metric.mem_ball_self hr, hsO, e1, hc, sm, famInv_isScSmooth_of hCt Metric.isOpen_ball (Metric.mem_ball_self hr) sm hc⟩

end Quadrant

end SFT.Fredholm
