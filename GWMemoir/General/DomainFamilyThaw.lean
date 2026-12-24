import GWMemoir.General.DomainFamilyInnerDiscs

/-!
# The frozen surface and the surfaces with the same unglued pairs

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, pp. 19–20.

Let `Y ≅ (S_{c₀}, k₀)`, and let `c` be near `c₀` with `c_x = 0` whenever `(c₀)_x = 0`.  Then `(S_c, k)` is
isomorphic to `(Y, K(k, c))`.

## Main results

* `FrozenBase.thaw`: the map `Y → S_c`; `FrozenBase.thaw_q`, `FrozenBase.thaw_of_free`;
  **`FrozenBase.exists_iso_thaw`**; `FrozenBase.eventually_thaw_sec`: its local lifts.
* `FrozenBase.K_congr`: `K(k, c)` depends only on `k` and the values of `c` at the frozen pairs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure

namespace FrozenBase

variable {m : ℕ} {X Y : NodalSurface m} {B : FrozenBase X Y} (T : TwistFamily B.𝒟 B.c₀)
  {c : PlumbingPar X} (hc : c.1 ∈ T.V) {p s : X.S} {k : AlmostComplexStructure E2 X.S} (hk : B.𝒟.AgreesOn k)

/-- The parameters which are zero where `c₀` is zero. -/
def IsFrozen (B : FrozenBase X Y) (c : PlumbingPar X) : Prop := ∀ x, B.c₀.at' x = 0 → c.at' x = 0

lemma IsFrozen.eq (h : B.IsFrozen c) : B.c₀.frozen c = c := by
  refine Subtype.ext (funext fun e => ?_)
  obtain ⟨x, rfl⟩ := exists_nodeOf e
  by_cases hx : B.c₀.at' x = 0
  · exact (PlumbingPar.frozen_of_eq hx).trans (h x hx).symm
  · exact PlumbingPar.frozen_of_ne hx

/-- **The map `Y → S_c`.** -/
def thaw (c : PlumbingPar X) (y : Y.S) : B.𝒟.Glued c := B.𝒟.proj c (T.Φ c.1 (B.exists_q y).choose)

include hc in
lemma thaw_q (h : B.IsFrozen c) (hp : p ∈ B.𝒟.dom B.c₀) : thaw T c (B.q p) = B.𝒟.proj c (T.Φ c.1 p) := by
  obtain ⟨h1, h2⟩ := (B.exists_q (B.q p)).choose_spec
  rw [thaw]
  set s := (B.exists_q (B.q p)).choose
  rcases (q_eq_iff h1 hp).1 h2 with e | ⟨x, hx⟩
  · rw [e]
  · exact ((TwistFamily.relAt_iff hc hx.1).2 hx).proj_eq

lemma thaw_of_free (hp : B.Free p) : thaw T c (B.q p) = B.𝒟.proj c p := by
  obtain ⟨h1, h2⟩ := (B.exists_q (B.q p)).choose_spec
  rw [thaw, eq_of_q_eq h1 hp h2, T.off _ _ hp]

include hc in
/-- **The surface `(S_c, k)` is isomorphic to `(Y, K(k, c))`** if `c` is zero where `c₀` is. -/
theorem exists_iso_thaw (h : B.IsFrozen c) : ∃ φ : (withJ Y (K T (⟨k, hk⟩, c))).Iso (B.𝒟.glueC c k hk),
    ∀ y, φ.φ y = thaw T c y := by
  have key : ∀ c' (_ : B.c₀.frozen c = c'), ∃ φ : (withJ Y (K T (⟨k, hk⟩, c))).Iso (B.𝒟.glueC c' k hk),
      ∀ p ∈ B.𝒟.dom B.c₀, φ.φ (B.q p) = B.𝒟.proj c' (T.Φ c.1 p) := by
    rintro _ rfl
    refine ⟨⟨toFrozen T hc, fun y => ?_, fun i => ?_, ?_⟩, fun p hp => toFrozen_q T hc hp⟩
    · obtain ⟨S, h1, h2⟩ := intertwines_toFrozen T hc hk y
      have h3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (toFrozen T hc) y = S := h1.mfderiv
      refine ContinuousLinearMap.ext fun v => ?_
      rw [h3]
      exact h2 v
    · change toFrozen T hc (Y.marked i) = B.𝒟.proj _ (X.marked i)
      rw [← B.q_marked i, toFrozen_q T hc (free_marked i).mem_dom, T.off _ _ (free_marked i)]
    · have hn : ∀ y : nodalPts Y, toFrozen T hc y.1 = B.𝒟.proj (B.c₀.frozen c) (B.up y).1 := fun y => by
        rw [← B.q_up y, toFrozen_q T hc (free_nodal (B.up_eq_zero y)).mem_dom, T.off _ _ (free_nodal (B.up_eq_zero y))]
      ext e
      constructor
      · rintro ⟨e, he, rfl⟩
        obtain ⟨y, hy⟩ := exists_nodeOf ⟨e, he⟩
        have h1 : e = s(y.1, (partner y).1) := by rw [← nodeOf_eq, hy]
        refine ⟨B.up y, PlumbingPar.frozen_of_eq (B.up_eq_zero y), ?_⟩
        rw [h1, Sym2.map_mk, ← up_partner (B := B) y]
        exact congrArg₂ (fun a b => s(a, b)) (hn y) (hn (partner y))
      · rintro ⟨x, h0, rfl⟩
        have hx : B.c₀.at' x = 0 := by
          by_contra hx
          rw [PlumbingPar.frozen_of_ne hx] at h0
          exact T.ne _ hc x hx h0
        obtain ⟨y, rfl⟩ := exists_eq_up hx
        refine ⟨s(y.1, (partner y).1), pair_mem y, ?_⟩
        rw [Sym2.map_mk, ← up_partner (B := B) y]
        exact congrArg₂ (fun a b => s(a, b)) (hn y) (hn (partner y))
  obtain ⟨φ, hφ⟩ := key c h.eq
  refine ⟨φ, fun y => ?_⟩
  obtain ⟨p, hp, rfl⟩ := B.exists_q y
  rw [hφ p hp, thaw_q T hc h hp]

include hc in
lemma apply_mem_dom (h : B.IsFrozen c) (hp : p ∈ B.𝒟.dom B.c₀) : T.Φ c.1 p ∈ B.𝒟.dom c := by
  have h1 := (apply_mem_dom_frozen T hc).2 hp
  rwa [h.eq] at h1

/-- The maps `Y → S_c` are given near a point of `Y` by `Φ_c ∘ sec`. -/
lemma eventually_thaw_sec (hp : p ∈ B.𝒟.dom B.c₀) : ∀ᶠ y in 𝓝 (B.q p), ∀ c : PlumbingPar X, c.1 ∈ T.V →
    B.IsFrozen c → T.Φ c.1 (B.sec hp y) ∈ B.𝒟.dom c ∧ B.𝒟.proj c (T.Φ c.1 (B.sec hp y)) = thaw T c y := by
  filter_upwards [eventually_sec hp, eventually_q_sec hp] with y h1 h2 c hc h
  refine ⟨apply_mem_dom T hc h h1.1, ?_⟩
  conv_rhs => rw [← h2]
  exact (thaw_q T hc h h1.1).symm

/-- `Φ_w` depends only on the values of `w` at the frozen pairs. -/
lemma twist_congr {w w' : X.nodes → ℂ} (hw : w ∈ T.V) (hw' : w' ∈ T.V)
    (h : ∀ x : nodalPts X, B.c₀.at' x ≠ 0 → w (nodeOf x) = w' (nodeOf x)) (p : X.S) : T.Φ w p = T.Φ w' p := by
  by_cases h1 : ∃ x, B.c₀.at' x ≠ 0 ∧ p ∈ B.𝒟.cdisk x 1
  · obtain ⟨x, hx, hpx⟩ := h1
    have h2 := T.disc w hw x p hx hpx
    have h3 := T.disc w' hw' x p hx hpx
    rw [h x hx, ← h3.2] at h2
    exact chart_injOn x h2.1.1 h3.1.1 h2.2
  · push Not at h1
    rw [T.off w p h1, T.off w' p h1]

/-- **`K(k, c)` depends only on `k` and the values of `c` at the frozen pairs.** -/
theorem K_congr {t t' : GluePar B.𝒟} (ht : t.2.1 ∈ T.V) (ht' : t'.2.1 ∈ T.V) (h1 : t.1.1 = t'.1.1)
    (h : ∀ x : nodalPts X, B.c₀.at' x ≠ 0 → t.2.at' x = t'.2.at' x) : K T t = K T t' := by
  refine acs_ext fun y => ?_
  obtain ⟨p, hp, rfl⟩ := B.exists_q y
  have h2 := (eventually_intertwines_sec T hp).self_of_nhds t ht
  have h3 := (eventually_intertwines_sec T hp).self_of_nhds t' ht'
  have e : (fun y => T.Φ t.2.1 (B.sec hp y)) = fun y => T.Φ t'.2.1 (B.sec hp y) :=
    funext fun y => twist_congr T ht ht' h _
  rw [e, h1] at h2
  exact h2.unique h3 (immersive_twist_sec T hp _)

end FrozenBase

end GWMemoir.General
