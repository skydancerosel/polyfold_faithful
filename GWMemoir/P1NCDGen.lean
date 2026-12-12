import GWMemoir.GlueProp423Lin

/-!
# The linearization at the centre of a filled section `g(x) + h(a, x)` on `ℂ ⊕ E`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118): the linearization of the filled section at a smooth point.  This file computes the
sc-derivative at `0` of maps between sc-Banach spaces of the shapes met in a chart with one
gluing parameter.

* `p1ncd_hasFDerivAt`, **`p1ncd_scDeriv_eq`**: on an open set the sc-derivative at a point of
  level `1` is determined by the derivative of `f` on level `1`;
* **`p1ncd_scDeriv_lin_comp`**: for `g = L + P ∘ q ∘ R` near `0`, with sc-operators `L`, `P`,
  `R` and `q` of class sc¹ near `0`, `Dg(0) = L + P ∘ Dq(0) ∘ R`;
* **`p1ncd_scDeriv_snd_zero`**: if `h(0, x) = 0` for all `x`, then `Dh(0)(0, v) = 0`;
* `p1ncd_hasDerivAt_fst`, **`p1ncd_scDeriv_fst`**: `Dh(0)(b, 0)` is the derivative at `t = 0`
  of `t ↦ h(t b, 0)`;
* **`p1ncd_scDeriv_fill`**: for `f(a, x) = g(x) + h(a, x)` on `{|a| < r} × W`, with
  `h(0, ·) = 0` and `t ↦ h(t b, 0)` of derivative `0` at `t = 0` for every `b`,
  `Df(0)(a, v) = Dg(0) v`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

variable {E F : ScBanach}

/-- On an open set, an sc¹ map composed with the inclusion of level `1` is differentiable at
every point of level `1`, with derivative the sc-derivative composed with the inclusion. -/
lemma p1ncd_hasFDerivAt {U : Set (E 0)} (hU : IsOpen U) {f : E 0 → F 0} (hf : IsSc1 U f)
    {x : E 1} (hx : x ∈ E.lvlSet U 1) :
    HasFDerivAt (f ∘ E.toBase 1) ((scDeriv U f x).comp (E.toBase 1)) x :=
  (hf.isSc1With_scDeriv.hasFDerivWithinAt x hx).hasFDerivAt
    ((E.isOpen_lvlSet hU 1).mem_nhds hx)

/-- **The sc-derivative on an open set is determined on level `1`.** -/
theorem p1ncd_scDeriv_eq {U : Set (E 0)} (hU : IsOpen U) {f : E 0 → F 0} (hf : IsSc1 U f)
    {x : E 1} (hx : x ∈ E.lvlSet U 1) {L : E 0 →L[ℝ] F 0}
    (h : HasFDerivAt (f ∘ E.toBase 1) (L.comp (E.toBase 1)) x) : scDeriv U f x = L := by
  have h1 := (p1ncd_hasFDerivAt hU hf hx).unique h
  have hd : Dense (Submodule.span ℝ (range (E.toBase 1)) : Set (E 0)) :=
    Dense.mono Submodule.subset_span (E.denseRange_inclK 0 1)
  refine ContinuousLinearMap.ext_on hd ?_
  rintro _ ⟨y, rfl⟩
  exact congrArg (fun L' : E 1 →L[ℝ] F 0 => L' y) h1

lemma p1ncd_zero_mem_lvlSet {U : Set (E 0)} (h0 : (0 : E 0) ∈ U) :
    (0 : E 1) ∈ E.lvlSet U 1 := by
  rw [ScBanach.mem_lvlSet, map_zero]; exact h0

/-- **The linearization of `L + P ∘ q ∘ R` at `0`**: for sc-operators `L : E → F`, `R : E → S`,
`P : T → F` and a map `q` of class sc¹ on an open `V ∋ 0`, a map `g` of class sc¹ on an open
`W ∋ 0` with `g = L + P ∘ q ∘ R` on `W` has `Dg(0) = L + P ∘ Dq(0) ∘ R`. -/
theorem p1ncd_scDeriv_lin_comp {S T : ScBanach} {W : Set (E 0)} (hW : IsOpen W)
    (h0 : (0 : E 0) ∈ W) {V : Set (S 0)} (hV : IsOpen V) (hV0 : (0 : S 0) ∈ V)
    {g : E 0 → F 0} (hg : IsSc1 W g) {q : S 0 → T 0} (hq : IsSc1 V q)
    (L : ScOperator E F) (R : ScOperator E S) (P : ScOperator T F)
    (heq : ∀ x ∈ W, g x = L 0 x + P 0 (q (R 0 x))) :
    scDeriv W g (0 : E 1) = L 0 + (P 0).comp ((scDeriv V q (0 : S 1)).comp (R 0)) := by
  refine p1ncd_scDeriv_eq hW hg (p1ncd_zero_mem_lvlSet h0) ?_
  have hq' : HasFDerivAt (q ∘ S.toBase 1) ((scDeriv V q (0 : S 1)).comp (S.toBase 1))
      (R 1 (0 : E 1)) := by
    rw [map_zero]; exact p1ncd_hasFDerivAt hV hq (p1ncd_zero_mem_lvlSet hV0)
  have h1 := hq'.comp (0 : E 1) (R 1).hasFDerivAt
  have h2 := (P 0).hasFDerivAt.comp (0 : E 1) h1
  have h3 := ((L 0).comp (E.toBase 1)).hasFDerivAt (x := (0 : E 1))
  have h4 := h3.add h2
  have hD : (L 0).comp (E.toBase 1) +
      (P 0).comp (((scDeriv V q (0 : S 1)).comp (S.toBase 1)).comp (R 1)) =
      (L 0 + (P 0).comp ((scDeriv V q (0 : S 1)).comp (R 0))).comp (E.toBase 1) := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, R.toBase_comm]
  rw [hD] at h4
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [(E.isOpen_lvlSet hW 1).mem_nhds (p1ncd_zero_mem_lvlSet h0)] with x hx
  change g (E.toBase 1 x) = L 0 (E.toBase 1 x) + P 0 (q (S.toBase 1 (R 1 x)))
  rw [R.toBase_comm]
  exact heq _ hx

section Fam

variable {r : ℝ} {h : (linFamDom E) 0 → F 0}

lemma p1ncd_zero_mem_linFamU (hr : 0 < r) :
    (0 : (linFamDom E) 1) ∈ (linFamDom E).lvlSet (linFamU E r) 1 := by
  rw [mem_lvlSet_linFamU]
  change ‖(0 : ℂ)‖ < r
  rw [norm_zero]; exact hr

/-- **The derivative along `0 ⊕ E` of a map vanishing on `0 ⊕ E`**: if `h(0, x) = 0` for all
`x`, then `Dh(0)(0, v) = 0`. -/
theorem p1ncd_scDeriv_snd_zero (hr : 0 < r) (hh : IsSc1 (linFamU E r) h)
    (hz : ∀ x : E 0, h ((0 : ℂ), x) = 0) (v : E 0) :
    scDeriv (linFamU E r) h (0 : (linFamDom E) 1) ((0 : ℂ), v) = 0 := by
  set D := scDeriv (linFamU E r) h (0 : (linFamDom E) 1)
  have hk : ∀ k : E 1, D ((0 : ℂ), E.toBase 1 k) = 0 := fun k => by
    have h1 := hasDerivAt_line (p1ncd_hasFDerivAt isOpen_linFamU hh (p1ncd_zero_mem_linFamU hr))
      (((0 : ℂ), k) : (linFamDom E) 1)
    have e : (fun t : ℝ => (h ∘ (linFamDom E).toBase 1) (0 + t • (((0 : ℂ), k) :
        (linFamDom E) 1))) = fun _ : ℝ => (0 : F 0) := by
      funext t
      rw [Function.comp_apply, zero_add, map_smul, linFamDom_toBase]
      change h (t • ((0 : ℂ), E.toBase 1 k)) = 0
      rw [Prod.smul_mk, smul_zero]
      exact hz _
    rw [e] at h1
    have := h1.unique (hasDerivAt_const (0 : ℝ) (0 : F 0))
    rw [ContinuousLinearMap.comp_apply, linFamDom_toBase] at this
    exact this
  have hd : DenseRange (E.toBase 1) := E.denseRange_inclK 0 1
  have := hd.equalizer (g := fun w => D ((0 : ℂ), w)) (h := fun _ => (0 : F 0))
    (D.continuous.comp (Continuous.prodMk continuous_const continuous_id))
    continuous_const (funext hk)
  exact congrFun this v

/-- The curve `t ↦ h(t b, 0)` has the derivative `Dh(0)(b, 0)` at `t = 0`. -/
theorem p1ncd_hasDerivAt_fst (hr : 0 < r) (hh : IsSc1 (linFamU E r) h) (b : ℂ) :
    HasDerivAt (fun t : ℝ => h ((t : ℂ) * b, (0 : E 0)))
      (scDeriv (linFamU E r) h (0 : (linFamDom E) 1) (b, (0 : E 0))) 0 := by
  have h1 := hasDerivAt_line (p1ncd_hasFDerivAt isOpen_linFamU hh (p1ncd_zero_mem_linFamU hr))
    ((b, 0) : (linFamDom E) 1)
  have e : (fun t : ℝ => (h ∘ (linFamDom E).toBase 1) (0 + t • ((b, 0) :
      (linFamDom E) 1))) = fun t : ℝ => h ((t : ℂ) * b, (0 : E 0)) := by
    funext t
    rw [Function.comp_apply, zero_add, map_smul, linFamDom_toBase, map_zero]
    change h (t • (b, (0 : E 0))) = _
    rw [Prod.smul_mk, smul_zero, Complex.real_smul]
  rw [e, ContinuousLinearMap.comp_apply, linFamDom_toBase, map_zero] at h1
  exact h1

/-- **The derivative along `ℂ ⊕ 0`**: `Dh(0)(b, 0)` is the derivative at `t = 0` of
`t ↦ h(t b, 0)`. -/
theorem p1ncd_scDeriv_fst (hr : 0 < r) (hh : IsSc1 (linFamU E r) h) (b : ℂ) {d : F 0}
    (hd : HasDerivAt (fun t : ℝ => h ((t : ℂ) * b, (0 : E 0))) d 0) :
    scDeriv (linFamU E r) h (0 : (linFamDom E) 1) (b, (0 : E 0)) = d :=
  (p1ncd_hasDerivAt_fst hr hh b).unique hd

/-- **The linearization at the centre of `f(a, x) = g(x) + h(a, x)`**: let `g` be of class sc¹
on an open `W ∋ 0` of `E`, `h` of class sc¹ on `{|a| < r}`, with `h(0, x) = 0` for all `x` and
`t ↦ h(t b, 0)` of derivative `0` at `t = 0` for every `b ∈ ℂ`, and let `f` be of class sc¹ on
`{|a| < r} × W` with `f(a, x) = g(x) + h(a, x)` there.  Then `Df(0)(a, v) = Dg(0) v`. -/
theorem p1ncd_scDeriv_fill (hr : 0 < r) {W : Set (E 0)} (hW : IsOpen W) (h0 : (0 : E 0) ∈ W)
    {g : E 0 → F 0} (hg : IsSc1 W g) (hh : IsSc1 (linFamU E r) h)
    (hz : ∀ x : E 0, h ((0 : ℂ), x) = 0)
    (hfl : ∀ b : ℂ, HasDerivAt (fun t : ℝ => h ((t : ℂ) * b, (0 : E 0))) 0 0)
    {f : (linFamDom E) 0 → F 0} (hf : IsSc1 (linFamU E r ∩ {p | p.2 ∈ W}) f)
    (heq : ∀ p ∈ linFamU E r ∩ {p : (linFamDom E) 0 | p.2 ∈ W}, f p = g p.2 + h p)
    (hx0 : (0 : (linFamDom E) 1) ∈ (linFamDom E).lvlSet (linFamU E r ∩ {p | p.2 ∈ W}) 1)
    (p : (linFamDom E) 0) :
    scDeriv (linFamU E r ∩ {p | p.2 ∈ W}) f (0 : (linFamDom E) 1) p =
      scDeriv W g (0 : E 1) p.2 := by
  have hUo : IsOpen (linFamU E r ∩ {p : (linFamDom E) 0 | p.2 ∈ W}) :=
    isOpen_linFamU.inter (hW.preimage continuous_snd)
  set sn1 : (linFamDom E) 1 →L[ℝ] E 1 := ContinuousLinearMap.snd ℝ ℂ (E 1) with hsn1
  set sn0 : (linFamDom E) 0 →L[ℝ] E 0 := ContinuousLinearMap.snd ℝ ℂ (E 0) with hsn0
  have hg' : HasFDerivAt (g ∘ E.toBase 1) ((scDeriv W g (0 : E 1)).comp (E.toBase 1))
      (sn1 (0 : (linFamDom E) 1)) := by
    rw [map_zero]; exact p1ncd_hasFDerivAt hW hg (p1ncd_zero_mem_lvlSet h0)
  have h1 := hg'.comp (0 : (linFamDom E) 1) sn1.hasFDerivAt
  have h2 := p1ncd_hasFDerivAt isOpen_linFamU hh (p1ncd_zero_mem_linFamU hr)
  have h3 := h1.add h2
  have hD : ((scDeriv W g (0 : E 1)).comp (E.toBase 1)).comp sn1 +
      (scDeriv (linFamU E r) h (0 : (linFamDom E) 1)).comp ((linFamDom E).toBase 1) =
      ((scDeriv W g (0 : E 1)).comp sn0 +
        scDeriv (linFamU E r) h (0 : (linFamDom E) 1)).comp ((linFamDom E).toBase 1) := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply]
    rw [linFamDom_toBase]
    rfl
  rw [hD] at h3
  have h4 : HasFDerivAt (f ∘ (linFamDom E).toBase 1)
      (((scDeriv W g (0 : E 1)).comp sn0 +
        scDeriv (linFamU E r) h (0 : (linFamDom E) 1)).comp ((linFamDom E).toBase 1))
      (0 : (linFamDom E) 1) := by
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [((linFamDom E).isOpen_lvlSet hUo 1).mem_nhds hx0] with x hx
    have e := heq _ hx
    rw [linFamDom_toBase] at e
    change f ((linFamDom E).toBase 1 x) = g (E.toBase 1 x.2) + h ((linFamDom E).toBase 1 x)
    rw [linFamDom_toBase]
    exact e
  rw [p1ncd_scDeriv_eq hUo hf hx0 h4]
  have e : p = ((0 : ℂ), p.2) + (p.1, (0 : E 0)) := by ext <;> simp
  change scDeriv W g (0 : E 1) p.2 + scDeriv (linFamU E r) h (0 : (linFamDom E) 1) p = _
  conv_lhs =>
    rw [e, map_add, p1ncd_scDeriv_snd_zero hr hh hz, p1ncd_scDeriv_fst hr hh p.1 (hfl p.1)]
  simp

end Fam

end GWMemoir
