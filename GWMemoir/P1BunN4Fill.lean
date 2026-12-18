import GWMemoir.P1BunN4Fib

/-!
# The filler of `f′` over a tree chart at a parameter `a ≠ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.8 (p. 104),
Proposition 4.15 (p. 107) and (4.18) (p. 116), with Theorems 2.49 and 2.50 (pp. 50–52), read
through the 2021 book, Definition 3.1.4 (3) (fillers), for genus `0`, `Q = ℙ¹ = S²`, `J = jStd`,
on a chart `C : NTChart T c` on a tree of round spheres, the forms family `ρ_a = p1b3Fam C` and
the filled section `f′ = ntFillG C hcap e`.

## The linearization along `0 ⊕ E_c`

On the domain of the patching, at a fixed parameter `a`, the node reading of `f′` is affine in
`x` (`GWMemoir.ntFillG_I2`):

  `Q₂ⱼ f′(a, x + k) = Q₂ⱼ f′(a, x) + T⁽ʲ⁾_{aⱼ} R₂ⱼ k − K₂ⱼ k`   (`p1b4_Q₂_add`).

So at a smooth point `y` of the domain, the linearization `L w` of `v ↦ f′(v + y)` on `(0, w)` has
`Q₂ⱼ L w = T⁽ʲ⁾_{aⱼ} R₂ⱼ w − K₂ⱼ w` (`p1b4_scDeriv_snd`, `p1b4_Q₂_lin`), and for `aⱼ ≠ 0`, by
(4.18) on the whole line and since `K₂ⱼ w` has no neck rows,

  `⊖̂_{aⱼ}(Q₂ⱼ L w) = ∂̄₀ ⊖_{aⱼ}(R₂ⱼ w)`   (`p1b4_anti_lin`).

The term `D eⱼ` and the term taken off in `f′` do not enter the linearization.

## The filler

`[1 − ρ_a] L = τ_a L` maps `ker π_a` into `ker ρ_a`.

* injective: if `τ_a L w = 0`, then `Θ⁽ʲ⁾_{aⱼ} Q₂ⱼ L w = 0`, so `∂̄₀ ⊖_{aⱼ}(R₂ⱼ w) = 0` at every
  node with `aⱼ ≠ 0`, so the anti-gluing parts of `w` vanish (Proposition 4.15,
  `GWMemoir.p1b4_phi_eq_zero`) and `w = π_a w = 0`;
* onto: for `ζ ∈ ker ρ_a`, at every node with `aⱼ ≠ 0` Proposition 4.15 (`cyl_dbar_iso_C`) gives
  `X⁽ʲ⁾ = (c', W)` with `∂̄₀ X⁽ʲ⁾ = ⊖̂_{aⱼ}(Q₂ⱼ ζ)(· + R/2)`; Theorem 2.49 (`Neck.phi_psi`) gives
  pairs with anti-gluing parts `(c'_k, W_k(· − R/2))`; their reinsertion `v` and `w = v − π_a v`
  have these anti-gluing parts at `j`, so `∂̄₀ ⊖_{aⱼ}(R₂ⱼ w) = ⊖̂_{aⱼ}(Q₂ⱼ ζ)`, and
  `Θ⁽ʲ⁾ Q₂ⱼ L w = Θ⁽ʲ⁾ Q₂ⱼ ζ` at every node; hence `τ_a L w = τ_a ζ = ζ`.

**`p1b4_filler`**: `P1B3Filler` holds at every smooth point of `O` (for `a = 0` as well), with
no condition on `e`; with the open mapping theorem the bijection is a topological linear
isomorphism.  The field `coord` is in `GWMemoir.P1BunN4Coord`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist isCutoff_stdCutoff Van van_add van_neg shH reflH mulHL)

/-! ## 1. The linearization along `0 ⊕ X` of a map affine in the second coordinate -/

section Deriv

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {X F : ScBanach} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The linearization along `0 ⊕ X` of a map whose image under `Q` is affine along the second
coordinate**: if `Q f(x₁, x₂ + k) = Q f(x₁, x₂) + L k` near the level-`1` point `x`, then
`Q (Df(x)(0, h)) = L h`. -/
theorem p1b4_scDeriv_snd {U : Set ((parDom V X) 0)} (hU : IsOpen U)
    {f : (parDom V X) 0 → F 0} (hf : IsSc1 U f) (Q : F 0 →L[ℝ] G) (L : X 0 →L[ℝ] G)
    {x : (parDom V X) 1} (hx : x ∈ (parDom V X).lvlSet U 1)
    (hQ : ∀ k : X 0, ((x.1, X.toBase 1 x.2 + k) : (parDom V X) 0) ∈ U →
      Q (f (x.1, X.toBase 1 x.2 + k)) = Q (f (x.1, X.toBase 1 x.2)) + L k) (h : X 0) :
    Q (scDeriv U f x ((0 : V), h)) = L h := by
  set D := scDeriv U f x
  have hfd : HasFDerivAt (f ∘ (parDom V X).toBase 1) (D.comp ((parDom V X).toBase 1)) x :=
    p1ncd_hasFDerivAt hU hf hx
  have hxU : (parDom V X).toBase 1 x ∈ U := hx
  have hk : ∀ k : X 1, Q (D ((0 : V), X.toBase 1 k)) = L (X.toBase 1 k) := fun k => by
    have h1 := hasDerivAt_line hfd (((0 : V), k) : (parDom V X) 1)
    have h2 := Q.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have e : ∀ t : ℝ, (parDom V X).toBase 1 (x + t • (((0 : V), k) : (parDom V X) 1)) =
        ((x.1, X.toBase 1 x.2 + t • X.toBase 1 k) : (parDom V X) 0) := fun t => by
      rw [parDom_toBase]
      refine Prod.ext ?_ ?_
      · change x.1 + t • (0 : V) = x.1
        rw [smul_zero, add_zero]
      · change X.toBase 1 (x.2 + t • k) = _
        rw [map_add, map_smul]
    have hc : Continuous fun t : ℝ =>
        (parDom V X).toBase 1 (x + t • (((0 : V), k) : (parDom V X) 1)) :=
      ((parDom V X).toBase 1).continuous.comp (continuous_const.add
        (continuous_id.smul continuous_const))
    have hopen : ∀ᶠ t in 𝓝 (0 : ℝ),
        (parDom V X).toBase 1 (x + t • (((0 : V), k) : (parDom V X) 1)) ∈ U :=
      hc.continuousAt.preimage_mem_nhds (by rw [zero_smul, add_zero]; exact hU.mem_nhds hxU)
    have hev : (fun t : ℝ => Q (f (x.1, X.toBase 1 x.2)) + t • L (X.toBase 1 k)) =ᶠ[𝓝 0]
        (⇑Q ∘ fun t : ℝ => (f ∘ (parDom V X).toBase 1)
          (x + t • (((0 : V), k) : (parDom V X) 1))) := by
      filter_upwards [hopen] with t ht
      rw [e] at ht
      simp only [Function.comp_apply]
      rw [e, hQ _ ht, map_smul]
    have h3 := h2.congr_of_eventuallyEq hev
    have h4 : HasDerivAt (fun t : ℝ => Q (f (x.1, X.toBase 1 x.2)) + t • L (X.toBase 1 k))
        (L (X.toBase 1 k)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (L (X.toBase 1 k))).const_add
        (Q (f (x.1, X.toBase 1 x.2)))
    have h5 := h3.unique h4
    rw [ContinuousLinearMap.comp_apply, parDom_toBase] at h5
    exact h5
  have hd : DenseRange (X.toBase 1) := X.denseRange_inclK 0 1
  have := hd.equalizer (g := fun h => Q (D ((0 : V), h))) (h := fun h => L h)
    (Q.continuous.comp (D.continuous.comp (Continuous.prodMk continuous_const continuous_id)))
    L.continuous (funext hk)
  exact congrFun this h

end Deriv

/-! ## 2. The node reading of `f′` is affine in `x` -/

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)

local notation "VV" => Fin T.k → ℂ
local notation "EU" => ntEuSc C
local notation "SC" => sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)
local notation "FC" => fibreSc jStd C.A C.δ C.h0 C.hmono (ntRegFD C)
local notation "vl" => valCLM (2 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0)

set_option quotPrecheck false in
local notation "TT" j => (ntFiMod C j).M.T

lemma p1b4_shH_neg_self {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (c : ℝ) (u : H k hd) :
    shH (-c) 0 (shH c 0 u) = u := by
  rw [Neck.shH_comp_shH, neg_add_cancel, add_zero, Neck.shH_zero_zero]

lemma p1b4_shH_self_neg {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (c : ℝ) (u : H k hd) :
    shH c 0 (shH (-c) 0 u) = u := by
  rw [Neck.shH_comp_shH, add_neg_cancel, add_zero, Neck.shH_zero_zero]

section Affine

variable (hcap : NTNodeDiscs c)

set_option quotPrecheck false in
local notation "WW" => {x : (ntEuSc C) 0 | ‖x‖ < ntPtdRad C hcap}

/-- **The node reading of `f′` is affine in `x` at a fixed parameter**: on the domain of the
patching, under `NTCapBall`,
`Q₂ⱼ f′(a, x + k) = Q₂ⱼ f′(a, x) + (T⁽ʲ⁾_{aⱼ} R₂ⱼ k − K₂ⱼ k)`. -/
theorem p1b4_Q₂_add (hb : NTCapBall C (ntPtdRad C hcap)) (e : Fin T.k → SC 0) (j : Fin T.k)
    {p : (parDom VV EU) 0} (hp : p ∈ ppDom VV EU (ntA0 C) WW) (k : EU 0)
    (hpk : ((p.1, p.2 + k) : (parDom VV EU) 0) ∈ ppDom VV EU (ntA0 C) WW) :
    ntRegQ₂ C j 0 (ntFillG C hcap e (p.1, p.2 + k)) = ntRegQ₂ C j 0 (ntFillG C hcap e p) +
      ((TT j) (p.1 j) 0 (ntFiDn C j 0 k) - (ntPtdK₂j C j).toScOperator 0 k) := by
  have h1 := ntFillG_I2 C hcap hb e j hp
  have h2 := ntFillG_I2 C hcap hb e j hpk
  change (TT j) (p.1 j) 0 (e j + ntFiDn C j 0 (p.2 + k)) -
      ntThJ C j (p.1 j, (TT j) (p.1 j) 0 (e j)) =
    ntRegQ₂ C j 0 (ntFillG C hcap e (p.1, p.2 + k)) + (ntPtdK₂j C j).toScOperator 0 (p.2 + k) +
      (TT j) 0 0 (e j) at h2
  calc ntRegQ₂ C j 0 (ntFillG C hcap e (p.1, p.2 + k))
      = ((TT j) (p.1 j) 0 (e j + ntFiDn C j 0 (p.2 + k)) -
          ntThJ C j (p.1 j, (TT j) (p.1 j) 0 (e j))) -
          (ntPtdK₂j C j).toScOperator 0 (p.2 + k) - (TT j) 0 0 (e j) := by rw [h2]; abel
    _ = (((TT j) (p.1 j) 0 (e j + ntFiDn C j 0 p.2) -
          ntThJ C j (p.1 j, (TT j) (p.1 j) 0 (e j))) -
          (ntPtdK₂j C j).toScOperator 0 p.2 - (TT j) 0 0 (e j)) +
        ((TT j) (p.1 j) 0 (ntFiDn C j 0 k) - (ntPtdK₂j C j).toScOperator 0 k) := by
          simp only [map_add]; abel
    _ = _ := by rw [h1]; abel

end Affine

/-! ## 3. The linearization at a smooth point -/

section Lin

variable (hcap : NTNodeDiscs c) {r : ℝ} (hrR : r ≤ ntIdxRad C hcap)

set_option hygiene false in
local notation "DD" => p1b3DB C hcap hrR

/-- The domain of the base retraction lies in the domain of the patching. -/
lemma p1b4_U_sub : (DD).r.U ⊆ ppDom VV EU (ntA0 C) {x : (ntEuSc C) 0 | ‖x‖ < ntPtdRad C hcap} :=
  fun _ hp => ⟨(p1b3_U_sub C hcap hrR hp).1,
    ((p1b3_U_sub C hcap hrR hp).2 : _ < _).trans_le (ntIdxRad_le C hcap)⟩

/-- **The node reading of the linearization along `0 ⊕ E_c`**: at a point `y` of the domain of
the base retraction with smooth `y`,
`Q₂ⱼ D(f′(· + y))(0)(0, w) = T⁽ʲ⁾_{y₁ⱼ} R₂ⱼ w − K₂ⱼ w`. -/
theorem p1b4_Q₂_lin (hb : NTCapBall C (ntPtdRad C hcap)) {e : Fin T.k → SC 0}
    (hg : IsScSmooth (DD).r.U (ntFillG C hcap e)) {y : (parDom VV EU) 0} (hyU : y ∈ (DD).r.U)
    (hys : y ∈ (parDom VV EU).smooth) (j : Fin T.k) (w : EU 0) :
    ntRegQ₂ C j 0 (scDeriv ((fun v => v + y) ⁻¹' (DD).r.U)
        (fun v => ntFillG C hcap e (v + y)) 0 (((0 : VV), w) : (parDom VV EU) 0)) =
      (TT j) (y.1 j) 0 (ntFiDn C j 0 w) - (ntPtdK₂j C j).toScOperator 0 w := by
  have hUeo : IsOpen ((fun v : (parDom VV EU) 0 => v + y) ⁻¹' (DD).r.U) :=
    (DD).isOpen.preimage (continuous_id.add continuous_const)
  have hUeD : IsScDomain (parDom VV EU) ((fun v : (parDom VV EU) 0 => v + y) ⁻¹' (DD).r.U) :=
    (relOpen_of_isOpen hUeo).isScDomain
  have hG : IsScSmooth ((fun v : (parDom VV EU) 0 => v + y) ⁻¹' (DD).r.U)
      fun v => ntFillG C hcap e (v + y) :=
    IsScSmooth.comp hUeD (DD).r.isScDomain hg (isScSmooth_add_const hys hUeD) fun _ hv => hv
  have h0 : (0 : (parDom VV EU) 0) ∈ (fun v : (parDom VV EU) 0 => v + y) ⁻¹' (DD).r.U := by
    change (0 : (parDom VV EU) 0) + y ∈ (DD).r.U
    rw [zero_add]; exact hyU
  have hx : (0 : (parDom VV EU) 1) ∈
      (parDom VV EU).lvlSet ((fun v : (parDom VV EU) 0 => v + y) ⁻¹' (DD).r.U) 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have hsub := p1b4_U_sub C hcap hrR
  refine p1b4_scDeriv_snd hUeo hG.isSc1 (ntRegQ₂ C j 0)
    (((TT j) (y.1 j) 0).comp (ntFiDn C j 0) - (ntPtdK₂j C j).toScOperator 0) hx
    (fun k hk => ?_) w
  have e1 : ((((0 : (parDom VV EU) 1).1, (ntEuSc C).toBase 1 (0 : (parDom VV EU) 1).2 + k) :
      (parDom VV EU) 0) + y) = ((y.1, y.2 + k) : (parDom VV EU) 0) := by
    refine Prod.ext ?_ ?_
    · change (0 : VV) + y.1 = y.1
      rw [zero_add]
    · change (ntEuSc C).toBase 1 0 + k + y.2 = y.2 + k
      rw [map_zero, zero_add, add_comm]
  have e2 : ((((0 : (parDom VV EU) 1).1, (ntEuSc C).toBase 1 (0 : (parDom VV EU) 1).2) :
      (parDom VV EU) 0) + y) = y := by
    refine Prod.ext ?_ ?_
    · change (0 : VV) + y.1 = y.1
      rw [zero_add]
    · change (ntEuSc C).toBase 1 0 + y.2 = y.2
      rw [map_zero, zero_add]
  have hk' : ((y.1, y.2 + k) : (parDom VV EU) 0) ∈ (DD).r.U := by
    have := hk
    change _ + y ∈ (DD).r.U at this
    rwa [e1] at this
  change ntRegQ₂ C j 0 (ntFillG C hcap e (_ + y)) = ntRegQ₂ C j 0 (ntFillG C hcap e (_ + y)) + _
  rw [e1, e2, p1b4_Q₂_add C hcap hb e j (hsub hyU) k (hsub hk')]
  rfl

end Lin

/-! ## 4. The filler -/

section Filler

variable (hcap : NTNodeDiscs c) {r : ℝ} (hrR : r ≤ ntIdxRad C hcap)

set_option hygiene false in
local notation "DD" => p1b3DB C hcap hrR

/-- **`⊖̂ K₂ⱼ x = 0`**: the commutator term has no neck rows. -/
lemma p1b4_K₂_anti (j : Fin T.k) (x : EU 0) (b : ℂ) (k : Fin (finrank ℝ E2)) :
    ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength b) (glTwist b) (ntNodeX C.A j)
      (ntNodeY C.A j) 0 k ((ntPtdK₂j C j).toScOperator 0 x).1 = 0 := by
  have h0 : ∀ (o : Fin C.A.nn) (I : Set ℝ),
      Van I (vl ((((ntPtdK₂j C j).toScOperator 0 x).1).2 (o, k))) := fun o I => by
    have e : vl ((((ntPtdK₂j C j).toScOperator 0 x).1).2 (o, k)) = 0 := by
      rw [ntK₂j_neck_zero]; exact map_zero _
    rw [e]; exact Neck.van_zero _
  exact Neck.eq_zero_of_van_univ (ntg1_hat_anti_of_near C.δ C.h0 C.hmono (glLength b)
    (glTwist b) (ntNodeX C.A j) (ntNodeY C.A j) (s₁ := glLength b / 2 - 1) (by linarith) _ k
    (h0 _ _) (h0 _ _)).2

/-- `⊖̂_a(T⁽ʲ⁾_a h) = ∂̄₀ ⊖_a h` for `0 < |a| < r⁽ʲ⁾`, `R ≥ 4`. -/
lemma p1b4_T_anti (j : Fin T.k) {a : ℂ} (ha : a ≠ 0) (ha0 : ‖a‖ < (ntFiMod C j).r)
    (hR : 4 ≤ glLength a) (h : SC 0) (k : Fin (finrank ℝ E2)) :
    ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a) (ntNodeX C.A j)
        (ntNodeY C.A j) 0 k ((TT j) a 0 h).1 =
      ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength a) (glTwist a)
        (ntNodeX C.A j) (ntNodeY C.A j) 0 (jStd.J (pt 2 : S2)) k h.1 :=
  sub_eq_zero.1 (Neck.eq_zero_of_van_univ (nt_node_anti_univ C j ha ha0 hR h k))

/-- **`⊖̂_{aⱼ}(Q₂ⱼ L w) = ∂̄₀ ⊖_{aⱼ}(R₂ⱼ w)`** for the linearization `L` of `f′(· + y)` along
`0 ⊕ E_c`, at a node with `0 < |aⱼ|`, `‖a‖ < a₁`. -/
theorem p1b4_anti_lin (hb : NTCapBall C (ntPtdRad C hcap)) {e : Fin T.k → SC 0}
    (hg : IsScSmooth (DD).r.U (ntFillG C hcap e)) {y : (parDom VV EU) 0} (hyU : y ∈ (DD).r.U)
    (hys : y ∈ (parDom VV EU).smooth) (ha1 : ‖y.1‖ < ntSpA1 C) {j : Fin T.k} (hj : y.1 j ≠ 0)
    (w : EU 0) (k : Fin (finrank ℝ E2)) :
    ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (y.1 j)) (glTwist (y.1 j))
        (ntNodeX C.A j) (ntNodeY C.A j) 0 k
        (ntRegQ₂ C j 0 (scDeriv ((fun v => v + y) ⁻¹' (DD).r.U)
          (fun v => ntFillG C hcap e (v + y)) 0 (((0 : VV), w) : (parDom VV EU) 0))).1 =
      ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (y.1 j))
        (glTwist (y.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 (jStd.J (pt 2 : S2)) k
        (ntFiDn C j 0 w).1 := by
  have hyp := p1b4_U_sub C hcap hrR hyU
  have ha0 : ‖y.1 j‖ < (ntFiMod C j).r :=
    ((norm_le_pi_norm y.1 j).trans_lt hyp.1).trans_le (ntA0_le C j)
  rw [p1b4_Q₂_lin C hcap hrR hb hg hyU hys j w, ntFJ_val_sub C j, map_sub,
    p1b4_K₂_anti C j w, sub_zero]
  exact p1b4_T_anti C j hj ha0 (p1b4_len C ha1 hj) _ k

/-- **The filler of `f′` at a smooth point of `O`** (the memoir's argument for (3) of a filler,
Proposition 4.15 with (4.18) and Theorem 2.49): `w ↦ [1 − ρ_{y₁}] D(f′(· + y))(0)(0, w)` is a
topological linear isomorphism `ker π_{y₁} → ker ρ_{y₁}`, under `NTCapBall`, for every smooth
point `e`. -/
theorem p1b4_filler (hb : NTCapBall C (ntPtdRad C hcap)) {e : Fin T.k → SC 0}
    (hg : IsScSmooth (DD).r.U (ntFillG C hcap e)) {y : (parDom VV EU) 0}
    (hyO : y ∈ p1b3O C r) (hys : y ∈ (parDom VV EU).smooth) :
    P1B3Filler (p1b3Spl C) (p1b3Fam C) (DD).r.U (ntFillG C hcap e) y := by
  have hyU : y ∈ (DD).r.U := p1bg_mem_O_U (DD) hyO
  obtain ⟨⟨hyV, -⟩, -⟩ := hyO
  have ha1 : ‖y.1‖ < ntSpA1 C := (hyV : ‖y.1‖ < p1b3A C).trans_le (min_le_left _ _)
  have hyp := p1b4_U_sub C hcap hrR hyU
  have hrj : ∀ j, ‖y.1 j‖ < (ntFiMod C j).r := fun j =>
    ((norm_le_pi_norm y.1 j).trans_lt hyp.1).trans_le (ntA0_le C j)
  set L : EU 0 →L[ℝ] (ntFib C) 0 := (scDeriv ((fun v => v + y) ⁻¹' (DD).r.U)
    (fun v => ntFillG C hcap e (v + y)) (0 : (parDom VV EU) 1)).comp
      (ContinuousLinearMap.inr ℝ VV (EU 0)) with hL
  have hAL : ∀ j, y.1 j ≠ 0 → ∀ w k,
      ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (y.1 j)) (glTwist (y.1 j))
        (ntNodeX C.A j) (ntNodeY C.A j) 0 k (ntRegQ₂ C j 0 (L w)).1 =
      ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (y.1 j))
        (glTwist (y.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 (jStd.J (pt 2 : S2)) k
        (ntFiDn C j 0 w).1 := fun j hj w k =>
    p1b4_anti_lin C hcap hrR hb hg hyU hys ha1 hj w k
  have hCo : ∀ ξ : (ntFib C) 0, ξ - p1b3Rho C y.1 0 ξ = p1b3Tau C y.1 ξ := fun ξ => by
    rw [p1b3Rho_apply, sub_sub_cancel]
  set KP := LinearMap.ker (((p1b3Spl C).proj y.1 : EU 0 →L[ℝ] EU 0) : EU 0 →ₗ[ℝ] EU 0)
    with hKP
  set KR := LinearMap.ker (((p1b3Fam C).P y.1 0 : (p1b3Fam C).X 0 →L[ℝ] (p1b3Fam C).X 0) :
    (p1b3Fam C).X 0 →ₗ[ℝ] (p1b3Fam C).X 0) with hKR
  have hmem : ∀ w : KP, p1b3Co (p1b3Fam C) y.1 0 (L w) ∈ KR := fun w => by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    change p1b3Rho C y.1 0 (L w - p1b3Rho C y.1 0 (L w)) = 0
    rw [map_sub, p1b3Rho_idem, sub_self]
  set f : KP →L[ℝ] KR :=
    ((p1b3Co (p1b3Fam C) y.1 0).comp (L.comp KP.subtypeL)).codRestrict KR hmem with hf
  have : CompleteSpace KP :=
    (ContinuousLinearMap.isClosed_ker ((p1b3Spl C).proj y.1)).completeSpace_coe
  have : CompleteSpace KR :=
    (ContinuousLinearMap.isClosed_ker ((p1b3Fam C).P y.1 0)).completeSpace_coe
  have hinj : LinearMap.ker f.toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
    have hv' : p1b3Co (p1b3Fam C) y.1 0 (L v) = 0 := congrArg Subtype.val hv
    change L v - p1b3Rho C y.1 0 (L v) = 0 at hv'
    rw [hCo] at hv'
    have hΘ : ∀ j, ntIdxTh C j (y.1 j) (ntRegQ₂ C j 0 (L v)) = 0 := fun j => by
      rw [← p1b3Tau_Q₂, hv', map_zero]
    have hfix : ntProj C isCutoff_stdCutoff y.1 v = v :=
      (ntProj_eq_self_iff C isCutoff_stdCutoff ha1 v).2 fun j hj l =>
        p1b4_phi_eq_zero C hj (ntSpA1_half C (ntSp_coord C ha1 j)) j v (fun k => by
          rw [← hAL j hj v k]
          exact p1b4_anti_of_idxTh C j hj (hrj j) _ (hΘ j) k) l
    have hv0 : ntProj C isCutoff_stdCutoff y.1 v = 0 := LinearMap.mem_ker.1 v.2
    exact Subtype.ext (hfix.symm.trans hv0)
  have hsurj : LinearMap.range f.toLinearMap = ⊤ := by
    refine LinearMap.range_eq_top.2 fun ζ => ?_
    set ζ' : (ntFib C) 0 := (ζ : (p1b3Fam C).X 0) with hζ'
    have hζ : p1b3Rho C y.1 0 ζ' = 0 := LinearMap.mem_ker.1 ζ.2
    have hζτ : ζ' = p1b3Tau C y.1 ζ' := (p1b3Rho_eq_zero_iff C y.1 ζ').1 hζ
    -- Proposition 4.15 at every node
    have hex := fun j => (cyl_dbar_iso_C (hδ := Neck.δ_nonneg C.δ C.h0 C.hmono 0)
      (n := finrank ℝ E2) p1b4_cx isCutoff_stdCutoff C.hδ0 (C.hδ 0) (2 + 0)).1.2
      (fun k => shH (-(glLength (y.1 j) / 2)) 0 (ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff
        (glLength (y.1 j)) (glTwist (y.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 k
        (ntRegQ₂ C j 0 ζ').1))
    choose X hX using hex
    let back : H (2 + 0 + 1) (Neck.δ_nonneg C.δ C.h0 C.hmono 0) →L[ℝ]
        H (3 + 0) (Neck.δ_nonneg C.δ C.h0 C.hmono 0) := inclH _ _ (by omega) le_rfl
    let yy : Fin T.k → Fin (finrank ℝ E2) → ℝ × (Neck.scCyl C.δ C.h0 C.hmono) 0 :=
      fun j k => ((X j).1 k, shH (glLength (y.1 j) / 2) 0 (back ((X j).2 k)))
    -- Theorem 2.49: pairs with these anti-gluing parts
    let xx : Fin T.k → Fin (finrank ℝ E2) → (Neck.scPair C.δ C.h0 C.hmono) 0 := fun j k =>
      if h : y.1 j = 0 then 0 else Neck.Psi C.δ C.h0 C.hmono isCutoff_stdCutoff
        (Neck.two_le_glLength h (ntSpA1_half C (ntSp_coord C ha1 j))) (glTwist (y.1 j)) 0
        ((0, yy j k) : (Neck.scG C.δ C.h0 C.hmono (glLength (y.1 j))) 0)
    have hxx : ∀ j (h : y.1 j ≠ 0) k, saAntiL C.δ C.h0 C.hmono isCutoff_stdCutoff h
        (ntSpA1_half C (ntSp_coord C ha1 j)) (xx j k) = yy j k := fun j h k => by
      simp only [xx, dif_neg h]
      exact congrArg Prod.snd (Neck.phi_psi (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        isCutoff_stdCutoff _ (glTwist (y.1 j)) 0
        ((0, yy j k) : (Neck.scG C.δ C.h0 C.hmono (glLength (y.1 j))) 0))
    -- the reinsertion
    set v : EU 0 := ∑ j, ∑ k, ntSpIns C j k 0 (xx j k) with hvdef
    have hv : ∀ j (h : y.1 j ≠ 0) k, saAntiL C.δ C.h0 C.hmono isCutoff_stdCutoff h
        (ntSpA1_half C (ntSp_coord C ha1 j)) (ntSpPair C j k 0 v) = yy j k := by
      intro j h k
      have e1 : ntSpPair C j k 0 v = ntSpPair C j k 0 (ntSpIns C j k 0 (xx j k)) := by
        rw [hvdef, map_sum, Finset.sum_eq_single j (fun j' _ hj' => ?_)
          (fun hj => absurd (Finset.mem_univ j) hj)]
        · rw [map_sum, Finset.sum_eq_single k (fun k' _ hk' => ?_)
            (fun hk => absurd (Finset.mem_univ k) hk)]
          exact ntSpPair_ins_other C j (k := k') (k' := k) (Ne.symm hk') _
        · rw [map_sum]
          exact Finset.sum_eq_zero fun k' _ => ntSpPair_ins_ne C hj' k' k _
      rw [e1, ← hxx j h k, ntSpPair_apply, ntSpIns_val]
      exact ntAnti_ntIns C.δ C.h0 C.hmono isCutoff_stdCutoff _ _ (ntSpSig_nonneg C) _ _ k
        (ntNodeX_ne_ntNodeY C.A j) (ntSpA1_len C h (ntSp_coord C ha1 j)) _
    -- the projection to `ker π_a`
    set w : EU 0 := v - ntProj C isCutoff_stdCutoff y.1 v with hwdef
    have hπ : w ∈ KP := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      change ntProj C isCutoff_stdCutoff y.1 w = 0
      rw [hwdef, map_sub, ← ContinuousLinearMap.comp_apply,
        ntProj_idem C isCutoff_stdCutoff ha1, sub_self]
    have hw : ∀ j (h : y.1 j ≠ 0) k, saAntiL C.δ C.h0 C.hmono isCutoff_stdCutoff h
        (ntSpA1_half C (ntSp_coord C ha1 j)) (ntSpPair C j k 0 w) = yy j k := fun j h k => by
      rw [hwdef, map_sub, map_sub, ntAnti_proj C isCutoff_stdCutoff ha1 h v k, sub_zero,
        hv j h k]
    -- the translated anti-gluing of `R₂ⱼ w` is `X⁽ʲ⁾`
    have hXw : ∀ j (h : y.1 j ≠ 0), ntSmGlKEAntiX C.δ C.h0 C.hmono isCutoff_stdCutoff
        (glLength (y.1 j)) (glTwist (y.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0
        (ntFiDn C j 0 w).1 = X j := fun j h => by
      have hR2 := Neck.two_le_glLength h (ntSpA1_half C (ntSp_coord C ha1 j))
      refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
      · change ntWC C.δ C.h0 C.hmono (glLength (y.1 j)) (glTwist (y.1 j)) (ntNodeX C.A j)
          (ntNodeY C.A j) 0 k (ntFiDn C j 0 w).1 = (X j).1 k
        rw [ntWC_eq_phi C.δ C.h0 C.hmono isCutoff_stdCutoff hR2, ntPairE_ntFiDn]
        exact congrArg Prod.fst (hw j h k)
      · change ntSmGlKECast C.δ C.h0 C.hmono 0 (shH (-(glLength (y.1 j) / 2)) 0
          (ntSmGlAntiW C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (y.1 j)) (glTwist (y.1 j))
            (ntNodeX C.A j) (ntNodeY C.A j) 0 k (ntFiDn C j 0 w).1)) = (X j).2 k
        rw [ntSmGlAntiW_eq_phi C.δ C.h0 C.hmono isCutoff_stdCutoff hR2, ntPairE_ntFiDn]
        have e := congrArg Prod.snd (hw j h k)
        change (Neck.Phi C.δ C.h0 C.hmono isCutoff_stdCutoff hR2 (glTwist (y.1 j)) 0
          (ntPairE C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j) 0 k w.1)).2.2 =
            shH (glLength (y.1 j) / 2) 0 (back ((X j).2 k)) at e
        rw [e, p1b4_shH_neg_self]
        exact valCLM_injective rfl
    -- `∂̄₀ ⊖_{aⱼ}(R₂ⱼ w) = ⊖̂_{aⱼ}(Q₂ⱼ ζ)`
    have hD : ∀ j (h : y.1 j ≠ 0) k, ntSmGlDbarAnti C.δ C.h0 C.hmono isCutoff_stdCutoff
        (glLength (y.1 j)) (glTwist (y.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0
        (jStd.J (pt 2 : S2)) k (ntFiDn C j 0 w).1 =
        ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (y.1 j)) (glTwist (y.1 j))
          (ntNodeX C.A j) (ntNodeY C.A j) 0 k (ntRegQ₂ C j 0 ζ').1 := fun j h k => by
      have hXj := hX j
      rw [← hXw j h, ntSmGlKE_dbarCL_anti] at hXj
      have e := congrArg (shH (glLength (y.1 j) / 2) 0) (congrFun hXj k)
      simp only [p1b4_shH_self_neg] at e
      exact e
    refine ⟨⟨w, hπ⟩, Subtype.ext ?_⟩
    change L w - p1b3Rho C y.1 0 (L w) = ζ'
    rw [hCo]
    conv_rhs => rw [hζτ]
    rw [p1b3Tau_apply, p1b3Tau_apply]
    refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    by_cases h : y.1 j = 0
    · rw [h, ntIdxTh_zero, ntIdxTh_zero]
    · rw [← sub_eq_zero, ← map_sub]
      refine p1b4_idxTh_eq_zero C j _ _ fun k => ?_
      change Van univ (vl (ntAnti C.δ C.h0 C.hmono isCutoff_stdCutoff (glLength (y.1 j))
        (glTwist (y.1 j)) (ntNodeX C.A j) (ntNodeY C.A j) 0 k
        ((ntRegQ₂ C j 0 (L w)).1 - (ntRegQ₂ C j 0 ζ').1)))
      rw [map_sub, hAL j h w k, hD j h k, sub_self, map_zero]
      exact Neck.van_zero _
  exact ⟨ContinuousLinearEquiv.ofBijective f hinj hsurj, fun v => rfl⟩

end Filler

end GWMemoir
