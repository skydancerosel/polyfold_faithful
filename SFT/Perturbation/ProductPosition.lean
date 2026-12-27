import Polyfold.Chapter15.BoundaryExtensionIndependence

/-!
# General position from general position of the parts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 14.1 and §18.1; HWZ, *Polyfold and Fredholm Theory*, Definition 15.3.5.

Let `f` be an sc-Fredholm section of a strong bundle `W → X` over an ep-groupoid, `Λ` an sc⁺-multisection near `x` and `x_b`, `b ∈ B`, finitely many further points with multisections `Λ_b`. In the application `x` is a building,
the `x_b` are the pieces of its floors which are not trivial cylinders, and `Λ` is the product of the `Λ_b` on the local intersection of the faces through `x`.

* **`VarGerm`**, **`PartGerm`**: a germ at `0` of sc-smooth maps `g : V → X`, `g_b : V → X`, `g(0) = x`, `g_b(0) = x_b`, of an sc-Banach space `V`, with `Tg(0)` in the reduced tangent space, and fibrewise linear sc-smooth maps `n_b` of
  the vectors over `g(u)` to the vectors over `g_b(u)`, with `n_b(f(g(u))) = f(g_b(u))`; and further maps `n_y`, `y ∈ Y`, with values in fixed spaces. The `n_b(0)`, `n_y(0)` together are injective.
* `PartGerm.Supports`: if `Λ(w) > 0`, `w` over `g(u)`, then `n_y(w) = 0` and `Λ_b(n_b(w)) > 0`.
* `PartGerm.Onto`: all vectors `(τ_b)` in the tangent spaces at the `x_b` and all values of the linearization of `n_y ∘ f ∘ g` are attained together.
* **`PartGerm.isReducedOntoAtPt`**: if `(f, Λ_b)` is in general position at `x_b` for all `b`, then `(f, Λ)` is in general position at `x`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter

noncomputable section

namespace Polyfold

universe u

/-! ## 1. Derivatives -/

section Deriv

variable {V F G : ScBanach} {U : Set (V 0)}

/-- An open subset of an sc-Banach space, as a relatively open subset of a quadrant. -/
theorem relOpen_univ (hU : IsOpen U) : IsRelOpenInQuadrant V univ U := ⟨isPartialQuadrant_univ V, U, hU, (inter_univ _).symm⟩

/-- **The derivative of `(u, w) ↦ n(u, w)` at `(0,0)`**, for `n` linear in the second variable, is `(v, w) ↦ n(0, w)`. -/
theorem scDeriv_linear_zero (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) {n : V 0 → F 0 →ₗ[ℝ] G 0} (hn : IsScSmooth (E := V.prod F) (F := G) (U ×ˢ (univ : Set (F 0))) (fun p => n p.1 p.2)) (p : (V.prod F) 0) :
    scDeriv (E := V.prod F) (F := G) (U ×ˢ (univ : Set (F 0))) (fun p => n p.1 p.2) 0 p = n 0 p.2 := by
  set N : (V.prod F) 0 → G 0 := fun p => n p.1 p.2 with hN
  set S : Set ((V.prod F) 0) := U ×ˢ (univ : Set (F 0)) with hS
  have hSo : IsOpen S := hU.prod isOpen_univ
  have h0S : (0 : (V.prod F) 0) ∈ S := ⟨h0, mem_univ _⟩
  have hcont : ContinuousOn N S := hn.isSc1.isSc0.continuousOn_base
  have hcw : ∀ w : F 0, ContinuousAt (fun v : V 0 => n v w) 0 := fun w => by
    have h1 : ContinuousAt N ((0 : V 0), w) := hcont.continuousAt (hSo.mem_nhds ⟨h0, mem_univ _⟩)
    exact ContinuousAt.comp (f := fun v : V 0 => ((v, w) : (V.prod F) 0)) (g := N) h1 (continuous_id.prodMk continuous_const).continuousAt
  have hn0 : Continuous (n 0) := continuousOn_univ.1 (hcont.comp (f := fun w : F 0 => (((0 : V 0), w) : (V.prod F) 0)) (continuous_const.prodMk continuous_id).continuousOn fun w _ => ⟨h0, mem_univ _⟩)
  have hd := hn.isSc1.isSc1With_scDeriv.hasFDerivWithinAt 0 (show (V.prod F).toBase 1 0 ∈ S by rw [map_zero]; exact h0S)
  have hcl : (scDeriv (E := V.prod F) (F := G) S N 0 : (V.prod F) 0 → G 0) = fun p => n 0 p.2 := by
    refine Continuous.ext_on ((V.prod F).denseRange_inclK 0 1) (ContinuousLinearMap.continuous _) (hn0.comp continuous_snd) ?_
    rintro _ ⟨q, rfl⟩
    change scDeriv (E := V.prod F) (F := G) S N 0 ((V.prod F).toBase 1 q) = n 0 ((V.prod F).toBase 1 q).2
    have ho : IsOpen ((V.prod F).lvlSet S 1) := hSo.preimage ((V.prod F).toBase 1).continuous
    have hd' := hd.hasFDerivAt (ho.mem_nhds (show (V.prod F).toBase 1 0 ∈ S by rw [map_zero]; exact h0S))
    have hγ : HasDerivAt (fun t : ℝ => t • q) q 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const q
    have h1 : HasDerivAt ((N ∘ (V.prod F).toBase 1) ∘ fun t : ℝ => t • q) (scDeriv (E := V.prod F) (F := G) S N 0 ((V.prod F).toBase 1 q)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [zero_smul]; exact hd') hγ
    refine h1.unique ?_
    rw [hasDerivAt_iff_tendsto_slope]
    have h2 : Tendsto (fun t : ℝ => n (t • ((V.prod F).toBase 1 q).1) ((V.prod F).toBase 1 q).2) (𝓝[≠] 0) (𝓝 (n 0 ((V.prod F).toBase 1 q).2)) := by
      have h3 : Tendsto (fun t : ℝ => t • ((V.prod F).toBase 1 q).1) (𝓝[≠] 0) (𝓝 0) := by
        have h4 : Continuous fun t : ℝ => t • ((V.prod F).toBase 1 q).1 := continuous_id.smul continuous_const
        exact (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using h4.tendsto 0))
      exact (hcw _).tendsto.comp h3
    refine h2.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
    have e : ∀ t : ℝ, ((N ∘ (V.prod F).toBase 1) ∘ fun t : ℝ => t • q) t = t • n (t • ((V.prod F).toBase 1 q).1) ((V.prod F).toBase 1 q).2 := fun t => by
      change N ((V.prod F).toBase 1 (t • q)) = _
      rw [map_smul]
      exact (n _).map_smul t _
    rw [slope_def_module, e, e, zero_smul, sub_zero, sub_zero, smul_smul, inv_mul_cancel₀ ht, one_smul]
  exact congrFun hcl p

/-- **The derivative of `u ↦ n(u, h(u))` at a zero of `h`**, for `n` linear in the second variable, is `n(0, Dh(0) v)`. -/
theorem scDeriv_linear_comp (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) {n : V 0 → F 0 →ₗ[ℝ] G 0} (hn : IsScSmooth (E := V.prod F) (F := G) (U ×ˢ (univ : Set (F 0))) (fun p => n p.1 p.2)) {h : V 0 → F 0} (hh : IsScSmooth U h)
    (hz : h 0 = 0) : IsScSmooth (E := V) (F := G) U (fun u => n u (h u)) ∧ ∀ v, scDeriv (E := V) (F := G) U (fun u => n u (h u)) 0 v = n 0 (scDeriv U h 0 v) := by
  have hUd : IsScDomain V U := (show IsRelOpenInQuadrant V univ U from ⟨isPartialQuadrant_univ V, U, hU, (inter_univ _).symm⟩).isScDomain
  have hD : IsScDomain (V.prod F) (U ×ˢ (univ : Set (F 0))) := ((show IsRelOpenInQuadrant V univ U from ⟨isPartialQuadrant_univ V, U, hU, (inter_univ _).symm⟩).prod_univ F).isScDomain
  have hp : IsScSmooth (E := V) (F := V.prod F) U (fun u => (u, h u)) := IsScSmooth.scPair hUd (isScSmooth_id hUd) hh
  have hc : IsScSmooth (E := V) (F := G) U (fun u => n u (h u)) := IsScSmooth.comp hUd hD hn hp fun u hu => ⟨hu, mem_univ _⟩
  refine ⟨hc, fun v => ?_⟩
  have h1U : (0 : V 1) ∈ V.lvlSet U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have e0 : levelMap (E := V) (F := V.prod F) (fun u => (u, h u)) 1 0 = 0 := by
    apply (V.prod F).toBase_injective 1
    rw [hp.isSc1.isSc0.toBase_levelMap h1U, map_zero, map_zero, hz]
    rfl
  have e1 := scDeriv_comp hUd hD hp.isSc1 hn.isSc1 (fun u hu => ⟨hu, mem_univ _⟩) h1U
  have e2 : scDeriv (E := V) (F := V.prod F) U (fun u => (u, h u)) 0 v = (v, scDeriv U h 0 v) := by
    have a1 := scDeriv_scPair (relOpen_univ hU) (isScSmooth_id hUd).isSc1 hh.isSc1 h1U
    have a2 : scDeriv (E := V) (F := V) U (_root_.id) 0 = ContinuousLinearMap.id ℝ (V 0) :=
      IsSc1.scDeriv_eq_of_hasFDerivWithinAt (isScSmooth_id hUd).isSc1 h1U (hUd.uniqueDiffWithinAt 1 0 h1U) (by exact (V.toBase 1).hasFDerivWithinAt)
    rw [a2] at a1
    exact congrArg (fun L : V 0 →L[ℝ] (V.prod F) 0 => L v) a1
  have e3 : scDeriv (E := V) (F := G) U (fun u => n u (h u)) 0 v = scDeriv (E := V.prod F) (F := G) (U ×ˢ (univ : Set (F 0))) (fun p => n p.1 p.2) 0 (v, scDeriv U h 0 v) := by
    have := congrArg (fun L : V 0 →L[ℝ] G 0 => L v) e1
    rw [e0] at this
    exact this.trans (congrArg _ e2)
  rw [e3, scDeriv_linear_zero hU h0 hn]

/-- The derivative does not change when the open set becomes smaller. -/
theorem scDeriv_shrink {U' : Set (V 0)} (hU' : IsOpen U') (hs : U' ⊆ U) (h0 : (0 : V 0) ∈ U') {h : V 0 → F 0} (hh : IsSc1 U h) : scDeriv U' h 0 = scDeriv U h 0 := by
  ext v
  have h1 := hh.tangentMap_eqOn_of_subset (relOpen_univ hU').isScDomain hs (show (((0 : V 1), v) : V.tangent 0) ∈ V.tangentSet U' from by
    change V.toBase 1 0 ∈ U'
    rw [map_zero]
    exact h0)
  exact congrArg Prod.snd h1

end Deriv

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15

variable {A : SEP.{u}}

/-! ## 2. The germ of the parts -/

/-- **A germ of variations of a point together with its parts.** `x` and the parts `x_b`, `b ∈ B`, are points of level `1`; `V` is an sc-Banach space, `U ∋ 0` open in `V`, and in strong bundle charts `c` at `x` and `c_b` at `x_b`:
`g : U → O`, `g_b : U → O_b` are sc-smooth, `g(0) = x`, `g_b(0) = x_b`, the image of `Dg(0)` lies in the reduced tangent space; `n_b(u)`, `n_y(u)` are linear maps on the vectors over `g(u)`, with values in the vectors of `c_b` and in fixed spaces `G_y`,
sc-smooth in `(u, w)`. In the application the `n_b(u)` are the restrictions of forms to the parts, and the `n_y(u)` the values of the forms on the trivial cylinders. -/
structure VarGerm (A : SEP.{u}) (x : A.X.PObj.Level 1) {B : Type} (xb : B → A.X.PObj.Level 1) {Y : Type} (G : Y → ScBanach) where
  /-- The space of the variations. -/
  V : ScBanach
  /-- The domain of the germ. -/
  U : Set (V 0)
  isOpen : IsOpen U
  zero_mem : (0 : V 0) ∈ U
  /-- The chart at `x`. -/
  c : StrongBundleChart A.X.PObj A.P
  isChart : A.B.IsChart c
  mem : A.X.PObj.levelVal 1 x ∈ c.φ.source
  /-- The charts at the parts. -/
  cb : B → StrongBundleChart A.X.PObj A.P
  isChartb : ∀ b, A.B.IsChart (cb b)
  memb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ (cb b).φ.source
  /-- The variation of `x`. -/
  g : V 0 → c.φ.model.E 0
  smooth_g : IsScSmooth U g
  maps_g : MapsTo g U c.φ.model.O
  g_zero : g 0 = c.φ (A.X.PObj.levelVal 1 x)
  reduced : ∀ (v : V 0) (k : ℕ) (W : ScBanach) (T : ScIso c.φ.model.E ((ScBanach.const (Fin k → ℝ)).prod W)), c.φ.model.C = T 0 ⁻¹' quadrant k W 0 →
    scDeriv U g 0 v ∈ minimalSubspaceWith T (c.φ (A.X.PObj.levelVal 1 x))
  /-- The variations of the parts. -/
  gb : ∀ b, V 0 → (cb b).φ.model.E 0
  smooth_gb : ∀ b, IsScSmooth U (gb b)
  maps_gb : ∀ b, MapsTo (gb b) U (cb b).φ.model.O
  gb_zero : ∀ b, gb b 0 = (cb b).φ (A.X.PObj.levelVal 1 (xb b))
  /-- The restriction of vectors to the parts. -/
  n : ∀ b, V 0 → c.F 0 →ₗ[ℝ] (cb b).F 0
  smooth_n : ∀ b, IsScSmooth (E := V.prod c.F) (F := (cb b).F) (U ×ˢ (univ : Set (c.F 0))) (fun p => n b p.1 p.2)
  /-- The values of vectors. -/
  nY : ∀ y, V 0 → c.F 0 →ₗ[ℝ] (G y) 0
  smooth_nY : ∀ y, IsScSmooth (E := V.prod c.F) (F := G y) (U ×ˢ (univ : Set (c.F 0))) (fun p => nY y p.1 p.2)

namespace VarGerm

variable {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : VarGerm A x xb G)

/-- The object over which `g(u)` lies. -/
def pt (u : 𝔤.V 0) : A.Obj := 𝔤.c.φ.symm (𝔤.g u)

/-- The object over which `g_b(u)` lies. -/
def ptb (b : B) (u : 𝔤.V 0) : A.Obj := (𝔤.cb b).φ.symm (𝔤.gb b u)

theorem pt_zero : 𝔤.pt 0 = A.X.PObj.levelVal 1 x := by rw [pt, 𝔤.g_zero]; exact 𝔤.c.φ.symm_apply_apply 𝔤.mem

theorem ptb_zero (b : B) : 𝔤.ptb b 0 = A.X.PObj.levelVal 1 (xb b) := by rw [ptb, 𝔤.gb_zero]; exact (𝔤.cb b).φ.symm_apply_apply (𝔤.memb b)

theorem continuousAt_pt : ContinuousAt 𝔤.pt 0 :=
  (𝔤.c.φ.continuousOn_invFun.comp 𝔤.smooth_g.isSc1.isSc0.continuousOn_base 𝔤.maps_g).continuousAt (𝔤.isOpen.mem_nhds 𝔤.zero_mem)

/-- The derivative at `0` of the values of `f` along `g`. -/
def dY (f : A.Obj → A.W) (y : Y) : 𝔤.V 0 →L[ℝ] (G y) 0 := scDeriv (E := 𝔤.V) (F := G y) 𝔤.U (fun u => 𝔤.nY y u (𝔤.c.principal f (𝔤.g u))) 0

end VarGerm

/-- **The germ is compatible with the section `f`**: `n_b(u)` carries the vectors over `x` to vectors over `x_b` for `u = 0`, and `f(g(u))` to `f(g_b(u))`; and the maps `n_b(0)`, `n_y(0)` together are injective on the vectors over `x`. -/
structure PartGerm (A : SEP.{u}) (f : A.Obj → A.W) (x : A.X.PObj.Level 1) {B : Type} (xb : B → A.X.PObj.Level 1) {Y : Type} (G : Y → ScBanach) extends VarGerm A x xb G where
  n_fib : ∀ b (w : A.P ⁻¹' {A.X.PObj.levelVal 1 x}), ∃ w' : A.P ⁻¹' {A.X.PObj.levelVal 1 (xb b)}, (cb b).fiberLin (memb b) w' = n b 0 (c.fiberLin mem w)
  n_f : ∀ b, ∀ u ∈ U, n b u (c.principal f (g u)) = (cb b).principal f (gb b u)
  inj : ∀ w : A.P ⁻¹' {A.X.PObj.levelVal 1 x}, (∀ b, n b 0 (c.fiberLin mem w) = 0) → (∀ y, nY y 0 (c.fiberLin mem w) = 0) → w = 0

namespace PartGerm

variable {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach}

/-- **`Λ` is carried by the parts**: near `0`, a vector `w` over `g(u)` with `Λ(w) > 0` has values `0` under all `n_y`, and its restriction to the part `b` is a vector `w_b` over `g_b(u)` with `Λ_b(w_b) > 0`. -/
def Supports (𝔤 : PartGerm A f x xb G) (Λ : A.W → ℚ≥0) (Λb : B → A.W → ℚ≥0) : Prop :=
  ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), ∀ w : A.W, A.P w = 𝔤.c.φ.symm (𝔤.g u) → 0 < Λ w →
    (∀ b, ∃ w' : A.W, A.P w' = (𝔤.cb b).φ.symm (𝔤.gb b u) ∧ 0 < Λb b w' ∧ ((𝔤.cb b) w').2 = 𝔤.n b u (𝔤.c w).2) ∧ ∀ y, 𝔤.nY y u (𝔤.c w).2 = 0

/-- **The variations of the parts are independent**: all tangent vectors `τ_b` at the parts, together with all values which a vector `w` over `x` takes under the `n_y`, are attained by one variation: `Dg_b(0) v = τ_b` for all `b`, and
`D(n_y ∘ f ∘ g)(0) v = n_y(w)` for all `y`. -/
def Onto (𝔤 : PartGerm A f x xb G) : Prop :=
  ∀ (τ : ∀ b, A.X.PObj.tangentFiber (xb b)) (w : A.P ⁻¹' {A.X.PObj.levelVal 1 x}), ∃ v : 𝔤.V 0,
    (∀ b, scDeriv 𝔤.U (𝔤.gb b) 0 v = fiberCoord (𝔤.cb b).isChart (𝔤.memb b) (τ b)) ∧
      ∀ y, 𝔤.dY f y v = 𝔤.nY y 0 (𝔤.c.fiberLin 𝔤.mem w)

end PartGerm

/-! ## 3. The operator along a germ -/

section Along

variable {V : ScBanach} {U : Set (V 0)} {f s : A.Obj → A.W} {O : Set A.Obj} {c : StrongBundleChart A.X.PObj A.P} {x : A.X.PObj.Level 1} {g : V 0 → c.φ.model.E 0}

/-- The local expression of `f − s` along a germ is sc-smooth. -/
theorem isScSmooth_along (hU : IsOpen U) (hf : A.B.IsScSmoothSection f) (hs : IsScPlusSectionOn A s O) (hc : A.B.IsChart c) (hsub : c.φ.source ⊆ O) (hg : IsScSmooth U g) (hgO : MapsTo g U c.φ.model.O) :
    IsScSmooth U (fun u => c.principal f (g u) - c.principal s (g u)) := by
  have h1 := (isScSmooth_principal_comp_r hf hc).sub c.relOpen.isScDomain (hs.isScSmooth_principal_comp_r hc hsub)
  have h2 := IsScSmooth.comp (relOpen_univ hU).isScDomain c.relOpen.isScDomain h1 hg fun u hu => mem_U_of_mem_O c.isRetraction (c.r_image ▸ hgO hu)
  refine h2.congr (relOpen_univ hU).isScDomain fun u hu => ?_
  have h3 : r c.R (g u) = g u := StrongRetr.r_eq_self c.isRetraction (c.r_image ▸ hgO hu)
  change c.principal f (r c.R (g u)) - c.principal s (r c.R (g u)) = c.principal f (g u) - c.principal s (g u)
  rw [h3]

/-- **The derivative of `f − s` along a germ `g` through `x` is `(f − s)'(x)` at the tangent vector of the germ.** -/
theorem scDeriv_along (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) (hf : A.B.IsScSmoothSection f) (hs : IsScPlusSectionOn A s O) (hc : A.B.IsChart c) (hsub : c.φ.source ⊆ O) (hx : A.X.PObj.levelVal 1 x ∈ c.φ.source)
    (hfs : f (A.X.PObj.levelVal 1 x) = s (A.X.PObj.levelVal 1 x)) (hg : IsScSmooth U g) (hgO : MapsTo g U c.φ.model.O) (hg0 : g 0 = c.φ (A.X.PObj.levelVal 1 x)) (v : V 0) :
    ∃ α : A.X.PObj.tangentFiber x, fiberCoord c.isChart hx α = scDeriv U g 0 v ∧
      scDeriv (E := V) (F := c.F) U (fun u => c.principal f (g u) - c.principal s (g u)) 0 v = c.fiberLin hx (toIntr c hx (subDeriv c f s (levelLift c.φ 1 (A.X.PObj.levelVal 1 x))) α) := by
  have hUd := (relOpen_univ hU).isScDomain
  have h1U : (0 : V 1) ∈ V.lvlSet U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have hgU : MapsTo g U c.U := fun u hu => mem_U_of_mem_O c.isRetraction (c.r_image ▸ hgO hu)
  have hr : ∀ u ∈ U, r c.R (g u) = g u := fun u hu => StrongRetr.r_eq_self c.isRetraction (c.r_image ▸ hgO hu)
  set z := levelLift c.φ 1 (A.X.PObj.levelVal 1 x) with hz
  have hzb : c.φ.model.E.toBase 1 z = c.φ (A.X.PObj.levelVal 1 x) := A.X.PObj.toBase_levelLift c.isChart hx (levelVal_mem x)
  have e0 : levelMap g 1 0 = z := by
    apply c.φ.model.E.toBase_injective 1
    rw [hg.isSc1.isSc0.toBase_levelMap h1U, map_zero, hg0, hzb]
  -- the tangent vector
  let R := c.isRetraction.baseRetraction c.relOpen
  have hR : R.retract = c.φ.model.O := c.base_retract
  have e1 : scDeriv U g 0 = (scDeriv c.U (r c.R) z).comp (scDeriv U g 0) := by
    have h2 := scDeriv_comp hUd c.relOpen.isScDomain hg.isSc1 R.isSc1 hgU h1U
    rw [e0] at h2
    refine Eq.trans ?_ h2
    exact scDeriv_congr hUd (IsScSmooth.isSc1 (hg.congr hUd fun u hu => (hr u hu).symm)) (fun u hu => hr u hu) h1U
  have hzR : z ∈ c.φ.model.E.lvlSet R.retract 1 := by
    rw [ScBanach.mem_lvlSet, hzb, hR]
    exact c.φ.mapsTo_model _ hx
  have hmem : scDeriv U g 0 v ∈ tangentFiberModel c.isChart hx := by
    rw [mem_tangentFiberModel, ← hR, retractTangent_eq]
    exact (R.mem_tangent_iff_mem_range hzR).2 ⟨scDeriv U g 0 v, (congrArg (fun L : V 0 →L[ℝ] c.φ.model.E 0 => L v) e1).symm⟩
  refine ⟨(tangentFiberEquiv c.isChart hx).symm ⟨_, hmem⟩, ?_, ?_⟩
  · rw [fiberCoord_eq_coe, Equiv.apply_symm_apply]
  · rw [fiberLin_toIntr_subDeriv hf hs hc hsub hx hfs, Equiv.apply_symm_apply]
    have h2 := scDeriv_comp hUd c.relOpen.isScDomain hg.isSc1 (isSc1_sub_comp_r hf hs hc hsub) hgU h1U
    rw [e0] at h2
    have h3 : scDeriv (E := V) (F := c.F) U (fun u => c.principal f (g u) - c.principal s (g u)) 0 = scDeriv (E := V) (F := c.F) U (((fun y => c.principal f y - c.principal s y) ∘ r c.R) ∘ g) 0 := by
      refine scDeriv_congr hUd (IsScSmooth.isSc1 ?_) (fun u hu => ?_) h1U
      · exact (isScSmooth_along hU hf hs hc hsub hg hgO).congr hUd fun u hu => by simp only [comp_apply, hr u hu]
      · simp only [comp_apply, hr u hu]
    rw [h3]
    exact congrArg (fun L : V 0 →L[ℝ] c.F 0 => L v) h2

/-- A germ in a chart stays in the restriction of the chart to a neighbourhood of the point. -/
theorem eventually_mem_restrictInter (hO : IsOpen O) (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) (hx : A.X.PObj.levelVal 1 x ∈ c.φ.source) (hxO : A.X.PObj.levelVal 1 x ∈ O) (hg : IsScSmooth U g) (hgO : MapsTo g U c.φ.model.O)
    (hg0 : g 0 = c.φ (A.X.PObj.levelVal 1 x)) : ∀ᶠ u in 𝓝 (0 : V 0), g u ∈ (c.restrictInter hO).φ.model.O := by
  have h1 : ContinuousOn (fun u => c.φ.symm (g u)) U := c.φ.continuousOn_invFun.comp hg.isSc1.isSc0.continuousOn_base hgO
  have h2 : ContinuousAt (fun u => c.φ.symm (g u)) 0 := h1.continuousAt (hU.mem_nhds h0)
  have h3 : c.φ.symm (g 0) = A.X.PObj.levelVal 1 x := by rw [hg0]; exact c.φ.symm_apply_apply hx
  filter_upwards [h2 (hO.mem_nhds (show c.φ.symm (g 0) ∈ O by rw [h3]; exact hxO)), hU.mem_nhds h0] with u hu huU
  exact ⟨c.φ.symm (g u), ⟨c.φ.symm_mapsTo (hgO huU), hu⟩, c.φ.apply_symm_apply (hgO huU)⟩

end Along

/-! ## 4. The operators of a part along a germ -/

/-- The coordinates of a tangent vector in a chart and in its restriction to an open set are the same. -/
theorem fiberCoord_restrictInter {c : StrongBundleChart A.X.PObj A.P} {O : Set A.Obj} (hO : IsOpen O) {x : A.X.PObj.Level 1} (hx : A.X.PObj.levelVal 1 x ∈ c.φ.source) (hx' : A.X.PObj.levelVal 1 x ∈ (c.restrictInter hO).φ.source)
    (α : A.X.PObj.tangentFiber x) : fiberCoord (c.restrictInter hO).isChart hx' α = fiberCoord c.isChart hx α := by
  obtain ⟨R, R', hR, hR', hgerm, haR, hb, hkey⟩ := exists_isDiffeoGerm_transition (c.restrictInter hO).isChart hx' c.isChart hx
  have hov : R.retract ⊆ (c.restrictInter hO).φ.model.O := by
    rw [hR]
    rintro _ ⟨y, hy, rfl⟩
    exact (c.restrictInter hO).φ.mapsTo_model _ hy.1
  have e1 : ∀ u ∈ R.U, ((c.restrictInter hO).φ.transition c.φ ∘ R) u = R u := fun u hu => by
    have h1 : R u ∈ (c.restrictInter hO).φ.model.O := hov (R.mapsTo_retract hu)
    exact (c.restrictInter hO).φ.apply_symm_apply h1
  have haU := R.lvlSet_retract_subset 1 haR
  have e2 : scDeriv R.U ((c.restrictInter hO).φ.transition c.φ ∘ R) (levelLift (c.restrictInter hO).φ 1 (A.X.PObj.levelVal 1 x)) = scDeriv R.U R (levelLift (c.restrictInter hO).φ 1 (A.X.PObj.levelVal 1 x)) :=
    scDeriv_congr R.isScDomain R.isSc1 (fun u hu => (e1 u hu).symm) haU
  have h3 := hkey α
  rw [e2] at h3
  refine Eq.trans (Eq.symm ?_) h3
  exact R.scDeriv_apply_eq_self_of_mem_range haR (fiberCoord_mem_range_scDeriv (c.restrictInter hO).isChart hx' inter_subset_left ((c.restrictInter hO).φ.isOpen_source.inter c.φ.isOpen_source) ⟨hx', hx⟩ R hR α)

/-- **The operator of `T(f, Λ)(x)` which belongs to a germ.** Let `g` be a germ through `x` in the chart `c`, and let `k(u)` be sc-smooth with `k(0) = 0` such that `k(u) = f(g(u)) − w(u)` in the chart for some `w(u)` over `g(u)` with `Λ(w(u)) > 0`, for all `u`
near `0`. Then there is one operator `L` of `T(f, Λ)(x)` with `Dk(0) v = L(α)` for all `v`, `α` the tangent vector `Dg(0) v`. -/
theorem exists_operator_along {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f) {Λ : A.W → ℚ≥0} {x : A.X.PObj.Level 1} (d : LocalLinData A Λ x) {V : ScBanach} {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U)
    {c : StrongBundleChart A.X.PObj A.P} (hc : A.B.IsChart c) (hx : A.X.PObj.levelVal 1 x ∈ c.φ.source) {g : V 0 → c.φ.model.E 0} (hg : IsScSmooth U g) (hgO : MapsTo g U c.φ.model.O) (hg0 : g 0 = c.φ (A.X.PObj.levelVal 1 x))
    {k : V 0 → c.F 0} (hk : IsScSmooth U k) (hk0 : k 0 = 0) (hsupp : ∀ᶠ u in 𝓝 (0 : V 0), ∃ w : A.W, A.P w = c.φ.symm (g u) ∧ 0 < Λ w ∧ k u = c.principal f (g u) - (c w).2) :
    ∃ L ∈ (linearization f Λ x).support, ∀ v, ∃ α : A.X.PObj.tangentFiber x, fiberCoord c.isChart hx α = scDeriv U g 0 v ∧ scDeriv U k 0 v = c.fiberLin hx (L α) := by
  classical
  have hfs : A.B.IsScSmoothSection f := hf.1.1
  have hsecf : IsSection A.P f := hfs.1
  have hxO : A.X.PObj.levelVal 1 x ∈ d.O := d.sub d.mem
  set s : Fin d.k → A.Obj → A.W := fun i => extendZero d.O (d.s i) with hsdef
  have hs : ∀ i, IsSection A.P (s i) := fun i => isSection_extendZero d.O _
  have hrep : IsLocalRepOn A Λ d.O s d.σ := d.rep.extendZero
  set c' := c.restrictInter d.isOpen with hc'def
  have hc' : A.B.IsChart c' := hc.restrict _ _
  have hsub : c'.φ.source ⊆ d.O := c.restrictInter_source_subset d.isOpen
  have hx' : A.X.PObj.levelVal 1 x ∈ c'.φ.source := ⟨hx, hxO⟩
  obtain ⟨U', hU's, hU'o, h0'⟩ := mem_nhds_iff.1 ((eventually_mem_restrictInter d.isOpen hU h0 hx hxO hg hgO hg0).and (hsupp.and (hU.mem_nhds h0)))
  have hU'U : U' ⊆ U := fun u hu => (hU's hu).2.2
  have hUd := (relOpen_univ hU'o).isScDomain
  have hg' : IsScSmooth U' g := (IsScSmooth.of_subset hUd hU'U hg)
  have hk' : IsScSmooth U' k := (IsScSmooth.of_subset hUd hU'U hk)
  have hgO' : MapsTo g U' c'.φ.model.O := fun u hu => (hU's hu).1
  have hcov : ∀ u ∈ U', u ∈ (⊤ : Submodule ℝ (V 0)) → ∃ i, k u = (fun i u => c'.principal f (g u) - c'.principal (s i) (g u)) i u := by
    intro u hu _
    obtain ⟨h1, ⟨w, hw, hpos, hkw⟩, -⟩ := hU's hu
    have hy : c.φ.symm (g u) ∈ d.O := hsub (c'.φ.symm_mapsTo h1)
    have hmem : w ∈ suppAt Λ (c.φ.symm (g u)) := ⟨hw, hpos⟩
    rw [hrep.suppAt_eq hy] at hmem
    obtain ⟨i, hi⟩ := hmem
    refine ⟨i, hkw.trans ?_⟩
    rw [← hi]
    rfl
  obtain ⟨i, hi0, hD⟩ := exists_scDeriv_eq_on_of_cover (relOpen_univ hU'o) hk'.isSc1 (g' := fun i u => c'.principal f (g u) - c'.principal (s i) (g u))
    (fun i => (isScSmooth_along hU'o hfs (hrep.2.1 i) hc' hsub hg' hgO').isSc1) (K := ⊤) (subset_univ _)
    (fun v _ => by
      have h1 : v ∈ closure (range (V.toBase 1)) := V.denseRange_inclK 0 1 v
      refine closure_mono ?_ h1
      rintro _ ⟨v₁, rfl⟩
      exact ⟨v₁, (Submodule.mem_top : V.toBase 1 v₁ ∈ (⊤ : Submodule ℝ (V 0))), rfl⟩) hcov (z₀ := 0) (by rw [map_zero]; exact h0') Submodule.mem_top
  have hix : f (A.X.PObj.levelVal 1 x) = s i (A.X.PObj.levelVal 1 x) := by
    rw [map_zero, hk0] at hi0
    have h1 : c'.principal f (g 0) = c'.principal (s i) (g 0) := sub_eq_zero.1 hi0.symm
    rw [hg0] at h1
    have h2 : c'.fiberLin hx' ⟨f _, hsecf _⟩ = c'.fiberLin hx' ⟨s i _, hs i _⟩ := by
      rw [← principal_eq_fiberLin hx' (hsecf _), ← principal_eq_fiberLin hx' (hs i _)]
      exact h1
    exact congrArg Subtype.val (c'.fiberLin_injective hx' h2)
  let d' : LocalLinData A Λ x := ⟨d.O, d.isOpen, d.k, s, d.σ, hrep, c', hc', hsub, hx'⟩
  refine ⟨toIntr c' hx' (subDeriv c' f (s i) (levelLift c'.φ 1 (A.X.PObj.levelVal 1 x))), ?_, fun v => ?_⟩
  · rw [linearization_eq hf d']
    exact (mem_support_linSumIntr_iff hsecf hrep.1 (fun j => (hrep.2.1 j).1) hsub hx' _).2 ⟨i, hix.symm, rfl⟩
  · obtain ⟨α, hα, hα'⟩ := scDeriv_along (c := c') (x := x) hU'o h0' hfs (hrep.2.1 i) hc' hsub hx' hix hg' hgO' hg0 v
    refine ⟨α, ?_, ?_⟩
    · rw [← fiberCoord_restrictInter d.isOpen hx hx', ← scDeriv_shrink hU'o hU'U h0' hg.isSc1]
      exact hα
    · rw [← scDeriv_shrink hU'o hU'U h0' hk.isSc1]
      exact (hD v Submodule.mem_top).trans hα'

/-! ## 5. General position of the product -/

/-- A map which is linear on the fibres, applied to a sc-smooth map. -/
theorem isScSmooth_linear_comp {V F G : ScBanach} {U : Set (V 0)} (hU : IsOpen U) {n : V 0 → F 0 →ₗ[ℝ] G 0} (hn : IsScSmooth (E := V.prod F) (F := G) (U ×ˢ (univ : Set (F 0))) (fun p => n p.1 p.2)) {h : V 0 → F 0} (hh : IsScSmooth U h) :
    IsScSmooth (E := V) (F := G) U (fun u => n u (h u)) :=
  IsScSmooth.comp (relOpen_univ hU).isScDomain ((relOpen_univ hU).prod_univ F).isScDomain hn (IsScSmooth.scPair (relOpen_univ hU).isScDomain (isScSmooth_id (relOpen_univ hU).isScDomain) hh) fun u hu => ⟨hu, mem_univ _⟩

namespace PartGerm

variable {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B : Type} {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach}

/-- **General position from general position of the parts.** Let `𝔤` be a germ of variations of `x` and of its parts `x_b` such that `Λ` is carried by the `Λ_b` along `𝔤` and the variations of the parts are independent. If all operators of `T(f, Λ_b)(x_b)`
are onto on the reduced tangent space at `x_b`, for all `b`, then all operators of `T(f, Λ)(x)` are onto on the reduced tangent space at `x`. -/
theorem isReducedOntoAtPt (𝔤 : PartGerm A f x xb G) (hf : A.E.IsScFredholmSectionFunctor f) {Λ : A.W → ℚ≥0} {Λb : B → A.W → ℚ≥0} (hsupp : 𝔤.Supports Λ Λb) (honto : 𝔤.Onto) (hΛb : ∀ b, Nonempty (LocalLinData A (Λb b) (xb b)))
    (hgp : ∀ b, IsReducedOntoAtPt f (Λb b) (xb b)) : IsReducedOntoAtPt f Λ x := by
  classical
  intro L hL φ hφ hxφ m W T hT w
  have hfs : A.B.IsScSmoothSection f := hf.1.1
  have hsecf : IsSection A.P f := hfs.1
  by_cases hd : Nonempty (LocalLinData A Λ x)
  swap
  · rw [linearization, dif_neg hd] at hL
    simp at hL
  obtain ⟨d⟩ := hd
  -- the branch of `L`
  have hxO : A.X.PObj.levelVal 1 x ∈ d.O := d.sub d.mem
  set s : Fin d.k → A.Obj → A.W := fun i => extendZero d.O (d.s i) with hsdef
  have hs : ∀ i, IsSection A.P (s i) := fun i => isSection_extendZero d.O _
  have hrep : IsLocalRepOn A Λ d.O s d.σ := d.rep.extendZero
  set c' := 𝔤.c.restrictInter d.isOpen with hc'def
  have hc' : A.B.IsChart c' := 𝔤.isChart.restrict _ _
  have hsub : c'.φ.source ⊆ d.O := 𝔤.c.restrictInter_source_subset d.isOpen
  have hx' : A.X.PObj.levelVal 1 x ∈ c'.φ.source := ⟨𝔤.mem, hxO⟩
  let d' : LocalLinData A Λ x := ⟨d.O, d.isOpen, d.k, s, d.σ, hrep, c', hc', hsub, hx'⟩
  rw [linearization_eq hf d'] at hL
  obtain ⟨i, hi, rfl⟩ := (mem_support_linSumIntr_iff hsecf hrep.1 (fun j => (hrep.2.1 j).1) hsub hx' L).1 hL
  -- the smaller domain
  obtain ⟨U', hU's, hU'o, h0'⟩ := mem_nhds_iff.1 ((eventually_mem_restrictInter d.isOpen 𝔤.isOpen 𝔤.zero_mem 𝔤.mem hxO 𝔤.smooth_g 𝔤.maps_g 𝔤.g_zero).and ((show ∀ᶠ u in 𝓝 (0 : 𝔤.V 0), _ from hsupp).and (𝔤.isOpen.mem_nhds 𝔤.zero_mem)))
  have hU'U : U' ⊆ 𝔤.U := fun u hu => (hU's hu).2.2
  have hUd := (relOpen_univ hU'o).isScDomain
  have hg' : IsScSmooth U' 𝔤.g := (IsScSmooth.of_subset hUd hU'U 𝔤.smooth_g)
  have hgO' : MapsTo 𝔤.g U' c'.φ.model.O := fun u hu => (hU's hu).1
  set h : 𝔤.V 0 → 𝔤.c.F 0 := fun u => c'.principal f (𝔤.g u) - c'.principal (s i) (𝔤.g u) with hhdef
  have hh : IsScSmooth U' h := isScSmooth_along hU'o hfs (hrep.2.1 i) hc' hsub hg' hgO'
  have hh0 : h 0 = 0 := by
    have h1 : c'.principal f (c'.φ (A.X.PObj.levelVal 1 x)) = c'.principal (s i) (c'.φ (A.X.PObj.levelVal 1 x)) := by
      rw [principal_eq_fiberLin hx' (hsecf _), principal_eq_fiberLin hx' (hs i _)]
      exact congrArg _ (Subtype.ext hi.symm)
    rw [hhdef]
    simp only [𝔤.g_zero]
    exact sub_eq_zero.2 h1
  -- the branch over the germ has positive weight
  have hpos : ∀ u ∈ U', A.P (s i (𝔤.c.φ.symm (𝔤.g u))) = 𝔤.c.φ.symm (𝔤.g u) ∧ 0 < Λ (s i (𝔤.c.φ.symm (𝔤.g u))) := fun u hu => by
    have hy : 𝔤.c.φ.symm (𝔤.g u) ∈ d.O := hsub (c'.φ.symm_mapsTo (hgO' hu))
    have h1 : s i (𝔤.c.φ.symm (𝔤.g u)) ∈ suppAt Λ (𝔤.c.φ.symm (𝔤.g u)) := by rw [hrep.suppAt_eq hy]; exact ⟨i, rfl⟩
    exact h1
  have hnsm : ∀ b, IsScSmooth (E := 𝔤.V.prod 𝔤.c.F) (F := (𝔤.cb b).F) (U' ×ˢ (univ : Set (𝔤.c.F 0))) (fun p => 𝔤.n b p.1 p.2) := fun b =>
    IsScSmooth.of_subset ((relOpen_univ hU'o).prod_univ _).isScDomain (prod_mono hU'U subset_rfl) (𝔤.smooth_n b)
  have hnYsm : ∀ y, IsScSmooth (E := 𝔤.V.prod 𝔤.c.F) (F := G y) (U' ×ˢ (univ : Set (𝔤.c.F 0))) (fun p => 𝔤.nY y p.1 p.2) := fun y =>
    IsScSmooth.of_subset ((relOpen_univ hU'o).prod_univ _).isScDomain (prod_mono hU'U subset_rfl) (𝔤.smooth_nY y)
  -- the operators of the parts
  have hLb : ∀ b, ∃ Lb ∈ (linearization f (Λb b) (xb b)).support, ∀ v, ∃ α : A.X.PObj.tangentFiber (xb b), fiberCoord (𝔤.cb b).isChart (𝔤.memb b) α = scDeriv U' (𝔤.gb b) 0 v ∧
      scDeriv (E := 𝔤.V) (F := (𝔤.cb b).F) U' (fun u => 𝔤.n b u (h u)) 0 v = (𝔤.cb b).fiberLin (𝔤.memb b) (Lb α) := fun b => by
    obtain ⟨db⟩ := hΛb b
    refine exists_operator_along hf db hU'o h0' (𝔤.isChartb b) (𝔤.memb b) (IsScSmooth.of_subset hUd hU'U (𝔤.smooth_gb b)) ((𝔤.maps_gb b).mono_left hU'U) (𝔤.gb_zero b) (isScSmooth_linear_comp hU'o (hnsm b) hh) (by simp only [hh0, map_zero]) ?_
    filter_upwards [hU'o.mem_nhds h0'] with u hu
    obtain ⟨w', hw', hp', he⟩ := ((hU's hu).2.1 _ (hpos u hu).1 (hpos u hu).2).1 b
    refine ⟨w', hw', hp', ?_⟩
    rw [he, ← 𝔤.n_f b u (hU'U hu), ← map_sub]
    rfl
  choose Lb hLb hLbv using hLb
  -- the tangent vectors at the parts
  choose wb hwb using fun b => 𝔤.n_fib b w
  have hτ : ∀ b, ∃ τ : A.X.PObj.tangentFiber (xb b), Lb b τ = wb b := fun b => by
    obtain ⟨n, Wq, Tq, hTq⟩ := (𝔤.cb b).φ.model.isPartialQuadrant
    obtain ⟨τ, hτ⟩ := hgp b (Lb b) (hLb b) (𝔤.cb b).φ (𝔤.cb b).isChart (𝔤.memb b) n Wq Tq hTq (wb b)
    exact ⟨τ, hτ⟩
  choose τ hτ using hτ
  obtain ⟨v, hv, hvY⟩ := honto τ w
  obtain ⟨α, hα, hαL⟩ := scDeriv_along (c := c') (x := x) hU'o h0' hfs (hrep.2.1 i) hc' hsub hx' hi.symm hg' hgO' 𝔤.g_zero v
  have hα1 : fiberCoord 𝔤.c.isChart 𝔤.mem α = scDeriv 𝔤.U 𝔤.g 0 v :=
    (fiberCoord_restrictInter d.isOpen 𝔤.mem hx' α).symm.trans (hα.trans (congrArg (fun L : 𝔤.V 0 →L[ℝ] 𝔤.c.φ.model.E 0 => L v) (scDeriv_shrink hU'o hU'U h0' 𝔤.smooth_g.isSc1)))
  have hαr : α ∈ reducedTangentFiber hφ hxφ T := by
    obtain ⟨n, Wq, Tq, hTq⟩ := 𝔤.c.φ.model.isPartialQuadrant
    rw [reducedTangentFiber_eq (hφ := hφ) (hx := hxφ) (T := T) (hψ := 𝔤.c.isChart) (hx' := 𝔤.mem) (T' := Tq) hT hTq, reducedTangentFiber, Submodule.mem_comap, hα1]
    exact 𝔤.reduced v n Wq Tq hTq
  refine ⟨⟨α, hαr⟩, ?_⟩
  rw [LinearMap.domRestrict_apply]
  set La := toIntr c' hx' (subDeriv c' f (s i) (levelLift c'.φ 1 (A.X.PObj.levelVal 1 x))) α with hLa
  have hαL' : scDeriv U' h 0 v = 𝔤.c.fiberLin 𝔤.mem La := hαL
  refine (sub_eq_zero.1 (𝔤.inj (w - La) (fun b => ?_) fun y => ?_)).symm
  · obtain ⟨β, hβ, hβL⟩ := hLbv b v
    have hβτ : β = τ b := by
      rw [scDeriv_shrink hU'o hU'U h0' (𝔤.smooth_gb b).isSc1, hv b, fiberCoord_eq_coe, fiberCoord_eq_coe] at hβ
      exact (tangentFiberEquiv (𝔤.cb b).isChart (𝔤.memb b)).injective (Subtype.ext hβ)
    rw [(scDeriv_linear_comp hU'o h0' (hnsm b) hh hh0).2 v, hβτ, hτ b, hwb b, hαL'] at hβL
    rw [map_sub, map_sub, hβL, sub_self]
  · have h1 := (scDeriv_linear_comp hU'o h0' (hnYsm y) hh hh0).2 v
    have hfg : IsScSmooth 𝔤.U (fun u => 𝔤.c.principal f (𝔤.g u)) := by
      refine (IsScSmooth.comp (relOpen_univ 𝔤.isOpen).isScDomain 𝔤.c.relOpen.isScDomain (isScSmooth_principal_comp_r hfs 𝔤.isChart) 𝔤.smooth_g fun u hu => mem_U_of_mem_O 𝔤.c.isRetraction (𝔤.c.r_image ▸ 𝔤.maps_g hu)).congr
        (relOpen_univ 𝔤.isOpen).isScDomain fun u hu => ?_
      exact congrArg (𝔤.c.principal f) (StrongRetr.r_eq_self 𝔤.c.isRetraction (𝔤.c.r_image ▸ 𝔤.maps_g hu))
    have hsm := isScSmooth_linear_comp 𝔤.isOpen (𝔤.smooth_nY y) hfg
    have h2 : scDeriv (E := 𝔤.V) (F := G y) U' (fun u => 𝔤.nY y u (h u)) 0 = scDeriv (E := 𝔤.V) (F := G y) U' (fun u => 𝔤.nY y u (𝔤.c.principal f (𝔤.g u))) 0 := by
      refine scDeriv_congr hUd (IsScSmooth.of_subset hUd hU'U hsm).isSc1 (fun u hu => ?_) (by rw [ScBanach.mem_lvlSet, map_zero]; exact h0')
      have h3 := ((hU's hu).2.1 _ (hpos u hu).1 (hpos u hu).2).2 y
      change 𝔤.nY y u (𝔤.c.principal f (𝔤.g u)) = 𝔤.nY y u (𝔤.c.principal f (𝔤.g u) - (𝔤.c (s i (𝔤.c.φ.symm (𝔤.g u)))).2)
      rw [map_sub, h3, sub_zero]
    rw [h2, scDeriv_shrink hU'o hU'U h0' hsm.isSc1, show scDeriv (E := 𝔤.V) (F := G y) 𝔤.U (fun u => 𝔤.nY y u (𝔤.c.principal f (𝔤.g u))) 0 v = _ from hvY y, hαL'] at h1
    rw [map_sub, map_sub, h1, sub_self]

end PartGerm

end SBLocalization

end Polyfold
