import GWMemoir.P1OrSm3Chart

/-!
# The orientation of the section of the smooth chart of `Z_{0,3}(ℙ¹, [ℙ¹])`

HWZ, Memoirs AMS 248 no. 1179, Theorem 1.12 (p. 9); 2021 book, Definition 6.6.12 (p. 225),
Definition 6.6.16 (p. 225), Theorem 6.6.17 and the remarks after it (p. 275), Theorem 6.6.18.

## Generic part

* `p1o3Const`: the constant family of subspaces `N` over a space `Q`.
* `p1o3KRay b h`: the ray of the wedge of a basis `b` of `N`, carried to a submodule `M = N`.
* **`p1o3_cont_frame`**: for a continuous orientation (Definition 6.6.12) read in a chart `c`,
  and a path of zeros of `f` with `f'` onto along which the kernels `ker f'` read in `c` are one
  given subspace `N`, the tangent orientation at the start is the ray of the wedge of a basis of
  `N` iff it is at the end (`cont_tangentOr`, `p1g_cont_const`).

## The smooth chart

* **`p1o3_eventually_eq`**: a continuous orientation `o'` over an open part of a good set of
  `Γ_f` with `o'(p₀, 0) = p1OrMz p₀` has `o'(p, 0) = p1OrMz p` for all `p` near `p₀`: both read
  in `p1OrC p₀` the ray `p1KerRay p₀` (`p1o3_tangentOr_mz`; for `o'` along the segment paths
  `t ↦ φ₀⁻¹(φ₀(p₀, 0) + β(t)(φ₀(p, 0) − φ₀(p₀, 0)))` through Möbius points, `p1o3_cont_frame`).
* **`p1_sm_sectionOr_exists`**: there is an orientation `o_sm` of the section of `O_sm` in the
  sense of Definition 6.6.16 (`P1SmIsSectionOr`) with `o_sm(p, 0) = p1OrMz p` for all
  `p ∈ Conf₃` (`p1_sm_sectionOr_iff_local`).  By `p1OrMz_eq_iff`, `o_sm(p, 0)` read in
  `p1OrC p` is the orientation `p1OrEv p` of `ker S` induced through `d ev` from the complex
  orientation of `(S²)³`.
* `p1_sm_orSec_continuous`: `(p, ξ) ↦ ((p, 0), p1OrMz p)` is continuous into `O_f`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Metric Module Filter

noncomputable section

namespace GWMemoir

open Polyfold MPolyfold Polyfold.StrongRetr Polyfold.StrongBundle

/-! ## 1. Constant families and rays of bases -/

section Const

variable {Q : Type*} [TopologicalSpace Q] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The constant family `q ↦ N`** of subspaces over `Q`, of dimension `n = dim N`. -/
def p1o3Const (Q : Type*) [TopologicalSpace Q] (N : Submodule ℝ W) [FiniteDimensional ℝ N]
    {n : ℕ} (hn : finrank ℝ N = n) : SubspaceFamily Q W where
  L _ := N
  n := n
  finiteDimensional _ := inferInstance
  finrank_eq _ := hn
  exists_frame _ := ⟨univ, isOpen_univ, mem_univ _, fun i _ =>
    (Module.finBasisOfFinrankEq ℝ N hn i : W), fun _ => continuousOn_const, fun _ _ =>
      ⟨fun i => (Module.finBasisOfFinrankEq ℝ N hn i).2,
        (Module.finBasisOfFinrankEq ℝ N hn).linearIndependent.map' N.subtype
          (Submodule.ker_subtype N)⟩⟩

/-- Wedges of equal families are equal. -/
lemma p1o3_wedge_congr {M : Type*} [AddCommGroup M] [Module ℝ M] {k : ℕ} {v v' : Fin k → M}
    (h : v = v') (hk : k = finrank ℝ M) (hk' : k = finrank ℝ M) : wedge v hk = wedge v' hk' := by
  subst h; rfl

/-- Rays of equal nonzero vectors are equal. -/
lemma p1o3_ray_congr {M : Type*} [AddCommGroup M] [Module ℝ M] {v v' : M} (h : v = v')
    (hv : v ≠ 0) (hv' : v' ≠ 0) : rayOfNeZero ℝ v hv = rayOfNeZero ℝ v' hv' := by
  subst h; rfl

variable {M N : Submodule ℝ W} {n : ℕ}

/-- **The ray of the wedge of a basis `b` of `N`, carried to `M = N`.** -/
def p1o3KRay (b : Basis (Fin n) ℝ N) (hn : n = finrank ℝ N) (h : M = N) :
    Module.Ray ℝ (maxPow M) :=
  haveI : FiniteDimensional ℝ N := Module.Finite.of_basis b
  Module.Ray.map (maxPowEquiv (LinearEquiv.ofEq N M h.symm))
    (rayOfNeZero ℝ (wedge b hn) (wedge_basis_ne_zero' b hn))

/-- `p1o3KRay b h` is the ray of the wedge of the vectors `b j`, read in `M`. -/
lemma p1o3KRay_eq (b : Basis (Fin n) ℝ N) (hn : n = finrank ℝ N) (h : M = N)
    (hk : n = finrank ℝ M) (hne : wedge (fun j => (⟨(b j : W), h ▸ (b j).2⟩ : M)) hk ≠ 0) :
    p1o3KRay b hn h = rayOfNeZero ℝ (wedge (fun j => (⟨(b j : W), h ▸ (b j).2⟩ : M)) hk) hne := by
  have : FiniteDimensional ℝ N := Module.Finite.of_basis b
  rw [p1o3KRay, Module.Ray.map_apply]
  have e : maxPowEquiv (LinearEquiv.ofEq N M h.symm) (wedge b hn) =
      wedge (fun j => (⟨(b j : W), h ▸ (b j).2⟩ : M)) hk := by
    rw [maxPowEquiv_wedge]
    exact p1o3_wedge_congr (funext fun j => Subtype.ext rfl) _ _
  exact p1o3_ray_congr e _ _

end Const

/-! ## 2. Continuation of a constant frame along a path of zeros -/

section Path

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}
  [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]

/-- `ker f'(y)` read in `c` depends on `y` only. -/
lemma p1o3_linKer_congr {c : StrongBundleChart PX P}
    (hc : B.IsChart c) {y y' : X} (e : y = y') (hy : y ∈ c.φ.source) (hys : y ∈ PX.smoothSet)
    (hy' : y' ∈ c.φ.source) (hys' : y' ∈ PX.smoothSet) :
    c.linKer f (chartPtOf c hc hy hys).z = c.linKer f (chartPtOf c hc hy' hys').z := by
  subst e; rfl

/-- **A continuous orientation keeps the ray of a constant frame along a path of zeros**: let `o`
be read in a chart `c` as a continuous orientation over `U ∩ dom c` (Definition 6.6.12), `δ` an
sc-smooth path in `U ∩ dom c` of zeros of `f` with `f'` onto, along which `ker f'` read in `c` is
one given subspace `N`, and `b` a basis of `N`.  If the tangent orientation of `o` at `δ(0)` read in
`c` is the ray of `∧ b`, then so is the one at `δ(1)`. -/
theorem p1o3_cont_frame (hf : B.IsScFredholmSection f) {c : StrongBundleChart PX P}
    {hc : B.IsChart c} {U : Set X} {o : ∀ y (hy : y ∈ PX.smoothSet), Orx f hf y hy}
    (ho : IsContinuousOrientation f hf c hc (U := U ∩ c.φ.source) (V := U ∩ c.φ.source)
      inter_subset_right subset_rfl (fun y hy hys => toChartOr hf hys c hc hy.2 (o y hys)))
    {N : Submodule ℝ (c.φ.model.E 0)} {n : ℕ}
    (b : Basis (Fin n) ℝ N) (hn : n = finrank ℝ N)
    {δ : (Fin 1 → ℝ) → X} (hδs : (rnPolyfold 1).IsScSmoothMap PX δ)
    (hδV : ∀ q, δ q ∈ U ∩ c.φ.source) (hδ0 : ∀ q, IsZeroAt P f (δ q))
    (hδL : ∀ q, B.IsLinSurjAt f (δ q))
    (hker : ∀ q (hq : δ q ∈ c.φ.source) (hs : δ q ∈ PX.smoothSet),
      c.linKer f (chartPtOf c hc hq hs).z = N)
    {y₀ y₁ : X} (h₀ : δ (pt1 0) = y₀) (h₁ : δ (pt1 1) = y₁) (hy₀ : y₀ ∈ c.φ.source)
    (hy₁ : y₁ ∈ c.φ.source) (hs₀ : y₀ ∈ PX.smoothSet) (hs₁ : y₁ ∈ PX.smoothSet)
    (hz₀ : IsZeroAt P f y₀) (hz₁ : IsZeroAt P f y₁) (hL₀ : B.IsLinSurjAt f y₀)
    (hL₁ : B.IsLinSurjAt f y₁) (hN₀ : c.linKer f (chartPtOf c hc hy₀ hs₀).z = N)
    (hN₁ : c.linKer f (chartPtOf c hc hy₁ hs₁).z = N)
    (H : tangentOrAt f hf c hc hy₀ hs₀ hz₀ hL₀ (toChartOr hf hs₀ c hc hy₀ (o y₀ hs₀)) =
      p1o3KRay b hn hN₀) :
    tangentOrAt f hf c hc hy₁ hs₁ hz₁ hL₁ (toChartOr hf hs₁ c hc hy₁ (o y₁ hs₁)) =
      p1o3KRay b hn hN₁ := by
  subst h₀ h₁
  have : FiniteDimensional ℝ N := Module.Finite.of_basis b
  have hn' : finrank ℝ N = n := hn.symm
  set Λ := p1o3Const (Icc (0 : Fin 1 → ℝ) 1) N hn' with hΛdef
  have hΛ : ∀ q : Icc (0 : Fin 1 → ℝ) 1, Λ.L q = c.linKer f (chartPtOf c hc
      (hδV q).2 (hf.mem_smoothSet_of_isZeroAt (hδ0 q))).z :=
    fun q => (hker q _ _).symm
  have hcont := cont_tangentOr hf ho hδs hδV hδ0 hδL Λ hΛ
  have hli : LinearIndependent ℝ (fun j => (b j : c.φ.model.E 0)) :=
    b.linearIndependent.map' N.subtype (Submodule.ker_subtype N)
  have hconst := p1g_cont_const (Λ.congrL _ hΛ) (fun j => (b j : c.φ.model.E 0))
    (fun q j => by
      change (b j : c.φ.model.E 0) ∈ c.linKer f _
      rw [hker]; exact (b j).2) hli iccZero iccOne
  refine (hcont.symm.trans ?_).trans (hconst.trans ?_)
  · rw [H]
    exact congrArg _ (p1o3KRay_eq b hn hN₀ _ _)
  · exact (p1o3KRay_eq b hn hN₁ _ _).symm

omit [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))] in
/-- **The path `t ↦ φ⁻¹(φ(y₀) + β(t)(φ(y₁) − φ(y₀)))` is sc-smooth** when the segment lies in the
model of `φ` (`AffOrient.isScSmoothMap_cpath` without the affine reading). -/
theorem p1o3_isScSmoothMap_cpath (c : StrongBundleChart PX P) {y₀ y₁ : X}
    (hy₀ : y₀ ∈ c.φ.source) (hy₁ : y₁ ∈ c.φ.source) (hs₀ : y₀ ∈ PX.smoothSet)
    (hs₁ : y₁ ∈ PX.smoothSet) (hseg : ∀ q, AffOrient.segPt c y₀ y₁ q ∈ c.φ.model.O) :
    (rnPolyfold 1).IsScSmoothMap PX (AffOrient.cpath c y₀ y₁) := by
  have h₀ := (MPolyfold.mem_smoothSet_iff c.isChart hy₀).1 hs₀
  have h₁ := (MPolyfold.mem_smoothSet_iff c.isChart hy₁).1 hs₁
  have hd : IsScDomain (rnSc 1) univ := isScDomain_univ _
  have hq : IsScSmooth (E := rnSc 1) (F := ScBanach.const ℝ) univ
      fun q : Fin 1 → ℝ => AffOrient.bet (q 0) :=
    Examples.OrbifoldSquareInf.isScSmooth_rn_of_contDiff
      (AffOrient.contDiff_bet.comp (contDiff_apply ℝ ℝ 0))
  have hsub : c.φ y₁ - c.φ y₀ ∈ c.φ.model.E.smooth := c.φ.model.E.smooth.sub_mem h₁ h₀
  exact isScSmoothMap_rn_chart_symm c.isChart (IsScSmooth.add hd
    (isScSmooth_const_of_mem_smooth hd h₀) (IsScSmooth.smul hd hq
      (isScSmooth_const_of_mem_smooth hd hsub))) hseg

end Path

/-! ## 3. The smooth chart: `p1OrMz` is continuous -/

section Sm

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r)
  (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ) (hδ : 0 < δ 0) (hrS : r ≤ s2RegRad A)

local notation "ΨS" => p1SmUnif hA δ h0 hmono hr hrR d

/-- A point of `O_sm` whose `H₀`-coordinate in a product chart is `0` is a point `(p, 0)`. -/
lemma p1o3_eq_mz (p₀ : p1Conf3) {y : p1SmO hA δ h0 hmono r}
    (hy : (p1SmChart hA δ h0 hmono hr p₀ y).2 = 0) : y = p1Mz hA δ h0 hmono hr y.1 :=
  Prod.ext rfl (ULift.ext _ _ (Subtype.ext hy))

/-- The points of the segment path between `(p₀, 0)` and `(p, 0)` in `p1OrC p₀` are points
`(p_t, 0)`. -/
lemma p1o3_cpath_mz (p₀ p : p1Conf3) (q : Fin 1 → ℝ)
    (hq : AffOrient.segPt (p1OrC hA δ h0 hmono hr hrR d p₀) (p1Mz hA δ h0 hmono hr p₀)
      (p1Mz hA δ h0 hmono hr p) q ∈ (p1OrC hA δ h0 hmono hr hrR d p₀).φ.model.O) :
    AffOrient.cpath (p1OrC hA δ h0 hmono hr hrR d p₀) (p1Mz hA δ h0 hmono hr p₀)
      (p1Mz hA δ h0 hmono hr p) q = p1Mz hA δ h0 hmono hr (AffOrient.cpath
        (p1OrC hA δ h0 hmono hr hrR d p₀) (p1Mz hA δ h0 hmono hr p₀)
          (p1Mz hA δ h0 hmono hr p) q).1 := by
  apply p1o3_eq_mz hA δ h0 hmono hr p₀
  change ((p1OrC hA δ h0 hmono hr hrR d p₀).φ ((p1OrC hA δ h0 hmono hr hrR d p₀).φ.symm
    (AffOrient.segPt (p1OrC hA δ h0 hmono hr hrR d p₀) (p1Mz hA δ h0 hmono hr p₀)
      (p1Mz hA δ h0 hmono hr p) q))).2 = 0
  rw [(p1OrC hA δ h0 hmono hr hrR d p₀).φ.apply_symm_apply hq]
  change ((p1SmChart hA δ h0 hmono hr p₀) (p1Mz hA δ h0 hmono hr p₀)).2 + AffOrient.bet (q 0) •
    (((p1SmChart hA δ h0 hmono hr p₀) (p1Mz hA δ h0 hmono hr p)).2 -
      ((p1SmChart hA δ h0 hmono hr p₀) (p1Mz hA δ h0 hmono hr p₀)).2) = 0
  rw [p1SmChart_p1Mz_snd, p1SmChart_p1Mz_snd, sub_zero, smul_zero, add_zero]

/-- **A continuous orientation through `p1OrMz p₀` at `(p₀, 0)` is `p1OrMz p` at the points
`(p, 0)` near `(p₀, 0)`.**  `o'` is a continuous orientation over an open `U` inside a good set
`U'` of `Γ_f`.  Read in `C₀ = p1OrC p₀`, `o'` is a continuous orientation in the sense of
Definition 6.6.12 (`p1g_isContinuousOrientation`); along the path
`t ↦ φ₀⁻¹(φ₀(p₀, 0) + β(t)(φ₀(p, 0) − φ₀(p₀, 0)))`, which runs through points `(p_t, 0)` where
`ker f' = ker S`, its tangent orientation keeps the ray of `∧ p1KerBasis p₀`
(`p1o3_cont_frame`), which is that of `p1OrMz p` (`p1o3_tangentOr_mz`). -/
theorem p1o3_eventually_eq {U U' : Set (p1SmO hA δ h0 hmono r)}
    {o' : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hA G δ h0 hmono hr hrR d)
      (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection y hy}
    (ho' : IsContOrOn (p1OrL hA G δ h0 hmono hr hrR d hδ hrS) U o')
    (hG : (p1OrL hA G δ h0 hmono hr hrR d hδ hrS).Good U') (hUU' : U ⊆ U') (p₀ : p1Conf3)
    (hU₀ : p1Mz hA δ h0 hmono hr p₀ ∈ U)
    (hval : o' (p1Mz hA δ h0 hmono hr p₀) (p1Mz_mem_smoothSet hA δ h0 hmono hr p₀) =
      p1OrMz hA G δ h0 hmono hr hrR d hδ hrS p₀) :
    ∀ᶠ p in 𝓝 p₀, o' (p1Mz hA δ h0 hmono hr p) (p1Mz_mem_smoothSet hA δ h0 hmono hr p) =
      p1OrMz hA G δ h0 hmono hr hrR d hδ hrS p := by
  have := paracompactSpace_rn_prod (ΨS).P
  have := paracompactSpace_rn_pullback (p1OrBun hA δ h0 hmono hr hrR d)
  have := paracompactSpace_rn_rn_prod (ΨS).P
  have := paracompactSpace_rn_rn_pullback (p1OrBun hA δ h0 hmono hr hrR d)
  have hc₀ := p1OrC_isChart hA δ h0 hmono hr hrR d p₀
  have hIC := p1g_isContinuousOrientation (p1Or_isTame hA δ h0 hmono hr hrR d)
    (p1Or_bump hA δ h0 hmono hr hrR d) (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS)
    (p1Or_bump hA δ h0 hmono hr hrR d).hasScPlusSectionsThrough ho' hUU' hG hc₀
  have hsrc₀ : p1Mz hA δ h0 hmono hr p₀ ∈ (p1SmChart hA δ h0 hmono hr p₀).source :=
    mem_p1SmChart_source hA δ h0 hmono hr (p1Mz hA δ h0 hmono hr p₀)
  have hs₀ := p1Mz_mem_smoothSet hA δ h0 hmono hr p₀
  -- the open set `W` of the model over `U`, and a ball in it
  have hWo : IsOpen ((p1SmChart hA δ h0 hmono hr p₀).model.O ∩
      (p1SmChart hA δ h0 hmono hr p₀).symm ⁻¹' U) :=
    (p1SmChart hA δ h0 hmono hr p₀).continuousOn_invFun.isOpen_inter_preimage
      (p1SmChart_isOpen_O hA δ h0 hmono hr p₀) ho'.1
  have hv₀W : (p1SmChart hA δ h0 hmono hr p₀) (p1Mz hA δ h0 hmono hr p₀) ∈
      (p1SmChart hA δ h0 hmono hr p₀).model.O ∩ (p1SmChart hA δ h0 hmono hr p₀).symm ⁻¹' U := by
    refine ⟨(p1SmChart hA δ h0 hmono hr p₀).mapsTo_model _ hsrc₀, ?_⟩
    change (p1SmChart hA δ h0 hmono hr p₀).symm ((p1SmChart hA δ h0 hmono hr p₀) _) ∈ U
    rw [(p1SmChart hA δ h0 hmono hr p₀).symm_apply_apply hsrc₀]; exact hU₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo _ hv₀W
  have hmzc : Continuous fun p : p1Conf3 => p1Mz hA δ h0 hmono hr p :=
    continuous_id.prodMk continuous_const
  have hsrcN := (p1SmChart hA δ h0 hmono hr p₀).isOpen_source.mem_nhds hsrc₀
  have hE1 : ∀ᶠ p in 𝓝 p₀, p1Mz hA δ h0 hmono hr p ∈ (p1SmChart hA δ h0 hmono hr p₀).source :=
    hmzc.continuousAt.preimage_mem_nhds hsrcN
  have hE2 : ∀ᶠ p in 𝓝 p₀, (p1SmChart hA δ h0 hmono hr p₀) (p1Mz hA δ h0 hmono hr p) ∈
      ball ((p1SmChart hA δ h0 hmono hr p₀) (p1Mz hA δ h0 hmono hr p₀)) ε :=
    (((p1SmChart hA δ h0 hmono hr p₀).continuousOn_toFun.continuousAt hsrcN).comp
      hmzc.continuousAt).preimage_mem_nhds (ball_mem_nhds _ hε)
  filter_upwards [hE1, hE2, p1o3_sig_eventually p₀] with p hp1 hp2 hp3
  have hs := p1Mz_mem_smoothSet hA δ h0 hmono hr p
  -- the segment path
  have hseg : ∀ q, AffOrient.segPt (p1OrC hA δ h0 hmono hr hrR d p₀) (p1Mz hA δ h0 hmono hr p₀)
      (p1Mz hA δ h0 hmono hr p) q ∈ (p1SmChart hA δ h0 hmono hr p₀).model.O ∩
        (p1SmChart hA δ h0 hmono hr p₀).symm ⁻¹' U := fun q =>
    hball ((convex_ball _ ε).add_smul_sub_mem (mem_ball_self hε) hp2 (AffOrient.bet_mem _))
  have hγsrc : ∀ q, AffOrient.cpath (p1OrC hA δ h0 hmono hr hrR d p₀)
      (p1Mz hA δ h0 hmono hr p₀) (p1Mz hA δ h0 hmono hr p) q ∈
        (p1SmChart hA δ h0 hmono hr p₀).source := fun q =>
    (p1SmChart hA δ h0 hmono hr p₀).symm_mapsTo (hseg q).1
  have hγU : ∀ q, AffOrient.cpath (p1OrC hA δ h0 hmono hr hrR d p₀)
      (p1Mz hA δ h0 hmono hr p₀) (p1Mz hA δ h0 hmono hr p) q ∈ U := fun q => (hseg q).2
  have hmz : ∀ q, AffOrient.cpath (p1OrC hA δ h0 hmono hr hrR d p₀) (p1Mz hA δ h0 hmono hr p₀)
      (p1Mz hA δ h0 hmono hr p) q = p1Mz hA δ h0 hmono hr (AffOrient.cpath
        (p1OrC hA δ h0 hmono hr hrR d p₀) (p1Mz hA δ h0 hmono hr p₀)
          (p1Mz hA δ h0 hmono hr p) q).1 :=
    fun q => p1o3_cpath_mz hA δ h0 hmono hr hrR d p₀ p q (hseg q).1
  have hγ0 : ∀ q, IsZeroAt (p1BunData_sm hA δ h0 hmono (ΨS)).p (p1OrSec hA G δ h0 hmono hr hrR d)
      (AffOrient.cpath (p1OrC hA δ h0 hmono hr hrR d p₀) (p1Mz hA δ h0 hmono hr p₀)
        (p1Mz hA δ h0 hmono hr p) q) := fun q => by
    rw [hmz q]; exact p1Mz_isZeroAt hA G δ h0 hmono hr hrR d _
  have hγL : ∀ q, (p1OrBun hA δ h0 hmono hr hrR d).IsLinSurjAt (p1OrSec hA G δ h0 hmono hr hrR d)
      (AffOrient.cpath (p1OrC hA δ h0 hmono hr hrR d p₀) (p1Mz hA δ h0 hmono hr p₀)
        (p1Mz hA δ h0 hmono hr p) q) := fun q => by
    rw [hmz q]; exact p1Mz_isLinSurjAt hA G δ h0 hmono hr hrR d hδ _
  have hγs := p1o3_isScSmoothMap_cpath (p1OrC hA δ h0 hmono hr hrR d p₀) hsrc₀ hp1 hs₀ hs
    fun q => (hseg q).1
  have hker : ∀ q (hq : AffOrient.cpath (p1OrC hA δ h0 hmono hr hrR d p₀)
        (p1Mz hA δ h0 hmono hr p₀) (p1Mz hA δ h0 hmono hr p) q ∈
          (p1OrC hA δ h0 hmono hr hrR d p₀).φ.source)
      (hqs : AffOrient.cpath (p1OrC hA δ h0 hmono hr hrR d p₀) (p1Mz hA δ h0 hmono hr p₀)
        (p1Mz hA δ h0 hmono hr p) q ∈ (ΨS).P.smoothSet),
      (p1OrC hA δ h0 hmono hr hrR d p₀).linKer (p1OrSec hA G δ h0 hmono hr hrR d)
        (chartPtOf (p1OrC hA δ h0 hmono hr hrR d p₀) hc₀ hq hqs).z = p1KerS hA G δ h0 hmono :=
    fun q hq hqs => (p1o3_linKer_congr hc₀ (hmz q) hq hqs ((hmz q) ▸ hq) ((hmz q) ▸ hqs)).trans
      (p1o3_linKer hA G δ h0 hmono hr hrR d p₀ _ _ _)
  have hN₀ := p1o3_linKer hA G δ h0 hmono hr hrR d p₀ p₀ hsrc₀ hs₀
  have hN := p1o3_linKer hA G δ h0 hmono hr hrR d p₀ p hp1 hs
  have hsig₀ : 0 < p1o3Sig p₀ p₀ * p1o3Sig p₀ p₀ := mul_self_pos.2 (p1o3_sig_self_ne p₀)
  have H₀ := (congrArg (fun o => tangentOrAt (p1OrSec hA G δ h0 hmono hr hrR d)
      (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection
      (p1OrC hA δ h0 hmono hr hrR d p₀) hc₀ hsrc₀ hs₀ (p1Mz_isZeroAt hA G δ h0 hmono hr hrR d p₀)
      (p1Mz_isLinSurjAt hA G δ h0 hmono hr hrR d hδ p₀)
      (toChartOr (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection hs₀
        (p1OrC hA δ h0 hmono hr hrR d p₀) hc₀ hsrc₀ o)) hval).trans
    (p1o3_tangentOr_mz hA G δ h0 hmono hr hrR d hδ hrS p₀ p₀ hsrc₀ hsig₀)
  have H₁ := p1o3_cont_frame _ hIC (p1KerBasis hA G δ h0 hmono p₀)
    (p1_finrank_kerS hA G δ h0 hmono).symm hγs (fun q => ⟨hγU q, hγsrc q⟩) hγ0 hγL hker
    (AffOrient.IsAffChart.cpath_zero hsrc₀) (AffOrient.IsAffChart.cpath_one hp1) hsrc₀ hp1 hs₀
    hs
    (p1Mz_isZeroAt hA G δ h0 hmono hr hrR d p₀) (p1Mz_isZeroAt hA G δ h0 hmono hr hrR d p)
    (p1Mz_isLinSurjAt hA G δ h0 hmono hr hrR d hδ p₀)
    (p1Mz_isLinSurjAt hA G δ h0 hmono hr hrR d hδ p) hN₀ hN H₀
  have H₂ := p1o3_tangentOr_mz hA G δ h0 hmono hr hrR d hδ hrS p₀ p hp1 hp3
  exact (toChartOr _ _ _ _ _).injective
    ((tangentOrAt _ _ _ _ _ _ _ _).injective (H₁.trans H₂.symm))

/-- **The orientation of the smooth chart** (Definition 6.6.16 on `O_sm`, Theorem 6.6.17): there
is an orientation `o_sm` of the section of `O_sm` with `o_sm(p, 0) = p1OrMz p` for every `p`
(`p1_sm_sectionOr_iff_local`, with the continuous orientation through `p1OrMz p₀` of
`exists_isContOrOn` and `p1o3_eventually_eq`). -/
theorem p1_sm_sectionOr_exists :
    ∃ o : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hA G δ h0 hmono hr hrR d)
        (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection y hy,
      P1SmIsSectionOr hA G δ h0 hmono hr hrR d hδ hrS o ∧
        ∀ (p : p1Conf3) (hs : p1Mz hA δ h0 hmono hr p ∈ (ΨS).P.smoothSet),
          o (p1Mz hA δ h0 hmono hr p) hs = p1OrMz hA G δ h0 hmono hr hrR d hδ hrS p := by
  refine (p1_sm_sectionOr_iff_local hA G δ h0 hmono hr hrR d hδ hrS).2 fun x₀ => ?_
  obtain ⟨U, o', ho', ⟨U', hG, hUU'⟩, hmem⟩ :=
    exists_isContOrOn (p1OrL hA G δ h0 hmono hr hrR d hδ hrS)
      (orSec (p1OrSm0 hA G δ h0 hmono hr hrR d hδ hrS) (p1SmHtpy hA δ h0 hmono hr (0, x₀)))
  refine ⟨U, o', ho', hmem.1, ?_⟩
  have e₀ : (ΨS).P.smoothVal (p1SmHtpy hA δ h0 hmono hr (0, x₀)) =
      p1Mz hA δ h0 hmono hr ((ΨS).P.smoothVal x₀).1 := p1SmHtpy_zero hA δ h0 hmono hr x₀
  have hU₀ : p1Mz hA δ h0 hmono hr ((ΨS).P.smoothVal x₀).1 ∈ U := e₀ ▸ hmem.1
  have hval : o' (p1Mz hA δ h0 hmono hr ((ΨS).P.smoothVal x₀).1)
      (p1Mz_mem_smoothSet hA δ h0 hmono hr _) =
      p1OrMz hA G δ h0 hmono hr hrR d hδ hrS ((ΨS).P.smoothVal x₀).1 :=
    ((p1o2_or_congr hA G δ h0 hmono hr hrR d hδ hrS e₀ _ _ hmem.2).symm).trans
      (p1OrSm0_mz hA G δ h0 hmono hr hrR d hδ hrS _ _)
  have hev := p1o3_eventually_eq hA G δ h0 hmono hr hrR d hδ hrS ho' hG hUU' _ hU₀ hval
  have hc : Continuous fun x : (ΨS).P.SmoothLevel => ((ΨS).P.smoothVal x).1 :=
    continuous_fst.comp (ΨS).P.continuous_smoothVal
  filter_upwards [hc.continuousAt.eventually hev] with x hx
  have e := p1SmHtpy_zero hA δ h0 hmono hr x
  refine p1o2_or_congr hA G δ h0 hmono hr hrR d hδ hrS e.symm
    (p1Mz_mem_smoothSet hA δ h0 hmono hr _) _ ?_
  exact (p1OrSm0_mz hA G δ h0 hmono hr hrR d hδ hrS _ _).trans hx.symm

/-- **`(p, ξ) ↦ ((p, 0), p1OrMz p)` is continuous into `O_f`** (`p1_sm_sectionOr_iff` with
`p1_sm_sectionOr_exists`). -/
theorem p1_sm_orSec_continuous :
    @Continuous _ _ _ (orTopology (p1OrL hA G δ h0 hmono hr hrR d hδ hrS))
      fun x => orSec (p1OrSm0 hA G δ h0 hmono hr hrR d hδ hrS)
        (p1SmHtpy hA δ h0 hmono hr (0, x)) := by
  obtain ⟨o, ho, hmz⟩ := p1_sm_sectionOr_exists hA G δ h0 hmono hr hrR d hδ hrS
  refine (p1_sm_sectionOr_iff hA G δ h0 hmono hr hrR d hδ hrS _).1 ⟨o, ho, fun x => ?_⟩
  have e := p1SmHtpy_zero hA δ h0 hmono hr x
  refine p1o2_or_congr hA G δ h0 hmono hr hrR d hδ hrS e.symm
    (p1Mz_mem_smoothSet hA δ h0 hmono hr _) _ ?_
  exact (hmz _ _).trans (p1OrSm0_mz hA G δ h0 hmono hr hrR d hδ hrS _ _).symm

end Sm

end GWMemoir
