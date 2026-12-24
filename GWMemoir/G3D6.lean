import GWMemoir.G3D4
import GWMemoir.G1WF4
import Polyfold.Chapter15.CanonicalLiftContinuityLocalKer
import Polyfold.Chapter15.CylinderFrameConventionLocalRestr
import Polyfold.Chapter12.RestrictionLocalIso

/-!
# The orientation of the kernel in a general chart

2021 book, Definition 6.6.2 and Theorem 15.4.1 (pp. 701-702); memoir, Theorem 4.6 (p. 101).

* **`g3d_frWt_loc`**: the signed weight of a frame for the canonical orientation, for a local
  representation of the multisection by local sc⁺-sections, read in charts with small domain.
* `g3d_ray_restr`: positivity of a frame of a kernel in a chart and in its restriction.
* `g3d_ray_iso`: positivity of a frame of a kernel and local isomorphisms of strong bundles.
* **`g3d_frWt_mdl`**: let `L` be a local isomorphism from a strong bundle to the bundle of the model
  `(τ, w) ↦ D_τ w` and let the branches read as `r κ_τ(t) conj(br τ l) e₀`, `r ≠ 0`, `dim E = 2`.
  At a point read as `(τ, e)`, `e` a constant map, and for the complex orientation the signed weight
  of the frame `((0, e₁), (0, J e₁))` is `-Λ(f(y))`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology ComplexConjugate
open Set Function Filter Module Metric

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.SBLocalization StrongBundle StrongRetr MPolyfold Linearization15
  EpGroupoid Polyfold.CylinderSobolev

/-! ## 1. The signed weight, with local sections -/

section Wt

universe u

variable {A : SEP.{u}} {f : A.Obj → A.W} {y : A.Obj}

open scoped Classical in
/-- **The signed weight of a frame for the canonical orientation**, read in charts: for every
neighbourhood `O₁` of `y` there is a chart over `O₁ ∩ O'` in which, for every branch `s_j` with
`s_j(y) = f(y)`, the operator `(f - s_j)'(y)` is onto with kernel of dimension `n` and `v` is a
positive frame of it iff `P`. -/
theorem g3d_frWt_loc {Λ : A.W → ℚ≥0} {hf : A.B.IsScFredholmSection f}
    {hsec : A.B.HasScPlusSectionsThrough}
    {o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf y hy} {n : ℕ}
    {T : A.Obj → A.X.PObj.OrTangent →₀ ℚ} (h : IsCanonicalFor Λ hf hsec o n T)
    (hy : y ∈ EpGroupoid.supp (fun z => (Λ (f z) : ℚ))) (hys : y ∈ A.X.PObj.smoothSet)
    {Z W : Set A.Obj} (hW : IsOpen W) (hyW : y ∈ W) (hyZ : y ∈ Z) {q : ℚ}
    (hΘ : ∀ z ∈ W, (Λ (f z) : ℚ) = Z.indicator (fun _ => q) z)
    {O' : Set A.Obj} (hO' : IsOpen O') {k : ℕ} {sb : Fin k → A.Obj → A.W}
    {σ : Fin k → ℚ≥0} (hrep : IsLocalRepOn A Λ O' sb σ) (v : Fin n → A.X.PObj.TangentSpace)
    (P : Prop)
    (hloc : ∀ O₁ : Set A.Obj, IsOpen O₁ → y ∈ O₁ → ∃ (c : StrongBundleChart A.X.PObj A.P)
      (hc : A.B.IsChart c) (hyc : y ∈ c.φ.source) (_ : c.φ.source ⊆ O₁) (h2 : c.φ.source ⊆ O'),
      ∀ j, ∀ hj : f y = sb j y, ∃ (hsu : Surjective (subOp hf.isScSmooth (hrep.2.1 j)
          (chartPtOf c hc hyc hys) h2 hj))
        (hn : finrank ℝ ↥((LinearMap.ker ((subOp hf.isScSmooth (hrep.2.1 j)
          (chartPtOf c hc hyc hys) h2 hj : ↥(chartPtOf c hc hyc hys).T →L[ℝ]
            ↥(chartPtOf c hc hyc hys).K) : ↥(chartPtOf c hc hyc hys).T →ₗ[ℝ]
              ↥(chartPtOf c hc hyc hys).K)).map ((chartPtOf c hc hyc hys).T.subtypeL :
          ↥(chartPtOf c hc hyc hys).T →ₗ[ℝ] (chartPtOf c hc hyc hys).c.φ.model.E 0)) = n),
        v ∈ kerFrames hf hO' (hrep.2.1 j) (chartPtOf c hc hyc hys) h2 hj hys hsec hsu
          (toChartOr hf hys c hc hyc (o y hys)) (A.X.PObj.submanifoldTangent Z y) hn ↔ P) :
    G1WLat.frWt (T y) v = (if P then 1 else -1) * ((Λ (f y) : ℚ) : ℝ) := by
  obtain ⟨K, hc, hn, hR⟩ := h.2 y hy
  rw [hR y K.mem_U hys]
  obtain ⟨c₁, hcc, hyc, hsub, hsub', hall⟩ := hloc K.O K.isOpen_O (K.U_subset K.mem_U)
  have hsign : ∀ i, y ∈ K.M i →
      ((((K.toOrientedTame hc hn).orient i).tangent y).IsPos v ↔ P) := by
    intro i hyi
    obtain ⟨j, hj, hjeq⟩ := K.exists_subOp_eq hf hsec hyi hys hO' hrep hcc hyc hsub hsub'
    have hT : A.X.PObj.submanifoldTangent (K.M i) y = A.X.PObj.submanifoldTangent Z y :=
      submanifoldTangent_congr (hW.inter K.isOpen_U) ⟨hyW, K.mem_U⟩
        (M_inter_eq_of_const K.toLocalBranchingStructure hyW hΘ hyZ i)
    set p := chartPtOf _ hcc hyc hys with hp
    have hsurj := K.surj_pt hf hyi p hsub
    have hdim := (K.finrank_ker_pt hf hyi p hsub).trans (hn i)
    obtain ⟨hsurj', hdim', hiff⟩ := hall j hj.symm
    rw [← hiff, ← mem_kerFrames_congr_op hf K.isOpen_O hO' (K.isScPlus i) (hrep.2.1 j)
      p hsub hsub' (K.eq_of_mem hyi) hj.symm hys hsec hjeq hsurj hsurj' _ _ hdim hdim' v, ← hT]
    have ht : ((K.toOrientedTame hc hn).orient i).tangent y = K.orTangent hf hsec o i y :=
      KernelBranching.tangent_cast_aux (hn i) (K.orient hc i) y
    rw [ht]
    change (∃ e : K.dim i = n, (fun l => v (Fin.cast e l)) ∈ K.frames hf hsec o i y) ↔ _
    rw [K.frames_eq_pt hf hsec o hyi p hsub]
    refine ⟨fun ⟨e, hm⟩ => ?_, fun hm => ⟨hn i, ?_⟩⟩
    · exact (t4zl_kerFrames_cast hf K.isOpen_O (K.isScPlus i) p hsub (K.eq_of_mem hyi) hys hsec
        hsurj _ _ e _ v).1 hm
    · exact (t4zl_kerFrames_cast hf K.isOpen_O (K.isScPlus i) p hsub (K.eq_of_mem hyi) hys hsec
        hsurj _ _ (hn i) _ v).2 hm
  change G1WLat.frWt ((K.toOrientedTame hc hn).toOriented.orientedSum y) v = _
  rw [G1WLat.frWt_orientedSum, K.eq_sum y K.mem_U, Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_comm]
  congr 1
  exact if_congr (hsign i (Finset.mem_filter.1 hi).2) rfl rfl

end Wt

/-! ## 2. Positive frames of a kernel in different charts -/

section Ray

universe u v u' v'

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {X' : Type u'} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type v'} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})] {B' : StrongBundle PX' P'}
  {f : X → Y} {f' : X' → Y'} {x : X}

/-- The tuple `w` is a basis of `ker S`, `S ∈ Lin(f, x)` onto, positive for the orientation induced
by `o`. -/
def G3dPos (p : ChartPoint B x) {hf : B.IsScFredholmSection f} (o : p.Or f hf)
    {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) (hs : Surjective S) {n : ℕ}
    (w : Fin n → p.c.φ.model.E 0) : Prop :=
  ∃ (hn : n = finrank ℝ ↥((LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)).map
      (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0)))
    (hm : ∀ i, w i ∈ (LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)).map
      (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0))
    (hne : wedge (fun i => (⟨w i, hm i⟩ : ↥((LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)).map
      (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0)))) hn ≠ 0),
    p.orKer o hS hs rfl = rayOfNeZero ℝ _ hne

/-- If the orientation of the kernel is opposite to the one of `u`, then `u` is not positive. -/
theorem g3d_not_pos (p : ChartPoint B x) {hf : B.IsScFredholmSection f} (o : p.Or f hf)
    {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) (hs : Surjective S) {n : ℕ}
    {N : Submodule ℝ (p.c.φ.model.E 0)}
    (hN : (LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)).map
      (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0) = N) (hn : n = finrank ℝ N) (u : Fin n → N)
    (hu : wedge u hn ≠ 0) (h : p.orKer o hS hs hN = -rayOfNeZero ℝ _ hu) :
    ¬ G3dPos p o hS hs fun i => (u i).1 := by
  subst hN
  rintro ⟨hn', hm, hne, h'⟩
  exact Module.Ray.ne_neg_self _ (h'.symm.trans h)

/-- **Positive frames in a chart and in a restriction of it.** -/
theorem g3d_ray_restr (p : ChartPoint B x) {V : Set X} (hV : IsOpen V) (hx : x ∈ V)
    (hf : B.IsScFredholmSection f) (hxs : x ∈ PX.smoothSet) (o : (p.restr hV hx).Or f hf)
    {S : ↥(p.restr hV hx).T →L[ℝ] ↥(p.restr hV hx).K} (hS : S ∈ (p.restr hV hx).linSet f)
    {S' : ↥p.T →L[ℝ] ↥p.K} (hS' : S' ∈ p.linSet f) (hs' : Surjective S')
    (hSS : ∀ (v : ↥(p.restr hV hx).T) (v' : ↥p.T), (v'.1 : p.c.φ.model.E 0) = v.1 →
      (S' v' : p.c.F 0) = (S v).1) {n : ℕ} (w : Fin n → p.c.φ.model.E 0)
    (hn : n = finrank ℝ ↥((LinearMap.ker (S' : ↥p.T →ₗ[ℝ] ↥p.K)).map
      (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0))) :
    ∃ (hs : Surjective S) (_ : n = finrank ℝ ↥((LinearMap.ker
        (S : ↥(p.restr hV hx).T →ₗ[ℝ] ↥(p.restr hV hx).K)).map
      ((p.restr hV hx).T.subtypeL : ↥(p.restr hV hx).T →ₗ[ℝ] (p.restr hV hx).c.φ.model.E 0))),
      G3dPos (p.restr hV hx) o hS hs w ↔ G3dPos p ((p.restr hV hx).orTransfer p hf hxs o) hS' hs' w
      := by
  let pr := p.restr hV hx
  have hconj : ∀ v, S' (pr.transferT p v) = pr.transferK p (S v) := fun v =>
    Subtype.ext ((hSS v _ (p.coe_transferT_restr hV hx v)).trans
      (p.coe_transferK_restr hV hx (S v)).symm)
  have hs : Surjective S := fun k => by
    obtain ⟨v', hv'⟩ := hs' (pr.transferK p k)
    obtain ⟨v, rfl⟩ := (pr.transferT p).surjective v'
    exact ⟨v, (pr.transferK p).injective ((hconj v).symm.trans hv')⟩
  have hn₁ := hn.trans (conjKerEquivOfMap (pr.transferT p) (pr.transferK p) hconj pr.T.subtypeL
    Subtype.val_injective rfl p.T.subtypeL Subtype.val_injective rfl).finrank_eq.symm
  refine ⟨hs, hn₁, ?_⟩
  have key := pr.exists_ray_orKer_conj_iff p hf hf (pr.transferT p) (pr.transferK p) _root_.id
    injective_id (p.coe_transferT_restr hV hx) (pr.transfer_mem_linSet p hf hxs) o hS hS' hconj hs
    hs' rfl rfl hn₁ hn w w fun _ => rfl
  constructor
  · rintro ⟨_, h⟩
    exact ⟨hn, key.2 h⟩
  · rintro ⟨_, h⟩
    exact ⟨hn₁, key.1 h⟩

/-- **Positive frames and local isomorphisms of strong bundles**: read in the chart carried by `L`,
the orientation of a kernel is the same. -/
theorem g3d_ray_iso {U : Set X} {U' : Set X'} (L : StrongBundle.LocalIso B B' U U')
    (hf : B.IsScFredholmSection f) (hf' : B'.IsScFredholmSection f')
    (hfL : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U) (hsec : B.HasScPlusSectionsThrough)
    (hsec' : B'.HasScPlusSectionsThrough) (ha : x ∈ U) (has : x ∈ PX.smoothSet)
    (p : ChartPoint B' (L.ϕ x)) (hp : p.c.φ.source ⊆ U')
    (o : Orx f' hf' (L.ϕ x) ((L.mem_smoothSet_iff ha).1 has))
    {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f') (hs : Surjective S)
    {S₁ : ↥(L.mpullPt p hp ha rfl).T →L[ℝ] ↥(L.mpullPt p hp ha rfl).K}
    (hS₁ : S₁ ∈ (L.mpullPt p hp ha rfl).linSet f) (hs₁ : Surjective S₁)
    (hSS : ∀ v, S₁ (L.mcastT p hp ha rfl v) = L.mcastK p hp ha rfl (S v)) {n : ℕ}
    (w : Fin n → p.c.φ.model.E 0) :
    G3dPos (L.mpullPt p hp ha rfl) ((orxPt B x has).orTransfer (L.mpullPt p hp ha rfl) hf has
        (L.orxVia hf hf' hfL hsec hsec' ha has o)) hS₁ hs₁ w ↔
      G3dPos p ((orxPt B' (L.ϕ x) ((L.mem_smoothSet_iff ha).1 has)).orTransfer p hf'
        ((L.mem_smoothSet_iff ha).1 has) o) hS hs w := by
  have h1 := L.orTransfer_mpullPt_orxViaAt hf hf' hfL hsec hsec' ha has rfl p hp o
  change (orxPt B x has).orTransfer (L.mpullPt p hp ha rfl) hf has
    (L.orxVia hf hf' hfL hsec hsec' ha has o) = _ at h1
  rw [h1]
  have key := fun hn hn' => p.exists_ray_orKer_conj_iff (L.mpullPt p hp ha rfl) hf' hf
    (L.mcastT p hp ha rfl) (L.mcastK p hp ha rfl) _root_.id injective_id (fun _ => rfl)
    (StrongBundle.LocalIso.mcastT_mem (StrongBundle.LocalIso.linSet_mpullPt hf hf' hfL hsec hsec'
      has ((L.mem_smoothSet_iff ha).1 has)))
    ((orxPt B' (L.ϕ x) ((L.mem_smoothSet_iff ha).1 has)).orTransfer p hf'
        ((L.mem_smoothSet_iff ha).1 has) o) hS hS₁ hSS hs hs₁ rfl rfl hn hn' w w fun _ => rfl
  have e := (conjKerEquivOfMap (L.mcastT p hp ha rfl) (L.mcastK p hp ha rfl) hSS p.T.subtypeL
    Subtype.val_injective rfl (L.mpullPt p hp ha rfl).T.subtypeL Subtype.val_injective
      rfl).finrank_eq
  constructor
  · rintro ⟨hn, h⟩
    exact ⟨hn.trans e.symm, (key _ hn).1 h⟩
  · rintro ⟨hn, h⟩
    exact ⟨hn.trans e, (key hn _).2 h⟩

/-- The chart point of a carried chart is the carried chart point. -/
theorem g3d_chartPt_iso {U : Set X} {U' : Set X'} (L : StrongBundle.LocalIso B B' U U')
    (ha : x ∈ U) (has : x ∈ PX.smoothSet) (p : ChartPoint B' (L.ϕ x)) (hp : p.c.φ.source ⊆ U') :
    chartPtOf (L.mpullPt p hp ha rfl).c (L.mpullPt p hp ha rfl).isChart
      (L.mpullPt p hp ha rfl).mem_source has = L.mpullPt p hp ha rfl := by
  have hz : (exists_lift_of_smooth (L.mpullPt p hp ha rfl).c (L.mpullPt p hp ha rfl).mem_source
      has).choose = (L.mpullPt p hp ha rfl).z :=
    (L.mpullPt p hp ha rfl).c.φ.model.E.toBase_injective 1
      ((exists_lift_of_smooth (L.mpullPt p hp ha rfl).c (L.mpullPt p hp ha rfl).mem_source
        has).choose_spec.trans (L.mpullPt p hp ha rfl).toBase_z.symm)
  unfold chartPtOf chartPt
  congr 1

end Ray

/-! ## 3. The sign at a constant map -/

section Mdl

universe u

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Y Z : ScBanach} {R : Y 0 →ₗ[ℝ] (G1yaT → E)} {S : Z 0 →ₗ[ℝ] (G1yaT → E)}
  (hY : G2bRd Y 3 R) (hZ : G2bRd Z 2 S) {J : E →L[ℝ] E} (hJ : ∀ x, J (J x) = -x)
  (u₀ : g2b_dom Y)

local notation "PB" => LocalBundle.basePolyfold (relOpen_of_isOpen (g2b_isOpen_dom (Y := Y))) u₀
local notation "BB" => LocalBundle.bundle Z (relOpen_of_isOpen (g2b_isOpen_dom (Y := Y))) u₀
local notation "SEC" => LocalBundle.sec (U := g2b_dom Y) (g2b_sec hY hZ J)

variable {A : SEP.{u}} {f : A.Obj → A.W} {y : A.Obj}

set_option maxHeartbeats 400000 in
-- the chart points of the model are compared by unfolding
include hJ in
/-- **The signed weight at a constant map.**  Let `L` be a local isomorphism from the bundle to the
bundle of the model, carrying `f` to `(τ, w) ↦ D_τ w`, `L(y) = (τ, e)` with `e` a constant map, and
let `T` be the canonical orientation of `Λ ∘ f` for an orientation of `f` which at `y` is carried
from the complex one.  Let `Λ` be represented near `y` by sc⁺-sections `s_j` with values
`r κ_τ(t) conj(br τ l) e₀`, `r ≠ 0` real, `l` depending on the point, and let some `br τ l` be `0`
at `y`.  If `dim E = 2`, the frame `v` of the sheet with the chart vectors `((0, e₁), (0, J e₁))`
has the signed weight `-Λ(f(y))`. -/
theorem g3d_frWt_mdl {Λ : A.W → ℚ≥0} {hf : A.B.IsScFredholmSection f}
    {hsec : A.B.HasScPlusSectionsThrough}
    {oo : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf y hy}
    {T : A.Obj → A.X.PObj.OrTangent →₀ ℚ} (h : IsCanonicalFor Λ hf hsec oo 2 T)
    (hy : y ∈ EpGroupoid.supp (fun z => (Λ (f z) : ℚ))) (hys : y ∈ A.X.PObj.smoothSet)
    {Zs Ws : Set A.Obj} (hWs : IsOpen Ws) (hyW : y ∈ Ws) (hyZ : y ∈ Zs) {q : ℚ}
    (hΘ : ∀ z ∈ Ws, (Λ (f z) : ℚ) = Zs.indicator (fun _ => q) z)
    {O' : Set A.Obj} (hO' : IsOpen O') (hyO' : y ∈ O') {k : ℕ} {sb : Fin k → A.Obj → A.W}
    {σ : Fin k → ℚ≥0} (hrep : IsLocalRepOn A Λ O' sb σ)
    (hf' : (BB).IsScFredholmSection SEC) (hsec' : (BB).HasScPlusSectionsThrough)
    {U : Set A.Obj} {U' : Set (g2b_dom Y)} (L : StrongBundle.LocalIso A.B (BB) U U')
    (hfL : EqOn f (L.Ψ ∘ SEC ∘ L.ϕ) U) (hyU : y ∈ U)
    {o' : Orx SEC hf' (L.ϕ y) ((L.mem_smoothSet_iff hyU).1 hys)}
    (ho' : G2fCxAt hY hZ hJ u₀ hf' hsec' ((L.mem_smoothSet_iff hyU).1 hys) o')
    (hoo : oo y hys = L.orxVia hf hf' hfL hsec hsec' hyU hys o')
    (N : G3Num) {e₀ : E} (he₀ : e₀ ≠ 0) {r₀ : ℝ} (hr : r₀ ≠ 0) {O₂ : Set A.Obj}
    (hO₂ : IsOpen O₂) (hyO₂ : y ∈ O₂)
    (hval : ∀ j, ∀ z ∈ U ∩ (O' ∩ O₂), ∃ l, ∀ t, S (L.Φ (sb j z)).2 t =
      (r₀ * N.kap (g2fsh (L.ϕ z)) t) • g2d_mul J (conj (N.br (g2fsh (L.ϕ z)) l)) e₀)
    (hbr : ∃ l, N.br (g2fsh (L.ϕ y)) l = 0) (hE : finrank ℝ E = 2) {e₁ : E} (he₁ : e₁ ≠ 0)
    (v : Fin 2 → A.X.PObj.TangentSpace)
    (hv : ∀ (W : Set (g2b_dom Y)) (hW : IsOpen W) (_ : L.ϕ y ∈ W)
      (he : (L.ϕ y : (parDom ℂ Y) 0) ∈ (parDom ℂ Y).smooth)
      (hsub : ((g2b_chart u₀ Z he).restrictInter hW).φ.source ⊆ U'), ∀ i,
      chartVec (L.transportChart ((g2b_chart u₀ Z he).restrictInter hW) hsub).isChart (v i) =
        (g3dFr hY J e₁ i).1) :
    G1WLat.frWt (T y) v = -((Λ (f y) : ℚ) : ℝ) := by
  obtain ⟨he, e, hx, hcx⟩ := ho'
  have hs := (L.mem_smoothSet_iff hyU).1 hys
  obtain ⟨Vb, gb, hVb, hqb, hgc, hgp, hgd⟩ := g3d_br_deriv N hbr
  refine (g3d_frWt_loc h hy hys hWs hyW hyZ hΘ hO' hrep v False fun O₁ hO₁ hyO₁ => ?_).trans ?_
  swap
  · rw [if_neg not_false, neg_one_mul]
  have hV2 : IsOpen (U ∩ (O' ∩ O₂ ∩ O₁)) := L.isOpen_U.inter ((hO'.inter hO₂).inter hO₁)
  let W₀ : Set (g2b_dom Y) := U' ∩ L.g ⁻¹' (U ∩ (O' ∩ O₂ ∩ O₁))
  have hW₀ : IsOpen W₀ := L.base.isScSmoothOn_inv.continuousOn.isOpen_inter_preimage L.isOpen_U' hV2
  let W : Set (g2b_dom Y) := W₀ ∩ {y | y.1.1 ∈ Vb}
  have hW : IsOpen W := hW₀.inter
    (hVb.preimage (continuous_fst.comp continuous_subtype_val))
  have hgx : L.g (L.ϕ y) = y := L.base.left_inv y hyU
  have hxW : L.ϕ y ∈ W := by
    refine ⟨⟨L.base.mapsTo hyU, ?_⟩, hqb⟩
    change L.g (L.ϕ y) ∈ U ∩ (O' ∩ O₂ ∩ O₁)
    rw [hgx]
    exact ⟨hyU, ⟨hyO', hyO₂⟩, hyO₁⟩
  let p := g2fPt (g2fMd hY hZ hJ u₀ he) hs
  let c₀ := (g2b_chart u₀ Z he).restrictInter hW
  have hsub : c₀.φ.source ⊆ U' := fun y hy => hy.2.1.1
  let q := L.mpullPt (p.restr hW hxW) hsub hyU rfl
  have hqO : q.c.φ.source ⊆ O' ∩ O₂ ∩ O₁ := fun z hz => by
    have h1 : L.g (L.ϕ z) ∈ U ∩ (O' ∩ O₂ ∩ O₁) := hz.2.2.1.2
    rw [L.base.left_inv z hz.1] at h1
    exact h1.2
  have key : ∀ q' : ChartPoint A.B y, q' = q → ∀ (h2 : q'.c.φ.source ⊆ O') (j : Fin k)
      (hj : f y = sb j y), ∃ (hsu : Surjective (subOp hf.isScSmooth (hrep.2.1 j) q' h2 hj))
        (hn : finrank ℝ ↥((LinearMap.ker ((subOp hf.isScSmooth (hrep.2.1 j) q' h2 hj :
          ↥q'.T →L[ℝ] ↥q'.K) : ↥q'.T →ₗ[ℝ] ↥q'.K)).map (q'.T.subtypeL :
            ↥q'.T →ₗ[ℝ] q'.c.φ.model.E 0)) = 2),
        v ∈ kerFrames hf hO' (hrep.2.1 j) q' h2 hj hys hsec hsu
          ((orxPt A.B y hys).orTransfer q' hf hys (oo y hys)) (A.X.PObj.submanifoldTangent Zs y)
            hn ↔ False := by
    rintro _ rfl h2 j hj
    have hs' : (BB).IsScPlusSectionOn (L.Φ ∘ sb j ∘ L.g) W :=
      (g3d_scPlus_iso L ((hrep.2.1 j).mono hV2 fun y hy => hy.2.1.1) hV2 inter_subset_left).mono hW
        inter_subset_left
    have h0' : (L.Φ ∘ sb j ∘ L.g) (L.ϕ y) = SEC (L.ϕ y) := by
      change L.Φ (sb j (L.g (L.ϕ y))) = _
      rw [hgx, ← hj]
      refine (congrArg L.Φ (hfL hyU)).trans ?_
      exact L.zero.right_inv _ (L.base.mapsTo hyU)
    obtain ⟨d, hd0, hder⟩ := g3d_der_conj hY hZ hJ u₀ he N hW hxW hs' (n := 24) (g := gb) hgc hgd
      he₀ hr (fun z hz => by
        obtain ⟨l, hl⟩ := hval j (L.g z) ⟨hz.1.2.1, hz.1.2.2.1⟩
        rw [L.base.right_inv z hz.1.1] at hl
        obtain ⟨π, hπ⟩ := hgp (g2fsh z) hz.2
        refine ⟨π.symm l, fun t => ?_⟩
        have h1 := hπ (π.symm l)
        rw [Equiv.apply_symm_apply] at h1
        rw [← show N.br (g2fsh z) l = gb (π.symm l) z.1.1 from h1]
        exact hl t) hx h0'
    have hc₀ : (BB).IsChart c₀ := (g2b_chart_isChart u₀ he).restrictInter hW
    have hder' := (g3d_der_iso L hfL hf'.isScSmooth hs' hc₀ hsub (fun y hy => hy.2)
      (q := y) ⟨g2b_chart_mem u₀ he, hxW⟩ (smoothSet_subset_levelSet 1 hs)).trans hder
    have hz : MPolyfold.levelLift q.c.φ 1 y = q.z :=
      q.c.φ.model.E.toBase_injective 1 ((A.X.PObj.toBase_levelLift q.c.isChart q.mem_source
        (smoothSet_subset_levelSet 1 hys)).trans q.toBase_z.symm)
    have hop : subDeriv q.c f (sb j) q.z =
        g3dOp hY hZ (g3d_kap_sm N (g2fsh (L.ϕ y))) J (L.ϕ y).1.1 (g3dMuC J e₀ r₀ d) := by
      rw [← hz]; exact hder'
    have hκ := g3d_kap_sm N (g2fsh (L.ϕ y))
    have hm := g3d_kap_mean_pos N (g2fsh (L.ϕ y))
    have hμi : Injective (g3dMuC J e₀ r₀ d) := g3dMuC_inj hJ he₀ hr hd0
    have hμs := g3d_surj_of_inj hE hμi
    let S' : ↥p.T →L[ℝ] ↥p.K := g3dT hY hZ hJ u₀ hκ he hs (g3dMuC J e₀ r₀ d)
    have hS' : S' ∈ p.linSet SEC := g3dT_mem hY hZ hJ u₀ hκ he hf' hsec' hs hx _
    have hs1 : Surjective S' := g3dT_surj hY hZ hJ u₀ hκ he hm hs hμs
    have hker := g3dT_ker hY hZ hJ u₀ hκ he hm hs hμi
    have hn2 := (g3dN_finrank hY hE).trans
      (congrArg (fun N : Submodule ℝ ((parDom ℂ Y) 0) => finrank ℝ N) hker).symm
    let S₁ : ↥q.T →L[ℝ] ↥q.K := subOp hf.isScSmooth (hrep.2.1 j) q h2 hj
    let Sr : ↥(p.restr hW hxW).T →L[ℝ] ↥(p.restr hW hxW).K := S₁
    have hS₁ : S₁ ∈ q.linSet f := subOp_mem_linSet hf hO' (hrep.2.1 j) q h2 hj hys hsec
    have hSr : Sr ∈ (p.restr hW hxW).linSet SEC := by
      rw [← StrongBundle.LocalIso.linSet_mpullPt (L := L) (hsub := hsub) (ha := hyU) (hϕ := rfl)
        hf hf' hfL hsec hsec' hys hs]
      exact hS₁
    let w : Fin 2 → (parDom ℂ Y) 0 := fun i => (g3dFr hY J e₁ i).1
    let oR := (orxPt (BB) (L.ϕ y) hs).orTransfer (p.restr hW hxW) hf' hs o'
    obtain ⟨hsr, hnr, hiff⟩ := g3d_ray_restr p hW hxW hf' hs oR hSr hS' hs1
      (fun v v' hvv =>
        (congrArg (fun T : (parDom ℂ Y) 0 →L[ℝ] Z 0 => T v'.1) hop.symm).trans
          (congrArg (subDeriv q.c f (sb j) q.z) hvv)) w hn2
    have hiso := g3d_ray_iso L hf hf' hfL hsec hsec' hyU hys (p.restr hW hxW) hsub o' hSr hsr
      (S₁ := S₁) hS₁ hsr (fun _ => rfl) w
    have e1 : (p.restr hW hxW).orTransfer p hf' hs oR =
        toChartOr hf' hs (g2fMd hY hZ hJ u₀ he).c (g2fMd hY hZ hJ u₀ he).hc
          (g2fMd hY hZ hJ u₀ he).mem o' :=
      DFunLike.congr_fun (ChartPoint.orTransfer_trans (orxPt (BB) (L.ϕ y) hs) (p.restr hW hxW) p
        hf' hs) o'
    have hneg := g3d_not_pos p _ hS' hs1 hker (g3dN_finrank hY hE) (g3dFr hY J e₁) _
      (g3d_orKer_conj hY hZ hJ u₀ hκ he hm he₀ hr hd0 hf' hsec' hs hx hE hcx he₁)
    refine ⟨hsr, hnr.symm, iff_false_intro fun hmm => hneg ?_⟩
    obtain ⟨-, hmem, hne, hor⟩ := (mem_kerFrames_iff hf hO' (hrep.2.1 j) q h2 hj hys hsec hsr _ _
      hnr.symm rfl hS₁ hsr rfl hnr.symm v).1 hmm
    have hpos : G3dPos q ((orxPt A.B y hys).orTransfer q hf hys (oo y hys)) hS₁ hsr
        fun i => chartVec q.c.isChart (v i) := ⟨hnr, hmem, hne, hor⟩
    rw [show (fun i => chartVec q.c.isChart (v i)) = w from funext (hv W hW hxW he hsub), hoo]
      at hpos
    have h3 := hiff.1 (hiso.1 hpos)
    rw [e1] at h3
    exact h3
  refine ⟨q.c, q.isChart, q.mem_source, fun z hz => (hqO hz).2, fun z hz => (hqO hz).1.1,
    fun j hj => ?_⟩
  exact key _ (g3d_chartPt_iso L hyU hys _ hsub) _ j hj

end Mdl

end GWMemoir
