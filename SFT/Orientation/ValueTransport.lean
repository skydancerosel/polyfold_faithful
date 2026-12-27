import SFT.Orientation.BuildingAlong
import SFT.Orientation.FacePoint

/-!
# The operator of the glued curve as the end of the path at the points near a building

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 2.6.6, Definition 3.1.7 and §6.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3, §18.4.

Near a building `c` the section is read as `f(q) = A_q s(q)`, where `s` is the section in a second strong bundle, `A_q` the isomorphism of the fibres and `B_q` its inverse. At a smooth point `p` with value `f(p)` the linearization of `f - s_p`, `s_p(q) = P_q f(p)`, depends on the
projections `P_q`. The operator

  `D(f - s_p)(p) + A_p (D_q [B_q f(p)] + B_p Ds_p(p))`

is on the tangent space of the retract equal to `A_p Ds(p)`: the linearization of the section in the second bundle, projected to its fibre. The added term is a compact operator, and for `p → c` these operators are collectively compact and converge at each vector. Hence the path of `BuildingAlong` can be
continued to this operator, with the same data of the filler.

* `scDeriv_comp_apply`, `scDeriv_sub_apply`, **`ScFibMap.scDeriv_mul`**: the derivatives of compositions, differences, and of `u ↦ A(u) g(u)` for a strong bundle map `A`.
* `ScFibMap.collCpt_comp`, `ScFibMap.tendsto_comp`: composition of `A(x_i)` with collectively compact operators.
* `FibRead`: the projections and the change of the fibres over a retraction. `FibRead.corr`: the added term; `FibRead.collCpt_corr`, `FibRead.tendsto_corr`, `FibRead.P_corr`, `FibRead.corr_ker`; **`FibRead.floor_apply`**: the operator on the tangent space.
* `cxPr`, `isCxProj_cxPr`, `cxData`: the complex linear projection `(a, b) ↦ (P y, -K y)`, `y = ½ (P a + K b)`; `mem_fib_congr`: the fibres of the bundle do not depend on the projection.
* `FillData.addRange`: the data of the filler after an operator with values in the range of `q` and zero on the kernel of `p` is added.
* `FaceChart.fibRead`: these data in the chart near a building; **`FaceChart.floorOp_apply`**: the operator on the tangent space is the projected derivative of the Cauchy–Riemann section; **`BuildingNecks.eventually_goodAlong_floor`**: the transport along the path to this operator.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt
open SFT.Orientation (CollCpt)

noncomputable section

/-! ## 1. Derivatives -/

namespace SFT

section Calculus

variable {E F F' : ScBanach}

/-- Two bounded operators on `E_0` agree if they agree on `E_1`. -/
theorem eq_of_toBase {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S T : E 0 →L[ℝ] Z} (h : S ∘L E.toBase 1 = T ∘L E.toBase 1) : S = T :=
  ContinuousLinearMap.ext fun w => congrFun ((E.denseRange_inclK 0 1).equalizer S.continuous T.continuous (funext fun u => DFunLike.congr_fun h u)) w

/-- **The derivative of a composition.** -/
theorem scDeriv_comp_apply {U : Set (E 0)} {V : Set (F 0)} {g : F 0 → F' 0} {f : E 0 → F 0} (hU : IsScDomain E U) (hV : IsScDomain F V) (hg : IsSc1 V g) (hf : IsSc1 U f) (hm : MapsTo f U V) {x : E 1} (hx : E.toBase 1 x ∈ U) (v : E 0) :
    scDeriv U (fun u => g (f u)) x v = scDeriv V g (levelMap f 1 x) (scDeriv U f x v) :=
  DFunLike.congr_fun (IsSc1.scDeriv_eqOn (hg.isSc1With_scDeriv.comp (hV.relOpenConvex 1) hf.isSc1With_scDeriv hm) (hU.uniqueDiffWithinAt 1) hx) v

/-- **The derivative of a difference.** -/
theorem scDeriv_sub_apply {U : Set (E 0)} (hU : IsScDomain E U) {f g : E 0 → F 0} (hf : IsScSmooth U f) (hg : IsScSmooth U g) {x : E 1} (hx : E.toBase 1 x ∈ U) : scDeriv U (fun u => f u - g u) x = scDeriv U f x - scDeriv U g x := by
  have d1 := hf.isSc1.isSc1With_scDeriv.hasFDerivWithinAt x hx
  have d2 := hg.isSc1.isSc1With_scDeriv.hasFDerivWithinAt x hx
  have d3 := (hf.sub hU hg).isSc1.isSc1With_scDeriv.hasFDerivWithinAt x hx
  exact eq_of_toBase ((hU.uniqueDiffWithinAt 1 x hx).eq d3 (d1.sub d2))

namespace ScFibMap

variable {C G : Set (E 0)} {A : E 0 → F 0 →L[ℝ] F' 0}

/-- **The product rule** for `u ↦ A(u) g(u)` at a point with a smooth value. -/
theorem scDeriv_mul (hG : IsRelOpenInQuadrant E C G) (hA : ScFibMap G A) {g : E 0 → F 0} (hg : IsScSmooth G g) {x : E 1} (hx : E.toBase 1 x ∈ G) (hs : g (E.toBase 1 x) ∈ F.smooth) (v : E 0) :
    scDeriv G (fun u => A u (g u)) x v = A (E.toBase 1 x) (scDeriv G g x v) + scDeriv G (fun u => A u (g (E.toBase 1 x))) x v := by
  have hU := hG.isScDomain
  have hUV := (hG.prod_univ F).isScDomain
  let φ : (E.prod F) 0 → F' 0 := fun p => A p.1 p.2
  have hφ : IsSc1 (E := E.prod F) (F := F') (G ×ˢ univ) φ := hA.zero.isSc1
  -- the derivative of the pairing with a map `k`
  have key : ∀ {k : E 0 → F 0} (hk : IsSc1 G k) {y : F 1}, F.toBase 1 y = k (E.toBase 1 x) → ∀ v, scDeriv G (fun u => A u (k u)) x v = scDeriv (E := E.prod F) (F := F') (G ×ˢ univ) φ ((x, y) : E 1 × F 1) ((v, scDeriv G k x v) : E 0 × F 0) := fun {k} hk {y} hy v => by
    have h1 : IsSc1With (E := E) (F := E.prod F) G (scPair (E := E) (F := E) (G := F) id k) fun x => (ContinuousLinearMap.id ℝ (E 0)).prod (scDeriv G k x) := (isSc1With_id G).scPair hk.isSc1With_scDeriv
    have h2 := (hφ.isSc1With_scDeriv).comp (hUV.relOpenConvex 1) h1 fun u hu => ⟨hu, mem_univ _⟩
    have h3 := DFunLike.congr_fun (IsSc1.scDeriv_eqOn h2 (hU.uniqueDiffWithinAt 1) hx) v
    have h4 : levelMap (E := E) (F := E.prod F) (scPair (E := E) (F := E) (G := F) id k) 1 x = ((x, y) : E 1 × F 1) := levelMap_eq_of_toBase_eq (F := E.prod F) ((ScBanach.prod_toBase _ _ 1 _).trans (Prod.ext rfl hy))
    refine h3.trans ?_
    change scDeriv (E := E.prod F) (F := F') (G ×ˢ univ) φ (levelMap (E := E) (F := E.prod F) (scPair (E := E) (F := E) (G := F) id k) 1 x) _ = _
    rw [h4]; rfl
  obtain ⟨y, hy⟩ := F.mem_smooth_iff.1 hs 1
  have hc : IsSc1 G fun _ : E 0 => g (E.toBase 1 x) := (isScSmooth_const_of_mem_smooth hU hs).isSc1
  have h0 : scDeriv G (fun _ : E 0 => g (E.toBase 1 x)) x = 0 := scDeriv_eq_zero_of_eqOn_const hc hU (fun _ _ => rfl) hx
  -- the derivative in the direction of the fibre
  have hf : ∀ w : F 0, scDeriv (E := E.prod F) (F := F') (G ×ˢ univ) φ ((x, y) : E 1 × F 1) ((0, w) : E 0 × F 0) = A (E.toBase 1 x) w := by
    have hm : ((x, y) : E 1 × F 1) ∈ (E.prod F).lvlSet (G ×ˢ (univ : Set (F 0))) 1 := by
      change (E.prod F).toBase 1 ((x, y) : E 1 × F 1) ∈ (G ×ˢ univ : Set (E 0 × F 0))
      rw [ScBanach.prod_toBase]; exact ⟨hx, mem_univ _⟩
    have d1 := hφ.isSc1With_scDeriv.hasFDerivWithinAt ((x, y) : E 1 × F 1) hm
    have dj : HasFDerivWithinAt (fun u : F 1 => ((x, u) : E 1 × F 1)) (ContinuousLinearMap.inr ℝ (E 1) (F 1)) univ y := (hasFDerivWithinAt_const x y _).prodMk (hasFDerivWithinAt_id y _)
    have d2 := d1.comp y dj fun u _ => by
      change (E.prod F).toBase 1 ((x, u) : E 1 × F 1) ∈ (G ×ˢ univ : Set (E 0 × F 0))
      rw [ScBanach.prod_toBase]; exact ⟨hx, mem_univ _⟩
    have d3 : HasFDerivWithinAt (fun u : F 1 => A (E.toBase 1 x) (F.toBase 1 u)) ((A (E.toBase 1 x)) ∘L F.toBase 1) univ y := ((A (E.toBase 1 x)) ∘L F.toBase 1).hasFDerivWithinAt
    have e : ∀ u : F 1, (φ ∘ (E.prod F).toBase 1) ((x, u) : E 1 × F 1) = A (E.toBase 1 x) (F.toBase 1 u) := fun u => by
      change φ ((E.prod F).toBase 1 ((x, u) : E 1 × F 1)) = _
      rw [ScBanach.prod_toBase]
    have h1 := uniqueDiffWithinAt_univ.eq d3 (d2.congr (fun u _ => (e u).symm) (e y).symm)
    let T : E 0 × F 0 →L[ℝ] F' 0 := scDeriv (E := E.prod F) (F := F') (G ×ˢ univ) φ ((x, y) : E 1 × F 1)
    have h2 : A (E.toBase 1 x) = T ∘L ContinuousLinearMap.inr ℝ (E 0) (F 0) := eq_of_toBase (E := F) (ContinuousLinearMap.ext fun u => by
      refine (DFunLike.congr_fun h1 u).trans (congrArg T ?_)
      exact (ScBanach.prod_toBase _ _ 1 _).trans (Prod.ext (map_zero _) rfl))
    exact fun w => (DFunLike.congr_fun h2 w).symm
  rw [key hg.isSc1 hy, key hc hy, h0, ← hf]
  have : ((v, scDeriv G g x v) : E 0 × F 0) = ((0, scDeriv G g x v) : E 0 × F 0) + ((v, 0) : E 0 × F 0) := by rw [Prod.mk_add_mk, zero_add, add_zero]
  rw [this]
  exact map_add (scDeriv (E := E.prod F) (F := F') (G ×ˢ univ) φ ((x, y) : E 1 × F 1)) _ _

/-! ## 2. Composition with collectively compact operators -/

variable {I : Type*} {l : Filter I} {x : I → E 1} {x₀ : E 1}

/-- `A(x_i) z_i → A(x₀) z₀`. -/
theorem tendsto_comp (hA : ScFibMap G A) (hx : Tendsto x l (𝓝 x₀)) (hxG : ∀ᶠ i in l, E.toBase 1 (x i) ∈ G) (hx₀ : E.toBase 1 x₀ ∈ G) {z : I → F 0} {z₀ : F 0} (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun i => A (E.toBase 1 (x i)) (z i)) l (𝓝 (A (E.toBase 1 x₀) z₀)) := by
  have hc : ContinuousOn (fun p : E 0 × F 0 => A p.1 p.2) (G ×ˢ univ) := hA.zero.isSc1.isSc0.continuousOn_base
  exact (hc (E.toBase 1 x₀, z₀) ⟨hx₀, mem_univ _⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(((E.toBase 1).continuous.tendsto _).comp hx).prodMk_nhds hz, hxG.mono fun _ hi => ⟨hi, mem_univ _⟩⟩)

/-- **`A(x_i) κ_i` is collectively compact** if the `κ_i` are, for `x_i → x₀` in the level `1`. -/
theorem collCpt_comp (hG : IsRelOpenInQuadrant E C G) (hA : ScFibMap G A) (hx : Tendsto x l (𝓝 x₀)) (hxG : ∀ᶠ i in l, E.toBase 1 (x i) ∈ G) (hx₀ : E.toBase 1 x₀ ∈ G) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {κ : I → Z →L[ℝ] F 0} (hκ : CollCpt κ l) :
    CollCpt (fun i => A (E.toBase 1 (x i)) ∘L κ i) l := by
  have hc : ContinuousOn (fun p : E 0 × F 0 => A p.1 p.2) (G ×ˢ univ) := hA.zero.isSc1.isSc0.continuousOn_base
  obtain ⟨O, hO, hGO⟩ := hG.relOpen
  have hx₀' : E.toBase 1 x₀ ∈ O := by rw [hGO] at hx₀; exact hx₀.1
  obtain ⟨ε, hε, hεO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hx₀')
  obtain ⟨Q₁, hQ₁, hQ₁'⟩ := (E.incl_isCompactOperator 0).image_closedBall_subset_compact (f := (E.incl 0 : E 1 →ₗ[ℝ] E 0)) (‖x₀‖ + 1)
  obtain ⟨Q₂, hQ₂, hκ'⟩ := hκ
  have hK : IsCompact (Q₁ ∩ closedBall (E.toBase 1 x₀) ε ∩ C) := (hQ₁.inter_right isClosed_closedBall).inter_right hG.isPartialQuadrant.isClosed
  have hKG : Q₁ ∩ closedBall (E.toBase 1 x₀) ε ∩ C ⊆ G := fun u hu => by rw [hGO]; exact ⟨hεO hu.1.2, hu.2⟩
  refine ⟨(fun p : E 0 × F 0 => A p.1 p.2) '' ((Q₁ ∩ closedBall (E.toBase 1 x₀) ε ∩ C) ×ˢ Q₂), (hK.prod hQ₂).image_of_continuousOn (hc.mono (prod_mono hKG (subset_univ _))), ?_⟩
  have t1 : Tendsto (fun i => E.toBase 1 (x i)) l (𝓝 (E.toBase 1 x₀)) := ((E.toBase 1).continuous.tendsto _).comp hx
  filter_upwards [hκ', hxG, t1.eventually (closedBall_mem_nhds _ hε), hx.norm.eventually_lt_const (lt_add_one ‖x₀‖)] with i a b c d v hv
  refine ⟨(E.toBase 1 (x i), κ i v), ⟨⟨⟨hQ₁' ⟨x i, mem_closedBall_zero_iff.2 d.le, rfl⟩, c⟩, ?_⟩, a v hv⟩, rfl⟩
  rw [hGO] at b; exact b.2

end ScFibMap

end Calculus

end SFT

namespace SFT.Orientation

/-- The sum of two collectively compact families. -/
theorem CollCpt.add {ι X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : Filter ι} {κ κ' : ι → X →L[ℝ] Y} (h : CollCpt κ l) (h' : CollCpt κ' l) : CollCpt (fun i => κ i + κ' i) l := by
  have := h.sub ((collCpt_const (l := l) (L := (0 : X →L[ℝ] Y)) isCompactOperator_zero).sub h')
  simpa only [zero_sub, sub_neg_eq_add] using this

/-- **The data of the filler for `L + K`**, if `K` has values in the range of `q` and vanishes on the kernel of `p`: the projections and the isomorphism of the kernels do not change. -/
def FillData.addRange {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {L : E →L[ℝ] F} (d : FillData L) (K : E →L[ℝ] F) (h1 : ∀ v, d.q (K v) = K v) (h2 : ∀ v, d.p v = 0 → K v = 0) : FillData (L + K) where
  p := d.p
  q := d.q
  idem_p := d.idem_p
  idem_q := d.idem_q
  maps v := by rw [ContinuousLinearMap.add_apply, map_add, d.maps, h1]
  Φ := d.Φ
  Φ_eq v := by rw [ContinuousLinearMap.add_apply, h2 _ v.2, add_zero]; exact d.Φ_eq v

end SFT.Orientation

/-! ## 3. The change of the fibres over a retraction -/

namespace SFT

/-- **Projections `P_u` onto fibres in `F'` and maps `L_u : F → F'`, `B_u : F' → F`** over a retraction `ρ`, such that `L_u B_u` is the identity on the fibre: `L_u` is the projection onto a second fibre in `F` followed by an isomorphism of the fibres, and `B_u` is its inverse. -/
structure FibRead {E : ScBanach} {C : Set (E 0)} (ρ : ScRetraction E C) (F F' : ScBanach) where
  P : E 0 → F' 0 →L[ℝ] F' 0
  L : E 0 → F 0 →L[ℝ] F' 0
  B : E 0 → F' 0 →L[ℝ] F 0
  smooth_P : ScFibMap ρ.U P
  smooth_L : ScFibMap ρ.U L
  smooth_B : ScFibMap ρ.U B
  P_base : ∀ u ∈ ρ.U, P (ρ u) = P u
  B_base : ∀ u ∈ ρ.U, B (ρ u) = B u
  P_L : ∀ u ∈ ρ.U, ∀ ξ, P u (L u ξ) = L u ξ
  L_B : ∀ u ∈ ρ.U, ∀ ζ, P u ζ = ζ → L u (B u ζ) = ζ

namespace FibRead

variable {E F F' : ScBanach} {C : Set (E 0)} {ρ : ScRetraction E C} (R : FibRead ρ F F')

/-- **The term which is added to the linearization at `x` with the value `η`**: `L_x (D_u [B_u η] + B_x D_u [P_u η])`. -/
def corr (x : E 1) (η : F' 0) : E 0 →L[ℝ] F' 0 := R.L (E.toBase 1 x) ∘L (scDeriv ρ.U (fun u => R.B u η) x + R.B (E.toBase 1 x) ∘L scDeriv ρ.U (fun u => R.P u η) x)

theorem corr_apply (x : E 1) (η : F' 0) (v : E 0) : R.corr x η v = R.L (E.toBase 1 x) (scDeriv ρ.U (fun u => R.B u η) x v + R.B (E.toBase 1 x) (scDeriv ρ.U (fun u => R.P u η) x v)) := rfl

/-- The values are in the fibre. -/
theorem P_corr {x : E 1} (hx : E.toBase 1 x ∈ ρ.U) (η : F' 0) (v : E 0) : R.P (E.toBase 1 x) (R.corr x η v) = R.corr x η v := R.P_L _ hx _

/-- A map which depends on `ρ(u)` only has the derivative zero on the kernel of `Dρ(x)`. -/
theorem scDeriv_ker {G : ScBanach} {k : E 0 → G 0} (hk : IsSc1 ρ.U k) (h : ∀ u ∈ ρ.U, k (ρ u) = k u) {x : E 1} (hx : E.toBase 1 x ∈ ρ.U) {v : E 0} (hv : scDeriv ρ.U ρ x v = 0) : scDeriv ρ.U k x v = 0 := by
  have hU := ρ.relOpen.isScDomain
  refine (scDeriv_congr hU (hk.isSc1With_scDeriv.comp (hU.relOpenConvex 1) ρ.isScSmooth.isSc1.isSc1With_scDeriv ρ.mapsTo).isSc1 (fun u hu => h u hu) hx v).symm.trans ?_
  refine (scDeriv_comp_apply hU hU hk ρ.isScSmooth.isSc1 ρ.mapsTo hx v).trans ?_
  rw [hv, map_zero]

/-- It vanishes on the kernel of `Dρ(x)`. -/
theorem corr_ker {x : E 1} (hx : E.toBase 1 x ∈ ρ.U) {η : F' 0} (hη : η ∈ F'.smooth) {v : E 0} (hv : scDeriv ρ.U ρ x v = 0) : R.corr x η v = 0 := by
  rw [corr_apply, scDeriv_ker (R.smooth_B.isScSmooth_apply ρ.relOpen hη).isSc1 (fun u hu => by rw [R.B_base u hu]) hx hv, scDeriv_ker (R.smooth_P.isScSmooth_apply ρ.relOpen hη).isSc1 (fun u hu => by rw [R.P_base u hu]) hx hv, map_zero, add_zero, map_zero]

variable {I : Type*} {l : Filter I} {x : I → E 1} {x₀ : E 1} {η : I → F' 2} {η₀ : F' 2}

/-- **The added terms are collectively compact** for points which converge in the level `1` and values which converge in the level `2`. -/
theorem collCpt_corr (hx : Tendsto x l (𝓝 x₀)) (hxG : ∀ᶠ i in l, E.toBase 1 (x i) ∈ ρ.U) (hx₀ : E.toBase 1 x₀ ∈ ρ.U) (hη : Tendsto η l (𝓝 η₀)) (hs : ∀ᶠ i in l, F'.toBase 2 (η i) ∈ F'.smooth) : CollCpt (fun i => R.corr (x i) (F'.toBase 2 (η i))) l :=
  R.smooth_L.collCpt_comp ρ.relOpen hx hxG hx₀ ((R.smooth_B.collCpt_scDeriv ρ.relOpen hx hxG hx₀ hη hs).add (R.smooth_B.collCpt_comp ρ.relOpen hx hxG hx₀ (R.smooth_P.collCpt_scDeriv ρ.relOpen hx hxG hx₀ hη hs)))

/-- **They converge at each vector.** -/
theorem tendsto_corr (hx : Tendsto x l (𝓝 x₀)) (hxG : ∀ᶠ i in l, E.toBase 1 (x i) ∈ ρ.U) (hx₀ : E.toBase 1 x₀ ∈ ρ.U) (hη : Tendsto η l (𝓝 η₀)) (hs : ∀ᶠ i in l, F'.toBase 2 (η i) ∈ F'.smooth) (hs₀ : F'.toBase 2 η₀ ∈ F'.smooth) (v : E 0) :
    Tendsto (fun i => R.corr (x i) (F'.toBase 2 (η i)) v) l (𝓝 (R.corr x₀ (F'.toBase 2 η₀) v)) :=
  R.smooth_L.tendsto_comp hx hxG hx₀ ((R.smooth_B.tendsto_scDeriv ρ.relOpen hx hxG hx₀ hη hs hs₀ v).add (R.smooth_B.tendsto_comp hx hxG hx₀ (R.smooth_P.tendsto_scDeriv ρ.relOpen hx hxG hx₀ hη hs hs₀ v)))

/-- **The operator on the tangent space of the retract**: at a smooth point `x` of the retract and for `v` with `Dρ(x) v = v`, whose image is in the fibre, it is `L_x` applied to the derivative of `u ↦ B_u g(ρ(u))`. -/
theorem floor_apply {g : E 0 → F' 0} (hg : IsScSmooth ρ.U g) {x : E 1} (hx : E.toBase 1 x ∈ ρ.retract) (hs : E.toBase 1 x ∈ E.smooth) {v : E 0} (hv : scDeriv ρ.U ρ x v = v)
    (hP : R.P (E.toBase 1 x) (scDeriv ρ.U (fun u => g u - R.P u (g (E.toBase 1 x))) x v) = scDeriv ρ.U (fun u => g u - R.P u (g (E.toBase 1 x))) x v) :
    (scDeriv ρ.U (fun u => g u - R.P u (g (E.toBase 1 x))) x + R.corr x (g (E.toBase 1 x))) v = R.L (E.toBase 1 x) (scDeriv ρ.U (fun u => R.B u (g (ρ u))) x v) := by
  have hU := ρ.relOpen.isScDomain
  have hxU : E.toBase 1 x ∈ ρ.U := ρ.retract_subset hx
  have hgs : g (E.toBase 1 x) ∈ F'.smooth := hg.mem_smooth hxU hs
  have hB : IsScSmooth ρ.U fun u => R.B u (g u) := IsScSmooth.comp hU (ρ.relOpen.prod_univ F').isScDomain R.smooth_B.zero ((isScSmooth_id hU).scPair hU hg) fun u hu => ⟨hu, mem_univ _⟩
  -- the derivative of `u ↦ B_u g(ρ(u))` on the tangent space
  have e1 : scDeriv ρ.U (fun u => R.B u (g (ρ u))) x v = R.B (E.toBase 1 x) (scDeriv ρ.U g x v) + scDeriv ρ.U (fun u => R.B u (g (E.toBase 1 x))) x v := by
    refine (scDeriv_congr hU (hB.isSc1.isSc1With_scDeriv.comp (hU.relOpenConvex 1) ρ.isScSmooth.isSc1.isSc1With_scDeriv ρ.mapsTo).isSc1 (f' := fun u => R.B u (g (ρ u))) (fun u hu => by
      change R.B (ρ u) (g (ρ u)) = _
      rw [R.B_base u hu]) hxU v).symm.trans ?_
    refine (scDeriv_comp_apply hU hU hB.isSc1 ρ.isScSmooth.isSc1 ρ.mapsTo hxU v).trans ?_
    rw [hv, levelMap_eq_of_toBase_eq (f := ρ) (y := x) (ρ.apply_eq_self_of_mem_retract hx).symm]
    exact R.smooth_B.scDeriv_mul ρ.relOpen hg hxU hgs v
  have e2 := scDeriv_sub_apply hU hg (R.smooth_P.isScSmooth_apply ρ.relOpen hgs) hxU
  have e3 := R.L_B _ hxU _ hP
  rw [ContinuousLinearMap.add_apply, corr_apply, e1, ← e3, e2, ContinuousLinearMap.sub_apply]
  simp only [map_sub, map_add]
  abel

end FibRead

end SFT

/-! ## 4. The complex linear projection -/

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord RetractBundle SFT.Orientation

section Proj

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {N : ℕ} {φ : Q → RN N} (𝒜 : Ambient J fun q => crdN N (φ q))

/-- `(a, b) ↦ ½ (P a + K b)`: the vector `z` with `(P z, -K z)` the complex linear projection of `(a, b)`. -/
def cxHalf (w : Fin N → ℝ) : Cx (Fin N → ℝ) →L[ℝ] ℝ × (Fin N → ℝ) := (1 / 2 : ℝ) • (𝒜.aP w ∘L ContinuousLinearMap.fst ℝ _ _ + 𝒜.aK w ∘L ContinuousLinearMap.snd ℝ _ _)

theorem cxHalf_apply (w : Fin N → ℝ) (z : Cx (Fin N → ℝ)) : cxHalf 𝒜 w z = (1 / 2 : ℝ) • (𝒜.aP w z.1 + 𝒜.aK w z.2) := rfl

/-- `S(w) z = (P y, -K y)`, `y = ½ (P a + K b)`. -/
def cxRd (w : Fin N → ℝ) : Cx (Fin N → ℝ) →L[ℝ] Cx (Fin N → ℝ) := upC 𝒜.aP 𝒜.aK w ∘L cxHalf 𝒜 w

/-- **The projections `Pr(w)` of `(ℝ × ℝᴺ) ⊗ ℂ`** which are given by `S(w)` on the image of the embedding, made complex linear for all `w`: `½ (S - i S i)`. -/
def cxPr (w : RN N) : Cx (RN N) →L[ℝ] Cx (RN N) :=
  ((crdL N).symm : Cx (Fin N → ℝ) →L[ℝ] Cx (RN N)) ∘L ((1 / 2 : ℝ) • (cxRd 𝒜 (crdN N w) - mulI _ ∘L cxRd 𝒜 (crdN N w) ∘L mulI _)) ∘L (crdL N : Cx (RN N) →L[ℝ] Cx (Fin N → ℝ))

theorem cxHalf_mulI (q : Q) (z : Cx (Fin N → ℝ)) : cxHalf 𝒜 (crdN N (φ q)) (mulI _ z) = 𝒜.aK (crdN N (φ q)) (cxHalf 𝒜 (crdN N (φ q)) z) := by
  have h := fibLaw_ambient 𝒜 q
  have h2 : 𝒜.aK (crdN N (φ q)) (𝒜.aK (crdN N (φ q)) z.2) = -𝒜.aP (crdN N (φ q)) z.2 := congrArg (fun L : (ℝ × (Fin N → ℝ)) →L[ℝ] (ℝ × (Fin N → ℝ)) => L z.2) h.KK
  have h3 : 𝒜.aK (crdN N (φ q)) (𝒜.aP (crdN N (φ q)) z.1) = 𝒜.aK (crdN N (φ q)) z.1 := congrArg (fun L : (ℝ × (Fin N → ℝ)) →L[ℝ] (ℝ × (Fin N → ℝ)) => L z.1) h.KP
  rw [cxHalf_apply, cxHalf_apply, map_smul, map_add, h2, h3, mulI_apply]
  change (1 / 2 : ℝ) • (𝒜.aP _ (-z.2) + 𝒜.aK _ z.1) = _
  rw [map_neg, add_comm]

/-- **On the image of the embedding it is `S`.** -/
theorem cxPr_apply (q : Q) (z : Cx (RN N)) : crdL N (cxPr 𝒜 (φ q) z) = upC 𝒜.aP 𝒜.aK (crdN N (φ q)) (cxHalf 𝒜 (crdN N (φ q)) (crdL N z)) := by
  change crdL N ((crdL N).symm ((1 / 2 : ℝ) • (cxRd 𝒜 (crdN N (φ q)) (crdL N z) - mulI _ (cxRd 𝒜 (crdN N (φ q)) (mulI _ (crdL N z)))))) = _
  have h1 : cxRd 𝒜 (crdN N (φ q)) (mulI _ (crdL N z)) = mulI _ (cxRd 𝒜 (crdN N (φ q)) (crdL N z)) := by
    change upC _ _ _ (cxHalf 𝒜 _ (mulI _ _)) = mulI _ (upC _ _ _ _)
    rw [cxHalf_mulI, (fibLaw_ambient 𝒜 q).mulI_upC]; rfl
  rw [ContinuousLinearEquiv.apply_symm_apply, h1, mulI_mulI, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num
  rfl

theorem contDiff_cxPr : ContDiff ℝ ∞ (cxPr 𝒜) := by
  have hP := 𝒜.contDiff_aP.comp (crdN N).contDiff
  have hK := 𝒜.contDiff_aK.comp (crdN N).contDiff
  have h1 : ContDiff ℝ ∞ fun w => cxHalf 𝒜 (crdN N w) := ((hP.clm_comp contDiff_const).add (hK.clm_comp contDiff_const)).const_smul (1 / 2 : ℝ)
  have h2 : ContDiff ℝ ∞ fun w => upC 𝒜.aP 𝒜.aK (crdN N w) := by
    have e : (fun w => upC 𝒜.aP 𝒜.aK (crdN N w)) = fun w => (ContinuousLinearMap.inl ℝ (ℝ × (Fin N → ℝ)) (ℝ × (Fin N → ℝ))).comp (𝒜.aP (crdN N w)) - (ContinuousLinearMap.inr ℝ (ℝ × (Fin N → ℝ)) (ℝ × (Fin N → ℝ))).comp (𝒜.aK (crdN N w)) :=
      funext fun w => ContinuousLinearMap.ext fun z => (by simp : ((𝒜.aP (crdN N w) z, -𝒜.aK (crdN N w) z) : Cx (Fin N → ℝ)) = (𝒜.aP (crdN N w) z, 0) - (0, 𝒜.aK (crdN N w) z))
    rw [e]
    exact (contDiff_const.clm_comp hP).sub (contDiff_const.clm_comp hK)
  have h3 : ContDiff ℝ ∞ fun w => cxRd 𝒜 (crdN N w) := h2.clm_comp h1
  exact contDiff_const.clm_comp (((h3.sub (contDiff_const.clm_comp (h3.clm_comp contDiff_const))).const_smul (1 / 2 : ℝ)).clm_comp contDiff_const)

/-- **It is a smooth family of complex linear projections onto the images of `T(ℝ × Q)`.** -/
theorem isCxProj_cxPr (hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, RN N) φ) : IsCxProj J.Jtilde φ (cxPr 𝒜) where
  smooth := contDiff_cxPr 𝒜
  mulI w z := by
    change (crdL N).symm ((1 / 2 : ℝ) • (cxRd 𝒜 (crdN N w) (crdL N (mulI _ z)) - mulI _ (cxRd 𝒜 (crdN N w) (mulI _ (crdL N (mulI _ z)))))) = mulI _ ((crdL N).symm ((1 / 2 : ℝ) • (cxRd 𝒜 (crdN N w) (crdL N z) - mulI _ (cxRd 𝒜 (crdN N w) (mulI _ (crdL N z))))))
    rw [crdL_mulI, mulI_mulI, ← crdL_symm_mulI, map_smul (mulI _), map_sub (mulI _), mulI_mulI, map_neg (cxRd 𝒜 (crdN N w)), map_neg (mulI _), sub_neg_eq_add, sub_neg_eq_add, add_comm]
  self q v := by
    refine (crdL N).injective ?_
    have h := fibLaw_ambient 𝒜 q
    have h1 : ∀ z, cxHalf 𝒜 (crdN N (φ q)) (upC 𝒜.aP 𝒜.aK (crdN N (φ q)) z) = 𝒜.aP (crdN N (φ q)) z := fun z => by
      have k1 : 𝒜.aP (crdN N (φ q)) (𝒜.aP (crdN N (φ q)) z) = 𝒜.aP (crdN N (φ q)) z := congrArg (fun L : (ℝ × (Fin N → ℝ)) →L[ℝ] (ℝ × (Fin N → ℝ)) => L z) h.PP
      have k2 : 𝒜.aK (crdN N (φ q)) (𝒜.aK (crdN N (φ q)) z) = -𝒜.aP (crdN N (φ q)) z := congrArg (fun L : (ℝ × (Fin N → ℝ)) →L[ℝ] (ℝ × (Fin N → ℝ)) => L z) h.KK
      rw [cxHalf_apply, upC_apply, map_neg, k1, k2, neg_neg, ← two_smul ℝ, smul_smul]
      norm_num
    rw [cxPr_apply, crdL_embC hφ 𝒜, h1, h.upC_P]
  into q z := by
    obtain ⟨v, hv⟩ := exists_embC hφ 𝒜 q (cxHalf 𝒜 (crdN N (φ q)) (crdL N z))
    exact ⟨v, (crdL N).injective ((cxPr_apply 𝒜 q z).trans hv)⟩

end Proj

/-! ## 5. The chart near a building -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}
  {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰)

/-- **The fibres of the model do not depend on the projection.** -/
theorem mem_fib_congr (D₁ D₂ : X.FormData) (p : X.O) (ξ : X.Fm 0) (hξ : ξ ∈ D₁.model.fib p) : ξ ∈ D₂.model.fib p := by
  obtain ⟨h1, h2⟩ := (D₁.mem_fib_iff p ξ).1 hξ
  refine (D₂.mem_fib_iff p ξ).2 ⟨h1, fun y hy hyk v => ?_⟩
  obtain ⟨q, hq⟩ := wAt_mem p.2 y hy hyk
  have h3 := h2 y hy hyk v
  rw [← hq] at h3 ⊢
  obtain ⟨w, hw⟩ := D₁.isCxProj.into q (evF 0 y ξ v)
  rw [← h3, hw, D₂.isCxProj.self]

/-- **The data for the bundle with the projection `cxPr`.** -/
def cxData (D₀ : X.FormData) (𝒜 : Ambient J (emC X.L)) : X.FormData where
  proper := D₀.proper
  Pr := cxPr (φ := X.L.emb) 𝒜
  isCxProj := isCxProj_cxPr (φ := X.L.emb) 𝒜 (D₀.proper.contMDiff.mdifferentiable (by simp))
  good := D₀.good

section Chart

variable (D₁ : X.FormData)

/-- The parameter `F(r(c + q))` in the chart. -/
def _root_.SFT.FaceChart.par (q : (KSrc X 𝒜 h) 0) : X.Sp 0 := C.fwd (inclK (Fch.r (kcen X 𝒜 h + q)))

theorem _root_.SFT.FaceChart.par_mem {q : (KSrc X 𝒜 h) 0} (hq : q ∈ trU Fch.r) : Fch.par q ∈ X.O := (Fch.maps_g _ (Fch.r.apply_mem_retract hq)).1

theorem _root_.SFT.FaceChart.smooth_par : IsScSmooth (E := KSrc X 𝒜 h) (F := X.Sp) (trU Fch.r) Fch.par := by
  have hU := (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen
  have h1 : IsScSmooth (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) (trU Fch.r) fun v => kcen X 𝒜 h + v := (isScSmooth_const_of_mem_smooth hU.isScDomain kcen_mem_smooth).add hU.isScDomain (isScSmooth_id hU.isScDomain)
  exact IsScSmooth.comp (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) (G := X.Sp) (U := trU Fch.r) (V := Fch.r.U) (g := fun p => C.fwd (inclK (Fch.r p))) (f := fun v => kcen X 𝒜 h + v) hU.isScDomain Fch.r.isScDomain Fch.smooth_g h1 fun v hv => hv

theorem _root_.SFT.FaceChart.par_base {q : (KSrc X 𝒜 h) 0} (hq : q ∈ trU Fch.r) : Fch.par (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem q) = Fch.par q := by
  change C.fwd (inclK (Fch.r (kcen X 𝒜 h + (Fch.r (kcen X 𝒜 h + q) - kcen X 𝒜 h)))) = _
  rw [add_sub_cancel, Fch.r.idem _ hq]; rfl

/-- **The projections onto the fibres and the change of the fibres in the chart**: `P_q` is the projection of the forms with matching conditions, `B_q` the map to the forms along the glued curve, `L_q` the projection of these onto the fibre followed by the isomorphism `Fc.A`. The projection onto the fibre is the one of any data `D₁` for the bundle; the fibres do not depend on it. -/
def _root_.SFT.FaceChart.fibRead : FibRead (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem) X.Fm ((mapBundle 𝒜 h).sp 2 le_rfl) where
  P q := Fch.𝓜.gam (Fch.r (kcen X 𝒜 h + q))
  L q := Fc.A (Fch.par q) ∘L D₁.model.gam (Fch.par q)
  B q := Fc.B (Fch.par q)
  smooth_P := scFibMap_shift Fch.𝓜 Fch.hrO
  smooth_L := by
    have hU := (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen
    have h1 : ScFibMap (trU Fch.r) fun q => D₁.model.gam (Fch.par q) :=
      (ScFibMap.comp hU D₁.model.relOpen Fch.smooth_par (fun q hq => D₁.model.mem_U (Fch.par_mem hq)) D₁.model.scFibMap_gam (ScFibMap.const hU (ScOperator.id X.Fm))).congr hU fun _ _ => ContinuousLinearMap.ext fun _ => rfl
    exact ScFibMap.comp hU relOpen_tgtSet Fch.smooth_par (fun q hq => mem_tgtSet (Fch.par_mem hq)) Fc.smooth_A h1
  smooth_B := by
    have hU := (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen
    exact (ScFibMap.comp hU relOpen_tgtSet Fch.smooth_par (fun q hq => mem_tgtSet (Fch.par_mem hq)) Fc.smooth_B (ScFibMap.const hU (ScOperator.id _))).congr hU fun _ _ => ContinuousLinearMap.ext fun _ => rfl
  P_base q hq := by
    change Fch.𝓜.gam (Fch.r (kcen X 𝒜 h + (Fch.r (kcen X 𝒜 h + q) - kcen X 𝒜 h))) = _
    rw [add_sub_cancel, Fch.r.idem _ hq]
  B_base q hq := congrArg Fc.B (Fch.par_base hq)
  P_L q hq ξ := by
    have hr := Fch.r.apply_mem_retract hq
    have h1 := D₁.model.gam_mem (D₁.model.mem_U (Fch.par_mem hq)) ξ
    have h1' : D₁.model.gam (Fch.par q) ξ ∈ D₁.model.fib ⟨Fch.par q, Fch.par_mem hq⟩ := by
      rw [RetractBundle.mem_fib] at h1 ⊢
      simpa only [D₁.model.base_eq (Fch.par_mem hq)] using h1
    have h2 := (Fch.A_mem _ hr (D₁.model.gam (Fch.par q) ξ) ((RetractBundle.mem_fib _).1 (mem_fib_congr D₁ D.toFormData _ _ h1'))).1
    exact Fch.𝓜.gam_fib h2
  L_B q hq ζ hζ := by
    have hr := Fch.r.apply_mem_retract hq
    have h1 : ζ ∈ Fch.𝓜.fib ⟨_, Fch.hrO hr⟩ := by
      rw [RetractBundle.mem_fib, ← Fch.𝓜.gam_apply (Fch.𝓜.mem_U (Fch.hrO hr))]; exact hζ
    obtain ⟨h2, h3⟩ := Fch.B_mem _ hr ζ h1
    change Fc.A (Fch.par q) (D₁.model.gam (Fch.par q) (Fc.B (Fch.par q) ζ)) = ζ
    have h4 := mem_fib_congr D.toFormData D₁ ⟨Fch.par q, Fch.par_mem hq⟩ _ ((RetractBundle.mem_fib _).2 h2)
    exact (congrArg (Fc.A (Fch.par q)) (D₁.model.gam_fib h4)).trans h3

variable {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0}

/-- **The end of the path**: the linearization of `f - s_p` at `p = c + v`, with the added term. -/
def _root_.SFT.FaceChart.floorOp (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (v : (KSrc X 𝒜 h) 1) : (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0 :=
  dShift f Fch.r Fch.𝓜 v + (Fch.fibRead D₁).corr v (f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v))

/-- **The data of the filler for this operator**, with the same projections and the same isomorphism of the kernels as for the linearization of `f - s_p`. -/
def _root_.SFT.FaceChart.fillFloor {v : (KSrc X 𝒜 h) 1} (hv : (KSrc X 𝒜 h).toBase 1 v ∈ trU Fch.r) (hs : f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth) (d : FillData (dShift f Fch.r Fch.𝓜 v))
    (hp : d.p = scDeriv (trRetr Fch.r kcen_mem_smooth kcen_add_mem).U (trRetr Fch.r kcen_mem_smooth kcen_add_mem) v) (hq : d.q = Fch.𝓜.gam (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v))) : FillData (Fch.floorOp D₁ f v) :=
  d.addRange _ (fun w => by rw [hq]; exact (Fch.fibRead D₁).P_corr hv _ w) fun w hw => (Fch.fibRead D₁).corr_ker hv hs (by rw [← hp]; exact hw)

/-- **On the tangent space of the retract the operator is the projected derivative of the Cauchy–Riemann section** `q ↦ s(F(r(c + q)))`, transported by the isomorphism of the fibres. -/
theorem _root_.SFT.FaceChart.floorOp_apply (hf : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU Fch.r) fun q => f (kcen X 𝒜 h + q)) (hfs : ∀ p ∈ Fch.r.retract, f p = Fc.A (C.fwd (inclK p)) (D.s (C.fwd (inclK p))))
    {v : (KSrc X 𝒜 h) 1} (hv : (KSrc X 𝒜 h).toBase 1 v ∈ (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).retract) (hs : (KSrc X 𝒜 h).toBase 1 v ∈ (KSrc X 𝒜 h).smooth) (d : FillData (dShift f Fch.r Fch.𝓜 v))
    (hp : d.p = scDeriv (trRetr Fch.r kcen_mem_smooth kcen_add_mem).U (trRetr Fch.r kcen_mem_smooth kcen_add_mem) v) (hq : d.q = Fch.𝓜.gam (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 v))) {w : (KSrc X 𝒜 h) 0} (hw : d.p w = w) :
    Fch.floorOp D₁ f v w = Fc.A (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) (D₁.model.gam (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) (scDeriv (E := KSrc X 𝒜 h) (F := X.Fm) (trU Fch.r) (fun q => D.s (Fch.par q)) v w)) := by
  have hU := (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen.isScDomain
  have hvU := (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).retract_subset hv
  have h1 := (Fch.fibRead D₁).floor_apply hf hv hs (v := w) (by rw [← hp]; exact hw) (by
    have := d.maps w
    rw [hq, hw] at this
    exact this)
  have e : EqOn (fun q => D.s (Fch.par q)) (fun q => (Fch.fibRead D₁).B q (f (kcen X 𝒜 h + trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem q))) (trU Fch.r) := fun q hq' => by
    have hr := Fch.r.apply_mem_retract hq'
    change _ = Fc.B (Fch.par q) (f (kcen X 𝒜 h + (Fch.r (kcen X 𝒜 h + q) - kcen X 𝒜 h)))
    rw [add_sub_cancel, hfs _ hr]
    exact ((Fch.A_mem _ hr (D.s (Fch.par q)) (congrArg Prod.snd (D.model_sec _ (Fch.par_mem hq')))).2).symm
  have hsm : IsSc1 (E := KSrc X 𝒜 h) (F := X.Fm) (trU Fch.r) fun q => D.s (Fch.par q) := by
    have k1 := IsScSmooth.comp hU X.retr.isScDomain D.smooth Fch.smooth_par fun q hq' => X.retr.retract_subset (Fch.par_mem hq')
    exact (k1.congr hU fun q hq' => congrArg D.s (X.retr.apply_eq_self_of_mem_retract (Fch.par_mem hq'))).isSc1
  exact h1.trans (congrArg (fun z => Fc.A (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) (D₁.model.gam (Fch.par ((KSrc X 𝒜 h).toBase 1 v)) z)) (scDeriv_congr hU hsm e hvU w).symm)

end Chart

set_option maxHeartbeats 2000000 in
/-- **The transport along the path to the operator of the glued curve**, for smooth points `p = c + v_i` with positive gluing parameters which converge to the building `c` in the level `2`. The path is given by the same formula as in `BuildingNecks.eventually_goodAlong`, with the added term at both ends; `T` is the operator
at `c` with the added term, and `𝒮` any stabilization which is good at `T`. -/
theorem BuildingNecks.eventually_goodAlong_floor (D₁ : X.FormData) {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} [DecidableEq (Pr X.B)] (𝔅 : BuildingNecks C f (trU Fch.r)) (h0 : (0 : (KSrc X 𝒜 h) 0) ∈ trU Fch.r)
    (hf : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU Fch.r) fun q => f (kcen X 𝒜 h + q))
    {T : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hT : T.1 = Fch.floorOp D₁ f 0)
    {A₀ B₀ : Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀] [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀] (𝒮 : Stab ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0) A₀ B₀) (h𝒮 : 𝒮.Good T)
    {I : Type*} {l : Filter I} {v : I → (KSrc X 𝒜 h) 2} (hv : Tendsto v l (𝓝 0)) (hvs : ∀ᶠ i in l, (KSrc X 𝒜 h).toBase 2 (v i) ∈ (KSrc X 𝒜 h).smooth) (hvr : ∀ᶠ i in l, (KSrc X 𝒜 h).incl 1 (v i) ∈ rayPts (trU Fch.r)) :
    ∀ᶠ i in l, ∃ hF : ∀ t : unitInterval, (𝔅.path T.1 ((KSrc X 𝒜 h).incl 1 (v i)) (Fch.floorOp D₁ f ((KSrc X 𝒜 h).incl 1 (v i))) t).IsFredholm, GoodAlong T (toPath _ (𝔅.continuous_path _ _ _) hF) 𝒮 h𝒮 := by
  have hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) (trU Fch.r) := (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen
  have z1 : (KSrc X 𝒜 h).toBase 1 0 = 0 := map_zero _
  have z2 : (KSrc X 𝒜 h).toBase 2 0 = 0 := map_zero _
  have hz : (0 : (KSrc X 𝒜 h) 0) ∈ (KSrc X 𝒜 h).smooth := (ScScale.mem_smooth_iff _).2 fun m => ⟨0, map_zero _⟩
  -- the points in the level `1`
  have t1 : Tendsto (fun i => (KSrc X 𝒜 h).incl 1 (v i)) l (𝓝 0) := by
    have := (((KSrc X 𝒜 h).incl 1).continuous.tendsto 0).comp hv
    rwa [map_zero] at this
  have t2 : Tendsto (fun i => (KSrc X 𝒜 h).incl 1 (v i)) l (𝓝[rayPts (trU Fch.r)] 0) := tendsto_nhdsWithin_iff.2 ⟨t1, hvr⟩
  have tU : ∀ᶠ i in l, (KSrc X 𝒜 h).toBase 1 ((KSrc X 𝒜 h).incl 1 (v i)) ∈ (trU Fch.r) := hvr.mono fun i hi => hi.1
  -- the values in the level `2`
  let F₀ := (mapBundle 𝒜 h).sp 2 le_rfl
  let g : (KSrc X 𝒜 h) 0 → F₀ 0 := fun q => f (kcen X 𝒜 h + q)
  let η : I → F₀ 2 := fun i => levelMap (E := KSrc X 𝒜 h) (F := F₀) g 2 (v i)
  let η₀ : F₀ 2 := levelMap (E := KSrc X 𝒜 h) (F := F₀) g 2 0
  have g0 : IsSc0 (KSrc X 𝒜 h) F₀ (trU Fch.r) g := hf.isSc1.isSc0
  have m0 : (0 : (KSrc X 𝒜 h) 2) ∈ (KSrc X 𝒜 h).lvlSet (trU Fch.r) 2 := by change (KSrc X 𝒜 h).toBase 2 0 ∈ (trU Fch.r); rw [z2]; exact h0
  have mi : ∀ᶠ i in l, v i ∈ (KSrc X 𝒜 h).lvlSet (trU Fch.r) 2 := tU
  have e0 : F₀.toBase 2 η₀ = g 0 := (g0.toBase_levelMap m0).trans (by rw [z2])
  have ei : ∀ᶠ i in l, F₀.toBase 2 (η i) = g ((KSrc X 𝒜 h).toBase 1 ((KSrc X 𝒜 h).incl 1 (v i))) := mi.mono fun i hi => g0.toBase_levelMap hi
  have tη : Tendsto η l (𝓝 η₀) := (g0.continuousOn 2 0 m0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hv, mi⟩)
  have s0 : F₀.toBase 2 η₀ ∈ F₀.smooth := by rw [e0]; exact hf.mem_smooth h0 hz
  have si : ∀ᶠ i in l, F₀.toBase 2 (η i) ∈ F₀.smooth := by
    filter_upwards [ei, tU, hvs] with i a b d
    rw [a]; exact hf.mem_smooth b d
  -- the derivatives of the sc⁺-sections, without the added terms
  have x0 : (KSrc X 𝒜 h).toBase 1 0 ∈ (trU Fch.r) := by rw [z1]; exact h0
  have fs0 : f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 0) ∈ F₀.smooth := by rw [z1]; exact hf.mem_smooth h0 hz
  let κ : (KSrc X 𝒜 h) 1 → F₀ 0 → (KSrc X 𝒜 h) 0 →L[ℝ] F₀ 0 := fun x ζ => scDeriv (E := KSrc X 𝒜 h) (F := F₀) (trU Fch.r) (fun q => (Fch.fibRead D₁).P q ζ) x - (Fch.fibRead D₁).corr x ζ
  have c1 : CollCpt (fun i => κ ((KSrc X 𝒜 h).incl 1 (v i)) (F₀.toBase 2 (η i))) l := ((Fch.fibRead D₁).smooth_P.collCpt_scDeriv hU t1 tU x0 tη si).sub ((Fch.fibRead D₁).collCpt_corr t1 tU x0 tη si)
  have c2 : ∀ w, Tendsto (fun i => κ ((KSrc X 𝒜 h).incl 1 (v i)) (F₀.toBase 2 (η i)) w) l (𝓝 (κ 0 (F₀.toBase 2 η₀) w)) := fun w =>
    ((Fch.fibRead D₁).smooth_P.tendsto_scDeriv hU t1 tU x0 tη si s0 w).sub ((Fch.fibRead D₁).tendsto_corr t1 tU x0 tη si s0 w)
  have hκ : ∀ {x : (KSrc X 𝒜 h) 1}, (KSrc X 𝒜 h).toBase 1 x ∈ trU Fch.r → f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 x) ∈ F₀.smooth → Fch.floorOp D₁ f x = dF f (trU Fch.r) x - κ x (f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 x)) := fun {x} a b => by
    unfold SFT.FaceChart.floorOp
    rw [dShift_eq Fch.𝓜 Fch.hrO hf a b]
    exact sub_add (dF f (trU Fch.r) x) _ _
  have hT' : T.1 = dF f (trU Fch.r) 0 - κ 0 (F₀.toBase 2 η₀) := by
    rw [hT, hκ x0 fs0, e0, z1]
  have hK : IsCompactOperator (κ 0 (F₀.toBase 2 η₀)) := by
    have hc : Tendsto (fun _ : Unit => (0 : (KSrc X 𝒜 h) 1)) ⊤ (𝓝 0) := tendsto_const_nhds
    have hc' : Tendsto (fun _ : Unit => η₀) ⊤ (𝓝 η₀) := tendsto_const_nhds
    have k := ((Fch.fibRead D₁).smooth_P.collCpt_scDeriv hU hc (Eventually.of_forall fun _ => x0) x0 hc' (Eventually.of_forall fun _ => s0)).sub ((Fch.fibRead D₁).collCpt_corr hc (Eventually.of_forall fun _ => x0) x0 hc' (Eventually.of_forall fun _ => s0))
    exact k.isCompact.exists.choose_spec
  have h4 : ∀ (j : Pr X.B) (g : mdP (fun j => (𝔅.S j).T) 0 j →L[ℝ] ℝ), Tendsto (fun R => ‖g ∘L mdC 0 (fun j => (𝔅.S j).T) j R‖) atTop (𝓝 0) := fun j g => tendsto_functional_cutE isEndCut_endCut g
  have key := FillNecks.eventually_goodAlong_sub (isNeckModel_choice 𝔅.S) h4 (𝔅.necks.comp t2) (fun j => (𝔅.len j).comp t2) 𝔅.ends hK hT' (𝔅.near.comp t2) (fun w => tendsto_scDeriv_apply hf.isSc1 x0 t1 tU w) c1 c2 𝒮 h𝒮
  filter_upwards [key, ei, tU, hvs] with i a b d e
  have fsi : f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 ((KSrc X 𝒜 h).incl 1 (v i))) ∈ F₀.smooth := hf.mem_smooth d e
  have : Fch.floorOp D₁ f ((KSrc X 𝒜 h).incl 1 (v i)) = dF f (trU Fch.r) ((KSrc X 𝒜 h).incl 1 (v i)) - κ ((KSrc X 𝒜 h).incl 1 (v i)) (F₀.toBase 2 (η i)) := by
    rw [hκ d fsi, b]
  exact a.2 _ this

end SFT.Filler
