import SFT.Fredholm.FrameTransfer

/-!
# The operator with antipodal asymptotic constants in a moving frame

Continuation of `SFT.Fredholm.FrameTransfer`; the notation is explained there.

* `Frame.tan`: the maps `u ∈ H^{k,δ}(ℝ × S¹, ℝ^ι)` of the form `G w`, i.e. with `u(s, t) ∈ G(t) V` for almost all `(s, t)`
  (`Frame.mem_tan_iff`); it is everything if `G(t)` is onto (`Frame.tan_eq_univ`).
* `Frame.Intertwines`: the conditions (*) for a family `J(p, t)`, `S(p, t)` at the parameter `p`, for the frame `G(t + a)` and `S₀(t + a)`, and
  `X_j(p, t) = G(t + a) e_j(t + a)`.
* **`frozenOp_frame`**: `T_0(G w, c) = G (∂_s w + J₀ ∂_t w + S₀ w - 2β' ∑ c_j e_j)`.
* `frozenOp_rot`: rotation in `t`.
* **`frozen_bijOn`**: `T_0` maps `tan × ℝ^κ` bijectively onto `tan`, on every level, if `e` is a basis of the kernel of `A = -J₀ ∂_t - S₀` and `0` is the only
  possible point of `σ(A)` in `[-δ, δ]`; **`frozen_bijective`**: if moreover `G(t)` is onto, `T_0` is bijective.
* **`frozen_bound`**: `‖(u, c)‖ ≤ C ‖T_0(u, c)‖` on `tan × ℝ^κ`, with a constant independent of the shift `a` and of `J`, `S`, `X`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology MeasureTheory Function
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck GWMemoir.NeckNeg SFT.Orbit SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J₀ : ComplexStr V}
  {S₀ : C(S¹, V →L[ℝ] V)} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ℓ m : ℕ} {d : ℝ} {hd : 0 ≤ d} {β : ℝ → ℝ}

/-! ## 1. The model operator -/

theorem per_const (A : V →L[ℝ] V) (t : ℝ) : (fun _ : ℝ => A) (t + 1) = (fun _ : ℝ => A) t := rfl

theorem per_loop {X : Type*} [TopologicalSpace X] (A : C(S¹, X)) (t : ℝ) :
    (fun t : ℝ => A (t : S¹)) (t + 1) = (fun t : ℝ => A (t : S¹)) t := by
  simp only [AddCircle.coe_add, AddCircle.coe_period, add_zero]

/-- The values of `∂_s w + J₀ ∂_t w + S₀ w`. -/
theorem vec_dOp (hs : IsLoopSmooth S₀) {k : ℕ} (hk : 2 ≤ k) (w : Fin n → H (k + 1) hd) : ∀ᵐ x ∂cyl,
    vec b (vl (dOp k hd (matJ b J₀) (matS b S₀) (isCoef_matS hs) w) x) = vec b (vl (fun i => dsH k hd (w i)) x) +
      (J₀.J (vec b (vl (fun i => dtH k hd (w i)) x)) + S₀ (x.2 : S¹) (vec b (vl w x))) := by
  let MJ := matEnd PUnit b (contDiff_const (c := J₀.J)) (per_const J₀.J)
  let MS := matEnd PUnit b hs (per_loop S₀)
  let a : Fin n → H k hd := fun i => dsH k hd (w i)
  let b₁ := mulT hk MJ 0 fun i => dtH k hd (w i)
  let b₂ := mulT hk MS 0 fun i => lowH k hd (w i)
  have e0 : dOp k hd (matJ b J₀) (matS b S₀) (isCoef_matS hs) w = a + (b₁ + b₂) := by
    funext i
    rw [dOp_apply, tOp_apply, Finset.sum_add_distrib]
    refine congrArg (dsH k hd (w i) + ·) (congrArg₂ (· + ·) ?_ ?_)
    · refine Eq.trans ?_ (mulT_eq_sum hk MJ 0 _ i).symm
      exact Finset.sum_congr rfl fun l _ => (mulF_const _ _).symm
    · exact (mulT_eq_sum hk MS 0 _ i).symm
  rw [e0]
  filter_upwards [vl_add a (b₁ + b₂), vl_add b₁ b₂, vl_mulT hk MJ 0 fun i => dtH k hd (w i),
    vl_mulT hk MS 0 fun i => lowH k hd (w i)] with x e1 e2 e3 e4
  have f3 := e3.trans (app_matEnd (contDiff_const (c := J₀.J)) (per_const J₀.J) 0 x.2 _)
  have f4 := e4.trans (app_matEnd hs (per_loop S₀) 0 x.2 _)
  rw [e1, e2, f3, f4, vec_add, vec_add, vec_inner, vec_inner]
  rfl

/-- The values of `T_0` in the model. -/
theorem vec_dAnti (hS : IsSymm S₀) (hs : IsLoopSmooth S₀) (hβ : IsCutoff β) {k : ℕ} (hk : 2 ≤ k)
    (w : Fin n → H (k + 1) hd) (z : kerLoops J₀ S₀) : ∀ᵐ x ∂cyl,
    vec b (vl (dAnti b J₀ k hd hS hs hβ (w, z)) x) = vec b (vl (fun i => dsH k hd (w i)) x) +
      (J₀.J (vec b (vl (fun i => dtH k hd (w i)) x)) + S₀ (x.2 : S¹) (vec b (vl w x))) -
        (2 * deriv β x.1) • (z : C(S¹, V)) (x.2 : S¹) := by
  have e0 : dAnti b J₀ k hd hS hs hβ (w, z) =
      dOp k hd (matJ b J₀) (matS b S₀) (isCoef_matS hs) w + (-2 : ℝ) • kerL b J₀ k hd hs hβ z := by
    rw [dAnti_apply, dConst_apply, dOpC_apply, ← map_smul]
    congr 2; module
  rw [e0]
  filter_upwards [vec_dOp (b := b) (J₀ := J₀) hs hk w,
    vl_add (dOp k hd (matJ b J₀) (matS b S₀) (isCoef_matS hs) w) ((-2 : ℝ) • kerL b J₀ k hd hs hβ z),
    vl_smul (-2 : ℝ) (kerL b J₀ k hd hs hβ z), ae_all_iff.2 fun j => val_kerL (m := k) (hδ := hd) (b := b) hs hβ z j] with x e1 e2 e3 e4
  have e5 : vl (kerL b J₀ k hd hs hβ z) x = deriv β x.1 • fun j => ⟪b j, (z : C(S¹, V)) (x.2 : S¹)⟫ := funext e4
  have e6 : ∀ (c : ℝ) (r : Fin n → ℝ), vec b (c • r) = c • vec b r := vec_smul
  rw [e2, vec_add, e1, e3, e5, e6, e6, vec_inner, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2; ring

/-! ## 2. The conditions on the coefficients -/

/-- **The conditions (*)** at the parameter `p`, for the loops shifted by `a`:
`J G = G J₀`, `J G' + S G = G S₀`, `X_j = G e_j`, where `G`, `G'`, `S₀`, `e_j` are taken at `t + a`. -/
structure Frame.Intertwines (F : Frame V ι) (J₀ : ComplexStr V) (S₀ : C(S¹, V →L[ℝ] V)) (e : κ → C(S¹, V))
    (J S : LoopMat P ι ι) (X : LoopMat P ι κ) (p : P) (a : ℝ) : Prop where
  J_eq : ∀ t v, J.app p t (F.G (t + a) v) = F.G (t + a) (J₀.J v)
  S_eq : ∀ t v, J.app p t (deriv F.G (t + a) v) + S.app p t (F.G (t + a) v) = F.G (t + a) (S₀ ((t + a : ℝ) : S¹) v)
  X_eq : ∀ t c, X.app p t c = F.G (t + a) (∑ j, c j • e j ((t + a : ℝ) : S¹))

namespace Frame

variable (F : Frame V ι)

/-- The multiplication by the frame. -/
abbrev mG (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (b : OrthonormalBasis (Fin n) ℝ V) :
    LoopMat P ι (Fin n) := matOut P b F.smooth_G F.per_G

/-- The multiplication by the left inverse. -/
abbrev mL (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (b : OrthonormalBasis (Fin n) ℝ V) :
    LoopMat P (Fin n) ι := matIn P b F.smooth_L F.per_L

theorem smooth_dG : ContDiff ℝ ∞ (deriv F.G) := (contDiff_infty_iff_deriv.1 F.smooth_G).2

theorem per_dG (t : ℝ) : deriv F.G (t + 1) = deriv F.G t := by
  rw [← deriv_comp_add_const]; congr 1; exact funext F.per_G

variable {F} in
/-- `L G w = w`. -/
theorem mulT_L_G {k : ℕ} (hk : 2 ≤ k) (p : P) (w : Fin n → H k hd) : mulT hk (F.mL P b) p (mulT hk (F.mG P b) p w) = w :=
  mulT_id hk (fun t x => by rw [app_matOut, app_matIn, F.left]; exact funext fun k => inner_vec x k) w

/-- **The maps `u` with `u(s, t) ∈ G(t + a) V`.** -/
def tan (a : ℝ) (k : ℕ) (hd : 0 ≤ d) : Set (ι → H k hd) := {u | ∀ᵐ y ∂cyl, vl u y ∈ range (F.G (y.2 + a))}

theorem tan_eq_univ (h : ∀ t, Surjective (F.G t)) (a : ℝ) (k : ℕ) : F.tan a k hd = univ :=
  eq_univ_of_forall fun _ => ae_of_all _ fun _ => h _ _

variable {F}

variable (b) in
/-- The maps with values in `G(t) V` are the maps `G w`. -/
theorem mem_tan_iff {k : ℕ} (hk : 2 ≤ k) (p : P) {u : ι → H k hd} : u ∈ F.tan 0 k hd ↔ ∃ w, mulT hk (F.mG P b) p w = u := by
  constructor
  · intro h
    refine ⟨mulT hk (F.mL P b) p u, vl_ext ?_⟩
    filter_upwards [h, vl_mulT hk (F.mG P b) p (mulT hk (F.mL P b) p u), vl_mulT hk (F.mL P b) p u] with y e1 e2 e3
    obtain ⟨v, hv⟩ := e1
    rw [add_zero] at hv
    rw [e2, e3, app_matIn, app_matOut, vec_inner, ← hv, F.left]
  · rintro ⟨w, rfl⟩
    filter_upwards [vl_mulT hk (F.mG P b) p w] with y e
    rw [e, app_matOut, add_zero]
    exact mem_range_self _

end Frame

variable {F : Frame V ι} {e : κ → C(S¹, V)} {J S : LoopMat P ι ι} {X : LoopMat P ι κ} {p : P}

/-- **The operator in the frame**: `T_0(G w, c) = G (∂_s w + J₀ ∂_t w + S₀ w - 2β' ∑ c_j e_j)`. -/
theorem frozenOp_frame (h : F.Intertwines J₀ S₀ e J S X p 0) (hℓ : 2 ≤ ℓ) (hS : IsSymm S₀) (hs : IsLoopSmooth S₀) (hβ : IsCutoff β)
    (w : Fin n → H (ℓ + 1 + m) hd) (c : κ → ℝ) (z : kerLoops J₀ S₀) (hz : (z : C(S¹, V)) = ∑ j, c j • e j) :
    frozenOp hℓ m hd hβ J S X p (mulT (by omega) (F.mG P b) p w, c) =
      mulT (by omega) (F.mG P b) p (dAnti b J₀ (ℓ + m) hd hS hs hβ (up w, z)) := by
  have hk : 2 ≤ ℓ + m := by omega
  let G' : LoopMat P ι (Fin n) := matOut P b F.smooth_dG F.per_dG
  have hG' : ∀ i k t, HasDerivAt (fun t => (F.mG P b).B i k (p, t)) (G'.B i k (p, t)) t := fun i k t => by
    have h1 : HasDerivAt F.G (deriv F.G t) t := (F.smooth_G.differentiable (by simp) t).hasDerivAt
    exact hasDerivAt_pi.1 (h1.clm_apply (hasDerivAt_const t (b k)) |>.congr_deriv (by simp)) i
  refine vl_ext ?_
  have a1 := dsC_mulT hℓ (F.mG P b) p w
  have a2 := dtC_mulT hℓ (F.mG P b) G' p hG' w
  filter_upwards [vl_frozenOp hℓ hβ J S X p (mulT (by omega) (F.mG P b) p w, c),
    vl_mulT hk (F.mG P b) p (dAnti b J₀ (ℓ + m) hd hS hs hβ (up w, z)), vec_dAnti (b := b) hS hs hβ hk (up w) z,
    vl_mulT hk (F.mG P b) p fun i => dsC ℓ m hd (w i), vl_mulT hk (F.mG P b) p fun i => dtC ℓ m hd (w i),
    vl_mulT hk G' p fun i => inC ℓ m hd (w i), vl_add (mulT hk (F.mG P b) p fun i => dtC ℓ m hd (w i)) (mulT hk G' p fun i => inC ℓ m hd (w i)),
    vl_mulT (by omega) (F.mG P b) p w] with x e1 e2 e3 e4 e5 e6 e7 e8
  rw [e1, e2, app_matOut, e3, a1, a2, e4, e7, e5, e6, e8, app_add, app_matOut, app_matOut, app_matOut, app_matOut]
  have b1 := h.J_eq x.2 (vec b (vl (fun i => dtC ℓ m hd (w i)) x))
  have b2 := h.S_eq x.2 (vec b (vl w x))
  have b3 := h.X_eq x.2 ((2 * deriv β x.1) • c)
  simp only [add_zero] at b1 b2 b3
  have b4 : ∑ j, ((2 * deriv β x.1) • c) j • e j (x.2 : S¹) = (2 * deriv β x.1) • (z : C(S¹, V)) (x.2 : S¹) := by
    rw [hz, ContinuousMap.sum_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_assoc]; rfl
  rw [b4] at b3
  rw [vl_inC, vl_up, b1, b3, map_sub, map_add, map_add, ← b2, add_assoc (F.G x.2 (J₀.J _))]
  rfl

/-! ## 3. The isomorphism, without shift -/

theorem exists_bound_matOut {G : ℝ → V →L[ℝ] (ι → ℝ)} (hG : ContDiff ℝ ∞ G) (hp : ∀ t, G (t + 1) = G t) {k : ℕ} (hk : 2 ≤ k) (hd : 0 ≤ d) :
    ∃ C, 0 ≤ C ∧ ∀ (p : P) (u : Fin n → H k hd), ‖mulT hk (matOut P b hG hp) p u‖ ≤ C * ‖u‖ := by
  refine ⟨‖mulTL hk hd (matOut P b hG hp) 0‖, norm_nonneg _, fun p u => ?_⟩
  have h1 : mulT hk (matOut P b hG hp) p u = mulTL hk hd (matOut P b hG hp) 0 u := by
    rw [mulTL_apply]
    refine vl_ext ?_
    filter_upwards [vl_mulT hk (matOut P b hG hp) p u, vl_mulT hk (matOut P b hG hp) 0 u] with y e1 e2
    rw [e1, e2, app_matOut, app_matOut]
  rw [h1]; exact ContinuousLinearMap.le_opNorm _ _

theorem exists_bound_matIn {L : ℝ → (ι → ℝ) →L[ℝ] V} (hL : ContDiff ℝ ∞ L) (hp : ∀ t, L (t + 1) = L t) {k : ℕ} (hk : 2 ≤ k) (hd : 0 ≤ d) :
    ∃ C, 0 ≤ C ∧ ∀ (p : P) (u : ι → H k hd), ‖mulT hk (matIn P b hL hp) p u‖ ≤ C * ‖u‖ := by
  refine ⟨‖mulTL hk hd (matIn P b hL hp) 0‖, norm_nonneg _, fun p u => ?_⟩
  have h1 : mulT hk (matIn P b hL hp) p u = mulTL hk hd (matIn P b hL hp) 0 u := by
    rw [mulTL_apply]
    refine vl_ext ?_
    filter_upwards [vl_mulT hk (matIn P b hL hp) p u, vl_mulT hk (matIn P b hL hp) 0 u] with y e1 e2
    rw [e1, e2, app_matIn, app_matIn]
  rw [h1]; exact ContinuousLinearMap.le_opNorm _ _

theorem coe_sum_basis (e : Module.Basis κ ℝ (kerLoops J₀ S₀)) (c : κ → ℝ) :
    ((∑ j, c j • e j : kerLoops J₀ S₀) : C(S¹, V)) = ∑ j, c j • (e j : C(S¹, V)) := by
  simp only [Submodule.coe_sum, Submodule.coe_smul]

section Zero

variable {e : Module.Basis κ ℝ (kerLoops J₀ S₀)} (h : F.Intertwines J₀ S₀ (fun j => (e j : C(S¹, V))) J S X p 0) (hℓ : 2 ≤ ℓ) (hd0 : 0 < d)
  (h0 : ∀ μ ∈ specSet (asymOp J₀ S₀), |μ| ≤ d → μ = 0) (hS : IsSymm S₀) (hs : IsLoopSmooth S₀) (hβ : IsCutoff β)

include h hS hs in
theorem frozen_frame' (w : Fin n → H (ℓ + 1 + m) hd) (c : κ → ℝ) :
    frozenOp hℓ m hd hβ J S X p (mulT (by omega) (F.mG P b) p w, c) =
      mulT (by omega) (F.mG P b) p (dAnti b J₀ (ℓ + m) hd hS hs hβ (up w, ∑ j, c j • e j)) :=
  frozenOp_frame h hℓ hS hs hβ w c _ (coe_sum_basis e c)

include h h0 hS hs hd0 in
theorem frozen_bijOn_zero : BijOn (frozenOp hℓ m hd hβ J S X p) (F.tan 0 (ℓ + 1 + m) hd ×ˢ univ) (F.tan 0 (ℓ + m) hd) := by
  let b := stdOrthonormalBasis ℝ V
  have hk : 2 ≤ ℓ + m := by omega
  have hk' : 2 ≤ ℓ + 1 + m := by omega
  have hb := dAnti_bijective (b := b) (m := ℓ + m) (hδ := hd) hd0 h0 hS hs hβ
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, c⟩ ⟨hu, -⟩
    obtain ⟨w, rfl⟩ := (Frame.mem_tan_iff b hk' p).1 hu
    exact (Frame.mem_tan_iff b hk p).2 ⟨_, (frozen_frame' h hℓ hS hs hβ w c).symm⟩
  · rintro ⟨u, c⟩ ⟨hu, -⟩ ⟨u', c'⟩ ⟨hu', -⟩ hh
    obtain ⟨w, rfl⟩ := (Frame.mem_tan_iff b hk' p).1 hu
    obtain ⟨w', rfl⟩ := (Frame.mem_tan_iff b hk' p).1 hu'
    rw [frozen_frame' h hℓ hS hs hβ, frozen_frame' h hℓ hS hs hβ] at hh
    have h1 := congrArg (mulT hk (F.mL P b) p) hh
    rw [Frame.mulT_L_G, Frame.mulT_L_G] at h1
    have h2 := Prod.ext_iff.1 (hb.1 h1)
    have h3 : ∑ j, c j • e j = ∑ j, c' j • e j := h2.2
    rw [up_injective h2.1]
    have h4 := congrArg e.equivFun h3
    rw [← e.equivFun_symm_apply, ← e.equivFun_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h4
    rw [h4]
  · intro f hf
    obtain ⟨g, rfl⟩ := (Frame.mem_tan_iff b hk p).1 hf
    obtain ⟨⟨w₁, z⟩, rfl⟩ := hb.2 g
    obtain ⟨w, rfl⟩ := up_surjective w₁
    refine ⟨(mulT hk' (F.mG P b) p w, e.equivFun z), ⟨(Frame.mem_tan_iff b hk' p).2 ⟨w, rfl⟩, mem_univ _⟩, ?_⟩
    rw [frozen_frame' h hℓ hS hs hβ, e.sum_equivFun]

end Zero

include F in
/-- The bound, with a constant which does not depend on `J`, `S`, `X`. -/
theorem frozen_bound_zero (e : Module.Basis κ ℝ (kerLoops J₀ S₀)) (hℓ : 2 ≤ ℓ) (m : ℕ) (hd0 : 0 < d)
    (h0 : ∀ μ ∈ specSet (asymOp J₀ S₀), |μ| ≤ d → μ = 0) (hS : IsSymm S₀) (hs : IsLoopSmooth S₀) (hβ : IsCutoff β) :
    ∃ C, 0 ≤ C ∧ ∀ (J S : LoopMat P ι ι) (X : LoopMat P ι κ) (p : P), F.Intertwines J₀ S₀ (fun j => (e j : C(S¹, V))) J S X p 0 →
      ∀ y ∈ F.tan 0 (ℓ + 1 + m) hd0.le ×ˢ univ, ‖y‖ ≤ C * ‖frozenOp hℓ m hd0.le hβ J S X p y‖ := by
  let b := stdOrthonormalBasis ℝ V
  have hk : 2 ≤ ℓ + m := by omega
  have hk' : 2 ≤ ℓ + 1 + m := by omega
  have := finiteDimensional_kerLoops (J := J₀) hS
  let T := dIsoA b (ℓ + m) hd0 h0 hS hs hβ
  have hT : ∀ x, T x = dAnti b J₀ (ℓ + m) hd0.le hS hs hβ x := fun x => rfl
  obtain ⟨C₁, a1, c1⟩ := exists_bound_matOut (P := P) (b := b) F.smooth_G F.per_G hk' hd0.le
  obtain ⟨C₂, a2, c2⟩ := exists_bound_matIn (P := P) (b := b) F.smooth_L F.per_L hk hd0.le
  let E := LinearMap.toContinuousLinearMap (e.equivFun : kerLoops J₀ S₀ →ₗ[ℝ] κ → ℝ)
  have hE : ∀ z, E z = e.equivFun z := fun z => rfl
  let K := ‖T.symm.toContinuousLinearMap‖
  have hK : ∀ g, ‖T.symm g‖ ≤ K * ‖g‖ := fun g => T.symm.toContinuousLinearMap.le_opNorm g
  have hK0 : 0 ≤ K := norm_nonneg _
  refine ⟨(C₁ + ‖E‖) * (K * C₂), by positivity, fun J S X p h => ?_⟩
  rintro ⟨u, c⟩ ⟨hu, -⟩
  obtain ⟨w, rfl⟩ := (Frame.mem_tan_iff b hk' p).1 hu
  set f := frozenOp hℓ m hd0.le hβ J S X p (mulT hk' (F.mG P b) p w, c) with hf
  have h1 := frozen_frame' (b := b) h hℓ hS hs hβ (hd := hd0.le) (m := m) w c
  have h2 : (up w, ∑ j, c j • e j) = T.symm (mulT hk (F.mL P b) p f) := by
    rw [hf, h1, Frame.mulT_L_G, ← hT, T.symm_apply_apply]
  have h3 : ‖(up w, ∑ j, c j • e j)‖ ≤ K * C₂ * ‖f‖ := by
    rw [h2, mul_assoc]; exact (hK _).trans (mul_le_mul_of_nonneg_left (c2 p f) hK0)
  have h4 : ‖w‖ ≤ K * C₂ * ‖f‖ := (norm_le_up w).trans ((norm_fst_le (up w, ∑ j, c j • e j)).trans h3)
  have h5 : c = E (∑ j, c j • e j) := by
    rw [hE, ← e.equivFun_symm_apply, LinearEquiv.apply_symm_apply]
  have h6 : ‖c‖ ≤ ‖E‖ * (K * C₂ * ‖f‖) := by
    rw [h5]
    exact (E.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_snd_le (up w, ∑ j, c j • e j)).trans h3) (norm_nonneg _))
  have h7 := (c1 p w).trans (mul_le_mul_of_nonneg_left h4 a1)
  have h8 : 0 ≤ K * C₂ * ‖f‖ := by positivity
  have h9 : (C₁ + ‖E‖) * (K * C₂) * ‖f‖ = C₁ * (K * C₂ * ‖f‖) + ‖E‖ * (K * C₂ * ‖f‖) := by ring
  have h10 : 0 ≤ ‖E‖ * (K * C₂ * ‖f‖) := by positivity
  have h11 : 0 ≤ C₁ * (K * C₂ * ‖f‖) := by positivity
  rw [h9]
  exact max_le (h7.trans (le_add_of_nonneg_right h10)) (h6.trans (le_add_of_nonneg_left h11))

/-! ## 4. The rotation in `t` -/

/-- The rotation `u(s, t - ϑ)`. -/
def rotU {k : ℕ} (ϑ : ℝ) (u : ι → H k hd) : ι → H k hd := fun i => shH 0 ϑ (u i)

theorem rotU_neg {k : ℕ} (ϑ : ℝ) (u : ι → H k hd) : rotU (-ϑ) (rotU ϑ u) = u := funext fun i => by
  have := shH_shH 0 ϑ (u i); rwa [neg_zero] at this

theorem rotU_neg' {k : ℕ} (ϑ : ℝ) (u : ι → H k hd) : rotU ϑ (rotU (-ϑ) u) = u := by
  have := rotU_neg (-ϑ) u; rwa [neg_neg] at this

theorem norm_rotU_le {k : ℕ} (ϑ : ℝ) (u : ι → H k hd) : ‖rotU ϑ u‖ ≤ Fintype.card (idx k) * ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  refine (norm_shH_le 0 ϑ (u i)).trans ?_
  rw [abs_zero, mul_zero, Real.exp_zero, mul_one]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (by positivity)

theorem Frame.G_add_int (F : Frame V ι) (t : ℝ) (j : ℤ) : F.G (t + j) = F.G t := by
  have h : Function.Periodic F.G 1 := F.per_G
  simpa using h.int_mul j t

theorem rotU_mem_tan {k : ℕ} (a : ℝ) {u : ι → H k hd} (h : u ∈ F.tan 0 k hd) : rotU (-a) u ∈ F.tan a k hd := by
  have hq := (measurePreserving_shT 0 (-a)).quasiMeasurePreserving
  change ∀ᵐ y ∂cyl, _
  filter_upwards [hq.ae h, ae_all_iff.2 fun i => val_shH 0 (-a) (u i)] with y e1 e2
  have e3 : vl (rotU (-a) u) y = vl u (Neck.shT 0 (-a) y) := funext e2
  obtain ⟨j, hj⟩ := rot_int (-a) y.2
  have e4 : F.G ((Neck.shT 0 (-a) y).2 + 0) = F.G (y.2 + a) := by
    change F.G (rot (-a) y.2 + 0) = _
    rw [add_zero, hj, F.G_add_int, sub_neg_eq_add]
  rw [e3, ← e4]; exact e1

theorem rotU_mem_tan' {k : ℕ} (a : ℝ) {u : ι → H k hd} (h : u ∈ F.tan a k hd) : rotU a u ∈ F.tan 0 k hd := by
  have hq := (measurePreserving_shT 0 a).quasiMeasurePreserving
  change ∀ᵐ y ∂cyl, _
  filter_upwards [hq.ae h, ae_all_iff.2 fun i => val_shH 0 a (u i)] with y e1 e2
  have e3 : vl (rotU a u) y = vl u (Neck.shT 0 a y) := funext e2
  obtain ⟨j, hj⟩ := rot_int a y.2
  have e4 : F.G ((Neck.shT 0 a y).2 + a) = F.G (y.2 + 0) := by
    change F.G (rot a y.2 + a) = _
    rw [add_zero, hj, show y.2 - a + j + a = y.2 + j by ring, F.G_add_int]
  rw [e3, ← e4]; exact e1

/-- The family shifted by `a`: `(p, t) ↦ B(p, t - a)`. -/
def _root_.SFT.Filler.LoopMat.sh {κ ι : Type} (a : ℝ) (B : LoopMat P κ ι) : LoopMat P κ ι where
  B j i x := B.B j i (x.1, x.2 - a)
  smooth j i := (B.smooth j i).comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  periodic j i p t := by
    have := B.periodic j i p (t - a)
    simp only at this ⊢
    rw [← this]; congr 2; ring

theorem app_sh {κ ι : Type} [Fintype ι] (a : ℝ) (B : LoopMat P κ ι) (p : P) (t : ℝ) (x : ι → ℝ) :
    (B.sh a).app p t x = B.app p (t - a) x := rfl

/-- Shifting the coefficients reduces the conditions (*) to the case `a = 0`. -/
theorem Frame.Intertwines.sh {f : κ → C(S¹, V)} {a : ℝ} (h : F.Intertwines J₀ S₀ f J S X p a) :
    F.Intertwines J₀ S₀ f (J.sh a) (S.sh a) (X.sh a) p 0 where
  J_eq t v := by have := h.J_eq (t - a) v; rw [sub_add_cancel] at this; rwa [app_sh, add_zero]
  S_eq t v := by have := h.S_eq (t - a) v; rw [sub_add_cancel] at this; rwa [app_sh, app_sh, add_zero]
  X_eq t c := by have := h.X_eq (t - a) c; rw [sub_add_cancel] at this; rwa [app_sh, add_zero]

theorem B_eq_sh {κ' ι' : Type} (B : LoopMat P κ' ι') (p : P) (a : ℝ) (j : κ') (i : ι') (t : ℝ) :
    B.B j i (p, t) = (B.sh a).B j i (p, t - -a) := by
  change _ = B.B j i (p, t - -a - a); congr 2; ring

/-- `T_0` for the rotated maps. -/
theorem frozenOp_rot (hℓ : 2 ≤ ℓ) (hβ : IsCutoff β) (J S : LoopMat P ι ι) (X : LoopMat P ι κ) (p : P) (a : ℝ)
    (y : (ι → H (ℓ + 1 + m) hd) × (κ → ℝ)) : frozenOp hℓ m hd hβ J S X p (rotU (-a) y.1, y.2) =
      rotU (-a) (frozenOp hℓ m hd hβ (J.sh a) (S.sh a) (X.sh a) p y) := by
  funext i
  have hk : 2 ≤ ℓ + m := by omega
  have e1 := DT_shH hℓ m J S p (B_eq_sh J p a) (B_eq_sh S p a) 0 y.1 i
  have e2 := congrFun (mulT_shH hk X p (B_eq_sh X p a) 0 fun j => (2 * y.2 j) • bump hβ 0 (ℓ + m) hd) i
  have e3 : shH 0 (-a) (bump hβ 0 (ℓ + m) hd) = bump hβ 0 (ℓ + m) hd := H.ext_ae (by
    have hq := (measurePreserving_shT 0 (-a)).quasiMeasurePreserving
    filter_upwards [val_shH 0 (-a) (bump hβ 0 (ℓ + m) hd), hq.ae (Neck.val_toH (m := ℓ + m) (hδ := hd) (isTest_deriv hβ 0)),
      Neck.val_toH (m := ℓ + m) (hδ := hd) (isTest_deriv hβ 0)] with y a b c
    refine a.trans (b.trans (c.trans ?_).symm)
    simp only [Neck.shT, sub_zero])
  simp only [map_smul, e3] at e2
  change DT hℓ m J S p (fun i => shH 0 (-a) (y.1 i)) i - mulT hk X p (fun j => (2 * y.2 j) • bump hβ 0 (ℓ + m) _) i = _
  rw [e1, e2, ← map_sub]; rfl

/-! ## 5. The main statements -/

/-- **`T_0(u, c) = ∂_s u + J ∂_t u + S u - 2β' ∑ c_j X_j` is a bijection `tan × ℝ^κ → tan`**, on every level, for every shift `a`. -/
theorem frozen_bijOn {e : Module.Basis κ ℝ (kerLoops J₀ S₀)} {a : ℝ} (h : F.Intertwines J₀ S₀ (fun j => (e j : C(S¹, V))) J S X p a)
    (hℓ : 2 ≤ ℓ) (hd0 : 0 < d) (h0 : ∀ μ ∈ specSet (asymOp J₀ S₀), |μ| ≤ d → μ = 0) (hS : IsSymm S₀) (hs : IsLoopSmooth S₀) (hβ : IsCutoff β) :
    BijOn (frozenOp hℓ m hd hβ J S X p) (F.tan a (ℓ + 1 + m) hd ×ˢ univ) (F.tan a (ℓ + m) hd) := by
  have h1 := frozen_bijOn_zero (m := m) (hd := hd) h.sh hℓ hd0 h0 hS hs hβ
  have key : ∀ y : (ι → H (ℓ + 1 + m) hd) × (κ → ℝ), frozenOp hℓ m hd hβ J S X p y =
      rotU (-a) (frozenOp hℓ m hd hβ (J.sh a) (S.sh a) (X.sh a) p (rotU a y.1, y.2)) := fun y => by
    rw [← frozenOp_rot, rotU_neg]
  refine ⟨fun y hy => ?_, fun y hy y' hy' hh => ?_, fun f hf => ?_⟩
  · rw [key]
    exact rotU_mem_tan a (h1.mapsTo ⟨rotU_mem_tan' a hy.1, mem_univ _⟩)
  · rw [key, key] at hh
    have h2 := congrArg (rotU a) hh
    rw [rotU_neg', rotU_neg'] at h2
    have m1 : (rotU a y.1, y.2) ∈ F.tan 0 (ℓ + 1 + m) hd ×ˢ (univ : Set (κ → ℝ)) := ⟨rotU_mem_tan' a hy.1, mem_univ _⟩
    have m2 : (rotU a y'.1, y'.2) ∈ F.tan 0 (ℓ + 1 + m) hd ×ˢ (univ : Set (κ → ℝ)) := ⟨rotU_mem_tan' a hy'.1, mem_univ _⟩
    have h3 : (rotU a y.1, y.2) = (rotU a y'.1, y'.2) := h1.injOn m1 m2 h2
    have h4 := congrArg (rotU (-a)) (Prod.ext_iff.1 h3).1
    rw [rotU_neg, rotU_neg] at h4
    exact Prod.ext h4 (Prod.ext_iff.1 h3).2
  · obtain ⟨y, hy, hy'⟩ := h1.surjOn (rotU_mem_tan' a hf)
    refine ⟨(rotU (-a) y.1, y.2), ⟨rotU_mem_tan a hy.1, mem_univ _⟩, ?_⟩
    rw [frozenOp_rot, hy', rotU_neg]

/-- If the frame is onto, `T_0` is bijective. -/
theorem frozen_bijective {e : Module.Basis κ ℝ (kerLoops J₀ S₀)} {a : ℝ} (h : F.Intertwines J₀ S₀ (fun j => (e j : C(S¹, V))) J S X p a)
    (hF : ∀ t, Surjective (F.G t)) (hℓ : 2 ≤ ℓ) (hd0 : 0 < d) (h0 : ∀ μ ∈ specSet (asymOp J₀ S₀), |μ| ≤ d → μ = 0)
    (hS : IsSymm S₀) (hs : IsLoopSmooth S₀) (hβ : IsCutoff β) : Bijective (frozenOp hℓ m hd hβ J S X p) := by
  have h1 := frozen_bijOn (m := m) (hd := hd) h hℓ hd0 h0 hS hs hβ
  rw [F.tan_eq_univ hF, F.tan_eq_univ hF, univ_prod_univ] at h1
  exact bijOn_univ.1 h1

variable (F) in
/-- **The bound**: `‖(u, c)‖ ≤ C ‖T_0(u, c)‖` for `u ∈ tan`, with a constant which does not depend on the shift `a`, nor on `J`, `S`, `X`, `p`. -/
theorem frozen_bound (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (e : Module.Basis κ ℝ (kerLoops J₀ S₀)) (hℓ : 2 ≤ ℓ) (m : ℕ) (hd0 : 0 < d)
    (h0 : ∀ μ ∈ specSet (asymOp J₀ S₀), |μ| ≤ d → μ = 0) (hS : IsSymm S₀) (hs : IsLoopSmooth S₀) (hβ : IsCutoff β) :
    ∃ C, 0 ≤ C ∧ ∀ (J S : LoopMat P ι ι) (X : LoopMat P ι κ) (p : P) (a : ℝ),
      F.Intertwines J₀ S₀ (fun j => (e j : C(S¹, V))) J S X p a →
      ∀ y ∈ F.tan a (ℓ + 1 + m) hd0.le ×ˢ univ, ‖y‖ ≤ C * ‖frozenOp hℓ m hd0.le hβ J S X p y‖ := by
  obtain ⟨C, hC, h1⟩ := frozen_bound_zero (P := P) (F := F) e hℓ m hd0 h0 hS hs hβ
  let N₁ : ℝ := Fintype.card (idx (ℓ + 1 + m))
  let N₂ : ℝ := Fintype.card (idx (ℓ + m))
  have hN₁ : 0 ≤ N₁ := Nat.cast_nonneg _
  have hN₂ : 0 ≤ N₂ := Nat.cast_nonneg _
  refine ⟨(N₁ + 1) * (C * N₂), by positivity, fun J S X p a h => ?_⟩
  rintro ⟨u, c⟩ ⟨hu, -⟩
  have h2 := h1 _ _ _ p h.sh (rotU a u, c) ⟨rotU_mem_tan' a hu, mem_univ _⟩
  have h3 := frozenOp_rot (m := m) (hd := hd0.le) hℓ hβ J S X p a (rotU a u, c)
  rw [rotU_neg] at h3
  set f := frozenOp hℓ m hd0.le hβ J S X p (u, c) with hf
  set f' := frozenOp hℓ m hd0.le hβ (J.sh a) (S.sh a) (X.sh a) p (rotU a u, c) with hf'
  have h4 : f' = rotU a f := by rw [h3, rotU_neg']
  have h5 : ‖f'‖ ≤ N₂ * ‖f‖ := by rw [h4]; exact norm_rotU_le a f
  have h6 : ‖(rotU a u, c)‖ ≤ C * N₂ * ‖f‖ := by
    rw [mul_assoc]; exact h2.trans (mul_le_mul_of_nonneg_left h5 hC)
  have h7 : ‖u‖ ≤ N₁ * (C * N₂ * ‖f‖) := by
    rw [← rotU_neg a u]
    exact (norm_rotU_le (-a) _).trans (mul_le_mul_of_nonneg_left ((norm_fst_le (rotU a u, c)).trans h6) hN₁)
  have h8 : ‖c‖ ≤ C * N₂ * ‖f‖ := (norm_snd_le (rotU a u, c)).trans h6
  have h9 : 0 ≤ C * N₂ * ‖f‖ := by positivity
  refine max_le (h7.trans ?_) (h8.trans ?_) <;> nlinarith

end SFT.Fredholm
