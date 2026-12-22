import GWMemoir.P1NN101
import GWMemoir.P1NN75
import GWMemoir.P1NCROnto

/-!
# The new section over `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 and
Lemmas 3.14–3.17 (transitions between ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`).

At `p = (0, v)` the equations of Theorem 2.57 read `η^± = ξ^± ∘ φ^±`, the adjusted target change is
the sidewise one, and the ghost-side neck map is the identity.

* `p1ng1_comp_zero`: composition of a.e. identities with the shifted neck map over `a′ = 0`;
* `p1ng1_read_X`, `p1ng1_read_Y`: the node pair `NB x + b` read as `exp_{u₀}(η_x)` in the chart at
  `e₂`, on each side;
* `p1ng1_zero_vals_X`, `p1ng1_zero_vals_Y`: the solution over `a′ = 0` is the reading of
  `g ∘ exp(η) ∘ D` on the two half cylinders;
* **`p1ng1_pre_zero`**: if `exp(η(x′)) = g ∘ exp(η(x)) ∘ (D ⊔ id)` and the far part `T` is `η(x′)`
  below the height of `y(σ + 1, 0)`, then the point `p1ng1Pre` over `a′ = 0` is `x′`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The neck maps over `a′ = 0` -/

section Strip

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}

lemma p1ng1_strip_zero {p : ℂ × W} (ha : p.1 = 0) {x : ℝ × ℝ} (hx : 0 < x.1) :
    (x.1 : ℂ) + x.2 * Complex.I + h ∈ h257_stripP h p.1 := by
  refine ⟨?_, Or.inl ha⟩
  simp
  linarith

/-- **The shifted neck map moves the half cylinder `s > 1` into itself.** -/
lemma p1ng1_re_zero (H : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 = 0) {y : ℝ × ℝ} (hy : 0 < y.1) :
    y.1 ≤ (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) y).1 := by
  obtain ⟨s2, s1⟩ := p1nc_lf_Np_small H hp (p1ng1_strip_zero (h := h) ha hy)
  have hre := p1nc_lf_Np_re (k1 := k1) (k2 := k2) (dp := dp) (p := p)
    (w := (y.1 : ℂ) + y.2 * Complex.I + h) (by linarith) (by linarith)
  have hdp := p1nc_lf_re_le (H.dp_le p hp)
  have hbig := H.big
  have hM := H.M_nonneg
  have hzre : ((y.1 : ℂ) + y.2 * Complex.I + h).re = y.1 + h := by simp
  rw [hzre] at hre
  rw [abs_le] at hre hdp
  change y.1 ≤ (p1ncLfNp k1 k2 dp p ((y.1 : ℂ) + y.2 * Complex.I + h)).re
  linarith

/-- **The ghost-side neck map over `a′ = 0` is the identity.** -/
lemma p1ng1_Nm_zero (H : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 = 0) (w : ℂ) : p1ncLfNm k1 k2 dm p w = w := by
  have hp' : p = (0, p.2) := Prod.ext ha rfl
  have hl : p1ncLfLg 0 = 0 := by simp [p1ncLfLg]
  rw [p1nc_lf_Nm_eq, hp', H.k1_zero _ hp.2, H.dm_zero _ hp.2]
  simp only [p1nc_lf_Xv_zero, mul_zero, zero_mul, hl]
  ring

/-- **Composition with the shifted neck map over `a′ = 0`**, on `s > 0`. -/
theorem p1ng1_comp_zero (H : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 = 0) {U Ψ : ℝ × ℝ → ℝ} (hU : U =ᵐ[cyl] Ψ) :
    ∀ᵐ x ∂cyl, 0 < x.1 →
      U (tr257_cylMap (fun z => p1ncLfNp k1 k2 dp p (z + h)) x) =
        Ψ (tr257_cylMap (fun z => p1ncLfNp k1 k2 dp p (z + h)) x) := by
  set F : ℂ → ℂ := fun z => p1ncLfNp k1 k2 dp p (z + h) with hFdef
  set S : Set (ℝ × ℝ) := {x | 0 < x.1} ∩ univ ×ˢ Ioc (0 : ℝ) 1 with hSdef
  have hSm : MeasurableSet S :=
    (measurableSet_Ioi.preimage measurable_fst).inter (MeasurableSet.univ.prod measurableSet_Ioc)
  have hFc : Continuous F :=
    (p1nc_lf_contDiff_Np H.k1_smooth H.k2_smooth H.dp_smooth).continuous.comp
      (continuous_const.prodMk (continuous_id.add continuous_const))
  have hψc : Continuous (p1neyRe F) := by
    have hz : Continuous fun x : ℝ × ℝ => (x.1 : ℂ) + x.2 * Complex.I :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    exact (Complex.continuous_re.comp (hFc.comp hz)).prodMk
      (Complex.continuous_im.comp (hFc.comp hz))
  have hder : ∀ x ∈ S, HasFDerivWithinAt (p1neyRe F)
      (p1neyDer (p1neyNpD k1 k2 p ((x.1 : ℂ) + x.2 * Complex.I + h))) S x := fun x hx => by
    obtain ⟨s2, s1⟩ := p1nc_lf_Np_small H hp (p1ng1_strip_zero (h := h) ha hx.1)
    have hN := p1ney_Np_hasDerivAt (dp := dp) (k1 := k1) (k2 := k2) (p := p)
      (w := (x.1 : ℂ) + x.2 * Complex.I + h) (by linarith) (by linarith)
    exact (p1ney_hasFDerivAt_re (F := F) (hN.comp_add_const _ _)).hasFDerivWithinAt
  have hdet : ∀ x ∈ S, (p1neyDer (p1neyNpD k1 k2 p ((x.1 : ℂ) + x.2 * Complex.I + h))).det ≠ 0 :=
    fun x hx => by
      obtain ⟨s2, s1⟩ := p1nc_lf_Np_small H hp (p1ng1_strip_zero (h := h) ha hx.1)
      exact p1ney_det_re_ne (p1ney_Np_deriv_ne s2 s1)
  have hinj : InjOn (p1neyRe F) S := by
    intro x hx y hy hxy
    have hFxy : F ((x.1 : ℂ) + x.2 * Complex.I) = F ((y.1 : ℂ) + y.2 * Complex.I) :=
      Complex.ext (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
    obtain ⟨k, hk⟩ := p1nc_lf_Np_inj' H hp (p1ng1_strip_zero (h := h) ha hx.1)
      (p1ng1_strip_zero (h := h) ha hy.1) ⟨0, by simpa using hFxy⟩
    have hre := congrArg Complex.re hk
    have him := congrArg Complex.im hk
    simp at hre him
    have hx2 := hx.2.2
    have hy2 := hy.2.2
    have hk1 : (-1 : ℤ) < k := by
      have : (-1 : ℝ) < k := by rw [mem_Ioc] at hx2 hy2; linarith
      exact_mod_cast this
    have hk2 : k < 1 := by
      have : (k : ℝ) < 1 := by rw [mem_Ioc] at hx2 hy2; linarith
      exact_mod_cast this
    have hk0 : k = 0 := by omega
    subst hk0
    simp at him
    exact Prod.ext hre him
  filter_upwards [p1ney_ae_comp hSm hψc hder hdet hinj hU, ae_snd_mem] with x hx hxs hxI
  exact hx ⟨hxI, mem_univ _, hxs⟩

end Strip

/-! ## 2. The node pair read in the chart -/

section Read

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
variable {L : LocalAddition E2 S2} {d : ℝ} {η : Section E2 twoSpheres} {ζ : twoSpheres.S → E2}

lemma p1ng1_half_num {s : ℝ} (hs : 1 ≤ s) (t : ℝ) {v : E2} (hv : ‖v‖ ≤ 1 / 4) :
    ‖φp (p1ng1Pt s t) + v‖ ≤ 1 / 2 :=
  (norm_add_le _ _).trans (by linarith [p1ng1_norm_phi_pt hs t])

/-- **The main side**: nodal value, neck function and background give the reading of `exp(η)`. -/
lemma p1ng1_read_X (hs0X : A.s0 (glNodeX A) = 1) (hL : P1NAffine L 1) (hN : P1NGluNeck 1 d η ζ)
    (hζ : ∀ z, ‖ζ z‖ ≤ 1 / 4) {s : ℝ} (hs : 1 ≤ s) (t : ℝ) :
    p1NPre L η (Sum.inl (p1ng1Pt s t)) ∈ (φp).source ∧
      ‖φp (p1NPre L η (Sum.inl (p1ng1Pt s t)))‖ ≤ 1 / 2 ∧
      ∀ k, neckConst (p1NAtlas A hA) (glNodeX A) k η +
        neckRep (p1NAtlas A hA) (glNodeX A) k η (s, t) + p1nf2Bg k (s, t) =
          crd k (φp (p1NPre L η (Sum.inl (p1ng1Pt s t)))) := by
  have hlt : ‖φp (p1ng1Pt s t)‖ < 1 := by linarith [p1ng1_norm_phi_pt hs t]
  obtain ⟨h1, h2⟩ := p1ng_pre_inl hL hN (p1ng1_pt_ne s t) hlt
  refine ⟨h1, by rw [h2]; exact p1ng1_half_num hs t (hζ _), fun k => ?_⟩
  rw [h2, hN.main _ (p1ng1_pt_ne s t) hlt, map_add, p1nez_rep_X hA hs0X η k hs t]
  change _ + (crd k (tangentCoordChange 𝓘(ℝ, E2) (p1ng1Pt s t) (pt 2 : S2) (p1ng1Pt s t)
    (η (Sum.inl (p1ng1Pt s t)))) - _) + crd k (φp (p1ng1Pt s t)) = _
  ring

/-- **The ghost side**: nodal value and neck function give the reading of `exp(η)`. -/
lemma p1ng1_read_Y (hs0Y : A.s0 (glNodeY A) = 1) (hL : P1NAffine L 1) (hN : P1NGluNeck 1 d η ζ)
    (hζ : ∀ z, ‖ζ z‖ ≤ 1 / 4) {s : ℝ} (hs : 1 ≤ s) (t : ℝ) :
    p1NPre L η (Sum.inr (p1ng1Pt s t)) ∈ (φp).source ∧
      ‖φp (p1NPre L η (Sum.inr (p1ng1Pt s t)))‖ ≤ 1 / 2 ∧
      ∀ k, neckConst (p1NAtlas A hA) (glNodeY A) k η +
        neckRep (p1NAtlas A hA) (glNodeY A) k η (s, t) =
          crd k (φp (p1NPre L η (Sum.inr (p1ng1Pt s t)))) := by
  obtain ⟨h1, h2⟩ := p1ng_pre_inr hL hN (p1ng1Pt s t)
  refine ⟨h1, by rw [h2]; linarith [hζ (Sum.inr (p1ng1Pt s t))], fun k => ?_⟩
  rw [h2, hN.ghost, p1nez_rep_Y hA hs0Y η k hs t]
  exact add_sub_cancel _ _

/-- The target change at a reading in the set where `G = φ g φ⁻¹`. -/
lemma p1ng1_Gm_at {g : S2 → S2} {Ge : E2 → E2} {O : Set E2}
    (hO : ∀ v ∈ O, Ge v = φp (g ((φp).symm v))) {q : S2} (h1 : q ∈ (φp).source) (h2 : φp q ∈ O)
    {c : Fin 2 → ℝ} (hc : ∀ j, c j = crd (p1nexCast j) (φp q)) (k : Fin 2) :
    p1nexG Ge c k = crd (p1nexCast k) (φp (g q)) := by
  have e : c = p1nexC (φp q) := funext hc
  rw [e, p1nexG_C, hO _ h2, (φp).left_inv h1]
  rfl

end Read

/-! ## 3. The solution over `a′ = 0` -/

section Vals

variable {g : S2 → S2} {Ge : E2 → E2} (hG : ContDiff ℝ ∞ (p1nexG Ge)) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ Dw : ℝ} (hW : P1ndtWt δ κ Dw)
variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}
variable {L : LocalAddition E2 S2} {d : ℝ}

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- The two sides of the node pair `NB x + b₀`. -/
lemma p1ng1_sides {η : Section E2 twoSpheres} {x : (blocks A δ h0 hmono) 0}
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η x)
    (b₀ : (p1ndtD2 δ h0 hmono) 0)
    (hB : ∀ (β : ℝ → ℝ) (R ϑ : ℝ) (j : Fin 2), ∀ᵐ y ∂cyl,
      p1ndtGl β δ h0 hmono R ϑ b₀ j y = p1nf2BgGl β R (p1nexCast j) y) (j : Fin 2) :
    (∀ᵐ y ∂cyl, p1ndtCv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j +
        H.val (p1ndtUv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j) y =
      neckConst (p1NAtlas A hA) (glNodeX A) (p1nexCast j) η +
        neckRep (p1NAtlas A hA) (glNodeX A) (p1nexCast j) η y +
          Real.smoothTransition y.1 * p1nf2Bg (p1nexCast j) y) ∧
    ∀ᵐ y ∂cyl, p1ndtCv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j +
        H.val (p1ndtVv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j) y =
      neckConst (p1NAtlas A hA) (glNodeX A) (p1nexCast j) η +
        neckRep (p1NAtlas A hA) (glNodeY A) (p1nexCast j) η (-y.1, -y.2) := by
  constructor
  · filter_upwards [p1nez_gl_add δ h0 hmono (β := fun _ => 1) 0 0 (p1nexNB δ h0 hmono 0 x) b₀ j,
      p1nez_gl_ae hA δ h0 hmono hr (β := fun _ => 1) 0 0 j, hB (fun _ => 1) 0 0 j]
      with y e1 e2 e3
    rw [e2, e3] at e1
    simp only [p1ndtGl, p1nezGl, p1nf2BgGl, one_mul, sub_self, zero_mul, add_zero] at e1
    exact e1
  · filter_upwards [p1nez_gl_add δ h0 hmono (β := fun _ => 0) 0 0 (p1nexNB δ h0 hmono 0 x) b₀ j,
      p1nez_gl_ae hA δ h0 hmono hr (β := fun _ => 0) 0 0 j, hB (fun _ => 0) 0 0 j, ae_snd_mem]
      with y e1 e2 e3 e4
    rw [e2, e3] at e1
    have hsh : Neck.shT 0 0 y = y := by
      simp only [Neck.shT, rot_of_mem e4, sub_zero]
    simp only [p1ndtGl, p1nezGl, p1nf2BgGl, one_mul, sub_zero, zero_mul, add_zero, zero_sub,
      hsh] at e1
    exact e1

variable (Hy : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W} (hp : p ∈ tr257_dom ε V)
  (ha : p.1 = 0) {η : Section E2 twoSpheres} {x : (blocks A δ h0 hmono) 0}
  (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η x)
  (hs0X : A.s0 (glNodeX A) = 1) (hs0Y : A.s0 (glNodeY A) = 1) (hL : P1NAffine L 1)
  {ζ : twoSpheres.S → E2} (hN : P1NGluNeck 1 d η ζ) (hm : IsMatchingSection twoSpheres η)
  (hζ : ∀ z, ‖ζ z‖ ≤ 1 / 4) {O : Set E2} (hO : ∀ v ∈ O, Ge v = φp (g ((φp).symm v)))
  {S : ℝ} (hS1 : 1 ≤ S) (b₀ : (p1ndtD2 δ h0 hmono) 0)
  (hB : ∀ (β : ℝ → ℝ) (R ϑ : ℝ) (j : Fin 2), ∀ᵐ y ∂cyl,
    p1ndtGl β δ h0 hmono R ϑ b₀ j y = p1nf2BgGl β R (p1nexCast j) y)
  (k : Fin 2) {ηo : (scPair δ h0 hmono) 0}
  (hS : tr257_Solves δ h0 hmono hβ hβ (h257_α h p.1) (b p)
    (tr257_cylMap fun z => p1ncLfNp k1 k2 dp p (z + h))
    (tr257_cylMap fun z => p1ncLfNm k1 k2 dm p (z - h))
    (p1nexQk δ h0 hmono k 0
      (p1ndtXi hG hβ δ h0 hmono hW (b p, p1nexNB δ h0 hmono 0 x + b₀))) ηo)

include Hy hp ha hS in
/-- The equations over `a′ = 0`, with the sidewise target change written out. -/
lemma p1ng1_zero_eqs {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ηo.2.1)
    (hv : qN δ h0 hmono 0 v = ηo.2.2) :
    (∀ᵐ y ∂cyl, 0 < y.1 → ηo.1 + (vl u) y = p1nexG Ge (fun j =>
      p1ndtCv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j +
        H.val (p1ndtUv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j)
          (tr257_cylMap (fun z => p1ncLfNp k1 k2 dp p (z + h)) y)) k) ∧
    ∀ᵐ y ∂cyl, y.1 < 0 → ηo.1 + (vl v) y = p1nexG Ge (fun j =>
      p1ndtCv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j +
        H.val (p1ndtVv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j) (y.1 - h, y.2)) k := by
  have hp' : p = (0, p.2) := Prod.ext ha rfl
  have hb0 : b p = 0 := by rw [hp']; exact Hy.b_zero _ hp.2
  have hα : h257_α h p.1 = 0 := by rw [ha, h257_α_zero]
  set ξ := p1nexNB δ h0 hmono 0 x + b₀ with hξ
  rw [hα, hb0, p1ndt_Xi_zero, p1nex_Qk_eq] at hS
  have hC : p1ndtCv δ h0 hmono 0 (p1ndtS hG δ h0 hmono ξ) k =
      p1nexG Ge (p1ndtCv δ h0 hmono 0 ξ) k := by
    have := congrFun (p1ndt_Xi_Cv hG hβ δ h0 hmono hW 0 ξ) k
    rwa [p1ndt_Xi_zero] at this
  unfold tr257_Solves at hS
  rw [dif_pos rfl] at hS
  obtain ⟨e1, e2⟩ := hS _ u _ v rfl hu rfl hv
  have q := (measurePreserving_shT h 0).quasiMeasurePreserving
  constructor
  · filter_upwards [e1, p1ng1_comp_zero Hy hp ha (p1ndt_val_SU hG δ h0 hmono ξ k)] with y f1 f2 hy
    refine (f1 hy).trans ?_
    change p1ndtCv δ h0 hmono 0 (p1ndtS hG δ h0 hmono ξ) k + _ = _
    rw [hC]
    refine (congrArg (fun r => p1nexG Ge (p1ndtCv δ h0 hmono 0 ξ) k + r) (f2 hy)).trans ?_
    exact add_sub_cancel _ _
  · filter_upwards [e2, q.ae (p1ndt_val_SV hG δ h0 hmono ξ k), ae_snd_mem] with y f1 f2 f3 hy
    have hfm : tr257_cylMap (fun z => p1ncLfNm k1 k2 dm p (z - h)) y = (y.1 - h, y.2) := by
      simp only [tr257_cylMap, p1ng1_Nm_zero Hy hp ha]
      refine Prod.ext (by simp) ?_
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, Complex.I_re]
      rw [show (0 : ℝ) + (y.2 * 1 + 0 * 0) - 0 = y.2 by ring]
      exact rot_of_mem f3
    have hsh : Neck.shT h 0 y = (y.1 - h, y.2) := by
      simp only [Neck.shT, rot_of_mem f3]
    rw [hsh] at f2
    refine (f1 hy).trans ?_
    rw [hfm]
    change p1ndtCv δ h0 hmono 0 (p1ndtS hG δ h0 hmono ξ) k + _ = _
    rw [hC]
    refine (congrArg (fun r => p1nexG Ge (p1ndtCv δ h0 hmono 0 ξ) k + r) f2).trans ?_
    exact add_sub_cancel _ _

include Hy hp ha hr hs0X hL hN hζ hO hS1 hB hS in
/-- **The main side of the solution over `a′ = 0`** is the reading of `g ∘ exp(η) ∘ D`. -/
theorem p1ng1_zero_vals_X
    (hOX : ∀ s, S ≤ s → ∀ t, φp (p1NPre L η (Sum.inl (p1ng1Pt s t))) ∈ O) {D : S2 → S2} (hDN : ∀ s, 1 ≤ s → ∀ t,
      D (p1ng1Pt (s + h) t) = p1ng1Pt (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).1
        (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).2)
    {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ηo.2.1)
    (hv : qN δ h0 hmono 0 v = ηo.2.2) :
    ∀ᵐ y ∂cyl, S ≤ y.1 → ηo.1 + (vl u) y =
      crd (p1nexCast k) (φp (g (p1NPre L η (Sum.inl (D (p1ng1Pt (y.1 + h) y.2)))))) := by
  obtain ⟨e1, -⟩ := p1ng1_zero_eqs hG hβ δ h0 hmono hW Hy hp ha b₀ k hS hu hv
  have hc := fun j => p1ng1_comp_zero Hy hp ha
    (U := fun y => p1ndtCv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j +
      H.val (p1ndtUv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j) y)
    (p1ng1_sides δ h0 hmono hA hr b₀ hB j).1
  filter_upwards [e1, ae_all_iff.2 hc] with y f1 f2 hy
  have hy0 : 0 < y.1 := by linarith
  set F : ℂ → ℂ := fun z => p1ncLfNp k1 k2 dp p (z + h) with hF
  have hreS : S ≤ (p1neyRe F y).1 := hy.trans (p1ng1_re_zero Hy hp ha hy0)
  have hre : 1 ≤ (p1neyRe F y).1 := hS1.trans hreS
  obtain ⟨r1, r2, r3⟩ := p1ng1_read_X hA hs0X hL hN hζ hre (p1neyRe F y).2
  rw [f1 hy0, hDN y.1 (hS1.trans hy) y.2]
  refine p1ng1_Gm_at hO r1 (hOX _ hreS _) (fun j => ?_) k
  refine (f2 j hy0).trans ?_
  rw [← r3 (p1nexCast j), p1ney_cylMap_eq]
  have hper := p1nez_bar_per (g := fun y => neckConst (p1NAtlas A hA) (glNodeX A) (p1nexCast j) η +
        neckRep (p1NAtlas A hA) (glNodeX A) (p1nexCast j) η y +
          Real.smoothTransition y.1 * p1nf2Bg (p1nexCast j) y) (fun s t => by
      have e1 := neckRep_add_one (p1NAtlas A hA) (glNodeX A) (p1nexCast j) η s t
      have e2 : p1nf2Bg (p1nexCast j) (s, t + 1) = p1nf2Bg (p1nexCast j) (s, t) := by
        simp only [p1nf2Bg, expPolar_add_one]
      simp only [e1, e2]) (p1neyRe F) y
  refine hper.trans ?_
  simp only [Real.smoothTransition.one_of_one_le hre, one_mul]

include Hy hp ha hr hs0Y hL hN hm hζ hO hS1 hB hS in
/-- **The ghost side of the solution over `a′ = 0`** is the reading of `g ∘ exp(η)`. -/
theorem p1ng1_zero_vals_Y
    (hOY : ∀ s, S ≤ s → ∀ t, φp (p1NPre L η (Sum.inr (p1ng1Pt s t))) ∈ O) {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ηo.2.1)
    (hv : qN δ h0 hmono 0 v = ηo.2.2) :
    ∀ᵐ y ∂cyl, y.1 ≤ -S → ηo.1 + (vl v) y =
      crd (p1nexCast k) (φp (g (p1NPre L η (Sum.inr (p1ng1Pt (h - y.1) (-y.2)))))) := by
  obtain ⟨-, e1⟩ := p1ng1_zero_eqs hG hβ δ h0 hmono hW Hy hp ha b₀ k hS hu hv
  have q := (measurePreserving_shT h 0).quasiMeasurePreserving
  have hc := fun j => q.ae (p1ng1_sides δ h0 hmono hA hr b₀ hB j).2
  filter_upwards [e1, ae_all_iff.2 hc, ae_snd_mem] with y f1 f2 f3 hy
  have hsh : Neck.shT h 0 y = (y.1 - h, y.2) := by
    simp only [Neck.shT, rot_of_mem f3]
  have hh := Hy.h_pos
  obtain ⟨r1, r2, r3⟩ := p1ng1_read_Y hA hs0Y hL hN hζ (s := h - y.1) (by linarith) (-y.2)
  rw [f1 (by linarith)]
  refine p1ng1_Gm_at hO r1 (hOY _ (by linarith) _) (fun j => ?_) k
  have f2' := f2 j
  rw [hsh] at f2'
  refine f2'.trans ?_
  rw [← r3 (p1nexCast j), p1nez_const_Y hA hm, neg_sub]

end Vals

/-! ## 4. The new point over `a′ = 0` -/

section Point

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)

lemma p1ng1_val_X (hs0 : A.s0 (glNodeX A) = 1) (η : Section E2 twoSpheres) (k : Fin p1mcN)
    (y : ℝ × ℝ) :
    Real.smoothTransition y.1 * neckConst (p1NAtlas A hA) (glNodeX A) k η +
      neckRep (p1NAtlas A hA) (glNodeX A) k η y =
    Real.smoothTransition y.1 * crd k (tangentCoordChange 𝓘(ℝ, E2) (p1ng1Pt y.1 y.2)
      (pt 2 : S2) (p1ng1Pt y.1 y.2) (η (Sum.inl (p1ng1Pt y.1 y.2)))) := by
  have hpol : twoSpheres.polar ((p1NAtlas A hA).hol (glNodeX A))
      (y.1 + (p1NAtlas A hA).s0 (glNodeX A), y.2) = (Sum.inl (p1ng1Pt y.1 y.2) : S22) := by
    change twoSpheres.polar (A.hol (glNodeX A)) (y.1 + A.s0 (glNodeX A), y.2) = _
    rw [p1nez_hol_X hA, hs0]
    exact p1nn_polar_inl _
  have hnode : (p1NAtlas A hA).node (glNodeX A) = Sum.inl (pt 2) := p1nez_node_X
  simp only [neckRep]
  rw [hpol, hnode]
  change _ + Real.smoothTransition y.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (p1ng1Pt y.1 y.2)
      (pt 2 : S2) (p1ng1Pt y.1 y.2) (η (Sum.inl (p1ng1Pt y.1 y.2)))) - _) = _
  ring

lemma p1ng1_val_Y (hs0 : A.s0 (glNodeY A) = 1) (η : Section E2 twoSpheres) (k : Fin p1mcN)
    (y : ℝ × ℝ) :
    Real.smoothTransition y.1 * neckConst (p1NAtlas A hA) (glNodeY A) k η +
      neckRep (p1NAtlas A hA) (glNodeY A) k η y =
    Real.smoothTransition y.1 * crd k (η (Sum.inr (p1ng1Pt y.1 y.2))) := by
  have hpol : twoSpheres.polar ((p1NAtlas A hA).hol (glNodeY A))
      (y.1 + (p1NAtlas A hA).s0 (glNodeY A), y.2) = (Sum.inr (p1ng1Pt y.1 y.2) : S22) := by
    change twoSpheres.polar (A.hol (glNodeY A)) (y.1 + A.s0 (glNodeY A), y.2) = _
    rw [p1nez_hol_Y hA, hs0]
    change holChartInr.symm _ = _
    exact nodeSec_holChartInr_symm _
  have hnode : (p1NAtlas A hA).node (glNodeY A) = Sum.inr (pt 2) := p1nez_node_Y
  simp only [neckRep]
  rw [hpol, hnode]
  change _ + Real.smoothTransition y.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
    (pt 2 : S2) (pt 2 : S2) (η (Sum.inr (p1ng1Pt y.1 y.2)))) - _) = _
  rw [tangentCoordChange_self (mem_extChartAt_source _)]
  ring

/-- Replacing by the cut-off: the value is that of the new function when the two agree below the
cut and the replacement is the new function above `σ`. -/
lemma p1ng1_cut_val {σ s a b n w : ℝ} (hab : s < σ + 1 → a = b) (hn : σ < s → n - w = b) :
    a + reinsCut σ s * (n - (a + w)) = b := by
  rcases le_or_gt s σ with h1 | h1
  · rw [reinsCut_zero h1, zero_mul, add_zero, hab (by linarith)]
  · have hn' := hn h1
    rcases lt_or_ge s (σ + 1) with h2 | h2
    · rw [hab h2, show n - (b + w) = 0 by linarith, mul_zero, add_zero]
    · rw [reinsCut_one h2]; linarith

lemma p1ng1_cut_val₀ {σ s a b n : ℝ} (hab : s < σ + 1 → a = b) (hn : σ < s → n = b) :
    a + reinsCut σ s * (n - a) = b := by
  have := p1ng1_cut_val (n := n) (w := 0) hab fun h => by rw [hn h, sub_zero]
  rwa [add_zero] at this

/-- `exp` at a point is injective. -/
lemma p1ng1_ex_inj (q : S2) {v w : E2} (h : p1NLoc.ex ⟨q, v⟩ = p1NLoc.ex ⟨q, w⟩) : v = w := by
  have := (p1NLoc_embedding q).injective (a₁ := ⟨v, mem_univ _⟩) (a₂ := ⟨w, mem_univ _⟩) h
  exact congrArg Subtype.val this

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **A point of `E_{u₀}` is determined by the values of its section off the node.** -/
theorem p1ng1_eq_of_eta {x x' : EU 0}
    (h : ∀ y : S2, y ≠ pt 2 → ηe x (Sum.inl y) = ηe x' (Sum.inl y) ∧
      ηe x (Sum.inr y) = ηe x' (Sum.inr y)) : x = x' := by
  have hc := p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD x).1
  have hc' := p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD x').1
  have hdense : Dense ({pt 2}ᶜ : Set S2) := by
    haveI : Nontrivial S2 := ⟨⟨pt 0, pt 2, by simpa using pt_injective.ne (by decide)⟩⟩
    exact dense_compl_singleton _
  have e1 := Continuous.ext_on hdense (hc.comp continuous_inl) (hc'.comp continuous_inl)
    fun y hy => congrArg (fun v : E2 => p1NLoc.ex ⟨p1NFold (Sum.inl y), v⟩) (h y hy).1
  have e2 := Continuous.ext_on hdense (hc.comp continuous_inr) (hc'.comp continuous_inr)
    fun y hy => congrArg (fun v : E2 => p1NLoc.ex ⟨p1NFold (Sum.inr y), v⟩) (h y hy).2
  have e : ηe x = ηe x' := by
    funext y
    rcases y with y | y
    · exact p1ng1_ex_inj _ (congrFun e1 y)
    · exact p1ng1_ex_inj _ (congrFun e2 y)
  have e0 : ηe (x + (-1 : ℝ) • x') = 0 := by
    rw [p1NEta_add, p1NEta_smul, e, neg_one_smul, add_neg_cancel]
  have := (p1NEta_eq_zero_iff hA δ h0 hmono hD _).1 e0
  rwa [neg_one_smul, add_neg_eq_zero] at this

variable {g : S2 → S2} {Ge : E2 → E2} (hG : ContDiff ℝ ∞ (p1nexG Ge)) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {κ Dw : ℝ} (hW : P1ndtWt δ κ Dw) (hGC : GlueCharts A) (hσD : P1NSigDisc A)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ} {d d' : ℝ}

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The new point over `a′ = 0`.**  Let `exp(η(x′)) = g ∘ exp(η(x)) ∘ (D ⊔ id)` with `D` the
inverse neck map on the neck, let the section of `T` be `η(x′)` below the height of `y(σ + 1, 0)`,
and let `n_k` solve the equations of Theorem 2.57 at `p = (0, v)`.  Then `p1ng1Pre σ h bg T n = x′`. -/
theorem p1ng1_pre_zero (Hy : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 = 0)
    (hs0X : A.s0 (glNodeX A) = 1) (hs0Y : A.s0 (glNodeY A) = 1)
    {b₀ : (p1ndtD2 δ h0 hmono) 0}
    (hB : ∀ (β : ℝ → ℝ) (R ϑ : ℝ) (j : Fin 2), ∀ᵐ y ∂cyl,
      p1ndtGl β δ h0 hmono R ϑ b₀ j y = p1nf2BgGl β R (p1nexCast j) y)
    (hb₀ : ∀ j : Fin 2, (p1nexQk δ h0 hmono j 0 b₀).1 = 0 ∧
      (p1nexQk δ h0 hmono j 0 b₀).2.2 = 0 ∧ ∃ wb : H (3 + 0) (hdm 0),
        qP δ h0 hmono 0 wb = (p1nexQk δ h0 hmono j 0 b₀).2.1 ∧
          ∀ᵐ y ∂cyl, 1 < y.1 → (vl wb) y = p1nf2Bg (p1nexCast j) y)
    {x x' T : EU 0} {n : Fin p1mcN → (scPair δ h0 hmono) 0}
    (hS : ∀ k : Fin 2, tr257_Solves δ h0 hmono hβ hβ (h257_α h p.1) (b p)
      (tr257_cylMap fun z => p1ncLfNp k1 k2 dp p (z + h))
      (tr257_cylMap fun z => p1ncLfNm k1 k2 dm p (z - h))
      (p1nexQk δ h0 hmono k 0
        (p1ndtXi hG hβ δ h0 hmono hW (b p, p1nexNB δ h0 hmono 0 x.1 + b₀))) (n (p1nexCast k)))
    {O : Set E2} (hO : ∀ v ∈ O, Ge v = φp (g ((φp).symm v))) {S σ : ℝ} (hS1 : 1 ≤ S)
    (hOX : ∀ s, S ≤ s → ∀ t, φp (p1NPre p1NLoc (ηe x) (Sum.inl (p1ng1Pt s t))) ∈ O)
    (hOY : ∀ s, S ≤ s → ∀ t, φp (p1NPre p1NLoc (ηe x) (Sum.inr (p1ng1Pt s t))) ∈ O)
    (hσs : saSig hGC ≤ σ) (hσh : h + S ≤ σ)
    {ζ ζ' : twoSpheres.S → E2} (hN : P1NGluNeck 1 d (ηe x) ζ) (hζ : ∀ z, ‖ζ z‖ ≤ 1 / 4)
    (hN' : P1NGluNeck 1 d' (ηe x') ζ') (hζ' : ∀ z, ‖ζ' z‖ ≤ 1 / 4)
    {D : S2 → S2} (hDN : ∀ s, 1 ≤ s → ∀ t,
      D (p1ng1Pt (s + h) t) = p1ng1Pt (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).1
        (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).2)
    (hT : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) →
      ηe T (Sum.inl y) = ηe x' (Sum.inl y) ∧ ηe T (Sum.inr y) = ηe x' (Sum.inr y))
    (hrel : ∀ y, p1NPre p1NLoc (ηe x') (Sum.inl y) = g (p1NPre p1NLoc (ηe x) (Sum.inl (D y))))
    (hrelg : ∀ y, p1NPre p1NLoc (ηe x') (Sum.inr y) = g (p1NPre p1NLoc (ηe x) (Sum.inr y))) :
    p1ng1Pre hA δ h0 hmono hD hGC hσD hσs Hy.h_pos.le (p1ng1Bg δ h0 hmono b₀) T n = x' := by
  have hh := Hy.h_pos
  have hσh' : h + 1 ≤ σ := by linarith
  have hL := p1NLoc_affine
  have hxs := p1NEta_spec hA δ h0 hmono hD x
  have hxs' := p1NEta_spec hA δ h0 hmono hD x'
  set xp := p1ng1Pre hA δ h0 hmono hD hGC hσD hσs hh.le (p1ng1Bg δ h0 hmono b₀) T n with hxp
  have hxsp := p1NEta_spec hA δ h0 hmono hD xp
  have hlow : ∀ s, s < σ + 1 → ∀ t, p1nsHt (p1ng1Pt s t) < p1nsHt (p1ng1Pt (σ + 1) 0) :=
    fun s hs t => (p1ng1_ht_pt_lt _ _).2 hs
  -- the neck values of the two sections
  have hvX : ∀ k : Fin p1mcN, ∀ᵐ y ∂cyl,
      Real.smoothTransition y.1 * neckConst (p1NAtlas A hA) (glNodeX A) k (ηe xp) +
          neckRep (p1NAtlas A hA) (glNodeX A) k (ηe xp) y =
        Real.smoothTransition y.1 * neckConst (p1NAtlas A hA) (glNodeX A) k (ηe x') +
          neckRep (p1NAtlas A hA) (glNodeX A) k (ηe x') y := fun k => by
    obtain ⟨j, rfl⟩ := p1nexCast.surjective k
    obtain ⟨u, hu⟩ : ∃ u : H (3 + 0) (hdm 0), qP δ h0 hmono 0 u = (n (p1nexCast j)).2.1 :=
      Submodule.mkQ_surjective _ _
    obtain ⟨v, hv⟩ : ∃ v : H (3 + 0) (hdm 0), qN δ h0 hmono 0 v = (n (p1nexCast j)).2.2 :=
      Submodule.mkQ_surjective _ _
    obtain ⟨hb1, hb2, wb, hw1, hw2⟩ := hb₀ j
    have ej : p1ng1Bg δ h0 hmono b₀ (p1nexCast j) = p1nexQk δ h0 hmono j 0 b₀ := by
      rw [p1ng1Bg, Equiv.symm_apply_apply]
    obtain ⟨e1, e2⟩ := p1ng1_pre_X hA hD hGC hσD hσs hh.le hσh' (p1ng1Bg δ h0 hmono b₀) T n
      (p1nexCast j) hu (by rw [ej]; exact hb1) (wb := wb) (by rw [ej]; exact hw1)
    have e3 := p1ng1_zero_vals_X hG hβ δ h0 hmono hW hA Hy hp ha hxs.2.2.1 hs0X hL hN hζ hO hS1 b₀
      hB j (hS j) hOX hDN hu hv
    have hq := (measurePreserving_shT h 0).quasiMeasurePreserving
    filter_upwards [e2, hq.ae e3, hw2, ae_snd_mem] with y f1 f2 f3 f4
    have hsh : Neck.shT h 0 y = (y.1 - h, y.2) := by
      simp only [Neck.shT, rot_of_mem f4]
    rw [hsh] at f2
    rw [hxp, e1, f1]
    have hT' : y.1 < σ + 1 → Real.smoothTransition y.1 *
          neckConst (p1NAtlas A hA) (glNodeX A) (p1nexCast j) (ηe T) +
          neckRep (p1NAtlas A hA) (glNodeX A) (p1nexCast j) (ηe T) y =
        Real.smoothTransition y.1 * neckConst (p1NAtlas A hA) (glNodeX A) (p1nexCast j) (ηe x') +
          neckRep (p1NAtlas A hA) (glNodeX A) (p1nexCast j) (ηe x') y := fun h1 => by
      rw [p1ng1_val_X hA hs0X, p1ng1_val_X hA hs0X, (hT _ (hlow _ h1 _)).1]
    rcases le_or_gt y.1 σ with h1 | h1
    · rw [reinsCut_zero h1, zero_mul, add_zero]
      exact hT' (by linarith)
    · have hy1 : 1 ≤ y.1 := by linarith
      rw [Real.smoothTransition.one_of_one_le hy1, one_mul, one_mul] at hT' ⊢
      refine p1ng1_cut_val hT' fun _ => ?_
      have f2' := f2 (by simp only; linarith)
      simp only [sub_add_cancel] at f2'
      rw [f2', f3 (by linarith), ← hrel,
        ← (p1ng1_read_X hA hs0X hL hN' hζ' hy1 y.2).2.2 (p1nexCast j), add_sub_cancel_right]
  have hvY : ∀ k : Fin p1mcN, ∀ᵐ y ∂cyl,
      Real.smoothTransition y.1 * neckConst (p1NAtlas A hA) (glNodeY A) k (ηe xp) +
          neckRep (p1NAtlas A hA) (glNodeY A) k (ηe xp) y =
        Real.smoothTransition y.1 * neckConst (p1NAtlas A hA) (glNodeY A) k (ηe x') +
          neckRep (p1NAtlas A hA) (glNodeY A) k (ηe x') y := fun k => by
    obtain ⟨j, rfl⟩ := p1nexCast.surjective k
    obtain ⟨u, hu⟩ : ∃ u : H (3 + 0) (hdm 0), qP δ h0 hmono 0 u = (n (p1nexCast j)).2.1 :=
      Submodule.mkQ_surjective _ _
    obtain ⟨v, hv⟩ : ∃ v : H (3 + 0) (hdm 0), qN δ h0 hmono 0 v = (n (p1nexCast j)).2.2 :=
      Submodule.mkQ_surjective _ _
    obtain ⟨hb1, hb2, -⟩ := hb₀ j
    have ej : p1ng1Bg δ h0 hmono b₀ (p1nexCast j) = p1nexQk δ h0 hmono j 0 b₀ := by
      rw [p1ng1Bg, Equiv.symm_apply_apply]
    obtain ⟨e1, e2⟩ := p1ng1_pre_Y hA hD hGC hσD hσs hh.le hσh' (p1ng1Bg δ h0 hmono b₀) T n
      (p1nexCast j) hv (by rw [ej]; exact hb1) (by rw [ej]; exact hb2)
    have e3 := p1ng1_zero_vals_Y hG hβ δ h0 hmono hW hA Hy hp ha hxs.2.2.1 hs0Y hL hN hxs.2.1 hζ
      hO hS1 b₀ hB j (hS j) hOY hu hv
    have hq := (measurePreserving_rfT h 0).quasiMeasurePreserving
    filter_upwards [e2, hq.ae e3] with y f1 f2
    rw [hxp, e1, f1]
    have hT' : y.1 < σ + 1 → Real.smoothTransition y.1 *
          neckConst (p1NAtlas A hA) (glNodeY A) (p1nexCast j) (ηe T) +
          neckRep (p1NAtlas A hA) (glNodeY A) (p1nexCast j) (ηe T) y =
        Real.smoothTransition y.1 * neckConst (p1NAtlas A hA) (glNodeY A) (p1nexCast j) (ηe x') +
          neckRep (p1NAtlas A hA) (glNodeY A) (p1nexCast j) (ηe x') y := fun h1 => by
      rw [p1ng1_val_Y hA hs0Y, p1ng1_val_Y hA hs0Y, (hT _ (hlow _ h1 _)).2]
    rcases le_or_gt y.1 σ with h1 | h1
    · rw [reinsCut_zero h1, zero_mul, add_zero]
      exact hT' (by linarith)
    · have hy1 : 1 ≤ y.1 := by linarith
      rw [Real.smoothTransition.one_of_one_le hy1, one_mul, one_mul] at hT' ⊢
      have hr1 : (rfT h 0 y).1 = h - y.1 := rfl
      have f2' := f2 (by rw [hr1]; linarith)
      obtain ⟨m, hm⟩ := rot_int y.2 0
      have hr2 : -(rfT h 0 y).2 = y.2 + (-m : ℤ) := by
        change -(rot y.2 0) = _
        rw [hm]; push_cast; ring
      have hpt : p1ng1Pt (h - (rfT h 0 y).1) (-(rfT h 0 y).2) = p1ng1Pt y.1 y.2 := by
        rw [hr1, hr2, p1ng1Pt, p1ng1Pt, expPolar_add_int, sub_sub_cancel]
      rw [hpt, ← hrelg, ← (p1ng1_read_Y hA hs0Y hL hN' hζ' hy1 y.2).2.2 (p1nexCast j)] at f2'
      exact p1ng1_cut_val₀ hT' fun _ => f2'
  -- the points of the two spheres
  have hlowp : ∀ y : S2, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) →
      ∀ {z : twoSpheres.S}, (z = Sum.inl y ∨ z = Sum.inr y) →
        (∃ i, z ∈ discSet (A.center i) (A.ε i)) → ηe xp z = ηe T z := fun y _ z _ ⟨i, hi⟩ =>
    p1ng1_pre_disc hA δ h0 hmono hD hGC hσD hσs hh.le (p1ng1Bg δ h0 hmono b₀) T n i hi
  have hneck : ∀ s, 1 ≤ s → ∀ t, ηe xp (Sum.inl (p1ng1Pt s t)) = ηe x' (Sum.inl (p1ng1Pt s t)) ∧
      ηe xp (Sum.inr (p1ng1Pt s t)) = ηe x' (Sum.inr (p1ng1Pt s t)) := fun s hs t =>
    ⟨p1ng1_neck_ext_X hA hs0X hxs'.1 hxsp.1 (b := s + 1)
        (fun k => (hvX k).mono fun y hy _ => hy) hs (by linarith) t,
      p1ng1_neck_ext_Y hA hs0Y hxs'.1 hxsp.1 (b := s + 1)
        (fun k => (hvY k).mono fun y hy _ => hy) hs (by linarith) t⟩
  refine p1ng1_eq_of_eta hA hD fun y hy => ?_
  by_cases hyl : p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0)
  · constructor
    · rcases p1ng1_low_cases hA hGC hs0X hs0Y hyl (Or.inl rfl) with hi | ⟨s, t, hs, -, e | e⟩
      · rw [hlowp y hyl (Or.inl rfl) hi, (hT y hyl).1]
      · rw [e]; exact (hneck s hs t).1
      · exact absurd e Sum.inl_ne_inr
    · rcases p1ng1_low_cases hA hGC hs0X hs0Y hyl (Or.inr rfl) with hi | ⟨s, t, hs, -, e | e⟩
      · rw [hlowp y hyl (Or.inr rfl) hi, (hT y hyl).2]
      · exact absurd e Sum.inr_ne_inl
      · rw [e]; exact (hneck s hs t).2
  · have h2 : y ≠ -pt 2 := fun e => hyl (e ▸ p1ng1_ht_neg_lt _)
    have hne : nodeU_chart y ≠ 0 := fun e =>
      hy (by rw [← nodeSa_chi_symm_chi h2, e, nodeSa_chi_symm_zero])
    obtain ⟨q, hq, -⟩ := exists_expPolar_eq hne
    have e : y = p1ng1Pt (q.1 - 1) q.2 := by
      rw [p1ng1Pt, sub_add_cancel]
      exact (nodeSa_chi_symm_chi h2).symm.trans (by rw [← hq])
    have hs : 1 ≤ q.1 - 1 := by
      by_contra hlt
      refine hyl ?_
      rw [e]
      exact hlow _ (by linarith) _
    rw [e]
    exact hneck _ hs _

end Point

end GWMemoir
