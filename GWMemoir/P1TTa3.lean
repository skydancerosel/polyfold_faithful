import GWMemoir.P1TTa2

/-!
# The new section over `a = 0`, with a dilation of the ghost sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 and
Lemmas 3.14–3.17 (transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal maps).

At `p = (0, v)` the equations of Theorem 2.57 read `η^± = ξ^± ∘ φ^±`, and for neck data with
`p1ttHyp` the ghost-side neck map is the translation by `d₋(p)`, that is, the dilation
`C : y(s, t) ↦ y(s − Re d₋, t − Im d₋)` of the ghost sphere.  This is `GWMemoir.P1NN102` with `C`
in place of the identity.

* `p1tt_cylMap_Nm`: the ghost-side neck map over `a′ = 0` in cylinder coordinates;
* `p1tt_zero_vals_X`, `p1tt_zero_vals_Y`: the solution over `a′ = 0` is the reading of
  `g ∘ exp(η) ∘ (D ⊔ C)` on the two half cylinders;
* **`p1tt_pre_zero`**: if `exp(η(x′)) = g ∘ exp(η(x)) ∘ (D ⊔ C)` and the far part `T` is `η(x′)`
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

/-- The shifted neck map moves the half cylinder `s > 0` to the right. -/
lemma p1tt_re_zero (H : p1ttHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 = 0) {y : ℝ × ℝ} (hy : 0 < y.1) :
    y.1 ≤ (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) y).1 := by
  obtain ⟨b', k1', k2', dp', dm', H', -, e1, e2, e3, -⟩ := H.conv hp
  rw [← p1tt_Np_congr e1 e2 e3]
  exact p1ng1_re_zero H' hp ha hy

/-- **Composition with the shifted neck map over `a′ = 0`**, on `s > 0`. -/
theorem p1tt_comp_zero (H : p1ttHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 = 0) {U Ψ : ℝ × ℝ → ℝ} (hU : U =ᵐ[cyl] Ψ) :
    ∀ᵐ x ∂cyl, 0 < x.1 →
      U (tr257_cylMap (fun z => p1ncLfNp k1 k2 dp p (z + h)) x) =
        Ψ (tr257_cylMap (fun z => p1ncLfNp k1 k2 dp p (z + h)) x) := by
  obtain ⟨b', k1', k2', dp', dm', H', -, e1, e2, e3, -⟩ := H.conv hp
  rw [← p1tt_Np_congr e1 e2 e3]
  exact p1ng1_comp_zero H' hp ha hU

/-- **The ghost-side neck map over `a′ = 0`** in cylinder coordinates. -/
lemma p1tt_cylMap_Nm (H : p1ttHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 = 0) (y : ℝ × ℝ) :
    tr257_cylMap (fun z => p1ncLfNm k1 k2 dm p (z - h)) y =
      Neck.shT (h - (dm p).re) (-(dm p).im) y := by
  simp only [tr257_cylMap, p1tt_Nm_zero H hp ha]
  refine Prod.ext ?_ ?_
  · change _ = y.1 - (h - (dm p).re)
    simp
    ring
  · change rot 0 _ = rot (-(dm p).im) y.2
    have e : ((y.1 : ℂ) + y.2 * Complex.I - h + dm p).im = y.2 + (dm p).im := by simp
    rw [e]
    simp only [rot, AddCircle.coe_zero, sub_zero, AddCircle.coe_neg, sub_neg_eq_add,
      AddCircle.coe_add]

end Strip

/-! ## 2. The solution over `a′ = 0` -/

section Vals

variable {g : S2 → S2} {Ge : E2 → E2} (hG : ContDiff ℝ ∞ (p1nexG Ge)) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {κ Dw : ℝ} (hW : P1ndtWt δ κ Dw)
variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}
variable {L : LocalAddition E2 S2} {d : ℝ}

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

variable (Hy : p1ttHyp ε V h b k1 k2 dp dm M) {p : ℂ × W} (hp : p ∈ tr257_dom ε V)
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
lemma p1tt_zero_eqs {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ηo.2.1)
    (hv : qN δ h0 hmono 0 v = ηo.2.2) :
    (∀ᵐ y ∂cyl, 0 < y.1 → ηo.1 + (vl u) y = p1nexG Ge (fun j =>
      p1ndtCv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j +
        H.val (p1ndtUv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j)
          (tr257_cylMap (fun z => p1ncLfNp k1 k2 dp p (z + h)) y)) k) ∧
    ∀ᵐ y ∂cyl, y.1 < 0 → ηo.1 + (vl v) y = p1nexG Ge (fun j =>
      p1ndtCv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j +
        H.val (p1ndtVv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j)
          (Neck.shT (h - (dm p).re) (-(dm p).im) y)) k := by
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
  have q := (measurePreserving_shT (h - (dm p).re) (-(dm p).im)).quasiMeasurePreserving
  constructor
  · filter_upwards [e1, p1tt_comp_zero Hy hp ha (p1ndt_val_SU hG δ h0 hmono ξ k)] with y f1 f2 hy
    refine (f1 hy).trans ?_
    change p1ndtCv δ h0 hmono 0 (p1ndtS hG δ h0 hmono ξ) k + _ = _
    rw [hC]
    refine (congrArg (fun r => p1nexG Ge (p1ndtCv δ h0 hmono 0 ξ) k + r) (f2 hy)).trans ?_
    exact add_sub_cancel _ _
  · filter_upwards [e2, q.ae (p1ndt_val_SV hG δ h0 hmono ξ k)] with y f1 f2 hy
    refine (f1 hy).trans ?_
    rw [p1tt_cylMap_Nm Hy hp ha]
    change p1ndtCv δ h0 hmono 0 (p1ndtS hG δ h0 hmono ξ) k + _ = _
    rw [hC]
    refine (congrArg (fun r => p1nexG Ge (p1ndtCv δ h0 hmono 0 ξ) k + r) f2).trans ?_
    exact add_sub_cancel _ _

include Hy hp ha hr hs0X hL hN hζ hO hS1 hB hS in
/-- **The main side of the solution over `a′ = 0`** is the reading of `g ∘ exp(η) ∘ D`. -/
theorem p1tt_zero_vals_X
    (hOX : ∀ s, S ≤ s → ∀ t, φp (p1NPre L η (Sum.inl (p1ng1Pt s t))) ∈ O) {D : S2 → S2} (hDN : ∀ s, 1 ≤ s → ∀ t,
      D (p1ng1Pt (s + h) t) = p1ng1Pt (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).1
        (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).2)
    {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ηo.2.1)
    (hv : qN δ h0 hmono 0 v = ηo.2.2) :
    ∀ᵐ y ∂cyl, S ≤ y.1 → ηo.1 + (vl u) y =
      crd (p1nexCast k) (φp (g (p1NPre L η (Sum.inl (D (p1ng1Pt (y.1 + h) y.2)))))) := by
  obtain ⟨e1, -⟩ := p1tt_zero_eqs hG hβ δ h0 hmono hW Hy hp ha b₀ k hS hu hv
  have hc := fun j => p1tt_comp_zero Hy hp ha
    (U := fun y => p1ndtCv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j +
      H.val (p1ndtUv δ h0 hmono 0 (p1nexNB δ h0 hmono 0 x + b₀) j) y)
    (p1ng1_sides δ h0 hmono hA hr b₀ hB j).1
  filter_upwards [e1, ae_all_iff.2 hc] with y f1 f2 hy
  have hy0 : 0 < y.1 := by linarith
  set F : ℂ → ℂ := fun z => p1ncLfNp k1 k2 dp p (z + h) with hF
  have hreS : S ≤ (p1neyRe F y).1 := hy.trans (p1tt_re_zero Hy hp ha hy0)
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
/-- **The ghost side of the solution over `a′ = 0`** is the reading of `g ∘ exp(η) ∘ C`, `C` the
dilation `y(s, t) ↦ y(s − Re d₋, t − Im d₋)`. -/
theorem p1tt_zero_vals_Y
    (hOY : ∀ s, S ≤ s → ∀ t, φp (p1NPre L η (Sum.inr (p1ng1Pt s t))) ∈ O)
    {C : S2 → S2} (hC : ∀ s t, C (p1ng1Pt s t) = p1ng1Pt (s - (dm p).re) (t - (dm p).im))
    {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ηo.2.1)
    (hv : qN δ h0 hmono 0 v = ηo.2.2) :
    ∀ᵐ y ∂cyl, y.1 ≤ -S → ηo.1 + (vl v) y =
      crd (p1nexCast k) (φp (g (p1NPre L η (Sum.inr (C (p1ng1Pt (h - y.1) (-y.2))))))) := by
  obtain ⟨-, e1⟩ := p1tt_zero_eqs hG hβ δ h0 hmono hW Hy hp ha b₀ k hS hu hv
  have q := (measurePreserving_shT (h - (dm p).re) (-(dm p).im)).quasiMeasurePreserving
  have hc := fun j => q.ae (p1ng1_sides δ h0 hmono hA hr b₀ hB j).2
  have hdm' := p1nc_lf_re_le (Hy.dm_le p hp)
  rw [abs_le] at hdm'
  have hbig := Hy.big
  have hM := Hy.M_nonneg
  filter_upwards [e1, ae_all_iff.2 hc] with y f1 f2 hy
  have hsh1 : (Neck.shT (h - (dm p).re) (-(dm p).im) y).1 = y.1 - (h - (dm p).re) := rfl
  obtain ⟨m, hm'⟩ := rot_int (-(dm p).im) y.2
  have hsh2 : (Neck.shT (h - (dm p).re) (-(dm p).im) y).2 = y.2 - -(dm p).im + m := hm'
  have hh := Hy.h_pos
  set z := Neck.shT (h - (dm p).re) (-(dm p).im) y with hz
  have hs1 : S ≤ -z.1 := by rw [hsh1]; linarith
  obtain ⟨r1, r2, r3⟩ := p1ng1_read_Y hA hs0Y hL hN hζ (s := -z.1) (hS1.trans hs1) (-z.2)
  have hpt : C (p1ng1Pt (h - y.1) (-y.2)) = p1ng1Pt (-z.1) (-z.2) := by
    rw [hC, hsh1, hsh2, p1ng1Pt, p1ng1Pt,
      show -(y.2 - -(dm p).im + m) = (-y.2 - (dm p).im) + ((-m : ℤ) : ℝ) by push_cast; ring,
      expPolar_add_int]
    congr 3
    ring
  rw [f1 (by linarith), hpt]
  refine p1ng1_Gm_at hO r1 (hOY _ hs1 _) (fun j => ?_) k
  refine (f2 j).trans ?_
  rw [← r3 (p1nexCast j), p1nez_const_Y hA hm]

end Vals

/-! ## 3. The new point over `a′ = 0` -/

section Point

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

variable {g : S2 → S2} {Ge : E2 → E2} (hG : ContDiff ℝ ∞ (p1nexG Ge)) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {κ Dw : ℝ} (hW : P1ndtWt δ κ Dw) (hGC : GlueCharts A) (hσD : P1NSigDisc A)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ} {d d' : ℝ}

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The new point over `a′ = 0`.**  Let `exp(η(x′)) = g ∘ exp(η(x)) ∘ (D ⊔ C)` with `D` the
inverse neck map on the neck and `C` the dilation of the ghost sphere, let the section of `T` be
`η(x′)` below the height of `y(σ + 1, 0)`, and let `n_k` solve the equations of Theorem 2.57 at
`p = (0, v)`.  Then `p1ng1Pre σ h bg T n = x′`. -/
theorem p1tt_pre_zero (Hy : p1ttHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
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
    {C : S2 → S2} (hC : ∀ s t, C (p1ng1Pt s t) = p1ng1Pt (s - (dm p).re) (t - (dm p).im))
    (hrelg : ∀ y, p1NPre p1NLoc (ηe x') (Sum.inr y) = g (p1NPre p1NLoc (ηe x) (Sum.inr (C y)))) :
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
    have e3 := p1tt_zero_vals_X hG hβ δ h0 hmono hW hA Hy hp ha hxs.2.2.1 hs0X hL hN hζ hO hS1 b₀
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
    have e3 := p1tt_zero_vals_Y hG hβ δ h0 hmono hW hA Hy hp ha hxs.2.2.1 hs0Y hL hN hxs.2.1 hζ
      hO hS1 b₀ hB j (hS j) hOY hC hu hv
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
