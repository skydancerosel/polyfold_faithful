import SFT.Orbit.CauchyRiemannLocal
import SFT.Orbit.CutoffGlue

/-!
# The Cauchy–Riemann operator of the glued map

Fish–Hofer, Notes II, 3.8, Lemma 3.3 and formula (3.55); blueprint 15.4 (1), (2), (3), without the glued space.

Let `0 < |a| < 1/4`, `R = φ(|a|)`, `a = |a| e^{-2πiϑ}`, `Z_a = [0,R] × S¹`, with the coordinates `(s, t)` and `s' = s - R`,
`t' = t - ϑ`.  For `h = (h^x, h^y)`, `h^x` on `ℝ⁺ × S¹` and `h^y` on `ℝ⁻ × S¹`,

  `⊕_a(h)(s, t) = β(s - R/2) h^x(s, t) + (1 - β(s - R/2)) h^y(s', t')`   on `Z_a`.

* `glueZ`: `⊕_a`, and with the order `ℓ = 2` of the spaces the hat gluing `⊕̂_a`, as a bounded operator into the maps on `Z_a`;
  `vfn_glueZ`: its values.
* **The map `𝒞`** of 15.4 (1) is `gluCut`: `𝒞(0, h) = h` and `𝒞(a, h) = (β(s - R/2 - 2) ⊕_a(h), β(-s' - R/2 - 2) ⊕_a(h))` for
  `a ≠ 0`; `isScSmooth_cutC`: it is sc-smooth on `|a| < 1/4`, `a = 0` included; `vfn_cutC_fst`, `vfn_cutC_snd`: its values.
* **`crGlue`, the map `𝐋 = 𝒟₀ ∘ 𝒞`** on both half-cylinders, for two families `D^x`, `D^y` of loops and endomorphisms
  (`CRData`); **`isScSmooth_crGlue`**: `(a, p, h) ↦ 𝐋(a, p, h)` is sc-smooth from `{|a| < 1/4} ⊕ P ⊕ H^{ℓ+1,δ}` to `H^{ℓ,δ}`;
  `isScSmooth_crGlue_comp`: the form with inserted sc-smooth functions `a(x)`, `p(x)`, `h(x)`.
* **`glueZ_crGlue`, formula (3.55)**: let the data match, `q^x(s, t) = q^y(s - R, t - ϑ)` (`Matching`), and let `q^x` be a
  solution.  Then `⊕̂_a(𝐋(a, p, h)) = ½ (∂_s w + J(w̄) ∂_t w)` almost everywhere on `Z_a`, `w = q^x + ⊕_a(h)`;
  **`glueZ_crGlue_neg`**: the same in the coordinates `(s', t')`.

## Reading of the coefficients

In the formula of the text for `k^x` the first coefficient is `β(s - R/2 - 2)`.  With it (3.55) does not hold as we read it for
`R/2 - 1 < s < R/2 + 1`.  We take `k^x = β(s - R/2 - 2) ⊕_a(h)` and `k^y = β(-s' - R/2 - 2) ⊕_a(h)` (blueprint 15.4, [b3]).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck

noncomputable section

namespace SFT.Orbit

/-! ## 1. Representatives on open sets -/

/-- `H³ ⊂ C¹` on an open subset `Ω` of `ℝ × (0,1)`; see `hasFDerivAt_of_rep`. -/
theorem hasFDerivAt_of_rep_on {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hs : Ω ⊆ openStrip) {k : ℕ} (hk : 3 ≤ k) {δ : ℝ}
    {hδ : 0 ≤ δ} (u : H k hδ) {v w : Lp ℝ 2 cyl} (hv : HasWeakDeriv 1 0 (H.val u) v)
    (hw : HasWeakDeriv 0 1 (H.val u) w) {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G Ω)
    (h : ∀ᵐ y ∂cyl, y ∈ Ω → H.val u y = G y) : ∀ᵐ y ∂cyl, y ∈ Ω →
      HasFDerivAt G (v y • ContinuousLinearMap.fst ℝ ℝ ℝ + w y • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
  set u₃ : H 3 hδ := inclH hδ hδ hk le_rfl u
  obtain ⟨g, gs, gt, hg, -, -, e, es, et, hd⟩ := exists_C1_rep u₃
  have hv' : (v : ℝ × ℝ → ℝ) =ᵐ[cyl] gs :=
    (HasWeakDeriv.ae_eq hv (hasWeakDeriv_dsH u₃) (Lp.memLp _) (Lp.memLp _)).trans es
  have hw' : (w : ℝ × ℝ → ℝ) =ᵐ[cyl] gt :=
    (HasWeakDeriv.ae_eq hw (hasWeakDeriv_dtH u₃) (Lp.memLp _) (Lp.memLp _)).trans et
  have h1 : ∀ᵐ y ∂cyl, y ∈ Ω → G y = g y := by
    filter_upwards [h, e] with y a b hy
    exact (a hy).symm.trans b
  have h2 : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)).restrict Ω, G y = g y := by
    rw [cyl_eq_restrict] at h1
    have h3 := ae_restrict_of_ae_restrict_of_subset
      (hs.trans (Set.prod_mono subset_rfl Ioo_subset_Ioc_self)) h1
    filter_upwards [h3, ae_restrict_mem hΩ.measurableSet] with y a b
    exact a b
  have heq : EqOn G g Ω := Measure.eqOn_open_of_ae_eq h2 hΩ hG hg.continuousOn
  filter_upwards [hv', hw'] with y e1 e2 hy
  rw [e1, e2]
  exact (hd y (hs hy)).congr_of_eventuallyEq (heq.eventuallyEq_of_mem (hΩ.mem_nhds hy))

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι : Type} [Fintype ι]

section Local

variable {I : Set ℝ} {E F : ScBanach} {M : SobModel I E} {N : SobModel I F}

/-- The partial derivatives of a representative `G` of `k ∈ E_m^{1+N}`, continuous on an open set `Ω ⊆ I × (0,1)`. -/
theorem DerivPair.hasFDerivAt_vfn (h : DerivPair M N) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hs : Ω ⊆ I ×ˢ Ioo 0 1) {m : ℕ}
    (k : Option ι → E m) {G : ℝ × ℝ → Tgt ι} (hG : ContinuousOn G Ω) (hk : ∀ᵐ y ∂cyl, y ∈ Ω → M.vfn k y = G y) :
    ∀ᵐ y ∂cyl, y ∈ Ω → DifferentiableAt ℝ G y ∧ fderiv ℝ G y (1, 0) = N.vfn (fun o => h.ds m (k o)) y ∧
      fderiv ℝ G y (0, 1) = N.vfn (fun o => h.dt m (k o)) y := by
  set g : Option ι → ℝ × ℝ → ℝ := fun o y => (vecE ι).symm (G y) o
  have hg : ∀ o, ContinuousOn (g o) Ω := fun o =>
    (continuous_apply o).comp_continuousOn ((vecE ι).symm.continuous.comp_continuousOn hG)
  have h1 : ∀ᵐ y ∂cyl, ∀ o, y ∈ Ω → HasFDerivAt (g o)
      (N.fn (h.ds m (k o)) y • ContinuousLinearMap.fst ℝ ℝ ℝ +
        N.fn (h.dt m (k o)) y • ContinuousLinearMap.snd ℝ ℝ ℝ) y := ae_all_iff.2 fun o => by
    filter_upwards [hasFDerivAt_of_rep_on hΩ (hs.trans (Set.prod_mono (subset_univ I) subset_rfl)) (h.three_le m)
        (M.lift (k o)) (h.weak_dsT _) (h.weak_dtT _) (hg o) (hk.mono fun y e hy => by
          have := congrArg (fun v => (vecE ι).symm v o) (e hy)
          exact (congrFun ((vecE ι).symm_apply_apply _) o).symm.trans this),
      SobModel.fn_descOp (h.dsT m) (fun _ _ huv => (h.local_T _ _ huv).mono fun _ e hy => (e hy).1) (k o),
      SobModel.fn_descOp (h.dtT m) (fun _ _ huv => (h.local_T _ _ huv).mono fun _ e hy => (e hy).2) (k o)]
      with y e1 e2 e3 hy
    rw [show N.fn (h.ds m (k o)) y = _ from e2 (hs hy).1, show N.fn (h.dt m (k o)) y = _ from e3 (hs hy).1]
    exact e1 hy
  filter_upwards [h1] with y e1 hy
  have h2 : HasFDerivAt (fun y => (vecE ι) (fun o => g o y))
      ((vecE ι : (Option ι → ℝ) →L[ℝ] Tgt ι).comp (ContinuousLinearMap.pi fun o =>
        N.fn (h.ds m (k o)) y • ContinuousLinearMap.fst ℝ ℝ ℝ +
          N.fn (h.dt m (k o)) y • ContinuousLinearMap.snd ℝ ℝ ℝ)) y :=
    (vecE ι).hasFDerivAt.comp y (hasFDerivAt_pi.2 fun o => e1 o hy)
  have h3 : (fun y => (vecE ι) (fun o => g o y)) = G := funext fun y => (vecE ι).apply_symm_apply (G y)
  rw [h3] at h2
  refine ⟨h2.differentiableAt, ?_, ?_⟩
  · rw [h2.fderiv, ContinuousLinearMap.comp_apply, SobModel.vfn]
    exact congrArg (vecE ι) (funext fun o => by simp)
  · rw [h2.fderiv, ContinuousLinearMap.comp_apply, SobModel.vfn]
    exact congrArg (vecE ι) (funext fun o => by simp)

/-- **The Cauchy–Riemann expression** `½ (∂_s w + J(w̄) ∂_t w)` of `w = (b, w̄) : ℝ × ℝ → ℝ × ℝ^ι`. -/
def dbarAt (J : (ι → ℝ) → Tgt ι →L[ℝ] Tgt ι) (w : ℝ × ℝ → Tgt ι) (y : ℝ × ℝ) : Tgt ι :=
  (1 / 2 : ℝ) • (fderiv ℝ w y (1, 0) + J (w y).2 (fderiv ℝ w y (0, 1)))

namespace CRData

variable (D : CRData P ι)

/-- The cylinder `q(s, t) = (Ts + c, q̄(p, t))`. -/
def cylMap (T c : ℝ) (p : P) (y : ℝ × ℝ) : Tgt ι := (T * y.1 + c, D.q (p, y.2))

lemma hasFDerivAt_cylMap (T c : ℝ) (p : P) (y : ℝ × ℝ) : HasFDerivAt (D.cylMap T c p)
    ((T • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.toSpanSingleton ℝ (D.qt (p, y.2))).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) y :=
  (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul T).add_const c).prodMk
    ((D.hasDerivAt_q p y.2).hasFDerivAt.comp y (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)

lemma fderiv_cylMap_add (T c : ℝ) (p : P) {y : ℝ × ℝ} {G : ℝ × ℝ → Tgt ι} (hG : DifferentiableAt ℝ G y) :
    fderiv ℝ (D.cylMap T c p + G) y (1, 0) = (T, 0) + fderiv ℝ G y (1, 0) ∧
      fderiv ℝ (D.cylMap T c p + G) y (0, 1) = (0, D.qt (p, y.2)) + fderiv ℝ G y (0, 1) := by
  have h := (D.hasFDerivAt_cylMap T c p y).add hG.hasFDerivAt
  constructor
  · rw [h.fderiv, _root_.add_apply]; congr 1; simp
  · rw [h.fderiv, _root_.add_apply]; congr 1; simp

/-- `𝒟₀(p, k)` is the Cauchy–Riemann expression of `q + k` on every open set on which a continuous representative of `k` is
given; see `CRData.crLvl_eq_dbar`. -/
theorem crLvl_eq_dbar_on (h : DerivPair M N) {T : ℝ} {p : P} (hq : D.IsHol T p) (c : ℝ) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hs : Ω ⊆ I ×ˢ Ioo 0 1) {m : ℕ} (k : Option ι → E m) {G : ℝ × ℝ → Tgt ι} (hG : ContinuousOn G Ω)
    (hk : ∀ᵐ y ∂cyl, y ∈ Ω → M.vfn k y = G y) : ∀ᵐ y ∂cyl, y ∈ Ω → DifferentiableAt ℝ G y ∧
      N.vfn (D.crLvl h m (p, k)) y = dbarAt (fun z => D.J (p, z)) (D.cylMap T c p + G) y := by
  filter_upwards [h.hasFDerivAt_vfn hΩ hs k hG hk, D.vfn_crLvl h p k, hk] with y e1 e2 e3 hy
  obtain ⟨d1, d2, d3⟩ := e1 hy
  refine ⟨d1, ?_⟩
  rw [e2 (hs hy).1, D.expr_eq_of_isHol hq, dbarAt, (D.fderiv_cylMap_add T c p d1).1, (D.fderiv_cylMap_add T c p d1).2,
    d2, d3, e3 hy]
  rfl

lemma toBase_crLvl' (h : DerivPair M N) (m : ℕ) (p : P) (k : (finPiSc fun _ : Option ι => E) m) :
    (finPiSc fun _ : Option ι => F).toBase m (D.crLvl h m (p, k)) =
      D.crLvl h 0 (p, (finPiSc fun _ : Option ι => E).toBase m k) := by
  refine (D.toBase_crLvl h m (p, k)).trans (congrArg (D.crLvl h 0) ?_)
  refine (ScBanach.prod_toBase _ _ m _).trans ?_
  rw [ScBanach.const_toBase]
  rfl

end CRData

end Local

/-! ## 2. The gluing on `Z_a` -/

section Glue

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- The restrictions to `ℝ⁺ × S¹`, `ℝ⁻ × S¹` and `Z_a = [0,R] × S¹`. -/
abbrev modP : SobModel (Ioi 0) (scHalfPosOff ℓ δ h0 hmono) := SobModel.restr ℓ δ h0 hmono (Ioi 0) measurableSet_Ioi
@[inherit_doc modP]
abbrev modN : SobModel (Iio 0) (scHalfNegOff ℓ δ h0 hmono) := SobModel.restr ℓ δ h0 hmono (Iio 0) measurableSet_Iio
@[inherit_doc modP]
abbrev modZ (R : ℝ) : SobModel (Ioo 0 R) (scFinOff ℓ δ h0 hmono R) :=
  SobModel.restr ℓ δ h0 hmono (Ioo 0 R) measurableSet_Ioo

/-- **`⊕_a(h) = β(s - R/2) h^x(s, t) + (1 - β(s - R/2)) h^y(s - R, t - ϑ)` on `Z_a`**, on the level `m`. -/
def glueZ (R ϑ : ℝ) (m : ℕ) : (pairSc ℓ δ h0 hmono (Option ι)) m →L[ℝ] (Option ι → (scFinOff ℓ δ h0 hmono R) m) :=
  ContinuousLinearMap.pi fun o =>
    ((APh ℓ δ h0 hmono (R := R) hβ m).comp (ContinuousLinearMap.proj o)).comp
        (ContinuousLinearMap.fst ℝ (Option ι → (scHalfPosOff ℓ δ h0 hmono) m) (Option ι → (scHalfNegOff ℓ δ h0 hmono) m)) +
      ((ANh ℓ δ h0 hmono (R := R) hβ ϑ m).comp (ContinuousLinearMap.proj o)).comp
        (ContinuousLinearMap.snd ℝ (Option ι → (scHalfPosOff ℓ δ h0 hmono) m) (Option ι → (scHalfNegOff ℓ δ h0 hmono) m))

variable {ℓ δ h0 hmono}

/-- The representatives of the components of `h`. -/
abbrev repP {m : ℕ} (h : (pairSc ℓ δ h0 hmono (Option ι)) m) (o : Option ι) : H (ℓ + m) (δ_nonneg δ h0 hmono m) :=
  (modP ℓ δ h0 hmono).lift (m := m) (h.1 o)
@[inherit_doc repP]
abbrev repN {m : ℕ} (h : (pairSc ℓ δ h0 hmono (Option ι)) m) (o : Option ι) : H (ℓ + m) (δ_nonneg δ h0 hmono m) :=
  (modN ℓ δ h0 hmono).lift (m := m) (h.2 o)

lemma pairMk_rep {m : ℕ} (h : (pairSc ℓ δ h0 hmono (Option ι)) m) : pairMk m (repP h) (repN h) = h :=
  Prod.ext (funext fun o => (modP ℓ δ h0 hmono).π_lift (m := m) (h.1 o))
    (funext fun o => (modN ℓ δ h0 hmono).π_lift (m := m) (h.2 o))

lemma glueZ_apply (R ϑ : ℝ) {m : ℕ} (h : (pairSc ℓ δ h0 hmono (Option ι)) m) (o : Option ι) :
    glueZ ℓ δ h0 hmono hβ R ϑ m h o = (modZ ℓ δ h0 hmono R).π m (plusRep hβ R ϑ (repP h o) (repN h o)) := by
  have h1 : APh ℓ δ h0 hmono (R := R) hβ m (h.1 o) =
      (modZ ℓ δ h0 hmono R).π m (mulHL _ (m1 hβ R (ℓ + m)) (repP h o)) := by
    conv_lhs => rw [← (modP ℓ δ h0 hmono).π_lift (m := m) (h.1 o)]
    rfl
  have h2 : ANh ℓ δ h0 hmono (R := R) hβ ϑ m (h.2 o) =
      (modZ ℓ δ h0 hmono R).π m (mulHL _ (m2 hβ R (ℓ + m)) (shH R ϑ (repN h o))) := by
    conv_lhs => rw [← (modN ℓ δ h0 hmono).π_lift (m := m) (h.2 o)]
    rfl
  have h3 : glueZ ℓ δ h0 hmono hβ R ϑ m h o =
      APh ℓ δ h0 hmono (R := R) hβ m (h.1 o) + ANh ℓ δ h0 hmono (R := R) hβ ϑ m (h.2 o) := rfl
  rw [h3, h1, h2]
  exact (((modZ ℓ δ h0 hmono R).π m).map_add _ _).symm

/-- The values of `⊕_a(h)` are those of `plusRep`. -/
lemma fn_glueZ_rep (R ϑ : ℝ) {m : ℕ} (h : (pairSc ℓ δ h0 hmono (Option ι)) m) (o : Option ι) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 R → (modZ ℓ δ h0 hmono R).fn (glueZ ℓ δ h0 hmono hβ R ϑ m h o) y =
      H.val (plusRep hβ R ϑ (repP h o) (repN h o)) y := by
  rw [glueZ_apply]
  exact (modZ ℓ δ h0 hmono R).fn_π (m := m) _

/-- **The values of `⊕_a(h)`.** -/
theorem vfn_glueZ (R ϑ : ℝ) {m : ℕ} (h : (pairSc ℓ δ h0 hmono (Option ι)) m) : ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 R →
    (modZ ℓ δ h0 hmono R).vfn (glueZ ℓ δ h0 hmono hβ R ϑ m h) y =
      β (y.1 - R / 2) • (modP ℓ δ h0 hmono).vfn (m := m) h.1 y +
        (1 - β (y.1 - R / 2)) • (modN ℓ δ h0 hmono).vfn (m := m) h.2 (Neck.shT R ϑ y) := by
  have h1 : ∀ᵐ y ∂cyl, ∀ o, y.1 ∈ Ioo 0 R → (modZ ℓ δ h0 hmono R).fn (glueZ ℓ δ h0 hmono hβ R ϑ m h o) y =
      β (y.1 - R / 2) * (modP ℓ δ h0 hmono).fn (m := m) (h.1 o) y +
        (1 - β (y.1 - R / 2)) * (modN ℓ δ h0 hmono).fn (m := m) (h.2 o) (Neck.shT R ϑ y) := ae_all_iff.2 fun o => by
    filter_upwards [fn_glueZ_rep hβ R ϑ h o,
      val_add_ae (mulHL _ (m1 hβ R (ℓ + m)) (repP h o)) (mulHL _ (m2 hβ R (ℓ + m)) (shH R ϑ (repN h o))),
      val_mulHL _ (m1 hβ R (ℓ + m)) (repP h o), val_mulHL _ (m2 hβ R (ℓ + m)) (shH R ϑ (repN h o)),
      val_shH R ϑ (repN h o)] with y e1 e2 e3 e4 e5 hy
    refine (e1 hy).trans (e2.trans ?_)
    refine (congrArg₂ (· + ·) e3 (e4.trans (congrArg _ e5))).trans rfl
  filter_upwards [h1] with y e hy
  simp only [SobModel.vfn]
  rw [← map_smul, ← map_smul, ← map_add]
  exact congrArg (vecE ι) (funext fun o => e o hy)

/-! ## 3. The map `𝒞` -/

/-- **`𝒞` is sc-smooth** on `|a| < 1/4`, `a = 0` included; at `a = 0` it is the identity, `gluCut_zero`. -/
theorem isScSmooth_cutC : IsScSmooth (famDom (pairSc ℓ δ h0 hmono (Option ι)) (Metric.ball (0 : ℂ) (1 / 4)))
    (famMap (gluCut ℓ δ h0 hmono hβ (Option ι))) :=
  isScSmooth_famMap Metric.isOpen_ball fun n => (isScFam_gluCut hβ n).mono (ball_quarter_subset (by norm_num))

lemma three_lt_glLength {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) : 3 < glLength a / 2 :=
  lt_half_glLength ha (ha'.trans_le (quarter_le_stepRad (by norm_num)))

/-- **`𝒞(a, h)^x = β(s - R/2 - 2) ⊕_a(h)`** on `Z_a`, `a ≠ 0`. -/
theorem vfn_cutC_fst {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) {m : ℕ} (h : (pairSc ℓ δ h0 hmono (Option ι)) m) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) →
      (modP ℓ δ h0 hmono).vfn (m := m) (gluCut ℓ δ h0 hmono hβ (Option ι) a m h).1 y =
        β (y.1 - glLength a / 2 - 2) •
          (modZ ℓ δ h0 hmono (glLength a)).vfn (glueZ ℓ δ h0 hmono hβ (glLength a) (glTwist a) m h) y := by
  have e0 := gluCut_mk (h0 := h0) (hmono := hmono) hβ ha (ha'.trans_le (quarter_le_stepRad (by norm_num))) m (repP h) (repN h)
  rw [pairMk_rep] at e0
  have h1 : ∀ᵐ y ∂cyl, ∀ o, y.1 ∈ Ioo 0 (glLength a) →
      (modP ℓ δ h0 hmono).fn (m := m) ((gluCut ℓ δ h0 hmono hβ (Option ι) a m h).1 o) y = β (y.1 - glLength a / 2 - 2) *
        (modZ ℓ δ h0 hmono (glLength a)).fn (glueZ ℓ δ h0 hmono hβ (glLength a) (glTwist a) m h o) y := ae_all_iff.2 fun o => by
    set w := plusRep hβ (glLength a) (glTwist a) (repP h o) (repN h o)
    rw [show (gluCut ℓ δ h0 hmono hβ (Option ι) a m h).1 o = (modP ℓ δ h0 hmono).π m
      (mulHL _ ((isStep_β2 hβ).mult_shift (glLength a / 2) (ℓ + m)) w) from congrArg (fun x => x.1 o) e0]
    filter_upwards [(modP ℓ δ h0 hmono).fn_π (m := m) (mulHL _ ((isStep_β2 hβ).mult_shift (glLength a / 2) (ℓ + m)) w),
      val_mulHL _ ((isStep_β2 hβ).mult_shift (glLength a / 2) (ℓ + m)) w,
      fn_glueZ_rep hβ (glLength a) (glTwist a) h o] with y e1 e2 e3 hy
    rw [e1 hy.1, e3 hy]; exact e2
  filter_upwards [h1] with y e hy
  simp only [SobModel.vfn]
  rw [← map_smul]
  exact congrArg (vecE ι) (funext fun o => e o hy)

/-- **`𝒞(a, h)^y = β(-s' - R/2 - 2) ⊕_a(h)`** on `Z_a`, `a ≠ 0`, in the coordinates `s' = s - R`, `t' = t - ϑ`. -/
theorem vfn_cutC_snd {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) {m : ℕ} (h : (pairSc ℓ δ h0 hmono (Option ι)) m) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo (-glLength a) 0 →
      (modN ℓ δ h0 hmono).vfn (m := m) (gluCut ℓ δ h0 hmono hβ (Option ι) a m h).2 y =
        β (-y.1 - glLength a / 2 - 2) • (modZ ℓ δ h0 hmono (glLength a)).vfn
          (glueZ ℓ δ h0 hmono hβ (glLength a) (glTwist a) m h) (Neck.shT (-glLength a) (-glTwist a) y) := by
  have e0 := gluCut_mk (h0 := h0) (hmono := hmono) hβ ha (ha'.trans_le (quarter_le_stepRad (by norm_num))) m (repP h) (repN h)
  rw [pairMk_rep] at e0
  have hq := (measurePreserving_shT (-glLength a) (-glTwist a)).quasiMeasurePreserving
  have h1 : ∀ᵐ y ∂cyl, ∀ o, y.1 ∈ Ioo (-glLength a) 0 →
      (modN ℓ δ h0 hmono).fn (m := m) ((gluCut ℓ δ h0 hmono hβ (Option ι) a m h).2 o) y = β (-y.1 - glLength a / 2 - 2) *
        (modZ ℓ δ h0 hmono (glLength a)).fn (glueZ ℓ δ h0 hmono hβ (glLength a) (glTwist a) m h o)
          (Neck.shT (-glLength a) (-glTwist a) y) := ae_all_iff.2 fun o => by
    set w := plusRep hβ (glLength a) (glTwist a) (repP h o) (repN h o)
    rw [show (gluCut ℓ δ h0 hmono hβ (Option ι) a m h).2 o = (modN ℓ δ h0 hmono).π m
      (mulHL _ ((isStep_β2 hβ).mult_refl (glLength a / 2) (ℓ + m)) (shH (-glLength a) (-glTwist a) w)) from
        congrArg (fun x => x.2 o) e0]
    filter_upwards [(modN ℓ δ h0 hmono).fn_π (m := m) (mulHL _ ((isStep_β2 hβ).mult_refl (glLength a / 2) (ℓ + m))
        (shH (-glLength a) (-glTwist a) w)),
      val_mulHL _ ((isStep_β2 hβ).mult_refl (glLength a / 2) (ℓ + m)) (shH (-glLength a) (-glTwist a) w),
      val_shH (-glLength a) (-glTwist a) w, hq.ae (fn_glueZ_rep hβ (glLength a) (glTwist a) h o)] with y e1 e2 e3 e4 hy
    have hy' : (Neck.shT (-glLength a) (-glTwist a) y).1 ∈ Ioo 0 (glLength a) := by
      simp only [Neck.shT, mem_Ioo] at hy ⊢; constructor <;> linarith [hy.1, hy.2]
    rw [e1 hy.2, e4 hy']; exact e2.trans (congrArg _ e3)
  filter_upwards [h1] with y e hy
  simp only [SobModel.vfn]
  rw [← map_smul]
  exact congrArg (vecE ι) (funext fun o => e o hy)

end Glue

/-! ## 4. The map `𝐋 = 𝒟₀ ∘ 𝒞` -/

section Op

variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (Dx Dy : CRData P ι)

include hℓ in
lemma dpP : DerivPair (modP (ℓ + 1) δ h0 hmono) (modP ℓ δ h0 hmono) := derivPair_restr hℓ δ h0 hmono isOpen_Ioi
include hℓ in
lemma dpN : DerivPair (modN (ℓ + 1) δ h0 hmono) (modN ℓ δ h0 hmono) := derivPair_restr hℓ δ h0 hmono isOpen_Iio

/-- **`𝐋(a, p, h) = (𝒟₀^x(p, 𝒞(a, h)^x), 𝒟₀^y(p, 𝒞(a, h)^y))`** on the level `m`. -/
def crGlue (a : ℂ) (m : ℕ) (x : P × (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m) : (pairSc ℓ δ h0 hmono (Option ι)) m :=
  (Dx.crLvl (dpP hℓ δ h0 hmono) m (x.1, (gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) a m x.2).1),
    Dy.crLvl (dpN hℓ δ h0 hmono) m (x.1, (gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) a m x.2).2))

/-- At `a = 0` it is the pair of the operators `𝒟₀` on the two half-cylinders. -/
theorem crGlue_zero (m : ℕ) (p : P) (h : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m) :
    crGlue hℓ δ h0 hmono hβ Dx Dy 0 m (p, h) =
      (Dx.crLvl (dpP hℓ δ h0 hmono) m (p, h.1), Dy.crLvl (dpN hℓ δ h0 hmono) m (p, h.2)) := by
  have e : gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) 0 m h = h := gluCut_zero hβ m h
  change (Dx.crLvl _ m (p, (gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) 0 m h).1),
    Dy.crLvl _ m (p, (gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) 0 m h).2)) = _
  rw [e]

/-- For fixed `a` it is `C^∞` on every level. -/
theorem contDiff_crGlue (a : ℂ) (m : ℕ) : ContDiff ℝ ∞ (crGlue hℓ δ h0 hmono hβ Dx Dy a m) := by
  have h1 : ContDiff ℝ ∞ fun x : P × (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m =>
      gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) a m x.2 := (ContinuousLinearMap.contDiff _).comp contDiff_snd
  exact ((Dx.contDiff_crLvl (dpP hℓ δ h0 hmono) m).comp (contDiff_fst.prodMk (contDiff_fst.comp h1))).prodMk
    ((Dy.contDiff_crLvl (dpN hℓ δ h0 hmono) m).comp (contDiff_fst.prodMk (contDiff_snd.comp h1)))

/-- The levels are compatible. -/
theorem toBase_crGlue (a : ℂ) (m : ℕ) (p : P) (h : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m) :
    (pairSc ℓ δ h0 hmono (Option ι)).toBase m (crGlue hℓ δ h0 hmono hβ Dx Dy a m (p, h)) =
      crGlue hℓ δ h0 hmono hβ Dx Dy a 0 (p, (pairSc (ℓ + 1) δ h0 hmono (Option ι)).toBase m h) := by
  have e1 := (gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) a).toBase_comm m h
  set K := gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) a m h
  have e2 := (ScBanach.prod_toBase _ _ m K).symm.trans e1
  have e3 : ∀ x : P × (pairSc (ℓ + 1) δ h0 hmono (Option ι)) 0, crGlue hℓ δ h0 hmono hβ Dx Dy a 0 x =
      (fun k : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) 0 => (Dx.crLvl (dpP hℓ δ h0 hmono) 0 (x.1, k.1),
        Dy.crLvl (dpN hℓ δ h0 hmono) 0 (x.1, k.2))) (gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) a 0 x.2) := fun _ => rfl
  rw [e3]
  refine Eq.trans ?_ (congrArg (fun k : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) 0 =>
    ((Dx.crLvl (dpP hℓ δ h0 hmono) 0 (p, k.1), Dy.crLvl (dpN hℓ δ h0 hmono) 0 (p, k.2)) :
      (pairSc ℓ δ h0 hmono (Option ι)) 0)) e2)
  refine (ScBanach.prod_toBase _ _ m _).trans ?_
  exact Prod.ext (Dx.toBase_crLvl' (dpP hℓ δ h0 hmono) m p K.1) (Dy.toBase_crLvl' (dpN hℓ δ h0 hmono) m p K.2)

variable {δ h0 hmono}

/-- **`𝐋` with inserted sc-smooth functions**: if `a(x)`, `p(x)`, `h(x)` are sc-smooth and `|a(x)| < 1/4`, then
`x ↦ 𝐋(a(x), p(x), h(x))` is sc-smooth. -/
theorem isScSmooth_crGlue_comp {X : ScBanach} {U : Set (X 0)} (hU : IsScDomain X U) {α : X 0 → ℂ} {π : X 0 → P}
    {η : X 0 → (pairSc (ℓ + 1) δ h0 hmono (Option ι)) 0} (hα : IsScSmooth (E := X) (F := ScBanach.const ℂ) U α)
    (hπ : IsScSmooth (E := X) (F := ScBanach.const P) U π)
    (hη : IsScSmooth (E := X) (F := pairSc (ℓ + 1) δ h0 hmono (Option ι)) U η) (hαB : ∀ x ∈ U, ‖α x‖ < 1 / 4) :
    IsScSmooth (E := X) (F := pairSc ℓ δ h0 hmono (Option ι)) U
      fun x => crGlue hℓ δ h0 hmono hβ Dx Dy (α x) 0 (π x, η x) := by
  have h1 := isScSmooth_gluCut_comp hβ hU hα hη hαB
  have h2 := IsScSmooth.comp hU (isScDomain_univ _) ((fstSc _ _).isScSmooth (isScDomain_univ _)) h1 fun _ _ => mem_univ _
  have h3 := IsScSmooth.comp hU (isScDomain_univ _) ((sndSc _ _).isScSmooth (isScDomain_univ _)) h1 fun _ _ => mem_univ _
  exact (IsScSmooth.comp hU (isScDomain_univ _) (Dx.isScSmooth_crSc (dpP hℓ δ h0 hmono)) (hπ.scPair hU h2)
    fun _ _ => mem_univ _).scPair hU (IsScSmooth.comp hU (isScDomain_univ _)
      (Dy.isScSmooth_crSc (dpN hℓ δ h0 hmono)) (hπ.scPair hU h3) fun _ _ => mem_univ _)

/-- **`𝐋` is sc-smooth** on `{|a| < 1/4} ⊕ P ⊕ H^{ℓ+1,δ}`, `a = 0` included. -/
theorem isScSmooth_crGlue : IsScSmooth
    (E := (ScBanach.const ℂ).prod ((ScBanach.const P).prod (pairSc (ℓ + 1) δ h0 hmono (Option ι))))
    (F := pairSc ℓ δ h0 hmono (Option ι)) {x | ‖x.1‖ < 1 / 4} fun x => crGlue hℓ δ h0 hmono hβ Dx Dy x.1 0 x.2 := by
  have hU : IsScDomain ((ScBanach.const ℂ).prod ((ScBanach.const P).prod (pairSc (ℓ + 1) δ h0 hmono (Option ι))))
      {x | ‖x.1‖ < 1 / 4} := isScDomain_of_isOpen (isOpen_lt (continuous_fst.norm) continuous_const)
  have h1 := (sndSc (ScBanach.const ℂ) ((ScBanach.const P).prod (pairSc (ℓ + 1) δ h0 hmono (Option ι)))).isScSmooth hU
  exact isScSmooth_crGlue_comp hℓ hβ Dx Dy hU ((fstSc _ _).isScSmooth hU)
    (IsScSmooth.comp hU (isScDomain_univ _) ((fstSc _ _).isScSmooth (isScDomain_univ _)) h1 fun _ _ => mem_univ _)
    (IsScSmooth.comp hU (isScDomain_univ _) ((sndSc _ _).isScSmooth (isScDomain_univ _)) h1 fun _ _ => mem_univ _)
    fun x hx => hx

end Op

/-! ## 5. Formula (3.55) -/

/-- **The matching condition** for the parameter `p` and the rotation `ϑ`: `J^x = J^y` and `q̄^x(t) = q̄^y(t - ϑ)`. -/
structure Matching (Dx Dy : CRData P ι) (p : P) (ϑ : ℝ) : Prop where
  J_eq : ∀ z, Dx.J (p, z) = Dy.J (p, z)
  q_eq : ∀ t, Dx.q (p, t) = Dy.q (p, t - ϑ)

lemma CRData.q_add_int (D : CRData P ι) (p : P) (t : ℝ) (n : ℤ) : D.q (p, t + n) = D.q (p, t) := by
  have h : Function.Periodic (fun t => D.q (p, t)) 1 := D.periodic p
  simpa using h.int_mul n t

namespace Matching

variable {Dx Dy : CRData P ι} {p : P} {ϑ : ℝ} (hm : Matching Dx Dy p ϑ)
include hm

/-- The two cylinders agree: `q^x(s, t) = q^y(s - R, t - ϑ)` if `c^y = c^x + TR`. -/
lemma cylMap_eq (T c R : ℝ) (n : ℤ) (y : ℝ × ℝ) :
    Dy.cylMap T (c + T * R) p y = Dx.cylMap T c p (y + (R, ϑ - n)) := by
  refine Prod.ext ?_ ?_
  · simp only [CRData.cylMap, Prod.fst_add]; ring
  · simp only [CRData.cylMap, Prod.snd_add]
    rw [hm.q_eq, show y.2 + (ϑ - n) - ϑ = y.2 + ((-n : ℤ) : ℝ) by push_cast; ring, Dy.q_add_int]

lemma qt_eq (t : ℝ) : Dx.qt (p, t) = Dy.qt (p, t - ϑ) := by
  have h1 := (Dy.hasDerivAt_q p (t - ϑ)).comp_sub_const t ϑ
  simp only [← hm.q_eq] at h1
  exact (Dx.hasDerivAt_q p t).unique h1

/-- `q^y` is a solution if `q^x` is. -/
lemma isHol {T : ℝ} (hq : Dx.IsHol T p) : Dy.IsHol T p := fun t => by
  have h1 := hq (t + ϑ)
  rwa [hm.J_eq, hm.q_eq, hm.qt_eq, add_sub_cancel_right] at h1

end Matching

/-- The Cauchy–Riemann expression is invariant under translations. -/
lemma dbarAt_comp_add (J : (ι → ℝ) → Tgt ι →L[ℝ] Tgt ι) (w : ℝ × ℝ → Tgt ι) (e y : ℝ × ℝ) :
    dbarAt J (fun y => w (y + e)) y = dbarAt J w (y + e) := by
  simp only [dbarAt, fderiv_comp_add_right]

section Identity

variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {Dx Dy : CRData P ι} {p : P} {a : ℂ}

/-- **Formula (3.55)** (blueprint 15.4 (3)).  Let `0 < |a| < 1/4`, `R = φ(|a|)`, `a = |a| e^{-2πiϑ}`, let the data match and
let `q^x(s, t) = (Ts + c, q̄^x(p, t))` be a solution.  Let `G` be continuous on `(0,R) × (0,1)` and represent `⊕_a(h)`, and
`w = q^x + G`.  Then almost everywhere on `Z_a` the map `w` is differentiable and
`⊕̂_a(𝐋(a, p, h)) = ½ (∂_s w + J(p, w̄) ∂_t w)`. -/
theorem glueZ_crGlue (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) (hm : Matching Dx Dy p (glTwist a)) {T : ℝ} (hq : Dx.IsHol T p) (c : ℝ)
    {m : ℕ} (h : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m) {G : ℝ × ℝ → Tgt ι}
    (hG : ContinuousOn G (Ioo 0 (glLength a) ×ˢ Ioo 0 1))
    (hh : ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) →
      (modZ (ℓ + 1) δ h0 hmono (glLength a)).vfn (glueZ (ℓ + 1) δ h0 hmono hβ (glLength a) (glTwist a) m h) y = G y) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) → DifferentiableAt ℝ (Dx.cylMap T c p + G) y ∧
      (modZ ℓ δ h0 hmono (glLength a)).vfn (glueZ ℓ δ h0 hmono hβ (glLength a) (glTwist a) m
        (crGlue hℓ δ h0 hmono hβ Dx Dy a m (p, h))) y = dbarAt (fun z => Dx.J (p, z)) (Dx.cylMap T c p + G) y := by
  set R := glLength a with hR
  set ϑ := glTwist a with hϑ
  have hR3 : 3 < R / 2 := three_lt_glLength ha ha'
  have hqy : Dy.IsHol T p := hm.isHol hq
  set k := gluCut (ℓ + 1) δ h0 hmono hβ (Option ι) a m h with hk
  -- the `x`-side, for `s < R/2 + 1`
  have hX : ∀ᵐ y ∂cyl, y ∈ Ioo 0 (R / 2 + 1) ×ˢ Ioo (0 : ℝ) 1 → DifferentiableAt ℝ G y ∧
      (modP ℓ δ h0 hmono).vfn (m := m) (Dx.crLvl (dpP hℓ δ h0 hmono) m (p, k.1)) y =
        dbarAt (fun z => Dx.J (p, z)) (Dx.cylMap T c p + G) y := by
    refine Dx.crLvl_eq_dbar_on (dpP hℓ δ h0 hmono) hq c (isOpen_Ioo.prod isOpen_Ioo)
      (Set.prod_mono (fun s hs => hs.1) subset_rfl) k.1
      (hG.mono (Set.prod_mono (Ioo_subset_Ioo_right (by linarith)) subset_rfl)) ?_
    filter_upwards [vfn_cutC_fst hβ ha ha' h, hh] with y e1 e2 hy
    have hy' : y.1 ∈ Ioo 0 R := ⟨hy.1.1, by linarith [hy.1.2]⟩
    rw [e1 hy', e2 hy', hβ.one_of_le _ (by linarith [hy.1.2]), one_smul]
  -- the `y`-side, for `s' > -R/2 - 1`, where `t' = t - ϑ + n`
  have hY : ∀ᵐ y ∂cyl, ∀ n : ℤ, y ∈ (Ioo (-(R / 2) - 1) 0 ×ˢ Ioo (0 : ℝ) 1) ∩
        (fun y : ℝ × ℝ => y + (R, ϑ - n)) ⁻¹' (Ioo 0 R ×ˢ Ioo 0 1) →
      DifferentiableAt ℝ (fun y => G (y + (R, ϑ - n))) y ∧
      (modN ℓ δ h0 hmono).vfn (m := m) (Dy.crLvl (dpN hℓ δ h0 hmono) m (p, k.2)) y =
        dbarAt (fun z => Dx.J (p, z)) (Dx.cylMap T c p + G) (y + (R, ϑ - n)) := by
    refine ae_all_iff.2 fun n => ?_
    have hc : Continuous fun y : ℝ × ℝ => y + (R, ϑ - n) := by fun_prop
    have hrep : ∀ᵐ y ∂cyl, y ∈ (Ioo (-(R / 2) - 1) 0 ×ˢ Ioo (0 : ℝ) 1) ∩
        (fun y : ℝ × ℝ => y + (R, ϑ - n)) ⁻¹' (Ioo 0 R ×ˢ Ioo 0 1) →
        (modN (ℓ + 1) δ h0 hmono).vfn (m := m) k.2 y = G (y + (R, ϑ - n)) := by
      filter_upwards [vfn_cutC_snd hβ ha ha' h,
        (measurePreserving_shT (-R) (-ϑ)).quasiMeasurePreserving.ae hh] with y e1 e2 hy
      have hy1 : y.1 ∈ Ioo (-R) 0 := ⟨by linarith [hy.1.1.1], hy.1.1.2⟩
      have e3 : Neck.shT (-R) (-ϑ) y = y + (R, ϑ - n) := by
        obtain ⟨j, hj⟩ := rot_int (-ϑ) y.2
        have h1 := rot_mem (-ϑ) y.2
        have h2 := hy.2.2
        simp only [Prod.snd_add, mem_Ioo] at h2
        have h3 : j = -n := by
          have a1 : (j : ℝ) + n < 1 := by linarith [h1.2, h2.1]
          have a2 : (-1 : ℝ) < (j : ℝ) + n := by linarith [h1.1, h2.2]
          have b1 : j + n < 1 := by exact_mod_cast a1
          have b2 : -1 < j + n := by exact_mod_cast a2
          omega
        refine Prod.ext ?_ ?_
        · simp only [Neck.shT, Prod.fst_add]; ring
        · simp only [Neck.shT, Prod.snd_add]; rw [hj, h3]; push_cast; ring
      have hy2 : (Neck.shT (-R) (-ϑ) y).1 ∈ Ioo 0 R := by rw [e3]; exact hy.2.1
      rw [e1 hy1, e2 hy2, hβ.one_of_le _ (by linarith [hy.1.1.1]), one_smul, e3]
    filter_upwards [Dy.crLvl_eq_dbar_on (dpN hℓ δ h0 hmono) hqy (c + T * R)
      ((isOpen_Ioo.prod isOpen_Ioo).inter ((isOpen_Ioo.prod isOpen_Ioo).preimage hc))
      (inter_subset_left.trans (Set.prod_mono (fun s hs => hs.2) subset_rfl)) k.2
      (G := fun y => G (y + (R, ϑ - n))) (hG.comp hc.continuousOn fun y hy => hy.2) hrep] with y e hy
    refine ⟨(e hy).1, (e hy).2.trans ?_⟩
    rw [← dbarAt_comp_add]
    have e4 : (fun y => (Dx.cylMap T c p + G) (y + (R, ϑ - n))) =
        Dy.cylMap T (c + T * R) p + fun y => G (y + (R, ϑ - n)) := funext fun y =>
      congrArg (· + G (y + (R, ϑ - n))) (hm.cylMap_eq T c R n y).symm
    rw [e4]
    exact congrArg (fun J => dbarAt J _ y) (funext fun z => (hm.J_eq z).symm)
  have hq' := (measurePreserving_shT R ϑ).quasiMeasurePreserving
  filter_upwards [hX, hq'.ae hY, vfn_glueZ hβ R ϑ (crGlue hℓ δ h0 hmono hβ Dx Dy a m (p, h)), ae_openStrip,
    hq'.ae ae_openStrip] with y e1 e2 e3 e4 e5 hy
  rw [e3 hy]
  set A := dbarAt (fun z => Dx.J (p, z)) (Dx.cylMap T c p + G) y
  -- the point `(s - R, t - ϑ)`
  obtain ⟨n, hn⟩ := rot_int ϑ y.2
  have e6 : Neck.shT R ϑ y + (R, ϑ - n) = y := by
    refine Prod.ext ?_ ?_
    · simp [Neck.shT]
    · simp only [Neck.shT, Prod.snd_add]; rw [hn]; ring
  have f1 : y.1 < R / 2 + 1 → DifferentiableAt ℝ G y ∧
      (modP ℓ δ h0 hmono).vfn (m := m) (crGlue hℓ δ h0 hmono hβ Dx Dy a m (p, h)).1 y = A := fun hs =>
    e1 ⟨⟨hy.1, hs⟩, e4.2⟩
  have f2 : R / 2 - 1 < y.1 → DifferentiableAt ℝ G y ∧
      (modN ℓ δ h0 hmono).vfn (m := m) (crGlue hℓ δ h0 hmono hβ Dx Dy a m (p, h)).2 (Neck.shT R ϑ y) = A := fun hs => by
    have h1 := e2 n ⟨⟨⟨by simp only [Neck.shT]; linarith, by simp only [Neck.shT]; linarith [hy.2]⟩, e5.2⟩, by
      rw [mem_preimage, e6]; exact ⟨hy, e4.2⟩⟩
    rw [e6] at h1
    refine ⟨?_, h1.2⟩
    have h2 := h1.1
    rw [differentiableAt_comp_add_right, e6] at h2
    exact h2
  have hd : DifferentiableAt ℝ G y := by
    rcases lt_or_ge y.1 (R / 2 + 1) with hs | hs
    · exact (f1 hs).1
    · exact (f2 (by linarith)).1
  refine ⟨(Dx.hasFDerivAt_cylMap T c p y).differentiableAt.add hd, ?_⟩
  rcases lt_or_ge y.1 (R / 2 + 1) with hs | hs
  · rw [(f1 hs).2]
    rcases lt_or_ge (R / 2 - 1) y.1 with hs' | hs'
    · rw [(f2 hs').2, ← add_smul, add_sub_cancel, one_smul]
    · rw [hβ.one_of_le _ (by linarith), sub_self, zero_smul, add_zero, one_smul]
  · rw [(f2 (by linarith)).2, hβ.zero_of_ge (by linarith), zero_smul, zero_add, sub_zero, one_smul]

/-- **Formula (3.55) in the coordinates `s' = s - R`, `t' = t - ϑ`.**  Let `G` be continuous on `(0,R) × ℝ`, `1`-periodic in `t`,
and represent `⊕_a(h)`.  Then `w'(s', t') = q^y(s', t') + G(s' + R, t' + ϑ)`, with `c^y = c^x + TR`, is `w = q^x + G` in the coordinates
`(s', t')`, and the section `⊕̂_a(𝐋(a, p, h))` in these coordinates is `½ (∂_{s'} w' + J(p, w̄') ∂_{t'} w')`. -/
theorem glueZ_crGlue_neg (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) (hm : Matching Dx Dy p (glTwist a)) {T : ℝ} (hq : Dx.IsHol T p)
    (c : ℝ) {m : ℕ} (h : (pairSc (ℓ + 1) δ h0 hmono (Option ι)) m) {G : ℝ × ℝ → Tgt ι}
    (hG : ContinuousOn G (Ioo 0 (glLength a) ×ˢ univ)) (hper : ∀ s t, G (s, t + 1) = G (s, t))
    (hh : ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) →
      (modZ (ℓ + 1) δ h0 hmono (glLength a)).vfn (glueZ (ℓ + 1) δ h0 hmono hβ (glLength a) (glTwist a) m h) y = G y) :
    let w' : ℝ × ℝ → Tgt ι := Dy.cylMap T (c + T * glLength a) p + fun y => G (y + (glLength a, glTwist a))
    (∀ y, w' y = (Dx.cylMap T c p + G) (y + (glLength a, glTwist a))) ∧
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo (-glLength a) 0 → DifferentiableAt ℝ w' y ∧
      (modZ ℓ δ h0 hmono (glLength a)).vfn (glueZ ℓ δ h0 hmono hβ (glLength a) (glTwist a) m
        (crGlue hℓ δ h0 hmono hβ Dx Dy a m (p, h))) (Neck.shT (-glLength a) (-glTwist a) y) =
          dbarAt (fun z => Dy.J (p, z)) w' y := by
  intro w'
  set R := glLength a
  set ϑ := glTwist a
  have hw : ∀ y, w' y = (Dx.cylMap T c p + G) (y + (R, ϑ)) := fun y => by
    have h1 := hm.cylMap_eq T c R 0 y
    simp only [Int.cast_zero, sub_zero] at h1
    exact congrArg (· + G (y + (R, ϑ))) h1
  refine ⟨hw, ?_⟩
  -- `w` is periodic
  have hwper : ∀ (n : ℤ) (y : ℝ × ℝ), (Dx.cylMap T c p + G) (y + (0, (n : ℝ))) = (Dx.cylMap T c p + G) y := fun n y => by
    have h1 : Function.Periodic (fun t => G (y.1, t)) 1 := hper y.1
    have h2 := h1.int_mul n y.2
    have h3 : ∀ {u v u' v' : Tgt ι}, u = u' → v = v' → u + v = u' + v' := fun h h' => by rw [h, h']
    refine h3 (Prod.ext ?_ ?_) ?_
    · simp [CRData.cylMap]
    · exact Dx.q_add_int p y.2 n
    · rw [show y + ((0 : ℝ), (n : ℝ)) = (y.1, y.2 + n) from Prod.ext (by simp) rfl]
      simpa using h2
  have h1 := glueZ_crGlue hℓ hβ ha ha' hm hq c h (hG.mono (Set.prod_mono subset_rfl (subset_univ _))) hh
  filter_upwards [(measurePreserving_shT (-R) (-ϑ)).quasiMeasurePreserving.ae h1] with y e hy
  have hy' : (Neck.shT (-R) (-ϑ) y).1 ∈ Ioo 0 R := by
    simp only [Neck.shT, mem_Ioo] at hy ⊢; constructor <;> linarith [hy.1, hy.2]
  obtain ⟨d1, d2⟩ := e hy'
  obtain ⟨n, hn⟩ := rot_int (-ϑ) y.2
  have e1 : Neck.shT (-R) (-ϑ) y = y + (R, ϑ + n) := by
    refine Prod.ext ?_ ?_
    · simp only [Neck.shT, Prod.fst_add]; ring
    · simp only [Neck.shT, Prod.snd_add]; rw [hn]; ring
  have e2 : w' = fun y => (Dx.cylMap T c p + G) (y + (R, ϑ + n)) := funext fun y => by
    rw [hw, ← hwper n (y + (R, ϑ)), add_assoc]; simp
  rw [e1] at d1 d2 ⊢
  refine ⟨?_, d2.trans ?_⟩
  · rw [e2, differentiableAt_comp_add_right]; exact d1
  · rw [e2, dbarAt_comp_add]
    exact congrArg (fun J => dbarAt J _ _) (funext fun z => hm.J_eq z)

end Identity

end SFT.Orbit
