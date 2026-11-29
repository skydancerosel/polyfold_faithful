import GWMemoir.Cor255Emb
import GWMemoir.Embed257Class

/-!
# The noded version of the corollary after Theorem 2.55, away from the nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, pp. 57–58.

**Statement in the memoir.**  After the corollary of Theorem 2.55 the memoir states the version
needed for noded surfaces: for disk pairs `(D_x, D_y)`, `(D_x', D_y')`, a smooth `b(a, v)` with
`b(0, v) = 0`, and a core-smooth family of holomorphic embeddings
`φ_(a,v) : Z_a(-h) → Z'_{b(a,v)}`, the map `Φ(a, v, ξ) = η`, `η` the solution of
`⊕_a(η) = ⊕'_{b(a,v)}(ξ) ∘ φ_(a,v)` and `⊖_a(η) = 0`, is sc-smooth (Theorem 2.57, proved in
Appendix 5.1).  The data and `Φ` are `tr257_Data` and `tr257_Φ` of `GWMemoir.Trans257Data`, in the
cylinder coordinates `[s, t]` of `D_x` (the `+` coordinates, `Fp`).

**What is formalized here: the version on compact sets away from the nodes.**  Near the
boundary of `D_x`, at a fixed distance from the node, the glued maps do not see the gluing: for a
compact `K` in the window `(0, 1) × (0, 1)` of the `+` coordinates, mapped by every
`φ_(a,v)` into the window, `⊕'_b(ξ) ∘ φ_(a,v) = c + ξ⁺ ∘ φ⁺_(a,v)` on `K`, where `c` is the
asymptotic constant of `ξ` (the cut-off `β'_b` is `1` there and the window lies in `Z'_b`, since
`R(b) > 4`).  So on `K` the noded statement is the corollary for embeddings without compact
support, with the parameter `(a, v)`:

* **`memoir_corollary_2_55_noded_window`**: `Ψ(a, v, ξ) = ξ⁺ ∘ φ⁺_(a,v)|K`, `H^{3+m,δ_m}` on `D_x'` to
  `H^{3+m}(K)`, is sc-smooth on `B ⊕ E'` for every open set `B` of parameters of the data with
  the window conditions (`c255_NodeWindow`); and for every representative `U` of
  `⊕'_{b(a,v)}(ξ)` (`b ≠ 0`) one has `c + Ψ(a, v, ξ) = U ∘ φ_(a,v)` almost everywhere on `K`, the
  part of the right-hand side of the equation for `Φ` on `K`.  For `a = 0` the second statement is
  `Ψ = ξ⁺ ∘ φ⁺_(0,v)` on `K`, the `+` part of `Φ(0, v, ξ) = (ξ⁺ ∘ φ⁺_{0,v}, ξ⁻ ∘ φ⁻_{0,v})`
  (Memoir p. 136) there.

**How we read the data.**  As in `GWMemoir.Trans257Data`; in addition the embeddings have
nonvanishing complex derivative on the window (`deriv_ne`; a holomorphic embedding is an
immersion), and the window conditions ask that `K ⊂ T'`, `φ_(a,v)(T') ⊂ T` for open `T, T'` in
`(0, 1) × (0, 1)`, for the parameters in `B`, so that the circle coordinate stays away from the
seam `t ∈ ℤ` of the strip coordinates.

**What is not formalized here.**  The behaviour near the nodes, where `φ_(a,v)` is not close to a
compactly supported perturbation and the gluing parameter enters (Appendix 5.1, Theorem 5.1); for
that part Theorem 2.57 is formalized for translation-rotation families (`GWMemoir.Trans257`,
`GWMemoir.Embed257Loc`).

**Proof.**  The disc chart `ι` of `GWMemoir.Reparam255DiscSpace` carries the window into the band
`ℝ × (-2, 2)`, and `φ̂_(a,v) = κ ∘ φ⁺_(a,v) ∘ ι` is a family as in `c255_EmbFamily` with parameter
`(a, v)` (`c255_nodeFam`): smooth by core-smoothness, injective since `φ⁺` is injective modulo
`i ℤ` and the window has width `< 1` in `t`, with invertible derivative since its complex derivative
does not vanish.  Then `Ψ` is the family of `GWMemoir.Cor255Emb` after the sc-operator
`ξ ↦ ξ⁺|T` (`c255_resP`).  The identity with `⊕'_b(ξ) ∘ φ` uses the representative
`c χ_Z + β'_b u + (1 - β'_b) τ v` of `⊕'_b(ξ)` (`tr257_phi_fst`, `tr257_val_glue`) and the change
of variables of `φ̂` on `K`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (δ_nonneg Zs famMap famDom IsScFam scPair scHalfPos scHalfPosOff qP qN
  qZ Phi glLength glTwist IsCutoff βa chiZ chiZ_one four_lt_glLength two_le_glLength rot
  rot_of_mem memLo vanishHOff scCylOff)
open GWMemoir.Neck.Trans257 (tr257_Data tr257_stripP tr257_cylMap tr257_phi_fst tr257_val_glue
  tr257_ae_of_mk_eq em257_stripP_open_convex)
open GWMemoir.Reparam255 GWMemoir.Reparam255Disc

noncomputable section

namespace GWMemoir.Cor255

/-! ## 1. Change of coordinates -/

/-- A map of the plane given by `F : ℂ → ℂ`, in real coordinates. -/
def c255_lift (F : ℂ → ℂ) (y : ℝ × ℝ) : ℝ × ℝ :=
  Complex.equivRealProdCLM (F (Complex.equivRealProdCLM.symm y))

lemma c255_lift_eq (F : ℂ → ℂ) (y : ℝ × ℝ) :
    c255_lift F y = ((F (y.1 + y.2 * Complex.I)).re, (F (y.1 + y.2 * Complex.I)).im) := by
  simp [c255_lift, Complex.equivRealProdCLM_symm_apply]

/-- On points whose image has circle coordinate in `(0, 1]`, the lift is the map of cylinders. -/
lemma c255_cylMap_eq (F : ℂ → ℂ) {y : ℝ × ℝ} (hy : (c255_lift F y).2 ∈ Ioc (0 : ℝ) 1) :
    tr257_cylMap F y = c255_lift F y := by
  rw [c255_lift_eq] at hy ⊢
  simp only [tr257_cylMap]
  rw [rot_of_mem hy]

lemma c255_measurableSet_pre {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    MeasurableSet (rpD_ι ⁻¹' S) :=
  rpD_contDiff_ι.continuous.measurable hS

lemma c255_mem_pre_κ {S : Set (ℝ × ℝ)} {y : ℝ × ℝ} : y ∈ rpD_κ ⁻¹' (rpD_ι ⁻¹' S) ↔ y ∈ S := by
  simp [rpD_ι_κ]

lemma c255_image_κ (S : Set (ℝ × ℝ)) : rpD_κ '' S = rpD_ι ⁻¹' S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨rpD_ι x, hx, rpD_κ_ι x⟩

/-- `ι` carries an a.e. statement on `ι⁻¹(S)` to one on `S`. -/
lemma c255_ae_ι {S : Set (ℝ × ℝ)} {Q : ℝ × ℝ → Prop}
    (h : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ rpD_ι ⁻¹' S → Q (rpD_ι x)) :
    ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), y ∈ S → Q y := by
  refine rpD_ae_transfer rpD_ι (rpD_contDiff_ι.differentiable (by simp)) (fun y hy => ?_) h
  refine ⟨rpD_κ y, fun h' => hy fun hyS => ?_, rpD_ι_κ y⟩
  have := h' (by simpa using hyS)
  rwa [rpD_ι_κ] at this

lemma c255_window_band {S : Set (ℝ × ℝ)} (hS : S ⊆ Ioo 0 1 ×ˢ Ioo 0 1) :
    rpD_ι ⁻¹' S ⊆ c255_band := fun x hx => by
  obtain ⟨-, h1, h2⟩ := hS hx
  simp only [rpD_ι] at h1 h2
  constructor <;> linarith

/-- An injective `(ℝ × ℝ)`-endomorphism has nonzero determinant. -/
lemma c255_det_ne_of_injective (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (h : Function.Injective A) :
    A.det ≠ 0 := by
  have hu : IsUnit (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :=
    (LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 h)
  exact ((LinearMap.isUnit_iff_isUnit_det _).1 hu).ne_zero

/-! ## 2. Composition with an embedding: a.e. statements -/

section AeComp

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {V : Set W} {O O' K : Set (ℝ × ℝ)} {φ : W × (ℝ × ℝ) → ℝ × ℝ}

/-- **A `cyl`-a.e. statement holds at `ι(φ_v(x))` for a.e. `x ∈ K`** (the change of variables of
`φ_v` on `K`). -/
theorem c255_ae_comp (hF : c255_EmbFamily V O O' φ) (C : c255_Cut O' K) {v : W} (hv : v ∈ V)
    {P : ℝ × ℝ → Prop} (hP : ∀ᵐ y ∂cyl, P y) :
    ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ K → P (rpD_ι (φ (v, x))) := by
  set D := rp255_cc (c255_isCompact_Kt C) (c255_Kt_sub C hF.sub_O') (c255_cond (C := C) hF hv)
  have h1 := ae_of_ae_map D.continuous_ψ.aemeasurable (D.ν_ac hP)
  rw [ae_restrict_iff' D.measurableSet_K] at h1
  refine rpD_ae_transfer rpD_κ (rpD_contDiff_κ.differentiable (by simp)) (fun x hx => ?_) h1
  refine ⟨rpD_ι x, fun h' => hx fun hxK => ?_, rpD_κ_ι x⟩
  have hx1 : x ∈ C.K₁ := C.sub_K hxK
  have := h' ⟨x, hx1, rfl⟩
  change P (c255_ψ C φ v (rpD_ι x)) at this
  rwa [c255_ψ_ι v hx1] at this

end AeComp

/-! ## 3. The window conditions and the transported family -/

section Window

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The window conditions** for the data `D` of Theorem 2.57 on the `+` side: an open set `B`
of parameters, open windows `T, T' ⊆ (0, 1) × (0, 1)` in the `+` coordinates, a compact
`K ⊆ T'`, `φ⁺_(a,v)(T') ⊆ T`, and the complex derivative of `φ⁺_(a,v)` does not vanish on `T'`. -/
structure c255_NodeWindow (D : tr257_Data W) (B : Set (ℂ × W)) (T T' K : Set (ℝ × ℝ)) : Prop where
  isOpen_B : IsOpen B
  sub_dom : B ⊆ D.dom
  isOpen_T : IsOpen T
  isOpen_T' : IsOpen T'
  sub_T : T ⊆ Ioo 0 1 ×ˢ Ioo 0 1
  sub_T' : T' ⊆ Ioo 0 1 ×ˢ Ioo 0 1
  isCompact_K : IsCompact K
  sub_K : K ⊆ T'
  maps : ∀ p ∈ B, ∀ y ∈ T', c255_lift (D.Fp p) y ∈ T
  deriv_ne : ∀ p ∈ B, ∀ y ∈ T', deriv (D.Fp p) (Complex.equivRealProdCLM.symm y) ≠ 0

/-- `φ̂_(a,v) = κ ∘ φ⁺_(a,v) ∘ ι`, the family in the disc chart. -/
def c255_φn (D : tr257_Data W) (z : (ℂ × W) × (ℝ × ℝ)) : ℝ × ℝ :=
  rpD_κ (c255_lift (D.Fp z.1) (rpD_ι z.2))

variable {D : tr257_Data W} {B : Set (ℂ × W)} {T T' K : Set (ℝ × ℝ)}

lemma c255_ι_φn (p : ℂ × W) (x : ℝ × ℝ) :
    rpD_ι (c255_φn D (p, x)) = c255_lift (D.Fp p) (rpD_ι x) := by
  simp [c255_φn]

/-- Points of the window lie in the strip of `Z_a`. -/
lemma c255_mem_stripP (hN : c255_NodeWindow D B T T' K) {p : ℂ × W} (hp : p ∈ B) {y : ℝ × ℝ}
    (hy : y ∈ T') : Complex.equivRealProdCLM.symm y ∈ tr257_stripP p.1 := by
  obtain ⟨⟨h1, h2⟩, -⟩ := hN.sub_T' hy
  have hre : (Complex.equivRealProdCLM.symm y).re = y.1 := by
    simp [Complex.equivRealProdCLM_symm_apply]
  refine ⟨by rw [hre]; exact h1, ?_⟩
  by_cases ha : p.1 = 0
  · exact Or.inl ha
  · right
    have hp2 : ‖p.1‖ < 1 / 2 := lt_of_lt_of_le (hN.sub_dom hp).1 D.ε_le
    rw [hre]
    linarith [four_lt_glLength ha hp2]

/-- **The transported family satisfies the hypotheses of the corollary**, with parameter
`(a, v) ∈ B`. -/
theorem c255_nodeFam (hN : c255_NodeWindow D B T T' K) :
    c255_EmbFamily B (rpD_ι ⁻¹' T) (rpD_ι ⁻¹' T') (c255_φn D) where
  isOpen := hN.isOpen_B
  isOpen_O := hN.isOpen_T.preimage rpD_contDiff_ι.continuous
  isOpen_O' := hN.isOpen_T'.preimage rpD_contDiff_ι.continuous
  sub_O := c255_window_band hN.sub_T
  sub_O' := c255_window_band hN.sub_T'
  smooth := by
    have hg : ContDiff ℝ ∞ fun z : (ℂ × W) × (ℝ × ℝ) =>
        (z.1, Complex.equivRealProdCLM.symm (rpD_ι z.2)) :=
      contDiff_fst.prodMk (Complex.equivRealProdCLM.symm.contDiff.comp
        (rpD_contDiff_ι.comp contDiff_snd))
    have hm : MapsTo (fun z : (ℂ × W) × (ℝ × ℝ) =>
        (z.1, Complex.equivRealProdCLM.symm (rpD_ι z.2))) (B ×ˢ (rpD_ι ⁻¹' T'))
        {q : (ℂ × W) × ℂ | q.1 ∈ D.dom ∧ q.2 ∈ tr257_stripP q.1.1} := fun z hz =>
      ⟨hN.sub_dom hz.1, c255_mem_stripP hN hz.1 hz.2⟩
    exact rpD_contDiff_κ.comp_contDiffOn (Complex.equivRealProdCLM.contDiff.comp_contDiffOn
      (D.Fp_smooth.comp hg.contDiffOn hm))
  mapsTo p hp x hx := by
    change rpD_ι (c255_φn D (p, x)) ∈ T
    rw [c255_ι_φn]
    exact hN.maps p hp _ hx
  injOn p hp x₁ h₁ x₂ h₂ he := by
    have e1 : c255_lift (D.Fp p) (rpD_ι x₁) = c255_lift (D.Fp p) (rpD_ι x₂) := by
      have := congrArg rpD_ι he
      simpa only [c255_ι_φn] using this
    have e2 : D.Fp p (Complex.equivRealProdCLM.symm (rpD_ι x₁)) =
        D.Fp p (Complex.equivRealProdCLM.symm (rpD_ι x₂)) :=
      Complex.equivRealProdCLM.injective e1
    obtain ⟨k, hk⟩ := D.Fp_inj p (hN.sub_dom hp) _ (c255_mem_stripP hN hp h₁) _
      (c255_mem_stripP hN hp h₂) ⟨0, by rw [e2]; simp⟩
    have hi := congrArg Complex.im hk
    simp only [Complex.equivRealProdCLM_symm_apply, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.intCast_re,
      Complex.intCast_im] at hi
    obtain ⟨-, ha1, ha2⟩ := hN.sub_T' (show rpD_ι x₁ ∈ T' from h₁)
    obtain ⟨-, hb1, hb2⟩ := hN.sub_T' (show rpD_ι x₂ ∈ T' from h₂)
    have hk0 : k = 0 := by
      have hl : (-1 : ℝ) < k := by nlinarith
      have hu : (k : ℝ) < 1 := by nlinarith
      have hl' : -1 < k := by exact_mod_cast hl
      have hu' : k < 1 := by exact_mod_cast hu
      omega
    rw [hk0] at hk
    simp only [Int.cast_zero, zero_mul, add_zero] at hk
    have := congrArg rpD_κ (Complex.equivRealProdCLM.symm.injective hk)
    simpa only [rpD_κ_ι] using this
  det_ne p hp x hx := by
    have hz := c255_mem_stripP hN hp hx
    have hdiff : DifferentiableAt ℂ (D.Fp p) (Complex.equivRealProdCLM.symm (rpD_ι x)) :=
      ((D.Fp_holo p (hN.sub_dom hp)).differentiableAt
        ((em257_stripP_open_convex p.1).1.mem_nhds hz))
    set z := Complex.equivRealProdCLM.symm (rpD_ι x)
    set F' := deriv (D.Fp p) z
    have hF : HasFDerivAt (D.Fp p)
        ((ContinuousLinearMap.toSpanSingleton ℂ F').restrictScalars ℝ) z :=
      hdiff.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    set N : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
      (((ContinuousLinearMap.toSpanSingleton ℂ F').restrictScalars ℝ).comp
        (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ))
    have hι := (rpD_contDiff_ι.differentiable (by simp) x).hasFDerivAt
    have hκ := (rpD_contDiff_κ.differentiable (by simp)
      (c255_lift (D.Fp p) (rpD_ι x))).hasFDerivAt
    have hall : HasFDerivAt (fun y => c255_φn D (p, y))
        (((fderiv ℝ rpD_κ (c255_lift (D.Fp p) (rpD_ι x))).comp N).comp (fderiv ℝ rpD_ι x)) x := by
      have h1 := hκ.comp x ((Complex.equivRealProdCLM.hasFDerivAt).comp x
        (hF.comp x ((Complex.equivRealProdCLM.symm.hasFDerivAt).comp x hι)))
      exact h1
    rw [hall.fderiv, c255_det_comp, c255_det_comp]
    refine mul_ne_zero (mul_ne_zero
      (rp255_det_ne_zero rpD_contDiff_κ rpD_contDiff_ι rpD_ι_κ _) ?_)
      (rp255_det_ne_zero rpD_contDiff_ι rpD_contDiff_κ rpD_κ_ι _)
    refine c255_det_ne_of_injective N fun w₁ w₂ hw => ?_
    have h3 : (Complex.equivRealProdCLM.symm w₁) * F' = (Complex.equivRealProdCLM.symm w₂) * F' :=
      Complex.equivRealProdCLM.injective hw
    exact Complex.equivRealProdCLM.symm.injective (mul_right_cancel₀ (hN.deriv_ne p hp _ hx) h3)

lemma c255_isCompact_preK (hN : c255_NodeWindow D B T T' K) :
    IsCompact (rpD_ι ⁻¹' K) := by
  rw [← c255_image_κ]
  exact hN.isCompact_K.image rpD_contDiff_κ.continuous

lemma c255_preK_sub (hN : c255_NodeWindow D B T T' K) : rpD_ι ⁻¹' K ⊆ rpD_ι ⁻¹' T' :=
  preimage_mono hN.sub_K

end Window

/-! ## 4. The restriction `ξ ↦ ξ⁺|T` -/

section Res

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The projection `E' → H^{3+m,δ_m}(ℝ⁺ × S¹)`, `(c, ξ⁺, ξ⁻) ↦ ξ⁺`. -/
def c255_prP : ScOperator (scPair δ h0 hmono) (scHalfPosOff 3 δ h0 hmono) where
  lvl m := GWMemoir.Neck.prP δ h0 hmono m
  incl_comm _ _ := rfl

/-- **The restriction `H^{3+m,δ_m}(ℝ⁺ × S¹) → H^{3+m}(T)`**, for `T` in the half-cylinder,
`T` in the cylinder coordinates (`ι⁻¹(T)` in the disc chart). -/
def c255_resP {T : Set (ℝ × ℝ)} (hT : ∀ y ∈ T, 0 < y.1) (hTm : MeasurableSet T) :
    ScOperator (scHalfPosOff 3 δ h0 hmono)
      (rpD_Hon 3 δ h0 hmono (rpD_ι ⁻¹' T) (c255_measurableSet_pre hTm)) where
  lvl m := ((scCylOff 3 δ h0 hmono).levelSub
      (vanishHOff 3 δ h0 hmono (Ioi 0) measurableSet_Ioi) m).liftQL
    ((Zs δ h0 hmono 3).levelSub (rpD_van 3 δ h0 hmono (rpD_ι ⁻¹' T)
      (c255_measurableSet_pre hTm)) m).mkQL fun u hu => by
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    rw [rpD_mem_levelSub]
    filter_upwards [memLo.1 hu] with y hy hyT
    exact hy (hT y (c255_mem_pre_κ.1 hyT))
  incl_comm m x := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    rfl

lemma c255_resP_qP {T : Set (ℝ × ℝ)} (hT : ∀ y ∈ T, 0 < y.1) (hTm : MeasurableSet T)
    (u : H (3 + 0) (δ_nonneg δ h0 hmono 0)) :
    c255_resP δ h0 hmono hT hTm 0 (qP δ h0 hmono 0 u) =
      rpD_mk 3 δ h0 hmono (rpD_ι ⁻¹' T) (c255_measurableSet_pre hTm) 0 u := rfl

end Res

/-! ## 5. The noded version -/

section Main

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

lemma c255_T_pos {T : Set (ℝ × ℝ)} (hT : T ⊆ Ioo 0 1 ×ˢ Ioo 0 1) : ∀ y ∈ T, 0 < y.1 :=
  fun _ hy => (hT hy).1.1

open Classical in
/-- **The map `Ψ(a, v, ξ) = ξ⁺ ∘ φ⁺_(a,v)|K`** on `B ⊕ E'`, with values in `H^{3+m}(K)`
(`K` in the `+` coordinates; `0` if the window conditions do not hold). -/
def c255_Ψnode (D : tr257_Data W) (B : Set (ℂ × W)) (T T' K : Set (ℝ × ℝ))
    (hTm : MeasurableSet T) (hKm : MeasurableSet K) :
    ((ScBanach.const (ℂ × W)).prod (scPair δ h0 hmono)) 0 →
      (rpD_Hon 3 δ h0 hmono (rpD_ι ⁻¹' K) (c255_measurableSet_pre hKm)) 0 :=
  if h : c255_NodeWindow D B T T' K then
    famMap fun p => (ScOperator.id _).comp
      ((c255_TD (c255_nodeFam h) (c255_cut (c255_nodeFam h).isOpen_O' (c255_isCompact_preK h)
          (c255_preK_sub h)) 3 δ h0 hmono (c255_measurableSet_pre hTm)
          (c255_measurableSet_pre hKm) p).comp
        ((c255_resP δ h0 hmono (c255_T_pos h.sub_T) hTm).comp (c255_prP δ h0 hmono)))
  else fun _ => 0

variable {β' : ℝ → ℝ}
variable {D : tr257_Data W} {B : Set (ℂ × W)} {T T' K : Set (ℝ × ℝ)}

/-- **The noded version of the corollary after Theorem 2.55, away from the nodes**
(HWZ, *Applications of Polyfold Theory I*, pp. 57–58), for the data `D` of Theorem 2.57 with the
window conditions on `B`, `T`, `T'`, `K` (module docstring):

1. `Ψ(a, v, ξ) = ξ⁺ ∘ φ⁺_(a,v)|K` is sc-smooth on `B ⊕ E'`;
2. for every representative `u` of `ξ⁺`, `Ψ(a, v, ξ) = [w]` with `w = u ∘ φ_(a,v)` a.e. on `K`
   (`φ_(a,v)` in the cylinder coordinates, `tr257_cylMap`);
3. for `b = b(a, v) ≠ 0` and every representative `U` of `⊕'_b(ξ) ∈ H³(Z'_b)` (cut-off `β'`),
   `c + u ∘ φ_(a,v) = U ∘ φ_(a,v)` a.e. on `K`, `c` the asymptotic constant of `ξ`: on `K`,
   `Ψ(a, v, ξ)` is `⊕'_b(ξ) ∘ φ_(a,v) - c`. -/
theorem memoir_corollary_2_55_noded_window (hβ' : IsCutoff β') (hN : c255_NodeWindow D B T T' K)
    (hTm : MeasurableSet T) (hKm : MeasurableSet K) :
    IsScSmooth (famDom (scPair δ h0 hmono) B) (c255_Ψnode δ h0 hmono D B T T' K hTm hKm) ∧
      ∀ q ∈ famDom (scPair δ h0 hmono) B, ∀ u : H (3 + 0) (δ_nonneg δ h0 hmono 0),
        qP δ h0 hmono 0 u = q.2.2.1 →
        (∃ w : (Zs δ h0 hmono 3) 0,
          c255_Ψnode δ h0 hmono D B T T' K hTm hKm q =
            rpD_mk 3 δ h0 hmono (rpD_ι ⁻¹' K) (c255_measurableSet_pre hKm) 0 w ∧
          ∀ᵐ y ∂(volume.restrict K),
            valCLM _ _ w y = valCLM _ _ u (tr257_cylMap (D.Fp q.1) y)) ∧
        ∀ (hb : D.b q.1 ≠ 0) (hb2 : ‖D.b q.1‖ < 1 / 2) (U : H (3 + 0) (δ_nonneg δ h0 hmono 0)),
          qZ δ h0 hmono (R := glLength (D.b q.1)) 0 U =
            (Phi δ h0 hmono hβ' (two_le_glLength hb hb2) (glTwist (D.b q.1)) 0 q.2).1 →
          ∀ᵐ y ∂(volume.restrict K),
            q.2.1 + valCLM _ _ u (tr257_cylMap (D.Fp q.1) y) =
              valCLM _ _ U (tr257_cylMap (D.Fp q.1) y) := by
  have hF := c255_nodeFam hN
  set C := c255_cut hF.isOpen_O' (c255_isCompact_preK hN) (c255_preK_sub hN)
  have e : c255_Ψnode δ h0 hmono D B T T' K hTm hKm = famMap fun p => (ScOperator.id _).comp
      ((c255_TD hF C 3 δ h0 hmono (c255_measurableSet_pre hTm) (c255_measurableSet_pre hKm) p).comp
        ((c255_resP δ h0 hmono (c255_T_pos hN.sub_T) hTm).comp (c255_prP δ h0 hmono))) := by
    rw [c255_Ψnode, dif_pos hN]
  have hKm' : MeasurableSet K := hKm
  -- on `K`, the cylinder map is the lift
  have hcyl : ∀ p ∈ B, ∀ y ∈ K, tr257_cylMap (D.Fp p) y = c255_lift (D.Fp p) y := fun p hp y hy =>
    c255_cylMap_eq _ (by
      obtain ⟨-, h1, h2⟩ := hN.sub_T (hN.maps p hp y (hN.sub_K hy))
      exact ⟨h1, h2.le⟩)
  rw [e]
  refine ⟨fun k => ((c255_isScFam_TD hF C 3 δ h0 hmono _ _ k).sandwich _ _).isSck hN.isOpen_B,
    fun q hq u hu => ⟨?_, ?_⟩⟩
  · refine ⟨c255_T hF C 3 δ h0 hmono q.1 0 u, ?_, ?_⟩
    · change c255_TD hF C 3 δ h0 hmono _ _ q.1 0
        (c255_resP δ h0 hmono (c255_T_pos hN.sub_T) hTm 0 q.2.2.1) = _
      rw [← hu, c255_resP_qP]
      exact c255_TD_mk hF C 3 δ h0 hmono _ _ hq 0 u
    · have h1 := c255_coeFn_T_disc (hF := hF) (C := C) (h0 := h0) (hmono := hmono)
        (c255_preK_sub hN) hq 0 u
      have h2 := c255_ae_ι (S := K) (Q := fun y => valCLM _ _ (c255_T hF C 3 δ h0 hmono q.1 0 u) y =
        valCLM _ _ u (c255_lift (D.Fp q.1) y)) (by
          filter_upwards [h1] with x hx hxK
          rw [hx hxK, c255_ι_φn])
      rw [ae_restrict_iff' hKm']
      filter_upwards [h2] with y hy hyK
      rw [hy hyK, hcyl q.1 hq y hyK]
  · intro hb hb2 U hU
    set R := glLength (D.b q.1)
    have hR4 : 4 < R := four_lt_glLength hb hb2
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ q.2.2.2
    have hv' : qN δ h0 hmono 0 v = q.2.2.2 := hv
    have hξ : q.2 = (q.2.1, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v) :=
      Prod.ext rfl (Prod.ext hu.symm hv'.symm)
    rw [hξ] at hU
    have hU2 := hU.trans (tr257_phi_fst (δ := δ) (h0 := h0) (hmono := hmono) hβ'
      (two_le_glLength hb hb2) (glTwist (D.b q.1)) q.2.1 u v)
    have hae := tr257_ae_of_mk_eq hU2
    have hval := tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ' R R (glTwist (D.b q.1))
      q.2.1 u v
    -- on the window `(0, 1) × S¹`, `U = c + u`
    have hP : ∀ᵐ x ∂cyl, x.1 ∈ Ioo (0 : ℝ) 1 →
        q.2.1 + valCLM _ _ u x = valCLM _ _ U x := by
      filter_upwards [hae, hval] with x h1 h2 hx
      rw [h1 ⟨hx.1, by linarith [hx.2]⟩, h2, chiZ_one ⟨hx.1.le, by linarith [hx.2]⟩]
      have hβ1 : βa β' R x.1 = 1 := hβ'.one_of_le _ (by linarith [hx.2])
      rw [hβ1]
      ring
    have h1 := c255_ae_comp hF C hq hP
    have h2 := c255_ae_ι (S := K) (Q := fun y => (c255_lift (D.Fp q.1) y).1 ∈ Ioo (0 : ℝ) 1 →
        q.2.1 + valCLM _ _ u (c255_lift (D.Fp q.1) y) =
          valCLM _ _ U (c255_lift (D.Fp q.1) y)) (by
      filter_upwards [h1] with x hx hxK
      have := hx hxK
      rwa [c255_ι_φn] at this)
    rw [ae_restrict_iff' hKm']
    filter_upwards [h2] with y hy hyK
    rw [hcyl q.1 hq y hyK]
    exact hy hyK (hN.sub_T (hN.maps q.1 hq y (hN.sub_K hyK))).1

end Main

/-! ## 6. A witness: the rotation family -/

section Witness

/-- The parameters `|a| < 1/2`, `|v| < 1/8`. -/
def c255_rotB : Set (ℂ × ℝ) := {p | ‖p.1‖ < 1 / 2 ∧ p.2 ∈ Ioo (-1 / 8 : ℝ) (1 / 8)}

/-- The windows and the compact set, in the `+` coordinates. -/
def c255_rotT : Set (ℝ × ℝ) := Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ Ioo (1 / 8 : ℝ) (7 / 8)
def c255_rotT' : Set (ℝ × ℝ) := Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Ioo (1 / 4 : ℝ) (3 / 4)
def c255_rotK : Set (ℝ × ℝ) := Icc (3 / 8 : ℝ) (5 / 8) ×ˢ Icc (3 / 8 : ℝ) (5 / 8)

/-- **The window conditions hold for the rotations** `φ_(a,v)(s, t) = (s, t + v)` of
`tr257_rotData`, for `|v| < 1/8`. -/
theorem c255_rotWindow :
    c255_NodeWindow GWMemoir.Neck.Trans257.tr257_rotData c255_rotB c255_rotT c255_rotT'
      c255_rotK where
  isOpen_B := (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    (isOpen_Ioo.preimage continuous_snd)
  sub_dom _ hp := ⟨hp.1, mem_univ _⟩
  isOpen_T := isOpen_Ioo.prod isOpen_Ioo
  isOpen_T' := isOpen_Ioo.prod isOpen_Ioo
  sub_T := prod_mono (Ioo_subset_Ioo (by norm_num) (by norm_num))
    (Ioo_subset_Ioo (by norm_num) (by norm_num))
  sub_T' := prod_mono (Ioo_subset_Ioo (by norm_num) (by norm_num))
    (Ioo_subset_Ioo (by norm_num) (by norm_num))
  isCompact_K := isCompact_Icc.prod isCompact_Icc
  sub_K := prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num))
    (Icc_subset_Ioo (by norm_num) (by norm_num))
  maps p hp y hy := by
    obtain ⟨-, hv1, hv2⟩ := hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hy
    rw [c255_lift_eq]
    change (((y.1 : ℂ) + (y.2 : ℂ) * Complex.I + (p.2 : ℂ) * Complex.I).re,
      ((y.1 : ℂ) + (y.2 : ℂ) * Complex.I + (p.2 : ℂ) * Complex.I).im) ∈ c255_rotT
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  deriv_ne p _ y _ := by
    change deriv (fun z : ℂ => z + (p.2 : ℂ) * Complex.I) _ ≠ 0
    rw [deriv_add_const, deriv_id'']
    exact one_ne_zero

/-- The noded version applies to the rotations, with `δ_m = m + 1` and the standard cut-off. -/
example : IsScSmooth (famDom (scPair (fun m : ℕ => (m : ℝ) + 1) (by positivity)
      (fun i j h => by simp only; exact_mod_cast Nat.add_lt_add_right h 1)) c255_rotB)
    (c255_Ψnode (fun m : ℕ => (m : ℝ) + 1) (by positivity)
      (fun i j h => by simp only; exact_mod_cast Nat.add_lt_add_right h 1)
      GWMemoir.Neck.Trans257.tr257_rotData c255_rotB c255_rotT c255_rotT' c255_rotK
      (isOpen_Ioo.prod isOpen_Ioo).measurableSet
      (isCompact_Icc.prod isCompact_Icc).isClosed.measurableSet) :=
  (memoir_corollary_2_55_noded_window _ _ _ GWMemoir.Neck.isCutoff_stdCutoff c255_rotWindow _ _).1

end Witness

end GWMemoir.Cor255
