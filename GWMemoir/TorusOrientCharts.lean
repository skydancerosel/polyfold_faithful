import GWMemoir.TorusOrientBase

/-!
# Orientations through a ray of `Λ^max ker T₀`, in a chart where the section is linear

A strong bundle chart `c` with `R = id` on an open `U` in which a section `f` reads `v ↦ T₀ v`,
for an sc-Fredholm `T` with `T₀` onto, and a family of sections `s_w` reading `v ↦ w`
(`IsAffChart`).  This is the situation of the one chart of `E₀ ◁ F` (`GWMemoir.TorusOrientBase`)
and of the descended translation charts of `E₀ / Λ'` (Memoir Theorem 1.12, p. 9).

* `orθ`: for a ray `θ` of `Λ^max ker T₀`, the orientation of `DET(f, y)` which induces `θ` on
  `ker T₀` (2021 pp. 701–702), read at a chart point of `c`.
* `push_orθ`: along the path `t ↦ φ⁻¹(v₀ + β(t)(v₁ − v₀))`, `β(t) = sin²(πt/2)`, with the
  sections `s_{−T₀ γ(t)}` and the constant stabilized kernels `ker T₀ × {0}`, the push-forward
  (2021 p. 224) carries `orθ θ` to `orθ θ`.
* `orTransfer_orθ`: the transfer of `orθ θ` to a second such chart is `orθ θ'`, `θ'` the image
  of `θ` under the tangent map of the transition on `ker T₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace GWMemoir

open Polyfold StrongBundle StrongRetr

namespace AffOrient

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- **A chart in which `f` is linear**: `R = id` on the open `U = O`, the section `f` reads
`v ↦ T₀ v`, and the sections `s_w` read `v ↦ w` (sc⁺ for smooth `w`). -/
structure IsAffChart (B : StrongBundle PX P) (f : X → Y) (c : StrongBundleChart PX P)
    (T : ScOperator c.φ.model.E c.F) (s : c.F 0 → X → Y) : Prop where
  isChart : B.IsChart c
  isSection_f : IsSection P f
  R_eq : ∀ p, c.R p = p
  isOpen_U : IsOpen c.U
  O_eq : c.φ.model.O = c.U
  principal_f : ∀ v ∈ c.U, c.principal f v = T 0 v
  isSection_s : ∀ w, IsSection P (s w)
  isScPlus_s : ∀ w ∈ c.F.smooth, B.IsScPlusSection (s w)
  principal_s : ∀ w, ∀ v ∈ c.U, c.principal (s w) v = w

/-- `ker T₀ ⊆ E₀`. -/
abbrev kerOp {E F : ScBanach} (T : ScOperator E F) : Submodule ℝ (E 0) :=
  LinearMap.ker ((T 0 : E 0 →L[ℝ] F 0) : E 0 →ₗ[ℝ] F 0)

variable {c : StrongBundleChart PX P} {T : ScOperator c.φ.model.E c.F} {s : c.F 0 → X → Y}

namespace IsAffChart

variable (hA : IsAffChart B f c T s)
include hA

theorem r_eq (u : c.φ.model.E 0) : r c.R u = u := by
  change (c.R (u, 0)).1 = u
  rw [hA.R_eq]

theorem mem_U {x : X} (hx : x ∈ c.φ.source) : c.φ x ∈ c.U :=
  hA.O_eq ▸ c.φ.mapsTo_model x hx

theorem mem_lvlSet {x : X} (hx : x ∈ c.φ.source) {z : c.φ.model.E 1}
    (hz : c.φ.model.E.toBase 1 z = c.φ x) : z ∈ c.φ.model.E.lvlSet c.U 1 := by
  change c.φ.model.E.toBase 1 z ∈ c.U
  rw [hz]; exact hA.mem_U hx

/-- `T_zO = E₀` in `c`. -/
theorem mem_T {x : X} (hx : x ∈ c.φ.source) (z : c.φ.model.E 1)
    (hz : c.φ.model.E.toBase 1 z = c.φ x) (v : c.φ.model.E 0) :
    v ∈ (chartPt c hA.isChart hx z hz).T := by
  have hdom := c.relOpen.isScDomain
  have hr : r c.R = id := funext hA.r_eq
  have hDr : scDeriv c.U (r c.R) z = ContinuousLinearMap.id ℝ (c.φ.model.E 0) := by
    rw [hr]
    exact scDeriv_eq_of_hasFDerivAt c.relOpen (isScSmooth_id hdom 1).isSc1 (hA.mem_lvlSet hx hz)
      (hasFDerivAt_id _)
  exact ⟨v, by rw [hDr]; rfl⟩

omit hA in
/-- `T₀` maps smooth points to smooth points. -/
theorem map_smooth {E F : ScBanach} (T : ScOperator E F) {x : E 0} (hx : x ∈ E.smooth) :
    T 0 x ∈ F.smooth :=
  F.mem_smooth_iff.2 fun m => by
    obtain ⟨y, hy⟩ := E.mem_smooth_iff.1 hx m
    exact ⟨T m y, by rw [T.toBase_comm, hy]⟩

/-- **In `c`, the linearization of a section reading `u ↦ T₀ u + w` is `T₀`.** -/
theorem linAt_eq {g : X → Y} {w : c.F 0} (hw : w ∈ c.F.smooth)
    (hg : ∀ u ∈ c.U, c.principal g u = T 0 u + w) {z : c.φ.model.E 1}
    (hz : z ∈ c.φ.model.E.lvlSet c.U 1) (v) :
    linAt c.U c.R (c.principal g) z v = T 0 (v : c.φ.model.E 0) := by
  have hdom := c.relOpen.isScDomain
  have hsm : IsScSmooth c.U fun u => T 0 u + w :=
    IsScSmooth.add hdom (T.isScSmooth hdom) (isScSmooth_const_of_mem_smooth hdom hw)
  have heq : EqOn (c.principal g ∘ r c.R) (fun u => T 0 u + w) c.U := fun u hu => by
    simp only [comp_apply, hA.r_eq]; exact hg u hu
  have hsm' : IsScSmooth c.U (c.principal g ∘ r c.R) := hsm.congr hdom fun u hu => (heq hu).symm
  have key : scDeriv c.U (c.principal g ∘ r c.R) z = T 0 := by
    rw [scDeriv_eq_of_eqOn_relOpen c.relOpen (hsm' 1).isSc1 (hsm 1).isSc1 subset_rfl subset_rfl
      heq hz]
    exact scDeriv_eq_of_hasFDerivAt c.relOpen (hsm 1).isSc1 hz ((T 0).hasFDerivAt.add_const w)
  rw [linAt_apply]
  exact congrArg (fun D : c.φ.model.E 0 →L[ℝ] c.F 0 => D (v : c.φ.model.E 0)) key

/-- The principal part of `f + s_w` is `u ↦ T₀ u + w`. -/
theorem principal_add (w : c.F 0) {u : c.φ.model.E 0} (hu : u ∈ c.U) :
    c.principal (sectionAdd P f (s w)) u = T 0 u + w := by
  rw [c.principal_sectionAdd hA.isSection_f (hA.isSection_s w)
    (hA.O_eq ▸ hu), hA.principal_f u hu, hA.principal_s w u hu]

/-! ### Linearizations with the values of `T₀`, and the orientation `orθ` -/

/-- **A linearization with the values of `T₀` is onto with kernel `ker T₀`**, for `T₀` onto. -/
theorem stab_spec (hTs : Surjective (T 0)) {x : X} (hx : x ∈ c.φ.source) (z : c.φ.model.E 1)
    (hz : c.φ.model.E.toBase 1 z = c.φ x)
    (L : ↥(chartPt c hA.isChart hx z hz).T →L[ℝ] ↥(chartPt c hA.isChart hx z hz).K)
    (hL : ∀ w, (L w : c.F 0) = T 0 (w : c.φ.model.E 0)) :
    Surjective L ∧ (LinearMap.ker (L : ↥(chartPt c hA.isChart hx z hz).T →ₗ[ℝ]
      ↥(chartPt c hA.isChart hx z hz).K)).map
      ((chartPt c hA.isChart hx z hz).T.subtypeL : ↥(chartPt c hA.isChart hx z hz).T →ₗ[ℝ]
        c.φ.model.E 0) = kerOp T := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hTs (k : c.F 0)
    exact ⟨⟨u, hA.mem_T hx z hz u⟩, Subtype.ext ((hL _).trans hu)⟩
  · ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h : ((L w : _) : c.F 0) = 0 := congrArg Subtype.val hw
      rw [hL] at h
      exact h
    · intro hv
      exact ⟨⟨v, hA.mem_T hx z hz v⟩, Subtype.ext ((hL _).trans hv), rfl⟩

/-- `−T₀ φ(y)` is smooth at a smooth point `y`. -/
theorem negT_smooth {y : X} (hy : y ∈ c.φ.source) (hs : y ∈ PX.smoothSet) :
    -(T 0 (c.φ y)) ∈ c.F.smooth :=
  c.F.smooth.neg_mem (map_smooth T ((MPolyfold.mem_smoothSet_iff c.isChart hy).1 hs))

/-- `(f + s_{−T₀ φ(y)})(y) = 0`. -/
theorem isZeroAt_neg {y : X} (hy : y ∈ c.φ.source) :
    IsZeroAt P (sectionAdd P f (s (-(T 0 (c.φ y))))) y := by
  rw [c.isZeroAt_iff (hA.isSection_f.sectionAdd (hA.isSection_s _)) hy,
    hA.principal_add _ (hA.mem_U hy), add_neg_cancel]

variable (hf : B.IsScFredholmSection f) (hTs : Surjective (T 0))

/-- The linearization `(f + s_{−T₀ φ(y)})'(y)` read at a chart point of `c`. -/
abbrev linθ {y : X} (hy : y ∈ c.φ.source) (z : c.φ.model.E 1)
    (hz : c.φ.model.E.toBase 1 z = c.φ y) (hs : y ∈ PX.smoothSet) :=
  (chartPt c hA.isChart hy z hz).stabT hf (hA.isScPlus_s _ (hA.negT_smooth hy hs))
    (hA.isZeroAt_neg hy)

theorem coe_linθ {y : X} (hy : y ∈ c.φ.source) (z : c.φ.model.E 1)
    (hz : c.φ.model.E.toBase 1 z = c.φ y) (hs : y ∈ PX.smoothSet) (w) :
    (hA.linθ hf hy z hz hs w : c.F 0) = T 0 (w : c.φ.model.E 0) := by
  rw [ChartPoint.coe_stabT]
  exact hA.linAt_eq (hA.negT_smooth hy hs) (fun u hu => hA.principal_add _ hu)
    (hA.mem_lvlSet hy hz) _

/-- **The orientation of `DET(f, y)` through a ray `θ` of `Λ^max ker T₀`** (2021 pp. 701–702:
`Λ^max ker L ≅ det L` for `L` onto), read at a chart point of `c`. -/
def orθ (θ : Module.Ray ℝ (maxPow (kerOp T))) {y : X} (hy : y ∈ c.φ.source)
    (z : c.φ.model.E 1) (hz : c.φ.model.E.toBase 1 z = c.φ y) (hs : y ∈ PX.smoothSet) :
    (chartPt c hA.isChart hy z hz).Or f hf :=
  ((chartPt c hA.isChart hy z hz).orKerEquiv hf
    ((chartPt c hA.isChart hy z hz).stabT_mem_linSet hf _ _ hs)
    (hA.stab_spec hTs hy z hz _ (hA.coe_linθ hf hy z hz hs)).1
    (hA.stab_spec hTs hy z hz _ (hA.coe_linθ hf hy z hz hs)).2).symm θ

/-- **`orθ θ` induces `θ` on `ker T₀` through every linearization with the values of `T₀`.** -/
theorem orKer_orθ (θ : Module.Ray ℝ (maxPow (kerOp T))) {y : X} (hy : y ∈ c.φ.source)
    (z : c.φ.model.E 1) (hz : c.φ.model.E.toBase 1 z = c.φ y) (hs : y ∈ PX.smoothSet)
    {L : ↥(chartPt c hA.isChart hy z hz).T →L[ℝ] ↥(chartPt c hA.isChart hy z hz).K}
    (hLm : L ∈ (chartPt c hA.isChart hy z hz).linSet f)
    (hL : ∀ w, (L w : c.F 0) = T 0 (w : c.φ.model.E 0))
    (hLs : Surjective L)
    (hN : (LinearMap.ker (L : ↥(chartPt c hA.isChart hy z hz).T →ₗ[ℝ]
      ↥(chartPt c hA.isChart hy z hz).K)).map
      ((chartPt c hA.isChart hy z hz).T.subtypeL : ↥(chartPt c hA.isChart hy z hz).T →ₗ[ℝ]
        c.φ.model.E 0) = kerOp T) :
    (chartPt c hA.isChart hy z hz).orKer (hA.orθ hf hTs θ hy z hz hs) hLm hLs hN = θ := by
  have hLe : L = hA.linθ hf hy z hz hs :=
    ContinuousLinearMap.ext fun w =>
      Subtype.ext ((hL w).trans (hA.coe_linθ hf hy z hz hs w).symm)
  subst hLe
  exact ((chartPt c hA.isChart hy z hz).orKerEquiv hf hLm hLs hN).apply_symm_apply θ

include hf hTs in
/-- `ker T₀` is finite-dimensional (at a smooth point of `c`). -/
theorem finiteDimensional_kerOp {y : X} (hy : y ∈ c.φ.source) (hs : y ∈ PX.smoothSet) :
    FiniteDimensional ℝ (kerOp T) := by
  obtain ⟨z, hz⟩ := exists_lift_of_smooth c hy hs
  exact (chartPt c hA.isChart hy z hz).finiteDimensional_of_mem_linSet hf
    ((chartPt c hA.isChart hy z hz).stabT_mem_linSet hf _ _ hs)
    (hA.stab_spec hTs hy z hz _ (hA.coe_linθ hf hy z hz hs)).2

omit hTs in
/-- **`orθ` in two charts in which `f` is linear**: at a smooth point `y` of both, if the sections
`s_{−T₀ φ(y)}` and `s'_{−T'₀ φ'(y)}` agree and the tangent map `A = D(τ ∘ r)(z)` of the
transition restricts on `ker T₀` to `e : ker T₀ ≅ ker T'₀`, then the transfer of `orθ θ` is
`orθ' (λ(e) θ)` (`orTransfer_surjRay`, with `linZero_conj` for `f + s_{−T₀ φ(y)}`). -/
theorem orTransfer_orθ {c' : StrongBundleChart PX P} {T' : ScOperator c'.φ.model.E c'.F}
    {s' : c'.F 0 → X → Y} (hA' : IsAffChart B f c' T' s') (hTs : Surjective (T 0))
    (hTs' : Surjective (T' 0)) (θ : Module.Ray ℝ (maxPow (kerOp T))) {y : X}
    (hy : y ∈ c.φ.source) (hy' : y ∈ c'.φ.source) (hs : y ∈ PX.smoothSet)
    (z : c.φ.model.E 1) (hz : c.φ.model.E.toBase 1 z = c.φ y)
    (z' : c'.φ.model.E 1) (hz' : c'.φ.model.E.toBase 1 z' = c'.φ y)
    (hS : s (-(T 0 (c.φ y))) = s' (-(T' 0 (c'.φ y))))
    (e : kerOp T ≃ₗ[ℝ] kerOp T')
    (he : ∀ v : kerOp T, ((e v : kerOp T') : c'.φ.model.E 0) =
      (chartPt c hA.isChart hy z hz).baseDeriv (chartPt c' hA'.isChart hy' z' hz')
        (v : c.φ.model.E 0)) :
    (chartPt c hA.isChart hy z hz).orTransfer (chartPt c' hA'.isChart hy' z' hz') hf hs
        (hA.orθ hf hTs θ hy z hz hs) =
      hA'.orθ hf hTs' (Module.Ray.map (maxPowEquiv e) θ) hy' z' hz' hs := by
  have hSp := hA.isScPlus_s _ (hA.negT_smooth hy hs)
  have hx0 := hA.isZeroAt_neg hy
  have hg := theorem_3_1_18_preprint hf hSp
  have hLm := (chartPt c hA.isChart hy z hz).stabT_mem_linSet hf hSp hx0 hs
  have hL'm := (chartPt c' hA'.isChart hy' z' hz').stabT_mem_linSet hf
    (hA'.isScPlus_s _ (hA'.negT_smooth hy' hs)) (hA'.isZeroAt_neg hy') hs
  have hsp := hA.stab_spec hTs hy z hz _ (hA.coe_linθ hf hy z hz hs)
  have hsp' := hA'.stab_spec hTs' hy' z' hz' _ (hA'.coe_linθ hf hy' z' hz' hs)
  have hg' : ∀ u ∈ c'.U, c'.principal (sectionAdd P f (s (-(T 0 (c.φ y))))) u =
      T' 0 u + -(T' 0 (c'.φ y)) := fun u hu => by
    rw [hS]; exact hA'.principal_add _ hu
  have hconj : ∀ v, hA'.linθ hf hy' z' hz' hs
      ((chartPt c hA.isChart hy z hz).transferT (chartPt c' hA'.isChart hy' z' hz') v) =
      (chartPt c hA.isChart hy z hz).transferK (chartPt c' hA'.isChart hy' z' hz')
        (hA.linθ hf hy z hz hs v) := fun v => by
    apply Subtype.ext
    have h2 : linAt c'.U c'.R (c'.principal (sectionAdd P f (s (-(T 0 (c.φ y)))))) z'
        ((chartPt c hA.isChart hy z hz).transferT (chartPt c' hA'.isChart hy' z' hz') v) =
        T' 0 ((chartPt c hA.isChart hy z hz).transferT (chartPt c' hA'.isChart hy' z' hz') v).1 :=
      hA'.linAt_eq (hA'.negT_smooth hy' hs) hg' (hA'.mem_lvlSet hy' hz') _
    have h3 := congrArg Subtype.val ((chartPt c hA.isChart hy z hz).linZero_conj
      (chartPt c' hA'.isChart hy' z' hz') hg hx0 v)
    exact (hA'.coe_linθ hf hy' z' hz' hs _).trans (h2.symm.trans h3)
  have key := (chartPt c hA.isChart hy z hz).orTransfer_surjRay (chartPt c' hA'.isChart hy' z' hz')
    hf hs (hA.orθ hf hTs θ hy z hz hs) hLm hsp.1 hL'm hsp'.1 hconj hsp.2 hsp'.2
  have hce : (conjKerEquivOfMap ((chartPt c hA.isChart hy z hz).transferT
      (chartPt c' hA'.isChart hy' z' hz')) ((chartPt c hA.isChart hy z hz).transferK
      (chartPt c' hA'.isChart hy' z' hz')) hconj (chartPt c hA.isChart hy z hz).T.subtypeL
      Subtype.val_injective hsp.2 (chartPt c' hA'.isChart hy' z' hz').T.subtypeL
      Subtype.val_injective hsp'.2 : kerOp T ≃ₗ[ℝ] kerOp T') = e := by
    refine LinearEquiv.ext fun n => ?_
    obtain ⟨v, rfl⟩ := (kerEquivOfMap _ (chartPt c hA.isChart hy z hz).T.subtypeL
      Subtype.val_injective hsp.2).surjective n
    have h1 := coe_conjKerEquivOfMap _ _ hconj _ Subtype.val_injective hsp.2 _
      Subtype.val_injective hsp'.2 v
    have h2 := he (kerEquivOfMap _ (chartPt c hA.isChart hy z hz).T.subtypeL
      Subtype.val_injective hsp.2 v)
    refine Subtype.ext ?_
    rw [h1, h2, Submodule.subtypeL_apply, ChartPoint.coe_transferT_apply]
    rfl
  have h0 : surjRay hsp.1 (chartPt c hA.isChart hy z hz).T.subtypeL Subtype.val_injective hsp.2
      ((chartPt c hA.isChart hy z hz).orEquivRay hf hLm (hA.orθ hf hTs θ hy z hz hs)) = θ :=
    hA.orKer_orθ hf hTs θ hy z hz hs hLm (hA.coe_linθ hf hy z hz hs) hsp.1 hsp.2
  unfold orθ
  rw [Equiv.eq_symm_apply]
  refine key.trans ?_
  have h4 := congrArg (fun E : kerOp T ≃ₗ[ℝ] kerOp T' => Module.Ray.map (maxPowEquiv E) θ) hce
  refine Eq.trans ?_ h4
  exact congrArg (Module.Ray.map _) h0

end IsAffChart

/-! ### The path `t ↦ φ⁻¹(v₀ + β(t)(v₁ − v₀))` -/

/-- `β(t) = sin²(πt/2)`: smooth, `β(0) = 0`, `β(1) = 1`, values in `[0, 1]`. -/
def bet (t : ℝ) : ℝ := Real.sin (Real.pi / 2 * t) ^ 2

theorem contDiff_bet : ContDiff ℝ ∞ bet :=
  (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2

theorem bet_zero : bet 0 = 0 := by simp [bet]

theorem bet_one : bet 1 = 1 := by simp [bet]

theorem bet_mem (t : ℝ) : bet t ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, Real.sin_sq_le_one _⟩

variable (c) in
/-- The point `v₀ + β(t)(v₁ − v₀)`, `vᵢ = φ(yᵢ)`. -/
def segPt (y₀ y₁ : X) (q : Fin 1 → ℝ) : c.φ.model.E 0 :=
  c.φ y₀ + bet (q 0) • (c.φ y₁ - c.φ y₀)

variable (c) in
/-- **The path `t ↦ φ⁻¹(v₀ + β(t)(v₁ − v₀))`** from `y₀` to `y₁`. -/
def cpath (y₀ y₁ : X) (q : Fin 1 → ℝ) : X := c.φ.symm (segPt c y₀ y₁ q)

/-- The segment between `φ(y₀)` and `φ(y₁)` lies in `U`. -/
def SegIn (c : StrongBundleChart PX P) (y₀ y₁ : X) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, c.φ y₀ + t • (c.φ y₁ - c.φ y₀) ∈ c.U

namespace IsAffChart

variable (hA : IsAffChart B f c T s)
include hA

theorem segPt_mem {y₀ y₁ : X} (hseg : SegIn c y₀ y₁) (q : Fin 1 → ℝ) :
    segPt c y₀ y₁ q ∈ c.φ.model.O :=
  hA.O_eq ▸ hseg _ (bet_mem _)

theorem cpath_mem {y₀ y₁ : X} (hseg : SegIn c y₀ y₁) (q : Fin 1 → ℝ) :
    cpath c y₀ y₁ q ∈ c.φ.source :=
  c.φ.symm_mapsTo (hA.segPt_mem hseg q)

theorem apply_cpath {y₀ y₁ : X} (hseg : SegIn c y₀ y₁) (q : Fin 1 → ℝ) :
    c.φ (cpath c y₀ y₁ q) = segPt c y₀ y₁ q :=
  c.φ.apply_symm_apply (hA.segPt_mem hseg q)

omit hA in
theorem cpath_zero {y₀ y₁ : X} (hy₀ : y₀ ∈ c.φ.source) : cpath c y₀ y₁ (pt1 0) = y₀ := by
  simp only [cpath, segPt, pt1, bet_zero, zero_smul, add_zero]
  exact c.φ.symm_apply_apply hy₀

omit hA in
theorem cpath_one {y₀ y₁ : X} (hy₁ : y₁ ∈ c.φ.source) : cpath c y₀ y₁ (pt1 1) = y₁ := by
  simp only [cpath, segPt, pt1, bet_one, one_smul, add_sub_cancel]
  exact c.φ.symm_apply_apply hy₁

/-- **The path is sc-smooth.** -/
theorem isScSmoothMap_cpath {y₀ y₁ : X} (hy₀ : y₀ ∈ c.φ.source) (hy₁ : y₁ ∈ c.φ.source)
    (hs₀ : y₀ ∈ PX.smoothSet) (hs₁ : y₁ ∈ PX.smoothSet) (hseg : SegIn c y₀ y₁) :
    (rnPolyfold 1).IsScSmoothMap PX (cpath c y₀ y₁) := by
  have h₀ := (MPolyfold.mem_smoothSet_iff c.isChart hy₀).1 hs₀
  have h₁ := (MPolyfold.mem_smoothSet_iff c.isChart hy₁).1 hs₁
  have hd : IsScDomain (rnSc 1) univ := isScDomain_univ _
  have hq : IsScSmooth (E := rnSc 1) (F := ScBanach.const ℝ) univ
      fun q : Fin 1 → ℝ => bet (q 0) :=
    Examples.OrbifoldSquareInf.isScSmooth_rn_of_contDiff
      (contDiff_bet.comp (contDiff_apply ℝ ℝ 0))
  have hsub : c.φ y₁ - c.φ y₀ ∈ c.φ.model.E.smooth := c.φ.model.E.smooth.sub_mem h₁ h₀
  exact isScSmoothMap_rn_chart_symm c.isChart (IsScSmooth.add hd
    (isScSmooth_const_of_mem_smooth hd h₀) (IsScSmooth.smul hd hq
      (isScSmooth_const_of_mem_smooth hd hsub))) (hA.segPt_mem hseg)

end IsAffChart

/-! ### The sections `s_{−T₀ γ(t)}` along the path -/

/-- **The principal part of a fibre combination** `Σ rᵢ sᵢ(x)` is `Σ rᵢ ŝᵢ`. -/
theorem principal_fiberComb [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
    [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]
    {n : ℕ} (s' : Fin n → X → Y) (hs : ∀ i, IsSection P (s' i))
    (r' : Fin n → ℝ) {u : c.φ.model.E 0} (hu : u ∈ c.φ.model.O) :
    c.principal (fun x => (fiberComb s' hs (r', x) : Y)) u =
      ∑ i, r' i • c.principal (s' i) u := by
  have hx : c.φ.symm u ∈ c.φ.source := c.φ.symm_mapsTo hu
  set Lf : P ⁻¹' {c.φ.symm u} →ₗ[ℝ] c.F 0 := IsLinearMap.mk' _ (c.fiber_linear _ hx) with hLf
  change Lf (fiberComb s' hs (r', c.φ.symm u)) = ∑ i, r' i • Lf ⟨s' i (c.φ.symm u), hs i _⟩
  unfold fiberComb
  rw [map_sum]
  simp only [map_smul]

/-- The values `−T₀ v₀`, `−T₀(v₁ − v₀)`. -/
def segVal (T : ScOperator c.φ.model.E c.F) (y₀ y₁ : X) : Fin 2 → c.F 0 :=
  ![-(T 0 (c.φ y₀)), -(T 0 (c.φ y₁ - c.φ y₀))]

/-- The coefficients `t ↦ (1, β(t))`. -/
def segCoef (q : Fin 1 → ℝ) : Fin 2 → ℝ := ![1, bet (q 0)]

theorem contDiff_segCoef : ContDiff ℝ ∞ segCoef := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_const
  · exact contDiff_bet.comp (contDiff_apply ℝ ℝ 0)

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
  [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]

namespace IsAffChart

variable (hA : IsAffChart B f c T s)
include hA

theorem segVal_smooth {y₀ y₁ : X} (hy₀ : y₀ ∈ c.φ.source) (hy₁ : y₁ ∈ c.φ.source)
    (hs₀ : y₀ ∈ PX.smoothSet) (hs₁ : y₁ ∈ PX.smoothSet) (i : Fin 2) :
    segVal T y₀ y₁ i ∈ c.F.smooth := by
  have h₀ := (MPolyfold.mem_smoothSet_iff c.isChart hy₀).1 hs₀
  have h₁ := (MPolyfold.mem_smoothSet_iff c.isChart hy₁).1 hs₁
  fin_cases i
  · exact c.F.smooth.neg_mem (map_smooth T h₀)
  · exact c.F.smooth.neg_mem (map_smooth T (c.φ.model.E.smooth.sub_mem h₁ h₀))

omit hA in
/-- **The section `(t, x) ↦ s_{−T₀ v₀}(x) + β(t) s_{−T₀(v₁ − v₀)}(x)` over `ℝ × X`.** -/
def segFam (hA : IsAffChart B f c T s) (y₀ y₁ : X) :
    (Fin 1 → ℝ) × X → pullbackSpace P (Prod.snd : (Fin 1 → ℝ) × X → X) :=
  reparamSection segCoef (paramComb (fun i => s (segVal T y₀ y₁ i))
    fun _ => hA.isSection_s _) (isSection_pullbackLift _)

/-- **The slices of `segFam` read `u ↦ −T₀ γ(t)` in `c`.** -/
theorem principal_slice {y₀ y₁ : X} (q : Fin 1 → ℝ) {u : c.φ.model.E 0} (hu : u ∈ c.U) :
    c.principal (pullbackSlice (hA.segFam y₀ y₁) q) u = -(T 0 (segPt c y₀ y₁ q)) := by
  have h := principal_fiberComb (c := c) (fun i => s (segVal T y₀ y₁ i))
    (fun _ => hA.isSection_s _) (segCoef q) (hA.O_eq ▸ hu)
  refine h.trans ?_
  simp only [Fin.sum_univ_two, hA.principal_s _ u hu, segCoef, segVal, segPt,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, map_add, map_smul, neg_add, smul_neg]

theorem isSection_slice (y₀ y₁ : X) (q : Fin 1 → ℝ) :
    IsSection P (pullbackSlice (hA.segFam y₀ y₁) q) :=
  IsSection.pullbackSlice (isSection_pullbackLift _) q

/-- `(f + S(t, ·))` reads `u ↦ T₀ u − T₀ γ(t)` in `c`. -/
theorem principal_add_slice {y₀ y₁ : X} (q : Fin 1 → ℝ) {u : c.φ.model.E 0} (hu : u ∈ c.U) :
    c.principal (sectionAdd P f (pullbackSlice (hA.segFam y₀ y₁) q)) u =
      T 0 u + -(T 0 (segPt c y₀ y₁ q)) := by
  rw [c.principal_sectionAdd hA.isSection_f (hA.isSection_slice y₀ y₁ q) (hA.O_eq ▸ hu),
    hA.principal_f u hu, hA.principal_slice q hu]

/-- **`segFam` is an sc⁺-section of the pull-back bundle.** -/
theorem isScPlusSection_segFam {y₀ y₁ : X} (hy₀ : y₀ ∈ c.φ.source) (hy₁ : y₁ ∈ c.φ.source)
    (hs₀ : y₀ ∈ PX.smoothSet) (hs₁ : y₁ ∈ PX.smoothSet) :
    (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) PX)).IsScPlusSection
      (hA.segFam y₀ y₁) :=
  (StrongBundle.isScPlusSection_paramComb (B := B)
    (fun i => hA.isScPlus_s _ (hA.segVal_smooth hy₀ hy₁ hs₀ hs₁ i))).reparamSmooth
    contDiff_segCoef

theorem isZeroAt_slice {y₀ y₁ : X} (hseg : SegIn c y₀ y₁) (q : Fin 1 → ℝ) :
    IsZeroAt P (sectionAdd P f (pullbackSlice (hA.segFam y₀ y₁) q)) (cpath c y₀ y₁ q) := by
  rw [c.isZeroAt_iff (hA.isSection_f.sectionAdd (hA.isSection_slice y₀ y₁ q))
    (hA.cpath_mem hseg q), hA.apply_cpath hseg q,
    hA.principal_add_slice q (hA.O_eq ▸ hA.segPt_mem hseg q), add_neg_cancel]

end IsAffChart

/-! ### Stabilized kernels along the path and the push-forward -/

/-- `ker T₀ × {0} ⊆ E₀ × ℝ⁰`. -/
abbrev L0 (T : ScOperator c.φ.model.E c.F) : Submodule ℝ (c.φ.model.E 0 × (Fin 0 → ℝ)) :=
  (kerOp T).map (ContinuousLinearMap.inl ℝ (c.φ.model.E 0) (Fin 0 → ℝ) :
    c.φ.model.E 0 →ₗ[ℝ] c.φ.model.E 0 × (Fin 0 → ℝ))

/-- The constant family `ker T₀ × {0}` over `[0, 1]`. -/
def segΛ (T : ScOperator c.φ.model.E c.F) [FiniteDimensional ℝ (kerOp T)] :
    SubspaceFamily (Icc (0 : Fin 1 → ℝ) 1) (c.φ.model.E 0 × (Fin 0 → ℝ)) :=
  (SubspaceFamily.constUnit (L0 T)).comp (ContinuousMap.const _ PUnit.unit)

/-- No stabilizing sections. -/
abbrev noSec : Fin 0 → (Fin 1 → ℝ) × X → pullbackSpace P (Prod.snd : (Fin 1 → ℝ) × X → X) :=
  fun i => Fin.elim0 i

namespace IsAffChart

variable (hA : IsAffChart B f c T s)
include hA

/-- `−T₀ γ(t)` is smooth. -/
theorem negSegPt_smooth {y₀ y₁ : X} (hy₀ : y₀ ∈ c.φ.source) (hy₁ : y₁ ∈ c.φ.source)
    (hs₀ : y₀ ∈ PX.smoothSet) (hs₁ : y₁ ∈ PX.smoothSet) (hseg : SegIn c y₀ y₁)
    (q : Fin 1 → ℝ) : -(T 0 (segPt c y₀ y₁ q)) ∈ c.F.smooth := by
  have h := hA.negT_smooth (hA.cpath_mem hseg q)
    (mem_smoothSet_of_isScSmoothMap (hA.isScSmoothMap_cpath hy₀ hy₁ hs₀ hs₁ hseg) q)
  rwa [hA.apply_cpath hseg q] at h

/-- **The slices of `segFam` along the path have the stabilized kernels `ker T₀ × {0}`.** -/
theorem isStabKernels_seg [FiniteDimensional ℝ (kerOp T)] (hTs : Surjective (T 0))
    {y₀ y₁ : X} (hy₀ : y₀ ∈ c.φ.source) (hy₁ : y₁ ∈ c.φ.source)
    (hs₀ : y₀ ∈ PX.smoothSet) (hs₁ : y₁ ∈ PX.smoothSet) (hseg : SegIn c y₀ y₁) :
    IsStabKernels f c hA.isChart (fun q : Icc (0 : Fin 1 → ℝ) 1 => cpath c y₀ y₁ q)
      (fun q => hA.cpath_mem hseg q) (fun q => pullbackSlice (hA.segFam y₀ y₁) q)
      (fun i q => pullbackSlice (noSec (P := P) i) q) (segΛ T) where
  isScPlusSection q := (hA.isScPlusSection_segFam hy₀ hy₁ hs₀ hs₁).pullbackSlice q
  zero q := hA.isZeroAt_slice hseg q
  isSection i _ := i.elim0
  exists_lift q := exists_lift_of_smooth _ (hA.cpath_mem hseg q)
    (mem_smoothSet_of_isScSmoothMap (hA.isScSmoothMap_cpath hy₀ hy₁ hs₀ hs₁ hseg) q)
  spec q x hq hxc z hz L hL φ _ := by
    subst hq
    have hL' : ∀ w, (L w : c.F 0) = T 0 (w : c.φ.model.E 0) := fun w => by
      rw [hL w]
      exact hA.linAt_eq (hA.negSegPt_smooth hy₀ hy₁ hs₀ hs₁ hseg q)
        (fun u hu => hA.principal_add_slice q hu) (hA.mem_lvlSet hxc hz) _
    obtain ⟨hLs, hN⟩ := hA.stab_spec hTs hxc z hz L hL'
    refine ⟨fun w => ?_, ?_⟩
    · obtain ⟨v, hv⟩ := hLs w
      exact ⟨(v, 0), by rw [ContinuousLinearMap.coprod_apply, map_zero, add_zero, hv]⟩
    · rw [map_ker_coprod_fin_zero, hN]
      rfl

variable (hf : B.IsScFredholmSection f) (hTs : Surjective (T 0))

include hTs in
/-- **`orθ θ` read in `λ(ker T₀ × {0})` is `θ`**, at every point of the path. -/
theorem orRay_orθ [hK : FiniteDimensional ℝ (kerOp T)] (θ : Module.Ray ℝ (maxPow (kerOp T)))
    {y₀ y₁ : X} (hy₀ : y₀ ∈ c.φ.source) (hy₁ : y₁ ∈ c.φ.source)
    (hs₀ : y₀ ∈ PX.smoothSet) (hs₁ : y₁ ∈ PX.smoothSet) (hseg : SegIn c y₀ y₁)
    (q : Icc (0 : Fin 1 → ℝ) 1) {y : X} (hq : cpath c y₀ y₁ q = y) (hyc : y ∈ c.φ.source)
    (hs : y ∈ PX.smoothSet) (z : c.φ.model.E 1) (hz : c.φ.model.E.toBase 1 z = c.φ y) :
    (hA.isStabKernels_seg hTs hy₀ hy₁ hs₀ hs₁ hseg).orRay hf q hq hs z hz
        (hA.orθ hf hTs θ hyc z hz hs) =
      Module.Ray.map (maxPowEquiv (inlEquiv (L := (segΛ T).L q) rfl)) θ := by
  subst hq
  have hΛ := hA.isStabKernels_seg hTs hy₀ hy₁ hs₀ hs₁ hseg
  let p := chartPt c hA.isChart hyc z hz
  have h0' := hΛ.zero q
  have hTm := p.stabT_mem_linSet hf (hΛ.isScPlusSection q) h0' hs
  have hsq := hΛ.spec q rfl hyc z hz (p.stabT hf (hΛ.isScPlusSection q) h0')
    (fun _ => rfl)
    (p.stabPhi (fun i => pullbackSlice (noSec (P := P) i) q) (fun i => hΛ.isSection i q))
    (fun μ => ChartPoint.coe_stabPhi _ _ _ μ)
  have hval : ∀ w, (p.stabT hf (hΛ.isScPlusSection q) h0' w : c.F 0) =
      T 0 (w : c.φ.model.E 0) := fun w => by
    rw [ChartPoint.coe_stabT]
    exact hA.linAt_eq (hA.negSegPt_smooth hy₀ hy₁ hs₀ hs₁ hseg q)
      (fun u hu => hA.principal_add_slice q hu) (hA.mem_lvlSet hyc hz) _
  have hss := hA.stab_spec hTs hyc z hz (p.stabT hf (hΛ.isScPlusSection q) h0') hval
  have : FiniteDimensional ℝ ((segΛ T).L q) := (segΛ T).finiteDimensional q
  let o := hA.orθ hf hTs θ hyc z hz hs
  have h1 : hΛ.orRay hf q rfl hs z hz =
      ((ChartPoint.orEquivRay _ hf hTm).trans (MulAction.toPerm (stabSign
        (p.stabT hf (hΛ.isScPlusSection q) h0')))).trans
      (stabRayEquiv (ChartPoint.isFredholm_of_mem_linSet _ hf _ hTm) hsq.1
        (kerEquivMap p.T.subtypeL Subtype.val_injective hsq.2)) := rfl
  have h2 := stabRayEquiv_eq_surjRay (ChartPoint.isFredholm_of_mem_linSet _ hf _ hTm) hss.1 hsq.1
    p.T.subtypeL Subtype.val_injective hsq.2 hss.2 (inlEquiv (L := (segΛ T).L q) rfl)
    (fun _ => rfl) (p.orEquivRay hf hTm o)
  have h3 : hΛ.orRay hf q rfl hs z hz o = Module.Ray.map
      (maxPowEquiv (inlEquiv (L := (segΛ T).L q) rfl)) (p.orKer o hTm hss.1 hss.2) := by
    refine (DFunLike.congr_fun h1 o).trans ?_
    refine (Equiv.trans_apply _ _ o).trans ?_
    refine (congrArg _ (Equiv.trans_apply _ _ o)).trans ?_
    refine (congrArg _ (MulAction.toPerm_apply _ _)).trans ?_
    exact h2
  exact h3.trans (hA.orKer_orθ hf hTs θ hyc z hz hs hTm hval hss.1 hss.2 ▸ rfl)

include hTs in
/-- **The push-forward along the path carries `orθ θ` to `orθ θ`** (`push_eq_orRay`; the
continuation in the constant family `ker T₀ × {0}` is the identity). -/
theorem push_orθ [hK : FiniteDimensional ℝ (kerOp T)] (θ : Module.Ray ℝ (maxPow (kerOp T)))
    {y₀ y₁ : X} (hy₀ : y₀ ∈ c.φ.source) (hy₁ : y₁ ∈ c.φ.source)
    (hs₀ : y₀ ∈ PX.smoothSet) (hs₁ : y₁ ∈ PX.smoothSet) (hseg : SegIn c y₀ y₁)
    (a b : Icc (0 : Fin 1 → ℝ) 1) {x₀ x₁ : X} (ha : cpath c y₀ y₁ a = x₀)
    (hb : cpath c y₀ y₁ b = x₁) (hx₀ : x₀ ∈ c.φ.source) (hx₁ : x₁ ∈ c.φ.source)
    (hs₀' : x₀ ∈ PX.smoothSet) (hs₁' : x₁ ∈ PX.smoothSet)
    (z₀ : c.φ.model.E 1) (hz₀ : c.φ.model.E.toBase 1 z₀ = c.φ x₀)
    (z₁ : c.φ.model.E 1) (hz₁ : c.φ.model.E.toBase 1 z₁ = c.φ x₁) :
    (hA.isStabKernels_seg hTs hy₀ hy₁ hs₀ hs₁ hseg).push hf a b ha hb hs₀' hs₁' z₀ hz₀ z₁ hz₁
      (hA.orθ hf hTs θ hx₀ z₀ hz₀ hs₀') = hA.orθ hf hTs θ hx₁ z₁ hz₁ hs₁' := by
  rw [IsStabKernels.push_eq_orRay]
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_eq]
  rw [SubspaceFamily.contEquiv_apply]
  rw [hA.orRay_orθ hf hTs θ hy₀ hy₁ hs₀ hs₁ hseg a ha hx₀ hs₀' z₀ hz₀]
  refine Eq.trans ?_ (hA.orRay_orθ hf hTs θ hy₀ hy₁ hs₀ hs₁ hseg b hb hx₁ hs₁' z₁ hz₁).symm
  exact (SubspaceFamily.cont_comp _ _ a b _).trans (SubspaceFamily.cont_self _ _ _)

/-- **The push-forward along the path is a push-forward** in the sense of 2021 pp. 222–224. -/
theorem isPush_cpath [FiniteDimensional ℝ (kerOp T)]
    {y₀ y₁ : X} (hy₀ : y₀ ∈ c.φ.source) (hy₁ : y₁ ∈ c.φ.source)
    (hs₀ : y₀ ∈ PX.smoothSet) (hs₁ : y₁ ∈ PX.smoothSet) (hseg : SegIn c y₀ y₁) :
    IsPush f hf c hA.isChart (cpath c y₀ y₁) (fun q _ => hA.cpath_mem hseg q) (cpath_zero hy₀)
      (cpath_one hy₁) hy₀ hy₁ hs₀ hs₁
      ((hA.isStabKernels_seg hTs hy₀ hy₁ hs₀ hs₁ hseg).push hf
        ⟨pt1 0, pt1_mem_Icc (left_mem_Icc.2 zero_le_one)⟩
        ⟨pt1 1, pt1_mem_Icc (right_mem_Icc.2 zero_le_one)⟩ (cpath_zero hy₀) (cpath_one hy₁)
        hs₀ hs₁
        (exists_lift_of_smooth c hy₀ hs₀).choose (exists_lift_of_smooth c hy₀ hs₀).choose_spec
        (exists_lift_of_smooth c hy₁ hs₁).choose
        (exists_lift_of_smooth c hy₁ hs₁).choose_spec) := by
  have hS := hA.isScPlusSection_segFam hy₀ hy₁ hs₀ hs₁
  refine ⟨hA.segFam y₀ y₁, hS, Eventually.of_forall fun q => ?_, 0, noSec (P := P),
    fun i => i.elim0, segΛ T, hA.isStabKernels_seg hTs hy₀ hy₁ hs₀ hs₁ hseg, rfl⟩
  rw [isZeroAt_pullback_iff_pullbackSlice ((isSection_pullbackLift _).sectionAdd hS.1),
    pullbackSlice_sectionAdd_paramLift hf.isScSmooth.1 hS.1]
  exact hA.isZeroAt_slice hseg q

end IsAffChart

end AffOrient

end GWMemoir
