import GWMemoir.General.ContractionFormNeckRegularity

/-!
# The derivatives of the filled section in the direction of a section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.5, pp. 113–121.

The parameters are `p = (a, v, k)`, where `a` are the gluing parameters of all nodes, `v` is the parameter of a smooth
family `j(v)` of almost complex structures on `S`, and `k` belongs to an open set `G` of the space of ALL sections along
`u`.  For a section `ζ` let `p + t ζ = (a, v, k + t ζ)`.

* `FillData`: the data; `FillData.par`, `FillData.dom`: the parameters.
* `FillData.IsJet Ξ …`: the forms `Ξ(p, ζ)` are given in the blocks of the atlas by coefficients, evaluated at linear
  functions of the readings of `k` and `ζ`.
* `FillData.IsJet.hasDerivAt`, **`FillData.IsJet.step`**: then `t ↦ Ξ(p + t ζ, ζ)(z)` is differentiable for all `z ∈ S`,
  and the derivatives at `t = 0` are again of this form.
* **`FillData.IsJet.exists_family`**: `Ξ` is a sc-smooth map from `dom × H^{3,δ₀}_c` to the forms, where `k` and `ζ` on the
  level `n` give a form on the level `n`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Module
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff βa F3 glLength glTwist)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ}

open HolAtlas P1soHolChart

/-! ## 1. The data -/

/-- **The data of the filled section on a set of sections**: the cut-off function, the size `σ` of the necks, a smooth
family `j(v)`, `v ∈ V`, of almost complex structures which agree with `j` on the discs at the nodal points, and an open
set `G` of sections along `u` which stay in the domain of the local formulas. -/
structure FillData (h : IsCentre A δ) (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)
    (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  /-- The cut-off function (2.1). -/
  β : ℝ → ℝ
  isCutoff : IsCutoff β
  /-- The size of the necks. -/
  σ : ℝ
  /-- Points off the necks. -/
  T : Set X.S
  deep : A.DeepNecks σ T
  disjoint : A.DisjointNecks
  /-- The structures. -/
  j : W → AlmostComplexStructure E2 X.S
  /-- The parameters of the structures. -/
  V : Set W
  isOpen_V : IsOpen V
  smooth_j : ∀ v ∈ V, SmoothJ j v
  isUnit : ∀ v ∈ V, ∀ z, IsUnit (deltaMap X (j v) z)
  agrees : ∀ v ∈ V, ∀ x, ∀ z ∈ A.deep x 0, (j v).J z = X.j.J z
  /-- The set of the sections. -/
  G : Set (h.sections 0)
  isOpen_G : IsOpen G
  /-- The ranges on the necks. -/
  K : nodalPts X → Set (E × E)
  range : A.NeckRange J L K
  transport : ∀ q ∈ G, ∀ z, vecAt u (h.sec q) z ∈ transportUnits L J
  neck : ∀ q ∈ G, ∀ x, ∀ p : ℝ × ℝ, 0 ≤ p.1 → A.neckPair (h.sec q) x p ∈ K x

namespace FillData

variable {h : IsCentre A δ} {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (D : FillData h J L W)

/-- **The space of the parameters** `(a, v, k)`. -/
abbrev par (_ : FillData h J L W) : ScBanach :=
  (ScBanach.const (X.nodes → ℂ)).prod ((ScBanach.const W).prod h.sections)

/-- **The domain**: `|a| < r(σ)`, `v ∈ V`, `k ∈ G`. -/
def dom : Set (D.par 0) :=
  {p | ‖(p.1 : X.nodes → ℂ)‖ < neckRadius D.σ ∧ (p.2.1 : W) ∈ D.V ∧ (p.2.2 : h.sections 0) ∈ D.G}

/-- The gluing parameters. -/
def aOf (p : D.par 0) : X.nodes → ℂ := p.1

/-- The parameter of the structure. -/
def vOf (p : D.par 0) : W := p.2.1

/-- The section. -/
def kOf (p : D.par 0) : h.sections 0 := p.2.2

/-- The point `(a, v, k + t ζ)`. -/
def line (p : D.par 0) (ζ : h.sections 0) (t : ℝ) : D.par 0 := (p.1, p.2.1, p.2.2 + t • ζ)

/-- The complex structure on `u^*TQ`. -/
abbrev JJ (_ : FillData h J L W) : ComplexAlong (E := E) u := ComplexAlong.of J h.smooth

variable {D}

@[simp] lemma aOf_line (p : D.par 0) (ζ : h.sections 0) (t : ℝ) : D.aOf (D.line p ζ t) = D.aOf p := rfl

@[simp] lemma vOf_line (p : D.par 0) (ζ : h.sections 0) (t : ℝ) : D.vOf (D.line p ζ t) = D.vOf p := rfl

@[simp] lemma kOf_line (p : D.par 0) (ζ : h.sections 0) (t : ℝ) :
    D.kOf (D.line p ζ t) = D.kOf p + t • ζ := rfl

lemma line_zero (p : D.par 0) (ζ : h.sections 0) : D.line p ζ 0 = p :=
  Prod.ext rfl (Prod.ext rfl (by change D.kOf p + (0 : ℝ) • ζ = _; rw [zero_smul, add_zero]; rfl))

lemma line_line (p : D.par 0) (ζ : h.sections 0) (s t : ℝ) :
    D.line (D.line p ζ s) ζ t = D.line p ζ (s + t) :=
  Prod.ext rfl (Prod.ext rfl (by
    change D.kOf p + s • ζ + t • ζ = D.kOf p + (s + t) • ζ; module))

lemma isOpen_dom : IsOpen D.dom :=
  (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    ((D.isOpen_V.preimage (continuous_fst.comp continuous_snd)).inter
      (D.isOpen_G.preimage (continuous_snd.comp continuous_snd)))

lemma continuous_line (p : D.par 0) (ζ : h.sections 0) : Continuous (D.line p ζ) :=
  continuous_const.prodMk (continuous_const.prodMk
    (continuous_const.add (continuous_id.smul continuous_const)))

lemma eventually_line {p : D.par 0} (hp : p ∈ D.dom) (ζ : h.sections 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), D.line p ζ t ∈ D.dom :=
  (continuous_line p ζ).continuousAt.preimage_mem_nhds
    (isOpen_dom.mem_nhds (by rw [line_zero]; exact hp))

lemma smallFor {p : D.par 0} (hp : p ∈ D.dom) : SmallFor D.σ (D.aOf p) := smallFor_of_lt hp.1

lemma norm_a {p : D.par 0} (hp : p ∈ D.dom) (n : X.nodes) : ‖D.aOf p n‖ < 1 / 2 :=
  (smallFor hp n).1

lemma fillAdmissible {p : D.par 0} (hp : p ∈ D.dom) :
    A.FillAdmissible J L D.K D.σ (D.aOf p) (D.j (D.vOf p)) (h.sec (D.kOf p)) where
  small := smallFor hp
  transport := D.transport _ hp.2.2
  str := D.isUnit _ hp.2.1
  str_neck := D.agrees _ hp.2.1
  neck := D.neck _ hp.2.2

lemma crAdmissible {p : D.par 0} (hp : p ∈ D.dom) :
    A.CRAdmissible J L D.β (D.aOf p) (D.j (D.vOf p)) (h.sec (D.kOf p)) :=
  (fillAdmissible hp).cr D.range D.isCutoff

lemma sec_line (p : D.par 0) (ζ : h.sections 0) (t : ℝ) (z : X.S) :
    (h.sec (D.kOf (D.line p ζ t)) z : E) = h.sec (D.kOf p) z + t • h.sec ζ z := by
  rw [kOf_line, map_add, map_smul]; rfl

/-! ## 2. The readings along a line -/

lemma discSec_line (p : D.par 0) (ζ : h.sections 0) (t : ℝ) (i : A.ι) (q : ℝ × ℝ) :
    A.discSec (h.sec (D.kOf (D.line p ζ t))) i q =
      A.discSec (h.sec (D.kOf p)) i q + t • A.discSec (h.sec ζ) i q := by
  simp only [discSec, secRead, sec_line, map_add, map_smul]; module

lemma nv_line (p : D.par 0) (ζ : h.sections 0) (t : ℝ) (x : nodalPts X) (q : ℝ × ℝ) :
    A.nv (h.sec (D.kOf (D.line p ζ t))) x q =
      A.nv (h.sec (D.kOf p)) x q + t • A.nv (h.sec ζ) x q := by
  simp only [nv, sec_line, map_add, map_smul]

/-- The linear map `((u, k), (u', ζ)) ↦ ((0, ζ), (0, 0))`. -/
def shiftL (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × E) × (E × E) →L[ℝ] (E × E) × (E × E) :=
  (ContinuousLinearMap.inl ℝ (E × E) (E × E)).comp ((ContinuousLinearMap.inr ℝ E E).comp
    ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ (E × E) (E × E))))

/-- The linear map `(k, ζ) ↦ (ζ, 0)`. -/
def shiftOne (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : E × E →L[ℝ] E × E :=
  (ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.snd ℝ E E)

lemma neckTwo_line (p : D.par 0) (ζ : h.sections 0) (t : ℝ) (x : nodalPts X) (q : ℝ × ℝ) :
    A.neckTwo (h.sec (D.kOf (D.line p ζ t))) (h.sec ζ) x q =
      A.neckTwo (h.sec (D.kOf p)) (h.sec ζ) x q +
        t • shiftL E (A.neckTwo (h.sec (D.kOf p)) (h.sec ζ) x q) := by
  change ((A.neckU x q, A.nv (h.sec (D.kOf (D.line p ζ t))) x q), _) = _
  rw [nv_line]
  change _ = ((A.neckU x q, A.nv (h.sec (D.kOf p)) x q), (A.neckU x q, A.nv (h.sec ζ) x q)) +
    t • (((0 : E), A.nv (h.sec ζ) x q), ((0 : E), (0 : E)))
  simp [neckPair]

variable (h) in
lemma neckReg_two (k ζ : h.sections 0) (x : nodalPts X) :
    NeckReg (A.neckTwo (h.sec k) (h.sec ζ) x) := fun q hq =>
  (contDiffAt_neckPair h.smooth (h.nonneg 0) (h.lt 0) (h.secClass_sec _) h.sep x
    (by linarith [A.margin_pos x])).prodMk
  (contDiffAt_neckPair h.smooth (h.nonneg 0) (h.lt 0) (h.secClass_sec _) h.sep x
    (by linarith [A.margin_pos x]))

variable (h) in
lemma contDiff_discSec_sec (k : h.sections 0) (i : A.ι) : ContDiff ℝ 1 (A.discSec (h.sec k) i) :=
  contDiff_discSec h.smooth (h.nonneg 0) (h.lt 0) (h.secClass_sec _) i

variable (h) in
/-- The readings on a disc are jointly continuous in the section and the point. -/
lemma continuousAt_discSec (i : A.ι) (q₀ : h.sections 0) {p : ℝ × ℝ} (hp : p ∈ stripK) :
    ContinuousAt (fun x : h.sections 0 × (ℝ × ℝ) => A.discSec (h.sec x.1) i x.2) (q₀, p) := by
  have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 4 := by
    simp only [stripK, mem_ofPred_eq] at hp; linarith
  have ht := A.mem_disc_target' (i := i) hp'
  have hy := (A.disc i).map_target ht
  have hpt : ContinuousAt (A.discPt i) p :=
    ContinuousAt.comp (g := (A.disc i).symm) ((A.disc i).continuousAt_symm ht)
      contDiff_stripDisc.continuous.continuousAt
  have h1 : ContinuousAt (fun x : h.sections 0 × X.S => secRead u (A.discQ i) (h.sec x.1) x.2)
      (q₀, A.discPt i p) :=
    continuousAt_readSec (h0 := h.pos.le) (hmono := h.mono) h.smooth.continuous (A.discQ_mem i) q₀
      (A.disc_image i _ hy)
  have h2 : ContinuousAt (fun x : h.sections 0 × (ℝ × ℝ) => (x.1, A.discPt i x.2)) (q₀, p) :=
    continuousAt_fst.prodMk
      (ContinuousAt.comp (g := A.discPt i) (f := Prod.snd) (x := (q₀, p)) hpt continuousAt_snd)
  exact ((contDiff_chiP.continuous.comp continuous_snd).continuousAt).smul
    (ContinuousAt.comp (g := fun x : h.sections 0 × X.S => secRead u (A.discQ i) (h.sec x.1) x.2)
      (f := fun x : h.sections 0 × (ℝ × ℝ) => (x.1, A.discPt i x.2)) h1 h2)

/-! ## 3. Forms given by coefficients -/

section Jet

variable {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]

variable (D) in
/-- **The forms `Ξ(p, ζ)` are given by coefficients**: on the disc `i` by `Λ_i(v, z, w)(1, ∂_s w, ∂_t w)`, where `w` is the
linear function `r` of the readings of `k` and `ζ`; on the necks by `neckFill` for the coefficients `Φ₁`, `Φ₂`, `P₁`, `P₂` and
the linear function `R` of the readings of `(u, k)` and `(u, ζ)`. -/
structure IsJet (Ξ : D.par 0 → h.sections 0 → Form E X) (O : A.ι → Set (W × ℂ × V₁))
    (Λ : A.ι → W × ℂ × V₁ → ℝ × V₁ × V₁ →L[ℝ] E) (r : E × E →L[ℝ] V₁)
    (Φ₁ Φ₂ : nodalPts X → V₂ → V₂ →L[ℝ] E) (P₁ P₂ : nodalPts X → V₂ →L[ℝ] E)
    (R : (E × E) × (E × E) →L[ℝ] V₂) : Prop where
  isOpen : ∀ i, IsOpen (O i)
  smooth : ∀ i, ContDiffOn ℝ ∞ (Λ i) (O i)
  mem : ∀ p ∈ D.dom, ∀ ζ i, ∀ q ∈ stripK, ((D.vOf p, stripDisc q,
    r (A.discSec (h.sec (D.kOf p)) i q, A.discSec (h.sec ζ) i q)) : W × ℂ × V₁) ∈ O i
  smooth₁ : ∀ x, ContDiff ℝ ∞ (Φ₁ x)
  smooth₂ : ∀ x, ContDiff ℝ ∞ (Φ₂ x)
  anti : ∀ p ∈ D.dom, ∀ ζ, ∀ z ∉ nodalPts X, D.JJ.IsAnti (Ξ p ζ) z
  node : ∀ p ∈ D.dom, ∀ ζ, ∀ z ∈ nodalPts X, Ξ p ζ z = 0
  disc : ∀ p ∈ D.dom, ∀ ζ i, ∀ q : ℝ × ℝ, q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 < 1 / 8 →
    paramRead u (A.disc i) (A.discQ i) stripDisc dStrip (Ξ p ζ) q =
      Λ i (D.vOf p, stripDisc q, r (A.discSec (h.sec (D.kOf p)) i q, A.discSec (h.sec ζ) i q))
        (1, fderiv ℝ (fun q => r (A.discSec (h.sec (D.kOf p)) i q, A.discSec (h.sec ζ) i q)) q (1, 0),
          fderiv ℝ (fun q => r (A.discSec (h.sec (D.kOf p)) i q, A.discSec (h.sec ζ) i q)) q (0, 1))
  neck : ∀ p ∈ D.dom, ∀ ζ x, ∀ q : ℝ × ℝ, 0 < q.1 → A.formVal (Ξ p ζ) x q =
    neckFill D.β (Φ₁ x) (Φ₂ x) (P₁ x) (P₂ x) (D.aOf p (nodeOf x))
      (fun q => R (A.neckTwo (h.sec (D.kOf p)) (h.sec ζ) x q))
      (fun q => R (A.neckTwo (h.sec (D.kOf p)) (h.sec ζ) (partner x) q)) q

variable {Ξ : D.par 0 → h.sections 0 → Form E X} {O : A.ι → Set (W × ℂ × V₁)}
  {Λ : A.ι → W × ℂ × V₁ → ℝ × V₁ × V₁ →L[ℝ] E} {r : E × E →L[ℝ] V₁}
  {Φ₁ Φ₂ : nodalPts X → V₂ → V₂ →L[ℝ] E} {P₁ P₂ : nodalPts X → V₂ →L[ℝ] E}
  {R : (E × E) × (E × E) →L[ℝ] V₂}

/-- The forms are continuous. -/
theorem IsJet.isForm (H : D.IsJet Ξ O Λ r Φ₁ Φ₂ P₁ P₂ R) {p : D.par 0} (hp : p ∈ D.dom)
    (ζ : h.sections 0) : IsForm D.JJ (Ξ p ζ) := by
  refine isForm_of_readings (A := A) (H.anti p hp ζ) (H.node p hp ζ) (fun i q hq => ?_) fun x q hq => ?_
  · set w : ℝ × ℝ → V₁ := fun q => r (A.discSec (h.sec (D.kOf p)) i q, A.discSec (h.sec ζ) i q)
    have hw : ContDiff ℝ 1 w := r.contDiff.comp
      ((contDiff_discSec_sec h _ i).prodMk (contDiff_discSec_sec h ζ i))
    have hd := hw.continuous_fderiv (by simp)
    have h1 : ContinuousAt (Λ i) (D.vOf p, stripDisc q, w q) :=
      ((H.smooth i).continuousOn).continuousAt ((H.isOpen i).mem_nhds (H.mem p hp ζ i q hq.le))
    have h2 : ContinuousAt (fun q => Λ i (D.vOf p, stripDisc q, w q)
        (1, fderiv ℝ w q (1, 0), fderiv ℝ w q (0, 1))) q :=
      (ContinuousAt.comp (g := Λ i) (f := fun q => ((D.vOf p, stripDisc q, w q) : W × ℂ × V₁)) h1
        (continuousAt_const.prodMk (contDiff_stripDisc.continuous.continuousAt.prodMk
          hw.continuous.continuousAt))).clm_apply
        (continuousAt_const.prodMk ((hd.clm_apply continuous_const).continuousAt.prodMk
          (hd.clm_apply continuous_const).continuousAt))
    refine h2.congr ?_
    have ho : ∀ᶠ q' : ℝ × ℝ in 𝓝 q, q'.1 ^ 2 + (q'.2 - 1 / 2) ^ 2 < 1 / 8 :=
      (show ContinuousAt (fun p : ℝ × ℝ => p.1 ^ 2 + (p.2 - 1 / 2) ^ 2) q by fun_prop).eventually_lt
        continuousAt_const hq
    filter_upwards [ho] with q' hq' using (H.disc p hp ζ i q' hq').symm
  · have h1 := continuousAt_neckFill D.isCutoff (norm_a hp (nodeOf x))
      ((neckReg_two h (D.kOf p) ζ x).clm R) ((neckReg_two h (D.kOf p) ζ (partner x)).clm R)
      (H.smooth₁ x).continuous (H.smooth₂ x).continuous (P₁ x) (P₂ x) hq
    refine h1.congr ?_
    have ho : ∀ᶠ q' : ℝ × ℝ in 𝓝 q, 0 < q'.1 := continuousAt_const.eventually_lt continuousAt_fst hq
    filter_upwards [ho] with q' hq' using (H.neck p hp ζ x q' hq').symm

/-! ## 4. The derivative of the forms along a line -/

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
/-- A curve of forms is differentiable at a point if its reading is. -/
theorem hasDerivAt_of_read [IsManifold 𝓘(ℝ, E) ∞ Q] {JJ : ComplexAlong (E := E) u}
    {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {e e' : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hp : e p ∈ κ.target) (hy : u (κ.symm (e p)) ∈ ψ.source) (he : e' p ≠ 0) {f : ℝ → Form E X}
    {τ : ℝ} (anti : ∀ᶠ t in 𝓝 τ, JJ.IsAnti (f t) (κ.symm (e p))) {d : E}
    (hd : HasDerivAt (fun t => paramRead u κ ψ e e' (f t) p) d τ) :
    HasDerivAt (fun t => f t (κ.symm (e p))) (reconL κ (κ.symm (e p)) (e' p)
      (JJ.J (κ.symm (e p))) (rdInv ψ (u (κ.symm (e p))) d)) τ :=
  (((reconL κ (κ.symm (e p)) (e' p) (JJ.J (κ.symm (e p)))).comp
    (rdInv ψ (u (κ.symm (e p))))).hasFDerivAt.comp_hasDerivAt τ hd).congr_of_eventuallyEq
    (by filter_upwards [anti] with t ht using form_eq_recon hκ hψ hp hy he ht)

variable (D) in
/-- **The derivative of the forms** `Ξ(p + t ζ, ζ)` at `t = 0`, at every point of the surface. -/
def jetDer (Ξ : D.par 0 → h.sections 0 → Form E X) (p : D.par 0) (ζ : h.sections 0) : Form E X :=
  fun z => deriv (fun t : ℝ => Ξ (D.line p ζ t) ζ z) 0

/-- The derivative of the reading on a disc. -/
theorem IsJet.hasDerivAt_disc (H : D.IsJet Ξ O Λ r Φ₁ Φ₂ P₁ P₂ R) {p : D.par 0} (hp : p ∈ D.dom)
    (ζ : h.sections 0) (i : A.ι) {q : ℝ × ℝ} (hq : q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 < 1 / 8) :
    HasDerivAt (fun t => paramRead u (A.disc i) (A.discQ i) stripDisc dStrip
        (Ξ (D.line p ζ t) ζ) q)
      (derDisc (Λ i) (D.vOf p, stripDisc q, (r.prod (r.comp (shiftOne E)))
          (A.discSec (h.sec (D.kOf p)) i q, A.discSec (h.sec ζ) i q))
        (1, fderiv ℝ (fun q => (r.prod (r.comp (shiftOne E)))
            (A.discSec (h.sec (D.kOf p)) i q, A.discSec (h.sec ζ) i q)) q (1, 0),
          fderiv ℝ (fun q => (r.prod (r.comp (shiftOne E)))
            (A.discSec (h.sec (D.kOf p)) i q, A.discSec (h.sec ζ) i q)) q (0, 1))) 0 := by
  set w : ℝ × ℝ → V₁ := fun q => r (A.discSec (h.sec (D.kOf p)) i q, A.discSec (h.sec ζ) i q)
  set w' : ℝ × ℝ → V₁ := fun q => r (A.discSec (h.sec ζ) i q, 0)
  have hw : ContDiff ℝ 1 w := r.contDiff.comp
    ((contDiff_discSec_sec h _ i).prodMk (contDiff_discSec_sec h ζ i))
  have hw' : ContDiff ℝ 1 w' := r.contDiff.comp
    ((contDiff_discSec_sec h ζ i).prodMk contDiff_const)
  have dw := (hw.differentiable (by simp)) q
  have dw' := (hw'.differentiable (by simp)) q
  have e1 : ∀ t q, r (A.discSec (h.sec (D.kOf (D.line p ζ t))) i q, A.discSec (h.sec ζ) i q) =
      w q + t • w' q := fun t q => by
    simp only [w, w', discSec_line, ← map_smul, ← map_add]
    congr 1; simp
  have e2 : ∀ t v, fderiv ℝ (fun q => r (A.discSec (h.sec (D.kOf (D.line p ζ t))) i q,
      A.discSec (h.sec ζ) i q)) q v = fderiv ℝ w q v + t • fderiv ℝ w' q v := fun t v => by
    simp only [e1]
    have hd := (dw.hasFDerivAt.add (dw'.hasFDerivAt.const_smul t)).fderiv
    exact congrArg (fun T : ℝ × ℝ →L[ℝ] V₁ => T v) hd
  have e3 : (fun q => (r.prod (r.comp (shiftOne E)))
      (A.discSec (h.sec (D.kOf p)) i q, A.discSec (h.sec ζ) i q)) = fun q => (w q, w' q) := rfl
  have hm := H.mem p hp ζ i q hq.le
  have hΛ : DifferentiableAt ℝ (Λ i) (D.vOf p, stripDisc q, w q + (0 : ℝ) • w' q) := by
    rw [zero_smul, add_zero]
    exact ((H.smooth i).contDiffAt ((H.isOpen i).mem_nhds hm)).differentiableAt (by simp)
  have key := GWMemoir.General.hasDerivAt_disc (Λ := Λ i) (v := D.vOf p) (z := stripDisc q)
    (a := fderiv ℝ w q (1, 0)) (a' := fderiv ℝ w' q (1, 0)) (b := fderiv ℝ w q (0, 1))
    (b' := fderiv ℝ w' q (0, 1)) (r := 1) hΛ
  rw [e3, dw.fderiv_prodMk dw']
  simp only [zero_smul, add_zero] at key
  refine (key.congr_of_eventuallyEq ?_)
  filter_upwards [eventually_line hp ζ] with t ht
  rw [H.disc _ ht ζ i q hq, e1, e2, e2, vOf_line]

/-- The derivative of the reading on a neck. -/
theorem IsJet.hasDerivAt_neck (H : D.IsJet Ξ O Λ r Φ₁ Φ₂ P₁ P₂ R) {p : D.par 0} (hp : p ∈ D.dom)
    (ζ : h.sections 0) (x : nodalPts X) {q : ℝ × ℝ} (hq : 0 < q.1) :
    HasDerivAt (fun t => A.formVal (Ξ (D.line p ζ t) ζ) x q)
      (neckFill D.β (derCoef (Φ₁ x)) (derCoef (Φ₂ x))
        ((P₁ x).comp (ContinuousLinearMap.snd ℝ V₂ V₂))
        ((P₂ x).comp (ContinuousLinearMap.snd ℝ V₂ V₂)) (D.aOf p (nodeOf x))
        (fun q => (R.prod (R.comp (shiftL E))) (A.neckTwo (h.sec (D.kOf p)) (h.sec ζ) x q))
        (fun q => (R.prod (R.comp (shiftL E)))
          (A.neckTwo (h.sec (D.kOf p)) (h.sec ζ) (partner x) q)) q) 0 := by
  have key := hasDerivAt_neckFill_of_reg D.isCutoff (norm_a hp (nodeOf x))
    ((neckReg_two h (D.kOf p) ζ x).clm R) ((neckReg_two h (D.kOf p) ζ (partner x)).clm R)
    ((neckReg_two h (D.kOf p) ζ x).clm (R.comp (shiftL E)))
    ((neckReg_two h (D.kOf p) ζ (partner x)).clm (R.comp (shiftL E)))
    ((H.smooth₁ x).differentiable (by simp)) ((H.smooth₂ x).differentiable (by simp))
    (P₁ x) (P₂ x) hq 0
  simp only [zero_smul, add_zero] at key
  refine (key.congr_of_eventuallyEq ?_)
  filter_upwards [eventually_line hp ζ] with t ht
  rw [H.neck _ ht ζ x q hq, aOf_line]
  congr 1 <;>
  · funext q
    rw [neckTwo_line, map_add, map_smul]; rfl

/-- **The curve `t ↦ Ξ(p + t ζ, ζ)` is differentiable** at every point of the surface. -/
theorem IsJet.hasDerivAt (H : D.IsJet Ξ O Λ r Φ₁ Φ₂ P₁ P₂ R) {p : D.par 0} (hp : p ∈ D.dom)
    (ζ : h.sections 0) (z : X.S) :
    HasDerivAt (fun t => Ξ (D.line p ζ t) ζ z) (D.jetDer Ξ p ζ z) 0 := by
  suffices ∃ d, HasDerivAt (fun t => Ξ (D.line p ζ t) ζ z) d 0 by
    obtain ⟨d, hd⟩ := this
    have := hd.deriv
    rw [jetDer, this]; exact hd
  by_cases hz : z ∈ nodalPts X
  · refine ⟨0, (hasDerivAt_const 0 (0 : E2 →L[ℝ] E)).congr_of_eventuallyEq ?_⟩
    filter_upwards [eventually_line hp ζ] with t ht using H.node _ ht ζ z hz
  have anti : ∀ᶠ t in 𝓝 (0 : ℝ), D.JJ.IsAnti (Ξ (D.line p ζ t) ζ) z := by
    filter_upwards [eventually_line hp ζ] with t ht using H.anti _ ht ζ z hz
  rcases A.cover_cases z with ⟨i, hi, hn⟩ | ⟨x, rfl⟩ | ⟨x, q, hq, rfl⟩
  · set q := discStrip (A.disc i z)
    have hqz : stripDisc q = A.disc i z := stripDisc_discStrip _
    have hs : (A.disc i).symm (stripDisc q) = z := by rw [hqz, (A.disc i).left_inv hi]
    have := hasDerivAt_of_read (JJ := D.JJ) (A.disc_hol i) (A.discQ_mem i) (e := stripDisc)
      (e' := dStrip) (p := q) (by rw [hqz]; exact (A.disc i).map_source hi)
      (by rw [hs]; exact A.disc_image i z hi) (by simp [dStrip]) (by rwa [hs])
      (H.hasDerivAt_disc hp ζ i (q := q) (by linarith))
    rw [hs] at this
    exact ⟨_, this⟩
  · exact absurd x.2 hz
  · exact ⟨_, hasDerivAt_of_read (JJ := D.JJ) (A.neck_hol x) (A.neckQ_mem x) (e := expPolar)
      (e' := dPolar) (p := q) (A.mem_neck_target (by linarith))
      (A.neck_image x _ (A.neckPt_mem (by linarith)))
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        (expPolar_ne_zero q)) anti (H.hasDerivAt_neck hp ζ x (by linarith))⟩

/-- The curve is differentiable at all times at which it is in the domain. -/
theorem IsJet.hasDerivAt_line (H : D.IsJet Ξ O Λ r Φ₁ Φ₂ P₁ P₂ R) {p : D.par 0}
    {ζ : h.sections 0} {τ : ℝ} (hp : D.line p ζ τ ∈ D.dom) (z : X.S) :
    HasDerivAt (fun t => Ξ (D.line p ζ t) ζ z) (D.jetDer Ξ (D.line p ζ τ) ζ z) τ := by
  have h1 := H.hasDerivAt hp ζ z
  simp only [line_line] at h1
  have h2 : HasDerivAt (fun t : ℝ => t - τ) 1 τ := (hasDerivAt_id τ).sub_const τ
  have h3 := HasDerivAt.scomp (h := fun t : ℝ => t - τ) τ (by rw [sub_self]; exact h1) h2
  simpa [Function.comp_def] using h3

/-- **The derivatives are again given by coefficients.** -/
theorem IsJet.step (H : D.IsJet Ξ O Λ r Φ₁ Φ₂ P₁ P₂ R) :
    D.IsJet (D.jetDer Ξ) (fun i => discBase ⁻¹' O i) (fun i => derDisc (Λ i))
      (r.prod (r.comp (shiftOne E))) (fun x => derCoef (Φ₁ x)) (fun x => derCoef (Φ₂ x))
      (fun x => (P₁ x).comp (ContinuousLinearMap.snd ℝ V₂ V₂))
      (fun x => (P₂ x).comp (ContinuousLinearMap.snd ℝ V₂ V₂)) (R.prod (R.comp (shiftL E))) where
  isOpen i := (H.isOpen i).preimage contDiff_discBase.continuous
  smooth i := contDiffOn_derDisc (H.isOpen i) (H.smooth i)
  mem p hp ζ i q hq := H.mem p hp ζ i q hq
  smooth₁ x := contDiff_derCoef (H.smooth₁ x)
  smooth₂ x := contDiff_derCoef (H.smooth₂ x)
  anti p hp ζ z hz v := by
    have h1 := H.hasDerivAt hp ζ z
    have a1 := (ContinuousLinearMap.apply ℝ E (X.j.J z v)).hasFDerivAt.comp_hasDerivAt 0 h1
    have a2 := ((-(D.JJ.J z)).comp (ContinuousLinearMap.apply ℝ E v)).hasFDerivAt.comp_hasDerivAt
      0 h1
    refine a1.unique (a2.congr_of_eventuallyEq ?_)
    filter_upwards [eventually_line hp ζ] with t ht using H.anti _ ht ζ z hz v
  node p hp ζ z hz := by
    refine (H.hasDerivAt hp ζ z).unique ((hasDerivAt_const 0 (0 : E2 →L[ℝ] E)).congr_of_eventuallyEq ?_)
    filter_upwards [eventually_line hp ζ] with t ht using H.node _ ht ζ z hz
  disc p hp ζ i q hq := by
    have h1 := H.hasDerivAt hp ζ ((A.disc i).symm (stripDisc q))
    have h2 := ((rd (A.discQ i) (u ((A.disc i).symm (stripDisc q)))).comp (ContinuousLinearMap.apply ℝ E
      (GWMemoir.P1soHolChart.Dsymm (A.disc i) (stripDisc q) (dStrip q)))).hasFDerivAt.comp_hasDerivAt 0 h1
    exact h2.unique (H.hasDerivAt_disc hp ζ i hq)
  neck p hp ζ x q hq := by
    have h1 := H.hasDerivAt hp ζ (A.neckPt x q)
    have h2 := ((rd (A.neckQ x) (u (A.neckPt x q))).comp (ContinuousLinearMap.apply ℝ E
      (GWMemoir.P1soHolChart.Dsymm (A.neck x) (expPolar q) (dPolar q)))).hasFDerivAt.comp_hasDerivAt 0 h1
    exact h2.unique (H.hasDerivAt_neck hp ζ x hq)

/-! ## 5. The family of forms is sc-smooth -/

variable (D) in
/-- The pairs `(p, ζ)`. -/
abbrev parTwo : ScBanach := D.par.prod h.sections

/-- **The forms `Ξ(p, ζ)` are sc-smooth in `(p, ζ)`**, for all sections `ζ`. -/
theorem IsJet.exists_family (H : D.IsJet Ξ O Λ r Φ₁ Φ₂ P₁ P₂ R) :
    ∃ F : D.parTwo 0 → h.forms D.JJ 0, IsScSmooth (D.dom ×ˢ univ) F ∧
      ∀ y ∈ D.dom ×ˢ (univ : Set (h.sections 0)), h.form D.JJ (F y) = Ξ y.1 y.2 := by
  have hUo : IsOpen (D.dom ×ˢ (univ : Set (h.sections 0))) := isOpen_dom.prod isOpen_univ
  have hU : IsScDomain D.parTwo (D.dom ×ˢ (univ : Set (h.sections 0))) := by
    have := (isScDomain_univ D.parTwo).inter_isOpen hUo
    rwa [univ_inter] at this
  have sζ : IsScSmooth (F := h.sections) (D.dom ×ˢ (univ : Set (h.sections 0)))
      fun y : D.parTwo 0 => y.2 :=
    (ScBanach.prodSndOp D.par h.sections).isScSmooth hU
  have sa : IsScSmooth (F := ScBanach.const (X.nodes → ℂ)) (D.dom ×ˢ (univ : Set (h.sections 0)))
      fun y : D.parTwo 0 => D.aOf y.1 :=
    ((ScBanach.prodFstOp (ScBanach.const (X.nodes → ℂ)) ((ScBanach.const W).prod h.sections)).comp
      (ScBanach.prodFstOp D.par h.sections)).isScSmooth hU
  have sv : IsScSmooth (F := ScBanach.const W) (D.dom ×ˢ (univ : Set (h.sections 0)))
      fun y : D.parTwo 0 => D.vOf y.1 :=
    ((ScBanach.prodFstOp (ScBanach.const W) h.sections).comp
      ((ScBanach.prodSndOp (ScBanach.const (X.nodes → ℂ)) ((ScBanach.const W).prod h.sections)).comp
        (ScBanach.prodFstOp D.par h.sections))).isScSmooth hU
  have sk : IsScSmooth (F := h.sections) (D.dom ×ˢ (univ : Set (h.sections 0)))
      fun y : D.parTwo 0 => D.kOf y.1 :=
    ((ScBanach.prodSndOp (ScBanach.const W) h.sections).comp
      ((ScBanach.prodSndOp (ScBanach.const (X.nodes → ℂ)) ((ScBanach.const W).prod h.sections)).comp
        (ScBanach.prodFstOp D.par h.sections))).isScSmooth hU
  refine isScSmooth_of_blocks h hUo hU (fun y hy => H.isForm hy.1 y.2) (fun i => ?_) fun x => ?_
  · refine (isScCyl_disc_coef h hUo hU (H.isOpen i) (H.smooth i) sv
      (((isScCyl_discSec h hU sk i).prodMk hU (isScCyl_discSec h hU sζ i)).clm r)
      (fun y _ => r.contDiff.comp ((contDiff_discSec_sec h _ i).prodMk (contDiff_discSec_sec h _ i)))
      (fun y₀ _ q hq => ?_) (fun y hy q hq => H.mem y.1 hy.1 y.2 i q hq) i).congr
      fun y hy => funext fun q => ?_
    · have c1 : ContinuousAt (fun x : D.parTwo 0 × (ℝ × ℝ) =>
          A.discSec (h.sec (D.kOf x.1.1)) i x.2) (y₀, q) :=
        ContinuousAt.comp (g := fun x : h.sections 0 × (ℝ × ℝ) => A.discSec (h.sec x.1) i x.2)
          (f := fun x : D.parTwo 0 × (ℝ × ℝ) => (D.kOf x.1.1, x.2)) (continuousAt_discSec h i _ hq)
          ((continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
            continuous_snd).continuousAt
      have c2 : ContinuousAt (fun x : D.parTwo 0 × (ℝ × ℝ) =>
          A.discSec (h.sec x.1.2) i x.2) (y₀, q) :=
        ContinuousAt.comp (g := fun x : h.sections 0 × (ℝ × ℝ) => A.discSec (h.sec x.1) i x.2)
          (f := fun x : D.parTwo 0 × (ℝ × ℝ) => (x.1.2, x.2)) (continuousAt_discSec h i _ hq)
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousAt
      have c3 : Continuous (fun x : D.parTwo 0 × (ℝ × ℝ) => D.vOf x.1.1) :=
        continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
      exact c3.continuousAt.prodMk ((contDiff_stripDisc.continuous.comp continuous_snd).continuousAt.prodMk
        (r.continuous.continuousAt.comp (c1.prodMk c2)))
    · by_cases hq : discCut q = 0
      · rw [hq, zero_smul, zero_smul]
      · rw [H.disc y.1 hy.1 y.2 i q (lt_of_discCut_ne hq)]
  · refine (isScCyl_neck_coef h hU D.isCutoff R (a := fun y => D.aOf y.1) (fun n => ?_)
      (fun y hy n => norm_a hy.1 n) sk sζ x convex_univ (fun _ _ _ _ => mem_univ _)
      (fun _ _ _ _ => mem_univ _) (fun _ _ => rfl) (fun _ _ => rfl) (H.smooth₁ x) (H.smooth₂ x)
      (P₁ x) (P₂ x)).congr fun y hy => funext fun q => ?_
    · exact IsScSmooth.comp hU (isScDomain_univ _) ((ScOperator.ofConst
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X.nodes => ℂ) n)).isScSmooth
          (isScDomain_univ _)) sa (mapsTo_univ _ _)
    · rcases le_or_gt q.1 0 with hq | hq
      · rw [Real.smoothTransition.zero_of_nonpos hq, zero_smul, zero_smul]
      · rw [H.neck y.1 hy.1 y.2 x q hq]

end Jet

end FillData

end GWMemoir.General
