import GWMemoir.General.FormsAlongMaps
import GWMemoir.General.SectionIso
import GWMemoir.General.MapRegularity
import GWMemoir.CauchyRiemann

/-!
# The bundle `W → Z`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2, pp. 6–8, and §3.6, p. 94.

The points of `W` are the classes of the tuples `(S, j, M, D, u, ξ)`, where `(S, j, M, D, u)` is a stable
map of class `(3, δ₀)` and `ξ` a `(0,1)`-form of class `(2, δ₀)` along `u`.  Two tuples are equivalent
if there is an isomorphism `φ` of the stable maps with `ξ' ∘ Tφ = ξ`.

## Main definitions and results

* **`FormClass.comp_iso`**: the classes `(k, δ)` of forms are preserved by isomorphisms of noded
  surfaces; **`pullbackEquiv`**: `ξ' ↦ ξ' ∘ Tφ` is a linear bijection of the spaces of forms;
  `formClass_mono`.
* `StableMap.fibre`: the fibre over a stable map; `StableMap.fibreAt`: the forms of class `(k, δ)`,
  `2 ≤ k ≤ r`, over a stable map whose map is of class `r`.
* `FormedMap`: the tuples `(S, j, M, D, u, ξ)`; `FormedMap.Equivalent`; **`BundleW`**: the set `W`.
* `StableMap.isoSetoid`, `SpaceZ`: the set `Z`; `BundleW.proj : W → Z`.
* **`BundleW.mk_eq_iff`**, `BundleW.exists_of_proj_eq`: the fibre of `W` over the class of `α` is the
  quotient of the fibre over `α` by the automorphism group of `α`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas P1soHolChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. Forms and isomorphisms of noded surfaces -/

section Iso

variable {n : ℕ} {X X' X'' : NodalSurface n} {w : X.S → Q} {w' : X'.S → Q} {k r : ℕ} {δ : ℝ}

/-- The class `H^k_loc` is preserved by isomorphisms. -/
lemma sobInvHloc_comp_iso {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : X.Iso X')
    {f : X'.S → F} {y : X.S} (h : SobInvHloc k f (g.φ y)) :
    SobInvHloc k (fun z => f (g.φ z)) y := by
  obtain ⟨ψ, hψ, hs, -⟩ := p1so_exists_holChart X' (g.φ y)
  refine (LocClass.iff_hol (holChart_comp_iso g hψ) (by
    rw [OpenPartialHomeomorph.trans_source]; simpa using hs) _).2 ?_
  exact ((LocClass.iff_hol hψ hs f).1 h).congr (Eventually.of_forall fun z =>
    (congrArg f (g.φ.apply_symm_apply (ψ.symm z))).symm)

/-- `Tφ` in the charts `κ ∘ φ` and `κ`. -/
lemma T_Dsymm_comp_iso (g : X.Iso X') {κ : OpenPartialHomeomorph X'.S ℂ} (hκ : P1soHolChart X' κ)
    {z : ℂ} (hz : z ∈ κ.target) (v : ℂ) :
    g.T ((g.φ.toHomeomorph.toOpenPartialHomeomorph.trans κ).symm z)
      (Dsymm (g.φ.toHomeomorph.toOpenPartialHomeomorph.trans κ) z v) = Dsymm κ z v := by
  have h1 : Dsymm (g.φ.toHomeomorph.toOpenPartialHomeomorph.trans κ) z v =
      g.symm.T (κ.symm z) (Dsymm κ z v) :=
    congrArg (fun T : ℂ →L[ℝ] E2 => T v) (mfderiv_comp z
      (g.φ.symm.contMDiff.mdifferentiable (by simp) (κ.symm z)) (hκ.mdiff_symm hz))
  have h2 : ∀ (y : X'.S) (x : X.S), g.φ x = y → ∀ v, g.T x (g.symm.T y v) = v := by
    rintro y x rfl v; exact g.T_symm_T x v
  rw [h1]
  exact h2 _ _ (g.φ.apply_symm_apply _) _

/-- **The classes of forms are preserved by isomorphisms.** -/
theorem FormClass.comp_iso (g : X.Iso X') {ξ : Form E X'} (h : FormClass w' k δ ξ) :
    FormClass (fun z => w' (g.φ z)) k δ (g.pullbackForm ξ) := by
  have hsrc : ∀ (κ : OpenPartialHomeomorph X'.S ℂ) (y : X.S),
      y ∈ (g.φ.toHomeomorph.toOpenPartialHomeomorph.trans κ).source ↔ g.φ y ∈ κ.source :=
    fun κ y => by rw [OpenPartialHomeomorph.trans_source]; simp
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨κ, hκ, hyκ, ψ, hψ, hs, h1⟩ := h.1 (g.φ y) fun hn => hy ((isoMap_mem_nodalPts_iff g).1 hn)
    refine ⟨_, holChart_comp_iso g hκ, (hsrc κ y).2 hyκ, ψ, hψ, hs,
      sobInvHloc_congr (sobInvHloc_comp_iso g h1) ?_⟩
    filter_upwards [(g.φ.continuous.continuousAt).preimage_mem_nhds (κ.open_source.mem_nhds hyκ)]
      with z hz
    have h2 := T_Dsymm_comp_iso g hκ (κ.map_source hz) 1
    have h3 : (g.φ.toHomeomorph.toOpenPartialHomeomorph.trans κ).symm (κ (g.φ z)) = z :=
      (g.φ.toHomeomorph.toOpenPartialHomeomorph.trans κ).left_inv ((hsrc κ z).2 hz)
    rw [h3] at h2
    exact congrArg (fun v => rd ψ (w' (g.φ z)) (ξ (g.φ z) v)) h2.symm
  · obtain ⟨κ, hκ, hyκ, h0, ψ, hψ, hs, h1⟩ := h.2 (g.φ y) ((isoMap_mem_nodalPts_iff g).2 hy)
    refine ⟨_, holChart_comp_iso g hκ, (hsrc κ y).2 hyκ, h0, ψ, hψ, hs, ?_⟩
    obtain ⟨s₁, hs₁⟩ := eventually_polar_near (P := fun _ => True) hyκ h0 (Eventually.of_forall
      fun _ => trivial)
    refine h1.congr (s₁ := s₁) fun p hp => ?_
    have h4 : g.φ ((g.φ.toHomeomorph.toOpenPartialHomeomorph.trans κ).symm (expPolar p)) =
        κ.symm (expPolar p) := g.φ.apply_symm_apply _
    have h5 := T_Dsymm_comp_iso g hκ (hs₁ p hp).1 (dPolar p)
    have key : ∀ (y : X.S) (y' : X'.S) (v : E2) (v' : E2), g.φ y = y' → g.T y v = v' →
        rd ψ (w' y') (ξ y' v') = rd ψ (w' (g.φ y)) (ξ (g.φ y) (g.T y v)) := by
      rintro y _ v _ rfl rfl; rfl
    exact key _ _ _ _ h4 h5

/-- The classes decrease with `k` and with the weight. -/
lemma formClass_mono {k' : ℕ} {δ' : ℝ} {ξ : Form E X} (h : FormClass w k δ ξ) (hk : k' ≤ k)
    (h0 : 0 ≤ δ') (hδ : δ' ≤ δ) : FormClass w k' δ' ξ := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨κ, hκ, hyκ, ψ, hψ, hs, h1⟩ := h.1 y hy
    exact ⟨κ, hκ, hyκ, ψ, hψ, hs, LocClass.mono hk h1⟩
  · obtain ⟨κ, hκ, hyκ, h0', ψ, hψ, hs, h1⟩ := h.2 y hy
    refine ⟨κ, hκ, hyκ, h0', ψ, hψ, hs, ?_⟩
    have h2 : EndClass k δ (polarRead w κ ψ ξ) 0 :=
      h1.congr (s₁ := 0) fun p _ => (sub_zero _).symm
    exact P1WiEnd.congr ((h2.mono hk).mono_weight h0 hδ) (s₁ := 0) fun p _ => sub_zero _

variable {K : X.S → E →L[ℝ] E} {K' : X'.S → E →L[ℝ] E}

lemma pullbackForm_mem_formsAlong (g : X.Iso X') (hK : IsComplexAlong r w K)
    (hK' : IsComplexAlong r w' K') (hw : ∀ z, w' (g.φ z) = w z) (hKK : ∀ z, K' (g.φ z) = K z)
    (hk : 2 ≤ k) (hkr : k ≤ r) (hδ : 0 ≤ δ) {ξ : Form E X'} (h : ξ ∈ formsAlong hK' hk hkr hδ) :
    g.pullbackForm ξ ∈ formsAlong hK hk hkr hδ := by
  refine ⟨fun y hy v => ?_, fun y hy => ?_, ?_⟩
  · change ξ (g.φ y) (g.T y (X.j.J y v)) = -(K y (ξ (g.φ y) (g.T y v)))
    rw [g.T_j, h.1 _ fun hn => hy ((isoMap_mem_nodalPts_iff g).1 hn), hKK]
  · change (ξ (g.φ y)).comp (g.T y) = 0
    rw [h.2.1 _ ((isoMap_mem_nodalPts_iff g).2 hy), ContinuousLinearMap.zero_comp]
  · have h1 := h.2.2.comp_iso g
    rwa [show (fun z => w' (g.φ z)) = w from funext hw] at h1

lemma pullbackForm_symm (g : X.Iso X') (ξ : Form E X) :
    g.pullbackForm (g.symm.pullbackForm ξ) = ξ := by
  funext y; ext v
  change ξ (g.φ.symm (g.φ y)) (g.symm.T (g.φ y) (g.T y v)) = ξ y v
  rw [g.symm_T_T]
  exact congrArg (fun x => ξ x v) (g.φ.symm_apply_apply y)

lemma pullbackForm_symm' (g : X.Iso X') (ξ : Form E X') :
    g.symm.pullbackForm (g.pullbackForm ξ) = ξ := g.pullbackForm_injective
  (pullbackForm_symm g _)

lemma pullbackForm_trans (g : X.Iso X') (g' : X'.Iso X'') (ξ : Form E X'') :
    (g.trans g').pullbackForm ξ = g.pullbackForm (g'.pullbackForm ξ) := by
  funext y; ext v
  have h1 : (g.trans g').T y = (g'.T (g.φ y)).comp (g.T y) :=
    mfderiv_comp y (g'.φ.contMDiff.mdifferentiable (by simp) _)
      (g.φ.contMDiff.mdifferentiable (by simp) y)
  exact congrArg (fun T : E2 →L[ℝ] E2 => ξ (g'.φ (g.φ y)) (T v)) h1

lemma pullbackForm_refl (ξ : Form E X) : (NodalSurface.Iso.refl X).pullbackForm ξ = ξ := by
  funext y; ext v
  exact congrArg (fun T : E2 →L[ℝ] E2 => ξ y (T v)) mfderiv_id

/-- `ξ ∘ Tg⁻¹` is the form of `GWMemoir.General.SplicingSymmetry`, up to the notation. -/
lemma pullbackForm_eq_iff (g : X.Iso X') {ξ : Form E X} {ξ' : Form E X'} :
    g.pullbackForm ξ' = ξ ↔ ξ' = g.symm.pullbackForm ξ :=
  ⟨fun h => by rw [← h, pullbackForm_symm'], fun h => by rw [h, pullbackForm_symm]⟩

/-- **`ξ' ↦ ξ' ∘ Tφ` as a linear bijection** of the spaces of `(0,1)`-forms of class `(k, δ)`. -/
def pullbackEquiv (g : X.Iso X') (hK : IsComplexAlong r w K) (hK' : IsComplexAlong r w' K')
    (hw : ∀ z, w' (g.φ z) = w z) (hKK : ∀ z, K' (g.φ z) = K z) (hk : 2 ≤ k) (hkr : k ≤ r)
    (hδ : 0 ≤ δ) : formsAlong hK' hk hkr hδ ≃ₗ[ℝ] formsAlong hK hk hkr hδ where
  toFun ξ := ⟨g.pullbackForm ξ.1, pullbackForm_mem_formsAlong g hK hK' hw hKK hk hkr hδ ξ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ξ := ⟨g.symm.pullbackForm ξ.1, pullbackForm_mem_formsAlong g.symm hK' hK
    (fun z => by rw [← hw]; exact congrArg w' (g.φ.apply_symm_apply z))
    (fun z => by rw [← hKK]; exact congrArg K' (g.φ.apply_symm_apply z)) hk hkr hδ ξ.2⟩
  left_inv ξ := Subtype.ext (pullbackForm_symm' g ξ.1)
  right_inv ξ := Subtype.ext (pullbackForm_symm g ξ.1)

end Iso

/-! ## 2. The fibres over the stable maps -/

variable {om : SymplecticForm E Q} {m : ℕ} {δ₀ : ℝ} (J : AlmostComplexStructure E Q)

/-- The map of a stable map of class `(3, δ₀)` is of class `(3, 0)`. -/
lemma mapClass_zero (hδ : 0 ≤ δ₀) (α : StableMap om m 3 δ₀) : MapClass (E := E) 3 0 α.u :=
  (StableMap.mapClass le_rfl hδ α).mono le_rfl le_rfl hδ

/-- **The `(0,1)`-forms of class `(k, δ)` over a stable map** whose map is of class `r`, `2 ≤ k ≤ r`.
For `r = 3 + n`, `k = 2 + i`, `δ = δ_i`, `0 ≤ i ≤ n + 1` this is the fibre of bi-level `(n, i)`. -/
def _root_.GWMemoir.StableMap.fibreAt (α : StableMap om m 3 δ₀) {r k : ℕ} {δ : ℝ} (hr : 3 ≤ r)
    (hα : MapClass (E := E) r 0 α.u) (hk : 2 ≤ k) (hkr : k ≤ r) (hδ : 0 ≤ δ) :
    Submodule ℝ (Form E α.dom) := formsAlong (.of J hr hα) hk hkr hδ

/-- **The fibre of `W` over a stable map**: the `(0,1)`-forms of class `(2, δ₀)`. -/
def _root_.GWMemoir.StableMap.fibre (hδ : 0 ≤ δ₀) (α : StableMap om m 3 δ₀) :
    Submodule ℝ (Form E α.dom) := α.fibreAt J le_rfl (mapClass_zero hδ α) le_rfl (by norm_num) hδ

/-- An isomorphism `φ : α → α'` induces the linear bijection `ξ' ↦ ξ' ∘ Tφ` of the fibres. -/
def _root_.GWMemoir.StableMap.Iso.fibreEquiv (hδ : 0 ≤ δ₀) {α α' : StableMap om m 3 δ₀}
    (φ : StableMap.Iso α α') : α'.fibre J hδ ≃ₗ[ℝ] α.fibre J hδ :=
  pullbackEquiv φ.φ (.of J le_rfl (mapClass_zero hδ α)) (.of J le_rfl (mapClass_zero hδ α')) φ.comm
    (fun z => congrArg J.J (φ.comm z)) le_rfl (by norm_num) hδ

lemma fibreEquiv_apply (hδ : 0 ≤ δ₀) {α α' : StableMap om m 3 δ₀} (φ : StableMap.Iso α α')
    (ξ : α'.fibre J hδ) : (φ.fibreEquiv J hδ ξ).1 = φ.φ.pullbackForm ξ.1 := rfl

/-! ## 3. The sets `Z` and `W` -/

variable (om m) in
/-- Isomorphic stable maps. -/
def isoSetoid (δ₀ : ℝ) : Setoid (StableMap om m 3 δ₀) where
  r α β := Nonempty (StableMap.Iso α β)
  iseqv := ⟨fun α => ⟨.refl α⟩, fun ⟨φ⟩ => ⟨φ.symm⟩, fun ⟨φ⟩ ⟨φ'⟩ => ⟨φ.trans φ'⟩⟩

variable (om m) in
/-- **The set `Z`** of the classes of stable maps of class `(3, δ₀)`. -/
def SpaceZ (δ₀ : ℝ) : Type 1 := Quotient (isoSetoid om m δ₀)

variable (om m) in
/-- **The tuples `(S, j, M, D, u, ξ)`.** -/
structure FormedMap (hδ : 0 ≤ δ₀) where
  map : StableMap om m 3 δ₀
  form : map.fibre J hδ

variable {J} {hδ : 0 ≤ δ₀}

/-- **`(S, j, M, D, u, ξ) ∼ (S', j', M', D', u', ξ')`** if `ξ' ∘ Tφ = ξ` for an isomorphism `φ` of the
stable maps. -/
def FormedMap.Equivalent (x y : FormedMap om m J hδ) : Prop :=
  ∃ φ : StableMap.Iso x.map y.map, φ.φ.pullbackForm y.form.1 = x.form.1

variable (om m J hδ) in
/-- The equivalence of tuples. -/
def formedSetoid : Setoid (FormedMap om m J hδ) where
  r := FormedMap.Equivalent
  iseqv := ⟨fun x => ⟨.refl x.map, pullbackForm_refl _⟩,
    fun ⟨φ, h⟩ => ⟨φ.symm, ((pullbackForm_eq_iff φ.φ).1 h).symm⟩,
    fun ⟨φ, h⟩ ⟨φ', h'⟩ => ⟨φ.trans φ', (pullbackForm_trans φ.φ φ'.φ _).trans (by rw [h', h])⟩⟩

variable (om m J hδ) in
/-- **The set `W`** of the classes of the tuples `(S, j, M, D, u, ξ)`. -/
def BundleW : Type 1 := Quotient (formedSetoid om m J hδ)

namespace BundleW

/-- The class `[S, j, M, D, u, ξ]`. -/
def mk (x : FormedMap om m J hδ) : BundleW om m J hδ := Quotient.mk _ x

/-- **The projection `W → Z`.** -/
def proj : BundleW om m J hδ → SpaceZ om m δ₀ :=
  Quotient.map FormedMap.map fun _ _ ⟨φ, _⟩ => ⟨φ⟩

lemma proj_mk (x : FormedMap om m J hδ) : proj (mk x) = Quotient.mk _ x.map := rfl

/-- **Two elements of the fibre over `α`** define the same point of `W` if and only if they are
equivalent under the automorphism group of `α`. -/
theorem mk_eq_iff {α : StableMap om m 3 δ₀} {ξ ξ' : α.fibre J hδ} :
    mk ⟨α, ξ⟩ = mk ⟨α, ξ'⟩ ↔ ∃ g : StableMap.Iso α α, g.fibreEquiv J hδ ξ' = ξ :=
  Quotient.eq.trans (exists_congr fun g =>
    (Subtype.ext_iff (a1 := g.fibreEquiv J hδ ξ') (a2 := ξ)).symm)

/-- **Every point of `W` over the class of `α`** is the class of an element of the fibre over `α`. -/
theorem exists_of_proj_eq {α : StableMap om m 3 δ₀} {x : BundleW om m J hδ}
    (h : proj x = Quotient.mk _ α) : ∃ ξ : α.fibre J hδ, mk ⟨α, ξ⟩ = x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    obtain ⟨φ⟩ : Nonempty (StableMap.Iso x.map α) := Quotient.eq.1 h
    refine ⟨φ.symm.fibreEquiv J hδ x.form, Quotient.sound ⟨φ.symm, rfl⟩⟩

end BundleW

end GWMemoir.General
