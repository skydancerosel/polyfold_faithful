import GWMemoir.General.TransportForms
import GWMemoir.General.GluedFibres
import GWMemoir.General.GluedMapSymmetry

/-!
# The form `Ξ(a, v, η, ξ)` of (3.9)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, (3.9), p. 93.

Let `𝒟`, `A` be the data of the gluing for a nodal surface `(S, j, D)` and a smooth map `u` with equal
values at the nodal pairs, `a` a small gluing parameter, `j(v)` a complex structure which is `j` on the
discs, and `η` a section of class `(m, δ')`, `m ≥ 3`, with `π_a η = η`.  Then

`Ξ(a, v, η, ξ)(z) = Γ[⊕_a exp_u(η)(z), ⊕_a u(z)] ∘ ⊕̂_a(ξ)(z) ∘ δ(a, v)(z)`

is a complex anti-linear map `(T_zS_a, j(a, v)) → (T Q, J)` along `⊕_a exp_u(η)`.  For `2 ≤ k ≤ m` and
every weight the map `ξ ↦ Ξ(a, v, η, ξ)` is a linear bijection from the `(0,1)`-forms `ξ` along `u` of
class `(k, δ)` with `ρ_a ξ = ξ` onto the `(0,1)`-forms of class `(k, δ)` along `⊕_a exp_u(η)` over the
noded surface `(S_a, j(a, v), M_a, D_a)`.

## Main results

* `SmallDiskStructure.liftedForm`: the form `Ξ`; **`SmallDiskStructure.liftEquiv`**: the bijection.
* **`SmallDiskStructure.liftedForm_core`**: its values on the core;
  **`SmallDiskStructure.liftedForm_neck`**: on the necks `Γ` is `½ (1 - J_ψ J_ψ)` in the chart of `Q`.
* **`SmallDiskStructure.metricNorm_glueSection_lt`**: if `|η|_g < ε` for a metric which is flat in the
  charts at the nodal values, then `|⊕_a η|_g < ε`.
* `mem_formsAlong_iff_isForm`: along smooth maps the spaces `formsAlong` are the spaces `formLevel`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {X : NodalSurface n} {u : X.S → Q} {k m : ℕ} {δ δ' : ℝ}

/-! ## 1. Forms along smooth maps -/

/-- Along a smooth map the space `formsAlong` consists of the continuous forms of class `(k, δ)`. -/
lemma mem_formsAlong_iff_isForm {JJ : ComplexAlong (E := E) u} (hK : IsComplexAlong m u JJ.J)
    (hk : 2 ≤ k) (hkm : k ≤ m) (hδ : 0 ≤ δ) {ξ : Form E X} :
    ξ ∈ formsAlong hK hk hkm hδ ↔ IsForm JJ ξ ∧ FormClass u k δ ξ :=
  ⟨fun h => ⟨⟨h.1, fun y hy => (h.2.2.1 y hy).cont, h.2.1⟩, h.2.2⟩,
    fun h => ⟨h.1.anti, h.1.node, h.2⟩⟩

/-- The spaces `formLevel` and `formsAlong` along a smooth map. -/
def formLevelEquiv {JJ : ComplexAlong (E := E) u} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    (hK : IsComplexAlong m u JJ.J) (hk : 2 ≤ k) (hkm : k ≤ m) (hδ : 0 ≤ δ) :
    formLevel JJ hu k hδ ≃ₗ[ℝ] formsAlong hK hk hkm hδ where
  toFun ξ := ⟨ξ.1.1, (mem_formsAlong_iff_isForm hK hk hkm hδ).2 ⟨ξ.1.2, ξ.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ξ := ⟨⟨ξ.1, ((mem_formsAlong_iff_isForm hK hk hkm hδ).1 ξ.2).1⟩, ξ.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The spaces along equal maps are equal. -/
lemma formsAlong_congr {w w' : X.S → Q} {K K' : X.S → E →L[ℝ] E} (hK : IsComplexAlong m w K)
    (hK' : IsComplexAlong m w' K') (e : w = w') (e' : K = K') (hk : 2 ≤ k) (hkm : k ≤ m)
    (hδ : 0 ≤ δ) : formsAlong hK hk hkm hδ = formsAlong hK' hk hkm hδ := by
  subst e; subst e'; rfl

/-- `Γ` for equal vectors of `TQ`. -/
lemma transport_congr {J : AlmostComplexStructure E Q} {L : LocalAddition E Q} {q q' : Q} {v v' : E}
    (h : (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) = ⟨q', v'⟩) (b : E) :
    L.transport J q v b = L.transport J q' v' b := by
  cases h; rfl

namespace SmallDiskStructure

open HolAtlas (rd rdInv rd_rdInv rdInv_rd)

variable {𝒟 : SmallDiskStructure X} {A : HolAtlas (E := E) X u} {β : ℝ → ℝ} {a : GluingPar X}
  {κ : AlmostComplexStructure E2 X.S} {σ : ℝ} {T : Set X.S} {J : AlmostComplexStructure E Q}
  {L : LocalAddition E Q} {η : Section E X} {ξ : Form E X} {p : X.S}
  (h : 𝒟.IsGluingData A) (hβ : IsCutoff β) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

/-! ## 2. The form `Ξ` -/

variable (J L) in
/-- **The form `Ξ(a, v, η, ξ) = Γ[⊕_a exp_u(η), ⊕_a u] ∘ ⊕̂_a(ξ) ∘ δ(a, v)`** of (3.9), with
`⊕_a exp_u(η) = exp_{⊕_a u}(⊕_a η)`. -/
def liftedForm (hκ : 𝒟.AgreesOn κ) (η : Section E X) (ξ : Form E X) :
    𝒟.Glued a.toPlumbing → E2 →L[ℝ] E :=
  transportForm (X := 𝒟.glue a κ hκ) J L (𝒟.gluedMap a.toPlumbing β A.neckQ u)
    (𝒟.glueSection A β a η) (glueFormShift (ComplexAlong.of (X := 𝒟.glue a X.j agreesOn_j) J
      (contMDiff_gluedMap_of h hβ hu)) hκ ξ)

lemma liftedForm_apply (hκ : 𝒟.AgreesOn κ) (z : 𝒟.Glued a.toPlumbing) (v : E2) :
    liftedForm J L h hβ hu hκ η ξ z v =
      L.transport J (𝒟.gluedMap a.toPlumbing β A.neckQ u z) (𝒟.glueSection (E := E) A β a η z)
        (glueFormShift (ComplexAlong.of (X := 𝒟.glue a X.j agreesOn_j) J
          (contMDiff_gluedMap_of h hβ hu)) hκ ξ z v) := rfl

variable (hD : A.DeepNecks σ T) (hs : HolAtlas.SmallFor σ a.1) (hκ : 𝒟.AgreesOn κ)
  (hS : A.IsSeparated) (hi : ∀ y, Function.Injective (shiftJ X.j κ y))

include h hβ in
/-- The glued map of a smooth map is of every class. -/
lemma mapClass_gluedMap_of (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hm : 3 ≤ m) :
    MapClass (X := 𝒟.glue a κ hκ) (E := E) m 0 (𝒟.gluedMap a.toPlumbing β A.neckQ u) :=
  mapClass_gluedMap hκ hβ h.glueCharts (longNecks_toPlumbing a) hm
    (MapClass.of_contMDiff hu hm le_rfl (by positivity))

include h hβ hD hs in
/-- The glued section `⊕_a η` is of class `m`. -/
lemma secClass_glueSection_zero (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hm : 3 ≤ m) (hδ' : 0 ≤ δ')
    (hη : SecClass m δ' u η) (hη' : η ∈ HolAtlas.fixedSections hD hs hβ hu.continuous) :
    SecClass (X := 𝒟.glue a κ hκ) m 0 (𝒟.gluedMap a.toPlumbing β A.neckQ u)
      (𝒟.glueSection A β a η) :=
  (secClass_glueSection_iff h hβ hD hs hκ hm le_rfl
    (MapClass.of_contMDiff hu hm le_rfl (by positivity)) hη').2 (hη.mono le_rfl le_rfl hδ')

/-- **The map `ξ ↦ Ξ(a, v, η, ξ)` on every level**: for a map `w'` equal to
`exp_{⊕_a u}(⊕_a η) = ⊕_a exp_u(η)`, a linear bijection from the `(0,1)`-forms `ξ` along `u` of class
`(k, δ)` with `ρ_a ξ = ξ` onto the `(0,1)`-forms of class `(k, δ)` along `w'` over
`(S_a, j(a, v), M_a, D_a)`, `2 ≤ k ≤ m`. -/
def liftEquiv (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (hη : SecClass m δ' u η) (hη' : η ∈ HolAtlas.fixedSections hD hs hβ hu.continuous)
    (hU : ∀ z : 𝒟.Glued a.toPlumbing, (⟨𝒟.gluedMap a.toPlumbing β A.neckQ u z,
      𝒟.glueSection (E := E) A β a η z⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ transportUnits L J)
    {w' : 𝒟.Glued a.toPlumbing → Q} (hw' : MapClass (X := 𝒟.glue a κ hκ) (E := E) m 0 w')
    (e : ∀ z, w' z = L.ex ⟨𝒟.gluedMap a.toPlumbing β A.neckQ u z,
      𝒟.glueSection (E := E) A β a η z⟩) :
    HolAtlas.fixedFormLevel hβ hD hs (ComplexAlong.of J hu) h.disjointNecks k hδ hu ≃ₗ[ℝ]
      formsAlong (X := 𝒟.glue a κ hκ) (.of J hm hw') hk hkm hδ :=
  ((glueFormLevelEquiv h hβ hD hs hκ (fitsAlong_of J hu (contMDiff_gluedMap_of h hβ hu)) hu hS hi
      hδ).trans (formLevelEquiv (X := 𝒟.glue a κ hκ) (contMDiff_gluedMap_of h hβ hu)
        (.of J hm (mapClass_gluedMap_of h hβ hκ hu hm)) hk hkm hδ)).trans
    ((transportEquiv (X := 𝒟.glue a κ hκ) (J := J) (L := L) hm hk hkm hδ
      (mapClass_gluedMap_of h hβ hκ hu hm)
      (secClass_glueSection_zero h hβ hD hs hκ hu hm hδ' hη hη') hU).trans
      (LinearEquiv.ofEq _ _ (formsAlong_congr (X := 𝒟.glue a κ hκ) _ _ (funext fun z => (e z).symm)
        (funext fun z => congrArg J.J (e z).symm) hk hkm hδ)))

lemma liftEquiv_apply (hm : 3 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (hη : SecClass m δ' u η) (hη' : η ∈ HolAtlas.fixedSections hD hs hβ hu.continuous)
    (hU : ∀ z : 𝒟.Glued a.toPlumbing, (⟨𝒟.gluedMap a.toPlumbing β A.neckQ u z,
      𝒟.glueSection (E := E) A β a η z⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ transportUnits L J)
    {w' : 𝒟.Glued a.toPlumbing → Q} (hw' : MapClass (X := 𝒟.glue a κ hκ) (E := E) m 0 w')
    (e : ∀ z, w' z = L.ex ⟨𝒟.gluedMap a.toPlumbing β A.neckQ u z,
      𝒟.glueSection (E := E) A β a η z⟩)
    (ξ : HolAtlas.fixedFormLevel hβ hD hs (ComplexAlong.of J hu) h.disjointNecks k hδ hu) :
    (liftEquiv h hβ hu hD hs hκ hS hi hm hk hkm hδ hδ' hη hη' hU hw' e ξ).1 =
      liftedForm J L h hβ hu hκ η ξ.1.1 := rfl

/-! ## 3. The values -/

include h hβ hu in
/-- On the core the vectors `⊕_a η` are the vectors `η`. -/
lemma vec_glueSection_core (hη : IsContSection u η) (hm : IsMatchingSection X η)
    (hp : p ∈ A.glueCore a.1) :
    (⟨𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p),
      𝒟.glueSection (E := E) A β a η (𝒟.proj a.toPlumbing p)⟩ : TangentBundle 𝓘(ℝ, E) Q) =
        vecAt u η p :=
  Bundle.TotalSpace.ext (gluedMap_core hβ h.glueCharts ((HolAtlas.mem_glueCore_iff_disk h).1 hp))
    (heq_of_eq (glueSection_core h hβ hu.continuous hη hm hp))

include h hβ hu hS in
/-- **On the core**, `Ξ(a, v, η, ξ) = Γ[exp_u(η), u] ∘ ξ ∘ δ(v)`. -/
theorem liftedForm_core (hη : IsContSection u η) (hm : IsMatchingSection X η)
    (hξ : IsForm (ComplexAlong.of J hu) ξ) (hp : p ∈ A.glueCore a.1) (v : E2) :
    liftedForm J L h hβ hu hκ η ξ (𝒟.proj a.toPlumbing p) ((𝒟.plumb a.toPlumbing).dproj p v) =
      transportForm J L u η (shiftForm X.j κ ξ) p v := by
  have h2 := glueFormShift_core (JW := ComplexAlong.of (X := 𝒟.glue a X.j agreesOn_j) J
    (contMDiff_gluedMap_of h hβ hu)) hκ h hβ hu hS hξ hp v
  have h3 := liftedForm_apply (J := J) (L := L) (η := η) (ξ := ξ) h hβ hu hκ
    (𝒟.proj a.toPlumbing p) ((𝒟.plumb a.toPlumbing).dproj p v)
  rw [h2] at h3
  rw [h3, transportForm_apply, shiftForm_apply]
  exact transport_congr (vec_glueSection_core h hβ hu hη hm hp) _

include h hβ hu in
/-- The reading of the glued map and of the glued section on a neck. -/
lemma norm_glue_read_lt (hη : IsContSection u η) (hm : IsMatchingSection X η)
    (hL : 𝒟.SmallOnDisks L A.neckQ u η) {x : nodalPts X} (h0 : a.toPlumbing.at' x ≠ 0)
    (hx : p ∈ 𝒟.disk x 1) (hp : p ∈ 𝒟.dom a.toPlumbing) {r : ℝ}
    (hr : ∀ x, ∀ q ∈ 𝒟.cdisk x 1, ‖rd (A.neckQ x) (u q) (η q)‖ < r) :
    ‖A.neckQ x (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p))‖ < 1 ∧
      ‖rd (A.neckQ x) (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p))
        (𝒟.glueSection (E := E) A β a η (𝒟.proj a.toPlumbing p))‖ < r := by
  have hR := relAt_trans h0 hx ((mem_dom_iff (disk_subset_cdisk _ _ hx)).1 hp h0)
  have hx' := disk_subset_cdisk _ _ hx
  have hy' := disk_subset_cdisk _ _ hR.2.2.1
  have hconv : ∀ {v w : E} {r : ℝ}, ‖v‖ < r → ‖w‖ < r →
      ‖weight β (a.toPlumbing.at' x) (𝒟.chart x p) • v +
        (1 - weight β (a.toPlumbing.at' x) (𝒟.chart x p)) • w‖ < r := by
    intro v w r hv hw
    have hw1 := weight_mem hβ (c := a.toPlumbing.at' x) (z := 𝒟.chart x p)
    exact mem_ball_zero_iff.1 ((convex_ball (0 : E) r) (mem_ball_zero_iff.2 hv)
      (mem_ball_zero_iff.2 hw) hw1.1 (sub_nonneg.2 hw1.2) (add_sub_cancel _ _))
  refine ⟨?_, ?_⟩
  · rw [gluedMap_proj hβ hL.charts hp, preGlue_of_mem h0 hx,
      (A.neckQ x).right_inv (by rw [hL.charts.onto]; trivial)]
    refine hconv (hL.map_lt x p hx') ?_
    have := hL.map_lt _ _ hy'
    rwa [hL.charts.partner] at this
  · rw [rd_glueSection h hβ hu.continuous hη hm h0 hx hp, glueRead]
    refine hconv (hr x p hx') ?_
    have := hr _ _ hy'
    rwa [hL.charts.partner] at this

include h hβ hu in
/-- **On the necks**, in the chart `ψ` of `Q` at the nodal value, `Γ` is the flat formula
`½ (1 - J_ψ(ψ(⊕_a exp_u(η))) J_ψ(ψ(⊕_a u)))`. -/
theorem liftedForm_neck (hη : IsContSection u η) (hm : IsMatchingSection X η)
    (hL : 𝒟.SmallOnDisks L A.neckQ u η) {x : nodalPts X} (h0 : a.toPlumbing.at' x ≠ 0)
    (hx : p ∈ 𝒟.disk x 1) (hp : p ∈ 𝒟.dom a.toPlumbing) (v : E2) :
    rd (A.neckQ x) (𝒟.gluedMap a.toPlumbing β A.neckQ (expMap L u η) (𝒟.proj a.toPlumbing p))
        (liftedForm J L h hβ hu hκ η ξ (𝒟.proj a.toPlumbing p) v) =
      gammaFlat (chartStructure J (A.neckQ x) (A.neckQ_mem x) (h.onto x))
        (A.neckQ x (𝒟.gluedMap a.toPlumbing β A.neckQ (expMap L u η) (𝒟.proj a.toPlumbing p)))
        (A.neckQ x (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p)))
        (rd (A.neckQ x) (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p))
          (glueFormShift (ComplexAlong.of (X := 𝒟.glue a X.j agreesOn_j) J
            (contMDiff_gluedMap_of h hβ hu)) hκ ξ (𝒟.proj a.toPlumbing p) v)) := by
  obtain ⟨h1, h2⟩ := norm_glue_read_lt h hβ hu hη hm hL h0 hx hp (r := 2)
    fun x q hq => (hL.sec_le x q hq).trans_lt one_lt_two
  have h3 := rd_transportForm_of_affine (X := 𝒟.glue a κ hκ) (J := J) (L := L)
    (w := 𝒟.gluedMap a.toPlumbing β A.neckQ u) (ζ := 𝒟.glueSection A β a η) (A.neckQ_mem x)
    (h.onto x) (hL.affine x) (z := 𝒟.proj a.toPlumbing p) (gluedMap_mem_source h hβ h0 hp hx)
    (h1.trans one_lt_two) h2 (glueFormShift (ComplexAlong.of (X := 𝒟.glue a X.j agreesOn_j) J
      (contMDiff_gluedMap_of h hβ hu)) hκ ξ) v
  rw [gluedMap_expMap_eq h hβ hu.continuous hη hm hL]
  refine Eq.trans h3 ?_
  exact congrArg (fun b => gammaFlat (chartStructure J (A.neckQ x) (A.neckQ_mem x) (h.onto x)) b
    (A.neckQ x (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p)))
    (rd (A.neckQ x) (𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p))
      (glueFormShift (ComplexAlong.of (X := 𝒟.glue a X.j agreesOn_j) J
        (contMDiff_gluedMap_of h hβ hu)) hκ ξ (𝒟.proj a.toPlumbing p) v)))
    (ex_of_isAffineIn (hL.affine x) (gluedMap_mem_source h hβ h0 hp hx)
      (h1.trans one_lt_two) h2.le).2.symm

/-! ## 4. The length of the glued section -/

include h hβ hu in
/-- **The length of `⊕_a η`**: if `|η|_g < ε` and the metric `g` is the Euclidean metric in the charts at
the nodal values, then `|⊕_a η|_g < ε`. -/
theorem metricNorm_glueSection_lt (hη : IsContSection u η) (hm : IsMatchingSection X η)
    (hL : 𝒟.SmallOnDisks L A.neckQ u η) {g : RiemMetric E Q}
    (hg : ∀ x, IsFlatOver g (A.neckQ x) 4) {ε : ℝ} (hε : ∀ z, metricNorm g (vecAt u η z) < ε)
    (z : 𝒟.Glued a.toPlumbing) : metricNorm g (⟨𝒟.gluedMap a.toPlumbing β A.neckQ u z,
      𝒟.glueSection (E := E) A β a η z⟩ : TangentBundle 𝓘(ℝ, E) Q) < ε := by
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb a.toPlumbing) z
  change metricNorm g (⟨𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p),
    𝒟.glueSection (E := E) A β a η (𝒟.proj a.toPlumbing p)⟩ : TangentBundle 𝓘(ℝ, E) Q) < ε
  rcases core_or_disk (a := a) h p with hz | ⟨x, h0, hx⟩
  · rw [vec_glueSection_core h hβ hu hη hm hz]; exact hε p
  · obtain ⟨h1, h2⟩ := norm_glue_read_lt h hβ hu hη hm hL h0 hx hp (r := ε) fun x q hq => by
      have h3 := metricNorm_of_isFlatOver (hg x) (x := vecAt u η q) (hL.charts.maps x q hq)
        ((hL.map_lt x q hq).trans (by norm_num))
      exact h3 ▸ hε q
    refine lt_of_eq_of_lt (metricNorm_of_isFlatOver (hg x) ?_ (h1.trans (by norm_num))) h2
    exact gluedMap_mem_source h hβ h0 hp hx

end SmallDiskStructure

end GWMemoir.General
