import GWMemoir.General.JFamilyBundleIso
import GWMemoir.General.RegularityExponential

/-!
# The complex linear maps `Γ(exp_p(v), p)` of the lifted families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, p. 93, before (3.9).

The memoir takes a complex connection of `(TQ, J) → Q` and denotes by `Γ(exp_p(v), p) : T_pQ → T_{exp_p(v)}Q` the parallel
transport along the path `t ↦ exp_p(t v)`, `0 ≤ t ≤ 1`.  The construction of the lifted family (3.9) uses these properties of `Γ`:
it is smooth in `(p, v)`, it is complex linear, `Γ(exp_p(v), p) ∘ J(p) = J(exp_p(v)) ∘ Γ(exp_p(v), p)`, and `Γ(p, p) = id`.  A
family with these properties is called a complex trivialization here.  That the parallel transport of a complex connection is one is
the smooth dependence of the solutions of linear ordinary differential equations on parameters; this classical fact is cited, not
proved.  `LocalAddition.transport`, the complex linear part of `d(exp_p)(v)`, is another complex trivialization, and the lifted
families of this project are built with it.

## Main definitions and results

* **`ComplexTrivialization J L`**: the families `Γ`; `ComplexTrivialization.units`: the vectors at which `Γ` is invertible, an
  open neighbourhood of the zero vectors, `ComplexTrivialization.contMDiffAt_inverse`;
* **`ComplexTrivialization.standard`**: the family `LocalAddition.transport`; `ComplexTrivialization.rescale`: the family
  `(1 + |v|²) Γ(exp_p(v), p)`, **`ComplexTrivialization.exists_rescale_ne`**: it is a different one;
* `TangentField J`: smooth fields of `J`-linear maps `T_pQ → T_pQ` which depend on a vector `v ∈ T_pQ`;
  **`ComplexTrivialization.change`**: the field `Γ'(exp_p(v), p)⁻¹ ∘ Γ(exp_p(v), p)` for two families;
* `TangentField.read`: the reading of a field in a chart; `TangentField.contDiffAt_read`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Bundle

noncomputable section

namespace GWMemoir.General

open HolAtlas (rd rdInv)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The families `Γ` -/

/-- **The complex linear maps `Γ(exp_p(v), p) : T_pQ → T_{exp_p(v)}Q`** (memoir, p. 93), for `(p, v)` in an open neighbourhood `O`
of the zero vectors: a smooth family of maps with `Γ ∘ J(p) = J(exp_p(v)) ∘ Γ` and `Γ(p, p) = id`.

In the memoir `Γ(exp_p(v), p)` is the parallel transport of a complex connection along `t ↦ exp_p(t v)`, `0 ≤ t ≤ 1`.  It has these
properties: a complex connection has a complex linear parallel transport, the transport along a constant path is the identity, and
the solutions of a linear ordinary differential equation depend smoothly on parameters.  This is a classical fact, which is not
proved here. -/
structure ComplexTrivialization (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) where
  Γ : TangentBundle 𝓘(ℝ, E) Q → E →L[ℝ] E
  O : Set (TangentBundle 𝓘(ℝ, E) Q)
  isOpen : IsOpen O
  zero_mem : ∀ q : Q, (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ O
  sub : O ⊆ L.O
  smooth : ∀ t₀ ∈ O, ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞
    (inTC (fun t : TangentBundle 𝓘(ℝ, E) Q => t.proj) L.ex Γ t₀) t₀
  comp_J : ∀ t ∈ O, (Γ t).comp (J.J t.proj) = (J.J (L.ex t)).comp (Γ t)
  zero : ∀ q : Q, Γ ⟨q, 0⟩ = ContinuousLinearMap.id ℝ E

namespace ComplexTrivialization

variable {J : AlmostComplexStructure E Q} {L : LocalAddition E Q} (Θ Θ' : ComplexTrivialization J L)

/-- The vectors `(p, v)` for which `Γ(exp_p(v), p)` is invertible. -/
def units : Set (TangentBundle 𝓘(ℝ, E) Q) := {t | t ∈ Θ.O ∧ IsUnit (Θ.Γ t)}

theorem isOpen_units : IsOpen Θ.units := by
  rw [isOpen_iff_mem_nhds]
  rintro t₀ ⟨hO, hu⟩
  have hex := (contMDiffAt_ex_of_mem L (Θ.sub hO)).continuousAt
  have h0 : IsUnit (inTC (fun t : TangentBundle 𝓘(ℝ, E) Q => t.proj) L.ex Θ.Γ t₀ t₀) :=
    (isUnit_inTC_iff (φ := Θ.Γ) (mem_chart_source E _) (mem_chart_source E _)).2 hu
  have h1 : ∀ᶠ t in 𝓝 t₀, IsUnit (inTC (fun t : TangentBundle 𝓘(ℝ, E) Q => t.proj) L.ex Θ.Γ t₀ t) :=
    (Θ.smooth t₀ hO).continuousAt.eventually_mem (Units.isOpen.mem_nhds h0)
  filter_upwards [h1, eventually_mem_chart (E := E) (continuous_proj'.continuousAt (x := t₀)),
    eventually_mem_chart (E := E) hex, Θ.isOpen.mem_nhds hO] with t h1 h2 h3 h4
  exact ⟨h4, (isUnit_inTC_iff (φ := Θ.Γ) h2 h3).1 h1⟩

theorem zero_mem_units (q : Q) : (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ Θ.units :=
  ⟨Θ.zero_mem q, by rw [Θ.zero q]; exact isUnit_one⟩

/-- `Γ⁻¹` is smooth where `Γ` is invertible. -/
theorem contMDiffAt_inverse {t₀ : TangentBundle 𝓘(ℝ, E) Q} (h : t₀ ∈ Θ.units) :
    ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTC L.ex (fun t : TangentBundle 𝓘(ℝ, E) Q => t.proj) (fun t => Ring.inverse (Θ.Γ t)) t₀) t₀ := by
  have hex := (contMDiffAt_ex_of_mem L (Θ.sub h.1)).continuousAt
  obtain ⟨u, hu⟩ := (isUnit_inTC_iff (φ := Θ.Γ) (f := fun t : TangentBundle 𝓘(ℝ, E) Q => t.proj) (g := L.ex) (x₀ := t₀)
    (x := t₀) (mem_chart_source E _) (mem_chart_source E _)).2 h.2
  have h1 := contDiffAt_ringInverse ℝ (n := ∞) u
  rw [hu] at h1
  refine (h1.contMDiffAt.comp t₀ (Θ.smooth t₀ h.1)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_mem_chart (E := E) (continuous_proj'.continuousAt (x := t₀)),
    eventually_mem_chart (E := E) hex, Θ.isOpen_units.mem_nhds h] with t h2 h3 h4
  exact inTC_ringInverse (N := TangentBundle 𝓘(ℝ, E) Q) (f := fun t => t.proj) (g := L.ex) (φ := Θ.Γ) h2 h3 h4.2

lemma Γ_J {t : TangentBundle 𝓘(ℝ, E) Q} (h : t ∈ Θ.O) (e : E) : Θ.Γ t (J.J t.proj e) = J.J (L.ex t) (Θ.Γ t e) :=
  congrArg (fun T : E →L[ℝ] E => T e) (Θ.comp_J t h)

lemma Γ_inverse {t : TangentBundle 𝓘(ℝ, E) Q} (h : t ∈ Θ.units) (e : E) : Θ.Γ t (Ring.inverse (Θ.Γ t) e) = e :=
  congrArg (fun T : E →L[ℝ] E => T e) (Ring.mul_inverse_cancel _ h.2)

lemma inverse_Γ {t : TangentBundle 𝓘(ℝ, E) Q} (h : t ∈ Θ.units) (e : E) : Ring.inverse (Θ.Γ t) (Θ.Γ t e) = e :=
  congrArg (fun T : E →L[ℝ] E => T e) (Ring.inverse_mul_cancel _ h.2)

lemma inverse_J {t : TangentBundle 𝓘(ℝ, E) Q} (h : t ∈ Θ.units) (e : E) :
    Ring.inverse (Θ.Γ t) (J.J (L.ex t) e) = J.J t.proj (Ring.inverse (Θ.Γ t) e) := by
  conv_lhs => rw [← Θ.Γ_inverse h e, ← Θ.Γ_J h.1, Θ.inverse_Γ h]

/-! ## 2. Two families -/

variable (J L) in
/-- **The family with which the lifted families of this project are built**: the complex linear part
`½ (T - J(exp_p(v)) T J(p))` of `T = d(exp_p)(v)`. -/
def standard : ComplexTrivialization J L where
  Γ t := L.transport J t.proj t.2
  O := L.O
  isOpen := L.isOpen
  zero_mem := L.zero_mem
  sub := subset_rfl
  smooth _ h := contMDiffAt_transport L J h
  comp_J t _ := L.transport_comp_J J t.proj t.2
  zero q := L.transport_zero J q

lemma standard_Γ (t : TangentBundle 𝓘(ℝ, E) Q) : (standard J L).Γ t = L.transport J t.proj t.2 := rfl

lemma units_standard : (standard J L).units = transportUnits L J := rfl

/-- `|v|²` is a smooth function on `TQ`. -/
lemma contMDiff_sqLength (g : RiemMetric E Q) :
    ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, ℝ) ∞ fun t : TangentBundle 𝓘(ℝ, E) Q => (g.inner t.proj t.2 t.2 : ℝ) := fun t => by
  have h : ContMDiffAt 𝓘(ℝ, E).tangent (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞ (fun t : TangentBundle 𝓘(ℝ, E) Q =>
      TotalSpace.mk' ℝ (E := Bundle.Trivial Q ℝ) t.proj (g.inner t.proj t.2 t.2)) t := by
    apply ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
    · exact (g.contMDiff t.proj).comp t contMDiff_proj.contMDiffAt
    · exact contMDiffAt_id
    · exact contMDiffAt_id
  exact (contMDiffAt_totalSpace.1 h).2

/-- **The family `(1 + |v|²) Γ(exp_p(v), p)`** for a metric `g` on `Q`. -/
def rescale (g : RiemMetric E Q) : ComplexTrivialization J L where
  Γ t := (1 + g.inner t.proj t.2 t.2 : ℝ) • Θ.Γ t
  O := Θ.O
  isOpen := Θ.isOpen
  zero_mem := Θ.zero_mem
  sub := Θ.sub
  smooth t₀ h := by
    have h1 := (contMDiffAt_const (c := (1 : ℝ))).add ((contMDiff_sqLength g) t₀)
    refine (h1.smul (Θ.smooth t₀ h)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_mem_chart (E := E) (continuous_proj'.continuousAt (x := t₀)),
      eventually_mem_chart (E := E) (contMDiffAt_ex_of_mem L (Θ.sub h)).continuousAt] with t h2 h3
    change inTC _ _ (fun t : TangentBundle 𝓘(ℝ, E) Q => (1 + g.inner t.proj t.2 t.2 : ℝ) • Θ.Γ t) t₀ t =
      (1 + g.inner t.proj t.2 t.2 : ℝ) • inTC (fun t : TangentBundle 𝓘(ℝ, E) Q => t.proj) L.ex Θ.Γ t₀ t
    rw [inTC, inTC, inTangentCoordinates_eq _ _ _ h2 h3, inTangentCoordinates_eq _ _ _ h2 h3]
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul]
  comp_J t h := by
    ext v
    have h1 := Θ.Γ_J h v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, h1]
  zero q := by
    have h : (g.inner q (0 : TangentSpace 𝓘(ℝ, E) q) (0 : TangentSpace 𝓘(ℝ, E) q) : ℝ) = 0 := map_zero _
    change (1 + (g.inner q (0 : TangentSpace 𝓘(ℝ, E) q) (0 : TangentSpace 𝓘(ℝ, E) q) : ℝ)) • Θ.Γ ⟨q, 0⟩ = _
    rw [h, add_zero, one_smul, Θ.zero q]

/-- The two families differ at every vector `v ≠ 0` at which `Γ` is invertible. -/
theorem rescale_ne (g : RiemMetric E Q) {q : Q} {v : E} (hv : v ≠ 0)
    (h : (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ Θ.units) : (Θ.rescale g).Γ ⟨q, v⟩ ≠ Θ.Γ ⟨q, v⟩ := fun h1 => by
  have h2 : (0 : ℝ) < g.inner q v v := g.pos q v hv
  have h3 : (1 + (g.inner q v v : ℝ)) • Θ.Γ ⟨q, v⟩ v = Θ.Γ ⟨q, v⟩ v := congrArg (fun T : E →L[ℝ] E => T v) h1
  have h4 : (g.inner q v v : ℝ) • Θ.Γ ⟨q, v⟩ v = 0 := by rwa [add_smul, one_smul, add_eq_left] at h3
  have h5 := (smul_eq_zero.1 h4).resolve_left h2.ne'
  have h6 := Θ.inverse_Γ h v
  rw [h5, map_zero] at h6
  exact hv h6.symm

/-- **The second family is different from the first one**, over every point of `Q`, if `dim Q > 0`. -/
theorem exists_rescale_ne [Nontrivial E] (g : RiemMetric E Q) (q : Q) :
    ∃ v : E, (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ Θ.units ∧ (Θ.rescale g).Γ ⟨q, v⟩ ≠ Θ.Γ ⟨q, v⟩ := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  have hψ := HolAtlas.chartAt_mem (E := E) q
  have hq := mem_chart_source E q
  let w' : E := rd (chartAt E q) q w
  have hc : ContinuousAt (fun s : ℝ => tvec (chartAt E q) (chartAt E q q, s • w')) 0 :=
    ContinuousAt.comp (g := tvec (chartAt E q)) (f := fun s : ℝ => ((chartAt E q q, s • w') : E × E))
      (contMDiffAt_tvec hψ ((chartAt E q).map_source hq)).continuousAt (by fun_prop)
  have e : ∀ s : ℝ, tvec (chartAt E q) (chartAt E q q, s • w') = (⟨q, s • w⟩ : TangentBundle 𝓘(ℝ, E) Q) := fun s => by
    have := tvec_read hψ hq (s • w)
    rwa [map_smul] at this
  have h0 : Θ.units ∈ 𝓝 (tvec (chartAt E q) (chartAt E q q, (0 : ℝ) • w')) := by
    rw [e, zero_smul]; exact Θ.isOpen_units.mem_nhds (Θ.zero_mem_units q)
  obtain ⟨s, hs, hs0⟩ := (((hc.eventually_mem h0).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  have hs' : (⟨q, s • w⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ Θ.units := by rw [← e]; exact hs
  exact ⟨s • w, hs', Θ.rescale_ne g (smul_ne_zero hs0 hw) hs'⟩

end ComplexTrivialization

/-! ## 3. Fields of linear maps of the tangent spaces -/

/-- **A smooth field of `J`-linear maps `B(p, v) : T_pQ → T_pQ`**, for the vectors `(p, v)` of an open set. -/
structure TangentField (J : AlmostComplexStructure E Q) where
  dom : Set (TangentBundle 𝓘(ℝ, E) Q)
  isOpen : IsOpen dom
  map : TangentBundle 𝓘(ℝ, E) Q → E →L[ℝ] E
  smooth : ∀ t₀ ∈ dom, ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞
    (inTC (fun t : TangentBundle 𝓘(ℝ, E) Q => t.proj) (fun t => t.proj) map t₀) t₀
  comm : ∀ t ∈ dom, ∀ e, map t (J.J t.proj e) = J.J t.proj (map t e)

namespace TangentField

variable {J : AlmostComplexStructure E Q} (B : TangentField J)

/-- The field read in a chart of `Q`, in the coordinates (point, vector). -/
def read (ψ : OpenPartialHomeomorph Q E) (p : E × E) : E →L[ℝ] E :=
  (rd ψ (tvec ψ p).proj).comp ((B.map (tvec ψ p)).comp (rdInv ψ (tvec ψ p).proj))

/-- The domain of the reading. -/
def readDom (ψ : OpenPartialHomeomorph Q E) : Set (E × E) := {p | p.1 ∈ ψ.target ∧ tvec ψ p ∈ B.dom}

variable {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)

include hψ

lemma isOpen_readDom : IsOpen (B.readDom ψ) := isOpen_iff_mem_nhds.2 fun p hp => by
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (ψ.open_target.mem_nhds hp.1),
    (contMDiffAt_tvec hψ hp.1).continuousAt.preimage_mem_nhds (B.isOpen.mem_nhds hp.2)] with q a b using ⟨a, b⟩

theorem contDiffAt_read {p : E × E} (hp : p ∈ B.readDom ψ) : ContDiffAt ℝ ∞ (B.read ψ) p := by
  have t := contMDiffAt_tvec hψ hp.1
  have hs : (tvec ψ p).proj ∈ ψ.source := ψ.map_target hp.1
  have h1 : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (fun p => (tvec ψ p).proj) p :=
    ContMDiffAt.comp (g := fun t : TangentBundle 𝓘(ℝ, E) Q => t.proj) p contMDiff_proj.contMDiffAt t
  have h2 : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E →L[ℝ] E) ∞ (B.read ψ) p :=
    contMDiffAt_read (f := fun p => (tvec ψ p).proj) (g := fun p => (tvec ψ p).proj) (φ := fun p => B.map (tvec ψ p))
      h1 h1 ((B.smooth _ hp.2).comp p t) hψ hψ hs hs
  exact contMDiffAt_iff_contDiffAt.1 h2

theorem contDiffOn_read : ContDiffOn ℝ ∞ (B.read ψ) (B.readDom ψ) := fun _ hp =>
  (B.contDiffAt_read hψ hp).contDiffWithinAt

/-- The values of the reading. -/
lemma read_rd {q : Q} (hq : q ∈ ψ.source) (v e : E) :
    B.read ψ (ψ q, rd ψ q v) (rd ψ q e) = rd ψ q (B.map ⟨q, v⟩ e) := by
  have h : ∀ t : TangentBundle 𝓘(ℝ, E) Q, t = ⟨q, v⟩ →
      rd ψ t.proj (B.map t (rdInv ψ t.proj (rd ψ q e))) = rd ψ q (B.map ⟨q, v⟩ e) := by
    rintro _ rfl
    exact congrArg (fun e => rd ψ q (B.map ⟨q, v⟩ e)) (HolAtlas.rdInv_rd hψ hq e)
  exact h _ (tvec_read hψ hq v)

lemma mem_readDom {q : Q} (hq : q ∈ ψ.source) {v : E} (h : (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ B.dom) :
    (ψ q, rd ψ q v) ∈ B.readDom ψ := ⟨ψ.map_source hq, by rw [tvec_read hψ hq v]; exact h⟩

end TangentField

namespace ComplexTrivialization

variable {J : AlmostComplexStructure E Q} {L : LocalAddition E Q} (Θ Θ' : ComplexTrivialization J L)

/-- **The field `Γ'(exp_p(v), p)⁻¹ ∘ Γ(exp_p(v), p)`** of complex linear maps `T_pQ → T_pQ`, for two families `Γ`, `Γ'`. -/
def change : TangentField J where
  dom := Θ.units ∩ Θ'.units
  isOpen := Θ.isOpen_units.inter Θ'.isOpen_units
  map t := (Ring.inverse (Θ'.Γ t)).comp (Θ.Γ t)
  smooth t₀ h := by
    refine ((Θ'.contMDiffAt_inverse h.2).clm_comp (Θ.smooth t₀ h.1.1)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_mem_chart (E := E) (continuous_proj'.continuousAt (x := t₀)),
      eventually_mem_chart (E := E) (contMDiffAt_ex_of_mem L (Θ.sub h.1.1)).continuousAt] with t a b
    exact inTC_comp (φ := Θ.Γ) (ψ := fun t => Ring.inverse (Θ'.Γ t)) a b a
  comm t h e := by
    change Ring.inverse (Θ'.Γ t) (Θ.Γ t (J.J t.proj e)) = J.J t.proj (Ring.inverse (Θ'.Γ t) (Θ.Γ t e))
    rw [Θ.Γ_J h.1.1, Θ'.inverse_J h.2]

/-- `Γ' ∘ (Γ'⁻¹ ∘ Γ) = Γ`. -/
lemma Γ_change {t : TangentBundle 𝓘(ℝ, E) Q} (h : t ∈ (Θ.change Θ').dom) (e : E) :
    Θ'.Γ t ((Θ.change Θ').map t e) = Θ.Γ t e := Θ'.Γ_inverse h.2 _

end ComplexTrivialization

end GWMemoir.General
