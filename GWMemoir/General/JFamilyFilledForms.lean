import GWMemoir.General.JFamilyComplexIso
import GWMemoir.General.FilledCRSectionSmooth

/-!
# The isomorphisms between the bundles for two almost complex structures, in the filled coordinates

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (3.9), §4.1, (4.2)–(4.5), and Theorem 1.12 with
the paragraph after Remark 1.13.

Let `J'`, `J` be almost complex structures on `Q` and `B` a smooth field of isomorphisms of `TQ` with `B J' = J B`.  In the
coordinates `Ξ = Γ[⊕_a exp_u(η), ⊕_a u] ∘ ⊕̂_a(ξ) ∘ δ` of the lifted families the map `Ξ ↦ B ∘ Ξ` is `ξ ↦ ξ'` with

  `⊕̂_a(ξ') = Γ_J⁻¹ ∘ B ∘ Γ_{J'} ∘ ⊕̂_a(ξ)`,  `⊖̂_a(ξ') = 0 = ⊖̂_a(ξ)`.

As for the Cauchy–Riemann section it is extended to all forms `ξ` along `u` and all sections `η` by the additional equations
`⊖̂_a(ξ') = B(u(x)) ∘ ⊖̂_a(ξ)` on the cylinders of the nodal points `x`.

## Main definitions and results

* `ComplexIso.conj`: the field `Γ_J(exp_p(v), p)⁻¹ ∘ B(exp_p(v)) ∘ Γ_{J'}(exp_p(v), p)` of complex linear maps
  `(T_pQ, J') → (T_pQ, J)`; `ComplexIso.conjRead`: its reading in a chart; `ComplexIso.contDiffOn_conjRead`;
* `HolAtlas.isoGlue`: the map `ζ ↦ Γ_J⁻¹ ∘ B ∘ Γ_{J'} ∘ ζ` of the forms over `S_a`; `HolAtlas.isGluedForm_isoGlue`;
* **`HolAtlas.isoForm`**: the solution `ξ'` of the two equations; `HolAtlas.isForm_isoForm`;
  **`HolAtlas.hatTotalGlue_isoForm`**, **`HolAtlas.hatAntiGlue_isoForm`**: the equations;
  `HolAtlas.projForm_isoForm`: `ρ_a ξ' = ξ'` if `ρ_a ξ = ξ`;
* `HolAtlas.formVal_isoForm`: the values on the necks; `HolAtlas.isoForm_disc`: the values on the discs of the atlas.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff βa F3 glLength glTwist)

noncomputable section

namespace GWMemoir.General

open HolAtlas (rd rdInv)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {J' J : AlmostComplexStructure E Q}

/-! ## 1. The field `Γ_J⁻¹ ∘ B ∘ Γ_{J'}` -/

namespace ComplexIso

variable (B : ComplexIso J' J) (L : LocalAddition E Q)

/-- **The map `Γ_J(exp_p(v), p)⁻¹ ∘ B(exp_p(v)) ∘ Γ_{J'}(exp_p(v), p)`** of `T_pQ`. -/
def conj (t : TangentBundle 𝓘(ℝ, E) Q) : E →L[ℝ] E :=
  (Ring.inverse (L.transport J t.proj t.2)).comp ((B.map (L.ex t)).comp (L.transport J' t.proj t.2))

/-- It is complex linear. -/
lemma conj_J (t : TangentBundle 𝓘(ℝ, E) Q) (e : E) : B.conj L t (J'.J t.proj e) = J.J t.proj (B.conj L t e) := by
  have h1 : L.transport J' t.proj t.2 (J'.J t.proj e) = J'.J (L.ex t) (L.transport J' t.proj t.2 e) :=
    congrArg (fun T : E →L[ℝ] E => T e) (L.transport_comp_J J' t.proj t.2)
  change Ring.inverse (L.transport J t.proj t.2) (B.map (L.ex t) (L.transport J' t.proj t.2 (J'.J t.proj e))) = _
  rw [h1, B.comm]
  exact (transport_inverse_comp J L t.proj t.2 _).symm

/-- The vectors at which `Γ_{J'}` and `Γ_J` are invertible. -/
def units (_ : ComplexIso J' J) : Set (TangentBundle 𝓘(ℝ, E) Q) := transportUnits L J' ∩ transportUnits L J

lemma isOpen_units : IsOpen (B.units L) := (isOpen_transportUnits L J').inter (isOpen_transportUnits L J)

/-- **The field is smooth.** -/
theorem contMDiffAt_conj {t₀ : TangentBundle 𝓘(ℝ, E) Q} (h : t₀ ∈ B.units L) :
    ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTC (fun t : TangentBundle 𝓘(ℝ, E) Q => t.proj) (fun t => t.proj) (B.conj L) t₀) t₀ := by
  have hex := contMDiffAt_ex_of_mem L h.1.1
  have h1 := contMDiffAt_transport L J' h.1.1
  have h2 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞ (inTC L.ex L.ex (fun t => B.map (L.ex t)) t₀) t₀ :=
    (B.smooth_map (L.ex t₀)).comp t₀ hex
  have h3 := contMDiffAt_transport_inverse L J h.2
  refine (h3.clm_comp (h2.clm_comp h1)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_mem_chart (E := E) (continuous_proj'.continuousAt (x := t₀)),
    eventually_mem_chart (E := E) hex.continuousAt] with t a b
  rw [← inTC_comp (φ := fun t : TangentBundle 𝓘(ℝ, E) Q => L.transport J' t.proj t.2) (ψ := fun t => B.map (L.ex t)) a b b]
  exact inTC_comp (φ := fun t : TangentBundle 𝓘(ℝ, E) Q => (B.map (L.ex t)).comp (L.transport J' t.proj t.2))
    (ψ := fun t => Ring.inverse (L.transport J t.proj t.2)) a b a

/-- The field read in a chart of `Q`, in the coordinates (point, vector). -/
def conjRead (ψ : OpenPartialHomeomorph Q E) (p : E × E) : E →L[ℝ] E :=
  (rd ψ (tvec ψ p).proj).comp ((B.conj L (tvec ψ p)).comp (rdInv ψ (tvec ψ p).proj))

variable {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)

/-- The domain of the reading. -/
def readDom (ψ : OpenPartialHomeomorph Q E) : Set (E × E) := {p | p.1 ∈ ψ.target ∧ tvec ψ p ∈ B.units L}

lemma readDom_eq (ψ : OpenPartialHomeomorph Q E) : B.readDom L ψ = crDom J' L ψ ∩ crDom J L ψ := by
  ext p; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩

include hψ

lemma isOpen_readDom : IsOpen (B.readDom L ψ) := by
  rw [readDom_eq]; exact (isOpen_crDom hψ).inter (isOpen_crDom hψ)

theorem contDiffAt_conjRead {p : E × E} (hp : p ∈ B.readDom L ψ) : ContDiffAt ℝ ∞ (B.conjRead L ψ) p := by
  have t := contMDiffAt_tvec hψ hp.1
  have hs : (tvec ψ p).proj ∈ ψ.source := ψ.map_target hp.1
  have h1 : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (fun p => (tvec ψ p).proj) p :=
    ContMDiffAt.comp (g := fun t : TangentBundle 𝓘(ℝ, E) Q => t.proj) p contMDiff_proj.contMDiffAt t
  have h2 : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E →L[ℝ] E) ∞ (B.conjRead L ψ) p :=
    contMDiffAt_read (f := fun p => (tvec ψ p).proj) (g := fun p => (tvec ψ p).proj) (φ := fun p => B.conj L (tvec ψ p))
      h1 h1 ((B.contMDiffAt_conj L hp.2).comp p t) hψ hψ hs hs
  exact contMDiffAt_iff_contDiffAt.1 h2

theorem contDiffOn_conjRead : ContDiffOn ℝ ∞ (B.conjRead L ψ) (B.readDom L ψ) := fun _ hp =>
  (B.contDiffAt_conjRead L hψ hp).contDiffWithinAt

/-- The values of the reading. -/
lemma conjRead_rd {q : Q} (hq : q ∈ ψ.source) (v e : E) :
    B.conjRead L ψ (ψ q, rd ψ q v) (rd ψ q e) = rd ψ q (B.conj L ⟨q, v⟩ e) := by
  have h : ∀ t : TangentBundle 𝓘(ℝ, E) Q, t = ⟨q, v⟩ →
      rd ψ t.proj (B.conj L t (rdInv ψ t.proj (rd ψ q e))) = rd ψ q (B.conj L ⟨q, v⟩ e) := by
    rintro _ rfl
    exact congrArg (fun e => rd ψ q (B.conj L ⟨q, v⟩ e)) (HolAtlas.rdInv_rd hψ hq e)
  exact h _ (tvec_read hψ hq v)

lemma mem_readDom {q : Q} (hq : q ∈ ψ.source) {v : E} (h : (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ B.units L) :
    (ψ q, rd ψ q v) ∈ B.readDom L ψ := ⟨ψ.map_source hq, by rw [tvec_read hψ hq v]; exact h⟩

end ComplexIso

namespace HolAtlas

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} (A : HolAtlas (E := E) X u) (B : ComplexIso J' J)
  (L : LocalAddition E Q) (β : ℝ → ℝ) (a : X.nodes → ℂ) (η : Section E X)

/-! ## 2. The map of the forms over the glued surface -/

open Classical in
/-- **The map `ζ ↦ Γ_J⁻¹ ∘ B ∘ Γ_{J'} ∘ ζ`** of the forms over `S_a`, along `⊕_a η`. -/
def isoGlue (ζ : Form E X × (nodalPts X → ℝ × ℝ → E)) : Form E X × (nodalPts X → ℝ × ℝ → E) :=
  (fun z => if z ∈ A.glueCore a then (B.conj L (vecAt u η z)).comp (ζ.1 z) else 0,
    fun x p => if a (nodeOf x) ≠ 0 ∧ p.1 ∈ Icc 0 (lenAt a x) then
      B.conjRead L (A.neckQ x) (A.glueU β a x p, A.glueH β a η x p) (ζ.2 x p) else 0)

/-- The map `B(u(x))` in the chart of `Q` at the nodal value. -/
def nodeRead (x : nodalPts X) : E →L[ℝ] E :=
  (rd (A.neckQ x) (u x.1)).comp ((B.map (u x.1)).comp (rdInv (A.neckQ x) (u x.1)))

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

/-- **The form `ξ'` with `⊕̂_a(ξ') = Γ_J⁻¹ ∘ B ∘ Γ_{J'} ∘ ⊕̂_a(ξ)` and `⊖̂_a(ξ') = B(u(x)) ∘ ⊖̂_a(ξ)`.** -/
def isoForm (ξ : Form E X) : Form E X :=
  A.hatUnglue (ComplexAlong.of J hu) β a (A.isoGlue B L β a η (A.hatTotalGlue β a ξ)) +
    A.hatCap β a (ComplexAlong.of J hu) fun x p => A.nodeRead B x (A.hatAntiGlue β a ξ x p)

variable {A B L β a η}

lemma isoGlue_core (ζ : Form E X × (nodalPts X → ℝ × ℝ → E)) {z : X.S} (hz : z ∈ A.glueCore a) :
    (A.isoGlue B L β a η ζ).1 z = (B.conj L (vecAt u η z)).comp (ζ.1 z) := if_pos hz

lemma isoGlue_neck (ζ : Form E X × (nodalPts X → ℝ × ℝ → E)) {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) {p : ℝ × ℝ}
    (hp : p.1 ∈ Icc 0 (lenAt a x)) : (A.isoGlue B L β a η ζ).2 x p =
      B.conjRead L (A.neckQ x) (A.glueU β a x p, A.glueH β a η x p) (ζ.2 x p) := if_pos ⟨hx, hp⟩

section Glued

variable {d : ℝ} (hd : 0 ≤ d) (hd' : d < 2 * Real.pi) (hη : SecClass 3 d u η) (hS : A.IsSeparated)
  (hA : A.DisjointNecks) (hβ : IsCutoff β) (ha : ∀ n, ‖a n‖ < 1 / 2)
  (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) (hO : ∀ z, vecAt u η z ∈ B.units L)
  (hN : ∀ x, a (nodeOf x) ≠ 0 → ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 (lenAt a x) →
    (A.glueU β a x p, A.glueH β a η x p) ∈ B.readDom L (A.neckQ x))

/-- The value of `Γ_J⁻¹ ∘ B ∘ Γ_{J'} ∘ ξ` on `∂_s` in a neck. -/
lemma formVal_conj {ξ ζ : Form E X} {x : nodalPts X} {p : ℝ × ℝ} (hp : 0 ≤ p.1)
    (h : ζ (A.neckPt x p) = (B.conj L (vecAt u η (A.neckPt x p))).comp (ξ (A.neckPt x p))) :
    A.formVal ζ x p = B.conjRead L (A.neckQ x) (A.neckU x p, A.nv η x p) (A.formVal ξ x p) := by
  rw [formVal_apply, formVal_apply, h]
  exact (B.conjRead_rd L (A.neckQ_mem x) (A.neck_image x _ (A.neckPt_mem hp)) _ _).symm

include hu hd hd' hη hS hA hβ ha hm hO hN in
/-- **The map takes continuous `(0,1)`-forms over `S_a` for `J'` to those for `J`.** -/
theorem isGluedForm_isoGlue {ζ : Form E X × (nodalPts X → ℝ × ℝ → E)}
    (hζ : A.IsGluedForm (ComplexAlong.of J' hu) a ζ) :
    A.IsGluedForm (ComplexAlong.of J hu) a (A.isoGlue B L β a η ζ) where
  core_anti z hz hn v := by
    have h1 : ζ.1 z (X.j.J z v) = -(J'.J (u z) (ζ.1 z v)) := hζ.core_anti z hz hn v
    rw [isoGlue_core ζ hz]
    change B.conj L (vecAt u η z) (ζ.1 z (X.j.J z v)) = -(J.J (u z) (B.conj L (vecAt u η z) (ζ.1 z v)))
    rw [h1, map_neg]
    exact congrArg Neg.neg (B.conj_J L (vecAt u η z) _)
  core_cont z hz hn κ hκ hzκ ψ hψ hs := by
    have hcs : IsContSection u η := hη.isContSection le_rfl hu.continuous
    have h1 := hζ.core_cont z hz hn κ hκ hzκ ψ hψ hs
    have h2 : ContinuousAt (fun z => (ψ (u z), rd ψ (u z) (η z))) z :=
      (ContinuousAt.comp (g := ψ) (ψ.continuousAt hs) hu.continuous.continuousAt).prodMk
        (hcs.continuousAt_rd hu.continuous hψ hs)
    have h3 : ContinuousAt (fun z => B.conjRead L ψ (ψ (u z), rd ψ (u z) (η z))) z :=
      ContinuousAt.comp (g := B.conjRead L ψ) (f := fun z => (ψ (u z), rd ψ (u z) (η z)))
        (B.contDiffAt_conjRead L hψ (B.mem_readDom L hψ hs (hO z))).continuousAt h2
    have key : ∀ y ∈ A.glueCore a, u y ∈ ψ.source → formRead u κ ψ (A.isoGlue B L β a η ζ).1 y =
        B.conjRead L ψ (ψ (u y), rd ψ (u y) (η y)) (formRead u κ ψ ζ.1 y) := fun y hy hys => by
      rw [formRead, isoGlue_core ζ hy]
      exact (B.conjRead_rd L hψ hys _ _).symm
    refine (h3.continuousWithinAt.clm_apply h1).congr_of_eventuallyEq ?_ (key z hz hs)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hu.continuous.continuousAt.eventually
      (ψ.open_source.mem_nhds hs))] with y hy hys using key y hy hys
  core_node z hz := by
    by_cases h : z ∈ A.glueCore a
    · rw [isoGlue_core ζ h, hζ.core_node z hz, ContinuousLinearMap.comp_zero]
    · exact if_neg h
  periodic x s t := by
    by_cases h : a (nodeOf x) ≠ 0 ∧ s ∈ Icc 0 (lenAt a x)
    · rw [isoGlue_neck ζ h.1 (p := (s, t + 1)) h.2, isoGlue_neck ζ h.1 (p := (s, t)) h.2, glueU_periodic, glueH_periodic,
        hζ.periodic]
    · exact (if_neg h).trans (if_neg h).symm
  neck_cont x hx p hp := by
    have h1 : ContinuousAt (fun p => (A.glueU β a x p, A.glueH β a η x p)) p :=
      (contDiffAt_glueU hu hβ.smooth hp.1).continuousAt.prodMk
        (contDiffAt_glueH hu hd hd' hη hS hβ.smooth hp.1).continuousAt
    have h2 : ContinuousAt (fun p => B.conjRead L (A.neckQ x) (A.glueU β a x p, A.glueH β a η x p)) p :=
      ContinuousAt.comp (g := B.conjRead L (A.neckQ x)) (f := fun p => (A.glueU β a x p, A.glueH β a η x p))
        (B.contDiffAt_conjRead L (A.neckQ_mem x) (hN x hx p hp.1)).continuousAt h1
    exact (h2.continuousWithinAt.clm_apply (hζ.neck_cont x hx p hp)).congr (fun q hq => isoGlue_neck ζ hx hq.1)
      (isoGlue_neck ζ hx hp.1)
  symm x hx p hp := by
    have hx' : a (nodeOf (partner x)) ≠ 0 := by rwa [nodeOf_partner]
    have hq : lenAt a x - p.1 ∈ Icc 0 (lenAt a (partner x)) := by
      rw [lenAt_partner]; exact ⟨sub_nonneg.2 hp.2, sub_le_self _ hp.1⟩
    have e1 := glueU_partner (A := A) (a := a) hβ x ((lenAt a x, glTwist (a (nodeOf x))) - p)
    have e2 := glueH_partner (A := A) (a := a) hβ η x ((lenAt a x, glTwist (a (nodeOf x))) - p)
    rw [sub_sub_cancel] at e1 e2
    rw [isoGlue_neck ζ hx hp, isoGlue_neck ζ hx' hq, hζ.symm x hx p hp, (neckQ_partner (A := A) hm x).2, map_neg]
    exact congrArg (fun z => -(B.conjRead L (A.neckQ x) z (ζ.2 x p))) (Prod.ext e1 e2)
  boundary x hx t := by
    have hR := four_lt_lenAt ha hx
    have hc := neckPt_zero_mem_glueCore (a := a) hA x t
    have hb : βa β (lenAt a x) 0 = 1 := Neck.βa_one hβ (by linarith)
    have e1 : A.glueU β a x (0, t) = A.neckU x (0, t) := by simp [glueU, glueVal, hb]
    have e2 : A.glueH β a η x (0, t) = A.nv η x (0, t) := by simp [glueH, glueVal, hb]
    rw [isoGlue_neck ζ hx (p := (0, t)) ⟨le_rfl, by linarith⟩, e1, e2, hζ.boundary x hx,
      formVal_conj (B := B) (L := L) (η := η) (ξ := ζ.1) le_rfl (isoGlue_core ζ hc)]
  core_supp z hz := if_neg hz
  neck_supp x p hp := if_neg hp

end Glued

/-! ## 3. The forms with given anti-gluing -/

section Cap

variable {JJ : ComplexAlong (E := E) u} {K : nodalPts X → ℝ × ℝ → E}

lemma hatAntiGlue_add_one (ξ : Form E X) (x : nodalPts X) (s t : ℝ) :
    A.hatAntiGlue β a ξ x (s, t + 1) = A.hatAntiGlue β a ξ x (s, t) := by
  have h : A.formVal ξ (partner x) (lenAt a x - s, glTwist (a (nodeOf x)) - (t + 1)) =
      A.formVal ξ (partner x) (lenAt a x - s, glTwist (a (nodeOf x)) - t) := by
    rw [← A.formVal_periodic ξ (partner x) (lenAt a x - s) (glTwist (a (nodeOf x)) - (t + 1))]
    congr 2; ring
  simp only [hatAntiGlue, antiVal, A.formVal_periodic, h]

/-- The hat anti-gluing of a continuous form is continuous for `s > 0`. -/
lemma continuousAt_hatAntiGlue (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hS : A.IsSeparated) (hβ : IsCutoff β)
    (ha : ∀ n, ‖a n‖ < 1 / 2) {ξ : Form E X} (hξ : IsForm JJ ξ) {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) {p : ℝ × ℝ}
    (hp : 0 < p.1) : ContinuousAt (A.hatAntiGlue β a ξ x) p := by
  have hR := four_lt_lenAt ha hx
  have hb : Continuous fun q : ℝ × ℝ => βa β (lenAt a x) q.1 := (Neck.continuous_βa hβ).comp continuous_fst
  have h1 := continuousAt_neck_read hu hS hξ x hp.le
  have h3 : ContinuousAt (fun q => (1 - βa β (lenAt a x) q.1) • (A.formVal ξ x q - 0)) p :=
    (continuous_const.sub hb).continuousAt.smul (h1.sub continuousAt_const)
  rcases le_or_gt p.1 (lenAt a x) with h | h
  · have h2 : ContinuousAt (fun q : ℝ × ℝ => A.formVal ξ (partner x) (lenAt a x - q.1, glTwist (a (nodeOf x)) - q.2)) p :=
      ContinuousAt.comp (g := A.formVal ξ (partner x)) (f := fun q : ℝ × ℝ => (lenAt a x - q.1, glTwist (a (nodeOf x)) - q.2))
        (continuousAt_neck_read hu hS hξ (partner x) (sub_nonneg.2 h)) (by fun_prop)
    exact (hb.continuousAt.smul (h2.neg.sub continuousAt_const)).sub h3
  · refine (continuousAt_const (y := (0 : E))).sub h3 |>.congr ?_
    filter_upwards [continuousAt_const.eventually_lt continuousAt_fst (show lenAt a x / 2 + 1 < p.1 by linarith)] with q hq
    simp only [hatAntiGlue, antiVal, Neck.βa_zero hβ hq.le, zero_smul, Pi.sub_apply]

/-- **The form with `⊕̂_a = 0` and `⊖̂_a = K` is a continuous form.** -/
theorem isForm_hatCap_of_continuous (hA : A.DisjointNecks) (hβ : IsCutoff β) (ha : ∀ n, ‖a n‖ < 1 / 2)
    (hper : ∀ x s t, K x (s, t + 1) = K x (s, t))
    (hK : ∀ x, a (nodeOf x) ≠ 0 → ∀ p : ℝ × ℝ, 0 < p.1 → ContinuousAt (K x) p) : IsForm JJ (A.hatCap β a JJ K) where
  anti z _ := isAnti_hatCap hA _ z
  node z hz := hatCap_node hA _ ⟨z, hz⟩
  cont z hn := by
    by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x
    · obtain ⟨x, hx, hz⟩ := h
      have hzx : z ≠ x.1 := fun e => hn (e ▸ x.2)
      refine ⟨A.neck x, A.neck_hol x, hz.1, A.neckQ x, A.neckQ_mem x, A.neck_image x z hz.1, ?_⟩
      set F : ℝ × ℝ → E := fun p => -(F4 (βa β (lenAt a x) p.1) • K x p)
      have hFp : ∀ s t, F (s, t + 1) = F (s, t) := fun s t => by simp only [F, hper]
      have hs : 0 < (logE (A.neck x z)).1 := by
        obtain ⟨hw, h0, -⟩ := polar_of_mem_deep (openDisc_subset x hz) hzx
        refine lt_of_le_of_ne h0 fun e => ?_
        have h1 := norm_expPolar (logE (A.neck x z))
        rw [expPolar_logE hw, ← e] at h1
        have := hz.2
        rw [h1] at this
        simp at this
      have hFb : Continuous fun q : ℝ × ℝ => F4 (βa β (lenAt a x) q.1) :=
        contDiff_F4'.continuous.comp ((Neck.continuous_βa hβ).comp continuous_fst)
      have hFc : ∀ t, ContinuousAt F ((logE (A.neck x z)).1, t) := fun t =>
        (hFb.continuousAt.smul (hK x hx ((logE (A.neck x z)).1, t) hs)).neg
      have h0 := (continuousAt_cmat_neck (JJ := JJ) hz.1 hzx).clm_apply
        (ContinuousAt.comp (g := fun w => F (logE w))
          (continuousAt_comp_logE hFp (neck_ne_zero hz.1 hzx) hFc) ((A.neck x).continuousAt hz.1))
      refine h0.congr ?_
      filter_upwards [(isOpen_openDisc x).mem_nhds hz, eventually_off hn] with y hy hyn
      have hyx : y ≠ x.1 := fun e => hyn (e ▸ x.2)
      rw [formRead_neck hy.1 hyx (isAnti_hatCap hA _ y), nval_of_cap (JJ := JJ) hy.1 hyx (hatCap_of_mem hA _ hx hy hyx)]
      rfl
    · simp only [not_exists, not_and] at h
      obtain ⟨κ, hκ, hzκ, -⟩ := p1so_exists_holChart X z
      refine ⟨κ, hκ, hzκ, chartAt E (u z), chartAt_mem (u z), mem_chart_source E (u z), ?_⟩
      have h1 : ∀ᶠ y in 𝓝 z, ∀ x, a (nodeOf x) ≠ 0 → y ∉ A.deep x 1 := by
        refine eventually_all.2 fun x => ?_
        by_cases hx : a (nodeOf x) = 0
        · exact Eventually.of_forall fun _ h' => absurd hx h'
        · have hz' : z ∉ A.deep x 1 := fun h' => h x hx ⟨h'.1, h'.2.trans_lt
            (Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos]))⟩
          filter_upwards [(isCompact_deep (A := A) (x := x)
            zero_le_one).isClosed.isOpen_compl.mem_nhds hz'] with y hy _ using hy
      refine ContinuousAt.congr (f := fun _ => 0) continuousAt_const ?_
      filter_upwards [h1] with y hy
      have e : A.hatCap β a JJ K y = 0 := by
        by_cases hc : ∃ x, a (nodeOf x) ≠ 0 ∧ y ∈ A.openDisc x ∧ y ≠ x.1
        · obtain ⟨x, hx, hyx, hne⟩ := hc
          have hR := four_lt_lenAt ha hx
          obtain ⟨-, h0, hpt⟩ := polar_of_mem_deep (openDisc_subset x hyx) hne
          have hlt : (logE (A.neck x y)).1 < 1 := by
            by_contra hge
            exact hy x hx (by rw [← hpt]; exact (neckPt_mem_deep h0).2 (not_lt.1 hge))
          rw [hatCap_of_mem hA _ hx hyx hne]
          ext v
          simp [capForm, Neck.βa_one hβ (show (logE (A.neck x y)).1 ≤ lenAt a x / 2 - 1 by
            linarith), F4, antiExt_apply, cmat_apply]
        · exact dif_neg hc
      rw [formRead, e]
      simp

lemma hatCap_add (hA : A.DisjointNecks) (K K' : nodalPts X → ℝ × ℝ → E) :
    A.hatCap β a JJ (fun x p => K x p + K' x p) = A.hatCap β a JJ K + A.hatCap β a JJ K' := by
  funext z
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x ∧ z ≠ x.1
  · obtain ⟨x, hx, hz, hzx⟩ := h
    rw [Pi.add_apply, hatCap_of_mem hA _ hx hz hzx, hatCap_of_mem hA _ hx hz hzx, hatCap_of_mem hA _ hx hz hzx]
    ext v
    simp only [capForm, smul_add, neg_add, map_add, antiExt_apply, cmat_apply, add_apply]
  · rw [Pi.add_apply, hatCap, hatCap, hatCap, dif_neg h, dif_neg h, dif_neg h, add_zero]

lemma hatCap_smul (hA : A.DisjointNecks) (c : ℝ) (K : nodalPts X → ℝ × ℝ → E) :
    A.hatCap β a JJ (fun x p => c • K x p) = c • A.hatCap β a JJ K := by
  funext z
  by_cases h : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x ∧ z ≠ x.1
  · obtain ⟨x, hx, hz, hzx⟩ := h
    rw [Pi.smul_apply, hatCap_of_mem hA _ hx hz hzx, hatCap_of_mem hA _ hx hz hzx]
    have e : -(F4 (βa β (lenAt a x) (logE (A.neck x z)).1) • c • K x (logE (A.neck x z))) =
        c • -(F4 (βa β (lenAt a x) (logE (A.neck x z)).1) • K x (logE (A.neck x z))) := by module
    ext v
    simp only [capForm, e, map_smul, antiExt_apply, cmat_apply, smul_apply]
  · rw [Pi.smul_apply, hatCap, hatCap, dif_neg h, dif_neg h, smul_zero]

end Cap

/-! ## 4. The solution of the two equations -/

lemma isoGlue_add (ζ ζ' : Form E X × (nodalPts X → ℝ × ℝ → E)) :
    A.isoGlue B L β a η (ζ + ζ') = A.isoGlue B L β a η ζ + A.isoGlue B L β a η ζ' := by
  refine Prod.ext (funext fun z => ?_) (funext fun x => funext fun p => ?_)
  · simp only [isoGlue, Prod.fst_add, Pi.add_apply]; split_ifs <;> simp [ContinuousLinearMap.comp_add]
  · simp only [isoGlue, Prod.snd_add, Pi.add_apply]; split_ifs <;> simp

lemma isoGlue_smul (c : ℝ) (ζ : Form E X × (nodalPts X → ℝ × ℝ → E)) :
    A.isoGlue B L β a η (c • ζ) = c • A.isoGlue B L β a η ζ := by
  refine Prod.ext (funext fun z => ?_) (funext fun x => funext fun p => ?_)
  · simp only [isoGlue, Prod.smul_fst, Pi.smul_apply]; split_ifs <;> simp
  · simp only [isoGlue, Prod.smul_snd, Pi.smul_apply]; split_ifs <;> simp

lemma isoForm_add (hA : A.DisjointNecks) (ξ ξ' : Form E X) :
    A.isoForm B L β a η hu (ξ + ξ') = A.isoForm B L β a η hu ξ + A.isoForm B L β a η hu ξ' := by
  have e : (fun (x : nodalPts X) (p : ℝ × ℝ) => A.nodeRead B x (A.hatAntiGlue β a (ξ + ξ') x p)) = fun x p =>
      A.nodeRead B x (A.hatAntiGlue β a ξ x p) + A.nodeRead B x (A.hatAntiGlue β a ξ' x p) := by
    funext x p; rw [hatAntiGlue_add, map_add]
  rw [isoForm, isoForm, isoForm, map_add, isoGlue_add, hatUnglue_add hA, e, hatCap_add hA]
  abel

lemma isoForm_smul (hA : A.DisjointNecks) (c : ℝ) (ξ : Form E X) :
    A.isoForm B L β a η hu (c • ξ) = c • A.isoForm B L β a η hu ξ := by
  have e : (fun (x : nodalPts X) (p : ℝ × ℝ) => A.nodeRead B x (A.hatAntiGlue β a (c • ξ) x p)) = fun x p =>
      c • A.nodeRead B x (A.hatAntiGlue β a ξ x p) := by
    funext x p
    rw [← map_smul]
    refine congrArg _ ?_
    simp only [hatAntiGlue, antiVal, formVal_smul]; module
  rw [isoForm, isoForm, map_smul, isoGlue_smul, hatUnglue_smul hA, e, hatCap_smul hA, smul_add]

/-- On the core `ξ' = Γ_J⁻¹ ∘ B ∘ Γ_{J'} ∘ ξ`. -/
lemma isoForm_core (ξ : Form E X) {z : X.S} (hz : z ∈ A.glueCore a) :
    A.isoForm B L β a η hu ξ z = (B.conj L (vecAt u η z)).comp (ξ z) := by
  rw [isoForm, Pi.add_apply, hatCap_core _ hz, add_zero, hatUnglue_core _ hz, isoGlue_core _ hz, hatTotalGlue_core hz]

lemma nodeRead_partner (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) (x : nodalPts X) :
    A.nodeRead B (partner x) = A.nodeRead B x := by
  rw [nodeRead, nodeRead, (neckQ_partner (A := A) hm x).1, (neckQ_partner (A := A) hm x).2]

section Solution

variable {d : ℝ} (hd : 0 ≤ d) (hd' : d < 2 * Real.pi) (hη : SecClass 3 d u η) (hS : A.IsSeparated)
  (hA : A.DisjointNecks) (hβ : IsCutoff β) (ha : ∀ n, ‖a n‖ < 1 / 2)
  (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) (hO : ∀ z, vecAt u η z ∈ B.units L)
  (hN : ∀ x, a (nodeOf x) ≠ 0 → ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 (lenAt a x) →
    (A.glueU β a x p, A.glueH β a η x p) ∈ B.readDom L (A.neckQ x))
  {ξ : Form E X} (hξ : IsForm (ComplexAlong.of J' hu) ξ)

private lemma iso_per (x : nodalPts X) (s t : ℝ) : A.nodeRead B x (A.hatAntiGlue β a ξ x (s, t + 1)) =
    A.nodeRead B x (A.hatAntiGlue β a ξ x (s, t)) := by rw [hatAntiGlue_add_one]

include hβ hm in
private lemma iso_symm (x : nodalPts X) (p : ℝ × ℝ) :
    A.nodeRead B (partner x) (A.hatAntiGlue β a ξ (partner x) ((lenAt a x, glTwist (a (nodeOf x))) - p)) =
      A.nodeRead B x (A.hatAntiGlue β a ξ x p) := by
  rw [nodeRead_partner hm]
  exact congrArg _ (hatAntiGlue_partner hβ ξ x p)

include hd hd' hη hS hA hβ ha hm hO hN hξ

lemma isGluedForm_isoGlue_hat :
    A.IsGluedForm (ComplexAlong.of J hu) a (A.isoGlue B L β a η (A.hatTotalGlue β a ξ)) :=
  isGluedForm_isoGlue hu hd hd' hη hS hA hβ ha hm hO hN (isGluedForm_hatTotalGlue hβ hA ha hu hS hξ)

/-- **`ξ'` is a continuous `(0,1)`-form for `J`.** -/
theorem isForm_isoForm : IsForm (ComplexAlong.of J hu) (A.isoForm B L β a η hu ξ) :=
  (isForm_hatUnglue hA ha hβ (isGluedForm_isoGlue_hat hu hd hd' hη hS hA hβ ha hm hO hN hξ) hu.continuous).add hu
    (isForm_hatCap_of_continuous hA hβ ha iso_per fun x hx _ hp =>
      (A.nodeRead B x).continuous.continuousAt.comp (continuousAt_hatAntiGlue hu hS hβ ha hξ hx hp))

/-- **The first equation**: `⊕̂_a(ξ') = Γ_J⁻¹ ∘ B ∘ Γ_{J'} ∘ ⊕̂_a(ξ)`. -/
theorem hatTotalGlue_isoForm : A.hatTotalGlue β a (A.isoForm B L β a η hu ξ) =
    A.isoGlue B L β a η (A.hatTotalGlue β a ξ) := by
  rw [isoForm, map_add, hatTotalGlue_hatUnglue hA ha hβ
    (isGluedForm_isoGlue_hat hu hd hd' hη hS hA hβ ha hm hO hN hξ),
    hatTotalGlue_hatCap hA ha hβ iso_per (iso_symm hβ hm), add_zero]

/-- **The second equation**: `⊖̂_a(ξ') = B(u(x)) ∘ ⊖̂_a(ξ)`. -/
theorem hatAntiGlue_isoForm {σ : ℝ} {T : Set X.S} (hD : A.DeepNecks σ T) (hs : SmallFor σ a) {x : nodalPts X}
    (hx : a (nodeOf x) ≠ 0) (p : ℝ × ℝ) : A.hatAntiGlue β a (A.isoForm B L β a η hu ξ) x p =
      A.nodeRead B x (A.hatAntiGlue β a ξ x p) := by
  have h := isGluedForm_isoGlue_hat hu hd hd' hη hS hA hβ ha hm hO hN hξ
  have h1 := (projForm_eq_self_iff_antiGlue hA hβ hD hs (isForm_hatUnglue hA ha hβ h hu.continuous)).1
    (projForm_hatUnglue hA hβ h hD hs hu.continuous) x hx p
  rw [isoForm, hatAntiGlue_add, h1, zero_add, hatAntiGlue_hatCap hA ha hβ iso_per (iso_symm hβ hm) hx]

/-- **`ρ_a ξ' = ξ'` if `ρ_a ξ = ξ`.** -/
theorem projForm_isoForm {σ : ℝ} {T : Set X.S} (hD : A.DeepNecks σ T) (hs : SmallFor σ a)
    (h : A.projForm (ComplexAlong.of J' hu) β a ξ = ξ) :
    A.projForm (ComplexAlong.of J hu) β a (A.isoForm B L β a η hu ξ) = A.isoForm B L β a η hu ξ := by
  refine (projForm_eq_self_iff_antiGlue hA hβ hD hs (isForm_isoForm hu hd hd' hη hS hA hβ ha hm hO hN hξ)).2
    fun x hx p => ?_
  rw [hatAntiGlue_isoForm hu hd hd' hη hS hA hβ ha hm hO hN hξ hD hs hx,
    (projForm_eq_self_iff_antiGlue hA hβ hD hs hξ).1 h x hx p, map_zero]

/-- **The values of `ξ'` on a neck.** -/
theorem formVal_isoForm {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    A.formVal (A.isoForm B L β a η hu ξ) x p =
      F3 (βa β (lenAt a x) p.1) • B.conjRead L (A.neckQ x) (A.glueU β a x p, A.glueH β a η x p)
        (glueVal β (lenAt a x) (glTwist (a (nodeOf x))) (A.formVal ξ x) (fun q => -A.formVal ξ (partner x) q) p) -
      F4 (βa β (lenAt a x) p.1) • A.nodeRead B x (A.hatAntiGlue β a ξ x p) := by
  have h := isGluedForm_isoGlue_hat hu hd hd' hη hS hA hβ ha hm hO hN hξ
  have hR := four_lt_lenAt ha hx
  rw [isoForm, formVal_add, formVal_hatUnglue hA ha hβ h hx hp, formVal_hatCap hA ha hβ iso_per hx hp, ← sub_eq_add_neg,
    hatUnglueNeck, unglueVal, smul_zero, zero_add]
  refine congrArg (· - _) ?_
  rcases le_or_gt p.1 (lenAt a x) with h1 | h1
  · rw [stripExt_of_mem ⟨hp, h1⟩, isoGlue_neck _ hx ⟨hp, h1⟩, hatTotalGlue_neck hx ⟨hp, h1⟩]
  · rw [Neck.βa_zero hβ (by linarith), Neck.F3_zero, zero_smul, zero_smul]

/-- **On the discs of the atlas `ξ' = Γ_J⁻¹ ∘ B ∘ Γ_{J'} ∘ ξ`.** -/
theorem isoForm_disc {σ : ℝ} {T : Set X.S} (hD : A.DeepNecks σ T) (hs : SmallFor σ a) (i : A.ι) {p : ℝ × ℝ}
    (hp : discCut p ≠ 0) : A.isoForm B L β a η hu ξ (A.discPt i p) =
      (B.conj L (vecAt u η (A.discPt i p))).comp (ξ (A.discPt i p)) := by
  by_cases hz : A.discPt i p ∈ A.glueCore a
  · exact isoForm_core hu ξ hz
  simp only [glueCore, mem_ofPred_eq, not_forall, not_not] at hz
  obtain ⟨x, hx, hzx⟩ := hz
  have hne : A.discPt i p ≠ x.1 := fun e => hD.disc i p x hp (e ▸ self_mem_deep x σ)
  obtain ⟨hw, h0, hpt⟩ := polar_of_mem_deep (openDisc_subset x hzx) hne
  have hlt : (logE (A.neck x (A.discPt i p))).1 < σ := by
    by_contra hge
    exact hD.disc i p x hp (by rw [← hpt]; exact (neckPt_mem_deep h0).2 (not_lt.1 hge))
  have hs' := (hs (nodeOf x)).2 hx
  change σ + 1 ≤ lenAt a x / 2 at hs'
  have hzn : A.discPt i p ∉ nodalPts X := by rw [← hpt]; exact neckPt_off hS h0
  let ζ : Form E X := fun z => (B.conj L (vecAt u η z)).comp (ξ z)
  change A.isoForm B L β a η hu ξ (A.discPt i p) = ζ (A.discPt i p)
  refine eq_of_nval (JJ := ComplexAlong.of J hu) hzx.1 hne
    ((isForm_isoForm hu hd hd' hη hS hA hβ ha hm hO hN hξ).anti _ hzn) (fun v => ?_) ?_
  · change B.conj L (vecAt u η _) (ξ _ (X.j.J _ v)) = -(J.J (u _) (B.conj L (vecAt u η _) (ξ _ v)))
    have h1 : ξ (A.discPt i p) (X.j.J _ v) = -(J'.J (u _) (ξ _ v)) := hξ.anti _ hzn v
    rw [h1, map_neg]
    exact congrArg Neg.neg (B.conj_J L (vecAt u η _) _)
  · have hb : βa β (lenAt a x) (logE (A.neck x (A.discPt i p))).1 = 1 := Neck.βa_one hβ (by linarith)
    rw [nval_eq (openDisc_subset x hzx) hne, nval_eq (openDisc_subset x hzx) hne,
      formVal_isoForm hu hd hd' hη hS hA hβ ha hm hO hN hξ hx h0,
      formVal_conj (B := B) (L := L) (η := η) (ξ := ξ) (ζ := ζ) h0 rfl]
    simp [glueU, glueH, glueVal, hb, F3, F4]

end Solution

end HolAtlas

end GWMemoir.General
