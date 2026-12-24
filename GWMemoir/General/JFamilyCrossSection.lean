import GWMemoir.General.JFamilyComplexIso
import GWMemoir.General.CRSectionLocalCharts
import GWMemoir.General.FilledCRSectionValues
import GWMemoir.General.TransportForms

/-!
# The derivative of the filled section in the direction of an anti-linear field

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.1–§4.3, (4.1)–(4.5), and Theorem 1.12 with the
paragraph after Remark 1.13.

Let `S` be a smooth field of endomorphisms of `TQ` with `S J = -J S`, and let `J'` be the almost complex structure with
`(1 + c S) J' = J (1 + c S)`.  Then

  `(1 + c S) ∘ ∂̄_{J'} w = ∂̄_J w + c ½ (S ∘ Tw + J ∘ S ∘ Tw ∘ j)`,

so the Cauchy–Riemann section for `J'`, as a section of the bundle for `J`, is affine in `c`.  This file is about the
coefficient of `c`.  Since `½ (S Tw + J S Tw j) = S ∘ ∂̄_{-J} w` and `Γ` is the same map for `J` and `-J`, the local formulas
for the structure `-J` apply.

## Main definitions and results

* `conjStr`: the structure `-J`; `transport_conj`, `crAdmissible_conj`;
* `AntiField J`: the fields `S` with `S J = -J S`;
* `AntiField.crossMap`: the endomorphism `Γ⁻¹ ∘ S(exp) ∘ Γ`; `AntiField.crossRead`: its reading in a chart;
  `AntiField.contDiffAt_crossRead`;
* `AntiField.crossSection`: the form `Γ⁻¹ ∘ ½ (S Tw + J S Tw j') ∘ δ⁻¹` over `S`, `w = exp_u η`;
* **`HolAtlas.filledCross`**: the form with hat gluing `Γ⁻¹ ∘ ½ (S Tw + J S Tw j') ∘ δ⁻¹`, `w = ⊕_a exp_u η`, and hat anti-gluing
  `S(u(x)) (∂_s - J(u(x)) ∂_t) ⊖_a η`;
* **`HolAtlas.hatTotalGlue_filledCross`**, **`HolAtlas.hatAntiGlue_filledCross`**: these two equations;
* **`HolAtlas.projForm_filledCross`**: `ρ_a` fixes the form if `⊖_a η = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa F3 glLength glTwist)
open HolAtlas (rd rdInv rd_rdInv rdInv_rd)
open _root_.GWMemoir.General.P1soHolChart LocalAddition

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-! ## 1. The structure `-J` -/

/-- **The almost complex structure `-J`.** -/
def conjStr (J : AlmostComplexStructure E Q) : AlmostComplexStructure E Q where
  J x := (-1 : ℝ) • J.J x
  sq x := by
    rw [← J.sq x]; ext v; simp
  smooth := IsSmoothEndo.const_smul (T := J.J) J.smooth (-1)

lemma conj_apply (J : AlmostComplexStructure E Q) (x : Q) (v : E) : (conjStr J).J x v = -J.J x v := by
  change (-1 : ℝ) • J.J x v = _
  rw [neg_one_smul]

/-- `Γ` is the same map for `J` and for `-J`. -/
lemma transport_conj (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) (q : Q) (v : E) :
    L.transport (conjStr J) q v = L.transport J q v := by
  ext w
  change (1 / 2 : ℝ) • (L.dex q v w - (conjStr J).J (L.ex ⟨q, v⟩) (L.dex q v ((conjStr J).J q w))) =
    (1 / 2 : ℝ) • (L.dex q v w - J.J (L.ex ⟨q, v⟩) (L.dex q v (J.J q w)))
  rw [conj_apply, conj_apply, map_neg, map_neg, neg_neg]

lemma transportUnits_conj (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) :
    transportUnits L (conjStr J) = transportUnits L J := by
  ext x
  have h : L.transport (conjStr J) x.proj x.2 = L.transport J x.proj x.2 := transport_conj J L x.proj x.2
  change x ∈ L.O ∧ IsUnit (L.transport (conjStr J) x.proj x.2) ↔ _
  rw [h]; rfl

lemma crDom_conj (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) (ψ : OpenPartialHomeomorph Q E) :
    crDom (conjStr J) L ψ = crDom J L ψ := by
  ext x; simp only [crDom, transportUnits_conj]

lemma crAdmissible_conj {A : HolAtlas (E := E) X u} {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
    {β : ℝ → ℝ} {a : X.nodes → ℂ} {j' : AlmostComplexStructure E2 X.S} {η : Section E X}
    (h : A.CRAdmissible J L β a j' η) : A.CRAdmissible (conjStr J) L β a j' η where
  transport := by rw [transportUnits_conj]; exact h.transport
  str := h.str
  str_neck := h.str_neck
  neck x := by rw [crDom_conj]; exact h.neck x

/-! ## 2. Anti-linear fields -/

/-- **A smooth field `S` of endomorphisms of `TQ` with `S J = -J S`.** -/
structure AntiField (J : AlmostComplexStructure E Q) where
  map : Q → E →L[ℝ] E
  smooth : IsSmoothEndo map
  anti : ∀ x v, map x (J.J x v) = -J.J x (map x v)

namespace AntiField

variable {J : AlmostComplexStructure E Q} (S : AntiField J) (L : LocalAddition E Q)

/-- `S (-J) = J S`. -/
lemma map_conj (x : Q) (v : E) : S.map x ((conjStr J).J x v) = J.J x (S.map x v) := by
  rw [conj_apply, map_neg, S.anti, neg_neg]

/-- **The endomorphism `Γ⁻¹ ∘ S(exp_p v) ∘ Γ` of `T_pQ`**, `Γ = Γ(exp_p v, p)`. -/
def crossMap (x : TangentBundle 𝓘(ℝ, E) Q) : E →L[ℝ] E :=
  (Ring.inverse (L.transport J x.proj x.2)).comp ((S.map (L.ex x)).comp (L.transport J x.proj x.2))

lemma crossMap_apply (q : Q) (v b : E) : S.crossMap L (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) b =
    Ring.inverse (L.transport J q v) (S.map (L.ex ⟨q, v⟩) (L.transport J q v b)) := rfl

lemma crossMap_conj (q : Q) (v b : E) : S.crossMap L (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) ((conjStr J).J q b) =
    J.J q (S.crossMap L (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) b) := by
  have h1 : L.transport J q v (J.J q b) = J.J (L.ex ⟨q, v⟩) (L.transport J q v b) :=
    congrArg (fun T : E →L[ℝ] E => T b) (L.transport_comp_J J q v)
  rw [crossMap_apply, crossMap_apply, transport_inverse_comp, conj_apply, map_neg, h1, map_neg, S.anti, neg_neg]

/-- The endomorphism is smooth where `Γ` is invertible. -/
theorem contMDiffAt_crossMap {x₀ : TangentBundle 𝓘(ℝ, E) Q} (hx : x₀ ∈ transportUnits L J) :
    ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTC (fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) (fun x => x.proj) (S.crossMap L) x₀) x₀ := by
  have hex := contMDiffAt_ex_of_mem L hx.1
  have hpr : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ (fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) x₀ :=
    contMDiff_proj.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞ (inTC L.ex L.ex (fun x => S.map (L.ex x)) x₀) x₀ :=
    (S.smooth (L.ex x₀)).comp x₀ hex
  refine ((contMDiffAt_transport_inverse L J hx).clm_comp
    (h2.clm_comp (contMDiffAt_transport L J hx.1))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_mem_chart (E := E) hpr.continuousAt, eventually_mem_chart (E := E) hex.continuousAt]
    with x h3 h4
  rw [← inTC_comp (φ := fun x : TangentBundle 𝓘(ℝ, E) Q => L.transport J x.proj x.2)
      (ψ := fun x => S.map (L.ex x)) h3 h4 h4]
  exact inTC_comp (φ := fun x : TangentBundle 𝓘(ℝ, E) Q => (S.map (L.ex x)).comp (L.transport J x.proj x.2))
      (ψ := fun x => Ring.inverse (L.transport J x.proj x.2)) h3 h4 h3

variable (ψ : OpenPartialHomeomorph Q E)

/-- **The reading of `Γ⁻¹ ∘ S(exp) ∘ Γ`** in a chart, at the vector with the coordinates `p = (a, w)`. -/
def crossRead (p : E × E) : E →L[ℝ] E :=
  (rd ψ (ψ.symm p.1)).comp ((S.crossMap L (tvec ψ p)).comp (rdInv ψ (ψ.symm p.1)))

variable {L ψ} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
include hψ

theorem contDiffAt_crossRead {p : E × E} (hp : p ∈ crDom J L ψ) : ContDiffAt ℝ ∞ (S.crossRead L ψ) p := by
  have t := contMDiffAt_tvec hψ hp.1
  have hf : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (fun p : E × E => (tvec ψ p).proj) p :=
    ContMDiffAt.comp (g := fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) p contMDiff_proj.contMDiffAt t
  exact contMDiffAt_iff_contDiffAt.1 (contMDiffAt_read (f := fun p => (tvec ψ p).proj)
    (g := fun p => (tvec ψ p).proj) (φ := fun p => S.crossMap L (tvec ψ p)) hf hf
    ((S.contMDiffAt_crossMap L hp.2).comp p t) hψ hψ (ψ.map_target hp.1) (ψ.map_target hp.1))

theorem contDiffOn_crossRead : ContDiffOn ℝ ∞ (S.crossRead L ψ) (crDom J L ψ) :=
  fun _ hp => (S.contDiffAt_crossRead hψ hp).contDiffWithinAt

lemma crossRead_apply {q : Q} (hq : q ∈ ψ.source) (v b : E) : S.crossRead L ψ (ψ q, rd ψ q v) (rd ψ q b) =
    rd ψ q (S.crossMap L (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) Q) b) := by
  simp only [crossRead, ContinuousLinearMap.comp_apply, tvec_read hψ hq, ψ.left_inv hq, rdInv_rd hψ hq]

end AntiField

/-! ## 3. The section over `S` -/

namespace AntiField

variable {J : AlmostComplexStructure E Q} (S : AntiField J) (L : LocalAddition E Q) (u)

/-- **The form `Γ⁻¹ ∘ ½ (S(w) Tw + J(w) S(w) Tw j') ∘ δ⁻¹`**, `w = exp_u η`, and `0` at the nodal points. -/
def crossSection (j' : AlmostComplexStructure E2 X.S) (η : Section E X) : Form E X := fun y =>
  (S.crossMap L (vecAt u η y)).comp (crSection u (conjStr J) L j' η y)

variable {S L u} {j' : AlmostComplexStructure E2 X.S} {η : Section E X} {y : X.S}

lemma crossSection_node (hy : y ∈ nodalPts X) : S.crossSection u L j' η y = 0 := by
  rw [crossSection, crSection_node hy, ContinuousLinearMap.comp_zero]

/-- The formula where `Γ` is invertible. -/
theorem crossSection_off (hy : y ∉ nodalPts X) (hO : vecAt u η y ∈ transportUnits L J) (v : E2) :
    S.crossSection u L j' η y v = Ring.inverse (L.transport J (u y) (η y)) (S.map (expMap L u η y)
      (dbarStr (conjStr J) j' (expMap L u η) y (Ring.inverse (deltaMap X j' y) v))) := by
  have h1 : ∀ b, L.transport J (u y) (η y) (Ring.inverse (L.transport J (u y) (η y)) b) = b := fun b =>
    congrArg (fun T : E →L[ℝ] E => T b) (Ring.mul_inverse_cancel _ hO.2)
  rw [crossSection, crSection_off hy, transport_conj]
  change Ring.inverse (L.transport J (u y) (η y)) (S.map (L.ex ⟨u y, η y⟩) (L.transport J (u y) (η y)
    (Ring.inverse (L.transport J (u y) (η y)) _))) = _
  rw [h1]; rfl

/-- `S ∘ ∂̄_{-J} w = ½ (S Tw + J S Tw j')`. -/
theorem map_dbarStr_conj (w : X.S → Q) (y : X.S) (v : E2) : S.map (w y) (dbarStr (conjStr J) j' w y v) =
    (1 / 2 : ℝ) • (S.map (w y) ((dAt w y : E2 →L[ℝ] E) v) +
      J.J (w y) (S.map (w y) ((dAt w y : E2 →L[ℝ] E) (j'.J y v)))) := by
  change S.map (w y) ((1 / 2 : ℝ) • ((dAt w y : E2 →L[ℝ] E) v +
    (conjStr J).J (w y) ((dAt w y : E2 →L[ℝ] E) (j'.J y v)))) = _
  rw [map_smul, map_add, S.map_conj]

/-- It takes values in the `(0,1)`-forms for `J`. -/
theorem crossSection_anti (j' : AlmostComplexStructure E2 X.S) (η : Section E X) (y : X.S) (v : E2) :
    S.crossSection u L j' η y (X.j.J y v) = -(J.J (u y) (S.crossSection u L j' η y v)) := by
  change S.crossMap L (vecAt u η y) (crSection u (conjStr J) L j' η y (X.j.J y v)) = _
  rw [crSection_anti, map_neg]
  exact congrArg Neg.neg (S.crossMap_conj L (u y) (η y) _)

/-- The reading of the form. -/
lemma rd_crossSection {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (hy : u y ∈ ψ.source) (v : E2) : rd ψ (u y) (S.crossSection u L j' η y v) =
      S.crossRead L ψ (ψ (u y), secRead u ψ η y) (rd ψ (u y) (crSection u (conjStr J) L j' η y v)) :=
  (S.crossRead_apply hψ hy (η y) _).symm

/-- **The form is continuous off the nodal points.** -/
theorem continuousAt_crossSection (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ' : δ < 2 * Real.pi) (hη : SecClass 3 δ u η) {κ : OpenPartialHomeomorph X.S ℂ}
    (hκ : P1soHolChart X κ) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hy : y ∈ κ.source)
    (hyn : y ∉ nodalPts X) (huy : u y ∈ ψ.source) (hO : vecAt u η y ∈ transportUnits L J)
    (hs : IsUnit (deltaMap X j' y)) :
    ContinuousAt (formRead u κ ψ (S.crossSection u L j' η)) y := by
  have h1 := continuousAt_crSection (J := (conjStr J)) (L := L) (j' := j') hu hδ hδ' hη hκ hψ hy hyn huy
    (by rw [transportUnits_conj]; exact hO) hs
  have hp : ContinuousAt (fun z => (ψ (u z), secRead u ψ η z)) y :=
    (ContinuousAt.comp (f := u) (g := ψ) (ψ.continuousAt huy) hu.continuous.continuousAt).prodMk
      ((hη.isContSection le_rfl hu.continuous).continuousAt_rd hu.continuous hψ huy)
  have h2 : ContinuousAt (fun z => S.crossRead L ψ (ψ (u z), secRead u ψ η z)) y :=
    ContinuousAt.comp (f := fun z => (ψ (u z), secRead u ψ η z)) (g := S.crossRead L ψ)
      (S.contDiffAt_crossRead hψ (mem_crDom_of hψ huy hO)).continuousAt hp
  refine (h2.clm_apply h1).congr ?_
  filter_upwards [hu.continuous.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds huy)] with z hz
  exact (rd_crossSection hψ hz _).symm

end AntiField

/-! ## 4. The section over the glued surfaces -/

namespace HolAtlas

variable (A : HolAtlas (E := E) X u) {J : AlmostComplexStructure E Q} (S : AntiField J) (L : LocalAddition E Q)
  (β : ℝ → ℝ) (a : X.nodes → ℂ)

/-- The value on `∂_s` on the neck at `x`, in the chart of `Q`. -/
def crossNeck (η : Section E X) (x : nodalPts X) (p : ℝ × ℝ) : E :=
  S.crossRead L (A.neckQ x) (A.glueU β a x p, A.glueH β a η x p) (A.crNeck (conjStr J) L β a η x p)

/-- The endomorphism `S(u(x))` in the chart of `Q` at `u(x)`. -/
def nodeField (x : nodalPts X) : E →L[ℝ] E :=
  (rd (A.neckQ x) (u x.1)).comp ((S.map (u x.1)).comp (rdInv (A.neckQ x) (u x.1)))

/-- **The value `S(u(x)) (∂_s - J(u(x)) ∂_t) ⊖_a η`** on the cylinder of `x`. -/
def antiCross (η : Section E X) (x : nodalPts X) (p : ℝ × ℝ) : E :=
  A.nodeField S x (A.antiCR (conjStr J) β a η x p)

open Classical in
/-- **The form `Γ⁻¹ ∘ ½ (S Tw + J S Tw j') ∘ δ⁻¹` over `S_a`**, `w = ⊕_a exp_u η`. -/
def gluedCross (j' : AlmostComplexStructure E2 X.S) (η : Section E X) :
    Form E X × (nodalPts X → ℝ × ℝ → E) :=
  (fun z => if z ∈ A.glueCore a then S.crossSection u L j' η z else 0,
    fun x p => if a (nodeOf x) ≠ 0 ∧ p.1 ∈ Icc 0 (lenAt a x) then A.crossNeck S L β a η x p else 0)

variable (JJ : ComplexAlong (E := E) u)

/-- **The form with `⊕̂_a = Γ⁻¹ ∘ ½ (S Tw + J S Tw j') ∘ δ⁻¹` and `⊖̂_a = S(u(x)) (∂_s - J(u(x)) ∂_t) ⊖_a η`.** -/
def filledCross (j' : AlmostComplexStructure E2 X.S) (η : Section E X) : Form E X :=
  A.hatUnglue JJ β a (A.gluedCross S L β a j' η) + A.hatCap β a JJ (A.antiCross S β a η)

variable {A S L β a JJ} {j' : AlmostComplexStructure E2 X.S} {η : Section E X}

lemma nodeField_partner (hu : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) (x : nodalPts X) :
    A.nodeField S (partner x) = A.nodeField S x := by
  rw [nodeField, nodeField, (neckQ_partner (A := A) hu x).1, (neckQ_partner (A := A) hu x).2]

lemma crossNeck_periodic (η : Section E X) (x : nodalPts X) (s t : ℝ) :
    A.crossNeck S L β a η x (s, t + 1) = A.crossNeck S L β a η x (s, t) := by
  simp only [crossNeck, crNeck_periodic, glueU_periodic, glueH_periodic]

lemma antiCross_periodic (η : Section E X) (x : nodalPts X) (s t : ℝ) :
    A.antiCross S β a η x (s, t + 1) = A.antiCross S β a η x (s, t) := by
  simp only [antiCross, antiCR_periodic]

lemma crossNeck_partner (hβ : IsCutoff β) (hu : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
    (η : Section E X) (x : nodalPts X) (p : ℝ × ℝ) :
    A.crossNeck S L β a η (partner x) ((lenAt a x, glTwist (a (nodeOf x))) - p) =
      -A.crossNeck S L β a η x p := by
  rw [crossNeck, crossNeck, crNeck_partner hβ hu, glueU_partner hβ, glueH_partner hβ, sub_sub_cancel,
    (neckQ_partner (A := A) hu x).2, map_neg]

lemma antiCross_partner (hβ : IsCutoff β) (hu : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
    (η : Section E X) (x : nodalPts X) (p : ℝ × ℝ) :
    A.antiCross S β a η (partner x) ((lenAt a x, glTwist (a (nodeOf x))) - p) = A.antiCross S β a η x p := by
  rw [antiCross, antiCross, antiCR_partner hβ hu, nodeField_partner hu]

/-! ### The values of the form -/

lemma filledCross_core {z : X.S} (hz : z ∈ A.glueCore a) :
    A.filledCross S L β a JJ j' η z = S.crossSection u L j' η z := by
  rw [filledCross, Pi.add_apply, hatCap_core _ hz, add_zero, hatUnglue_core _ hz]
  exact if_pos hz

lemma filledCross_node (hA : A.DisjointNecks) (x : nodalPts X) : A.filledCross S L β a JJ j' η x.1 = 0 := by
  rw [filledCross, Pi.add_apply, hatCap_node hA, add_zero, hatUnglue_node hA]
  have h : S.crossSection u L j' η x.1 = 0 := AntiField.crossSection_node x.2
  simp only [gluedCross, h, ite_self]

lemma hatUnglueNeck_gluedCross (ha : ∀ n, ‖a n‖ < 1 / 2) (hβ : IsCutoff β) {x : nodalPts X}
    (hx : a (nodeOf x) ≠ 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    hatUnglueNeck β a (A.gluedCross S L β a j' η) x p =
      F3 (βa β (lenAt a x) p.1) • A.crossNeck S L β a η x p := by
  have hR := four_lt_lenAt ha hx
  rw [hatUnglueNeck, unglueVal, smul_zero, zero_add]
  rcases le_or_gt p.1 (lenAt a x) with h | h
  · rw [stripExt_of_mem ⟨hp, h⟩]
    exact congrArg _ (if_pos ⟨hx, hp, h⟩)
  · rw [Neck.βa_zero hβ (by linarith), Neck.F3_zero, zero_smul, zero_smul]

variable (A S L β a η) in
/-- The value of the form on `∂_s` on the disc at `x`. -/
def crossVal (x : nodalPts X) (p : ℝ × ℝ) : E :=
  F3 (βa β (lenAt a x) p.1) • A.crossNeck S L β a η x p - F4 (βa β (lenAt a x) p.1) • A.antiCross S β a η x p

theorem filledCross_of_mem (hA : A.DisjointNecks) (ha : ∀ n, ‖a n‖ < 1 / 2) (hβ : IsCutoff β)
    {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) {z : X.S} (hz : z ∈ A.openDisc x) (hzx : z ≠ x.1) :
    A.filledCross S L β a JJ j' η z = A.capForm JJ (A.crossVal S L β a η x) x z := by
  have hp := (polar_of_mem_deep (openDisc_subset x hz) hzx).2.1
  rw [filledCross, Pi.add_apply, hatUnglue_of_mem hA _ hx hz hzx, hatCap_of_mem hA _ hx hz hzx]
  ext v
  simp only [capForm, hatUnglueNeck_gluedCross ha hβ hx hp, crossVal, map_sub, map_neg, antiExt_apply,
    cmat_apply, add_apply]
  module

/-- **The value on `∂_s` in positive polar coordinates.** -/
theorem formVal_filledCross (hA : A.DisjointNecks) (ha : ∀ n, ‖a n‖ < 1 / 2) (hβ : IsCutoff β)
    {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) {p : ℝ × ℝ} (hp : 0 < p.1) :
    A.formVal (A.filledCross S L β a JJ j' η) x p = A.crossVal S L β a η x p := by
  have h : A.neck x (A.neckPt x p) = expPolar p := (A.neck x).right_inv (A.mem_neck_target hp.le)
  rw [← nval_neckPt _ x hp.le, nval_of_cap (JJ := JJ) (A.neckPt_mem hp.le) (A.neckPt_ne hp.le)
    (filledCross_of_mem hA ha hβ hx (neckPt_mem_openDisc hp) (A.neckPt_ne hp.le)), h]
  have hq : (logE (expPolar p)).1 = p.1 := (expPolar_injOn (expPolar_logE (expPolar_ne_zero p))).1
  have h1 := comp_logE_expPolar (crossNeck_periodic (A := A) (S := S) (L := L) (β := β) (a := a) η x) p
  have h2 := comp_logE_expPolar (antiCross_periodic (A := A) (S := S) (β := β) (a := a) η x) p
  simp only [crossVal, hq, h1, h2]

lemma isAnti_filledCross (hA : A.DisjointNecks) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {z : X.S}
    (hz : z ∉ nodalPts X) : (ComplexAlong.of J hu).IsAnti
      (A.filledCross S L β a (ComplexAlong.of J hu) j' η) z := by
  refine (isAnti_hatUnglue hA (fun y hy _ v => ?_) hz).add (isAnti_hatCap hA _ z)
  have : (A.gluedCross S L β a j' η).1 y = S.crossSection u L j' η y := if_pos hy
  rw [this]; exact AntiField.crossSection_anti j' η y v

/-! ### The two equations -/

section Glued

variable {δ : ℝ} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
  (hδ : 0 ≤ δ) (hδ' : δ < 2 * Real.pi) (hη : SecClass 3 δ u η) (hS : A.IsSeparated)
  (hA : A.DisjointNecks) (hβ : IsCutoff β) (ha : ∀ n, ‖a n‖ < 1 / 2)

/-- The value of the section over `S` on a neck. -/
lemma formVal_crossSection (x : nodalPts X) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    A.formVal (S.crossSection u L j' η) x p = S.crossRead L (A.neckQ x) (A.neckU x p, A.nv η x p)
      (A.formVal (crSection u (conjStr J) L j' η) x p) := by
  rw [formVal_apply, formVal_apply]
  exact AntiField.rd_crossSection (A.neckQ_mem x) (A.neck_image x _ (A.neckPt_mem hp)) _

include hu hδ hδ' hη hS hβ in
/-- Near the boundary of the core the value on the neck is that of the section over `S`. -/
theorem crossNeck_eq_formVal (h : A.CRAdmissible J L β a j' η) {x : nodalPts X}
    (hx : a (nodeOf x) ≠ 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 < lenAt a x / 2 - 1) :
    A.crossNeck S L β a η x p = A.formVal (S.crossSection u L j' η) x p := by
  have e1 : A.glueU β a x p = A.neckU x p := (glueVal_eventuallyEq hβ hp').eq_of_nhds
  have e2 : A.glueH β a η x p = A.nv η x p := (glueVal_eventuallyEq hβ hp').eq_of_nhds
  rw [crossNeck, e1, e2, crNeck_eq_formVal hu hδ hδ' hη hS hβ (crAdmissible_conj h) hx hp hp',
    formVal_crossSection x hp]

include hu hδ hδ' hη hS hβ in
theorem continuousAt_crossNeck (h : A.CRAdmissible J L β a j' η) {x : nodalPts X}
    (hx : a (nodeOf x) ≠ 0) {p : ℝ × ℝ} (hp : p.1 ∈ Icc 0 (lenAt a x)) :
    ContinuousWithinAt (A.crossNeck S L β a η x) (Icc 0 (lenAt a x) ×ˢ univ) p := by
  have h1 := contDiffAt_glueU (A := A) (a := a) (x := x) hu hβ.smooth hp
  have h2 := contDiffAt_glueH (A := A) (a := a) (x := x) hu hδ hδ' hη hS hβ.smooth hp
  have hz : ContinuousAt (fun p => (A.glueU β a x p, A.glueH β a η x p)) p :=
    h1.continuousAt.prodMk h2.continuousAt
  have hF : ContinuousAt (fun p => S.crossRead L (A.neckQ x) (A.glueU β a x p, A.glueH β a η x p)) p :=
    ContinuousAt.comp (g := S.crossRead L (A.neckQ x))
      (S.contDiffAt_crossRead (A.neckQ_mem x) (h.neck x hx p hp).2).continuousAt hz
  exact hF.continuousWithinAt.clm_apply (continuousAt_crNeck hu hδ hδ' hη hS hβ.smooth (crAdmissible_conj h) hx hp)

include hu hm hδ hδ' hη hS hA hβ ha in
/-- **The section over `S_a` is a continuous `(0,1)`-form over `S_a`.** -/
theorem isGluedForm_gluedCross (h : A.CRAdmissible J L β a j' η) :
    A.IsGluedForm (ComplexAlong.of J hu) a (A.gluedCross S L β a j' η) := by
  have e : ∀ z ∈ A.glueCore a, (A.gluedCross S L β a j' η).1 z = S.crossSection u L j' η z :=
    fun z hz => if_pos hz
  have e2 : ∀ x, a (nodeOf x) ≠ 0 → ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 (lenAt a x) →
      (A.gluedCross S L β a j' η).2 x p = A.crossNeck S L β a η x p := fun x hx p hp => if_pos ⟨hx, hp⟩
  refine ⟨fun z hz _ v => ?_, fun z hz hzn κ hκ hzκ ψ hψ huz => ?_, fun z hz => ?_, fun x s t => ?_,
    fun x hx => ?_, fun x hx p hp => ?_, fun x hx t => ?_, fun z hz => if_neg hz,
    fun x p hp => if_neg hp⟩
  · rw [e z hz]; exact AntiField.crossSection_anti j' η z v
  · refine (AntiField.continuousAt_crossSection (S := S) (L := L) (j' := j') hu hδ hδ' hη hκ hψ hzκ hzn huz
      (h.transport z) (h.str z)).continuousWithinAt.congr (fun w hw => ?_) ?_
    · rw [formRead, formRead, e w hw]
    · rw [formRead, formRead, e z hz]
  · simp only [gluedCross, AntiField.crossSection_node hz, ite_self]
  · simp only [gluedCross, crossNeck_periodic]
  · exact fun p hp => (continuousAt_crossNeck hu hδ hδ' hη hS hβ h hx hp.1).congr
      (fun q hq => e2 x hx q hq.1) (e2 x hx p hp.1)
  · rw [e2 x hx p hp, e2 (partner x) (by rwa [nodeOf_partner]) _
      (by rw [lenAt_partner]; exact ⟨sub_nonneg.2 hp.2, sub_le_self _ hp.1⟩)]
    exact crossNeck_partner hβ hm η x p
  · have hR := four_lt_lenAt ha hx
    have hc := neckPt_zero_mem_glueCore (a := a) hA x t
    rw [e2 x hx _ ⟨le_rfl, by simp only; linarith⟩, crossNeck_eq_formVal hu hδ hδ' hη hS hβ h hx le_rfl
      (by simp only; linarith), formVal_apply, formVal_apply, e _ hc]

include hu hm hδ hδ' hη hS hA hβ ha in
/-- **The first equation**: `⊕̂_a` of the form is `Γ⁻¹ ∘ ½ (S Tw + J S Tw j') ∘ δ⁻¹`, `w = ⊕_a exp_u η`. -/
theorem hatTotalGlue_filledCross (h : A.CRAdmissible J L β a j' η) :
    A.hatTotalGlue β a (A.filledCross S L β a (ComplexAlong.of J hu) j' η) = A.gluedCross S L β a j' η := by
  rw [filledCross, map_add, hatTotalGlue_hatUnglue hA ha hβ
      (isGluedForm_gluedCross hu hm hδ hδ' hη hS hA hβ ha h),
    hatTotalGlue_hatCap hA ha hβ (antiCross_periodic η) (antiCross_partner hβ hm η), add_zero]

variable {σ : ℝ} {T : Set X.S}

include hu hm hδ hδ' hη hS hA hβ in
/-- **The second equation**: `⊖̂_a` of the form is `S(u(x)) (∂_s - J(u(x)) ∂_t) ⊖_a η`. -/
theorem hatAntiGlue_filledCross (hD : A.DeepNecks σ T) (hs : SmallFor σ a)
    (h : A.CRAdmissible J L β a j' η) {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) (p : ℝ × ℝ) :
    A.hatAntiGlue β a (A.filledCross S L β a (ComplexAlong.of J hu) j' η) x p = A.antiCross S β a η x p := by
  have ha : ∀ n, ‖a n‖ < 1 / 2 := fun n => (hs n).1
  have hg := isGluedForm_gluedCross (S := S) hu hm hδ hδ' hη hS hA hβ ha h
  have h1 := (projForm_eq_self_iff_antiGlue hA hβ hD hs (isForm_hatUnglue hA ha hβ hg hu.continuous)).1
    (projForm_hatUnglue hA hβ hg hD hs hu.continuous) x hx p
  rw [filledCross, hatAntiGlue_add, h1, zero_add,
    hatAntiGlue_hatCap hA ha hβ (antiCross_periodic η) (antiCross_partner hβ hm η) hx]

/-- The second summand vanishes where `⊖_a η = 0`. -/
lemma hatCap_antiCross_eq_zero (h : ∀ x, a (nodeOf x) ≠ 0 → ∀ p, A.antiGlue β a η x p = 0) :
    A.hatCap β a JJ (A.antiCross S β a η) = 0 := by
  funext z
  by_cases hz : ∃ x, a (nodeOf x) ≠ 0 ∧ z ∈ A.openDisc x ∧ z ≠ x.1
  · rw [hatCap, dif_pos hz]
    have h1 : A.antiGlue β a η hz.choose = fun _ => 0 := funext (h _ hz.choose_spec.1)
    ext v
    simp [antiCross, antiCR, h1, capForm, antiExt_apply, cmat_apply]
  · exact dif_neg hz

include hu hm hδ hδ' hη hS hA hβ in
/-- **`ρ_a` fixes the form if `⊖_a η = 0`.** -/
theorem projForm_filledCross (hD : A.DeepNecks σ T) (hs : SmallFor σ a) (h : A.CRAdmissible J L β a j' η)
    (h0 : ∀ x, a (nodeOf x) ≠ 0 → ∀ p, A.antiGlue β a η x p = 0) :
    A.projForm (ComplexAlong.of J hu) β a (A.filledCross S L β a (ComplexAlong.of J hu) j' η) =
      A.filledCross S L β a (ComplexAlong.of J hu) j' η := by
  rw [filledCross, hatCap_antiCross_eq_zero h0, add_zero]
  exact projForm_hatUnglue hA hβ (isGluedForm_gluedCross hu hm hδ hδ' hη hS hA hβ (fun n => (hs n).1) h) hD hs
    hu.continuous

end Glued

end HolAtlas

end GWMemoir.General
