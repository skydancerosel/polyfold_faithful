import GWMemoir.P1Zf5
import GWMemoir.P1GlGl30
import GWMemoir.P1NSmInv21

/-!
# The smooth chart in the model at a smooth centre: tools

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17
(pp. 72–75: transitions between the uniformizers at smooth stable maps), for genus `0`, three
marked points and `Q = S²`.

The smooth chart is `Ψ_sm(p, ξ) = M_p ∘ ex_id(ξ)`, `p ∈ Conf₃(S²)`, `ξ ∈ H₀`, `‖ξ‖ < r`.  This
file prepares the local charts of `Ψ_sm`, at every point, into the models at smooth centres:

* `p1zfCi hAs δ h0 hmono`: the centre `u = id` with the atlas and the weights of the smooth chart;
  `p1zf_chgAtlas_sec`: the change of centre between two atlases at the same `u` is the identity
  on sections;
* `p1zfEv C`: the evaluation of the sections at `e₀, e₁, e₂`, a continuous linear map; `p1zfEvSc`,
  the sc-operator `v ↦ (L(ev v), v)`;
* `p1zfTri u w = (ex(u(eᵢ), wᵢ))ᵢ` and `p1zfConf u`: the points `pᵢ` of `ex(u, η)` with `η(eᵢ) =
  wᵢ`; `contMDiffAt_p1zfConf`, `contMDiff_p1zfConfX`;
* **`p1zf_sm_out`**: a map from the smooth chart into the M-polyfold of a retract is sc-smooth
  where it is sc-smooth in the coordinates `(ψ_{p₀}(p), ξ)`;
* **`p1zf_fam_mob`**, **`p1zf_fam_mobInv`**: the families `M_p`, `M_p⁻¹` in the parameters.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The centre `u = id` and the change of atlas -/

section Centre

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The centre `u = id`** with the atlas and the weights of the smooth chart. -/
def p1zfCi : P1ggCentre where
  u := ncMU
  hu := contMDiff_ncMU
  A := As
  hA := hAs
  δ := δ
  h0 := h0
  hmono := hmono

/-- The sections at the centre `u = id` are those of `H₀`. -/
lemma p1zfCi_sec (x : (p1zfCi hAs δ h0 hmono).W 0) :
    p1g20Sec (p1zfCi hAs δ h0 hmono) x = p1H0Sec hAs δ h0 hmono x :=
  p1g20Sec_eq (C := p1zfCi hAs δ h0 hmono) (p1H0Sec_spec hAs δ h0 hmono x).1
    (p1H0Sec_spec hAs δ h0 hmono x).2

lemma p1zf_half : (0 : ℝ) < 1 / 2 := by norm_num

lemma p1zf_inner_self (q : S2) (v : E2) :
    (1 / 2 : ℝ) ≤ inner ℝ (q : E3) ((q : E3) + incD q v) := by
  rw [inner_add_right, inner_incD, add_zero, real_inner_self_eq_norm_sq, p1m_norm]; norm_num

/-- **Two atlases at the same `u`**: the change of centre is the identity on sections. -/
lemma p1zf_chgAtlas_sec (C C' : P1ggCentre) (h : C'.u = C.u) (x : C.W 0) :
    p1g20Sec C' (p1g10F C C' p1zf_half x) = p1g20Sec C x := by
  have hs := p1g20Sec_spec C x
  obtain ⟨hc, hr⟩ := p1g10F_isRep C C' p1zf_half hs.1 hs.2 (fun y => by
    rw [h]; exact p1zf_inner_self _ _)
  refine (p1g20Sec_eq hc hr).trans (funext fun y => ?_)
  change ncM_exInv (C'.u y) (ncM_ex ⟨C.u y, p1g20Sec C x y⟩) = _
  rw [h]
  exact ncM_exInv_ex _ _

end Centre

/-! ## 2. The evaluation at the marked points -/

section Ev

variable (C : P1ggCentre)

/-- **The evaluation at `y`** of the sections at the centre `C`. -/
def p1zfEv1 (y : S2) : C.W 0 →L[ℝ] E2 :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun x => p1g20Sec C x y
      map_add' := fun x x' => by rw [p1g20Sec_add]; rfl
      map_smul' := fun c x => by rw [p1g20Sec_smul]; rfl }
    (by
      refine ⟨‖retrD (C.u y)‖ * p1g10K C.hu C.A C.hA, fun x => ?_⟩
      have h := p1g10_incD_le C.hu C.hA (p1g20Sec_spec C x).1 (p1g20Sec_spec C x).2 y
      change ‖p1g20Sec C x y‖ ≤ _
      calc ‖p1g20Sec C x y‖ = ‖retrD (C.u y) (incD (C.u y) (p1g20Sec C x y))‖ := by
            rw [retrD_incD]
        _ ≤ ‖retrD (C.u y)‖ * ‖incD (C.u y) (p1g20Sec C x y)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖retrD (C.u y)‖ * (p1g10K C.hu C.A C.hA * ‖x‖) :=
            mul_le_mul_of_nonneg_left h (norm_nonneg _)
        _ = _ := (mul_assoc _ _ _).symm)

/-- **The evaluation at `e₀, e₁, e₂`.** -/
def p1zfEv : C.W 0 →L[ℝ] (Fin 3 → E2) := ContinuousLinearMap.pi fun i => p1zfEv1 C (pt i)

lemma p1zfEv_apply (x : C.W 0) (i : Fin 3) : p1zfEv C x i = p1g20Sec C x (pt i) := rfl

/-- **The sc-operator `v ↦ (L(ev v), v)`.** -/
def p1zfEvSc (L : (Fin 3 → E2) →L[ℝ] P1zfL) :
    ScOperator C.W ((ScBanach.const P1zfL).prod C.W) where
  lvl m := ((L.comp (p1zfEv C)).comp (C.W.toBase m)).prod (ContinuousLinearMap.id ℝ _)
  incl_comm _ _ := rfl

lemma p1zfEvSc_zero (L : (Fin 3 → E2) →L[ℝ] P1zfL) (x : C.W 0) :
    p1zfEvSc C L 0 x = (L (p1zfEv C x), x) := rfl

end Ev

/-! ## 3. The points `pᵢ` from the values of the section -/

section Conf

variable (u : S2 → S2)

/-- The triple `(ex(u(eᵢ), wᵢ))ᵢ`. -/
def p1zfTri (w : Fin 3 → E2) : S2 × S2 × S2 :=
  (ncM_localAddition.ex ⟨u (pt 0), w 0⟩, ncM_localAddition.ex ⟨u (pt 1), w 1⟩,
    ncM_localAddition.ex ⟨u (pt 2), w 2⟩)

open Classical in
/-- **The triple as a point of `Conf₃`** (the standard triple where two points coincide). -/
def p1zfConf (w : Fin 3 → E2) : p1Conf3 :=
  if h : p1zfTri u w ∈ p1Conf3 then ⟨_, h⟩ else p1Std

variable {u}

lemma p1zfConf_val {w : Fin 3 → E2} (h : p1zfTri u w ∈ p1Conf3) :
    ((p1zfConf u w : p1Conf3) : S2 × S2 × S2) = p1zfTri u w := by
  rw [p1zfConf, dif_pos h]

lemma p1zfConf_pt {w : Fin 3 → E2} (h : p1zfTri u w ∈ p1Conf3) (i : Fin 3) :
    p1Pt (p1zfConf u w) i = ncM_localAddition.ex ⟨u (pt i), w i⟩ := by
  have e := p1zfConf_val h
  fin_cases i
  · exact congrArg Prod.fst e
  · exact congrArg (fun t => t.2.1) e
  · exact congrArg (fun t => t.2.2) e

lemma p1zfConf_eq {w : Fin 3 → E2} {p : p1Conf3}
    (h : ∀ i, ncM_localAddition.ex ⟨u (pt i), w i⟩ = p1Pt p i) :
    p1zfTri u w ∈ p1Conf3 ∧ p1zfConf u w = p := by
  have ht : p1zfTri u w = (p : S2 × S2 × S2) :=
    Prod.ext (h 0) (Prod.ext (h 1) (h 2))
  have hm : p1zfTri u w ∈ p1Conf3 := by rw [ht]; exact p.2
  exact ⟨hm, Subtype.ext ((p1zfConf_val hm).trans ht)⟩

lemma p1zf_contMDiff_ex (q : S2) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun v : E2 => ncM_localAddition.ex ⟨q, v⟩ := fun v => by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ (fun v : E2 => (q : E3) + incD q v) v :=
    (contDiff_const.add (incD q).contDiff).contMDiff.contMDiffAt
  exact ContMDiffAt.comp (g := retr) (f := fun v : E2 => (q : E3) + incD q v) v
    (ncM_contMDiffAt_retr (p1zf_add_ne q v)) h1

lemma p1zf_contMDiff_tri (i : Fin 3) :
    ContMDiff 𝓘(ℝ, Fin 3 → E2) 𝓘(ℝ, E2) ∞ fun w : Fin 3 → E2 =>
      ncM_localAddition.ex ⟨u (pt i), w i⟩ := by
  have hp : ContMDiff 𝓘(ℝ, Fin 3 → E2) 𝓘(ℝ, E2) ∞ fun w : Fin 3 → E2 => w i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => E2) i).contDiff.contMDiff
  exact (p1zf_contMDiff_ex (u (pt i))).comp hp

lemma isOpen_p1zfTri : IsOpen {w : Fin 3 → E2 | p1zfTri u w ∈ p1Conf3} := by
  have hc : Continuous (p1zfTri u) :=
    (p1zf_contMDiff_tri 0).continuous.prodMk
      ((p1zf_contMDiff_tri 1).continuous.prodMk (p1zf_contMDiff_tri 2).continuous)
  exact p1Conf3.isOpen.preimage hc

theorem contMDiffAt_p1zfConf {w : Fin 3 → E2} (h : p1zfTri u w ∈ p1Conf3) :
    ContMDiffAt 𝓘(ℝ, Fin 3 → E2) p1I3 ∞ (p1zfConf u) w := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hv : ContMDiffAt 𝓘(ℝ, Fin 3 → E2) p1I3 ∞ (p1zfTri u) w :=
    ((p1zf_contMDiff_tri 0).contMDiffAt).prodMk
      (((p1zf_contMDiff_tri 1).contMDiffAt).prodMk ((p1zf_contMDiff_tri 2).contMDiffAt))
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_p1zfTri.mem_nhds h] with w' hw'
  exact p1zfConf_val hw'

/-- **The extension of the `Conf₃` component to all `w`.** -/
theorem contMDiff_p1zfConfX (b : ContDiffBump (0 : Fin 3 → E2)) {w₀ : Fin 3 → E2}
    (hb : ball w₀ b.rOut ⊆ {w | p1zfTri u w ∈ p1Conf3}) :
    ContMDiff 𝓘(ℝ, Fin 3 → E2) p1I3 ∞ fun w => p1zfConf u (p1nsShr b w₀ w) := fun w =>
  ContMDiffAt.comp (g := p1zfConf u) (f := p1nsShr b w₀) w
    (contMDiffAt_p1zfConf (hb (p1nsShr_mem b w₀ w)))
    (contDiff_p1nsShr b w₀).contMDiff.contMDiffAt

end Conf

/-! ## 4. The parameters -/

section Par

/-- The chart coordinates of `p` as parameters. -/
def p1zfLp : (E2 × E2 × E2) →L[ℝ] P1zfL :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => p1nsEnc (0, ![x.1, x.2.1, x.2.2])
      map_add' := fun x y => by
        rw [← map_add]
        congr 1
        refine Prod.ext (add_zero _).symm (funext fun i => ?_)
        fin_cases i <;> rfl
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        refine Prod.ext (smul_zero _).symm (funext fun i => ?_)
        fin_cases i <;> rfl }

/-- The chart coordinates read from the parameters. -/
def p1zfMp (l : P1zfL) : E2 × E2 × E2 :=
  ((p1nsEnc.symm l).2 0, (p1nsEnc.symm l).2 1, (p1nsEnc.symm l).2 2)

lemma p1zfMp_Lp (x : E2 × E2 × E2) : p1zfMp (p1zfLp x) = x := by
  have e : p1nsEnc.symm (p1zfLp x) = (0, ![x.1, x.2.1, x.2.2]) :=
    p1nsEnc.symm_apply_apply _
  rw [p1zfMp, e]
  rfl

lemma p1zf_contDiff_enc : ContDiff ℝ ∞ fun l : P1zfL => (p1nsEnc.symm l).2 :=
  contDiff_snd.comp p1nsEnc.symm.contDiff

lemma contDiff_p1zfMp : ContDiff ℝ ∞ p1zfMp :=
  ((contDiff_pi.1 p1zf_contDiff_enc) 0).prodMk
    (((contDiff_pi.1 p1zf_contDiff_enc) 1).prodMk ((contDiff_pi.1 p1zf_contDiff_enc) 2))

/-- The values `w` as parameters. -/
def p1zfLw : (Fin 3 → E2) →L[ℝ] P1zfL :=
  (p1nsEnc : (ℂ × (Fin 3 → E2)) →L[ℝ] P1zfL).comp (ContinuousLinearMap.inr ℝ ℂ (Fin 3 → E2))

lemma p1zfLw_symm (w : Fin 3 → E2) : (p1nsEnc.symm (p1zfLw w)).2 = w := by
  have e : p1nsEnc.symm (p1zfLw w) = (0, w) := p1nsEnc.symm_apply_apply _
  rw [e]

/-- The parameters of the chart at `p₀`. -/
def p1zfLamP (p₀ : p1Conf3) : Set P1zfL := p1zfMp ⁻¹' (extChartAt p1I3 p₀).target

lemma isOpen_p1zfLamP (p₀ : p1Conf3) : IsOpen (p1zfLamP p₀) :=
  (isOpen_extChartAt_target p₀).preimage contDiff_p1zfMp.continuous

/-- **The family `M_p`**, `p` the point with the chart coordinates `l`. -/
def p1zfFp (p₀ : p1Conf3) (l : P1zfL) : S2 → S2 := p1Mob ((extChartAt p1I3 p₀).symm (p1zfMp l))

theorem p1zf_fam_mob (p₀ : p1Conf3) : P1zfFam (p1zfLamP p₀) (p1zfFp p₀) := fun l hl q => by
  have h1 : ContMDiffAt 𝓘(ℝ, P1zfL) p1I3 ∞
      (fun l : P1zfL => (extChartAt p1I3 p₀).symm (p1zfMp l)) l :=
    ((contMDiffOn_extChartAt_symm (n := ∞) p₀).contMDiffAt
      ((isOpen_extChartAt_target p₀).mem_nhds hl)).comp l contDiff_p1zfMp.contMDiff.contMDiffAt
  have h2 : ContMDiffAt (𝓘(ℝ, P1zfL).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun w : P1zfL × S2 => (extChartAt p1I3 p₀).symm (p1zfMp w.1)) (l, q) :=
    ContMDiffAt.comp (g := fun l : P1zfL => (extChartAt p1I3 p₀).symm (p1zfMp l))
      (f := fun w : P1zfL × S2 => w.1) (l, q) h1 contMDiffAt_fst
  have h3 : ContMDiffAt (𝓘(ℝ, P1zfL).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun w : P1zfL × S2 => w.2) (l, q) := contMDiffAt_snd
  exact ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) (g := fun w : p1Conf3 × S2 => p1Mob w.1 w.2)
    (f := fun w : P1zfL × S2 => ((extChartAt p1I3 p₀).symm (p1zfMp w.1), w.2)) (l, q)
    (contMDiff_p1Mob _) (h2.prodMk h3)

/-- The parameters with a triple in `Conf₃`. -/
def p1zfLamW (u : S2 → S2) : Set P1zfL := {l | p1zfTri u (p1nsEnc.symm l).2 ∈ p1Conf3}

lemma isOpen_p1zfLamW (u : S2 → S2) : IsOpen (p1zfLamW u) :=
  isOpen_p1zfTri.preimage p1zf_contDiff_enc.continuous

/-- **The family `M_p⁻¹`**, `p` the point of the values `w`. -/
def p1zfFw (u : S2 → S2) (l : P1zfL) : S2 → S2 := p1MobInv (p1zfConf u (p1nsEnc.symm l).2)

theorem p1zf_fam_mobInv (u : S2 → S2) : P1zfFam (p1zfLamW u) (p1zfFw u) := fun l hl q => by
  have h1 : ContMDiffAt 𝓘(ℝ, P1zfL) p1I3 ∞
      (fun l : P1zfL => p1zfConf u (p1nsEnc.symm l).2) l :=
    ContMDiffAt.comp (g := p1zfConf u) (f := fun l : P1zfL => (p1nsEnc.symm l).2) l
      (contMDiffAt_p1zfConf hl) p1zf_contDiff_enc.contMDiff.contMDiffAt
  have h2 : ContMDiffAt (𝓘(ℝ, P1zfL).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun w : P1zfL × S2 => p1zfConf u (p1nsEnc.symm w.1).2) (l, q) :=
    ContMDiffAt.comp (g := fun l : P1zfL => p1zfConf u (p1nsEnc.symm l).2)
      (f := fun w : P1zfL × S2 => w.1) (l, q) h1 contMDiffAt_fst
  have h3 : ContMDiffAt (𝓘(ℝ, P1zfL).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun w : P1zfL × S2 => w.2) (l, q) := contMDiffAt_snd
  exact ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2))
    (g := fun w : p1Conf3 × S2 => p1MobInv w.1 w.2)
    (f := fun w : P1zfL × S2 => (p1zfConf u (p1nsEnc.symm w.1).2, w.2)) (l, q)
    (contMDiff_p1MobInv _) (h2.prodMk h3)

end Par

/-! ## 5. Maps out of the smooth chart -/

section Out

variable {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs} {r : ℝ} (hr : 0 < r)

set_option quotPrecheck false in
local notation "EX" => (ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)

/-- The coordinates `(ψ_{p₀}(p), ξ)` of a point of the smooth chart. -/
def p1zfCrd (p₀ : p1Conf3) (z : p1SmO hAs δs h0s hmonos r) : (EX) 0 :=
  (extChartAt p1I3 p₀ z.1, p1ssXi hAs δs h0s hmonos z)

/-- The points with `p ∈ dom ψ_{p₀}` and coordinates in `O'`. -/
def p1zfDom (r : ℝ) (p₀ : p1Conf3) (O' : Set ((EX) 0)) : Set (p1SmO hAs δs h0s hmonos r) :=
  {z | z.1 ∈ (extChartAt p1I3 p₀).source ∧ p1zfCrd p₀ z ∈ O'}

lemma p1zf_continuousOn_crd (p₀ : p1Conf3) :
    ContinuousOn (p1zfCrd (hAs := hAs) (h0s := h0s) (hmonos := hmonos) (r := r) p₀)
      {z | z.1 ∈ (extChartAt p1I3 p₀).source} :=
  ((continuousOn_extChartAt (I := p1I3) p₀).comp continuous_fst.continuousOn fun _ hz => hz).prodMk
    (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd)).continuousOn

lemma isOpen_p1zfDom (p₀ : p1Conf3) {O' : Set ((EX) 0)} (hO' : IsOpen O') :
    IsOpen (p1zfDom (hAs := hAs) (h0s := h0s) (hmonos := hmonos) r p₀ O') :=
  (p1zf_continuousOn_crd p₀).isOpen_inter_preimage
    ((isOpen_extChartAt_source (I := p1I3) p₀).preimage continuous_fst) hO'

/-- **A map from the smooth chart into the M-polyfold of a retract is sc-smooth** where it is
sc-smooth in the coordinates `(ψ_{p₀}(p), ξ)`. -/
theorem p1zf_sm_out {W' : ScBanach} {C' O₁ : Set (W' 0)} (hO₁ : IsScRetract W' C' O₁) (o₁ : O₁)
    (p₀ : p1Conf3) {O' : Set ((EX) 0)} (hO' : IsOpen O') {Ft : (EX) 0 → W' 0}
    (hF : IsScSmooth (E := EX) (F := W') O' Ft)
    {τ : p1SmO hAs δs h0s hmonos r → ULift.{1} O₁}
    (hτ : ∀ z ∈ p1zfDom r p₀ O', (τ z).down.1 = Ft (p1zfCrd p₀ z)) :
    (p1SmPoly hAs δs h0s hmonos hr).IsScSmoothOn (saUPolyR hO₁ o₁) τ (p1zfDom r p₀ O') := by
  have hUo := isOpen_p1zfDom (hAs := hAs) (h0s := h0s) (hmonos := hmonos) (r := r) p₀ hO'
  have hcont : ContinuousOn τ (p1zfDom r p₀ O') := by
    have hind : Topology.IsInducing (fun z : ULift.{1} O₁ => z.down.1) :=
      Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
    refine hind.continuousOn_iff.2 ?_
    exact ((hF 0).continuousOn_base.comp ((p1zf_continuousOn_crd p₀).mono fun z hz => hz.1)
      fun z hz => hz.2).congr hτ
  refine MPolyfold.IsScSmoothOn.of_exists_charts hUo hcont fun x hx => ?_
  set φ₁ := manifoldChart p1I3 (Homeomorph.refl p1Conf3)
    (chartAt (ModelProd E2 (ModelProd E2 E2)) p₀)
  set φ₂ := saURetractChart (p1sm_isScRetract_ball hAs δs h0s hmonos r) ⟨0, mem_ball_self hr⟩
  set φ := φ₁.prod φ₂
  set ψ := saURetractChart hO₁ o₁
  set V : Set (p1SmO hAs δs h0s hmonos r) := p1zfDom r p₀ O' ∩ φ.source
  have hVo : IsOpen V := hUo.inter φ.isOpen_source
  have hVφ : V ⊆ φ.source := inter_subset_right
  have hφ : (p1SmPoly hAs δs h0s hmonos hr).IsChart φ :=
    (isChart_manifoldChart_chartAt _ p₀).prod
      ((saUPolyR (p1sm_isScRetract_ball hAs δs h0s hmonos r)
        ⟨0, mem_ball_self hr⟩).isChart_of_mem (mem_singleton _))
  have hψ : (saUPolyR hO₁ o₁).IsChart ψ := (saUPolyR hO₁ o₁).isChart_of_mem (mem_singleton _)
  have hsrc : ∀ z ∈ p1zfDom r p₀ O', z ∈ φ.source := fun z hz => by
    have h := hz.1
    rw [extChartAt_source] at h
    exact ⟨h, trivial⟩
  refine ⟨φ, ψ, V, hφ, hψ, hVo, ⟨hx, hsrc x hx⟩, fun p hp => ⟨hp.1, hp.2⟩,
    fun _ _ => mem_univ _, ?_⟩
  obtain ⟨W, hW, hWeq⟩ := φ.exists_isOpen_image_eq hVφ hVo
  have hO : IsOpen φ.model.O := by
    change IsOpen (φ₁.model.O ×ˢ φ₂.model.O)
    exact ((chartAt (ModelProd E2 (ModelProd E2 E2)) p₀).isOpen_extend_target (I := p1I3)).prod
      isOpen_ball
  have hSo : IsOpen (φ '' V) := by rw [hWeq]; exact hO.inter hW
  have hC : φ.model.C = univ := by
    change φ₁.model.C ×ˢ φ₂.model.C = univ
    exact univ_prod_univ
  have hR : IsRelOpenInQuadrant φ.model.E univ (φ '' V) :=
    ⟨isPartialQuadrant_univ _, φ '' V, hSo, (inter_univ _).symm⟩
  have himg : φ '' V ⊆ O' := by
    rintro _ ⟨p, hp, rfl⟩
    exact hp.1.2
  rw [hC]
  refine (isScSmoothRetractMap_iff_exists hR.isScRetract).2
    ⟨fun _ _ => (τ _).down.2, ScRetraction.id hR, image_id _, ?_⟩
  refine IsScSmooth.congr hR.isScDomain ?_ (hF.of_subset hR.isScDomain himg)
  rintro _ ⟨p, hp, rfl⟩
  change Ft (φ p) = ψ (τ (φ.symm (φ p)))
  rw [φ.symm_apply_apply (hVφ hp)]
  exact (hτ p hp.1).symm

end Out

end GWMemoir
