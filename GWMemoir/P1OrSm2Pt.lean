import GWMemoir.P1OrSmCov
import GWMemoir.P1OrEv
import GWMemoir.P1OrSm2Gen

/-!
# `p1OrEv` as an orientation of the section of the smooth chart at the points `(p, 0)`

HWZ, Memoirs AMS 248 no. 1179, Theorem 1.12 (p. 9); 2021 book, Definition 6.6.16 (p. 225) and
the remarks after Theorem 6.6.17 (p. 275), for `Z_{0,3}(ℙ¹, [ℙ¹])`, smooth chart `O_sm`.

The strong bundle `O_sm × F₀` is read in the charts `p1OrC q` (the product chart
`p1SmChart q` of `Conf₃ × B_r`, pulled back to `O × F₀`; `cpDChart`), where the principal part of
the section is `p1SmF`.

* `p1Mz p = (p, 0)`; `p1Mz_isZeroAt`: these are zeros of the section.
* **`p1OrC_linAt`, `p1OrC_linKer`**: at a level-`1` lift `z` of a point with `P z = 0` (in
  particular of `(p, 0)`, `p1Mz_lift`), the linearisation of the section in `p1OrC q` is
  `S = p1S 0`, and `ker f'(z) = ker S` (`p1KerS`), in every chart `p1OrC q`.
* **`p1Mz_isLinSurjAt`**: `f'(p, 0)` is onto (`0 < δ₀`).
* `p1KerRay p`: `p1OrEv p` as a ray of `λ(ker S)` (`p1KerRay_eq_iff`, `p1KerRay_eq_iff_cx`).
* **`p1OrMz p`**: the element of `Or_{(p,0)}^f` whose tangent orientation in `p1OrC p`
  (`tangentOr`, through `toChartOr`) is `p1KerRay p` (`p1OrMz_tangentOr`, `p1OrMz_eq_iff`).
* `p1OrSm0`: an orientation `o₀` of `f` at all smooth points with `o₀(p, 0) = p1OrMz p`
  (`p1OrSm0_mz`).
* **`p1_sm_sectionOr_iff_local`**: there is an orientation of the section of `O_sm`
  (Definition 6.6.16) equal to `p1OrMz p` at every `(p, 0)` iff near every point the values
  `p1OrMz p` at the points `(p, 0)` are those of a continuous orientation over an open set.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Metric Module

noncomputable section

namespace GWMemoir

open Polyfold MPolyfold Polyfold.StrongRetr Polyfold.StrongBundle

section Gen

variable {C : GroupoidalCategory.{1}} (Ψ : C.Uniformizer) (E F : ScBanach)

/-- The pulled-back chart of `O × F₀` over a chart `ψ` of `O` with open model, as a chart of the
bundle `(cpData Ψ E F).B`. -/
abbrev cpDChart (ψ : MChart Ψ.O) (hψ : Ψ.P.IsChart ψ)
    (hO : IsRelOpenInQuadrant ψ.model.E ψ.model.C ψ.model.O) (q₀ : (cpData Ψ E F).K) :
    StrongBundleChart Ψ.P (cpData Ψ E F).p :=
  (cpChartData (E := E) (F := F) ψ hψ hO).toChart q₀

variable {Ψ E F}

theorem cpDChart_isChart {ψ : MChart Ψ.O} (hψ : Ψ.P.IsChart ψ)
    (hO : IsRelOpenInQuadrant ψ.model.E ψ.model.C ψ.model.O) (q₀ : (cpData Ψ E F).K) :
    (cpData Ψ E F).B.IsChart (cpDChart Ψ E F ψ hψ hO q₀) :=
  cpChartData_isChart hψ hO q₀

theorem cpDChart_principal {ψ : MChart Ψ.O} (hψ : Ψ.P.IsChart ψ)
    (hO : IsRelOpenInQuadrant ψ.model.E ψ.model.C ψ.model.O) (q₀ : (cpData Ψ E F).K)
    (k : Ψ.O → F 0) (v : ψ.model.E 0) :
    (cpDChart Ψ E F ψ hψ hO q₀).principal (cpSec Ψ E F k) v = k (ψ.symm v) := rfl

theorem cpDChart_U {ψ : MChart Ψ.O} (hψ : Ψ.P.IsChart ψ)
    (hO : IsRelOpenInQuadrant ψ.model.E ψ.model.C ψ.model.O) (q₀ : (cpData Ψ E F).K) :
    (cpDChart Ψ E F ψ hψ hO q₀).U = ψ.model.O := rfl

theorem cpDChart_R {ψ : MChart Ψ.O} (hψ : Ψ.P.IsChart ψ)
    (hO : IsRelOpenInQuadrant ψ.model.E ψ.model.C ψ.model.O) (q₀ : (cpData Ψ E F).K) (u) :
    (cpDChart Ψ E F ψ hψ hO q₀).R u = u := rfl

theorem cpDChart_φ {ψ : MChart Ψ.O} (hψ : Ψ.P.IsChart ψ)
    (hO : IsRelOpenInQuadrant ψ.model.E ψ.model.C ψ.model.O) (q₀ : (cpData Ψ E F).K) :
    (cpDChart Ψ E F ψ hψ hO q₀).φ = ψ := rfl

end Gen

section Pt

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r)
  (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ)

local notation "ΨS" => p1SmUnif hA δ h0 hmono hr hrR d

/-- The point `(p, 0)` of the Möbius stratum `Conf₃ × {0}` of `O_sm`. -/
abbrev p1Mz (p : p1Conf3) : p1SmO hA δ h0 hmono r := (p, ULift.up ⟨0, mem_ball_self hr⟩)

lemma p1o2_relOpen (q : p1Conf3) :
    IsRelOpenInQuadrant (p1SmChart hA δ h0 hmono hr q).model.E
      (p1SmChart hA δ h0 hmono hr q).model.C (p1SmChart hA δ h0 hmono hr q).model.O := by
  rw [p1SmChart_model_C]; exact relOpen_of_isOpen (p1SmChart_isOpen_O hA δ h0 hmono hr q)

/-- **The strong bundle chart of `O_sm × F₀` over the product chart at `q`.** -/
abbrev p1OrC (q : p1Conf3) :=
  cpDChart (ΨS) (p1SmX hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono)
    (p1SmChart hA δ h0 hmono hr q) (p1SmChart_isChart hA δ h0 hmono hr q)
    (p1o2_relOpen hA δ h0 hmono hr q)
    (cpSec (ΨS) (p1SmX hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono) (fun _ => 0)
      (p1Mz hA δ h0 hmono hr q))

theorem p1OrC_isChart (q : p1Conf3) :
    (p1OrBun hA δ h0 hmono hr hrR d).IsChart (p1OrC hA δ h0 hmono hr hrR d q) :=
  cpDChart_isChart _ _ _

/-- In the chart `p1OrC q` the section reads `p1SmF` on the model. -/
theorem p1OrC_principal (q : p1Conf3) {v : (p1SmX hA δ h0 hmono) 0}
    (hv : v ∈ (p1SmChart hA δ h0 hmono hr q).model.O) :
    (p1OrC hA δ h0 hmono hr hrR d q).principal (p1OrSec hA G δ h0 hmono hr hrR d) v =
      p1SmF hA G δ h0 hmono v := by
  have h := p1_sec_sm hA G δ h0 hmono hr hrR d
  change (p1OrC hA δ h0 hmono hr hrR d q).principal
    (fun z => (p1BunData_sm hA δ h0 hmono (ΨS)).lift z (p1G_sm hA G δ h0 hmono hr hrR d z)) v = _
  rw [h]
  exact p1BunK_chart hA G δ h0 hmono hr q v hv

lemma p1SmScale_zero_p1Mz (p : p1Conf3) :
    p1SmScale hA δ h0 hmono 0 (p1Mz hA δ h0 hmono hr p) = p1Mz hA δ h0 hmono hr p :=
  Prod.ext rfl (congrArg ULift.up (Subtype.ext (zero_smul ℝ _)))

/-- The `H₀`-coordinate of `(p, 0)` in the product chart at `q` is `0`. -/
lemma p1SmChart_p1Mz_snd (q p : p1Conf3) :
    (p1SmChart hA δ h0 hmono hr q (p1Mz hA δ h0 hmono hr p)).2 = 0 := by
  rw [← p1SmScale_zero_p1Mz hA δ h0 hmono hr p, p1SmChart_scale]
  exact zero_smul ℝ _

lemma p1Mz_mem_source_iff (q p : p1Conf3) :
    p1Mz hA δ h0 hmono hr p ∈ (p1SmChart hA δ h0 hmono hr q).source ↔
      p ∈ (chartAt (ModelProd E2 (ModelProd E2 E2)) q).source := by
  change (p ∈ _ ∧ _ ∈ (univ : Set _)) ↔ _
  simp only [mem_univ, and_true]
  rfl

/-- `(p, 0)` is a smooth point of `O_sm`. -/
lemma p1Mz_mem_smoothSet (p : p1Conf3) :
    p1Mz hA δ h0 hmono hr p ∈ (p1SmPoly hA δ h0 hmono hr).smoothSet := by
  have hs : (p1SmChart hA δ h0 hmono hr p (p1Mz hA δ h0 hmono hr p) : (p1SmX hA δ h0 hmono) 0) ∈
      ((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hA δ h0 hmono)).smoothLvl 0 := by
    rw [ScBanach.prod_smoothLvl]
    refine ⟨?_, ?_⟩
    · change _ ∈ (ScBanach.constScale (E2 × E2 × E2)).smoothLvl 0
      rw [ScBanach.constScale_smoothLvl]; exact mem_univ _
    · change (p1SmChart hA δ h0 hmono hr p (p1Mz hA δ h0 hmono hr p)).2 ∈ _
      rw [p1SmChart_p1Mz_snd]
      exact (p1H0 hA δ h0 hmono).smooth.zero_mem
  exact (MPolyfold.mem_smoothSet_iff (p1SmChart_isChart hA δ h0 hmono hr p)
    (mem_p1SmChart_source hA δ h0 hmono hr (p1Mz hA δ h0 hmono hr p))).2 hs

end Pt

section Zero

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r)
  (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ) (hδ : 0 < δ 0) (hrS : r ≤ s2RegRad A)

local notation "ΨS" => p1SmUnif hA δ h0 hmono hr hrR d

/-- **`(p, 0)` is a zero of the section of `O_sm`** (`s2F 0 = 0`). -/
theorem p1Mz_isZeroAt (p : p1Conf3) :
    IsZeroAt (p1BunData_sm hA δ h0 hmono (ΨS)).p (p1OrSec hA G δ h0 hmono hr hrR d)
      (p1Mz hA δ h0 hmono hr p) := by
  have hy := mem_p1SmChart_source hA δ h0 hmono hr (p1Mz hA δ h0 hmono hr p)
  refine ((p1OrC hA δ h0 hmono hr hrR d p).isZeroAt_iff
    (fun z => (p1BunData_sm hA δ h0 hmono (ΨS)).p_lift z _) hy).2 ?_
  refine (p1OrC_principal hA G δ h0 hmono hr hrR d p
    ((p1SmChart hA δ h0 hmono hr p).mapsTo_model _ hy)).trans ?_
  have h2 := p1SmChart_p1Mz_snd hA δ h0 hmono hr p p
  change s2F jStd hA G δ h0 hmono
    (p1SmChart hA δ h0 hmono hr p (p1Mz hA δ h0 hmono hr p)).2.1 = 0
  rw [h2]
  exact s2F_zero hA G δ h0 hmono



/-- `p1SmF` is sc-smooth on the model of the product chart. -/
lemma p1OrC_isScSmooth (q : p1Conf3) :
    IsScSmooth (p1OrC hA δ h0 hmono hr hrR d q).U (p1SmF hA G δ h0 hmono) :=
  IsScSmooth.of_subset (p1OrC hA δ h0 hmono hr hrR d q).relOpen.isScDomain (subset_univ _)
    (p1SmF_isScSmooth_univ hA G δ h0 hmono)

/-- `r_R = id` in `p1OrC q`. -/
lemma p1OrC_r (q : p1Conf3) (u : (p1SmX hA δ h0 hmono) 0) :
    StrongRetr.r (p1OrC hA δ h0 hmono hr hrR d q).R u = u := rfl

/-- **`T_zO = E₀`** in `p1OrC q`: `D r_R(z) = id`. -/
lemma p1OrC_mem_T (q : p1Conf3) {z : (p1OrC hA δ h0 hmono hr hrR d q).φ.model.E 1}
    (hzU : z ∈ (p1OrC hA δ h0 hmono hr hrR d q).φ.model.E.lvlSet
      (p1OrC hA δ h0 hmono hr hrR d q).U 1) (v : (p1SmX hA δ h0 hmono) 0) :
    v ∈ rangeS (scDeriv (p1OrC hA δ h0 hmono hr hrR d q).U
      (StrongRetr.r (p1OrC hA δ h0 hmono hr hrR d q).R) z) := by
  have hdom := (p1OrC hA δ h0 hmono hr hrR d q).relOpen.isScDomain
  have hDr : scDeriv (p1OrC hA δ h0 hmono hr hrR d q).U
      (StrongRetr.r (p1OrC hA δ h0 hmono hr hrR d q).R) z =
      ContinuousLinearMap.id ℝ ((p1SmX hA δ h0 hmono) 0) :=
    scDeriv_eq_of_hasFDerivAt (p1OrC hA δ h0 hmono hr hrR d q).relOpen
      (isScSmooth_id hdom 1).isSc1 hzU (hasFDerivAt_id _)
  exact ⟨v, by rw [hDr]; rfl⟩

/-- **The linearization of the section at a solution, read in `p1OrC q`, is `S`**: at a smooth
level-`1` point `z` of the chart model with `P z = 0`. -/
theorem p1OrC_linAt (q : p1Conf3) {z : (p1OrC hA δ h0 hmono hr hrR d q).φ.model.E 1}
    (hzU : z ∈ (p1OrC hA δ h0 hmono hr hrR d q).φ.model.E.lvlSet
      (p1OrC hA δ h0 hmono hr hrR d q).U 1)
    (hs : z ∈ (p1SmX hA δ h0 hmono).smoothLvl 1) (hP : p1SmP hA δ h0 hmono 1 z = 0)
    (v : rangeS (scDeriv (p1OrC hA δ h0 hmono hr hrR d q).U
      (StrongRetr.r (p1OrC hA δ h0 hmono hr hrR d q).R) z)) :
    linAt (p1OrC hA δ h0 hmono hr hrR d q).U (p1OrC hA δ h0 hmono hr hrR d q).R
        ((p1OrC hA δ h0 hmono hr hrR d q).principal (p1OrSec hA G δ h0 hmono hr hrR d)) z v =
      p1S hA G δ h0 hmono 0 v.1 := by
  have hgs := p1OrC_isScSmooth hA G δ h0 hmono hr hrR d q
  have heq : EqOn (p1SmF hA G δ h0 hmono)
      ((p1OrC hA δ h0 hmono hr hrR d q).principal (p1OrSec hA G δ h0 hmono hr hrR d) ∘
        StrongRetr.r (p1OrC hA δ h0 hmono hr hrR d q).R)
      (p1OrC hA δ h0 hmono hr hrR d q).U := fun u hu =>
    (p1OrC_principal hA G δ h0 hmono hr hrR d q hu).symm
  have h1 : IsSc1 (p1OrC hA δ h0 hmono hr hrR d q).U
      ((p1OrC hA δ h0 hmono hr hrR d q).principal (p1OrSec hA G δ h0 hmono hr hrR d) ∘
        StrongRetr.r (p1OrC hA δ h0 hmono hr hrR d q).R) :=
    (hgs 1).isSc1.congr heq
  have key : scDeriv (p1OrC hA δ h0 hmono hr hrR d q).U
      ((p1OrC hA δ h0 hmono hr hrR d q).principal (p1OrSec hA G δ h0 hmono hr hrR d) ∘
        StrongRetr.r (p1OrC hA δ h0 hmono hr hrR d q).R) z =
      scDeriv (p1OrC hA δ h0 hmono hr hrR d q).U (p1SmF hA G δ h0 hmono) z :=
    scDeriv_eq_of_eqOn_relOpen (p1OrC hA δ h0 hmono hr hrR d q).relOpen h1 (hgs 1).isSc1 subset_rfl
      subset_rfl
      (fun u hu => (heq hu).symm) hzU
  have hD := p1SmF_derivOpAt_eq hA G δ h0 hmono (p1SmChart_isOpen_O hA δ h0 hmono hr q) hgs
    hzU hs hP
  rw [linAt_apply, key, ← derivOpAt_zero hgs hzU hs]
  exact DFunLike.congr_fun (congrArg (fun T : ScOperator (p1SmX hA δ h0 hmono)
    (s2FibSc jStd hA δ h0 hmono) => T 0) hD) v.1

/-- **`ker f'(p, 0) = ker S` in `p1OrC q`.** -/
theorem p1OrC_linKer (q : p1Conf3) {z : (p1OrC hA δ h0 hmono hr hrR d q).φ.model.E 1}
    (hzU : z ∈ (p1OrC hA δ h0 hmono hr hrR d q).φ.model.E.lvlSet
      (p1OrC hA δ h0 hmono hr hrR d q).U 1)
    (hs : z ∈ (p1SmX hA δ h0 hmono).smoothLvl 1) (hP : p1SmP hA δ h0 hmono 1 z = 0) :
    (p1OrC hA δ h0 hmono hr hrR d q).linKer (p1OrSec hA G δ h0 hmono hr hrR d) z =
      p1KerS hA G δ h0 hmono := by
  ext w
  simp only [StrongBundleChart.linKer, Submodule.mem_map, LinearMap.mem_ker]
  constructor
  · rintro ⟨v, hv, rfl⟩
    change (p1S hA G δ h0 hmono 0) v.1 = 0
    rw [← p1OrC_linAt hA G δ h0 hmono hr hrR d q hzU hs hP v]
    exact hv
  · intro hw
    refine ⟨⟨w, p1OrC_mem_T hA δ h0 hmono hr hrR d q hzU w⟩, ?_, rfl⟩
    change linAt _ _ _ z _ = 0
    rw [p1OrC_linAt hA G δ h0 hmono hr hrR d q hzU hs hP]
    exact hw

/-- **The level-`1` lifts of `(p, 0)` in `p1OrC q`** lie over the model, are smooth, and have
`P z = 0`. -/
lemma p1Mz_lift (q p : p1Conf3)
    (hpq : p1Mz hA δ h0 hmono hr p ∈ (p1SmChart hA δ h0 hmono hr q).source)
    {z : (p1SmX hA δ h0 hmono) 1}
    (hz : (p1SmX hA δ h0 hmono).toBase 1 z =
      p1SmChart hA δ h0 hmono hr q (p1Mz hA δ h0 hmono hr p)) :
    z ∈ (p1SmX hA δ h0 hmono).lvlSet (p1SmChart hA δ h0 hmono hr q).model.O 1 ∧
      z ∈ (p1SmX hA δ h0 hmono).smoothLvl 1 ∧ p1SmP hA δ h0 hmono 1 z = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · change (p1SmX hA δ h0 hmono).toBase 1 z ∈ (p1SmChart hA δ h0 hmono hr q).model.O
    rw [hz]
    exact (p1SmChart hA δ h0 hmono hr q).mapsTo_model _ hpq
  · change (p1SmX hA δ h0 hmono).toBase 1 z ∈ (p1SmX hA δ h0 hmono).smooth
    rw [hz]
    exact (MPolyfold.mem_smoothSet_iff (p1SmChart_isChart hA δ h0 hmono hr q) hpq).1
      (p1Mz_mem_smoothSet hA δ h0 hmono hr p)
  · apply (s2SecSc hA δ h0 hmono).toBase_injective 1
    refine ((p1SmP hA δ h0 hmono).toBase_comm 1 z).trans ?_
    rw [hz, map_zero]
    have h2 := p1SmChart_p1Mz_snd hA δ h0 hmono hr q p
    calc p1SmP hA δ h0 hmono 0 (p1SmChart hA δ h0 hmono hr q (p1Mz hA δ h0 hmono hr p)) =
        p1SmP hA δ h0 hmono 0
          ((p1SmChart hA δ h0 hmono hr q (p1Mz hA δ h0 hmono hr p)).1, 0) :=
          congrArg _ (Prod.ext rfl h2)
      _ = 0 := rfl

include hδ in
/-- **`f'(p, 0)` is onto** (`p1SmF_transversal`, `0 < δ₀`). -/
theorem p1Mz_isLinSurjAt (p : p1Conf3) :
    (p1OrBun hA δ h0 hmono hr hrR d).IsLinSurjAt (p1OrSec hA G δ h0 hmono hr hrR d)
      (p1Mz hA δ h0 hmono hr p) := by
  have hy := mem_p1SmChart_source hA δ h0 hmono hr (p1Mz hA δ h0 hmono hr p)
  obtain ⟨z, hz⟩ := exists_lift_of_smooth (p1OrC hA δ h0 hmono hr hrR d p) hy
    (p1Mz_mem_smoothSet hA δ h0 hmono hr p)
  obtain ⟨hzU, hs, hP⟩ := p1Mz_lift hA δ h0 hmono hr p p hy hz
  refine ⟨p1OrC hA δ h0 hmono hr hrR d p, p1OrC_isChart hA δ h0 hmono hr hrR d p, hy, z, hz,
    fun k _ => ?_⟩
  have hgs := p1OrC_isScSmooth hA G δ h0 hmono hr hrR d p
  obtain ⟨hsurj, -⟩ := p1SmF_transversal hA G δ h0 hmono hδ
    (p1SmChart_isOpen_O hA δ h0 hmono hr p) hgs hzU hs hP
  obtain ⟨v, hv⟩ := hsurj k
  refine ⟨⟨v, p1OrC_mem_T hA δ h0 hmono hr hrR d p hzU v⟩, ?_⟩
  rw [p1OrC_linAt hA G δ h0 hmono hr hrR d p hzU hs hP]
  have hD := p1SmF_derivOpAt_eq hA G δ h0 hmono (p1SmChart_isOpen_O hA δ h0 hmono hr p) hgs
    hzU hs hP
  rw [← hv, hD]

end Zero

/-! ## The orientation `p1OrEv p` as an element of `Or_{(p,0)}^f` -/

section Or0

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r)
  (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ) (hδ : 0 < δ 0) (hrS : r ≤ s2RegRad A)

local notation "ΨS" => p1SmUnif hA δ h0 hmono hr hrR d

/-- `ker S` is finite-dimensional (`p1EvKer`). -/
instance p1o2KerS_fd : FiniteDimensional ℝ (p1KerS hA G δ h0 hmono) :=
  LinearEquiv.finiteDimensional (p1EvKer hA G δ h0 hmono).symm

/-- A basis of `ker S` which is positive for `p1OrEv p`. -/
def p1KerBasis (p : p1Conf3) : Basis (Fin 6) ℝ (p1KerS hA G δ h0 hmono) :=
  (Module.finBasisOfFinrankEq ℝ _ (p1_finrank_kerS hA G δ h0 hmono)).adjustToOrientation
    (p1OrEv hA G δ h0 hmono p)

lemma p1KerBasis_orientation (p : p1Conf3) :
    (p1KerBasis hA G δ h0 hmono p).orientation = p1OrEv hA G δ h0 hmono p :=
  Basis.orientation_adjustToOrientation _ _

/-- **`p1OrEv p` as a ray of `λ(ker S)`**: the ray of the wedge of a positive basis. -/
def p1KerRay (p : p1Conf3) : Module.Ray ℝ (maxPow (p1KerS hA G δ h0 hmono)) :=
  rayOfNeZero ℝ (wedge (p1KerBasis hA G δ h0 hmono p) (p1_finrank_kerS hA G δ h0 hmono).symm)
    (wedge_basis_ne_zero' _ _)

/-- **The ray `p1KerRay p` is that of the wedge of a basis `b` of `ker S` iff `b` is positive for
`p1OrEv p`.** -/
theorem p1KerRay_eq_iff (p : p1Conf3) (b : Basis (Fin 6) ℝ (p1KerS hA G δ h0 hmono)) :
    rayOfNeZero ℝ (wedge b (p1_finrank_kerS hA G δ h0 hmono).symm) (wedge_basis_ne_zero' _ _) =
        p1KerRay hA G δ h0 hmono p ↔
      b.orientation = p1OrEv hA G δ h0 hmono p := by
  rw [p1KerRay, p1g_ray_wedge_eq_iff, p1KerBasis_orientation]

/-- **`p1OrEv p` through the complex orientation**: `[b₁ ∧ … ∧ b₆] = p1KerRay p` iff the complex
volume form of `(S²)³` at `p` is positive on `d ev (b)`. -/
theorem p1KerRay_eq_iff_cx (p : p1Conf3) (b : Basis (Fin 6) ℝ (p1KerS hA G δ h0 hmono)) :
    rayOfNeZero ℝ (wedge b (p1_finrank_kerS hA G δ h0 hmono).symm) (wedge_basis_ne_zero' _ _) =
        p1KerRay hA G δ h0 hmono p ↔
      0 < p1CxDet3 (p1Pt p) (fun j => p1EvKer hA G δ h0 hmono (b j)) := by
  rw [p1KerRay_eq_iff, p1OrEv_iff]

variable {hA G δ h0 hmono hr hrR d}

/-- The level-`1` point of `p1OrC p` over `(p, 0)`. -/
abbrev p1MzPt (p : p1Conf3) (hs : p1Mz hA δ h0 hmono hr p ∈ (ΨS).P.smoothSet) :=
  chartPtOf (p1OrC hA δ h0 hmono hr hrR d p) (p1OrC_isChart hA δ h0 hmono hr hrR d p)
    (mem_p1SmChart_source hA δ h0 hmono hr (p1Mz hA δ h0 hmono hr p)) hs

variable (hA G δ h0 hmono hr hrR d)

/-- **`ker f'(p, 0) = ker S` at the chart point of `p1OrC p` over `(p, 0)`.** -/
theorem p1MzPt_linKer (p : p1Conf3) (hs : p1Mz hA δ h0 hmono hr p ∈ (ΨS).P.smoothSet) :
    (p1OrC hA δ h0 hmono hr hrR d p).linKer (p1OrSec hA G δ h0 hmono hr hrR d)
        (p1MzPt (hrR := hrR) (d := d) p hs).z = p1KerS hA G δ h0 hmono := by
  obtain ⟨hzU, hzs, hP⟩ := p1Mz_lift hA δ h0 hmono hr p p
    (mem_p1SmChart_source hA δ h0 hmono hr (p1Mz hA δ h0 hmono hr p))
    (p1MzPt (hrR := hrR) (d := d) p hs).toBase_z
  exact p1OrC_linKer hA G δ h0 hmono hr hrR d p hzU hzs hP

/-- **The element of `Or_{(p,0)}^f` given by `p1OrEv p`**: read in the chart `p1OrC p` through
`toChartOr`, its tangent orientation (`tangentOr`, a ray of `λ(ker f'(p, 0)) = λ(ker S)`) is
`p1KerRay p`. -/
def p1OrMz (p : p1Conf3) :
    Orx (p1OrSec hA G δ h0 hmono hr hrR d)
      (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection
      (p1Mz hA δ h0 hmono hr p) (p1Mz_mem_smoothSet hA δ h0 hmono hr p) :=
  (toChartOr (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection
      (p1Mz_mem_smoothSet hA δ h0 hmono hr p) (p1OrC hA δ h0 hmono hr hrR d p)
      (p1OrC_isChart hA δ h0 hmono hr hrR d p)
      (mem_p1SmChart_source hA δ h0 hmono hr (p1Mz hA δ h0 hmono hr p))).symm
    ((tangentOrAt (p1OrSec hA G δ h0 hmono hr hrR d)
      (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection
      (p1OrC hA δ h0 hmono hr hrR d p) (p1OrC_isChart hA δ h0 hmono hr hrR d p)
      (mem_p1SmChart_source hA δ h0 hmono hr (p1Mz hA δ h0 hmono hr p))
      (p1Mz_mem_smoothSet hA δ h0 hmono hr p) (p1Mz_isZeroAt hA G δ h0 hmono hr hrR d p)
      (p1Mz_isLinSurjAt hA G δ h0 hmono hr hrR d hδ p)).symm
      (Module.Ray.map (maxPowEquiv (LinearEquiv.ofEq _ _
        (p1MzPt_linKer hA G δ h0 hmono hr hrR d p
          (p1Mz_mem_smoothSet hA δ h0 hmono hr p)).symm))
        (p1KerRay hA G δ h0 hmono p)))

/-- **The characterisation of `p1OrMz p`**: its tangent orientation in `p1OrC p` is
`p1KerRay p` (that is, `p1OrEv p`), carried along `ker f'(p, 0) = ker S`. -/
theorem p1OrMz_tangentOr (p : p1Conf3) :
    tangentOrAt (p1OrSec hA G δ h0 hmono hr hrR d)
      (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection
      (p1OrC hA δ h0 hmono hr hrR d p) (p1OrC_isChart hA δ h0 hmono hr hrR d p)
      (mem_p1SmChart_source hA δ h0 hmono hr (p1Mz hA δ h0 hmono hr p))
      (p1Mz_mem_smoothSet hA δ h0 hmono hr p) (p1Mz_isZeroAt hA G δ h0 hmono hr hrR d p)
      (p1Mz_isLinSurjAt hA G δ h0 hmono hr hrR d hδ p)
      (toChartOr (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection
        (p1Mz_mem_smoothSet hA δ h0 hmono hr p) (p1OrC hA δ h0 hmono hr hrR d p)
        (p1OrC_isChart hA δ h0 hmono hr hrR d p)
        (mem_p1SmChart_source hA δ h0 hmono hr (p1Mz hA δ h0 hmono hr p))
        (p1OrMz hA G δ h0 hmono hr hrR d hδ hrS p)) =
      Module.Ray.map (maxPowEquiv (LinearEquiv.ofEq _ _
        (p1MzPt_linKer hA G δ h0 hmono hr hrR d p
          (p1Mz_mem_smoothSet hA δ h0 hmono hr p)).symm))
        (p1KerRay hA G δ h0 hmono p) := by
  exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans (Equiv.apply_symm_apply _ _)

/-- **`p1OrMz p` is determined by `p1OrEv p`**: an element `o` of `Or_{(p,0)}^f` equals
`p1OrMz p` iff its tangent orientation in `p1OrC p` is `p1KerRay p`. -/
theorem p1OrMz_eq_iff (p : p1Conf3)
    (o : Orx (p1OrSec hA G δ h0 hmono hr hrR d)
      (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection
      (p1Mz hA δ h0 hmono hr p) (p1Mz_mem_smoothSet hA δ h0 hmono hr p)) :
    o = p1OrMz hA G δ h0 hmono hr hrR d hδ hrS p ↔
      tangentOrAt (p1OrSec hA G δ h0 hmono hr hrR d)
        (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection
        (p1OrC hA δ h0 hmono hr hrR d p) (p1OrC_isChart hA δ h0 hmono hr hrR d p)
        (mem_p1SmChart_source hA δ h0 hmono hr (p1Mz hA δ h0 hmono hr p))
        (p1Mz_mem_smoothSet hA δ h0 hmono hr p) (p1Mz_isZeroAt hA G δ h0 hmono hr hrR d p)
        (p1Mz_isLinSurjAt hA G δ h0 hmono hr hrR d hδ p)
        (toChartOr (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection
          (p1Mz_mem_smoothSet hA δ h0 hmono hr p) (p1OrC hA δ h0 hmono hr hrR d p)
          (p1OrC_isChart hA δ h0 hmono hr hrR d p)
          (mem_p1SmChart_source hA δ h0 hmono hr (p1Mz hA δ h0 hmono hr p)) o) =
        Module.Ray.map (maxPowEquiv (LinearEquiv.ofEq _ _
          (p1MzPt_linKer hA G δ h0 hmono hr hrR d p
            (p1Mz_mem_smoothSet hA δ h0 hmono hr p)).symm))
          (p1KerRay hA G δ h0 hmono p) := by
  refine ⟨fun h => by subst h; exact p1OrMz_tangentOr hA G δ h0 hmono hr hrR d hδ hrS p,
    fun h => ?_⟩
  exact (toChartOr _ _ _ _ _).injective ((tangentOrAt _ _ _ _ _ _ _ _).injective
    (h.trans (p1OrMz_tangentOr hA G δ h0 hmono hr hrR d hδ hrS p).symm))

end Or0

/-! ## The orientation `o₀` on the smooth points and the reduction of B1 -/

section Glob

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r)
  (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ) (hδ : 0 < δ 0) (hrS : r ≤ s2RegRad A)

local notation "ΨS" => p1SmUnif hA δ h0 hmono hr hrR d

/-- **`o₀`**: `p1OrMz p` (that is, `p1OrEv p`) at the points `(p, 0)`; an arbitrary element of
`Or_y^f` at the other smooth points (only the values at the points `(p, 0)` enter below). -/
noncomputable def p1OrSm0 :
    ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hA G δ h0 hmono hr hrR d)
    (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection y hy :=
  open Classical in fun y hy =>
    if h : y = p1Mz hA δ h0 hmono hr y.1 then
      cast (congrArg (fun Y : p1SmO hA δ h0 hmono r => ∀ hY : Y ∈ (ΨS).P.smoothSet,
          Orx (p1OrSec hA G δ h0 hmono hr hrR d)
            (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection Y hY)
          h.symm)
        (fun _ => p1OrMz hA G δ h0 hmono hr hrR d hδ hrS y.1) hy
    else (p1Or_twoPointed hA G δ h0 hmono hr hrR d hδ hrS y hy).choose

/-- `o₀(p, 0) = p1OrMz p`. -/
theorem p1OrSm0_mz (p : p1Conf3) (hs : p1Mz hA δ h0 hmono hr p ∈ (ΨS).P.smoothSet) :
    p1OrSm0 hA G δ h0 hmono hr hrR d hδ hrS (p1Mz hA δ h0 hmono hr p) hs =
      p1OrMz hA G δ h0 hmono hr hrR d hδ hrS p := by
  unfold p1OrSm0
  exact (dif_pos rfl).trans rfl

/-- Transport of an equality of orientations along an equality of points. -/
lemma p1o2_or_congr
    {o o' : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hA G δ h0 hmono hr hrR d)
      (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection y hy}
    {y y' : p1SmO hA δ h0 hmono r} (e : y = y') (hy : y ∈ (ΨS).P.smoothSet)
    (hy' : y' ∈ (ΨS).P.smoothSet) (h : o y hy = o' y hy) : o y' hy' = o' y' hy' := by
  subst e
  exact h

/-- **B1 on the smooth chart for `o₀ = p1OrEv`, reduced to a local statement**: there is an
orientation `o` of the section of `O_sm` (Definition 6.6.16) with `o(p, 0) = p1OrMz p` for all
`p ∈ Conf₃` iff near every point `(p₀, ξ₀)` the orientations `p1OrMz p` at the points `(p, 0)`
are the values of a continuous orientation over an open set containing `(p₀, 0)`
(`p1_sm_sectionOr_iff`, `p1g_continuous_orSec_comp_iff`). -/
theorem p1_sm_sectionOr_iff_local :
    (∃ o : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hA G δ h0 hmono hr hrR d)
        (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection y hy,
      P1SmIsSectionOr hA G δ h0 hmono hr hrR d hδ hrS o ∧
        ∀ (p : p1Conf3) (hs : p1Mz hA δ h0 hmono hr p ∈ (ΨS).P.smoothSet),
          o (p1Mz hA δ h0 hmono hr p) hs = p1OrMz hA G δ h0 hmono hr hrR d hδ hrS p) ↔
      ∀ x₀ : (ΨS).P.SmoothLevel, ∃ (U : Set (p1SmO hA δ h0 hmono r))
        (o' : ∀ y (hy : y ∈ (ΨS).P.smoothSet), Orx (p1OrSec hA G δ h0 hmono hr hrR d)
          (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection y hy),
        IsContOrOn (p1OrL hA G δ h0 hmono hr hrR d hδ hrS) U o' ∧
          (ΨS).P.smoothVal (p1SmHtpy hA δ h0 hmono hr (0, x₀)) ∈ U ∧
          ∀ᶠ x in 𝓝 x₀,
            p1OrSm0 hA G δ h0 hmono hr hrR d hδ hrS
                ((ΨS).P.smoothVal (p1SmHtpy hA δ h0 hmono hr (0, x))) ((ΨS).P.smoothVal_mem _) =
              o' ((ΨS).P.smoothVal (p1SmHtpy hA δ h0 hmono hr (0, x)))
                ((ΨS).P.smoothVal_mem _) := by
  have hg : Continuous fun x : (ΨS).P.SmoothLevel => p1SmHtpy hA δ h0 hmono hr (0, x) :=
    (p1SmHtpy hA δ h0 hmono hr).continuous.comp (continuous_const.prodMk continuous_id)
  refine Iff.trans ?_ ((p1_sm_sectionOr_iff hA G δ h0 hmono hr hrR d hδ hrS
    (p1OrSm0 hA G δ h0 hmono hr hrR d hδ hrS)).trans
      (p1g_continuous_orSec_comp_iff (p1OrL hA G δ h0 hmono hr hrR d hδ hrS) hg _))
  refine exists_congr fun o => and_congr_right fun _ => ⟨fun h x => ?_, fun h p hs => ?_⟩
  · have e := p1SmHtpy_zero hA δ h0 hmono hr x
    refine p1o2_or_congr hA G δ h0 hmono hr hrR d hδ hrS e.symm (p1Mz_mem_smoothSet hA δ h0
      hmono hr _) _ ?_
    exact (h _ _).trans (p1OrSm0_mz hA G δ h0 hmono hr hrR d hδ hrS _ _).symm
  · set x : (ΨS).P.SmoothLevel := (ΨS).P.smoothMk (p1Mz hA δ h0 hmono hr p) hs
    have e : (ΨS).P.smoothVal (p1SmHtpy hA δ h0 hmono hr (0, x)) = p1Mz hA δ h0 hmono hr p :=
      p1SmHtpy_zero hA δ h0 hmono hr x
    have h' := p1o2_or_congr hA G δ h0 hmono hr hrR d hδ hrS e _ hs (h x)
    exact h'.trans (p1OrSm0_mz hA G δ h0 hmono hr hrR d hδ hrS _ _)

end Glob

end GWMemoir
