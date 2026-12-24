import SFT.Filler.LinearAverage
import SFT.Orbit.CoretractionDescent

/-!
# The coretraction with the linear phase condition, in coordinates

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorem 3.53 and Lemmas 3.54, 3.55, in the coordinates `((r, p), h)` of
`SFT.Orbit.CoretractionFormula`, on the open set `coreSmall` where the middle curve is small (`PhaseRadius`).

* **`linMap`**: `((r, p), h) ↦ ((r, p'), h')`, with `d` the solution `linPhase` of the linear phase condition, `p'`, `h'` as in `SFT.Filler.LinearAverage`.
* **`isScSmooth_linMap`**: it is sc-smooth, `r = 0` included; `linMap_of_zero`: it is the identity at `r = 0`.
* `gluedMap_linMap`: it does not change the glued map; **`linMap_congr_glued`**: it depends only on the glued map.
* **`linMap_eq_self_iff`**: `linMap x = x` if and only if `π_{(r, p)} h = h`; **`linMap_proj`**: this holds for `x = linMap y`.
* `linNhd`, **`isScSmooth_linMap_retraction`**: an open neighbourhood of `{r = 0}` on which `linMap` is an sc-smooth retraction.
* `linMap_rotate`: compatibility with rotations of the decorations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT.Filler

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {γ : C(S1, RN N)} (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (B : PhaseNorm γ) {k : ℤ} (hk : k ≠ 0) (T : ℝ)

variable (k) in
/-- The phase of `((r, p), h)`. -/
def linD (x : (coreSc N δ h0 hmono) 0) : ℝ :=
  linPhase hγ B k (x.1 : ℝ × Par4).2.2.2.1 (avgCurve δ h0 hmono (coreGl T x.1) x.2)

/-- **The coretraction in coordinates.** -/
def linMap (x : (coreSc N δ h0 hmono) 0) : (coreSc N δ h0 hmono) 0 :=
  ((x.1.1, linPar δ h0 hmono (coreGl T x.1) (x.1 : ℝ × Par4).2 (linD hγ B k T x) x.2), linVal hβ hγ B hk T x.1 (linD hγ B k T x) x.2)

variable {B} {T} {ε : ℝ} (hε : PhaseRadius hγ B k ε)

include hε in
/-- The data of `SFT.Filler.LinearAverage` on `coreSmall`, `r > 0`. -/
theorem linSol {r : ℝ} (hr : 0 < r) {p : Par4} {h : (orbitSc N δ h0 hmono) 0} (hx : ((r, p), h) ∈ coreSmall N δ h0 hmono T ε) :
    LinSol hγ B k T r p (coreGl T (r, p)) (linD hγ B k T ((r, p), h)) h := by
  obtain ⟨h1, h2⟩ := linPhase_spec hε (μ := p.2.2.1) (e := avgCurve δ h0 hmono (coreGl T (r, p)) h) hx.2
  exact ⟨hr, hx.1, rfl, h1.trans (half_lt_self B.η_pos), h2⟩

/-! ## 1. The values at `r = 0` -/

include hε in
lemma linD_of_zero (p : Par4) (h : (orbitSc N δ h0 hmono) 0) : linD hγ B k T ((0, p), h) = 0 := by
  change linPhase hγ B k p.2.2.1 (avgCurve δ h0 hmono (coreGl T (0, p)) h) = 0
  rw [coreGl_zero, avgCurve_zero, linPhase_zero hε]

include hε in
/-- **The map is the identity at `r = 0`.** -/
theorem linMap_of_zero (p : Par4) (h : (orbitSc N δ h0 hmono) 0) : linMap hβ hγ B hk T ((0, p), h) = ((0, p), h) := by
  refine Prod.ext (Prod.ext rfl ?_) (linVal_of_zero hβ hγ B hk p _ h)
  change linPar δ h0 hmono (coreGl T (0, p)) p (linD hγ B k T ((0, p), h)) h = p
  rw [linD_of_zero hγ hε, coreGl_zero]
  exact linPar_zero (avgShift_zero _)

/-! ## 2. Sc-smoothness -/

include hε in
/-- The phase is sc-smooth. -/
theorem isScSmooth_linD : IsScSmooth (E := coreSc N δ h0 hmono) (F := ScBanach.const ℝ) (coreSmall N δ h0 hmono T ε)
    (linD hγ B k T) := by
  have hO := isOpen_coreSmall (N := N) (h0 := h0) (hmono := hmono) T ε
  have hU : IsScDomain (coreSc N δ h0 hmono) (coreSmall N δ h0 hmono T ε) := Orbit.isScDomain_of_isOpen hO
  obtain ⟨h1, h2, h3⟩ := isScSmooth_coreProj (N := N) (h0 := h0) (hmono := hmono) T
  have hid := (ScOperator.id (coreSc N δ h0 hmono)).isScSmooth hU
  have r1 := IsScSmooth.comp hU (isScDomain_coreDom T) h1 hid fun _ hx => hx.1
  have r2 := IsScSmooth.comp hU (isScDomain_coreDom T) h2 hid fun _ hx => hx.1
  have r3 := IsScSmooth.comp hU (isScDomain_coreDom T) h3 hid fun _ hx => hx.1
  have hm := isScSmooth_par_comp hU r2 (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have hx := isScSmooth_family_comp hU Metric.isOpen_ball
    (fun n => isScFam_midLoop (ℓ := 3) (δ := δ) (h0 := h0) (hmono := hmono) (hℓ := by norm_num) (Option (Fin N)) n) r1
    (isScSmooth_op_comp hU r3 (unswapSc N δ h0 hmono)) fun x hx =>
      mem_ball_zero_iff.2 (lt_trans (show ‖coreGl T x.1‖ < 1 / 4 from hx.1.2) (by norm_num))
  exact isScSmooth_linPhase hε hO (tgtMap N) hm hx fun x hx => hx.2

include hε in
/-- **The map is sc-smooth**, `r = 0` included. -/
theorem isScSmooth_linMap (hδ : 0 < δ 0) : IsScSmooth (E := coreSc N δ h0 hmono) (F := coreSc N δ h0 hmono)
    (coreSmall N δ h0 hmono T ε) (linMap hβ hγ B hk T) := by
  have hO := isOpen_coreSmall (N := N) (h0 := h0) (hmono := hmono) T ε
  have hU : IsScDomain (coreSc N δ h0 hmono) (coreSmall N δ h0 hmono T ε) := Orbit.isScDomain_of_isOpen hO
  obtain ⟨h1, h2, h3⟩ := isScSmooth_coreProj (N := N) (h0 := h0) (hmono := hmono) T
  have hid := (ScOperator.id (coreSc N δ h0 hmono)).isScSmooth hU
  have r1 := IsScSmooth.comp hU (isScDomain_coreDom T) h1 hid fun _ hx => hx.1
  have r3 := IsScSmooth.comp hU (isScDomain_coreDom T) h3 hid fun _ hx => hx.1
  have hfst : IsScSmooth (E := coreSc N δ h0 hmono) (F := ScBanach.const (ℝ × Par4)) (coreSmall N δ h0 hmono T ε) fun x => x.1 :=
    (fstSc _ _).isScSmooth hU
  have hd := isScSmooth_linD (N := N) (h0 := h0) (hmono := hmono) (T := T) hγ hε
  have hs := isScSmooth_avgShift hU r1 (fun x hx => hx.1.2) r3
  have g1 : IsScSmooth (E := (ScBanach.const (ℝ × Par4)).prod (ScBanach.const ℝ)) (F := ScBanach.const PPar) univ
      fun q => ((q.1 : ℝ × Par4), (q.2 : ℝ)) :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) (contDiff_id : ContDiff ℝ ∞ fun q : (ℝ × Par4) × ℝ => q).contDiffOn
  have hq := IsScSmooth.comp hU (isScDomain_univ _) g1 (hfst.scPair hU hd) fun _ _ => mem_univ _
  have hv := isScSmooth_family_comp hU (shiftNeck hγ B T hk).isOpen_D
    (fun n => isScFam_linOp (h0 := h0) (hmono := hmono) hβ hγ B hk (T := T) hδ n) hq r3 fun x hx => by
      refine ⟨hx.1, ?_⟩
      exact ((linPhase_spec hε (μ := (x.1 : ℝ × Par4).2.2.2.1) (e := avgCurve δ h0 hmono (coreGl T x.1) x.2) hx.2).1).trans
        (half_lt_self B.η_pos)
  have g2 : IsScSmooth (E := ((ScBanach.const (ℝ × Par4)).prod (ScBanach.const ℝ)).prod (ScBanach.const ℝ))
      (F := ScBanach.const (ℝ × Par4)) univ fun q => ((q.1.1 : ℝ × Par4).1,
        ((q.1.1 : ℝ × Par4).2.1 + (q.2 : ℝ), (q.1.1 : ℝ × Par4).2.2.1 + (q.2 : ℝ), (q.1.1 : ℝ × Par4).2.2.2.1 + (q.1.2 : ℝ),
          (q.1.1 : ℝ × Par4).2.2.2.2)) :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) (by fun_prop : ContDiff ℝ ∞ fun q : ((ℝ × Par4) × ℝ) × ℝ =>
      ((q.1.1.1, (q.1.1.2.1 + q.2, q.1.1.2.2.1 + q.2, q.1.1.2.2.2.1 + q.1.2, q.1.1.2.2.2.2)) : ℝ × Par4)).contDiffOn
  exact (IsScSmooth.comp hU (isScDomain_univ _) g2 ((hfst.scPair hU hd).scPair hU hs) fun _ _ => mem_univ _).scPair hU hv

/-! ## 3. The gluing parameter and the glued map -/

theorem coreGl_linMap (x : (coreSc N δ h0 hmono) 0) : coreGl T (linMap hβ hγ B hk T x).1 = coreGl T x.1 :=
  coreGl_linPar _ _ _ _ _

theorem linMap_mem_coreDom {x : (coreSc N δ h0 hmono) 0} (hx : x ∈ coreDom N δ h0 hmono T) :
    linMap hβ hγ B hk T x ∈ coreDom N δ h0 hmono T := linPar_mem (r := x.1.1) hx _ _ _

include hε in
/-- **The glued map does not change** (Notes II, Lemma 3.54, for the linear condition). -/
theorem gluedMap_linMap (hT : 0 < T) {r : ℝ} (hr : 0 < r) {p : Par4} {h : (orbitSc N δ h0 hmono) 0}
    (hx : ((r, p), h) ∈ coreSmall N δ h0 hmono T ε) (z : HalfP) (hz : z.1.1 ≤ glLength (coreGl T (r, p))) :
    gluedMap β T (expProfile r) γ k (coreGl T (r, p)) (linMap hβ hγ B hk T ((r, p), h)).1.2
      (linMap hβ hγ B hk T ((r, p), h)).2 z hz = gluedMap β T (expProfile r) γ k (coreGl T (r, p)) p h z hz :=
  gluedMap_linVal hβ hk hT (linSol hγ hε hr hx) z hz

include hε in
/-- **Two elements with the same `r`, `a` and glued map have the same image**, up to integers in the representatives of the angles. -/
theorem linMap_congr_glued (hT : 0 < T) {r : ℝ} (hr : 0 < r) {p p' : Par4} {h h' : (orbitSc N δ h0 hmono) 0}
    (hx : ((r, p), h) ∈ coreSmall N δ h0 hmono T ε) (hx' : ((r, p'), h') ∈ coreSmall N δ h0 hmono T ε)
    (e : coreGl T (r, p') = coreGl T (r, p)) (hg : ∀ (z : HalfP) (hz : z.1.1 ≤ glLength (coreGl T (r, p))),
      gluedMap β T (expProfile r) γ k (coreGl T (r, p)) p h z hz = gluedMap β T (expProfile r) γ k (coreGl T (r, p)) p' h' z hz) :
    RotPar k 0 0 (linMap hβ hγ B hk T ((r, p), h)).1.2 (linMap hβ hγ B hk T ((r, p'), h')).1.2 ∧
      (linMap hβ hγ B hk T ((r, p'), h')).2 = (linMap hβ hγ B hk T ((r, p), h)).2 := by
  have L := linSol hγ hε hr hx
  have L' := linSol hγ hε hr hx'
  have key : ∀ a : ℂ, coreGl T (r, p') = a → coreGl T (r, p) = a →
      (∀ (z : HalfP) (hz : z.1.1 ≤ glLength a), gluedMap β T (expProfile r) γ k a p h z hz =
        gluedMap β T (expProfile r) γ k a p' h' z hz) →
      RotPar k 0 0 (linPar δ h0 hmono a p (linD hγ B k T ((r, p), h)) h) (linPar δ h0 hmono a p' (linD hγ B k T ((r, p'), h')) h') ∧
        linVal hβ hγ B hk T (r, p') (linD hγ B k T ((r, p'), h')) h' = linVal hβ hγ B hk T (r, p) (linD hγ B k T ((r, p), h)) h := by
    intro a e1 e2 hg
    rw [e2] at L
    rw [e1] at L'
    have hg' : ∀ (z : HalfP) (hz : z.1.1 ≤ glLength a), stdP T γ k p z + glueVal β a h z hz = stdP T γ k p' z + glueVal β a h' z hz :=
      fun z hz => by
        have := hg z hz
        rwa [gluedMap_eq hβ k (L.adapted hT), gluedMap_eq hβ k (L'.adapted hT)] at this
    refine linVal_congr hβ hk hT L L' hg' ?_
    have n1 : ‖avgCurve δ h0 hmono (coreGl T (r, p)) h‖ < ε / 2 := hx.2
    have n2 : ‖avgCurve δ h0 hmono (coreGl T (r, p')) h'‖ < ε / 2 := hx'.2
    have hc := (curve_of_glued hβ (L.ne hT) L.small hg').2
    have := linPhase_congr hε hk n1 n2 (by rw [e1, e2]; exact hc)
    exact this
  have h1 := key _ e rfl hg
  refine ⟨?_, h1.2⟩
  have h2 := h1.1
  change RotPar k 0 0 (linPar δ h0 hmono (coreGl T (r, p)) p (linD hγ B k T ((r, p), h)) h)
    (linPar δ h0 hmono (coreGl T (r, p')) p' (linD hγ B k T ((r, p'), h')) h')
  have h3 : linPar δ h0 hmono (coreGl T (r, p')) p' (linD hγ B k T ((r, p'), h')) h' =
      linPar δ h0 hmono (coreGl T (r, p)) p' (linD hγ B k T ((r, p'), h')) h' := by rw [e]
  rw [h3]; exact h2

/-! ## 4. The image is the splicing core -/

variable (B T) in
/-- **The splicing projection** `π_{(r, p)} h`, with the asymptotic constants `(1, 0)` and `(0, γ₀'(k · + m))`. -/
def linProj (v : ℝ × Par4) (h : (orbitSc N δ h0 hmono) 0) : (orbitSc N δ h0 hmono) 0 := linVal hβ hγ B hk T v 0 h

include hε in
/-- **The image lies in the splicing core**: `π_{(r, p')} h' = h'` for `((r, p'), h') = linMap x`. -/
theorem linMap_proj (hT : 0 < T) {x : (coreSc N δ h0 hmono) 0} (hr : 0 ≤ (x.1 : ℝ × Par4).1) (hx : x ∈ coreSmall N δ h0 hmono T ε) :
    linProj hβ hγ B hk T (linMap hβ hγ B hk T x).1 (linMap hβ hγ B hk T x).2 = (linMap hβ hγ B hk T x).2 := by
  obtain ⟨⟨r, p⟩, h⟩ := x
  rcases hr.eq_or_lt with h1 | h1
  · obtain rfl : (0 : ℝ) = r := h1
    rw [linMap_of_zero hβ hγ hk hε]
    exact linVal_of_zero hβ hγ B hk p 0 h
  · exact linVal_proj hβ hk hT (linSol hγ hε h1 hx)

include hε in
/-- **The fixed points are the splicing core**: on `coreSmall`, `r ≥ 0`, `linMap ((r, p), h) = ((r, p), h)` if and only if `π_{(r, p)} h = h`. -/
theorem linMap_eq_self_iff (hT : 0 < T) {x : (coreSc N δ h0 hmono) 0} (hr : 0 ≤ (x.1 : ℝ × Par4).1)
    (hx : x ∈ coreSmall N δ h0 hmono T ε) : linMap hβ hγ B hk T x = x ↔ linProj hβ hγ B hk T x.1 x.2 = x.2 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := linMap_proj hβ hγ hk hε hT hr hx
    rwa [h] at this
  · obtain ⟨⟨r, p⟩, w⟩ := x
    rcases hr.eq_or_lt with h1 | h1
    · obtain rfl : (0 : ℝ) = r := h1
      exact linMap_of_zero hβ hγ hk hε p w
    · obtain ⟨h2, L⟩ := linSol_of_proj hβ hk hT h1 hx.1 rfl h
      have h3 : linD hγ B k T ((r, p), w) = 0 := linPhase_unique hε hx.2 L.lt L.eq
      refine Prod.ext (Prod.ext rfl ?_) ?_
      · change linPar δ h0 hmono (coreGl T (r, p)) p (linD hγ B k T ((r, p), w)) w = p
        rw [h3]; exact linPar_zero h2
      · change linVal hβ hγ B hk T (r, p) (linD hγ B k T ((r, p), w)) w = w
        rw [h3]; exact h

/-! ## 5. The retraction near `r = 0` -/

variable (N δ h0 hmono B T ε) in
/-- **The neighbourhood of `{r = 0}` on which the map is a retraction**: `x` and `linMap x` satisfy the smallness condition. -/
def linNhd : Set ((coreSc N δ h0 hmono) 0) :=
  {x | x ∈ coreSmall N δ h0 hmono T ε ∧ linMap hβ hγ B hk T x ∈ coreSmall N δ h0 hmono T ε}

include hε in
theorem linMap_idem (hT : 0 < T) {x : (coreSc N δ h0 hmono) 0} (hr : 0 ≤ (x.1 : ℝ × Par4).1)
    (hx : x ∈ linNhd N δ h0 hmono hβ hγ B hk T ε) : linMap hβ hγ B hk T (linMap hβ hγ B hk T x) = linMap hβ hγ B hk T x :=
  (linMap_eq_self_iff hβ hγ hk hε hT (x := linMap hβ hγ B hk T x) hr hx.2).2 (linMap_proj hβ hγ hk hε hT hr hx.1)

include hε in
theorem isOpen_linNhd (hδ : 0 < δ 0) : IsOpen (linNhd N δ h0 hmono hβ hγ B hk T ε) :=
  ((isScSmooth_linMap hβ hγ hk hε hδ).isSc1.isSc0.continuousOn_base).isOpen_inter_preimage
    (isOpen_coreSmall T ε) (isOpen_coreSmall T ε)

include hε in
theorem zero_mem_coreSmall' (hT : 0 < T) (p : Par4) (h : (orbitSc N δ h0 hmono) 0) :
    ((0, p), h) ∈ coreSmall N δ h0 hmono T ε := by
  refine ⟨zero_mem_coreDom hT p h, ?_⟩
  change ‖avgCurve δ h0 hmono (coreGl T (0, p)) h‖ < ε / 2
  rw [coreGl_zero, avgCurve_zero, norm_zero]
  exact half_pos hε.pos

include hε in
theorem zero_mem_linNhd (hT : 0 < T) (p : Par4) (h : (orbitSc N δ h0 hmono) 0) :
    ((0, p), h) ∈ linNhd N δ h0 hmono hβ hγ B hk T ε := by
  refine ⟨zero_mem_coreSmall' hγ hε hT p h, ?_⟩
  rw [linMap_of_zero hβ hγ hk hε]; exact zero_mem_coreSmall' hγ hε hT p h

include hε in
/-- **The map is an sc-smooth retraction** of the open neighbourhood `linNhd` of `{r = 0}`, on `r ≥ 0`, and its image is the splicing core. -/
theorem isScSmooth_linMap_retraction (hδ : 0 < δ 0) (hT : 0 < T) :
    IsScSmooth (E := coreSc N δ h0 hmono) (F := coreSc N δ h0 hmono) (linNhd N δ h0 hmono hβ hγ B hk T ε) (linMap hβ hγ B hk T) ∧
    ∀ x ∈ linNhd N δ h0 hmono hβ hγ B hk T ε, 0 ≤ (x.1 : ℝ × Par4).1 →
      linMap hβ hγ B hk T x ∈ linNhd N δ h0 hmono hβ hγ B hk T ε ∧
      linMap hβ hγ B hk T (linMap hβ hγ B hk T x) = linMap hβ hγ B hk T x ∧
      (linMap hβ hγ B hk T x = x ↔ linProj hβ hγ B hk T x.1 x.2 = x.2) := by
  have hO : IsScDomain (coreSc N δ h0 hmono) (linNhd N δ h0 hmono hβ hγ B hk T ε) :=
    Orbit.isScDomain_of_isOpen (isOpen_linNhd hβ hγ hk hε hδ)
  refine ⟨IsScSmooth.comp hO (Orbit.isScDomain_of_isOpen (isOpen_coreSmall T ε)) (isScSmooth_linMap hβ hγ hk hε hδ)
    ((ScOperator.id _).isScSmooth hO) fun _ hx => hx.1, fun x hx hr => ?_⟩
  have e := linMap_idem hβ hγ hk hε hT hr hx
  exact ⟨⟨hx.2, by rw [e]; exact hx.2⟩, e, linMap_eq_self_iff hβ hγ hk hε hT hr hx.1⟩

/-! ## 6. Rotations -/

include hε in
/-- **Independence of the choices** of the decorations and of the real representatives of the angles; `r ≥ 0`. -/
theorem linMap_rotate (hT : 0 < T) {r : ℝ} (hr : 0 ≤ r) {θ θ' : S1} {p p' : Par4} (hp : RotPar k θ θ' p p')
    {h : (orbitSc N δ h0 hmono) 0} (hx : ((r, p), h) ∈ coreSmall N δ h0 hmono T ε) :
    RotPar k θ θ' (linMap hβ hγ B hk T ((r, p), h)).1.2
      (linMap hβ hγ B hk T ((r, p'), rotSc N δ h0 hmono θ (-θ') 0 h)).1.2 ∧
    (linMap hβ hγ B hk T ((r, p'), rotSc N δ h0 hmono θ (-θ') 0 h)).2 =
      rotSc N δ h0 hmono θ (-θ') 0 (linMap hβ hγ B hk T ((r, p), h)).2 := by
  rcases hr.eq_or_lt with h1 | h1
  · obtain rfl : (0 : ℝ) = r := h1
    rw [linMap_of_zero hβ hγ hk hε, linMap_of_zero hβ hγ hk hε]
    exact ⟨hp, rfl⟩
  · have L := linSol hγ hε h1 hx
    obtain ⟨L', -, -⟩ := L.rotate hβ hT hp
    have hx' := coreSmall_rotate hβ k hT hr hp hx
    have hd : linD hγ B k T ((r, p'), rotSc N δ h0 hmono θ (-θ') 0 h) = linD hγ B k T ((r, p), h) :=
      linPhase_unique hε hx'.2 L'.lt L'.eq
    have h2 := linVal_rotate hβ hk hT L hp
    rw [← hd] at h2
    refine ⟨?_, h2.2.trans (by rw [hd]; rfl)⟩
    have h3 := h2.1
    rw [hd] at h3
    change RotPar k θ θ' (linPar δ h0 hmono (coreGl T (r, p)) p (linD hγ B k T ((r, p), h)) h)
      (linPar δ h0 hmono (coreGl T (r, p')) p' (linD hγ B k T ((r, p'), rotSc N δ h0 hmono θ (-θ') 0 h)) _)
    rw [hd]; exact h3

end SFT.Filler
