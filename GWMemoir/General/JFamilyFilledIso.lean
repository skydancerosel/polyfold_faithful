import GWMemoir.General.JFamilyFilledForms
import GWMemoir.General.LiftedFormReadings
import GWMemoir.General.FilledCRSection

/-!
# The isomorphisms between the bundles for two almost complex structures are sc-smooth

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (Proposition 3.39), §4.3 (Propositions 4.20 and 4.21),
and Theorem 1.12 with the paragraph after Remark 1.13.

Let `B` be a smooth field of isomorphisms from `J'` to `J` and `ξ ↦ ξ'` the map of forms with

  `⊕̂_a(ξ') = Γ_J⁻¹ ∘ B ∘ Γ_{J'} ∘ ⊕̂_a(ξ)`,  `⊖̂_a(ξ') = B(u(x)) ∘ ⊖̂_a(ξ)`,

depending on `p = (a, v, η)`.  It is sc-smooth in `(p, ξ)` for the levels `(n, n)` and `(n, n + 1)`, through `a = 0`.

## Main definitions and results

* `HolAtlas.IsoRange`, `HolAtlas.IsoAdmissible`: the conditions on `(a, η)`, and on the ranges of the pairs (point, vector);
* **`HolAtlas.isScForms_isoForm`**: the blocks of `ξ'` are sc-smooth if those of `ξ` are;
* **`GoodData.fillChange`**: the bounded operators `Θ(p) : ξ ↦ ξ'` for the good data `D` and `p` in the domain of the filled
  section; `GoodData.formOf_fillChange`; **`GoodData.p1BvFib_fillChange`**: they are sc-smooth on the levels `(n, n)`, `(n, n + 1)`;
* `GoodData.hatTotalGlue_fillChange`, `GoodData.hatAntiGlue_fillChange`: the two equations;
  `GoodData.projForm_fillChange`: `Θ(p)` carries the fibre of `K̂` for `J'` to the fibre for `J`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff βa F3 glLength glTwist δup δup_zero δup_mono)

noncomputable section

namespace GWMemoir.General

open HolAtlas (rd rdInv)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {J' J : AlmostComplexStructure E Q}

namespace HolAtlas

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} (A : HolAtlas (E := E) X u) (B : ComplexIso J' J)
  (L : LocalAddition E Q)

/-! ## 1. The conditions -/

/-- **The ranges of the pairs (point, vector) at the nodal points**, in the domain of `Γ_J⁻¹ ∘ B ∘ Γ_{J'}`. -/
structure IsoRange (K : nodalPts X → Set (E × E)) : Prop where
  convex : ∀ x, Convex ℝ (K x)
  compact : ∀ x, IsCompact (K x)
  pair : ∀ x, K (partner x) = K x
  sub : ∀ x, K x ⊆ B.readDom L (A.neckQ x)

/-- **The conditions on `(a, η)`.** -/
structure IsoAdmissible (K : nodalPts X → Set (E × E)) (σ : ℝ) (a : X.nodes → ℂ) (η : Section E X) : Prop where
  small : SmallFor σ a
  units : ∀ z, vecAt u η z ∈ B.units L
  neck : ∀ x, ∀ p : ℝ × ℝ, 0 ≤ p.1 → A.neckPair η x p ∈ K x

variable {A B L} {K : nodalPts X → Set (E × E)} {σ : ℝ} {β : ℝ → ℝ} {a : X.nodes → ℂ} {η : Section E X}

lemma IsoAdmissible.glue_mem (hK : A.IsoRange B L K) (hβ : IsCutoff β) (h : A.IsoAdmissible B L K σ a η) (x : nodalPts X)
    {p : ℝ × ℝ} (hp : p.1 ∈ Icc 0 (lenAt a x)) : (A.glueU β a x p, A.glueH β a η x p) ∈ K x := by
  have h1 := h.neck x p hp.1
  have h2 := h.neck (partner x) (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2) (sub_nonneg.2 hp.2)
  rw [hK.pair] at h2
  have h0 : 0 ≤ βa β (lenAt a x) p.1 := (hβ.mem _).1
  have h3 : βa β (lenAt a x) p.1 ≤ 1 := (hβ.mem _).2
  have h4 := hK.convex x h1 h2 h0 (sub_nonneg.2 h3) (by ring)
  have e : ((A.glueU β a x p, A.glueH β a η x p) : E × E) = _ :=
    (glueVal_prod (β := β) (lenAt a x) (glTwist (a (nodeOf x))) (f := A.neckU x)
      (g := A.neckU (partner x)) (f' := A.nv η x) (g' := A.nv η (partner x)) p).symm
  rw [e]; exact h4

lemma IsoAdmissible.neckDom (hK : A.IsoRange B L K) (hβ : IsCutoff β) (h : A.IsoAdmissible B L K σ a η) (x : nodalPts X)
    (_ : a (nodeOf x) ≠ 0) (p : ℝ × ℝ) (hp : p.1 ∈ Icc 0 (lenAt a x)) :
    (A.glueU β a x p, A.glueH β a η x p) ∈ B.readDom L (A.neckQ x) := hK.sub x (h.glue_mem hK hβ x hp)

/-! ## 2. The value on a neck -/

/-- `⊕_a` of the pairs is the constant and the glued remainders, on the part of the neck which carries `F₃(β_a)`. -/
lemma glue_eq_glueRem (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
    (hηm : IsMatchingSection X η) (hβ : IsCutoff β) (ha : ∀ n, ‖a n‖ < 1 / 2) {x : nodalPts X} (hx : a (nodeOf x) ≠ 0)
    {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ lenAt a x / 2 + 1) : (A.glueU β a x p, A.glueH β a η x p) =
      A.neckPairConst η x + glueRem β (a (nodeOf x)) (A.neckPairRem η x) (A.neckPairRem η (partner x)) p := by
  have hR := four_lt_lenAt ha hx
  have hq : 0 ≤ lenAt a x - p.1 := by linarith
  have e : ((A.glueU β a x p, A.glueH β a η x p) : E × E) = _ :=
    (glueVal_prod (β := β) (lenAt a x) (glTwist (a (nodeOf x))) (f := A.neckU x)
      (g := A.neckU (partner x)) (f' := A.nv η x) (g' := A.nv η (partner x)) p).symm
  rw [e]
  simp only [glueRem, if_neg hx]
  change βa β (lenAt a x) p.1 • A.neckPair η x p + (1 - βa β (lenAt a x) p.1) • A.neckPair η (partner x) _ =
    _ + (β (p.1 - lenAt a x / 2) • _ + bridge β (p.1 - lenAt a x / 2) • _)
  rw [bridge_eq hβ (by linarith), neckPair_eq x hp,
    neckPair_eq (partner x) (p := (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2)) hq, neckPairConst_partner hm hηm, Neck.βa]
  change _ = _ + (_ + _ • A.neckPairRem η (partner x) (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2))
  module

open Classical in
/-- `φ(s - R/2) h_x - ψ(s - R/2) h_{x'}(R - s, ϑ - t)`, and `h_x` for `a = 0`. -/
def midPart (β : ℝ → ℝ) (a : ℂ) (f g : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  (if a = 0 then f p else saQJVH_φ β (p.1 - glLength a / 2) • f p) -
    if a = 0 then 0 else saQJVH_ψ β (p.1 - glLength a / 2) • g (glLength a - p.1, glTwist a - p.2)

/-- **The block of `ξ'` on a neck** through the operations in the gluing parameter. -/
theorem neckBlock_isoForm (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 2 * Real.pi)
    (hη : SecClass 3 d u η) (hηm : IsMatchingSection X η) (hS : A.IsSeparated) (hA : A.DisjointNecks) (hβ : IsCutoff β)
    (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) (hK : A.IsoRange B L K) (h : A.IsoAdmissible B L K σ a η)
    {ξ : Form E X} (hξ : IsForm (ComplexAlong.of J' hu) ξ) (x : nodalPts X) {Ψ : E × E → E →L[ℝ] E}
    (hΨ : EqOn Ψ (B.conjRead L (A.neckQ x)) (K x)) (p : ℝ × ℝ) :
    General.neckBlock A x (A.isoForm B L β a η hu ξ) p =
      Ψ (A.neckPairConst η x + glueRem β (a (nodeOf x)) (A.neckPairRem η x) (A.neckPairRem η (partner x)) p)
        (midPart β (a (nodeOf x)) (General.neckBlock A x ξ) (General.neckBlock A (partner x) ξ) p) +
      A.nodeRead B x (General.neckBlock A x ξ p - midPart β (a (nodeOf x)) (General.neckBlock A x ξ) (General.neckBlock A (partner x) ξ) p) := by
  have ha : ∀ n, ‖a n‖ < 1 / 2 := fun n => (h.small n).1
  rcases le_or_gt p.1 0 with hp | hp
  · have h0 : Real.smoothTransition p.1 = 0 := Real.smoothTransition.zero_of_nonpos hp
    have e : midPart β (a (nodeOf x)) (General.neckBlock A x ξ) (General.neckBlock A (partner x) ξ) p = 0 := by
      by_cases hx : a (nodeOf x) = 0
      · simp only [midPart, if_pos hx, General.neckBlock, h0, zero_smul, sub_zero]
      · have hR := four_lt_lenAt ha hx
        change 4 < glLength (a (nodeOf x)) at hR
        have h1 : saQJVH_ψ β (p.1 - glLength (a (nodeOf x)) / 2) = 0 :=
          saQJVH_ψ_zero hβ (by rw [abs_of_neg (by linarith)]; linarith)
        simp only [midPart, if_neg hx, General.neckBlock, h0, h1, zero_smul, smul_zero, sub_zero]
    rw [e]; simp only [General.neckBlock, h0, zero_smul, map_zero, sub_zero, add_zero]
  by_cases hx : a (nodeOf x) = 0
  · have hc : A.neckPt x p ∈ A.glueCore a := fun x' hx' hz => hx' (by
      rw [← hA.eq_of_mem ((neckPt_mem_deep hp.le).2 hp.le) (openDisc_subset _ hz)]; exact hx)
    simp only [midPart, glueRem, if_pos hx, sub_zero, add_zero, sub_self, map_zero]
    rw [← neckPair_eq x hp.le, hΨ (h.neck x p hp.le), General.neckBlock,
      formVal_conj (B := B) (L := L) (η := η) (ξ := ξ) hp.le (isoForm_core hu ξ hc), General.neckBlock, map_smul]
    rfl
  · have hR := four_lt_lenAt ha hx
    set R := lenAt a x with hRdef
    set ϑ := glTwist (a (nodeOf x)) with hϑ
    obtain ⟨m1, m2, m3, m4⟩ := mult_identities (β := β) (p.1 - R / 2)
    set b := β (p.1 - R / 2) with hb
    have hba : βa β R p.1 = b := rfl
    -- the part with the cut-offs
    have hmid : midPart β (a (nodeOf x)) (General.neckBlock A x ξ) (General.neckBlock A (partner x) ξ) p = Real.smoothTransition p.1 •
        (F3 b • glueVal β R ϑ (A.formVal ξ x) (fun q => -A.formVal ξ (partner x) q) p) := by
      simp only [midPart, if_neg hx, General.neckBlock]
      change saQJVH_φ β (p.1 - R / 2) • _ - saQJVH_ψ β (p.1 - R / 2) • Real.smoothTransition (R - p.1) •
        A.formVal ξ (partner x) (R - p.1, ϑ - p.2) = Real.smoothTransition p.1 • F3 b • (b • A.formVal ξ x p +
          (1 - b) • -A.formVal ξ (partner x) (R - p.1, ϑ - p.2))
      have h1 : saQJVH_ψ β (p.1 - R / 2) * Real.smoothTransition (R - p.1) =
          Real.smoothTransition p.1 * saQJVH_ψ β (p.1 - R / 2) := by
        by_cases hs : 1 ≤ |p.1 - R / 2|
        · rw [saQJVH_ψ_zero hβ hs, zero_mul, mul_zero]
        · rw [not_le, abs_lt] at hs
          rw [Real.smoothTransition.one_of_one_le (show 1 ≤ R - p.1 by linarith),
            Real.smoothTransition.one_of_one_le (show 1 ≤ p.1 by linarith)]; ring
      rw [smul_smul, smul_smul, h1, ← m1, ← m2]; module
    have hrest : General.neckBlock A x ξ p - midPart β (a (nodeOf x)) (General.neckBlock A x ξ) (General.neckBlock A (partner x) ξ) p =
        -(Real.smoothTransition p.1 • F4 b • A.hatAntiGlue β a ξ x p) := by
      rw [hmid, General.neckBlock, hatAntiGlue]
      change Real.smoothTransition p.1 • A.formVal ξ x p - Real.smoothTransition p.1 • F3 b • (b • A.formVal ξ x p +
        (1 - b) • -A.formVal ξ (partner x) (R - p.1, ϑ - p.2)) = -(Real.smoothTransition p.1 • F4 b •
          (b • (-A.formVal ξ (partner x) (R - p.1, ϑ - p.2) - 0) - (1 - b) • (A.formVal ξ x p - 0)))
      have e1 : F4 b * (1 - b) = 1 - F3 b * b := by rw [m4, m1]
      have e2 : F4 b * b = F3 b * (1 - b) := by rw [m3, m2]
      have e3 : F4 b • (b • (-A.formVal ξ (partner x) (R - p.1, ϑ - p.2) - 0) - (1 - b) • (A.formVal ξ x p - 0)) =
          -((F4 b * b) • A.formVal ξ (partner x) (R - p.1, ϑ - p.2)) - (F4 b * (1 - b)) • A.formVal ξ x p := by module
      rw [e3, e1, e2]; module
    rw [hrest, hmid, General.neckBlock, formVal_isoForm hu hd hd' hη hS hA hβ ha hm h.units (h.neckDom hK hβ) hξ hx hp.le, hba]
    simp only [map_neg, map_smul]
    rcases le_or_gt p.1 (R / 2 + 1) with h1 | h1
    · have hp2 : p.1 ∈ Icc 0 (lenAt a x) := ⟨hp.le, by linarith⟩
      have h2 := glue_eq_glueRem (A := A) (η := η) hm hηm hβ ha hx hp.le h1
      rw [← h2, hΨ (h.glue_mem hK hβ x hp2)]
      module
    · have b0 : b = 0 := Neck.βa_zero hβ h1.le
      rw [b0, Neck.F3_zero]; module

/-! ## 3. Sc-smoothness -/

section Smooth

variable {δ : ℕ → ℝ} (h : IsCentre A δ) {Y : ScBanach} {U : Set (Y 0)}
  {ε : ℕ → ℝ} {e0 : 0 ≤ ε 0} {emono : StrictMono ε} {k : ℕ}

private lemma lt_of_discCut {p : ℝ × ℝ} (hp : discCut p ≠ 0) : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8 := by
  by_contra h
  exact hp (Real.smoothTransition.zero_of_nonpos (by linarith))

private lemma chiP_one {p : ℝ × ℝ} (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8) : chiP p = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The coefficients on a disc. -/
private def discConj (B : ComplexIso J' J) (L : LocalAddition E Q) (i : A.ι) (t : ℂ × E) : E →L[ℝ] E :=
  B.conjRead L (A.discQ i) (mapAt u (A.disc i) (A.discQ i) t.1, t.2)

/-- **The blocks of `ξ'` on the discs.** -/
theorem isScCyl_isoForm_disc (hUo : IsOpen U) (hU : IsScDomain Y U) (hk2 : 2 ≤ k) (hk3 : k ≤ 3)
    {q : Y 0 → h.sections 0} (hq : IsScSmooth U q) (hqc : ContinuousOn q U)
    (hO : ∀ y ∈ U, ∀ z, vecAt u (h.sec (q y)) z ∈ B.units L) {f g : Y 0 → Form E X} (i : A.ι)
    (hf : IsScCyl ε e0 emono k U fun y => General.discBlock A i (f y))
    (hg : ∀ y ∈ U, ∀ p, discCut p ≠ 0 → g y (A.discPt i p) =
      (B.conj L (vecAt u (h.sec (q y)) (A.discPt i p))).comp (f y (A.discPt i p))) :
    IsScCyl ε e0 emono k U fun y => General.discBlock A i (g y) := by
  have hu := h.smooth
  have hκ := A.disc_hol i
  have hψ := A.discQ_mem i
  have hκu := A.disc_image i
  set KD : Set (ℝ × ℝ) := {p | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8}
  have hKD : IsCompact KD := isCompact_KP.of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun p hp => by
      simp only [KP, KD, mem_ofPred_eq] at hp ⊢; linarith
  have hoff : ∀ p ∉ KP, chiP p = 0 := fun p hp => by
    by_contra hne; exact hp (tsupport_chiP (subset_tsupport _ hne))
  have hF := isScCyl_discSec h hU hq i
  have hz : IsScCyl δ h.pos.le h.mono 3 U fun _ : Y 0 => fun p : ℝ × ℝ => chiP p • stripDisc p :=
    isScCyl_smooth h hU i (contDiff_chiP.smul contDiff_stripDisc)
      (fun p hp => by
        change chiP p • stripDisc p = 0
        rw [hoff p hp, zero_smul]) 3 (by norm_num)
  have hR : IsScCyl δ h.pos.le h.mono 3 U fun y p => (chiP p • stripDisc p, A.discSec (h.sec (q y)) i p) :=
    hz.prodMk hU hF
  let Dm : Set (ℂ × E) := {t | t.1 ∈ (A.disc i).target ∧
    (mapAt u (A.disc i) (A.discQ i) t.1, t.2) ∈ B.readDom L (A.discQ i)}
  have hpairc : ∀ t : ℂ × E, t.1 ∈ (A.disc i).target →
      ContDiffAt ℝ ∞ (fun t : ℂ × E => (mapAt u (A.disc i) (A.discQ i) t.1, t.2)) t := fun t ht =>
    (ContDiffAt.comp (g := mapAt u (A.disc i) (A.discQ i)) t (contDiffAt_mapAt hu hκ hψ hκu ht) contDiffAt_fst).prodMk
      contDiffAt_snd
  have hDm : IsOpen Dm := isOpen_iff_mem_nhds.2 fun t ht => by
    filter_upwards [continuousAt_fst.preimage_mem_nhds ((A.disc i).open_target.mem_nhds ht.1),
      (hpairc t ht.1).continuousAt.preimage_mem_nhds ((B.isOpen_readDom L hψ).mem_nhds ht.2)] with s h1 h2 using ⟨h1, h2⟩
  have hsm : ContDiffOn ℝ ∞ (discConj B L i) Dm := fun t ht =>
    (ContDiffAt.comp (g := B.conjRead L (A.discQ i)) t (B.contDiffAt_conjRead L hψ ht.2) (hpairc t ht.1)).contDiffWithinAt
  refine IsScCyl.of_locally hU fun y₀ hy₀ => ?_
  have hcont : ∀ p ∈ KD, ContinuousAt (fun x : Y 0 × (ℝ × ℝ) =>
      ((stripDisc x.2, A.discSec (h.sec (q x.1)) i x.2) : ℂ × E)) (y₀, p) := fun p hp => by
    have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 4 := by
      simp only [KD, mem_ofPred_eq] at hp; linarith
    have ht := A.mem_disc_target' (i := i) hp'
    have hy := (A.disc i).map_target ht
    have hqa : ContinuousAt q y₀ := hqc.continuousAt (hUo.mem_nhds hy₀)
    have hpt : ContinuousAt (A.discPt i) p :=
      ContinuousAt.comp (g := (A.disc i).symm) ((A.disc i).continuousAt_symm ht)
        contDiff_stripDisc.continuous.continuousAt
    have h1 : ContinuousAt (fun x : h.sections 0 × X.S => secRead u (A.discQ i) (h.sec x.1) x.2)
        (q y₀, A.discPt i p) :=
      continuousAt_readSec (h0 := h.pos.le) (hmono := h.mono) hu.continuous hψ (q y₀) (hκu _ hy)
    have h2 : ContinuousAt (fun x : Y 0 × (ℝ × ℝ) => (q x.1, A.discPt i x.2)) (y₀, p) :=
      (ContinuousAt.comp (g := q) (f := Prod.fst) (x := (y₀, p)) hqa continuousAt_fst).prodMk
        (ContinuousAt.comp (g := A.discPt i) (f := Prod.snd) (x := (y₀, p)) hpt continuousAt_snd)
    have h3 : ContinuousAt (fun x : Y 0 × (ℝ × ℝ) => A.discSec (h.sec (q x.1)) i x.2) (y₀, p) :=
      ((contDiff_chiP.continuous.comp continuous_snd).continuousAt).smul
        (ContinuousAt.comp (g := fun x : h.sections 0 × X.S =>
          secRead u (A.discQ i) (h.sec x.1) x.2)
          (f := fun x : Y 0 × (ℝ × ℝ) => (q x.1, A.discPt i x.2)) h1 h2)
    exact (contDiff_stripDisc.continuous.comp continuous_snd).continuousAt.prodMk h3
  set τ : ℝ × ℝ → ℂ × E := fun p => (stripDisc p, A.discSec (h.sec (q y₀)) i p)
  have hτ : ContinuousOn τ KD := fun p hp =>
    ((hcont p hp).comp (f := fun p => (y₀, p)) (Continuous.prodMk_right y₀).continuousAt).continuousWithinAt
  have hKτ : τ '' KD ⊆ Dm := by
    rintro _ ⟨p, hp, rfl⟩
    have hp8 : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8 := hp
    have ht := A.mem_disc_target' (i := i) (p := p) (by linarith)
    refine ⟨ht, ?_⟩
    have := B.mem_readDom L hψ (hκu _ ((A.disc i).map_target ht)) (hO y₀ hy₀ (A.discPt i p))
    change (mapAt u (A.disc i) (A.discQ i) (stripDisc p), A.discSec (h.sec (q y₀)) i p) ∈ _
    rw [discSec, chiP_one hp8, one_smul]; exact this
  obtain ⟨Λ, hΛ, N, hN, hKN, -, hEq⟩ := exists_smooth_eqOn_nhds_vec hDm (hKD.image_of_continuousOn hτ) hKτ hsm
  have hnear : ∀ᶠ y in 𝓝 y₀, ∀ p ∈ KD, ((stripDisc p, A.discSec (h.sec (q y)) i p) : ℂ × E) ∈ N :=
    hKD.eventually_forall_of_forall_eventually fun p hp =>
      (hcont p hp).preimage_mem_nhds (hN.mem_nhds (hKN ⟨p, hp, rfl⟩))
  obtain ⟨O, hOs, hOo, hyO⟩ := _root_.eventually_nhds_iff.1 hnear
  refine ⟨O, hOo, hyO, ?_⟩
  have hUO : IsScDomain Y (U ∩ O) := hU.inter_isOpen hOo
  have hmo : ∀ {F : ScBanach} {r : Y 0 → F 0}, IsScSmooth U r → IsScSmooth (U ∩ O) r := fun hr =>
    IsScSmooth.of_subset hUO inter_subset_left hr
  refine (IsScCyl.substMixed hk2 hk3 hUO hΛ (c := fun _ => 0) (fun ℓ => isScSmooth_const_val hUO _)
    (hR.mono hUO inter_subset_left hmo) (hf.mono hUO inter_subset_left hmo)).congr fun y hy => funext fun p => ?_
  by_cases hp : discCut p = 0
  · simp only [General.discBlock, hp, zero_smul, map_zero]
  · have hp8 := lt_of_discCut hp
    have ht := A.mem_disc_target' (i := i) (p := p) (by linarith)
    have e1 := chiP_one hp8.le
    have hmem := hOs y hy.2 p hp8.le
    rw [zero_add, e1, one_smul, hEq hmem, General.discBlock, General.discBlock, map_smul]
    refine congrArg _ ?_
    have e2 : A.discSec (h.sec (q y)) i p = rd (A.discQ i) (u (A.discPt i p)) (h.sec (q y) (A.discPt i p)) := by
      rw [discSec, e1, one_smul]; rfl
    rw [e2]
    refine (B.conjRead_rd L hψ (hκu _ ((A.disc i).map_target ht)) _ _).trans ?_
    exact congrArg (fun T : E2 →L[ℝ] E => rd (A.discQ i) (u (A.discPt i p)) (T _)) (hg y hy.1 p hp).symm

/-- **The blocks of `ξ'` on the necks**, through `a = 0`. -/
theorem isScCyl_isoForm_neck (hU : IsScDomain Y U) (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (hβ : IsCutoff β) (hA : A.DisjointNecks)
    (hK : A.IsoRange B L K) {a : Y 0 → X.nodes → ℂ} (ha : ∀ n, IsScSmooth (F := ScBanach.const ℂ) U fun y => a y n)
    {q : Y 0 → h.sections 0} (hq : IsScSmooth U q) (hadm : ∀ y ∈ U, A.IsoAdmissible B L K σ (a y) (h.sec (q y)))
    {f : Y 0 → Form E X} (hf : ∀ y ∈ U, IsForm (ComplexAlong.of J' h.smooth) (f y))
    (hb : ∀ x, IsScCyl ε e0 emono k U fun y => General.neckBlock A x (f y)) (x : nodalPts X) :
    IsScCyl ε e0 emono k U fun y => General.neckBlock A x (A.isoForm B L β (a y) (h.sec (q y)) h.smooth (f y)) := by
  have hu := h.smooth
  have h0 := h.nonneg 0
  have h1 := h.lt 0
  have hcl : ∀ y, SecClass 3 (δ 0) u (h.sec (q y)) := fun y => h.secClass_sec _
  obtain ⟨Ψ, hΨ, N, -, hN, -, e⟩ := exists_smooth_eqOn_nhds_vec (B.isOpen_readDom L (A.neckQ_mem x)) (hK.compact x)
    (hK.sub x) (B.contDiffOn_conjRead L (A.neckQ_mem x))
  have ha' : ∀ y ∈ U, ‖a y (nodeOf x)‖ < 1 / 2 := fun y hy => ((hadm y hy).small _).1
  have hRem : IsScCyl δ h.pos.le h.mono 3 U fun y => glueRem β (a y (nodeOf x)) (A.neckPairRem (h.sec (q y)) x)
      (A.neckPairRem (h.sec (q y)) (partner x)) :=
    ((isScCyl_neckPairRem h hU hq x).low hU (ha _) ha' hβ).add hU
      ((isScCyl_neckPairRem h hU hq (partner x)).midY hU (ha _) ha' (fun y _ => neckPairRem_periodic _) (midCut_bridge hβ))
  have hMid : IsScCyl ε e0 emono k U fun y => midPart β (a y (nodeOf x)) (General.neckBlock A x (f y))
      (General.neckBlock A (partner x) (f y)) :=
    ((hb x).low hU (ha _) ha' (saQJVH_isCutoff_φ hβ)).sub hU
      ((hb (partner x)).midY hU (ha _) ha' (fun y _ s t => by simp only [General.neckBlock, A.formVal_periodic]) (midCut_ψ hβ))
  refine ((IsScCyl.substMixed hk2 hk3 hU hΨ (isScSmooth_neckPairConst h hU hq x) hRem hMid).add hU
    (((hb x).sub hU hMid).clm (A.nodeRead B x))).congr fun y hy => funext fun p => ?_
  exact (neckBlock_isoForm hu h0 h1 (hcl y) (h.isMatching_sec _) h.sep hA hβ h.matching hK (hadm y hy) (hf y hy) x
    (fun z hz => e (hN hz)) p).symm

/-- **If the blocks of `ξ` depend sc-smoothly on the parameter, so do those of `ξ'`.** -/
theorem isScForms_isoForm (hUo : IsOpen U) (hU : IsScDomain Y U) (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (hβ : IsCutoff β)
    (hA : A.DisjointNecks) {T : Set X.S} (hD : A.DeepNecks σ T) {a : Y 0 → X.nodes → ℂ}
    (ha : ∀ n, IsScSmooth (F := ScBanach.const ℂ) U fun y => a y n) {q : Y 0 → h.sections 0} (hq : IsScSmooth U q)
    (hqc : ContinuousOn q U) (hadm : ∀ y₀ ∈ U, ∃ O : Set (Y 0), IsOpen O ∧ y₀ ∈ O ∧ ∃ K, A.IsoRange B L K ∧
      ∀ y ∈ U ∩ O, A.IsoAdmissible B L K σ (a y) (h.sec (q y)))
    {f : Y 0 → Form E X} (hf : ∀ y ∈ U, IsForm (ComplexAlong.of J' h.smooth) (f y)) (hb : IsScForms A ε e0 emono k U f) :
    IsScForms A ε e0 emono k U fun y => A.isoForm B L β (a y) (h.sec (q y)) h.smooth (f y) where
  disc i := by
    refine isScCyl_isoForm_disc (B := B) (L := L) h hUo hU hk2 hk3 hq hqc (fun y hy => ?_) i (hb.disc i) fun y hy p hp => ?_
    · obtain ⟨O, -, hyO, K, -, h1⟩ := hadm y hy
      exact (h1 y ⟨hy, hyO⟩).units
    · obtain ⟨O, -, hyO, K, hK, h1⟩ := hadm y hy
      have h2 := h1 y ⟨hy, hyO⟩
      exact isoForm_disc h.smooth (h.nonneg 0) (h.lt 0) (h.secClass_sec _) h.sep hA hβ (fun n => (h2.small n).1) h.matching
        h2.units (h2.neckDom hK hβ) (hf y hy) hD h2.small i hp
  neck x := by
    refine IsScCyl.of_locally hU fun y₀ hy₀ => ?_
    obtain ⟨O, hO, hyO, K, hK, h1⟩ := hadm y₀ hy₀
    have hUO : IsScDomain Y (U ∩ O) := hU.inter_isOpen hO
    exact ⟨O, hO, hyO, isScCyl_isoForm_neck h hUO hk2 hk3 hβ hA hK
      (fun n => IsScSmooth.of_subset hUO inter_subset_left (ha n)) (IsScSmooth.of_subset hUO inter_subset_left hq) h1
      (fun y hy => hf y hy.1) (fun x => (hb.neck x).mono hUO inter_subset_left fun hr =>
        IsScSmooth.of_subset hUO inter_subset_left hr) x⟩

end Smooth

/-! ## 4. The inverse and the projections -/

section Inverse

variable {β : ℝ → ℝ} {a : X.nodes → ℂ} {η : Section E X} {σ : ℝ} {T : Set X.S} {JJ : ComplexAlong (E := E) u}

/-- **A form is determined by `⊕̂_a` and `⊖̂_a`.** -/
theorem eq_of_hatGlue (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hA : A.DisjointNecks) (hβ : IsCutoff β)
    (hD : A.DeepNecks σ T) (hs : SmallFor σ a) {ξ ξ' : Form E X} (hξ : IsForm JJ ξ) (hξ' : IsForm JJ ξ')
    (h1 : A.hatTotalGlue β a ξ = A.hatTotalGlue β a ξ')
    (h2 : ∀ x, a (nodeOf x) ≠ 0 → ∀ p, A.hatAntiGlue β a ξ x p = A.hatAntiGlue β a ξ' x p) : ξ = ξ' := by
  have h := hξ.sub hu hξ'
  have h3 := (projForm_eq_self_iff_unglue hA hβ hD hs h).1
    ((projForm_eq_self_iff_antiGlue hA hβ hD hs h).2 fun x hx p => by
      have e : ξ - ξ' = ξ + (-1 : ℝ) • ξ' := by rw [neg_one_smul, sub_eq_add_neg]
      have e' : A.hatAntiGlue β a ((-1 : ℝ) • ξ') x p = (-1 : ℝ) • A.hatAntiGlue β a ξ' x p := by
        simp only [hatAntiGlue, antiVal, formVal_smul]; module
      rw [e, hatAntiGlue_add, e', h2 x hx p]; module)
  rw [map_sub, h1, sub_self] at h3
  have h4 : A.hatUnglue JJ β a (0 : Form E X × (nodalPts X → ℝ × ℝ → E)) = 0 := by
    have := hatUnglue_smul (JJ := JJ) (β := β) (a := a) hA 0 (0 : Form E X × (nodalPts X → ℝ × ℝ → E))
    rwa [zero_smul, zero_smul] at this
  exact sub_eq_zero.1 (h3.symm.trans h4)

lemma conj_symm {t : TangentBundle 𝓘(ℝ, E) Q} (h : t ∈ B.units L) (e : E) : B.symm.conj L t (B.conj L t e) = e := by
  change Ring.inverse (L.transport J' t.proj t.2) (B.inv (L.ex t) (L.transport J t.proj t.2
    (Ring.inverse (L.transport J t.proj t.2) (B.map (L.ex t) (L.transport J' t.proj t.2 e))))) = e
  have h1 : ∀ v, L.transport J t.proj t.2 (Ring.inverse (L.transport J t.proj t.2) v) = v := fun v =>
    congrArg (fun T : E →L[ℝ] E => T v) (Ring.mul_inverse_cancel _ h.2.2)
  have h2 : ∀ v, Ring.inverse (L.transport J' t.proj t.2) (L.transport J' t.proj t.2 v) = v := fun v =>
    congrArg (fun T : E →L[ℝ] E => T v) (Ring.inverse_mul_cancel _ h.1.2)
  rw [h1, B.inv_map, h2]

lemma units_symm : B.symm.units L = B.units L := inter_comm _ _

lemma readDom_symm (ψ : OpenPartialHomeomorph Q E) : B.symm.readDom L ψ = B.readDom L ψ := by
  ext p; exact and_congr_right fun _ => by rw [units_symm]

lemma conjRead_symm {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {p : E × E}
    (hp : p ∈ B.readDom L ψ) (e : E) : B.symm.conjRead L ψ p (B.conjRead L ψ p e) = e := by
  have hs : (tvec ψ p).proj ∈ ψ.source := ψ.map_target hp.1
  change rd ψ _ (B.symm.conj L _ (rdInv ψ _ (rd ψ _ (B.conj L _ (rdInv ψ _ e))))) = e
  rw [rdInv_rd hψ hs, conj_symm hp.2, rd_rdInv hψ hs]

lemma nodeRead_symm (x : nodalPts X) (e : E) : A.nodeRead B.symm x (A.nodeRead B x e) = e := by
  have hs : u x.1 ∈ (A.neckQ x).source := A.neck_image x _ (A.neck_mem x)
  change rd (A.neckQ x) _ (B.inv _ (rdInv (A.neckQ x) _ (rd (A.neckQ x) _ (B.map _ (rdInv (A.neckQ x) _ e))))) = e
  rw [rdInv_rd (A.neckQ_mem x) hs, B.inv_map, rd_rdInv (A.neckQ_mem x) hs]

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 2 * Real.pi) (hη : SecClass 3 d u η)
  (hS : A.IsSeparated) (hA : A.DisjointNecks) (hβ : IsCutoff β)
  (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) (hO : ∀ z, vecAt u η z ∈ B.units L)
  (hN : ∀ x, a (nodeOf x) ≠ 0 → ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 (lenAt a x) →
    (A.glueU β a x p, A.glueH β a η x p) ∈ B.readDom L (A.neckQ x)) (hD : A.DeepNecks σ T) (hs : SmallFor σ a)
  {ξ : Form E X} (hξ : IsForm (ComplexAlong.of J' hu) ξ)

include hO hN in
lemma isoGlue_symm {ζ : Form E X × (nodalPts X → ℝ × ℝ → E)} (hζ : A.IsGluedForm JJ a ζ) :
    A.isoGlue B.symm L β a η (A.isoGlue B L β a η ζ) = ζ := by
  refine Prod.ext (funext fun z => ?_) (funext fun x => funext fun p => ?_)
  · by_cases hz : z ∈ A.glueCore a
    · rw [isoGlue_core _ hz, isoGlue_core _ hz]
      ext v; exact conj_symm (hO z) _
    · exact (if_neg hz).trans (hζ.core_supp z hz).symm
  · by_cases hp : a (nodeOf x) ≠ 0 ∧ p.1 ∈ Icc 0 (lenAt a x)
    · rw [isoGlue_neck _ hp.1 hp.2, isoGlue_neck _ hp.1 hp.2]
      exact conjRead_symm (A.neckQ_mem x) (hN x hp.1 p hp.2) _
    · exact (if_neg hp).trans (hζ.neck_supp x p hp).symm

include hd hd' hη hS hA hβ hm hO hN hD hs hξ in
/-- **The map for the inverse field is the inverse.** -/
theorem isoForm_symm : A.isoForm B.symm L β a η hu (A.isoForm B L β a η hu ξ) = ξ := by
  have ha : ∀ n, ‖a n‖ < 1 / 2 := fun n => (hs n).1
  have hO' : ∀ z, vecAt u η z ∈ B.symm.units L := fun z => by rw [units_symm]; exact hO z
  have hN' : ∀ x, a (nodeOf x) ≠ 0 → ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 (lenAt a x) →
      (A.glueU β a x p, A.glueH β a η x p) ∈ B.symm.readDom L (A.neckQ x) := fun x hx p hp => by
    rw [readDom_symm]; exact hN x hx p hp
  have h1 := isForm_isoForm hu hd hd' hη hS hA hβ ha hm hO hN hξ
  refine eq_of_hatGlue hu hA hβ hD hs (isForm_isoForm hu hd hd' hη hS hA hβ ha hm hO' hN' h1) hξ ?_ fun x hx p => ?_
  · rw [hatTotalGlue_isoForm hu hd hd' hη hS hA hβ ha hm hO' hN' h1, hatTotalGlue_isoForm hu hd hd' hη hS hA hβ ha hm hO hN hξ]
    exact isoGlue_symm hO hN (isGluedForm_hatTotalGlue hβ hA ha hu hS hξ)
  · rw [hatAntiGlue_isoForm hu hd hd' hη hS hA hβ ha hm hO' hN' h1 hD hs hx,
      hatAntiGlue_isoForm hu hd hd' hη hS hA hβ ha hm hO hN hξ hD hs hx, nodeRead_symm]

include hd hd' hη hS hA hβ hm hO hN hD hs hξ in
/-- **The map commutes with the projections `ρ_a`.** -/
theorem projForm_isoForm_comm : A.projForm (ComplexAlong.of J hu) β a (A.isoForm B L β a η hu ξ) =
    A.isoForm B L β a η hu (A.projForm (ComplexAlong.of J' hu) β a ξ) := by
  have ha : ∀ n, ‖a n‖ < 1 / 2 := fun n => (hs n).1
  have h1 := isForm_isoForm hu hd hd' hη hS hA hβ ha hm hO hN hξ
  have h2 : IsForm (ComplexAlong.of J' hu) (A.projForm (ComplexAlong.of J' hu) β a ξ) := by
    rw [projForm_eq_unglue hA ha hβ hD hs hξ]
    exact isForm_hatUnglue hA ha hβ (isGluedForm_hatTotalGlue hβ hA ha hu hS hξ) hu.continuous
  have h3 : A.projForm (ComplexAlong.of J' hu) β a (A.projForm (ComplexAlong.of J' hu) β a ξ) =
      A.projForm (ComplexAlong.of J' hu) β a ξ := by
    rw [projForm_eq_unglue hA ha hβ hD hs hξ]
    exact projForm_hatUnglue hA hβ (isGluedForm_hatTotalGlue hβ hA ha hu hS hξ) hD hs hu.continuous
  rw [← projForm_isoForm hu hd hd' hη hS hA hβ ha hm hO hN h2 hD hs h3]
  have h4 := isForm_isoForm hu hd hd' hη hS hA hβ ha hm hO hN h2
  rw [projForm_eq_unglue hA ha hβ hD hs h1, projForm_eq_unglue hA ha hβ hD hs h4,
    hatTotalGlue_isoForm hu hd hd' hη hS hA hβ ha hm hO hN hξ, hatTotalGlue_isoForm hu hd hd' hη hS hA hβ ha hm hO hN h2,
    hatTotalGlue_projForm hA hβ hD hs hu hS hξ]

end Inverse

end HolAtlas

/-! ## 5. The operators over the good parameters -/

namespace GoodData

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} {D : GoodData α}
  {β : ℝ → ℝ} (hβ : IsCutoff β) (hU' : D.IsShort J') (hU : D.IsShort J) (B : ComplexIso J' J)

include hU' hU in
/-- The conditions hold near every point of the domain. -/
theorem exists_isoRange {p₀ : D.ParSp 0} (hp₀ : p₀ ∈ D.fillDom) :
    ∃ O : Set (D.ParSp 0), IsOpen O ∧ p₀ ∈ O ∧ ∃ K, D.A.IsoRange B D.L K ∧
      ∀ p ∈ D.fillDom ∩ O, D.A.IsoAdmissible B D.L K D.σ p.1 (D.secOf p) := by
  obtain ⟨O', hO', hp', K', hK', h1'⟩ := exists_neckRange hU' hp₀
  obtain ⟨O, hO, hp, K, hK, h1⟩ := exists_neckRange hU hp₀
  refine ⟨O' ∩ O, hO'.inter hO, ⟨hp', hp⟩, fun x => K' x ∩ K x, ⟨fun x => (hK'.convex x).inter (hK.convex x),
    fun x => (hK'.compact x).inter (hK.compact x), fun x => by rw [hK'.pair, hK.pair], fun x z hz => ?_⟩, fun p hp => ?_⟩
  · rw [B.readDom_eq]; exact ⟨(hK'.sub x hz.1).2, (hK.sub x hz.2).2⟩
  · have a' := h1' p ⟨hp.1, hp.2.1⟩
    have a := h1 p ⟨hp.1, hp.2.2⟩
    exact ⟨a.small, fun z => ⟨a'.transport z, a.transport z⟩, fun x r hr => ⟨a'.neck x r hr, a.neck x r hr⟩⟩

include hU' hU hβ in
/-- The conditions of the formulas at a point of the domain. -/
theorem iso_conditions {p : D.ParSp 0} (hp : p ∈ D.fillDom) : HolAtlas.SmallFor D.σ p.1 ∧
    (∀ z, vecAt α.u (D.secOf p) z ∈ B.units D.L) ∧ ∀ x, p.1 (nodeOf x) ≠ 0 → ∀ r : ℝ × ℝ, r.1 ∈ Icc 0 (HolAtlas.lenAt p.1 x) →
      (D.A.glueU β p.1 x r, D.A.glueH β p.1 (D.secOf p) x r) ∈ B.readDom D.L (D.A.neckQ x) := by
  obtain ⟨O, -, hpO, K, hK, h1⟩ := exists_isoRange hU' hU B hp
  have h2 := h1 p ⟨hp, hpO⟩
  exact ⟨h2.small, h2.units, h2.neckDom hK hβ⟩

variable (β) in
/-- **The form `ξ'` over the parameter `p = (a, v, η)`.** -/
def isoFormAt (p : D.ParSp 0) (ξ : Form E α.dom) : Form E α.dom :=
  D.A.isoForm B D.L β p.1 (D.secOf p) D.centre.smooth ξ

include hβ hU' hU in
lemma isForm_isoFormAt {p : D.ParSp 0} (hp : p ∈ D.fillDom) {ξ : Form E α.dom} (hξ : IsForm (D.JJ J') ξ) :
    IsForm (D.JJ J) (D.isoFormAt β B p ξ) := by
  obtain ⟨h1, h2, h3⟩ := iso_conditions hβ hU' hU B hp
  exact HolAtlas.isForm_isoForm D.centre.smooth (D.centre.nonneg 0) (D.centre.lt 0) (D.centre.secClass_sec _) D.centre.sep
    D.isGluingData.disjointNecks hβ (fun n => (h1 n).1) D.centre.matching h2 h3 hξ

include hβ hU' hU in
/-- The blocks of `ξ'` for the elements `S ζ` of `F`, for the levels `(n, n)` and `(n, n + 1)` at once. -/
theorem isScForms_isoFormAt {Z : ScBanach} {k : ℕ} {ε : ℕ → ℝ} {e0 : 0 ≤ ε 0} {emono : StrictMono ε} (hk2 : 2 ≤ k)
    (hk3 : k ≤ 3) {f : Z 0 → Form E α.dom} (hf : ∀ ζ, IsForm (D.JJ J') (f ζ))
    (hb : IsScForms D.A ε e0 emono k (Y := D.ParSp.prod Z) (D.fillDom ×ˢ univ) fun z => f z.2) :
    IsScForms D.A ε e0 emono k (Y := D.ParSp.prod Z) (D.fillDom ×ˢ univ) fun z => D.isoFormAt β B z.1 (f z.2) := by
  have hO : IsOpen (D.fillDom ×ˢ (univ : Set (Z 0))) := D.isOpen_fillDom.prod isOpen_univ
  have hd : IsScDomain (D.ParSp.prod Z) (D.fillDom ×ˢ univ) := isScDomain_open (X := D.ParSp.prod Z) hO
  have hfst : IsScSmooth (E := D.ParSp.prod Z) (F := D.ParSp) (D.fillDom ×ˢ univ) fun z => z.1 :=
    (D.ParSp.prodFstOp Z).isScSmooth hd
  have H := fillFamily hU
  have key : ∀ {F : ScBanach} {g : D.ParSp 0 → F 0}, IsScSmooth D.fillDom g →
      IsScSmooth (E := D.ParSp.prod Z) (F := F) (D.fillDom ×ˢ univ) fun z => g z.1 := fun hg =>
    IsScSmooth.comp hd D.isScDomain_fillDom hg hfst fun z hz => hz.1
  refine HolAtlas.isScForms_isoForm (B := B) (L := D.L) (σ := D.σ) (β := β) D.centre (Y := D.ParSp.prod Z) hO hd hk2 hk3 hβ
    D.isGluingData.disjointNecks D.deep (a := fun z => z.1.1) (fun n => key (H.smooth_a n))
    (q := fun z => D.incE z.1.2.2) (key H.smooth_q)
    (H.cont_q.comp continuous_fst.continuousOn fun z hz => hz.1) (fun z₀ hz₀ => ?_) (f := fun z => f z.2)
    (fun z _ => hf z.2) hb
  obtain ⟨O, hO, hpO, K, hK, h1⟩ := exists_isoRange hU' hU B hz₀.1
  exact ⟨O ×ˢ univ, hO.prod isOpen_univ, ⟨hpO, mem_univ _⟩, K, hK, fun z hz => h1 z.1 ⟨hz.1.1, hz.2.1⟩⟩

private lemma scForms_two : IsScForms D.A δ D.centre.pos.le D.centre.mono 2 (Y := D.ParSp.prod (D.Fu J')) (D.fillDom ×ˢ univ)
    fun z => D.formOf J' z.2 := by
  have hd : IsScDomain (D.ParSp.prod (D.Fu J')) (D.fillDom ×ˢ univ) :=
    isScDomain_open (X := D.ParSp.prod (D.Fu J')) (D.isOpen_fillDom.prod isOpen_univ)
  exact isScForms_form D.centre hd (q := fun z : D.ParSp 0 × D.Fu J' 0 => z.2) ((D.ParSp.prodSndOp (D.Fu J')).isScSmooth hd)

private lemma scForms_three : IsScForms D.A (δup δ) (δup_zero δ D.centre.pos.le D.centre.mono) (δup_mono δ D.centre.mono) 3
    (Y := D.ParSp.prod (D.Fu J').shift) (D.fillDom ×ˢ univ) fun z => D.formOf J' ((D.Fu J').toBase 1 z.2) := by
  have hd : IsScDomain (D.ParSp.prod (D.Fu J').shift) (D.fillDom ×ˢ univ) :=
    isScDomain_open (X := D.ParSp.prod (D.Fu J').shift) (D.isOpen_fillDom.prod isOpen_univ)
  exact isScForms_form_one D.centre hd (q := fun z : D.ParSp 0 × (D.Fu J').shift 0 => z.2)
    ((D.ParSp.prodSndOp (D.Fu J').shift).isScSmooth hd)

include hβ hU' hU in
private lemma exists_fillChange : ∃ F : D.ParSp 0 × D.Fu J' 0 → D.Fu J 0,
    IsScSmooth (E := D.ParSp.prod (D.Fu J')) (D.fillDom ×ˢ univ) F ∧
      ∀ z ∈ D.fillDom ×ˢ (univ : Set (D.Fu J' 0)), D.formOf J (F z) = D.isoFormAt β B z.1 (D.formOf J' z.2) := by
  have hO : IsOpen (D.fillDom ×ˢ (univ : Set (D.Fu J' 0))) := D.isOpen_fillDom.prod isOpen_univ
  have h := isScForms_isoFormAt hβ hU' hU B le_rfl (by norm_num) (D.isForm_formOf J') scForms_two
  exact HolAtlas.isScSmooth_of_blocks (Y := D.ParSp.prod (D.Fu J')) D.centre hO
    (isScDomain_open (X := D.ParSp.prod (D.Fu J')) hO)
    (fun z hz => isForm_isoFormAt hβ hU' hU B hz.1 (D.isForm_formOf J' z.2)) h.disc h.neck

open Classical in
/-- **The bounded operators `Θ(p) : F' → F`**, `ξ ↦ ξ'`, for `p` in the domain of the filled section. -/
def fillChange (p : D.ParSp 0) : D.Fu J' 0 →L[ℝ] D.Fu J 0 :=
  if hp : p ∈ D.fillDom then
    { toFun := fun ξ => (exists_fillChange hβ hU' hU B).choose (p, ξ)
      map_add' := fun ξ ξ' => D.centre.form_injective (JJ := D.JJ J) (by
        have h := (exists_fillChange hβ hU' hU B).choose_spec.2
        refine (h (p, ξ + ξ') ⟨hp, mem_univ _⟩).trans (Eq.trans ?_ (map_add (D.formOf J) _ _).symm)
        rw [h (p, ξ) ⟨hp, mem_univ _⟩, h (p, ξ') ⟨hp, mem_univ _⟩]
        change D.isoFormAt β B p (D.formOf J' (ξ + ξ')) = _
        rw [map_add]
        exact HolAtlas.isoForm_add _ D.isGluingData.disjointNecks _ _)
      map_smul' := fun c ξ => D.centre.form_injective (JJ := D.JJ J) (by
        have h := (exists_fillChange hβ hU' hU B).choose_spec.2
        refine (h (p, c • ξ) ⟨hp, mem_univ _⟩).trans (Eq.trans ?_ (map_smul (D.formOf J) _ _).symm)
        rw [h (p, ξ) ⟨hp, mem_univ _⟩]
        change D.isoFormAt β B p (D.formOf J' (c • ξ)) = _
        rw [map_smul]
        exact HolAtlas.isoForm_smul _ D.isGluingData.disjointNecks _ _)
      cont := by
        have h1 : ContinuousOn (exists_fillChange hβ hU' hU B).choose (D.fillDom ×ˢ univ) :=
          continuousOn_of_isScSmooth (exists_fillChange hβ hU' hU B).choose_spec.1
        exact h1.comp_continuous (Continuous.prodMk_right p) fun ξ => ⟨hp, mem_univ _⟩ }
  else 0

/-- **The form of `Θ(p) ξ`.** -/
theorem formOf_fillChange {p : D.ParSp 0} (hp : p ∈ D.fillDom) (ξ : D.Fu J' 0) :
    D.formOf J (fillChange hβ hU' hU B p ξ) = D.isoFormAt β B p (D.formOf J' ξ) := by
  rw [fillChange, dif_pos hp]
  exact (exists_fillChange hβ hU' hU B).choose_spec.2 (p, ξ) ⟨hp, mem_univ _⟩

/-- **The operators `Θ(p)` are sc-smooth on the levels `(n, n)` and `(n, n + 1)`.** -/
theorem p1BvFib_fillChange : P1BvFib D.fillDom (fillChange hβ hU' hU B) := by
  refine p1BvFib_of_blocks D.centre D.isOpen_fillDom ?_ ?_
  · have h := isScForms_isoFormAt hβ hU' hU B le_rfl (by norm_num) (D.isForm_formOf J') scForms_two
    exact ⟨fun i => (h.disc i).congr fun z hz => by
        rw [← formOf_fillChange hβ hU' hU B hz.1]; rfl,
      fun x => (h.neck x).congr fun z hz => by
        rw [← formOf_fillChange hβ hU' hU B hz.1]; rfl⟩
  · have h := isScForms_isoFormAt (Z := (D.Fu J').shift) (f := fun ζ => D.formOf J' ((D.Fu J').toBase 1 ζ)) hβ hU' hU B
      (by norm_num) le_rfl (fun ζ => D.isForm_formOf J' _) scForms_three
    exact ⟨fun i => (h.disc i).congr fun z hz => by
        rw [← formOf_fillChange hβ hU' hU B hz.1]; rfl,
      fun x => (h.neck x).congr fun z hz => by
        rw [← formOf_fillChange hβ hU' hU B hz.1]; rfl⟩

/-- **The first equation**: `⊕̂_a(Θ(p) ξ) = Γ_J⁻¹ ∘ B ∘ Γ_{J'} ∘ ⊕̂_a(ξ)`. -/
theorem hatTotalGlue_fillChange {p : D.ParSp 0} (hp : p ∈ D.fillDom) (ξ : D.Fu J' 0) :
    D.A.hatTotalGlue β p.1 (D.formOf J (fillChange hβ hU' hU B p ξ)) =
      D.A.isoGlue B D.L β p.1 (D.secOf p) (D.A.hatTotalGlue β p.1 (D.formOf J' ξ)) := by
  obtain ⟨h1, h2, h3⟩ := iso_conditions hβ hU' hU B hp
  rw [formOf_fillChange hβ hU' hU B hp]
  exact HolAtlas.hatTotalGlue_isoForm D.centre.smooth (D.centre.nonneg 0) (D.centre.lt 0) (D.centre.secClass_sec _)
    D.centre.sep D.isGluingData.disjointNecks hβ (fun n => (h1 n).1) D.centre.matching h2 h3 (D.isForm_formOf J' ξ)

/-- **The second equation**: `⊖̂_a(Θ(p) ξ) = B(u(x)) ∘ ⊖̂_a(ξ)`. -/
theorem hatAntiGlue_fillChange {p : D.ParSp 0} (hp : p ∈ D.fillDom) (ξ : D.Fu J' 0) {x : nodalPts α.dom}
    (hx : p.1 (nodeOf x) ≠ 0) (r : ℝ × ℝ) :
    D.A.hatAntiGlue β p.1 (D.formOf J (fillChange hβ hU' hU B p ξ)) x r =
      D.A.nodeRead B x (D.A.hatAntiGlue β p.1 (D.formOf J' ξ) x r) := by
  obtain ⟨h1, h2, h3⟩ := iso_conditions hβ hU' hU B hp
  rw [formOf_fillChange hβ hU' hU B hp]
  exact HolAtlas.hatAntiGlue_isoForm D.centre.smooth (D.centre.nonneg 0) (D.centre.lt 0) (D.centre.secClass_sec _)
    D.centre.sep D.isGluingData.disjointNecks hβ (fun n => (h1 n).1) D.centre.matching h2 h3 (D.isForm_formOf J' ξ)
    D.deep h1 hx r

/-- `Θ(p) ξ` is determined by the two equations. -/
theorem eq_fillChange {p : D.ParSp 0} (hp : p ∈ D.fillDom) {ξ : D.Fu J' 0} {ξ' : D.Fu J 0}
    (h1 : D.A.hatTotalGlue β p.1 (D.formOf J ξ') =
      D.A.isoGlue B D.L β p.1 (D.secOf p) (D.A.hatTotalGlue β p.1 (D.formOf J' ξ)))
    (h2 : ∀ x, p.1 (nodeOf x) ≠ 0 → ∀ r, D.A.hatAntiGlue β p.1 (D.formOf J ξ') x r =
      D.A.nodeRead B x (D.A.hatAntiGlue β p.1 (D.formOf J' ξ) x r)) : ξ' = fillChange hβ hU' hU B p ξ :=
  D.centre.form_injective (HolAtlas.eq_of_hatGlue D.centre.smooth D.isGluingData.disjointNecks hβ D.deep
    (HolAtlas.smallFor_of_lt hp.2) (D.isForm_formOf J _) (D.isForm_formOf J _)
    (h1.trans (hatTotalGlue_fillChange hβ hU' hU B hp ξ).symm)
    fun x hx r => (h2 x hx r).trans (hatAntiGlue_fillChange hβ hU' hU B hp ξ hx r).symm)

/-- **The operators for the inverse field are the inverses.** -/
theorem fillChange_symm {p : D.ParSp 0} (hp : p ∈ D.fillDom) (ξ : D.Fu J' 0) :
    fillChange hβ hU hU' B.symm p (fillChange hβ hU' hU B p ξ) = ξ := by
  obtain ⟨h1, h2, h3⟩ := iso_conditions hβ hU' hU B hp
  refine D.centre.form_injective (JJ := D.JJ J') ?_
  change D.formOf J' _ = D.formOf J' ξ
  rw [formOf_fillChange hβ hU hU' B.symm hp, formOf_fillChange hβ hU' hU B hp]
  exact HolAtlas.isoForm_symm D.centre.smooth (D.centre.nonneg 0) (D.centre.lt 0) (D.centre.secClass_sec _)
    D.centre.sep D.isGluingData.disjointNecks hβ D.centre.matching h2 h3 D.deep h1 (D.isForm_formOf J' ξ)

/-- **The operators commute with the projections `ρ_a`** of the forms. -/
theorem projForm_fillChange {p : D.ParSp 0} (hp : p ∈ D.fillDom) (ξ : D.Fu J' 0) :
    D.A.projForm (D.JJ J) β p.1 (D.formOf J (fillChange hβ hU' hU B p ξ)) =
      D.isoFormAt β B p (D.A.projForm (D.JJ J') β p.1 (D.formOf J' ξ)) := by
  obtain ⟨h1, h2, h3⟩ := iso_conditions hβ hU' hU B hp
  rw [formOf_fillChange hβ hU' hU B hp]
  exact HolAtlas.projForm_isoForm_comm D.centre.smooth (D.centre.nonneg 0) (D.centre.lt 0) (D.centre.secClass_sec _)
    D.centre.sep D.isGluingData.disjointNecks hβ D.centre.matching h2 h3 D.deep h1 (D.isForm_formOf J' ξ)

/-- `ρ_a ξ = ξ` implies `ρ_a Θ(p) ξ = Θ(p) ξ`. -/
theorem projForm_fillChange_eq_self {p : D.ParSp 0} (hp : p ∈ D.fillDom) {ξ : D.Fu J' 0}
    (h : D.A.projForm (D.JJ J') β p.1 (D.formOf J' ξ) = D.formOf J' ξ) :
    D.A.projForm (D.JJ J) β p.1 (D.formOf J (fillChange hβ hU' hU B p ξ)) = D.formOf J (fillChange hβ hU' hU B p ξ) := by
  rw [projForm_fillChange hβ hU' hU B hp, h, formOf_fillChange hβ hU' hU B hp]

end GoodData

end GWMemoir.General
