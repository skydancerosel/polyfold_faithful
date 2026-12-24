import GWMemoir.General.MemoirTransportForms

/-!
# The lifted families for two families `Γ` of complex linear maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, pp. 91–96, (3.7)–(3.9).

The memoir defines the lifted families (3.9) with the parallel transport `Γ` of a complex connection along the paths `t ↦ exp_p(tv)`.
Let `Γ` be any smooth family of complex linear maps `Γ(p, v) : T_pQ → T_{exp_p(v)}Q` with `Γ(p, 0) = id`, see
`ComplexTrivialization`; the parallel transport is such a family.  The strong bundle `K̂ → O` consists of the points `(q, ξ)` with
`ρ_a ξ = ξ`, `q = (a, v, η)`, and does not depend on `Γ`.  The family `Γ` enters in the form along the stable map `α_q` which the point
`(q, ξ)` represents,

  `Ξ_Γ(q, ξ) = Γ[⊕_a exp_u(η), ⊕_a u] ∘ ⊕̂_a(ξ) ∘ δ(a, v)`.

For two families `Γ`, `Γ'` the equations `⊕̂_a(ξ') = (Γ'⁻¹ ∘ Γ)[⊕_a u, ⊕_a η] ∘ ⊕̂_a(ξ)`, `⊖̂_a(ξ') = ⊖̂_a(ξ)` define operators
`Θ(q) ξ = ξ'` with `Ξ_{Γ'}(q, Θ(q) ξ) = Ξ_Γ(q, ξ)`.  They form a strong bundle isomorphism of `K̂ → O` over the identity of `O`, and it
carries the Cauchy–Riemann section, `Ξ_Γ(q, ξ) = ∂̄_J(α_q)`, to the Cauchy–Riemann section.  The vectors `(⊕_a u, ⊕_a η)` have to belong
to the set where `Γ` and `Γ'` are defined and invertible; for compact `Q` this holds if `O` is replaced by the open neighbourhood of `0` in
`O` where `η` belongs to a smaller neighbourhood `U'` of `0`.

## Main results

* `GoodData.IsShortIn`, **`GoodData.exists_isShortIn`**: the smaller neighbourhood `U'`;
* `GoodData.fieldChange`, `GoodData.p1BvFib_fieldChange`: the operators `Θ(q)` and their sc-smoothness;
* `GoodData.liftFormOf`, `GoodData.pullForm_liftFormOf`: the forms `Ξ_Γ` and formula (3.9); `GoodData.liftFibreOf`: the bijection of the
  fibres; `GoodData.pullbackForm_liftFormOf`: the action of `G`;
* **`GoodData.liftFormOf_fieldChange`**: `Ξ_{Γ'}(q, Θ(q) ξ) = Ξ_Γ(q, ξ)` at all points of the noded surface `S_a`;
* `GoodData.UniformizingDomain.isStrongBundleIso_transportMap`: the strong bundle isomorphism for two families;
* `GoodData.UniformizingDomain.crValOf`, `GoodData.UniformizingDomain.liftFormOf_crValOf`: the Cauchy–Riemann section for `Γ`;
* **`GoodData.UniformizingDomain.isLiftedFamilyIso_transportMap`**: the comparison with the lifted family of this project;
* **`GoodData.UniformizingDomain.exists_isLiftedFamilyIso`**: the comparison for every `Γ` after `O` is made smaller.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open GWMemoir.Neck (IsCutoff βa F3 glLength glTwist δup δup_zero δup_mono)

noncomputable section

namespace GWMemoir.General

open HolAtlas (rd rdInv rd_rdInv rdInv_rd)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {J : AlmostComplexStructure E Q}

namespace HolAtlas

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} (A : HolAtlas (E := E) X u) (B : TangentField J)

/-! ## 1. The conditions -/

/-- **The ranges of the pairs (point, vector) at the nodal points**, in the domain of `B`. -/
structure FieldRange (K : nodalPts X → Set (E × E)) : Prop where
  convex : ∀ x, Convex ℝ (K x)
  compact : ∀ x, IsCompact (K x)
  pair : ∀ x, K (partner x) = K x
  sub : ∀ x, K x ⊆ B.readDom (A.neckQ x)

/-- **The conditions on `(a, η)`.** -/
structure FieldAdmissible (K : nodalPts X → Set (E × E)) (σ : ℝ) (a : X.nodes → ℂ) (η : Section E X) : Prop where
  small : SmallFor σ a
  units : ∀ z, vecAt u η z ∈ B.dom
  neck : ∀ x, ∀ p : ℝ × ℝ, 0 ≤ p.1 → A.neckPair η x p ∈ K x

variable {A B} {K : nodalPts X → Set (E × E)} {σ : ℝ} {β : ℝ → ℝ} {a : X.nodes → ℂ} {η : Section E X}

lemma FieldAdmissible.glue_mem (hK : A.FieldRange B K) (hβ : IsCutoff β) (h : A.FieldAdmissible B K σ a η) (x : nodalPts X)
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

lemma FieldAdmissible.neckDom (hK : A.FieldRange B K) (hβ : IsCutoff β) (h : A.FieldAdmissible B K σ a η) (x : nodalPts X)
    (_ : a (nodeOf x) ≠ 0) (p : ℝ × ℝ) (hp : p.1 ∈ Icc 0 (lenAt a x)) :
    (A.glueU β a x p, A.glueH β a η x p) ∈ B.readDom (A.neckQ x) := hK.sub x (h.glue_mem hK hβ x hp)

/-! ## 2. The value on a neck -/

/-- **The block of `ξ'` on a neck** through the operations in the gluing parameter. -/
theorem neckBlock_fieldForm (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 2 * Real.pi)
    (hη : SecClass 3 d u η) (hηm : IsMatchingSection X η) (hS : A.IsSeparated) (hA : A.DisjointNecks) (hβ : IsCutoff β)
    (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) (hK : A.FieldRange B K) (h : A.FieldAdmissible B K σ a η)
    {ξ : Form E X} (hξ : IsForm (ComplexAlong.of J hu) ξ) (x : nodalPts X) {Ψ : E × E → E →L[ℝ] E}
    (hΨ : EqOn Ψ (B.read (A.neckQ x)) (K x)) (p : ℝ × ℝ) :
    General.neckBlock A x (A.fieldForm B β a η hu ξ) p =
      Ψ (A.neckPairConst η x + glueRem β (a (nodeOf x)) (A.neckPairRem η x) (A.neckPairRem η (partner x)) p)
        (midPart β (a (nodeOf x)) (General.neckBlock A x ξ) (General.neckBlock A (partner x) ξ) p) +
      (General.neckBlock A x ξ p - midPart β (a (nodeOf x)) (General.neckBlock A x ξ) (General.neckBlock A (partner x) ξ) p) := by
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
    simp only [midPart, glueRem, if_pos hx, sub_zero, add_zero, sub_self]
    rw [← neckPair_eq x hp.le, hΨ (h.neck x p hp.le), General.neckBlock,
      formVal_field (B := B) (η := η) (ξ := ξ) hp.le (fieldForm_core hu ξ hc), General.neckBlock, map_smul]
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
    rw [hrest, hmid, General.neckBlock, formVal_fieldForm hu hd hd' hη hS hA hβ ha hm h.units (h.neckDom hK hβ) hξ hx hp.le, hba]
    simp only [map_smul]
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
private def discField (B : TangentField J) (i : A.ι) (t : ℂ × E) : E →L[ℝ] E :=
  B.read (A.discQ i) (mapAt u (A.disc i) (A.discQ i) t.1, t.2)

/-- **The blocks of `ξ'` on the discs.** -/
theorem isScCyl_fieldForm_disc (hUo : IsOpen U) (hU : IsScDomain Y U) (hk2 : 2 ≤ k) (hk3 : k ≤ 3)
    {q : Y 0 → h.sections 0} (hq : IsScSmooth U q) (hqc : ContinuousOn q U)
    (hO : ∀ y ∈ U, ∀ z, vecAt u (h.sec (q y)) z ∈ B.dom) {f g : Y 0 → Form E X} (i : A.ι)
    (hf : IsScCyl ε e0 emono k U fun y => General.discBlock A i (f y))
    (hg : ∀ y ∈ U, ∀ p, discCut p ≠ 0 → g y (A.discPt i p) =
      (B.map (vecAt u (h.sec (q y)) (A.discPt i p))).comp (f y (A.discPt i p))) :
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
    (mapAt u (A.disc i) (A.discQ i) t.1, t.2) ∈ B.readDom (A.discQ i)}
  have hpairc : ∀ t : ℂ × E, t.1 ∈ (A.disc i).target →
      ContDiffAt ℝ ∞ (fun t : ℂ × E => (mapAt u (A.disc i) (A.discQ i) t.1, t.2)) t := fun t ht =>
    (ContDiffAt.comp (g := mapAt u (A.disc i) (A.discQ i)) t (contDiffAt_mapAt hu hκ hψ hκu ht) contDiffAt_fst).prodMk
      contDiffAt_snd
  have hDm : IsOpen Dm := isOpen_iff_mem_nhds.2 fun t ht => by
    filter_upwards [continuousAt_fst.preimage_mem_nhds ((A.disc i).open_target.mem_nhds ht.1),
      (hpairc t ht.1).continuousAt.preimage_mem_nhds ((B.isOpen_readDom hψ).mem_nhds ht.2)] with s h1 h2 using ⟨h1, h2⟩
  have hsm : ContDiffOn ℝ ∞ (discField B i) Dm := fun t ht =>
    (ContDiffAt.comp (g := B.read (A.discQ i)) t (B.contDiffAt_read hψ ht.2) (hpairc t ht.1)).contDiffWithinAt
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
    have := B.mem_readDom hψ (hκu _ ((A.disc i).map_target ht)) (hO y₀ hy₀ (A.discPt i p))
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
    refine (B.read_rd hψ (hκu _ ((A.disc i).map_target ht)) _ _).trans ?_
    exact congrArg (fun T : E2 →L[ℝ] E => rd (A.discQ i) (u (A.discPt i p)) (T _)) (hg y hy.1 p hp).symm

/-- **The blocks of `ξ'` on the necks**, through `a = 0`. -/
theorem isScCyl_fieldForm_neck (hU : IsScDomain Y U) (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (hβ : IsCutoff β) (hA : A.DisjointNecks)
    (hK : A.FieldRange B K) {a : Y 0 → X.nodes → ℂ} (ha : ∀ n, IsScSmooth (F := ScBanach.const ℂ) U fun y => a y n)
    {q : Y 0 → h.sections 0} (hq : IsScSmooth U q) (hadm : ∀ y ∈ U, A.FieldAdmissible B K σ (a y) (h.sec (q y)))
    {f : Y 0 → Form E X} (hf : ∀ y ∈ U, IsForm (ComplexAlong.of J h.smooth) (f y))
    (hb : ∀ x, IsScCyl ε e0 emono k U fun y => General.neckBlock A x (f y)) (x : nodalPts X) :
    IsScCyl ε e0 emono k U fun y => General.neckBlock A x (A.fieldForm B β (a y) (h.sec (q y)) h.smooth (f y)) := by
  have hu := h.smooth
  have h0 := h.nonneg 0
  have h1 := h.lt 0
  have hcl : ∀ y, SecClass 3 (δ 0) u (h.sec (q y)) := fun y => h.secClass_sec _
  obtain ⟨Ψ, hΨ, N, -, hN, -, e⟩ := exists_smooth_eqOn_nhds_vec (B.isOpen_readDom (A.neckQ_mem x)) (hK.compact x)
    (hK.sub x) (B.contDiffOn_read (A.neckQ_mem x))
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
    ((hb x).sub hU hMid)).congr fun y hy => funext fun p => ?_
  exact (neckBlock_fieldForm hu h0 h1 (hcl y) (h.isMatching_sec _) h.sep hA hβ h.matching hK (hadm y hy) (hf y hy) x
    (fun z hz => e (hN hz)) p).symm

/-- **If the blocks of `ξ` depend sc-smoothly on the parameter, so do those of `ξ'`.** -/
theorem isScForms_fieldForm (hUo : IsOpen U) (hU : IsScDomain Y U) (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (hβ : IsCutoff β)
    (hA : A.DisjointNecks) {T : Set X.S} (hD : A.DeepNecks σ T) {a : Y 0 → X.nodes → ℂ}
    (ha : ∀ n, IsScSmooth (F := ScBanach.const ℂ) U fun y => a y n) {q : Y 0 → h.sections 0} (hq : IsScSmooth U q)
    (hqc : ContinuousOn q U) (hadm : ∀ y₀ ∈ U, ∃ O : Set (Y 0), IsOpen O ∧ y₀ ∈ O ∧ ∃ K, A.FieldRange B K ∧
      ∀ y ∈ U ∩ O, A.FieldAdmissible B K σ (a y) (h.sec (q y)))
    {f : Y 0 → Form E X} (hf : ∀ y ∈ U, IsForm (ComplexAlong.of J h.smooth) (f y)) (hb : IsScForms A ε e0 emono k U f) :
    IsScForms A ε e0 emono k U fun y => A.fieldForm B β (a y) (h.sec (q y)) h.smooth (f y) where
  disc i := by
    refine isScCyl_fieldForm_disc (B := B) h hUo hU hk2 hk3 hq hqc (fun y hy => ?_) i (hb.disc i) fun y hy p hp => ?_
    · obtain ⟨O, -, hyO, K, -, h1⟩ := hadm y hy
      exact (h1 y ⟨hy, hyO⟩).units
    · obtain ⟨O, -, hyO, K, hK, h1⟩ := hadm y hy
      have h2 := h1 y ⟨hy, hyO⟩
      exact fieldForm_disc h.smooth (h.nonneg 0) (h.lt 0) (h.secClass_sec _) h.sep hA hβ (fun n => (h2.small n).1) h.matching
        h2.units (h2.neckDom hK hβ) (hf y hy) hD h2.small i hp
  neck x := by
    refine IsScCyl.of_locally hU fun y₀ hy₀ => ?_
    obtain ⟨O, hO, hyO, K, hK, h1⟩ := hadm y₀ hy₀
    have hUO : IsScDomain Y (U ∩ O) := hU.inter_isOpen hO
    exact ⟨O, hO, hyO, isScCyl_fieldForm_neck h hUO hk2 hk3 hβ hA hK
      (fun n => IsScSmooth.of_subset hUO inter_subset_left (ha n)) (IsScSmooth.of_subset hUO inter_subset_left hq) h1
      (fun y hy => hf y hy.1) (fun x => (hb.neck x).mono hUO inter_subset_left fun hr =>
        IsScSmooth.of_subset hUO inter_subset_left hr) x⟩

end Smooth

/-! ## 4. The projections -/

section Projections

variable {β : ℝ → ℝ} {a : X.nodes → ℂ} {η : Section E X} {σ : ℝ} {T : Set X.S} {JJ : ComplexAlong (E := E) u}

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 2 * Real.pi) (hη : SecClass 3 d u η)
  (hS : A.IsSeparated) (hA : A.DisjointNecks) (hβ : IsCutoff β)
  (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) (hO : ∀ z, vecAt u η z ∈ B.dom)
  (hN : ∀ x, a (nodeOf x) ≠ 0 → ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 (lenAt a x) →
    (A.glueU β a x p, A.glueH β a η x p) ∈ B.readDom (A.neckQ x)) (hD : A.DeepNecks σ T) (hs : SmallFor σ a)
  {ξ : Form E X} (hξ : IsForm (ComplexAlong.of J hu) ξ)

include hd hd' hη hS hA hβ hm hO hN hD hs hξ in
/-- **The map commutes with the projections `ρ_a`.** -/
theorem projForm_fieldForm_comm : A.projForm (ComplexAlong.of J hu) β a (A.fieldForm B β a η hu ξ) =
    A.fieldForm B β a η hu (A.projForm (ComplexAlong.of J hu) β a ξ) := by
  have ha : ∀ n, ‖a n‖ < 1 / 2 := fun n => (hs n).1
  have h1 := isForm_fieldForm hu hd hd' hη hS hA hβ ha hm hO hN hξ
  have h2 : IsForm (ComplexAlong.of J hu) (A.projForm (ComplexAlong.of J hu) β a ξ) := by
    rw [projForm_eq_unglue hA ha hβ hD hs hξ]
    exact isForm_hatUnglue hA ha hβ (isGluedForm_hatTotalGlue hβ hA ha hu hS hξ) hu.continuous
  have h3 : A.projForm (ComplexAlong.of J hu) β a (A.projForm (ComplexAlong.of J hu) β a ξ) =
      A.projForm (ComplexAlong.of J hu) β a ξ := by
    rw [projForm_eq_unglue hA ha hβ hD hs hξ]
    exact projForm_hatUnglue hA hβ (isGluedForm_hatTotalGlue hβ hA ha hu hS hξ) hD hs hu.continuous
  rw [← projForm_fieldForm hu hd hd' hη hS hA hβ ha hm hO hN h2 hD hs h3]
  have h4 := isForm_fieldForm hu hd hd' hη hS hA hβ ha hm hO hN h2
  rw [projForm_eq_unglue hA ha hβ hD hs h1, projForm_eq_unglue hA ha hβ hD hs h4,
    hatTotalGlue_fieldForm hu hd hd' hη hS hA hβ ha hm hO hN hξ, hatTotalGlue_fieldForm hu hd hd' hη hS hA hβ ha hm hO hN h2,
    hatTotalGlue_projForm hA hβ hD hs hu hS hξ]

end Projections

end HolAtlas

/-! ## 5. Short sections -/

namespace GoodData

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} (D : GoodData α)

/-- **The sections in `U` are short for a neighbourhood `Ω` of the zero vectors of `TQ`**: there is `ε > 0` such that `Ω` contains all
vectors of length `< ε`, and `|η(z)| < ε` for `η ∈ U` and all `z ∈ S`. -/
def IsShortIn (Ω : Set (TangentBundle 𝓘(ℝ, E) Q)) : Prop :=
  ∃ ε, (∀ x : TangentBundle 𝓘(ℝ, E) Q, metricNorm D.g x < ε → x ∈ Ω) ∧
    ∀ v ∈ D.U, ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec v) z) < ε

variable {D} {Ω Ω' : Set (TangentBundle 𝓘(ℝ, E) Q)}

lemma IsShortIn.inter (h : D.IsShortIn Ω) (h' : D.IsShortIn Ω') : D.IsShortIn (Ω ∩ Ω') := by
  obtain ⟨ε, h1, h2⟩ := h
  obtain ⟨ε', h1', h2'⟩ := h'
  exact ⟨min ε ε', fun x hx => ⟨h1 x (hx.trans_le (min_le_left _ _)), h1' x (hx.trans_le (min_le_right _ _))⟩,
    fun v hv z => lt_min (h2 v hv z) (h2' v hv z)⟩

/-- The sections are short for the family `Γ` of this project if and only if the good data are short. -/
lemma isShortIn_standard : D.IsShortIn (ComplexTrivialization.standard J D.L).units ↔ D.IsShort J := Iff.rfl

/-- The vectors `(⊕_a u, ⊕_a η)` belong to `Ω`. -/
lemma IsShortIn.gluedVec_mem {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β} (h : D.IsShortIn Ω) (q : D.params o hβ)
    (z : D.𝒟.Glued (gl q).toPlumbing) : gluedVec q z ∈ Ω := by
  obtain ⟨ε, h1, h2⟩ := h
  exact h1 _ (SmallDiskStructure.metricNorm_glueSection_lt D.isGluingData hβ D.centre.smooth
    (D.isContSection_sec _) (D.isMatching_sec _) (D.ψ_eq ▸ small_secOf q) glueCharts_flat
    (h2 _ (sec_mem_U q)) z)

variable (D) in
/-- **After `U` is replaced by a smaller invariant neighbourhood the sections in `U` are short for `Ω`.** -/
theorem exists_isShortIn [CompactSpace Q] [T2Space Q] (hΩ : IsOpen Ω)
    (h0 : ∀ q : Q, (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ Ω) :
    ∃ (U' : Set (D.centre.sections 0)) (ho : IsOpen U') (h0 : 0 ∈ U') (hs : U' ⊆ D.U)
      (hi : ∀ g : StableMap.Iso α α, ∀ v ∈ U', D.centre.act g 0 v ∈ U'),
      (D.restrict U' ho h0 hs hi).IsShortIn Ω := by
  obtain ⟨ε, hε, hρ⟩ := exists_radius D.g fun q => hΩ.mem_nhds (h0 q)
  have hsub : Tendsto (fun v : D.centre.sections 0 => v.1) (𝓝 0) (𝓝 (0 : _)) :=
    (continuous_subtype_val (p := fun x => x ∈ D.A.sectionSpace δ D.centre.pos.le
      D.centre.mono)).tendsto (0 : D.centre.sections 0)
  have e1 := hsub.eventually (HolAtlas.eventually_vecAt_mem (A := D.A) (h0 := D.centre.pos.le)
    (hmono := D.centre.mono) α.continuous
    (isOpen_lt (continuous_metricNorm D.g) (continuous_const (y := ε))) fun z => by
      rw [mem_ofPred_eq, metricNorm_zero]; exact hε)
  have e2 : ∀ᶠ v in 𝓝 (0 : D.centre.sections 0),
      ∀ z, metricNorm D.g (vecAt α.u (D.centre.sec v) z) < ε := e1.mono fun v hv z =>
    hv _ (D.centre.isContSection_sec v) (D.centre.isRep_sec v) z
  obtain ⟨V, hV, hVo, h0V⟩ := _root_.eventually_nhds_iff.1 e2
  have hfin : Finite (StableMap.Iso α α) := finite_stableMap_automorphisms le_rfl α
  refine ⟨D.U ∩ ⋂ g : StableMap.Iso α α, D.centre.act g 0 ⁻¹' V,
    D.isOpen_U.inter (isOpen_iInter_of_finite fun g => hVo.preimage (D.centre.act g 0).continuous),
    ⟨D.zero_mem_U, mem_iInter.2 fun g => by rw [mem_preimage, map_zero]; exact h0V⟩,
    inter_subset_left, fun g v hv => ⟨D.invariant_U g v hv.1, mem_iInter.2 fun g' => ?_⟩, ε, hρ,
    fun v hv z => ?_⟩
  · have h4 : D.centre.act (g' * g) 0 v ∈ V := mem_iInter.1 hv.2 (g' * g)
    have h5 : D.centre.act (g' * g) 0 v = D.centre.act g' 0 (D.centre.act g 0 v) :=
      D.centre.push_trans D.centre D.centre g.φ g.comm g'.φ g'.comm v
    rwa [h5] at h4
  · have h4 : D.centre.act (1 : StableMap.Iso α α) 0 v ∈ V := mem_iInter.1 hv.2 1
    have h5 : D.centre.act (1 : StableMap.Iso α α) 0 v = v := D.centre.push_refl v
    rw [h5] at h4
    exact hV v h4 z

/-- The ranges of the pairs (point, vector) on the necks. -/
lemma fieldRange_pairBall {B : TangentField J} {ε : ℝ}
    (hε : ∀ x : TangentBundle 𝓘(ℝ, E) Q, metricNorm D.g x < ε → x ∈ B.dom) {ρ : ℝ} (hρ : ρ < ε) :
    D.A.FieldRange B fun _ => pairBall E ρ where
  convex _ := (convex_closedBall _ _).prod (convex_closedBall _ _)
  compact _ := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  pair _ := rfl
  sub x := by
    rintro ⟨q, w⟩ ⟨hq, hw⟩
    rw [mem_closedBall_zero_iff] at hq hw
    have hmem : α.u x.1 ∈ sliceValues α D.stabSet := mem_image_of_mem _ (Or.inl x.2)
    have ht : q ∈ (D.A.neckQ x).target := by
      rw [D.neckQ_eq, D.T.target_univ _ hmem]; trivial
    set y := (D.A.neckQ x).symm q
    have hy : y ∈ (D.A.neckQ x).source := (D.A.neckQ x).map_target ht
    have hyq : D.A.neckQ x y = q := (D.A.neckQ x).right_inv ht
    set V : E := rdInv (D.A.neckQ x) y w
    have hV : rd (D.A.neckQ x) y V = w := HolAtlas.rd_rdInv (D.A.neckQ_mem x) hy w
    have e : tvec (D.A.neckQ x) (q, w) = (⟨y, V⟩ : TangentBundle 𝓘(ℝ, E) Q) := by
      rw [← hyq, ← hV]; exact tvec_read (D.A.neckQ_mem x) hy V
    refine ⟨ht, ?_⟩
    rw [e]
    refine hε _ ?_
    rw [metricNorm_of_isFlatOver (glueCharts_flat x) hy
      (by change ‖D.A.neckQ x y‖ < 4; rw [hyq]; linarith)]
    change ‖rd (D.A.neckQ x) y V‖ < ε
    rw [hV]; exact (hw.trans (min_le_left _ _)).trans_lt hρ

end GoodData

/-! ## 6. The operators over the good parameters -/

namespace GoodData

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} {D : GoodData α}
  {β : ℝ → ℝ} {B : TangentField J} (hβ : IsCutoff β) (hU : D.IsShort J) (hB : D.IsShortIn B.dom)

include hB in
/-- The conditions hold near every point of the domain. -/
theorem exists_fieldRange {p₀ : D.ParSp 0} (hp₀ : p₀ ∈ D.fillDom) :
    ∃ O : Set (D.ParSp 0), IsOpen O ∧ p₀ ∈ O ∧ ∃ K, D.A.FieldRange B K ∧
      ∀ p ∈ D.fillDom ∩ O, D.A.FieldAdmissible B K D.σ p.1 (D.secOf p) := by
  obtain ⟨ε, h1, h2⟩ := hB
  have hsm : ∀ p ∈ D.fillDom, D.𝒟.SmallOnDisks D.L D.A.neckQ α.u (D.secOf p) := fun p hp =>
    D.ψ_eq ▸ D.small _ hp.1.2
  have hsrc : ∀ x, ∀ z ∈ D.𝒟.cdisk x 1, α.u z ∈ (D.A.neckQ x).source := fun x z hz =>
    (hsm p₀ hp₀).charts.maps x z hz
  -- the joint continuity of the readings
  have hc : ∀ x, ∀ z ∈ D.𝒟.cdisk x 1, ContinuousAt (fun r : D.ParSp 0 × α.dom.S =>
      ‖rd (D.A.neckQ x) (α.u r.2) (D.secOf r.1 r.2)‖) (p₀, z) := fun x z hz => by
    have h3 := HolAtlas.continuousAt_readSec (h0 := D.centre.pos.le) (hmono := D.centre.mono)
      α.continuous (D.A.neckQ_mem x) (D.incE p₀.2.2) (hsrc x z hz)
    have h4 : ContinuousAt (fun r : D.ParSp 0 × α.dom.S => (D.incE r.1.2.2, r.2)) (p₀, z) :=
      ((D.incE.continuous.comp (continuous_snd.comp continuous_snd)).comp
        continuous_fst).continuousAt.prodMk continuousAt_snd
    exact (ContinuousAt.comp (g := fun r : D.centre.sections 0 × α.dom.S =>
      rd (D.A.neckQ x) (α.u r.2) (D.centre.sec r.1 r.2)) (f := fun r : D.ParSp 0 × α.dom.S =>
        (D.incE r.1.2.2, r.2)) (x := (p₀, z)) h3 h4).norm
  have hlt : ∀ x, ∀ z ∈ D.𝒟.cdisk x 1, ‖rd (D.A.neckQ x) (α.u z) (D.secOf p₀ z)‖ < ε :=
    fun x z hz => by
      have h3 := h2 _ hp₀.1.2 z
      rwa [metricNorm_of_isFlatOver (glueCharts_flat x) (hsrc x z hz)
        (((hsm p₀ hp₀).map_lt x z hz).trans (by norm_num))] at h3
  -- a radius `ρ < ε`
  obtain ⟨ρ, hρ, hρε⟩ : ∃ ρ, (∀ x, ∀ z ∈ D.𝒟.cdisk x 1,
      ‖rd (D.A.neckQ x) (α.u z) (D.secOf p₀ z)‖ < ρ) ∧ ρ < ε := by
    have h3 : ∀ x, ∀ᶠ ρ in 𝓝[<] ε, ∀ z ∈ D.𝒟.cdisk x 1,
        ‖rd (D.A.neckQ x) (α.u z) (D.secOf p₀ z)‖ < ρ := fun x => by
      refine nhdsWithin_le_nhds ?_
      refine (SmallDiskStructure.isCompact_cdisk x le_rfl).eventually_forall_of_forall_eventually
        fun z hz => ?_
      have h4 : ContinuousAt (fun r : ℝ × α.dom.S =>
          ‖rd (D.A.neckQ x) (α.u r.2) (D.secOf p₀ r.2)‖) (ε, z) :=
        ContinuousAt.comp (g := fun r : D.ParSp 0 × α.dom.S =>
          ‖rd (D.A.neckQ x) (α.u r.2) (D.secOf r.1 r.2)‖) (f := fun r : ℝ × α.dom.S => (p₀, r.2))
          (hc x z hz) (continuousAt_const.prodMk continuousAt_snd)
      exact h4.eventually_lt continuousAt_fst (hlt x z hz)
    exact ((eventually_all.2 h3).and self_mem_nhdsWithin).exists
  have hnear : ∀ᶠ p in 𝓝 p₀, ∀ x, ∀ z ∈ D.𝒟.cdisk x 1,
      ‖rd (D.A.neckQ x) (α.u z) (D.secOf p z)‖ < ρ := by
    refine eventually_all.2 fun x => ?_
    exact (SmallDiskStructure.isCompact_cdisk x le_rfl).eventually_forall_of_forall_eventually
      fun z hz => (hc x z hz).eventually_lt continuousAt_const (hρ x z hz)
  obtain ⟨O, hO, hOo, hpO⟩ := _root_.eventually_nhds_iff.1 hnear
  refine ⟨O, hOo, hpO, fun _ => pairBall E ρ, fieldRange_pairBall h1 hρε, fun p hp => ⟨?_, ?_, ?_⟩⟩
  · exact HolAtlas.smallFor_of_lt hp.1.2
  · exact fun z => h1 _ (h2 _ hp.1.1.2 z)
  · intro x r hr
    have hz : D.A.neckPt x r ∈ D.𝒟.cdisk x 1 :=
      D.mem_cdisk_iff_deep.2 ((HolAtlas.neckPt_mem_deep hr).2 hr)
    exact ⟨mem_closedBall_zero_iff.2 ((hsm p hp.1).map_lt x _ hz).le,
      mem_closedBall_zero_iff.2 (le_min (hO p hp.2 x _ hz).le ((hsm p hp.1).sec_le x _ hz))⟩

include hB hβ in
/-- The conditions of the formulas at a point of the domain. -/
theorem field_conditions {p : D.ParSp 0} (hp : p ∈ D.fillDom) : HolAtlas.SmallFor D.σ p.1 ∧
    (∀ z, vecAt α.u (D.secOf p) z ∈ B.dom) ∧ ∀ x, p.1 (nodeOf x) ≠ 0 → ∀ r : ℝ × ℝ, r.1 ∈ Icc 0 (HolAtlas.lenAt p.1 x) →
      (D.A.glueU β p.1 x r, D.A.glueH β p.1 (D.secOf p) x r) ∈ B.readDom (D.A.neckQ x) := by
  obtain ⟨O, -, hpO, K, hK, h1⟩ := exists_fieldRange hB hp
  have h2 := h1 p ⟨hp, hpO⟩
  exact ⟨h2.small, h2.units, h2.neckDom hK hβ⟩

variable (β B) in
/-- **The form `ξ'` over the parameter `p = (a, v, η)`.** -/
def fieldFormAt (p : D.ParSp 0) (ξ : Form E α.dom) : Form E α.dom :=
  D.A.fieldForm B β p.1 (D.secOf p) D.centre.smooth ξ

include hβ hB in
lemma isForm_fieldFormAt {p : D.ParSp 0} (hp : p ∈ D.fillDom) {ξ : Form E α.dom} (hξ : IsForm (D.JJ J) ξ) :
    IsForm (D.JJ J) (D.fieldFormAt β B p ξ) := by
  obtain ⟨h1, h2, h3⟩ := field_conditions hβ hB hp
  exact HolAtlas.isForm_fieldForm D.centre.smooth (D.centre.nonneg 0) (D.centre.lt 0) (D.centre.secClass_sec _) D.centre.sep
    D.isGluingData.disjointNecks hβ (fun n => (h1 n).1) D.centre.matching h2 h3 hξ

include hβ hU hB in
/-- The blocks of `ξ'` for the elements `S ζ` of `F`, for the levels `(n, n)` and `(n, n + 1)` at once. -/
theorem isScForms_fieldFormAt {Z : ScBanach} {k : ℕ} {ε : ℕ → ℝ} {e0 : 0 ≤ ε 0} {emono : StrictMono ε} (hk2 : 2 ≤ k)
    (hk3 : k ≤ 3) {f : Z 0 → Form E α.dom} (hf : ∀ ζ, IsForm (D.JJ J) (f ζ))
    (hb : IsScForms D.A ε e0 emono k (Y := D.ParSp.prod Z) (D.fillDom ×ˢ univ) fun z => f z.2) :
    IsScForms D.A ε e0 emono k (Y := D.ParSp.prod Z) (D.fillDom ×ˢ univ) fun z => D.fieldFormAt β B z.1 (f z.2) := by
  have hO : IsOpen (D.fillDom ×ˢ (univ : Set (Z 0))) := D.isOpen_fillDom.prod isOpen_univ
  have hd : IsScDomain (D.ParSp.prod Z) (D.fillDom ×ˢ univ) := isScDomain_open (X := D.ParSp.prod Z) hO
  have hfst : IsScSmooth (E := D.ParSp.prod Z) (F := D.ParSp) (D.fillDom ×ˢ univ) fun z => z.1 :=
    (D.ParSp.prodFstOp Z).isScSmooth hd
  have H := fillFamily hU
  have key : ∀ {F : ScBanach} {g : D.ParSp 0 → F 0}, IsScSmooth D.fillDom g →
      IsScSmooth (E := D.ParSp.prod Z) (F := F) (D.fillDom ×ˢ univ) fun z => g z.1 := fun hg =>
    IsScSmooth.comp hd D.isScDomain_fillDom hg hfst fun z hz => hz.1
  refine HolAtlas.isScForms_fieldForm (B := B) (σ := D.σ) (β := β) D.centre (Y := D.ParSp.prod Z) hO hd hk2 hk3 hβ
    D.isGluingData.disjointNecks D.deep (a := fun z => z.1.1) (fun n => key (H.smooth_a n))
    (q := fun z => D.incE z.1.2.2) (key H.smooth_q)
    (H.cont_q.comp continuous_fst.continuousOn fun z hz => hz.1) (fun z₀ hz₀ => ?_) (f := fun z => f z.2)
    (fun z _ => hf z.2) hb
  obtain ⟨O, hO, hpO, K, hK, h1⟩ := exists_fieldRange hB hz₀.1
  exact ⟨O ×ˢ univ, hO.prod isOpen_univ, ⟨hpO, mem_univ _⟩, K, hK, fun z hz => h1 z.1 ⟨hz.1.1, hz.2.1⟩⟩

private lemma scForms_two : IsScForms D.A δ D.centre.pos.le D.centre.mono 2 (Y := D.ParSp.prod (D.Fu J)) (D.fillDom ×ˢ univ)
    fun z => D.formOf J z.2 := by
  have hd : IsScDomain (D.ParSp.prod (D.Fu J)) (D.fillDom ×ˢ univ) :=
    isScDomain_open (X := D.ParSp.prod (D.Fu J)) (D.isOpen_fillDom.prod isOpen_univ)
  exact isScForms_form D.centre hd (q := fun z : D.ParSp 0 × D.Fu J 0 => z.2) ((D.ParSp.prodSndOp (D.Fu J)).isScSmooth hd)

private lemma scForms_three : IsScForms D.A (δup δ) (δup_zero δ D.centre.pos.le D.centre.mono) (δup_mono δ D.centre.mono) 3
    (Y := D.ParSp.prod (D.Fu J).shift) (D.fillDom ×ˢ univ) fun z => D.formOf J ((D.Fu J).toBase 1 z.2) := by
  have hd : IsScDomain (D.ParSp.prod (D.Fu J).shift) (D.fillDom ×ˢ univ) :=
    isScDomain_open (X := D.ParSp.prod (D.Fu J).shift) (D.isOpen_fillDom.prod isOpen_univ)
  exact isScForms_form_one D.centre hd (q := fun z : D.ParSp 0 × (D.Fu J).shift 0 => z.2)
    ((D.ParSp.prodSndOp (D.Fu J).shift).isScSmooth hd)

include hβ hU hB in
private lemma exists_fieldChange : ∃ F : D.ParSp 0 × D.Fu J 0 → D.Fu J 0,
    IsScSmooth (E := D.ParSp.prod (D.Fu J)) (D.fillDom ×ˢ univ) F ∧
      ∀ z ∈ D.fillDom ×ˢ (univ : Set (D.Fu J 0)), D.formOf J (F z) = D.fieldFormAt β B z.1 (D.formOf J z.2) := by
  have hO : IsOpen (D.fillDom ×ˢ (univ : Set (D.Fu J 0))) := D.isOpen_fillDom.prod isOpen_univ
  have h := isScForms_fieldFormAt hβ hU hB le_rfl (by norm_num) (D.isForm_formOf J) scForms_two
  exact HolAtlas.isScSmooth_of_blocks (Y := D.ParSp.prod (D.Fu J)) D.centre hO
    (isScDomain_open (X := D.ParSp.prod (D.Fu J)) hO)
    (fun z hz => isForm_fieldFormAt hβ hB hz.1 (D.isForm_formOf J z.2)) h.disc h.neck

open Classical in
/-- **The bounded operators `Θ(p) : F' → F`**, `ξ ↦ ξ'`, for `p` in the domain of the filled section. -/
def fieldChange (p : D.ParSp 0) : D.Fu J 0 →L[ℝ] D.Fu J 0 :=
  if hp : p ∈ D.fillDom then
    { toFun := fun ξ => (exists_fieldChange hβ hU hB).choose (p, ξ)
      map_add' := fun ξ ξ' => D.centre.form_injective (JJ := D.JJ J) (by
        have h := (exists_fieldChange hβ hU hB).choose_spec.2
        refine (h (p, ξ + ξ') ⟨hp, mem_univ _⟩).trans (Eq.trans ?_ (map_add (D.formOf J) _ _).symm)
        rw [h (p, ξ) ⟨hp, mem_univ _⟩, h (p, ξ') ⟨hp, mem_univ _⟩]
        change D.fieldFormAt β B p (D.formOf J (ξ + ξ')) = _
        rw [map_add]
        exact HolAtlas.fieldForm_add _ D.isGluingData.disjointNecks _ _)
      map_smul' := fun c ξ => D.centre.form_injective (JJ := D.JJ J) (by
        have h := (exists_fieldChange hβ hU hB).choose_spec.2
        refine (h (p, c • ξ) ⟨hp, mem_univ _⟩).trans (Eq.trans ?_ (map_smul (D.formOf J) _ _).symm)
        rw [h (p, ξ) ⟨hp, mem_univ _⟩]
        change D.fieldFormAt β B p (D.formOf J (c • ξ)) = _
        rw [map_smul]
        exact HolAtlas.fieldForm_smul _ D.isGluingData.disjointNecks _ _)
      cont := by
        have h1 : ContinuousOn (exists_fieldChange hβ hU hB).choose (D.fillDom ×ˢ univ) :=
          continuousOn_of_isScSmooth (exists_fieldChange hβ hU hB).choose_spec.1
        exact h1.comp_continuous (Continuous.prodMk_right p) fun ξ => ⟨hp, mem_univ _⟩ }
  else 0

/-- **The form of `Θ(p) ξ`.** -/
theorem formOf_fieldChange {p : D.ParSp 0} (hp : p ∈ D.fillDom) (ξ : D.Fu J 0) :
    D.formOf J (fieldChange hβ hU hB p ξ) = D.fieldFormAt β B p (D.formOf J ξ) := by
  rw [fieldChange, dif_pos hp]
  exact (exists_fieldChange hβ hU hB).choose_spec.2 (p, ξ) ⟨hp, mem_univ _⟩

/-- **The operators `Θ(p)` are sc-smooth on the levels `(n, n)` and `(n, n + 1)`.** -/
theorem p1BvFib_fieldChange : P1BvFib D.fillDom (fieldChange hβ hU hB) := by
  refine p1BvFib_of_blocks D.centre D.isOpen_fillDom ?_ ?_
  · have h := isScForms_fieldFormAt hβ hU hB le_rfl (by norm_num) (D.isForm_formOf J) scForms_two
    exact ⟨fun i => (h.disc i).congr fun z hz => by
        rw [← formOf_fieldChange hβ hU hB hz.1]; rfl,
      fun x => (h.neck x).congr fun z hz => by
        rw [← formOf_fieldChange hβ hU hB hz.1]; rfl⟩
  · have h := isScForms_fieldFormAt (Z := (D.Fu J).shift) (f := fun ζ => D.formOf J ((D.Fu J).toBase 1 ζ)) hβ hU hB
      (by norm_num) le_rfl (fun ζ => D.isForm_formOf J _) scForms_three
    exact ⟨fun i => (h.disc i).congr fun z hz => by
        rw [← formOf_fieldChange hβ hU hB hz.1]; rfl,
      fun x => (h.neck x).congr fun z hz => by
        rw [← formOf_fieldChange hβ hU hB hz.1]; rfl⟩

/-- **The first equation**: `⊕̂_a(Θ(p) ξ) = B ∘ ⊕̂_a(ξ)`. -/
theorem hatTotalGlue_fieldChange {p : D.ParSp 0} (hp : p ∈ D.fillDom) (ξ : D.Fu J 0) :
    D.A.hatTotalGlue β p.1 (D.formOf J (fieldChange hβ hU hB p ξ)) =
      D.A.fieldGlue B β p.1 (D.secOf p) (D.A.hatTotalGlue β p.1 (D.formOf J ξ)) := by
  obtain ⟨h1, h2, h3⟩ := field_conditions hβ hB hp
  rw [formOf_fieldChange hβ hU hB hp]
  exact HolAtlas.hatTotalGlue_fieldForm D.centre.smooth (D.centre.nonneg 0) (D.centre.lt 0) (D.centre.secClass_sec _)
    D.centre.sep D.isGluingData.disjointNecks hβ (fun n => (h1 n).1) D.centre.matching h2 h3 (D.isForm_formOf J ξ)

/-- **The second equation**: `⊖̂_a(Θ(p) ξ) = ⊖̂_a(ξ)`. -/
theorem hatAntiGlue_fieldChange {p : D.ParSp 0} (hp : p ∈ D.fillDom) (ξ : D.Fu J 0) {x : nodalPts α.dom}
    (hx : p.1 (nodeOf x) ≠ 0) (r : ℝ × ℝ) :
    D.A.hatAntiGlue β p.1 (D.formOf J (fieldChange hβ hU hB p ξ)) x r =
      D.A.hatAntiGlue β p.1 (D.formOf J ξ) x r := by
  obtain ⟨h1, h2, h3⟩ := field_conditions hβ hB hp
  rw [formOf_fieldChange hβ hU hB hp]
  exact HolAtlas.hatAntiGlue_fieldForm D.centre.smooth (D.centre.nonneg 0) (D.centre.lt 0) (D.centre.secClass_sec _)
    D.centre.sep D.isGluingData.disjointNecks hβ (fun n => (h1 n).1) D.centre.matching h2 h3 (D.isForm_formOf J ξ)
    D.deep h1 hx r

/-- `Θ(p) ξ` is determined by the two equations. -/
theorem eq_fieldChange {p : D.ParSp 0} (hp : p ∈ D.fillDom) {ξ : D.Fu J 0} {ξ' : D.Fu J 0}
    (h1 : D.A.hatTotalGlue β p.1 (D.formOf J ξ') =
      D.A.fieldGlue B β p.1 (D.secOf p) (D.A.hatTotalGlue β p.1 (D.formOf J ξ)))
    (h2 : ∀ x, p.1 (nodeOf x) ≠ 0 → ∀ r, D.A.hatAntiGlue β p.1 (D.formOf J ξ') x r =
      D.A.hatAntiGlue β p.1 (D.formOf J ξ) x r) : ξ' = fieldChange hβ hU hB p ξ :=
  D.centre.form_injective (HolAtlas.eq_of_hatGlue D.centre.smooth D.isGluingData.disjointNecks hβ D.deep
    (HolAtlas.smallFor_of_lt hp.2) (D.isForm_formOf J _) (D.isForm_formOf J _)
    (h1.trans (hatTotalGlue_fieldChange hβ hU hB hp ξ).symm)
    fun x hx r => (h2 x hx r).trans (hatAntiGlue_fieldChange hβ hU hB hp ξ hx r).symm)

/-- **The operators commute with the projections `ρ_a`** of the forms. -/
theorem projForm_fieldChange {p : D.ParSp 0} (hp : p ∈ D.fillDom) (ξ : D.Fu J 0) :
    D.A.projForm (D.JJ J) β p.1 (D.formOf J (fieldChange hβ hU hB p ξ)) =
      D.fieldFormAt β B p (D.A.projForm (D.JJ J) β p.1 (D.formOf J ξ)) := by
  obtain ⟨h1, h2, h3⟩ := field_conditions hβ hB hp
  rw [formOf_fieldChange hβ hU hB hp]
  exact HolAtlas.projForm_fieldForm_comm D.centre.smooth (D.centre.nonneg 0) (D.centre.lt 0) (D.centre.secClass_sec _)
    D.centre.sep D.isGluingData.disjointNecks hβ D.centre.matching h2 h3 D.deep h1 (D.isForm_formOf J ξ)

/-- `ρ_a ξ = ξ` implies `ρ_a Θ(p) ξ = Θ(p) ξ`. -/
theorem projForm_fieldChange_eq_self {p : D.ParSp 0} (hp : p ∈ D.fillDom) {ξ : D.Fu J 0}
    (h : D.A.projForm (D.JJ J) β p.1 (D.formOf J ξ) = D.formOf J ξ) :
    D.A.projForm (D.JJ J) β p.1 (D.formOf J (fieldChange hβ hU hB p ξ)) = D.formOf J (fieldChange hβ hU hB p ξ) := by
  rw [projForm_fieldChange hβ hU hB hp, h, formOf_fieldChange hβ hU hB hp]

end GoodData

/-! ## 7. The forms `Ξ` for a family `Γ` -/

open SmallDiskStructure (agreesOn_j contMDiff_gluedMap_of pullForm_shiftForm)

namespace GoodData

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} {D : GoodData α} {o : NodeOrder α.dom}
  {β : ℝ → ℝ} {hβ : IsCutoff β} (hT : SmallDiskStructure.TorusConstituents α.dom) (q : D.params o hβ)

/-- **The form `⊕̂_a(ξ) ∘ δ(a, v)`** over `S_a`, along the map `⊕_a u`, for `q = (a, v, η)`. -/
def shiftedGlue (w : D.Fu J 0) : Form E (fam hT q).dom :=
  SmallDiskStructure.glueFormShift (a := gl q) (ComplexAlong.of (X := D.𝒟.glue (gl q) α.dom.j agreesOn_j) J
    (contMDiff_gluedMap_of D.isGluingData hβ D.centre.smooth)) (agreesOn_str q) (D.formOf J w)

/-- **The form (3.9) of the lifted family for the family `Γ`**: for `q = (a, v, η)`

  `Ξ_Γ(q, ξ)(z) = Γ[⊕_a exp_u(η)(z), ⊕_a u(z)] ∘ ⊕̂_a(ξ)(z) ∘ δ(a, v)(z)`,  `⊕_a exp_u(η) = exp_{⊕_a u}(⊕_a η)`,

along the map of the stable map `α_q`. -/
def liftFormOf (Θ : ComplexTrivialization J D.L) (w : D.Fu J 0) : Form E (fam hT q).dom :=
  fun z => (Θ.Γ (gluedVec q z)).comp (shiftedGlue hT q w z)

/-- For the family `Γ` of this project it is the form `Ξ` of the lifted families. -/
theorem liftFormOf_standard (w : D.Fu J 0) :
    liftFormOf hT q (ComplexTrivialization.standard J D.L) w = liftForm hT q w := rfl

/-- `⊕̂_a(ξ) ∘ δ(v)` on `S°`. -/
theorem pullForm_shiftedGlue (w : D.Fu J 0) {p : α.dom.S} (hp : p ∈ D.𝒟.dom (gl q).toPlumbing) :
    D.𝒟.pullForm (gl q).toPlumbing (shiftedGlue hT q w) p =
      (D.𝒟.pullForm (gl q).toPlumbing (gluedOf q w) p).comp (shiftJ α.dom.j (str q) p) :=
  pullForm_shiftForm (hκ := agreesOn_str q) (gluedOf q w) hp

/-- **Formula (3.9) on `S°`**: `Ξ_Γ(q, ξ) = Γ ∘ ⊕̂_a(ξ) ∘ δ(v)`. -/
theorem pullForm_liftFormOf (Θ : ComplexTrivialization J D.L) (w : D.Fu J 0) {p : α.dom.S}
    (hp : p ∈ D.𝒟.dom (gl q).toPlumbing) : D.𝒟.pullForm (gl q).toPlumbing (liftFormOf hT q Θ w) p =
      (Θ.Γ (gluedVec q (D.𝒟.proj (gl q).toPlumbing p))).comp
        ((D.𝒟.pullForm (gl q).toPlumbing (gluedOf q w) p).comp (shiftJ α.dom.j (str q) p)) := by
  ext v
  exact congrArg (fun T : E2 →L[ℝ] E => Θ.Γ (gluedVec q (D.𝒟.proj (gl q).toPlumbing p)) (T v)) (pullForm_shiftedGlue hT q w hp)

variable {B : TangentField J} (hU : D.IsShort J) (hB : D.IsShortIn B.dom)

/-- **The forms `⊕̂_a` over `S°`**: `⊕̂_a(Θ(q) ξ) = B ∘ ⊕̂_a(ξ)`. -/
theorem pullForm_gluedOf_fieldChange (w : D.Fu J 0) {p : α.dom.S} (hp : p ∈ D.𝒟.dom (gl q).toPlumbing) (v : E2) :
    D.𝒟.pullForm (gl q).toPlumbing (gluedOf q (fieldChange hβ hU hB q.1 w)) p v =
      B.map (gluedVec q (D.𝒟.proj (gl q).toPlumbing p)) (D.𝒟.pullForm (gl q).toPlumbing (gluedOf q w) p v) := by
  have hq := mem_fillDom q
  have h := D.isGluingData
  have hu := D.centre.smooth
  have hcs : IsContSection α.u (D.secOf q.1) := D.isContSection_sec _
  have hm := D.isMatching_sec q.1.2.2
  have key : ∀ (I : AlmostComplexStructure E Q) (w : D.Fu I 0),
      D.𝒟.pullForm (gl q).toPlumbing (gluedOf q w) p = SmallDiskStructure.preForm
        (ComplexAlong.of (X := D.𝒟.glue (gl q) α.dom.j agreesOn_j) I (contMDiff_gluedMap_of h hβ hu))
          (D.A.hatTotalGlue β (gl q).1 (D.formOf I w)) p := fun I w =>
    SmallDiskStructure.pullForm_descForm (HolAtlas.isGluedForm_hatTotalGlue hβ h.disjointNecks (gl q).2 hu D.centre.sep
      (D.isForm_formOf I w)) hp
  have hg : D.A.hatTotalGlue β (gl q).1 (D.formOf J (fieldChange hβ hU hB q.1 w)) =
      D.A.fieldGlue B β (gl q).1 (D.secOf q.1) (D.A.hatTotalGlue β (gl q).1 (D.formOf J w)) :=
    hatTotalGlue_fieldChange hβ hU hB hq w
  rw [key, key, hg]
  rcases SmallDiskStructure.core_or_disk (a := gl q) h p with hc | ⟨x, h0, hx⟩
  · have hv : gluedVec q (D.𝒟.proj (gl q).toPlumbing p) = vecAt α.u (D.secOf q.1) p :=
      SmallDiskStructure.vec_glueSection_core h hβ hu hcs hm hc
    rw [SmallDiskStructure.preForm_core h hc, SmallDiskStructure.preForm_core h hc, HolAtlas.fieldGlue_core _ hc, hv]
    rfl
  · have hr := SmallDiskStructure.relAt_of_mem_dom hp h0 hx
    have h1 := hr.logE_pos
    have h2 := hr.logE_lt
    set r := logE (D.𝒟.chart x p) with hrdef
    have hpq : D.A.neckPt x r = p := by
      rw [h.neckPt_eq, expPolar_logE hr.chart_ne_zero, SmallDiskStructure.pt_chart hx.1]
    have hx0 : (gl q).1 (nodeOf x) ≠ 0 := SmallDiskStructure.at_ne_zero_iff.1 h0
    have hsrc := SmallDiskStructure.gluedMap_mem_source h hβ h0 hp hx
    set y := D.𝒟.gluedMap (gl q).toPlumbing β D.A.neckQ α.u (D.𝒟.proj (gl q).toPlumbing p) with hy
    set b : E := D.𝒟.glueSection (E := E) D.A β (gl q) (D.secOf q.1) (D.𝒟.proj (gl q).toPlumbing p) with hb
    have hyU : D.A.neckQ x y = D.A.glueU β (gl q).1 x r := by
      have := SmallDiskStructure.chart_gluedMap_neckPt (u := α.u) h hβ h0 h1 h2; rwa [hpq] at this
    have hbH : rd (D.A.neckQ x) y b = D.A.glueH β (gl q).1 (D.secOf q.1) x r := by
      have := SmallDiskStructure.rd_glueSection_neckPt h hβ hu.continuous hcs hm h0 h1 h2; rwa [hpq] at this
    rw [SmallDiskStructure.preForm_of_mem h0 hx, SmallDiskStructure.preForm_of_mem h0 hx, antiExt_apply, antiExt_apply,
      HolAtlas.fieldGlue_neck _ hx0 ⟨h1.le, h2.le⟩]
    set c : E := (D.A.hatTotalGlue β (gl q).1 (D.formOf J w)).2 x r
    have e1 : B.read (D.A.neckQ x) (D.A.glueU β (gl q).1 x r, D.A.glueH β (gl q).1 (D.secOf q.1) x r) c =
        rd (D.A.neckQ x) y (B.map ⟨y, b⟩ (rdInv (D.A.neckQ x) y c)) := by
      rw [← hyU, ← hbH, ← B.read_rd (D.A.neckQ_mem x) hsrc, rd_rdInv (D.A.neckQ_mem x) hsrc]
    rw [e1, rdInv_rd (D.A.neckQ_mem x) hsrc, cmat_apply, cmat_apply]
    set e : E := rdInv (D.A.neckQ x) y c
    change _ • B.map ⟨y, b⟩ e - _ • J.J y (B.map ⟨y, b⟩ e) = B.map ⟨y, b⟩ (_ • e - _ • J.J y e)
    rw [map_sub, map_smul, map_smul]
    exact congrArg (fun z => _ - _ • z) (B.comm ⟨y, b⟩ (hB.gluedVec_mem q _) e).symm

/-- `Θ(q)` maps the fibre of `K̂` over `q` into itself. -/
theorem fieldChange_mem {w : D.Fu J 0} (hw : w ∈ hatFibre J q 0) : fieldChange hβ hU hB q.1 w ∈ hatFibre J q 0 := by
  rw [mem_hatFibre_zero, mem_hatTotal_iff] at hw ⊢
  exact ⟨q.2, projForm_fieldChange_eq_self hβ hU hB (mem_fillDom q) hw.2⟩

include hU in
/-- The form `⊕̂_a(ξ) ∘ δ(a, v)` vanishes at the nodal points of `S_a`. -/
lemma shiftedGlue_node {w : D.Fu J 0} (hw : w ∈ hatFibre J q 0) {z : (fam hT q).dom.S} (hz : z ∈ nodalPts (fam hT q).dom) :
    shiftedGlue hT q w z = 0 := by
  have h1 : liftForm hT q w z = 0 := (liftFibre hT hU q ⟨_, hw⟩).2.2.1 z hz
  have h2 := (isShortIn_standard.2 hU).gluedVec_mem q z
  ext1 v
  have h3 := (ComplexTrivialization.standard J D.L).inverse_Γ h2 (shiftedGlue hT q w z v)
  have h4 : (ComplexTrivialization.standard J D.L).Γ (gluedVec q z) (shiftedGlue hT q w z v) = 0 :=
    congrArg (fun T : E2 →L[ℝ] E => T v) h1
  rw [h4, map_zero] at h3
  exact h3.symm

/-- **The forms over `S_a`**: `⊕̂_a(Θ(q) ξ) ∘ δ = B(⊕_a u, ⊕_a η) ∘ ⊕̂_a(ξ) ∘ δ`, at all points of `S_a`. -/
theorem shiftedGlue_fieldChange {w : D.Fu J 0} (hw : w ∈ hatFibre J q 0) (z : (fam hT q).dom.S) :
    shiftedGlue hT q (fieldChange hβ hU hB q.1 w) z = (B.map (gluedVec q z)).comp (shiftedGlue hT q w z) := by
  by_cases hz : z ∈ nodalPts (fam hT q).dom
  · rw [shiftedGlue_node hT q hU hw hz, shiftedGlue_node hT q hU (fieldChange_mem q hU hB hw) hz, ContinuousLinearMap.comp_zero]
  · obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := D.𝒟.plumb (gl q).toPlumbing) z
    ext v
    obtain ⟨v, rfl⟩ := (GluingRel.mfderiv_proj_bijective (G := D.𝒟.plumb (gl q).toPlumbing) hp).2 v
    have h1 := fun w : D.Fu J 0 => congrArg (fun T : E2 →L[ℝ] E => T v) (pullForm_shiftedGlue hT q w hp)
    have h2 := pullForm_gluedOf_fieldChange q hU hB w hp (shiftJ α.dom.j (str q) p v)
    have h3 := (h1 (fieldChange hβ hU hB q.1 w)).trans (h2.trans
      (congrArg (fun e : E => B.map (gluedVec q (D.𝒟.proj (gl q).toPlumbing p)) e) (h1 w).symm))
    exact h3

variable (Θ Θ' : ComplexTrivialization J D.L)

/-- **`Ξ_{Γ'}(q, Θ(q) ξ) = Ξ_Γ(q, ξ)`** for the operators `Θ(q)` of the field `Γ'⁻¹ ∘ Γ`. -/
theorem liftFormOf_fieldChange (hB : D.IsShortIn (Θ.change Θ').dom) {w : D.Fu J 0} (hw : w ∈ hatFibre J q 0) :
    liftFormOf hT q Θ' (fieldChange hβ hU hB q.1 w) = liftFormOf hT q Θ w := by
  funext z
  ext1 v
  have h := shiftedGlue_fieldChange hT q hU hB hw z
  change Θ'.Γ (gluedVec q z) (shiftedGlue hT q (fieldChange hβ hU hB q.1 w) z v) = Θ.Γ (gluedVec q z) (shiftedGlue hT q w z v)
  rw [h]
  exact Θ.Γ_change Θ' (hB.gluedVec_mem q z) _

variable {Θ}

include hU in
/-- `ξ ∈ F` is determined by `ρ_a ξ = ξ` and `Ξ_Γ(q, ξ)`. -/
theorem eq_of_liftFormOf (hΘ : D.IsShortIn Θ.units) {w₁ w₂ : D.Fu J 0} (h₁ : w₁ ∈ hatFibre J q 0) (h₂ : w₂ ∈ hatFibre J q 0)
    (h : liftFormOf hT q Θ w₁ = liftFormOf hT q Θ w₂) : w₁ = w₂ := by
  refine eq_of_liftForm hT hU q h₁ h₂ ?_
  funext z; ext1 v
  have h1 : Θ.Γ (gluedVec q z) (shiftedGlue hT q w₁ z v) = Θ.Γ (gluedVec q z) (shiftedGlue hT q w₂ z v) :=
    congrArg (fun ξ : Form E (fam hT q).dom => ξ z v) h
  have hz := hΘ.gluedVec_mem q z
  have h2 : (shiftedGlue hT q w₁ z v : E) = shiftedGlue hT q w₂ z v := (Θ.inverse_Γ hz _).symm.trans
    ((congrArg (fun e : E => (Ring.inverse (Θ.Γ (gluedVec q z)) : E →L[ℝ] E) e) h1).trans (Θ.inverse_Γ hz _))
  exact congrArg (fun e : E => (ComplexTrivialization.standard J D.L).Γ (gluedVec q z) e) h2

/-- The operator `Θ(q)` on the fibre of `K̂` over `q`. -/
def fieldChangeFibre : hatFibre J q 0 →ₗ[ℝ] hatFibre J q 0 :=
  LinearMap.restrict ((fieldChange hβ hU hB q.1).toLinearMap) fun _ hw => fieldChange_mem q hU hB hw

include hU in
/-- The family `Γ` and the family of this project are both defined at the vectors `(⊕_a u, ⊕_a η)`. -/
lemma isShortIn_change_standard (hΘ : D.IsShortIn Θ.units) :
    D.IsShortIn (Θ.change (ComplexTrivialization.standard J D.L)).dom := hΘ.inter (isShortIn_standard.2 hU)

lemma liftFibre_fieldChange (hΘ : D.IsShortIn Θ.units) (w : hatFibre J q 0) :
    (liftFibre hT hU q (fieldChangeFibre q hU (isShortIn_change_standard hU hΘ) w)).1 = liftFormOf hT q Θ w.1 :=
  liftFormOf_fieldChange hT q hU Θ _ (isShortIn_change_standard hU hΘ) w.2

/-- **The lifted family for `Γ` is a linear bijection on the fibres**: `ξ ↦ Ξ_Γ(q, ξ)` maps the fibre of `K̂` over `q` onto the fibre
of `W` over the stable map `α_q`. -/
def liftFibreOf (hΘ : D.IsShortIn Θ.units) : hatFibre J q 0 ≃ₗ[ℝ] (fam hT q).fibre J D.centre.pos.le :=
  LinearEquiv.ofBijective
    ((liftFibre hT hU q).toLinearMap.comp (fieldChangeFibre q hU (isShortIn_change_standard hU hΘ)))
    ⟨fun w w' h => Subtype.ext (eq_of_liftFormOf hT q hU hΘ w.2 w'.2
      ((liftFibre_fieldChange hT q hU hΘ w).symm.trans ((congrArg Subtype.val h).trans (liftFibre_fieldChange hT q hU hΘ w')))),
    fun ζ => by
      have hB : D.IsShortIn ((ComplexTrivialization.standard J D.L).change Θ).dom := (isShortIn_standard.2 hU).inter hΘ
      let w := (liftFibre hT hU q).symm ζ
      refine ⟨⟨_, fieldChange_mem q hU hB w.2⟩, Subtype.ext ?_⟩
      refine (liftFibre_fieldChange hT q hU hΘ _).trans ((liftFormOf_fieldChange hT q hU _ Θ hB w.2).trans ?_)
      exact congrArg Subtype.val ((liftFibre hT hU q).apply_symm_apply ζ)⟩

theorem liftFibreOf_apply (hΘ : D.IsShortIn Θ.units) (w : hatFibre J q 0) :
    (liftFibreOf hT q hU hΘ w).1 = liftFormOf hT q Θ w.1 := liftFibre_fieldChange hT q hU hΘ w

section Action

variable {q} (g : StableMap.Iso α α) {q' : D.params o hβ} (h : q' = g • q)

/-- The vectors `(⊕_a u, ⊕_a η)` for `g ∗ q` and for `q` correspond under the isomorphism `g_a : α_q → α_{g ∗ q}`. -/
theorem gluedVec_famIso (z : (fam hT q).dom.S) : gluedVec q' ((famIso hT g h).φ.φ z) = gluedVec q z := by
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := D.𝒟.plumb (gl q).toPlumbing) z
  have h1 : (famIso hT g h).φ.φ ((D.𝒟.plumb (gl q).toPlumbing).proj p) = D.𝒟.proj (gl q').toPlumbing (g.φ.φ p) :=
    famIso_proj hT g h hp
  refine (congrArg (gluedVec q') h1).trans (Bundle.TotalSpace.ext ?_ (heq_of_eq ?_))
  · exact SmallDiskStructure.gluedMap_proj_iso D.isGluingData D.isGluingData hβ (D.mapsDisks g) (D.neckMap g)
      (transports_gl g h) hp
  · exact SmallDiskStructure.glueSection_glueCIso D.isGluingData D.isGluingData hβ (D.mapsDisks g) (D.neckMap g)
      (transports_gl g h) D.centre.smooth.continuous D.centre.smooth.continuous (D.isContSection_sec _) (D.isMatching_sec _)
      (D.isContSection_sec _) (D.isMatching_sec _) (secOf_smul_apply g h) hp

include hU in
/-- **`Ξ_Γ(g ∗ (q, ξ)) ∘ Tg_a = Ξ_Γ(q, ξ)`** (p. 94). -/
theorem pullbackForm_liftFormOf (w : D.Fu J 0) :
    (famIso hT g h).φ.pullbackForm (liftFormOf hT q' Θ (D.actF J g 0 w)) = liftFormOf hT q Θ w := by
  funext z; ext1 v
  let Θ₀ := ComplexTrivialization.standard J D.L
  have hz := (isShortIn_standard.2 hU).gluedVec_mem q z
  have hv := gluedVec_famIso hT g h z
  have h1 : Θ₀.Γ (gluedVec q' ((famIso hT g h).φ.φ z))
      (shiftedGlue hT q' (D.actF J g 0 w) ((famIso hT g h).φ.φ z) ((famIso hT g h).φ.T z v)) =
        Θ₀.Γ (gluedVec q z) (shiftedGlue hT q w z v) :=
    congrArg (fun ξ : Form E (fam hT q).dom => ξ z v) (pullbackForm_liftForm hT g h w)
  change Θ.Γ (gluedVec q' ((famIso hT g h).φ.φ z))
      (shiftedGlue hT q' (D.actF J g 0 w) ((famIso hT g h).φ.φ z) ((famIso hT g h).φ.T z v)) =
        Θ.Γ (gluedVec q z) (shiftedGlue hT q w z v)
  rw [hv] at h1 ⊢
  exact congrArg (fun e : E => Θ.Γ (gluedVec q z) e) ((Θ₀.inverse_Γ hz _).symm.trans
    ((congrArg (fun e : E => (Ring.inverse (Θ₀.Γ (gluedVec q z)) : E →L[ℝ] E) e) h1).trans (Θ₀.inverse_Γ hz _)))

end Action

end GoodData

/-! ## 8. The isomorphism of the strong bundles -/

namespace GoodData

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} {D : GoodData α} {o : NodeOrder α.dom}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {hT : SmallDiskStructure.TorusConstituents α.dom} (hU : D.IsShort J)
  {Θ Θ' : ComplexTrivialization J D.L} (hΘ : D.IsShortIn Θ.units) (hΘ' : D.IsShortIn Θ'.units)

include hT in
/-- The operators for `(Γ, Γ')` and `(Γ', Γ)` are inverse to each other on the fibres. -/
lemma fieldChange_symm (q : D.params o hβ) {w : D.Fu J 0} (hw : w ∈ hatFibre J q 0) :
    fieldChange hβ hU (show D.IsShortIn (Θ'.change Θ).dom from hΘ'.inter hΘ) q.1
      (fieldChange hβ hU (show D.IsShortIn (Θ.change Θ').dom from hΘ.inter hΘ') q.1 w) = w := by
  have h1 := fieldChange_mem q hU (show D.IsShortIn (Θ.change Θ').dom from hΘ.inter hΘ') hw
  refine eq_of_liftFormOf hT q hU hΘ (fieldChange_mem q hU _ h1) hw ?_
  exact (liftFormOf_fieldChange hT q hU Θ' Θ _ h1).trans (liftFormOf_fieldChange hT q hU Θ Θ' _ hw)

include hU in
/-- The forms `Ξ_Γ(q, ξ)` with `ρ_a ξ = ξ` belong to the fibre of `W` over `α_q`. -/
theorem liftFormOf_mem (q : D.params o hβ) (hΘ : D.IsShortIn Θ.units) {w : D.Fu J 0} (hw : w ∈ hatFibre J q 0) :
    liftFormOf hT q Θ w ∈ (fam hT q).fibre J D.centre.pos.le := by
  rw [← liftFibreOf_apply hT q hU hΘ ⟨w, hw⟩]
  exact (liftFibreOf hT q hU hΘ ⟨w, hw⟩).2

include hT in
/-- `Θ(g ∗ q)(ξ ∘ Tg⁻¹) = (Θ(q) ξ) ∘ Tg⁻¹`. -/
lemma fieldChange_actF (g : StableMap.Iso α α) (q : D.params o hβ) {w : D.Fu J 0} (hw : w ∈ hatFibre J q 0) :
    fieldChange hβ hU (show D.IsShortIn (Θ.change Θ').dom from hΘ.inter hΘ') (g • q).1 (D.actF J g 0 w) =
      D.actF J g 0 (fieldChange hβ hU (show D.IsShortIn (Θ.change Θ').dom from hΘ.inter hΘ') q.1 w) := by
  have hB : D.IsShortIn (Θ.change Θ').dom := hΘ.inter hΘ'
  have hact : ∀ {v : D.Fu J 0}, v ∈ hatFibre J q 0 → D.actF J g 0 v ∈ hatFibre J (g • q) 0 := fun {v} hv =>
    mem_hatFibre_zero.2 (act_mem_hatTotal (x := (q.1, v)) g (mem_hatFibre_zero.1 hv))
  have h1 := fieldChange_mem q hU hB hw
  have h2 := fieldChange_mem (g • q) hU hB (hact hw)
  refine eq_of_liftFormOf hT (g • q) hU hΘ' h2 (hact h1) ?_
  let φ := famIso hT g (rfl : g • q = g • q)
  have h3 : φ.φ.pullbackForm (liftFormOf hT (g • q) Θ' (fieldChange hβ hU hB (g • q).1 (D.actF J g 0 w))) =
      φ.φ.pullbackForm (liftFormOf hT (g • q) Θ' (D.actF J g 0 (fieldChange hβ hU hB q.1 w))) := by
    rw [liftFormOf_fieldChange hT (g • q) hU Θ Θ' hB (hact hw)]
    exact (pullbackForm_liftFormOf hT hU g rfl w).trans ((liftFormOf_fieldChange hT q hU Θ Θ' hB hw).symm.trans
      (pullbackForm_liftFormOf hT hU g rfl _).symm)
  exact congrArg Subtype.val ((φ.fibreEquiv J D.centre.pos.le).injective (a₁ := ⟨_, liftFormOf_mem hU (g • q) hΘ' h2⟩)
    (a₂ := ⟨_, liftFormOf_mem hU (g • q) hΘ' (hact h1)⟩) (Subtype.ext h3))

namespace UniformizingDomain

variable [T2Space Q] (V : D.UniformizingDomain o hβ hT)

/-- **The linear map of the fibres `L(q)`**, `ξ ↦ ξ'` with `Ξ_{Γ'}(q, ξ') = Ξ_Γ(q, ξ)`. -/
def transportFibre (q : V.Space) : (V.bundleData J).rep.L q →ₗ[ℝ] (V.bundleData J).rep.L q :=
  (V.fibreRead J q).symm.toLinearMap.comp
    ((fieldChangeFibre (par q) hU (show D.IsShortIn (Θ.change Θ').dom from hΘ.inter hΘ')).comp (V.fibreRead J q).toLinearMap)

/-- **`Ξ_{Γ'}(q, ξ') = Ξ_Γ(q, ξ)`** at all points of the glued noded surface `S_a`, `q = (a, v, η)`. -/
theorem liftFormOf_transportFibre (q : V.Space) (ξ : (V.bundleData J).rep.L q) :
    liftFormOf hT (par q) Θ' (V.transportFibre hU hΘ hΘ' q ξ).1.down = liftFormOf hT (par q) Θ ξ.1.down :=
  liftFormOf_fieldChange hT (par q) hU Θ Θ' (hΘ.inter hΘ') (V.fibreRead J q ξ).2

/-- **The map `(q, ξ) ↦ (q, ξ')`** of the total space of `K̂ → O`. -/
def transportMap (k : (V.bundleData J).K) : (V.bundleData J).K :=
  (V.bundleData J).lift ((V.bundleData J).p k)
    (V.transportFibre hU hΘ hΘ' ((V.bundleData J).p k) ((V.bundleData J).fiber _ ⟨k, rfl⟩))

lemma transportMap_down (k : V.Total J) : ((show V.Total J from V.transportMap hU hΘ hΘ' k).down.1 : D.ParSp 0 × D.Fu J 0) =
    (k.down.1.1, fieldChange hβ hU (show D.IsShortIn (Θ.change Θ').dom from hΘ.inter hΘ') k.down.1.1 k.down.1.2) := rfl

/-- The image of the point of the total space with the coordinate `ξ ∈ L(q)`. -/
theorem transportMap_lift (q : V.Space) (ξ : (V.bundleData J).rep.L q) :
    V.transportMap hU hΘ hΘ' ((V.bundleData J).lift q ξ) = (V.bundleData J).lift q (V.transportFibre hU hΘ hΘ' q ξ) := by
  have key : ∀ (k : (V.bundleData J).K) (h : (V.bundleData J).p k = q), V.transportMap hU hΘ hΘ' k =
      (V.bundleData J).lift q (V.transportFibre hU hΘ hΘ' q ((V.bundleData J).fiber q ⟨k, h⟩)) := by
    rintro k rfl; rfl
  refine (key _ ((V.bundleData J).p_lift q ξ)).trans ?_
  have e : (V.bundleData J).fiber q ⟨(V.bundleData J).lift q ξ, (V.bundleData J).p_lift q ξ⟩ = ξ :=
    Subtype.ext (((V.bundleData J).fiber_of_eq _ _).trans ((V.bundleData J).ι_lift q ξ))
  exact congrArg (fun w => (V.bundleData J).lift q (V.transportFibre hU hΘ hΘ' q w)) e

/-- The map is a strong bundle map over the identity. -/
theorem isStrongBundleMap_transportMap :
    (V.bundleData J).B.IsStrongBundleMap (V.bundleData J).B id (V.transportMap hU hΘ hΘ') :=
  isStrongBundleMap_of_fibreMapsOn V.isScRetract ⟨0, V.zero_mem_dom⟩ (V.bundleBase J)
    V.isScRetract ⟨0, V.zero_mem_dom⟩ (V.bundleBase J) MPolyfold.isScSmoothMap_id D.isOpen_fillDom
    (fun p hp => mem_fillDom ⟨p, hp.1⟩) (p1BvFib_fieldChange hβ hU (hΘ.inter hΘ')) (V.transportMap_down hU hΘ hΘ')

lemma transportMap_symm (k : (V.bundleData J).K) :
    V.transportMap hU hΘ' hΘ (V.transportMap hU hΘ hΘ' k) = k := by
  have hw : (show V.Total J from k).down.1.2 ∈ hatFibre J (par (V.proj J k)) 0 :=
    (formFam_apply_iff (V.proj J k) _).1 (show V.Total J from k).down.2.2
  refine ULift.ext _ _ (Subtype.ext ?_)
  exact Prod.ext rfl (fieldChange_symm (hT := hT) hU hΘ hΘ' (par (V.proj J k)) hw)

/-- **The map is a strong bundle isomorphism** over the identity of `O`. -/
theorem isStrongBundleIso_transportMap : (V.bundleData J).B.IsStrongBundleIso (V.bundleData J).B id
    (V.transportMap hU hΘ hΘ') id (V.transportMap hU hΘ' hΘ) :=
  ⟨V.isStrongBundleMap_transportMap hU hΘ hΘ', V.isStrongBundleMap_transportMap hU hΘ' hΘ, V.transportMap_symm hU hΘ hΘ',
    V.transportMap_symm hU hΘ' hΘ⟩

/-- The map commutes with the action `g ∗ (q, ξ) = (g ∗ q, ξ ∘ Tg⁻¹)`. -/
theorem transportMap_smul (g : V.Grp) (k : (V.bundleData J).K) :
    V.transportMap hU hΘ hΘ' ((V.bundleData J).actK.toSMul.smul g k) =
      (V.bundleData J).actK.toSMul.smul g (V.transportMap hU hΘ hΘ' k) := by
  have hw : (show V.Total J from k).down.1.2 ∈ hatFibre J (par (V.proj J k)) 0 :=
    (formFam_apply_iff (V.proj J k) _).1 (show V.Total J from k).down.2.2
  refine ULift.ext _ _ (Subtype.ext ?_)
  exact Prod.ext rfl (fieldChange_actF (hT := hT) hU hΘ hΘ' g.down (par (V.proj J k)) hw)

/-! ## 9. The Cauchy–Riemann section -/

/-- **The value of the Cauchy–Riemann section `∂̄_J` in the lifted family for `Γ`**: the element `ξ` of the fibre `L(q)` with
`Ξ_Γ(q, ξ) = ∂̄_J(α_q)`, see `GoodData.UniformizingDomain.liftFormOf_crValOf`. -/
def crValOf (q : V.Space) : (V.bundleData J).rep.L q :=
  V.transportFibre hU (isShortIn_standard.2 hU) hΘ q (V.crVal hU q)

/-- **`Ξ_Γ(q, ξ) = ∂̄_J(α_q)`**. -/
theorem liftFormOf_crValOf (q : V.Space) :
    liftFormOf hT (par q) Θ (V.crValOf hU hΘ q).1.down = stableCR J (fam hT (par q)) :=
  (V.liftFormOf_transportFibre hU (isShortIn_standard.2 hU) hΘ q _).trans (liftForm_fill hT hU (par q))

include hU hΘ in
/-- An element of `L(q)` is determined by its form. -/
theorem ext_liftFormOf {q : V.Space} {ξ₁ ξ₂ : (V.bundleData J).rep.L q}
    (h : liftFormOf hT (par q) Θ ξ₁.1.down = liftFormOf hT (par q) Θ ξ₂.1.down) : ξ₁ = ξ₂ :=
  Subtype.ext (ULift.ext _ _ (eq_of_liftFormOf hT (par q) hU hΘ (V.fibreRead J q ξ₁).2 (V.fibreRead J q ξ₂).2 h))

/-- The condition determines the value. -/
theorem eq_crValOf {q : V.Space} {ξ : (V.bundleData J).rep.L q}
    (h : liftFormOf hT (par q) Θ ξ.1.down = stableCR J (fam hT (par q))) : ξ = V.crValOf hU hΘ q :=
  V.ext_liftFormOf hU hΘ (h.trans (V.liftFormOf_crValOf hU hΘ q).symm)

/-- For the family `Γ` of this project it is the value `UniformizingDomain.crVal`. -/
theorem crValOf_standard (q : V.Space) : V.crValOf hU (isShortIn_standard.2 hU) q = V.crVal hU q :=
  (V.eq_crValOf hU (isShortIn_standard.2 hU) (ξ := V.crVal hU q) (liftForm_fill hT hU (par q))).symm

/-- **The map carries `∂̄_J` to `∂̄_J`.** -/
theorem transportMap_crValOf (q : V.Space) : V.transportMap hU hΘ hΘ' ((V.bundleData J).lift q (V.crValOf hU hΘ q)) =
    (V.bundleData J).lift q (V.crValOf hU hΘ' q) := by
  rw [V.transportMap_lift hU hΘ hΘ' q]
  exact congrArg _ (V.eq_crValOf hU hΘ' ((V.liftFormOf_transportFibre hU hΘ hΘ' q _).trans (V.liftFormOf_crValOf hU hΘ q)))

end UniformizingDomain

end GoodData
/-! ## 10. The comparison of the lifted families -/

namespace GoodData

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} {D : GoodData α} {o : NodeOrder α.dom}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {hT : SmallDiskStructure.TorusConstituents α.dom}

section Restrict

variable (D) (U' : Set (D.centre.sections 0)) (ho : IsOpen U') (h0 : 0 ∈ U') (hs : U' ⊆ D.U)
  (hi : ∀ g : StableMap.Iso α α, ∀ v ∈ U', D.centre.act g 0 v ∈ U')

variable {D} in
lemma IsShortIn.restrict {Ω : Set (TangentBundle 𝓘(ℝ, E) Q)} (h : D.IsShortIn Ω) :
    (D.restrict U' ho h0 hs hi).IsShortIn Ω :=
  let ⟨ε, h1, h2⟩ := h; ⟨ε, h1, fun v hv => h2 v (hs hv)⟩

/-- The set (3.1) for `U'` consists of the points `(a, v, η)` of the set for `U` with `η ∈ U'`. -/
lemma mem_params_restrict {p : D.ParSp 0} : p ∈ (D.restrict U' ho h0 hs hi).params o hβ ↔
    p ∈ D.params o hβ ∧ D.incE p.2.2 ∈ U' :=
  ⟨fun h => ⟨⟨h.1, h.2.1, hs h.2.2⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2.1, h.2⟩⟩

/-- **The part `O' ⊆ O` of a uniformizing domain** where the section `η` belongs to the smaller set `U'`. -/
def UniformizingDomain.restrict (V : D.UniformizingDomain o hβ hT) :
    (D.restrict U' ho h0 hs hi).UniformizingDomain o hβ hT where
  W := V.W
  isOpen := V.isOpen
  zero_mem := V.zero_mem
  invariant g p hp hW := V.invariant g p ((D.mem_params_restrict U' ho h0 hs hi).1 hp).1 hW
  canonical q q' h h' := fun F => by
    obtain ⟨g, e, hg⟩ := V.canonical ⟨q.1, ((D.mem_params_restrict U' ho h0 hs hi).1 q.2).1⟩
      ⟨q'.1, ((D.mem_params_restrict U' ho h0 hs hi).1 q'.2).1⟩ h h' F
    exact ⟨g, Subtype.ext (congrArg (fun q : D.params o hβ => q.1) e), hg⟩

/-- `O'` consists of the points `(a, v, η)` of `O` with `η ∈ U'`; it is an open neighbourhood of `0` in `O`. -/
theorem UniformizingDomain.dom_restrict (V : D.UniformizingDomain o hβ hT) :
    (UniformizingDomain.restrict D U' ho h0 hs hi V).dom = V.dom ∩ {p : D.ParSp 0 | D.incE p.2.2 ∈ U'} := by
  ext p
  exact (and_congr_left' (D.mem_params_restrict U' ho h0 hs hi)).trans and_right_comm

end Restrict

namespace UniformizingDomain

variable [T2Space Q]

/-- **The comparison of the lifted family for `Γ` with the lifted family for the family of this project**, over the parameters
`q = (a, v, η) ∈ O` of a good uniformizing family.  The total space of the bundle consists of the points `(q, ξ)`, `ξ ∈ L(q)`, that is
`ρ_a ξ = ξ`; it is the same for all `Γ`, and `Γ` enters in the form `Ξ_Γ(q, ξ)` along the stable map `α_q` which `(q, ξ)` represents. -/
structure IsLiftedFamilyIso (V : D.UniformizingDomain o hβ hT) (hU : D.IsShort J) {Θ : ComplexTrivialization J D.L}
    (hΘ : D.IsShortIn Θ.units) (M M' : (V.bundleData J).K → (V.bundleData J).K) : Prop where
  /-- `M` is a strong bundle isomorphism over the identity of `O`, with the inverse `M'`: both maps are linear on the fibres and
  sc-smooth for the two filtrations. -/
  isStrongBundleIso : (V.bundleData J).B.IsStrongBundleIso (V.bundleData J).B id M id M'
  /-- `M(q, ξ) = (q, ξ')` with `Ξ(q, ξ') = Ξ_Γ(q, ξ)`, an equality of forms on the whole noded surface `S_a`, for all `a`. -/
  forms : ∀ (q : V.Space) (ξ : (V.bundleData J).rep.L q), ∃ ξ' : (V.bundleData J).rep.L q,
    M ((V.bundleData J).lift q ξ) = (V.bundleData J).lift q ξ' ∧
      liftForm hT (par q) ξ'.1.down = liftFormOf hT (par q) Θ ξ.1.down
  /-- `M` carries the section `∂̄_J` in the family for `Γ` to the section `∂̄_J` in the family of this project. -/
  dbar : ∀ q : V.Space, M ((V.bundleData J).lift q (V.crValOf hU hΘ q)) = (V.bundleData J).lift q (V.crVal hU q)
  /-- `M` commutes with the action of the group `G` of automorphisms of `α`. -/
  equivariant : ∀ (g : V.Grp) (k : (V.bundleData J).K),
    M ((V.bundleData J).actK.toSMul.smul g k) = (V.bundleData J).actK.toSMul.smul g (M k)

/-- **The lifted families for two families `Γ` are strongly isomorphic**, by an isomorphism over the identity of `O` which carries
`∂̄_J` to `∂̄_J`: the case where the sections in `U` are short for both families. -/
theorem isLiftedFamilyIso_transportMap (V : D.UniformizingDomain o hβ hT) (hU : D.IsShort J) {Θ : ComplexTrivialization J D.L}
    (hΘ : D.IsShortIn Θ.units) : V.IsLiftedFamilyIso hU hΘ (V.transportMap hU hΘ (isShortIn_standard.2 hU))
      (V.transportMap hU (isShortIn_standard.2 hU) hΘ) where
  isStrongBundleIso := V.isStrongBundleIso_transportMap hU hΘ _
  forms q ξ := ⟨V.transportFibre hU hΘ (isShortIn_standard.2 hU) q ξ, V.transportMap_lift hU hΘ _ q ξ,
    V.liftFormOf_transportFibre hU hΘ (isShortIn_standard.2 hU) q ξ⟩
  dbar q := (V.transportMap_crValOf hU hΘ (isShortIn_standard.2 hU) q).trans (congrArg _ (V.crValOf_standard hU q))
  equivariant g k := V.transportMap_smul hU hΘ _ g k

/-- The inverse isomorphism carries `∂̄_J` to `∂̄_J`. -/
theorem IsLiftedFamilyIso.inverse_crVal {V : D.UniformizingDomain o hβ hT} {hU : D.IsShort J} {Θ : ComplexTrivialization J D.L}
    {hΘ : D.IsShortIn Θ.units} {M M' : (V.bundleData J).K → (V.bundleData J).K} (h : V.IsLiftedFamilyIso hU hΘ M M')
    (q : V.Space) : M' ((V.bundleData J).lift q (V.crVal hU q)) = (V.bundleData J).lift q (V.crValOf hU hΘ q) := by
  rw [← h.dbar q]
  exact h.isStrongBundleIso.left_inv _

/-- **The lifted families for `Γ` and for the family of this project are strongly isomorphic after `O` is made smaller.**
Let `Q` be compact, let `O` be a uniformizing domain of the good data `D`, and let `Γ` be a smooth family of complex linear maps
`Γ(p, v) : T_pQ → T_{exp_p(v)}Q` with `Γ(p, 0) = id`.  There is an open neighbourhood `U' ⊆ U` of `0`, invariant under `G`, with the
following property.  Over the open neighbourhood `O' = {(a, v, η) ∈ O | η ∈ U'}` of `0`, see `UniformizingDomain.dom_restrict`, the sections
are short for both families, and there is a strong bundle isomorphism over the identity of `O'` from the lifted family for `Γ` to the
lifted family of this project, which carries `∂̄_J` to `∂̄_J`. -/
theorem exists_isLiftedFamilyIso [CompactSpace Q] (V : D.UniformizingDomain o hβ hT) (Θ : ComplexTrivialization J D.L) :
    ∃ (U' : Set (D.centre.sections 0)) (ho : IsOpen U') (h0 : 0 ∈ U') (hs : U' ⊆ D.U)
      (hi : ∀ g : StableMap.Iso α α, ∀ v ∈ U', D.centre.act g 0 v ∈ U')
      (hU : (D.restrict U' ho h0 hs hi).IsShort J) (hΘ : (D.restrict U' ho h0 hs hi).IsShortIn Θ.units)
      (M M' : ((UniformizingDomain.restrict D U' ho h0 hs hi V).bundleData J).K →
        ((UniformizingDomain.restrict D U' ho h0 hs hi V).bundleData J).K),
      (UniformizingDomain.restrict D U' ho h0 hs hi V).IsLiftedFamilyIso (Θ := Θ) hU hΘ M M' := by
  obtain ⟨U', ho, h0, hs, hi, h⟩ := D.exists_isShortIn
    (Θ.isOpen_units.inter (ComplexTrivialization.standard J D.L).isOpen_units)
    fun q => ⟨Θ.zero_mem_units q, (ComplexTrivialization.standard J D.L).zero_mem_units q⟩
  obtain ⟨ε, h1, h2⟩ := h
  have hΘ : (D.restrict U' ho h0 hs hi).IsShortIn Θ.units := ⟨ε, fun x hx => (h1 x hx).1, h2⟩
  have hU : (D.restrict U' ho h0 hs hi).IsShort J := ⟨ε, fun x hx => (h1 x hx).2, h2⟩
  exact ⟨U', ho, h0, hs, hi, hU, hΘ, _, _, isLiftedFamilyIso_transportMap _ hU (Θ := Θ) hΘ⟩

end UniformizingDomain

end GoodData

end GWMemoir.General
