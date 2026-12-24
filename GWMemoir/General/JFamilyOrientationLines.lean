import GWMemoir.P1Ori16
import Polyfold.Chapter6.IntervalProductSectionOrientation
import Polyfold.Chapter12.OrientationGeneralizedIsoOriented

/-!
# Orientations of a homotopy of sections from orientations along the lines

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 and the paragraph after Remark 1.13, on the
independence of the invariants of the almost complex structure; 2021 book, Theorem 6.6.13, Definitions 6.6.15, 6.6.16, 12.5.4.

Let `F` be an sc-Fredholm section over `[0,1] × X`, for example the family of the Cauchy–Riemann sections along a path of almost
complex structures.  A continuous orientation of `F` over `{t < r}`, `r > 0`, extends in exactly one way to `[0,1] × X`: it is
transported along the lines `t ↦ (t, x)`, and the result is continuous since the transport is invariant under homotopies.  Hence
orientations at the points `(t, x)` with `x` in a dense open set `R`, which are only known to be continuous along the lines, are
the values of a continuous orientation over `[0,1] × X`, if they come from continuous orientations near the end `t = 0`.

## Main results

* `scaleLine`, `isScSmoothMap_scaleLine`: the maps `(a, z) ↦ (κ(a) t, x)`, `z = (t, x)`.
* `transport_square`: the transports along the sides of a square.
* `IsContOnLine`: an orientation along the line `t ↦ (t, x)` which is continuous.
* **`exists_extension_of_lines`**: the extension of a continuous orientation over `{t < r}`.
* `eq_on_line`, `eq_of_dense_lines`: its values on the lines, and at the other end.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff
open Set Function Filter
open Polyfold Polyfold.StrongBundle Polyfold.UnitCube Polyfold.MPolyfold

noncomputable section

namespace GWMemoir.General

open GWMemoir

universe u v

/-! ## 1. The square -/

section Square

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {O : ∀ x : X, x ∈ PX.smoothSet → Type v} (L : LocalTransport PX O)

/-- **The transports along the sides of a square** `Φ : [0,1]² → X`. -/
theorem transport_square {Φ : (Fin 2 → ℝ) → X} (hΦ : (rnPolyfold 2).IsScSmoothMap PX Φ) {x₀₀ x₀₁ x₁₀ x₁₁ : X}
    (h₀₀ : Φ (pt2 0 0) = x₀₀) (h₀₁ : Φ (pt2 0 1) = x₀₁) (h₁₀ : Φ (pt2 1 0) = x₁₀) (h₁₁ : Φ (pt2 1 1) = x₁₁)
    (hs₀₀ : x₀₀ ∈ PX.smoothSet) (hs₀₁ : x₀₁ ∈ PX.smoothSet) (hs₁₀ : x₁₀ ∈ PX.smoothSet) (hs₁₁ : x₁₁ ∈ PX.smoothSet) :
    (L.transport (vSeg Φ 0 0 1) (isScSmoothMap_vSeg hΦ 0 0 1) (vSeg_zero.trans h₀₀) (vSeg_one.trans h₀₁) hs₀₀ hs₀₁).trans
        (L.transport (hSeg Φ 0 1 1) (isScSmoothMap_hSeg hΦ 0 1 1) (hSeg_zero.trans h₀₁) (hSeg_one.trans h₁₁) hs₀₁ hs₁₁) =
      (L.transport (hSeg Φ 0 1 0) (isScSmoothMap_hSeg hΦ 0 1 0) (hSeg_zero.trans h₀₀) (hSeg_one.trans h₁₀) hs₀₀ hs₁₀).trans
        (L.transport (vSeg Φ 1 0 1) (isScSmoothMap_vSeg hΦ 1 0 1) (vSeg_zero.trans h₁₀) (vSeg_one.trans h₁₁) hs₁₀ hs₁₁) := by
  obtain ⟨δ, hδ, hsq⟩ := L.exists_isSqLebesgueNumber hΦ
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / δ) (one_lt_two : (1 : ℝ) < 2)
  have hn' : 1 < 2 ^ n * δ := (div_lt_iff₀ hδ).1 hn
  have hn'' : (1 : ℝ) - 0 < 2 ^ n * δ := by rw [sub_zero]; exact hn'
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hv : ∀ a ∈ Icc (0 : ℝ) 1, L.IsLebesgueNumber δ (vSeg Φ a 0 1) := by
    intro a ha b b' hb hbb hb' hd
    obtain ⟨W, hW, h⟩ := hsq a a b b' ha.1 le_rfl ha.2 hb hbb hb' (by rwa [sub_self]) hd
    exact ⟨W, hW, fun t ht => by simpa [vSeg] using h a ⟨le_rfl, le_rfl⟩ t ht⟩
  have hh : ∀ b ∈ Icc (0 : ℝ) 1, L.IsLebesgueNumber δ (hSeg Φ 0 1 b) := by
    intro b hb a a' ha haa ha' hd
    obtain ⟨W, hW, h⟩ := hsq a a' b b ha haa ha' hb.1 le_rfl hb.2 hd (by rwa [sub_self])
    exact ⟨W, hW, fun t ht => by simpa [hSeg] using h t ht b ⟨le_rfl, le_rfl⟩⟩
  rw [L.transport_eq_transportN (hv 0 I0) hn', L.transport_eq_transportN (hv 1 I1) hn',
    L.transport_eq_transportN (hh 0 I0) hn', L.transport_eq_transportN (hh 1 I1) hn']
  exact L.transportN_square hΦ hsq n le_rfl zero_le_one le_rfl le_rfl zero_le_one le_rfl hn'' hn'' h₀₀ h₀₁ h₁₀ h₁₁
    hs₀₀ hs₀₁ hs₁₀ hs₁₁

end Square

/-! ## 2. The lines -/

section Lines

/-- The point `κ(a) t` of `[0,1]`, with the smooth transition function `κ`. -/
def scaleI (a : ℝ) (q : Fin 1 → unitInterval) : Fin 1 → unitInterval := fun i =>
  ⟨Real.smoothTransition a * q i, mul_nonneg (Real.smoothTransition.nonneg a) (q i).2.1,
    mul_le_one₀ (Real.smoothTransition.le_one a) (q i).2.1 (q i).2.2⟩

lemma scaleI_zero (q : Fin 1 → unitInterval) : scaleI 0 q = 0 := by
  funext i; refine Subtype.ext ?_; simp [scaleI]

lemma scaleI_one (q : Fin 1 → unitInterval) : scaleI 1 q = q := by
  funext i; refine Subtype.ext ?_; simp [scaleI]

lemma scaleI_le (a : ℝ) (q : Fin 1 → unitInterval) : (scaleI a q 0 : ℝ) ≤ q 0 :=
  mul_le_of_le_one_left (q 0).2.1 (Real.smoothTransition.le_one a)

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  [ParacompactSpace ((Fin 1 → unitInterval) × X)]

lemma isScSmoothMap_scale {k l : ℕ} {κ : (Fin k → ℝ) → ℝ} (hκ : ContDiff ℝ ∞ κ) {θ : (Fin k → ℝ) → (Fin l → ℝ)}
    (hθ : ContDiff ℝ ∞ θ) {γ : (Fin l → ℝ) → (Fin 1 → unitInterval) × X}
    (hγ : (rnPolyfold l).IsScSmoothMap ((cubePolyfold 1).prod PX) γ) :
    (rnPolyfold k).IsScSmoothMap ((cubePolyfold 1).prod PX) fun r => (scaleI (κ r) (γ (θ r)).1, (γ (θ r)).2) := by
  have h1 := hγ.comp (isScSmoothMap_rn_rn_of_contDiff hθ)
  have h2 : ContDiff ℝ ∞ fun r i => ((γ (θ r)).1 i : ℝ) :=
    contDiff_of_isScSmoothMap_rn_rn (isScSmoothMap_val.comp ((isScSmoothMap_fst (cubePolyfold 1) PX).comp h1))
  refine IsScSmoothOn.prodMk (isScSmoothMap_toCube (contDiff_pi.2 fun i => ?_))
    ((isScSmoothMap_snd (cubePolyfold 1) PX).comp h1)
  exact (Real.smoothTransition.contDiff.comp hκ).mul (contDiff_pi.1 h2 i)

/-- The line from `(0, x)` to `z = (t, x)`. -/
def scaleLine (z : (Fin 1 → unitInterval) × X) : (Fin 1 → ℝ) → (Fin 1 → unitInterval) × X := fun s => (scaleI (s 0) z.1, z.2)

lemma scaleLine_zero (z : (Fin 1 → unitInterval) × X) : scaleLine z (pt1 0) = (0, z.2) :=
  Prod.ext (scaleI_zero _) rfl

lemma scaleLine_one (z : (Fin 1 → unitInterval) × X) : scaleLine z (pt1 1) = z :=
  Prod.ext (scaleI_one _) rfl

lemma isScSmoothMap_scaleLine {z : (Fin 1 → unitInterval) × X} (hz : z ∈ ((cubePolyfold 1).prod PX).smoothSet) :
    (rnPolyfold 1).IsScSmoothMap ((cubePolyfold 1).prod PX) (scaleLine z) :=
  isScSmoothMap_scale (contDiff_apply ℝ ℝ (0 : Fin 1)) contDiff_id (γ := fun _ => z) (isScSmoothMap_const hz)

lemma mem_smoothSet_line {q q' : Fin 1 → unitInterval} {x : X} (h : (q, x) ∈ ((cubePolyfold 1).prod PX).smoothSet) :
    (q', x) ∈ ((cubePolyfold 1).prod PX).smoothSet :=
  (prod_cube_mem_smoothSet_iff (PX := PX) (z := (q', x))).2 ((prod_cube_mem_smoothSet_iff (PX := PX) (z := (q, x))).1 h)

/-- The segment from `(q, x)` to `(q', x)`. -/
lemma exists_segment {q q' : Fin 1 → unitInterval} {x : X} (h : (q, x) ∈ ((cubePolyfold 1).prod PX).smoothSet) :
    ∃ γ : (Fin 1 → ℝ) → (Fin 1 → unitInterval) × X, (rnPolyfold 1).IsScSmoothMap ((cubePolyfold 1).prod PX) γ ∧
      γ (pt1 0) = (q, x) ∧ γ (pt1 1) = (q', x) ∧ ∀ s, ∃ p : Fin 1 → unitInterval, γ s = (p, x) ∧
        |(p 0 : ℝ) - q 0| ≤ |(q' 0 : ℝ) - q 0| := by
  let g : (Fin 1 → ℝ) → Fin 1 → unitInterval := fun s i =>
    ⟨(1 - Real.smoothTransition (s 0)) * q i + Real.smoothTransition (s 0) * q' i, by
      have h0 := Real.smoothTransition.nonneg (s 0)
      have h1 := Real.smoothTransition.le_one (s 0)
      exact (convex_Icc (0 : ℝ) 1) (q i).2 (q' i).2 (sub_nonneg.2 h1) h0 (sub_add_cancel _ _)⟩
  have hκ : ContDiff ℝ ∞ fun s : Fin 1 → ℝ => Real.smoothTransition (s 0) :=
    Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ (0 : Fin 1))
  have hg : (rnPolyfold 1).IsScSmoothMap (cubePolyfold 1) g := isScSmoothMap_toCube (contDiff_pi.2 fun i =>
    ((contDiff_const.sub hκ).mul contDiff_const).add (hκ.mul contDiff_const))
  refine ⟨fun s => (g s, x), IsScSmoothOn.prodMk hg (isScSmoothMap_const (prod_cube_mem_smoothSet_iff.1 h)),
    Prod.ext (funext fun i => Subtype.ext ?_) rfl, Prod.ext (funext fun i => Subtype.ext ?_) rfl, fun s => ⟨g s, rfl, ?_⟩⟩
  · simp [g]
  · simp [g]
  · have e : ((g s 0 : unitInterval) : ℝ) - q 0 = Real.smoothTransition (s 0) * ((q' 0 : ℝ) - q 0) := by
      change (1 - Real.smoothTransition (s 0)) * (q 0 : ℝ) + Real.smoothTransition (s 0) * q' 0 - q 0 = _
      ring
    rw [e, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)

/-- The points `(q', x)` with `q'` near `q` form segments in every neighbourhood of `(q, x)`. -/
lemma eventually_segment {W : Set ((Fin 1 → unitInterval) × X)} (hW : IsOpen W) {q : Fin 1 → unitInterval} {x : X}
    (hq : (q, x) ∈ W) : ∀ᶠ q' : Fin 1 → unitInterval in 𝓝 q, ∀ p : Fin 1 → unitInterval,
      |(p 0 : ℝ) - q 0| ≤ |(q' 0 : ℝ) - q 0| → (p, x) ∈ W := by
  have h1 : (fun p : Fin 1 → unitInterval => (p, x)) ⁻¹' W ∈ 𝓝 q :=
    (Continuous.prodMk continuous_id continuous_const).continuousAt.preimage_mem_nhds (hW.mem_nhds hq)
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
  filter_upwards [Metric.ball_mem_nhds q hε] with q' hq' p hp
  have e : ∀ p : Fin 1 → unitInterval, dist p q = |(p 0 : ℝ) - q 0| := fun p => by
    rw [dist_pi_def]
    simp [Subtype.dist_eq, Real.dist_eq]
  exact h2 (Metric.mem_ball.2 (by rw [e]; exact hp.trans_lt (by rwa [← e])))

end Lines

/-! ## 3. The extension along the lines -/

section Extension

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  [ParacompactSpace ((Fin 1 → unitInterval) × X)]
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → (Fin 1 → unitInterval) × X}
  [∀ z, AddCommGroup (P ⁻¹' {z})] [∀ z, Module ℝ (P ⁻¹' {z})] {B : StrongBundle ((cubePolyfold 1).prod PX) P}
  {F : (Fin 1 → unitInterval) × X → Y} {hF : B.IsScFredholmSection F}
  (L : LocalTransport ((cubePolyfold 1).prod PX) fun z hs => Orx F hF z hs)

/-- **An orientation along the line `t ↦ (t, x)` which is continuous**: near every `t` it is the restriction of a continuous
orientation over an open set. -/
def IsContOnLine (x : X) (o : ∀ (q : Fin 1 → unitInterval) (hs : (q, x) ∈ ((cubePolyfold 1).prod PX).smoothSet), Orx F hF (q, x) hs) :
    Prop :=
  ∀ q₀ : Fin 1 → unitInterval, ∃ (W : Set ((Fin 1 → unitInterval) × X))
    (η : ∀ z (hz : z ∈ ((cubePolyfold 1).prod PX).smoothSet), Orx F hF z hz), IsContOrOn L W η ∧ (q₀, x) ∈ W ∧
      ∀ᶠ q in 𝓝 q₀, ∀ hs, o q hs = η (q, x) hs

variable {L}

/-- Two continuous orientations over open sets agree on a line near a point if and only if they agree at the point. -/
lemma eventually_eq_iff {W W' : Set ((Fin 1 → unitInterval) × X)}
    {η η' : ∀ z (hz : z ∈ ((cubePolyfold 1).prod PX).smoothSet), Orx F hF z hz} (h : IsContOrOn L W η) (h' : IsContOrOn L W' η')
    {q₀ : Fin 1 → unitInterval} {x : X} (hq : (q₀, x) ∈ W) (hq' : (q₀, x) ∈ W')
    (hs : ∀ q, (q, x) ∈ ((cubePolyfold 1).prod PX).smoothSet) :
    ∀ᶠ q in 𝓝 q₀, (η (q, x) (hs q) = η' (q, x) (hs q) ↔ η (q₀, x) (hs q₀) = η' (q₀, x) (hs q₀)) := by
  filter_upwards [eventually_segment (h.1.inter h'.1) ⟨hq, hq'⟩] with q hW
  obtain ⟨γ, hγ, h0, h1, hγ'⟩ := exists_segment (q' := q) (hs q₀)
  have hm : ∀ s, γ s ∈ W ∩ W' := fun s => by
    obtain ⟨p, hp, hd⟩ := hγ' s
    rw [hp]; exact hW p hd
  rw [← h.2 γ hγ (fun s _ => (hm _).1) h0 h1 (hs q₀) (hs q), ← h'.2 γ hγ (fun s _ => (hm _).2) h0 h1 (hs q₀) (hs q)]
  exact (L.transport γ hγ h0 h1 _ _).apply_eq_iff_eq

lemma IsContOnLine.eq_iff {x : X}
    {o o' : ∀ (q : Fin 1 → unitInterval) (hs : (q, x) ∈ ((cubePolyfold 1).prod PX).smoothSet), Orx F hF (q, x) hs}
    (h : IsContOnLine L x o) (h' : IsContOnLine L x o') (hs : ∀ q, (q, x) ∈ ((cubePolyfold 1).prod PX).smoothSet)
    (q q' : Fin 1 → unitInterval) : o q (hs q) = o' q (hs q) ↔ o q' (hs q') = o' q' (hs q') := by
  have hl : IsLocallyConstant fun q => o q (hs q) = o' q (hs q) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun q₀ => ?_
    obtain ⟨W, η, hη, hW, h1⟩ := h q₀
    obtain ⟨W', η', hη', hW', h1'⟩ := h' q₀
    filter_upwards [eventually_eq_iff hη hη' hW hW' hs, h1, h1'] with q h2 h3 h4
    rw [h3, h4, h1.self_of_nhds, h1'.self_of_nhds]
    exact propext h2
  exact Eq.to_iff (hl.apply_eq_of_preconnectedSpace q q')

/-- A continuous orientation is continuous along the lines. -/
lemma isContOnLine_of_isContOrOn {η : ∀ z (hz : z ∈ ((cubePolyfold 1).prod PX).smoothSet), Orx F hF z hz}
    (h : IsContOrOn L univ η) (x : X) : IsContOnLine L x fun q hs => η (q, x) hs :=
  fun _ => ⟨univ, η, h, mem_univ _, Eventually.of_forall fun _ _ => rfl⟩

variable (L)

/-- The transport of an orientation along the lines. -/
def lineExtension (o₀ : ∀ z (hz : z ∈ ((cubePolyfold 1).prod PX).smoothSet), Orx F hF z hz) :
    ∀ z (hz : z ∈ ((cubePolyfold 1).prod PX).smoothSet), Orx F hF z hz := fun z hz =>
  L.transport (scaleLine z) (isScSmoothMap_scaleLine hz) (scaleLine_zero z) (scaleLine_one z) (mem_smoothSet_line (q := z.1) hz) hz
    (o₀ (0, z.2) (mem_smoothSet_line (q := z.1) hz))

variable {L} {r : ℝ} (hr : 0 < r) {o₀ : ∀ z (hz : z ∈ ((cubePolyfold 1).prod PX).smoothSet), Orx F hF z hz}
  (h₀ : IsContOrOn L {z | (z.1 0 : ℝ) < r} o₀)

include h₀ in
lemma lineExtension_eq {z : (Fin 1 → unitInterval) × X} (hz : z ∈ ((cubePolyfold 1).prod PX).smoothSet) (h : (z.1 0 : ℝ) < r) :
    lineExtension L o₀ z hz = o₀ z hz :=
  h₀.2 _ _ (fun s _ => (scaleI_le _ _).trans_lt h) _ _ _ _

include hr h₀ in
/-- **The extension of a continuous orientation over `{t < r}` is continuous.** -/
theorem isContOrOn_lineExtension : IsContOrOn L univ (lineExtension L o₀) := by
  refine ⟨isOpen_univ, fun γ hγ _ z₀ z₁ e₀ e₁ hs₀ hs₁ => ?_⟩
  subst e₀ e₁
  let Φ : (Fin 2 → ℝ) → (Fin 1 → unitInterval) × X := fun p => (scaleI (p 0) (γ (pt1 (p 1))).1, (γ (pt1 (p 1))).2)
  have hΦ : (rnPolyfold 2).IsScSmoothMap ((cubePolyfold 1).prod PX) Φ :=
    isScSmoothMap_scale (contDiff_apply ℝ ℝ (0 : Fin 2)) (θ := fun p => pt1 (p 1))
      (contDiff_pi.2 fun _ => contDiff_apply ℝ ℝ (1 : Fin 2)) hγ
  have h1 : ∀ t : ℝ, Φ (pt2 1 t) = γ (pt1 t) := fun t => Prod.ext (scaleI_one _) rfl
  have h0 : ∀ t : ℝ, Φ (pt2 0 t) = (0, (γ (pt1 t)).2) := fun t => Prod.ext (scaleI_zero _) rfl
  have hs : ∀ t : ℝ, ((0 : Fin 1 → unitInterval), (γ (pt1 t)).2) ∈ ((cubePolyfold 1).prod PX).smoothSet := fun t =>
    mem_smoothSet_line (q := (γ (pt1 t)).1) (mem_smoothSet_of_isScSmoothMap hγ _)
  have key := transport_square L hΦ (h0 0) (h0 1) (h1 0) (h1 1) (hs 0) (hs 1) hs₀ hs₁
  have hh : ∀ (t : ℝ) (ht : γ (pt1 t) ∈ ((cubePolyfold 1).prod PX).smoothSet),
      L.transport (hSeg Φ 0 1 t) (isScSmoothMap_hSeg hΦ 0 1 t) (hSeg_zero.trans (h0 t)) (hSeg_one.trans (h1 t)) (hs t) ht
        (o₀ _ (hs t)) = lineExtension L o₀ (γ (pt1 t)) ht := fun t ht => by
    refine DFunLike.congr_fun (L.transport_congr (fun s _ => ?_) _ _ _ _ _ _ _ _) _
    simp [hSeg, Φ, scaleLine, pt1, pt2]
  have hv : L.transport (vSeg Φ 0 0 1) (isScSmoothMap_vSeg hΦ 0 0 1) (vSeg_zero.trans (h0 0)) (vSeg_one.trans (h0 1)) (hs 0) (hs 1)
      (o₀ _ (hs 0)) = o₀ _ (hs 1) := by
    refine h₀.2 _ _ (fun s _ => ?_) _ _ _ _
    change (((vSeg Φ 0 0 1 (pt1 s)).1 0 : unitInterval) : ℝ) < r
    rw [vSeg, h0]; exact hr
  have k := DFunLike.congr_fun key (o₀ _ (hs 0))
  rw [Equiv.trans_apply, Equiv.trans_apply, hv, hh 1 hs₁, hh 0 hs₀] at k
  rw [k]
  refine DFunLike.congr_fun (L.transport_congr (fun s _ => ?_) _ _ _ _ _ _ _ _) _
  simp only [vSeg, pt1_apply, zero_add, sub_zero, mul_one]
  exact (h1 s).symm

include hr h₀ in
/-- **The extension of a continuous orientation over `{t < r}`** to `[0,1] × X`. -/
theorem exists_extension_of_lines : ∃ o : ∀ z (hz : z ∈ ((cubePolyfold 1).prod PX).smoothSet), Orx F hF z hz,
    IsContOrOn L univ o ∧ ∀ z hz, (z.1 0 : ℝ) < r → o z hz = o₀ z hz :=
  ⟨_, isContOrOn_lineExtension hr h₀, fun _ hz h => lineExtension_eq h₀ hz h⟩

include hr in
/-- **The values on a line** on which the orientation is known and continuous. -/
theorem eq_on_line {o : ∀ z (hz : z ∈ ((cubePolyfold 1).prod PX).smoothSet), Orx F hF z hz} (ho : IsContOrOn L univ o)
    (ho₀ : ∀ z hz, (z.1 0 : ℝ) < r → o z hz = o₀ z hz) {x : X}
    {o' : ∀ (q : Fin 1 → unitInterval) (hs : (q, x) ∈ ((cubePolyfold 1).prod PX).smoothSet), Orx F hF (q, x) hs}
    (h' : IsContOnLine L x o') (h : ∀ q hs, (q 0 : ℝ) < r → o' q hs = o₀ (q, x) hs) (q : Fin 1 → unitInterval) (hs) :
    o (q, x) hs = o' q hs := by
  refine ((isContOnLine_of_isContOrOn ho x).eq_iff h' (fun q' => mem_smoothSet_line hs) q 0).2 ?_
  exact (ho₀ _ _ hr).trans (h _ _ hr).symm

/-- Two continuous orientations over an open set which agree over a dense open set `R` of `X` agree. -/
theorem eq_of_dense_lines {W : Set ((Fin 1 → unitInterval) × X)}
    {o o' : ∀ z (hz : z ∈ ((cubePolyfold 1).prod PX).smoothSet), Orx F hF z hz} (ho : IsContOrOn L W o) (ho' : IsContOrOn L W o')
    {R : Set X} (hR : IsOpen R) (hRd : Dense R) (h : ∀ z hz, z ∈ W → z.2 ∈ R → o z hz = o' z hz) {z : (Fin 1 → unitInterval) × X}
    (hz) (hzW : z ∈ W) : o z hz = o' z hz := by
  obtain ⟨C, hCo, hzC, hCW, hCc⟩ := (p1ohThin_univ ((cubePolyfold 1).prod PX)).conn z W ho.1 hzW
  rw [inter_univ] at hCc
  obtain ⟨w, hw⟩ := p1oh_exists_smooth (PX := (cubePolyfold 1).prod PX) (hCo.inter (hR.preimage continuous_snd))
    ((hRd.preimage isOpenMap_snd).inter_open_nonempty C hCo ⟨z, hzC⟩)
  exact p1oh_or_eq_of_eq L ho ho' hCo hCc hCW hCW hw.1 hzC (((cubePolyfold 1).prod PX).smoothVal_mem w) hz
    (h _ _ (hCW hw.1) hw.2)

end Extension

end GWMemoir.General
