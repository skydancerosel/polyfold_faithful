import SFT.Filler.SectionFibreBundle

/-!
# The fibres on the necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 11.2; *Polyfold and SFT Notes II* (arXiv 1808.04939), Section 3.4;
HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Proposition 2.6.8.

In `SecCoord.exists_bundle_center` the fibre over `p` consists of the forms `η` along the building at the centre with `ρ_a (B(p) η) = B(p) η`, `a = a(p)`, which vanish at the points not used for the glued surface.
Here this is written on the necks, in the charts `κ_j` at the pairs: `Dκ_j(u₀) η(∂_s)` is a function on the two half-cylinders with values in `ℝ × ℝ^{dim Q}`, and the condition is that this pair of functions is fixed by
the hat projection `π̂_a`. The set of parameters `p` is a neighbourhood of the centre.

* `HatEq`: the equations of the pairs which are fixed by the hat projection, `ξ = 𝑓̂(⊕̂ ξ)`; `hatEq_iff_of_map`: they are preserved by linear maps `T(s, t)` which agree at the points that are identified.
* `side`: the function `±Dκ_j(u₀) η(∂_s)` on a side of a neck; `FibreChange.B_side`: the values of `B(p) η` in terms of it.
* **`FibreChange.eventually_hat_iff`**: for `p` near the centre, the condition above holds if and only if `HatEq` holds on all necks with `a_i(p) ≠ 0`.
* **`SecCoord.exists_bundle_hat`**: the strong bundle with these fibres.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT.Filler

/-! ## 1. The equations of the hat projection -/

section Hat

variable {G G' : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup G'] [Module ℝ G']

/-- **The equations of a pair of functions `(ξ^x, ξ^y)` on the two half-cylinders which is fixed by the hat projection** with the gluing parameter `a ≠ 0`, `R = φ(|a|)`: `ξ = 𝑓̂_a(⊕̂_a ξ)` in the coordinates `(s, t)` and
`(s, t) = -(s', t')`, and `ξ = 0` for `s ≥ R/2 + 3`. -/
def HatEq (β : ℝ → ℝ) (a : ℂ) (ξ ζ : ℝ × ℝ → G) : Prop :=
  (∀ s t : ℝ, glLength a / 2 + 3 ≤ s → ξ (s, t) = 0 ∧ ζ (s, t) = 0) ∧
  ∀ s t : ℝ, 0 ≤ s → s ≤ glLength a →
    ξ (s, t) = β (s - glLength a / 2 - 2) • (β (s - glLength a / 2) • ξ (s, t) + (1 - β (s - glLength a / 2)) • ζ (glLength a - s, glTwist a - t)) ∧
    ζ (s, t) = β (s - glLength a / 2 - 2) • (β (glLength a / 2 - s) • ξ (glLength a - s, glTwist a - t) + (1 - β (glLength a / 2 - s)) • ζ (s, t))

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (hR : 3 < glLength a / 2)
include hβ hR

/-- Only the middle part `|s - R/2| < 3` matters. -/
lemma hatEq_of_mid {ξ ζ : ℝ × ℝ → G} (h0 : ∀ s t : ℝ, glLength a / 2 + 3 ≤ s → ξ (s, t) = 0 ∧ ζ (s, t) = 0)
    (h : ∀ s t : ℝ, |s - glLength a / 2| < 3 →
      ξ (s, t) = β (s - glLength a / 2 - 2) • (β (s - glLength a / 2) • ξ (s, t) + (1 - β (s - glLength a / 2)) • ζ (glLength a - s, glTwist a - t)) ∧
      ζ (s, t) = β (s - glLength a / 2 - 2) • (β (glLength a / 2 - s) • ξ (glLength a - s, glTwist a - t) + (1 - β (glLength a / 2 - s)) • ζ (s, t))) : HatEq β a ξ ζ := by
  refine ⟨h0, fun s t _ _ => ?_⟩
  rcases le_or_gt (glLength a / 2 + 3) s with h1 | h1
  · rw [(h0 s t h1).1, (h0 s t h1).2, hβ.zero_of_ge (by linarith : (1 : ℝ) ≤ s - glLength a / 2 - 2), zero_smul, zero_smul]
    exact ⟨rfl, rfl⟩
  rcases le_or_gt s (glLength a / 2 - 3) with h2 | h2
  · rw [hβ.one_of_le (s - glLength a / 2 - 2) (by linarith), hβ.one_of_le (s - glLength a / 2) (by linarith), hβ.zero_of_ge (by linarith : (1 : ℝ) ≤ glLength a / 2 - s)]
    simp
  · exact h s t (abs_lt.2 ⟨by linarith, by linarith⟩)

/-- **The equations are preserved by linear maps**: `ξ' = T ξ`, `ζ' = T' ζ` in the middle part, with injective maps such that `T(s, t) = T'(R - s, ϑ - t)`. -/
theorem hatEq_iff_of_map {ξ ζ : ℝ × ℝ → G} {ξ' ζ' : ℝ × ℝ → G'} (T T' : ℝ × ℝ → G →ₗ[ℝ] G') (h1 : ∀ s t : ℝ, |s - glLength a / 2| < 3 → ξ' (s, t) = T (s, t) (ξ (s, t)) ∧ ζ' (s, t) = T' (s, t) (ζ (s, t)))
    (h2 : ∀ s t : ℝ, |s - glLength a / 2| < 3 → T (s, t) = T' (glLength a - s, glTwist a - t) ∧ T' (s, t) = T (glLength a - s, glTwist a - t))
    (h3 : ∀ s t : ℝ, |s - glLength a / 2| < 3 → Injective (T (s, t)) ∧ Injective (T' (s, t)))
    (h4 : ∀ s t : ℝ, glLength a / 2 + 3 ≤ s → (ξ (s, t) = 0 ↔ ξ' (s, t) = 0) ∧ (ζ (s, t) = 0 ↔ ζ' (s, t) = 0)) : HatEq β a ξ ζ ↔ HatEq β a ξ' ζ' := by
  have hs : ∀ {s : ℝ}, |s - glLength a / 2| < 3 → |glLength a - s - glLength a / 2| < 3 := fun {s} h => by
    rw [show glLength a - s - glLength a / 2 = -(s - glLength a / 2) by ring, abs_neg]; exact h
  have key : ∀ s t : ℝ, |s - glLength a / 2| < 3 →
      ((ξ (s, t) = β (s - glLength a / 2 - 2) • (β (s - glLength a / 2) • ξ (s, t) + (1 - β (s - glLength a / 2)) • ζ (glLength a - s, glTwist a - t)) ↔
        ξ' (s, t) = β (s - glLength a / 2 - 2) • (β (s - glLength a / 2) • ξ' (s, t) + (1 - β (s - glLength a / 2)) • ζ' (glLength a - s, glTwist a - t))) ∧
      (ζ (s, t) = β (s - glLength a / 2 - 2) • (β (glLength a / 2 - s) • ξ (glLength a - s, glTwist a - t) + (1 - β (glLength a / 2 - s)) • ζ (s, t)) ↔
        ζ' (s, t) = β (s - glLength a / 2 - 2) • (β (glLength a / 2 - s) • ξ' (glLength a - s, glTwist a - t) + (1 - β (glLength a / 2 - s)) • ζ' (s, t)))) := fun s t h => by
    constructor
    · rw [(h1 s t h).1, (h1 _ (glTwist a - t) (hs h)).2, ← (h2 s t h).1, ← map_smul, ← map_smul, ← map_add, ← map_smul]
      exact (h3 s t h).1.eq_iff.symm
    · rw [(h1 s t h).2, (h1 _ (glTwist a - t) (hs h)).1, ← (h2 s t h).2, ← map_smul, ← map_smul, ← map_add, ← map_smul]
      exact (h3 s t h).2.eq_iff.symm
  have hr : ∀ {s : ℝ}, |s - glLength a / 2| < 3 → 0 ≤ s ∧ s ≤ glLength a := fun {s} h => ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩
  exact ⟨fun e => hatEq_of_mid hβ hR (fun s t h => ⟨(h4 s t h).1.1 (e.1 s t h).1, (h4 s t h).2.1 (e.1 s t h).2⟩) fun s t h =>
      ⟨(key s t h).1.1 (e.2 s t (hr h).1 (hr h).2).1, (key s t h).2.1 (e.2 s t (hr h).1 (hr h).2).2⟩,
    fun e => hatEq_of_mid hβ hR (fun s t h => ⟨(h4 s t h).1.2 (e.1 s t h).1, (h4 s t h).2.2 (e.1 s t h).2⟩) fun s t h =>
      ⟨(key s t h).1.2 (e.2 s t (hr h).1 (hr h).2).1, (key s t h).2.2 (e.2 s t (hr h).1 (hr h).2).2⟩⟩

end Hat

/-! ## 2. The values on the sides of a neck -/

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

/-- The neck `i` belongs to a pair `j`: an interface pair, or a nodal pair in a floor. -/
theorem exists_pairOf (X : ChartData δ) (i : (NodedSurface.sigma X.Y).nodes) : ∃ j : Pr X.B, ∀ b, ∃ b', pairPt (j, b') = (X.𝓕.𝔅.necks X.hB).pt (i, b) := by
  rcases nodes_cases X.hB i with ⟨z, rfl⟩ | ⟨e, rfl⟩
  · obtain ⟨h1, h2⟩ := necks_iface (hB := X.hB) X.𝓕.𝔅 z
    exact ⟨.inl z, fun b => by cases b; exacts [⟨true, h2.symm⟩, ⟨false, h1.symm⟩]⟩
  · refine ⟨.inr e, fun b => ?_⟩
    have h1 : (X.𝓕.𝔅.necks X.hB).pt (⟨e.1, e.2.1⟩, b) ∈ e.1 := nodePt_mem X.hB (⟨e.1, e.2.1⟩, b)
    rcases Sym2.mem_iff.1 ((congrArg (fun q => (X.𝓕.𝔅.necks X.hB).pt (⟨e.1, e.2.1⟩, b) ∈ q) (node_mk e)).mpr h1) with h2 | h2
    exacts [⟨false, h2.symm⟩, ⟨true, h2.symm⟩]

/-- The pair of the neck `i`. -/
def pairOf (X : ChartData δ) (i : (NodedSurface.sigma X.Y).nodes) : Pr X.B := (exists_pairOf X i).choose

lemma pairOf_spec (X : ChartData δ) (i : (NodedSurface.sigma X.Y).nodes) (b : Bool) : ∃ b', pairPt (pairOf X i, b') = (X.𝓕.𝔅.necks X.hB).pt (i, b) := (exists_pairOf X i).choose_spec b

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-- The point with the coordinates `(s, t)` on the side `b` of the neck `i`. -/
abbrev neckPt (X : ChartData δ) (i : (NodedSurface.sigma X.Y).nodes) (b : Bool) (z : ℝ × ℝ) : (NodedSurface.sigma X.Y).S := (NodedSurface.sigma X.Y).polar ((X.𝓕.𝔅.necks X.hB).φ (i, b)) z

/-- The vector `∂_s` at this point. -/
abbrev neckDs (X : ChartData δ) (i : (NodedSurface.sigma X.Y).nodes) (b : Bool) (z : ℝ × ℝ) : E2 := (NodedSurface.sigma X.Y).ds ((X.𝓕.𝔅.necks X.hB).φ (i, b)) (neckPt X i b z)

/-- The sign of `∂_s` in the common coordinate of the neck: `1` on the first side, `-1` on the second. -/
def sideSgn (b : Bool) : ℝ := if b then 1 else -1

variable (C) in
/-- **The function `±Dκ_j(u₀) η(∂_s)` on the side `b` of the neck `i`**, with values in `ℝ × ℝ^{dim Q}`; `j` is the pair of the neck. -/
def side (i : (NodedSurface.sigma X.Y).nodes) (b : Bool) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (z : ℝ × ℝ) : ℝ × (Fin (finrank ℝ E) → ℝ) :=
  sideSgn b • idProd (C.Λ.Θ (pairOf X i) (emC X.L (X.B.u (neckPt X i b z)))) (evM 𝒜 h (neckPt X i b z) η (neckDs X i b z))

variable (C) in
/-- The map `z ↦ (P(w) z', -K(w) z')`, `z' = Dκ_j(w)⁻¹ z`, in the coordinates of the hat retraction. -/
def lift (j : Pr X.B) (w : Fin X.N → ℝ) : ℝ × (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ (Cx (RN X.N))) → ℝ) :=
  (crdCx X.N : Cx (RN X.N) →L[ℝ] _).comp (((crdL X.N).symm : Cx (Fin X.N → ℝ) →L[ℝ] Cx (RN X.N)).comp ((upC 𝒜.aP 𝒜.aK w).comp (idProd (C.Λ.Θ' j w))))

/-- The two sides in the form of the hat retraction. -/
def sideF (i : (NodedSurface.sigma X.Y).nodes) (b : Bool) (ξ : X.Fm 0) (z : ℝ × ℝ) : Fin (finrank ℝ (Cx (RN X.N))) → ℝ := sideSgn b • crdCx X.N (evF 0 (neckPt X i b z) ξ (neckDs X i b z))

/-- `ρ_a ξ = ξ` in terms of `HatEq`. -/
theorem hatRho_iff {p : X.Sp 0} (hp : p ∈ X.O) (ξ : X.Fm 0) : hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar p.1) 0 ξ = ξ ↔ ∀ i, hatPar p.1 i ≠ 0 → HatEq X.β (hatPar p.1 i) (sideF i true ξ) (sideF i false ξ) := by
  refine ((X.𝓕.𝔅.necks X.hB).fixed_iff mulI_mulI (crdCx X.N) X.hβ (hatPar_mem (mem_hatDom hp)) ξ).trans (forall₂_congr fun i _ => ?_)
  have e1 : (X.𝓕.𝔅.necks X.hB).sideP mulI_mulI (crdCx X.N) i ξ = sideF i true ξ := funext fun z => (one_smul ℝ _).symm
  have e2 : (X.𝓕.𝔅.necks X.hB).sideN mulI_mulI (crdCx X.N) i ξ = sideF i false ξ := funext fun z => (neg_one_smul ℝ _).symm
  rw [← e1, ← e2]; rfl

/-- A point of a neck is used if and only if `s < R/2 + 3`. -/
theorem neckPt_kept {p : X.Sp 0} {i : (NodedSurface.sigma X.Y).nodes} (hi : hatPar p.1 i ≠ 0) (b : Bool) {z : ℝ × ℝ} (hz : 0 ≤ z.1) :
    neckPt X i b z ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1) ↔ z.1 < glLength (hatPar p.1 i) / 2 + 3 := by
  refine ⟨fun h1 => h1 i hi b z hz rfl, fun h1 i' _ b' z' hz' he => ?_⟩
  have h2 : (i, b) = (i', b') := by
    by_contra hc
    exact Set.disjoint_left.1 ((X.𝓕.𝔅.necks X.hB).disj _ _ hc) (polar_mem_disc _ hz) (by
      change neckPt X i b z ∈ _
      rw [he]; exact polar_mem_disc _ hz')
  obtain ⟨h2a, h2b⟩ := Prod.mk.inj h2
  subst h2a; subst h2b
  have h3 := congrArg (fun y => ‖(X.𝓕.𝔅.necks X.hB).φ (i, b) y‖) he
  simp only [((X.𝓕.𝔅.necks X.hB).disk (i, b)).apply_polar hz, ((X.𝓕.𝔅.necks X.hB).disk (i, b)).apply_polar hz', General.norm_expPolar'] at h3
  have h4 := Real.exp_injective h3
  have h5 : z'.1 = z.1 := by nlinarith [Real.pi_pos]
  rw [h5]; exact h1

/-- **The glued map takes the same value at the two points which are identified.** -/
theorem wC_partner {p : X.Sp 0} (hp : p ∈ X.O) {i : (NodedSurface.sigma X.Y).nodes} (hi : hatPar p.1 i ≠ 0) (b : Bool) {s t : ℝ} (hs : |s - glLength (hatPar p.1 i) / 2| < 3) :
    wC X p (neckPt X i b (s, t)) = wC X p (neckPt X i (!b) (glLength (hatPar p.1 i) - s, glTwist (hatPar p.1 i) - t)) := by
  have h5 := five_lt_glLength hi (hatPar_mem (mem_hatDom hp) i)
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  refine congrArg (crdN X.N) ((glueMap_snd_neck X.𝓕.𝔅 X.L X.hβ (X.𝓕.agrees_parO p) (hatDom_subset X.hB (mem_hatDom hp)) i hi b (by linarith) (by linarith)).trans
    (Eq.trans ?_ (glueMap_snd_neck X.𝓕.𝔅 X.L X.hβ (X.𝓕.agrees_parO p) (hatDom_subset X.hB (mem_hatDom hp)) i hi (!b) (by linarith) (by linarith)).symm))
  rw [Bool.not_not, sub_sub_cancel, sub_sub_cancel, add_comm]
  exact congrArg₂ (· + ·) (congrArg₂ (· • ·) (congrArg X.β (by ring)) rfl) (congrArg₂ (· • ·) (congrArg X.β (by ring)) rfl)

/-! ## 3. The neighbourhood of the centre -/

variable (X) in
/-- The necks with `a_i ≠ 0` are long, for `p` near the centre. -/
theorem eventually_neckLength (M : ℝ) : ∀ᶠ p in 𝓝 X.center, ∀ i, hatPar p.1 i ≠ 0 → M ≤ glLength (hatPar p.1 i) := by
  have h0 : hatPar X.center.1 = 0 := funext fun i => BuildingFamily.glPar_zero X.v₀ i.1
  have h1 : X.center.1 ∈ glueOpen X.hB := (hatDom_subset X.hB (mem_hatDom X.center_mem)).1
  have h2 : ContinuousAt (hatPar (hB := X.hB) (N := X.N)) X.center.1 := ((isScSmooth_hatPar (hB := X.hB) (N := X.N)).isSc1.isSc0.continuousOn_base).continuousAt ((isOpen_glueOpen X.hB).mem_nhds h1)
  have h3 : Tendsto (fun p : X.Sp 0 => hatPar p.1) (𝓝 X.center) (𝓝 0) := by
    have h4 := h2.tendsto.comp (continuous_fst.tendsto X.center)
    rwa [h0] at h4
  exact eventually_all.2 fun i => (((continuous_apply i).tendsto _).comp h3).eventually (eventually_le_glLength M)

variable (X) in
/-- The glued maps are uniformly near the map at the centre. -/
theorem eventually_wC_near {r : ℝ} (hr : 0 < r) : ∀ᶠ p in 𝓝 X.center, p ∈ X.O → ∀ y ∉ (endSystem δ X.hB).pts, y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1) → dist (wC X p y) (emC X.L (X.B.u y)) < r := by
  obtain ⟨P, i1, i2, i3, 𝓖, f1, f2, f3⟩ := X.exists_family
  have hp₀ : X.center.1 ∈ (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB).U := tgtDom_of_mem X.center_mem
  have hc : 0 < ‖(crdN X.N : RN X.N →L[ℝ] (Fin X.N → ℝ))‖ + 1 := by positivity
  filter_upwards [(continuous_fst.tendsto X.center).eventually (eventually_nhdsWithin_iff.1 (𝓖.uniform hp₀ (div_pos hr hc)))] with p h1 hp y hy hyk
  have h2 := h1 (tgtDom_of_mem hp) y hy
  rw [f2 p hp y hy hyk, f3 y hy, dist_eq_norm, lt_div_iff₀ hc] at h2
  change dist (crdN X.N _) (crdN X.N (X.L.emb (X.B.u y))) < r
  rw [dist_eq_norm, ← map_sub]
  refine ((crdN X.N : RN X.N →L[ℝ] (Fin X.N → ℝ)).le_opNorm _).trans_lt (lt_of_le_of_lt ?_ h2)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

variable (X) in
/-- The map at the centre is bounded. -/
theorem exists_bound_center : ∃ M : ℝ, ∀ y ∉ (endSystem δ X.hB).pts, ‖emC X.L (X.B.u y)‖ ≤ M := by
  obtain ⟨P, i1, i2, i3, 𝓖, f1, f2, f3⟩ := X.exists_family
  obtain ⟨M, hM⟩ := 𝓖.bounded_w (tgtDom_of_mem X.center_mem)
  refine ⟨‖(crdN X.N : RN X.N →L[ℝ] (Fin X.N → ℝ))‖ * M, fun y hy => ?_⟩
  have h1 := hM y hy
  rw [f3 y hy] at h1
  exact ((crdN X.N : RN X.N →L[ℝ] (Fin X.N → ℝ)).le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))

namespace FibreChange

variable (Fc : FibreChange C)

/-- **`P(w) Dκ_j(w)⁻¹` is injective** at the values `w` of the glued maps near the centre, where `χ_j ≠ 0`. -/
theorem eventually_injective : ∀ᶠ p in 𝓝 X.center, p ∈ X.O → ∀ y ∉ (endSystem δ X.hB).pts, y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1) → ∀ j, Fc.χ y j ≠ 0 → Injective (lift C j (wC X p y)) := by
  classical
  obtain ⟨M, hM⟩ := exists_bound_center X
  let g : Pr X.B → (Fin X.N → ℝ) → (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ) := fun j w => (C.Λ.Θ j w).comp ((𝒜.pr w).comp (C.Λ.Θ' j w))
  have hg : ∀ j, Continuous (g j) := fun j => ((C.Λ.smooth_Θ j).clm_comp (𝒜.smooth_pr.clm_comp (C.Λ.smooth_Θ' j))).continuous
  have g1 : ∀ j, ∀ q ∈ C.Λ.K j, g j (emC X.L q) = 1 := fun j q hq => ContinuousLinearMap.ext fun z => by
    obtain ⟨v, hv, hz⟩ := C.Λ.Θ'_ex j q hq z
    change C.Λ.Θ j _ (𝒜.pr _ (C.Λ.Θ' j _ z)) = z
    rw [hv, 𝒜.pr_tan, C.Λ.Θ_tan j q hq, hz]
  have h1 : ∀ j, ∃ r > 0, r ≤ 1 ∧ ∀ w ∈ closedBall (0 : Fin X.N → ℝ) (M + 1), ∀ w' ∈ closedBall (0 : Fin X.N → ℝ) (M + 1), dist w w' < r → dist (g j w) (g j w') < 1 := fun j => by
    obtain ⟨r, hr, h⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_closedBall (0 : Fin X.N → ℝ) (M + 1)).uniformContinuousOn_of_continuous (hg j).continuousOn) 1 one_pos
    exact ⟨min r 1, lt_min hr one_pos, min_le_right _ _, fun w hw w' hw' hd => h w hw w' hw' (hd.trans_le (min_le_left _ _))⟩
  choose r hr hr1 h2 using h1
  filter_upwards [eventually_all.2 fun j => eventually_wC_near X (hr j)] with p hp hpO y hy hyk j hj
  have hK := Fc.mem_K y hy j hj
  have h3 := hp j hpO y hy hyk
  have h4 := hM y hy
  have h5 : ‖wC X p y‖ ≤ M + 1 := by
    have := norm_le_norm_add_norm_sub' (wC X p y) (emC X.L (X.B.u y))
    rw [dist_eq_norm] at h3
    linarith [hr1 j]
  have h6 := h2 j _ (mem_closedBall_zero_iff.2 h5) (emC X.L (X.B.u y)) (mem_closedBall_zero_iff.2 (by linarith)) h3
  rw [g1 j _ hK, dist_eq_norm] at h6
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have h7 : 𝒜.aP (wC X p y) (idProd (C.Λ.Θ' j (wC X p y)) z) = 0 :=
    congrArg Prod.fst ((crdL X.N).symm.map_eq_zero_iff.1 ((crdCx X.N).map_eq_zero_iff.1 hz))
  rw [Ambient.aP, idProd_apply, idProd_apply] at h7
  have h8 : g j (wC X p y) z.2 = 0 := (congrArg (C.Λ.Θ j (wC X p y)) (congrArg Prod.snd h7)).trans (map_zero _)
  refine Prod.ext (Prod.ext_iff.1 h7).1 ?_
  by_contra h9
  have h10 := (g j (wC X p y) - 1).le_opNorm z.2
  rw [_root_.sub_apply, h8, zero_sub, norm_neg, one_apply_eq_self] at h10
  have h11 : 0 < ‖z.2‖ := norm_pos_iff.2 h9
  nlinarith

/-! ## 4. The values of `B(p) η`, and the condition on the necks -/

/-- For `s ≥ s₀ + 1` only `χ_j` is not zero, for the pair `j` of the neck, and `χ_j = 1`. -/
theorem χ_neck (i : (NodedSurface.sigma X.Y).nodes) (b : Bool) {z : ℝ × ℝ} (hz : Fc.s₀ + 1 ≤ z.1) (j : Pr X.B) [Decidable (j = pairOf X i)] : Fc.χ (neckPt X i b z) j = if j = pairOf X i then 1 else 0 := by
  obtain ⟨b', hb'⟩ := pairOf_spec X i b
  have h1 : Fc.χ (neckPt X i b z) = pairInd X ((X.𝓕.𝔅.necks X.hB).pt (i, b)) := by
    refine (Fc.cut.disc _ ((X.𝓕.𝔅.necks X.hB).mem _) z (by linarith [Fc.one_le])).trans ?_
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  rw [h1]
  by_cases hc : j = pairOf X i
  · subst hc; rw [if_pos rfl]; exact if_pos ⟨b', hb'⟩
  · rw [if_neg hc]
    refine if_neg ?_
    rintro ⟨b'', h2⟩
    exact hc (congrArg Prod.fst (pairPt_injective X.hB (h2.trans hb'.symm)))

/-- **Deep in the neck, `±(B(p) η)(∂_s)` is the image of `±Dκ_j(u₀) η(∂_s)`**. -/
theorem B_side {p : X.Sp 0} (hp : p ∈ X.O ∩ Fc.𝒱) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) {i : (NodedSurface.sigma X.Y).nodes} (hi : hatPar p.1 i ≠ 0) (b : Bool) {z : ℝ × ℝ} (hz : Fc.s₀ + 1 ≤ z.1)
    (hz' : z.1 < glLength (hatPar p.1 i) / 2 + 3) : sideF i b (Fc.B p η) z = lift C (pairOf X i) (wC X p (neckPt X i b z)) (side C i b η z) := by
  classical
  have h1 := Fc.one_le
  have hz0 : 0 ≤ z.1 := by linarith
  have hx : (X.𝓕.𝔅.necks X.hB).pt (i, b) ∈ (endSystem δ X.hB).pts := (X.𝓕.𝔅.necks X.hB).mem _
  have hy : neckPt X i b z ∉ (endSystem δ X.hB).pts := ((X.𝓕.𝔅.necks X.hB).disk (i, b)).polar_notMem hz0
  have hj : ∀ j, Fc.χ (neckPt X i b z) j = if j = pairOf X i then 1 else 0 := fun j => Fc.χ_neck i b hz j
  have h2 := Fc.B_disc p hp η _ hx z (by linarith) (neckPt X i b z) rfl ((neckPt_kept hi b hz0).2 hz')
  have h3 : 𝒜.aP (emC X.L (X.B.u (neckPt X i b z))) (evM 𝒜 h (neckPt X i b z) η (neckDs X i b z)) = evM 𝒜 h (neckPt X i b z) η (neckDs X i b z) :=
    (EndBundle.ev_mem_forms (B := mapBundle 𝒜 h) (hℓ := le_rfl) η).1.proj hy _
  obtain ⟨q, hq⟩ := wAt_mem hp.1 _ hy ((neckPt_kept hi b hz0).2 hz')
  have hq' : wC X p (neckPt X i b z) = emC X.L q := congrArg (crdN X.N) hq.symm
  have h4 : ∀ v, 𝒜.aP (emC X.L (X.B.u (neckPt X i b z))) v = v → upC 𝒜.aP 𝒜.aK (wC X p (neckPt X i b z)) (fibG C (wC X p (neckPt X i b z)) (emC X.L (X.B.u (neckPt X i b z))) (Fc.χ (neckPt X i b z)) v) =
      upC 𝒜.aP 𝒜.aK (wC X p (neckPt X i b z)) (idProd (C.Λ.Θ' (pairOf X i) (wC X p (neckPt X i b z))) (idProd (C.Λ.Θ (pairOf X i) (emC X.L (X.B.u (neckPt X i b z)))) v)) := fun v hv => by
    have e1 : ∑ j, Fc.χ (neckPt X i b z) j = 1 := by simp [hj]
    have e2 : ∑ j, Fc.χ (neckPt X i b z) j • chM C j (wC X p (neckPt X i b z)) (emC X.L (X.B.u (neckPt X i b z))) = chM C (pairOf X i) (wC X p (neckPt X i b z)) (emC X.L (X.B.u (neckPt X i b z))) := by
      simp [hj]
    have e3 : fibG C (wC X p (neckPt X i b z)) (emC X.L (X.B.u (neckPt X i b z))) (Fc.χ (neckPt X i b z)) v = 𝒜.aP (wC X p (neckPt X i b z)) (chM C (pairOf X i) (wC X p (neckPt X i b z)) (emC X.L (X.B.u (neckPt X i b z))) v) := by
      rw [fibG, fibM]
      dsimp only
      rw [e1, e2, sub_self, zero_smul, zero_add]
      change 𝒜.aP _ (chM C _ _ _ (𝒜.aP _ v)) + (1 - 𝒜.aP _) (v - 𝒜.aP _ v) = _
      rw [hv, sub_self, map_zero, add_zero]
    rw [e3, hq']
    refine ((fibLaw_ambient 𝒜 q).upC_P _).trans (congrArg _ ?_)
    rw [chM, idProd_apply, idProd_apply, idProd_apply]; rfl
  replace h2 := h2.trans (h4 _ h3)
  rw [side, map_smul]
  refine congrArg (sideSgn b • ·) ?_
  change crdCx X.N _ = crdCx X.N ((crdL X.N).symm _)
  exact congrArg _ (((crdL X.N).symm_apply_apply _).symm.trans (congrArg _ h2))

/-- The value `Dκ_j(u₀) η(∂_s)` determines `η` at the point. -/
theorem side_eq_zero_iff (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (i : (NodedSurface.sigma X.Y).nodes) (b : Bool) {z : ℝ × ℝ} (hz : 0 ≤ z.1) (hχ : Fc.χ (neckPt X i b z) (pairOf X i) ≠ 0) :
    side C i b η z = 0 ↔ evM 𝒜 h (neckPt X i b z) η = 0 := by
  have hy : neckPt X i b z ∉ (endSystem δ X.hB).pts := ((X.𝓕.𝔅.necks X.hB).disk (i, b)).polar_notMem hz
  refine ⟨fun h1 => ?_, fun h1 => by rw [side, h1]; simp⟩
  have h2 : idProd (C.Λ.Θ (pairOf X i) (emC X.L (X.B.u (neckPt X i b z)))) (evM 𝒜 h (neckPt X i b z) η (neckDs X i b z)) = 0 := (smul_eq_zero.1 h1).resolve_left (by cases b <;> simp [sideSgn])
  have h3 : 𝒜.aP (emC X.L (X.B.u (neckPt X i b z))) (evM 𝒜 h (neckPt X i b z) η (neckDs X i b z)) = evM 𝒜 h (neckPt X i b z) η (neckDs X i b z) :=
    (EndBundle.ev_mem_forms (B := mapBundle 𝒜 h) (hℓ := le_rfl) η).1.proj hy _
  obtain ⟨a, ξ, h4⟩ := 𝒜.exists_tv (q := X.B.u (neckPt X i b z)) (evM 𝒜 h (neckPt X i b z) η (neckDs X i b z))
  have h4' := h3.symm.trans h4
  have hK := Fc.mem_K _ hy _ hχ
  have h5 : evM 𝒜 h (neckPt X i b z) η (neckDs X i b z) = 0 := by
    have h2' := (congrArg (idProd (C.Λ.Θ (pairOf X i) (emC X.L (X.B.u (neckPt X i b z))))) h4').symm.trans h2
    rw [idProd_apply] at h2'
    have h6 : C.Λ.Θ (pairOf X i) (emC X.L (X.B.u (neckPt X i b z))) (tanMap E (emC X.L) (X.B.u (neckPt X i b z)) ξ) = 0 := congrArg Prod.snd h2'
    rw [C.Λ.Θ_tan _ _ hK] at h6
    have h7 := C.Λ.Θ'_chartD _ _ hK ξ
    rw [h6, map_zero] at h7
    exact h4'.trans (Prod.ext (Prod.ext_iff.1 h2').1 h7.symm)
  have h9 : (mapBundle 𝒜 h).ev le_rfl 0 (neckPt X i b z) 0 = 0 := map_zero _
  exact (form_ext_ds (EndBundle.ev_mem_forms (B := mapBundle 𝒜 h) (hℓ := le_rfl) η).1 (EndBundle.ev_mem_forms (B := mapBundle 𝒜 h) (hℓ := le_rfl) (m := 0) 0).1 ((X.𝓕.𝔅.necks X.hB).disk (i, b)) hz
    (h5.trans (congrArg (fun L : E2 →L[ℝ] _ => L (neckDs X i b z)) h9).symm)).trans h9

/-- **The condition on the fibre, on the necks.** For `p` near the centre: `ρ_a (B(p) η) = B(p) η`, and `η = 0` at the points not used for the glued surface, if and only if on all necks with `a_i ≠ 0` the pair of functions
`Dκ_j(u₀) η(∂_s)` on the two half-cylinders, with values in `ℝ × ℝ^{dim Q}`, is fixed by the hat projection `π̂_{a_i}`. -/
theorem eventually_hat_iff : ∀ᶠ p in 𝓝 X.center, p ∈ X.O → ∀ η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0,
    (hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar p.1) 0 (Fc.B p η) = Fc.B p η ∧ ∀ y ∉ (endSystem δ X.hB).pts, y ∉ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1) → evM 𝒜 h y η = 0) ↔
      ∀ i, hatPar p.1 i ≠ 0 → HatEq X.β (hatPar p.1 i) (side C i true η) (side C i false η) := by
  classical
  filter_upwards [Fc.nhds, Fc.eventually_injective, eventually_neckLength X (2 * Fc.s₀ + 8)] with p hp1 hp2 hp3 hp η
  have hp4 := mem_tgtSet hp
  have h0 := Fc.one_le
  -- points which are not used
  have hoff : (∀ y ∉ (endSystem δ X.hB).pts, y ∉ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1) → evM 𝒜 h y η = 0) ↔
      ∀ i, hatPar p.1 i ≠ 0 → ∀ b, ∀ z : ℝ × ℝ, glLength (hatPar p.1 i) / 2 + 3 ≤ z.1 → evM 𝒜 h (neckPt X i b z) η = 0 := by
    constructor
    · intro h1 i hi b z hz
      have hz0 : 0 ≤ z.1 := by linarith [hp3 i hi]
      exact h1 _ (((X.𝓕.𝔅.necks X.hB).disk (i, b)).polar_notMem hz0) fun hk => absurd ((neckPt_kept hi b hz0).1 hk) (not_lt.2 hz)
    · intro h1 y hy hyk
      simp only [EndSystem.Necks.kept, mem_ofPred_eq, not_forall, not_lt] at hyk
      obtain ⟨i, hi, b, z, hz, rfl, h2⟩ := hyk
      exact h1 i hi b z h2
  have hχ : ∀ i (b : Bool) (z : ℝ × ℝ), Fc.s₀ + 1 ≤ z.1 → Fc.χ (neckPt X i b z) (pairOf X i) ≠ 0 := fun i b z hz => by
    rw [Fc.χ_neck i b hz, if_pos rfl]; exact one_ne_zero
  have hside : ∀ i, hatPar p.1 i ≠ 0 → ∀ b (z : ℝ × ℝ), glLength (hatPar p.1 i) / 2 + 3 ≤ z.1 → (side C i b η z = 0 ↔ evM 𝒜 h (neckPt X i b z) η = 0) := fun i hi b z hz =>
    Fc.side_eq_zero_iff η i b (by linarith [hp3 i hi]) (hχ i b z (by linarith [hp3 i hi]))
  -- the comparison on one neck, for forms which vanish at the points not used
  have key : ∀ i, hatPar p.1 i ≠ 0 → (∀ b (z : ℝ × ℝ), glLength (hatPar p.1 i) / 2 + 3 ≤ z.1 → evM 𝒜 h (neckPt X i b z) η = 0) →
      (HatEq X.β (hatPar p.1 i) (side C i true η) (side C i false η) ↔ HatEq X.β (hatPar p.1 i) (sideF i true (Fc.B p η)) (sideF i false (Fc.B p η))) := fun i hi h1 => by
    have hR := hp3 i hi
    have hF : ∀ b (z : ℝ × ℝ), glLength (hatPar p.1 i) / 2 + 3 ≤ z.1 → sideF i b (Fc.B p η) z = 0 := fun b z hz => by
      rw [sideF, Fc.zero_B p hp4 η _ (((X.𝓕.𝔅.necks X.hB).disk (i, b)).polar_notMem (by linarith)) (h1 b z hz)]; simp
    have hab : ∀ {s : ℝ}, |s - glLength (hatPar p.1 i) / 2| < 3 → Fc.s₀ + 1 ≤ s ∧ s < glLength (hatPar p.1 i) / 2 + 3 := fun {s} hs => ⟨by linarith [(abs_lt.1 hs).1], by linarith [(abs_lt.1 hs).2]⟩
    have hinj : ∀ b (s t : ℝ), |s - glLength (hatPar p.1 i) / 2| < 3 → Injective (lift C (pairOf X i) (wC X p (neckPt X i b (s, t)))) := fun b s t hs => by
      have hs0 : 0 ≤ ((s, t) : ℝ × ℝ).1 := by change 0 ≤ s; linarith [(hab hs).1]
      exact hp2 hp _ (((X.𝓕.𝔅.necks X.hB).disk (i, b)).polar_notMem hs0) ((neckPt_kept hi b hs0).2 (hab hs).2) _ (hχ i b _ (hab hs).1)
    let T : Bool → ℝ × ℝ → (ℝ × (Fin (finrank ℝ E) → ℝ)) →ₗ[ℝ] (Fin (finrank ℝ (Cx (RN X.N))) → ℝ) := fun b z => (lift C (pairOf X i) (wC X p (neckPt X i b z))).toLinearMap
    refine hatEq_iff_of_map X.hβ (by linarith) (T true) (T false)
      (fun s t hs => ⟨Fc.B_side ⟨hp, hp1⟩ η hi true (hab hs).1 (hab hs).2, Fc.B_side ⟨hp, hp1⟩ η hi false (hab hs).1 (hab hs).2⟩)
      (fun s t hs => ⟨congrArg (fun w => (lift C (pairOf X i) w).toLinearMap) (wC_partner hp hi true hs), congrArg (fun w => (lift C (pairOf X i) w).toLinearMap) (wC_partner hp hi false hs)⟩)
      (fun s t hs => ⟨hinj true s t hs, hinj false s t hs⟩) fun s t hs => ⟨?_, ?_⟩
    · exact ⟨fun _ => hF true _ hs, fun _ => (hside i hi true _ hs).2 (h1 true _ hs)⟩
    · exact ⟨fun _ => hF false _ hs, fun _ => (hside i hi false _ hs).2 (h1 false _ hs)⟩
  rw [hoff, hatRho_iff hp]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    exact (key i hi (h2 i hi)).2 (h1 i hi)
  · intro h1
    have h2 : ∀ i, hatPar p.1 i ≠ 0 → ∀ b, ∀ z : ℝ × ℝ, glLength (hatPar p.1 i) / 2 + 3 ≤ z.1 → evM 𝒜 h (neckPt X i b z) η = 0 := fun i hi b z hz => by
      have h3 := (h1 i hi).1 z.1 z.2 hz
      cases b
      exacts [(hside i hi false z hz).1 h3.2, (hside i hi true z hz).1 h3.1]
    exact ⟨fun i hi => (key i hi (h2 i hi)).1 (h1 i hi), h2⟩

end FibreChange

/-! ## 5. The strong bundle -/

/-- **The strong bundle with the fibres on the necks in the charts `κ_j`.** It is the bundle `𝓜` of `SecCoord.exists_bundle_center`, over the retract in `ker conOp`: the fibre over `p` consists of the forms `η` along `ũ₀` such
that on every neck with `a_i ≠ 0` the pair of functions `Dκ_j(u₀) η(∂_s)` is fixed by the hat projection. -/
theorem SecCoord.exists_bundle_hat (Fc : FibreChange C) (D : X.CRData) {𝒱' : Set (X.Sp 0)} (h𝒱 : 𝒱' ∈ 𝓝 X.center) :
    ∃ (R : ScRetraction (KSrc X 𝒜 h) (kquad X 𝒜 h)) (𝒱 : Set (X.Sp 0)) (𝓑 : RetractBundle (KSrc X 𝒜 h) X.Fm (kquad X 𝒜 h) R.retract)
      (𝓜 : RetractBundle (KSrc X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl) (kquad X 𝒜 h) R.retract) (hO : ∀ p ∈ R.retract, C.fwd (inclK p) ∈ X.O ∩ Fc.𝒱),
      R.IsTame ∧ (∀ p, R p = C.kret p) ∧ R.retract = R.U ∩ C.kcore ∧ kcen X 𝒜 h ∈ R.retract ∧ IsOpen 𝒱 ∧ X.center ∈ 𝒱 ∧ 𝒱 ⊆ 𝒱' ∩ Fc.𝒱 ∧ C.fwd (inclK (kcen X 𝒜 h)) = X.center ∧
      (∀ p ∈ R.retract, C.fwd (inclK p) ∈ 𝒱 ∧ projK (C.inv (C.fwd (inclK p))) = p) ∧ (∀ w ∈ 𝒱 ∩ X.O, projK (C.inv w) ∈ R.retract ∧ C.fwd (inclK (projK (C.inv w))) = w) ∧
      (∀ p : R.retract, 𝓑.fib p = D.model.fib ⟨_, (hO p.1 p.2).1⟩) ∧ 𝓑.IsLocIsoOver D.model (fun p => C.fwd (inclK p)) 𝒱 ∧ 𝓑.IsSmoothSec (fun p => D.s (C.fwd (inclK p))) ∧
      (∀ (p : R.retract) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0), η ∈ 𝓜.fib p ↔
        ∀ i, hatPar (C.fwd (inclK p.1)).1 i ≠ 0 → HatEq X.β (hatPar (C.fwd (inclK p.1)).1 i) (side C i true η) (side C i false η)) ∧
      𝓑.IsFibIso 𝓜 (fun p => Fc.A (C.fwd (inclK p))) (fun p => Fc.B (C.fwd (inclK p))) ∧ 𝓜.IsSmoothSec (fun p => Fc.A (C.fwd (inclK p)) (D.s (C.fwd (inclK p)))) := by
  obtain ⟨R, 𝒱, 𝓑, 𝓜, hO, r1, r2, r3, r4, v1, v2, v3, f1, f2, f3, b1, b2, b3, m1, m2, m3⟩ := C.exists_bundle_center Fc D (inter_mem h𝒱 Fc.eventually_hat_iff)
  exact ⟨R, 𝒱, 𝓑, 𝓜, hO, r1, r2, r3, r4, v1, v2, v3.trans (inter_subset_inter_left _ inter_subset_left), f1, f2, f3, b1, b2, b3,
    fun p η => (m1 p η).trans ((v3 (f2 p.1 p.2).1).1.2 (hO p.1 p.2).1 η), m2, m3⟩

end SFT.Filler
