import SFT.Building.BuildingRetraction
import SFT.Building.MapPush
import SFT.Building.Constraints
import SFT.Orbit.ProperRetraction

/-!
# The retraction onto the maps with values in `ℝ × Q`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.3; *Polyfold and SFT Notes II* (arXiv 1808.04939),
Proposition 3.9 and Theorem 3.28; blueprint for the stable buildings, 8.1.

`τ` is the retraction of `BuildingRetraction.lean` on the triples `x = (r, a, ũ)`, for maps with values in `ℝ × ℝᴺ`; `ℛ` is a smooth map of `ℝᴺ` which on a neighbourhood of `φ(Q)` is a retraction
onto `φ(Q)` (`TargetProj`).

* **`tgt`**: `P = τ ∘ (Id × ℛ)_* ∘ τ`, on the set `tgtDom` of the points for which the values of the map of `τ(x)` lie near `φ(Q)`.
* **`glueAt_tgt`**: the glued map of `P(x)` is the glued map of `x`, composed with `Id × ℛ`.
* **`tgt_eq_iff`**: `P(x) = x` if and only if `τ(x) = x` and the glued map has values in `ℝ × Q`.
* **`tgtRet`**: `P` is an sc-smooth retraction on a relatively open subset of the partial quadrant `r ≥ 0`. It preserves `r`, `a` and the angles.
* **`tgtRetPar`**: the same with an additional finite dimensional factor on which `P` is the identity. This factor is for the parameter `v` of the structures `j(v)` of a family of domains:
  the gluing uses the structure `k` only through `hk : (𝔅.𝒟 c).AgreesOn (k c)`, `k = j` on the discs at the nodal points, and the structures `j(v)` of `BuildingFamily` have this property
  (`BuildingFamily.agrees_nodal`).
* `tgt_center`, **`eventually_tgtDom`**: the centre `(0, 0, v₀)`, and the points near it.
* **`eq_of_glueAt_eq_of_near`**: the gluing is injective on the image of `τ` near a point. In general two points of the image of `τ` with the same glued data differ by an element `l` of the
  lattice of the integral shifts of the phases and angles (`eq_of_glueAt_eq`). On the open set `nearPar v₀`, where the phases and angles differ from the ones of `v₀` by less than `1/2`, one has
  `l = 0`. A local model on a subset of `nearPar v₀` needs no quotient by the lattice.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General
open GWMemoir.Neck (fstSc sndSc expProfile glLength glTwist IsCutoff)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

/-! ## 1. The angles as real numbers -/

section Lattice

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {x x' : (GSp δ hB N) 0}

/-- **The phase shift of the coretraction is at most `1/2`.** -/
theorem abs_phaseShift_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {γ : C(S¹, V)} {A : AveragingCoordinate γ} {ε : ℝ}
    (hε : A.GoodRadius ε) (k : ℤ) (m : S¹) {e : C(S¹, V)} (he : ∀ t, ‖e t‖ ≤ ε / 2) : |phaseShift A hε.1 k m e| ≤ 1 / 2 := by
  rw [phaseShift_eq hε k m he, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / 2) fun t _ => ?_).trans (by norm_num)
  rw [Real.norm_eq_abs, abs_centeredLift]
  simpa using AddCircle.norm_le_half_period (1 : ℝ) (x := A.toFun (γ (k • (t : S¹) + m) + e t) - (k • (t : S¹) + m)) one_ne_zero

/-- On the domain of `τ` the real representative of the angle `m` moves by at most `1/2`. -/
theorem abs_phase_tau_le (hx : x ∈ tauDom hβ 𝔅 L hB) (z : IfacePair B) :
    |((ZSp.par (tauV hβ 𝔅 L hB x)).1 z).2.2.1 - ((ZSp.par x.2.2).1 z).2.2.1| ≤ 1 / 2 := by
  have h1 := (hx.1.2.2 z).1.2
  rw [par_tauV]
  change |((ZSp.par x.2.2).1 z).2.2.1 + avgPhase (ifRad_good L hB z) (ifaceOrb δ L hB z).k _ _ _ - ((ZSp.par x.2.2).1 z).2.2.1| ≤ 1 / 2
  rw [add_sub_cancel_left]
  exact abs_phaseShift_le (ifRad_good L hB z) _ _ fun t => (ContinuousMap.norm_coe_le_norm _ t).trans h1.le

lemma int_eq_zero {a : ℤ} (h : |(a : ℝ)| < 1) : a = 0 := by
  rw [← Int.cast_abs] at h
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h)

/-- **On points with the same parameters the glued map determines the value of `τ`**, without the integers of `tau_congr`: if `x` lies in the image of `τ`, and `x'` has the
same `r`, `a`, the same real parameters `(c, c', m, ϑ)` and the same glued map, then `τ(x') = x`. -/
theorem tau_eq_of_glueAt_eq (hx : x ∈ tauDom hβ 𝔅 L hB) (hx' : x' ∈ tauDom hβ 𝔅 L hB) (ht : tau hβ 𝔅 L hB x = x) (hr : x'.1 = x.1) (ha : x'.2.1 = x.2.1)
    (hp : ZSp.par x'.2.2 = ZSp.par x.2.2) (h : ∀ q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), q ∉ B.punct → glueAt β 𝔅 L hk x' q = glueAt β 𝔅 L hk x q) :
    tau hβ 𝔅 L hB x' = x := by
  have hg : ∀ p, glPar x' p = glPar x p := fun p => by simp only [glPar, ifPar, hr, ha, hp]
  obtain ⟨l, hl⟩ := tau_congr hβ hk hx hx' hr hg (fun z _ => by simp only [angleOf, hp]) h
  have ht' : tauV hβ 𝔅 L hB x = x.2.2 := congrArg (fun y : (GSp δ hB N) 0 => y.2.2) ht
  rw [ht'] at hl
  have h1 : ZSp.par (tauV hβ 𝔅 L hB x') = ZSp.par x.2.2 + l.vec := by rw [hl, ZSp.par_mk]
  have h2 : l = 0 := by
    refine Prod.ext (funext fun z => Prod.ext ?_ ?_) (funext fun z => ?_)
    · have h3 := abs_phase_tau_le hβ hx' z
      rw [h1, hp] at h3
      refine int_eq_zero (lt_of_le_of_lt (le_of_eq ?_) (h3.trans_lt (by norm_num)))
      change _ = |((ZSp.par x.2.2).1 z).2.2.1 + ((l.1 z).1 : ℝ) - ((ZSp.par x.2.2).1 z).2.2.1|
      rw [add_sub_cancel_left]
    · have h3 := congrArg (fun m : NPar B => (m.1 z).2.2.2) (par_tauV hβ 𝔅 L hB x')
      rw [h1] at h3
      have h4 : ((ZSp.par x.2.2).1 z).2.2.2 + ((l.1 z).2 : ℝ) = ((ZSp.par x'.2.2).1 z).2.2.2 := h3
      rw [hp] at h4
      exact_mod_cast add_eq_left.1 h4
    · have h3 := congrArg (fun m : NPar B => (m.2 z).2) (par_tauV hβ 𝔅 L hB x')
      rw [h1] at h3
      have h4 : ((ZSp.par x.2.2).2 z).2 + ((l.2 z) : ℝ) = ((ZSp.par x'.2.2).2 z).2 := h3
      rw [hp] at h4
      exact_mod_cast add_eq_left.1 h4
  have h3 : l.vec = 0 := by
    rw [h2]; simp only [Latt.vec, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.cast_zero]; rfl
  rw [h3, add_zero] at hl
  exact Prod.ext hr (Prod.ext ha (hl.trans rfl))

/-- **The points at which the real representatives of the angles differ by less than `1/2` from those of `v₀`.** -/
def nearPar (v₀ : (ZSp δ hB N) 0) : Set ((GSp δ hB N) 0) :=
  {x | ∀ z, |((ZSp.par x.2.2).1 z).2.2.1 - ((ZSp.par v₀).1 z).2.2.1| < 1 / 2 ∧ |((ZSp.par x.2.2).1 z).2.2.2 - ((ZSp.par v₀).1 z).2.2.2| < 1 / 2} ∩
    {x | ∀ z, |((ZSp.par x.2.2).2 z).2 - ((ZSp.par v₀).2 z).2| < 1 / 2}

theorem mem_nearPar (v₀ : (ZSp δ hB N) 0) {x : (GSp δ hB N) 0} (h : x.2.2 = v₀) : x ∈ nearPar v₀ := by
  subst h
  exact ⟨fun z => by constructor <;> rw [sub_self, abs_zero] <;> norm_num, fun z => by rw [sub_self, abs_zero]; norm_num⟩

theorem isOpen_nearPar (v₀ : (ZSp δ hB N) 0) : IsOpen (nearPar v₀) := by
  let _ := hB.fintypeFree
  have h0 : Continuous fun x : (GSp δ hB N) 0 => ZSp.par x.2.2 := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have h1 : ∀ z, Continuous fun x : (GSp δ hB N) 0 => (ZSp.par x.2.2).1 z := fun z => (continuous_apply z).comp (continuous_fst.comp h0)
  have h2 : ∀ z, Continuous fun x : (GSp δ hB N) 0 => (ZSp.par x.2.2).2 z := fun z => (continuous_apply z).comp (continuous_snd.comp h0)
  refine IsOpen.inter ?_ ?_
  · have : {x : (GSp δ hB N) 0 | ∀ z, |((ZSp.par x.2.2).1 z).2.2.1 - ((ZSp.par v₀).1 z).2.2.1| < 1 / 2 ∧ |((ZSp.par x.2.2).1 z).2.2.2 - ((ZSp.par v₀).1 z).2.2.2| < 1 / 2} =
        ⋂ z, ({x | |((ZSp.par x.2.2).1 z).2.2.1 - ((ZSp.par v₀).1 z).2.2.1| < 1 / 2} ∩ {x | |((ZSp.par x.2.2).1 z).2.2.2 - ((ZSp.par v₀).1 z).2.2.2| < 1 / 2}) := by
      ext; simp
    exact this.symm.subst (motive := IsOpen) (isOpen_iInter_of_finite fun z =>
      (isOpen_lt ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (h1 z)))).sub continuous_const).abs continuous_const).inter
        (isOpen_lt ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (h1 z)))).sub continuous_const).abs continuous_const))
  · have : {x : (GSp δ hB N) 0 | ∀ z, |((ZSp.par x.2.2).2 z).2 - ((ZSp.par v₀).2 z).2| < 1 / 2} = ⋂ z, {x | |((ZSp.par x.2.2).2 z).2 - ((ZSp.par v₀).2 z).2| < 1 / 2} := by
      ext; simp
    exact this.symm.subst (motive := IsOpen) (isOpen_iInter_of_finite fun z =>
      isOpen_lt ((continuous_snd.comp (h2 z)).sub continuous_const).abs continuous_const)

/-- **Near a point the gluing map is injective on the image of `τ`**, with no integers left: two points of the image of `τ` in `nearPar v₀` with the same gluing parameters, the same
angles where `r_m = 0`, and the same glued map are equal. -/
theorem eq_of_glueAt_eq_of_near {v₀ : (ZSp δ hB N) 0} (hn : x ∈ nearPar v₀) (hn' : x' ∈ nearPar v₀) (hx : x ∈ tauDom hβ 𝔅 L hB) (hx' : x' ∈ tauDom hβ 𝔅 L hB)
    (ht : tau hβ 𝔅 L hB x = x) (ht' : tau hβ 𝔅 L hB x' = x') (hr : x'.1 = x.1) (ha : ∀ p, glPar x' p = glPar x p)
    (hϑ : ∀ z : IfacePair B, x.1 (ifaceIdx hB z) = 0 → angleOf δ 𝔅 hB x'.2.2 z.1.1 z.1.2 = angleOf δ 𝔅 hB x.2.2 z.1.1 z.1.2)
    (h : ∀ q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), q ∉ B.punct → glueAt β 𝔅 L hk x' q = glueAt β 𝔅 L hk x q) : x' = x := by
  obtain ⟨l, hl⟩ := eq_of_glueAt_eq hβ hk hx hx' ht ht' hr ha hϑ h
  have h1 : ZSp.par x'.2.2 = ZSp.par x.2.2 + l.vec := by rw [hl, ZSp.par_mk]
  have key : ∀ {a b c : ℝ} {j : ℤ}, b = a + j → |a - c| < 1 / 2 → |b - c| < 1 / 2 → j = 0 := fun {a b c j} e h2 h3 => int_eq_zero (by
    rw [abs_lt] at h2 h3 ⊢; constructor <;> linarith)
  have h2 : l = 0 := by
    refine Prod.ext (funext fun z => Prod.ext ?_ ?_) (funext fun z => ?_)
    · exact key (congrArg (fun m : NPar B => (m.1 z).2.2.1) h1) (hn.1 z).1 (hn'.1 z).1
    · exact key (congrArg (fun m : NPar B => (m.1 z).2.2.2) h1) (hn.1 z).2 (hn'.1 z).2
    · exact key (congrArg (fun m : NPar B => (m.2 z).2) h1) (hn.2 z) (hn'.2 z)
  have h3 : l.vec = 0 := by
    rw [h2]; simp only [Latt.vec, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.cast_zero]; rfl
  rw [h3, add_zero] at hl
  refine Prod.ext hr (Prod.ext (funext fun e => ?_) (hl.trans rfl))
  have h4 := ha e.1
  rwa [glPar_node, glPar_node] at h4

end Lattice

/-! ## 2. The glued map in terms of the values of `τ(x)` -/

section Two

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {x : (GSp δ hB N) 0}

lemma glPar_congr {x x' : (GSp δ hB N) 0} (hr : x'.1 = x.1) (ha : x'.2.1 = x.2.1) (hp : ZSp.par x'.2.2 = ZSp.par x.2.2) (p : Sym2 (NodedSurface.sigma Y).S) :
    glPar x' p = glPar x p := by simp only [glPar, ifPar, hr, ha, hp]

lemma gluePar_congr' {x x' : (GSp δ hB N) 0} (hr : x'.1 = x.1) (ha : x'.2.1 = x.2.1) (hp : ZSp.par x'.2.2 = ZSp.par x.2.2) : gluePar x' = gluePar x := by
  funext c
  exact Subtype.ext (funext fun p => by simp only [gluePar, glPar_congr hr ha hp])

lemma mem_glueDom_congr {x x' : (GSp δ hB N) 0} (hr : x'.1 = x.1) (ha : x'.2.1 = x.2.1) (hp : ZSp.par x'.2.2 = ZSp.par x.2.2) (hx : x ∈ glueDom hB) : x' ∈ glueDom hB := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hx
  refine ⟨⟨fun e => ha ▸ h1 e, fun m => hr ▸ h2 m, fun z => ?_⟩, fun m => ?_⟩
  · have := h3 z
    rwa [ifPar, ← hr, ← hp] at this
  · exact hr ▸ h4 m

lemma tShift_add (a b : ℝ) (w : Tgt N) : tShift a (tShift b w) = tShift (b + a) w := Prod.ext (add_assoc _ _ _) rfl

lemma tShift_comb {s t : ℝ} (h : s + t = 1) (c : ℝ) (u v : Tgt N) : tShift c (s • u + t • v) = s • tShift c u + t • tShift c v := by
  refine Prod.ext ?_ rfl
  change s * u.1 + t * v.1 + c = s * (u.1 + c) + t * (v.1 + c)
  linear_combination (-c) * h

/-- **The glued map in terms of two values.** Let `x` lie in the domain of `τ`. For every point `q` of `S°` which is not a puncture there are points `q₁`, `q₂` and numbers
`c₁`, `c₂`, `t`, such that for all maps `v'` with the parameters of `τ(x)` the glued map of `(r, a, v')` at `q` is `t (c₁ ∗ v'(q₁)) + (1 - t) (c₂ ∗ v'(q₂))`; and for `v' = τ(x)`
both terms which are present are equal to the glued map of `x`. -/
theorem exists_two_points (hx : x ∈ tauDom hβ 𝔅 L hB) {q : (NodedSurface.sigma Y).S} (hd : q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x)) (hq : q ∉ B.punct) :
    ∃ (q₁ q₂ : (NodedSurface.sigma Y).S) (c₁ c₂ t : ℝ), q₁ ∉ B.punct ∧ q₂ ∉ B.punct ∧
      (∀ v' : (ZSp δ hB N) 0, ZSp.par v' = ZSp.par (tauV hβ 𝔅 L hB x) → glueAt β 𝔅 L hk (x.1, x.2.1, v') q =
        t • tShift c₁ (mapOf δ 𝔅 L hB v' q₁) + (1 - t) • tShift c₂ (mapOf δ 𝔅 L hB v' q₂)) ∧
      (t ≠ 0 → tShift c₁ (mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) q₁) = glueAt β 𝔅 L hk x q) ∧
      (t ≠ 1 → tShift c₂ (mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) q₂) = glueAt β 𝔅 L hk x q) := by
  have hx' := mem_glueDom_of_tauDom hx
  have hdom : ∀ v' : (ZSp δ hB N) 0, ZSp.par v' = ZSp.par (tauV hβ 𝔅 L hB x) → ((x.1, x.2.1, v') : (GSp δ hB N) 0) ∈ glueDom hB := fun v' hv' =>
    mem_glueDom_congr (x := tau hβ 𝔅 L hB x) rfl rfl hv' (mem_glueDom_of_tauDom (tau_mem hx))
  have hgl : ∀ v' : (ZSp δ hB N) 0, ZSp.par v' = ZSp.par (tauV hβ 𝔅 L hB x) → ∀ j, pairGl ((x.1, x.2.1, v') : (GSp δ hB N) 0) j = pairGl x j := fun v' hv' j => by
    rw [pairGl_eq, glPar_congr (x := tau hβ 𝔅 L hB x) (x' := (x.1, x.2.1, v')) rfl rfl hv', glPar_tau, ← pairGl_eq]
  rcases dom_cases (𝔅 := 𝔅) hx' hd with h | ⟨j, b, p, h0, hp, hp', rfl⟩
  · refine ⟨q, q, gluedShift x.1 (flo hB q), gluedShift x.1 (flo hB q), 1, hq, hq, fun v' hv' => ?_, fun _ => ?_, fun h1 => absurd rfl h1⟩
    · rw [one_smul, sub_self, zero_smul, add_zero]
      exact glueAt_off hβ hk (hdom v' hv') (fun j hj => h j (by rwa [hgl v' hv'] at hj)) hq
    · rw [mapOf_tau_offGlued hβ hx h hq]
      exact (glueAt_off hβ hk hx' h hq).symm
  · rcases j with z | e
    · have hr := (pairGl_iface_ne hx').1 h0
      have hr' : 0 < x.1 (ifaceIdx hB z) := (hx.2 _).lt_of_ne' hr
      have key : ∀ (p : ℝ × ℝ) (_ : 0 ≤ p.1) (_ : p.1 ≤ glLength (pairGl x (.inl z))) (q : (NodedSurface.sigma Y).S),
          (∀ v' : (ZSp δ hB N) 0, ZSp.par v' = ZSp.par (tauV hβ 𝔅 L hB x) → glueAt β 𝔅 L hk (x.1, x.2.1, v') q = tShift (lowShift x z)
            (ifNeck β (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (x.1 (ifaceIdx hB z)) (ifPar hB z v') (ifaceH 𝔅 L hB z v') p)) →
          glueAt β 𝔅 L hk x q = tShift (lowShift x z)
            (ifNeck β (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (x.1 (ifaceIdx hB z)) (ifPar hB z x.2.2) (ifaceH 𝔅 L hB z x.2.2) p) →
          ∃ (q₁ q₂ : (NodedSurface.sigma Y).S) (c₁ c₂ t : ℝ), q₁ ∉ B.punct ∧ q₂ ∉ B.punct ∧
            (∀ v' : (ZSp δ hB N) 0, ZSp.par v' = ZSp.par (tauV hβ 𝔅 L hB x) → glueAt β 𝔅 L hk (x.1, x.2.1, v') q =
              t • tShift c₁ (mapOf δ 𝔅 L hB v' q₁) + (1 - t) • tShift c₂ (mapOf δ 𝔅 L hB v' q₂)) ∧
            (t ≠ 0 → tShift c₁ (mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) q₁) = glueAt β 𝔅 L hk x q) ∧
            (t ≠ 1 → tShift c₂ (mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) q₂) = glueAt β 𝔅 L hk x q) := by
        intro p hp hp' q hv hxq
        set R := glLength (pairGl x (.inl z)) with hR
        have hp2 : 0 ≤ R - p.1 := by linarith
        have hs := hβ.symm (p.1 - R / 2)
        refine ⟨(NodedSurface.sigma Y).polar (𝔅.chart z.1.1) p, (NodedSurface.sigma Y).polar (𝔅.chart z.1.2) (R - p.1, glTwist (pairGl x (.inl z)) - p.2),
          lowShift x z, expProfile (x.1 (ifaceIdx hB z)) + lowShift x z, β (p.1 - R / 2), polar_pair_notMem (hB := hB) (.inl z) false hp,
          polar_pair_notMem (hB := hB) (.inl z) true (p := (_, _)) hp2, fun v' hv' => ?_, fun ht => ?_, fun ht => ?_⟩
        · have e1 : parGl (ifaceOrb δ L hB z).T (x.1 (ifaceIdx hB z), ifPar hB z v') = pairGl x (.inl z) := hgl v' hv' (.inl z)
          rw [hv v' hv', ifNeck, e1, tShift_comb (by linarith), tShift_add, mapOf_lower 𝔅 L z v' hp, mapOf_upper 𝔅 L z v' (p := (_, _)) hp2,
            show 1 - β (p.1 - R / 2) = β (-(p.1 - R / 2)) by linarith]
          rfl
        · rw [mapOf_tau_lower hx z hp, hxq]
          refine congrArg _ (ifX_ifCo _ hβ (ifRad_good L hB z) hr' (mem_corePar hx z) _ hp ?_)
          by_contra h1
          exact ht (hβ.zero_of_ge (by have : R / 2 + 1 < p.1 := not_le.1 h1; linarith))
        · rw [mapOf_tau_upper hx z (p := (_, _)) hp2, hxq, ← tShift_add]
          refine congrArg _ ((ifY_ifCo (mem_ifaceOrb δ L hB z) hβ (ifRad_good L hB z) hr' (mem_corePar hx z) (ifaceH 𝔅 L hB z x.2.2) (p := (_, _)) hp2 ?_).trans ?_)
          · by_contra h1
            have h2 : R / 2 + 1 < R - p.1 := not_le.1 h1
            exact ht (hβ.one_of_le _ (by linarith))
          · exact congrArg _ (Prod.ext (sub_sub_cancel _ _) (sub_sub_cancel _ _))
      have h1 := glueAt_iface hβ hk (L := L) (𝔅 := 𝔅) hx' z hr hp hp'
      have h2 := fun v' hv' => glueAt_iface hβ hk (L := L) (𝔅 := 𝔅) (hdom v' hv') z hr hp (by rw [hgl v' hv']; exact hp')
      cases b
      · exact key p hp hp'.le _ (fun v' hv' => (h2 v' hv').1) h1.1
      · refine key (_, _) (by simp only; linarith) (by simp only; linarith) _ (fun v' hv' => ?_) h1.2
        have h3 := (h2 v' hv').2
        rw [hgl v' hv'] at h3
        exact h3
    · have key : ∀ (p : ℝ × ℝ) (_ : 0 ≤ p.1) (_ : p.1 ≤ glLength (x.2.1 e)) (q : (NodedSurface.sigma Y).S),
          (∀ v' : (ZSp δ hB N) 0, ZSp.par v' = ZSp.par (tauV hβ 𝔅 L hB x) → glueAt β 𝔅 L hk (x.1, x.2.1, v') q = tShift (gluedShift x.1 (flo hB (nodeL e)))
            (nodeZ β (x.2.1 e) (ndIn 𝔅 L hB e (x.1, x.2.1, v')).1 (ndIn 𝔅 L hB e (x.1, x.2.1, v')).2 p)) →
          glueAt β 𝔅 L hk x q = tShift (gluedShift x.1 (flo hB (nodeL e))) (nodeZ β (x.2.1 e) (ndIn 𝔅 L hB e x).1 (ndIn 𝔅 L hB e x).2 p) →
          ∃ (q₁ q₂ : (NodedSurface.sigma Y).S) (c₁ c₂ t : ℝ), q₁ ∉ B.punct ∧ q₂ ∉ B.punct ∧
            (∀ v' : (ZSp δ hB N) 0, ZSp.par v' = ZSp.par (tauV hβ 𝔅 L hB x) → glueAt β 𝔅 L hk (x.1, x.2.1, v') q =
              t • tShift c₁ (mapOf δ 𝔅 L hB v' q₁) + (1 - t) • tShift c₂ (mapOf δ 𝔅 L hB v' q₂)) ∧
            (t ≠ 0 → tShift c₁ (mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) q₁) = glueAt β 𝔅 L hk x q) ∧
            (t ≠ 1 → tShift c₂ (mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) q₂) = glueAt β 𝔅 L hk x q) := by
        intro p hp hp' q hv hxq
        set R := glLength (x.2.1 e) with hR
        have hp2 : 0 ≤ R - p.1 := by linarith
        have hs := hβ.symm (p.1 - R / 2)
        refine ⟨(NodedSurface.sigma Y).polar (𝔅.chart (nodeL e)) p, (NodedSurface.sigma Y).polar (𝔅.chart (nodeR e)) (R - p.1, glTwist (x.2.1 e) - p.2),
          gluedShift x.1 (flo hB (nodeL e)), gluedShift x.1 (flo hB (nodeL e)), β (p.1 - R / 2), polar_pair_notMem (hB := hB) (.inr e) false hp,
          polar_pair_notMem (hB := hB) (.inr e) true (p := (_, _)) hp2, fun v' hv' => ?_, fun ht => ?_, fun ht => ?_⟩
        · rw [hv v' hv', nodeZ, tShift_comb (by linarith), mapOf_nodeX 𝔅 L (node_mem e) (nodeL_notMem e) v' hp,
            mapOf_nodeY 𝔅 L (node_mem e) (nodeL_notMem e) v' (p := (_, _)) hp2, show 1 - β (p.1 - R / 2) = β (-(p.1 - R / 2)) by linarith]
          rfl
        · rw [mapOf_tau_nodeL hx e hp, hxq]
          refine congrArg _ (nodeX_nodeCo hβ h0 (hx.1.2.1 e) _ _ hp ?_)
          by_contra h1
          exact ht (hβ.zero_of_ge (by have : R / 2 + 1 < p.1 := not_le.1 h1; linarith))
        · rw [mapOf_tau_nodeR hx e (p := (_, _)) hp2, hxq]
          refine congrArg _ ((nodeY_nodeCo hβ h0 (hx.1.2.1 e) _ _ (p := (_, _)) hp2 ?_).trans ?_)
          · by_contra h1
            have h2 : R / 2 + 1 < R - p.1 := not_le.1 h1
            exact ht (hβ.one_of_le _ (by linarith))
          · exact congrArg _ (Prod.ext (sub_sub_cancel _ _) (sub_sub_cancel _ _))
      have h1 := glueAt_node hβ hk (L := L) (𝔅 := 𝔅) hx' e h0 hp hp'
      have h2 := fun v' hv' => glueAt_node hβ hk (L := L) (𝔅 := 𝔅) (hdom v' hv') e h0 hp hp'
      have hp3 : p.1 < glLength (x.2.1 e) := hp'
      cases b
      · exact key p hp hp3.le _ (fun v' hv' => (h2 v' hv').1) h1.1
      · exact key (glLength (x.2.1 e) - p.1, glTwist (x.2.1 e) - p.2) (by simp only; linarith) (by simp only; linarith) _ (fun v' hv' => (h2 v' hv').2) h1.2

end Two

/-! ## 3. The projection to `ℝ × Q` -/

section Proj

/-- **A smooth map `ℛ` of `ℝᴺ` which retracts the open set `O₁ ⊃ φ(Q)` onto `φ(Q)`.** -/
structure TargetProj (L : BaseLoops B N) where
  toFun : RN N → RN N
  nhd : Set (RN N)
  smooth : ContDiff ℝ ∞ toFun
  isOpen_nhd : IsOpen nhd
  range_subset : range L.emb ⊆ nhd
  apply_emb : ∀ q, toFun (L.emb q) = L.emb q
  mem_range : ∀ y ∈ nhd, toFun y ∈ range L.emb

/-- For a compact manifold `Q` there is such a map. -/
theorem nonempty_targetProj [CompactSpace Q] (L : BaseLoops B N) : Nonempty (TargetProj L) := by
  obtain ⟨ℛ, O₁, h1, h2, h3, h4, h5⟩ := exists_contDiff_retraction (IsProperEmbedding.of_compactSpace L.smooth L.embedding.injective L.immersion)
  exact ⟨⟨ℛ, O₁, h1, h2, h3, h4, h5⟩⟩

variable (𝔅 : BuildingDisks B) {L : BaseLoops B N} (R : TargetProj L) (hB : B.IsBuilding 3 (δ.δ 0).δ)

lemma TargetProj.apply_of_mem {y : RN N} (h : y ∈ range L.emb) : R.toFun y = y := by
  obtain ⟨q, rfl⟩ := h; exact R.apply_emb q

/-- **The map `ũ ↦ (Id × ℛ) ∘ ũ`** on the space of maps. -/
def pushV : (ZSp δ hB N) 0 → (ZSp δ hB N) 0 := (exists_mapPush 𝔅 L L hB R.smooth fun z _ t => R.apply_emb (L.γ z t)).choose

theorem isScSmooth_pushV : IsScSmooth (E := ZSp δ hB N) (F := ZSp δ hB N) univ (pushV 𝔅 R hB) :=
  (exists_mapPush 𝔅 L L hB R.smooth fun z _ t => R.apply_emb (L.γ z t)).choose_spec.1

theorem par_pushV (v : (ZSp δ hB N) 0) : ZSp.par (pushV 𝔅 R hB v) = ZSp.par v :=
  (exists_mapPush 𝔅 L L hB R.smooth fun z _ t => R.apply_emb (L.γ z t)).choose_spec.2.1 v

theorem mapOf_pushV (v : (ZSp δ hB N) 0) {y : (NodedSurface.sigma Y).S} (hy : y ∉ B.punct) :
    mapOf δ 𝔅 L hB (pushV 𝔅 R hB v) y = ((mapOf δ 𝔅 L hB v y).1, R.toFun (mapOf δ 𝔅 L hB v y).2) :=
  (exists_mapPush 𝔅 L L hB R.smooth fun z _ t => R.apply_emb (L.γ z t)).choose_spec.2.2 v y hy

/-- If the values of `ũ` lie in `ℝ × Q`, then `ũ` does not change. -/
theorem pushV_eq_self {v : (ZSp δ hB N) 0} (h : ∀ y ∉ B.punct, (mapOf δ 𝔅 L hB v y).2 ∈ range L.emb) : pushV 𝔅 R hB v = v :=
  Constraints.ext_mapOf (𝔅 := 𝔅) (L := L) (par_pushV 𝔅 R hB v) fun y hy => by rw [mapOf_pushV 𝔅 R hB v hy, R.apply_of_mem (h y hy)]

/-- The same map on the triples `(r, a, ũ)`. -/
def pushG (x : (GSp δ hB N) 0) : (GSp δ hB N) 0 := (x.1, x.2.1, pushV 𝔅 R hB x.2.2)

theorem isScSmooth_pushG : IsScSmooth (E := GSp δ hB N) (F := GSp δ hB N) univ (pushG 𝔅 R hB) := by
  have hu := isScDomain_univ (GSp δ hB N)
  exact isScSmooth_gR.scPair hu (isScSmooth_gA.scPair hu (IsScSmooth.comp hu (isScDomain_univ _) (isScSmooth_pushV 𝔅 R hB) isScSmooth_gV (mapsTo_univ _ _)))

variable (L) in
/-- The maps with values in `ℝ × O` on the punctured surface. -/
def tgtSet (O : Set (RN N)) : Set ((ZSp δ hB N) 0) := {v | ∀ y ∉ B.punct, (mapOf δ 𝔅 L hB v y).2 ∈ O}

lemma continuous_uncurry_comp {Z T U V : Type*} [TopologicalSpace Z] [TopologicalSpace T] [TopologicalSpace U] [TopologicalSpace V] {g : T → U → V}
    (hg : Continuous fun q : T × U => g q.1 q.2) {f : Z → T} (hf : Continuous f) : Continuous fun q : Z × U => g (f q.1) q.2 :=
  hg.comp ((hf.comp continuous_fst).prodMk continuous_snd)

theorem continuous_evT : Continuous fun q : (ZSp δ hB N) 0 × (NodedSurface.sigma Y).S =>
    (endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 q.2 (ZSp.rest q.1) :=
  continuous_uncurry_comp (g := fun v y => (endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 y v)
    ((endSystem δ hB).continuous_ev_prod (ℝ × RN N) (by norm_num)) (continuous_of_isScSmooth (isScSmooth_rest hB))

/-- `(ũ, y) ↦ ũ(y)` is continuous off the punctures. -/
theorem continuousAt_mapOf {z : (NodedSurface.sigma Y).S} (hz : z ∉ B.punct) (v₀ : (ZSp δ hB N) 0) :
    ContinuousAt (fun q : (ZSp δ hB N) 0 × (NodedSurface.sigma Y).S => mapOf δ 𝔅 L hB q.1 q.2) (v₀, z) := by
  let _ := hB.fintypeFree
  have hpar : Continuous fun v : (ZSp δ hB N) 0 => ZSp.par v := continuous_fst
  have h2 : ContinuousAt (fun q : NPar B × (NodedSurface.sigma Y).S => stdMap 𝔅 L q.1 q.2) (ZSp.par v₀, z) :=
    (contMDiffAt_stdMap hB (𝔅 := 𝔅) (L := L) (q := (ZSp.par v₀, z)) hz).continuousAt
  have h3 : ContinuousAt (fun q : (ZSp δ hB N) 0 × (NodedSurface.sigma Y).S => stdMap 𝔅 L (ZSp.par q.1) q.2) (v₀, z) :=
    ContinuousAt.comp (f := fun q : (ZSp δ hB N) 0 × (NodedSurface.sigma Y).S => (ZSp.par q.1, q.2)) (x := (v₀, z)) h2
      ((hpar.comp continuous_fst).prodMk continuous_snd).continuousAt
  exact ((continuous_evT hB).continuousAt.add h3).congr (Eventually.of_forall fun q => (mapOf_eq hB q.1 q.2).symm)

/-- Near a puncture the points have polar coordinates with `s ≥ 1`. -/
lemma eventually_polar_of_pt (e : PEnd B) : ∀ᶠ y in 𝓝 e.pt, ∃ p : ℝ × ℝ, y = e.pt ∨ 1 ≤ p.1 ∧ y = (NodedSurface.sigma Y).polar (𝔅.chart e.pt) p := by
  have hd := chart_hol (𝔅 := 𝔅) e.pt
  have h5 : (𝔅.chart e.pt) ⁻¹' ball 0 (Real.exp (-2 * Real.pi)) ∈ 𝓝 e.pt :=
    ((𝔅.chart e.pt).continuousAt hd.1).preimage_mem_nhds (by rw [hd.2.1]; exact ball_mem_nhds _ (Real.exp_pos _))
  filter_upwards [h5, (𝔅.chart e.pt).open_source.mem_nhds hd.1] with y hy hys
  by_cases h0 : 𝔅.chart e.pt y = 0
  · exact ⟨0, Or.inl ((𝔅.chart e.pt).injOn hys hd.1 (h0.trans hd.2.1.symm))⟩
  · obtain ⟨p, hp, -⟩ := exists_expPolar_eq h0
    have hy1 := mem_ball_zero_iff.1 hy
    rw [← hp, GWMemoir.norm_expPolar, Real.exp_lt_exp] at hy1
    exact ⟨p, Or.inr ⟨by nlinarith [Real.pi_pos], by rw [NodedSurface.polar, hp, (𝔅.chart e.pt).left_inv hys]⟩⟩

/-- Near a puncture the values lie near the periodic orbit. -/
theorem eventually_mapOf_pt {O : Set (RN N)} (hO : IsOpen O) (hs : range L.emb ⊆ O) (v₀ : (ZSp δ hB N) 0) (e : PEnd B) :
    ∀ᶠ q : (ZSp δ hB N) 0 × (NodedSurface.sigma Y).S in 𝓝 (v₀, e.pt), q.2 ∉ B.punct → (mapOf δ 𝔅 L hB q.1 q.2).2 ∈ O := by
  have hγ : Continuous fun t : S¹ => L.emb (L.γ e.pt t) := continuous_coinduced_dom.2 (L.contDiff hB e.pt_mem).continuous
  obtain ⟨ε, hε, h1⟩ := (isCompact_range hγ).exists_thickening_subset_open hO (by rintro _ ⟨t, rfl⟩; exact hs (mem_range_self _))
  have h2 : (endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 e.pt (ZSp.rest v₀) = 0 :=
    (EndSystem.mem_maps.1 (EndSystem.ev_mem (W := endSystem δ hB) (hℓ := by norm_num) (ZSp.rest v₀))).2.1 e.pt e.pt_mem
  have h3 : ∀ᶠ q : (ZSp δ hB N) 0 × (NodedSurface.sigma Y).S in 𝓝 (v₀, e.pt), ‖(endSystem δ hB).ev (ℝ × RN N) (ℓ := 3) (by norm_num) 0 q.2 (ZSp.rest q.1)‖ < ε := by
    refine (continuous_evT hB).norm.continuousAt.eventually_lt continuousAt_const ?_
    simp only [h2, norm_zero, hε]
  filter_upwards [h3, (continuous_snd.tendsto (v₀, e.pt)).eventually (eventually_polar_of_pt 𝔅 e)] with q hq ⟨p, hp⟩ hq'
  rcases hp with hp | ⟨hp, hp'⟩
  · exact absurd (hp ▸ e.pt_mem) hq'
  · refine h1 (mem_thickening_iff.2 ⟨_, mem_range_self ((e.sgn * covOf B e.pt * p.2 + e.phase (ZSp.par q.1) : ℝ) : S¹), ?_⟩)
    have h5 : (stdMap 𝔅 L (ZSp.par q.1) q.2).2 = L.emb (L.γ e.pt ((e.sgn * covOf B e.pt * p.2 + e.phase (ZSp.par q.1) : ℝ) : S¹)) := by
      rw [hp', stdMap_polar hB _ e (by linarith), Real.smoothTransition.one_of_one_le hp, one_smul]; rfl
    rw [mapOf_eq, dist_eq_norm, Prod.snd_add, h5, add_sub_cancel_right]
    exact (norm_snd_le _).trans_lt hq

/-- **For open `O ⊃ φ(Q)` this set is open.** -/
theorem isOpen_tgtSet {O : Set (RN N)} (hO : IsOpen O) (hs : range L.emb ⊆ O) : IsOpen (tgtSet 𝔅 L hB O) := by
  refine isOpen_iff_mem_nhds.2 fun v₀ hv₀ => ?_
  refine (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := v₀) (P := fun v y => y ∉ B.punct → (mapOf δ 𝔅 L hB v y).2 ∈ O)
    fun z _ => ?_).mono fun v hv y => hv y (mem_univ _)
  by_cases hz : z ∈ B.punct
  · obtain ⟨e, rfl⟩ := PEnd.exists_pt hz
    exact eventually_mapOf_pt 𝔅 hB hO hs v₀ e
  · exact ((continuous_snd.continuousAt.comp (continuousAt_mapOf 𝔅 (L := L) hB hz v₀)).eventually (hO.mem_nhds (hv₀ z hz))).mono fun q hq _ => hq

end Proj

/-! ### Relatively open sets -/

/-- The preimage of an open set under a continuous map on a relatively open set is relatively open. -/
theorem _root_.Polyfold.IsRelOpenInQuadrant.inter_preimage {E : ScBanach} {C U : Set (E 0)} (hU : IsRelOpenInQuadrant E C U) {Z : Type*} [TopologicalSpace Z] {f : E 0 → Z}
    (hf : ContinuousOn f U) {W : Set Z} (hW : IsOpen W) : IsRelOpenInQuadrant E C (U ∩ f ⁻¹' W) := by
  obtain ⟨h1, O, hO, rfl⟩ := hU
  obtain ⟨V, hV, h2⟩ := continuousOn_iff'.1 hf W hW
  refine ⟨h1, O ∩ V, hO.inter hV, ?_⟩
  rw [inter_comm, h2]
  ext x
  constructor
  · exact fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩
  · exact fun h => ⟨h.1.2, h.1.1, h.2⟩

/-! ## 4. The retraction `P = τ ∘ (Id × ℛ)_* ∘ τ` -/

section Tgt

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (𝔅 : BuildingDisks B) {L : BaseLoops B N} (R : TargetProj L) (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-- **`P = τ ∘ (Id × ℛ)_* ∘ τ`.** -/
def tgt (x : (GSp δ hB N) 0) : (GSp δ hB N) 0 := tau hβ 𝔅 L hB (pushG 𝔅 R hB (tau hβ 𝔅 L hB x))

/-- The open set `𝒱_Q`: the values of the map of `τ(x)` lie in `ℝ × O₁`, and `(Id × ℛ) ∘ τ(x)` lies in the domain of `τ`. -/
def tgtVal : Set ((GSp δ hB N) 0) :=
  {x | x ∈ tauDom hβ 𝔅 L hB ∧ tauV hβ 𝔅 L hB x ∈ tgtSet 𝔅 L hB R.nhd ∧ pushG 𝔅 R hB (tau hβ 𝔅 L hB x) ∈ tauOpen hβ 𝔅 L hB}

/-- **The domain `𝒱'_Q = {x ∈ 𝒱_Q | P(x) ∈ 𝒱_Q}`** of the retraction. -/
def tgtDom : Set ((GSp δ hB N) 0) := {x | x ∈ tgtVal hβ 𝔅 R hB ∧ tgt hβ 𝔅 R hB x ∈ tgtVal hβ 𝔅 R hB}

variable {hβ 𝔅 R hB} {x : (GSp δ hB N) 0}

@[simp] lemma tgt_r (x : (GSp δ hB N) 0) : (tgt hβ 𝔅 R hB x).1 = x.1 := rfl
@[simp] lemma tgt_a (x : (GSp δ hB N) 0) : (tgt hβ 𝔅 R hB x).2.1 = x.2.1 := rfl

lemma pushG_mem (hx : x ∈ tgtVal hβ 𝔅 R hB) : pushG 𝔅 R hB (tau hβ 𝔅 L hB x) ∈ tauDom hβ 𝔅 L hB := ⟨hx.2.2, hx.1.2⟩

lemma tgt_mem_tauDom (hx : x ∈ tgtVal hβ 𝔅 R hB) : tgt hβ 𝔅 R hB x ∈ tauDom hβ 𝔅 L hB := tau_mem (pushG_mem hx)

/-- The image of `P` lies in the image of `τ`. -/
theorem tau_tgt (hx : x ∈ tgtVal hβ 𝔅 R hB) : tau hβ 𝔅 L hB (tgt hβ 𝔅 R hB x) = tgt hβ 𝔅 R hB x := tau_tau (pushG_mem hx)

/-- `P ∘ τ = P`. -/
theorem tgt_tau (hx : x ∈ tauDom hβ 𝔅 L hB) : tgt hβ 𝔅 R hB (tau hβ 𝔅 L hB x) = tgt hβ 𝔅 R hB x := by rw [tgt, tgt, tau_tau hx]

lemma glPar_pushG (y : (GSp δ hB N) 0) (p : Sym2 (NodedSurface.sigma Y).S) : glPar (pushG 𝔅 R hB y) p = glPar y p :=
  glPar_congr (x := y) (x' := pushG 𝔅 R hB y) rfl rfl (par_pushV 𝔅 R hB _) p

/-- **`P` does not change the gluing parameters.** -/
theorem glPar_tgt (x : (GSp δ hB N) 0) (p : Sym2 (NodedSurface.sigma Y).S) : glPar (tgt hβ 𝔅 R hB x) p = glPar x p := by
  rw [tgt, glPar_tau, glPar_pushG, glPar_tau]

theorem gluePar_tgt (x : (GSp δ hB N) 0) : gluePar (tgt hβ 𝔅 R hB x) = gluePar x := by
  funext c
  exact Subtype.ext (funext fun p => by simp only [gluePar, glPar_tgt])

lemma gluePar_pushG_tau (x : (GSp δ hB N) 0) : gluePar (pushG 𝔅 R hB (tau hβ 𝔅 L hB x)) = gluePar x := by
  funext c
  exact Subtype.ext (funext fun p => by simp only [gluePar, glPar_pushG, glPar_tau])

/-- `ϑ` does not change. -/
lemma theta_tgt (x : (GSp δ hB N) 0) (z : IfacePair B) : ((ZSp.par (tgt hβ 𝔅 R hB x).2.2).1 z).2.2.2 = ((ZSp.par x.2.2).1 z).2.2.2 := by
  have h1 : ∀ y : (GSp δ hB N) 0, ((ZSp.par (tauV hβ 𝔅 L hB y)).1 z).2.2.2 = ((ZSp.par y.2.2).1 z).2.2.2 := fun y => by rw [par_tauV]; rfl
  refine (h1 _).trans ((congrArg (fun m : NPar B => (m.1 z).2.2.2) (par_pushV 𝔅 R hB (tauV hβ 𝔅 L hB x))).trans (h1 x))

/-- **`P` does not change the angles at the interfaces.** -/
theorem angleOf_tgt (x : (GSp δ hB N) 0) (z z' : (NodedSurface.sigma Y).S) : angleOf δ 𝔅 hB (tgt hβ 𝔅 R hB x).2.2 z z' = angleOf δ 𝔅 hB x.2.2 z z' := by
  simp only [angleOf, theta_tgt]

variable {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))

/-- **`⊕̄ ∘ (Id × ℛ)_* ∘ τ = (Id × ℛ) ∘ ⊕̄`.** -/
theorem glueAt_pushG (hx : x ∈ tauDom hβ 𝔅 L hB) {q : (NodedSurface.sigma Y).S} (hd : q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x)) (hq : q ∉ B.punct) :
    glueAt β 𝔅 L hk (pushG 𝔅 R hB (tau hβ 𝔅 L hB x)) q = ((glueAt β 𝔅 L hk x q).1, R.toFun (glueAt β 𝔅 L hk x q).2) := by
  obtain ⟨q₁, q₂, c₁, c₂, t, h1, h2, h3, h4, h5⟩ := exists_two_points hβ hk hx hd hq
  have key : ∀ (c : ℝ) {y : (NodedSurface.sigma Y).S}, y ∉ B.punct → tShift c (mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) y) = glueAt β 𝔅 L hk x q →
      tShift c (mapOf δ 𝔅 L hB (pushV 𝔅 R hB (tauV hβ 𝔅 L hB x)) y) = ((glueAt β 𝔅 L hk x q).1, R.toFun (glueAt β 𝔅 L hk x q).2) := fun c y hy h => by
    rw [mapOf_pushV 𝔅 R hB _ hy, ← h]; rfl
  refine (h3 _ (par_pushV 𝔅 R hB _)).trans ?_
  by_cases ht0 : t = 0
  · rw [ht0, zero_smul, zero_add, sub_zero, one_smul]
    exact key c₂ h2 (h5 (by rw [ht0]; exact zero_ne_one))
  · by_cases ht1 : t = 1
    · rw [ht1, one_smul, sub_self, zero_smul, add_zero]
      exact key c₁ h1 (h4 ht0)
    · rw [key c₁ h1 (h4 ht0), key c₂ h2 (h5 ht1), ← add_smul, add_sub_cancel, one_smul]

/-- **The values of the glued map lie in every set `ℝ × O` which contains the values of `τ(x)`.** -/
theorem glueAt_mem_of_tau {O : Set (RN N)} (hx : x ∈ tauDom hβ 𝔅 L hB) (hv : tauV hβ 𝔅 L hB x ∈ tgtSet 𝔅 L hB O) {q : (NodedSurface.sigma Y).S}
    (hd : q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x)) (hq : q ∉ B.punct) : (glueAt β 𝔅 L hk x q).2 ∈ O := by
  obtain ⟨q₁, q₂, c₁, c₂, t, h1, h2, h3, h4, h5⟩ := exists_two_points hβ hk hx hd hq
  by_cases ht0 : t = 0
  · rw [← h5 (by rw [ht0]; exact zero_ne_one)]; exact hv q₂ h2
  · rw [← h4 ht0]; exact hv q₁ h1

/-- **`⊕̄ ∘ P = (Id × ℛ) ∘ ⊕̄`** (8.1). -/
theorem glueAt_tgt (hx : x ∈ tgtVal hβ 𝔅 R hB) {q : (NodedSurface.sigma Y).S} (hd : q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x)) (hq : q ∉ B.punct) :
    glueAt β 𝔅 L hk (tgt hβ 𝔅 R hB x) q = ((glueAt β 𝔅 L hk x q).1, R.toFun (glueAt β 𝔅 L hk x q).2) :=
  (glueAt_tau hβ hk (pushG_mem hx) ((gluePar_pushG_tau (R := R) (hβ := hβ) x).symm ▸ hd) hq).trans (glueAt_pushG hk hx.1 hd hq)

/-- The glued map of `P(x)` has values in `ℝ × Q`. -/
theorem glueAt_tgt_mem (hx : x ∈ tgtVal hβ 𝔅 R hB) {q : (NodedSurface.sigma Y).S} (hd : q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x)) (hq : q ∉ B.punct) :
    (glueAt β 𝔅 L hk (tgt hβ 𝔅 R hB x) q).2 ∈ range L.emb := by
  rw [glueAt_tgt hk hx hd hq]
  exact R.mem_range _ (glueAt_mem_of_tau hk hx.1 hx.2.1 hd hq)

include hk in
/-- **A point of the image of `τ` whose glued map has values in `ℝ × Q` is a fixed point of `P`.** -/
theorem tgt_eq_self (hx : x ∈ tgtVal hβ 𝔅 R hB) (ht : tau hβ 𝔅 L hB x = x)
    (h : ∀ q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), q ∉ B.punct → (glueAt β 𝔅 L hk x q).2 ∈ range L.emb) : tgt hβ 𝔅 R hB x = x := by
  refine tau_eq_of_glueAt_eq hβ hk hx.1 (pushG_mem hx) ht rfl rfl ?_ fun q hd hq => ?_
  · rw [ht]; exact par_pushV 𝔅 R hB x.2.2
  · rw [glueAt_pushG hk hx.1 hd hq, R.apply_of_mem (h q hd hq)]

include hk in
/-- **`P ∘ P = P`.** -/
theorem tgt_tgt (hx : x ∈ tgtDom hβ 𝔅 R hB) : tgt hβ 𝔅 R hB (tgt hβ 𝔅 R hB x) = tgt hβ 𝔅 R hB x :=
  tgt_eq_self hk hx.2 (tau_tgt hx.1) fun _ hd hq => glueAt_tgt_mem hk hx.1 (gluePar_tgt (R := R) (hβ := hβ) x ▸ hd) hq

include hk in
theorem tgt_mem (hx : x ∈ tgtDom hβ 𝔅 R hB) : tgt hβ 𝔅 R hB x ∈ tgtDom hβ 𝔅 R hB := ⟨hx.2, by rw [tgt_tgt hk hx]; exact hx.2⟩

include hk in
/-- **The image of `P`** (8.1): the points of the image of `τ` whose glued map has values in `ℝ × Q`. -/
theorem tgt_eq_iff (hx : x ∈ tgtVal hβ 𝔅 R hB) : tgt hβ 𝔅 R hB x = x ↔ tau hβ 𝔅 L hB x = x ∧
    ∀ q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), q ∉ B.punct → (glueAt β 𝔅 L hk x q).2 ∈ range L.emb := by
  refine ⟨fun h => ⟨?_, fun q hd hq => ?_⟩, fun h => tgt_eq_self hk hx h.1 h.2⟩
  · have h1 := tau_tgt hx
    rwa [h] at h1
  · have h1 := glueAt_tgt_mem hk hx hd hq
    rwa [h] at h1

variable (hβ 𝔅 R hB) in
/-- **`𝒱_Q` is relatively open in the partial quadrant.** -/
theorem isRelOpen_tgtVal : IsRelOpenInQuadrant (GSp δ hB N) {x | ∀ m, 0 ≤ x.1 m} (tgtVal hβ 𝔅 R hB) := by
  have h1 : IsOpen {y : (GSp δ hB N) 0 | y.2.2 ∈ tgtSet 𝔅 L hB R.nhd ∧ pushG 𝔅 R hB y ∈ tauOpen hβ 𝔅 L hB} :=
    ((isOpen_tgtSet 𝔅 hB R.isOpen_nhd R.range_subset).preimage (continuous_of_isScSmooth isScSmooth_gV)).inter
      ((isOpen_tauOpen hβ 𝔅 L hB).preimage (continuous_of_isScSmooth (isScSmooth_pushG 𝔅 R hB)))
  exact (isRelOpen_tauDom hβ 𝔅 L hB).inter_preimage (isScSmooth_tau hβ 𝔅 L hB).isSc1.isSc0.continuousOn_base h1

variable (hβ 𝔅 R hB) in
theorem isScSmooth_tgt : IsScSmooth (E := GSp δ hB N) (F := GSp δ hB N) (tgtVal hβ 𝔅 R hB) (tgt hβ 𝔅 R hB) := by
  have hd := (isRelOpen_tgtVal hβ 𝔅 R hB).isScDomain
  have hu := isScDomain_univ (GSp δ hB N)
  exact IsScSmooth.comp hd (isRelOpen_tauDom hβ 𝔅 L hB).isScDomain (isScSmooth_tau hβ 𝔅 L hB)
    (IsScSmooth.comp hd hu (isScSmooth_pushG 𝔅 R hB) (IsScSmooth.of_subset hd (fun _ hx => hx.1) (isScSmooth_tau hβ 𝔅 L hB)) (mapsTo_univ _ _)) fun _ hx => pushG_mem hx

variable (hβ 𝔅 R hB) in
/-- **`𝒱'_Q` is relatively open in the partial quadrant.** -/
theorem isRelOpen_tgtDom : IsRelOpenInQuadrant (GSp δ hB N) {x | ∀ m, 0 ≤ x.1 m} (tgtDom hβ 𝔅 R hB) := by
  have h0 := isRelOpen_tgtVal hβ 𝔅 R hB
  obtain ⟨V, hV, h1⟩ := h0.relOpen
  have h2 := h0.inter_preimage (isScSmooth_tgt hβ 𝔅 R hB).isSc1.isSc0.continuousOn_base hV
  have h3 : tgtDom hβ 𝔅 R hB = tgtVal hβ 𝔅 R hB ∩ tgt hβ 𝔅 R hB ⁻¹' V := by
    ext x
    constructor
    · intro h
      have h4 := h.2
      rw [h1] at h4
      exact ⟨h.1, h4.1⟩
    · intro h
      refine ⟨h.1, ?_⟩
      rw [h1]
      exact ⟨h.2, h.1.1.2⟩
  rw [h3]
  exact h2

variable (hβ 𝔅 R hB) in
/-- **8.1: `P = τ ∘ (Id × ℛ)_* ∘ τ` is an sc-smooth retraction** on the partial quadrant `{r ≥ 0}`. It does not use the complex structure of the glued surface. -/
def tgtRet : ScRetraction (GSp δ hB N) {x | ∀ m, 0 ≤ x.1 m} where
  U := tgtDom hβ 𝔅 R hB
  toFun := tgt hβ 𝔅 R hB
  relOpen := isRelOpen_tgtDom hβ 𝔅 R hB
  mapsTo _ hx := tgt_mem (fun c => (SmallDiskStructure.agreesOn_j : (𝔅.𝒟 c).AgreesOn (Y c).j)) hx
  isScSmooth := IsScSmooth.of_subset (isRelOpen_tgtDom hβ 𝔅 R hB).isScDomain (fun _ hx => hx.1) (isScSmooth_tgt hβ 𝔅 R hB)
  idem _ hx := tgt_tgt (fun c => (SmallDiskStructure.agreesOn_j : (𝔅.𝒟 c).AgreesOn (Y c).j)) hx

variable (hβ 𝔅 R hB) in
/-- **The retraction with an additional parameter `v`** of a finite-dimensional space, on which it is the identity. -/
def tgtRetPar (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ScRetraction ((GSp δ hB N).prod (ScBanach.const V)) ({x | ∀ m, 0 ≤ x.1 m} ×ˢ univ) where
  U := tgtDom hβ 𝔅 R hB ×ˢ univ
  toFun p := (tgt hβ 𝔅 R hB p.1, p.2)
  relOpen := (isRelOpen_tgtDom hβ 𝔅 R hB).prod_univ _
  mapsTo _ hx := ⟨(tgtRet hβ 𝔅 R hB).mapsTo hx.1, mem_univ _⟩
  isScSmooth := by
    have hd := ((isRelOpen_tgtDom hβ 𝔅 R hB).prod_univ (ScBanach.const V)).isScDomain
    exact IsScSmooth.scPair hd (IsScSmooth.comp hd (isRelOpen_tgtDom hβ 𝔅 R hB).isScDomain (g := tgt hβ 𝔅 R hB) (tgtRet hβ 𝔅 R hB).isScSmooth ((fstSc _ _).isScSmooth hd) fun _ hx => hx.1)
      ((sndSc _ _).isScSmooth hd)
  idem _ hx := Prod.ext ((tgtRet hβ 𝔅 R hB).idem _ hx.1) rfl

/-! ### The two properties used for the bundle over the glued buildings -/

theorem tgtRet_subset : (tgtRet hβ 𝔅 R hB).U ⊆ tauDom hβ 𝔅 L hB := fun _ hx => hx.1.1

/-- **On the image of `P` the glued map has values in `ℝ × Q`** at all points of `S°` which are not punctures. -/
theorem glueAt_mem_of_tgt_eq (hx : x ∈ tgtDom hβ 𝔅 R hB) (h : tgt hβ 𝔅 R hB x = x) {q : (NodedSurface.sigma Y).S} (hd : q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x))
    (hq : q ∉ B.punct) : (glueAt β 𝔅 L hk x q).2 ∈ range L.emb := ((tgt_eq_iff hk hx.1).1 h).2 q hd hq

/-! ### The points near `{r = 0, a = 0}` -/

/-- **The points `(0, 0, ũ)` with `ũ` a map into `ℝ × Q` are fixed points of `P`.** -/
theorem tgt_center {v : (ZSp δ hB N) 0} (hv : v ∈ tgtSet 𝔅 L hB (range L.emb)) : ((0, 0, v) : (GSp δ hB N) 0) ∈ tgtDom hβ 𝔅 R hB ∧
    tgt hβ 𝔅 R hB (0, 0, v) = (0, 0, v) := by
  have h1 : tau hβ 𝔅 L hB ((0, 0, v) : (GSp δ hB N) 0) = (0, 0, v) := tau_zero (fun _ => rfl) rfl
  have h2 : pushG 𝔅 R hB ((0, 0, v) : (GSp δ hB N) 0) = (0, 0, v) := Prod.ext rfl (Prod.ext rfl (pushV_eq_self 𝔅 R hB hv))
  have h3 : ((0, 0, v) : (GSp δ hB N) 0) ∈ tauDom hβ 𝔅 L hB := mem_tauDom_zero hβ 𝔅 L hB (fun e => by rw [Pi.zero_apply, norm_zero]; norm_num) v
  have h4 : tgt hβ 𝔅 R hB ((0, 0, v) : (GSp δ hB N) 0) = (0, 0, v) := by rw [tgt, h1, h2, h1]
  have h5 : ((0, 0, v) : (GSp δ hB N) 0) ∈ tgtVal hβ 𝔅 R hB := by
    refine ⟨h3, ?_, ?_⟩
    · rw [← tau_v, h1]; exact fun y hy => R.range_subset (hv y hy)
    · rw [h1, h2]; exact h3.1
  exact ⟨⟨h5, h4.symm ▸ h5⟩, h4⟩

/-- **Near such a point the domain contains all points with `r ≥ 0`**, and `P` is close to the point. -/
theorem eventually_tgtDom {v : (ZSp δ hB N) 0} (hv : v ∈ tgtSet 𝔅 L hB (range L.emb)) {𝒰 : Set ((GSp δ hB N) 0)} (hU : 𝒰 ∈ 𝓝 ((0, 0, v) : (GSp δ hB N) 0)) :
    ∀ᶠ x in 𝓝 ((0, 0, v) : (GSp δ hB N) 0), (∀ m, 0 ≤ x.1 m) → x ∈ tgtDom hβ 𝔅 R hB ∧ tgt hβ 𝔅 R hB x ∈ 𝒰 := by
  obtain ⟨h1, h2⟩ := tgt_center (hβ := hβ) (𝔅 := 𝔅) (R := R) (hB := hB) hv
  have h0 := isRelOpen_tgtDom hβ 𝔅 R hB
  obtain ⟨V, hV, h3⟩ := h0.relOpen
  have h4 := (tgtRet hβ 𝔅 R hB).isScSmooth.isSc1.isSc0.continuousOn_base _ h1
  have h5 : ∀ᶠ x in 𝓝[tgtDom hβ 𝔅 R hB] ((0, 0, v) : (GSp δ hB N) 0), tgt hβ 𝔅 R hB x ∈ 𝒰 := h4.eventually (by rw [show (tgtRet hβ 𝔅 R hB).toFun (0, 0, v) = (0, 0, v) from h2]; exact hU)
  filter_upwards [eventually_nhdsWithin_iff.1 h5, hV.mem_nhds (h3 ▸ h1 : ((0, 0, v) : (GSp δ hB N) 0) ∈ V ∩ _).1] with x h6 h7 h8
  have h9 : x ∈ tgtDom hβ 𝔅 R hB := h3.symm ▸ ⟨h7, h8⟩
  exact ⟨h9, h6 h9⟩

end Tgt

end SFT
