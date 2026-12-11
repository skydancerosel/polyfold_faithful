import GWMemoir.P1Int2

/-!
# `∫ ev^*τ_D = ε · mass D` from a family of solutions over `Conf₃`

HWZ, *Applications of Polyfold Theory I* (Mem. AMS 248, no. 1179), Theorem 1.12 (p. 9), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`; read through the 2021 book, Definition 9.3.5 (p. 426), (9.21) (p. 441) and
Theorem 9.5.4 (p. 438).

On a strong polyfold bundle structure `S` with `ev = [(f, [Φ])]`, a perturbation `P` with
`Λ = Λ₀` and the canonical orientation, and the solution set `Z₀`, the data is a map
`obj : (E2)³ → S.Obj` with, at the triples `y` of distinct points (`Conf₃`, in the coordinates
`χ̂³`):

* `obj y` is a solution with trivial isotropy, `ev(obj y) = χ̂⁻¹ ∘ y`, and `π ∘ obj` is continuous
  on `Conf₃`;
* near `obj y₀` the solutions are the `obj p`, `p` close to `y₀`, and the sheet reads in the
  model as in `P1SmChartAt`;
* every solution `x` with `ev(x)` of distinct points in the domain of `χ̂` is isomorphic to some
  `obj y`.

**`p1_integral_of_obj`**: then `∫_{(Λ₀ ∘ f, T̂)} ev^*τ_D = ε · mass D` for one sign `ε = ±1`
(`p1_integral_rep` with `Φ(y) = |obj y|` on `p1Omega D`).

* `p1_supp_eq`: `supp(Λ₀ ∘ f) = Z₀`.
* `p1_injective_of_mem_disc`: the points of `D̄₁ × D̄₂ × D̄₃` have distinct coordinates.
* `p1Phi`: `Φ(y) = |obj y|` on `p1Omega D`, constant off it; continuous on `p1Omega D`
  (`continuousOn_p1Phi`), Borel measurable (`measurable_p1Phi`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open Polyfold.EpGroupoid

/-- **The points of `D̄₁ × D̄₂ × D̄₃` have distinct coordinates.** -/
lemma p1_injective_of_mem_disc (D : P1DiscData) {w : Fin 3 → S2} (hw : w ∈ univ.pi D.disc) :
    Injective w := by
  intro i j hij
  by_contra hne
  obtain ⟨a, ha, hai⟩ := hw i (mem_univ i)
  obtain ⟨b, hb, hbj⟩ := hw j (mem_univ j)
  have hab : a = b := t4fChi_symm_injective (hai.trans (hij.trans hbj.symm))
  subst hab
  have := D.sep hne
  have h1 : dist (D.c i) (D.c j) ≤ D.r + D.r := by
    have := dist_triangle (D.c i) a (D.c j)
    rw [Metric.mem_closedBall] at ha hb
    rw [dist_comm] at ha
    linarith
  linarith

/-- The coordinates of a triple `χ̂⁻¹ ∘ y` in `D̄₁ × D̄₂ × D̄₃` lie in the closed balls. -/
lemma p1_mem_closedBall_of_mem_disc (D : P1DiscData) {y : Fin 3 → E2}
    (hy : (fun i => t4fChi.symm (y i)) ∈ univ.pi D.disc) :
    y ∈ univ.pi fun i => Metric.closedBall (D.c i) D.r := fun i _ => by
  obtain ⟨a, ha, hai⟩ := hy i (mem_univ i)
  rwa [← t4fChi_symm_injective hai]

lemma p1_c_injective (D : P1DiscData) : Injective D.c := fun i j h => by
  by_contra hne
  have h1 : D.r + D.r < dist (D.c i) (D.c j) := D.sep hne
  rw [h, dist_self] at h1
  linarith [D.r_pos]

lemma p1_c_mem_omega (D : P1DiscData) : D.c ∈ p1Omega D := fun i _ =>
  Metric.mem_ball_self (by linarith [D.r_pos, p1Eta_pos D])

section Rep

variable {Y Z : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] {pr : Y → Z}
  (S : StrongPolyfoldBundleStructure pr) {c : PolyfoldClass Z}
  (hS : (⟦S.toPolyfoldStructure⟧ : PolyfoldClass Z) = c)
  {f : S.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2)}
  (hf : S.toPolyfoldStructure.X.X.PObj.IsScSmoothMap (powMPolyfold E2 S2 3) f)
  (hinv : ∀ φ : S.toPolyfoldStructure.X.Mor,
    f (S.toPolyfoldStructure.X.X.src φ) = f (S.toPolyfoldStructure.X.X.tgt φ))
  {Gm : Z → ULift.{1} (Fin 3 → S2)}
  (hGm : ∀ x, Gm (S.toPolyfoldStructure.β (S.toPolyfoldStructure.X.X.π x)) = f x)
  {fS : S.A.Obj → S.A.W}

/-- **`supp(Θ) = Z₀`** for `Θ = 1_{Z₀}`. -/
lemma p1_supp_eq {Λ : S.A.W → ℚ≥0} {Z₀ : Set S.A.Obj}
    (hΘ : (fun z => (Λ (fS z) : ℚ)) = Z₀.indicator 1) :
    EpGroupoid.supp (fun z => (Λ (fS z) : ℚ)) = Z₀ := by
  ext y
  change 0 < (fun z => (Λ (fS z) : ℚ)) y ↔ _
  rw [hΘ]
  by_cases hy : y ∈ Z₀
  · rw [indicator_of_mem hy]; exact ⟨fun _ => hy, fun _ => zero_lt_one⟩
  · rw [indicator_of_notMem hy]
    exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h hy⟩

include hGm in
/-- `f` is constant on the classes of `π`. -/
lemma p1_f_eq_of_pi_eq {x x' : S.A.Obj} (h : S.A.X.π x = S.A.X.π x') : f x = f x' := by
  rw [← hGm x, ← hGm x']
  exact congrArg (fun s => Gm (S.toPolyfoldStructure.β s)) h

/-- **`Φ(y) = |obj y|` on `p1Omega D`**, and `|obj c|` off it. -/
def p1Phi {Λ : S.A.W → ℚ≥0} {Z₀ : Set S.A.Obj}
    (hΘ : (fun z => (Λ (fS z) : ℚ)) = Z₀.indicator 1) (obj : (Fin 3 → E2) → S.A.Obj)
    (hZ : ∀ y, Injective y → obj y ∈ Z₀) (D : P1DiscData) (y : Fin 3 → E2) :
    S.A.X.orbitSupp (fun z => (Λ (fS z) : ℚ)) :=
  haveI := Classical.dec
  if h : y ∈ p1Omega D then
    ⟨S.A.X.π (obj y), obj y, by rw [p1_supp_eq S hΘ]; exact hZ y (p1Omega_injective D h), rfl⟩
  else
    ⟨S.A.X.π (obj D.c), obj D.c, by rw [p1_supp_eq S hΘ]; exact hZ _ (p1_c_injective D), rfl⟩

lemma p1Phi_val {Λ : S.A.W → ℚ≥0} {Z₀ : Set S.A.Obj}
    (hΘ : (fun z => (Λ (fS z) : ℚ)) = Z₀.indicator 1) (obj : (Fin 3 → E2) → S.A.Obj)
    (hZ : ∀ y, Injective y → obj y ∈ Z₀) (D : P1DiscData) {y : Fin 3 → E2}
    (hy : y ∈ p1Omega D) : (p1Phi S hΘ obj hZ D y).1 = S.A.X.π (obj y) := by
  unfold p1Phi; rw [dif_pos hy]

lemma continuousOn_p1Phi {Λ : S.A.W → ℚ≥0} {Z₀ : Set S.A.Obj}
    (hΘ : (fun z => (Λ (fS z) : ℚ)) = Z₀.indicator 1) (obj : (Fin 3 → E2) → S.A.Obj)
    (hZ : ∀ y, Injective y → obj y ∈ Z₀) (D : P1DiscData)
    (hc : ContinuousOn (fun y => S.A.X.π (obj y)) (p1Omega D)) :
    ContinuousOn (p1Phi S hΘ obj hZ D) (p1Omega D) := by
  rw [continuousOn_iff_continuous_domRestrict] at hc ⊢
  have hmem : ∀ y : p1Omega D, S.A.X.π (obj y.1) ∈ S.A.X.orbitSupp (fun z => (Λ (fS z) : ℚ)) :=
    fun y => p1Phi_val S hΘ obj hZ D y.2 ▸ (p1Phi S hΘ obj hZ D y.1).2
  refine (Continuous.subtype_mk hc hmem).congr fun y => ?_
  exact Subtype.ext (p1Phi_val S hΘ obj hZ D y.2).symm

lemma measurable_p1Phi {Λ : S.A.W → ℚ≥0} {Z₀ : Set S.A.Obj}
    (hΘ : (fun z => (Λ (fS z) : ℚ)) = Z₀.indicator 1) (obj : (Fin 3 → E2) → S.A.Obj)
    (hZ : ∀ y, Injective y → obj y ∈ Z₀) (D : P1DiscData)
    (hc : ContinuousOn (fun y => S.A.X.π (obj y)) (p1Omega D)) :
    ∀ K, MeasurableSet[borel (S.A.X.orbitSupp (fun z => (Λ (fS z) : ℚ)))] K →
      MeasurableSet (p1Phi S hΘ obj hZ D ⁻¹' K) := by
  intro K hK
  let _ : MeasurableSpace (S.A.X.orbitSupp (fun z => (Λ (fS z) : ℚ))) := borel _
  have _ : BorelSpace (S.A.X.orbitSupp (fun z => (Λ (fS z) : ℚ))) := ⟨rfl⟩
  have hΩ : MeasurableSet (p1Omega D) := (isOpen_p1Omega D).measurableSet
  have h1 : MeasurableSet (p1Omega D ∩ p1Phi S hΘ obj hZ D ⁻¹' K) := by
    have hm : Measurable ((p1Omega D).domRestrict (p1Phi S hΘ obj hZ D)) :=
      (continuousOn_iff_continuous_domRestrict.1 (continuousOn_p1Phi S hΘ obj hZ D hc)).measurable
    have := MeasurableSet.subtype_image hΩ (hm hK)
    convert this using 1
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists, domRestrict_apply,
      exists_and_right, exists_eq_right]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
  have h2 : MeasurableSet ((p1Omega D)ᶜ ∩ p1Phi S hΘ obj hZ D ⁻¹' K) := by
    by_cases hk : p1Phi S hΘ obj hZ D (fun _ => 0) ∈ K ∨
        ∃ y, y ∉ p1Omega D ∧ p1Phi S hΘ obj hZ D y ∈ K
    · have hconst : ∀ y ∈ (p1Omega D)ᶜ, ∀ y' ∈ (p1Omega D)ᶜ,
          p1Phi S hΘ obj hZ D y = p1Phi S hΘ obj hZ D y' := fun y hy y' hy' => by
        unfold p1Phi; rw [dif_neg hy, dif_neg hy']
      by_cases hk' : ∃ y, y ∉ p1Omega D ∧ p1Phi S hΘ obj hZ D y ∈ K
      · obtain ⟨y₁, hy₁, hy₁K⟩ := hk'
        convert hΩ.compl using 1
        ext y
        refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
        rw [mem_preimage, hconst y h y₁ hy₁]; exact hy₁K
      · convert MeasurableSet.empty using 1
        ext y
        exact ⟨fun h => hk' ⟨y, h.1, h.2⟩, fun h => h.elim⟩
    · convert MeasurableSet.empty using 1
      ext y
      exact ⟨fun h => hk (Or.inr ⟨y, h.1, h.2⟩), fun h => h.elim⟩
  convert h1.union h2 using 1
  ext y
  by_cases hy : y ∈ p1Omega D
  · exact ⟨fun h => Or.inl ⟨hy, h⟩, fun h => h.elim (fun h => h.2) (fun h => h.2)⟩
  · exact ⟨fun h => Or.inr ⟨hy, h⟩, fun h => h.elim (fun h => h.2) (fun h => h.2)⟩

/-- **`∫_{(Λ₀ ∘ f, T̂)} ev^*τ_D = ε · mass D`, `ε = ±1`, from a family of solutions over
`Conf₃`** (Theorem 9.5.4 through `p1_integral_rep`): `P` has `Λ = Λ₀` and the canonical
orientation (`hcan`), `Z₀` is the solution set, and `obj : (E2)³ → S.Obj` satisfies, at the
triples of distinct points,
* `hZ`, `hiso`, `hev`: `obj y` is a solution with trivial isotropy and `ev(obj y) = χ̂⁻¹ ∘ y`;
* `hc`: `π ∘ obj` is continuous on the triples of distinct points;
* `hloc`: for every `ε > 0` there are `0 < r ≤ ε` and an open `W₀ ∋ obj y₀` in which the solutions
  are the `obj p`, `|p − y₀| < r`, with the reading `P1SmChartAt` of the sheet in the model;
* `hcov`: every solution `x` with `ev(x)` of distinct points in the domain of `χ̂` has
  `|x| = |obj y|` for some `y`. -/
theorem p1_integral_of_obj (P : OrientedRegularPerturbation S.A fS 5)
    (hΛ : P.Λ = zeroMultisection S.A) (hfF : S.A.B.IsScFredholmSection fS)
    (hsec : S.A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy)
    (hcan : ∀ x ∈ EpGroupoid.supp (fun z => (P.Λ (fS z) : ℚ)),
      ∃ (K : KernelBranching S.A fS P.Λ x) (hc : K.FramesContinuous hfF hsec o)
        (hn : ∀ i, K.dim i = 5 + 1), (K.toOrientedTame hc hn).Represents P.T)
    {Z₀ : Set S.A.Obj} (hΘ : (fun z => (P.Λ (fS z) : ℚ)) = Z₀.indicator 1)
    (obj : (Fin 3 → E2) → S.A.Obj)
    (hZ : ∀ y, Injective y → obj y ∈ Z₀)
    (hiso : ∀ y, Injective y → Nat.card (S.A.X.Isotropy (obj y)) = 1)
    (hev : ∀ y, Injective y → (f (obj y)).down = fun i => t4fChi.symm (y i))
    (hc : ContinuousOn (fun y => S.A.X.π (obj y)) {y | Injective y})
    (hloc : ∀ y₀, Injective y₀ → ∀ ε > 0, ∃ r, 0 < r ∧ r ≤ ε ∧ ∃ W₀ : Set S.A.Obj,
      IsOpen W₀ ∧ obj y₀ ∈ W₀ ∧ (∀ y ∈ Z₀ ∩ W₀, ∃ p ∈ Metric.ball y₀ r, obj p = y) ∧
      P1SmChartAt S hf fS P.Λ Z₀ obj y₀ r W₀)
    (hcov : ∀ x ∈ Z₀, Injective (f x).down → (∀ i, (f x).down i ∈ t4fChi.source) →
      ∃ y, Injective y ∧ S.A.X.π (obj y) = S.A.X.π x)
    (D : P1DiscData) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ P.integral (p1W S hS hf hinv hGm D) = ε * D.mass := by
  have hcΩ : ContinuousOn (fun y => S.A.X.π (obj y)) (p1Omega D) :=
    hc.mono fun y hy => p1Omega_injective D hy
  have hval : ∀ {y}, y ∈ p1Omega D → (p1Phi S hΘ obj hZ D y).1 = S.A.X.π (obj y) :=
    fun hy => p1Phi_val S hΘ obj hZ D hy
  -- `y ↦ |obj y|` is injective on the triples of distinct points
  have hinj : ∀ p q, Injective p → Injective q → S.A.X.π (obj p) = S.A.X.π (obj q) → p = q := by
    intro p q hp hq h
    have e := p1_f_eq_of_pi_eq S hGm h
    have e' := congrArg ULift.down e
    rw [hev p hp, hev q hq] at e'
    funext i
    exact t4fChi_symm_injective (congrFun e' i)
  refine p1_integral_rep S hS hf hinv hGm P D (p1Phi S hΘ obj hZ D)
    (measurable_p1Phi S hΘ obj hZ D hcΩ) (continuousOn_p1Phi S hΘ obj hZ D hcΩ) ?_ ?_ ?_ ?_
  · -- injectivity
    intro p hp q hq h
    have h' := congrArg Subtype.val h
    rw [hval hp, hval hq] at h'
    exact hinj p q (p1Omega_injective D hp) (p1Omega_injective D hq) h'
  · -- `ev ∘ Φ = χ̂⁻¹ ∘ y`
    intro y hy
    rw [hval hy]
    have e := hGm (obj y)
    change Gm (S.γ (S.A.X.π (obj y))) = f (obj y) at e
    rw [e, hev y (p1Omega_injective D hy)]
  · -- the covering
    rintro ⟨s, x, hx, rfl⟩ hs
    rw [p1_supp_eq S hΘ] at hx
    have e := hGm x
    change Gm (S.γ (S.A.X.π x)) = f x at e
    change (Gm (S.γ (S.A.X.π x))).down ∈ univ.pi D.disc at hs
    rw [e] at hs
    have hsrc : ∀ i, (f x).down i ∈ t4fChi.source := fun i => by
      obtain ⟨a, -, ha⟩ := hs i (mem_univ i)
      rw [← ha]; exact t4fChi_symm_mem_source a
    obtain ⟨y, hy, hyx⟩ := hcov x hx (p1_injective_of_mem_disc D hs) hsrc
    have hfy : (f (obj y)).down = (f x).down := congrArg ULift.down (p1_f_eq_of_pi_eq S hGm hyx)
    rw [hev y hy] at hfy
    have hyΩ : y ∈ p1Omega D :=
      pi_closedBall_subset_p1Omega D (p1_mem_closedBall_of_mem_disc D (hfy ▸ hs))
    exact ⟨y, hyΩ, Subtype.ext ((hval hyΩ).trans hyx)⟩
  · -- the local formula at the points of `Ω`
    intro y₀ hy₀
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 (isOpen_p1Omega D) y₀ hy₀
    obtain ⟨r, hr0, hrε, W₀, hW₀, hxW₀, hNb, hchart⟩ :=
      hloc y₀ (p1Omega_injective D hy₀) ε₀ hε₀
    have hrΩ : Metric.ball y₀ r ⊆ p1Omega D := (Metric.ball_subset_ball hrε).trans hball
    refine p1_locAt_rep S hS hf hinv hGm P (p1Phi S hΘ obj hZ D) (p1Omega D) y₀ hΛ hfF hsec o
      hcan hΘ obj (hZ y₀ (p1Omega_injective D hy₀)) (hiso y₀ (p1Omega_injective D hy₀)) hr0
      (fun p hp => hval (hrΩ hp)) hrΩ hW₀ hxW₀ hNb ?_ (fun p hp => hev p
        (p1Omega_injective D (hrΩ hp))) hchart
    intro p hp p' hp' h
    rw [hinj p p' (p1Omega_injective D (hrΩ hp)) (p1Omega_injective D (hrΩ hp')) h]

end Rep

end GWMemoir
