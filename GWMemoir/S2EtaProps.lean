import GWMemoir.S2EtaIdx

/-!
# Propositions 4.23 and 4.8 for `f_u` on a ball, `u = id` on `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (p. 118),
Proposition 4.25 (p. 121) and Proposition 4.8 (p. 104), in memoir form
(`GWMemoir.FilledSection`, `A = 0`, `H` the section space) for `f_u` (`GWMemoir.s2F`, (4.2),
p. 102), `u = id` on `sphere3`, `J = jStd`, on the ball of radius `s2EtaRad`.

* `ncLoc_fderiv_levelMap`: for a map with `C^∞` level maps, the derivative of the level map at
  a lift of a smooth point is the level map of the linearization;
* **`ncLoc_prop_4_23_3_of`**: bullet (3) of Proposition 4.23 on an open `U`, when the level
  derivatives are Fredholm at the smooth points of `U`;
* **`prop_4_23_s2F_eta`**: Proposition 4.23 on the ball, bullet (1) with index `6`;
* `prop_4_25_s2F_eta`, **`prop_4_8_s2F_eta`**: Propositions 4.25 and 4.8 on the ball (the
  latter through memoir Proposition 4.26);
* **`prop_4_23_s2F_eta_witness`**: an atlas with discs in the charts and glue data exist, and
  with `δ_n = n + 1` all of the above hold.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Bullet (3) from Fredholm level derivatives -/

section Generic

variable {E F : ScBanach} {f : E 0 → F 0} {U : Set (E 0)}
  (hmem : ∀ m (x : E m), f (E.toBase m x) ∈ range (F.toBase m))
  (hcd : ∀ m, ContDiff ℝ ∞ (levelMap f m)) (hU : IsOpen U)

include hmem hcd hU in
/-- The derivative of the level map at a lift of a smooth point is the level map of the
linearization. -/
theorem ncLoc_fderiv_levelMap (hf : IsScSmooth U f) {x : E 1} (hx : x ∈ E.lvlSet U 1)
    (hs : x ∈ E.smoothLvl 1) (m : ℕ) {p₀ : E m} (hp : E.toBase m p₀ = E.toBase 1 x) :
    fderiv ℝ (levelMap f m) p₀ = derivOpAt hf hx hs m := by
  have hd0 : ∀ y, DifferentiableAt ℝ f y := fun y => by
    have := ((hcd 0).differentiable (by simp)) y
    rwa [funext (levelMap_zero f)] at this
  have hc : (F.toBase m) ∘ levelMap f m = f ∘ E.toBase m :=
    funext fun y => toBase_levelMap (hmem m y)
  have h1 := (F.toBase m).hasFDerivAt.comp p₀ (((hcd m).differentiable (by simp)) p₀).hasFDerivAt
  have h2 := (hd0 (E.toBase m p₀)).hasFDerivAt.comp p₀ (E.toBase m).hasFDerivAt
  rw [hc] at h1
  have h3 := h1.unique h2
  have hD : scDeriv U f x = fderiv ℝ f (E.toBase 1 x) := by
    have h4 := ncLoc_levelDeriv_eq hmem hcd hU 0 (x := x) hx
    rw [ncMap_levelDeriv_of hmem hcd, levelDeriv_zero] at h4
    rw [h4, funext (levelMap_zero f)]
    rfl
  refine ContinuousLinearMap.ext fun v => F.toBase_injective m ?_
  rw [ScOperator.toBase_comm, derivOpAt_zero, hD, ← hp]
  exact congrArg (fun L : E m →L[ℝ] F 0 => L v) h3

include hmem hcd hU in
/-- **Bullet (3) of Proposition 4.23 on an open `U`** (`A = 0`, `H = E₀`), when the level
derivatives are Fredholm at the smooth points of `U`. -/
theorem ncLoc_prop_4_23_3_of
    (hF : ∀ (m : ℕ) (p₀ : E m), E.toBase m p₀ ∈ U → E.toBase m p₀ ∈ E.smooth →
      (fderiv ℝ (levelMap f m) p₀).IsFredholm) :
    ∀ (K : Submodule ℝ (E 0)), FiniteDimensional ℝ K → K ≤ ⊤ → K ≤ E.smooth →
    ∀ (m : ℕ) (p : ℕ → E (m + 1)) (p₀ : E m) (h : ℕ → E m) (y : ℕ → F m) (z : ℕ → F (m + 1)),
      (∀ j, E.toBase (m + 1) (p j) ∈ ⊥ ⊔ K ∧ p j ∈ E.lvlSet U (m + 1)) →
      E.toBase m p₀ ∈ U → Tendsto (fun j => E.incl m (p j)) atTop (𝓝 p₀) →
      (∀ j, h j ∈ E.levelSub ⊤ m) → (∃ M : ℝ, ∀ j, ‖h j‖ ≤ M) →
      (∀ j, levelDeriv (scDeriv U f) m (p j) (h j) = y j + F.incl m (z j)) →
      Tendsto y atTop (𝓝 0) → (∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) →
      ∃ (h₀ : E m) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 h₀) := by
  intro K _ _ hKs m p p₀ h y z hp hp0 hpt _ hhb hD hy hz
  have hp0K : E.toBase m p₀ ∈ K := by
    refine K.closed_of_finiteDimensional.mem_of_tendsto
      (((E.toBase m).continuous.tendsto p₀).comp hpt) (Eventually.of_forall fun j => ?_)
    have := (hp j).1
    rw [bot_sup_eq] at this
    exact this
  set Dl := fderiv ℝ (levelMap f m)
  set T₀ := Dl p₀
  have hFr : T₀.IsFredholm := hF m p₀ hp0 (hKs hp0K)
  set T : ℕ → E m →L[ℝ] F m := fun j => Dl (E.incl m (p j))
  have hconv : Tendsto T atTop (𝓝 T₀) :=
    (((hcd m).continuous_fderiv (by simp)).tendsto p₀).comp hpt
  have hTj : ∀ j, T j (h j) = y j + F.incl m (z j) := fun j => by
    rw [← hD j, ncLoc_levelDeriv_eq hmem hcd hU m (hp j).2, ncMap_levelDeriv_of hmem hcd]
  obtain ⟨Mh, hMh⟩ := hhb
  have herr : Tendsto (fun j => (T₀ - T j) (h j)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ((T₀ - T j).le_opNorm (h j)).trans
      (mul_le_mul_of_nonneg_left ((hMh j).trans (le_max_left Mh 0)) (norm_nonneg _))) ?_
    have := ((tendsto_const_nhds (x := T₀)).sub hconv).norm.mul_const (max Mh 0)
    simpa using this
  obtain ⟨M, hM⟩ := hz
  obtain ⟨Kc, hKc, hsub⟩ := (F.incl_isCompactOperator m).image_closedBall_subset_compact
    (f := (F.incl m).toLinearMap) M
  have hmemK : ∀ j, F.incl m (z j) ∈ Kc := fun j =>
    hsub ⟨z j, by rw [Metric.mem_closedBall, dist_zero_right]; exact hM j, rfl⟩
  obtain ⟨c, -, φ, hφ, hlim⟩ := hKc.tendsto_subseq hmemK
  have hc : Tendsto (fun j => T₀ ((h ∘ φ) j)) atTop (𝓝 (0 + c + 0)) := by
    have e : ∀ j, T₀ ((h ∘ φ) j) = y (φ j) + F.incl m (z (φ j)) +
        (T₀ - T (φ j)) (h (φ j)) := fun j => by
      rw [← hTj, Function.comp_apply, _root_.sub_apply]; abel
    simp only [e]
    exact ((hy.comp hφ.tendsto_atTop).add hlim).add (herr.comp hφ.tendsto_atTop)
  obtain ⟨h₀, ψ, hψ, hlim'⟩ :=
    exists_tendsto_subseq_of_isFredholm hFr ⟨Mh, fun j => hMh (φ j)⟩ hc
  exact ⟨h₀, φ ∘ ψ, hφ.comp hψ, hlim'⟩

end Generic

/-! ## 2. `f_u` on the ball -/

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The level derivatives of `f_u` are Fredholm at the smooth points of the ball. -/
theorem s2_fderiv_isFredholm_eta (hδ : 0 < δ 0) (m : ℕ) (p₀ : (s2SecSc hA δ h0 hmono) m)
    (hp : (s2SecSc hA δ h0 hmono).toBase m p₀ ∈ ball 0 (s2EtaRad jStd A))
    (hsm : (s2SecSc hA δ h0 hmono).toBase m p₀ ∈ (s2SecSc hA δ h0 hmono).smooth) :
    (fderiv ℝ (levelMap (s2F jStd hA G δ h0 hmono) m) p₀).IsFredholm := by
  obtain ⟨x, hx1⟩ := ((s2SecSc hA δ h0 hmono).mem_smooth_iff.1 hsm) 1
  have hx : x ∈ (s2SecSc hA δ h0 hmono).lvlSet (ball 0 (s2EtaRad jStd A)) 1 := by
    rw [ScBanach.mem_lvlSet, hx1]; exact hp
  have hs : x ∈ (s2SecSc hA δ h0 hmono).smoothLvl 1 := by
    change (s2SecSc hA δ h0 hmono).toBase 1 x ∈
      ((s2SecSc hA δ h0 hmono).smooth : Set ((s2SecSc hA δ h0 hmono) 0))
    rw [hx1]; exact hsm
  rw [ncLoc_fderiv_levelMap (mapsTo_level_s2F jStd hA G δ h0 hmono)
    (contDiff_levelMap_s2F jStd hA G δ h0 hmono) isOpen_ball
    (isScSmooth_s2F_eta hA G δ h0 hmono) hx hs m hx1.symm]
  obtain ⟨s⟩ := (s2_derivOpAt_eta hA G δ h0 hmono hδ hx hs).1
  exact s.isFredholm m

/-- **Memoir Proposition 4.23, p. 118, on the ball** (`A = 0`, `H` the section space); the
index in bullet (1) is `6` (`s2_derivOpAt_eta`). -/
theorem prop_4_23_s2F_eta (hδ : 0 < δ 0) :
    Prop_4_23 (ball 0 (s2EtaRad jStd A)) (s2F jStd hA G δ h0 hmono) ⊥ ⊤
      (isScSmooth_s2F_eta hA G δ h0 hmono) := by
  refine ⟨⟨fun x hx hs => (s2_derivOpAt_eta hA G δ h0 hmono hδ hx hs).1,
    fun x hx hs x' hx' hs' => ?_⟩,
    ncLoc_prop_4_23_2 (contDiff_levelMap_s2F jStd hA G δ h0 hmono),
    ncLoc_prop_4_23_3_of (mapsTo_level_s2F jStd hA G δ h0 hmono)
      (contDiff_levelMap_s2F jStd hA G δ h0 hmono) isOpen_ball
      (s2_fderiv_isFredholm_eta hA G δ h0 hmono hδ)⟩
  rw [(s2_derivOpAt_eta hA G δ h0 hmono hδ hx hs).2,
    (s2_derivOpAt_eta hA G δ h0 hmono hδ hx' hs').2]

/-- **Memoir Proposition 4.25, p. 121, on the ball.** -/
theorem prop_4_25_s2F_eta :
    Prop_4_25 (ball 0 (s2EtaRad jStd A)) (s2F jStd hA G δ h0 hmono) ⊥ ⊤ :=
  ncLoc_prop_4_25 (mapsTo_level_s2F jStd hA G δ h0 hmono)
    (contDiff_levelMap_s2F jStd hA G δ h0 hmono) isOpen_ball (prop_4_25_s2F jStd hA G δ h0 hmono)

/-- **Memoir Proposition 4.8, p. 104, on the ball**, through memoir Proposition 4.26. -/
theorem prop_4_8_s2F_eta (hδ : 0 < δ 0) :
    Prop_4_8 (ball 0 (s2EtaRad jStd A)) (s2F jStd hA G δ h0 hmono) :=
  ncLoc_prop_4_8 isOpen_ball (mem_ball_self (s2EtaRad_pos jStd A))
    (isScSmooth_s2F_eta hA G δ h0 hmono) (prop_4_23_s2F_eta hA G δ h0 hmono hδ)
    (prop_4_25_s2F_eta hA G δ h0 hmono)

/-- The weights `δ_n = n + 1`. -/
def s2EtaW8 : ℕ → ℝ := fun n => (n : ℝ) + 1

lemma s2EtaW8_nonneg : 0 ≤ s2EtaW8 0 := by norm_num [s2EtaW8]

lemma s2EtaW8_mono : StrictMono s2EtaW8 := fun a b h => by
  simp only [s2EtaW8]; exact_mod_cast Nat.add_lt_add_right h 1

/-- **The statements are not vacuous**: an atlas with discs in the charts and glue data exist,
and with `δ_n = n + 1` Propositions 4.23 (index `6` at every smooth point of the ball), 4.25 and
4.8 hold for `f_u` on a ball of positive radius. -/
theorem prop_4_23_s2F_eta_witness :
    ∃ (A : SectionAtlas (E := E2) sphere3 ncMU) (hA : DiscsInCharts A) (G : GlueData A),
      0 < s2EtaRad jStd A ∧
      Prop_4_23 (ball 0 (s2EtaRad jStd A)) (s2F jStd hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono)
        ⊥ ⊤ (isScSmooth_s2F_eta hA G _ _ _) ∧
      (∀ (x : (s2SecSc hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) 1)
        (hx : x ∈ (s2SecSc hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono).lvlSet
          (ball 0 (s2EtaRad jStd A)) 1)
        (hs : x ∈ (s2SecSc hA s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono).smoothLvl 1),
        scIndex (derivOpAt (isScSmooth_s2F_eta hA G _ _ _) hx hs) = 6) ∧
      Prop_4_25 (ball 0 (s2EtaRad jStd A)) (s2F jStd hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono)
        ⊥ ⊤ ∧
      Prop_4_8 (ball 0 (s2EtaRad jStd A))
        (s2F jStd hA G s2EtaW8 s2EtaW8_nonneg s2EtaW8_mono) := by
  obtain ⟨A, hA⟩ := ncM_discsInCharts_atlas
  obtain ⟨G⟩ := exists_glueData sphere3_chartsOnto A rfl
  have hδ : 0 < s2EtaW8 0 := by norm_num [s2EtaW8]
  exact ⟨A, hA, G, s2EtaRad_pos jStd A, prop_4_23_s2F_eta hA G _ _ _ hδ,
    fun x hx hs => (s2_derivOpAt_eta hA G _ _ _ hδ hx hs).2,
    prop_4_25_s2F_eta hA G _ _ _, prop_4_8_s2F_eta hA G _ _ _ hδ⟩

end GWMemoir
