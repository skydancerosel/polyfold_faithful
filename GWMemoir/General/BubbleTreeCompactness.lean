import GWMemoir.General.BubbleTreeInitial
import GWMemoir.General.CompactnessConvergence

/-!
# Bubble trees: the limit of a sequence of holomorphic maps

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Proposition 4.9 and Remark 4.10 (pp. 103–104).  `U_n : Y_n → Q` are `J`-holomorphic maps of bounded
energy on surfaces which are glued from a nodal surface `S` with stable components, with structures
`k_n → j` and parameters `c_n → 0`.  This contains the case of a surface without nodes with varying
structures, and the case of necks `[-R_n, R_n] × S¹`, `R_n → ∞`, of the domains.

* **`exists_annulus_derivatives`**: decay of all derivatives on annuli, with every rate `μ < 2π`.
* **`BubbleState.neck_decay_derivatives`**: the same on the necks of a bubble tree.
* `GluedSeq.ofGlued`, `GluedSeq.ofStructures`: the surfaces `S_{c_n}`, and `(S, k_n)`.
* **`GluedSeq.exists_final_state`**: the bubble tree of a subsequence.
* **`exists_geometricConvergence`**: a subsequence converges geometrically to a stable map.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric Function

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {m : ℕ}

/-! ## 1. All derivatives on the necks -/

/-- **Decay of all derivatives on annuli**, read on the cylinder `z = e^{-2πζ}` in one chart of `Q`, with
every rate `μ < 2π`: if the energy on `{a < |z| < b}` is less than `e²`, `e ≤ ε₀`, the derivatives are at most
`C_n e e^{-μ d}`, where `d` is the distance to the ends. -/
theorem exists_annulus_derivatives [CompactSpace Q] [T2Space Q] (Λ : ActionCover om J)
    (hJ : IsCompatible om J) {μ : ℝ} (hμ : 0 < μ) (hμ' : μ < 2 * Real.pi) :
    ∃ (ε₀ : ℝ) (C : ℕ → ℝ), 0 < ε₀ ∧ (∀ n, 0 ≤ C n) ∧ ∀ (u : ℂ → Q) (a b e : ℝ), 0 ≤ a → 0 < b →
      IsJHol J u (annulus a b) → 0 < e → e ≤ ε₀ → energy om J u (annulus a b) < ENNReal.ofReal (e ^ 2) →
      ∃ q ∈ Λ.I, ∀ a' : ℝ, a < a' → radLog (b / 2) + 2 ≤ radLog a' →
        ∀ ζ : ℂ, ζ.re ∈ Icc (radLog (b / 2) + 1) (radLog a' - 1) →
          u (cylMap ζ) ∈ Λ.inner q ∧ ∀ n,
          ‖iteratedFDeriv ℝ n (fderiv ℝ (chartRead (E := E) q fun ζ => u (cylMap ζ))) ζ‖ ≤
            C n * e * Real.exp (-(μ * min (ζ.re - radLog (b / 2)) (radLog a' - ζ.re))) := by
  obtain ⟨ε₁, C₁, hε₁, hC₁, h1⟩ := exists_annulus_cylinder Λ hJ hμ hμ'
  obtain ⟨η₂, C₂, hη₂, hC₂, h2⟩ := Λ.exists_cylinder_decay hJ hμ hμ'
  obtain ⟨η₃, hη₃, h3⟩ := Λ.exists_cylinder_decay_derivatives hJ hμ hμ'
  choose C₃ hC₃ h3 using h3
  refine ⟨min (Real.sqrt ε₁) (min (η₂ / C₁) (η₃ / C₁)), fun n => C₃ n * C₁ * Real.exp (μ / 2),
    lt_min (Real.sqrt_pos.2 hε₁) (lt_min (div_pos hη₂ hC₁) (div_pos hη₃ hC₁)), fun n =>
      mul_nonneg (mul_nonneg (hC₃ n) hC₁.le) (Real.exp_pos _).le, fun u a b e ha hb hu he hle hE => ?_⟩
  obtain ⟨l1, l2, l3⟩ : e ≤ Real.sqrt ε₁ ∧ e ≤ η₂ / C₁ ∧ e ≤ η₃ / C₁ := by simpa only [le_min_iff] using hle
  rw [le_div_iff₀ hC₁] at l2 l3
  have hE1 : energy om J u (annulus a b) < ENNReal.ofReal ε₁ :=
    hE.trans_le (ENNReal.ofReal_le_ofReal (by
      have := mul_self_le_mul_self he.le l1
      rw [Real.mul_self_sqrt hε₁.le] at this; nlinarith))
  have hsq : Real.sqrt (energy om J u (annulus a b)).toReal ≤ e :=
    Real.sqrt_le_iff.2 ⟨he.le, ENNReal.toReal_le_of_le_ofReal (by positivity) hE.le⟩
  obtain ⟨q', hq', h4⟩ := h1 u a b ha hb hu hE1
  set s₁ := radLog (b / 2) + 1 / 2 with hs₁
  obtain ⟨q, hq, hst⟩ := Λ.exists_start (u (cylMap (pt s₁ 0)))
  refine ⟨q, hq, fun a' ha' hs ζ hζ => ?_⟩
  have ha0 : 0 < a' := ha.trans_lt ha'
  have hmid : 0 < (a + a') / 2 := by linarith
  set s₂ := radLog a' - 1 / 2 with hs₂
  have hs1 : radLog b < radLog (b / 2) := radLog_lt (by positivity) (by linarith)
  have hs2 : radLog a' < radLog ((a + a') / 2) := radLog_lt hmid (by linarith)
  have hmaps : MapsTo cylMap {z | radLog b < z.re ∧ z.re < radLog ((a + a') / 2)} (annulus a b) := by
    intro z hz
    have hanti : ∀ {s s' : ℝ}, s < s' → Real.exp (-(2 * Real.pi) * s') < Real.exp (-(2 * Real.pi) * s) :=
      fun {s s'} hss => Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
    rw [annulus, mem_ofPred_eq, norm_cylMap]
    refine ⟨?_, ?_⟩
    · have := hanti hz.2
      rw [exp_radLog hmid] at this; linarith
    · have := hanti hz.1
      rwa [exp_radLog hb] at this
  have hw : IsJHol J (fun ζ => u (cylMap ζ)) {z | radLog b < z.re ∧ z.re < radLog ((a + a') / 2)} :=
    hu.comp_hol (isOpen_annulus a b) (isOpen_strip _ _) differentiable_cylMap.differentiableOn hmaps
  have hper : IsPeriodicMap fun ζ => u (cylMap ζ) := fun z => by change u _ = u _; rw [cylMap_add_I]
  have b1 : radLog b < s₁ := by linarith
  have b2 : s₁ ≤ s₂ := by linarith
  have b3 : s₂ < radLog ((a + a') / 2) := by linarith
  have hden : ∀ z : ℂ, z.re ∈ Icc s₁ s₂ → Real.sqrt (energyDensity om J (fun ζ => u (cylMap ζ)) z) ≤ e * C₁ :=
    fun z hz => by
      refine (h4 a' ha' (by linarith) z hz).2.trans ?_
      have c1 : Real.exp (-(μ * min (z.re - radLog (b / 2)) (radLog a' - z.re))) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hμ.le (le_min (by linarith [hz.1]) (by linarith [hz.2]))))
      calc _ ≤ C₁ * Real.sqrt (energy om J u (annulus a b)).toReal * 1 :=
            mul_le_mul_of_nonneg_left c1 (by positivity)
        _ ≤ e * C₁ := by rw [mul_one, mul_comm]; exact mul_le_mul_of_nonneg_right hsq hC₁.le
  have hz : ζ.re ∈ Icc (s₁ + 1 / 2) (s₂ - 1 / 2) := ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
  refine ⟨(h2 _ _ _ _ _ 0 _ q hw hper b1 b2 b3 hq hst (by positivity) l2 hden ζ
    ⟨by linarith [hz.1], by linarith [hz.2]⟩).1, fun n => ?_⟩
  refine (h3 n _ _ _ _ _ 0 _ q hw hper b1 b2 b3 hq hst (by positivity) l3 hden ζ hz).trans ?_
  have e1 : min (ζ.re - s₁) (s₂ - ζ.re) = min (ζ.re - radLog (b / 2)) (radLog a' - ζ.re) - 1 / 2 := by
    rw [← min_sub_sub_right]; congr 1 <;> ring
  have e2 : Real.exp (-(μ * min (ζ.re - s₁) (s₂ - ζ.re))) = Real.exp (μ / 2) *
      Real.exp (-(μ * min (ζ.re - radLog (b / 2)) (radLog a' - ζ.re))) := by
    rw [e1, ← Real.exp_add]; congr 1; ring
  rw [e2]
  exact le_of_eq (by ring)

variable {ε : ℝ} {Y : ℕ → NodalSurface m} {U : ∀ n, (Y n).S → Q} {C : ℝ≥0∞}

/-- **Decay of all derivatives on the necks**: in cylindrical coordinates, in one chart of `Q`, the
derivatives of order `i + 1` of the maps on the neck at `y` are at most `C_i η e^{-μ d}`, where `d` is the
distance to the ends of the neck and `η` is small if the neck is short.  Here `μ < 2π` is arbitrary. -/
theorem BubbleState.neck_decay_derivatives [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    (Λ : ActionCover om J) {D : GluedSeq Y} {V : D.X.S → Q} {Ψ : D.X.S → OpenPartialHomeomorph D.X.S ℂ}
    {M : D.X.S → ℝ≥0∞} (h : BubbleState om J ε U D V ∅ Ψ M) (hU : IsHolSeq om J U C) (y : nodalPts D.X)
    {μ : ℝ} (hμ : 0 < μ) (hμ' : μ < 2 * Real.pi) : ∃ C' : ℕ → ℝ, (∀ i, 0 ≤ C' i) ∧ ∀ η : ℝ, 0 < η →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ᶠ n in atTop, ∃ q ∈ Λ.I, ∀ a' : ℝ, ‖(D.c n).at' y‖ / ρ < a' →
        radLog (ρ / 2) + 2 ≤ radLog a' → ∀ ζ : ℂ, ζ.re ∈ Icc (radLog (ρ / 2) + 1) (radLog a' - 1) →
          D.pull U n ((D.𝒟.chart y).symm (cylMap ζ)) ∈ Λ.inner q ∧ ∀ i,
          ‖iteratedFDeriv ℝ i (fderiv ℝ (chartRead (E := E) q
              fun ζ => D.pull U n ((D.𝒟.chart y).symm (cylMap ζ)))) ζ‖ ≤
            C' i * η * Real.exp (-(μ * min (ζ.re - radLog (ρ / 2)) (radLog a' - ζ.re))) := by
  obtain ⟨ε₀, C', hε₀, hC', key⟩ := exists_annulus_derivatives Λ hJ hμ hμ'
  have hd := h.neckData_node hU y
  refine ⟨C', hC', fun η hη => ?_⟩
  set e := min ε₀ η with he
  have he0 : 0 < e := lt_min hε₀ hη
  obtain ⟨ρ₁, hρ₁, h1⟩ := hd.mass.upper (ENNReal.ofReal (e ^ 2)) (ENNReal.ofReal_pos.2 (by positivity))
  set ρ := min ρ₁ 1 with hρ
  have hρ0 : 0 < ρ := lt_min hρ₁ one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  refine ⟨ρ, hρ0, hρ1, ?_⟩
  filter_upwards [h1] with n hn
  have hn0 := norm_nonneg ((D.c n).at' y)
  obtain ⟨q, hq, h3⟩ := key _ _ ρ e (div_nonneg hn0 hρ0.le) hρ0
    ((hd.hol n).mono (annulus_mono (le_div_self hn0 hρ0 hρ1) hρ1)) he0 (min_le_left _ _)
    (lt_of_le_of_lt (monotone_neck _ hn0 (min_le_left ρ₁ 1)) hn)
  refine ⟨q, hq, fun a' ha' hs ζ hζ => ⟨(h3 a' ha' hs ζ hζ).1, fun i => ((h3 a' ha' hs ζ hζ).2 i).trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (hC' i)) (Real.exp_pos _).le

/-! ## 2. The limit -/

/-- The surfaces `S_{c_n}` with structures `k_n → j` and parameters `c_n → 0`.  For `c_n ≠ 0` they contain the
long necks `|c_n| < |z| < 1`. -/
def GluedSeq.ofGlued {X : NodalSurface m} (𝒟 : SmallDiskStructure X) {c : ℕ → PlumbingPar X}
    {k : ℕ → AlmostComplexStructure E2 X.S} (hk : ∀ n, 𝒟.AgreesOn (k n))
    (hc : ∀ x, Tendsto (fun n => (c n).at' x) atTop (𝓝 0)) (hkj : Tendsto k atTop (𝓝 X.j)) :
    GluedSeq fun n => 𝒟.glueC (c n) (k n) (hk n) :=
  ⟨X, 𝒟, c, k, hk, fun _ => NodalSurface.Iso.refl _, hc, hkj⟩

/-- A surface `S` without nodes, with structures `k_n → j`. -/
def GluedSeq.ofStructures {X : NodalSurface m} (hX : nodalPts X = ∅) {k : ℕ → AlmostComplexStructure E2 X.S}
    (hkj : Tendsto k atTop (𝓝 X.j)) : GluedSeq fun n => withJ X (k n) :=
  let 𝒟 : SmallDiskStructure X := (exists_smallDiskStructure X (N := fun _ => univ) fun _ => univ_mem).choose
  have hk : ∀ n, 𝒟.AgreesOn (k n) := fun _ (x : nodalPts X) =>
    absurd x.2 (eq_empty_iff_forall_notMem.1 hX x.1)
  ⟨X, 𝒟, fun _ => 0, k, hk, fun n => (SmallDiskStructure.glueZeroIso (hk n)).symm,
    fun _ => tendsto_const_nhds, hkj⟩

/-- **Bubble trees**: let `Y_n` be nodal surfaces which are glued from a nodal surface `S`, all of whose
components are stable, with structures `k_n → j` and parameters `c_n → 0`, and let `U_n : Y_n → Q` be
`J`-holomorphic maps of bounded energy.  Then for a subsequence the surfaces `Y_n` are glued, with
parameters which tend to `0` and structures which converge, from the domain of a `J`-holomorphic stable map
`V`, the maps converge to `V` off the nodal points, and no energy is lost. -/
theorem GluedSeq.exists_final_state [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    (hε : IsSmallEnergy om J ε) (D : GluedSeq Y) (hU : IsHolSeq om J U C)
    (hst : ∀ x, ¬ D.X.IsUnstableComponent x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (D' : GluedSeq fun n => Y (φ n)) (V : D'.X.S → Q)
      (Ψ : D'.X.S → OpenPartialHomeomorph D'.X.S ℂ) (M : D'.X.S → ℝ≥0∞),
      BubbleState om J ε (fun n => U (φ n)) D' V ∅ Ψ M := by
  obtain ⟨φ, hφ, D₁, V₁, A, Ψ₁, M₁, h⟩ := D.exists_state hJ hε hU hst
  obtain ⟨ψ, hψ, D₂, V₂, Ψ₂, M₂, h'⟩ := h.exists_final hJ hε (hU.comp φ)
  exact ⟨fun n => φ (ψ n), hφ.comp hψ, D₂, V₂, Ψ₂, M₂, h'⟩

/-- **Compactness for stable maps**, the part of Gromov's theorem which does not use the compactness of the
spaces of noded Riemann surfaces: if the domains of `J`-holomorphic stable maps `α_n` of bounded energy are
glued from a fixed nodal surface with stable components, with structures `k_n → j` and parameters `c_n → 0`,
then a subsequence converges geometrically to a `J`-holomorphic stable map. -/
theorem exists_geometricConvergence [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) {k : ℕ} (hk : 3 ≤ k)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 2 * Real.pi) {αs : ℕ → StableMap om m k δ}
    (hU : IsHolSeq om J (fun n => (αs n).u) C) (D : GluedSeq fun n => (αs n).dom)
    (hst : ∀ x, ¬ D.X.IsUnstableComponent x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ α : StableMap om m k δ, IsJHolMap J α.dom α.u ∧
      Nonempty (GeometricConvergence J (fun n => αs (φ n)) α) := by
  obtain ⟨ε, hε0, hε⟩ := exists_isSmallEnergy (om := om) hJ
  have hs := hε ε hε0 le_rfl
  obtain ⟨φ, hφ, D', V, Ψ, M, h⟩ := D.exists_final_state hJ hs hU hst
  set T := h.toStableMap hJ hs (hU.comp φ) hk hδ hδ' with hT
  exact ⟨φ, hφ, ⟨D'.X, V, T.continuous, T.nodal, T.regular, T.matching, T.area_nonneg, T.stable⟩, h.hol,
    ⟨GeometricConvergence.ofBubbleState (αs := fun n => αs (φ n)) D' h T.continuous T.nodal T.regular
      T.matching T.area_nonneg T.stable⟩⟩

end GWMemoir.General
