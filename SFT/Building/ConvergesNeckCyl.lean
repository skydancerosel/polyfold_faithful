import SFT.Building.ConvergesNeckEdge
import SFT.Building.ConvergesNeckEndGrad
import SFT.Building.NeckNear
import SFT.Building.PiecesNearGrad

/-!
# The necks and the ends of convergent buildings are near trivial cylinders

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 5.4 and 10.2; HWZ, *Finite energy cylinders of small area*, Ergodic Theory Dynam. Systems 22 (2002).

Let the `J̃`-holomorphic buildings `B_n`, with bounded `ω`-area, converge to `B`.

* `LimEnd`: near the point `z` the map of `B` is a trivial cylinder over the orbit `P` plus a remainder which has a bounded gradient and tends to `0`.
* **`DomRep.exists_near_end`**: at a puncture of `B` which is not glued, the `B_n` are, from a common depth on, near trivial cylinders over the same orbit, with one bound for the gradients.
* **`DomRep.exists_near_iface`**: the same at an interface of `B`, on the glued necks `(S₀, R_n - S₀)` and on the two half-cylinders if the interface is not glued.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Fintype I] {X : I → NodalSurface 0}
  {𝒟 : ∀ c, SmallDiskStructure (X c)} {B : BuildingData H (NodedSurface.sigma X)} {P₁ F₀ : Set (NodedSurface.sigma X).S}
  {𝒰 : Ultrafilter ℕ} {Z : ℕ → I → NodalSurface 0} {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))}
  {Λ : GeometricLim Φ B Bn} {𝓕 : BuildingFamily B P₁ F₀} {J : H.CompatibleJ} {δ : WeightSequence J} {N : ℕ}

theorem NearCyl.mono {P : PeriodicOrbit E Q} {Ψ : Q → RN N} {γ : AddCircle (1 : ℝ) → Q} {b : Bool} {B ρ : ℝ} {I I' : Set ℝ} {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q} (h : NearCyl J P Ψ γ b B ρ I a u) (hI : I' ⊆ I) :
    NearCyl J P Ψ γ b B ρ I' a u := ⟨h.hol.mono hI, fun p hp => h.grad p ⟨hI hp.1, hp.2⟩, fun s hs => h.near s (hI hs)⟩

/-- **The map of `B` near `z`** in the polar coordinates of the disc: `(± T s + c, γ(± k t + m)) + g(s, t)`, where `g` has a gradient bounded by `C` and tends to `0`. -/
structure LimEnd (B : BuildingData H (NodedSurface.sigma X)) (φ : OpenPartialHomeomorph (NodedSurface.sigma X).S ℂ) (Ψ : Q → RN N) (P : PeriodicOrbit E Q) (γ : AddCircle (1 : ℝ) → Q) (b : Bool) (c m C : ℝ) (g : ℝ × ℝ → Tgt N) : Prop where
  read : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ((B.a ((NodedSurface.sigma X).polar φ p), Ψ (B.u ((NodedSurface.sigma X).polar φ p))) : Tgt N) = stdEnd (loopR (Ψ ∘ γ)) (sgn b * P.T) (sgnK b P.k) c m p + g p
  nonneg : 0 ≤ C
  der : ∀ p : ℝ × ℝ, 0 < p.1 → DifferentiableAt ℝ g p ∧ ‖fderiv ℝ g p‖ ≤ C
  tail : ∀ ε, 0 < ε → ∃ S, 0 ≤ S ∧ ∀ p : ℝ × ℝ, S ≤ p.1 → ‖g p‖ ≤ ε

/-- The statement on half-cylinders of `exists_nearCyl`. -/
private def HalfStmt (J : H.CompatibleJ) (P : PeriodicOrbit E Q) (Ψ : Q → RN N) (γ : AddCircle (1 : ℝ) → Q) (L B ρ₁ ρ ℓ : ℝ) (U : Set Q) : Prop :=
  ∀ (b : Bool) (I : Set ℝ) (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (s₀ : ℝ), IsOpen I → IsJCyl J I a u → Ici s₀ ⊆ I → (∀ s, s₀ ≤ s → ∀ t, u (s, t) ∈ U) → (∀ s₁ τ, ∫ q in Icc s₀ s₁ ×ˢ Icc τ (τ + 1), cylOm H u q ≤ L) →
      (∀ τ, ∫ t in τ..τ + 1, |fderiv ℝ a (s₀, t) (1, 0)| ≤ L) → (∃ᶠ s₁ in atTop, ∀ τ, ∫ t in τ..τ + 1, |fderiv ℝ a (s₁, t) (1, 0)| ≤ L) →
      ∀ s', s₀ + ℓ ≤ s' → ∀ m : ℝ, (∀ t : ℝ, ‖Ψ (u (s', t)) - Ψ (γ ((sgn b * P.k * (t + m) : ℝ) : AddCircle (1 : ℝ)))‖ ≤ ρ₁) → NearCyl J P Ψ γ b B ρ (Ioi (s₀ + ℓ)) a u

/-- A pointwise bound gives a bound of the integral over a circle. -/
theorem integral_circle_le {f : ℝ → ℝ} {L : ℝ} (h : ∀ t, |f t| ≤ L) (τ : ℝ) : ∫ t in τ..τ + 1, |f t| ≤ L := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := τ) (b := τ + 1) (f := fun t => |f t|) (C := L) fun t _ => by rw [Real.norm_eq_abs, abs_abs]; exact h t
  rw [add_sub_cancel_left, abs_one, mul_one] at h1
  exact (le_abs_self _).trans h1

namespace DomRep

variable (R : DomRep Λ 𝓕) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hB : B.IsBuilding 3 (δ.δ 0).δ) (hBn : ∀ n, (Bn n).IsBuilding 3 (δ.δ 0).δ)
  (hh₀ : ∀ x ∉ B.punct, x ∉ (NodedSurface.sigma X).nodalPts → ∀ v, (NodedSurface.sigma X).tmap B.a B.u x ((NodedSurface.sigma X).j.J x v) = J.Jtilde (B.u x) ((NodedSurface.sigma X).tmap B.a B.u x v))
  (hh : ∀ n, ∀ x ∉ (Bn n).punct, x ∉ (NodedSurface.sigma (Z n)).nodalPts → ∀ v, (NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x ((NodedSurface.sigma (Z n)).j.J x v) =
      J.Jtilde ((Bn n).u x) ((NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x v))
  {A : ℝ} (hA : ∀ᶠ i in (𝒰 : Filter ℕ), (NodedSurface.sigma (Z i)).surfaceIntegral (pullOm H.om (Bn i).u) ≤ A)
  {Ψ : Q → RN N} (hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ Ψ) {O : orbits H} {γ : EmbeddedLoop E Q} (hγ : γ ∈ O.1.reps)
include h𝒰 hB hBn hh₀ hh hΨ hγ

/-- The loops at large depth, with the phase of `EmbNear`. -/
private theorem loop_le {z : (NodedSurface.sigma X).S} (hz : z ∈ B.punct) {b : Bool} {c m C : ℝ} {g : ℝ × ℝ → Tgt N} (hE : LimEnd B (𝓕.𝔅.chart z) Ψ O.1 γ.1 b c m C g) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) :
    ∃ S, 0 ≤ S ∧ ∀ s, S ≤ s → ∀ᶠ i in (𝒰 : Filter ℕ), ∀ t : ℝ, ‖Ψ (R.cylU i z (s, t)) - Ψ (γ.1 ((sgn b * O.1.k * (t + m / (sgn b * O.1.k)) : ℝ) : AddCircle (1 : ℝ)))‖ ≤ ρ₁ := by
  obtain ⟨S, hS, h1⟩ := hE.tail (ρ₁ / 2) (half_pos hρ₁)
  refine ⟨S, hS, fun s hs => ?_⟩
  filter_upwards [R.exists_edge_loop h𝒰 hB hBn hh₀ hh hΨ (Or.inl hz) hE.read hρ₁ h1 (hS.trans hs) hs] with i hi t
  have h2 : ((sgnK b O.1.k : ℤ) : ℝ) = sgn b * O.1.k := by cases b <;> simp [sgnK, sgn]
  have h3 : sgn b * (O.1.k : ℝ) ≠ 0 := by rw [← h2]; exact_mod_cast sgnK_ne b O.1
  have h4 : sgn b * O.1.k * (t + m / (sgn b * O.1.k)) = (sgnK b O.1.k : ℤ) * t + m := by rw [h2, mul_add, mul_div_cancel₀ _ h3]
  rw [h4]; exact hi t

include hA in
/-- Half-cylinders. -/
private theorem near_half {z : (NodedSurface.sigma X).S} (hz : z ∈ B.punct) (hO : B.orbit z = some O) {b : Bool} {c m C : ℝ} {g : ℝ × ℝ → Tgt N} (hE : LimEnd B (𝓕.𝔅.chart z) Ψ O.1 γ.1 b c m C g) {L B' ρ₁ ρ ℓ : ℝ} {U : Set Q}
    (hL1 : A ≤ L) (hL2 : O.1.T + C + 1 ≤ L) (hU : IsOpen U) (hγU : ∀ t, γ.1 t ∈ U) (hρ₁ : 0 < ρ₁) (hℓ : 0 < ℓ) (key : HalfStmt J O.1 Ψ γ.1 L B' ρ₁ ρ ℓ U) :
    ∃ S₁ : ℝ, 0 < S₁ ∧ ∀ S, S₁ ≤ S → ∀ᶠ i in (𝒰 : Filter ℕ), (R.cc i).at' z = 0 → NearCyl J O.1 Ψ γ.1 b B' ρ (Ioi (S + ℓ)) (R.cylA i z) (R.cylU i z) := by
  have hz' : z ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts := Or.inl hz
  obtain ⟨S₁, hS₁, h1⟩ := R.exists_depth h𝒰 hB.isShape hz hO hγ hU (range_subset_iff.2 hγU)
  obtain ⟨S₂, hS₂, h2⟩ := R.loop_le h𝒰 hB hBn hh₀ hh hΨ hγ hz hE hρ₁
  refine ⟨max 1 (max S₁ S₂), lt_max_of_lt_left one_pos, fun S hS => ?_⟩
  have s1 : S₁ ≤ S := (le_max_left _ _).trans ((le_max_right _ _).trans hS)
  have s2 : S₂ ≤ S := (le_max_right _ _).trans ((le_max_right _ _).trans hS)
  have s0 : 0 < S := one_pos.trans_le ((le_max_left _ _).trans hS)
  have hT : |sgn b * O.1.T| = O.1.T := by cases b <;> simp [sgn, abs_of_pos O.1.T_pos]
  have hloop : ContDiff ℝ ∞ (loopR (Ψ ∘ γ.1)) := (hΨ.comp γ.2.smooth).contDiff
  filter_upwards [h1, h2 (S + ℓ) (by linarith), R.exists_edge_ds h𝒰 hB hBn hh₀ hh hΨ hz' hloop hE.read hE.nonneg hE.der s0, R.eventually_isJCyl hB.isShape hBn hh,
    R.eventually_area_le hB.isShape hBn hh (δ.δ 0).pos, hA, R.eventually_ds_le hB.isShape hBn (δ.δ 0).pos (δ.δ 0).lt] with i a1 a2 a3 a4 a5 a6 a7 h0
  have hn : ∀ s, 0 ≤ s → ∀ t, R.InNeck i z (s, t) := fun s hs t => (R.inNeck_of_zero h0 _).2 hs
  refine key b (Ioi 0) _ _ S isOpen_Ioi (a4 z hz' _ fun s hs t => hn s (le_of_lt hs) t) (fun s hs => s0.trans_le hs) (fun s hs t => a1 (s, t) (s1.trans hs) fun h => absurd h0 h) (fun s₁ τ => ?_)
    (integral_circle_le fun t => (a3 t).trans (by rw [hT]; exact hL2)) ?_ (S + ℓ) le_rfl _ a2
  · exact (a5 z hz' S s₁ (fun s hs t => hn s (s0.le.trans hs.1) t) τ).trans (a6.trans hL1)
  · exact ((a7 z hz h0 O hO).mono fun s hs => integral_circle_le fun t => (hs t).trans (by linarith [hE.nonneg])).frequently

variable [CompactSpace Q] (hn : 2 ≤ n) (hi : Injective Ψ)
include hA hn hi

/-- **The ends of the `B_n` at a puncture which is not glued.** -/
theorem exists_near_end {z : (NodedSurface.sigma X).S} (hz : z ∈ B.punct) (hO : B.orbit z = some O) {b : Bool} {c m C : ℝ} {g : ℝ × ℝ → Tgt N} (hE : LimEnd B (𝓕.𝔅.chart z) Ψ O.1 γ.1 b c m C g) :
    ∃ B', 0 ≤ B' ∧ ∀ ρ, 0 < ρ → ∃ S₀ : ℝ, 0 < S₀ ∧ ∀ᶠ i in (𝒰 : Filter ℕ), (R.cc i).at' z = 0 → NearCyl J O.1 Ψ γ.1 b B' ρ (Ioi S₀) (R.cylA i z) (R.cylU i z) := by
  obtain ⟨B', hB', ρ₁, hρ₁, h1⟩ := exists_nearCyl J hn O.2 hγ hΨ hi (max A (O.1.T + C + 1))
  refine ⟨B', hB', fun ρ hρ => ?_⟩
  obtain ⟨U, hU, hγU, ℓ, hℓ, -, h2⟩ := h1 ρ hρ
  obtain ⟨S, hS, h3⟩ := R.near_half h𝒰 hB hBn hh₀ hh hA hΨ hγ hz hO hE (le_max_left _ _) (le_max_right _ _) hU hγU hρ₁ hℓ h2
  exact ⟨S + ℓ, by positivity, h3 S le_rfl⟩

/-- **The necks of the `B_n` at an interface of `B`.** -/
theorem exists_near_iface {k : I} {x : General.nodalPts (X k)} (hx : B.IsIface (inc X k x.1) (inc X k (partner x).1)) (hO : B.orbit (inc X k x.1) = some O) {c m C c' m' C' : ℝ} {g g' : ℝ × ℝ → Tgt N}
    (hE : LimEnd B (𝓕.𝔅.chart (inc X k x.1)) Ψ O.1 γ.1 true c m C g) (hE' : LimEnd B (𝓕.𝔅.chart (inc X k (partner x).1)) Ψ O.1 γ.1 false c' m' C' g') :
    ∃ B', 0 ≤ B' ∧ ∀ ρ, 0 < ρ → ∃ S₀ : ℝ, 0 < S₀ ∧ ∀ᶠ i in (𝒰 : Filter ℕ),
      (∀ l ϑ : ℝ, (R.cc i k).at' x = expPolar (l, ϑ) → NearCyl J O.1 Ψ γ.1 true B' ρ (Ioo S₀ (l - S₀)) (R.cylA i (inc X k x.1)) (R.cylU i (inc X k x.1))) ∧
      ((R.cc i k).at' x = 0 → NearCyl J O.1 Ψ γ.1 true B' ρ (Ioi S₀) (R.cylA i (inc X k x.1)) (R.cylU i (inc X k x.1)) ∧
        NearCyl J O.1 Ψ γ.1 false B' ρ (Ioi S₀) (R.cylA i (inc X k (partner x).1)) (R.cylU i (inc X k (partner x).1))) := by
  set z := inc X k x.1 with hzdef
  set z' := inc X k (partner x).1 with hzdef'
  have hz : z ∈ B.punct := Or.inl (Or.inr ⟨_, hx⟩)
  have hz' : z' ∈ B.punct := Or.inr (Or.inr ⟨_, hx⟩)
  have hO' : B.orbit z' = some O := (hB.orbit_iface _ _ hx).symm.trans hO
  have e1 : ∀ i, (R.cc i).at' z = (R.cc i k).at' x := fun i => (R.cc i).at_mk x
  have e2 : ∀ i, (R.cc i).at' z' = (R.cc i k).at' x := fun i => ((R.cc i).at_mk (partner x)).trans ((R.cc i k).at_partner x)
  set L := max A (max (O.1.T + C + 1) (O.1.T + C' + 1)) with hL
  have hL1 : A ≤ L := le_max_left _ _
  have hL2 : O.1.T + C + 1 ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hL3 : O.1.T + C' + 1 ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨B', hB', ρ₁, hρ₁, h1⟩ := exists_nearCyl J hn O.2 hγ hΨ hi L
  refine ⟨B', hB', fun ρ hρ => ?_⟩
  obtain ⟨U, hU, hγU, ℓ, hℓ, hneck, hhalf⟩ := h1 ρ hρ
  obtain ⟨S₁, hS₁, a1⟩ := R.near_half h𝒰 hB hBn hh₀ hh hA hΨ hγ hz hO hE hL1 hL2 hU hγU hρ₁ hℓ hhalf
  obtain ⟨S₂, hS₂, a2⟩ := R.near_half h𝒰 hB hBn hh₀ hh hA hΨ hγ hz' hO' hE' hL1 hL3 hU hγU hρ₁ hℓ hhalf
  obtain ⟨S₃, hS₃, a3⟩ := R.exists_depth h𝒰 hB.isShape hz hO hγ hU (range_subset_iff.2 hγU)
  obtain ⟨S₄, hS₄, a4⟩ := R.loop_le h𝒰 hB hBn hh₀ hh hΨ hγ hz hE hρ₁
  set S := max (max S₁ S₂) (max S₃ S₄) with hS
  have s1 : S₁ ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have s2 : S₂ ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have s3 : S₃ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have s4 : S₄ ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have s0 : 0 < S := hS₁.trans_le s1
  have hT : |sgn true * O.1.T| = O.1.T := by simp [sgn, abs_of_pos O.1.T_pos]
  have hT' : |sgn false * O.1.T| = O.1.T := by simp [sgn, abs_of_pos O.1.T_pos]
  have hloop : ContDiff ℝ ∞ (loopR (Ψ ∘ γ.1)) := (hΨ.comp γ.2.smooth).contDiff
  have hlong : ∀ᶠ i in (𝒰 : Filter ℕ), ‖(R.cc i k).at' x‖ < Real.exp (-2 * Real.pi * (2 * (S + ℓ))) := (R.at_lim k x).norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact Real.exp_pos _))
  refine ⟨S + ℓ, by positivity, ?_⟩
  filter_upwards [a1 S s1, a2 S s2, a3, a4 (S + ℓ) (by linarith), R.exists_edge_ds h𝒰 hB hBn hh₀ hh hΨ (Or.inl hz) hloop hE.read hE.nonneg hE.der s0,
    R.exists_edge_ds h𝒰 hB hBn hh₀ hh hΨ (Or.inl hz') hloop hE'.read hE'.nonneg hE'.der s0, R.eventually_isJCyl hB.isShape hBn hh, R.eventually_area_le hB.isShape hBn hh (δ.δ 0).pos, hA,
    R.eventually_strip_rev hB.isShape, hlong] with i b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  refine ⟨fun l ϑ hl => ?_, fun h0 => ⟨b1 ((e1 i).trans h0), b2 ((e2 i).trans h0)⟩⟩
  have hπ := Real.pi_pos
  have hlS : 2 * (S + ℓ) < l := by
    rw [hl, GWMemoir.norm_expPolar, Real.exp_lt_exp] at b11
    change -2 * Real.pi * l < _ at b11
    nlinarith
  have hcz : (R.cc i).at' z = expPolar (l, ϑ) := (e1 i).trans hl
  have hin : ∀ s, 0 < s → s < l → ∀ t, R.InNeck i z (s, t) := fun s h1 h2 t => (R.inNeck_iff hcz _).2 ⟨h1.le, h2⟩
  have hsub : Icc S (l - S) ⊆ Ioo 0 l := fun s hs => ⟨s0.trans_le hs.1, by linarith [hs.2]⟩
  have hrev : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < l → R.strip i z p = R.strip i z' (l - p.1, ϑ - p.2) := b10 k x l ϑ hl
  have e3 : l - S - ℓ = l - (S + ℓ) := by ring
  have h3 := hneck true (Ioo 0 l) (R.cylA i z) (R.cylU i z) S (l - S) isOpen_Ioo (b7 z (Or.inl hz) _ fun s hs t => hin s hs.1 hs.2 t) hsub
    (fun s hs t => b3 (s, t) (s3.trans hs.1) fun _ => ?_) (fun τ => (b8 z (Or.inl hz) S (l - S) (fun s hs t => hin s (hsub hs).1 (hsub hs).2 t) τ).trans (b9.trans hL1))
    (integral_circle_le fun t => (b5 t).trans (by rw [hT]; exact hL2)) (integral_circle_le fun t => ?_) (S + ℓ) ⟨le_rfl, by linarith⟩ _ b4
  · rwa [e3] at h3
  · rw [hcz, GWMemoir.norm_expPolar, GWMemoir.norm_expPolar, ← Real.exp_add, Real.exp_le_exp]
    change -2 * Real.pi * l ≤ -2 * Real.pi * S₃ + -2 * Real.pi * s
    have := hs.2
    nlinarith
  · rw [R.fderiv_cylA_rev hrev (p := (l - S, t)) (by change 0 < l - S; linarith) (by change l - S < l; linarith), abs_neg]
    have e4 : l - (l - S, t).1 = S := by change l - (l - S) = S; ring
    rw [e4]
    exact (b6 _).trans (by rw [hT']; exact hL3)

end DomRep

end SFT
