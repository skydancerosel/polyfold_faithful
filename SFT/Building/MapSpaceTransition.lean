import SFT.Building.MapSpace
import SFT.Building.MapSpaceFamily

/-!
# Transition maps between the spaces of maps

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.1. `CombIso e B' B`: an isomorphism of the domains which preserves
the punctures, the floors and the periodic orbits; isomorphisms of buildings are examples, `Building.Iso.combIso`.

* `NodedSurface.IsHolChart.exists_change`: two holomorphic coordinates at a point differ by `p ↦ p + g(p)` on the
  half-cylinder, with `g` exponentially close to a constant.
* **`exists_transition`**: composition with `e` is an sc-smooth map of the spaces `ZSp`, for all coordinates and base
  parametrizations on both sides, and it transports the angles by `De`. For `e = Id` this is the independence of the choices.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

local notation "β" => Real.smoothTransition

noncomputable section

namespace SFT

open BuildingDisks

/-! ## 1. The change of a holomorphic coordinate -/

namespace NodedSurface

variable {X : NodedSurface} {x : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ}

/-- **Two holomorphic coordinates at a point**: `σ'(s, t) = σ((s, t) + g(e^{-2π(s+it)}))` for large `s`, with `g` smooth, and
`dφ = e^{-2πg(0)} dφ'` at the point. -/
theorem IsHolChart.exists_change (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x) :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ (∀ v, X.dφ φ x v = Complex.exp (-2 * Real.pi * g 0) * X.dφ φ' x v) ∧
      ∃ s₀, ∀ p : ℝ × ℝ, s₀ ≤ p.1 → 1 ≤ p.1 ∧ 1 ≤ p.1 + (g (expPolar p)).re ∧
        X.polar φ' p = X.polar φ (p.1 + (g (expPolar p)).re, p.2 + (g (expPolar p)).im) := by
  obtain ⟨hψ, hψ0, hd⟩ := hφ.analytic_change hφ'
  obtain ⟨g, hg, hgψ, hg0⟩ := exists_log hψ hψ0 hd
  refine ⟨g, hg, fun v => by rw [← hg0]; exact hφ.dφ_change hφ' v, ?_⟩
  obtain ⟨s₁, hs₁⟩ := hφ'.exists_polar_mem (mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hφ.1))
  have hre : ∀ᶠ w in 𝓝 (0 : ℂ), (g 0).re - 1 < (g w).re :=
    (Complex.continuous_re.comp hg.continuous).continuousAt.eventually (lt_mem_nhds (by simp))
  obtain ⟨s₂, hs₂⟩ := AreaR.areaR_exists_s_mem (hgψ.and hre)
  refine ⟨max (max s₁ s₂) (max 1 (2 - (g 0).re)), fun p hp => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := max_le_iff.1 hp |>.imp max_le_iff.1 max_le_iff.1
  obtain ⟨e1, e3⟩ := hs₂ p h2
  have e2 := (hs₁ p h1).2
  refine ⟨h3, by linarith, ?_⟩
  symm
  rw [polar, ← expPolar_mul_exp, ← e1]
  exact φ.left_inv e2

/-- `d(φ ∘ e) = dφ ∘ De`. -/
theorem Iso.dφ_chart {Y : NodedSurface} (e : X.Iso Y) {φ : OpenPartialHomeomorph Y.S ℂ} {x : X.S} (h : Y.IsHolChart φ (e.φ x))
    (v : E2) : X.dφ (e.chart φ) x v = Y.dφ φ (e.φ x) (e.D x v) :=
  congrArg (fun T : E2 →L[ℝ] ℂ => T v) (e.mfderiv_chart (h.2.2 _ h.1).1)

end NodedSurface

/-- Rays in `ℂ` after multiplication by `e^{-2πa}`. -/
theorem ray_shift (a : ℂ) {A : ℂ} {ϑ ϑ' : ℝ} (h : ϑ' = ϑ - a.im) :
    (∃ r : ℝ, 0 < r ∧ A = r * Complex.exp (-2 * Real.pi * ϑ' * Complex.I)) ↔
      ∃ r : ℝ, 0 < r ∧ Complex.exp (-2 * Real.pi * a) * A = r * Complex.exp (-2 * Real.pi * ϑ * Complex.I) := by
  have key : ∀ (a : ℂ) (A : ℂ) (ϑ ϑ' : ℝ), ϑ' = ϑ - a.im → (∃ r : ℝ, 0 < r ∧ A = r * Complex.exp (-2 * Real.pi * ϑ' * Complex.I)) →
      ∃ r : ℝ, 0 < r ∧ Complex.exp (-2 * Real.pi * a) * A = r * Complex.exp (-2 * Real.pi * ϑ * Complex.I) := by
    rintro a A ϑ ϑ' rfl ⟨r, hr, rfl⟩
    refine ⟨r * Real.exp (-2 * Real.pi * a.re), by positivity, ?_⟩
    have h1 : (-2 * Real.pi * a + -2 * Real.pi * (ϑ - a.im : ℝ) * Complex.I : ℂ) =
        ((-2 * Real.pi * a.re : ℝ) : ℂ) + -2 * Real.pi * ϑ * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im a]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]
      push_cast; ring
    rw [mul_left_comm, ← Complex.exp_add, h1, Complex.exp_add, ← Complex.ofReal_exp, Complex.ofReal_mul]
    ring
  refine ⟨key a A ϑ ϑ' h, fun h1 => ?_⟩
  have h2 := key (-a) _ ϑ' ϑ (by rw [Complex.neg_im]; linarith) h1
  rwa [← mul_assoc, ← Complex.exp_add, mul_neg, neg_add_cancel, Complex.exp_zero, one_mul] at h2

/-! ## 2. Isomorphisms of the combinatorial data -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- **An isomorphism of the domains which preserves punctures, floors and periodic orbits.** The maps are not compared. -/
structure CombIso {X' X : NodedSurface} (e : X'.Iso X) (B' : BuildingData H X') (B : BuildingData H X) : Prop where
  neg : ∀ x, x ∈ B'.neg ↔ e.φ x ∈ B.neg
  pos : ∀ x, x ∈ B'.pos ↔ e.φ x ∈ B.pos
  floor : ∀ x, B'.floor x = B.floor (e.φ x)
  orbit : ∀ x, B'.orbit x = B.orbit (e.φ x)

/-- The identity. -/
theorem CombIso.refl {X : NodedSurface} (B : BuildingData H X) : CombIso (NodedSurface.Iso.refl X) B B :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl⟩

/-- **Isomorphisms of buildings** are of this kind. -/
theorem Building.Iso.combIso [T2Space Q] {k : ℕ} {δ₀ : OrbitsStar H → ℝ} {α α' : Building H k δ₀} (f : α.Iso α') (hk : 3 ≤ k)
    (hδ : ∀ o, 0 < δ₀ o) (hδ' : ∀ o, δ₀ o < 2 * Real.pi) : CombIso f.φ α.data α'.data where
  neg x := by rw [← f.neg]; exact (f.φ.injective.mem_set_image).symm
  pos x := by rw [← f.pos]; exact (f.φ.injective.mem_set_image).symm
  floor x := (f.floor x).symm
  orbit x := (f.orbit hk hδ hδ' x).symm

namespace CombIso

variable {X' X : NodedSurface} {e : X'.Iso X} {B' : BuildingData H X'} {B : BuildingData H X} (h : CombIso e B' B)
include h

theorem isIface (z z' : X'.S) : B'.IsIface z z' ↔ B.IsIface (e.φ z) (e.φ z') := by
  rw [BuildingData.IsIface, BuildingData.IsIface, e.mem_nodes_iff, h.floor, h.floor]

theorem mem_punct (z : X'.S) : z ∈ B'.punct ↔ e.φ z ∈ B.punct := by
  refine or_congr (or_congr (h.pos z) ⟨?_, ?_⟩) (or_congr (h.neg z) ⟨?_, ?_⟩)
  · rintro ⟨z', hz⟩; exact ⟨_, (h.isIface _ _).1 hz⟩
  · rintro ⟨z', hz⟩
    obtain ⟨z', rfl⟩ := e.φ.surjective z'
    exact ⟨_, (h.isIface _ _).2 hz⟩
  · rintro ⟨z', hz⟩; exact ⟨_, (h.isIface _ _).1 hz⟩
  · rintro ⟨z', hz⟩
    obtain ⟨z', rfl⟩ := e.φ.surjective z'
    exact ⟨_, (h.isIface _ _).2 hz⟩

theorem mem_nodalPts (z : X'.S) : z ∈ X'.nodalPts ↔ e.φ z ∈ X.nodalPts := by
  rw [← e.preimage_nodalPts]; rfl

end CombIso

/-! ## 3. The change of the parameters -/

section Transition

variable {I I' : Type} [Finite I] [Finite I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')}
  {e : (NodedSurface.sigma Y').Iso (NodedSurface.sigma Y)} (h : CombIso e B' B)

/-- The interface pairs correspond. -/
def CombIso.iface (z : IfacePair B') : IfacePair B := ⟨(e.φ z.1.1, e.φ z.1.2), (h.isIface _ _).1 z.2⟩

/-- The free punctures correspond. -/
def CombIso.free (z : FreePunct B') : FreePunct B := ⟨e.φ z.1, z.2.imp (h.neg _).1 (h.pos _).1⟩

/-- The ends correspond. -/
def CombIso.pEnd : PEnd B' → PEnd B
  | .inl z => .inl (h.iface z)
  | .inr (.inl z) => .inr (.inl (h.iface z))
  | .inr (.inr z) => .inr (.inr (h.free z))

theorem CombIso.pt_pEnd : ∀ a : PEnd B', (h.pEnd a).pt = e.φ a.pt
  | .inl _ => rfl
  | .inr (.inl _) => rfl
  | .inr (.inr _) => rfl

theorem CombIso.sgn_pEnd : ∀ a : PEnd B', (h.pEnd a).sgn = a.sgn
  | .inl _ => rfl
  | .inr (.inl _) => rfl
  | .inr (.inr z) => by
    by_cases hz : z.1 ∈ B'.pos
    · exact (if_pos ((h.pos _).1 hz)).trans (if_pos hz).symm
    · exact (if_neg fun h1 => hz ((h.pos _).2 h1)).trans (if_neg hz).symm

omit [Finite I] [Finite I'] in
theorem perOf_congr {I I' : Type} [Finite I] [Finite I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
    {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')}
    {x : (NodedSurface.sigma Y).S} {x' : (NodedSurface.sigma Y').S} (h : B'.orbit x' = B.orbit x) :
    perOf B' x' = perOf B x ∧ covOf B' x' = covOf B x := by
  rw [perOf, perOf, covOf, covOf, h]; exact ⟨rfl, rfl⟩

/-- **The change of the parameters**: `c ↦ c + ε T Re z`, `m ↦ m + ε k Im z + θ`, and `ϑ ↦ ϑ - Im z - Im z'` at an interface
pair, where `z = g(0)` belongs to the change of the coordinate at the puncture, and `θ` to that of the base parametrization. -/
def CombIso.par (w : (NodedSurface.sigma Y').S → ℂ) (θ : (NodedSurface.sigma Y').S → ℝ) (m : NPar B) : NPar B' :=
  (fun z => ((m.1 (h.iface z)).1 + perOf B' z.1.1 * (w z.1.1).re, (m.1 (h.iface z)).2.1 - perOf B' z.1.1 * (w z.1.2).re,
      (m.1 (h.iface z)).2.2.1 + covOf B' z.1.1 * (w z.1.1).im + θ z.1.1,
      (m.1 (h.iface z)).2.2.2 - (w z.1.1).im - (w z.1.2).im),
    fun z => ((m.2 (h.free z)).1 + PEnd.sgn (B := B') (.inr (.inr z)) * perOf B' z.1 * (w z.1).re,
      (m.2 (h.free z)).2 + PEnd.sgn (B := B') (.inr (.inr z)) * covOf B' z.1 * (w z.1).im + θ z.1))

theorem CombIso.cst_par {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB' : B'.IsBuilding k δ₀) (w : (NodedSurface.sigma Y').S → ℂ)
    (θ : (NodedSurface.sigma Y').S → ℝ) (m : NPar B) : ∀ a : PEnd B', a.cst (h.par w θ m) =
      (h.pEnd a).cst m + a.sgn * perOf B' a.pt * (w a.pt).re
  | .inl z => by simp only [PEnd.cst, CombIso.par, CombIso.pEnd, PEnd.sgn, PEnd.pt, one_mul]
  | .inr (.inl z) => by
    have h1 : perOf B' z.1.2 = perOf B' z.1.1 := (perOf_congr (hB'.orbit_iface _ _ z.2)).1.symm
    simp only [PEnd.cst, CombIso.par, CombIso.pEnd, PEnd.sgn, PEnd.pt, h1]; ring
  | .inr (.inr z) => rfl

theorem CombIso.phase_par {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB' : B'.IsBuilding k δ₀) (w : (NodedSurface.sigma Y').S → ℂ)
    (θ : (NodedSurface.sigma Y').S → ℝ) (hθ : ∀ z z', B'.IsIface z z' → θ z = θ z') (m : NPar B) :
    ∀ a : PEnd B', a.phase (h.par w θ m) = (h.pEnd a).phase m + a.sgn * covOf B' a.pt * (w a.pt).im + θ a.pt
  | .inl z => by simp only [PEnd.phase, CombIso.par, CombIso.pEnd, PEnd.sgn, PEnd.pt, one_mul]
  | .inr (.inl z) => by
    have h1 : covOf B' z.1.2 = covOf B' z.1.1 := (perOf_congr (hB'.orbit_iface _ _ z.2)).2.symm
    have h2 : covOf B (h.iface z).1.1 = covOf B' z.1.1 := (perOf_congr (h.orbit _)).2.symm
    simp only [PEnd.phase, CombIso.par, CombIso.pEnd, PEnd.sgn, PEnd.pt, h1, h2, ← hθ _ _ z.2]; ring
  | .inr (.inr z) => rfl

theorem CombIso.contDiff_par [Fintype (FreePunct B)] [Fintype (FreePunct B')] (w : (NodedSurface.sigma Y').S → ℂ)
    (θ : (NodedSurface.sigma Y').S → ℝ) : ContDiff ℝ ∞ (h.par w θ) := by
  refine (contDiff_pi.2 fun z => ?_).prodMk (contDiff_pi.2 fun z => ?_)
  · have h1 : ContDiff ℝ ∞ fun m : NPar B => m.1 (h.iface z) := (contDiff_apply _ _ _).comp contDiff_fst
    have h2 := contDiff_snd.comp h1
    have h3 := contDiff_snd.comp h2
    exact ((contDiff_fst.comp h1).add contDiff_const).prodMk (((contDiff_fst.comp h2).sub contDiff_const).prodMk
      ((((contDiff_fst.comp h3).add contDiff_const).add contDiff_const).prodMk
        (((contDiff_snd.comp h3).sub contDiff_const).sub contDiff_const)))
  · have h1 : ContDiff ℝ ∞ fun m : NPar B => m.2 (h.free z) := (contDiff_apply _ _ _).comp contDiff_snd
    exact ((contDiff_fst.comp h1).add contDiff_const).prodMk (((contDiff_snd.comp h1).add contDiff_const).add contDiff_const)

include h in
/-- The weights correspond. -/
theorem CombIso.compat {δ : WeightSequence J} (hB' : B'.IsBuilding 3 (δ.δ 0).δ) (hB : B.IsBuilding 3 (δ.δ 0).δ) :
    EndSystem.Compat e (endSystem δ hB') (endSystem δ hB) where
  Γ := h.mem_punct
  D x y := by
    refine and_congr (e.mem_nodes_iff x y).symm ?_
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, h.mem_punct]
  w m x := congrArg (δ.δ m).δ (h.orbit x)

/-! ## 4. The transition theorem -/

variable {N : ℕ}

include h in
/-- The base parametrizations at corresponding points differ by a rotation, the same at both points of an interface pair. -/
theorem CombIso.exists_rot {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB' : B'.IsBuilding k δ₀) (L' : BaseLoops B' N)
    (L : BaseLoops B N) : ∃ θ : (NodedSurface.sigma Y').S → ℝ, (∀ z ∈ B'.punct, ∀ t : S¹, L.γ (e.φ z) t = L'.γ z (t + (θ z : S¹))) ∧
      ∀ z z', B'.IsIface z z' → θ z = θ z' := by
  classical
  have h1 : ∀ z, ∃ θ : ℝ, z ∈ B'.punct → ∀ t : S¹, L.γ (e.φ z) t = L'.γ z (t + (θ : S¹)) := fun z => by
    by_cases hz : z ∈ B'.punct
    · obtain ⟨P, hP⟩ := hB'.exists_orbit hz
      obtain ⟨γ', hγ', h2⟩ := L'.mem z P hP
      obtain ⟨γ, hγ, h3⟩ := L.mem (e.φ z) P ((h.orbit z).symm.trans hP)
      obtain ⟨θ, rfl⟩ := exists_loopRot hγ' hγ
      obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective θ
      exact ⟨θ, fun _ t => by rw [h3, h2]; rfl⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose θ hθ using h1
  -- the same number at both points of a pair
  refine ⟨fun z => if hz : ∃ z₀, B'.IsIface z₀ z then θ hz.choose else θ z, fun z hz t => ?_, fun z z' hz => ?_⟩
  · dsimp only
    split_ifs with h2
    · have h3 := h2.choose_spec
      rw [← L.iface _ _ ((h.isIface _ _).1 h3), ← L'.iface _ _ h3]
      exact hθ _ (Or.inl (Or.inr ⟨_, h3⟩)) t
    · exact hθ z hz t
  · have h2 : ¬ ∃ z₀, B'.IsIface z₀ z := fun ⟨z₀, h2⟩ => by
      have h3 := nodes_unique (Sym2.eq_swap ▸ h2.1) hz.1
      subst h3
      have := h2.2; have := hz.2; omega
    have h3 : ∃ z₀, B'.IsIface z₀ z' := ⟨z, hz⟩
    have h4 : h3.choose = z := nodes_unique (Sym2.eq_swap ▸ h3.choose_spec.1) (Sym2.eq_swap ▸ hz.1)
    dsimp only
    rw [dif_neg h2, dif_pos h3, h4]

theorem stdVal_change {ε T : ℝ} {k : ℕ} {g g' : S¹ → RN N} {θ : ℝ} (hg : ∀ t : S¹, g t = g' (t + (θ : S¹))) (w w₀ : ℂ) (c m : ℝ)
    (p : ℝ × ℝ) : stdVal ε T k g c m (p.1 + w.re, p.2 + w.im) =
      (ε * T * (w.re - w₀.re), g ((ε * k * (p.2 + w.im) + m : ℝ) : S¹) - g ((ε * k * (p.2 + w₀.im) + m : ℝ) : S¹)) +
        stdVal ε T k g' (c + ε * T * w₀.re) (m + ε * k * w₀.im + θ) p := by
  have h1 : g ((ε * k * (p.2 + w₀.im) + m : ℝ) : S¹) = g' ((ε * k * p.2 + (m + ε * k * w₀.im + θ) : ℝ) : S¹) := by
    rw [hg, ← AddCircle.coe_add]; congr 2; ring
  refine Prod.ext ?_ ?_
  · simp only [stdVal, Prod.fst_add]; ring
  · simp only [stdVal, Prod.snd_add, h1, sub_add_cancel]

include h in
/-- **The transition theorem for the spaces of maps on the unglued domain**. Let `e` be an isomorphism of
the domains which preserves punctures, floors and periodic orbits. For any two systems of coordinates and base parametrizations
composition with `e` is an sc-smooth map: there is `Θ` with `(n, h) ↦ (n', h')`, `q_{n'} + h' = (q_n + h) ∘ e` off the punctures,
whose angles are those of `(n, h)`, transported by `De`. With `e = Id`: the structure does not depend on the choices. With `e` an
automorphism: the group acts by sc-smooth maps. -/
theorem exists_transition {δ : WeightSequence J} (hB' : B'.IsBuilding 3 (δ.δ 0).δ) (hB : B.IsBuilding 3 (δ.δ 0).δ)
    (𝔅' : BuildingDisks B') (𝔅 : BuildingDisks B) (L' : BaseLoops B' N) (L : BaseLoops B N) (hL : L'.emb = L.emb) :
    ∃ Θ : (ZSp δ hB N) 0 → (ZSp δ hB' N) 0, IsScSmooth (E := ZSp δ hB N) (F := ZSp δ hB' N) univ Θ ∧
      (∀ v, ∀ x ∉ B'.punct, mapOf δ 𝔅' L' hB' (Θ v) x = mapOf δ 𝔅 L hB v (e.φ x)) ∧
      ∀ v z z', angleOf δ 𝔅' hB' (Θ v) z z' = {w | (e.D z w.1, e.D z' w.2) ∈ angleOf δ 𝔅 hB v (e.φ z) (e.φ z')} := by
  classical
  let _ := hB.fintypeFree
  let _ := hB'.fintypeFree
  -- the changes of the coordinates and of the loops
  have h0 := fun z : (NodedSurface.sigma Y').S => ((chart_hol (𝔅 := 𝔅) (e.φ z)).comp_iso e).exists_change (chart_hol (𝔅 := 𝔅') z)
  choose g hg hdg s₀ hs₀ using h0
  obtain ⟨θ, hθ, hθ'⟩ := h.exists_rot hB' L' L
  let T : NPar B → NPar B' := h.par (fun z => g z 0) θ
  have hT : ContDiff ℝ ∞ T := h.contDiff_par _ _
  -- the difference of the standard parts
  let f : NPar B → (NodedSurface.sigma Y').S → ℝ × RN N := fun m y =>
    if y ∈ B'.punct then 0 else stdMap 𝔅 L m (e.φ y) - stdMap 𝔅' L' (T m) y
  have hfe : ∀ m, ∀ y ∉ B'.punct, f m y = stdMap 𝔅 L m (e.φ y) - stdMap 𝔅' L' (T m) y := fun m y hy => if_neg hy
  have hf0 : ∀ m, ∀ y ∈ B'.punct, f m y = 0 := fun m y hy => if_pos hy
  have hnode : ∀ y ∉ B'.punct, y ∈ (NodedSurface.sigma Y').nodalPts → ∀ᶠ y' in 𝓝 y, ∀ m, f m y' = 0 := fun y hy hyn => by
    have h1 := stdMap_near_node (𝔅 := 𝔅') (L := L') hB' hy hyn
    have h2 := e.φ.continuous.continuousAt.eventually
      (stdMap_near_node (𝔅 := 𝔅) (L := L) hB (fun hc => hy ((h.mem_punct y).2 hc)) ((h.mem_nodalPts y).1 hyn))
    filter_upwards [h1, h2] with y' h3 h4 m
    by_cases hy' : y' ∈ B'.punct
    · exact hf0 m y' hy'
    · rw [hfe m y' hy', h3, h4, sub_zero]
  obtain ⟨Φ, hΦ, hΦv⟩ := (endSystem δ hB').exists_family_decay (ℝ × RN N) (ℓ := 3) (by norm_num) isOpen_univ (f := f)
    (fun m _ y hy => by
      have hy' : y ∉ B'.punct := fun hc => hy (Or.inl hc)
      have h1 : ContMDiffAt (𝓘(ℝ, NPar B).prod 𝓘(ℝ, E2)) (𝓘(ℝ, NPar B).prod 𝓘(ℝ, E2)) ∞
          (fun q : NPar B × (NodedSurface.sigma Y').S => (q.1, e.φ q.2)) (m, y) :=
        contMDiffAt_fst.prodMk (e.φ.contMDiff.contMDiffAt.comp (m, y) contMDiffAt_snd)
      have h2 : ContMDiffAt (𝓘(ℝ, NPar B).prod 𝓘(ℝ, E2)) (𝓘(ℝ, NPar B').prod 𝓘(ℝ, E2)) ∞
          (fun q : NPar B × (NodedSurface.sigma Y').S => (T q.1, q.2)) (m, y) :=
        (hT.contMDiff.contMDiffAt.comp (m, y) contMDiffAt_fst).prodMk contMDiffAt_snd
      have h3 := ContMDiffAt.comp (m, y) (contMDiffAt_stdMap (𝔅 := 𝔅) (L := L) hB (q := (m, e.φ y))
        fun hc => hy' ((h.mem_punct y).2 hc)) h1
      have h4 := ContMDiffAt.comp (m, y) (contMDiffAt_stdMap (𝔅 := 𝔅') (L := L') hB' (q := (T m, y)) hy') h2
      refine (h3.sub h4).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (hB'.finite_punct.isClosed.isOpen_compl.mem_nhds hy')] with q hq
      exact hfe q.1 q.2 hq)
    (fun m _ y hy => by
      by_cases hy' : y ∈ B'.punct
      · exact hf0 m y hy'
      · exact (hnode y hy' (((mem_pts_iff hB').1 hy).resolve_left hy')).self_of_nhds m)
    (fun x hx => by
      refine ⟨𝔅'.chart x, 𝔅'.isDisk hB' hx, ?_⟩
      by_cases hx' : x ∈ B'.punct
      · obtain ⟨a, rfl⟩ := PEnd.exists_pt hx'
        have hae : (h.pEnd a).pt = e.φ a.pt := h.pt_pEnd a
        have hTk := perOf_congr (h.orbit a.pt)
        have hl : ContDiff ℝ ∞ fun t : ℝ => (L.emb ∘ L.γ (e.φ a.pt)) (t : S¹) := L.contDiff hB ((h.mem_punct _).1 hx')
        have hre : ContDiff ℝ ∞ fun w => (g a.pt w).re := Complex.reCLM.contDiff.comp (hg a.pt)
        have him : ContDiff ℝ ∞ fun w => (g a.pt w).im := Complex.imCLM.contDiff.comp (hg a.pt)
        have hph := (h.pEnd a).contDiff_phase
        refine ⟨fun q : NPar B × ℝ × ℂ => (a.sgn * perOf B' a.pt * ((g a.pt q.2.2).re - (g a.pt 0).re),
          (L.emb ∘ L.γ (e.φ a.pt)) ((a.sgn * covOf B' a.pt * (q.2.1 + (g a.pt q.2.2).im) + (h.pEnd a).phase q.1 : ℝ) : S¹) -
            (L.emb ∘ L.γ (e.φ a.pt)) ((a.sgn * covOf B' a.pt * (q.2.1 + (g a.pt 0).im) + (h.pEnd a).phase q.1 : ℝ) : S¹)),
          ?_, fun m _ t w => ?_, fun m _ t => ?_, s₀ a.pt, fun m _ q hq => ?_⟩
        · have hw : ContDiff ℝ ∞ fun q : NPar B × ℝ × ℂ => q.2.2 := contDiff_snd.comp contDiff_snd
          have ht : ContDiff ℝ ∞ fun q : NPar B × ℝ × ℂ => q.2.1 := contDiff_fst.comp contDiff_snd
          exact ((contDiff_const.mul ((hre.comp hw).sub contDiff_const)).prodMk
            ((hl.comp ((contDiff_const.mul (ht.add (him.comp hw))).add (hph.comp contDiff_fst))).sub
              (hl.comp ((contDiff_const.mul (ht.add contDiff_const)).add (hph.comp contDiff_fst))))).contDiffOn
        · have e1 : ∀ x : ℝ, t + 1 + x = t + x + 1 := fun x => by ring
          simp only [e1, AddCircle.coe_add (1 : ℝ) (_ * _) _, a.isEndSign.coe_add_one]
        · simp only [sub_self, mul_zero, Prod.mk_zero_zero]
        · obtain ⟨h1, h2, h3⟩ := hs₀ a.pt q hq
          have hnp : (NodedSurface.sigma Y').polar (𝔅'.chart a.pt) q ∉ B'.punct := fun hc =>
            (𝔅'.isDisk hB' hx).polar_notMem (by linarith) (Or.inl hc)
          rw [hfe m _ hnp, stdMap_polar hB' _ a (by linarith), h3, e.φ_polar, ← hae,
            stdMap_polar hB m (h.pEnd a) (by simp only; linarith), Real.smoothTransition.one_of_one_le h1,
            Real.smoothTransition.one_of_one_le h2, one_smul, one_smul, h.sgn_pEnd, hae, ← hTk.1, ← hTk.2,
            h.cst_par hB', h.phase_par hB' _ _ hθ',
            stdVal_change (g' := L'.emb ∘ L'.γ a.pt) (θ := θ a.pt) (fun t => by
              rw [comp_apply, comp_apply, hL, hθ _ hx']) (g a.pt (expPolar q)) (g a.pt 0), add_sub_cancel_right]
      · obtain ⟨s, hs⟩ := (chart_hol (𝔅 := 𝔅') x).exists_polar_nhds (hnode x hx' (((mem_pts_iff hB').1 hx).resolve_left hx'))
        exact ⟨fun _ => 0, contDiffOn_const, fun _ _ _ _ => rfl, fun _ _ _ => rfl, s, fun m _ q hq => (hs q hq).2 m⟩)
  obtain ⟨A, hA⟩ := (h.compat hB' hB).exists_compOp (ℝ × RN N) (ℓ := 3) (by norm_num)
  have hu := isScDomain_univ (ZSp δ hB N)
  have h1 : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (NPar B)) univ ZSp.par :=
    (ScBanach.prodFstOp (ScBanach.const (NPar B)) ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num))).isScSmooth hu
  have h2 : IsScSmooth (E := ZSp δ hB N) (F := (endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) univ ZSp.rest :=
    (ScBanach.prodSndOp (ScBanach.const (NPar B)) ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num))).isScSmooth hu
  have h3 : IsScSmooth (E := ScBanach.const (NPar B)) (F := ScBanach.const (NPar B')) univ T :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) hT.contDiffOn
  refine ⟨fun v => ZSp.mk (T (ZSp.par v)) (A 0 (ZSp.rest v) + Φ (ZSp.par v)), IsScSmooth.scPair hu (IsScSmooth.comp hu (isScDomain_univ _) h3 h1 (mapsTo_univ _ _))
    ((IsScSmooth.comp hu (isScDomain_univ _) (A.isScSmooth (isScDomain_univ _)) h2 (mapsTo_univ _ _)).add hu
      (IsScSmooth.comp hu (isScDomain_univ _) hΦ h1 (mapsTo_univ _ _))), fun v x hx => ?_, fun v z z' => ?_⟩
  · rw [mapOf_eq, mapOf_eq, ZSp.par_mk, ZSp.rest_mk, map_add, hA, hΦv _ (mem_univ _), hfe _ x hx, add_assoc, sub_add_cancel]
  · ext w
    have hd : ∀ z v, (NodedSurface.sigma Y).dφ (𝔅.chart (e.φ z)) (e.φ z) (e.D z v) =
        Complex.exp (-2 * Real.pi * g z 0) * (NodedSurface.sigma Y').dφ (𝔅'.chart z) z v := fun z v => by
      rw [← hdg z v, e.dφ_chart (chart_hol _)]
    have key : ∀ ϑ : ℝ, (∃ r : ℝ, 0 < r ∧ (NodedSurface.sigma Y').dφ (𝔅'.chart z) z w.1 * (NodedSurface.sigma Y').dφ (𝔅'.chart z') z' w.2 =
        r * Complex.exp (-2 * Real.pi * (ϑ - (g z 0).im - (g z' 0).im : ℝ) * Complex.I)) ↔
        ∃ r : ℝ, 0 < r ∧ (NodedSurface.sigma Y).dφ (𝔅.chart (e.φ z)) (e.φ z) (e.D z w.1) *
          (NodedSurface.sigma Y).dφ (𝔅.chart (e.φ z')) (e.φ z') (e.D z' w.2) = r * Complex.exp (-2 * Real.pi * ϑ * Complex.I) := fun ϑ => by
      rw [ray_shift (g z 0 + g z' 0) (ϑ := ϑ) (by rw [Complex.add_im]; ring), hd, hd, mul_add, Complex.exp_add]
      refine exists_congr fun r => and_congr_right fun _ => ?_
      rw [mul_mul_mul_comm]
    refine (mem_angleOf _).trans ((Iff.trans ?_ (mem_angleOf _).symm))
    constructor
    · rintro ⟨hz, hr⟩
      exact ⟨(h.isIface z z').1 hz, (key _).1 hr⟩
    · rintro ⟨hz, hr⟩
      exact ⟨(h.isIface z z').2 hz, (key _).2 hr⟩

end Transition

end SFT
