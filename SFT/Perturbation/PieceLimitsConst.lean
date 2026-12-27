import SFT.Building.DropCylinderInterface
import SFT.Building.DropCylinderChain
import SFT.Building.PiecesNearWalk

/-!
# The two asymptotic constants on a trivial cylinder agree in the limit

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 8.4.

Let `v₀` be the map of a building `B` in the space of maps, and let `(z, z')`, `(p, p')` be interface pairs such that `z'` and `p` are the punctures of one trivial cylinder of `B` which is an orbit cylinder. A map `v` near `v₀`
has at `z'` and at `p` the constants `c'`, `c` and the phases `m'`, `m`. If this cylinder is removed from a glued surface, the constants enter by
`e(v) = c' - c + T log |Λ| / 2π` and `f(v) = m' - m + k arg Λ / 2π`, `Λ` the factor of the two discs (`chain_gluingConst`).

* `IsCenter.cst_eq`: at `v₀` the constants and the phases are those of the building.
* **`cylGap_center`**: `e(v₀) = 0`, and `f(v₀)` is an integer.
* **`tendsto_cylGap`**: `e(v_i) → 0` and `f(v_i) → f(v₀) ∈ ℤ` if the parameters of `v_i` converge to those of `v₀`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev SFT.Filler SFT.Orbit

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open NodedSurface BuildingDisks EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ}

/-! ## 1. Rotations of an embedded loop -/

theorem loopRot_loopRot (γ : EmbeddedLoop E Q) (θ θ' : S¹) : loopRot (loopRot γ θ) θ' = loopRot γ (θ' + θ) :=
  Subtype.ext (funext fun t => by simp only [loopRot_apply, add_assoc])

theorem loopRot_injective (γ : EmbeddedLoop E Q) : Injective (loopRot γ) := fun θ θ' h => by
  have h1 := congrFun (congrArg Subtype.val h) 0
  simp only [loopRot_apply, zero_add] at h1
  exact γ.2.inj h1

/-! ## 2. An orbit cylinder in the coordinates of two discs -/

section OrbitCyl

variable {X : NodedSurface} {D : BuildingData H X} {z z' : X.S} {φ φ' ψ ψ' : OpenPartialHomeomorph X.S ℂ}

/-- **The constants and the parametrizations at the two ends of an orbit cylinder**, for all discs `ψ`, `ψ'` at the positive and the negative puncture: `c₂ - c₁ + T log |Λ| / 2π = 0`, and the rotation from `γ₁` to `γ₂` is `-k arg Λ / 2π`. -/
theorem BuildingData.IsOrbitCyl.const_phase (h : D.IsOrbitCyl z z') (hc : X.IsCylCoord z z' φ φ') (hψ : X.IsHolChart ψ z) (hψ' : X.IsHolChart ψ' z') {k k' : ℕ} (hk : 3 ≤ k) (hk' : 3 ≤ k') {δ δ' : ℝ}
    {P : orbits H} (hP : D.orbit z = some P) {c₁ c₂ m₁ m₂ : ℝ} {γ : EmbeddedLoop E Q}
    (hγ : γ ∈ P.1.reps) (h₁ : X.EndRep k δ 1 P.1 D.a D.u ψ c₁ (loopRot γ (m₁ : S¹))) (h₂ : X.EndRep k' δ' (-1) P.1 D.a D.u ψ' c₂ (loopRot γ (m₂ : S¹))) :
    c₂ - c₁ + P.1.T * Real.log ‖NodedSurface.cylFactor φ φ' ψ ψ'‖ / (2 * Real.pi) = 0 ∧
      ∃ m : ℤ, m₂ - m₁ + P.1.k * (Complex.arg (NodedSurface.cylFactor φ φ' ψ ψ') / (2 * Real.pi)) = m := by
  refine ⟨(h.const_eq hc hψ hψ' hk hk' (loopRot_mem hγ _) (loopRot_mem hγ _) h₁ h₂).2, ?_⟩
  obtain ⟨φ₀, φ₀', hc₀, P₀, hP₀, γ₀, hγ₀, c, h1⟩ := h
  obtain rfl : P = P₀ := Option.some_injective _ (hP.symm.trans hP₀)
  have h0 : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℝ × ℝ → V}, (∀ p, F p = 0) → P1WiEnd 3 1 F := fun {V _ _ F} hF =>
    P1WiEnd.congr (EndClass.const zero_le_one (0 : V)) (s₁ := 0) fun p _ => by rw [hF, sub_zero]
  have r1 : X.EndRep 3 1 1 P.1 D.a D.u φ₀ c γ₀ := ⟨h0 fun p => by rw [(h1 p).1]; ring, fun f _ => h0 fun p => by rw [(h1 p).2, one_mul, sub_self]⟩
  have r2 : X.EndRep 3 1 (-1) P.1 D.a D.u φ₀' c γ₀ := ⟨h0 fun p => by rw [hc₀.polar_neg, (h1 _).1, Prod.fst_neg]; ring, fun f _ => h0 fun p => by
    rw [hc₀.polar_neg, (h1 _).2, Prod.snd_neg, show (P.1.k : ℝ) * -p.2 = -1 * P.1.k * p.2 by ring, sub_self]⟩
  have hp : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨x, hx, s1⟩ := r1.change (Or.inl rfl) (by norm_num) zero_le_one hp hc₀.pos hψ
  obtain ⟨y, hy, s2⟩ := r2.change (Or.inr rfl) (by norm_num) zero_le_one hp hc₀.neg hψ'
  obtain ⟨-, -, -, e1⟩ := h₁.unique hk le_rfl (Or.inl rfl) (Or.inl rfl) (loopRot_mem hγ _) (loopRot_mem hγ₀ _) s1
  obtain ⟨-, -, -, e2⟩ := h₂.unique hk' le_rfl (Or.inr rfl) (Or.inr rfl) (loopRot_mem hγ _) (loopRot_mem hγ₀ _) s2
  obtain ⟨θ, rfl⟩ := exists_loopRot hγ hγ₀
  rw [loopRot_loopRot] at e1 e2
  have e1 := loopRot_injective γ e1
  have e2 := loopRot_injective γ e2
  have h3 : NodedSurface.cylFactor φ φ' ψ ψ' = Complex.exp (2 * Real.pi * (x + y)) := by
    rw [hc.cylFactor_eq hc₀ hψ hψ', NodedSurface.cylFactor, hx, hy, ← Complex.exp_add, ← Complex.exp_neg]
    congr 1; ring
  have h4 : ∃ j : ℤ, Complex.arg (NodedSurface.cylFactor φ φ' ψ ψ') / (2 * Real.pi) = (x + y).im + j := by
    have h5 : NodedSurface.cylFactor φ φ' ψ ψ' ≠ 0 := by rw [h3]; exact Complex.exp_ne_zero _
    have h6 : Complex.exp (Complex.log (NodedSurface.cylFactor φ φ' ψ ψ')) = Complex.exp (2 * Real.pi * (x + y)) := by rw [Complex.exp_log h5, h3]
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 h6
    refine ⟨j, ?_⟩
    have h7 := congrArg Complex.im hj
    rw [Complex.log_im] at h7
    have h8 : (2 * (Real.pi : ℂ) * (x + y) + j * (2 * Real.pi * Complex.I)).im = 2 * Real.pi * (x + y).im + j * (2 * Real.pi) := by
      simp [Complex.add_im, Complex.mul_im]
    rw [h7, h8]
    have := Real.pi_pos
    field_simp
  obtain ⟨j, hj⟩ := h4
  have h9 : ((m₂ - m₁ + P.1.k * (x + y).im : ℝ) : S¹) = 0 := by
    have : ((m₂ - m₁ : ℝ) : S¹) = ((-1 * P.1.k * y.im - 1 * P.1.k * x.im : ℝ) : S¹) := by
      rw [AddCircle.coe_sub, AddCircle.coe_sub, e1, e2]; abel
    rw [AddCircle.coe_add, this, ← AddCircle.coe_add, Complex.add_im, show -1 * (P.1.k : ℝ) * y.im - 1 * P.1.k * x.im + P.1.k * (x.im + y.im) = 0 by ring, AddCircle.coe_zero]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h9
  refine ⟨m + P.1.k * j, ?_⟩
  rw [hj]
  rw [zsmul_eq_mul, mul_one] at hm
  push_cast
  rw [hm]; ring

end OrbitCyl

/-! ## 3. The constants of the map at the centre -/

/-- The map at a puncture is of the form of `EndRep`, for the constant and the phase of `v₀`. -/
theorem IsCenter.cst_eq {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} (h : IsCenter 𝔅 L v₀) (d : Bool) (z : IfacePair B) {P : orbits H} (hP : B.orbit z.1.1 = some P) {γ : EmbeddedLoop E Q}
    (hγ : γ ∈ P.1.reps) (hL : L.γ z.1.1 = γ.1) :
    (NodedSurface.sigma Y).EndRep 3 ((δ.δ 0).δ (some P)) (sgn d) P.1 B.a B.u (𝔅.chart (src d z)) (cst v₀ d z).1 (loopRot γ ((cst v₀ d z).2 : S¹)) := by
  have hδ : ∀ o, 0 ≤ (δ.δ 0).δ o := fun o => ((δ.δ 0).pos o).le
  have hP' : B.orbit (src d z) = some P := (orbit_src hB d z).trans hP
  have hpt : src d z ∈ (endSystem δ hB).pts := src_mem_pts d z
  -- the form at the puncture
  obtain ⟨c, θ, h1⟩ : ∃ (c : ℝ) (θ : S¹), (NodedSurface.sigma Y).EndRep 3 ((δ.δ 0).δ (some P)) (sgn d) P.1 B.a B.u (𝔅.chart (src d z)) c (loopRot γ θ) := by
    have h2 := hB.end_read (by norm_num) hδ (δ.δ 0).lt hP' (chart_hol (𝔅 := 𝔅) (src d z)) hγ
    cases d
    · rw [sgn_false]; exact h2.2 (Or.inr ⟨_, z.2⟩)
    · rw [sgn_true]; exact h2.1 (Or.inr ⟨_, z.2⟩)
  have h3 : ∀ s t : ℝ, 0 ≤ s → (B.a ((NodedSurface.sigma Y).polar (𝔅.chart (src d z)) (s, t)), L.emb (B.u ((NodedSurface.sigma Y).polar (𝔅.chart (src d z)) (s, t)))) =
      stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (sgn d * P.1.T) (sgnK d P.1.k) (cst v₀ d z).1 (cst v₀ d z).2 (s, t) + rem 𝔅 L v₀ d z (s, t) := fun s t hs => by
    rw [← mapOf_src 𝔅 L v₀ d z hP hs]
    exact (h.1 _ fun hp => (𝔅.isDisk hB hpt).polar_notMem (p := (s, t)) hs (Or.inl hp)).symm
  have h4 : ∀ t : ℝ, Tendsto (fun s : ℝ => rem 𝔅 L v₀ d z (s, t)) atTop (𝓝 0) := fun t => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨S, -, h5⟩ := tail_rem 𝔅 L v₀ d z (half_pos hε)
    exact ⟨S, fun s hs => by rw [dist_zero_right]; exact (h5 (s, t) hs).trans_lt (half_lt_self hε)⟩
  have e1 : c = (cst v₀ d z).1 := by
    refine tendsto_nhds_unique (h1.tendsto_a le_rfl 0) ?_
    have h5 := ((continuous_fst.tendsto _).comp (h4 0)).const_add (cst v₀ d z).1
    rw [Prod.fst_zero, add_zero] at h5
    refine h5.congr' ((eventually_ge_atTop 0).mono fun s hs => ?_)
    have h6 := congrArg Prod.fst (h3 s 0 hs)
    simp only [stdEnd, Prod.fst_add] at h6
    change _ = B.a _ - _
    rw [h6]; simp only [comp_apply]; ring
  have e2 : θ = ((cst v₀ d z).2 : S¹) := by
    have h5 := (L.smooth.continuous.tendsto _).comp (h1.tendsto_u le_rfl 0)
    have h6 : Tendsto (fun s : ℝ => L.emb (B.u ((NodedSurface.sigma Y).polar (𝔅.chart (src d z)) (s, 0)))) atTop (𝓝 (L.emb (γ.1 ((cst v₀ d z).2 : S¹)))) := by
      have h7 := ((continuous_snd.tendsto _).comp (h4 0)).const_add (L.emb (γ.1 ((cst v₀ d z).2 : S¹)))
      rw [Prod.snd_zero, add_zero] at h7
      refine h7.congr' ((eventually_ge_atTop 0).mono fun s hs => ?_)
      have h8 := congrArg Prod.snd (h3 s 0 hs)
      simp only [stdEnd, Prod.snd_add] at h8
      change _ = L.emb (B.u _)
      rw [h8]; simp only [comp_apply, loopR, mul_zero, zero_add, hL]
    have h9 := L.embedding.injective (tendsto_nhds_unique h5 h6)
    rw [mul_zero, loopRot_apply, AddCircle.coe_zero, zero_add] at h9
    exact γ.2.inj h9
  rw [← e1, ← e2]; exact h1

/-! ## 4. The difference of the constants on a trivial cylinder -/

/-- **The difference of the constants on a trivial cylinder** with the punctures `z.1.2`, `z₁.1.1`: the differences `(c' - c + T log |Λ| / 2π, m' - m + k arg Λ / 2π)` of the constants and of the phases of `n` in the coordinates `w`, `1/w` of the cylinder. -/
def cylGap (𝔅 : BuildingDisks B) (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (z z₁ : IfacePair B) (n : NPar B) : ℝ × ℝ :=
  ((n.1 z).2.1 - (n.1 z₁).1 + perOf B z.1.1 * Real.log ‖NodedSurface.cylFactor φ φ' (𝔅.chart z₁.1.1) (𝔅.chart z.1.2)‖ / (2 * Real.pi),
    (n.1 z).2.2.1 + covOf B z.1.1 * (n.1 z).2.2.2 - (n.1 z₁).2.2.1 + covOf B z.1.1 * (Complex.arg (NodedSurface.cylFactor φ φ' (𝔅.chart z₁.1.1) (𝔅.chart z.1.2)) / (2 * Real.pi)))

theorem continuous_cylGap (𝔅 : BuildingDisks B) (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (z z₁ : IfacePair B) : Continuous (cylGap 𝔅 φ φ' z z₁) := by
  unfold cylGap; fun_prop

/-- **At the centre** the two constants on an orbit cylinder agree, and the phases agree up to an integer. -/
theorem cylGap_center {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} (h : IsCenter 𝔅 L v₀) (hL : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z')
    {φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ} {z z₁ : IfacePair B} (ho : B.IsOrbitCyl z₁.1.1 z.1.2) (hO : B.orbit z₁.1.1 = B.orbit z.1.2) (hc : (NodedSurface.sigma Y).IsCylCoord z₁.1.1 z.1.2 φ φ') :
    (cylGap 𝔅 φ φ' z z₁ (ZSp.par v₀)).1 = 0 ∧ ∃ m : ℤ, (cylGap 𝔅 φ φ' z z₁ (ZSp.par v₀)).2 = m := by
  obtain ⟨P, γ, hP, hγ, h1, h2, h3⟩ := L.exists_rep (z := z.1.1) fun h => (hB.orbit_none _).1 h (Or.inl (Or.inr ⟨_, z.2⟩))
  have hP₁ : B.orbit z₁.1.1 = some P := hO.trans ((hB.orbit_iface _ _ z.2).symm.trans hP)
  have hγ₁ : L.γ z₁.1.1 = γ.1 := (hL _ _ (hP₁.trans hP.symm) (by rw [hP₁]; rfl)).trans h1
  have r1 := h.cst_eq true z₁ hP₁ hγ hγ₁
  have r2 := h.cst_eq false z hP hγ h1
  rw [sgn_true] at r1
  rw [sgn_false] at r2
  obtain ⟨a1, m, a2⟩ := ho.const_phase hc (chart_hol (𝔅 := 𝔅) z₁.1.1) (chart_hol (𝔅 := 𝔅) z.1.2) le_rfl le_rfl hP₁ hγ r1 r2
  refine ⟨?_, m, ?_⟩
  · unfold cylGap; rw [perOf_of hP]; exact a1
  · unfold cylGap; rw [covOf_of hP, ← a2]; simp only [cst, cond, covOf_of hP]

/-- **The differences converge to `0`**, the second one up to an integer, if the maps converge to the map of the building. So for a chain of orbit cylinders which is removed, the sum of the numbers `e_j` in `chain_gluingConst` converges to `0`. -/
theorem tendsto_cylGap {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} (h : IsCenter 𝔅 L v₀) (hL : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z')
    {φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ} {z z₁ : IfacePair B} (ho : B.IsOrbitCyl z₁.1.1 z.1.2) (hO : B.orbit z₁.1.1 = B.orbit z.1.2) (hc : (NodedSurface.sigma Y).IsCylCoord z₁.1.1 z.1.2 φ φ')
    {ι : Type*} {l : Filter ι} {n : ι → NPar B} (hn : Tendsto n l (𝓝 (ZSp.par v₀))) :
    ∃ m : ℤ, Tendsto (fun i => cylGap 𝔅 φ φ' z z₁ (n i)) l (𝓝 (0, (m : ℝ))) := by
  obtain ⟨h1, m, h2⟩ := cylGap_center h hL ho hO hc
  refine ⟨m, ?_⟩
  have h3 := ((continuous_cylGap 𝔅 φ φ' z z₁).tendsto (ZSp.par v₀)).comp hn
  rwa [show cylGap 𝔅 φ φ' z z₁ (ZSp.par v₀) = (0, (m : ℝ)) from Prod.ext h1 h2] at h3

/-- **The differences converge along sequences of parameters `q_i → p`** of a chart at `p`. -/
theorem ChartData.tendsto_cylGap (X : ChartData δ) {φ φ' : OpenPartialHomeomorph (NodedSurface.sigma X.Y).S ℂ} {z z₁ : IfacePair X.B} (ho : X.B.IsOrbitCyl z₁.1.1 z.1.2) (hO : X.B.orbit z₁.1.1 = X.B.orbit z.1.2)
    (hc : (NodedSurface.sigma X.Y).IsCylCoord z₁.1.1 z.1.2 φ φ') {ι : Type*} {l : Filter ι} {q : ι → X.Sp 0} (hq : Tendsto q l (𝓝 X.center)) :
    ∃ m : ℤ, Tendsto (fun i => cylGap X.𝓕.𝔅 φ φ' z z₁ (ZSp.par (q i).1.2.2)) l (𝓝 (0, (m : ℝ))) :=
  SFT.tendsto_cylGap X.h₀ X.hL ho hO hc
    ((((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)) : Continuous fun q : X.Sp 0 => ZSp.par q.1.2.2)).tendsto X.center).comp hq)

end SFT
