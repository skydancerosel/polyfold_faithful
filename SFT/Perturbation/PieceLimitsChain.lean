import SFT.Perturbation.PieceLimitsConst
import SFT.Perturbation.PieceLimitsDropPar

/-!
# The parameters of a chain of trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4, 8 and Section 17; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7.

A chain from the positive puncture `z` to the negative puncture `q` of a building consists of interface pairs and of trivial cylinders on floors which are removed. If these cylinders are orbit cylinders, then the necks of the chain together with the cylinders are one neck, with

* the parameter `φ(r') = ∑ φ(r_m)`, the sum over the interfaces between the floors of `z` and `q`; it is the same for all chains between these floors;
* the constants `c₋` at `z` and `c₊ + D` at `q`, where `D` is a continuous function of the constants of the building which is `0` at the centre;
* an angle `θ`, a continuous function of the phases, which at the centre is the composed angle of the chain.

* `compAngle_raySet`, `raySet_chart`: composed angles in charts.
* **`Chain.exists_par`**: the statement above.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure
open Polyfold Polyfold.CylinderSobolev SFT.Orbit
open GWMemoir.Neck

noncomputable section

namespace SFT

open NodedSurface BuildingDisks BuildingData

/-! ## 1. Composed angles in charts -/

namespace NodedSurface

variable {X : NodedSurface} {x y z z' : X.S} {φ φ' χ ψ : OpenPartialHomeomorph X.S ℂ}

/-- The composition of two angles at a sphere with two punctures, in charts. -/
theorem compAngle_raySet (hc : X.IsCylCoord z z' φ φ') {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    compAngle (X.raySet χ φ' x z' a) (X.cylAngle z' z) (X.raySet φ ψ z y b) = X.raySet χ ψ x y (a * b) := by
  rw [hc.cylAngle_eq]
  ext ⟨v, v'⟩
  constructor
  · rintro ⟨w, u, ⟨r₁, h1, e1⟩, ⟨r₂, h2, e2⟩, ⟨r₃, h3, e3⟩⟩
    refine ⟨r₁ * r₃ / r₂, by positivity, ?_⟩
    have hr : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2.ne'
    simp only at e1 e2 e3 ⊢
    push_cast
    rw [mul_one] at e2
    field_simp
    calc _ = (X.dφ χ x v * X.dφ φ' z' w) * (X.dφ φ z u * X.dφ ψ y v') := by rw [← e2]; ring
      _ = _ := by rw [e1, e3]; ring
  · rintro ⟨r, hr, e⟩
    simp only at e
    have hv : X.dφ χ x v ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at e
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (mul_ne_zero ha hb) e.symm
    obtain ⟨w, hw⟩ := hc.neg.dφ_surjective (a / X.dφ χ x v)
    obtain ⟨u, hu⟩ := hc.pos.dφ_surjective (X.dφ χ x v / a)
    refine ⟨w, u, ⟨1, one_pos, ?_⟩, ⟨1, one_pos, ?_⟩, ⟨r, hr, ?_⟩⟩
    · simp only [hw]; field_simp; simp
    · simp only [hw, hu]; field_simp; simp
    · simp only [hu]
      rw [div_mul_eq_mul_div, e]; field_simp

/-- A set of rays depends on the direction of the number only. -/
theorem raySet_smul {t : ℝ} (ht : 0 < t) (c : ℂ) : X.raySet φ χ x y (t * c) = X.raySet φ χ x y c := by
  ext v
  constructor
  · rintro ⟨r, hr, h⟩; exact ⟨r * t, mul_pos hr ht, by rw [h]; push_cast; ring⟩
  · rintro ⟨r, hr, h⟩
    have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    exact ⟨r / t, div_pos hr ht, by rw [h]; push_cast; field_simp⟩

/-- **The derivative of a disc which is a multiple of a coordinate of the cylinder.** -/
theorem dφ_of_disc (hφ : X.IsHolChart φ x) (hψ : X.IsHolChart ψ x) (ht : φ.target = univ) {d : ℂ} (hd : d ≠ 0) (h : ∀ w : ℂ, ‖w‖ < 1 → ψ.symm w = φ.symm (w / d)) (v : E2) : X.dφ ψ x v = d * X.dφ φ x v := by
  have h1 : (fun w => φ (ψ.symm w)) =ᶠ[𝓝 (0 : ℂ)] fun w => w / d := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw
    rw [h w (mem_ball_zero_iff.1 hw), φ.right_inv (ht ▸ mem_univ _)]
  have h2 : deriv (fun w => φ (ψ.symm w)) 0 = d⁻¹ := by
    rw [h1.deriv_eq]; simp [div_eq_mul_inv]
  rw [hφ.dφ_change hψ, h2, mul_inv_cancel_left₀ hd]

end NodedSurface

/-! ## 2. The sum over the interfaces -/

/-- The sum of `φ(r_m)` over the interfaces between the floors `i` and `j`. -/
def profSum {n : ℕ} (r : Fin n → ℝ) (i j : ℕ) : ℝ := ∑ m ∈ Finset.univ.filter (fun m : Fin n => i ≤ m ∧ (m : ℕ) < j), expProfile (r m)

theorem profSum_succ {n : ℕ} (r : Fin n → ℝ) {i : ℕ} (m : Fin n) (hi : i ≤ m) : profSum r i (m + 1) = profSum r i m + expProfile (r m) := by
  have e : Finset.univ.filter (fun l : Fin n => i ≤ l ∧ (l : ℕ) < m + 1) = insert m (Finset.univ.filter fun l : Fin n => i ≤ l ∧ (l : ℕ) < m) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [profSum, e, Finset.sum_insert (by simp), add_comm]; rfl

theorem profSum_self {n : ℕ} (r : Fin n → ℝ) (i : ℕ) : profSum r i i = 0 := by
  rw [profSum, Finset.filter_false_of_mem (fun m _ => by omega), Finset.sum_empty]

/-- The heights of the glued floors differ by these sums. -/
theorem gluedShift_sub {n : ℕ} (r : Fin n → ℝ) (i : Fin (n + 1)) : ∀ (j : Fin (n + 1)), i ≤ j → (∀ m : Fin n, (i : ℕ) ≤ m → (m : ℕ) < j → r m ≠ 0) → gluedShift r j - gluedShift r i = profSum r i j := by
  intro j
  induction j using Fin.induction with
  | zero => intro h _; obtain rfl : i = 0 := le_antisymm h (Fin.zero_le _); rw [sub_self, profSum_self]
  | succ m ih =>
    intro h h0
    rcases h.eq_or_lt with rfl | h1
    · rw [sub_self, profSum_self]
    have h2 : (i : ℕ) ≤ m := by have : (i : ℕ) < (m.succ : ℕ) := h1; rw [Fin.val_succ] at this; omega
    have h3 := ih (show i ≤ m.castSucc from h2) fun l hl hl' => h0 l hl (by rw [Fin.val_succ]; have : (l : ℕ) < m := hl'; omega)
    have h4 := (gluedShift_succ (r := r) m).2 (h0 m h2 (by rw [Fin.val_succ]; omega))
    rw [Fin.val_castSucc] at h3
    rw [h4, Fin.val_succ, profSum_succ r m h2, ← h3]; ring

/-! ## 3. The parameters of a chain -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ}
  {W : Set (NodedSurface.sigma Y).S} {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} {Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ}

/-- **The trivial cylinders on the removed floors are orbit cylinders**, and the discs at their ends are multiples of the coordinates `e^{∓2π(s + it)}`, with the product `Λ(q, p)` of the factors. -/
def OrbitCylDiscs (B : BuildingData H (NodedSurface.sigma Y)) (W : Set (NodedSurface.sigma Y).S) (𝔅 : BuildingDisks B) (Λ : (NodedSurface.sigma Y).S → (NodedSurface.sigma Y).S → ℂ) : Prop :=
  ∀ q p, q ∈ W → B.IsDropped W (B.floor q) → B.IsCylPair q p → B.IsOrbitCyl p q ∧ ∃ (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ) (d₁ d₂ : ℂ), (NodedSurface.sigma Y).IsCylCoord q p φ φ' ∧ d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ d₁ * d₂ = Λ q p ∧
    (∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart q).symm w = φ.symm (w / d₁)) ∧ ∀ w : ℂ, ‖w‖ < 1 → (𝔅.chart p).symm w = φ'.symm (w / d₂)

theorem _root_.SFT.BuildingData.Chain.exists_last {z q : (NodedSurface.sigma Y).S} {R : Set (E2 × E2)} (h : Chain B W z q R) : ∃ z', B.IsIface z' q := by
  cases h with
  | base _ _ h _ => exact ⟨_, h⟩
  | step _ _ _ h _ => exact ⟨_, h⟩

theorem _root_.SFT.BuildingData.Chain.exists_first {z q : (NodedSurface.sigma Y).S} {R : Set (E2 × E2)} (h : Chain B W z q R) : ∃ z', B.IsIface z z' := by
  induction h with
  | base _ _ h _ => exact ⟨_, h⟩
  | step _ _ _ _ _ ih => exact ih

lemma exp_theta (t : ℝ) : expPolar (0, t) = Complex.exp (-2 * Real.pi * t * Complex.I) := by
  rw [expPolar]; congr 1; push_cast; ring

theorem gluePar_iface_eq {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB) (z : IfacePair B) (h0 : x.1 (ifaceIdx hB z) ≠ 0) :
    (gluePar x).at' z.1.1 = expPolar ((expProfile (x.1 (ifaceIdx hB z)) + (((ZSp.par x.2.2).1 z).2.1 - ((ZSp.par x.2.2).1 z).1)) / perOf B z.1.1, ((ZSp.par x.2.2).1 z).2.2.2) := by
  have hT := perOf_pos (B := B) z.1.1
  have h1 := lengthDomain_of_mem hx z
  rw [gluePar_at_nodes hx z.2.1, glPar_iface]
  exact gluingConst_orbitGluing hT ((hx.2 _).lt_of_ne (Ne.symm h0)) (lengthDomain_subset_rhoDomain hT h1) _

/-- **The parameters of a chain.** For a chain from `z` to `q` through orbit cylinders there are continuous functions `D`, `θ` of the constants and phases such that `D = 0` at the centre, the composed angle of the chain is given by `θ` at the centre, `D = 0` and `θ` is the angle of the pair if the chain is an interface pair, and for all parameters with `r ≠ 0` at
the interfaces between the floors of `z` and `q` the constant of the chain is `e^{-2π(R + iθ)}`, `T R = ∑ φ(r_m) + (c_q + D) - c_z`. -/
theorem _root_.SFT.BuildingData.Chain.exists_par (h₀ : IsCenter 𝔅 L v₀) (hL : ∀ z z', B.orbit z = B.orbit z' → (B.orbit z).isSome → L.γ z = L.γ z') (hO : OrbitCylDiscs B W 𝔅 Λ)
    {z q : (NodedSurface.sigma Y).S} {R : Set (E2 × E2)} (h : Chain B W z q R) :
    ∃ D θ : NPar B → ℝ, Continuous D ∧ Continuous θ ∧ D (ZSp.par v₀) = 0 ∧ R = (NodedSurface.sigma Y).raySet (𝔅.chart z) (𝔅.chart q) z q (expPolar (0, θ (ZSp.par v₀))) ∧
      (∀ hi : B.IsIface z q, D = 0 ∧ ∀ m, θ m = (m.1 ⟨(z, q), hi⟩).2.2.2) ∧
      ∀ e₁ e₂ : PEnd B, e₁.pt = z → e₂.pt = q → ∀ x ∈ glueDom (N := N) hB, (∀ m : Fin B.top, B.floor z ≤ m → (m : ℕ) < B.floor q → x.1 m ≠ 0) →
        ChainConst B W (gluePar x) Λ z q (expPolar ((profSum x.1 (B.floor z) (B.floor q) + (e₂.cst (ZSp.par x.2.2) + D (ZSp.par x.2.2) - e₁.cst (ZSp.par x.2.2))) / perOf B z, θ (ZSp.par x.2.2))) := by
  let _ := hB.fintypeFree
  let _ := Fintype.ofFinite I
  have single : ∀ {z q : (NodedSurface.sigma Y).S} (h : B.IsIface z q), B.angle z q = (NodedSurface.sigma Y).raySet (𝔅.chart z) (𝔅.chart q) z q (expPolar (0, ((ZSp.par v₀).1 ⟨(z, q), h⟩).2.2.2)) := fun {z q} h => by
    rw [← h₀.2 z q, exp_theta]
    ext w
    rw [mem_angleOf]
    exact ⟨fun ⟨_, r, hr, e⟩ => ⟨r, hr, e⟩, fun ⟨r, hr, e⟩ => ⟨h, r, hr, e⟩⟩
  have hsum : ∀ (x : (GSp δ hB N) 0) (z q : (NodedSurface.sigma Y).S) (h : B.IsIface z q) (i : ℕ), i ≤ B.floor z → profSum x.1 i (B.floor q) = profSum x.1 i (B.floor z) + expProfile (x.1 (ifaceIdx hB ⟨(z, q), h⟩)) := fun x z q h i hi => by
    rw [h.2]; exact profSum_succ x.1 (ifaceIdx hB ⟨(z, q), h⟩) hi
  induction h with
  | @base q hz hk h hq =>
    refine ⟨fun _ => 0, fun m => (m.1 ⟨(z, q), h⟩).2.2.2, continuous_const, by fun_prop, rfl, single h, fun _ => ⟨rfl, fun _ => rfl⟩, fun e₁ e₂ h1 h2 x hx h0 => ?_⟩
    obtain rfl : e₁ = .inl ⟨(z, q), h⟩ := PEnd.pt_injective hB h1
    obtain rfl : e₂ = .inr (.inl ⟨(z, q), h⟩) := PEnd.pt_injective hB h2
    have h3 := gluePar_iface_eq hx ⟨(z, q), h⟩ (h0 _ le_rfl (by rw [h.2]; exact Nat.lt_succ_self _))
    have h4 := ChainConst.base (a := gluePar x) (Λ := Λ) hz hk h hq
    rw [h3] at h4
    rw [hsum x z q h _ le_rfl, profSum_self, zero_add, add_zero]
    exact h4
  | @step q p q' R hc hk hp h hq ih =>
    obtain ⟨D, θ, c1, c2, h1, h2, -, h3⟩ := ih
    obtain ⟨z', hz'⟩ := hc.exists_last
    obtain ⟨z₁, hz₁⟩ := hc.exists_first
    obtain ⟨ho, φ, φ', d₁, d₂, a1, a2, a3, a4, a5, a6⟩ := hO q p hc.mem_right.1 hk hp
    have hΛ : Λ q p ≠ 0 := a4 ▸ mul_ne_zero a2 a3
    have g1 : (NodedSurface.sigma Y).IsHolChart (𝔅.chart q) q := chart_hol (𝔅 := 𝔅) q
    have g2 : (NodedSurface.sigma Y).IsHolChart (𝔅.chart p) p := chart_hol (𝔅 := 𝔅) p
    have b1 := dφ_of_disc a1.pos g1 a1.target a2 a5
    have b2 := dφ_of_disc a1.neg g2 a1.target' a3 a6
    have orb : B.orbit z = B.orbit p := (hc.orbit hB).trans (hp.orbit_eq hB).symm
    have hfl : B.floor p = B.floor q := hp.floor_eq hB
    -- the factor of the discs
    have key : ∀ {ψ ψ₀ : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ} (_ : ψ.target = univ) {d : ℂ} (_ : ∀ w : ℂ, ‖w‖ < 1 → ψ₀.symm w = ψ.symm (w / d)), deriv (fun w => ψ (ψ₀.symm w)) 0 = d⁻¹ := fun {ψ ψ₀} ht {d} hd => by
      have e1 : (fun w => ψ (ψ₀.symm w)) =ᶠ[𝓝 (0 : ℂ)] fun w => w / d := by
        filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw
        rw [hd w (mem_ball_zero_iff.1 hw), ψ.right_inv (ht ▸ mem_univ _)]
      rw [e1.deriv_eq]; simp [div_eq_mul_inv]
    have hcf : NodedSurface.cylFactor φ' φ (𝔅.chart p) (𝔅.chart q) = Λ q p := by
      rw [NodedSurface.cylFactor, key a1.target' a6, key a1.target a5, ← mul_inv, inv_inv, mul_comm, a4]
    let i : IfacePair B := ⟨(z', q), hz'⟩
    let j : IfacePair B := ⟨(p, q'), h⟩
    have gap := (cylGap_center h₀ hL (z := i) (z₁ := j) ho (hp.orbit_eq hB) a1.symm).1
    have hT : perOf B i.1.1 = perOf B z := (perOf_congr ((hB.orbit_iface _ _ hz').trans (hc.orbit hB).symm)).1
    refine ⟨fun m => D m + (cylGap 𝔅 φ' φ i j m).1, fun m => θ m + (m.1 j).2.2.2 + Complex.arg (Λ q p) / (2 * Real.pi), c1.add (continuous_fst.comp (continuous_cylGap 𝔅 φ' φ i j)), by fun_prop, ?_, ?_, fun hi => ?_, fun e₁ e₂ h4 h5 x hx h0 => ?_⟩
    · simp only [h1, gap, add_zero]
    · -- the angle
      have r1 : (NodedSurface.sigma Y).raySet (𝔅.chart z) (𝔅.chart q) z q (expPolar (0, θ (ZSp.par v₀))) = (NodedSurface.sigma Y).raySet (𝔅.chart z) φ z q (expPolar (0, θ (ZSp.par v₀)) / d₁) := by
        ext v
        refine exists_congr fun r => and_congr_right fun _ => ?_
        rw [b1, mul_div_assoc', eq_div_iff a2]
        constructor <;> intro e <;> rw [← e] <;> ring
      have r2 : (NodedSurface.sigma Y).raySet (𝔅.chart p) (𝔅.chart q') p q' (expPolar (0, ((ZSp.par v₀).1 j).2.2.2)) = (NodedSurface.sigma Y).raySet φ' (𝔅.chart q') p q' (expPolar (0, ((ZSp.par v₀).1 j).2.2.2) / d₂) := by
        ext v
        refine exists_congr fun r => and_congr_right fun _ => ?_
        rw [b2, mul_div_assoc', eq_div_iff a3]
        constructor <;> intro e <;> rw [← e] <;> ring
      rw [h2, single h, r1, r2, compAngle_raySet a1.symm (div_ne_zero (expPolar_ne_zero' _) a2) (div_ne_zero (expPolar_ne_zero' _) a3)]
      have e1 : expPolar (0, θ (ZSp.par v₀)) / d₁ * (expPolar (0, ((ZSp.par v₀).1 j).2.2.2) / d₂) =
          ((Real.exp (-(Real.log ‖Λ q p‖)) : ℝ) : ℂ) * expPolar (0, θ (ZSp.par v₀) + ((ZSp.par v₀).1 j).2.2.2 + Complex.arg (Λ q p) / (2 * Real.pi)) := by
        have e2 := expPolar_log_inv hΛ
        have e3 : ((Real.log ‖Λ q p‖ / (2 * Real.pi), Complex.arg (Λ q p) / (2 * Real.pi)) : ℝ × ℝ) = (Real.log ‖Λ q p‖ / (2 * Real.pi), 0) + (0, Complex.arg (Λ q p) / (2 * Real.pi)) := by simp
        have e4 : expPolar (Real.log ‖Λ q p‖ / (2 * Real.pi), 0) = ((Real.exp (-(Real.log ‖Λ q p‖)) : ℝ) : ℂ) := by
          rw [expPolar, Complex.ofReal_exp]; congr 1
          have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
          push_cast; field_simp; ring
        rw [e3, expPolar_add', e4] at e2
        have e5 : ((0, θ (ZSp.par v₀) + ((ZSp.par v₀).1 j).2.2.2 + Complex.arg (Λ q p) / (2 * Real.pi)) : ℝ × ℝ) =
            (0, θ (ZSp.par v₀)) + (0, ((ZSp.par v₀).1 j).2.2.2) + (0, Complex.arg (Λ q p) / (2 * Real.pi)) := by simp
        rw [e5, expPolar_add', expPolar_add', mul_left_comm, e2, ← a4]
        field_simp
      rw [e1, raySet_smul (Real.exp_pos _)]
    · exfalso
      have a1 := (hc.floors hB).1
      have a2 := hi.2
      have a3 := h.2
      omega
    · -- the constant
      have h6 := h3 e₁ (.inr (.inl i)) h4 rfl x hx fun m hm hm' => h0 m hm (by rw [h.2, hfl]; omega)
      have hzp : B.floor z ≤ B.floor p := hfl ▸ (hc.floors hB).1.le
      have h7 := gluePar_iface_eq hx j (h0 _ hzp (by rw [h.2]; exact Nat.lt_succ_self _))
      obtain rfl : e₂ = .inr (.inl j) := PEnd.pt_injective hB h5
      have h8 := ChainConst.step h6 hk hp h hq
      rw [show (gluePar x).at' p = _ from h7, div_eq_mul_inv, ← expPolar_log_inv hΛ, ← expPolar_add', ← expPolar_add'] at h8
      have hTj : perOf B j.1.1 = perOf B z := (perOf_congr orb).1.symm
      have hT0 : perOf B z ≠ 0 := (perOf_pos z).ne'
      refine (congrArg (fun t => ChainConst B W (gluePar x) Λ z q' (expPolar t)) (Prod.ext ?_ ?_)).mp h8
      · simp only [Prod.fst_add]
        rw [hsum x p q' h _ hzp, hfl, hTj]
        have hg : (cylGap 𝔅 φ' φ i j (ZSp.par x.2.2)).1 = ((ZSp.par x.2.2).1 i).2.1 - ((ZSp.par x.2.2).1 j).1 + perOf B z * Real.log ‖Λ q p‖ / (2 * Real.pi) := by
          rw [← hcf, ← hT]; rfl
        rw [hg]
        generalize e₁.cst (ZSp.par x.2.2) = c₁
        simp only [PEnd.cst]
        field_simp
        ring
      · simp only [Prod.snd_add]

end SFT
