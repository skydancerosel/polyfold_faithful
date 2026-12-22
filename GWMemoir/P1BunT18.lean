import GWMemoir.P1BunT15

/-!
# The fibre map of a chart with one node, on forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), Lemma 3.17 (pp. 72–74) and §4 (the bundle `W` over the charts, pp. 101–121), for the
fibre part of the transition from a chart on `S² ∪ S²` (one node) to the smooth chart.

A form `F = (F₁, F₂)` along the nodal map is read at the node in one trivialization,
`Q F = (χ Γ F₁, F₂)`, with a cut-off `χ` equal to `1` where the cut-off `b_a` of the gluing is
not `1`.  Let `M(z)` be the transport of the values of `F₁` at `z` to the target of the smooth
chart, `K(z)` the transport from the trivialization at the node to the same target, with
`M(z) = K(z) Γ(z)` where `0 < χ < 1`.  On the glued sphere (in the coordinates of the first
sphere)

  `H F = (1 - χ²) M F₁ + χ K (⊕̂_a Q F)`,
  `H' g = U π̂_a-splitting((1 - (1 - χ²)²) K⁻¹ g) + ((1 - χ²)² M⁻¹ g, 0)`,  `U ν = (χ₃ Γ⁻¹ ν₁, ν₂)`,

`χ₃ = 1` where `χ ≠ 0`, and (`P1Bu1Tr`: the transports and cut-offs)

* **`p1bu1_HB`**: `H (H' g) = g`; **`p1bu1_BH`**: `H' (H F) = F - U Θ_a (Q F)`, `Θ_a = 1 - π̂_a`:
  the projection onto the forms along the glued map (`p1b3Rho` of `GWMemoir.P1BunN3Fam`);
* `p1bu1H_J`, `p1bu1B_J`: both commute with complex structures intertwined by `Γ`, `M`, `K`;
* **`p1bu1FA`**, **`p1bu1FB`**: the maps read on the smooth chart through `Θ_a = p1nsTh s a`, with
  `p1bu1_FAB`, `p1bu1_FBA`;
* `p1bu1Tr_witness`: transports and cut-offs with all the conditions.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff
open Polyfold

noncomputable section

namespace GWMemoir


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. Pointwise linear maps and the hat gluing in the coordinates of the first sphere -/

/-- `z ↦ L(z) ∘ ξ(z)`. -/
def p1bu1Mz (L : S2 → E →L[ℝ] E) (ξ : Form E sphere3) : Form E sphere3 := fun z =>
  (L z).comp (ξ z)

/-- **The hat gluing in the coordinates of the first sphere**, `b_a ν₁ + (1 - b_a) I_a^* ν₂`. -/
def p1bu1Glu (a : ℂ) (ν : Form E twoSpheres) : Form E sphere3 :=
  zwM (zyB a) (zyP ν) + zwM (fun z => 1 - zyB a z) (zyQ a ν)

/-- **The splitting in the coordinates of the first sphere**, `(F₃(b_a) g, I_a^*(F₄(b_a) g))`. -/
def p1bu1Cut (a : ℂ) (g : Form E sphere3) : Form E twoSpheres :=
  p1bu1Ext true (zwM (fun z => Neck.F3 (zyB a z)) g) +
    p1bu1Ext false (zwPull (t4kI a) (zwM (fun z => Neck.F4 (zyB a z)) g))

lemma p1bu1Cut_inl (a : ℂ) (g : Form E sphere3) (z : S2) :
    p1bu1Cut a g (Sum.inl z) = Neck.F3 (zyB a z) • g z := add_zero _

lemma p1bu1Cut_inr (a : ℂ) (g : Form E sphere3) (w : S2) :
    p1bu1Cut a g (Sum.inr w) = zwPull (t4kI a) (zwM (fun z => Neck.F4 (zyB a z)) g) w :=
  zero_add _

lemma p1bu1Hat_eq_glu (s : Fin 3) (a : ℂ) (ν : Form E twoSpheres) :
    p1bu1Hat s a ν = zwPull (p1nsTh s a) (p1bu1Glu a ν) := p1bu1Hat_eq_th ν

lemma p1bu1Spl_eq_cut (s : Fin 3) (a : ℂ) (φ : Form E sphere3) :
    p1bu1Spl s a φ = p1bu1Cut a (zwPull (p1nseThi s a) φ) := p1bu1Spl_eq_ext s a φ

/-- The splitting of the hat gluing is `ν - (1 - π̂_a) ν`. -/
lemma p1bu1Cut_glu {a : ℂ} (ha : a ∈ t4kΛ) (ν : Form E twoSpheres) :
    p1bu1Cut a (p1bu1Glu a ν) = ν - zyTheta a ν := by
  have h := p1bu1Spl_Hat (s := 0) ha ν
  rw [p1bu1Spl_eq_cut, p1bu1Hat_eq_glu] at h
  rw [← h]
  congr 1
  exact (p1bu1_pull_symm_pull (p1nsTh 0 a) _).symm

/-- `I_a^*` of the second component of the splitting. -/
lemma p1bu1Q_cut {a : ℂ} (ha : a ∈ t4kΛ) (ν : Form E twoSpheres) (g : Form E sphere3)
    (h : ∀ w, ν (Sum.inr w) = p1bu1Cut a g (Sum.inr w)) :
    zyQ a ν = zwM (fun z => Neck.F4 (zyB a z)) g := by
  have e : zwSide Sum.inr ν = zwPull (t4kI a) (zwM (fun z => Neck.F4 (zyB a z)) g) :=
    funext fun w => (h w).trans (p1bu1Cut_inr a g w)
  rw [zyQ, e, zwPull_I_I ha]

/-! ## 2. The transports and the cut-offs -/

/-- **Transports and cut-offs for the fibre map at the gluing parameter `a`**: `Γ`, `M`, `K` with
inverses where they are used, `M = K Γ` where `0 ≠ χ ≠ 1`; `χ = 1` where `b_a ≠ 1`, and `χ₃ = 1`
where `χ ≠ 0`. -/
structure P1Bu1Tr (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a : ℂ) where
  χ : S2 → ℝ
  χ₃ : S2 → ℝ
  Γ : S2 → E →L[ℝ] E
  Γi : S2 → E →L[ℝ] E
  M : S2 → E →L[ℝ] E
  Mi : S2 → E →L[ℝ] E
  K : S2 → E →L[ℝ] E
  Ki : S2 → E →L[ℝ] E
  hχ : ∀ z, zyB a z ≠ 1 → χ z = 1
  hχ₃ : ∀ z, χ z ≠ 0 → χ₃ z = 1
  hΓ : ∀ z, χ z ≠ 0 → (Γ z).comp (Γi z) = ContinuousLinearMap.id ℝ E
  hΓ' : ∀ z, χ z ≠ 0 → (Γi z).comp (Γ z) = ContinuousLinearMap.id ℝ E
  hM : ∀ z, χ z ≠ 1 → (M z).comp (Mi z) = ContinuousLinearMap.id ℝ E
  hM' : ∀ z, χ z ≠ 1 → (Mi z).comp (M z) = ContinuousLinearMap.id ℝ E
  hK : ∀ z, χ z ≠ 0 → (K z).comp (Ki z) = ContinuousLinearMap.id ℝ E
  hK' : ∀ z, χ z ≠ 0 → (Ki z).comp (K z) = ContinuousLinearMap.id ℝ E
  hMK : ∀ z, χ z ≠ 0 → χ z ≠ 1 → M z = (K z).comp (Γ z)

namespace P1Bu1Tr

variable {a : ℂ} (T : P1Bu1Tr E a)

/-- **The reading at the node**, `Q F = (χ Γ F₁, F₂)`. -/
def Q (F : Form E twoSpheres) : Form E twoSpheres := fun x => match x with
  | Sum.inl z => T.χ z • (T.Γ z).comp (F (Sum.inl z))
  | Sum.inr w => F (Sum.inr w)

/-- **The transport back**, `U ν = (χ₃ Γ⁻¹ ν₁, ν₂)`. -/
def U (ν : Form E twoSpheres) : Form E twoSpheres := fun x => match x with
  | Sum.inl z => T.χ₃ z • (T.Γi z).comp (ν (Sum.inl z))
  | Sum.inr w => ν (Sum.inr w)

/-- **The map `H F = (1 - χ²) M F₁ + χ K (⊕̂_a Q F)`.** -/
def H (F : Form E twoSpheres) : Form E sphere3 := fun z =>
  (1 - T.χ z ^ 2) • (T.M z).comp (F (Sum.inl z)) +
    T.χ z • (T.K z).comp (p1bu1Glu a (T.Q F) z)

/-- The reading at the node of a form on the target, `(1 - (1 - χ²)²) K⁻¹ g`. -/
def R₂ (g : Form E sphere3) : Form E sphere3 := fun z =>
  (1 - (1 - T.χ z ^ 2) ^ 2) • (T.Ki z).comp (g z)

/-- The reading on the first sphere, `(1 - χ²) M⁻¹ g`. -/
def R₁ (g : Form E sphere3) : Form E sphere3 := fun z => (1 - T.χ z ^ 2) • (T.Mi z).comp (g z)

/-- **The map `H' g = U(splitting of R₂ g) + ((1 - χ²) R₁ g, 0)`.** -/
def B (g : Form E sphere3) : Form E twoSpheres :=
  T.U (p1bu1Cut a (T.R₂ g)) + p1bu1Ext true (zwM (fun z => 1 - T.χ z ^ 2) (T.R₁ g))

lemma b_eq {z : S2} (h : T.χ z ≠ 1) : zyB a z = 1 := by
  by_contra hb
  exact h (T.hχ z hb)

lemma F3_one : Neck.F3 1 = 1 := by simp [Neck.F3]

lemma F4_one : Neck.F4 1 = 0 := by simp [Neck.F4]

/-- Where `b_a = 1` the hat gluing is the first component. -/
lemma glu_of_b {ν : Form E twoSpheres} {z : S2} (h : zyB a z = 1) :
    p1bu1Glu a ν z = ν (Sum.inl z) := by
  change zyB a z • zyP ν z + (1 - zyB a z) • zyQ a ν z = _
  rw [h, one_smul, sub_self, zero_smul, add_zero]
  rfl

/-- Where `χ ≠ 1`, `H F = M F₁`. -/
lemma H_of_ne {z : S2} (h : T.χ z ≠ 1) (F : Form E twoSpheres) :
    T.H F z = (T.M z).comp (F (Sum.inl z)) := by
  change (1 - T.χ z ^ 2) • (T.M z).comp (F (Sum.inl z)) +
    T.χ z • (T.K z).comp (p1bu1Glu a (T.Q F) z) = _
  rw [glu_of_b (T.b_eq h)]
  change (1 - T.χ z ^ 2) • (T.M z).comp (F (Sum.inl z)) +
    T.χ z • (T.K z).comp (T.χ z • (T.Γ z).comp (F (Sum.inl z))) = _
  by_cases h0 : T.χ z = 0
  · rw [h0]; simp
  · rw [ContinuousLinearMap.comp_smul, smul_smul, ← ContinuousLinearMap.comp_assoc,
      ← T.hMK z h0 h, ← add_smul]
    rw [show 1 - T.χ z ^ 2 + T.χ z * T.χ z = 1 by ring, one_smul]

/-- Where `χ = 1`, `H F = K (⊕̂_a Q F)`. -/
lemma H_of_eq {z : S2} (h : T.χ z = 1) (F : Form E twoSpheres) :
    T.H F z = (T.K z).comp (p1bu1Glu a (T.Q F) z) := by
  change (1 - T.χ z ^ 2) • (T.M z).comp (F (Sum.inl z)) +
    T.χ z • (T.K z).comp (p1bu1Glu a (T.Q F) z) = _
  rw [h]; simp

/-- The first component of `H'` where `χ ≠ 1`: `M⁻¹ g`. -/
lemma B_inl_of_ne {z : S2} (h : T.χ z ≠ 1) (g : Form E sphere3) :
    T.B g (Sum.inl z) = (T.Mi z).comp (g z) := by
  change T.χ₃ z • (T.Γi z).comp (p1bu1Cut a (T.R₂ g) (Sum.inl z)) +
    (1 - T.χ z ^ 2) • (1 - T.χ z ^ 2) • (T.Mi z).comp (g z) = _
  rw [p1bu1Cut_inl, T.b_eq h, F3_one, one_smul]
  change T.χ₃ z • (T.Γi z).comp ((1 - (1 - T.χ z ^ 2) ^ 2) • (T.Ki z).comp (g z)) + _ = _
  by_cases h0 : T.χ z = 0
  · rw [h0]; simp
  · have hinv : (T.Γi z).comp (T.Ki z) = T.Mi z := by
      have e1 : ((T.Γi z).comp (T.Ki z)).comp (T.M z) = ContinuousLinearMap.id ℝ E := by
        rw [T.hMK z h0 h, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (T.Ki z),
          T.hK' z h0, ContinuousLinearMap.id_comp, T.hΓ' z h0]
      calc (T.Γi z).comp (T.Ki z)
          = ((T.Γi z).comp (T.Ki z)).comp ((T.M z).comp (T.Mi z)) := by
            rw [T.hM z h, ContinuousLinearMap.comp_id]
        _ = T.Mi z := by
            rw [← ContinuousLinearMap.comp_assoc, e1, ContinuousLinearMap.id_comp]
    rw [T.hχ₃ z h0, one_smul, ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.comp_assoc,
      hinv, smul_smul, ← add_smul]
    rw [show 1 - (1 - T.χ z ^ 2) ^ 2 + (1 - T.χ z ^ 2) * (1 - T.χ z ^ 2) = 1 by ring, one_smul]

/-- The first component of `H'` where `χ = 1`: `F₃(b_a) Γ⁻¹ K⁻¹ g`. -/
lemma B_inl_of_eq {z : S2} (h : T.χ z = 1) (g : Form E sphere3) :
    T.B g (Sum.inl z) = (T.Γi z).comp (Neck.F3 (zyB a z) • (T.Ki z).comp (g z)) := by
  change T.χ₃ z • (T.Γi z).comp (p1bu1Cut a (T.R₂ g) (Sum.inl z)) +
    (1 - T.χ z ^ 2) • (1 - T.χ z ^ 2) • (T.Mi z).comp (g z) = _
  rw [p1bu1Cut_inl, T.hχ₃ z (by rw [h]; exact one_ne_zero), h]
  change (1 : ℝ) • (T.Γi z).comp (Neck.F3 (zyB a z) • (1 - (1 - T.χ z ^ 2) ^ 2) •
    (T.Ki z).comp (g z)) + _ = _
  rw [h]; simp

/-- `F₄(b_a) R₂ g = F₄(b_a) K⁻¹ g`: where `χ ≠ 1`, `F₄(b_a) = 0`. -/
lemma F4_R₂ (g : Form E sphere3) : zwM (fun z => Neck.F4 (zyB a z)) (T.R₂ g) =
    zwM (fun z => Neck.F4 (zyB a z)) (p1bu1Mz T.Ki g) := by
  funext z
  change Neck.F4 (zyB a z) • (1 - (1 - T.χ z ^ 2) ^ 2) • (T.Ki z).comp (g z) =
    Neck.F4 (zyB a z) • (T.Ki z).comp (g z)
  by_cases h : T.χ z = 1
  · rw [h]; simp
  · rw [T.b_eq h, F4_one, zero_smul, zero_smul]

lemma B_inr (g : Form E sphere3) (w : S2) :
    T.B g (Sum.inr w) = p1bu1Cut a (p1bu1Mz T.Ki g) (Sum.inr w) := by
  have e : T.B g (Sum.inr w) = p1bu1Cut a (T.R₂ g) (Sum.inr w) := add_zero _
  rw [e, p1bu1Cut_inr, p1bu1Cut_inr, F4_R₂]

/-- **`H (H' g) = g`.** -/
theorem HB (ha : a ∈ t4kΛ) (g : Form E sphere3) : T.H (T.B g) = g := by
  funext z
  by_cases h : T.χ z = 1
  · have hne : T.χ z ≠ 0 := by rw [h]; exact one_ne_zero
    rw [T.H_of_eq h]
    have hQ : zyQ a (T.Q (T.B g)) = zwM (fun z => Neck.F4 (zyB a z)) (p1bu1Mz T.Ki g) :=
      p1bu1Q_cut ha _ _ fun w => T.B_inr g w
    have hG : p1bu1Glu a (T.Q (T.B g)) z = (T.Ki z).comp (g z) := by
      change zyB a z • (T.χ z • (T.Γ z).comp (T.B g (Sum.inl z))) +
        (1 - zyB a z) • zyQ a (T.Q (T.B g)) z = _
      rw [hQ, T.B_inl_of_eq h, h, one_smul, ← ContinuousLinearMap.comp_assoc, T.hΓ z hne,
        ContinuousLinearMap.id_comp]
      change zyB a z • Neck.F3 (zyB a z) • (T.Ki z).comp (g z) +
        (1 - zyB a z) • Neck.F4 (zyB a z) • (T.Ki z).comp (g z) = _
      rw [smul_smul, smul_smul, ← add_smul, p1bu1_F_glue, one_smul]
    rw [hG, ← ContinuousLinearMap.comp_assoc, T.hK z hne, ContinuousLinearMap.id_comp]
  · rw [T.H_of_ne h, T.B_inl_of_ne h, ← ContinuousLinearMap.comp_assoc, T.hM z h,
      ContinuousLinearMap.id_comp]

/-- `(1 - π̂_a) ν` vanishes on the first sphere where `b_a = 1`. -/
lemma theta_inl (ha : a ∈ t4kΛ) (ν : Form E twoSpheres) {z : S2} (h : zyB a z = 1) :
    zyTheta a ν (Sum.inl z) = 0 := by
  have e := congrFun (p1bu1Cut_glu ha ν) (Sum.inl z)
  rw [p1bu1Cut_inl, h, F3_one, one_smul, glu_of_b h] at e
  have e' : ν (Sum.inl z) = ν (Sum.inl z) - zyTheta a ν (Sum.inl z) := e
  exact sub_eq_self.1 e'.symm

/-- **`H' (H F) = F - U Θ_a (Q F)`**, `Θ_a = 1 - π̂_a`. -/
theorem BH (ha : a ∈ t4kΛ) (F : Form E twoSpheres) :
    T.B (T.H F) = F - T.U (zyTheta a (T.Q F)) := by
  funext x
  rcases x with z | w
  · change _ = F (Sum.inl z) - T.χ₃ z • (T.Γi z).comp (zyTheta a (T.Q F) (Sum.inl z))
    by_cases h : T.χ z = 1
    · have hne : T.χ z ≠ 0 := by rw [h]; exact one_ne_zero
      have e := congrFun (p1bu1Cut_glu ha (T.Q F)) (Sum.inl z)
      rw [p1bu1Cut_inl] at e
      have e' : Neck.F3 (zyB a z) • p1bu1Glu a (T.Q F) z =
          T.χ z • (T.Γ z).comp (F (Sum.inl z)) - zyTheta a (T.Q F) (Sum.inl z) := e
      rw [T.B_inl_of_eq h, T.H_of_eq h, ← ContinuousLinearMap.comp_assoc (T.Ki z), T.hK' z hne,
        ContinuousLinearMap.id_comp, e', T.hχ₃ z hne, h, one_smul, one_smul,
        ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_assoc, T.hΓ' z hne,
        ContinuousLinearMap.id_comp]
    · rw [T.B_inl_of_ne h, T.H_of_ne h, ← ContinuousLinearMap.comp_assoc, T.hM' z h,
        ContinuousLinearMap.id_comp, theta_inl ha _ (T.b_eq h), ContinuousLinearMap.comp_zero,
        smul_zero, sub_zero]
  · change _ = F (Sum.inr w) - zyTheta a (T.Q F) (Sum.inr w)
    have e := congrFun (p1bu1Cut_glu ha (T.Q F)) (Sum.inr w)
    have e' : p1bu1Cut a (p1bu1Glu a (T.Q F)) (Sum.inr w) =
      F (Sum.inr w) - zyTheta a (T.Q F) (Sum.inr w) := e
    rw [T.B_inr, ← e', p1bu1Cut_inr, p1bu1Cut_inr]
    congr 1
    funext z
    change Neck.F4 (zyB a z) • (T.Ki z).comp (T.H F z) = Neck.F4 (zyB a z) • _
    by_cases h : T.χ z = 1
    · rw [T.H_of_eq h, ← ContinuousLinearMap.comp_assoc, T.hK' z (by rw [h]; exact one_ne_zero),
        ContinuousLinearMap.id_comp]
    · rw [T.b_eq h, F4_one, zero_smul, zero_smul]

/-! ### Complex structures -/

variable (j₁ jT : S2 → E →L[ℝ] E) (J₀ : E →L[ℝ] E)

/-- `F ↦ J F` on the forms along the nodal map: `j₁(z)` on the first sphere, `J₀` on the
second. -/
def jN (F : Form E twoSpheres) : Form E twoSpheres := fun x => match x with
  | Sum.inl z => (j₁ z).comp (F (Sum.inl z))
  | Sum.inr w => J₀.comp (F (Sum.inr w))

lemma glu_clm (L : E →L[ℝ] E) (ν : Form E twoSpheres) (z : S2) :
    p1bu1Glu a (p1bu1Clm L ν) z = L.comp (p1bu1Glu a ν z) := by
  change zyB a z • L.comp (zyP ν z) + (1 - zyB a z) • L.comp (zyQ a ν z) =
    L.comp (zyB a z • zyP ν z + (1 - zyB a z) • zyQ a ν z)
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul]

/-- **`H` commutes with the complex structures** when `Γ`, `M`, `K` intertwine them. -/
theorem H_J (hΓJ : ∀ z, T.χ z ≠ 0 → (T.Γ z).comp (j₁ z) = J₀.comp (T.Γ z))
    (hMJ : ∀ z, T.χ z ≠ 1 → (T.M z).comp (j₁ z) = (jT z).comp (T.M z))
    (hKJ : ∀ z, T.χ z ≠ 0 → (T.K z).comp J₀ = (jT z).comp (T.K z)) (F : Form E twoSpheres) :
    T.H (jN j₁ J₀ F) = p1bu1Mz jT (T.H F) := by
  have hQ : T.Q (jN j₁ J₀ F) = p1bu1Clm J₀ (T.Q F) := by
    funext x
    rcases x with z | w
    · change T.χ z • (T.Γ z).comp ((j₁ z).comp (F (Sum.inl z))) =
        J₀.comp (T.χ z • (T.Γ z).comp (F (Sum.inl z)))
      by_cases h : T.χ z = 0
      · rw [h]; simp
      · rw [ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.comp_assoc, hΓJ z h,
          ContinuousLinearMap.comp_assoc]
    · rfl
  refine funext fun z : S2 => ?_
  change _ = (jT z).comp (T.H F z)
  by_cases h : T.χ z = 1
  · rw [T.H_of_eq h, T.H_of_eq h, hQ]
    refine (congrArg (fun L => (T.K z).comp L) (glu_clm J₀ (T.Q F) z)).trans ?_
    rw [← ContinuousLinearMap.comp_assoc, hKJ z (by rw [h]; exact one_ne_zero),
      ContinuousLinearMap.comp_assoc]
  · rw [T.H_of_ne h, T.H_of_ne h]
    change (T.M z).comp ((j₁ z).comp (F (Sum.inl z))) = _
    rw [← ContinuousLinearMap.comp_assoc, hMJ z h, ContinuousLinearMap.comp_assoc]

end P1Bu1Tr

/-! ## 3. The maps read on the smooth chart -/

variable {a : ℂ} (T : P1Bu1Tr E a) (s : Fin 3)

/-- **The fibre map on forms, read on the smooth chart**: `Θ_a^*(H F)`. -/
def p1bu1FA (F : Form E twoSpheres) : Form E sphere3 := zwPull (p1nsTh s a) (T.H F)

/-- **The inverse fibre map on forms**: `H'((Θ_a⁻¹)^* ϖ)`. -/
def p1bu1FB (ϖ : Form E sphere3) : Form E twoSpheres := T.B (zwPull (p1nseThi s a) ϖ)

/-- **`FA (FB ϖ) = ϖ`.** -/
theorem p1bu1_FAB (ha : a ∈ t4kΛ) (ϖ : Form E sphere3) : p1bu1FA T s (p1bu1FB T s ϖ) = ϖ := by
  rw [p1bu1FA, p1bu1FB, T.HB ha]
  exact p1bu1_pull_pull_symm (p1nsTh s a) ϖ

/-- **`FB (FA F) = F - U Θ_a (Q F)`.** -/
theorem p1bu1_FBA (ha : a ∈ t4kΛ) (F : Form E twoSpheres) :
    p1bu1FB T s (p1bu1FA T s F) = F - T.U (zyTheta a (T.Q F)) := by
  rw [p1bu1FA, p1bu1FB]
  have e : zwPull (p1nseThi s a) (zwPull (p1nsTh s a) (T.H F)) = T.H F :=
    p1bu1_pull_symm_pull (p1nsTh s a) _
  rw [e, T.BH ha]

/-- **`FA` in terms of the families of `GWMemoir.P1BunT14`**: the multiplication of
`Θ_a^* F₁` by `(1 - χ²) M` and of `Hat (Q F)` by `χ K`, at the points `Θ_a y`. -/
theorem p1bu1FA_eq (F : Form E twoSpheres) (y : S2) :
    p1bu1FA T s F y = (1 - T.χ (p1nsTh s a y) ^ 2) • (T.M (p1nsTh s a y)).comp
        (zwPull (p1nsTh s a) (zwSide Sum.inl F) y) +
      T.χ (p1nsTh s a y) • (T.K (p1nsTh s a y)).comp (p1bu1Hat s a (T.Q F) y) := by
  rw [p1bu1Hat_eq_glu]
  change ((1 - T.χ (p1nsTh s a y) ^ 2) • (T.M (p1nsTh s a y)).comp (F (Sum.inl (p1nsTh s a y))) +
    T.χ (p1nsTh s a y) • (T.K (p1nsTh s a y)).comp
      (p1bu1Glu a (T.Q F) (p1nsTh s a y))).comp _ = _
  exact ContinuousLinearMap.ext fun v => rfl

/-! ## 4. The conditions are met -/

/-- **Transports and cut-offs exist** for every `a`: `χ = χ₃ = 1`, all transports the identity. -/
def p1bu1Tr_witness (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a : ℂ) : P1Bu1Tr E a where
  χ _ := 1
  χ₃ _ := 1
  Γ _ := ContinuousLinearMap.id ℝ E
  Γi _ := ContinuousLinearMap.id ℝ E
  M _ := ContinuousLinearMap.id ℝ E
  Mi _ := ContinuousLinearMap.id ℝ E
  K _ := ContinuousLinearMap.id ℝ E
  Ki _ := ContinuousLinearMap.id ℝ E
  hχ _ _ := rfl
  hχ₃ _ _ := rfl
  hΓ _ _ := rfl
  hΓ' _ _ := rfl
  hM _ _ := rfl
  hM' _ _ := rfl
  hK _ _ := rfl
  hK' _ _ := rfl
  hMK _ _ _ := rfl

end GWMemoir
