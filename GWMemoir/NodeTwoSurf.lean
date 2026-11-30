import GWMemoir.SaDiskLowJHolo

/-!
# The glued surface of a chain of three spheres with two nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, pp. 13–14): "We carry out the above gluing construction at every nodal pair
`{x, y} ∈ D` and obtain this way the new glued Riemann surface `S_a`."

The surface is a chain of three spheres `A`, `B`, `C` with two nodal pairs: `e₂ ∈ A` with
`e₂ ∈ B` (as in `twoSpheres`), and `-e₂ ∈ B` with `e₂ ∈ C`.  The gluing parameters are
`(a₁, a₂)`, one at each nodal pair, with `0 < |a₁|, |a₂| < 1/2`.  The small disks are
* at the first node, `D_{x₁} = {|χ_A| ≤ e^{-2π}}` and `D_{y₁} = {|χ_B| ≤ e^{-2π}}`, those of
  `nodeU_stdDisks`;
* at the second node, `D_{x₂} = {|σ_B| ≤ e^{-2π}}` around `-e₂ ∈ B`, in the coordinate `σ = σ₁`
  of `B` centred at `-e₂` (`nodeTwo_Dx2`), and `D_{y₂} = {|χ_C| ≤ e^{-2π}}`.

The two necks are disjoint, so the gluing is done one node at a time, with the one-node
construction twice:

  `S_{(a₁, a₂)} = ((S_{a₁} \ D_{x₂}) ∪ (C \ D_{y₂})) ∪ Z_{a₂}`   (`nodeTwo_Sa`),

with `S_{a₁} = (A \ D_{x₁}) ∪ Z_{a₁} ∪ (B \ D_{y₁})` the glued surface of the first node
(`nodeU_Sa`).  `D_{x₂}` lies in the core of `B` in `S_{a₁}`, so
`S_{a₁} \ D_{x₂} = (A \ D_{x₁}) ∪ Z_{a₁} ∪ (B \ (D_{y₁} ∪ D_{x₂}))` and `S_{(a₁, a₂)}` is the
memoir's `(S \ ⋃ (D_x ∪ D_y)) ∪ Z_{a₁} ∪ Z_{a₂}`.

* `nodeTwo_Psi a₁ = M_{1/c(a₁)} ∘ Φ_{a₁} : S_{a₁} → S²` reads the core of `B` in its coordinate
  `σ_B` (`nodeTwo_Psi_core2`), and is a bijection (`nodeTwo_Psi_bijective`).
* **`nodeTwo_Dx2_iff`**: `x ∈ D_{x₂}` iff `Ψ_{a₁}(x)` lies in the disc `{|χ| ≤ e^{-2π}}` of the
  first sphere of `nodeU_stdDisks`.  So `S_{a₁}` with the disk `D_{x₂}` is, through `Ψ_{a₁}`,
  the first sphere of the one-node construction, and the second gluing is that construction.
* **`nodeTwo_e`**: the bijection `Φ_{(a₁, a₂)} : S_{(a₁, a₂)} ≃ S²`, `Φ_{a₂} ∘ (Ψ_{a₁} ⊔ id)`.
* **`nodeTwo_Phi_pieces`**: on the five pieces, in the holomorphic coordinates of each piece,
  `Φ_{(a₁, a₂)}` reads `χ_A ↦ χ_A / c₁`, `[s, t] ↦ e^{-2π(s + 1 + it)} / c₁` on `Z_{a₁}`,
  `σ_B ↦ σ_B`, `[s, t] ↦ e^{-2π(s + 1 + it)}` on `Z_{a₂}`, `σ_C ↦ c₂ σ_C`, with
  `c_i = c(a_i)`; all are holomorphic, as for one node (`nodeSa_Phi_charts`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The first gluing, read in the coordinate of `B` at the second node -/

lemma nodeTwo_scale_neg (l : ℂ) (hl : l ≠ 0) : sdlJ_scale l hl (-pt 2) = -pt 2 := by
  change nodeSaMfd_mob 0 l 1 0 (nodeSaMfd_mob 0 1 1 0 (-pt 2)) = -pt 2
  rw [nodeSaMfd_mob_neg, zero_div, nodeSa_chi_symm_zero]
  exact nodeSaMfd_mob_pole nodeSa_pt2_ne_neg (by rw [holChart_neg_pt2]; simp)

section Psi

variable (a : ℂ)

lemma nodeTwo_c_inv_ne : (nodeSa_c a)⁻¹ ≠ 0 := inv_ne_zero (nodeSa_c_ne_zero a)

/-- **`Ψ_a = M_{1/c(a)} ∘ Φ_a : S_a → S²`**: the identification of `S_a` with `S²` in the
coordinate `σ_B` of the second sphere. -/
def nodeTwo_Psi (x : nodeU_Sa nodeU_stdDisks (glLength a)) : S2 :=
  sdlJ_scale (nodeSa_c a)⁻¹ (nodeTwo_c_inv_ne a) (nodeSa_Phi a x)

lemma nodeTwo_Psi_core1 (p : S2) (hp : ¬ nodeSa_disc p) (hn : p ≠ -pt 2) :
    nodeTwo_Psi a (Sum.inl (nodeSa_core1 p hp)) =
      nodeU_chart.symm ((nodeSa_c a)⁻¹ * nodeU_chart p) := by
  change sdlJ_scale _ _ p = _
  conv_lhs => rw [← nodeSa_chi_symm_chi hn]
  rw [sdlJ_scale_chi]

lemma nodeTwo_Psi_core1_neg (hp : ¬ nodeSa_disc (-pt 2)) :
    nodeTwo_Psi a (Sum.inl (nodeSa_core1 (-pt 2) hp)) = -pt 2 :=
  nodeTwo_scale_neg _ _

lemma nodeTwo_Psi_cyl (z : Zcyl (glLength a)) :
    nodeTwo_Psi a (Sum.inr z) = nodeU_chart.symm ((nodeSa_c a)⁻¹ * nodeU_ep (z.1.1, z.2)) :=
  sdlJ_scale_chi _ _

lemma nodeTwo_Psi_core2 (p : S2) (hp : ¬ nodeSa_disc p) :
    nodeTwo_Psi a (Sum.inl (nodeSa_core2 p hp)) = nodeU_chart.symm (sig p) := by
  change sdlJ_scale _ _ (nodeU_chart.symm (nodeSa_c a * sig p)) = _
  rw [sdlJ_scale_chi, inv_mul_cancel_left₀ (nodeSa_c_ne_zero a)]

variable {a}

theorem nodeTwo_Psi_bijective (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : Bijective (nodeTwo_Psi a) :=
  (sdlJ_scale (nodeSa_c a)⁻¹ (nodeTwo_c_inv_ne a)).toEquiv.bijective.comp
    (nodeSa_Phi_bijective ha0 ha)

end Psi

/-! ## 2. The disk `D_{x₂}` at the second node -/

section Disc

variable (a : ℂ)

/-- **The disk `D_{x₂}` of `B` at the second node**, `{p ∈ B : |σ_B(p)| ≤ e^{-2π}}` around
`-e₂` (`σ_B(-e₂) = 0`), as a set of points of the core of `B` in `S_{a₁}`. -/
def nodeTwo_Dx2 (x : nodeU_Sa nodeU_stdDisks (glLength a)) : Prop :=
  ∃ (p : S2) (hp : ¬ nodeSa_disc p), x = Sum.inl (nodeSa_core2 p hp) ∧
    ‖sig p‖ ≤ Real.exp (-2 * Real.pi)

/-- `D_{x₂}` misses the disk `D_{y₁}`: its points other than `-e₂` have `|χ_B| ≥ e^{2π}`. -/
lemma nodeTwo_Dx2_not_disc {p : S2} (hp2 : p ≠ pt 2) (hs : ‖sig p‖ ≤ Real.exp (-2 * Real.pi)) :
    ¬ nodeSa_disc p := by
  rintro ⟨hn, hle⟩
  rw [nodeSa_sig_eq_inv hn hp2, norm_inv] at hs
  have h0 : 0 < ‖nodeU_chart p‖ :=
    norm_pos_iff.2 fun h => hp2 ((nodeSa_chi_eq_zero_iff hn).1 h)
  have h1 := (inv_le_comm₀ h0 (Real.exp_pos _)).1 hs
  rw [← Real.exp_neg] at h1
  have : Real.exp (-2 * Real.pi) < Real.exp (-(-2 * Real.pi)) :=
    Real.exp_lt_exp.2 (by linarith [Real.pi_pos])
  linarith

variable {a}

/-- **`D_{x₂}` is the disk of the first sphere of the one-node construction, read through
`Ψ_{a₁}`.** -/
theorem nodeTwo_Dx2_iff (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (x : nodeU_Sa nodeU_stdDisks (glLength a)) :
    nodeTwo_Dx2 a x ↔ nodeSa_disc (nodeTwo_Psi a x) := by
  have hc := nodeSa_norm_c_lt ha0 ha
  have hc0 : 0 < ‖nodeSa_c a‖ := norm_pos_iff.2 (nodeSa_c_ne_zero a)
  constructor
  · rintro ⟨p, hp, rfl, hs⟩
    rw [nodeTwo_Psi_core2]
    exact nodeSa_disc_of_chi hs
  · intro h
    rcases x with z | z
    · rcases nodeSa_core_cases z with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exfalso
        rcases (nodeSa_not_disc_iff p).1 hp with rfl | ⟨hn, hlt⟩
        · rw [nodeTwo_Psi_core1_neg] at h
          exact nodeSa_not_disc_neg h
        · rw [nodeTwo_Psi_core1 a p hp hn] at h
          have h2 := h.2
          rw [nodeSa_chi_chi_symm, norm_mul, norm_inv, inv_mul_le_iff₀ hc0] at h2
          have : ‖nodeSa_c a‖ * Real.exp (-2 * Real.pi) < Real.exp (-2 * Real.pi) := by
            have := Real.exp_pos (-2 * Real.pi)
            nlinarith
          linarith
      · refine ⟨p, hp, rfl, ?_⟩
        rw [nodeTwo_Psi_core2] at h
        simpa [nodeSa_chi_chi_symm] using h.2
    · exfalso
      rw [nodeTwo_Psi_cyl] at h
      have h2 := h.2
      rw [nodeSa_chi_chi_symm, norm_mul, norm_inv, inv_mul_le_iff₀ hc0, nodeSa_norm_c,
        ← Real.exp_add] at h2
      have h3 := (nodeSa_norm_cyl a z).1
      have : Real.exp (-2 * Real.pi * (glLength a + 2) + -2 * Real.pi) <
          Real.exp (-2 * Real.pi * (glLength a + 1)) :=
        Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
      linarith

end Disc

/-! ## 3. The glued surface `S_{(a₁, a₂)}` and its identification with `S²` -/

/-- **The glued surface of the chain at `(a₁, a₂)`**:
`S_{(a₁, a₂)} = ((S_{a₁} \ D_{x₂}) ∪ (C \ D_{y₂})) ∪ Z_{a₂}`, `Z_{a₂}` of length `φ(|a₂|)`. -/
def nodeTwo_Sa (a₁ a₂ : ℂ) : Type :=
  ({x : nodeU_Sa nodeU_stdDisks (glLength a₁) // ¬ nodeTwo_Dx2 a₁ x} ⊕
    {p : S2 // ¬ nodeSa_disc p}) ⊕ Zcyl (glLength a₂)

/-- The core points of the two spheres, `Sum.elim core₁ core₂`. -/
def nodeTwo_core (z : {p : S2 // ¬ nodeSa_disc p} ⊕ {p : S2 // ¬ nodeSa_disc p}) :
    nodeU_Core nodeU_stdDisks :=
  Sum.elim (fun p => nodeSa_core1 p.1 p.2) (fun p => nodeSa_core2 p.1 p.2) z

lemma nodeTwo_core_bijective : Bijective nodeTwo_core := by
  constructor
  · rintro (⟨p, hp⟩ | ⟨p, hp⟩) (⟨q, hq⟩ | ⟨q, hq⟩) h <;>
      have h' := congrArg Subtype.val h
    · cases Sum.inl_injective h'; rfl
    · exact absurd h' Sum.inl_ne_inr
    · exact absurd h' Sum.inr_ne_inl
    · cases Sum.inr_injective h'; rfl
  · intro z
    rcases nodeSa_core_cases z with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact ⟨Sum.inl ⟨p, hp⟩, rfl⟩
    · exact ⟨Sum.inr ⟨p, hp⟩, rfl⟩

/-- The core of `nodeU_stdDisks` is the disjoint union of the cores of the two spheres. -/
def nodeTwo_coreEquiv :
    {p : S2 // ¬ nodeSa_disc p} ⊕ {p : S2 // ¬ nodeSa_disc p} ≃ nodeU_Core nodeU_stdDisks :=
  Equiv.ofBijective _ nodeTwo_core_bijective

variable {a₁ a₂ : ℂ}

/-- **The second gluing is the one-node construction**: `S_{(a₁, a₂)}` is the glued surface
`nodeU_Sa` of `nodeU_stdDisks` at `a₂`, with `S_{a₁} \ D_{x₂}` as the core of the first sphere
(through `Ψ_{a₁}`) and `C \ D_{y₂}` as the core of the second. -/
def nodeTwo_equivOne (ha0 : a₁ ≠ 0) (ha : ‖a₁‖ < 1 / 2) :
    nodeTwo_Sa a₁ a₂ ≃ nodeU_Sa nodeU_stdDisks (glLength a₂) :=
  Equiv.sumCongr ((Equiv.sumCongr (Equiv.subtypeEquiv
    (Equiv.ofBijective _ (nodeTwo_Psi_bijective ha0 ha)) fun x =>
      not_congr (nodeTwo_Dx2_iff ha0 ha x)) (Equiv.refl _)).trans nodeTwo_coreEquiv)
    (Equiv.refl _)

/-- `Φ_{(a₁, a₂)} : S_{(a₁, a₂)} → S²`, piece by piece. -/
def nodeTwo_Phi (a₁ a₂ : ℂ) : nodeTwo_Sa a₁ a₂ → S2 :=
  Sum.elim (Sum.elim (fun x => nodeTwo_Psi a₁ x.1)
      (fun p => nodeU_chart.symm (nodeSa_c a₂ * sig p.1)))
    (fun z => nodeU_chart.symm (nodeU_ep (z.1.1, z.2)))

/-- **The identification `Φ_{(a₁, a₂)} : S_{(a₁, a₂)} ≃ S²`**, `Φ_{a₂} ∘ (Ψ_{a₁} ⊔ id)`. -/
def nodeTwo_e (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2) :
    nodeTwo_Sa a₁ a₂ ≃ S2 :=
  (nodeTwo_equivOne ha0₁ ha₁).trans (Equiv.ofBijective _ (nodeSa_Phi_bijective ha0₂ ha₂))

lemma nodeTwo_e_apply (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0)
    (ha₂ : ‖a₂‖ < 1 / 2) (x : nodeTwo_Sa a₁ a₂) :
    nodeTwo_e ha0₁ ha₁ ha0₂ ha₂ x = nodeTwo_Phi a₁ a₂ x := by
  rcases x with (x | p) | z <;> rfl

theorem nodeTwo_Phi_bijective (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0)
    (ha₂ : ‖a₂‖ < 1 / 2) : Bijective (nodeTwo_Phi a₁ a₂) := by
  have h : nodeTwo_Phi a₁ a₂ = nodeTwo_e ha0₁ ha₁ ha0₂ ha₂ :=
    funext fun x => (nodeTwo_e_apply ha0₁ ha₁ ha0₂ ha₂ x).symm
  rw [h]
  exact (nodeTwo_e ha0₁ ha₁ ha0₂ ha₂).bijective

/-! ## 4. `Φ_{(a₁, a₂)}` on the five pieces -/

variable (a₁ a₂)

/-- A point of `A \ D_{x₁}` as a point of `S_{(a₁, a₂)}`. -/
def nodeTwo_ptA (p : S2) (hp : ¬ nodeSa_disc p) : nodeTwo_Sa a₁ a₂ :=
  Sum.inl (Sum.inl ⟨Sum.inl (nodeSa_core1 p hp), by
    rintro ⟨q, hq, h, -⟩
    exact Sum.inl_ne_inr (congrArg Subtype.val (Sum.inl_injective h))⟩)

/-- A point of `Z_{a₁}` as a point of `S_{(a₁, a₂)}`. -/
def nodeTwo_ptZ1 (z : Zcyl (glLength a₁)) : nodeTwo_Sa a₁ a₂ :=
  Sum.inl (Sum.inl ⟨Sum.inr z, by rintro ⟨q, hq, h, -⟩; exact Sum.inr_ne_inl h⟩)

/-- A point of `B \ (D_{y₁} ∪ D_{x₂})` as a point of `S_{(a₁, a₂)}`. -/
def nodeTwo_ptB (p : S2) (hp : ¬ nodeSa_disc p) (hs : Real.exp (-2 * Real.pi) < ‖sig p‖) :
    nodeTwo_Sa a₁ a₂ :=
  Sum.inl (Sum.inl ⟨Sum.inl (nodeSa_core2 p hp), by
    rintro ⟨q, hq, h, hle⟩
    have : p = q := Sum.inr_injective (congrArg Subtype.val (Sum.inl_injective h))
    subst this
    linarith⟩)

/-- A point of `Z_{a₂}` as a point of `S_{(a₁, a₂)}`. -/
def nodeTwo_ptZ2 (z : Zcyl (glLength a₂)) : nodeTwo_Sa a₁ a₂ := Sum.inr z

/-- A point of `C \ D_{y₂}` as a point of `S_{(a₁, a₂)}`. -/
def nodeTwo_ptC (p : S2) (hp : ¬ nodeSa_disc p) : nodeTwo_Sa a₁ a₂ := Sum.inl (Sum.inr ⟨p, hp⟩)

/-- Every point of `S_{(a₁, a₂)}` lies in one of the five pieces. -/
lemma nodeTwo_cases (x : nodeTwo_Sa a₁ a₂) :
    (∃ p hp, x = nodeTwo_ptA a₁ a₂ p hp) ∨ (∃ z, x = nodeTwo_ptZ1 a₁ a₂ z) ∨
      (∃ p hp hs, x = nodeTwo_ptB a₁ a₂ p hp hs) ∨ (∃ z, x = nodeTwo_ptZ2 a₁ a₂ z) ∨
        ∃ p hp, x = nodeTwo_ptC a₁ a₂ p hp := by
  rcases x with (⟨z | z, hx⟩ | ⟨p, hp⟩) | z
  · rcases nodeSa_core_cases z with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact Or.inl ⟨p, hp, rfl⟩
    · refine Or.inr (Or.inr (Or.inl ⟨p, hp, lt_of_not_ge fun hle => hx ⟨p, hp, rfl, hle⟩, rfl⟩))
  · exact Or.inr (Or.inl ⟨z, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨z, rfl⟩)))

/-- **`Φ_{(a₁, a₂)}` in the holomorphic coordinates of the five pieces**, read in the
coordinate `χ` of `S²`: `χ_A / c₁` on `A`, `e^{-2π(s + 1 + it)} / c₁` on `Z_{a₁}`, `σ_B` on `B`,
`e^{-2π(s + 1 + it)}` on `Z_{a₂}`, and `c₂ σ_C` on `C`, with `c_i = c(a_i)`; and `Φ(-e₂ ∈ A)` is
`∞ = -e₂`. -/
theorem nodeTwo_Phi_pieces :
    (∀ p hp, p ≠ -pt 2 → nodeTwo_Phi a₁ a₂ (nodeTwo_ptA a₁ a₂ p hp) =
      nodeU_chart.symm ((nodeSa_c a₁)⁻¹ * nodeU_chart p)) ∧
    (∀ hp, nodeTwo_Phi a₁ a₂ (nodeTwo_ptA a₁ a₂ (-pt 2) hp) = -pt 2) ∧
    (∀ z, nodeTwo_Phi a₁ a₂ (nodeTwo_ptZ1 a₁ a₂ z) =
      nodeU_chart.symm ((nodeSa_c a₁)⁻¹ * nodeU_ep (z.1.1, z.2))) ∧
    (∀ p hp hs, nodeTwo_Phi a₁ a₂ (nodeTwo_ptB a₁ a₂ p hp hs) = nodeU_chart.symm (sig p)) ∧
    (∀ z, nodeTwo_Phi a₁ a₂ (nodeTwo_ptZ2 a₁ a₂ z) =
      nodeU_chart.symm (nodeU_ep (z.1.1, z.2))) ∧
    ∀ p hp, nodeTwo_Phi a₁ a₂ (nodeTwo_ptC a₁ a₂ p hp) =
      nodeU_chart.symm (nodeSa_c a₂ * sig p) :=
  ⟨fun p hp hn => nodeTwo_Psi_core1 a₁ p hp hn, fun hp => nodeTwo_Psi_core1_neg a₁ hp,
    fun z => nodeTwo_Psi_cyl a₁ z, fun p hp _ => nodeTwo_Psi_core2 a₁ p hp, fun _ => rfl,
    fun _ _ => rfl⟩

end GWMemoir
