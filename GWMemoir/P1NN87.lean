import GWMemoir.P1NN83
import GWMemoir.P1CptFam

/-!
# Two ghost-bubble charts of one stratum: the domain maps on the main regions as a smooth family
# of triples

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type), Proposition 3.12, for the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Over `a ≠ 0` the main region of the glued surface is read on `S²` through the normalizing Möbius
map `M_c = nodeSa_mob c`, `c = c(a)`.  The transition from the chart with gluing parameter `b` to
the one with `a′` moves the main region by `M_{c(b)}⁻¹ ∘ μ_P⁻¹ ∘ M_{c(a′)}`
(`GWMemoir.p1ney_Np_sphere`, read backwards).  This file writes this domain map as `M_{p}` for a
triple `p = p(c₁, c₂, P)` depending smoothly on `(c₁, c₂, P)`, across `c₁ = c₂ = 0`, so that the
main-sphere part of the transition is given by `GWMemoir.P1NN83`–`P1NN86` with
`p(κ) = p(c₁(κ), c₂(κ), P(κ))`:

* `p1nf4TrOf`, **`p1nf4_mob_trOf`**: the triple `(Φ e₀, Φ e₁, Φ e₂)` of a holomorphic
  automorphism `Φ`, with `M_{p} = Φ` (`GWMemoir.p1Mob_unique`);
* `p1nf4TriOf`, **`p1nf4_mob_triOf`**, **`contMDiffAt_p1nf4TriOf`**: the triple of
  `M_p⁻¹ ∘ M_q⁻¹ ∘ M_r`, smooth along smooth families `p, q, r`;
* `p1nf4McT`, **`p1nf4_mob_mcT`**, `p1nf4_mobInv_mcT`, `p1nf4McT_val`, **`contMDiffAt_p1nf4McT`**:
  the triple `(e₀, −e₂, χ⁻¹ m(c))` of `M_c`, smooth in `c` on `|c| < 1`;
* `contMDiffAt_p1nnConfT_comp`: `κ ↦ (e₀, P(κ), e₂)` is smooth where `P(κ) ≠ e₀, e₂`;
* **`p1nf4Dom`**, **`p1nf4_mob_dom`**, **`p1nf4_mu_mob_dom`**: the triple of
  `D = M_{c₂}⁻¹ ∘ μ_P⁻¹ ∘ M_{c₁}`, with `μ_P(M_{c₂}(D y)) = M_{c₁}(y)`;
* **`contMDiffAt_p1nf4Dom`**: `κ ↦ p(c₁(κ), c₂(κ), P(κ))` is smooth at every `κ` with
  `|c₁(κ)|, |c₂(κ)| < 1` and `P(κ) ≠ e₀, e₂`, for `c₁, c₂, P` smooth there;
* `p1nf4_dom_zero`: at `c₁ = c₂ = 0`, `P = e₁` the domain map is the identity (witness).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. The triple of a holomorphic automorphism -/

section Tr

/-- **The triple `(Φ e₀, Φ e₁, Φ e₂)`** of a holomorphic automorphism of `S²`. -/
def p1nf4TrOf (Φ : HolAutS2) : p1Conf3 :=
  ⟨(Φ.φ (pt 0), Φ.φ (pt 1), Φ.φ (pt 2)), by
    have hinj : Injective Φ.φ := Function.LeftInverse.injective Φ.left
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact absurd (pt_injective (hinj h)) (by decide)
    · exact absurd (pt_injective (hinj h)) (by decide)
    · exact absurd (pt_injective (hinj h)) (by decide)⟩

lemma p1nf4TrOf_val (Φ : HolAutS2) :
    ((p1nf4TrOf Φ : p1Conf3) : S2 × S2 × S2) = (Φ.φ (pt 0), Φ.φ (pt 1), Φ.φ (pt 2)) := rfl

/-- **`M_{p} = Φ`** for the triple `p` of `Φ`. -/
theorem p1nf4_mob_trOf (Φ : HolAutS2) (y : S2) : p1Mob (p1nf4TrOf Φ) y = Φ.φ y := by
  have h := p1Mob_unique (p1nf4TrOf Φ) Φ fun i => by fin_cases i <;> rfl
  exact (congrFun h y).symm

end Tr

/-! ## 2. The triple of `M_p⁻¹ ∘ M_q⁻¹ ∘ M_r` -/

section Tri

/-- **The triple of `M_p⁻¹ ∘ M_q⁻¹ ∘ M_r`.** -/
def p1nf4TriOf (p q r : p1Conf3) : p1Conf3 :=
  p1nf4TrOf (p1MAutComp (p1MAutComp (p1MobAut r) (p1MobAut q).symm) (p1MobAut p).symm)

lemma p1nf4TriOf_val (p q r : p1Conf3) :
    ((p1nf4TriOf p q r : p1Conf3) : S2 × S2 × S2) =
      (p1MobInv p (p1MobInv q (p1Mob r (pt 0))), p1MobInv p (p1MobInv q (p1Mob r (pt 1))),
        p1MobInv p (p1MobInv q (p1Mob r (pt 2)))) := rfl

/-- **`M_{p1nf4TriOf p q r} = M_p⁻¹ ∘ M_q⁻¹ ∘ M_r`.** -/
theorem p1nf4_mob_triOf (p q r : p1Conf3) (y : S2) :
    p1Mob (p1nf4TriOf p q r) y = p1MobInv p (p1MobInv q (p1Mob r y)) :=
  p1nf4_mob_trOf _ y

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa]

/-- `κ ↦ M_{f(κ)}(g(κ))` is `C^∞` at `κ` for `f`, `g` `C^∞` there. -/
lemma p1nf4_cmdAt_mob {f : Pa → p1Conf3} {g : Pa → S2} {κ : Pa}
    (hf : ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ f κ) (hg : ContMDiffAt 𝓘(ℝ, Pa) 𝓘(ℝ, E2) ∞ g κ) :
    ContMDiffAt 𝓘(ℝ, Pa) 𝓘(ℝ, E2) ∞ (fun κ => p1Mob (f κ) (g κ)) κ := by
  have hp : ContMDiffAt 𝓘(ℝ, Pa) (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun κ => ((f κ, g κ) : p1Conf3 × S2)) κ := hf.prodMk hg
  have h : ContMDiffAt 𝓘(ℝ, Pa) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘ (fun κ => ((f κ, g κ) : p1Conf3 × S2))) κ :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) κ (contMDiff_p1Mob _) hp
  exact h

/-- `κ ↦ M_{f(κ)}⁻¹(g(κ))` is `C^∞` at `κ` for `f`, `g` `C^∞` there. -/
lemma p1nf4_cmdAt_mobInv {f : Pa → p1Conf3} {g : Pa → S2} {κ : Pa}
    (hf : ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ f κ) (hg : ContMDiffAt 𝓘(ℝ, Pa) 𝓘(ℝ, E2) ∞ g κ) :
    ContMDiffAt 𝓘(ℝ, Pa) 𝓘(ℝ, E2) ∞ (fun κ => p1MobInv (f κ) (g κ)) κ := by
  have hp : ContMDiffAt 𝓘(ℝ, Pa) (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun κ => ((f κ, g κ) : p1Conf3 × S2)) κ := hf.prodMk hg
  have h : ContMDiffAt 𝓘(ℝ, Pa) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) ∘ (fun κ => ((f κ, g κ) : p1Conf3 × S2))) κ :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) κ (contMDiff_p1MobInv _) hp
  exact h

/-- **`κ ↦ p1nf4TriOf (p κ) (q κ) (r κ)` is `C^∞`** at `κ` for `p, q, r` `C^∞` there. -/
theorem contMDiffAt_p1nf4TriOf {p q r : Pa → p1Conf3} {κ : Pa}
    (hp : ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ p κ) (hq : ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ q κ)
    (hr : ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ r κ) :
    ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ (fun κ => p1nf4TriOf (p κ) (q κ) (r κ)) κ := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hc : ∀ i : Fin 3, ContMDiffAt 𝓘(ℝ, Pa) 𝓘(ℝ, E2) ∞
      (fun κ => p1MobInv (p κ) (p1MobInv (q κ) (p1Mob (r κ) (pt i)))) κ := fun i =>
    p1nf4_cmdAt_mobInv hp (p1nf4_cmdAt_mobInv hq (p1nf4_cmdAt_mob hr contMDiffAt_const))
  refine ((hc 0).prodMk ((hc 1).prodMk (hc 2))).congr_of_eventuallyEq
    (Eventually.of_forall fun κ' => ?_)
  exact p1nf4TriOf_val (p κ') (q κ') (r κ')

end Tri

/-! ## 3. The triple of the normalizing Möbius map `M_c` -/

section Mc

open Classical in
/-- **The triple of `M_c`**: `(M_c e₀, M_c e₁, M_c e₂) = (e₀, −e₂, χ⁻¹ m(c))` for `c ≠ 1, i`; the
standard triple otherwise. -/
def p1nf4McT (c : ℂ) : p1Conf3 :=
  if h : c ≠ 1 ∧ c ≠ Complex.I then p1nf4TrOf (p1cfMcAut h.1 h.2) else p1Std

lemma p1nf4McT_eq {c : ℂ} (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) :
    p1nf4McT c = p1nf4TrOf (p1cfMcAut hc1 hcI) := by
  rw [p1nf4McT, dif_pos ⟨hc1, hcI⟩]

/-- **`M_{p1nf4McT c} = M_c`** for `c ≠ 1, i`. -/
theorem p1nf4_mob_mcT {c : ℂ} (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) (y : S2) :
    p1Mob (p1nf4McT c) y = nodeSa_mob c y := by
  rw [p1nf4McT_eq hc1 hcI, p1nf4_mob_trOf, p1cfMcAut_φ]

/-- **`M_{p1nf4McT c}⁻¹ = M_c⁻¹`** for `c ≠ 1, i`. -/
theorem p1nf4_mobInv_mcT {c : ℂ} (hc1 : c ≠ 1) (hcI : c ≠ Complex.I) (y : S2) :
    p1MobInv (p1nf4McT c) y = nodeSa_mobInv c y := by
  conv_lhs => rw [← nodeSa_mob_mobInv hc1 hcI y, ← p1nf4_mob_mcT hc1 hcI]
  exact p1MobInv_p1Mob _ _

lemma p1nf4McT_val {c : ℂ} (hc : ‖c‖ < 1) :
    ((p1nf4McT c : p1Conf3) : S2 × S2 × S2) =
      (pt 0, -pt 2, nodeU_chart.symm (p1tco_m c)) := by
  rw [p1nf4McT_eq (p1tco_ne_one hc) (p1tco_ne_I hc), p1nf4TrOf_val, p1cfMcAut_φ, p1cfMcAut_φ,
    p1cfMcAut_φ, p1cf_mob_pt0 (p1tco_ne_one hc), nodeSa_mob_pt1, p1cf_mob_pt2 (p1tco_ne_one hc)]

lemma contMDiff_p1nf4_chiSymm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ nodeU_chart.symm :=
  contMDiff_holChart_symm (-1) (by norm_num)

/-- **`c ↦ p1nf4McT c` is `C^∞`** on `|c| < 1`. -/
theorem contMDiffAt_p1nf4McT {c : ℂ} (hc : ‖c‖ < 1) :
    ContMDiffAt 𝓘(ℝ, ℂ) p1I3 ∞ p1nf4McT c := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hm : ContDiffAt ℝ ∞ p1tco_m c := by
    have hd : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (p1tco_ne_one hc).symm
    have hC : ContDiffAt ℂ ∞ (fun c : ℂ => -(1 + Complex.I) * c / (1 - c)) c :=
      ((contDiffAt_const.mul (contDiffAt_id (𝕜 := ℂ))).div
        (contDiffAt_const.sub (contDiffAt_id (𝕜 := ℂ))) hd)
    exact hC.restrict_scalars ℝ
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (fun c => nodeU_chart.symm (p1tco_m c)) c :=
    contMDiff_p1nf4_chiSymm.contMDiffAt.comp c hm.contMDiffAt
  have hv : ContMDiffAt 𝓘(ℝ, ℂ) p1I3 ∞
      (fun c : ℂ => ((pt 0 : S2), (-pt 2 : S2), nodeU_chart.symm (p1tco_m c))) c :=
    contMDiffAt_const.prodMk (contMDiffAt_const.prodMk h3)
  refine hv.congr_of_eventuallyEq ?_
  have ho : IsOpen {c : ℂ | ‖c‖ < 1} := isOpen_lt continuous_norm continuous_const
  filter_upwards [ho.mem_nhds hc] with c' hc'
  exact p1nf4McT_val hc'

end Mc

/-! ## 4. The domain map of the main regions -/

section Dom

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa]

/-- **`κ ↦ (e₀, P(κ), e₂)` is `C^∞`** at `κ` where `P` is `C^∞` and `P(κ) ≠ e₀, e₂`. -/
theorem contMDiffAt_p1nnConfT_comp {P : Pa → S2} {κ : Pa}
    (hP : ContMDiffAt 𝓘(ℝ, Pa) 𝓘(ℝ, E2) ∞ P κ) (h0 : P κ ≠ pt 0) (h2 : P κ ≠ pt 2) :
    ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ (fun κ => p1nnConfT (P κ)) κ := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hv : ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ (fun κ => ((pt 0 : S2), P κ, (pt 2 : S2))) κ :=
    contMDiffAt_const.prodMk (hP.prodMk contMDiffAt_const)
  refine hv.congr_of_eventuallyEq ?_
  have hc := hP.continuousAt
  filter_upwards [hc.eventually_ne h0, hc.eventually_ne h2] with κ' h0' h2'
  exact p1nnConfT_val h0' h2'

/-- **The triple of the domain map** `D = M_{c₂}⁻¹ ∘ μ_P⁻¹ ∘ M_{c₁}` of the main regions. -/
def p1nf4Dom (c₁ c₂ : ℂ) (P : S2) : p1Conf3 :=
  p1nf4TriOf (p1nf4McT c₂) (p1nnConfT P) (p1nf4McT c₁)

/-- **`M_{p1nf4Dom c₁ c₂ P} = M_{c₂}⁻¹ ∘ μ_P⁻¹ ∘ M_{c₁}`.** -/
theorem p1nf4_mob_dom {c₁ c₂ : ℂ} (h1 : ‖c₁‖ < 1) (h2 : ‖c₂‖ < 1) {P : S2} (hP0 : P ≠ pt 0)
    (hP2 : P ≠ pt 2) (y : S2) :
    p1Mob (p1nf4Dom c₁ c₂ P) y =
      nodeSa_mobInv c₂ (p1MobInv (p1nnConf P hP0 hP2) (nodeSa_mob c₁ y)) := by
  rw [p1nf4Dom, p1nf4_mob_triOf, p1nf4_mob_mcT (p1tco_ne_one h1) (p1tco_ne_I h1),
    p1nf4_mobInv_mcT (p1tco_ne_one h2) (p1tco_ne_I h2), p1nnConfT_eq hP0 hP2]

/-- **The domain map intertwines the normalizing maps**: `μ_P(M_{c₂}(D y)) = M_{c₁}(y)`. -/
theorem p1nf4_mu_mob_dom {c₁ c₂ : ℂ} (h1 : ‖c₁‖ < 1) (h2 : ‖c₂‖ < 1) {P : S2} (hP0 : P ≠ pt 0)
    (hP2 : P ≠ pt 2) (y : S2) :
    p1nnMu P hP0 hP2 (nodeSa_mob c₂ (p1Mob (p1nf4Dom c₁ c₂ P) y)) = nodeSa_mob c₁ y := by
  rw [p1nf4_mob_dom h1 h2 hP0 hP2, nodeSa_mob_mobInv (p1tco_ne_one h2) (p1tco_ne_I h2)]
  exact p1Mob_p1MobInv _ _

/-- **`κ ↦ p1nf4Dom (c₁ κ) (c₂ κ) (P κ)` is `C^∞`** at `κ` where `c₁, c₂, P` are `C^∞`,
`|c₁(κ)|, |c₂(κ)| < 1` and `P(κ) ≠ e₀, e₂`. -/
theorem contMDiffAt_p1nf4Dom {c₁ c₂ : Pa → ℂ} {P : Pa → S2} {κ : Pa}
    (hc₁ : ContMDiffAt 𝓘(ℝ, Pa) 𝓘(ℝ, ℂ) ∞ c₁ κ) (hc₂ : ContMDiffAt 𝓘(ℝ, Pa) 𝓘(ℝ, ℂ) ∞ c₂ κ)
    (hP : ContMDiffAt 𝓘(ℝ, Pa) 𝓘(ℝ, E2) ∞ P κ) (h1 : ‖c₁ κ‖ < 1) (h2 : ‖c₂ κ‖ < 1)
    (hP0 : P κ ≠ pt 0) (hP2 : P κ ≠ pt 2) :
    ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ (fun κ => p1nf4Dom (c₁ κ) (c₂ κ) (P κ)) κ := by
  exact contMDiffAt_p1nf4TriOf ((contMDiffAt_p1nf4McT h2).comp κ hc₂)
    (contMDiffAt_p1nnConfT_comp hP hP0 hP2) ((contMDiffAt_p1nf4McT h1).comp κ hc₁)

/-- **The hypothesis of `GWMemoir.P1NN83`** for the family `p(κ) = p1nf4Dom (c₁ κ) (c₂ κ) (P κ)`
on the open set `Λ = {|c₁| < 1, |c₂| < 1, P ≠ e₀, e₂}`, for `c₁, c₂, P` smooth. -/
theorem p1nf4_dom_hcf {c₁ c₂ : Pa → ℂ} {P : Pa → S2}
    (hc₁ : ContMDiff 𝓘(ℝ, Pa) 𝓘(ℝ, ℂ) ∞ c₁) (hc₂ : ContMDiff 𝓘(ℝ, Pa) 𝓘(ℝ, ℂ) ∞ c₂)
    (hP : ContMDiff 𝓘(ℝ, Pa) 𝓘(ℝ, E2) ∞ P) :
    IsOpen {κ | ‖c₁ κ‖ < 1 ∧ ‖c₂ κ‖ < 1 ∧ P κ ≠ pt 0 ∧ P κ ≠ pt 2} ∧
      ∀ κ ∈ {κ | ‖c₁ κ‖ < 1 ∧ ‖c₂ κ‖ < 1 ∧ P κ ≠ pt 0 ∧ P κ ≠ pt 2},
        ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ (fun κ => p1nf4Dom (c₁ κ) (c₂ κ) (P κ)) κ := by
  refine ⟨?_, fun κ hκ => contMDiffAt_p1nf4Dom hc₁.contMDiffAt hc₂.contMDiffAt hP.contMDiffAt
    hκ.1 hκ.2.1 hκ.2.2.1 hκ.2.2.2⟩
  exact (isOpen_lt (continuous_norm.comp hc₁.continuous) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp hc₂.continuous) continuous_const).inter
      ((isOpen_ne_fun hP.continuous continuous_const).inter
        (isOpen_ne_fun hP.continuous continuous_const)))

end Dom

/-! ## 5. Witness -/

/-- **Witness**: at `c₁ = c₂ = 0` and `P = e₁` the domain map is the identity, and the constant
data satisfy the hypotheses of `p1nf4_dom_hcf` at every point. -/
theorem p1nf4_dom_zero (y : S2) :
    p1Mob (p1nf4Dom 0 0 (pt 1)) y = y ∧
      (∀ κ : ℂ × E2, ‖(fun _ : ℂ × E2 => (0 : ℂ)) κ‖ < 1 ∧ ‖(fun _ : ℂ × E2 => (0 : ℂ)) κ‖ < 1 ∧
        (fun _ : ℂ × E2 => (pt 1 : S2)) κ ≠ pt 0 ∧ (fun _ : ℂ × E2 => (pt 1 : S2)) κ ≠ pt 2) := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by rw [norm_zero]; exact one_pos
  refine ⟨?_, fun _ => ⟨h0, h0, p1nn_pt01.symm, p1nn_pt12⟩⟩
  rw [p1nf4_mob_dom h0 h0 p1nn_pt01.symm p1nn_pt12]
  have e1 : p1nnConf (pt 1) p1nn_pt01.symm p1nn_pt12 = p1Std := by
    apply Subtype.ext; rfl
  rw [e1]
  have e2 : p1MobInv p1Std (nodeSa_mob 0 y) = nodeSa_mob 0 y := by
    conv_lhs => rw [← p1Mob_std (nodeSa_mob 0 y)]
    exact p1MobInv_p1Mob _ _
  rw [e2, nodeSa_mobInv_mob one_ne_zero.symm Complex.I_ne_zero.symm]

end GWMemoir
