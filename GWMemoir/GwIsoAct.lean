import GWMemoir.GwIsoAut
import GWMemoir.ReductionsRegularity

/-!
# The action of the isotropy group `ℤ/2` on the parameters, and its faithfulness

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the parameter space
(3.1), Definition 3.11, p. 69), at the stable map `u_e = gwIso_map om e k hδ` of
`GWMemoir.GwIsoAut`, whose automorphism group is `{1, R} ≅ ℤ/2`.  The domain is stable and
rigid (`Σ = ∅`, no parameter `v`), so the parameters are `(a, η)`: the gluing parameter `a` of
the nodal pair `{e₂, -e₂}` and a section `η` of `u*TQ = S² × E`.

* `gwIso_dom`: `ℤ/2` acting on `S²`, the generator by `R`; `gwIso_dom_autEquiv`: through the
  isomorphism `gwIso_map_autEquiv`, every automorphism of `u_e` acts on the domain as its image.
* `gwIso_parAct g (a, η) = (a, η ∘ g⁻¹)`: the action of Definition 3.11 (`η' ∘ g = η`), for any
  group acting on the domain.  `R` reads as the identity between the disc coordinates at `e₂` and
  `-e₂` (`gwIso_chi_R`), so it fixes `a`.  **`gwIso_parAction`**: a group action;
  `gwIso_parActL`: every `g` acts by a linear map, continuous in the product topology
  (`gwIso_parAct_continuous`).
* `gwIso_sec E`: the smooth sections with matching values `η(e₂) = η(-e₂)`.  They are of class
  `(k, δ)` at the nodal points and `H^k_loc` elsewhere for every `k` and `δ < 2π`
  (`gwIso_sec_regular`): they lie in every level `H^{3+m,δ_m}_c` of the memoir's scale.  The
  action preserves them (`gwIso_sec_act`).
* Non-degeneracy: **`gwIso_parAct_ne`**: the generator moves `(a, η_e)`, `η_e(y) = y₁ e`.
* **`gwIso_moves`**: every `g ≠ 1` moves some section of `gwIso_sec E`;
  `gwIso_not_separating`: these sections do not separate `e₂` from `-e₂`, so the hypothesis
  `hsep` of `isTangentFaithfulAt_of_separating` has no instance with `S` the domain.
  **`gwIso_isTangentFaithfulAt_of_moves`** asks only that every `g ≠ 1` move a section, and
  `gwIso_moves_of_separating` shows that the old hypotheses give the new one.
* **`gwIso_param_locallyFaithful`**: no `g ≠ 1` is the identity near any point of the
  parameters (product topology); `gwIso_linear_eq_of_eventually` gives the same for every
  topological vector space topology, e.g. that of `H^{3,δ₀}_c`.
* **`gwIso_witness`**: all of it at once on `(ℝ², ω₀)`.

## Readings

* `R` acts trivially on the gluing parameter `a`: on the domain deformations alone the action is
  not faithful (the `ℤ/2` of `M̄_{1,1}` at its boundary point).  Faithfulness comes from the
  sections `η`.
* What is not here: the uniformizer `Ψ : ℤ/2 ⋉ O → C` of Definition 3.9 with this action (the
  splicing core of the self-node, the glued maps `⊕_a exp_u(η)`, fullness and faithfulness of
  `Ψ`), the sc-structure of `H^{3,δ₀}_c` on `sphereNode`, and so `IsTangentFaithfulAt` and
  `IsLocallyFaithful` for `Ψ` itself.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory

/-! ## 1. The domain action -/

lemma gwIso_zmod2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma gwIso_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

lemma gwIso_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- `ℤ/2` acting on `S²`: `0` by the identity, `1` by `R`. -/
def gwIso_dom (g : Multiplicative (ZMod 2)) (y : S2) : S2 :=
  if Multiplicative.toAdd g = 0 then y else gwIso_R y

lemma gwIso_dom_cases (g : Multiplicative (ZMod 2)) :
    (g = 1 ∧ ∀ y, gwIso_dom g y = y) ∨ (g ≠ 1 ∧ ∀ y, gwIso_dom g y = gwIso_R y) := by
  rcases gwIso_zmod2 (Multiplicative.toAdd g) with h | h
  · refine Or.inl ⟨by rw [← ofAdd_toAdd g, h]; rfl, fun y => if_pos h⟩
  · refine Or.inr ⟨fun h1 => gwIso_one_ne_zero (h.symm.trans (by rw [h1]; rfl)),
      fun y => if_neg (h ▸ gwIso_one_ne_zero)⟩

/-- **The domain action** of `ℤ/2` on `S²`. -/
@[reducible] def gwIso_domAction : MulAction (Multiplicative (ZMod 2)) S2 where
  smul := gwIso_dom
  one_smul y := by change gwIso_dom 1 y = y; exact if_pos rfl
  mul_smul g h y := by
    change gwIso_dom (g * h) y = gwIso_dom g (gwIso_dom h y)
    rcases gwIso_zmod2 (Multiplicative.toAdd g) with hg | hg <;>
      rcases gwIso_zmod2 (Multiplicative.toAdd h) with hh | hh <;>
      simp only [gwIso_dom, toAdd_mul, hg, hh, add_zero, zero_add, gwIso_one_add_one,
        if_true, gwIso_one_ne_zero, if_false, gwIso_R_R]

attribute [local instance] gwIso_domAction

/-- **The action of the automorphism group of `u_e` on the domain**: through
`gwIso_map_autEquiv`, every automorphism `f` acts on `S²` as its image in `ℤ/2`. -/
theorem gwIso_dom_autEquiv {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (om : SymplecticForm E E) (e : E) (k : ℕ) {δ : ℝ}
    (hδ : δ < 2 * Real.pi) (f : StableMap.Iso (gwIso_map om e k hδ) (gwIso_map om e k hδ))
    (y : S2) : f.φ.φ y = gwIso_map_autEquiv om e k hδ (gwIso_isoMk f) • y := by
  rcases gwIso_map_aut_cases om e k hδ f with rfl | rfl
  · rw [gwIso_isoMk_refl, map_one, one_smul]; rfl
  · have hne : gwIso_map_autEquiv om e k hδ (gwIso_isoMk (gwIso_Rm om e k hδ)) ≠ 1 := by
      rw [Ne, MulEquiv.map_eq_one_iff]; exact (gwIso_map_isotropy om e k hδ).2
    rcases gwIso_dom_cases (gwIso_map_autEquiv om e k hδ (gwIso_isoMk (gwIso_Rm om e k hδ)))
      with h | h
    · exact absurd h.1 hne
    · exact (h.2 y).symm

/-! ## 2. The action on the parameters `(a, η)` (Definition 3.11) -/

section Par

variable {G : Type*} [Group G] {S : Type*} [MulAction G S]
  {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **`g ∗ (a, η) = (a, η ∘ g⁻¹)`** (Definition 3.11, `η' ∘ g = η`). -/
def gwIso_parAct (g : G) (p : ℂ × (S → E)) : ℂ × (S → E) := (p.1, fun y => p.2 (g⁻¹ • y))

/-- Every `g` acts linearly. -/
def gwIso_parActL (g : G) : (ℂ × (S → E)) →ₗ[ℝ] (ℂ × (S → E)) :=
  LinearMap.prodMap LinearMap.id (LinearMap.funLeft ℝ E fun y : S => g⁻¹ • y)

lemma gwIso_parActL_apply (g : G) (p : ℂ × (S → E)) : gwIso_parActL g p = gwIso_parAct g p :=
  rfl

/-- **The action of Definition 3.11 is a group action.** -/
@[reducible] def gwIso_parAction : MulAction G (ℂ × (S → E)) where
  smul := gwIso_parAct
  one_smul p := by
    change (p.1, fun y => p.2 ((1 : G)⁻¹ • y)) = p
    simp
  mul_smul g h p := by
    change (p.1, fun y => p.2 ((g * h)⁻¹ • y)) = (p.1, fun y => p.2 (h⁻¹ • g⁻¹ • y))
    simp [mul_inv_rev, mul_smul]

/-- Each `g` fixes the gluing parameter. -/
lemma gwIso_parAct_fst (g : G) (p : ℂ × (S → E)) : (gwIso_parAct g p).1 = p.1 := rfl

lemma gwIso_parAct_continuous [TopologicalSpace E] (g : G) :
    Continuous (gwIso_parAct (S := S) (E := E) g) :=
  continuous_fst.prodMk (continuous_pi fun _ => (continuous_apply _).comp continuous_snd)

end Par

/-! ## 3. The smooth sections with matching values -/

section Sec

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The smooth sections of `u*TQ = S² × E` with matching values at the nodal pair. -/
def gwIso_sec : Submodule ℝ (S2 → E) where
  carrier := {η | ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η ∧ η (pt 2) = η (-pt 2)}
  zero_mem' := ⟨contMDiff_const, rfl⟩
  add_mem' {η η'} h h' := ⟨h.1.add h'.1, by
    change η (pt 2) + η' (pt 2) = η (-pt 2) + η' (-pt 2)
    rw [h.2, h'.2]⟩
  smul_mem' c η h := ⟨(contDiff_const_smul c).contMDiff.comp h.1, by
    change c • η (pt 2) = c • η (-pt 2)
    rw [h.2]⟩

variable {E}

lemma gwIso_mem_sec_iff {η : S2 → E} :
    η ∈ gwIso_sec E ↔ ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η ∧ η (pt 2) = η (-pt 2) :=
  ⟨fun h => h, fun h => h⟩

/-- **The smooth matching sections lie in every level**: they are of class `(k, δ)` at the
nodal points and `H^k_loc` elsewhere, for every `k` and `δ < 2π`. -/
theorem gwIso_sec_regular {η : S2 → E} (hη : η ∈ gwIso_sec E) (k : ℕ) {δ : ℝ}
    (hδ : δ < 2 * Real.pi) :
    (∀ p ∈ sphereNode.nodes, ∀ x ∈ p, sphereNode.IsClassNear (E := E) k δ η x) ∧
      ∀ x, sphereNode.IsHlocNear (E := E) k η x := by
  rw [gwIso_mem_sec_iff] at hη
  refine ⟨fun p hp x hx => ?_, fun x => nodeSec_isHlocNear sphereNode S2_target hη.1 k x⟩
  rw [show p = s(pt 2, -pt 2) from hp] at hx
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  · exact gwIso_isClassNear hη.1 k hδ (-1) (by norm_num) _ (by simp [pt]) (by simp [pt])
      (by simp [pt])
  · exact gwIso_isClassNear hη.1 k hδ 1 (by norm_num) _ (by simp [pt]) (by simp [pt])
      (by simp [pt])

/-- **The action preserves the smooth matching sections.** -/
theorem gwIso_sec_act (g : Multiplicative (ZMod 2)) {η : S2 → E} (hη : η ∈ gwIso_sec E) :
    (fun y => η (g⁻¹ • y)) ∈ gwIso_sec E := by
  have hη' := gwIso_mem_sec_iff.1 hη
  rcases gwIso_dom_cases g⁻¹ with h | h
  · have : (fun y => η (g⁻¹ • y)) = η := funext fun y => congrArg η (h.2 y)
    rw [this]; exact hη
  · have : (fun y => η (g⁻¹ • y)) = η ∘ gwIso_R := funext fun y => congrArg η (h.2 y)
    rw [this]
    refine gwIso_mem_sec_iff.2 ⟨hη'.1.comp gwIso_R.contMDiff, ?_⟩
    change η (gwIso_R (pt 2)) = η (gwIso_R (-pt 2))
    rw [gwIso_R_pt2, gwIso_R_neg_pt2, hη'.2]

/-- The witness section `η_e(y) = y₁ e`. -/
def gwIso_eta (e : E) (y : S2) : E := (y : E3) 1 • e

lemma gwIso_eta_mem (e : E) : gwIso_eta e ∈ gwIso_sec E := by
  refine gwIso_mem_sec_iff.2 ⟨?_, by simp [gwIso_eta, pt]⟩
  have hL : ContDiff ℝ ∞ fun w : E3 => w 1 • e :=
    (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.smul contDiff_const
  exact hL.contMDiff.comp contMDiff_coe_sphere

/-- The generator `σ = ofAdd 1` of `ℤ/2`. -/
abbrev gwIso_σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

lemma gwIso_σ_ne_one : gwIso_σ ≠ 1 := fun h => gwIso_one_ne_zero (congrArg Multiplicative.toAdd h)

lemma gwIso_eta_moves {e : E} (he : e ≠ 0) : (fun y => gwIso_eta e (gwIso_σ⁻¹ • y)) ≠ gwIso_eta e :=
  fun h => by
    have h1 := congrFun h (pt 1)
    rcases gwIso_dom_cases gwIso_σ⁻¹ with hc | hc
    · exact gwIso_σ_ne_one (inv_eq_one.1 hc.1)
    · change gwIso_eta e (gwIso_dom gwIso_σ⁻¹ (pt 1)) = gwIso_eta e (pt 1) at h1
      rw [hc.2, gwIso_eta, gwIso_eta, gwIso_R_pt1] at h1
      have h2 : ((pt 1 : S2) : E3) 1 = 1 := by simp [pt]
      rw [h2, neg_one_smul, one_smul, neg_eq_iff_add_eq_zero, ← two_smul ℝ] at h1
      exact he ((smul_eq_zero.1 h1).resolve_left two_ne_zero)

/-- **Non-degeneracy**: the generator of `ℤ/2` moves the parameter `(a, η_e)` for `e ≠ 0`. -/
theorem gwIso_parAct_ne {e : E} (he : e ≠ 0) (a : ℂ) :
    gwIso_parAct gwIso_σ (a, gwIso_eta e) ≠ (a, gwIso_eta e) := fun h =>
  gwIso_eta_moves he (congrArg Prod.snd h)

/-- **Every `g ≠ 1` moves a smooth matching section**, for `E ≠ 0`. -/
theorem gwIso_moves [Nontrivial E] (g : Multiplicative (ZMod 2)) (hg : g ≠ 1) :
    ∃ η ∈ gwIso_sec E, (fun y => η (g⁻¹ • y)) ≠ η := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hσ : g = gwIso_σ := by
    rcases gwIso_zmod2 (Multiplicative.toAdd g) with h | h
    · exact absurd (by rw [← ofAdd_toAdd g, h]; rfl) hg
    · rw [← ofAdd_toAdd g, h]
  subst hσ
  exact ⟨gwIso_eta e, gwIso_eta_mem e, gwIso_eta_moves he⟩

/-- **The matching sections do not separate the nodal points `e₂`, `-e₂`.** -/
theorem gwIso_not_separating :
    ¬ ∀ x x' : S2, x ≠ x' → ∃ η ∈ gwIso_sec E, η x ≠ η x' := fun h => by
  obtain ⟨η, hη, hne⟩ := h (pt 2) (-pt 2) nodeSa_pt2_ne_neg
  exact hne (gwIso_mem_sec_iff.1 hη).2

end Sec

/-! ## 4. Local faithfulness on the parameters -/

/-- A linear map which is the identity near one point of a topological vector space is the
identity. -/
theorem gwIso_linear_eq_of_eventually {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V] (L : V →ₗ[ℝ] V) {p : V}
    (h : ∀ᶠ x in 𝓝 p, L x = x) (v : V) : L v = v := by
  have hc : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
    have hcont : Continuous fun t : ℝ => p + t • v :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using hcont.tendsto 0
  have hp : L p = p := h.self_of_nhds
  obtain ⟨t, ht, ht0⟩ :=
    (((hc.eventually h).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {t : ℝ | t ≠ 0} ∈ 𝓝[≠] (0 : ℝ))).exists
  rw [map_add, map_smul, hp] at ht
  exact smul_right_injective V ht0 (add_left_cancel ht)

/-- **Local faithfulness on the parameters**: if `g` is the identity near some `(a, η)` (product
topology), then `g = 1`. -/
theorem gwIso_param_locallyFaithful {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (g : Multiplicative (ZMod 2)) (p : ℂ × (S2 → E))
    (h : ∀ᶠ p' in 𝓝 p, gwIso_parAct g p' = p') : g = 1 := by
  by_contra hg
  obtain ⟨η, -, hne⟩ := gwIso_moves (E := E) g hg
  have := gwIso_linear_eq_of_eventually (gwIso_parActL g) h (0, η)
  exact hne (congrArg Prod.snd this)

/-! ## 5. Tangent-faithfulness from moving sections -/

section Tangent

universe u

variable {C : GroupoidalCategory.{u}} {Ψ : C.Uniformizer}

/-- **Tangent-faithfulness when every `g ≠ 1` moves a section**: the hypotheses of
`isTangentFaithfulAt_of_separating`, with "`G` acts faithfully and `E` separates points"
replaced by "every `g ≠ 1` moves some `η ∈ E`" (which the sections with matching values at the
nodal pairs satisfy, `gwIso_moves`). -/
theorem gwIso_isTangentFaithfulAt_of_moves {y : Ψ.P.SmoothLevel} {S W : Type*}
    [MulAction Ψ.G S] (E : Set (S → W))
    (hmove : ∀ g : Ψ.G, g ≠ 1 → ∃ η ∈ E, (fun x => η (g⁻¹ • x)) ≠ η)
    (hE : ∀ (g : Ψ.G), ∀ η ∈ E, (fun x => η (g⁻¹ • x)) ∈ E)
    (ι : (S → W) → Ψ.P.TangentSpace) (hι : ∀ η ∈ E, ι η ∈ Ψ.P.tangentFiber (Ψ.P.smoothIncl y 1))
    (hinj : InjOn ι E)
    (hequiv : ∀ g : Ψ.G, g • Ψ.P.smoothVal y = Ψ.P.smoothVal y → ∀ η ∈ E,
      Ψ.tangentSmul g (ι η) = ι fun x => η (g⁻¹ • x)) :
    IsTangentFaithfulAt Ψ y := by
  intro g hg hT
  by_contra h1
  obtain ⟨η, hηE, hne⟩ := hmove g h1
  exact hne (hinj (hE g η hηE) hηE ((hequiv g hg η hηE).symm.trans (hT _ (hι η hηE))))

/-- The hypotheses of `isTangentFaithfulAt_of_separating` give those of
`gwIso_isTangentFaithfulAt_of_moves`. -/
theorem gwIso_moves_of_separating {G S W : Type*} [Group G] [MulAction G S] [FaithfulSMul G S]
    (E : Set (S → W)) (hsep : ∀ x x' : S, x ≠ x' → ∃ η ∈ E, η x ≠ η x') (g : G) (hg : g ≠ 1) :
    ∃ η ∈ E, (fun x => η (g⁻¹ • x)) ≠ η := by
  obtain ⟨x, hx⟩ : ∃ x : S, g⁻¹ • x ≠ x := by
    by_contra h
    push Not at h
    exact hg (inv_eq_one.1 (eq_of_smul_eq_smul fun x => by rw [h x, one_smul]))
  obtain ⟨η, hη, hne⟩ := hsep _ _ hx
  exact ⟨η, hη, fun h => hne (congrFun h x)⟩

end Tangent

/-! ## 6. The witness on `(ℝ², ω₀)` -/

/-- **Witness**: on `(ℝ², ω₀)`, `u_e` with `e = e₀` is a non-constant stable map of class
`(3, 1)` with automorphism group `ℤ/2`, `Σ = ∅` is a stabilization, and the generator moves a
smooth matching section. -/
theorem gwIso_witness :
    ∃ α : StableMap omE2 1 3 1, (∃ x y, α.u x ≠ α.u y) ∧
      Nat.card (StableMap.Iso α α) = 2 ∧
      Nonempty ((gwGroupoid omE2 1 3 1).Isotropy α ≃* Multiplicative (ZMod 2)) ∧
      gwIso_IsStabilization α ∅ ∧
      ∃ η ∈ gwIso_sec E2, gwIso_parAct gwIso_σ ((0 : ℂ), η) ≠ (0, η) := by
  have hδ : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have he : (EuclideanSpace.single 0 1 : E2) ≠ 0 := by simp
  exact ⟨gwIso_map omE2 _ 3 hδ, ⟨_, _, gwIso_map_nonconst omE2 _ 3 hδ he⟩,
    gwIso_map_card omE2 _ 3 hδ, ⟨gwIso_map_autEquiv omE2 _ 3 hδ⟩,
    gwIso_stabilization omE2 _ 3 hδ, gwIso_eta _, gwIso_eta_mem _, gwIso_parAct_ne he 0⟩

end GWMemoir
