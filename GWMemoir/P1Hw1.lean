import GWMemoir.P1Hh6
import GWMemoir.P1Hk7

/-!
# Families of twists of two spheres, and the lift between two families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (p. 58),
Lemma 3.15 and Proposition 3.39 (pp. 73, 94).  At a point of a chart on the chain of three spheres
with one gluing parameter `b ≠ 0` and the other `0`, the domain has one node and the twist on it
depends on `b`.

* `P1hwTw T Λ ρ`: a family `T(κ)`, `κ ∈ Λ`, of twists of two spheres with one node, smooth in
  `(κ, y)` on each sphere, constant on the discs `|χ| ≤ ρ` at the node with a value which does not
  depend on `κ`; `P1hwTw.const`: one twist; `P1hwTw.comp`: change of the parameter;
* `p1hwG c c' cf κ y w = M_{c'(κ, y)}⁻¹ M_{c(κ, M_{cf κ} y)} w`: the change of the target between
  two families; `p1hwG_smooth`, `p1hwG_iff`, **`p1hw_near`**: it is a family of target maps for the
  general lift (`P1heNear`);
* **`p1hw_lift_hf`**: the lift near `a = 0` between two twisted maps on two spheres whose twists
  `T(l(s))`, `T'(l(s))` depend on the point `s` of the source;
* **`p1hw_hfC_smooth`**: the twist `C_a(y)` over `a ≠ 0` is smooth in `(a, y)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff glLength)

noncomputable section

namespace GWMemoir

/-! ## 1. Families of twists -/

section Fam

variable {Q R : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R]
  [NormedSpace ℝ R]

/-- **A family of twists of two spheres with one node**, smooth in the parameter and the point, for
the parameters in the open set `Λ`; constant on the discs `|χ| ≤ ρ` at the node, with a value which
does not depend on the parameter. -/
structure P1hwTw (T : Q → P1hdTw twoSpheres) (Λ : Set Q) (ρ : ℝ) : Prop where
  isOpen : IsOpen Λ
  main_smooth : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Q).prod 𝓘(ℝ, E2)) p1I3 ∞
    (fun q : Q × S2 => (T q.1).c (Sum.inl q.2 : S22)) (κ, y)
  ghost_smooth : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Q).prod 𝓘(ℝ, E2)) p1I3 ∞
    (fun q : Q × S2 => (T q.1).c (Sum.inr q.2 : S22)) (κ, y)
  flat : ∀ κ ∈ Λ, P1hfFlat (T κ) ρ
  node : ∃ c₀, ∀ κ ∈ Λ, (T κ).c (Sum.inl (pt 2)) = c₀

/-- One twist. -/
theorem P1hwTw.const {T : P1hdTw twoSpheres} {ρ : ℝ} (hT : P1hfFlat T ρ) :
    P1hwTw (fun _ : Q => T) univ ρ where
  isOpen := isOpen_univ
  main_smooth κ _ y := ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := fun z : S2 => T.c (Sum.inl z : S22))
    (f := fun q : Q × S2 => q.2) (κ, y) (p1hf_smooth_inl T _) contMDiffAt_snd
  ghost_smooth κ _ y := ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := fun z : S2 => T.c (Sum.inr z : S22))
    (f := fun q : Q × S2 => q.2) (κ, y) (p1hf_smooth_inr T _) contMDiffAt_snd
  flat _ _ := hT
  node := ⟨_, fun _ _ => rfl⟩

theorem P1hwTw.mono {T : Q → P1hdTw twoSpheres} {Λ Λ' : Set Q} {ρ ρ' : ℝ} (h : P1hwTw T Λ ρ)
    (hΛ : IsOpen Λ') (hs : Λ' ⊆ Λ) (h0 : 0 < ρ') (hle : ρ' ≤ ρ) : P1hwTw T Λ' ρ' where
  isOpen := hΛ
  main_smooth κ hκ := h.main_smooth κ (hs hκ)
  ghost_smooth κ hκ := h.ghost_smooth κ (hs hκ)
  flat κ hκ := (h.flat κ (hs hκ)).mono h0 hle
  node := let ⟨c₀, h⟩ := h.node; ⟨c₀, fun κ hκ => h κ (hs hκ)⟩

/-- Change of the parameter. -/
theorem P1hwTw.comp {T : Q → P1hdTw twoSpheres} {Λ : Set Q} {ρ : ℝ} (h : P1hwTw T Λ ρ)
    {φ : R → Q} (hφ : ContDiff ℝ ∞ φ) : P1hwTw (fun κ => T (φ κ)) (φ ⁻¹' Λ) ρ := by
  have hm : ∀ (κ : R) (y : S2), ContMDiffAt (𝓘(ℝ, R).prod 𝓘(ℝ, E2)) (𝓘(ℝ, Q).prod 𝓘(ℝ, E2)) ∞
      (fun q : R × S2 => ((φ q.1, q.2) : Q × S2)) (κ, y) := fun κ y =>
    (ContMDiffAt.comp (I' := 𝓘(ℝ, R)) (g := φ) (f := fun q : R × S2 => q.1) (κ, y)
      hφ.contMDiff.contMDiffAt contMDiffAt_fst).prodMk contMDiffAt_snd
  exact
    { isOpen := h.isOpen.preimage hφ.continuous
      main_smooth := fun κ hκ y => ContMDiffAt.comp (I' := 𝓘(ℝ, Q).prod 𝓘(ℝ, E2))
        (g := fun q : Q × S2 => (T q.1).c (Sum.inl q.2 : S22))
        (f := fun q : R × S2 => ((φ q.1, q.2) : Q × S2)) (κ, y) (h.main_smooth _ hκ y) (hm κ y)
      ghost_smooth := fun κ hκ y => ContMDiffAt.comp (I' := 𝓘(ℝ, Q).prod 𝓘(ℝ, E2))
        (g := fun q : Q × S2 => (T q.1).c (Sum.inr q.2 : S22))
        (f := fun q : R × S2 => ((φ q.1, q.2) : Q × S2)) (κ, y) (h.ghost_smooth _ hκ y) (hm κ y)
      flat := fun κ hκ => h.flat _ hκ
      node := let ⟨c₀, h⟩ := h.node; ⟨c₀, fun κ hκ => h _ hκ⟩ }

/-- The families are constant near the node, uniformly in the parameter. -/
lemma P1hwTw.near {T : Q → P1hdTw twoSpheres} {Λ : Set Q} {ρ : ℝ} (h : P1hwTw T Λ ρ) :
    ∃ c₀, ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ κ ∈ Λ,
      (T κ).c (Sum.inl y) = c₀ ∧ (T κ).c (Sum.inr y) = c₀ := by
  obtain ⟨c₀, h₀⟩ := h.node
  by_cases hne : Λ.Nonempty
  swap
  · exact ⟨c₀, .of_forall fun y κ hκ => absurd ⟨κ, hκ⟩ hne⟩
  obtain ⟨κ₁, hκ₁⟩ := hne
  refine ⟨c₀, ?_⟩
  have hU : (pt 2 : S2) ∈ {y : S2 | y ≠ -pt 2 ∧ ‖nodeU_chart y‖ < ρ} :=
    ⟨pt_ne_neg 2, by
      rw [← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm, norm_zero]; exact (h.flat _ hκ₁).pos⟩
  filter_upwards [(p1hf_isOpen_disc ρ).mem_nhds hU] with y hy κ hκ
  exact ⟨((h.flat κ hκ).main y hy.1 hy.2.le).trans (h₀ κ hκ),
    ((h.flat κ hκ).ghost y hy.1 hy.2.le).trans (h₀ κ hκ)⟩

/-! ## 2. The change of the target -/

/-- **The change of the target** between two families which depend on the parameter. -/
def p1hwG (c c' : Q → S2 → p1Conf3) (cf : Q → p1Conf3) (κ : Q) (y w : S2) : S2 :=
  p1MobInv (c' κ y) (p1Mob (c κ (p1Mob (cf κ) y)) w)

/-- **The relation with the target map `p1hwG` is the equality of the two twisted maps.** -/
theorem p1hwG_iff {c c' : Q → S2 → p1Conf3} {cf : Q → p1Conf3} {κ : Q} {y v w : S2} :
    v = p1hwG c c' cf κ y w ↔ p1Mob (c' κ y) v = p1Mob (c κ (p1Mob (cf κ) y)) w :=
  ⟨fun h => by rw [h, p1hwG, p1Mob_p1MobInv], fun h => by rw [p1hwG, ← h, p1MobInv_p1Mob]⟩

/-- **It is smooth in all variables.** -/
theorem p1hwG_smooth {c c' : Q → S2 → p1Conf3} {cf : Q → p1Conf3} {κ : Q}
    (hc : ∀ y, ContMDiffAt (𝓘(ℝ, Q).prod 𝓘(ℝ, E2)) p1I3 ∞ (fun q : Q × S2 => c q.1 q.2) (κ, y))
    (hc' : ∀ y, ContMDiffAt (𝓘(ℝ, Q).prod 𝓘(ℝ, E2)) p1I3 ∞ (fun q : Q × S2 => c' q.1 q.2) (κ, y))
    (hcf : ContMDiffAt 𝓘(ℝ, Q) p1I3 ∞ cf κ) (y w : S2) :
    ContMDiffAt (𝓘(ℝ, Q).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Q × S2 × S2 => p1hwG c c' cf q.1 q.2.1 q.2.2) (κ, y, w) := by
  have h1 : ContMDiffAt (𝓘(ℝ, Q).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, Q) ∞
      (fun q : Q × S2 × S2 => q.1) (κ, y, w) := contMDiffAt_fst
  have hy : ContMDiffAt (𝓘(ℝ, Q).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Q × S2 × S2 => q.2.1) (κ, y, w) := contMDiffAt_fst.comp (κ, y, w) contMDiffAt_snd
  have hw : ContMDiffAt (𝓘(ℝ, Q).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : Q × S2 × S2 => q.2.2) (κ, y, w) := contMDiffAt_snd.comp (κ, y, w) contMDiffAt_snd
  have hκ' : ContMDiffAt (𝓘(ℝ, Q).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) p1I3 ∞
      (fun q : Q × S2 × S2 => cf q.1) (κ, y, w) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, Q)) (κ, y, w) hcf contMDiffAt_fst
  have hD := p1hd_mob_smoothAt hκ' hy
  have hC : ContMDiffAt (𝓘(ℝ, Q).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) p1I3 ∞
      (fun q : Q × S2 × S2 => c q.1 (p1Mob (cf q.1) q.2.1)) (κ, y, w) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, Q).prod 𝓘(ℝ, E2)) (g := fun q : Q × S2 => c q.1 q.2)
      (f := fun q : Q × S2 × S2 => ((q.1, p1Mob (cf q.1) q.2.1) : Q × S2)) (κ, y, w)
      (hc _) (h1.prodMk hD)
  have hC' : ContMDiffAt (𝓘(ℝ, Q).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) p1I3 ∞
      (fun q : Q × S2 × S2 => c' q.1 q.2.1) (κ, y, w) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, Q).prod 𝓘(ℝ, E2)) (g := fun q : Q × S2 => c' q.1 q.2)
      (f := fun q : Q × S2 × S2 => ((q.1, q.2.1) : Q × S2)) (κ, y, w) (hc' _) (h1.prodMk hy)
  exact p1hd_mobInv_smoothAt hC' (p1hd_mob_smoothAt hC hw)

/-- **The change of the target between two families on two spheres with one node.**  `c, d` are the
families of the source on the two spheres, `c', d'` those of the target, constant near the node with
values `c₀`, `c₀'` which do not depend on the parameter; the domain maps `M_{cf κ}`, `M_{cg κ}` keep
the node at `κ₀`. -/
theorem p1hw_near {c d c' d' : Q → S2 → p1Conf3} {Λ : Set Q} (hΛ : IsOpen Λ)
    (hc : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Q).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun q : Q × S2 => c q.1 q.2) (κ, y))
    (hd : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Q).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun q : Q × S2 => d q.1 q.2) (κ, y))
    (hc' : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Q).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun q : Q × S2 => c' q.1 q.2) (κ, y))
    (hd' : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Q).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun q : Q × S2 => d' q.1 q.2) (κ, y)) {c₀ c₀' : p1Conf3}
    (hn : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ κ ∈ Λ, c κ y = c₀ ∧ d κ y = c₀)
    (hn' : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ κ ∈ Λ, c' κ y = c₀' ∧ d' κ y = c₀')
    {cf cg : Q → p1Conf3} (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Q) p1I3 ∞ cf κ)
    (hcg : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Q) p1I3 ∞ cg κ) {κ₀ : Q} (hκ₀ : κ₀ ∈ Λ)
    (hf : p1Mob (cf κ₀) (pt 2) = pt 2) (hg : p1Mob (cg κ₀) (pt 2) = pt 2) :
    ∃ Λ' : Set Q, Λ' ⊆ Λ ∧ κ₀ ∈ Λ' ∧
      P1heNear (p1Mob (p1hdMul (p1hdInv c₀') c₀)) (p1hwG c c' cf) (p1hwG d d' cg) Λ' := by
  obtain ⟨N₁, hN₁, h₁, e₁⟩ := p1he_ev_mob (hcf κ₀ hκ₀) hf hn
  obtain ⟨N₂, hN₂, h₂, e₂⟩ := p1he_ev_mob (hcg κ₀ hκ₀) hg hn
  refine ⟨Λ ∩ (N₁ ∩ N₂), inter_subset_left, ⟨hκ₀, h₁, h₂⟩, p1he_mob_smooth _,
    hΛ.inter (hN₁.inter hN₂),
    fun κ hκ => p1hwG_smooth (hc κ hκ.1) (hc' κ hκ.1) (hcf κ hκ.1),
    fun κ hκ => p1hwG_smooth (hd κ hκ.1) (hd' κ hκ.1) (hcg κ hκ.1), ?_⟩
  filter_upwards [e₁, e₂, hn'] with y a₁ a₂ a₃ κ hκ w
  constructor
  · rw [p1hwG, (a₁ κ hκ.2.1 κ hκ.1).1, (a₃ κ hκ.1).1, p1Mob_p1hdMul, p1Mob_p1hdInv]
  · rw [p1hwG, (a₂ κ hκ.2.2 κ hκ.1).2, (a₃ κ hκ.1).2, p1Mob_p1hdMul, p1Mob_p1hdInv]

end Fam

/-! ## 3. The lift -/

section Lift

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hGA : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B) (hσD : P1NSigDisc B)
  (hsB : ∀ j, B.s0 j = 1)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "ηB" => p1NEta hB δ h0 hmono hDB

/-- The relation over `a = 0` on a sphere, with the target map `p1hwG`. -/
lemma p1hw_map0 {R : Type} {c c' : R → S2 → p1Conf3} {T T' : P1hdTw twoSpheres}
    {cf : R → p1Conf3} {κ : R} {η η' : Section E2 twoSpheres} {i : S2 → S22} {y : S2}
    (e : ∀ y, c κ y = T.c (i y)) (e' : ∀ y, c' κ y = T'.c (i y)) :
    p1NPre p1NLoc η' (i y) = p1MobInv (c' κ y) (p1Mob (c κ (p1Mob (cf κ) y))
        (p1NPre p1NLoc η (i (p1Mob (cf κ) y)))) ↔
      p1hfMap0 T' η' (i y) = p1hfMap0 T η (i (p1Mob (cf κ) y)) := by
  rw [e, e']
  change _ ↔ p1Mob (T'.c (i y)) (p1NPre p1NLoc η' (i y)) =
    p1Mob (T.c (i (p1Mob (cf κ) y))) (p1NPre p1NLoc η (i (p1Mob (cf κ) y)))
  exact ⟨fun h => by rw [h, p1Mob_p1MobInv], fun h => by rw [← h, p1MobInv_p1Mob]⟩

set_option maxHeartbeats 1600000 in
-- the hypotheses of the lift for target maps depending on the parameter and the point are collected
include hGA hGC hσD hδ0 hδ hW hs1 hsB hβ in
/-- **The lift near `a = 0` between two families of twisted nodal maps**, with the twists `T(l(s))`
(source) and `T'(l(s))` (target), and general neck coefficients. -/
theorem p1hw_lift_hf {T T' : Q → P1hdTw twoSpheres} {Λq : Set Q} {ρ ρ' : ℝ} (HT : P1hwTw T Λq ρ)
    (HT' : P1hwTw T' Λq ρ')
    {w₀ : W} {bf k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ} {Vw : Set W}
    (HC : P1tc1Coef w₀ bf k1 k2 dp dm M Vw)
    {S : ScBanach} {Us : Set (S 0)} (hUs : IsOpen Us)
    {a : S 0 → ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) Us a)
    {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0} (hxs : IsScSmooth Us x)
    {P : S 0 → ℂ × W} (hPs : IsScSmooth (F := ScBanach.const (ℂ × W)) Us P)
    {l : S 0 → Q} (hls : IsScSmooth (F := ScBanach.const Q) Us l) (hlΛ : ∀ s ∈ Us, l s ∈ Λq)
    (hPb : ∀ s ∈ Us, bf (P s) = a s) (hPz : ∀ s ∈ Us, a s = 0 ↔ (P s).1 = 0)
    {s₀ : S 0} (hs₀ : s₀ ∈ Us) (hP₀ : P s₀ = ((0 : ℂ), w₀))
    (hpt : ∀ s ∈ Us, p1hfMap0 (T (l s)) (ηA (x s))
        (Sum.inl (p1Mob (p1ttCf k1 k2 dp (P s)) (pt 1))) =
      p1Mob ((T' (l s)).c (Sum.inl (pt 1))) (pt 1))
    (hadm₁ : ∀ s ∈ Us, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηA (x s)) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ)
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0} (hr₀' : x₀' ∈ N₂)
    (hrel : ∀ y, p1hfMap0 (T' (l s₀)) (ηB x₀') (Sum.inl y) =
      p1hfMap0 (T (l s₀)) (ηA (x s₀)) (Sum.inl (p1Mob (p1ttCf k1 k2 dp ((0 : ℂ), w₀)) y)))
    (hrelg : ∀ y, p1hfMap0 (T' (l s₀)) (ηB x₀') (Sum.inr y) =
      p1hfMap0 (T (l s₀)) (ηA (x s₀)) (Sum.inr (p1Mob (p1ttCg k1 k2 dm ((0 : ℂ), w₀)) y)))
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ Us ∧
      ∃ X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0, IsScSmooth V X ∧ X s₀ = x₀' ∧
        P1tc1NeckForm bf k1 k2 dp dm M Vw P V ∧
        ∀ s ∈ V, X s ∈ N₂ ∧ ‖(P s).1‖ < η₀ ∧ P s ∈ p1ttLa k1 k2 ∧
          sdnl_cZ (a s) = Complex.exp (2 * Real.pi * (dm (P s) - dp (P s))) * sdnl_cZ (P s).1 ∧
          (a s = 0 → ∀ y, p1hfMap0 (T' (l s)) (ηB (X s)) (Sum.inl y) =
              p1hfMap0 (T (l s)) (ηA (x s)) (Sum.inl (p1Mob (p1ttCf k1 k2 dp (P s)) y)) ∧
            p1hfMap0 (T' (l s)) (ηB (X s)) (Sum.inr y) =
              p1hfMap0 (T (l s)) (ηA (x s)) (Sum.inr (p1Mob (p1ttCg k1 k2 dm (P s)) y))) ∧
          (a s ≠ 0 →
            (∀ y, p1hfGl (T' (l s)) β (P s).1 (p1NPre p1NLoc (ηB (X s))) y =
              p1hfGl (T (l s)) β (a s) (p1NPre p1NLoc (ηA (x s)))
                (p1Mob (p1ttCf k1 k2 dp (P s)) y)) ∧
            ∀ y, p1Mob (p1ttCf k1 k2 dp (P s)) (p1ng1Inv (nodeSa_c (P s).1) y) =
              p1ng1Inv (nodeSa_c (a s)) (p1Mob (p1ttCg k1 k2 dm (P s)) y)) := by
  obtain ⟨hΛo, hcf, hcg⟩ := p1tt_families HC.k1_smooth HC.k2_smooth HC.dp_smooth HC.dm_smooth
  have hκ : ((0 : ℂ), w₀) ∈ p1ttLa k1 k2 := p1ttLa_zero rfl
  have f2 : p1Mob (p1ttCf k1 k2 dp ((0 : ℂ), w₀)) (pt 2) = pt 2 := p1tt_cf_zero_at rfl
  have g2 : p1Mob (p1ttCg k1 k2 dm ((0 : ℂ), w₀)) (pt 2) = pt 2 := by
    rw [p1tc1_cg_eq]; exact p1tt_cf_zero_at rfl
  -- the families over the product of the parameter spaces
  have S1 := HT.comp (R := (ℂ × W) × Q) (φ := Prod.snd) contDiff_snd
  have S2' := HT'.comp (R := (ℂ × W) × Q) (φ := Prod.snd) contDiff_snd
  obtain ⟨c₀, hn⟩ := S1.near
  obtain ⟨c₀', hn'⟩ := S2'.near
  set La : Set ((ℂ × W) × Q) := p1ttLa k1 k2 ×ˢ Λq with hLa
  have hLao : IsOpen La := hΛo.prod HT.isOpen
  have hsub : ∀ q ∈ La, q ∈ (Prod.snd : (ℂ × W) × Q → Q) ⁻¹' Λq := fun q hq => hq.2
  set κf : S 0 → (ℂ × W) × Q := fun s => (P s, l s) with hκf
  have hκ₀ : (((0 : ℂ), w₀), l s₀) ∈ La := ⟨hκ, hlΛ s₀ hs₀⟩
  set cf : (ℂ × W) × Q → p1Conf3 := fun q => p1ttCf k1 k2 dp q.1 with hcfd
  set cg : (ℂ × W) × Q → p1Conf3 := fun q => p1ttCg k1 k2 dm q.1 with hcgd
  obtain ⟨Λ', hΛ', hκ', HG⟩ := p1hw_near (c := fun q y => (T q.2).c (Sum.inl y : S22))
    (d := fun q y => (T q.2).c (Sum.inr y : S22)) (c' := fun q y => (T' q.2).c (Sum.inl y : S22))
    (d' := fun q y => (T' q.2).c (Sum.inr y : S22)) hLao
    (fun κ hκ => S1.main_smooth κ (hsub κ hκ)) (fun κ hκ => S1.ghost_smooth κ (hsub κ hκ))
    (fun κ hκ => S2'.main_smooth κ (hsub κ hκ)) (fun κ hκ => S2'.ghost_smooth κ (hsub κ hκ))
    (hn.mono fun y h κ hκ => h κ (hsub κ hκ)) (hn'.mono fun y h κ hκ => h κ (hsub κ hκ))
    (cf := cf) (cg := cg)
    (fun κ hκ => p1he_smooth_fst (hcf _ hκ.1)) (fun κ hκ => p1he_smooth_fst (hcg _ hκ.1)) hκ₀ f2 g2
  -- the discs
  have hρ := (HT.flat _ (hlΛ s₀ hs₀)).pos
  have hρ' := (HT'.flat _ (hlΛ s₀ hs₀)).pos
  obtain ⟨N₁, hN₁, h₁, r₁, hr₁, H₁⟩ := p1he_exists_radius (hcf _ hκ) f2 hρ
  obtain ⟨N₃, hN₃, h₃, r₂, hr₂, H₂⟩ := p1he_exists_radius (hcg _ hκ) g2 hρ
  obtain ⟨e₁, he₁, E₁⟩ := p1he_exists_thin hρ
  obtain ⟨e₂, he₂, E₂⟩ := p1he_exists_thin (lt_min hρ' (lt_min hr₁ hr₂))
  -- the smaller domain
  have hac : ContinuousOn (fun s => ‖a s‖) Us := has.isSc1.isSc0.continuousOn_base.norm
  have hPc : ContinuousOn P Us := hPs.isSc1.isSc0.continuousOn_base
  have ha₀ : a s₀ = 0 := (hPz s₀ hs₀).2 (by rw [hP₀])
  set U : Set (S 0) := (Us ∩ (fun s => ‖a s‖) ⁻¹' Iio e₁) ∩ (Us ∩ P ⁻¹' (N₁ ∩ N₃)) with hU
  have hUo : IsOpen U := (hac.isOpen_inter_preimage hUs isOpen_Iio).inter
    (hPc.isOpen_inter_preimage hUs (hN₁.inter hN₃))
  have hUU : U ⊆ Us := fun s hs => hs.1.1
  have hUd := p1nsi_isScDomain hUo
  have hs₀' : s₀ ∈ U := by
    refine ⟨⟨hs₀, ?_⟩, hs₀, ?_⟩
    · change ‖a s₀‖ < e₁; rw [ha₀, norm_zero]; exact he₁
    · change P s₀ ∈ N₁ ∩ N₃; rw [hP₀]; exact ⟨h₁, h₃⟩
  have hκs : κf s₀ = (((0 : ℂ), w₀), l s₀) := by rw [hκf]; simp only [hP₀]
  have hPsU := hPs.of_subset hUd hUU
  have hκfs : IsScSmooth (F := ScBanach.const ((ℂ × W) × Q)) U κf :=
    hPsU.scPair hUd (hls.of_subset hUd hUU)
  have q1 : ∀ s y v w, v = p1hwG (fun q y => (T q.2).c (Sum.inl y : S22))
      (fun q y => (T' q.2).c (Sum.inl y : S22)) cf (κf s) y w ↔
        p1Mob ((T' (l s)).c (Sum.inl y)) v =
          p1Mob ((T (l s)).c (Sum.inl (p1Mob (p1ttCf k1 k2 dp (P s)) y))) w :=
    fun s y v w => p1hwG_iff
  have q2 : ∀ s y v w, v = p1hwG (fun q y => (T q.2).c (Sum.inr y : S22))
      (fun q y => (T' q.2).c (Sum.inr y : S22)) cg (κf s) y w ↔
        p1Mob ((T' (l s)).c (Sum.inr y)) v =
          p1Mob ((T (l s)).c (Sum.inr (p1Mob (p1ttCg k1 k2 dm (P s)) y))) w :=
    fun s y v w => p1hwG_iff
  have k4 : κf s₀ ∈ Λ' := by rw [hκs]; exact hκ'
  obtain ⟨V, hVo, h0V, hVU, X, hX, hX0, hneck, hV⟩ := p1he_lift_core hA hD hGA hs1 hB hDB hGC hσD
    hsB hδ0 hδ hW hβ HG HC hUo (has.of_subset hUd hUU) (hxs.of_subset hUd hUU)
    hPsU (l := κf) hκfs (fun s hs => hPb s (hUU hs))
    (fun s hs => hPz s (hUU hs)) hs₀' hP₀ k4
    (fun s hs => ((q1 s _ _ _).2 (hpt s (hUU hs)).symm).symm)
    (fun s hs => hadm₁ s (hUU hs)) hN₂o
    hadm₂ hr₀' (fun y => (q1 s₀ _ _ _).2 (by rw [hP₀]; exact hrel y))
    (fun y => (q2 s₀ _ _ _).2 (by rw [hP₀]; exact hrelg y)) (lt_min hη₀ he₂)
  refine ⟨V, hVo, h0V, hVU.trans hUU, X, hX, hX0, hneck, fun s hs => ?_⟩
  obtain ⟨⟨b1, -⟩, b2, b3, b4, b5, b6⟩ := hV s hs
  refine ⟨b1, b2.trans_le (min_le_left _ _), b3, b4, fun h y => ?_, fun h => ?_⟩
  · exact ⟨(q1 s _ _ _).1 (b5 h y).1, (q2 s _ _ _).1 (b5 h y).2⟩
  · obtain ⟨c1, c2, c3⟩ := b6 h
    have hP : (P s).1 ≠ 0 := fun e => h ((hPz s (hUU (hVU hs))).2 e)
    have t1 := E₁ _ h (hVU hs).1.2
    have t2 := E₂ _ hP (b2.trans_le (min_le_right _ _))
    have q := (hVU hs).2.2
    have hl := hlΛ s (hUU (hVU hs))
    have d1 := fun y hy => (q1 s _ _ _).1 (c1 y hy)
    have d2 := fun y hy => (q2 s _ _ _).1 (c2 y hy)
    refine ⟨fun y => ?_, c3⟩
    unfold p1hfGl
    exact p1he_hf_rel hβ (HT.flat _ hl) (HT'.flat _ hl) t1 (t2.trans (min_le_left _ _))
      (t2.trans (min_le_right _ _))
      (fun y hy hr => H₁ _ q.1 y hy (hr.trans (min_le_left _ _)))
      (fun y hy hr => H₂ _ q.2 y hy (hr.trans (min_le_right _ _))) c3 d1 d2 y

end Lift

/-! ## 4. The twist over `a ≠ 0` as a smooth family -/

section Cut

variable {T : P1hdTw twoSpheres} {ρ : ℝ}

/-- **The twist `C_a(y)` is smooth in `(a, y)`**, `a ≠ 0`, where the neck is thinner than the discs
on which the twist is constant. -/
theorem p1hw_hfC_smooth (hT : P1hfFlat T ρ) {a : ℂ} (ha : a ≠ 0)
    (hσ : ∀ᶠ b in 𝓝 a, Real.exp (-Real.pi * glLength b) ≤ ρ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) p1I3 ∞ (fun q : ℂ × S2 => p1hfC T q.1 q.2) (a, y) := by
  have hfst : ContinuousAt (fun q : ℂ × S2 => q.1) (a, y) := continuousAt_fst
  have hsnd : ContinuousAt (fun q : ℂ × S2 => q.2) (a, y) := continuousAt_snd
  have hL : ∀ᶠ q : ℂ × S2 in 𝓝 (a, y), Real.exp (-Real.pi * glLength q.1) ≤ ρ :=
    hfst.eventually hσ
  have hρa := hσ.self_of_nhds
  by_cases h : y = -pt 2 ∨ ‖nodeSa_c a‖ / ρ < ‖nodeU_chart y‖
  · -- the first sphere
    obtain ⟨k, hk1, hk2⟩ : ∃ k, ‖nodeSa_c a‖ / ρ < k ∧ (y = -pt 2 ∨ k < ‖nodeU_chart y‖) := by
      rcases h with h | h
      · exact ⟨‖nodeSa_c a‖ / ρ + 1, by linarith, Or.inl h⟩
      · obtain ⟨k, h1, h2⟩ := exists_between h
        exact ⟨k, h1, Or.inr h2⟩
    have hcc : ContinuousAt (fun q : ℂ × S2 => ‖nodeSa_c q.1‖ / ρ) (a, y) :=
      ContinuousAt.comp (g := fun b : ℂ => ‖nodeSa_c b‖ / ρ) (f := fun q : ℂ × S2 => q.1)
        ((p1cs_contDiffAt_c ha).continuousAt.norm.div_const ρ) hfst
    have h1 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) p1I3 ∞
        (fun q : ℂ × S2 => T.c (Sum.inl q.2 : S22)) (a, y) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := fun z : S2 => T.c (Sum.inl z : S22))
        (f := fun q : ℂ × S2 => q.2) (a, y) (p1hf_smooth_inl T _) contMDiffAt_snd
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hL, hcc.eventually_lt_const hk1,
      hsnd.preimage_mem_nhds ((p1hf_isOpen_far k).mem_nhds hk2)] with q hq hq1 hq2
    exact p1hfC_main hT hq (hq2.imp id fun h => (hq1.trans h).le)
  · -- the second sphere
    have hy : y ≠ -pt 2 := fun e => h (Or.inl e)
    have h' : ‖nodeU_chart y‖ < ρ :=
      (not_lt.1 fun e => h (Or.inr e)).trans_lt (p1hf_c_div_lt hρa)
    have hK : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) p1I3 ∞ (fun q : ℂ × S2 => p1hk7K q.1)
        (a, y) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := p1hk7K) (f := fun q : ℂ × S2 => q.1) (a, y)
        (p1hk7K_smooth ha) contMDiffAt_fst
    have hM := p1hd_mob_smoothAt hK (contMDiffAt_snd (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, E2)) (n := ∞)
      (p := ((a, y) : ℂ × S2)))
    have h1 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) p1I3 ∞
        (fun q : ℂ × S2 => T.c (Sum.inr (p1Mob (p1hk7K q.1) q.2) : S22)) (a, y) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := fun z : S2 => T.c (Sum.inr z : S22))
        (f := fun q : ℂ × S2 => p1Mob (p1hk7K q.1) q.2) (a, y) (p1hf_smooth_inr T _) hM
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hsnd.preimage_mem_nhds ((p1hf_isOpen_disc ρ).mem_nhds ⟨hy, h'⟩)] with q hq2
    rw [p1hk7_mobK]
    exact p1hfC_ghost hT hq2.1 (le_of_lt hq2.2)

end Cut

end GWMemoir
