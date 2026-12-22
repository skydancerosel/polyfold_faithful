import GWMemoir.P1NN117

/-!
# The transition between two ghost-bubble charts in terms of the lifts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (p. 58) and
Proposition 3.39 (p. 94).

Two lifts `L₁` (from `c` to `c₁`) and `L₂` (from `c₁` to `c'`) as in `GWMemoir.p1ng1_lift_NN`
compose on `V₁ ∩ F₁⁻¹(V₂)`:

* **`p1ng1_tau_eq`**: there the transition `τ` of the charts is `F₂ ∘ F₁`;
* **`P1ng1Lift.comp_rel_ne`**: `⊕_{a′} exp(η′) = g ∘ ⊕_a exp(η) ∘ D₁ ∘ D₂` for `a ≠ 0`, with
  `g = M_{c'}⁻¹ ∘ M_c`;
* **`P1ng1Lift.comp_rel_zero`**: `exp(η′) = g ∘ exp(η) ∘ (D₁ D₂ ⊔ id)` for `a = 0`;
* **`P1ng1Lift.comp_conj`**: `(D₁ D₂) ∘ I_{c(a′)} = I_{c(a)} ∘ (C₁ C₂)` for `a ≠ 0`, and `C₁ C₂`
  is the identity for `a = 0` (`P1ng1Lift.comp_ghost_zero`);
* **`p1ng1_transition_NN`**: all of this near every point over `a = 0` of the overlap of two
  ghost-bubble charts of a family.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

/-- The changes of target compose. -/
lemma p1ng1Tg_comp (c c₁ c' : p1Conf3) (y : S2) :
    p1ng1Tg c₁ c' (p1ng1Tg c c₁ y) = p1ng1Tg c c' y := by
  rw [p1ng1Tg, p1ng1Tg, p1Mob_p1MobInv]; rfl

section Comp

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hGC : GlueCharts A} {hσD : P1NSigDisc A} {β : ℝ → ℝ} {hβ : IsCutoff β}

set_option hygiene false in
local notation "EU" => p1NEuSc hA δ h0 hmono hD
set_option hygiene false in
local notation "ηe" => p1NEta hA δ h0 hmono hD

variable {c c₁ c' : p1Conf3} {N₁ N₂ : Set (EU 0)} {x₀ x₁ x₁' x₀' : EU 0}
  {h₁ : ℂ × ℂ → ℂ} {z₁ : ℂ} {ρ₁ : ℝ} {Z₁ : E2 → ℂ} {v₁ : EU 0 → E2}
  {V₁ : Set (((ScBanach.const ℂ).prod EU) 0)}
  {F₁ : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0}
  {h₂ : ℂ × ℂ → ℂ} {z₂ : ℂ} {ρ₂ : ℝ} {Z₂ : E2 → ℂ} {v₂ : EU 0 → E2}
  {V₂ : Set (((ScBanach.const ℂ).prod EU) 0)}
  {F₂ : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0}
  (L₁ : P1ng1Lift hA hD hGC hσD hβ c c₁ N₁ x₀ x₁ h₁ z₁ ρ₁ Z₁ v₁ V₁ F₁)
  (L₂ : P1ng1Lift hA hD hGC hσD hβ c₁ c' N₂ x₁' x₀' h₂ z₂ ρ₂ Z₂ v₂ V₂ F₂)

include L₁ L₂

/-- The domain of the composite is open and the composite is sc-smooth. -/
theorem P1ng1Lift.comp_smooth : IsOpen (V₁ ∩ F₁ ⁻¹' V₂) ∧ IsScSmooth (V₁ ∩ F₁ ⁻¹' V₂) (F₂ ∘ F₁) := by
  have hVo : IsOpen (V₁ ∩ F₁ ⁻¹' V₂) :=
    (L₁.smooth 0).continuousOn_base.isOpen_inter_preimage L₁.isOpen L₂.isOpen
  exact ⟨hVo, IsScSmooth.comp (p1nsi_isScDomain hVo) (p1nsi_isScDomain L₂.isOpen) L₂.smooth
    (IsScSmooth.of_subset (p1nsi_isScDomain hVo) inter_subset_left L₁.smooth) fun q hq => hq.2⟩

/-- The two parameter maps are sc-smooth on the domain of the composite. -/
theorem P1ng1Lift.comp_par_smooth :
    IsScSmooth (F := ScBanach.const (ℂ × E2)) (V₁ ∩ F₁ ⁻¹' V₂) (p1nexPar Z₁ v₁) ∧
      IsScSmooth (F := ScBanach.const (ℂ × E2)) (V₁ ∩ F₁ ⁻¹' V₂)
        (fun q => p1nexPar Z₂ v₂ (F₁ q)) := by
  have hVo := (L₁.comp_smooth L₂).1
  exact ⟨IsScSmooth.of_subset (p1nsi_isScDomain hVo) inter_subset_left L₁.par_smooth,
    IsScSmooth.comp (p1nsi_isScDomain hVo) (p1nsi_isScDomain L₂.isOpen) L₂.par_smooth
      (IsScSmooth.of_subset (p1nsi_isScDomain hVo) inter_subset_left L₁.smooth) fun q hq => hq.2⟩

/-- **The relation of the glued maps**, `a ≠ 0`. -/
theorem P1ng1Lift.comp_rel_ne {q : ((ScBanach.const ℂ).prod EU) 0} (hq : q ∈ V₁ ∩ F₁ ⁻¹' V₂)
    (ha : q.1 ≠ 0) (y : S2) :
    p1NGl β (F₂ (F₁ q)).1 (p1NPre p1NLoc (ηe (F₂ (F₁ q)).2)) y =
      p1ng1Tg c c' (p1NGl β q.1 (p1NPre p1NLoc (ηe q.2))
        (p1Mob (p1nf4Cf h₁ Z₁ (p1nexPar Z₁ v₁ q))
          (p1Mob (p1nf4Cf h₂ Z₂ (p1nexPar Z₂ v₂ (F₁ q))) y))) := by
  have ha' : (F₁ q).1 ≠ 0 := fun e => ha ((L₁.zero_iff q hq.1).2 e)
  rw [L₂.rel_ne _ hq.2 ha', L₁.rel_ne _ hq.1 ha, p1ng1Tg_comp]

/-- **The relation over `a = 0`** on the main and the ghost sphere. -/
theorem P1ng1Lift.comp_rel_zero {q : ((ScBanach.const ℂ).prod EU) 0} (hq : q ∈ V₁ ∩ F₁ ⁻¹' V₂)
    (ha : q.1 = 0) (y : S2) :
    p1NPre p1NLoc (ηe (F₂ (F₁ q)).2) (Sum.inl y) =
      p1ng1Tg c c' (p1NPre p1NLoc (ηe q.2)
        (Sum.inl (p1Mob (p1nf4Cf h₁ Z₁ (p1nexPar Z₁ v₁ q))
          (p1Mob (p1nf4Cf h₂ Z₂ (p1nexPar Z₂ v₂ (F₁ q))) y)))) ∧
    p1NPre p1NLoc (ηe (F₂ (F₁ q)).2) (Sum.inr y) =
      p1ng1Tg c c' (p1NPre p1NLoc (ηe q.2) (Sum.inr y)) := by
  have ha' : (F₁ q).1 = 0 := (L₁.zero_iff q hq.1).1 ha
  rw [L₂.rel_zero_main _ hq.2 ha', L₁.rel_zero_main _ hq.1 ha, L₂.rel_zero_ghost _ hq.2 ha',
    L₁.rel_zero_ghost _ hq.1 ha, p1ng1Tg_comp, p1ng1Tg_comp]
  exact ⟨rfl, rfl⟩

/-- **The main and the ghost domain maps correspond**, `a ≠ 0`. -/
theorem P1ng1Lift.comp_conj {q : ((ScBanach.const ℂ).prod EU) 0} (hq : q ∈ V₁ ∩ F₁ ⁻¹' V₂)
    (ha : q.1 ≠ 0) (y : S2) :
    p1Mob (p1nf4Cf h₁ Z₁ (p1nexPar Z₁ v₁ q)) (p1Mob (p1nf4Cf h₂ Z₂ (p1nexPar Z₂ v₂ (F₁ q)))
        (nodeSaMfd_mob 0 (sdnl_cZ (F₂ (F₁ q)).1) 1 0 y)) =
      nodeSaMfd_mob 0 (sdnl_cZ q.1) 1 0 (p1Mob (p1ng1Cg h₁ Z₁ (p1nexPar Z₁ v₁ q))
        (p1Mob (p1ng1Cg h₂ Z₂ (p1nexPar Z₂ v₂ (F₁ q))) y)) := by
  have ha' : (F₁ q).1 ≠ 0 := fun e => ha ((L₁.zero_iff q hq.1).2 e)
  rw [L₂.conj _ hq.2 ha', L₁.conj _ hq.1 ha]

/-- **The ghost domain map is the identity over `a = 0`.** -/
theorem P1ng1Lift.comp_ghost_zero {q : ((ScBanach.const ℂ).prod EU) 0}
    (hq : q ∈ V₁ ∩ F₁ ⁻¹' V₂) (ha : q.1 = 0) (y : S2) :
    p1Mob (p1ng1Cg h₁ Z₁ (p1nexPar Z₁ v₁ q))
      (p1Mob (p1ng1Cg h₂ Z₂ (p1nexPar Z₂ v₂ (F₁ q))) y) = y := by
  rw [L₂.ghost_zero _ hq.2 ((L₁.zero_iff q hq.1).1 ha), L₁.ghost_zero _ hq.1 ha]

end Comp

/-! ## 2. The transition -/

section Tau

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

local notation "EUD" => p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN

/-- **The transition is the composite of the two lifts** on `V₁ ∩ F₁⁻¹(V₂)`. -/
theorem p1ng1_tau_eq {s : Fin 3} {j j' : Fin nN} {c₁ : p1Conf3} {N₁ : Set (EUD 0)}
    {x₀ x₁ x₁' x₀' : EUD 0}
    {h₁ : ℂ × ℂ → ℂ} {z₁ : ℂ} {ρ₁ : ℝ} {Z₁ : E2 → ℂ} {v₁ : EUD 0 → E2}
    {V₁ : Set (((ScBanach.const ℂ).prod EUD) 0)}
    {F₁ : ((ScBanach.const ℂ).prod EUD) 0 → ((ScBanach.const ℂ).prod EUD) 0}
    {h₂ : ℂ × ℂ → ℂ} {z₂ : ℂ} {ρ₂ : ℝ} {Z₂ : E2 → ℂ} {v₂ : EUD 0 → E2}
    {V₂ : Set (((ScBanach.const ℂ).prod EUD) 0)}
    {F₂ : ((ScBanach.const ℂ).prod EUD) 0 → ((ScBanach.const ℂ).prod EUD) 0}
    (L₁ : P1ng1Lift D.hA D.hDN D.hG D.hσ isCutoff_stdCutoff (D.cN s j) c₁ N₁ x₀ x₁ h₁ z₁ ρ₁ Z₁ v₁
      V₁ F₁)
    (L₂ : P1ng1Lift D.hA D.hDN D.hG D.hσ isCutoff_stdCutoff c₁ (D.cN s j') {x | ‖x‖ < D.rN s j'}
      x₁' x₀' h₂ z₂ ρ₂ Z₂ v₂ V₂ F₂)
    {q : (p1g2Psi D (.N s j)).O} (hq : q.down.1 ∈ V₁ ∩ F₁ ⁻¹' V₂) :
    q ∈ p1nstV (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) ∧
      (p1nstTau (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) q).down.1 = F₂ (F₁ q.down.1) := by
  haveI := p1g2_hG D (.N s j')
  have hO : F₂ (F₁ q.down.1) ∈ p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      isCutoff_stdCutoff (D.rN s j') :=
    (mem_p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff).2
      ⟨L₂.fst_lt _ hq.2, L₂.proj _ hq.2, L₂.snd_mem _ hq.2⟩
  have hob := (L₁.ob hq.1).trans (L₂.ob hq.2)
  set q' : (p1g2Psi D (.N s j')).O := ULift.up ⟨_, hO⟩ with hq'
  have hiso : Nonempty (StableMap.Iso ((p1g2Psi D (.N s j)).obj q).1
      ((p1g2Psi D (.N s j')).obj q').1) := by
    by_cases ha : q.down.1.1 = 0
    · obtain ⟨ha', Q, a0, a2, K⟩ := hob.1 ha
      refine (p1nn_iso_zero_iff s (D.hRN s j) (D.hRN s j') q.down q'.down ha ha').2
        ⟨Q, a0, a2, fun y => ?_⟩
      rcases y with y | y
      · exact K.1 y
      · exact K.2 y
    · obtain ⟨ha', K⟩ := hob.2 ha
      exact (p1nn_iso_ne_iff s (D.hRN s j) (D.hRN s j') q.down q'.down ha ha').2 K
  obtain ⟨f⟩ := id hiso
  refine ⟨⟨q', hiso⟩, ?_⟩
  have e : q' = p1nstTau (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) q := p1nstTau_eq_of_iso f
  rw [← e]

/-- **The transition near a point over `a = 0`, with the lifts.**  At every point `q₀` over
`a = 0` of the overlap of `N_{s,j}` and `N_{s,j'}` there are two lifts, `q₀` lies in the domain of
their composite, and the transition is the composite there.  The relations of the glued maps, the
domain maps and the parameter maps are `P1ng1Lift.comp_rel_ne`, `comp_rel_zero`, `comp_conj`,
`comp_ghost_zero` and `comp_par_smooth`. -/
theorem p1ng1_transition_NN {R : p1Conf3 → ℝ} (hR : P1ng1RadD D R)
    (hr : ∀ s j, D.rN s j ≤ R (D.cN s j)) {s : Fin 3} {j j' : Fin nN}
    {q₀ : (p1g2Psi D (.N s j)).O}
    (hq₀ : q₀ ∈ p1nstV (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j'))) (ha : q₀.down.1.1 = 0) :
    ∃ (c₁ : p1Conf3) (x₁ x₀' : EUD 0) (Q₁ Q₂ : S2)
      (h₁ : ℂ × ℂ → ℂ) (ρ₁ : ℝ) (Z₁ : E2 → ℂ) (v₁ : EUD 0 → E2)
      (V₁ : Set (((ScBanach.const ℂ).prod EUD) 0))
      (F₁ : ((ScBanach.const ℂ).prod EUD) 0 → ((ScBanach.const ℂ).prod EUD) 0)
      (h₂ : ℂ × ℂ → ℂ) (ρ₂ : ℝ) (Z₂ : E2 → ℂ) (v₂ : EUD 0 → E2)
      (V₂ : Set (((ScBanach.const ℂ).prod EUD) 0))
      (F₂ : ((ScBanach.const ℂ).prod EUD) 0 → ((ScBanach.const ℂ).prod EUD) 0),
      P1ng1Lift D.hA D.hDN D.hG D.hσ isCutoff_stdCutoff (D.cN s j) c₁ univ q₀.down.1.2 x₁ h₁
        (nodeU_chart Q₁) ρ₁ Z₁ v₁ V₁ F₁ ∧
      P1ng1Lift D.hA D.hDN D.hG D.hσ isCutoff_stdCutoff c₁ (D.cN s j') {x | ‖x‖ < D.rN s j'}
        x₁ x₀' h₂ (nodeU_chart Q₂) ρ₂ Z₂ v₂ V₂ F₂ ∧
      IsOpen (V₁ ∩ F₁ ⁻¹' V₂) ∧ q₀.down.1 ∈ V₁ ∩ F₁ ⁻¹' V₂ ∧
      ∀ q : (p1g2Psi D (.N s j)).O, q.down.1 ∈ V₁ ∩ F₁ ⁻¹' V₂ →
        q ∈ p1nstV (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) ∧
        (p1nstTau (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) q).down.1 = F₂ (F₁ q.down.1) := by
  obtain ⟨q₀', hiso⟩ := hq₀
  obtain ⟨-, c₁, x₁, Q₁, Q₂, h₁, ρ₁, Z₁, v₁, V₁, F₁, h₂, ρ₂, Z₂, v₂, V₂, F₂, L₁, L₂⟩ :=
    p1ng1_lift_NN D hR hr ha hiso
  refine ⟨c₁, x₁, _, Q₁, Q₂, h₁, ρ₁, Z₁, v₁, V₁, F₁, h₂, ρ₂, Z₂, v₂, V₂, F₂, L₁, L₂,
    (L₁.comp_smooth L₂).1, ?_, fun q hq => p1ng1_tau_eq D L₁ L₂ hq⟩
  have hq0 : q₀.down.1 = ((0 : ℂ), q₀.down.1.2) := Prod.ext ha rfl
  rw [hq0]
  refine ⟨L₁.mem, ?_⟩
  change F₁ ((0 : ℂ), q₀.down.1.2) ∈ V₂
  rw [L₁.base]; exact L₂.mem

end Tau

end GWMemoir
