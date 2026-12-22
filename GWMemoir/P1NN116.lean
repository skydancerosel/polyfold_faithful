import GWMemoir.P1NN115

/-!
# Lifts of isomorphisms between two ghost-bubble charts across `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (p. 58) and
Proposition 3.39 (p. 94).

* `P1ng1Rad R`: the radius function of `GWMemoir.p1ng1_lift_two`;
* `P1ng1Lift.ob`: a lift relates the objects of the charts (`GWMemoir.P1ng1Ob`: the two relations
  of the iso criteria `GWMemoir.p1nn_iso_zero_iff`, `GWMemoir.p1nn_iso_ne_iff`), and these
  relations compose;
* **`p1ng1_isoLift`**: for `r ≤ R(c)`, `r' ≤ R(c')`, at every point of `N_s(c)` over `a = 0` in the
  overlap with `N_s(c')` there is a lift `P1nlIsoLift`, and at its image one in the other
  direction; **`p1ng1_scLocAt`**: so the transition is a local sc-diffeomorphism there.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir

section Ob

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hGC : GlueCharts A) (hσD : P1NSigDisc A)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **The radius function**: positive, and at every pair of points over `a = 0` in the balls of
radii `R(c)`, `R(c')` related by a moved point there are two lifts through an intermediate
centre, each with all of its data. -/
def P1ng1Rad (R : p1Conf3 → ℝ) : Prop :=
  (∀ c, 0 < R c) ∧
    ∀ (c c' : p1Conf3) (x₀ x₀' : EU 0) (Q : S2) (hQ0 : Q ≠ pt 0) (hQ2 : Q ≠ pt 2),
      ‖x₀‖ < R c → ‖x₀'‖ < R c' → P1ng1Rel0 hA hD c c' x₀ x₀' Q hQ0 hQ2 →
      ∀ N₂ : Set (EU 0), IsOpen N₂ → x₀' ∈ N₂ →
      ∃ (c₁ : p1Conf3) (x₁ : EU 0) (Q₁ Q₂ : S2)
        (h₁ : ℂ × ℂ → ℂ) (ρ₁ : ℝ) (Z₁ : E2 → ℂ) (v₁ : EU 0 → E2)
        (V₁ : Set (((ScBanach.const ℂ).prod EU) 0))
        (F₁ : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0)
        (h₂ : ℂ × ℂ → ℂ) (ρ₂ : ℝ) (Z₂ : E2 → ℂ) (v₂ : EU 0 → E2)
        (V₂ : Set (((ScBanach.const ℂ).prod EU) 0))
        (F₂ : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0),
        P1ng1Lift hA hD hGC hσD hβ c c₁ univ x₀ x₁ h₁ (nodeU_chart Q₁) ρ₁ Z₁ v₁ V₁ F₁ ∧
        P1ng1Lift hA hD hGC hσD hβ c₁ c' N₂ x₁ x₀' h₂ (nodeU_chart Q₂) ρ₂ Z₂ v₂ V₂ F₂

/-- **A radius function exists.** -/
theorem p1ng1_exists_rad (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi) {κw Dw : ℝ}
    (hW : P1ndtWt δ κw Dw) (hs1 : ∀ j, A.s0 j = 1) :
    ∃ R : p1Conf3 → ℝ, P1ng1Rad hA hD hGC hσD hβ R :=
  p1ng1_lift_two hA hD hGC hσD hδ0 hδ hW hs1 hβ

/-- **The relations of the iso criteria** between the points `q` of the chart at `c` and `q'` of
the chart at `c'`. -/
def P1ng1Ob (β : ℝ → ℝ) (c c' : p1Conf3) (q q' : ((ScBanach.const ℂ).prod EU) 0) : Prop :=
  (q.1 = 0 → q'.1 = 0 ∧ ∃ (Q : S2) (hQ0 : Q ≠ pt 0) (hQ2 : Q ≠ pt 2),
    P1ng1Rel0 hA hD c c' q.2 q'.2 Q hQ0 hQ2) ∧
  (q.1 ≠ 0 → q'.1 ≠ 0 ∧ ∃ (p : S2) (hp0 : p ≠ pt 0) (hp2 : p ≠ pt 2),
    p1nnMu p hp0 hp2 (nodeU_chart.symm (nodeSa_kappa (nodeSa_c q.1))) =
      nodeU_chart.symm (nodeSa_kappa (nodeSa_c q'.1)) ∧
    ∀ y, p1nnUSa (hA := hA) (hD := hD) c' β q'.1 q'.2 (p1nnMu p hp0 hp2 y) =
      p1nnUSa (hA := hA) (hD := hD) c β q.1 q.2 y)

variable {hA hD}

/-- **The relations compose.** -/
theorem P1ng1Ob.trans {c₁ c₂ c₃ : p1Conf3} {q₁ q₂ q₃ : ((ScBanach.const ℂ).prod EU) 0}
    (H : P1ng1Ob hA hD β c₁ c₂ q₁ q₂) (H' : P1ng1Ob hA hD β c₂ c₃ q₂ q₃) :
    P1ng1Ob hA hD β c₁ c₃ q₁ q₃ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h2, Q, a0, a2, K⟩ := H.1 h
    obtain ⟨h3, Q', b0, b2, K'⟩ := H'.1 h2
    exact ⟨h3, p1nnMu Q a0 a2 Q', p1ng1_mu_ne0 a0 a2 b0, p1ng1_mu_ne2 a0 a2 b2,
      fun y => by rw [K'.1, K.1, p1ng1_mu_comp a0 a2 b0 b2], fun y => by rw [K'.2, K.2]⟩
  · obtain ⟨h2, p, a0, a2, k, K⟩ := H.2 h
    obtain ⟨h3, p', b0, b2, k', K'⟩ := H'.2 h2
    refine ⟨h3, p1nnMu p' b0 b2 p, p1ng1_mu_ne0 b0 b2 a0, p1ng1_mu_ne2 b0 b2 a2, ?_, fun y => ?_⟩
    · rw [← p1ng1_mu_comp b0 b2 a0 a2, k, k']
    · rw [← p1ng1_mu_comp b0 b2 a0 a2, K', K]

variable {hGC hσD hβ}

/-- **A lift relates the objects.** -/
theorem P1ng1Lift.ob {c c' : p1Conf3} {N₂ : Set (EU 0)} {x₀ x₀' : EU 0}
    {h : ℂ × ℂ → ℂ} {z₀ : ℂ} {ρ : ℝ} {Z : E2 → ℂ} {v : EU 0 → E2}
    {V : Set (((ScBanach.const ℂ).prod EU) 0)}
    {F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0}
    (L : P1ng1Lift hA hD hGC hσD hβ c c' N₂ x₀ x₀' h z₀ ρ Z v V F)
    {q : ((ScBanach.const ℂ).prod EU) 0} (hq : q ∈ V) : P1ng1Ob hA hD β c c' q (F q) := by
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · obtain ⟨a, x⟩ := q
    obtain rfl : a = 0 := ha
    obtain ⟨h1, h2, h3, h4⟩ := L.rel0 hq
    exact ⟨h1, _, h2, h3, h4⟩
  · have ha' : (F q).1 ≠ 0 := fun e => ha ((L.zero_iff q hq).2 e)
    have hF1 := L.fst q hq
    have hκ := L.memD q hq
    have ha'' : (p1nexPar Z v q).1 ≠ 0 := by rw [← hF1]; exact ha'
    obtain ⟨hP0, hP2, -⟩ := p1nf4_P_ne (κ := p1nexPar Z v q) hκ.2.2.2.2.1 hκ.2.2.2.2.2
    have hpar : sdnl_cZ q.1 = h (sdnl_cZ (p1nexPar Z v q).1, Z (p1nexPar Z v q).2) := by
      rw [L.par_eq q hq, hF1]; rfl
    have h4 : ‖sdnl_cZ (p1nexPar Z v q).1‖ < 1 / 4 := by
      rw [sdnl_cZ_eq ha'', ← hF1]
      exact nodeSa_norm_c_lt ha' ((L.fst_lt q hq).trans_le (saA1_le_half hGC))
    refine ⟨ha', p1nf4P h Z (p1nexPar Z v q), hP0, hP2, ?_, fun y => ?_⟩
    · have h1 := p1ng1_mu_kappa L.inv hκ ha'' h4 hP0 hP2
      rw [← hpar, sdnl_cZ_eq ha, sdnl_cZ_eq ha'', ← hF1] at h1
      exact h1
    · have h1 := p1ng1_USa_of_rel hκ ha'' ha hpar (x := q.2) (x' := (F q).2) (c := c) (c' := c')
        (β := β) (fun y => by rw [← hF1]; exact L.rel_ne q hq ha y) hP0 hP2 y
      rw [← hF1] at h1
      exact h1

end Ob

/-! ## 2. The lifts between the charts -/

section Pair

variable {c c' : p1Conf3} {r r' : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h' : P1NFRad hA δ h0 hmono hD c' r') (hS' : P1NPSig hA δ h0 hmono hD r')
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
  (hN' : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h' ⊆ ⋃ i, Ob i)

local notation "Φ₁" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φ₂" => p1nstN s h' hS' h1 hN' (haut := haut)

/-- **The lift of isomorphisms near a point over `a = 0`.** -/
theorem p1ng1_isoLift {R : p1Conf3 → ℝ} (hR : P1ng1Rad hA hD hG hσ hβ R) (hr : r ≤ R c)
    (hr' : r' ≤ R c') {q₀ : (Φ₁).O} {q₀' : (Φ₂).O} (hq : q₀.down.1.1 = 0)
    (hiso : Nonempty (StableMap.Iso ((Φ₁).obj q₀).1 ((Φ₂).obj q₀').1)) :
    P1nlIsoLift Φ₁ Φ₂ q₀ := by
  have hm := (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 q₀.down.2
  have hm' := (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 q₀'.down.2
  obtain ⟨f⟩ := id hiso
  have hq' : q₀'.down.1.1 = 0 := (p1nn_iso_zero_iff_zero s h h' q₀.down q₀'.down f).1 hq
  obtain ⟨Q, hQ0, hQ2, hrel⟩ := (p1nn_iso_zero_iff s h h' q₀.down q₀'.down hq hq').1 hiso
  have hrel0 : P1ng1Rel0 hA hD c c' q₀.down.1.2 q₀'.down.1.2 Q hQ0 hQ2 :=
    ⟨fun y => hrel (Sum.inl y), fun y => hrel (Sum.inr y)⟩
  obtain ⟨c₁, x₁, Q₁, Q₂, h₁, ρ₁, Z₁, v₁, V₁, F₁, h₂, ρ₂, Z₂, v₂, V₂, F₂, L₁, L₂⟩ :=
    hR.2 c c' _ _ Q hQ0 hQ2 (hm.2.2.trans_le hr) (hm'.2.2.trans_le hr') hrel0
      {x | ‖x‖ < r'} (isOpen_lt continuous_norm continuous_const) hm'.2.2
  set V := V₁ ∩ F₁ ⁻¹' V₂ with hV
  have hVo : IsOpen V := (L₁.smooth 0).continuousOn_base.isOpen_inter_preimage L₁.isOpen L₂.isOpen
  have hq0 : q₀.down.1 = ((0 : ℂ), q₀.down.1.2) := Prod.ext hq rfl
  have hq₀V : q₀.down.1 ∈ V := by
    rw [hq0]
    refine ⟨L₁.mem, ?_⟩
    change F₁ ((0 : ℂ), q₀.down.1.2) ∈ V₂
    rw [L₁.base]; exact L₂.mem
  have hFs : IsScSmooth V (F₂ ∘ F₁) :=
    IsScSmooth.comp (p1nsi_isScDomain hVo) (p1nsi_isScDomain L₂.isOpen) L₂.smooth
      (IsScSmooth.of_subset (p1nsi_isScDomain hVo) inter_subset_left L₁.smooth) fun q hq => hq.2
  have hO : ∀ q ∈ V, F₂ (F₁ q) ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r' := fun q hq =>
    (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).2
      ⟨L₂.fst_lt _ hq.2, L₂.proj _ hq.2, L₂.snd_mem _ hq.2⟩
  have hob : ∀ q ∈ V, P1ng1Ob hA hD β c c' q (F₂ (F₁ q)) := fun q hq =>
    (L₁.ob hq.1).trans (L₂.ob hq.2)
  have hval : ∀ q : (Φ₁).O, q.down.1 ∈ V →
      (p1ng1G s h hS h' hS' h1 hN hN' q₀' (F₂ ∘ F₁) q).down.1 = F₂ (F₁ q.down.1) := fun q hq =>
    p1ng1G_val s h hS h' hS' h1 hN hN' (hO _ hq)
  refine p1nl_isoLift_of_rel s h hS h' hS' h1 hN hN' (U := {q : (Φ₁).O | q.down.1 ∈ V})
    (hVo.preimage (continuous_subtype_val.comp continuous_uliftDown)) hq₀V
    (p1ng1_isScSmoothOn s h hS h' hS' h1 hN hN' q₀' hVo hFs fun x hx _ => hO x hx)
    (fun q hq ha => ?_) (fun q hq ha => ?_)
  · rw [hval q hq]
    obtain ⟨k1, Q', a0, a2, K⟩ := (hob _ hq).1 ha
    refine ⟨k1, Q', a0, a2, fun y => ?_⟩
    rcases y with y | y
    · exact K.1 y
    · exact K.2 y
  · rw [hval q hq]
    exact (hob _ hq).2 ha

/-- **The transition is a local sc-diffeomorphism at the points over `a = 0`.** -/
theorem p1ng1_scLocAt {R : p1Conf3 → ℝ} (hR : P1ng1Rad hA hD hG hσ hβ R) (hr : r ≤ R c)
    (hr' : r' ≤ R c') [Nonempty (Φ₂).O] [Subsingleton (Φ₁).G] [Subsingleton (Φ₂).G]
    {q₀ : (Φ₁).O} (hq₀ : q₀ ∈ p1nstV Φ₁ Φ₂) (hq : q₀.down.1.1 = 0) :
    P1nstScLocAt Φ₁ Φ₂ q₀ := by
  obtain ⟨q₀', hiso⟩ := hq₀
  have e : q₀' = p1nstTau Φ₁ Φ₂ q₀ := by
    obtain ⟨f⟩ := id hiso
    exact p1nstTau_eq_of_iso f
  subst e
  obtain ⟨f⟩ := id hiso
  have hq' : (p1nstTau Φ₁ Φ₂ q₀).down.1.1 = 0 :=
    (p1nn_iso_zero_iff_zero s h h' q₀.down (p1nstTau Φ₁ Φ₂ q₀).down f).1 hq
  exact p1nl_scLocAt_of_isoLift
    (p1ng1_isoLift s h hS h' hS' h1 hN hN' hR hr hr' hq hiso)
    (p1ng1_isoLift s h' hS' h hS h1 hN' hN hR hr' hr hq' ⟨f.symm⟩)

end Pair

end GWMemoir
