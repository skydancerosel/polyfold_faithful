import GWMemoir.P1Hw5
import GWMemoir.P1NCa19
import GWMemoir.P1He9
import GWMemoir.P1Hk5

/-!
# One node with one marked point on the main sphere: normal form, twist families, relation

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73) and
Proposition 3.39.  At a point of a chart on the chain of three spheres with `a₁ ≠ 0 = a₂` the first
two spheres are glued to the main sphere, and the domain is the one of a chart at a nodal centre
with two marked points on the ghost sphere.

* **`p1hw_nf_C10`**: the normal form of the objects with `a₁ ≠ 0` of a chart on the chain;
* `P1hwFm c d Λ`: two families `c(κ, y)`, `d(κ, y)` on the main and on the ghost sphere, smooth in
  `(κ, y)` and constant near the node with a common value which does not depend on `κ`;
  `p1hw_fm_cut`: the family of the chain near `a₁ ≠ 0`, in the coordinate of its first sphere;
* `P1hwRel T T' W W' a a' f DB DC`: the relation of two twisted maps near one node and of their
  twisted glued maps by the domain maps `DB`, `DC`; `P1hwRel.iso`: it gives an isomorphism;
* **`p1hw_ncRel`**: the relation `P1heNcRel` with the target maps `p1hwG` is the relation of the
  twisted maps, near the base point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The objects with `a₁ ≠ 0` on the chain -/

section C

variable {C : NTChart chain3 ntCentre3} (hL : C.L = p1NLoc) {D : P1hhDat} (h : P1hhOK C D)
  {ρ : ℝ} (hA : P1hhFlat D.A ρ) (q : p1hhO C isCutoff_stdCutoff D)

include hL in
/-- **The normal form of the objects with `a₁ ≠ 0` of a chart on the chain of three spheres.** -/
theorem p1hw_nf_C10 (h₁ : q.1.1.1 ≠ 0)
    (hσ : ∀ a : ℂ, a ≠ 0 → ‖a‖ < D.s → Real.exp (-Real.pi * glLength a) ≤ ρ) :
    P1hkNF (fun x => p1Mob ((p1hwT10 hA q.1.1.1).c x)
        (P1ncPair (p1nc1V q.1.1.1 q.1.2) (p1nc1U q.1.2) (nodeSa_c q.1.1.1) x))
      (p1hfGl (p1hwT10 hA q.1.1.1) stdCutoff q.1.1.2
        (P1ncPair (p1nc1V q.1.1.1 q.1.2) (p1nc1U q.1.2) (nodeSa_c q.1.1.1)))
      q.1.1.2 D.lab (p1hhObj h q) := by
  have t₁ := hσ _ h₁ (p1hh_lt₁ q)
  rw [p1nc1_pair_eq, p1hwT10_eq hA t₁]
  have hu : p1hhU C q.1.2 = p1ccUx q.1.2 := p1hw_U_eq hL _
  by_cases h₂ : q.1.1.2 = 0
  · refine ⟨fun _ => ?_, fun h' => absurd h₂ h'⟩
    have key : ∀ (α : StableMap omS2 5 3 (C.δ 0)), α = p1hhObj10 h q h₁ →
        ∀ hs, ∃ (hz : P1NMarkAdm fun i => p1ncZ (D.lab i)) (f : (p1NDomM _ hz).Iso
          (α.forgetMarked (p1cdLab D.lab) hs).dom), ∀ y : S22,
          (α.forgetMarked (p1cdLab D.lab) hs).u (f.φ y) =
            p1Mob ((p1hhT10 hA t₁).c y) (p1cgGl10 (p1ccUx q.1.2) stdCutoff q.1.1.1 y) := by
      rintro _ rfl hs
      have hm : ∀ i, p1ncZ (D.lab i) = p1cdZ10 (nodeSa_c q.1.1.1) (p1cdLab D.lab i) := fun i => by
        rw [p1cdLab_apply]
        generalize D.lab i = j
        fin_cases j <;> rfl
      have hz := p1ncZ_adm D.lab.surjective
      refine ⟨hz, ⟨Diffeomorph.refl _ _ _, ?_, ?_, ?_⟩, fun y => ?_⟩
      · exact (NodalSurface.Iso.refl (p1NDomM _ hz)).holo
      · exact hm
      · exact (NodalSurface.Iso.refl (p1NDomM _ hz)).nodes
      · rw [← hu]; rfl
    exact key _ (p1hhObj5_of_10 h q h₁ h₂) (p1hhObj5_forget h q D.lab)
  · refine ⟨fun h' => absurd h' h₂, fun _ => ?_⟩
    have key : ∀ (α : StableMap omS2 5 3 (C.δ 0)), α = p1hhObj11 h q h₁ h₂ →
        ∀ hs, ∃ (hQ : Injective fun i => p1ncQ q.1.1.2 (D.lab i)) (f : (p1nmSph _ hQ).Iso
          (α.forgetMarked (p1cdLab D.lab) hs).dom), ∀ y : S2,
          (α.forgetMarked (p1cdLab D.lab) hs).u (f.φ y) =
            p1hfGl (p1hhT10 hA t₁) stdCutoff q.1.1.2
              (p1cgGl10 (p1ccUx q.1.2) stdCutoff q.1.1.1) y := by
      rintro _ rfl hs
      have hm : ∀ i, p1ncQ q.1.1.2 (D.lab i) =
          p1cdW (nodeSa_c q.1.1.1) (nodeSa_c q.1.1.2) (p1cdLab D.lab i) := fun i => by
        rw [p1cdLab_apply, p1cdW, p1cdV_lab]
        obtain ⟨p1, p2⟩ := p1cc_V_eq (c := nodeSa_c q.1.1.2)
        generalize D.lab i = j
        fin_cases j
        · exact p1.symm
        · exact p2.symm
        · exact nodeSa_chi_symm_one.symm
      have hinj := (p1cdW_injective (p1cdPar_c h₁ (p1hh_half₁ q))
        (p1cdPar_c h₂ (p1hh_half₂ q))).comp (p1cdLab D.lab).injective
      have hQ : Injective fun i => p1ncQ q.1.1.2 (D.lab i) := fun i j e =>
        hinj ((hm i).symm.trans (Eq.trans e (hm j)))
      refine ⟨hQ, ⟨Diffeomorph.refl _ _ _, ?_, hm, ?_⟩, fun y => ?_⟩
      · exact (NodalSurface.Iso.refl (p1nmSph _ hQ)).holo
      · exact (NodalSurface.Iso.refl (p1nmSph _ hQ)).nodes
      · rw [← hu]; rfl
    exact key _ (p1hhObj5_of_11 h q h₁ h₂) (p1hhObj5_forget h q D.lab)

end C

/-! ## 2. Two families near one node -/

section Fm

variable {Q R : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R]
  [NormedSpace ℝ R]

/-- **Two families near one node**: `c(κ, y)` on the main and `d(κ, y)` on the ghost sphere, smooth
in `(κ, y)` for `κ` in the open set `Λ`, constant near the node with one common value which does not
depend on `κ`. -/
structure P1hwFm (c d : Q → S2 → p1Conf3) (Λ : Set Q) : Prop where
  isOpen : IsOpen Λ
  main_smooth : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Q).prod 𝓘(ℝ, E2)) p1I3 ∞
    (fun q : Q × S2 => c q.1 q.2) (κ, y)
  ghost_smooth : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Q).prod 𝓘(ℝ, E2)) p1I3 ∞
    (fun q : Q × S2 => d q.1 q.2) (κ, y)
  near : ∃ c₀, ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ κ ∈ Λ, c κ y = c₀ ∧ d κ y = c₀

/-- One twist of two spheres. -/
theorem P1hwFm.const (T : P1hdTw twoSpheres) :
    P1hwFm (fun (_ : Q) y => T.c (Sum.inl y : S22)) (fun _ y => T.c (Sum.inr y : S22)) univ := by
  obtain ⟨ρ, hT⟩ := p1hf_exists_flat T
  have H := P1hwTw.const (Q := Q) hT
  exact ⟨isOpen_univ, H.main_smooth, H.ghost_smooth, H.near⟩

/-- Change of the parameter. -/
theorem P1hwFm.comp {c d : Q → S2 → p1Conf3} {Λ : Set Q} (h : P1hwFm c d Λ) {φ : R → Q}
    (hφ : ContDiff ℝ ∞ φ) : P1hwFm (fun κ => c (φ κ)) (fun κ => d (φ κ)) (φ ⁻¹' Λ) := by
  have hm : ∀ (κ : R) (y : S2), ContMDiffAt (𝓘(ℝ, R).prod 𝓘(ℝ, E2)) (𝓘(ℝ, Q).prod 𝓘(ℝ, E2)) ∞
      (fun q : R × S2 => ((φ q.1, q.2) : Q × S2)) (κ, y) := fun κ y =>
    (ContMDiffAt.comp (I' := 𝓘(ℝ, R)) (g := φ) (f := fun q : R × S2 => q.1) (κ, y)
      hφ.contMDiff.contMDiffAt contMDiffAt_fst).prodMk contMDiffAt_snd
  exact
    { isOpen := h.isOpen.preimage hφ.continuous
      main_smooth := fun κ hκ y => ContMDiffAt.comp (I' := 𝓘(ℝ, Q).prod 𝓘(ℝ, E2))
        (g := fun q : Q × S2 => c q.1 q.2)
        (f := fun q : R × S2 => ((φ q.1, q.2) : Q × S2)) (κ, y) (h.main_smooth _ hκ y) (hm κ y)
      ghost_smooth := fun κ hκ y => ContMDiffAt.comp (I' := 𝓘(ℝ, Q).prod 𝓘(ℝ, E2))
        (g := fun q : Q × S2 => d q.1 q.2)
        (f := fun q : R × S2 => ((φ q.1, q.2) : Q × S2)) (κ, y) (h.ghost_smooth _ hκ y) (hm κ y)
      near := let ⟨c₀, h⟩ := h.near; ⟨c₀, h.mono fun _ h κ hκ => h _ hκ⟩ }

/-- A smaller set of parameters. -/
theorem P1hwFm.mono {c d : Q → S2 → p1Conf3} {Λ Λ' : Set Q} (h : P1hwFm c d Λ) (hΛ : IsOpen Λ')
    (hs : Λ' ⊆ Λ) : P1hwFm c d Λ' where
  isOpen := hΛ
  main_smooth κ hκ := h.main_smooth κ (hs hκ)
  ghost_smooth κ hκ := h.ghost_smooth κ (hs hκ)
  near := let ⟨c₀, h⟩ := h.near; ⟨c₀, h.mono fun _ h κ hκ => h κ (hs hκ)⟩

/-- For one parameter the family on the main sphere is smooth. -/
theorem P1hwFm.slice {c d : Q → S2 → p1Conf3} {Λ : Set Q} (h : P1hwFm c d Λ) {κ : Q}
    (hκ : κ ∈ Λ) : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ (c κ) := fun y =>
  ContMDiffAt.comp (I' := 𝓘(ℝ, Q).prod 𝓘(ℝ, E2)) (g := fun q : Q × S2 => c q.1 q.2)
    (f := fun y : S2 => ((κ, y) : Q × S2)) y (h.main_smooth κ hκ y)
    (contMDiffAt_const.prodMk contMDiffAt_id)

/-- **The family of the chain near `a₁ ≠ 0`**, in the coordinate of the first sphere. -/
theorem p1hw_fm_cut {A : P1hdTw chain3.X} {ρ σ : ℝ} (hA : P1hhFlat A ρ)
    (hσ : ∀ a : ℂ, a ≠ 0 → ‖a‖ < σ → Real.exp (-Real.pi * glLength a) ≤ ρ) {b : ℂ}
    (hb : b ∈ p1hwL σ) : ∃ Λ, b ∈ Λ ∧ Λ ⊆ p1hwL σ ∧
      P1hwFm (fun a y => p1hfC (p1hhT1 A) a y) (fun _ y => p1hhCmp A 2 y) Λ := by
  have hcb := p1hh_norm_c_pos b
  have hcc : ContinuousAt (fun a : ℂ => ‖nodeSa_c a‖) b :=
    (p1cs_contDiffAt_c hb.1.1).continuousAt.norm
  obtain ⟨N, hN, hNo, hbN⟩ := _root_.mem_nhds_iff.1
    (hcc.eventually (lt_mem_nhds (by linarith : ‖nodeSa_c b‖ / 2 < ‖nodeSa_c b‖)))
  have hLo := p1hw_isOpen_L σ
  refine ⟨p1hwL σ ∩ N, ⟨hb, hbN⟩, inter_subset_left, hLo.inter hNo, fun a ha y => ?_,
    fun a ha y => ?_, ?_⟩
  · exact p1hw_hfC_smooth hA.fst ha.1.1.1 (Filter.eventually_of_mem (hLo.mem_nhds ha.1)
      fun b hb => p1hw_thin_L hσ hb) y
  · exact ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := p1hhCmp A 2) (f := fun q : ℂ × S2 => q.2)
      (a, y) (p1hhCmp_smooth A 2 _) contMDiffAt_snd
  · obtain ⟨c₀, h1, h2⟩ := p1hh_node1 A
    refine ⟨c₀, ?_⟩
    -- the discs at the node, in the coordinate of the middle sphere
    obtain ⟨r, hr, H⟩ := p1hf_exists_disc h1
    set r' : ℝ := min r 1 * (‖nodeSa_c b‖ / 2) with hr'
    have hr'0 : 0 < min ρ r' := lt_min hA.pos (mul_pos (lt_min hr one_pos) (by linarith))
    have hU : (pt 2 : S2) ∈ {y : S2 | y ≠ -pt 2 ∧ ‖nodeU_chart y‖ < min ρ r'} :=
      ⟨pt_ne_neg 2, by rw [p1he_chi_pt2, norm_zero]; exact hr'0⟩
    filter_upwards [h2, (p1hf_isOpen_disc _).mem_nhds hU] with y hy hy' a ha
    refine ⟨?_, hy⟩
    have hca := p1hh_norm_c_pos a
    obtain ⟨w, rfl⟩ := p1nc1Sc_surj (nodeSa_c a) y
    rw [p1nc1Sc_a] at hy' ⊢
    have hw : w ≠ -pt 2 := fun e => hy'.1 (by rw [e, p1cgSc_neg])
    have hn := p1hh_norm_Sc a hw
    have h3 := hy'.2
    rw [hn] at h3
    have e1 : p1hfC (p1hhT1 A) a (p1cgSc a w) = p1hhC10 A a (Sum.inl w) := rfl
    rw [e1, p1hhC10_near hA hw (h3.le.trans (min_le_left _ _))]
    refine H w hw ?_
    have h4 := h3.trans_le (min_le_right _ _)
    have h5 : ‖nodeSa_c b‖ / 2 < ‖nodeSa_c a‖ := hN ha.2
    have h6 : ‖nodeSa_c a‖ * ‖nodeU_chart w‖ < ‖nodeSa_c a‖ * min r 1 := by
      refine h4.trans_le ?_
      rw [hr', mul_comm]
      exact mul_le_mul_of_nonneg_right h5.le (lt_min hr one_pos).le
    exact (lt_of_mul_lt_mul_left h6 hca.le).le.trans (min_le_left _ _)

end Fm

/-! ## 3. The relation of the twisted maps -/

section Rel

/-- **The relation of two twisted maps near one node and of their twisted glued maps**, with the
domain maps `DB` of the main and `DC` of the ghost sphere. -/
structure P1hwRel (T T' : P1hdTw twoSpheres) (W W' : twoSpheres.S → S2) (a a' : ℂ)
    (f DB DC : p1Conf3) : Prop where
  zero : a = 0 ↔ a' = 0
  B0 : p1Mob DB (pt 0) = pt 0
  C0 : p1Mob DC (pt 0) = p1Mob f (pt 0)
  C1 : p1Mob DC (pt 1) = p1Mob f (pt 1)
  rel_zero : a = 0 → p1Mob DB (pt 2) = pt 2 ∧ p1Mob DC (pt 2) = pt 2 ∧
    (∀ y, p1Mob (T'.c (Sum.inl y : S22)) (W' (Sum.inl y : S22)) =
      p1Mob (T.c (Sum.inl (p1Mob DB y) : S22)) (W (Sum.inl (p1Mob DB y) : S22))) ∧
    ∀ y, p1Mob (T'.c (Sum.inr y : S22)) (W' (Sum.inr y : S22)) =
      p1Mob (T.c (Sum.inr (p1Mob DC y) : S22)) (W (Sum.inr (p1Mob DC y) : S22))
  rel_ne : a ≠ 0 → (∀ y, p1hfGl T' stdCutoff a' W' y = p1hfGl T stdCutoff a W (p1Mob DB y)) ∧
    ∀ y, p1Mob DB (p1ng1Inv (nodeSa_c a') y) = p1ng1Inv (nodeSa_c a) (p1Mob DC y)

variable {T T' : P1hdTw twoSpheres} {W W' W'' : twoSpheres.S → S2} {a a' : ℂ} {f DB DC : p1Conf3}

/-- The new map may be replaced by one with the same map over `a' = 0` and the same glued map. -/
theorem P1hwRel.congr (H : P1hwRel T T' W W' a a' f DB DC) (h0 : a' = 0 → W'' = W')
    (h1 : a' ≠ 0 → ∀ y, p1NGl stdCutoff a' W'' y = p1NGl stdCutoff a' W' y) :
    P1hwRel T T' W W'' a a' f DB DC where
  zero := H.zero
  B0 := H.B0
  C0 := H.C0
  C1 := H.C1
  rel_zero h := by rw [h0 (H.zero.1 h)]; exact H.rel_zero h
  rel_ne h := by
    refine ⟨fun y => Eq.trans ?_ ((H.rel_ne h).1 y), (H.rel_ne h).2⟩
    exact congrArg (p1Mob (p1hfC T' a' y)) (h1 (fun h' => h (H.zero.2 h')) y)

/-- **The relation gives an isomorphism** of the objects in normal form. -/
theorem P1hwRel.iso (H : P1hwRel T T' W W' a a' f DB DC) {l l' : Fin 3 → Fin 3}
    (hl : P1ncLab f l l') {d : ℝ} {α α' : StableMap omS2 3 3 d}
    (Hα : P1hkNF (fun x => p1Mob (T.c x) (W x)) (p1hfGl T stdCutoff a W) a l α)
    (Hα' : P1hkNF (fun x => p1Mob (T'.c x) (W' x)) (p1hfGl T' stdCutoff a' W') a' l' α') :
    Nonempty (α.Iso α') :=
  p1hk4_iso_of_rel Hα Hα' H.zero hl H.B0 H.C0 H.C1 H.rel_zero H.rel_ne

/-- **From the relation with target maps to the relation of the twisted maps**, near the base point
of a family of domain maps.  The twists are `c(κ, S_c w)` on the main and `d(κ, w)` on the ghost
sphere. -/
theorem p1hw_ncRel {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {a c c' : S 0 → ℂ}
    {w : S 0 → ℂ × ℂ} {e f : p1Conf3} {c₀' : ℂ} {P : S 0 → ℂ × P1tcW}
    (Hd : P1ncDom U s₀ a c w e f c₀' P c') (has : ContinuousOn a U)
    {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') :
    ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ U ∧ ∀ s ∈ V, ∀ {Pa : Type} [NormedAddCommGroup Pa]
      [NormedSpace ℝ Pa] {κ : Pa}
      {cs ds ct dt : Pa → S2 → p1Conf3} {DA DC : Pa → p1Conf3} {T T' : P1hdTw twoSpheres}
      {V₀ u₀ V' u' : S2 → S2}, P1hfFlat T ρ → P1hfFlat T' ρ' →
      (∀ y, T.c (Sum.inl y : S22) = cs κ (p1nc1Sc (c s) y)) →
      (∀ y, T.c (Sum.inr y : S22) = ds κ y) →
      (∀ y, T'.c (Sum.inl y : S22) = ct κ (p1nc1Sc (c' s) y)) →
      (∀ y, T'.c (Sum.inr y : S22) = dt κ y) →
      DA κ = p1ncDA (P s) (c s) (c' s) → DC κ = p1ttCg p1tcK1 p1tcK2 p1tcDm (P s) →
      sdnl_cZ (a s) = Complex.exp (2 * Real.pi * (p1tcDm (P s) - p1tcDp (P s))) *
        sdnl_cZ (P s).1 →
      P1heNcRel stdCutoff (p1hwG cs ct DA κ) (p1hwG ds dt DC κ) (p1Mob (DA κ))
        (p1Mob (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s))) (p1Mob (DC κ)) (a s) (P s).1 (c s) (c' s)
        V₀ u₀ V' u' →
      P1hwRel T T' (P1ncPair V₀ u₀ (c s)) (P1ncPair V' u' (c' s)) (a s) (P s).1 f
        (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s)) (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s)) := by
  have HC := p1tc1_coef (P s₀).2
  obtain ⟨-, hcf, hcg⟩ := p1tt_families HC.k1_smooth HC.k2_smooth HC.dp_smooth HC.dm_smooth
  have hκ := Hd.P_la s₀ Hd.mem
  have f2 : p1Mob (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s₀)) (pt 2) = pt 2 :=
    p1tt_cf_zero_at Hd.P_zero
  have g2 : p1Mob (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s₀)) (pt 2) = pt 2 := by
    rw [p1tc1_cg_eq]; exact p1tt_cf_zero_at Hd.P_zero
  obtain ⟨N₁, hN₁, h₁, r₁, hr₁, H₁⟩ := p1he_exists_radius (hcf _ hκ) f2 hρ
  obtain ⟨N₃, hN₃, h₃, r₂, hr₂, H₂⟩ := p1he_exists_radius (hcg _ hκ) g2 hρ
  obtain ⟨e₁, he₁, E₁⟩ := p1he_exists_thin hρ
  obtain ⟨e₂, he₂, E₂⟩ := p1he_exists_thin (lt_min hρ' (lt_min hr₁ hr₂))
  have hPc : ContinuousOn P U := Hd.P_smooth.isSc1.isSc0.continuousOn_base
  refine ⟨(U ∩ (fun s => ‖a s‖) ⁻¹' Iio e₁) ∩
      ((U ∩ (fun s => ‖(P s).1‖) ⁻¹' Iio e₂) ∩ (U ∩ P ⁻¹' (N₁ ∩ N₃))),
    (has.norm.isOpen_inter_preimage Hd.isOpen isOpen_Iio).inter
      ((hPc.fst.norm.isOpen_inter_preimage Hd.isOpen isOpen_Iio).inter
        (hPc.isOpen_inter_preimage Hd.isOpen (hN₁.inter hN₃))), ?_, fun s hs => hs.1.1, ?_⟩
  · refine ⟨⟨Hd.mem, ?_⟩, ⟨Hd.mem, ?_⟩, Hd.mem, h₁, h₃⟩
    · change ‖a s₀‖ < e₁
      rw [(Hd.zero s₀ Hd.mem).2 Hd.P_zero, norm_zero]; exact he₁
    · change ‖(P s₀).1‖ < e₂
      rw [Hd.P_zero, norm_zero]; exact he₂
  rintro s ⟨⟨hsU, ha1⟩, ⟨-, ha2⟩, -, q1, q2⟩ Pa _ _ κ cs ds ct dt DA DC T T' V₀ u₀ V' u' hT hT'
    t1 t2
    t3 t4 eA eC hcZ hR
  have hsc : ∀ y, p1Mob (DA κ) (p1nc1Sc (c' s) y) =
      p1nc1Sc (c s) (p1Mob (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s)) y) := fun y => by
    rw [eA]; exact Hd.scale hsU y
  refine ⟨Hd.zero s hsU, Hd.B0 s hsU, Hd.C0 s hsU, Hd.C1 s hsU, fun h => ?_, fun h => ?_⟩
  · have hP := (Hd.zero s hsU).1 h
    obtain ⟨r1, r2⟩ := hR.zero h
    refine ⟨p1tt_cf_zero_at hP, ?_, fun y => ?_, fun y => ?_⟩
    · rw [p1tc1_cg_eq]; exact p1tt_cf_zero_at hP
    · have h1 := p1hwG_iff.1 (r1 (p1nc1Sc (c' s) y))
      rw [hsc] at h1
      rw [t1, t3]; exact h1
    · have h1 := p1hwG_iff.1 (r2 y)
      rw [t2, t4, ← eC]; exact h1
  · have hP : (P s).1 ≠ 0 := fun h' => h ((Hd.zero s hsU).2 h')
    have k1 := E₁ _ h ha1
    have k2 := E₂ _ hP ha2
    have hc := fun y => p1tt_conj (Hd.P_la s hsU) hP h hcZ y
    refine ⟨fun y => ?_, hc⟩
    unfold p1hfGl
    refine p1he_hf_rel isCutoff_stdCutoff hT hT' k1 (k2.trans (min_le_left _ _))
      (k2.trans (min_le_right _ _))
      (fun y hy hr => H₁ _ q1 y hy (hr.trans (min_le_left _ _)))
      (fun y hy hr => H₂ _ q2 y hy (hr.trans (min_le_right _ _))) hc (fun y hy => ?_)
      (fun y hy => ?_) y
    · have h1 := p1hwG_iff.1 (hR.ne_main h y hy)
      rw [hsc] at h1
      rw [t1, t3]; exact h1
    · have h1 := p1hwG_iff.1 (hR.ne_ghost h y hy)
      rw [t2, t4, ← eC]; exact h1

end Rel

end GWMemoir
