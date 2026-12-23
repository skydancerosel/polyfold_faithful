import GWMemoir.P1WId2
import GWMemoir.P1Fin11

/-!
# The points of `W` as classes of pairs `(α, ξ)`, `ξ` a represented form

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8), Theorem 1.10
and Theorem 1.12, for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Let `M` be a model whose transitions are the pull-back of forms (`P1WiForms M`).  The relation
`P1WiRepAt M α v ξ` ("`v ∈ W_α` represents the `(0,1)`-form `ξ` along `α`") is a relation of
functions `ξ` read almost everywhere; so two forms represented by the same vector are identified.

* `P1WiPairR M`: the pairs `(α, ξ)`, `ξ` a form represented by a vector of `W_α`;
* `p1wiSetoidR h`: `(α, ξ) ~ (β, ζ)` if for an isomorphism `f : α ≅ β` the forms `ξ ∘ Tf⁻¹` and `ζ`
  are represented by the same vector;
* **`p1wiPointsR h`**: the bijection of these classes with the points of `W`; `p1wi_pointsR_mk`:
  the class of `(α, ξ)` is the point of `v ∈ W_α` if `v` represents `ξ`; `p1wi_pointsR_proj`: over
  the identity of `Z`; `p1wi_pointsR_dbar`: the section is `[α] ↦ [α, ∂̄_J α]`;
* **`p1wi_theorem_1_12`**: Theorem 1.12 with the value `1` on a model of this kind.
-/

set_option maxSynthPendingDepth 3

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

variable {M : P1fbModel}

/-- Every vector of `W_α` represents a form. -/
theorem p1wi_rep_ex (α : P1WiObj M) (v : P1WiFibre M α) : ∃ ξ, P1WiRepAt M α v ξ := by
  obtain ⟨f⟩ := (p1wi_z_iff M α _).1 (congrArg _
    (mbQ_spec (p1gb_hcov M.F.D M.tr.trans M.tr.h322) α).symm)
  obtain ⟨ζ, hζ⟩ := (p1wiReal M.tr).ex _ _
    (mbVal (p1gb_hcov M.F.D M.tr.trans M.tr.h322) M.T _
      (mbQ (p1gb_hcov M.F.D M.tr.trans M.tr.h322) α) ⟨α, v⟩)
  refine ⟨f.symm.symm.φ.pullbackForm ζ, _, _, f, ?_⟩
  have h1 : f.symm.φ.pullbackForm (f.symm.symm.φ.pullbackForm ζ) = ζ :=
    pullbackForm_symm_trans f ζ
  exact h1.symm ▸ hζ

variable (M) in
/-- **The pairs `(α, ξ)`**: `α` an object of `Z`, `ξ` a form along `α` represented in `W_α`. -/
def P1WiPairR : Type 1 :=
  Σ α : P1WiObj M, {ξ : Form E2 (p1wiMap M α).dom // ∃ v, P1WiRepAt M α v ξ}

/-- **The equivalence of pairs**: `ξ ∘ Tf⁻¹` and `ζ` are represented by the same vector. -/
def p1wiSetoidR (h : P1WiForms M) : Setoid (P1WiPairR M) where
  r p q := ∃ f : (p1wiMap M p.1).Iso (p1wiMap M q.1), ∃ w,
    P1WiRepAt M q.1 w (f.symm.φ.pullbackForm p.2.1) ∧ P1WiRepAt M q.1 w q.2.1
  iseqv :=
    { refl := fun p => by
        obtain ⟨v, hv⟩ := p.2.2
        refine ⟨StableMap.Iso.refl _, v, ?_, hv⟩
        have e : (StableMap.Iso.refl (p1wiMap M p.1)).symm.φ.pullbackForm p.2.1 = p.2.1 :=
          NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) _
        exact e.symm ▸ hv
      symm := by
        rintro p q ⟨f, w, h1, h2⟩
        refine ⟨f.symm, _, h2.iso h f.symm, ?_⟩
        have e : f.symm.symm.φ.pullbackForm (f.symm.φ.pullbackForm p.2.1) = p.2.1 :=
          pullbackForm_symm_trans f.symm p.2.1
        exact e ▸ h1.iso h f.symm
      trans := by
        rintro p q r ⟨f, w, h1, h2⟩ ⟨g, w', h3, h4⟩
        refine ⟨f.trans g, w', ?_, h4⟩
        rw [pullbackForm_trans_symm']
        rw [← (h2.iso h g).unique h h3]
        exact h1.iso h g }

/-- The point of `W` of a pair. -/
def p1wiPtR (p : P1WiPairR M) : M.WPt := p1wiPt M p.1 p.2.2.choose

theorem p1wi_ptR_eq (h : P1WiForms M) (p : P1WiPairR M) {v : P1WiFibre M p.1}
    (hv : P1WiRepAt M p.1 v p.2.1) : p1wiPtR p = p1wiPt M p.1 v :=
  congrArg (p1wiPt M p.1) (p.2.2.choose_spec.unique h hv)

/-- **The points of `W` are the classes of the pairs `(α, ξ)`**, `ξ` a represented form. -/
def p1wiPointsR (h : P1WiForms M) : Quotient (p1wiSetoidR h) ≃ M.WPt :=
  Equiv.ofBijective (Quotient.lift p1wiPtR (by
      rintro p q ⟨f, w, h1, h2⟩
      obtain ⟨v, hv⟩ := p.2.2
      rw [p1wi_ptR_eq h p hv, p1wi_ptR_eq h q h2]
      exact (p1wi_w_iff M _ _ _ _).2
        ⟨(p1wi_z_iff M _ _).2 ⟨f⟩, (hv.iso h f).unique h h1⟩))
    ⟨by
      intro a b
      induction a using Quotient.inductionOn with | h p => ?_
      induction b using Quotient.inductionOn with | h q => ?_
      intro hab
      obtain ⟨v, hv⟩ := p.2.2
      obtain ⟨w, hw⟩ := q.2.2
      change p1wiPtR p = p1wiPtR q at hab
      rw [p1wi_ptR_eq h p hv, p1wi_ptR_eq h q hw, p1wi_w_iff, p1wi_z_iff] at hab
      obtain ⟨⟨f⟩, hf⟩ := hab
      exact Quotient.sound ⟨f, w, hf ▸ hv.iso h f, hw⟩,
    fun z => by
      obtain ⟨α, v, rfl⟩ := p1wi_pt_surj M z
      obtain ⟨ξ, hξ⟩ := p1wi_rep_ex α v
      exact ⟨Quotient.mk _ ⟨α, ξ, v, hξ⟩, p1wi_ptR_eq h ⟨α, ξ, v, hξ⟩ hξ⟩⟩

/-- **The class of `(α, ξ)` is the point of `v ∈ W_α`** if `v` represents `ξ`. -/
theorem p1wi_pointsR_mk (h : P1WiForms M) (α : P1WiObj M) (v : P1WiFibre M α) (ξ)
    (hv : P1WiRepAt M α v ξ) :
    p1wiPointsR h (Quotient.mk _ ⟨α, ξ, v, hv⟩) = p1wiPt M α v :=
  p1wi_ptR_eq h ⟨α, ξ, v, hv⟩ hv

/-- **The bijection covers the identity of `Z`.** -/
theorem p1wi_pointsR_proj (h : P1WiForms M) (p : P1WiPairR M) :
    (mbMu (p1gb_hcov M.F.D M.tr.trans M.tr.h322) M.T).proj.orbitMap
      (p1wiPointsR h (Quotient.mk _ p)) = p1wiZPt M p.1 := rfl

/-- **The section is `[α] ↦ [α, ∂̄_J α]`.** -/
theorem p1wi_pointsR_dbar (h : P1WiForms M) (α : P1WiObj M) :
    p1wiPointsR h (Quotient.mk _ ⟨α, (p1wiMap M α).dbar jStd, _, p1wi_dbar_rep M α⟩) =
      p1wiPt M α (p1wiDbar M α) :=
  p1wi_pointsR_mk h α _ _ (p1wi_dbar_rep M α)

/-- **Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` with the value `1`, on a strong polyfold bundle of
`(0,1)`-forms.**  The statement of `memoir_theorem_1_12_p1` for a model `M` whose transitions are
the pull-back of forms along the isomorphisms of stable maps (`P1WiForms M`), on a family with any
further property `P` of small families. -/
theorem p1wi_theorem_1_12 {P : P1FinFam → Prop} (hP : P1faSmall P) (ρ : P1faSize) :
    ∃ (M : P1fbModel) (h : M.Oriented), P1faFit ρ M.F ∧ P M.F ∧ P1WiForms M ∧
      (M.Z.boundary = ∅ ∧ M.dbar.1.HasCompactSolutionSet ∧ Index_4_6 (M.orient h) 6 ∧
      (∃ (n : M.WPt → ℝ) (U : Set M.ZPt), M.dbar.1.ControlsCompactness n U) ∧
      ∀ (n : M.WPt → ℝ) (U : Set M.ZPt), M.dbar.1.ControlsCompactness n U →
        (∃ P, M.Admissible h n U P) ∧ ∀ P, M.Admissible h n U P → ∀ D : P1DiscData,
          P.integral (ScMap.pullback M.ev 6 (p1Tau D)) = 1) ∧
      ∀ α : StableMap omS2 3 3 M.F.D.d, P1soSol α →
        ∃ β : (p1g2Cat M.F.D).Obj, Nonempty (α.Iso β.1) := by
  obtain ⟨M, h1, h2, h3, h4⟩ := p1wi_exists_model_of hP ρ
  exact ⟨M, h2, h1, h4, h3, (p1fb_model_value M h2).2, p1fc_model_solutions M⟩

end GWMemoir
