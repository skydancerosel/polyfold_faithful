import SFT.Perturbation.DecompositionCompose
import SFT.Perturbation.DecompositionForms

/-!
# The collar formula for nested decompositions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.7 and D1.11.

Let `P` be two nested decompositions, `α` into the `y_c` at the depth `L'` and every `y_c` into the `β_{cb}` at the depth `L ≤ L' - 2`, and `P.comp` their composition.

* `NestedPair.comp_Θ`: on the points of depth `≤ L + 4` the map of the composition is `Θ' ∘ Θ_c`; `NestedPair.inn_mem_core`: the cores of the `β_{cb}` go to the cores of the `y_c`.
* **`NestedPair.isCoreForm_inn`**, **`NestedPair.isCoreForm_comp`**: `e|_{cb} = (e|_c)|_b`.
* **`NestedPair.isCollarValue_comp`**: if the values of `Λ'_c` at the forms on `y_c` are given by the collar formula with the `Λ_{cb}`, then the collar formula of the outer decomposition with the `Λ'_c` and the collar formula of the composition with the `Λ_{cb}` have the same value.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- The chain rule for `tm`. -/
theorem tm_comp {X Y Z : NodedSurface} {f : X.S → Y.S} {g : Y.S → Z.S} {x : X.S} (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (f x)) (hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f x) (v : E2) :
    tm X Z (fun x => g (f x)) x v = tm Y Z g (f x) (tm X Y f x v) :=
  congrArg (fun L : E2 →L[ℝ] E2 => L v) (mfderiv_comp x hg hf)

namespace NestedPair

variable {C : Type} {K : C → Type} {ρ : EndStraightening H} {L L' : ℝ} {d' : C → DiscFam δ} {d : ∀ c, K c → DiscFam δ} {β : ∀ c, K c → Building H 3 (δ.δ 0).δ} {y : C → Building H 3 (δ.δ 0).δ} {α : Building H 3 (δ.δ 0).δ}
  [Finite C] [∀ c, Finite (K c)] {P : NestedPair ρ L L' d' d β y α}

/-! ## 1. The cores -/

theorem mem_shallow_iff {M : ℝ} {c : C} {p : Σ b, (β c b).dom.S} : (ix c p : Pt β) ∈ P.comp.shallow M ↔ p ∈ (P.inn c).shallow M := by
  constructor
  · intro h e he hp
    have h1 := h (ix c e) he (P.mem_disc_iff.2 hp)
    rwa [show (endDiscs P.comp.φ).h (ix c e) (ix c p) = _ from P.endDiscs_h_ix c e p] at h1
  · intro h e he hp
    obtain ⟨x, h1, -⟩ := exists_of_mem_endDiscs hp
    obtain rfl : c = e.1.1 := congrArg (fun p : Pt β => p.1.1) h1
    have h2 := h (inner e) he (P.mem_disc_iff.1 hp)
    exact h2.trans_eq (congrArg norm (P.endDiscs_h_ix e.1.1 (inner e) p).symm)

theorem mem_core_iff {c : C} {b : K c} {x : (β c b).dom.S} : x ∈ P.comp.core ⟨c, b⟩ ↔ x ∈ (P.inn c).core b := by
  constructor
  · intro h e he hp
    have h1 := h (ix c e) he (P.mem_disc_iff.2 hp)
    rwa [show (endDiscs P.comp.φ).h (ix c e) ⟨⟨c, b⟩, x⟩ = _ from P.endDiscs_h_ix c e ⟨b, x⟩] at h1
  · intro h e he hp
    obtain ⟨x', h1, -⟩ := exists_of_mem_endDiscs hp
    obtain rfl : c = e.1.1 := congrArg (fun p : Pt β => p.1.1) h1
    have h2 := h (inner e) he (P.mem_disc_iff (p := ⟨b, x⟩).1 hp)
    exact h2.trans_eq (congrArg norm (P.endDiscs_h_ix e.1.1 (inner e) ⟨b, x⟩).symm)

/-- On the points of small depth nothing is continued. -/
theorem Θc_eq {c : C} {p : Σ b, (β c b).dom.S} (hp : p ∈ (P.inn c).shallow (L + 4)) : P.Θc c p = (P.inn c).Θ p :=
  IsEndGluing.deepMap_of_dom (U := univ) ((P.inn_exact c).shallow_dom P.hL hp)

/-- **The map of the composition** is `Θ' ∘ Θ_c` on the points of depth `≤ L + 4`. -/
theorem comp_Θ {c : C} {b : K c} {x : (β c b).dom.S} (hx : (⟨b, x⟩ : Σ b, (β c b).dom.S) ∈ (P.inn c).shallow (L + 4)) : P.comp.Θ ⟨⟨c, b⟩, x⟩ = P.out.Θ ⟨c, (P.inn c).Θ ⟨b, x⟩⟩ := by
  have h1 : (ix c ⟨b, x⟩ : Pt β) ∈ P.comp.shallow (L + 4) := mem_shallow_iff.2 hx
  have h2 := (mem_dom (P := P) (P.comp_isExact.shallow_dom P.hL h1)).1
  refine (Θ_eq (P := P) h2 fun e he hp => Or.inr (h1 e he.1 hp).le).trans (congrArg P.out.Θ (congrArg (Sigma.mk c) (Θc_eq hx)))

/-- **Points of small depth go to points of small depth.** -/
theorem inn_mem_shallow {M : ℝ} (hM : M ≤ L + 4) {c : C} {b : K c} {x : (β c b).dom.S} (hx : (⟨b, x⟩ : Σ b, (β c b).dom.S) ∈ (P.inn c).shallow M) :
    (⟨c, (P.inn c).Θ ⟨b, x⟩⟩ : Σ c, (y c).dom.S) ∈ P.out.shallow M := by
  have hx' := Decomposition.shallow_mono hM hx
  have h1 : (ix c ⟨b, x⟩ : Pt β) ∈ P.comp.shallow (L + 4) := mem_shallow_iff.2 hx'
  have h2 := (mem_dom (P := P) (P.comp_isExact.shallow_dom P.hL h1)).1
  have h3 : P.π ⟨⟨c, b⟩, x⟩ = ⟨c, (P.inn c).Θ ⟨b, x⟩⟩ := congrArg (Sigma.mk c) (Θc_eq hx')
  intro e' he' hp
  rw [← h3] at hp ⊢
  obtain ⟨h4, h5⟩ := dOut_of_out he' hp
  obtain ⟨e, he, rfl⟩ := exists_F (P := P) he'
  have h6 := back_F he h2 h4
  rw [h5, show P.dOut.h (P.π e) (P.π ⟨⟨c, b⟩, x⟩) = _ from dOut_h he h6, norm_mul]
  exact (mem_shallow_iff.2 hx e he.1 h6).trans_le (le_mul_of_one_le_left (norm_nonneg _) (P.one_le _ he'))

/-- **The cores go to the cores.** -/
theorem inn_mem_core {c : C} {b : K c} {x : (β c b).dom.S} (hx : x ∈ (P.inn c).core b) : (P.inn c).Θ ⟨b, x⟩ ∈ P.out.core c := fun e he hp =>
  have hL := P.hLL
  ((Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])).trans_lt (inn_mem_shallow (P := P) (M := L + 1) (by linarith) (Decomposition.core_shallow (by linarith) hx) e he hp)).le

theorem mdiff_inn {c : C} {b : K c} {x : (β c b).dom.S} (hx : (⟨b, x⟩ : Σ b, (β c b).dom.S) ∈ (P.inn c).shallow (L + 4)) :
    IsLocalHolIso (β c b).dom (y c).dom (fun x => (P.inn c).Θ ⟨b, x⟩) x := (P.inn_exact c).isLocalHolIso P.hL hx

theorem hL' (P : NestedPair ρ L L' d' d β y α) : 0 < L' := by have := P.hL; have := P.hLL; linarith

theorem mdiff_out {c : C} {s : (y c).dom.S} (hs : s ∈ P.out.core c) : IsLocalHolIso (y c).dom α.dom (fun s => P.out.Θ ⟨c, s⟩) s :=
  P.out_exact.isLocalHolIso P.hL' (Decomposition.core_shallow (by linarith) hs)

/-- The differential of the map of the composition. -/
theorem tm_comp_Θ {c : C} {b : K c} {x : (β c b).dom.S} (hx : x ∈ (P.inn c).core b) (v : E2) :
    tm (piece β ⟨c, b⟩).dom α.dom (fun x => P.comp.Θ ⟨⟨c, b⟩, x⟩) x v = tm (y c).dom α.dom (fun s => P.out.Θ ⟨c, s⟩) ((P.inn c).Θ ⟨b, x⟩) (tm (β c b).dom (y c).dom (fun x => (P.inn c).Θ ⟨b, x⟩) x v) := by
  have h1 : (⟨b, x⟩ : Σ b, (β c b).dom.S) ∈ (P.inn c).shallow (L + 4) := Decomposition.core_shallow (by linarith) hx
  have h2 : (fun x => P.comp.Θ ⟨⟨c, b⟩, x⟩) =ᶠ[𝓝 x] fun x => P.out.Θ ⟨c, (P.inn c).Θ ⟨b, x⟩⟩ := by
    filter_upwards [((Decomposition.isOpen_shallow (D := P.inn c) (M := L + 4) (by have := P.hL; linarith)).preimage continuous_sigmaMk).mem_nhds h1] with z hz using comp_Θ hz
  rw [← tm_comp (g := fun s => P.out.Θ ⟨c, s⟩) (f := fun x => (P.inn c).Θ ⟨b, x⟩) (mdiff_out (inn_mem_core hx)).mdifferentiableAt (mdiff_inn h1).mdifferentiableAt]
  exact congrArg (fun L : E2 →L[ℝ] E2 => L v) h2.mfderiv_eq

/-! ## 2. Forms -/

variable [HasProperEmbedding E Q]

/-- **`e|_{cb}` is the restriction of `e|_c`.** -/
theorem isCoreForm_inn {e : α.Forms} {ec : ∀ c, (y c).Forms} {eb : ∀ i, (piece β i).Forms} (hc : P.out.IsCoreForm e ec) (hb : P.comp.IsCoreForm e eb) (c : C) : (P.inn c).IsCoreForm (ec c) fun b => eb ⟨c, b⟩ where
  core b x hx v := by
    have h1 := hb.core ⟨c, b⟩ x (mem_core_iff.2 hx) v
    refine h1.trans ?_
    rw [tm_comp_Θ hx, hc.core c _ (inn_mem_core hx), comp_Θ (Decomposition.core_shallow (by linarith) hx)]
  zero b x hx v := hb.zero ⟨c, b⟩ x (fun h => hx (mem_core_iff.1 h)) v
  off s hs v := by
    by_cases h1 : s ∈ P.out.core c
    · rw [hc.core c s h1]
      refine hb.off _ (fun ⟨c', b⟩ x hx h2 => ?_) _
      have hx' := mem_core_iff.1 hx
      rw [comp_Θ (Decomposition.core_shallow (by linarith) hx')] at h2
      obtain ⟨rfl, h3⟩ := Sigma.mk.inj (P.out_exact.shallow_injOn P.hL' (Decomposition.core_shallow (by linarith) (inn_mem_core hx')) (Decomposition.core_shallow (by linarith) h1) h2)
      exact hs b x hx' (eq_of_heq h3)
    · exact hc.zero c s h1 v

/-- **Restrictions of the restrictions are restrictions.** -/
theorem isCoreForm_comp {e : α.Forms} {ec : ∀ c, (y c).Forms} {eb : ∀ c b, (β c b).Forms} (hc : P.out.IsCoreForm e ec) (hb : ∀ c, (P.inn c).IsCoreForm (ec c) (eb c)) : P.comp.IsCoreForm e fun i => eb i.1 i.2 where
  core i x hx v := by
    obtain ⟨c, b⟩ := i
    have hx' := mem_core_iff.1 hx
    refine ((hb c).core b x hx' v).trans ?_
    rw [tm_comp_Θ hx', hc.core c _ (inn_mem_core hx'), comp_Θ (Decomposition.core_shallow (by linarith) hx')]
  zero i x hx v := (hb i.1).zero i.2 x (fun h => hx (mem_core_iff.2 h)) v
  off x hx v := by
    by_cases h1 : ∃ c, ∃ s ∈ P.out.core c, P.out.Θ ⟨c, s⟩ = x
    · obtain ⟨c, s, hs, rfl⟩ := h1
      obtain ⟨w, rfl⟩ := (mdiff_out hs).tm_surjective v
      rw [← hc.core c s hs]
      refine (hb c).off s (fun b z hz h2 => hx ⟨c, b⟩ z (mem_core_iff.2 hz) ?_) w
      rw [comp_Θ (Decomposition.core_shallow (by linarith) hz), h2]
    · exact hc.off x (fun c s hs h2 => h1 ⟨c, s, hs, h2⟩) v

/-- If `e` has support in the cores of the composition, then it has support in the cores of the outer decomposition. -/
theorem exists_isCoreForm_out {e : α.Forms} {eb : ∀ i, (piece β i).Forms} (hb : P.comp.IsCoreForm e eb) : ∃ ec, P.out.IsCoreForm e ec :=
  (P.out_exact.exists_isCoreForm_iff P.hL' P.hρ P.not_iface).2 fun x hx v => hb.off x (fun ⟨c, b⟩ z hz h => by
    have hz' := mem_core_iff.1 hz
    rw [comp_Θ (Decomposition.core_shallow (by linarith) hz')] at h
    exact hx c _ (inn_mem_core hz') h) v

/-! ## 3. Values -/

/-- **The values of the collar formula under composition.** -/
theorem isCollarValue_comp [Fintype C] [∀ c, Fintype (K c)] {Λ' : C → FormSpace δ → ℚ≥0} {Λ : ∀ c, K c → FormSpace δ → ℚ≥0} (h : ∀ c (ec : (y c).Forms), (P.inn c).IsCollarValue (Λ c) ec (Λ' c (formClass (y c) ec)))
    {e : α.Forms} {v : ℚ≥0} (hv : P.out.IsCollarValue Λ' e v) : P.comp.IsCollarValue (fun i => Λ i.1 i.2) e v := by
  constructor
  · intro eb hb
    obtain ⟨ec, hc⟩ := exists_isCoreForm_out hb
    rw [hv.1 ec hc, Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun c _ => (h c (ec c)).1 _ (isCoreForm_inn hc hb c)
  · intro hn
    by_cases h1 : ∃ ec, P.out.IsCoreForm e ec
    · obtain ⟨ec, hc⟩ := h1
      rw [hv.1 ec hc]
      by_contra h2
      refine hn ?_
      have h3 : ∀ c, ∃ eb, (P.inn c).IsCoreForm (ec c) eb := fun c => by
        by_contra h4
        exact h2 (Finset.prod_eq_zero (Finset.mem_univ c) ((h c (ec c)).2 h4))
      choose eb heb using h3
      exact ⟨_, isCoreForm_comp hc heb⟩
    · exact hv.2 h1

end NestedPair

end SFT
