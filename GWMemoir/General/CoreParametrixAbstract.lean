import GWMemoir.General.GluedLinearPatching
import GWMemoir.General.ScParametrix
import Polyfold.Chapter1.ScFredholmCriterion
import Polyfold.Chapter1.ExpositionLemmas

/-!
# Parametrices of sc-Fredholm operators and the core

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3: the functional analysis of the operator
on the part of the surface away from the nodes.

* `exists_clm_raise`: a bounded operator with values in the next level is bounded into the next level.
* **`exists_scParametrix`**: an sc-Fredholm operator `D : E → F` has an sc-operator `Q : F → E` with `Q D = 1` and
  `D Q = 1` up to operators which raise the level.
* **`exists_coreParametrix_of_fredholm`**: the structure `CoreParametrix` for a family `T_p`, from an sc-Fredholm operator
  `D` whose commutator with the cut-off function raises the level, and from the smallness of `T_p - D` on the core.
* `neckParametrix_comp_iso`: the parametrix on the necks for `M_p ∘ T_p`, `M_p` a bounded family of isomorphisms which
  commutes with the cut-off function.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Topology Filter Set Function Polyfold

noncomputable section

namespace GWMemoir.General

variable {E F : ScBanach}

/-- **Operators which raise the level.** -/
theorem exists_clm_raise {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {m : ℕ}
    (A : V →L[ℝ] F m) (h : ∀ x, ∃ y : F (m + 1), F.incl m y = A x) :
    ∃ K : V →L[ℝ] F (m + 1), ∀ x, F.incl m (K x) = A x := by
  have hinj : Injective (F.incl m) := fun x y hxy =>
    F.toBase_injective (m + 1) (congrArg (F.toBase m) hxy)
  exact exists_clm_of_relation (fun x y => F.incl m y = A x) h
    (fun x y y' h1 h2 => hinj (h1.trans h2.symm))
    (fun x x' y y' h1 h2 => by rw [map_add, map_add, h1, h2])
    (fun c x y h1 => by rw [map_smul, map_smul, h1])
    fun x y a b h1 hx hy => tendsto_nhds_unique (((F.incl m).continuous.tendsto b).comp hy)
      (((A.continuous.tendsto a).comp hx).congr fun n => (h1 n).symm)

/-- The projection onto a subspace of smooth points raises the level. -/
private lemma scProj_raise {A B : Submodule ℝ (E 0)} (h : E.IsScSplitting A B) (hA : A ≤ E.smooth) (m : ℕ) :
    ∃ K : E m →L[ℝ] E (m + 1), ∀ x, E.incl m (K x) = h.scProj m x := by
  refine exists_clm_raise (F := E) (h.scProj m) fun x => ?_
  have h1 : h.scProj m x ∈ E.levelSub A m := by
    rw [← h.range_scProj m]; exact LinearMap.mem_range_self _ x
  obtain ⟨y, hy⟩ := (ScScale.mem_smooth_iff _).1 (hA h1) (m + 1)
  exact ⟨y, E.toBase_injective m hy⟩

/-- **The parametrix of an sc-Fredholm operator.** -/
theorem exists_scParametrix {D : ScOperator E F} (hD : IsScFredholm D) : ∃ Q : ScOperator F E, ∀ m,
    (∃ K : E m →L[ℝ] E (m + 1), ∀ x, Q m (D m x) = x + E.incl m (K x)) ∧
      ∃ K : F m →L[ℝ] F (m + 1), ∀ y, D m (Q m y) = y + F.incl m (K y) := by
  have hreg := hD.isRegularizing
  obtain ⟨s⟩ := hD
  have := s.finite_C
  have hC : s.C ≤ F.smooth := (F.proposition_1_1_7_iff s.C).1 s.splitF.1
  set PK := s.splitE.scProj with hPK
  set PC := s.splitF.scProj with hPC
  have hK0 : ∀ x, PK 0 x ∈ s.K := fun x => by
    have : PK 0 x ∈ E.levelSub s.K 0 := by
      rw [← s.splitE.range_scProj 0]; exact LinearMap.mem_range_self _ x
    exact this
  have hC0 : ∀ x, PC 0 x ∈ s.C := fun x => by
    have : PC 0 x ∈ F.levelSub s.C 0 := by
      rw [← s.splitF.range_scProj 0]; exact LinearMap.mem_range_self _ x
    exact this
  have hX : ∀ x, PK 0 x = 0 ↔ x ∈ s.X := fun x => by
    have h1 := congrArg (x ∈ ·) (s.splitE.ker_scProj 0)
    exact h1.to_iff
  have hY : ∀ x, PC 0 x = 0 ↔ x ∈ s.Y := fun x => by
    have h1 := congrArg (x ∈ ·) (s.splitF.ker_scProj 0)
    exact h1.to_iff
  have hDK : ∀ x, D 0 (PK 0 x) = 0 := fun x => by
    have := hK0 x; rw [s.ker_eq] at this; exact this
  have hinjX : ∀ x x', PK 0 x = 0 → PK 0 x' = 0 → D 0 x = D 0 x' → x = x' := fun x x' h h' e =>
    (s.bijOn 0).injOn ((hX x).1 h) ((hX x').1 h') e
  obtain ⟨Q₀, hQ⟩ := exists_clm_of_relation (E := F 0) (F := E 0)
    (fun y x => PK 0 x = 0 ∧ D 0 x = y - PC 0 y)
    (fun y => by
      have h1 : y - PC 0 y ∈ s.Y := (hY _).1 (by rw [map_sub, s.splitF.scProj_idem, sub_self])
      obtain ⟨x, hx, e⟩ := (s.bijOn 0).surjOn h1
      exact ⟨x, (hX x).2 hx, e⟩)
    (fun y x x' h h' => hinjX x x' h.1 h'.1 (h.2.trans h'.2.symm))
    (fun y y' x x' h h' => ⟨by rw [map_add, h.1, h'.1, add_zero], by
      rw [map_add, map_add, h.2, h'.2]; abel⟩)
    (fun c y x h => ⟨by rw [map_smul, h.1, smul_zero], by rw [map_smul, map_smul, h.2, smul_sub]⟩)
    (fun y x b a h hy hx => ⟨tendsto_nhds_unique (((PK 0).continuous.tendsto a).comp hx)
        (tendsto_const_nhds.congr fun n => (h n).1.symm),
      tendsto_nhds_unique (((D 0).continuous.tendsto a).comp hx)
        ((hy.sub (((PC 0).continuous.tendsto b).comp hy)).congr fun n => (h n).2.symm)⟩)
  have hsc : IsScOperator Q₀ := isScOperator_of_mapsTo fun m y => by
    refine hreg m _ ⟨y - PC m y, ?_⟩
    rw [(hQ _).2, map_sub, PC.toBase_comm]
  obtain ⟨Q, hQ0⟩ : ∃ Q : ScOperator F E, Q 0 = Q₀ := ⟨hsc.toScOperator, hsc.toScOperator_zero⟩
  have hq : ∀ y, PK 0 (Q 0 y) = 0 ∧ D 0 (Q 0 y) = y - PC 0 y := by rw [hQ0]; exact hQ
  refine ⟨Q, fun m => ⟨?_, ?_⟩⟩
  · obtain ⟨K, hK⟩ := scProj_raise s.splitE s.K_le_smooth m
    refine ⟨-K, fun x => E.toBase_injective m ?_⟩
    have h1 : D 0 (Q 0 (D 0 (E.toBase m x))) = D 0 (E.toBase m x) := by
      have h2 : D 0 (E.toBase m x) ∈ s.Y := by rw [s.range_eq]; exact LinearMap.mem_range_self _ _
      rw [(hq _).2, (hY _).2 h2, sub_zero]
    have h3 : Q 0 (D 0 (E.toBase m x)) = E.toBase m x - PK 0 (E.toBase m x) :=
      hinjX _ _ (hq _).1 (by rw [map_sub, s.splitE.scProj_idem, sub_self])
        (by rw [h1, map_sub, hDK, sub_zero])
    rw [Q.toBase_comm, D.toBase_comm, h3, neg_apply, map_neg, map_add, map_neg, hK,
      PK.toBase_comm, sub_eq_add_neg]
  · obtain ⟨K, hK⟩ := scProj_raise s.splitF hC m
    refine ⟨-K, fun y => F.toBase_injective m ?_⟩
    rw [D.toBase_comm, Q.toBase_comm, (hq _).2, neg_apply, map_neg, map_add, map_neg, hK,
      PC.toBase_comm, sub_eq_add_neg]

variable {P : Type*} [TopologicalSpace P] {T : P → ScOperator E F} {p₀ : P} {m : ℕ} {Z : CutPair E F}

/-- **The core parametrix from an sc-Fredholm operator.** -/
theorem exists_coreParametrix_of_fredholm {D : ScOperator E F} (hD : IsScFredholm D)
    (hc : ∀ x : E m, ∃ y : F (m + 1), F.incl m y = D m (Z.τE m x) - Z.τF m (D m x))
    {S : P → E m →L[ℝ] F m}
    (hn : ∀ᶠ p in 𝓝 p₀, ∀ x, T p m (x - Z.τE m x) = D m (x - Z.τE m x) + S p x)
    (hs : Tendsto (fun p => ‖S p‖) (𝓝 p₀) (𝓝 0)) : Nonempty (CoreParametrix T p₀ m Z) := by
  obtain ⟨Q, hQ⟩ := exists_scParametrix hD
  obtain ⟨⟨KL, hL⟩, KR, hR⟩ := hQ m
  obtain ⟨Cτ, hCτ⟩ := exists_clm_raise (F := F) ((D m).comp (Z.τE m) - (Z.τF m).comp (D m)) hc
  refine ⟨⟨D, Q, KL, KR, Cτ, S, hL, hR, fun x => ?_, hn, hs, ?_⟩⟩
  · rw [hCτ]
    simp only [sub_apply, ContinuousLinearMap.comp_apply]
    abel
  · exact norm_eq_zero.1 (tendsto_nhds_unique (tendsto_pure_nhds _ _ |>.mono_right le_rfl)
      (hs.mono_left (pure_le_nhds p₀)))

/-- **The parametrix on the necks of `M_p ∘ T_p`** is `N_p ∘ W_p`, `W_p` the inverse of `M_p`, if `M_p` and `W_p` commute
with `σ`. -/
theorem neckParametrix_comp_iso {M W : P → ScOperator F F}
    (hWM : ∀ᶠ p in 𝓝 p₀, ∀ y, W p m (M p m y) = y) (hMW : ∀ᶠ p in 𝓝 p₀, ∀ y, M p m (W p m y) = y)
    (hMσ : ∀ᶠ p in 𝓝 p₀, ∀ y, M p m (Z.σF m y) = Z.σF m (M p m y))
    (hM : BddNear (fun p => M p (m + 1)) p₀)
    (hW : BddNear (fun p => W p m) p₀) (hW' : BddNear (fun p => W p (m + 1)) p₀)
    (Ne : NeckParametrix T p₀ m Z) : Nonempty (NeckParametrix (fun p => (M p).comp (T p)) p₀ m Z) := by
  refine ⟨⟨fun p => (Ne.N p).comp (W p m), fun p => (Ne.N' p).comp (W p (m + 1)), Ne.KL,
    fun p => (M p (m + 1)).comp ((Ne.KR p).comp (W p m)), fun p => (M p (m + 1)).comp (Ne.Cσ p),
    Ne.bdd_N.comp hW, Ne.bdd_N'.comp hW', Ne.bdd_KL, hM.comp (Ne.bdd_KR.comp hW), hM.comp Ne.bdd_Cσ,
    ?_, ?_, ?_, ?_⟩⟩
  · filter_upwards [Ne.incl_N] with p h y
    exact (h _).trans (congrArg (Ne.N p) ((W p).incl_comm m y))
  · filter_upwards [Ne.comm, hMσ] with p h h' x
    change M p m (T p m (Z.σE m x)) = Z.σF m (M p m (T p m x)) + F.incl m (M p (m + 1) (Ne.Cσ p x))
    rw [h, map_add, h', (M p).incl_comm]
  · filter_upwards [Ne.left_inv, hWM] with p h h' x
    exact (congrArg (Ne.N p) (h' _)).trans (h x)
  · filter_upwards [Ne.right_inv, hMW, hWM, hMσ] with p h h' h'' h3 y
    have e : W p m (Z.σF m y) = Z.σF m (W p m y) := by
      rw [← h'' (Z.σF m (W p m y)), h3, h']
    change M p m (T p m (Ne.N p (W p m (Z.σF m y)))) =
      Z.σF m y + F.incl m (M p (m + 1) (Ne.KR p (W p m y)))
    rw [e, h, map_add, h3, h', (M p).incl_comm]

end GWMemoir.General
