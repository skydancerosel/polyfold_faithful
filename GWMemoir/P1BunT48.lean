import GWMemoir.P1BunT47

/-!
# Block transfers of forms between two nodal surfaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (p. 51: the scales
`H^{2+m,δ_m}`), §3.1 (p. 66) and Lemma 3.17 (pp. 72–74): the forms on the chain of three spheres are
read at each of the two nodes as forms on two spheres.  The reading is a linear map `Ψ` of forms
which on every disc and every neck of the target atlas depends on one disc or neck of the source
atlas only.

* `P1BvDisc`, `P1BvNeck`: this local dependence, on a disc and on a neck;
* **`p1bv_exists_formTr`**: then `Ψ` is represented by an sc-operator between the fibre blocks.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q Q' : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q']
  {m m' : ℕ} {X : NodalSurface m} {X' : NodalSurface m'} {u : X.S → Q} {u' : X'.S → Q'}
  (A : SectionAtlas (E := E) X u) (A' : SectionAtlas (E := E) X' u')

/-- **On the disc `i` of `A'` the form `Ψ ξ` is `0` or depends on one disc of `A`**, through a
change of disc charts and smooth coefficients. -/
def P1BvDisc (Ψ : Form E X → Form E X') (i : Fin A'.nd) : Prop :=
  (∀ ξ d k p, formDiscRep A' i d k (Ψ ξ) p = 0) ∨
  ∃ (t : Fin A.nd) (D : ChartChange) (b : Fin 2 → Fin 2 → ℝ × ℝ → ℝ),
    (∀ d e, ContDiff ℝ ∞ (b d e)) ∧ (∀ d e, tsupport (b d e) ⊆ D.K) ∧
    ∀ ξ d k p, formDiscRep A' i d k (Ψ ξ) p = ∑ e, b d e p * formDiscRep A t e k ξ (D.ψ p)

/-- **On the neck `j` of `A'` the form `Ψ ξ` is `0` or is `ξ` on a neck of `A`.** -/
def P1BvNeck (Ψ : Form E X → Form E X') (j : Fin A'.nn) : Prop :=
  (∀ ξ k p, formNeckRep A' j k (Ψ ξ) p = 0) ∨
  ∃ t : Fin A.nn, ∀ ξ k p, formNeckRep A' j k (Ψ ξ) p = formNeckRep A t k ξ p

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

variable {A A'} in
lemma p1bv_neck_toBase (n : ℕ) (w : (fibreBlocks A δ h0 hmono) n)
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    ((fibreBlocks A δ h0 hmono).toBase n w).2 jk =
      (Neck.scCylOff 2 δ h0 hmono).toBase n (w.2 jk) := by
  have e1 := ScBanach.prod_toBase
    (finPiSc fun _ : Ix A => Neck.scCylOff 2 δ h0 hmono)
    (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) => Neck.scCylOff 2 δ h0 hmono) n w
  have e2 := finPiScale_toBase
    (fun _ : Fin A.nn × Fin (Module.finrank ℝ E) => (Neck.scCylOff 2 δ h0 hmono).toScScale) n w.2
  change (((finPiSc _).prod (finPiSc _)).toBase n w).2 jk = _
  rw [e1]
  exact congrFun e2 jk

variable {A A'}

/-- The operators of a disc of the target. -/
theorem p1bv_tr_disc {Ψ : Form E X → Form E X'} {i : Fin A'.nd} (h : P1BvDisc A A' Ψ i) :
    ∃ T : ∀ n, Fin 2 → Fin (Module.finrank ℝ E) →
        (fibreBlocks A δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n),
      (∀ n d k, ValEqF n (T n d k) (T 0 d k)) ∧
      ∀ (ξ : Form E X) (x : (fibreBlocks A δ h0 hmono) 0), IsFormRep (A := A) ξ x →
        ∀ d k, (H.val (T 0 d k x) : ℝ × ℝ → ℝ) =ᵐ[cyl] formDiscRep A' i d k (Ψ ξ) := by
  rcases h with h | ⟨t, D, b, hc, hs, h⟩
  · refine ⟨fun n d k => 0, fun n d k v => ?_, fun ξ x _ d k => ?_⟩
    · change H.val (0 : H (2 + n) (Neck.δ_nonneg δ h0 hmono n)) =
        H.val (0 : H 2 (Neck.δ_nonneg δ h0 hmono 0))
      exact (map_zero (valCLM (2 + n) (Neck.δ_nonneg δ h0 hmono n))).trans
        (map_zero (valCLM 2 (Neck.δ_nonneg δ h0 hmono 0))).symm
    · rw [show formDiscRep A' i d k (Ψ ξ) = 0 from funext fun p => h ξ d k p]
      exact val_zero_ae
  · refine ⟨fun n d k => ∑ e, (D.op (2 + n) (Neck.δ_nonneg δ h0 hmono n) (hc d e)
        (hs d e) (Neck.δ_nonneg δ h0 hmono n)).comp
          ((ContinuousLinearMap.proj (t, e, k)).comp (ContinuousLinearMap.fst ℝ _ _)),
      fun n d k => ValEqF.sum _ fun e =>
        (valEq_op _ _ _).compF fun v => (val_fibre_toBase n v (t, e, k)).symm,
      fun ξ x hr d k => ?_⟩
    have e0 : (∑ e, (D.op (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hc d e)
        (hs d e) (Neck.δ_nonneg δ h0 hmono 0)).comp
          ((ContinuousLinearMap.proj (t, e, k)).comp (ContinuousLinearMap.fst ℝ _ _)) :
            (fibreBlocks A δ h0 hmono) 0 →L[ℝ] H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)) x =
        ∑ e, D.op (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hc d e) (hs d e)
          (Neck.δ_nonneg δ h0 hmono 0) (x.1 (t, e, k)) := by
      simp only [_root_.sum_apply]
      rfl
    beta_reduce
    rw [e0]
    have h1 : ∀ e, (H.val (D.op (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) (hc d e)
        (hs d e) (Neck.δ_nonneg δ h0 hmono 0) (x.1 (t, e, k))) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
          b d e p * formDiscRep A t e k ξ (D.ψ p) := fun e =>
      (ChartChange.coeFn_op (hc d e) (hs d e) (Neck.δ_nonneg δ h0 hmono 0) _).trans
        (D.comp_congr (hs d e) (hr.1 t e k))
    filter_upwards [coeFn_sumH _ _, ae_all_iff.2 h1] with p hp1 hp2
    rw [hp1, Finset.sum_congr rfl fun e _ => hp2 e, h ξ d k p]

/-- The operators of a neck of the target. -/
theorem p1bv_tr_neck {Ψ : Form E X → Form E X'} {j : Fin A'.nn} (h : P1BvNeck A A' Ψ j) :
    ∃ T : ∀ n, Fin (Module.finrank ℝ E) →
        (fibreBlocks A δ h0 hmono) n →L[ℝ] (Neck.scCylOff 2 δ h0 hmono) n,
      (∀ n k v, (Neck.scCylOff 2 δ h0 hmono).toBase n (T n k v) =
        T 0 k ((fibreBlocks A δ h0 hmono).toBase n v)) ∧
      ∀ (ξ : Form E X) (x : (fibreBlocks A δ h0 hmono) 0), IsFormRep (A := A) ξ x →
        ∀ k, (H.val (T 0 k x : H 2 (Neck.δ_nonneg δ h0 hmono 0)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
          formNeckRep A' j k (Ψ ξ) := by
  rcases h with h | ⟨t, h⟩
  · refine ⟨fun n k => 0, fun n k v => map_zero _, fun ξ x _ k => ?_⟩
    rw [show formNeckRep A' j k (Ψ ξ) = 0 from funext fun p => h ξ k p]
    exact val_zero_ae
  · refine ⟨fun n k => (ContinuousLinearMap.proj (t, k)).comp (ContinuousLinearMap.snd ℝ _ _),
      fun n k v => (p1bv_neck_toBase δ h0 hmono n v (t, k)).symm, fun ξ x hr k => ?_⟩
    rw [show formNeckRep A' j k (Ψ ξ) = formNeckRep A t k ξ from funext fun p => h ξ k p]
    exact hr.2 t k

/-- **A map of forms which depends disc by disc and neck by neck on the source is represented by an
sc-operator.** -/
theorem p1bv_exists_formTr {Ψ : Form E X → Form E X'} (hd : ∀ i, P1BvDisc A A' Ψ i)
    (hn : ∀ j, P1BvNeck A A' Ψ j) :
    ∃ G : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A' δ h0 hmono),
      ∀ (ξ : Form E X) (x : (fibreBlocks A δ h0 hmono) 0), IsFormRep (A := A) ξ x →
        IsFormRep (A := A') (Ψ ξ) (G 0 x) := by
  choose T hT hTr using fun i => p1bv_tr_disc δ h0 hmono (hd i)
  choose S hS hSr using fun j => p1bv_tr_neck δ h0 hmono (hn j)
  let T' : ∀ n, (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A' δ h0 hmono) n := fun n =>
    (ContinuousLinearMap.pi fun o : Ix A' => T o.1 n o.2.1 o.2.2).prod
      (ContinuousLinearMap.pi fun o : Fin A'.nn × Fin (Module.finrank ℝ E) => S o.1 n o.2)
  have hop : IsScOperator (T' 0) := fun n => ⟨T' n, fun v => by
    refine Prod.ext (funext fun o => ?_) (funext fun jk => ?_)
    · apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
      refine (val_fibre_toBase n _ o).trans ?_
      exact hT o.1 n o.2.1 o.2.2 v
    · refine (p1bv_neck_toBase δ h0 hmono n _ jk).trans ?_
      exact hS jk.1 n jk.2 v⟩
  obtain ⟨G, hG⟩ : ∃ G : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A' δ h0 hmono),
      ∀ v, G 0 v = T' 0 v :=
    ⟨hop.toScOperator, fun v => by rw [IsScOperator.toScOperator_zero]⟩
  refine ⟨G, fun ξ x hr => ⟨fun i d k => ?_, fun j k => ?_⟩⟩
  · rw [hG x]; exact hTr i ξ x hr d k
  · rw [hG x]; exact hSr j ξ x hr k

end GWMemoir
