import GWMemoir.General.CylinderClasses
import GWMemoir.GwIsoQOutRep

/-!
# Bounded operators into `H^{k,δ}(ℝ × S¹)` from qualitative regularity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3: the operators on the
cylinder are given by formulas for functions; they are bounded by the closed graph theorem.

* `valAt p t`: the value at `p` of the continuous representative of a tuple `t ∈ H^{k,δ}`, `k ≥ 2`, a
  bounded linear map; `cylClass_valAt`, `valAt_eq`.
* **`exists_clm_cyl`**: a linear family `v ↦ s(v)` of functions of class `H^{k,δ}`, with `s(v)(p)`
  continuous in `v`, is a bounded operator into `H^{k,δ}`.
* `continuous_fderiv_family`: the first derivatives at a point are then continuous in `v`, `k ≥ 3`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

/-- The value at `p` of the function with the coordinates `t`. -/
def valAt (hk : 2 ≤ k) (hδ : 0 ≤ δ) (p : ℝ × ℝ) : (Fin (finrank ℝ E) → H k hδ) →L[ℝ] E :=
  ∑ i, ContinuousLinearMap.smulRight ((gwIsoQ_repCLM hδ p).comp ((inclH hδ hδ hk le_rfl).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (finrank ℝ E) => H k hδ) i)))
    (finBasis ℝ E i)

lemma valAt_apply (hk : 2 ≤ k) (p : ℝ × ℝ) (t : Fin (finrank ℝ E) → H k hδ) :
    valAt (E := E) hk hδ p t =
      ∑ i, gwIsoQ_repH (inclH hδ hδ hk le_rfl (t i)) p • finBasis ℝ E i := by
  simp only [valAt, sum_apply]; rfl

lemma coord_valAt (hk : 2 ≤ k) (p : ℝ × ℝ) (t : Fin (finrank ℝ E) → H k hδ)
    (i : Fin (finrank ℝ E)) :
    p1wiCo E i (valAt hk hδ p t) = gwIsoQ_repH (inclH hδ hδ hk le_rfl (t i)) p := by
  rw [valAt_apply]
  change (finBasis ℝ E).repr (∑ j, _ • finBasis ℝ E j) i = _
  rw [Basis.repr_sum_self]

lemma ae_valAt (hk : 2 ≤ k) (t : Fin (finrank ℝ E) → H k hδ) (i : Fin (finrank ℝ E)) :
    (H.val (t i) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => p1wiCo E i (valAt hk hδ p t) := by
  have h1 := gwIsoQ_repH_ae (inclH hδ hδ hk le_rfl (t i))
  have e : H.val (inclH hδ hδ hk le_rfl (t i)) = H.val (t i) := valCLM_inclH hδ hδ hk le_rfl _
  rw [e] at h1
  exact h1.trans (Eventually.of_forall fun p => (coord_valAt hk p t i).symm)

theorem cylClass_valAt (hk : 2 ≤ k) (t : Fin (finrank ℝ E) → H k hδ) :
    CylClass k δ fun p => valAt (E := E) hk hδ p t := by
  refine CylClass.of_coord ?_ (fun s t' => ?_) hδ fun i => ⟨hδ, t i, ae_valAt hk t i⟩
  · simp only [valAt_apply]
    exact continuous_finsetSum _ fun i _ => (gwIsoQ_repH_continuous _).smul continuous_const
  · simp only [valAt_apply, gwIsoQ_repH_per]

theorem valAt_eq (hk : 2 ≤ k) {t : Fin (finrank ℝ E) → H k hδ} {G : ℝ × ℝ → E} (hG : Continuous G)
    (hGp : ∀ s t, G (s, t + 1) = G (s, t))
    (h : ∀ i, (H.val (t i) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => p1wiCo E i (G p)) (p : ℝ × ℝ) :
    valAt hk hδ p t = G p := by
  have hc := cylClass_valAt hk t
  have h1 : ∀ i, p1wiCo E i (valAt hk hδ p t) = p1wiCo E i (G p) := fun i =>
    congrFun (gwIsoQ_rep_unique ((p1wiCo E i).continuous.comp hc.cont)
      ((p1wiCo E i).continuous.comp hG) (fun s t => congrArg (p1wiCo E i) (hc.per s t))
      (fun s t => congrArg (p1wiCo E i) (hGp s t)) ((ae_valAt hk t i).symm.trans (h i))) p
  rw [← p1wiCo_sum (valAt hk hδ p t), ← p1wiCo_sum (G p)]
  simp only [h1]

/-- **Bounded operators into `H^{k,δ}`.** -/
theorem exists_clm_cyl {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (hk : 2 ≤ k) (hδ : 0 ≤ δ) (s : B →ₗ[ℝ] (ℝ × ℝ → E)) (hs : ∀ p, Continuous fun v => s v p)
    (hc : ∀ v, CylClass k δ (s v)) :
    ∃ T : B →L[ℝ] (Fin (finrank ℝ E) → H k hδ),
      (∀ v i, (H.val (T v i) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => p1wiCo E i (s v p)) ∧
        ∀ v p, valAt hk hδ p (T v) = s v p := by
  have h1 : ∀ v i, ∃ b : H k hδ, (H.val b : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => p1wiCo E i (s v p) :=
    fun v i => ((hc v).cls (p1wiCo E i)).2
  choose t ht using h1
  have hval : ∀ v p, valAt hk hδ p (t v) = s v p := fun v p =>
    valAt_eq hk (hc v).cont (hc v).per (ht v) p
  have huniq : ∀ {t t' : Fin (finrank ℝ E) → H k hδ},
      (∀ p, valAt (E := E) hk hδ p t = valAt hk hδ p t') → t = t' := fun {t t'} h =>
    funext fun i => H_ext_ae (((ae_valAt (E := E) hk t i).trans
      (Eventually.of_forall fun p => by simp only [h p])).trans (ae_valAt (E := E) hk t' i).symm)
  let T : B →ₗ[ℝ] (Fin (finrank ℝ E) → H k hδ) :=
    { toFun := t
      map_add' := fun v w => huniq fun p => by simp only [map_add, hval, Pi.add_apply]
      map_smul' := fun c v => huniq fun p => by
        simp only [map_smul, hval, Pi.smul_apply, RingHom.id_apply] }
  have hT : Continuous T := by
    refine LinearMap.continuous_of_seq_closed_graph T fun v x w hv hw => huniq fun p => ?_
    have h2 := ((valAt (E := E) hk hδ p).continuous.tendsto w).comp hw
    have h3 := ((hs p).tendsto x).comp hv
    refine tendsto_nhds_unique h2 ?_
    change Tendsto _ _ (𝓝 (valAt hk hδ p (t x)))
    rw [hval]
    exact h3.congr fun j => (hval (v j) p).symm
  exact ⟨⟨T, hT⟩, ht, hval⟩

/-- **The derivatives at a point depend continuously on the parameter.** -/
theorem continuous_fderiv_family {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (hk : 2 ≤ k) (hδ : 0 ≤ δ) (s : B →ₗ[ℝ] (ℝ × ℝ → E))
    (hs : ∀ p, Continuous fun v => s v p) (hc : ∀ v, CylClass (k + 1) δ (s v)) (p : ℝ × ℝ) :
    (Continuous fun v => fderiv ℝ (s v) p (1, 0)) ∧ Continuous fun v => fderiv ℝ (s v) p (0, 1) := by
  obtain ⟨T, hT, -⟩ := exists_clm_cyl (by omega : 2 ≤ k + 1) hδ s hs hc
  have hd := fun v i => CylClass.fderiv_aux hk ((hc v).clm (p1wiCo E i)) hδ (T v i) (hT v i)
  have e : ∀ v i (w : ℝ × ℝ) p, fderiv ℝ (fun p => p1wiCo E i (s v p)) p w =
      p1wiCo E i (fderiv ℝ (s v) p w) := fun v i w p =>
    ((hc v).fderiv_clm (by omega) (p1wiCo E i) p w).symm
  let DS : (Fin (finrank ℝ E) → H (k + 1) hδ) →L[ℝ] (Fin (finrank ℝ E) → H k hδ) :=
    ContinuousLinearMap.pi fun i => (dsH k hδ).comp (ContinuousLinearMap.proj i)
  let DT : (Fin (finrank ℝ E) → H (k + 1) hδ) →L[ℝ] (Fin (finrank ℝ E) → H k hδ) :=
    ContinuousLinearMap.pi fun i => (dtH k hδ).comp (ContinuousLinearMap.proj i)
  have h1 : ∀ v, valAt hk hδ p (DS (T v)) = fderiv ℝ (s v) p (1, 0) := fun v =>
    valAt_eq (G := fun p => fderiv ℝ (s v) p (1, 0)) hk ((hc v).fderiv_s hk).cont
      ((hc v).fderiv_s hk).per (fun i => ((hd v i).1).trans
        (Eventually.of_forall fun p => e v i _ p)) p
  have h2 : ∀ v, valAt hk hδ p (DT (T v)) = fderiv ℝ (s v) p (0, 1) := fun v =>
    valAt_eq (G := fun p => fderiv ℝ (s v) p (0, 1)) hk ((hc v).fderiv_t hk).cont
      ((hc v).fderiv_t hk).per (fun i => ((hd v i).2).trans
        (Eventually.of_forall fun p => e v i _ p)) p
  refine ⟨?_, ?_⟩
  · simp only [← h1]
    exact (valAt hk hδ p).continuous.comp (DS.continuous.comp T.continuous)
  · simp only [← h2]
    exact (valAt hk hδ p).continuous.comp (DT.continuous.comp T.continuous)

end GWMemoir.General
