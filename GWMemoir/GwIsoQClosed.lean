import GWMemoir.Comp51

/-!
# Closed-graph tools for the splicing estimate, and admissible families of compositions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the splicing
isomorphism, pp. 45–47), Appendix 5.1, Theorem 5.1 (p. 137) and Lemma 5.2, used for the locally
uniform bound behind Theorem 3.13 at the self-node (`GwIsoMixU_PreBound`).

The splicing estimate factors as `v ↦ Out (Sh_b (In v))`: a reading `In` of the section `η_v` in
the logarithmic coordinates of the neck, a family `Sh_b` of multiplications and compositions on
the cylinder which carries all the dependence on the gluing parameter `b`, and a splicing `Out`
at the parameter `a₀`.  The readings `In` and `Out` do not depend on `b`, so their bounds
need not be explicit: it suffices that they are linear with closed graph.  This file provides the
two closed-graph criteria that occur, and shows that the families of Theorem 5.1 have the two
properties required of `Sh_b` (a locally uniform bound and strong continuity).

* **`gwIsoQ_continuous_of_sep`**: a linear map between Banach spaces is continuous when its
  composites with a separating family of continuous linear maps are continuous.
* **`gwIsoQ_ae_limit`**: if `u_n → u` in `H^{m,δ}(ℝ × S¹)`, `u_n = F_n` almost everywhere and
  `F_n → F` pointwise, then `u = F` almost everywhere.
* **`gwIsoQ_continuous_of_ae`**: a linear map `T : X → H^{m,δ}` from a Banach space is continuous
  when `T x = F x` almost everywhere for functions `F x` that depend continuously on `x` at every
  point of the cylinder.
* **`gwIsoQ_c51_loc`**: for a family `(b_p, ψ_p)` with the hypotheses `c51_Hyp` of Theorem 5.1,
  the operators `u ↦ b_p · (u ∘ ψ̄_p)` on `H^{k,δ}` are bounded uniformly for `p` near each
  `p₀ ∈ B`, and `p ↦ b_p · (u ∘ ψ̄_p)` is continuous at `p₀` for every `u`.
* `gwIsoQ_loc_comp`, `gwIsoQ_loc_param`, `gwIsoQ_loc_add`: the two properties pass to
  `Out ∘ Sh_p ∘ In`, to reparametrised families `Sh_{p(b)}` with `p` continuous, and to sums.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Function Filter Topology
open scoped ContDiff
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Two closed-graph criteria -/

section ClosedGraph

variable {X Y G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*}

/-- **Closed graph through a separating family**: if continuous linear maps `ev i : Y → G`
separate the points of `Y` and every `x ↦ ev i (T x)` is continuous, the linear map `T` is
continuous. -/
theorem gwIsoQ_continuous_of_sep (ev : ι → Y →L[ℝ] G)
    (hsep : ∀ y y' : Y, (∀ i, ev i y = ev i y') → y = y') (T : X →ₗ[ℝ] Y)
    (hT : ∀ i, Continuous fun x => ev i (T x)) : Continuous T := by
  refine T.continuous_of_isClosed_graph ?_
  have e : (T.graph : Set (X × Y)) = ⋂ i, {p : X × Y | ev i p.2 = ev i (T p.1)} := by
    ext p
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h i => by rw [h], fun h => hsep _ _ h⟩
  rw [e]
  exact isClosed_iInter fun i =>
    isClosed_eq ((ev i).continuous.comp continuous_snd) ((hT i).comp continuous_fst)

/-- The same, as a bounded linear operator. -/
def gwIsoQ_clmOfSep (ev : ι → Y →L[ℝ] G)
    (hsep : ∀ y y' : Y, (∀ i, ev i y = ev i y') → y = y') (T : X →ₗ[ℝ] Y)
    (hT : ∀ i, Continuous fun x => ev i (T x)) : X →L[ℝ] Y :=
  ⟨T, gwIsoQ_continuous_of_sep ev hsep T hT⟩

lemma gwIsoQ_clmOfSep_apply (ev : ι → Y →L[ℝ] G)
    (hsep : ∀ y y' : Y, (∀ i, ev i y = ev i y') → y = y') (T : X →ₗ[ℝ] Y)
    (hT : ∀ i, Continuous fun x => ev i (T x)) (x : X) :
    gwIsoQ_clmOfSep ev hsep T hT x = T x := rfl

end ClosedGraph

section AeLimit

variable {m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

/-- **Limits in `H^{m,δ}` and pointwise limits agree almost everywhere**: if `u_n → u` in
`H^{m,δ}(ℝ × S¹)`, `u_n = F_n` almost everywhere and `F_n(x) → F(x)` for every `x`, then
`u = F` almost everywhere. -/
theorem gwIsoQ_ae_limit {u : ℕ → H m hδ} {u₀ : H m hδ} (hu : Tendsto u atTop (𝓝 u₀))
    {F : ℕ → ℝ × ℝ → ℝ} {F₀ : ℝ × ℝ → ℝ}
    (hF : ∀ n, (valCLM m hδ (u n) : ℝ × ℝ → ℝ) =ᵐ[cyl] F n)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (F₀ x))) :
    (valCLM m hδ u₀ : ℝ × ℝ → ℝ) =ᵐ[cyl] F₀ := by
  have hL : Tendsto (fun n => valCLM m hδ (u n)) atTop (𝓝 (valCLM m hδ u₀)) :=
    ((valCLM m hδ).continuous.tendsto u₀).comp hu
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂cyl, ∀ n, (valCLM m hδ (u n) : ℝ × ℝ → ℝ) x = F n x := ae_all_iff.2 hF
  filter_upwards [hae, hall] with x hx hx'
  have h1 : Tendsto (fun i => F (ns i) x) atTop (𝓝 ((valCLM m hδ u₀ : ℝ × ℝ → ℝ) x)) := by
    refine hx.congr fun i => ?_
    exact hx' (ns i)
  exact tendsto_nhds_unique h1 ((hlim x).comp hns.tendsto_atTop)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Closed graph into `H^{m,δ}` through almost everywhere representatives**: a linear map
`T : X → H^{m,δ}` from a Banach space is continuous when `T x = F x` almost everywhere and
`x ↦ F x p` is continuous for every point `p` of the cylinder. -/
theorem gwIsoQ_continuous_of_ae (T : X →ₗ[ℝ] H m hδ) (F : X → ℝ × ℝ → ℝ)
    (hT : ∀ x, (valCLM m hδ (T x) : ℝ × ℝ → ℝ) =ᵐ[cyl] F x)
    (hF : ∀ p, Continuous fun x => F x p) : Continuous T := by
  refine T.continuous_of_seq_closed_graph fun u x y hu hTu => ?_
  have h1 := gwIsoQ_ae_limit hTu (fun n => hT (u n))
    (fun p => ((hF p).tendsto x).comp hu)
  apply valCLM_injective (m := m) (hδ := hδ)
  exact Lp.ext (h1.trans (hT x).symm)

/-- The same, as a bounded linear operator. -/
def gwIsoQ_clmOfAe (T : X →ₗ[ℝ] H m hδ) (F : X → ℝ × ℝ → ℝ)
    (hT : ∀ x, (valCLM m hδ (T x) : ℝ × ℝ → ℝ) =ᵐ[cyl] F x)
    (hF : ∀ p, Continuous fun x => F x p) : X →L[ℝ] H m hδ :=
  ⟨T, gwIsoQ_continuous_of_ae T F hT hF⟩

lemma gwIsoQ_clmOfAe_apply (T : X →ₗ[ℝ] H m hδ) (F : X → ℝ × ℝ → ℝ)
    (hT : ∀ x, (valCLM m hδ (T x) : ℝ × ℝ → ℝ) =ᵐ[cyl] F x)
    (hF : ∀ p, Continuous fun x => F x p) (x : X) : gwIsoQ_clmOfAe T F hT hF x = T x := rfl

end AeLimit

/-! ## 2. Locally uniformly bounded, strongly continuous families -/

section Loc

variable {Λ Λ' : Type*} [TopologicalSpace Λ] [TopologicalSpace Λ']
  {X Y Z V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- **The two properties required of the family `Sh_b` at `a`**: the operator norms are bounded
for `b` near `a`, and `b ↦ Sh_b z` is continuous at `a` for every `z`. -/
def GwIsoQ_Loc (T : Λ → X →L[ℝ] Y) (a : Λ) : Prop :=
  (∃ C : ℝ, ∀ᶠ b in 𝓝 a, ‖T b‖ ≤ C) ∧ ∀ x, ContinuousAt (fun b => T b x) a

/-- **Composition with two bounded operators**: `Out ∘ Sh_b ∘ In`. -/
theorem gwIsoQ_loc_comp {T : Λ → X →L[ℝ] Y} {a : Λ} (h : GwIsoQ_Loc T a) (In : V →L[ℝ] X)
    (Out : Y →L[ℝ] Z) : GwIsoQ_Loc (fun b => Out.comp ((T b).comp In)) a := by
  obtain ⟨⟨C, hC⟩, hc⟩ := h
  refine ⟨⟨‖Out‖ * C * ‖In‖, ?_⟩, fun x => ?_⟩
  · filter_upwards [hC] with b hb
    refine (Out.opNorm_comp_le _).trans ?_
    have h1 := (T b).opNorm_comp_le In
    have h2 : ‖(T b).comp In‖ ≤ C * ‖In‖ :=
      h1.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    calc ‖Out‖ * ‖(T b).comp In‖ ≤ ‖Out‖ * (C * ‖In‖) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = _ := by ring
  · exact Out.continuous.continuousAt.comp (hc (In x))

/-- **Reparametrisation**: if `T` has the two properties at `p a` and `p` is continuous at `a`,
then `b ↦ T (p b)` has them at `a`. -/
theorem gwIsoQ_loc_param {T : Λ' → X →L[ℝ] Y} {p : Λ → Λ'} {a : Λ} (h : GwIsoQ_Loc T (p a))
    (hp : ContinuousAt p a) : GwIsoQ_Loc (fun b => T (p b)) a := by
  obtain ⟨⟨C, hC⟩, hc⟩ := h
  exact ⟨⟨C, hp.eventually hC⟩, fun x => (hc x).comp hp⟩

/-- **Sums.** -/
theorem gwIsoQ_loc_add {T T' : Λ → X →L[ℝ] Y} {a : Λ} (h : GwIsoQ_Loc T a)
    (h' : GwIsoQ_Loc T' a) : GwIsoQ_Loc (fun b => T b + T' b) a := by
  obtain ⟨⟨C, hC⟩, hc⟩ := h
  obtain ⟨⟨C', hC'⟩, hc'⟩ := h'
  refine ⟨⟨C + C', ?_⟩, fun x => (hc x).add (hc' x)⟩
  filter_upwards [hC, hC'] with b hb hb'
  exact (norm_add_le _ _).trans (add_le_add hb hb')

/-- A constant family has the two properties. -/
theorem gwIsoQ_loc_const (T : X →L[ℝ] Y) (a : Λ) : GwIsoQ_Loc (fun _ => T) a :=
  ⟨⟨‖T‖, Eventually.of_forall fun _ => le_rfl⟩, fun _ => continuousAt_const⟩

end Loc

/-! ## 3. The families of Theorem 5.1 -/

section C51

open GWMemoir.Comp51

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {B : Set P} {b : P × (ℝ × ℝ) → ℝ} {Ψ : P × (ℝ × ℝ) → ℝ × ℝ}

/-- **The families of Theorem 5.1 are admissible**: under `c51_Hyp B b Ψ`, for every `p₀ ∈ B` the
operators `u ↦ b_p · (u ∘ ψ̄_p)` on `H^{k,δ}(ℝ × S¹)` are bounded uniformly for `p` near `p₀`
((5.20), `c51_local_bound`), and `p ↦ b_p · (u ∘ ψ̄_p)` is continuous at `p₀` for every `u`
(Lemma 5.2: on test functions, then by density and the uniform bound). -/
theorem gwIsoQ_c51_loc (h : c51_Hyp B b Ψ) {p₀ : P} (hp₀ : p₀ ∈ B) (k : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    GwIsoQ_Loc (fun p => c51_opH (fun x => Ψ (p, x)) k hδ (fun x => b (p, x))) p₀ := by
  obtain ⟨C, hC⟩ := c51_local_bound h hp₀ k hδ
  refine ⟨⟨C, hC⟩, fun u => ?_⟩
  have hj := GWMemoir.Neck.continuousAt_apply_of_dense
    (fun p => c51_opH (fun x => Ψ (p, x)) k hδ (fun x => b (p, x))) hC (dense_test k hδ)
    (by
      rintro _ ⟨φ, hφ, rfl⟩
      exact c51_continuousAt_test h hp₀ k hδ hφ) u
  exact hj.comp (f := fun p => (p, u)) (x := p₀) (Continuous.prodMk_left u).continuousAt

end C51

end GWMemoir
