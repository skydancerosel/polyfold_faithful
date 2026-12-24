import GWMemoir.G2F3
import GWMemoir.G2D6
import GWMemoir.G2F1

/-!
# The natural orientation of `(τ, w) ↦ D_τ w` is invariant under the isomorphisms of tori

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 (p. 8) and
Theorem 4.6 (p. 101); 2021 book, Definitions 6.6.16, 12.5.4.

* `P1olEv.post`, `P1zbEvJ.post`, **`P1zbCx.post`**: the complex orientation for functions `T_z` is
  the one for `h_z ∘ T_{σ z}`, `h_z` with complex linear invertible derivatives.
* `G2fTr`: `(τ', w') = (M τ, w ∘ M⁻¹ + λ)`, `M ∈ SL₂(ℤ)`, `λ ∈ Λ`.
* **`g2f_auto`**: let `N` be a local isomorphism of the bundle over `{Re τ > 0} × Y` which carries
  the section to itself, is complex linear on the fibres, and satisfies `G2fTr` with some `M`, `λ`
  at every point.  Then `N` carries the natural orientation to itself.  Off a closed set without
  interior points `M` and `λ` are locally constant, so that `N` is holomorphic there.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter Module Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

universe u v

/-! ## 1. Composition of the functions with holomorphic maps -/

section Post

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S : Type}

/-- The chain rule for the derivatives of functions with values in `V`. -/
theorem P1olEv.post {x : X} {p : ChartPoint B x} {g : X → V} {L : ↥p.T → V}
    (hL : P1olEv p g L) {O : Set V} (hO : IsOpen O) {h : V → V} (hh : ContDiffOn ℝ ∞ h O)
    (hg : ∀ y, g y ∈ O)
    {A : V →L[ℝ] V} (hA : HasFDerivAt h A (g x)) :
    P1olEv p (fun y => h (g y)) fun v => A (L v) := by
  obtain ⟨W, hW, hWU, hz, h1, hv⟩ := hL
  have hOr : IsRelOpenInQuadrant (ScBanach.const V) univ O := relOpen_of_isOpen hO
  have hhs : IsScSmooth (E := ScBanach.const V) (F := ScBanach.const V) O h :=
    IsScSmooth.of_contDiffOn_finiteDimensional hOr.isScDomain hh
  have hm : MapsTo (fun u => g (p.c.φ.symm (r p.c.R u))) W O := fun _ _ => hg _
  have h2 := (theorem_1_3_1' hW.isScDomain hOr.isScDomain h1 hhs.isSc1 hm).1
  refine ⟨W, hW, hWU, hz, h2, fun v => ?_⟩
  have hx : (ScBanach.const V).toBase 1 (levelMap (E := p.c.φ.model.E) (F := ScBanach.const V)
      (fun u => g (p.c.φ.symm (r p.c.R u))) 1 p.z) = g x := by
    refine (h1.isSc0.toBase_levelMap hz).trans ?_
    exact congrArg g (p1ol_pt_z p)
  have h3 := scDeriv_comp hW.isScDomain hOr.isScDomain h1 hhs.isSc1 hm hz
  have h4 := scDeriv_eq_of_hasFDerivAt (E := ScBanach.const V) (F := ScBanach.const V) hOr
    hhs.isSc1 (z := levelMap (E := p.c.φ.model.E) (F := ScBanach.const V)
      (fun u => g (p.c.φ.symm (r p.c.R u))) 1 p.z)
    (by rw [ScBanach.mem_lvlSet, hx]; exact hg x) (D := A) (by rw [hx]; exact hA)
  rw [h4] at h3
  refine Eq.trans ?_ (congrArg (fun D : p.c.φ.model.E 0 →L[ℝ] V => D v.1) h3).symm
  exact congrArg A (hv v)

variable {j : V → V → V} {T T' : S → X → V}

/-- **The structure of the functions `T_z` is the one of the functions `h_z ∘ T_{σ z}`.** -/
theorem P1zbEvJ.post {x : X} {p : ChartPoint B x} {JT : ↥p.T →L[ℝ] ↥p.T}
    (H : P1zbEvJ j T p JT)
    {O : Set V} (hO : IsOpen O) (hT : ∀ z y, T z y ∈ O)
    {σ : S → S} (hσ : Surjective σ) {h : S → V → V} (hh : ∀ z, ContDiffOn ℝ ∞ (h z) O)
    {A : S → V →L[ℝ] V}
    (hA : ∀ z, HasFDerivAt (h z) (A z) (T (σ z) x)) (hAi : ∀ z, Injective (A z))
    (hAj : ∀ z v, A z (j (T (σ z) x) v) = j (T' z x) (A z v)) {N : Set X} (hN : IsOpen N)
    (hx : x ∈ N) (hTT : ∀ z, ∀ y ∈ N, T' z y = h z (T (σ z) y)) : P1zbEvJ j T' p JT := by
  have key : ∀ z (L : ↥p.T → V), P1olEv p (T (σ z)) L → P1olEv p (T' z) fun v => A z (L v) :=
    fun z L hL => (hL.post hO (hh z) (hT (σ z)) (hA z)).congr_of hN hx (hTT z)
  refine ⟨fun z => ?_, fun w w' hw => H.sep _ _ fun z L hL => ?_, fun z L hL v => ?_⟩
  · obtain ⟨L, hL⟩ := H.ex (σ z)
    exact ⟨_, key z L hL⟩
  · obtain ⟨z, rfl⟩ := hσ z
    exact hAi z (hw z _ (key z L hL))
  · obtain ⟨L₀, hL₀⟩ := H.ex (σ z)
    rw [hL.unique (key z L₀ hL₀)]
    exact (congrArg (A z) (H.isJ _ _ hL₀ v)).trans (hAj z _)

/-- **The complex orientation for the functions `T_z` is the one for `h_z ∘ T_{σ z}`.** -/
theorem P1zbCx.post {f : X → Y} {hf : B.IsScFredholmSection f}
    {J : ∀ x, (P ⁻¹' {x}) →L[ℝ] (P ⁻¹' {x})} {x : X} {hs : x ∈ PX.smoothSet}
    {o : Orx f hf x hs} (H : P1zbCx hf j T J x hs o)
    {O : Set V} (hO : IsOpen O) (hT : ∀ z y, T z y ∈ O)
    {σ : S → S} (hσ : Surjective σ) {h : S → V → V} (hh : ∀ z, ContDiffOn ℝ ∞ (h z) O)
    {A : S → V →L[ℝ] V}
    (hA : ∀ z, HasFDerivAt (h z) (A z) (T (σ z) x)) (hAi : ∀ z, Injective (A z))
    (hAj : ∀ z v, A z (j (T (σ z) x) v) = j (T' z x) (A z v)) {N : Set X} (hN : IsOpen N)
    (hx : x ∈ N) (hTT : ∀ z, ∀ y ∈ N, T' z y = h z (T (σ z) y)) : P1zbCx hf j T' J x hs o := by
  obtain ⟨JT, hE, hJT, hJK, hD, e⟩ := H
  exact ⟨JT, hE.post hO hT hσ hh hA hAi hAj hN hx hTT, hJT, hJK, hD, e⟩

end Post

/-! ## 2. The holomorphic maps `(τ, e) ↦ (M τ, e + λ)` -/

section Hol

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `(τ, e) ↦ (M τ, e + l)`. -/
def g2fh (M : SL2) (l : E) (v : ℂ × E) : ℂ × E := (g1yb_actC M v.1, v.2 + l)

theorem g2fh_contDiffOn (M : SL2) (l : E) :
    ContDiffOn ℝ ∞ (g2fh M l) {v : ℂ × E | 0 < v.1.re} := by
  refine ContDiffOn.prodMk ?_ (contDiff_snd.add contDiff_const).contDiffOn
  exact (g2d_actC_contDiffOn M).comp contDiff_fst.contDiffOn fun v hv => hv

theorem g2f_actC_hasDerivAt (M : SL2) {t : ℂ} (ht : 0 < t.re) :
    HasDerivAt (g1yb_actC M) ((g1yb_den M t ^ 2)⁻¹) t := by
  have hd := g1yb_den_ne' M ht
  have h1 : HasDerivAt (fun t : ℂ => (M.1 1 1 : ℂ) * t - (M.1 1 0 : ℂ) * Complex.I)
      (M.1 1 1 : ℂ) t := by
    simpa using ((hasDerivAt_id t).const_mul (M.1 1 1 : ℂ)).sub_const
      ((M.1 1 0 : ℂ) * Complex.I)
  have h2 : HasDerivAt (g1yb_den M) ((M.1 0 1 : ℂ) * Complex.I) t := by
    have h := (((hasDerivAt_id t).const_mul Complex.I).const_mul (M.1 0 1 : ℂ)).const_add
      (M.1 0 0 : ℂ)
    rw [mul_one] at h
    exact h
  refine (h1.div h2 hd).congr_deriv ?_
  have hdet : (M.1 0 0 : ℂ) * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    have := M.2
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  rw [inv_eq_one_div]
  congr 1
  simp only [g1yb_den]
  linear_combination hdet + (M.1 0 1 : ℂ) * M.1 1 0 * Complex.I_sq

/-- The derivative. -/
def g2fhD (M : SL2) (t : ℂ) : ℂ × E →L[ℝ] ℂ × E :=
  ((ContinuousLinearMap.toSpanSingleton ℂ ((g1yb_den M t ^ 2)⁻¹)).restrictScalars ℝ).prodMap
    (ContinuousLinearMap.id ℝ E)

lemma g2fhD_apply (M : SL2) (t : ℂ) (v : ℂ × E) :
    g2fhD M t v = (v.1 * (g1yb_den M t ^ 2)⁻¹, v.2) := by
  refine Prod.ext ?_ rfl
  change v.1 • (g1yb_den M t ^ 2)⁻¹ = _
  rw [smul_eq_mul]

theorem g2fh_hasFDerivAt (M : SL2) (l : E) {v : ℂ × E} (hv : 0 < v.1.re) :
    HasFDerivAt (g2fh M l) (g2fhD M v.1) v := by
  have h1 := ((g2f_actC_hasDerivAt M hv).hasFDerivAt.restrictScalars ℝ).comp v
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := E))
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := E) (p := v)).add_const l
  exact h1.prodMk h2

theorem g2fhD_injective (M : SL2) {t : ℂ} (ht : 0 < t.re) : Injective (g2fhD (E := E) M t) :=
  fun v v' h => by
    rw [g2fhD_apply, g2fhD_apply] at h
    have hd : (g1yb_den M t ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (g1yb_den_ne' M ht))
    exact Prod.ext (mul_right_cancel₀ hd (Prod.mk.inj h).1) (Prod.mk.inj h).2

/-- The derivative is complex linear. -/
theorem g2fhD_J (M : SL2) (t : ℂ) (J : E →L[ℝ] E) (v : ℂ × E) :
    g2fhD M t (g2fjL J v) = g2fjL J (g2fhD M t v) := by
  rw [g2fhD_apply, g2fhD_apply, g2fjL_apply, g2fjL_apply, mul_assoc]

/-- **The complex orientation for functions `T_z = (τ, w(z))` is the one for
`(M τ, w(σ z) + l)`.** -/
theorem P1zbCx.postM {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {PX : MPolyfold X} {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]
    {P : Y → X} [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
    {S : Type} {f : X → Y} {hf : B.IsScFredholmSection f}
    {JK : ∀ x, (P ⁻¹' {x}) →L[ℝ] (P ⁻¹' {x})} {x : X} {hs : x ∈ PX.smoothSet} {o : Orx f hf x hs}
    {J : E →L[ℝ] E} {T T' : S → X → ℂ × E} (H : P1zbCx hf (g2fj J) T JK x hs o)
    (hT : ∀ z y, 0 < (T z y).1.re) {σ : S → S} (hσ : Surjective σ) {M : SL2} {l : E} {N : Set X}
    (hN : IsOpen N) (hx : x ∈ N) (hTT : ∀ z, ∀ y ∈ N, T' z y = g2fh M l (T (σ z) y)) :
    P1zbCx hf (g2fj J) T' JK x hs o :=
  H.post (O := {v | 0 < v.1.re})
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst))
    hT hσ (h := fun _ => g2fh M l) (fun _ => g2fh_contDiffOn _ _)
    (A := fun z => g2fhD M (T (σ z) x).1)
    (fun _ => g2fh_hasFDerivAt M l (hT _ _)) (fun _ => g2fhD_injective _ (hT _ _))
    (fun _ v => g2fhD_J _ _ J v) hN hx hTT

end Hol

/-! ## 3. Finite covers by closed sets -/

/-- One of finitely many closed sets which cover a nonempty space has interior points. -/
theorem g2f_exists_interior {X ι : Type*} [TopologicalSpace X] [Nonempty X] {s : Set ι}
    (hs : s.Finite) {A : ι → Set X} (hA : ∀ i, IsClosed (A i)) (hc : ∀ x, ∃ i ∈ s, x ∈ A i) :
    ∃ i ∈ s, (interior (A i)).Nonempty := by
  by_contra hne
  push Not at hne
  have key : ∀ t : Set ι, t.Finite → t ⊆ s → interior (⋃ i ∈ t, A i) = ∅ := by
    intro t ht
    induction t, ht using Set.Finite.induction_on with
    | empty => intro _; simp
    | @insert a t _ htf ih =>
      intro hts
      rw [biUnion_insert]
      rw [interior_union_isClosed_of_interior_empty (hA a)
        (ih fun i hi => hts (mem_insert_of_mem _ hi))]
      exact hne a (hts (mem_insert _ _))
  have h1 : ⋃ i ∈ s, A i = univ := eq_univ_of_forall fun x => by
    obtain ⟨i, hi, hx⟩ := hc x
    exact mem_biUnion hi hx
  have h2 := key s hs subset_rfl
  rw [h1, interior_univ] at h2
  exact (univ_nonempty (α := X)).ne_empty h2

/-! ## 4. The invariance -/

section Auto

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Y Z : ScBanach} {R : Y 0 →ₗ[ℝ] (G1yaT → E)} {S : Z 0 →ₗ[ℝ] (G1yaT → E)}
  (Λ : AddSubgroup E)

variable (R) in
/-- **`(τ', w') = (M τ, w ∘ M⁻¹ + l)`.** -/
def G2fTr (M : SL2) (l : E) (x y : g2b_dom Y) : Prop :=
  y.1.1 = g1yb_actC M x.1.1 ∧ ∀ z, R y.1.2 (g1yb_sl M z) = R x.1.2 z + l

/-- The shape `τ` of a point `(τ, w)`. -/
def g2fsh (x : g2b_dom Y) : G1ybSh := ⟨x.1.1, x.2⟩

lemma g2fsh_continuous : Continuous (g2fsh (Y := Y)) :=
  g1yb_isOpenEmbedding_val.isInducing.continuous_iff.2
    (continuous_fst.comp continuous_subtype_val)

lemma G2fTr.sh {M : SL2} {l : E} {x y : g2b_dom Y} (h : G2fTr R M l x y) :
    M • g2fsh x = g2fsh y := G1ybSh.ext ((g1yb_act_val M _).trans h.1.symm)

lemma g2f_sl_inv (M : SL2) (z : G1yaT) : g1yb_sl M (g1yb_sl M⁻¹ z) = z := by
  rw [← g1yb_sl_mul, mul_inv_cancel, g1yb_sl_one]

/-- The inverse relation. -/
lemma G2fTr.symm {M : SL2} {l : E} {x y : g2b_dom Y} (h : G2fTr R M l x y) :
    G2fTr R M⁻¹ (-l) y x := by
  refine ⟨?_, fun z => ?_⟩
  · have := congrArg G1ybSh.val (eq_inv_smul_iff.2 h.sh)
    exact this.trans (g1yb_act_val M⁻¹ _)
  · have := h.2 (g1yb_sl M⁻¹ z)
    rw [g2f_sl_inv] at this
    rw [this, add_neg_cancel_right]

/-- The functions `T_z` at `(τ, w)` in terms of the ones at `(τ', w')`. -/
lemma G2fTr.fT {M : SL2} {l : E} {x y : g2b_dom Y} (h : G2fTr R M l x y) (z : G1yaT) :
    g2fT R z x = g2fh M⁻¹ (-l) (g2fT R (g1yb_sl M z) y) := by
  refine Prod.ext h.symm.1 ?_
  have h4 := h.symm.2 (g1yb_sl M z)
  rw [← g1yb_sl_mul, inv_mul_cancel, g1yb_sl_one] at h4
  exact h4

variable (hY : G2bRd Y 3 R) (hZ : G2bRd Z 2 S) {J : E →L[ℝ] E} (hJ : ∀ x, J (J x) = -x)
  (u₀ : g2b_dom Y)

local notation "PB" => LocalBundle.basePolyfold (relOpen_of_isOpen (g2b_isOpen_dom (Y := Y))) u₀
local notation "BB" => LocalBundle.bundle Z (relOpen_of_isOpen (g2b_isOpen_dom (Y := Y))) u₀
local notation "SEC" => LocalBundle.sec (U := g2b_dom Y) (g2b_sec hY hZ J)

include hY in
/-- **Near some point of every open set `M` and `l` are constant**, for a continuous family of
isomorphisms `x ↦ ϕ(x)` of tori. -/
theorem g2f_tr_locconst (hΛ : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ ‖v‖) {U : Set (g2b_dom Y)}
    {ϕ : g2b_dom Y → g2b_dom Y} (hϕ : ContinuousOn ϕ U)
    (hT : ∀ y ∈ U, ∃ (M : SL2) (l : E), l ∈ Λ ∧ G2fTr R M l y (ϕ y)) {C : Set (g2b_dom Y)}
    (hC : IsOpen C) (hCU : C ⊆ U) (hCn : C.Nonempty) :
    ∃ (O : Set (g2b_dom Y)) (M : SL2) (l : E), IsOpen O ∧ O.Nonempty ∧ O ⊆ C ∧
      ∀ y ∈ O, G2fTr R M l y (ϕ y) := by
  obtain ⟨a, ha⟩ := hCn
  obtain ⟨K, hK, hKa⟩ := exists_compact_mem_nhds (g2fsh a)
  obtain ⟨K', hK', hKa'⟩ := exists_compact_mem_nhds (g2fsh (ϕ a))
  have hϕC := hϕ.mono hCU
  have hshϕ : ContinuousOn (fun y => g2fsh (ϕ y)) C := g2fsh_continuous.comp_continuousOn hϕC
  -- a smaller open set where only finitely many `M` occur
  let C₁ : Set (g2b_dom Y) := (C ∩ (fun y => g2fsh (ϕ y)) ⁻¹' interior K') ∩
    g2fsh ⁻¹' interior K
  have hC₁ : IsOpen C₁ := (hshϕ.isOpen_inter_preimage hC isOpen_interior).inter
    (isOpen_interior.preimage g2fsh_continuous)
  have haC₁ : a ∈ C₁ := ⟨⟨ha, mem_interior_iff_mem_nhds.2 hKa'⟩, mem_interior_iff_mem_nhds.2 hKa⟩
  have hC₁C : C₁ ⊆ C := fun y hy => hy.1.1
  have : Nonempty C₁ := ⟨⟨a, haC₁⟩⟩
  have hc : Continuous fun y : C₁ => ϕ y :=
    continuousOn_iff_continuous_domRestrict.1 (hϕC.mono hC₁C)
  -- the closed sets
  let d : C₁ → E := fun y => R (ϕ y).1.2 0 - R y.1.1.2 0
  have hev : ∀ z, Continuous fun x : g2b_dom Y => R x.1.2 z := fun z =>
    (hY.cont z).comp (continuous_snd.comp continuous_subtype_val)
  have hd : Continuous d := ((hev 0).comp hc).sub ((hev 0).comp continuous_subtype_val)
  have hdl : ∀ (y : C₁) (M : SL2) (l : E), G2fTr R M l y (ϕ y) → l = d y := fun y M l h => by
    have h1 := h.2 0
    rw [show g1yb_sl M (0 : G1yaT) = 0 from g1yb_sl_zero M] at h1
    exact eq_sub_of_add_eq' h1.symm
  let F : SL2 → Set C₁ := fun M => {y | M • g2fsh y.1 = g2fsh (ϕ y)} ∩
    ⋂ z, {y : C₁ | R (ϕ y).1.2 (g1yb_sl M z) = R y.1.1.2 z + d y}
  have hFc : ∀ M, IsClosed (F M) := fun M => by
    refine IsClosed.inter (isClosed_eq ?_ (g2fsh_continuous.comp hc)) (isClosed_iInter fun z =>
      isClosed_eq ((hev _).comp hc) (((hev z).comp continuous_subtype_val).add hd))
    exact (continuous_const_smul M).comp (g2fsh_continuous.comp continuous_subtype_val)
  have hFT : ∀ M (y : C₁), y ∈ F M → G2fTr R M (d y) y (ϕ y) := fun M y hy =>
    ⟨((g1yb_act_val M _).symm.trans (congrArg G1ybSh.val hy.1)).symm, fun z => mem_iInter.1 hy.2 z⟩
  obtain ⟨M, -, y₀, hy₀⟩ := g2f_exists_interior (g1yb_finite_meet hK hK') hFc fun y => by
    obtain ⟨M, l, hl, h⟩ := hT y.1 (hCU (hC₁C y.2))
    refine ⟨M, ⟨g2fsh (ϕ y), ⟨g2fsh y.1, interior_subset y.2.2, h.sh⟩,
      interior_subset y.2.1.2⟩, h.sh, mem_iInter.2 fun z => ?_⟩
    rw [mem_ofPred_eq, ← hdl y M l h]
    exact h.2 z
  have hdΛ : ∀ y, d y ∈ Λ := fun y => by
    obtain ⟨M, l, hl, h⟩ := hT y.1 (hCU (hC₁C y.2))
    rw [← hdl y M l h]; exact hl
  let O : Set C₁ := interior (F M) ∩ d ⁻¹' ball (d y₀) 1
  have hO : IsOpen O := isOpen_interior.inter (isOpen_ball.preimage hd)
  refine ⟨Subtype.val '' O, M, d y₀, hC₁.isOpenMap_subtype_val _ hO,
    ⟨y₀, y₀, ⟨hy₀, mem_ball_self one_pos⟩, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact hC₁C y.2
  · rintro _ ⟨y, hy, rfl⟩
    have e : d y = d y₀ := by
      by_contra hne
      have h1 := hΛ _ (Λ.sub_mem (hdΛ y) (hdΛ y₀)) (sub_ne_zero.2 hne)
      have h2 : ‖d y - d y₀‖ < 1 := mem_ball_iff_norm.1 hy.2
      exact absurd h1 (not_le.2 h2)
    rw [← e]
    exact hFT M y (interior_subset hy.1)

/-- The invariance at a point near which `M` and `l` are constant. -/
theorem g2f_auto_at (hsec : (BB).HasScPlusSectionsThrough) (hft : (BB).IsScFredholmSectionTame SEC)
    {o : ∀ x (hs : x ∈ (PB).smoothSet), Orx SEC hft.toIsScFredholmSection x hs}
    (hcx : ∀ x hs, P1zbCx (B := BB) hft.toIsScFredholmSection (g2fj J) (g2fT R) (g2fJF hZ J) x hs
      (o x hs)) {U U' : Set (g2b_dom Y)} (N : LocalIso BB BB U U')
    (hN : EqOn SEC (N.Ψ ∘ SEC ∘ N.ϕ) U)
    (hNJ : ∀ a ∈ U, ∀ (v : LocalBundle.proj (E := parDom ℂ Y) (U := g2b_dom Y) (F := Z) ⁻¹' {a})
      (w : LocalBundle.proj (E := parDom ℂ Y) (U := g2b_dom Y) (F := Z) ⁻¹' {N.ϕ a}),
      N.Φ v = w → N.Φ (g2fJF hZ J a v) = g2fJF hZ J _ w)
    {y : g2b_dom Y} (hyU : y ∈ U) (hys : y ∈ (PB).smoothSet) {O : Set (g2b_dom Y)} (hO : IsOpen O)
    (hyO : y ∈ O) {M : SL2} {l : E} (hTr : ∀ y ∈ O, G2fTr R M l y (N.ϕ y)) :
    N.orxVia hft.toIsScFredholmSection hft.toIsScFredholmSection hN hsec hsec hyU hys
      (o (N.ϕ y) ((N.mem_smoothSet_iff hyU).1 hys)) = o y hys := by
  have h1 := P1zbCx.via (j := g2fj J) (T := fun z b => g2fT R z (N.ϕ b)) (T' := g2fT R)
    (J := g2fJF hZ J) (J' := g2fJF hZ J) (hf := hft.toIsScFredholmSection)
    (Λ := N) hN hsec hsec (fun _ _ _ => rfl) hNJ hyU hys (hcx (N.ϕ y) _)
  have e7 : ∀ z, ∀ b ∈ O, g2fT R z b = g2fh M⁻¹ (-l) (g2fT R (g1yb_sl M z) (N.ϕ b)) :=
    fun z b hb' => (hTr b hb').fT z
  exact (h1.postM (T' := g2fT R) (fun _ b => (N.ϕ b).2) (σ := g1yb_sl M)
    (fun z => ⟨_, g2f_sl_inv M z⟩) hO hyO e7).unique (hcx y hys)

/-- **The natural orientation is invariant under the local isomorphisms of the bundle which cover
isomorphisms of tori**, carry the section to itself and are complex linear on the fibres. -/
theorem g2f_auto (hΛ : ∀ v ∈ Λ, v ≠ 0 → 1 ≤ ‖v‖) (hX : (PB).IsTame)
    (hb : (PB).AdmitsBumpFunctions) (hft : (BB).IsScFredholmSectionTame SEC)
    {o : ∀ x (hs : x ∈ (PB).smoothSet), Orx SEC hft.toIsScFredholmSection x hs}
    (ho : P1onIsSectionOr hft o)
    (hcx : ∀ x hs, P1zbCx (B := BB) hft.toIsScFredholmSection (g2fj J) (g2fT R) (g2fJF hZ J) x hs
      (o x hs)) {U U' : Set (g2b_dom Y)} (N : LocalIso BB BB U U')
    (hN : EqOn SEC (N.Ψ ∘ SEC ∘ N.ϕ) U)
    (hNJ : ∀ a ∈ U, ∀ (v : LocalBundle.proj (E := parDom ℂ Y) (U := g2b_dom Y) (F := Z) ⁻¹' {a})
      (w : LocalBundle.proj (E := parDom ℂ Y) (U := g2b_dom Y) (F := Z) ⁻¹' {N.ϕ a}),
      N.Φ v = w → N.Φ (g2fJF hZ J a v) = g2fJF hZ J _ w)
    (hT : ∀ y ∈ U, ∃ (M : SL2) (l : E), l ∈ Λ ∧ G2fTr R M l y (N.ϕ y)) {a : g2b_dom Y}
    (ha : a ∈ U) (hs : a ∈ (PB).smoothSet) :
    N.orxVia hft.toIsScFredholmSection hft.toIsScFredholmSection hN hb.hasScPlusSectionsThrough
      hb.hasScPlusSectionsThrough ha hs (o (N.ϕ a) ((N.mem_smoothSet_iff ha).1 hs)) = o a hs := by
  have hsec : (BB).HasScPlusSectionsThrough := hb.hasScPlusSectionsThrough
  let C := connectedComponentIn U a
  have hC : IsOpen C := (PB).isOpen_connectedComponentIn N.isOpen_U a
  have hCU : C ⊆ U := connectedComponentIn_subset _ _
  have haC : a ∈ C := mem_connectedComponentIn ha
  have hCc : IsConnected C := isConnected_connectedComponentIn_iff.2 ha
  obtain ⟨O, M, l, hO, hOn, hOC, hTr⟩ := g2f_tr_locconst Λ hY hΛ N.base.isScSmoothOn.continuousOn
    hT hC hCU ⟨a, haC⟩
  obtain ⟨y₁, hyO⟩ := p1oh_exists_smooth (PX := PB) hO hOn
  have hys := (PB).smoothVal_mem y₁
  revert hyO hys
  generalize (PB).smoothVal y₁ = y
  intro hyO hys
  have hyU : y ∈ U := hCU (hOC hyO)
  have h3 := g2f_auto_at hY hZ u₀ hsec hft hcx N hN hNJ hyU hys hO hyO hTr
  -- continuity
  have c := p1on_isContOrOn_pullOrx hX hb hft hX hb hft N hN ho
  have c' := (p1on_isSectionOr_iff hX hb hft o).1 ho
  have hp : ∀ x (hx : x ∈ U) hs, N.pullOrx hft.toIsScFredholmSection hft.toIsScFredholmSection hN
      hsec hsec o x hs = N.orxVia hft.toIsScFredholmSection hft.toIsScFredholmSection hN hsec
        hsec hx hs (o (N.ϕ x) ((N.mem_smoothSet_iff hx).1 hs)) := fun x hx hs => dif_pos hx
  rw [← hp a ha hs]
  exact p1oh_or_eq_of_eq _ c c' hC hCc hCU (subset_univ _) (hOC hyO) haC hys hs
    ((hp y hyU hys).trans h3)

end Auto

end GWMemoir
