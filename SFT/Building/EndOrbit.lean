import SFT.Building.EndAsymptotics
import SFT.Building.EndCylinderIndex

/-!
# The asymptotic form at a periodic orbit, and examples

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §6.3 and Definition 18.21.  `isScFredholm_of_ends`
needs an asymptotic form of the operator at each puncture.  Here it is constructed for the linearized operator along every map which is
asymptotic to periodic orbits, with weights which are admissible for these orbits; nothing else is assumed.

* `end_of_lim_p`, `end_of_lim_m`: convergence with all derivatives, with the weights `δ_m`, is convergence in every class of the system.
* `LimData`: the limits of an operator on the cylinder at one end; `LimData.form_p`, `LimData.form_m`: the asymptotic forms at the two points
  of the sphere.
* **`exists_limData`**: the limits at a periodic orbit, and the condition on the eigenvalues for an admissible weight.
* **`AsymMap₂.isScFredholm_sphere`**: the linearized operator on the sphere with weights is sc-Fredholm, with an index which does not depend on the
  level; `trivCyl₂_isScFredholm`: the trivial cylinder.
* `punctured`: a noded surface with punctures at a finite set of points; `isScFredholm_const`: the operator in the trivial bundle on a noded
  surface with weights.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (IsSymm IsLoopSmooth EndLim CROp chi smoothW_chi_mul IsEigenLoop mem_specSet_iff_loop)

local notation "S¹" => AddCircle (1 : ℝ)
local notation "μc" => Polyfold.CylinderSobolev.cyl

noncomputable section

namespace SFT

/-! ## 1. Convergence with all derivatives and the classes at an end -/

section Conv

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {δ : ℕ → ℝ} {k : ℕ}

lemma end_sum {ι : Type} (s : Finset ι) {d : ℝ} (hd : 0 ≤ d) {f : ι → ℝ × ℝ → V} (h : ∀ i ∈ s, P1WiEnd k d (f i)) : P1WiEnd k d fun p => ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using EndSystem.EndBundle.end_zero (E := V) hd
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The classes can be tested with linear functions. -/
lemma end_of_scalar {d : ℝ} (hd : 0 ≤ d) {f : ℝ × ℝ → V} (h : ∀ ℓ : V →L[ℝ] ℝ, P1WiEnd k d fun p => ℓ (f p)) : P1WiEnd k d f :=
  (end_sum Finset.univ hd fun i _ => (h (p1wiCo V i)).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (finBasis ℝ V i))).congr (s₁ := 0) fun p _ => p1wiCo_sum (f p)

lemma evC_mkH (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d) {f : ℝ × ℝ → ℝ} (hf : SmoothW d f) : evC hk (mkH k hd hf) = f :=
  evC_eq hk _ hf.smPer.1.continuous hf.smPer.2 (val_mkH hf)

/-- **At the end `s → ∞`.** -/
theorem end_of_lim_p (hδ : StrictMono δ) {f : ℝ × ℝ → V} {g : ℝ → V} (h : EndLim δ (Ici 0) f g) (hf : ∀ s t, f (s, t + 1) = f (s, t)) (hg : ∀ t, g (t + 1) = g t)
    (k m : ℕ) : P1WiEnd k (δ m) fun p => f p - g p.2 := by
  refine P1WiEnd.mono (Nat.le_add_right k 2) (end_of_scalar (h.pos m).le fun ℓ => ?_)
  have h1 : EndLim δ (Fredholm.half true) (fun p => ℓ (f p - g p.2)) fun _ => 0 :=
    ((h.sub (EndLim.of_t h.pos h.smooth_lim)).clm ℓ).congr rfl (funext fun t => by simp)
  have h2 := smoothW_chi_mul true hδ h1 (fun s t => by simp only [hf, hg]) m
  have h3 := end_evC (k := k + 2) (by omega) (mkH (k + 2) (h.pos m).le h2)
  rw [evC_mkH] at h3
  exact h3.congr (s₁ := 1) fun p hp => by rw [chi_true_one hp, one_mul]

/-- **At the end `s → -∞`.** -/
theorem end_of_lim_m (hδ : StrictMono δ) {f : ℝ × ℝ → V} {g : ℝ → V} (h : EndLim δ (Iic 0) f g) (hf : ∀ s t, f (s, t + 1) = f (s, t)) (hg : ∀ t, g (t + 1) = g t)
    (k m : ℕ) : P1WiEnd k (δ m) fun p => f (-p) - g (-p.2) := by
  refine P1WiEnd.mono (Nat.le_add_right k 2) (end_of_scalar (h.pos m).le fun ℓ => ?_)
  have h1 : EndLim δ (Fredholm.half false) (fun p => ℓ (f p - g p.2)) fun _ => 0 :=
    ((h.sub (EndLim.of_t h.pos h.smooth_lim)).clm ℓ).congr rfl (funext fun t => by simp)
  have h2 := smoothW_chi_mul false hδ h1 (fun s t => by simp only [hf, hg]) m
  have h3 := end_evC (k := k + 2) (by omega) (GWMemoir.Neck.reflH 0 0 (mkH (k + 2) (h.pos m).le h2))
  rw [evC_refl, evC_mkH] at h3
  exact h3.congr (s₁ := 1) fun p hp => by rw [Prod.fst_neg, chi_neg, chi_true_one hp, one_mul]; rfl

end Conv

/-! ## 2. The limits of an operator on the cylinder -/

section Refl

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J : ComplexStr V}

/-- `t ↦ -S(-t)`. -/
def negLoop (S : C(S¹, V →L[ℝ] V)) : C(S¹, V →L[ℝ] V) := ⟨fun x => -S (-x), (S.continuous.comp continuous_neg).neg⟩

lemma isSymm_negLoop {S : C(S¹, V →L[ℝ] V)} (h : IsSymm S) : IsSymm (negLoop S) := fun x u v => by
  change ⟪-S (-x) u, v⟫ = ⟪u, -S (-x) v⟫
  rw [inner_neg_left, inner_neg_right, h]

lemma isLoopSmooth_negLoop {S : C(S¹, V →L[ℝ] V)} (h : IsLoopSmooth S) : IsLoopSmooth (negLoop S) := by
  have h1 : (fun t : ℝ => negLoop S (t : S¹)) = fun t : ℝ => -S ((-t : ℝ) : S¹) := funext fun t => by rw [AddCircle.coe_neg]; rfl
  rw [IsLoopSmooth, h1]
  exact (ContDiff.comp (g := fun t : ℝ => S (t : S¹)) h contDiff_neg).neg

/-- **The reversed loop has the eigenvalues `-μ`.** -/
lemma neg_mem_spec {S : C(S¹, V →L[ℝ] V)} {μ : ℝ} (h : μ ∈ specSet (Fredholm.asymOp J (negLoop S))) : -μ ∈ specSet (Fredholm.asymOp J S) := by
  obtain ⟨u, hu, hu'⟩ := mem_specSet_iff_loop.1 h
  refine mem_specSet_iff_loop.2 ⟨⟨fun x => u (-x), u.continuous.comp continuous_neg⟩, fun h0 => hu (ContinuousMap.ext fun x => ?_), fun t => ?_⟩
  · have := DFunLike.congr_fun h0 (-x)
    change u (-(-x)) = 0 at this
    rwa [neg_neg] at this
  · have h1 := (hu' (-t)).scomp t (hasDerivAt_neg t)
    have h2 : (fun t : ℝ => u (t : S¹)) ∘ (fun t : ℝ => -t) = fun t : ℝ => u (-(t : S¹)) := funext fun t => by
      rw [Function.comp_apply, AddCircle.coe_neg]
    rw [show (Neg.neg : ℝ → ℝ) = fun t => -t from rfl, h2] at h1
    refine h1.congr_deriv ?_
    change (-1 : ℝ) • J.J (-S (-((-t : ℝ) : S¹)) (u ((-t : ℝ) : S¹)) + μ • u ((-t : ℝ) : S¹)) = J.J (S (t : S¹) (u (-(t : S¹))) + (-μ) • u (-(t : S¹)))
    rw [AddCircle.coe_neg, neg_neg, neg_one_smul, ← map_neg, neg_add, neg_neg, neg_smul]

end Refl

namespace CylEnd

section Lim

variable {κ : Type} [Fintype κ] [DecidableEq κ] {T : CROp κ} (hT : IsCx T) {a b : ℕ → ℝ} (w : Weights a b)
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The limits of the operator at one end** `s ∈ I`, `|s| → ∞`, with the weights `d_m`. -/
structure LimData (T : CROp κ) (I : Set ℝ) (d : ℕ → ℝ) (J₀ : ComplexStr V) (S : C(S¹, V →L[ℝ] V)) where
  symm : IsSymm S
  smooth_S : IsLoopSmooth S
  gap : ∀ m, ∀ μ ∈ specSet (Fredholm.asymOp J₀ S), |μ| < d m → μ = 0
  G : ℝ → V →L[ℝ] (κ → ℝ)
  L : ℝ → (κ → ℝ) →L[ℝ] V
  a : ℝ → (κ → ℝ) →L[ℝ] (κ → ℝ)
  smooth_G : ContDiff ℝ ∞ G
  smooth_L : ContDiff ℝ ∞ L
  per_G : ∀ t, G (t + 1) = G t
  per_L : ∀ t, L (t + 1) = L t
  per_a : ∀ t, a (t + 1) = a t
  inv : ∀ t v, L t (G t v) = v
  lim_P : EndLim d I T.P fun t => G t ∘L L t
  lim_K : EndLim d I (fun x => T.j x ∘L T.P x) fun t => G t ∘L (J₀.J ∘L L t)
  lim_A : EndLim d I (fun x => T.P x ∘L zc T x) a
  eq_S : ∀ (t : ℝ) v, J₀.J (L t (deriv G t v)) + (2 : ℝ) • L t (a t (G t v)) = S (t : S¹) v

variable {J₀ : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}

lemma per_T : (∀ s t, T.P (s, t + 1) = T.P (s, t)) ∧ (∀ s t, (T.j (s, t + 1) ∘L T.P (s, t + 1)) = T.j (s, t) ∘L T.P (s, t)) ∧
    ∀ s t, (T.P (s, t + 1) ∘L zc T (s, t + 1)) = T.P (s, t) ∘L zc T (s, t) := by
  have h1 := (isCoefL_facts T.coef_P).2.1
  have h2 := (isCoefL_facts T.coef_j).2.1
  have h3 := (isCoefL_facts (zc_coef T)).2.1
  exact ⟨h1, fun s t => by rw [h1, h2], fun s t => by rw [h1, h3]⟩

lemma apply_cylZero (p : ℝ × ℝ) : ContinuousLinearMap.apply ℝ (κ → ℝ) (dsz (pt p)) ∘L cylZero w hT (pt p) = T.P p ∘L zc T p :=
  ContinuousLinearMap.ext fun v => cylZero_ds w hT p v

/-- **The limits from the limits of `P`, `j` and `c`**: `G` is a complex trivialization of the limit bundle, and
`S = L (j G' + c G)`. -/
theorem limData_of {I : Set ℝ} {d : ℕ → ℝ} {PT jT cT : ℝ → (κ → ℝ) →L[ℝ] (κ → ℝ)} {G : ℝ → V →L[ℝ] (κ → ℝ)} {L : ℝ → (κ → ℝ) →L[ℝ] V}
    (symm : IsSymm S) (smooth_S : IsLoopSmooth S) (gap : ∀ m, ∀ μ ∈ specSet (Fredholm.asymOp J₀ S), |μ| < d m → μ = 0)
    (lP : EndLim d I T.P PT) (lj : EndLim d I T.j jT) (lc : EndLim d I T.c cT) (sG : ContDiff ℝ ∞ G) (sL : ContDiff ℝ ∞ L)
    (pP : ∀ t, PT (t + 1) = PT t) (pj : ∀ t, jT (t + 1) = jT t) (pc : ∀ t, cT (t + 1) = cT t) (pG : ∀ t, G (t + 1) = G t) (pL : ∀ t, L (t + 1) = L t)
    (hLG : ∀ t v, L t (G t v) = v) (hGL : ∀ t w, G t (L t w) = PT t w) (hjG : ∀ t v, jT t (G t v) = G t (J₀.J v))
    (hE : ∀ (t : ℝ) v, L t (jT t (deriv G t v)) + L t (cT t (G t v)) = S (t : S¹) v) : Nonempty (LimData T I d J₀ S) := by
  have pd : deriv PT = fun t => deriv PT (t + 1) := funext fun t => by
    rw [← deriv_comp_add_const]; exact congrArg (deriv · t) (funext fun t => (pP t).symm)
  refine ⟨{
    symm := symm
    smooth_S := smooth_S
    gap := gap
    G := G
    L := L
    a := fun t => PT t ∘L ((1 / 2 : ℝ) • (cT t + jT t ∘L deriv PT t))
    smooth_G := sG
    smooth_L := sL
    per_G := pG
    per_L := pL
    per_a := fun t => by rw [pP, pj, pc, ← congrFun pd t]
    inv := hLG
    lim_P := lP.congr rfl (funext fun t => ContinuousLinearMap.ext fun w => hGL t w)
    lim_K := (lj.clm_comp lP).congr rfl (funext fun t => ContinuousLinearMap.ext fun w => by
      change G t (J₀.J (L t w)) = jT t (PT t w)
      rw [← hGL, hjG])
    lim_A := lP.clm_comp ((lc.add (lj.clm_comp lP.dt)).clm ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _))
    eq_S := fun t v => ?_ }⟩
  have hLP : ∀ w, L t (PT t w) = L t w := fun w => by rw [← hGL, hLG]
  have hJ : ∀ w, L t (jT t (PT t w)) = J₀.J (L t w) := fun w => by rw [← hGL, hjG, hLG]
  have dPG : deriv PT t (G t v) = deriv G t v - PT t (deriv G t v) := by
    have h3 := (lP.smooth_lim.differentiable (by simp) t).hasDerivAt.clm_apply ((sG.differentiable (by simp) t).hasDerivAt.clm_apply (hasDerivAt_const t v))
    have h4 : (fun t => PT t (G t v)) = fun t => G t v := funext fun t => by rw [← hGL, hLG]
    rw [h4] at h3
    have h5 := h3.unique ((sG.differentiable (by simp) t).hasDerivAt.clm_apply (hasDerivAt_const t v))
    simp only [map_zero, add_zero] at h5
    exact eq_sub_of_add_eq h5
  rw [← hE]
  change J₀.J (L t (deriv G t v)) + (2 : ℝ) • L t (PT t ((1 / 2 : ℝ) • (cT t (G t v) + jT t (deriv PT t (G t v))))) = _
  rw [hLP, map_smul, smul_smul, dPG, map_add, map_sub, map_sub, hJ]
  norm_num
  abel

/-- **The asymptotic form at the point `0`**, that is for `s → ∞`. -/
theorem LimData.form_p (Δ : LimData T (Ici 0) b J₀ S) : Nonempty ((cylBundle w hT).AsymForm V (cylZero w hT) p0) := by
  obtain ⟨p1, p2, p3⟩ := per_T (T := T)
  exact ⟨{
    φ := zt
    hφ := hz
    J₀ := J₀
    S := S
    symm := Δ.symm
    smooth_S := Δ.smooth_S
    gap := fun m μ hμ h => h.2.ne (Δ.gap m μ hμ (by rw [abs_of_neg h.2]; have := h.1; rw [w_p0] at this; linarith))
    G := Δ.G
    L := Δ.L
    a := Δ.a
    smooth_G := Δ.smooth_G
    smooth_L := Δ.smooth_L
    smooth_a := Δ.lim_A.smooth_lim
    per_G := Δ.per_G
    per_L := Δ.per_L
    per_a := Δ.per_a
    inv := Δ.inv
    lim_P := fun k m => by
      rw [w_p0]; simp only [polar_z, P_pt]
      exact end_of_lim_p w.monob Δ.lim_P p1 (fun t => by rw [Δ.per_G, Δ.per_L]) k m
    lim_K := fun k m => by
      rw [w_p0]; simp only [polar_z, K_pt]
      exact end_of_lim_p w.monob Δ.lim_K p2 (fun t => by rw [Δ.per_G, Δ.per_L]) k m
    lim_A := fun k m => by
      rw [w_p0]; simp only [polar_z, apply_cylZero]
      exact end_of_lim_p w.monob Δ.lim_A p3 Δ.per_a k m
    eq_S := Δ.eq_S }⟩

/-- **The asymptotic form at the point `∞`**, that is for `s → -∞`: the coordinates are `(-s, -t)`, and the loop is `t ↦ -S(-t)`. -/
theorem LimData.form_m (Δ : LimData T (Iic 0) a J₀ S) : Nonempty ((cylBundle w hT).AsymForm V (cylZero w hT) pI) := by
  obtain ⟨p1, p2, p3⟩ := per_T (T := T)
  have per : ∀ {E : Type} (g : ℝ → E), (∀ t, g (t + 1) = g t) → ∀ t, g (-(t + 1)) = g (-t) := fun g hg t => by
    rw [← hg (-(t + 1))]; congr 1; ring
  exact ⟨{
    φ := et
    hφ := he
    J₀ := J₀
    S := negLoop S
    symm := isSymm_negLoop Δ.symm
    smooth_S := isLoopSmooth_negLoop Δ.smooth_S
    gap := fun m μ hμ h => by
      have h1 := Δ.gap m (-μ) (neg_mem_spec hμ) (by rw [abs_neg, abs_of_neg h.2]; have := h.1; rw [w_pI] at this; linarith)
      exact h.2.ne (neg_eq_zero.1 h1)
    G := fun t => Δ.G (-t)
    L := fun t => Δ.L (-t)
    a := fun t => -Δ.a (-t)
    smooth_G := Δ.smooth_G.comp contDiff_neg
    smooth_L := Δ.smooth_L.comp contDiff_neg
    smooth_a := (Δ.lim_A.smooth_lim.comp contDiff_neg).neg
    per_G := per _ Δ.per_G
    per_L := per _ Δ.per_L
    per_a := fun t => congrArg _ (per _ Δ.per_a t)
    inv := fun t => Δ.inv (-t)
    lim_P := fun k m => by
      rw [w_pI]; simp only [polar_e, P_pt]
      exact end_of_lim_m w.monoa Δ.lim_P p1 (fun t => by rw [Δ.per_G, Δ.per_L]) k m
    lim_K := fun k m => by
      rw [w_pI]; simp only [polar_e, K_pt]
      exact end_of_lim_m w.monoa Δ.lim_K p2 (fun t => by rw [Δ.per_G, Δ.per_L]) k m
    lim_A := fun k m => by
      rw [w_pI]
      refine ((end_of_lim_m w.monoa Δ.lim_A p3 Δ.per_a k m).clm (-ContinuousLinearMap.id ℝ _)).congr (s₁ := 0) fun p _ => ?_
      rw [polar_e, ds_e, map_neg, ContinuousLinearMap.neg_comp, apply_cylZero]
      change -(T.P (-p) ∘L zc T (-p) - Δ.a (-p.2)) = -(T.P (-p) ∘L zc T (-p)) - -Δ.a (-p.2)
      abel
    eq_S := fun t v => by
      have h1 : deriv (fun t => Δ.G (-t)) t = -deriv Δ.G (-t) := deriv_comp_neg Δ.G t
      have h2 := Δ.eq_S (-t) v
      rw [h1]
      change J₀.J (Δ.L (-t) (-(deriv Δ.G (-t) v))) + (2 : ℝ) • Δ.L (-t) (-(Δ.a (-t) (Δ.G (-t) v))) = -S (-(t : S¹)) v
      rw [← AddCircle.coe_neg, ← h2, map_neg, map_neg, map_neg, smul_neg]; abel }⟩

/-- **Both ends.** -/
theorem isAsymptotic_cyl {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {J₀' : ComplexStr V'} {S' : C(S¹, V' →L[ℝ] V')}
    (Δm : LimData T (Iic 0) a J₀ S) (Δp : LimData T (Ici 0) b J₀' S') : (cylBundle w hT).IsAsymptotic (cylZero w hT) := by
  refine ⟨fun x hx => ?_, fun x hx hΓ => absurd ?_ hΓ⟩
  · rcases hx with rfl | hx
    · exact ⟨V', inferInstance, inferInstance, inferInstance, Δp.form_p hT w⟩
    · obtain rfl := mem_singleton_iff.1 hx
      exact ⟨V, inferInstance, inferInstance, inferInstance, Δm.form_m hT w⟩
  · rw [pts_eq] at hx; exact hx

end Lim

end CylEnd

/-! ## 3. The limits at a periodic orbit -/

end SFT

namespace SFT.Fredholm

section Maps

open SFT.Orbit SFT.Filler SFT.CylEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P Pm Pp : PeriodicOrbit E Q}
  {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {δ d δm δp : ℕ → ℝ}

section Loop

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : ComplexStr F} {φ φm φp : SpecialCoord J J₀}

/-- The frame over the orbit, without a twist: `(z, w) ↦ (Re z, TΦ((Im z) R + Dφ⁻¹ w))`. -/
def orbG (𝒜 : Ambient J Φ) (φ : SpecialCoord J J₀) (P : PeriodicOrbit E Q) (θ t : ℝ) : SumV F →L[ℝ] ℝ × (ι → ℝ) :=
  (𝒜.emb.orbitChart φ.loop).frameT P θ (UnitaryLoop.one J₀) t

variable (𝒜 : Ambient J Φ) (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (θ : ℝ)

include hP hφ in
theorem orbG_apply (t : ℝ) (z : SumV F) : orbG 𝒜 φ P θ t z = ((sumE F z).1.re, tanMap E Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))
    ((sumE F z).1.im • H.reeb (φ.loop ((P.k * t + θ : ℝ) : S¹)) + φ.D (P.k * t + θ, 0) (0, (sumE F z).2))) := by
  have h : orbG 𝒜 φ P θ t z = (𝒜.emb.orbitChart φ.loop).frame P.minPeriod (P.k * t + θ) (twMap (UnitaryLoop.one J₀) t z) := rfl
  rw [h, AsymMap.frame_eq_tanMap 𝒜 (hφ.solves hP) P.minPeriod_pos.ne', sumE_twMap]; rfl

include hP hφ in
theorem orbG_per (t : ℝ) : orbG 𝒜 φ P θ (t + 1) = orbG 𝒜 φ P θ t := ContinuousLinearMap.ext fun z => by
  rw [orbG_apply 𝒜 hP hφ, orbG_apply 𝒜 hP hφ, coe_add_nat, show (P.k * (t + 1) + θ : ℝ) = P.k * t + θ + P.k by ring, φ.D_add_nat]

include hP hφ in
/-- The frame is complex linear. -/
theorem orbG_J (t : ℝ) (z : SumV F) : 𝒜.A (Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) (orbG 𝒜 φ P θ t z) = orbG 𝒜 φ P θ t ((sumCS J₀).J z) := by
  have h1 : sumE F ((sumCS J₀).J z) = (iStr.J (sumE F z).1, J₀.J (sumE F z).2) := sumE_sumMap _ _ _
  have h2 : iStr.J (sumE F z).1 = Complex.I * (sumE F z).1 := rfl
  rw [orbG_apply 𝒜 hP hφ, orbG_apply 𝒜 hP hφ, 𝒜.ext_A, J.Jtilde_eq (φ.loop ((P.k * t + θ : ℝ) : S¹)) _ _ (Δ := φ.D (P.k * t + θ, 0) (0, (sumE F z).2)) (φ.xi _ _), h1, h2]
  have h3 : J.J (φ.loop ((P.k * t + θ : ℝ) : S¹)) (φ.D (P.k * t + θ, 0) (0, (sumE F z).2)) = φ.D (P.k * t + θ, 0) (0, J₀.J (sumE F z).2) :=
    φ.complex (P.k * t + θ) (sumE F z).2
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add, h3]

include hP hφ in
/-- The image of the frame is the range of the projection. -/
theorem exists_orbG (t : ℝ) (w : ℝ × (ι → ℝ)) : ∃ z, orbG 𝒜 φ P θ t z = idProd (𝒜.pr (Φ (φ.loop ((P.k * t + θ : ℝ) : S¹)))) w := by
  set q := φ.loop ((P.k * t + θ : ℝ) : S¹)
  obtain ⟨η, hη⟩ := 𝒜.pr_mem q w.2
  have h1 : η - H.lam q ![η] • H.reeb q ∈ H.xi q := by
    refine H.mem_xi.2 ?_
    have h2 : H.lam q ![η] = H.lam q ![(η - H.lam q ![η] • H.reeb q) + H.lam q ![η] • H.reeb q] := by rw [sub_add_cancel]
    rw [H.lam_add, H.lam_smul, H.lam_reeb, mul_one] at h2
    linarith
  obtain ⟨v, hv⟩ := exists_D_eq hP hφ (P.k * t + θ) h1
  refine ⟨(sumE F).symm (⟨w.1, H.lam q ![η]⟩, v), ?_⟩
  rw [orbG_apply 𝒜 hP hφ, ContinuousLinearEquiv.apply_symm_apply, idProd_apply, hη]
  simp only [hv]
  rw [add_sub_cancel]

/-- Operators of `ℝ × ℝ^ι` in the coordinates `vecE`. -/
def cjE (M : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ)) : (Option ι → ℝ) →L[ℝ] (Option ι → ℝ) :=
  ((vecE ι).symm : ℝ × (ι → ℝ) →L[ℝ] (Option ι → ℝ)).comp (M.comp (vecE ι : (Option ι → ℝ) →L[ℝ] ℝ × (ι → ℝ)))

lemma cjE_apply (M : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ)) (w : Option ι → ℝ) : cjE M w = (vecE ι).symm (M (vecE ι w)) := rfl

lemma contDiff_cjE : ContDiff ℝ ∞ (cjE (ι := ι)) := contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)

/-- The projection over the orbit. -/
def orbP (𝒜 : Ambient J Φ) (φ : SpecialCoord J J₀) (P : PeriodicOrbit E Q) (θ t : ℝ) : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) :=
  idProd (𝒜.pr (Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))))

/-- The complex structure over the orbit. -/
def orbJ (𝒜 : Ambient J Φ) (φ : SpecialCoord J J₀) (P : PeriodicOrbit E Q) (θ t : ℝ) : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) :=
  𝒜.A (Φ (φ.loop ((P.k * t + θ : ℝ) : S¹)))

/-- The term of order zero over the orbit. -/
def orbZ (𝒜 : Ambient J Φ) (φ : SpecialCoord J J₀) (P : PeriodicOrbit E Q) (θ t : ℝ) : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) :=
  𝒜.zerF (Φ (φ.loop ((P.k * t + θ : ℝ) : S¹)), (0, deriv (fun t : ℝ => Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) t))

/-- **The coefficients of the linearized operator converge** at an end at which the map converges to the orbit `P`. -/
theorem lim_crop (u : AsymMap Φ δ φm Pm φp Pp) {I : Set ℝ} {r : ℝ} (ha : EndLim d I (fun x => u.a x - (P.T * x.1 + r)) fun _ => 0)
    (hv : EndLim d I (fun x => Φ (u.v x)) fun t => Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) :
    EndLim d I (u.crop 𝒜).P (fun t => cjE (orbP 𝒜 φ P θ t)) ∧ EndLim d I (u.crop 𝒜).j (fun t => cjE (orbJ 𝒜 φ P θ t)) ∧
      EndLim d I (u.crop 𝒜).c fun t => cjE (orbZ 𝒜 φ P θ t) := by
  have hdt : EndLim d I (fun x => fderiv ℝ u.hat x (0, 1)) fun t => (0, deriv (fun t : ℝ => Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) t) := by
    refine (ha.dt.prodMk hv.dt).congr (funext fun x => ?_) (funext fun t => by simp)
    have h1 := (u.smooth_a.differentiable (by simp) x).hasFDerivAt
    have h2 := h1.sub (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x)).const_mul P.T).add_const r)
    have h3 := h1.prodMk (hv.smooth.differentiable (by simp) x).hasFDerivAt
    have h2' : HasFDerivAt (fun x => u.a x - (P.T * x.1 + r)) _ x := h2
    have h3' : HasFDerivAt u.hat _ x := h3
    rw [h2'.fderiv, h3'.fderiv]; simp
  have hzer : EndLim d I (u.zer 𝒜) (orbZ 𝒜 φ P θ) := by
    have h := (hv.prodMk hdt).comp 𝒜.contDiff_zerF
    exact h
  have hproj : EndLim d I (u.proj 𝒜) (orbP 𝒜 φ P θ) := by
    have h := hv.comp (AsymMap.contDiff_idProd'.comp 𝒜.smooth_pr)
    exact h
  have h1 := hproj.comp contDiff_cjE
  have h2 := (hv.comp 𝒜.smooth_A).comp contDiff_cjE
  have h3 := hzer.comp contDiff_cjE
  refine ⟨h1.congr (funext fun x => ?_) rfl, h2.congr (funext fun x => ?_) rfl, h3.congr (funext fun x => ?_) rfl⟩
  · rfl
  · rfl
  · rfl

include hP hφ in
theorem orb_per (t : ℝ) : orbP 𝒜 φ P θ (t + 1) = orbP 𝒜 φ P θ t ∧ orbJ 𝒜 φ P θ (t + 1) = orbJ 𝒜 φ P θ t ∧ orbZ 𝒜 φ P θ (t + 1) = orbZ 𝒜 φ P θ t := by
  have hlp : ∀ t : ℝ, φ.loop ((P.k * (t + 1) + θ : ℝ) : S¹) = φ.loop ((P.k * t + θ : ℝ) : S¹) := fun t => by rw [coe_add_nat]
  have h4 : deriv (fun t : ℝ => Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) (t + 1) = deriv (fun t : ℝ => Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) t := by
    rw [← deriv_comp_add_const]; exact congrArg (deriv · t) (funext fun t => by rw [hlp])
  exact ⟨by rw [orbP, hlp]; rfl, by rw [orbJ, hlp]; rfl, by rw [orbZ, hlp, h4]; rfl⟩

/-- **The limits at a periodic orbit**: for a map which converges for `s ∈ I`, `|s| → ∞`, to the orbit `P` with the weights `d_m`, which are smaller
than all `|μ|`, `μ` an eigenvalue of the asymptotic operator of `P`, and smaller than `2π`. -/
theorem exists_limData (u : AsymMap Φ δ φm Pm φp Pp) {I : Set ℝ} {r : ℝ} (ha : EndLim d I (fun x => u.a x - (P.T * x.1 + r)) fun _ => 0)
    (hv : EndLim d I (fun x => Φ (u.v x)) fun t => Φ (φ.loop ((P.k * t + θ : ℝ) : S¹))) (hs : ∀ m, ∀ μ ∈ specSet (SFT.asymOp φ P), d m < |μ|)
    (h2 : ∀ m, d m < 2 * Real.pi) : Nonempty (LimData (u.crop 𝒜) I d (sumCS J₀) (sumS (twOrbit hP hφ θ (UnitaryLoop.isSmooth_one (J₀ := J₀))).1)) := by
  obtain ⟨lP, lj, lc⟩ := lim_crop 𝒜 θ u ha hv
  have hper := orb_per 𝒜 hP hφ θ
  have spl : ContDiff ℝ ∞ (orbP 𝒜 φ P θ) := by
    have h := hv.comp (AsymMap.contDiff_idProd'.comp 𝒜.smooth_pr)
    exact h.smooth_lim
  let e := vecE ι
  let pl := orbP 𝒜 φ P θ
  let g : ℝ → SumV F →L[ℝ] ℝ × (ι → ℝ) := orbG 𝒜 φ P θ
  have hg : ContDiff ℝ ∞ g := OrbitChart.contDiff_frameT _ θ (UnitaryLoop.isSmooth_one (J₀ := J₀))
  have hgi : ∀ t, Injective (g t) := OrbitChart.injective_frameT _ θ
  let l : ℝ → ℝ × (ι → ℝ) →L[ℝ] SumV F := fun t => AsymMap.linv (g t)
  have hl : ContDiff ℝ ∞ l := by
    obtain ⟨U, -, h1, h2, -⟩ := AsymMap.linv_spec (F := F) (ι := ι)
    exact contDiffOn_univ.1 (h2.comp hg.contDiffOn fun t _ => h1 _ (hgi t))
  have hlg : ∀ t v, l t (g t v) = v := fun t v => AsymMap.linv_apply (hgi t) v
  have hgl : ∀ t w, g t (l t (pl t w)) = pl t w := fun t w => by
    obtain ⟨z, hz⟩ := exists_orbG 𝒜 hP hφ θ t w
    have hz' : g t z = pl t w := hz
    rw [← hz', hlg]
  have hpg : ∀ t v, pl t (g t v) = g t v := fun t v => AsymMap.proj_frameT 𝒜 hP hφ θ _ t v
  let G : ℝ → SumV F →L[ℝ] (Option ι → ℝ) := fun t => (e.symm : ℝ × (ι → ℝ) →L[ℝ] (Option ι → ℝ)).comp (g t)
  let L : ℝ → (Option ι → ℝ) →L[ℝ] SumV F := fun t => (l t).comp ((pl t).comp (e : (Option ι → ℝ) →L[ℝ] ℝ × (ι → ℝ)))
  have eG : ∀ t v, e (G t v) = g t v := fun t v => e.apply_symm_apply _
  have sG : ContDiff ℝ ∞ G := contDiff_const.clm_comp hg
  have sL : ContDiff ℝ ∞ L := hl.clm_comp (spl.clm_comp contDiff_const)
  have hLG : ∀ t v, L t (G t v) = v := fun t v => by
    change l t (pl t (e (G t v))) = v
    rw [eG, hpg, hlg]
  have hGL : ∀ t w, G t (L t w) = cjE (pl t) w := fun t w => congrArg e.symm (hgl t (e w))
  have hjG : ∀ t v, cjE (orbJ 𝒜 φ P θ t) (G t v) = G t ((sumCS J₀).J v) := fun t v => by
    rw [cjE_apply, eG]; exact congrArg e.symm (orbG_J 𝒜 hP hφ θ t v)
  have pp : ∀ t, pl (t + 1) = pl t := fun t => (hper t).1
  have pg : ∀ t, g (t + 1) = g t := orbG_per 𝒜 hP hφ θ
  refine limData_of (G := G) (L := L) (isSymm_sumS (twOrbit hP hφ θ (UnitaryLoop.isSmooth_one (J₀ := J₀))).2.1)
    (isLoopSmooth_sumS (twOrbit hP hφ θ (UnitaryLoop.isSmooth_one (J₀ := J₀))).2.2)
    (fun m μ hμ h => spec_sum (h2 m) (fun μ hμ => hs m μ (by rwa [spec_twOrbit] at hμ)) μ hμ h.le) lP lj lc sG sL (fun t => congrArg cjE (pp t))
    (fun t => congrArg cjE (hper t).2.1) (fun t => congrArg cjE (hper t).2.2)
    (fun t => by simp only [G, pg]) (fun t => by simp only [L, l, pg, pp]) hLG hGL hjG fun t v => ?_
  have dG : deriv G t v = e.symm (deriv g t v) := by
    have h3 := (e.symm : ℝ × (ι → ℝ) →L[ℝ] (Option ι → ℝ)).hasFDerivAt.comp_hasDerivAt t ((hg.differentiable (by simp) t).hasDerivAt.clm_apply (hasDerivAt_const t v))
    have h4 := ((sG.differentiable (by simp) t).hasDerivAt.clm_apply (hasDerivAt_const t v)).unique h3
    simpa using h4
  have h3 : ∀ (M : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ)) w, L t (cjE M w) = l t (pl t (M (e w))) := fun M w => by
    change l t (pl t (e (e.symm (M (e w))))) = _
    rw [e.apply_symm_apply]
  have h4 := AsymMap.end_eq 𝒜 hP hφ θ (UnitaryLoop.isSmooth_one (J₀ := J₀)) t v
  rw [map_add] at h4
  rw [dG, h3, h3, e.apply_symm_apply, eG]
  exact h4

end Loop

variable [T2Space Q] {φ φm φp : StdCoord J}

/-- **The asymptotic forms at the two orbits** of a map, with weights which are admissible for these orbits. -/
theorem AsymMap₂.isAsymptotic (u : AsymMap₂ Φ δm δp φm Pm φp Pp) (𝒜 : Ambient J Φ) (hPm : IsReebOrbit H Pm) (hPp : IsReebOrbit H Pp)
    (hφm : φm.IsFor Pm) (hφp : φp.IsFor Pp) (hm : StrictMono δm) (hp : StrictMono δp) (hm2 : ∀ m, δm m < 2 * Real.pi) (hp2 : ∀ m, δp m < 2 * Real.pi)
    (am : ∀ m, IsAdmissibleWeight J Pm (δm m)) (ap : ∀ m, IsAdmissibleWeight J Pp (δp m)) :
    (cylBundle (u.weights hm hp hm2 hp2) (isCx_crop u.toAsymMap 𝒜)).IsAsymptotic (cylZero (u.weights hm hp hm2 hp2) (isCx_crop u.toAsymMap 𝒜)) := by
  obtain ⟨Δm⟩ := exists_limData 𝒜 hPm hφm u.θm u.toAsymMap u.dec_am u.dec_vm (fun m => spec_of_admissible hPm hφm (am m)) hm2
  obtain ⟨Δp⟩ := exists_limData 𝒜 hPp hφp u.θp u.toAsymMap u.dec_ap u.dec_vp (fun m => spec_of_admissible hPp hφp (ap m)) hp2
  exact isAsymptotic_cyl _ _ Δm Δp

/-- **The linearized operator on the sphere with weights is sc-Fredholm**, with an index which does not depend on the level, for every map which is
asymptotic to periodic orbits with admissible weights. -/
theorem AsymMap₂.isScFredholm_sphere (u : AsymMap₂ Φ δm δp φm Pm φp Pp) (𝒜 : Ambient J Φ) (hPm : IsReebOrbit H Pm) (hPp : IsReebOrbit H Pp)
    (hφm : φm.IsFor Pm) (hφp : φp.IsFor Pp) (hm : StrictMono δm) (hp : StrictMono δp) (hm2 : ∀ m, δm m < 2 * Real.pi) (hp2 : ∀ m, δp m < 2 * Real.pi)
    (am : ∀ m, IsAdmissibleWeight J Pm (δm m)) (ap : ∀ m, IsAdmissibleWeight J Pp (δp m)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Polyfold.IsScFredholm (u.opSphere 𝒜 hPm hPp hφm hφp hm hp hm2 hp2 hℓ) ∧ ∀ m, (u.opSphere 𝒜 hPm hPp hφm hφp hm hp hm2 hp2 hℓ m).IsFredholm ∧
      fredholmIndex (u.opSphere 𝒜 hPm hPp hφm hφp hm hp hm2 hp2 hℓ m) = fredholmIndex (u.opSphere 𝒜 hPm hPp hφm hφp hm hp hm2 hp2 hℓ 0) :=
  EndSystem.EndBundle.EndFields.isScFredholm_of_ends _ _ _ hℓ (u.isAsymptotic 𝒜 hPm hPp hφm hφp hm hp hm2 hp2 am ap)

/-- **The trivial cylinder**: the operator is sc-Fredholm with the index `2`. -/
theorem trivCyl₂_isScFredholm {P : PeriodicOrbit E Q} (𝒜 : Ambient J Φ) (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (hm : StrictMono δm)
    (hp : StrictMono δp) (hm2 : ∀ m, δm m < 2 * Real.pi) (hp2 : ∀ m, δp m < 2 * Real.pi) (am : ∀ m, IsAdmissibleWeight J P (δm m))
    (ap : ∀ m, IsAdmissibleWeight J P (δp m)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Polyfold.IsScFredholm ((trivCyl₂ 𝒜.emb (fun m => (am m).1) (fun m => (ap m).1) φ P).opSphere 𝒜 hP hP hφ hφ hm hp hm2 hp2 hℓ) ∧
      ∀ m, fredholmIndex ((trivCyl₂ 𝒜.emb (fun m => (am m).1) (fun m => (ap m).1) φ P).opSphere 𝒜 hP hP hφ hφ hm hp hm2 hp2 hℓ m) = 2 :=
  ⟨(AsymMap₂.isScFredholm_sphere _ 𝒜 hP hP hφ hφ hm hp hm2 hp2 am ap hℓ).1, trivCyl₂_index_sphere 𝒜 hP hφ hm hp hm2 hp2 am ap hℓ⟩

end Maps

end SFT.Fredholm

namespace SFT

/-! ## 4. The trivial bundle on surfaces with punctures -/

section Punctured

variable {X : NodedSurface}

/-- **A noded surface with punctures** at a finite set `Γ` which contains no nodal point, with the weights `d_m` at all punctures and nodal points. -/
def punctured (X : NodedSurface) (Γ : Set X.S) (hΓ : Γ.Finite) (hd : ∀ p ∈ X.nodes, ∀ x ∈ p, x ∉ Γ) {d : ℕ → ℝ} (h0 : 0 < d 0) (hm : StrictMono d)
    (h2 : ∀ m, d m < 2 * Real.pi) : EndSystem X where
  Γ := Γ
  D := X.nodes
  finite := hΓ
  sub := subset_rfl
  disj := hd
  w m _ := d m
  pos _ := h0
  mono _ := hm
  lt m _ := h2 m

open EndSystem.EndBundle in
/-- **The operator `h ↦ ∂̄h` in the trivial bundle `X × ℂ^k`** is sc-Fredholm, with an index which does not depend on the level, on every noded surface
with weights. -/
theorem isScFredholm_const (W : EndSystem X) (k : ℕ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ T : ScOperator (sec (isMatched_const W (cxE k).J (cxE k).sq) (ℓ + 1) (by omega)) ((EndSystem.EndBundle.const W (cxE k).J (cxE k).sq).sp ℓ hℓ),
      (∀ m v y, (EndSystem.EndBundle.const W (cxE k).J (cxE k).sq).ev hℓ m y (T m v) =
        (EndSystem.EndBundle.const W (cxE k).J (cxE k).sq).dbar (fun z => sev (isMatched_const W (cxE k).J (cxE k).sq) (by omega) m z v) y) ∧
      Polyfold.IsScFredholm T ∧ ∀ m, (T m).IsFredholm ∧ fredholmIndex (T m) = fredholmIndex (T 0) := by
  obtain ⟨T, hT⟩ := exists_crOp (isMatched_const W (cxE k).J (cxE k).sq) (isZeroOrder_zero _) hℓ
  exact ⟨T, fun m v y => by rw [hT, cr]; simp, isScFredholm_of_ends _ (isZeroOrder_zero _) hℓ (isAsymptotic_const W _ _) hT⟩

end Punctured

end SFT
