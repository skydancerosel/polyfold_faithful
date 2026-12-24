import GWMemoir.General.TransitionLocal

/-!
# Evaluation, zeros and local-to-global statements for sc-smooth families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 2.54, Lemma 3.15 and
Lemma 3.17.

* **`ScAt.eval`**: `x ↦ F(x)(z(x))` is sc-smooth near `x₀` if `F` is sc-smooth near `(x₀, z(x₀))`;
* **`ScAt.exists_zero`**: a transversal zero of `F(x₀)` continues to a sc-smooth family of zeros
  `y(x)` of `F(x)`, unique near `z₀`;
* **`isScCyl_of_scAt`**: the functions `b F(x)` on the cylinder, with `b` carried by a compact subset of the
  open strip, for `F` sc-smooth near all points of the compact set.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck GWMemoir.Reparam255

noncomputable section

namespace GWMemoir.General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach}

/-! ## 1. The universal family of functions near a point -/

section Universal

variable (δ h0 hmono) (V)

/-- The scale `(H^{3+m, δ_m})ⁿ`, `n = dim V`. -/
abbrev valSc : ScBanach := finPiSc fun _ : Fin (Module.finrank ℝ V) => Zs δ h0 hmono 3

variable {δ h0 hmono V}

/-- The function on `ℂ` with components `v`, near `z₀`. -/
def famVal [FiniteDimensional ℝ V] (z₀ : ℂ) (ρ : ℝ) (y : (valSc V δ h0 hmono) 0 × ℂ) : V :=
  ∑ l, evZ (y.1 l) (stripInv z₀ ρ y.2) • Module.finBasis ℝ V l

variable [FiniteDimensional ℝ V]

/-- **`(v, z) ↦ v(z)` is of class `C^{m+1}` on level `m`.** -/
theorem contDiff_famVal (z₀ : ℂ) (ρ : ℝ) (m : ℕ) :
    ContDiff ℝ (m + 1) fun y : (valSc V δ h0 hmono) m × ℂ =>
      famVal z₀ ρ ((valSc V δ h0 hmono).toBase m y.1, y.2) := by
  refine ContDiff.sum fun l _ => ContDiff.smul ?_ contDiff_const
  let π : (valSc V δ h0 hmono) m →L[ℝ] (Zs δ h0 hmono 3) m :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ V) => (Zs δ h0 hmono 3) m) l
  have h2 : ContDiff ℝ (m + 1) fun y : (valSc V δ h0 hmono) m × ℂ =>
      ((y.1 l, stripInv z₀ ρ y.2) : (Zs δ h0 hmono 3) m × (ℝ × ℝ)) :=
    (π.contDiff.comp contDiff_fst).prodMk
      (((contDiff_stripInv z₀ ρ).of_le (by exact_mod_cast le_top)).comp contDiff_snd)
  have h3 := (contDiff_evZ (δ := δ) (h0 := h0) (hmono := hmono) m).comp h2
  have e : ∀ v : (valSc V δ h0 hmono) m, (valSc V δ h0 hmono).toBase m v l =
      (Zs δ h0 hmono 3).toBase m (v l) := fun v => congrFun (finPiScale_toBase _ m v) l
  have e' : (fun y : (valSc V δ h0 hmono) m × ℂ =>
      evZ ((valSc V δ h0 hmono).toBase m y.1 l) (stripInv z₀ ρ y.2)) =
      (fun y : (Zs δ h0 hmono 3) m × (ℝ × ℝ) => evZ ((Zs δ h0 hmono 3).toBase m y.1) y.2) ∘
        fun y : (valSc V δ h0 hmono) m × ℂ => (y.1 l, stripInv z₀ ρ y.2) := funext fun y => by
    rw [e]; rfl
  exact e' ▸ h3

lemma contDiff_famVal_zero (z₀ : ℂ) (ρ : ℝ) :
    ContDiff ℝ 1 (famVal (δ := δ) (h0 := h0) (hmono := hmono) (V := V) z₀ ρ) := by
  have h := contDiff_famVal (δ := δ) (h0 := h0) (hmono := hmono) (V := V) z₀ ρ 0
  simpa using h

/-- `(v, z) ↦ v(z)` is sc-smooth. -/
theorem isScSmooth_famVal {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [FiniteDimensional ℝ V'] (L : V →L[ℝ] V') (z₀ : ℂ) (ρ : ℝ) :
    IsScSmooth (E := (valSc V δ h0 hmono).prod (ScBanach.const ℂ)) (F := ScBanach.const V') univ
      fun y => L (famVal z₀ ρ (y.1, y.2)) := by
  refine isScSmooth_of_contDiffOn isOpen_univ fun m => ?_
  have h := L.contDiff.comp (contDiff_famVal (δ := δ) (h0 := h0) (hmono := hmono) (V := V) z₀ ρ m)
  refine ContDiff.contDiffOn ?_
  have e : (fun v : ((valSc V δ h0 hmono).prod (ScBanach.const ℂ)) m =>
      L (famVal z₀ ρ ((((valSc V δ h0 hmono).prod (ScBanach.const ℂ)).toBase m v).1,
        (((valSc V δ h0 hmono).prod (ScBanach.const ℂ)).toBase m v).2))) =
      (L ∘ fun y : (valSc V δ h0 hmono) m × ℂ =>
        famVal z₀ ρ ((valSc V δ h0 hmono).toBase m y.1, y.2)) := funext fun v => by
    rw [ScBanach.prod_toBase, ScBanach.const_toBase]; rfl
  exact e ▸ h

end Universal

section Uses

variable [FiniteDimensional ℝ V] {F : X 0 → ℂ → V} {x₀ : X 0} {z₀ : ℂ}

/-- **The family is the pull-back of the universal family** by a sc-smooth map. -/
theorem ScAt.exists_universal (hF : ScAt δ h0 hmono F x₀ z₀) :
    ∃ (N : Set (X 0)) (ρ : ℝ) (r : X 0 → (valSc V δ h0 hmono) 0), IsOpen N ∧ x₀ ∈ N ∧ 0 < ρ ∧
      IsScSmooth N r ∧ ∀ x ∈ N, ∀ z ∈ ball z₀ ρ, F x z = famVal z₀ ρ (r x, z) := by
  obtain ⟨N, ρ, hx, h⟩ := hF
  obtain ⟨r, hr, hv⟩ := h.exists_rep
  exact ⟨N, ρ, fun x l => r l x, h.isOpen, hx, h.pos, saQJVB_isScSmooth_pi (isScDomain_open h.isOpen) hr,
    hv⟩

/-- **Evaluation at a moving point.** -/
theorem ScAt.eval (hF : ScAt δ h0 hmono F x₀ z₀) {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [FiniteDimensional ℝ V'] (L : V →L[ℝ] V') {N' : Set (X 0)} (hN' : IsOpen N') (hx₀ : x₀ ∈ N')
    {z : X 0 → ℂ} (hz : IsScSmooth (F := ScBanach.const ℂ) N' z) (hz₀ : z x₀ = z₀) :
    ∃ N : Set (X 0), IsOpen N ∧ x₀ ∈ N ∧ N ⊆ N' ∧
      IsScSmooth (F := ScBanach.const V') N fun x => L (F x (z x)) := by
  obtain ⟨N, ρ, r, hN, hx, hρ, hr, hv⟩ := hF.exists_universal
  have hc := continuousOn_of_isScSmooth hz
  have ho := hc.isOpen_inter_preimage hN' (isOpen_ball (x := z₀) (ε := ρ))
  have hN₂ := hN.inter ho
  have hdom := isScDomain_open hN₂
  refine ⟨N ∩ (N' ∩ z ⁻¹' ball z₀ ρ), hN₂, ⟨hx, hx₀, by rw [mem_preimage, hz₀]; exact mem_ball_self hρ⟩,
    fun x hx => hx.2.1, ?_⟩
  have h1 : IsScSmooth (F := (valSc V δ h0 hmono).prod (ScBanach.const ℂ)) (N ∩ (N' ∩ z ⁻¹' ball z₀ ρ))
      fun x => ((r x, z x) : ((valSc V δ h0 hmono).prod (ScBanach.const ℂ)) 0) :=
    IsScSmooth.scPair hdom (IsScSmooth.of_subset hdom inter_subset_left hr)
      (IsScSmooth.of_subset hdom (fun x hx => hx.2.1) hz)
  refine IsScSmooth.congr hdom (fun x hx => ?_)
    (IsScSmooth.comp hdom (isScDomain_univ _) (isScSmooth_famVal L z₀ ρ) h1 (mapsTo_univ _ _))
  exact congrArg L (hv x hx.1 (z x) hx.2.2).symm

end Uses

/-! ## 2. Zeros -/

/-- **A transversal zero continues to a sc-smooth family of zeros** (Proposition 2.54, Lemma 3.15). -/
theorem ScAt.exists_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : X 0 → ℂ → V} {x₀ : X 0} {z₀ : ℂ} (hF : ScAt δ h0 hmono F x₀ z₀) (h00 : F x₀ z₀ = 0)
    (hb : Function.Bijective (fderiv ℝ (F x₀) z₀)) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (N : Set (X 0)) (ε : ℝ) (y : X 0 → ℂ), IsOpen N ∧ x₀ ∈ N ∧ 0 < ε ∧ ε ≤ ε₀ ∧
      IsScSmooth (F := ScBanach.const ℂ) N y ∧ y x₀ = z₀ ∧
      ∀ x ∈ N, y x ∈ ball z₀ ε ∧ F x (y x) = 0 ∧ ∀ z ∈ ball z₀ ε, F x z = 0 → z = y x := by
  obtain ⟨N, ρ, r, hN, hx, hρ, hr, hv⟩ := hF.exists_universal
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let E := valSc V δ h0 hmono
  let Θ : E 0 × ℂ → V := famVal z₀ ρ
  have hΘ : ContDiff ℝ 1 Θ := contDiff_famVal_zero z₀ ρ
  let D : E 0 × ℂ → ℂ →L[ℝ] V := fun y => (fderiv ℝ Θ y).comp (ContinuousLinearMap.inr ℝ (E 0) ℂ)
  have hD : ∀ y : E 0 × ℂ, fderiv ℝ (fun z => Θ (y.1, z)) y.2 = D y := fun y =>
    ((((hΘ.differentiable one_ne_zero) (y.1, y.2)).hasFDerivAt).comp y.2
      (hasFDerivAt_prodMk_right y.1 y.2)).fderiv
  have hDc : Continuous D := (hΘ.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have he : F x₀ =ᶠ[𝓝 z₀] fun z => Θ (r x₀, z) := by
    filter_upwards [ball_mem_nhds z₀ hρ] with z hz using hv x₀ hx z hz
  have hb' : Function.Bijective (D (r x₀, z₀)) := by
    rw [← hD (r x₀, z₀), ← he.fderiv_eq]; exact hb
  have hdim : Module.finrank ℝ ℂ = Module.finrank ℝ V :=
    (LinearEquiv.ofBijective (D (r x₀, z₀) : ℂ →ₗ[ℝ] V) hb').finrank_eq
  have hopen : ∀ᶠ y in 𝓝 (r x₀, z₀), Function.Bijective (D y) := by
    filter_upwards [hDc.continuousAt.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hb'.1)]
      with y hy
    exact ⟨hy, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := (D y : ℂ →ₗ[ℝ] V))).1
      hy⟩
  let e : ℂ ≃L[ℝ] V := (LinearEquiv.ofBijective (D (r x₀, z₀) : ℂ →ₗ[ℝ] V) hb').toContinuousLinearEquiv
  let T : (E 0 × ℂ) ≃L[ℝ] E 0 × V := (ContinuousLinearEquiv.refl ℝ (E 0)).skewProd e
    ((fderiv ℝ Θ (r x₀, z₀)).comp (ContinuousLinearMap.inl ℝ (E 0) ℂ))
  have hT : HasStrictFDerivAt (fun y : E 0 × ℂ => (y.1, Θ y)) (T : E 0 × ℂ →L[ℝ] E 0 × V) (r x₀, z₀) := by
    have h1 : HasStrictFDerivAt Θ (fderiv ℝ Θ (r x₀, z₀)) (r x₀, z₀) :=
      hΘ.contDiffAt.hasStrictFDerivAt one_ne_zero
    refine (hasStrictFDerivAt_fst.prodMk h1).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun y => Prod.ext rfl ?_
    change fderiv ℝ Θ (r x₀, z₀) y = e y.2 + fderiv ℝ Θ (r x₀, z₀) (y.1, 0)
    have : e y.2 = fderiv ℝ Θ (r x₀, z₀) (0, y.2) := rfl
    rw [this, ← map_add]
    simp
  let S := hT.toOpenPartialHomeomorph _
  have hS0 : (r x₀, z₀) ∈ S.source := hT.mem_toOpenPartialHomeomorph_source
  have hSe : ∀ y, S y = (y.1, Θ y) := fun y => rfl
  have hΘ0 : Θ (r x₀, z₀) = 0 := by rw [← h00]; exact (hv x₀ hx z₀ (mem_ball_self hρ)).symm
  obtain ⟨A, hA, M, hM, hAM⟩ := mem_nhds_prod_iff.1
    (inter_mem (S.open_source.mem_nhds hS0) hopen)
  obtain ⟨ε₁, hε₁, hεM⟩ := Metric.mem_nhds_iff.1 hM
  let ε := min (min ε₁ ρ) ε₀
  have hε : 0 < ε := lt_min (lt_min hε₁ hρ) hε₀
  have hεM' : ball z₀ ε ⊆ M := (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hεM
  have hερ : ball z₀ ε ⊆ ball z₀ ρ := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  let Y : E 0 → ℂ := fun v => (S.symm (v, 0)).2
  have ht0 : ((r x₀, 0) : E 0 × V) ∈ S.target := by
    have := S.map_source hS0
    rwa [hSe, hΘ0] at this
  have hinv0 : S.symm (r x₀, 0) = (r x₀, z₀) := by
    have := S.left_inv hS0
    rwa [hSe, hΘ0] at this
  have hYc : ∀ᶠ v in 𝓝 (r x₀), ((v, 0) : E 0 × V) ∈ S.target ∧ S.symm (v, 0) ∈ A ×ˢ ball z₀ ε := by
    have h1 : ContinuousAt (fun v : E 0 => ((v, 0) : E 0 × V)) (r x₀) :=
      (Continuous.prodMk_left (0 : V)).continuousAt
    have h2 : ContinuousAt (fun v : E 0 => S.symm (v, 0)) (r x₀) :=
      ContinuousAt.comp (g := S.symm) (f := fun v : E 0 => ((v, 0) : E 0 × V)) (S.continuousAt_symm ht0) h1
    refine (h1.eventually (S.open_target.mem_nhds ht0)).and (h2.eventually ?_)
    change ∀ᶠ y in 𝓝 (S.symm (r x₀, 0)), y ∈ A ×ˢ ball z₀ ε
    rw [hinv0]
    exact prod_mem_nhds hA (ball_mem_nhds z₀ hε)
  obtain ⟨O, hOs, hOo, hO0⟩ := _root_.mem_nhds_iff.1 (inter_mem hYc hA)
  have hY : ∀ v ∈ O, S.symm (v, 0) = (v, Y v) ∧ Y v ∈ ball z₀ ε ∧ Θ (v, Y v) = 0 := fun v hv => by
    obtain ⟨⟨h1, h2⟩, -⟩ := hOs hv
    have h3 := S.right_inv h1
    rw [hSe] at h3
    have h4 : (S.symm (v, 0)).1 = v := congrArg Prod.fst h3
    have h5 : S.symm (v, 0) = (v, Y v) := Prod.ext h4 rfl
    refine ⟨h5, h2.2, ?_⟩
    rw [← h5]; exact congrArg Prod.snd h3
  have huniq : ∀ v ∈ O, ∀ z ∈ ball z₀ ε, Θ (v, z) = 0 → z = Y v := fun v hv z hz h => by
    have h1 := S.left_inv (hAM (Set.mk_mem_prod (hOs hv).2 (hεM' hz))).1
    rw [hSe, h] at h1
    exact (congrArg Prod.snd h1).symm
  have hYsm : IsScSmooth (E := E) (F := ScBanach.const ℂ) O Y :=
    isScSmooth_zero hOo (B := ball z₀ ε) isOpen_ball (Φ := Θ)
      (fun m => (contDiff_famVal z₀ ρ m).contDiffOn) (fun v hv => (hY v hv).2) huniq
      fun v hv => by
        rw [hD (v, Y v)]
        exact (hAM (Set.mk_mem_prod (hOs hv).2 (hεM' (hY v hv).2.1))).2
  have hrc := continuousOn_of_isScSmooth hr
  have hN₂ := hrc.isOpen_inter_preimage hN hOo
  have hdom := isScDomain_open hN₂
  refine ⟨N ∩ r ⁻¹' O, ε, fun x => Y (r x), hN₂, ⟨hx, hO0⟩, hε, min_le_right _ _,
    IsScSmooth.comp hdom (isScDomain_open hOo) hYsm (IsScSmooth.of_subset hdom inter_subset_left hr)
      fun x hx => hx.2, ?_, fun x hx => ⟨(hY _ hx.2).2.1, ?_, fun z hz h => huniq _ hx.2 z hz ?_⟩⟩
  · exact congrArg Prod.snd hinv0
  · rw [hv x hx.1 _ (hερ (hY _ hx.2).2.1)]; exact (hY _ hx.2).2.2
  · rw [← h]; exact (hv x hx.1 z (hερ hz)).symm

/-! ## 3. From points to the cylinder -/

/-- **The functions `b F(x)`** with `b` carried by a compact subset of the open strip, for a family which is
sc-smooth near all points of the compact set. -/
theorem isScCyl_of_scAt {F : X 0 → ℝ × ℝ → V} {x₀ : X 0} {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : K ⊆ openStrip) {b : ℝ × ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hbK : ∀ p, p ∉ K → b p = 0)
    (hF : ∀ p ∈ K, ScAt δ h0 hmono (fun x z => F x (stripInv 0 1 z)) x₀ (stripAt 0 1 p)) :
    ∃ N : Set (X 0), IsOpen N ∧ x₀ ∈ N ∧ IsScCyl δ h0 hmono 3 N fun x p => b p • F x p := by
  choose N ρ hx hN using fun p : K => hF p.1 p.2
  have hst := (contDiff_stripAt 0 1).continuous
  let O : K → Set (ℝ × ℝ) := fun p => stripAt 0 1 ⁻¹' ball (stripAt 0 1 p.1) (ρ p)
  have hO : ∀ p, IsOpen (O p) := fun p => isOpen_ball.preimage hst
  obtain ⟨t, hcov⟩ := hK.elim_finite_subcover O hO fun p hp =>
    mem_iUnion.2 ⟨⟨p, hp⟩, mem_ball_self (hN ⟨p, hp⟩).pos⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℝ × ℝ) hK.isClosed
    (fun i : t => O i.1) (fun i => hO _) fun p hp => by
      obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 (hcov hp)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hpi⟩
  let N' : Set (X 0) := ⋂ i : t, N i.1
  have hN'o : IsOpen N' := isOpen_iInter_of_finite fun i => (hN i.1).isOpen
  have hdom := isScDomain_open hN'o
  refine ⟨N', hN'o, mem_iInter.2 fun i => hx i.1, ?_⟩
  have h1 : ∀ i ∈ (Finset.univ : Finset t), IsScCyl δ h0 hmono 3 N' fun x p =>
      (b p * f i p) • F x p := fun i _ => by
    have hfs : ContDiff ℝ ∞ (f i) := contMDiff_iff_contDiff.1 (f i).contMDiff
    have hKi : IsCompact (K ∩ tsupport (f i)) := hK.inter_right (isClosed_tsupport _)
    refine ((hN i.1).reparam (P := ℝ) hN'o (iInter_subset _ i) (θ := fun _ => 0)
      (isScSmooth_const_val hdom (0 : ℝ)) isOpen_univ (fun _ _ => mem_univ _) hKi
      (inter_subset_left.trans hKs) (b := fun y => b y.2 * f i y.2)
      ((hb.comp contDiff_snd).mul (hfs.comp contDiff_snd)) (fun y hy => ?_)
      (Ψ := fun y => stripAt 0 1 y.2) ((contDiff_stripAt 0 1).comp contDiff_snd)
      (fun _ _ a ha => hf i ha.2)
      (fun _ _ => (Function.LeftInverse.injective (stripInv_stripAt 0 one_pos)).injOn)
      (fun _ _ a _ => injective_fderiv_stripAt 0 one_pos a)).congr fun x _ => funext fun p => ?_
    · by_cases h : y.2 ∈ K
      · rw [image_eq_zero_of_notMem_tsupport fun h' => hy ⟨h, h'⟩, mul_zero]
      · rw [hbK _ h, zero_mul]
    · simp only [stripInv_stripAt _ one_pos]
  refine (IsScCyl.sum hdom Finset.univ h1).congr fun x _ => funext fun p => ?_
  rw [← Finset.sum_smul, ← Finset.mul_sum]
  by_cases hp : p ∈ K
  · have := f.sum_eq_one hp
    rw [finsum_eq_sum_of_fintype] at this
    rw [this, mul_one]
  · rw [hbK p hp, zero_mul]

end GWMemoir.General
