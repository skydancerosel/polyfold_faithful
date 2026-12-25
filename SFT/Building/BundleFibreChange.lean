import SFT.Building.BundleTransitionFrame
import SFT.Building.FormReadings

/-!
# The change of the fibre between the strong bundles over two charts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2, 11.3 and 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6,
Proposition 3.39; blueprint for the stable buildings, 14.5.

The forms along the maps `w = (a, u)` are written with an embedding `Φ : Q → ℝᴺ`: the values lie in the image of `T(ℝ × Q) ⊗ ℂ` in `(ℝ × ℝᴺ) ⊗ ℂ`. For another embedding `Φ' = g ∘ Φ` the values
are changed by `(id × Dg(u)) ⊗ ℂ`; this is independent of `a`.

* `cxD g q = (id × Dg(q)) ⊗ ℂ`, and `cxD_embC`: it maps the embedding for `Φ` to the embedding for `g ∘ Φ`.
* `exists_postOp`: the composition with a complex linear map of the values is an sc-operator between the spaces of forms.
* **`ChartData.exists_fibreChange`**: `(p, ξ) ↦ cxD g(u_p) ξ` is sc-smooth for both filtrations, `u_p` the component in `ℝᴺ` of the glued map.
* **`eq_of_hatOp`**: a form with `ρ_a ξ = ξ` is determined by its values at the points with `s < R/2 + 1`; `ChartData.FormData.Represents.of_values`.
* **`ChartData.FormData.fib_eq_fib`**, **`ChartData.FormData.represents_refl`**: the fibres and their identification with the forms along the glued buildings do not depend on the projection `Pr`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

/-! ## 1. The linear maps -/

section Linear

variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- `(id × Dg(q)) ⊗ ℂ`. -/
def cxD (g : V → V') (q : V) : Cx V →L[ℝ] Cx V' :=
  ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ g q)).prodMap ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ g q))

lemma cxD_mulI (g : V → V') (q : V) (v : Cx V) : cxD g q (mulI V v) = mulI V' (cxD g q v) := Prod.ext (map_neg ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ g q)) v.2) rfl

lemma contDiff_cxD {g : V → V'} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (cxD g) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (m := ∞) le_rfl
  have h2 : ContDiff ℝ ∞ fun q => (ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ g q) := (ContinuousLinearMap.prodMapL ℝ ℝ ℝ V V').contDiff.comp (contDiff_const.prodMk h1)
  exact (ContinuousLinearMap.prodMapL ℝ (ℝ × V) (ℝ × V') (ℝ × V) (ℝ × V')).contDiff.comp (h2.prodMk h2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]

/-- **It maps the embedding of `T(ℝ × Q) ⊗ ℂ` for `Φ` to the one for `g ∘ Φ`.** -/
theorem cxD_embC {Φ : Q → V} {Φ' : Q → V'} {g : V → V'} (hg : ContDiff ℝ ∞ g) (hΦ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, V) Φ) (h : ∀ q, g (Φ q) = Φ' q) (J : Q → ℝ × E →L[ℝ] ℝ × E) (q : Q) (v : ℝ × E) :
    cxD g (Φ q) (embC Φ J q v) = embC Φ' J q v := by
  have h1 : dEmb E Φ' q = (fderiv ℝ g (Φ q)).comp (dEmb E Φ q) := by
    have h2 := mfderiv_comp q ((hg.differentiable (by simp)) (Φ q)).mdifferentiableAt (hΦ q)
    rw [show g ∘ Φ = Φ' from funext h, mfderiv_eq_fderiv] at h2
    exact h2
  have h3 : ∀ u : ℝ × E, (ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ g (Φ q)) (hatV E Φ q u) = hatV E Φ' q u := fun u => by
    rw [hatV_apply, hatV_apply, h1]; rfl
  rw [embC_apply, embC_apply]
  refine Prod.ext (h3 v) ?_
  change (ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ g (Φ q)) (-hatV E Φ q (J q v)) = -hatV E Φ' q (J q v)
  rw [map_neg, h3]

end Linear

/-! ## 2. Operators on the values -/

section Post

variable {X : NodedSurface} {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {J₁ : F' →L[ℝ] F'} (hJ' : ∀ v, J₁ (J₁ v) = -v) (W : EndSystem X)

theorem comp_mem_forms {L : F →L[ℝ] F'} (hL : ∀ v, L (J₀ v) = J₁ (L v)) {ℓ m : ℕ} {ξ : X.S → E2 →L[ℝ] F} (h : ξ ∈ (EndBundle.const W J₀ hJ).forms ℓ m) :
    (fun y => L.comp (ξ y)) ∈ (EndBundle.const W J₁ hJ').forms ℓ m := by
  refine EndBundle.mem_forms.2 ⟨⟨fun y hy v => ?_, fun y hy => ?_⟩, fun x hx => ?_, fun y hy => ?_⟩
  · have h1 := h.1.anti y hy v
    change ξ y (X.j.J y v) = -J₀ (ξ y v) at h1
    change L (ξ y (X.j.J y v)) = -J₁ (L (ξ y v))
    rw [h1, map_neg, hL]
  · simp only [h.1.zero y hy, ContinuousLinearMap.comp_zero]
  · obtain ⟨φ, h1, h2⟩ := h.2.1 x hx
    exact ⟨φ, h1, h2.clm L⟩
  · obtain ⟨φ, h1, h2⟩ := h.2.2 y hy
    exact ⟨φ, h1, NodedSurface.hloc_clm h2 L⟩

/-- **The composition with a complex linear map of the values.** -/
theorem exists_postOp {L : F →L[ℝ] F'} (hL : ∀ v, L (J₀ v) = J₁ (L v)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : ∃ T : ScOperator (W.cform hJ ℓ hℓ) (W.cform hJ' ℓ hℓ),
    ∀ m v y, (EndBundle.const W J₁ hJ').ev hℓ m y (T m v) = L.comp ((EndBundle.const W J₀ hJ).ev hℓ m y v) := by
  obtain ⟨T, hT⟩ := (EndBundle.const W J₁ hJ').exists_opForm (hℓ := hℓ) (E := W.cform hJ ℓ hℓ) (fun y => (ContinuousLinearMap.compL ℝ E2 F F' L).comp ((EndBundle.const W J₀ hJ).ev hℓ 0 y)) fun m v => by
    have h1 := comp_mem_forms hJ hJ' W hL ((EndBundle.const W J₀ hJ).ev_mem_forms (hℓ := hℓ) v)
    refine (congrArg (· ∈ (EndBundle.const W J₁ hJ').forms ℓ m) (funext fun y => ?_)).mpr h1
    exact congrArg (L.comp ·) (EndBundle.ev_base _ v y)
  exact ⟨T, fun m v y => (hT m v y).trans (congrArg (L.comp ·) (EndBundle.ev_base _ v y))⟩

variable {W} {I : Type} [Fintype I] (N : W.Necks I) {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : F ≃L[ℝ] (ι → ℝ)) (e' : F' ≃L[ℝ] (ι' → ℝ)) {β : ℝ → ℝ} (hβ : IsCutoff β) {a : I → ℂ} (ha : a ∈ polydisc I)
include ha

/-- **The composition with a complex linear map preserves the forms with `ρ_a ξ = ξ`.** -/
theorem hatOp_postOp {L : F →L[ℝ] F'} {ξ : (W.cform hJ 2 le_rfl) 0} {ξ' : (W.cform hJ' 2 le_rfl) 0}
    (h : ∀ y, (EndBundle.const W J₁ hJ').ev le_rfl 0 y ξ' = L.comp ((EndBundle.const W J₀ hJ).ev le_rfl 0 y ξ))
    (h0 : N.hatOp (EndBundle.const W J₀ hJ) le_rfl e hβ a 0 ξ = ξ) : N.hatOp (EndBundle.const W J₁ hJ') le_rfl e' hβ a 0 ξ' = ξ' := by
  rw [N.fixed_iff hJ e hβ ha] at h0
  rw [N.fixed_iff hJ' e' hβ ha]
  let M : (ι → ℝ) →ₗ[ℝ] (ι' → ℝ) := (e' : F' →ₗ[ℝ] (ι' → ℝ)) ∘ₗ (L : F →ₗ[ℝ] F') ∘ₗ (e.symm : (ι → ℝ) →ₗ[ℝ] F)
  have eP : ∀ i p, N.sideP hJ' e' i ξ' p = M (N.sideP hJ e i ξ p) := fun i p => by
    refine (congrArg (fun T : E2 →L[ℝ] F' => e' (T (X.ds (N.φ (i, true)) (X.polar (N.φ (i, true)) p)))) (h _)).trans ?_
    exact (congrArg (fun v => e' (L v)) (e.symm_apply_apply _)).symm
  have eN : ∀ i p, N.sideN hJ' e' i ξ' p = M (N.sideN hJ e i ξ p) := fun i p => by
    refine Eq.trans ?_ (map_neg M _).symm
    refine congrArg Neg.neg ((congrArg (fun T : E2 →L[ℝ] F' => e' (T (X.ds (N.φ (i, false)) (X.polar (N.φ (i, false)) p)))) (h _)).trans ?_)
    exact (congrArg (fun v => e' (L v)) (e.symm_apply_apply _)).symm
  intro i hi
  obtain ⟨h1, h2⟩ := h0 i hi
  refine ⟨fun s t hs => ?_, fun s t h3 h4 => ?_⟩
  · rw [eP, eN, (h1 s t hs).1, (h1 s t hs).2, map_zero]; exact ⟨rfl, rfl⟩
  · obtain ⟨h5, h6⟩ := h2 s t h3 h4
    rw [eP, eN, eP, eN, ← map_smul, ← map_smul, ← map_add, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_smul, ← h5, ← h6]
    exact ⟨rfl, rfl⟩

/-- **A form with `ρ_a ξ = ξ` is determined by its values at the points with `s < R/2 + 1`.** So an operator with values in these forms does not depend on the partition of unity which is used to
write it down. -/
theorem eq_zero_of_hatOp {ξ : (W.cform hJ 2 le_rfl) 0} (h : N.hatOp (EndBundle.const W J₀ hJ) le_rfl e hβ a 0 ξ = ξ)
    (h0 : ∀ y ∉ W.pts, y ∈ N.mid a → (EndBundle.const W J₀ hJ).ev le_rfl 0 y ξ = 0) : ξ = 0 := by
  refine (EndBundle.const W J₀ hJ).ev_inj (hℓ := le_rfl) (m := 0) fun y => ?_
  rw [map_zero]
  by_cases hy : y ∈ W.pts
  · exact ((EndBundle.const W J₀ hJ).ev_mem_forms (hℓ := le_rfl) ξ).1.zero y hy
  by_cases hm : y ∈ N.mid a
  · exact h0 y hy hm
  obtain ⟨i, hi, b, z, hz, hzy⟩ := Necks.of_notMem_below hm
  have hR := EndSystem.ten_lt ha hi
  have hz1 : z ∈ closedBall (0 : ℂ) 1 := closedBall_subset_closedBall (Necks.exp_le_one (by linarith)) hz
  obtain ⟨p, hp, rfl⟩ := N.exists_polar (q := (i, b)) ⟨z, hz1, hzy⟩ fun h => hy (h ▸ N.mem _)
  have hs : glLength (a i) / 2 + 1 ≤ p.1 := not_lt.1 fun h1 => hm ((Necks.polar_mem_below hi b hp (Necks.NeckGluing.mid_pos ha)).2 h1)
  by_cases hk : X.polar (N.φ (i, b)) p ∈ N.kept a
  swap
  · exact N.ev_eq_zero hJ e hβ ha h hk
  have hs' := hk i hi b p hp rfl
  obtain ⟨h1, h2⟩ := ((N.fixed_iff hJ e hβ ha ξ).1 h i hi).2 p.1 p.2 hp (by linarith)
  have h3 : ∀ b', (EndBundle.const W J₀ hJ).ev le_rfl 0 (X.polar (N.φ (i, b')) (glLength (a i) - p.1, glTwist (a i) - p.2)) ξ = 0 := fun b' =>
    h0 _ ((N.disk (i, b')).polar_notMem (p := (_, _)) (by change 0 ≤ glLength (a i) - p.1; linarith))
      ((Necks.polar_mem_below (p := (_, _)) hi b' (by change 0 ≤ glLength (a i) - p.1; linarith) (Necks.NeckGluing.mid_pos ha)).2 (by change glLength (a i) - p.1 < glLength (a i) / 2 + 1; linarith))
  have hd := N.disk (i, b)
  have h4 : (EndBundle.const W J₀ hJ).ev le_rfl 0 (X.polar (N.φ (i, b)) p) ξ (X.ds (N.φ (i, b)) (X.polar (N.φ (i, b)) p)) = 0 := by
    cases b
    · have h5 : N.sideP hJ e i ξ (glLength (a i) - p.1, glTwist (a i) - p.2) = 0 := by unfold Necks.sideP; rw [h3 true]; simp
      rw [h5, hβ.one_of_le (glLength (a i) / 2 - p.1) (by linarith), smul_zero, sub_self, zero_smul, add_zero, smul_zero] at h2
      exact e.map_eq_zero_iff.1 (neg_eq_zero.1 h2)
    · have h5 : N.sideN hJ e i ξ (glLength (a i) - p.1, glTwist (a i) - p.2) = 0 := by unfold Necks.sideN; rw [h3 false]; simp
      rw [h5, hβ.zero_of_ge (s := p.1 - glLength (a i) / 2) (by linarith), smul_zero, zero_smul, add_zero, smul_zero] at h1
      exact e.map_eq_zero_iff.1 h1
  rw [← EndBundle.antiForm_eq ((EndBundle.const W J₀ hJ).ev_mem_forms ξ).1 (hd.polar_notMem hp) hd.hol (hd.polar_mem hp) (by rw [hd.apply_polar hp]; exact expPolar_ne_zero p), h4, map_zero]

theorem eq_of_hatOp {ξ ξ' : (W.cform hJ 2 le_rfl) 0} (h : N.hatOp (EndBundle.const W J₀ hJ) le_rfl e hβ a 0 ξ = ξ) (h' : N.hatOp (EndBundle.const W J₀ hJ) le_rfl e hβ a 0 ξ' = ξ')
    (h0 : ∀ y ∉ W.pts, y ∈ N.mid a → (EndBundle.const W J₀ hJ).ev le_rfl 0 y ξ = (EndBundle.const W J₀ hJ).ev le_rfl 0 y ξ') : ξ = ξ' :=
  sub_eq_zero.1 (eq_zero_of_hatOp hJ N e hβ ha (by rw [map_sub, h, h']) fun y hy hm => by rw [map_sub, h0 y hy hm, sub_self])

omit ha
variable {Z : ScBanach} {C : Set (Z 0)} {r : ScRetraction Z C} {V P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Multiplication by `c(w_p)`**, where `c(q) : F → F'` is complex linear and smooth in `q`, as a family of operators for both filtrations. It preserves the forms with `ρ_a ξ = ξ`. -/
theorem exists_mulFib (𝒟 : PullData N r V P) {c : V → F →L[ℝ] F'} (hc : ContDiff ℝ ∞ c) (hcJ : ∀ q v, c q (J₀ v) = J₁ (c q v)) :
    ∃ A : Z 0 → (W.cform hJ 2 le_rfl) 0 →L[ℝ] (W.cform hJ' 2 le_rfl) 0, ScFibMap (E := Z) (F := W.cform hJ 2 le_rfl) (F' := W.cform hJ' 2 le_rfl) r.U A ∧
      (∀ p ∈ r.U, ∀ ξ, ∀ y ∉ W.pts, (EndBundle.const W J₁ hJ').ev le_rfl 0 y (A p ξ) = (c (𝒟.w p y)).comp ((EndBundle.const W J₀ hJ).ev le_rfl 0 y ξ)) ∧
      ∀ p ∈ r.U, r p = p → ∀ ξ, N.hatOp (EndBundle.const W J₀ hJ) le_rfl e hβ (𝒟.a p) 0 ξ = ξ → N.hatOp (EndBundle.const W J₁ hJ') le_rfl e' hβ (𝒟.a p) 0 (A p ξ) = A p ξ := by
  classical
  have hU := r.relOpen
  -- the direct sum of the fibres
  let K : F × F' →L[ℝ] F × F' := J₀.prodMap J₁
  have hK : ∀ v, K (K v) = -v := fun v => Prod.ext (hJ v.1) (hJ' v.2)
  let c' : V → F × F' →L[ℝ] F × F' := fun q => (ContinuousLinearMap.inr ℝ F F').comp ((c q).comp (ContinuousLinearMap.fst ℝ F F'))
  have hc' : ContDiff ℝ ∞ c' := contDiff_const.clm_comp (hc.clm_comp contDiff_const)
  have hcK : ∀ q v, c' q (K v) = K (c' q v) := fun q v => Prod.ext (map_zero J₀).symm (hcJ q v.1)
  obtain ⟨S, hS⟩ := exists_postOp hJ hK W (L := ContinuousLinearMap.inl ℝ F F') (fun v => Prod.ext rfl (map_zero J₁).symm) (le_refl 2)
  obtain ⟨T, hT⟩ := exists_postOp hK hJ' W (L := ContinuousLinearMap.snd ℝ F F') (fun v => rfl) (le_refl 2)
  -- the multiplication
  have hd := (hU.prod_univ (W.cform hK 2 le_rfl)).isScDomain
  have hM := 𝒟.toMapFamily.isScSmooth_mulFam hK hc' hcK hU
  have hcont : ∀ p ∈ r.U, Continuous fun ξ => 𝒟.toMapFamily.mulFam hK hc' hcK hU (p, ξ) := fun p hp =>
    (continuousOn_of_isScSmooth hM).comp_continuous (Continuous.prodMk_right p) fun ξ => ⟨hp, mem_univ _⟩
  let M : Z 0 → (W.cform hK 2 le_rfl) 0 →L[ℝ] (W.cform hK 2 le_rfl) 0 := fun p => if hp : p ∈ r.U then ⟨(𝒟.toMapFamily.isLinearMap_mulFam hK hc' hcK hU hp).mk' _, hcont p hp⟩ else 0
  have hMv : ∀ p ∈ r.U, ∀ ξ, M p ξ = 𝒟.toMapFamily.mulFam hK hc' hcK hU (p, ξ) := fun p hp ξ => by simp only [M]; rw [dif_pos hp]; rfl
  have hM' : ScFibMap (E := Z) (F := W.cform hK 2 le_rfl) (F' := W.cform hK 2 le_rfl) r.U M := by
    obtain ⟨T₁, h1, h2⟩ := 𝒟.toMapFamily.isScSmooth_mulFam_shift hK hc' hcK hU
    exact ⟨hM.congr hd fun p hp => (hMv p.1 hp.1 p.2).symm, T₁, h1, fun p hp ξ => by rw [hMv p hp]; exact h2 p hp ξ⟩
  have hi : IsScSmooth (E := Z) (F := Z) r.U fun p => p := isScSmooth_id hU.isScDomain
  have h1 := ScFibMap.comp hU hU hi (mapsTo_id r.U) hM' (ScFibMap.const hU S)
  have h2 := ScFibMap.comp hU hU hi (mapsTo_id r.U) (ScFibMap.const hU T) h1
  refine ⟨_, h2, fun p hp ξ y hy => ?_, fun p hp hrp ξ h => ?_⟩
  · change (EndBundle.const W J₁ hJ').ev le_rfl 0 y (T 0 (M p (S 0 ξ))) = _
    rw [hT, hMv p hp, 𝒟.toMapFamily.ev_mulFam hK hc' hcK hU hp _ hy, hS]
    rfl
  · let u : (F × F') ≃L[ℝ] (Fin (Module.finrank ℝ (F × F')) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := F × F') (F := Fin (Module.finrank ℝ (F × F')) → ℝ) (Module.finrank_fin_fun ℝ).symm
    have ha := 𝒟.a_mem hp
    have h3 := hatOp_postOp hJ hK N e u hβ ha (fun y => hS 0 ξ y) h
    have h4 := 𝒟.hatOp_mul hK u hβ hc' hcK hp hrp h3
    refine hatOp_postOp hK hJ' N u e' hβ ha (ξ := M p (S 0 ξ)) (fun y => hT 0 _ y) ?_
    rw [hMv p hp]; exact h4

end Post

/-! ## 3. The change of the fibre for the glued maps -/

section Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable (X : ChartData δ)

/-- The parameters for which the target retraction is defined. -/
def tgtSet : Set (X.Sp 0) := {p | p.1 ∈ (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB).U}

variable {X}

theorem mem_tgtSet {p : X.Sp 0} (hp : p ∈ X.O) : p ∈ X.tgtSet := tgtDom_of_mem hp

theorem relOpen_tgtSet : IsRelOpenInQuadrant X.Sp {p | ∀ m, 0 ≤ p.1.1 m} X.tgtSet := by
  obtain ⟨O, hO, h⟩ := (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB).relOpen.relOpen
  exact ⟨X.retr.relOpen.isPartialQuadrant, Prod.fst ⁻¹' O, hO.preimage continuous_fst, by unfold tgtSet; rw [h]; rfl⟩

/-- **The change of the fibre**: `(p, ξ) ↦ (id × Dg(u_p)) ⊗ ℂ · ξ`, with the component `u_p` in `ℝᴺ` of the glued map, is an sc-smooth family of operators for both filtrations, and it preserves the
forms with `ρ_a ξ = ξ`. -/
theorem exists_fibreChange {N' : ℕ} {g : RN X.N → RN N'} (hg : ContDiff ℝ ∞ g) : ∃ A : X.Sp 0 → X.Fm 0 →L[ℝ] (formSc N' δ X.hB) 0,
    ScFibMap (E := X.Sp) (F := X.Fm) (F' := formSc N' δ X.hB) X.tgtSet A ∧
      ∀ p ∈ X.O, ∀ ξ, (∀ y ∉ (endSystem δ X.hB).pts, y ∈ (X.𝓕.𝔅.necks X.hB).kept (hatPar p.1) →
        evF 0 y (A p ξ) = (cxD g (wAt X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) p.1 X.β y)).comp (evF 0 y ξ)) ∧
      (hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar p.1) 0 ξ = ξ → hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar p.1) 0 (A p ξ) = A p ξ) := by
  have hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j := fun c => SmallDiskStructure.agreesOn_j
  have hb := isBundleBase_tgt (hB := X.hB) X.hβ X.R hk
  obtain ⟨P, i1, i2, i3, 𝒟, e1, -, e3⟩ := exists_glueData X.𝓕.𝔅 X.L X.hB X.hβ hk _ hb.sub hb.value
  obtain ⟨A, h1, h2, h3⟩ := exists_mulFib mulI_mulI mulI_mulI (X.𝓕.𝔅.necks X.hB) (crdCx X.N) (crdCx N') X.hβ 𝒟 (contDiff_cxD hg) (cxD_mulI g)
  have hU := relOpen_tgtSet (X := X)
  have hf : IsScSmooth (E := X.Sp) (F := GSp δ X.hB X.N) X.tgtSet fun p => p.1 := (ScBanach.prodFstOp _ _).isScSmooth hU.isScDomain
  have h4 := ScFibMap.comp hU (tgtRet X.hβ X.𝓕.𝔅 X.R X.hB).relOpen hf (fun _ h => h) h1 (ScFibMap.const hU (ScOperator.id X.Fm))
  refine ⟨fun p => A p.1, h4.congr hU fun p _ => ContinuousLinearMap.ext fun ξ => rfl, fun p hp ξ => ⟨fun y hy hyk => ?_, fun h => ?_⟩⟩
  · refine (h2 p.1 (tgtDom_of_mem hp) ξ y hy).trans ?_
    rw [e3 p.1 (tgtDom_of_mem hp) y hy hyk]
    have h5 := mem_dom_of_kept (mem_hatDom hp) hy hyk
    have h6 : wAt X.𝓕.𝔅 X.L X.hB hk p.1 X.β y = wAt X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) p.1 X.β y :=
      congrArg Prod.snd ((glueMap_proj X.𝓕.𝔅 X.L hk X.hβ p.1 h5).trans (glueMap_proj X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) X.hβ p.1 h5).symm)
    exact congrArg (fun q => (cxD g q).comp (evF 0 y ξ)) h6
  · have h5 := h3 p.1 (tgtDom_of_mem hp) (tgt_eq hp) ξ
    rw [e1] at h5
    exact h5 h

namespace FormData

variable {X' : ChartData δ} {D D₂ : X.FormData} {D' : X'.FormData} {p : X.Sp 0} {p' : X'.Sp 0} {hp : p ∈ X.O} {hp' : p' ∈ X'.O}

/-- The forms in the fibre over `p` satisfy `ρ_a ξ = ξ`. -/
theorem hatRho_of_mem {ξ : X.Fm 0} (h : ξ ∈ X.Fm.levelSub (D.model.fib ⟨p, hp⟩) 0) : hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar p.1) 0 ξ = ξ := ((D.mem_fib_iff ⟨p, hp⟩ ξ).1 h).1

/-- **An operator represents `Φ`, if its values satisfy `ρ_{a'} ξ' = ξ'` and if at the points with `s < R'/2 + 1` they are the values of the form `Ψ̄(p, ξ) ∘ TΦ⁻¹`.** The other values are not needed:
they are determined by these. -/
theorem Represents.of_values {Φ : Building.Iso (glued p hp) (glued p' hp')} {A : X.Fm 0 →L[ℝ] X'.Fm 0}
    (h1 : ∀ ξ : X.Fm.levelSub (D.model.fib ⟨p, hp⟩) 0, hatRho X'.𝓕.𝔅 X'.hB X'.hβ (hatPar p'.1) 0 (A ξ.1) = A ξ.1)
    (h2 : ∀ ξ : X.Fm.levelSub (D.model.fib ⟨p, hp⟩) 0, ∀ y ∉ (endSystem δ X'.hB).pts, y ∈ (X'.𝓕.𝔅.necks X'.hB).mid (hatPar p'.1) → ∀ v,
      evF 0 y (A ξ.1) (shiftJ (NodedSurface.sigma X'.Y).j (MultiDisks.withK (X'.str p')).j y v) = embC X'.L.emb J.Jtilde ((glued p' hp').data.u (pr p' y))
        ((Φ.act 0 (D.fibreEquiv₀ ⟨p, hp⟩ (m := 0) (Nat.zero_le 1) ξ)).1 (pr p' y) (MultiDisks.D X'.𝓕.𝔅.𝒟 (gluePar p'.1) (X'.𝓕.agrees_parO p') y v))) :
    Represents D D' Φ A := by
  intro ξ
  obtain ⟨η, hη⟩ := (D'.fibreEquiv₀ ⟨p', hp'⟩ (m := 0) (Nat.zero_le 1)).surjective (Φ.act 0 (D.fibreEquiv₀ ⟨p, hp⟩ (m := 0) (Nat.zero_le 1) ξ))
  have h3 : A ξ.1 = η.1 := by
    refine eq_of_hatOp mulI_mulI (X'.𝓕.𝔅.necks X'.hB) (crdCx X'.N) X'.hβ (hatPar_mem (mem_hatDom hp')) (h1 ξ) (hatRho_of_mem η.2) fun y hy hym => ?_
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := (LinearMap.injective_iff_surjective (f := (shiftJ (NodedSurface.sigma X'.Y).j (MultiDisks.withK (X'.str p')).j y : E2 →ₗ[ℝ] E2))).1 ((D'.good p' hp').inj y) w
    refine (h2 ξ y hy hym v).trans ?_
    rw [← hη]
    exact D'.fibreEquiv_apply ⟨p', hp'⟩ Building.isLevel_zero (Nat.zero_le 1) η hym v
  exact ⟨h3 ▸ η.2, (congrArg _ (Subtype.ext h3)).trans hη⟩

/-- **The identity of the forms represents the identity of the building, for any two projections `Pr`.** -/
theorem represents_refl : Represents D D₂ (Building.Iso.refl (glued p hp)) (ContinuousLinearMap.id ℝ (X.Fm 0)) := by
  refine Represents.of_values (fun ξ => hatRho_of_mem ξ.2) fun ξ y hy hym v => ?_
  rw [Building.Iso.act_refl]
  exact (D.fibreEquiv_apply ⟨p, hp⟩ Building.isLevel_zero (Nat.zero_le 1) ξ hym v).symm

/-- **The fibres do not depend on the projection `Pr`.** -/
theorem fib_eq_fib (D D₂ : X.FormData) (p : X.O) : D.model.fib p = D₂.model.fib p :=
  le_antisymm (fun ξ h => (represents_refl (D := D) (D₂ := D₂) (hp := p.2) ⟨ξ, h⟩).1) fun ξ h => (represents_refl (D := D₂) (D₂ := D) (hp := p.2) ⟨ξ, h⟩).1

end FormData

end ChartData

end Glue

end SFT
