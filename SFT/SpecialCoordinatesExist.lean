import SFT.ReebTube
import SFT.TubularMap
import SFT.UnitaryTransport

/-!
# Special coordinates exist

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, **Lemma 18.13**: every periodic orbit of a stable
Hamiltonian structure, with an admissible `J`, has special coordinates.

Let `γ` represent the orbit, `γ' = τ R(γ)`.  The tube `(t, v) ↦ φ_{τ t}(σ(v))` along `γ` (`SFT.ReebTube`), with a unitary
frame of `ξ_{γ(0)}`, reduces the frame problem to a path of complex structures `J_t` on `F` which are compatible with a
constant symplectic form, with a constant monodromy; a periodic unitary frame is given by
`ComplexStr.exists_transport`.  The tube with this frame is changed near one value of `t` to a periodic map
(`exists_periodic_map`), whose inverse near the loop is the coordinate transformation (`exists_tubular`).

## Main result

* **`exists_specialCoord`**, **`lemma_18_13_holds`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped Manifold RealInnerProductSpace

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **A unitary frame of `ξ_q`**. -/
theorem exists_frame (J : H.CompatibleJ) (J₀ : ComplexStr F) (hF : finrank ℝ F = 2 * (n - 1)) (q : Q)
    (hq : finrank ℝ (H.xi q) = 2 * (n - 1)) :
    ∃ A : F →L[ℝ] E, (∀ v, A v ∈ H.xi q) ∧ (∀ w ∈ H.xi q, ∃ v, A v = w) ∧ Injective A ∧
      (∀ v, J.J q (A v) = A (J₀.J v)) ∧ ∀ u v, H.om q ![A u, A v] = J₀.om u v := by
  let J' : H.xi q →ₗ[ℝ] H.xi q := LinearMap.codRestrict _ ((J.J q).toLinearMap ∘ₗ (H.xi q).subtype)
    fun v => J.mem_xi q v
  let w : H.xi q →ₗ[ℝ] H.xi q →ₗ[ℝ] ℝ := (twoLin (H.om q)).domRestrict₁₂ (H.xi q) (H.xi q)
  have hw : ∀ u v : H.xi q, w u v = H.om q ![(u : E), v] := fun u v => twoLin_apply _ _ _
  have hJ' : ∀ v : H.xi q, ((J' v : H.xi q) : E) = J.J q v := fun _ => rfl
  have hskew : ∀ u v : H.xi q, w u v = -w v u := fun u v => by rw [hw, hw]; exact two_swap _ _ _
  obtain ⟨A, h1, h2⟩ := J₀.exists_unitary_equiv (W := H.xi q) (J' := J')
    (fun v => Subtype.ext (J.sq q v v.2)) (w := w) hskew
    (fun u v => by rw [hw, hw]; exact J.symm q u u.2 v v.2)
    (fun v hv => by
      rw [hw]; exact J.pos q v v.2 fun h => hv (Subtype.ext h)) hF hq
  let A' : F →L[ℝ] E := LinearMap.toContinuousLinearMap ((H.xi q).subtype ∘ₗ A.toLinearMap)
  have hA' : ∀ v, A' v = (A v : E) := fun _ => rfl
  refine ⟨A', fun v => (A v).2, fun x hx => ⟨A.symm ⟨x, hx⟩, ?_⟩, fun u v h => A.injective (Subtype.ext h),
    fun v => ?_, fun u v => ?_⟩
  · rw [hA', A.apply_symm_apply]
  · rw [hA', hA', h1, hJ']
  · have h3 := h2 u (J₀.J (-v))
    rw [hw, h1, hJ', hJ', J.sq q _ (A (-v)).2, map_neg, Submodule.coe_neg, neg_neg] at h3
    rw [hA', hA', h3, map_neg, inner_neg_right]
    exact (J₀.skew u v).symm

variable [T2Space Q]

/-- **Lemma 18.13**, for one representative `γ` with `γ' = τ R(γ)`. -/
theorem exists_specialCoord (J : H.CompatibleJ) (J₀ : ComplexStr F) (hF : finrank ℝ F = 2 * (n - 1))
    {γ : S¹ → Q} {τ : ℝ} (hτ : 0 < τ) (hγ : SolvesReeb H γ τ) (hinj : Injective γ) :
    ∃ φ : SpecialCoord J J₀, φ.loop = γ := by
  set c : ℝ → Q := fun s => γ ((s / τ : ℝ) : S¹) with hcdef
  have hc : IsCurveOn H.reeb c univ := hγ.curve hτ
  have hcγ : ∀ t : ℝ, c (τ * t) = γ (t : S¹) := fun t => by
    simp only [hcdef]; rw [mul_div_cancel_left₀ _ hτ.ne']
  have hcτ : c τ = c 0 := by
    simp only [hcdef]; rw [div_self hτ.ne', zero_div]; congr 1; simp
  have hcper : ∀ t : ℝ, c (τ * (t + 1)) = c (τ * t) := fun t => by
    rw [hcγ, hcγ]; congr 1; exact AddCircle.coe_add_period 1 t
  obtain ⟨A, hA, hA', hAi, hAJ, hAom⟩ := exists_frame J J₀ hF (c 0) (finrank_xi H (c 0))
  let L := tubeL H τ (c 0) A
  have hLi : ∀ t, Injective (L t) := tubeL_injective hc τ A hA hA' hAi
  have hLom : ∀ t u v, H.om (c (τ * t)) ![L t u, L t v] = J₀.om u v := fun t u v => by
    rw [om_tubeL hc, hAom]
  let Jt := tubeJ (c := c) τ A J
  have hLJ : ∀ t v, L t (Jt t v) = J.J (c (τ * t)) (L t v) := tubeL_tubeJ hc τ A hτ.ne' hA hA' hAi J
  have hLxi : ∀ t v, L t v ∈ H.xi (c (τ * t)) := tubeL_mem_xi hc τ A hA
  obtain ⟨M, hM1, hM2⟩ := exists_monodromy hc τ A hcτ hA hA' hAi
  -- the periodic unitary frame
  obtain ⟨W, hWs, hWJ, hWom, hWM⟩ := J₀.exists_transport (Jt := Jt)
    (contDiff_tubeJ hc τ A hτ.ne' hA hA' hAi J)
    (fun t v => hLi t (by rw [hLJ, hLJ, J.sq _ _ (hLxi t v), map_neg]))
    (fun t u v => by
      rw [← hLom t, ← hLom t, hLJ, hLJ]; exact J.symm _ _ (hLxi t u) _ (hLxi t v))
    (ContinuousLinearMap.ext fun v => hAi (by
      have h1 := hLJ 0 v
      rw [show L 0 (Jt 0 v) = A (Jt 0 v) from tubeL_zero hc τ A _, show L 0 v = A v from tubeL_zero hc τ A _,
        mul_zero, hAJ] at h1
      exact h1))
    (M := M) (fun u v => by
      rw [← hAom, hM1, hM1, ← hLom 1, mul_one, hcτ])
    (fun t v => hLi t (by
      rw [← hM2 t, hLJ t, ← hM2 t]
      have h1 := hLJ (t + 1) v
      rw [hcper] at h1
      exact h1))
  -- the tube in this frame
  let m : ℝ × F → ℝ × F := fun y => (y.1, W y.1 y.2)
  let Θ : ℝ × F → Q := fun y => tube H τ (c 0) A (m y)
  have hm : ∀ y : ℝ × F, y.1 ∈ Ioo (0 : ℝ) 3 → ContDiffAt ℝ ∞ m y := fun y hy => by
    have h1 : ContDiffAt ℝ ∞ W y.1 := hWs.contDiffAt (isOpen_Ioo.mem_nhds hy)
    exact contDiffAt_fst.prodMk ((ContDiffAt.comp y h1 contDiffAt_fst).clm_apply contDiffAt_snd)
  have hm0 : ∀ t : ℝ, m (t, 0) = (t, 0) := fun t => Prod.ext rfl (map_zero (W t))
  have hmD : ∀ t ∈ Ioo (0 : ℝ) 3, HasFDerivAt m
      ((ContinuousLinearMap.fst ℝ ℝ F).prod ((W t).comp (ContinuousLinearMap.snd ℝ ℝ F))) (t, 0) := fun t ht => by
    have h1 : HasFDerivAt W (fderiv ℝ W t) t :=
      ((hWs.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : ℝ × F => W y.1) ((fderiv ℝ W t).comp (ContinuousLinearMap.fst ℝ ℝ F)) (t, 0) :=
      HasFDerivAt.comp (g := W) (f := Prod.fst) (t, (0 : F)) h1 hasFDerivAt_fst
    refine (hasFDerivAt_fst.prodMk (h2.clm_apply hasFDerivAt_snd)).congr_fderiv
      (ContinuousLinearMap.ext fun w => Prod.ext rfl ?_)
    change W t w.2 + (fderiv ℝ W t w.1) 0 = W t w.2
    rw [map_zero, add_zero]
  have hΘs : ∀ t ∈ Ioo (0 : ℝ) 3, SmoothNear E Θ t := fun t ht => by
    have h1 : Tendsto m (𝓝 (t, 0)) (𝓝 (t, 0)) := by
      have := (hm (t, 0) ht).continuousAt.tendsto
      rwa [hm0] at this
    have h2 : ∀ᶠ y : ℝ × F in 𝓝 (t, 0), y.1 ∈ Ioo (0 : ℝ) 3 :=
      continuousAt_fst.eventually (isOpen_Ioo.mem_nhds ht)
    filter_upwards [h1.eventually (tube_good hc τ A t), h2] with y a1 a2
    exact ContMDiffAt.comp (g := tube H τ (c 0) A) (f := m) y a1.1 (hm y a2).contMDiffAt
  have hΘ0 : ∀ t : ℝ, Θ (t, 0) = γ (t : S¹) := fun t => by
    change tube H τ (c 0) A (m (t, 0)) = _
    rw [hm0, tube_axis hc, hcγ]
  have hΘD : ∀ t ∈ Ioo (0 : ℝ) 3, ∀ w : ℝ × F, mapD E Θ (t, 0) w =
      (w.1 * τ) • H.reeb (c (τ * t)) + L t (W t w.2) := fun t ht w => by
    have h1 := tube_hasMFDerivAt hc τ A (tube_smooth hc τ A t)
    rw [← hm0 t] at h1
    have h2 := (HasMFDerivAt.comp (t, (0 : F)) h1 (hmD t ht).hasMFDerivAt).mfderiv
    have h3 : mapD E Θ (t, 0) = (tubeD H τ (c 0) A (m (t, 0))).comp
      ((ContinuousLinearMap.fst ℝ ℝ F).prod ((W t).comp (ContinuousLinearMap.snd ℝ ℝ F))) := h2
    rw [h3, hm0]
    exact tubeD_apply hc τ A t (w.1, W t w.2)
  have hsub : ∀ t ∈ Ioo (0 : ℝ) 2, t ∈ Ioo (0 : ℝ) 3 ∧ t + 1 ∈ Ioo (0 : ℝ) 3 := fun t ht =>
    ⟨⟨ht.1, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  obtain ⟨Ψ, hper, hΨ⟩ := exists_periodic_map (Θ := Θ) hΘs
    (fun t _ => by rw [hΘ0, hΘ0]; congr 1; exact AddCircle.coe_add_period 1 t)
    (fun t ht => ContinuousLinearMap.ext fun w => by
      rw [hΘD _ (hsub t ht).2, hΘD _ (hsub t ht).1, hcper]
      congr 1
      rw [← hWM t ht]; exact hM2 t _)
  have hγk : ∀ (s : ℝ) (k : ℤ), γ (((s + k : ℝ)) : S¹) = γ (s : S¹) := fun s k => by
    have h1 : ((k : ℝ) : S¹) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
    have h2 : (((s + k : ℝ)) : S¹) = s := by rw [AddCircle.coe_add, h1, add_zero]
    rw [h2]
  have hΨ0 : ∀ t : ℝ, Ψ (t, 0) = γ (t : S¹) := fun t => by
    obtain ⟨-, s, -, k, hk, h1, -⟩ := hΨ t
    rw [h1, hΘ0, hk, hγk]
  have hΨD : ∀ t : ℝ, ∃ s ∈ Ioo (0 : ℝ) 3, γ (t : S¹) = c (τ * s) ∧ ∀ w : ℝ × F, mapD E Ψ (t, 0) w =
      (w.1 * τ) • H.reeb (c (τ * s)) + L s (W s w.2) := fun t => by
    obtain ⟨-, s, hs, k, hk, -, h1⟩ := hΨ t
    have hs' : s ∈ Ioo (0 : ℝ) 3 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ⟨s, hs', by rw [hcγ, hk, hγk], fun w => by rw [h1, hΘD s hs']⟩
  have hbij : ∀ t, Bijective (mapD E Ψ (t, 0)) := fun t => by
    obtain ⟨s, hs, -, h1⟩ := hΨD t
    have h2 := tubeD_bijective hc τ A hτ.ne' hA hA' hAi s
    have hWb : Bijective (W s) := by
      have h3 := J₀.surjective_of_om (hWom s hs)
      exact ⟨LinearMap.injective_iff_surjective.2 h3, h3⟩
    have h3 : (mapD E Ψ (t, 0) : ℝ × F → E) = tubeD H τ (c 0) A (s, 0) ∘ Prod.map id (W s) :=
      funext fun w => by rw [h1]; exact (tubeD_apply hc τ A s (w.1, W s w.2)).symm
    rw [h3]; exact h2.comp (bijective_id.prodMap hWb)
  obtain ⟨φ, hφ1, hφ2, hφ3⟩ := exists_tubular hper (fun t => (hΨ t).1) hbij fun s t h => by
    rw [hΨ0, hΨ0] at h; exact hinj h
  have hlift : liftMap φ = Ψ := funext hφ2
  have hφ0 : ∀ t : ℝ, φ.symm ((t : S¹), 0) = γ (t : S¹) := fun t => (hφ2 (t, 0)).trans (hΨ0 t)
  have hφD : ∀ y, liftD E φ y = mapD E Ψ y := fun y => by rw [liftD, hlift]; rfl
  refine ⟨⟨φ, hφ1, fun y hy => by rw [hlift]; exact (hφ3 y hy).1, fun y hy => by rw [hφD]; exact (hφ3 y hy).2,
    fun t v => ?_, fun t v => ?_, fun t v w => ?_⟩, funext fun t => ?_⟩
  · obtain ⟨s, hs, e, h1⟩ := hΨD t
    rw [hφ0, hφD, h1, e, zero_mul, zero_smul, zero_add]
    exact hLxi s _
  · obtain ⟨s, hs, e, h1⟩ := hΨD t
    rw [hφ0, hφD, h1, h1, e, zero_mul, zero_smul, zero_add, zero_add]
    change J.J (c (τ * s)) (L s (W s v)) = L s (W s (J₀.J v))
    rw [← hLJ, hWJ s hs]
  · obtain ⟨s, hs, e, h1⟩ := hΨD t
    rw [hφ0, hφD, h1, h1, e, zero_mul, zero_smul, zero_add, zero_add]
    change H.om (c (τ * s)) ![L s (W s v), J.J (c (τ * s)) (L s (W s w))] = _
    rw [← hLJ, hWJ s hs, hLom, hWom s hs, J₀.om_J]
  · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact hφ0 t

/-- **Lemma 18.13**: special coordinates exist for every representative of every periodic orbit, for every admissible `J`. -/
theorem lemma_18_13_holds (J : H.CompatibleJ) {P : PeriodicOrbit E Q} (hP : IsReebOrbit H P) (J₀ : ComplexStr F)
    (hF : finrank ℝ F = 2 * (n - 1)) : lemma_18_13 J P J₀ := fun γ hγ =>
  exists_specialCoord J J₀ hF P.minPeriod_pos (hP γ hγ) γ.2.inj

end SFT
