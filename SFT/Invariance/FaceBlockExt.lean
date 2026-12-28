import SFT.Hamiltonian.FaceBlock

/-!
# Coordinates at a face when the operators of the parts are not onto

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 14.1.

* **`BlockData.nonempty_faceBlock_of_ext`**: the coordinates `FaceBlock` exist if there is a related pair of operators for which the kernel of the operator of the building has finite dimension, and if there are forms with given restrictions to the parts and the values `0` over the cylinders. The operators of the parts need not be onto; so this applies to buildings which are not solutions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Function Module Topology

noncomputable section

namespace SFT

variable {V T K Tp Kp Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup Tp] [NormedSpace ℝ Tp] [CompleteSpace Tp] [NormedAddCommGroup Kp] [NormedSpace ℝ Kp] [CompleteSpace Kp] [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [T1Space Z]

namespace BlockData

variable (𝔅 : BlockData V T K Tp Kp Z)

/-- **The coordinates exist**, for every `h` with `ρ h = 1`, if there are one related pair `S₀`, `S₀_p` such that `ker S₀` is of finite dimension, and forms with given restrictions to the parts and the values `0` over the cylinders. -/
theorem nonempty_faceBlock_of_ext {S₀ : T →L[ℝ] K} {Sp₀ : Tp →L[ℝ] Kp} (h₀ : 𝔅.Related S₀ Sp₀) (hs : ∀ κ, ∃ k, 𝔅.np k = κ ∧ 𝔅.nz k = 0) (hf : FiniteDimensional ℝ (LinearMap.ker (S₀ : T →ₗ[ℝ] K))) {h : T} (hh : 𝔅.ρ h = 1) : Nonempty (FaceBlock 𝔅 h) := by
  obtain ⟨P, hP⟩ := 𝔅.exists_part
  have hDN : ∀ n : 𝔅.N, ∃ v, 𝔅.D v = n.1 := fun n => (𝔅.range_D n.1).1 n.2
  have hP' : ∀ (n : 𝔅.N) v, 𝔅.D v = n.1 → P n = 𝔅.Dp v := fun n v hv => by rw [← hP v]; exact congrArg P (Subtype.ext hv.symm)
  -- the section over the pieces, for the vectors
  let M : Submodule ℝ 𝔅.N := LinearMap.ker (((𝔅.nz.comp S₀).comp 𝔅.N.subtypeL : 𝔅.N →L[ℝ] Z) : 𝔅.N →ₗ[ℝ] Z)
  have hM : IsClosed (M : Set 𝔅.N) := (isClosed_singleton (x := (0 : Z))).preimage ((𝔅.nz.comp S₀).comp 𝔅.N.subtypeL).continuous
  obtain ⟨σ, hσ, hσM⟩ := exists_section P M hM (fun τ => by
    obtain ⟨v, hv, hvY⟩ := 𝔅.onto τ 0
    refine ⟨⟨𝔅.D v, 𝔅.ρ_D v⟩, ?_, (hP v).trans hv⟩
    exact (h₀ v).2.trans (hvY.trans (map_zero _))) (by
    refine Module.Finite.of_injective (N := LinearMap.ker (S₀ : T →ₗ[ℝ] K))
      ((𝔅.N.subtype ∘ₗ M.subtype ∘ₗ Submodule.subtype _).codRestrict _ fun k => ?_) fun k k' e => ?_
    · obtain ⟨v, hv⟩ := hDN k.1.1
      have h1 : 𝔅.Dp v = 0 := (hP' k.1.1 v hv).symm.trans k.2
      refine 𝔅.inj _ ?_ k.1.2
      change 𝔅.np (S₀ k.1.1.1) = 0
      rw [← hv, (h₀ v).1, h1, map_zero]
    · exact Subtype.ext (Subtype.ext (Subtype.ext (show k.1.1.1 = k'.1.1.1 from congrArg (fun z : LinearMap.ker (S₀ : T →ₗ[ℝ] K) => z.1) e))))
  -- the section over the pieces, for the forms
  obtain ⟨s, hs1, hs2⟩ := exists_section 𝔅.np (LinearMap.ker (𝔅.nz : K →ₗ[ℝ] Z)) ((isClosed_singleton (x := (0 : Z))).preimage 𝔅.nz.continuous) (fun ω => by
    obtain ⟨k, h1, h2⟩ := hs ω
    exact ⟨k, h2, h1⟩) (by
    let q : ↥(LinearMap.ker (𝔅.nz : K →ₗ[ℝ] Z)) →L[ℝ] Kp := 𝔅.np.comp (LinearMap.ker (𝔅.nz : K →ₗ[ℝ] Z)).subtypeL
    have : Subsingleton ↥(LinearMap.ker (q : ↥(LinearMap.ker (𝔅.nz : K →ₗ[ℝ] Z)) →ₗ[ℝ] Kp)) := by
      refine subsingleton_of_forall_eq 0 fun k => Subtype.ext (Subtype.ext (𝔅.inj _ ?_ ?_))
      · exact LinearMap.mem_ker.1 k.2
      · exact LinearMap.mem_ker.1 k.1.2
    infer_instance)
  have hTC : ∀ n : 𝔅.N, P n = 0 ↔ n.1 ∈ 𝔅.TC := fun n => by
    constructor
    · intro h1
      obtain ⟨v, hv⟩ := hDN n
      exact ⟨v, (hP' n v hv).symm.trans h1, hv⟩
    · rintro ⟨v, hv, hvn⟩
      exact (hP' n v hvn).trans hv
  have hTCN : 𝔅.TC ≤ 𝔅.N := by rintro _ ⟨v, -, rfl⟩; exact 𝔅.ρ_D v
  -- the projection to the hyperplane
  let π : T →L[ℝ] 𝔅.N := (ContinuousLinearMap.id ℝ T - 𝔅.ρ.smulRight h).codRestrict 𝔅.N fun t => by
    change 𝔅.ρ (t - 𝔅.ρ t • h) = 0
    rw [map_sub, map_smul, hh, smul_eq_mul, mul_one, sub_self]
  have hπ : ∀ t, (π t).1 = t - 𝔅.ρ t • h := fun t => rfl
  have hπN : ∀ n : 𝔅.N, π n.1 = n := fun n => Subtype.ext (by rw [hπ, show 𝔅.ρ n.1 = 0 from n.2, zero_smul, sub_zero])
  let κ : T →L[ℝ] 𝔅.TC := (𝔅.N.subtypeL.comp (π - (σ.comp P).comp π)).codRestrict 𝔅.TC fun t => by
    refine (hTC (π t - σ (P (π t)))).1 ?_
    rw [map_sub, hσ, sub_self]
  have hκ : ∀ t, (κ t).1 = (π t).1 - (σ (P (π t))).1 := fun t => rfl
  let a : T ≃L[ℝ] ℝ × (Tp × 𝔅.TC) := ContinuousLinearEquiv.equivOfInverse (𝔅.ρ.prod ((P.comp π).prod κ))
    ((ContinuousLinearMap.fst ℝ ℝ _).smulRight h + (𝔅.N.subtypeL.comp (σ.comp (ContinuousLinearMap.fst ℝ Tp 𝔅.TC)) + 𝔅.TC.subtypeL.comp (ContinuousLinearMap.snd ℝ Tp 𝔅.TC)).comp (ContinuousLinearMap.snd ℝ ℝ _))
    (fun t => by
      change 𝔅.ρ t • h + ((σ (P (π t))).1 + (κ t).1) = t
      rw [hκ, hπ]; abel)
    (fun q => by
      obtain ⟨c, τ, e⟩ := q
      change (𝔅.ρ (c • h + ((σ τ).1 + e.1)), (P (π (c • h + ((σ τ).1 + e.1))), κ (c • h + ((σ τ).1 + e.1)))) = (c, (τ, e))
      have h1 : 𝔅.ρ (c • h + ((σ τ).1 + e.1)) = c := by
        rw [map_add, map_add, map_smul, hh, show 𝔅.ρ (σ τ).1 = 0 from (σ τ).2, show 𝔅.ρ e.1 = 0 from hTCN e.2, smul_eq_mul, mul_one, add_zero, add_zero]
      have h2 : π (c • h + ((σ τ).1 + e.1)) = σ τ + ⟨e.1, hTCN e.2⟩ := Subtype.ext (by rw [hπ, h1]; change _ = (σ τ).1 + e.1; abel)
      have h3 : P (π (c • h + ((σ τ).1 + e.1))) = τ := by rw [h2, map_add, hσ, (hTC ⟨e.1, hTCN e.2⟩).2 e.2, add_zero]
      refine Prod.ext h1 (Prod.ext h3 (Subtype.ext ?_))
      change (κ _).1 = e.1
      rw [hκ, h3, h2]
      change (σ τ).1 + e.1 - (σ τ).1 = e.1
      abel)
  have ha : ∀ t, a t = (𝔅.ρ t, (P (π t), κ t)) := fun t => rfl
  let κ' : K →L[ℝ] 𝔅.KC := (ContinuousLinearMap.id ℝ K - s.comp 𝔅.np).codRestrict 𝔅.KC fun w => by
    change 𝔅.np (w - s (𝔅.np w)) = 0
    rw [map_sub, hs1, sub_self]
  have hκ' : ∀ w, (κ' w).1 = w - s (𝔅.np w) := fun w => rfl
  let g : K ≃L[ℝ] Kp × 𝔅.KC := ContinuousLinearEquiv.equivOfInverse (𝔅.np.prod κ') (s.comp (ContinuousLinearMap.fst ℝ Kp 𝔅.KC) + 𝔅.KC.subtypeL.comp (ContinuousLinearMap.snd ℝ Kp 𝔅.KC))
    (fun w => by change s (𝔅.np w) + (κ' w).1 = w; rw [hκ']; abel)
    (fun q => by
      obtain ⟨ω, k⟩ := q
      change (𝔅.np (s ω + k.1), κ' (s ω + k.1)) = (ω, k)
      have h1 : 𝔅.np (s ω + k.1) = ω := by rw [map_add, hs1, show 𝔅.np k.1 = 0 from k.2, add_zero]
      exact Prod.ext h1 (Subtype.ext (by change (κ' _).1 = k.1; rw [hκ', h1]; abel)))
  let LC : 𝔅.TC →L[ℝ] 𝔅.KC := (S₀.comp 𝔅.TC.subtypeL).codRestrict 𝔅.KC fun t => by
    obtain ⟨_, v, hv, rfl⟩ := t
    exact (h₀ v).1.trans ((congrArg Sp₀ hv).trans (map_zero _))
  refine ⟨⟨a, g, LC, ?_, fun t => rfl, fun v => ?_, fun t => ?_, fun τ => ?_, fun w => rfl, fun w => ?_, fun ω => ?_, fun v hv => (h₀ v).2, fun w => ?_⟩⟩
  · have h1 : π h = 0 := Subtype.ext (by rw [hπ, hh, one_smul, sub_self]; rfl)
    rw [ha, hh, h1, map_zero]
    exact Prod.ext rfl (Prod.ext rfl (Subtype.ext (by change (κ h).1 = 0; rw [hκ, h1, map_zero, map_zero, sub_self])))
  · exact (congrArg P (hπN ⟨𝔅.D v, 𝔅.ρ_D v⟩)).trans (hP v)
  · have h1 : π t.1 = ⟨t.1, hTCN t.2⟩ := hπN ⟨t.1, hTCN t.2⟩
    have h2 : P (π t.1) = 0 := by rw [h1]; exact (hTC ⟨t.1, hTCN t.2⟩).2 t.2
    rw [ha]
    exact Prod.ext (hTCN t.2) (Prod.ext h2 (Subtype.ext (by rw [hκ, h2, map_zero, h1]; exact sub_zero _)))
  · obtain ⟨v, hv⟩ := hDN (σ τ)
    have h1 : a.symm (0, (τ, 0)) = (σ τ).1 := by
      change (0 : ℝ) • h + ((σ τ).1 + (0 : T)) = _
      rw [zero_smul, zero_add, add_zero]
    refine ⟨v, hv.trans h1.symm, (hP' _ v hv).symm.trans (hσ τ), ?_⟩
    rw [← (h₀ v).2, hv]
    exact hσM τ
  · refine Prod.ext w.2 (Subtype.ext ?_)
    change (κ' w.1).1 = w.1
    rw [hκ', show 𝔅.np w.1 = 0 from w.2, map_zero, sub_zero]
  · change 𝔅.nz (s ω + (0 : K)) = 0
    rw [add_zero]
    exact hs2 ω
  · obtain ⟨v, hv, hvY⟩ := 𝔅.onto 0 w.1
    refine ⟨⟨𝔅.D v, v, hv, rfl⟩, Subtype.ext (sub_eq_zero.1 (𝔅.inj _ ?_ ?_))⟩
    · change 𝔅.np (S₀ (𝔅.D v) - w.1) = 0
      rw [map_sub, (h₀ v).1, hv, map_zero, show 𝔅.np w.1 = 0 from w.2, sub_self]
    · change 𝔅.nz (S₀ (𝔅.D v) - w.1) = 0
      rw [map_sub, (h₀ v).2, hvY, sub_self]

end BlockData

end SFT
