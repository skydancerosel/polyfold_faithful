import SFT.Hamiltonian.FaceBlockBranches

/-!
# The splitting at a face for parts with kernels

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 2.5.8, 6.2.1 and 15.3.5.

`BlockData.conditions_of_bijective` and `PartGerm.exists_splitting` treat parts of index `0`, whose operators are bijective. A building joined from a rigid curve and a rigid block has a part whose operator is onto with a kernel. Here the parts have any indices `i_b ≥ 0`, and the index at `x` is `1 + Σ i_b`.

* `BlockData.finrank_ker_piMap`: the kernel of a product of operators;
* **`BlockData.conditions_of_surjective`**: let `S`, `S_p` be related, `S_p` onto, `dim ker S = 1 + dim ker S_p`, and let `D v = 0` give `D_p v = 0`. If `ρ ≠ 0` vanishes on the variations, the variations are the hyperplane `ρ = 0`, and a variation which is constant on the pieces and on the cylinders is `0`;
* **`PartGerm.exists_splitting_of_index`**: the splitting at a face for `ind(f, x) = 1 + Σ ind(f, x_b)`. That `Dg(0)v = 0` gives `Dg_b(0)v = 0` is a hypothesis: for `i_b = 0` it follows from the bijectivity of the operators, in general it is a property of the germ.
-/

universe u

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter Module

noncomputable section

namespace SFT

namespace BlockData

/-- The kernel of a product of operators is the product of the kernels. -/
theorem finrank_ker_piMap {B : Type*} [Fintype B] {X W : B → Type*} [∀ b, NormedAddCommGroup (X b)] [∀ b, NormedSpace ℝ (X b)] [∀ b, NormedAddCommGroup (W b)] [∀ b, NormedSpace ℝ (W b)] (L : ∀ b, X b →L[ℝ] W b) [∀ b, FiniteDimensional ℝ (LinearMap.ker (L b : X b →ₗ[ℝ] W b))] :
    finrank ℝ (LinearMap.ker (ContinuousLinearMap.piMap L : (∀ b, X b) →ₗ[ℝ] ∀ b, W b)) = ∑ b, finrank ℝ (LinearMap.ker (L b : X b →ₗ[ℝ] W b)) := by
  let e : LinearMap.ker (ContinuousLinearMap.piMap L : (∀ b, X b) →ₗ[ℝ] ∀ b, W b) ≃ₗ[ℝ] ∀ b, LinearMap.ker (L b : X b →ₗ[ℝ] W b) :=
    { toFun := fun x b => ⟨x.1 b, congrFun (x.2 : ContinuousLinearMap.piMap L x.1 = 0) b⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨fun b => (y b).1, funext fun b => (y b).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.finrank_eq.trans (Module.finrank_pi_fintype ℝ)

/-- **The conditions on the variations from one related pair**, if `S_p` is onto, `dim ker S = 1 + dim ker S_p` is finite, `D v = 0` gives `D_p v = 0`, and `ρ ≠ 0` vanishes on the variations: the variations are the hyperplane `ρ = 0`, and a variation which is constant on the pieces and on the cylinders is `0`. -/
theorem conditions_of_surjective {V T K Tp Kp Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup T] [Module ℝ T] [AddCommGroup K] [Module ℝ K] [AddCommGroup Tp] [Module ℝ Tp] [AddCommGroup Kp] [Module ℝ Kp] [AddCommGroup Z] [Module ℝ Z] (D : V →ₗ[ℝ] T) (Dp : V →ₗ[ℝ] Tp)
    (Y : V →ₗ[ℝ] Z) (np : K →ₗ[ℝ] Kp) (nz : K →ₗ[ℝ] Z) (ρ : T →ₗ[ℝ] ℝ) (S : T →ₗ[ℝ] K) (Sp : Tp →ₗ[ℝ] Kp) (hS : ∀ v, np (S (D v)) = Sp (Dp v) ∧ nz (S (D v)) = Y v) (inj : ∀ w, np w = 0 → nz w = 0 → w = 0)
    (onto : ∀ τ w, ∃ v, Dp v = τ ∧ Y v = nz w) (h0 : ∀ v, D v = 0 → Dp v = 0) (hSp : Surjective Sp) (hD : ∀ v, ρ (D v) = 0) {h : T} (hh : ρ h ≠ 0) [FiniteDimensional ℝ (LinearMap.ker S)] (hk : finrank ℝ (LinearMap.ker S) = 1 + finrank ℝ (LinearMap.ker Sp)) :
    (∀ t, ρ t = 0 ↔ ∃ v, D v = t) ∧ ∀ v, Dp v = 0 → Y v = 0 → D v = 0 := by
  have hs : ∀ w, ∃ v, S (D v) = w := fun w => by
    obtain ⟨τ, hτ⟩ := hSp (np w)
    obtain ⟨v, hv, hvY⟩ := onto τ w
    exact ⟨v, sub_eq_zero.1 (inj _ (by rw [map_sub, (hS v).1, hv, hτ, sub_self]) (by rw [map_sub, (hS v).2, hvY, sub_self]))⟩
  -- the kernel is not in the hyperplane
  obtain ⟨v₀, hv₀⟩ := hs (S h)
  let H : Submodule ℝ T := LinearMap.ker S ⊓ LinearMap.ker ρ
  have hH : finrank ℝ H < finrank ℝ (LinearMap.ker S) := by
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun e => hh ?_)
    have h1 : h - D v₀ ∈ H := by
      rw [e, LinearMap.mem_ker, map_sub, hv₀, sub_self]
    have h2 : ρ (h - D v₀) = 0 := h1.2
    rwa [map_sub, hD, sub_zero] at h2
  have hfH : FiniteDimensional ℝ H := Submodule.finiteDimensional_of_le inf_le_left
  -- the variations with `S (D v) = 0`
  let W : Submodule ℝ V := LinearMap.ker (S ∘ₗ D)
  let D' : W →ₗ[ℝ] H := (D ∘ₗ W.subtype).codRestrict H fun v => ⟨v.2, hD v.1⟩
  let Dp' : W →ₗ[ℝ] LinearMap.ker Sp := (Dp ∘ₗ W.subtype).codRestrict _ fun v => by
    have h1 : S (D v.1) = 0 := v.2
    change Sp (Dp v.1) = 0
    rw [← (hS v.1).1, h1, map_zero]
  have hW : ∀ v, Sp (Dp v) = 0 → Y v = 0 → S (D v) = 0 := fun v h1 h2 => inj _ ((hS v).1.trans h1) ((hS v).2.trans h2)
  have hDp' : Surjective Dp' := fun τ => by
    obtain ⟨v, hv, hvY⟩ := onto τ.1 0
    rw [map_zero] at hvY
    exact ⟨⟨v, hW v (by rw [hv]; exact τ.2) hvY⟩, Subtype.ext hv⟩
  have hker : LinearMap.ker D' ≤ LinearMap.ker Dp' := fun v hv => Subtype.ext (h0 v.1 (congrArg Subtype.val hv))
  let P : LinearMap.range D' →ₗ[ℝ] LinearMap.ker Sp := (LinearMap.ker D').liftQ Dp' hker ∘ₗ D'.quotKerEquivRange.symm.toLinearMap
  have hP : ∀ v, P ⟨D' v, v, rfl⟩ = Dp' v := fun v => by
    have h1 : D'.quotKerEquivRange.symm ⟨D' v, v, rfl⟩ = (LinearMap.ker D').mkQ v := D'.quotKerEquivRange_symm_apply_image v ⟨v, rfl⟩
    change (LinearMap.ker D').liftQ Dp' hker (D'.quotKerEquivRange.symm ⟨D' v, v, rfl⟩) = _
    rw [h1]
    rfl
  have hPs : Surjective P := fun τ => by
    obtain ⟨v, hv⟩ := hDp' τ
    exact ⟨_, (hP v).trans hv⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker P
  rw [LinearMap.range_eq_top.2 hPs, finrank_top] at h1
  have h2 : finrank ℝ (LinearMap.range D') ≤ finrank ℝ H := Submodule.finrank_le _
  have h3 : finrank ℝ (LinearMap.ker P) = 0 := by omega
  have h4 : LinearMap.range D' = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  refine ⟨fun t => ⟨fun ht => ?_, ?_⟩, fun v hv hvY => ?_⟩
  · obtain ⟨v, hv⟩ := hs (S t)
    have h6 : S (t - D v) = 0 := by rw [map_sub, hv, sub_self]
    have h7 : ρ (t - D v) = 0 := by rw [map_sub, hD, ht, sub_self]
    obtain ⟨v', hv'⟩ := LinearMap.range_eq_top.1 h4 ⟨t - D v, h6, h7⟩
    have h5 : D v'.1 = t - D v := congrArg Subtype.val hv'
    exact ⟨v'.1 + v, by rw [map_add, h5, sub_add_cancel]⟩
  · rintro ⟨v, rfl⟩
    exact hD v
  · let v' : W := ⟨v, hW v (by rw [hv, map_zero]) hvY⟩
    have h5 : (⟨D' v', v', rfl⟩ : LinearMap.range D') ∈ LinearMap.ker P := (hP v').trans (Subtype.ext hv)
    rw [Submodule.finrank_eq_zero.1 h3] at h5
    exact congrArg (fun q : LinearMap.range D' => q.1.1) ((Submodule.mem_bot ℝ).1 h5)

/-- **An example with a kernel at the pieces**: one part with `S_p = 0 : ℝ → 0`, one more direction `ρ` in `T = ℝ × ℝ`, and `S = 0`. Here `S_p` is onto and not injective. -/
example : (∀ t : ℝ × ℝ, LinearMap.fst ℝ ℝ ℝ t = 0 ↔ ∃ v, LinearMap.inr ℝ ℝ ℝ v = t) ∧ ∀ v : ℝ, (LinearMap.id : ℝ →ₗ[ℝ] ℝ) v = 0 → (0 : ℝ →ₗ[ℝ] PUnit) v = 0 → LinearMap.inr ℝ ℝ ℝ v = 0 :=
  conditions_of_surjective (LinearMap.inr ℝ ℝ ℝ) LinearMap.id (0 : ℝ →ₗ[ℝ] PUnit) (LinearMap.id : PUnit →ₗ[ℝ] PUnit) 0 (LinearMap.fst ℝ ℝ ℝ) 0 0 (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ => rfl) (fun τ _ => ⟨τ, rfl, rfl⟩)
    (fun _ hv => congrArg Prod.snd hv) (fun _ => ⟨0, rfl⟩) (fun _ => rfl) (h := (1, 0)) one_ne_zero (by
      rw [LinearMap.ker_zero, LinearMap.ker_zero, finrank_top, finrank_top, Module.finrank_prod, Module.finrank_self])

end BlockData

end SFT

namespace Polyfold

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15 EpGroupoid SFT.Orientation

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1}

namespace PartGerm

variable {B : Type} [Fintype B] {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm A f x xb G) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet)

/-- **The splitting at a face for parts with kernels.** Let `d(x) = 1`, `ind(f, x_b) = i_b ≥ 0`, `ind(f, x) = 1 + Σ i_b`, let `Λ` be carried by the `Λ_b`, the variations of the parts be independent, the parts in general position, and let a variation which does not move `x` to first order not move the parts. Then for a linear form
`ρ` on `T_xX`, zero on the reduced tangent space and positive only on vectors which are not inward, the variations are the hyperplane `ρ = 0`; `L_C` is an isomorphism; and the coordinates exist for every `h` with `ρ h = 1`. -/
theorem exists_splitting_of_index (hP : A.X.PObj.IsTame) (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (hd : A.X.PObj.degIndex (A.X.PObj.levelVal 1 x) = 1) {Λ : A.W → ℚ≥0} {Λb : B → A.W → ℚ≥0} (hsupp : 𝔤.Supports Λ Λb) (honto : 𝔤.Onto)
    (d : LocalLinData A Λ x) (hΛb : ∀ b, Nonempty (LocalLinData A (Λb b) (xb b))) (hK : Nonempty (KernelBranching A f Λ (A.X.PObj.levelVal 1 x))) (hKb : ∀ b, Nonempty (KernelBranching A f (Λb b) (A.X.PObj.levelVal 1 (xb b)))) (hgp : ∀ b, IsReducedOntoAtPt f (Λb b) (xb b))
    (hne : (linearization f Λ x).support.Nonempty) {i : B → ℕ} (hi : A.B.IsIndexAt f (A.X.PObj.levelVal 1 x) ((1 + ∑ b, i b : ℕ) : ℤ)) (hib : ∀ b, A.B.IsIndexAt f (A.X.PObj.levelVal 1 (xb b)) (i b : ℤ))
    (h0 : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0) :
    ∃ (ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t), (∃ h, ρ h = 1) ∧
      (∀ (α : A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hx).T), t.1 = chartVec 𝔤.c.isChart α.1 → (ρ t = 0 ↔ A.X.PObj.IsReducedVec (A.X.PObj.levelVal 1 x) α.1) ∧ (0 < ρ t → ¬ A.X.PObj.IsInwardVec (A.X.PObj.levelVal 1 x) α.1)) ∧
      (𝔤.blockData hx hxb honto ρ hρ h0).constVec = ⊥ ∧ ∀ h, ρ h = 1 → Nonempty (SFT.FaceBlock (𝔤.blockData hx hxb honto ρ hρ h0) h) := by
  obtain ⟨ρ, ⟨h, hh⟩, hρ1⟩ := exists_outward hP hx hd (𝔤.point hx)
  have hD : ∀ v, ρ (𝔤.dg hx v) = 0 := fun v => by
    obtain ⟨α, hα⟩ := exists_fiberCoord_scDeriv 𝔤.isOpen 𝔤.zero_mem 𝔤.mem 𝔤.smooth_g 𝔤.maps_g 𝔤.g_zero v
    obtain ⟨n, W, T, hT⟩ := 𝔤.c.φ.model.isPartialQuadrant
    refine (hρ1 α (𝔤.dg hx v) hα.symm).1.2 ((isReducedVec_iff (⟨𝔤.c.φ, 𝔤.c.isChart, 𝔤.mem, n, W, T, hT⟩ : A.X.PObj.PresentedChart (A.X.PObj.levelVal 1 x)) (congrArg _ α.2)).2 ?_)
    change fiberCoord 𝔤.c.isChart 𝔤.mem α ∈ _
    rw [hα]
    exact 𝔤.reduced v n W T hT
  obtain ⟨L, hL⟩ := hne
  obtain ⟨Lb, hLb, h1⟩ := 𝔤.exists_operators hF hsupp d hΛb hL
  obtain ⟨S, hSm, hS, hSs, hSk⟩ := exists_reads_ker (n := 1 + ∑ b, i b) hF hsec hK hx (𝔤.isReducedOntoAtPt hF hsupp honto hΛb hgp) hi (𝔤.point hx) hL
  choose Sb hSbm hSb hSbs hSbk using fun b => exists_reads_ker (n := i b) hF hsec (hKb b) (hxb b) (hgp b) (hib b) (𝔤.pointb hxb b) (hLb b)
  have hSf : ∀ b, FiniteDimensional ℝ (LinearMap.ker (Sb b : ↥(𝔤.pointb hxb b).T →ₗ[ℝ] ↥(𝔤.pointb hxb b).K)) := fun b => ((𝔤.pointb hxb b).isFredholm_of_mem_linSet hF.2 (Sb b) (hSbm b)).finite_ker
  have hrel : 𝔤.toVarGerm.Related L Lb := fun v α hα b β hβ => by
    obtain ⟨α', hα', h2, -⟩ := h1 v
    obtain ⟨β', hβ', h3⟩ := h2 b
    obtain rfl : α = α' := fiberCoord_injective 𝔤.mem (hα.trans hα'.symm)
    obtain rfl : β = β' := fiberCoord_injective (𝔤.memb b) (hβ.trans hβ'.symm)
    exact h3
  have hY := 𝔤.value_of_mem_support hF hsupp d hΛb hL
  have hSpb : Surjective (ContinuousLinearMap.piMap Sb) := Surjective.piMap hSbs
  have hSpk : finrank ℝ (LinearMap.ker (ContinuousLinearMap.piMap Sb : (∀ b, ↥(𝔤.pointb hxb b).T) →ₗ[ℝ] ∀ b, ↥(𝔤.pointb hxb b).K)) = ∑ b, i b := by
    have := hSf
    exact (SFT.BlockData.finrank_ker_piMap Sb).trans (Finset.sum_congr rfl fun b _ => hSbk b)
  have : FiniteDimensional ℝ (LinearMap.ker (S : ↥(𝔤.point hx).T →ₗ[ℝ] ↥(𝔤.point hx).K)) := ((𝔤.point hx).isFredholm_of_mem_linSet hF.2 S hSm).finite_ker
  obtain ⟨hρ, h2⟩ := SFT.BlockData.conditions_of_surjective (𝔤.dg hx : 𝔤.V 0 →ₗ[ℝ] ↥(𝔤.point hx).T) ((ContinuousLinearMap.pi fun b => 𝔤.dgb hxb b : 𝔤.V 0 →L[ℝ] ∀ b, ↥(𝔤.pointb hxb b).T) : 𝔤.V 0 →ₗ[ℝ] ∀ b, ↥(𝔤.pointb hxb b).T)
    (LinearMap.pi fun y => (𝔤.dY f y : 𝔤.V 0 →ₗ[ℝ] (G y) 0)) ((ContinuousLinearMap.pi fun b => 𝔤.res hx hxb b : ↥(𝔤.point hx).K →L[ℝ] ∀ b, ↥(𝔤.pointb hxb b).K) : ↥(𝔤.point hx).K →ₗ[ℝ] ∀ b, ↥(𝔤.pointb hxb b).K)
    ((ContinuousLinearMap.pi fun y => 𝔤.val hx y : ↥(𝔤.point hx).K →L[ℝ] ∀ y, (G y) 0) : ↥(𝔤.point hx).K →ₗ[ℝ] ∀ y, (G y) 0) (ρ : ↥(𝔤.point hx).T →ₗ[ℝ] ℝ) (S : ↥(𝔤.point hx).T →ₗ[ℝ] ↥(𝔤.point hx).K)
    (ContinuousLinearMap.piMap Sb : (∀ b, ↥(𝔤.pointb hxb b).T) →ₗ[ℝ] ∀ b, ↥(𝔤.pointb hxb b).K) (𝔤.related_chart hx hxb hrel hY hS hSb) (𝔤.res_val_injective hx hxb) (honto.exists_variation hx hxb) (fun v hv => funext fun b => h0 v hv b) hSpb hD (h := h) (by change ρ h ≠ 0; rw [hh]; exact one_ne_zero) (hSk.trans (congrArg (1 + ·) hSpk.symm))
  refine ⟨ρ, hρ, ⟨h, hh⟩, hρ1, (Submodule.eq_bot_iff _).2 ?_, fun h' hh' => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact h2 v hv.1 hv.2
  · exact (𝔤.blockData hx hxb honto ρ hρ h0).nonempty_faceBlock (𝔤.related_blockData hx hxb honto ρ hρ h0 hrel hY hS hSb) hSpb inferInstance hh'

end PartGerm

end SBLocalization

end Polyfold
