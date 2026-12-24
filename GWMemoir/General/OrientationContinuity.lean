import GWMemoir.P1Ori19
import GWMemoir.P1Ori35

/-!
# Continuity of the complex orientation when the complex structures vary

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), Appendix 5.11; 2021 book, §6.4–6.6 (the line bundle `DET(E, F)`, Lemma 6.4.14,
Proposition 6.6.1).

The complex linear parts of the linearized Cauchy–Riemann operators at two nearby maps are complex linear for
different complex structures, and need not be onto.  This file compares their complex orientations in
`DET(E, F)`.

* `eventually_isFredholm`, `eventually_surjective_coprod`: stability near a Fredholm operator;
* `cont_stabRead`: an orientation over a set of Fredholm operators is continued along the kernels of the
  stabilized operators `T_q ⊕ φ_q`;
* **`orientation_conj_path`**: an orientation is natural under conjugation by a path of isomorphisms which
  starts at the identity;
* `exists_restrict_orientation`, **`orientation_iff_of_convex`**: two orientations over a convex set which
  agree at one operator agree;
* `intertwiner`: the path from `1` to an isomorphism which intertwines two nearby complex structures;
* **`eventually_complexValue_iff`**: for `(L, J, I)` near `(L₀, J₀, I₀)`, an orientation has the complex value
  at `L` exactly when it has the complex value at `L₀`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology unitInterval
open Set Function Filter Metric Module Polyfold

noncomputable section

namespace GWMemoir.General

open GWMemoir

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Near a Fredholm operator all operators are Fredholm. -/
theorem eventually_isFredholm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {T : E →L[ℝ] F}
    (hT : T.IsFredholm) : ∀ᶠ S in 𝓝 T, S.IsFredholm := by
  obtain ⟨v, hv⟩ := hT.exists_isQuasiInverse
  have hopen : IsOpen {S : E →L[ℝ] F | ‖v‖ * ‖S - T‖ < 1} :=
    isOpen_lt (continuous_const.mul (continuous_id.sub continuous_const).norm) continuous_const
  filter_upwards [hopen.mem_nhds (by simp)] with S hS
  have h := isFredholm_add_of_norm_lt hv (s := S - T) hS
  rwa [add_sub_cancel] at h

/-- Near an operator which is onto after the stabilization by `φ`, all operators are. -/
theorem eventually_surjective_coprod {T : E →L[ℝ] F} (hT : T.IsFredholm) {k : ℕ}
    {φ : (Fin k → ℝ) →L[ℝ] F} (hφ : Surjective (T.coprod φ)) :
    ∀ᶠ S in 𝓝 T, Surjective ((S : E →L[ℝ] F).coprod φ) := by
  have := (isFredholm_coprod_of_surjective hT hφ).finite_ker
  obtain ⟨P, -, hP⟩ := p1ol_exists_P hφ
  have hc : Continuous fun S : E →L[ℝ] F => S.coprod φ :=
    (ContinuousLinearMap.coprodEquivL (S := ℝ)).continuous.comp
      (continuous_id.prodMk continuous_const)
  filter_upwards [hc.continuousAt.preimage_mem_nhds ((p1ol_isOpen_inv (P := P)).mem_nhds hP)] with S hS
  exact p1ol_surj hS

/-! ## 1. Orientations read in the stabilized kernels -/

section Stab

variable {C : Set (E →L[ℝ] F)} {hC : ∀ T ∈ C, T.IsFredholm}

/-- The ray of `det T` read in `λ(L)`, `L = ker (T ⊕ φ)`, with the sign of `isLineOrientation_stabRay`. -/
def stabRead {T : E →L[ℝ] F} {k : ℕ} {φ : (Fin k → ℝ) →L[ℝ] F} (hT : T.IsFredholm)
    (hφ : Surjective (T.coprod φ)) {W : Type*} [AddCommGroup W] [Module ℝ W] {L : Submodule ℝ W}
    [FiniteDimensional ℝ L]
    (ι : LinearMap.ker ((T.coprod φ : E × (Fin k → ℝ) →L[ℝ] F) : E × (Fin k → ℝ) →ₗ[ℝ] F) ≃ₗ[ℝ] L) :
    Module.Ray ℝ (fredholmDet T) ≃ Module.Ray ℝ (maxPow L) :=
  (MulAction.toPerm (stabSign T)).trans (stabRayEquiv hT hφ ι)

theorem stabRead_apply {T : E →L[ℝ] F} {k : ℕ} {φ : (Fin k → ℝ) →L[ℝ] F} (hT : T.IsFredholm)
    (hφ : Surjective (T.coprod φ)) {W : Type*} [AddCommGroup W] [Module ℝ W] {L : Submodule ℝ W}
    [FiniteDimensional ℝ L]
    (ι : LinearMap.ker ((T.coprod φ : E × (Fin k → ℝ) →L[ℝ] F) : E × (Fin k → ℝ) →ₗ[ℝ] F) ≃ₗ[ℝ] L)
    (r : Module.Ray ℝ (fredholmDet T)) :
    stabRead hT hφ ι r = stabSign T • stabRayEquiv hT hφ ι r :=
  stabRayEquiv_units_smul hT hφ ι _ r

/-- **An orientation over `C` is continued along the stabilized kernels** of a path in `C`. -/
theorem cont_stabRead {Q : Type*} [TopologicalSpace Q] [SimplyConnectedSpace Q]
    [LocallyPathConnectedSpace Q] (o : LineOrientation (DetOn C hC)) (T : Q → E →L[ℝ] F)
    (hTc : Continuous T) (hTC : ∀ q, T q ∈ C) {k : ℕ} (φ : Q → (Fin k → ℝ) →L[ℝ] F)
    (hφc : Continuous φ) (hφ : ∀ q, Surjective ((T q).coprod (φ q)))
    (Λ : SubspaceFamily Q (E × (Fin k → ℝ)))
    (hΛ : ∀ q, Λ.L q = LinearMap.ker (((T q).coprod (φ q) : E × (Fin k → ℝ) →L[ℝ] F) :
      E × (Fin k → ℝ) →ₗ[ℝ] F)) (q₀ q₁ : Q) :
    Λ.cont q₀ q₁ (stabRead (hC _ (hTC q₀)) (hφ q₀) (LinearEquiv.ofEq _ _ (hΛ q₀).symm)
        (o ⟨T q₀, hTC q₀⟩)) =
      stabRead (hC _ (hTC q₁)) (hφ q₁) (LinearEquiv.ofEq _ _ (hΛ q₁).symm) (o ⟨T q₁, hTC q₁⟩) := by
  have h := isLineOrientation_stabRay o T hTc hTC φ hφc hφ Λ hΛ
  have h2 := Λ.cont_eq ⟨_, h⟩ q₀ q₁
  exact (congrArg (Λ.cont q₀ q₁) (stabRead_apply _ _ _ _)).trans
    (h2.trans (stabRead_apply _ _ _ _).symm)

end Stab

/-! ## 2. Conjugation by isomorphisms near the identity -/

section Conj

variable {C : Set (E →L[ℝ] F)} {hC : ∀ T ∈ C, T.IsFredholm}

private theorem conjDet_ray_of_id (o : LineOrientation (DetOn C hC)) {T S : E →L[ℝ] F} (hST : S = T)
    (hT : T ∈ C) (hS : S ∈ C) {A : E ≃L[ℝ] E} {Γ : F ≃L[ℝ] F} (h : ∀ v, S (A v) = Γ (T v))
    (hA : ∀ v, A v = v) (hΓ : ∀ v, Γ v = v) :
    Module.Ray.map (conjDet A Γ h) (o ⟨T, hT⟩) = o ⟨S, hS⟩ := by
  subst hST
  obtain rfl : A = ContinuousLinearEquiv.refl ℝ E := ContinuousLinearEquiv.ext (funext hA)
  obtain rfl : Γ = ContinuousLinearEquiv.refl ℝ F := ContinuousLinearEquiv.ext (funext hΓ)
  exact ray_map_eq_self _ (fun x => (DFunLike.congr_fun (conjDet_refl h) x).trans
    (DFunLike.congr_fun (linDetEquivOfEq_self _ _) x)) _

/-- **An orientation is natural under conjugation by a path of isomorphisms starting at the identity**,
as long as the conjugate operators stay in `C`. -/
theorem orientation_conj_path (o : LineOrientation (DetOn C hC)) {T : E →L[ℝ] F}
    (S : I → E →L[ℝ] F) (hSc : Continuous S) (hSC : ∀ t, S t ∈ C) (A : I → E ≃L[ℝ] E)
    (Γ : I → F ≃L[ℝ] F) (hAc : Continuous fun t => (A t : E →L[ℝ] E))
    (hΓc : Continuous fun t => (Γ t : F →L[ℝ] F)) (h : ∀ t v, S t (A t v) = Γ t (T v))
    (hTC : T ∈ C) (hA0 : ∀ v, A 0 v = v) (hΓ0 : ∀ v, Γ 0 v = v) :
    o ⟨S 1, hSC 1⟩ = Module.Ray.map (conjDet (A 1) (Γ 1) (h 1)) (o ⟨T, hTC⟩) := by
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨k, φ, hφ⟩ := exists_surjective_coprod (hC T hTC)
  let φ' : I → (Fin k → ℝ) →L[ℝ] F := fun t => (Γ t : F →L[ℝ] F) ∘L φ
  have hφ'c : Continuous φ' := hΓc.clm_comp continuous_const
  have hφ' : ∀ t, Surjective ((S t).coprod (φ' t)) := fun t =>
    surjective_coprod_conj (A t) (Γ t) (h t) (fun _ => rfl) hφ
  have hcp : Continuous fun t => (S t).coprod (φ' t) :=
    (ContinuousLinearMap.coprodEquivL (S := ℝ)).continuous.comp (hSc.prodMk hφ'c)
  obtain ⟨Λ, hΛ⟩ := exists_subspaceFamily_ker (fun t => (S t).coprod (φ' t)) hcp
    (fun t => isFredholm_coprod_of_surjective (hC _ (hSC t)) (hφ' t)) hφ'
  obtain ⟨Λ₀, hΛ₀⟩ := exists_subspaceFamily_ker (fun _ : I => T.coprod φ) continuous_const
    (fun t => isFredholm_coprod_of_surjective (hC _ hTC) hφ) (fun _ => hφ)
  let J : I → E × (Fin k → ℝ) →L[ℝ] E × (Fin k → ℝ) := fun t =>
    ((A t).prodCongr (ContinuousLinearEquiv.refl ℝ (Fin k → ℝ)) :
      (E × (Fin k → ℝ)) ≃L[ℝ] (E × (Fin k → ℝ)))
  have hJ : Continuous fun p : I × (E × (Fin k → ℝ)) => J p.1 p.2 := by
    change Continuous fun p : I × (E × (Fin k → ℝ)) => ((A p.1 : E →L[ℝ] E) p.2.1, p.2.2)
    exact ((hAc.comp continuous_fst).clm_apply (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)
  let e : ∀ t, Λ₀.L t ≃ₗ[ℝ] Λ.L t := fun t =>
    (LinearEquiv.ofEq _ _ (hΛ₀ t)).trans ((conjKerEquiv ((A t).prodCongr
      (ContinuousLinearEquiv.refl ℝ (Fin k → ℝ))) (Γ t) (coprod_conj (A t) (Γ t) (h t)
        (fun _ => rfl))).trans (LinearEquiv.ofEq _ _ (hΛ t).symm))
  have h1 := cont_stabRead o (fun _ : I => T) continuous_const (fun _ => hTC) (fun _ => φ)
    continuous_const (fun _ => hφ) Λ₀ hΛ₀
  -- the constant ray, carried by `A_t × 1`
  let O₀ : LineOrientation Λ₀.det := ⟨_, isLineOrientation_stabRay o (fun _ : I => T)
    continuous_const (fun _ => hTC) (fun _ => φ) continuous_const (fun _ => hφ) Λ₀ hΛ₀⟩
  have h2 := Λ.cont_eq ⟨_, Λ₀.isLineOrientation_map J hJ Λ e (fun t v => rfl) O₀⟩ 0 1
  have h3 := cont_stabRead o S hSc hSC φ' hφ'c hφ' Λ hΛ 0 1
  have key : ∀ t, Module.Ray.map (maxPowEquiv (e t)) (O₀ t) =
      stabRead (hC _ (hSC t)) (hφ' t) (LinearEquiv.ofEq _ _ (hΛ t).symm)
        (Module.Ray.map (conjDet (A t) (Γ t) (h t)) (o ⟨T, hTC⟩)) := fun t => by
    have k1 := stabRayEquiv_conjDet (A t) (Γ t) (h t) (φ := φ) (φ' := φ' t) (fun _ => rfl)
      (hC _ hTC) (hC _ (hSC t)) hφ (hφ' t) (LinearEquiv.ofEq _ _ (hΛ₀ t).symm)
      (LinearEquiv.ofEq _ _ (hΛ t).symm) (e t) (fun v => rfl) (o ⟨T, hTC⟩)
    rw [stabRead_apply, k1, stabSign_conj (A t) (Γ t) (h t)]
    exact rayMap_units_smul _ _ _
  have h4 : Module.Ray.map (conjDet (A 0) (Γ 0) (h 0)) (o ⟨T, hTC⟩) = o ⟨S 0, hSC 0⟩ := by
    have hS0 : S 0 = T := ContinuousLinearMap.ext fun v => by
      have := h 0 v
      rwa [hA0, hΓ0] at this
    exact conjDet_ray_of_id o hS0 hTC (hSC 0) (h 0) hA0 hΓ0
  have h5 : stabRead (hC _ (hSC 1)) (hφ' 1) (LinearEquiv.ofEq _ _ (hΛ 1).symm) (o ⟨S 1, hSC 1⟩) =
      stabRead (hC _ (hSC 1)) (hφ' 1) (LinearEquiv.ofEq _ _ (hΛ 1).symm)
        (Module.Ray.map (conjDet (A 1) (Γ 1) (h 1)) (o ⟨T, hTC⟩)) := by
    refine h3.symm.trans (Eq.trans ?_ (h2.trans (key 1)))
    refine congrArg (Λ.cont 0 1) (Eq.trans ?_ (key 0).symm)
    exact congrArg _ h4.symm
  exact (stabRead _ _ _).injective h5

end Conj

/-! ## 3. The complex orientation near a complex linear operator -/

section Near

/-- The restriction of an orientation to a smaller set of operators. -/
theorem exists_restrict_orientation {C C' : Set (E →L[ℝ] F)} {hC : ∀ T ∈ C, T.IsFredholm}
    (o : LineOrientation (DetOn C hC)) (h : C' ⊆ C) :
    ∃ o' : LineOrientation (DetOn C' fun T hT => hC T (h hT)),
      ∀ (T) (hT : T ∈ C'), o' ⟨T, hT⟩ = o ⟨T, h hT⟩ := by
  have hmem : ∀ S' ∈ C', (((ContinuousLinearEquiv.refl ℝ F).symm : F →L[ℝ] F) ∘L S' ∘L
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)) ∈ C := fun S' hS' => h hS'
  refine ⟨o.conj (ContinuousLinearEquiv.refl ℝ E) (ContinuousLinearEquiv.refl ℝ F) hmem,
    fun T hT => ?_⟩
  have e1 := LineOrientation.conj_apply (hC := hC) (hC' := fun T hT => hC T (h hT))
    (ContinuousLinearEquiv.refl ℝ E) (ContinuousLinearEquiv.refl ℝ F) hmem o (h hT) hT
    (fun _ => rfl)
  have e2 := conjDet_ray_of_id o rfl (h hT) (h hT) (A := ContinuousLinearEquiv.refl ℝ E)
    (Γ := ContinuousLinearEquiv.refl ℝ F) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  exact e1.trans e2

/-- **Two orientations over a convex set of operators which agree at one operator agree.** -/
theorem orientation_iff_of_convex {C₁ C₂ C : Set (E →L[ℝ] F)} {h₁ : ∀ T ∈ C₁, T.IsFredholm}
    {h₂ : ∀ T ∈ C₂, T.IsFredholm} (o₁ : LineOrientation (DetOn C₁ h₁))
    (o₂ : LineOrientation (DetOn C₂ h₂)) (hC : Convex ℝ C) (i₁ : C ⊆ C₁) (i₂ : C ⊆ C₂)
    {S T : E →L[ℝ] F} (hS : S ∈ C) (hT : T ∈ C) :
    o₁ ⟨S, i₁ hS⟩ = o₂ ⟨S, i₂ hS⟩ ↔ o₁ ⟨T, i₁ hT⟩ = o₂ ⟨T, i₂ hT⟩ := by
  obtain ⟨o₁', e₁⟩ := exists_restrict_orientation o₁ i₁
  obtain ⟨o₂', e₂⟩ := exists_restrict_orientation o₂ i₂
  have : PreconnectedSpace C := Subtype.preconnectedSpace hC.isPreconnected
  have key : ∀ {S T : E →L[ℝ] F} (hS : S ∈ C) (hT : T ∈ C),
      o₁ ⟨S, i₁ hS⟩ = o₂ ⟨S, i₂ hS⟩ → o₁ ⟨T, i₁ hT⟩ = o₂ ⟨T, i₂ hT⟩ := fun {S T} hS hT h => by
    have := LineOrientation.eq_of_apply_eq (o := o₁') (o' := o₂') ⟨S, hS⟩
      ((e₁ S hS).trans (h.trans (e₂ S hS).symm))
    rw [← e₁ T hT, ← e₂ T hT, this]
  exact ⟨key hS hT, key hT hS⟩

/-- The path `1 - (t/2) (J - J₀) J₀` from `1` to an operator which intertwines `J₀` and `J`. -/
def intertwiner {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (J₀ : V →L[ℝ] V) (t : ℝ)
    (J : V →L[ℝ] V) : V →L[ℝ] V := 1 - (t / 2) • ((J - J₀) * J₀)

theorem continuous_intertwiner {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (J₀ : V →L[ℝ] V) :
    Continuous fun p : ℝ × (V →L[ℝ] V) => intertwiner J₀ p.1 p.2 := by
  unfold intertwiner
  exact continuous_const.sub ((continuous_fst.div_const 2).smul
    ((continuous_snd.sub continuous_const).mul continuous_const))

theorem intertwiner_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (J₀ : V →L[ℝ] V) (t : ℝ) :
    intertwiner J₀ t J₀ = 1 := by simp [intertwiner]

theorem intertwiner_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (J₀ J : V →L[ℝ] V) :
    intertwiner J₀ 0 J = 1 := by simp [intertwiner]

theorem intertwiner_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J₀ J : V →L[ℝ] V}
    (h₀ : ∀ v, J₀ (J₀ v) = -v) (h : ∀ v, J (J v) = -v) (v : V) :
    intertwiner J₀ 1 J (J₀ v) = J (intertwiner J₀ 1 J v) := by
  simp only [intertwiner, sub_apply, one_apply_eq_self, smul_apply, mul_apply_eq_comp, map_sub,
    map_smul, h₀, h, map_neg]
  module

/-- The set where `intertwiner` is invertible is a neighbourhood of `J₀`, uniformly in `t`. -/
theorem eventually_intertwiner_isUnit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (J₀ : V →L[ℝ] V) (t : ℝ) :
    ∀ᶠ p : ℝ × (V →L[ℝ] V) in 𝓝 (t, J₀), IsUnit (intertwiner J₀ p.1 p.2) :=
  (continuous_intertwiner J₀).continuousAt.eventually_mem (Units.isOpen.mem_nhds (by
    rw [intertwiner_self]; exact isUnit_one))

/-- The isomorphism given by an invertible `intertwiner`. -/
private theorem exists_equiv_of_isUnit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : V →L[ℝ] V} (h : IsUnit A) : ∃ e : V ≃L[ℝ] V, (e : V →L[ℝ] V) = A ∧
      (e.symm : V →L[ℝ] V) = Ring.inverse A := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ V u, rfl, by rw [Ring.inverse_unit]; rfl⟩

set_option maxHeartbeats 1000000 in -- the conjugate operators are unfolded several times
/-- **The complex orientation is continuous when the complex structures vary.**  Let `o` be an orientation
of the determinants over an open set `C` of Fredholm operators and let `L₀ ∈ C` be complex linear for `J₀`,
`I₀`.  For `(L, J, I)` near `(L₀, J₀, I₀)` with `L` complex linear for `J`, `I`, the orientation `o` is the
complex one at `L` exactly when it is the complex one at `L₀`. -/
theorem eventually_complexValue_iff {C : Set (E →L[ℝ] F)} {hC : ∀ T ∈ C, T.IsFredholm}
    (o : LineOrientation (DetOn C hC)) {L₀ : E →L[ℝ] F} (hL₀ : L₀ ∈ C) (hCo : C ∈ 𝓝 L₀)
    {J₀ : E →L[ℝ] E} {I₀ : F →L[ℝ] F} (hJ₀ : ∀ v, J₀ (J₀ v) = -v) (hI₀ : ∀ v, I₀ (I₀ v) = -v)
    (h₀ : ∀ v, L₀ (J₀ v) = I₀ (L₀ v)) :
    ∀ᶠ q : (E →L[ℝ] F) × (E →L[ℝ] E) × (F →L[ℝ] F) in 𝓝 (L₀, J₀, I₀),
      ∀ (hL : q.1 ∈ C) (hJ : ∀ v, q.2.1 (q.2.1 v) = -v) (hI : ∀ v, q.2.2 (q.2.2 v) = -v)
        (h : ∀ v, q.1 (q.2.1 v) = q.2.2 (q.1 v)),
        (o ⟨L₀, hL₀⟩ = p1ohDet hJ₀ hI₀ (hC _ hL₀) h₀ ↔ o ⟨q.1, hL⟩ = p1ohDet hJ hI (hC _ hL) h) := by
  obtain ⟨ε, hε, hεC⟩ := Metric.mem_nhds_iff.1 hCo
  -- the conjugate operators `S_t = Γ_t (Γ₁⁻¹ L A₁) A_t⁻¹`
  let S : ℝ → (E →L[ℝ] F) × (E →L[ℝ] E) × (F →L[ℝ] F) → E →L[ℝ] F := fun t q =>
    intertwiner I₀ t q.2.2 ∘L (Ring.inverse (intertwiner I₀ 1 q.2.2) ∘L q.1 ∘L intertwiner J₀ 1 q.2.1) ∘L
      Ring.inverse (intertwiner J₀ t q.2.1)
  have cE : ∀ t : ℝ, Continuous fun p : ℝ × ((E →L[ℝ] F) × (E →L[ℝ] E) × (F →L[ℝ] F)) =>
      intertwiner J₀ p.1 p.2.2.1 := fun _ => (continuous_intertwiner J₀).comp
    (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have cF : ∀ t : ℝ, Continuous fun p : ℝ × ((E →L[ℝ] F) × (E →L[ℝ] E) × (F →L[ℝ] F)) =>
      intertwiner I₀ p.1 p.2.2.2 := fun _ => (continuous_intertwiner I₀).comp
    (continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have cS : ∀ (t : ℝ) (q : (E →L[ℝ] F) × (E →L[ℝ] E) × (F →L[ℝ] F)), IsUnit (intertwiner J₀ t q.2.1) →
      IsUnit (intertwiner I₀ 1 q.2.2) →
      ContinuousAt (fun p : ℝ × ((E →L[ℝ] F) × (E →L[ℝ] E) × (F →L[ℝ] F)) => S p.1 p.2) (t, q) := by
    rintro t q ⟨u, hu⟩ ⟨w, hw⟩
    have i1 : ContinuousAt (fun p : ℝ × ((E →L[ℝ] F) × (E →L[ℝ] E) × (F →L[ℝ] F)) =>
        Ring.inverse (intertwiner J₀ p.1 p.2.2.1)) (t, q) :=
      ContinuousAt.comp (g := Ring.inverse) (by
        change ContinuousAt Ring.inverse (intertwiner J₀ t q.2.1)
        rw [← hu]; exact NormedRing.inverse_continuousAt u) (cE 0).continuousAt
    have i2 : ContinuousAt (fun p : ℝ × ((E →L[ℝ] F) × (E →L[ℝ] E) × (F →L[ℝ] F)) =>
        Ring.inverse (intertwiner I₀ 1 p.2.2.2)) (t, q) :=
      ContinuousAt.comp (g := Ring.inverse) (by
        change ContinuousAt Ring.inverse (intertwiner I₀ 1 q.2.2)
        rw [← hw]; exact NormedRing.inverse_continuousAt w)
        ((continuous_intertwiner I₀).comp (continuous_const.prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))).continuousAt
    have i3 : Continuous (fun p : ℝ × ((E →L[ℝ] F) × (E →L[ℝ] E) × (F →L[ℝ] F)) =>
        p.2.1 ∘L intertwiner J₀ 1 p.2.2.1) := (continuous_fst.comp continuous_snd).clm_comp
      ((continuous_intertwiner J₀).comp (continuous_const.prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd))))
    exact (cF 0).continuousAt.clm_comp ((i2.clm_comp i3.continuousAt).clm_comp i1)
  have hS₀ : ∀ t, S t (L₀, J₀, I₀) = L₀ := fun t => by
    change intertwiner I₀ t I₀ ∘L (Ring.inverse (intertwiner I₀ 1 I₀) ∘L L₀ ∘L intertwiner J₀ 1 J₀) ∘L
      Ring.inverse (intertwiner J₀ t J₀) = L₀
    rw [intertwiner_self, intertwiner_self, intertwiner_self, intertwiner_self, Ring.inverse_one, Ring.inverse_one]
    rfl
  -- all operators stay near `L₀`, uniformly in `t`
  have e1 : ∀ᶠ q in 𝓝 ((L₀, J₀, I₀) : (E →L[ℝ] F) × (E →L[ℝ] E) × (F →L[ℝ] F)),
      ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (intertwiner J₀ t q.2.1) ∧ IsUnit (intertwiner I₀ t q.2.2) ∧
        S t q ∈ ball L₀ ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have a1 := (cE 0).continuousAt (x := (t, (L₀, J₀, I₀))) |>.eventually_mem
      (Units.isOpen.mem_nhds (show intertwiner J₀ t J₀ ∈ {x | IsUnit x} by
        rw [intertwiner_self]; exact isUnit_one))
    have a2 := (cF 0).continuousAt (x := (t, (L₀, J₀, I₀))) |>.eventually_mem
      (Units.isOpen.mem_nhds (show intertwiner I₀ t I₀ ∈ {x | IsUnit x} by
        rw [intertwiner_self]; exact isUnit_one))
    have a3 := (cS t (L₀, J₀, I₀) (by rw [intertwiner_self]; exact isUnit_one)
      (by rw [intertwiner_self]; exact isUnit_one)).eventually_mem
        (isOpen_ball.mem_nhds (show S t (L₀, J₀, I₀) ∈ ball L₀ ε by
          rw [hS₀]; exact mem_ball_self hε))
    have a4 := a1.and (a2.and a3)
    exact (continuous_swap.tendsto (((L₀, J₀, I₀), t) :
      ((E →L[ℝ] F) × (E →L[ℝ] E) × (F →L[ℝ] F)) × ℝ)).eventually a4
  filter_upwards [e1] with q hq hL hJ hI h
  choose A hA hA' using fun t : I => exists_equiv_of_isUnit (hq t t.2).1
  choose Γ hΓ hΓ' using fun t : I => exists_equiv_of_isUnit (hq t t.2).2.1
  let T : E →L[ℝ] F := S 0 q
  have hT : T = ((Γ 1).symm : F →L[ℝ] F) ∘L q.1 ∘L (A 1 : E →L[ℝ] E) := by
    change intertwiner I₀ 0 q.2.2 ∘L (Ring.inverse (intertwiner I₀ 1 q.2.2) ∘L q.1 ∘L intertwiner J₀ 1 q.2.1) ∘L
      Ring.inverse (intertwiner J₀ 0 q.2.1) = _
    rw [intertwiner_zero, intertwiner_zero, Ring.inverse_one, hΓ' 1, hA 1]
    rfl
  have hTv : ∀ v, T v = (Γ 1).symm (q.1 (A 1 v)) := fun v => DFunLike.congr_fun hT v
  have hS : ∀ t : I, S t q = (Γ t : F →L[ℝ] F) ∘L T ∘L ((A t).symm : E →L[ℝ] E) := fun t => by
    rw [hT, hΓ t, hA' t, hΓ' 1, hA 1]
    rfl
  have hSm : ∀ t : I, S t q ∈ C := fun t => hεC (hq t t.2).2.2
  have hTC : T ∈ C := hSm 0
  have hconj : ∀ (t : I) v, S t q (A t v) = Γ t (T v) := fun t v => by
    rw [hS t]
    change Γ t (T ((A t).symm (A t v))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hS1 : S (1 : I) q = q.1 := ContinuousLinearMap.ext fun v => by
    rw [hS 1]
    change Γ 1 (T ((A 1).symm v)) = _
    rw [hTv, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hAv : ∀ v, A 1 v = intertwiner J₀ 1 q.2.1 v := fun v => DFunLike.congr_fun (hA 1) v
  have hΓv : ∀ v, Γ 1 v = intertwiner I₀ 1 q.2.2 v := fun v => DFunLike.congr_fun (hΓ 1) v
  have hAJ : ∀ v, A 1 (J₀ v) = q.2.1 (A 1 v) := fun v => by
    rw [hAv, hAv, intertwiner_one hJ₀ hJ]
  have hΓI : ∀ v, Γ 1 (I₀ v) = q.2.2 (Γ 1 v) := fun v => by
    rw [hΓv, hΓv, intertwiner_one hI₀ hI]
  have hTJ : ∀ v, T (J₀ v) = I₀ (T v) := fun v => (Γ 1).injective (by
    rw [hΓI, hTv, hTv, ContinuousLinearEquiv.apply_symm_apply, hAJ, h,
      ContinuousLinearEquiv.apply_symm_apply])
  -- from `L₀` to `T` through operators which are complex linear for `J₀`, `I₀`
  let K : Set (E →L[ℝ] F) := {M | M ∈ ball L₀ ε ∧ ∀ v, M (J₀ v) = I₀ (M v)}
  have hK : Convex ℝ K := by
    intro M₁ h₁ M₂ h₂ a b ha hb hab
    refine ⟨convex_ball L₀ ε h₁.1 h₂.1 ha hb hab, fun v => ?_⟩
    simp only [add_apply, smul_apply, h₁.2, h₂.2, map_add, map_smul]
  have hKF : ∀ M ∈ K, M.IsFredholm := fun M hM => hC M (hεC hM.1)
  have s1 := orientation_iff_of_convex o (p1ordLineOri hJ₀ hI₀ K hKF fun M hM => hM.2) hK
    (fun M hM => hεC hM.1) subset_rfl (S := L₀) (T := T) ⟨mem_ball_self hε, h₀⟩
    ⟨(hq (0 : ℝ) ⟨le_rfl, zero_le_one⟩).2.2, hTJ⟩
  -- from `T` to `L`
  have hSc : Continuous fun t : I => S t q := continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (f := fun t : I => ((t : ℝ), q)) (cS t q (hq t t.2).1
      (hq (1 : ℝ) ⟨zero_le_one, le_rfl⟩).2.1)
      (continuous_subtype_val.prodMk continuous_const).continuousAt
  have hAc : Continuous fun t : I => (A t : E →L[ℝ] E) := by
    simp only [hA]
    exact (continuous_intertwiner J₀).comp (continuous_subtype_val.prodMk continuous_const)
  have hΓc : Continuous fun t : I => (Γ t : F →L[ℝ] F) := by
    simp only [hΓ]
    exact (continuous_intertwiner I₀).comp (continuous_subtype_val.prodMk continuous_const)
  have s2 := orientation_conj_path o (T := T) (fun t : I => S t q) hSc hSm A Γ hAc hΓc hconj hTC
    (fun v => (DFunLike.congr_fun (hA 0) v).trans (by
      change intertwiner J₀ 0 q.2.1 v = v
      rw [intertwiner_zero]; rfl))
    (fun v => (DFunLike.congr_fun (hΓ 0) v).trans (by
      change intertwiner I₀ 0 q.2.2 v = v
      rw [intertwiner_zero]; rfl))
  have h1 : ∀ v, q.1 (A 1 v) = Γ 1 (T v) := fun v => by
    rw [hTv, ContinuousLinearEquiv.apply_symm_apply]
  have s2' : o ⟨q.1, hL⟩ = Module.Ray.map (conjDet (A 1) (Γ 1) h1) (o ⟨T, hTC⟩) := by
    have : ∀ (M : E →L[ℝ] F) (hM : M ∈ C) (hh : ∀ v, M (A 1 v) = Γ 1 (T v)), S (1 : I) q = M →
        o ⟨M, hM⟩ = Module.Ray.map (conjDet (A 1) (Γ 1) hh) (o ⟨T, hTC⟩) := by
      rintro _ hM hh rfl
      exact s2
    exact this _ hL h1 hS1
  have s3 := p1oh_ordDet_conj hJ₀ hI₀ hJ hI (hC T hTC) (hC _ hL) hTJ h hAJ hΓI h1
  refine s1.trans ⟨fun e => ?_, fun e => ?_⟩
  · exact s2'.trans ((congrArg _ e).trans s3)
  · exact (Module.Ray.map (conjDet (A 1) (Γ 1) h1)).injective (s2'.symm.trans (e.trans s3.symm))

end Near

end GWMemoir.General
