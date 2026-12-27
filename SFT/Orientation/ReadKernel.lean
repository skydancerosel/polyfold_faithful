import SFT.Orientation.Stab
import SFT.Orientation.TotGlueComm
import Polyfold.Chapter6.ProductSectionOrientation
import Polyfold.Chapter6.PushTransfer
import Polyfold.Chapter6.EndTangentOrientation

/-!
# The reading of an orientation by a stabilization and by the stabilized kernel

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Lemma 6.4.14, formula (94) and §6.6.

Let `(c, π)`, `c : ℝᵏ → F`, `π : E → K`, stabilize the Fredholm operator `T`. There are two ways to compare the orientations of `T` with those of other operators stabilized by the same data. `Stab.read` compares `T ⊕ 0` with the isomorphism `T^♯ = (T + c, π)`. The transport of Chapter 6 uses the
isomorphism `det T ≅ λ(ker (T ⊕ c))`, with the sign `(-1)^{dim coker T}`, and here `π` identifies `ker (T ⊕ c)` with `K`.

* `stabRayEquiv_pair`: the isomorphism `det T ≅ λ(ker (T ⊕ c))` on corresponding vectors of two operators.
* `Stab.kerE`, `Stab.kRead`: the isomorphism `ker (T ⊕ c) ≅ K`, and the reading of an orientation of `T` as a ray of `λ(K)`.
* **`Stab.read_eq_iff_kRead_eq`**: for two operators `T : E → F`, `T' : E' → F'`, which are stabilized by data with the same `ℝᵏ` and `K`, the readings `Stab.read` of `r` and `r'` are equal if and only if the readings `Stab.kRead` are equal. No sign appears.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F']

/-! ## 1. Corresponding vectors of two operators -/

section Pair

variable {k : ℕ} {T : E →L[ℝ] F} {T' : E' →L[ℝ] F'} {φ : (Fin k → ℝ) →L[ℝ] F} {φ' : (Fin k → ℝ) →L[ℝ] F'}
  {W : Type*} [AddCommGroup W] [Module ℝ W] {L : Submodule ℝ W} [FiniteDimensional ℝ L]

/-- The factor `ψ((c')^*) = t 1^*` of formula (94). -/
def psiFac {m : ℕ} (c' : Fin m → Fin k → ℝ) (hC : m = finrank ℝ (Fin k → ℝ)) : ℝ := dualVec (dualVec (stdWedge k)) (dualVec (Polyfold.wedge c' hC))

omit [CompleteSpace E] [CompleteSpace F] in
theorem stabPsi_eq (hφ : Function.Surjective (T.coprod φ)) {m : ℕ} (c' : Fin m → Fin k → ℝ) (hC : m = finrank ℝ (Fin k → ℝ)) : stabPsi hφ (dualVec (Polyfold.wedge c' hC)) = psiFac c' hC • stabOne hφ := rfl

/-- `det T ≅ λ(ker (T ⊕ φ))` on a vector: `t · ι(a, b)`, with a factor `t` that depends only on the vectors of `ℝᵏ`. -/
theorem exists_stabIota_wedge (hT : T.IsFredholm) (hφ : Function.Surjective (T.coprod φ)) (ι : LinearMap.ker ((T.coprod φ : E × (Fin k → ℝ) →L[ℝ] F) : E × (Fin k → ℝ) →ₗ[ℝ] F) ≃ₗ[ℝ] L)
    {n l j : ℕ} {a : Fin n → LinearMap.ker (T : E →ₗ[ℝ] F)} (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (LinearMap.ker (T : E →ₗ[ℝ] F))) {c : Fin l → Fin k → ℝ} (hc : LinearIndependent ℝ (stabClass T φ ∘ c))
    (hl : l = finrank ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F))) {b : Fin j → LinearMap.ker ((T.coprod φ : E × (Fin k → ℝ) →L[ℝ] F) : E × (Fin k → ℝ) →ₗ[ℝ] F)} (hb : LinearIndependent ℝ (Fin.append (stabJ T φ ∘ a) b))
    (hj : n + j = finrank ℝ (LinearMap.ker ((T.coprod φ : E × (Fin k → ℝ) →L[ℝ] F) : E × (Fin k → ℝ) →ₗ[ℝ] F))) (hC : l + j = finrank ℝ (Fin k → ℝ)) :
    maxPowEquiv ι (detEquivOfSurjective hφ (stabIota hT hφ (Polyfold.wedge a hn ⊗ₜ dualVec (Polyfold.wedge (stabClass T φ ∘ c) hl)))) =
      psiFac (Fin.append c fun i => (b i).1.2) hC • Polyfold.wedge (Fin.append (fun i => ι (stabJ T φ (a i))) (ι ∘ b)) (hj.trans ι.finrank_eq) := by
  have := hT.finite_ker
  have : FiniteDimensional ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) := hT.finite_coker
  have := finiteDimensional_ker_coprod (T := T) (φ := φ)
  have h1 : (stabSeq hφ).phi (Polyfold.wedge a hn ⊗ₜ dualVec (Polyfold.wedge (stabClass T φ ∘ c) hl)) = Polyfold.wedge (Fin.append (stabJ T φ ∘ a) b) hj ⊗ₜ dualVec (Polyfold.wedge (Fin.append c fun i => (b i).1.2) hC) :=
    FourTermExact.phi_wedge_tmul (S := stabSeq hφ) ha hn hc hl hb hj (fun _ => rfl) hC
  have e : ι ∘ Fin.append (stabJ T φ ∘ a) b = Fin.append (fun i => ι (stabJ T φ (a i))) (ι ∘ b) := funext fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Function.comp_apply, Fin.append_left]
    · simp only [Function.comp_apply, Fin.append_right]
  have h2 : stabIota hT hφ (Polyfold.wedge a hn ⊗ₜ dualVec (Polyfold.wedge (stabClass T φ ∘ c) hl)) = psiFac (Fin.append c fun i => (b i).1.2) hC • (Polyfold.wedge (Fin.append (stabJ T φ ∘ a) b) hj ⊗ₜ stabOne hφ) := by
    rw [stabIota_apply, h1, LinearMap.lTensor_tmul, stabPsi_eq, TensorProduct.tmul_smul]
  rw [h2, map_smul, map_smul, detEquivOfSurjective_tmul_stabOne, maxPowEquiv_wedge]
  exact congrArg (fun v => psiFac (Fin.append c fun i => (b i).1.2) hC • Polyfold.wedge v (hj.trans ι.finrank_eq)) e

/-- **Corresponding vectors of `det T` and `det T'`** have the same image in `λ(L)`, if the kernels of `T ⊕ φ` and `T' ⊕ φ'` are identified with `L` such that the components in `ℝᵏ` agree. -/
theorem stabRayEquiv_pair (hT : T.IsFredholm) (hφ : Function.Surjective (T.coprod φ)) (hT' : T'.IsFredholm) (hφ' : Function.Surjective (T'.coprod φ'))
    (ι : LinearMap.ker ((T.coprod φ : E × (Fin k → ℝ) →L[ℝ] F) : E × (Fin k → ℝ) →ₗ[ℝ] F) ≃ₗ[ℝ] L) (ι' : LinearMap.ker ((T'.coprod φ' : E' × (Fin k → ℝ) →L[ℝ] F') : E' × (Fin k → ℝ) →ₗ[ℝ] F') ≃ₗ[ℝ] L) (H : ∀ v, (ι'.symm (ι v)).1.2 = v.1.2)
    {n l : ℕ} (a : Basis (Fin n) ℝ (LinearMap.ker (T : E →ₗ[ℝ] F))) (hn : n = finrank ℝ (LinearMap.ker (T : E →ₗ[ℝ] F))) {c : Fin l → Fin k → ℝ} (hc : LinearIndependent ℝ (stabClass T φ ∘ c)) (hl : l = finrank ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)))
    {a' : Fin n → LinearMap.ker (T' : E' →ₗ[ℝ] F')} (ha' : LinearIndependent ℝ a') (hn' : n = finrank ℝ (LinearMap.ker (T' : E' →ₗ[ℝ] F'))) (hc' : LinearIndependent ℝ (stabClass T' φ' ∘ c)) (hl' : l = finrank ℝ (F' ⧸ LinearMap.range (T' : E' →ₗ[ℝ] F')))
    (haa : ∀ m, ι' (stabJ T' φ' (a' m)) = ι (stabJ T φ (a m))) (h0 : (Polyfold.wedge a hn ⊗ₜ dualVec (Polyfold.wedge (stabClass T φ ∘ c) hl) : fredholmDet T) ≠ 0) (h0' : (Polyfold.wedge a' hn' ⊗ₜ dualVec (Polyfold.wedge (stabClass T' φ' ∘ c) hl') : fredholmDet T') ≠ 0) :
    stabRayEquiv hT hφ ι (rayOfNeZero ℝ _ h0) = stabRayEquiv hT' hφ' ι' (rayOfNeZero ℝ _ h0') := by
  obtain ⟨j, b, hb, hj⟩ := exists_stabJ_completion (φ := φ) hT a
  have hC : l + j = finrank ℝ (Fin k → ℝ) := (stab_card_eq hT hφ hl (hn ▸ hj)).trans (Module.finrank_fin_fun ℝ).symm
  let b' := fun i => ι'.symm (ι (b i))
  have e1 : Fin.append (fun i => ι' (stabJ T' φ' (a' i))) (ι' ∘ b') = Fin.append (fun i => ι (stabJ T φ (a i))) (ι ∘ b) := by
    rw [funext haa, show ι' ∘ b' = ι ∘ b from funext fun i => ι'.apply_symm_apply _]
  have hb' : LinearIndependent ℝ (Fin.append (stabJ T' φ' ∘ a') b') := by
    refine LinearIndependent.of_comp (ι' : _ →ₗ[ℝ] L) ?_
    have e2 : ((ι' : _ →ₗ[ℝ] L) : _ → L) ∘ Fin.append (stabJ T' φ' ∘ a') b' = ((ι : _ →ₗ[ℝ] L) : _ → L) ∘ Fin.append (stabJ T φ ∘ a) b := funext fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Function.comp_apply, Fin.append_left]; exact haa i
      · simp only [Function.comp_apply, Fin.append_right]; exact ι'.apply_symm_apply _
    rw [e2]
    exact hb.map' _ (LinearMap.ker_eq_bot.2 ι.injective)
  have hj' : n + j = finrank ℝ (LinearMap.ker ((T'.coprod φ' : E' × (Fin k → ℝ) →L[ℝ] F') : E' × (Fin k → ℝ) →ₗ[ℝ] F')) := hj.trans (ι.finrank_eq.trans ι'.finrank_eq.symm)
  obtain ⟨h1, e3⟩ := stabRayEquiv_ray hT hφ ι _ h0
  obtain ⟨h2, e4⟩ := stabRayEquiv_ray hT' hφ' ι' _ h0'
  rw [e3, e4]
  refine ray_congr ?_ _ _
  rw [exists_stabIota_wedge hT hφ ι a.linearIndependent hn hc hl hb hj hC, exists_stabIota_wedge hT' hφ' ι' ha' hn' hc' hl' hb' hj' hC]
  congr 1
  · rw [show (fun i => (b' i).1.2) = fun i => (b i).1.2 from funext fun i => H (b i)]
  · congr 1
    exact e1.symm

end Pair

/-! ## 2. The two readings -/

section Read

variable {k : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

namespace Stab

variable {𝒮 : Stab E F (Fin k → ℝ) K} {T : FredholmOp E F}

theorem Good.surj (h : 𝒮.Good T) : Function.Surjective (T.1.coprod 𝒮.c) := fun y => by
  obtain ⟨v, hv⟩ := h.2 (y, 0)
  exact ⟨v, congrArg Prod.fst hv⟩

/-- **`ker (T ⊕ c) ≅ K`, by `π`.** -/
def kerE (h : 𝒮.Good T) : LinearMap.ker ((T.1.coprod 𝒮.c : E × (Fin k → ℝ) →L[ℝ] F) : E × (Fin k → ℝ) →ₗ[ℝ] F) ≃ₗ[ℝ] (⊤ : Submodule ℝ K) :=
  LinearEquiv.ofBijective ((((𝒮.π : E →ₗ[ℝ] K) ∘ₗ LinearMap.fst ℝ E (Fin k → ℝ)) ∘ₗ Submodule.subtype _).codRestrict ⊤ fun _ => trivial) (by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext (h.1 ?_)
      have h1 : 𝒮.π v.1.1 = 0 := congrArg Subtype.val hv
      have h2 : T.1 v.1.1 + 𝒮.c v.1.2 = 0 := v.2
      change (𝒮.op T).1 v.1 = (𝒮.op T).1 0
      rw [map_zero, op_apply, h1, h2]; rfl
    · rintro ⟨w, -⟩
      obtain ⟨v, hv⟩ := h.2 (0, w)
      exact ⟨⟨v, (congrArg Prod.fst hv : _)⟩, Subtype.ext (congrArg Prod.snd hv : _)⟩)

theorem kerE_apply (h : 𝒮.Good T) (v) : (kerE h v : K) = 𝒮.π v.1.1 := rfl

/-- **The orientation of `T` read in `λ(K)`** through the stabilized kernel, with the sign `(-1)^{dim coker T}`. -/
def kRead (h : 𝒮.Good T) (r : Or T) : Module.Ray ℝ (maxPow (⊤ : Submodule ℝ K)) := stabRayEquiv T.2 h.surj (kerE h) (stabSign T.1 • r)

theorem kRead_bijective (h : 𝒮.Good T) : Function.Bijective (kRead h) :=
  (stabRayEquiv T.2 h.surj (kerE h)).bijective.comp (MulAction.bijective (stabSign T.1))

theorem kRead_sgn (h : 𝒮.Good T) (n : ℕ) (r : Or T) : kRead h (sgn n r) = (-1 : ℝˣ) ^ n • kRead h r := by
  have e : stabSign T.1 • sgn n r = (-1 : ℝˣ) ^ n • (stabSign T.1 • r) := by unfold sgn; rw [smul_smul, mul_comm, ← smul_smul]
  exact (congrArg (stabRayEquiv T.2 h.surj (kerE h)) e).trans (stabRayEquiv_units_smul T.2 h.surj (kerE h) _ _)

/-- The vectors of `det T` given by a basis of `ker T` and vectors of `ℝᵏ`. -/
theorem exists_vec (h : 𝒮.Good T) (r : Or T) : ∃ (c : Fin (finrank ℝ (Coker T)) → Fin k → ℝ) (_ : LinearIndependent ℝ (stabClass T.1 𝒮.c ∘ c)) (h0 : vec T (finBasis ℝ (Ker T)) rfl (stabClass T.1 𝒮.c ∘ c) rfl ≠ 0) (n : ℕ),
    r = sgn n (rayOfNeZero ℝ _ h0) := by
  obtain ⟨c, hc⟩ := exists_stabClass_linearIndependent T.2 h.surj
  have h0 : vec T (finBasis ℝ (Ker T)) rfl (stabClass T.1 𝒮.c ∘ c) rfl ≠ 0 := tmul_ne_zero_of_ne_zero ((wedge_ne_zero_iff _).2 (finBasis ℝ (Ker T)).linearIndependent) (dualVec_ne_zero finrank_maxPow ((wedge_ne_zero_iff _).2 hc))
  refine ⟨c, hc, h0, ?_⟩
  rcases eq_or_eq_sgn (rayOfNeZero ℝ _ h0) r with e | e
  · exact ⟨0, by rw [e, sgn_of_even (by decide)]⟩
  · exact ⟨1, e⟩

variable {𝒮' : Stab E' F' (Fin k → ℝ) K} {T' : FredholmOp E' F'}

/-- **Corresponding vectors have the same reading.** -/
theorem kRead_pair (h : 𝒮.Good T) (h' : 𝒮'.Good T') (i : E →L[ℝ] E') (hi : ∀ (e : E) (x : Fin k → ℝ), T.1 e + 𝒮.c x = 0 → T'.1 (i e) + 𝒮'.c x = 0) (hπ : ∀ e, 𝒮'.π (i e) = 𝒮.π e) {n l : ℕ} (a : Basis (Fin n) ℝ (Ker T)) (hn : n = finrank ℝ (Ker T))
    {c : Fin l → Fin k → ℝ} (hc : LinearIndependent ℝ (stabClass T.1 𝒮.c ∘ c)) (hl : l = finrank ℝ (Coker T)) {a' : Fin n → Ker T'} (ha' : LinearIndependent ℝ a') (haa : ∀ m, (a' m : E') = i (a m)) (hn' : n = finrank ℝ (Ker T'))
    (hc' : LinearIndependent ℝ (stabClass T'.1 𝒮'.c ∘ c)) (hl' : l = finrank ℝ (Coker T')) (h0 : vec T a hn (stabClass T.1 𝒮.c ∘ c) hl ≠ 0) (h0' : vec T' a' hn' (stabClass T'.1 𝒮'.c ∘ c) hl' ≠ 0) :
    kRead h (rayOfNeZero ℝ _ h0) = kRead h' (rayOfNeZero ℝ _ h0') := by
  have hs : stabSign T.1 = stabSign T'.1 := by unfold stabSign; rw [← hl.symm.trans hl']
  refine (stabRayEquiv_units_smul T.2 h.surj (kerE h) _ _).trans (Eq.trans ?_ (stabRayEquiv_units_smul T'.2 h'.surj (kerE h') _ _).symm)
  rw [hs]
  refine congrArg (fun q => stabSign T'.1 • q) ?_
  refine stabRayEquiv_pair T.2 h.surj T'.2 h'.surj (kerE h) (kerE h') (fun v => ?_) a hn hc hl ha' hn' hc' hl' (fun m => Subtype.ext ?_) h0 h0'
  · have e : (kerE h').symm (kerE h v) = ⟨(i v.1.1, v.1.2), hi _ _ v.2⟩ := (LinearEquiv.symm_apply_eq _).2 (Subtype.ext (hπ _).symm)
    rw [e]
  · change 𝒮'.π (a' m : E') = 𝒮.π (a m : E)
    rw [haa, hπ]

theorem rayMap_eq {M N : Type*} [AddCommMonoid M] [Module ℝ M] [AddCommMonoid N] [Module ℝ N] (g : M ≃ₗ[ℝ] N) {x : M} {y : N} (hx : x ≠ 0) (hxy : g x = y) : ∃ hy : y ≠ 0, Module.Ray.map g (rayOfNeZero ℝ x hx) = rayOfNeZero ℝ y hy := by
  subst hxy
  exact ⟨(LinearEquiv.map_ne_zero_iff g).2 hx, Module.Ray.map_apply _ _ _⟩

theorem conjCokerEquiv_stabClass (A : E ≃L[ℝ] E') (Γ : F ≃L[ℝ] F') (e : ∀ v, T'.1 (A v) = Γ (T.1 v)) {φ : (Fin k → ℝ) →L[ℝ] F} {φ' : (Fin k → ℝ) →L[ℝ] F'} (hc : ∀ x, φ' x = Γ (φ x)) {l : ℕ} (c : Fin l → Fin k → ℝ) :
    (conjCokerEquiv A Γ e : Coker T → Coker T') ∘ (stabClass T.1 φ ∘ c) = stabClass T'.1 φ' ∘ c := funext fun i => congrArg (Submodule.Quotient.mk (p := LinearMap.range (T'.1 : E' →ₗ[ℝ] F'))) (hc (c i)).symm

/-- `conjOr` on such a vector. -/
theorem conjOr_vec (A : E ≃L[ℝ] E') (Γ : F ≃L[ℝ] F') (e : ∀ v, T'.1 (A v) = Γ (T.1 v)) {φ : (Fin k → ℝ) →L[ℝ] F} {φ' : (Fin k → ℝ) →L[ℝ] F'} (hc : ∀ x, φ' x = Γ (φ x)) {n l : ℕ} (a : Fin n → Ker T) (hn : n = finrank ℝ (Ker T)) {c : Fin l → Fin k → ℝ}
    (h1 : LinearIndependent ℝ (stabClass T.1 φ ∘ c)) (hl : l = finrank ℝ (Coker T)) (h0 : vec T a hn (stabClass T.1 φ ∘ c) hl ≠ 0) :
    LinearIndependent ℝ (stabClass T'.1 φ' ∘ c) ∧ ∃ (h0' : vec T' (conjKerEquiv A Γ e ∘ a) (hn.trans (conjKerEquiv A Γ e).finrank_eq) (stabClass T'.1 φ' ∘ c) (hl.trans (conjCokerEquiv A Γ e).finrank_eq) ≠ 0), conjOr A Γ e (rayOfNeZero ℝ _ h0) = rayOfNeZero ℝ _ h0' := by
  have e2 := conjCokerEquiv_stabClass A Γ e hc c
  refine ⟨?_, rayMap_eq (conjDetFiber A Γ e) h0 ((conj_vec A Γ e a hn h1 hl).trans (vec_congr rfl e2 _ _ _ _))⟩
  have h2 := h1.map' (conjCokerEquiv A Γ e).toLinearMap (conjCokerEquiv A Γ e).ker
  have h3 : LinearIndependent ℝ ((conjCokerEquiv A Γ e : Coker T → Coker T') ∘ (stabClass T.1 φ ∘ c)) := h2
  rwa [e2] at h3

/-- **Conjugation.** -/
theorem kRead_conj (A : E ≃L[ℝ] E') (Γ : F ≃L[ℝ] F') (e : ∀ v, T'.1 (A v) = Γ (T.1 v)) (hc : ∀ x, 𝒮'.c x = Γ (𝒮.c x)) (hπ : ∀ v, 𝒮'.π (A v) = 𝒮.π v) (h : 𝒮.Good T) (h' : 𝒮'.Good T') (r : Or T) : kRead h' (conjOr A Γ e r) = kRead h r := by
  obtain ⟨c, h1, h0, n, rfl⟩ := exists_vec h r
  obtain ⟨h1', h0', e4⟩ := conjOr_vec A Γ e hc _ rfl h1 rfl h0
  rw [conjOr_sgn, kRead_sgn, kRead_sgn, e4]
  have h2 := (finBasis ℝ (Ker T)).linearIndependent.map' (conjKerEquiv A Γ e).toLinearMap (conjKerEquiv A Γ e).ker
  have h3 : ∀ (v : E) (x : Fin k → ℝ), T.1 v + 𝒮.c x = 0 → T'.1 ((A : E →L[ℝ] E') v) + 𝒮'.c x = 0 := fun v x hv => by
    rw [hc]; change T'.1 (A v) + _ = 0; rw [e, ← map_add, hv, map_zero]
  have key := kRead_pair h h' (A : E →L[ℝ] E') h3 hπ (finBasis ℝ (Ker T)) rfl h1 rfl h2 (fun _ => rfl) (conjKerEquiv A Γ e).finrank_eq h1' (conjCokerEquiv A Γ e).finrank_eq h0 h0'
  exact congrArg (fun q => (-1 : ℝˣ) ^ n • q) key.symm

theorem read_conj (A : E ≃L[ℝ] E') (Γ : F ≃L[ℝ] F') (e : ∀ v, T'.1 (A v) = Γ (T.1 v)) (hc : ∀ x, 𝒮'.c x = Γ (𝒮.c x)) (hπ : ∀ v, 𝒮'.π (A v) = 𝒮.π v) (h : 𝒮.Good T) (h' : 𝒮'.Good T') (r : Or T) : read h' (conjOr A Γ e r) = read h r := by
  refine read_eq_of h' ?_
  let A' := A.prodCongr (ContinuousLinearEquiv.refl ℝ (Fin k → ℝ))
  let Γ' := Γ.prodCongr (ContinuousLinearEquiv.refl ℝ K)
  have e1 : ∀ v, (prodOp T' (zeroCK (Fin k → ℝ) K)).1 (A' v) = Γ' ((prodOp T (zeroCK (Fin k → ℝ) K)).1 v) := fun v => Prod.ext (e v.1) rfl
  have e2 : ∀ v, (𝒮'.op T').1 (A' v) = Γ' ((𝒮.op T).1 v) := fun v => Prod.ext (by change T'.1 (A v.1) + 𝒮'.c v.2 = Γ (T.1 v.1 + 𝒮.c v.2); rw [e, hc, map_add]) (hπ v.1)
  have e3 := conj_sumRay A Γ e (ContinuousLinearEquiv.refl ℝ (Fin k → ℝ)) (ContinuousLinearEquiv.refl ℝ K) (S := zeroCK (Fin k → ℝ) K) (S' := zeroCK (Fin k → ℝ) K) (fun _ => rfl) e1 r (read h r)
  have e4 : conjOr (ContinuousLinearEquiv.refl ℝ (Fin k → ℝ)) (ContinuousLinearEquiv.refl ℝ K) (T := zeroCK (Fin k → ℝ) K) (T' := zeroCK (Fin k → ℝ) K) (fun _ => rfl) (read h r) = read h r := conjOr_refl _ _
  replace e3 := e3.trans (congrArg (sumRay (conjOr A Γ e r)) e4)
  rw [← e3, tr_conj A' Γ' e1 e2 (𝒮.cpt_op T) (𝒮'.cpt_op T'), read_spec]
  exact conjOr_unitOr h h' e2

/-! ### Paths -/

/-- `0 : ℝᵏ → K` in the sum with an isomorphism `S`: the data `((0, c), π ∘ pr₂)`. -/
def sumL (G H : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] (𝒮 : Stab E F (Fin k → ℝ) K) : Stab (G × E) (H × F) (Fin k → ℝ) K where
  c := (ContinuousLinearMap.inr ℝ H F).comp 𝒮.c
  π := 𝒮.π.comp (ContinuousLinearMap.snd ℝ G E)

/-- **The reading in the stabilized kernel is constant along paths**, with the transport along compact perturbations. -/
theorem kRead_tr_of_path (S : I → FredholmOp E F) (hS : Continuous S) (h : ∀ t, 𝒮.Good (S t)) (hc : ∀ t, Cpt (S 0) (S t)) (r : Or (S 0)) : kRead (h 1) (tr (hc 1) r) = kRead (h 0) r := by
  obtain ⟨o, ho⟩ := exists_lineOrientation_apply_eq (L := DetOn _ (cl_fredholm (S 0))) (Cl.base (S 0)) r
  have h1 : IsOrn (clIncl (S 0)) o.1 := (isOrn_iff (clIncl (S 0)) o.1).1 o.2
  have hT : Continuous fun t => (S t).1 := continuous_subtype_val.comp hS
  have h2 : ∀ t, tr (hc t) r = o.1 ⟨(S t).1, hc t⟩ := fun t => by
    have := tr_eq_ext (T := S 0) (S := S 0) (S' := S t) (Cpt.refl _) (hc t) (hc t) h1
    rw [← this]; exact congrArg (tr (hc t)) ho.symm
  have hA : Continuous fun t => (S t).1.coprod 𝒮.c := continuous_coprod hT continuous_const
  obtain ⟨Λ, hΛ⟩ := exists_subspaceFamily_ker (Q := I) (fun t => (S t).1.coprod 𝒮.c) hA (fun t => isFredholm_coprod_of_surjective (S t).2 (h t).surj) fun t => (h t).surj
  have h3 := isLineOrientation_stabRay o (fun t => (S t).1) hT hc (fun _ => 𝒮.c) continuous_const (fun t => (h t).surj) Λ hΛ
  let g : C(I, PUnit.{1}) := ContinuousMap.const I PUnit.unit
  let Λ' : SubspaceFamily I K := (SubspaceFamily.constUnit (⊤ : Submodule ℝ K)).comp g
  let e : ∀ t, Λ.L t ≃ₗ[ℝ] Λ'.L t := fun t => (LinearEquiv.ofEq _ _ (hΛ t)).trans (kerE (h t))
  have h4 := Λ.isLineOrientation_map (fun _ => 𝒮.π.comp (ContinuousLinearMap.fst ℝ E (Fin k → ℝ))) ((𝒮.π.comp (ContinuousLinearMap.fst ℝ E (Fin k → ℝ))).continuous.comp continuous_snd) Λ' e (fun _ _ => rfl) ⟨_, h3⟩
  have h5 : ∀ t, Module.Ray.map (maxPowEquiv (e t)) (stabSign (S t).1 • stabRayEquiv (S t).2 (h t).surj (LinearEquiv.ofEq _ _ (hΛ t).symm) (o.1 ⟨(S t).1, hc t⟩)) = kRead (h t) (tr (hc t) r) := fun t => by
    rw [h2 t]
    exact rayMap_smul_stabRayEquiv (S t).2 (h t).surj _ (e t) (kerE (h t)) (fun _ => rfl) _ _
  obtain ⟨o', ho'⟩ := exists_lineOrientation_apply_eq (L := (SubspaceFamily.constUnit (⊤ : Submodule ℝ K)).det) PUnit.unit (kRead (h 0) r)
  have h6 := (h4.eq_iff_eq (LineOrientation.comp o' g).2 0 1).1 ((h5 0).trans (by rw [tr_self]; exact ho'.symm))
  exact (h5 1).symm.trans (h6.trans ho')

theorem kRead_move_of_path (S : I → FredholmOp E F) (hS : Continuous S) (h : ∀ t, 𝒮.Good (S t)) (hc : ∀ t, Cpt (S 0) (S t)) (r : Or (S 0)) : kRead (h 1) (move (h 0) (h 1) r) = kRead (h 0) r := by
  rw [move_eq_tr_of_path S hS h hc, kRead_tr_of_path S hS h hc]

/-! ### The sum with an isomorphism -/

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace G] [CompleteSpace H] {R : FredholmOp G H}

theorem sumL_op_assoc (R : FredholmOp G H) (𝒮 : Stab E F (Fin k → ℝ) K) (T : FredholmOp E F) (v) : (prodOp R (𝒮.op T)).1 (ContinuousLinearEquiv.prodAssoc ℝ G E (Fin k → ℝ) v) = ContinuousLinearEquiv.prodAssoc ℝ H F K (((𝒮.sumL G H).op (prodOp R T)).1 v) := by
  obtain ⟨⟨g, e⟩, x⟩ := v
  exact Prod.ext (add_zero _).symm (Prod.ext rfl rfl)

theorem Good.sumL (hR : IsIso R) (h : 𝒮.Good T) : (𝒮.sumL G H).Good (prodOp R T) := by
  have h1 := (hR.sum h).comp (ContinuousLinearEquiv.prodAssoc ℝ G E (Fin k → ℝ)).bijective
  have h2 : (⇑(ContinuousLinearEquiv.prodAssoc ℝ H F K) ∘ ⇑((𝒮.sumL G H).op (prodOp R T)).1).Bijective := by
    rw [show ⇑(ContinuousLinearEquiv.prodAssoc ℝ H F K) ∘ ⇑((𝒮.sumL G H).op (prodOp R T)).1 = _ from funext fun v => (sumL_op_assoc R 𝒮 T v).symm]
    exact h1
  exact ((ContinuousLinearEquiv.prodAssoc ℝ H F K).bijective.of_comp_iff' _).1 h2

theorem read_sumL (hR : IsIso R) (h : 𝒮.Good T) (h' : (𝒮.sumL G H).Good (prodOp R T)) (r : Or T) : read h' (sumRay (unitOr hR) r) = read h r := by
  refine read_eq_of h' ?_
  have e1 : ∀ v, (prodOp R (prodOp T (zeroCK (Fin k → ℝ) K))).1 (ContinuousLinearEquiv.prodAssoc ℝ G E (Fin k → ℝ) v) = ContinuousLinearEquiv.prodAssoc ℝ H F K ((prodOp (prodOp R T) (zeroCK (Fin k → ℝ) K)).1 v) := fun _ => rfl
  refine conjOr_injective _ _ (sumL_op_assoc R 𝒮 T) ?_
  rw [← tr_conj _ _ e1 (sumL_op_assoc R 𝒮 T) ((𝒮.sumL G H).cpt_op (prodOp R T)) ((Cpt.refl R).sum (𝒮.cpt_op T)), sumRay_assoc, tr_sum (Cpt.refl R) (𝒮.cpt_op T), tr_self, read_spec, sumRay_unitOr hR h]
  exact (conjOr_unitOr h' (hR.sum h) _).symm

theorem vec_cast {n n' l l' : ℕ} (e : n' = n) (e' : l' = l) (a : Fin n → Ker T) (hn : n = finrank ℝ (Ker T)) (d : Fin l → Coker T) (hl : l = finrank ℝ (Coker T)) :
    vec T (a ∘ Fin.cast e) (e.trans hn) (d ∘ Fin.cast e') (e'.trans hl) = vec T a hn d hl := by
  subst e e'; rfl

theorem elim0_cast {α β : Type*} (f : α → β) {n : ℕ} (u : Fin n → β) : Fin.append (f ∘ (Fin.elim0 : Fin 0 → α)) u = u ∘ Fin.cast (Nat.zero_add n) := by
  rw [show f ∘ (Fin.elim0 : Fin 0 → α) = Fin.elim0 from funext fun i => i.elim0, Fin.elim0_append]

theorem cokerInr_stabClass (𝒮 : Stab E F (Fin k → ℝ) K) {l : ℕ} (c : Fin l → Fin k → ℝ) : (cokerInr R.1 T.1 : Coker T → Coker (prodOp R T)) ∘ (stabClass T.1 𝒮.c ∘ c) = stabClass (prodOp R T).1 (𝒮.sumL G H).c ∘ c := funext fun _ => rfl

theorem vec_elim0 {α β : Type*} (f : α → Ker T) (g : β → Coker T) {n l : ℕ} (u : Fin n → Ker T) {w w' : Fin l → Coker T} (hw : w = w') (h1 : 0 + n = finrank ℝ (Ker T)) (h2 : 0 + l = finrank ℝ (Coker T)) (hn : n = finrank ℝ (Ker T)) (hl : l = finrank ℝ (Coker T)) :
    vec T (Fin.append (f ∘ (Fin.elim0 : Fin 0 → α)) u) h1 (Fin.append (g ∘ (Fin.elim0 : Fin 0 → β)) w) h2 = vec T u hn w' hl := by
  subst hw
  exact (vec_congr (elim0_cast f u) (elim0_cast g w) _ _ _ _).trans (vec_cast (Nat.zero_add n) (Nat.zero_add l) u hn w hl)

/-- **`1 ⊗ 1*` in the sum**: the vectors of `det (S ⊕ T)` are those of `det T`. -/
theorem sumRay_unitOr_vec (hR : IsIso R) (𝒮 : Stab E F (Fin k → ℝ) K) {n l : ℕ} (a : Basis (Fin n) ℝ (Ker T)) (hn : n = finrank ℝ (Ker T)) {c : Fin l → Fin k → ℝ} (h1 : LinearIndependent ℝ (stabClass T.1 𝒮.c ∘ c)) (hl : l = finrank ℝ (Coker T))
    (h0 : vec T a hn (stabClass T.1 𝒮.c ∘ c) hl ≠ 0) (hn' : n = finrank ℝ (Ker (prodOp R T))) (hl' : l = finrank ℝ (Coker (prodOp R T))) :
    LinearIndependent ℝ (kerInr R.1 T.1 ∘ a) ∧ LinearIndependent ℝ (stabClass (prodOp R T).1 (𝒮.sumL G H).c ∘ c) ∧ ∃ h0' : vec (prodOp R T) (kerInr R.1 T.1 ∘ a) hn' (stabClass (prodOp R T).1 (𝒮.sumL G H).c ∘ c) hl' ≠ 0,
      sumRay (unitOr hR) (rayOfNeZero ℝ _ h0) = rayOfNeZero ℝ _ h0' := by
  have v2 := vecSum_vec (T := R) (S := T) (linearIndependent_empty_type (R := ℝ)) hR.ker (linearIndependent_empty_type (R := ℝ)) hR.coker a.linearIndependent hn h1 hl ((Nat.zero_add n).trans hn') ((Nat.zero_add l).trans hl')
    (a := (Fin.elim0 : Fin 0 → Ker R)) (d := (Fin.elim0 : Fin 0 → Coker R))
  rw [Nat.zero_mul, pow_zero, one_smul] at v2
  have e3 := elim0_cast (kerInl R.1 T.1) (kerInr R.1 T.1 ∘ a)
  have e4 := (elim0_cast (cokerInl R.1 T.1) (cokerInr R.1 T.1 ∘ (stabClass T.1 𝒮.c ∘ c))).trans (congrArg (fun u => u ∘ Fin.cast (Nat.zero_add l)) (cokerInr_stabClass (R := R) (T := T) 𝒮 c))
  have v3 : vecSum (vec R Fin.elim0 hR.ker Fin.elim0 hR.coker) (vec T a hn (stabClass T.1 𝒮.c ∘ c) hl) = vec (prodOp R T) (kerInr R.1 T.1 ∘ a) hn' (stabClass (prodOp R T).1 (𝒮.sumL G H).c ∘ c) hl' :=
    v2.trans (vec_elim0 (T := prodOp R T) (kerInl R.1 T.1) (cokerInl R.1 T.1) (kerInr R.1 T.1 ∘ a) (cokerInr_stabClass (R := R) (T := T) 𝒮 c) _ _ hn' hl')
  have l3 := linearIndependent_kerIn R.1 T.1 (linearIndependent_empty_type (R := ℝ) (v := (Fin.elim0 : Fin 0 → Ker R))) a.linearIndependent
  have l4 := linearIndependent_cokerIn R.1 T.1 (linearIndependent_empty_type (R := ℝ) (v := (Fin.elim0 : Fin 0 → Coker R))) h1
  have hz := vecSum_ne_zero hR.unit_ne_zero h0
  have hz' : vec (prodOp R T) (kerInr R.1 T.1 ∘ a) hn' (stabClass (prodOp R T).1 (𝒮.sumL G H).c ∘ c) hl' ≠ 0 := fun e => hz (v3.trans e)
  refine ⟨?_, ?_, hz', (sumRay_ray hR.unit_ne_zero h0).trans (ray_congr v3 hz hz')⟩
  · rw [e3] at l3
    exact l3.comp (Fin.cast (Nat.zero_add n).symm) (Fin.cast_injective _)
  · rw [e4] at l4
    exact l4.comp (Fin.cast (Nat.zero_add l).symm) (Fin.cast_injective _)

theorem kRead_sumL (hR : IsIso R) (h : 𝒮.Good T) (h' : (𝒮.sumL G H).Good (prodOp R T)) (r : Or T) : kRead h' (sumRay (unitOr hR) r) = kRead h r := by
  obtain ⟨c, h1, h0, n, rfl⟩ := exists_vec h r
  have hn' : finrank ℝ (Ker T) = finrank ℝ (Ker (prodOp R T)) := by have := kerSum_finrank R T; rwa [← hR.ker, Nat.zero_add] at this
  have hl' : finrank ℝ (Coker T) = finrank ℝ (Coker (prodOp R T)) := by have := cokerSum_finrank R T; rwa [← hR.coker, Nat.zero_add] at this
  obtain ⟨l3, l4, h0', e⟩ := sumRay_unitOr_vec hR 𝒮 (finBasis ℝ (Ker T)) rfl h1 rfl h0 hn' hl'
  rw [sumRay_sgn_right, kRead_sgn, kRead_sgn, e]
  have h3 : ∀ (v : E) (x : Fin k → ℝ), T.1 v + 𝒮.c x = 0 → (prodOp R T).1 (ContinuousLinearMap.inr ℝ G E v) + (𝒮.sumL G H).c x = 0 := fun v x hv => Prod.ext (by change R.1 0 + 0 = 0; rw [map_zero, add_zero]) hv
  have key := kRead_pair h h' (ContinuousLinearMap.inr ℝ G E) h3 (fun _ => rfl) (finBasis ℝ (Ker T)) rfl h1 rfl l3 (fun _ => rfl) hn' l4 hl' h0 h0'
  exact congrArg (fun q => (-1 : ℝˣ) ^ n • q) key.symm

theorem isFredholm_idN (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] : (ContinuousLinearMap.id ℝ E).IsFredholm :=
  isFredholm_of_surjective_of_finite_ker Function.surjective_id (by
    rw [show LinearMap.ker ((ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) = ⊥ from LinearMap.ker_id]; infer_instance)

/-! ### The model -/

/-- `(id, id)`, for operators `X : K → ℝᵏ`. -/
def idS (k : ℕ) (K : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K] : Stab K (Fin k → ℝ) (Fin k → ℝ) K := ⟨ContinuousLinearMap.id ℝ _, ContinuousLinearMap.id ℝ _⟩

theorem idS_good (X : FredholmOp K (Fin k → ℝ)) : (idS k K).Good X := by
  constructor
  · rintro ⟨a, x⟩ ⟨b, y⟩ e
    have e1 : a = b := congrArg Prod.snd e
    have e2 : X.1 a + x = X.1 b + y := congrArg Prod.fst e
    subst e1
    rw [add_left_cancel e2]
  · rintro ⟨x, w⟩
    exact ⟨(w, x - X.1 w), Prod.ext (add_sub_cancel _ _) rfl⟩

theorem cpt_findim (X Y : FredholmOp K (Fin k → ℝ)) : Cpt X Y := isCompactOperator_of_locallyCompactSpace_rng (Y.1 - X.1)

/-- **Two operators `K → ℝᵏ`**: the two readings agree or differ together. -/
theorem read_iff_idS (X Y : FredholmOp K (Fin k → ℝ)) (r : Or X) (r' : Or Y) : read (idS_good X) r = read (idS_good Y) r' ↔ kRead (idS_good X) r = kRead (idS_good Y) r' := by
  let S : I → FredholmOp K (Fin k → ℝ) := fun t => ⟨(1 - (t : ℝ)) • X.1 + (t : ℝ) • Y.1, isFredholm_of_finiteDimensional _⟩
  have hS : Continuous S := Continuous.subtype_mk (by fun_prop) _
  have h0 : S 0 = X := Subtype.ext (by change (1 - (0 : ℝ)) • X.1 + (0 : ℝ) • Y.1 = X.1; rw [sub_zero, one_smul, zero_smul, add_zero])
  have h1 : S 1 = Y := Subtype.ext (by change (1 - (1 : ℝ)) • X.1 + (1 : ℝ) • Y.1 = Y.1; rw [sub_self, one_smul, zero_smul, zero_add])
  have key : ∀ (X' Y' : FredholmOp K (Fin k → ℝ)) (_ : S 0 = X') (_ : S 1 = Y') (s : Or X'), kRead (idS_good Y') (move (idS_good X') (idS_good Y') s) = kRead (idS_good X') s := by
    rintro _ _ rfl rfl s
    exact kRead_move_of_path S hS (fun t => idS_good _) (fun t => cpt_findim _ _) s
  rw [← key X Y h0 h1 r, ← read_move (idS_good X) (idS_good Y) r]
  exact (read_bijective _).1.eq_iff.trans (kRead_bijective _).1.eq_iff.symm

/-- `T^♯` as an equivalence. -/
def Good.eqv (h : 𝒮.Good T) : (E × (Fin k → ℝ)) ≃L[ℝ] F × K := ContinuousLinearEquiv.ofBijective (𝒮.op T).1 (LinearMap.ker_eq_bot.2 h.1) (LinearMap.range_eq_top.2 h.2)

theorem Good.eqv_apply (h : 𝒮.Good T) (v) : h.eqv v = (T.1 v.1 + 𝒮.c v.2, 𝒮.π v.1) := rfl

theorem Good.eqv_symm (h : 𝒮.Good T) (y : F × K) : T.1 (h.eqv.symm y).1 + 𝒮.c (h.eqv.symm y).2 = y.1 ∧ 𝒮.π (h.eqv.symm y).1 = y.2 := by
  have := h.eqv.apply_symm_apply y
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- **`E ≅ ker π × K`.** -/
def Good.splitE (h : 𝒮.Good T) : E ≃L[ℝ] (LinearMap.ker (𝒮.π : E →ₗ[ℝ] K)) × K :=
  ContinuousLinearEquiv.equivOfInverse
    (((ContinuousLinearMap.id ℝ E - ((ContinuousLinearMap.fst ℝ E (Fin k → ℝ)).comp ((h.eqv.symm : F × K →L[ℝ] E × (Fin k → ℝ)).comp (ContinuousLinearMap.inr ℝ F K))).comp 𝒮.π).codRestrict (LinearMap.ker (𝒮.π : E →ₗ[ℝ] K)) (fun v => by
      change 𝒮.π (v - (h.eqv.symm (0, 𝒮.π v)).1) = 0
      rw [map_sub, (h.eqv_symm _).2, sub_self])).prod 𝒮.π)
    ((LinearMap.ker (𝒮.π : E →ₗ[ℝ] K)).subtypeL.coprod ((ContinuousLinearMap.fst ℝ E (Fin k → ℝ)).comp ((h.eqv.symm : F × K →L[ℝ] E × (Fin k → ℝ)).comp (ContinuousLinearMap.inr ℝ F K))))
    (fun v => sub_add_cancel v _)
    (fun v => by
      have e : 𝒮.π ((v.1 : E) + (h.eqv.symm (0, v.2)).1) = v.2 := by rw [map_add, (h.eqv_symm _).2, show 𝒮.π (v.1 : E) = 0 from v.1.2, zero_add]
      refine Prod.ext (Subtype.ext ?_) e
      change ((v.1 : E) + (h.eqv.symm (0, v.2)).1) - (h.eqv.symm (0, 𝒮.π ((v.1 : E) + (h.eqv.symm (0, v.2)).1))).1 = v.1
      rw [e, add_sub_cancel_right])

/-- **`F ≅ ker π × ℝᵏ`.** -/
def Good.splitF (h : 𝒮.Good T) : F ≃L[ℝ] (LinearMap.ker (𝒮.π : E →ₗ[ℝ] K)) × (Fin k → ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((((ContinuousLinearMap.fst ℝ E (Fin k → ℝ)).comp ((h.eqv.symm : F × K →L[ℝ] E × (Fin k → ℝ)).comp (ContinuousLinearMap.inl ℝ F K))).codRestrict (LinearMap.ker (𝒮.π : E →ₗ[ℝ] K)) (fun y => (h.eqv_symm (y, 0)).2)).prod
      ((ContinuousLinearMap.snd ℝ E (Fin k → ℝ)).comp ((h.eqv.symm : F × K →L[ℝ] E × (Fin k → ℝ)).comp (ContinuousLinearMap.inl ℝ F K))))
    ((T.1.comp (LinearMap.ker (𝒮.π : E →ₗ[ℝ] K)).subtypeL).coprod 𝒮.c)
    (fun y => (h.eqv_symm (y, 0)).1)
    (fun v => by
      have e : h.eqv.symm (T.1 (v.1 : E) + 𝒮.c v.2, 0) = ((v.1 : E), v.2) := (ContinuousLinearEquiv.symm_apply_eq _).2 (Prod.ext rfl (show 𝒮.π (v.1 : E) = 0 from v.1.2).symm)
      exact Prod.ext (Subtype.ext (congrArg (fun q : E × (Fin k → ℝ) => q.1) e)) (congrArg (fun q : E × (Fin k → ℝ) => q.2) e))

/-- The part `K → ℝᵏ` of `T` in these coordinates. -/
def Good.part (h : 𝒮.Good T) : FredholmOp K (Fin k → ℝ) := ⟨-((ContinuousLinearMap.snd ℝ E (Fin k → ℝ)).comp ((h.eqv.symm : F × K →L[ℝ] E × (Fin k → ℝ)).comp (ContinuousLinearMap.inr ℝ F K))), isFredholm_of_finiteDimensional _⟩

/-- **`T` is the sum of an isomorphism and an operator `K → ℝᵏ`**, and both readings of `T` are those of the second operator. -/
theorem exists_model (h : 𝒮.Good T) (r : Or T) : ∃ (X : FredholmOp K (Fin k → ℝ)) (s : Or X), read h r = read (idS_good X) s ∧ kRead h r = kRead (idS_good X) s := by
  have : CompleteSpace (LinearMap.ker (𝒮.π : E →ₗ[ℝ] K)) := 𝒮.π.isClosed_ker.completeSpace_coe
  let R : FredholmOp (LinearMap.ker (𝒮.π : E →ₗ[ℝ] K)) (LinearMap.ker (𝒮.π : E →ₗ[ℝ] K)) := ⟨ContinuousLinearMap.id ℝ _, isFredholm_idN _⟩
  have hR : IsIso R := Function.bijective_id
  have hg := Good.sumL hR (idS_good h.part)
  have e1 : ∀ v, (prodOp R h.part).1 (h.splitE v) = h.splitF (T.1 v) := fun v => by
    refine (ContinuousLinearEquiv.symm_apply_eq _).1 ?_
    change T.1 (v - (h.eqv.symm (0, 𝒮.π v)).1) + 𝒮.c (-(h.eqv.symm (0, 𝒮.π v)).2) = T.1 v
    have := (h.eqv_symm (0, 𝒮.π v)).1
    rw [map_sub, map_neg, sub_add, sub_neg_eq_add, this]; exact sub_zero _
  have e2 : ∀ x, ((idS k K).sumL (LinearMap.ker (𝒮.π : E →ₗ[ℝ] K)) (LinearMap.ker (𝒮.π : E →ₗ[ℝ] K))).c x = h.splitF (𝒮.c x) := fun x => by
    refine (ContinuousLinearEquiv.symm_apply_eq _).1 ?_
    change T.1 0 + 𝒮.c x = 𝒮.c x
    rw [map_zero, zero_add]
  have e3 : ∀ v, ((idS k K).sumL (LinearMap.ker (𝒮.π : E →ₗ[ℝ] K)) (LinearMap.ker (𝒮.π : E →ₗ[ℝ] K))).π (h.splitE v) = 𝒮.π v := fun _ => rfl
  obtain ⟨s, hs⟩ : ∃ s : Or h.part, conjOr h.splitE h.splitF e1 r = sumRay (unitOr hR) s := by
    have s₁ : Or h.part := rayOfNeZero ℝ _ (stdVec_ne_zero h.part)
    rcases eq_or_eq_sgn (sumRay (unitOr hR) s₁) (conjOr h.splitE h.splitF e1 r) with e | e
    · exact ⟨s₁, e⟩
    · exact ⟨sgn 1 s₁, by rw [e, sumRay_sgn_right]⟩
  refine ⟨h.part, s, ?_, ?_⟩
  · rw [← read_conj h.splitE h.splitF e1 e2 e3 h hg r, hs, read_sumL]
  · rw [← kRead_conj h.splitE h.splitF e1 e2 e3 h hg r, hs, kRead_sumL]

/-- **The two readings agree or differ together.** For two operators which are stabilized by data with the same `ℝᵏ` and the same `K`, on spaces which may be different, the readings `read` of the orientations `r` and `r'` are equal if and only if their readings in `λ(K)` are equal. -/
theorem read_eq_iff_kRead_eq (h : 𝒮.Good T) (h' : 𝒮'.Good T') (r : Or T) (r' : Or T') : read h r = read h' r' ↔ kRead h r = kRead h' r' := by
  obtain ⟨X, s, e1, e2⟩ := exists_model h r
  obtain ⟨X', s', e1', e2'⟩ := exists_model h' r'
  rw [e1, e2, e1', e2']
  exact read_iff_idS X X' s s'

end Stab

end Read

end SFT.Orientation
