import GWMemoir.General.IndexCanonical
import GWMemoir.General.GenusDuality

/-!
# The index of the trivial line bundle and the genus

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11): the
part of the index formula which contains the genus.  On the closed surface `S` of a nodal surface
the smooth functions modulo constants, the holomorphic `1`-forms and the cokernel of `∂̄` are compared
with the first cohomology:
`2 h¹(𝒪) ≤ 2 h⁰(K) ≤ dim H¹(S) ≤ 2 h¹(𝒪)`.
Here the first inequality is the duality, the second maps `a dw` to the class of `Re(a dw)` and the
third maps the class of a closed form with the local primitives `F` to the class of `∂̄F`.

* `finrank_coker_eq`: `h¹(𝔤) = h⁰(K ⊗ 𝔤*)`.
* `finrank_ker_const`: the kernel of `∂̄` on functions consists of the locally constant functions.
* `eq_zero_of_re_exact`: a holomorphic form whose real part is exact is zero.
* **`two_mul_coker`**: `2 h¹(𝒪) = dim H¹(S)`.
* **`index_functions`**: `ind 𝒪 = 1 + #D - g_a`.
* **`index_canonical`**, **`index_tangent`**: `ind K = -ind 𝒪` and `ind TS = 3 ind 𝒪`.
* **`constSys_index`**: for functions with values in `W` the index is multiplied by `dim W`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Polyfold

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. Kernel and cokernel -/

section Linear

variable {K : Type*} [Field K] {A B A' B' : Type*} [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B']

lemma finrank_conj {D : A →ₗ[K] B} {D' : A' →ₗ[K] B'} (i : A' ≃ₗ[K] A) (j : B' ≃ₗ[K] B)
    (h : ∀ a, D (i a) = j (D' a)) :
    finrank K (LinearMap.ker D) = finrank K (LinearMap.ker D') ∧
      finrank K (B ⧸ LinearMap.range D) = finrank K (B' ⧸ LinearMap.range D') := by
  constructor
  · have h1 : LinearMap.ker D = (LinearMap.ker D').map (i : A' →ₗ[K] A) := by
      ext a
      rw [Submodule.mem_map]
      constructor
      · intro ha
        refine ⟨i.symm a, ?_, i.apply_symm_apply a⟩
        have := h (i.symm a)
        rw [i.apply_symm_apply, LinearMap.mem_ker.1 ha] at this
        exact LinearMap.mem_ker.2 (j.injective (by rw [← this, map_zero]))
      · rintro ⟨b, hb, rfl⟩
        change D (i b) = 0
        rw [h, LinearMap.mem_ker.1 hb, map_zero]
    rw [h1, LinearEquiv.finrank_map_eq]
  · refine (Submodule.Quotient.equiv _ _ j ?_).finrank_eq.symm
    ext b
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨i a, h a⟩
    · rintro ⟨a, rfl⟩
      refine ⟨D' (i.symm a), ⟨_, rfl⟩, ?_⟩
      change j (D' (i.symm a)) = D a
      rw [← h, i.apply_symm_apply]

/-- If `f` is onto and `g` vanishes only where `f` does, the target of `f` is not larger. -/
lemma finrank_le_of_ker {f : A →ₗ[K] B} {g : A →ₗ[K] B'} [Module.Finite K B'] (hf : Surjective f)
    (h : ∀ a, g a = 0 → f a = 0) : Module.Finite K B ∧ finrank K B ≤ finrank K B' := by
  have hk : LinearMap.ker g ≤ LinearMap.ker f := fun a ha => h a ha
  let F : (A ⧸ LinearMap.ker g) →ₗ[K] B := (LinearMap.ker g).liftQ f hk
  have hF : Surjective F := fun b => by
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨Submodule.Quotient.mk a, rfl⟩
  let G : (A ⧸ LinearMap.ker g) →ₗ[K] B' := (LinearMap.ker g).liftQ g le_rfl
  have hG : Injective G := LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  have : Module.Finite K (A ⧸ LinearMap.ker g) := Module.Finite.of_injective G hG
  exact ⟨Module.Finite.of_surjective F hF, (LinearMap.finrank_le_finrank_of_surjective hF).trans
    (LinearMap.finrank_le_finrank_of_injective hG)⟩

end Linear

lemma enlarge_finrank (𝔤 : FrameSystem X ℂ) {T' : Finset X.S} (hT : 𝔤.T ⊆ T') :
    finrank ℂ (LinearMap.ker (𝔤.enlarge hT).D) = finrank ℂ (LinearMap.ker 𝔤.D) ∧
      finrank ℂ ((𝔤.enlarge hT).frm ⧸ LinearMap.range (𝔤.enlarge hT).D) =
        finrank ℂ (𝔤.frm ⧸ LinearMap.range 𝔤.D) :=
  finrank_conj (𝔤.enlargeSec hT) (𝔤.enlargeFrm hT) (𝔤.enlarge_D hT)

/-- Systems with the same frames near every point have the same sections. -/
lemma ker_finrank_eq_of_near {𝔤 𝔤' : FrameSystem X ℂ} (hT : 𝔤.T = 𝔤'.T)
    (h : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → 𝔤.g y z = 𝔤'.g y z) :
    finrank ℂ (LinearMap.ker 𝔤.D) = finrank ℂ (LinearMap.ker 𝔤'.D) := by
  have h1 : 𝔤.sec = 𝔤'.sec := by
    ext η
    constructor
    · refine fun hη => ⟨fun z hz => hη.1 z (hT ▸ hz), fun y => ?_⟩
      obtain ⟨f, hf, h2⟩ := hη.2 y
      refine ⟨f, hf, ?_⟩
      filter_upwards [h y, h2] with z h3 h4 h5
      rw [h4 (hT ▸ h5), h3 (hT ▸ h5)]
    · refine fun hη => ⟨fun z hz => hη.1 z (hT ▸ hz), fun y => ?_⟩
      obtain ⟨f, hf, h2⟩ := hη.2 y
      refine ⟨f, hf, ?_⟩
      filter_upwards [h y, h2] with z h3 h4 h5
      rw [h4 (hT ▸ h5), h3 h5]
  have h2 : 𝔤.frm = 𝔤'.frm := by
    ext η
    constructor
    · refine fun hη => ⟨fun z hz => hη.1 z (hT ▸ hz), fun y => ?_⟩
      obtain ⟨f, hf, h2⟩ := hη.2 y
      refine ⟨f, hf, ?_⟩
      filter_upwards [h y, h2] with z h3 h4 h5
      rw [h4 (hT ▸ h5), h3 (hT ▸ h5)]
    · refine fun hη => ⟨fun z hz => hη.1 z (hT ▸ hz), fun y => ?_⟩
      obtain ⟨f, hf, h2⟩ := hη.2 y
      refine ⟨f, hf, ?_⟩
      filter_upwards [h y, h2] with z h3 h4 h5
      rw [h4 (hT ▸ h5), h3 h5]
  refine (finrank_conj (LinearEquiv.ofEq _ _ h1) (LinearEquiv.ofEq _ _ h2) fun η => ?_).1.symm
  refine Subtype.ext (funext fun z => ?_)
  change 𝔤'.dfun η.1 z = 𝔤.dfun η.1 z
  by_cases hz : z ∈ 𝔤.T
  · rw [FrameSystem.dfun_of_mem hz, FrameSystem.dfun_of_mem (hT ▸ hz)]
  · rw [FrameSystem.dfun, FrameSystem.dfun, if_neg hz, if_neg (hT ▸ hz),
      (h z).self_of_nhds hz]
    congr 1
    refine dbarS_congr ?_
    filter_upwards [h z, eventually_notMem_finset hz] with x h3 h4
    rw [h3 h4]

/-- **`h⁰(𝔡) ≤ h¹(𝔤)`** if `𝔡 ⊗ 𝔤 = K`. -/
theorem finrank_ker_le_of_isProd {𝔤 𝔡 : FrameSystem X ℂ} {T : Finset X.S}
    (h : IsProd 𝔡 𝔤 (canAt X T)) (hf : 𝔤.IsFinite) :
    finrank ℂ (LinearMap.ker 𝔡.D) ≤ finrank ℂ (𝔤.frm ⧸ LinearMap.range 𝔤.D) := by
  have : FiniteDimensional ℂ (𝔤.frm ⧸ LinearMap.range 𝔤.D) := hf.2
  let An : Submodule ℂ (Dual ℂ 𝔤.frm) := (LinearMap.range 𝔤.D).dualAnnihilator
  have : FiniteDimensional ℂ An :=
    Module.Finite.equiv (LinearMap.range 𝔤.D).dualQuotEquivDualAnnihilator
  have hAn : finrank ℂ An = finrank ℂ (𝔤.frm ⧸ LinearMap.range 𝔤.D) := by
    rw [← (LinearMap.range 𝔤.D).dualQuotEquivDualAnnihilator.finrank_eq, Subspace.dual_finrank_eq]
  let Ψ : LinearMap.ker 𝔡.D →ₗ[ℂ] (𝔤.frm →ₗ[ℂ] ℂ) :=
    (h.mulFrm.compr₂ (intAt T)).comp (LinearMap.ker 𝔡.D).subtype
  have h1 : ∀ a, Ψ a ∈ An := by
    intro a
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨η, rfl⟩
    change intAt T (h.mulFrm a.1 (𝔤.D η)) = 0
    rw [h.mulFrm_D a.2, intAt_D]
  rw [← hAn]
  refine LinearMap.finrank_le_finrank_of_injective (f := Ψ.codRestrict An h1) ?_
  refine (injective_iff_map_eq_zero _).2 fun a ha => Subtype.ext ?_
  exact eq_zero_of_int h a.1 fun θ => LinearMap.congr_fun (congrArg Subtype.val ha) θ

/-- **Duality**: `h¹(𝔤) = h⁰(K ⊗ 𝔤*)`. -/
theorem finrank_coker_eq (𝔤 : FrameSystem X ℂ) (hT : ∀ x : X.S, ∃ p ∈ 𝔤.T, p ∈ connectedComponent x)
    (hf : 𝔤.IsFinite) (hO : (constSys X ℂ 𝔤.T).IsFinite) (hd : (dualSys 𝔤).IsFinite) :
    finrank ℂ (𝔤.frm ⧸ LinearMap.range 𝔤.D) = finrank ℂ (LinearMap.ker (dualSys 𝔤).D) :=
  le_antisymm (finrank_coker_le 𝔤 hT hf hO hd) (finrank_ker_le_of_isProd (isProd_dual 𝔤).symm hf)

/-! ## 2. The functions -/

variable (X) in
/-- The functions on `S`. -/
abbrev funSys : FrameSystem X ℂ := constSys X ℂ ∅

lemma mem_funSys {f : X.S → ℂ} : f ∈ (funSys X).sec ↔ ∀ y, SmoothNear f y := by
  constructor
  · intro h y
    obtain ⟨k, hk, h1⟩ := h.2 y
    refine hk.congr_near ?_
    filter_upwards [h1] with z h2 using (h2 (Finset.notMem_empty z)).symm
  · exact fun h => ⟨fun z hz => absurd hz (Finset.notMem_empty z),
      fun y => ⟨f, h y, Eventually.of_forall fun _ _ => rfl⟩⟩

lemma funSys_dfun (f : X.S → ℂ) (z : X.S) : (funSys X).dfun f z = dbarS f z := by
  refine (if_neg (Finset.notMem_empty z)).trans ?_
  change dbarS (fun x => Ring.inverse (1 : ℂ →L[ℂ] ℂ) (f x)) z = _
  rw [Ring.inverse_one]; rfl

/-- The kernel of `∂̄` on functions: the locally constant functions. -/
lemma finrank_ker_const :
    finrank ℂ (LinearMap.ker (funSys X).D) = Nat.card (ConnectedComponents X.S) := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  let _ := Fintype.ofFinite (ConnectedComponents X.S)
  let e : (ConnectedComponents X.S → ℂ) →ₗ[ℂ] LinearMap.ker (funSys X).D :=
    { toFun := fun g => ⟨⟨fun z => g (ConnectedComponents.mk z), mem_funSys.2 fun y => by
          refine (SmoothNear.const (g (ConnectedComponents.mk y))).congr_near ?_
          filter_upwards [(isClopen_component (X := X) y).isOpen.mem_nhds mem_connectedComponent]
            with z hz
          rw [ConnectedComponents.coe_eq_coe'.2 hz]⟩, by
        refine Subtype.ext (funext fun y => ?_)
        change (funSys X).dfun _ y = 0
        rw [funSys_dfun]
        refine dbarS_of_hol ((HolAtW.const (g (ConnectedComponents.mk y))).congr ?_)
        filter_upwards [(isClopen_component (X := X) y).isOpen.mem_nhds mem_connectedComponent]
          with z hz
        rw [ConnectedComponents.coe_eq_coe'.2 hz]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Bijective e := by
    constructor
    · intro g g' h
      funext c
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
      exact congrFun (congrArg (fun f => f.1.1) h) z
    · intro f
      have hhol : ∀ y, HolAtW f.1.1 y := fun y => by
        obtain ⟨h, h1, h2⟩ := FrameSystem.hol_germ f.1.2 (congrArg Subtype.val f.2) y
        refine h1.congr ?_
        filter_upwards [h2] with z h3 using (h3 (Finset.notMem_empty z)).symm
      have hc : ∀ z z', z ∈ connectedComponent z' → f.1.1 z = f.1.1 z' := fun z z' hz =>
        hol_const_on_component (fun y _ => ⟨ctr y, ctr_hol y, mem_ctr y,
          (holAtW_iff (ctr_hol y) (mem_ctr y)).1 (hhol y)⟩) z hz
      refine ⟨fun c => f.1.1 c.out, Subtype.ext (Subtype.ext (funext fun z => ?_))⟩
      refine hc _ _ ?_
      exact ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq' _)
  rw [← (LinearEquiv.ofBijective e he).finrank_eq, finrank_pi_fintype]
  simp

/-! ## 3. Holomorphic forms with exact real part -/

/-- The differential of a holomorphic function. -/
lemma areaMD_hol {f : X.S → ℂ} {y z : X.S} (hz : z ∈ (ctr y).source) (hf : HolAtW f z) (v : E2) :
    X.areaMD f z v =
      deriv (fun w => f ((ctr y).symm w)) (ctr y z) * coDeriv (ctr y) z * X.areaMD (ctr z) z v := by
  have h1 := (holAtW_iff (ctr_hol y) hz).1 hf
  have h2 := h1.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [areaMD_comp_chart (ctr_hol y) hz h2.differentiableAt, ContinuousLinearMap.comp_apply,
    areaMD_eq (ctr_hol y) hz, h2.fderiv]
  change coDeriv (ctr y) z * X.areaMD (ctr z) z v * deriv _ _ = _
  ring

lemma areaMD_ctr_surjective (z : X.S) (u : ℂ) : ∃ v, X.areaMD (ctr z) z v = u := by
  have hinj : Injective (X.areaMD (ctr z) z) := (injective_iff_map_eq_zero _).2 fun v hv => by
    by_contra h
    exact areaMD_ctr_ne_zero z h hv
  have h : finrank ℝ E2 = finrank ℝ ℂ := by simp [E2]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h
    (f := (X.areaMD (ctr z) z : E2 →ₗ[ℝ] ℂ))).1 hinj u

/-- If `dG = Re(a dw)` then `∂̄G = ā/2`. -/
lemma dbarS_of_re {a : X.S → ℂ} {G : X.S → ℝ} {z : X.S} (hG : SmoothNear G z)
    (h : differential G z = reForm a z) :
    dbarS (fun x => (G x : ℂ)) z = (1 / 2 : ℝ) • (starRingEnd ℂ) (a z) := by
  have hG' : SmoothNear (fun x => (G x : ℂ)) z :=
    hG.comp_contDiff (T := fun t : ℝ => (t : ℂ)) Complex.ofRealCLM.contDiff
  have h1 := hG'.differentiableAt (ctr_hol z) (mem_ctr z)
  have h2 := areaMD_comp_chart (g := fun x => (G x : ℂ)) (ctr_hol z) (mem_ctr z) h1
  have h3 : ∀ u : ℂ, fderiv ℝ (fun w => ((G ((ctr z).symm w) : ℝ) : ℂ)) (ctr z z) u =
      ((a z * u).re : ℂ) := by
    intro u
    obtain ⟨v, hv⟩ := areaMD_ctr_surjective z u
    have h4 := congrArg (fun L : E2 →L[ℝ] ℂ => L v) h2
    rw [← hv]
    refine h4.symm.trans ?_
    have h5 := congrArg (fun L : E2 →L[ℝ] ℝ => L v) h
    have h6 := congrArg (fun L : E2 →L[ℝ] ℝ => L v) (differential_part hG' Complex.reCLM)
    have h7 := congrArg (fun L : E2 →L[ℝ] ℝ => L v) (differential_part hG' Complex.imCLM)
    change _ = (X.areaMD (fun x => (G x : ℂ)) z v).re at h6
    change _ = (X.areaMD (fun x => (G x : ℂ)) z v).im at h7
    have h8 : (fun x : X.S => Complex.imCLM ((G x : ℝ) : ℂ)) = fun _ => (0 : ℝ) := by
      funext x; exact Complex.ofReal_im (G x)
    have h9 : (fun x : X.S => Complex.reCLM ((G x : ℝ) : ℂ)) = G := by
      funext x; exact Complex.ofReal_re (G x)
    rw [h8] at h7
    rw [h9] at h6
    have h10 : differential (X := X) (fun _ => (0 : ℝ)) z = 0 := mfderiv_const
    rw [h10] at h7
    apply Complex.ext
    · rw [← h6, Complex.ofReal_re]; exact h5
    · rw [← h7, Complex.ofReal_im]; rfl
  rw [ctr_self] at h3
  rw [dbarS, dbarW_eq, h3, h3]
  congr 1
  apply Complex.ext <;> simp

/-- **A holomorphic `1`-form whose real part has a primitive on `S` is zero.** -/
theorem eq_zero_of_re_exact {a : (canSys X).sec} (ha : (canSys X).D a = 0) {G : X.S → ℝ}
    (hG : ∀ z, SmoothNear G z) (h : ∀ z, differential G z = reForm a.1 z) : a = 0 := by
  have hG' : (fun x => (G x : ℂ)) ∈ (funSys X).sec := mem_funSys.2 fun z =>
    (hG z).comp_contDiff (T := fun t : ℝ => (t : ℂ)) Complex.ofRealCLM.contDiff
  have hp : IsProd (canSys X) (funSys X) (canSys X) := (isProd_const (canSys X)).symm
  have h1 := hp.mulFrm_D ha ⟨_, hG'⟩
  have h2 : ∀ z, (hp.mulFrm a ((funSys X).D ⟨_, hG'⟩)).1 z =
      ((1 / 2 * Complex.normSq (a.1 z) : ℝ) : ℂ) := by
    intro z
    change a.1 z * (funSys X).dfun _ z = _
    rw [funSys_dfun, dbarS_of_re (hG z) (h z), Complex.real_smul, mul_left_comm, Complex.mul_conj]
    push_cast; ring
  by_contra hne
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, a.1 z₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (Subtype.ext (funext hcon))
  have h3 := surfInt_pos (hp.mulFrm a ((funSys X).D ⟨_, hG'⟩)) (fun z => by
    rw [h2, Complex.ofReal_re]
    exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)) (z₀ := z₀) (by
    rw [h2, Complex.ofReal_re]
    exact mul_pos (by norm_num) (Complex.normSq_pos.2 hz₀))
  rw [h1, surfInt_D] at h3
  exact lt_irrefl _ h3

/-! ## 4. Comparison with the first cohomology -/

lemma SmoothCocycle.near {F : X.S → X.S → ℝ} (hF : SmoothCocycle F) (y : X.S) :
    SmoothNear (F y) y := by
  filter_upwards [hF.1 y] with z hz
  exact (smooth_of_lift hF hz).1

lemma finrank_real (V : Type*) [AddCommGroup V] [Module ℂ V] : finrank ℝ V = 2 * finrank ℂ V := by
  rw [← Module.finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex]

/-- **`2 h⁰(K) ≤ dim H¹(S)`.** -/
theorem two_mul_ker_can_le :
    2 * finrank ℂ (LinearMap.ker (canSys X).D) ≤ finrank ℝ (FirstCohomology X) := by
  let V : Submodule ℝ (smoothCocycles X × LinearMap.ker (canSys X).D) :=
    { carrier := {x | ∀ z, formOf x.1.1.1 z = reForm x.2.1.1 z}
      zero_mem' := fun z => by
        have h1 : formOf (0 : smoothCocycles X).1.1 z = 0 := by
          have := formOf_smul (0 : smoothCocycles X).2 0 z
          rw [zero_smul] at this
          exact this.trans (zero_smul ℝ _)
        rw [show ((0 : smoothCocycles X × LinearMap.ker (canSys X).D)).1 = 0 from rfl, h1]
        ext v
        change (0 : ℝ) = ((0 : ℂ) * _).re
        rw [zero_mul, Complex.zero_re]
      add_mem' := fun {x x'} h h' z => by
        refine (formOf_add x.1.2 x'.1.2 z).trans ?_
        rw [h z, h' z]
        ext v
        change (_ * _ : ℂ).re + (_ * _ : ℂ).re = ((x.2.1.1 z + x'.2.1.1 z) * _ : ℂ).re
        rw [add_mul, Complex.add_re]
      smul_mem' := fun c x h z => by
        refine (formOf_smul x.1.2 c z).trans ?_
        rw [h z]
        ext v
        change c * (_ * _ : ℂ).re = ((c • x.2.1.1 z) * _ : ℂ).re
        rw [Complex.real_smul, mul_assoc, Complex.re_ofReal_mul] }
  let f : V →ₗ[ℝ] LinearMap.ker (canSys X).D := (LinearMap.snd ℝ _ _).comp V.subtype
  let g : V →ₗ[ℝ] FirstCohomology X :=
    (exactIn X).mkQ.comp ((smoothCocycles X).subtype.comp ((LinearMap.fst ℝ _ _).comp V.subtype))
  have hf : Surjective f := by
    intro a
    have h1 : ∀ z, PrimAt (reForm a.1.1) (fun _ => 0) z := fun z =>
      (primAt_reForm a.1.2 z).congr EventuallyEq.rfl (by
        have h2 : (canSys X).dfun a.1.1 z = 0 := congrFun (congrArg Subtype.val a.2) z
        rw [h2, Complex.zero_im, mul_zero, zero_smul])
    obtain ⟨F, hF, h2⟩ := exists_smoothCocycle h1
    exact ⟨⟨(⟨⟨F, hF.1⟩, hF⟩, a), fun z => congrFun h2 z⟩, rfl⟩
  have hg : ∀ x, g x = 0 → f x = 0 := by
    intro x hx
    obtain ⟨G, hG⟩ := mem_exactIn.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
    have h1 := fun z => smooth_of_lift x.1.1.2 (hG z)
    exact Subtype.ext (eq_zero_of_re_exact x.1.2.2 (G := G)
      (fun z => Eventually.of_forall fun y => (h1 y).1) fun z => (h1 z).2.trans (x.2 z))
  have h := (finrank_le_of_ker hf hg).2
  rwa [finrank_real] at h

lemma smoothNear_ofReal {G : X.S → ℝ} {y : X.S} (h : SmoothNear G y) :
    SmoothNear (fun x => (G x : ℂ)) y :=
  h.comp_contDiff (T := fun t : ℝ => (t : ℂ)) Complex.ofRealCLM.contDiff

lemma dbarS_shift {f f' : X.S → ℂ} {z : X.S} {c : ℂ} (hf : SmoothNear f z)
    (h : ∀ᶠ x in 𝓝 z, f' x = f x + c) : dbarS f' z = dbarS f z := by
  rw [dbarS_congr h, dbarS_add hf (SmoothNear.const c), dbarS_of_hol (HolAtW.const c), add_zero]

lemma dbarCocycle_mem {F : X.S → X.S → ℝ} (hF : SmoothCocycle F) :
    (fun z => dbarS (fun x => (F z x : ℂ)) z) ∈ (funSys X).frm := by
  refine ⟨fun z hz => absurd hz (Finset.notMem_empty z), fun y => ?_⟩
  have h1 := smoothNear_ofReal (hF.near y)
  refine ⟨_, smoothNear_surfaceDbar (ctr_hol y) (mem_ctr y) h1, ?_⟩
  filter_upwards [hF.1 y, h1.eventually_near, eventually_mem_ctr y] with z h2 h3 h4 _
  have h6 : dbarS (fun x => (F y x : ℂ)) z = dbarS (fun x => (F z x : ℂ)) z := by
    refine dbarS_shift (c := ((F y z - F z z : ℝ) : ℂ)) (smoothNear_ofReal (hF.near z)) ?_
    filter_upwards [h2] with x hx
    rw [← Complex.ofReal_add]
    congr 1; linarith
  rw [← h6, dbarS_eq_surfaceDbar (ctr_hol y) h4 h3]; rfl

/-- The form `∂̄F`. -/
def dbarCocycle : smoothCocycles X →ₗ[ℝ] (funSys X).frm where
  toFun F := ⟨_, dbarCocycle_mem F.2⟩
  map_add' F F' := by
    refine Subtype.ext (funext fun z => ?_)
    change dbarS (fun x => ((F.1.1 z x + F'.1.1 z x : ℝ) : ℂ)) z =
      dbarS (fun x => (F.1.1 z x : ℂ)) z + dbarS (fun x => (F'.1.1 z x : ℂ)) z
    rw [← dbarS_add (smoothNear_ofReal (F.2.near z)) (smoothNear_ofReal (F'.2.near z))]
    exact dbarS_congr (Eventually.of_forall fun x => Complex.ofReal_add _ _)
  map_smul' c F := by
    refine Subtype.ext (funext fun z => ?_)
    change dbarS (fun x => ((c * F.1.1 z x : ℝ) : ℂ)) z = c • dbarS (fun x => (F.1.1 z x : ℂ)) z
    rw [← Complex.coe_smul, ← dbarS_const_smul (c : ℂ) (smoothNear_ofReal (F.2.near z))]
    exact dbarS_congr (Eventually.of_forall fun x => Complex.ofReal_mul _ _)

lemma dbarCocycle_val (F : smoothCocycles X) (z : X.S) :
    (dbarCocycle F).1 z = dbarS (fun x => (F.1.1 z x : ℂ)) z := rfl

/-- **If `∂̄F = ∂̄f` for a function `f` on `S` then `F` has a primitive on `S`.** -/
theorem exact_of_dbarCocycle {F : smoothCocycles X} {f : (funSys X).sec}
    (h : dbarCocycle F = (funSys X).D f) : ∃ G : X.S → ℝ, P1utLift F.1.1 id G := by
  have hf := mem_funSys.1 f.2
  have hF : ∀ y, SmoothNear (fun x => (F.1.1 y x : ℂ)) y := fun y =>
    smoothNear_ofReal (F.2.near y)
  let H : X.S → X.S → ℂ := fun y x => (F.1.1 y x : ℂ) - f.1 x
  have hHs : ∀ y, SmoothNear (H y) y := fun y => (hF y).sub (hf y)
  have hHz : ∀ y, ∀ᶠ z in 𝓝 y, ∀ᶠ x in 𝓝 z, H y x = H z x + ((F.1.1 y z - F.1.1 z z : ℝ) : ℂ) := by
    intro y
    filter_upwards [F.1.2 y] with z h1
    filter_upwards [h1] with x h2
    have h3 : F.1.1 y x = F.1.1 z x + (F.1.1 y z - F.1.1 z z) := by linarith
    change (F.1.1 y x : ℂ) - f.1 x = (F.1.1 z x : ℂ) - f.1 x + _
    rw [h3]; push_cast; ring
  have hd0 : ∀ y, dbarS (H y) y = 0 := by
    intro y
    have h1 := congrFun (congrArg Subtype.val h) y
    rw [dbarCocycle_val, FrameSystem.D_val, funSys_dfun] at h1
    rw [dbarS_sub (hF y) (hf y), h1, sub_self]
  have hH : ∀ y, HolAtW (H y) y := by
    intro y
    refine holAtW_of_dbar_zero' (ctr_hol y) (mem_ctr y) (hHs y) (mem_nhdsWithin_of_mem_nhds ?_)
    filter_upwards [hHz y, eventually_mem_ctr y, (hHs y).eventually_near] with z h1 h2 h3
    have h4 := (dbarS_shift (hHs z) h1).trans (hd0 z)
    rw [dbarS_eq_surfaceDbar (ctr_hol y) h2 h3] at h4
    exact (smul_eq_zero.1 h4).resolve_left (cf_ne_zero h2)
  -- the holomorphic form `d(F - f)`
  let a : X.S → ℂ := fun z => deriv (fun w => H z ((ctr z).symm w)) 0
  have ha1 : ∀ y, ∀ᶠ z in 𝓝 y, a z =
      coDeriv (ctr y) z * deriv (fun w => H y ((ctr y).symm w)) (ctr y z) := by
    intro y
    filter_upwards [hHz y, eventually_mem_ctr y, (hH y).eventually] with z h1 h2 h3
    have h4 := (holAtW_iff (ctr_hol y) h2).1 h3
    have h5 := analyticAt_trans (ctr_hol y) (ctr_hol z) h2 (mem_ctr z)
    rw [ctr_self] at h5
    have h6 : HasDerivAt (fun w => H y ((ctr y).symm (ctr y ((ctr z).symm w))))
        (deriv (fun w => H y ((ctr y).symm w)) (ctr y z) * coDeriv (ctr y) z) 0 :=
      HasDerivAt.comp (h₂ := fun w => H y ((ctr y).symm w)) (h := fun w => ctr y ((ctr z).symm w)) 0
        (by rw [ctr_symm_zero]; exact h4.differentiableAt.hasDerivAt) h5.differentiableAt.hasDerivAt
    rw [mul_comm, ← h6.deriv]
    have h10 := tendsto_symm (mem_ctr z)
    rw [ctr_self] at h10
    have h11 : (fun w => H y ((ctr y).symm (ctr y ((ctr z).symm w)))) =ᶠ[𝓝 0]
        fun w => H z ((ctr z).symm w) + ((F.1.1 y z - F.1.1 z z : ℝ) : ℂ) := by
      filter_upwards [h10.eventually h1, h10.eventually ((ctr y).open_source.mem_nhds h2)]
        with w h7 h8
      rw [(ctr y).left_inv h8, h7]
    rw [h11.deriv_eq, deriv_add_const]
  have hder : ∀ y, HolAtW (fun z => deriv (fun w => H y ((ctr y).symm w)) (ctr y z)) y := fun y =>
    FrameSystem.holAtW_comp_ctr (Q := deriv fun w => H y ((ctr y).symm w)) (mem_ctr y)
      (by rw [ctr_self]; exact (hH y).deriv)
  have ha : a ∈ (canSys X).sec := by
    refine ⟨fun z hz => absurd hz (Finset.notMem_empty z), fun y => ⟨_, (hder y).smoothNear, ?_⟩⟩
    filter_upwards [ha1 y] with z h1 _ using h1
  have hDa : (canSys X).D ⟨a, ha⟩ = 0 := by
    refine Subtype.ext (FrameSystem.dfun_eq_zero_of_hol (T' := ∅) subset_rfl ha fun y => ?_)
    exact ⟨_, hder y, (ha1 y).mono fun z h1 _ => h1⟩
  -- the imaginary part
  have hdH : ∀ z v, X.areaMD (H z) z v = a z * X.areaMD (ctr z) z v := by
    intro z v
    rw [areaMD_hol (mem_ctr z) (hH z) v, ctr_self, coDeriv_self, mul_one]
  have hIa : (canSys X).D (Complex.I • ⟨a, ha⟩) = 0 := by rw [map_smul, hDa, smul_zero]
  have h0 := eq_zero_of_re_exact hIa (G := fun x => Complex.imCLM (f.1 x))
    (fun z => (hf z).comp_contDiff Complex.imCLM.contDiff) fun z => by
      have h1 := differential_part (hHs z) Complex.imCLM
      have h2 := differential_part (hf z) (-Complex.imCLM)
      have h3 : (fun x => Complex.imCLM (H z x)) = fun x => (-Complex.imCLM) (f.1 x) := by
        funext x
        change ((F.1.1 z x : ℂ) - f.1 x).im = -(f.1 x).im
        rw [Complex.sub_im, Complex.ofReal_im, zero_sub]
      rw [h3, h2] at h1
      rw [differential_part (hf z)]
      ext v
      have h4 := congrArg (fun L : E2 →L[ℝ] ℝ => L v) h1
      change -(X.areaMD f.1 z v).im = (X.areaMD (H z) z v).im at h4
      rw [hdH] at h4
      change (X.areaMD f.1 z v).im = ((Complex.I * a z) * X.areaMD (ctr z) z v).re
      rw [mul_assoc, Complex.I_mul_re, ← h4, neg_neg]
  have ha0 : ∀ z, a z = 0 := fun z => by
    have h1 : Complex.I * a z = 0 := congrFun (congrArg Subtype.val h0) z
    exact (mul_eq_zero.1 h1).resolve_left Complex.I_ne_zero
  refine ⟨fun x => (f.1 x).re, fun y => ?_⟩
  have h1 := eventually_const_of_differential (f := fun x => Complex.reCLM (H y x)) (p := y) (by
    filter_upwards [hHs y, (hHs y).eventually_near, hHz y] with z h2 h3 h4
    refine ⟨(contMDiffAt_part h3 Complex.reCLM).self_of_nhds.mdifferentiableAt (by simp), ?_⟩
    have h5 : (fun x => Complex.reCLM (H y x)) =ᶠ[𝓝 z]
        fun x => Complex.reCLM (H z x) + (F.1.1 y z - F.1.1 z z) := by
      filter_upwards [h4] with x h6
      rw [h6, map_add]; rfl
    rw [differential_congr h5, differential_add_const, differential_part (hHs z)]
    ext v
    change (X.areaMD (H z) z v).re = 0
    rw [hdH, ha0, zero_mul, Complex.zero_re])
  filter_upwards [h1] with x h2
  change ((F.1.1 y x : ℂ) - f.1 x).re = ((F.1.1 y y : ℂ) - f.1 y).re at h2
  rw [Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at h2
  change (f.1 x).re - F.1.1 y x = (f.1 y).re - F.1.1 y y
  linarith

/-- **`dim H¹(S) ≤ 2 h¹(𝒪)`.** -/
theorem finrank_cohomology_le (hf : (funSys X).IsFinite) : finrank ℝ (FirstCohomology X) ≤
    2 * finrank ℂ ((funSys X).frm ⧸ LinearMap.range (funSys X).D) := by
  have : FiniteDimensional ℂ ((funSys X).frm ⧸ LinearMap.range (funSys X).D) := hf.2
  have : Module.Finite ℝ ((funSys X).frm ⧸ LinearMap.range (funSys X).D) :=
    Module.Finite.trans ℂ _
  have h := (finrank_le_of_ker (f := (exactIn X).mkQ.comp (smoothCocycles X).subtype)
    (g := ((LinearMap.range (funSys X).D).mkQ.restrictScalars ℝ).comp dbarCocycle) ?_ ?_).2
  · rwa [finrank_real] at h
  · intro c
    obtain ⟨F, rfl⟩ := (exactIn X).mkQ_surjective c
    obtain ⟨F', hF', u, hu⟩ := exists_smooth_representative F.2
    refine ⟨⟨⟨F', hF'.1⟩, hF'⟩, ?_⟩
    refine (Submodule.Quotient.eq _).2 (mem_exactIn.2 ⟨fun z => -u z, fun y => ?_⟩)
    refine Eventually.of_forall fun z => ?_
    change -u z - (F' y z - F.1 y z) = -u y - (F' y y - F.1 y y)
    rw [hu, hu]; ring
  · intro F hF
    obtain ⟨f, hf⟩ := (Submodule.Quotient.mk_eq_zero _).1 hF
    exact (Submodule.Quotient.mk_eq_zero _).2 (mem_exactIn.2 (exact_of_dbarCocycle hf.symm))

/-! ## 5. The indices -/

section Index

variable (hf : (funSys X).IsFinite)

include hf

/-- The four dimensions. -/
theorem canonical_dimensions :
    2 * finrank ℂ ((funSys X).frm ⧸ LinearMap.range (funSys X).D) = finrank ℝ (FirstCohomology X) ∧
      2 * finrank ℂ (LinearMap.ker (canSys X).D) = finrank ℝ (FirstCohomology X) ∧
      finrank ℂ ((canSys X).frm ⧸ LinearMap.range (canSys X).D) =
        Nat.card (ConnectedComponents X.S) := by
  obtain ⟨T, -, hT⟩ := exists_finset_meets X ∅
  have hO := (funSys X).enlarge_index (Finset.empty_subset T) hf
  have hO' : (constSys X ℂ T).IsFinite := hO.1
  obtain ⟨hK, -, -⟩ := can_tan_index hO'
  have hK' : (canAt X T).IsFinite := ((canSys X).enlarge_index (Finset.empty_subset T) hK).1
  have e1 := enlarge_finrank (funSys X) (Finset.empty_subset T)
  have e2 := enlarge_finrank (canSys X) (Finset.empty_subset T)
  have hg1 : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ T → (dualSys (constSys X ℂ T)).g y z = (canAt X T).g y z := by
    refine fun y => Eventually.of_forall fun z _ => ?_
    change coDeriv (ctr y) z • Ring.inverse (1 : ℂ →L[ℂ] ℂ) = _
    rw [Ring.inverse_one]; rfl
  have hg2 : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ T → (dualSys (canAt X T)).g y z = (constSys X ℂ T).g y z := by
    refine fun y => ?_
    filter_upwards [eventually_mem_ctr y] with z hz _
    have h1 := coDeriv_ne_zero (ctr_hol y) hz
    change coDeriv (ctr y) z • Ring.inverse (coDeriv (ctr y) z • (1 : ℂ →L[ℂ] ℂ)) = 1
    rw [inverse_smul_scalar h1 _ isUnit_one, Ring.inverse_one, smul_smul, mul_inv_cancel₀ h1,
      one_smul]
  have hd1 : (dualSys (constSys X ℂ T)).IsFinite := FrameSystem.finite_of_frames hK' rfl fun y =>
    ⟨fun _ => 1, HolAtW.const _, isUnit_one, (hg1 y).mono fun z h h' => by rw [h h', mul_one]⟩
  have hd2 : (dualSys (canAt X T)).IsFinite := FrameSystem.finite_of_frames hO' rfl fun y =>
    ⟨fun _ => 1, HolAtW.const _, isUnit_one, (hg2 y).mono fun z h h' => by rw [h h', mul_one]⟩
  have h1 := finrank_coker_eq (constSys X ℂ T) hT hO' hO' hd1
  have h2 := finrank_coker_eq (canAt X T) hT hK' hO' hd2
  rw [ker_finrank_eq_of_near (𝔤 := dualSys (constSys X ℂ T)) (𝔤' := canAt X T) rfl hg1] at h1
  rw [ker_finrank_eq_of_near (𝔤 := dualSys (canAt X T)) (𝔤' := constSys X ℂ T) rfl hg2] at h2
  have h3 : finrank ℂ ((funSys X).frm ⧸ LinearMap.range (funSys X).D) =
      finrank ℂ (LinearMap.ker (canSys X).D) := e1.2.symm.trans (h1.trans e2.1)
  have h4 : finrank ℂ ((canSys X).frm ⧸ LinearMap.range (canSys X).D) =
      finrank ℂ (LinearMap.ker (funSys X).D) := e2.2.symm.trans (h2.trans e1.1)
  have h5 := two_mul_ker_can_le (X := X)
  have h6 := finrank_cohomology_le hf
  rw [finrank_ker_const] at h4
  refine ⟨by omega, by omega, h4⟩

/-- **`ind 𝒪 = 1 + #D - g_a`.** -/
theorem index_functions : (funSys X).index = 1 + X.nodes.ncard - X.arithGenus := by
  have h1 := canonical_dimensions hf
  have h2 := two_mul_arithGenus X
  have h3 := index_eq_sub (funSys X)
  rw [finrank_ker_const] at h3
  omega

/-- **`ind K = -ind 𝒪`.** -/
theorem index_canonical : (canSys X).IsFinite ∧ (canSys X).index = -(funSys X).index := by
  have h1 := canonical_dimensions hf
  have h3 := index_eq_sub (funSys X)
  have h4 := index_eq_sub (canSys X)
  rw [finrank_ker_const] at h3
  exact ⟨(can_tan_index hf).1, by omega⟩

/-- **`ind TS = 3 ind 𝒪`.** -/
theorem index_tangent : (tanSys X).IsFinite ∧ (tanSys X).index = 3 * (funSys X).index := by
  obtain ⟨-, h1, d, h2, h3⟩ := can_tan_index hf
  have h4 := (index_canonical hf).2
  have h5 : (canSys X).index = (funSys X).index + d := h2
  have h6 : (tanSys X).index = (funSys X).index - d := h3
  exact ⟨h1, by omega⟩

end Index

/-! ## 6. Functions with values in a vector space -/

section Vector

variable {K : Type*} [Field K] {A B ι : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B]
  [Module K B] [Fintype ι]

/-- The map `D` on every coordinate. -/
lemma linIndex_compLeft (D : A →ₗ[K] B) (hD : HasFiniteIndex D) :
    HasFiniteIndex (D.compLeft ι) ∧ linIndex (D.compLeft ι) = Fintype.card ι * linIndex D := by
  classical
  obtain ⟨h1, h2⟩ := hD
  let e1 : LinearMap.ker (D.compLeft ι) ≃ₗ[K] (ι → LinearMap.ker D) :=
    { toFun := fun x i => ⟨x.1 i, congrFun (LinearMap.mem_ker.1 x.2) i⟩
      invFun := fun y => ⟨fun i => (y i).1, funext fun i => (y i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hr : LinearMap.range (D.compLeft ι) =
      Submodule.pi univ fun _ : ι => LinearMap.range D := by
    ext v
    constructor
    · rintro ⟨a, rfl⟩ i _
      exact ⟨a i, rfl⟩
    · intro hv
      choose a ha using fun i => hv i (mem_univ i)
      exact ⟨a, funext ha⟩
  let e2 : ((ι → B) ⧸ LinearMap.range (D.compLeft ι)) ≃ₗ[K] (ι → B ⧸ LinearMap.range D) :=
    (Submodule.quotEquivOfEq _ _ hr).trans (Submodule.quotientPi fun _ : ι => LinearMap.range D)
  refine ⟨⟨Module.Finite.equiv e1.symm, Module.Finite.equiv e2.symm⟩, ?_⟩
  rw [linIndex, linIndex, e1.finrank_eq, e2.finrank_eq, finrank_pi_fintype, finrank_pi_fintype,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- Conversely, if one coordinate exists. -/
lemma finite_of_compLeft (D : A →ₗ[K] B) (i : ι) (hD : HasFiniteIndex (D.compLeft ι)) :
    HasFiniteIndex D := by
  classical
  obtain ⟨h1, h2⟩ := hD
  constructor
  · let e : LinearMap.ker D →ₗ[K] LinearMap.ker (D.compLeft ι) :=
      { toFun := fun a => ⟨fun _ => a.1, funext fun _ => a.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.of_injective e fun a b h => Subtype.ext (congrFun (congrArg Subtype.val h) i)
  · let e : ((ι → B) ⧸ LinearMap.range (D.compLeft ι)) →ₗ[K] B ⧸ LinearMap.range D :=
      Submodule.mapQ _ _ (LinearMap.proj i) (by rintro _ ⟨a, rfl⟩; exact ⟨a i, rfl⟩)
    refine Module.Finite.of_surjective e fun c => ?_
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact ⟨Submodule.Quotient.mk fun _ => b, rfl⟩

end Vector

section VectorSystem

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  [FiniteDimensional ℂ W]

lemma constSys_dfun {T : Finset X.S} {η : X.S → W} {z : X.S} (hz : z ∉ T) :
    (constSys X W T).dfun η z = dbarS η z := by
  refine (if_neg hz).trans ?_
  change dbarS (fun x => Ring.inverse (1 : W →L[ℂ] W) (η x)) z = _
  rw [Ring.inverse_one]; rfl

/-- Linear maps between the sections of the trivial bundles. -/
lemma mapConst_sec {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] [CompleteSpace V'] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ V'] {T : Finset X.S}
    (L : V →L[ℂ] V') {η : X.S → V} (h : η ∈ (constSys X V T).sec) :
    (fun z => L (η z)) ∈ (constSys X V' T).sec := by
  refine ⟨fun z hz => by beta_reduce; rw [h.1 z hz, map_zero], fun y => ?_⟩
  obtain ⟨f, hf, h1⟩ := h.2 y
  exact ⟨fun z => L (f z), hf.comp_contDiff (L.restrictScalars ℝ).contDiff,
    h1.mono fun z h2 hz => congrArg L (h2 hz)⟩

lemma mapConst_frm {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] [CompleteSpace V'] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ V'] {T : Finset X.S}
    (L : V →L[ℂ] V') {η : X.S → V} (h : η ∈ (constSys X V T).frm) :
    (fun z => L (η z)) ∈ (constSys X V' T).frm := by
  refine ⟨fun z hz => by beta_reduce; rw [h.1 z hz, map_zero], fun y => ?_⟩
  obtain ⟨f, hf, h1⟩ := h.2 y
  exact ⟨fun z => L (f z), hf.comp_contDiff (L.restrictScalars ℝ).contDiff,
    h1.mono fun z h2 hz => (congrArg L (h2 hz)).trans (map_smul L _ _)⟩

lemma mapConst_dfun {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] [CompleteSpace V'] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ V'] {T : Finset X.S}
    (L : V →L[ℂ] V') {η : X.S → V} (h : η ∈ (constSys X V T).sec) (z : X.S) :
    (constSys X V' T).dfun (fun z => L (η z)) z = L ((constSys X V T).dfun η z) := by
  by_cases hz : z ∈ T
  · rw [FrameSystem.dfun_of_mem hz, FrameSystem.dfun_of_mem hz, map_zero]
  rw [constSys_dfun hz, constSys_dfun hz]
  obtain ⟨f, hf, h1⟩ := h.2 z
  have h2 : η =ᶠ[𝓝 z] f := by
    filter_upwards [h1, eventually_notMem_finset hz] with x h3 h4 using h3 h4
  rw [dbarS_congr h2]
  exact (dbarS_congr (h2.mono fun x hx => congrArg L hx)).trans
    (dbarS_clm_apply (M := fun _ => L) (HolAtW.const L) hf)

/-- **The index of the trivial bundle with fibre `W`.** -/
theorem constSys_index (T : Finset X.S) : ((funSys X).IsFinite → (constSys X W T).IsFinite ∧
      (constSys X W T).index = finrank ℂ W * (funSys X).index) ∧
    (0 < finrank ℂ W → (constSys X W T).IsFinite → (funSys X).IsFinite) := by
  classical
  let b := finBasis ℂ W
  let co : Fin (finrank ℂ W) → W →L[ℂ] ℂ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  let in' : Fin (finrank ℂ W) → ℂ →L[ℂ] W := fun i =>
    (ContinuousLinearMap.id ℂ ℂ).smulRight (b i)
  have h1 : ∀ v : W, ∑ i, in' i (co i v) = v := fun v => b.sum_repr v
  have h2 : ∀ (c : Fin (finrank ℂ W) → ℂ) j, co j (∑ i, in' i (c i)) = c j := by
    intro c j
    change b.repr (∑ i, c i • b i) j = c j
    exact congrFun (b.repr_sum_self c) j
  have hsum : ∀ (p : Submodule ℂ (X.S → W)) (v : Fin (finrank ℂ W) → X.S → W), (∀ i, v i ∈ p) →
      (fun z => ∑ i, v i z) ∈ p := by
    intro p v hv
    have : (fun z => ∑ i, v i z) = ∑ i, v i := funext fun z => (Finset.sum_apply z _ _).symm
    rw [this]; exact Submodule.sum_mem _ fun i _ => hv i
  let i : (Fin (finrank ℂ W) → (constSys X ℂ T).sec) ≃ₗ[ℂ] (constSys X W T).sec :=
    { toFun := fun v => ⟨fun z => ∑ i, in' i ((v i).1 z),
        hsum _ (fun i z => in' i ((v i).1 z)) fun i => mapConst_sec (in' i) (v i).2⟩
      invFun := fun η j => ⟨fun z => co j (η.1 z), mapConst_sec (co j) η.2⟩
      map_add' := fun v w => Subtype.ext (funext fun z => by
        change ∑ i, in' i ((v i).1 z + (w i).1 z) = ∑ i, in' i ((v i).1 z) + ∑ i, in' i ((w i).1 z)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => map_add _ _ _)
      map_smul' := fun c v => Subtype.ext (funext fun z => by
        change ∑ i, in' i (c • (v i).1 z) = c • ∑ i, in' i ((v i).1 z)
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul _ _ _)
      left_inv := fun v => funext fun j => Subtype.ext (funext fun z => h2 (fun i => (v i).1 z) j)
      right_inv := fun η => Subtype.ext (funext fun z => h1 (η.1 z)) }
  let j : (Fin (finrank ℂ W) → (constSys X ℂ T).frm) ≃ₗ[ℂ] (constSys X W T).frm :=
    { toFun := fun v => ⟨fun z => ∑ i, in' i ((v i).1 z),
        hsum _ (fun i z => in' i ((v i).1 z)) fun i => mapConst_frm (in' i) (v i).2⟩
      invFun := fun η j => ⟨fun z => co j (η.1 z), mapConst_frm (co j) η.2⟩
      map_add' := fun v w => Subtype.ext (funext fun z => by
        change ∑ i, in' i ((v i).1 z + (w i).1 z) = ∑ i, in' i ((v i).1 z) + ∑ i, in' i ((w i).1 z)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => map_add _ _ _)
      map_smul' := fun c v => Subtype.ext (funext fun z => by
        change ∑ i, in' i (c • (v i).1 z) = c • ∑ i, in' i ((v i).1 z)
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul _ _ _)
      left_inv := fun v => funext fun j => Subtype.ext (funext fun z => h2 (fun i => (v i).1 z) j)
      right_inv := fun η => Subtype.ext (funext fun z => h1 (η.1 z)) }
  have hij : ∀ η, j.symm ((constSys X W T).D η) =
      (constSys X ℂ T).D.compLeft (Fin (finrank ℂ W)) (i.symm η) := fun η =>
    funext fun k => Subtype.ext (funext fun z => (mapConst_dfun (co k) η.2 z).symm)
  have hij' : ∀ v, (constSys X W T).D (i v) =
      j ((constSys X ℂ T).D.compLeft (Fin (finrank ℂ W)) v) := fun v => by
    rw [← LinearEquiv.symm_apply_eq, hij, i.symm_apply_apply]
  have hT := (funSys X).enlarge_finite_iff (Finset.empty_subset T)
  constructor
  · intro hf
    obtain ⟨h3, h4⟩ := linIndex_compLeft (ι := Fin (finrank ℂ W)) (constSys X ℂ T).D (hT.2 hf)
    obtain ⟨h5, h6⟩ := hasFiniteIndex_conj i j hij' h3
    refine ⟨h5, h6.trans (h4.trans ?_)⟩
    rw [Fintype.card_fin]
    congr 1
    exact ((funSys X).enlarge_index (Finset.empty_subset T) hf).2
  · intro hn hf
    have h3 := (hasFiniteIndex_conj i.symm j.symm (fun η => (hij η).symm) hf).1
    exact hT.1 (finite_of_compLeft _ ⟨0, hn⟩ h3)

end VectorSystem

end GWMemoir.General
