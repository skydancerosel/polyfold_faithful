import GWMemoir.General.IndexNoPole

/-!
# Duality for line bundles on a closed surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11): the
duality used in the index formula.  For a holomorphic line bundle `𝔤` over the closed surface `S`,
every linear functional on the smooth `(0,1)`-forms which vanishes on the image of `D` is
`θ ↦ ∫ h θ` for a holomorphic section `h` of `K ⊗ 𝔤*`.  The functional is compared, after
multiplication by functions with a pole of large order at a point `p`, with the integrals of the
sections of `K ⊗ 𝔤*` with such poles; both spaces grow like the order, and so does the space of
functionals, so that `ℓ(f θ) = ∫ ω θ` for some `f ≠ 0` and `ω`.

* `eq_zero_of_int`: a section with `∫ ω θ = 0` for all `θ` is zero.
* **`exists_multiplier`**: the pair `f`, `ω`.
* **`exists_representing_on`**: the section `h` on one component.
* **`exists_representing`**: the section `h` on `S`.
* **`finrank_coker_le`**: `h¹(𝔤) ≤ h⁰(K ⊗ 𝔤*)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Polyfold

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. The pairing is not degenerate -/

lemma eq_zero_of_int {𝔟 𝔡 : FrameSystem X ℂ} {T : Finset X.S} (h : IsProd 𝔡 𝔟 (canAt X T))
    (om : 𝔡.sec) (h0 : ∀ θ, intAt T (h.mulFrm om θ) = 0) : om = 0 := by
  by_contra hne
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, om.1 z₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (Subtype.ext (funext hcon))
  have hTd : 𝔡.T = T := h.left
  have hTb : 𝔟.T = T := h.right
  have hz₀T : z₀ ∉ T := fun hz => hz₀ (om.2.1 z₀ (hTd ▸ hz))
  obtain ⟨f, hf, h1⟩ := om.2.2 z₀
  have hf' : SmoothNear (fun x => (starRingEnd ℂ) (f x)) z₀ :=
    hf.comp_contDiff (T := starRingEnd ℂ) Complex.conjCLE.contDiff
  have hP : ∀ᶠ z in 𝓝 z₀, z ∉ T ∧ om.1 z = 𝔡.g z₀ z (f z) ∧
      𝔡.g z₀ z * 𝔟.g z₀ z = (canAt X T).g z₀ z ∧
      𝔟.FrmAt (fun x => cf z₀ x • 𝔟.g z₀ x ((starRingEnd ℂ) (f x))) z := by
    filter_upwards [eventually_notMem_finset hz₀T, h1, h.eq z₀, 𝔟.frmAt_transfer z₀,
      hf'.eventually_near] with z h2 h3 h4 h5 h6
    exact ⟨h2, h3 (hTd ▸ h2), h4 h2, h5 (hTb.symm ▸ h2) _ h6⟩
  obtain ⟨O, hO, hOo, hzO⟩ := mem_nhds_iff.1 hP
  obtain ⟨χ, h2, h3, h4⟩ := exists_cut (X := X) isClosed_singleton hOo (singleton_subset_iff.2 hzO)
  have h5 : ∀ z ∉ tsupport χ, χ z ^ 2 = 0 := fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz]; norm_num
  have hθ := FrameSystem.cut_frm (𝔤 := 𝔟) (χ := fun z => χ z ^ 2)
    (η := fun x => cf z₀ x • 𝔟.g z₀ x ((starRingEnd ℂ) (f x)))
    (fun z => Eventually.of_forall fun x => (h2 x).pow 2) (isClosed_tsupport χ) h5
    fun z hz => (hO (h4 hz)).2.2.2
  have h6 : ∀ z, (h.mulFrm om ⟨_, hθ⟩).1 z =
      ((χ z ^ 2 * (Complex.normSq (coDeriv (ctr z₀) z) * Complex.normSq (f z)) : ℝ) : ℂ) := by
    intro z
    change om.1 z * FrameSystem.cutOff 𝔟.T _ z = _
    by_cases hz : z ∈ tsupport χ
    · obtain ⟨h7, h8, h9, -⟩ := hO (h4 hz)
      rw [FrameSystem.cutOff_of_notMem (hTb.symm ▸ h7), h8, mul_smul_comm, mul_smul_comm,
        ← scalar_mul_apply, h9, canAt_g, cf, Complex.real_smul, smul_eq_mul, Complex.mul_conj]
      push_cast
      rw [Complex.normSq_eq_conj_mul_self (z := coDeriv (ctr z₀) z)]; ring
    · have h7 : FrameSystem.cutOff 𝔟.T (fun z => χ z ^ 2 • cf z₀ z •
          𝔟.g z₀ z ((starRingEnd ℂ) (f z))) z = 0 := by
        by_cases h8 : z ∈ 𝔟.T
        · exact FrameSystem.cutOff_of_mem h8
        · rw [FrameSystem.cutOff_of_notMem h8, h5 z hz, zero_smul]
      rw [h7, h5 z hz, zero_mul, mul_zero, Complex.ofReal_zero]
  refine intAt_ne_zero (h.mulFrm om ⟨_, hθ⟩) (fun z => ?_) (z₀ := z₀) ?_ (h0 _)
  · rw [h6, Complex.ofReal_re]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  · rw [h6, Complex.ofReal_re, (h3 z₀ rfl).self_of_nhds, one_pow, one_mul]
    refine mul_pos (Complex.normSq_pos.2 (coDeriv_ne_zero (ctr_hol z₀) (mem_ctr z₀)))
      (Complex.normSq_pos.2 fun h7 => hz₀ ?_)
    rw [h1.self_of_nhds (hTd.symm ▸ hz₀T), h7, map_zero]

/-! ## 2. The count of dimensions -/

lemma index_eq_sub {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (𝔤 : FrameSystem X W) : 𝔤.index =
      (finrank ℂ (LinearMap.ker 𝔤.D) : ℤ) - finrank ℂ (𝔤.frm ⧸ LinearMap.range 𝔤.D) := rfl

section Multiplier

variable (𝔤 : FrameSystem X ℂ) {p : X.S} (hp : p ∈ 𝔤.T)

/-- Functions with poles at `p` times sections of `𝔤` with zeros at `p`. -/
lemma isProd_fun (n : ℕ) : IsProd (poleAt (constSys X ℂ 𝔤.T) hp n) (vanishAt 𝔤 hp n) 𝔤 :=
  (isProd_const 𝔤).pole_zero (p := p) hp hp n

/-- Sections of `K ⊗ 𝔤*` with poles at `p` times sections of `𝔤` with zeros at `p`. -/
lemma isProd_form (n : ℕ) : IsProd (poleAt (dualSys 𝔤) hp n) (vanishAt 𝔤 hp n) (canAt X 𝔤.T) :=
  (isProd_dual 𝔤).symm.pole_zero (p := p) hp hp n

/-- A section without a pole at `p` in the system with poles. -/
lemma mem_sec_of_zero_near {𝔞 : FrameSystem X ℂ} (hp : p ∈ 𝔞.T) {n : ℕ} {f : X.S → ℂ}
    (hf : f ∈ (poleAt 𝔞 hp n).sec) (h0 : ∀ᶠ z in 𝓝 p, z ∉ 𝔞.T → f z = 0) : f ∈ 𝔞.sec := by
  refine ⟨hf.1, fun y => ?_⟩
  by_cases hy : y = p
  · subst hy
    exact (FrameSystem.SecAt.zero y).congr (h0.mono fun z hz hzT => (hz hzT).symm)
  · obtain ⟨k, hk, h1⟩ := hf.2 y
    refine ⟨k, hk, h1.mono fun z h2 hz => ?_⟩
    rw [h2 hz, poleAt, FrameSystem.mulGerm_g_of_ne _ _ hy]

/-- **The multiplier**: `ℓ(f θ) = ∫ ω θ` with `f` not zero near `p`. -/
theorem exists_multiplier (hf : 𝔤.IsFinite) (hO : (constSys X ℂ 𝔤.T).IsFinite)
    (hd : (dualSys 𝔤).IsFinite) (l : 𝔤.frm →ₗ[ℂ] ℂ) (hl : ∀ η, l (𝔤.D η) = 0) :
    ∃ (n : ℕ) (f : (poleAt (constSys X ℂ 𝔤.T) hp n).sec) (om : (poleAt (dualSys 𝔤) hp n).sec),
      (poleAt (constSys X ℂ 𝔤.T) hp n).D f = 0 ∧ (poleAt (dualSys 𝔤) hp n).D om = 0 ∧
      (∀ θ, l ((isProd_fun 𝔤 hp n).mulFrm f θ) = intAt 𝔤.T ((isProd_form 𝔤 hp n).mulFrm om θ)) ∧
      ¬ ∀ᶠ z in 𝓝 p, z ∉ 𝔤.T → f.1 z = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (finrank ℂ (LinearMap.ker 𝔤.D) : ℤ) - 𝔤.index +
      finrank ℂ (LinearMap.ker (constSys X ℂ 𝔤.T).D) - (constSys X ℂ 𝔤.T).index -
        (dualSys 𝔤).index < n := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((finrank ℂ (LinearMap.ker 𝔤.D) : ℤ) - 𝔤.index +
      finrank ℂ (LinearMap.ker (constSys X ℂ 𝔤.T).D) - (constSys X ℂ 𝔤.T).index -
        (dualSys 𝔤).index)
    exact ⟨n, by exact_mod_cast hn⟩
  let 𝔞 := poleAt (constSys X ℂ 𝔤.T) hp n
  let 𝔟 := vanishAt 𝔤 hp n
  let 𝔡 := poleAt (dualSys 𝔤) hp n
  have hab : IsProd 𝔞 𝔟 𝔤 := isProd_fun 𝔤 hp n
  have hdb : IsProd 𝔡 𝔟 (canAt X 𝔤.T) := isProd_form 𝔤 hp n
  obtain ⟨ha1, ha2⟩ := poleAt_index (constSys X ℂ 𝔤.T) (p := p) hp hO n
  obtain ⟨hb1, hb2⟩ := vanishAt_index 𝔤 hp hf n
  obtain ⟨hd1, hd2⟩ := poleAt_index (dualSys 𝔤) (p := p) hp hd n
  have : FiniteDimensional ℂ (LinearMap.ker 𝔞.D) := ha1.1
  have : FiniteDimensional ℂ (LinearMap.ker 𝔡.D) := hd1.1
  have : FiniteDimensional ℂ (𝔟.frm ⧸ LinearMap.range 𝔟.D) := hb1.2
  have : FiniteDimensional ℂ (LinearMap.ker 𝔤.D) := hf.1
  have : FiniteDimensional ℂ (LinearMap.ker (constSys X ℂ 𝔤.T).D) := hO.1
  let Θ : (LinearMap.ker 𝔞.D × LinearMap.ker 𝔡.D) →ₗ[ℂ] (𝔟.frm →ₗ[ℂ] ℂ) :=
    LinearMap.coprod ((hab.mulFrm.compr₂ l).comp (LinearMap.ker 𝔞.D).subtype)
      (-((hdb.mulFrm.compr₂ (intAt 𝔤.T)).comp (LinearMap.ker 𝔡.D).subtype))
  have hΘ : ∀ x θ, Θ x θ = l (hab.mulFrm x.1.1 θ) - intAt 𝔤.T (hdb.mulFrm x.2.1 θ) := by
    intro x θ
    change l (hab.mulFrm x.1.1 θ) + -intAt 𝔤.T (hdb.mulFrm x.2.1 θ) = _
    rw [sub_eq_add_neg]
  let An : Submodule ℂ (Dual ℂ 𝔟.frm) := (LinearMap.range 𝔟.D).dualAnnihilator
  have : FiniteDimensional ℂ An :=
    Module.Finite.equiv (LinearMap.range 𝔟.D).dualQuotEquivDualAnnihilator
  have hAn : finrank ℂ An = finrank ℂ (𝔟.frm ⧸ LinearMap.range 𝔟.D) := by
    rw [← (LinearMap.range 𝔟.D).dualQuotEquivDualAnnihilator.finrank_eq, Subspace.dual_finrank_eq]
  have h1 : LinearMap.range Θ ≤ An := by
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨η, rfl⟩
    rw [hΘ, hab.mulFrm_D x.1.2, hdb.mulFrm_D x.2.2, hl, intAt_D, sub_zero]
  have h2 : finrank ℂ (LinearMap.range Θ) ≤ finrank ℂ An := Submodule.finrank_mono h1
  have h3 := LinearMap.finrank_range_add_finrank_ker Θ
  rw [finrank_prod] at h3
  -- the kernel of `Θ` embeds into the holomorphic functions
  have hK : ∀ x : LinearMap.ker Θ, x.1.1.1.1 ∈ (constSys X ℂ 𝔤.T).sec := by
    intro x
    refine mem_sec_of_zero_near (p := p) (𝔞 := constSys X ℂ 𝔤.T) hp x.1.1.1.2
      (hcon n x.1.1.1 x.1.2.1 x.1.1.2 x.1.2.2 fun θ => ?_)
    have h4 := LinearMap.congr_fun (LinearMap.mem_ker.1 x.2) θ
    rw [hΘ] at h4
    exact sub_eq_zero.1 h4
  let ι : LinearMap.ker Θ →ₗ[ℂ] LinearMap.ker (constSys X ℂ 𝔤.T).D :=
    { toFun := fun x => ⟨⟨x.1.1.1.1, hK x⟩, by
        have h4 : 𝔞.dfun x.1.1.1.1 = 0 := congrArg Subtype.val x.1.1.2
        exact Subtype.ext ((mulGerm_dfun (𝔤 := constSys X ℂ 𝔤.T) (p := p) hp _ _).symm.trans h4)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hι : Injective ι := by
    refine (injective_iff_map_eq_zero ι).2 fun x hx => ?_
    have h4 : x.1.1.1 = 0 := Subtype.ext (congrArg (fun y => y.1.1) hx)
    have h5 : x.1.2.1 = 0 := by
      refine eq_zero_of_int hdb _ fun θ => ?_
      have h6 := LinearMap.congr_fun (LinearMap.mem_ker.1 x.2) θ
      rw [hΘ, h4, map_zero, LinearMap.zero_apply, map_zero, zero_sub] at h6
      exact neg_eq_zero.1 h6
    exact Subtype.ext (Prod.ext (Subtype.ext h4) (Subtype.ext h5))
  have h4 : finrank ℂ (LinearMap.ker Θ) ≤ finrank ℂ (LinearMap.ker (constSys X ℂ 𝔤.T).D) :=
    LinearMap.finrank_le_finrank_of_injective hι
  -- the kernel for the sections with zeros
  let κ : LinearMap.ker 𝔟.D →ₗ[ℂ] LinearMap.ker 𝔤.D :=
    { toFun := fun x => ⟨⟨x.1.1, vanishAt_sec_le hp n x.1.2⟩, by
        have h4 : 𝔟.dfun x.1.1 = 0 := congrArg Subtype.val x.2
        exact Subtype.ext ((mulGerm_dfun (𝔤 := 𝔤) hp _ _).symm.trans h4)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hκ : Injective κ := fun x y hxy =>
    Subtype.ext (Subtype.ext (congrArg (fun y => y.1.1) hxy))
  have h5 : finrank ℂ (LinearMap.ker 𝔟.D) ≤ finrank ℂ (LinearMap.ker 𝔤.D) :=
    LinearMap.finrank_le_finrank_of_injective hκ
  have h6 := index_eq_sub 𝔞
  have h7 := index_eq_sub 𝔟
  have h8 := index_eq_sub 𝔡
  change 𝔞.index = _ at ha2
  change 𝔟.index = _ at hb2
  change 𝔡.index = _ at hd2
  rw [ha2] at h6
  rw [hb2] at h7
  rw [hd2] at h8
  omega

end Multiplier

/-! ## 3. The section on one component -/

/-- A property which holds, or does not hold, at all points near every point different from it, holds near all
points of a component if it does so near one. -/
lemma punctured_induction {P : X.S → Prop} (hP : ∀ y, (∀ᶠ z in 𝓝[≠] y, P z) ∨ ∀ᶠ z in 𝓝[≠] y, ¬ P z)
    {p : X.S} (h : ∀ᶠ z in 𝓝[≠] p, P z) : ∀ y ∈ connectedComponent p, ∀ᶠ z in 𝓝[≠] y, P z := by
  refine component_induction (P := fun x => ∀ᶠ z in 𝓝[≠] x, P z) mem_connectedComponent h ?_ ?_
  · intro y _ hy
    have hy' := hy
    rw [eventually_nhdsWithin_iff] at hy
    filter_upwards [eventually_eventually_nhds.2 hy] with z hz
    by_cases h1 : z = y
    · rwa [h1]
    · refine Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [hz, isOpen_ne.mem_nhds h1] with x h2 h3 using h2 h3
  · intro y _ hy
    refine (hP y).resolve_right fun h1 => ?_
    rw [eventually_nhdsWithin_iff] at h1
    have h2 : ∀ᶠ z in 𝓝 y, ∀ᶠ x in 𝓝[≠] z, ¬ P x := by
      filter_upwards [eventually_eventually_nhds.2 h1] with z hz
      by_cases h3 : z = y
      · subst h3; rw [eventually_nhdsWithin_iff]; exact h1
      · refine Eventually.filter_mono nhdsWithin_le_nhds ?_
        filter_upwards [hz, isOpen_ne.mem_nhds h3] with x h4 h5 using h4 h5
    obtain ⟨z, h3, h4⟩ := (hy.and_eventually h2).exists
    obtain ⟨x, h5, h6⟩ := (h3.and h4).exists
    exact h6 h5

lemma hol_dichotomy {f : X.S → ℂ} {y : X.S} (hf : HolAtW f y) :
    (∀ᶠ z in 𝓝 y, f z = 0) ∨ ∀ᶠ z in 𝓝[≠] y, f z ≠ 0 := by
  by_cases h : ∀ᶠ z in 𝓝 y, f z = 0
  · exact Or.inl h
  · right
    obtain ⟨a, u, hu, hu0, h1⟩ := hol_factor hf h
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h1, hu.continuousAt.eventually_ne hu0, eventually_mem_ctr y] with z h2 h3 h4 h5
    rw [h2]
    exact mul_ne_zero (pow_ne_zero _ (ctr_ne_zero h4 h5)) h3

/-- A set whose points are isolated in `S` near every point is finite. -/
lemma finite_of_isolated {Z : Set X.S} (h : ∀ y, ∀ᶠ z in 𝓝[≠] y, z ∉ Z) : Z.Finite := by
  have h1 : ∀ y ∈ (univ : Set X.S), ∃ U ∈ 𝓝[univ] y, (U ∩ Z).Finite := by
    intro y _
    rw [nhdsWithin_univ]
    have h2 := h y
    rw [eventually_nhdsWithin_iff] at h2
    refine ⟨_, h2, (finite_singleton y).subset ?_⟩
    rintro z ⟨h3, h4⟩
    exact by_contra fun h => h3 h h4
  have := isCompact_univ.induction_on (p := fun s : Set X.S => (s ∩ Z).Finite)
    (by simp) (fun s t hst ht => ht.subset (inter_subset_inter_left _ hst))
    (fun s t hs ht => by rw [union_inter_distrib_right]; exact hs.union ht) h1
  rwa [univ_inter] at this

/-- Every form is `D η` plus a form which vanishes near the points of a finite set in the open set
`C`; `η` vanishes off `C`. -/
lemma exists_vanishing_form {𝔤 : FrameSystem X ℂ} (θ : 𝔤.frm) (A : Finset X.S) {C : Set X.S}
    (hC : IsOpen C) (hA : ∀ y ∈ A, y ∈ C) : ∃ η : 𝔤.sec,
      (∀ y ∈ A, ∀ᶠ z in 𝓝 y, (θ - 𝔤.D η).1 z = 0) ∧
        ∃ N ⊆ C, IsClosed N ∧ ∀ z ∉ N, η.1 z = 0 := by
  classical
  have h1 : ∀ y : X.S, y ∈ A → ∃ η : 𝔤.sec, (∀ᶠ z in 𝓝 y, (θ - 𝔤.D η).1 z = 0) ∧
      ∃ N ⊆ C ∩ {z | z ≠ y → z ∉ A}, IsClosed N ∧ ∀ z ∉ N, η.1 z = 0 := by
    intro y hy
    obtain ⟨s, hs, h1⟩ := θ.2.2 y
    obtain ⟨k, hk, h2⟩ := exists_dbarS_near (ctr_hol y) (mem_ctr y) hs
    obtain ⟨η, h3, h4, N, h5, h6, h7⟩ := 𝔤.exists_sec_near hk
      (inter_mem (hC.mem_nhds (hA y hy)) (eventually_notMem_of_ne A y))
    refine ⟨⟨η, h3⟩, ?_, N, h5, h6, h7⟩
    filter_upwards [h1, h2, FrameSystem.dfun_eq hk h4] with z h8 h9 h10
    change θ.1 z - 𝔤.dfun η z = 0
    by_cases hz : z ∈ 𝔤.T
    · rw [θ.2.1 z hz, FrameSystem.dfun_of_mem hz, sub_zero]
    · rw [h8 hz, h10 hz, h9, sub_self]
  choose! η h2 N h3 h4 h5 using h1
  have h6 : ∀ z, (∑ y ∈ A, η y).1 z = ∑ y ∈ A, (η y).1 z := fun z => by
    have : (∑ y ∈ A, η y).1 = ∑ y ∈ A, (η y).1 := by
      rw [← Submodule.subtype_apply, map_sum]; rfl
    rw [this, Finset.sum_apply]
  refine ⟨∑ y ∈ A, η y, fun y hy => ?_, ⋃ y ∈ A, N y, ?_, ?_, fun z hz => ?_⟩
  · have h7 : ∀ᶠ z in 𝓝 y, ∀ y' ∈ A, y' ≠ y → 𝔤.dfun (η y').1 z = 0 := by
      rw [Filter.eventually_all_finset]
      intro y' hy'
      by_cases h : y' = y
      · exact Eventually.of_forall fun z h' => absurd h h'
      · have h8 : y ∉ N y' := fun h9 => (h3 y' hy' h9).2 (Ne.symm h) hy
        filter_upwards [(h4 y' hy').isOpen_compl.mem_nhds h8] with z hz _
        refine FrameSystem.dfun_eq_zero ?_
        filter_upwards [(h4 y' hy').isOpen_compl.mem_nhds hz] with x hx _ using h5 y' hy' x hx
    filter_upwards [h2 y hy, h7] with z h8 h9
    have h10 : (𝔤.D (∑ y ∈ A, η y)).1 z = 𝔤.dfun (η y).1 z := by
      have h11 : (𝔤.D (∑ y ∈ A, η y)).1 = ∑ y ∈ A, 𝔤.dfun (η y).1 := by
        rw [map_sum, ← Submodule.subtype_apply, map_sum]; rfl
      rw [h11, Finset.sum_apply]
      exact Finset.sum_eq_single y h9 fun h => absurd hy h
    change θ.1 z - (𝔤.D (∑ y ∈ A, η y)).1 z = 0
    rw [h10]; exact h8
  · exact iUnion₂_subset fun y hy => (h3 y hy).trans inter_subset_left
  · exact A.finite_toSet.isClosed_biUnion fun y hy => h4 y hy
  · rw [h6]
    refine Finset.sum_eq_zero fun y hy => h5 y hy z fun h => hz ?_
    exact mem_biUnion (show y ∈ (A : Set X.S) from hy) h

section Component

variable {𝔤 : FrameSystem X ℂ} {p : X.S}

/-- **The functional is represented by a holomorphic section on the component of `p`.** -/
theorem exists_representing_on (hp : p ∈ 𝔤.T) (hf : 𝔤.IsFinite) (hO : (constSys X ℂ 𝔤.T).IsFinite)
    (hd : (dualSys 𝔤).IsFinite) (l : 𝔤.frm →ₗ[ℂ] ℂ) (hl : ∀ η, l (𝔤.D η) = 0) :
    ∃ h : (dualSys 𝔤).sec, (dualSys 𝔤).D h = 0 ∧ (∀ z ∉ connectedComponent p, h.1 z = 0) ∧
      ∀ θ : 𝔤.frm, (∀ z ∉ connectedComponent p, θ.1 z = 0) →
        l θ = intAt 𝔤.T ((isProd_dual 𝔤).symm.mulFrm h θ) := by
  classical
  obtain ⟨n, f, om, hf0, hom0, hfl, hfp⟩ := exists_multiplier 𝔤 hp hf hO hd l hl
  set C := connectedComponent p with hCdef
  have hC : IsClopen C := isClopen_component (X := X) p
  have hab := isProd_fun 𝔤 hp n
  have hdb := isProd_form 𝔤 hp n
  choose f₁ hf₁ hff using fun y => FrameSystem.hol_germ f.2 (congrArg Subtype.val hf0) y
  choose om₁ hom₁ homm using fun y => FrameSystem.hol_germ om.2 (congrArg Subtype.val hom0) y
  -- `f` vanishes only at isolated points of `C`
  have hiff : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → (f.1 z = 0 ↔ f₁ y z = 0) := by
    intro y
    filter_upwards [hff y, (poleAt (constSys X ℂ 𝔤.T) hp n).unit y] with z h1 h2 h3
    rw [h1 h3]
    exact ⟨fun h => by rw [← ringInverse_mul_apply (h2 h3) (f₁ y z), h, map_zero],
      fun h => by rw [h, map_zero]⟩
  have hdich : ∀ y, (∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → f.1 z = 0) ∨ ∀ᶠ z in 𝓝[≠] y, f.1 z ≠ 0 := by
    intro y
    rcases hol_dichotomy (hf₁ y) with h | h
    · left
      filter_upwards [hiff y, h] with z h1 h2 h3 using (h1 h3).2 h2
    · right
      rw [eventually_nhdsWithin_iff] at h ⊢
      filter_upwards [hiff y, h, eventually_notMem_of_ne 𝔤.T y] with z h1 h2 h3 h4 h5
      exact h2 h4 ((h1 (h3 h4)).1 h5)
  have hfC : ∀ y ∈ C, ∀ᶠ z in 𝓝[≠] y, f.1 z ≠ 0 := by
    refine punctured_induction (fun y => ?_) ((hdich p).resolve_left hfp)
    rcases hdich y with h | h
    · right
      rw [eventually_nhdsWithin_iff]
      filter_upwards [h, eventually_notMem_of_ne 𝔤.T y] with z h1 h2 h3
      exact not_not.2 (h1 (h2 h3))
    · exact Or.inl h
  have hZ : {z | z ∈ C ∧ f.1 z = 0}.Finite := by
    refine finite_of_isolated fun y => ?_
    by_cases hy : y ∈ C
    · exact (hfC y hy).mono fun z hz h => hz h.2
    · refine Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hy] with z hz h using hz h.1
  set T' : Finset X.S := 𝔤.T ∪ hZ.toFinset with hT'
  have hTT' : 𝔤.T ⊆ T' := Finset.subset_union_left
  have hfT' : ∀ z ∈ C, z ∉ T' → f.1 z ≠ 0 := fun z hz h h0 =>
    h (Finset.mem_union_right _ (hZ.mem_toFinset.2 ⟨hz, h0⟩))
  -- the quotient near the points of `C`
  have hquot : ∀ y ∈ C, ∃ k : X.S → ℂ, HolAtW k y ∧ ∀ᶠ z in 𝓝 y, om₁ y z = f₁ y z * k z := by
    intro y hy
    refine exists_quotient hab hdb hl hfl (hf₁ y) (hom₁ y) (hff y) (homm y) fun h0 => ?_
    have h1 : ∀ᶠ z in 𝓝[≠] y, f.1 z = 0 := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hiff y, h0, eventually_notMem_of_ne 𝔤.T y] with z h1 h2 h3 h4
        using (h1 (h3 h4)).2 h2
    obtain ⟨z, h2, h3⟩ := ((hfC y hy).and h1).exists
    exact h2 h3
  -- `(K ⊗ 𝔤*)` with poles is the function with poles times `K ⊗ 𝔤*`
  have hcomb : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ 𝔤.T → ∀ v w : ℂ, (poleAt (dualSys 𝔤) hp n).g y z (v * w) =
      (poleAt (constSys X ℂ 𝔤.T) hp n).g y z v * (dualSys 𝔤).g y z w := by
    intro y
    refine Eventually.of_forall fun z _ v w => ?_
    by_cases hy : y = p
    · subst hy
      have h1 : (poleAt (dualSys 𝔤) hp n).g y z = (dualSys 𝔤).g y z * invPowGerm n (ctr y z) :=
        FrameSystem.mulGerm_g_self (𝔤 := dualSys 𝔤) hp _ z
      have h2 : (poleAt (constSys X ℂ 𝔤.T) hp n).g y z = invPowGerm n (ctr y z) :=
        (FrameSystem.mulGerm_g_self (𝔤 := constSys X ℂ 𝔤.T) hp _ z).trans (one_mul _)
      rw [h1, h2, scalar_mul_comm, scalar_mul_apply]
    · have h1 : (poleAt (dualSys 𝔤) hp n).g y z = (dualSys 𝔤).g y z :=
        congrFun (FrameSystem.mulGerm_g_of_ne (𝔤 := dualSys 𝔤) hp _ hy) z
      have h2 : (poleAt (constSys X ℂ 𝔤.T) hp n).g y z = 1 :=
        congrFun (FrameSystem.mulGerm_g_of_ne (𝔤 := constSys X ℂ 𝔤.T) hp _ hy) z
      rw [h1, h2, ← scalar_mul_apply, one_mul]
  let h₀ : X.S → ℂ := fun z => if z ∈ C ∧ z ∉ T' then om.1 z * (f.1 z)⁻¹ else 0
  have hloc : ∀ y, ∃ k : X.S → ℂ, HolAtW k y ∧
      ∀ᶠ z in 𝓝 y, z ∉ T' → h₀ z = (dualSys 𝔤).g y z (k z) := by
    intro y
    by_cases hy : y ∈ C
    · obtain ⟨k, hk, h1⟩ := hquot y hy
      refine ⟨k, hk, ?_⟩
      filter_upwards [h1, hff y, homm y, hcomb y, hC.isOpen.mem_nhds hy] with z h2 h3 h4 h5 h6 h7
      have hzT : z ∉ 𝔤.T := fun h => h7 (hTT' h)
      have h8 := hfT' z h6 h7
      change (if z ∈ C ∧ z ∉ T' then om.1 z * (f.1 z)⁻¹ else 0) = _
      rw [if_pos ⟨h6, h7⟩, h4 hzT, h2, h5 hzT, ← h3 hzT, mul_right_comm, mul_inv_cancel₀ h8, one_mul]
    · refine ⟨fun _ => 0, HolAtW.const 0, ?_⟩
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hy] with z hz _
      rw [map_zero]
      exact if_neg fun h => hz h.1
  have hLoc : LocalOff (dualSys 𝔤).g T' h₀ :=
    ⟨fun z hz => if_neg fun h => h.2 hz, fun y => by
      obtain ⟨k, hk, h1⟩ := hloc y
      exact ⟨k, hk.smoothNear, h1⟩⟩
  obtain ⟨h, hh, hhe⟩ := hLoc.exists_extend hTT'
  have hhs : h ∈ (dualSys 𝔤).sec := hh
  have hD : (dualSys 𝔤).dfun h = 0 := by
    refine FrameSystem.dfun_eq_zero_of_hol (T' := T') hTT' hhs fun y => ?_
    obtain ⟨k, hk, h1⟩ := hloc y
    exact ⟨k, hk, h1.mono fun z h2 h3 => (hhe z h3).trans (h2 h3)⟩
  have hhC : ∀ z ∉ C, h z = 0 := by
    intro z hz
    have h1 : z ∉ T' ∨ z ∈ 𝔤.T := by
      by_cases h2 : z ∈ 𝔤.T
      · exact Or.inr h2
      · refine Or.inl fun h3 => ?_
        rcases Finset.mem_union.1 h3 with h4 | h4
        · exact h2 h4
        · exact hz (hZ.mem_toFinset.1 h4).1
    rcases h1 with h1 | h1
    · rw [hhe z h1]; exact if_neg fun h => hz h.1
    · exact hhs.1 z h1
  refine ⟨⟨h, hhs⟩, Subtype.ext hD, hhC, fun θ hθC => ?_⟩
  -- the form up to the image of `D`
  obtain ⟨η, hη1, N, hNC, hN, hηN⟩ := exists_vanishing_form θ (T' ∩ hZ.toFinset ∪
    T'.filter (· ∈ C)) hC.isOpen fun y hy => by
      rcases Finset.mem_union.1 hy with h1 | h1
      · exact (hZ.mem_toFinset.1 (Finset.mem_inter.1 h1).2).1
      · exact (Finset.mem_filter.1 h1).2
  have hη2 : ∀ y ∈ T', y ∈ C → ∀ᶠ z in 𝓝 y, (θ - 𝔤.D η).1 z = 0 := fun y h1 h2 =>
    hη1 y (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h2⟩))
  set τ : 𝔤.frm := θ - 𝔤.D η with hτ
  have hτC : ∀ z ∉ C, τ.1 z = 0 := by
    intro z hz
    change θ.1 z - 𝔤.dfun η.1 z = 0
    rw [hθC z hz, zero_sub, neg_eq_zero]
    refine FrameSystem.dfun_eq_zero ?_
    filter_upwards [hN.isOpen_compl.mem_nhds fun h => hz (hNC h)] with x hx _ using hηN x hx
  have hσ : (fun z => if z ∈ C ∧ z ∉ T' then τ.1 z * (f.1 z)⁻¹ else 0) ∈ (vanishAt 𝔤 hp n).frm := by
    refine ⟨fun z hz => if_neg fun h => h.2 (hTT' hz), fun y => ?_⟩
    by_cases hy : y ∈ C
    · by_cases hyT : y ∈ T'
      · refine (FrameSystem.FrmAt.zero y).congr ?_
        filter_upwards [hη2 y hyT hy] with z hz _
        change 0 = if _ then τ.1 z * _ else 0
        rw [hz, zero_mul, ite_self]
      · obtain ⟨s, hs, h1⟩ := τ.2.2 y
        have hyT0 : y ∉ 𝔤.T := fun h => hyT (hTT' h)
        have hfy : f₁ y y ≠ 0 := fun h0 =>
          hfT' y hy hyT (((hiff y).self_of_nhds hyT0).2 h0)
        refine ⟨fun z => (f₁ y z)⁻¹ * s z, ((hf₁ y).inv hfy).smoothNear.smulC hs, ?_⟩
        filter_upwards [h1, hff y, hab.eq y, hC.isOpen.mem_nhds hy, eventually_notMem_finset hyT,
          (hf₁ y).continuousAt.eventually_ne hfy] with z h2 h3 h4 h5 h6 h7 h8
        have h8' : z ∉ 𝔤.T := h8
        have h9 := hfT' z h5 h6
        rw [if_pos ⟨h5, h6⟩, h2 h8', ← h4 h8', smul_eq_mul, smul_eq_mul]
        have h10 : s z = f₁ y z * ((f₁ y z)⁻¹ * s z) := by rw [mul_inv_cancel_left₀ h7]
        conv_lhs => rw [h10]
        rw [scalar_mul_apply, ← h3 h8']
        field_simp
    · refine (FrameSystem.FrmAt.zero y).congr ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hy] with z hz _
      exact (if_neg fun h => hz h.1).symm
  have hτT' : ∀ z, ¬ (z ∈ C ∧ z ∉ T') → τ.1 z = 0 := by
    intro z hz
    by_cases h1 : z ∈ C
    · have h2 : z ∈ T' := by_contra fun h => hz ⟨h1, h⟩
      exact (hη2 z h2 h1).self_of_nhds
    · exact hτC z h1
  have e1 : hab.mulFrm f ⟨_, hσ⟩ = τ := by
    refine Subtype.ext (funext fun z => ?_)
    change f.1 z * (if _ then _ else 0) = τ.1 z
    by_cases hz : z ∈ C ∧ z ∉ T'
    · rw [if_pos hz, mul_left_comm, mul_inv_cancel₀ (hfT' z hz.1 hz.2), mul_one]
    · rw [if_neg hz, mul_zero, hτT' z hz]
  have e2 : hdb.mulFrm om ⟨_, hσ⟩ = (isProd_dual 𝔤).symm.mulFrm ⟨h, hhs⟩ τ := by
    refine Subtype.ext (funext fun z => ?_)
    change om.1 z * (if _ then _ else 0) = h z * τ.1 z
    by_cases hz : z ∈ C ∧ z ∉ T'
    · have h1 : h z = om.1 z * (f.1 z)⁻¹ := (hhe z hz.2).trans (if_pos hz)
      rw [if_pos hz, h1]; ring
    · rw [if_neg hz, mul_zero, hτT' z hz, mul_zero]
  have e3 : θ = τ + 𝔤.D η := (sub_add_cancel _ _).symm
  have e4 := hfl ⟨_, hσ⟩
  rw [e1, e2] at e4
  rw [e3, map_add, map_add, map_add, hl, add_zero, e4,
    (isProd_dual 𝔤).symm.mulFrm_D (a := ⟨h, hhs⟩) (Subtype.ext hD), intAt_D, add_zero]

end Component

/-! ## 4. The duality -/

variable (𝔤 : FrameSystem X ℂ)

open Classical in
/-- The restriction of a form to an open and closed set. -/
lemma indicator_mem_frm {C : Set X.S} (hC : IsClopen C) {θ : X.S → ℂ} (hθ : θ ∈ 𝔤.frm) :
    C.indicator θ ∈ 𝔤.frm := by
  refine ⟨fun z hz => ?_, fun y => ?_⟩
  · rw [indicator_apply, hθ.1 z hz, ite_self]
  · by_cases hy : y ∈ C
    · refine (hθ.2 y).congr ?_
      filter_upwards [hC.isOpen.mem_nhds hy] with z hz _ using (indicator_of_mem hz θ).symm
    · refine (FrameSystem.FrmAt.zero y).congr ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hy] with z hz _
        using (indicator_of_notMem hz θ).symm

/-- **Duality**: every functional on the forms which vanishes on the image of `D` is the integral
against a holomorphic section of `K ⊗ 𝔤*`. -/
theorem exists_representing (hT : ∀ x : X.S, ∃ p ∈ 𝔤.T, p ∈ connectedComponent x)
    (hf : 𝔤.IsFinite) (hO : (constSys X ℂ 𝔤.T).IsFinite)
    (hd : (dualSys 𝔤).IsFinite) (l : 𝔤.frm →ₗ[ℂ] ℂ) (hl : ∀ η, l (𝔤.D η) = 0) :
    ∃ h : (dualSys 𝔤).sec, (dualSys 𝔤).D h = 0 ∧
      ∀ θ : 𝔤.frm, l θ = intAt 𝔤.T ((isProd_dual 𝔤).symm.mulFrm h θ) := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  let _ := Fintype.ofFinite (ConnectedComponents X.S)
  choose p hp hpc using fun c : ConnectedComponents X.S => hT c.out
  have hpc' : ∀ c, connectedComponent (p c) = connectedComponent c.out := fun c =>
    (connectedComponent_eq (hpc c)).symm
  choose h h1 h2 h3 using fun c => exists_representing_on (hp c) hf hO hd l hl
  refine ⟨∑ c, h c, by rw [map_sum]; exact Finset.sum_eq_zero fun c _ => h1 c, fun θ => ?_⟩
  let θc : ConnectedComponents X.S → 𝔤.frm := fun c =>
    ⟨(connectedComponent (p c)).indicator θ.1,
      indicator_mem_frm 𝔤 (isClopen_component (X := X) (p c)) θ.2⟩
  have h4 : θ = ∑ c, θc c := by
    refine Subtype.ext (funext fun z => ?_)
    have h5 : (∑ c, θc c).1 = ∑ c, (θc c).1 := by
      rw [← Submodule.subtype_apply, map_sum]; rfl
    rw [h5, Finset.sum_apply]
    have hz : z ∈ connectedComponent (p (ConnectedComponents.mk z)) := by
      rw [hpc']
      have h6 : ConnectedComponents.mk (ConnectedComponents.mk z).out = ConnectedComponents.mk z :=
        Quotient.out_eq' _
      rw [ConnectedComponents.coe_eq_coe] at h6
      rw [h6]; exact mem_connectedComponent
    rw [Finset.sum_eq_single (ConnectedComponents.mk z)]
    · exact (indicator_of_mem hz θ.1).symm
    · intro c _ hc
      refine indicator_of_notMem (fun h7 => hc ?_) θ.1
      rw [hpc'] at h7
      have h8 := ConnectedComponents.coe_eq_coe'.2 h7
      have h9 : ConnectedComponents.mk (c.out : X.S) = c := Quotient.out_eq' _
      rw [← h9]; exact h8.symm
    · exact fun h => absurd (Finset.mem_univ _) h
  have h5 : ∀ c, (isProd_dual 𝔤).symm.mulFrm (h c) (θc c) = (isProd_dual 𝔤).symm.mulFrm (h c) θ := by
    intro c
    refine Subtype.ext (funext fun z => ?_)
    change (h c).1 z * (connectedComponent (p c)).indicator θ.1 z = (h c).1 z * θ.1 z
    by_cases hz : z ∈ connectedComponent (p c)
    · rw [indicator_of_mem hz]
    · rw [h2 c z hz, zero_mul, zero_mul]
  conv_lhs => rw [h4]
  rw [map_sum, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h3 c (θc c) fun z hz => indicator_of_notMem hz θ.1, h5]

/-- **`h¹(𝔤) ≤ h⁰(K ⊗ 𝔤*)`.** -/
theorem finrank_coker_le (hT : ∀ x : X.S, ∃ p ∈ 𝔤.T, p ∈ connectedComponent x)
    (hf : 𝔤.IsFinite) (hO : (constSys X ℂ 𝔤.T).IsFinite) (hd : (dualSys 𝔤).IsFinite) :
    finrank ℂ (𝔤.frm ⧸ LinearMap.range 𝔤.D) ≤ finrank ℂ (LinearMap.ker (dualSys 𝔤).D) := by
  have : FiniteDimensional ℂ (LinearMap.ker (dualSys 𝔤).D) := hd.1
  have : FiniteDimensional ℂ (𝔤.frm ⧸ LinearMap.range 𝔤.D) := hf.2
  let An : Submodule ℂ (Dual ℂ 𝔤.frm) := (LinearMap.range 𝔤.D).dualAnnihilator
  have hAn : finrank ℂ An = finrank ℂ (𝔤.frm ⧸ LinearMap.range 𝔤.D) := by
    rw [← (LinearMap.range 𝔤.D).dualQuotEquivDualAnnihilator.finrank_eq, Subspace.dual_finrank_eq]
  let Ψ : LinearMap.ker (dualSys 𝔤).D →ₗ[ℂ] (𝔤.frm →ₗ[ℂ] ℂ) :=
    ((isProd_dual 𝔤).symm.mulFrm.compr₂ (intAt 𝔤.T)).comp (LinearMap.ker (dualSys 𝔤).D).subtype
  have h1 : An ≤ LinearMap.range Ψ := by
    intro l hl
    rw [Submodule.mem_dualAnnihilator] at hl
    obtain ⟨h, h2, h3⟩ := exists_representing 𝔤 hT hf hO hd l fun η => hl _ ⟨η, rfl⟩
    exact ⟨⟨h, h2⟩, LinearMap.ext fun θ => (h3 θ).symm⟩
  rw [← hAn]
  exact (Submodule.finrank_mono h1).trans (LinearMap.finrank_range_le Ψ)

end GWMemoir.General
