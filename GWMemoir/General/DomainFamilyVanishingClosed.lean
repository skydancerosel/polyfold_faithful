import GWMemoir.General.DomainFamilyVanishing

/-!
# Representatives which vanish on closed discs and closed necks

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Propositions 2.7 and 2.8, pp. 15–16.

Let `C₁, …, C_n` be disjoint compact subsets of `S`, each contained in the domain of a smooth chart `φ_i`, which is
holomorphic on an open dense part of `C_i`; for instance a closed disc or a closed neck, for a structure which is
the standard one there and arbitrary outside.  The equation `∂̄V = A` has a solution on `C_i`: the coefficient of `A` in
the smooth chart extends to `ℂ`, and the solution for the extended coefficient solves the equation on the open part of
`C_i`, hence on `C_i` by continuity.  So every class in `H¹(S, j, Z)` has a representative which vanishes on
`C₁ ∪ … ∪ C_n`, and there is an effective family `v ↦ J(v)` with `J(0) = j` and `J(v) = j` on this set.

## Main results

* `ClosedPart`: a compact set in a smooth chart which is holomorphic on an open dense part.
* `ClosedPart.exists_dbar`: the solution on one compact set.
* **`exists_vanishing_representative_closed`**: the representatives.
* **`exists_effectiveFamily_closed`**: the family.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Complex Metric

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m} {k : AlmostComplexStructure E2 X.S}

/-- **A compact set `C`** in the domain of a smooth chart `φ`, which is holomorphic on an open dense part `C₀` of `C`. -/
structure ClosedPart (k : AlmostComplexStructure E2 X.S) (φ : OpenPartialHomeomorph X.S ℂ) (C C₀ : Set X.S) : Prop where
  smooth : SmoothChart φ
  isCompact : IsCompact C
  subset : C ⊆ φ.source
  isOpen : IsOpen C₀
  sub : C₀ ⊆ C
  dense : C ⊆ closure C₀
  holo : ∀ y ∈ C₀, ∀ v, dC φ y (k.J y v) = I * dC φ y v

namespace ClosedPart

variable {φ : OpenPartialHomeomorph X.S ℂ} {C C₀ : Set X.S}

lemma holChart (h : ClosedPart k φ C C₀) : HolChart k (φ.restrOpen C₀ h.isOpen) where
  smooth y hy := h.smooth.smooth y hy.1
  smooth_symm z hz := h.smooth.smooth_symm z hz.1
  holo y hy := h.holo y hy.2

/-- Two forms which are equal on `C₀` are equal on `C`. -/
lemma eqOn (h : ClosedPart k φ C C₀) {A B : Omega01 k} (he : ∀ p ∈ C₀, A.val p = B.val p) :
    ∀ p ∈ C, A.val p = B.val p := fun p hp => by
  have hps := h.subset hp
  have h1 : ∀ A : Omega01 k, ContinuousAt (fun q => readE φ A.val (φ q)) p := fun A =>
    ContinuousAt.comp (g := readE φ A.val)
      ((A.smooth.contDiffOn h.smooth).continuousOn.continuousAt (φ.open_target.mem_nhds (φ.map_source hps)))
      (φ.continuousAt hps)
  have h2 : readE φ A.val (φ p) = readE φ B.val (φ p) := by
    have h3 : (𝓝[C₀] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (h.dense hp)
    refine tendsto_nhds_unique (((h1 A).tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[C₀] p) _))
      (((h1 B).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq' := h.subset (h.sub hq)
    ext1 w
    rw [readE_apply hq', readE_apply hq', he q hq]
  ext1 v
  have h4 := congrArg (fun T : ℂ →L[ℝ] ℂ => T (dc φ p v)) h2
  beta_reduce at h4
  rw [readE_apply hps, readE_apply hps, h.smooth.dci_dc hps] at h4
  have h5 := congrArg (dci φ p) h4
  rwa [h.smooth.dci_dc hps, h.smooth.dci_dc hps] at h5

/-- **The equation `∂̄V = A` on `C`**, with `V` zero on `Z` and off a closed set `K ⊆ O`. -/
theorem exists_dbar (h : ClosedPart k φ C C₀) {Z : Set X.S} (hZ : Z.Finite) {O : Set X.S} (hO : IsOpen O) (hCO : C ⊆ O)
    (A : Omega01 k) : ∃ S ∈ imDbar k Z, (∀ p ∈ C, S.val p = A.val p) ∧
      ∃ K ⊆ O, IsClosed K ∧ ∀ p ∉ K, S.val p = 0 := by
  classical
  have hs := h.smooth
  have hCs := h.subset
  set T : Set ℂ := φ.target ∩ φ.symm ⁻¹' O with hT
  have hTo : IsOpen T := φ.isOpen_inter_preimage_symm hO
  have hCT : φ '' C ⊆ T := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨φ.map_source (hCs hp), by rw [mem_preimage, φ.left_inv (hCs hp)]; exact hCO hp⟩
  obtain ⟨χ, hχ, hχc, hχs, hχ1⟩ :=
    exists_disc_cutoff (h.isCompact.image_of_continuousOn (φ.continuousOn.mono hCs)) hTo hCT
  have hχ1' : ∀ p ∈ C, ∀ᶠ z in 𝓝 (φ p), χ z = 1 := fun p hp =>
    eventually_nhdsSet_iff_forall.1 hχ1 _ (mem_image_of_mem φ hp)
  -- the solution on `ℂ`
  set g : ℂ → ℂ := fun z => χ z * coeff φ A.val z with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ tsupport χ
    · exact hχ.contDiffAt.mul ((DiscAtlas.contDiffOn_coeff hs A.smooth).contDiffAt (φ.open_target.mem_nhds (hχs hz).1))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with w hw
      rw [hg]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
  have hgc : HasCompactSupport g := hχc.mul_right
  have hus : ContDiff ℝ ∞ (cauchyT nodeKS_J g) := contDiff_cauchyT hgs hgc
  have hud : ∀ z, dbar nodeKS_J (cauchyT nodeKS_J g) z = g z := dbar_cauchyT nodeKS_J_sq (hgs.of_le (by simp)) hgc
  -- the polynomial
  set P : Polynomial ℂ := Lagrange.interpolate (hZ.toFinset.image φ) id (cauchyT nodeKS_J g) with hP
  have hPe : ∀ p ∈ Z, P.eval (φ p) = cauchyT nodeKS_J g (φ p) := fun p hp =>
    Lagrange.eval_interpolate_at_node (v := id) _ (injOn_id _) (Finset.mem_image_of_mem φ (hZ.mem_toFinset.2 hp))
  have hPd : ∀ z, DifferentiableAt ℂ (fun z => P.eval z) z := fun z => P.differentiableAt
  have hPs : ContDiff ℝ ∞ (fun z => P.eval z) := by
    have h1 : ContDiff ℂ ∞ (fun z => P.eval z) := (P.differentiable (𝕜 := ℂ)).contDiff
    exact h1.restrict_scalars ℝ
  -- the field
  set f : ℂ → ℂ := fun z => χ z * (cauchyT nodeKS_J g z - P.eval z) with hf
  have hfs : ContDiff ℝ ∞ f := hχ.mul (hus.sub hPs)
  have hf0 : ∀ z ∉ tsupport χ, f z = 0 := fun z hz => by
    rw [hf]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  set K : Set X.S := φ.symm '' tsupport χ with hK
  have hKc : IsClosed K :=
    (hχc.isCompact.image_of_continuousOn (φ.continuousOn_symm.mono fun z hz => (hχs hz).1)).isClosed
  have hV0 : ∀ p ∉ K, extV φ f p = 0 := fun p hp => by
    by_cases hps : p ∈ φ.source
    · rw [extV_on f hps, hf0 _ fun h => hp ⟨φ p, h, φ.left_inv hps⟩, map_zero]
    · exact extV_off f hps
  have hKs : K ⊆ φ.source := by
    rintro _ ⟨z, hz, rfl⟩; exact φ.map_target (hχs hz).1
  have hV0e : ∀ p ∉ K, extV φ f =ᶠ[𝓝 p] fun _ => 0 := fun p hp => by
    filter_upwards [hKc.isOpen_compl.mem_nhds hp] with q hq using hV0 q hq
  have hVs : SmoothVectorField (extV φ f) := smoothVectorField_of_read (F := ℂ) fun x => by
    by_cases hx : x ∈ φ.source
    · refine ⟨φ, hs, hx, hfs.contDiffAt.congr_of_eventuallyEq ?_⟩
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with z hz using readV_extV hs f hz
    · obtain ⟨ψ, hψ, hx'⟩ := exists_holChart X X.j x
      refine ⟨ψ, hψ.smoothChart, hx', (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        ((readV_congr ψ hx' (hV0e x fun h => hx (hKs h))).trans (Eventually.of_forall fun z => ?_))⟩
      exact map_zero (dc ψ (ψ.symm z))
  obtain ⟨S, hS⟩ := exists_isDbar k hVs
  have hSc := (isDbar_iff_coeff hVs S).1 hS
  refine ⟨S, ⟨_, ⟨hVs, fun p hp => ?_⟩, hS⟩, h.eqOn fun p hp => ?_, K, ?_, hKc, fun p hp => ?_⟩
  · by_cases hps : p ∈ φ.source
    · rw [extV_on f hps, hf]; dsimp only; rw [hPe p hp, sub_self, mul_zero, map_zero]
    · exact extV_off f hps
  · -- the equation on the open part
    have hp1 := hχ1' p (h.sub hp)
    have hps : p ∈ φ.source := hCs (h.sub hp)
    have hφ₀ := h.holChart
    have hps₀ : p ∈ (φ.restrOpen C₀ h.isOpen).source := ⟨hps, hp⟩
    have h1 : readV φ (extV φ f) =ᶠ[𝓝 (φ p)] fun z => cauchyT nodeKS_J g z - P.eval z := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hps), hp1] with z hz hz1
      rw [readV_extV hs f hz, hf]; dsimp only; rw [hz1, one_mul]
    have h0 : dbar nodeKS_J (readV φ (extV φ f)) (φ p) = coeff φ S.val (φ p) := hSc _ hφ₀ p hps₀
    have h2 : coeff φ S.val (φ p) = coeff φ A.val (φ p) := by
      rw [← h0, dbar_congr h1, DiscAtlas.dbar_sub' (hus.differentiable (by simp) _)
        (hPs.differentiable (by simp) _), hud, nodeKS_dbar_holo (hPd _), sub_zero, hg]
      dsimp only
      rw [hp1.self_of_nhds, one_mul]
    exact (val_eq_ext hφ₀ S hps₀ (s := coeff φ A.val) h2.symm).trans
      (val_eq_ext hφ₀ A hps₀ (s := coeff φ A.val) rfl).symm
  · rintro _ ⟨z, hz, rfl⟩; exact (hχs hz).2
  · obtain ⟨ψ, hψ, hx'⟩ := exists_holChart X k p
    have h1 : readV ψ (extV φ f) =ᶠ[𝓝 (ψ p)] fun _ => 0 :=
      (readV_congr ψ hx' (hV0e p hp)).trans (Eventually.of_forall fun z => map_zero (dc ψ (ψ.symm z)))
    have h2 : coeff ψ S.val (ψ p) = 0 := by
      rw [← hSc ψ hψ p hx', dbar_congr h1, nodeKS_dbar_holo (differentiableAt_const _)]
    rw [val_eq_ext hψ S hx' (s := fun _ => 0) h2.symm, extE_on _ hx']
    ext1 v
    simp only [ContinuousLinearMap.comp_apply, conjL_apply, zero_mul, map_zero]
    rfl

end ClosedPart

/-! ## The representatives -/

/-- **Every class has a representative which vanishes on finitely many disjoint closed parts of `S`.** -/
theorem exists_vanishing_representative_closed {Z : Set X.S} (hZ : Z.Finite) {ι : Type} [Finite ι]
    {φ : ι → OpenPartialHomeomorph X.S ℂ} {C C₀ : ι → Set X.S} (h : ∀ i, ClosedPart k (φ i) (C i) (C₀ i))
    (hd : ∀ i i', i ≠ i' → Disjoint (C i) (C i')) (A : Omega01 k) :
    ∃ B : Omega01 k, A - B ∈ imDbar k Z ∧ ∀ i, ∀ p ∈ C i, B.val p = 0 := by
  classical
  have := Fintype.ofFinite ι
  have hOo : ∀ i, IsOpen (⋃ i' ∈ {i' | i' ≠ i}, C i')ᶜ := fun i =>
    ((toFinite _).isClosed_biUnion fun i' _ => (h i').isCompact.isClosed).isOpen_compl
  have hCO : ∀ i, C i ⊆ (⋃ i' ∈ {i' | i' ≠ i}, C i')ᶜ := fun i p hp h => by
    obtain ⟨i', hi', h2⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hd i' i hi') h2 hp
  choose S hS h1 K hKO hK h0 using fun i => (h i).exists_dbar hZ (hOo i) (hCO i) A
  refine ⟨A - ∑ i, S i, ?_, fun i p hp => ?_⟩
  · rw [sub_sub_cancel]; exact Submodule.sum_mem _ fun i _ => hS i
  · have h2 : ∀ i', i' ≠ i → p ∉ K i' := fun i' hi h =>
      hKO i' h (mem_iUnion₂.2 ⟨i, Ne.symm hi, hp⟩)
    have h3 : (A - ∑ i, S i).val p = A.val p - (∑ i, S i).val p := rfl
    rw [h3, DiscAtlas.sum_val, Finset.sum_eq_single i (fun i' _ hi' => h0 i' p (h2 i' hi'))
      (fun h => (h (Finset.mem_univ _)).elim), h1 i p hp, sub_self]

/-! ## The family -/

/-- **An effective family of structures which is constant on a set `C`**, if every class has a representative which vanishes
on `C`. -/
theorem exists_effectiveFamily_of_representatives (X : NodalSurface m) {Z : Set X.S} (hZ : Z.Finite)
    (hker : ∀ V ∈ Gamma0 Z, IsDbar X.j V (0 : Omega01 X.j).val → V = 0) (C : Set X.S)
    (hrep : ∀ A : Omega01 X.j, ∃ B : Omega01 X.j, A - B ∈ imDbar X.j Z ∧ ∀ p ∈ C, B.val p = 0) :
    ∃ (d : ℕ) (J : (Fin d → ℝ) → AlmostComplexStructure E2 X.S) (hJ : ∀ᶠ v in 𝓝 0, SmoothJ J v),
      J 0 = X.j ∧ Represents Z (ksHalf J hJ.self_of_nhds) ∧ ∀ v, ∀ p ∈ C, (J v).J p = X.j.J p := by
  classical
  obtain ⟨𝒜⟩ := exists_discAtlas X.j hZ
  have hfin : FiniteDimensional ℂ (H1 X.j Z) := 𝒜.finiteDimensional_H1 hker
  let E : Type := Fin (Module.finrank ℂ (H1 X.j Z)) → ℂ
  let b := Module.finBasis ℂ (H1 X.j Z)
  let ε : E ≃ₗ[ℂ] H1 X.j Z := b.equivFun.symm
  have hrep : ∀ i, ∃ B : Omega01 X.j, H1.mk X.j Z B = b i ∧ ∀ p ∈ C, B.val p = 0 := fun i => by
    obtain ⟨A, hA⟩ := Submodule.mkQ_surjective (imDbar X.j Z) (b i)
    obtain ⟨B, h1, h2⟩ := hrep A
    exact ⟨B, ((Submodule.Quotient.eq _).2 h1).symm.trans hA, h2⟩
  choose B hB hB0 using hrep
  let s : E →ₗ[ℂ] Omega01 X.j := Fintype.linearCombination ℂ B
  have hs : ∀ v, s v = ∑ i, v i • B i := fun v => Fintype.linearCombination_apply ℂ B v
  have hsε : ∀ v, H1.mk X.j Z (s v) = ε v := fun v => by
    rw [hs, b.equivFun_symm_apply]
    simp only [H1.mk, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (hB i)
  have hs0 : ∀ v, ∀ p ∈ C, (s v).val p = 0 := fun v p hp => by
    rw [hs, DiscAtlas.sum_val]
    refine Finset.sum_eq_zero fun i _ => ?_
    ext1 w; rw [Omega01.smul_apply, hB0 i p hp]; simp
  have key := eventually_bijective_ks s hZ hker
    (fun v hv => ε.map_eq_zero_iff.1 ((hsε v).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 hv)))
    (fun A => ⟨ε.symm (H1.mk _ _ A), (Submodule.Quotient.mk_eq_zero _).1 (by
      refine (map_sub (imDbar X.j Z).mkQ _ _).trans (sub_eq_zero.2 ?_)
      exact ((hsε _).trans (ε.apply_symm_apply _)).symm)⟩)
  -- real coordinates
  let e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] E :=
    (Module.finBasis ℝ E).equivFun.symm.toContinuousLinearEquiv
  have he0 : e 0 = 0 := map_zero e
  let J : (Fin (Module.finrank ℝ E) → ℝ) → AlmostComplexStructure E2 X.S := fun v => famJ (halfI s) (e v)
  have hJ' : ∀ᶠ v in 𝓝 (0 : Fin (Module.finrank ℝ E) → ℝ), ∃ hv : SmoothJ (famJ (halfI s)) (e v),
      Bijective (ks (famJ (halfI s)) Z hv) := by
    have h1 : Tendsto e (𝓝 0) (𝓝 0) := by simpa only [he0] using e.continuous.tendsto 0
    filter_upwards [h1.eventually key] with v ⟨h2, h3⟩ using ⟨smoothJ_famJ h2, h3⟩
  have hsm : ∀ v, SmoothJ (famJ (halfI s)) (e v) → SmoothJ J v := fun v h =>
    SmoothFamilyAt.comp (τ := e) h e.contDiff.contDiffAt
  have hJ : ∀ᶠ v in 𝓝 0, SmoothJ J v := hJ'.mono fun v ⟨h, _⟩ => hsm v h
  have hJ0 : J 0 = X.j := by
    change famJ (halfI s) (e 0) = X.j
    rw [he0, famJ_zero]
  refine ⟨_, J, hJ, hJ0, ?_, fun v p hp => ?_⟩
  · refine represents_ksHalf ?_ _ ?_
    · rw [hJ0]; exact hker
    · obtain ⟨h1, h2⟩ := hJ'.self_of_nhds
      have h3 : ∀ δ, ks J Z hJ.self_of_nhds δ = ks (famJ (halfI s)) Z h1 (e δ) := fun δ => by
        refine congrArg (H1.mk (J 0) Z) (Omega01.ext fun x w => ?_)
        have a1 : HasFDerivAt (fun v => (famJ (halfI s) v).J x) _ (e 0) :=
          ((SmoothFamilyAt.contDiffAt h1 x).differentiableAt (by simp)).hasFDerivAt
        have a2 := (a1.comp (0 : Fin (Module.finrank ℝ E) → ℝ) e.hasFDerivAt).fderiv
        rw [KSfield_apply, KSfield_apply]
        exact congrArg (fun L => L δ w) a2
      have h4 : ⇑(ks J Z hJ.self_of_nhds) = ks (famJ (halfI s)) Z h1 ∘ e := funext h3
      rw [h4]
      exact h2.comp e.bijective
  · refine famJ_eq_of_zero _ ?_
    ext1 w
    change ((I / 2 : ℂ) • s (e v)).val p w = 0
    rw [Omega01.smul_apply, hs0 (e v) p hp]; simp

/-- **An effective family of structures which is constant on finitely many disjoint closed parts of `S`.** -/
theorem exists_effectiveFamily_closed (X : NodalSurface m) {Z : Set X.S} (hZ : Z.Finite)
    (hker : ∀ V ∈ Gamma0 Z, IsDbar X.j V (0 : Omega01 X.j).val → V = 0) {ι : Type} [Finite ι]
    {φ : ι → OpenPartialHomeomorph X.S ℂ} {C C₀ : ι → Set X.S} (h : ∀ i, ClosedPart X.j (φ i) (C i) (C₀ i))
    (hd : ∀ i i', i ≠ i' → Disjoint (C i) (C i')) :
    ∃ (d : ℕ) (J : (Fin d → ℝ) → AlmostComplexStructure E2 X.S) (hJ : ∀ᶠ v in 𝓝 0, SmoothJ J v),
      J 0 = X.j ∧ Represents Z (ksHalf J hJ.self_of_nhds) ∧ ∀ v, ∀ i, ∀ p ∈ C i, (J v).J p = X.j.J p := by
  obtain ⟨d, J, hJ, h1, h2, h3⟩ := exists_effectiveFamily_of_representatives X hZ hker (⋃ i, C i) fun A => by
    obtain ⟨B, a1, a2⟩ := exists_vanishing_representative_closed hZ h hd A
    exact ⟨B, a1, fun p hp => by obtain ⟨i, hi⟩ := mem_iUnion.1 hp; exact a2 i p hi⟩
  exact ⟨d, J, hJ, h1, h2, fun v i p hp => h3 v p (mem_iUnion_of_mem i hp)⟩

end GWMemoir.General
