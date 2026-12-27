import SFT.Perturbation.LocalCompactness

/-!
Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021): **Theorem 15.3.9** (Transversal Extension Theorem, pp. 694, 697–699), with the compactness from **Theorem 5.2.2** (p. 210).

# Extension of a perturbation over an open set of the groupoid with compact solution set

Theorem 15.3.9 assumes that the solution set of `f` over the whole groupoid is compact and that `f` has the reflexive local compactness property (Definition 12.4.3) at every point.  Here both conditions are weakened, for
multisections in a class given by germs (`MultisectionGermClass`):

* the solution set is compact over an **open saturated set** `M`: `|S_f ∩ M|` is compact.  In the application `M` lies over a union of connected components of the orbit space, and the solution set over all of `X` is not compact;
* no condition of local compactness is needed, since the points `x` with `f(x) ∈ θ Λ` are smooth points, and there it follows from the contraction germ (`exists_nhds_isCompact_closure_auxLe`).  In particular no auxiliary norm occurs.

Main statements:

* `exists_generalPosition_of_isCompact_of_smooth`: steps (b)–(d) of the proof, a small perturbation off `Z` in general position;
* `exists_cutoff_of_isCompact_inter`: step (a), the extension by zero of a multisection given near the solutions along `Z`;
* **`exists_extension_generalPosition_inter`**: both steps together.  In the application `Z = ∂X`.

The proofs are those of `exists_generalPosition_of_isCompact`, `exists_cutoff_of_isCompact` and `exists_extension_generalPosition` with these changes.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter MeasureTheory

noncomputable section

namespace Polyfold

universe u

namespace SBLocalization

open StrongBundle MPolyfold

variable {A : SEP.{u}}

/-! ### Steps (b)–(d) -/

set_option maxHeartbeats 1600000 in
-- one choice of the parameter for general position, compactness and confinement
/-- **Steps (b)–(d) of the proof of Theorem 15.3.9 for a class.**  Let `X` be tame with sc-smooth bump functions, `f` an sc-Fredholm section functor with tame germ data, `𝒞` a class with families off the set `Z`.  Let `Λ₁` be
of the class over the open saturated `V₁` such that `K = {x ∈ V₁ | f(x) ∈ θ Λ₁, θ ∈ [0, 1]}` has compact orbit set and `(f, Λ₁)` is in general position at the points of `V₁ ∩ Z`.  Then there are an open saturated `U`,
`K ⊆ U ⊆ V₁`, an open saturated `O ⊇ Z` and an sc⁺-multisection `Λ` which over `U` is of the class, such that `Λ = Λ₁` over `U ∩ O`; the solutions `x ∈ U` of `f(x) ∈ θ Λ`, `θ ∈ [0, 1]`, have compact orbit set, those in `Z`
are the points of `K ∩ Z`; and `(f, Λ)` is in general position at every `x ∈ U` with `Λ(f(x)) > 0`. -/
theorem exists_generalPosition_of_isCompact_of_smooth (𝒞 : MultisectionGermClass A) (hX : A.X.IsTame)
    (hbump : A.X.PObj.AdmitsBumpFunctions) {f : A.Obj → A.W}
    (hf : A.E.IsScFredholmSectionFunctor f) (hft : A.B.IsScFredholmSectionTame f)
    {Z : Set A.Obj} (hfam : 𝒞.HasFamilies f Z)
    {V₁ : Set A.Obj} (hV₁ : IsOpen V₁) (hV₁s : A.X.IsSaturated V₁) {Λ₁ : A.W → ℚ≥0}
    (hΛ₁ : 𝒞.IsOver V₁ Λ₁) (hK : IsCompact (A.X.π '' (scaledSol f (Icc 0 1) Λ₁ ∩ V₁)))
    (hgp : ∀ x : A.X.PObj.Level 1, A.X.PObj.levelVal 1 x ∈ V₁ ∩ Z →
      0 < Λ₁ (f (A.X.PObj.levelVal 1 x)) → IsReducedOntoAtPt f Λ₁ x) :
    ∃ (U O : Set A.Obj) (Λ : A.W → ℚ≥0), IsOpen U ∧ A.X.IsSaturated U ∧
      scaledSol f (Icc 0 1) Λ₁ ∩ V₁ ⊆ U ∧ U ⊆ V₁ ∧ IsOpen O ∧ A.X.IsSaturated O ∧ Z ⊆ O ∧
      IsScPlusMultisection A Λ ∧ 𝒞.IsOver U Λ ∧ (∀ w, A.P w ∈ U ∩ O → Λ w = Λ₁ w) ∧
      IsCompact (A.X.π '' (scaledSol f (Icc 0 1) Λ ∩ U)) ∧
      scaledSol f (Icc 0 1) Λ ∩ U ∩ Z = scaledSol f (Icc 0 1) Λ₁ ∩ V₁ ∩ Z ∧
      ∀ x ∈ U, 0 < Λ (f x) → IsInGeneralPositionAt f Λ x := by
  classical
  have hsec : IsSection A.P f := hft.isScSmooth.1
  set C := scaledSol f (Icc 0 1) Λ₁ ∩ V₁ with hCdef
  have hCs : A.X.IsSaturated C := isSaturated_scaledSol_inter hf hV₁s hΛ₁.1
  have hCcl : IsClosed C := isClosed_of_isCompact_image_π hCs hK
  have hCV : C ⊆ V₁ := inter_subset_right
  -- a multisection on all of `W` equal to `Λ₁` near `C`
  obtain ⟨ψ, hψ, hψφ, -, hψV, Q, hQo, hQs, hCQ, hQV, hψ1⟩ :=
    exists_cutoff_functor hbump hV₁ hV₁s hK hCV
  set Λ₀ := multisectionSmulFun ψ Λ₁ with hΛ₀def
  have hΛ₀ : IsScPlusMultisection A Λ₀ := isScPlusMultisection_cutoff hV₁s hΛ₁.1
    (fun x hx => 𝒞.hasRepNear (hΛ₁.2 x hx)) hψ hψφ hψV
  have hΛ₀Q : ∀ w, A.P w ∈ Q → Λ₀ w = Λ₁ w := fun w hw => by
    rw [hΛ₀def]
    unfold multisectionSmulFun
    rw [hψ1 _ hw, multisectionSmul_one]
  have hsolQ : ∀ Θ, ∀ x ∈ Q, (x ∈ scaledSol f Θ Λ₀ ↔ x ∈ scaledSol f Θ Λ₁) := fun Θ x hx =>
    mem_scaledSol_congr fun w hw => hΛ₀Q w (by rw [hw]; exact hx)
  have h1I : ({1} : Set ℝ) ⊆ Icc 0 1 := by
    rintro _ rfl; exact ⟨zero_le_one, le_rfl⟩
  -- the support of `Λ₀ ∘ f` in `C`
  set T : Set A.Obj := C ∩ scaledSol f {1} Λ₀ with hTdef
  have hTcl : IsClosed T := hCcl.inter (isClosed_scaledSol hft isCompact_singleton hΛ₀)
  have hTs : A.X.IsSaturated T :=
    EpGroupoid.isSaturated_inter hCs (isSaturated_scaledSol hf hΛ₀.1)
  have hTc : IsCompact (A.X.π '' T) := isCompact_image_π_of_subset hK hTcl hTs inter_subset_left
  have hTpos : ∀ x ∈ T, 0 < Λ₀ (f x) := fun x hx => (mem_scaledSol_one hsec).1 hx.2
  have hTC : ∀ x ∈ Q, 0 < Λ₀ (f x) → x ∈ T := fun x hx h => by
    have h1 := (mem_scaledSol_one hsec).2 h
    exact ⟨⟨(hsolQ _ x hx).1 (scaledSol_mono h1I _ h1), hQV hx⟩, h1⟩
  -- one family of the class with (15.1) along `T`
  have h𝓕 : IsFamilyClass (A := A) fun ℓ Φ => (∀ t, IsScPlusMultisection A (Φ t)) ∧
      IsLinearFamily Φ ∧ (∀ t, Disjoint (domSupp (Φ t)) Z) ∧ ∃ V' : Set A.Obj, IsOpen V' ∧
        A.X.IsSaturated V' ∧ C ⊆ V' ∧ V' ⊆ V₁ ∧ ∀ t : Fin ℓ → ℝ, 𝒞.IsOver V' (Φ t) :=
    { isScPlus := fun _ _ h => h.1
      isLinear := fun _ _ h => h.2.1
      zero := ⟨fun _ => isScPlusMultisection_zeroMultisection A, isLinearFamily_zero,
        fun _ => by rw [domSupp_zeroMultisection]; exact empty_disjoint _,
        V₁, hV₁, hV₁s, hCV, Subset.rfl, fun _ =>
          ⟨(isWFunctor_zeroMultisection A).isWFunctorOn _, fun x _ => 𝒞.zero x⟩⟩
      add := by
        rintro ℓ ℓ' Φ Φ' ⟨h1, h2, h3, V, hV, hVs, hCV', hVV, h4⟩
          ⟨h1', h2', h3', V', hV', hVs', hCV'', -, h4'⟩
        refine ⟨fun t => definition_13_2_9 (h1 _) (h1' _), h2.famAdd h2', fun t => ?_, V ∩ V',
          hV.inter hV', EpGroupoid.isSaturated_inter hVs hVs', subset_inter hCV' hCV'',
          inter_subset_left.trans hVV, fun t =>
            ⟨(definition_13_2_9 (h1 _) (h1' _)).1.isWFunctorOn _, fun x hx =>
              𝒞.add ((h4 _).2 x hx.1) ((h4' _).2 x hx.2)⟩⟩
        exact Disjoint.mono_left (domSupp_multisectionAdd_subset _ _)
          (disjoint_union_left.2 ⟨h3 _, h3' _⟩) }
  obtain ⟨ℓ, Φ, ⟨hΦ, hΦl, hΦZ, V₂, hV₂, hV₂s, hCV₂, -, hΦV⟩, hon⟩ :=
    exists_family_of_compact h𝓕 hX hbump hf hft hΛ₀ hTc hTpos (fun x hx => by
      have hxQ : A.X.PObj.levelVal 1 x ∈ Q := hCQ hx.1
      have hpos₁ : 0 < Λ₁ (f (A.X.PObj.levelVal 1 x)) := by
        rw [← hΛ₀Q _ (by rw [hsec]; exact hxQ)]; exact hTpos _ hx
      have hrep := 𝒞.hasRepNear (hΛ₁.2 _ (hCV hx.1))
      have heq : EqNear Λ₀ Λ₁ (A.X.PObj.levelVal 1 x) := ⟨Q, hQo, hxQ, hΛ₀Q⟩
      by_cases hxZ : A.X.PObj.levelVal 1 x ∈ Z
      · exact ⟨0, _, h𝓕.zero, IsParamOntoAtRel.of_reducedOnto
          ((hgp x ⟨hCV hx.1, hxZ⟩ hpos₁).congr hf hrep heq) isLinearFamily_zero⟩
      · obtain ⟨V', ℓ, Φ, hV', hV's, hCV', hV'V, hΦ, hΦl, hΦZ, hon⟩ :=
          hfam V₁ Λ₁ C hV₁ hV₁s hΛ₁ hCs hK hCV x hx.1 hxZ hpos₁
        obtain ⟨ψ', hψ', hψφ', -, hψV', Q', hQo', hQs', hCQ', hQV', hψ1'⟩ :=
          exists_cutoff_functor hbump hV' hV's hK hCV'
        have hsc : ∀ t, IsScPlusMultisection A (multisectionSmulFun ψ' (Φ t)) := fun t =>
          isScPlusMultisection_cutoff hV's (hΦ t).1 (fun x hx => 𝒞.hasRepNear ((hΦ t).2 x hx))
            hψ' hψφ' hψV'
        have he : ∀ t w, A.P w ∈ Q' → multisectionSmulFun ψ' (Φ t) w = Φ t w := fun t w hw => by
          unfold multisectionSmulFun
          rw [hψ1' _ hw, multisectionSmul_one]
        refine ⟨ℓ, fun t => multisectionSmulFun ψ' (Φ t), ⟨hsc,
          isLinearFamily_cutoff hΦl hψ' hψV', fun t => ?_, Q', hQo', hQs', hCQ', hQV'.trans hV'V,
          fun t => ((hΦ t).mono hQV').congr hQo' (he t)⟩, hon.congr hf hrep heq
            ⟨Q', hQo', hCQ' hx.1, he⟩⟩
        refine disjoint_left.2 fun z hz hzZ => ?_
        have hz' := domSupp_multisectionSmulFun_subset _ _ hz
        exact disjoint_left.1 (hΦZ t) hz'.1 ⟨hψV' hz'.2, hzZ⟩)
  -- the sums
  have hsum : ∀ t, IsScPlusMultisection A (multisectionAdd Λ₀ (Φ t)) := fun t =>
    definition_13_2_9 hΛ₀ (hΦ t)
  have hsum0 : multisectionAdd Λ₀ (Φ 0) = Λ₀ := by
    rw [hΦl.apply_zero, multisectionAdd_zeroMultisection hΛ₀]
  set V₃ : Set A.Obj := V₂ ∩ Q with hV₃def
  have hCV₃ : C ⊆ V₃ := subset_inter hCV₂ hCQ
  -- compactness for small `t`
  obtain ⟨U, P, hUo, hUs, hCU, hUV, hPc, hPV, hPev⟩ :=
    exists_nhds_scaledSol_subset_saturation_of_smooth hf hft.toIsScFredholmSection hΛ₀ hΦ hΦl (hV₂.inter hQo)
      (EpGroupoid.isSaturated_inter hV₂s hQs) hK hCV₃ fun x hx =>
        mem_smoothSet_of_mem_scaledSol hft.toIsScFredholmSection (𝒞.hasRepNear (hΛ₁.2 x hx.2)) hx.1
  -- general position near `T`
  set l : Filter (Fin ℓ → ℝ) := 𝓝 0 ⊓ ae volume with hl
  obtain ⟨G₀, hG₀o, hG₀s, hTG₀, hG₀⟩ := exists_nhds_of_isCompact_image (l := l)
    (p := fun t y => 0 < multisectionAdd Λ₀ (Φ t) (f y) →
      IsInGeneralPositionAt f (multisectionAdd Λ₀ (Φ t)) y)
    (fun t φ h hpos => isInGeneralPositionAt_of_mor hf (hsum t) φ
      (h (by rw [← comp_tgt_eq_src hf (hsum t) φ]; exact hpos))) hTc (fun z hz => by
      have hz1 := mem_levelSet_one_of_pos hf hΛ₀ (hTpos z hz)
      have e := A.X.PObj.levelVal_levelMk 1 z hz1
      obtain ⟨V, hVo, hzV, δ, hδ, CV, hCV0, hV⟩ := exists_local_paramGP_rel hX hf hft hΛ₀ hΦ
        (hon (A.X.PObj.levelMk 1 z hz1) (by rw [e]; exact hz))
      rw [e] at hzV
      refine ⟨V, hVo, hzV, ?_⟩
      have h1 : ∀ᶠ t in l, ‖t‖ < δ := Filter.Eventually.filter_mono inf_le_left
        ((continuous_norm.tendsto' (0 : Fin ℓ → ℝ) 0 norm_zero).eventually (gt_mem_nhds hδ))
      have h2 : ∀ᶠ t in l, t ∉ CV := Filter.Eventually.filter_mono inf_le_right
        (measure_eq_zero_iff_ae_notMem.1 hCV0)
      filter_upwards [h1, h2] with t ht1 ht2 using hV t ht1 ht2)
  -- no solutions near `P ∖ U`, and no support near `P ∖ G₀`
  have hstab : ∀ Θ : Set ℝ, IsCompact Θ → ∀ P' : Set A.Obj, IsCompact P' →
      (∀ z ∈ P', z ∉ scaledSol f Θ Λ₀) → ∃ G : Set A.Obj, IsOpen G ∧ A.X.IsSaturated G ∧ P' ⊆ G ∧
        ∀ᶠ t in l, ∀ y ∈ G, y ∉ scaledSol f Θ (multisectionAdd Λ₀ (Φ t)) := by
    intro Θ hΘ P' hP' hz
    have hinv : ∀ (t : Fin ℓ → ℝ) (φ : A.Mor),
        A.X.src φ ∉ scaledSol f Θ (multisectionAdd Λ₀ (Φ t)) →
          A.X.tgt φ ∉ scaledSol f Θ (multisectionAdd Λ₀ (Φ t)) := fun t φ h h' => h (by
      have := A.X.isSaturated_iff.1 (isSaturated_scaledSol hf (Θ := Θ) (hsum t).1) (A.X.inv φ)
        (by rw [A.X.src_inv]; exact h')
      rwa [A.X.tgt_inv] at this)
    refine exists_nhds_of_isCompact_image hinv (hP'.image A.X.continuous_π) fun z hzP => ?_
    obtain ⟨Q₁, hQ₁, hzQ₁, ε, hε, h⟩ := exists_nhds_notMem_scaledSol hft hΘ hΛ₀ hΦl
      (z := z) (by rw [hsum0]; exact hz z hzP)
    refine ⟨Q₁, hQ₁, hzQ₁, Filter.Eventually.filter_mono inf_le_left ?_⟩
    filter_upwards [(continuous_norm.tendsto' (0 : Fin ℓ → ℝ) 0 norm_zero).eventually
      (gt_mem_nhds hε)] with t ht using h t ht
  obtain ⟨G₁, -, hG₁s, hPG₁, hG₁⟩ := hstab (Icc 0 1) isCompact_Icc (P \ U) (hPc.diff hUo)
    fun z hz h => hz.2 (hCU ⟨(hsolQ _ z (hPV hz.1).2).1 h, hQV (hPV hz.1).2⟩)
  obtain ⟨G₂, -, hG₂s, hPG₂, hG₂⟩ := hstab {1} isCompact_singleton (P \ G₀) (hPc.diff hG₀o)
    fun z hz h => hz.2 (hTG₀ (hTC z (hPV hz.1).2 ((mem_scaledSol_one hsec).1 h)))
  -- the choice of the parameter
  obtain ⟨t, htP, ht0, ht1, ht2⟩ := exists_of_eventually_nhds_inf_ae
    ((Filter.Eventually.filter_mono inf_le_left hPev).and (hG₀.and (hG₁.and hG₂)))
  set Λ := multisectionAdd Λ₀ (Φ t) with hΛdef
  have hUQ : U ⊆ Q := hUV.trans inter_subset_right
  have hsatΛ : ∀ Θ, A.X.IsSaturated (scaledSol f Θ Λ) := fun Θ =>
    isSaturated_scaledSol hf (hsum t).1
  have hOeq : ∀ w, A.P w ∈ U ∩ (domSupp (Φ t))ᶜ → Λ w = Λ₁ w := fun w hw => by
    rw [hΛdef, multisectionAdd_eq_left_of_notMem_domSupp hΛ₀ (hΦ t) hw.2, hΛ₀Q w (hUQ hw.1)]
  have hKeq : scaledSol f (Icc 0 1) Λ ∩ U = scaledSol f (Icc 0 1) Λ ∩ A.X.saturation P := by
    refine Subset.antisymm (fun y hy => ⟨hy.1, htP ⟨hy.2, hy.1⟩⟩) ?_
    rintro y ⟨hy, p, hpP, hpy⟩
    obtain ⟨φ, hφs, hφt⟩ := A.X.π_eq_π_iff.1 hpy
    have hp : p ∈ scaledSol f (Icc 0 1) Λ := by
      rw [← hsatΛ]; exact ⟨y, hy, hpy.symm⟩
    by_cases hpU : p ∈ U
    · exact ⟨hy, by rw [← hφt]; exact A.X.isSaturated_iff.1 hUs φ (by rw [hφs]; exact hpU)⟩
    · exact absurd hp (ht1 p (hPG₁ ⟨hpP, hpU⟩))
  refine ⟨U, (domSupp (Φ t))ᶜ, Λ, hUo, hUs, hCU, fun x hx => hQV (hUQ hx),
    isClosed_closure.isOpen_compl, EpGroupoid.isSaturated_compl _ (isSaturated_domSupp (hΦ t).1),
    fun z hz h => disjoint_left.1 (hΦZ t) h hz, hsum t, ⟨(hsum t).1.isWFunctorOn _, fun x hx =>
      𝒞.add (𝒞.congr (hΛ₁.2 x (hQV (hUQ hx))) ⟨Q, hQo, hUQ hx, hΛ₀Q⟩)
        ((hΦV t).2 x (hUV hx).1)⟩, hOeq, ?_, ?_, ?_⟩
  · have hPs : IsCompact (A.X.π '' A.X.saturation P) := by
      have e : A.X.π '' A.X.saturation P = A.X.π '' P := image_preimage_eq _ A.X.surjective_π
      rw [e]; exact hPc.image A.X.continuous_π
    have hPcl : IsClosed (A.X.saturation P) :=
      isClosed_of_isCompact_image_π (A.X.isSaturated_saturation P) hPs
    rw [hKeq]
    exact isCompact_image_π_of_subset hPs
      ((isClosed_scaledSol hft isCompact_Icc (hsum t)).inter hPcl)
      (EpGroupoid.isSaturated_inter (hsatΛ _) (A.X.isSaturated_saturation P)) inter_subset_right
  · have hmem : ∀ y ∈ U, y ∈ Z → (y ∈ scaledSol f (Icc 0 1) Λ ↔ y ∈ scaledSol f (Icc 0 1) Λ₁) :=
      fun y hyU hyZ => mem_scaledSol_congr fun w hw => hOeq w (by
        rw [hw]; exact ⟨hyU, fun h => disjoint_left.1 (hΦZ t) h hyZ⟩)
    ext y
    constructor
    · rintro ⟨⟨hy, hyU⟩, hyZ⟩
      exact ⟨⟨(hmem y hyU hyZ).1 hy, hQV (hUQ hyU)⟩, hyZ⟩
    · rintro ⟨hy, hyZ⟩
      exact ⟨⟨(hmem y (hCU hy) hyZ).2 hy.1, hCU hy⟩, hyZ⟩
  · intro y hyU hpos
    have hy1 := (mem_scaledSol_one hsec).2 hpos
    obtain ⟨p, hpP, hpy⟩ := htP ⟨hyU, scaledSol_mono h1I _ hy1⟩
    have hp : p ∈ scaledSol f {1} Λ := by
      rw [← hsatΛ]; exact ⟨y, hy1, hpy.symm⟩
    have hpG : p ∈ G₀ := by
      by_contra hn
      exact ht2 p (hPG₂ ⟨hpP, hn⟩) hp
    refine ht0 y ?_ hpos
    rw [← hG₀s]; exact ⟨p, hpG, hpy⟩

/-! ### Step (a) -/

set_option maxHeartbeats 1600000 in
-- the cut-off, the class over the new open set, and the solutions of the cut-off multisection
/-- **Step (a) of the proof of Theorem 15.3.9 for a class.**  Let `f` be an sc-Fredholm section functor with tame germ data, `M` an open saturated set for which `S_f ∩ M` has compact orbit set, `Z` a saturated set (`Z = ∂X` in
the text), and let the class `𝒞` have cut-off functions.  Let `Λ` be of the class over the open saturated `V₀`, which contains the zeros of `f` in `M ∩ Z`, and let the solutions `B = {x ∈ V₀ ∩ Z | f(x) ∈ θ Λ, θ ∈ [0, 1]}`
along `Z` lie in `M` and have compact orbit set.  Then there are an open saturated `V₁ ⊆ M` containing `S_f ∩ M` and `Λ₁` of the class over `V₁`, equal to `Λ` over an open saturated `W ⊇ B`, such that the solutions `x ∈ V₁` of
`f(x) ∈ θ Λ₁`, `θ ∈ [0, 1]`, have compact orbit set, and those in `Z` are the points of `B`. -/
theorem exists_cutoff_of_isCompact_inter (𝒞 : MultisectionGermClass A)
    (hbump : A.X.PObj.AdmitsBumpFunctions) {f : A.Obj → A.W}
    (hf : A.E.IsScFredholmSectionFunctor f) (hft : A.B.IsScFredholmSectionTame f)
    {M : Set A.Obj} (hM : IsOpen M) (hMs : A.X.IsSaturated M)
    (hS : IsCompact (A.X.π '' (solutionSet A.P f ∩ M))) (hcut : 𝒞.HasCutoffs) {Z : Set A.Obj}
    (hZs : A.X.IsSaturated Z) {V₀ : Set A.Obj} (hV₀ : IsOpen V₀)
    (hV₀s : A.X.IsSaturated V₀) {Λ : A.W → ℚ≥0} (hΛ : 𝒞.IsOver V₀ Λ)
    (hSV : solutionSet A.P f ∩ M ∩ Z ⊆ V₀)
    (hB : IsCompact (A.X.π '' (scaledSol f (Icc 0 1) Λ ∩ V₀ ∩ Z)))
    (hBM : scaledSol f (Icc 0 1) Λ ∩ V₀ ∩ Z ⊆ M) :
    ∃ (V₁ W : Set A.Obj) (Λ₁ : A.W → ℚ≥0), IsOpen V₁ ∧ A.X.IsSaturated V₁ ∧ V₁ ⊆ M ∧
      solutionSet A.P f ∩ M ⊆ V₁ ∧ 𝒞.IsOver V₁ Λ₁ ∧
      IsOpen W ∧ A.X.IsSaturated W ∧ W ⊆ V₀ ∩ V₁ ∧ scaledSol f (Icc 0 1) Λ ∩ V₀ ∩ Z ⊆ W ∧
      (∀ w, A.P w ∈ W → Λ₁ w = Λ w) ∧
      IsCompact (A.X.π '' (scaledSol f (Icc 0 1) Λ₁ ∩ V₁)) ∧
      scaledSol f (Icc 0 1) Λ₁ ∩ V₁ ∩ Z = scaledSol f (Icc 0 1) Λ ∩ V₀ ∩ Z := by
  classical
  have hsec : IsSection A.P f := hft.isScSmooth.1
  set B := scaledSol f (Icc 0 1) Λ ∩ V₀ ∩ Z with hBdef
  set S := solutionSet A.P f ∩ M with hSdef
  have hBs : A.X.IsSaturated B :=
    EpGroupoid.isSaturated_inter (isSaturated_scaledSol_inter hf hV₀s hΛ.1) hZs
  have hBcl : IsClosed B := isClosed_of_isCompact_image_π hBs hB
  have hBV : B ⊆ V₀ := fun x hx => hx.1.2
  have hSM : S ⊆ M := inter_subset_right
  have hSs : A.X.IsSaturated S := by
    refine EpGroupoid.isSaturated_inter ?_ hMs
    have e : solutionSet A.P f = scaledSol f (Icc 0 1) (zeroMultisection A) := by
      ext x
      exact ⟨fun h => mem_scaledSol_of_isZeroAt h
        ((isScPlusMultisection_zeroMultisection A).hasRepNear x), isZeroAt_of_mem_scaledSol_zero⟩
    rw [e]
    exact isSaturated_scaledSol hf (isWFunctor_zeroMultisection A)
  -- a multisection on all of `W` equal to `Λ` near `B`
  obtain ⟨ψ, hψ, hψφ, -, hψV, Q, hQo, hQs, hBQ, hQV, hψ1⟩ :=
    exists_cutoff_functor hbump hV₀ hV₀s hB hBV
  set Λ₀ := multisectionSmulFun ψ Λ with hΛ₀def
  have hΛ₀ : IsScPlusMultisection A Λ₀ := isScPlusMultisection_cutoff hV₀s hΛ.1
    (fun x hx => 𝒞.hasRepNear (hΛ.2 x hx)) hψ hψφ hψV
  have hΛ₀Q : ∀ w, A.P w ∈ Q → Λ₀ w = Λ w := fun w hw => by
    rw [hΛ₀def]
    unfold multisectionSmulFun
    rw [hψ1 _ hw, multisectionSmul_one]
  have hsolQ : ∀ x ∈ Q, (x ∈ scaledSol f (Icc 0 1) Λ₀ ↔ x ∈ scaledSol f (Icc 0 1) Λ) :=
    fun x hx => mem_scaledSol_congr fun w hw => hΛ₀Q w (by rw [hw]; exact hx)
  have hΛ₀0 : multisectionAdd Λ₀ (zeroMultisection A) = Λ₀ := multisectionAdd_zeroMultisection hΛ₀
  -- a neighbourhood `U₂` of `B` with solutions in a compact set
  obtain ⟨U₂, P, hU₂, hU₂s, hBU₂, hU₂V, hPc, hPV, hPev⟩ :=
    exists_nhds_scaledSol_subset_saturation_of_smooth hf hft.toIsScFredholmSection hΛ₀ (ℓ := 0)
      (fun _ => isScPlusMultisection_zeroMultisection A) isLinearFamily_zero (hQo.inter hM)
      (EpGroupoid.isSaturated_inter hQs hMs) hB (subset_inter hBQ hBM) fun x hx =>
        mem_smoothSet_of_mem_scaledSol hft.toIsScFredholmSection (𝒞.hasRepNear (hΛ.2 x hx.1.2)) hx.1.1
  have hP0 : U₂ ∩ scaledSol f (Icc 0 1) Λ₀ ⊆ A.X.saturation P := by
    have := hPev.self_of_nhds
    rwa [hΛ₀0] at this
  have hU₂V₀ : U₂ ⊆ V₀ := fun x hx => hQV (hU₂V hx).1
  have hPs : IsCompact (A.X.π '' A.X.saturation P) := by
    have e : A.X.π '' A.X.saturation P = A.X.π '' P := image_preimage_eq _ A.X.surjective_π
    rw [e]; exact hPc.image A.X.continuous_π
  have hPM : A.X.saturation P ⊆ M := EpGroupoid.saturation_subset_of_isSaturated (X := A.X) hMs
    fun x hx => (hPV hx).2
  -- the compact set `C`
  set C := A.X.saturation P ∪ S with hCdef
  have hCs : A.X.IsSaturated C := isSaturated_union (A.X.isSaturated_saturation P) hSs
  have hCc : IsCompact (A.X.π '' C) := by
    rw [hCdef, image_union]; exact hPs.union hS
  have hCcl : IsClosed C := isClosed_of_isCompact_image_π hCs hCc
  have hBC : B ⊆ C := fun x hx =>
    Or.inl (hP0 ⟨hBU₂ hx, (hsolQ x (hBQ hx)).2 hx.1.1⟩)
  have hCM : C ⊆ M := union_subset hPM hSM
  -- the cut-off function
  obtain ⟨V, χ, hVo, hVs, hCV, hχφ, hχfn, hχ01, ⟨O₀, hO₀, hCO₀, hχ0⟩, O₁, hO₁, hCO₁, hχ1⟩ :=
    hcut C (C ∩ U₂ᶜ) B hCs hCc
      (EpGroupoid.isSaturated_inter hCs (EpGroupoid.isSaturated_compl _ hU₂s))
      (hCcl.inter hU₂.isClosed_compl) hBs hBcl
      (disjoint_left.2 fun x hx hxB => hx.2 (hBU₂ hxB))
  -- saturated versions of `O₀`, `O₁`
  have hsatO : ∀ (O : Set A.Obj) (a : ℝ), (∀ x ∈ O ∩ V, χ x = a) →
      A.X.saturation (O ∩ V) ⊆ V ∧ ∀ x ∈ A.X.saturation (O ∩ V), χ x = a := by
    intro O a h
    refine ⟨EpGroupoid.saturation_subset_of_isSaturated (X := A.X) hVs inter_subset_right, ?_⟩
    rintro x ⟨y, hy, hyx⟩
    obtain ⟨φ, hφs, hφt⟩ := A.X.π_eq_π_iff.1 hyx
    rw [← hφt, hχφ φ (by rw [hφs]; exact hy.2), hφs]
    exact h y hy
  obtain ⟨hO₀V, hχ0'⟩ := hsatO O₀ 0 hχ0
  obtain ⟨-, hχ1'⟩ := hsatO O₁ 1 hχ1
  set O₀' := A.X.saturation (O₀ ∩ V)
  set O₁' := A.X.saturation (O₁ ∩ V)
  have hO₀' : IsOpen O₀' := A.X.isOpen_saturation (hO₀.inter hVo)
  have hO₁' : IsOpen O₁' := A.X.isOpen_saturation (hO₁.inter hVo)
  set V₁ : Set A.Obj := (V ∩ M) ∩ (U₂ ∪ O₀') with hV₁def
  have hV₁ : IsOpen V₁ := (hVo.inter hM).inter (hU₂.union hO₀')
  have hV₁s : A.X.IsSaturated V₁ := EpGroupoid.isSaturated_inter
    (EpGroupoid.isSaturated_inter hVs hMs) (isSaturated_union hU₂s (A.X.isSaturated_saturation _))
  have hCV₁ : C ⊆ V₁ := fun x hx => ⟨⟨hCV hx, hCM hx⟩, by
    by_cases h : x ∈ U₂
    · exact Or.inl h
    · exact Or.inr (A.X.subset_saturation _ ⟨hCO₀ ⟨hx, hx, h⟩, hCV hx⟩)⟩
  -- the cut-off multisection
  set χ' : A.Obj → ℝ := U₂.indicator χ with hχ'def
  set Λ₁ := multisectionSmulFun χ' Λ with hΛ₁def
  have hχ'0 : ∀ x ∈ O₀', χ' x = 0 := fun x hx => by
    by_cases h : x ∈ U₂
    · rw [hχ'def, indicator_of_mem h]; exact hχ0' x hx
    · rw [hχ'def, indicator_of_notMem h]
  have hΛ₁z : ∀ w, A.P w ∈ O₀' → Λ₁ w = zeroMultisection A w := fun w hw => by
    rw [hΛ₁def]
    unfold multisectionSmulFun
    rw [hχ'0 _ hw, multisectionSmul_zero]
  have hΛ₁U : ∀ w, A.P w ∈ U₂ → Λ₁ w = multisectionSmulFun χ Λ w := fun w hw =>
    multisectionSmulFun_congr (indicator_of_mem hw _) fun _ _ => rfl
  have hover : 𝒞.IsOver V₁ Λ₁ := by
    refine ⟨?_, fun x hx => ?_⟩
    · rintro ⟨⟨φ, w⟩, hq⟩ h1 -
      have hq' : A.P w = A.X.src φ := hq
      have hφV : A.X.src φ ∈ V₁ := by rw [← hq']; exact h1
      refine multisectionSmulFun_μ ?_ (fun h0 u => hΛ.1.apply_μ hV₀s ?_ u) hq'
      · by_cases h : A.X.src φ ∈ U₂
        · rw [hχ'def, indicator_of_mem h, indicator_of_mem (A.X.isSaturated_iff.1 hU₂s φ h),
            hχφ φ hφV.1.1]
        · have h' : A.X.tgt φ ∉ U₂ := A.X.isSaturated_iff.1
            (EpGroupoid.isSaturated_compl _ hU₂s) φ h
          rw [hχ'def, indicator_of_notMem h, indicator_of_notMem h']
      · by_contra h
        exact h0 (indicator_of_notMem (fun h' => h (hU₂V₀ h')) _)
    · rcases hx.2 with h | h
      · exact 𝒞.congr (𝒞.smul (hχfn x hx.1.1) (hΛ.2 x (hU₂V₀ h))) ⟨U₂, hU₂, h, hΛ₁U⟩
      · exact 𝒞.congr (𝒞.zero x) ⟨O₀', hO₀', h, hΛ₁z⟩
  -- its solutions
  have hsol1 : ∀ x ∈ V₁, x ∈ U₂ → x ∈ scaledSol f (Icc 0 1) Λ₁ → x ∈ scaledSol f (Icc 0 1) Λ :=
    fun x hx hxU h => mem_scaledSol_of_smulFun (hχ01 x hx.1.1) (𝒞.hasRepNear (hΛ.2 x (hU₂V₀ hxU)))
      ((mem_scaledSol_congr fun w hw => hΛ₁U w (by rw [hw]; exact hxU)).1 h)
  have hsol2 : ∀ x ∈ V₁, x ∉ U₂ → x ∈ scaledSol f (Icc 0 1) Λ₁ → x ∈ S := fun x hx hxU h =>
    ⟨isZeroAt_of_mem_scaledSol_zero ((mem_scaledSol_congr fun w hw =>
      hΛ₁z w (by rw [hw]; exact hx.2.resolve_left hxU)).1 h), hx.1.2⟩
  have hsolC : scaledSol f (Icc 0 1) Λ₁ ∩ V₁ ⊆ C := by
    rintro x ⟨h, hx⟩
    by_cases hxU : x ∈ U₂
    · exact Or.inl (hP0 ⟨hxU, (hsolQ x (hU₂V hxU).1).2 (hsol1 x hx hxU h)⟩)
    · exact Or.inr (hsol2 x hx hxU h)
  have hWsub : U₂ ∩ (O₁' ∩ (V ∩ M)) ⊆ V₀ ∩ V₁ := fun x hx => ⟨hU₂V₀ hx.1, hx.2.2, Or.inl hx.1⟩
  have hBW : B ⊆ U₂ ∩ (O₁' ∩ (V ∩ M)) := fun x hx => ⟨hBU₂ hx, A.X.subset_saturation _
    ⟨hCO₁ ⟨hBC hx, hx⟩, hCV (hBC hx)⟩, hCV (hBC hx), hBM hx⟩
  have hΛ₁W : ∀ w, A.P w ∈ U₂ ∩ (O₁' ∩ (V ∩ M)) → Λ₁ w = Λ w := fun w hw => by
    rw [hΛ₁U w hw.1]
    unfold multisectionSmulFun
    rw [hχ1' _ hw.2.1, multisectionSmul_one]
  refine ⟨V₁, U₂ ∩ (O₁' ∩ (V ∩ M)), Λ₁, hV₁, hV₁s, fun x hx => hx.1.2,
    fun x hx => hCV₁ (Or.inr hx), hover, hU₂.inter (hO₁'.inter (hVo.inter hM)),
    EpGroupoid.isSaturated_inter hU₂s (EpGroupoid.isSaturated_inter
      (A.X.isSaturated_saturation _) (EpGroupoid.isSaturated_inter hVs hMs)), hWsub, hBW, hΛ₁W,
    ?_, ?_⟩
  · -- the solutions are closed: compare with a multisection on all of `W` near `C`
    obtain ⟨ψ', hψ', hψφ', -, hψV', Q', -, -, hCQ', hQV', hψ1'⟩ :=
      exists_cutoff_functor hbump hV₁ hV₁s hCc hCV₁
    have hsc : IsScPlusMultisection A (multisectionSmulFun ψ' Λ₁) :=
      isScPlusMultisection_cutoff hV₁s hover.1 (fun x hx => 𝒞.hasRepNear (hover.2 x hx))
        hψ' hψφ' hψV'
    have he : ∀ x ∈ C, (x ∈ scaledSol f (Icc 0 1) (multisectionSmulFun ψ' Λ₁) ↔
        x ∈ scaledSol f (Icc 0 1) Λ₁) := fun x hx => mem_scaledSol_congr fun w hw => by
      unfold multisectionSmulFun
      rw [hw, hψ1' x (hCQ' hx), multisectionSmul_one]
    have e : scaledSol f (Icc 0 1) Λ₁ ∩ V₁ =
        C ∩ scaledSol f (Icc 0 1) (multisectionSmulFun ψ' Λ₁) := by
      ext x
      exact ⟨fun h => ⟨hsolC h, (he x (hsolC h)).2 h.1⟩,
        fun h => ⟨(he x h.1).1 h.2, hCV₁ h.1⟩⟩
    rw [e]
    exact isCompact_image_π_of_subset hCc
      (hCcl.inter (isClosed_scaledSol hft isCompact_Icc hsc))
      (EpGroupoid.isSaturated_inter hCs (isSaturated_scaledSol hf hsc.1)) inter_subset_left
  · ext x
    constructor
    · rintro ⟨⟨h, hx⟩, hxZ⟩
      by_cases hxU : x ∈ U₂
      · exact ⟨⟨hsol1 x hx hxU h, hU₂V₀ hxU⟩, hxZ⟩
      · have hxS := hsol2 x hx hxU h
        have hxV₀ := hSV ⟨hxS, hxZ⟩
        exact ⟨⟨mem_scaledSol_of_isZeroAt hxS.1 (𝒞.hasRepNear (hΛ.2 x hxV₀)), hxV₀⟩, hxZ⟩
    · intro hx
      exact ⟨⟨(mem_scaledSol_congr fun w hw => hΛ₁W w (by rw [hw]; exact hBW hx)).2 hx.1.1,
        hCV₁ (hBC hx)⟩, hx.2⟩

/-! ### Both steps -/

/-- **Theorem 15.3.9 for a class of multisections over an open set with compact solution set.**  Let `X` be tame with sc-smooth bump functions, `f` an sc-Fredholm section functor with tame germ data, `M` an open saturated set for
which `S_f ∩ M` has compact orbit set, `Z` closed and saturated (`Z = ∂X` in the text), and `𝒞` a class with cut-off functions and with families off `Z`.  Let `Λ` be of the class over the open saturated `V₀ ⊇ S_f ∩ M ∩ Z`, let
`B = {x ∈ V₀ ∩ Z | f(x) ∈ θ Λ, θ ∈ [0, 1]}` lie in `M` and have compact orbit set, and let `(f, Λ)` be in general position at the points of `V₀ ∩ Z`.  Then there are an open saturated `U` with `(S_f ∩ M) ∪ B ⊆ U ⊆ M`, an open
saturated `W` with `U ∩ Z ⊆ W ⊆ V₀`, and an sc⁺-multisection `Λ'`, of the class over `U`, such that
(1) `Λ' = Λ` over `U ∩ W`;
(2) the solutions `x ∈ U` of `f(x) ∈ θ Λ'`, `θ ∈ [0, 1]`, have compact orbit set, and those in `Z` are the points of `B`;
(3) `(f, Λ')` is in general position at every `x ∈ U` with `Λ'(f(x)) > 0`. -/
theorem exists_extension_generalPosition_inter (𝒞 : MultisectionGermClass A) (hX : A.X.IsTame)
    (hbump : A.X.PObj.AdmitsBumpFunctions) {f : A.Obj → A.W}
    (hf : A.E.IsScFredholmSectionFunctor f) (hft : A.B.IsScFredholmSectionTame f)
    {M : Set A.Obj} (hM : IsOpen M) (hMs : A.X.IsSaturated M)
    (hS : IsCompact (A.X.π '' (solutionSet A.P f ∩ M))) {Z : Set A.Obj} (hZ : IsClosed Z)
    (hZs : A.X.IsSaturated Z) (hcut : 𝒞.HasCutoffs) (hfam : 𝒞.HasFamilies f Z)
    {V₀ : Set A.Obj} (hV₀ : IsOpen V₀) (hV₀s : A.X.IsSaturated V₀) {Λ : A.W → ℚ≥0}
    (hΛ : 𝒞.IsOver V₀ Λ) (hSV : solutionSet A.P f ∩ M ∩ Z ⊆ V₀)
    (hB : IsCompact (A.X.π '' (scaledSol f (Icc 0 1) Λ ∩ V₀ ∩ Z)))
    (hgp : ∀ x : A.X.PObj.Level 1, A.X.PObj.levelVal 1 x ∈ V₀ ∩ Z →
      0 < Λ (f (A.X.PObj.levelVal 1 x)) → IsReducedOntoAtPt f Λ x)
    (hBM : scaledSol f (Icc 0 1) Λ ∩ V₀ ∩ Z ⊆ M) :
    ∃ (U W : Set A.Obj) (Λ' : A.W → ℚ≥0), IsOpen U ∧ A.X.IsSaturated U ∧ U ⊆ M ∧
      solutionSet A.P f ∩ M ⊆ U ∧ scaledSol f (Icc 0 1) Λ ∩ V₀ ∩ Z ⊆ U ∧
      IsOpen W ∧ A.X.IsSaturated W ∧ W ⊆ V₀ ∧ U ∩ Z ⊆ W ∧
      IsScPlusMultisection A Λ' ∧ 𝒞.IsOver U Λ' ∧ (∀ w, A.P w ∈ U ∩ W → Λ' w = Λ w) ∧
      IsCompact (A.X.π '' (scaledSol f (Icc 0 1) Λ' ∩ U)) ∧
      scaledSol f (Icc 0 1) Λ' ∩ U ∩ Z = scaledSol f (Icc 0 1) Λ ∩ V₀ ∩ Z ∧
      ∀ x ∈ U, 0 < Λ' (f x) → IsInGeneralPositionAt f Λ' x := by
  have hsec : IsSection A.P f := hft.isScSmooth.1
  obtain ⟨V₁, W₁, Λ₁, hV₁, hV₁s, hV₁M, hSV₁, hover, hW₁, hW₁s, hW₁V, hBW₁, hΛ₁W, hKc, hKZ⟩ :=
    exists_cutoff_of_isCompact_inter 𝒞 hbump hf hft hM hMs hS hcut hZs hV₀ hV₀s hΛ hSV hB hBM
  obtain ⟨U, O, Λ', hU, hUs, hKU, hUV, hO, hOs, hZO, hsc, hover', heq, hc, hcZ, hgp'⟩ :=
    exists_generalPosition_of_isCompact_of_smooth 𝒞 hX hbump hf hft hfam hV₁ hV₁s hover hKc
      fun x hx hpos => by
        have hxK : A.X.PObj.levelVal 1 x ∈ scaledSol f (Icc 0 1) Λ₁ ∩ V₁ ∩ Z :=
          ⟨⟨scaledSol_mono (by rintro _ rfl; exact ⟨zero_le_one, le_rfl⟩) _
            ((mem_scaledSol_one hsec).2 hpos), hx.1⟩, hx.2⟩
        rw [hKZ] at hxK
        have hxW := hBW₁ hxK
        rw [hΛ₁W _ (by rw [hsec]; exact hxW)] at hpos
        exact (hgp x ⟨hxK.1.2, hx.2⟩ hpos).congr hf (𝒞.hasRepNear (hΛ.2 _ hxK.1.2))
          ⟨W₁, hW₁, hxW, hΛ₁W⟩
  have hBU : scaledSol f (Icc 0 1) Λ ∩ V₀ ∩ Z ⊆ U := fun x hx =>
    hKU (by rw [← hKZ] at hx; exact hx.1)
  set W := W₁ ∩ O with hWdef
  have hBW : scaledSol f (Icc 0 1) Λ ∩ V₀ ∩ Z ⊆ W := fun x hx => ⟨hBW₁ hx, hZO hx.2⟩
  have hD : IsClosed (Z ∩ Wᶜ) := hZ.inter (hW₁.inter hO).isClosed_compl
  have hWs : A.X.IsSaturated W := EpGroupoid.isSaturated_inter hW₁s hOs
  have hsub : scaledSol f (Icc 0 1) Λ' ∩ (U ∩ (Z ∩ Wᶜ)ᶜ) = scaledSol f (Icc 0 1) Λ' ∩ U := by
    refine Subset.antisymm (fun x hx => ⟨hx.1, hx.2.1⟩) fun x hx => ⟨hx.1, hx.2, fun h => h.2 ?_⟩
    apply hBW
    rw [← hKZ, ← hcZ]
    exact ⟨hx, h.1⟩
  refine ⟨U ∩ (Z ∩ Wᶜ)ᶜ, W, Λ', hU.inter hD.isOpen_compl, EpGroupoid.isSaturated_inter hUs
    (EpGroupoid.isSaturated_compl _ (EpGroupoid.isSaturated_inter hZs
      (EpGroupoid.isSaturated_compl _ hWs))), fun x hx => hV₁M (hUV hx.1), fun x hx => ⟨?_, ?_⟩,
    fun x hx => ⟨hBU hx, fun h => h.2 (hBW hx)⟩, hW₁.inter hO, hWs,
    fun x hx => (hW₁V hx.1).1, fun x hx => ?_, hsc, hover'.mono inter_subset_left,
    fun w hw => ?_, ?_, ?_, fun x hx => hgp' x hx.1⟩
  · exact hKU ⟨mem_scaledSol_of_isZeroAt hx.1 (𝒞.hasRepNear (hover.2 x (hSV₁ hx))), hSV₁ hx⟩
  · intro h
    have hxV₀ := hSV ⟨hx, h.1⟩
    exact h.2 (hBW ⟨⟨mem_scaledSol_of_isZeroAt hx.1 (𝒞.hasRepNear (hΛ.2 x hxV₀)), hxV₀⟩, h.1⟩)
  · by_contra h
    exact hx.1.2 ⟨hx.2, h⟩
  · rw [heq w ⟨hw.1.1, hw.2.2⟩, hΛ₁W w hw.2.1]
  · rw [hsub]; exact hc
  · rw [hsub, hcZ, hKZ]

end SBLocalization

end Polyfold
