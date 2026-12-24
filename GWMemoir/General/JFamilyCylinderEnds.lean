import GWMemoir.General.JFamilyLocalStructures

/-!
# The ends of a family of sections over `[0, 1] × X`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the paragraph after Remark 1.13; HWZ, *Polyfold and
Fredholm Theory*, proof of Corollary 15.4.4.

Let `F` be a section over `[0, 1] × X` which near the end `t = i`, `i ∈ {0, 1}`, is the constant family `(t, x) ↦ (t, f(x))`,
and let `Λ̃` be an sc⁺-multisection which is `Λ` over the end.  Then the oriented solution sets of `(F, Λ̃)` near the end and of
`(f, Λ)` match, with the sign `(-1)^{i+1}`.

## Main results

* `exists_matched_structures_of_eqOn`: the matching local branching structures;
* **`exists_areMatchedAt_of_eqOn`**: the matching oriented structures, for canonical orientations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter Module

noncomputable section

namespace GWMemoir.General

open Polyfold Polyfold.SBLocalization Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold
  Polyfold.Linearization15 Polyfold.EpGroupoid Polyfold.SEP Polyfold.UnitCube

universe u

variable {A : SEP.{u}}

/-- The positive frames of the sheets agree. -/
theorem transferKernelBranching_frames {f g : A.Obj → A.W} {Λ Λ' : A.W → ℚ≥0} {V : Set A.Obj}
    (hf : A.B.IsScFredholmSection f) (hg : A.B.IsScFredholmSection g)
    (hV : IsOpen V) (hfg : EqOn f g V) (hΛ : ∀ w, A.P w ∈ V → Λ w = Λ' w) (hP : IsSection A.P f)
    (hsec : A.B.HasScPlusSectionsThrough) {o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf y hy}
    {o' : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx g hg y hy} (ho : OrientationsAgreeOn V hf hg o o') {x : A.Obj}
    (K : KernelBranching A f Λ x) (hU : K.U ⊆ V) (i : K.ι) {y : A.Obj} (hy : y ∈ K.M i)
    (v : Fin (K.dim i) → A.X.PObj.TangentSpace) (hv : v ∈ K.frames hf hsec o i y) :
    v ∈ (transferKernelBranching hf.isScSmooth hV hfg hΛ hP K hU).frames hg hsec o' i y := by
  have h := transferKernelBranching_orTangent hf hg hV hfg hΛ hP hsec ho K hU i hy
  have h1 : (K.orTangent hf hsec o i y).IsPos v := OrTangent.isPos_mk.2 hv
  rw [h] at h1
  exact OrTangent.isPos_mk.1 h1

set_option maxHeartbeats 1600000 in
/-- **Matching local branching structures near an end.**  `F(t, x) = (t, f(x))` on an open `V ⊇ {i} × X`, and `Λ̃ = Λ''` over
`V` for an sc⁺-multisection `Λ''` to which the statement for the constant family applies. -/
theorem exists_matched_structures_of_eqOn (hd : ∀ x, A.X.PObj.degIndex x = 0) {f : A.Obj → A.W}
    (hf : A.E.IsScFredholmSectionFunctor f) (hft : A.B.IsScFredholmSectionTame f)
    {Λ'' : (A.cubeSEP 1).W → ℚ≥0} {Λ₀ Λ₁ : A.W → ℚ≥0} (hΛ'' : IsScPlusMultisection (A.cubeSEP 1) Λ'')
    (h0 : ∀ w, ((cubeVal w).1.1 0 : ℝ) = 0 → Λ'' w = Λ₀ (cubeVal w).2)
    (h1 : ∀ w, ((cubeVal w).1.1 0 : ℝ) = 1 → Λ'' w = Λ₁ (cubeVal w).2)
    (honto : IsBoundaryFaceOnto (cubeLiftEp (n := 1) f hf.1.1.1) (cubeGlue Λ₀ Λ₁))
    {i : unitInterval} (hi : (i : ℝ) = 0 ∨ (i : ℝ) = 1) {Λ : A.W → ℚ≥0}
    (hΛi : ∀ w, ((cubeVal w).1.1 0 : ℝ) = i → Λ'' w = Λ (cubeVal w).2)
    {V : Set (A.cubeSEP 1).Obj} (hV : IsOpen V) (hVi : ∀ x : A.Obj, (((fun _ => i), x) : (A.cubeSEP 1).Obj) ∈ V)
    {x : A.Obj} (hx : 0 < Λ (f x)) (S : ℕ → Set (Set A.Obj))
    (hS₁ : ∀ d N, A.X.PObj.IsSubmanifoldOfDim N d → x ∈ N → ∃ V : Set A.Obj, IsOpen V ∧ x ∈ V ∧ N ∩ V ∈ S d)
    (hS₂ : ∀ d N V, N ∈ S d → IsOpen V → N ∩ V ∈ S d) :
    ∃ (K' : KernelBranching (A.cubeSEP 1) (cubeLiftEp (n := 1) f hf.1.1.1) Λ'' ((fun _ => i), x))
      (K : KernelBranching A f Λ x) (e : K'.ι ≃ K.ι), K'.U ⊆ V ∧
      (∀ j, K'.σ j = K.σ (e j)) ∧
      (∀ y, y ∈ K.U → (((fun _ => i), y) : (A.cubeSEP 1).Obj) ∈ K'.U) ∧
      (∀ j, K.M (e j) = {y | (((fun _ => i), y) : (A.cubeSEP 1).Obj) ∈ K'.M j}) ∧
      (∀ j, (A.cubeSEP 1).X.PObj.boundaryStratum (K'.M j) = (cubeFaceIncl A (fun _ => i)).obj '' K.M (e j)) ∧
      (∀ j, K'.dim j = K.dim (e j) + 1) ∧
      (∀ j, ∀ y ∈ K.O, (((fun _ => i), y) : (A.cubeSEP 1).Obj) ∈ K'.O →
        cubeVal (K'.s j ((fun _ => i), y)) = (((fun _ => i), y), K.s (e j) y)) ∧
      ∀ j, K.M (e j) ∈ S (K.dim (e j)) := by
  have := MPolyfold.paracompactSpace_prod (cubePolyfold 1) A.X.PObj
  have := MPolyfold.paracompactSpace_prod (cubePolyfold 1) A.X.PMor
  let q : Fin 1 → unitInterval := fun _ => i
  obtain ⟨K₁, K₀, e, hσ, hU, -, hM, hstr, hdim, hs, hcls⟩ :=
    exists_matched_kernel_branching_of_class hd hf hft hΛ'' h0 h1 honto hi hΛi hx S hS₁ hS₂
  obtain ⟨I₀, V₀, hI₀, hV₀, hqI₀, hxV₀, hsub⟩ :=
    isOpen_prod_iff.1 (K₁.isOpen_U.inter hV) q x ⟨K₁.mem_U, hVi x⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI₀ q hqI₀
  set I : Set (Fin 1 → unitInterval) := {t | |(t 0 : ℝ) - i| < ε} with hIdef
  have hIo : IsOpen I :=
    isOpen_lt (continuous_abs.comp ((continuous_subtype_val.comp (continuous_apply 0)).sub continuous_const))
      continuous_const
  have hIc : IsConnected I := isConnected_cubeNhd i hε
  have hqI : q ∈ I := by
    change |(i : ℝ) - i| < ε
    rw [sub_self, abs_zero]; exact hε
  have hII₀ : I ⊆ I₀ := fun t ht => hball (by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro a
    rw [Subsingleton.elim a 0, Subtype.dist_eq, Real.dist_eq]
    exact ht)
  obtain ⟨R, hR⟩ := A.X.theorem_7_1_13 x (hV₀.inter K₀.isOpen_U) ⟨hxV₀, K₀.mem_U⟩
  let R' : (A.cubeSEP 1).X.NaturalRep ((q, x) : (A.cubeSEP 1).Obj) :=
    EpGroupoid.NaturalRep.cubeProd (X := A.X) (n := 1) R hIo hIc hqI
  have hR' : R'.U ⊆ K₁.U ∩ V := fun p hp => hsub ⟨hII₀ hp.1, (hR hp.2).1⟩
  have hRK : R.U ⊆ K₀.U := fun y hy => (hR hy).2
  refine ⟨K₁.restrictRep R' fun p hp => (hR' hp).1, K₀.restrictRep R hRK, e, fun p hp => (hR' hp).2, hσ,
    fun y hy => ⟨hqI, hy⟩, fun j => ?_, fun j => ?_, hdim, hs, fun j => hS₂ _ _ _ (hcls j) R.isOpen_U⟩
  · change K₀.M (e j) ∩ R.U = _
    rw [hM j]
    ext y
    exact ⟨fun h => ⟨h.1, hqI, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  · change (A.cubeSEP 1).X.PObj.boundaryStratum (K₁.M j ∩ R'.U) = (cubeFaceIncl A q).obj '' (K₀.M (e j) ∩ R.U)
    rw [MPolyfold.boundaryStratum_inter_isOpen R'.isOpen_U, hstr j]
    ext p
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hp⟩
      exact ⟨y, ⟨hy, hp.2⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hyR⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hqI, hyR⟩

set_option maxHeartbeats 1600000 in
/-- **The oriented solution sets match near an end** (proof of Corollary 15.4.4), for the canonical orientations given by `o` of
`f` and by an orientation `o'` of `F` which near the end is the product orientation `oc`. -/
theorem exists_areMatchedAt_of_eqOn (hd : ∀ x, A.X.PObj.degIndex x = 0) {f : A.Obj → A.W}
    (hf : A.E.IsScFredholmSectionFunctor f) (hft : A.B.IsScFredholmSectionTame f) {m : ℕ} (P : OrientedSolution A f m)
    {F : (A.cubeSEP 1).Obj → (A.cubeSEP 1).W} (hF : (A.cubeSEP 1).E.IsScFredholmSectionFunctor F)
    {Λ' Λ'' : (A.cubeSEP 1).W → ℚ≥0} {Λ₀ Λ₁ : A.W → ℚ≥0} (hΛ'' : IsScPlusMultisection (A.cubeSEP 1) Λ'')
    (h0 : ∀ w, ((cubeVal w).1.1 0 : ℝ) = 0 → Λ'' w = Λ₀ (cubeVal w).2)
    (h1 : ∀ w, ((cubeVal w).1.1 0 : ℝ) = 1 → Λ'' w = Λ₁ (cubeVal w).2)
    (honto : IsBoundaryFaceOnto (cubeLiftEp (n := 1) f hf.1.1.1) (cubeGlue Λ₀ Λ₁))
    {i : unitInterval} {ε : ℝ} (hi : ((i : ℝ) = 0 ∧ ε = -1) ∨ ((i : ℝ) = 1 ∧ ε = 1))
    (hΛi : ∀ w, ((cubeVal w).1.1 0 : ℝ) = i → Λ'' w = P.Λ (cubeVal w).2)
    {V : Set (A.cubeSEP 1).Obj} (hV : IsOpen V) (hVi : ∀ x : A.Obj, (((fun _ => i), x) : (A.cubeSEP 1).Obj) ∈ V)
    (hFf : EqOn (cubeLiftEp (n := 1) f hf.1.1.1) F V) (hΛV : ∀ w, (A.cubeSEP 1).P w ∈ V → Λ'' w = Λ' w)
    {T' : (A.cubeSEP 1).Obj → (A.cubeSEP 1).X.PObj.OrTangent →₀ ℚ}
    (hΘ' : (A.cubeSEP 1).X.IsBranchedEpSubgroupoid (fun z => (Λ' (F z) : ℚ)))
    {hsec : A.B.HasScPlusSectionsThrough} {o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf.2 y hy}
    {hsec' : (A.cubeSEP 1).B.HasScPlusSectionsThrough}
    {oc : ∀ z (hz : z ∈ (A.cubeSEP 1).X.PObj.smoothSet), Orx (cubeLiftEp (n := 1) f hf.1.1.1)
      (isScFredholmSectionFunctor_cubeLiftEp (n := 1) hf hft).2 z hz}
    {o' : ∀ z (hz : z ∈ (A.cubeSEP 1).X.PObj.smoothSet), Orx F hF.2 z hz}
    (hP : IsKernelCanonical P.Λ hf.2 hsec o P.T) (hT' : IsKernelCanonical Λ' hF.2 hsec' o' T')
    (hconv : CylinderKernelFrameConvention hf.2 hsec o
      (isScFredholmSectionFunctor_cubeLiftEp (n := 1) hf hft).2 hsec' oc (fun _ => i))
    (ho : OrientationsAgreeOn V (isScFredholmSectionFunctor_cubeLiftEp (n := 1) hf hft).2 hF.2 oc o') :
    ∀ x ∈ EpGroupoid.supp (fun z => (P.Λ (f z) : ℚ)),
      ∃ (C : A.X.OrientedTameStructure (m + 1) (fun z => (P.Λ (f z) : ℚ)) x)
        (C' : (A.cubeSEP 1).X.OrientedTameStructure (m + 1 + 1) (fun z => (Λ' (F z) : ℚ)) ((fun _ => i), x))
        (hCT' : C'.Represents T') (hS : ∀ j, C.M j ∈ (A.baseEP.epFormsInftyEval (m + 1)).sheets),
        C.Represents P.T ∧ AreMatchedAt (fun _ => i) C C' hΘ' hCT' hS ε := by
  classical
  intro x hx
  have hpos : 0 < P.Λ (f x) := by
    have h : (0 : ℚ) < (P.Λ (f x) : ℚ) := hx
    exact_mod_cast h
  have hi' : (i : ℝ) = 0 ∨ (i : ℝ) = 1 := hi.imp (fun h => h.1) (fun h => h.1)
  let S : ℕ → Set (Set A.Obj) := fun d => {N | d = m + 1 → N ∈ (A.baseEP.epFormsInftyEval (m + 1)).sheets}
  have hS₁ : ∀ d N, A.X.PObj.IsSubmanifoldOfDim N d → x ∈ N →
      ∃ V : Set A.Obj, IsOpen V ∧ x ∈ V ∧ N ∩ V ∈ S d := fun d N hN hxN => by
    by_cases hdm : d = m + 1
    · subst hdm
      obtain ⟨V, hV, hxV, hNV⟩ :=
        EpGroupoid.FormEval.exists_mem_sheets (F := A.baseEP.epFormsInftyEval (m + 1)) hN hxN
      exact ⟨V, hV, hxV, fun _ => hNV⟩
    · exact ⟨univ, isOpen_univ, mem_univ _, fun h => absurd h hdm⟩
  have hS₂ : ∀ d N V, N ∈ S d → IsOpen V → N ∩ V ∈ S d := fun d N V hN hV hdm =>
    EpGroupoid.FormEval.inter_mem_sheets (hN hdm) hV
  obtain ⟨K₁, K, e, hKV, hσ, hU, hM, hstr, hKd, hKs, hcls⟩ :=
    exists_matched_structures_of_eqOn hd hf hft hΛ'' h0 h1 honto hi' hΛi hV hVi hpos S hS₁ hS₂
  have hfC := isScFredholmSectionFunctor_cubeLiftEp (n := 1) hf hft
  set K' := transferKernelBranching hfC.2.isScSmooth hV hFf hΛV hfC.1.1.1 K₁ hKV with hK'
  obtain ⟨C₀, hC₀⟩ := P.loc x hx
  have hn : ∀ j, K.dim j = m + 1 := fun j => by
    have hxs : x ∈ A.X.PObj.smoothSet := K.smooth j x (K.mem_M j)
    exact K.dim_eq_of_represents hf.2 hsec o (hP.2 x K x K.mem_U hxs) C₀ hC₀ hxs j
  have hn₁ : ∀ j, K₁.dim j = m + 1 + 1 := fun j => by rw [hKd j, hn]
  have hn' : ∀ j, K'.dim j = m + 1 + 1 := hn₁
  have hc := hP.1 x K
  have hc' := hT'.1 _ K'
  have hCT' : (K'.toOrientedTame hc' hn').Represents T' := K'.represents_toOrientedTame hc' hn' (hT'.2 _ K')
  have hCT : (K.toOrientedTame hc hn).Represents P.T := K.represents_toOrientedTame hc hn (hP.2 x K)
  have hSh : ∀ j, (K.toOrientedTame hc hn).M j ∈ (A.baseEP.epFormsInftyEval (m + 1)).sheets := fun j => by
    obtain ⟨j', rfl⟩ := e.surjective j
    exact hcls j' (hn (e j'))
  refine ⟨K.toOrientedTame hc hn, K'.toOrientedTame hc' hn', hCT', hSh, hCT, ?_⟩
  refine areMatchedAt_of_equiv_timeFirst _ _ hΘ' hCT' hSh hi e hσ hstr (fun y hy => hU y hy) ?_
  intro j y hy
  have hyM : (((fun _ => i), y) : (A.cubeSEP 1).Obj) ∈ K₁.M j := by
    have h : y ∈ K.M (e j) := hy
    rw [hM j] at h
    exact h
  obtain ⟨α, hα, w, hw, hwp, hcons⟩ := hconv P.Λ Λ'' x K K₁ (e j) j (hKd j) (hKs j) y hy hyM
  have hcons' := transferKernelBranching_frames hfC.2 hF.2 hV hFf hΛV hfC.1.1.1 hsec' ho K₁ hKV j hyM _ hcons
  refine ⟨fun l => α (Fin.cast (hn (e j)).symm l), (mem_frames_cast_iff (hn (e j)) (K.orient hc (e j)) y _).2 hα,
    w, hw, hwp, (mem_frames_cast_iff (hn' j) (K'.orient hc' j) ((fun _ => i), y) _).2 ?_⟩
  have hfun : (fun k => (Fin.cons w (fun l : Fin (m + 1) =>
      (cubeFaceIncl A (fun _ => i)).tangent.obj (α (Fin.cast (hn (e j)).symm l))) :
        Fin (m + 1 + 1) → (A.cubeSEP 1).X.PObj.TangentSpace) (Fin.cast (hn' j) k)) =
      fun k => (Fin.cons w (fun l => (cubeFaceIncl A (fun _ => i)).tangent.obj (α l)) :
        Fin (K.dim (e j) + 1) → (A.cubeSEP 1).X.PObj.TangentSpace) (Fin.cast (hKd j) k) :=
    funext fun k => cons_cast_eq (hn (e j)) (hn' j) (hKd j) w
      (fun l => (cubeFaceIncl A (fun _ => i)).tangent.obj (α l)) k
  rw [hfun]
  exact hcons'

end GWMemoir.General
