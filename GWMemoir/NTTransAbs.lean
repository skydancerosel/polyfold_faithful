import GWMemoir.NTPatchAbs

/-!
# Transversality at the centre of a chart with parameters in `V`, and near it

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9),
Theorem 4.6 (p. 101) and Proposition 4.25 (p. 121).  The filled section `f` of a nodal chart
lives on `V ⊕ E`, `V` the gluing parameters (and moduli).  At the centre the linearization
`D f(0)` vanishes along `V ⊕ 0` and its kernel on `0 ⊕ E` is a finite-dimensional space `K` (the
holomorphic fields of the nodal centre).  If the index is `dim V + dim K`, then `D f(0)` is onto
with kernel `V ⊕ K`, and by Proposition 4.25 the linearization stays onto at the points
`(0, η)` near the centre, in particular at the zeros there.  This is the argument of
`GWMemoir.P1NCFTrans` with `ℂ` replaced by `V` and `6` by `dim V + dim K`.

## Main results

* `nt_onto_of_index`: the linear algebra at the centre;
* `nt_near_of_props`: the linearization stays onto at the smooth points `(0, η)` near `0`;
* **`nt_transversal`**: from `P1NCProps U f (V ⊕ 0) (0 ⊕ E) (dim V + dim K)`, the flatness in
  the parameter and `ker D f(0) ∩ (0 ⊕ E) = 0 ⊕ K`: `D f(0)` is onto with kernel `V ⊕ K`, and
  there is `ρ > 0` such that every zero `(0, η)` with `‖η‖ < ρ` is a smooth point at which the
  linearization is onto with kernel of dimension `dim V + dim K`;
* `nt_proj_props`, **`nt_transversal_witness`**: the hypotheses can be met, by the projection
  `(p, v) ↦ P_G v` along an sc-splitting `E = G ⊕ K`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff
open Set Function Filter Module Topology
open Polyfold

noncomputable section

namespace GWMemoir

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E F : ScBanach}

/-! ## 1. The linear algebra at the centre -/

/-- `V ⊕ K ≅ V × K`. -/
def ntTopProdEquiv (K : Submodule ℝ (E 0)) :
    ((⊤ : Submodule ℝ V).prod K) ≃ₗ[ℝ] V × K where
  toFun x := (x.1.1, ⟨x.1.2, x.2.2⟩)
  invFun y := ⟨(y.1, y.2.1), ⟨Submodule.mem_top, y.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The linear algebra at the centre**: an sc-Fredholm `T` on `V ⊕ E` of index
`dim V + dim K` which vanishes on `V ⊕ 0` and whose kernel on `0 ⊕ E` is `0 ⊕ K` has kernel
`V ⊕ K` and is onto. -/
theorem nt_onto_of_index (T : ScOperator (parDom V E) F) (hT : IsScFredholm T)
    {K : Submodule ℝ (E 0)} [FiniteDimensional ℝ K]
    (hidx : scIndex T = ((finrank ℝ V + finrank ℝ K : ℕ) : ℤ))
    (hflat : ∀ p : V, T 0 (p, 0) = 0) (hker : ∀ v : E 0, T 0 ((0 : V), v) = 0 ↔ v ∈ K) :
    LinearMap.ker (T 0 : (parDom V E) 0 →ₗ[ℝ] F 0) = (⊤ : Submodule ℝ V).prod K ∧
      Surjective (T 0) ∧
      finrank ℝ (LinearMap.ker (T 0 : (parDom V E) 0 →ₗ[ℝ] F 0)) = finrank ℝ V + finrank ℝ K := by
  have hsplit : ∀ q : (parDom V E) 0, T 0 q = T 0 ((0 : V), q.2) := fun q => by
    have e : q = ((0 : V), q.2) + (q.1, 0) := by ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, hflat, add_zero]
  have hK : LinearMap.ker (T 0 : (parDom V E) 0 →ₗ[ℝ] F 0) = (⊤ : Submodule ℝ V).prod K := by
    ext q
    rw [LinearMap.mem_ker, Submodule.mem_prod]
    change T 0 q = 0 ↔ _
    rw [hsplit, hker]
    exact ⟨fun h => ⟨Submodule.mem_top, h⟩, fun h => h.2⟩
  have hfr : finrank ℝ (LinearMap.ker (T 0 : (parDom V E) 0 →ₗ[ℝ] F 0)) =
      finrank ℝ V + finrank ℝ K := by
    rw [hK, (ntTopProdEquiv K).finrank_eq, finrank_prod]
  obtain ⟨hF, -⟩ := isScFredholm_iff.1 hT
  have : FiniteDimensional ℝ (F 0 ⧸ LinearMap.range (T 0 : (parDom V E) 0 →ₗ[ℝ] F 0)) :=
    hF.finite_coker
  have hc : finrank ℝ (F 0 ⧸ LinearMap.range (T 0 : (parDom V E) 0 →ₗ[ℝ] F 0)) = 0 := by
    unfold scIndex at hidx
    rw [hfr] at hidx
    omega
  have hs : Subsingleton (F 0 ⧸ LinearMap.range (T 0 : (parDom V E) 0 →ₗ[ℝ] F 0)) :=
    Module.finrank_zero_iff.1 hc
  have hr := Submodule.Quotient.subsingleton_iff.1 hs
  exact ⟨hK, LinearMap.range_eq_top.1 hr, hfr⟩

/-! ## 2. The points `(0, η)` near the centre -/

/-- **Transversality over `p = 0` near the centre, from Proposition 4.25**: let `f` be sc-smooth
on `U ⊂ V ⊕ E` with Proposition 4.25 (`A = V ⊕ 0`, `H = 0 ⊕ E`) and linearizations sc-Fredholm
of index `n` at the smooth points.  If `D f(0)` restricted to `0 ⊕ E` is onto, there is `ρ > 0`
such that at every smooth point `(0, η)` of `U` with `‖η‖₀ < ρ` the linearization is onto and
its kernel has dimension `n`. -/
theorem nt_near_of_props {U : Set ((parDom V E) 0)} {f : (parDom V E) 0 → F 0} {n : ℤ}
    (hgs : IsScSmooth U f) (h25 : Prop_4_25 U f (parA V E) (parH V E))
    (hidx : ∀ (x : (parDom V E) 1) (hx : x ∈ (parDom V E).lvlSet U 1)
      (hs : x ∈ (parDom V E).smoothLvl 1),
      IsScFredholm (derivOpAt hgs hx hs) ∧ scIndex (derivOpAt hgs hx hs) = n)
    (hx0 : (0 : (parDom V E) 1) ∈ (parDom V E).lvlSet U 1)
    (hsurj : Surjective ((derivOpAt hgs hx0 (parDom V E).zero_mem_smoothLvl_one 0).comp
      (ContinuousLinearMap.inr ℝ V (E 0)))) :
    ∃ ρ > 0, ∀ (x : (parDom V E) 1) (hx : x ∈ (parDom V E).lvlSet U 1)
      (hs : x ∈ (parDom V E).smoothLvl 1),
      (parDom V E).toBase 1 x ∈ parH V E → ‖(parDom V E).toBase 1 x‖ < ρ →
      Surjective (derivOpAt hgs hx hs 0) ∧
        (finrank ℝ (LinearMap.ker
          (derivOpAt hgs hx hs 0 : (parDom V E) 0 →ₗ[ℝ] F 0)) : ℤ) = n := by
  obtain ⟨c, hc, H⟩ := p1ncf_surjective_of_close _ hsurj
  obtain ⟨r, hr, H25⟩ := h25 0 c hc
  refine ⟨r, hr, fun x hx hs hxH hxr => ?_⟩
  have h0A : (parDom V E).toBase (0 + 1) (0 : (parDom V E) (0 + 1)) ∈ parA V E := by
    rw [map_zero]; exact Submodule.zero_mem _
  have e0 : (0 : (parDom V E) (0 + 1)) + x = x := zero_add x
  have key := H25 0 h0A (by rw [map_zero, norm_zero]; exact hr) hx0 x
    ((parDom V E).mem_levelSub.2 hxH) hxr (by rw [e0]; exact hx)
  rw [e0] at key
  have hS : Surjective ((derivOpAt hgs hx hs 0).comp (ContinuousLinearMap.inr ℝ V (E 0))) := by
    refine H _ fun v => ?_
    have hv : (((0 : V), v) : (parDom V E) 0) ∈ (parDom V E).levelSub (parH V E) 0 := by
      rw [(parDom V E).mem_levelSub]
      exact ⟨Submodule.zero_mem _, Submodule.mem_top⟩
    have h1 := key ((0 : V), v) hv
    rw [levelDeriv_zero, levelDeriv_zero, norm_sub_rev] at h1
    have e : ‖(((0 : V), v) : (parDom V E) 0)‖ = ‖v‖ := by
      rw [Prod.norm_def, norm_zero]
      exact max_eq_right (norm_nonneg v)
    rw [e] at h1
    change ‖derivOpAt hgs hx hs 0 ((0 : V), v) -
      derivOpAt hgs hx0 (parDom V E).zero_mem_smoothLvl_one 0 ((0 : V), v)‖ ≤ c * ‖v‖
    rw [derivOpAt_zero, derivOpAt_zero]
    exact h1
  have hsur : Surjective (derivOpAt hgs hx hs 0) := fun y => by
    obtain ⟨v, hv⟩ := hS y
    exact ⟨((0 : V), v), hv⟩
  refine ⟨hsur, ?_⟩
  have hi := (hidx x hx hs).2
  unfold scIndex at hi
  have hr' : LinearMap.range (derivOpAt hgs hx hs 0 : (parDom V E) 0 →ₗ[ℝ] F 0) = ⊤ :=
    LinearMap.range_eq_top.2 hsur
  have hq : finrank ℝ (F 0 ⧸ LinearMap.range
      (derivOpAt hgs hx hs 0 : (parDom V E) 0 →ₗ[ℝ] F 0)) = 0 := by
    rw [hr']
    exact finrank_zero_of_subsingleton
  rw [hq] at hi
  simpa using hi

/-! ## 3. Transversality -/

/-- **Transversality at the centre of a chart with parameters in `V`, and at the zeros over
`p = 0` near it**: let `f` on `V ⊕ E` satisfy `P1NCProps U f (V ⊕ 0) (0 ⊕ E) (dim V + dim K)`
with `0 ∈ U`, and let the linearization `D f(0)` vanish on `V ⊕ 0` and have kernel `0 ⊕ K` on
`0 ⊕ E`.  Then

* `D f(0)` is onto, its kernel is `V ⊕ K`, of dimension `dim V + dim K`;
* there is `ρ > 0` such that every zero `(0, η)` of `f` in `U` with `‖η‖₀ < ρ` is a smooth point
  at which the linearization is onto with kernel of dimension `dim V + dim K`. -/
theorem nt_transversal {U : Set ((parDom V E) 0)} {f : (parDom V E) 0 → F 0}
    {K : Submodule ℝ (E 0)} [FiniteDimensional ℝ K]
    (h : P1NCProps U f (parA V E) (parH V E) ((finrank ℝ V + finrank ℝ K : ℕ) : ℤ))
    (hx0 : (0 : (parDom V E) 1) ∈ (parDom V E).lvlSet U 1)
    (hflat : ∀ (hgs : IsScSmooth U f) (p : V),
      derivOpAt hgs hx0 (parDom V E).zero_mem_smoothLvl_one 0 (p, 0) = 0)
    (hker : ∀ (hgs : IsScSmooth U f) (v : E 0),
      derivOpAt hgs hx0 (parDom V E).zero_mem_smoothLvl_one 0 ((0 : V), v) = 0 ↔ v ∈ K) :
    ∃ hgs : IsScSmooth U f,
      (LinearMap.ker (derivOpAt hgs hx0 (parDom V E).zero_mem_smoothLvl_one 0 :
          (parDom V E) 0 →ₗ[ℝ] F 0) = (⊤ : Submodule ℝ V).prod K ∧
        Surjective (derivOpAt hgs hx0 (parDom V E).zero_mem_smoothLvl_one 0) ∧
        finrank ℝ (LinearMap.ker (derivOpAt hgs hx0 (parDom V E).zero_mem_smoothLvl_one 0 :
          (parDom V E) 0 →ₗ[ℝ] F 0)) = finrank ℝ V + finrank ℝ K) ∧
      ∃ ρ > 0, ∀ z : (parDom V E) 0, z ∈ U → z ∈ parH V E → ‖z‖ < ρ → f z = 0 →
        ∃ (x : (parDom V E) 1) (hx : x ∈ (parDom V E).lvlSet U 1)
          (hs : x ∈ (parDom V E).smoothLvl 1), (parDom V E).toBase 1 x = z ∧
          Surjective (derivOpAt hgs hx hs 0) ∧
          finrank ℝ (LinearMap.ker (derivOpAt hgs hx hs 0 : (parDom V E) 0 →ₗ[ℝ] F 0)) =
            finrank ℝ V + finrank ℝ K := by
  obtain ⟨hgs, h47, -, h25, -, hidx⟩ := h
  have hc := nt_onto_of_index _ (hidx 0 hx0 (parDom V E).zero_mem_smoothLvl_one).1
    (hidx 0 hx0 (parDom V E).zero_mem_smoothLvl_one).2 (hflat hgs) (hker hgs)
  have hsurj : Surjective ((derivOpAt hgs hx0 (parDom V E).zero_mem_smoothLvl_one 0).comp
      (ContinuousLinearMap.inr ℝ V (E 0))) := fun y => by
    obtain ⟨q, hq⟩ := hc.2.1 y
    refine ⟨q.2, ?_⟩
    change derivOpAt hgs hx0 _ 0 ((0 : V), q.2) = y
    have e : q = ((0 : V), q.2) + (q.1, 0) := by ext <;> simp
    rw [e, map_add, hflat hgs, add_zero] at hq
    exact hq
  obtain ⟨ρ, hρ, H⟩ := nt_near_of_props hgs h25 hidx hx0 hsurj
  refine ⟨hgs, hc, ρ, hρ, fun z hzU hzH hzρ hfz => ?_⟩
  have hsm := p1ncf_smooth_of_zero h47 hzU hfz
  obtain ⟨x, rfl⟩ := (ScScale.mem_smooth_iff _).1 hsm 1
  obtain ⟨h1, h2⟩ := H x hzU hsm hzH hzρ
  exact ⟨x, hzU, hsm, rfl, h1, by exact_mod_cast h2⟩

/-! ## 4. The hypotheses can be met: the projection model -/

section Model

/-- The map `0` has `C^∞` level maps. -/
lemma nt_levelMap_zero {X Y : ScBanach} (m : ℕ) :
    levelMap (0 : X 0 → Y 0) m = fun _ => 0 :=
  funext fun _ => levelMap_eq_of_toBase_eq (by simp)

lemma nt_lacLvl_zero {X Y : ScBanach} : LacLvl (0 : X 0 → Y 0) where
  mem _ _ := ⟨0, by simp⟩
  cd m := by rw [nt_levelMap_zero]; exact contDiff_const

variable {G K : Submodule ℝ (E 0)} (h : E.IsScSplitting G K)

lemma nt_ppMap_proj :
    ppMap (fun _ : V => p1ncfProj h) (0 : E 0 → h.left 0) (fun _ => 0) =
      parMap fun _ : V => p1ncfProj h := by
  funext p; simp [ppMap, parMap]

lemma nt_ppDom_univ : ppDom V E 1 univ = parU V E 1 := by
  ext p; simp [ppDom]

lemma nt_ppOp_proj (m : ℕ) (p : V) (y : E m) :
    ppOp (fun _ : V => p1ncfProj h) (0 : E 0 → h.left 0) m p y = p1ncfProj h m := by
  unfold ppOp
  rw [nt_levelMap_zero, fderiv_const_apply, add_zero]

lemma nt_isScSmooth_proj :
    IsScSmooth (parU V E 1) (parMap fun _ : V => p1ncfProj h) :=
  ((p1ncT V h).isScSmooth isScDomain_parU).congr isScDomain_parU fun _ _ => rfl

variable [FiniteDimensional ℝ K]

/-- **The projection model** `(p, v) ↦ P_G v` on `{‖p‖ < 1} ⊂ V ⊕ E` satisfies `PFCore` with
the index `dim V + dim K`. -/
theorem nt_proj_core :
    PFCore V (parU V E 1) (parMap fun _ : V => p1ncfProj h)
      ((finrank ℝ V + finrank ℝ K : ℕ) : ℤ) := by
  obtain ⟨hP, hPi⟩ := p1ncfProj_isScFredholm h
  have hgs := nt_isScSmooth_proj (V := V) h
  have hN : LacLvl (0 : E 0 → h.left 0) := nt_lacLvl_zero
  have hgs' : IsScSmooth (ppDom V E 1 univ)
      (ppMap (fun _ : V => p1ncfProj h) (0 : E 0 → h.left 0) fun _ => 0) := by
    rw [nt_ppMap_proj, nt_ppDom_univ]; exact hgs
  have h25 := pp_prop_4_25 hN (isOpen_ppDom isOpen_univ) hgs'
  have h232 := pp_prop_4_23_2 (U := ppDom V E 1 univ) (S := fun _ : V => p1ncfProj h) hN
    (c := fun _ => 0) fun _ => Submodule.zero_mem _
  have h233 := pp_prop_4_23_3 hN isOpen_univ hgs'
    fun m _ _ _ _ _ _ _ _ _ _ g y z hg hL hy hz =>
      exists_subseq_of_isScFredholm hP hg (fun j => by
        rw [← hL j]; exact (congrArg (fun L => L (g j)) (nt_ppOp_proj (V := V) h m _ _)).symm) hy hz
  rw [nt_ppMap_proj, nt_ppDom_univ] at h25 h232 h233
  refine ⟨hgs, par_prop_4_7 hgs fun _ _ => hP,
    ⟨⟨fun x hx hs => (par_isScFredholm_derivOpAt hgs hx hs hP).1,
      fun x hx hs x' hx' hs' => by
        rw [(par_isScFredholm_derivOpAt hgs hx hs hP).2,
          (par_isScFredholm_derivOpAt hgs hx' hs' hP).2]⟩, h232, h233⟩,
    h25, 0, par_zero_mem_lvlSet_parU one_pos 1, (parDom V E).zero_mem_smoothLvl_one, ?_⟩
  rw [(par_isScFredholm_derivOpAt hgs _ _ hP).2, hPi]
  push_cast; ring

/-- **The four propositions for the projection model**, with the index `dim V + dim K`. -/
theorem nt_proj_props :
    P1NCProps (parU V E 1) (parMap fun _ : V => p1ncfProj h) (parA V E) (parH V E)
      ((finrank ℝ V + finrank ℝ K : ℕ) : ℤ) :=
  (nt_proj_core h).props isOpen_parU (by
    change ‖(0 : V)‖ < 1
    rw [norm_zero]; exact one_pos)

/-- **The linearization of the projection model at `0`** vanishes on `V ⊕ 0` and has kernel
`0 ⊕ K` on `0 ⊕ E`. -/
theorem nt_proj_flat_ker
    (hgs : IsScSmooth (parU V E 1) (parMap fun _ : V => p1ncfProj h)) :
    (∀ p : V, derivOpAt hgs (par_zero_mem_lvlSet_parU one_pos 1)
        (parDom V E).zero_mem_smoothLvl_one 0 (p, 0) = 0) ∧
      ∀ v : E 0, derivOpAt hgs (par_zero_mem_lvlSet_parU one_pos 1)
        (parDom V E).zero_mem_smoothLvl_one 0 ((0 : V), v) = 0 ↔ v ∈ K := by
  refine ⟨fun p => ?_, fun v => ?_⟩
  · rw [derivOpAt_zero]
    exact par_scDeriv_fst_zero hgs (par_zero_mem_lvlSet_parU one_pos 1) rfl p
  · rw [derivOpAt_zero, par_scDeriv_snd hgs (par_zero_mem_lvlSet_parU one_pos 1)]
    exact p1ncfProj_eq_zero_iff h v

end Model

variable (V) in
/-- **The hypotheses of `nt_transversal` can be met** on `V ⊕ E` for every finite-dimensional
`K ⊂ E` of smooth points: the projection `(p, v) ↦ P_G v`, `G` an sc-complement of `K`. -/
theorem nt_transversal_witness (E : ScBanach) (K : Submodule ℝ (E 0)) [FiniteDimensional ℝ K]
    (hK : K ≤ E.smooth) :
    ∃ (F : ScBanach) (U : Set ((parDom V E) 0)) (f : (parDom V E) 0 → F 0)
      (hx0 : (0 : (parDom V E) 1) ∈ (parDom V E).lvlSet U 1),
      P1NCProps U f (parA V E) (parH V E) ((finrank ℝ V + finrank ℝ K : ℕ) : ℤ) ∧
      (∀ (hgs : IsScSmooth U f) (p : V),
        derivOpAt hgs hx0 (parDom V E).zero_mem_smoothLvl_one 0 (p, 0) = 0) ∧
      ∀ (hgs : IsScSmooth U f) (v : E 0),
        derivOpAt hgs hx0 (parDom V E).zero_mem_smoothLvl_one 0 ((0 : V), v) = 0 ↔ v ∈ K := by
  obtain ⟨G, hG⟩ := E.proposition_1_1_7 K hK
  have h := hG.symm
  exact ⟨h.left, parU V E 1, parMap fun _ : V => p1ncfProj h,
    par_zero_mem_lvlSet_parU one_pos 1, nt_proj_props h,
    fun hgs => (nt_proj_flat_ker h hgs).1, fun hgs => (nt_proj_flat_ker h hgs).2⟩

end GWMemoir
