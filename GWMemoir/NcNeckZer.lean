import GWMemoir.NcNeckMul

/-!
# Zeroth-order terms on the weighted neck blocks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.8 (p. 104),
on two spheres joined at a node (`twoSpheres`) with the standard neck charts: a zeroth-order
term `ξ ↦ Zξ`, `Z(y) : E → Hom(T_yS, E)`, which need not vanish near the nodal points.  In the
polar coordinates of a neck we ask that the entries of `Z(σ_j(s, t))(·)(∂_s σ_j)` be, for
`s ≥ s₀`, a smooth function of `w = e^{-2π(s+it)}` vanishing at `w = 0` (`NcNeckZ`); this is
the case for `Z = ½ (dc + J₀ dc j)` with `c` smooth, since `∂_s σ = O(|w|)`.

The term then gains one level of weight on the necks, `H^{3+n,δ_n} → H^{3+n,δ_{n+1}}`, for
`δ_{n+1} < 2π`.

* **`ncNeckZerL n`**: `K_Z` from the section blocks of level `n` to the fibre blocks of level
  `n + 1`: `ncFrZerL` on the discs, and on the neck block `(j, k)`
  `∑_l (β(s - s₀ + 1) G_{kl}(w)) v_{j,l}(s - s₀, t) + c_{j,l} β(s - s₀) G_{kl}(w)`.
* **`ncNeck_isFormRep_zer`**: it represents `η ↦ Zη`; `toBase_ncNeckZerL`: it agrees with
  level `0` along the inclusions; **`ncNeck_zer_mem`**: for `Z` anti-linear it maps the section
  space into the fibre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Scalar functions of `w = e^{-2π(s+it)}` -/

section ScalarC

/-- `β(-log|w|/(2π) - s₁) · G(w)`. -/
def ncNeckFnC (G : ℂ → ℝ) (s₁ : ℝ) (w : ℂ) : ℝ := cutW s₁ w * G w

theorem neckCls_ncNeckFnC {G : ℂ → ℝ} (hG : ContDiff ℝ ∞ G) (hG0 : G 0 = 0) (s₁ : ℝ) :
    NeckCls (Real.exp (-2 * Real.pi * s₁)) (ncNeckFnC G s₁) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun w => ?_, ?_, fun w hw => ?_⟩
  · by_cases hw : w = 0
    · subst hw
      refine hG.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * Real.pi * (s₁ + 1)))]
        with w hw'
      by_cases hw0 : w = 0
      · subst hw0; rw [ncNeckFnC, hG0, mul_zero]
      · rw [ncNeckFnC, cutW_eq_one hw0 (mem_ball_zero_iff.1 hw'), one_mul]
    · exact (contDiffAt_cutW s₁ hw).mul hG.contDiffAt
  · rw [ncNeckFnC, hG0, mul_zero]
  · rw [ncNeckFnC, cutW_eq_zero hw, zero_mul]

variable {G : ℂ → ℝ} (hG : ContDiff ℝ ∞ G) (hG0 : G 0 = 0)

/-- `ncNeckFnC G s₁ ∘ ePol s₁ ∈ H^{k,d}` for `0 ≤ d < 2π`. -/
def ncNeckCylCH (s₁ : ℝ) (k : ℕ) {d : ℝ} (hd : 0 ≤ d) (hδ : d < 2 * Real.pi) : H k hd :=
  (⟨(memLp_comp_ePol (neckCls_ncNeckFnC hG hG0 s₁)).toLp _,
    mem_Hsub_toLp hd (memLp_comp_ePol (neckCls_ncNeckFnC hG hG0 s₁))
      (memH_comp_ePol (neckCls_ncNeckFnC hG hG0 s₁) k hδ)⟩ : Hsub _ _)

lemma val_ncNeckCylCH (s₁ : ℝ) (k : ℕ) {d : ℝ} (hd : 0 ≤ d) (hδ : d < 2 * Real.pi) :
    (H.val (ncNeckCylCH hG hG0 s₁ k hd hδ) : ℝ × ℝ → ℝ) =ᵐ[cyl] ncNeckFnC G s₁ ∘ ePol s₁ :=
  (memLp_comp_ePol (neckCls_ncNeckFnC hG hG0 s₁)).coeFn_toLp

/-- The shifted function `β(s - s₁) G(e^{-2π(s+it)})`, in `H^{k,d}`. -/
def ncNeckShH (s₁ : ℝ) (k : ℕ) {d : ℝ} (hd : 0 ≤ d) (hδ : d < 2 * Real.pi) : H k hd :=
  Neck.shH s₁ 0 (ncNeckCylCH hG hG0 s₁ k hd hδ)

lemma val_ncNeckShH (s₁ : ℝ) (k : ℕ) {d : ℝ} (hd : 0 ≤ d) (hδ : d < 2 * Real.pi) :
    (H.val (ncNeckShH hG hG0 s₁ k hd hδ) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => Real.smoothTransition (p.1 - s₁) * G (expPolar p) := by
  filter_upwards [coeFn_shH_s _ (val_ncNeckCylCH hG hG0 s₁ k hd hδ) s₁] with p hp
  rw [ncNeckShH, hp, comp_apply, ncNeckFnC, cutW_ePol]
  have e : (p.1 - s₁ + s₁, p.2) = p := by ext <;> simp
  simp only [ePol, e]

lemma val_ncNeckShH_eq (s₁ : ℝ) (k k' : ℕ) {d d' : ℝ} (hd : 0 ≤ d) (hδ : d < 2 * Real.pi)
    (hd' : 0 ≤ d') (hδ' : d' < 2 * Real.pi) :
    H.val (ncNeckShH hG hG0 s₁ k hd hδ) = H.val (ncNeckShH hG hG0 s₁ k' hd' hδ') :=
  Lp.ext ((val_ncNeckShH hG hG0 s₁ k hd hδ).trans (val_ncNeckShH hG hG0 s₁ k' hd' hδ').symm)

end ScalarC

lemma ncNeck_val_shH_congr {m m' : ℕ} {d d' : ℝ} {hd : 0 ≤ d} {hd' : 0 ≤ d'} {u : H m hd}
    {u' : H m' hd'} (h : H.val u = H.val u') (R : ℝ) :
    H.val (Neck.shH R 0 u) = H.val (Neck.shH R 0 u') := by
  have e : (fun x => (H.val u : ℝ × ℝ → ℝ) (Neck.shT R 0 x)) =
      fun x => (H.val u' : ℝ × ℝ → ℝ) (Neck.shT R 0 x) := by rw [h]
  exact Lp.ext ((Neck.val_shH R 0 u).trans (e ▸ (Neck.val_shH R 0 u').symm))

/-! ## 2. Zeroth-order coefficients with decay on the necks -/

section Coef

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {q : Q} (A : SectionAtlas (E := E) twoSpheres (fun _ => q))

/-- The entry `(k, l)` of `e ↦ Z(σ_j(p)) e (∂_s σ_j(p))`. -/
def ncNeckZEnt (Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E) (j : Fin A.nn)
    (k l : Fin (Module.finrank ℝ E)) (p : ℝ × ℝ) : ℝ :=
  Jc (ncFrZEval Z (twoSpheres.polar (A.hol j) p)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (A.hol j)) p (1, 0))) k l

/-- **A zeroth-order coefficient with decay on the necks**: smooth in the disc charts, and on
each neck, for `s ≥ s₀`, the entries of `Z(σ_j)(·)(∂_s σ_j)` are `G(e^{-2π(s+it)})` for a smooth
`G` with `G(0) = 0`. -/
def NcNeckZ (Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E) : Prop :=
  NcFrDiscSmooth Z ∧ ∀ (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)), ∃ G : ℂ → ℝ,
    ContDiff ℝ ∞ G ∧ G 0 = 0 ∧ ∀ p : ℝ × ℝ, A.s0 j ≤ p.1 → ncNeckZEnt A Z j k l p = G (expPolar p)

variable {A}

/-- A coefficient on the cores has decay on the necks (with `G = 0`). -/
lemma NcFrCoreZ.ncNeckZ {Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E} (hZ : NcFrCoreZ A Z) :
    NcNeckZ A Z := by
  refine ⟨hZ.1, fun j k l => ⟨0, contDiff_const, rfl, fun p hp => ?_⟩⟩
  simp [ncNeckZEnt, ncFrZEval, hZ.2 _ (polar_mem_ncFrPol A j hp), Jc]

variable {Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E} (hZ : NcNeckZ A Z)

/-- The function `G` of the neck `j`, entry `(k, l)`. -/
def NcNeckZ.G (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) : ℂ → ℝ :=
  (hZ.2 j k l).choose

lemma NcNeckZ.smooth (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞ (hZ.G j k l) :=
  (hZ.2 j k l).choose_spec.1

lemma NcNeckZ.zero (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) : hZ.G j k l 0 = 0 :=
  (hZ.2 j k l).choose_spec.2.1

lemma NcNeckZ.eq (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) {p : ℝ × ℝ}
    (hp : A.s0 j ≤ p.1) : ncNeckZEnt A Z j k l p = hZ.G j k l (expPolar p) :=
  (hZ.2 j k l).choose_spec.2.2 p hp

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : ∀ m, δ m < 2 * Real.pi)

/-- The coefficient `β(s - s₀ + 1) G_{kl}(w) ∈ H^{3+n,δ_{n+1}}` of the neck remainders. -/
def ncNeckZB (n : ℕ) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) :
    H (3 + n) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  ncNeckShH (hZ.smooth j k l) (hZ.zero j k l) (A.s0 j - 1) (3 + n)
    (Neck.δ_nonneg δ h0 hmono (n + 1)) (hδ (n + 1))

/-- The coefficient `β(s - s₀) G_{kl}(w) ∈ H^{2+(n+1),δ_{n+1}}` of the neck constants. -/
def ncNeckZR (n : ℕ) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) :
    H (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  ncNeckShH (hZ.smooth j k l) (hZ.zero j k l) (A.s0 j) (2 + (n + 1))
    (Neck.δ_nonneg δ h0 hmono (n + 1)) (hδ (n + 1))

end Coef

/-! ## 3. The operator -/

section Zer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {q : Q} (A : SectionAtlas (E := E) twoSpheres (fun _ => q))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : ∀ m, δ m < 2 * Real.pi)
  {Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E} (hZ : NcNeckZ A Z)

/-- The product `H^{3+n,δ_{n+1}} × H^{3+n,δ_n} → H^{2+(n+1),δ_{n+1}}`. -/
def ncNeckMulUp (n : ℕ) : H (3 + n) (Neck.δ_nonneg δ h0 hmono (n + 1)) →L[ℝ]
    H (3 + n) (Neck.δ_nonneg δ h0 hmono n) →L[ℝ]
      H (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  (ContinuousLinearMap.compL ℝ _ _ _ (inclH (Neck.δ_nonneg δ h0 hmono (n + 1))
    (add_nonneg (Neck.δ_nonneg δ h0 hmono (n + 1)) (Neck.δ_nonneg δ h0 hmono n))
    (by omega : 2 + (n + 1) ≤ 3 + n)
    (le_add_of_nonneg_right (Neck.δ_nonneg δ h0 hmono n)))).comp
      (SobAlg.mulL (by omega : 3 ≤ 3 + n) (by omega : 2 ≤ 3 + n) le_rfl
        (Neck.δ_nonneg δ h0 hmono (n + 1)) (Neck.δ_nonneg δ h0 hmono n))

lemma val_ncNeckMulUp (n : ℕ) (a : H (3 + n) (Neck.δ_nonneg δ h0 hmono (n + 1)))
    (b : H (3 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    (H.val (ncNeckMulUp δ h0 hmono n a b) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => H.val a x * H.val b x :=
  SobAlg.val_mulH (by omega : 3 ≤ 3 + n) (by omega : 2 ≤ 3 + n) le_rfl
    (Neck.δ_nonneg δ h0 hmono (n + 1)) (Neck.δ_nonneg δ h0 hmono n) a b

/-- The neck block `(j, k)` of `K_Z` on level `n`. -/
def ncNeckZerNeck (n : ℕ) (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (blocks A δ h0 hmono) n →L[ℝ] H (2 + (n + 1)) (Neck.δ_nonneg δ h0 hmono (n + 1)) :=
  ∑ l, ((ncNeckMulUp δ h0 hmono n (ncNeckZB hZ δ h0 hmono hδ n jk.1 jk.2 l)).comp
      ((Neck.shH (A.s0 jk.1) 0).comp (neckWL δ h0 hmono n (jk.1, l))) +
    (neckCL δ h0 hmono n (jk.1, l)).smulRight (ncNeckZR hZ δ h0 hmono hδ n jk.1 jk.2 l))

/-- **The zeroth-order term `K_Z`** from the section blocks of level `n` to the fibre blocks of
level `n + 1`. -/
def ncNeckZerL (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) (n + 1) :=
  (ContinuousLinearMap.pi fun o => ncFrZerBlock A δ h0 hmono hZ.1 n o).prod
    (ContinuousLinearMap.pi fun jk => ncNeckZerNeck A δ h0 hmono hδ hZ n jk)

/-- `K_Z` on level `0`, read in the fibre blocks of level `0`. -/
def ncNeckZerB : (blocks A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 :=
  ((fibreBlocks A δ h0 hmono).incl 0).comp (ncNeckZerL A δ h0 hmono hδ hZ 0)

lemma ncNeckZerB_eq (v : (blocks A δ h0 hmono) 0) :
    ncNeckZerB A δ h0 hmono hδ hZ v =
      (fibreBlocks A δ h0 hmono).toBase 1 (ncNeckZerL A δ h0 hmono hδ hZ 0 v) := rfl

lemma val_ncNeckZerL_fst (n : ℕ) (v : (blocks A δ h0 hmono) n) (o : Ix A) :
    H.val ((ncNeckZerL A δ h0 hmono hδ hZ n v).1 o) =
      ∑ l, idCC.compMul (ncFrZerCoef A Z o.1 o.2.1 o.2.2 l) (H.val (v.1 (o.1, l))) :=
  val_ncFrZerL A δ h0 hmono hZ.1 n v o

lemma coeFn_ncNeckZerNeck (n : ℕ) (v : (blocks A δ h0 hmono) n)
    (jk : Fin A.nn × Fin (Module.finrank ℝ E)) :
    (H.val (ncNeckZerNeck A δ h0 hmono hδ hZ n jk v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ∑ l, (H.val (ncNeckZB hZ δ h0 hmono hδ n jk.1 jk.2 l) x *
          H.val (Neck.shH (A.s0 jk.1) 0 (neckWL δ h0 hmono n (jk.1, l) v)) x +
        neckCL δ h0 hmono n (jk.1, l) v * H.val (ncNeckZR hZ δ h0 hmono hδ n jk.1 jk.2 l) x) := by
  have e : ncNeckZerNeck A δ h0 hmono hδ hZ n jk v = ∑ l,
      (ncNeckMulUp δ h0 hmono n (ncNeckZB hZ δ h0 hmono hδ n jk.1 jk.2 l)
        (Neck.shH (A.s0 jk.1) 0 (neckWL δ h0 hmono n (jk.1, l) v)) +
      neckCL δ h0 hmono n (jk.1, l) v • ncNeckZR hZ δ h0 hmono hδ n jk.1 jk.2 l) := by
    simp only [ncNeckZerNeck, _root_.sum_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
  rw [e]
  filter_upwards [coeFn_sumH _ _, ae_all_iff.2 fun l => val_add_ae (k := 2 + (n + 1))
      (hd := Neck.δ_nonneg δ h0 hmono (n + 1)) (ncNeckMulUp δ h0 hmono n
        (ncNeckZB hZ δ h0 hmono hδ n jk.1 jk.2 l)
        (Neck.shH (A.s0 jk.1) 0 (neckWL δ h0 hmono n (jk.1, l) v)))
      (neckCL δ h0 hmono n (jk.1, l) v • ncNeckZR hZ δ h0 hmono hδ n jk.1 jk.2 l),
    ae_all_iff.2 fun l => val_ncNeckMulUp δ h0 hmono n (ncNeckZB hZ δ h0 hmono hδ n jk.1 jk.2 l)
      (Neck.shH (A.s0 jk.1) 0 (neckWL δ h0 hmono n (jk.1, l) v)),
    ae_all_iff.2 fun l => val_smul_ae (neckCL δ h0 hmono n (jk.1, l) v)
      (ncNeckZR hZ δ h0 hmono hδ n jk.1 jk.2 l)] with x h1 h2 h3 h4
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => by rw [h2 l, h3 l, h4 l, smul_eq_mul]

lemma val_ncNeckZB_eq (n : ℕ) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) :
    H.val (ncNeckZB hZ δ h0 hmono hδ n j k l) = H.val (ncNeckZB hZ δ h0 hmono hδ 0 j k l) :=
  val_ncNeckShH_eq _ _ _ _ _ _ _ _ _

lemma val_ncNeckZR_eq (n : ℕ) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) :
    H.val (ncNeckZR hZ δ h0 hmono hδ n j k l) = H.val (ncNeckZR hZ δ h0 hmono hδ 0 j k l) :=
  val_ncNeckShH_eq _ _ _ _ _ _ _ _ _

/-- **`K_Z` on level `n` agrees with `K_Z` on level `0` along the inclusions.** -/
lemma toBase_ncNeckZerL (n : ℕ) (v : (blocks A δ h0 hmono) n) :
    (fibreBlocks A δ h0 hmono).toBase (n + 1) (ncNeckZerL A δ h0 hmono hδ hZ n v) =
      ncNeckZerB A δ h0 hmono hδ hZ ((blocks A δ h0 hmono).toBase n v) := by
  refine fibre_ext_val δ h0 hmono (fun o => ?_) (fun jk => ?_)
  · rw [val_fibre_toBase, ncNeckZerB_eq, val_fibre_toBase, val_ncNeckZerL_fst,
      val_ncNeckZerL_fst]
    exact Finset.sum_congr rfl fun l _ => by rw [val_blocks_toBase]
  · rw [val_fibreNeck_toBase, ncNeckZerB_eq, val_fibreNeck_toBase]
    refine Lp.ext ?_
    have eW : ∀ l, H.val (neckWL δ h0 hmono n (jk.1, l) v) =
        H.val (neckWL δ h0 hmono 0 (jk.1, l) ((blocks A δ h0 hmono).toBase n v)) :=
      fun l => (val_neck_toBase δ h0 hmono n v (jk.1, l)).symm
    have eS : ∀ l, H.val (Neck.shH (A.s0 jk.1) 0 (neckWL δ h0 hmono n (jk.1, l) v)) =
        H.val (Neck.shH (A.s0 jk.1) 0
          (neckWL δ h0 hmono 0 (jk.1, l) ((blocks A δ h0 hmono).toBase n v))) :=
      fun l => ncNeck_val_shH_congr (eW l) _
    have eC : ∀ l, neckCL δ h0 hmono n (jk.1, l) v =
        neckCL δ h0 hmono 0 (jk.1, l) ((blocks A δ h0 hmono).toBase n v) :=
      fun l => (const_neck_toBase δ h0 hmono n v (jk.1, l)).symm
    filter_upwards [coeFn_ncNeckZerNeck A δ h0 hmono hδ hZ n v jk,
      coeFn_ncNeckZerNeck A δ h0 hmono hδ hZ 0 ((blocks A δ h0 hmono).toBase n v) jk]
      with x h1 h2
    change _ = (H.val (ncNeckZerNeck A δ h0 hmono hδ hZ 0 jk _) : ℝ × ℝ → ℝ) x
    simp only [eS, eC] at h1
    exact h1.trans h2.symm

variable {A δ h0 hmono hδ hZ}

lemma val_ncNeckZB (n : ℕ) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) :
    (H.val (ncNeckZB hZ δ h0 hmono hδ n j k l) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => Real.smoothTransition (p.1 - A.s0 j + 1) * hZ.G j k l (expPolar p) := by
  filter_upwards [val_ncNeckShH (hZ.smooth j k l) (hZ.zero j k l) (A.s0 j - 1) (3 + n)
    (Neck.δ_nonneg δ h0 hmono (n + 1)) (hδ (n + 1))] with p hp
  rw [ncNeckZB, hp, sub_sub_eq_add_sub, add_sub_right_comm]

lemma val_ncNeckZR (n : ℕ) (j : Fin A.nn) (k l : Fin (Module.finrank ℝ E)) :
    (H.val (ncNeckZR hZ δ h0 hmono hδ n j k l) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => Real.smoothTransition (p.1 - A.s0 j) * hZ.G j k l (expPolar p) :=
  val_ncNeckShH (hZ.smooth j k l) (hZ.zero j k l) (A.s0 j) (2 + (n + 1))
    (Neck.δ_nonneg δ h0 hmono (n + 1)) (hδ (n + 1))

lemma coeFn_ncNeckZerB_fst (v : (blocks A δ h0 hmono) 0) (o : Ix A) :
    (H.val ((ncNeckZerB A δ h0 hmono hδ hZ v).1 o) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, ncFrZerCoef A Z o.1 o.2.1 o.2.2 l x * H.val (v.1 (o.1, l)) x := by
  rw [ncNeckZerB_eq, val_fibre_toBase, val_ncNeckZerL_fst]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun l => idCC.compMul (ncFrZerCoef A Z o.1 o.2.1 o.2.2 l) (H.val (v.1 (o.1, l))),
    ae_all_iff.2 fun l => idCC.coeFn_compMul
      (contDiff_ncFrZerCoef A hZ.1 o.1 o.2.1 o.2.2 l).continuous
      (tsupport_ncFrZerCoef A Z o.1 o.2.1 o.2.2 l) (H.val (v.1 (o.1, l)))] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => h2 l

/-- **`K_Z` represents `η ↦ Zη`.** -/
theorem ncNeck_isFormRep_zer {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep η v) : IsFormRep (ncFrZerForm Z η) (ncNeckZerB A δ h0 hmono hδ hZ v) := by
  refine ⟨fun i d k => ?_, fun j k => ?_⟩
  · filter_upwards [coeFn_ncNeckZerB_fst (hZ := hZ) (hδ := hδ) v (i, d, k),
      ae_all_iff.2 fun l => hr.1 i l] with x h1 h2
    change H.val ((ncNeckZerB A δ h0 hmono hδ hZ v).1 (i, d, k)) x = _
    rw [h1, ← sum_ncFrZerCoef_rep A]
    exact Finset.sum_congr rfl fun l _ => by rw [← h2 l]; rfl
  · have e0 : H.val ((ncNeckZerB A δ h0 hmono hδ hZ v).2 (j, k)) =
        H.val (ncNeckZerNeck A δ h0 hmono hδ hZ 0 (j, k) v) :=
      val_fibreNeck_toBase δ h0 hmono 1 _ (j, k)
    change (H.val ((ncNeckZerB A δ h0 hmono hδ hZ v).2 (j, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [e0]
    filter_upwards [coeFn_ncNeckZerNeck A δ h0 hmono hδ hZ 0 v (j, k),
      ae_all_iff.2 fun l => coeFn_shH_s _ (hr.2 j l).2 (A.s0 j),
      ae_all_iff.2 fun l => val_ncNeckZB (hZ := hZ) (δ := δ) (h0 := h0) (hmono := hmono)
        (hδ := hδ) 0 j k l,
      ae_all_iff.2 fun l => val_ncNeckZR (hZ := hZ) (δ := δ) (h0 := h0) (hmono := hmono)
        (hδ := hδ) 0 j k l] with x h1 h2 h3 h4
    rw [h1]
    have eC : ∀ l, neckCL δ h0 hmono 0 (j, l) v = neckConst A j l η := fun l => (hr.2 j l).1
    have e2 : ∀ l, (H.val (Neck.shH (A.s0 j) 0 (neckWL δ h0 hmono 0 (j, l) v)) : ℝ × ℝ → ℝ) x =
        neckRep A j l η (x.1 - A.s0 j, x.2) := h2
    simp only [e2, eC, h3, h4]
    have tq : ∀ e : E, tangentCoordChange 𝓘(ℝ, E) q q q e = e := fun e =>
      tangentCoordChange_self (mem_extChartAt_source q)
    have ex : (x.1 - A.s0 j + A.s0 j, x.2) = x := by ext <;> simp
    simp only [neckRep, neckConst, formNeckRep, NodalSurface.formInPolar, ncFrZerForm, tq, ex]
    set P := twoSpheres.polar (A.hol j) x
    set w := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (A.hol j)) x (1, 0)
    refine Eq.trans ?_ (congrArg (fun r => Real.smoothTransition (x.1 - A.s0 j) * r)
      (sum_Jc (ncFrZEval Z P w) k (η P)))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases le_or_gt (A.s0 j) x.1 with hx | hx
    · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x.1 - A.s0 j + 1)]
      rw [show Jc (ncFrZEval Z P w) k l = ncNeckZEnt A Z j k l x from rfl, hZ.eq j k l hx]
      ring
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : x.1 - A.s0 j ≤ 0)]
      ring

/-- **For `Z` anti-linear, `K_Z` maps `H^{3,δ₀}_c` into the fibre.** -/
theorem ncNeck_zer_mem (J : AlmostComplexStructure E Q) (hZa : NcFrAntiZ (J.J q) Z)
    {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    ncNeckZerB A δ h0 hmono hδ hZ v ∈ fibreSpace J A δ h0 hmono := by
  refine ncFr_closure_mapsTo A δ h0 hmono (ncNeckZerB A δ h0 hmono hδ hZ).continuous
    (isClosed_fibreSpace J A δ h0 hmono) (fun w hw => ?_) hv
  obtain ⟨η, -, -, hr⟩ := hw
  refine formsSub_le J A δ h0 hmono ⟨ncFrZerForm Z η, fun x _ => ?_, ncNeck_isFormRep_zer hr⟩
  exact (NodalSurface.mem_antiLinearForms J twoSpheres).2 fun w => hZa x (η x) w

end Zer

end GWMemoir
