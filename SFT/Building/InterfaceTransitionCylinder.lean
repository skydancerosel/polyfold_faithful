import SFT.Orbit.OrbitSpaceManifold
import SFT.Orbit.TraceTerms
import SFT.Orbit.AveragingWindow
import GWMemoir.General.LiftedFormNecks
import GWMemoir.General.LiftedFormNeckCalculus

/-!
# Pairs of half-cylinders and sc-smooth families on the cylinder

Preparation for the transition at an interface (blueprint for the stable buildings, 12.2).  The space `H^{3,δ}(D, ℝ × ℝᴺ)` of a disk pair,
in coordinates `orbitSc`, consists of pairs of functions `h^x` on `ℝ⁺ × S¹` and `h^y` on `ℝ⁻ × S¹`.  The calculus of
`GWMemoir.General.IsScCyl` (composition with families of maps, Theorem 5.1 of the memoir) is for functions on the whole cylinder.

* `edge s`: a smooth function, `0` for `s ≤ 0` and `1` for `s ≥ 1`.
* `cylX h (s, t) = edge(s) h^x(s, t)`, `cylY h (s, t) = edge(s) h^y(-s, -t)`: both ends as functions on `ℝ × S¹` which decay for `s → ∞`;
  `continuous_cylX`, `cylX_per`.
* **`isScCyl_cylX`**, **`isScCyl_cylY`**: if `h(x)` is an sc-smooth family, then so are `cylX (h x)`, `cylY (h x)`.
* **`exists_sc_of_cyl`**: conversely, two sc-smooth families `H₁`, `H₂` of continuous functions on the cylinder define an sc-smooth family
  `h(x)` with `h^x(s, t) = H₁(s, t)`, `h^y(s', t') = H₂(-s', -t')`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.General

noncomputable section

namespace SFT

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- A smooth function, `0` for `s ≤ 0` and `1` for `s ≥ 1`. -/
abbrev edge (s : ℝ) : ℝ := Real.smoothTransition s

lemma mult_edge (n : ℕ) : Mult n edge := cbdd_step.mult n

/-! ## 1. The operators on one component -/

section Scalar

lemma kills_edgeP : Kills (mulSc 3 δ h0 hmono mult_edge) (Ioi 0) := fun m u hu => by
  have h1 : Van univ (valCLM (3 + m) (δ_nonneg δ h0 hmono m) (mulHL edge (mult_edge (3 + m)) u)) :=
    van_mulHL hu _ fun s _ hs => Real.smoothTransition.zero_of_nonpos (not_lt.1 hs)
  refine valCLM_injective (Lp.ext ?_)
  filter_upwards [h1, val_zero_ae (k := 3 + m) (hd := δ_nonneg δ h0 hmono m)] with p h2 h3
  exact (h2 (mem_univ _)).trans h3.symm

variable (δ h0 hmono) in
/-- `w ↦ edge(s) w(s, t)`. -/
def edgeP : ScOperator (scHalfPosOff 3 δ h0 hmono) (Zs δ h0 hmono 3) :=
  quotOp (mulSc 3 δ h0 hmono mult_edge) (Ioi 0) measurableSet_Ioi

lemma kills_edgeN : Kills ((mulSc 3 δ h0 hmono mult_edge).comp (saQJVA_reflSc 3 δ h0 hmono (0, 0))) (Iio 0) := fun m u hu => by
  have q := (measurePreserving_rfT 0 0).quasiMeasurePreserving
  refine valCLM_injective (Lp.ext ?_)
  filter_upwards [val_mulHL edge (mult_edge (3 + m)) (reflH 0 0 u), val_reflH 0 0 u, q.ae hu,
    val_zero_ae (k := 3 + m) (hd := δ_nonneg δ h0 hmono m)] with p h1 h2 h3 h4
  refine Eq.trans ?_ h4.symm
  refine h1.trans ?_
  rcases le_or_gt p.1 0 with h | h
  · exact (congrArg (· * _) (Real.smoothTransition.zero_of_nonpos h)).trans (zero_mul _)
  · have h5 : (rfT 0 0 p).1 < 0 := by change 0 - p.1 < 0; linarith
    exact (congrArg (edge p.1 * ·) (h2.trans (h3 h5))).trans (mul_zero _)

variable (δ h0 hmono) in
/-- `w ↦ edge(s) w(-s, -t)`. -/
def edgeN : ScOperator (scHalfNegOff 3 δ h0 hmono) (Zs δ h0 hmono 3) :=
  quotOp ((mulSc 3 δ h0 hmono mult_edge).comp (saQJVA_reflSc 3 δ h0 hmono (0, 0))) (Iio 0) measurableSet_Iio

end Scalar

/-! ## 2. The two ends as functions on the cylinder -/

section Values

/-- `s ↦ max(s, 0)`. -/
def clampP (s : ℝ) : Ici (0 : ℝ) := ⟨max s 0, mem_Ici.2 (le_max_right s 0)⟩

/-- `s ↦ -max(s, 0)`. -/
def clampN (s : ℝ) : Iic (0 : ℝ) := ⟨-max s 0, mem_Iic.2 (neg_nonpos.2 (le_max_right s 0))⟩

lemma clampP_of_nonneg {s : ℝ} (hs : 0 ≤ s) : clampP s = ⟨s, hs⟩ := Subtype.ext (max_eq_left hs)

lemma clampN_of_nonneg {s : ℝ} (hs : 0 ≤ s) : clampN s = ⟨-s, neg_nonpos.2 hs⟩ :=
  Subtype.ext (congrArg Neg.neg (max_eq_left hs))

lemma continuous_clampP : Continuous clampP := (continuous_id.max continuous_const).subtype_mk _

lemma continuous_clampN : Continuous clampN := (continuous_id.max continuous_const).neg.subtype_mk _

/-- `edge(s) h^x(s, t)`. -/
def cylX (h : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ) : Tgt N :=
  edge p.1 • valP h (clampP p.1, (p.2 : S1))

/-- `edge(s) h^y(-s, -t)`. -/
def cylY (h : (orbitSc N δ h0 hmono) 0) (p : ℝ × ℝ) : Tgt N :=
  edge p.1 • valN h (clampN p.1, ((-p.2 : ℝ) : S1))

variable (h : (orbitSc N δ h0 hmono) 0)

lemma cylX_per (s t : ℝ) : cylX h (s, t + 1) = cylX h (s, t) := by
  simp only [cylX, AddCircle.coe_add_period]

lemma cylY_per (s t : ℝ) : cylY h (s, t + 1) = cylY h (s, t) := by
  have : ((-(t + 1) : ℝ) : S1) = ((-t : ℝ) : S1) := by
    rw [AddCircle.coe_neg, AddCircle.coe_neg, AddCircle.coe_add_period]
  simp only [cylY, this]

lemma continuous_cylX : Continuous (cylX h) := by
  have h1 : Continuous fun p : ℝ × ℝ => (clampP p.1, (p.2 : S1)) :=
    (continuous_clampP.comp continuous_fst).prodMk ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd)
  exact (Real.smoothTransition.continuous.comp continuous_fst).smul ((continuous_valP h).comp h1)

lemma continuous_cylY : Continuous (cylY h) := by
  have h1 : Continuous fun p : ℝ × ℝ => (clampN p.1, ((-p.2 : ℝ) : S1)) :=
    (continuous_clampN.comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd.neg)
  exact (Real.smoothTransition.continuous.comp continuous_fst).smul ((continuous_valN h).comp h1)

lemma crd_smul' (c : ℝ) (i : Option (Fin N)) (v : Tgt N) : crd i (c • v) = c * crd i v := by
  cases i <;> rfl

lemma hasVal_edgeP (i : Option (Fin N)) :
    HasVal δ h0 hmono (edgeP δ h0 hmono 0 (h i).1) fun p => crd i (cylX h p) := by
  obtain ⟨(u : H (3 + 0) (δ_nonneg δ h0 hmono 0)), hu⟩ :=
    resQ_surjective 3 δ h0 hmono (Ioi 0) measurableSet_Ioi 0 (h i).1
  have h1 : edgeP δ h0 hmono 0 (h i).1 = mulHL edge (mult_edge (3 + 0)) u :=
    (congrArg (edgeP δ h0 hmono 0) hu.symm).trans (quotOp_mk kills_edgeP measurableSet_Ioi 0 u)
  have h2 : ∀ q, fnC (Ici 0) (modP δ h0 hmono) (two_le_three_add 0) (h i).1 q =
      repC (two_le_three_add 0) u (q.1, q.2) := fun q =>
    (congrArg (fun w => fnC (Ici 0) (modP δ h0 hmono) (two_le_three_add 0) w q) hu.symm).trans
      (congrFun (fnC_π (modP δ h0 hmono) halfPos (two_le_three_add 0) u) q)
  refine HasVal.congr (f := fun p => edge p.1 * repC (two_le_three_add 0) u (p.1, (p.2 : S1))) ?_
    (Eventually.of_forall fun p => ?_)
  · rw [h1]
    filter_upwards [val_mulHL edge (mult_edge (3 + 0)) u, repC_ae (two_le_three_add 0) u] with p h3 h4
    exact h3.trans (congrArg (edge p.1 * ·) h4)
  · refine Eq.trans ?_ (crd_smul' (edge p.1) i (valP h (clampP p.1, (p.2 : S1)))).symm
    rw [valP, crd_ofCrd, h2]
    rcases le_or_gt p.1 0 with hp | hp
    · simp only [edge, Real.smoothTransition.zero_of_nonpos hp, zero_mul]
    · rw [clampP_of_nonneg hp.le]

lemma hasVal_edgeN (i : Option (Fin N)) :
    HasVal δ h0 hmono (edgeN δ h0 hmono 0 (h i).2) fun p => crd i (cylY h p) := by
  obtain ⟨(u : H (3 + 0) (δ_nonneg δ h0 hmono 0)), hu⟩ :=
    resQ_surjective 3 δ h0 hmono (Iio 0) measurableSet_Iio 0 (h i).2
  have h1 : edgeN δ h0 hmono 0 (h i).2 = mulHL edge (mult_edge (3 + 0)) (reflH 0 0 u) :=
    (congrArg (edgeN δ h0 hmono 0) hu.symm).trans (quotOp_mk kills_edgeN measurableSet_Iio 0 u)
  have h2 : ∀ q, fnC (Iic 0) (modN δ h0 hmono) (two_le_three_add 0) (h i).2 q =
      repC (two_le_three_add 0) u (q.1, q.2) := fun q =>
    (congrArg (fun w => fnC (Iic 0) (modN δ h0 hmono) (two_le_three_add 0) w q) hu.symm).trans
      (congrFun (fnC_π (modN δ h0 hmono) halfNeg (two_le_three_add 0) u) q)
  have h4 : (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) (reflH 0 0 u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => (fun q : ℝ × ℝ => repC (two_le_three_add 0) u (q.1, (q.2 : S1))) (0 - p.1, 0 - p.2) :=
    ae_reflH (g := fun q : ℝ × ℝ => repC (two_le_three_add 0) u (q.1, (q.2 : S1)))
      (fun s t => congrArg (fun x => repC (two_le_three_add 0) u (s, x)) (AddCircle.coe_add_period 1 t)) (repC_ae (two_le_three_add 0) u)
  refine HasVal.congr (f := fun p => edge p.1 * repC (two_le_three_add 0) u (0 - p.1, ((0 - p.2 : ℝ) : S1))) ?_
    (Eventually.of_forall fun p => ?_)
  · rw [h1]
    filter_upwards [val_mulHL edge (mult_edge (3 + 0)) (reflH 0 0 u), h4] with p h3 h4
    exact h3.trans (congrArg (edge p.1 * ·) h4)
  · refine Eq.trans ?_ (crd_smul' (edge p.1) i (valN h (clampN p.1, ((-p.2 : ℝ) : S1)))).symm
    rw [valN, crd_ofCrd, h2]
    rcases le_or_gt p.1 0 with hp | hp
    · simp only [edge, Real.smoothTransition.zero_of_nonpos hp, zero_mul]
    · rw [clampN_of_nonneg hp.le]; simp only [zero_sub]

end Values

/-! ## 3. Sc-smooth families -/

section Families

variable {X : ScBanach} {U : Set (X 0)} {k : ℕ}

/-- The coordinate as a linear functional. -/
def crdL' (i : Option (Fin N)) : Tgt N →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := crd i
    map_add' := fun a b => by cases i <;> rfl
    map_smul' := fun c a => crd_smul' c i a }

/-- A family is sc-smooth if its coordinates are. -/
lemma isScCyl_of_crd (hU : IsScDomain X U) {F : X 0 → ℝ × ℝ → Tgt N}
    (h : ∀ i, IsScCyl δ h0 hmono k U fun x p => crd i (F x p)) : IsScCyl δ h0 hmono k U F := by
  classical
  refine (IsScCyl.sum hU Finset.univ fun i _ =>
    (h i).clm ((ofCrdL N).comp (ContinuousLinearMap.single ℝ (fun _ => ℝ) i))).congr fun x _ => funext fun p => ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [← map_sum]
  have h1 : ∑ i, ContinuousLinearMap.single ℝ (fun _ : Option (Fin N) => ℝ) i (crd i (F x p)) =
      fun i => crd i (F x p) := Finset.univ_sum_single fun i => crd i (F x p)
  exact (congrArg (ofCrdL N) h1).trans (crd_ext (p := ofCrd fun i => crd i (F x p)) fun j => crd_ofCrd _ j)

variable {q : X 0 → (orbitSc N δ h0 hmono) 0}

theorem isScCyl_cylX (hU : IsScDomain X U) (hq : IsScSmooth U q) :
    IsScCyl δ h0 hmono 3 U fun x => cylX (q x) := by
  refine isScCyl_of_crd hU fun i ℓ => ?_
  have h1 := IsScSmooth.fst hU (IsScSmooth.comp hU (isScDomain_univ _)
    ((saQJVB_projSc (fun _ : Option (Fin N) => scFHat 3 δ h0 hmono) i).isScSmooth (isScDomain_univ _)) hq (mapsTo_univ _ _))
  have h2 := IsScSmooth.comp hU (isScDomain_univ _) ((edgeP δ h0 hmono).isScSmooth (isScDomain_univ _)) h1
    (mapsTo_univ _ _)
  refine ⟨_, IsScSmooth.comp hU (isScDomain_univ _)
    ((smulSc (ℓ 1) (ScOperator.id _)).isScSmooth (isScDomain_univ _)) h2 (mapsTo_univ _ _), fun x _ => ?_⟩
  refine ((hasVal_edgeP (q x) i).smul (ℓ 1)).congr (Eventually.of_forall fun p => ?_)
  beta_reduce
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

theorem isScCyl_cylY (hU : IsScDomain X U) (hq : IsScSmooth U q) :
    IsScCyl δ h0 hmono 3 U fun x => cylY (q x) := by
  refine isScCyl_of_crd hU fun i ℓ => ?_
  have h1 := IsScSmooth.snd hU (IsScSmooth.comp hU (isScDomain_univ _)
    ((saQJVB_projSc (fun _ : Option (Fin N) => scFHat 3 δ h0 hmono) i).isScSmooth (isScDomain_univ _)) hq (mapsTo_univ _ _))
  have h2 := IsScSmooth.comp hU (isScDomain_univ _) ((edgeN δ h0 hmono).isScSmooth (isScDomain_univ _)) h1
    (mapsTo_univ _ _)
  refine ⟨_, IsScSmooth.comp hU (isScDomain_univ _)
    ((smulSc (ℓ 1) (ScOperator.id _)).isScSmooth (isScDomain_univ _)) h2 (mapsTo_univ _ _), fun x _ => ?_⟩
  refine ((hasVal_edgeN (q x) i).smul (ℓ 1)).congr (Eventually.of_forall fun p => ?_)
  beta_reduce
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- The value of the class of a continuous function on `[0,∞) × S¹`. -/
lemma fnC_qPo {w : (Zs δ h0 hmono 3) 0} {f : ℝ × ℝ → ℝ} (hw : HasVal δ h0 hmono w f) (hf : Continuous f)
    (hper : ∀ s t, f (s, t + 1) = f (s, t)) (s : Ici (0 : ℝ)) (t : ℝ) :
    fnC (Ici 0) (modP δ h0 hmono) (two_le_three_add 0) (qPoSc 3 δ h0 hmono 0 w) (s, (t : S1)) = f (s, t) := by
  refine (congrFun (fnC_π (modP δ h0 hmono) halfPos (two_le_three_add 0) w) (s, (t : S1))).trans ?_
  refine congrFun (gwIsoQ_rep_unique (g₁ := fun p => repC (two_le_three_add 0) w (p.1, (p.2 : S1))) (g₂ := f)
    ((continuous_repC _ _).comp (continuous_fst.prodMk ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd)))
    hf (fun s t => congrArg (fun x => repC (two_le_three_add 0) w (s, x)) (AddCircle.coe_add_period 1 t)) hper ?_) ((s : ℝ), t)
  exact Filter.EventuallyEq.trans (Filter.EventuallyEq.symm (repC_ae (two_le_three_add 0) w)) hw

/-- The value of the class of a continuous function on `(-∞,0] × S¹`. -/
lemma fnC_qNo {w : (Zs δ h0 hmono 3) 0} {f : ℝ × ℝ → ℝ} (hw : HasVal δ h0 hmono w f) (hf : Continuous f)
    (hper : ∀ s t, f (s, t + 1) = f (s, t)) (s : Iic (0 : ℝ)) (t : ℝ) :
    fnC (Iic 0) (modN δ h0 hmono) (two_le_three_add 0) (qNoSc 3 δ h0 hmono 0 w) (s, (t : S1)) = f (s, t) := by
  refine (congrFun (fnC_π (modN δ h0 hmono) halfNeg (two_le_three_add 0) w) (s, (t : S1))).trans ?_
  refine congrFun (gwIsoQ_rep_unique (g₁ := fun p => repC (two_le_three_add 0) w (p.1, (p.2 : S1))) (g₂ := f)
    ((continuous_repC _ _).comp (continuous_fst.prodMk ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd)))
    hf (fun s t => congrArg (fun x => repC (two_le_three_add 0) w (s, x)) (AddCircle.coe_add_period 1 t)) hper ?_) ((s : ℝ), t)
  exact Filter.EventuallyEq.trans (Filter.EventuallyEq.symm (repC_ae (two_le_three_add 0) w)) hw

/-- **Two sc-smooth families of continuous functions on the cylinder give an sc-smooth family in `H^{3,δ}(D)`**:
`h^x(s, t) = H₁(s, t)`, `h^y(s', t') = H₂(-s', -t')`. -/
theorem exists_sc_of_cyl (hU : IsScDomain X U) {H₁ H₂ : X 0 → ℝ × ℝ → Tgt N}
    (h₁ : IsScCyl δ h0 hmono 3 U H₁) (h₂ : IsScCyl δ h0 hmono 3 U H₂)
    (c₁ : ∀ x ∈ U, Continuous (H₁ x)) (c₂ : ∀ x ∈ U, Continuous (H₂ x))
    (p₁ : ∀ x ∈ U, ∀ s t, H₁ x (s, t + 1) = H₁ x (s, t)) (p₂ : ∀ x ∈ U, ∀ s t, H₂ x (s, t + 1) = H₂ x (s, t)) :
    ∃ g : X 0 → (orbitSc N δ h0 hmono) 0, IsScSmooth U g ∧ ∀ x ∈ U,
      (∀ (s : Ici (0 : ℝ)) (t : ℝ), valP (g x) (s, (t : S1)) = H₁ x (s, t)) ∧
      ∀ (s : Iic (0 : ℝ)) (t : ℝ), valN (g x) (s, (t : S1)) = H₂ x (-s, -t) := by
  choose r₁ hr₁ v₁ using fun i => h₁ (crdL' i)
  choose r₂ hr₂ v₂ using fun i => h₂ (crdL' i)
  have k₁ : ∀ i, IsScSmooth U fun x => qPoSc 3 δ h0 hmono 0 (r₁ i x) := fun i =>
    IsScSmooth.comp hU (isScDomain_univ _) ((qPoSc 3 δ h0 hmono).isScSmooth (isScDomain_univ _)) (hr₁ i)
      (mapsTo_univ _ _)
  have k₂ : ∀ i, IsScSmooth U fun x => qNoSc 3 δ h0 hmono 0 (saQJVA_reflSc 3 δ h0 hmono (0, 0) 0 (r₂ i x)) :=
    fun i => IsScSmooth.comp hU (isScDomain_univ _) ((qNoSc 3 δ h0 hmono).isScSmooth (isScDomain_univ _))
      (IsScSmooth.comp hU (isScDomain_univ _) ((saQJVA_reflSc 3 δ h0 hmono (0, 0)).isScSmooth (isScDomain_univ _))
        (hr₂ i) (mapsTo_univ _ _)) (mapsTo_univ _ _)
  refine ⟨fun x i => (qPoSc 3 δ h0 hmono 0 (r₁ i x),
    qNoSc 3 δ h0 hmono 0 (saQJVA_reflSc 3 δ h0 hmono (0, 0) 0 (r₂ i x))),
    saQJVB_isScSmooth_pi (F := fun _ : Option (Fin N) => scFHat 3 δ h0 hmono) hU
      fun i => IsScSmooth.scPair hU (k₁ i) (k₂ i), fun x hx => ⟨fun s t => ?_, fun s t => ?_⟩⟩
  · refine crd_ext fun i => (crd_ofCrd _ i).trans ?_
    exact fnC_qPo (v₁ i x hx) ((crdL' i).continuous.comp (c₁ x hx))
      (fun s t => congrArg (crdL' i) (p₁ x hx s t)) s t
  · refine crd_ext fun i => (crd_ofCrd _ i).trans ?_
    have h3 : HasVal δ h0 hmono (saQJVA_reflSc 3 δ h0 hmono (0, 0) 0 (r₂ i x))
        fun p => crdL' i (H₂ x (0 - p.1, 0 - p.2)) :=
      ae_reflH (g := fun p => crdL' i (H₂ x p)) (fun s t => congrArg (crdL' i) (p₂ x hx s t)) (v₂ i x hx)
    refine (fnC_qNo h3 ((crdL' i).continuous.comp ((c₂ x hx).comp (by fun_prop))) (fun s t => ?_) s t).trans ?_
    · have h4 := p₂ x hx (0 - s) (0 - (t + 1))
      rw [show (0 : ℝ) - (t + 1) + 1 = 0 - t by ring] at h4
      exact congrArg (crdL' i) h4.symm
    · simp only [zero_sub]; rfl

end Families

end SFT
