import GWMemoir.General.AtlasClasses

/-!
# The space `H^{2,δ₀}(S, Λ^{0,1} ⊗ u^*TQ)` for an arbitrary nodal surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 6–8) and §2.4
(p. 51): the complex anti-linear forms `ξ(y) : T_yS → T_{u(y)}Q` along a smooth map `u`, of class
`H^{2+n}_loc` off the nodes and of class `(2 + n, δ_n)` at the nodal points, where in holomorphic
polar coordinates `ξ` is read by its value on `∂_s`.  There is no asymptotic constant and no
matching condition.  The value of `ξ` at a nodal point carries no information; we set it to `0`.

* `HolAtlas.discForm`, `HolAtlas.neckForm`: the cut-off representatives in the discs and necks of a
  holomorphic atlas; an anti-linear form is determined by its value on `∂_s`.
* `HolAtlas.formBlocks δ`: the space of the tuples, `∏ H^{2+n,δ_n}(ℝ × S¹)` on level `n`.
* `IsForm 𝒥 ξ`: anti-linear and continuous off the nodes, and `0` at the nodal points.
* `FormClass k δ u ξ`: the class, without an atlas.
* **`HolAtlas.exists_formRep`**, **`HolAtlas.formClass_of_rep`**: a form has representatives in level
  `n` if and only if it is of class `(2 + n, δ_n)`; hence the levels do not depend on the atlas.
* `HolAtlas.formSpace`: the space, a closed subspace (**`HolAtlas.isClosed_formSpace`**);
  `HolAtlas.exists_form_bound`: the evaluations at points are bounded.
* `HolAtlas.toForm`, `HolAtlas.continuous_toForm`; **`HolAtlas.exists_clm_form`**: bounded operators
  into the levels from qualitative regularity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} (JJ : ComplexAlong (E := E) u)

/-! ## 1. Forms and their class -/

/-- **A `(0,1)`-form along `u`**: anti-linear and continuous off the nodes, `0` at the nodes. -/
structure IsForm (ξ : Form E X) : Prop where
  anti : ∀ y ∉ nodalPts X, JJ.IsAnti ξ y
  cont : ∀ y ∉ nodalPts X, FormCont u ξ y
  node : ∀ y ∈ nodalPts X, ξ y = 0

variable (u) in
/-- **The class `(k, δ)` of a form**: `H^k_loc` off the nodes and `(k, δ)` at the nodal points. -/
def FormClass (k : ℕ) (δ : ℝ) (ξ : Form E X) : Prop :=
  (∀ y ∉ nodalPts X, FormReg u k ξ y) ∧ ∀ x ∈ nodalPts X, FormEnd u k δ ξ x

variable {JJ}

lemma eventually_off {y : X.S} (hy : y ∉ nodalPts X) : ∀ᶠ z in 𝓝 y, z ∉ nodalPts X :=
  (finite_nodalPts X).isClosed.isOpen_compl.mem_nhds hy

lemma eventually_off_node (y : X.S) : ∀ᶠ z in 𝓝[≠] y, z ∉ nodalPts X := by
  have h : (nodalPts X \ {y})ᶜ ∈ 𝓝 y :=
    (((finite_nodalPts X).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with z hz hne hzn
  exact hz ⟨hzn, hne⟩

lemma eventually_anti {ξ : Form E X} (h : ∀ y ∉ nodalPts X, JJ.IsAnti ξ y) {y : X.S}
    (hy : y ∉ nodalPts X) : ∀ᶠ z in 𝓝 y, JJ.IsAnti ξ z := (eventually_off hy).mono h

lemma eventually_anti_node {ξ : Form E X} (h : ∀ y ∉ nodalPts X, JJ.IsAnti ξ y) (y : X.S) :
    ∀ᶠ z in 𝓝[≠] y, JJ.IsAnti ξ z := (eventually_off_node y).mono h

lemma formRead_add (κ : OpenPartialHomeomorph X.S ℂ) (ψ : OpenPartialHomeomorph Q E)
    (ξ ξ' : Form E X) (y : X.S) :
    formRead u κ ψ (ξ + ξ') y = formRead u κ ψ ξ y + formRead u κ ψ ξ' y := by
  simp only [formRead, Pi.add_apply, add_apply, map_add]

lemma formRead_smul (κ : OpenPartialHomeomorph X.S ℂ) (ψ : OpenPartialHomeomorph Q E)
    (c : ℝ) (ξ : Form E X) (y : X.S) :
    formRead u κ ψ (c • ξ) y = c • formRead u κ ψ ξ y := by
  simp only [formRead, Pi.smul_apply, smul_apply, map_smul]

lemma paramRead_add (κ : OpenPartialHomeomorph X.S ℂ) (ψ : OpenPartialHomeomorph Q E)
    (e e' : ℝ × ℝ → ℂ) (ξ ξ' : Form E X) (p : ℝ × ℝ) :
    paramRead u κ ψ e e' (ξ + ξ') p = paramRead u κ ψ e e' ξ p + paramRead u κ ψ e e' ξ' p := by
  simp only [paramRead, Pi.add_apply, add_apply, map_add]

lemma paramRead_smul (κ : OpenPartialHomeomorph X.S ℂ) (ψ : OpenPartialHomeomorph Q E)
    (e e' : ℝ × ℝ → ℂ) (c : ℝ) (ξ : Form E X) (p : ℝ × ℝ) :
    paramRead u κ ψ e e' (c • ξ) p = c • paramRead u κ ψ e e' ξ p := by
  simp only [paramRead, Pi.smul_apply, smul_apply, map_smul]

lemma ComplexAlong.IsAnti.add {ξ ξ' : Form E X} {y : X.S} (h : JJ.IsAnti ξ y)
    (h' : JJ.IsAnti ξ' y) : JJ.IsAnti (ξ + ξ') y := fun v => by
  simp only [Pi.add_apply, add_apply, h v, h' v, map_add, neg_add]

lemma ComplexAlong.IsAnti.smul {ξ : Form E X} {y : X.S} (h : JJ.IsAnti ξ y) (c : ℝ) :
    JJ.IsAnti (c • ξ) y := fun v => by
  simp only [Pi.smul_apply, smul_apply, h v, map_smul, smul_neg]

lemma isForm_zero : IsForm JJ (0 : Form E X) where
  anti _ _ v := by simp
  cont y _ := by
    obtain ⟨κ, hκ, hy, -⟩ := p1so_exists_holChart X y
    refine ⟨κ, hκ, hy, chartAt E (u y), HolAtlas.chartAt_mem _, mem_chart_source E _, ?_⟩
    have : formRead u κ (chartAt E (u y)) (0 : Form E X) = fun _ => 0 := by
      funext z; simp [formRead]
    rw [this]; exact continuousAt_const
  node _ _ := rfl

theorem IsForm.add (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {ξ ξ' : Form E X} (h : IsForm JJ ξ)
    (h' : IsForm JJ ξ') : IsForm JJ (ξ + ξ') where
  anti y hy := (h.anti y hy).add (h'.anti y hy)
  cont y hy := by
    obtain ⟨κ, hκ, hyκ, ψ, hψ, hyψ, h1⟩ := h.cont y hy
    refine ⟨κ, hκ, hyκ, ψ, hψ, hyψ, ?_⟩
    have h2 := (h'.cont y hy).all hu (eventually_anti h'.anti hy) hκ hyκ hψ hyψ
    exact (h1.add h2).congr (Eventually.of_forall fun z => (formRead_add κ ψ ξ ξ' z).symm)
  node y hy := by simp [h.node y hy, h'.node y hy]

theorem IsForm.smul {ξ : Form E X} (h : IsForm JJ ξ) (c : ℝ) : IsForm JJ (c • ξ) where
  anti y hy := (h.anti y hy).smul c
  cont y hy := by
    obtain ⟨κ, hκ, hyκ, ψ, hψ, hyψ, h1⟩ := h.cont y hy
    exact ⟨κ, hκ, hyκ, ψ, hψ, hyψ, (h1.const_smul c).congr
      (Eventually.of_forall fun z => (formRead_smul κ ψ c ξ z).symm)⟩
  node y hy := by simp [h.node y hy]

lemma IsForm.sub (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {ξ ξ' : Form E X} (h : IsForm JJ ξ)
    (h' : IsForm JJ ξ') : IsForm JJ (ξ - ξ') := by
  have := h.add hu (h'.smul (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg] at this

/-! ## 2. The representatives in an atlas -/

namespace HolAtlas

variable (A : HolAtlas (E := E) X u)

/-- The representative of `ξ` in the disc `i`, coordinate `k`. -/
def discForm (i : A.ι) (k : Fin (finrank ℝ E)) (ξ : Form E X) (p : ℝ × ℝ) : ℝ :=
  discCut p * p1wiCo E k (paramRead u (A.disc i) (A.discQ i) stripDisc dStrip ξ p)

/-- The representative of `ξ` at the nodal point `x`, coordinate `k`. -/
def neckForm (x : nodalPts X) (k : Fin (finrank ℝ E)) (ξ : Form E X) (p : ℝ × ℝ) : ℝ :=
  Real.smoothTransition p.1 * p1wiCo E k (polarRead u (A.neck x) (A.neckQ x) ξ p)

lemma discForm_add (i : A.ι) (k : Fin (finrank ℝ E)) (ξ ξ' : Form E X) :
    A.discForm i k (ξ + ξ') = A.discForm i k ξ + A.discForm i k ξ' := by
  funext p; simp only [discForm, paramRead_add, map_add, mul_add, Pi.add_apply]

lemma discForm_smul (i : A.ι) (k : Fin (finrank ℝ E)) (c : ℝ) (ξ : Form E X) :
    A.discForm i k (c • ξ) = c • A.discForm i k ξ := by
  funext p; simp only [discForm, paramRead_smul, map_smul, smul_eq_mul, Pi.smul_apply]; ring

lemma neckForm_add (x : nodalPts X) (k : Fin (finrank ℝ E)) (ξ ξ' : Form E X) :
    A.neckForm x k (ξ + ξ') = A.neckForm x k ξ + A.neckForm x k ξ' := by
  funext p; simp only [neckForm, polarRead, paramRead_add, map_add, mul_add, Pi.add_apply]

lemma neckForm_smul (x : nodalPts X) (k : Fin (finrank ℝ E)) (c : ℝ) (ξ : Form E X) :
    A.neckForm x k (c • ξ) = c • A.neckForm x k ξ := by
  funext p
  simp only [neckForm, polarRead, paramRead_smul, map_smul, smul_eq_mul, Pi.smul_apply]; ring

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The space of the tuples of representatives of forms:
`∏_{discs × coordinates} H^{2+n,δ_n} × ∏_{nodal points × coordinates} H^{2+n,δ_n}`. -/
def formBlocks : ScBanach :=
  haveI := Classical.decEq A.ι
  (finPiSc fun _ : A.ι × Fin (finrank ℝ E) => Neck.scCylOff 2 δ h0 hmono).prod
    (finPiSc fun _ : nodalPts X × Fin (finrank ℝ E) => Neck.scCylOff 2 δ h0 hmono)

variable {A δ h0 hmono}

/-- The disc block `(i, k)` of an element of level `n`. -/
def fDisc {n : ℕ} (v : (A.formBlocks δ h0 hmono) n) (i : A.ι) (k : Fin (finrank ℝ E)) :
    H (2 + n) (Neck.δ_nonneg δ h0 hmono n) := v.1 (i, k)

/-- The neck block `(x, k)` of an element of level `n`. -/
def fNeck {n : ℕ} (v : (A.formBlocks δ h0 hmono) n) (x : nodalPts X) (k : Fin (finrank ℝ E)) :
    H (2 + n) (Neck.δ_nonneg δ h0 hmono n) := v.2 (x, k)

lemma val_fDisc_toBase {n : ℕ} (v : (A.formBlocks δ h0 hmono) n) (i : A.ι)
    (k : Fin (finrank ℝ E)) :
    H.val (fDisc ((A.formBlocks δ h0 hmono).toBase n v) i k) = H.val (fDisc v i k) := by
  classical
  have h1 := congrArg (fun w : (A.formBlocks δ h0 hmono) 0 => w.1 (i, k)) (ScBanach.prod_toBase
    (finPiSc fun _ : A.ι × Fin (finrank ℝ E) => Neck.scCylOff 2 δ h0 hmono)
    (finPiSc fun _ : nodalPts X × Fin (finrank ℝ E) => Neck.scCylOff 2 δ h0 hmono) n v)
  have h2 := congrFun (finPiScale_toBase (fun _ : A.ι × Fin (finrank ℝ E) =>
    (Neck.scCylOff 2 δ h0 hmono).toScScale) n v.1) (i, k)
  exact (congrArg H.val (h1.trans h2)).trans (Neck.val_toBaseOff 2 δ h0 hmono n _)

lemma val_fNeck_toBase {n : ℕ} (v : (A.formBlocks δ h0 hmono) n) (x : nodalPts X)
    (k : Fin (finrank ℝ E)) :
    H.val (fNeck ((A.formBlocks δ h0 hmono).toBase n v) x k) = H.val (fNeck v x k) := by
  classical
  have h1 := congrArg (fun w : (A.formBlocks δ h0 hmono) 0 => w.2 (x, k)) (ScBanach.prod_toBase
    (finPiSc fun _ : A.ι × Fin (finrank ℝ E) => Neck.scCylOff 2 δ h0 hmono)
    (finPiSc fun _ : nodalPts X × Fin (finrank ℝ E) => Neck.scCylOff 2 δ h0 hmono) n v)
  have h2 := congrFun (finPiScale_toBase (fun _ : nodalPts X × Fin (finrank ℝ E) =>
    (Neck.scCylOff 2 δ h0 hmono).toScScale) n v.2) (x, k)
  exact (congrArg H.val (h1.trans h2)).trans (Neck.val_toBaseOff 2 δ h0 hmono n _)

/-- `v` is the tuple of the representatives of `ξ`. -/
def IsFormRep {n : ℕ} (ξ : Form E X) (v : (A.formBlocks δ h0 hmono) n) : Prop :=
  (∀ i k, (H.val (fDisc v i k) : ℝ × ℝ → ℝ) =ᵐ[cyl] A.discForm i k ξ) ∧
    ∀ x k, (H.val (fNeck v x k) : ℝ × ℝ → ℝ) =ᵐ[cyl] A.neckForm x k ξ

/-- The relation read on level `n`. -/
theorem isFormRep_toBase {n : ℕ} {ξ : Form E X} {v : (A.formBlocks δ h0 hmono) n} :
    IsFormRep ξ ((A.formBlocks δ h0 hmono).toBase n v) ↔ IsFormRep ξ v := by
  simp only [IsFormRep, val_fDisc_toBase, val_fNeck_toBase]

variable {n : ℕ}

lemma isFormRep_zero : IsFormRep (0 : Form E X) (0 : (A.formBlocks δ h0 hmono) n) := by
  refine ⟨fun i k => ?_, fun x k => ?_⟩
  · have : A.discForm i k (0 : Form E X) = 0 := by simpa using A.discForm_smul i k 0 0
    rw [this]; exact val_zero_ae (k := 2 + n) (hd := Neck.δ_nonneg δ h0 hmono n)
  · have : A.neckForm x k (0 : Form E X) = 0 := by simpa using A.neckForm_smul x k 0 0
    rw [this]; exact val_zero_ae (k := 2 + n) (hd := Neck.δ_nonneg δ h0 hmono n)

lemma IsFormRep.add {ξ ξ' : Form E X} {v v' : (A.formBlocks δ h0 hmono) n} (h : IsFormRep ξ v)
    (h' : IsFormRep ξ' v') : IsFormRep (ξ + ξ') (v + v') := by
  refine ⟨fun i k => ?_, fun x k => ?_⟩
  · rw [discForm_add]
    filter_upwards [val_add_ae (fDisc v i k) (fDisc v' i k), h.1 i k, h'.1 i k] with p h1 h2 h3
    exact h1.trans (by rw [h2, h3]; rfl)
  · rw [neckForm_add]
    filter_upwards [val_add_ae (fNeck v x k) (fNeck v' x k), h.2 x k, h'.2 x k] with p h1 h2 h3
    exact h1.trans (by rw [h2, h3]; rfl)

lemma IsFormRep.smul {ξ : Form E X} {v : (A.formBlocks δ h0 hmono) n} (h : IsFormRep ξ v)
    (c : ℝ) : IsFormRep (c • ξ) (c • v) := by
  refine ⟨fun i k => ?_, fun x k => ?_⟩
  · rw [discForm_smul]
    filter_upwards [val_smul_ae c (fDisc v i k), h.1 i k] with p h1 h2
    exact h1.trans (by rw [h2]; rfl)
  · rw [neckForm_smul]
    filter_upwards [val_smul_ae c (fNeck v x k), h.2 x k] with p h1 h2
    exact h1.trans (by rw [h2]; rfl)

lemma IsFormRep.sub {ξ ξ' : Form E X} {v v' : (A.formBlocks δ h0 hmono) n} (h : IsFormRep ξ v)
    (h' : IsFormRep ξ' v') : IsFormRep (ξ - ξ') (v - v') := by
  have := h.add (h'.smul (-1))
  rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this

/-- **A form has at most one tuple of representatives.** -/
theorem IsFormRep.unique {ξ : Form E X} {v w : (A.formBlocks δ h0 hmono) n} (h : IsFormRep ξ v)
    (h' : IsFormRep ξ w) : v = w :=
  Prod.ext (funext fun ⟨i, k⟩ => H_ext_ae ((h.1 i k).trans (h'.1 i k).symm))
    (funext fun ⟨x, k⟩ => H_ext_ae ((h.2 x k).trans (h'.2 x k).symm))

/-! ## 3. The representatives and the class -/

lemma discPt_off {i : A.ι} {p : ℝ × ℝ} (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 4) :
    (A.disc i).symm (stripDisc p) ∉ nodalPts X := fun h =>
  Set.disjoint_left.1 (A.disc_avoid i) ((A.disc i).map_target (A.mem_disc_target' hp)) h

lemma neckPt_off (hA : A.IsSeparated) {x : nodalPts X} {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    A.neckPt x p ∉ nodalPts X := fun hy =>
  A.neckPt_ne (x := x) hp (congrArg Subtype.val (hA x ⟨_, hy⟩ (A.neckPt_mem hp)))

lemma polarRead_per (κ : OpenPartialHomeomorph X.S ℂ) (ψ : OpenPartialHomeomorph Q E)
    (ξ : Form E X) (s t : ℝ) : polarRead u κ ψ ξ (s, t + 1) = polarRead u κ ψ ξ (s, t) := by
  simp only [polarRead, paramRead, dPolar, expPolar_add_one]

/-- **A form of class `(2 + n, δ_n)` has representatives in level `n`.** -/
theorem exists_formRep (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hA : A.IsSeparated)
    {ξ : Form E X} (hξ : ∀ y ∉ nodalPts X, JJ.IsAnti ξ y) (h : FormClass u (2 + n) (δ n) ξ) :
    ∃ v : (A.formBlocks δ h0 hmono) n, IsFormRep ξ v := by
  have h1 : ∀ q : A.ι × Fin (finrank ℝ E), ∃ a : H (2 + n) (Neck.δ_nonneg δ h0 hmono n),
      (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] A.discForm q.1 q.2 ξ := fun q => by
    have k1 : ∀ p ∈ closedDisc, SobInvAt saGL (2 + n)
        (paramRead u (A.disc q.1) (A.discQ q.1) stripDisc dStrip ξ) p := fun p hp => by
      have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 4 := by
        simp only [closedDisc, mem_ofPred_eq] at hp; linarith
      have hoff := discPt_off (i := q.1) hp'
      have ht := A.mem_disc_target' (i := q.1) hp'
      exact (formReg_iff_strip hu (A.disc_hol q.1) (A.discQ_mem q.1) ht
        (A.disc_image q.1 _ ((A.disc q.1).map_target ht)) (eventually_anti hξ hoff)).1 (h.1 _ hoff)
    exact (discH_of_local k1 (Neck.δ_nonneg δ h0 hmono n) (p1wiCo E q.2)).2
  have h2 : ∀ q : nodalPts X × Fin (finrank ℝ E), ∃ a : H (2 + n) (Neck.δ_nonneg δ h0 hmono n),
      (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] A.neckForm q.1 q.2 ξ := fun q => by
    have k1 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → SobInvAt saGL (2 + n)
        (polarRead u (A.neck q.1) (A.neckQ q.1) ξ) p := fun p hp => by
      have hoff := neckPt_off hA (x := q.1) hp
      exact (formReg_iff_polar hu (A.neck_hol q.1) (A.neckQ_mem q.1) (A.mem_neck_target hp)
        (A.neck_image q.1 _ (A.neckPt_mem hp)) (eventually_anti hξ hoff)).1 (h.1 _ hoff)
    exact (neckH_of_local k1 (fun s t _ => polarRead_per _ _ _ s t)
      ((h.2 q.1.1 q.1.2).all hu (eventually_anti_node hξ _) (A.neck_hol q.1) (A.neck_mem q.1)
        (A.neck_zero q.1) (A.neckQ_mem q.1) (A.neck_image q.1 _ (A.neck_mem q.1)))
      (p1wiCo E q.2)).2
  choose a ha using h1
  choose b hb using h2
  exact ⟨(fun q => a q, fun q => b q), fun i k => ha (i, k), fun x k => hb (x, k)⟩

lemma continuousOn_disc_read (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {ξ : Form E X}
    (hξ : IsForm JJ ξ) (i : A.ι) :
    ContinuousOn (paramRead u (A.disc i) (A.discQ i) stripDisc dStrip ξ) discD := fun p hp => by
  have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 4 := by
    simp only [discD, mem_ofPred_eq] at hp; linarith
  have hoff := discPt_off (i := i) hp'
  have ht := A.mem_disc_target' (i := i) hp'
  exact (FormCont.param hu (A.disc_hol i) (A.discQ_mem i) contDiff_stripDisc
    (e' := dStrip) contDiff_const ht (A.disc_image i _ ((A.disc i).map_target ht))
    (eventually_anti hξ.anti hoff) (hξ.cont _ hoff)).continuousWithinAt

lemma continuousAt_neck_read (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hA : A.IsSeparated)
    {ξ : Form E X} (hξ : IsForm JJ ξ) (x : nodalPts X) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    ContinuousAt (polarRead u (A.neck x) (A.neckQ x) ξ) p := by
  have hoff := neckPt_off hA (x := x) hp
  exact FormCont.param hu (A.neck_hol x) (A.neckQ_mem x) contDiff_polarCoord contDiff_dPolar
    (A.mem_neck_target hp) (A.neck_image x _ (A.neckPt_mem hp))
    (eventually_anti hξ.anti hoff) (hξ.cont _ hoff)

/-- **A form with representatives in level `n` is of class `(2 + n, δ_n)`.** -/
theorem formClass_of_rep (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hA : A.IsSeparated)
    {ξ : Form E X} (hξ : IsForm JJ ξ) {v : (A.formBlocks δ h0 hmono) n} (h : IsFormRep ξ v) :
    FormClass u (2 + n) (δ n) ξ := by
  have hδ := Neck.δ_nonneg δ h0 hmono n
  refine ⟨fun y hyn => ?_, fun x hx => ?_⟩
  · rcases A.cover_cases y with ⟨i, hy, hp⟩ | ⟨x, rfl⟩ | ⟨x, p, hp, rfl⟩
    · set p := discStrip (A.disc i y)
      have hpD : p ∈ discD := by simp only [discD, mem_ofPred_eq]; linarith
      have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 4 := by linarith
      have e : (A.disc i).symm (stripDisc p) = y := A.eq_discPt hy
      have ht := A.mem_disc_target' (i := i) hp'
      have h1 := disc_local_of_H (k := 2 + n) (δ := δ n) (Nat.le_add_right 2 n)
        (continuousOn_disc_read hu hξ i) (fun k => ⟨hδ, fDisc v i k, h.1 i k⟩) hpD
      rw [← e]
      exact (formReg_iff_strip hu (A.disc_hol i) (A.discQ_mem i) ht
        (A.disc_image i _ ((A.disc i).map_target ht))
        (eventually_anti hξ.anti (discPt_off hp'))).2 h1
    · exact absurd x.2 hyn
    · have hp0 : 0 ≤ p.1 := by linarith
      have h1 := neck_local_of_H (k := 2 + n) (δ := δ n)
        (fun p hp => continuousAt_neck_read hu hA hξ x hp) (fun s t _ => polarRead_per _ _ _ s t)
        (fun k => ⟨hδ, fNeck v x k, h.2 x k⟩) (p := p) (by linarith)
      exact (formReg_iff_polar hu (A.neck_hol x) (A.neckQ_mem x) (A.mem_neck_target hp0)
        (A.neck_image x _ (A.neckPt_mem hp0)) (eventually_anti hξ.anti hyn)).2 h1
  · exact ⟨A.neck ⟨x, hx⟩, A.neck_hol _, A.neck_mem ⟨x, hx⟩, A.neck_zero ⟨x, hx⟩,
      A.neckQ ⟨x, hx⟩, A.neckQ_mem _, A.neck_image _ _ (A.neck_mem ⟨x, hx⟩),
      neck_end_of_H (k := 2 + n) (δ := δ n)
        (fun p hp => continuousAt_neck_read hu hA hξ ⟨x, hx⟩ hp)
        (fun s t _ => polarRead_per _ _ _ s t) hδ fun k => ⟨hδ, fNeck v ⟨x, hx⟩ k, h.2 _ k⟩⟩

end HolAtlas

/-! ## 4. A form from its value on one vector -/

section Recon

open HolAtlas P1soHolChart

variable {κ : OpenPartialHomeomorph X.S ℂ}

/-- The anti-linear map `T_yS → T_{u(y)}Q` with the value `a` on the vector of coordinate `c`. -/
def recon (κ : OpenPartialHomeomorph X.S ℂ) (y : X.S) (c : ℂ) (K : E →L[ℝ] E) (a : E) :
    E2 →L[ℝ] E :=
  (Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ c⁻¹).comp (X.areaMD κ y))).smulRight a -
    (Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ c⁻¹).comp (X.areaMD κ y))).smulRight (K a)

lemma recon_apply (y : X.S) (c : ℂ) (K : E →L[ℝ] E) (a : E) (v : E2) :
    recon κ y c K a v = cmat (c⁻¹ * X.areaMD κ y v) K a := rfl

lemma recon_anti (hκ : P1soHolChart X κ) {y : X.S} (hy : y ∈ κ.source) (c : ℂ) (a : E) (v : E2) :
    recon κ y c (JJ.J y) a (X.j.J y v) = -(JJ.J y (recon κ y c (JJ.J y) a v)) := by
  rw [recon_apply, recon_apply, hκ.holo y hy, ← mul_assoc, mul_comm c⁻¹, mul_assoc,
    ← cmat_mul (JJ.sq y)]
  simp only [cmat_apply, Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_sub]

lemma recon_self (hκ : P1soHolChart X κ) {y : X.S} (hy : y ∈ κ.source) {c : ℂ} (hc : c ≠ 0)
    (K : E →L[ℝ] E) (a : E) : recon κ y c K a (Dsymm κ (κ y) c) = a := by
  have h1 := hκ.D_Dsymm (κ.map_source hy) c
  rw [κ.left_inv hy] at h1
  rw [recon_apply, h1, inv_mul_cancel₀ hc, cmat_one]; rfl

lemma recon_eq (hκ : P1soHolChart X κ) {y : X.S} (hy : y ∈ κ.source) {c : ℂ} (hc : c ≠ 0)
    {ξ : Form E X} (h : JJ.IsAnti ξ y) :
    recon κ y c (JJ.J y) (ξ y (Dsymm κ (κ y) c)) = ξ y := by
  ext v
  have h0 := κ.left_inv hy
  have h1 := ComplexAlong.IsAnti.apply (JJ := JJ) (ξ := ξ) hκ (κ.map_source hy) (by rwa [h0])
    (c⁻¹ * X.areaMD κ y v) c
  have h2 := hκ.Dsymm_D (κ.map_source hy) v
  rw [h0] at h1 h2
  rw [recon_apply, ← h1, mul_right_comm, inv_mul_cancel₀ hc, one_mul, h2]

/-- `recon` as a linear map of the value. -/
def reconL (κ : OpenPartialHomeomorph X.S ℂ) (y : X.S) (c : ℂ) (K : E →L[ℝ] E) :
    E →L[ℝ] (E2 →L[ℝ] E) :=
  LinearMap.toContinuousLinearMap
    { toFun := recon κ y c K
      map_add' := fun a b => by
        ext1 v; simp only [recon_apply, map_add, add_apply]
      map_smul' := fun r a => by
        ext1 v; simp only [recon_apply, map_smul, smul_apply, RingHom.id_apply] }

lemma reconL_apply (y : X.S) (c : ℂ) (K : E →L[ℝ] E) (a : E) : reconL κ y c K a = recon κ y c K a :=
  rfl

/-- The value of a form at `κ⁻¹(e(p))` from its reading. -/
theorem form_eq_recon (hκ : P1soHolChart X κ) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {e e' : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hp : e p ∈ κ.target) (hy : u (κ.symm (e p)) ∈ ψ.source) (he : e' p ≠ 0) {ξ : Form E X}
    (h : JJ.IsAnti ξ (κ.symm (e p))) :
    ξ (κ.symm (e p)) = reconL κ (κ.symm (e p)) (e' p) (JJ.J (κ.symm (e p)))
      (rdInv ψ (u (κ.symm (e p))) (paramRead u κ ψ e e' ξ p)) := by
  have h1 := recon_eq (JJ := JJ) hκ (κ.map_target hp) he h
  rw [κ.right_inv hp] at h1
  rw [reconL_apply, paramRead, rdInv_rd hψ hy, h1]

end Recon

/-! ## 5. The space of the forms -/

namespace HolAtlas

variable {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {n : ℕ}

/-- The value of the disc representatives at every point of the strip. -/
lemma repH_disc (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {ξ : Form E X} (hξ : IsForm JJ ξ)
    {v : (A.formBlocks δ h0 hmono) 0} (h : IsFormRep ξ v) (i : A.ι) (k : Fin (finrank ℝ E))
    {p : ℝ × ℝ} (hp : p ∈ openStrip) : gwIsoQ_repH (fDisc v i k) p = A.discForm i k ξ p := by
  have hae := (gwIsoQ_repH_ae (fDisc v i k)).symm.trans (h.1 i k)
  have hR := (gwIsoQ_repH_continuous (fDisc v i k))
  by_cases hp4 : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 4
  · set O : Set (ℝ × ℝ) := {p | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 4}
    have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
    refine gwIsoIL_eqOn_of_ae hO (fun q hq => ?_) hR.continuousOn (fun q hq => ?_) hae hp4
    · simp only [O, mem_ofPred_eq] at hq
      refine ⟨mem_univ _, ?_, ?_⟩ <;> nlinarith [sq_nonneg q.1, sq_nonneg (q.2 - 1 / 2)]
    · have hq' : q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 ≤ 1 / 4 := le_of_lt hq
      have hoff := discPt_off (i := i) hq'
      have ht := A.mem_disc_target' (i := i) hq'
      have h1 := FormCont.param hu (A.disc_hol i) (A.discQ_mem i) contDiff_stripDisc
        (e' := dStrip) contDiff_const ht (A.disc_image i _ ((A.disc i).map_target ht))
        (eventually_anti hξ.anti hoff) (hξ.cont _ hoff)
      exact (GWMemoir.contDiff_discCut.continuous.continuousAt.mul
        ((p1wiCo E k).continuous.continuousAt.comp h1)).continuousWithinAt
  · set O : Set (ℝ × ℝ) := closedDiscᶜ ∩ openStrip
    have hO : IsOpen O := isCompact_closedDisc.isClosed.isOpen_compl.inter isOpen_openStrip
    have hz : ∀ q ∈ O, A.discForm i k ξ q = 0 := fun q hq => by
      rw [discForm, discCut_eq_zero hq.1, zero_mul]
    have hpO : p ∈ O := ⟨fun h => hp4 (by simp only [closedDisc, mem_ofPred_eq] at h; linarith), hp⟩
    refine gwIsoIL_eqOn_of_ae hO (fun q hq => ⟨mem_univ _, hq.2.2.1, hq.2.2.2.le⟩)
      hR.continuousOn ?_ hae hpO
    exact (continuousOn_const (c := (0 : ℝ))).congr hz

/-- The value of the neck representatives at every point. -/
lemma repH_neck (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hA : A.IsSeparated) {ξ : Form E X}
    (hξ : IsForm JJ ξ) {v : (A.formBlocks δ h0 hmono) 0} (h : IsFormRep ξ v) (x : nodalPts X)
    (k : Fin (finrank ℝ E)) (p : ℝ × ℝ) : gwIsoQ_repH (fNeck v x k) p = A.neckForm x k ξ p := by
  refine congrFun (gwIsoQ_repH_eq (neck_cont (fun p hp => continuousAt_neck_read hu hA hξ x hp.le)
    (fun p hp => continuousAt_neck_read hu hA hξ x hp.ge) (p1wiCo E k)) (fun s t => ?_)
    (h.2 x k)) p
  simp only [polarRead_per]

lemma norm_fDisc_le (v : (A.formBlocks δ h0 hmono) 0) (i : A.ι) (k : Fin (finrank ℝ E)) :
    ‖fDisc v i k‖ ≤ ‖v‖ := (norm_le_pi_norm v.1 (i, k)).trans (norm_fst_le v)

lemma norm_fNeck_le (v : (A.formBlocks δ h0 hmono) 0) (x : nodalPts X) (k : Fin (finrank ℝ E)) :
    ‖fNeck v x k‖ ≤ ‖v‖ := (norm_le_pi_norm v.2 (x, k)).trans (norm_snd_le v)

lemma norm_le_of_coord {w : E} {c : ℝ} (h : ∀ k, |p1wiCo E k w| ≤ c) :
    ‖w‖ ≤ (∑ k, ‖finBasis ℝ E k‖) * c := by
  conv_lhs => rw [← p1wiCo_sum w]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (h k) (norm_nonneg _)

/-- **The values of a form are bounded by its representatives.** -/
theorem exists_form_bound (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hA : A.IsSeparated) (y : X.S) :
    ∃ C : ℝ, ∀ {ξ : Form E X} {v : (A.formBlocks δ h0 hmono) 0}, IsForm JJ ξ → IsFormRep ξ v →
      ‖ξ y‖ ≤ C * ‖v‖ := by
  by_cases hyn : y ∈ nodalPts X
  · exact ⟨0, fun hξ _ => by rw [hξ.node y hyn]; simp⟩
  set S := ∑ k, ‖finBasis ℝ E k‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have key : ∀ (T : E →L[ℝ] (E2 →L[ℝ] E)) (w : E) (r : ℝ), ‖w‖ ≤ S * r →
      ‖T w‖ ≤ ‖T‖ * S * r := fun T w r h =>
    (T.le_opNorm w).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (mul_assoc _ _ _).ge)
  rcases A.cover_cases y with ⟨i, hy, hp⟩ | ⟨x, rfl⟩ | ⟨x, p, hp, rfl⟩
  · set p := discStrip (A.disc i y)
    have hpD : p ∈ discD := by simp only [discD, mem_ofPred_eq]; linarith
    have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 4 := by linarith
    have e : (A.disc i).symm (stripDisc p) = y := A.eq_discPt hy
    have ht := A.mem_disc_target' (i := i) hp'
    set T := (reconL (A.disc i) y (dStrip p) (JJ.J y)).comp (rdInv (A.discQ i) (u y))
    refine ⟨‖T‖ * S * 3, fun {ξ v} hξ h => ?_⟩
    have h1 := form_eq_recon (JJ := JJ) (A.disc_hol i) (A.discQ_mem i) (e' := dStrip) ht
      (A.disc_image i _ ((A.disc i).map_target ht)) (by norm_num [dStrip])
      (hξ.anti _ (discPt_off hp'))
    rw [e] at h1
    have h3 : ξ y = T (paramRead u (A.disc i) (A.discQ i) stripDisc dStrip ξ p) := h1
    rw [h3, mul_assoc]
    refine key T (paramRead u (A.disc i) (A.discQ i) stripDisc dStrip ξ p) (3 * ‖v‖)
      (norm_le_of_coord fun k => ?_)
    have h2 := repH_disc hu hξ h i k (discD_sub hpD)
    rw [discForm, GWMemoir.discCut_eq_one hp, one_mul] at h2
    rw [← h2]
    exact (gwIsoQ_repH_bound _ _).trans (by have := norm_fDisc_le v i k; linarith)
  · exact absurd x.2 hyn
  · have hp0 : 0 ≤ p.1 := by linarith
    set y := A.neckPt x p with hy
    set T := (reconL (A.neck x) y (dPolar p) (JJ.J y)).comp (rdInv (A.neckQ x) (u y))
    refine ⟨‖T‖ * S * 3, fun {ξ v} hξ h => ?_⟩
    have h1 := form_eq_recon (JJ := JJ) (A.neck_hol x) (A.neckQ_mem x) (e' := dPolar)
      (A.mem_neck_target hp0) (A.neck_image x _ (A.neckPt_mem hp0)) (dPolar_ne p)
      (hξ.anti _ hyn)
    have h3 : ξ y = T (polarRead u (A.neck x) (A.neckQ x) ξ p) := h1
    rw [h3, mul_assoc]
    refine key T (polarRead u (A.neck x) (A.neckQ x) ξ p) (3 * ‖v‖)
      (norm_le_of_coord fun k => ?_)
    have h2 := repH_neck hu hA hξ h x k p
    rw [neckForm, Real.smoothTransition.one_of_one_le hp, one_mul] at h2
    rw [← h2]
    exact (gwIsoQ_repH_bound _ _).trans (by have := norm_fNeck_le v x k; linarith)

/-- A form without representatives is `0`. -/
theorem IsFormRep.form_unique (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hA : A.IsSeparated)
    {ξ ξ' : Form E X} (hξ : IsForm JJ ξ) (hξ' : IsForm JJ ξ') {v : (A.formBlocks δ h0 hmono) 0}
    (h : IsFormRep ξ v) (h' : IsFormRep ξ' v) : ξ = ξ' := funext fun y => by
  obtain ⟨C, hC⟩ := exists_form_bound (JJ := JJ) (δ := δ) (h0 := h0) (hmono := hmono) hu hA y
  have := hC (hξ.sub hu hξ') (h.sub h')
  rw [sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

lemma tendsto_paramRead {ξ : ℕ → Form E X} {ξ' : Form E X}
    (h : ∀ y, Tendsto (fun j => ξ j y) atTop (𝓝 (ξ' y))) (κ : OpenPartialHomeomorph X.S ℂ)
    (ψ : OpenPartialHomeomorph Q E) (e e' : ℝ × ℝ → ℂ) (p : ℝ × ℝ) (k : Fin (finrank ℝ E)) :
    Tendsto (fun j => p1wiCo E k (paramRead u κ ψ e e' (ξ j) p)) atTop
      (𝓝 (p1wiCo E k (paramRead u κ ψ e e' ξ' p))) := by
  have h1 : Continuous fun L : E2 →L[ℝ] E => p1wiCo E k
      (rd ψ (u (κ.symm (e p))) (L (P1soHolChart.Dsymm κ (e p) (e' p)))) :=
    (p1wiCo E k).continuous.comp ((rd ψ (u (κ.symm (e p)))).continuous.comp
      (continuous_id.clm_apply continuous_const))
  exact (h1.tendsto _).comp (h _)

lemma continuousAt_of_mul {G : ℝ × ℝ → E} {c : ℝ × ℝ → ℝ} {R : Fin (finrank ℝ E) → ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hc : ContinuousAt c p) (hcp : c p ≠ 0) (hR : ∀ k, Continuous (R k))
    (h : ∀ᶠ q in 𝓝 p, ∀ k, R k q = c q * p1wiCo E k (G q)) : ContinuousAt G p := by
  have h1 : ContinuousAt (fun q => ∑ k, ((c q)⁻¹ * R k q) • finBasis ℝ E k) p :=
    tendsto_finsetSum _ fun k _ => ((hc.inv₀ hcp).mul (hR k).continuousAt).smul continuousAt_const
  refine h1.congr ?_
  filter_upwards [h, hc.eventually_ne hcp] with q hq hq0
  conv_rhs => rw [← p1wiCo_sum (G q)]
  exact Finset.sum_congr rfl fun k _ => by rw [hq k, inv_mul_cancel_left₀ hq0]

/-- **The limit of representatives of forms** represents the pointwise limit of the forms. -/
theorem exists_limit_form (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hA : A.IsSeparated)
    {v : ℕ → (A.formBlocks δ h0 hmono) 0} {w : (A.formBlocks δ h0 hmono) 0}
    (hv : Tendsto v atTop (𝓝 w)) {ξ : ℕ → Form E X} (hξ : ∀ j, IsForm JJ (ξ j))
    (h : ∀ j, IsFormRep (ξ j) (v j)) :
    ∃ ξ' : Form E X, IsForm JJ ξ' ∧ IsFormRep ξ' w ∧
      ∀ y, Tendsto (fun j => ξ j y) atTop (𝓝 (ξ' y)) := by
  have hlim : ∀ y, ∃ L : E2 →L[ℝ] E, Tendsto (fun j => ξ j y) atTop (𝓝 L) := fun y => by
    obtain ⟨C, hC⟩ := exists_form_bound (JJ := JJ) (δ := δ) (h0 := h0) (hmono := hmono) hu hA y
    refine cauchySeq_tendsto_of_complete ?_
    have hcv := Metric.cauchySeq_iff.1 hv.cauchySeq
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hcv (ε / (|C| + 1)) (by positivity)
    refine ⟨N, fun a ha b hb => ?_⟩
    have h1 := hC ((hξ a).sub hu (hξ b)) ((h a).sub (h b))
    have h2 := hN a ha b hb
    rw [dist_eq_norm] at h2 ⊢
    rw [lt_div_iff₀ (by positivity)] at h2
    refine lt_of_le_of_lt h1 (lt_of_le_of_lt ?_ h2)
    have := le_abs_self C
    nlinarith [norm_nonneg (v a - v b)]
  choose ξ' hξ' using hlim
  have hd : ∀ i k p, p ∈ openStrip → gwIsoQ_repH (fDisc w i k) p = A.discForm i k ξ' p := by
    intro i k p hp
    have h1 : Tendsto (fun j => gwIsoQ_repH (fDisc (v j) i k) p) atTop
        (𝓝 (gwIsoQ_repH (fDisc w i k) p)) := by
      have h2 : Continuous fun v : (A.formBlocks δ h0 hmono) 0 => fDisc v i k :=
        (continuous_apply (i, k)).comp continuous_fst
      exact (((gwIsoQ_repCLM (Neck.δ_nonneg δ h0 hmono 0) p).continuous.comp h2).tendsto w).comp hv
    refine tendsto_nhds_unique h1 ?_
    simp only [fun j => repH_disc hu (hξ j) (h j) i k hp]
    exact (tendsto_paramRead hξ' _ _ _ _ p k).const_mul _
  have hn : ∀ x k p, gwIsoQ_repH (fNeck w x k) p = A.neckForm x k ξ' p := by
    intro x k p
    have h1 : Tendsto (fun j => gwIsoQ_repH (fNeck (v j) x k) p) atTop
        (𝓝 (gwIsoQ_repH (fNeck w x k) p)) := by
      have h2 : Continuous fun v : (A.formBlocks δ h0 hmono) 0 => fNeck v x k :=
        (continuous_apply (x, k)).comp continuous_snd
      exact (((gwIsoQ_repCLM (Neck.δ_nonneg δ h0 hmono 0) p).continuous.comp h2).tendsto w).comp hv
    refine tendsto_nhds_unique h1 ?_
    simp only [fun j => repH_neck hu hA (hξ j) (h j) x k p]
    exact (tendsto_paramRead hξ' _ _ _ _ p k).const_mul _
  have hanti : ∀ y ∉ nodalPts X, JJ.IsAnti ξ' y := fun y hy v => by
    have h1 : Tendsto (fun j => ξ j y (X.j.J y v)) atTop (𝓝 (ξ' y (X.j.J y v))) :=
      ((continuous_id.clm_apply continuous_const).tendsto _).comp (hξ' y)
    have h2 : Tendsto (fun j => -(JJ.J y (ξ j y v))) atTop (𝓝 (-(JJ.J y (ξ' y v)))) :=
      (((JJ.J y).continuous.comp (continuous_id.clm_apply continuous_const)).neg.tendsto _).comp
        (hξ' y)
    exact tendsto_nhds_unique h1 (h2.congr fun j => ((hξ j).anti y hy v).symm)
  refine ⟨ξ', ⟨hanti, fun y hyn => ?_, fun y hy => ?_⟩, ⟨fun i k => ?_, fun x k => ?_⟩, hξ'⟩
  · rcases A.cover_cases y with ⟨i, hy, hp⟩ | ⟨x, rfl⟩ | ⟨x, p, hp, rfl⟩
    · set p := discStrip (A.disc i y)
      have hpD : p ∈ discD := by simp only [discD, mem_ofPred_eq]; linarith
      have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 4 := by linarith
      have e : (A.disc i).symm (stripDisc p) = y := A.eq_discPt hy
      have ht := A.mem_disc_target' (i := i) hp'
      have h1 : ContinuousAt (paramRead u (A.disc i) (A.discQ i) stripDisc dStrip ξ') p :=
        continuousAt_of_mul GWMemoir.contDiff_discCut.continuous.continuousAt
          (discCut_pos hpD).ne' (fun k => gwIsoQ_repH_continuous (fDisc w i k))
          (by filter_upwards [isOpen_openStrip.mem_nhds (discD_sub hpD)] with q hq k
              exact hd i k q hq)
      have h2 := continuousAt_of_strip ht (formCont_of_param hu (A.disc_hol i) (A.discQ_mem i)
        contDiff_stripDisc (e' := dStrip) contDiff_const (fun _ => by norm_num [dStrip]) ht
        (A.disc_image i _ ((A.disc i).map_target ht))
        (eventually_anti hanti (discPt_off hp')) h1)
      rw [e] at h2
      exact ⟨A.disc i, A.disc_hol i, hy, A.discQ i, A.discQ_mem i, A.disc_image i y hy, h2⟩
    · exact absurd x.2 hyn
    · have hp0 : 0 ≤ p.1 := by linarith
      have h1 : ContinuousAt (polarRead u (A.neck x) (A.neckQ x) ξ') p :=
        continuousAt_of_mul (c := fun q => Real.smoothTransition q.1)
          (Real.smoothTransition.continuous.comp continuous_fst).continuousAt
          (Real.smoothTransition.pos_of_pos (by linarith)).ne'
          (fun k => gwIsoQ_repH_continuous (fNeck w x k))
          (Eventually.of_forall fun q k => hn x k q)
      have h2 := continuousAt_of_polar (A.mem_neck_target hp0) (formCont_of_param hu
        (A.neck_hol x) (A.neckQ_mem x) contDiff_polarCoord contDiff_dPolar dPolar_ne
        (A.mem_neck_target hp0) (A.neck_image x _ (A.neckPt_mem hp0))
        (eventually_anti hanti hyn) h1)
      exact ⟨A.neck x, A.neck_hol x, A.neckPt_mem hp0, A.neckQ x, A.neckQ_mem x,
        A.neck_image x _ (A.neckPt_mem hp0), h2⟩
  · have h1 : ∀ j, ξ j y = 0 := fun j => (hξ j).node y hy
    exact tendsto_nhds_unique (hξ' y) (by simp only [h1]; exact tendsto_const_nhds)
  · refine (gwIsoQ_repH_ae (fDisc w i k)).trans ?_
    filter_upwards [ae_openStrip] with p hp
    exact hd i k p hp
  · exact (gwIsoQ_repH_ae (fNeck w x k)).trans (Eventually.of_forall fun p => hn x k p)

variable (A δ h0 hmono JJ) in
/-- **`H^{2,δ₀}(S, Λ^{0,1} ⊗ u^*TQ)`**: the tuples of representatives of the forms. -/
def formSpace (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) : Submodule ℝ ((A.formBlocks δ h0 hmono) 0) where
  carrier := {v | ∃ ξ : Form E X, IsForm JJ ξ ∧ IsFormRep ξ v}
  zero_mem' := ⟨0, isForm_zero, isFormRep_zero⟩
  add_mem' := by
    rintro v v' ⟨ξ, h, hr⟩ ⟨ξ', h', hr'⟩
    exact ⟨ξ + ξ', h.add hu h', hr.add hr'⟩
  smul_mem' := by
    rintro c v ⟨ξ, h, hr⟩
    exact ⟨c • ξ, h.smul c, hr.smul c⟩

lemma mem_formSpace {hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u} {v : (A.formBlocks δ h0 hmono) 0} :
    v ∈ A.formSpace JJ δ h0 hmono hu ↔ ∃ ξ : Form E X, IsForm JJ ξ ∧ IsFormRep ξ v := Iff.rfl

/-- **The space of the forms is complete.** -/
theorem isClosed_formSpace (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hA : A.IsSeparated) :
    IsClosed (A.formSpace JJ δ h0 hmono hu : Set ((A.formBlocks δ h0 hmono) 0)) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨v, hvS, hv⟩ := mem_closure_iff_seq_limit.1 hw
  have hvS' : ∀ n, ∃ ξ : Form E X, IsForm JJ ξ ∧ IsFormRep ξ (v n) := hvS
  choose ξ hξ hr using hvS'
  obtain ⟨ξ', h1, h2, -⟩ := exists_limit_form hu hA hv hξ hr
  exact ⟨ξ', h1, h2⟩

/-- **Level `n`** consists of the representatives of the forms of class `(2 + n, δ_n)`. -/
theorem mem_form_level_iff (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hA : A.IsSeparated)
    {ξ : Form E X} (hξ : IsForm JJ ξ) :
    (∃ v : (A.formBlocks δ h0 hmono) n, IsFormRep ξ v) ↔ FormClass u (2 + n) (δ n) ξ :=
  ⟨fun ⟨_, h⟩ => formClass_of_rep hu hA hξ h, fun h => exists_formRep hu hA hξ.anti h⟩

/-! ## 6. The form with given representatives, and bounded operators -/

section ToForm

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hA : A.IsSeparated)

/-- The form represented by an element of the space. -/
def toForm : A.formSpace JJ δ h0 hmono hu →ₗ[ℝ] Form E X where
  toFun v := v.2.choose
  map_add' v w := by
    obtain ⟨h1, h2⟩ := v.2.choose_spec
    obtain ⟨k1, k2⟩ := w.2.choose_spec
    obtain ⟨l1, l2⟩ := (v + w).2.choose_spec
    exact IsFormRep.form_unique hu hA l1 (h1.add hu k1) l2 (h2.add k2)
  map_smul' c v := by
    obtain ⟨h1, h2⟩ := v.2.choose_spec
    obtain ⟨l1, l2⟩ := (c • v).2.choose_spec
    exact IsFormRep.form_unique hu hA l1 (h1.smul c) l2 (h2.smul c)

variable (v : A.formSpace JJ δ h0 hmono hu)

lemma isForm_toForm : IsForm JJ (toForm hu hA v) := v.2.choose_spec.1

lemma isFormRep_toForm : IsFormRep (toForm hu hA v) v.1 := v.2.choose_spec.2

variable {v} in
lemma toForm_eq {ξ : Form E X} (hξ : IsForm JJ ξ) (h : IsFormRep ξ v.1) : toForm hu hA v = ξ :=
  IsFormRep.form_unique hu hA (isForm_toForm hu hA v) hξ (isFormRep_toForm hu hA v) h

/-- **The values of the form depend continuously on the representatives.** -/
theorem continuous_toForm (y : X.S) :
    Continuous fun v : A.formSpace JJ δ h0 hmono hu => toForm hu hA v y := by
  obtain ⟨C, hC⟩ := exists_form_bound (JJ := JJ) (δ := δ) (h0 := h0) (hmono := hmono) hu hA y
  exact AddMonoidHomClass.continuous_of_bound
    ((LinearMap.proj (R := ℝ) (φ := fun _ : X.S => E2 →L[ℝ] E) y).comp (toForm hu hA)) C
    fun v => hC (isForm_toForm hu hA v) (isFormRep_toForm hu hA v)

end ToForm

/-- **Bounded operators into the levels from qualitative regularity.** -/
theorem exists_clm_form (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hA : A.IsSeparated)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (s : V →ₗ[ℝ] Form E X) (hs : ∀ y, Continuous fun v => s v y)
    (hf : ∀ v, IsForm JJ (s v)) (hcl : ∀ v, FormClass u (2 + n) (δ n) (s v)) :
    ∃ T : V →L[ℝ] (A.formBlocks δ h0 hmono) n, ∀ v, IsFormRep (s v) (T v) := by
  choose t ht using fun v => exists_formRep (h0 := h0) (hmono := hmono) hu hA (hf v).anti (hcl v)
  let T : V →ₗ[ℝ] (A.formBlocks δ h0 hmono) n :=
    { toFun := t
      map_add' := fun v w => (ht (v + w)).unique (by rw [map_add]; exact (ht v).add (ht w))
      map_smul' := fun c v => (ht (c • v)).unique (by rw [map_smul]; exact (ht v).smul c) }
  have hT : Continuous T := by
    refine LinearMap.continuous_of_seq_closed_graph T fun v x w hv hw => ?_
    have h1 : Tendsto (fun j => (A.formBlocks δ h0 hmono).toBase n (T (v j))) atTop
        (𝓝 ((A.formBlocks δ h0 hmono).toBase n w)) :=
      (((A.formBlocks δ h0 hmono).toBase n).continuous.tendsto w).comp hw
    obtain ⟨ξ', h2, h3, h4⟩ := exists_limit_form hu hA h1 (fun j => hf (v j))
      fun j => isFormRep_toBase.2 (ht (v j))
    have h5 : ξ' = s x := funext fun y =>
      tendsto_nhds_unique (h4 y) (((hs y).tendsto x).comp hv)
    rw [h5] at h3
    exact (isFormRep_toBase.1 h3).unique (ht x)
  exact ⟨⟨T, hT⟩, ht⟩

end HolAtlas

end GWMemoir.General
