import GWMemoir.General.GluedLinearCutoffs

/-!
# The filled linear operator near all the nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3 (4.17) and §4.4: a family
of operators near the nodal points of an arbitrary nodal surface, parametrized by a set `B`.  For `b ∈ B`
some of the nodes are glued and the others are not; on the glued necks the operator is the filled operator
`NeckData.op`, near the nodal points of the other nodes it is `½ (∂_s + 𝒥 ∂_t) + N`.

* `NeckFamily X E B`: the coefficients; `NeckFamily.op b`, `NeckFamily.par b`, `NeckFamily.cst b`: the
  operator, the parametrix and its value at the nodal points, for functions given on the half cylinders at
  the nodal points.
* `UniCyl.of_cover`: families given by finitely many cases.
* **`NeckFamily.par_bound`**, **`NeckFamily.right_bound`**, **`NeckFamily.left_bound`**: the bounds uniformly
  in `b`, for all the nodes; `NeckFamily.cst_partner`.
* **`NeckFamily.op_mul`**: the product rule for cut-off functions `θ(s)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff F3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*}

/-! ## 1. Families given by cases -/

section Split

variable {k : ℕ} {δ : ℝ} {F : ι → ℝ × ℝ → E}

/-- **Families given by finitely many cases.** -/
theorem UniCyl.of_cover {κ : Type*} [Finite κ] {I : κ → Type*} (e : ∀ c, I c → ι)
    (he : ∀ i, ∃ c j, e c j = i) (h : ∀ c, UniCyl k δ fun j => F (e c j)) : UniCyl k δ F where
  cont i := by obtain ⟨c, j, rfl⟩ := he i; exact (h c).cont j
  per i := by obtain ⟨c, j, rfl⟩ := he i; exact (h c).per j
  cls ℓ := by
    have := Fintype.ofFinite κ
    choose C hC using fun c => (h c).cls ℓ
    refine ⟨∑ c, |C c|, fun i => ?_⟩
    obtain ⟨c, j, rfl⟩ := he i
    obtain ⟨hδ, a, ha, hn⟩ := hC c j
    exact ⟨hδ, a, ha, (hn.trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun c => |C c|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ c))⟩

lemma UniHalf.of_cover {κ : Type*} [Finite κ] {I : κ → Type*} (e : ∀ c, I c → ι)
    (he : ∀ i, ∃ c j, e c j = i) (h : ∀ c, UniHalf k δ fun j => F (e c j)) : UniHalf k δ F :=
  fun A hA => UniCyl.of_cover e he fun c => h c (fun j => A (e c j)) (hA.reindex (e c))

lemma exists_le_of_cover {κ : Type*} [Finite κ] {I : κ → Type*} (e : ∀ c, I c → ι)
    (he : ∀ i, ∃ c j, e c j = i) {v : ι → E} (h : ∀ c, ∃ C, ∀ j, ‖v (e c j)‖ ≤ C) :
    ∃ C, ∀ i, ‖v i‖ ≤ C := by
  have := Fintype.ofFinite κ
  choose C hC using h
  refine ⟨∑ c, |C c|, fun i => ?_⟩
  obtain ⟨c, j, rfl⟩ := he i
  exact ((hC c j).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun c => |C c|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ c))

end Split

/-- A function `A(s)`, `0` for `s ≤ 1` and `1` for `s ≥ 2`. -/
def halfCut (s : ℝ) : ℝ := Real.smoothTransition (s - 1)

lemma contDiff_halfCut : ContDiff ℝ ∞ halfCut :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma halfCut_zero {s : ℝ} (hs : s ≤ 1) : halfCut s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma halfCut_one {s : ℝ} (hs : 2 ≤ s) : halfCut s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma uniSmooth_halfCut : UniSmooth (fun (_ : ι) x => (Ici 1).indicator (fun _ => (1 : ℝ)) x.1)
    fun _ (x : ℝ × ℝ) => halfCut x.1 := by
  have := uniSmooth_cut (ι := ι) contDiff_halfCut (isClosed_Ici (a := (1 : ℝ)))
    (fun s hs => halfCut_zero (le_of_lt (not_le.1 hs))) (a₁ := 1) (a₂ := 2) (c₁ := 0) (c₂ := 1)
    (fun s hs => halfCut_zero hs) (fun s hs => halfCut_one hs) fun _ => 0
  simpa only [sub_zero] using this

/-- Cut-off functions which vanish for `s ≥ 5`, times bounded constants. -/
lemma uniHalf_near {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (h1 : ∀ s, 5 ≤ s → χ s = 0) {c : ι → E} {C : ℝ}
    (hc : ∀ i, ‖c i‖ ≤ C) {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    UniHalf k δ fun i (x : ℝ × ℝ) => χ x.1 • c i := by
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := exists_smooth_step_function
  have hz : ∀ s, s ∉ Icc (-5 : ℝ) 5 → φ (s + 2) * χ s = 0 := fun s hs => by
    rcases lt_or_ge s (-5) with h | h
    · rw [hφ0 _ (by linarith), zero_mul]
    · rw [h1 s (le_of_lt (not_le.1 fun h' => hs ⟨h, h'⟩)), mul_zero]
  have u1 : UniSmooth (fun (_ : ι) x => (Icc (-5 : ℝ) 5).indicator (fun _ => (1 : ℝ)) x.1)
      fun _ (x : ℝ × ℝ) => φ (x.1 + 2) * χ x.1 := by
    have := uniSmooth_cut (ι := ι) (b := fun s => φ (s + 2) * χ s) (S := Icc (-5 : ℝ) 5)
      ((hφ.comp (contDiff_id.add contDiff_const)).mul hχ) isClosed_Icc hz (a₁ := -2) (a₂ := 5)
      (c₁ := 0) (c₂ := 0) (fun s hs => by rw [hφ0 _ (by linarith), zero_mul])
      (fun s hs => by rw [h1 s hs, mul_zero]) fun _ => 0
    simpa only [sub_zero] using this
  have u2 : UniCyl k δ _ := UniSmooth.toCyl hδ
    (u1.smul_const (fun _ _ => indicator_one_nonneg _ _) hc)
  refine (u2.toHalf hδ).congr fun i x hx => ?_
  rw [hφ1 _ (by linarith), one_mul]

/-! ## 2. The coefficients -/

variable {m : ℕ}

/-- **The coefficients of the linearized operator near the nodal points**, for the parameters `b ∈ B`.
`gl b n`: the node `n` is glued. -/
structure NeckFamily (X : NodalSurface m) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (B : Type*) where
  /-- The node is glued. -/
  gl : B → X.nodes → Prop
  /-- The cut-off function (2.1). -/
  β : ℝ → ℝ
  isCutoff : IsCutoff β
  /-- The rate. -/
  ρ : ℝ
  ρ_pos : 0 < ρ
  /-- The complex structure at the node. -/
  J₀ : X.nodes → E →L[ℝ] E
  J₀_sq : ∀ n v, J₀ n (J₀ n v) = -v
  /-- The lengths of the necks. -/
  R : B → nodalPts X → ℝ
  /-- The twists. -/
  ϑ : B → nodalPts X → ℝ
  R_ge : ∀ b x, gl b (nodeOf x) → 14 ≤ R b x
  R_partner : ∀ b x, R b (partner x) = R b x
  ϑ_partner : ∀ b x, ϑ b (partner x) = ϑ b x
  /-- The complex structure. -/
  JJ : B → nodalPts X → ℝ × ℝ → E →L[ℝ] E
  /-- The limit of the complex structure. -/
  J₁ : B → nodalPts X → E →L[ℝ] E
  /-- The term of order zero. -/
  N : B → nodalPts X → ℝ × ℝ → E →L[ℝ] E
  JJ_sq : ∀ b x p v, JJ b x p (JJ b x p v) = -v
  J₁_le : ∃ C, ∀ b x, ‖J₁ b x‖ ≤ C
  close : ∀ b x p, ‖(JJ b x p - J₀ (nodeOf x)).comp (J₀ (nodeOf x))‖ ≤ 1
  smooth_JJ : UniSmooth (fun (q : {q : B × nodalPts X // gl q.1 (nodeOf q.2)}) =>
    neckWt ρ (fun q : B × nodalPts X => R q.1 q.2) q.1) fun q p => JJ q.1.1 q.1.2 p - J₁ q.1.1 q.1.2
  smooth_N : UniSmooth (fun (q : {q : B × nodalPts X // gl q.1 (nodeOf q.2)}) =>
    neckWt ρ (fun q : B × nodalPts X => R q.1 q.2) q.1) fun q p => N q.1.1 q.1.2 p
  smooth_JJ' : UniSmooth (fun (_ : {q : B × nodalPts X // ¬gl q.1 (nodeOf q.2)}) x => wt (-ρ) x)
    fun q p => JJ q.1.1 q.1.2 p - J₁ q.1.1 q.1.2
  smooth_N' : UniSmooth (fun (_ : {q : B × nodalPts X // ¬gl q.1 (nodeOf q.2)}) x => wt (-ρ) x)
    fun q p => N q.1.1 q.1.2 p
  JJ_refl : ∀ b x p, gl b (nodeOf x) → JJ b (partner x) ((R b x, ϑ b x) - p) = JJ b x p
  N_refl : ∀ b x p, gl b (nodeOf x) → N b (partner x) ((R b x, ϑ b x) - p) = -N b x p

namespace NeckFamily

variable {X : NodalSurface m} {B : Type*} (Z : NeckFamily X E B)

/-- The index set of the nodal points of the node `n`, for the indices where it is glued. -/
abbrev Glued (b : ι → B) (n : X.nodes) : Type _ :=
  {j : ι × nodalPts X // nodeOf j.2 = n ∧ Z.gl (b j.1) n}

/-- The index set for a node which is not glued. -/
abbrev Free (b : ι → B) (n : X.nodes) : Type _ :=
  {j : ι × nodalPts X // nodeOf j.2 = n ∧ ¬Z.gl (b j.1) n}

variable {Z} in
lemma Glued.gl {b : ι → B} {n : X.nodes} (j : Z.Glued b n) : Z.gl (b j.1.1) (nodeOf j.1.2) := by
  rw [j.2.1]; exact j.2.2

variable {Z} in
lemma Free.not_gl {b : ι → B} {n : X.nodes} (j : Z.Free b n) : ¬Z.gl (b j.1.1) (nodeOf j.1.2) := by
  rw [j.2.1]; exact j.2.2

/-- The coefficients at a glued node. -/
def glued (b : ι → B) (n : X.nodes) : NeckCoeff E (Z.Glued b n) where
  β := Z.β
  isCutoff := Z.isCutoff
  inv j := ⟨(j.1.1, partner j.1.2), (nodeOf_partner _).trans j.2.1, j.2.2⟩
  inv_inv j := Subtype.ext (Prod.ext rfl (partner_partner _))
  R j := Z.R (b j.1.1) j.1.2
  ϑ j := Z.ϑ (b j.1.1) j.1.2
  R_le j := (by norm_num : (8 : ℝ) ≤ 14).trans (Z.R_ge _ _ j.gl)
  R_inv j := Z.R_partner _ _
  ϑ_inv j := Z.ϑ_partner _ _
  ρ := Z.ρ
  ρ_pos := Z.ρ_pos
  co :=
    { J₀ := Z.J₀ n
      J₀_sq := Z.J₀_sq n
      w_nonneg := fun _ _ => neckWt_nonneg _ _
      w_le := fun j x => neckWt_le Z.ρ_pos.le j x
      JJ := fun j => Z.JJ (b j.1.1) j.1.2
      J₁ := fun j => Z.J₁ (b j.1.1) j.1.2
      N := fun j => Z.N (b j.1.1) j.1.2
      JJ_sq := fun _ => Z.JJ_sq _ _
      J₁_le := let ⟨C, hC⟩ := Z.J₁_le; ⟨C, fun _ => hC _ _⟩
      close := fun j p => by have := Z.close (b j.1.1) j.1.2 p; rwa [j.2.1] at this
      smooth_JJ := Z.smooth_JJ.reindex fun j : Z.Glued b n =>
        (⟨(b j.1.1, j.1.2), j.gl⟩ : {q : B × nodalPts X // Z.gl q.1 (nodeOf q.2)})
      smooth_N := Z.smooth_N.reindex fun j : Z.Glued b n =>
        (⟨(b j.1.1, j.1.2), j.gl⟩ : {q : B × nodalPts X // Z.gl q.1 (nodeOf q.2)}) }
  JJ_refl j x := Z.JJ_refl _ _ _ j.gl
  N_refl j x := Z.N_refl _ _ _ j.gl

/-- The coefficients at a node which is not glued. -/
def free (b : ι → B) (n : X.nodes) : LinCoeff E fun (_ : Z.Free b n) x => wt (-Z.ρ) x where
  J₀ := Z.J₀ n
  J₀_sq := Z.J₀_sq n
  w_nonneg := fun _ _ => (wt_pos _ _).le
  w_le := fun j x => (Real.exp_le_one_iff.2 (by nlinarith [Z.ρ_pos, abs_nonneg x.1])).trans one_le_two
  JJ := fun j => Z.JJ (b j.1.1) j.1.2
  J₁ := fun j => Z.J₁ (b j.1.1) j.1.2
  N := fun j => Z.N (b j.1.1) j.1.2
  JJ_sq := fun _ => Z.JJ_sq _ _
  J₁_le := let ⟨C, hC⟩ := Z.J₁_le; ⟨C, fun _ => hC _ _⟩
  close := fun j p => by have := Z.close (b j.1.1) j.1.2 p; rwa [j.2.1] at this
  smooth_JJ := Z.smooth_JJ'.reindex fun j : Z.Free b n =>
    (⟨(b j.1.1, j.1.2), j.not_gl⟩ : {q : B × nodalPts X // ¬Z.gl q.1 (nodeOf q.2)})
  smooth_N := Z.smooth_N'.reindex fun j : Z.Free b n =>
    (⟨(b j.1.1, j.1.2), j.not_gl⟩ : {q : B × nodalPts X // ¬Z.gl q.1 (nodeOf q.2)})

open Classical in
/-- **The filled operator** at the nodal points, for the parameter `b`. -/
def op (b : B) (g : nodalPts X → ℝ × ℝ → E) (x : nodalPts X) : ℝ × ℝ → E :=
  if hx : Z.gl b (nodeOf x) then
    (Z.glued (fun _ : Unit => b) (nodeOf x)).data.op (fun j => g j.1.2) ⟨((), x), rfl, hx⟩
  else (Z.free (fun _ : Unit => b) (nodeOf x)).op (fun j => g j.1.2) ⟨((), x), rfl, hx⟩

open Classical in
/-- **The parametrix** at the nodal points. -/
def par (b : B) (f : nodalPts X → ℝ × ℝ → E) (x : nodalPts X) : ℝ × ℝ → E :=
  if hx : Z.gl b (nodeOf x) then
    (Z.glued (fun _ : Unit => b) (nodeOf x)).data.par (fun j => f j.1.2) ⟨((), x), rfl, hx⟩
  else (Z.free (fun _ : Unit => b) (nodeOf x)).par (fun j => f j.1.2) ⟨((), x), rfl, hx⟩

open Classical in
/-- **The value of the parametrix at the nodal points.** -/
def cst (b : B) (f : nodalPts X → ℝ × ℝ → E) (x : nodalPts X) : E :=
  if hx : Z.gl b (nodeOf x) then
    (Z.glued (fun _ : Unit => b) (nodeOf x)).data.parC (fun j => f j.1.2) ⟨((), x), rfl, hx⟩
  else 0

variable {Z} {b : ι → B} {n : X.nodes} {f : ι → nodalPts X → ℝ × ℝ → E}

lemma op_glued (j : Z.Glued b n) : Z.op (b j.1.1) (f j.1.1) j.1.2 =
    (Z.glued b n).data.op (fun j => f j.1.1 j.1.2) j := by
  obtain ⟨⟨i, x⟩, rfl, hx⟩ := j
  exact dif_pos hx

lemma par_glued (j : Z.Glued b n) : Z.par (b j.1.1) (f j.1.1) j.1.2 =
    (Z.glued b n).data.par (fun j => f j.1.1 j.1.2) j := by
  obtain ⟨⟨i, x⟩, rfl, hx⟩ := j
  exact dif_pos hx

lemma cst_glued (j : Z.Glued b n) : Z.cst (b j.1.1) (f j.1.1) j.1.2 =
    (Z.glued b n).data.parC (fun j => f j.1.1 j.1.2) j := by
  obtain ⟨⟨i, x⟩, rfl, hx⟩ := j
  exact dif_pos hx

lemma op_free (j : Z.Free b n) : Z.op (b j.1.1) (f j.1.1) j.1.2 =
    (Z.free b n).op (fun j => f j.1.1 j.1.2) j := by
  obtain ⟨⟨i, x⟩, rfl, hx⟩ := j
  exact dif_neg hx

lemma par_free (j : Z.Free b n) : Z.par (b j.1.1) (f j.1.1) j.1.2 =
    (Z.free b n).par (fun j => f j.1.1 j.1.2) j := by
  obtain ⟨⟨i, x⟩, rfl, hx⟩ := j
  exact dif_neg hx

lemma cst_free (j : Z.Free b n) : Z.cst (b j.1.1) (f j.1.1) j.1.2 = 0 := by
  obtain ⟨⟨i, x⟩, rfl, hx⟩ := j
  exact dif_neg hx

/-! ## 3. Bounds -/

section Bounds

variable (Z b) in
/-- The points are covered by the glued and the free ones. -/
def coverPt : ∀ c : X.nodes ⊕ X.nodes,
    (Sum.elim (fun n => Z.Glued b n) (fun n => Z.Free b n) c) → ι × nodalPts X
  | Sum.inl _ => fun j => j.1
  | Sum.inr _ => fun j => j.1

lemma exists_coverPt (q : ι × nodalPts X) : ∃ c j, coverPt Z b c j = q := by
  by_cases h : Z.gl (b q.1) (nodeOf q.2)
  · exact ⟨Sum.inl (nodeOf q.2), ⟨q, rfl, h⟩, rfl⟩
  · exact ⟨Sum.inr (nodeOf q.2), ⟨q, rfl, h⟩, rfl⟩

variable {k : ℕ} {δ δ' : ℝ}

/-- **The parametrix is bounded uniformly in `b`.** -/
theorem par_bound (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k)
    (hf : UniCyl k δ fun (q : ι × nodalPts X) => f q.1 q.2) :
    (∃ C, ∀ q : ι × nodalPts X, ‖Z.cst (b q.1) (f q.1) q.2‖ ≤ C) ∧
      UniHalf (k + 1) δ fun (q : ι × nodalPts X) x =>
        Z.par (b q.1) (f q.1) q.2 x - Z.cst (b q.1) (f q.1) q.2 := by
  have hg : ∀ n, _ := fun n => (Z.glued b n).data.par_bound h0 h1 hk
    (hf.reindex fun j : Z.Glued b n => j.1)
  have hr : ∀ n, _ := fun n => (Z.free b n).par_bound h0 h1 hk
    (hf.reindex fun j : Z.Free b n => j.1)
  refine ⟨exists_le_of_cover (coverPt Z b) exists_coverPt ?_, UniHalf.of_cover (coverPt Z b)
    exists_coverPt ?_⟩
  · rintro (n | n)
    · obtain ⟨⟨C, hC0, hC⟩, -⟩ := hg n
      refine ⟨C, fun j => ?_⟩
      refine (congrArg norm (cst_glued (f := f) j)).trans_le ((hC j).trans
        (mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.2 ?_)))
      have := (Z.glued b n).R_le j
      change -δ * ((Z.glued b n).R j / 2) ≤ 0
      nlinarith
    · exact ⟨0, fun j => (congrArg norm (cst_free (f := f) j)).le.trans norm_zero.le⟩
  · rintro (n | n)
    · refine (hg n).2.congr fun j x _ => ?_
      exact (congrArg₂ (· - ·) (congrFun (par_glued (f := f) j) x) (cst_glued (f := f) j)).symm
    · refine (hr n).congr fun j x _ => ?_
      exact ((congrArg₂ (· - ·) (congrFun (par_free (f := f) j) x) (cst_free (f := f) j)).trans
        (sub_zero _)).symm

lemma cst_partner (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k)
    (hf : UniCyl k δ fun (q : ι × nodalPts X) => f q.1 q.2) (i : ι) (x : nodalPts X) :
    Z.cst (b i) (f i) (partner x) = Z.cst (b i) (f i) x := by
  by_cases h : Z.gl (b i) (nodeOf x)
  · let j : Z.Glued b (nodeOf x) := ⟨(i, x), rfl, h⟩
    exact (cst_glued (f := f) ((Z.glued b _).inv j)).trans (((Z.glued b (nodeOf x)).data.parC_inv h0 h1 hk
      (hf.reindex fun j : Z.Glued b (nodeOf x) => j.1) j).trans (cst_glued (f := f) j).symm)
  · rw [cst, cst, dif_neg h, dif_neg (by rwa [nodeOf_partner])]

/-- **The right remainder**, uniformly in `b`. -/
theorem right_bound (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k)
    (hf : UniCyl k δ fun (q : ι × nodalPts X) => f q.1 q.2) (h0' : 0 ≤ δ') (hd : δ' ≤ δ + Z.ρ) :
    UniHalf (k + 1) δ' fun (q : ι × nodalPts X) x =>
      Z.op (b q.1) (Z.par (b q.1) (f q.1)) q.2 x - f q.1 q.2 x := by
  refine UniHalf.of_cover (coverPt Z b) exists_coverPt ?_
  rintro (n | n)
  · refine ((Z.glued b n).data.right_bound h0 h1 hk (hf.reindex fun j : Z.Glued b n => j.1) h0'
      hd).congr fun j x _ => ?_
    refine congrArg (· - f j.1.1 j.1.2 x) ?_
    refine (congrFun ?_ x).trans (congrFun (op_glued (f := fun i => Z.par (b i) (f i)) j) x).symm
    exact congrArg (fun g => (Z.glued b n).data.op g j) (funext fun j => (par_glued (f := f) j).symm)
  · refine ((Z.free b n).right_bound h0 h1 hk (hf.reindex fun j : Z.Free b n => j.1) h0'
      hd).congr fun j x _ => ?_
    refine congrArg (· - f j.1.1 j.1.2 x) ?_
    refine (congrFun ?_ x).trans (congrFun (op_free (f := fun i => Z.par (b i) (f i)) j) x).symm
    exact congrArg (fun g => (Z.free b n).op g j) (funext fun j => (par_free (f := f) j).symm)

/-- **The left remainder**, uniformly in `b`. -/
theorem left_bound (hk : 2 ≤ k) (h0 : 0 < δ) (h1 : δ < 2 * π) (h0' : 0 < δ') (h1' : δ' < 2 * π)
    (hρ : δ' < Z.ρ) {h : ι → nodalPts X → ℝ × ℝ → E} {c₀ : ι → nodalPts X → E}
    (hz : ∀ i x p, p.1 ≤ 2 → h i x p = 0) (hi : ∀ i x, c₀ i (partner x) = c₀ i x)
    (hh : UniCyl (k + 1) δ fun (q : ι × nodalPts X) x => h q.1 q.2 x - capCut x.1 • c₀ q.1 q.2)
    {C : ℝ} (hC : ∀ i x, ‖c₀ i x‖ ≤ C)
    (hop : UniCyl k δ fun (q : ι × nodalPts X) => Z.op (b q.1) (h q.1) q.2) :
    (∃ C', ∀ q : ι × nodalPts X, ‖Z.cst (b q.1) (Z.op (b q.1) (h q.1)) q.2 - c₀ q.1 q.2‖ ≤ C') ∧
      UniHalf (k + 2) δ' fun (q : ι × nodalPts X) x =>
        Z.par (b q.1) (Z.op (b q.1) (h q.1)) q.2 x - h q.1 q.2 x -
          (Z.cst (b q.1) (Z.op (b q.1) (h q.1)) q.2 - c₀ q.1 q.2) := by
  have hg : ∀ n, _ := fun n => (Z.glued b n).data.left_bound (h := fun j => h j.1.1 j.1.2)
    (c₀ := fun j => c₀ j.1.1 j.1.2) hk h0 h1 h0' h1' hρ (fun j => hz _ _) (fun j => hi _ _)
    (hh.reindex fun j : Z.Glued b n => j.1) (fun j => hC _ _)
    ((hop.reindex fun j : Z.Glued b n => j.1).congr fun j x => congrFun (op_glued (f := h) j) x)
  have hr : ∀ n, _ := fun n => (Z.free b n).left_bound (h := fun j => h j.1.1 j.1.2)
    (c₀ := fun j => c₀ j.1.1 j.1.2) hk h0 h1 h0' h1' hρ
    (hh.reindex fun j : Z.Free b n => j.1) (fun j => hC _ _)
  have e1 : ∀ n (j : Z.Glued b n), Z.cst (b j.1.1) (Z.op (b j.1.1) (h j.1.1)) j.1.2 =
      (Z.glued b n).data.parC ((Z.glued b n).data.op fun j => h j.1.1 j.1.2) j := fun n j =>
    (cst_glued (f := fun i => Z.op (b i) (h i)) j).trans (congrArg
      (fun g => (Z.glued b n).data.parC g j) (funext fun j => op_glued (f := h) j))
  have e2 : ∀ n (j : Z.Glued b n), Z.par (b j.1.1) (Z.op (b j.1.1) (h j.1.1)) j.1.2 =
      (Z.glued b n).data.par ((Z.glued b n).data.op fun j => h j.1.1 j.1.2) j := fun n j =>
    (par_glued (f := fun i => Z.op (b i) (h i)) j).trans (congrArg
      (fun g => (Z.glued b n).data.par g j) (funext fun j => op_glued (f := h) j))
  have e3 : ∀ n (j : Z.Free b n), Z.par (b j.1.1) (Z.op (b j.1.1) (h j.1.1)) j.1.2 =
      (Z.free b n).par ((Z.free b n).op fun j => h j.1.1 j.1.2) j := fun n j =>
    (par_free (f := fun i => Z.op (b i) (h i)) j).trans (congrArg
      (fun g => (Z.free b n).par g j) (funext fun j => op_free (f := h) j))
  refine ⟨exists_le_of_cover (coverPt Z b) exists_coverPt ?_, UniHalf.of_cover (coverPt Z b)
    exists_coverPt ?_⟩
  · rintro (n | n)
    · obtain ⟨⟨C', hC'⟩, -⟩ := hg n
      exact ⟨C', fun j => (congrArg (fun v => ‖v - c₀ j.1.1 j.1.2‖) (e1 n j)).trans_le (hC' j)⟩
    · refine ⟨C, fun j => ?_⟩
      refine (congrArg (fun v => ‖v - c₀ j.1.1 j.1.2‖) (cst_free (f := fun i => Z.op (b i) (h i)) j)).trans_le ?_
      rw [zero_sub, norm_neg]; exact hC _ _
  · rintro (n | n)
    · refine (hg n).2.congr fun j x _ => ?_
      exact (congrArg₂ (fun v w => v - h j.1.1 j.1.2 x - (w - c₀ j.1.1 j.1.2)) (congrFun (e2 n j) x)
        (e1 n j)).symm
    · refine ((hr n).add (uniHalf_near (χ := fun s => 1 - capCut s)
        (contDiff_const.sub contDiff_capCut) (fun s hs => by
          rw [capCut_one (by linarith), sub_self])
        (fun j : Z.Free b n => hC j.1.1 j.1.2) h0'.le)).congr fun j x _ => ?_
      refine Eq.trans ?_ (congrArg₂ (fun v w => v - h j.1.1 j.1.2 x - (w - c₀ j.1.1 j.1.2))
        (congrFun (e3 n j) x) (cst_free (f := fun i => Z.op (b i) (h i)) j)).symm
      module

end Bounds

end NeckFamily

/-! ## 4. Cut-off functions -/

section Mul

variable {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h1 : ∀ s, 5 ≤ s → θ s = 1)

include hθ in
lemma hasFDerivAt_theta (x : ℝ × ℝ) : HasFDerivAt (fun y : ℝ × ℝ => θ y.1)
    ((deriv θ x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
  ((hθ.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x hasFDerivAt_fst

include hθ in
/-- **The product rule for `L`.** -/
theorem LinCoeff.op_mul {w : ι → ℝ × ℝ → ℝ} (C : LinCoeff E w) {q q' : ι → ℝ × ℝ → E} {i : ι}
    {x : ℝ × ℝ} (hq : DifferentiableAt ℝ (q i) x) (h : q' i =ᶠ[𝓝 x] fun y => θ y.1 • q i y) :
    C.op q' i x = θ x.1 • C.op q i x + ((1 / 2 : ℝ) * deriv θ x.1) • q i x := by
  have hd : HasFDerivAt (fun y : ℝ × ℝ => θ y.1 • q i y) _ x :=
    (hasFDerivAt_theta hθ x).smul hq.hasFDerivAt
  rw [LinCoeff.op, h.fderiv_eq, h.self_of_nhds, hd.fderiv, LinCoeff.op]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    smul_eq_mul, mul_one, mul_zero, zero_smul, add_zero, map_smul]
  module

include hθ h1 in
/-- **The product rule for the filled operator on a neck**: `θ` is constant on the part of the neck where the
two ends are glued. -/
theorem NeckCoeff.op_mul (C : NeckCoeff E ι) (hR : ∀ i, 14 ≤ C.R i) {h h' : ι → ℝ × ℝ → E}
    (hd : ∀ i x, 0 < x.1 → DifferentiableAt ℝ (h i) x)
    (e : ∀ i x, 0 < x.1 → h' i x = θ x.1 • h i x) {i : ι} {x : ℝ × ℝ} (hx : 0 < x.1) :
    C.data.op h' i x = θ x.1 • C.data.op h i x + ((1 / 2 : ℝ) * deriv θ x.1) • h i x := by
  have hRi := hR i
  have hR' : C.data.R i = C.R i := rfl
  have hb1 : ∀ y : ℝ × ℝ, y.1 ≤ C.R i / 2 - 1 → C.data.b i y = 1 := fun y hy => NeckData.b_one hy
  have hb0 : ∀ y : ℝ × ℝ, C.R i / 2 + 1 ≤ y.1 → C.data.b i y = 0 := fun y hy => NeckData.b_zero hy
  have hfar : ∀ i (y : ℝ × ℝ), 5 ≤ y.1 → h' i y = h i y := fun i y hy => by
    rw [e i y (by linarith), h1 _ hy, one_smul]
  have hrf : ∀ y : ℝ × ℝ, y.1 ≤ C.R i / 2 + 1 → C.data.rf h' i y = C.data.rf h i y := fun y hy =>
    hfar _ _ (by change 5 ≤ C.R i - y.1; linarith)
  rcases lt_or_ge x.1 (C.R i / 2 - 1) with hx1 | hx1
  · -- the part near the end
    have hn : ∀ᶠ y : ℝ × ℝ in 𝓝 x, 0 < y.1 ∧ y.1 ≤ C.R i / 2 - 1 := by
      filter_upwards [(continuous_fst.tendsto x).eventually (lt_mem_nhds hx),
        (continuous_fst.tendsto x).eventually (gt_mem_nhds hx1)] with y h1 h2 using ⟨h1, h2.le⟩
    have eg : ∀ g : ι → ℝ × ℝ → E, C.data.glu g i =ᶠ[𝓝 x] g i := fun g => by
      filter_upwards [hn] with y hy
      rw [NeckData.glu, hb1 y hy.2]; simp
    have e1 : ∀ g : ι → ℝ × ℝ → E, DifferentiableAt ℝ (C.data.glu g i) x →
        C.data.op g i x = C.co.op (C.data.glu g) i x := fun g hg => by
      rw [NeckData.op, hb1 x hx1.le, Neck.F3_one, C.lin_eq hg]
      simp [Neck.F4]
    have d1 : DifferentiableAt ℝ (C.data.glu h i) x := (hd i x hx).congr_of_eventuallyEq (eg h)
    have e2 : C.data.glu h' i =ᶠ[𝓝 x] fun y => θ y.1 • C.data.glu h i y := by
      filter_upwards [eg h, eg h', hn] with y h2 h3 h4
      rw [h2, h3, e i y h4.1]
    have d2 : DifferentiableAt ℝ (C.data.glu h' i) x :=
      ((hasFDerivAt_theta hθ x).differentiableAt.smul d1).congr_of_eventuallyEq e2
    rw [e1 h d1, e1 h' d2, C.co.op_mul hθ d1 e2, (eg h).self_of_nhds]
  · -- the rest of the neck
    have h5 : 5 < x.1 := by linarith
    have ed : deriv θ x.1 = 0 := by
      have : θ =ᶠ[𝓝 x.1] fun _ => 1 := by
        filter_upwards [lt_mem_nhds h5] with s hs using h1 s (le_of_lt hs)
      rw [this.deriv_eq, deriv_const]
    rw [ed, mul_zero, zero_smul, add_zero, h1 _ h5.le, one_smul]
    have hn : ∀ᶠ y : ℝ × ℝ in 𝓝 x, 5 ≤ y.1 := by
      filter_upwards [(continuous_fst.tendsto x).eventually (lt_mem_nhds h5)] with y hy using le_of_lt hy
    have eg : ∀ y : ℝ × ℝ, 5 ≤ y.1 → y.1 ≤ C.R i / 2 + 1 → C.data.glu h' i y = C.data.glu h i y :=
      fun y h2 h3 => by rw [NeckData.glu, NeckData.glu, hfar i y h2, hrf y h3]
    have em : C.data.mean (C.data.glu h') i = C.data.mean (C.data.glu h) i := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      exact eg _ (by change 5 ≤ C.R i / 2; linarith) (by change C.R i / 2 ≤ _; linarith)
    have ea : C.data.ant (C.data.mean (C.data.glu h')) h' i =ᶠ[𝓝 x]
        C.data.ant (C.data.mean (C.data.glu h)) h i := by
      filter_upwards [hn] with y hy
      rw [NeckData.ant, NeckData.ant, em, hfar i y hy]
      rcases le_total y.1 (C.R i / 2 + 1) with h2 | h2
      · rw [hrf y h2]
      · rw [hb0 y h2, zero_smul, zero_smul]
    have e4 : dbarC C.data.J (C.data.ant (C.data.mean (C.data.glu h')) h' i) x =
        dbarC C.data.J (C.data.ant (C.data.mean (C.data.glu h)) h i) x := by
      rw [dbarC, dbarC, ea.fderiv_eq]
    rw [NeckData.op, NeckData.op, e4]
    rcases lt_or_ge x.1 (C.R i / 2 + 1) with h2 | h2
    · have e5 : C.data.glu h' i =ᶠ[𝓝 x] C.data.glu h i := by
        filter_upwards [hn, (continuous_fst.tendsto x).eventually (gt_mem_nhds h2)] with y h3 h4
          using eg y h3 (le_of_lt h4)
      have e6 : (fun y => C.data.Ψ i y (C.data.glu h' i y)) =ᶠ[𝓝 x]
          fun y => C.data.Ψ i y (C.data.glu h i y) := by
        filter_upwards [e5] with y hy; rw [hy]
      rw [NeckData.lin, NeckData.lin, e5.self_of_nhds, dbarC, dbarC, e6.fderiv_eq]
      rfl
    · rw [hb0 x h2, Neck.F3_zero, zero_smul, zero_smul]

variable {X : NodalSurface m} {B : Type*} (Z : NeckFamily X E B)

include hθ h1 in
/-- **The product rule for the filled operator at the nodal points.** -/
theorem NeckFamily.op_mul (b : B) {h h' : nodalPts X → ℝ × ℝ → E}
    (hd : ∀ x p, 0 < p.1 → DifferentiableAt ℝ (h x) p)
    (e : ∀ x p, 0 < p.1 → h' x p = θ p.1 • h x p) (x : nodalPts X) {p : ℝ × ℝ} (hp : 0 < p.1) :
    Z.op b h' x p = θ p.1 • Z.op b h x p + ((1 / 2 : ℝ) * deriv θ p.1) • h x p := by
  rw [NeckFamily.op, NeckFamily.op]
  split_ifs with hx
  · exact (Z.glued (fun _ : Unit => b) (nodeOf x)).op_mul hθ h1 (fun j => Z.R_ge _ _ j.gl)
      (h := fun j => h j.1.2) (h' := fun j => h' j.1.2) (fun j => hd _) (fun j => e _) hp
  · refine (Z.free (fun _ : Unit => b) (nodeOf x)).op_mul hθ (q := fun j => h j.1.2)
      (q' := fun j => h' j.1.2) (hd _ _ hp) ?_
    filter_upwards [(continuous_fst.tendsto p).eventually (lt_mem_nhds hp)] with y hy using e _ y hy

/-- The filled operator depends only on the values for `s > 0`. -/
lemma NeckFamily.op_congr (b : B) {h h' : nodalPts X → ℝ × ℝ → E}
    (hd : ∀ x p, 0 < p.1 → DifferentiableAt ℝ (h x) p)
    (e : ∀ x p, 0 < p.1 → h' x p = h x p) (x : nodalPts X) {p : ℝ × ℝ} (hp : 0 < p.1) :
    Z.op b h' x p = Z.op b h x p := by
  have := Z.op_mul (θ := fun _ => 1) contDiff_const (fun _ _ => rfl) b hd (h' := h')
    (fun x p hp => by rw [e x p hp, one_smul]) x hp
  simpa using this

end Mul

end GWMemoir.General
