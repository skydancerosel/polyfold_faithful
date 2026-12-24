import SFT.Fredholm.LoopCoeff

/-!
# Operators and parametrices at nodes and at periodic orbits

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11 and §18.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179,
§4.3–§4.5 (the case of nodes).

A building is described by the closed surface `X` which one obtains from its levels by filling in the punctures; the pairs `X.nodes` are the nodes and the
pairs of punctures at which two levels meet.

* **`LoopFamily X E B`**: for the parameters `b ∈ B`, coefficients near the pairs of `X` (`NeckFamily`), and for every pair a class of loops with a projection
  onto the asymptotic constants, and the loops at the two points.  The phase of the loop may depend on `b`.
* `LoopFamily.core`: the filled operators, `LoopFamily.par`: the parametrix.
* `LoopFamily.red`: `h ↦ h - χ(s) (1 - pr) c₀`, `c₀` the limit of `h` at the end; `LoopFamily.op = core ∘ red`.  It is the filled operator on the functions whose
  asymptotic constants are in the image of `pr`: **`LoopFamily.op_eq_core`**.
* **`LoopFamily.toOps`**: this is an instance of `GWMemoir.General.NeckOps`; all bounds hold for the weights `0 < δ < min(ρ, gap)`, uniformly in the lengths
  of the necks, the twists and the phases.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT.Fredholm

universe v

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} {m : ℕ} {k : ℕ} {δ δ' : ℝ}

/-! ## 1. The data -/

/-- **Coefficients and loops at the pairs of a surface**, for the parameters `b ∈ B`. -/
structure LoopFamily (X : NodalSurface m) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (B : Type v)
    extends NeckFamily X E B where
  /-- The projection onto the asymptotic constants. -/
  pr : X.nodes → E →L[ℝ] E
  /-- The bound for the weights. -/
  gap : ℝ
  /-- The classes of loops. -/
  loops : X.nodes → Set (ℝ → E →L[ℝ] E)
  cls : ∀ n, LoopClass (J₀ n) (pr n) gap (loops n)
  /-- The loops at the points. -/
  S : B → nodalPts X → ℝ → E →L[ℝ] E
  S_mem : ∀ b x, S b x ∈ loops (nodeOf x)
  S_refl : ∀ b x t, gl b (nodeOf x) → S b (partner x) (ϑ b x - t) = -S b x t
  comm : ∀ b x t v, S b x t (J₁ b x (J₀ (nodeOf x) v)) = J₁ b x (J₀ (nodeOf x) (S b x t v))
  J₁_pr : ∀ b x v, pr (nodeOf x) (J₁ b x (J₀ (nodeOf x) (pr (nodeOf x) v))) = J₁ b x (J₀ (nodeOf x) (pr (nodeOf x) v))

namespace LoopFamily

variable {X : NodalSurface m} {B : Type v} (Z : LoopFamily X E B)

/-- The loops at a glued pair. -/
def gluedLoops (b : ι → B) (n : X.nodes) : NeckLoops (Z.glued b n) where
  pr := Z.pr n
  gap := Z.gap
  loops := Z.loops n
  cls := Z.cls n
  S j := Z.S (b j.1.1) j.1.2
  S_mem j := by have := Z.S_mem (b j.1.1) j.1.2; rwa [j.2.1] at this
  comm j t v := by have := Z.comm (b j.1.1) j.1.2 t v; rwa [j.2.1] at this
  J₁_pr j v := by have := Z.J₁_pr (b j.1.1) j.1.2 v; rwa [j.2.1] at this
  S_refl j t := Z.S_refl _ _ _ j.gl

/-- The loops at a pair which is not glued. -/
def freeLoops (b : ι → B) (n : X.nodes) : EndLoops (Z.free b n) where
  pr := Z.pr n
  gap := Z.gap
  loops := Z.loops n
  cls := Z.cls n
  S j := Z.S (b j.1.1) j.1.2
  S_mem j := by have := Z.S_mem (b j.1.1) j.1.2; rwa [j.2.1] at this
  comm j t v := by have := Z.comm (b j.1.1) j.1.2 t v; rwa [j.2.1] at this
  J₁_pr j v := by have := Z.J₁_pr (b j.1.1) j.1.2 v; rwa [j.2.1] at this

open Classical in
/-- **The filled operators**, for the parameter `b`. -/
def core (b : B) (g : nodalPts X → ℝ × ℝ → E) (x : nodalPts X) : ℝ × ℝ → E :=
  if hx : Z.gl b (nodeOf x) then
    (Z.gluedLoops (fun _ : Unit => b) (nodeOf x)).data.op (fun j => g j.1.2) ⟨((), x), rfl, hx⟩
  else (Z.freeLoops (fun _ : Unit => b) (nodeOf x)).op (fun j => g j.1.2) ⟨((), x), rfl, hx⟩

open Classical in
/-- **The parametrix.** -/
def par (b : B) (f : nodalPts X → ℝ × ℝ → E) (x : nodalPts X) : ℝ × ℝ → E :=
  if hx : Z.gl b (nodeOf x) then
    (Z.gluedLoops (fun _ : Unit => b) (nodeOf x)).data.par (fun j => f j.1.2) ⟨((), x), rfl, hx⟩
  else (Z.freeLoops (fun _ : Unit => b) (nodeOf x)).par (fun j => f j.1.2) ⟨((), x), rfl, hx⟩

open Classical in
/-- **The value of the parametrix at the ends.** -/
def cst (b : B) (f : nodalPts X → ℝ × ℝ → E) (x : nodalPts X) : E :=
  if hx : Z.gl b (nodeOf x) then
    (Z.gluedLoops (fun _ : Unit => b) (nodeOf x)).data.parC (fun j => f j.1.2) ⟨((), x), rfl, hx⟩
  else 0

variable {Z} {b : ι → B} {n : X.nodes} {f : ι → nodalPts X → ℝ × ℝ → E}

lemma core_glued (j : Z.Glued b n) : Z.core (b j.1.1) (f j.1.1) j.1.2 = (Z.gluedLoops b n).data.op (fun j => f j.1.1 j.1.2) j := by
  obtain ⟨⟨i, x⟩, rfl, hx⟩ := j
  exact dif_pos hx

lemma par_glued (j : Z.Glued b n) : Z.par (b j.1.1) (f j.1.1) j.1.2 = (Z.gluedLoops b n).data.par (fun j => f j.1.1 j.1.2) j := by
  obtain ⟨⟨i, x⟩, rfl, hx⟩ := j
  exact dif_pos hx

lemma cst_glued (j : Z.Glued b n) : Z.cst (b j.1.1) (f j.1.1) j.1.2 = (Z.gluedLoops b n).data.parC (fun j => f j.1.1 j.1.2) j := by
  obtain ⟨⟨i, x⟩, rfl, hx⟩ := j
  exact dif_pos hx

lemma core_free (j : Z.Free b n) : Z.core (b j.1.1) (f j.1.1) j.1.2 = (Z.freeLoops b n).op (fun j => f j.1.1 j.1.2) j := by
  obtain ⟨⟨i, x⟩, rfl, hx⟩ := j
  exact dif_neg hx

lemma par_free (j : Z.Free b n) : Z.par (b j.1.1) (f j.1.1) j.1.2 = (Z.freeLoops b n).par (fun j => f j.1.1 j.1.2) j := by
  obtain ⟨⟨i, x⟩, rfl, hx⟩ := j
  exact dif_neg hx

lemma cst_free (j : Z.Free b n) : Z.cst (b j.1.1) (f j.1.1) j.1.2 = 0 := by
  obtain ⟨⟨i, x⟩, rfl, hx⟩ := j
  exact dif_neg hx

/-! ## 2. Bounds for the filled operators -/

section Bounds

variable (Z b) in
/-- The points are covered by the glued and the free ones. -/
def cover : ∀ c : X.nodes ⊕ X.nodes, (Sum.elim (fun n => Z.Glued b n) (fun n => Z.Free b n) c) → ι × nodalPts X
  | Sum.inl _ => fun j => j.1
  | Sum.inr _ => fun j => j.1

lemma exists_cover (q : ι × nodalPts X) : ∃ c j, cover Z b c j = q := by
  by_cases h : Z.gl (b q.1) (nodeOf q.2)
  · exact ⟨Sum.inl (nodeOf q.2), ⟨q, rfl, h⟩, rfl⟩
  · exact ⟨Sum.inr (nodeOf q.2), ⟨q, rfl, h⟩, rfl⟩

/-- **The parametrix is bounded uniformly in `b`.** -/
theorem par_bound (h0 : 0 < δ) (h1 : δ < Z.gap) (hk : 2 ≤ k) (hf : UniCyl k δ fun (q : ι × nodalPts X) => f q.1 q.2) :
    (∃ C, ∀ q : ι × nodalPts X, ‖Z.cst (b q.1) (f q.1) q.2‖ ≤ C) ∧
      UniHalf (k + 1) δ fun (q : ι × nodalPts X) x => Z.par (b q.1) (f q.1) q.2 x - Z.cst (b q.1) (f q.1) q.2 := by
  have hg := fun n => (Z.gluedLoops b n).data.par_bound h0 h1 hk (hf.reindex fun j : Z.Glued b n => j.1)
  have hr := fun n => (Z.freeLoops b n).par_bound h0 h1 hk (hf.reindex fun j : Z.Free b n => j.1)
  refine ⟨exists_le_of_cover (cover Z b) exists_cover ?_, UniHalf.of_cover (cover Z b) exists_cover ?_⟩
  · rintro (n | n)
    · obtain ⟨⟨C, hC0, hC⟩, -⟩ := hg n
      refine ⟨C, fun j => ?_⟩
      refine (congrArg norm (cst_glued (f := f) j)).trans_le ((hC j).trans (mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.2 ?_)))
      have := (Z.glued b n).R_le j
      change -δ * ((Z.glued b n).R j / 2) ≤ 0
      nlinarith
    · exact ⟨0, fun j => (congrArg norm (cst_free (f := f) j)).le.trans norm_zero.le⟩
  · rintro (n | n)
    · refine (hg n).2.congr fun j x _ => ?_
      exact (congrArg₂ (· - ·) (congrFun (par_glued (f := f) j) x) (cst_glued (f := f) j)).symm
    · refine (hr n).congr fun j x _ => ?_
      exact ((congrArg₂ (· - ·) (congrFun (par_free (f := f) j) x) (cst_free (f := f) j)).trans (sub_zero _)).symm

lemma cst_partner (h0 : 0 < δ) (h1 : δ < Z.gap) (hk : 2 ≤ k) (hf : UniCyl k δ fun (q : ι × nodalPts X) => f q.1 q.2) (i : ι) (x : nodalPts X) :
    Z.cst (b i) (f i) (partner x) = Z.cst (b i) (f i) x := by
  by_cases h : Z.gl (b i) (nodeOf x)
  · let j : Z.Glued b (nodeOf x) := ⟨(i, x), rfl, h⟩
    exact (cst_glued (f := f) ((Z.glued b _).inv j)).trans (((Z.gluedLoops b (nodeOf x)).data.parC_inv h0 h1 hk
      (hf.reindex fun j : Z.Glued b (nodeOf x) => j.1) j).trans (cst_glued (f := f) j).symm)
  · rw [cst, cst, dif_neg h, dif_neg (by rwa [nodeOf_partner])]

/-- The values at the ends are asymptotic constants. -/
lemma pr_cst (h0 : 0 < δ) (h1 : δ < Z.gap) (hk : 2 ≤ k) (hf : UniCyl k δ fun (q : ι × nodalPts X) => f q.1 q.2) (i : ι) (x : nodalPts X) :
    Z.pr (nodeOf x) (Z.cst (b i) (f i) x) = Z.cst (b i) (f i) x := by
  by_cases h : Z.gl (b i) (nodeOf x)
  · let j : Z.Glued b (nodeOf x) := ⟨(i, x), rfl, h⟩
    have h2 := (Z.gluedLoops b (nodeOf x)).data.pr_parC h0 h1 hk (hf.reindex fun j : Z.Glued b (nodeOf x) => j.1) j
    rw [show Z.cst (b i) (f i) x = _ from cst_glued (f := f) j]
    exact h2
  · rw [cst, dif_neg h, map_zero]

/-- **The right remainder**, uniformly in `b`. -/
theorem core_right_bound (h0 : 0 < δ) (h1 : δ < Z.gap) (hk : 2 ≤ k) (hf : UniCyl k δ fun (q : ι × nodalPts X) => f q.1 q.2)
    (h0' : 0 ≤ δ') (hd : δ' ≤ δ + Z.ρ) :
    UniHalf (k + 1) δ' fun (q : ι × nodalPts X) x => Z.core (b q.1) (Z.par (b q.1) (f q.1)) q.2 x - f q.1 q.2 x := by
  refine UniHalf.of_cover (cover Z b) exists_cover ?_
  rintro (n | n)
  · refine ((Z.gluedLoops b n).data.right_bound h0 h1 hk (hf.reindex fun j : Z.Glued b n => j.1) h0' hd).congr fun j x _ => ?_
    refine congrArg (· - f j.1.1 j.1.2 x) ?_
    refine (congrFun ?_ x).trans (congrFun (core_glued (f := fun i => Z.par (b i) (f i)) j) x).symm
    exact congrArg (fun g => (Z.gluedLoops b n).data.op g j) (funext fun j => (par_glued (f := f) j).symm)
  · refine ((Z.freeLoops b n).right_bound h0 h1 hk (hf.reindex fun j : Z.Free b n => j.1) h0' hd).congr fun j x _ => ?_
    refine congrArg (· - f j.1.1 j.1.2 x) ?_
    refine (congrFun ?_ x).trans (congrFun (core_free (f := fun i => Z.par (b i) (f i)) j) x).symm
    exact congrArg (fun g => (Z.freeLoops b n).op g j) (funext fun j => (par_free (f := f) j).symm)

/-- **The left remainder**, uniformly in `b`, for asymptotic constants in the image of `pr`. -/
theorem core_left_bound (hk : 2 ≤ k) (h0 : 0 < δ) (h1 : δ < Z.gap) (h0' : 0 < δ') (h1' : δ' < Z.gap) (hρ : δ' < Z.ρ)
    {h : ι → nodalPts X → ℝ × ℝ → E} {c₀ : ι → nodalPts X → E}
    (hz : ∀ i x p, p.1 ≤ 2 → h i x p = 0) (hi : ∀ i x, c₀ i (partner x) = c₀ i x) (hp : ∀ i x, Z.pr (nodeOf x) (c₀ i x) = c₀ i x)
    (hh : UniCyl (k + 1) δ fun (q : ι × nodalPts X) x => h q.1 q.2 x - capCut x.1 • c₀ q.1 q.2)
    {C : ℝ} (hC : ∀ i x, ‖c₀ i x‖ ≤ C) (hop : UniCyl k δ fun (q : ι × nodalPts X) => Z.core (b q.1) (h q.1) q.2) :
    (∃ C', ∀ q : ι × nodalPts X, ‖Z.cst (b q.1) (Z.core (b q.1) (h q.1)) q.2 - c₀ q.1 q.2‖ ≤ C') ∧
      UniHalf (k + 2) δ' fun (q : ι × nodalPts X) x =>
        Z.par (b q.1) (Z.core (b q.1) (h q.1)) q.2 x - h q.1 q.2 x - (Z.cst (b q.1) (Z.core (b q.1) (h q.1)) q.2 - c₀ q.1 q.2) := by
  have hp' : ∀ (n : X.nodes) (i : ι) (x : nodalPts X), nodeOf x = n → Z.pr n (c₀ i x) = c₀ i x := fun n i x hx => by rw [← hx]; exact hp i x
  have hg := fun n => (Z.gluedLoops b n).data.left_bound (h := fun j => h j.1.1 j.1.2)
    (c₀ := fun j => c₀ j.1.1 j.1.2) hk h0 h1 h0' h1' hρ (fun j => hz _ _) (fun j => hi _ _) (fun j => hp' n _ _ j.2.1)
    (hh.reindex fun j : Z.Glued b n => j.1) (fun j => hC _ _)
    ((hop.reindex fun j : Z.Glued b n => j.1).congr fun j x => congrFun (core_glued (f := h) j) x)
  have hr := fun n => (Z.freeLoops b n).left_bound (h := fun j => h j.1.1 j.1.2)
    (c₀ := fun j => c₀ j.1.1 j.1.2) hk h0 h0' h1' hρ (fun j => hp' n _ _ j.2.1)
    (hh.reindex fun j : Z.Free b n => j.1) (fun j => hC _ _)
  have e1 : ∀ n (j : Z.Glued b n), Z.cst (b j.1.1) (Z.core (b j.1.1) (h j.1.1)) j.1.2 =
      (Z.gluedLoops b n).data.parC ((Z.gluedLoops b n).data.op fun j => h j.1.1 j.1.2) j := fun n j =>
    (cst_glued (f := fun i => Z.core (b i) (h i)) j).trans (congrArg
      (fun g => (Z.gluedLoops b n).data.parC g j) (funext fun j => core_glued (f := h) j))
  have e2 : ∀ n (j : Z.Glued b n), Z.par (b j.1.1) (Z.core (b j.1.1) (h j.1.1)) j.1.2 =
      (Z.gluedLoops b n).data.par ((Z.gluedLoops b n).data.op fun j => h j.1.1 j.1.2) j := fun n j =>
    (par_glued (f := fun i => Z.core (b i) (h i)) j).trans (congrArg
      (fun g => (Z.gluedLoops b n).data.par g j) (funext fun j => core_glued (f := h) j))
  have e3 : ∀ n (j : Z.Free b n), Z.par (b j.1.1) (Z.core (b j.1.1) (h j.1.1)) j.1.2 =
      (Z.freeLoops b n).par ((Z.freeLoops b n).op fun j => h j.1.1 j.1.2) j := fun n j =>
    (par_free (f := fun i => Z.core (b i) (h i)) j).trans (congrArg
      (fun g => (Z.freeLoops b n).par g j) (funext fun j => core_free (f := h) j))
  refine ⟨exists_le_of_cover (cover Z b) exists_cover ?_, UniHalf.of_cover (cover Z b) exists_cover ?_⟩
  · rintro (n | n)
    · obtain ⟨⟨C', hC'⟩, -⟩ := hg n
      exact ⟨C', fun j => (congrArg (fun v => ‖v - c₀ j.1.1 j.1.2‖) (e1 n j)).trans_le (hC' j)⟩
    · refine ⟨C, fun j => ?_⟩
      refine (congrArg (fun v => ‖v - c₀ j.1.1 j.1.2‖) (cst_free (f := fun i => Z.core (b i) (h i)) j)).trans_le ?_
      rw [zero_sub, norm_neg]; exact hC _ _
  · rintro (n | n)
    · refine (hg n).2.congr fun j x _ => ?_
      exact (congrArg₂ (fun v w => v - h j.1.1 j.1.2 x - (w - c₀ j.1.1 j.1.2)) (congrFun (e2 n j) x) (e1 n j)).symm
    · refine ((hr n).add (uniHalf_near (χ := fun s => 1 - capCut s)
        (contDiff_const.sub contDiff_capCut) (fun s hs => by rw [capCut_one (by linarith), sub_self])
        (fun j : Z.Free b n => hC j.1.1 j.1.2) h0'.le)).congr fun j x _ => ?_
      refine Eq.trans ?_ (congrArg₂ (fun v w => v - h j.1.1 j.1.2 x - (w - c₀ j.1.1 j.1.2))
        (congrFun (e3 n j) x) (cst_free (f := fun i => Z.core (b i) (h i)) j)).symm
      module

end Bounds

/-! ## 3. Linearity, the product rule -/

section Alg

variable {f f' : nodalPts X → ℝ × ℝ → E}

theorem par_lin (h0 : 0 < δ) (h1 : δ < Z.gap) (hk : 2 ≤ k) (hf : UniCyl k δ f) (hf' : UniCyl k δ f') (r : ℝ) (b : B) (x : nodalPts X) (p : ℝ × ℝ) :
    Z.par b (fun x p => r • f x p + f' x p) x p = r • Z.par b f x p + Z.par b f' x p := by
  simp only [par]
  split_ifs with hx
  · exact LoopNeck.par_lin h0 h1 hk (hf.reindex fun j : Z.Glued (fun _ : Unit => b) (nodeOf x) => j.1.2)
      (hf'.reindex fun j : Z.Glued (fun _ : Unit => b) (nodeOf x) => j.1.2) r _ p
  · exact EndLoops.par_lin _ h0 h1 hk (hf.reindex fun j : Z.Free (fun _ : Unit => b) (nodeOf x) => j.1.2)
      (hf'.reindex fun j : Z.Free (fun _ : Unit => b) (nodeOf x) => j.1.2) r _ p

theorem cst_lin (h0 : 0 < δ) (h1 : δ < Z.gap) (hk : 2 ≤ k) (hf : UniCyl k δ f) (hf' : UniCyl k δ f') (r : ℝ) (b : B) (x : nodalPts X) :
    Z.cst b (fun x p => r • f x p + f' x p) x = r • Z.cst b f x + Z.cst b f' x := by
  simp only [cst]
  split_ifs with hx
  · exact LoopNeck.parC_lin h0 h1 hk (hf.reindex fun j : Z.Glued (fun _ : Unit => b) (nodeOf x) => j.1.2)
      (hf'.reindex fun j : Z.Glued (fun _ : Unit => b) (nodeOf x) => j.1.2) r _
  · rw [smul_zero, add_zero]

theorem differentiable_par (h0 : 0 < δ) (h1 : δ < Z.gap) (hk : 2 ≤ k) (hf : UniCyl k δ f) (b : B) (x : nodalPts X) : Differentiable ℝ (Z.par b f x) := by
  rw [par]
  split_ifs with hx
  · exact LoopNeck.differentiable_par h0 h1 hk (hf.reindex fun j : Z.Glued (fun _ : Unit => b) (nodeOf x) => j.1.2) _
  · exact EndLoops.differentiable_par _ h0 h1 hk (hf.reindex fun j : Z.Free (fun _ : Unit => b) (nodeOf x) => j.1.2) _

variable (Z) in
theorem core_mul {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h1 : ∀ s, 5 ≤ s → θ s = 1) (b : B) {h h' : nodalPts X → ℝ × ℝ → E}
    (hd : ∀ x p, 0 < p.1 → DifferentiableAt ℝ (h x) p) (e : ∀ x p, 0 < p.1 → h' x p = θ p.1 • h x p) (x : nodalPts X) {p : ℝ × ℝ}
    (hp : 0 < p.1) : Z.core b h' x p = θ p.1 • Z.core b h x p + ((1 / 2 : ℝ) * deriv θ p.1) • h x p := by
  rw [core, core]
  split_ifs with hx
  · exact (Z.gluedLoops (fun _ : Unit => b) (nodeOf x)).op_mul hθ h1 (fun j => Z.R_ge _ _ j.gl)
      (h := fun j => h j.1.2) (h' := fun j => h' j.1.2) (fun j => hd _) (fun j => e _) hp
  · refine (Z.freeLoops (fun _ : Unit => b) (nodeOf x)).op_mul hθ (q := fun j => h j.1.2) (q' := fun j => h' j.1.2) (hd _ _ hp) ?_
    filter_upwards [(continuous_fst.tendsto p).eventually (lt_mem_nhds hp)] with y hy using e _ y hy

variable (Z) in
theorem core_zero (b : B) {h : nodalPts X → ℝ × ℝ → E} {x : nodalPts X} {p : ℝ × ℝ} (hh : h x =ᶠ[𝓝 p] fun _ => 0) (hp : p.1 < 6) :
    Z.core b h x p = 0 := by
  have hd : DifferentiableAt ℝ (h x) p := (differentiableAt_const (0 : E)).congr_of_eventuallyEq hh
  rw [core]
  split_ifs with hx
  · have h14 := Z.R_ge _ _ hx
    refine (NeckLoops.op_near (Z.gluedLoops (fun _ : Unit => b) (nodeOf x)) (h := fun j => h j.1.2)
      (i := ⟨((), x), rfl, hx⟩) hd (by change p.1 < Z.R b x / 2 - 1; linarith)).trans ?_
    exact EndLoops.op_zero (Z.gluedLoops (fun _ : Unit => b) (nodeOf x)).toEndLoops
      (q := fun j : Z.Glued (fun _ : Unit => b) (nodeOf x) => h j.1.2) (i := ⟨((), x), rfl, hx⟩) hh
  · exact EndLoops.op_zero (Z.freeLoops (fun _ : Unit => b) (nodeOf x))
      (q := fun j : Z.Free (fun _ : Unit => b) (nodeOf x) => h j.1.2) (i := ⟨((), x), rfl, hx⟩) hh

end Alg

end LoopFamily

/-! ## 4. The extension to all constants -/

/-- `χ`: `0` for `s ≤ 7` and `1` for `s ≥ 8`. -/
def farCut (s : ℝ) : ℝ := capCut (s - 5)

lemma contDiff_farCut : ContDiff ℝ ∞ farCut := contDiff_capCut.comp (contDiff_id.sub contDiff_const)
lemma farCut_zero {s : ℝ} (hs : s ≤ 7) : farCut s = 0 := capCut_zero (by linarith)
lemma farCut_one {s : ℝ} (hs : 8 ≤ s) : farCut s = 1 := capCut_one (by linarith)

/-- The limit at the end. -/
def endVal (h : ℝ × ℝ → E) : E := limUnder atTop fun s : ℝ => h (s, 0)

lemma endVal_congr {h h' : ℝ × ℝ → E} {s₀ : ℝ} (e : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → h p = h' p) : endVal h = endVal h' := by
  have h1 : (fun s : ℝ => h (s, 0)) =ᶠ[atTop] fun s : ℝ => h' (s, 0) := by
    filter_upwards [eventually_ge_atTop s₀] with s hs using e _ hs
  exact congrArg lim (Filter.map_congr h1)

/-- Functions in a bounded family on the half cylinders tend to `0`. -/
lemma UniHalf.tendsto {q : ι → ℝ × ℝ → E} (hk : 2 ≤ k) (h0 : 0 < δ) (h : UniHalf k δ q) (i : ι) : Tendsto (fun s : ℝ => q i (s, 0)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := (h _ uniSmooth_halfCut).exists_sup hk h0.le
  have h1 : Tendsto (fun s : ℝ => C * Real.exp (-(δ * s))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop h0)).const_mul C
    simpa using this
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
  have h2 := hC i (s, 0)
  rw [halfCut_one hs, one_smul, wt, abs_of_nonneg (by simp; linarith)] at h2
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h2

lemma endVal_of_half {q : ι → ℝ × ℝ → E} {c : ι → E} (hk : 2 ≤ k) (h0 : 0 < δ) (h : UniHalf k δ fun i x => q i x - c i) (i : ι) :
    endVal (q i) = c i := by
  have h1 := (UniHalf.tendsto hk h0 h i).add_const (c i)
  simp only [sub_add_cancel, zero_add] at h1
  exact h1.limUnder_eq

/-- Smooth functions of `s` which vanish for `s ≥ 8`, times bounded constants. -/
lemma uniHalf_near8 {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (h1 : ∀ s, 8 ≤ s → χ s = 0) {c : ι → E} {C : ℝ} (hc : ∀ i, ‖c i‖ ≤ C) (hδ : 0 ≤ δ) :
    UniHalf k δ fun i (x : ℝ × ℝ) => χ x.1 • c i := by
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := exists_smooth_step_function
  have hz : ∀ s, s ∉ Icc (-8 : ℝ) 8 → φ (s + 2) * χ s = 0 := fun s hs => by
    rcases lt_or_ge s (-8) with h | h
    · rw [hφ0 _ (by linarith), zero_mul]
    · rw [h1 s (le_of_lt (not_le.1 fun h' => hs ⟨h, h'⟩)), mul_zero]
  have u1 : UniSmooth (fun (_ : ι) x => (Icc (-8 : ℝ) 8).indicator (fun _ => (1 : ℝ)) x.1) fun _ (x : ℝ × ℝ) => φ (x.1 + 2) * χ x.1 := by
    have := uniSmooth_cut (ι := ι) (b := fun s => φ (s + 2) * χ s) (S := Icc (-8 : ℝ) 8)
      ((hφ.comp (contDiff_id.add contDiff_const)).mul hχ) isClosed_Icc hz (a₁ := -2) (a₂ := 8)
      (c₁ := 0) (c₂ := 0) (fun s hs => by rw [hφ0 _ (by linarith), zero_mul])
      (fun s hs => by rw [h1 s hs, mul_zero]) fun _ => 0
    simpa only [sub_zero] using this
  have u2 : UniCyl k δ _ := UniSmooth.toCyl hδ (u1.smul_const (fun _ _ => indicator_one_nonneg _ _) hc)
  refine (u2.toHalf hδ).congr fun i x hx => ?_
  rw [hφ1 _ (by linarith), one_mul]

namespace LoopFamily

variable {X : NodalSurface m} {B : Type v} (Z : LoopFamily X E B)

/-- `h - χ(s) (c₀ - pr c₀)`, `c₀` the limit of `h`. -/
def red (h : nodalPts X → ℝ × ℝ → E) (x : nodalPts X) (p : ℝ × ℝ) : E :=
  h x p - farCut p.1 • (endVal (h x) - Z.pr (nodeOf x) (endVal (h x)))

/-- **The operator at the pairs**, for functions with arbitrary asymptotic constants. -/
def op (b : B) (h : nodalPts X → ℝ × ℝ → E) : nodalPts X → ℝ × ℝ → E := Z.core b (Z.red h)

theorem red_eq {h : nodalPts X → ℝ × ℝ → E} (hh : ∀ x, Z.pr (nodeOf x) (endVal (h x)) = endVal (h x)) : Z.red h = h := by
  funext x p; rw [red, hh, sub_self, smul_zero, sub_zero]

/-- **For asymptotic constants in the image of `pr` this is the filled operator.** -/
theorem op_eq_core (b : B) {h : nodalPts X → ℝ × ℝ → E} (hh : ∀ x, Z.pr (nodeOf x) (endVal (h x)) = endVal (h x)) :
    Z.op b h = Z.core b h := by rw [op, Z.red_eq hh]

lemma exists_pr_le : ∃ C, 0 ≤ C ∧ ∀ (n : X.nodes) (v : E), ‖v - Z.pr n v‖ ≤ C * ‖v‖ := by
  have := Fintype.ofFinite X.nodes
  refine ⟨1 + ∑ n, ‖Z.pr n‖, by positivity, fun n v => (norm_sub_le _ _).trans ?_⟩
  rw [add_mul, one_mul]
  refine add_le_add_right (((Z.pr n).le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) _
  exact Finset.single_le_sum (f := fun n => ‖Z.pr n‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ n)

theorem op_mul {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h1 : ∀ s, 5 ≤ s → θ s = 1) (b : B) {h h' : nodalPts X → ℝ × ℝ → E}
    (hd : ∀ x p, 0 < p.1 → DifferentiableAt ℝ (h x) p) (e : ∀ x p, 0 < p.1 → h' x p = θ p.1 • h x p) (x : nodalPts X) {p : ℝ × ℝ}
    (hp : 0 < p.1) : Z.op b h' x p = θ p.1 • Z.op b h x p + ((1 / 2 : ℝ) * deriv θ p.1) • h x p := by
  have he : ∀ x, endVal (h' x) = endVal (h x) := fun x => endVal_congr (s₀ := 5) fun q hq => by
    rw [e x q (by linarith), h1 _ hq, one_smul]
  have h2 := Z.core_mul hθ h1 b (h := Z.red h) (h' := Z.red h') (fun x q hq => ?_) (fun x q hq => ?_) x hp
  · rw [op, op, h2]
    congr 1
    rcases le_or_gt p.1 7 with h7 | h7
    · rw [red, farCut_zero h7, zero_smul, sub_zero]
    · have : θ =ᶠ[𝓝 p.1] fun _ => 1 := by
        filter_upwards [lt_mem_nhds (show (5 : ℝ) < p.1 by linarith)] with s hs using h1 s (le_of_lt hs)
      rw [this.deriv_eq, deriv_const, mul_zero, zero_smul, zero_smul]
  · exact (hd x q hq).sub (((contDiff_farCut.comp contDiff_fst).differentiable (by simp) q).smul_const _)
  · rw [red, red, he, e x q hq]
    rcases le_or_gt q.1 7 with h7 | h7
    · rw [farCut_zero h7, zero_smul, sub_zero, sub_zero]
    · rw [h1 _ (by linarith), one_smul, one_smul]

theorem op_zero (b : B) {h : nodalPts X → ℝ × ℝ → E} {x : nodalPts X} {p : ℝ × ℝ} (hh : h x =ᶠ[𝓝 p] fun _ => 0) (hp : p.1 < 6) :
    Z.op b h x p = 0 := by
  refine Z.core_zero b ?_ hp
  filter_upwards [hh, (continuous_fst.tendsto p).eventually (gt_mem_nhds (show p.1 < 7 by linarith))] with q h1 h2
  rw [red, h1, farCut_zero (le_of_lt h2), zero_smul, sub_zero]

variable {Z} {b : ι → B} {f : ι → nodalPts X → ℝ × ℝ → E}

/-- **The right remainder**, uniformly in `b`. -/
theorem right_bound (h0 : 0 < δ) (h1 : δ < Z.gap) (hk : 2 ≤ k) (hf : UniCyl k δ fun (q : ι × nodalPts X) => f q.1 q.2)
    (h0' : 0 ≤ δ') (hd : δ' ≤ δ + Z.ρ) :
    UniHalf (k + 1) δ' fun (q : ι × nodalPts X) x => Z.op (b q.1) (Z.par (b q.1) (f q.1)) q.2 x - f q.1 q.2 x := by
  refine (core_right_bound (b := b) h0 h1 hk hf h0' hd).congr fun q x _ => ?_
  rw [Z.op_eq_core]
  intro y
  have h2 := endVal_of_half (q := fun q : ι × nodalPts X => Z.par (b q.1) (f q.1) q.2) (c := fun q => Z.cst (b q.1) (f q.1) q.2)
    (show 2 ≤ k + 1 by omega) h0 (par_bound (b := b) h0 h1 hk hf).2 (q.1, y)
  rw [show endVal (Z.par (b q.1) (f q.1) y) = _ from h2]
  exact pr_cst (b := b) h0 h1 hk hf q.1 y

/-- **The left remainder**, uniformly in `b`, for all asymptotic constants. -/
theorem left_bound (hk : 2 ≤ k) (h0 : 0 < δ) (h1 : δ < Z.gap) (h0' : 0 < δ') (h1' : δ' < Z.gap) (hρ : δ' < Z.ρ)
    {h : ι → nodalPts X → ℝ × ℝ → E} {c₀ : ι → nodalPts X → E}
    (hz : ∀ i x p, p.1 ≤ 2 → h i x p = 0) (hi : ∀ i x, c₀ i (partner x) = c₀ i x)
    (hh : UniCyl (k + 1) δ fun (q : ι × nodalPts X) x => h q.1 q.2 x - capCut x.1 • c₀ q.1 q.2)
    {C : ℝ} (hC : ∀ i x, ‖c₀ i x‖ ≤ C) (hop : UniCyl k δ fun (q : ι × nodalPts X) => Z.op (b q.1) (h q.1) q.2) :
    (∃ C', ∀ q : ι × nodalPts X, ‖Z.cst (b q.1) (Z.op (b q.1) (h q.1)) q.2 - c₀ q.1 q.2‖ ≤ C') ∧
      UniHalf (k + 2) δ' fun (q : ι × nodalPts X) x =>
        Z.par (b q.1) (Z.op (b q.1) (h q.1)) q.2 x - h q.1 q.2 x - (Z.cst (b q.1) (Z.op (b q.1) (h q.1)) q.2 - c₀ q.1 q.2) := by
  obtain ⟨P, hP0, hP⟩ := Z.exists_pr_le
  have hev : ∀ i x, endVal (h i x) = c₀ i x := fun i x => by
    refine endVal_of_half (q := fun q : ι × nodalPts X => h q.1 q.2) (c := fun q => c₀ q.1 q.2) (k := k + 1) (by omega) h0 ?_ (i, x)
    refine ((hh.toHalf h0.le).add (uniHalf_near (χ := fun s => capCut s - 1) (contDiff_capCut.sub contDiff_const)
      (fun s hs => by rw [capCut_one (by linarith), sub_self]) (fun q : ι × nodalPts X => hC q.1 q.2) h0.le)).congr fun q p _ => ?_
    module
  have hr : ∀ i x p, Z.red (h i) x p = h i x p - farCut p.1 • (c₀ i x - Z.pr (nodeOf x) (c₀ i x)) := fun i x p => by rw [red, hev]
  have hv : ∀ q : ι × nodalPts X, ‖c₀ q.1 q.2 - Z.pr (nodeOf q.2) (c₀ q.1 q.2)‖ ≤ P * C := fun q =>
    (hP _ _).trans (mul_le_mul_of_nonneg_left (hC _ _) hP0)
  have key := core_left_bound (Z := Z) (b := b) (h := fun i => Z.red (h i)) (c₀ := fun i x => Z.pr (nodeOf x) (c₀ i x)) hk h0 h1 h0' h1' hρ
    (fun i x p hp => by rw [hr, hz _ _ _ hp, farCut_zero (by linarith), zero_smul, sub_zero])
    (fun i x => by rw [nodeOf_partner, hi]) (fun i x => (Z.cls _).pr_pr _) ?_ (C := C + P * C) (fun i x => ?_) hop
  · obtain ⟨⟨C', hC'⟩, h2⟩ := key
    refine ⟨⟨C' + P * C, fun q => ?_⟩, ?_⟩
    · have e : Z.cst (b q.1) (Z.op (b q.1) (h q.1)) q.2 - c₀ q.1 q.2 = (Z.cst (b q.1) (Z.core (b q.1) (Z.red (h q.1))) q.2 -
          Z.pr (nodeOf q.2) (c₀ q.1 q.2)) - (c₀ q.1 q.2 - Z.pr (nodeOf q.2) (c₀ q.1 q.2)) := by rw [op]; abel
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add (hC' q) (hv q))
    · refine (h2.add (uniHalf_near8 (χ := fun s => 1 - farCut s) (contDiff_const.sub contDiff_farCut)
        (fun s hs => by rw [farCut_one hs, sub_self]) hv h0'.le)).congr fun q p _ => ?_
      rw [hr, op]
      module
  · have h3 : UniCyl (k + 1) δ fun (q : ι × nodalPts X) (p : ℝ × ℝ) =>
        (capCut p.1 - farCut p.1) • (c₀ q.1 q.2 - Z.pr (nodeOf q.2) (c₀ q.1 q.2)) := by
      refine UniSmooth.toCyl (r := 8) h0.le ?_
      have u1 : UniSmooth (fun (_ : ι × nodalPts X) x => (Icc (-8 : ℝ) 8).indicator (fun _ => (1 : ℝ)) (x.1 - 0))
          fun _ (x : ℝ × ℝ) => capCut (x.1 - 0) - farCut (x.1 - 0) :=
        uniSmooth_cut (b := fun s => capCut s - farCut s) (contDiff_capCut.sub contDiff_farCut) isClosed_Icc (fun s hs => by
          rcases lt_or_ge s (-8) with h | h
          · rw [capCut_zero (by linarith), farCut_zero (by linarith), sub_self]
          · have h8 : 8 < s := not_le.1 fun h' => hs ⟨h, h'⟩
            rw [capCut_one (by linarith), farCut_one h8.le, sub_self]) (a₁ := 2) (a₂ := 8) (c₁ := 0) (c₂ := 0)
          (fun s hs => by rw [capCut_zero hs, farCut_zero (by linarith), sub_self])
          (fun s hs => by rw [capCut_one (by linarith), farCut_one hs, sub_self]) fun _ => 0
      simp only [sub_zero] at u1
      exact u1.smul_const (fun _ _ => indicator_one_nonneg _ _) hv
    refine (hh.add h3).congr fun q p => ?_
    rw [hr]
    module
  · have e : Z.pr (nodeOf x) (c₀ i x) = c₀ i x - (c₀ i x - Z.pr (nodeOf x) (c₀ i x)) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add (hC i x) (hv (i, x)))

variable (Z) in
/-- **Operators and parametrices at nodes and periodic orbits**, as an instance of `NeckOps`; the weights are `0 < δ < min(ρ, gap)`, `δ < 2π`. -/
def toOps : NeckOps X E B where
  ρ := min Z.ρ Z.gap
  op := Z.op
  par := Z.par
  cst := Z.cst
  op_mul hθ h1 b _ _ hd e x _ hp := Z.op_mul hθ h1 b hd e x hp
  op_zero b _ _ _ hh hp := Z.op_zero b hh hp
  par_bound' h0 _ h2 hk hf := par_bound h0 (h2.trans_le (min_le_right _ _)) hk hf
  cst_partner' b f _ _ h0 _ h2 hk hf x := cst_partner (Z := Z) (b := fun _ : Unit => b) (f := fun _ => f) h0
    (h2.trans_le (min_le_right _ _)) hk (hf.reindex Prod.snd) () x
  right_bound' h0 _ h2 hk hf h0' hd := right_bound h0 (h2.trans_le (min_le_right _ _)) hk hf h0'
    (by linarith [hd.trans_le (min_le_left Z.ρ Z.gap)])
  left_bound' hk h0 _ h2 h0' _ hρ _ _ hz hi hh _ hC hop := left_bound hk h0 (h2.trans_le (min_le_right _ _)) h0'
    (hρ.trans_le (min_le_right _ _)) (hρ.trans_le (min_le_left _ _)) hz hi hh hC hop
  par_lin h0 _ h2 hk hf hf' r b x p := par_lin h0 (h2.trans_le (min_le_right _ _)) hk hf hf' r b x p
  cst_lin h0 _ h2 hk hf hf' r b x := cst_lin h0 (h2.trans_le (min_le_right _ _)) hk hf hf' r b x
  differentiable_par h0 _ h2 hk hf b x := differentiable_par h0 (h2.trans_le (min_le_right _ _)) hk hf b x

end LoopFamily

end SFT.Fredholm
