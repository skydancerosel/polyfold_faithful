import GWMemoir.General.GluedLinearAdditive

/-!
# Operators and parametrices near the nodes, as an interface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3: what the construction of the parametrix near the
nodal points of a nodal surface uses of the operators on the necks.

* `NeckOps X E B`: for `b ∈ B` an operator `op b` on functions given on the half cylinders at the nodal points, a parametrix
  `par b` with the values `cst b` at the nodal points, bounds independent of `b` for the weights `0 < δ < ρ`, `δ < 2π`, and the
  product rule for cut-off functions `θ(s)`.
* **`NeckFamily.toOps`**: the filled operators of a `NeckFamily`.
* `NeckOps.par_bound`, `NeckOps.right_bound`, `NeckOps.left_bound`, `NeckOps.cst_partner`: the bounds for families with an
  arbitrary index set.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

universe v

/-! ## 1. Differentiability of the parametrix -/

section Diff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*}
  {k : ℕ} {δ : ℝ}

lemma NeckData.differentiable_par {D : NeckData E ι} {ξ : ι → ℝ × ℝ → E} (h0 : 0 < δ) (h1 : δ < 2 * π)
    (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) : Differentiable ℝ (D.par ξ i) := by
  have d1 : Differentiable ℝ (D.q ξ i) := (((D.uniSmooth_Φ).smooth i).differentiable (by simp)).clm_apply
    (NeckData.differentiable_two (D := D) h0 h1 hk (NeckData.uni_rhs h0.le hξ) i)
  have d2 : Differentiable ℝ (D.antSol ξ i).2 :=
    (dbarSol_spec D.J_sq h0 h1 hk (NeckData.antC_class (D := D) i h0.le hξ)).2.differentiable
  have d3 : Differentiable ℝ (D.P ξ i) :=
    (d2.comp (differentiable_id.sub_const _)).add_const _
  have d4 : ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → Differentiable ℝ fun x => φ (D.b i x) := fun hφ =>
    ((D.uniSmooth_phi hφ).smooth i).differentiable (by simp)
  exact ((((d4 Neck.contDiff_F3).smul (d1.sub_const _)).const_add _)).sub
    ((d4 Neck.contDiff_F4).smul d3)

lemma NeckFamily.differentiable_par {m : ℕ} {X : NodalSurface m} {B : Type*} (Z : NeckFamily X E B)
    {f : nodalPts X → ℝ × ℝ → E} (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hf : UniCyl k δ f)
    (b : B) (x : nodalPts X) : Differentiable ℝ (Z.par b f x) := by
  rw [NeckFamily.par]
  split_ifs with hx
  · exact NeckData.differentiable_par h0 h1 hk
      (hf.reindex fun j : Z.Glued (fun _ : Unit => b) (nodeOf x) => j.1.2) _
  · exact LinCoeff.differentiable_par _ h0 h1 hk
      (hf.reindex fun j : Z.Free (fun _ : Unit => b) (nodeOf x) => j.1.2) _

end Diff

/-! ## 2. The interface -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}

/-- **Operators near the nodal points, with parametrices**, for the parameters `b ∈ B`.  The weights are `0 < δ < ρ`, `δ < 2π`; `ρ` is a
bound for the rate of the coefficients and, if the operator at the end is `∂_s - A`, for the gap in the spectrum of `A`. -/
structure NeckOps (X : NodalSurface m) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B : Type v) where
  /-- The bound for the weights. -/
  ρ : ℝ
  /-- The operator. -/
  op : B → (nodalPts X → ℝ × ℝ → E) → nodalPts X → ℝ × ℝ → E
  /-- The parametrix. -/
  par : B → (nodalPts X → ℝ × ℝ → E) → nodalPts X → ℝ × ℝ → E
  /-- The value of the parametrix at the nodal points. -/
  cst : B → (nodalPts X → ℝ × ℝ → E) → nodalPts X → E
  /-- The product rule. -/
  op_mul : ∀ {θ : ℝ → ℝ}, ContDiff ℝ ∞ θ → (∀ s, 5 ≤ s → θ s = 1) → ∀ (b : B) {h h' : nodalPts X → ℝ × ℝ → E},
    (∀ x p, 0 < p.1 → DifferentiableAt ℝ (h x) p) → (∀ x p, 0 < p.1 → h' x p = θ p.1 • h x p) →
    ∀ (x : nodalPts X) {p : ℝ × ℝ}, 0 < p.1 → op b h' x p = θ p.1 • op b h x p + ((1 / 2 : ℝ) * deriv θ p.1) • h x p
  /-- The operator is local for `s < 6`. -/
  op_zero : ∀ (b : B) {h : nodalPts X → ℝ × ℝ → E} {x : nodalPts X} {p : ℝ × ℝ}, h x =ᶠ[𝓝 p] (fun _ => 0) → p.1 < 6 →
    op b h x p = 0
  /-- The bound of the parametrix. -/
  par_bound' : ∀ {ι : Type v} {b : ι → B} {f : ι → nodalPts X → ℝ × ℝ → E} {k : ℕ} {δ : ℝ}, 0 < δ → δ < 2 * π → δ < ρ → 2 ≤ k →
    (UniCyl k δ fun (q : ι × nodalPts X) => f q.1 q.2) →
    (∃ C, ∀ q : ι × nodalPts X, ‖cst (b q.1) (f q.1) q.2‖ ≤ C) ∧
      UniHalf (k + 1) δ fun (q : ι × nodalPts X) x => par (b q.1) (f q.1) q.2 x - cst (b q.1) (f q.1) q.2
  /-- The values at the two points of a node agree. -/
  cst_partner' : ∀ (b : B) {f : nodalPts X → ℝ × ℝ → E} {k : ℕ} {δ : ℝ}, 0 < δ → δ < 2 * π → δ < ρ → 2 ≤ k → UniCyl k δ f →
    ∀ x, cst b f (partner x) = cst b f x
  /-- The right remainder. -/
  right_bound' : ∀ {ι : Type v} {b : ι → B} {f : ι → nodalPts X → ℝ × ℝ → E} {k : ℕ} {δ δ' : ℝ}, 0 < δ → δ < 2 * π → δ < ρ → 2 ≤ k →
    (UniCyl k δ fun (q : ι × nodalPts X) => f q.1 q.2) → 0 ≤ δ' → δ' < ρ →
      UniHalf (k + 1) δ' fun (q : ι × nodalPts X) x => op (b q.1) (par (b q.1) (f q.1)) q.2 x - f q.1 q.2 x
  /-- The left remainder. -/
  left_bound' : ∀ {ι : Type v} {b : ι → B} {k : ℕ} {δ δ' : ℝ}, 2 ≤ k → 0 < δ → δ < 2 * π → δ < ρ → 0 < δ' → δ' < 2 * π → δ' < ρ →
    ∀ {h : ι → nodalPts X → ℝ × ℝ → E} {c₀ : ι → nodalPts X → E}, (∀ i x p, p.1 ≤ 2 → h i x p = 0) →
    (∀ i x, c₀ i (partner x) = c₀ i x) →
    (UniCyl (k + 1) δ fun (q : ι × nodalPts X) x => h q.1 q.2 x - capCut x.1 • c₀ q.1 q.2) →
    ∀ {C : ℝ}, (∀ i x, ‖c₀ i x‖ ≤ C) → (UniCyl k δ fun (q : ι × nodalPts X) => op (b q.1) (h q.1) q.2) →
    (∃ C', ∀ q : ι × nodalPts X, ‖cst (b q.1) (op (b q.1) (h q.1)) q.2 - c₀ q.1 q.2‖ ≤ C') ∧
      UniHalf (k + 2) δ' fun (q : ι × nodalPts X) x => par (b q.1) (op (b q.1) (h q.1)) q.2 x - h q.1 q.2 x -
        (cst (b q.1) (op (b q.1) (h q.1)) q.2 - c₀ q.1 q.2)
  /-- The parametrix is linear. -/
  par_lin : ∀ {f f' : nodalPts X → ℝ × ℝ → E} {k : ℕ} {δ : ℝ}, 0 < δ → δ < 2 * π → δ < ρ → 2 ≤ k → UniCyl k δ f → UniCyl k δ f' →
    ∀ (r : ℝ) (b : B) (x : nodalPts X) (p : ℝ × ℝ),
      par b (fun x p => r • f x p + f' x p) x p = r • par b f x p + par b f' x p
  /-- The values at the nodal points are linear. -/
  cst_lin : ∀ {f f' : nodalPts X → ℝ × ℝ → E} {k : ℕ} {δ : ℝ}, 0 < δ → δ < 2 * π → δ < ρ → 2 ≤ k → UniCyl k δ f → UniCyl k δ f' →
    ∀ (r : ℝ) (b : B) (x : nodalPts X), cst b (fun x p => r • f x p + f' x p) x = r • cst b f x + cst b f' x
  /-- The parametrix has values in the differentiable functions. -/
  differentiable_par : ∀ {f : nodalPts X → ℝ × ℝ → E} {k : ℕ} {δ : ℝ}, 0 < δ → δ < 2 * π → δ < ρ → 2 ≤ k → UniCyl k δ f →
    ∀ (b : B) (x : nodalPts X), Differentiable ℝ (par b f x)

/-- **The filled operators at the nodes.** -/
def NeckFamily.toOps {X : NodalSurface m} {B : Type v} (Z : NeckFamily X E B) : NeckOps X E B where
  ρ := Z.ρ
  op := Z.op
  par := Z.par
  cst := Z.cst
  op_mul hθ h1 b _ _ hd e x _ hp := Z.op_mul hθ h1 b hd e x hp
  op_zero b _ _ _ hh hp := Z.op_zero b hh hp
  par_bound' h0 h1 _ hk hf := NeckFamily.par_bound h0 h1 hk hf
  cst_partner' b f _ _ h0 h1 _ hk hf x := NeckFamily.cst_partner (Z := Z) (b := fun _ : Unit => b) (f := fun _ => f) h0 h1 hk
    (hf.reindex Prod.snd) () x
  right_bound' h0 h1 _ hk hf h0' hd := NeckFamily.right_bound h0 h1 hk hf h0' (by linarith)
  left_bound' hk h0 h1 _ h0' h1' hρ _ _ hz hi hh _ hC hop := NeckFamily.left_bound hk h0 h1 h0' h1' hρ hz hi hh hC hop
  par_lin h0 h1 _ hk hf hf' r b x p := NeckFamily.par_lin h0 h1 hk hf hf' r b x p
  cst_lin h0 h1 _ hk hf hf' r b x := NeckFamily.cst_lin h0 h1 hk hf hf' r b x
  differentiable_par h0 h1 _ hk hf b x := Z.differentiable_par h0 h1 hk hf b x

instance {X : NodalSurface m} {B : Type v} : Coe (NeckFamily X E B) (NeckOps X E B) := ⟨NeckFamily.toOps⟩

/-! ## 3. Arbitrary index sets -/

/-- A bound on the half cylinder for all families with index set in the universe of the data. -/
lemma UniHalf.of_range {D : Type v} {N : Type} {ι : Type*} {k : ℕ} {δ : ℝ} (Φ : D → N → ℝ × ℝ → E) (g : ι → D)
    (H : ∀ {κ : Type v} (e : κ → ι), UniHalf k δ fun q : κ × N => Φ (g (e q.1)) q.2) :
    UniHalf k δ fun q : ι × N => Φ (g q.1) q.2 := fun A hA => by
  let G : ι → D × (N → ℝ × ℝ → ℝ) := fun i => (g i, fun x => A (i, x))
  choose e he using fun t : range G => t.2
  have h1 := H e (fun q => A (e q.1, q.2)) (hA.reindex fun q : range G × N => (e q.1, q.2))
  refine (h1.reindex fun q : ι × N => ((⟨G q.1, q.1, rfl⟩ : range G), q.2)).congr fun q p => ?_
  have h2 := he ⟨G q.1, q.1, rfl⟩
  exact congrArg₂ (fun a c => a • Φ c q.2 p) (congrFun (congrFun (congrArg Prod.snd h2) q.2) p) (congrArg Prod.fst h2)

lemma exists_le_of_range {D : Type v} {N : Type} {ι : Type*} (Φ : D → N → E) (g : ι → D)
    (H : ∀ {κ : Type v} (e : κ → ι), ∃ C, ∀ q : κ × N, ‖Φ (g (e q.1)) q.2‖ ≤ C) :
    ∃ C, ∀ q : ι × N, ‖Φ (g q.1) q.2‖ ≤ C := by
  choose e he using fun t : range g => t.2
  obtain ⟨C, hC⟩ := H e
  refine ⟨C, fun q => ?_⟩
  have := hC (⟨g q.1, q.1, rfl⟩, q.2)
  rwa [he ⟨g q.1, q.1, rfl⟩] at this

namespace NeckOps

variable {X : NodalSurface m} {B : Type v} {Z : NeckOps X E B} {ι : Type*} {b : ι → B} {f : ι → nodalPts X → ℝ × ℝ → E}
  {k : ℕ} {δ δ' : ℝ}

/-- **The parametrix is bounded uniformly in `b`.** -/
theorem par_bound (h0 : 0 < δ) (h1 : δ < 2 * π) (h2 : δ < Z.ρ) (hk : 2 ≤ k)
    (hf : UniCyl k δ fun (q : ι × nodalPts X) => f q.1 q.2) :
    (∃ C, ∀ q : ι × nodalPts X, ‖Z.cst (b q.1) (f q.1) q.2‖ ≤ C) ∧
      UniHalf (k + 1) δ fun (q : ι × nodalPts X) x =>
        Z.par (b q.1) (f q.1) q.2 x - Z.cst (b q.1) (f q.1) q.2 := by
  have H := fun {κ : Type v} (e : κ → ι) => Z.par_bound' (b := fun j => b (e j)) (f := fun j => f (e j)) h0 h1 h2 hk
    (hf.reindex fun q : κ × nodalPts X => (e q.1, q.2))
  exact ⟨exists_le_of_range (fun d : B × (nodalPts X → ℝ × ℝ → E) => Z.cst d.1 d.2) (fun i => (b i, f i)) fun e => (H e).1,
    UniHalf.of_range (fun (d : B × (nodalPts X → ℝ × ℝ → E)) x p => Z.par d.1 d.2 x p - Z.cst d.1 d.2 x)
      (fun i => (b i, f i)) fun e => (H e).2⟩

lemma cst_partner (h0 : 0 < δ) (h1 : δ < 2 * π) (h2 : δ < Z.ρ) (hk : 2 ≤ k)
    (hf : UniCyl k δ fun (q : ι × nodalPts X) => f q.1 q.2) (i : ι) (x : nodalPts X) :
    Z.cst (b i) (f i) (partner x) = Z.cst (b i) (f i) x :=
  Z.cst_partner' (b i) h0 h1 h2 hk (hf.reindex fun x => (i, x)) x

/-- **The right remainder**, uniformly in `b`. -/
theorem right_bound (h0 : 0 < δ) (h1 : δ < 2 * π) (h2 : δ < Z.ρ) (hk : 2 ≤ k)
    (hf : UniCyl k δ fun (q : ι × nodalPts X) => f q.1 q.2) (h0' : 0 ≤ δ') (hd : δ' < Z.ρ) :
    UniHalf (k + 1) δ' fun (q : ι × nodalPts X) x =>
      Z.op (b q.1) (Z.par (b q.1) (f q.1)) q.2 x - f q.1 q.2 x :=
  UniHalf.of_range (fun (d : B × (nodalPts X → ℝ × ℝ → E)) x p => Z.op d.1 (Z.par d.1 d.2) x p - d.2 x p)
    (fun i => (b i, f i)) fun {κ} e => Z.right_bound' (b := fun j => b (e j)) (f := fun j => f (e j)) h0 h1 h2 hk
      (hf.reindex fun q : κ × nodalPts X => (e q.1, q.2)) h0' hd

/-- **The left remainder**, uniformly in `b`. -/
theorem left_bound (hk : 2 ≤ k) (h0 : 0 < δ) (h1 : δ < 2 * π) (h2 : δ < Z.ρ) (h0' : 0 < δ') (h1' : δ' < 2 * π)
    (hρ : δ' < Z.ρ) {h : ι → nodalPts X → ℝ × ℝ → E} {c₀ : ι → nodalPts X → E}
    (hz : ∀ i x p, p.1 ≤ 2 → h i x p = 0) (hi : ∀ i x, c₀ i (partner x) = c₀ i x)
    (hh : UniCyl (k + 1) δ fun (q : ι × nodalPts X) x => h q.1 q.2 x - capCut x.1 • c₀ q.1 q.2)
    {C : ℝ} (hC : ∀ i x, ‖c₀ i x‖ ≤ C)
    (hop : UniCyl k δ fun (q : ι × nodalPts X) => Z.op (b q.1) (h q.1) q.2) :
    (∃ C', ∀ q : ι × nodalPts X, ‖Z.cst (b q.1) (Z.op (b q.1) (h q.1)) q.2 - c₀ q.1 q.2‖ ≤ C') ∧
      UniHalf (k + 2) δ' fun (q : ι × nodalPts X) x =>
        Z.par (b q.1) (Z.op (b q.1) (h q.1)) q.2 x - h q.1 q.2 x -
          (Z.cst (b q.1) (Z.op (b q.1) (h q.1)) q.2 - c₀ q.1 q.2) := by
  have H := fun {κ : Type v} (e : κ → ι) => Z.left_bound' (b := fun j => b (e j)) hk h0 h1 h2 h0' h1' hρ
    (h := fun j => h (e j)) (c₀ := fun j => c₀ (e j)) (fun j => hz _) (fun j => hi _)
    (hh.reindex fun q : κ × nodalPts X => (e q.1, q.2)) (fun j => hC _)
    (hop.reindex fun q : κ × nodalPts X => (e q.1, q.2))
  exact ⟨exists_le_of_range (fun (d : B × (nodalPts X → ℝ × ℝ → E) × (nodalPts X → E)) x =>
      Z.cst d.1 (Z.op d.1 d.2.1) x - d.2.2 x) (fun i => (b i, h i, c₀ i)) fun e => (H e).1,
    UniHalf.of_range (fun (d : B × (nodalPts X → ℝ × ℝ → E) × (nodalPts X → E)) x p =>
      Z.par d.1 (Z.op d.1 d.2.1) x p - d.2.1 x p - (Z.cst d.1 (Z.op d.1 d.2.1) x - d.2.2 x))
      (fun i => (b i, h i, c₀ i)) fun e => (H e).2⟩

variable (Z) in
/-- The operator depends only on the values for `s > 0`. -/
lemma op_congr (b : B) {h h' : nodalPts X → ℝ × ℝ → E} (hd : ∀ x p, 0 < p.1 → DifferentiableAt ℝ (h x) p)
    (e : ∀ x p, 0 < p.1 → h' x p = h x p) (x : nodalPts X) {p : ℝ × ℝ} (hp : 0 < p.1) :
    Z.op b h' x p = Z.op b h x p := by
  have := Z.op_mul (θ := fun _ => 1) contDiff_const (fun _ _ => rfl) b hd (h' := h')
    (fun x p hp => by rw [e x p hp, one_smul]) x hp
  simpa using this

end NeckOps

end GWMemoir.General
