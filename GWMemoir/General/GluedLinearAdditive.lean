import GWMemoir.General.GluedLinearNodes

/-!
# The parametrices near the nodal points are linear

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3.  The solutions `dbarSol` of
the constant coefficient equation on the cylinder are determined by their asymptotic behaviour, so that they
depend linearly on the right-hand side.

* `dbarSol_lin`; `NeckData.par_lin`, `NeckData.parC_lin`; `LinCoeff.par_lin`.
* **`NeckFamily.par_lin`**, **`NeckFamily.cst_lin`**: `par (r ξ + ξ') = r par ξ + par ξ'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff F3 stdCutoff)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*}
  {k : ℕ} {δ : ℝ}

lemma AsymClass.lin {c c' : E} {h h' : ℝ × ℝ → E} (hh : AsymClass k δ c h) (hh' : AsymClass k δ c' h')
    (r : ℝ) : AsymClass k δ (r • c + c') (fun p => r • h p + h' p) := by
  have := (CylClass.const_smul r hh).add hh'
  have e : (fun p => r • h p + h' p + (2 * stdCutoff p.1) • (r • c + c')) =
      fun p => r • (h p + (2 * stdCutoff p.1) • c) + (h' p + (2 * stdCutoff p.1) • c') := by
    funext p; module
  rw [AsymClass, e]; exact this

/-- **The solutions depend linearly on the right-hand side.** -/
theorem dbarSol_lin {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) (h0 : 0 < δ) (h1 : δ < 2 * π)
    (hk : 2 ≤ k) {G G' : ℝ × ℝ → E} (hG : CylClass k δ G) (hG' : CylClass k δ G') (r : ℝ) :
    dbarSol J (fun p => r • G p + G' p) = r • dbarSol J G + dbarSol J G' := by
  obtain ⟨a, b⟩ := dbarSol_spec hJ h0 h1 hk hG
  obtain ⟨a', b'⟩ := dbarSol_spec hJ h0 h1 hk hG'
  refine IsDbarSol.eq hJ ⟨δ, h0, h1, (a.lin a' r).mono (by omega) h0.le le_rfl, fun p => ?_⟩
  have h2 := dbarC_add (J := J) (p := p) ((b.differentiable p).const_smul r) (b'.differentiable p)
  refine h2.trans ?_
  have h3 := dbarC_const_smul (J := J) (h := (dbarSol J G).2) r p
  refine (congrArg₂ (· + ·) h3 rfl).trans ?_
  obtain ⟨-, -, -, -, e⟩ := b
  obtain ⟨-, -, -, -, e'⟩ := b'
  rw [e, e']

namespace NeckData

variable {D : NeckData E ι} {ξ ξ' : ι → ℝ × ℝ → E}

lemma W_lin (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (hξ' : UniCyl k δ ξ')
    (r : ℝ) (i : ι) (x : ℝ × ℝ) :
    D.W (fun i x => r • ξ i x + ξ' i x) i x = r • D.W ξ i x + D.W ξ' i x := by
  have h2 := dbarSol_lin D.J_sq h0 h1 hk ((uni_rhs (D := D) h0.le hξ).member i)
    ((uni_rhs (D := D) h0.le hξ').member i) r
  have h3 : (fun x => D.b i x • D.Ψ i x (D.gluF (fun i x => r • ξ i x + ξ' i x) i x)) =
      fun x => r • (D.b i x • D.Ψ i x (D.gluF ξ i x)) + D.b i x • D.Ψ i x (D.gluF ξ' i x) := by
    funext x
    have : D.gluF (fun i x => r • ξ i x + ξ' i x) i x = r • D.gluF ξ i x + D.gluF ξ' i x := by
      simp only [gluF, rf]; module
    rw [this, map_add, map_smul]
    module
  rw [W, h3, h2]
  rfl

lemma q_lin (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (hξ' : UniCyl k δ ξ')
    (r : ℝ) (i : ι) (x : ℝ × ℝ) :
    D.q (fun i x => r • ξ i x + ξ' i x) i x = r • D.q ξ i x + D.q ξ' i x := by
  have h2 : D.w (fun i x => r • ξ i x + ξ' i x) i x = r • D.w ξ i x + D.w ξ' i x := by
    simp only [w, rf, W_lin h0 h1 hk hξ hξ']; module
  rw [q, h2, map_add, map_smul]; rfl

lemma continuous_q (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) :
    Continuous (D.q ξ i) :=
  ((D.uniSmooth_Φ).smooth i).continuous.clm_apply
    (differentiable_two (D := D) h0 h1 hk (uni_rhs h0.le hξ) i).continuous

lemma mean_q_lin (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (hξ' : UniCyl k δ ξ')
    (r : ℝ) (i : ι) :
    D.mean (D.q fun i x => r • ξ i x + ξ' i x) i = r • D.mean (D.q ξ) i + D.mean (D.q ξ') i := by
  have h2 : D.q (fun i x => r • ξ i x + ξ' i x) = fun i x => r • D.q ξ i x + D.q ξ' i x :=
    funext fun i => funext fun x => q_lin h0 h1 hk hξ hξ' r i x
  rw [h2, mean_add (q := fun i x => r • D.q ξ i x) (fun i => (continuous_q h0 h1 hk hξ i).const_smul r)
    (continuous_q h0 h1 hk hξ')]
  congr 1
  exact integral_smul r _

lemma antSol_lin (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (hξ' : UniCyl k δ ξ')
    (r : ℝ) (i : ι) :
    D.antSol (fun i x => r • ξ i x + ξ' i x) i = r • D.antSol ξ i + D.antSol ξ' i := by
  refine Eq.trans ?_ (dbarSol_lin D.J_sq h0 h1 hk (antC_class (D := D) i h0.le hξ)
    (antC_class (D := D) i h0.le hξ') r)
  rw [antSol]
  refine congrArg _ (funext fun y => ?_)
  simp only [antC, antF, rf]
  module

theorem par_lin (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (hξ' : UniCyl k δ ξ')
    (r : ℝ) (i : ι) (x : ℝ × ℝ) :
    D.par (fun i x => r • ξ i x + ξ' i x) i x = r • D.par ξ i x + D.par ξ' i x := by
  have h2 : D.P (fun i x => r • ξ i x + ξ' i x) i x = r • D.P ξ i x + D.P ξ' i x := by
    rw [P, antSol_lin h0 h1 hk hξ hξ' r i]
    simp only [P, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
    module
  simp only [par, mean_q_lin h0 h1 hk hξ hξ' r i, q_lin h0 h1 hk hξ hξ' r i x, h2]
  module

theorem parC_lin (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (hξ' : UniCyl k δ ξ')
    (r : ℝ) (i : ι) :
    D.parC (fun i x => r • ξ i x + ξ' i x) i = r • D.parC ξ i + D.parC ξ' i := by
  rw [parC, mean_q_lin h0 h1 hk hξ hξ' r i, antSol_lin h0 h1 hk hξ hξ' r i, parC, parC, Prod.fst_add,
    Prod.smul_fst]
  module

end NeckData

theorem LinCoeff.par_lin {ρ : ℝ} (C : LinCoeff E fun (_ : ι) x => wt (-ρ) x) {ξ ξ' : ι → ℝ × ℝ → E} (h0 : 0 < δ)
    (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (hξ' : UniCyl k δ ξ') (r : ℝ) (i : ι) (x : ℝ × ℝ) :
    C.par (fun i x => r • ξ i x + ξ' i x) i x = r • C.par ξ i x + C.par ξ' i x := by
  have h2 := dbarSol_lin C.J₀_sq h0 h1 hk ((C.uni_gaugeInv h0.le hξ).member i)
    ((C.uni_gaugeInv h0.le hξ').member i) r
  have h3 : (fun y => C.gaugeInv i y (r • ξ i y + ξ' i y)) =
      fun y => r • C.gaugeInv i y (ξ i y) + C.gaugeInv i y (ξ' i y) := by
    funext y; rw [map_add, map_smul]
  rw [LinCoeff.par, h3, h2]
  simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
  rfl

namespace NeckFamily

variable {m : ℕ} {X : NodalSurface m} {B : Type*} {Z : NeckFamily X E B} {f f' : nodalPts X → ℝ × ℝ → E}

/-- **The parametrix is linear.** -/
theorem par_lin (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hf : UniCyl k δ f) (hf' : UniCyl k δ f')
    (r : ℝ) (b : B) (x : nodalPts X) (p : ℝ × ℝ) :
    Z.par b (fun x p => r • f x p + f' x p) x p = r • Z.par b f x p + Z.par b f' x p := by
  simp only [par]
  split_ifs with hx
  · exact NeckData.par_lin h0 h1 hk (hf.reindex fun j : Z.Glued (fun _ : Unit => b) (nodeOf x) => j.1.2)
      (hf'.reindex fun j : Z.Glued (fun _ : Unit => b) (nodeOf x) => j.1.2) r _ p
  · exact LinCoeff.par_lin _ h0 h1 hk (hf.reindex fun j : Z.Free (fun _ : Unit => b) (nodeOf x) => j.1.2)
      (hf'.reindex fun j : Z.Free (fun _ : Unit => b) (nodeOf x) => j.1.2) r _ p

/-- **The value at the nodal points is linear.** -/
theorem cst_lin (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hf : UniCyl k δ f) (hf' : UniCyl k δ f')
    (r : ℝ) (b : B) (x : nodalPts X) :
    Z.cst b (fun x p => r • f x p + f' x p) x = r • Z.cst b f x + Z.cst b f' x := by
  simp only [cst]
  split_ifs with hx
  · exact NeckData.parC_lin h0 h1 hk (hf.reindex fun j : Z.Glued (fun _ : Unit => b) (nodeOf x) => j.1.2)
      (hf'.reindex fun j : Z.Glued (fun _ : Unit => b) (nodeOf x) => j.1.2) r _
  · rw [smul_zero, add_zero]

end NeckFamily

/-! ## The filled operator near the ends -/

section Near

/-- On the part of a neck where `β_a = 1` the filled operator is the operator of the end. -/
theorem NeckCoeff.op_near (C : NeckCoeff E ι) {h : ι → ℝ × ℝ → E} {i : ι} {x : ℝ × ℝ}
    (hd : DifferentiableAt ℝ (h i) x) (hx : x.1 < C.R i / 2 - 1) :
    C.data.op h i x = C.co.op h i x := by
  have hb1 : ∀ y : ℝ × ℝ, y.1 ≤ C.R i / 2 - 1 → C.data.b i y = 1 := fun y hy => NeckData.b_one hy
  have eg : C.data.glu h i =ᶠ[𝓝 x] h i := by
    filter_upwards [(continuous_fst.tendsto x).eventually (gt_mem_nhds hx)] with y hy
    rw [NeckData.glu, hb1 y (le_of_lt hy)]; simp
  have d1 : DifferentiableAt ℝ (C.data.glu h i) x := hd.congr_of_eventuallyEq eg
  rw [NeckData.op, hb1 x hx.le, Neck.F3_one, C.lin_eq d1, LinCoeff.op, LinCoeff.op, eg.fderiv_eq,
    eg.self_of_nhds]
  simp [Neck.F4]

variable {m : ℕ} {X : NodalSurface m} {B : Type*} (Z : NeckFamily X E B)

/-- The filled operator vanishes near the end `s ≤ 6` where the function vanishes. -/
lemma NeckFamily.op_zero (b : B) {h : nodalPts X → ℝ × ℝ → E} {x : nodalPts X} {p : ℝ × ℝ}
    (hh : h x =ᶠ[𝓝 p] fun _ => 0) (hp : p.1 < 6) : Z.op b h x p = 0 := by
  have hd : DifferentiableAt ℝ (h x) p := (differentiableAt_const (0 : E)).congr_of_eventuallyEq hh
  have e : ∀ {κ : Type} {w : κ → ℝ × ℝ → ℝ} (C : LinCoeff E w) (g : κ → ℝ × ℝ → E) (i : κ),
      g i =ᶠ[𝓝 p] (fun _ => 0) → C.op g i p = 0 := fun C g i hg => by
    rw [LinCoeff.op, hg.fderiv_eq, hg.self_of_nhds]; simp
  rw [NeckFamily.op]
  split_ifs with hx
  · have h14 := Z.R_ge _ _ hx
    refine (NeckCoeff.op_near (Z.glued (fun _ : Unit => b) (nodeOf x)) (h := fun j => h j.1.2)
      (i := ⟨((), x), rfl, hx⟩) hd (by change p.1 < Z.R b x / 2 - 1; linarith)).trans ?_
    exact e _ _ _ hh
  · exact e _ _ _ hh

end Near

end GWMemoir.General
