import GWMemoir.General.OrientationTransitionRay
import GWMemoir.General.OrientationLinearizationField
import GWMemoir.General.OrientationConstraintFamily

/-!
# The tangent spaces of good families and the change of the good data

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), §2.1, Definition 3.6, Theorem 3.13; Appendix 5.11: Theorem 5.63, Proposition 5.68.

For good data `D` over a surface without nodes, the tangent space at a point `p = (v, η)` near the centre has the complex
structure `J_p`: `η ↦ M⁻¹ J M η` on the sections which vanish on `Σ`, and the complex structures of the space of
deformations and of the constraints.

* `GoodData.mapOf`, `GoodData.valOf`: the map `w_p` and its derivative in the parameters;
* `GoodData.stabSlice`, `GoodData.tangentAt`: the tangent space at `p` in the sense of `StabSlice.Tangent`;
* `GoodData.constrJ`, `GoodData.orientedSet`, `GoodData.tangentJ`: the chosen orientations, and the complex structures `J_p`;
* `GoodData.IsInfinitesimalIso`: tangent vectors of two families which describe the same variation of the map;
* **`GoodData.exists_tangentChange`**: the tangent map of the transition between two families preserves the orientations.

The good data are assumed to have a complex deformation (`GoodDeformation.IsComplex`), as in Proposition 2.7.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module
open Polyfold

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

private lemma smul_swap {V : Type*} [AddCommGroup V] [Module ℂ V] (a b : ℂ) (x : V) : a • b • x = b • a • x := by
  rw [smul_smul, mul_comm, ← smul_smul]

/-! ## 1. The maps and their derivatives -/

namespace GoodData

variable (D : GoodData α) {J : AlmostComplexStructure E Q}

/-- The map `w_p = exp_u(η)` of the point `p = (a, v, η)`. -/
def mapOf (p : D.ParSp 0) : α.dom.S → Q := expMap D.L α.u (D.secOf p)

/-- The derivative `x = (a, v, ζ) ↦ T exp(ζ(y))` of the map `w_p` at the points `y`. -/
def valOf (p : D.ParSp 0) : D.ParSp 0 →ₗ[ℝ] (α.dom.S → E) where
  toFun x y := D.L.dex (α.u y) (D.secOf p y) (D.secOf x y)
  map_add' x x' := funext fun y => by
    have h : (D.secOf (x + x') y : E) = D.secOf x y + D.secOf x' y :=
      congrFun ((congrArg D.centre.sec (map_add D.incE x.2.2 x'.2.2)).trans (map_add D.centre.sec _ _)) y
    rw [h, map_add]; rfl
  map_smul' r x := funext fun y => by
    have h : (D.secOf (r • x) y : E) = r • (D.secOf x y : E) :=
      congrFun ((congrArg D.centre.sec (map_smul D.incE r x.2.2)).trans (map_smul D.centre.sec r _)) y
    rw [h, map_smul]; rfl

lemma valOf_apply (p x : D.ParSp 0) (y : α.dom.S) :
    D.valOf p x y = D.L.dex (α.u y) (D.secOf p y) (D.secOf x y) := rfl

lemma continuous_valOf (p : D.ParSp 0) (y : α.dom.S) : Continuous fun x => D.valOf p x y := by
  have h : Continuous fun x : D.ParSp 0 => (D.centre.sec (D.incE x.2.2) y : E) :=
    (D.centre.continuous_sec y).comp (D.incE.continuous.comp (continuous_snd.comp continuous_snd))
  exact (D.L.dex (α.u y) (D.secOf p y)).continuous.comp h

/-- `T exp ∘ (M⁻¹ J M) = J ∘ T exp`. -/
lemma dex_gaugeJ {L : LocalAddition E Q} {q : Q} {w : E} (h1 : IsUnit (L.transport J q w)) (h2 : IsUnit (L.dex q w))
    (v : E) : L.dex q w (gaugeJ J L q w v) = J.J (L.ex ⟨q, w⟩) (L.dex q w v) := by
  set T := L.transport J q w with hT
  set M := (Ring.inverse T).comp (L.dex q w) with hM
  have hu : IsUnit M := h1.ringInverse.mul h2
  have a1 : ∀ v, T (Ring.inverse T v) = v := fun v =>
    congrArg (fun S : E →L[ℝ] E => S v) (Ring.mul_inverse_cancel _ h1)
  have a2 : ∀ v, M (Ring.inverse M v) = v := fun v =>
    congrArg (fun S : E →L[ℝ] E => S v) (Ring.mul_inverse_cancel _ hu)
  have a3 : ∀ v, T (M v) = L.dex q w v := fun v => a1 _
  have a4 : ∀ v, T (J.J q v) = J.J (L.ex ⟨q, w⟩) (T v) := fun v =>
    congrArg (fun S : E →L[ℝ] E => S v) (L.transport_comp_J J q w)
  change L.dex q w (Ring.inverse M (J.J q (M v))) = _
  rw [← a3, a2, a4, a3]

/-! ## 2. The tangent space -/

section Slice

variable [IsEmpty α.dom.nodes]

lemma marks_union_constr : range α.dom.marked ∪ range D.constr.pt = (stabSurface α D.stabSet).Z := by
  ext y
  rw [MarkedSurface.Z, marks_stabSurface]
  change _ ↔ (_ ∨ _) ∨ _
  rw [or_assoc]
  constructor
  · rintro (h | ⟨i, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl (D.constr_pt_mem i))
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (D.exists_constr_pt h)
    · exact (notMem_nodalPts_of_isEmpty y h).elim

/-- The multiplication by `i` on the space of deformations. -/
def defJ : Module.End ℝ D.family.𝔡.E := (LinearMap.lsmul ℂ D.family.𝔡.E Complex.I).restrictScalars ℝ

lemma defJ_apply (v : D.family.𝔡.E) : D.defJ v = Complex.I • v := rfl

lemma defJ_sq : D.defJ * D.defJ = -1 := LinearMap.ext fun v => by
  change Complex.I • Complex.I • v = -v
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

/-- The derivative `Dj(v) v˙` of the complex structures at the point `p`. -/
def ksAt {p : D.ParSp 0} (hp : p ∈ D.fillDom) (v : D.family.𝔡.E) : Omega01 (D.strAt p) :=
  KSfield D.family.𝔡.j (D.family.𝔡.smooth _ (D.v_mem_of_fillDom hp)) v

/-- `v˙ ↦ -(i/2) Dj(v) v˙`; the vector fields act on these forms by `∂̄`. -/
def defForm {p : D.ParSp 0} (hp : p ∈ D.fillDom) : D.family.𝔡.E →ₗ[ℝ] Omega01 (D.strAt p) where
  toFun v := (-(Complex.I / 2)) • D.ksAt hp v
  map_add' v v' := by
    rw [← smul_add]
    refine congrArg _ (Omega01.ext fun x w => ?_)
    rw [Omega01.add_apply]
    change fderiv ℝ (fun v => (D.family.𝔡.j v).J x) _ (v + v') w = _
    rw [map_add]; rfl
  map_smul' r v := by
    have h : D.ksAt hp (r • v) = (r : ℂ) • D.ksAt hp v := Omega01.ext fun x w => by
      rw [Omega01.smul_apply]
      change fderiv ℝ (fun v => (D.family.𝔡.j v).J x) _ (r • v) w = _
      rw [map_smul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]; rfl
    rw [h, smul_smul, mul_comm, ← smul_smul]; rfl

lemma defForm_apply {p : D.ParSp 0} (hp : p ∈ D.fillDom) (v : D.family.𝔡.E) :
    D.defForm hp v = (-(Complex.I / 2)) • D.ksAt hp v := rfl

/-- **The finite-dimensional part of the tangent space at the point `p`**, with the constraints oriented by `JH`. -/
def stabSlice {p : D.ParSp 0} (hp : p ∈ D.fillDom) (hcx : D.family.𝔡.IsComplex)
    {JH : ∀ i : Fin D.constr.ns, Module.End ℝ ↥(D.constr.H i)} (hH : ∀ i, JH i * JH i = -1)
    (N : ∀ i, (↥(D.constr.H i) × E2) ≃ₗ[ℝ] E)
    (hN : ∀ i h x, N i (h, x) = D.L.dex (α.u (D.constr.pt i)) (D.secOf p (D.constr.pt i)) (h : E) +
      (dAt (expMap D.L α.u (D.secOf p)) (D.constr.pt i) : E2 →L[ℝ] E) x)
    (hpr : ∀ i, PreservesRay (prodJ_sq (hH i) (almostComplex_sq (D.strAt p) (D.constr.pt i)))
      (almostComplex_sq J (expMap D.L α.u (D.secOf p) (D.constr.pt i))) (N i)) :
    StabSlice α.dom (D.strAt p) (range α.dom.marked) (D.mapOf p) J where
  V := D.family.𝔡.E
  fdV := FiniteDimensional.complexToReal _
  JV := D.defJ
  JV_sq := D.defJ_sq
  ι := Fin D.constr.ns
  pt := D.constr.pt
  pt_inj i j h := D.stabFinset.equivFin.symm.injective (Subtype.ext h)
  pt_notMem i h := D.stab.toIsPartialStabilization.notMem_special (D.constr_pt_mem i) (Or.inl h)
  H := D.constr.H
  ex i := (D.L.dex (α.u (D.constr.pt i)) (D.secOf p (D.constr.pt i)) : E →ₗ[ℝ] E) ∘ₗ (D.constr.H i).subtype
  JH := JH
  JH_sq := hH
  κ := D.defForm hp
  bij := by
    have h := D.family.𝔡.effective _ (D.v_mem_of_fillDom hp)
    rw [← D.marks_union_constr] at h
    have hc : (-(Complex.I / 2)) ≠ 0 := by simp
    exact (MulAction.bijective (Units.mk0 _ hc)).comp h
  cx v := by
    have h := hcx _ (D.v_mem_of_fillDom hp) v
    rw [← D.marks_union_constr] at h
    refine (congrArg (fun a => (-(Complex.I / 2)) • a) h).trans ?_
    exact smul_swap _ _ _
  N := N
  N_apply := hN
  pres := hpr

/-- The complex structure of the finite-dimensional part `(a, v, (η(z))_{z ∈ Σ})`. -/
def partJ (JH : ∀ i : Fin D.constr.ns, Module.End ℝ ↥(D.constr.H i)) :
    Module.End ℝ ((α.dom.nodes → ℂ) × D.family.𝔡.E × D.ConstrValues) :=
  prodJ ((LinearMap.lsmul ℂ (α.dom.nodes → ℂ) Complex.I).restrictScalars ℝ) (prodJ D.defJ (piJ JH))

lemma partJ_sq {JH : ∀ i : Fin D.constr.ns, Module.End ℝ ↥(D.constr.H i)} (hH : ∀ i, JH i * JH i = -1) :
    D.partJ JH * D.partJ JH = -1 := prodJ_sq (LinearMap.ext fun v => by
  change Complex.I • Complex.I • v = -v
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]) (prodJ_sq D.defJ_sq (piJ_sq hH))

lemma finitePart_eq_zero_of_snd {x : D.ParSp 0} (h : (D.finitePart x).2 = 0) : D.finitePart x = 0 :=
  Prod.ext (Subsingleton.elim _ _) h

/-- Sections in `E_u` with prescribed values at `Σ` and at further points. -/
lemma exists_values {ι₀ : Type} [Fintype ι₀] (pt₀ : ι₀ → α.dom.S) (hp : Injective pt₀)
    (hoff : ∀ j, pt₀ j ∉ range D.constr.pt) (u : D.family.𝔡.E × D.ConstrValues) (b : ι₀ → E) :
    ∃ x : D.ParSp 0, (D.finitePart x).2 = u ∧ ∀ j, (D.secOf x (pt₀ j) : E) = b j := by
  classical
  obtain ⟨x₀, h₀⟩ := D.surjective_finitePart (0, u)
  have key : ∀ i, ∃ v : D.centre.sections 0, (D.centre.sec v (pt₀ i) : E) = b i - D.secOf x₀ (pt₀ i) ∧
      ∀ z ∈ range D.constr.pt ∪ (range pt₀ \ {pt₀ i}), (D.centre.sec v z : E) = 0 := fun i => by
    have hf : (range D.constr.pt ∪ (range pt₀ \ {pt₀ i})).Finite := (finite_range _).union ((finite_range _).subset sdiff_subset)
    obtain ⟨v, -, h1, h2⟩ := D.centre.exists_smooth_section_value (notMem_nodalPts_of_isEmpty (pt₀ i))
      (hf.isClosed.isOpen_compl.mem_nhds (by rintro (h | h); exacts [hoff i h, h.2 rfl])) (b i - D.secOf x₀ (pt₀ i))
    exact ⟨v, h1, fun z hz => h2 z fun h => h hz⟩
  choose v h1 h2 using key
  have hsum : ∀ y, (D.centre.sec (∑ i, v i) y : E) = ∑ i, (D.centre.sec (v i) y : E) := fun y => by
    rw [map_sum]; exact Finset.sum_apply _ _ _
  have hS : ∀ i, (D.centre.sec (∑ i, v i) (D.constr.pt i) : E) = 0 := fun i => by
    rw [hsum]; exact Finset.sum_eq_zero fun j _ => h2 j _ (Or.inl ⟨i, rfl⟩)
  obtain ⟨w, hw⟩ := D.exists_sec_eq (v := ∑ i, v i) fun z hz => by
    obtain ⟨i, rfl⟩ := D.exists_constr_pt hz
    rw [hS]; exact Submodule.zero_mem _
  have h3 : D.finitePart (D.etaInc w) = 0 := D.finitePart_eq_zero.2 ⟨rfl, fun z hz => by
    obtain ⟨i, rfl⟩ := D.exists_constr_pt hz
    change (D.centre.sec (D.incE w) _ : E) = 0
    rw [hw]; exact hS i⟩
  refine ⟨x₀ + D.etaInc w, by rw [map_add, h3, add_zero, h₀], fun j => ?_⟩
  have h4 : (D.secOf (x₀ + D.etaInc w) (pt₀ j) : E) = D.secOf x₀ (pt₀ j) + D.centre.sec (D.incE w) (pt₀ j) :=
    congrFun ((congrArg D.centre.sec (map_add D.incE x₀.2.2 w)).trans (map_add D.centre.sec _ _)) _
  rw [h4, hw, hsum, Finset.sum_eq_single j
    (fun i _ hij => h2 i _ (Or.inr ⟨⟨j, rfl⟩, fun h => hij (hp h).symm⟩)) fun h => (h (Finset.mem_univ j)).elim, h1,
    add_sub_cancel]

/-- **The tangent space of the family at a smooth point `p`**, with the complex structure `J_p`. -/
def tangentAt (hU : D.IsShort J) (hR : D.IsWithinExpRadius) {p : D.ParSp 0} (hp : p ∈ D.fillDom)
    (hps : p ∈ D.ParSp.smooth) (hcx : D.family.𝔡.IsComplex)
    {JH : ∀ i : Fin D.constr.ns, Module.End ℝ ↥(D.constr.H i)} (hH : ∀ i, JH i * JH i = -1)
    (N : ∀ i, (↥(D.constr.H i) × E2) ≃ₗ[ℝ] E)
    (hN : ∀ i h x, N i (h, x) = D.L.dex (α.u (D.constr.pt i)) (D.secOf p (D.constr.pt i)) (h : E) +
      (dAt (expMap D.L α.u (D.secOf p)) (D.constr.pt i) : E2 →L[ℝ] E) x)
    (hpr : ∀ i, PreservesRay (prodJ_sq (hH i) (almostComplex_sq (D.strAt p) (D.constr.pt i)))
      (almostComplex_sq J (expMap D.L α.u (D.secOf p) (D.constr.pt i))) (N i)) :
    (D.stabSlice hp hcx hH N hN hpr).Tangent (D.ParSp 0) := by
  have hu : ∀ y, IsUnit (D.L.transport J (α.u y) (D.secOf p y)) ∧ IsUnit (D.L.dex (α.u y) (D.secOf p y)) := fun y => by
    have h := D.units_secOf hU hR hp y ⟨zero_le_one, le_rfl⟩
    simp only [one_smul] at h
    exact ⟨h.1.2, h.2⟩
  have hinv : ∀ y v, D.L.dex (α.u y) (D.secOf p y) (Ring.inverse (D.L.dex (α.u y) (D.secOf p y)) v) = v := fun y v =>
    congrArg (fun S : E →L[ℝ] E => S v) (Ring.mul_inverse_cancel _ (hu y).2)
  have hinv' : ∀ y v, Ring.inverse (D.L.dex (α.u y) (D.secOf p y)) (D.L.dex (α.u y) (D.secOf p y) v) = v := fun y v =>
    congrArg (fun S : E →L[ℝ] E => S v) (Ring.inverse_mul_cancel _ (hu y).2)
  have hσ := D.exists_rightInverse_finitePart.choose_spec
  set σ := D.exists_rightInverse_finitePart.choose with hσd
  let fd : D.ParSp 0 →L[ℝ] D.family.𝔡.E × D.ConstrValues :=
    (ContinuousLinearMap.snd ℝ (α.dom.nodes → ℂ) (D.family.𝔡.E × D.ConstrValues)) ∘L D.finitePart
  have hfd : ∀ x, fd x = (D.finitePart x).2 := fun x => rfl
  have hfdJ : ∀ x, fd (D.tangentField J (D.partJ JH) p x) = prodJ D.defJ (piJ JH) (fd x) := fun x => by
    rw [hfd, D.finitePart_tangentField hU _ hR hp]; rfl
  let σ₂ : (D.family.𝔡.E × D.ConstrValues) →ₗ[ℝ] D.ParSp 0 :=
    σ.toLinearMap ∘ₗ LinearMap.inr ℝ (α.dom.nodes → ℂ) (D.family.𝔡.E × D.ConstrValues)
  exact
    { fd := fd
      val := D.valOf p
      continuous_val := D.continuous_valOf p
      val_pt := fun x i => rfl
      smooth := D.ParSp.smooth
      dense := D.ParSp.dense_smooth 0
      JT := D.tangentField J (D.partJ JH) p
      JT_sq := D.tangentField_sq hU _ hR (D.partJ_sq hH) hp
      JT_smooth := fun x hx => by
        have h := (D.isScOperator_tangentField hU (D.partJ JH) hR hp hps)
        refine D.ParSp.mem_smooth_iff.2 fun k => ?_
        obtain ⟨y, rfl⟩ := D.ParSp.mem_smooth_iff.1 hx k
        obtain ⟨T, hT⟩ := h k
        exact ⟨T y, hT y⟩
      fd_JT := hfdJ
      val_JT := fun x hx y => by
        have h0 := D.finitePart_eq_zero_of_snd (x := x) hx
        obtain ⟨w', h1, h2, -⟩ := D.kerOp_eq hU hR hp h0
        rw [D.tangentField_of_ker _ _ h0, h1, valOf_apply, valOf_apply]
        have h3 : (D.secOf (D.etaInc w') y : E) = gaugeJ J D.L (α.u y) (D.secOf p y) (D.secOf x y) := by
          change (D.centre.sec (D.incE w') y : E) = _
          rw [h2]; exact D.isGaugeOp_gaugeOp hU hR hp _ y
        rw [h3, dex_gaugeJ (hu y).1 (hu y).2]; rfl
      eq_zero := fun x hx hv => by
        have h0 := D.finitePart_eq_zero_of_snd (x := x) hx
        have h1 : x.2.2 = 0 := D.sec_injective (funext fun y => by
          have h2 := hinv' y (D.secOf x y)
          rw [← valOf_apply, hv y, map_zero] at h2
          have h3 : (D.centre.sec (D.incE 0) y : E) = 0 := by rw [map_zero, map_zero]; rfl
          exact h2.symm.trans h3.symm)
        rw [(D.finitePart_eq_zero.1 h0).1, h1, map_zero]
      σ := σ₂
      fd_σ := fun u => congrArg Prod.snd (hσ.1 (0, u))
      JT_σ := fun u => by
        change D.tangentField J (D.partJ JH) p (σ (0, u)) = σ (0, prodJ D.defJ (piJ JH) u)
        rw [tangentField_apply, ← hσd, hσ.1, sub_self, map_zero, zero_add]
        exact congrArg σ (Prod.ext (Subsingleton.elim _ _) rfl)
      exists_val := fun {ι₀} _ pt₀ h1 h2 u b => by
        let ρ : D.ParSp 0 →L[ℝ] (D.family.𝔡.E × D.ConstrValues) × (ι₀ → E) :=
          fd.prod (ContinuousLinearMap.pi fun j => ⟨LinearMap.proj (pt₀ j) ∘ₗ D.valOf p, D.continuous_valOf p (pt₀ j)⟩)
        have hρ : ∀ w : (D.family.𝔡.E × D.ConstrValues) × (ι₀ → E), w ∈ LinearMap.range ρ.toLinearMap := fun w => by
          obtain ⟨x, h3, h4⟩ := D.exists_values pt₀ h1 h2 w.1
            fun j => Ring.inverse (D.L.dex (α.u (pt₀ j)) (D.secOf p (pt₀ j))) (w.2 j)
          refine ⟨x, Prod.ext h3 (funext fun j => ?_)⟩
          change D.L.dex _ _ (D.secOf x (pt₀ j)) = _
          rw [h4]; exact hinv _ _
        obtain ⟨R, hR1, hR2⟩ := exists_smooth_rightInverse ρ
        have h5 := hR1 ⟨(u, b), hρ _⟩
        exact ⟨_, hR2 ⟨(u, b), hρ _⟩, congrArg Prod.fst h5, fun j => congrFun (congrArg Prod.snd h5) j⟩ }

end Slice

end GoodData

/-! ## 3. The chosen orientations of the constraints -/

namespace GoodData

variable (D : GoodData α) {J : AlmostComplexStructure E Q} (hJ : IsTame om J)

/-- The complex structures of the constraints `H_{u(z)}`, `z ∈ Σ`. -/
def constrJ : ∀ i : Fin D.constr.ns, Module.End ℝ ↥(D.constr.H i) := (D.exists_constraintFamily hJ).choose

lemma constrJ_sq : ∀ i, D.constrJ hJ i * D.constrJ hJ i = -1 := (D.exists_constraintFamily hJ).choose_spec.choose

/-- **The neighbourhood of the centre in which the constraints are oriented** by `H_{u(z)} ⊕ T_z S ≅ T_{w_p(z)}Q`. -/
def orientedSet : Set (D.ParSp 0) := (D.exists_constraintFamily hJ).choose_spec.choose_spec.choose

lemma isOpen_orientedSet : IsOpen (D.orientedSet hJ) :=
  (D.exists_constraintFamily hJ).choose_spec.choose_spec.choose_spec.1

lemma zero_mem_orientedSet : 0 ∈ D.orientedSet hJ :=
  (D.exists_constraintFamily hJ).choose_spec.choose_spec.choose_spec.2.1

lemma orientedSet_subset : D.orientedSet hJ ⊆ D.fillDom :=
  (D.exists_constraintFamily hJ).choose_spec.choose_spec.choose_spec.2.2.1

lemma exists_constrIso {p : D.ParSp 0} (hp : p ∈ D.orientedSet hJ) (i : Fin D.constr.ns) :
    ∃ N : (↥(D.constr.H i) × E2) ≃ₗ[ℝ] E,
      (∀ h x, N (h, x) = D.L.dex (α.u (D.constr.pt i)) (D.secOf p (D.constr.pt i)) (h : E) +
        (dAt (expMap D.L α.u (D.secOf p)) (D.constr.pt i) : E2 →L[ℝ] E) x) ∧
      PreservesRay (prodJ_sq (D.constrJ_sq hJ i) (almostComplex_sq (D.strAt p) (D.constr.pt i)))
        (almostComplex_sq J (expMap D.L α.u (D.secOf p) (D.constr.pt i))) N :=
  (D.exists_constraintFamily hJ).choose_spec.choose_spec.choose_spec.2.2.2 p hp i

/-- **The complex structures `J_p` of the tangent spaces** near the centre of a family over a surface without nodes. -/
def tangentJ (p : D.ParSp 0) : D.ParSp 0 →L[ℝ] D.ParSp 0 := D.tangentField J (D.partJ (D.constrJ hJ)) p

variable [IsEmpty α.dom.nodes] (hU : D.IsShort J) (hR : D.IsWithinExpRadius) (hcx : D.family.𝔡.IsComplex)
  {p : D.ParSp 0} (hp : p ∈ D.orientedSet hJ)

/-- The finite-dimensional part of the tangent space, for the chosen orientations. -/
def sliceAt : StabSlice α.dom (D.strAt p) (range α.dom.marked) (D.mapOf p) J :=
  D.stabSlice (D.orientedSet_subset hJ hp) hcx (D.constrJ_sq hJ) (fun i => (D.exists_constrIso hJ hp i).choose)
    (fun i => (D.exists_constrIso hJ hp i).choose_spec.1) fun i => (D.exists_constrIso hJ hp i).choose_spec.2

/-- The tangent space at `p` with the complex structure `J_p`. -/
def tangentSp (hps : p ∈ D.ParSp.smooth) : (D.sliceAt hJ hcx hp).Tangent (D.ParSp 0) :=
  D.tangentAt hU hR (D.orientedSet_subset hJ hp) hps hcx (D.constrJ_sq hJ)
    (fun i => (D.exists_constrIso hJ hp i).choose) (fun i => (D.exists_constrIso hJ hp i).choose_spec.1)
    fun i => (D.exists_constrIso hJ hp i).choose_spec.2

lemma tangentSp_JT (hps : p ∈ D.ParSp.smooth) : (D.tangentSp hJ hU hR hcx hp hps).JT = D.tangentJ hJ p := rfl

end GoodData

/-! ## 4. The change of the good data -/

section Change

variable {m' : ℕ} {α' : StableMap om m' 3 (δ 0)} (D : GoodData α) (D' : GoodData α') {J : AlmostComplexStructure E Q}
  [IsEmpty α.dom.nodes] [IsEmpty α'.dom.nodes]

namespace GoodData

/-- `∂̄` is injective on the vector fields which vanish at the marked points and at `Σ`. -/
lemma dbarL_injective (p : D.ParSp 0) (ξ : vfSub α.dom) (h : ∀ x ∈ range α.dom.marked ∪ range D.constr.pt, ξ.1 x = 0)
    (h0 : dbarL (D.strAt p) ξ = 0) : ξ = 0 := by
  have hS : range α.dom.marked ∪ range D.constr.pt = range α.dom.marked ∪ D.stabSet :=
    congrArg _ (Subset.antisymm (by rintro _ ⟨i, rfl⟩; exact D.constr_pt_mem i) fun z hz => D.exists_constr_pt hz)
  rw [hS] at h
  refine Subtype.ext (gamma0_isDbar_injective (P := range α.dom.marked ∪ D.stabSet)
    ((finite_range _).union D.stab.finite) D.stab.stable (D.strAt p) ⟨ξ.2, fun x hx => ?_⟩ ?_)
  · exact h x (hx.resolve_right (notMem_nodalPts_of_isEmpty x))
  · rw [← h0]; exact isDbar_dbarL _ ξ

variable {D D'}

/-- **The infinitesimal isomorphisms** (Theorem 3.13, Appendix 5.11): the tangent vectors `x` at `p`, `x'` at `p'` describe
the same variation of the map up to the vector field `ξ` on the surface, which vanishes at the marked points. -/
def IsInfinitesimalIso {p : D.ParSp 0} (hp : p ∈ D.fillDom) {p' : D'.ParSp 0} (hp' : p' ∈ D'.fillDom)
    {g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) α.dom.S α'.dom.S ∞} (hg : IsHolDiffeo g (D.strAt p) (D'.strAt p'))
    (x : D.ParSp 0) (x' : D'.ParSp 0) : Prop :=
  ∃ ξ : vfSub α.dom, (∀ i, ξ.1 (α.dom.marked i) = 0) ∧
    D'.ksAt hp' x'.2.1 = Omega01.push hg (D.ksAt hp x.2.1 + (2 * Complex.I) • dbarL (D.strAt p) ξ) ∧
    ∀ y, D'.valOf p' x' (g y) = D.valOf p x y + (dAt (D.mapOf p) y : E2 →L[ℝ] E) (ξ.1 y)

lemma IsInfinitesimalIso.defForm_eq {p : D.ParSp 0} {hp : p ∈ D.fillDom} {p' : D'.ParSp 0} {hp' : p' ∈ D'.fillDom}
    {g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) α.dom.S α'.dom.S ∞} {hg : IsHolDiffeo g (D.strAt p) (D'.strAt p')}
    {v : D.family.𝔡.E} {v' : D'.family.𝔡.E} {ξ : vfSub α.dom}
    (h : D'.ksAt hp' v' = Omega01.push hg (D.ksAt hp v + (2 * Complex.I) • dbarL (D.strAt p) ξ)) :
    D'.defForm hp' v' = Omega01.push hg (D.defForm hp v + dbarL (D.strAt p) ξ) := by
  have e : (-(Complex.I / 2)) * (2 * Complex.I) = 1 := by ring_nf; rw [Complex.I_sq]; norm_num
  rw [defForm_apply, h, ← map_smul, smul_add, smul_smul, e, one_smul]; rfl

/-- **The tangent map of the transition between two good families** (Theorem 5.63, Proposition 5.68): if `A x` describes the
same variation of the map as `x` for all smooth `x`, then `A` is complex linear for `J_p`, `J_{p'}` on the vectors whose
finite-dimensional part and whose values at `g⁻¹(Σ')` vanish, and induces an isomorphism of the finite-dimensional
quotients which preserves the orientations. -/
theorem exists_tangentChange (hJ : IsTame om J) (hU : D.IsShort J) (hU' : D'.IsShort J) (hR : D.IsWithinExpRadius)
    (hR' : D'.IsWithinExpRadius) (hcx : D.family.𝔡.IsComplex) (hcx' : D'.family.𝔡.IsComplex)
    {p : D.ParSp 0} (hp : p ∈ D.orientedSet hJ) (hps : p ∈ D.ParSp.smooth)
    {p' : D'.ParSp 0} (hp' : p' ∈ D'.orientedSet hJ) (hps' : p' ∈ D'.ParSp.smooth)
    {g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) α.dom.S α'.dom.S ∞} (hg : IsHolDiffeo g (D.strAt p) (D'.strAt p'))
    (hM : ∀ y, g y ∈ range α'.dom.marked ↔ y ∈ range α.dom.marked) (hw : ∀ y, D'.mapOf p' (g y) = D.mapOf p y)
    (hwd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (D'.mapOf p') y) (A : D.ParSp 0 ≃L[ℝ] D'.ParSp 0)
    (hA : ∀ x ∈ D.ParSp.smooth,
      IsInfinitesimalIso (D.orientedSet_subset hJ hp) (D'.orientedSet_subset hJ hp') hg x (A x)) :
    let s := D.sliceAt hJ hcx hp
    let s' := D'.sliceAt hJ hcx' hp'
    let t := D.tangentSp hJ hU hR hcx hp hps
    let t' := D'.tangentSp hJ hU' hR' hcx' hp' hps'
    (∀ x, t.cread (s.addPt s' g) x = 0 → A (D.tangentJ hJ p x) = D'.tangentJ hJ p' (A x)) ∧
    ∃ K : s.Fin (s.addPt s' g) ≃ₗ[ℝ] s'.Fin (s.addPt' s' g),
      PreservesRay (s.finJ_sq _) (s'.finJ_sq _) K ∧
      ∀ x, t'.cread (s.addPt' s' g) (A x) = K (t.cread (s.addPt s' g) x) :=
  exists_stabilizationChange hg (D.tangentSp hJ hU hR hcx hp hps) (D'.tangentSp hJ hU' hR' hcx' hp' hps')
    (finite_range _) hM (D.dbarL_injective p) (D'.dbarL_injective p') hw hwd A fun x hx => by
      obtain ⟨ξ, h1, h2, h3⟩ := hA x hx
      refine ⟨ξ, ?_, IsInfinitesimalIso.defForm_eq h2, h3⟩
      rintro _ ⟨i, rfl⟩
      exact h1 i

end GoodData

end Change

end GWMemoir.General
