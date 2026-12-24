import GWMemoir.G2E3
import GWMemoir.G2B7

/-!
# The solution set of `∂̄_J` on the null-homotopic stable maps of genus `1` into `E / Λ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 (p. 8) and
Theorem 1.12 (p. 9: Gromov compactness), read through the 2021 book, Definition 16.6.2, for the
family of `GWMemoir.G2E2` and the constant complex structure `J₀` on `E / Λ`.

* `g2e_const_of_CR_off`, `g2e_const_off_two`: a continuous map `S² → E` which is holomorphic off
  two points is constant (removable singularity, Liouville).
* **`g2e_hol_iff`**: a stable map in `g1yfOb` is `J₀`-holomorphic exactly when it is constant.
* **`g2eSol`**: the set of the classes of the `J`-holomorphic objects.
* `g2e_continuous_chart`: `q ↦ |Φ_i(q)|` is continuous into the natural topology of `|C|`.
* **`g2e_solutionSet`**, **`g2e_compact_iff`**: for a family with `G2cData`, local
  representatives with `G2cSec` which vanish only at `J`-holomorphic objects: the solution set of
  `∂̄_J` is `g2eSol`, and `G2cCompact` is the compactness of `g2eSol` in the natural topology.
* `G2eInvariant`, **`g2eFam_theorem_1_12`**: Theorem 1.12 for a family with `P1ChartGood`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev Polyfold.PolyfoldClass
  Polyfold.StrongPolyfoldBundle Polyfold.GroupoidalCategory.BasicConstruction
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Continuous maps `S² → E` which are holomorphic off two points -/

section Two

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A continuous bounded map `f : ℂ → E` which is differentiable with `df(i v) = J₀ df(v)` off
one point is constant** (removable singularity and Liouville). -/
theorem g2e_const_of_CR_off {f : ℂ → E} (hc : Continuous f) {z₀ : ℂ}
    (hf : ∀ z, z ≠ z₀ → DifferentiableAt ℝ f z) (J₀ : E →L[ℝ] E) (hJ : ∀ w, J₀ (J₀ w) = -w)
    (hCR : ∀ z, z ≠ z₀ → ∀ v, fderiv ℝ f z (Complex.I * v) = J₀ (fderiv ℝ f z v))
    (hb : Bornology.IsBounded (range f)) (z w : ℂ) : f z = f w := by
  refine ext_inner_left ℝ fun e => ?_
  let lam : E →L[ℝ] ℝ := innerSL ℝ e
  let T : E →L[ℝ] ℂ := Complex.ofRealCLM.comp lam -
    Complex.I • (Complex.ofRealCLM.comp (lam.comp J₀))
  have hT : ∀ x, T x = (lam x : ℂ) - Complex.I * (lam (J₀ x) : ℂ) := fun x => rfl
  have hTJ : ∀ x, T (J₀ x) = Complex.I * T x := fun x => by
    rw [hT, hT, hJ, map_neg, mul_sub, ← mul_assoc, Complex.I_mul_I]
    push_cast
    ring
  have hd : ∀ z, z ≠ z₀ → DifferentiableAt ℂ (T ∘ f) z := fun z hz => by
    have h1 : HasFDerivAt (T ∘ f) (T.comp (fderiv ℝ f z)) z :=
      T.hasFDerivAt.comp z (hf z hz).hasFDerivAt
    refine (differentiableAt_iff_restrictScalars ℝ h1.differentiableAt).2 ?_
    refine ⟨ContinuousLinearMap.toSpanSingleton ℂ (T (fderiv ℝ f z 1)), ?_⟩
    rw [h1.fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    change v • T (fderiv ℝ f z 1) = T (fderiv ℝ f z v)
    have hv : v = v.re • (1 : ℂ) + v.im • (Complex.I * 1) := by
      apply Complex.ext <;> simp
    conv_rhs => rw [hv, map_add, map_smul, map_smul, hCR z hz, map_add, map_smul, map_smul, hTJ]
    conv_lhs => rw [hv]
    simp only [Complex.real_smul, smul_eq_mul]
    ring
  have hD : Differentiable ℂ (T ∘ f) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := z₀) univ_mem).1
      ⟨fun z hz => (hd z hz.2).differentiableWithinAt, (T.continuous.comp hc).continuousAt⟩
  have hB : Bornology.IsBounded (range (T ∘ f)) := by
    rw [range_comp]
    exact T.lipschitz.isBounded_image hb
  have h := congrArg Complex.re (hD.apply_eq_apply_of_bounded hB z w)
  have hre : ∀ x, (T x).re = lam x := fun x => by rw [hT]; simp
  rw [comp_apply, comp_apply, hre, hre] at h
  exact h

/-- The complement of `e₂` is dense in `S²`. -/
lemma g2e_dense : Dense {y : S2 | y ≠ pt 2} := by
  have : Nontrivial S2 := ⟨⟨pt 0, pt 2, pt0_ne_pt2⟩⟩
  exact dense_compl_singleton _

/-- **A continuous `η : S² → E`, differentiable with `dη ∘ j = J₀ ∘ dη` off `e₂` and one more
point, is constant.** -/
theorem g2e_const_off_two {η : S2 → E} (hc : Continuous η) {p : S2}
    (hmd : ∀ y, y ≠ pt 2 → y ≠ p → MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η y) (J₀ : E →L[ℝ] E)
    (hJ : ∀ w, J₀ (J₀ w) = -w)
    (hh : ∀ y, y ≠ pt 2 → y ≠ p → ∀ w, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η y (jStdMap y w) =
      J₀ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η y w)) (y y' : S2) : η y = η y' := by
  set f : ℂ → E := fun z => η (sig.symm z)
  have hne : ∀ z, sig.symm z ≠ pt 2 := fun z => (mem_sig_source_iff _).1 (sig_symm_mem z)
  have hne' : ∀ z, z ≠ sig p → sig.symm z ≠ p := fun z hz h => hz (by rw [← h, sig_sig_symm])
  have hτ := fun z => mdifferentiable_holChart_symm 1 (by norm_num) z
  have hfm : ∀ z, z ≠ sig p → MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z := fun z hz =>
    (hmd _ (hne z) (hne' z hz)).comp z (hτ z)
  have hmf : ∀ z, z ≠ sig p → ∀ v,
      fderiv ℝ f z v = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η (sig.symm z) (Dtau z v) := by
    intro z hz v
    have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η (sig.symm z)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) sig.symm z) :=
      mfderiv_comp z (hmd _ (hne z) (hne' z hz)) (hτ z)
    rw [mfderiv_eq_fderiv] at h
    exact congrArg (fun T => T v) h
  have hfc : Continuous f :=
    hc.comp (continuous_iff_continuousAt.2 fun z => (hτ z).continuousAt)
  have key : ∀ z w, f z = f w := g2e_const_of_CR_off hfc
    (fun z hz => mdifferentiableAt_iff_differentiableAt.1 (hfm z hz)) J₀ hJ
    (fun z hz v => by
      rw [hmf z hz, hmf z hz, Dtau_I]; exact hh _ (hne z) (hne' z hz) _)
    ((isCompact_range hc).isBounded.subset (range_comp_subset_range _ _))
  have hd : Dense {y : S2 | y ≠ pt 2} := g2e_dense
  have hall : ∀ y, η y = f 0 := fun y =>
    congrFun (hc.ext_on hd continuous_const fun y hy => by
      rw [← sig.left_inv ((mem_sig_source_iff y).2 hy)]
      exact key _ _) y
  rw [hall y, hall y']

end Two

/-! ## 2. Holomorphic objects are constant -/

section Hol

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)} {d : ℝ}

/-- **A null-homotopic `J₀`-holomorphic map on the nodal sphere is constant**: its lift to `E` is
continuous on `S²` and holomorphic off the two nodal points. -/
theorem g2e_const_sphere (hd : 0 ≤ d) {α : StableMap (torusOmega L J₀ hsq hskew) 1 3 d}
    (g : sphereNode.Iso α.dom) (hα : G1ydNull L α.dom α.u)
    (h : α.IsHolomorphic (torusJ L J₀ hsq)) : ∃ x, α.u = fun _ => x := by
  obtain ⟨α', rfl⟩ := g1yd_exists_pull hd α hα
  have hJ := g2b_sq' hsq
  have hreg : ∀ y : S2, y ≠ pt 2 → y ≠ -pt 2 →
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) α'.u (g.φ y) := fun y h1 h2 => by
    refine (gwIsoG_contMDiffAt α'.continuous ((g1yd_flat_isHlocNear_iff α'.dom α'.continuous _).1
      (α'.regular _ (g1yd_not_node_comp g (x := y) fun p hp => ?_)))).mdifferentiableAt (by simp)
    obtain rfl : p = (s(pt 2, -pt 2) : Sym2 S2) := hp
    exact fun h => (Sym2.mem_iff.1 h).elim h1 h2
  have h0 : ∀ y, sphereNode.dbar (torusJ L J₀ hsq) (torusPi L ∘ (α'.u ∘ g.φ)) y = 0 := fun y => by
    refine (congrFun (g.pullbackForm_dbar (torusJ L J₀ hsq) (torusPi L ∘ α'.u)) y).symm.trans ?_
    exact (congrArg (fun T => ContinuousLinearMap.comp T _) (h (g.φ y))).trans
      (ContinuousLinearMap.zero_comp _)
  have hFc : Continuous (α'.u ∘ g.φ) := α'.continuous.comp g.φ.continuous
  have hhol : ∀ (y : sphereNode.S) w,
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (α'.u ∘ g.φ) y (sphereNode.j.J y w) =
        J₀ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (α'.u ∘ g.φ) y w) := fun y w => by
    set D : E2 →L[ℝ] E := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (α'.u ∘ g.φ) y with hD
    have h1 := DFunLike.congr_fun (h0 y) w
    have e := g1yd_mfderiv_comp L sphereNode hFc y
    have h' : (1 / 2 : ℝ) • (D w + J₀ (D (sphereNode.j.J y w))) = 0 := by
      rw [hD, ← e]; exact h1
    have h2 : D w + J₀ (D (sphereNode.j.J y w)) = 0 :=
      (smul_eq_zero.1 h').resolve_left (by norm_num)
    have h3 := congrArg J₀ h2
    rw [map_add, hJ, map_zero, add_comm] at h3
    exact neg_add_eq_zero.1 h3
  have hgd : ∀ y : sphereNode.S, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.φ y := fun y =>
    g.mdifferentiableAt y
  have key := g2e_const_off_two (η := α'.u ∘ g.φ) (p := -pt 2)
    (α'.continuous.comp g.φ.continuous) (fun y h1 h2 => (hreg y h1 h2).comp y (hgd y)) J₀ hJ
    (fun y _ _ w => hhol y w)
  refine ⟨torusPi L (α'.u (g.φ (pt 0))), funext fun x => congrArg (torusPi L) ?_⟩
  have := key (g.φ.symm x) (pt 0)
  change α'.u (g.φ (g.φ.symm x)) = _ at this
  rwa [g.φ.apply_symm_apply] at this

/-- **An object of `Ob` is `J₀`-holomorphic exactly when its map is constant.** -/
theorem g2e_hol_iff (hd : 0 ≤ d) {α : StableMap (torusOmega L J₀ hsq hskew) 1 3 d}
    (hα : α ∈ g1yfOb L hsq hskew d) :
    α.IsHolomorphic (torusJ L J₀ hsq) ↔ ∃ x, α.u = fun _ => x := by
  refine ⟨fun h => ?_, fun ⟨x, hx⟩ y => ?_⟩
  · rcases hα.2 with ⟨⟨g⟩⟩ | ⟨τ, ⟨g⟩⟩
    · exact g2e_const_sphere hd g hα.1 h
    · obtain ⟨f, hf, ⟨e⟩⟩ := g1ye_exists_iso_of_nullhomotopic (L := L) (hsq := hsq)
        (hskew := hskew) (d := d) g.symm
        ((g1ydNull_iff_nullhomotopic (image_eq_empty.1 g.symm.nodes) α.continuous).1 hα.1)
      have h1 := (g2b_map_isHolomorphic_iff L hsq hskew d τ hf).1 ((e.isHolomorphic_iff _).1 h)
      refine ⟨torusPi L (f 0), funext fun x => ?_⟩
      exact (e.comm x).symm.trans (congrArg (torusPi L) (h1 _ _))
  · change α.dom.dbar (torusJ L J₀ hsq) α.u y = 0
    rw [hx]
    exact α.dom.dbar_const (torusJ L J₀ hsq) x y

end Hol

/-! ## 3. The solution set of a family -/

section Sol

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ}

/-- **The classes of the `J`-holomorphic objects.** -/
def g2eSol {C : GroupoidalCategory.{1}} (Lb : StableMapLabel om m k δ C)
    (J : AlmostComplexStructure E Q) : Set C.toGroupoidStr.OrbitSpace :=
  C.toGroupoidStr.π '' {α | (Lb.obj α).IsHolomorphic J}

variable {J : AlmostComplexStructure E Q}
variable {C : GroupoidalCategory.{1}} {κ : Type} [Countable κ] {Φ : κ → C.Uniformizer}
  [∀ i, Nonempty (Φ i).O] {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
  [T2Space Λ] {I : G1ycInv Φ Λ}

/-- **`q ↦ |Φ_i(q)|` is continuous** into the natural topology of `|C|`. -/
theorem g2e_continuous_chart (H : G1ycData Φ I) (i : κ) :
    Continuous (Y := (g2cGCT H).toGroupoidStr.OrbitSpace) fun q : (Φ i).O =>
      C.toGroupoidStr.π ((Φ i).obj q) :=
  (toLocalUniformizer (g2cHm H)
    (g2c_mem_F Φ i (Classical.arbitrary _))).isOpenEmbedding_orbitMap.continuous.comp
      (continuous_quot_mk (X := (Φ i).O))

variable {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)] {D : ∀ i, GwIsoBunData (Φ i) (F i)} {T : G2cCocycle D}
  (hH : G2cData I T)
  {Lb : StableMapLabel om m k δ C} {g : ∀ i q, (D i).rep.L q} (hs : G2cSec Lb J T g)
  (hz : ∀ i q, g i q = 0 → (Lb.obj ((Φ i).obj q)).IsHolomorphic J)
  (k' : ℕ) (δ' : ℝ)

include hs hz in
/-- **The zeros of the global vectors `f(α)` are the `J`-holomorphic objects.** -/
theorem g2e_F_zero_iff (α : C.Obj) :
    g2cF (g2cLU_cov hH.base) (D := g2cD hH.base D) (fun i => g i.1) α = 0 ↔
      (Lb.obj α).IsHolomorphic J := by
  constructor
  · intro h
    have h1 := funext (hz _ _ h)
    exact fun x => congrFun ((g2c_dbar_zero_iff Lb J (g2cPsi (g2cLU_cov hH.base) α)
      (g2cPsi_src (g2cLU_cov hH.base) α) (g2cPsi_tgt (g2cLU_cov hH.base) α)).2 h1) x
  · exact fun h => g2cF_zero0 (g2cLU_cov hH.base) (g2cT hH.base T) (hs.comap Subtype.val) α
      (funext h)

include hz in
/-- **The solution set of `∂̄_J` is the set of classes of the `J`-holomorphic objects** (memoir
Theorem 1.11, p. 8; 2021 Definition 16.6.2). -/
theorem g2e_solutionSet (hcr : G2cCRProps (g2cBdlF hH) (g2c_339 hH) (g2cRepOf hH hs k' δ')
      (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH)) :
    (g2cSecOf hH hs k' δ' hcr).1.solutionSet = g2eSol Lb J := by
  refine (solutionSet_fredholmSectionOfFunctor
    (g2cStructure (g2cS_isZhou hH.base) (g2cS_isEffective hH.base) (g2cBdlF hH) (g2c_339 hH)
      (g2cBdlC hH)) rfl _ (g2cDbar_mem_fredholm hcr)).trans ?_
  have hx := fun x => (modelSection_eq_fiberZero_iff (ofProposition_3_39 (g2cBdlF hH) (g2c_339 hH))
    (g2cBdlC hH).Ψ ((g2cRepOf hH hs k' δ').dbar (g2cRepOf_dbarInDom hH hs k' δ')) x).trans
      ((Eq.congr_left (g2cFibRep_dbar (g2cLU_cov hH.base) (g2cT hH.base T) (g2cS hH.base)
        (g2cLU_mem' hH.base) (g2c_trans hH) (hs.comap Subtype.val) k' δ' _)).trans
          (g2e_F_zero_iff hH hs hz _))
  ext z
  constructor
  · rintro ⟨x, h, rfl⟩
    exact ⟨_, (hx x).1 h, rfl⟩
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨i, q, hq⟩ := g2cLU_cov hH.base α
    have hα' : (Lb.obj ((Φ i.1).obj q)).IsHolomorphic J := by
      obtain ⟨φ, h1, h2⟩ := hq
      exact fun x => congrFun ((g2c_dbar_zero_iff Lb J φ h1 h2).1 (funext hα)) x
    exact ⟨⟨ULift.up i, q⟩, (hx ⟨ULift.up i, q⟩).2 hα',
      ((GroupoidStr.π_eq_π_iff C.toGroupoidStr).2 hq).symm⟩

include hz in
/-- **Gromov compactness for the family**: the property `G2cCompact` of Theorem 1.12 is the
compactness of `g2eSol` in the natural topology of `|C|`. -/
theorem g2e_compact_iff (hcr : G2cCRProps (g2cBdlF hH) (g2c_339 hH) (g2cRepOf hH hs k' δ')
      (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH)) :
    G2cCompact (g2cS_isZhou hH.base) (g2cS_isEffective hH.base) (g2cBdlF hH) (g2c_339 hH)
        (g2cRepOf hH hs k' δ') (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH) hcr ↔
      IsCompact (X := (g2cGCT hH.base).toGroupoidStr.OrbitSpace) (g2eSol Lb J) := by
  have h := g2e_solutionSet hH hs hz k' δ' hcr
  unfold G2cCompact ScSection.HasCompactSolutionSet
  exact Eq.to_iff (congrArg (IsCompact (X := (g2cGCT hH.base).toGroupoidStr.OrbitSpace)) h)

variable (hcr : G2cCRProps (g2cBdlF hH) (g2c_339 hH) (g2cRepOf hH hs k' δ')
      (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH))

/-- **The conclusion of Theorem 1.12** (memoir p. 9; 2021 Theorem 16.6.6) for `∂̄_J`, an orientation
`o` and an sc-smooth map `ev` on `Z`: admissible perturbations of `∂̄_J` exist, and the integral of
`ev^* τ` over the perturbed solution set is the same for any two of them and depends only on the
class of the closed form `τ`. -/
def G2eInvariant (m' : ℕ) (o : OrientationRep (g2cSecOf hH hs k' δ' hcr)) {W : Type 1}
    [TopologicalSpace W] {d : PolyfoldClass W} (ev : ScMap (g2eBun hH).polyfold d) : Prop :=
  ∃ (n : (g2cBdl hH).groupoid.OrbitSpace → ℝ)
    (U' : Set (g2cGCT hH.base).toGroupoidStr.OrbitSpace),
    (g2cSecOf hH hs k' δ' hcr).1.ControlsCompactness n U' ∧
    (∃ P : OrientedPerturbation (g2cSecOf hH hs k' δ' hcr).1 m', P.IsAdmissible n U' ∧
      IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P) ∧
    ∀ P₀ P₁ : OrientedPerturbation (g2cSecOf hH hs k' δ' hcr).1 m', P₀.IsAdmissible n U' →
      IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P₀ →
      P₁.IsAdmissible n U' →
      IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P₁ →
      ∀ τ : ScForm d (m' + 1), ScForm.d τ = 0 → ∀ η : ScForm d m',
        P₀.integral (ScMap.pullback ev (m' + 1) (τ + ScForm.d η)) =
          P₁.integral (ScMap.pullback ev (m' + 1) τ)

/-- **Memoir Theorem 1.12 for a family** whose charts have `P1ChartGood`: the bump functions and
`∂Z = ∅` are supplied; the inputs are compactness, the orientation with its index, and `ev`. -/
theorem g2eFam_theorem_1_12 (hgood : ∀ i, P1ChartGood (Φ i).P)
    (hcs : G2cCompact (g2cS_isZhou hH.base) (g2cS_isEffective hH.base) (g2cBdlF hH) (g2c_339 hH)
      (g2cRepOf hH hs k' δ') (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH) hcr)
    {m' : ℕ} (o : OrientationRep (g2cSecOf hH hs k' δ' hcr))
    (ho : o.a = g2cRep (g2cS_isZhou hH.base) (g2cS_isEffective hH.base) (g2cBdlF hH) (g2c_339 hH)
      (g2cRepOf hH hs k' δ') (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH) hcr)
    (hidx : G2cIndex o (m' + 1)) {W : Type 1} [TopologicalSpace W] {d : PolyfoldClass W}
    (ev : ScMap (g2eBun hH).polyfold d) : G2eInvariant hH hs k' δ' hcr m' o ev :=
  g2cCR_theorem_1_12 hcr (g2eFam_bump hH hgood) (g2eFam_boundary hH hgood) hcs o ho hidx ev

end Sol

end GWMemoir
