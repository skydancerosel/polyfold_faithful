import GWMemoir.General.SphereDegreeOneIndex
import GWMemoir.General.ConstantTransversalKernel

/-!
# The linearized operator at the maps of the class of the identity of the sphere is onto

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), §1.4, Theorem 1.12,
§4.2 and Theorem 4.6.

Let `u : S → S²` be a holomorphic map of the class `[id]` on a nodal surface of arithmetic genus `0`.  Then `u` maps one component of `S`
biholomorphically to `S²` and is constant on the other ones.  A section `η` in the kernel of the linearized Cauchy–Riemann operator `D_u`
is holomorphic, also at the nodal points.  On a component on which `u` is constant `η` is a holomorphic function, hence constant.  On the
main component it is a holomorphic vector field of the sphere, and it is `0` if it vanishes at three points.  As `η` has equal values at the
nodal pairs and `S` is connected after the identification of these pairs, the values at three points of the main component determine `η`.
So `dim ker D_u ≤ 6`, and the index of `D_u` is `2 c₁ + 2 = 6`; hence `D_u` is onto, and the evaluation of the kernel at the three points is
bijective.

## Main results

* **`holAtW_of_op_eq_zero`**: the kernel of `D_u` consists of holomorphic sections, for holomorphic maps between closed surfaces;
* `isDbar_zero_of_holAtW`: vector fields with holomorphic readings;
* **`sphere_field_eq_zero`**: a holomorphic vector field of `S²` with three zeros `e₀, e₁, e₂` is `0`;
* **`exists_points_determine_ker`**: three points of the main component determine the kernel;
* `index_linearizedCR_of_genus_zero`: the index is `6`;
* **`surjective_op_and_bijective_eval`**, **`GoodData.surjective_op_of_sphereClass`**: `D_u` is onto.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold

noncomputable section

namespace GWMemoir.General

open HolAtlas _root_.GWMemoir.P1soHolChart

/-! ## 1. The kernel consists of holomorphic sections -/

section Kernel

variable {m n : ℕ} {X : NodalSurface m} {Y : NodalSurface n} {u : X.S → Y.S}

/-- **The kernel of `D_u` consists of holomorphic sections**, for a holomorphic map `u : S → T`: the reading `dw(η)` in the coordinate
`w = ctr (u y)` of `T` is holomorphic near every point `y` of `S`, also at the nodal points. -/
theorem holAtW_of_op_eq_zero {A : HolAtlas (E := E2) X u} {δ : ℕ → ℝ} (h : IsCentre A δ) (hol : ∀ x, X.dbar Y.j u x = 0)
    (L : LocalAddition E2 Y.S) {v : h.sections 0} (hv : (linearizedCR Y.j L h.smooth).op h 0 v = 0) (y : X.S) :
    HolAtW (fun z => dC (ctr (u y)) (u z) (h.sec v z)) y := by
  set D := linearizedCR Y.j L h.smooth
  let O := pullOperatorSystem h.smooth hol L
  have h1 : D.toFun (h.sec v) = 0 := by rw [← D.op_spec h, hv, map_zero]
  let s : X.S → ℂ := fun z => (O.φ z).symm (h.sec v z)
  have hs : s ∈ O.𝔤.sec := O.mem_sec_of_smooth h.smooth (h.nonneg 0) (h.lt 0) (h.secClass_sec v) (by rw [h1]; exact IsSmoothForm.zero)
  have h2 : O.toSection s = h.sec v := funext fun z => (O.φ z).apply_symm_apply _
  have h3 : ∀ z ∉ nodalPts X, O.𝔤.dfun s z = 0 := fun z hz => by
    rw [← O.toFun_toSection h.smooth.continuous (hs.2 z) hz, h2]
    change (O.φ z).symm (D.toFun (h.sec v) z (ctrVec z)) = 0
    rw [h1]; exact map_zero _
  obtain ⟨f, hf, h4⟩ := hs.2 y
  have hsrc := h.smooth.continuous.continuousAt.eventually (eventually_mem_ctr (u y))
  have h5 : HolAtW f y := by
    refine holAtW_of_dbar_zero' (ctr_hol y) (mem_ctr y) hf ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [FrameSystem.dfun_eq hf h4, eventually_mem_ctr y, hsrc, eventually_not_nodal y] with z k1 k2 k3 k4 k5
    have k6 := k1 (O.notMem_T z)
    rw [h3 z (k4 k5)] at k6
    have k7 := (smul_eq_zero.1 k6.symm).resolve_left (cf_ne_zero k2)
    exact (mul_eq_zero.1 k7).resolve_left (inv_ne_zero (coDeriv_ne_zero (ctr_hol _) k3))
  refine h5.congr ?_
  filter_upwards [h4, hsrc] with z k1 k2
  have k3 : (h.sec v z : E2) = tanCoord (u z) (s z) := ((O.φ z).apply_symm_apply _).symm
  have k4 : s z = (coDeriv (ctr (u y)) (u z))⁻¹ * f z := k1 (O.notMem_T z)
  rw [k3, dC_tanCoord k2, k4, mul_inv_cancel_left₀ (coDeriv_ne_zero (ctr_hol _) k2)]

/-- **A vector field with holomorphic readings** is smooth and satisfies `∂̄V = 0`. -/
theorem isDbar_zero_of_holAtW {V : Y.S → E2} (h : ∀ y, HolAtW (fun z => dC (ctr y) z (V z)) y) :
    SmoothVectorField V ∧ IsDbar Y.j V (0 : Omega01 Y.j).val := by
  have h1 : ∀ y, ∀ᶠ z in 𝓝 y, z ∉ (tanSys Y).T → vfCoef V z = (tanSys Y).g y z (dC (ctr y) z (V z)) := fun y => by
    filter_upwards [eventually_mem_ctr y] with z hz _
    rw [dC_chart hz]
    change vfCoef V z = (coDeriv (ctr y) z)⁻¹ * (coDeriv (ctr y) z * vfCoef V z)
    rw [inv_mul_cancel_left₀ (coDeriv_ne_zero (ctr_hol y) hz)]
  have hs : vfCoef V ∈ (tanSys Y).sec := ⟨fun z hz => absurd hz (Finset.notMem_empty z), fun y => ⟨_, (h y).smoothNear, h1 y⟩⟩
  have hV : toVF (vfCoef V) = V := funext fun z => (ctr_holChart z).dCsymm_dC (mem_ctr z) _
  have hsm : SmoothVectorField V := hV ▸ smooth_toVF hs
  refine ⟨hsm, ?_⟩
  obtain ⟨B, hB⟩ := exists_isDbar Y.j hsm
  have h2 : formEquiv Y B = 0 := by
    rw [← D_vfCoef hsm hB]
    refine Subtype.ext (funext fun y => ?_)
    refine ((FrameSystem.dfun_eq (h y).smoothNear (h1 y)).self_of_nhds (Finset.notMem_empty y)).trans ?_
    have h3 : surfaceDbar (ctr y) (fun z => dC (ctr y) z (V z)) y = 0 := by
      rw [surfaceDbar, ctr_self]; exact dbarS_of_hol (h y)
    rw [h3, map_zero, smul_zero]; rfl
  rwa [(formEquiv Y).map_eq_zero_iff.1 h2] at hB

end Kernel

/-! ## 2. Vector fields of the sphere -/

/-- The sphere with the ordered marked points `e₀, e₁, e₂` is stable. -/
lemma isStable_ofOrdered_sphere3 : (MarkedSurface.ofOrdered sphere3).IsStable := by
  have : Finite (sphere3.Iso sphere3) := memoir_definition_1_3_sphere3
  refine Finite.of_injective (β := sphere3.Iso sphere3) (fun f => ⟨f.1.φ, f.1.holo, fun i => ?_, f.1.nodes⟩) fun f f' hf => ?_
  · have h : f.1.φ '' {sphere3.marked i} = {sphere3.marked i} := f.2 i
    exact h.subset ⟨_, rfl, rfl⟩
  · refine Subtype.ext (NodalSurface.Iso.ext fun x => ?_)
    exact congrArg (fun a : sphere3.Iso sphere3 => a.φ x) hf

/-- **A holomorphic vector field of `S²` which vanishes at `e₀, e₁, e₂` is `0`.** -/
theorem sphere_field_eq_zero {V : sphere3.S → E2} (h : ∀ y, HolAtW (X := sphere3) (fun z => dC (ctr y) z (V z)) y)
    (h0 : ∀ i, V (sphere3.marked i) = 0) : V = 0 := by
  obtain ⟨h1, h2⟩ := isDbar_zero_of_holAtW h
  refine MarkedSurface.dbar_injective_of_stable (α := MarkedSurface.ofOrdered sphere3) isStable_ofOrdered_sphere3 ⟨h1, fun x hx => ?_⟩ h2
  rcases hx with hx | ⟨p, hp, -⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [show x = sphere3.marked i from hi]; exact h0 i
  · exact absurd hp (notMem_empty p)

/-! ## 3. The kernel at a map of the class of the identity -/

section Sphere

variable {m : ℕ} {X : NodalSurface m} {u : X.S → S2}

/-- A property of the points of `S` which holds on the whole component of a point if it holds at the point, and which agrees at the nodal
pairs, holds everywhere if it holds at one point. -/
lemma forall_of_component_of_node {P : X.S → Prop} (hc : ∀ x, P x → ∀ y ∈ connectedComponent x, P y)
    (hn : ∀ x y, s(x, y) ∈ X.nodes → (P x ↔ P y)) {x₀ : X.S} (h0 : P x₀) (x : X.S) : P x := by
  have := X.connected
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  let R : X.S → X.S → Prop := fun x y => s(x, y) ∈ X.nodes
  let T : Set (Quot R) := {q | Quot.lift P (fun x y h => propext (hn x y h)) q}
  have h1 : IsOpen {x | P x} := isOpen_iff_mem_nhds.2 fun x hx =>
    mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent) (hc x hx)
  have h2 : IsOpen {x | P x}ᶜ := isOpen_iff_mem_nhds.2 fun x hx =>
    mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent) fun y hy hy' =>
      hx (hc y hy' x (by rw [← connectedComponent_eq hy]; exact mem_connectedComponent))
  have h3 : IsClopen T := ⟨⟨isQuotientMap_quot_mk.isOpen_preimage.1 h2⟩, isQuotientMap_quot_mk.isOpen_preimage.1 h1⟩
  have h4 : T = univ := h3.eq_univ ⟨Quot.mk R x₀, h0⟩
  exact (h4 ▸ mem_univ (Quot.mk R x) : Quot.mk R x ∈ T)

/-- **The kernel of `D_u` is determined by the values at three points**, for a holomorphic map `u : S → S²` of the class `[id]`: there are
points `p₀, p₁, p₂` of the main component with `u(p_i) = e_i`, and `η = 0` if `D_u η = 0` and `η(p_i) = 0`, `i = 0, 1, 2`. -/
theorem exists_points_determine_ker {A : HolAtlas (E := E2) X u} {δ : ℕ → ℝ} (h : IsCentre A δ) (hol : ∀ x, X.dbar jStd u x = 0)
    (hcl : P1soClass X u) (L : LocalAddition E2 S2) : ∃ p : Fin 3 → X.S, (∀ i, u (p i) = GWMemoir.pt i) ∧
      ∀ v : h.sections 0, (linearizedCR jStd L h.smooth).op h 0 v = 0 → (∀ i, (h.sec v (p i) : E2) = 0) → v = 0 := by
  obtain ⟨x₀, g, hg, hug, hconst⟩ := p1so_degree_one ⟨h.smooth, fun x => p1so_holo_of_dbar (hol x)⟩ hcl
  refine ⟨fun i => g (GWMemoir.pt i), fun i => hug _, fun v hv h0 => ?_⟩
  have hker := holAtW_of_op_eq_zero (Y := sphere3) h hol L hv
  have hinj : ∀ (q : S2), Injective (dC (ctr (X := sphere3) q) q) := fun q => (ctr_holChart (X := sphere3) q).dC_injective (mem_ctr (X := sphere3) q)
  -- the main component
  have hgh : ∀ y, sphere3.dbar X.j g y = 0 := fun y => by
    set T : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y with hT
    change (1 / 2 : ℝ) • (T + (X.j.J (g y)).comp (T.comp (jStdMap y))) = 0
    refine smul_eq_zero.2 (Or.inr ?_)
    ext1 w
    have h1 : T (jStdMap y w) = X.j.J (g y) (T w) := hg.holo y w
    change T w + X.j.J (g y) (T (jStdMap y w)) = 0
    rw [h1, target_sq, add_neg_cancel]
  have hV : (fun q => h.sec v (g q) : sphere3.S → E2) = 0 := by
    refine sphere_field_eq_zero (fun q => ?_) h0
    have h1 := HolAtW.comp_map (X := sphere3) (Y := X) (u := g) hg.smooth hgh (hker (g q))
    have h2 : (fun z : sphere3.S => dC (ctr (X := sphere3) (u (g q))) (u (g z)) (h.sec v (g z))) =
        fun z => dC (ctr (X := sphere3) q) z (h.sec v (g z)) := funext fun z =>
      congrArg₂ (fun a b => dC (ctr (X := sphere3) a) b (h.sec v (g z) : E2)) (hug q) (hug z)
    exact h2 ▸ h1
  have hmain : ∀ x ∈ connectedComponent x₀, (h.sec v x : E2) = 0 := fun x hx => by
    rw [← hg.range_eq] at hx
    obtain ⟨q, rfl⟩ := hx
    exact congrFun hV q
  -- the other components
  have hghost : ∀ x, (h.sec v x : E2) = 0 → ∀ y ∈ connectedComponent x, (h.sec v y : E2) = 0 := fun x hx y hy => by
    by_cases hc : connectedComponent x = connectedComponent x₀
    · exact hmain y (hc ▸ hy)
    have hu := hconst x hc
    have h1 := hol_const_on_component (X := X) (f := fun z => dC (ctr (X := sphere3) (u x)) (u z) (h.sec v z)) (p := x) (fun z hz => by
      refine ⟨ctr z, ctr_hol z, mem_ctr z, ?_⟩
      have h2 := hker z
      rw [hu z hz] at h2
      rw [ctr_self]; exact h2) y hy
    have h3 : dC (ctr (X := sphere3) (u x)) (u y) (h.sec v y) = 0 := h1.trans ((congrArg _ hx).trans (map_zero _))
    rw [hu y hy] at h3
    exact hinj (u x) (h3.trans (map_zero _).symm)
  refine h.sec_injective (funext fun x => ?_)
  rw [map_zero]
  exact forall_of_component_of_node (P := fun x => (h.sec v x : E2) = 0) hghost
    (fun x y hxy => by rw [h.isMatching_sec v x y hxy]) (hmain x₀ mem_connectedComponent) x

/-! ## 4. The index and the surjectivity -/

/-- **The index of `D_u` is `6`** for a map `u : S → S²` with `c₁([u]) = 2` on a surface of arithmetic genus `0`. -/
theorem index_linearizedCR_of_genus_zero {A : HolAtlas (E := E2) X u} {δ : ℕ → ℝ} (h : IsCentre A δ) (hg : X.arithGenus = 0)
    (hc : h.punctAdm.homologyClass = sphereClass) (L : LocalAddition E2 S2) : (linearizedCR jStd L h.smooth).index h = 6 := by
  have h1 := (classicalIndexFormula (E := E2) (Q := S2)).linearizedCR jStd L h
  rw [hc, hg, chernNumber_sphereClass, finrank_euclideanSpace_fin] at h1
  have h2 : ((linearizedCR jStd L h.smooth).index h : ℝ) = 6 := by rw [h1]; norm_num
  exact_mod_cast h2

/-- **`D_u` is onto** for a holomorphic map `u : S → S²` of the class `[id]` on a nodal surface of arithmetic genus `0`, and there are points
`p₀, p₁, p₂` with `u(p_i) = e_i` at which the evaluation `ker D_u → ⊕ T_{e_i} S²` is bijective. -/
theorem surjective_op_and_bijective_eval {A : HolAtlas (E := E2) X u} {δ : ℕ → ℝ} (h : IsCentre A δ) (hol : ∀ x, X.dbar jStd u x = 0)
    (hcl : P1soClass X u) (hg : X.arithGenus = 0) (hc : h.punctAdm.homologyClass = sphereClass) (L : LocalAddition E2 S2) :
    Surjective ((linearizedCR jStd L h.smooth).op h 0) ∧ ∃ p : Fin 3 → X.S, (∀ i, u (p i) = GWMemoir.pt i) ∧
      Bijective fun (v : LinearMap.ker ((linearizedCR jStd L h.smooth).op h 0 : h.sections 0 →ₗ[ℝ] h.forms (ComplexAlong.of jStd h.smooth) 0)) (i : Fin 3) =>
        (h.sec v.1 (p i) : E2) := by
  obtain ⟨p, hp, hker⟩ := exists_points_determine_ker h hol hcl L
  let ev : h.sections 0 →ₗ[ℝ] (Fin 3 → E2) := LinearMap.pi fun i => (LinearMap.proj (p i)).comp h.sec
  let W : (Fin 3 → E2) ≃ₗ[ℝ] PiLp 2 fun _ : Fin 3 => E2 := (WithLp.linearEquiv 2 ℝ (Fin 3 → E2)).symm
  have hf := Polyfold.IsFredholm.hasFiniteIndex (((linearizedCR jStd L h.smooth).isScFredholm_and_index h).2.1 0).1
  have hi : linIndex ((linearizedCR jStd L h.smooth).op h 0 : h.sections 0 →ₗ[ℝ] h.forms (ComplexAlong.of jStd h.smooth) 0) = finrank ℝ (PiLp 2 fun _ : Fin 3 => E2) := by
    refine (index_linearizedCR_of_genus_zero h hg hc L).trans ?_
    rw [← W.finrank_eq, Module.finrank_pi_fintype]; simp
  obtain ⟨h1, h2⟩ := surjective_and_bijective_of_index hf hi (W.toLinearMap ∘ₗ ev) fun v hv hv' =>
    hker v hv fun i => congrFun (W.map_eq_zero_iff.1 hv') i
  exact ⟨h1, p, hp, (W.bijective.of_comp_iff' _).1 h2⟩

end Sphere

/-- **`D_u` is onto at the centre of good data** at a holomorphic stable map of genus `0` with three marked points of the class `[id]`, with or
without nodes. -/
theorem GoodData.surjective_op_of_sphereClass {δ : ℕ → ℝ} {α : StableMap omS2 3 3 (δ 0)} (D : GoodData α) {h0 : 0 < δ 0}
    {h1 : δ 0 < 2 * Real.pi} (hu : α.IsHolomorphic jStd) (hα : HasInvariants h0 h1 0 sphereClass α) :
    Surjective ((linearizedCR jStd D.L D.centre.smooth).op D.centre 0) :=
  (surjective_op_and_bijective_eval D.centre hu (p1soSol_of_hasInvariants h0 h1 hu hα).cls hα.1 hα.2 D.L).1

end GWMemoir.General
