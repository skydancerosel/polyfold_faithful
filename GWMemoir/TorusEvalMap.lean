import GWMemoir.TorusInputs
import GWMemoir.Evaluation
import GWMemoir.NcAnyLocEmbed
import GWMemoir.ChartChangeDensity

/-!
# The evaluation at the marked points on `Z_{0,3}(T^{2n})`: the map on the uniformizer

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9): the
evaluation maps `ev_i(S, j, M, D, u) = u(z_i)`, for the flat torus `T^{2n} = E/Λ` of
`GWMemoir.TorusTarget`, read through the uniformizer `Ψ([ξ]) = π ∘ ξ` on `E₀ / Λ'` of
`GWMemoir.TorusBase` (2021 Chapter 9, the descended M-polyfold).

* `TorusLattice.isClosed_Λ`, the instance `T2Space (TorusQ L)`;
  `TorusLattice.Cocompact.compactSpace` and the instance `CompactSpace (TorusQ L)` under
  `Fact L.Cocompact`.
* `torusEta_add`, `torusEta_smul`: `x ↦ ξ_x` is linear; **`norm_torusEta_le`**: the sup bound
  `‖ξ_x(z)‖ ≤ K ‖x‖` on `sphere3` (every point lies in the core of a disc chart, where the
  Sobolev embedding `H³ ⊂ C⁰` of the disc block applies; the coordinate changes of the constant
  map are the identity).
* `etaEv z : E₀ →L[ℝ] E`, `x ↦ ξ_x(z)`.
* `torusEvE`, **`torusEvE_isScSmoothMap`**: `x ↦ (π ξ_x(z_1), π ξ_x(z_2), π ξ_x(z_3))` is sc-smooth
  from `E₀` into `Q³`: in the chart of `Q³` at the image of `x₀` it reads the affine map
  `x ↦ (ξ_x(z_i) + c_i)_i` on a neighbourhood of `x₀`, which is `C^∞` into a finite-dimensional
  space (2021 Corollary 1.2.5).
* `MPolyfold.isScSmoothMap_descend_of_comp`: a map on a descended M-polyfold is sc-smooth when
  its composition with the descent map is (`isLocalScDiffeo_descend`).
* **`torusEvX_isScSmoothMap`**: the evaluation on `O = E₀ / Λ'` is sc-smooth.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold

/-! ### 1. The target `T^{2n}` is Hausdorff, and compact for cocompact `Λ` -/

section Target

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E)

/-- `Λ` is closed (its nonzero vectors have norm at least `1`). -/
theorem TorusLattice.isClosed_Λ : IsClosed (L.Λ : Set E) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨v, hv, hxv⟩ := Metric.mem_closure_iff.1 hx (1 / 2) (by norm_num)
  by_contra hxn
  have hne : x ≠ v := fun h => hxn (h ▸ hv)
  have hd : 0 < dist x v := dist_pos.2 hne
  obtain ⟨w, hw, hxw⟩ := Metric.mem_closure_iff.1 hx (dist x v) hd
  have hvw : v - w ∈ L.Λ := sub_mem hv hw
  have hlt : ‖v - w‖ < 1 := by
    rw [← dist_eq_norm]
    calc dist v w ≤ dist v x + dist x w := dist_triangle _ _ _
      _ < 1 / 2 + 1 / 2 := by rw [dist_comm]; exact add_lt_add hxv (lt_of_lt_of_le hxw hxv.le)
      _ = 1 := by norm_num
  have hvw0 : v - w = 0 := by
    by_contra h
    exact absurd (L.sep _ hvw h) (not_le.2 hlt)
  rw [sub_eq_zero] at hvw0
  rw [hvw0] at hxw
  exact lt_irrefl _ hxw

/-- **`T^{2n} = E/Λ` is Hausdorff** (`Λ` is closed). -/
instance torusQ_t2Space : T2Space (TorusQ L) :=
  haveI : IsClosed (L.Λ : Set E) := L.isClosed_Λ
  inferInstanceAs (T2Space (E ⧸ L.Λ))

variable {L} in
/-- **`T^{2n}` is compact for cocompact `Λ`**: it is the image of a compact `K` with `K + Λ = E`. -/
theorem TorusLattice.Cocompact.compactSpace (hL : L.Cocompact) : CompactSpace (TorusQ L) := by
  obtain ⟨K, hK, hKΛ⟩ := hL
  have himg : torusPi L '' K = univ := eq_univ_of_forall fun x => by
    obtain ⟨v, rfl⟩ := torus_pi_surjective L x
    obtain ⟨w, hw, hvw⟩ := hKΛ v
    refine ⟨w, hw, ?_⟩
    have h := (torus_pi_eq_zero_iff L (v - w)).2 hvw
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  exact ⟨himg ▸ hK.image (torus_continuous_pi L)⟩

/-- `T^{2n}` is compact when `Λ` is cocompact (as a `Fact`). -/
instance torusQ_compactSpace [Fact L.Cocompact] : CompactSpace (TorusQ L) :=
  (Fact.out : L.Cocompact).compactSpace

end Target

/-! ### 2. The evaluation `x ↦ ξ_x(z)` is continuous and linear -/

section Eta

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  {A : SectionAtlas (E := E) sphere3 (fun _ => q)} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
  {hmono : StrictMono δ}

/-- `ξ_{x+y} = ξ_x + ξ_y`. -/
lemma torusEta_add (x y : (secSc A δ h0 hmono) 0) :
    torusEta (x + y) = torusEta x + torusEta y :=
  eq_of_isRep rfl (fun _ => rfl) (torusEta_spec _).1
    ((torusEta_spec x).1.add (torusEta_spec y).1) (torusEta_spec _).2.1
    ((torusEta_spec x).2.1.add (torusEta_spec y).2.1)

/-- `ξ_{c x} = c ξ_x`. -/
lemma torusEta_smul (c : ℝ) (x : (secSc A δ h0 hmono) 0) :
    torusEta (c • x) = c • torusEta x :=
  eq_of_isRep rfl (fun _ => rfl) (torusEta_spec _).1 ((torusEta_spec x).1.smul c)
    (torusEta_spec _).2.1 ((torusEta_spec x).2.1.smul c)

/-- **The sup bound** `‖ξ_x(z)‖ ≤ K ‖x‖` (memoir p. 66, the embedding `H³ ⊂ C⁰` on the discs):
`z` lies in the core of a disc chart `j` (`sphere3` has no nodes), where the coordinates of
`ξ_x(z)` are the values of the continuous representatives of the disc blocks of `x`. -/
theorem norm_torusEta_le (x : (secSc A δ h0 hmono) 0) (z : sphere3.S) :
    ‖torusEta x z‖ ≤ ncLocK E * ‖x‖ := by
  have hc := (torusEta_spec x).1
  have hr := (torusEta_spec x).2.1
  rcases A.cover z with ⟨j, p, hp, rfl⟩ | ⟨j, -⟩
  swap
  · exact (isEmpty_neck_of_nodes_empty rfl A).elim j
  have hpD : p ∈ discD := mem_discD_of_core hp
  have hk : ∀ k, |crd k (torusEta x (sphere3.discPt (A.center j) (A.ε j) p))| ≤ 3 * ‖x‖ := by
    intro k
    have h1 := abs_le_of_ae_eq_three (discBlock x.1 j k) isOpen_discD discD_sub
      (continuousOn_discRep A continuous_const hc j k) (hr.1 j k) p hpD
    rw [discRep_const (fun _ => rfl), discCut_eq_one hp, one_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact (norm_le_pi_norm (x.1.1) (j, k)).trans (norm_fst_le x.1)
  refine (ncLoc_norm_le_crd _).trans ?_
  rw [ncLocK, mul_comm 3, mul_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_comm (‖Module.finBasis ℝ E k‖)]
  exact mul_le_mul_of_nonneg_right ((hk k).trans (le_of_eq (by ring))) (norm_nonneg _)

variable (A δ h0 hmono) in
/-- **The evaluation at `z`**, `x ↦ ξ_x(z)`, as a continuous linear map `E₀ → E`. -/
def etaEv (z : sphere3.S) : (secSc A δ h0 hmono) 0 →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun x => torusEta x z
      map_add' := fun x y => by rw [torusEta_add]; rfl
      map_smul' := fun c x => by rw [torusEta_smul]; rfl }
    (ncLocK E) fun x => norm_torusEta_le x z

@[simp] lemma etaEv_apply (z : sphere3.S) (x : (secSc A δ h0 hmono) 0) :
    etaEv A δ h0 hmono z x = torusEta x z := rfl

end Eta

/-! ### 3. Sc-smooth maps on a descended M-polyfold -/

section Descend

universe u v w

variable {A : Type u} [TopologicalSpace A] [T2Space A] [ParacompactSpace A] {PA : MPolyfold A}
  {Z : Type v} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {p : A → Z}
  {Y : Type w} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {PY : MPolyfold Y}

/-- **A map on the descended M-polyfold is sc-smooth when its composition with the descent map
is** (2021 Chapter 9: `p` is a local sc-diffeomorphism onto the descended structure, so near
`p(a)` the map is `(f ∘ p) ∘ (p|U)⁻¹`). -/
theorem MPolyfold.isScSmoothMap_descend_of_comp (hd : PA.IsDescentMap p) {f : Z → Y}
    (hg : PA.IsScSmoothMap PY (f ∘ p)) : (MPolyfold.descend hd).IsScSmoothMap PY f := by
  refine MPolyfold.IsScSmoothOn.of_locally isOpen_univ fun z _ => ?_
  obtain ⟨a, rfl⟩ := hd.surjective z
  obtain ⟨U, V, inv, ha, hdf⟩ := MPolyfold.isLocalScDiffeo_descend hd a
  refine ⟨V, hdf.isOpen_target, hdf.mapsTo ha, subset_univ _, ?_⟩
  refine (MPolyfold.IsScSmoothOn.comp hg hdf.isScSmoothOn_inv (mapsTo_univ _ _)).congr
    fun y hy => ?_
  change f (p (inv y)) = f y
  rw [hdf.right_inv y hy]

end Descend

/-! ### 4. The evaluation on `E₀` and on `E₀ / Λ'` -/

section Eval

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) [CompactSpace (TorusQ L)]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- **The evaluation on `E₀`**: `x ↦ (π ξ_x(z_1), π ξ_x(z_2), π ξ_x(z_3)) ∈ Q³`. -/
def torusEvE (a : TorusE A δ h0 hmono) : ULift.{1} (Fin 3 → TorusQ L) :=
  ULift.up fun i => torusPi L (torusEta a.down.1 (sphere3.marked i))

/-- The chart of `Q³` at `(π w_i)_i` reads `(π v_i)_i` as `(v_i + c_i)_i` when
`‖v_i - w_i‖ < 1/4`. -/
lemma torus_pow_chart_near {w v : Fin 3 → E} (hv : ∀ i, ‖v i - w i‖ < 1 / 4) :
    (fun i => torusPi L (v i)) ∈
        (chartAt (ModelPi fun _ : Fin 3 => E) (fun i => torusPi L (w i))).source ∧
      (chartAt (ModelPi fun _ : Fin 3 => E) (fun i => torusPi L (w i))).extend (powModel E 3)
          (fun i => torusPi L (v i)) =
        fun i => v i + (torusLift L (torusPi L (w i)) - w i) := by
  refine ⟨?_, ?_⟩
  · exact fun i _ => (torus_chart_pi_near L (hv i)).1
  · funext i
    exact (torus_chart_pi_near L (hv i)).2

/-- **The evaluation is sc-smooth on `E₀`** (into `Q³`, constant sc-structure): near `x₀` it reads
the affine map `x ↦ (ξ_x(z_i) + c_i)_i` in the chart of `Q³` at its image (2021 Corollary 1.2.5). -/
theorem torusEvE_isScSmoothMap :
    (torusEPoly A δ h0 hmono).IsScSmoothMap (powMPolyfold E (TorusQ L) 3)
      (torusEvE L A δ h0 hmono) := by
  set T : Fin 3 → (secSc A δ h0 hmono) 0 →L[ℝ] E := fun i => etaEv A δ h0 hmono (sphere3.marked i)
    with hTdef
  have hval : Continuous fun a : TorusE A δ h0 hmono => a.down.1 :=
    continuous_subtype_val.comp continuous_uliftDown
  have hcont : Continuous (torusEvE L A δ h0 hmono) :=
    continuous_uliftUp.comp (continuous_pi fun i =>
      (torus_continuous_pi L).comp ((T i).continuous.comp hval))
  refine MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ hcont.continuousOn fun a₀ _ => ?_
  set w₀ : (secSc A δ h0 hmono) 0 := a₀.down.1 with hw₀
  set S : Set ((secSc A δ h0 hmono) 0) := {w | ∀ i, ‖T i w - T i w₀‖ < 1 / 4} with hSdef
  have hSo : IsOpen S := by
    rw [hSdef, ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_norm.comp ((T i).continuous.sub continuous_const)) continuous_const
  set V : Set (TorusE A δ h0 hmono) := {a | a.down.1 ∈ S} with hVdef
  have hVo : IsOpen V := hSo.preimage hval
  set φ := saURetractChart (isScRetract_univ (secSc A δ h0 hmono)) ⟨0, trivial⟩ with hφ
  set ψ := manifoldChart (powModel E 3) (Homeomorph.ulift : ULift.{1} (Fin 3 → TorusQ L) ≃ₜ _)
    (chartAt (ModelPi fun _ : Fin 3 => E) (Homeomorph.ulift (torusEvE L A δ h0 hmono a₀)))
    with hψ
  have hnear : ∀ a ∈ V, (torusEvE L A δ h0 hmono a).down ∈
        (chartAt (ModelPi fun _ : Fin 3 => E)
          (Homeomorph.ulift (torusEvE L A δ h0 hmono a₀))).source ∧
      ψ (torusEvE L A δ h0 hmono a) = fun i => T i a.down.1 +
        (torusLift L (torusPi L (T i w₀)) - T i w₀) := fun a ha =>
    torus_pow_chart_near L (w := fun i => T i w₀) (v := fun i => T i a.down.1) ha
  have himg : φ '' V = S := by
    ext w
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hw; exact ⟨ULift.up ⟨w, trivial⟩, hw, rfl⟩
  have hS : IsRelOpenInQuadrant (secSc A δ h0 hmono) univ (φ '' V) := by
    refine ⟨isPartialQuadrant_univ _, S, hSo, ?_⟩
    rw [inter_univ]; exact himg
  refine ⟨φ, ψ, V, (torusEPoly A δ h0 hmono).isChart_of_mem (mem_singleton _),
    isChart_manifoldChart_chartAt _ _, hVo, ?_, fun a _ => ⟨mem_univ _, mem_univ _⟩,
    fun a ha => (hnear a ha).1, ?_⟩
  · change ∀ i, ‖T i w₀ - T i w₀‖ < 1 / 4
    intro i; rw [sub_self, norm_zero]; norm_num
  · have hcd : ContDiffOn ℝ ∞ (ψ ∘ torusEvE L A δ h0 hmono ∘ φ.symm) (φ '' V) := by
      have hF : ContDiff ℝ ∞ fun w : (secSc A δ h0 hmono) 0 => fun i => T i w +
          (torusLift L (torusPi L (T i w₀)) - T i w₀) :=
        contDiff_pi.2 fun i => (T i).contDiff.add contDiff_const
      refine hF.contDiffOn.congr ?_
      rintro _ ⟨a, ha, rfl⟩
      simp only [Function.comp_apply, φ.symm_apply_apply (mem_univ a)]
      exact (hnear a ha).2
    refine (isScSmoothRetractMap_iff_exists hS.isScRetract).2
      ⟨?_, ScRetraction.id hS, image_id _, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      simp only [Function.comp_apply, φ.symm_apply_apply (mem_univ a)]
      exact ψ.mapsTo_model _ (hnear a ha).1
    · exact IsScSmooth.of_contDiffOn_finiteDimensional (V := Fin 3 → E) hS.isScDomain
        (f := (ψ ∘ torusEvE L A δ h0 hmono ∘ φ.symm) ∘ ScRetraction.id hS) hcd

/-- **The evaluation on `O = E₀ / Λ'`**: `[ξ] ↦ (π ξ(z_i))_i`, well defined since `Λ'` consists of
constant lattice sections. -/
def torusEvX (z : ULift.{1} (TorusX L A δ h0 hmono)) : ULift.{1} (Fin 3 → TorusQ L) :=
  Quotient.liftOn' z.down (fun x => torusEvE L A δ h0 hmono (ULift.up ⟨x, trivial⟩))
    (fun x x' h => by
      obtain ⟨l, hl, hx'⟩ := QuotientAddGroup.leftRel_apply.1 h
      have hx : x' = x + cstSc0 (A := A) δ h0 hmono l := by
        change cstSc0 (A := A) δ h0 hmono l = -x + x' at hx'
        rw [hx']; abel
      have hu := (torusU_eq_iff L x x').2 ⟨l, hl, hx⟩
      exact congrArg ULift.up (funext fun i => congrFun hu (sphere3.marked i)))

lemma torusEvX_comp : torusEvX L A δ h0 hmono ∘ torusP L A δ h0 hmono = torusEvE L A δ h0 hmono :=
  rfl

/-- **The evaluation on `O = E₀ / Λ'` is sc-smooth** into `Q³`. -/
theorem torusEvX_isScSmoothMap :
    (torusPoly L A δ h0 hmono).IsScSmoothMap (powMPolyfold E (TorusQ L) 3)
      (torusEvX L A δ h0 hmono) :=
  MPolyfold.isScSmoothMap_descend_of_comp (torusP_isDescentMap L A δ h0 hmono)
    (torusEvE_isScSmoothMap L A δ h0 hmono)

end Eval

end GWMemoir
