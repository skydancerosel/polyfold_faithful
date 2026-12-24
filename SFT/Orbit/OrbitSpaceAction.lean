import SFT.Orbit.OrbitSpaceMaps
import Polyfold.Chapter15.ProductEp

/-!
# The actions of the automorphisms and of `ℝ` on `Z_D`, and the coordinates of `Z_D`

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Proposition 3.10, and the parts of
Propositions 3.65 and 3.66 which concern `Z_D`.

* `rotFam`, **`isScSmooth_rotFam`**: the rotations `(θ, θ', h) ↦ (h^x(·, · + θ), h^y(·, · + θ'))` are jointly sc-smooth
  on `ℝ² ⊕ H^{3,δ}`; `rotSc_eq`: they are the operators `rotSc`.
* **`proposition_3_10`**: the action `G × Z_D → Z_D` of the automorphism group `G = Aut(D)` is sc-smooth, jointly
  in `(g, u)`; `G` has the smooth structure of `S¹ × S¹` (`autHomeo`, `autPolyfold`);
  `isScSmoothMap_rot₂_smul_zd`: the same with `(θ, θ') ∈ S¹ × S¹`.
* The action `c ∗ (b, v) = (b + c, v)` of `ℝ` on `Z_D` (`AddAction ℝ (ZD D o)`); **`isScSmoothMap_vadd_zd`**: it is
  sc-smooth, jointly in `(c, u)`; `vadd_orbitCover`: it adds `c` to `c^x` and `c^y`.  It commutes with the
  automorphisms and with the maps `f̃_*` (`smul_vadd_zd`, `mapZD_vadd`).
* The coordinates of `Z_D`: `stdOf : Z_D → S_γ` (**`isScSmoothMap_stdOf`**), the constants `cX`, `cY : Z_D → ℝ`
  (**`isScSmoothMap_cX`**, **`isScSmoothMap_cY`**) and the angle `zdAngle : Z_D → 𝕊_{x,y}`
  (**`isScSmoothMap_zdAngle`**); their values on the covering, and their behaviour under the actions and under
  `f̃_*`.  **`exists_section`**: near every element there are real phases `m`, `ϑ` which depend sc-smoothly on
  the element.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair
open SFT.Orbit (SobModel)

variable {N M : ℕ} {D : DiskPair}

/-! ## 1. The rotations as a family of operators -/

section Rot

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The rotation of the class of `u`. -/
lemma rotOp_π {I J : Set ℝ} {E : ScBanach} (M : SobModel I E) (hI : HalfSet I J)
    (hk : ∀ m, 2 ≤ M.k m) (θ : ℝ) (m : ℕ) (u : H (M.k m) (M.δ_nonneg m)) :
    rotOp M hI hk (θ : S1) m (M.π m u) = M.π m (shH 0 (-θ) u) := by
  refine fnC_injective M hI hk m (funext fun p => ?_)
  rw [fnC_rotOp, fnC_π _ hI, fnC_π _ hI, restrC_apply, restrC_apply, repC_shH,
    AddCircle.coe_neg, sub_neg_eq_add]

lemma rotP_eq (θ : ℝ) (m : ℕ) (w : (scHalfPosOff 3 δ h0 hmono) m) :
    rotP 3 δ h0 hmono θ m w = rotOp (modP δ h0 hmono) halfPos two_le_three_add (θ : S1) m w := by
  obtain ⟨u, rfl⟩ := (modP δ h0 hmono).surj m w
  exact (rotP_mk θ m u).trans (rotOp_π (modP δ h0 hmono) halfPos two_le_three_add θ m u).symm

lemma rotN_eq (θ : ℝ) (m : ℕ) (w : (scHalfNegOff 3 δ h0 hmono) m) :
    rotN 3 δ h0 hmono θ m w = rotOp (modN δ h0 hmono) halfNeg two_le_three_add (θ : S1) m w := by
  obtain ⟨u, rfl⟩ := (modN δ h0 hmono).surj m w
  exact (rotN_mk θ m u).trans (rotOp_π (modN δ h0 hmono) halfNeg two_le_three_add θ m u).symm

variable (N δ h0 hmono) in
/-- The rotations of the two half-cylinders by real angles, as a family of operators. -/
def rotFam (θ : ℝ × ℝ) : ScOperator (orbitSc N δ h0 hmono) (orbitSc N δ h0 hmono) :=
  vecOp (ι := Option (Fin N)) (prodOp (rotP 3 δ h0 hmono θ.1) (rotN 3 δ h0 hmono θ.2))

lemma rotSc_eq (θ θ' : ℝ) (m : ℕ) (w : (orbitSc N δ h0 hmono) m) :
    rotFam N δ h0 hmono (θ, θ') m w = rotSc N δ h0 hmono (θ : S1) (θ' : S1) m w :=
  funext fun i => Prod.ext (rotP_eq θ m (w i).1) (rotN_eq θ' m (w i).2)

lemma isScFam_rotFam (n : ℕ) : IsScFam n (ℝ × ℝ) (orbitSc N δ h0 hmono) (orbitSc N δ h0 hmono) univ
    (rotFam N δ h0 hmono) :=
  isScFam_vec (isScFam_prodMap
    (isScFam_comp_contDiffOn (isScFam_rotP n) isOpen_univ contDiffOn_fst (mapsTo_univ _ _))
    (isScFam_comp_contDiffOn (isScFam_rotN n) isOpen_univ contDiffOn_snd (mapsTo_univ _ _)))

/-- **The rotations are jointly sc-smooth** on `ℝ² ⊕ H^{3,δ}(D, ℝ × ℝᴺ)`. -/
theorem isScSmooth_rotFam : IsScSmooth
    (E := (ScBanach.const (ℝ × ℝ)).prod (orbitSc N δ h0 hmono)) (F := orbitSc N δ h0 hmono) univ
      (fun a => rotSc N δ h0 hmono (a.1.1 : S1) (a.1.2 : S1) 0 a.2) := by
  have h := isScSmooth_famMap isOpen_univ (isScFam_rotFam (N := N) (δ := δ) (h0 := h0)
    (hmono := hmono))
  have e : famDom (orbitSc N δ h0 hmono) (univ : Set (ℝ × ℝ)) = univ := eq_univ_of_forall fun _ => mem_univ _
  rw [e] at h
  exact h.congr (isScDomain_univ _) fun a _ => rotSc_eq a.1.1 a.1.2 0 a.2

end Rot

/-! ## 2. Products with a parameter space -/

section Param

variable {o : WOrbitRN N} {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z]

/-- The sc-Banach spaces `V ⊕ W` and `V × W`, for finite-dimensional `V`, `W`. -/
lemma sscSmooth_constProd (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    SscSmooth (E := (ScBanach.const V).prod (ScBanach.const W)) (F := ScBanach.const (V × W)) id := by
  have h : ∀ (m : ℕ) (x : V × W), (ScBanach.const (V × W)).toBase m x =
      ((ScBanach.const V).prod (ScBanach.const W)).toBase m x := fun m x => by
    rw [ScBanach.const_toBase, ScBanach.prod_toBase, ScBanach.const_toBase, ScBanach.const_toBase]
  have h' : ∀ m, ContDiff ℝ ∞ (levelMap (E := (ScBanach.const V).prod (ScBanach.const W))
      (F := ScBanach.const (V × W)) id m) := fun m => by
    have e : levelMap (E := (ScBanach.const V).prod (ScBanach.const W))
        (F := ScBanach.const (V × W)) id m = (id : V × W → V × W) := funext fun x =>
      levelMap_eq_of_toBase_eq (h m x)
    rw [e]
    exact contDiff_id
  exact ⟨IsScSmooth.of_contDiffOn_levels (isScDomain_univ _) (fun m x _ => ⟨x, h m x⟩)
    fun m => (h' m).contDiffOn, h'⟩

/-- A map `X × Z_D → Z` is sc-smooth if it is so after composition with coverings `V → X` and
`ℝ⁴ × H^{3,δ} → Z_D`. -/
theorem isScSmoothMap_prod_cover [ParacompactSpace (X × ZD D o)] {P : MPolyfold X} {S : MPolyfold Z}
    {π : V → X} (hπ : (scPolyfold (ScBanach.const V)).IsLocalScDiffeo P π) (hs : Surjective π)
    {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) {f : X × ZD D o → Z}
    (hf : (scPolyfold ((ScBanach.const V).prod (coverSc o))).IsScSmoothMap S
      fun a => f (π a.1, orbitCover hγ₀ x₀ y₀ a.2)) :
    (P.prod (zdPolyfold D o)).IsScSmoothMap S f := by
  have : ParacompactSpace ((ScBanach.const V) 0 × (coverSc o) 0) :=
    inferInstanceAs (ParacompactSpace (((ScBanach.const V).prod (coverSc o)) 0))
  have h1 := isLocalScDiffeo_of_isScDiffeoOn (isScDiffeoOn_prod_id (ScBanach.const V) (coverSc o))
  have h2 := hπ.prodMap (isLocalScDiffeo_orbitCover (o := o) hγ₀ x₀ y₀)
  exact isScSmoothMap_of_cover (h2.comp h1)
    ((hs.prodMap (orbitCover_surjective hγ₀ x₀ y₀)).comp surjective_id) hf

end Param

/-! ## 3. The automorphism group -/

section Aut

/-- `S¹ × S¹` as an M-polyfold. -/
abbrev torusPolyfold : MPolyfold (S1 × S1) := mfdPolyfold (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (S1 × S1)

/-- `ℝ² → S¹ × S¹`. -/
def torusMk (θ : ℝ × ℝ) : S1 × S1 := ((θ.1 : S1), (θ.2 : S1))

lemma torusMk_surjective : Surjective torusMk := by
  rintro ⟨a, b⟩
  obtain ⟨a, rfl⟩ := coeCircle_surj a
  obtain ⟨b, rfl⟩ := coeCircle_surj b
  exact ⟨(a, b), rfl⟩

lemma isLocalScDiffeo_torusMk :
    (scPolyfold (ScBanach.const (ℝ × ℝ))).IsLocalScDiffeo torusPolyfold torusMk := by
  have h1 := isLocalScDiffeo_of_isScDiffeoOn (isScDiffeoOn_const_id (ℝ × ℝ))
  have h2 : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (id : ℝ × ℝ → ℝ × ℝ) := by
    have a1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun u : ℝ × ℝ => u.1 := contDiff_fst.contMDiff
    have a2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun u : ℝ × ℝ => u.2 := contDiff_snd.contMDiff
    exact Diffeomorph.isLocalDiffeomorph
      { toEquiv := Equiv.refl (ℝ × ℝ)
        contMDiff_toFun := a1.prodMk a2
        contMDiff_invFun := contMDiff_fst.prodMk_space contMDiff_snd }
  have h3 : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ torusMk :=
    isLocalDiffeomorph_prodMap isLocalDiffeomorph_coeCircle isLocalDiffeomorph_coeCircle
  exact (isLocalScDiffeo_of_isLocalDiffeomorph h3).comp
    ((isLocalScDiffeo_of_isLocalDiffeomorph h2).comp h1)

instance (P : PointedDisk) : TopologicalSpace P.Aut :=
  TopologicalSpace.induced (fun g => Multiplicative.toAdd (rotEquiv.symm g)) inferInstance

/-- The automorphisms of a pointed disk form a circle. -/
def rotHomeo (P : PointedDisk) : P.Aut ≃ₜ S1 :=
  (rotEquiv.symm.toEquiv.trans Multiplicative.toAdd).toHomeomorphOfIsInducing ⟨rfl⟩

lemma rotHomeo_symm_apply (P : PointedDisk) (θ : S1) : (rotHomeo P).symm θ = rot θ := rfl

variable (D) in
/-- **The automorphism group is homeomorphic to `S¹ × S¹`**, by `(θ, θ') ↦ (R_θ, R_θ')`. -/
def autHomeo : D.Aut ≃ₜ S1 × S1 := (rotHomeo D.X).prodCongr (rotHomeo D.Y)

@[simp] lemma autHomeo_symm_apply (θ : S1 × S1) : (autHomeo D).symm θ = D.rot₂ θ.1 θ.2 := rfl

instance : T2Space D.Aut := (autHomeo D).symm.t2Space

instance : ParacompactSpace D.Aut := (autHomeo D).isClosedEmbedding.paracompactSpace

variable (D) in
/-- **The automorphism group as an M-polyfold**: the manifold `S¹ × S¹`. -/
def autPolyfold : MPolyfold D.Aut := torusPolyfold.transport (autHomeo D).symm

lemma isScDiffeoOn_autHomeo : torusPolyfold.IsScDiffeoOn (autPolyfold D) (autHomeo D).symm
    (autHomeo D) univ univ := torusPolyfold.isScDiffeoOn_transport (autHomeo D).symm

variable {o : WOrbitRN N}

instance : ParacompactSpace ((S1 × S1) × ZD D o) := torusPolyfold.paracompactSpace_prod (zdPolyfold D o)

instance : ParacompactSpace (D.Aut × ZD D o) := (autPolyfold D).paracompactSpace_prod (zdPolyfold D o)

/-- The action of `(R_θ, R_θ')` on the covering:
`(c^x, c^y, m, ϑ, h^x, h^y) ↦ (c^x, c^y, m + kθ, ϑ - θ - θ', h^x(·, · + θ), h^y(·, · - θ'))`. -/
theorem rot₂_smul_orbitCover {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)
    (θ θ' : ℝ) (p : Par4) (w : (WeightedOrbit.sc o) 0) :
    D.rot₂ (θ : S1) (θ' : S1) • orbitCover hγ₀ x₀ y₀ (p, w) = orbitCover hγ₀ x₀ y₀
      ((p.1, p.2.1, p.2.2.1 + o.k * θ, p.2.2.2 - θ - θ'),
        rotSc N o.δ o.δ_pos.le o.δ_mono (θ : S1) ((-θ' : ℝ) : S1) 0 w) := by
  have h := zdCoord_rot₂_smul x₀ y₀ (θ : S1) (θ' : S1) (xi hγ₀ x₀ y₀ (parMk p), w)
  rw [← Equiv.eq_symm_apply, rot₂_smul_xi] at h
  refine h.trans (congrArg (zdCoord x₀ y₀).symm (Prod.ext (congrArg (xi hγ₀ x₀ y₀) ?_) ?_))
  · simp only [parMk, AddCircle.coe_add, AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul]
  · simp only [AddCircle.coe_neg]

/-- The action on the covering, as a map `ℝ² ⊕ ℝ⁴ ⊕ H^{3,δ} → ℝ⁴ ⊕ H^{3,δ}`. -/
def rotCover (o : WOrbitRN N) (a : ((ScBanach.const (ℝ × ℝ)).prod (coverSc o)) 0) : (coverSc o) 0 :=
  ((a.2.1.1, a.2.1.2.1, a.2.1.2.2.1 + o.k * a.1.1, a.2.1.2.2.2 - a.1.1 - a.1.2),
    rotSc N o.δ o.δ_pos.le o.δ_mono (a.1.1 : S1) ((-a.1.2 : ℝ) : S1) 0 a.2.2)

lemma isScSmooth_rotCover (o : WOrbitRN N) :
    IsScSmooth (E := (ScBanach.const (ℝ × ℝ)).prod (coverSc o)) (F := coverSc o) univ
      (rotCover o) := by
  let W := ScBanach.const (ℝ × ℝ)
  let E := WeightedOrbit.sc o
  let A := W.prod (coverSc o)
  have p1 : SscSmooth (E := A) (F := W) fun a => a.1 := sscSmooth_op (fstSc _ _)
  have p2 : SscSmooth (E := A) (F := ScBanach.const Par4) fun a => a.2.1 :=
    sscSmooth_op ((fstSc (ScBanach.const Par4) E).comp (sndSc W (coverSc o)))
  have p3 : SscSmooth (E := A) (F := E) fun a => a.2.2 :=
    sscSmooth_op ((sndSc (ScBanach.const Par4) E).comp (sndSc W (coverSc o)))
  have q0 : SscSmooth (E := A) (F := ScBanach.const ((ℝ × ℝ) × Par4)) fun a => (a.1, a.2.1) :=
    (sscSmooth_constProd (ℝ × ℝ) Par4).comp (p1.pair p2)
  have hφ : ContDiff ℝ ∞ fun a : (ℝ × ℝ) × Par4 =>
      ((a.2.1, a.2.2.1, a.2.2.2.1 + o.k * a.1.1, a.2.2.2.2 - a.1.1 - a.1.2) : Par4) := by fun_prop
  have hψ : ContDiff ℝ ∞ fun a : ℝ × ℝ => ((a.1, -a.2) : ℝ × ℝ) := by fun_prop
  have q1 := ((sscSmooth_const hφ).comp q0).scSmooth
  have q3 : IsScSmooth (E := A) (F := W.prod E) univ fun a => ((a.1.1, -a.1.2), a.2.2) :=
    (((sscSmooth_const hψ).comp p1).pair p3).scSmooth
  have q2 := IsScSmooth.comp (isScDomain_univ A) (isScDomain_univ (W.prod E))
    (isScSmooth_rotFam (N := N) (δ := o.δ) (h0 := o.δ_pos.le) (hmono := o.δ_mono)) q3
    (mapsTo_univ _ _)
  exact IsScSmooth.scPair (isScDomain_univ A) q1 q2

/-- **The action is sc-smooth jointly in `(θ, θ') ∈ S¹ × S¹` and `u ∈ Z_D`.** -/
theorem isScSmoothMap_rot₂_smul_zd (D : DiskPair) (o : WOrbitRN N) :
    (torusPolyfold.prod (zdPolyfold D o)).IsScSmoothMap (zdPolyfold D o)
      (fun x : (S1 × S1) × ZD D o => D.rot₂ x.1.1 x.1.2 • x.2) := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  let x₀ : D.X.Dec := Classical.arbitrary _
  let y₀ : D.Y.Dec := Classical.arbitrary _
  refine isScSmoothMap_prod_cover isLocalScDiffeo_torusMk torusMk_surjective hγ₀ x₀ y₀ ?_
  have h := MPolyfold.IsScSmoothMap.comp (isLocalScDiffeo_orbitCover (o := o) hγ₀ x₀ y₀).isScSmoothMap
    (isScSmoothMap_of_isScSmooth (isScSmooth_rotCover o))
  exact h.congr fun a _ => (rot₂_smul_orbitCover hγ₀ x₀ y₀ a.1.1 a.1.2 a.2.1 a.2.2).symm

/-- **Proposition 3.10**: the action `G × Z_D → Z_D`, `(g, u) ↦ g ∗ u`, of the automorphism group `G` of the disk
pair is sc-smooth. -/
theorem proposition_3_10 (D : DiskPair) (o : WOrbitRN N) :
    ((autPolyfold D).prod (zdPolyfold D o)).IsScSmoothMap (zdPolyfold D o)
      (fun x : D.Aut × ZD D o => x.1 • x.2) := by
  have h1 := (isScDiffeoOn_autHomeo (D := D)).symm.prodMap
    (MPolyfold.isScDiffeoOn_id (P := zdPolyfold D o) isOpen_univ)
  have h2 := h1.isScSmoothOn
  rw [univ_prod_univ] at h2
  refine (MPolyfold.IsScSmoothMap.comp (isScSmoothMap_rot₂_smul_zd D o) h2).congr fun x _ => ?_
  exact congrArg (· • x.2) ((autHomeo D).symm_apply_apply x.1)

end Aut

/-! ## 4. The action of `ℝ` -/

section Translation

variable {o : WOrbitRN N}

/-- `(ũ^x, [x̂, ŷ], ũ^y) ↦ (c ∗ ũ^x, [x̂, ŷ], c ∗ ũ^y)`, `c ∗ (b, v) = (b + c, v)`. -/
def translateTriple {Q : Type*} (c : ℝ) (u : Triple D Q) : Triple D Q :=
  (fun z => ((u.1 z).1 + c, (u.1 z).2), u.2.1, fun z => ((u.2.2 z).1 + c, (u.2.2 z).2))

lemma translateTriple_orbitCover {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)
    (c : ℝ) (p : Par4) (w : (WeightedOrbit.sc o) 0) :
    translateTriple c (orbitCover hγ₀ x₀ y₀ (p, w)).1 =
      (orbitCover hγ₀ x₀ y₀ ((p.1 + c, p.2.1 + c, p.2.2), w)).1 := by
  refine Prod.ext (funext fun z => ?_) (Prod.ext rfl (funext fun z => ?_))
  · obtain ⟨z, rfl⟩ := (sigmaP x₀).surjective z
    have h1 := orbitCover_fst hγ₀ x₀ y₀ p w z
    have h2 := orbitCover_fst hγ₀ x₀ y₀ (p.1 + c, p.2.1 + c, p.2.2) w z
    have h3 := congrArg Prod.snd h1
    refine Eq.trans ?_ h2.symm
    refine Prod.ext ?_ h3
    refine (congrArg (fun q : Tgt N => q.1 + c) h1).trans ?_
    simp only [Prod.fst_add]; ring
  · obtain ⟨z, rfl⟩ := (sigmaN y₀).surjective z
    have h1 := orbitCover_snd hγ₀ x₀ y₀ p w z
    have h2 := orbitCover_snd hγ₀ x₀ y₀ (p.1 + c, p.2.1 + c, p.2.2) w z
    have h3 := congrArg Prod.snd h1
    refine Eq.trans ?_ h2.symm
    refine Prod.ext ?_ h3
    refine (congrArg (fun q : Tgt N => q.1 + c) h1).trans ?_
    simp only [Prod.fst_add]; ring

/-- **The action of `ℝ` on `Z_D`**, `c ∗ (b, v) = (b + c, v)`. -/
instance : AddAction ℝ (ZD D o) where
  vadd c u := ⟨translateTriple c u.1, by
    let x₀ : D.X.Dec := Classical.arbitrary _
    let y₀ : D.Y.Dec := Classical.arbitrary _
    obtain ⟨⟨p, w⟩, rfl⟩ := orbitCover_surjective o.nonempty_cls.some_mem x₀ y₀ u
    rw [translateTriple_orbitCover]
    exact (orbitCover _ x₀ y₀ _).2⟩
  zero_vadd u := Subtype.ext (by
    change translateTriple 0 u.1 = u.1
    simp only [translateTriple, add_zero])
  add_vadd c c' u := Subtype.ext (by
    change translateTriple (c + c') u.1 = translateTriple c (translateTriple c' u.1)
    simp only [translateTriple, add_assoc, add_comm c c'])

lemma coe_vadd_zd (c : ℝ) (u : ZD D o) : (c +ᵥ u).1 = translateTriple c u.1 := rfl

/-- `c ∗ u` in the covering: `c` is added to `c^x` and to `c^y`. -/
theorem vadd_orbitCover {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)
    (c : ℝ) (p : Par4) (w : (WeightedOrbit.sc o) 0) :
    c +ᵥ orbitCover hγ₀ x₀ y₀ (p, w) = orbitCover hγ₀ x₀ y₀ ((p.1 + c, p.2.1 + c, p.2.2), w) :=
  Subtype.ext (translateTriple_orbitCover hγ₀ x₀ y₀ c p w)

/-- The action of `ℝ` commutes with the automorphisms. -/
theorem smul_vadd_zd (g : D.Aut) (c : ℝ) (u : ZD D o) : g • (c +ᵥ u) = c +ᵥ (g • u) := rfl

/-- **`f̃_*` is `ℝ`-equivariant.** -/
theorem OrbitMap.mapZD_vadd {o' : WOrbitRN M} (F : OrbitMap o o') (c : ℝ) (u : ZD D o) :
    F.mapZD D (c +ᵥ u) = c +ᵥ F.mapZD D u := rfl

lemma realPolyfold_eq : realPolyfold = scPolyfold (ScBanach.const ℝ) := rfl

instance : ParacompactSpace (ℝ × ZD D o) := realPolyfold.paracompactSpace_prod (zdPolyfold D o)

/-- **The action `ℝ × Z_D → Z_D`, `(c, u) ↦ c ∗ u`, is sc-smooth.** -/
theorem isScSmoothMap_vadd_zd (D : DiskPair) (o : WOrbitRN N) :
    (realPolyfold.prod (zdPolyfold D o)).IsScSmoothMap (zdPolyfold D o)
      (fun x : ℝ × ZD D o => x.1 +ᵥ x.2) := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  let x₀ : D.X.Dec := Classical.arbitrary _
  let y₀ : D.Y.Dec := Classical.arbitrary _
  refine isScSmoothMap_prod_cover (V := ℝ) (π := id)
    (MPolyfold.isLocalScDiffeo_id (P := realPolyfold)) surjective_id hγ₀ x₀ y₀ ?_
  let W := ScBanach.const ℝ
  let L : ℝ →L[ℝ] Par4 := (ContinuousLinearMap.id ℝ ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).prod 0)
  let T : ScOperator (W.prod (coverSc o)) (coverSc o) := sndSc W (coverSc o) +
    (inlSc (ScBanach.const Par4) (WeightedOrbit.sc o)).comp
      (ScOperator.comp (F := ScBanach.const ℝ) ⟨fun _ => L, fun _ _ => rfl⟩ (fstSc W (coverSc o)))
  have h := MPolyfold.IsScSmoothMap.comp (isLocalScDiffeo_orbitCover (o := o) hγ₀ x₀ y₀).isScSmoothMap
    (sscSmooth_op T).isScSmoothMap
  refine h.congr fun a _ => ?_
  refine Eq.trans ?_ (vadd_orbitCover hγ₀ x₀ y₀ a.1 a.2.1 a.2.2).symm
  refine congrArg (orbitCover hγ₀ x₀ y₀) (Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) ?_)
  · exact add_zero _
  · exact add_zero _

end Translation

/-! ## 5. The coordinates of `Z_D` -/

section Coordinates

variable {o : WOrbitRN N}

/-- **The standard map of an element of `Z_D`**: `q` for `u = Ψ(q, h)`. -/
def stdOf (u : ZD D o) : StdMaps D o.toEmbeddedOrbit := ((psiEquiv D o).symm u).1

lemma stdOf_orbitCover {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)
    (a : (coverSc o) 0) : stdOf (orbitCover hγ₀ x₀ y₀ a) = xi hγ₀ x₀ y₀ (parMk a.1) :=
  congrArg Prod.fst ((zdCoord x₀ y₀).apply_symm_apply (xi hγ₀ x₀ y₀ (parMk a.1), a.2))

/-- **`Z_D → S_γ` is sc-smooth.** -/
theorem isScSmoothMap_stdOf : (zdPolyfold D o).IsScSmoothMap (stdPolyfold D o.toEmbeddedOrbit)
    stdOf := by
  have h := MPolyfold.IsScSmoothMap.comp (MPolyfold.isScSmoothMap_fst
    (stdPolyfold D o.toEmbeddedOrbit) (scPolyfold (WeightedOrbit.sc o)))
    (proposition_3_8 (o := o) (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec)).isScSmoothOn
  exact h

/-- **The constant `c^x`** of an element of `Z_D`; see `tendsto_cX`. -/
def cX (u : ZD D o) : ℝ :=
  ((stdOf u).1.1 (sigmaP (Classical.arbitrary _) (⟨0, self_mem_Ici⟩, 0))).1

/-- **The constant `c^y`** of an element of `Z_D`; see `tendsto_cY`. -/
def cY (u : ZD D o) : ℝ :=
  ((stdOf u).1.2.2 (sigmaN (Classical.arbitrary _) (⟨0, self_mem_Iic⟩, 0))).1

@[simp] lemma cX_orbitCover {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)
    (a : (coverSc o) 0) : cX (orbitCover hγ₀ x₀ y₀ a) = a.1.1 := by
  rw [cX, stdOf_orbitCover, ← vsub_vadd (Classical.arbitrary D.X.Dec) x₀, sigmaP_vadd, parMk, xi_fst]
  simp

@[simp] lemma cY_orbitCover {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)
    (a : (coverSc o) 0) : cY (orbitCover hγ₀ x₀ y₀ a) = a.1.2.1 := by
  rw [cY, stdOf_orbitCover, ← vsub_vadd (Classical.arbitrary D.Y.Dec) y₀, sigmaN_vadd, parMk, xi_snd]
  simp

/-- `c^x = lim_{s→∞} (a^x ∘ σ⁺_x̂(s,t) - Ts)` for `ũ^x = (a^x, u^x)`, for every decoration `x̂` and every `t`. -/
theorem tendsto_cX (u : ZD D o) (x : D.X.Dec) (t : S1) :
    Tendsto (fun s : Ici (0 : ℝ) => (u.1.1 (sigmaP x (s, t))).1 - o.T * s) atTop (𝓝 (cX u)) := by
  obtain ⟨⟨p, w⟩, rfl⟩ := orbitCover_surjective o.nonempty_cls.some_mem x (Classical.arbitrary _) u
  have h := (continuous_fst.tendsto (0 : Tgt N)).comp
    (tendsto_zero_of_mem o.δ_pos (valP_mem w) t tendsto_abs_Ici)
  have h2 := h.add_const p.1
  rw [cX_orbitCover]
  simp only [Prod.fst_zero, zero_add] at h2
  refine h2.congr fun s => ?_
  rw [orbitCover_fst]
  simp only [Function.comp_apply, Prod.fst_add]; ring

/-- `c^y = lim_{s'→-∞} (a^y ∘ σ⁻_ŷ(s',t') - Ts')` for `ũ^y = (a^y, u^y)`. -/
theorem tendsto_cY (u : ZD D o) (y : D.Y.Dec) (t : S1) :
    Tendsto (fun s : Iic (0 : ℝ) => (u.1.2.2 (sigmaN y (s, t))).1 - o.T * s) atBot (𝓝 (cY u)) := by
  obtain ⟨⟨p, w⟩, rfl⟩ := orbitCover_surjective o.nonempty_cls.some_mem (Classical.arbitrary _) y u
  have h := (continuous_fst.tendsto (0 : Tgt N)).comp
    (tendsto_zero_of_mem o.δ_pos (valN_mem w) t tendsto_abs_Iic)
  have h2 := h.add_const p.2.1
  rw [cY_orbitCover]
  simp only [Prod.fst_zero, zero_add] at h2
  refine h2.congr fun s => ?_
  rw [orbitCover_snd]
  simp only [Function.comp_apply, Prod.fst_add]; ring

/-- A linear form on `ℝ⁴` as an sc-operator on `ℝ⁴ ⊕ H^{3,δ}`. -/
def par4Op (o : WOrbitRN N) (L : Par4 →L[ℝ] ℝ) : ScOperator (coverSc o) (ScBanach.const ℝ) :=
  ScOperator.comp (F := ScBanach.const Par4) ⟨fun _ => L, fun _ _ => rfl⟩
    (fstSc (ScBanach.const Par4) (WeightedOrbit.sc o))

/-- **`c^x : Z_D → ℝ` is sc-smooth.** -/
theorem isScSmoothMap_cX : (zdPolyfold D o).IsScSmoothMap realPolyfold cX := by
  rw [isScSmoothMap_iff_cover o.nonempty_cls.some_mem (Classical.arbitrary _) (Classical.arbitrary _)]
  exact (isScSmoothMap_op (par4Op o (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)))).congr
    fun a _ => (cX_orbitCover _ _ _ a).symm

/-- **`c^y : Z_D → ℝ` is sc-smooth.** -/
theorem isScSmoothMap_cY : (zdPolyfold D o).IsScSmoothMap realPolyfold cY := by
  rw [isScSmoothMap_iff_cover o.nonempty_cls.some_mem (Classical.arbitrary _) (Classical.arbitrary _)]
  exact (isScSmoothMap_op (par4Op o ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))))).congr fun a _ => (cY_orbitCover _ _ _ a).symm

instance : T2Space D.Angle := (angleHomeo₀ (D := D)).symm.t2Space

instance : ParacompactSpace D.Angle := (angleHomeo₀ (D := D)).isClosedEmbedding.paracompactSpace

variable (D) in
/-- The circle `𝕊_{x,y}` of natural angles as an M-polyfold. -/
abbrev anglePolyfold : MPolyfold D.Angle := mfdPolyfold 𝓘(ℝ, ℝ) D.Angle

/-- The angle of a standard map is a smooth function on `S_γ`. -/
theorem contMDiff_stdAngle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Q : Type*} [TopologicalSpace Q]
    [ChartedSpace H Q] {o : EmbeddedOrbit I Q} :
    ContMDiff I4 𝓘(ℝ, ℝ) ∞ (fun q : StdMaps D o => q.1.2.1) := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  let x₀ : D.X.Dec := Classical.arbitrary _
  let y₀ : D.Y.Dec := Classical.arbitrary _
  let Ξ := xiDiffeo (D := D) hγ₀ x₀ y₀
  have h1 : ContMDiff I4 𝓘(ℝ, ℝ) ∞ fun v : ℝ × ℝ × S1 × S1 => v.2.2.2 :=
    contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)
  have h2 : ContMDiff I4 𝓘(ℝ, ℝ) ∞ fun v : ℝ × ℝ × S1 × S1 => -v.2.2.2 := h1.neg
  refine ((angleDiffeo x₀ y₀).symm.contMDiff.comp (h2.comp Ξ.symm.contMDiff)).congr fun q => ?_
  obtain ⟨v, rfl⟩ := Ξ.surjective q
  have e1 : Ξ.symm (Ξ v) = v := Ξ.symm_apply_apply v
  have e2 : Ξ v = xi hγ₀ x₀ y₀ v := xiDiffeo_apply hγ₀ x₀ y₀ v
  have e3 : (angleDiffeo x₀ y₀).symm (-v.2.2.2) = ang x₀ ((-v.2.2.2) +ᵥ y₀) := by
    refine (angleDiffeo x₀ y₀).injective ?_
    change angleDiffeo x₀ y₀ ((angleDiffeo x₀ y₀).symm (-v.2.2.2)) = angleDiffeo x₀ y₀ _
    rw [Diffeomorph.apply_symm_apply, angleDiffeo_apply]
    exact ((angleEquiv x₀ y₀).apply_symm_apply _).symm
  change (Ξ v).1.2.1 = (angleDiffeo x₀ y₀).symm (-(Ξ.symm (Ξ v)).2.2.2)
  rw [e1, e3, e2]
  rfl

/-- **The angle** of an element of `Z_D`. -/
def zdAngle (u : ZD D o) : D.Angle := u.1.2.1

/-- **The angle `Z_D → 𝕊_{x,y}` is sc-smooth.** -/
theorem isScSmoothMap_zdAngle : (zdPolyfold D o).IsScSmoothMap (anglePolyfold D) zdAngle := by
  have h := isScSmoothOn_of_contMDiffOn isOpen_univ
    (contMDiff_stdAngle (D := D) (o := o.toEmbeddedOrbit)).contMDiffOn
  refine (MPolyfold.IsScSmoothMap.comp (Q := stdPolyfold D o.toEmbeddedOrbit) h
    isScSmoothMap_stdOf).congr fun u _ => ?_
  obtain ⟨p, rfl⟩ := (psiEquiv D o).surjective u
  change ((psiEquiv D o).symm (psiEquiv D o p)).1.1.2.1 = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The coordinate `-ϑ` of the angle. -/
lemma angleEquiv_zdAngle {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)
    (a : (coverSc o) 0) :
    angleEquiv x₀ y₀ (zdAngle (orbitCover hγ₀ x₀ y₀ a)) = -((a.1.2.2.2 : ℝ) : S1) :=
  (angleEquiv x₀ y₀).apply_symm_apply _

/-! ### Behaviour under the maps -/

variable {o' : WOrbitRN M}

@[simp] lemma cX_vadd (c : ℝ) (u : ZD D o) : cX (c +ᵥ u) = cX u + c := by
  obtain ⟨⟨p, w⟩, rfl⟩ := orbitCover_surjective o.nonempty_cls.some_mem (Classical.arbitrary _)
    (Classical.arbitrary _) u
  rw [vadd_orbitCover, cX_orbitCover, cX_orbitCover]

@[simp] lemma cY_vadd (c : ℝ) (u : ZD D o) : cY (c +ᵥ u) = cY u + c := by
  obtain ⟨⟨p, w⟩, rfl⟩ := orbitCover_surjective o.nonempty_cls.some_mem (Classical.arbitrary _)
    (Classical.arbitrary _) u
  rw [vadd_orbitCover, cY_orbitCover, cY_orbitCover]

@[simp] lemma zdAngle_vadd (c : ℝ) (u : ZD D o) : zdAngle (c +ᵥ u) = zdAngle u := rfl

lemma cX_smul (g : D.Aut) (u : ZD D o) : cX (g • u) = cX u := by
  obtain ⟨⟨p, w⟩, rfl⟩ := orbitCover_surjective o.nonempty_cls.some_mem (Classical.arbitrary _)
    (Classical.arbitrary _) u
  obtain ⟨θ, θ', rfl⟩ := exists_rot₂_eq g
  obtain ⟨θ, rfl⟩ := coeCircle_surj θ
  obtain ⟨θ', rfl⟩ := coeCircle_surj θ'
  rw [rot₂_smul_orbitCover, cX_orbitCover, cX_orbitCover]

lemma cY_smul (g : D.Aut) (u : ZD D o) : cY (g • u) = cY u := by
  obtain ⟨⟨p, w⟩, rfl⟩ := orbitCover_surjective o.nonempty_cls.some_mem (Classical.arbitrary _)
    (Classical.arbitrary _) u
  obtain ⟨θ, θ', rfl⟩ := exists_rot₂_eq g
  obtain ⟨θ, rfl⟩ := coeCircle_surj θ
  obtain ⟨θ', rfl⟩ := coeCircle_surj θ'
  rw [rot₂_smul_orbitCover, cY_orbitCover, cY_orbitCover]

lemma zdAngle_smul (g : D.Aut) (u : ZD D o) : zdAngle (g • u) = g • zdAngle u := rfl

/-- **`f̃_*` does not change `c^x`.** -/
@[simp] lemma cX_mapZD (F : OrbitMap o o') (u : ZD D o) : cX (F.mapZD D u) = cX u := by
  obtain ⟨a, rfl⟩ := orbitCover_surjective o.nonempty_cls.some_mem (Classical.arbitrary _)
    (Classical.arbitrary _) u
  obtain ⟨G, -, h⟩ := F.exists_map_cover (D := D) o.nonempty_cls.some_mem (Classical.arbitrary _)
    (Classical.arbitrary _)
  rw [h, cX_orbitCover, cX_orbitCover]

/-- **`f̃_*` does not change `c^y`.** -/
@[simp] lemma cY_mapZD (F : OrbitMap o o') (u : ZD D o) : cY (F.mapZD D u) = cY u := by
  obtain ⟨a, rfl⟩ := orbitCover_surjective o.nonempty_cls.some_mem (Classical.arbitrary _)
    (Classical.arbitrary _) u
  obtain ⟨G, -, h⟩ := F.exists_map_cover (D := D) o.nonempty_cls.some_mem (Classical.arbitrary _)
    (Classical.arbitrary _)
  rw [h, cY_orbitCover, cY_orbitCover]

/-- **`f̃_*` does not change the angle.** -/
@[simp] lemma zdAngle_mapZD (F : OrbitMap o o') (u : ZD D o) : zdAngle (F.mapZD D u) = zdAngle u :=
  rfl

/-- **Real phases near an element**: for `a₀ ∈ ℝ⁴ × H^{3,δ}` there are an open neighbourhood `U` of
`u₀ = orbitCover a₀` in `Z_D` and an sc-smooth `s : U → ℝ⁴ × H^{3,δ}`, `s(u₀) = a₀`, with `orbitCover ∘ s = Id`.  So the
constants, the two real phases `m`, `ϑ` and the difference `h` depend sc-smoothly on `u ∈ U`. -/
theorem exists_section {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)
    (a₀ : (coverSc o) 0) : ∃ (U : Set (ZD D o)) (s : ZD D o → (coverSc o) 0),
      IsOpen U ∧ orbitCover hγ₀ x₀ y₀ a₀ ∈ U ∧
      (zdPolyfold D o).IsScSmoothOn (scPolyfold (coverSc o)) s U ∧
      s (orbitCover hγ₀ x₀ y₀ a₀) = a₀ ∧ ∀ u ∈ U, orbitCover hγ₀ x₀ y₀ (s u) = u := by
  obtain ⟨V, U, s, h0, h⟩ := isLocalScDiffeo_orbitCover (o := o) hγ₀ x₀ y₀ a₀
  exact ⟨U, s, h.isOpen_target, h.mapsTo h0, h.isScSmoothOn_inv, h.left_inv a₀ h0,
    fun u hu => h.right_inv u hu⟩

end Coordinates

end SFT
