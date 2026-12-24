import SFT.Orbit.OrbitSpace
import SFT.Orbit.StandardMapsManifold
import Polyfold.Chapter5.BumpWeakPointwise
import Polyfold.Chapter7.LocalDiffeo
import Polyfold.Chapter15.ProductFredholm
import Polyfold.Chapter17.PolyfoldConstructionExamples

/-!
# The space `Z_D` as a manifold with levels

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Proposition 3.8, and the action of a fixed
automorphism (part of Proposition 3.10).

* `orbitSc N δ h0 hmono`: the sc-Banach space `H^{3,δ}(D, ℝ × ℝᴺ)`, with levels `H^{3+m,δ_m}`, in coordinates:
  `(⊕_{ℝ × ℝᴺ} H^{3,δ}(ℝ⁺ × S¹) ⊕ H^{3,δ}(ℝ⁻ × S¹))`.
* **`diskEquiv x y m`**: for decorations `x̂`, `ŷ` the level `m` of this space is the space `H^{3+m,δ_m}(D, ℝ × ℝᴺ)`
  of maps on the punctured disks, by `h ↦ (h^x ∘ σ⁺_x̂, h^y ∘ σ⁻_ŷ)`; `diskEquiv_toBase`.
* `rotSc θ θ'`: the rotation of the two half-cylinders, a bounded linear operator on every level;
  `diskEquiv_vadd`: two choices of decorations differ by such a rotation.
* **`zdCoord x y : Z_D ≃ S_γ × H^{3,δ}`**; `zdCoord_change`: two such bijections differ by
  `id × rotation`, which is a bounded linear operator on every level in the second factor.
* **`zdPolyfold D o`**, **`proposition_3_8`**: the M-polyfold `Z_D`; for all `x̂`, `ŷ` the map `zdCoord x̂ ŷ` is an
  sc-diffeomorphism onto the product of the smooth `4`-manifold `S_γ` and the sc-Banach space
  `H^{3,δ}`.  The source calls such a space an ssc-manifold: the coordinate changes are smooth on
  every level in the classical sense.  Here this is the content of `zdCoord_change` and `xi_change`.
* **`mem_levelSet_zd`**: the level `m` of `Z_D` is `Z_D^{3+m,δ_m}`.
* The action of the automorphisms, `g ∗ (ũ^x, [x̂, ŷ], ũ^y) = (ũ^x ∘ g⁻¹, [Tg·x̂, Tg·ŷ], ũ^y ∘ g⁻¹)`
  (`MulAction D.Aut (ZD D o)`); `smul_psi`; `isScSmoothMap_smul_zd`: each `g` acts by an sc-smooth map.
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

variable {N : ℕ}

/-! ## 1. Rotations of a half-cylinder -/

section Rot

variable {I J : Set ℝ} {E : ScBanach} (M : SobModel I E) (hI : HalfSet I J)
  (hk : ∀ m, 2 ≤ M.k m)

/-- The rotation `w ↦ w(·, · + θ)` on the level `m`, as a linear map. -/
def rotLin (θ : S1) (m : ℕ) : E m →ₗ[ℝ] E m where
  toFun w := (fnEquiv M hI m (hk m)).symm
    ⟨fun p => fnC J M (hk m) w (p.1, p.2 + θ), rotate_mem (fnEquiv M hI m (hk m) w).2 θ⟩
  map_add' w w' := by
    rw [← map_add]; congr 1
    refine Subtype.ext (funext fun p => ?_)
    have := congrArg Subtype.val (map_add (fnEquiv M hI m (hk m)) w w')
    exact congrFun this (p.1, p.2 + θ)
  map_smul' c w := by
    rw [RingHom.id_apply, ← map_smul]; congr 1
    refine Subtype.ext (funext fun p => ?_)
    have := congrArg Subtype.val (map_smul (fnEquiv M hI m (hk m)) c w)
    exact congrFun this (p.1, p.2 + θ)

lemma fnC_rotLin (θ : S1) (m : ℕ) (w : E m) (p : J × S1) :
    fnC J M (hk m) (rotLin M hI hk θ m w) p = fnC J M (hk m) w (p.1, p.2 + θ) := by
  have := congrArg Subtype.val ((fnEquiv M hI m (hk m)).apply_symm_apply
    ⟨fun p => fnC J M (hk m) w (p.1, p.2 + θ), rotate_mem (fnEquiv M hI m (hk m) w).2 θ⟩)
  exact congrFun this p

include hI in
lemma fnC_injective (m : ℕ) : Injective (fnC J M (hk m)) := fun _ _ h =>
  (fnEquiv M hI m (hk m)).injective (Subtype.ext h)

lemma continuous_rotLin (θ : S1) (m : ℕ) : Continuous (rotLin M hI hk θ m) := by
  obtain ⟨c, rfl⟩ := coeCircle_surj θ
  have hq : IsQuotientMap (M.π m) := (M.π m).isQuotientMap (M.surj m)
  rw [hq.continuous_iff]
  have e : (rotLin M hI hk (c : S1) m) ∘ M.π m = M.π m ∘ shH 0 (-c) := funext fun u => by
    refine fnC_injective M hI hk m (funext fun p => ?_)
    rw [comp_apply, fnC_rotLin, fnC_π M hI, comp_apply, fnC_π M hI, restrC_apply, restrC_apply,
      repC_shH, AddCircle.coe_neg, sub_neg_eq_add]
  rw [e]
  exact (M.π m).continuous.comp (shH 0 (-c)).continuous

/-- **The rotation as an sc-operator.** -/
def rotOp (θ : S1) : ScOperator E E where
  lvl m := ⟨rotLin M hI hk θ m, continuous_rotLin M hI hk θ m⟩
  incl_comm m w := by
    have key : ∀ (m : ℕ) (w : E m), E.toBase m (rotLin M hI hk θ m w) =
        rotLin M hI hk θ 0 (E.toBase m w) := fun m w => by
      refine fnC_injective M hI hk 0 (funext fun p => ?_)
      rw [fnC_toBase M hI (hk m), fnC_rotLin, fnC_rotLin, fnC_toBase M hI (hk m)]
    refine E.toBase_injective m ?_
    change E.toBase (m + 1) (rotLin M hI hk θ (m + 1) w) = E.toBase m (rotLin M hI hk θ m _)
    rw [key, key]
    rfl

lemma fnC_rotOp (θ : S1) (m : ℕ) (w : E m) (p : J × S1) :
    fnC J M (hk m) (rotOp M hI hk θ m w) p = fnC J M (hk m) w (p.1, p.2 + θ) :=
  fnC_rotLin M hI hk θ m w p

end Rot

/-! ## 2. The sc-Banach space `H^{3,δ}(D, ℝ × ℝᴺ)` -/

section Space

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- `H^{3,δ}(ℝ⁺ × S¹)` as a scale of restrictions. -/
abbrev modP : SobModel (Ioi 0) (scHalfPosOff 3 δ h0 hmono) :=
  SobModel.restr 3 δ h0 hmono (Ioi 0) measurableSet_Ioi

/-- `H^{3,δ}(ℝ⁻ × S¹)` as a scale of restrictions. -/
abbrev modN : SobModel (Iio 0) (scHalfNegOff 3 δ h0 hmono) :=
  SobModel.restr 3 δ h0 hmono (Iio 0) measurableSet_Iio

lemma two_le_three_add (m : ℕ) : 2 ≤ 3 + m := by omega

variable (N) in
/-- **The sc-Banach space `H^{3,δ}(D, ℝ × ℝᴺ)` in coordinates.** -/
abbrev orbitSc : ScBanach := finPiSc fun _ : Option (Fin N) => scFHat 3 δ h0 hmono

variable {δ h0 hmono}

/-- The values on `[0,∞) × S¹` of the first component. -/
def valP {m : ℕ} (w : (orbitSc N δ h0 hmono) m) (p : HalfP) : Tgt N :=
  ofCrd fun i => fnC (Ici 0) (modP δ h0 hmono) (two_le_three_add m) (w i).1 p

/-- The values on `(-∞,0] × S¹` of the second component. -/
def valN {m : ℕ} (w : (orbitSc N δ h0 hmono) m) (p : HalfN) : Tgt N :=
  ofCrd fun i => fnC (Iic 0) (modN δ h0 hmono) (two_le_three_add m) (w i).2 p

lemma valP_mem {m : ℕ} (w : (orbitSc N δ h0 hmono) m) :
    valP w ∈ halfMapsV N (Ici 0) (δ_nonneg δ h0 hmono m) (two_le_three_add m) := fun i => by
  simp only [valP, crd_ofCrd]
  exact (fnEquiv (modP δ h0 hmono) halfPos m (two_le_three_add m) (w i).1).2

lemma valN_mem {m : ℕ} (w : (orbitSc N δ h0 hmono) m) :
    valN w ∈ halfMapsV N (Iic 0) (δ_nonneg δ h0 hmono m) (two_le_three_add m) := fun i => by
  simp only [valN, crd_ofCrd]
  exact (fnEquiv (modN δ h0 hmono) halfNeg m (two_le_three_add m) (w i).2).2

lemma val_ext {m : ℕ} {w w' : (orbitSc N δ h0 hmono) m} (h : valP w = valP w')
    (h' : valN w = valN w') : w = w' := by
  funext i
  refine Prod.ext ?_ ?_
  · refine fnC_injective (modP δ h0 hmono) halfPos two_le_three_add m (funext fun p => ?_)
    have := congrArg (crd i) (congrFun h p)
    simpa only [valP, crd_ofCrd] using this
  · refine fnC_injective (modN δ h0 hmono) halfNeg two_le_three_add m (funext fun p => ?_)
    have := congrArg (crd i) (congrFun h' p)
    simpa only [valN, crd_ofCrd] using this

lemma exists_val {m : ℕ} {v : HalfP → Tgt N} {v' : HalfN → Tgt N}
    (hv : v ∈ halfMapsV N (Ici 0) (δ_nonneg δ h0 hmono m) (two_le_three_add m))
    (hv' : v' ∈ halfMapsV N (Iic 0) (δ_nonneg δ h0 hmono m) (two_le_three_add m)) :
    ∃ w : (orbitSc N δ h0 hmono) m, valP w = v ∧ valN w = v' := by
  refine ⟨fun i => ((fnEquiv (modP δ h0 hmono) halfPos m (two_le_three_add m)).symm ⟨_, hv i⟩,
    (fnEquiv (modN δ h0 hmono) halfNeg m (two_le_three_add m)).symm ⟨_, hv' i⟩),
    funext fun p => crd_ext fun i => ?_, funext fun p => crd_ext fun i => ?_⟩
  · refine (crd_ofCrd _ i).trans ?_
    exact congrFun (congrArg Subtype.val ((fnEquiv (modP δ h0 hmono) halfPos m
      (two_le_three_add m)).apply_symm_apply ⟨_, hv i⟩)) p
  · refine (crd_ofCrd _ i).trans ?_
    exact congrFun (congrArg Subtype.val ((fnEquiv (modN δ h0 hmono) halfNeg m
      (two_le_three_add m)).apply_symm_apply ⟨_, hv' i⟩)) p

lemma toBase_apply {m : ℕ} (w : (orbitSc N δ h0 hmono) m) (i : Option (Fin N)) :
    (orbitSc N δ h0 hmono).toBase m w i = ((scHalfPosOff 3 δ h0 hmono).toBase m (w i).1,
      (scHalfNegOff 3 δ h0 hmono).toBase m (w i).2) :=
  (congrFun (finPiScale_toBase (fun _ => (scFHat 3 δ h0 hmono).toScScale) m w) i).trans
    (ScBanach.prod_toBase _ _ m (w i))

lemma valP_toBase {m : ℕ} (w : (orbitSc N δ h0 hmono) m) :
    valP (m := 0) ((orbitSc N δ h0 hmono).toBase m w) = valP w := funext fun p =>
  crd_ext fun i => by
    change crd i (ofCrd _) = crd i (ofCrd _)
    rw [crd_ofCrd, crd_ofCrd, toBase_apply]
    exact congrFun (fnC_toBase (modP δ h0 hmono) halfPos (two_le_three_add m)
      (two_le_three_add 0) (w i).1) p

lemma valN_toBase {m : ℕ} (w : (orbitSc N δ h0 hmono) m) :
    valN (m := 0) ((orbitSc N δ h0 hmono).toBase m w) = valN w := funext fun p =>
  crd_ext fun i => by
    change crd i (ofCrd _) = crd i (ofCrd _)
    rw [crd_ofCrd, crd_ofCrd, toBase_apply]
    exact congrFun (fnC_toBase (modN δ h0 hmono) halfNeg (two_le_three_add m)
      (two_le_three_add 0) (w i).2) p

variable (N δ h0 hmono) in
/-- **The rotations `(h^x, h^y) ↦ (h^x(·, · + θ), h^y(·, · + θ'))`**, an sc-operator. -/
def rotSc (θ θ' : S1) : ScOperator (orbitSc N δ h0 hmono) (orbitSc N δ h0 hmono) where
  lvl m := ContinuousLinearMap.pi fun i =>
    ((rotOp (modP δ h0 hmono) halfPos two_le_three_add θ m).prodMap
      (rotOp (modN δ h0 hmono) halfNeg two_le_three_add θ' m)).comp (ContinuousLinearMap.proj i)
  incl_comm m w := funext fun i => Prod.ext
    ((rotOp (modP δ h0 hmono) halfPos two_le_three_add θ).incl_comm m (w i).1)
    ((rotOp (modN δ h0 hmono) halfNeg two_le_three_add θ').incl_comm m (w i).2)

lemma valP_rotSc (θ θ' : S1) {m : ℕ} (w : (orbitSc N δ h0 hmono) m) (p : HalfP) :
    valP (rotSc N δ h0 hmono θ θ' m w) p = valP w (p.1, p.2 + θ) := crd_ext fun i => by
  rw [valP, valP, crd_ofCrd, crd_ofCrd]
  exact fnC_rotOp (modP δ h0 hmono) halfPos two_le_three_add θ m (w i).1 p

lemma valN_rotSc (θ θ' : S1) {m : ℕ} (w : (orbitSc N δ h0 hmono) m) (p : HalfN) :
    valN (rotSc N δ h0 hmono θ θ' m w) p = valN w (p.1, p.2 + θ') := crd_ext fun i => by
  rw [valN, valN, crd_ofCrd, crd_ofCrd]
  exact fnC_rotOp (modN δ h0 hmono) halfNeg two_le_three_add θ' m (w i).2 p

/-! ## 3. Maps on the punctured disks -/

variable {D : DiskPair}

/-- The maps on the punctured disks with `h^x ∘ σ⁺_x̂ = w⁺`, `h^y ∘ σ⁻_ŷ = w⁻`. -/
def diskFun (x : D.X.Dec) (y : D.Y.Dec) {m : ℕ} (w : (orbitSc N δ h0 hmono) m) :
    (D.X.Punct → Tgt N) × (D.Y.Punct → Tgt N) :=
  (fun z => valP w ((sigmaP x).symm z), fun z => valN w ((sigmaN y).symm z))

@[simp] lemma diskFun_fst (x : D.X.Dec) (y : D.Y.Dec) {m : ℕ} (w : (orbitSc N δ h0 hmono) m)
    (p : HalfP) : (diskFun x y w).1 (sigmaP x p) = valP w p := by simp [diskFun]

@[simp] lemma diskFun_snd (x : D.X.Dec) (y : D.Y.Dec) {m : ℕ} (w : (orbitSc N δ h0 hmono) m)
    (p : HalfN) : (diskFun x y w).2 (sigmaN y p) = valN w p := by simp [diskFun]

lemma diskFun_mem (x : D.X.Dec) (y : D.Y.Dec) {m : ℕ} (w : (orbitSc N δ h0 hmono) m) :
    diskFun x y w ∈ diskMaps N (δ_nonneg δ h0 hmono m) (two_le_three_add m) D := by
  refine (mem_diskMaps_iff x y).2 ⟨?_, ?_⟩
  · simp only [diskFun_fst]; exact valP_mem w
  · simp only [diskFun_snd]; exact valN_mem w

/-- **The level `m` of `H^{3,δ}(D, ℝ × ℝᴺ)`** is the space of maps of class `H^{3+m,δ_m}` on the punctured disks,
by the coordinates `σ⁺_x̂`, `σ⁻_ŷ`. -/
def diskEquiv (x : D.X.Dec) (y : D.Y.Dec) (m : ℕ) : (orbitSc N δ h0 hmono) m ≃
    diskMaps N (δ_nonneg δ h0 hmono m) (two_le_three_add m) D :=
  Equiv.ofBijective (fun w => ⟨diskFun x y w, diskFun_mem x y w⟩) ⟨fun w w' h => by
      have h' : diskFun x y w = diskFun x y w' := congrArg Subtype.val h
      refine val_ext (funext fun p => ?_) (funext fun p => ?_)
      · rw [← diskFun_fst x y w, h', diskFun_fst]
      · rw [← diskFun_snd x y w, h', diskFun_snd], by
      rintro ⟨h, hh⟩
      obtain ⟨w, h1, h2⟩ := exists_val (hh.1 x) (hh.2 y)
      refine ⟨w, Subtype.ext (Prod.ext (funext fun z => ?_) (funext fun z => ?_))⟩
      · obtain ⟨p, rfl⟩ := (sigmaP x).surjective z
        exact (diskFun_fst x y w p).trans (congrFun h1 p)
      · obtain ⟨p, rfl⟩ := (sigmaN y).surjective z
        exact (diskFun_snd x y w p).trans (congrFun h2 p)⟩

@[simp] lemma coe_diskEquiv (x : D.X.Dec) (y : D.Y.Dec) (m : ℕ) (w : (orbitSc N δ h0 hmono) m) :
    (diskEquiv x y m w).1 = diskFun x y w := rfl

lemma diskFun_toBase (x : D.X.Dec) (y : D.Y.Dec) {m : ℕ} (w : (orbitSc N δ h0 hmono) m) :
    diskFun (m := 0) x y ((orbitSc N δ h0 hmono).toBase m w) = diskFun x y w := by
  rw [diskFun, diskFun, valP_toBase, valN_toBase]

/-- **Two choices of decorations differ by a rotation.** -/
theorem diskFun_vadd (x : D.X.Dec) (y : D.Y.Dec) (a b : S1) {m : ℕ}
    (w : (orbitSc N δ h0 hmono) m) :
    diskFun x y w = diskFun (a +ᵥ x) (b +ᵥ y) (rotSc N δ h0 hmono (-a) b m w) := by
  refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
  · obtain ⟨p, rfl⟩ := (sigmaP (a +ᵥ x)).surjective z
    rw [diskFun_fst, valP_rotSc, sigmaP_vadd, diskFun_fst]; rfl
  · obtain ⟨p, rfl⟩ := (sigmaN (b +ᵥ y)).surjective z
    rw [diskFun_snd, valN_rotSc, sigmaN_vadd, diskFun_snd]; rfl

end Space

/-! ## 4. The M-polyfold `Z_D` -/

section ZD

variable (D : DiskPair) (o : WOrbitRN N)

/-- The sc-Banach space `H^{3,δ}(D, ℝ × ℝᴺ)` for the weights of the orbit. -/
abbrev WeightedOrbit.sc : ScBanach := orbitSc N o.δ o.δ_pos.le o.δ_mono

/-- The product `S_γ × H^{3,δ}`. -/
abbrev ZDProd : Type := StdMaps D o.toEmbeddedOrbit × (WeightedOrbit.sc o) 0

variable {D o}

/-- **The coordinates `Z_D ≃ S_γ × H^{3,δ}`** given by `Ψ` and the decorations `x̂`, `ŷ`. -/
def zdCoord (x : D.X.Dec) (y : D.Y.Dec) : ZD D o ≃ ZDProd D o :=
  (psiEquiv D o).symm.trans ((Equiv.refl _).prodCongr (diskEquiv x y 0).symm)

lemma zdCoord_symm_apply (x : D.X.Dec) (y : D.Y.Dec) (p : ZDProd D o) :
    ((zdCoord x y).symm p).1 = psiT p.1.1 (diskFun x y p.2) := rfl

/-- **The coordinate change**: `id × rotation`; the rotation is a bounded linear operator on every
level. -/
theorem zdCoord_change (x : D.X.Dec) (y : D.Y.Dec) (a b : S1) (p : ZDProd D o) :
    zdCoord (a +ᵥ x) (b +ᵥ y) ((zdCoord x y).symm p) =
      (p.1, rotSc N o.δ o.δ_pos.le o.δ_mono (-a) b 0 p.2) := by
  rw [← Equiv.eq_symm_apply]
  refine Subtype.ext ?_
  rw [zdCoord_symm_apply, zdCoord_symm_apply, ← diskFun_vadd]

instance : ParacompactSpace (ZDProd D o) :=
  (stdPolyfold D o.toEmbeddedOrbit).paracompactSpace_prod (scPolyfold (WeightedOrbit.sc o))

instance : TopologicalSpace (ZD D o) :=
  TopologicalSpace.induced (zdCoord (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec))
    inferInstance

variable (D o) in
/-- The homeomorphism which defines the topology of `Z_D`. -/
def zdHomeo₀ : ZD D o ≃ₜ ZDProd D o :=
  (zdCoord (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec)).toHomeomorphOfIsInducing
    ⟨rfl⟩

instance : T2Space (ZD D o) := (zdHomeo₀ D o).symm.t2Space

instance : ParacompactSpace (ZD D o) := (zdHomeo₀ D o).isClosedEmbedding.paracompactSpace

variable (D o) in
/-- The M-polyfold `S_γ × H^{3,δ}`. -/
def zdProdPolyfold : MPolyfold (ZDProd D o) :=
  (stdPolyfold D o.toEmbeddedOrbit).prod (scPolyfold (WeightedOrbit.sc o))

variable (D o) in
/-- **`Z_D(ℝ × ℝᴺ, γ̄)` as an M-polyfold** (Proposition 3.8). -/
def zdPolyfold : MPolyfold (ZD D o) := (zdProdPolyfold D o).transport (zdHomeo₀ D o).symm

/-- An sc-operator is sc-smooth as a map of M-polyfolds. -/
lemma isScSmoothMap_op {E F : ScBanach} (T : ScOperator E F) :
    (scPolyfold E).IsScSmoothMap (scPolyfold F) (T 0) := by
  refine MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ (T.lvl 0).continuous.continuousOn
    fun x _ => ⟨scChart E, scChart F, univ, isChart_scChart E, isChart_scChart F, isOpen_univ,
      mem_univ x, fun _ _ => ⟨mem_univ _, mem_univ _⟩, fun _ _ => mem_univ _, ?_⟩
  rw [scChart_image_univ]
  exact T.isScSmoothRetractMap (relOpen_univ_univ E).isScRetract fun _ _ => mem_univ _

/-- `id × T` is sc-smooth on `S_γ × H^{3,δ}` for an sc-operator `T`; more generally `f × T`. -/
lemma isScSmoothMap_prod_op {f : StdMaps D o.toEmbeddedOrbit → StdMaps D o.toEmbeddedOrbit}
    (hf : (stdPolyfold D o.toEmbeddedOrbit).IsScSmoothMap (stdPolyfold D o.toEmbeddedOrbit) f)
    (T : ScOperator (WeightedOrbit.sc o) (WeightedOrbit.sc o)) :
    (zdProdPolyfold D o).IsScSmoothMap (zdProdPolyfold D o)
      (fun p : ZDProd D o => (f p.1, T 0 p.2)) := by
  have h := MPolyfold.IsScSmoothOn.prodMap hf (isScSmoothMap_op T)
  rw [univ_prod_univ] at h
  exact h

lemma zdHomeo₀_smooth : (zdPolyfold D o).IsScDiffeoOn (zdProdPolyfold D o) (zdHomeo₀ D o)
    (zdHomeo₀ D o).symm univ univ :=
  ((zdProdPolyfold D o).isScDiffeoOn_transport (zdHomeo₀ D o).symm).symm

/-- `zdCoord x₁ y₁ ∘ (zdCoord x₀ y₀)⁻¹` is sc-smooth. -/
lemma isScSmoothMap_change (x x' : D.X.Dec) (y y' : D.Y.Dec) :
    (zdProdPolyfold D o).IsScSmoothMap (zdProdPolyfold D o)
      (zdCoord x' y' ∘ (zdCoord (o := o) x y).symm) := by
  have e : (zdCoord x' y' ∘ (zdCoord (o := o) x y).symm) = fun p : ZDProd D o =>
      (id p.1, rotSc N o.δ o.δ_pos.le o.δ_mono (-(x' -ᵥ x)) (y' -ᵥ y) 0 p.2) := funext fun p => by
    have := zdCoord_change x y (x' -ᵥ x) (y' -ᵥ y) p
    rwa [vsub_vadd, vsub_vadd] at this
  rw [e]
  exact isScSmoothMap_prod_op MPolyfold.isScSmoothMap_id _

/-- **Proposition 3.8**: `Z_D(ℝ × ℝᴺ, γ̄)` is the product of the smooth `4`-manifold `S_γ` and the sc-Banach space
`H^{3,δ}(D, ℝ × ℝᴺ)`, by `Ψ`: for all decorations `x̂`, `ŷ` the bijection `zdCoord x̂ ŷ` is an
sc-diffeomorphism. -/
theorem proposition_3_8 (x : D.X.Dec) (y : D.Y.Dec) :
    (zdPolyfold D o).IsScDiffeoOn (zdProdPolyfold D o) (zdCoord x y) (zdCoord x y).symm
      univ univ := by
  have h := zdHomeo₀_smooth (D := D) (o := o)
  have h1 := MPolyfold.IsScSmoothMap.comp (isScSmoothMap_change (o := o)
    (Classical.arbitrary D.X.Dec) x (Classical.arbitrary D.Y.Dec) y) h.isScSmoothOn
  have h2 := MPolyfold.IsScSmoothMap.comp h.isScSmoothOn_inv (isScSmoothMap_change (o := o) x
    (Classical.arbitrary D.X.Dec) y (Classical.arbitrary D.Y.Dec))
  refine ⟨h1.congr fun u _ => ?_, h2.congr fun p _ => ?_, mapsTo_univ _ _, mapsTo_univ _ _,
    fun u _ => (zdCoord x y).symm_apply_apply u, fun p _ => (zdCoord x y).apply_symm_apply p⟩
  · exact congrArg (zdCoord x y) ((zdHomeo₀ D o).symm_apply_apply u)
  · exact (zdHomeo₀ D o).symm_apply_apply ((zdCoord x y).symm p)

/-- **The levels of `Z_D`**: the level `m` is `Z_D^{3+m,δ_m}(ℝ × ℝᴺ, γ)`. -/
theorem mem_levelSet_zd (u : ZD D o) (m : ℕ) : u ∈ (zdPolyfold D o).levelSet m ↔
    IsZD o.toEmbeddedOrbit (δ_nonneg o.δ o.δ_pos.le o.δ_mono m) (two_le_three_add m) u.1 := by
  let x : D.X.Dec := Classical.arbitrary _
  let y : D.Y.Dec := Classical.arbitrary _
  obtain ⟨⟨q, w⟩, rfl⟩ := (zdCoord x y).symm.surjective u
  have h2 := (proposition_3_8 (o := o) x y).mem_levelSet_iff (mem_univ ((zdCoord x y).symm (q, w))) m
  rw [Equiv.apply_symm_apply] at h2
  have h3 := isZD_psiT_iff o.δ_pos (δ_nonneg o.δ o.δ_pos.le o.δ_mono m)
      (two_le_three_add m) (by omega) (o.δ_mono.monotone (Nat.zero_le m)) q
      (diskFun_mem x y w)
  refine h2.symm.trans (Iff.trans ?_ h3.symm)
  have h1 : (q, w) ∈ (zdProdPolyfold D o).levelSet m ↔ w ∈ range ((WeightedOrbit.sc o).toBase m) := by
    rw [zdProdPolyfold, MPolyfold.mem_levelSet_prod]
    refine ⟨fun h => ((scPolyfold _).mem_levelSet_iff (isChart_scChart _) (mem_univ _)).1 h.2,
      fun h => ⟨?_, ((scPolyfold _).mem_levelSet_iff (isChart_scChart _) (mem_univ _)).2 h⟩⟩
    rw [stdPolyfold, GWMemoir.manifoldMPolyfold_levelSet]
    exact mem_univ _
  rw [h1]
  constructor
  · rintro ⟨v, rfl⟩
    rw [diskFun_toBase]
    exact diskFun_mem x y v
  · intro h
    obtain ⟨v, hv⟩ := (diskEquiv (hmono := o.δ_mono) (h0 := o.δ_pos.le) x y m).surjective ⟨_, h⟩
    refine ⟨v, (diskEquiv x y 0).injective (Subtype.ext ?_)⟩
    rw [coe_diskEquiv, diskFun_toBase]
    exact congrArg Subtype.val hv

/-! ## 5. The action of the automorphisms -/

/-- `h ↦ h ∘ g⁻¹` on pairs of maps on the punctured disks. -/
def pushDisk (g : D.Aut) (h : (D.X.Punct → Tgt N) × (D.Y.Punct → Tgt N)) :
    (D.X.Punct → Tgt N) × (D.Y.Punct → Tgt N) :=
  (h.1 ∘ (autPunct g.1).symm, h.2 ∘ (autPunct g.2).symm)

lemma pushTriple_psiT (g : D.Aut) (q : StdMaps D o.toEmbeddedOrbit)
    (h : (D.X.Punct → Tgt N) × (D.Y.Punct → Tgt N)) :
    pushTriple g (psiT q.1 h) = psiT (g • q).1 (pushDisk g h) := rfl

lemma pushDisk_diskFun (θ θ' : S1) (x : D.X.Dec) (y : D.Y.Dec)
    (w : (WeightedOrbit.sc o) 0) : pushDisk (D.rot₂ θ θ') (diskFun x y w) =
      diskFun x y (rotSc N o.δ o.δ_pos.le o.δ_mono θ (-θ') 0 w) := by
  have h : diskFun x y (rotSc N o.δ o.δ_pos.le o.δ_mono θ (-θ') 0 w) =
      diskFun (θ +ᵥ x) (θ' +ᵥ y) w := by
    rw [diskFun_vadd x y θ θ']
    congr 1
    refine val_ext (funext fun p => ?_) (funext fun p => ?_)
    · rw [valP_rotSc, valP_rotSc]; simp
    · rw [valN_rotSc, valN_rotSc]; simp
  rw [h]
  refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
  · obtain ⟨p, rfl⟩ := (sigmaP (θ +ᵥ x)).surjective z
    rw [diskFun_fst, ← rot_smul]
    change (diskFun x y w).1 ((autPunct (rot θ)).symm _) = _
    rw [sigmaP_smul, Homeomorph.symm_apply_apply, diskFun_fst]
  · obtain ⟨p, rfl⟩ := (sigmaN (θ' +ᵥ y)).surjective z
    rw [diskFun_snd, ← rot_smul]
    change (diskFun x y w).2 ((autPunct (rot θ')).symm _) = _
    rw [sigmaN_smul, Homeomorph.symm_apply_apply, diskFun_snd]

lemma pushDisk_mem (g : D.Aut) (h : diskMaps₀ D o) : pushDisk g h.1 ∈ diskMaps₀ D o := by
  let x : D.X.Dec := Classical.arbitrary _
  let y : D.Y.Dec := Classical.arbitrary _
  obtain ⟨θ, θ', rfl⟩ := exists_rot₂_eq g
  obtain ⟨w, rfl⟩ := (diskEquiv (hmono := o.δ_mono) (h0 := o.δ_pos.le) x y 0).surjective h
  rw [coe_diskEquiv, pushDisk_diskFun (o := o)]
  exact diskFun_mem x y _

lemma pushTriple_mem (g : D.Aut) (u : ZD D o) :
    IsZD o.toEmbeddedOrbit o.δ_pos.le (by norm_num : 2 ≤ 3) (pushTriple g u.1) := by
  obtain ⟨⟨q, h⟩, rfl⟩ := (psiEquiv D o).surjective u
  exact (psi (g • q, ⟨_, pushDisk_mem g h⟩)).2

/-- **The action of the automorphism group on `Z_D`**:
`g ∗ (ũ^x, [x̂, ŷ], ũ^y) = (ũ^x ∘ g⁻¹, [Tg·x̂, Tg·ŷ], ũ^y ∘ g⁻¹)`. -/
instance : MulAction D.Aut (ZD D o) where
  smul g u := ⟨pushTriple g u.1, pushTriple_mem g u⟩
  one_smul u := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext (one_smul _ _) ?_)) <;> rfl
  mul_smul g g' u := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext (mul_smul _ _ _) ?_)) <;> rfl

lemma coe_smul_zd (g : D.Aut) (u : ZD D o) : (g • u).1 = pushTriple g u.1 := rfl

/-- **The action in the coordinates**: `(R_θ, R_θ') ∗ (q, h^x, h^y) = ((R_θ, R_θ') ∗ q, h^x(·, · + θ), h^y(·, · - θ'))`. -/
theorem zdCoord_rot₂_smul (x : D.X.Dec) (y : D.Y.Dec) (θ θ' : S1) (p : ZDProd D o) :
    zdCoord x y (D.rot₂ θ θ' • (zdCoord x y).symm p) =
      (D.rot₂ θ θ' • p.1, rotSc N o.δ o.δ_pos.le o.δ_mono θ (-θ') 0 p.2) := by
  rw [← Equiv.eq_symm_apply]
  refine Subtype.ext ?_
  rw [coe_smul_zd, zdCoord_symm_apply, zdCoord_symm_apply, pushTriple_psiT,
    pushDisk_diskFun (o := o)]

/-- **Each automorphism of the disk pair acts on `Z_D` by an sc-smooth map.** -/
theorem isScSmoothMap_smul_zd (g : D.Aut) :
    (zdPolyfold D o).IsScSmoothMap (zdPolyfold D o) (fun u => g • u) := by
  let x : D.X.Dec := Classical.arbitrary _
  let y : D.Y.Dec := Classical.arbitrary _
  obtain ⟨θ, θ', rfl⟩ := exists_rot₂_eq g
  have h := proposition_3_8 (o := o) x y
  have h1 := isScSmoothMap_prod_op (o := o) (isScSmoothMap_smul (D.rot₂ θ θ'))
    (rotSc N o.δ o.δ_pos.le o.δ_mono θ (-θ'))
  have h2 := MPolyfold.IsScSmoothMap.comp h.isScSmoothOn_inv
    (MPolyfold.IsScSmoothMap.comp h1 h.isScSmoothOn)
  refine h2.congr fun u _ => ?_
  change (zdCoord x y).symm (D.rot₂ θ θ' • (zdCoord x y u).1, _) = _
  rw [Equiv.symm_apply_eq]
  have := zdCoord_rot₂_smul x y θ θ' (zdCoord x y u)
  rw [Equiv.symm_apply_apply] at this
  exact this.symm

end ZD

end SFT
