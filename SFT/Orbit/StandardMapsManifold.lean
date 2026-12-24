import SFT.Orbit.StandardMaps
import GWMemoir.P1Ev

/-!
# The smooth structure of the set `S_γ` of standard maps

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Proposition 3.4 and the action of the
automorphism group of the disk pair on `S_γ` (after Proposition 3.4).

The proof of Proposition 3.4 in the text treats the fibres of `φ_γ`; the smooth structure is left to
the reader.  Here it is defined by the bijection `Ξ : ℝ × ℝ × S¹ × S¹ → S_γ` (`xi`).

* `StdMaps D o` is a smooth `4`-manifold, Hausdorff and paracompact; **`xiDiffeo`**: for all choices
  `γ₀ ∈ [γ]`, `x̂₀`, `ŷ₀` the map `Ξ` is a diffeomorphism.
* **`proposition_3_4`**: for every `γ ∈ [γ]` the map `φ_γ : ℝ × 𝕊_x × ℝ × 𝕊_y → S_γ` is a local diffeomorphism,
  it is onto, and its fibres are the orbits of the free smooth action of `ℤ_k`.
* **`proposition_3_4_unique`**: the smooth structure is characterized by this: a bijection from `S_γ`
  onto a manifold `M` for which one `φ_γ` becomes a local diffeomorphism is a diffeomorphism.
* `Sig D k`, `Σ_{x,y} = (ℝ × 𝕊_x × ℝ × 𝕊_y)/ℤ_k`, with its quotient smooth structure, for which the projection is
  a local diffeomorphism, and **`sigDiffeo`**: the induced map `Σ_{x,y} → S_γ` is a diffeomorphism.
* **`stdPolyfold D o`**: `S_γ` as an M-polyfold; all its points are smooth points.
* **The action of the automorphism group** `g ∗ (q^x, [x̂, ŷ], q^y) = (q^x ∘ g⁻¹, [Tg·x̂, Tg·ŷ], q^y ∘ g⁻¹)`
  (`MulAction D.Aut (StdMaps D o)`); `smul_phi`: it corresponds under `φ_γ` to
  `(c^x, x̂, c^y, ŷ) ↦ (c^x, Tg·x̂, c^y, Tg·ŷ)`; `rot₂_smul_xi`: `(R_θ, R_θ')` maps `Ξ(c^x, c^y, m, ϑ)` to
  `Ξ(c^x, c^y, m + kθ, ϑ - θ - θ')`; **`contMDiff_rot₂_smul`**: the action of `S¹ × S¹ ≅ D.Aut` on `S_γ` is
  smooth, jointly; `isScSmoothMap_smul`: each `g` acts by an sc-smooth map.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

/-- The model `ℝ × ℝ × ℝ × ℝ` of `S_γ` and of `ℝ × 𝕊_x × ℝ × 𝕊_y`. -/
abbrev I4 := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)))

/-- The model space of `I4`. -/
abbrev H4 := ModelProd ℝ (ModelProd ℝ (ModelProd ℝ ℝ))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
  {D : DiskPair} {o : EmbeddedOrbit I Q}

/-! ## 1. The smooth structure -/

variable (D o) in
/-- The bijection `S_γ → ℝ × ℝ × S¹ × S¹` for some choice of `γ₀`, `x̂₀`, `ŷ₀`. -/
def xi₀ : StdMaps D o ≃ ℝ × ℝ × S1 × S1 :=
  (xi o.nonempty_cls.some_mem (Classical.arbitrary _) (Classical.arbitrary _)).symm

instance : TopologicalSpace (StdMaps D o) := TopologicalSpace.induced (xi₀ D o) inferInstance

variable (D o) in
/-- The homeomorphism which defines the topology of `S_γ`. -/
def xiHomeo₀ : StdMaps D o ≃ₜ ℝ × ℝ × S1 × S1 := (xi₀ D o).toHomeomorphOfIsInducing ⟨rfl⟩

instance : ChartedSpace H4 (StdMaps D o) := Transport.chartedSpace (xiHomeo₀ D o)

instance : IsManifold I4 ∞ (StdMaps D o) := Transport.isManifold (xiHomeo₀ D o)

instance : T2Space (StdMaps D o) := (xiHomeo₀ D o).symm.t2Space

/-- `S¹ = ℝ/ℤ` is second countable. -/
instance instSecondCountableCircle : SecondCountableTopology S1 :=
  (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).secondCountableTopology

instance : SecondCountableTopology (StdMaps D o) :=
  (xiHomeo₀ D o).secondCountableTopology

instance : LocallyCompactSpace (StdMaps D o) :=
  (xiHomeo₀ D o).isClosedEmbedding.locallyCompactSpace

instance : ParacompactSpace (StdMaps D o) := inferInstance

/-- The rotation of `ℝ × ℝ × S¹ × S¹` by `(a, b)`. -/
def rotFour (a b : S1) : (ℝ × ℝ × S1 × S1) ≃ₘ⟮I4, I4⟯ (ℝ × ℝ × S1 × S1) :=
  (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr
    ((addDiffeo a).prodCongr (addDiffeo b)))

@[simp] lemma rotFour_apply (a b : S1) (u : ℝ × ℝ × S1 × S1) :
    rotFour a b u = (u.1, u.2.1, u.2.2.1 + a, u.2.2.2 + b) := rfl

/-- **`Ξ` is a diffeomorphism `ℝ × ℝ × S¹ × S¹ → S_γ`** for all choices of `γ₀ ∈ [γ]`, `x̂₀`, `ŷ₀`. -/
def xiDiffeo {γ₀ : S1 → Q} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) :
    (ℝ × ℝ × S1 × S1) ≃ₘ⟮I4, I4⟯ StdMaps D o :=
  (rotFour ((o.exists_shift o.nonempty_cls.some_mem hγ₀).choose +
      o.k • (x₀ -ᵥ (Classical.arbitrary D.X.Dec)))
    (-((x₀ -ᵥ (Classical.arbitrary D.X.Dec)) + (y₀ -ᵥ (Classical.arbitrary D.Y.Dec))))).trans
    (Transport.diffeo (I := I4) (n := ∞) (xiHomeo₀ D o)).symm

@[simp] lemma xiDiffeo_apply {γ₀ : S1 → Q} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)
    (u : ℝ × ℝ × S1 × S1) : xiDiffeo hγ₀ x₀ y₀ u = xi hγ₀ x₀ y₀ u := by
  have h := xi_change (D := D) (o := o) o.nonempty_cls.some_mem
    (o.exists_shift o.nonempty_cls.some_mem hγ₀).choose (Classical.arbitrary D.X.Dec) x₀
    (Classical.arbitrary D.Y.Dec) y₀ u.1 u.2.1 u.2.2.1 u.2.2.2
  have e := (o.exists_shift o.nonempty_cls.some_mem hγ₀).choose_spec
  refine h.symm.trans (Subtype.ext ?_)
  change stdTriple o (shiftLoop (shiftLoop _ _) _) _ = stdTriple o (shiftLoop _ _) _
  rw [e]

lemma coe_xiDiffeo {γ₀ : S1 → Q} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) :
    ⇑(xiDiffeo hγ₀ x₀ y₀) = xi hγ₀ x₀ y₀ := funext (xiDiffeo_apply hγ₀ x₀ y₀)

/-! ## 2. `φ_γ` is a local diffeomorphism -/

/-- The linear map `(c, a, d, b) ↦ (c, d, ka, -(a + b))` of `ℝ⁴`, a lift of `φ_γ` in coordinates. -/
def linFour (k : ℕ) (hk : k ≠ 0) : (ℝ × ℝ × ℝ × ℝ) ≃ₘ⟮I4, I4⟯ (ℝ × ℝ × ℝ × ℝ) where
  toFun u := (u.1, u.2.2.1, k * u.2.1, -(u.2.1 + u.2.2.2))
  invFun v := (v.1, v.2.2.1 / k, v.2.1, -v.2.2.2 - v.2.2.1 / k)
  left_inv u := by
    have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_)) <;> simp only <;> field_simp
    ring
  right_inv v := by
    have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;> simp only <;> field_simp
    ring
  contMDiff_toFun := by
    have h1 : ContMDiff I4 𝓘(ℝ, ℝ) ∞ fun u : ℝ × ℝ × ℝ × ℝ => u.2.1 :=
      contMDiff_fst.comp contMDiff_snd
    have h2 : ContMDiff I4 𝓘(ℝ, ℝ) ∞ fun u : ℝ × ℝ × ℝ × ℝ => u.2.2.1 :=
      contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)
    have h3 : ContMDiff I4 𝓘(ℝ, ℝ) ∞ fun u : ℝ × ℝ × ℝ × ℝ => u.2.2.2 :=
      contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)
    exact contMDiff_fst.prodMk (h2.prodMk ((contMDiff_const.mul h1).prodMk (h1.add h3).neg))
  contMDiff_invFun := by
    have h1 : ContMDiff I4 𝓘(ℝ, ℝ) ∞ fun u : ℝ × ℝ × ℝ × ℝ => u.2.1 :=
      contMDiff_fst.comp contMDiff_snd
    have h2 : ContMDiff I4 𝓘(ℝ, ℝ) ∞ fun u : ℝ × ℝ × ℝ × ℝ => u.2.2.1 / (k : ℝ) := by
      simp only [div_eq_mul_inv]
      exact (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)).mul contMDiff_const
    have h3 : ContMDiff I4 𝓘(ℝ, ℝ) ∞ fun u : ℝ × ℝ × ℝ × ℝ => u.2.2.2 :=
      contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)
    exact contMDiff_fst.prodMk (h2.prodMk (h1.prodMk (h3.neg.sub h2)))

/-- `φ_γ` in coordinates: `(c^x, θ, c^y, θ') ↦ (c^x, c^y, kθ, -(θ + θ'))`. -/
def circFour (k : ℕ) (u : ℝ × S1 × ℝ × S1) : ℝ × ℝ × S1 × S1 :=
  (u.1, u.2.2.1, k • u.2.1, -(u.2.1 + u.2.2.2))

lemma isLocalDiffeomorph_circFour (k : ℕ) (hk : k ≠ 0) :
    IsLocalDiffeomorph I4 I4 ∞ (circFour k) := by
  have hid : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ) :=
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  have hc := isLocalDiffeomorph_coeCircle
  have h1 := isLocalDiffeomorph_prodMap hid (isLocalDiffeomorph_prodMap hc
    (isLocalDiffeomorph_prodMap hid hc))
  have h2 := isLocalDiffeomorph_prodMap hid (isLocalDiffeomorph_prodMap hid
    (isLocalDiffeomorph_prodMap hc hc))
  refine isLocalDiffeomorph_of_comp h1 (surjective_id.prodMap (coeCircle_surj.prodMap
    (surjective_id.prodMap coeCircle_surj))) ?_
  have h3 := isLocalDiffeomorph_comp h2 (linFour k hk).isLocalDiffeomorph
  convert h3 using 1
  funext u
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · change k • ((u.2.1 : ℝ) : S1) = ((k * u.2.1 : ℝ) : S1)
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  · change -(((u.2.1 : ℝ) : S1) + ((u.2.2.2 : ℝ) : S1)) = ((-(u.2.1 + u.2.2.2) : ℝ) : S1)
    rw [AddCircle.coe_neg, AddCircle.coe_add]

/-- The coordinates on `ℝ × 𝕊_x × ℝ × 𝕊_y`. -/
def decFour (x₀ : D.X.Dec) (y₀ : D.Y.Dec) : DecPar D ≃ₘ⟮I4, I4⟯ (ℝ × S1 × ℝ × S1) :=
  (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr ((decDiffeo x₀).prodCongr
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr (decDiffeo y₀)))

lemma decFour_apply (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (a : DecPar D) :
    decFour x₀ y₀ a = (a.1, a.2.1 -ᵥ x₀, a.2.2.1, a.2.2.2 -ᵥ y₀) :=
  Prod.ext rfl (Prod.ext (decDiffeo_apply x₀ _) (Prod.ext rfl (decDiffeo_apply y₀ _)))

/-- `φ_γ` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_phi {γ : S1 → Q} (hγ : γ ∈ o.cls) :
    IsLocalDiffeomorph I4 I4 ∞ (phi D hγ) := by
  let x₀ : D.X.Dec := Classical.arbitrary _
  let y₀ : D.Y.Dec := Classical.arbitrary _
  have h := isLocalDiffeomorph_comp (xiDiffeo hγ x₀ y₀).isLocalDiffeomorph
    (isLocalDiffeomorph_comp (isLocalDiffeomorph_circFour o.k (NeZero.ne _))
      (decFour x₀ y₀).isLocalDiffeomorph)
  convert h using 1
  funext a
  change _ = xiDiffeo hγ x₀ y₀ (circFour o.k (decFour x₀ y₀ a))
  rw [phi_eq_xi hγ x₀ y₀, xiDiffeo_apply, decFour_apply]
  rfl

/-- The action of each `j ∈ ℤ_k` on `ℝ × 𝕊_x × ℝ × 𝕊_y` is smooth. -/
theorem contMDiff_zk (k : ℕ) [NeZero k] (j : ZMod k) : ContMDiff I4 I4 ∞ (zk D k j) := by
  have key : ∀ (P : PointedDisk) (θ : S1), ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun x : P.Dec => θ +ᵥ x) := by
    intro P θ
    have x₀ : P.Dec := Classical.arbitrary _
    have h := (decDiffeo x₀).symm.contMDiff.comp
      ((addDiffeo θ).contMDiff.comp (decDiffeo x₀).contMDiff)
    convert h using 1
    funext x
    change _ = (decDiffeo x₀).symm (decDiffeo x₀ x + θ)
    rw [decDiffeo_symm_apply, decDiffeo_apply, add_comm, add_vadd, vsub_vadd]
  exact contMDiff_id.prodMap ((key _ _).prodMap (contMDiff_id.prodMap (key _ _)))

/-- **Proposition 3.4.**  For `γ = ([γ], T, k)` and every `γ ∈ [γ]` the map
`φ_γ : ℝ × 𝕊_x × ℝ × 𝕊_y → S_γ` is a surjective local diffeomorphism, and the preimages of points are the
orbits of the free smooth action `j ∗ (c^x, x̂, c^y, ŷ) = (c^x, e^{2πij/k}x̂, c^y, e^{-2πij/k}ŷ)` of `ℤ_k`; they
have `k` elements. -/
theorem proposition_3_4 (D : DiskPair) (o : EmbeddedOrbit I Q) {γ : S1 → Q} (hγ : γ ∈ o.cls) :
    IsLocalDiffeomorph I4 I4 ∞ (phi D hγ) ∧ Surjective (phi D hγ) ∧
      (∀ a a', phi D hγ a = phi D hγ a' ↔ ∃ j : ZMod o.k, zk D o.k j a = a') ∧
      (∀ j : ZMod o.k, ContMDiff I4 I4 ∞ (zk D o.k j)) ∧
      (∀ (j : ZMod o.k) (a : DecPar D), zk D o.k j a = a → j = 0) ∧
      ∀ q, Nat.card {a // phi D hγ a = q} = o.k :=
  ⟨isLocalDiffeomorph_phi hγ, phi_surjective hγ, phi_eq_iff hγ, contMDiff_zk o.k,
    fun _ _ => zk_free o.k, card_fibre hγ⟩

section Unique

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {M : Type*} [TopologicalSpace M] [ChartedSpace G M]

/-- **The characterization of the smooth structure in Proposition 3.4**: if `e : S_γ → M` is a
bijection onto a manifold for which `e ∘ φ_γ` is a local diffeomorphism, for one `γ ∈ [γ]`, then `e` is a
diffeomorphism.  So there is only one smooth structure on the set `S_γ` for which `φ_γ` is a local
diffeomorphism. -/
theorem proposition_3_4_unique {γ : S1 → Q} (hγ : γ ∈ o.cls) (e : StdMaps D o ≃ M)
    (he : IsLocalDiffeomorph I4 J ∞ (e ∘ phi D hγ)) :
    ∃ Φ : StdMaps D o ≃ₘ⟮I4, J⟯ M, ⇑Φ = e :=
  ⟨(isLocalDiffeomorph_of_comp (isLocalDiffeomorph_phi hγ) (phi_surjective hγ)
    he).diffeomorphOfBijective e.bijective, rfl⟩

/-- Smooth maps out of `S_γ` are the maps `f` for which `f ∘ φ_γ` is smooth. -/
theorem contMDiff_stdMaps_iff {γ : S1 → Q} (hγ : γ ∈ o.cls) {f : StdMaps D o → M} :
    ContMDiff I4 J ∞ f ↔ ContMDiff I4 J ∞ (f ∘ phi D hγ) :=
  contMDiff_iff_comp (isLocalDiffeomorph_phi hγ) (phi_surjective hγ)

end Unique

/-! ## 3. The quotient `Σ_{x,y} = (ℝ × 𝕊_x × ℝ × 𝕊_y)/ℤ_k` -/

variable (D) in
/-- The equivalence relation of the orbits of `ℤ_k`. -/
def zkSetoid (k : ℕ) [NeZero k] : Setoid (DecPar D) :=
  letI := zkAction D k
  AddAction.orbitRel (ZMod k) (DecPar D)

lemma zkSetoid_iff (k : ℕ) [NeZero k] (a a' : DecPar D) :
    (zkSetoid D k) a a' ↔ ∃ j : ZMod k, zk D k j a' = a := Iff.rfl

variable (D) in
/-- **The quotient `Σ_{x,y}`** of `ℝ × 𝕊_x × ℝ × 𝕊_y` by `ℤ_k`, with the quotient topology. -/
def Sig (k : ℕ) [NeZero k] : Type := Quotient (zkSetoid D k)

instance (k : ℕ) [NeZero k] : TopologicalSpace (Sig D k) :=
  inferInstanceAs (TopologicalSpace (Quotient (zkSetoid D k)))

variable (D) in
/-- The projection onto `Σ_{x,y}`. -/
def sigMk (k : ℕ) [NeZero k] (a : DecPar D) : Sig D k := Quotient.mk (zkSetoid D k) a

/-- The map `Σ_{x,y} → S_γ` induced by `φ_γ`; it is a bijection. -/
def sigEquiv {γ : S1 → Q} (hγ : γ ∈ o.cls) : Sig D o.k ≃ StdMaps D o :=
  Equiv.ofBijective (Quotient.lift (s := zkSetoid D o.k) (phi D hγ) (fun a a' h => by
      obtain ⟨j, hj⟩ := (zkSetoid_iff o.k a a').1 h
      exact ((phi_eq_iff hγ a' a).2 ⟨j, hj⟩).symm)) (by
    constructor
    · intro s s' h
      induction s using Quotient.ind with | _ a =>
      induction s' using Quotient.ind with | _ a' =>
      obtain ⟨j, hj⟩ := (phi_eq_iff hγ a' a).1 (Eq.symm h)
      exact Quotient.sound ((zkSetoid_iff o.k a a').2 ⟨j, hj⟩)
    · intro q
      obtain ⟨a, rfl⟩ := phi_surjective hγ q
      exact ⟨sigMk D o.k a, rfl⟩)

@[simp] lemma sigEquiv_sigMk {γ : S1 → Q} (hγ : γ ∈ o.cls) (a : DecPar D) :
    sigEquiv hγ (sigMk D o.k a) = phi D hγ a := rfl

/-- The induced map is a homeomorphism for the quotient topology. -/
def sigHomeo {γ : S1 → Q} (hγ : γ ∈ o.cls) : Sig D o.k ≃ₜ StdMaps D o :=
  (sigEquiv hγ).toHomeomorphOfContinuousOpen
    (continuous_quot_lift _ (isLocalDiffeomorph_phi hγ).contMDiff.continuous) (by
      intro U hU
      have hp : IsOpen (sigMk D o.k ⁻¹' U) := hU.preimage continuous_quotient_mk'
      have h := (isLocalDiffeomorph_phi hγ).isOpenMap _ hp
      convert h using 1
      ext q
      constructor
      · rintro ⟨s, hs, rfl⟩
        induction s using Quotient.ind with | _ a =>
        exact ⟨a, hs, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨sigMk D o.k a, ha, rfl⟩)

/-- **The induced map `Σ_{x,y} → S_γ` is a diffeomorphism** (Proposition 3.4), for every smooth
structure on the quotient `Σ_{x,y}` for which the projection is a local diffeomorphism (the one obtained
by dividing out the action). -/
theorem sigDiffeo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*}
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [ChartedSpace G (Sig D o.k)]
    (h : IsLocalDiffeomorph I4 J ∞ (sigMk D o.k)) {γ : S1 → Q} (hγ : γ ∈ o.cls) :
    ∃ Φ : Sig D o.k ≃ₘ⟮J, I4⟯ StdMaps D o, ⇑Φ = sigEquiv hγ := by
  have hs : Surjective (sigMk D o.k) := Quotient.mk_surjective
  exact ⟨(isLocalDiffeomorph_of_comp h hs (f := sigEquiv hγ)
    (isLocalDiffeomorph_phi hγ)).diffeomorphOfBijective (sigEquiv hγ).bijective, rfl⟩

/-- Such a smooth structure on the quotient exists. -/
theorem exists_sig_structure (D : DiskPair) (o : EmbeddedOrbit I Q) :
    ∃ _ : ChartedSpace H4 (Sig D o.k),
      IsManifold I4 ∞ (Sig D o.k) ∧ IsLocalDiffeomorph I4 I4 ∞ (sigMk D o.k) := by
  obtain ⟨γ, hγ⟩ := o.nonempty_cls
  let _ := Transport.chartedSpace (H := H4) (sigHomeo (D := D) hγ)
  refine ⟨inferInstance, Transport.isManifold (sigHomeo (D := D) hγ), ?_⟩
  have h := isLocalDiffeomorph_comp (Transport.diffeo (I := I4) (n := ∞)
    (sigHomeo (D := D) hγ)).symm.isLocalDiffeomorph (isLocalDiffeomorph_phi hγ)
  convert h using 1
  funext a
  exact ((sigHomeo (D := D) hγ).symm_apply_apply (sigMk D o.k a)).symm

/-! ## 4. `S_γ` as an M-polyfold -/

variable (D o) in
/-- **`S_γ` as an M-polyfold**: the finite-dimensional manifold `S_γ` with the constant
sc-structure. -/
def stdPolyfold : Polyfold.MPolyfold (StdMaps D o) :=
  GWMemoir.manifoldMPolyfold I4 (StdMaps D o) (Homeomorph.refl _)

/-- Every standard map is a smooth point. -/
theorem stdPolyfold_smoothSet : (stdPolyfold D o).smoothSet = univ :=
  GWMemoir.manifoldMPolyfold_smoothSet _

/-! ## 5. The action of the automorphism group -/

/-- The triple `(q^x ∘ g⁻¹, [Tg·x̂, Tg·ŷ], q^y ∘ g⁻¹)`. -/
def pushTriple (g : D.Aut) (q : Triple D Q) : Triple D Q :=
  (q.1 ∘ (autPunct g.1).symm, g • q.2.1, q.2.2 ∘ (autPunct g.2).symm)

lemma pushTriple_stdTriple (g : D.Aut) (γ : S1 → Q) (a : DecPar D) :
    pushTriple g (stdTriple o γ a) =
      stdTriple o γ (a.1, g.1 • a.2.1, a.2.2.1, g.2 • a.2.2.2) := by
  rw [← isStdFor_iff]
  refine ⟨rfl, fun p => ?_, fun p => ?_⟩
  · change (stdTriple o γ a).1 ((autPunct g.1).symm _) = _
    rw [sigmaP_smul, Homeomorph.symm_apply_apply]
    exact (isStdFor_stdTriple γ a).fst p
  · change (stdTriple o γ a).2.2 ((autPunct g.2).symm _) = _
    rw [sigmaN_smul, Homeomorph.symm_apply_apply]
    exact (isStdFor_stdTriple γ a).snd p

/-- `g ∗ (q^x, [x̂, ŷ], q^y)` as a standard map. -/
def pushStd (g : D.Aut) (q : StdMaps D o) : StdMaps D o :=
  ⟨pushTriple g q.1, by
    obtain ⟨q, γ, hγ, cx, x, cy, y, h⟩ := q
    refine ⟨γ, hγ, cx, g.1 • x, cy, g.2 • y, isStdFor_iff.2 ?_⟩
    exact (congrArg (pushTriple g) (isStdFor_iff.1 h)).trans
      (pushTriple_stdTriple g γ (cx, x, cy, y))⟩

lemma pushStd_phi (g : D.Aut) {γ : S1 → Q} (hγ : γ ∈ o.cls) (a : DecPar D) :
    pushStd g (phi D hγ a) = phi D hγ (a.1, g.1 • a.2.1, a.2.2.1, g.2 • a.2.2.2) :=
  Subtype.ext (pushTriple_stdTriple g γ a)

/-- **The action of the automorphism group on `S_γ`**:
`g ∗ (q^x, [x̂, ŷ], q^y) = (q^x ∘ g⁻¹, [Tg·x̂, Tg·ŷ], q^y ∘ g⁻¹)`. -/
instance : MulAction D.Aut (StdMaps D o) where
  smul := pushStd
  one_smul q := by
    obtain ⟨γ, hγ⟩ := o.nonempty_cls
    obtain ⟨a, rfl⟩ := phi_surjective hγ q
    change pushStd 1 _ = _
    rw [pushStd_phi, Prod.fst_one, Prod.snd_one, one_smul, one_smul]
  mul_smul g g' q := by
    obtain ⟨γ, hγ⟩ := o.nonempty_cls
    obtain ⟨a, rfl⟩ := phi_surjective hγ q
    change pushStd _ _ = pushStd _ (pushStd _ _)
    rw [pushStd_phi, pushStd_phi, pushStd_phi, Prod.fst_mul, Prod.snd_mul, mul_smul, mul_smul]

lemma coe_smul_std (g : D.Aut) (q : StdMaps D o) :
    (g • q).1 = (q.1.1 ∘ (autPunct g.1).symm, g • q.1.2.1, q.1.2.2 ∘ (autPunct g.2).symm) := rfl

/-- **The action corresponds under `φ_γ` to `(c^x, x̂, c^y, ŷ) ↦ (c^x, Tg·x̂, c^y, Tg·ŷ)`.** -/
theorem smul_phi (g : D.Aut) {γ : S1 → Q} (hγ : γ ∈ o.cls) (a : DecPar D) :
    g • phi D hγ a = phi D hγ (a.1, g.1 • a.2.1, a.2.2.1, g.2 • a.2.2.2) := pushStd_phi g hγ a

/-- **The action in the coordinates of `Ξ`**: `(R_θ, R_θ')` maps `(c^x, c^y, m, ϑ)` to
`(c^x, c^y, m + kθ, ϑ - θ - θ')`. -/
theorem rot₂_smul_xi {γ₀ : S1 → Q} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)
    (θ θ' : S1) (u : ℝ × ℝ × S1 × S1) :
    D.rot₂ θ θ' • xi hγ₀ x₀ y₀ u =
      xi hγ₀ x₀ y₀ (u.1, u.2.1, u.2.2.1 + o.k • θ, u.2.2.2 - θ - θ') := by
  rw [xi_apply, xiFun, smul_phi]
  change phi D _ (u.1, (rot θ : D.X.Aut) • x₀, u.2.1, (rot θ' : D.Y.Aut) • ((-u.2.2.2) +ᵥ y₀)) = _
  rw [rot_smul, rot_smul, ← add_vadd, phi_shift_eq_xi hγ₀ x₀ y₀, xi_apply]
  congr 4; abel

/-- **The action of the automorphism group on `S_γ` is smooth**, jointly in the automorphism and the
standard map; the group is identified with `S¹ × S¹` by `(θ, θ') ↦ (R_θ, R_θ')` (`autEquiv`). -/
theorem contMDiff_rot₂_smul :
    ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I4) I4 ∞
      (fun p : (S1 × S1) × StdMaps D o => D.rot₂ p.1.1 p.1.2 • p.2) := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  let x₀ : D.X.Dec := Classical.arbitrary _
  let y₀ : D.Y.Dec := Classical.arbitrary _
  let Ξ := xiDiffeo hγ₀ x₀ y₀
  let K := (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I4
  have hu : ContMDiff K I4 ∞ (fun p : (S1 × S1) × StdMaps D o => Ξ.symm p.2) :=
    Ξ.symm.contMDiff.comp contMDiff_snd
  have h1 : ContMDiff K 𝓘(ℝ, ℝ) ∞ (fun p : (S1 × S1) × StdMaps D o => p.1.1) :=
    contMDiff_fst.comp contMDiff_fst
  have h2 : ContMDiff K 𝓘(ℝ, ℝ) ∞ (fun p : (S1 × S1) × StdMaps D o => p.1.2) :=
    contMDiff_snd.comp contMDiff_fst
  have a1 : ContMDiff K 𝓘(ℝ, ℝ) ∞ (fun p : (S1 × S1) × StdMaps D o => (Ξ.symm p.2).1) :=
    contMDiff_fst.comp hu
  have a2 : ContMDiff K 𝓘(ℝ, ℝ) ∞ (fun p : (S1 × S1) × StdMaps D o => (Ξ.symm p.2).2.1) :=
    contMDiff_fst.comp (contMDiff_snd.comp hu)
  have a3 : ContMDiff K 𝓘(ℝ, ℝ) ∞ (fun p : (S1 × S1) × StdMaps D o => (Ξ.symm p.2).2.2.1) :=
    contMDiff_fst.comp (contMDiff_snd.comp (contMDiff_snd.comp hu))
  have a4 : ContMDiff K 𝓘(ℝ, ℝ) ∞ (fun p : (S1 × S1) × StdMaps D o => (Ξ.symm p.2).2.2.2) :=
    contMDiff_snd.comp (contMDiff_snd.comp (contMDiff_snd.comp hu))
  have hk : ContMDiff K 𝓘(ℝ, ℝ) ∞ (fun p : (S1 × S1) × StdMaps D o => o.k • p.1.1) :=
    (contMDiff_nsmul o.k).comp h1
  have b3 : ContMDiff K 𝓘(ℝ, ℝ) ∞
      (fun p : (S1 × S1) × StdMaps D o => (Ξ.symm p.2).2.2.1 + o.k • p.1.1) := a3.add hk
  have b4 : ContMDiff K 𝓘(ℝ, ℝ) ∞
      (fun p : (S1 × S1) × StdMaps D o => (Ξ.symm p.2).2.2.2 - p.1.1 - p.1.2) := (a4.sub h1).sub h2
  have h := Ξ.contMDiff.comp (a1.prodMk (a2.prodMk (b3.prodMk b4)))
  convert h using 1
  funext p
  obtain ⟨u, hu'⟩ := Ξ.surjective p.2
  have e1 : p.2 = xi hγ₀ x₀ y₀ u := hu'.symm.trans (xiDiffeo_apply hγ₀ x₀ y₀ u)
  have e2 : Ξ.symm p.2 = u := by rw [← hu']; exact Ξ.symm_apply_apply u
  change _ = Ξ (_, _, _, _)
  rw [e2, e1, rot₂_smul_xi]
  exact (xiDiffeo_apply hγ₀ x₀ y₀ _).symm

/-- Each automorphism acts on `S_γ` by a smooth map. -/
theorem contMDiff_smul_std (g : D.Aut) : ContMDiff I4 I4 ∞ (fun q : StdMaps D o => g • q) := by
  obtain ⟨θ, θ', rfl⟩ := exists_rot₂_eq g
  have h1 : ContMDiff I4 ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I4) ∞
      (fun q : StdMaps D o => (((θ, θ') : S1 × S1), q)) := contMDiff_const.prodMk contMDiff_id
  have h2 := (contMDiff_rot₂_smul (D := D) (o := o)).comp h1
  have e : (fun q : StdMaps D o => D.rot₂ θ θ' • q) =
      (fun p : (S1 × S1) × StdMaps D o => D.rot₂ p.1.1 p.1.2 • p.2) ∘
        (fun q : StdMaps D o => (((θ, θ') : S1 × S1), q)) := rfl
  rw [e]
  exact h2

/-- Each automorphism acts on the M-polyfold `S_γ` by an sc-smooth map. -/
theorem isScSmoothMap_smul (g : D.Aut) :
    (stdPolyfold D o).IsScSmoothMap (stdPolyfold D o) (fun q => g • q) :=
  GWMemoir.p1ev_isScSmoothMap_of_contMDiff (Homeomorph.refl _) (Homeomorph.refl _)
    (contMDiff_smul_std g)

end SFT
