import SFT.Orbit.SeveralOrbits
import SFT.Orbit.PeriodicOrbitWeighted
import SFT.EllipsoidOrbits

/-!
# The M-polyfold of maps near a broken periodic orbit in a manifold: the statements

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Propositions 3.26 (= 3.66), Theorem 3.28, Theorem 3.67, Definition D.4 and
Theorem 3.68.  This file collects the statements; the proofs are in the other files of this folder.

* **`proposition_3_26`**: smooth maps `ℝᴺ → ℝᴹ` which respect the orbits induce sc-smooth maps.
* **`definition_D_4`**: the classes of maps into `ℝ × Q` do not depend on the proper embedding.
* **`theorem_3_28`**, **`theorem_3_28_functor`**: `Y(ℝ × Q, γ̄)` as a sub-M-polyfold of `Y(ℝ × ℝᴺ, φ_*γ̄)`, independent of `φ`; functoriality.
* **`theorem_3_67`**, **`theorem_3_28_boundary`**, **`theorem_3_28_actions`**: `r̄`, `ā`; tameness, the degeneracy index and the two parts;
  the actions of `ℝ` and of the disk pair.
* **`interface_retraction`**: the retraction `K ∘ ℛ̃_* ∘ ⊕̄` at an interface, for local models of whole curves.
* `theorem_3_68` (several orbits) is in `SFT.Orbit.SeveralOrbits`.
* `example`s: Reeb orbits of the irrational ellipsoid, `k = 1` and `k = 2`; an orbit in a manifold which is not compact; two orbits.

## What to compare with the text

| here | text |
|---|---|
| `HasProperEmbedding E Q` | the assumption on `Q` in Definition 3.27: there is a proper embedding into some `ℝᴺ` |
| `o : WeightedOrbit 𝓘(ℝ, E) Q` | the weighted periodic orbit `γ̄` in `Q`: `[γ]`, `T > 0`, `k ≥ 1`, weights `0 < δ₀ < δ₁ < …` |
| `PwMap o o'` | the morphisms of the category of Definition 3.27 |
| `o.emb hφ` | `φ_*γ̄ = ([φ ∘ γ], T, k, δ)` |
| `ClassZ o hφ`, `ClassX o hφ` | the class of maps into `ℝ × Q`, tested with `φ` (Definition D.4) |
| `ZQ D o`, `XQ D o`, `YQ D o` | `Z_D(ℝ × Q, γ̄)`, `Ẋ_D(ℝ × Q)`, `Y_D(ℝ × Q, γ̄) = ({0} × Z_D) ⊔ (0,1) × Ẋ_D` |
| `embQ hφ hβ` | `(Id × φ)_* : Y(ℝ × Q, γ̄) → Y(ℝ × ℝᴺ, φ_*γ̄)` |
| `valSet hβ (range φ)` | `Σ_φ`, the elements of `Y(ℝ × ℝᴺ, φ_*γ̄)` with values in `ℝ × φ(Q)` |
| `yqPolyfold D o` | the M-polyfold `Y_D(ℝ × Q, γ̄)` |
| `rQ`, `aDecQ`, `aQ` | `r̄`, `ā_d`, `ā` |
| `YΓ D o`, `yΓPolyfold D o` | the pull-back of `∏ r̄_i` by the diagonal, for several orbits |

The text assumes in addition that `Q` is connected; this is not used here.  The set of the elements of `Y(ℝ × ℝᴺ, φ_*γ̄)` with values in
`ℝ × O₁`, for an open neighbourhood `O₁` of `φ(Q)`, is open; the text uses this without mentioning it, and it is `isOpen_valSet`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

/-! ## 1. Maps between Euclidean spaces -/

/-- **Proposition 3.26** (= 3.66).  Let `f : ℝᴺ → ℝᴹ` be smooth with `f ∘ γ ∈ [γ']`, and let `T`, `k`, `δ` agree.  Then
`f̃_* : Y(ℝ × ℝᴺ, γ̄) → Y(ℝ × ℝᴹ, γ̄')`, `f̃ = Id × f`, is sc-smooth.  It is `(0, u) ↦ (0, f̃ ∘ u)` and `(r, (a, w)) ↦ (r, (a, f̃ ∘ w))`, it is
functorial, and `r̄ ∘ f̃_* = r̄`, `ā ∘ f̃_* = ā`. -/
theorem proposition_3_26 {N M : ℕ} (D : DiskPair) {o : WOrbitRN N} {o' : WOrbitRN M} (F : OrbitMap o o') {β : ℝ → ℝ} (hβ : IsCutoff β) :
    (yPolyfold D o hβ).IsScSmoothMap (yPolyfold D o' hβ) (F.mapYD D hβ) ∧
    ((∀ u : ZD D o, ∃ u' : ZD D o', F.mapYD D hβ (YD.node hβ u) = YD.node hβ u' ∧ u'.1 = mapTriple F.f u.1) ∧
      ∀ z : XD D o hβ, ∃ z' : XDot D o' hβ, F.mapYD D hβ (YD.glued hβ z) = YD.glued hβ (z.1, z') ∧ XDot.par hβ z' = XDot.par hβ z.2 ∧
        ∀ p ∈ Z (XDot.par hβ z.2), XDot.map hβ z' p = tmap F.f (XDot.map hβ z.2 p)) ∧
    ((∀ y : YD D o hβ, (OrbitMap.id o).mapYD D hβ y = y) ∧ ∀ {L : ℕ} {o'' : WOrbitRN L} (F' : OrbitMap o' o'') (y : YD D o hβ),
      (F'.comp F).mapYD D hβ y = F'.mapYD D hβ (F.mapYD D hβ y)) ∧
    ∀ y : YD D o hβ, rBarY hβ (F.mapYD D hβ y) = rBarY hβ y ∧ aBarY hβ (F.mapYD D hβ y) = aBarY hβ y :=
  ⟨F.isScSmoothMap_mapYD hβ, ⟨fun _ => ⟨_, rfl, rfl⟩, fun z => ⟨F.mapXDot hβ z.2, rfl, rfl, fun _ hp => F.map_mapXDot hβ z.2 hp⟩⟩,
    ⟨OrbitMap.mapYD_id hβ, fun F' => F.mapYD_comp hβ F'⟩, fun y => ⟨F.rBarY_mapYD hβ y, F.aBarY_mapYD hβ y⟩⟩

/-- **The retraction at an interface.**  Let `f̃ = Id × f` with a smooth map `f : ℝᴺ → ℝᴺ`, and let `O ⊇ S`, `O` open, `f(O) ⊆ S`, `f = id` on
`S`, and `γ₀(S¹) ⊆ O`.  With the coretraction `K` of `⊕̄` near the broken orbits, `P = K ∘ f̃_* ∘ ⊕̄` is an sc-smooth retraction of an open subset
of `[0,1) × Z_D`, which contains the `(0, u)` with `u` in `ℝ × O`; it does not change `r`; it is a formula in the values of `u` near the punctures:
for `s ≤ R/2 - 1` it is `u ↦ f̃ ∘ u`, `R = φ(|a|)`; and its fixed points are the `K(y)` with `y` in `ℝ × S`. -/
theorem interface_retraction {N : ℕ} (D : DiskPair) {o : WOrbitRN N} (F : OrbitMap o o) {β : ℝ → ℝ} (hβ : IsCutoff β)
    {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (A : AveragingCoordinate (orbitLoop hγ₀)) {O S : Set (RN N)} (hO : IsOpen O) (h : range γ₀ ⊆ O)
    (hS : S ⊆ O) (hm : MapsTo F.f O S) (hf : ∀ x ∈ S, F.f x = x) :
    IsOpen (ifDom (D := D) hβ hγ₀ A F O) ∧
    (izPolyfold D o).IsScSmoothOn (izPolyfold D o) (ifRet hβ hγ₀ A F) (ifDom hβ hγ₀ A F O) ∧
    (∀ (r : Ico (0 : ℝ) 1) (u : ZD D o), (r : ℝ) = 0 → tripleIn O u.1 → (r, u) ∈ ifDom hβ hγ₀ A F O) ∧
    ∀ q ∈ ifDom (D := D) hβ hγ₀ A F O, ifRet hβ hγ₀ A F q ∈ ifDom hβ hγ₀ A F O ∧
      ifRet hβ hγ₀ A F (ifRet hβ hγ₀ A F q) = ifRet hβ hγ₀ A F q ∧ (ifRet hβ hγ₀ A F q).1 = q.1 ∧
      (ifRet hβ hγ₀ A F q = q ↔ corK hβ hγ₀ A (glueBar hβ q) = q ∧ glueBar hβ q ∈ valSet hβ S) ∧
      (∀ (x₀ : D.X.Dec) (p : HalfP), ((q.1 : ℝ) = 0 ∨ p.1.1 ≤ expProfile (aBar q).abs / 2 - 1) →
        (ifRet hβ hγ₀ A F q).2.1.1 (sigmaP x₀ p) = tmap F.f (q.2.1.1 (sigmaP x₀ p))) ∧
      ∀ (y₀ : D.Y.Dec) (p : HalfN), ((q.1 : ℝ) = 0 ∨ -p.1.1 ≤ expProfile (aBar q).abs / 2 - 1) →
        (ifRet hβ hγ₀ A F q).2.1.2.2 (sigmaN y₀ p) = tmap F.f (q.2.1.2.2 (sigmaN y₀ p)) :=
  ⟨isOpen_ifDom hβ hγ₀ A F hO h, isScSmoothOn_ifRet hβ hγ₀ A F hO h, fun _ _ hr hu => zero_mem_ifDom hβ hγ₀ A F hr hu, fun _ hq =>
    ⟨(ifRet_spec hβ hγ₀ A F hS hm hf hq).1, (ifRet_spec hβ hγ₀ A F hS hm hf hq).2.1, ifRet_r hβ hγ₀ A F hq.1,
      ifRet_eq_self_iff hβ hγ₀ A F hS hm hf hq, fun x₀ p hp => ifRet_fst hβ hγ₀ A F x₀ hq p hp,
      fun y₀ p hp => ifRet_snd hβ hγ₀ A F y₀ hq p hp⟩⟩

/-! ## 2. Manifolds -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {Q' : Type*} [TopologicalSpace Q'] [ChartedSpace E' Q']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {Q'' : Type*} [TopologicalSpace Q''] [ChartedSpace E'' Q'']
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ Q'] {N M : ℕ}

/-- **Definition D.4.**  For maps into `ℝ × Q` the classes of `Z_D` and of `Ẋ_D`, tested with a proper embedding `φ : Q → ℝᴺ`, do not depend
on `φ`. -/
theorem definition_D_4 {D : DiskPair} {o : WeightedOrbit 𝓘(ℝ, E) Q} {φ : Q → RN N} (hφ : IsProperEmbedding E φ) {φ' : Q → RN M}
    (hφ' : IsProperEmbedding E φ') : (∀ u : Triple D Q, ClassZ o hφ u ↔ ClassZ o hφ' u) ∧
      ∀ (a : D.GluePar) (w : Z a → ℝ × Q), a.abs ≠ 0 → (ClassX o hφ a w ↔ ClassX o hφ' a w) :=
  ⟨classZ_iff hφ hφ', fun _ w ha => classX_iff hφ hφ' ha w⟩

variable [HasProperEmbedding E Q] [HasProperEmbedding E' Q'] (D : DiskPair) (o : WeightedOrbit 𝓘(ℝ, E) Q)

/-- **Theorem 3.28**, the structure.  For every proper embedding `φ : Q → ℝᴺ` and every cut-off function `β`:
1. `Σ_φ`, the set of the elements of `Y(ℝ × ℝᴺ, φ_*γ̄)` with values in `ℝ × φ(Q)`, is the image of the injective map `(Id × φ)_*`;
2. `Σ_φ` is a sub-M-polyfold of `Y(ℝ × ℝᴺ, φ_*γ̄)`;
3. `(Id × φ)_* : Y(ℝ × Q, γ̄) → Σ_φ` is an sc-diffeomorphism, for one structure `yqPolyfold D o`, which depends neither on `φ` nor on `β`;
4. this is the only structure with this property, for any single `φ` and `β`. -/
theorem theorem_3_28 {φ : Q → RN N} (hφ : IsProperEmbedding E φ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    (Injective (embQ (D := D) (o := o) hφ hβ) ∧ range (embQ (D := D) (o := o) hφ hβ) = valSet hβ (range φ)) ∧
    ∃ hA : (yPolyfold D (o.emb hφ) hβ).IsSubMPolyfold (valSet hβ (range φ)),
      ((yqPolyfold D o).IsScDiffeoOn (subPolyfold hA) (embQEquiv hφ hβ) (embQEquiv hφ hβ).symm univ univ ∧
        ∀ y, (embQEquiv hφ hβ y).1 = embQ (D := D) (o := o) hφ hβ y) ∧
      ∀ R : MPolyfold (YQ D o), R.IsScDiffeoOn (subPolyfold hA) (embQEquiv hφ hβ) (embQEquiv hφ hβ).symm univ univ →
        (yqPolyfold D o).atlas.Equiv R.atlas :=
  ⟨⟨embQ_injective hφ hβ, range_embQ hφ hβ⟩, isSubMPolyfold_valSet_range D o hφ hβ, ⟨isScDiffeoOn_embQ hφ hβ, fun _ => rfl⟩,
    fun _ h => yqPolyfold_unique hφ hβ h⟩

variable {o} in
/-- **Theorem 3.28**, the functor.  A morphism `h : (Q, γ̄) → (Q', γ̄')` induces an sc-smooth map `h̃_*`, `h̃ = Id × h`, which is `u ↦ h̃ ∘ u`,
`(a, w) ↦ (a, h̃ ∘ w)`, and is functorial; read in proper embeddings `φ`, `φ'` it is the map of Proposition 3.26 for the extension `F.ext` of `h` to
the ambient spaces. -/
theorem theorem_3_28_functor {o' : WeightedOrbit 𝓘(ℝ, E') Q'} {o'' : WeightedOrbit 𝓘(ℝ, E'') Q''} [HasProperEmbedding E'' Q'']
    (F : PwMap o o') : (yqPolyfold D o).IsScSmoothMap (yqPolyfold D o') F.mapQ ∧
    ((∀ u : ZQ D o, ∃ u' : ZQ D o', F.mapQ (YQ.node u) = YQ.node u' ∧ u'.1 = mapTriple F.h u.1) ∧
      ∀ z : Ioo (0 : ℝ) 1 × XQ D o, ∃ z' : XQ D o', F.mapQ (YQ.glued z) = YQ.glued (z.1, z') ∧
        z'.1 = ⟨z.2.1.1, tmap F.h ∘ z.2.1.2⟩) ∧
    ((∀ y : YQ D o, (PwMap.id o).mapQ y = y) ∧ ∀ (F' : PwMap o' o'') (y : YQ D o), (F'.comp F).mapQ y = F'.mapQ (F.mapQ y)) ∧
    ∀ {φ : Q → RN N} (hφ : IsProperEmbedding E φ) {φ' : Q' → RN M} (hφ' : IsProperEmbedding E' φ') {β : ℝ → ℝ} (hβ : IsCutoff β)
      (y : YQ D o), embQ hφ' hβ (F.mapQ y) = (F.ext hφ hφ').mapYD D hβ (embQ hφ hβ y) :=
  ⟨isScSmoothMap_mapQ F, ⟨fun _ => ⟨_, rfl, rfl⟩, fun _ => ⟨_, rfl, rfl⟩⟩, ⟨PwMap.mapQ_id, fun F' => F'.mapQ_comp F⟩,
    fun hφ _ hφ' _ hβ => F.embQ_mapQ hφ hφ' hβ⟩

/-- **Theorem 3.67.**  `r̄ : Y(ℝ × Q, γ̄) → [0,1)` is sc-smooth and submersive, and `ā_d` and `ā = m ∘ ā_d` are sc-smooth (on `𝔹_D` in the
coordinates given by decorations `x̂₀`, `ŷ₀`). -/
theorem theorem_3_67 :
    ((yqPolyfold D o).IsScSmoothMap icoPolyfold rQ ∧ IsSubmersive (yqPolyfold D o) icoPolyfold rQ) ∧
    (yqPolyfold D o).IsScSmoothMap (decPolyfold D) aDecQ ∧ (∀ y : YQ D o, GluePar.mk (aDecQ y).1 (aDecQ y).2 = aQ y) ∧
    ∀ (x₀ : D.X.Dec) (y₀ : D.Y.Dec), (yqPolyfold D o).IsScSmoothMap (scPolyfold (ScBanach.const ℂ)) fun y => GluePar.coord x₀ y₀ (aQ y) :=
  ⟨⟨isScSmoothMap_rQ, isSubmersive_rQ⟩, isScSmoothMap_aDecQ, mk_aDecQ, isScSmoothMap_coord_aQ⟩

/-- **Tameness, degeneracy index and the two parts of `Y(ℝ × Q, γ̄)`**, as for `ℝᴺ` (Theorem 3.20, Proposition 3.23). -/
theorem theorem_3_28_boundary : (yqPolyfold D o).IsTame ∧
    (∀ y, (yqPolyfold D o).degIndex y = if (rQ y : ℝ) = 0 then 1 else 0) ∧
    (range (YQ.node (D := D) (o := o)) = {y | (rQ y : ℝ) = 0} ∧ IsClosed (range (YQ.node (D := D) (o := o))) ∧
      (yqPolyfold D o).IsSubMPolyfold (range (YQ.node (D := D) (o := o)))) ∧
    range (YQ.glued (D := D) (o := o)) = {y | 0 < (rQ y : ℝ)} ∧ IsOpen (range (YQ.glued (D := D) (o := o))) ∧
      Dense (range (YQ.glued (D := D) (o := o))) :=
  ⟨yqPolyfold_isTame, yqPolyfold_degIndex, ⟨range_nodeQ, isClosed_range_nodeQ, isSubMPolyfold_nodeQ⟩, range_gluedQ, isOpen_range_gluedQ,
    dense_range_gluedQ⟩

/-- **The actions on `Y(ℝ × Q, γ̄)`** of `ℝ`, by addition in the first component, and of the automorphism group of the disk pair are sc-smooth, and
`(Id × φ)_*` is equivariant. -/
theorem theorem_3_28_actions :
    ((realPolyfold.prod (yqPolyfold D o)).IsScSmoothMap (yqPolyfold D o) (fun x : ℝ × YQ D o => x.1 +ᵥ x.2) ∧
      ((autPolyfold D).prod (yqPolyfold D o)).IsScSmoothMap (yqPolyfold D o) (fun x : D.Aut × YQ D o => x.1 • x.2)) ∧
    ∀ {φ : Q → RN N} (hφ : IsProperEmbedding E φ) {β : ℝ → ℝ} (hβ : IsCutoff β) (y : YQ D o),
      (∀ c : ℝ, embQ hφ hβ (c +ᵥ y) = c +ᵥ embQ hφ hβ y) ∧ ∀ g : D.Aut, embQ hφ hβ (g • y) = g • embQ hφ hβ y :=
  ⟨⟨isScSmoothMap_vadd_yq, isScSmoothMap_smul_yq⟩, fun hφ _ hβ y => ⟨fun c => embQ_vadd hφ hβ c y, fun g => embQ_smul hφ hβ g y⟩⟩

/-- `Y(ℝ × Q, γ̄)` has points with `r = 0`, of degeneracy index `1`, and points with `r > 0`, of degeneracy index `0`. -/
theorem exists_degIndex_yq :
    (∃ y, (yqPolyfold D o).degIndex y = 1) ∧ ∃ y, (yqPolyfold D o).degIndex y = 0 := by
  have h := isSubmersive_rQ (D := D) (o := o)
  obtain ⟨y, hy⟩ := h.surjective ⟨0, le_rfl, one_pos⟩
  obtain ⟨y', hy'⟩ := h.surjective ⟨1 / 2, by norm_num, by norm_num⟩
  exact ⟨⟨y, by rw [yqPolyfold_degIndex, hy, if_pos rfl]⟩, y', by rw [yqPolyfold_degIndex, hy', if_neg (by norm_num)]⟩

/-! ## 3. Examples -/

section Examples

open Ellipsoid

lemma one_le_sqrt_two : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)

/-- **A weight sequence of the irrational ellipsoid** (Definition 18.21), for its compatible `J`: the weights `δ_m(γ)` are admissible for the
asymptotic operators of all periodic orbits `γ`, and smaller than `2π`. -/
def ellipsoidWeights : WeightSequence (ellCJ one_le_sqrt_two) := (exists_weightSequence _ (isNondegenerate_ell _ irrational_sqrt_two)).some

/-- **The Reeb orbit `([t ↦ (e^{2πit}, 0)], 2πk, k)` of the irrational ellipsoid**, `b = √2`, with the weights `δ_m(γ)` of `ellipsoidWeights`. -/
def ellipsoidOrbit {k : ℕ} (hk : 1 ≤ k) : WeightedOrbit 𝓘(ℝ, R3) S3 :=
  (circOrb one_le_sqrt_two k hk).weighted ((ellipsoidWeights.δ 0).pos (some ⟨_, isReebOrbit_circle one_le_sqrt_two k hk⟩))
    (ellipsoidWeights.strictMono _)

/-- The weights of `ellipsoidOrbit` are admissible for its asymptotic operator, and smaller than `2π`. -/
theorem ellipsoidOrbit_weights {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    IsAdmissibleWeight (ellCJ one_le_sqrt_two) (circOrb one_le_sqrt_two k hk) ((ellipsoidOrbit hk).δ m) ∧ (ellipsoidOrbit hk).δ m < 2 * Real.pi :=
  ⟨(ellipsoidWeights.δ m).admissible ⟨_, isReebOrbit_circle one_le_sqrt_two k hk⟩, (ellipsoidWeights.δ m).lt _⟩

/-- **Theorem 3.28 for Reeb orbits of a non-degenerate contact form on `S³`**, for the simply and the doubly covered orbit (`k = 1`, `k = 2`),
with admissible weights: the M-polyfold `Y(ℝ × S³, γ̄)` is tame, and the degeneracy indices `0` and `1` occur. -/
example : ∀ k, ∀ hk : 1 ≤ k, (k = 1 ∨ k = 2) → (ellSH one_le_sqrt_two).IsNondegenerate ∧
    IsReebOrbit (ellSH one_le_sqrt_two) (circOrb one_le_sqrt_two k hk) ∧ (ellipsoidOrbit hk).k = k ∧ (ellipsoidOrbit hk).T = 2 * Real.pi * k ∧
    (yqPolyfold stdPair (ellipsoidOrbit hk)).IsTame ∧ (∃ y, (yqPolyfold stdPair (ellipsoidOrbit hk)).degIndex y = 1) ∧
      ∃ y, (yqPolyfold stdPair (ellipsoidOrbit hk)).degIndex y = 0 :=
  fun k hk _ => ⟨isNondegenerate_ell _ irrational_sqrt_two, isReebOrbit_circle _ k hk, rfl, rfl, yqPolyfold_isTame, exists_degIndex_yq _ _⟩

/-- **Theorem 3.28 for a manifold which is not compact**: `S¹ × ℝ`, all `T > 0`, `k ≥ 1` and all weights. -/
example {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hδ : StrictMono δ) :
    ¬ CompactSpace (Tube ℝ) ∧ ∃ _ : HasProperEmbedding (ℝ × ℝ) (Tube ℝ), (yqPolyfold stdPair (exampleOrbitTube ℝ hT hk h0 hδ)).IsTame ∧
      (∃ y, (yqPolyfold stdPair (exampleOrbitTube ℝ hT hk h0 hδ)).degIndex y = 1) ∧
        ∃ y, (yqPolyfold stdPair (exampleOrbitTube ℝ hT hk h0 hδ)).degIndex y = 0 :=
  have h : HasProperEmbedding (ℝ × ℝ) (Tube ℝ) := .of_vectorSpace (isProperEmbedding_tubeEmb ℝ)
  ⟨not_compactSpace_tube ℝ, h, yqPolyfold_isTame, exists_degIndex_yq _ _⟩

/-- **Theorem 3.68 for two orbits**, the simply and the doubly covered Reeb orbit of the ellipsoid: there is a point with `r = 0`, and its
degeneracy index is `1`. -/
example : ∃ a : YΓ (fun _ : Fin 2 => stdPair) (fun i : Fin 2 => ellipsoidOrbit (k := i.1 + 1) (Nat.le_add_left 1 i.1)),
    (a.1.2 : ℝ) = 0 ∧ (yΓPolyfold _ _).degIndex a = 1 := by
  obtain ⟨⟨-, h⟩, -, -, -, h'⟩ := theorem_3_68.{0, 0, 0, 0} (fun _ : Fin 2 => stdPair)
    (fun i : Fin 2 => ellipsoidOrbit (k := i.1 + 1) (Nat.le_add_left 1 i.1))
  obtain ⟨a, ha⟩ := h.surjective ⟨0, le_rfl, one_pos⟩
  have h0 : (a.1.2 : ℝ) = 0 := congrArg Subtype.val ha
  exact ⟨a, h0, by rw [h', if_pos h0]⟩

end Examples

end SFT
