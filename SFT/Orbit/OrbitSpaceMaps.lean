import SFT.Orbit.OrbitComposition
import SFT.Orbit.StandardMapsExample

/-!
# The map `Z_D(ℝ × ℝᴺ, γ̄) → Z_D(ℝ × ℝᴹ, γ̄')` induced by a smooth map `f : ℝᴺ → ℝᴹ`

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Proposition 3.9 and Proposition D.2.

* **`OrbitMap o o'`**: the smooth maps `f : ℝᴺ → ℝᴹ` with `f ∘ γ ∈ [γ']` for one (equivalently, by
  `OrbitMap.mem`, for every) `γ ∈ [γ]`, where the orbits have the same `T`, `k` and `δ`; `OrbitMap.id`,
  `OrbitMap.comp`; `WeightedOrbit.map`, `OrbitMap.toMap`: the case that `f ∘ γ` is an embedding and
  `[γ'] = [f ∘ γ]`; `cubeOrbitMap`: an example.
* `mapTriple f (ũ^x, [x̂, ŷ], ũ^y) = (f̃ ∘ ũ^x, [x̂, ŷ], f̃ ∘ ũ^y)`, `f̃ = Id × f`.
* **`IsZD.map`** (Proposition D.2): `mapTriple f` maps `Z_D^{k,d}(ℝ × ℝᴺ, γ)` to `Z_D^{k,d}(ℝ × ℝᴹ, γ')` for all `k ≥ 2`,
  `d > 0`.
* **`OrbitMap.mapZD`** and **`proposition_3_9`**: the induced map `f̃_* : Z_D(γ̄) → Z_D(γ̄')` is sc-smooth.  It is
  smooth on every level: in the coverings `ℝ⁴ × H^{3,δ} → Z_D` it is `(p, h) ↦ (p, G(p, h))` with an ssc-smooth map
  `G` (`exists_map_cover`).  In particular it does not change `c^x`, `c^y`, the phase and the angle.
* **`mapZD_id`**, **`mapZD_comp`**: functoriality; `mapZD_smul`: `f̃_*` commutes with the automorphisms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

variable {N M L : ℕ} {D : DiskPair}

/-! ## 1. Maps between weighted periodic orbits -/

lemma EmbeddedOrbit.contDiff (o : OrbitRN N) {γ : S1 → RN N} (h : γ ∈ o.cls) :
    ContDiff ℝ ∞ fun t : ℝ => γ t := contMDiff_iff_contDiff.1 (o.isLoopEmbedding h).smooth

/-- **The assumption of Proposition 3.9**: a smooth map `f : ℝᴺ → ℝᴹ` with `f ∘ γ ∈ [γ']`, for two orbits
with the same period, covering number and weights. -/
structure OrbitMap (o : WOrbitRN N) (o' : WOrbitRN M) where
  /-- The map `ℝᴺ → ℝᴹ`. -/
  f : RN N → RN M
  smooth : ContDiff ℝ ∞ f
  T_eq : o'.T = o.T
  k_eq : o'.k = o.k
  δ_eq : o'.δ = o.δ
  maps : ∃ γ ∈ o.cls, f ∘ γ ∈ o'.cls

namespace OrbitMap

variable {o : WOrbitRN N} {o' : WOrbitRN M} {o'' : WOrbitRN L}

/-- `f ∘ γ ∈ [γ']` for every `γ ∈ [γ]`. -/
lemma mem (F : OrbitMap o o') {γ : S1 → RN N} (h : γ ∈ o.cls) : F.f ∘ γ ∈ o'.cls := by
  obtain ⟨γ₁, h₁, h₂⟩ := F.maps
  obtain ⟨θ, rfl⟩ := o.exists_shift h₁ h
  exact o'.shift_mem h₂ θ

/-- The identity. -/
def id (o : WOrbitRN N) : OrbitMap o o where
  f := _root_.id
  smooth := contDiff_id
  T_eq := rfl
  k_eq := rfl
  δ_eq := rfl
  maps := by
    obtain ⟨γ, h⟩ := o.nonempty_cls
    exact ⟨γ, h, h⟩

/-- The composition. -/
def comp (F' : OrbitMap o' o'') (F : OrbitMap o o') : OrbitMap o o'' where
  f := F'.f ∘ F.f
  smooth := F'.smooth.comp F.smooth
  T_eq := F'.T_eq.trans F.T_eq
  k_eq := F'.k_eq.trans F.k_eq
  δ_eq := F'.δ_eq.trans F.δ_eq
  maps := by
    obtain ⟨γ, h⟩ := o.nonempty_cls
    exact ⟨γ, h, F'.mem (F.mem h)⟩

end OrbitMap

/-- The weighted orbit `([f ∘ γ], T, k, δ)`, for a map `f` such that `f ∘ γ` is an embedding. -/
def WeightedOrbit.map (o : WOrbitRN N) (f : RN N → RN M)
    (hf : ∀ γ ∈ o.cls, IsLoopEmbedding 𝓘(ℝ, RN M) (f ∘ γ)) : WOrbitRN M where
  toEmbeddedOrbit := o.toEmbeddedOrbit.map 𝓘(ℝ, RN M) f hf
  δ := o.δ
  δ_pos := o.δ_pos
  δ_mono := o.δ_mono

/-- A smooth map `f` such that `f ∘ γ` is an embedding is a map from `γ̄` to `([f ∘ γ], T, k, δ)`. -/
def OrbitMap.toMap (o : WOrbitRN N) {f : RN N → RN M} (hs : ContDiff ℝ ∞ f)
    (hf : ∀ γ ∈ o.cls, IsLoopEmbedding 𝓘(ℝ, RN M) (f ∘ γ)) : OrbitMap o (o.map f hf) where
  f := f
  smooth := hs
  T_eq := rfl
  k_eq := rfl
  δ_eq := rfl
  maps := by
    obtain ⟨γ, h⟩ := o.nonempty_cls
    exact ⟨γ, h, γ, h, rfl⟩

/-- **Example**: the nonlinear map `v ↦ |v|²v` of `ℝ²` preserves the unit circle. -/
def cubeOrbitMap {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    OrbitMap (circleOrbitW hT hk) (circleOrbitW hT hk) where
  f v := ‖v‖ ^ 2 • v
  smooth := (contDiff_norm_sq ℝ).smul contDiff_id
  T_eq := rfl
  k_eq := rfl
  δ_eq := rfl
  maps := by
    refine ⟨circleLoop, ⟨0, shiftLoop_zero _⟩, ⟨0, ?_⟩⟩
    funext t
    have h : ‖circleLoop t‖ = 1 := by
      rw [circleLoop, LinearIsometryEquiv.norm_map, norm_cis]
    simp [h]

/-! ## 2. The induced map on `Z_D` -/

/-- `(ũ^x, [x̂, ŷ], ũ^y) ↦ (f̃ ∘ ũ^x, [x̂, ŷ], f̃ ∘ ũ^y)`, `f̃ = Id × f`. -/
def mapTriple {A B : Type*} (f : A → B) (u : Triple D A) : Triple D B :=
  (tmap f ∘ u.1, u.2.1, tmap f ∘ u.2.2)

/-- **Proposition D.2** for `Z_D`: `f̃` maps `Z_D^{k,d}(ℝ × ℝᴺ, γ)` to `Z_D^{k,d}(ℝ × ℝᴹ, γ')` if `f ∘ γ ∈ [γ']` for `γ ∈ [γ]`, and
`T`, `k` agree. -/
theorem IsZD.map {o : OrbitRN N} {o' : OrbitRN M} {d : ℝ} (hd : 0 ≤ d) {k : ℕ} (hk : 2 ≤ k)
    {f : RN N → RN M} (hf : ContDiff ℝ ∞ f) (hT : o'.T = o.T) (hk' : o'.k = o.k)
    (hγ : ∀ γ ∈ o.cls, f ∘ γ ∈ o'.cls) {u : Triple D (RN N)} (hu : IsZD o hd hk u) :
    IsZD o' hd hk (mapTriple f u) := by
  obtain ⟨x, y, h1, ⟨γ, hc, c, h2⟩, ⟨γ', hc', c', h3⟩, p, h4, h5⟩ := hu
  refine ⟨x, y, h1, ⟨f ∘ γ, hγ γ hc, c, h2.map halfPos measurableSet_Ioi hd hk hT hk' hf (o.contDiff hc)⟩,
    ⟨f ∘ γ', hγ γ' hc', c', h3.map halfNeg measurableSet_Iio hd hk hT hk' hf (o.contDiff hc')⟩,
    f p, ?_, ?_⟩
  · exact (hf.continuous.tendsto p).comp h4
  · exact (hf.continuous.tendsto p).comp h5

namespace OrbitMap

variable {o : WOrbitRN N} {o' : WOrbitRN M} {o'' : WOrbitRN L}

variable (D) in
/-- **The induced map `f̃_* : Z_D(ℝ × ℝᴺ, γ̄) → Z_D(ℝ × ℝᴹ, γ̄')`**,
`(ũ^x, [x̂, ŷ], ũ^y) ↦ (f̃ ∘ ũ^x, [x̂, ŷ], f̃ ∘ ũ^y)`. -/
def mapZD (F : OrbitMap o o') (u : ZD D o) : ZD D o' :=
  ⟨mapTriple F.f u.1, by
    have h := IsZD.map o.δ_pos.le (by norm_num : 2 ≤ 3) F.smooth F.T_eq F.k_eq
      (fun γ hγ => F.mem hγ) u.2
    have e : o.δ 0 = o'.δ 0 := by rw [F.δ_eq]
    simpa only [e] using h⟩

@[simp] lemma coe_mapZD (F : OrbitMap o o') (u : ZD D o) :
    (F.mapZD D u).1 = mapTriple F.f u.1 := rfl

/-- **`(Id)_* = Id`.** -/
@[simp] theorem mapZD_id : (OrbitMap.id o).mapZD D = _root_.id := rfl

/-- **`(f' ∘ f)_* = f'_* ∘ f_*`.** -/
theorem mapZD_comp (F' : OrbitMap o' o'') (F : OrbitMap o o') :
    (F'.comp F).mapZD D = F'.mapZD D ∘ F.mapZD D := rfl

/-- `f̃_*` commutes with the automorphisms of the disk pair. -/
theorem mapZD_smul (F : OrbitMap o o') (g : D.Aut) (u : ZD D o) :
    F.mapZD D (g • u) = g • F.mapZD D u := rfl

/-- `exists_orbitComp` for the two orbits. -/
lemma exists_comp (F : OrbitMap o o') {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) :
    ∃ G : (coverSc o) 0 → (WeightedOrbit.sc o') 0,
      SscSmooth G ∧ ∀ (p : Par4) (h : (WeightedOrbit.sc o) 0),
        (∀ z : HalfP, valP (G (p, h)) z =
          tmap F.f ((0, γ₀ (o.k • z.2 + (p.2.2.1 : S1))) + valP h z) -
            tmap F.f (0, γ₀ (o.k • z.2 + (p.2.2.1 : S1)))) ∧
        (∀ z : HalfN, valN (G (p, h)) z =
          tmap F.f ((0, γ₀ (o.k • z.2 + (p.2.2.1 : S1) + o.k • (p.2.2.2 : S1))) + valN h z) -
            tmap F.f (0, γ₀ (o.k • z.2 + (p.2.2.1 : S1) + o.k • (p.2.2.2 : S1)))) := by
  obtain ⟨f, hs, -, -, hδ, -⟩ := F
  obtain ⟨o', δ', p', m'⟩ := o'
  change δ' = o.δ at hδ
  subst hδ
  exact exists_orbitComp hs (o.contDiff hγ₀) o.k o.δ o.δ_pos.le o.δ_mono

/-- **`f̃_*` in the coverings `ℝ⁴ × H^{3,δ} → Z_D`**: `(p, h) ↦ (p, G(p, h))` with an ssc-smooth map `G`. -/
theorem exists_map_cover (F : OrbitMap o o') {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec)
    (y₀ : D.Y.Dec) : ∃ G : (coverSc o) 0 → (WeightedOrbit.sc o') 0, SscSmooth G ∧
      ∀ a : (coverSc o) 0, F.mapZD D (orbitCover hγ₀ x₀ y₀ a) =
        orbitCover (F.mem hγ₀) x₀ y₀ (a.1, G a) := by
  obtain ⟨G, h1, h2⟩ := F.exists_comp hγ₀
  refine ⟨G, h1, fun ⟨p, h⟩ => zd_ext x₀ y₀ (fun z => ?_) rfl (fun z => ?_)⟩
  · rw [orbitCover_fst, (h2 p h).1 z, F.T_eq, F.k_eq]
    change tmap F.f ((orbitCover hγ₀ x₀ y₀ (p, h)).1.1 (sigmaP x₀ z)) = _
    rw [orbitCover_fst, tmap_translate]
    refine Prod.ext ?_ ?_ <;> simp [tmap]
  · rw [orbitCover_snd, (h2 p h).2 z, F.T_eq, F.k_eq]
    change tmap F.f ((orbitCover hγ₀ x₀ y₀ (p, h)).1.2.2 (sigmaN y₀ z)) = _
    rw [orbitCover_snd, tmap_translate]
    refine Prod.ext ?_ ?_ <;> simp [tmap]

/-- `(p, h) ↦ (p, G(p, h))` is ssc-smooth. -/
lemma sscSmooth_graph {G : (coverSc o) 0 → (WeightedOrbit.sc o') 0} (h : SscSmooth G) :
    SscSmooth (E := coverSc o) (F := coverSc o') fun a => (a.1, G a) :=
  (sscSmooth_op (fstSc (ScBanach.const Par4) (WeightedOrbit.sc o))).pair h

variable (D) in
/-- **Proposition 3.9**: for a smooth `f : ℝᴺ → ℝᴹ` with `f ∘ γ ∈ [γ']` and orbits with equal `T`, `k`, `δ`, the
induced map `f̃_* : Z_D(ℝ × ℝᴺ, γ̄) → Z_D(ℝ × ℝᴹ, γ̄')` is sc-smooth.  For the smoothness on every level see
`exists_map_cover`. -/
theorem proposition_3_9 (F : OrbitMap o o') :
    (zdPolyfold D o).IsScSmoothMap (zdPolyfold D o') (F.mapZD D) := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  let x₀ : D.X.Dec := Classical.arbitrary _
  let y₀ : D.Y.Dec := Classical.arbitrary _
  obtain ⟨G, h1, h2⟩ := F.exists_map_cover hγ₀ x₀ y₀
  rw [isScSmoothMap_iff_cover hγ₀ x₀ y₀]
  have h3 := MPolyfold.IsScSmoothMap.comp
    (isLocalScDiffeo_orbitCover (F.mem hγ₀) x₀ y₀).isScSmoothMap (sscSmooth_graph h1).isScSmoothMap
  exact h3.congr fun a _ => (h2 a).symm

/-- `f̃_*` preserves every level. -/
theorem mapZD_mem_levelSet (F : OrbitMap o o') {m : ℕ} {u : ZD D o}
    (hu : u ∈ (zdPolyfold D o).levelSet m) : F.mapZD D u ∈ (zdPolyfold D o').levelSet m := by
  rw [mem_levelSet_zd] at hu ⊢
  rw [coe_mapZD]
  have h := IsZD.map (δ_nonneg o.δ o.δ_pos.le o.δ_mono m) (two_le_three_add m) F.smooth F.T_eq
    F.k_eq (fun γ hγ => F.mem hγ) hu
  have e : o.δ m = o'.δ m := by rw [F.δ_eq]
  simpa only [e] using h

end OrbitMap

end SFT
