import SFT.Orbit.OrbitCutoff
import SFT.Orbit.OrbitSpaceMaps

/-!
# The map `Y(ℝ × ℝᴺ, γ̄) → Y(ℝ × ℝᴹ, γ̄')` induced by a smooth map `f : ℝᴺ → ℝᴹ`

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Proposition 3.26 (= 3.66); blueprint 13.2.

Let `F : OrbitMap o o'`: a smooth map `f` with `f ∘ γ ∈ [γ']` for `γ ∈ [γ]`, and `T`, `k`, `δ` agree; `f̃ = Id × f`.

* `mem_vSet_mapZD`, `aBar_mapZD`: `f̃_*` on `Z_D` preserves `V` and `a`.
* `OrbitMap.mapXDot`, **`OrbitMap.mapYD`**: `f̃_*(0, u) = (0, f̃_*(u))`, `f̃_*(r, (a, w)) = (r, (a, f̃ ∘ w))`.
* **`glueBar_mapZD_of_agree`**: `⊕̄(r, f̃_* u) = f̃_*(r, (a, w))` if `u^x = w` for `s ≤ R/2 + 1` and `u^y = (-φ(r)) ∗ w` for
  `-s' ≤ R/2 + 1`; `mapYD_corK`, `mapYD_corHY`: `f̃_* = ⊕̄ ∘ (Id × f̃_*) ∘ K` on `W`, and the same with `H` on `X`.
* **`isScSmoothMap_mapYD`** (Proposition 3.26): `f̃_*` is sc-smooth; `mapYD_id`, `mapYD_comp`, `rBarY_mapYD`, `aBarY_mapYD`,
  `aDecY_mapYD`, `mapYD_vadd`, `mapYD_smul`.

The formula `f̃_* = ⊕̄ ∘ (Id × f̃_*) ∘ L` uses that `L(r, (a, w))` agrees with `w` on the supports of the two cut-off functions.  For a
coretraction `L` of which only `⊕̄ ∘ L = id` is known it does not hold as we read it.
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

variable {N M L : ℕ} {D : DiskPair} {o : WOrbitRN N} {o' : WOrbitRN M} {o'' : WOrbitRN L} {β : ℝ → ℝ} (hβ : IsCutoff β)

namespace OrbitMap

variable (F : OrbitMap o o')

/-! ## 1. The gluing parameters -/

section Par

lemma zdC_mapZD (u : ZD D o) : zdC (F.mapZD D u) = zdC u := by
  have hγ := o.nonempty_cls.some_mem
  let x₀ : D.X.Dec := Classical.arbitrary _
  let y₀ : D.Y.Dec := Classical.arbitrary _
  obtain ⟨G, -, h⟩ := F.exists_map_cover (D := D) hγ x₀ y₀
  obtain ⟨a, rfl⟩ := orbitCover_surjective hγ x₀ y₀ u
  rw [h, zdC_eq, zdC_eq, cX_orbitCover, cY_orbitCover, cX_orbitCover, cY_orbitCover]

lemma zdAngle_mapZD (u : ZD D o) : zdAngle (F.mapZD D u) = zdAngle u := rfl

variable (r : Ico (0 : ℝ) 1) (u : ZD D o)

/-- **`Id × f̃_*` preserves `V`.** -/
lemma mem_vSet_mapZD : (r, F.mapZD D u) ∈ vSet D o' ↔ (r, u) ∈ vSet D o := by
  change ((r : ℝ), zdC (F.mapZD D u)) ∈ lengthDomain o'.T ↔ ((r : ℝ), zdC u) ∈ lengthDomain o.T
  rw [zdC_mapZD, F.T_eq]

lemma mem_vPos_mapZD : (r, F.mapZD D u) ∈ vPos D o' ↔ (r, u) ∈ vPos D o := and_congr_left fun _ => F.mem_vSet_mapZD r u

/-- **`a(r, f̃_* u) = a(r, u)`.** -/
theorem aBar_mapZD : aBar (r, F.mapZD D u) = aBar (r, u) := by
  by_cases h : (r, u) ∈ vSet D o
  · rw [aBar_of_mem h, aBar_of_mem ((F.mem_vSet_mapZD r u).2 h)]
    refine GluePar.mk_eq_mk.2 ⟨Subtype.ext ?_, Or.inr rfl⟩
    change orbitRho o'.T r (zdC (F.mapZD D u)) = orbitRho o.T r (zdC u)
    rw [zdC_mapZD, F.T_eq]
  · rw [aBar, aBar, dif_neg h, dif_neg fun h' => h ((F.mem_vSet_mapZD r u).1 h')]; rfl

end Par

/-! ## 2. The map on `Ẋ` and on `Y` -/

section Maps

/-- `f̃ ∘ w` on `Z_a`, extended by `0`. -/
def compMap (f : RN N → RN M) (a : D.GluePar) (w : D.X.Pt × D.Y.Pt → Tgt N) : D.X.Pt × D.Y.Pt → Tgt M :=
  (Z a).indicator (tmap f ∘ w)

lemma compMap_of_mem (f : RN N → RN M) {a : D.GluePar} (w : D.X.Pt × D.Y.Pt → Tgt N) {z : D.X.Pt × D.Y.Pt} (hz : z ∈ Z a) :
    compMap f a w z = tmap f (w z) := indicator_of_mem hz _

lemma compMap_of_notMem (f : RN N → RN M) {a : D.GluePar} (w : D.X.Pt × D.Y.Pt → Tgt N) {z : D.X.Pt × D.Y.Pt} (hz : z ∉ Z a) :
    compMap f a w z = 0 := indicator_of_notMem hz _

lemma tmap_tShift (f : RN N → RN M) (c : ℝ) (v : Tgt N) : tmap f (tShift c v) = tShift c (tmap f v) := rfl

lemma zPt_mem_Z (x₀ : D.X.Dec) (y₀ : D.Y.Dec) {a : D.GluePar} (ha : a.abs ≠ 0) (p : HalfP) (h : p.1.1 ≤ expProfile a.abs) :
    zPt x₀ y₀ a p h ∈ Z a := (mem_Z_iff_coord x₀ y₀ ha).2 ⟨p, h, rfl⟩

lemma zPtN_mem_Z (x₀ : D.X.Dec) (y₀ : D.Y.Dec) {a : D.GluePar} (ha : a.abs ≠ 0) (p : HalfN) (h : -expProfile a.abs ≤ p.1.1) :
    zPtN x₀ y₀ a p h ∈ Z a := by rw [zPtN_eq]; exact zPt_mem_Z x₀ y₀ ha _ _

include hβ in
/-- **Functoriality of the gluing**: if `(u^x, u^y)` agrees with `w` for `s ≤ R/2 + 1`, `-s' ≤ R/2 + 1`, then the glued map of
`(f̃ ∘ u^x, f̃ ∘ u^y)` is `f̃ ∘ w`. -/
theorem gluedFun_mapZD_of_agree (x₀ : D.X.Dec) (y₀ : D.Y.Dec) {q : Ico (0 : ℝ) 1 × ZD D o} {a : D.GluePar} (ha0 : a.abs ≠ 0)
    (ha : aBar q = a) {w : D.X.Pt × D.Y.Pt → Tgt N}
    (hx : ∀ (p : HalfP) (h : p.1.1 ≤ expProfile a.abs), p.1.1 ≤ expProfile a.abs / 2 + 1 →
      q.2.1.1 (sigmaP x₀ p) = w (zPt x₀ y₀ a p h))
    (hy : ∀ (p : HalfN) (h : -expProfile a.abs ≤ p.1.1), -p.1.1 ≤ expProfile a.abs / 2 + 1 →
      q.2.1.2.2 (sigmaN y₀ p) = tShift (-expProfile q.1) (w (zPtN x₀ y₀ a p h))) :
    gluedFun β (q.1, F.mapZD D q.2) = compMap F.f a w := by
  refine gluedFun_of_agree hβ x₀ y₀ ha0 ((F.aBar_mapZD q.1 q.2).trans ha) (fun z hz => compMap_of_notMem _ _ hz)
    (fun p h h' => ?_) fun p h h' => ?_
  · rw [compMap_of_mem _ _ (zPt_mem_Z x₀ y₀ ha0 p h), ← hx p h h']; rfl
  · rw [compMap_of_mem _ _ (zPtN_mem_Z x₀ y₀ ha0 p h), ← tmap_tShift, ← hy p h h']; rfl

/-- `f̃ ∘ w` has class `H³`. -/
theorem memH3_compMap (z : XDot D o hβ) : MemH3 o'.δ_pos.le (XDot.par hβ z) (compMap F.f (XDot.par hβ z) (XDot.map hβ z)) := by
  let x₀ : D.X.Dec := Classical.arbitrary _
  let y₀ : D.Y.Dec := Classical.arbitrary _
  have hγ := o.nonempty_cls.some_mem
  let y : XD D o hβ := (⟨1 / 2, by norm_num, by norm_num⟩, z)
  have key : ∀ q ∈ vPos D o, aBar q = XDot.par hβ z → gluedFun β (q.1, F.mapZD D q.2) =
      compMap F.f (XDot.par hβ z) (XDot.map hβ z) →
      MemH3 o'.δ_pos.le (XDot.par hβ z) (compMap F.f (XDot.par hβ z) (XDot.map hβ z)) := fun q h1 h2 h3 => by
    have h4 := memH3_gluedFun hβ ((F.mem_vPos_mapZD q.1 q.2).2 h1)
    have h5 : aBar (q.1, F.mapZD D q.2) = XDot.par hβ z := (F.aBar_mapZD q.1 q.2).trans h2
    rwa [h5, h3] at h4
  exact key _ (corH_mem hβ hγ x₀ y₀ y) (aBar_corH hβ hγ x₀ y₀ y) (F.gluedFun_mapZD_of_agree hβ x₀ y₀ (XDot.abs_ne hβ z)
    (aBar_corH hβ hγ x₀ y₀ y) (corH_agree_fst hβ hγ x₀ y₀ y) (corH_agree_snd hβ hγ x₀ y₀ y))

/-- **`f̃_*(a, w) = (a, f̃ ∘ w)`** on `Ẋ`. -/
def mapXDot (z : XDot D o hβ) : XDot D o' hβ :=
  XDot.mk' hβ (XDot.par hβ z) (compMap F.f (XDot.par hβ z) (XDot.map hβ z)) (XDot.abs_ne hβ z)
    (fun _ h => compMap_of_notMem _ _ h) (F.memH3_compMap hβ z)

@[simp] lemma par_mapXDot (z : XDot D o hβ) : XDot.par hβ (F.mapXDot hβ z) = XDot.par hβ z := rfl

/-- The values of `f̃_*(a, w)` on `Z_a`. -/
lemma map_mapXDot (z : XDot D o hβ) {p : D.X.Pt × D.Y.Pt} (hp : p ∈ Z (XDot.par hβ z)) :
    XDot.map hβ (F.mapXDot hβ z) p = tmap F.f (XDot.map hβ z p) := compMap_of_mem _ _ hp

/-- Two elements of `Ẋ` with the same gluing parameter and the same values on `Z_a` agree. -/
lemma _root_.SFT.XDot.ext_on {z z' : XDot D o hβ} (h : XDot.par hβ z = XDot.par hβ z')
    (h' : ∀ p ∈ Z (XDot.par hβ z), XDot.map hβ z p = XDot.map hβ z' p) : z = z' := by
  refine XDot.ext' hβ h (funext fun p => ?_)
  by_cases hp : p ∈ Z (XDot.par hβ z)
  · exact h' p hp
  · rw [XDot.map_zero hβ z p hp, XDot.map_zero hβ z' p (by rwa [← h])]

variable (D) in
/-- **The induced map `f̃_* : Y(ℝ × ℝᴺ, γ̄) → Y(ℝ × ℝᴹ, γ̄')`**: `(0, (ũ^x, [x̂, ŷ], ũ^y)) ↦ (0, (f̃ ∘ ũ^x, [x̂, ŷ], f̃ ∘ ũ^y))`,
`(r, (a, w)) ↦ (r, (a, f̃ ∘ w))`. -/
def mapYD (y : YD D o hβ) : YD D o' hβ :=
  Sum.elim (fun u => YD.node hβ (F.mapZD D u)) (fun z => YD.glued hβ (z.1, F.mapXDot hβ z.2)) y

@[simp] lemma mapYD_node (u : ZD D o) : F.mapYD D hβ (YD.node hβ u) = YD.node hβ (F.mapZD D u) := rfl

@[simp] lemma mapYD_glued (z : XD D o hβ) : F.mapYD D hβ (YD.glued hβ z) = YD.glued hβ (z.1, F.mapXDot hβ z.2) := rfl

/-- **`(Id)_* = Id`.** -/
@[simp] theorem mapYD_id (y : YD D o hβ) : (OrbitMap.id o).mapYD D hβ y = y := by
  induction y using YD.ind with
  | h0 u => rfl
  | h1 z => exact congrArg (YD.glued hβ) (Prod.ext rfl (XDot.ext_on hβ rfl fun p hp => map_mapXDot hβ _ z.2 hp))

/-- **`(f' ∘ f)_* = f'_* ∘ f_*`.** -/
theorem mapYD_comp (F' : OrbitMap o' o'') (y : YD D o hβ) :
    (F'.comp F).mapYD D hβ y = F'.mapYD D hβ (F.mapYD D hβ y) := by
  induction y using YD.ind with
  | h0 u => rfl
  | h1 z =>
    refine congrArg (YD.glued hβ) (Prod.ext rfl (XDot.ext_on hβ rfl fun p hp => ?_))
    refine (map_mapXDot hβ _ z.2 hp).trans ((map_mapXDot hβ F' (F.mapXDot hβ z.2) hp).trans ?_).symm
    rw [map_mapXDot hβ F z.2 hp]; rfl

/-- `f̃_*` depends only on the values of `f`. -/
lemma mapYD_congr {F F' : OrbitMap o o'} (h : F.f = F'.f) (y : YD D o hβ) : F.mapYD D hβ y = F'.mapYD D hβ y := by
  obtain ⟨f, _, _, _, _, _⟩ := F
  obtain ⟨f', _, _, _, _, _⟩ := F'
  change f = f' at h
  subst h; rfl

theorem rBarY_mapYD (y : YD D o hβ) : rBarY hβ (F.mapYD D hβ y) = rBarY hβ y := by
  induction y using YD.ind with
  | h0 u => rfl
  | h1 z => rfl

theorem aDecY_mapYD (y : YD D o hβ) : aDecY hβ (F.mapYD D hβ y) = aDecY hβ y := by
  induction y using YD.ind with
  | h0 u => rfl
  | h1 z => rfl

theorem aBarY_mapYD (y : YD D o hβ) : aBarY hβ (F.mapYD D hβ y) = aBarY hβ y := by
  rw [← mk_aDecY, ← mk_aDecY, aDecY_mapYD]

/-- `f̃_*(c ∗ y) = c ∗ f̃_*(y)`. -/
theorem mapYD_vadd (c : ℝ) (y : YD D o hβ) : F.mapYD D hβ (c +ᵥ y) = c +ᵥ F.mapYD D hβ y := by
  induction y using YD.ind with
  | h0 u => rfl
  | h1 z =>
    refine congrArg (YD.glued hβ) (Prod.ext rfl (XDot.ext_on hβ rfl fun p hp => ?_))
    refine (map_mapXDot hβ F (c +ᵥ z.2) hp).trans ?_
    rw [map_vadd hβ c z.2 hp]
    refine ((map_vadd hβ c (F.mapXDot hβ z.2) hp).trans ?_).symm
    rw [map_mapXDot hβ F z.2 hp]; rfl

/-- `f̃_*(g · y) = g · f̃_*(y)`. -/
theorem mapYD_smul (g : D.Aut) (y : YD D o hβ) : F.mapYD D hβ (g • y) = g • F.mapYD D hβ y := by
  induction y using YD.ind with
  | h0 u => rfl
  | h1 z =>
    refine congrArg (YD.glued hβ) (Prod.ext rfl (XDot.ext_on hβ rfl fun p hp => ?_))
    have hp' : (g.1.1.symm p.1, g.2.1.symm p.2) ∈ Z (XDot.par hβ z.2) := by
      refine (map_mem_Z_iff g).1 ?_
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]; exact hp
    refine (map_mapXDot hβ F (g • z.2) hp).trans ?_
    rw [map_smul_xdot]
    exact (map_mapXDot hβ F z.2 hp').symm

/-! ## 3. Proposition 3.26 -/

/-- **`⊕̄(r, f̃_* u) = f̃_*(r, (a, w))`**, if `(r, u) ∈ V` agrees with `w` for `s ≤ R/2 + 1` and `-s' ≤ R/2 + 1`. -/
theorem glueBar_mapZD_of_agree (x₀ : D.X.Dec) (y₀ : D.Y.Dec) {q : Ico (0 : ℝ) 1 × ZD D o} (hq : q ∈ vPos D o) (z : XD D o hβ)
    (hr : (q.1 : ℝ) = z.1) (ha : aBar q = XDot.par hβ z.2)
    (hx : ∀ (p : HalfP) (h : p.1.1 ≤ expProfile (XDot.par hβ z.2).abs), p.1.1 ≤ expProfile (XDot.par hβ z.2).abs / 2 + 1 →
      q.2.1.1 (sigmaP x₀ p) = XDot.map hβ z.2 (zPt x₀ y₀ (XDot.par hβ z.2) p h))
    (hy : ∀ (p : HalfN) (h : -expProfile (XDot.par hβ z.2).abs ≤ p.1.1), -p.1.1 ≤ expProfile (XDot.par hβ z.2).abs / 2 + 1 →
      q.2.1.2.2 (sigmaN y₀ p) = tShift (-expProfile z.1) (XDot.map hβ z.2 (zPtN x₀ y₀ (XDot.par hβ z.2) p h))) :
    glueBar hβ (q.1, F.mapZD D q.2) = F.mapYD D hβ (YD.glued hβ z) := by
  have hq' := (F.mem_vPos_mapZD q.1 q.2).2 hq
  rw [glueBar_glued hβ hq'.2]
  refine congrArg (YD.glued hβ) (Prod.ext (Subtype.ext ((coe_posPart hq'.2).trans hr)) (XDot.ext' hβ ?_ ?_))
  · exact (par_gluedPt hβ hq').trans ((F.aBar_mapZD _ _).trans ha)
  · exact (map_gluedPt hβ hq').trans (F.gluedFun_mapZD_of_agree hβ x₀ y₀ (XDot.abs_ne hβ z.2) ha hx
      fun p h h' => by rw [hr]; exact hy p h h')

variable {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (A : AveragingCoordinate (orbitLoop hγ₀))

/-- **`f̃_* = ⊕̄ ∘ (Id × f̃_*) ∘ K`** on `W`. -/
theorem mapYD_corK {y : YD D o hβ} (hy : y ∈ wSet hβ hγ₀ A) :
    glueBar hβ ((corK hβ hγ₀ A y).1, F.mapZD D (corK hβ hγ₀ A y).2) = F.mapYD D hβ y := by
  induction y using YD.ind with
  | h0 u => exact glueBar_node hβ (p := (⟨0, le_rfl, one_pos⟩, F.mapZD D u)) rfl
  | h1 z =>
    let x₀ : D.X.Dec := Classical.arbitrary _
    let y₀ : D.Y.Dec := Classical.arbitrary _
    have hr : ((corK hβ hγ₀ A (YD.glued hβ z)).1 : ℝ) = z.1 := congrArg Subtype.val (rBar_corK hβ hγ₀ A (YD.glued hβ z))
    have hq : corK hβ hγ₀ A (YD.glued hβ z) ∈ vPos D o := ⟨corK_mem_vSet hβ hγ₀ A _, by rw [hr]; exact z.1.2.1⟩
    exact F.glueBar_mapZD_of_agree hβ x₀ y₀ hq z hr (aBar_corK hβ hγ₀ A _) (corK_agree_fst hβ hγ₀ A x₀ y₀ hy)
      (corK_agree_snd hβ hγ₀ A x₀ y₀ hy)

/-- **`f̃_* = ⊕̄ ∘ (Id × f̃_*) ∘ H`** on `X`. -/
theorem mapYD_corHY (x₀ : D.X.Dec) (y₀ : D.Y.Dec) {y : YD D o hβ} (hy : y ∈ range (YD.glued hβ)) :
    glueBar hβ ((corHY hβ hγ₀ x₀ y₀ y).1, F.mapZD D (corHY hβ hγ₀ x₀ y₀ y).2) = F.mapYD D hβ y := by
  obtain ⟨z, rfl⟩ := hy
  exact F.glueBar_mapZD_of_agree hβ x₀ y₀ (corH_mem hβ hγ₀ x₀ y₀ z) z rfl (aBar_corH hβ hγ₀ x₀ y₀ z)
    (corH_agree_fst hβ hγ₀ x₀ y₀ z) (corH_agree_snd hβ hγ₀ x₀ y₀ z)

/-- **Proposition 3.26 (= 3.66)**: `f̃_* : Y(ℝ × ℝᴺ, γ̄) → Y(ℝ × ℝᴹ, γ̄')` is sc-smooth. -/
theorem isScSmoothMap_mapYD : (yPolyfold D o hβ).IsScSmoothMap (yPolyfold D o' hβ) (F.mapYD D hβ) := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  obtain ⟨A⟩ : Nonempty (AveragingCoordinate (orbitLoop hγ₀)) := o.toEmbeddedOrbit.nonempty_averagingCoordinate hγ₀
  have h1 : ∀ {O : Set (YD D o hβ)} {K : YD D o hβ → Ico (0 : ℝ) 1 × ZD D o}, (yPolyfold D o hβ).IsScSmoothOn (izPolyfold D o) K O →
      (yPolyfold D o hβ).IsScSmoothOn (izPolyfold D o') (fun y => ((K y).1, F.mapZD D (K y).2)) O := fun h =>
    (IsScSmoothOn.comp (isScSmoothMap_fst icoPolyfold (zdPolyfold D o)) h (mapsTo_univ _ _)).prodMk
      (IsScSmoothOn.comp (proposition_3_9 D F) (IsScSmoothOn.comp (isScSmoothMap_snd icoPolyfold (zdPolyfold D o)) h
        (mapsTo_univ _ _)) (mapsTo_univ _ _))
  refine isScSmoothOn_into_yd hβ isOpen_univ fun y _ => ?_
  rcases (wSet_union_range (D := D) hβ hγ₀ A).symm.subset (mem_univ y) with h | h
  · exact ⟨_, _, h, h1 (isScSmoothOn_corK hβ hγ₀ A), fun y hy =>
      ⟨(F.mem_vSet_mapZD _ _).2 (corK_mem_vSet hβ hγ₀ A y), F.mapYD_corK hβ hγ₀ A hy⟩⟩
  · exact ⟨_, _, h, h1 (isScSmoothOn_corHY hβ hγ₀ (Classical.arbitrary _) (Classical.arbitrary _)), fun y hy =>
      ⟨(F.mem_vSet_mapZD _ _).2 (corHY_mem hβ hγ₀ _ _ y).1, F.mapYD_corHY hβ hγ₀ _ _ hy⟩⟩

end Maps

end OrbitMap

end SFT
