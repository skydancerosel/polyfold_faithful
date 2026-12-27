import SFT.Orientation.SmoothFloorSet
import SFT.Lift.MorphismGerm

/-!
# The orientations at the buildings with nodes or several floors, as limits

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Sections 15.1–15.5; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Theorems 6.6.17, 12.5.3 and Definition 12.5.4.

Let `G` be the set `floorSet a` of the objects whose building has one floor and no nodes. An orientation `o°(y, d)` of the linearizations at the smooth points `y ∈ G`, for the decorations `d` at `y`, has a unique
continuous extension to all smooth objects, since the smooth points of `G` near an object are joined near it by sc-smooth paths in `G` (`traceJoined_floorSet`).

* **`IsFloorOrientation`**: the conditions on `o°` over `G`: (a) `φ_* o°(y, d) = o°(y', φ_* d)`; (b) near each point of `G`, `z ↦ o°(z, T_z d)` is continuous for a trivialization `T`.
* **`limOrx`**: the orientation `o(x, d)` at every smooth object `x`, the value at `x` of the continuous extension of `y ↦ o°(y, T_y d)`.
* **`IsFloorOrientation.isLimitOn_limOrx`**: for every trivialization `T` and every decoration `d` over it, `y ↦ o(y, T_y d)` is continuous over all of `T.V`, and it is `o°(y, T_y d)` at the points of `G`.
  `limOrx_eq`: `o = o°` over `G`. `limOrx_unique`: `o` is determined by these properties.
* **`IsFloorOrientation.limOrx_act`**: `φ_* o(x, d) = o(x', φ_* d)` for all morphisms of smooth objects.
* `IsFloorOrientation.limOrx_congr`: two decorations with the same `o°` near `x` have the same limit.
* `IsFloorOrientation.limOrx_indep`: if over an open set `V` the `o°(y, d)` are the same for all ordered `d`, this holds for `o(x, d)`, `x ∈ V`.
* **`IsFloorOrientation.isDecoratedOrientation_limOrx`**: then `o`, on the ordered decorations, is an orientation over `V` with values in the decorations.
* `IsFloorOrientation.eq_limOrx_of_transport`: `o(x, d)` is found by the transport along one path to one point of `G`.

No estimate for long necks is used. The conditions (a) and (b) for the orientations `centreOrx` are not proved here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold

noncomputable section

namespace SFT

open BuildingDisks NodedSurface ChartData SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}
  (hX : a.S.A.X.PObj.IsTame) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hft : a.S.A.B.IsScFredholmSectionTame a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough)

/-! ## 1. The conditions over the set `G` -/

/-- **The conditions on orientations `o°(y, d)` at the objects whose building has one floor and no nodes.** The values of `o°` outside of this set are not used. -/
structure IsFloorOrientation (o : ∀ y (hy : y ∈ a.S.A.X.PObj.smoothSet), ModelDeco a bp y → Orx a.F hF.2 y hy) : Prop where
  /-- (a): the morphisms carry `o°(y, d)` to `o°(y', φ_* d)`. -/
  act : ∀ φ : a.S.A.Mor, a.S.A.X.src φ ∈ floorSet a → ∀ (hs : a.S.A.X.src φ ∈ a.S.A.X.PObj.smoothSet) (hs' : a.S.A.X.tgt φ ∈ a.S.A.X.PObj.smoothSet) (d : ModelDeco a bp (a.S.A.X.src φ)),
    a.S.A.E.orMor hF hsec φ rfl rfl hs hs' (o _ hs d) = o _ hs' (ModelDeco.act bp φ rfl rfl d)
  /-- (b): `z ↦ o°(z, T_z d)` is continuous near `y`. -/
  cont : ∀ y ∈ floorSet a, y ∈ a.S.A.X.PObj.smoothSet → ∀ d : ModelDeco a bp y, ∃ (x₀ : a.S.A.Obj) (T : ChartTriv a x₀) (hy : y ∈ T.V) (N : Set a.S.A.Obj) (hN : N ⊆ T.V)
    (o' : ∀ z (hz : z ∈ a.S.A.X.PObj.smoothSet), Orx a.F hF.2 z hz), y ∈ N ∧ (∀ z (hz : z ∈ N), z ∈ floorSet a → ∀ hs, o' z hs = o z hs (ModelDeco.loc T hy d (hN hz))) ∧
    (orLocalTransportLoc hX hft).IsContOn N fun z hz => orxLocEquiv hft hsec z hz (o' z hz)

/-! ## 2. The sections `y ↦ o(y, T_y d)` -/

variable {x₀ x₀' x x' : a.S.A.Obj} (o : ∀ y (hy : y ∈ a.S.A.X.PObj.smoothSet), ModelDeco a bp y → Orx a.F hF.2 y hy)

open Classical in
/-- **The section `y ↦ o(y, T_y d)`** over `T.V`, in the orientations by local sections. -/
def triSec (T : ChartTriv a x₀) (hx : x ∈ T.V) (d : ModelDeco a bp x) (y : a.S.A.Obj) (hy : y ∈ a.S.A.X.PObj.smoothSet) : OrxLoc hft y hy :=
  if h : y ∈ T.V then orxLocEquiv hft hsec y hy (o y hy (ModelDeco.loc T hx d h)) else (exists_two_orxLoc hft hy).choose

variable {hF hft hsec} {T : ChartTriv a x₀} {T' : ChartTriv a x₀'} {hx : x ∈ T.V} {d : ModelDeco a bp x}

theorem triSec_of_mem {y : a.S.A.Obj} {hy : y ∈ a.S.A.X.PObj.smoothSet} (h : y ∈ T.V) : triSec hF hft hsec o T hx d y hy = orxLocEquiv hft hsec y hy (o y hy (ModelDeco.loc T hx d h)) := dif_pos h

/-- The section of `T_y d` at `y` is the section of `d` at `x`. -/
theorem triSec_loc {y : a.S.A.Obj} (hy : y ∈ T.V) : triSec hF hft hsec o T hy (ModelDeco.loc T hx d hy) = triSec hF hft hsec o T hx d := by
  funext z hz
  by_cases h : z ∈ T.V
  · rw [triSec_of_mem o h, triSec_of_mem o h, ModelDeco.loc_loc]
  · rw [triSec, dif_neg h, triSec, dif_neg h]

/-- The sections in two trivializations agree near `x`. -/
theorem eventually_triSec_eq (hx' : x ∈ T'.V) : ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ a.S.A.X.PObj.smoothSet, triSec hF hft hsec o T hx d y hy = triSec hF hft hsec o T' hx' d y hy := by
  filter_upwards [ModelDeco.eventually_loc_eq T T' hx hx' d, T.iso.base.isScSmoothOn.isOpen.mem_nhds hx, T'.iso.base.isScSmoothOn.isOpen.mem_nhds hx'] with y h1 h2 h3 hy
  rw [triSec_of_mem o h2, triSec_of_mem o h3, h1 h2 h3]

variable {o}

/-- (a) for a morphism `φ : x → x'`. -/
theorem IsFloorOrientation.act_of_eq (ho : IsFloorOrientation hX hF hft hsec o) (φ : a.S.A.Mor) (h1 : a.S.A.X.src φ = x) (h2 : a.S.A.X.tgt φ = x') (h : x ∈ floorSet a) (hs : x ∈ a.S.A.X.PObj.smoothSet)
    (hs' : x' ∈ a.S.A.X.PObj.smoothSet) (d : ModelDeco a bp x) : a.S.A.E.orMor hF hsec φ h1 h2 hs hs' (o x hs d) = o x' hs' (ModelDeco.act bp φ h1 h2 d) := by
  subst h1 h2
  exact ho.act φ h hs hs' d

/-- `y ↦ o°(y, T_y d)` is continuous over `T.V ∩ G`. -/
theorem IsFloorOrientation.isContOn (ho : IsFloorOrientation hX hF hft hsec o) : (orLocalTransportLoc hX hft).IsContOn (T.V ∩ floorSet a) (triSec hF hft hsec o T hx d) := by
  have hVo := T.iso.base.isScSmoothOn.isOpen.inter (isOpen_floorSet (a := a))
  refine LocalTransport.isContOn_of_local hVo fun y hy hys => ?_
  obtain ⟨x₁, T₁, hy₁, N, hN, o', hyN, h1, h2⟩ := ho.cont y hy.2 hys (ModelDeco.loc T hx d hy.1)
  obtain ⟨A, hA, hAo, hyA⟩ := mem_nhds_iff.1 (eventually_triSec_eq (T := T) (T' := T₁) (hF := hF) (hft := hft) (hsec := hsec) (hx := hy.1) (d := ModelDeco.loc T hx d hy.1) o hy₁)
  refine ⟨N ∩ (A ∩ (T.V ∩ floorSet a)), ⟨hyN, hyA, hy⟩, (h2.mono (h2.1.inter (hAo.inter hVo)) inter_subset_left).congr fun z hz hzs => ?_⟩
  have h3 := hA hz.2.1 hzs
  rw [triSec_loc] at h3
  rw [h3, triSec_of_mem o (hN hz.1), h1 z hz.1 hz.2.2.2 hzs]

/-! ## 3. The limit -/

/-- **There is a continuous extension of `y ↦ o°(y, T_y d)` to a neighbourhood of `x`.** -/
theorem IsFloorOrientation.exists_isLimitOn (ho : IsFloorOrientation hX hF hft hsec o) (T : ChartTriv a x₀) (hx : x ∈ T.V) (hxs : x ∈ a.S.A.X.PObj.smoothSet) (d : ModelDeco a bp x) :
    ∃ N w, x ∈ N ∧ N ⊆ T.V ∧ LocalTransport.IsLimitOn (orLocalTransportLoc hX hft) (floorSet a) (triSec hF hft hsec o T hx d) N w :=
  LocalTransport.exists_isLimitOn (fun _ hy => let ⟨p, q, h1, h2⟩ := exists_two_orxLoc hft hy; ⟨p, q, h1, h2⟩) (traceJoined_floorSet x) hxs T.iso.base.isScSmoothOn.isOpen hx ho.isContOn

open Classical in
variable (hF hft hsec o) in
/-- **The orientation `o(x, d)` at a smooth object `x`** for the decoration `d`: the value at `x` of the continuous extension of `y ↦ o°(y, T_y d)`. -/
def limOrx (x : a.S.A.Obj) (hx : x ∈ a.S.A.X.PObj.smoothSet) (d : ModelDeco a bp x) : Orx a.F hF.2 x hx :=
  if h : ∃ w : ∀ y (hy : y ∈ a.S.A.X.PObj.smoothSet), OrxLoc hft y hy, ∃ N, x ∈ N ∧ N ⊆ (modelTriv a x).V ∧
    LocalTransport.IsLimitOn (orLocalTransportLoc hX hft) (floorSet a) (triSec hF hft hsec o (modelTriv a x) (modelTriv a x).mem d) N w then (orxLocEquiv hft hsec x hx).symm (h.choose x hx) else o x hx d

variable {hX}

/-- **All continuous extensions have the value `o(x, d)` at `x`**, for every trivialization. -/
theorem IsFloorOrientation.limit_eq (ho : IsFloorOrientation hX hF hft hsec o) {N : Set a.S.A.Obj} {w : ∀ y (hy : y ∈ a.S.A.X.PObj.smoothSet), OrxLoc hft y hy} (hxN : x ∈ N)
    (hw : LocalTransport.IsLimitOn (orLocalTransportLoc hX hft) (floorSet a) (triSec hF hft hsec o T hx d) N w) (hxs : x ∈ a.S.A.X.PObj.smoothSet) : w x hxs = orxLocEquiv hft hsec x hxs (limOrx hX hF hft hsec o x hxs d) := by
  have h : ∃ w : ∀ y (hy : y ∈ a.S.A.X.PObj.smoothSet), OrxLoc hft y hy, ∃ N, x ∈ N ∧ N ⊆ (modelTriv a x).V ∧
      LocalTransport.IsLimitOn (orLocalTransportLoc hX hft) (floorSet a) (triSec hF hft hsec o (modelTriv a x) (modelTriv a x).mem d) N w := by
    obtain ⟨N, w, h⟩ := ho.exists_isLimitOn hX (modelTriv a x) (modelTriv a x).mem hxs d
    exact ⟨w, N, h⟩
  rw [limOrx, dif_pos h, Equiv.apply_symm_apply]
  obtain ⟨N', hxN', -, hw'⟩ := h.choose_spec
  exact hw.eq hw' (traceJoined_floorSet x) hxN hxN' ((eventually_triSec_eq o (modelTriv a x).mem).mono fun y hy _ => hy) hxs

/-- **`o = o°` over `G`.** -/
theorem IsFloorOrientation.limOrx_eq (ho : IsFloorOrientation hX hF hft hsec o) (hx : x ∈ floorSet a) (hxs : x ∈ a.S.A.X.PObj.smoothSet) (d : ModelDeco a bp x) : limOrx hX hF hft hsec o x hxs d = o x hxs d := by
  obtain ⟨N, w, h1, -, h2⟩ := ho.exists_isLimitOn hX (modelTriv a x) (modelTriv a x).mem hxs d
  refine (orxLocEquiv hft hsec x hxs).injective ((ho.limit_eq h1 h2 hxs).symm.trans ((h2.eq_on x ⟨h1, hx⟩ hxs).trans ?_))
  rw [triSec_of_mem o (modelTriv a x).mem, ModelDeco.loc_self]

/-- **The continuous extension over all of `T.V` is `y ↦ o(y, T_y d)`.** Here `x` need not be smooth. -/
theorem IsFloorOrientation.isLimitOn_limOrx (ho : IsFloorOrientation hX hF hft hsec o) (T : ChartTriv a x₀) (hx : x ∈ T.V) (d : ModelDeco a bp x) :
    LocalTransport.IsLimitOn (orLocalTransportLoc hX hft) (floorSet a) (triSec hF hft hsec o T hx d) T.V (triSec hF hft hsec (limOrx hX hF hft hsec o) T hx d) where
  cont := by
    refine LocalTransport.isContOn_of_local T.iso.base.isScSmoothOn.isOpen fun y hy hys => ?_
    obtain ⟨N, w, h1, h2, h3⟩ := ho.exists_isLimitOn hX T hy hys (ModelDeco.loc T hx d hy)
    refine ⟨N, h1, h3.cont.congr fun z hz hzs => ?_⟩
    rw [triSec_of_mem _ (h2 hz)]
    rw [triSec_loc, ← triSec_loc o (h2 hz)] at h3
    exact ho.limit_eq hz h3 hzs
  eq_on y hy hys := by rw [triSec_of_mem _ hy.1, triSec_of_mem _ hy.1, ho.limOrx_eq hy.2]

/-- **`o` is the only extension of `o°`** for which the sections `y ↦ o(y, T_y d)` are continuous. -/
theorem IsFloorOrientation.limOrx_unique (ho : IsFloorOrientation hX hF hft hsec o) {o₁ : ∀ y (hy : y ∈ a.S.A.X.PObj.smoothSet), ModelDeco a bp y → Orx a.F hF.2 y hy}
    (h0 : ∀ y ∈ floorSet a, ∀ hy d, o₁ y hy d = o y hy d) (hxs : x ∈ a.S.A.X.PObj.smoothSet) (d : ModelDeco a bp x) {N : Set a.S.A.Obj} (hxN : x ∈ N) (hN : N ⊆ T.V) (hx : x ∈ T.V)
    (h1 : (orLocalTransportLoc hX hft).IsContOn N (triSec hF hft hsec o₁ T hx d)) : o₁ x hxs d = limOrx hX hF hft hsec o x hxs d := by
  have h2 : LocalTransport.IsLimitOn (orLocalTransportLoc hX hft) (floorSet a) (triSec hF hft hsec o T hx d) N (triSec hF hft hsec o₁ T hx d) :=
    ⟨h1, fun y hy hys => by rw [triSec_of_mem _ (hN hy.1), triSec_of_mem _ (hN hy.1), h0 y hy.2]⟩
  have h3 := ho.limit_eq hxN h2 hxs
  rw [triSec_of_mem _ hx, ModelDeco.loc_self] at h3
  exact (orxLocEquiv hft hsec x hxs).injective h3

/-- **The value at `x` from one path**: if the transport of `c` along one sc-smooth path in `T.V` from `x` to one point `p ∈ G` is `o°(p, T_p d)`, then `c = o(x, d)`. -/
theorem IsFloorOrientation.eq_limOrx_of_transport (ho : IsFloorOrientation hX hF hft hsec o) (T : ChartTriv a x₀) (hx : x ∈ T.V) (d : ModelDeco a bp x) {γ : (Fin 1 → ℝ) → a.S.A.Obj}
    (hγ : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj γ) (hγT : ∀ t ∈ Icc (0 : ℝ) 1, γ (pt1 t) ∈ T.V) {p : a.S.A.Obj} (h₀ : γ (pt1 0) = x) (h₁ : γ (pt1 1) = p) (hxs : x ∈ a.S.A.X.PObj.smoothSet)
    (hps : p ∈ a.S.A.X.PObj.smoothSet) (hp : p ∈ floorSet a) (hpT : p ∈ T.V) {c : Orx a.F hF.2 x hxs}
    (hc : (orLocalTransportLoc hX hft).transport γ hγ h₀ h₁ hxs hps (orxLocEquiv hft hsec x hxs c) = orxLocEquiv hft hsec p hps (o p hps (ModelDeco.loc T hx d hpT))) : c = limOrx hX hF hft hsec o x hxs d := by
  have h1 := (ho.isLimitOn_limOrx T hx d).eq_of_transport hγ hγT h₀ h₁ hxs hps hp (hc.trans (triSec_of_mem o hpT).symm)
  rw [triSec_of_mem _ hx, ModelDeco.loc_self] at h1
  exact (orxLocEquiv hft hsec x hxs).injective h1

/-! ## 4. The morphisms -/

/-- **`φ_* o(x, d) = o(x', φ_* d)`** for every morphism `φ : x → x'` of smooth objects. -/
theorem IsFloorOrientation.limOrx_act (ho : IsFloorOrientation hX hF hft hsec o) (φ : a.S.A.Mor) (h1 : a.S.A.X.src φ = x) (h2 : a.S.A.X.tgt φ = x') (hxs : x ∈ a.S.A.X.PObj.smoothSet)
    (hxs' : x' ∈ a.S.A.X.PObj.smoothSet) (d : ModelDeco a bp x) :
    a.S.A.E.orMor hF hsec φ h1 h2 hxs hxs' (limOrx hX hF hft hsec o x hxs d) = limOrx hX hF hft hsec o x' hxs' (ModelDeco.act bp φ h1 h2 d) := by
  let T := modelTriv a x
  let T' := modelTriv a x'
  have hl := ho.isLimitOn_limOrx T T.mem d
  obtain ⟨V', o', hxV', -, hc, hv, hτ⟩ := EpStrongBundle.theorem_12_5_3_push_loc a.S.A.E hX hF hft φ h1 h2 hxs hxs' hl.cont T.mem
  have hs := (a.S.A.X.sheetAt φ).isScDiffeoOn_tgt
  have hmem : x' ∈ (a.S.A.X.sheetAt φ).tgtSet := h2 ▸ a.S.A.X.tgt_mem_sheetAt φ
  have hinv : (a.S.A.X.sheetAt φ).tgtInv x' = φ := h2 ▸ hs.left_inv φ (a.S.A.X.mem_sheetAt φ)
  have hcont : ContinuousAt (a.S.A.X.sheetAt φ).tgtInv x' := hs.isScSmoothOn_inv.continuousOn.continuousAt (hs.isScSmoothOn_inv.isOpen.mem_nhds hmem)
  have hT : Tendsto (a.S.A.X.sheetAt φ).tgtInv (𝓝 x') (𝓝 φ) := by
    have h3 := hcont.tendsto
    rwa [hinv] at h3
  have hev := hT.eventually (ModelDeco.eventually_act_loc h1 h2 T T' T.mem T'.mem d)
  obtain ⟨A, hA, hAo, hxA⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem hev (Filter.inter_mem (hs.isScSmoothOn_inv.isOpen.mem_nhds hmem) (T'.iso.base.isScSmoothOn.isOpen.mem_nhds T'.mem)))
  have hl' : LocalTransport.IsLimitOn (orLocalTransportLoc hX hft) (floorSet a) (triSec hF hft hsec o T' T'.mem (ModelDeco.act bp φ h1 h2 d)) (V' ∩ A) o' := by
    refine ⟨hc.mono (hc.1.inter hAo) inter_subset_left, fun y' hy' hys' => ?_⟩
    obtain ⟨h3, h4, h5⟩ := hA hy'.1.2
    set τ := (a.S.A.X.sheetAt φ).tgtInv y' with hτd
    have h6 : a.S.A.X.tgt τ = y' := hs.right_inv y' h4
    have h7 : τ ∈ (a.S.A.X.sheetAt φ).carrier := hs.mapsTo_inv h4
    have hys : a.S.A.X.src τ ∈ a.S.A.X.PObj.smoothSet := by
      have h8 : a.S.A.X.PObj.IsScDiffeoOn a.S.A.X.PObj _ _ _ _ := (a.S.A.X.sheetAt φ).isScDiffeoOn_hat
      exact mem_iInter.2 fun m => (h8.symm.mem_levelSet_iff h4 m).2 (mem_iInter.1 hys' m)
    obtain ⟨h9, h10⟩ := hτ τ h7 rfl h6 hys hys' hy'.1.1
    have h11 : a.S.A.X.src τ ∈ floorSet a := (floorSet_iff_of_mor τ rfl h6).2 hy'.2
    rw [h10, triSec_of_mem _ h9, triSec_of_mem _ h5, ho.limOrx_eq h11, ← a.S.A.E.orxLocEquiv_orMor_apply hF hft hsec τ rfl h6 hys hys', ← h3 _ _ rfl h6 h9 h5]
    exact congrArg _ (ho.act_of_eq hX τ rfl h6 h11 hys hys' _)
  have h3 := ho.limit_eq (N := V' ∩ A) ⟨hxV', hxA⟩ hl' hxs'
  rw [hv, triSec_of_mem _ T.mem, ModelDeco.loc_self, ← a.S.A.E.orxLocEquiv_orMor_apply hF hft hsec φ h1 h2 hxs hxs'] at h3
  exact (orxLocEquiv hft hsec x' hxs').injective h3

/-! ## 5. The ordered decorations -/

variable {r : orbits H → orbits H → Prop} {V : Set a.S.A.Obj}

/-- **Two decorations with the same `o°` near `x`** have the same limit at `x`. -/
theorem IsFloorOrientation.limOrx_congr (ho : IsFloorOrientation hX hF hft hsec o) (T : ChartTriv a x₀) (hx : x ∈ T.V) (hxs : x ∈ a.S.A.X.PObj.smoothSet) {d d' : ModelDeco a bp x}
    (h : ∀ᶠ y in 𝓝 x, y ∈ floorSet a → ∀ (hy : y ∈ a.S.A.X.PObj.smoothSet) (hyT : y ∈ T.V), o y hy (ModelDeco.loc T hx d hyT) = o y hy (ModelDeco.loc T hx d' hyT)) :
    limOrx hX hF hft hsec o x hxs d = limOrx hX hF hft hsec o x hxs d' := by
  have h1 := (ho.isLimitOn_limOrx T hx d).eq (ho.isLimitOn_limOrx T hx d') (traceJoined_floorSet x) hx hx (by
    filter_upwards [h, T.iso.base.isScSmoothOn.isOpen.mem_nhds hx] with y h1 h2 h3 hy
    rw [triSec_of_mem _ h2, triSec_of_mem _ h2, h1 h3 hy h2]) hxs
  rw [triSec_of_mem _ hx, triSec_of_mem _ hx, ModelDeco.loc_self, ModelDeco.loc_self] at h1
  exact (orxLocEquiv hft hsec x hxs).injective h1

/-- **The value does not depend on the ordered decoration** over an open set `V`, if this holds over `V ∩ G`. -/
theorem IsFloorOrientation.limOrx_indep (ho : IsFloorOrientation hX hF hft hsec o) (hV : IsOpen V)
    (hc : ∀ y ∈ V, y ∈ floorSet a → ∀ (hy : y ∈ a.S.A.X.PObj.smoothSet) (d d' : ModelDeco a bp y), d.IsOrdered r → d'.IsOrdered r → o y hy d = o y hy d')
    (hxV : x ∈ V) (hxs : x ∈ a.S.A.X.PObj.smoothSet) {d d' : ModelDeco a bp x} (hd : d.IsOrdered r) (hd' : d'.IsOrdered r) : limOrx hX hF hft hsec o x hxs d = limOrx hX hF hft hsec o x hxs d' :=
  ho.limOrx_congr (modelTriv a x) (modelTriv a x).mem hxs (Filter.mem_of_superset (hV.mem_nhds hxV) fun y h1 h3 hy _ => hc y h1 h3 hy _ _ (ModelDeco.isOrdered_loc_iff.2 hd) (ModelDeco.isOrdered_loc_iff.2 hd'))

/-- **The limits form an orientation with values in the decorations**, over every open saturated set `V` such that over `V ∩ G` the `o°(y, d)` do not depend on the ordered decoration `d`. -/
theorem IsFloorOrientation.isDecoratedOrientation_limOrx (ho : IsFloorOrientation hX hF hft hsec o) (hbp : IsBase H bp) [Std.Total r] [IsTrans _ r] (hV : IsOpen V) (hs : a.S.A.X.IsSaturated V)
    (hc : ∀ y ∈ V, y ∈ floorSet a → ∀ (hy : y ∈ a.S.A.X.PObj.smoothSet) (d d' : ModelDeco a bp y), d.IsOrdered r → d'.IsOrdered r → o y hy d = o y hy d') :
    IsDecoratedOrientation hX hF hft hsec V (fun x => {d : ModelDeco a bp x // d.IsOrdered r}) fun y hy d => limOrx hX hF hft hsec o y hy d.1 := by
  refine isDecoratedOrientation_of_modelDeco hbp hV hs (fun φ _ h1 h2 d _ => ho.limOrx_act φ rfl rfl h1 h2 d) (fun x _ => ?_) fun x hx hxs d d' hd hd' => ho.limOrx_indep hV hc hx hxs hd hd'
  obtain ⟨d, hd⟩ := ModelDeco.exists_isOrdered (a := a) (r := r) hbp x
  let T := modelTriv a x
  let s := triSec hF hft hsec (limOrx hX hF hft hsec o) T T.mem d
  refine ⟨T, d, T.V, subset_rfl, fun y hy => (orxLocEquiv hft hsec y hy).symm (s y hy), hd, T.mem, fun y hyT hy => ?_, ?_⟩
  · change (orxLocEquiv hft hsec y hy).symm (triSec hF hft hsec (limOrx hX hF hft hsec o) T T.mem d y hy) = _
    rw [triSec_of_mem _ hyT, Equiv.symm_apply_apply]
  · exact (ho.isLimitOn_limOrx T T.mem d).cont.congr fun y _ hy => ((orxLocEquiv hft hsec y hy).apply_symm_apply _).symm

end SFT
