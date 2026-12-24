import SFT.Orbit.DiskPairs
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Periodic orbits and the set `S_γ` of standard maps

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Definitions 3.2, 3.3, 3.27 and
the first half of Proposition 3.4.  The smooth structure is in `SFT.Orbit.StandardMapsManifold`.

* `IsLoopEmbedding I γ`: `γ : S¹ = ℝ/ℤ → Q` is a smooth embedding; `Q` is a manifold.
* **`EmbeddedOrbit I Q`** (Definitions 3.2 and 3.27): `γ = ([γ], T, k)`, `T > 0`, `k ≥ 1`, where `[γ]` is the
  set of the reparametrizations `t ↦ γ(t + θ)`.  No vector field enters.  `OrbitRN N` is the case
  `Q = ℝᴺ` of Definition 3.2; `WeightedOrbit` adds the weights `0 < δ₀ < δ₁ < ⋯`; `EmbeddedOrbit.map` is
  the orbit `([f ∘ γ], T, k)` for a smooth `f` such that `f ∘ γ` is an embedding.
* **`StdMaps D o`** (Definition 3.3): the set `S_γ` of the triples `(q^x, [x̂, ŷ], q^y)` for which there are
  `γ ∈ [γ]`, constants `c^x, c^y` and a representative `(x̂, ŷ)` with
  `q^x ∘ σ⁺_x̂(s,t) = (Ts + c^x, γ(kt))`, `q^y ∘ σ⁻_ŷ(s',t') = (Ts' + c^y, γ(kt'))`.
  The angle is a component of the triple: the two maps determine it only up to `1/k`
  (`eq_maps_iff`).
* `phi`: the map `φ_γ : ℝ × 𝕊_x × ℝ × 𝕊_y → S_γ` (3.5), for `γ ∈ [γ]`.
* **Proposition 3.4, the `k : 1` statement**: `φ_γ` is onto (`phi_surjective`), the group `ℤ_k` acts freely by
  `j ∗ (c^x, x̂, c^y, ŷ) = (c^x, e^{2πij/k}x̂, c^y, e^{-2πij/k}ŷ)` (`zkAction`, `zk_free`), and the
  preimages of points are the orbits (`phi_eq_iff`, `card_fibre`).
* **`xi`**: the bijection `ℝ × ℝ × S¹ × S¹ → S_γ` which maps `(c^x, c^y, m, ϑ)` to the standard map with
  angle `[x̂₀, (-ϑ) ∗ ŷ₀]` and, in the fixed coordinates `σ⁺_x̂₀`, `σ⁻_ŷ₀`,
  `q^x(s,t) = (Ts + c^x, γ₀(kt + m))`, `q^y(s',t') = (Ts' + c^y, γ₀(kt' + m + kϑ))`
  (`xi_fst`, `xi_snd`); `phi_eq_xi`: `φ_γ₀` in these coordinates; `xi_change`: two such
  bijections differ by rotations.
-/

set_option autoImplicit false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

/-! ## 1. Periodic orbits -/

section Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') {Q' : Type*} [TopologicalSpace Q'] [ChartedSpace H' Q']

/-- `γ : S¹ → Q` is a **smooth embedding**: smooth, injective, with nowhere vanishing derivative.  As
`S¹ = ℝ/ℤ` is compact, such a map is a homeomorphism onto its image.  The derivative is that of
`t ↦ γ(t)` on `ℝ`. -/
structure IsLoopEmbedding (γ : S1 → Q) : Prop where
  smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ t
  inj : Injective γ
  immersion : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ t) t ≠ 0

/-- The reparametrization `t ↦ γ(t + θ)`. -/
def shiftLoop {Q : Type*} (γ : S1 → Q) (θ : S1) : S1 → Q := fun t => γ (t + θ)

@[simp] lemma shiftLoop_apply {Q : Type*} (γ : S1 → Q) (θ t : S1) :
    shiftLoop γ θ t = γ (t + θ) := rfl

@[simp] lemma shiftLoop_zero {Q : Type*} (γ : S1 → Q) : shiftLoop γ 0 = γ := by
  funext t; simp

lemma shiftLoop_shiftLoop {Q : Type*} (γ : S1 → Q) (θ θ' : S1) :
    shiftLoop (shiftLoop γ θ) θ' = shiftLoop γ (θ + θ') := by
  funext t; simp only [shiftLoop_apply]; congr 1; abel

variable {I}

lemma IsLoopEmbedding.shift {γ : S1 → Q} (hγ : IsLoopEmbedding I γ) (θ : S1) :
    IsLoopEmbedding I (shiftLoop γ θ) := by
  obtain ⟨c, rfl⟩ := coeCircle_surj θ
  have e : (fun t : ℝ => shiftLoop γ (c : S1) t) = (fun t : ℝ => γ t) ∘ fun t : ℝ => t + c := by
    funext t; simp
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => t + c :=
    (contDiff_id.add contDiff_const).contMDiff
  refine ⟨by rw [e]; exact hγ.smooth.comp hs, fun a b h => add_right_cancel (hγ.inj h),
    fun t h0 => ?_⟩
  rw [e] at h0
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + c) t
      (ContinuousLinearMap.id ℝ ℝ) := ((hasFDerivAt_id (𝕜 := ℝ) t).add_const c).hasMFDerivAt
  have h2 := (hγ.smooth.mdifferentiable (by simp) (t + c)).hasMFDerivAt
  have h3 := (h2.comp t h1).mfderiv
  rw [h0] at h3
  exact hγ.immersion (t + c) h3.symm

lemma IsLoopEmbedding.contMDiff {γ : S1 → Q} (hγ : IsLoopEmbedding I γ) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := contMDiff_of_comp_coeCircle hγ.smooth

lemma IsLoopEmbedding.isEmbedding [T2Space Q] {γ : S1 → Q} (hγ : IsLoopEmbedding I γ) :
    IsEmbedding γ := (hγ.contMDiff.continuous.isClosedEmbedding hγ.inj).isEmbedding

variable (I Q) in
/-- **A periodic orbit `γ = ([γ], T, k)` in `Q`** (Definition 3.2 for `Q = ℝᴺ`, Definition 3.27 for a
manifold): `[γ]` is the set of the reparametrizations of a smooth embedding `S¹ → Q`, `T > 0` is the
period and `k ≥ 1` the covering number. -/
structure EmbeddedOrbit where
  /-- The set `[γ]` of preferred parametrizations. -/
  cls : Set (S1 → Q)
  /-- The period. -/
  T : ℝ
  /-- The covering number. -/
  k : ℕ
  exists_rep : ∃ γ, IsLoopEmbedding I γ ∧ cls = range (shiftLoop γ)
  T_pos : 0 < T
  one_le_k : 1 ≤ k

/-- **Periodic orbits in `ℝᴺ`** (Definition 3.2). -/
abbrev OrbitRN (N : ℕ) :=
  EmbeddedOrbit 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))

namespace EmbeddedOrbit

/-- The orbit `([γ], T, k)`. -/
def mk' {γ : S1 → Q} (hγ : IsLoopEmbedding I γ) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    EmbeddedOrbit I Q := ⟨range (shiftLoop γ), T, k, ⟨γ, hγ, rfl⟩, hT, hk⟩

variable (o : EmbeddedOrbit I Q)

lemma nonempty_cls : o.cls.Nonempty := by
  obtain ⟨γ, -, h⟩ := o.exists_rep
  exact ⟨γ, by rw [h]; exact ⟨0, shiftLoop_zero γ⟩⟩

/-- Every `γ ∈ [γ]` is a smooth embedding, and `[γ]` is the set of its reparametrizations. -/
lemma spec {γ : S1 → Q} (h : γ ∈ o.cls) : IsLoopEmbedding I γ ∧ o.cls = range (shiftLoop γ) := by
  obtain ⟨γ₀, h₀, hc⟩ := o.exists_rep
  rw [hc] at h
  obtain ⟨θ, rfl⟩ := h
  refine ⟨h₀.shift θ, hc.trans ?_⟩
  ext γ'
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨τ - θ, by rw [shiftLoop_shiftLoop, add_sub_cancel]⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨θ + τ, (shiftLoop_shiftLoop _ _ _).symm⟩

lemma isLoopEmbedding {γ : S1 → Q} (h : γ ∈ o.cls) : IsLoopEmbedding I γ := (o.spec h).1

lemma shift_mem {γ : S1 → Q} (h : γ ∈ o.cls) (θ : S1) : shiftLoop γ θ ∈ o.cls := by
  rw [(o.spec h).2]; exact mem_range_self θ

lemma exists_shift {γ γ' : S1 → Q} (h : γ ∈ o.cls) (h' : γ' ∈ o.cls) :
    ∃ θ, shiftLoop γ θ = γ' := by
  rw [(o.spec h).2] at h'; exact h'

instance : NeZero o.k := ⟨(Nat.lt_of_lt_of_le one_pos o.one_le_k).ne'⟩

/-- The minimal period `T/k`. -/
def minPeriod : ℝ := o.T / o.k

/-- **The image of a periodic orbit**: `([f ∘ γ], T, k)`, for a smooth map `f : Q → Q'` such that `f ∘ γ` is
an embedding. -/
def map (f : Q → Q') (hf : ∀ γ ∈ o.cls, IsLoopEmbedding I' (f ∘ γ)) : EmbeddedOrbit I' Q' where
  cls := (f ∘ ·) '' o.cls
  T := o.T
  k := o.k
  exists_rep := by
    obtain ⟨γ, hγ⟩ := o.nonempty_cls
    refine ⟨f ∘ γ, hf γ hγ, ?_⟩
    rw [(o.spec hγ).2, ← range_comp]
    rfl
  T_pos := o.T_pos
  one_le_k := o.one_le_k

end EmbeddedOrbit

variable (I Q) in
/-- **A weighted periodic orbit `γ̄ = (γ, δ)`**, `0 < δ₀ < δ₁ < ⋯`. -/
structure WeightedOrbit extends EmbeddedOrbit I Q where
  /-- The weights. -/
  δ : ℕ → ℝ
  δ_pos : 0 < δ 0
  δ_mono : StrictMono δ

end Orbit

/-! ## 2. Standard maps -/

section Std

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
  {D : DiskPair} (o : EmbeddedOrbit I Q)

/-- The cylinder `(s,t) ↦ (Ts + c, γ(kt))` over a periodic orbit. -/
def orbitCyl (T : ℝ) (k : ℕ) (γ : S1 → Q) (c s : ℝ) (t : S1) : ℝ × Q := (T * s + c, γ (k • t))

/-- The triples `(q^x, [x̂, ŷ], q^y)` of two maps on the punctured disks and a natural angle. -/
abbrev Triple (D : DiskPair) (Q : Type*) :=
  (D.X.Punct → ℝ × Q) × D.Angle × (D.Y.Punct → ℝ × Q)

/-- The condition of Definition 3.3 for a triple `(q^x, [x̂, ŷ], q^y)`, `γ ∈ [γ]`, `c^x, c^y ∈ ℝ` and a
representative `(x̂, ŷ)` of the angle. -/
structure IsStdFor (q : Triple D Q) (γ : S1 → Q) (cx : ℝ) (x : D.X.Dec) (cy : ℝ)
    (y : D.Y.Dec) : Prop where
  angle : q.2.1 = ang x y
  fst : ∀ p : HalfP, q.1 (sigmaP x p) = orbitCyl o.T o.k γ cx p.1 p.2
  snd : ∀ p : HalfN, q.2.2 (sigmaN y p) = orbitCyl o.T o.k γ cy p.1 p.2

variable (D) in
/-- **The set `S_γ` of standard maps** (Definition 3.3). -/
def StdMaps : Type _ :=
  {q : Triple D Q // ∃ γ ∈ o.cls, ∃ cx x cy y, IsStdFor o q γ cx x cy y}

variable (D) in
/-- The set `ℝ × 𝕊_x × ℝ × 𝕊_y`. -/
abbrev DecPar := ℝ × D.X.Dec × ℝ × D.Y.Dec

/-- The triple of the formulas (3.5). -/
def stdTriple (γ : S1 → Q) (a : DecPar D) : Triple D Q :=
  (fun z => orbitCyl o.T o.k γ a.1 ((sigmaP a.2.1).symm z).1 ((sigmaP a.2.1).symm z).2,
    ang a.2.1 a.2.2.2,
    fun z => orbitCyl o.T o.k γ a.2.2.1 ((sigmaN a.2.2.2).symm z).1 ((sigmaN a.2.2.2).symm z).2)

variable {o}

lemma isStdFor_iff {q : Triple D Q} {γ : S1 → Q} {cx cy : ℝ} {x : D.X.Dec} {y : D.Y.Dec} :
    IsStdFor o q γ cx x cy y ↔ q = stdTriple o γ (cx, x, cy, y) := by
  constructor
  · intro h
    refine Prod.ext (funext fun z => ?_) (Prod.ext h.angle (funext fun z => ?_))
    · have := h.fst ((sigmaP x).symm z)
      rwa [Homeomorph.apply_symm_apply] at this
    · have := h.snd ((sigmaN y).symm z)
      rwa [Homeomorph.apply_symm_apply] at this
  · rintro rfl
    exact ⟨rfl, fun p => by simp [stdTriple], fun p => by simp [stdTriple]⟩

lemma isStdFor_stdTriple (γ : S1 → Q) (a : DecPar D) :
    IsStdFor o (stdTriple o γ a) γ a.1 a.2.1 a.2.2.1 a.2.2.2 := isStdFor_iff.2 rfl

variable (D) in
/-- **The map `φ_γ : ℝ × 𝕊_x × ℝ × 𝕊_y → S_γ`** (3.5), for `γ ∈ [γ]`. -/
def phi {γ : S1 → Q} (hγ : γ ∈ o.cls) (a : DecPar D) : StdMaps D o :=
  ⟨stdTriple o γ a, γ, hγ, a.1, a.2.1, a.2.2.1, a.2.2.2, isStdFor_stdTriple γ a⟩

/-- **Change of the representative of the angle**: replacing `(x̂, ŷ)` by `(τ ∗ x̂, (-τ) ∗ ŷ)` has the same
effect as replacing `γ` by `γ(· + kτ)`. -/
lemma stdTriple_vadd (γ : S1 → Q) (τ : S1) (cx : ℝ) (x : D.X.Dec) (cy : ℝ) (y : D.Y.Dec) :
    stdTriple o γ (cx, τ +ᵥ x, cy, (-τ) +ᵥ y) =
      stdTriple o (shiftLoop γ (o.k • τ)) (cx, x, cy, y) := by
  rw [← isStdFor_iff]
  refine ⟨ang_vadd τ x y, fun p => ?_, fun p => ?_⟩
  · have h1 : sigmaP x p = sigmaP (τ +ᵥ x) (turnP τ p) := by
      rw [sigmaP_vadd]; congr 1; exact Prod.ext rfl (by simp)
    rw [h1, (isStdFor_stdTriple γ _).fst]
    simp [orbitCyl, smul_add]
  · have h1 : sigmaN y p = sigmaN ((-τ) +ᵥ y) (turnN τ p) := by
      rw [sigmaN_vadd]; congr 1; exact Prod.ext rfl (by simp)
    rw [h1, (isStdFor_stdTriple γ _).snd]
    simp [orbitCyl, smul_add]

/-- The standard maps with a fixed first decoration determine the constants, the phase and the second
decoration. -/
lemma stdTriple_inj {γ : S1 → Q} (hγ : Injective γ) {cx cx' cy cy' : ℝ} {x : D.X.Dec}
    {y y' : D.Y.Dec} {m m' : S1}
    (h : stdTriple o (shiftLoop γ m) (cx, x, cy, y) =
      stdTriple o (shiftLoop γ m') (cx', x, cy', y')) :
    cx = cx' ∧ cy = cy' ∧ m = m' ∧ y = y' := by
  have h1 := isStdFor_stdTriple (o := o) (shiftLoop γ m) (cx, x, cy, y)
  rw [h] at h1
  have h2 := isStdFor_stdTriple (o := o) (shiftLoop γ m') (cx', x, cy', y')
  have hy : y = y' := by
    obtain ⟨w, hw, hu⟩ := existsUnique_ang x (ang x y)
    exact (hu y rfl).trans (hu y' (h2.angle.symm.trans h1.angle)).symm
  subst hy
  have e1 := (h1.fst (⟨0, self_mem_Ici⟩, 0)).symm.trans (h2.fst (⟨0, self_mem_Ici⟩, 0))
  have e2 := (h1.snd (⟨0, self_mem_Iic⟩, 0)).symm.trans (h2.snd (⟨0, self_mem_Iic⟩, 0))
  simp only [orbitCyl, mul_zero, zero_add, smul_zero, shiftLoop_apply, Prod.mk.injEq] at e1 e2
  exact ⟨e1.1, e2.1, hγ e1.2, rfl⟩

/-! ## 3. The bijection `Ξ : ℝ × ℝ × S¹ × S¹ → S_γ` -/

/-- The triple `Ξ(c^x, c^y, m, ϑ)`. -/
def xiFun {γ₀ : S1 → Q} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)
    (u : ℝ × ℝ × S1 × S1) : StdMaps D o :=
  phi D (o.shift_mem hγ₀ u.2.2.1) (u.1, x₀, u.2.1, (-u.2.2.2) +ᵥ y₀)

lemma coe_xiFun {γ₀ : S1 → Q} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)
    (u : ℝ × ℝ × S1 × S1) : (xiFun hγ₀ x₀ y₀ u).1 =
      stdTriple o (shiftLoop γ₀ u.2.2.1) (u.1, x₀, u.2.1, (-u.2.2.2) +ᵥ y₀) := rfl

/-- **`φ_γ₀` in the coordinates of `Ξ`**: `φ_γ₀(c^x, θ ∗ x̂₀, c^y, θ' ∗ ŷ₀) = Ξ(c^x, c^y, kθ, -(θ + θ'))`, more
generally with a shift of `γ₀`. -/
lemma phi_shift_eq_xi {γ₀ : S1 → Q} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (μ : S1)
    (cx cy : ℝ) (θ θ' : S1) :
    phi D (o.shift_mem hγ₀ μ) (cx, θ +ᵥ x₀, cy, θ' +ᵥ y₀) =
      xiFun hγ₀ x₀ y₀ (cx, cy, μ + o.k • θ, -(θ + θ')) := by
  refine Subtype.ext ?_
  change stdTriple o _ _ = stdTriple o _ _
  have : θ' +ᵥ y₀ = (-θ) +ᵥ ((θ + θ') +ᵥ y₀) := by rw [← add_vadd, neg_add_cancel_left]
  rw [this, stdTriple_vadd, shiftLoop_shiftLoop, neg_neg]

/-- **The bijection `Ξ : ℝ × ℝ × S¹ × S¹ → S_γ`** for the choices `γ₀ ∈ [γ]`, `x̂₀`, `ŷ₀`. -/
def xi {γ₀ : S1 → Q} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) :
    ℝ × ℝ × S1 × S1 ≃ StdMaps D o :=
  Equiv.ofBijective (xiFun hγ₀ x₀ y₀) (by
    constructor
    · rintro ⟨cx, cy, m, ϑ⟩ ⟨cx', cy', m', ϑ'⟩ h
      obtain ⟨h1, h2, h3, h4⟩ := stdTriple_inj (o.isLoopEmbedding hγ₀).inj
        (congrArg Subtype.val h)
      change cx = cx' at h1; change cy = cy' at h2; change m = m' at h3
      have h5 : ϑ = ϑ' := neg_injective (vadd_right_cancel y₀ h4)
      rw [h1, h2, h3, h5]
    · rintro ⟨q, γ, hγ, cx, x, cy, y, h⟩
      obtain ⟨μ, rfl⟩ := o.exists_shift hγ₀ hγ
      refine ⟨(cx, cy, μ + o.k • (x -ᵥ x₀), -((x -ᵥ x₀) + (y -ᵥ y₀))), ?_⟩
      rw [← phi_shift_eq_xi, vsub_vadd, vsub_vadd]
      exact Subtype.ext (isStdFor_iff.1 h).symm)

@[simp] lemma xi_apply {γ₀ : S1 → Q} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)
    (u : ℝ × ℝ × S1 × S1) : xi hγ₀ x₀ y₀ u = xiFun hγ₀ x₀ y₀ u := rfl

/-- The angle of `Ξ(c^x, c^y, m, ϑ)` is `[x̂₀, (-ϑ) ∗ ŷ₀]`. -/
theorem xi_angle {γ₀ : S1 → Q} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)
    (cx cy : ℝ) (m ϑ : S1) :
    (xi hγ₀ x₀ y₀ (cx, cy, m, ϑ)).1.2.1 = ang x₀ ((-ϑ) +ᵥ y₀) := rfl

/-- `q^x ∘ σ⁺_x̂₀(s,t) = (Ts + c^x, γ₀(kt + m))` for `Ξ(c^x, c^y, m, ϑ)`. -/
theorem xi_fst {γ₀ : S1 → Q} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)
    (cx cy : ℝ) (m ϑ : S1) (p : HalfP) :
    (xi hγ₀ x₀ y₀ (cx, cy, m, ϑ)).1.1 (sigmaP x₀ p) =
      (o.T * p.1 + cx, γ₀ (o.k • p.2 + m)) :=
  (isStdFor_stdTriple (shiftLoop γ₀ m) (cx, x₀, cy, (-ϑ) +ᵥ y₀)).fst p

/-- `q^y ∘ σ⁻_ŷ₀(s',t') = (Ts' + c^y, γ₀(kt' + m + kϑ))` for `Ξ(c^x, c^y, m, ϑ)`. -/
theorem xi_snd {γ₀ : S1 → Q} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)
    (cx cy : ℝ) (m ϑ : S1) (p : HalfN) :
    (xi hγ₀ x₀ y₀ (cx, cy, m, ϑ)).1.2.2 (sigmaN y₀ p) =
      (o.T * p.1 + cy, γ₀ (o.k • p.2 + m + o.k • ϑ)) := by
  have h1 : sigmaN y₀ p = sigmaN ((-ϑ) +ᵥ y₀) (turnN ϑ p) := by
    rw [sigmaN_vadd]; congr 1; exact Prod.ext rfl (by simp)
  rw [h1]
  refine ((isStdFor_stdTriple (shiftLoop γ₀ m) (cx, x₀, cy, (-ϑ) +ᵥ y₀)).snd _).trans ?_
  simp only [orbitCyl, turnN_fst, turnN_snd, shiftLoop_apply, smul_add]
  congr 2; abel

/-- `φ_γ₀(c^x, x̂, c^y, ŷ)` in the coordinates of `Ξ`. -/
theorem phi_eq_xi {γ₀ : S1 → Q} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) (a : DecPar D) :
    phi D hγ₀ a = xi hγ₀ x₀ y₀
      (a.1, a.2.2.1, o.k • (a.2.1 -ᵥ x₀), -((a.2.1 -ᵥ x₀) + (a.2.2.2 -ᵥ y₀))) := by
  have h := phi_shift_eq_xi hγ₀ x₀ y₀ 0 a.1 a.2.2.1 (a.2.1 -ᵥ x₀) (a.2.2.2 -ᵥ y₀)
  rw [vsub_vadd, vsub_vadd, zero_add] at h
  rw [xi_apply, ← h]
  exact Subtype.ext (by change stdTriple o γ₀ a = stdTriple o _ _; rw [shiftLoop_zero])

/-- **Two coordinates `Ξ` differ by rotations**: for `γ₁ = γ₀(· + μ)`,
`Ξ₁(c^x, c^y, m, ϑ) = Ξ₀(c^x, c^y, m + μ + k(x̂₁ - x̂₀), ϑ - (x̂₁ - x̂₀) - (ŷ₁ - ŷ₀))`. -/
theorem xi_change {γ₀ : S1 → Q} (hγ₀ : γ₀ ∈ o.cls) (μ : S1) (x₀ x₁ : D.X.Dec) (y₀ y₁ : D.Y.Dec)
    (cx cy : ℝ) (m ϑ : S1) :
    xi (o.shift_mem hγ₀ μ) x₁ y₁ (cx, cy, m, ϑ) = xi hγ₀ x₀ y₀
      (cx, cy, m + (μ + o.k • (x₁ -ᵥ x₀)), ϑ + -((x₁ -ᵥ x₀) + (y₁ -ᵥ y₀))) := by
  have h := phi_shift_eq_xi hγ₀ x₀ y₀ (μ + m) cx cy (x₁ -ᵥ x₀) (-ϑ + (y₁ -ᵥ y₀))
  rw [vsub_vadd, add_vadd, vsub_vadd] at h
  rw [xi_apply, xi_apply]
  refine Eq.trans ?_ (h.trans ?_)
  · exact Subtype.ext (by
      rw [coe_xiFun]; change stdTriple o _ _ = stdTriple o _ _; rw [shiftLoop_shiftLoop])
  · refine congrArg _ (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))) <;>
    simp only <;> abel

/-! ## 4. The map `φ_γ` is `k : 1` -/

/-- **`φ_γ` is onto** (Proposition 3.4). -/
theorem phi_surjective {γ : S1 → Q} (hγ : γ ∈ o.cls) : Surjective (phi D hγ) := by
  intro q
  let x₀ : D.X.Dec := Classical.arbitrary _
  let y₀ : D.Y.Dec := Classical.arbitrary _
  obtain ⟨⟨cx, cy, m, ϑ⟩, rfl⟩ := (xi hγ x₀ y₀).surjective q
  obtain ⟨θ, hθ⟩ : ∃ θ : S1, o.k • θ = m := by
    obtain ⟨t, rfl⟩ := coeCircle_surj m
    refine ⟨((t / o.k : ℝ) : S1), ?_⟩
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀]
    exact_mod_cast (NeZero.ne o.k)
  refine ⟨(cx, θ +ᵥ x₀, cy, (-ϑ - θ) +ᵥ y₀), ?_⟩
  rw [phi_eq_xi hγ x₀ y₀]
  simp only [vadd_vsub, hθ]
  congr 4; abel

variable (D) in
/-- **The action of `ℤ_k` on `ℝ × 𝕊_x × ℝ × 𝕊_y`**:
`j ∗ (c^x, x̂, c^y, ŷ) = (c^x, e^{2πij/k}x̂, c^y, e^{-2πij/k}ŷ)`. -/
@[reducible]
def zkAction (k : ℕ) [NeZero k] : AddAction (ZMod k) (DecPar D) where
  vadd j a := (a.1, ZMod.toAddCircle j +ᵥ a.2.1, a.2.2.1, (-ZMod.toAddCircle j) +ᵥ a.2.2.2)
  zero_vadd a := by
    change (_, _, _, _) = a
    rw [map_zero, neg_zero, zero_vadd, zero_vadd]
  add_vadd j j' a := by
    change (_, _, _, _) = (_, _ +ᵥ (_ +ᵥ _), _, _ +ᵥ (_ +ᵥ _))
    rw [map_add, neg_add, add_vadd, add_vadd]
    rfl

variable (D) in
/-- The action of `ℤ_k` as a map. -/
def zk (k : ℕ) [NeZero k] (j : ZMod k) (a : DecPar D) : DecPar D := (zkAction D k).vadd j a

lemma zk_apply (k : ℕ) [NeZero k] (j : ZMod k) (a : DecPar D) :
    zk D k j a =
      (a.1, ZMod.toAddCircle j +ᵥ a.2.1, a.2.2.1, (-ZMod.toAddCircle j) +ᵥ a.2.2.2) := rfl

/-- **The action of `ℤ_k` is free.** -/
theorem zk_free (k : ℕ) [NeZero k] {j : ZMod k} {a : DecPar D} (h : zk D k j a = a) : j = 0 := by
  have h1 : ZMod.toAddCircle j +ᵥ a.2.1 = a.2.1 := congrArg (fun b : DecPar D => b.2.1) h
  exact ZMod.toAddCircle_eq_zero.1 (vadd_eq_self h1)

/-- The elements of order dividing `k` of `S¹` are the `j/k`. -/
lemma nsmul_eq_zero_iff_exists (k : ℕ) [NeZero k] (τ : S1) :
    k • τ = 0 ↔ ∃ j : ZMod k, ZMod.toAddCircle j = τ := by
  constructor
  · intro h
    obtain ⟨m, -, hm⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℝ))
      (Nat.pos_of_ne_zero (NeZero.ne k))).1 h
    refine ⟨(m : ZMod k), ?_⟩
    rw [ZMod.toAddCircle_natCast, ← hm, mul_one]
  · rintro ⟨j, rfl⟩
    rw [← map_nsmul]; simp

/-- **The fibres of `φ_γ` are the orbits of `ℤ_k`** (Proposition 3.4). -/
theorem phi_eq_iff {γ : S1 → Q} (hγ : γ ∈ o.cls) (a a' : DecPar D) :
    phi D hγ a = phi D hγ a' ↔ ∃ j : ZMod o.k, zk D o.k j a = a' := by
  obtain ⟨cx, x, cy, y⟩ := a
  obtain ⟨cx', x', cy', y'⟩ := a'
  constructor
  · intro h
    have h0 : stdTriple o γ (cx, x, cy, y) = stdTriple o γ (cx', x', cy', y') :=
      congrArg Subtype.val h
    obtain ⟨τ, rfl, rfl⟩ := ang_eq_iff.1
      (congrArg (fun q : Triple D Q => q.2.1) h0 : ang x y = ang x' y')
    rw [stdTriple_vadd] at h0
    nth_rewrite 1 [← shiftLoop_zero γ] at h0
    obtain ⟨h1, h2, h3, -⟩ := stdTriple_inj (o.isLoopEmbedding hγ).inj h0
    obtain ⟨j, hj⟩ := (nsmul_eq_zero_iff_exists o.k τ).1 h3.symm
    exact ⟨j, by rw [zk_apply, hj, h1, h2]⟩
  · rintro ⟨j, hj⟩
    rw [← hj]
    refine Subtype.ext ?_
    change stdTriple o _ _ = stdTriple o _ (_, _, _, _)
    rw [stdTriple_vadd, (nsmul_eq_zero_iff_exists o.k _).2 ⟨j, rfl⟩, shiftLoop_zero]

/-- **`φ_γ` is `k : 1`**: every fibre has exactly `k` elements. -/
theorem card_fibre {γ : S1 → Q} (hγ : γ ∈ o.cls) (q : StdMaps D o) :
    Nat.card {a : DecPar D // phi D hγ a = q} = o.k := by
  obtain ⟨a, rfl⟩ := phi_surjective hγ q
  have e : ZMod o.k ≃ {b : DecPar D // phi D hγ b = phi D hγ a} :=
    Equiv.ofBijective (fun j => ⟨zk D o.k j a, ((phi_eq_iff hγ a _).2 ⟨j, rfl⟩).symm⟩) (by
      constructor
      · intro j j' h
        have h1 : ZMod.toAddCircle j +ᵥ a.2.1 = ZMod.toAddCircle j' +ᵥ a.2.1 :=
          congrArg (fun b : {b : DecPar D // phi D hγ b = phi D hγ a} => b.1.2.1) h
        exact ZMod.toAddCircle_injective _ (vadd_right_cancel _ h1)
      · rintro ⟨b, hb⟩
        obtain ⟨j, hj⟩ := (phi_eq_iff hγ a b).1 hb.symm
        exact ⟨j, Subtype.ext hj⟩)
  rw [← Nat.card_congr e, Nat.card_zmod]

/-- **The two maps determine the angle only up to `1/k`**: `Ξ(c^x, c^y, m, ϑ)` and
`Ξ(c'^x, c'^y, m', ϑ')` have the same maps `q^x`, `q^y` if and only if the constants and the phases `m`
agree and `k(ϑ - ϑ') = 0`.  So the angle has to be kept as a component of an element of `S_γ`. -/
theorem eq_maps_iff {γ₀ : S1 → Q} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)
    (cx cx' cy cy' : ℝ) (m m' ϑ ϑ' : S1) :
    ((xi hγ₀ x₀ y₀ (cx, cy, m, ϑ)).1.1 = (xi hγ₀ x₀ y₀ (cx', cy', m', ϑ')).1.1 ∧
      (xi hγ₀ x₀ y₀ (cx, cy, m, ϑ)).1.2.2 = (xi hγ₀ x₀ y₀ (cx', cy', m', ϑ')).1.2.2) ↔
    cx = cx' ∧ cy = cy' ∧ m = m' ∧ o.k • (ϑ - ϑ') = 0 := by
  have hinj := (o.isLoopEmbedding hγ₀).inj
  constructor
  · rintro ⟨h1, h2⟩
    have e1 := congrFun h1 (sigmaP x₀ (⟨0, self_mem_Ici⟩, 0))
    have e2 := congrFun h2 (sigmaN y₀ (⟨0, self_mem_Iic⟩, 0))
    rw [xi_fst, xi_fst] at e1
    rw [xi_snd, xi_snd] at e2
    simp only [mul_zero, zero_add, smul_zero, Prod.mk.injEq] at e1 e2
    obtain ⟨e3, e4⟩ := e1
    obtain ⟨e5, e6⟩ := e2
    have e7 := hinj e4
    refine ⟨e3, e5, e7, ?_⟩
    have e8 := hinj e6
    rw [e7] at e8
    rw [smul_sub, add_left_cancel e8, sub_self]
  · rintro ⟨rfl, rfl, rfl, h⟩
    rw [smul_sub, sub_eq_zero] at h
    refine ⟨funext fun z => ?_, funext fun z => ?_⟩
    · obtain ⟨p, rfl⟩ := (sigmaP x₀).surjective z
      rw [xi_fst, xi_fst]
    · obtain ⟨p, rfl⟩ := (sigmaN y₀).surjective z
      rw [xi_snd, xi_snd, h]

end Std

end SFT
