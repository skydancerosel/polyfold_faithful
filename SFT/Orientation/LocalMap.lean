import SFT.Orientation.FreeBase
import SFT.Orientation.LocalPoints
import SFT.Orientation.MapIso

/-!
# The free ends of a glued map

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15 and §18.3.

`(a, u)` is a map on `X`, for example on the union of two floors, and `(a', u')` a map on the glued surface `X'`. Where `X` and `X'` agree, by `τ`, the maps agree up to a locally constant function: `(a', u') = (a ∘ τ + c, u ∘ τ)`. The floors are shifted against each other, so `c` is not constant.

* **`DomLoc.surfLoc`**: the linearized operators of the two maps correspond to each other under `τ`.
* `OrbitData.free`, `LimFrames.free`: the coordinates and the frames at the free ends, composed with `τ`; **`LimFrames.ends_free`**: the orientations of the ends correspond to each other.
* **`mapOr_free`**: the total gluing takes the orientation of the linearized operator of `(a, u)` for the order `l₀, l` of the punctures, `l₀` those at the interface, to the one of `(a', u')` for the order `l` of the free ends.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General
open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop)

noncomputable section

namespace SFT

open EndSystem EndSystem.EndBundle SFT.Orientation SFT.Glue

/-! ## 1. The maps where the surfaces agree -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} (t : DomLoc W W') {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)
  {a : X.S → ℝ} {u : X.S → Q} {a' : X'.S → ℝ} {u' : X'.S → Q} {c : X'.S → ℝ} (hc : ∀ y ∈ t.τ.source, ∀ᶠ z in 𝓝 y, c z = c y) (ha : ∀ y ∈ t.τ.source, y ∉ W'.pts → a' y = a (t.τ y) + c y) (hu : ∀ y ∈ t.τ.source, y ∉ W'.pts → u' y = u (t.τ y))
  (h : W.IsSmoothCylMap J.Jtilde a u) (h' : W'.IsSmoothCylMap J.Jtilde a' u') {ℓ m : ℕ}

namespace Orientation

include hc ha hu h 𝒜 in
/-- The derivative of the map on `X'`. -/
theorem DomLoc.d_ambMap {y : X'.S} (hy : y ∈ t.τ.source) (hW : y ∉ W'.pts) : X'.d (ambMap Φ a' u') y = (X.d (ambMap Φ a u) (t.τ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) t.τ y : E2 →L[ℝ] E2) := by
  have hy' : t.τ y ∉ W.pts := fun h1 => hW ((t.pts y hy).2 h1)
  have h0 : ambMap Φ a' u' =ᶠ[𝓝 y] fun z => ambMap Φ a u (t.τ z) + (c y, 0) := by
    filter_upwards [EndSystem.eventually_notMem hW, t.τ.open_source.mem_nhds hy, hc y hy] with z hz hz' hc'
    exact Prod.ext ((ha z hz' hz).trans (by rw [hc']; rfl)) ((congrArg Φ (hu z hz' hz)).trans (add_zero _).symm)
  have hd : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) (ambMap Φ a u) (t.τ y) (X.d (ambMap Φ a u) (t.τ y)) := ((smooth_ambMap 𝒜 (h.smooth _ hy').1 (h.smooth _ hy').2).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) t.τ y (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) t.τ y) := (((t.smooth y hy).contMDiffAt (t.τ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := hd.comp y h1
  have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) (fun z => ambMap Φ a u (t.τ z) + ((c y, 0) : ℝ × (ι → ℝ))) y ((X.d (ambMap Φ a u) (t.τ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) t.τ y : E2 →L[ℝ] E2)) := ⟨h2.1.add continuousAt_const, h2.2.add_const _⟩
  exact h0.mfderiv_eq.trans h3.mfderiv

/-- **The linearized operators of the two maps correspond to each other** where the surfaces agree. -/
def DomLoc.surfLoc (hc : ∀ y ∈ t.τ.source, ∀ᶠ z in 𝓝 y, c z = c y) (ha : ∀ y ∈ t.τ.source, y ∉ W'.pts → a' y = a (t.τ y) + c y) (hu : ∀ y ∈ t.τ.source, y ∉ W'.pts → u' y = u (t.τ y)) (h : W.IsSmoothCylMap J.Jtilde a u) (h' : W'.IsSmoothCylMap J.Jtilde a' u') : SurfLoc (mapBundle 𝒜 h) (mapBundle 𝒜 h') (mapTerm 𝒜 a u) (mapTerm 𝒜 a' u') where
  τ := t.τ
  smooth := t.smooth
  smooth_symm := t.smooth_symm
  hol := t.hol
  pts := t.pts
  w := t.w
  P y hy hW := by rw [mapBundle_P, mapBundle_P, hu y hy hW]
  K y hy hW := by rw [mapBundle_K, mapBundle_K, hu y hy hW]
  A y hy hW v w := by
    have h1 := t.d_ambMap 𝒜 hc ha hu h hy hW
    have h2 : X'.d (ambMap Φ a' u') y (X'.j.J y w) = X.d (ambMap Φ a u) (t.τ y) (X.j.J (t.τ y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) t.τ y : E2 →L[ℝ] E2) w)) := (congrArg (fun T : E2 →L[ℝ] ℝ × (ι → ℝ) => T (X'.j.J y w)) h1).trans (congrArg (X.d (ambMap Φ a u) (t.τ y)) (t.hol y hy w))
    refine (mapTerm_apply 𝒜 y v w).trans (Eq.trans ?_ (mapTerm_apply 𝒜 (t.τ y) v _).symm)
    rw [h2, h1, hu y hy hW]; rfl

include 𝒜 hc ha hu h h' in
/-- **An end over a periodic orbit**, composed with `τ`. -/
theorem DomLoc.orbitEndAt {x' : X'.S} (hx : x' ∈ t.τ.source) (hW : x' ∈ W'.pts) {φ : OpenPartialHomeomorph X.S ℂ} {ε c₁ : ℝ} {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} (h1 : OrbitEndAt W J a u (t.τ x') φ ε c₁ P γ) : OrbitEndAt W' J a' u' x' (t.τ.trans φ) ε (c₁ + c x') P γ := by
  refine ⟨h1.sign, h1.reeb, h1.mem, fun m => by rw [t.w m x' hx hW]; exact h1.adm m, ?_⟩
  have hol := (t.surfLoc 𝒜 hc ha hu h h').isHolChart h1.end_.hol hx rfl
  obtain ⟨s, hs⟩ := hol.exists_polar_nhds (hc x' hx)
  obtain ⟨s', hs'⟩ := hol.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W') x')
  obtain ⟨s'', hs''⟩ := h1.end_.hol.exists_polar_mem (nhdsWithin_le_nhds (t.τ.open_target.mem_nhds (t.τ.map_source hx)))
  have e1 : ∀ p : ℝ × ℝ, max s (max s' s'') ≤ p.1 → X'.polar (t.τ.trans φ) p ∈ t.τ.source ∧ X'.polar (t.τ.trans φ) p ∉ W'.pts ∧ t.τ (X'.polar (t.τ.trans φ) p) = X.polar φ p ∧ c (X'.polar (t.τ.trans φ) p) = c x' := fun p hp =>
    have h2 := (hs'' p ((le_max_right _ _).trans ((le_max_right _ _).trans hp))).2
    ⟨t.τ.map_target h2, (hs' p ((le_max_left _ _).trans ((le_max_right _ _).trans hp))).2, t.τ.right_inv h2, (hs p ((le_max_left _ _).trans hp)).2⟩
  refine ⟨hol, h1.end_.smooth, h1.end_.per, h1.end_.eq, fun k m => ?_, fun f hf k m => ?_⟩
  · rw [t.w m x' hx hW]
    refine (h1.end_.a_cls k m).congr (s₁ := max s (max s' s'')) fun p hp => ?_
    obtain ⟨k1, k2, k3, k4⟩ := e1 p hp
    rw [ha _ k1 k2, k3, k4]; ring
  · rw [t.w m x' hx hW]
    refine (h1.end_.u_cls f hf k m).congr (s₁ := max s (max s' s'')) fun p hp => ?_
    obtain ⟨k1, k2, k3, k4⟩ := e1 p hp
    rw [hu _ k1 k2, k3]

end Orientation

/-! ## 2. The data at the free ends -/

variable {t 𝒜 hc ha hu h h'} (e : FreeEnds (t.surfLoc 𝒜 hc ha hu h h'))

/-- **The data at the free ends, composed with `τ`.** The orbits and their trivializations are the same. -/
def OrbitData.free (𝒪 : OrbitData W J a u) : OrbitData W' J a' u' where
  φ x := t.τ.trans (𝒪.φ (e.f x))
  ε x := 𝒪.ε (e.f x)
  c x := 𝒪.c (e.f x) + c x.1
  P x := 𝒪.P (e.f x)
  γ x := 𝒪.γ (e.f x)
  end_ x := t.orbitEndAt 𝒜 hc ha hu h h' (e.mem x) (Or.inl x.2) (by have := 𝒪.end_ (e.f x); rwa [← e.eq x] at this)
  ψ x := 𝒪.ψ (e.f x)
  hψ x := 𝒪.hψ (e.f x)

theorem OrbitData.Uses.free {𝒪 : OrbitData W J a u} {d : WeightSelector J} {k : ℕ} {𝔉 : OrbitFrames d k} (hU : 𝒪.Uses 𝔉 m) : (𝒪.free e).Uses 𝔉 m :=
  ⟨fun x => hU.ψ_eq _, fun x => (hU.w_eq _).trans (by rw [t.w m x.1 (e.mem x) (Or.inl x.2)]; exact congrArg (W.w m) (e.eq x).symm)⟩

namespace Orientation

variable {𝒪 : OrbitData W J a u}

/-- **The frames at the free ends, composed with `τ`.** -/
def LimFrames.free (L : LimFrames 𝒜 h 𝒪) : LimFrames 𝒜 h' (𝒪.free e) where
  Θ := (e.frames L.pf).Φ
  at_x := (e.frames L.pf).at_x
  mem := (e.frames L.pf).mem
  cx _ := L.cx _
  loop x := L.loop (e.f x)
  chart x := congrArg t.τ.trans (L.chart _)
  limG x k m := by
    have h1 := L.limG (e.f x) k m
    rw [show W.w m (L.Θ (e.f x)).x = W'.w m x.1 from (t.surfLoc 𝒜 hc ha hu h h').w_eq (L.pf.Φ (e.f x)) (e.mem x) (e.at_x L.pf x) (Or.inl (L.pf.mem_Γ _)) m] at h1
    obtain ⟨s, hs⟩ := (L.Θ (e.f x)).hφ.exists_polar_mem (nhdsWithin_le_nhds (t.τ.open_target.mem_nhds (e.at_x L.pf x ▸ t.τ.map_source (e.mem x))))
    refine h1.congr (s₁ := s) fun p hp => ?_
    exact (congrArg (fun y => (L.Θ (e.f x)).Λ y - _) ((t.surfLoc 𝒜 hc ha hu h h').polar_eq (hs p hp).2)).symm
  limL x k m := by
    have h1 := L.limL (e.f x) k m
    rw [show W.w m (L.Θ (e.f x)).x = W'.w m x.1 from (t.surfLoc 𝒜 hc ha hu h h').w_eq (L.pf.Φ (e.f x)) (e.mem x) (e.at_x L.pf x) (Or.inl (L.pf.mem_Γ _)) m] at h1
    obtain ⟨s, hs⟩ := (L.Θ (e.f x)).hφ.exists_polar_mem (nhdsWithin_le_nhds (t.τ.open_target.mem_nhds (e.at_x L.pf x ▸ t.τ.map_source (e.mem x))))
    refine h1.congr (s₁ := s) fun p hp => ?_
    exact (congrArg (fun y => (L.Θ (e.f x)).Λ' y - _) ((t.surfLoc 𝒜 hc ha hu h h').polar_eq (hs p hp).2)).symm

variable {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)}

/-- **The orientations of the ends correspond to each other.** -/
theorem LimFrames.ends_free (hℓ : 2 ≤ ℓ) (L : LimFrames 𝒜 h 𝒪) (hU : 𝒪.Uses 𝔉 m) (hk : 2 ≤ ℓ + m) : e.ends hℓ (L.ends hU hk) = (L.free e).ends (hU.free e) hk := funext fun x =>
  (glue_mapE_refl hk _ _ rfl rfl ((t.surfLoc 𝒜 hc ha hu h h').w_eq (L.pf.Φ (e.f x)) (e.mem x) (e.at_x L.pf x) (Or.inl (L.pf.mem_Γ _)) m) _ _).trans (endCast_endCast _ _ _ _ _ _ _ _ _ _)

/-! ## 3. The orientation -/

variable [Fintype W.Γ] [DecidableEq W.Γ] [Fintype W'.Γ] [DecidableEq W'.Γ] (hℓ : 2 ≤ ℓ) (hU : 𝒪.Uses 𝔉 m)
  {K G₀ H₀ : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]
  {S : (K × (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec (isMatched_mapBundle 𝒜 h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × G₀} {Γ : (((mapBundle 𝒜 h).sp ℓ hℓ) m) ≃L[ℝ] (((mapBundle 𝒜 h').sp ℓ hℓ) m) × H₀}
  {evK : X.S → (K × (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) →ₗ[ℝ] ℝ × (ι → ℝ)} {s₀ : Finset W.Γ} {b : K →L[ℝ] ((mapBundle 𝒜 h).sp ℓ hℓ) m} {S₀ : FredholmOp G₀ H₀}

/-- **The free ends of a glued map.** The total gluing `S`, `Γ` at the ends `s₀` is local near the free ends, and it takes the orientation `κ ∧ r₀` for the loops at the interface, in the order `l₀`, to the complex orientation (`neck`). Then it takes the orientation of the linearized operator of `(a, u)` for the
order `l₀, l` of the punctures to the one of `(a', u')` for the order `l`. The coordinates, orbits and trivializations at the free ends are the same. -/
theorem mapOr_free (L : LimFrames 𝒜 h 𝒪) {𝒞 : Cuts L.pf (isMatched_mapBundle 𝒜 h) hℓ m} (h1 : ∀ i, tsupport (𝒞.χ (e.f i)).χ ⊆ t.τ.target) (h2 : ∀ i, tsupport (𝒞.C (e.f i)).χ.χ ⊆ t.τ.target) (hS : LocalS (t.surfLoc 𝒜 hc ha hu h h') hℓ S evK) (hΓ : LocalF (t.surfLoc 𝒜 hc ha hu h h') hℓ Γ)
    (hs : ∀ i, e.f i ∉ s₀) (hs' : s₀ ∪ Finset.univ.map e.f = Finset.univ)
    (k : Near S Γ (colsOp b (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m)) (prodOp (floorSec 𝒜 h' (𝒪.free e).hasOrbitEnds hℓ m) S₀)) (h₀ : IsIso S₀) (κ : Or (zK K))
    {l₀ : List W.Γ} {r₀ : Or ((surfEx 𝒞 (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds)).T s₀)}
    (hr₀ : EndExchange.Glued (surfStart 𝒞 (isCxMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) (L.ends hU (hℓ.trans (Nat.le_add_right ℓ m)))) l₀.reverse s₀ r₀)
    (neck : totGlueOr (e.base_of_full h1 h2 hS hΓ hs hs' k) h₀ (colsOr b κ r₀) = (surfStart (e.cuts 𝒞 h1 h2 (isMatched_mapBundle 𝒜 h')) (isCxMatched_mapBundle 𝒜 h') (isZeroOrder_mapTerm 𝒜 h') (exists_mapFrame 𝒜 h' (𝒪.free e).hasOrbitEnds) (e.ends hℓ (L.ends hU (hℓ.trans (Nat.le_add_right ℓ m))))).c)
    {l : List W'.Γ} (hl : l.Nodup) (hl' : ∀ x, x ∈ l) (hm : (l₀ ++ l.map e.f).Nodup) (hm' : ∀ x, x ∈ l₀ ++ l.map e.f) :
    totGlueOr k h₀ (colsOr b κ (mapOr 𝒜 h hℓ hU hm hm')) = mapOr 𝒜 h' hℓ (hU.free e) hl hl' := by
  obtain ⟨𝒞', -⟩ := exists_cuts (hB := isMatched_mapBundle 𝒜 h') (hℓ := hℓ) (m := m) (𝓕 := (L.free e).pf) (N := fun _ => univ) fun _ => univ_mem
  have k1 := mapOr_spec 𝒜 h hℓ hU hm hm' L 𝒞
  rw [List.reverse_append, ← List.map_reverse] at k1
  have k2 := IsSurfOr.free_of_full e h1 h2 hS hΓ hs hs' k h₀ κ hr₀ neck (fun i => List.mem_reverse.2 (hl' i)) k1 𝒞'
  rw [L.ends_free e hℓ hU] at k2
  exact eq_mapOr 𝒜 h' hℓ (hU.free e) hl hl' (L.free e) 𝒞' k2

end Orientation

end SFT
