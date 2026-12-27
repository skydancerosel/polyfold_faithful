import SFT.Orientation.MapOr
import SFT.Orientation.SurfaceIso

/-!
# The orientation of the linearized operator of a map and isomorphisms of surfaces

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (the orientations are invariant under isomorphisms); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15 and §18.3.

`e : X → Y` is an isomorphism of noded surfaces with punctures, `(a', u')` a map on `Y` and `(a, u) = (a' ∘ e + c, u' ∘ e)` with a locally constant function `c`. Nothing is assumed on `(a, u)` beyond the behaviour at the ends; in particular the maps need not be holomorphic.

* `along_map`: the linearized operators of the two maps correspond to each other.
* `OrbitData.pull`: the coordinates at the punctures of `Y`, composed with `e`. `LimFrames.pull`: the frames.
* **`mapOr_iso`**: the isomorphism takes the orientation of the linearized operator of `(a, u)` for the order `l` of the punctures to the one of `(a', u')` for the order `e(l)`. `exists_mapOr_iso`: the same, with the two isomorphisms described by their values.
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

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

open EndSystem EndSystem.EndBundle Orientation SFT.Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X Y : NodedSurface} {e : X.Iso Y} {W : EndSystem X} {W' : EndSystem Y} (hc : CompatOn e W W') {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)
  {a : X.S → ℝ} {u : X.S → Q} {a' : Y.S → ℝ} {u' : Y.S → Q} {c : X.S → ℝ} (hl : IsLocallyConstant c) (ha : ∀ y ∉ W.pts, a y = a' (e.φ y) + c y) (hu : ∀ y ∉ W.pts, u y = u' (e.φ y))
  (h : W.IsSmoothCylMap J.Jtilde a u) (h' : W'.IsSmoothCylMap J.Jtilde a' u') {ℓ m : ℕ}

/-! ## 1. The operators and the ends -/

include hc hl ha hu in
/-- **The bundles and the terms of order zero of the two maps correspond to each other.** -/
theorem along_map : Along e (mapBundle 𝒜 h) (mapBundle 𝒜 h') (mapTerm 𝒜 a u) (mapTerm 𝒜 a' u') where
  compat := hc
  P y hy := by rw [mapBundle_P, mapBundle_P, hu y hy]
  K y hy := by rw [mapBundle_K, mapBundle_K, hu y hy]
  A y hy v w := by
    rw [← mapTerm_pull (a := fun z => a' (e.φ z) + c y) (c₀ := c y) hc (fun _ _ => rfl) hu 𝒜 h' hy v w]
    have h1 : ambMap Φ a u =ᶠ[𝓝 y] ambMap Φ (fun z => a' (e.φ z) + c y) u := by
      filter_upwards [EndSystem.eventually_notMem hy, hl.eventually_eq y] with z hz hz'
      exact Prod.ext ((ha z hz).trans (by rw [hz']; rfl)) rfl
    have h2 : X.d (ambMap Φ a u) y = X.d (ambMap Φ (fun z => a' (e.φ z) + c y) u) y := h1.mfderiv_eq
    rw [mapTerm_apply, mapTerm_apply, h2]

include hc hl ha hu in
/-- **An end over a periodic orbit**, composed with `e`. -/
theorem OrbitEndAt.pull {x : X.S} (hx : x ∈ W.pts) {φ : OpenPartialHomeomorph Y.S ℂ} {ε c₁ : ℝ} {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} (h : OrbitEndAt W' J a' u' (e.φ x) φ ε c₁ P γ) : OrbitEndAt W J a u x (e.chart φ) ε (c₁ + c x) P γ := by
  refine ⟨h.sign, h.reeb, h.mem, fun m => by rw [hc.w m x hx]; exact h.adm m, ?_⟩
  have h1 := h.end_.pull (a := fun z => a' (e.φ z) + c x) (c₀ := c x) hc (fun _ _ => rfl) hu hx
  obtain ⟨s, hs⟩ := h1.hol.exists_polar_nhds (hl.eventually_eq x)
  obtain ⟨s', hs'⟩ := h1.hol.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
  refine ⟨h1.hol, h1.smooth, h1.per, h1.eq, fun k m => (h1.a_cls k m).congr (s₁ := max s s') fun p hp => ?_, h1.u_cls⟩
  rw [ha _ (hs' p ((le_max_right _ _).trans hp)).2, show c (X.polar (e.chart φ) p) = c x from (hs p ((le_max_left _ _).trans hp)).2]

namespace OrbitData

/-- **The data at the punctures of `Y`, composed with `e`.** The orbits and their trivializations are the same. -/
def pull (𝒪' : OrbitData W' J a' u') : OrbitData W J a u where
  φ x := e.chart (𝒪'.φ ((along_map hc 𝒜 hl ha hu h h').pt x))
  ε x := 𝒪'.ε ((along_map hc 𝒜 hl ha hu h h').pt x)
  c x := 𝒪'.c ((along_map hc 𝒜 hl ha hu h h').pt x) + c x.1
  P x := 𝒪'.P ((along_map hc 𝒜 hl ha hu h h').pt x)
  γ x := 𝒪'.γ ((along_map hc 𝒜 hl ha hu h h').pt x)
  end_ x := (𝒪'.end_ ((along_map hc 𝒜 hl ha hu h h').pt x)).pull hc hl ha hu (Or.inl x.2)
  ψ x := 𝒪'.ψ ((along_map hc 𝒜 hl ha hu h h').pt x)
  hψ x := 𝒪'.hψ ((along_map hc 𝒜 hl ha hu h h').pt x)

theorem Uses.pull {𝒪' : OrbitData W' J a' u'} {d : WeightSelector J} {k : ℕ} {𝔉 : OrbitFrames d k} (hU : 𝒪'.Uses 𝔉 m) : (𝒪'.pull hc 𝒜 hl ha hu h h').Uses 𝔉 m :=
  ⟨fun x => hU.ψ_eq _, fun x => (hU.w_eq _).trans (hc.w m x.1 (Or.inl x.2)).symm⟩

end OrbitData

namespace Orientation

/-! ## 2. The frames -/

variable {𝒜 h'} {𝒪' : OrbitData W' J a' u'}

/-- **The frames composed with `e`.** -/
def LimFrames.pull (L : LimFrames 𝒜 h' 𝒪') : LimFrames 𝒜 h (𝒪'.pull hc 𝒜 hl ha hu h h') where
  Θ := ((along_map hc 𝒜 hl ha hu h h').pullFrames L.pf).Φ
  at_x := ((along_map hc 𝒜 hl ha hu h h').pullFrames L.pf).at_x
  mem := ((along_map hc 𝒜 hl ha hu h h').pullFrames L.pf).mem
  cx _ := L.cx _
  loop x := L.loop ((along_map hc 𝒜 hl ha hu h h').pt x)
  chart x := congrArg e.chart (L.chart _)
  limG x k m := by
    have h1 := L.limG ((along_map hc 𝒜 hl ha hu h h').pt x) k m
    rw [← (along_map hc 𝒜 hl ha hu h h').w_eq (L.Θ ((along_map hc 𝒜 hl ha hu h h').pt x)) ((along_map hc 𝒜 hl ha hu h h').pt_at L.pf x) (Or.inl x.2) (L.mem _) m] at h1
    refine h1.congr (s₁ := 0) fun p _ => ?_
    change _ = (L.Θ _).Λ (e.φ (X.polar (e.chart (L.Θ _).φ) p)) - _
    rw [e.φ_polar]; rfl
  limL x k m := by
    have h1 := L.limL ((along_map hc 𝒜 hl ha hu h h').pt x) k m
    rw [← (along_map hc 𝒜 hl ha hu h h').w_eq (L.Θ ((along_map hc 𝒜 hl ha hu h h').pt x)) ((along_map hc 𝒜 hl ha hu h h').pt_at L.pf x) (Or.inl x.2) (L.mem _) m] at h1
    refine h1.congr (s₁ := 0) fun p _ => ?_
    change _ = (L.Θ _).Λ' (e.φ (X.polar (e.chart (L.Θ _).φ) p)) - _
    rw [e.φ_polar]; rfl

variable {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)}

/-- **The orientations of the ends correspond to each other.** -/
theorem LimFrames.ends_pull (hℓ : 2 ≤ ℓ) (L : LimFrames 𝒜 h' 𝒪') (hU : 𝒪'.Uses 𝔉 m) (hk : 2 ≤ ℓ + m) (x : W.Γ) :
    glue ((along_map hc 𝒜 hl ha hu h h').near_end (𝓕' := L.pf) m ℓ hℓ x) ((L.pull hc hl ha hu h).ends (hU.pull hc 𝒜 hl ha hu h h') hk x) = L.ends hU hk ((along_map hc 𝒜 hl ha hu h h').pt x) :=
  (glue_mapE_refl hk _ _ rfl rfl ((along_map hc 𝒜 hl ha hu h h').w_eq (L.Θ ((along_map hc 𝒜 hl ha hu h h').pt x)) ((along_map hc 𝒜 hl ha hu h h').pt_at L.pf x) (Or.inl x.2) (L.mem _) m) _ _).trans (endCast_endCast _ _ _ _ _ _ _ _ _ _)

/-! ## 3. The orientation -/

variable [Fintype W.Γ] [DecidableEq W.Γ] [Fintype W'.Γ] [DecidableEq W'.Γ] (hℓ : 2 ≤ ℓ) (hU : 𝒪'.Uses 𝔉 m) {l : List W.Γ} (hn : l.Nodup) (hn' : ∀ x, x ∈ l)

/-- **Isomorphisms of surfaces preserve the orientations of the linearized operators.** The orders of the punctures correspond to each other. -/
theorem mapOr_iso {l' : List W'.Γ} (e₁ : l' = l.map (along_map hc 𝒜 hl ha hu h h').pt) (hm : l'.Nodup) (hm' : ∀ x, x ∈ l') :
    glue ((along_map hc 𝒜 hl ha hu h h').near_crF (m := m) (isMatched_mapBundle 𝒜 h) (isMatched_mapBundle 𝒜 h') hℓ (isZeroOrder_mapTerm 𝒜 h) (isZeroOrder_mapTerm 𝒜 h') (exists_mapFrame 𝒜 h (𝒪'.pull hc 𝒜 hl ha hu h h').hasOrbitEnds) (exists_mapFrame 𝒜 h' 𝒪'.hasOrbitEnds))
      (mapOr 𝒜 h hℓ (hU.pull hc 𝒜 hl ha hu h h') hn hn') = mapOr 𝒜 h' hℓ hU hm hm' := by
  subst e₁
  obtain ⟨L⟩ := LimFrames.nonempty 𝒜 h' 𝒪'
  let A := along_map hc 𝒜 hl ha hu h h'
  obtain ⟨𝒞', -⟩ := exists_cuts (hB := isMatched_mapBundle 𝒜 h') (hℓ := hℓ) (m := m) (𝓕 := L.pf) (N := fun _ => univ) fun _ => univ_mem
  obtain ⟨𝒞, -⟩ := exists_cuts (hB := isMatched_mapBundle 𝒜 h) (hℓ := hℓ) (m := m) (𝓕 := A.pullFrames L.pf) (N := fun _ => univ) fun _ => univ_mem
  have h1 := mapOr_spec 𝒜 h hℓ (hU.pull hc 𝒜 hl ha hu h h') hn hn' (L.pull hc hl ha hu h) 𝒞
  have h2 := IsSurfOr.iso (hA := isZeroOrder_mapTerm 𝒜 h) (hA' := isZeroOrder_mapTerm 𝒜 h') (hE := exists_mapFrame 𝒜 h (𝒪'.pull hc 𝒜 hl ha hu h h').hasOrbitEnds) (hE' := exists_mapFrame 𝒜 h' 𝒪'.hasOrbitEnds) (h := isCxMatched_mapBundle 𝒜 h) (h' := isCxMatched_mapBundle 𝒜 h')
    A (𝒞 := 𝒞) 𝒞' (u := (L.pull hc hl ha hu h).ends (hU.pull hc 𝒜 hl ha hu h h') (hℓ.trans (Nat.le_add_right ℓ m))) (u' := L.ends hU (hℓ.trans (Nat.le_add_right ℓ m))) (fun x => L.ends_pull hc hl ha hu h hℓ hU (hℓ.trans (Nat.le_add_right ℓ m)) x) (l := l.reverse) (r := mapOr 𝒜 h hℓ (hU.pull hc 𝒜 hl ha hu h h') hn hn') h1
  rw [List.map_reverse] at h2
  exact eq_mapOr 𝒜 h' hℓ hU hm hm' L 𝒞' h2

/-- **The same with the two isomorphisms described by their values**: `(S s)(e(y)) = s(y)` and `(T ξ)(e(y)) (Te v) = ξ(y) v`. -/
theorem exists_mapOr_iso {l' : List W'.Γ} (e₁ : l' = l.map (along_map hc 𝒜 hl ha hu h h').pt) (hm : l'.Nodup) (hm' : ∀ x, x ∈ l') :
    ∃ (S : (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m ≃L[ℝ] (sec (isMatched_mapBundle 𝒜 h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (T : ((mapBundle 𝒜 h).sp ℓ hℓ) m ≃L[ℝ] ((mapBundle 𝒜 h').sp ℓ hℓ) m)
      (hN : Near S T (floorSec 𝒜 h (𝒪'.pull hc 𝒜 hl ha hu h h').hasOrbitEnds hℓ m) (floorSec 𝒜 h' 𝒪'.hasOrbitEnds hℓ m)),
      (∀ v y, sev (isMatched_mapBundle 𝒜 h') (hℓ.trans (Nat.le_succ ℓ)) m (e.φ y) (S v) = sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y v) ∧ (∀ ξ y v, (mapBundle 𝒜 h').ev hℓ m (e.φ y) (T ξ) (e.D y v) = (mapBundle 𝒜 h).ev hℓ m y ξ v) ∧
      (∀ v, (floorSec 𝒜 h' 𝒪'.hasOrbitEnds hℓ m).1 (S v) = T ((floorSec 𝒜 h (𝒪'.pull hc 𝒜 hl ha hu h h').hasOrbitEnds hℓ m).1 v)) ∧
      glue hN (mapOr 𝒜 h hℓ (hU.pull hc 𝒜 hl ha hu h h') hn hn') = mapOr 𝒜 h' hℓ hU hm hm' :=
  ⟨(along_map hc 𝒜 hl ha hu h h').secI (isMatched_mapBundle 𝒜 h) (isMatched_mapBundle 𝒜 h') _ m, (along_map hc 𝒜 hl ha hu h h').formI hℓ m, _, (along_map hc 𝒜 hl ha hu h h').secI_apply _ _ _, (along_map hc 𝒜 hl ha hu h h').formI_apply hℓ,
    (along_map hc 𝒜 hl ha hu h h').crF_iso _ _ hℓ _ _ _ _, mapOr_iso hc hl ha hu h hℓ hU hn hn' e₁ hm hm'⟩

end Orientation

end SFT
