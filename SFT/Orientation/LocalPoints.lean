import SFT.Orientation.LocalFrames

/-!
# Sections and forms carried along a map which is defined on an open set

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §10.1 and §15; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4.

A glued surface is covered by the part where it is the given surface, and by the necks, which are annuli around the punctures of the given surface. So a section on the glued surface is, near every point, a section of the given surface, carried along a holomorphic map `τ` from an open set, up to an
isomorphism `M` of the fibres. The same holds in the other direction.

* `DomLoc`: a holomorphic map `τ` from an open subset of `X'` to `X` which respects the points with weights; `DomLoc.symm`.
* `BunLoc`: together with isomorphisms `M` of the fibres which commute with the complex structures; `BunLoc.symm`.
* `SecAt`, `FormAt`: the conditions on a section and on a form at one point; `mem_secs_of_at`, `mem_forms_of_at`.
* **`BunLoc.secAt_pull`**, **`BunLoc.formAt_pull`**: `M · (h ∘ τ)` and `M · (ξ ∘ Tτ)` satisfy them.
* **`exists_sec_patch`**, **`exists_form_patch`**: sections and forms which are given on the sets of an open covering; `exists_clm_patch`: operators which are given in this way.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle

/-! ## 1. Maps from an open set -/

/-- **A holomorphic map `τ` from an open subset of `X'` to `X`** which respects the points with weights. -/
structure DomLoc {X X' : NodedSurface} (W : EndSystem X) (W' : EndSystem X') where
  τ : OpenPartialHomeomorph X'.S X.S
  smooth : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ τ τ.source
  smooth_symm : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ τ.symm τ.target
  hol : ∀ y ∈ τ.source, ∀ v : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) τ y (X'.j.J y v) : E2) = X.j.J (τ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) τ y v)
  pts : ∀ y ∈ τ.source, (y ∈ W'.pts ↔ τ y ∈ W.pts)
  w : ∀ m, ∀ y ∈ τ.source, y ∈ W'.pts → W'.w m y = W.w m (τ y)

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'}

namespace DomLoc

/-- The identity is an example. -/
def refl (W : EndSystem X) : DomLoc W W where
  τ := OpenPartialHomeomorph.refl X.S
  smooth := contMDiffOn_id
  smooth_symm := contMDiffOn_id
  hol y _ v := by
    have h : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (OpenPartialHomeomorph.refl X.S) y = ContinuousLinearMap.id ℝ E2 := mfderiv_id
    rw [h]; rfl
  pts _ _ := Iff.rfl
  w _ _ _ _ := rfl

variable (t : DomLoc W W')

/-- `τ` with the trivial bundles of rank one. -/
def triv : SurfLoc (EndBundle.const W (ContinuousLinearMap.mul ℝ ℂ Complex.I) fun v => by simp [← mul_assoc]) (EndBundle.const W' (ContinuousLinearMap.mul ℝ ℂ Complex.I) fun v => by simp [← mul_assoc]) 0 0 where
  τ := t.τ
  smooth := t.smooth
  smooth_symm := t.smooth_symm
  hol := t.hol
  pts := t.pts
  w := t.w
  P _ _ _ := rfl
  K _ _ _ := rfl
  A _ _ _ _ _ := rfl

/-- The derivative of `τ`. -/
def D (y : X'.S) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) t.τ y

variable {t} {y : X'.S}

lemma D_J (hy : y ∈ t.τ.source) (v : E2) : t.D y (X'.j.J y v) = X.j.J (t.τ y) (t.D y v) := t.hol y hy v

lemma smoothAt (hy : y ∈ t.τ.source) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ t.τ y := (t.smooth y hy).contMDiffAt (t.τ.open_source.mem_nhds hy)

lemma notMem (hy : y ∈ t.τ.source) (hW : y ∉ W'.pts) : t.τ y ∉ W.pts := fun h => hW ((t.pts y hy).2 h)

variable {φ : OpenPartialHomeomorph X.S ℂ}

/-- **The coordinate `φ ∘ τ`.** -/
lemma isHolChart (hy : y ∈ t.τ.source) (hφ : X.IsHolChart φ (t.τ y)) : X'.IsHolChart (t.τ.trans φ) y := t.triv.isHolChart hφ hy rfl

lemma D_vec {x : X.S} (hφ : X.IsHolChart φ x) {x' : X'.S} (hx' : X'.IsHolChart (t.τ.trans φ) x') (hy : y ∈ t.τ.source) (hs : t.τ y ∈ φ.source) (c : ℂ) : t.D y (X'.vec (t.τ.trans φ) y c) = X.vec φ (t.τ y) c := by
  have b1 : X.dφ φ (t.τ y) (t.D y (X'.vec (t.τ.trans φ) y c)) = c :=
    (congrArg (fun T : E2 →L[ℝ] ℂ => T _) (t.triv.hasD_chart hφ hy hs).mfderiv).symm.trans (hx'.dφ_vec ⟨hy, hs⟩ _)
  have b2 := hφ.vec_dφ hs (t.D y (X'.vec (t.τ.trans φ) y c))
  rw [b1] at b2; exact b2.symm

lemma polar_eq {p : ℝ × ℝ} (hp : X.polar φ p ∈ t.τ.target) : t.τ (X'.polar (t.τ.trans φ) p) = X.polar φ p := t.τ.right_inv hp

/-- The class `H^k_loc` under `τ`. -/
theorem hloc_comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : X.S → F} (hy : y ∈ t.τ.source) (hf : SobInvHloc k f (t.τ y)) : SobInvHloc k (fun z => f (t.τ z)) y := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart (t.τ y)
  have h1 := t.isHolChart hy hφ
  rw [NodedSurface.hloc_iff_chart hφ hφ.1] at hf
  rw [NodedSurface.hloc_iff_chart h1 h1.1]
  refine hf.congr ?_
  have h2 : t.τ y ∈ φ.source ∩ t.τ.target := ⟨hφ.1, t.τ.map_source hy⟩
  have h3 : ∀ᶠ w in 𝓝 (φ (t.τ y)), φ.symm w ∈ t.τ.target :=
    (φ.continuousAt_symm (φ.map_source hφ.1)).eventually (by rw [φ.left_inv hφ.1]; exact t.τ.open_target.mem_nhds h2.2)
  filter_upwards [h3] with w hw
  exact congrArg f (t.τ.right_inv hw).symm

variable (t) in
/-- **The inverse map.** -/
def symm : DomLoc W' W where
  τ := t.τ.symm
  smooth := t.smooth_symm
  smooth_symm := by rw [t.τ.symm_symm]; exact t.smooth
  hol z hz v := by
    have hy := t.τ.map_target hz
    have hz' : t.τ (t.τ.symm z) = z := t.τ.right_inv hz
    have h1 : ∀ w, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) t.τ.symm z (t.D (t.τ.symm z) w) : E2) = w := fun w => by
      have := t.triv.symm_D (y := t.τ.symm z) hy w
      change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) t.τ.symm (t.τ (t.τ.symm z)) (t.D (t.τ.symm z) w) : E2) = w at this
      rwa [hz'] at this
    have h2 : ∃ w, t.D (t.τ.symm z) w = v := by
      have a1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) t.τ.symm z (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) t.τ.symm z) := (((t.smooth_symm z hz).contMDiffAt (t.τ.open_target.mem_nhds hz)).mdifferentiableAt (by simp)).hasMFDerivAt
      have a2 := (t.triv.hasD hy).comp z a1
      have a3 : t.τ ∘ t.τ.symm =ᶠ[𝓝 z] id := by filter_upwards [t.τ.open_target.mem_nhds hz] with q hq using t.τ.right_inv hq
      have a4 := (a2.congr_of_eventuallyEq a3.symm).mfderiv
      rw [mfderiv_id] at a4
      exact ⟨_, (congrArg (fun T : E2 →L[ℝ] E2 => T v) a4).symm⟩
    obtain ⟨w, rfl⟩ := h2
    have h3 : X.j.J z (t.D (t.τ.symm z) w) = t.D (t.τ.symm z) (X'.j.J (t.τ.symm z) w) := by rw [t.D_J hy, hz']
    rw [h3, h1, h1]
  pts z hz := by
    have h := t.pts _ (t.τ.map_target hz)
    rw [t.τ.right_inv hz] at h; exact h.symm
  w m z hz hW := by
    have h := t.pts _ (t.τ.map_target hz)
    rw [t.τ.right_inv hz] at h
    have h1 := t.w m _ (t.τ.map_target hz) (h.2 hW)
    rw [t.τ.right_inv hz] at h1; exact h1.symm

lemma symm_D (hy : y ∈ t.τ.source) (v : E2) : t.symm.D (t.τ y) (t.D y v) = v := t.triv.symm_D hy v

lemma D_symm {z : X.S} (hz : z ∈ t.τ.target) (v : E2) : t.D (t.τ.symm z) (t.symm.D z v) = v := by
  have h := t.symm.symm_D (y := z) hz v
  have e : t.symm.symm.D (t.symm.τ z) = t.D (t.τ.symm z) := by
    change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) t.τ.symm.symm (t.τ.symm z) : E2 →L[ℝ] E2) = _
    rw [t.τ.symm_symm]; rfl
  rwa [e] at h

end DomLoc

/-! ## 2. The conditions at one point -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F} {ℓ m : ℕ}

variable (B ℓ m) in
/-- **The conditions on a section at the point `y`.** -/
def SecAt (h : X.S → F) (y : X.S) : Prop :=
  (y ∉ W.pts → SobInvHloc (ℓ + m) h y ∧ B.P y (h y) = h y) ∧ (y ∈ W.pts → ∃ φ, X.IsHolChart φ y ∧ EndClass (ℓ + m) (W.w m y) (fun p => h (X.polar φ p)) (h y))

theorem SecAt.congr {h h' : X.S → F} {y : X.S} (hh : SecAt B ℓ m h y) (e : h' =ᶠ[𝓝 y] h) : SecAt B ℓ m h' y := by
  refine ⟨fun hy => ⟨NodedSurface.hloc_congr (hh.1 hy).1 e.symm, by rw [e.self_of_nhds]; exact (hh.1 hy).2⟩, fun hy => ?_⟩
  obtain ⟨φ, hφ, h1⟩ := hh.2 hy
  obtain ⟨s, hs⟩ := hφ.exists_polar_nhds e
  rw [e.self_of_nhds]
  exact ⟨φ, hφ, h1.congr (s₁ := s) fun p hp => (hs p hp).2.symm⟩

theorem secAt_of_mem {hℓ : 2 ≤ ℓ} {h : X.S → F} (hh : h ∈ B.secs ℓ hℓ m) (y : X.S) : SecAt B ℓ m h y :=
  ⟨fun hy => ⟨EndSystem.hloc_of_mem hh.1 hy, hh.2 y hy⟩, fun hy => let ⟨φ, hφ⟩ := X.exists_isHolChart y; ⟨φ, hφ, EndSystem.end_of_mem hh.1 hy hφ⟩⟩

/-- **The conditions are local.** -/
theorem mem_secs_of_at (hℓ : 2 ≤ ℓ) {h : X.S → F} (hh : ∀ y, SecAt B ℓ m h y) (hΓ : ∀ x ∈ W.Γ, h x = 0) (hD : ∀ x y, s(x, y) ∈ W.D → h x = h y) : h ∈ B.secs ℓ hℓ m :=
  have h1 := fun y hy => (hh y).2 hy
  have h2 := fun y hy => ((hh y).1 hy).1
  ⟨mem_maps.2 ⟨EndSystem.continuous_of_classes hℓ h1 h2, hΓ, hD, h1, h2⟩, fun y hy => ((hh y).1 hy).2⟩

variable (B) in
/-- A form is anti-linear near `y`. -/
def AntiNear (ξ : X.S → E2 →L[ℝ] F) (y : X.S) : Prop := ∀ᶠ z in 𝓝 y, (z ∉ W.pts → ∀ v, ξ z (X.j.J z v) = -B.K z (ξ z v)) ∧ (z ∈ W.pts → ξ z = 0)

variable (B ℓ m) in
/-- **The conditions on a form at the point `y`.** -/
def FormAt (ξ : X.S → E2 →L[ℝ] F) (y : X.S) : Prop :=
  AntiNear B ξ y ∧ (y ∉ W.pts → ∃ φ, X.IsHolChart φ y ∧ SobInvHloc (ℓ + m) (fun z => ξ z (X.vec φ z 1)) y) ∧
    (y ∈ W.pts → ∃ φ, X.IsHolChart φ y ∧ P1WiEnd (ℓ + m) (W.w m y) fun p => ξ (X.polar φ p) (X.ds φ (X.polar φ p)))

theorem FormAt.congr {ξ ξ' : X.S → E2 →L[ℝ] F} {y : X.S} (hh : FormAt B ℓ m ξ y) (e : ξ' =ᶠ[𝓝 y] ξ) : FormAt B ℓ m ξ' y := by
  refine ⟨?_, fun hy => ?_, fun hy => ?_⟩
  · filter_upwards [hh.1, e] with z h1 h2
    rw [h2]; exact h1
  · obtain ⟨φ, hφ, h1⟩ := hh.2.1 hy
    refine ⟨φ, hφ, NodedSurface.hloc_congr h1 ?_⟩
    filter_upwards [e] with z hz using by rw [hz]
  · obtain ⟨φ, hφ, h1⟩ := hh.2.2 hy
    obtain ⟨s, hs⟩ := hφ.exists_polar_nhds e
    refine ⟨φ, hφ, h1.congr (s₁ := s) fun p hp => ?_⟩
    have h2 : ξ' (X.polar φ p) = ξ (X.polar φ p) := (hs p hp).2
    rw [h2]

theorem formAt_of_mem {ξ : X.S → E2 →L[ℝ] F} (hξ : ξ ∈ B.forms ℓ m) (y : X.S) : FormAt B ℓ m ξ y :=
  ⟨Eventually.of_forall fun z => ⟨hξ.1.anti z, hξ.1.zero z⟩, fun hy => hξ.2.2 y hy, fun hy => hξ.2.1 y hy⟩

/-- **The conditions are local.** -/
theorem mem_forms_of_at {ξ : X.S → E2 →L[ℝ] F} (hξ : ∀ y, FormAt B ℓ m ξ y) : ξ ∈ B.forms ℓ m :=
  mem_forms.2 ⟨⟨fun y => (hξ y).1.self_of_nhds.1, fun y => (hξ y).1.self_of_nhds.2⟩, fun y hy => (hξ y).2.2 hy, fun y hy => (hξ y).2.1 hy⟩

/-! ## 3. Isomorphisms of the bundles along `τ` -/

variable (B B') in
/-- **A map `τ` from an open subset of `X'` to `X` with isomorphisms `M(y)` from the fibre at `τ(y)` to the one at `y`**, with the inverses `M'(y)`. They commute with the complex structures, and they are the identity near the points with weights. -/
structure BunLoc extends DomLoc W W' where
  M : X'.S → F →L[ℝ] F
  M' : X'.S → F →L[ℝ] F
  smooth_M : ∀ y ∈ τ.source, y ∉ W'.pts → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F) ∞ M y
  smooth_M' : ∀ y ∈ τ.source, y ∉ W'.pts → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F) ∞ M' y
  near : ∀ y ∈ τ.source, y ∈ W'.pts → ∀ᶠ z in 𝓝 y, M z = ContinuousLinearMap.id ℝ F ∧ M' z = ContinuousLinearMap.id ℝ F
  proj : ∀ y ∈ τ.source, y ∉ W'.pts → ∀ v, B.P (τ y) v = v → B'.P y (M y v) = M y v
  proj' : ∀ y ∈ τ.source, y ∉ W'.pts → ∀ v, B'.P y v = v → B.P (τ y) (M' y v) = M' y v
  inv : ∀ y ∈ τ.source, y ∉ W'.pts → ∀ v, B.P (τ y) v = v → M' y (M y v) = v
  inv' : ∀ y ∈ τ.source, y ∉ W'.pts → ∀ v, B'.P y v = v → M y (M' y v) = v
  K : ∀ y ∈ τ.source, y ∉ W'.pts → ∀ v, B.P (τ y) v = v → B'.K y (M y v) = M y (B.K (τ y) v)

namespace BunLoc

/-- **The local isomorphism of a surface where the bundles agree.** -/
def ofSurf {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} (a : SurfLoc B B' A A') : BunLoc B B' where
  τ := a.τ
  smooth := a.smooth
  smooth_symm := a.smooth_symm
  hol := a.hol
  pts := a.pts
  w := a.w
  M _ := ContinuousLinearMap.id ℝ F
  M' _ := ContinuousLinearMap.id ℝ F
  smooth_M _ _ _ := contMDiffAt_const
  smooth_M' _ _ _ := contMDiffAt_const
  near _ _ _ := Eventually.of_forall fun _ => ⟨rfl, rfl⟩
  proj y hy hW v hv := by rw [a.P y hy hW]; exact hv
  proj' y hy hW v hv := by rw [← a.P y hy hW]; exact hv
  inv _ _ _ _ _ := rfl
  inv' _ _ _ _ _ := rfl
  K y hy hW v _ := by rw [a.K y hy hW]; rfl

variable (c : BunLoc B B')

/-- **The inverse.** -/
def symm : BunLoc B' B where
  toDomLoc := c.toDomLoc.symm
  M z := c.M' (c.τ.symm z)
  M' z := c.M (c.τ.symm z)
  smooth_M z hz hW := by
    have hy := c.τ.map_target hz
    exact (c.smooth_M' _ hy ((c.toDomLoc.symm.pts z hz).not.1 hW)).comp z (c.toDomLoc.symm.smoothAt hz)
  smooth_M' z hz hW := by
    have hy := c.τ.map_target hz
    exact (c.smooth_M _ hy ((c.toDomLoc.symm.pts z hz).not.1 hW)).comp z (c.toDomLoc.symm.smoothAt hz)
  near z hz hW := by
    have h := c.near _ (c.τ.map_target hz) ((c.toDomLoc.symm.pts z hz).1 hW)
    filter_upwards [(c.τ.continuousAt_symm hz).eventually h] with q hq using ⟨hq.2, hq.1⟩
  proj z hz hW v hv := by
    have h := c.proj' _ (c.τ.map_target hz) ((c.toDomLoc.symm.pts z hz).not.1 hW) v hv
    rwa [c.τ.right_inv hz] at h
  proj' z hz hW v hv := c.proj _ (c.τ.map_target hz) ((c.toDomLoc.symm.pts z hz).not.1 hW) v (by rwa [c.τ.right_inv hz])
  inv z hz hW v hv := c.inv' _ (c.τ.map_target hz) ((c.toDomLoc.symm.pts z hz).not.1 hW) v hv
  inv' z hz hW v hv := c.inv _ (c.τ.map_target hz) ((c.toDomLoc.symm.pts z hz).not.1 hW) v (by rwa [c.τ.right_inv hz])
  K z hz hW v hv := by
    have hy := c.τ.map_target hz
    have hW' := (c.toDomLoc.symm.pts z hz).not.1 hW
    have h1 := c.proj' _ hy hW' v hv
    have h2 := c.K _ hy hW' _ h1
    have h3 : B.P (c.τ (c.τ.symm z)) (B.K (c.τ (c.τ.symm z)) (c.M' (c.τ.symm z) v)) = B.K (c.τ (c.τ.symm z)) (c.M' (c.τ.symm z) v) := B.P_K _ (by rwa [c.τ.right_inv hz]) _
    have h4 := c.inv _ hy hW' _ h3
    rw [← h2, c.inv' _ hy hW' v hv, c.τ.right_inv hz] at h4
    exact h4.symm

/-- `y ↦ M(y) h(τ(y))`. -/
def pull (h : X.S → F) (y : X'.S) : F := c.M y (h (c.τ y))

/-- `y ↦ M(y) ∘ ξ(τ(y)) ∘ T_y τ`. -/
def pullF (ξ : X.S → E2 →L[ℝ] F) (y : X'.S) : E2 →L[ℝ] F := c.M y ∘L ξ (c.τ y) ∘L c.D y

variable {c} {y : X'.S}

lemma pull_pt (hy : y ∈ c.τ.source) (hW : y ∈ W'.pts) (h : X.S → F) : ∀ᶠ z in 𝓝 y, c.pull h z = h (c.τ z) := by
  filter_upwards [c.near y hy hW] with z hz
  rw [pull, hz.1]; rfl

/-- **The section `M · (h ∘ τ)` satisfies the conditions at the points where `τ` is defined.** -/
theorem secAt_pull {h : X.S → F} (hy : y ∈ c.τ.source) (hh : SecAt B ℓ m h (c.τ y)) : SecAt B' ℓ m (c.pull h) y := by
  refine ⟨fun hW => ?_, fun hW => ?_⟩
  · have : Nonempty X'.S := ⟨y⟩
    obtain ⟨h1, h2⟩ := hh.1 (c.notMem hy hW)
    refine ⟨sobInvHloc_mul (X := X'.conn) (M := c.M) ?_ (c.hloc_comp hy h1), c.proj y hy hW _ h2⟩
    filter_upwards [c.τ.open_source.mem_nhds hy, EndSystem.eventually_notMem hW] with z h1 h2 using c.smooth_M z h1 h2
  · obtain ⟨φ, hφ, h1⟩ := hh.2 ((c.pts y hy).1 hW)
    have hφ' := c.isHolChart hy hφ
    obtain ⟨s, hs⟩ := hφ'.exists_polar_nhds (c.pull_pt hy hW h)
    obtain ⟨s', hs'⟩ := hφ.exists_polar_nhds (c.τ.open_target.mem_nhds (c.τ.map_source hy))
    refine ⟨_, hφ', ?_⟩
    rw [c.w m y hy hW, (c.pull_pt hy hW h).self_of_nhds]
    refine h1.congr (s₁ := max s s') fun p hp => ?_
    have h2 : c.pull h (X'.polar (c.τ.trans φ) p) = h (c.τ (X'.polar (c.τ.trans φ) p)) := (hs p ((le_max_left _ _).trans hp)).2
    rw [h2, c.polar_eq (hs' p ((le_max_right _ _).trans hp)).2]

/-- **The form `M · (ξ ∘ Tτ)` satisfies the conditions at the points where `τ` is defined.** -/
theorem formAt_pullF {ξ : X.S → E2 →L[ℝ] F} (hp : ∀ z ∉ W.pts, ∀ v, B.P z (ξ z v) = ξ z v) (hy : y ∈ c.τ.source) (hh : FormAt B ℓ m ξ (c.τ y)) : FormAt B' ℓ m (c.pullF ξ) y := by
  refine ⟨?_, fun hW => ?_, fun hW => ?_⟩
  · filter_upwards [c.τ.open_source.mem_nhds hy, (c.τ.continuousAt hy).eventually hh.1] with z hz h1
    refine ⟨fun hW v => ?_, fun hW => ?_⟩
    · have hW1 := c.notMem hz hW
      change c.M z (ξ (c.τ z) (c.D z (X'.j.J z v))) = -B'.K z (c.M z (ξ (c.τ z) (c.D z v)))
      rw [c.D_J hz, h1.1 hW1, map_neg, c.K z hz hW _ (hp _ hW1 _)]
    · rw [pullF, h1.2 ((c.pts z hz).1 hW)]; simp
  · have : Nonempty X'.S := ⟨y⟩
    obtain ⟨φ, hφ, h1⟩ := hh.2.1 (c.notMem hy hW)
    have hφ' := c.isHolChart hy hφ
    refine ⟨_, hφ', ?_⟩
    have h2 : SobInvHloc (ℓ + m) (fun z => c.M z (ξ (c.τ z) (X.vec φ (c.τ z) 1))) y := by
      refine sobInvHloc_mul (X := X'.conn) (M := c.M) ?_ (c.hloc_comp hy h1)
      filter_upwards [c.τ.open_source.mem_nhds hy, EndSystem.eventually_notMem hW] with z h1 h2 using c.smooth_M z h1 h2
    refine NodedSurface.hloc_congr h2 ?_
    filter_upwards [(c.τ.trans φ).open_source.mem_nhds hφ'.1] with z hz
    change _ = c.M z (ξ (c.τ z) (c.D z (X'.vec (c.τ.trans φ) z 1)))
    rw [c.D_vec hφ hφ' hz.1 hz.2]
  · obtain ⟨φ, hφ, h1⟩ := hh.2.2 ((c.pts y hy).1 hW)
    have hφ' := c.isHolChart hy hφ
    obtain ⟨s, hs⟩ := hφ'.exists_polar_nhds ((c.near y hy hW).and ((c.τ.trans φ).open_source.mem_nhds hφ'.1))
    obtain ⟨s', hs'⟩ := hφ.exists_polar_nhds (c.τ.open_target.mem_nhds (c.τ.map_source hy))
    refine ⟨_, hφ', ?_⟩
    rw [c.w m y hy hW]
    refine h1.congr (s₁ := max s s') fun p hp => ?_
    obtain ⟨-, h2, h3⟩ := hs p ((le_max_left _ _).trans hp)
    have h4 : c.τ (X'.polar (c.τ.trans φ) p) = X.polar φ p := c.polar_eq (hs' p ((le_max_right _ _).trans hp)).2
    have h5 : c.D (X'.polar (c.τ.trans φ) p) (X'.ds (c.τ.trans φ) (X'.polar (c.τ.trans φ) p)) = X.ds φ (c.τ (X'.polar (c.τ.trans φ) p)) := c.D_vec hφ hφ' h3.1 h3.2 _
    change _ = c.M _ (ξ (c.τ _) (c.D _ _))
    rw [h2.1, h5, h4]; rfl

/-- `M' M = 1` on sections. -/
lemma symm_pull {h : X.S → F} (hy : y ∈ c.τ.source) (hW : y ∉ W'.pts) (hp : B.P (c.τ y) (h (c.τ y)) = h (c.τ y)) : c.symm.pull (c.pull h) (c.τ y) = h (c.τ y) := by
  change c.M' (c.τ.symm (c.τ y)) (c.M (c.τ.symm (c.τ y)) (h (c.τ (c.τ.symm (c.τ y))))) = _
  rw [c.τ.left_inv hy]; exact c.inv y hy hW _ hp

lemma pull_symm {g : X'.S → F} (hy : y ∈ c.τ.source) (hW : y ∉ W'.pts) (hp : B'.P y (g y) = g y) : c.pull (c.symm.pull g) y = g y := by
  change c.M y (c.M' (c.τ.symm (c.τ y)) (g (c.τ.symm (c.τ y)))) = _
  rw [c.τ.left_inv hy]; exact c.inv' y hy hW _ hp

lemma pullF_symm {η : X'.S → E2 →L[ℝ] F} (hy : y ∈ c.τ.source) (hW : y ∉ W'.pts) (hp : ∀ v, B'.P y (η y v) = η y v) : c.pullF (c.symm.pullF η) y = η y := ContinuousLinearMap.ext fun v => by
  change c.M y (c.M' (c.τ.symm (c.τ y)) (η (c.τ.symm (c.τ y)) (c.symm.D (c.τ y) (c.D y v)))) = _
  rw [c.τ.left_inv hy, show c.symm.D (c.τ y) (c.D y v) = v from c.toDomLoc.symm_D hy v]; exact c.inv' y hy hW _ (hp v)

end BunLoc

/-! ## 4. Functions which are given on the sets of an open covering -/

section Patch

variable {κ : Type*} {O : κ → Set X.S}

/-- Functions which agree on the intersections of the sets of a covering give one function. -/
theorem exists_patch {V : Type*} (hO : ∀ y, ∃ k, y ∈ O k) {f : κ → X.S → V} (h : ∀ k l, ∀ y ∈ O k, y ∈ O l → f k y = f l y) : ∃ g : X.S → V, ∀ k, ∀ y ∈ O k, g y = f k y := by
  choose k hk using hO
  exact ⟨fun y => f (k y) y, fun l y hy => h _ _ y (hk y) hy⟩

variable (hB : B.IsMatched) (hℓ : 2 ≤ ℓ) (hO : ∀ y, ∃ k, y ∈ O k) (ho : ∀ k, IsOpen (O k))
include hO ho

include hB in
/-- **A section is given by sections on the sets of an open covering** which agree on the intersections. -/
theorem exists_sec_patch {f : κ → X.S → F} (h : ∀ k l, ∀ y ∈ O k, y ∈ O l → f k y = f l y) (h1 : ∀ k, ∀ y ∈ O k, SecAt B ℓ m (f k) y) (hΓ : ∀ k, ∀ y ∈ O k, y ∈ W.Γ → f k y = 0)
    (hD : ∀ x y, s(x, y) ∈ W.D → ∃ k l, x ∈ O k ∧ y ∈ O l ∧ f k x = f l y) : ∃ v : (sec hB ℓ hℓ) m, ∀ k, ∀ y ∈ O k, sev hB hℓ m y v = f k y := by
  obtain ⟨g, hg⟩ := exists_patch hO h
  suffices hm : g ∈ B.secs ℓ hℓ m by
    obtain ⟨v, hv⟩ := exists_sec hB hm
    exact ⟨v, fun k y hy => (hv y).trans (hg k y hy)⟩
  refine mem_secs_of_at (m := m) hℓ (h := g) (fun y => ?_) (fun x hx => ?_) fun x y hxy => ?_
  · obtain ⟨k, hk⟩ := hO y
    refine (h1 k y hk).congr ?_
    filter_upwards [(ho k).mem_nhds hk] with z hz using hg k z hz
  · obtain ⟨k, hk⟩ := hO x
    rw [hg k x hk, hΓ k x hk hx]
  · obtain ⟨k, l, hk, hl, e⟩ := hD x y hxy
    rw [hg k x hk, hg l y hl, e]

/-- **A form is given by forms on the sets of an open covering** which agree on the intersections. -/
theorem exists_form_patch {f : κ → X.S → E2 →L[ℝ] F} (h : ∀ k l, ∀ y ∈ O k, y ∈ O l → f k y = f l y) (h1 : ∀ k, ∀ y ∈ O k, FormAt B ℓ m (f k) y) : ∃ v : (B.sp ℓ hℓ) m, ∀ k, ∀ y ∈ O k, B.ev hℓ m y v = f k y := by
  obtain ⟨g, hg⟩ := exists_patch hO h
  obtain ⟨v, hv⟩ := B.exists_form (hℓ := hℓ) (mem_forms_of_at (m := m) (ξ := g) fun y => by
    obtain ⟨k, hk⟩ := hO y
    refine (h1 k y hk).congr ?_
    filter_upwards [(ho k).mem_nhds hk] with z hz using hg k z hz)
  exact ⟨v, fun k y hy => (hv y).trans (hg k y hy)⟩

end Patch

/-- **Operators whose values are given on the sets of a covering**, see `exists_clm`. -/
theorem exists_clm_patch {E E' V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup V] [NormedSpace ℝ V] {Y κ : Type*} {O : κ → Set Y} (hO : ∀ y, ∃ k, y ∈ O k)
    (f : κ → Y → E →L[ℝ] V) (g : Y → E' →L[ℝ] V) (hg : ∀ x x', (∀ y, g y x = g y x') → x = x') (h : ∀ x, ∃ x', ∀ k, ∀ y ∈ O k, g y x' = f k y x) : ∃ L : E →L[ℝ] E', ∀ x k, ∀ y ∈ O k, g y (L x) = f k y x := by
  choose k hk using hO
  obtain ⟨L, hL⟩ := exists_clm (fun y => f (k y) y) g hg fun x => let ⟨x', h'⟩ := h x; ⟨x', fun y => h' _ y (hk y)⟩
  refine ⟨L, fun x l y hy => ?_⟩
  obtain ⟨x', h'⟩ := h x
  exact (hL x y).trans ((h' _ y (hk y)).symm.trans (h' l y hy))

end SFT.Orientation
