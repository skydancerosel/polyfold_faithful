import GWMemoir.General.HolomorphicPlanes
import GWMemoir.General.DiskStructure

/-!
# Isomorphisms of noded surfaces from holomorphic homeomorphisms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.1 and Appendix 5.2.

* `iso_holChart₂`, **`HolInto.comp_iso`**: isomorphisms carry holomorphic charts and holomorphic maps
  to holomorphic ones.
* `HolMapAt f x`: a map `f : S → S'` is holomorphic near `x`, read in a chart at `x`.
* **`isoOfHol`**: a homeomorphism which is holomorphic together with its inverse and preserves the
  marked points and the nodal pairs is an isomorphism.
* **`holMapAt_of_punctured`**: a continuous map which is holomorphic at all points near `x` other
  than `x` is holomorphic at `x`.
-/

set_option autoImplicit false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface

variable {m : ℕ} {X X' : NodalSurface m}

/-- **A holomorphic chart composed with an isomorphism is a holomorphic chart.** -/
theorem iso_holChart₂ (f : X.Iso X') {ψ : OpenPartialHomeomorph X'.S ℂ} (hψ : P1soHolChart X' ψ) :
    P1soHolChart X (f.φ.toHomeomorph.toOpenPartialHomeomorph.trans ψ) := by
  have hsrc : ∀ y, y ∈ (f.φ.toHomeomorph.toOpenPartialHomeomorph.trans ψ).source ↔
      f.φ y ∈ ψ.source := fun y => by
    rw [OpenPartialHomeomorph.trans_source]
    simp
  have htgt : ∀ z, z ∈ (f.φ.toHomeomorph.toOpenPartialHomeomorph.trans ψ).target ↔
      z ∈ ψ.target := fun z => by
    rw [OpenPartialHomeomorph.trans_target]
    simp
  refine ⟨fun y hy => ?_, fun z hz => ?_, fun y hy v => ?_⟩
  · exact (hψ.smooth _ ((hsrc y).1 hy)).comp y (f.φ.contMDiff y)
  · exact (f.φ.symm.contMDiff _).comp z (hψ.smooth_symm z ((htgt z).1 hz))
  · have hy' := (hsrc y).1 hy
    have hc : ∀ w : E2, X.areaMD (f.φ.toHomeomorph.toOpenPartialHomeomorph.trans ψ) y w =
        X'.areaMD ψ (f.φ y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ y : E2 →L[ℝ] E2) w) := fun w => by
      have h1 := mfderiv_comp y (hψ.mdiff hy') (f.φ.contMDiff.mdifferentiable (by simp) y)
      exact congrArg (fun T : E2 →L[ℝ] ℂ => T w) h1
    have hj : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ y : E2 →L[ℝ] E2) (X.j.J y v) =
        X'.j.J (f.φ y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ y : E2 →L[ℝ] E2) v) :=
      congrArg (fun T : E2 →L[ℝ] E2 => T v) (f.holo y)
    rw [hc, hc, hj]
    exact hψ.holo _ hy' _

/-- **Holomorphic maps composed with an isomorphism are holomorphic.** -/
theorem HolInto.comp_iso {h : ℂ → X.S} {z : ℂ} (hh : HolInto X h z) (f : X.Iso X') :
    HolInto X' (fun w => f.φ (h w)) z := by
  obtain ⟨hc, ψ, hψ, hz, ha⟩ := hh
  refine ⟨f.φ.continuous.continuousAt.comp hc, _, iso_holChart₂ f.symm hψ, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨trivial, ?_⟩
    change f.φ.symm (f.φ (h z)) ∈ ψ.source
    rwa [f.φ.symm_apply_apply]
  · refine ha.congr (Eventually.of_forall fun w => ?_)
    change ψ (h w) = ψ (f.φ.symm (f.φ (h w)))
    rw [f.φ.symm_apply_apply]

lemma mem_nodalPts_iso (f : X.Iso X') {x : X.S} : f.φ x ∈ nodalPts X' ↔ x ∈ nodalPts X := by
  constructor
  · rintro ⟨p, hp, hx⟩
    rw [← f.nodes] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨y, hy, hyx⟩ := Sym2.mem_map.1 hx
    exact ⟨q, hq, f.φ.injective hyx ▸ hy⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨_, f.nodes ▸ mem_image_of_mem _ hp, Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩

/-! ## 2. Holomorphic maps between surfaces -/

/-- **`f : S → S'` is holomorphic near `x`.** -/
def HolMapAt (X X' : NodalSurface m) (f : X.S → X'.S) (x : X.S) : Prop :=
  ∃ φ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X φ ∧ x ∈ φ.source ∧
    HolInto X' (fun z => f (φ.symm z)) (φ x)

namespace HolMapAt

variable {f : X.S → X'.S} {x : X.S}

lemma continuousAt (h : HolMapAt X X' f x) : ContinuousAt f x := by
  obtain ⟨φ, hφ, hx, hh⟩ := h
  have h1 : ContinuousAt (fun y => f (φ.symm (φ y))) x :=
    ContinuousAt.comp (g := fun z => f (φ.symm z)) hh.1 (φ.continuousAt hx)
  refine h1.congr ?_
  filter_upwards [φ.open_source.mem_nhds hx] with y hy
  rw [φ.left_inv hy]

/-- The reading of a holomorphic map in charts. -/
lemma exists_read (h : HolMapAt X X' f x) : ∃ (φ : OpenPartialHomeomorph X.S ℂ)
    (ψ : OpenPartialHomeomorph X'.S ℂ), P1soHolChart X φ ∧ P1soHolChart X' ψ ∧ x ∈ φ.source ∧
      f x ∈ ψ.source ∧ AnalyticAt ℂ (fun z => ψ (f (φ.symm z))) (φ x) := by
  obtain ⟨φ, hφ, hx, -, ψ, hψ, hs, ha⟩ := h
  simp only [φ.left_inv hx] at hs
  exact ⟨φ, ψ, hφ, hψ, hx, hs, ha⟩

theorem contMDiffAt (h : HolMapAt X X' f x) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f x := by
  obtain ⟨φ, ψ, hφ, hψ, hx, hs, ha⟩ := h.exists_read
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => ψ (f (φ.symm z))) (φ x) :=
    (ha.contDiffAt.restrict_scalars ℝ).contMDiffAt
  have h2 := h1.comp x (hφ.smooth x hx)
  have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
      (fun y => ψ.symm (ψ (f (φ.symm (φ y))))) x := by
    refine ContMDiffAt.comp (g := ψ.symm) x ?_ h2
    rw [φ.left_inv hx]
    exact hψ.smooth_symm _ (ψ.map_source hs)
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hx,
    h.continuousAt.eventually (ψ.open_source.mem_nhds hs)] with y hy hy'
  rw [φ.left_inv hy, ψ.left_inv hy']

theorem holo (h : HolMapAt X X' f x) : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f x).comp (X.j.J x) =
    (X'.j.J (f x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f x) := by
  have hf := h.contMDiffAt.mdifferentiableAt (by simp)
  have hcont := h.continuousAt
  obtain ⟨φ, ψ, hφ, hψ, hx, hs, ha⟩ := h.exists_read
  set D : ℂ →L[ℂ] ℂ := fderiv ℂ (fun z => ψ (f (φ.symm z))) (φ x)
  have key : ∀ v : E2, X'.areaMD ψ (f x) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f x : E2 →L[ℝ] E2) v) =
      D (X.areaMD φ x v) := fun v => by
    have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun y => ψ (f y)) x
        ((X'.areaMD ψ (f x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f x : E2 →L[ℝ] E2)) :=
      (hψ.mdiff hs).hasMFDerivAt.comp x hf.hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => ψ (f (φ.symm z))) (φ x)
        (D.restrictScalars ℝ) :=
      (ha.differentiableAt.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
    have h3 := h2.comp x (hφ.mdiff hx).hasMFDerivAt
    have h4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun y => ψ (f y)) x
        ((D.restrictScalars ℝ).comp (X.areaMD φ x)) := by
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [φ.open_source.mem_nhds hx] with y hy
      simp only [comp_apply, φ.left_inv hy]
    exact congrArg (fun T : E2 →L[ℝ] ℂ => T v) (hasMFDerivAt_unique h1 h4)
  ext1 v
  refine areaMD_injective hψ hs ?_
  change X'.areaMD ψ (f x) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f x : E2 →L[ℝ] E2) (X.j.J x v)) =
    X'.areaMD ψ (f x) (X'.j.J (f x) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f x : E2 →L[ℝ] E2) v))
  refine (key _).trans ?_
  refine Eq.trans ?_ (hψ.holo _ hs _).symm
  refine Eq.trans ?_ (congrArg (fun w => Complex.I * w) (key v)).symm
  refine (congrArg D (hφ.holo _ hx v)).trans ?_
  simpa only [smul_eq_mul] using D.map_smul Complex.I (X.areaMD φ x v)

end HolMapAt

/-- **An isomorphism from a holomorphic homeomorphism.** -/
def isoOfHol (F : X.S ≃ₜ X'.S) (h : ∀ x, HolMapAt X X' F x) (h' : ∀ x, HolMapAt X' X F.symm x)
    (hm : ∀ i, F (X.marked i) = X'.marked i) (hn : Sym2.map F '' X.nodes = X'.nodes) :
    X.Iso X' where
  φ := { toEquiv := F.toEquiv
         contMDiff_toFun := fun x => (h x).contMDiffAt
         contMDiff_invFun := fun x => (h' x).contMDiffAt }
  holo x := (h x).holo
  marked := hm
  nodes := hn

@[simp] lemma isoOfHol_apply (F : X.S ≃ₜ X'.S) (h : ∀ x, HolMapAt X X' F x)
    (h' : ∀ x, HolMapAt X' X F.symm x) (hm : ∀ i, F (X.marked i) = X'.marked i)
    (hn : Sym2.map F '' X.nodes = X'.nodes) (x : X.S) : (isoOfHol F h h' hm hn).φ x = F x := rfl

/-- **Removable singularities** of continuous maps between surfaces. -/
theorem holMapAt_of_punctured {f : X.S → X'.S} {x : X.S} (hc : ContinuousAt f x)
    (h : ∀ᶠ y in 𝓝[≠] x, HolMapAt X X' f y) : HolMapAt X X' f x := by
  obtain ⟨φ, hφ, hx, h0⟩ := p1so_exists_holChart X x
  obtain ⟨ψ, hψ, hs, -⟩ := p1so_exists_holChart X' (f x)
  have hsc : ContinuousAt φ.symm (φ x) := φ.continuousAt_symm (φ.map_source hx)
  have hs' : f (φ.symm (φ x)) ∈ ψ.source := by rwa [φ.left_inv hx]
  have hc' : ContinuousAt (fun z => f (φ.symm z)) (φ x) :=
    ContinuousAt.comp (g := f) (by rwa [φ.left_inv hx]) hsc
  refine ⟨φ, hφ, hx, hc', ψ, hψ, hs', ?_⟩
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    (ContinuousAt.comp (g := ψ) (ψ.continuousAt hs') hc')
  have h1 : Tendsto φ.symm (𝓝[≠] (φ x)) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hsc.tendsto
      rw [φ.left_inv hx] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (φ.open_target.mem_nhds (φ.map_source hx)),
        self_mem_nhdsWithin] with z hz hne h2
      exact hne (by rw [mem_singleton_iff, ← mem_singleton_iff.1 h2, φ.right_inv hz])
  have h2 : ∀ᶠ z in 𝓝 (φ x), f (φ.symm z) ∈ ψ.source :=
    hc'.eventually (ψ.open_source.mem_nhds hs')
  filter_upwards [h1.eventually h, mem_nhdsWithin_of_mem_nhds h2,
    mem_nhdsWithin_of_mem_nhds (φ.open_target.mem_nhds (φ.map_source hx))] with z ⟨φ', hφ', hy, hh⟩
      hz hzt
  -- change of the chart in the source
  have h3 : AnalyticAt ℂ (fun w => φ' (φ.symm w)) z := by
    have := (p1ua_hol_chart hφ' hy).read hφ (φ.map_target hzt)
    rwa [φ.right_inv hzt] at this
  have h4 : HolInto X' (fun w => f (φ'.symm (φ' (φ.symm w)))) z :=
    HolInto.comp_analytic (τ := fun w => φ' (φ.symm w)) hh h3
  have h5 : HolInto X' (fun w => f (φ.symm w)) z := h4.congr (by
    filter_upwards [(φ.continuousAt_symm hzt).eventually (φ'.open_source.mem_nhds hy)] with w hw
    rw [φ'.left_inv hw])
  exact (h5.read hψ hz).differentiableAt

end GWMemoir.General
