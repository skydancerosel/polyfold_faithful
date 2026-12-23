import GWMemoir.P1Jc4
import GWMemoir.P1UnA8

/-!
# Stable maps for an almost complex structure `J` on `S²` and for `jStd`

`ω = omS2` is the area form of the round sphere and `J` a smooth almost complex structure on `S²`
tamed by `ω`.

* `P1jcUnif J`: a biholomorphic map `ψ : (S², jStd) → (S², J)`; **`p1jc_exists_unif`**: it exists
  for every `J` (uniformization in genus zero).
* **`P1jcUnif.area`**, `P1jcUnif.area_symm`: `ψ ∘ u` and `u` have the same area on every component
  of the domain (`ψ*ω` and `ω` have the same integral over `S²`).
* **`P1jcUnif.dbar`**: `∂̄_J (ψ ∘ u) = dψ ∘ ∂̄_{jStd} u`.
* **`P1jcUnif.push`**, `P1jcUnif.pull`: the operations `α ↦ ψ ∘ α`, `α ↦ ψ⁻¹ ∘ α` on the stable
  maps to `(S², ω)` of class `(k, δ)`, `k ≥ 3`, `0 < δ ≤ 2π`; they are inverse to each other,
  `P1jcUnif.isoEquiv`: the isomorphisms correspond, `P1jcUnif.isHolomorphic_iff`,
  `P1jcUnif.class_iff`, **`P1jcUnif.sol_iff`**: `J`-holomorphic maps of genus zero and class `[ℙ¹]`
  correspond to `jStd`-holomorphic ones.
-/

set_option maxSynthPendingDepth 3

open Set Function MeasureTheory Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace GWMemoir

/-! ## 1. Uniformizing maps -/

/-- **A biholomorphic map `ψ : (S², jStd) → (S², J)`.** -/
structure P1jcUnif (J : AlmostComplexStructure E2 S2) where
  ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞
  holo : ∀ q v, p1jcD ψ q (jStdMap q v) = J.J (ψ q) (p1jcD ψ q v)

/-- **Uniformization**: for every smooth almost complex structure `J` on `S²` there is a
biholomorphic map `(S², jStd) → (S², J)`. -/
theorem p1jc_exists_unif (J : AlmostComplexStructure E2 S2) : Nonempty (P1jcUnif J) := by
  have hsc : SimplyConnectedSpace S2 := p1so_simplyConnected
  have hc : connectedComponent (pt 0 : S2) = univ :=
    PreconnectedSpace.connectedComponent_eq_univ (pt 0)
  have h1 : SimplyConnectedSpace (connectedComponent (pt 0 : S2)) := by
    rw [hc]
    exact (Homeomorph.Set.univ S2).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨g, hg⟩ := p1ua_unif 0 (p1jcSph J) (pt 0) (p1so_genus_sc _)
  have hb : Bijective g := ⟨hg.inj, fun q => by
    have : q ∈ range g := by rw [hg.range_eq]; exact hc ▸ mem_univ q
    exact this⟩
  obtain ⟨φ, hφ⟩ := p1so_diffeo hg.smooth hb hg.dinj
  have e : (φ.symm : S2 → S2) = g := funext fun q => by
    rw [← hφ q, φ.symm_apply_apply]; rw [hφ]
  refine ⟨⟨φ.symm, fun q v => ?_⟩⟩
  rw [e]; exact hg.holo q v

section Bih

variable {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J)

namespace P1jcUnif

lemma smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ U.ψ := U.ψ.contMDiff
lemma smooth_symm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ U.ψ.symm := U.ψ.symm.contMDiff

lemma D_symm (q : S2) (v : E2) : p1jcD U.ψ.symm (U.ψ q) (p1jcD U.ψ q v) = v := by
  have h1 := mfderiv_comp q ((U.smooth_symm (U.ψ q)).mdifferentiableAt (by simp))
    ((U.smooth q).mdifferentiableAt (by simp))
  have h2 : U.ψ.symm ∘ U.ψ = id := funext U.ψ.symm_apply_apply
  rw [h2, mfderiv_id] at h1
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T v) h1).symm

lemma D_symm' (q : S2) (v : E2) : p1jcD U.ψ (U.ψ.symm q) (p1jcD U.ψ.symm q v) = v := by
  have h1 := mfderiv_comp q ((U.smooth (U.ψ.symm q)).mdifferentiableAt (by simp))
    ((U.smooth_symm q).mdifferentiableAt (by simp))
  have h2 : U.ψ ∘ U.ψ.symm = id := funext U.ψ.apply_symm_apply
  rw [h2, mfderiv_id] at h1
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T v) h1).symm

lemma D_inj (q : S2) : Injective (p1jcD U.ψ q) := fun v w h => by
  rw [← U.D_symm q v, h, U.D_symm]

/-- `ψ⁻¹ : (S², J) → (S², jStd)` is holomorphic. -/
lemma hol_symm : P1soHol (p1jcSph J) U.ψ.symm := by
  refine ⟨fun q => U.smooth_symm q, fun q v => ?_⟩
  change p1jcD U.ψ.symm q (J.J q v) = jStdMap (U.ψ.symm q) (p1jcD U.ψ.symm q v)
  apply U.D_inj
  have h := U.holo (U.ψ.symm q) (p1jcD U.ψ.symm q v)
  rw [U.D_symm', U.ψ.apply_symm_apply] at h
  rw [h, U.D_symm']

end P1jcUnif

/-! ## 2. The area of `ψ ∘ u` -/

variable {m : ℕ} {X : NodalSurface m}

/-- `d(g ∘ u) = dg ∘ du` for a diffeomorphism `g`; both sides are `0` where `u` is not
differentiable. -/
lemma p1jc_mfderiv_comp (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (u : X.S → S2) (y : X.S) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => g (u y)) y : E2 →L[ℝ] E2) =
      (p1jcD g (u y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y) := by
  have hg : ∀ q, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g q := fun q =>
    (g.contMDiff q).mdifferentiableAt (by simp)
  by_cases hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y
  · exact mfderiv_comp (I' := 𝓘(ℝ, E2)) y (hg _) hd
  · have hd' : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => g (u y)) y := by
      intro h
      apply hd
      have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g.symm (g (u y)) :=
        (g.symm.contMDiff _).mdifferentiableAt (by simp)
      have h2 := h1.comp y h
      have e : g.symm ∘ (fun y => g (u y)) = u := funext fun y => g.symm_apply_apply (u y)
      rwa [e] at h2
    rw [mfderiv_zero_of_not_mdifferentiableAt hd, mfderiv_zero_of_not_mdifferentiableAt hd']
    exact ((p1jcD g (u y)).comp_zero).symm

/-- `(g ∘ u)*ω = h(u) u*ω`, `h` the density of `g*ω`. -/
lemma p1jc_pull_comp (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (u : X.S → S2) (y : X.S) :
    p1naPull X omS2 (fun y => g (u y)) y = p1jcH g (u y) • p1naPull X omS2 u y := by
  have e := p1jc_mfderiv_comp g u y
  ext a b
  have h := p1jc_H_eq g.contMDiff (u y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y a)
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y b)
  refine Eq.trans ?_ h
  change omS2.form (g (u y)) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => g (u y)) y : E2 →L[ℝ] E2) a)
    ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => g (u y)) y : E2 →L[ℝ] E2) b) = _
  rw [e]; rfl

lemma p1jc_area_eq_T (g : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (u : X.S → S2) (x : X.S) :
    X.area omS2 (fun y => g (u y)) x = p1jcT X (connectedComponent x) u (p1jcH g) := by
  rw [p1na_area_eq, p1jcT, p1jcFld]
  exact congrArg (fun F => X.surfaceIntegral ((connectedComponent x).indicator F))
    (funext (p1jc_pull_comp g u))

lemma p1jc_adm_id (J : AlmostComplexStructure E2 S2) : P1jcAdm (p1jcSph J) (id : S2 → S2) :=
  ⟨∅, continuous_subtype_val, fun q _ => (contMDiff_coe_sphere (n := 2) (m := 1)) q,
    fun _ h => absurd h (Finset.notMem_empty _)⟩

/-- **The area comparison**: `ψ⁻¹*ω` and `ω` have the same total integral, so `∫_C (ψ⁻¹ ∘ v)*ω`
and `∫_C v*ω` agree on every component `C`. -/
theorem P1jcUnif.area_symm (hJ : P1jcTame J) {v : X.S → S2} (hv : P1jcAdm X v) (x : X.S) :
    X.area omS2 (fun y => U.ψ.symm (v y)) x = X.area omS2 v x := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have : LocallyConnectedSpace S2 := ChartedSpace.locallyConnectedSpace E2 S2
  have hh := p1jc_H_smooth U.smooth_symm
  have key := p1jc_T_compare hh hv (p1jc_adm_id J)
    (C := connectedComponent x) isOpen_connectedComponent isClosed_connectedComponent
    (D := connectedComponent (pt 0 : S2)) isOpen_connectedComponent isClosed_connectedComponent
  have h1 : p1jcT (p1jcSph J) (connectedComponent (pt 0 : S2)) (id : S2 → S2) (fun _ => 1) = p1soA :=
    (p1jc_T_one (p1jcSph J) id (pt 0)).trans (p1jc_area_id hJ (pt 0))
  have h2 : p1jcT (p1jcSph J) (connectedComponent (pt 0 : S2)) (id : S2 → S2) (p1jcH U.ψ.symm) =
      p1soA :=
    (p1jc_area_eq_T (X := p1jcSph J) U.ψ.symm id (pt 0)).symm.trans
      (p1jc_area_inj U.hol_symm (pt 0) U.ψ.symm.injective.injOn)
  rw [h1, h2, p1jc_T_one, ← p1jc_area_eq_T, mul_comm] at key
  exact mul_left_cancel₀ p1soA_pos.ne' key

theorem P1jcUnif.area (hJ : P1jcTame J) {u : X.S → S2} (hu : P1jcAdm X fun y => U.ψ (u y))
    (x : X.S) : X.area omS2 (fun y => U.ψ (u y)) x = X.area omS2 u x := by
  rw [← U.area_symm hJ hu x]
  simp only [Diffeomorph.symm_apply_apply]

/-- **`∂̄_J (ψ ∘ u) = dψ ∘ ∂̄_{jStd} u`.** -/
theorem P1jcUnif.dbar (u : X.S → S2) (x : X.S) :
    X.dbar J (fun y => U.ψ (u y)) x = (p1jcD U.ψ (u x)).comp (X.dbar jStd u x) := by
  have e : X.Tu (fun y => U.ψ (u y)) x = (p1jcD U.ψ (u x)).comp (X.Tu u x) :=
    p1jc_mfderiv_comp U.ψ u x
  ext1 v
  simp only [NodalSurface.dbar, e, smul_apply, add_apply, ContinuousLinearMap.comp_apply, map_smul,
    map_add]
  rw [← U.holo]; rfl

lemma P1jcUnif.dbar_eq_zero_iff (u : X.S → S2) (x : X.S) :
    X.dbar J (fun y => U.ψ (u y)) x = 0 ↔ X.dbar jStd u x = 0 := by
  rw [U.dbar]
  constructor
  · intro h
    ext1 v
    apply U.D_inj (u x)
    exact (congrArg (fun T : E2 →L[ℝ] E2 => T v) h).trans (map_zero _).symm
  · intro h; rw [h, ContinuousLinearMap.comp_zero]

end Bih

/-! ## 3. Stable maps -/

section Maps

variable {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J) {m k : ℕ} {δ : ℝ}

lemma p1jc_reg (α : StableMap omS2 m k δ) : P1jcReg α.dom k δ α.u :=
  ⟨α.continuous, α.nodal, α.regular⟩

/-- **`ψ ∘ α`**: the stable map with the same domain and the map `ψ ∘ u`. -/
def P1jcUnif.push (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) (α : StableMap omS2 m k δ) :
    StableMap omS2 m k δ where
  dom := α.dom
  u y := U.ψ (α.u y)
  continuous := U.smooth.continuous.comp α.continuous
  nodal := ((p1jc_reg α).comp hk hδ.le U.smooth).nodal
  regular := ((p1jc_reg α).comp hk hδ.le U.smooth).regular
  matching x y h := congrArg U.ψ (α.matching x y h)
  area_nonneg x := by
    rw [U.area hJ (((p1jc_reg α).comp hk hδ.le U.smooth).adm hk hδ hδ')]; exact α.area_nonneg x
  stable x hx := by
    rw [U.area hJ (((p1jc_reg α).comp hk hδ.le U.smooth).adm hk hδ hδ')]; exact α.stable x hx

/-- **`ψ⁻¹ ∘ α`**. -/
def P1jcUnif.pull (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) (α : StableMap omS2 m k δ) :
    StableMap omS2 m k δ where
  dom := α.dom
  u y := U.ψ.symm (α.u y)
  continuous := U.smooth_symm.continuous.comp α.continuous
  nodal := ((p1jc_reg α).comp hk hδ.le U.smooth_symm).nodal
  regular := ((p1jc_reg α).comp hk hδ.le U.smooth_symm).regular
  matching x y h := congrArg U.ψ.symm (α.matching x y h)
  area_nonneg x := by
    rw [U.area_symm hJ ((p1jc_reg α).adm hk hδ hδ')]; exact α.area_nonneg x
  stable x hx := by
    rw [U.area_symm hJ ((p1jc_reg α).adm hk hδ hδ')]; exact α.stable x hx

variable (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi)

@[simp] lemma P1jcUnif.push_u (α : StableMap omS2 m k δ) (y : α.dom.S) :
    (U.push hJ hk hδ hδ' α).u y = U.ψ (α.u y) := rfl

@[simp] lemma P1jcUnif.pull_u (α : StableMap omS2 m k δ) (y : α.dom.S) :
    (U.pull hJ hk hδ hδ' α).u y = U.ψ.symm (α.u y) := rfl

/-- **The two operations are inverse to each other.** -/
theorem P1jcUnif.push_pull (α : StableMap omS2 m k δ) :
    U.push hJ hk hδ hδ' (U.pull hJ hk hδ hδ' α) = α := by
  have h : (fun y => U.ψ (U.ψ.symm (α.u y))) = α.u := funext fun y => U.ψ.apply_symm_apply _
  obtain ⟨X, u, h1, h2, h3, h4, h5, h6⟩ := α
  unfold P1jcUnif.push P1jcUnif.pull
  simp only [StableMap.mk.injEq, heq_eq_eq, true_and]
  exact h

theorem P1jcUnif.pull_push (α : StableMap omS2 m k δ) :
    U.pull hJ hk hδ hδ' (U.push hJ hk hδ hδ' α) = α := by
  have h : (fun y => U.ψ.symm (U.ψ (α.u y))) = α.u := funext fun y => U.ψ.symm_apply_apply _
  obtain ⟨X, u, h1, h2, h3, h4, h5, h6⟩ := α
  unfold P1jcUnif.push P1jcUnif.pull
  simp only [StableMap.mk.injEq, heq_eq_eq, true_and]
  exact h

/-- **The isomorphisms correspond**: the isomorphisms `ψ ∘ α → ψ ∘ β` are the isomorphisms
`α → β`. -/
def P1jcUnif.isoEquiv (α β : StableMap omS2 m k δ) :
    α.Iso β ≃ (U.push hJ hk hδ hδ' α).Iso (U.push hJ hk hδ hδ' β) where
  toFun f := ⟨f.φ, fun x => congrArg U.ψ (f.comm x)⟩
  invFun f := ⟨f.φ, fun x => U.ψ.injective (f.comm x)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **`ψ ∘ α` is `J`-holomorphic iff `α` is `jStd`-holomorphic.** -/
theorem P1jcUnif.isHolomorphic_iff (α : StableMap omS2 m k δ) :
    (U.push hJ hk hδ hδ' α).IsHolomorphic J ↔ α.IsHolomorphic jStd :=
  forall_congr' fun x => U.dbar_eq_zero_iff α.u x

/-- **The class `[ℙ¹]`** is preserved. -/
theorem P1jcUnif.class_iff (α : StableMap omS2 m k δ) :
    P1soClass (U.push hJ hk hδ hδ' α).dom (U.push hJ hk hδ hδ' α).u ↔ P1soClass α.dom α.u := by
  unfold P1soClass
  have e : ∀ x, α.dom.area omS2 (fun y => U.ψ (α.u y)) x = α.dom.area omS2 α.u x :=
    U.area hJ (((p1jc_reg α).comp hk hδ.le U.smooth).adm hk hδ hδ')
  exact Eq.congr (finsum_congr fun C => e _) rfl

variable (J) in
/-- **The `J`-holomorphic stable maps of arithmetic genus zero and of the class `[ℙ¹]`.** -/
structure P1jcSol (α : StableMap omS2 3 k δ) : Prop where
  holo : α.IsHolomorphic J
  genus : α.dom.arithGenus = 0
  cls : P1soClass α.dom α.u

theorem P1jcUnif.sol_iff (α : StableMap omS2 3 k δ) :
    P1jcSol J (U.push hJ hk hδ hδ' α) ↔ P1soSol α :=
  ⟨fun h => ⟨(U.isHolomorphic_iff hJ hk hδ hδ' α).1 h.holo, h.genus,
      (U.class_iff hJ hk hδ hδ' α).1 h.cls⟩,
    fun h => ⟨(U.isHolomorphic_iff hJ hk hδ hδ' α).2 h.holo, h.genus,
      (U.class_iff hJ hk hδ hδ' α).2 h.cls⟩⟩

lemma p1jc_sol_jStd (α : StableMap omS2 3 k δ) : P1jcSol jStd α ↔ P1soSol α :=
  ⟨fun h => ⟨h.holo, h.genus, h.cls⟩, fun h => ⟨h.holo, h.genus, h.cls⟩⟩

end Maps

end GWMemoir
