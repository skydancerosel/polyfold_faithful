import SFT.Building.CanonicalIso
import SFT.Building.CRFibre

/-!
# The action of the automorphisms on the forms of the model bundle

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 11.2; blueprint for the stable buildings, 14.5 and 15.1.

Let `f` be an automorphism of the building `B` before gluing. It acts on the parameters `x = (r, a, ũ)` of the gluing and on the forms by `f_* ξ = ξ ∘ Tf⁻¹`.

* **`formAct f`**: `ξ ↦ ξ ∘ Tf⁻¹`, an sc-operator on the forms on the surface before gluing; `ev_formAct_φ`, `formAct_refl`, `formAct_trans`: the group law.
* `ds_rot`, `neckVal_formAct`: the values on the necks; `f` maps the discs at the nodal points to each other by rotations.
* **`hatRho_formAct`**: `ρ_{a(f ∗ x)} (f_* ξ) = f_* (ρ_{a(x)} ξ)` for the hat retractions of the two parameters.
* **`formAct_mem_gluedFib`**: `f_*` maps the fibre of the model bundle over `x` to the fibre over `f ∗ x`.
* **`fibreEquiv_formAct`**: `fibreEquiv` carries `f_*` to the action of the isomorphism `[y] ↦ [f(y)]` of the glued buildings on the forms along them.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

/-- **An isomorphism is a holomorphic local diffeomorphism.** -/
theorem isHolCover_iso {X Y : NodedSurface} (φ : X.Iso Y) : NodedSurface.IsHolCover (X := X) (X' := Y) φ.φ univ where
  isOpen := isOpen_univ
  loc _ _ := ⟨φ.φ.toHomeomorph.toOpenPartialHomeomorph, mem_univ _, rfl⟩
  diff y _ := φ.mdiff y
  holo y _ v := φ.D_J y v
  surj ζ := by obtain ⟨x, hx⟩ := φ.surjective ζ; exact ⟨x, mem_univ _, hx⟩

/-- Gluing parameters which differ by a rotation: the twist. -/
theorem glTwist_rot {a a' : ℂ} (ha : a ≠ 0) {τ : ℝ} (h : a' = Complex.exp (-2 * Real.pi * τ * Complex.I) * a) :
    glLength a' = glLength a ∧ ((glTwist a' : ℝ) : S¹) = ((glTwist a + τ : ℝ) : S¹) := by
  have h1 : ‖a'‖ = ‖a‖ := by
    rw [h, norm_mul, Complex.norm_exp]; simp
  refine ⟨by rw [glLength, glLength, h1], ?_⟩
  have h2 := glTwist_spec a'
  have h3 := glTwist_spec a
  have h4 : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha
  have h5 : Complex.exp (-2 * Real.pi * Complex.I * (glTwist a' : ℂ)) = Complex.exp (-2 * Real.pi * Complex.I * ((glTwist a + τ : ℝ) : ℂ)) := by
    refine mul_left_cancel₀ h4 ?_
    rw [← h1, ← h2]
    conv_rhs => rw [h1]
    rw [h]
    conv_lhs => rw [h3]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [Complex.exp_eq_exp_iff_exists_int] at h5
  obtain ⟨m, hm⟩ := h5
  refine circle_eq_iff.2 ⟨-m, ?_⟩
  have h6 : (-2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h7 : ((glTwist a' : ℝ) : ℂ) = ((glTwist a + τ + ((-m : ℤ) : ℝ) : ℝ) : ℂ) := by
    refine mul_left_cancel₀ h6 (hm.trans ?_)
    push_cast; ring
  exact_mod_cast h7

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ}

/-! ## 1. The operator -/

theorem exists_formAct (f : Building.Iso (bld hB) (bld hB)) :
    ∃ T : ScOperator (formSc N δ hB) (formSc N δ hB), ∀ m ξ y, evF m y (T m ξ) = pushForm (Cx (RN N)) f.φ (fun y => evF m y ξ) y := by
  have h1 := f.isoAlong (d := δ)
  obtain ⟨T, hT⟩ := ((endSystem δ hB).cxBundle (RN N)).exists_opForm (hℓ := le_rfl)
    (fun y => ((ContinuousLinearMap.compL ℝ E2 E2 (Cx (RN N))).flip (f.φ.symm.D y)).comp (evF 0 (f.φ.symm.φ y))) fun m (v : (formSc N δ hB) m) => by
      have h2 := (isHolCover_iso f.φ).push_forms (W := endSystem δ hB) (W' := endSystem δ hB) mulI_mulI (m := m) (fun y _ => h1.pts y) (fun y _ hy => h1.w m y hy)
        (EndBundle.ev_mem_forms ((endSystem δ hB).cxBundle (RN N)) v) (η := pushForm (Cx (RN N)) f.φ fun y => evF m y v) (fun y _ w => pushForm_φ f.φ _ y w) fun ζ hζ => by
          obtain ⟨x, rfl⟩ := f.φ.surjective ζ
          refine ContinuousLinearMap.ext fun w => ?_
          rw [← f.φ.D_apply_symm x w, pushForm_φ, (EndBundle.ev_mem_forms ((endSystem δ hB).cxBundle (RN N)) v).1.zero x ((h1.pts x).1 hζ)]; rfl
      have h3 : (fun y => ((ContinuousLinearMap.compL ℝ E2 E2 (Cx (RN N))).flip (f.φ.symm.D y)).comp (evF 0 (f.φ.symm.φ y)) ((formSc N δ hB).toBase m v)) =
          pushForm (Cx (RN N)) f.φ fun y => evF m y v := funext fun y =>
        congrArg (fun T : E2 →L[ℝ] Cx (RN N) => T.comp (f.φ.symm.D y)) (EndBundle.ev_base _ v _)
      rw [h3]; exact h2
  refine ⟨T, fun m ξ y => (hT m ξ y).trans ?_⟩
  exact congrArg (fun T : E2 →L[ℝ] Cx (RN N) => T.comp (f.φ.symm.D y)) (EndBundle.ev_base _ ξ _)

/-- **The action of an automorphism `f` on the forms**: `f_* ξ = ξ ∘ Tf⁻¹`. -/
def formAct (f : Building.Iso (bld hB) (bld hB)) : ScOperator (formSc N δ hB) (formSc N δ hB) := (exists_formAct f).choose

theorem ev_formAct (f : Building.Iso (bld hB) (bld hB)) (m : ℕ) (ξ : (formSc N δ hB) m) (y : (NodedSurface.sigma Y).S) :
    evF m y (formAct f m ξ) = pushForm (Cx (RN N)) f.φ (fun y => evF m y ξ) y := (exists_formAct f).choose_spec m ξ y

/-- `(f_* ξ)(f(y)) ∘ Tf(y) = ξ(y)`. -/
theorem ev_formAct_φ (f : Building.Iso (bld hB) (bld hB)) (m : ℕ) (ξ : (formSc N δ hB) m) (y : (NodedSurface.sigma Y).S) (v : E2) :
    evF m (f.φ.φ y) (formAct f m ξ) (f.φ.D y v) = evF m y ξ v := by rw [ev_formAct, pushForm_φ]

theorem formAct_refl (m : ℕ) (ξ : (formSc N δ hB) m) : formAct (Building.Iso.refl (bld hB)) m ξ = ξ :=
  EndBundle.ev_inj _ fun y => (ev_formAct _ m ξ y).trans (congrFun (pushForm_refl _) y)

/-- **The group law**: `(f' ∘ f)_* = f'_* ∘ f_*`. -/
theorem formAct_trans (f f' : Building.Iso (bld hB) (bld hB)) (m : ℕ) (ξ : (formSc N δ hB) m) : formAct (f.trans f') m ξ = formAct f' m (formAct f m ξ) :=
  EndBundle.ev_inj _ fun y => by
    refine (ev_formAct _ m ξ y).trans ((congrFun (pushForm_trans f.φ f'.φ _) y).trans ?_)
    refine Eq.trans ?_ (ev_formAct f' m _ y).symm
    exact congrArg (fun e => pushForm (Cx (RN N)) f'.φ e y) (funext fun z => (ev_formAct f m ξ z).symm)

/-! ## 2. The necks -/

section Necks

variable {𝔅 : BuildingDisks B} (f : Building.Iso (bld hB) (bld hB)) {θ : (NodedSurface.sigma Y).S → ℝ} (hθ : IsRot 𝔅 f.φ θ)

/-- The nodal pair `f(i)`. -/
def mapNode (i : (NodedSurface.sigma Y).nodes) : (NodedSurface.sigma Y).nodes := ⟨Sym2.map f.φ.φ i.1, by
  obtain ⟨⟨u, v⟩, h⟩ := i
  exact (f.φ.mem_nodes_iff u v).2 h⟩

theorem mapNode_surjective : Surjective (mapNode f) := fun i => by
  obtain ⟨⟨u, v⟩, h⟩ := i
  obtain ⟨u, rfl⟩ := f.φ.surjective u
  obtain ⟨v, rfl⟩ := f.φ.surjective v
  exact ⟨⟨s(u, v), (f.φ.mem_nodes_iff u v).1 h⟩, rfl⟩

/-- The two points of the pair `f(i)` are the images of the two points of `i`, in one of the two orders. -/
theorem pt_mapNode (i : (NodedSurface.sigma Y).nodes) : ∃ c : Bool, ∀ b, (𝔅.necks hB).pt (mapNode f i, xor c b) = f.φ.φ ((𝔅.necks hB).pt (i, b)) := by
  have h1 : (mapNode f i).1 = s(f.φ.φ ((𝔅.necks hB).pt (i, true)), f.φ.φ ((𝔅.necks hB).pt (i, false))) := by
    change Sym2.map f.φ.φ i.1 = _
    rw [necks_pair hB 𝔅 i, Sym2.map_mk]
  rcases Sym2.eq_iff.1 ((necks_pair hB 𝔅 (mapNode f i)).symm.trans h1) with h | h
  · exact ⟨false, fun b => by cases b; exacts [h.2, h.1]⟩
  · exact ⟨true, fun b => by cases b; exacts [h.1, h.2]⟩

include hθ

/-- `f` in polar coordinates on the necks. -/
theorem polar_rot {q q' : (NodedSurface.sigma Y).nodes × Bool} (hq : (𝔅.necks hB).pt q' = f.φ.φ ((𝔅.necks hB).pt q)) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    f.φ.φ ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ q) (s, t)) = (NodedSurface.sigma Y).polar ((𝔅.necks hB).φ q') (s, t + θ ((𝔅.necks hB).pt q)) := by
  rw [necks_φ, necks_φ, hq]
  exact hθ.polar _ (nodePt_nodal hB q) (s, t) hs

/-- **`f` preserves the vector fields `∂_s` on the necks.** -/
theorem ds_rot {q q' : (NodedSurface.sigma Y).nodes × Bool} (hq : (𝔅.necks hB).pt q' = f.φ.φ ((𝔅.necks hB).pt q)) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    f.φ.D ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ q) (s, t)) ((NodedSurface.sigma Y).ds ((𝔅.necks hB).φ q) ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ q) (s, t))) =
      (NodedSurface.sigma Y).ds ((𝔅.necks hB).φ q') ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ q') (s, t + θ ((𝔅.necks hB).pt q))) := by
  have h1 := Necks.hasMFDerivAt_polar (N := 𝔅.necks hB) (X' := NodedSurface.sigma Y) (π := f.φ.φ) q hs (t := t) (f.φ.mdiff _)
  have h2 := Necks.hasMFDerivAt_polar (N := 𝔅.necks hB) (X' := NodedSurface.sigma Y) (π := id) q' hs (t := t + θ ((𝔅.necks hB).pt q)) mdifferentiableAt_id
  have h3 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun u : ℝ => f.φ.φ ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ q) (u, t))) (Ici 0) s _ :=
    h2.hasMFDerivWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun u hu => polar_rot f hθ hq hu t) (polar_rot f hθ hq hs t)
  have h4 := (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Ici (0 : ℝ) s hs)).eq h1.hasMFDerivWithinAt h3
  have h5 := DFunLike.congr_fun h4 (1 : ℝ)
  have h6 : ∀ a b : E2, ContinuousLinearMap.toSpanSingleton ℝ a (1 : ℝ) = ContinuousLinearMap.toSpanSingleton ℝ b (1 : ℝ) → a = b := fun a b h => by simpa using h
  refine (h6 _ _ h5).trans ?_
  exact congrArg (fun T : E2 →L[ℝ] E2 => T _) (mfderiv_id (I := 𝓘(ℝ, E2)) (M := (NodedSurface.sigma Y).S))

/-- **The values of `f_* ξ` on the necks**: `(f_* ξ)(∂_s)(s, t + θ) = ξ(∂_s)(s, t)`. -/
theorem neckVal_formAct {q q' : (NodedSurface.sigma Y).nodes × Bool} (hq : (𝔅.necks hB).pt q' = f.φ.φ ((𝔅.necks hB).pt q)) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (m : ℕ) (ξ : (formSc N δ hB) m) :
    (𝔅.necks hB).neckVal q' (fun y => evF m y (formAct f m ξ)) (s, t + θ ((𝔅.necks hB).pt q)) = (𝔅.necks hB).neckVal q (fun y => evF m y ξ) (s, t) := by
  change evF m _ (formAct f m ξ) ((NodedSurface.sigma Y).ds _ _) = evF m _ ξ ((NodedSurface.sigma Y).ds _ _)
  rw [← ds_rot f hθ hq hs t, ← polar_rot f hθ hq hs t, ev_formAct_φ]

variable {L : BaseLoops B N} {x' x : (GSp δ hB N) 0} (hp : Pulled 𝔅 L hB f.φ θ x' x) (hγ : ∀ z : IfacePair B, L.γ (f.φ.φ z.1.1) = L.γ z.1.1)
include hp hγ

/-- The gluing parameters at the pair `f(i)`. -/
theorem hatPar_mapNode (i : (NodedSurface.sigma Y).nodes) (b : Bool) :
    hatPar x (mapNode f i) = Complex.exp (-2 * Real.pi * ((θ ((𝔅.necks hB).pt (i, b)) + θ ((𝔅.necks hB).pt (i, !b)) : ℝ) : ℂ) * Complex.I) * hatPar x' i := by
  have hc : CombIso f.φ B B := f.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have h1 : i.1 = s((𝔅.necks hB).pt (i, b), (𝔅.necks hB).pt (i, !b)) := by
    cases b
    · exact (necks_pair hB 𝔅 i).trans Sym2.eq_swap
    · exact necks_pair hB 𝔅 i
  have h2 := hp.glPar hc hθ hγ (h1 ▸ i.2)
  change glPar x (Sym2.map f.φ.φ i.1) = _ * glPar x' i.1
  rw [h1, Sym2.map_mk, h2]
  push_cast
  rfl

theorem hatPar_mapNode_ne (i : (NodedSurface.sigma Y).nodes) : hatPar x (mapNode f i) ≠ 0 ↔ hatPar x' i ≠ 0 := by
  rw [hatPar_mapNode f hθ hp hγ i true, mul_ne_zero_iff]
  exact and_iff_right (Complex.exp_ne_zero _)

/-- The length and the twist of the neck `f(i)`. -/
theorem glTwist_mapNode {i : (NodedSurface.sigma Y).nodes} (h0 : hatPar x' i ≠ 0) (b : Bool) : glLength (hatPar x (mapNode f i)) = glLength (hatPar x' i) ∧
    ((glTwist (hatPar x (mapNode f i)) : ℝ) : S¹) = ((glTwist (hatPar x' i) + (θ ((𝔅.necks hB).pt (i, b)) + θ ((𝔅.necks hB).pt (i, !b))) : ℝ) : S¹) :=
  glTwist_rot h0 (hatPar_mapNode f hθ hp hγ i b)

omit hθ hp hγ in
lemma neckVal_congr (q : (NodedSurface.sigma Y).nodes × Bool) (e : (NodedSurface.sigma Y).S → E2 →L[ℝ] Cx (RN N)) (s : ℝ) {t t' : ℝ} (h : ((t : ℝ) : S¹) = t') :
    (𝔅.necks hB).neckVal q e (s, t) = (𝔅.necks hB).neckVal q e (s, t') := by
  unfold EndSystem.Necks.neckVal
  rw [polar_congr _ s h]

/-- **The hat gluing `⊕̂` of `f_* ξ`** on the neck `f(i)`. -/
theorem hatPlus_formAct {β : ℝ → ℝ} {i : (NodedSurface.sigma Y).nodes} (h0 : hatPar x' i ≠ 0) {b b' : Bool} (hb : ((𝔅.necks hB).pt (mapNode f i, b') = f.φ.φ ((𝔅.necks hB).pt (i, b))) ∧
      (𝔅.necks hB).pt (mapNode f i, !b') = f.φ.φ ((𝔅.necks hB).pt (i, !b))) (m : ℕ) (ξ : (formSc N δ hB) m) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ glLength (hatPar x' i)) (t : ℝ) :
    (𝔅.necks hB).hatPlus β (hatPar x) (mapNode f i) b' (fun y => evF m y (formAct f m ξ)) s (t + θ ((𝔅.necks hB).pt (i, b))) =
      (𝔅.necks hB).hatPlus β (hatPar x') i b (fun y => evF m y ξ) s t := by
  obtain ⟨h1, h2⟩ := glTwist_mapNode f hθ hp hγ h0 b
  unfold EndSystem.Necks.hatPlus
  rw [h1, neckVal_formAct f hθ hb.1 hs t m ξ, ← neckVal_formAct f hθ hb.2 (sub_nonneg.2 hs') _ m ξ]
  refine congrArg (fun v : Cx (RN N) => _ - β (-(s - glLength (hatPar x' i) / 2)) • v) (neckVal_congr (𝔅 := 𝔅) (mapNode f i, !b') _ _ ?_)
  rw [AddCircle.coe_sub, h2, ← AddCircle.coe_sub]
  exact congrArg _ (by ring)

/-- **The hat retractions commute with the action**: `ρ_{a(x)} (f_* ξ) = f_* (ρ_{a(x')} ξ)`, if `x'` is obtained from `x` by `f`. -/
theorem hatRho_formAct {β : ℝ → ℝ} (hβ : IsCutoff β) (hx' : x' ∈ hatDom hB) (hx : x ∈ hatDom hB) (ξ : (formSc N δ hB) 0) :
    hatRho 𝔅 hB hβ (hatPar x) 0 (formAct f 0 ξ) = formAct f 0 (hatRho 𝔅 hB hβ (hatPar x') 0 ξ) := by
  have hside : ∀ i b, ∃ b', ((𝔅.necks hB).pt (mapNode f i, b') = f.φ.φ ((𝔅.necks hB).pt (i, b))) ∧ (𝔅.necks hB).pt (mapNode f i, !b') = f.φ.φ ((𝔅.necks hB).pt (i, !b)) := fun i b => by
    obtain ⟨c, hc⟩ := pt_mapNode (𝔅 := 𝔅) f i
    refine ⟨xor c b, hc b, ?_⟩
    rw [← hc (!b)]
    cases b <;> cases c <;> rfl
  refine evF_ext fun y hy => ?_
  obtain ⟨z, rfl⟩ := f.φ.surjective y
  by_cases hz : z ∈ (𝔅.necks hB).active (hatPar x')
  · obtain ⟨i, h0, h1⟩ := mem_iUnion₂.1 hz
    obtain ⟨b, hb⟩ : ∃ b, z ∈ (𝔅.necks hB).disc (i, b) := h1.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
    have hzp : z ∉ (endSystem δ hB).pts := fun h => hy (((f.isoAlong (d := δ)).pts z).2 h)
    obtain ⟨⟨s, t⟩, hs, rfl⟩ := (𝔅.necks hB).exists_polar hb (by
      rintro rfl
      exact hzp ((𝔅.necks hB).mem _))
    change 0 ≤ s at hs
    obtain ⟨b', hb'⟩ := hside i b
    have h0' := (hatPar_mapNode_ne f hθ hp hγ i).2 h0
    obtain ⟨hl, -⟩ := glTwist_mapNode f hθ hp hγ h0 b
    have k1 := (𝔅.necks hB).hat_neck mulI_mulI (crdCx N) hβ (hatPar_mem hx) h0' b' (formAct f 0 ξ) (t := t + θ ((𝔅.necks hB).pt (i, b))) hs
    have k2 := (𝔅.necks hB).hat_neck mulI_mulI (crdCx N) hβ (hatPar_mem hx') h0 b ξ (t := t) hs
    have key : (𝔅.necks hB).neckVal (mapNode f i, b') (fun y => evF 0 y (hatRho 𝔅 hB hβ (hatPar x) 0 (formAct f 0 ξ))) (s, t + θ ((𝔅.necks hB).pt (i, b))) =
        (𝔅.necks hB).neckVal (mapNode f i, b') (fun y => evF 0 y (formAct f 0 (hatRho 𝔅 hB hβ (hatPar x') 0 ξ))) (s, t + θ ((𝔅.necks hB).pt (i, b))) := by
      rw [neckVal_formAct f hθ hb'.1 hs t 0]
      rw [hl] at k1
      rcases le_total s (glLength (hatPar x' i)) with h | h
      · refine (k1.1 h).trans (Eq.trans ?_ (k2.1 h).symm)
        exact congrArg _ (hatPlus_formAct f hθ hp hγ h0 hb' 0 ξ hs h t)
      · have := ten_lt (hatPar_mem hx') h0
        exact (k1.2 (by linarith)).trans (k2.2 (by linarith)).symm
    have hd := (𝔅.necks hB).disk (mapNode f i, b')
    have hsrc : (NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (mapNode f i, b')) (s, t + θ ((𝔅.necks hB).pt (i, b))) ∈ ((𝔅.necks hB).φ (mapNode f i, b')).source :=
      ((𝔅.necks hB).φ _).map_target (hd.target (by rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_one_iff]; nlinarith [Real.pi_pos]))
    have hne : ((𝔅.necks hB).φ (mapNode f i, b')) ((NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (mapNode f i, b')) (s, t + θ ((𝔅.necks hB).pt (i, b)))) ≠ 0 := by
      rw [(𝔅.necks hB).chart_polar _ hs]; exact expPolar_ne_zero _
    rw [polar_rot f hθ hb'.1 hs t] at hy ⊢
    refine (EndBundle.antiForm_eq (EndBundle.ev_mem_forms _ _).1 hy hd.hol hsrc hne).symm.trans (Eq.trans ?_ (EndBundle.antiForm_eq (EndBundle.ev_mem_forms _ _).1 hy hd.hol hsrc hne))
    exact congrArg _ key
  · have hz' : f.φ.φ z ∉ (𝔅.necks hB).active (hatPar x) := fun h => by
      obtain ⟨i', h0', h1⟩ := mem_iUnion₂.1 h
      obtain ⟨i, rfl⟩ := mapNode_surjective f i'
      have h0 := (hatPar_mapNode_ne f hθ hp hγ i).1 h0'
      obtain ⟨b'', hb⟩ : ∃ b, f.φ.φ z ∈ (𝔅.necks hB).disc (mapNode f i, b) := h1.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
      obtain ⟨b, hb'⟩ : ∃ b, (𝔅.necks hB).pt (mapNode f i, b'') = f.φ.φ ((𝔅.necks hB).pt (i, b)) := by
        obtain ⟨c, hc⟩ := pt_mapNode (𝔅 := 𝔅) f i
        refine ⟨xor c b'', ?_⟩
        rw [← hc]
        cases c <;> cases b'' <;> rfl
      obtain ⟨⟨s, t⟩, hs, e⟩ := (𝔅.necks hB).exists_polar hb (by
        intro e
        exact hy (e ▸ (𝔅.necks hB).mem _))
      have h2 := polar_rot f hθ hb' hs (t - θ ((𝔅.necks hB).pt (i, b)))
      rw [sub_add_cancel, e] at h2
      refine hz (mem_iUnion₂.2 ⟨i, h0, ?_⟩)
      have h3 : z ∈ (𝔅.necks hB).disc (i, b) := by
        rw [← f.φ.injective h2]; exact polar_mem_disc _ hs
      cases b
      exacts [Or.inr h3, Or.inl h3]
    have e1 : evF 0 (f.φ.φ z) (hatRho 𝔅 hB hβ (hatPar x) 0 (formAct f 0 ξ)) = evF 0 (f.φ.φ z) (formAct f 0 ξ) := (𝔅.necks hB).hatOp_off _ le_rfl (crdCx N) hβ (hatPar x) 0 _ hz'
    have e2 : evF 0 z (hatRho 𝔅 hB hβ (hatPar x') 0 ξ) = evF 0 z ξ := (𝔅.necks hB).hatOp_off _ le_rfl (crdCx N) hβ (hatPar x') 0 _ hz
    refine e1.trans (ContinuousLinearMap.ext fun v => ?_)
    rw [← f.φ.D_apply_symm z v, ev_formAct_φ, ev_formAct_φ, e2]

/-- `f` maps the points with `s < R/2 + 1` for `x'` to those for `x`. -/
theorem mid_rot (hx' : x' ∈ hatDom hB) {y : (NodedSurface.sigma Y).S} (hy : y ∈ (𝔅.necks hB).mid (hatPar x')) : f.φ.φ y ∈ (𝔅.necks hB).mid (hatPar x) := by
  by_contra hcon
  obtain ⟨i', h0', b'', z, hz, e⟩ := Necks.of_notMem_below hcon
  obtain ⟨i, rfl⟩ := mapNode_surjective f i'
  have h0 := (hatPar_mapNode_ne f hθ hp hγ i).1 h0'
  obtain ⟨b, hb'⟩ : ∃ b, (𝔅.necks hB).pt (mapNode f i, b'') = f.φ.φ ((𝔅.necks hB).pt (i, b)) := by
    obtain ⟨c, hc⟩ := pt_mapNode (𝔅 := 𝔅) f i
    refine ⟨xor c b'', ?_⟩
    rw [← hc]
    cases c <;> cases b'' <;> rfl
  obtain ⟨hl, -⟩ := glTwist_mapNode (𝔅 := 𝔅) f hθ hp hγ h0 true
  have hm := Necks.NeckGluing.mid_pos (hatPar_mem hx')
  have hq := (𝔅.necks hB).disk (mapNode f i, b'')
  by_cases hz0 : z = 0
  · subst hz0
    have h1 : ((𝔅.necks hB).φ (mapNode f i, b'')).symm 0 = (𝔅.necks hB).pt (mapNode f i, b'') := by
      have h3 := ((𝔅.necks hB).φ (mapNode f i, b'')).left_inv hq.hol.1
      rwa [hq.hol.2.1] at h3
    have h2 : y = (𝔅.necks hB).pt (i, b) := f.φ.injective (e.symm.trans (h1.trans hb'))
    refine hy i h0 b ⟨0, mem_closedBall_self (Real.exp_pos _).le, ?_⟩
    have h3 := ((𝔅.necks hB).φ (i, b)).left_inv ((𝔅.necks hB).disk (i, b)).hol.1
    rw [((𝔅.necks hB).disk (i, b)).hol.2.1] at h3
    exact h3.trans h2.symm
  · obtain ⟨⟨s, t⟩, rfl, -⟩ := exists_expPolar_eq hz0
    rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar] at hz
    have h1 := Real.exp_le_exp.1 hz
    have h2 : glLength (hatPar x' i) / 2 + 1 ≤ s := by
      rw [hl] at h1
      dsimp only at h1
      nlinarith [Real.pi_pos]
    have hs : 0 ≤ s := by have := ten_lt (hatPar_mem hx') h0; linarith
    have h3 := polar_rot f hθ hb' hs (t - θ ((𝔅.necks hB).pt (i, b)))
    rw [sub_add_cancel] at h3
    have h4 : y = (NodedSurface.sigma Y).polar ((𝔅.necks hB).φ (i, b)) (s, t - θ ((𝔅.necks hB).pt (i, b))) := f.φ.injective (e.symm.trans h3.symm)
    rw [h4] at hy
    have h5 := (Necks.polar_mem_below h0 b hs hm).1 hy
    dsimp only at h5
    linarith

end Necks

/-! ## 3. The fibres -/

/-- The points used for the glued surface lie in the domain of the projection. -/
theorem mem_dom_of_kept {𝔅 : BuildingDisks B} {x : (GSp δ hB N) 0} (hx : x ∈ hatDom hB) {y : (NodedSurface.sigma Y).S} (hy : y ∉ (endSystem δ hB).pts)
    (hyk : y ∈ (𝔅.necks hB).kept (hatPar x)) : y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) := by
  rw [← below_eq_dom 𝔅 hB hx]
  by_contra hcon
  obtain ⟨i, h0, b, w, hw, hyw⟩ := Necks.of_notMem_below hcon
  have hlen := Necks.NeckGluing.len_pos (hatPar_mem hx)
  have hd : y ∈ (𝔅.necks hB).disc (i, b) := ⟨w, closedBall_subset_closedBall (Necks.exp_le_one (hlen i h0)) hw, hyw⟩
  obtain ⟨p, hp, rfl⟩ := (𝔅.necks hB).exists_polar hd (by
    rintro rfl
    exact hy ((𝔅.necks hB).mem _))
  have h2 := hyk i h0 b p hp rfl
  have h3 := ten_lt (hatPar_mem hx) h0
  exact hcon ((Necks.polar_mem_below h0 b hp hlen).2 (by linarith))

section Fibres

variable {𝔅 : BuildingDisks B} {L : BaseLoops B N} (f : Building.Iso (bld hB) (bld hB)) {θ : (NodedSurface.sigma Y).S → ℝ} (hθ : IsRot 𝔅 f.φ θ)
  {x' x : (GSp δ hB N) 0} (hp : Pulled 𝔅 L hB f.φ θ x' x) (hγ : ∀ z : IfacePair B, L.γ (f.φ.φ z.1.1) = L.γ z.1.1) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {k' k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk' : ∀ c, (𝔅.𝒟 c).AgreesOn (k' c)) (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))
  (hx' : x' ∈ hatDom hB) (hx : x ∈ hatDom hB) {Pr : RN N → Cx (RN N) →L[ℝ] Cx (RN N)}

/-- **The fibre does not depend on the structure `k` of the pieces.** -/
theorem gluedFib_congr (hx : x ∈ hatDom hB) : gluedFib hβ 𝔅 L hB hk' Pr x = gluedFib hβ 𝔅 L hB hk Pr x := by
  have h1 : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → wAt 𝔅 L hB hk' x β y = wAt 𝔅 L hB hk x β y := fun y hy hyk => by
    have h2 := mem_dom_of_kept hx hy hyk
    exact congrArg Prod.snd ((glueMap_proj 𝔅 L hk' hβ x h2).trans (glueMap_proj 𝔅 L hk hβ x h2).symm)
  ext ξ
  refine and_congr_right fun _ => forall_congr' fun y => forall_congr' fun hy => forall_congr' fun hyk => ?_
  rw [h1 y hy hyk]

variable (hw : ∀ y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x'), y ∉ B.punct →
  glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk (f.φ.φ y)) = glueMap β 𝔅 L hk' x' (MultiDisks.proj 𝔅.𝒟 (gluePar x') hk' y))
include hθ hp hγ hx' hx hw

/-- **`f_*` maps the fibre over `x'` to the fibre over `x`.** -/
theorem formAct_mem_gluedFib {ξ : (formSc N δ hB) 0} (hξ : ξ ∈ gluedFib hβ 𝔅 L hB hk' Pr x') : formAct f 0 ξ ∈ gluedFib hβ 𝔅 L hB hk Pr x := by
  refine ⟨by rw [hatRho_formAct f hθ hp hγ hβ hx' hx, hξ.1], fun y hy hyk v => ?_⟩
  obtain ⟨z, rfl⟩ := f.φ.surjective y
  have hz : z ∉ (endSystem δ hB).pts := fun h => hy (((f.isoAlong (d := δ)).pts z).2 h)
  obtain ⟨u, rfl⟩ : ∃ u, f.φ.D z u = v := ⟨_, f.φ.D_apply_symm z v⟩
  rw [ev_formAct_φ]
  by_cases hzk : z ∈ (𝔅.necks hB).kept (hatPar x')
  · have h1 := hw z (mem_dom_of_kept hx' hz hzk) fun h => hz ((mem_pts_iff hB).2 (Or.inl h))
    have h2 : wAt 𝔅 L hB hk x β (f.φ.φ z) = wAt 𝔅 L hB hk' x' β z := congrArg Prod.snd h1
    rw [h2]
    exact hξ.2 z hz hzk u
  · have h1 : evF 0 z ξ = 0 := (𝔅.necks hB).ev_eq_zero mulI_mulI (crdCx N) hβ (hatPar_mem hx') hξ.1 hzk
    rw [h1]; simp

/-- The same on every level. -/
theorem formAct_mem_level {m : ℕ} {ξ : (formSc N δ hB) m} (hξ : ξ ∈ (formSc N δ hB).levelSub (gluedFib hβ 𝔅 L hB hk' Pr x') m) :
    formAct f m ξ ∈ (formSc N δ hB).levelSub (gluedFib hβ 𝔅 L hB hk Pr x) m := by
  change (formSc N δ hB).toBase m _ ∈ gluedFib hβ 𝔅 L hB hk Pr x
  rw [(formAct f).toBase_comm]
  exact formAct_mem_gluedFib f hθ hp hγ hβ hk' hk hx' hx hw hξ

variable (hkg' : IsGoodStructure B k') (hkg : IsGoodStructure B k) (h' : (glueBuilding β 𝔅 L hk' x').IsBuilding 3 (δ.δ 0).δ) (h : (glueBuilding β 𝔅 L hk x).IsBuilding 3 (δ.δ 0).δ)
  (hΦ : IsProperEmbedding E L.emb) (hP : IsCxProj J.Jtilde L.emb Pr)
  (hA' : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x') → wAt 𝔅 L hB hk' x' β y ∈ range L.emb)
  (hA : ∀ y ∉ (endSystem δ hB).pts, y ∈ (𝔅.necks hB).kept (hatPar x) → wAt 𝔅 L hB hk x β y ∈ range L.emb)
  {m₀' m₀ m : ℕ} (hl' : (gluedB 𝔅 L hB hk' h').IsLevel δ m₀') (hl : (gluedB 𝔅 L hB hk h).IsLevel δ m₀) (hm' : m ≤ m₀' + 1) (hm : m ≤ m₀ + 1)
  (Φ : Building.Iso (gluedB 𝔅 L hB hk' h') (gluedB 𝔅 L hB hk h))
  (hdom : ∀ y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x'), f.φ.φ y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x))
  (hΦp : ∀ y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x'), Φ.φ.φ (MultiDisks.proj 𝔅.𝒟 (gluePar x') hk' y) = MultiDisks.proj 𝔅.𝒟 (gluePar x) hk (f.φ.φ y))
include hΦp hdom

omit hθ hp hγ hx' hx hw in
/-- `TΦ ∘ Tπ = Tπ ∘ Tf`. -/
theorem D_iso_proj {y : (NodedSurface.sigma Y).S} (hy : y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x')) (v : E2) :
    Φ.φ.D (MultiDisks.proj 𝔅.𝒟 (gluePar x') hk' y) (MultiDisks.D 𝔅.𝒟 (gluePar x') hk' y v) = MultiDisks.D 𝔅.𝒟 (gluePar x) hk (f.φ.φ y) (f.φ.D y v) := by
  have h1 := MultiDisks.mfderiv_comp_proj hk' (f := Φ.φ.φ) hy (Φ.φ.mdiff _) v
  refine h1.symm.trans ?_
  have h2 : (Φ.φ.φ ∘ MultiDisks.proj 𝔅.𝒟 (gluePar x') hk') =ᶠ[𝓝 y] MultiDisks.proj 𝔅.𝒟 (gluePar x) hk ∘ f.φ.φ :=
    Filter.mem_of_superset (MultiDisks.isOpen_dom.mem_nhds hy) fun q hq => hΦp q hq
  refine (congrArg (fun T : E2 →L[ℝ] E2 => T v) h2.mfderiv_eq).trans ?_
  exact congrArg (fun T : E2 →L[ℝ] E2 => T v) (mfderiv_comp y (MultiDisks.mdifferentiableAt_proj hk (hdom y hy)) (f.φ.mdiff y))

omit hθ hp hγ hx' hx hw in
/-- `Tf` intertwines the structures `k'` and `k` of the pieces. -/
theorem D_k_comm {y : (NodedSurface.sigma Y).S} (hy : y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x')) (v : E2) :
    f.φ.D y ((MultiDisks.withK k').j.J y v) = (MultiDisks.withK k).j.J (f.φ.φ y) (f.φ.D y v) := by
  refine (MultiDisks.D_bijective hk (hdom y hy)).1 ?_
  rw [← D_iso_proj f hk' hk h' h Φ hdom hΦp hy, MultiDisks.D_J hk' hy, MultiDisks.D_J hk (hdom y hy), ← D_iso_proj f hk' hk h' h Φ hdom hΦp hy, ← hΦp y hy]
  exact Φ.φ.D_J _ _

/-- **The fibrewise bijections `ξ ↦ ⊕̂(ξ) ∘ χ` carry `f_*` to the action of the isomorphism `Φ : [y] ↦ [f(y)]` of the glued buildings.** -/
theorem fibreEquiv_formAct (ξ : (formSc N δ hB).levelSub (gluedFib hβ 𝔅 L hB hk' Pr x') m) :
    fibreEquiv hβ 𝔅 L hB hk hx hkg h hΦ hP hA hl hm ⟨formAct f m ξ.1, formAct_mem_level f hθ hp hγ hβ hk' hk hx' hx hw ξ.2⟩ =
      Φ.act m (fibreEquiv hβ 𝔅 L hB hk' hx' hkg' h' hΦ hP hA' hl' hm' ξ) := by
  set e' := fibreEquiv hβ 𝔅 L hB hk' hx' hkg' h' hΦ hP hA' hl' hm' ξ with he'
  set e := fibreEquiv hβ 𝔅 L hB hk hx hkg h hΦ hP hA hl hm ⟨formAct f m ξ.1, formAct_mem_level f hθ hp hγ hβ hk' hk hx' hx hw ξ.2⟩ with he
  refine Subtype.ext (pushForm_unique Φ.φ fun ζ v => ?_)
  by_cases hζ : ζ ∈ ((gluedB 𝔅 L hB hk' h').ends δ).pts
  · have h1 : e.1 (Φ.φ.φ ζ) = 0 := e.2.1.zero _ (((Φ.isoAlong (d := δ)).pts ζ).2 hζ)
    have h2 : e'.1 ζ = 0 := e'.2.1.zero _ hζ
    change e.1 (Φ.φ.φ ζ) (Φ.φ.D ζ v) = e'.1 ζ v
    rw [h1, h2]; rfl
  obtain ⟨(y : (NodedSurface.sigma Y).S), hy, rfl⟩ := ((neckGluing_building 𝔅 L hB hk' hx' hkg'.free h').cover_mid (hatPar_mem hx')).surj ζ
  have hyd : y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x') := by
    rw [← below_eq_dom 𝔅 hB hx']; exact Necks.NeckGluing.mid_subset (hatPar_mem hx') hy
  obtain ⟨v, rfl⟩ := (MultiDisks.D_bijective hk' hyd).2 v
  have hyp : y ∉ B.punct := fun hyp => hζ (((neckGluing_building 𝔅 L hB hk' hx' hkg'.free h').pts y (Necks.NeckGluing.mid_subset (hatPar_mem hx') hy)).2 ((mem_pts_iff hB).2 (Or.inl hyp)))
  have h1 := fibreEquiv_apply hβ 𝔅 L hB hk' hx' hkg' h' hΦ hP hA' hl' hm' ξ hy v
  have h2 := fibreEquiv_apply hβ 𝔅 L hB hk hx hkg h hΦ hP hA hl hm ⟨formAct f m ξ.1, formAct_mem_level f hθ hp hγ hβ hk' hk hx' hx hw ξ.2⟩ (mid_rot f hθ hp hγ hx' hy) (f.φ.D y v)
  have h3 : shiftJ (NodedSurface.sigma Y).j (MultiDisks.withK k).j (f.φ.φ y) (f.φ.D y v) = f.φ.D y (shiftJ (NodedSurface.sigma Y).j (MultiDisks.withK k').j y v) := by
    change (1 / 2 : ℝ) • (f.φ.D y v - (NodedSurface.sigma Y).j.J (f.φ.φ y) ((MultiDisks.withK k).j.J (f.φ.φ y) (f.φ.D y v))) =
      f.φ.D y ((1 / 2 : ℝ) • (v - (NodedSurface.sigma Y).j.J y ((MultiDisks.withK k').j.J y v)))
    rw [map_smul, map_sub, ← D_k_comm f hk' hk h' h Φ hdom hΦp hyd v]
    exact congrArg (fun w => (1 / 2 : ℝ) • (f.φ.D y v - w)) (f.φ.D_J y _).symm
  replace h2 := h2.trans (((congrArg _ h3).trans (ev_formAct_φ f m ξ.1 y _)).trans h1.symm)
  have h4 : glueQ β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk (f.φ.φ y)) = glueQ β 𝔅 L hk' x' (MultiDisks.proj 𝔅.𝒟 (gluePar x') hk' y) := by
    have h5 : wAt 𝔅 L hB hk' x' β y ∈ range L.emb := hA' y (fun hp => hζ (((neckGluing_building 𝔅 L hB hk' hx' hkg'.free h').pts y (Necks.NeckGluing.mid_subset (hatPar_mem hx') hy)).2 hp)) (mid_subset_kept 𝔅 hB hx' hy)
    have h6 : (glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk (f.φ.φ y))).2 = wAt 𝔅 L hB hk' x' β y := congrArg Prod.snd (hw y hyd hyp)
    exact L.embedding.injective ((emb_glueQ hk (h6 ▸ h5)).trans (h6.trans (emb_glueQ hk' h5).symm))
  rw [h4] at h2
  rw [D_iso_proj f hk' hk h' h Φ hdom hΦp hyd, hΦp y hyd]
  exact embC_injective hΦ J.Jtilde _ h2

omit hθ hp hγ hx' hw hΦp hdom in
/-- **The bijections on the levels are compatible**: the form of `ξ` on level `m` is the form of `ξ` on level `m'`. -/
theorem fibreEquiv_val_eq {m' : ℕ} (hm₂ : m' ≤ m₀ + 1) (ξ : (formSc N δ hB).levelSub (gluedFib hβ 𝔅 L hB hk Pr x) m) (ξ' : (formSc N δ hB).levelSub (gluedFib hβ 𝔅 L hB hk Pr x) m')
    (e : (formSc N δ hB).toBase m ξ.1 = (formSc N δ hB).toBase m' ξ'.1) :
    (fibreEquiv hβ 𝔅 L hB hk hx hkg h hΦ hP hA hl hm ξ).1 = (fibreEquiv hβ 𝔅 L hB hk hx hkg h hΦ hP hA hl hm₂ ξ').1 := by
  set a := fibreEquiv hβ 𝔅 L hB hk hx hkg h hΦ hP hA hl hm ξ with ha
  set b := fibreEquiv hβ 𝔅 L hB hk hx hkg h hΦ hP hA hl hm₂ ξ' with hb
  funext ζ
  obtain ⟨(y : (NodedSurface.sigma Y).S), hy, rfl⟩ := ((neckGluing_building 𝔅 L hB hk hx hkg.free h).cover_mid (hatPar_mem hx)).surj ζ
  have hyd : y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) := by
    rw [← below_eq_dom 𝔅 hB hx]; exact Necks.NeckGluing.mid_subset (hatPar_mem hx) hy
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := (MultiDisks.D_bijective hk hyd).2 v
  have h1 := fibreEquiv_apply hβ 𝔅 L hB hk hx hkg h hΦ hP hA hl hm ξ hy v
  have h2 := fibreEquiv_apply hβ 𝔅 L hB hk hx hkg h hΦ hP hA hl hm₂ ξ' hy v
  have h3 : evF m y ξ.1 = evF m' y ξ'.1 := by
    have hb : ∀ (j : ℕ) (η : (formSc N δ hB) j), evF 0 y ((formSc N δ hB).toBase j η) = evF j y η := fun j η => EndBundle.ev_base _ _ _
    exact (hb m ξ.1).symm.trans ((congrArg (evF 0 y) e).trans (hb m' ξ'.1))
  exact embC_injective hΦ J.Jtilde _ (h1.trans ((DFunLike.congr_fun h3 _).trans h2.symm))

end Fibres

end SFT
