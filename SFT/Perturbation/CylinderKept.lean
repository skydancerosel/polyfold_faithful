import SFT.Perturbation.CylinderGermFamily
import SFT.Perturbation.DecompositionSurface
import SFT.Perturbation.InductionCollar
import SFT.Building.StraightenSplitParts
import SFT.Building.StraightenSplitKept
import SFT.Perturbation.DecompositionRadii
import GWMemoir.AreaQInj

/-!
# The coordinate of a cylinder which is glued from trivial cylinders

Sources: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3, 8 and 13; Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7.

* **`exists_holChart_of_curve`**: an injective holomorphic map `γ : ℂ → X` is the inverse of a holomorphic coordinate with the image `ℂ`.
* **`exists_keptChart`**: a component of a glued surface which is glued from cylinders only, with a free end `a`. The coordinate `h_a` of the disc at `a` extends to a holomorphic coordinate of the component without one other point, with the image `ℂ`; this point is a puncture.
* **`eventually_isCylDisc`**: for the members of a chart near the centre, and all discs with the germs of `IsCylGerm` at the punctures of the trivial cylinders: if the free puncture `[y₀]` lies on a trivial cylinder of the member, then the coordinate of the disc at `y₀` gives there the coordinate `w` of this cylinder. **`exists_cylDiscRead`**: the disc of this coordinate, read in the disc of the chart, is `ζ exp E` with `E` smooth in the parameters.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface

/-! ## 1. Injective holomorphic curves -/

/-- A holomorphic curve read in a holomorphic coordinate. -/
theorem HolCurve.differentiableAt {X : NodedSurface} {γ : ℂ → X.S} {t : ℂ} (h : HolCurve X.j γ t) {ψ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hψ : X.IsHolChart ψ x) (hs : γ t ∈ ψ.source) : DifferentiableAt ℂ (fun t => ψ (γ t)) t := by
  obtain ⟨T, h1, h2⟩ := h
  let A : E2 →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ (γ t)
  have h3 : HasFDerivAt (𝕜 := ℝ) (fun t => ψ (γ t)) (A.comp T) t := ((hψ.2.2 _ hs).1.hasMFDerivAt.comp t h1).hasFDerivAt
  have h4 : ∀ v : ℂ, A.comp T (Complex.I * v) = Complex.I * A.comp T v := fun v => by
    change A (T (Complex.I * v)) = Complex.I * A (T v)
    rw [h2]; exact (hψ.2.2 _ hs).2 _
  refine (hasFDerivAt_of_restrictScalars ℝ (f' := ContinuousLinearMap.toSpanSingleton ℂ (A.comp T 1)) h3 ?_).differentiableAt
  ext v
  have h5 : A.comp T ((v.re : ℂ) + Complex.I * v.im) = v * A.comp T 1 := by
    rw [map_add, h4]
    have e : ∀ r : ℝ, A.comp T (r : ℂ) = r * A.comp T 1 := fun r => by
      have := (A.comp T).map_smul r (1 : ℂ)
      rwa [Complex.real_smul, mul_one, Complex.real_smul] at this
    rw [e, e, ← mul_assoc, ← add_mul, mul_comm Complex.I, Complex.re_add_im]
  rw [mul_comm Complex.I, Complex.re_add_im] at h5
  change v • A.comp T 1 = A.comp T v
  rw [h5, smul_eq_mul]

/-- **An injective holomorphic map `γ : ℂ → X`** is the inverse of a holomorphic coordinate with the image `ℂ`. -/
theorem exists_holChart_of_curve {X : NodedSurface} {γ : ℂ → X.S} (h : ∀ t, HolCurve X.j γ t) (hi : Injective γ) :
    ∃ φ : OpenPartialHomeomorph X.S ℂ, X.IsHolChart φ (γ 0) ∧ φ.target = univ ∧ φ.source = range γ ∧ ∀ t, φ (γ t) = t := by
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun t => (h t).continuousAt
  -- the local inverse
  have key : ∀ t₀, map γ (𝓝 t₀) = 𝓝 (γ t₀) ∧ ∃ (ψ : OpenPartialHomeomorph X.S ℂ) (G : ℂ → ℂ), X.IsHolChart ψ (γ t₀) ∧ DifferentiableAt ℂ G (ψ (γ t₀)) ∧ ∀ᶠ t in 𝓝 t₀, G (ψ (γ t)) = t := fun t₀ => by
    obtain ⟨ψ, hψ⟩ := exists_isHolChart X (γ t₀)
    have hs : ∀ᶠ t in 𝓝 t₀, γ t ∈ ψ.source := hcont.continuousAt.eventually (ψ.open_source.mem_nhds hψ.1)
    have hF : AnalyticAt ℂ (fun t => ψ (γ t)) t₀ := Complex.analyticAt_iff_eventually_differentiableAt.2 (hs.mono fun t ht => (h t).differentiableAt hψ ht)
    have hd : deriv (fun t => ψ (γ t)) t₀ ≠ 0 := areaQ_deriv_ne_zero hF hs fun t ht u hu e => hi (ψ.injOn ht hu e)
    have hst : HasStrictDerivAt (fun t => ψ (γ t)) (deriv (fun t => ψ (γ t)) t₀) t₀ := hF.hasStrictDerivAt
    refine ⟨?_, ψ, hst.localInverse _ _ _ hd, hψ, (hst.to_localInverse hd).hasDerivAt.differentiableAt, hst.hasStrictFDerivAt_equiv hd |>.eventually_left_inverse⟩
    have h1 : γ =ᶠ[𝓝 t₀] fun t => ψ.symm (ψ (γ t)) := hs.mono fun t ht => (ψ.left_inv ht).symm
    rw [map_congr h1, show (fun t => ψ.symm (ψ (γ t))) = ψ.symm ∘ fun t => ψ (γ t) from rfl, ← Filter.map_map, hst.map_nhds_eq hd]
    rw [ψ.symm.map_nhds_eq (ψ.map_source hψ.1), ψ.left_inv hψ.1]
  have hoe : IsOpenEmbedding γ := .of_continuous_injective_isOpenMap hcont hi (IsOpenMap.of_nhds_le fun t => (key t).1.ge)
  have : Nonempty ℂ := ⟨0⟩
  let φ := (hoe.toOpenPartialHomeomorph γ).symm
  have hφ : ∀ t, φ (γ t) = t := fun t => (hoe.toOpenPartialHomeomorph γ).left_inv (mem_univ t)
  have hsrc : φ.source = range γ := by
    change (hoe.toOpenPartialHomeomorph γ).target = _
    exact hoe.toOpenPartialHomeomorph_target γ
  refine ⟨φ, ⟨hsrc ▸ mem_range_self 0, hφ 0, ?_⟩, rfl, hsrc, hφ⟩
  rw [hsrc]
  rintro _ ⟨t, rfl⟩
  obtain ⟨h1, ψ, G, hψ, hG, h2⟩ := key t
  have h3 : HolFun X.j (fun y => G (ψ y)) (γ t) := (holFun_chart hψ hψ.1).comp hG
  have h4 : HolFun X.j φ (γ t) := h3.congr (by
    change ∀ᶠ y in 𝓝 (γ t), φ y = G (ψ y)
    rw [← h1, eventually_map]
    exact h2.mono fun t ht => (hφ t).trans ht.symm)
  obtain ⟨T, h5, h6⟩ := h4
  refine ⟨h5.mdifferentiableAt, fun v => ?_⟩
  rw [h5.mfderiv]; exact h6 v

/-! ## 2. A component which is glued from cylinders -/

/-- **The coordinate of a component which is glued from cylinders only**, with the free end `a` on the cylinder `C_{i₀}`: `Θ` is the gluing of `S`, the points of the discs at the other components, as far as `|h_e| > m`, are not mapped to the component of `Θ(pt a)`.
There is a holomorphic coordinate `φ` of this component without one point `x'`, with the image `ℂ`, and `φ ∘ Θ = s⁻¹ h_a` near `pt a`; the point `x'` lies in the set `Pu` of the images of the ends which are not glued. -/
theorem exists_keptChart {M E ι : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] [CompactSpace M] [T2Space M] [Finite E] {k : AlmostComplexStructure E2 M} {X₁ : NodedSurface} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {𝔇 : EndDiscs M E} {𝔓 : EndPairs E} {F : Set E} {Θ : M → X₁.S} (H : IsEndGluing r univ 𝔇 𝔓 Θ univ) (hF : Disjoint 𝔓.A F) (hD : 𝔇.IsDiscs univ (𝔓.A ∪ F)) (ht : 𝔇.IsTop (𝔓.A ∪ F)) {pt : E → M} (hc : 𝔇.IsCentre (𝔓.A ∪ F) pt)
    {𝒵 : CylFamily M E ι} {up : E → Prop} {ℓ : E → ℤ} {K : List ι} (hK : CylHypFree univ 𝔇 𝔓 F 𝒵 up ℓ K) (hC : ∀ i ∈ K, IsClopen (𝒵.C i)) (hCc : ∀ i ∈ K, IsPreconnected (𝒵.C i))
    (hg₁ : ∀ i ∈ K, ∀ t, HolCurve k (𝒵.g₁ i) t) (hg₂ : ∀ i ∈ K, ∀ t, HolCurve k (𝒵.g₂ i) t) (hhol : ∀ e ∈ 𝔓.A ∪ F, ∀ p ∈ 𝔇.D e, ‖𝔇.h e p‖ < r → HolFun k (𝔇.h e) p) (hP : ∀ p ∈ 𝔓.dom 𝔇 r univ, Intertwines k X₁.j Θ p)
    {Pu : Set X₁.S} (hPu : ∀ e ∈ 𝔓.A, 𝔓.c e = 0 → Θ (pt e) ∈ Pu) (hPuF : ∀ f ∈ F, Θ (pt f) ∈ Pu)
    {i₀ : ι} (hi₀ : i₀ ∈ K) {a b : E} {ga gb : ℂ → M} {s : ℂ} (hcyl : 𝔇.IsCyl (𝒵.C i₀) a b ga gb s) (hab : (a = 𝒵.e₁ i₀ ∧ b = 𝒵.e₂ i₀) ∨ (a = 𝒵.e₂ i₀ ∧ b = 𝒵.e₁ i₀)) (hga : ∀ t, HolCurve k ga t) (hgb : ∀ t, HolCurve k gb t) (ha : a ∈ F) {m : ℝ} (hm : m < r)
    (hsep : ∀ e ∈ 𝔓.A ∪ F, (∀ i ∈ K, e ≠ 𝒵.e₁ i ∧ e ≠ 𝒵.e₂ i) → ∀ q ∈ 𝔇.D e, m < ‖𝔇.h e q‖ → q ∈ 𝔓.dom 𝔇 r univ ∧ Θ q ∉ connectedComponent (Θ (pt a))) :
    ∃ φ : OpenPartialHomeomorph X₁.S ℂ, X₁.IsHolChart φ (Θ (pt a)) ∧ φ.target = univ ∧ (∃ x' ∈ Pu, x' ∈ connectedComponent (Θ (pt a)) ∧ x' ≠ Θ (pt a) ∧ φ.source = connectedComponent (Θ (pt a)) \ {x'}) ∧
      (∀ᶠ p in 𝓝 (pt a), φ (Θ p) = s⁻¹ * 𝔇.h a p) ∧ 𝓝 (Θ (pt a)) ≤ map Θ (𝓝 (pt a)) := by
  classical
  have haA : a ∈ 𝔓.A ∪ F := Or.inr ha
  have hbA : b ∈ 𝔓.A ∪ F := by rcases hab with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]; exacts [hK.mem₂ i₀ hi₀, hK.mem₁ i₀ hi₀]
  have ha0 : ga 0 = pt a := by
    have h : ‖s * 0‖ < 1 := by rw [mul_zero, norm_zero]; exact one_pos
    exact hD.inj _ haA ((hcyl.disc₁ 0).2 h) (hc.mem _ haA) (by rw [hcyl.val₁ 0 h, mul_zero, hc.zero _ haA])
  have hb0 : gb 0 = pt b := by
    have h : ‖s * 0‖ < 1 := by rw [mul_zero, norm_zero]; exact one_pos
    exact hD.inj _ hbA ((hcyl.disc₂ 0).2 h) (hc.mem _ hbA) (by rw [hcyl.val₂ 0 h, mul_zero, hc.zero _ hbA])
  have hne : a ≠ b := fun h => by
    have h1 := (hcyl.eq_iff 0 0).1 (ha0.trans ((congrArg pt h).trans hb0.symm))
    rw [mul_zero] at h1; exact zero_ne_one h1
  have hs0 : s ≠ 0 := fun h => by have := hcyl.one_le; rw [h, norm_zero] at this; linarith
  have hdab : Disjoint (𝔇.D a) (𝔇.D b) := Set.disjoint_left.2 fun p h1 h2 => hne (hD.disj a haA b hbA p h1 h2)
  -- the other cylinders
  let K' := K.erase i₀
  have hK' : ∀ i ∈ K', i ∈ K ∧ i ≠ i₀ := fun i hi => ⟨List.mem_of_mem_erase hi, fun h => hK.nodup.not_mem_erase (h ▸ hi)⟩
  have hends : ∀ i ∈ K', ∀ e, 𝔇.D e ⊆ 𝒵.C i → pt e ∈ 𝔇.D e → e ≠ a ∧ e ≠ b := fun i hi e h1 h2 => by
    have h3 := hK.disj i (hK' i hi).1 i₀ hi₀ (hK' i hi).2
    constructor
    · rintro rfl; exact Set.disjoint_left.1 h3 (h1 h2) (hcyl.sub₁ h2)
    · rintro rfl; exact Set.disjoint_left.1 h3 (h1 h2) (hcyl.sub₂ h2)
  have ne₁ : ∀ i ∈ K', 𝒵.e₁ i ≠ a ∧ 𝒵.e₁ i ≠ b := fun i hi => hends i hi _ (hK.cyl i (hK' i hi).1).sub₁ (hc.mem _ (hK.mem₁ i (hK' i hi).1))
  have ne₂ : ∀ i ∈ K', 𝒵.e₂ i ≠ a ∧ 𝒵.e₂ i ≠ b := fun i hi => hends i hi _ (hK.cyl i (hK' i hi).1).sub₂ (hc.mem _ (hK.mem₂ i (hK' i hi).1))
  let F' := F \ {a}
  have hsub : 𝔓.A ∪ F' ⊆ 𝔓.A ∪ F := union_subset_union_right _ sdiff_subset
  have back : ∀ e ∈ 𝔓.A ∪ F, e ≠ a → e ∈ 𝔓.A ∪ F' := fun e he h => he.elim Or.inl fun h' => Or.inr ⟨h', h⟩
  have hKf : CylHypFree univ 𝔇 𝔓 F' 𝒵 up ℓ K' := ⟨hK.level, hK.nodup.erase _, fun i hi => hK.cyl i (hK' i hi).1, fun i hi => back _ (hK.mem₁ i (hK' i hi).1) (ne₁ i hi).1, fun i hi => back _ (hK.mem₂ i (hK' i hi).1) (ne₂ i hi).1,
    fun i hi => hK.not_up₁ i (hK' i hi).1, fun i hi => hK.up₂ i (hK' i hi).1, fun i hi => hK.le i (hK' i hi).1, fun i hi => hK.sub i (hK' i hi).1, fun i hi j hj => hK.disj i (hK' i hi).1 j (hK' j hj).1, fun i hi e he => hK.off i (hK' i hi).1 e (hsub he)⟩
  have cont : ∀ i ∈ K', Continuous (𝒵.g₁ i) ∧ Continuous (𝒵.g₂ i) := fun i hi => ⟨continuous_iff_continuousAt.2 fun t => (hg₁ i (hK' i hi).1 t).continuousAt, continuous_iff_continuousAt.2 fun t => (hg₂ i (hK' i hi).1 t).continuousAt⟩
  have comp : ∀ (g : ℂ → M), (∀ t, HolCurve k g t) → ∀ Θ : M → X₁.S, ∀ e ∈ 𝔓.A ∪ F', ∀ α : ℂ, ∀ p ∈ 𝔇.D e, ‖𝔇.h e p‖ < r → Intertwines k X₁.j Θ (g (α * 𝔇.h e p)) → Intertwines k X₁.j (fun q => Θ (g (α * 𝔇.h e q))) p := fun g hg Θ e he α p hp hpr hΘ => by
    obtain ⟨T, h1, h2⟩ := HolCurve.comp (H := fun q => α * 𝔇.h e q) (hg _) ((hhol e (hsub he) p hp hpr).comp (g := fun z => α * z) (by fun_prop))
    obtain ⟨T', h3, h4⟩ := hΘ
    exact ⟨T'.comp T, h3.comp p h1, fun v => by rw [ContinuousLinearMap.comp_apply, h2, h4]; rfl⟩
  obtain ⟨𝔓', Θ', R', G', b2, -, -, -, b6, b7, b8, b9, -⟩ := exists_dropAll_free (𝔇 := 𝔇) (𝒵 := 𝒵) (pt := pt) hr hr1 (fun Θ p => Intertwines k X₁.j Θ p)
    (fun Θ Θ' p e h => by
      obtain ⟨T, h1, h2⟩ := h
      refine ⟨T, h1.congr_of_eventuallyEq e, fun v => (h2 v).trans ?_⟩
      exact congrArg (fun y => (show E2 from X₁.j.J y (T v))) e.self_of_nhds.symm)
    (fun Θ p h => Intertwines.continuousAt' h) (J := fun _ _ => True) ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩ (Pu := Pu) (Tr := univ) (Nt := ∅) (fun _ _ _ _ _ _ _ => trivial)
    H (hF.mono_right sdiff_subset) (hD.mono hsub) hKf isClopen_univ isOpen_univ (fun i hi => hC i (hK' i hi).1) (fun i hi => hCc i (hK' i hi).1)
    ⟨fun e he => ht.isOpen e (hsub he), fun e he => ht.isClosed e (hsub he), fun e he => ht.cont e (hsub he)⟩ ⟨fun e he => hc.mem e (hsub he), fun e he => hc.zero e (hsub he)⟩
    ⟨hPu, fun _ _ _ => trivial, fun t h => h.elim, fun _ _ _ => mem_univ _⟩ (fun f hf => hPuF f hf.1) (fun i hi => (cont i hi).1) (fun i hi => (cont i hi).2) (fun i hi => comp _ (hg₁ i (hK' i hi).1)) (fun i hi => comp _ (hg₂ i (hK' i hi).1)) hP
  have hU : 𝒵.C i₀ ⊆ univ \ ⋃ i ∈ K', 𝒵.C i := fun p hp => ⟨mem_univ _, fun h => by
    obtain ⟨i, hi, h1⟩ := mem_iUnion₂.1 h
    exact Set.disjoint_left.1 (hK.disj i (hK' i hi).1 i₀ hi₀ (hK' i hi).2) h1 hp⟩
  have hΘ : ContinuousOn Θ' (𝔓'.dom 𝔇 r (univ \ ⋃ i ∈ K', 𝒵.C i)) := fun p hp => (Intertwines.continuousAt' (b7 p hp)).continuousWithinAt
  -- the points near the free end
  have near : ∀ p ∈ 𝔇.D a, p ∈ 𝔓.dom 𝔇 r univ ∧ Θ' p = Θ p := fun p hp => by
    have h1 : p ∈ 𝔓.dom 𝔇 r univ := ⟨mem_univ _, fun e he _ hpe => (Set.disjoint_left.1 hF he (hD.disj a haA e (Or.inl he) p hp hpe ▸ ha)).elim⟩
    exact ⟨h1, (b6 p h1 (hU (hcyl.sub₁ hp)).2).2⟩
  have hpa : pt a ∈ 𝔇.D a := hc.mem _ haA
  have eq0 : Θ' (ga 0) = Θ (pt a) := by rw [ha0]; exact (near _ hpa).2
  -- the ends which are left
  have aA : a ∉ 𝔓'.A := fun h => (b2 a h).1.elim (fun h => Set.disjoint_left.1 hF h ha) fun h => h.2 rfl
  have hoff₀ : ∀ e ∈ 𝔓.A ∪ F, e ≠ a → e ≠ b → Disjoint (𝔇.D e) (𝒵.C i₀) := fun e he h1 h2 => by
    rcases hab with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hK.off i₀ hi₀ e he (h3 ▸ h1) (h4 ▸ h2)
    · exact hK.off i₀ hi₀ e he (h4 ▸ h2) (h3 ▸ h1)
  have ends : ∀ e ∈ 𝔓'.A, e ≠ a → e ≠ b → ∀ i ∈ K, e ≠ 𝒵.e₁ i ∧ e ≠ 𝒵.e₂ i := fun e he h1 h2 i hi => by
    by_cases h : i = i₀
    · subst h
      rcases hab with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact ⟨h3 ▸ h1, h4 ▸ h2⟩
      · exact ⟨h4 ▸ h2, h3 ▸ h1⟩
    · exact (b2 e he).2 i ((List.mem_erase_of_ne h).2 hi)
  have hcga : Continuous ga := continuous_iff_continuousAt.2 fun t => (hga t).continuousAt
  have hdis := hcyl.disjoint_of_sep G' hr hr1 hdab hcga hΘ hU (fun h => absurd h aA) (fun e he h1 h2 => hoff₀ e (hsub (b2 e he).1) h1 h2) hm fun e he h1 h2 q hq hmq => by
    have h3 := ends e he h1 h2
    obtain ⟨h4, h5⟩ := hsep e (hsub (b2 e he).1) h3 q hq hmq
    have h6 : q ∉ ⋃ i ∈ K', 𝒵.C i := fun h => by
      obtain ⟨i, hi, h7⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 (hK.off i (hK' i hi).1 e (hsub (b2 e he).1) (h3 i (hK' i hi).1).1 (h3 i (hK' i hi).1).2) hq h7
    rw [(b6 q h4 h6).2, eq0]; exact h5
  have hdom : 𝒵.C i₀ ⊆ 𝔓'.dom 𝔇 r (univ \ ⋃ i ∈ K', 𝒵.C i) := fun p hp => ⟨hU hp, fun e he h0 hpe => absurd hp (Set.disjoint_left.1 (hdis e he h0) hpe)⟩
  have hinj : InjOn Θ' (𝒵.C i₀) := fun p hp q hq hpq => by
    rcases (G'.eq_iff p (hdom hp) q (hdom hq)).1 hpq with h1 | ⟨e, he, h0, ⟨h1, -⟩, -⟩
    · exact h1
    · exact absurd hp (Set.disjoint_left.1 (hdis e he h0) h1)
  -- the curves
  have curve : ∀ g : ℂ → M, (∀ t, HolCurve k g t) → (∀ t, g t ∈ 𝒵.C i₀) → ∀ t, HolCurve X₁.j (fun t => Θ' (g t)) t := fun g hg hm t => by
    obtain ⟨T, h1, h2⟩ := hg t
    obtain ⟨T', h3, h4⟩ := b7 _ (hdom (hm t))
    exact ⟨T'.comp T, h3.comp t h1, fun v => by rw [ContinuousLinearMap.comp_apply, h2, h4]; rfl⟩
  obtain ⟨φ, c1, c2, c3, c4⟩ := exists_holChart_of_curve (curve ga hga hcyl.mem₁) fun t u e => hcyl.inj₁ (hinj (hcyl.mem₁ t) (hcyl.mem₁ u) e)
  obtain ⟨φ', -, -, c3', -⟩ := exists_holChart_of_curve (curve gb hgb hcyl.mem₂) fun t u e => hcyl.inj₂ (hinj (hcyl.mem₂ t) (hcyl.mem₂ u) e)
  -- the image of the cylinder
  have hun : Θ' '' 𝒵.C i₀ = φ.source ∪ φ'.source := by
    rw [c3, c3']
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases hcyl.cover₁ p hp with rfl | ⟨t, rfl⟩
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inl ⟨t, rfl⟩
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨_, hcyl.mem₁ t, rfl⟩
      · exact ⟨_, hcyl.mem₂ t, rfl⟩
  have himg : Θ' '' 𝒵.C i₀ = connectedComponent (Θ' (ga 0)) :=
    Subset.antisymm (((hCc i₀ hi₀).image Θ' (hΘ.mono hdom)).subset_connectedComponent (mem_image_of_mem Θ' (hcyl.mem₁ 0)))
      (IsClopen.connectedComponent_subset ⟨((hC i₀ hi₀).1.isCompact.image_of_continuousOn (hΘ.mono hdom)).isClosed, hun ▸ φ.open_source.union φ'.open_source⟩ (mem_image_of_mem Θ' (hcyl.mem₁ 0)))
  have hab0 : ∀ t, ga t ≠ gb 0 := fun t h => by
    have := (hcyl.eq_iff t 0).1 h; rw [mul_zero] at this; exact zero_ne_one this
  refine ⟨φ, eq0 ▸ c1, c2, ⟨Θ' (pt b), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · by_cases h : b ∈ 𝔓'.A
    · refine (b8 b h (by_contra fun h0 => ?_)).1
      exact Set.disjoint_left.1 (hdis b h h0) (hc.mem _ hbA) (hcyl.sub₂ (hc.mem _ hbA))
    · exact (b9 b (back b hbA hne.symm) (fun i hi => ⟨fun e => (ne₁ i hi).2 e.symm, fun e => (ne₂ i hi).2 e.symm⟩) h).1
  · rw [← eq0, ← himg, ← hb0]; exact mem_image_of_mem Θ' (hcyl.mem₂ 0)
  · rw [← eq0, ← hb0]
    exact fun h => hab0 0 (hinj (hcyl.mem₂ 0) (hcyl.mem₁ 0) h).symm
  · rw [c3, ← eq0, ← himg, ← hb0]
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨⟨_, hcyl.mem₁ t, rfl⟩, fun h => hab0 t (hinj (hcyl.mem₁ t) (hcyl.mem₂ 0) h)⟩
    · rintro ⟨⟨p, hp, rfl⟩, h⟩
      rcases hcyl.cover₁ p hp with rfl | ⟨t, rfl⟩
      · exact (h rfl).elim
      · exact ⟨t, rfl⟩
  · filter_upwards [(ht.isOpen a haA).mem_nhds hpa] with p hp
    rcases hcyl.cover₁ p (hcyl.sub₁ hp) with h | ⟨t, rfl⟩
    · exact (Set.disjoint_left.1 hdab hp (h ▸ hb0 ▸ hc.mem _ hbA)).elim
    · rw [← (near _ hp).2, c4, hcyl.val₁ t ((hcyl.disc₁ t).1 hp), inv_mul_cancel_left₀ hs0]
  · have e1 : map (fun t => Θ' (ga t)) (𝓝 0) = 𝓝 (Θ' (ga 0)) := by
      have h1 : (fun t => Θ' (ga t)) = φ.symm := funext fun t => by
        rw [← φ.left_inv (c3 ▸ mem_range_self t : Θ' (ga t) ∈ φ.source), c4]
      have h2 := φ.symm.map_nhds_eq (x := (0 : ℂ)) (by change (0 : ℂ) ∈ φ.target; rw [c2]; exact mem_univ _)
      rw [show Θ' (ga 0) = φ.symm 0 from congrFun h1 0, h1]; exact h2
    have e2 : map Θ' (𝓝 (pt a)) = map Θ (𝓝 (pt a)) := map_congr (by filter_upwards [(ht.isOpen a haA).mem_nhds hpa] with p hp using (near p hp).2)
    rw [← eq0, ← e1, ← e2, ← ha0]
    change map (Θ' ∘ ga) _ ≤ _
    rw [← Filter.map_map]
    exact map_mono hcga.continuousAt

/-! ## 3. The members of a chart -/

section Level

open SmallDiskStructure BuildingDisks BuildingFamily

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E₀ Q] [IsManifold 𝓘(ℝ, E₀) ∞ Q] {n : ℕ} {H : StableHamiltonian E₀ Q n}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {m : ℕ} {δ₀ : OrbitsStar H → ℝ}

theorem finite_rawEnd (hB : B.IsBuilding m δ₀) : Finite (RawEnd B) := by
  have : Finite (FreePunct B) := (hB.finite_neg.union hB.finite_pos).to_subtype
  infer_instance

/-- **Levels for all pairs**: at the interfaces the floors; the pairs inside the floors are oriented in some way. -/
theorem exists_level (hB : B.IsBuilding m δ₀) : ∃ (up : RawEnd B → Prop) (ℓ : RawEnd B → ℤ), (∀ x : RawEnd B, x.pt ∈ B.punct → (up x ↔ x.pt ∈ B.posAll)) ∧ (∀ x : RawEnd B, x.pt ∈ B.punct → ℓ x = B.floor x.pt) ∧
    ∀ (c : ∀ i, (Y i).nodes → ℂ) (ρ : ℝ), IsLevel ((rawPairs B c).scaleBy ρ) up ℓ := by
  classical
  have := finite_rawEnd hB
  obtain ⟨N, ⟨eqv⟩⟩ := Finite.exists_equiv_fin (RawEnd B)
  let idx : RawEnd B → ℤ := fun x => (eqv x : ℕ)
  have hidx : Injective idx := fun x y h => eqv.injective (Fin.ext (Int.ofNat_inj.1 h))
  let σ : RawEnd B → RawEnd B := Sum.map (fun x => ⟨x.1, partner x.2⟩) id
  obtain ⟨up, u1, u2⟩ : ∃ up : RawEnd B → Prop, (∀ x : RawEnd B, x.pt ∈ B.punct → (up x ↔ x.pt ∈ B.posAll)) ∧ ∀ x : RawEnd B, x.pt ∉ B.punct → (up x ↔ idx x < idx (σ x)) :=
    ⟨fun x => (x.pt ∈ B.punct ∧ x.pt ∈ B.posAll) ∨ (x.pt ∉ B.punct ∧ idx x < idx (σ x)), fun x hx => by simp [hx], fun x hx => by simp [hx]⟩
  obtain ⟨ℓ, l1, l2⟩ : ∃ ℓ : RawEnd B → ℤ, (∀ x : RawEnd B, x.pt ∈ B.punct → ℓ x = B.floor x.pt) ∧ ∀ x : RawEnd B, x.pt ∉ B.punct → ℓ x = idx x :=
    ⟨fun x => if x.pt ∈ B.punct then (B.floor x.pt : ℤ) else idx x, fun x hx => if_pos hx, fun x hx => if_neg hx⟩
  refine ⟨up, ℓ, u1, l1, fun c ρ => ?_⟩
  -- the cases of a nodal pair
  have key : ∀ i (x : nodalPts (Y i)), (B.IsIface ⟨i, x.1⟩ ⟨i, (partner x).1⟩ ∨ B.IsIface ⟨i, (partner x).1⟩ ⟨i, x.1⟩) ∨ (⟨i, x.1⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∧ (⟨i, (partner x).1⟩ : (NodedSurface.sigma Y).S) ∉ B.punct := fun i x => by
    have hn : s((⟨i, x.1⟩ : (NodedSurface.sigma Y).S), ⟨i, (partner x).1⟩) ∈ (NodedSurface.sigma Y).nodes := mem_nodes_sigma.2 ⟨i, x, rfl, rfl⟩
    rcases hB.floor_node _ _ hn with h | h
    · exact Or.inr ⟨BuildingData.IsBuilding.notMem_punct hB (⟨hn, h⟩ : B.IsNode _ _), BuildingData.IsBuilding.notMem_punct hB (⟨Sym2.eq_swap ▸ hn, h.symm⟩ : B.IsNode _ _)⟩
    · exact Or.inl h
  constructor
  · rintro _ ⟨⟨i, x⟩, rfl⟩
    change up (.inl ⟨i, partner x⟩) ↔ ¬ up (.inl ⟨i, x⟩)
    rcases key i x with (h | h) | ⟨h, h'⟩
    · have a1 : (RawEnd.pt (B := B) (.inl ⟨i, x⟩)) ∈ B.posAll := Or.inr ⟨_, h⟩
      have a2 : (RawEnd.pt (B := B) (.inl ⟨i, partner x⟩)) ∈ B.negAll := Or.inr ⟨_, h⟩
      refine (u1 _ (Or.inr a2)).trans (Iff.trans ?_ (not_congr (u1 _ (Or.inl a1))).symm)
      exact ⟨fun h' => (Set.disjoint_left.1 hB.disjoint_punct h' a2).elim, fun h' => (h' a1).elim⟩
    · have a1 : (RawEnd.pt (B := B) (.inl ⟨i, partner x⟩)) ∈ B.posAll := Or.inr ⟨_, h⟩
      have a2 : (RawEnd.pt (B := B) (.inl ⟨i, x⟩)) ∈ B.negAll := Or.inr ⟨_, h⟩
      refine (u1 _ (Or.inl a1)).trans (Iff.trans ?_ (not_congr (u1 _ (Or.inr a2))).symm)
      exact ⟨fun _ h' => Set.disjoint_left.1 hB.disjoint_punct h' a2, fun _ => a1⟩
    · refine (u2 (.inl ⟨i, partner x⟩) h').trans (Iff.trans ?_ (not_congr (u2 (.inl ⟨i, x⟩) h)).symm)
      change idx (.inl ⟨i, partner x⟩) < idx (.inl ⟨i, partner (partner x)⟩) ↔ ¬ idx (.inl ⟨i, x⟩) < idx (.inl ⟨i, partner x⟩)
      rw [partner_partner, not_lt]
      refine ⟨le_of_lt, fun h1 => lt_of_le_of_ne h1 fun h2 => partner_ne x ?_⟩
      exact eq_of_heq (Sigma.mk.inj (Sum.inl_injective (hidx h2))).2
  · rintro _ ⟨⟨i, x⟩, rfl⟩ hu
    change ℓ (.inl ⟨i, x⟩) < ℓ (.inl ⟨i, partner x⟩)
    rcases key i x with (h | h) | ⟨h, h'⟩
    · have a1 : (RawEnd.pt (B := B) (.inl ⟨i, x⟩)) ∈ B.posAll := Or.inr ⟨_, h⟩
      have a2 : (RawEnd.pt (B := B) (.inl ⟨i, partner x⟩)) ∈ B.negAll := Or.inr ⟨_, h⟩
      rw [l1 _ (Or.inl a1), l1 _ (Or.inr a2)]
      have h3 : B.floor (RawEnd.pt (B := B) (.inl ⟨i, partner x⟩)) = B.floor (RawEnd.pt (B := B) (.inl ⟨i, x⟩)) + 1 := h.2
      rw [h3]; push_cast; exact lt_add_one _
    · have a2 : (RawEnd.pt (B := B) (.inl ⟨i, x⟩)) ∈ B.negAll := Or.inr ⟨_, h⟩
      exact (Set.disjoint_left.1 hB.disjoint_punct ((u1 _ (Or.inr a2)).1 hu) a2).elim
    · rw [l2 (.inl ⟨i, x⟩) h, l2 (.inl ⟨i, partner x⟩) h']; exact (u2 (.inl ⟨i, x⟩) h).1 hu

/-- An end on a trivial cylinder belongs to a pair. -/
theorem exists_cylPairs (hB : B.IsBuilding m δ₀) (x : RawEnd B) (hx : B.IsTrivialCyl x.pt) : ∃ i : CylPairs B, x = i.1.1 ∨ x = i.1.2 := by
  have hp : x.pt ∈ B.punct := IsTrivialCyl_punct hx (x.pt_mem.elim (fun h => BuildingData.punct_subset_special h) Or.inr) mem_connectedComponent
  rcases hp with h | h
  · obtain ⟨q, hq⟩ := BuildingData.exists_cylPair_left hB h hx
    obtain ⟨y, rfl⟩ := RawEnd.exists_pt (B := B) (p := q) (Or.inl (Or.inr hq.1))
    exact ⟨⟨(y, x), hq⟩, Or.inr rfl⟩
  · obtain ⟨q, hq⟩ := BuildingData.exists_cylPair_right hB h hx
    obtain ⟨y, rfl⟩ := RawEnd.exists_pt (B := B) (p := q) (Or.inl (Or.inl hq.2.1))
    exact ⟨⟨(x, y), hq⟩, Or.inl rfl⟩

/-- The points off the trivial cylinders and off the discs of radius `m` at the ends. -/
def offDiscs (𝔅 : BuildingDisks B) (m : ℝ) : Set (NodedSurface.sigma Y).S := {y | ¬ B.IsTrivialCyl y ∧ ∀ x : RawEnd B, y ∉ (𝔅.chart x.pt).symm '' ball 0 m}

theorem isCompact_offDiscs (𝔅 : BuildingDisks B) {m : ℝ} (hm1 : m ≤ 1) : IsCompact (offDiscs 𝔅 m) := by
  have h1 : offDiscs 𝔅 m = {y | B.IsTrivialCyl y}ᶜ ∩ ⋂ x : RawEnd B, ((𝔅.chart x.pt).symm '' ball 0 m)ᶜ := by
    ext y; simp only [offDiscs, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iInter]
  rw [h1]
  refine ((BuildingData.isClopen_trivialCyl (B := B)).compl.1.inter (isClosed_iInter fun x => ?_)).isCompact
  exact ((𝔅.chart x.pt).isOpen_image_symm_of_subset_target isOpen_ball ((ball_subset_closedBall.trans (closedBall_subset_closedBall hm1)).trans (𝔅.isHolChart x.pt_mem).2)).isClosed_compl

theorem offDiscs_notMem (𝔅 : BuildingDisks B) {m : ℝ} (hm : 0 < m) : ∀ q ∈ offDiscs 𝔅 m, q ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts := fun q hq h => by
  obtain ⟨x, rfl⟩ := RawEnd.exists_pt (B := B) h
  refine hq.2 x ⟨0, mem_ball_self hm, ?_⟩
  have := (𝔅.chart x.pt).left_inv (𝔅.isHolChart x.pt_mem).1.1; rwa [(𝔅.isHolChart x.pt_mem).1.2.1] at this

end Level

namespace Perturbation

open SmallDiskStructure BuildingDisks BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {X : ChartData δ} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ} {Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} (S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀)

/-- The map `Θ` is determined by `IsRaw`. -/
theorem IsRaw.unique {S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀} {z : Λ × X.Sp 0} {hp : z.2 ∈ X.O} {Θ Θ' : (NodedSurface.sigma X.Y).S → (X.glued z.2 hp).dom.S} (h : IsRaw S z hp Θ) (h' : IsRaw S z hp Θ') : Θ = Θ' := by
  funext y
  obtain ⟨c, y⟩ := y
  obtain ⟨q, -, hq⟩ := GluingRel.exists_rep (G := (X.𝓕.T.F c).𝒟.plumb ((X.𝓕.T.F c).c .exponential ((S c).o (splitPar X.𝓕 c z)))) ((S c).map (splitPar X.𝓕 c z) y)
  have h1 : RawTo S z ⟨c, y⟩ ⟨c, q⟩ := ⟨c, y, q, rfl, rfl, hq⟩
  exact (h _ _ h1).trans (h' _ _ h1).symm

/-- The coordinates in the discs are small near the centres, uniformly in `z`. -/
theorem eventually_rawMap_lt {ε : ℝ} (hε : 0 < ε) (x : RawEnd X.B) : ∃ r > 0, ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ ζ : ℂ, ‖ζ‖ < r → ‖rawMap Γf D (rawPar S z) x ζ‖ < ε := by
  have key : ∀ c, ∀ Γ : DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c), ∃ r > 0, ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ ζ : ℂ, ‖ζ‖ < r → ‖Γ.G (rawPar S z c, ζ)‖ < ε := fun c Γ => by
    have hw₀ : (τ₀, (0 : (X.𝓕.T.F c).𝔡.E)) ∈ OΛ c := by
      have h2 := (S c).mem.self_of_nhds.1
      rwa [show (S c).v (τ₀, 0) = 0 from ((S c).ident.self_of_nhds rfl).2] at h2
    have h1 : ∀ᶠ q : (Λ × (X.𝓕.T.F c).𝔡.E) × ℂ in 𝓝 ((τ₀, 0), (0 : ℂ)), ‖Γ.G (q.1, q.2)‖ < ε :=
      (Γ.smooth _ hw₀ 0).continuousAt.norm.eventually (gt_mem_nhds (by change ‖Γ.G ((τ₀, 0), 0)‖ < ε; rw [Γ.zero _ hw₀, norm_zero]; exact hε))
    obtain ⟨r, hr, h2⟩ := exists_ball_of_eventually (p := fun w ζ => ‖Γ.G (w, ζ)‖ < ε) h1
    exact ⟨r, hr, (tendsto_rawPar (𝓕 := X.𝓕) S X.v₀ c).eventually h2⟩
  rcases x with x | y
  · exact key x.1 ((D x.1).Γ x.2)
  · exact key y.1.1 (Γf y.1.1 y.1.2)

/-- **The coordinate of a trivial cylinder of a member of the chart.** The discs at the punctures of the trivial cylinders of the centre have the germs `G` of `IsCylGerm`. For `z = (τ, p)` near `(τ₀, centre)`: if the free puncture `[y₀]` of the member lies on a trivial cylinder,
then every coordinate `h` at `[y₀]`, which is the coordinate of the disc at `y₀` before the gluing, is up to a constant the coordinate `w` of this cylinder. The parameters at the interfaces may be `0` or not. -/
theorem eventually_isCylDisc [CompactSpace Q] (hA : X.AreaNear) {G : ∀ c, (X.Y c).S → (X.𝓕.S.G c).𝔡.E × ℂ → ℂ} (hG : IsCylGerm X.𝓕 G) (hO : ∀ c, IsOpen (OΛ c))
    (hinv : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hgerm : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ x : RawEnd X.B, X.B.IsTrivialCyl x.pt → ∀ ζ : ℂ, ‖ζ‖ < r₁ → rawMap Γf D (rawPar S z) x ζ = ζ * Complex.exp (G x.pt.1 x.pt.2 ((rawPar S z x.pt.1).2, ζ))) :
    ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ (hp : z.2 ∈ X.O) (Θr : (NodedSurface.sigma X.Y).S → (X.glued z.2 hp).dom.S), IsRaw S z hp Θr → ∀ y₀ : FreePunct X.B, (X.glued z.2 hp).data.IsTrivialCyl (X.pr z.2 y₀.1) →
      ∀ h : CoordAt (X.glued z.2 hp).dom (X.pr z.2 y₀.1), (∀ᶠ y in 𝓝 y₀.1, h.1 (Θr y) = rawMap Γf D (rawPar S z) (.inr y₀) (X.𝓕.𝔅.free y₀.1 y₀.2 y)) → IsCylDisc (X.glued z.2 hp) (X.pr z.2 y₀.1) (DiscAt.mk h) := by
  classical
  have hB := X.hB
  have hfE := finite_rawEnd hB
  let _ : Fintype (CylPairs X.B) := Fintype.ofFinite _
  -- the radius of the discs
  obtain ⟨r₀, hr₀, hhol⟩ := exists_holFun_raw (𝓕 := X.𝓕) S Γf Γf' hO hinv X.v₀
  choose g₁ g₂ hg using fun i : CylPairs X.B => hG i.1.1 i.1.2 i.2
  choose ρc hρc hcyl using fun i => (hg i).cyl r₁ hr₁
  obtain ⟨ρ, hρ, hρ1, hρr, hρS, hρi⟩ : ∃ ρ > 0, ρ ≤ 1 ∧ ρ ≤ r₀ ∧ (∀ c, ρ ≤ (S c).r) ∧ ∀ i, ρ ≤ ρc i := by
    have le : ∀ {a : ℝ}, 0 < a → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ a := fun ha => nhdsWithin_le_nhds ((eventually_lt_nhds ha).mono fun _ a => a.le)
    obtain ⟨ρ, a, b, c, d, e⟩ := ((le one_pos).and ((le hr₀).and ((eventually_all.2 fun c => le (S c).r_pos).and ((eventually_all.2 fun i => le (hρc i)).and self_mem_nhdsWithin)))).exists
    exact ⟨ρ, e, a, b, c, d⟩
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hh1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hrρ : 0 < 1 / 2 * ρ := mul_pos hh hρ
  have hrρ' : 1 / 2 * ρ ≤ ρ := by linarith
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  obtain ⟨up, ℓ, hup, hℓ, hlev⟩ := exists_level hB
  -- the part of the other components off the smaller discs
  choose r₂ hr₂ hsm using fun x : RawEnd X.B => eventually_rawMap_lt (Γf := Γf) S (show 0 < 1 / 4 * ρ by positivity) x
  obtain ⟨m, hm, hm1, hmx⟩ : ∃ m > 0, m ≤ 1 ∧ ∀ x, m ≤ r₂ x := by
    have le : ∀ {a : ℝ}, 0 < a → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ a := fun ha => nhdsWithin_le_nhds ((eventually_lt_nhds ha).mono fun _ a => a.le)
    obtain ⟨m, a, b, c⟩ := ((le one_pos).and ((eventually_all.2 fun x => le (hr₂ x)).and self_mem_nhdsWithin)).exists
    exact ⟨m, c, a, b⟩
  have hV : IsOpen {y | X.B.IsTrivialCyl y}ᶜ := (BuildingData.isClopen_trivialCyl (B := X.B)).compl.2
  have hC := isCompact_offDiscs X.𝓕.𝔅 hm1
  have hCn := offDiscs_notMem X.𝓕.𝔅 hm
  have tv := tendsto_rawDef (S := S)
  filter_upwards [exists_rawGluing (𝓕 := X.𝓕) S Γf Γf' X.v₀ hinv hrρ (fun c => hrρ'.trans (hρS c)), hhol, hgerm, tv.eventually (eventually_all.2 fun i => (hg i).hol), tv.eventually (eventually_all.2 hcyl), (continuous_snd.tendsto (τ₀, X.center)).eventually hA,
    eventually_rawConst_iff (𝓕 := X.𝓕) S X.v₀, eventually_rawTo_mark (𝓕 := X.𝓕) S X.v₀, eventually_rawTo_node (𝓕 := X.𝓕) S X.v₀, eventually_all.2 hsm,
    eventually_mem_rawDom (𝓕 := X.𝓕) S Γf X.v₀ hC (fun q hq h => hCn q hq (Or.inr h)) hrρ, eventually_rawTo_dom (S := S) hC hCn hV fun _ h => h.1] with z ⟨hOz, Θ₀, Gl, hraw, hΘ₀⟩ a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 hp Θr hΘr y₀ hty h hh₀
  obtain rfl : Θ₀ = Θr := IsRaw.unique (fun y q' h => h.eq S hraw) hΘr
  let g : RawEnd X.B → ℂ → ℂ := rawMap Γf D (rawPar S z)
  let v : X.𝓕.DefPar := fun c => (rawPar S z c).2
  have hgm : ∀ x, IsDiscMap (g x) := isDiscMap_raw Γf Γf' hOz hinv
  have hloc : LocallyConnectedSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyConnectedSpace E2 _
  have hloc' : LocallyConnectedSpace (X.glued z.2 hp).dom.S := ChartedSpace.locallyConnectedSpace E2 _
  -- the component of `[y₀]` comes from trivial cylinders
  have hW' : IsClopen (connectedComponent (X.pr z.2 y₀.1)) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  obtain ⟨W, hW, hWl⟩ := exists_clopen_lift (hk := X.𝓕.agrees_parO z.2) hW'
  have hWt := (ChartData.trivial_iff_glued hp (a6 hp) hW hW' hWl).1 fun ζ hζ => (BuildingData.isTrivialCyl_congr (connectedComponent_eq hζ)).1 hty
  have hfrd : ∀ x ∈ X.B.neg ∪ X.B.pos, x ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar z.2.1) := fun x hx => MultiDisks.core_subset_dom (CenterFam.free_mem_core (A := X.toFam) hx z.2)
  have hfr : ∀ x ∈ X.B.neg ∪ X.B.pos, Θ₀ x = X.pr z.2 x := fun x hx => hΘr _ _ (a8 x (hx.elim (fun h => Or.inl (Or.inl h)) Or.inr))
  have hy₀ : X.B.IsTrivialCyl y₀.1 := hWt _ ((hWl _ (hfrd _ y₀.2)).1 mem_connectedComponent)
  -- the cylinder of `y₀`
  obtain ⟨i₀, hi₀⟩ := exists_cylPairs hB (.inr y₀) hy₀
  have germ : ∀ x : RawEnd X.B, X.B.IsTrivialCyl x.pt → IsDiscMap (g x) ∧ ∀ ζ, ‖ζ‖ < r₁ → g x ζ = ζ * Complex.exp (G x.pt.1 x.pt.2 (v x.pt.1, ζ)) := fun x hx => ⟨hgm x, a3 x hx⟩
  let 𝔇 := (discsAt X.𝓕.𝔅 RawEnd.pt g).scale ρ
  have hcy : ∀ i : CylPairs X.B, 𝔇.IsCyl (connectedComponent i.1.1.pt) i.1.1 i.1.2 (g₁ i v) (g₂ i v) (ρ : ℂ)⁻¹ := fun i => by
    obtain ⟨b1, b2⟩ := germ i.1.1 i.2.2.2.2
    obtain ⟨b3, b4⟩ := germ i.1.2 ((BuildingData.isTrivialCyl_congr (connectedComponent_eq i.2.2.2.1)).1 i.2.2.2.2)
    exact a5 i g b1 b3 b2 b4 ρ hρ (hρi i)
  have hAF : ((rawPairs X.B (rawConst S z)).scaleBy ρ).A ∪ range Sum.inr = univ := eq_univ_of_forall fun x => by rcases x with x | x; exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨x, rfl⟩]
  have hD0 : (discsAt X.𝓕.𝔅 RawEnd.pt g).IsDiscs univ univ := isDiscs_discsAt (RawEnd.pt_mem (B := X.B)) (RawEnd.pt_injective hB) hgm
  have hK : CylHypFree univ 𝔇 ((rawPairs X.B (rawConst S z)).scaleBy ρ) (range Sum.inr) ⟨fun i : CylPairs X.B => connectedComponent i.1.1.pt, fun i => i.1.1, fun i => i.1.2, fun i => g₁ i v, fun i => g₂ i v, fun _ => (ρ : ℂ)⁻¹⟩ up ℓ Finset.univ.toList :=
    cylHypFree_of_level (𝔅 := X.𝓕.𝔅) (𝔇 := 𝔇) hB (hlev _ ρ) hup hℓ (fun x _ => hAF ▸ mem_univ x) (Finset.nodup_toList _) (g := g) (fun x p hp => And.left hp) hcy
  have G' : IsEndGluing (1 / 2) univ 𝔇 ((rawPairs X.B (rawConst S z)).scaleBy ρ) Θ₀ univ := Gl.scale hh hh1 hρ hρ1
  have hdom : ((rawPairs X.B (rawConst S z)).scaleBy ρ).dom 𝔇 (1 / 2) univ = (rawPairs X.B (rawConst S z)).dom (discsAt X.𝓕.𝔅 RawEnd.pt g) (1 / 2 * ρ) univ := EndPairs.dom_scale hh hh1 hρ Gl.pairs.c_lt
  have h𝔇h : ∀ e p, ‖𝔇.h e p‖ = ‖(discsAt X.𝓕.𝔅 RawEnd.pt g).h e p‖ / ρ := fun e p => by
    change ‖(discsAt X.𝓕.𝔅 RawEnd.pt g).h e p / (ρ : ℂ)‖ = _
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have sp : ∀ {x}, x ∈ X.B.neg ∪ X.B.pos → Θ₀ x ∈ (X.glued z.2 hp).data.special := fun {x} hx => by
    rw [hfr x hx]
    exact BuildingData.punct_subset_special ((pr_mem_punct hp (hfrd x hx)).2 (hx.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h)))
  -- the chart
  have main : ∀ (a b : RawEnd X.B) (ga gb : ℂ → (NodedSurface.sigma X.Y).S), a = .inr y₀ → 𝔇.IsCyl (connectedComponent i₀.1.1.pt) a b ga gb (ρ : ℂ)⁻¹ → ((a = i₀.1.1 ∧ b = i₀.1.2) ∨ (a = i₀.1.2 ∧ b = i₀.1.1)) →
      (∀ t, HolCurve (famJ X.𝓕 v) ga t) → (∀ t, HolCurve (famJ X.𝓕 v) gb t) → IsCylDisc (X.glued z.2 hp) (X.pr z.2 y₀.1) (DiscAt.mk h) := by
    rintro _ b ga gb rfl c1 c2 c3 c4
    obtain ⟨φ, d1, d2, ⟨x', d3, d4, d5, d6⟩, d7, d8⟩ := exists_keptChart (X₁ := (X.glued z.2 hp).dom) (k := famJ X.𝓕 v) hh hh1 G' (F := range Sum.inr) (by
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨x, rfl⟩ ⟨y, h⟩; cases h)
      (hAF ▸ hD0.scale hρ hρ1) (hAF ▸ (isTop_discsAt (𝔅 := X.𝓕.𝔅) (RawEnd.pt_mem (B := X.B)) (RawEnd.pt_injective hB) hgm).scale hρ hρ1) (pt := RawEnd.pt) (hAF ▸ (isCentre_discsAt (𝔅 := X.𝓕.𝔅) (RawEnd.pt_mem (B := X.B)) hgm).scale hρ)
      hK (fun i _ => ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩) (fun i _ => isPreconnected_connectedComponent) (fun i _ t => ((a4 i t).1.2.1)) (fun i _ t => ((a4 i t).2.2.1))
      (fun (e : RawEnd X.B) _ p hpe hpr => by
        have h1 : ‖(discsAt X.𝓕.𝔅 RawEnd.pt g).h e p‖ < r₀ := by
          rw [h𝔇h, div_lt_iff₀ hρ] at hpr; exact hpr.trans_le (hrρ'.trans hρr)
        have h2 := (a2 e p hpe.1 h1).div_real 1 ρ
        exact h2.congr (Eventually.of_forall fun q => (one_mul _).symm))
      (fun p hpd => by
        rw [hdom] at hpd
        obtain ⟨c, p⟩ := p
        exact intertwines_of_piece (k' := fun c => (X.𝓕.S.G c).𝔡.j (rawPar S z c).2) (hΘ₀ c p hpd))
      (Pu := (X.glued z.2 hp).data.special) (by
        rintro _ ⟨⟨i, x⟩, rfl⟩ h0
        have h1 : rawConst S z i (nodeOf x) = 0 := by
          have h2 : rawConst S z i (nodeOf x) / (ρ : ℂ) ^ 2 = 0 := h0
          exact (div_eq_zero_iff.1 h2).resolve_right (pow_ne_zero 2 hρC)
        have h2 := (a7 i x).1 h1
        change Θ₀ ⟨i, x.1⟩ ∈ _
        rw [hΘr _ _ (a9 i x h2)]
        exact Or.inr (mem_nodalPts_sigma.2 ((mem_nodalPts_glueC (X.𝓕.agrees_parO z.2 i)).2 ⟨x, h2, rfl⟩)))
      (by rintro _ ⟨f, rfl⟩; exact sp f.2) (Finset.mem_toList.2 (Finset.mem_univ i₀)) c1 c2 c3 c4 ⟨y₀, rfl⟩ (m := 1 / 4) (by norm_num) (fun (e : RawEnd X.B) _ he q hq hmq => by
        have hne : ¬ X.B.IsTrivialCyl e.pt := fun ht => by
          obtain ⟨i, hi⟩ := exists_cylPairs hB e ht
          exact hi.elim (he i (Finset.mem_toList.2 (Finset.mem_univ i))).1 (he i (Finset.mem_toList.2 (Finset.mem_univ i))).2
        rw [h𝔇h, lt_div_iff₀ hρ] at hmq
        have hqC : q ∈ offDiscs X.𝓕.𝔅 m := by
          refine ⟨fun ht => hne ?_, fun x hx => ?_⟩
          · obtain ⟨ζ, hζ, rfl⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 hq.1
            exact (BuildingData.isTrivialCyl_congr (connectedComponent_eq (disc_mem_component (𝔅 := X.𝓕.𝔅) e hζ.le))).2 ht
          · obtain ⟨ζ, hζ, rfl⟩ := hx
            have hζ1 : ‖ζ‖ < m := mem_ball_zero_iff.1 hζ
            have hx1 : (X.𝓕.𝔅.chart x.pt).symm ζ ∈ (discsAt X.𝓕.𝔅 RawEnd.pt g).D x := (mem_discsAt_iff RawEnd.pt_mem).2 ⟨ζ, hζ1.trans_le hm1, rfl⟩
            obtain rfl := hD0.disj x (mem_univ _) e (mem_univ _) _ hx1 hq.1
            rw [discsAt_h RawEnd.pt_mem (hζ1.le.trans hm1)] at hmq
            exact lt_asymm hmq (a10 x ζ (hζ1.trans_le (hmx x)))
        refine ⟨hdom ▸ a11 q hqC, fun hc => ?_⟩
        obtain ⟨q', e1, e2, e3⟩ := a12 q hqC
        change Θ₀ q ∈ connectedComponent (Θ₀ y₀.1) at hc
        rw [hΘr _ _ e3, hfr _ y₀.2] at hc
        exact e1 (hWt _ ((hWl _ e2).1 hc)))
    have e0 : Θ₀ (RawEnd.pt (B := X.B) (.inr y₀)) = X.pr z.2 y₀.1 := hfr _ y₀.2
    rw [e0] at d1 d4 d5 d6 d8
    refine ⟨φ, d1, d2, ⟨x', IsTrivialCyl_punct hty d3 d4, d5, d6⟩, DiscAt.mk_eq.2 ⟨1, one_ne_zero, d8 ?_⟩⟩
    change ∀ᶠ y in 𝓝 y₀.1, h.1 (Θ₀ y) = 1 * φ (Θ₀ y)
    filter_upwards [d7, hh₀] with y e1 e2
    have e3 : φ (Θ₀ y) = rawMap Γf D (rawPar S z) (.inr y₀) (X.𝓕.𝔅.free y₀.1 y₀.2 y) := by
      rw [e1, inv_inv]
      change (ρ : ℂ) * (g (.inr y₀) (X.𝓕.𝔅.chart y₀.1 y) / ρ) = _
      rw [mul_div_cancel₀ _ hρC, chart_free y₀.2]
    rw [e2, e3, one_mul]
  rcases hi₀ with e | e
  · exact main i₀.1.1 i₀.1.2 _ _ e.symm (hcy i₀) (Or.inl ⟨rfl, rfl⟩) (fun t => (a4 i₀ t).1.2.1) fun t => (a4 i₀ t).2.2.1
  · exact main i₀.1.2 i₀.1.1 _ _ e.symm (hcy i₀).symm (Or.inr ⟨rfl, rfl⟩) (fun t => (a4 i₀ t).2.2.1) fun t => (a4 i₀ t).1.2.1

/-- **The disc of a trivial cylinder, read in the disc of the chart.** At every free puncture `y₀` there is a function `E((τ, (a, v)), ζ)`, smooth in the parameters and holomorphic in `ζ`, such that for `z = (τ, p)` near `(τ₀, centre)`: if `[y₀]` lies on a trivial cylinder of the member `p`,
then the disc at `[y₀]` with the coordinate `ζ exp E` in the disc of the chart is the disc of the coordinate `w` of this cylinder. -/
theorem exists_cylDiscRead [CompactSpace Q] (hA : X.AreaNear) {G : ∀ c, (X.Y c).S → (X.𝓕.S.G c).𝔡.E × ℂ → ℂ} (hG : IsCylGerm X.𝓕 G) (hO : ∀ c, IsOpen (OΛ c))
    (hinv : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hgerm : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ x : RawEnd X.B, X.B.IsTrivialCyl x.pt → ∀ ζ : ℂ, ‖ζ‖ < r₁ → rawMap Γf D (rawPar S z) x ζ = ζ * Complex.exp (G x.pt.1 x.pt.2 ((rawPar S z x.pt.1).2, ζ))) (y₀ : FreePunct X.B) :
    ∃ Ec : (Λ × (X.𝓕.T.F y₀.1.1).Param) × ℂ → ℂ, IsHolFam Ec (τ₀, 0) ∧ ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), IsCoord (fun ζ => ζ * Complex.exp (Ec (splitPar X.𝓕 y₀.1.1 z, ζ))) ∧
      ∀ hp : z.2 ∈ X.O, (X.glued z.2 hp).data.IsTrivialCyl (X.pr z.2 y₀.1) → ∀ e : (∀ ζ : (surf X z.2).S, DiscAt (surf X z.2) ζ), Reads X z.2 y₀.2 e (fun ζ => ζ * Complex.exp (Ec (splitPar X.𝓕 y₀.1.1 z, ζ))) →
        IsCylDisc (X.glued z.2 hp) (X.pr z.2 y₀.1) (e (X.pr z.2 y₀.1)) := by
  obtain ⟨Ec, h1, h2⟩ := exists_endCoord (Γf := Γf) S hO y₀
  obtain ⟨r, hr, hr'⟩ : ∃ r > 0, ∀ c, r ≤ (S c).r := by
    have : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c, r ≤ (S c).r := eventually_all.2 fun c => nhdsWithin_le_nhds ((eventually_lt_nhds (S c).r_pos).mono fun _ a => a.le)
    obtain ⟨r, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨r, b, a⟩
  refine ⟨Ec, h1, ?_⟩
  filter_upwards [h2, eventually_isCylDisc S hA hG hO hinv hr₁ hgerm, exists_rawGluing (𝓕 := X.𝓕) S Γf Γf' X.v₀ hinv hr hr'] with z a1 a2 hz
  obtain ⟨-, Θ, -, hraw, -⟩ := hz
  refine ⟨a1.1, fun hp ht e he => ?_⟩
  have hΘ : IsRaw S z hp Θ := fun y q' h => h.eq S hraw
  obtain ⟨h, b1, b2⟩ := a1.2 hp Θ hΘ e he
  rw [b1]; exact a2 hp Θ hΘ y₀ ht h b2

end Perturbation

end SFT
