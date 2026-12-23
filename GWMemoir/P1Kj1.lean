import GWMemoir.P1Hi8

/-!
# Fibrewise inverses and cut-offs of families of maps of the sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 (pp. 66–68): the
charts `η ↦ exp_u η` at a smooth centre `u`.  Along a component of the domain the map
`z ↦ exp_{u(y)}(η)`, read in the fibre coordinate of another local addition, is a family
`F_y : S² → S²`, defined and smooth near the graph of a map `c`.

* **`p1kj_ift`**: the inverse function theorem on manifolds without boundary, with a smooth inverse
  on an open set;
* **`p1kj_fibInv`**: a family `F_y`, smooth near the graph of `c` and with injective derivative at
  `c(y)`, has a smooth fibrewise inverse near the graph of `y ↦ F_y(c(y))`;
* `p1kjR ε q`: a smooth map of `S²` which is the identity on the ball of radius `ε` at `q` and has
  its values in the ball of radius `3ε`;
* **`p1kj_ext`**: a family of maps of `S²`, defined on all of `S² × S²`, which agrees with `F` near
  the graph of `c` and is one map near each point of a finite set where `F` is.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. The inverse function theorem on a manifold -/

section Ift

variable {E H E' H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N]

/-- The chart at `x` with values in the model vector space. -/
def p1kjCh (x : M) : OpenPartialHomeomorph M E :=
  (chartAt H x).trans I.toHomeomorph.toOpenPartialHomeomorph

lemma p1kjCh_coe (x : M) : ⇑(p1kjCh I x) = extChartAt I x := by
  funext y; simp [p1kjCh, extChartAt, OpenPartialHomeomorph.extend]

lemma p1kjCh_symm (x : M) : ⇑(p1kjCh I x).symm = (extChartAt I x).symm := by
  funext y; simp [p1kjCh, extChartAt, OpenPartialHomeomorph.extend]

lemma p1kjCh_source (x : M) : (p1kjCh I x).source = (chartAt H x).source := by
  simp [p1kjCh]

lemma p1kjCh_smooth {x y : M} (hy : y ∈ (p1kjCh I x).source) :
    ContMDiffAt I 𝓘(ℝ, E) ∞ (p1kjCh I x) y := by
  rw [p1kjCh_coe]
  exact contMDiffAt_extChartAt' (by rwa [p1kjCh_source] at hy)

lemma p1kjCh_symm_smooth {x : M} {v : E} (hv : v ∈ (p1kjCh I x).target) :
    ContMDiffAt 𝓘(ℝ, E) I ∞ (p1kjCh I x).symm v := by
  have ht : (p1kjCh I x).target ⊆ (extChartAt I x).target := by
    intro w hw
    have h := (p1kjCh I x).map_target hw
    rw [p1kjCh_source, ← extChartAt_source I] at h
    have h2 := (extChartAt I x).map_source h
    rwa [← p1kjCh_coe, (p1kjCh I x).right_inv hw] at h2
  rw [p1kjCh_symm]
  exact ((contMDiffOn_extChartAt_symm x).mono ht).contMDiffAt ((p1kjCh I x).open_target.mem_nhds hv)

variable {I J}

/-- **The inverse function theorem on manifolds without boundary**, with a smooth inverse on an open
set. -/
theorem p1kj_ift {f : M → N} {D : Set M} (hD : IsOpen D) (hf : ∀ p ∈ D, ContMDiffAt I J ∞ f p)
    {x : M} (hx : x ∈ D) (L : E ≃L[ℝ] E')
    (hL : HasFDerivAt (fun v => extChartAt J (f x) (f ((extChartAt I x).symm v)))
      (L : E →L[ℝ] E') (extChartAt I x x)) :
    ∃ e : OpenPartialHomeomorph M N, x ∈ e.source ∧ e.source ⊆ D ∧ (∀ p ∈ e.source, e p = f p) ∧
      ∀ q ∈ e.target, ContMDiffAt J I ∞ e.symm q := by
  set φ := p1kjCh I x with hφ
  set ψ := p1kjCh J (f x) with hψ
  have hxφ : x ∈ φ.source := by rw [hφ, p1kjCh_source]; exact mem_chart_source H x
  have hxψ : f x ∈ ψ.source := by rw [hψ, p1kjCh_source]; exact mem_chart_source H' _
  have hfD : ContinuousOn f D := fun p hp => (hf p hp).continuousAt.continuousWithinAt
  set g : E → E' := fun v => ψ (f (φ.symm v)) with hg
  -- the open set where the chart expression is smooth
  set U₀ : Set M := D ∩ f ⁻¹' ψ.source with hU₀
  have hU₀o : IsOpen U₀ := hfD.isOpen_inter_preimage hD ψ.open_source
  set U : Set E := φ.target ∩ φ.symm ⁻¹' U₀ with hU
  have hUo : IsOpen U := φ.isOpen_inter_preimage_symm hU₀o
  have hgs : ∀ v ∈ U, ContDiffAt ℝ ∞ g v := fun v hv => by
    have h1 := p1kjCh_symm_smooth I (x := x) hv.1
    have h2 := (hf _ hv.2.1).comp v h1
    exact (ContMDiffAt.comp v (p1kjCh_smooth J hv.2.2) h2).contDiffAt
  set v₀ := φ x with hv₀
  have hv₀U : v₀ ∈ U := by
    refine ⟨φ.map_source hxφ, ?_⟩
    change φ.symm (φ x) ∈ U₀
    rw [φ.left_inv hxφ]; exact ⟨hx, hxψ⟩
  have hL' : HasFDerivAt g (L : E →L[ℝ] E') v₀ := by
    rw [hv₀, hg, hφ, hψ, p1kjCh_symm, p1kjCh_coe, p1kjCh_coe]; exact hL
  set G := (hgs v₀ hv₀U).toOpenPartialHomeomorph g hL' (by simp) with hG
  have hGc : ⇑G = g := (hgs v₀ hv₀U).toOpenPartialHomeomorph_coe hL' (by simp)
  have hGv : v₀ ∈ G.source := (hgs v₀ hv₀U).mem_toOpenPartialHomeomorph_source hL' (by simp)
  -- the points where the derivative is invertible
  have hcd : ContinuousOn (fderiv ℝ g) U := fun v hv =>
    ((hgs v hv).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  set U₁ : Set E := U ∩ fderiv ℝ g ⁻¹' range ((↑) : (E ≃L[ℝ] E') → E →L[ℝ] E') with hU₁
  have hU₁o : IsOpen U₁ := hcd.isOpen_inter_preimage hUo ContinuousLinearEquiv.isOpen
  have hv₀₁ : v₀ ∈ U₁ := ⟨hv₀U, L, hL'.fderiv.symm⟩
  set G₁ := G.restrOpen U₁ hU₁o with hG₁
  have hG₁c : ⇑G₁ = g := by rw [hG₁]; exact hGc
  have hG₁s : G₁.source = G.source ∩ U₁ := rfl
  set e := (φ.trans G₁).trans ψ.symm with he
  have hes : ∀ p ∈ e.source, p ∈ φ.source ∧ φ p ∈ U₁ ∧ e p = f p := fun p hp => by
    simp only [he, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at hp
    obtain ⟨⟨h1, h2⟩, -⟩ := hp
    have h2' : φ p ∈ U₁ := h2.2
    refine ⟨h1, h2', ?_⟩
    change ψ.symm (G₁ (φ p)) = f p
    have h3 : f (φ.symm (φ p)) ∈ ψ.source := h2'.1.2.2
    rw [hG₁c]
    change ψ.symm (ψ (f (φ.symm (φ p)))) = _
    rw [ψ.left_inv h3, φ.left_inv h1]
  refine ⟨e, ?_, fun p hp => ?_, fun p hp => (hes p hp).2.2, fun q hq => ?_⟩
  · simp only [he, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    refine ⟨⟨hxφ, hGv, hv₀₁⟩, ?_⟩
    change G₁ (φ x) ∈ ψ.target
    rw [hG₁c]
    change ψ (f (φ.symm (φ x))) ∈ ψ.target
    rw [φ.left_inv hxφ]; exact ψ.map_source hxψ
  · obtain ⟨h1, h2, -⟩ := hes p hp
    have h3 : φ.symm (φ p) ∈ D := h2.1.2.1
    rwa [φ.left_inv h1] at h3
  · have hq' := hq
    simp only [he, OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage] at hq'
    obtain ⟨h1, h2, h3⟩ := hq'
    have h1' : q ∈ ψ.source := h1
    have h2' : ψ q ∈ G₁.target := h2
    have h3' : G₁.symm (ψ q) ∈ φ.target := h3
    have h4 : G₁.symm (ψ q) ∈ U₁ := (G₁.map_target h2').2
    obtain ⟨L', hL'⟩ := h4.2
    have h5 : HasFDerivAt G₁ (L' : E →L[ℝ] E') (G₁.symm (ψ q)) := by
      rw [hG₁c, hL']
      exact ((hgs _ h4.1).differentiableAt (by simp)).hasFDerivAt
    have h6 : ContDiffAt ℝ ∞ G₁.symm (ψ q) :=
      G₁.contDiffAt_symm h2' h5 (by rw [hG₁c]; exact hgs _ h4.1)
    have h7 : ContMDiffAt J 𝓘(ℝ, E) ∞ (fun q => G₁.symm (ψ q)) q :=
      h6.contMDiffAt.comp q (p1kjCh_smooth J h1')
    exact ContMDiffAt.comp (g := φ.symm) q (p1kjCh_symm_smooth I h3') h7

end Ift

/-! ## 2. Fibrewise inverses -/

section Fib

local notation "𝐈" => 𝓘(ℝ, E2)

/-- The local statement at one point of the graph. -/
lemma p1kj_fib_loc {F : S2 → S2 → S2} {D : Set (S2 × S2)} (hD : IsOpen D)
    (hF : ∀ p ∈ D, ContMDiffAt (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => F p.1 p.2) p) {y z : S2}
    (hy : (y, z) ∈ D) (hi : Injective (mfderiv 𝐈 𝐈 (F y) z)) :
    ∃ e : OpenPartialHomeomorph (S2 × S2) (S2 × S2), (y, z) ∈ e.source ∧ e.source ⊆ D ∧
      (∀ p ∈ e.source, e p = (p.1, F p.1 p.2)) ∧
      ∀ q ∈ e.target, ContMDiffAt (𝐈.prod 𝐈) (𝐈.prod 𝐈) ∞ e.symm q := by
  set f : S2 × S2 → S2 × S2 := fun p => (p.1, F p.1 p.2) with hf
  have hfs : ∀ p ∈ D, ContMDiffAt (𝐈.prod 𝐈) (𝐈.prod 𝐈) ∞ f p := fun p hp =>
    contMDiffAt_fst.prodMk (hF p hp)
  set g : E2 × E2 → E2 := fun v => extChartAt 𝐈 (F y z)
    (F ((extChartAt 𝐈 y).symm v.1) ((extChartAt 𝐈 z).symm v.2)) with hg
  set v₀ : E2 × E2 := (extChartAt 𝐈 y y, extChartAt 𝐈 z z) with hv₀
  have hgs : ContDiffAt ℝ ∞ g v₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, E2 × E2) (𝐈.prod 𝐈) ∞ (fun v : E2 × E2 =>
        ((extChartAt 𝐈 y).symm v.1, (extChartAt 𝐈 z).symm v.2)) v₀ := by
      refine ContMDiffAt.prodMk ?_ ?_
      · exact ContMDiffAt.comp (g := (extChartAt 𝐈 y).symm) v₀
          ((contMDiffOn_extChartAt_symm y).contMDiffAt (extChartAt_target_mem_nhds (I := 𝐈) y))
          contDiffAt_fst.contMDiffAt
      · exact ContMDiffAt.comp (g := (extChartAt 𝐈 z).symm) v₀
          ((contMDiffOn_extChartAt_symm z).contMDiffAt (extChartAt_target_mem_nhds (I := 𝐈) z))
          contDiffAt_snd.contMDiffAt
    have e1 : (extChartAt 𝐈 y).symm (extChartAt 𝐈 y y) = y := extChartAt_to_inv y
    have e2 : (extChartAt 𝐈 z).symm (extChartAt 𝐈 z z) = z := extChartAt_to_inv z
    have h2 : ContMDiffAt 𝓘(ℝ, E2 × E2) 𝐈 ∞ (fun v : E2 × E2 =>
        F ((extChartAt 𝐈 y).symm v.1) ((extChartAt 𝐈 z).symm v.2)) v₀ :=
      ContMDiffAt.comp (g := fun p : S2 × S2 => F p.1 p.2) v₀ (by
        rw [e1, e2]; exact hF _ hy) h1
    have h3 : ContMDiffAt 𝐈 𝐈 ∞ (extChartAt 𝐈 (F y z))
        (F ((extChartAt 𝐈 y).symm v₀.1) ((extChartAt 𝐈 z).symm v₀.2)) := by
      change ContMDiffAt _ _ _ _ (F ((extChartAt 𝐈 y).symm (extChartAt 𝐈 y y))
        ((extChartAt 𝐈 z).symm (extChartAt 𝐈 z z)))
      rw [e1, e2]; exact contMDiffAt_extChartAt
    exact (h3.comp v₀ h2).contDiffAt
  have hgd := (hgs.differentiableAt (by simp)).hasFDerivAt
  set A := fderiv ℝ g v₀ with hA
  have hzz : z ∈ (chartAt E2 z).source := mem_chart_source E2 z
  have hFz : MDifferentiableAt 𝐈 𝐈 (F y) z :=
    ((hF _ hy).comp z (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  -- the derivative in the second variable
  have hA2 : ∀ w, A (0, w) = mfderiv 𝐈 𝐈 (F y) z w := fun w => by
    have h1 : HasFDerivAt (fun w : E2 => g (extChartAt 𝐈 y y, w))
        (A.comp (ContinuousLinearMap.inr ℝ E2 E2)) (extChartAt 𝐈 z z) :=
      HasFDerivAt.comp (g := g) (f := fun w : E2 => (extChartAt 𝐈 y y, w)) _ hgd
        (hasFDerivAt_prodMk_right _ _)
    have h2 : (fun w : E2 => g (extChartAt 𝐈 y y, w)) = writtenInExtChartAt 𝐈 𝐈 z (F y) := by
      funext w
      simp only [hg, writtenInExtChartAt, comp_apply]
      rw [extChartAt_to_inv]
    rw [h2] at h1
    have h3 : mfderiv 𝐈 𝐈 (F y) z = A.comp (ContinuousLinearMap.inr ℝ E2 E2) := by
      rw [hFz.mfderiv]
      simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ]
      exact h1.fderiv
    rw [h3]; rfl
  set B : E2 × E2 →L[ℝ] E2 × E2 := (ContinuousLinearMap.fst ℝ E2 E2).prod A with hB
  have hBi : Injective B := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have h1 : a = 0 := congrArg Prod.fst hab
    subst h1
    have h2 : A (0, b) = 0 := congrArg Prod.snd hab
    rw [hA2] at h2
    exact Prod.ext rfl (hi (h2.trans (map_zero _).symm))
  set L : (E2 × E2) ≃L[ℝ] (E2 × E2) :=
    (LinearEquiv.ofInjectiveEndo (B : E2 × E2 →ₗ[ℝ] E2 × E2) hBi).toContinuousLinearEquiv with hLd
  have hLc : (L : E2 × E2 →L[ℝ] E2 × E2) = B := by ext v <;> rfl
  refine p1kj_ift (I := 𝐈.prod 𝐈) (J := 𝐈.prod 𝐈) hD hfs hy L ?_
  rw [hLc]
  have h4 : HasFDerivAt (fun v : E2 × E2 => (v.1, g v)) B v₀ := hasFDerivAt_fst.prodMk hgd
  refine h4.congr_of_eventuallyEq ?_
  have h5 : ∀ᶠ v : E2 × E2 in 𝓝 v₀, v.1 ∈ (extChartAt 𝐈 y).target :=
    continuousAt_fst.eventually (extChartAt_target_mem_nhds (I := 𝐈) y)
  filter_upwards [h5] with v hv
  refine Prod.ext ?_ ?_
  · change extChartAt 𝐈 y ((extChartAt 𝐈 y).symm v.1) = v.1
    exact (extChartAt 𝐈 y).right_inv hv
  · rfl

/-- **The fibrewise inverse** of a family of maps near the graph of `c`. -/
theorem p1kj_fibInv {F : S2 → S2 → S2} {c : S2 → S2} (hc : Continuous c) {D : Set (S2 × S2)}
    (hD : IsOpen D) (hcD : ∀ y, (y, c y) ∈ D)
    (hF : ∀ p ∈ D, ContMDiffAt (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => F p.1 p.2) p)
    (hi : ∀ y, Injective (mfderiv 𝐈 𝐈 (F y) (c y))) :
    ∃ (A B : Set (S2 × S2)) (N : S2 → S2 → S2), IsOpen A ∧ IsOpen B ∧ A ⊆ D ∧
      (∀ y, (y, c y) ∈ A) ∧ (∀ y z, (y, z) ∈ A → (y, F y z) ∈ B ∧ N y (F y z) = z) ∧
      (∀ y w, (y, w) ∈ B → (y, N y w) ∈ A ∧ F y (N y w) = w) ∧
      ∀ p ∈ B, ContMDiffAt (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => N p.1 p.2) p := by
  set f : S2 × S2 → S2 × S2 := fun p => (p.1, F p.1 p.2) with hf
  have hfc : ∀ p ∈ D, ContinuousAt f p := fun p hp =>
    continuousAt_fst.prodMk (hF p hp).continuousAt
  choose e he heD hef hes using fun y => p1kj_fib_loc hD hF (hcD y) (hi y)
  have hK : IsCompact (range fun y => (y, c y)) := isCompact_range (continuous_id.prodMk hc)
  have hinj : InjOn f (range fun y => (y, c y)) := by
    rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ h
    have : y = y' := congrArg Prod.fst h
    rw [this]
  obtain ⟨t, ht, hKt, hti⟩ := hinj.exists_isOpen_superset hK
    (by rintro _ ⟨y, rfl⟩; exact hfc _ (hcD y))
    (by
      rintro _ ⟨y, rfl⟩
      exact ⟨(e y).source, (e y).open_source.mem_nhds (he y), fun p hp p' hp' h =>
        (e y).injOn hp hp' (by rw [hef y p hp, hef y p' hp']; exact h)⟩)
  set A : Set (S2 × S2) := t ∩ ⋃ y, (e y).source with hA
  have hAo : IsOpen A := ht.inter (isOpen_iUnion fun y => (e y).open_source)
  have hAi : InjOn f A := hti.mono inter_subset_left
  -- the image is open and the inverse is smooth
  have key : ∀ a ∈ A, ∀ᶠ q in 𝓝 (f a), ∃ y, a ∈ (e y).source ∧ q ∈ (e y).target ∧
      (e y).symm q ∈ A ∧ f ((e y).symm q) = q := fun a ha => by
    obtain ⟨y, hy⟩ := mem_iUnion.1 ha.2
    have h1 : f a = e y a := (hef y a hy).symm
    have h2 : f a ∈ (e y).target := h1 ▸ (e y).map_source hy
    have h3 : (e y).symm (f a) = a := by rw [h1]; exact (e y).left_inv hy
    have h4 : ContinuousAt (e y).symm (f a) := (e y).continuousAt_symm h2
    filter_upwards [(e y).open_target.mem_nhds h2,
      h4.eventually (hAo.mem_nhds (by rw [h3]; exact ha))] with q hq hq'
    exact ⟨y, hy, hq, hq', by
      have := hef y _ ((e y).map_target hq)
      rw [(e y).right_inv hq] at this; exact this.symm⟩
  set B : Set (S2 × S2) := f '' A with hB
  have hBo : IsOpen B := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨a, ha, rfl⟩
    filter_upwards [key a ha] with q hq
    obtain ⟨y, -, -, h1, h2⟩ := hq
    exact ⟨_, h1, h2⟩)
  set N : S2 → S2 → S2 := fun y w => (invFunOn f A (y, w)).2 with hN
  have hinvA : ∀ q ∈ B, invFunOn f A q ∈ A := fun q hq => invFunOn_mem hq
  have hinvf : ∀ q ∈ B, f (invFunOn f A q) = q := fun q hq => invFunOn_eq hq
  have hinv1 : ∀ q ∈ B, (invFunOn f A q) = (q.1, N q.1 q.2) := fun q hq =>
    Prod.ext (by have h := congrArg Prod.fst (hinvf q hq); exact h) rfl
  refine ⟨A, B, N, hAo, hBo, ?_, fun y => ⟨hKt (mem_range_self y), mem_iUnion.2 ⟨y, he y⟩⟩, fun y z hz => ?_,
    fun y w hw => ?_, ?_⟩
  · rintro a ⟨-, ha⟩
    obtain ⟨y, hy⟩ := mem_iUnion.1 ha
    exact heD y hy
  · refine ⟨⟨_, hz, rfl⟩, ?_⟩
    exact congrArg Prod.snd (hAi.leftInvOn_invFunOn hz)
  · have h1 := hinvA _ hw
    have h2 := hinvf _ hw
    rw [hinv1 _ hw] at h1 h2
    exact ⟨h1, congrArg Prod.snd h2⟩
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨y, hy⟩ := mem_iUnion.1 ha.2
    have h1 : f a = e y a := (hef y a hy).symm
    have h2 : f a ∈ (e y).target := h1 ▸ (e y).map_source hy
    have h3 : (e y).symm (f a) = a := by rw [h1]; exact (e y).left_inv hy
    have h4 : ContinuousAt (e y).symm (f a) := (e y).continuousAt_symm h2
    refine (contMDiffAt_snd.comp _ (hes y _ h2)).congr_of_eventuallyEq ?_
    filter_upwards [(e y).open_target.mem_nhds h2,
      h4.eventually (hAo.mem_nhds (by rw [h3]; exact ha))] with q hq hq'
    have h5 : f ((e y).symm q) = q := by
      have := hef y _ ((e y).map_target hq)
      rw [(e y).right_inv hq] at this; exact this.symm
    have hqB : q ∈ B := ⟨_, hq', h5⟩
    have h6 : invFunOn f A q = (e y).symm q :=
      hAi (hinvA q hqB) hq' ((hinvf q hqB).trans h5.symm)
    change (invFunOn f A (q.1, q.2)).2 = _
    rw [Prod.mk.eta, h6]; rfl

end Fib

/-! ## 3. Cut-offs -/

section Cut

local notation "𝐈" => 𝓘(ℝ, E2)

/-- The vector `χ(|w - q|²/ε²)(w - q)`. -/
def p1kjV (ε : ℝ) (q w : E3) : E3 := Real.smoothTransition (2 - ‖w - q‖ ^ 2 / ε ^ 2) • (w - q)

/-- **The cut-off map** at `q`: the identity for `|w - q| ≤ ε`, constant for `|w - q|² ≥ 2ε²`. -/
def p1kjR (ε : ℝ) (q w : S2) : S2 := retr ((q : E3) + p1kjV ε q w)

lemma p1kjR_of_le {ε : ℝ} (hε : 0 < ε) {q w : S2} (h : dist w q ≤ ε) : p1kjR ε q w = w := by
  have h1 : ‖(w : E3) - q‖ ≤ ε := by rw [← dist_eq_norm]; exact h
  have h2 : ‖(w : E3) - q‖ ^ 2 / ε ^ 2 ≤ 1 :=
    (div_le_one (by positivity)).2 (pow_le_pow_left₀ (norm_nonneg _) h1 2)
  rw [p1kjR, p1kjV, Real.smoothTransition.one_of_one_le (by linarith), one_smul,
    add_sub_cancel, retr_coe]

lemma p1kjV_norm {ε : ℝ} (hε : 0 < ε) (q w : E3) : ‖p1kjV ε q w‖ ≤ 3 / 2 * ε := by
  rw [p1kjV, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  rcases le_or_gt ‖w - q‖ (3 / 2 * ε) with h | h
  · exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans h
  · have h2 : 2 ≤ ‖w - q‖ ^ 2 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [norm_nonneg (w - q)]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    positivity

lemma p1kj_retr_dist (q : S2) {h : E3} (hh : ‖h‖ < 1) :
    dist (retr ((q : E3) + h)) q ≤ 2 * ‖h‖ ∧ (q : E3) + h ≠ 0 := by
  have hq : ‖(q : E3)‖ = 1 := norm_eq_of_mem_sphere q
  have hn : 1 - ‖h‖ ≤ ‖(q : E3) + h‖ := by
    have := norm_sub_norm_le (q : E3) (-h)
    rw [norm_neg, sub_neg_eq_add, hq] at this; linarith
  have hn' : ‖(q : E3) + h‖ ≤ 1 + ‖h‖ := (norm_add_le _ _).trans (by rw [hq])
  have h0 : 0 < ‖(q : E3) + h‖ := by linarith
  have hne : (q : E3) + h ≠ 0 := norm_pos_iff.1 h0
  refine ⟨?_, hne⟩
  have e1 : ((retr ((q : E3) + h) : S2) : E3) = ‖(q : E3) + h‖⁻¹ • ((q : E3) + h) := by
    rw [retr, dif_pos hne]; rfl
  change dist ((retr ((q : E3) + h) : S2) : E3) q ≤ _
  rw [dist_eq_norm, e1]
  have e2 : ‖(q : E3) + h‖⁻¹ • ((q : E3) + h) - q =
      (‖(q : E3) + h‖⁻¹ • ((q : E3) + h) - ((q : E3) + h)) + h := by abel
  have e3 : ‖‖(q : E3) + h‖⁻¹ • ((q : E3) + h) - ((q : E3) + h)‖ = |1 - ‖(q : E3) + h‖| := by
    have : ‖(q : E3) + h‖⁻¹ • ((q : E3) + h) - ((q : E3) + h) =
        (‖(q : E3) + h‖⁻¹ - 1) • ((q : E3) + h) := by rw [sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, ← abs_of_pos h0, ← abs_mul, abs_of_pos h0, sub_mul,
      inv_mul_cancel₀ h0.ne', one_mul]
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  rw [e3]
  have : |1 - ‖(q : E3) + h‖| ≤ ‖h‖ := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

lemma p1kjR_dist {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (q w : S2) :
    dist (p1kjR ε q w) q ≤ 3 * ε := by
  have h := p1kjV_norm hε (q : E3) w
  exact ((p1kj_retr_dist q (by linarith)).1).trans (by linarith)

/-- **The cut-off map is smooth in the centre and in the point.** -/
lemma p1kjR_smooth {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ fun p : S2 × S2 => p1kjR ε p.1 p.2 := fun p => by
  have hv : ContDiff ℝ ∞ fun r : E3 × E3 => r.1 + p1kjV ε r.1 r.2 := by
    have h1 : ContDiff ℝ ∞ fun r : E3 × E3 => r.2 - r.1 := contDiff_snd.sub contDiff_fst
    exact contDiff_fst.add ((Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((h1.norm_sq ℝ).div_const _))).smul h1)
  have h1 : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3) ∞ (fun p : S2 × S2 => (p.1 : E3)) p :=
    (contMDiff_coe_sphere (m := ∞) (n := 2) p.1).comp p contMDiffAt_fst
  have h2 : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3) ∞ (fun p : S2 × S2 => (p.2 : E3)) p :=
    (contMDiff_coe_sphere (m := ∞) (n := 2) p.2).comp p contMDiffAt_snd
  have h3 : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3) ∞
      (fun p : S2 × S2 => (p.1 : E3) + p1kjV ε p.1 p.2) p :=
    ContMDiffAt.comp (g := fun r : E3 × E3 => r.1 + p1kjV ε r.1 r.2)
      (f := fun p : S2 × S2 => ((p.1 : E3), (p.2 : E3))) p hv.contDiffAt.contMDiffAt
      (h1.prodMk_space h2)
  have hne := (p1kj_retr_dist p.1 (h := p1kjV ε p.1 p.2) (by
    have := p1kjV_norm hε (p.1 : E3) p.2; linarith)).2
  have hr : ContMDiffAt 𝓘(ℝ, E3) 𝐈 ∞ retr ((p.1 : E3) + p1kjV ε p.1 p.2) := by
    have : ContMDiffAt 𝓘(ℝ, E3) 𝐈 ∞ (fun y : U0 => retr y) ⟨_, hne⟩ := by
      refine (contMDiff_retrU ⟨_, hne⟩).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      change retr y = retrU y
      have hy : (y : E3) ≠ 0 := y.2
      rw [retr, dif_pos hy]
    exact contMDiffAt_subtype_iff.1 this
  exact hr.comp p h3

/-- A neighbourhood of the graph of a continuous map contains a uniform one. -/
lemma p1kj_unif {c : S2 → S2} (hc : Continuous c) {D : Set (S2 × S2)} (hD : IsOpen D)
    (hcD : ∀ y, (y, c y) ∈ D) : ∃ ε > 0, ∀ y w, dist w (c y) < ε → (y, w) ∈ D := by
  have hK : IsCompact (range fun y => (y, c y)) := isCompact_range (continuous_id.prodMk hc)
  obtain ⟨ε, hε, h⟩ := hK.exists_thickening_subset_open hD (by rintro _ ⟨y, rfl⟩; exact hcD y)
  refine ⟨ε, hε, fun y w hw => h (mem_thickening_iff.2 ⟨_, ⟨y, rfl⟩, ?_⟩)⟩
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hw

/-- **The extension of a family of maps** which is given near the graph of `c`: it agrees with the
family near the graph and is one map near each point `p ∈ P` where the family is. -/
theorem p1kj_ext {F : S2 → S2 → S2} {c : S2 → S2} (hc : Continuous c) {D : Set (S2 × S2)}
    (hD : IsOpen D) (hcD : ∀ y, (y, c y) ∈ D)
    (hF : ∀ p ∈ D, ContMDiffAt (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => F p.1 p.2) p) (P : Finset S2)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hnear : ∀ p ∈ P, ∀ᶠ y in 𝓝 p, ∀ w, dist w (c p) < ρ → F y w = F p w) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ G : S2 → S2 → S2,
      ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => G p.1 p.2) ∧
      (∀ y w, dist w (c y) < ε / 2 → G y w = F y w) ∧
      ∀ p ∈ P, ∀ᶠ y in 𝓝 p, ∀ w, G y w = F p (p1kjR ε (c p) w) := by
  obtain ⟨ε₁, hε₁, hu⟩ := p1kj_unif hc hD hcD
  refine ⟨min (1 / 4) (min (ε₁ / 4) (ρ / 4)), by positivity, fun ε hε hle => ?_⟩
  have hl1 : ε ≤ 1 / 4 := hle.trans (min_le_left _ _)
  have hl2 : ε ≤ ε₁ / 4 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hl3 : ε ≤ ρ / 4 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨c', hc's, hc'd, hc'P⟩ := p1hi_approx_germs hc P (fun p _ => c p)
    (fun p _ => contMDiff_const) (fun p _ => rfl) (half_pos hε)
  have hd : ∀ y w, dist (p1kjR ε (c' y) w) (c y) < ε₁ := fun y w => by
    have h1 := p1kjR_dist hε (by linarith) (c' y) w
    have h2 := dist_triangle (p1kjR ε (c' y) w) (c' y) (c y)
    have h3 := hc'd y
    linarith
  refine ⟨fun y w => F y (p1kjR ε (c' y) w), fun p => ?_, fun y w hw => ?_, fun p hp => ?_⟩
  · have h1 : ContMDiffAt (𝐈.prod 𝐈) 𝐈 ∞ (fun p : S2 × S2 => p1kjR ε (c' p.1) p.2) p :=
      ContMDiffAt.comp (g := fun p : S2 × S2 => p1kjR ε p.1 p.2)
        (f := fun p : S2 × S2 => (c' p.1, p.2)) p (p1kjR_smooth hε (by linarith) _)
        (((hc's p.1).comp p contMDiffAt_fst).prodMk contMDiffAt_snd)
    exact ContMDiffAt.comp (g := fun p : S2 × S2 => F p.1 p.2)
      (f := fun p : S2 × S2 => (p.1, p1kjR ε (c' p.1) p.2)) p (hF _ (hu _ _ (hd p.1 p.2)))
      (contMDiffAt_fst.prodMk h1)
  · have h1 := dist_triangle w (c y) (c' y)
    have h2 := hc'd y
    rw [dist_comm] at h2
    change F y (p1kjR ε (c' y) w) = F y w
    rw [p1kjR_of_le hε (by linarith)]
  · filter_upwards [hc'P p hp, hnear p hp] with y hy hy' w
    rw [hy]
    exact hy' _ (by have := p1kjR_dist hε (by linarith) (c p) w; linarith)

end Cut

end GWMemoir
