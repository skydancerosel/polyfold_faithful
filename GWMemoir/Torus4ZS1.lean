import GWMemoir.Torus4ZC4

/-!
# `ev = (ev₁, γ)` on `Z_{0,4}(T^{2n})`: the pairing into `T^{2n} × S²`, and `ev₁` on the smooth
chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: the
evaluation maps `ev_i(S, j, M, D, u) = u(z_i)` and the map to the Deligne–Mumford space are
sc-smooth), read through the 2021 book, Definition 16.1.8 (sc-smooth maps between polyfolds
through the uniformizers), for `Z = Z_{0,4}(T^{2n})` and the target
`T^{2n} × M̄_{0,4} = T^{2n} × S²`.

* `zsProdOp`: the identification `const F₁ ⊕ const F₂ = const (F₁ × F₂)` as an sc-operator.
* **`zs_isScSmoothMap_pair`**: two sc-smooth maps into finite-dimensional manifolds `M₁`,
  `M₂` pair to an sc-smooth map into the manifold `M₁ × M₂` (in the product chart the pair of
  the two representatives, `IsScSmooth.scPair`).
* `zsEvE`, **`zsEvE_isScSmoothMap`**: on `E₀`, `x ↦ π ξ_x(e₀)` is sc-smooth into `T^{2n}` (in the
  chart of `T^{2n}` at the image of `x₀` it is the affine map `x ↦ ξ_x(e₀) + c`);
  `zsEvX`, **`zsEvX_isScSmoothMap`** on `E₀ / Λ'`.
* **`zs_ev1_sm_isScSmoothMap`**: on the smooth chart `Λ₀ × E₀ / Λ'` of `Z_{0,4}(T^{2n})`,
  `(κ, [ξ]) ↦ ev₁ = π ξ(e₀)` is sc-smooth (`e₀` is the first marked point of `S(κ)`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold

/-! ## 1. Pairing into a product of manifolds -/

section Pair

universe u v

/-- **`const F₁ ⊕ const F₂ = const (F₁ × F₂)`** as an sc-operator (the identity on every level). -/
def zsProdOp (F₁ F₂ : Type) [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂] :
    ScOperator ((ScBanach.const F₁).prod (ScBanach.const F₂)) (ScBanach.const (F₁ × F₂)) where
  lvl _ := ContinuousLinearMap.id ℝ (F₁ × F₂)
  incl_comm _ _ := rfl

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}
variable {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {H₁ H₂ : Type} [TopologicalSpace H₁] [TopologicalSpace H₂]
  {I₁ : ModelWithCorners ℝ F₁ H₁} {I₂ : ModelWithCorners ℝ F₂ H₂} [I₁.Boundaryless]
  [I₂.Boundaryless]
  {M₁ M₂ : Type} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
  [ParacompactSpace M₁] [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  [T2Space M₂] [ParacompactSpace M₂]
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] (h : Y ≃ₜ M₁ × M₂)

/-- **The pairing of sc-smooth maps into manifolds is sc-smooth into the product manifold**: in
the product chart `c₁ × c₂` of `M₁ × M₂` the representative is the pair of the representatives
in `c₁` and `c₂` (`IsScSmooth.scPair`), read in `const (F₁ × F₂)` through `zsProdOp`. -/
theorem zs_isScSmoothMap_pair {f : X → M₁} {g : X → M₂}
    (hf : P.IsScSmoothMap (manifoldMPolyfold I₁ M₁ (Homeomorph.refl M₁)) f)
    (hg : P.IsScSmoothMap (manifoldMPolyfold I₂ M₂ (Homeomorph.refl M₂)) g)
    {F : X → Y} (hF : ∀ x, h (F x) = (f x, g x)) :
    P.IsScSmoothMap (manifoldMPolyfold (I₁.prod I₂) (M₁ × M₂) h) F := by
  have hfc : Continuous f := continuousOn_univ.1 hf.continuousOn
  have hgc : Continuous g := continuousOn_univ.1 hg.continuousOn
  have hFe : F = h.symm ∘ fun x => (f x, g x) := funext fun x => by
    rw [Function.comp_apply, ← hF, h.symm_apply_apply]
  have hFc : Continuous F := by
    rw [hFe]; exact h.symm.continuous.comp (hfc.prodMk hgc)
  refine MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ hFc.continuousOn fun x _ => ?_
  obtain ⟨φ, hφ, hx⟩ := P.exists_isChart_mem_source x
  set c₁ := chartAt H₁ (f x)
  set c₂ := chartAt H₂ (g x)
  set ψ₁ := manifoldChart I₁ (Homeomorph.refl M₁) c₁
  set ψ₂ := manifoldChart I₂ (Homeomorph.refl M₂) c₂
  set ψ := manifoldChart (I₁.prod I₂) h (chartAt (ModelProd H₁ H₂) (h (F x)))
  have hψc : chartAt (ModelProd H₁ H₂) (h (F x)) = c₁.prod c₂ := by
    rw [hF]; rfl
  set V : Set X := φ.source ∩ f ⁻¹' c₁.source ∩ g ⁻¹' c₂.source
  have hVo : IsOpen V :=
    (φ.isOpen_source.inter (c₁.open_source.preimage hfc)).inter (c₂.open_source.preimage hgc)
  have hxV : x ∈ V := ⟨⟨hx, mem_chart_source H₁ (f x)⟩, mem_chart_source H₂ (g x)⟩
  have hVφ : V ⊆ univ ∩ φ.source := fun y hy => ⟨trivial, hy.1.1⟩
  have h₁ := hf.smooth φ ψ₁ hφ (isChart_manifoldChart_chartAt _ (f x)) V hVo hVφ
    fun y hy => hy.1.2
  have h₂ := hg.smooth φ ψ₂ hφ (isChart_manifoldChart_chartAt _ (g x)) V hVo hVφ
    fun y hy => hy.2
  have hsrc : ∀ y ∈ V, F y ∈ ψ.source := fun y hy => by
    change h (F y) ∈ (chartAt (ModelProd H₁ H₂) (h (F x))).source
    rw [hψc, hF]
    exact ⟨hy.1.2, hy.2⟩
  have key : ψ ∘ F ∘ φ.symm = zsProdOp F₁ F₂ 0 ∘ scPair (ψ₁ ∘ f ∘ φ.symm) (ψ₂ ∘ g ∘ φ.symm) := by
    funext z
    change (chartAt (ModelProd H₁ H₂) (h (F x))).extend (I₁.prod I₂) (h (F (φ.symm z))) =
      (c₁.extend I₁ (f (φ.symm z)), c₂.extend I₂ (g (φ.symm z)))
    rw [hψc, OpenPartialHomeomorph.extend_prod, hF]
    rfl
  refine ⟨φ, ψ, V, hφ, isChart_manifoldChart_chartAt _ _, hVo, hxV, hVφ, hsrc, ?_⟩
  refine ⟨?_, fun R hR => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    change ψ (F (φ.symm (φ y))) ∈ ψ.model.O
    rw [φ.symm_apply_apply hy.1.1]
    exact ψ.mapsTo_model _ (hsrc y hy)
  · rw [key]
    have hp := IsScSmooth.scPair R.isScDomain (h₁.comp_isScSmooth R hR) (h₂.comp_isScSmooth R hR)
    have hop : IsScSmooth (univ : Set (((ScBanach.const F₁).prod (ScBanach.const F₂)) 0))
        (zsProdOp F₁ F₂ 0) := (zsProdOp F₁ F₂).isScSmooth (isScDomain_univ _)
    have hc := IsScSmooth.comp R.isScDomain (isScDomain_univ _) hop hp (mapsTo_univ _ _)
    exact hc

end Pair

/-! ## 2. `ev₁` on the smooth chart -/

section EvSm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) [CompactSpace (TorusQ L)]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- **`T^{2n}` as a finite-dimensional M-polyfold.** -/
abbrev zsTPoly : MPolyfold (TorusQ L) := manifoldMPolyfold 𝓘(ℝ, E) (TorusQ L) (Homeomorph.refl _)

/-- **`ev₁` on `E₀`**: `x ↦ π ξ_x(e₀)`, `e₀` the first marked point. -/
def zsEvE (a : TorusE A δ h0 hmono) : TorusQ L := torusPi L (torusEta a.down.1 (pt 0))

/-- **`ev₁` is sc-smooth on `E₀`** (into `T^{2n}`, constant sc-structure): near `x₀` it reads the
affine map `x ↦ ξ_x(e₀) + c` in the chart of `T^{2n}` at its image (2021 Corollary 1.2.5). -/
theorem zsEvE_isScSmoothMap :
    (torusEPoly A δ h0 hmono).IsScSmoothMap (zsTPoly L) (zsEvE L A δ h0 hmono) := by
  set T : (secSc A δ h0 hmono) 0 →L[ℝ] E := etaEv A δ h0 hmono (pt 0) with hTdef
  have hval : Continuous fun a : TorusE A δ h0 hmono => a.down.1 :=
    continuous_subtype_val.comp continuous_uliftDown
  have hcont : Continuous (zsEvE L A δ h0 hmono) :=
    (torus_continuous_pi L).comp (T.continuous.comp hval)
  refine MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ hcont.continuousOn fun a₀ _ => ?_
  set w₀ : (secSc A δ h0 hmono) 0 := a₀.down.1 with hw₀
  set S : Set ((secSc A δ h0 hmono) 0) := {w | ‖T w - T w₀‖ < 1 / 4} with hSdef
  have hSo : IsOpen S :=
    isOpen_lt (continuous_norm.comp (T.continuous.sub continuous_const)) continuous_const
  set V : Set (TorusE A δ h0 hmono) := {a | a.down.1 ∈ S} with hVdef
  have hVo : IsOpen V := hSo.preimage hval
  set φ := saURetractChart (isScRetract_univ (secSc A δ h0 hmono)) ⟨0, trivial⟩ with hφ
  set ψ := manifoldChart 𝓘(ℝ, E) (Homeomorph.refl (TorusQ L))
    (chartAt E (zsEvE L A δ h0 hmono a₀)) with hψ
  have hnear : ∀ a ∈ V, zsEvE L A δ h0 hmono a ∈ (chartAt E (zsEvE L A δ h0 hmono a₀)).source ∧
      ψ (zsEvE L A δ h0 hmono a) = T a.down.1 + (torusLift L (torusPi L (T w₀)) - T w₀) :=
    fun a ha => torus_chart_pi_near L (z₀ := T w₀) (v := T a.down.1) ha
  have himg : φ '' V = S := by
    ext w
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hw; exact ⟨ULift.up ⟨w, trivial⟩, hw, rfl⟩
  have hS : IsRelOpenInQuadrant (secSc A δ h0 hmono) univ (φ '' V) := by
    refine ⟨isPartialQuadrant_univ _, S, hSo, ?_⟩
    rw [inter_univ]; exact himg
  refine ⟨φ, ψ, V, (torusEPoly A δ h0 hmono).isChart_of_mem (mem_singleton _),
    isChart_manifoldChart_chartAt _ _, hVo, ?_, fun a _ => ⟨mem_univ _, mem_univ _⟩,
    fun a ha => (hnear a ha).1, ?_⟩
  · change ‖T w₀ - T w₀‖ < 1 / 4
    rw [sub_self, norm_zero]; norm_num
  · have hcd : ContDiffOn ℝ ∞ (ψ ∘ zsEvE L A δ h0 hmono ∘ φ.symm) (φ '' V) := by
      have hF : ContDiff ℝ ∞ fun w : (secSc A δ h0 hmono) 0 =>
          T w + (torusLift L (torusPi L (T w₀)) - T w₀) :=
        T.contDiff.add contDiff_const
      refine hF.contDiffOn.congr ?_
      rintro _ ⟨a, ha, rfl⟩
      simp only [Function.comp_apply, φ.symm_apply_apply (mem_univ a)]
      exact (hnear a ha).2
    refine (isScSmoothRetractMap_iff_exists hS.isScRetract).2
      ⟨?_, ScRetraction.id hS, image_id _, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      simp only [Function.comp_apply, φ.symm_apply_apply (mem_univ a)]
      exact ψ.mapsTo_model _ (hnear a ha).1
    · exact IsScSmooth.of_contDiffOn_finiteDimensional (V := E) hS.isScDomain
        (f := (ψ ∘ zsEvE L A δ h0 hmono ∘ φ.symm) ∘ ScRetraction.id hS) hcd

/-- **`ev₁` on `O = E₀ / Λ'`**: `[ξ] ↦ π ξ(e₀)`, well defined since `Λ'` consists of constant
lattice sections. -/
def zsEvX (z : ULift.{1} (TorusX L A δ h0 hmono)) : TorusQ L :=
  Quotient.liftOn' z.down (fun x => zsEvE L A δ h0 hmono (ULift.up ⟨x, trivial⟩))
    (fun x x' h => by
      obtain ⟨l, hl, hx'⟩ := QuotientAddGroup.leftRel_apply.1 h
      have hx : x' = x + cstSc0 (A := A) δ h0 hmono l := by
        change cstSc0 (A := A) δ h0 hmono l = -x + x' at hx'
        rw [hx']; abel
      exact congrFun ((torusU_eq_iff L x x').2 ⟨l, hl, hx⟩) (pt 0))

/-- **`ev₁` is sc-smooth on `O = E₀ / Λ'`.** -/
theorem zsEvX_isScSmoothMap :
    (torusPoly L A δ h0 hmono).IsScSmoothMap (zsTPoly L) (zsEvX L A δ h0 hmono) :=
  MPolyfold.isScSmoothMap_descend_of_comp (torusP_isDescentMap L A δ h0 hmono)
    (zsEvE_isScSmoothMap L A δ h0 hmono)

end EvSm

section EvSmZ

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) [Fact L.Cocompact] {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)

local notation "PS" => t4gPS L hsq hskew As δs h0s hmonos c

/-- **`ev₁` is sc-smooth on the smooth chart** `Λ₀ × E₀ / Λ'` of `Z_{0,4}(T^{2n})`:
`(κ, [ξ]) ↦ π ξ(e₀)`, `e₀` the first marked point of `S(κ)`. -/
theorem zs_ev1_sm_isScSmoothMap :
    (PS).P.IsScSmoothMap (zsTPoly L)
      (fun o => t4γEv1Obj L hsq hskew As δs h0s hmonos c ((PS).obj o)) := by
  refine ((zsEvX_isScSmoothMap L As δs h0s hmonos).comp
    (MPolyfold.isScSmoothMap_snd _ _)).congr fun o _ => ?_
  obtain ⟨κ, x, rfl⟩ := t4g_torus4O_mk o
  rfl

end EvSmZ

end GWMemoir
