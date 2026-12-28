import SFT.Marked.LocalSheetProduct
import SFT.Marked.WordForms
import SFT.Marked.SplitWords

/-!
# The forms at the marked points along a face

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 2.3.8 and Theorem 2.3.16.

On a face with two floors the values at the marked points are those of the upper floor and those of the lower floor. This holds only at the points of the face, not in a neighbourhood in the ambient space. The forms `Ω_w` are used only on the tangent spaces of submanifolds of the face.

* **`exists_perm_tangentMapOn_along`**: let two families of sc-smooth maps agree up to a permutation at each point of a submanifold `N`, whose tangent vectors at `y ∈ N` are reduced. Then there is one permutation such that the maps agree at `y` and have the same tangent maps on `T_yN`.
* **`Numbering.form_eq_along`**: so the forms `Ω_w` of two families of values which agree on `N` agree on `T_yN`.
* `pullOn_wordForm`: the pull-back of `Ω_w` by a map which is defined on an open set.
* **`wordForm_split`**: if the values on `N` are those of `m₁ ∘ f₁` and `m₂ ∘ f₂`, then on `T_yN` the form `Ω_w` is `∑ ± f₁^*Ω_{w'} ∧ f₂^*Ω_{w''}` over the distributions of the letters; `wordForm_split_finset`: the sum over the sets of places.
* `altWedge_eq_zero_of_finrank`: on a product of two spaces only the products of the right degrees are not zero.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Polyfold Polyfold.MPolyfold Polyfold.EpGroupoid

noncomputable section

universe u

namespace SFT

section Along

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {N : Set X} {k : ℕ}

/-- The curves `t ↦ q(u + t w)` in `N`. -/
theorem graphChart_curve (c : P.GraphChart k N) {y : X} (hy : y ∈ N) (hd : c.dom ∈ 𝓝 (c.coord y)) (w : Par k) :
    c.q (c.coord y + (0 : ℝ) • w) = y ∧ HasDerivAt (fun t : ℝ => c.φ (c.q (c.coord y + t • w))) (c.L y w) 0 ∧ (∀ᶠ t : ℝ in 𝓝 0, c.q (c.coord y + t • w) ∈ N) ∧ Tendsto (fun t : ℝ => c.q (c.coord y + t • w)) (𝓝 0) (𝓝 y) := by
  have hγ : HasDerivAt (fun t : ℝ => c.coord y + t • w) w 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (c.coord y)
  have hφ : HasDerivAt (fun t : ℝ => c.φ (c.q (c.coord y + t • w))) (c.L y w) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) ((c.hasFDerivWithinAt y hy).hasFDerivAt hd) hγ (by simp [GraphChart.coord])
  have hq0 : c.q (c.coord y + (0 : ℝ) • w) = y := by rw [zero_smul, add_zero]; exact c.q_coord y hy
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, c.q (c.coord y + t • w) ∈ N := by
    have h3 : Tendsto (fun t : ℝ => c.coord y + t • w) (𝓝 0) (𝓝 (c.coord y)) := by simpa using hγ.continuousAt.tendsto
    exact (h3.eventually hd).mono fun t ht => c.q_mem ht
  refine ⟨hq0, hφ, hmem, ?_⟩
  have h3 := hφ.continuousAt.tendsto
  rw [hq0] at h3
  have h4 := (c.φ.continuousOn_invFun.continuousWithinAt ((c.φ.image_source ▸ mem_image_of_mem c.φ (c.subset_source hy)))).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h3, hmem.mono fun t ht => (c.φ.image_source ▸ mem_image_of_mem c.φ (c.subset_source ht))⟩)
  have h5 : c.φ.toPartialEquiv.symm (c.φ y) = y := c.φ.toPartialEquiv.left_inv (c.subset_source hy)
  rw [h5] at h4
  exact h4.congr' (hmem.mono fun t ht => c.φ.toPartialEquiv.left_inv (c.subset_source ht))

/-- The derivative of `F` along a curve `t ↦ q(u + t w)` in `N`, for a map which is strictly differentiable along `N`. -/
theorem StrictAlong.exists_hasDerivAt {F : X → G} {T : P.TangentSpace → G} {y : X} (h : StrictAlong P N F T y) (c : P.GraphChart k N) (hy : y ∈ N) (hd : c.dom ∈ 𝓝 (c.coord y)) :
    ∃ A : Par k →L[ℝ] G, (∀ w, ∀ α ∈ P.submanifoldTangent N y, chartVec c.isChart α = c.L y w → A w = T α) ∧ ∀ w, HasDerivAt (fun t : ℝ => F (c.q (c.coord y + t • w))) (A w) 0 := by
  obtain ⟨D, h1, h2⟩ := h c.φ c.isChart (c.subset_source hy)
  refine ⟨D.comp (c.L y), fun w α hα hw => by rw [h1 α hα.1, hw]; rfl, fun w => ?_⟩
  obtain ⟨hq0, hφ, hmem, hcont⟩ := graphChart_curve c hy hd w
  have hD := D.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hφ
  have hO : (fun t : ℝ => c.φ (c.q (c.coord y + t • w)) - c.φ y) =O[𝓝 0] fun t : ℝ => t - 0 := by
    have h3 := hφ.isBigO_sub
    simpa only [hq0] using h3
  have h5 : (fun t : ℝ => F (c.q (c.coord y + t • w)) - F y - D (c.φ (c.q (c.coord y + t • w)) - c.φ y)) =o[𝓝 0] fun t : ℝ => t - 0 := by
    refine Asymptotics.IsLittleO.trans_isBigO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_) hO
    obtain ⟨V, hV, hyV, h6⟩ := h2 ε hε
    filter_upwards [hmem, hcont.eventually (hV.mem_nhds hyV)] with t ht1 ht2
    exact h6 _ ⟨ht1, ht2⟩ _ ⟨hy, hyV⟩
  rw [hasDerivAt_iff_isLittleO] at hD ⊢
  refine (h5.add hD).congr (fun t => ?_) fun t => rfl
  simp only [comp_apply, hq0, map_sub]
  abel

/-- **Two numberings of the same values along a submanifold.** -/
theorem exists_perm_tangentMapOn_along (hN : P.IsSubmanifoldOfDim N k) {y : X} (hy : y ∈ N) (hred : ∀ α ∈ P.submanifoldTangent N y, P.IsReducedVec y α) {n : ℕ} {e e' : Fin n → X → Y} {U : Set X}
    (hU : IsOpen U) (hyU : y ∈ U) (he : ∀ i, P.IsScSmoothOn Q (e i) U) (he' : ∀ i, P.IsScSmoothOn Q (e' i) U) (h : ∀ z ∈ N ∩ U, ∃ τ : Equiv.Perm (Fin n), ∀ i, e i z = e' (τ i) z) :
    ∃ τ : Equiv.Perm (Fin n), (∀ i, e i y = e' (τ i) y) ∧ ∀ i, ∀ α ∈ P.submanifoldTangent N y, tangentMapOn (he i) α = tangentMapOn (he' (τ i)) α := by
  classical
  obtain ⟨V, hV, hyV, ⟨c⟩⟩ := exists_graphChart hN hy
  have hyN : y ∈ N ∩ V := ⟨hy, hyV⟩
  have hT : P.submanifoldTangent (N ∩ V) y = P.submanifoldTangent N y := submanifoldTangent_inter_isOpen hV hyV
  have hNV := hN.inter_isOpen hV
  have hd : c.dom ∈ 𝓝 (c.coord y) := dom_mem_nhds c hNV.1 hyN (hT ▸ hred)
  have hψ : ∀ q : Y, ∃ ψ : MChart Y, Q.IsChart ψ ∧ q ∈ ψ.source := fun q => Q.exists_isChart_mem_source q
  choose ψ hψ hqψ using hψ
  let S₀ := {τ : Equiv.Perm (Fin n) // ∀ i, e i y = e' (τ i) y}
  have key : ∀ (f : X → Y) (hf : P.IsScSmoothOn Q f U) (q : Y), f y ∈ (ψ q).source → ∃ A : Par k →L[ℝ] (ψ q).model.E 0,
      (∀ w, ∀ α ∈ P.submanifoldTangent N y, chartVec c.isChart α = c.L y w → A w = chartVec (hψ q) (tangentMapOn hf α)) ∧ ∀ w, HasDerivAt (fun t : ℝ => ψ q (f (c.q (c.coord y + t • w)))) (A w) 0 := fun f hf q hq =>
    hT ▸ ((strictAlong_of_isScSmoothOn hNV.1 hf hyN hyU (hψ q) hq).exists_hasDerivAt c hyN hd)
  choose A hA1 hA2 using fun i => key (e i) (he i) (e i y) (hqψ _)
  choose A' hA1' hA2' using fun (τ : S₀) i => key (e' (τ.1 i)) (he' _) (e i y) (τ.2 i ▸ hqψ _)
  let S : S₀ → Submodule ℝ (Par k) := fun τ => ⨅ i, LinearMap.ker (A i - A' τ i : Par k →L[ℝ] (ψ (e i y)).model.E 0).toLinearMap
  have hmem : ∀ w, ∀ᶠ t : ℝ in 𝓝 0, c.q (c.coord y + t • w) ∈ (N ∩ V) ∩ U := fun w =>
    (graphChart_curve c hyN hd w).2.2.1.and ((graphChart_curve c hyN hd w).2.2.2.eventually (hU.mem_nhds hyU))
  have hcov : ∀ w, ∃ τ, w ∈ S τ := fun w => by
    obtain ⟨hq0, -, -, hcont⟩ := graphChart_curve c hyN hd w
    have hcont' : Tendsto (fun t : ℝ => c.q (c.coord y + t • w)) (𝓝[>] 0) (𝓝 y) := hcont.mono_left nhdsWithin_le_nhds
    have h1 : ∃ τ : Equiv.Perm (Fin n), ∃ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, e i (c.q (c.coord y + t • w)) = e' (τ i) (c.q (c.coord y + t • w)) := by
      by_contra hn
      push Not at hn
      have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), False := by
        filter_upwards [(hmem w).filter_mono nhdsWithin_le_nhds, eventually_all.2 hn] with t ht1 ht2
        obtain ⟨τ, hτ⟩ := h _ ⟨ht1.1.1, ht1.2⟩
        obtain ⟨i, hi⟩ := ht2 τ
        exact hi (hτ i)
      exact h2.exists.elim fun _ h => h
    obtain ⟨τ, hτ⟩ := h1
    have hτ0 : ∀ i, e i y = e' (τ i) y := fun i => tendsto_nhds_unique_of_frequently_eq (((he i).continuousOn.continuousAt (hU.mem_nhds hyU)).tendsto.comp hcont')
      (((he' (τ i)).continuousOn.continuousAt (hU.mem_nhds hyU)).tendsto.comp hcont') (hτ.mono fun t ht => ht i)
    refine ⟨⟨τ, hτ0⟩, (Submodule.mem_iInf _).2 fun i => LinearMap.mem_ker.2 (sub_eq_zero.2 ?_)⟩
    exact derivs_eq_of_frequently (hA2 i w).hasDerivWithinAt (hA2' ⟨τ, hτ0⟩ i w).hasDerivWithinAt (by rw [hq0]; exact congrArg _ (hτ0 i)) (hτ.mono fun t ht => congrArg (ψ (e i y)) (ht i))
  obtain ⟨τ, hτ⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := S) (eq_univ_of_forall fun w => mem_iUnion.2 (hcov w))
  refine ⟨τ.1, τ.2, fun i α hα => ?_⟩
  have h1 : chartVec c.isChart α ∈ range (c.L y) := by rw [c.range_L y hyN]; exact ⟨α, hT ▸ hα, rfl⟩
  obtain ⟨w, hw⟩ := h1
  have h2 : w ∈ S τ := hτ ▸ Submodule.mem_top
  have h3 : A i w = A' τ i w := sub_eq_zero.1 (LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 h2 i))
  rw [hA1 i w α hα hw.symm, hA1' τ i w α hα hw.symm] at h3
  have hα' : α ∈ P.tangentPreimage U := by rw [mem_tangentPreimage, hα.1]; exact hyU
  refine chartVec_injOn (hψ (e i y)) (hqψ _) ?_ ?_ h3
  · exact (levelVal_tangentProj_tangentMapOn (he i) hα').trans (by rw [hα.1])
  · exact (levelVal_tangentProj_tangentMapOn (he' (τ.1 i)) hα').trans (by rw [hα.1]; exact (τ.2 i).symm)

end Along

/-! ## 2. The forms of a word -/

section Forms

variable {X Y Z : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y}
  [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {R : MPolyfold Z} {ι : Type*} {d : ι → ℕ} {N : Set X} {k : ℕ}

/-- **The forms of two families of values which agree on a submanifold agree on its tangent space.** -/
theorem Numbering.form_eq_along {m m' : X → Multiset Y} {x₀ x₁ : X} (T : Numbering P Q m x₀) (T' : Numbering P Q m' x₁) (Θ : ∀ i, FormFam Q (d i)) (w : List ι) (x : P.Level 1) (hx : P.levelVal 1 x ∈ T.U) (hx' : P.levelVal 1 x ∈ T'.U)
    (hN : P.IsSubmanifoldOfDim N k) (hy : P.levelVal 1 x ∈ N) (hred : ∀ α ∈ P.submanifoldTangent N (P.levelVal 1 x), P.IsReducedVec (P.levelVal 1 x) α) (h : ∀ z ∈ N, z ∈ T.U → z ∈ T'.U → m z = m' z)
    (V : Submodule ℝ (P.tangentFiber x)) (hV : ∀ v ∈ V, v.1 ∈ P.submanifoldTangent N (P.levelVal 1 x)) :
    (T.form Θ w x hx).compLinearMap V.subtype = (T'.form Θ w x hx').compLinearMap V.subtype := by
  obtain ⟨U, hU, h0, n, e, he, hv⟩ := T
  obtain ⟨U', hU', h0', n', e', he', hv'⟩ := T'
  obtain rfl : n = n' := by
    have h1 := congrArg Multiset.card ((hv _ hx).symm.trans ((h _ hy hx hx').trans (hv' _ hx')))
    simpa using h1
  have hW := hU.inter hU'
  have he1 : ∀ j, P.IsScSmoothOn Q (e j) (U ∩ U') := fun j => (he j).mono hW inter_subset_left
  have he2 : ∀ j, P.IsScSmoothOn Q (e' j) (U ∩ U') := fun j => (he' j).mono hW inter_subset_right
  obtain ⟨τ, h1, h2⟩ := exists_perm_tangentMapOn_along hN hy hred hW ⟨hx, hx'⟩ he1 he2 fun z hz => exists_perm_of_map_eq ((hv z hz.2.1).symm.trans ((h z hz.1 hz.2.1 hz.2.2).trans (hv' z hz.2.2)))
  change (altWord (fun i j => pullOn (he j) (Θ i) x hx) w Finset.univ).compLinearMap _ = (altWord (fun i j => pullOn (he' j) (Θ i) x hx') w Finset.univ).compLinearMap _
  refine Eq.trans ?_ (congrArg (fun a => AlternatingMap.compLinearMap a V.subtype) (altWord_univ_equiv (fun i j => pullOn (he' j) (Θ i) x hx') τ w).symm)
  rw [altWord_compLinearMap, altWord_compLinearMap]
  refine congrArg (fun a : ∀ i, Fin n → V [⋀^Fin (d i)]→ₗ[ℝ] ℝ => altWord a w Finset.univ) (funext fun i => funext fun j => ?_)
  ext α
  refine altFamily_congr (Θ i) (level_ext (by rw [levelVal_levelMk, levelVal_levelMk, h1 j])) _ _ fun l => ?_
  have hα := hV _ (α l).2
  have hα' : (α l).1.1 ∈ P.tangentPreimage (U ∩ U') := by
    rw [mem_tangentPreimage, hα.1]; exact ⟨hx, hx'⟩
  exact (tangentMapOnCLM_apply _ _ _ _).trans (((tangentMapOn_mono (he j) hW inter_subset_left hα').symm.trans ((h2 j _ hα).trans (tangentMapOn_mono (he' (τ j)) hW inter_subset_right hα'))).trans (tangentMapOnCLM_apply _ _ _ _).symm)

variable {f : X → Z} {O : Set X}

/-- The pull-back by a composition, for maps which are defined on open sets. -/
theorem pullOn_compOn (hf : P.IsScSmoothOn R f O) {g : Z → Y} {U : Set Z} (hg : R.IsScSmoothOn Q g U) {W : Set X} (hgf : P.IsScSmoothOn Q (g ∘ f) W) (hWO : W ⊆ O) (hWU : MapsTo f W U) (θ : FormFam Q k) (x : P.Level 1)
    (hx : P.levelVal 1 x ∈ W) (hz : R.levelVal 1 (R.levelMk 1 _ (hf.mapsTo_levelSet 1 ⟨hWO hx, levelVal_mem x⟩)) ∈ U) :
    pullOn hgf θ x hx = (pullOn hg θ (R.levelMk 1 _ (hf.mapsTo_levelSet 1 ⟨hWO hx, levelVal_mem x⟩)) hz).compLinearMap (tangentMapOnCLM hf (hWO hx) (levelVal_levelMk _ _ _).symm : P.tangentFiber x →ₗ[ℝ] _) := by
  ext α
  refine altFamily_congr θ (level_ext (by rw [levelVal_levelMk, levelVal_levelMk, levelVal_levelMk]; rfl)) _ _ fun i => ?_
  have hα : (α i).1 ∈ P.tangentPreimage W := by
    rw [mem_tangentPreimage, tangentProj_eq_of_mem_fiber (α i).2]; exact hx
  have hf' : P.IsScSmoothOn R f W := hf.mono hgf.isOpen hWO
  refine (tangentMapOnCLM_apply _ _ _ _).trans (((tangentMapOn_comp hg hf' hWU hα).trans ?_).trans (tangentMapOnCLM_apply _ _ _ _).symm)
  exact congrArg (tangentMapOn hg) ((tangentMapOn_mono hf hgf.isOpen hWO hα).trans (tangentMapOnCLM_apply _ _ _ _).symm)

/-- The values along a map which is defined on an open set. -/
def Numbering.compOn {m : Z → Multiset Y} (hf : P.IsScSmoothOn R f O) {x : X} (hx : x ∈ O) (T : Numbering R Q m (f x)) : Numbering P Q (m ∘ f) x where
  U := O ∩ f ⁻¹' T.U
  isOpen := hf.continuousOn.isOpen_inter_preimage hf.isOpen T.isOpen
  mem := ⟨hx, T.mem⟩
  n := T.n
  e j := T.e j ∘ f
  smooth j := (T.smooth j).comp (hf.mono (hf.continuousOn.isOpen_inter_preimage hf.isOpen T.isOpen) inter_subset_left) fun _ h => h.2
  values y hy := T.values (f y) hy.2

/-- **The pull-back of `Ω_w`** by a map which is defined on an open set. -/
theorem pullOn_wordForm {m : Z → Multiset Y} (hm : IsFiniteValued R Q m) (hf : P.IsScSmoothOn R f O) (Θ : ∀ i, FormFam Q (d i)) (w : List ι) (x : P.Level 1) (hx : P.levelVal 1 x ∈ O) (T : Numbering R Q m (f (P.levelVal 1 x))) :
    pullOn hf (wordForm hm Θ w) x hx = (T.compOn hf hx).form Θ w x (T.compOn hf hx).mem := by
  have hz : R.levelVal 1 (R.levelMk 1 _ (hf.mapsTo_levelSet 1 ⟨hx, levelVal_mem x⟩)) ∈ T.U := by rw [levelVal_levelMk]; exact T.mem
  change (wordForm hm Θ w _).compLinearMap _ = _
  rw [wordForm_eq hm Θ w T _ hz]
  refine (altWord_compLinearMap _ _ w Finset.univ).trans ?_
  exact congrArg (fun a : ∀ i, Fin T.n → P.tangentFiber x [⋀^Fin (d i)]→ₗ[ℝ] ℝ => altWord a w Finset.univ)
    (funext fun i => funext fun j => (pullOn_compOn hf (T.smooth j) _ inter_subset_left (fun _ h => h.2) (Θ i) x _ hz).symm)

/-- **The distribution of the values over two floors**, for numberings. -/
theorem Numbering.form_add {m₁ m₂ : X → Multiset Y} {x₀ : X} (T₁ : Numbering P Q m₁ x₀) (T₂ : Numbering P Q m₂ x₀) (Θ : ∀ i, FormFam Q (d i)) (w : List ι) (x : P.Level 1) (hx : P.levelVal 1 x ∈ (T₁.add T₂).U) :
    (T₁.add T₂).form Θ w x hx = ∑ c : Fin w.length → Bool, (-1 : ℝ) ^ shuffleExp d w c •
      (altWedge (T₁.form Θ (subword w c true) x hx.1) (T₂.form Θ (subword w c false) x hx.2)).domDomCongr (finCongr (wordDeg_subword_add d w c)) := by
  classical
  refine ofAlt_injective _ ?_
  refine (ofAlt_altWord _ w _).trans ?_
  refine Eq.trans ?_ (map_sum _ _ _).symm
  let a : ι → Fin (T₁.n + T₂.n) → AltAlg (P.tangentFiber x) := fun i j => ofAlt (d i) (pullOn ((T₁.add T₂).smooth j) (Θ i) x hx)
  have ha1 : ∀ i j, a i (Fin.castAdd _ j) = ofAlt (d i) (pullOn (T₁.smooth j) (Θ i) x hx.1) := fun i j => congrArg (ofAlt (d i)) (pullOn_congr _ _ _ _ _
    (congrFun (Fin.append_left T₁.e T₂.e j) _) fun α hα => tangentMapOn_congr _ _ (T₁.isOpen.inter T₂.isOpen) subset_rfl inter_subset_left (fun y _ => congrFun (Fin.append_left T₁.e T₂.e j) y) (by
      rw [mem_tangentPreimage, tangentProj_eq_of_mem_fiber hα]; exact hx))
  have ha2 : ∀ i j, a i (Fin.natAdd _ j) = ofAlt (d i) (pullOn (T₂.smooth j) (Θ i) x hx.2) := fun i j => congrArg (ofAlt (d i)) (pullOn_congr _ _ _ _ _
    (congrFun (Fin.append_right T₁.e T₂.e j) _) fun α hα => tangentMapOn_congr _ _ (T₁.isOpen.inter T₂.isOpen) subset_rfl inter_subset_right (fun y _ => congrFun (Fin.append_right T₁.e T₂.e j) y) (by
      rw [mem_tangentPreimage, tangentProj_eq_of_mem_fiber hα]; exact hx))
  have hU : (Finset.univ : Finset (Fin (T₁.n + T₂.n))) = Finset.univ.map (Fin.castAddEmb T₂.n) ∪ Finset.univ.map (Fin.natAddEmb T₁.n) := by
    refine Finset.ext fun j => ⟨fun _ => ?_, fun _ => Finset.mem_univ _⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact Finset.mem_union_left _ (Finset.mem_map_of_mem (Fin.castAddEmb T₂.n) (Finset.mem_univ j))
    · exact Finset.mem_union_right _ (Finset.mem_map_of_mem (Fin.natAddEmb T₁.n) (Finset.mem_univ j))
  have hdis : Disjoint (Finset.univ.map (Fin.castAddEmb T₂.n)) (Finset.univ.map (Fin.natAddEmb (m := T₂.n) T₁.n)) := by
    refine Finset.disjoint_left.2 fun j h1 h2 => ?_
    obtain ⟨j1, -, rfl⟩ := Finset.mem_map.1 h1
    obtain ⟨j2, -, h3⟩ := Finset.mem_map.1 h2
    have h4 := congrArg Fin.val h3
    simp only [Fin.natAddEmb_apply, Fin.castAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at h4
    omega
  change wordSum a w Finset.univ = _
  rw [hU, wordSum_union (d := d) (a := a) (ofAlt_comm' _) w hdis]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Eq.trans ?_ ((map_smul _ _ _).trans (congrArg _ ((ofAlt_domDomCongr (wordDeg_subword_add d w c) _).trans (ofAlt_mul_ofAlt _ _).symm))).symm
  refine congrArg (fun z : AltAlg (P.tangentFiber x) => (-1 : ℝ) ^ shuffleExp d w c • z) ?_
  rw [wordSum_map, wordSum_map]
  exact (congrArg₂ (· * ·) ((ofAlt_altWord _ _ _).trans (congrArg (fun b : ι → Fin T₁.n → AltAlg (P.tangentFiber x) => wordSum b _ Finset.univ) (funext fun i => funext fun j => (ha1 i j).symm)))
    ((ofAlt_altWord _ _ _).trans (congrArg (fun b : ι → Fin T₂.n → AltAlg (P.tangentFiber x) => wordSum b _ Finset.univ) (funext fun i => funext fun j => (ha2 i j).symm)))).symm

/-- The tangent space `T_yN` as a subspace of `T_yX`. -/
theorem exists_submodule_tangentFiber (hN : P.IsSubmanifoldOfDim N k) (x : P.Level 1) (hy : P.levelVal 1 x ∈ N) : ∃ V : Submodule ℝ (P.tangentFiber x), ∀ v, v ∈ V ↔ v.1 ∈ P.submanifoldTangent N (P.levelVal 1 x) := by
  obtain ⟨φ, hφ, hyφ⟩ := P.exists_isChart_mem_source (P.levelVal 1 x)
  obtain ⟨M, hM, -, -⟩ := exists_submodule_chartVec_image hφ hN.1 (hN.2 _ hy) hyφ
  refine ⟨M.comap (fiberCoord hφ hyφ), fun v => ?_⟩
  have h1 : v ∈ M.comap (fiberCoord hφ hyφ) ↔ chartVec hφ v.1 ∈ chartVec hφ '' P.submanifoldTangent N (P.levelVal 1 x) := by rw [← hM]; rfl
  refine h1.trans ⟨fun ⟨α, hα, h2⟩ => ?_, fun h => mem_image_of_mem _ h⟩
  exact chartVec_injOn hφ hyφ hα.1 (congrArg (P.levelVal 1) v.2) h2 ▸ hα

/-- The evaluation of the alternating forms at given vectors. -/
def evalAt {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (v : Fin n → E) : (E [⋀^Fin n]→ₗ[ℝ] ℝ) →+ ℝ where
  toFun a := a v
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **The form `Ω_w` on a face with two floors.** Let `f₁`, `f₂` be sc-smooth on an open set `O`, and let the values `m` on `N ∩ O` be those of `m₁ ∘ f₁` and `m₂ ∘ f₂`. Then on `T_yN`, for `y ∈ N ∩ O`,
`Ω_w(m) = ∑ ± f₁^*Ω_{w'}(m₁) ∧ f₂^*Ω_{w''}(m₂)` over the distributions of the letters, with the letters of the colour `true` for `m₁`. -/
theorem wordForm_split {Z₁ Z₂ : Type u} [TopologicalSpace Z₁] [T2Space Z₁] [ParacompactSpace Z₁] {R₁ : MPolyfold Z₁} [TopologicalSpace Z₂] [T2Space Z₂] [ParacompactSpace Z₂] {R₂ : MPolyfold Z₂}
    {m : X → Multiset Y} {m₁ : Z₁ → Multiset Y} {m₂ : Z₂ → Multiset Y} (hm : IsFiniteValued P Q m) (hm₁ : IsFiniteValued R₁ Q m₁) (hm₂ : IsFiniteValued R₂ Q m₂) {f₁ : X → Z₁} {f₂ : X → Z₂}
    (hf₁ : P.IsScSmoothOn R₁ f₁ O) (hf₂ : P.IsScSmoothOn R₂ f₂ O) (h : ∀ z ∈ N ∩ O, m z = m₁ (f₁ z) + m₂ (f₂ z)) (Θ : ∀ i, FormFam Q (d i)) (w : List ι) (x : P.Level 1) (hx : P.levelVal 1 x ∈ O)
    (hN : P.IsSubmanifoldOfDim N k) (hy : P.levelVal 1 x ∈ N) (hred : ∀ α ∈ P.submanifoldTangent N (P.levelVal 1 x), P.IsReducedVec (P.levelVal 1 x) α)
    (α : Fin (wordDeg d w) → P.tangentFiber x) (hα : ∀ i, (α i).1 ∈ P.submanifoldTangent N (P.levelVal 1 x)) :
    wordForm hm Θ w x α = ∑ c : Fin w.length → Bool, (-1 : ℝ) ^ shuffleExp d w c *
      ((altWedge (pullOn hf₁ (wordForm hm₁ Θ (subword w c true)) x hx) (pullOn hf₂ (wordForm hm₂ Θ (subword w c false)) x hx)).domDomCongr (finCongr (wordDeg_subword_add d w c))) α := by
  obtain ⟨V, hV⟩ := exists_submodule_tangentFiber hN x hy
  obtain ⟨T⟩ := hm (P.levelVal 1 x)
  obtain ⟨T₁⟩ := hm₁ (f₁ (P.levelVal 1 x))
  obtain ⟨T₂⟩ := hm₂ (f₂ (P.levelVal 1 x))
  let T' := (T₁.compOn hf₁ hx).add (T₂.compOn hf₂ hx)
  have h1 := Numbering.form_eq_along T T' Θ w x T.mem T'.mem hN hy hred (fun z hz _ hz' => h z ⟨hz, hz'.1.1⟩) V fun v hv => (hV v).1 hv
  have h2 := congrArg (fun a : V [⋀^Fin (wordDeg d w)]→ₗ[ℝ] ℝ => a fun i => ⟨α i, (hV _).2 (hα i)⟩) h1
  have h3 : T.form Θ w x T.mem α = T'.form Θ w x T'.mem α := h2
  rw [wordForm_eq hm Θ w T x T.mem, h3, Numbering.form_add _ _ Θ w x T'.mem]
  refine (map_sum (evalAt α) _ _).trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [pullOn_wordForm hm₁ hf₁ Θ _ x hx T₁, pullOn_wordForm hm₂ hf₂ Θ _ x hx T₂]
  rfl

theorem wordDeg_restrictWord_add (d : ι → ℕ) (w : List ι) (S : Finset (Fin w.length)) : wordDeg d (Weyl.restrictWord w Sᶜ) + wordDeg d (Weyl.restrictWord w S) = wordDeg d w := by
  rw [← Weyl.subword_placeColour_true, ← Weyl.subword_placeColour_false]; exact wordDeg_subword_add d w _

/-- **The form `Ω_w` on a face with two floors, as a sum over the sets of places**: `S` is the set of the letters on the second floor. -/
theorem wordForm_split_finset {Z₁ Z₂ : Type u} [TopologicalSpace Z₁] [T2Space Z₁] [ParacompactSpace Z₁] {R₁ : MPolyfold Z₁} [TopologicalSpace Z₂] [T2Space Z₂] [ParacompactSpace Z₂] {R₂ : MPolyfold Z₂}
    {m : X → Multiset Y} {m₁ : Z₁ → Multiset Y} {m₂ : Z₂ → Multiset Y} (hm : IsFiniteValued P Q m) (hm₁ : IsFiniteValued R₁ Q m₁) (hm₂ : IsFiniteValued R₂ Q m₂) {f₁ : X → Z₁} {f₂ : X → Z₂}
    (hf₁ : P.IsScSmoothOn R₁ f₁ O) (hf₂ : P.IsScSmoothOn R₂ f₂ O) (h : ∀ z ∈ N ∩ O, m z = m₁ (f₁ z) + m₂ (f₂ z)) (Θ : ∀ i, FormFam Q (d i)) (w : List ι) (x : P.Level 1) (hx : P.levelVal 1 x ∈ O)
    (hN : P.IsSubmanifoldOfDim N k) (hy : P.levelVal 1 x ∈ N) (hred : ∀ α ∈ P.submanifoldTangent N (P.levelVal 1 x), P.IsReducedVec (P.levelVal 1 x) α)
    (α : Fin (wordDeg d w) → P.tangentFiber x) (hα : ∀ i, (α i).1 ∈ P.submanifoldTangent N (P.levelVal 1 x)) :
    wordForm hm Θ w x α = ∑ S : Finset (Fin w.length), (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) *
      ((altWedge (pullOn hf₁ (wordForm hm₁ Θ (Weyl.restrictWord w Sᶜ)) x hx) (pullOn hf₂ (wordForm hm₂ Θ (Weyl.restrictWord w S)) x hx)).domDomCongr (finCongr (wordDeg_restrictWord_add d w S))) α := by
  let e : Finset (Fin w.length) ≃ (Fin w.length → Bool) :=
    ⟨Weyl.placeColour, fun c => Finset.univ.filter fun i => c i = false, fun S => by ext i; simp [Weyl.placeColour], fun c => by funext i; simp [Weyl.placeColour]⟩
  rw [wordForm_split hm hm₁ hm₂ hf₁ hf₂ h Θ w x hx hN hy hred α hα, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun S _ => congrArg _ ?_
  have key : ∀ (a a' b b' : List ι) (_ : a = a') (_ : b = b') (h1 : wordDeg d a + wordDeg d b = wordDeg d w) (h2 : wordDeg d a' + wordDeg d b' = wordDeg d w),
      ((altWedge (pullOn hf₁ (wordForm hm₁ Θ a) x hx) (pullOn hf₂ (wordForm hm₂ Θ b) x hx)).domDomCongr (finCongr h1)) α = ((altWedge (pullOn hf₁ (wordForm hm₁ Θ a') x hx) (pullOn hf₂ (wordForm hm₂ Θ b') x hx)).domDomCongr (finCongr h2)) α := by
    rintro a _ b _ rfl rfl _ _; rfl
  exact key _ _ _ _ (Weyl.subword_placeColour_true w S) (Weyl.subword_placeColour_false w S) _ _

end Forms

/-! ## 3. The degrees of the factors -/

section Degrees

variable {V V₀ V₁ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V₀] [Module ℝ V₀] [AddCommGroup V₁] [Module ℝ V₁]

/-- An alternating form of degree `k` vanishes on `k` vectors of a space of dimension `< k`. -/
theorem alternating_eq_zero_of_finrank {k : ℕ} (a : V₀ [⋀^Fin k]→ₗ[ℝ] ℝ) (E₀ : Submodule ℝ V₀) [FiniteDimensional ℝ E₀] (hk : Module.finrank ℝ E₀ < k) (v : Fin k → V₀) (hv : ∀ i, v i ∈ E₀) : a v = 0 := by
  refine a.map_linearDependent v fun hli => ?_
  have h1 : LinearIndependent ℝ fun i => (⟨v i, hv i⟩ : E₀) := LinearIndependent.of_comp E₀.subtype hli
  have h2 := h1.fintype_card_le_finrank
  rw [Fintype.card_fin] at h2
  omega

/-- **The products of the other degrees vanish.** Let `τ₀`, `τ₁` carry the vectors `β` into spaces of the dimensions `p` and `q`, and let `k + l = p + q`. If `k ≠ p`, then `(τ₀^*a ∧ τ₁^*b)(β) = 0`. -/
theorem altWedge_eq_zero_of_finrank {k l p q r : ℕ} (a : V₀ [⋀^Fin k]→ₗ[ℝ] ℝ) (b : V₁ [⋀^Fin l]→ₗ[ℝ] ℝ) (τ₀ : V →ₗ[ℝ] V₀) (τ₁ : V →ₗ[ℝ] V₁) (E₀ : Submodule ℝ V₀) (E₁ : Submodule ℝ V₁) [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ E₁]
    (h₀ : Module.finrank ℝ E₀ = p) (h₁ : Module.finrank ℝ E₁ = q) (hr : k + l = r) (hr' : p + q = r) (hk : k ≠ p) (β : Fin r → V) (hβ₀ : ∀ i, τ₀ (β i) ∈ E₀) (hβ₁ : ∀ i, τ₁ (β i) ∈ E₁) :
    ((altWedge (a.compLinearMap τ₀) (b.compLinearMap τ₁)).domDomCongr (finCongr hr)) β = 0 := by
  subst hr
  change altWedge _ _ _ = 0
  rw [altWedge_apply]
  unfold wedgeFun wedgeFunAux
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_)
  rcases (show p < k ∨ q < l by omega) with h | h
  · exact mul_eq_zero_of_left (alternating_eq_zero_of_finrank a E₀ (h₀ ▸ h) _ fun i => hβ₀ _) _
  · exact mul_eq_zero_of_right _ (alternating_eq_zero_of_finrank b E₁ (h₁ ▸ h) _ fun i => hβ₁ _)

end Degrees

end SFT
