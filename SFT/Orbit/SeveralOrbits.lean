import SFT.Orbit.OrbitManifoldPolyfold

/-!
# Several periodic orbits

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), §3.6.4 and Theorem 3.68; blueprint 13.5.

For a finite family of disk pairs `D i` and weighted periodic orbits `γ̄_i` in manifolds `Q i` (which may depend on `i`) the space is the
pull-back of `∏ r̄_i : ∏ Y(ℝ × Q i, γ̄_i) → [0,1)^Γ` by the diagonal: all orbits are glued with the same `r`.

* `piPolyfold_isTame`: a finite product of tame M-polyfolds of degeneracy index `0` is tame of degeneracy index `0`.
* **`pullback_diag_spec`** (abstract form): let `r_i : Y_i → [0,1)` be submersive, and let `Y_i` be the image of an open subset of
  `[0,1) × Z_i`, `Z_i` tame of index `0`, by an sc-smooth map over `[0,1)` with local sc-smooth sections.  Then the pull-back is a
  sub-M-polyfold of `∏ Y_i × [0,1)`, submersive over `[0,1)`, tame, and its degeneracy index is that of `r ∈ [0,1)`, so it is `1` for `r = 0`,
  and not the number of the orbits.
* `yq_presentation`: `Y(ℝ × Q, γ̄)` has such a description, by `ℛ̃_* ∘ ⊕̄`.
* **`YΓ`**, **`yΓPolyfold`**, **`theorem_3_68`**.

The condition on the orbit selector in the text (orbits with a common point are equal) is not used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

universe u v w

/-! ## 1. Finite products of tame M-polyfolds without boundary -/

section PiTame

lemma discretePolyfold_isTame (G : Type*) [TopologicalSpace G] [DiscreteTopology G] :
    (discretePolyfold G).IsTame ∧ ∀ g, (discretePolyfold G).degIndex g = 0 :=
  ⟨isTame_of_relOpen_charts _ fun g => ⟨_, isChart_discreteChart g, rfl, relOpen_univ_univ _⟩,
    fun g => degIndex_eq_zero_of_charts _ (isChart_discreteChart g) rfl rfl⟩

lemma ofHomeomorph_isTame {X Y : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} [TopologicalSpace Y]
    [T2Space Y] [ParacompactSpace Y] (e : X ≃ₜ Y) (h : P.IsTame ∧ ∀ x, P.degIndex x = 0) :
    (ofHomeomorph P e).IsTame ∧ ∀ y, (ofHomeomorph P e).degIndex y = 0 := by
  have h1 : (ofHomeomorph P e).IsLocalScDiffeo P e.symm := fun y => ⟨univ, univ, e, mem_univ _, isScSmoothMap_ofHomeomorph_symm P e,
    isScSmoothMap_ofHomeomorph P e, mapsTo_univ _ _, mapsTo_univ _ _, fun y _ => e.apply_symm_apply y, fun x _ => e.symm_apply_apply x⟩
  exact ⟨IsLocalScDiffeo.isTame h1 h.1, fun y => by rw [← IsLocalScDiffeo.degIndex_eq h1 y]; exact h.2 _⟩

lemma finPolyfold_isTame : ∀ (n : ℕ) (X : Fin n → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [∀ i, ParacompactSpace (X i)] [ParacompactSpace (∀ i, X i)] (P : ∀ i, MPolyfold (X i)),
    (∀ i, (P i).IsTame ∧ ∀ x, (P i).degIndex x = 0) → (finPolyfold n X P).IsTame ∧ ∀ x, (finPolyfold n X P).degIndex x = 0
  | 0, X, _, _, _, _, P, _ => discretePolyfold_isTame _
  | n + 1, X, _, _, _, _, P, h => by
    have h1 : ParacompactSpace (∀ i : Fin n, X i.succ) := paracompactSpace_pi fun i => P i.succ
    have h2 : ParacompactSpace (X 0 × ∀ i : Fin n, X i.succ) :=
      paracompactSpace_prod (P 0) (finPolyfold n (fun i => X i.succ) fun i => P i.succ)
    have h3 := finPolyfold_isTame n (fun i => X i.succ) (fun i => P i.succ) fun i => h i.succ
    have h4 := isTame_prod (P 0) (finPolyfold n (fun i => X i.succ) fun i => P i.succ) (h 0).1 h3.1
    exact ofHomeomorph_isTame (finConsHomeomorph X) ⟨h4.1, fun x => (h4.2 x.1 x.2).trans (by rw [(h 0).2, h3.2])⟩

/-- A finite product of tame M-polyfolds of degeneracy index `0` is tame, of degeneracy index `0`. -/
theorem piPolyfold_isTame {ι : Type*} [Finite ι] {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [∀ i, ParacompactSpace (X i)] [ParacompactSpace (∀ i, X i)] (P : ∀ i, MPolyfold (X i))
    (h : ∀ i, (P i).IsTame ∧ ∀ x, (P i).degIndex x = 0) : (piPolyfold P).IsTame ∧ ∀ x, (piPolyfold P).degIndex x = 0 := by
  have : ParacompactSpace (∀ k, X ((Finite.equivFin ι).symm k)) := paracompactSpace_pi fun _ => P _
  exact ofHomeomorph_isTame _ (finPolyfold_isTame (Nat.card ι) (fun k => X ((Finite.equivFin ι).symm k)) (fun _ => P _) fun _ => h _)

end PiTame

/-! ## 2. The pull-back by the diagonal -/

section Pullback

variable {ι : Type w} [Finite ι] {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)] [∀ i, ParacompactSpace (Y i)]
  [hY : ParacompactSpace (∀ i, Y i)] (P : ∀ i, MPolyfold (Y i)) (r : ∀ i, Y i → Ico (0 : ℝ) 1)

/-- **The pull-back of `∏ r_i` by the diagonal `[0,1) → [0,1)^Γ`**: the pairs `((y_i), r)` with `r_i(y_i) = r` for all `i`. -/
abbrev diagPullback : Set ((∀ i, Y i) × Ico (0 : ℝ) 1) := fibredProduct (Pi.map r) fun s (_ : ι) => s

lemma mem_diagPullback {a : (∀ i, Y i) × Ico (0 : ℝ) 1} : a ∈ diagPullback r ↔ ∀ i, r i (a.1 i) = a.2 := funext_iff

instance icoPi_paracompact : ParacompactSpace (ι → Ico (0 : ℝ) 1) := paracompactSpace_pi fun _ => icoPolyfold

lemma isScSmoothMap_diag : icoPolyfold.IsScSmoothMap (piPolyfold fun _ : ι => icoPolyfold) fun s _ => s :=
  (isScSmoothOn_pi_iff isOpen_univ).2 fun _ => isScSmoothMap_id

variable {P r}

/-- **The pull-back of submersions by the diagonal**, with tameness and degeneracy index. -/
theorem pullback_diag_spec [∀ i, ParacompactSpace (Y i × Ico (0 : ℝ) 1)] [hYI : ParacompactSpace ((∀ i, Y i) × Ico (0 : ℝ) 1)]
    [ParacompactSpace (diagPullback r)] [p1 : ParacompactSpace (diagPullback r × Ico (0 : ℝ) 1)] (hr : ∀ i, IsSubmersive (P i) icoPolyfold (r i))
    {Z : ι → Type v} [∀ i, TopologicalSpace (Z i)] [∀ i, T2Space (Z i)] [∀ i, ParacompactSpace (Z i)]
    [∀ i, ParacompactSpace (Ico (0 : ℝ) 1 × Z i)] (S : ∀ i, MPolyfold (Z i)) (hS : ∀ i, (S i).IsTame ∧ ∀ z, (S i).degIndex z = 0)
    {𝒱 : ∀ i, Set (Ico (0 : ℝ) 1 × Z i)} {π : ∀ i, Ico (0 : ℝ) 1 × Z i → Y i}
    (hπ : ∀ i, (icoPolyfold.prod (S i)).IsScSmoothOn (P i) (π i) (𝒱 i)) (hπr : ∀ i, ∀ q ∈ 𝒱 i, r i (π i q) = q.1)
    (hs : ∀ i, ∀ y : Y i, ∃ (V : Set (Y i)) (H : Y i → Ico (0 : ℝ) 1 × Z i), y ∈ V ∧ (P i).IsScSmoothOn (icoPolyfold.prod (S i)) H V ∧
      ∀ y ∈ V, H y ∈ 𝒱 i ∧ π i (H y) = y) :
    ∃ hA : ((piPolyfold P).prod icoPolyfold).IsSubMPolyfold (diagPullback r),
      IsSubmersive (subPolyfold hA) icoPolyfold (fun a : diagPullback r => a.1.2) ∧ (subPolyfold hA).IsTame ∧
        ∀ a : diagPullback r, (subPolyfold hA).degIndex a = icoPolyfold.degIndex a.1.2 := by
  classical
  have m1 : ∀ i, TopologicalSpace.MetrizableSpace (Y i) := fun i => (P i).metrizableSpace
  have m2 : ∀ i, TopologicalSpace.MetrizableSpace (Z i) := fun i => (S i).metrizableSpace
  have m3 := Fintype.ofFinite ι
  have p0 : ParacompactSpace ((∀ i, Y i) × (ι → Ico (0 : ℝ) 1)) := paracompactSpace_of_metrizableSpace _
  have p2 : ParacompactSpace (∀ i, Z i) := paracompactSpace_of_metrizableSpace _
  have p3 : ParacompactSpace (Ico (0 : ℝ) 1 × ∀ i, Z i) := paracompactSpace_of_metrizableSpace _
  have p4 : ParacompactSpace ((Ico (0 : ℝ) 1 × ∀ i, Z i) × Ico (0 : ℝ) 1) := paracompactSpace_of_metrizableSpace _
  obtain ⟨hA, hsub⟩ := (IsSubmersive.piMap hr).proposition_2_26 (isScSmoothMap_diag (ι := ι))
  refine ⟨hA, hsub, ?_⟩
  -- the open subset of `[0,1) × ∏ Z_i`
  let T := icoPolyfold.prod (piPolyfold S)
  let W : Set (Ico (0 : ℝ) 1 × ∀ i, Z i) := {w | ∀ i, (w.1, w.2 i) ∈ 𝒱 i}
  have hW : IsOpen W := by
    have e : W = ⋂ i, (fun w : Ico (0 : ℝ) 1 × ∀ i, Z i => (w.1, w.2 i)) ⁻¹' 𝒱 i := by ext w; simp [W]
    rw [e]
    exact isOpen_iInter_of_finite fun i => (hπ i).isOpen.preimage (by fun_prop)
  have q1 : ParacompactSpace W := paracompactSpace_of_metrizableSpace _
  have q2 : ParacompactSpace (W × Ico (0 : ℝ) 1) := paracompactSpace_of_metrizableSpace _
  have hev : ∀ i, T.IsScSmoothMap (icoPolyfold.prod (S i)) fun w => (w.1, w.2 i) := fun i =>
    IsScSmoothOn.prodMk (isScSmoothMap_fst _ _) (IsScSmoothOn.comp (isScSmoothMap_eval S i) (isScSmoothMap_snd _ _) (mapsTo_univ _ _))
  have hval := subPolyfold_inclusion_isScSmooth (isSubMPolyfold_of_isOpen T hW)
  let G : W → diagPullback r := fun w => ⟨(fun i => π i (w.1.1, w.1.2 i), w.1.1), funext fun i => hπr i _ (w.2 i)⟩
  have hG : (subPolyfold (isSubMPolyfold_of_isOpen T hW)).IsScSmoothMap (subPolyfold hA) G := by
    refine isScSmoothOn_subPolyfold_of_val hA (IsScSmoothOn.prodMk ((isScSmoothOn_pi_iff isOpen_univ).2 fun i => ?_)
      (IsScSmoothOn.comp (isScSmoothMap_fst _ _) hval (mapsTo_univ _ _)))
    exact IsScSmoothOn.comp (hπ i) (IsScSmoothOn.comp (hev i) hval (mapsTo_univ _ _)) fun w _ => w.2 i
  have himp : IsImprintedStructure (subPolyfold (isSubMPolyfold_of_isOpen T hW)) G (subPolyfold hA) := by
    refine ⟨hG, fun a => ?_⟩
    choose V H hV hH hVH using fun i => hs i (a.1.1 i)
    have hV' : IsOpen {b : diagPullback r | ∀ i, b.1.1 i ∈ V i} := by
      have e : {b : diagPullback r | ∀ i, b.1.1 i ∈ V i} = ⋂ i, (fun b : diagPullback r => b.1.1 i) ⁻¹' V i := by ext b; simp
      rw [e]
      exact isOpen_iInter_of_finite fun i => (hH i).isOpen.preimage (by fun_prop)
    have hfst : ∀ (b : diagPullback r), (∀ i, b.1.1 i ∈ V i) → ∀ i, (H i (b.1.1 i)).1 = b.1.2 := fun b hb i => by
      rw [← hπr i _ (hVH i _ (hb i)).1, (hVH i _ (hb i)).2]; exact (mem_diagPullback r).1 b.2 i
    let L : diagPullback r → Ico (0 : ℝ) 1 × ∀ i, Z i := fun b => (b.1.2, fun i => (H i (b.1.1 i)).2)
    have hL : ∀ b : diagPullback r, (∀ i, b.1.1 i ∈ V i) → L b ∈ W := fun b hb i => by
      have h := (hVH i _ (hb i)).1
      have e : (b.1.2, (H i (b.1.1 i)).2) = H i (b.1.1 i) := Prod.ext (hfst b hb i).symm rfl
      change (b.1.2, (H i (b.1.1 i)).2) ∈ 𝒱 i
      rw [e]; exact h
    let L' : diagPullback r → W := fun b => if h : ∀ i, b.1.1 i ∈ V i then ⟨L b, hL b h⟩ else ⟨L a, hL a hV⟩
    have hL' : ∀ b : diagPullback r, (∀ i, b.1.1 i ∈ V i) → (L' b : Ico (0 : ℝ) 1 × ∀ i, Z i) = L b := fun b hb => by
      simp only [L', dif_pos hb]
    refine ⟨{b | ∀ i, b.1.1 i ∈ V i}, L', hV, isScSmoothOn_subPolyfold_of_val _ (IsScSmoothOn.congr ?_ fun b hb => (hL' b hb).symm), ?_⟩
    · have hv := (subPolyfold_inclusion_isScSmooth hA).mono hV' (subset_univ _)
      refine IsScSmoothOn.prodMk (IsScSmoothOn.comp (isScSmoothMap_snd _ _) hv (mapsTo_univ _ _)) ((isScSmoothOn_pi_iff hV').2 fun i => ?_)
      have h1 := IsScSmoothOn.comp (isScSmoothMap_eval P i) (IsScSmoothOn.comp (isScSmoothMap_fst _ _) hv (mapsTo_univ _ _))
        (mapsTo_univ _ _)
      exact IsScSmoothOn.comp (isScSmoothMap_snd _ _) (IsScSmoothOn.comp (hH i) h1 fun b hb => hb i) (mapsTo_univ _ _)
    · intro b hb
      refine Subtype.ext (Prod.ext (funext fun i => ?_) ?_)
      · change π i ((L' b).1.1, (L' b).1.2 i) = b.1.1 i
        rw [hL' b hb]
        have e : (b.1.2, (H i (b.1.1 i)).2) = H i (b.1.1 i) := Prod.ext (hfst b hb i).symm rfl
        change π i (b.1.2, (H i (b.1.1 i)).2) = _
        rw [e]; exact (hVH i _ (hb i)).2
      · change (L' b).1.1 = b.1.2
        rw [hL' b hb]
  have hne : ∀ s : Ico (0 : ℝ) 1, ∃ w ∈ W, w.1 = s := fun s => by
    choose y hy using fun i => (hr i).surjective s
    choose V H hV _ hVH using fun i => hs i (y i)
    refine ⟨(s, fun i => (H i (y i)).2), fun i => ?_, rfl⟩
    have h1 : (H i (y i)).1 = s := by rw [← hπr i _ (hVH i _ (hV i)).1, (hVH i _ (hV i)).2, hy]
    have e : (s, (H i (y i)).2) = H i (y i) := Prod.ext h1.symm rfl
    change (s, (H i (y i)).2) ∈ 𝒱 i
    rw [e]; exact (hVH i _ (hV i)).1
  have hNe : Nonempty (∀ i, Z i) := ⟨(hne ⟨0, le_rfl, one_pos⟩).choose.2⟩
  have hsub' : IsSubmersive (subPolyfold (isSubMPolyfold_of_isOpen T hW)) icoPolyfold ((fun a : diagPullback r => a.1.2) ∘ G) :=
    (isSubmersive_fst icoPolyfold (piPolyfold S)).restrict_isOpen hW hne
  have hTt := isTame_prod icoPolyfold (piPolyfold S) icoPolyfold_isTame (piPolyfold_isTame S hS).1
  have hloc := isLocalScDiffeo_val_of_isOpen hW (isSubMPolyfold_of_isOpen T hW)
  have h := himp.isTame_of_isSubmersive (IsLocalScDiffeo.isTame hloc hTt.1) icoPolyfold_isTame hsub' fun w => by
    rw [← IsLocalScDiffeo.degIndex_eq hloc w]
    exact ((hTt.2 w.1.1 w.1.2).trans (by rw [(piPolyfold_isTame S hS).2, add_zero])).symm
  exact ⟨h.1, fun a => (h.2.1 a).symm⟩

end Pullback

/-! ## 3. Several periodic orbits in manifolds -/

section Presentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [HasProperEmbedding E Q]

/-- **`Y(ℝ × Q, γ̄)` is the image of an open subset of `[0,1) × Z_D(ℝ × ℝᴺ)`** by the sc-smooth map `ℛ̃_* ∘ ⊕̄`, which preserves `r` and has
local sc-smooth sections. -/
theorem yq_presentation (D : DiskPair) (o : WeightedOrbit 𝓘(ℝ, E) Q) :
    ∃ (𝒱 : Set (Ico (0 : ℝ) 1 × ZD D (o.emb (chosenEmb_spec E Q)))) (π : Ico (0 : ℝ) 1 × ZD D (o.emb (chosenEmb_spec E Q)) → YQ D o),
      (izPolyfold D (o.emb (chosenEmb_spec E Q))).IsScSmoothOn (yqPolyfold D o) π 𝒱 ∧ (∀ q ∈ 𝒱, rQ (π q) = q.1) ∧
      ∀ y : YQ D o, ∃ (V : Set (YQ D o)) (H : YQ D o → Ico (0 : ℝ) 1 × ZD D (o.emb (chosenEmb_spec E Q))), y ∈ V ∧
        (yqPolyfold D o).IsScSmoothOn (izPolyfold D (o.emb (chosenEmb_spec E Q))) H V ∧ ∀ y ∈ V, H y ∈ 𝒱 ∧ π (H y) = y := by
  classical
  set hφ := chosenEmb_spec E Q
  have hβ := isCutoff_stdCutoff
  obtain ⟨F, O₁, h2, h3, h4, h5⟩ := exists_ambientRetraction o hφ
  obtain ⟨y₁, -⟩ := (isSubmersive_rQ (D := D) (o := o)).surjective ⟨0, le_rfl, one_pos⟩
  let 𝒱 : Set (Ico (0 : ℝ) 1 × ZD D (o.emb hφ)) := vSet D (o.emb hφ) ∩ glueBar hβ ⁻¹' valSet hβ O₁
  let π : Ico (0 : ℝ) 1 × ZD D (o.emb hφ) → YQ D o := fun q =>
    if h : F.mapYD D hβ (glueBar hβ q) ∈ valSet hβ (range (chosenEmb E Q)) then (embQEquiv hφ hβ).symm ⟨_, h⟩ else y₁
  have hπ : ∀ q, glueBar hβ q ∈ valSet hβ O₁ → embQ hφ hβ (π q) = F.mapYD D hβ (glueBar hβ q) := fun q hq => by
    have h := mapYD_mem_valSet hβ F h5 hq
    simp only [π, dif_pos h]; exact embQ_symm hφ hβ ⟨_, h⟩
  have h𝒱 : IsOpen 𝒱 := (isScSmoothOn_glueBar hβ).continuousOn.isOpen_inter_preimage isOpen_vSet (isOpen_valSet_emb hφ hβ h2 h3)
  refine ⟨𝒱, π, ?_, fun q hq => ?_, fun y => ?_⟩
  · refine (isScSmoothOn_into_yq_iff hφ hβ).2 ?_
    exact (IsScSmoothOn.comp (F.isScSmoothMap_mapYD hβ) ((isScSmoothOn_glueBar hβ).mono h𝒱 inter_subset_left) (mapsTo_univ _ _)).congr
      fun q hq => (hπ q hq.2).symm
  · rw [← rBarY_embQ hφ hβ, hπ q hq.2, F.rBarY_mapYD, rBarY_glueBar]
  · obtain ⟨O, L, h6, h7, h8⟩ := exists_coretraction hβ (embQ hφ hβ y)
    have hc : Continuous (embQ (D := D) (o := o) hφ hβ) := (isEmbedding_embQ hφ hβ).continuous
    refine ⟨embQ hφ hβ ⁻¹' O, fun y => L (embQ hφ hβ y), h6, IsScSmoothOn.comp h7
      ((isScSmoothMap_embQ hφ hβ).mono (h7.isOpen.preimage hc) (subset_univ _)) fun _ h => h, fun y hy => ?_⟩
    have e : glueBar hβ (L (embQ hφ hβ y)) = embQ hφ hβ y := (h8 _ hy).2
    have h9 : glueBar hβ (L (embQ hφ hβ y)) ∈ valSet hβ O₁ := by rw [e]; exact valSet_mono hβ h3 (embQ_mem hφ hβ y)
    refine ⟨⟨(h8 _ hy).1, h9⟩, embQ_injective hφ hβ ?_⟩
    rw [hπ _ h9, e, mapYD_eq_self hβ F h4 (embQ_mem hφ hβ y)]

end Presentation

section Several

variable {ι : Type w} [Finite ι] {E : ι → Type v} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] {Q : ι → Type u}
  [∀ i, TopologicalSpace (Q i)] [∀ i, ChartedSpace (E i) (Q i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, IsManifold 𝓘(ℝ, E i) ∞ (Q i)] [∀ i, HasProperEmbedding (E i) (Q i)] (D : ι → DiskPair)
  (o : ∀ i, WeightedOrbit 𝓘(ℝ, E i) (Q i))

/-- **The set `Y_𝐃(ℝ × Q, γ̄)` for several periodic orbits** (§3.6.4): the families `((y_i), r)`, `y_i ∈ Y_{D_i}(ℝ × Q_i, γ̄_i)`, with
`r̄(y_i) = r` for all `i`. -/
def YΓ : Set ((∀ i, YQ (D i) (o i)) × Ico (0 : ℝ) 1) := diagPullback fun i => rQ (D := D i) (o := o i)

instance yqPi_metrizable : TopologicalSpace.MetrizableSpace (∀ i, YQ (D i) (o i)) :=
  have := Fintype.ofFinite ι
  inferInstance

instance yqPi_paracompact : ParacompactSpace (∀ i, YQ (D i) (o i)) := paracompactSpace_of_metrizableSpace _

instance yqPiIco_paracompact : ParacompactSpace ((∀ i, YQ (D i) (o i)) × Ico (0 : ℝ) 1) := paracompactSpace_of_metrizableSpace _

instance yΓ_paracompact : ParacompactSpace (YΓ D o) := paracompactSpace_of_metrizableSpace _

instance yΓIco_paracompact : ParacompactSpace (YΓ D o × Ico (0 : ℝ) 1) := paracompactSpace_of_metrizableSpace _

instance decPi_paracompact : ParacompactSpace (∀ i, Ico (0 : ℝ) (1 / 4) × (D i).Angle) := paracompactSpace_pi fun i => decPolyfold (D i)

private lemma yΓ_spec : ∃ hA : ((piPolyfold fun i => yqPolyfold (D i) (o i)).prod icoPolyfold).IsSubMPolyfold (YΓ D o),
    IsSubmersive (subPolyfold hA) icoPolyfold (fun a : YΓ D o => a.1.2) ∧ (subPolyfold hA).IsTame ∧
      ∀ a : YΓ D o, (subPolyfold hA).degIndex a = icoPolyfold.degIndex a.1.2 := by
  choose 𝒱 π h1 h2 h3 using fun i => yq_presentation (D i) (o i)
  have i1 : ParacompactSpace (diagPullback fun i => rQ (D := D i) (o := o i)) := yΓ_paracompact D o
  have i2 : ParacompactSpace ((diagPullback fun i => rQ (D := D i) (o := o i)) × Ico (0 : ℝ) 1) := yΓIco_paracompact D o
  exact pullback_diag_spec (P := fun i => yqPolyfold (D i) (o i)) (r := fun i => rQ (D := D i) (o := o i)) (fun i => isSubmersive_rQ)
    (fun i => zdPolyfold (D i) ((o i).emb (chosenEmb_spec (E i) (Q i)))) (fun i => ⟨zdPolyfold_isTame, zdPolyfold_degIndex⟩) h1 h2 h3

/-- `Y_𝐃` is a sub-M-polyfold of `∏ Y_{D_i} × [0,1)`. -/
theorem isSubMPolyfold_yΓ : ((piPolyfold fun i => yqPolyfold (D i) (o i)).prod icoPolyfold).IsSubMPolyfold (YΓ D o) :=
  (yΓ_spec D o).choose

/-- **The M-polyfold `Y_𝐃(ℝ × Q, γ̄)` for several periodic orbits** (Theorem 3.68): the pull-back of `∏ r̄_i` by the diagonal. -/
def yΓPolyfold : MPolyfold (YΓ D o) := subPolyfold (isSubMPolyfold_yΓ D o)

/-- **Theorem 3.68.**  For several periodic orbits, glued with the same `r`:
1. `r̄_𝐃 : Y_𝐃 → [0,1)` is sc-smooth and submersive;
2. `ā_𝐃`, with the components `ā_i`, is sc-smooth: the decorated gluing parameters as a map into the product, and the components in the
coordinates of `𝔹_{D_i}`;
3. the components `Y_𝐃 → Y_{D_i}` are sc-smooth, and a map into `Y_𝐃` is sc-smooth iff its components are;
4. `Y_𝐃` is tame, and its degeneracy index is `1` for `r = 0` and `0` for `r > 0`, for any number of orbits. -/
theorem theorem_3_68 :
    ((yΓPolyfold D o).IsScSmoothMap icoPolyfold (fun a => a.1.2) ∧ IsSubmersive (yΓPolyfold D o) icoPolyfold (fun a => a.1.2)) ∧
    ((yΓPolyfold D o).IsScSmoothMap (piPolyfold fun i => decPolyfold (D i)) (fun a i => aDecQ (a.1.1 i)) ∧
      ∀ (i : ι) (x₀ : (D i).X.Dec) (y₀ : (D i).Y.Dec),
        (yΓPolyfold D o).IsScSmoothMap (scPolyfold (ScBanach.const ℂ)) fun a => GluePar.coord x₀ y₀ (aQ (a.1.1 i))) ∧
    ((∀ i, (yΓPolyfold D o).IsScSmoothMap (yqPolyfold (D i) (o i)) fun a => a.1.1 i) ∧
      ∀ {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {U : Set X} {f : X → YΓ D o}, IsOpen U →
        (P.IsScSmoothOn (yΓPolyfold D o) f U ↔ (∀ i, P.IsScSmoothOn (yqPolyfold (D i) (o i)) (fun x => (f x).1.1 i) U) ∧
          P.IsScSmoothOn icoPolyfold (fun x => (f x).1.2) U)) ∧
    ((yΓPolyfold D o).IsTame ∧ ∀ a, (yΓPolyfold D o).degIndex a = if (a.1.2 : ℝ) = 0 then 1 else 0) := by
  have h := (yΓ_spec D o).choose_spec
  have hval := subPolyfold_inclusion_isScSmooth (isSubMPolyfold_yΓ D o)
  have hc : ∀ i, (yΓPolyfold D o).IsScSmoothMap (yqPolyfold (D i) (o i)) fun a => a.1.1 i := fun i =>
    IsScSmoothOn.comp (isScSmoothMap_eval (fun i => yqPolyfold (D i) (o i)) i)
      (IsScSmoothOn.comp (isScSmoothMap_fst _ _) hval (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have ha : ∀ (i : ι) (x₀ : (D i).X.Dec) (y₀ : (D i).Y.Dec),
      (yΓPolyfold D o).IsScSmoothMap (scPolyfold (ScBanach.const ℂ)) fun a => GluePar.coord x₀ y₀ (aQ (a.1.1 i)) := fun i x₀ y₀ => by
    have h1 := isScSmoothMap_coord_aQ (o := o i) x₀ y₀
    have h2 := IsScSmoothOn.comp h1 (hc i) (mapsTo_univ _ _)
    exact h2
  have hr : (yΓPolyfold D o).IsScSmoothMap icoPolyfold (fun a => a.1.2) := h.1.isScSmoothMap
  refine ⟨⟨hr, h.1⟩, ⟨(isScSmoothOn_pi_iff isOpen_univ).2 fun i => IsScSmoothOn.comp isScSmoothMap_aDecQ (hc i)
    (mapsTo_univ _ _), ha⟩,
    ⟨hc, fun {X _ _ _ P U f} hU => ⟨fun hf => ⟨fun i => IsScSmoothOn.comp (hc i) hf (mapsTo_univ _ _),
      IsScSmoothOn.comp (f := f) hr hf (mapsTo_univ _ _)⟩, fun hf => isScSmoothOn_subPolyfold_of_val _
        (IsScSmoothOn.prodMk ((isScSmoothOn_pi_iff hU).2 hf.1) hf.2)⟩⟩, h.2.1, fun a => ?_⟩
  exact (h.2.2 a).trans (icoPolyfold_degIndex _)

end Several

end SFT
