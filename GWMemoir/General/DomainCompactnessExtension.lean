import GWMemoir.General.DomainCompactnessCovers
import GWMemoir.General.HolomorphicPlanes
import GWMemoir.General.DiskStructure
import GWMemoir.General.FiniteAutHolomorphic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Homeomorphisms of finite covers of the plane

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.2: a tool for the
compactness of the space of stable noded surfaces.

* `exists_homeomorph_extension`: a homeomorphism between the complements of finite sets in compact spaces
  extends, if the punctured neighbourhoods are connected.
* `PlaneCover q F D`: `q : V → ℂ ∪ ∞` is a cover with at most `D` sheets over `ℂ \ F`, with finite fibres.
* **`exists_subseq_homeomorph`**: among infinitely many noded surfaces with such maps, and with the marked
  and nodal points over `F ∪ ∞`, there are infinitely many which are homeomorphic over `ℂ ∪ ∞`, with the
  marked points and the nodal pairs.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Function

noncomputable section

namespace GWMemoir.General

/-! ## 1. Extension over finitely many points -/

section Extension

variable {V V' : Type} [TopologicalSpace V] [TopologicalSpace V'] [T2Space V] [T2Space V'] [CompactSpace V']

/-- The limit at one point. -/
private lemma exists_limit {S : Set V} {S' : Set V'} (hS : S.Finite) (hS' : S'.Finite) {h : V → V'}
    {h' : V' → V} (hc : ∀ y ∉ S, ContinuousAt h y) (hc' : ∀ y ∉ S', ContinuousAt h' y)
    (hm' : ∀ y ∉ S', h' y ∉ S) (hl : ∀ y ∉ S, h' (h y) = y) {s : V} (hs : s ∈ S)
    [NeBot (𝓝[≠] s)] (hcon : ∀ W ∈ 𝓝 s, ∃ U ∈ 𝓝 s, U ⊆ W ∧ IsPreconnected (U \ {s})) :
    ∃ t, Tendsto h (𝓝[≠] s) (𝓝 t) := by
  classical
  have key : ∀ O : V' → Set V', (∀ t, IsOpen (O t)) → (∀ t ∈ S', t ∈ O t) →
      (∀ t ∈ S', ∀ t' ∈ S', t ≠ t' → Disjoint (O t) (O t')) →
      ∃ t ∈ S', ∀ᶠ y in 𝓝[≠] s, h y ∈ O t := by
    intro O hO hO1 hO2
    set K : Set V' := (⋃ t ∈ S', O t)ᶜ with hK
    have hKc : IsCompact K := (isOpen_biUnion fun t _ => hO t).isClosed_compl.isCompact
    have hKS : ∀ y ∈ K, y ∉ S' := fun y hy h => hy (mem_iUnion₂.2 ⟨y, h, hO1 y h⟩)
    have hK' : IsCompact (h' '' K) := hKc.image_of_continuousOn fun y hy =>
      (hc' y (hKS y hy)).continuousWithinAt
    have hW : (h' '' K)ᶜ ∩ (S \ {s})ᶜ ∈ 𝓝 s := by
      refine inter_mem (hK'.isClosed.isOpen_compl.mem_nhds ?_)
        ((hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
      rintro ⟨y, hy, hys⟩
      exact hm' y (hKS y hy) (hys ▸ hs)
    obtain ⟨U, hU, hUW, hUc⟩ := hcon _ hW
    have hUS : ∀ y ∈ U \ {s}, y ∉ S := fun y hy h => (hUW hy.1).2 ⟨h, hy.2⟩
    have hUO : h '' (U \ {s}) ⊆ ⋃ t ∈ S', O t := by
      rintro _ ⟨y, hy, rfl⟩
      by_contra h1
      exact (hUW hy.1).1 ⟨h y, h1, hl y (hUS y hy)⟩
    have hUn : (U \ {s}) ∈ 𝓝[≠] s := by
      rw [sdiff_eq]; exact inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin
    obtain ⟨y₀, hy₀⟩ := Filter.nonempty_of_mem hUn
    obtain ⟨t, ht, h1⟩ := mem_iUnion₂.1 (hUO (mem_image_of_mem h hy₀))
    refine ⟨t, ht, ?_⟩
    have h2 : h '' (U \ {s}) ⊆ O t := by
      refine IsPreconnected.subset_left_of_subset_union (hO t)
        (isOpen_biUnion fun t' (_ : t' ∈ S' \ {t}) => hO t') ?_ ?_ ⟨_, mem_image_of_mem h hy₀, h1⟩
        (hUc.image h fun y hy => (hc y (hUS y hy)).continuousWithinAt)
      · exact disjoint_iUnion₂_right.2 fun t' ht' => hO2 t ht t' ht'.1 (Ne.symm ht'.2)
      · intro y hy
        obtain ⟨t', ht', h3⟩ := mem_iUnion₂.1 (hUO hy)
        by_cases h4 : t' = t
        · exact Or.inl (h4 ▸ h3)
        · exact Or.inr (mem_iUnion₂.2 ⟨t', ⟨ht', h4⟩, h3⟩)
    filter_upwards [hUn] with y hy using h2 (mem_image_of_mem h hy)
  obtain ⟨O, hO1, hO2⟩ := hS'.t2_separation
  obtain ⟨t, ht, h1⟩ := key O (fun t => (hO1 t).2) (fun t _ => (hO1 t).1)
    fun t ht t' ht' hne => hO2 ht ht' hne
  refine ⟨t, fun N hN => ?_⟩
  obtain ⟨N', hN', hN'o, htN⟩ := mem_nhds_iff.1 hN
  obtain ⟨t₁, ht₁, h2⟩ := key (fun t' => if t' = t then O t' ∩ N' else O t') (fun t' => by
      split_ifs
      exacts [(hO1 t').2.inter hN'o, (hO1 t').2])
    (fun t' _ => by
      split_ifs with h
      exacts [⟨(hO1 t').1, h ▸ htN⟩, (hO1 t').1])
    fun a ha b hb hne => (hO2 ha hb hne).mono (by
      split_ifs
      exacts [inter_subset_left, Subset.rfl]) (by
      split_ifs
      exacts [inter_subset_left, Subset.rfl])
  have h3 : t₁ = t := by
    by_contra hne
    simp only [if_neg hne] at h2
    obtain ⟨y, hy, hy'⟩ := (h1.and h2).exists
    exact disjoint_left.1 (hO2 ht ht₁ (Ne.symm hne)) hy hy'
  subst h3
  simp only [if_pos] at h2
  exact h2.mono fun y hy => hN' hy.2

private lemma dense_compl_finite {W : Type} [TopologicalSpace W] [T2Space W]
    (hne : ∀ s : W, NeBot (𝓝[≠] s)) {S : Set W} (hS : S.Finite) : Dense Sᶜ := by
  have := hne
  rw [compl_eq_univ_sdiff]
  exact dense_univ.sdiff_finite hS

/-- **A homeomorphism between the complements of finite sets extends.** -/
theorem exists_homeomorph_extension [CompactSpace V] {S : Set V} {S' : Set V'} (hS : S.Finite)
    (hS' : S'.Finite) {h : V → V'} {h' : V' → V} (hc : ∀ y ∉ S, ContinuousAt h y)
    (hc' : ∀ y ∉ S', ContinuousAt h' y) (hm : ∀ y ∉ S, h y ∉ S') (hm' : ∀ y ∉ S', h' y ∉ S)
    (hl : ∀ y ∉ S, h' (h y) = y) (hr : ∀ y ∉ S', h (h' y) = y)
    (hne : ∀ s : V, NeBot (𝓝[≠] s)) (hne' : ∀ s : V', NeBot (𝓝[≠] s))
    (hcon : ∀ s : V, ∀ W ∈ 𝓝 s, ∃ U ∈ 𝓝 s, U ⊆ W ∧ IsPreconnected (U \ {s}))
    (hcon' : ∀ s : V', ∀ W ∈ 𝓝 s, ∃ U ∈ 𝓝 s, U ⊆ W ∧ IsPreconnected (U \ {s})) :
    ∃ H : V ≃ₜ V', ∀ y ∉ S, H y = h y := by
  classical
  -- one direction
  have one : ∀ {V V' : Type} [TopologicalSpace V] [TopologicalSpace V'] [T2Space V] [T2Space V']
      [CompactSpace V'] {S : Set V} {S' : Set V'} (_ : S.Finite) (_ : S'.Finite) {h : V → V'} {h' : V' → V}
      (_ : ∀ y ∉ S, ContinuousAt h y) (_ : ∀ y ∉ S', ContinuousAt h' y) (_ : ∀ y ∉ S', h' y ∉ S)
      (_ : ∀ y ∉ S, h' (h y) = y) (_ : ∀ s : V, NeBot (𝓝[≠] s))
      (_ : ∀ s : V, ∀ W ∈ 𝓝 s, ∃ U ∈ 𝓝 s, U ⊆ W ∧ IsPreconnected (U \ {s})),
      ∃ H : V → V', Continuous H ∧ ∀ y ∉ S, H y = h y := by
    intro V V' _ _ _ _ _ S S' hS hS' h h' hc hc' hm' hl hne hcon
    have h1 : ∀ s, ∃ t, Tendsto h (𝓝[≠] s) (𝓝 t) := fun s => by
      by_cases hs : s ∈ S
      · have := hne s; exact exists_limit hS hS' hc hc' hm' hl hs (hcon s)
      · exact ⟨h s, (hc s hs).tendsto.mono_left nhdsWithin_le_nhds⟩
    choose T hT using h1
    have hTh : ∀ y ∉ S, T y = h y := fun y hy => by
      have := hne y
      exact tendsto_nhds_unique (hT y) ((hc y hy).tendsto.mono_left nhdsWithin_le_nhds)
    refine ⟨T, continuous_iff_continuousAt.2 fun y => ?_, hTh⟩
    refine continuousAt_iff_punctured_nhds.2 ((hT y).congr' ?_)
    have h2 : (S \ {y})ᶜ ∈ 𝓝 y := (hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with z hz hz'
    exact (hTh z fun h => hz ⟨h, hz'⟩).symm
  obtain ⟨H, hH, hHh⟩ := one hS hS' hc hc' hm' hl hne hcon
  obtain ⟨H', hH', hHh'⟩ := one hS' hS hc' hc hm hr hne' hcon'
  have hd : Dense Sᶜ := dense_compl_finite hne hS
  have hd' : Dense S'ᶜ := dense_compl_finite hne' hS'
  have e1 : H' ∘ H = id := Continuous.ext_on hd (hH'.comp hH) continuous_id fun y hy => by
    rw [comp_apply, hHh y hy, hHh' _ (hm y hy), hl y hy]; rfl
  have e2 : H ∘ H' = id := Continuous.ext_on hd' (hH.comp hH') continuous_id fun y hy => by
    rw [comp_apply, hHh' y hy, hHh _ (hm' y hy), hr y hy]; rfl
  exact ⟨⟨⟨H, H', congrFun e1, congrFun e2⟩, hH, hH'⟩, hHh⟩

end Extension

/-! ## 2. Covers of the plane -/

/-- **A finite cover of `ℂ \ F`**, extended to a map to `ℂ ∪ ∞` with finite fibres. -/
structure PlaneCover {V : Type} [TopologicalSpace V] (q : V → OnePoint ℂ) (F : Set ℂ) (D : ℕ) : Prop where
  cont : Continuous q
  cover : IsCoveringMapOn q (((↑) : ℂ → OnePoint ℂ) '' Fᶜ)
  finite : ∀ z, (q ⁻¹' {z}).Finite
  card : ∀ z ∈ ((↑) : ℂ → OnePoint ℂ) '' Fᶜ, (q ⁻¹' {z}).ncard ≤ D

/-- A homeomorphism of the plane. -/
lemma PlaneCover.comp_homeomorph {V : Type} [TopologicalSpace V] {q : V → OnePoint ℂ} {F F' : Set ℂ}
    {D : ℕ} (h : PlaneCover q F D) (Ψ : ℂ ≃ₜ ℂ) (hΨ : Ψ '' F' = F) :
    PlaneCover (Ψ.onePointCongr.symm ∘ q) F' D := by
  have hs : ∀ z : OnePoint ℂ, z ∈ ((↑) : ℂ → OnePoint ℂ) '' F'ᶜ ↔
      Ψ.onePointCongr z ∈ ((↑) : ℂ → OnePoint ℂ) '' Fᶜ := by
    intro z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨Ψ w, fun h1 => hw (by
        rw [← hΨ] at h1
        obtain ⟨w', hw', h2⟩ := h1
        exact Ψ.injective h2 ▸ hw'), rfl⟩
    · rintro ⟨w, hw, h1⟩
      refine ⟨Ψ.symm w, fun h2 => hw (by rw [← hΨ]; exact ⟨_, h2, Ψ.apply_symm_apply w⟩), ?_⟩
      apply Ψ.onePointCongr.injective
      rw [← h1]
      exact congrArg ((↑) : ℂ → OnePoint ℂ) (Ψ.apply_symm_apply w)
  have hfib : ∀ z, (Ψ.onePointCongr.symm ∘ q) ⁻¹' {z} = q ⁻¹' {Ψ.onePointCongr z} := fun z => by
    ext y
    simp only [mem_preimage, comp_apply, mem_singleton_iff]
    exact Ψ.onePointCongr.toEquiv.symm_apply_eq
  refine ⟨Ψ.onePointCongr.symm.continuous.comp h.cont, ?_, fun z => ?_, fun z hz => ?_⟩
  · refine (h.cover.homeomorph_comp Ψ.onePointCongr.symm).mono fun z hz => ?_
    exact ((hs z).1 hz)
  · rw [hfib]; exact h.finite _
  · rw [hfib]; exact h.card _ ((hs z).1 hz)

/-- The points which are not over `ℂ \ F` are finitely many. -/
lemma PlaneCover.finite_special {V : Type} [TopologicalSpace V] {q : V → OnePoint ℂ} {F : Set ℂ} {D : ℕ}
    (h : PlaneCover q F D) (hF : F.Finite) : {y | q y ∉ ((↑) : ℂ → OnePoint ℂ) '' Fᶜ}.Finite := by
  have h1 : {y | q y ∉ ((↑) : ℂ → OnePoint ℂ) '' Fᶜ} ⊆
      ⋃ z ∈ insert OnePoint.infty (((↑) : ℂ → OnePoint ℂ) '' F), q ⁻¹' {z} := by
    intro y hy
    refine mem_iUnion₂.2 ⟨q y, ?_, rfl⟩
    rcases hz : q y with _ | z
    · exact Or.inl rfl
    · refine Or.inr ⟨z, ?_, rfl⟩
      by_contra h2
      exact hy ⟨z, h2, hz.symm⟩
  exact (((hF.image _).insert _).biUnion fun z _ => h.finite z).subset h1

variable {m : ℕ}

/-- An isomorphism of the covers of `ℂ \ F` extends to the surfaces. -/
theorem exists_homeomorph_of_coverIso {Y Y' : NodalSurface m} {q : Y.S → OnePoint ℂ}
    {q' : Y'.S → OnePoint ℂ} {F : Set ℂ} {D : ℕ} (hF : F.Finite) (hq : PlaneCover q F D)
    (hq' : PlaneCover q' F D) {h : Y.S → Y'.S} {h' : Y'.S → Y.S}
    (H : CoverIso q q' (((↑) : ℂ → OnePoint ℂ) '' Fᶜ) h h') :
    ∃ Φ : Y.S ≃ₜ Y'.S, ∀ y, q' (Φ y) = q y := by
  have hS := hq.finite_special hF
  have hS' := hq'.finite_special hF
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_extension hS hS' (h := h) (h' := h')
    (fun y hy => H.cont y (not_not.1 hy)) (fun y hy => H.cont' y (not_not.1 hy))
    (fun y hy => not_not.2 (by rw [H.proj y (not_not.1 hy)]; exact not_not.1 hy))
    (fun y hy => not_not.2 (by rw [H.proj' y (not_not.1 hy)]; exact not_not.1 hy))
    (fun y hy => H.left y (not_not.1 hy)) (fun y hy => H.right y (not_not.1 hy))
    (fun y => neBot_punctured y) (fun y => neBot_punctured y)
    (fun s W hW => by obtain ⟨V, h1, h2, -, h3⟩ := exists_punctured_nhd hW; exact ⟨V, h1, h2, h3⟩)
    (fun s W hW => by obtain ⟨V, h1, h2, -, h3⟩ := exists_punctured_nhd hW; exact ⟨V, h1, h2, h3⟩)
  refine ⟨Φ, fun y => congrFun (Continuous.ext_on (s := {y | q y ∉ ((↑) : ℂ → OnePoint ℂ) '' Fᶜ}ᶜ) ?_
    (hq'.cont.comp Φ.continuous) hq.cont fun y hy => ?_) y⟩
  · exact dense_compl_finite (fun y => neBot_punctured y) hS
  · rw [comp_apply, hΦ y hy]; exact H.proj y (not_not.1 hy)

/-- **Finitely many covers with marked points and nodal pairs.** -/
theorem exists_subseq_homeomorph {F : Set ℂ} (hF : F.Finite) {D : ℕ} (Y : ℕ → NodalSurface m)
    (q : ∀ n, (Y n).S → OnePoint ℂ) (hq : ∀ n, PlaneCover (q n) F D)
    (hmark : ∀ n l, q n ((Y n).marked l) ∉ ((↑) : ℂ → OnePoint ℂ) '' Fᶜ)
    (hnode : ∀ n, ∀ x ∈ nodalPts (Y n), q n x ∉ ((↑) : ℂ → OnePoint ℂ) '' Fᶜ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n k, ∃ Φ : (Y (φ n)).S ≃ₜ (Y (φ k)).S,
      (∀ y, q (φ k) (Φ y) = q (φ n) y) ∧ (∀ l, Φ ((Y (φ n)).marked l) = (Y (φ k)).marked l) ∧
        Sym2.map Φ '' (Y (φ n)).nodes = (Y (φ k)).nodes := by
  classical
  have hne : ∀ n, Nonempty (Y n).S := fun n => by
    obtain ⟨x⟩ := (Y n).connected.toNonempty; exact ⟨Quot.out x⟩
  obtain ⟨φ, hφ, h⟩ := exists_subseq_coverIso_plane OnePoint.isOpenEmbedding_coe hF (fun n => (Y n).S) q
    (fun n => (hq n).cover) D fun n z hz => ⟨(hq n).finite z, (hq n).card z hz⟩
  have h1 : ∀ k, ∃ Φ : (Y (φ 0)).S ≃ₜ (Y (φ k)).S, ∀ y, q (φ k) (Φ y) = q (φ 0) y := fun k => by
    obtain ⟨g, g', H⟩ := h 0 k
    exact exists_homeomorph_of_coverIso hF (hq _) (hq _) H
  choose Φ hΦ using h1
  -- the special points in the first surface
  let T : Set (Y (φ 0)).S := {y | q (φ 0) y ∉ ((↑) : ℂ → OnePoint ℂ) '' Fᶜ}
  have hT : T.Finite := (hq _).finite_special hF
  have : Finite T := hT
  have hTs : ∀ k (y : (Y (φ k)).S), q (φ k) y ∉ ((↑) : ℂ → OnePoint ℂ) '' Fᶜ → (Φ k).symm y ∈ T :=
    fun k y hy => by
      change q (φ 0) _ ∉ _
      rw [← hΦ k, Homeomorph.apply_symm_apply]; exact hy
  let code : ℕ → (Fin m → T) × Set (Sym2 T) := fun k =>
    (fun l => ⟨(Φ k).symm ((Y (φ k)).marked l), hTs k _ (hmark _ l)⟩,
      {e | Sym2.map (fun x : T => Φ k x.1) e ∈ (Y (φ k)).nodes})
  obtain ⟨ψ, c, hψ, hc⟩ := exists_subseq_const code
  have hnodes : ∀ k, (Y (φ (ψ k))).nodes = Sym2.map (fun x : T => Φ (ψ k) x.1) '' c.2 := by
    intro k
    rw [← hc k]
    ext e
    constructor
    · intro he
      induction e using Sym2.ind with
      | h x y =>
        obtain ⟨hx, hy⟩ := mem_nodalPts_of_mem_nodes he
        have e1 : Sym2.map (fun x : T => Φ (ψ k) x.1)
            s(⟨(Φ (ψ k)).symm x, hTs _ x (hnode _ x hx)⟩, ⟨(Φ (ψ k)).symm y, hTs _ y (hnode _ y hy)⟩) =
            s(x, y) := by
          rw [Sym2.map_mk]
          exact congrArg₂ (fun a b => s(a, b)) ((Φ (ψ k)).apply_symm_apply x)
            ((Φ (ψ k)).apply_symm_apply y)
        exact ⟨_, (congrArg (· ∈ (Y (φ (ψ k))).nodes) e1).mpr he, e1⟩
    · rintro ⟨e', he', rfl⟩; exact he'
  have hmarks : ∀ k l, (Y (φ (ψ k))).marked l = Φ (ψ k) (c.1 l).1 := fun k l => by
    rw [← hc k]; exact ((Φ (ψ k)).apply_symm_apply _).symm
  refine ⟨fun k => φ (ψ k), hφ.comp hψ, fun n k => ⟨(Φ (ψ n)).symm.trans (Φ (ψ k)), fun y => ?_,
    fun l => ?_, ?_⟩⟩
  · change q _ (Φ (ψ k) ((Φ (ψ n)).symm y)) = _
    rw [hΦ, ← hΦ (ψ n), Homeomorph.apply_symm_apply]
  · change Φ (ψ k) ((Φ (ψ n)).symm _) = _
    rw [hmarks n, hmarks k, Homeomorph.symm_apply_apply]
  · rw [hnodes n, hnodes k, image_image]
    refine image_congr fun e _ => ?_
    rw [Sym2.map_map]
    congr 1
    funext x
    exact congrArg (Φ (ψ k)) ((Φ (ψ n)).symm_apply_apply x.1)

end GWMemoir.General
