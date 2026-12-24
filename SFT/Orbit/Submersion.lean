import Polyfold.Chapter2.FibredProduct
import Polyfold.Chapter2.SubMPolyfold
import Polyfold.Chapter2.TangentMap
import Polyfold.Chapter5.BumpFunctions
import Polyfold.Chapter5.DenseSmoothPoints

/-!
Fish–Hofer, *Polyfold and SFT Notes I* (arXiv 1806.07025), §2.4: Definition 2.21, Remark 2.22,
Propositions 2.23, 2.25, 2.26, 2.27, 2.28, Corollary 2.29.

# Submersive maps between M-polyfolds

## The text, paraphrased

(Definition 2.21) An sc-smooth surjective map `p : X → Y` between M-polyfolds is *submersive* if every
point `(x₀, p(x₀))` of the graph has an open neighbourhood `𝒰 ⊆ X × Y` with an sc-smooth
`ρ : 𝒰 → 𝒰` of the form `ρ(x, y) = (ρ̄(x, y), y)`, `ρ ∘ ρ = ρ`, `ρ(𝒰) = 𝒰 ∩ Gr(p)`.  (Remark 2.22)
`p(ρ̄(x, y)) = y` and `ρ̄(x, p(x)) = x`.

## What is formalized

* `SFT.IsSubmersive P Q p` (**Definition 2.21**), `SFT.IsSubmersive.exists_rhoBar` (**Remark 2.22**) and
  the converse `SFT.IsSubmersive.of_rhoBar`: the retraction is given by `ρ̄` alone, with
  `p(ρ̄(x, y)) = y` and `ρ̄(x, p(x)) = x`.
* `SFT.isSubmersive_fst`, `SFT.isSubmersive_snd` (**Proposition 2.23**), `SFT.isSubmersive_id`.
* `SFT.IsSubmersive.comp_isLocalScDiffeo`: if `j : W → X` is a local sc-diffeomorphism and `p ∘ j` is onto,
  then `p ∘ j` is submersive; `SFT.IsSubmersive.restrict_isOpen`: the case of an open subset `𝒱 ⊆ X`.
* `SFT.IsSubmersive.isSubMPolyfold_fibredProduct`, `SFT.IsSubmersive.isSubmersive_fibredProduct_snd`,
  `SFT.IsSubmersive.proposition_2_26` (**Proposition 2.26**).
* `SFT.IsSubmersive.exists_section`: through every smooth point there is a local sc-smooth section
  (**Proposition 2.25**); `SFT.IsSubmersive.isSubMPolyfold_fiber` (**Proposition 2.27**);
  `SFT.IsSubmersive.degIndex_le_of_mem_smoothSet` (**Proposition 2.28**) and
  `SFT.IsSubmersive.degIndex_le` (**Corollary 2.29**): `d_Y(p(x)) ≤ d_X(x)` for every `x` with `p(x)`
  smooth; `SFT.IsSubmersive.degIndex_le_of_smoothSet_eq_univ` is the case that all points of `Y` are
  smooth, as in a finite-dimensional manifold with boundary and corners.
* `SFT.IsSubmersive.prodMap`: products of submersive maps are submersive (used in *Notes II*, §3.6.4), and
  `SFT.IsSubmersive.comp`: compositions.

## Choices made

* The paracompactness of products and of subspaces is an instance argument, as in the book library; it is
  supplied by `Polyfold.MPolyfold.paracompactSpace_prod` and `Polyfold.MPolyfold.paracompactSpace_subtype`.
* `ρ` is a total function `X × Y → X × Y`; only its values on `𝒰` matter.
-/

set_option autoImplicit false

open Set Filter Topology Function
open Polyfold Polyfold.MPolyfold

noncomputable section

namespace SFT

/-! ### Constant maps -/

section Const

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {S : MPolyfold Z}
  {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}

/-- The constant map at a smooth point is sc-smooth.  (Also in `Chapter6/IntervalEndInclusion.lean`; restated
to keep the imports small.) -/
theorem isScSmoothOn_const {x : X} (hx : x ∈ P.smoothSet) {U : Set Z} (hU : IsOpen U) :
    S.IsScSmoothOn P (fun _ : Z => x) U := by
  obtain ⟨ψ, hψ, hxψ⟩ := P.exists_isChart_mem_source x
  have hsm : ψ x ∈ ψ.model.E.smooth := ψ.model.E.mem_smooth_iff.2 fun k =>
    (P.mem_levelSet_iff hψ hxψ).1 (mem_iInter.1 hx k)
  refine IsScSmoothOn.of_exists_charts hU continuousOn_const fun z hz => ?_
  obtain ⟨φ, hφ, hzφ⟩ := S.exists_isChart_mem_source z
  refine ⟨φ, ψ, U ∩ φ.source, hφ, hψ, hU.inter φ.isOpen_source, ⟨hz, hzφ⟩, subset_rfl,
    fun _ _ => hxψ, fun _ _ => ψ.mapsTo_model x hxψ, fun R _ => ?_⟩
  exact isScSmooth_const_of_mem_smooth R.isScDomain hsm

/-- Sc-smooth maps send smooth points to smooth points. -/
theorem mem_smoothSet_of_isScSmoothOn {f : Z → X} {U : Set Z} (hf : S.IsScSmoothOn P f U) {z : Z}
    (hz : z ∈ U) (hs : z ∈ S.smoothSet) : f z ∈ P.smoothSet :=
  mem_iInter.2 fun m => hf.mapsTo_levelSet m ⟨hz, mem_iInter.1 hs m⟩

end Const

/-! ### Definition 2.21 -/

section Def

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (P : MPolyfold X)
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] (Q : MPolyfold Y)
  [ParacompactSpace (X × Y)]

/-- **Definition 2.21** (*Notes I*): `p : X → Y` has the **submersion property** (is **submersive**) if it is sc-smooth and
surjective and every `(x₀, p(x₀))` has an open neighbourhood `𝒰 ⊆ X × Y` and an sc-smooth `ρ : 𝒰 → 𝒰` of the
form `ρ(x, y) = (ρ̄(x, y), y)` with `ρ ∘ ρ = ρ` and `ρ(𝒰) = 𝒰 ∩ Gr(p)`. -/
structure IsSubmersive (p : X → Y) : Prop where
  isScSmoothMap : P.IsScSmoothMap Q p
  surjective : Surjective p
  exists_retraction : ∀ x₀ : X, ∃ (𝒰 : Set (X × Y)) (ρ : X × Y → X × Y), IsOpen 𝒰 ∧ (x₀, p x₀) ∈ 𝒰 ∧
    MapsTo ρ 𝒰 𝒰 ∧ (P.prod Q).IsScSmoothOn (P.prod Q) ρ 𝒰 ∧ (∀ q ∈ 𝒰, (ρ q).2 = q.2) ∧
    (∀ q ∈ 𝒰, ρ (ρ q) = ρ q) ∧ ρ '' 𝒰 = 𝒰 ∩ {q | q.2 = p q.1}

variable {P Q} {p : X → Y}

/-- **Remark 2.22** (*Notes I*): the first component `ρ̄` of the retraction satisfies `p(ρ̄(x, y)) = y` and
`ρ̄(x, p(x)) = x`. -/
theorem IsSubmersive.exists_rhoBar (h : IsSubmersive P Q p) (x₀ : X) :
    ∃ (𝒰 : Set (X × Y)) (r : X × Y → X), IsOpen 𝒰 ∧ (x₀, p x₀) ∈ 𝒰 ∧
      (P.prod Q).IsScSmoothOn P r 𝒰 ∧ (∀ q ∈ 𝒰, (r q, q.2) ∈ 𝒰) ∧ (∀ q ∈ 𝒰, p (r q) = q.2) ∧
      ∀ x, (x, p x) ∈ 𝒰 → r (x, p x) = x := by
  obtain ⟨𝒰, ρ, ho, hx, hm, hs, h2, hi, him⟩ := h.exists_retraction x₀
  have hpair : ∀ q ∈ 𝒰, ((ρ q).1, q.2) = ρ q := fun q hq => Prod.ext rfl (h2 q hq).symm
  refine ⟨𝒰, fun q => (ρ q).1, ho, hx,
    IsScSmoothOn.comp (isScSmoothMap_fst P Q) hs (mapsTo_univ _ _), fun q hq => ?_, fun q hq => ?_,
    fun x hxU => ?_⟩
  · rw [hpair q hq]; exact hm hq
  · have h1 : ρ q ∈ 𝒰 ∩ {q | q.2 = p q.1} := him ▸ mem_image_of_mem ρ hq
    rw [← h2 q hq]; exact h1.2.symm
  · have h1 : (x, p x) ∈ ρ '' 𝒰 := him ▸ ⟨hxU, rfl⟩
    obtain ⟨q, hq, hqx⟩ := h1
    have h3 := hi q hq
    rw [hqx] at h3
    exact congrArg Prod.fst h3

/-- The converse of Remark 2.22: a map `ρ̄ : 𝒰 → X` with `(ρ̄(x, y), y) ∈ 𝒰`, `p(ρ̄(x, y)) = y` and
`ρ̄(x, p(x)) = x` around every point of the graph makes `p` submersive. -/
theorem IsSubmersive.of_rhoBar (hp : P.IsScSmoothMap Q p) (hsurj : Surjective p)
    (h : ∀ x₀ : X, ∃ (𝒰 : Set (X × Y)) (r : X × Y → X), IsOpen 𝒰 ∧ (x₀, p x₀) ∈ 𝒰 ∧
      (P.prod Q).IsScSmoothOn P r 𝒰 ∧ (∀ q ∈ 𝒰, (r q, q.2) ∈ 𝒰) ∧ (∀ q ∈ 𝒰, p (r q) = q.2) ∧
      ∀ x, (x, p x) ∈ 𝒰 → r (x, p x) = x) : IsSubmersive P Q p where
  isScSmoothMap := hp
  surjective := hsurj
  exists_retraction x₀ := by
    obtain ⟨𝒰, r, ho, hx, hs, hm, hpr, hfix⟩ := h x₀
    have hid : ∀ q ∈ 𝒰, r (r q, q.2) = r q := fun q hq => by
      have h1 := hm q hq
      rw [← hpr q hq] at h1 ⊢
      exact hfix _ h1
    refine ⟨𝒰, fun q => (r q, q.2), ho, hx, hm,
      IsScSmoothOn.prodMk hs ((isScSmoothMap_snd P Q).mono ho (subset_univ _)), fun _ _ => rfl,
      fun q hq => Prod.ext (hid q hq) rfl, ?_⟩
    ext q
    constructor
    · rintro ⟨q', hq', rfl⟩
      exact ⟨hm q' hq', (hpr q' hq').symm⟩
    · rintro ⟨hq, hqp⟩
      have hqp' : q.2 = p q.1 := hqp
      have hq' : q = (q.1, p q.1) := Prod.ext rfl hqp'
      refine ⟨q, hq, Prod.ext ?_ rfl⟩
      rw [hq'] at hq ⊢
      exact hfix _ hq

/-- The neighbourhood `𝒰` can be taken inside any given open neighbourhood `𝒪` of `(x₀, p(x₀))`. -/
theorem IsSubmersive.exists_rhoBar_subset (h : IsSubmersive P Q p) (x₀ : X) {𝒪 : Set (X × Y)}
    (h𝒪 : IsOpen 𝒪) (hx₀ : (x₀, p x₀) ∈ 𝒪) :
    ∃ (𝒰 : Set (X × Y)) (r : X × Y → X), IsOpen 𝒰 ∧ (x₀, p x₀) ∈ 𝒰 ∧ 𝒰 ⊆ 𝒪 ∧
      (P.prod Q).IsScSmoothOn P r 𝒰 ∧ (∀ q ∈ 𝒰, (r q, q.2) ∈ 𝒰) ∧ (∀ q ∈ 𝒰, p (r q) = q.2) ∧
      ∀ x, (x, p x) ∈ 𝒰 → r (x, p x) = x := by
  obtain ⟨𝒰, r, ho, hx, hs, hm, hpr, hfix⟩ := h.exists_rhoBar x₀
  have hc : ContinuousOn (fun q : X × Y => (r q, q.2)) 𝒰 := hs.continuousOn.prodMk continuousOn_snd
  have ho' : IsOpen ((𝒰 ∩ 𝒪) ∩ (fun q : X × Y => (r q, q.2)) ⁻¹' 𝒪) :=
    (hc.mono inter_subset_left).isOpen_inter_preimage (ho.inter h𝒪) h𝒪
  refine ⟨_, r, ho', ⟨⟨hx, hx₀⟩, ?_⟩, fun q hq => hq.1.2, hs.mono ho' fun q hq => hq.1.1,
    fun q hq => ⟨⟨hm q hq.1.1, hq.2⟩, ?_⟩, fun q hq => hpr q hq.1.1, fun x hx => hfix x hx.1.1⟩
  · change (r (x₀, p x₀), p x₀) ∈ 𝒪
    rw [hfix x₀ hx]; exact hx₀
  · change (r (r q, q.2), q.2) ∈ 𝒪
    have h1 := hm q hq.1.1
    have h2 : r (r q, q.2) = r q := by
      rw [← hpr q hq.1.1] at h1 ⊢; exact hfix _ h1
    rw [h2]; exact hq.2

end Def

/-! ### Proposition 2.23: projections of products -/

section Proj

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (P : MPolyfold X)
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] (Q : MPolyfold Y)
  [ParacompactSpace (X × Y)]

/-- **Proposition 2.23** (*Notes I*): the projection `X × Y → X` is submersive, with
`ρ((x, y), x') = ((x', y), x')`. -/
theorem isSubmersive_fst [ParacompactSpace ((X × Y) × X)] [Nonempty Y] :
    IsSubmersive (P.prod Q) P (Prod.fst : X × Y → X) := by
  refine IsSubmersive.of_rhoBar (isScSmoothMap_fst P Q) Prod.fst_surjective fun _ =>
    ⟨univ, fun q => (q.2, q.1.2), isOpen_univ, mem_univ _, ?_, fun _ _ => mem_univ _, fun _ _ => rfl,
      fun _ _ => rfl⟩
  exact IsScSmoothOn.prodMk (isScSmoothMap_snd (P.prod Q) P)
    (IsScSmoothOn.comp (isScSmoothMap_snd P Q) (isScSmoothMap_fst (P.prod Q) P) (mapsTo_univ _ _))

/-- **Proposition 2.23** (*Notes I*), for the other factor. -/
theorem isSubmersive_snd [ParacompactSpace ((X × Y) × Y)] [Nonempty X] :
    IsSubmersive (P.prod Q) Q (Prod.snd : X × Y → Y) := by
  refine IsSubmersive.of_rhoBar (isScSmoothMap_snd P Q) Prod.snd_surjective fun _ =>
    ⟨univ, fun q => (q.1.1, q.2), isOpen_univ, mem_univ _, ?_, fun _ _ => mem_univ _, fun _ _ => rfl,
      fun _ _ => rfl⟩
  exact IsScSmoothOn.prodMk
    (IsScSmoothOn.comp (isScSmoothMap_fst P Q) (isScSmoothMap_fst (P.prod Q) Q) (mapsTo_univ _ _))
    (isScSmoothMap_snd (P.prod Q) Q)

/-- The identity is submersive. -/
theorem isSubmersive_id [ParacompactSpace (X × X)] : IsSubmersive P P (id : X → X) :=
  IsSubmersive.of_rhoBar isScSmoothMap_id surjective_id fun _ =>
    ⟨univ, Prod.snd, isOpen_univ, mem_univ _, isScSmoothMap_snd P P, fun _ _ => mem_univ _,
      fun _ _ => rfl, fun _ _ => rfl⟩

end Proj

/-! ### Open subsets and local sc-diffeomorphisms -/

section LocalDiffeo

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y}
  [ParacompactSpace (X × Y)]
  {W : Type*} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {S : MPolyfold W}
  [ParacompactSpace (W × Y)] {p : X → Y}

/-- If `p` is submersive, `j : W → X` is a local sc-diffeomorphism and `p ∘ j` is surjective, then `p ∘ j` is
submersive: with a local inverse `h` of `j` the retraction is `(w, y) ↦ h(ρ̄(j(w), y))`. -/
theorem IsSubmersive.comp_isLocalScDiffeo (h : IsSubmersive P Q p) {j : W → X}
    (hj : S.IsLocalScDiffeo P j) (hsurj : Surjective (p ∘ j)) : IsSubmersive S Q (p ∘ j) := by
  have hjs : S.IsScSmoothMap P j := hj.isScSmoothMap
  refine IsSubmersive.of_rhoBar (h.isScSmoothMap.comp hjs) hsurj fun w₀ => ?_
  obtain ⟨U, V, k, hw₀, hd⟩ := hj w₀
  have hVo : IsOpen V := hd.isScSmoothOn_inv.isOpen
  have hUo : IsOpen U := hd.isScSmoothOn.isOpen
  obtain ⟨𝒰, r, ho, hx, hsub, hs, hm, hpr, hfix⟩ := h.exists_rhoBar_subset (j w₀)
    (hVo.prod isOpen_univ) (⟨hd.mapsTo hw₀, mem_univ _⟩ : (j w₀, p (j w₀)) ∈ V ×ˢ univ)
  have hjc : Continuous j := continuousOn_univ.1 hjs.continuousOn
  have hrV : ∀ q ∈ 𝒰, r q ∈ V := fun q hq => (hsub (hm q hq)).1
  have hWo : IsOpen ({q : W × Y | q.1 ∈ U ∧ (j q.1, q.2) ∈ 𝒰}) :=
    (hUo.preimage continuous_fst).inter
      (ho.preimage ((hjc.comp continuous_fst).prodMk continuous_snd))
  have hJ : (S.prod Q).IsScSmoothOn (P.prod Q) (fun q : W × Y => (j q.1, q.2))
      {q : W × Y | q.1 ∈ U ∧ (j q.1, q.2) ∈ 𝒰} :=
    (IsScSmoothOn.prodMk (IsScSmoothOn.comp hjs (isScSmoothMap_fst S Q) (mapsTo_univ _ _))
      (isScSmoothMap_snd S Q)).mono hWo (subset_univ _)
  refine ⟨_, fun q => k (r (j q.1, q.2)), hWo, ⟨hw₀, hx⟩, ?_, fun q hq => ⟨?_, ?_⟩, fun q hq => ?_,
    fun w hw => ?_⟩
  · exact IsScSmoothOn.comp hd.isScSmoothOn_inv (IsScSmoothOn.comp hs hJ fun q hq => hq.2)
      fun q hq => hrV _ hq.2
  · exact hd.mapsTo_inv (hrV _ hq.2)
  · change (j (k (r (j q.1, q.2))), q.2) ∈ 𝒰
    rw [hd.right_inv _ (hrV _ hq.2)]; exact hm _ hq.2
  · change p (j (k (r (j q.1, q.2)))) = q.2
    rw [hd.right_inv _ (hrV _ hq.2)]; exact hpr _ hq.2
  · change k (r (j w, p (j w))) = w
    rw [hfix _ hw.2, hd.left_inv _ hw.1]

/-- An open subset is a sub-M-polyfold (`r = id`). -/
theorem isSubMPolyfold_of_isOpen (P : MPolyfold X) {𝒱 : Set X} (h𝒱 : IsOpen 𝒱) : P.IsSubMPolyfold 𝒱 :=
  fun a ha => ⟨𝒱, h𝒱, ha, id, mapsTo_id _, isScSmoothMap_id.mono h𝒱 (subset_univ _), fun _ _ => rfl, by
    rw [image_id, inter_self]⟩

omit [ParacompactSpace (X × Y)] [ParacompactSpace (W × Y)] in
/-- The inclusion of an open subset is a local sc-diffeomorphism. -/
theorem isLocalScDiffeo_val_of_isOpen {𝒱 : Set X} (h𝒱 : IsOpen 𝒱) [ParacompactSpace 𝒱]
    (hA : P.IsSubMPolyfold 𝒱) : (subPolyfold hA).IsLocalScDiffeo P (Subtype.val : 𝒱 → X) := by
  classical
  intro a
  have hk : ∀ x ∈ 𝒱, ((if hx : x ∈ 𝒱 then (⟨x, hx⟩ : 𝒱) else a : 𝒱) : X) = x := fun x hx => by
    rw [dif_pos hx]
  refine ⟨univ, 𝒱, fun x => if hx : x ∈ 𝒱 then ⟨x, hx⟩ else a, mem_univ _,
    ⟨subPolyfold_inclusion_isScSmooth hA, ?_, fun x _ => x.2, fun _ _ => mem_univ _,
      fun x _ => Subtype.ext (hk _ x.2), fun x hx => hk x hx⟩⟩
  exact isScSmoothOn_subPolyfold_of_val hA
    ((isScSmoothMap_id.mono h𝒱 (subset_univ _)).congr fun x hx => (hk x hx).symm)

/-- **The projection of an open subset**: if `p : X → Y` is submersive, `𝒱 ⊆ X` is open and `p(𝒱) = Y`, then
`p|_𝒱` is submersive. -/
theorem IsSubmersive.restrict_isOpen (h : IsSubmersive P Q p) {𝒱 : Set X} (h𝒱 : IsOpen 𝒱)
    [ParacompactSpace 𝒱] [ParacompactSpace (𝒱 × Y)] (hsurj : ∀ y, ∃ x ∈ 𝒱, p x = y) :
    IsSubmersive (subPolyfold (isSubMPolyfold_of_isOpen P h𝒱)) Q (fun x : 𝒱 => p x) :=
  h.comp_isLocalScDiffeo (isLocalScDiffeo_val_of_isOpen h𝒱 _) fun y => by
    obtain ⟨x, hx, hxy⟩ := hsurj y
    exact ⟨⟨x, hx⟩, hxy⟩

end LocalDiffeo

/-! ### Proposition 2.26: fibred products -/

section Fibred

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y}
  {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {S : MPolyfold Z}
  [ParacompactSpace (X × Y)] [ParacompactSpace (X × Z)] {p : X → Y} {f : Z → Y}

/-- **Proposition 2.26** (*Notes I*), first part: for `p : X → Y` submersive and `f : Z → Y` sc-smooth the fibred
product `X ₚ×_f Z` is a sub-M-polyfold of `X × Z`, with the local retraction
`σ(x, z) = (ρ̄(x, f(z)), z)`. -/
theorem IsSubmersive.isSubMPolyfold_fibredProduct (h : IsSubmersive P Q p) (hf : S.IsScSmoothMap Q f) :
    (P.prod S).IsSubMPolyfold (fibredProduct p f) := by
  rintro ⟨x₀, z₀⟩ h0
  have h0' : p x₀ = f z₀ := h0
  obtain ⟨𝒰, r, ho, hx, hs, hm, hpr, hfix⟩ := h.exists_rhoBar x₀
  have hfc : Continuous f := continuousOn_univ.1 hf.continuousOn
  have hVo : IsOpen {q : X × Z | (q.1, f q.2) ∈ 𝒰} :=
    ho.preimage (continuous_fst.prodMk (hfc.comp continuous_snd))
  have hJ : (P.prod S).IsScSmoothOn (P.prod Q) (fun q : X × Z => (q.1, f q.2))
      {q : X × Z | (q.1, f q.2) ∈ 𝒰} :=
    (IsScSmoothOn.prodMk (isScSmoothMap_fst P S)
      (IsScSmoothOn.comp hf (isScSmoothMap_snd P S) (mapsTo_univ _ _))).mono hVo (subset_univ _)
  refine ⟨_, hVo, by change (x₀, f z₀) ∈ 𝒰; rw [← h0']; exact hx, fun q => (r (q.1, f q.2), q.2),
    fun q hq => hm _ hq, ?_, fun q hq => ?_, ?_⟩
  · exact IsScSmoothOn.prodMk (IsScSmoothOn.comp hs hJ fun q hq => hq)
      ((isScSmoothMap_snd P S).mono hVo (subset_univ _))
  · refine Prod.ext ?_ rfl
    change r (r (q.1, f q.2), f q.2) = r (q.1, f q.2)
    have h1 := hm _ hq
    have h2 := hpr _ hq
    dsimp only at h1 h2
    have h3 := hfix (r (q.1, f q.2)) (by rw [h2]; exact h1)
    rwa [h2] at h3
  · ext q
    constructor
    · rintro ⟨q', hq', rfl⟩
      exact ⟨hpr _ hq', hm _ hq'⟩
    · rintro ⟨hq1, hq2⟩
      have hq1' : p q.1 = f q.2 := hq1
      refine ⟨q, hq2, Prod.ext ?_ rfl⟩
      have h1 : (q.1, f q.2) ∈ 𝒰 := hq2
      change r (q.1, f q.2) = q.1
      rw [← hq1'] at h1 ⊢
      exact hfix _ h1

/-- **Proposition 2.26** (*Notes I*), second part: `pr₂ : X ₚ×_f Z → Z` is submersive, with the retraction
`((x, z), z') ↦ ((ρ̄(x, f(z')), z'), z')`. -/
theorem IsSubmersive.isSubmersive_fibredProduct_snd (h : IsSubmersive P Q p)
    (hf : S.IsScSmoothMap Q f) [ParacompactSpace (fibredProduct p f)]
    [ParacompactSpace (fibredProduct p f × Z)] (hA : (P.prod S).IsSubMPolyfold (fibredProduct p f)) :
    IsSubmersive (subPolyfold hA) S (fun a : fibredProduct p f => (a : X × Z).2) := by
  classical
  have hval := subPolyfold_inclusion_isScSmooth hA
  have hfst : (subPolyfold hA).IsScSmoothMap P (fun a : fibredProduct p f => (a : X × Z).1) :=
    IsScSmoothOn.comp (isScSmoothMap_fst P S) hval (mapsTo_univ _ _)
  refine IsSubmersive.of_rhoBar (IsScSmoothOn.comp (isScSmoothMap_snd P S) hval (mapsTo_univ _ _))
    (fun z => ?_) fun a₀ => ?_
  · obtain ⟨x, hx⟩ := h.surjective (f z)
    exact ⟨⟨(x, z), hx⟩, rfl⟩
  obtain ⟨𝒰, r, ho, hx, hs, hm, hpr, hfix⟩ := h.exists_rhoBar (a₀ : X × Z).1
  have hfc : Continuous f := continuousOn_univ.1 hf.continuousOn
  have hWo : IsOpen {q : fibredProduct p f × Z | ((q.1 : X × Z).1, f q.2) ∈ 𝒰} :=
    ho.preimage (((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk
      (hfc.comp continuous_snd))
  have hJ : ((subPolyfold hA).prod S).IsScSmoothOn (P.prod Q)
      (fun q : fibredProduct p f × Z => ((q.1 : X × Z).1, f q.2))
      {q : fibredProduct p f × Z | ((q.1 : X × Z).1, f q.2) ∈ 𝒰} :=
    (IsScSmoothOn.prodMk (IsScSmoothOn.comp hfst (isScSmoothMap_fst _ S) (mapsTo_univ _ _))
      (IsScSmoothOn.comp hf (isScSmoothMap_snd _ S) (mapsTo_univ _ _))).mono hWo (subset_univ _)
  set k : fibredProduct p f × Z → fibredProduct p f := fun q =>
    if hq : p (r ((q.1 : X × Z).1, f q.2)) = f q.2 then ⟨(r ((q.1 : X × Z).1, f q.2), q.2), hq⟩ else a₀
    with hk
  have hkv : ∀ q ∈ {q : fibredProduct p f × Z | ((q.1 : X × Z).1, f q.2) ∈ 𝒰},
      ((k q : fibredProduct p f) : X × Z) = (r ((q.1 : X × Z).1, f q.2), q.2) := fun q hq => by
    rw [hk]; dsimp only; rw [dif_pos (hpr _ hq)]
  refine ⟨_, k, hWo, ?_, ?_, fun q hq => ?_, fun q hq => ?_, fun a ha => Subtype.ext ?_⟩
  · change ((a₀ : X × Z).1, f (a₀ : X × Z).2) ∈ 𝒰
    rw [← show p (a₀ : X × Z).1 = f (a₀ : X × Z).2 from a₀.2]; exact hx
  · refine isScSmoothOn_subPolyfold_of_val hA (IsScSmoothOn.congr ?_ fun q hq => (hkv q hq).symm)
    exact IsScSmoothOn.prodMk (IsScSmoothOn.comp hs hJ fun q hq => hq)
      ((isScSmoothMap_snd _ S).mono hWo (subset_univ _))
  · change ((k q : X × Z).1, f q.2) ∈ 𝒰
    rw [hkv q hq]; exact hm _ hq
  · rw [hkv q hq]
  · rw [hkv _ ha]
    refine Prod.ext ?_ rfl
    have h1 : ((a : X × Z).1, f (a : X × Z).2) ∈ 𝒰 := ha
    have h2 : p (a : X × Z).1 = f (a : X × Z).2 := a.2
    change r ((a : X × Z).1, f (a : X × Z).2) = (a : X × Z).1
    rw [← h2] at h1 ⊢
    exact hfix _ h1

/-- **Proposition 2.26** (*Notes I*): for `p : X → Y` submersive and `f : Z → Y` sc-smooth, `X ₚ×_f Z` is a
sub-M-polyfold of `X × Z` and `pr₂ : X ₚ×_f Z → Z` is submersive. -/
theorem IsSubmersive.proposition_2_26 (h : IsSubmersive P Q p) (hf : S.IsScSmoothMap Q f)
    [ParacompactSpace (fibredProduct p f)] [ParacompactSpace (fibredProduct p f × Z)] :
    ∃ hA : (P.prod S).IsSubMPolyfold (fibredProduct p f),
      IsSubmersive (subPolyfold hA) S (fun a : fibredProduct p f => (a : X × Z).2) :=
  ⟨h.isSubMPolyfold_fibredProduct hf, h.isSubmersive_fibredProduct_snd hf _⟩

end Fibred

/-! ### Propositions 2.25, 2.27, 2.28 and Corollary 2.29 -/

section Fiber

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y}
  [ParacompactSpace (X × Y)] {p : X → Y}

/-- **Proposition 2.25** (*Notes I*): through every smooth point `x₀` there is a local sc-smooth section
`ψ(y) = ρ̄(x₀, y)` of a submersive map. -/
theorem IsSubmersive.exists_section (h : IsSubmersive P Q p) {x₀ : X} (hx₀ : x₀ ∈ P.smoothSet) :
    ∃ (V : Set Y) (ψ : Y → X), IsOpen V ∧ p x₀ ∈ V ∧ Q.IsScSmoothOn P ψ V ∧ (∀ y ∈ V, p (ψ y) = y) ∧
      ψ (p x₀) = x₀ := by
  obtain ⟨𝒰, r, ho, hx, hs, -, hpr, hfix⟩ := h.exists_rhoBar x₀
  have hVo : IsOpen {y : Y | (x₀, y) ∈ 𝒰} := ho.preimage (Continuous.prodMk_right x₀)
  refine ⟨_, fun y => r (x₀, y), hVo, hx, ?_, fun y hy => hpr _ hy, hfix _ hx⟩
  exact IsScSmoothOn.comp hs (IsScSmoothOn.prodMk (isScSmoothOn_const hx₀ hVo)
    (isScSmoothMap_id.mono hVo (subset_univ _))) fun y hy => hy

omit [ParacompactSpace (X × Y)] in
/-- The retraction `ψ ∘ p` of a local section: `ψ(V)` is a sub-M-polyfold sc-diffeomorphic to `V`. -/
theorem isSubMPolyfold_image_section (hp : P.IsScSmoothMap Q p) {V : Set Y} {ψ : Y → X}
    (hψ : Q.IsScSmoothOn P ψ V) (hpψ : ∀ y ∈ V, p (ψ y) = y) : P.IsSubMPolyfold (ψ '' V) := by
  have hpc : Continuous p := continuousOn_univ.1 hp.continuousOn
  have ho : IsOpen (p ⁻¹' V) := hψ.isOpen.preimage hpc
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨p ⁻¹' V, ho, by rw [mem_preimage, hpψ y hy]; exact hy, ψ ∘ p, fun x hx => ?_,
    IsScSmoothOn.comp hψ (hp.mono ho (subset_univ _)) fun x hx => hx, fun x hx => ?_, ?_⟩
  · change p (ψ (p x)) ∈ V
    rw [hpψ _ hx]; exact hx
  · simp only [Function.comp_apply, hpψ _ hx]
  · ext x
    constructor
    · rintro ⟨x', hx', rfl⟩
      exact ⟨⟨p x', hx', rfl⟩, by change p (ψ (p x')) ∈ V; rw [hpψ _ hx']; exact hx'⟩
    · rintro ⟨⟨y', hy', rfl⟩, hx⟩
      exact ⟨ψ y', hx, by simp only [Function.comp_apply, hpψ _ hy']⟩

omit [ParacompactSpace (X × Y)] in
/-- For a local sc-smooth section `ψ : V → X` of an sc-smooth map, `d_Y(y) ≤ d_X(ψ(y))` on `V`. -/
theorem degIndex_le_of_section (hp : P.IsScSmoothMap Q p) {V : Set Y} {ψ : Y → X}
    (hψ : Q.IsScSmoothOn P ψ V) (hpψ : ∀ y ∈ V, p (ψ y) = y) {y : Y} (hy : y ∈ V) :
    Q.degIndex y ≤ P.degIndex (ψ y) := by
  classical
  have hA := isSubMPolyfold_image_section hp hψ hpψ
  have := P.paracompactSpace_subtype (ψ '' V)
  set g : Y → ψ '' V := fun y' => if h : y' ∈ V then ⟨ψ y', mem_image_of_mem ψ h⟩ else
    ⟨ψ y, mem_image_of_mem ψ hy⟩ with hg
  have hgv : ∀ y' ∈ V, ((g y' : ψ '' V) : X) = ψ y' := fun y' hy' => by
    rw [hg]; dsimp only; rw [dif_pos hy']
  have hd : Q.IsScDiffeoOn (subPolyfold hA) g (fun a : ψ '' V => p a) V univ := by
    refine ⟨isScSmoothOn_subPolyfold_of_val hA (hψ.congr fun y' hy' => (hgv y' hy').symm),
      hp.comp (subPolyfold_inclusion_isScSmooth hA), fun _ _ => mem_univ _, fun a _ => ?_,
      fun y' hy' => by rw [hgv y' hy', hpψ _ hy'], fun a _ => Subtype.ext ?_⟩
    · obtain ⟨_, ⟨y', hy', rfl⟩⟩ := a
      change p (ψ y') ∈ V
      rw [hpψ _ hy']; exact hy'
    · obtain ⟨_, ⟨y', hy', rfl⟩⟩ := a
      change ((g (p (ψ y')) : ψ '' V) : X) = ψ y'
      rw [hpψ _ hy', hgv _ hy']
  rw [proposition_2_4_4 hd hy, ← hgv y hy]
  exact lemma_2_4_6 hA (g y)

/-- **Proposition 2.27** (*Notes I*): the fibre of a submersive map over a smooth point is a sub-M-polyfold,
with the local retraction `x ↦ ρ̄(x, y₀)`. -/
theorem IsSubmersive.isSubMPolyfold_fiber (h : IsSubmersive P Q p) {y₀ : Y} (hy₀ : y₀ ∈ Q.smoothSet) :
    P.IsSubMPolyfold (p ⁻¹' {y₀}) := by
  rintro x₀ rfl
  obtain ⟨𝒰, r, ho, hx, hs, hm, hpr, hfix⟩ := h.exists_rhoBar x₀
  have hVo : IsOpen {x : X | (x, p x₀) ∈ 𝒰} := ho.preimage (Continuous.prodMk_left (p x₀))
  refine ⟨_, hVo, hx, fun x => r (x, p x₀), fun x hx => hm _ hx, ?_, fun x hx => ?_, ?_⟩
  · exact IsScSmoothOn.comp hs (IsScSmoothOn.prodMk (isScSmoothMap_id.mono hVo (subset_univ _))
      (isScSmoothOn_const hy₀ hVo)) fun x hx => hx
  · have h1 := hm _ hx
    have h2 : p (r (x, p x₀)) = p x₀ := hpr _ hx
    dsimp only at h1 ⊢
    have h3 := hfix (r (x, p x₀)) (by rw [h2]; exact h1)
    rwa [h2] at h3
  · ext x
    constructor
    · rintro ⟨x', hx', rfl⟩
      exact ⟨hpr _ hx', hm _ hx'⟩
    · rintro ⟨hx1, hx2⟩
      have hx1' : p x = p x₀ := hx1
      have hx2' : (x, p x₀) ∈ 𝒰 := hx2
      refine ⟨x, hx2, ?_⟩
      change r (x, p x₀) = x
      rw [← hx1'] at hx2' ⊢
      exact hfix _ hx2'

/-- **Proposition 2.28** (*Notes I*): `d_Y(p(x)) ≤ d_X(x)` at the smooth points `x` of `X`, for `p` submersive. -/
theorem IsSubmersive.degIndex_le_of_mem_smoothSet (h : IsSubmersive P Q p) {x : X}
    (hx : x ∈ P.smoothSet) : Q.degIndex (p x) ≤ P.degIndex x := by
  obtain ⟨V, ψ, -, hxV, hψ, hpψ, hψx⟩ := h.exists_section hx
  have := degIndex_le_of_section h.isScSmoothMap hψ hpψ hxV
  rwa [hψx] at this

/-- **Corollary 2.29** (*Notes I*), in the form its proof gives: `d_Y(p(x)) ≤ d_X(x)` at every `x` with
`p(x)` a smooth point, for `p` submersive (`x` itself need not be smooth). -/
theorem IsSubmersive.degIndex_le (h : IsSubmersive P Q p) {x : X} (hx : p x ∈ Q.smoothSet) :
    Q.degIndex (p x) ≤ P.degIndex x := by
  obtain ⟨𝒰, r, ho, hx𝒰, hs, -, hpr, hfix⟩ := h.exists_rhoBar x
  have hVo : IsOpen {x' : X | (x', p x) ∈ 𝒰} := ho.preimage (Continuous.prodMk_left (p x))
  have hσ : P.IsScSmoothOn P (fun x' => r (x', p x)) {x' : X | (x', p x) ∈ 𝒰} :=
    IsScSmoothOn.comp hs (IsScSmoothOn.prodMk (isScSmoothMap_id.mono hVo (subset_univ _))
      (isScSmoothOn_const hx hVo)) fun x' hx' => hx'
  have hcont : Tendsto (fun x' => r (x', p x)) (𝓝 x) (𝓝 x) := by
    have := hσ.continuousOn.continuousAt (hVo.mem_nhds hx𝒰)
    rw [ContinuousAt, hfix _ hx𝒰] at this
    exact this
  have hev : ∀ᶠ x' in 𝓝 x, x' ∈ {x' : X | (x', p x) ∈ 𝒰} ∧ P.degIndex (r (x', p x)) ≤ P.degIndex x :=
    (Filter.Eventually.and (hVo.mem_nhds hx𝒰)) (hcont.eventually (lemma_2_4_3 P x))
  have hfr : ∃ᶠ x' in 𝓝 x, x' ∈ P.smoothSet := mem_closure_iff_frequently.1 (P.dense_smoothSet x)
  obtain ⟨x', hx's, hx'V, hle⟩ := (hfr.and_eventually hev).exists
  have h1 := h.degIndex_le_of_mem_smoothSet (mem_smoothSet_of_isScSmoothOn hσ hx'V hx's)
  rw [hpr _ hx'V] at h1
  exact h1.trans hle

/-- **Corollary 2.29** (*Notes I*): if all points of `Y` are smooth (for instance a finite-dimensional manifold with
boundary and corners), then `d_Y(p(x)) ≤ d_X(x)` for all `x ∈ X`. -/
theorem IsSubmersive.degIndex_le_of_smoothSet_eq_univ (h : IsSubmersive P Q p)
    (hQ : Q.smoothSet = univ) (x : X) : Q.degIndex (p x) ≤ P.degIndex x :=
  h.degIndex_le (by rw [hQ]; exact mem_univ _)

end Fiber

/-! ### Products and compositions -/

section Products

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y}
  [ParacompactSpace (X × Y)] {p : X → Y}
  {X' : Type*} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {P' : MPolyfold X'}
  {Y' : Type*} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {Q' : MPolyfold Y'}
  [ParacompactSpace (X' × Y')] {p' : X' → Y'}

/-- **Products of submersive maps are submersive** (used without comment in *Notes II*, §3.6.4): the retraction is
`((x, x'), (y, y')) ↦ ((ρ̄(x, y), ρ̄'(x', y')), (y, y'))`. -/
theorem IsSubmersive.prodMap [ParacompactSpace (X × X')] [ParacompactSpace (Y × Y')]
    [ParacompactSpace ((X × X') × (Y × Y'))] (h : IsSubmersive P Q p) (h' : IsSubmersive P' Q' p') :
    IsSubmersive (P.prod P') (Q.prod Q') (Prod.map p p') := by
  have hfst := isScSmoothMap_fst P P'
  have hsnd := isScSmoothMap_snd P P'
  refine IsSubmersive.of_rhoBar
    (IsScSmoothOn.prodMk (IsScSmoothOn.comp h.isScSmoothMap hfst (mapsTo_univ _ _))
      (IsScSmoothOn.comp h'.isScSmoothMap hsnd (mapsTo_univ _ _)))
    (h.surjective.prodMap h'.surjective) fun x₀ => ?_
  obtain ⟨𝒰, r, ho, hx, hs, hm, hpr, hfix⟩ := h.exists_rhoBar x₀.1
  obtain ⟨𝒰', r', ho', hx', hs', hm', hpr', hfix'⟩ := h'.exists_rhoBar x₀.2
  have hcA : Continuous fun q : (X × X') × (Y × Y') => (q.1.1, q.2.1) := by fun_prop
  have hcB : Continuous fun q : (X × X') × (Y × Y') => (q.1.2, q.2.2) := by fun_prop
  have hWo : IsOpen {q : (X × X') × (Y × Y') | (q.1.1, q.2.1) ∈ 𝒰 ∧ (q.1.2, q.2.2) ∈ 𝒰'} :=
    (ho.preimage hcA).inter (ho'.preimage hcB)
  have e1 := isScSmoothMap_fst (P.prod P') (Q.prod Q')
  have e2 := isScSmoothMap_snd (P.prod P') (Q.prod Q')
  have hA : ((P.prod P').prod (Q.prod Q')).IsScSmoothMap (P.prod Q)
      fun q : (X × X') × (Y × Y') => (q.1.1, q.2.1) :=
    IsScSmoothOn.prodMk (IsScSmoothOn.comp hfst e1 (mapsTo_univ _ _))
      (IsScSmoothOn.comp (isScSmoothMap_fst Q Q') e2 (mapsTo_univ _ _))
  have hB : ((P.prod P').prod (Q.prod Q')).IsScSmoothMap (P'.prod Q')
      fun q : (X × X') × (Y × Y') => (q.1.2, q.2.2) :=
    IsScSmoothOn.prodMk (IsScSmoothOn.comp hsnd e1 (mapsTo_univ _ _))
      (IsScSmoothOn.comp (isScSmoothMap_snd Q Q') e2 (mapsTo_univ _ _))
  refine ⟨_, fun q => (r (q.1.1, q.2.1), r' (q.1.2, q.2.2)), hWo, ⟨hx, hx'⟩, ?_,
    fun q hq => ⟨hm _ hq.1, hm' _ hq.2⟩, fun q hq => Prod.ext (hpr _ hq.1) (hpr' _ hq.2),
    fun x hx => Prod.ext (hfix _ hx.1) (hfix' _ hx.2)⟩
  exact IsScSmoothOn.prodMk
    (IsScSmoothOn.comp hs (hA.mono hWo (subset_univ _)) fun q hq => hq.1)
    (IsScSmoothOn.comp hs' (hB.mono hWo (subset_univ _)) fun q hq => hq.2)

/-- Compositions of submersive maps are submersive, with the retraction
`(x, z) ↦ ρ̄_p(x, ρ̄_q(p(x), z))`. -/
theorem IsSubmersive.comp {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z]
    {S : MPolyfold Z} [ParacompactSpace (Y × Z)] [ParacompactSpace (X × Z)] {q : Y → Z}
    (hq : IsSubmersive Q S q) (hp : IsSubmersive P Q p) : IsSubmersive P S (q ∘ p) := by
  have hpc : Continuous p := continuousOn_univ.1 hp.isScSmoothMap.continuousOn
  refine IsSubmersive.of_rhoBar (hq.isScSmoothMap.comp hp.isScSmoothMap)
    (hq.surjective.comp hp.surjective) fun x₀ => ?_
  obtain ⟨𝒰, r, ho, hx, hs, hm, hpr, hfix⟩ := hp.exists_rhoBar x₀
  obtain ⟨𝒲, t, ho', hx', hs', hm', hpr', hfix'⟩ := hq.exists_rhoBar (p x₀)
  have hJ0 : (P.prod S).IsScSmoothMap (Q.prod S) fun a : X × Z => (p a.1, a.2) :=
    IsScSmoothOn.prodMk (IsScSmoothOn.comp hp.isScSmoothMap (isScSmoothMap_fst P S)
      (mapsTo_univ _ _)) (isScSmoothMap_snd P S)
  have hAo : IsOpen {a : X × Z | (p a.1, a.2) ∈ 𝒲} :=
    ho'.preimage ((hpc.comp continuous_fst).prodMk continuous_snd)
  have ht : (P.prod S).IsScSmoothOn Q (fun a : X × Z => t (p a.1, a.2))
      {a : X × Z | (p a.1, a.2) ∈ 𝒲} :=
    IsScSmoothOn.comp hs' (hJ0.mono hAo (subset_univ _)) fun a ha => ha
  have hK : (P.prod S).IsScSmoothOn (P.prod Q) (fun a : X × Z => (a.1, t (p a.1, a.2)))
      {a : X × Z | (p a.1, a.2) ∈ 𝒲} :=
    IsScSmoothOn.prodMk ((isScSmoothMap_fst P S).mono hAo (subset_univ _)) ht
  have hBo : IsOpen ({a : X × Z | (p a.1, a.2) ∈ 𝒲} ∩
      (fun a : X × Z => (a.1, t (p a.1, a.2))) ⁻¹' 𝒰) :=
    hK.continuousOn.isOpen_inter_preimage hAo ho
  -- `t(p(ρ̄(x, y)), z) = y` for `y = t(p(x), z)`
  have ht2 : ∀ a : X × Z, (p a.1, a.2) ∈ 𝒲 → t (t (p a.1, a.2), a.2) = t (p a.1, a.2) := by
    intro a ha
    have h1 := hm' _ ha
    have h2 := hpr' _ ha
    dsimp only at h1 h2
    have h3 := hfix' (t (p a.1, a.2)) (by rw [h2]; exact h1)
    rwa [h2] at h3
  refine ⟨_, fun a => r (a.1, t (p a.1, a.2)), hBo, ⟨hx', ?_⟩,
    IsScSmoothOn.comp hs (hK.mono hBo inter_subset_left) fun a ha => ha.2, fun a ha => ⟨?_, ?_⟩,
    fun a ha => ?_, fun x hxB => ?_⟩
  · change (x₀, t (p x₀, q (p x₀))) ∈ 𝒰
    rw [hfix' _ hx']; exact hx
  · change (p (r (a.1, t (p a.1, a.2))), a.2) ∈ 𝒲
    rw [hpr _ ha.2]; exact hm' _ ha.1
  · change (r (a.1, t (p a.1, a.2)), t (p (r (a.1, t (p a.1, a.2))), a.2)) ∈ 𝒰
    rw [hpr _ ha.2]
    change (r (a.1, t (p a.1, a.2)), t (t (p a.1, a.2), a.2)) ∈ 𝒰
    rw [ht2 a ha.1]; exact hm _ ha.2
  · change q (p (r (a.1, t (p a.1, a.2)))) = a.2
    rw [hpr _ ha.2]; exact hpr' _ ha.1
  · have h1 : t (p x, q (p x)) = p x := hfix' _ hxB.1
    have h2 : (x, t (p x, q (p x))) ∈ 𝒰 := hxB.2
    change r (x, t (p x, q (p x))) = x
    rw [h1] at h2 ⊢
    exact hfix _ h2

end Products

end SFT
