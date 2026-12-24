import GWMemoir.General.StabilizationMap
import GWMemoir.General.CompactnessContractionFamily
import GWMemoir.General.CompactnessContractionGluing
import GWMemoir.General.GenusInvariance
import GWMemoir.General.GenusTorus
import GWMemoir.General.IndexVectorFields

/-!
# Stabilization: existence

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, the discussion of the map
`forget` before Lemma 2.17: a noded Riemann surface with `2g + m ≥ 3` becomes stable after its unstable
components are removed one after the other.

## Main results

* `arithGenus_attachMarked`, `ncard_attachMarked`, **`StabilizesTo.arithGenus_eq`**, **`StabilizesTo.ncard_eq`**: the
  arithmetic genus and the numbers of the marked points do not change.
* `attachMarked γ y`: the marked surface `γ` with a sphere attached at `y`; `isContraction_attachMarked`: the
  contraction of this sphere.
* `exists_iso_attachMarked`: a marked surface with an unstable sphere is of this form.
* `IsContraction.admissible`, `StabilizesTo.admissible`; `StabilizesTo.trans`.
* **`exists_stabilizesTo`**: the existence of the stabilization for `2g + m ≥ 3`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir.General

open MarkedSurface

variable {L : Type}

/-! ## 1. Contractions in terms of states -/

/-- A contraction of a spherical component, in terms of the states. -/
theorem isContraction_of_state {α γ : MarkedSurface L} {C : Set α.X.S} {E : γ.X.S → α.X.S}
    (hE : IsHolEmb γ.X α.X E) (hC : ∃ x, C = connectedComponent x) (hs : SimplyConnectedSpace C)
    (hn : ((α.marks ∪ nodalPts α.X) ∩ C).ncard ≤ 2) (h : γ.state.map E = α.state.contract C) :
    IsContraction α γ C E where
  comp := hC
  unstable := Or.inl ⟨hs, hn⟩
  smooth x := (hE.hol x).contMDiffAt
  injective := hE.inj
  range_eq := by
    have h1 : E '' univ = univ \ C := congrArg NodalState.U h
    rwa [image_univ, ← compl_eq_univ_sdiff] at h1
  holo x := (hE.hol x).holo
  nodes := congrArg NodalState.N h
  marks := congrFun (congrArg NodalState.P h)

lemma MarkedSurface.Iso.state_map {α β : MarkedSurface L} (g : MarkedSurface.Iso α β) : α.state.map g.φ = β.state := by
  ext1
  · change g.φ '' univ = univ
    rw [image_univ]; exact range_eq_univ.2 g.φ.surjective
  · exact g.1.nodes
  · exact funext g.2

/-- Contractions and isomorphisms. -/
theorem IsContraction.iso_left {α β γ : MarkedSurface L} {C : Set β.X.S} {E : γ.X.S → β.X.S}
    (h : IsContraction β γ C E) (g : MarkedSurface.Iso β α) : IsContraction α γ (g.φ '' C) (g.φ ∘ E) := by
  have hg : IsHolEmb β.X α.X g.φ := isHolEmb_iso g.1
  obtain ⟨hs, hn⟩ := h.simplyConnected
  obtain ⟨x, rfl⟩ := h.comp
  refine isContraction_of_state (hg.comp h.isHolEmb) ⟨g.φ x, hg.image_component x⟩ ?_ ?_ ?_
  · rw [hg.image_component x]; exact (hg.simplyConnected_iff x).2 hs
  · have h1 : α.marks ∪ nodalPts α.X = g.φ '' (β.marks ∪ nodalPts β.X) := by
      rw [← sp_state, ← sp_state, ← g.state_map, NodalState.sp_map]
    rw [h1, ← image_inter hg.inj, ncard_image_of_injective _ hg.inj]; exact hn
  · rw [← NodalState.map_map, h.state_eq, NodalState.map_contract hg.inj, g.state_map]

/-- An isomorphism before a stabilization. -/
theorem MarkedSurface.StabilizesTo.iso_left {α β γ : MarkedSurface L} {E : γ.X.S → β.X.S}
    (h : StabilizesTo β γ E) (g : MarkedSurface.Iso β α) : StabilizesTo α γ (g.φ ∘ E) := by
  cases h with
  | iso g' => exact .iso (g'.trans g)
  | @step _ β' _ C E₁ E₂ h h' =>
    exact StabilizesTo.step (E₁ := g.φ ∘ E₁) (h.iso_left g) h'

/-- An isomorphism after a stabilization. -/
theorem MarkedSurface.StabilizesTo.iso_right {α β γ : MarkedSurface L} {E : β.X.S → α.X.S}
    (h : StabilizesTo α β E) (g : MarkedSurface.Iso γ β) : StabilizesTo α γ (E ∘ g.φ) := by
  induction h with
  | iso g' => exact .iso (g.trans g')
  | @step _ _ _ _ E₁ _ h _ ih => exact StabilizesTo.step (E₁ := E₁) h (ih g)

/-- **Stabilizations can be composed.** -/
theorem MarkedSurface.StabilizesTo.trans {α β γ : MarkedSurface L} {E : β.X.S → α.X.S} {E' : γ.X.S → β.X.S}
    (h : StabilizesTo α β E) (h' : StabilizesTo β γ E') : StabilizesTo α γ (E ∘ E') := by
  induction h with
  | iso g => exact h'.iso_left g
  | @step _ _ _ _ E₁ _ h _ ih => exact StabilizesTo.step (E₁ := E₁) h (ih h')

/-- **The conditions on the marked points are preserved by contractions.** -/
theorem IsContraction.admissible {α γ : MarkedSurface L} {C : Set α.X.S} {E : γ.X.S → α.X.S}
    (h : IsContraction α γ C E) (hα : α.Admissible) : γ.Admissible := by
  obtain ⟨-, hn⟩ := h.simplyConnected
  have hf : α.state.Few C := NodalState.few_of_ncard hα.adm.finite hn
  have h1 := hα.adm.contract hf
  have hN : ∀ {a b}, s(a, b) ∈ γ.X.nodes → s(E a, E b) ∈ (α.state.contract C).N := fun {a b} hab => by
    rw [← h.state_eq]; exact (NodalState.mem_map_N h.injective).2 hab
  have hP : ∀ {l a}, a ∈ γ.P l → E a ∈ (α.state.contract C).P l := fun {l a} ha => by
    rw [← h.state_eq]; exact ⟨a, ha, rfl⟩
  refine ⟨h.finite_marks hα.finite, fun l l' hl => disjoint_left.2 fun a ha ha' => ?_, disjoint_left.2 fun a ha hn => ?_⟩
  · have hne : ∀ r, r ∈ α.P l → r ∈ α.P l' → False := fun r h1 h2 => disjoint_left.1 (hα.disjoint l l' hl) h1 h2
    obtain ⟨-, h2 | ⟨x, hx, hxa, r, hr, hrl⟩⟩ := NodalState.mem_contract_P.1 (hP ha) <;>
      obtain ⟨-, h3 | ⟨x', hx', hxa', r', hr', hrl'⟩⟩ := NodalState.mem_contract_P.1 (hP ha')
    · exact hne _ h2 h3
    · exact hα.adm.off l _ _ h2 (NodalState.swap hxa')
    · exact hα.adm.off l' _ _ h3 (NodalState.swap hxa)
    · have e1 : r = r' := hf x hx r hr r' hr' (NodalState.mem_sp_left hxa) (NodalState.mem_sp_of_marked hrl)
        (NodalState.mem_sp_of_marked hrl') (fun e => hα.adm.off l r _ hrl (e ▸ hxa))
        (fun e => hα.adm.off l' r' _ hrl' (e ▸ hxa))
      exact hne r hrl (e1 ▸ hrl')
  · obtain ⟨l, hl⟩ := mem_iUnion.1 ha
    obtain ⟨p, hp, hap⟩ := hn
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hap
    exact h1.off l _ _ (hP hl) (hN hp)

theorem MarkedSurface.StabilizesTo.admissible {α γ : MarkedSurface L} {E : γ.X.S → α.X.S} (h : StabilizesTo α γ E)
    (hα : α.Admissible) : γ.Admissible := by
  induction h with
  | iso g => exact hα.of_iso g.symm
  | step h _ ih => exact ih (h.admissible hα)

/-! ## 2. A sphere attached to a marked surface -/

/-- The marked surface with a sphere attached at `y`. -/
def attachMarked (γ : MarkedSurface L) (y : γ.X.S) : MarkedSurface L :=
  ⟨attach γ.X y, fun l => attachPt γ.X y '' γ.P l⟩

lemma mem_attachNodes {X : NodalSurface 0} {y : X.S} {p q : X.S ⊕ S2} : s(p, q) ∈ attachNodes X y ↔
    s(p, q) = newNode X y ∨ ∃ a b, p = attachPt X y a ∧ q = attachPt X y b ∧ s(a, b) ∈ X.nodes := by
  constructor
  · rintro (h | ⟨e, he, h⟩)
    · exact Or.inl h
    · right
      induction e with
      | h a b =>
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨a, b, h1.symm, h2.symm, he⟩
        · exact ⟨b, a, h2.symm, h1.symm, by rwa [Sym2.eq_swap]⟩
  · rintro (h | ⟨a, b, rfl, rfl, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, h, rfl⟩

lemma attachPt_eq_inl {X : NodalSurface 0} {y a q : X.S} : attachPt X y a = Sum.inl q ↔ a = q ∧ a ≠ y := by
  by_cases h : a = y
  · rw [h, attachPt_self]; simp
  · rw [attachPt_of_ne h]; simp [h]

lemma attachPt_eq_inr {X : NodalSurface 0} {y a : X.S} {t : S2} :
    attachPt X y a = Sum.inr t ↔ a = y ∧ t = zeroS := by
  by_cases h : a = y
  · rw [h, attachPt_self]; simp [eq_comm]
  · rw [attachPt_of_ne h]; simp [h]

lemma isHolEmb_inl (X : NodalSurface 0) (y : X.S) :
    IsHolEmb X (attach X y) (Sum.inl : X.S → X.S ⊕ S2) where
  inj := Sum.inl_injective
  hol q := by
    obtain ⟨φ, hφ, hq, -⟩ := p1so_exists_holChart X q
    have h1 : HolChart (X.j.sum jStd) (chartInl φ : OpenPartialHomeomorph (X.S ⊕ S2) ℂ) :=
      holChart_chartInl ⟨hφ.smooth, hφ.smooth_symm, hφ.holo⟩
    exact ⟨φ, hφ, hq, HolInto.of_chart (X := attach X y)
      (ψ := (chartInl φ : OpenPartialHomeomorph (X.S ⊕ S2) ℂ)) ⟨h1.smooth, h1.smooth_symm, h1.holo⟩
      analyticAt_id (φ.map_source hq)⟩
  open_range := isOpen_range_inl

/-- The new component. -/
lemma component_inr (X : NodalSurface 0) (y : X.S) (t : S2) :
    connectedComponent (Sum.inr t : (attach X y).S) = (range Sum.inr : Set (X.S ⊕ S2)) :=
  sum_connectedComponent_inr t

lemma simplyConnected_range_inr (X : NodalSurface 0) :
    SimplyConnectedSpace (range (Sum.inr : S2 → X.S ⊕ S2)) := by
  have := p1so_simplyConnected
  exact (IsEmbedding.inr.toHomeomorph (X := S2) (Y := X.S ⊕ S2)).toHomotopyEquiv.simplyConnectedSpace_iff.1 inferInstance

lemma special_attachMarked (γ : MarkedSurface L) (y : γ.X.S) :
    (((attachMarked γ y).marks ∪ nodalPts (attachMarked γ y).X) ∩ (range Sum.inr : Set (γ.X.S ⊕ S2))) ⊆
      ({Sum.inr inftyS, Sum.inr zeroS} : Set (γ.X.S ⊕ S2)) := by
  rintro _ ⟨h, t, rfl⟩
  rcases h with h | h
  · obtain ⟨l, a, -, ha⟩ := mem_iUnion.1 h
    exact Or.inr (congrArg Sum.inr (attachPt_eq_inr.1 ha).2)
  · rcases (mem_nodalPts_attach y).1 h with h | h | ⟨a, -, ha⟩
    · exact absurd h Sum.inr_ne_inl
    · exact Or.inl h
    · exact Or.inr (congrArg Sum.inr (attachPt_eq_inr.1 ha.symm).2)

/-- **The contraction of the attached sphere.** -/
theorem isContraction_attachMarked (γ : MarkedSurface L) (y : γ.X.S) (hy : y ∈ γ.marks → y ∉ nodalPts γ.X) :
    IsContraction (attachMarked γ y) γ (range Sum.inr : Set (γ.X.S ⊕ S2)) (Sum.inl : γ.X.S → γ.X.S ⊕ S2) := by
  have hpair : ∀ a b : γ.X.S ⊕ S2, ({a, b} : Set (γ.X.S ⊕ S2)).ncard ≤ 2 := fun a b =>
    (ncard_insert_le a {b}).trans (by rw [ncard_singleton])
  have hL : ∀ a : γ.X.S, (Sum.inl a : γ.X.S ⊕ S2) ∉ (range Sum.inr : Set (γ.X.S ⊕ S2)) := by
    rintro a ⟨t, ht⟩; exact absurd ht Sum.inr_ne_inl
  have hnd : ∀ a, s(a, a) ∉ γ.X.nodes := fun a ha => γ.X.not_diag _ ha rfl
  have hNN : ∀ a b, s((Sum.inl a : γ.X.S ⊕ S2), Sum.inl b) ∈ attachNodes γ.X y ↔ s(a, b) ∈ γ.X.nodes ∧ a ≠ y ∧ b ≠ y := by
    intro a b
    rw [mem_attachNodes]
    constructor
    · rintro (h | ⟨a', b', h1, h2, h3⟩)
      · exfalso
        rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩ <;> exact absurd h Sum.inl_ne_inr
      · obtain ⟨rfl, h4⟩ := attachPt_eq_inl.1 h1.symm
        obtain ⟨rfl, h5⟩ := attachPt_eq_inl.1 h2.symm
        exact ⟨h3, h4, h5⟩
    · rintro ⟨h1, h2, h3⟩
      exact Or.inr ⟨a, b, (attachPt_of_ne h2).symm, (attachPt_of_ne h3).symm, h1⟩
  have hRL : ∀ t a, s((Sum.inr t : γ.X.S ⊕ S2), Sum.inl a) ∈ attachNodes γ.X y ↔
      (t = inftyS ∧ a = y) ∨ (t = zeroS ∧ s(y, a) ∈ γ.X.nodes) := by
    intro t a
    rw [mem_attachNodes]
    constructor
    · rintro (h | ⟨a', b', h1, h2, h3⟩)
      · rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h1, h2⟩
        · exact absurd h Sum.inr_ne_inl
        · exact Or.inl ⟨Sum.inr_injective h1, Sum.inl_injective h2⟩
      · obtain ⟨rfl, h4⟩ := attachPt_eq_inr.1 h1.symm
        obtain ⟨rfl, h5⟩ := attachPt_eq_inl.1 h2.symm
        exact Or.inr ⟨h4, h3⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, h⟩)
      · exact Or.inl Sym2.eq_swap
      · exact Or.inr ⟨y, a, (attachPt_self _).symm, (attachPt_of_ne fun e => hnd y (by rwa [e] at h)).symm, h⟩
  have hPP : ∀ l a, (Sum.inl a : γ.X.S ⊕ S2) ∈ attachPt γ.X y '' γ.P l ↔ a ∈ γ.P l ∧ a ≠ y := fun l a => by
    constructor
    · rintro ⟨a', h1, h2⟩
      obtain ⟨rfl, h3⟩ := attachPt_eq_inl.1 h2
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨a, h1, attachPt_of_ne h2⟩
  have hPR : ∀ l t, (Sum.inr t : γ.X.S ⊕ S2) ∈ attachPt γ.X y '' γ.P l ↔ y ∈ γ.P l ∧ t = zeroS := fun l t => by
    constructor
    · rintro ⟨a', h1, h2⟩
      obtain ⟨rfl, h3⟩ := attachPt_eq_inr.1 h2
      exact ⟨h1, h3⟩
    · rintro ⟨h1, rfl⟩; exact ⟨y, h1, attachPt_self _⟩
  refine isContraction_of_state (isHolEmb_inl γ.X y) ⟨Sum.inr inftyS, (component_inr γ.X y _).symm⟩
    (simplyConnected_range_inr γ.X) ?_ ?_
  · have hfin : ({Sum.inr inftyS, Sum.inr zeroS} : Set (γ.X.S ⊕ S2)).Finite := (finite_singleton _).insert _
    exact (ncard_le_ncard (special_attachMarked γ y) hfin).trans (hpair _ _)
  ext p
  · change p ∈ Sum.inl '' univ ↔ p ∈ univ \ range Sum.inr
    rcases p with p | p
    · exact ⟨fun _ => ⟨trivial, hL p⟩, fun _ => ⟨p, trivial, rfl⟩⟩
    · exact ⟨fun ⟨q, _, h⟩ => absurd h Sum.inl_ne_inr, fun h => absurd ⟨p, rfl⟩ h.2⟩
  · induction p with
    | h p q =>
      constructor
      · intro h
        obtain ⟨a, b, rfl, rfl, h1⟩ := NodalState.exists_of_mem_map_N h
        refine NodalState.mem_contract_N.2 ⟨hL a, hL b, ?_⟩
        change s(a, b) ∈ γ.X.nodes at h1
        by_cases ha : a = y
        · subst ha
          exact Or.inr ⟨Sum.inr inftyS, ⟨_, rfl⟩, Sum.inr zeroS, ⟨_, rfl⟩, fun e => zeroS_ne_inftyS (Sum.inr_injective e).symm,
            (hRL _ _).2 (Or.inl ⟨rfl, rfl⟩), (hRL _ _).2 (Or.inr ⟨rfl, h1⟩)⟩
        · by_cases hb : b = y
          · subst hb
            exact Or.inr ⟨Sum.inr zeroS, ⟨_, rfl⟩, Sum.inr inftyS, ⟨_, rfl⟩, fun e => zeroS_ne_inftyS (Sum.inr_injective e),
              (hRL _ _).2 (Or.inr ⟨rfl, by rwa [Sym2.eq_swap]⟩), (hRL _ _).2 (Or.inl ⟨rfl, rfl⟩)⟩
          · exact Or.inl ((hNN a b).2 ⟨h1, ha, hb⟩)
      · intro h
        obtain ⟨hp, hq, h1⟩ := NodalState.mem_contract_N.1 h
        rcases p with a | t
        swap
        · exact absurd ⟨t, rfl⟩ hp
        rcases q with b | t
        swap
        · exact absurd ⟨t, rfl⟩ hq
        refine (NodalState.mem_map_N (s := γ.state) Sum.inl_injective).2 ?_
        change s(a, b) ∈ γ.X.nodes
        rcases h1 with h1 | ⟨_, ⟨t, rfl⟩, _, ⟨t', rfl⟩, hne, h1, h2⟩
        · exact ((hNN a b).1 h1).1
        · rcases (hRL _ _).1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, h1⟩ <;> rcases (hRL _ _).1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, h3⟩
          · exact absurd rfl hne
          · exact h3
          · rwa [Sym2.eq_swap]
          · exact absurd rfl hne
  · rename_i q
    constructor
    · rintro ⟨a, h1, rfl⟩
      refine NodalState.mem_contract_P.2 ⟨hL a, ?_⟩
      by_cases ha : a = y
      · subst ha
        exact Or.inr ⟨Sum.inr inftyS, ⟨_, rfl⟩, (hRL _ _).2 (Or.inl ⟨rfl, rfl⟩), Sum.inr zeroS, ⟨_, rfl⟩, (hPR _ _).2 ⟨h1, rfl⟩⟩
      · exact Or.inl ((hPP _ _).2 ⟨h1, ha⟩)
    · intro h
      obtain ⟨hp, h1⟩ := NodalState.mem_contract_P.1 h
      rcases q with a | t
      swap
      · exact absurd ⟨t, rfl⟩ hp
      refine ⟨a, ?_, rfl⟩
      change a ∈ γ.P p
      rcases h1 with h1 | ⟨_, ⟨t, rfl⟩, h1, _, ⟨t', rfl⟩, h2⟩
      · exact ((hPP _ _).1 h1).1
      · obtain ⟨h3, rfl⟩ := (hPR _ _).1 h2
        rcases (hRL _ _).1 h1 with ⟨-, rfl⟩ | ⟨-, h4⟩
        · exact h3
        · exact absurd ⟨_, h4, Sym2.mem_mk_left _ _⟩ (hy (mem_iUnion.2 ⟨p, h3⟩))

/-- **The arithmetic genus does not change if a sphere is attached.** -/
theorem arithGenus_attach (X : NodalSurface 0) (x : X.S) : (attach X x).arithGenus = X.arithGenus := by
  obtain ⟨𝒟, ψ, h, -⟩ := exists_family_attach X x
  obtain ⟨c₁, hc₁⟩ := PlumbingPar.exists_of_at (X := attach X x) (fun _ => (1 / 2 : ℂ)) (fun _ => rfl)
    (fun _ => by norm_num)
  have hk : 𝒟.AgreesOn X.j := fun _ _ _ => rfl
  have hk₁ : (attachDisks 𝒟 twoScale h).AgreesOn (X.j.sum jStd) := attach_agreesOn h hk fun _ _ => rfl
  obtain ⟨c, Θ, -⟩ := exists_detachIso h c₁ (by rw [hc₁]; norm_num) hk (fun _ _ => rfl) hk₁
  have h1 := arithGenus_iso Θ
  exact (SmallDiskStructure.arithGenus_gluedC (attachDisks 𝒟 twoScale h) c₁ _ hk₁).symm.trans
    (h1.trans (SmallDiskStructure.arithGenus_gluedC 𝒟 c _ hk))

lemma arithGenus_attachMarked (γ : MarkedSurface L) (y : γ.X.S) :
    (attachMarked γ y).X.arithGenus = γ.X.arithGenus := arithGenus_attach γ.X y

lemma ncard_attachMarked (γ : MarkedSurface L) (y : γ.X.S) (l : L) :
    ((attachMarked γ y).P l).ncard = (γ.P l).ncard := ncard_image_of_injective _ (attachPt_injective y)

lemma ncard_marks_attachMarked (γ : MarkedSurface L) (y : γ.X.S) :
    (attachMarked γ y).marks.ncard = γ.marks.ncard := by
  have : (attachMarked γ y).marks = attachPt γ.X y '' γ.marks := (image_iUnion).symm
  rw [this]; exact ncard_image_of_injective _ (attachPt_injective y)

lemma MarkedSurface.Iso.ncard_eq {α β : MarkedSurface L} (g : MarkedSurface.Iso α β) (l : L) :
    (α.P l).ncard = (β.P l).ncard := by
  rw [← g.2 l]; exact (ncard_image_of_injective _ g.φ.injective).symm

lemma MarkedSurface.Iso.ncard_marks {α β : MarkedSurface L} (g : MarkedSurface.Iso α β) :
    α.marks.ncard = β.marks.ncard := by
  rw [← g.image_marks]; exact (ncard_image_of_injective _ g.φ.injective).symm

/-- **A marked surface as an attached sphere.** -/
theorem exists_iso_attachMarked {α : MarkedSurface L} (hα : α.Admissible) {x : nodalPts α.X} {p : α.X.S}
    (hZ : SimplyConnectedSpace (connectedComponent x.1)) (hy : (partner x).1 ∉ connectedComponent x.1)
    (hp : p ∈ connectedComponent x.1) (hpx : p ≠ x.1)
    (hn : ∀ q ∈ α.marks ∪ nodalPts α.X, q ∈ connectedComponent x.1 → q = x.1 ∨ q = p) :
    ∃ (γ : MarkedSurface L) (y : γ.X.S) (Φ : MarkedSurface.Iso (attachMarked γ y) α),
      Φ.φ (Sum.inr inftyS : γ.X.S ⊕ S2) = x.1 ∧ Φ.φ (Sum.inr zeroS : γ.X.S ⊕ S2) = p ∧
      Φ.φ (Sum.inl y : γ.X.S ⊕ S2) = (partner x).1 ∧
      Φ.φ '' (range Sum.inl : Set (γ.X.S ⊕ S2)) = (connectedComponent x.1)ᶜ ∧
      (y ∈ γ.marks → y ∉ nodalPts γ.X) := by
  obtain ⟨X', y', Φ, h1, h2, h3, h4⟩ := exists_attachIso_of_sphere hZ hy hp hpx
    (fun q hq hqZ => hn q (Or.inr hq) hqZ) fun i => i.elim0
  set γ : MarkedSurface L := ⟨X', fun l => {q | Φ.φ (attachPt X' y' q) ∈ α.P l}⟩ with hγ
  have hrange : ∀ l, ∀ r ∈ α.P l, ∃ q, Φ.φ (attachPt X' y' q) = r := fun l r hr => by
    have hrm : r ∈ α.marks := mem_iUnion.2 ⟨l, hr⟩
    have hrn : r ∉ nodalPts α.X := fun h => disjoint_left.1 hα.off_nodes hrm h
    obtain ⟨t, rfl⟩ := Φ.φ.surjective r
    rcases t with q | t
    · by_cases hq : q = y'
      · subst hq; exact absurd (h3 ▸ (partner x).2) hrn
      · exact ⟨q, congrArg Φ.φ (attachPt_of_ne hq)⟩
    · have hZr : Φ.φ (Sum.inr t) ∈ connectedComponent x.1 := by
        by_contra hcon
        have hcon : Φ.φ (Sum.inr t) ∈ (connectedComponent x.1)ᶜ := hcon
        rw [← h4] at hcon
        obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hcon
        exact absurd (Φ.φ.injective hq) Sum.inl_ne_inr
      rcases hn _ (Or.inl hrm) hZr with h | h
      · exact absurd (h ▸ x.2) hrn
      · exact ⟨y', (congrArg Φ.φ (attachPt_self y')).trans (h2.trans h.symm)⟩
  refine ⟨γ, y', ⟨Φ, fun l => ?_⟩, h1, h2, h3, h4, fun hm hn => ?_⟩
  · refine Subset.antisymm ?_ fun r hr => ?_
    · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact hq
    · obtain ⟨q, rfl⟩ := hrange l r hr
      exact ⟨_, ⟨q, hr, rfl⟩, rfl⟩
  · obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    refine disjoint_left.1 hα.off_nodes (mem_iUnion.2 ⟨l, hl⟩) ?_
    refine (mem_nodalPts_iso Φ).2 ((mem_nodalPts_attach y').2 (Or.inr (Or.inr ⟨y', hn, rfl⟩)))

/-- **An unstable sphere which is not the whole surface is an attached sphere.** -/
theorem exists_attach_of_unstable {α : MarkedSurface L} (hα : α.Admissible) {x₀ : α.X.S}
    (hZ : SimplyConnectedSpace (connectedComponent x₀))
    (hn : ((α.marks ∪ nodalPts α.X) ∩ connectedComponent x₀).ncard ≤ 2) (hne : connectedComponent x₀ ≠ univ) :
    ∃ (γ : MarkedSurface L) (y : γ.X.S) (Φ : MarkedSurface.Iso (attachMarked γ y) α),
      Φ.φ '' (range Sum.inr : Set (γ.X.S ⊕ S2)) = connectedComponent x₀ ∧ (y ∈ γ.marks → y ∉ nodalPts γ.X) := by
  set K := connectedComponent x₀ with hK
  have hKc : IsClopen K := ⟨isClosed_connectedComponent, p1ut_isOpen_comp α.X x₀⟩
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, s(a, b) ∈ α.X.nodes ∧ a ∈ K ∧ b ∉ K := by
    by_contra hcon
    push Not at hcon
    exact hne (eq_univ_of_isClopen_saturated hKc ⟨x₀, mem_connectedComponent⟩ hcon)
  let x : nodalPts α.X := ⟨a, _, hab, Sym2.mem_mk_left _ _⟩
  let y : nodalPts α.X := ⟨b, _, hab, Sym2.mem_mk_right _ _⟩
  have hxy : y = partner x := mem_nodes_iff.1 hab
  have hKx : connectedComponent x.1 = K := (connectedComponent_eq ha).symm
  obtain ⟨g, hg⟩ := exists_spherePar hZ
  have hKi : K.Infinite := by
    rw [hK, ← hg.range_eq]
    have : Infinite S2 := Infinite.of_injective zetaS.symm fun z w h => by
      rw [← zetaS_symm_apply z, h, zetaS_symm_apply]
    exact infinite_range_of_injective hg.inj
  obtain ⟨p, hp, hpx, hsub⟩ : ∃ p ∈ K, p ≠ a ∧ (α.marks ∪ nodalPts α.X) ∩ K ⊆ {a, p} := by
    have hfin : ((α.marks ∪ nodalPts α.X) ∩ K).Finite := hα.adm.finite.subset inter_subset_left
    obtain ⟨T, hT1, hT2, hT3⟩ := hKi.exists_superset_ncard_eq inter_subset_right hfin hn
    obtain ⟨u, v, huv, rfl⟩ := ncard_eq_two.1 hT3
    rcases hT1 ⟨Or.inr x.2, ha⟩ with h | h
    · exact ⟨v, hT2 (Or.inr rfl), fun e => huv (h.symm.trans e.symm), by rw [show a = u from h]; exact hT1⟩
    · have h : a = v := h
      exact ⟨u, hT2 (Or.inl rfl), fun e => huv (e.trans h), by rw [h, pair_comm]; exact hT1⟩
  obtain ⟨γ, y', Φ, -, -, -, h4, h5⟩ := exists_iso_attachMarked hα (x := x) (p := p) (by rw [hKx]; exact hZ)
    (by rw [hKx, ← hxy]; exact hb) (by rw [hKx]; exact hp) hpx (fun q hq hqK => hsub ⟨hq, hKx ▸ hqK⟩)
  refine ⟨γ, y', Φ, ?_, h5⟩
  rw [hKx] at h4
  have h6 : (range Sum.inr : Set (γ.X.S ⊕ S2)) = (range Sum.inl)ᶜ := by
    rw [compl_range_inl]
  rw [h6]
  refine (image_compl_eq (f := Φ.φ) Φ.φ.bijective).trans ?_
  rw [h4, compl_compl]

/-- A contraction is the contraction of an attached sphere. -/
theorem IsContraction.exists_attach {α γ : MarkedSurface L} {C : Set α.X.S} {E : γ.X.S → α.X.S}
    (h : IsContraction α γ C E) (hα : α.Admissible) : ∃ (y : γ.X.S) (Φ : MarkedSurface.Iso (attachMarked γ y) α),
      (∀ q, Φ.φ (Sum.inl q : γ.X.S ⊕ S2) = E q) ∧ (y ∈ γ.marks → y ∉ nodalPts γ.X) := by
  obtain ⟨hs, hn⟩ := h.simplyConnected
  obtain ⟨x₀, rfl⟩ := h.comp
  have hne : connectedComponent x₀ ≠ univ := fun e => by
    obtain ⟨y⟩ := γ.X.connected.toNonempty
    have h4 : E (Quot.out y) ∈ range E := mem_range_self _
    rw [h.range_eq, e] at h4
    exact h4 trivial
  obtain ⟨γ', y', Φ, h1, h2⟩ := exists_attach_of_unstable hα hs hn hne
  have h3 := (isContraction_attachMarked γ' y' h2).iso_left Φ
  rw [h1] at h3
  obtain ⟨ψ, hψ⟩ := exists_iso_of_state_eq h.isHolEmb h3.isHolEmb (h.state_eq.trans h3.state_eq.symm)
  -- the sphere attached to `γ`
  have hadm := h.admissible hα
  set y := ψ.symm.φ y' with hy
  have hψy : ψ.φ y = y' := ψ.apply_symm_apply y'
  have hat : ∀ q, attachPt γ'.X y' (ψ.φ q) = Sum.map ψ.φ id (attachPt γ.X y q) := fun q => by
    by_cases hq : q = y
    · rw [hq, hψy, attachPt_self, attachPt_self]; rfl
    · refine (attachPt_of_ne (X := γ'.X) (x := y') (q := ψ.φ q) fun e => hq (ψ.φ.injective (e.trans hψy.symm))).trans ?_
      rw [attachPt_of_ne hq]; rfl
  let F : (attachMarked γ y).X.S → (attachMarked γ' y').X.S := Sum.map ψ.φ id
  have hbij : Bijective F := ⟨ψ.φ.injective.sumMap injective_id, ψ.φ.surjective.sumMap surjective_id⟩
  have hhol : ∀ q, HolMapAt (attachMarked γ y).X (attachMarked γ' y').X F q := by
    have hem := (isHolEmb_inl γ'.X y').comp (isHolEmb_iso ψ.1)
    rintro (a | a)
    · obtain ⟨φ, hφ, ha, hh⟩ := hem.hol a
      have h1 : HolChart (γ.X.j.sum jStd) (chartInl φ : OpenPartialHomeomorph (γ.X.S ⊕ S2) ℂ) :=
        holChart_chartInl ⟨hφ.smooth, hφ.smooth_symm, hφ.holo⟩
      refine ⟨(chartInl φ : OpenPartialHomeomorph (γ.X.S ⊕ S2) ℂ), ⟨h1.smooth, h1.smooth_symm, h1.holo⟩, ⟨a, ha, rfl⟩, ?_⟩
      have h2 : (chartInl φ : OpenPartialHomeomorph (γ.X.S ⊕ S2) ℂ) (Sum.inl a) = φ a := chartInl_apply a
      exact h2.symm ▸ hh
    · obtain ⟨ψ₀, hψ₀, ha⟩ : ∃ ψ : OpenPartialHomeomorph S2 ℂ, HolChart jStd ψ ∧ a ∈ ψ.source := by
        by_cases h : a = inftyS
        · exact ⟨etaS, holChart_etaS, h ▸ inftyS_mem_etaS⟩
        · exact ⟨zetaS, holChart_zetaS, mem_zetaS_source.2 h⟩
      have h1 : HolChart (γ.X.j.sum jStd) (chartInr ψ₀ : OpenPartialHomeomorph (γ.X.S ⊕ S2) ℂ) := holChart_chartInr hψ₀
      have h1' : HolChart (γ'.X.j.sum jStd) (chartInr ψ₀ : OpenPartialHomeomorph (γ'.X.S ⊕ S2) ℂ) := holChart_chartInr hψ₀
      refine ⟨(chartInr ψ₀ : OpenPartialHomeomorph (γ.X.S ⊕ S2) ℂ), ⟨h1.smooth, h1.smooth_symm, h1.holo⟩, ⟨a, ha, rfl⟩, ?_⟩
      exact HolInto.of_chart (X := (attachMarked γ' y').X) (ψ := (chartInr ψ₀ : OpenPartialHomeomorph (γ'.X.S ⊕ S2) ℂ))
        ⟨h1'.smooth, h1'.smooth_symm, h1'.holo⟩ analyticAt_id
        (by
          have h2 : (chartInr ψ₀ : OpenPartialHomeomorph (γ.X.S ⊕ S2) ℂ) (Sum.inr a) = ψ₀ a := chartInr_apply a
          exact h2.symm ▸ ψ₀.map_source ha)
  let H : (attachMarked γ y).X.S ≃ₜ (attachMarked γ' y').X.S := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective F hbij) (continuous_iff_continuousAt.2 fun w => (hhol w).continuousAt)
  have hnodes : Sym2.map F '' attachNodes γ.X y = attachNodes γ'.X y' := by
    rw [attachNodes, attachNodes]
    refine (image_insert_eq (f := Sym2.map F)).trans (congrArg₂ insert ?_ ?_)
    · change s(Sum.inl (ψ.φ y), Sum.inr inftyS) = _
      rw [hψy]; rfl
    · rw [← ψ.1.nodes]
      refine (image_image (Sym2.map F) (Sym2.map (attachPt γ.X y)) γ.X.nodes).trans
        (Eq.trans ?_ (image_image _ _ _).symm)
      refine image_congr fun e _ => ?_
      induction e with
      | h a b => exact congrArg₂ (fun a b : γ'.X.S ⊕ S2 => s(a, b)) (hat a).symm (hat b).symm
  let Ψ : MarkedSurface.Iso (attachMarked γ y) (attachMarked γ' y') :=
    ⟨isoOfHol H hhol (holMapAt_symm_homeomorph H hhol) (fun i => i.elim0) hnodes, fun l => by
      change F '' (attachPt γ.X y '' γ.P l) = attachPt γ'.X y' '' γ'.P l
      rw [← ψ.2 l]
      refine (image_image F (attachPt γ.X y) (γ.P l)).trans (Eq.trans ?_ (image_image _ _ _).symm)
      exact image_congr fun q _ => (hat q).symm⟩
  refine ⟨y, Ψ.trans Φ, fun q => ?_, fun hm hn => disjoint_left.1 hadm.off_nodes hm hn⟩
  exact hψ q

/-- The arithmetic genus and the numbers of the marked points are preserved by a contraction. -/
theorem IsContraction.invariants {α γ : MarkedSurface L} {C : Set α.X.S} {E : γ.X.S → α.X.S}
    (h : IsContraction α γ C E) (hα : α.Admissible) :
    γ.X.arithGenus = α.X.arithGenus ∧ (∀ l, (γ.P l).ncard = (α.P l).ncard) ∧ γ.marks.ncard = α.marks.ncard ∧
      γ.X.nodes.ncard < α.X.nodes.ncard := by
  obtain ⟨y, Φ, -⟩ := h.exists_attach hα
  refine ⟨?_, fun l => ?_, ?_, ?_⟩
  · rw [← arithGenus_attachMarked γ y]; exact arithGenus_iso Φ.1
  · rw [← ncard_attachMarked γ y]; exact Φ.ncard_eq l
  · rw [← ncard_marks_attachMarked γ y]; exact Φ.ncard_marks
  · have h1 : α.X.nodes.ncard = (attachNodes γ.X y).ncard := by
      rw [← Φ.1.nodes]; exact ncard_image_of_injective _ (Sym2.map.injective Φ.1.φ.injective)
    have h2 : newNode γ.X y ∉ Sym2.map (attachPt γ.X y) '' γ.X.nodes := by
      rintro ⟨e, -, he⟩
      induction e with
      | h a b => exact attachPt_notMem_newNode y a (he ▸ Sym2.mem_mk_left _ _)
    rw [h1, attachNodes, ncard_insert_of_notMem h2 (γ.X.finite_nodes.image _),
      ncard_image_of_injective _ (Sym2.map.injective (attachPt_injective y))]
    exact Nat.lt_succ_self _

/-- **The arithmetic genus does not change under stabilization.** -/
theorem MarkedSurface.StabilizesTo.arithGenus_eq {α γ : MarkedSurface L} {E : γ.X.S → α.X.S} (h : StabilizesTo α γ E)
    (hα : α.Admissible) : γ.X.arithGenus = α.X.arithGenus := by
  induction h with
  | iso g => exact arithGenus_iso g.1
  | step h _ ih => exact (ih (h.admissible hα)).trans (h.invariants hα).1

/-- **The numbers of the marked points do not change under stabilization.** -/
theorem MarkedSurface.StabilizesTo.ncard_eq {α γ : MarkedSurface L} {E : γ.X.S → α.X.S} (h : StabilizesTo α γ E)
    (hα : α.Admissible) (l : L) : (γ.P l).ncard = (α.P l).ncard := by
  induction h with
  | iso g => exact g.ncard_eq l
  | step h _ ih => exact (ih (h.admissible hα)).trans ((h.invariants hα).2.1 l)

/-! ## 3. Existence -/

/-- If an unstable component is the whole surface, then `2g + m ≤ 2`. -/
lemma le_two_of_unstable {α : MarkedSurface L} (hα : α.Admissible) {x : α.X.S}
    (h : IsUnstableOn α.X α.marks (connectedComponent x)) (hx : connectedComponent x = univ) :
    2 * α.X.arithGenus + α.marks.ncard ≤ 2 := by
  have hall : ∀ y : α.X.S, connectedComponent y = univ := fun y => by
    have : y ∈ connectedComponent x := hx ▸ mem_univ y
    rw [← connectedComponent_eq this, hx]
  have hsub : Subsingleton (ConnectedComponents α.X.S) := by
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.inductionOn with | h a => ?_
    induction b using Quotient.inductionOn with | h b => ?_
    exact ConnectedComponents.coe_eq_coe.2 ((hall a).trans (hall b).symm)
  let C₀ : ConnectedComponents α.X.S := ConnectedComponents.mk x
  have hg : α.X.arithGenus = α.X.nodes.ncard + NodalSurface.genusOf (connectedComponent C₀.out) (compBase α.X C₀.out) := by
    have : Unique (ConnectedComponents α.X.S) := ⟨⟨C₀⟩, fun c => Subsingleton.elim _ _⟩
    rw [NodalSurface.arithGenus, finsum_unique]
    have e : (default : ConnectedComponents α.X.S) = C₀ := Subsingleton.elim _ _
    rw [e]
    change (1 : ℤ) + _ + ((NodalSurface.genusOf (connectedComponent C₀.out) (compBase α.X C₀.out) : ℤ) - 1) = _
    ring
  have h' : IsUnstableOn α.X α.marks (connectedComponent C₀.out) := by rw [hall C₀.out, ← hx]; exact h
  have hc : (α.marks ∪ nodalPts α.X).ncard = α.marks.ncard + 2 * α.X.nodes.ncard := by
    rw [ncard_union_eq hα.off_nodes hα.finite (finite_nodalPts α.X), ncard_nodalPts]
  have hu : (α.marks ∪ nodalPts α.X) ∩ connectedComponent C₀.out = α.marks ∪ nodalPts α.X := by
    rw [hall, inter_univ]
  rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : (α.marks ∪ nodalPts α.X).ncard ≤ 2 := hu ▸ h2
    have h4 : NodalSurface.genusOf (connectedComponent C₀.out) (compBase α.X C₀.out) = 0 := by
      have : Subsingleton (FundamentalGroup (connectedComponent C₀.out) (compBase α.X C₀.out)) := inferInstance
      have : Subsingleton (Additive (Abelianization (FundamentalGroup (connectedComponent C₀.out) (compBase α.X C₀.out)))) :=
        (QuotientGroup.mk_surjective (s := commutator
          (FundamentalGroup (connectedComponent C₀.out) (compBase α.X C₀.out)))).subsingleton
      rw [NodalSurface.genusOf, Module.finrank_zero_of_subsingleton]
    rw [hg, h4]
    push_cast
    omega
  · have h3 : (α.marks ∪ nodalPts α.X) = ∅ := hu ▸ h2
    have h4 := genusOf_le_one_of_commute (X := α.X) C₀.out (h1 _)
    rw [h3, ncard_empty] at hc
    rw [hg]
    push_cast
    omega

/-- **Existence of the stabilization**: a marked noded surface with `2g + m ≥ 3` becomes stable after finitely
many contractions of unstable components. -/
theorem exists_stabilizesTo {α : MarkedSurface L} (hα : α.Admissible)
    (h : 3 ≤ 2 * α.X.arithGenus + α.marks.ncard) :
    ∃ (γ : MarkedSurface L) (E : γ.X.S → α.X.S), StabilizesTo α γ E ∧ γ.Admissible ∧ γ.IsStable := by
  induction hN : α.X.nodes.ncard using Nat.strong_induction_on generalizing α with
  | _ n ih =>
    by_cases hst : HasStableComponents α.X α.marks
    · exact ⟨α, _, .iso (MarkedSurface.Iso.refl α), hα, isStable_of_components hα hst⟩
    simp only [HasStableComponents, not_forall, not_not] at hst
    obtain ⟨x, hx⟩ := hst
    have hx : IsUnstableOn α.X α.marks (connectedComponent x) := hx
    have hne : connectedComponent x ≠ univ := fun e => by
      have := le_two_of_unstable hα hx e
      omega
    have hs : SimplyConnectedSpace (connectedComponent x) ∧
        ((α.marks ∪ nodalPts α.X) ∩ connectedComponent x).ncard ≤ 2 := by
      rcases hx with h1 | ⟨-, h2⟩
      · exact h1
      · exfalso
        refine hne (eq_univ_of_isClopen_saturated ⟨isClosed_connectedComponent, p1ut_isOpen_comp α.X x⟩
          ⟨x, mem_connectedComponent⟩ fun a b hab ha => ?_)
        have : a ∈ (α.marks ∪ nodalPts α.X) ∩ connectedComponent x := ⟨Or.inr ⟨_, hab, Sym2.mem_mk_left _ _⟩, ha⟩
        rw [show (α.marks ∪ nodalPts α.X) ∩ connectedComponent x = ∅ from h2] at this
        exact this.elim
    obtain ⟨γ, y, Φ, -, h2⟩ := exists_attach_of_unstable hα hs.1 hs.2 hne
    have hc := (isContraction_attachMarked γ y h2).iso_left Φ
    obtain ⟨i1, -, i3, i4⟩ := hc.invariants hα
    obtain ⟨γ', E, e1, e2, e3⟩ := ih _ (hN ▸ i4) (hc.admissible hα) (by rw [i1, i3]; exact h) rfl
    exact ⟨γ', _, .step hc e1, e2, e3⟩

end GWMemoir.General
