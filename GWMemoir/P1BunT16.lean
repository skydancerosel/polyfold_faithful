import GWMemoir.P1BunT5

/-!
# Ambient fibre maps from local ones

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4 (the bundle `W` over the
charts, pp. 101–121), read through the 2021 book, Definitions 2.6.1–2.6.8.

`P1Bt5Amb O Φ F S` (`GWMemoir.P1BunT5`) asks for one pair of maps `A(u) : X₀ → F₀`,
`B(u) : F₀ → X₀` defined for every `u` of the ambient sc-Banach space and sc-smooth near every
point of `S`.  The constructions near a point `u₀` (cut-offs, families of pull-backs near `a₀`)
depend on `u₀`; on the retract `O` they agree, because the fibre map at `u ∈ S` is determined by
its values on forms.  Let `r` be an sc-smooth retraction with `r(U) = O`.  For local data
`(G, A_loc, B_loc)` near every point of `S`, with `A_loc(u)` in a class `K u` with at most one
element for `u ∈ S`:

  `A(u) = A_can(r(u))`, `B(u) = B_can(r(u))`,

`A_can(u)`, `B_can(u)` the common values at `u ∈ S`, are ambient fibre maps
(**`p1bu1_exists_amb`**); near `u₀` they are `A_loc(r(u))`, `B_loc(r(u))`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

section Loc

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} {Φ : P1FibFam V} {F : ScBanach}

variable (Φ F) in
/-- **Local fibre maps on an open set `G`**: `A(u)`, `B(u)`, sc-smooth on `G × X`, `G × F` with
sc-smooth restrictions `A₁`, `B₁` to the `[1]`-parts. -/
structure P1Bu1Loc (G : Set ((parDom V W) 0)) where
  A : (parDom V W) 0 → Φ.X 0 →L[ℝ] F 0
  B : (parDom V W) 0 → F 0 →L[ℝ] Φ.X 0
  A₁ : (parDom V W) 0 × Φ.X 1 → F 1
  B₁ : (parDom V W) 0 × F 1 → Φ.X 1
  hA : IsScSmooth (E := (parDom V W).prod Φ.X) (F := F) (G ×ˢ univ) (fun p => A p.1 p.2)
  hA₁ : IsScSmooth (E := (parDom V W).prod Φ.X.shift) (F := F.shift) (G ×ˢ univ) A₁
  hAA : ∀ u ∈ G, ∀ ζ, F.toBase 1 (A₁ (u, ζ)) = A u (Φ.X.toBase 1 ζ)
  hB : IsScSmooth (E := (parDom V W).prod F) (F := Φ.X) (G ×ˢ univ) (fun p => B p.1 p.2)
  hB₁ : IsScSmooth (E := (parDom V W).prod F.shift) (F := Φ.X.shift) (G ×ˢ univ) B₁
  hBB : ∀ u ∈ G, ∀ w, Φ.X.toBase 1 (B₁ (u, w)) = B u (F.toBase 1 w)

/-- The map `(u, ζ) ↦ (r u, ζ)` is sc-smooth where `r` is. -/
lemma p1bu1_pre {X : ScBanach} {r : (parDom V W) 0 → (parDom V W) 0}
    {G : Set ((parDom V W) 0)} (hG : IsOpen G) (hr : IsScSmooth G r) :
    IsScSmooth (E := (parDom V W).prod X) (F := (parDom V W).prod X) (G ×ˢ univ)
      fun p => (r p.1, p.2) := by
  have hd : IsScDomain ((parDom V W).prod X) (G ×ˢ univ) := (p1bt4_relOpen hG).isScDomain
  have hG' : IsScDomain (parDom V W) G := (relOpen_of_isOpen hG).isScDomain
  have h1 := IsScSmooth.comp hd hG' hr
    (((parDom V W).prodFstOp X).isScSmooth hd) (fun p hp => hp.1)
  exact h1.scPair hd (((parDom V W).prodSndOp X).isScSmooth hd)

/-- **Ambient fibre maps from local ones.** -/
theorem p1bu1_exists_amb (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O)
    {S : Set (ULift.{1} O)} (hS : IsOpen S)
    (K : (parDom V W) 0 → (Φ.X 0 →L[ℝ] F 0) → Prop)
    (hK : ∀ x ∈ S, ∀ L L', K x.down.1 L → K x.down.1 L' → L = L')
    (hloc : ∀ x ∈ S, ∃ G : Set ((parDom V W) 0), IsOpen G ∧ x.down.1 ∈ G ∧
      ∃ D : P1Bu1Loc Φ F (W := W) G, ∀ y ∈ S, y.down.1 ∈ G → K y.down.1 (D.A y.down.1) ∧
        (∀ w, Φ.P y.down.1.1 0 (D.B y.down.1 w) = D.B y.down.1 w) ∧
        (∀ ζ, Φ.P y.down.1.1 0 ζ = ζ → D.B y.down.1 (D.A y.down.1 ζ) = ζ) ∧
        (∀ w, D.A y.down.1 (D.B y.down.1 w) = w)) :
    ∃ H : P1Bt5Amb O Φ F S, ∀ x ∈ S, K x.down.1 (H.A x.down.1) := by
  classical
  obtain ⟨R, hR⟩ := hO
  have hUo : IsOpen R.U := by
    obtain ⟨O', hO', e⟩ := R.relOpen.relOpen
    have e' : R.U = O' := e.trans (by rw [univ_prod_univ, inter_univ])
    rw [e']
    exact hO'
  have hfix : ∀ u ∈ O, R u = u := by
    intro u hu
    rw [← hR] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    exact R.idem v hv
  have hOU : O ⊆ R.U := by rw [← hR]; exact R.retract_subset
  have hRO : ∀ u ∈ R.U, R u ∈ O := fun u hu => by rw [← hR]; exact ⟨u, hu, rfl⟩
  -- the canonical values on `S`
  let Q : (parDom V W) 0 → (Φ.X 0 →L[ℝ] F 0) × (F 0 →L[ℝ] Φ.X 0) → Prop := fun u L =>
    K u L.1 ∧ (∀ w, Φ.P u.1 0 (L.2 w) = L.2 w) ∧
      (∀ ζ, Φ.P u.1 0 ζ = ζ → L.2 (L.1 ζ) = ζ) ∧ ∀ w, L.1 (L.2 w) = w
  let S₀ : Set ((parDom V W) 0) := {u | ∃ x ∈ S, x.down.1 = u}
  have hQ : ∀ u ∈ S₀, ∀ L L', Q u L → Q u L' → L = L' := by
    rintro _ ⟨x, hx, rfl⟩ L L' h h'
    have e := hK x hx _ _ h.1 h'.1
    refine Prod.ext e (ContinuousLinearMap.ext fun w => ?_)
    have h1 := h.2.2.1 (L'.2 w) (h'.2.1 w)
    rw [e, h'.2.2.2 w] at h1
    exact h1
  let C : (parDom V W) 0 → (Φ.X 0 →L[ℝ] F 0) × (F 0 →L[ℝ] Φ.X 0) := fun u =>
    if h : u ∈ S₀ ∧ ∃ L, Q u L then h.2.choose else 0
  have hC : ∀ u ∈ S₀, ∀ L, Q u L → C u = L := by
    intro u hu L hL
    have h : u ∈ S₀ ∧ ∃ L, Q u L := ⟨hu, L, hL⟩
    have e : C u = h.2.choose := dif_pos h
    rw [e]
    exact hQ u hu _ _ h.2.choose_spec hL
  have hC0 : ∀ u, u ∉ S₀ → C u = 0 := fun u hu => dif_neg fun h => hu h.1
  have hCQ : ∀ x ∈ S, Q x.down.1 (C x.down.1) := by
    intro x hx
    obtain ⟨G, -, hxG, D, hD⟩ := hloc x hx
    have h := hD x hx hxG
    rw [hC x.down.1 ⟨x, hx, rfl⟩ (D.A x.down.1, D.B x.down.1) h]
    exact h
  have hRx : ∀ x : ULift.{1} O, R x.down.1 = x.down.1 := fun x => hfix _ x.down.2
  -- `S` is the trace of an open set
  have hinj : Topology.IsInducing fun y : ULift.{1} O => (y.down : (parDom V W) 0) :=
    Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
  obtain ⟨S₁, hS₁o, hS₁⟩ := hinj.isOpen_iff.1 hS
  have hmem : ∀ x : ULift.{1} O, x ∈ S ↔ x.down.1 ∈ S₁ := fun x => by rw [← hS₁]; rfl
  have hRc : ContinuousOn R R.U := R.isScSmooth.isSc1.isSc0.continuousOn_base
  refine ⟨{ A := fun u => (C (R u)).1, B := fun u => (C (R u)).2,
            A₁ := fun p => if h : ∃ G : Set ((parDom V W) 0), ∃ D : P1Bu1Loc Φ F (W := W) G,
                R p.1 ∈ G ∧ C (R p.1) = (D.A (R p.1), D.B (R p.1)) then
                h.choose_spec.choose.A₁ (R p.1, p.2) else 0
            B₁ := fun p => if h : ∃ G : Set ((parDom V W) 0), ∃ D : P1Bu1Loc Φ F (W := W) G,
                R p.1 ∈ G ∧ C (R p.1) = (D.A (R p.1), D.B (R p.1)) then
                h.choose_spec.choose.B₁ (R p.1, p.2) else 0
            hBK := ?_, hBA := ?_, hAB := ?_, loc := ?_ }, ?_⟩
  · intro u hu w
    rw [hfix u hu]
    by_cases hs : u ∈ S₀
    · obtain ⟨x, hx, rfl⟩ := hs
      exact (hCQ x hx).2.1 w
    · rw [hC0 u hs]
      exact map_zero _
  · intro x hx ζ hζ
    rw [hRx x]
    exact (hCQ x hx).2.2.1 ζ hζ
  · intro x hx w
    rw [hRx x]
    exact (hCQ x hx).2.2.2 w
  · intro x hx
    obtain ⟨G, hGo, hxG, D, hD⟩ := hloc x hx
    set G₀ : Set ((parDom V W) 0) := R.U ∩ R ⁻¹' (G ∩ S₁) with hG₀
    have hG₀o : IsOpen G₀ := hRc.isOpen_inter_preimage hUo (hGo.inter hS₁o)
    have hxG₀ : x.down.1 ∈ G₀ :=
      ⟨hOU x.down.2, by rw [mem_preimage, hRx x]; exact ⟨hxG, (hmem x).1 hx⟩⟩
    have hCD : ∀ u ∈ G₀, C (R u) = (D.A (R u), D.B (R u)) := by
      intro u hu
      set y : ULift.{1} O := ⟨⟨R u, hRO u hu.1⟩⟩
      have hyS : y ∈ S := (hmem y).2 hu.2.2
      exact hC _ ⟨y, hyS, rfl⟩ _ (hD y hyS hu.2.1)
    have hr : IsScSmooth G₀ R := IsScSmooth.of_subset (relOpen_of_isOpen hG₀o).isScDomain
      inter_subset_left R.isScSmooth
    have hm : ∀ {X : ScBanach}, MapsTo (fun p : ((parDom V W).prod X) 0 => (R p.1, p.2))
        (G₀ ×ˢ univ) (G ×ˢ univ) := fun {X} p hp => ⟨hp.1.2.1, mem_univ _⟩
    have hdG₀ : ∀ {X : ScBanach}, IsScDomain ((parDom V W).prod X) (G₀ ×ˢ univ) :=
      fun {X} => (p1bt4_relOpen hG₀o).isScDomain
    have hdG : ∀ {X : ScBanach}, IsScDomain ((parDom V W).prod X) (G ×ˢ univ) :=
      fun {X} => (p1bt4_relOpen hGo).isScDomain
    have key : ∀ u ∈ G₀, ∃ G : Set ((parDom V W) 0), ∃ D : P1Bu1Loc Φ F (W := W) G,
        R u ∈ G ∧ C (R u) = (D.A (R u), D.B (R u)) := fun u hu => ⟨G, D, hu.2.1, hCD u hu⟩
    have eA₁ : ∀ p : ((parDom V W).prod Φ.X.shift) 0, p ∈ G₀ ×ˢ (univ : Set (Φ.X.shift 0)) →
        D.A₁ (R p.1, p.2) = if h : ∃ G : Set ((parDom V W) 0), ∃ D : P1Bu1Loc Φ F (W := W) G,
          R p.1 ∈ G ∧ C (R p.1) = (D.A (R p.1), D.B (R p.1)) then
          h.choose_spec.choose.A₁ (R p.1, p.2) else 0 := by
      intro p hp
      have h := key p.1 hp.1
      rw [dif_pos h]
      refine F.toBase_injective 1 ?_
      have h' := h.choose_spec.choose_spec
      erw [D.hAA _ hp.1.2.1, h.choose_spec.choose.hAA _ h'.1]
      have e := (hCD p.1 hp.1).symm.trans h'.2
      exact congrArg (fun L : Φ.X 0 →L[ℝ] F 0 => L (Φ.X.toBase 1 p.2)) (Prod.ext_iff.1 e).1
    have eB₁ : ∀ p : ((parDom V W).prod F.shift) 0, p ∈ G₀ ×ˢ (univ : Set (F.shift 0)) →
        D.B₁ (R p.1, p.2) = if h : ∃ G : Set ((parDom V W) 0), ∃ D : P1Bu1Loc Φ F (W := W) G,
          R p.1 ∈ G ∧ C (R p.1) = (D.A (R p.1), D.B (R p.1)) then
          h.choose_spec.choose.B₁ (R p.1, p.2) else 0 := by
      intro p hp
      have h := key p.1 hp.1
      rw [dif_pos h]
      refine Φ.X.toBase_injective 1 ?_
      have h' := h.choose_spec.choose_spec
      erw [D.hBB _ hp.1.2.1, h.choose_spec.choose.hBB _ h'.1]
      have e := (hCD p.1 hp.1).symm.trans h'.2
      exact congrArg (fun L : F 0 →L[ℝ] Φ.X 0 => L (F.toBase 1 p.2)) (Prod.ext_iff.1 e).2
    refine ⟨G₀, hG₀o, hxG₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (IsScSmooth.comp hdG₀ hdG D.hA (p1bu1_pre hG₀o hr) hm).congr hdG₀ fun p hp => ?_
      change D.A (R p.1) p.2 = (C (R p.1)).1 p.2
      rw [hCD p.1 hp.1]
    · exact (IsScSmooth.comp hdG₀ hdG D.hA₁ (p1bu1_pre hG₀o hr) hm).congr hdG₀ fun p hp => eA₁ p hp
    · intro u hu ζ
      have h := eA₁ (u, ζ) ⟨hu, mem_univ _⟩
      refine (congrArg (F.toBase 1) h.symm).trans ?_
      rw [hCD u hu]
      exact D.hAA _ hu.2.1 ζ
    · refine (IsScSmooth.comp hdG₀ hdG D.hB (p1bu1_pre hG₀o hr) hm).congr hdG₀ fun p hp => ?_
      change D.B (R p.1) p.2 = (C (R p.1)).2 p.2
      rw [hCD p.1 hp.1]
    · exact (IsScSmooth.comp hdG₀ hdG D.hB₁ (p1bu1_pre hG₀o hr) hm).congr hdG₀ fun p hp => eB₁ p hp
    · intro u hu w
      have h := eB₁ (u, w) ⟨hu, mem_univ _⟩
      refine (congrArg (Φ.X.toBase 1) h.symm).trans ?_
      rw [hCD u hu]
      exact D.hBB _ hu.2.1 w
  · intro x hx
    change K x.down.1 (C (R x.down.1)).1
    rw [hRx x]
    exact (hCQ x hx).1

/-- **The hypotheses of `p1bu1_exists_amb` are met**: for the identity family `P_a = 1` on `X`,
over `S = O`, with `K u L : L = 1` and the local maps `A = B = 1` on `G = univ`. -/
theorem p1bu1_amb_witness (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (X : ScBanach)
    {r : ℝ} (hr : 0 < r) :
    ∃ H : P1Bt5Amb O (p1fFam_id (V := V) X hr) X univ, ∀ x ∈ (univ : Set (ULift.{1} O)),
      H.A x.down.1 = ContinuousLinearMap.id ℝ _ := by
  have hD : ∀ {Y : ScBanach}, IsScDomain ((parDom V W).prod Y)
      ((univ : Set ((parDom V W) 0)) ×ˢ (univ : Set (Y 0))) := fun {Y} => p1bt5_dom
  refine p1bu1_exists_amb hO isOpen_univ (fun _ L => L = ContinuousLinearMap.id ℝ _)
    (fun _ _ _ _ h h' => h.trans h'.symm) fun x _ => ⟨univ, isOpen_univ, mem_univ _,
    { A := fun _ => ContinuousLinearMap.id ℝ _
      B := fun _ => ContinuousLinearMap.id ℝ _
      A₁ := fun p => p.2
      B₁ := fun p => p.2
      hA := ((parDom V W).prodSndOp X).isScSmooth hD
      hA₁ := ((parDom V W).prodSndOp X.shift).isScSmooth hD
      hAA := fun _ _ _ => rfl
      hB := ((parDom V W).prodSndOp X).isScSmooth hD
      hB₁ := ((parDom V W).prodSndOp X.shift).isScSmooth hD
      hBB := fun _ _ _ => rfl }, fun _ _ _ => ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩⟩

end Loc

end GWMemoir
