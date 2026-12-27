import SFT.Building.PartialMatchingIso

/-!
# Two buildings joined at a part of their punctures

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.6 and §2.2: at a composition, a part of the positive ends of a curve `v` is identified with a part of the negative ends of a curve `u`; the remaining ends are
continued by trivial cylinders. Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3.4.

* **`Building.exists_isCore`**: every partial matching `M` of `v` and `u` is completed by trivial cylinders.
* **`Building.join M`**: the building of height two with `v` below, `u` above, joined by `M`, and with trivial cylinders at the other punctures.
* `Building.card_iso_join`: the isomorphisms of `join M` and `join M'` correspond to the pairs of isomorphisms of `v` and `u` which map `M` to `M'`.
* **`Building.card_orbit_join`**, **`Building.sum_join`**: the count. No condition is imposed on the orbits at the interface, nor on the action of the automorphisms of `v` and `u` on the punctures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ : OrbitsStar H → ℝ}

namespace Building

open CylEnd NodedSurface

variable {v u : Building H k δ}

/-! ## 1. Completion by trivial cylinders -/

namespace PMatching

variable (M : PMatching v u)

/-- The cylinders below: the negative punctures of `u` which are not matched. -/
abbrev LowS : Type := {y : u.data.neg // y ∉ range M.e}

/-- The cylinders above: the positive punctures of `v` which are not matched. -/
abbrev UppS : Type := {z : v.data.pos // z ∉ M.dom}

instance : Finite M.LowS := by
  have : Finite u.data.neg := u.isBuilding.finite_neg
  infer_instance

instance : Finite M.UppS := by
  have : Finite v.data.pos := v.isBuilding.finite_pos
  infer_instance

/-- The orbits of the cylinders below. -/
def lowP (s : M.LowS) : orbits H := (u.isBuilding.exists_orbit (z := s.1.1) (Or.inr (Or.inl s.1.2))).choose

/-- The orbits of the cylinders above. -/
def uppP (s : M.UppS) : orbits H := (v.isBuilding.exists_orbit (z := s.1.1) (Or.inl (Or.inl s.1.2))).choose

theorem lowP_spec (s : M.LowS) : u.data.orbit s.1.1 = some (M.lowP s) := (u.isBuilding.exists_orbit (z := s.1.1) (Or.inr (Or.inl s.1.2))).choose_spec

theorem uppP_spec (s : M.UppS) : v.data.orbit s.1.1 = some (M.uppP s) := (v.isBuilding.exists_orbit (z := s.1.1) (Or.inl (Or.inl s.1.2))).choose_spec

end PMatching

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) (hv : v.data.top = 0) (hu : u.data.top = 0)

/-- The pairs of the completed matching. -/
def JoinRel (M : PMatching v u) (x : (plus M.lowP hk hδ hv).data.pos) (x' : (plus M.uppP hk hδ hu).data.neg) : Prop :=
  (∃ z : M.dom, x = oldP z.1 ∧ x' = oldN (M.e z)) ∨ (∃ s : M.UppS, x = oldP s.1 ∧ x' = cylN s) ∨ ∃ s : M.LowS, x = cylP s ∧ x' = oldN s.1

theorem JoinRel.total (M : PMatching v u) (x) : ∃ x', JoinRel hk hδ hv hu M x x' := by
  rcases pos_cases x with ⟨z, rfl⟩ | ⟨s, rfl⟩
  · by_cases hz : z ∈ M.dom
    · exact ⟨_, Or.inl ⟨⟨z, hz⟩, rfl, rfl⟩⟩
    · exact ⟨_, Or.inr (Or.inl ⟨⟨z, hz⟩, rfl, rfl⟩)⟩
  · exact ⟨_, Or.inr (Or.inr ⟨s, rfl, rfl⟩)⟩

theorem JoinRel.surj (M : PMatching v u) (x') : ∃ x, JoinRel hk hδ hv hu M x x' := by
  rcases neg_cases x' with ⟨y, rfl⟩ | ⟨s, rfl⟩
  · by_cases hy : y ∈ range M.e
    · obtain ⟨z, rfl⟩ := hy
      exact ⟨_, Or.inl ⟨z, rfl, rfl⟩⟩
    · exact ⟨_, Or.inr (Or.inr ⟨⟨y, hy⟩, rfl, rfl⟩)⟩
  · exact ⟨_, Or.inr (Or.inl ⟨s, rfl, rfl⟩)⟩

variable {hk hδ hv hu}

theorem JoinRel.inj {M : PMatching v u} {x x' y} (h : JoinRel hk hδ hv hu M x y) (h' : JoinRel hk hδ hv hu M x' y) : x = x' := by
  rcases h with ⟨z, rfl, rfl⟩ | ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩ <;> rcases h' with ⟨z', rfl, h1⟩ | ⟨s', rfl, h1⟩ | ⟨s', rfl, h1⟩
  · rw [M.e.injective (oldN_inj h1)]
  · exact (oldN_ne h1).elim
  · exact (s'.2 ⟨z, oldN_inj h1⟩).elim
  · exact (oldN_ne h1.symm).elim
  · rw [cylN_inj h1]
  · exact (oldN_ne h1.symm).elim
  · exact (s.2 ⟨z', (oldN_inj h1).symm⟩).elim
  · exact (oldN_ne h1).elim
  · rw [Subtype.ext (oldN_inj h1)]

theorem JoinRel.orbit {M : PMatching v u} {x y} (h : JoinRel hk hδ hv hu M x y) : (plus M.lowP hk hδ hv).data.orbit x.1 = (plus M.uppP hk hδ hu).data.orbit y.1 := by
  rcases h with ⟨z, rfl, rfl⟩ | ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩
  · exact M.orbit z
  · exact (M.uppP_spec s).trans (orbit_pI s).symm
  · exact (orbit_p0 s).trans (M.lowP_spec s).symm

variable (hk hδ hv hu)

include hδ' in
/-- **Every partial matching is completed by trivial cylinders.** -/
theorem exists_isCore (M : PMatching v u) : ∃ N : Matching (plus M.lowP hk hδ hv) (plus M.uppP hk hδ hu), IsCore N M := by
  choose e he using JoinRel.total hk hδ hv hu M
  have hb : Bijective e := ⟨fun x x' h => (he x).inj (h ▸ he x'), fun y => by
    obtain ⟨x, hx⟩ := JoinRel.surj hk hδ hv hu M y
    rcases he x with ⟨z, h1, h2⟩ | ⟨s, h1, h2⟩ | ⟨s, h1, h2⟩ <;> rcases hx with ⟨z', h3, h4⟩ | ⟨s', h3, h4⟩ | ⟨s', h3, h4⟩
    · exact ⟨x, by rw [h2, h4, Subtype.ext (oldP_inj (h1.symm.trans h3))]⟩
    · exact (s'.2 (oldP_inj (h1.symm.trans h3) ▸ z.2)).elim
    · exact (oldP_ne (h1.symm.trans h3)).elim
    · exact (s.2 (oldP_inj (h3.symm.trans h1) ▸ z'.2)).elim
    · exact ⟨x, by rw [h2, h4, Subtype.ext (oldP_inj (h1.symm.trans h3))]⟩
    · exact (oldP_ne (h1.symm.trans h3)).elim
    · exact (oldP_ne (h3.symm.trans h1)).elim
    · exact (oldP_ne (h3.symm.trans h1)).elim
    · exact ⟨x, by rw [h2, h4, cylP_inj (h1.symm.trans h3)]⟩⟩
  obtain ⟨M₀, hM₀⟩ := exists_matching hk hδ hδ' (Equiv.ofBijective e hb) fun x => (he x).orbit
  have h0 : ∀ x, M₀.e x = e x := fun x => by rw [hM₀]; rfl
  have e1 : ∀ z : M.dom, M₀.e (oldP z.1) = oldN (M.e z) := fun z => by
    rw [h0]
    rcases he (oldP z.1) with ⟨z', h1, h2⟩ | ⟨s, h1, h2⟩ | ⟨s, h1, h2⟩
    · rw [h2, ← Subtype.ext (oldP_inj h1)]
    · exact (s.2 (oldP_inj h1 ▸ z.2)).elim
    · exact (oldP_ne h1).elim
  have key : ∀ x, ∃ A : Set (E2 × E2), (∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ A = crossAngle (plus M.lowP hk hδ hv).dom (plus M.uppP hk hδ hu).dom x.1 (M₀.e x).1 a b) ∧
      (∀ w ∈ A, ∃ q, (plus M.lowP hk hδ hv).dom.IsDirLimit (plus M.lowP hk hδ hv).data.u x.1 w.1 q ∧ (plus M.uppP hk hδ hu).dom.IsDirLimit (plus M.uppP hk hδ hu).data.u (M₀.e x).1 w.2 q) ∧
      ∀ z : M.dom, x = oldP z.1 → A = M.angle z := fun x => by
    by_cases hx : ∃ z : M.dom, x = oldP z.1
    · obtain ⟨z, rfl⟩ := hx
      refine ⟨M.angle z, ?_, fun w hw => ?_, fun z' h => by rw [Subtype.ext (oldP_inj h)]⟩
      · obtain ⟨a, b, ha, hb, h⟩ := M.isAngle z
        refine ⟨a, b, ha, hb, h.trans ?_⟩
        rw [e1]
        exact (crossAngle_of_emb (agree_old M.lowP hk hδ hv).emb (agree_old M.uppP hk hδ hu).emb tm_old tm_old z.1.1 (M.e z).1 a b).symm
      · obtain ⟨q, h1, h2⟩ := M.lim z w hw
        have h3 := (agree_old M.lowP hk hδ hv).isDirLimit_iff.1 h1
        have h4 := (agree_old M.uppP hk hδ hu).isDirLimit_iff.1 h2
        rw [tm_old] at h3 h4
        rw [e1]
        exact ⟨q, h3, h4⟩
    · exact ⟨M₀.angle x, M₀.isAngle x, M₀.lim x, fun z hz => (hx ⟨z, hz⟩).elim⟩
  choose A h1 h2 h3 using key
  refine ⟨⟨M₀.e, M₀.orbit, A, h1, h2⟩, e1, fun s => ?_, fun z hz => ?_, fun z => h3 _ z rfl⟩
  · change ∃ y, M₀.e _ = _
    rw [h0]
    rcases he (cylP s) with ⟨z', h1, h2⟩ | ⟨s', h1, h2⟩ | ⟨s', h1, h2⟩
    · exact (oldP_ne h1.symm).elim
    · exact (oldP_ne h1.symm).elim
    · exact ⟨_, h2⟩
  · change ∃ y, M₀.e _ = _
    rw [h0]
    rcases he (oldP z) with ⟨z', h1, h2⟩ | ⟨s', h1, h2⟩ | ⟨s', h1, h2⟩
    · exact (hz (oldP_inj h1 ▸ z'.2)).elim
    · exact ⟨_, h2⟩
    · exact (oldP_ne h1).elim

/-- The completed matching. -/
def coreOf (M : PMatching v u) : Matching (plus M.lowP hk hδ hv) (plus M.uppP hk hδ hu) := (exists_isCore hk hδ hδ' hv hu M).choose

theorem isCore_coreOf (M : PMatching v u) : IsCore (coreOf hk hδ hδ' hv hu M) M := (exists_isCore hk hδ hδ' hv hu M).choose_spec

/-- **The building of height two with `v` below and `u` above, joined by `M`**, with trivial cylinders at the other punctures. -/
def join (M : PMatching v u) : Building H k δ := stack hk hδ (coreOf hk hδ hδ' hv hu M)

theorem top_join (M : PMatching v u) : (join hk hδ hδ' hv hu M).data.top = 1 := rfl

/-! ## 2. The count -/

variable (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ x, ¬ u.data.IsTrivialCyl x)

include nv nu in
/-- The stacked buildings of two completions of `M` and `M'`. -/
theorem card_iso_core {S S' S₁ S₁' : Type} [Finite S] [Finite S'] [Finite S₁] [Finite S₁'] {P : S → orbits H} {P' : S' → orbits H} {P₁ : S₁ → orbits H} {P₁' : S₁' → orbits H}
    {N : Matching (plus P hk hδ hv) (plus P' hk hδ hu)} {N' : Matching (plus P₁ hk hδ hv) (plus P₁' hk hδ hu)} {M M' : PMatching v u} (hM : IsCore N M) (hM' : IsCore N' M') (hδ' : ∀ o, δ o < 2 * Real.pi) :
    Nat.card (Iso (stack hk hδ N) (stack hk hδ N')) = Nat.card {p : Iso v v × Iso u u // IsPMap p.1 p.2 M M'} := by
  rw [Nat.card_congr (stackIsoEquiv (α := plus P hk hδ hv) (α' := plus P₁ hk hδ hv) (β := plus P' hk hδ hu) (β' := plus P₁' hk hδ hu) hk hδ rfl hδ' N N'), ← card_isMap hδ' nv nu nv nu hM hM']
  exact Nat.card_congr (Equiv.subtypeEquivRight fun p => (Matching.isMap_iff hk hδ hδ').symm)

include nv nu in
/-- **The isomorphisms of the joined buildings.** -/
theorem card_iso_join (M M' : PMatching v u) : Nat.card (Iso (join hk hδ hδ' hv hu M) (join hk hδ hδ' hv hu M')) = Nat.card {p : Iso v v × Iso u u // IsPMap p.1 p.2 M M'} :=
  card_iso_core hk hδ hv hu nv nu (isCore_coreOf hk hδ hδ' hv hu M) (isCore_coreOf hk hδ hδ' hv hu M') hδ'

include nv nu in
/-- **Orbit and stabilizer**: the number of the `M'` with `join M' ≅ join M`, multiplied by the number of the automorphisms of `join M`, is `#Aut v #Aut u`. -/
theorem card_orbit_join (M : PMatching v u) :
    Nat.card {M' : PMatching v u // (join hk hδ hδ' hv hu M').toCl = (join hk hδ hδ' hv hu M).toCl} * Nat.card (Iso (join hk hδ hδ' hv hu M) (join hk hδ hδ' hv hu M)) = Nat.card (Iso v v) * Nat.card (Iso u u) := by
  classical
  have := PMatching.finite hk hδ hδ' v u
  have i1 := finite_aut hk (fun o => (hδ o).le) hδ' v
  have i2 := finite_aut hk (fun o => (hδ o).le) hδ' u
  let _ := Fintype.ofFinite (PMatching v u)
  let J := join hk hδ hδ' hv hu
  choose m hm using fun p : Iso v v × Iso u u => PMatching.exists_isPMap hk hδ hδ' p.1 p.2 M
  have h1 : Nat.card (Iso v v × Iso u u) = ∑ M' : PMatching v u, Nat.card (Iso (J M) (J M')) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv m), Nat.card_sigma]
    refine Finset.sum_congr rfl fun M' _ => ((card_iso_join hk hδ hδ' hv hu nv nu M M').trans (Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_))).symm
    exact ⟨fun h => (hm p).unique h, fun h => h ▸ hm p⟩
  have h2 : ∀ M' : PMatching v u, Nat.card (Iso (J M) (J M')) = if (J M').toCl = (J M).toCl then Nat.card (Iso (J M) (J M)) else 0 := fun M' => by
    split_ifs with h
    · obtain ⟨f⟩ := toCl_eq_iff.1 h
      exact card_iso_eq f.symm
    · have : IsEmpty (Iso (J M) (J M')) := ⟨fun f => h (toCl_eq_iff.2 ⟨f.symm⟩)⟩
      exact Nat.card_of_isEmpty
  rw [← Nat.card_prod (Iso v v), h1, Finset.sum_congr rfl fun M' _ => h2 M', ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]

include nv nu in
/-- **The sum over the joined buildings**: for each function `F` which is constant on the isomorphism classes, `∑_{[γ]} F(γ) / #Aut γ = 1 / (#Aut v #Aut u) ∑_M F(join M)`, where `[γ]` runs over the classes of the
buildings `join M`, and `M` over all partial matchings. -/
theorem sum_join {V : Type*} [AddCommGroup V] [Module ℚ V] (F : Building H k δ → V) (hF : ∀ γ γ', Nonempty (Iso γ γ') → F γ = F γ') :
    ∑ᶠ z ∈ range fun M : PMatching v u => (join hk hδ hδ' hv hu M).toCl, wt z.out • F z.out = (wt v * wt u) • ∑ᶠ M : PMatching v u, F (join hk hδ hδ' hv hu M) := by
  classical
  have := PMatching.finite hk hδ hδ' v u
  let _ := Fintype.ofFinite (PMatching v u)
  let J := join hk hδ hδ' hv hu
  have hS : (range fun M : PMatching v u => (J M).toCl) = ((Finset.univ.image fun M : PMatching v u => (J M).toCl : Finset (Cl H k δ)) : Set (Cl H k δ)) := by
    rw [Finset.coe_image, Finset.coe_univ, image_univ]
  have h1 : ∀ M : PMatching v u, F (J M) = F ((J M).toCl).out := fun M => hF _ _ (toCl_eq_iff.1 (toCl_out _).symm)
  rw [hS, finsum_mem_coe_finset, finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun M _ => h1 M,
    Finset.sum_comp (fun z : Cl H k δ => F z.out) fun M : PMatching v u => (J M).toCl, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨M, -, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨f⟩ := toCl_eq_iff.1 (toCl_out (J M).toCl)
  have h2 : Nat.card {M' : PMatching v u // (J M').toCl = (J M).toCl} * Nat.card (Iso (J M) (J M)) = Nat.card (Iso v v) * Nat.card (Iso u u) := card_orbit_join hk hδ hδ' hv hu nv nu M
  rw [Nat.card_eq_fintype_card (α := {M' : PMatching v u // _}), Fintype.card_subtype] at h2
  rw [wt_congr f, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  have p1 : (Nat.card (Iso v v) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (card_aut_pos hk hδ hδ' v).ne'
  have p2 : (Nat.card (Iso u u) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (card_aut_pos hk hδ hδ' u).ne'
  have p3 : (Nat.card (Iso (J M) (J M)) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (card_aut_pos hk hδ hδ' _).ne'
  have h3 : ((Finset.univ.filter fun M' : PMatching v u => (J M').toCl = (J M).toCl).card : ℚ) * Nat.card (Iso (J M) (J M)) = Nat.card (Iso v v) * Nat.card (Iso u u) := by exact_mod_cast h2
  rw [wt, wt, wt]
  field_simp
  linarith

end Building

end SFT
