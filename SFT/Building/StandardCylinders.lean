import SFT.Building.JoinCount
import SFT.Building.StackCut
import SFT.Building.FiltrationPieces

/-!
# Buildings of height one and their trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4.

* `BuildingData.Agree.comp`, `BuildingData.Agree.factor`: parts of parts.
* **`Building.StdCyl α`**: every trivial cylinder of `α` is, up to an isomorphism of its domain and a shift in `ℝ`, the map `(s, t) ↦ (T s, γ(k t))`. `StdCyl.iso`, `StdCyl.part`, `StdCyl.stack`: this passes to isomorphic buildings, to
  parts, and to stacked buildings.
* **`Building.exists_plusIso`**: a building of height one with standard trivial cylinders is the building `plus`, formed from the part without trivial cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

local notation "S¹" => AddCircle (1 : ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ : OrbitsStar H → ℝ}

open CylEnd NodedSurface

/-! ## 1. Parts of parts -/

namespace BuildingData

variable {X Y Z : NodedSurface} {B : BuildingData H X} {C : BuildingData H Y} {D : BuildingData H Z}

theorem Agree.comp {ι : Y.S → X.S} {κ : Z.S → Y.S} {s t : ℕ} (h : Agree ι C B s) (h' : Agree κ D C t) : Agree (fun z => ι (κ z)) D B (t + s) where
  emb := h.emb.comp h'.emb
  floor z := by rw [h.floor, h'.floor, add_assoc]
  nodes z z' := (h.nodes _ _).trans (h'.nodes _ _)
  node_mem z x hx := by
    obtain ⟨y, rfl⟩ := h.node_mem _ x hx
    obtain ⟨w, rfl⟩ := h'.node_mem _ y ((h.isNode_iff _ _).1 hx)
    exact ⟨w, rfl⟩
  mark z := (h.mark _).trans (h'.mark _)
  pos z := (h.pos _).trans (h'.pos _)
  neg z := (h.neg _).trans (h'.neg _)
  orbit z := (h'.orbit z).trans (h.orbit _)
  a z := (h'.a z).trans (h.a _)
  u z := (h'.u z).trans (h.u _)
  angle z z' := by
    rw [h'.angle, h.angle, ← preimage_comp]
    refine congrArg (· ⁻¹' _) (funext fun w => Prod.ext ?_ ?_)
    · exact (h.emb.tm_comp h'.emb z w.1).symm
    · exact (h.emb.tm_comp h'.emb z' w.2).symm

/-- If a part lies in another part, both of height one, then it is a part of it. -/
theorem Agree.factor {ι : Y.S → X.S} {κ : Z.S → X.S} {σ : Z.S → Y.S} {s t : ℕ} (h : Agree ι C B s) (h' : Agree κ D B t) (hσ : ∀ z, ι (σ z) = κ z) (hC : C.IsFlat) (hD : D.IsFlat) : Agree σ D C 0 := by
  refine hD.agree hC (h.emb.factor h'.emb hσ) (fun z z' => ?_) (fun z y hy => ?_) (fun z => ?_) (fun z => ?_) (fun z => ?_) (fun z => ?_) (fun z => ?_) fun z => ?_
  · rw [← h.nodes, hσ, hσ, h'.nodes]
  · have h1 : B.IsNode (κ z) (ι y) := by rw [← hσ]; exact (h.isNode_iff _ _).2 ⟨hy, by rw [hC.floor, hC.floor]⟩
    obtain ⟨w, hw⟩ := h'.node_mem z _ h1
    exact ⟨w, h.emb.injective ((hσ w).trans hw)⟩
  · rw [← hC.negAll, ← hD.negAll, ← h.neg, hσ, h'.neg]
  · rw [← h.mark, hσ, h'.mark]
  · rw [← hC.posAll, ← hD.posAll, ← h.pos, hσ, h'.pos]
  · rw [h.orbit, hσ, h'.orbit]
  · rw [h.a, hσ, h'.a]
  · rw [h.u, hσ, h'.u]

end BuildingData

/-! ## 2. Standard trivial cylinders -/

namespace Building

/-- `κ` is the trivial cylinder over `P` with the parametrization `γ` and the shift `c`, as a component of `α`. -/
structure IsStd (α : Building H k δ) (P : orbits H) (γ : EmbeddedLoop E Q) (c : ℝ) (κ : CylEnd.Sp.S → α.dom.S) : Prop where
  emb : NodedSurface.IsEmb (X := α.dom) (Y := CylEnd.Sp) κ
  pos : κ p0 ∈ α.data.posAll
  neg : κ pI ∈ α.data.negAll
  orbit_pos : α.data.orbit (κ p0) = some P
  orbit_neg : α.data.orbit (κ pI) = some P
  a : ∀ p, α.data.a (κ (pt p)) = cylA P.1 (pt p) + c
  u : ∀ p, α.data.u (κ (pt p)) = cylU P.1 γ (pt p)

/-- **All trivial cylinders are standard**: the trivial cylinder with the point `x` is `(s, t) ↦ (T s + c, γ(k t))` in suitable coordinates of its domain. -/
def StdCyl (α : Building H k δ) : Prop := ∀ x, α.data.IsTrivialCyl x → ∃ (P : orbits H), ∃ γ ∈ P.1.reps, ∃ (c : ℝ) (κ : CylEnd.Sp.S → α.dom.S), IsStd α P γ c κ ∧ x ∈ range κ

variable {α β : Building H k δ} [T2Space Q] {hk : 3 ≤ k} {hδ : ∀ o, 0 < δ o}

/-- The shift and the parametrization may be prescribed. -/
theorem IsStd.normalize {P : orbits H} {γ : EmbeddedLoop E Q} {c : ℝ} {κ : CylEnd.Sp.S → α.dom.S} (h : IsStd α P γ c κ) (hγ : γ ∈ P.1.reps) (c' : ℝ) : ∃ κ' : CylEnd.Sp.S → α.dom.S, IsStd α P (par P) c' κ' ∧ range κ' = range κ := by
  obtain ⟨t, ht⟩ := (P.1.mem_reps_iff hγ).1 (par_mem P)
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hk0 : (P.1.k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := P.1.one_le; omega)
  let q : ℝ × ℝ := ((c' - c) / P.1.T, t / P.1.k)
  have hT : P.1.T * q.1 = c' - c := mul_div_cancel₀ _ P.1.T_pos.ne'
  have hr : range (fun y => κ ((shift q).φ y)) = range κ := (range_comp κ (shift q).φ).trans (by rw [(shift q).surjective.range_eq, image_univ])
  refine ⟨fun y => κ ((shift q).φ y), ⟨h.emb.comp (isEmb_iso (shift q)), ?_, ?_, ?_, ?_, fun p => ?_, fun p => ?_⟩, hr⟩
  · change κ ((shift q).φ p0) ∈ _; rw [shift_p0]; exact h.pos
  · change κ ((shift q).φ pI) ∈ _; rw [shift_pI]; exact h.neg
  · change α.data.orbit (κ ((shift q).φ p0)) = _; rw [shift_p0]; exact h.orbit_pos
  · change α.data.orbit (κ ((shift q).φ pI)) = _; rw [shift_pI]; exact h.orbit_neg
  · change α.data.a (κ ((shift q).φ (pt p))) = _
    rw [shift_pt, h.a, ← shift_pt, cylA_shift, hT]; ring
  · change α.data.u (κ ((shift q).φ (pt p))) = _
    rw [shift_pt, h.u, cylU_pt, cylU_pt, CylEnd.coverCurve_nsmul, CylEnd.coverCurve_nsmul, ht, Prod.snd_add, AddCircle.coe_add, smul_add, ← AddCircle.coe_nsmul (n := P.1.k) (x := q.2), nsmul_eq_mul]
    refine congrArg (fun x : S¹ => γ.1 (P.1.k • (p.2 : S¹) + x)) ?_
    exact congrArg _ (mul_div_cancel₀ _ hk0)

theorem IsStd.range_eq {P : orbits H} {γ : EmbeddedLoop E Q} {c : ℝ} {κ : CylEnd.Sp.S → α.dom.S} (h : IsStd α P γ c κ) (y : CylEnd.Sp.S) : range κ = connectedComponent (κ y) := by
  have := connected_Sp
  rw [← h.emb.image_component, PreconnectedSpace.connectedComponent_eq_univ, image_univ]

/-- The special points on the component are the two punctures. -/
theorem IsStd.special {P : orbits H} {γ : EmbeddedLoop E Q} {c : ℝ} {κ : CylEnd.Sp.S → α.dom.S} (h : IsStd α P γ c κ) {x : α.dom.S} (hx : α.data.IsTrivialCyl x) (hxκ : x ∈ range κ) {y : CylEnd.Sp.S} (hy : κ y ∈ α.data.special) : y = p0 ∨ y = pI := by
  obtain ⟨-, z, -, z', -, -, hsp, -⟩ := hx
  obtain ⟨y₀, rfl⟩ := hxκ
  have key : ∀ {y}, κ y ∈ α.data.special → κ y = z ∨ κ y = z' := fun {y} hy => by
    have h1 : κ y ∈ α.data.special ∩ connectedComponent (κ y₀) := ⟨hy, h.range_eq y₀ ▸ ⟨y, rfl⟩⟩
    rw [hsp] at h1; exact h1
  have h0 := key (BuildingData.punct_subset_special (Or.inl h.pos))
  have hI := key (BuildingData.punct_subset_special (Or.inr h.neg))
  have hne : κ p0 ≠ κ pI := fun h1 => p0_ne_pI (h.emb.injective h1)
  have hi := h.emb.injective
  rcases key hy with h1 | h1 <;> rcases h0 with h2 | h2 <;> rcases hI with h3 | h3
  · exact (hne (h2.trans h3.symm)).elim
  · exact Or.inl (hi (h1.trans h2.symm))
  · exact Or.inr (hi (h1.trans h3.symm))
  · exact (hne (h2.trans h3.symm)).elim
  · exact (hne (h2.trans h3.symm)).elim
  · exact Or.inr (hi (h1.trans h3.symm))
  · exact Or.inl (hi (h1.trans h2.symm))
  · exact (hne (h2.trans h3.symm)).elim

/-- Standard cylinders of a part. -/
theorem IsStd.push {ι : β.dom.S → α.dom.S} {s : ℕ} (hA : BuildingData.Agree ι β.data α.data s) {P : orbits H} {γ : EmbeddedLoop E Q} {c : ℝ} {κ : CylEnd.Sp.S → β.dom.S} (h : IsStd β P γ c κ) : IsStd α P γ c fun y => ι (κ y) where
  emb := hA.emb.comp h.emb
  pos := (hA.pos _).2 h.pos
  neg := (hA.neg _).2 h.neg
  orbit_pos := (hA.orbit _).symm.trans h.orbit_pos
  orbit_neg := (hA.orbit _).symm.trans h.orbit_neg
  a p := (hA.a _).symm.trans (h.a p)
  u p := (hA.u _).symm.trans (h.u p)

/-- Standard cylinders pass to parts. -/
theorem StdCyl.part {ι : β.dom.S → α.dom.S} {s : ℕ} (hA : BuildingData.Agree ι β.data α.data s) (h : StdCyl α) : StdCyl β := fun x hx => by
  obtain ⟨P, γ, hγ, c, κ, h1, h2⟩ := h (ι x) ((hA.isTrivialCyl_iff α.isBuilding.floor_node x).1 hx)
  obtain ⟨y₀, hy₀⟩ := h2
  have h3 : ∀ y, ∃ w, ι w = κ y := fun y => by
    have h4 : κ y ∈ connectedComponent (ι x) := by rw [← hy₀, ← h1.range_eq y₀]; exact ⟨y, rfl⟩
    exact hA.emb.isClopen_range.connectedComponent_subset ⟨x, rfl⟩ h4
  choose κ' hκ' using h3
  refine ⟨P, γ, hγ, c, κ', ⟨hA.emb.factor h1.emb hκ', ?_, ?_, ?_, ?_, fun p => ?_, fun p => ?_⟩, y₀, hA.emb.injective ((hκ' _).trans hy₀)⟩
  · rw [← hA.pos, hκ']; exact h1.pos
  · rw [← hA.neg, hκ']; exact h1.neg
  · rw [hA.orbit, hκ']; exact h1.orbit_pos
  · rw [hA.orbit, hκ']; exact h1.orbit_neg
  · rw [hA.a, hκ']; exact h1.a p
  · rw [hA.u, hκ']; exact h1.u p

/-- Isomorphic buildings. -/
theorem StdCyl.iso (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) (f : Iso α β) (h : StdCyl α) : StdCyl β := fun x hx => by
  obtain ⟨x, rfl⟩ := f.φ.surjective x
  obtain ⟨P, γ, hγ, c, κ, h1, h2⟩ := h x ((f.isTrivialCyl hk hδ hδ' x).1 hx)
  obtain ⟨d, hd⟩ := f.comm_a
  have hfl : ∀ y, α.data.floor (κ y) = α.data.floor (κ p0) := fun y => by
    have := connected_Sp
    exact (α.isBuilding.floor_const.comp_continuous h1.emb.continuous).apply_eq_of_preconnectedSpace _ _
  have hp : ∀ p, κ (pt p) ∉ α.data.punct := fun p h3 => (h1.special ((f.isTrivialCyl hk hδ hδ' x).1 hx) h2 (BuildingData.punct_subset_special h3)).elim (pt_ne_p0 p) (pt_ne_pI p)
  have hr := f.rel
  refine ⟨P, γ, hγ, c + d (α.data.floor (κ p0)), fun y => f.φ.φ (κ y), ⟨(isEmb_iso f.φ).comp h1.emb, ?_, ?_, ?_, ?_, fun p => ?_, fun p => ?_⟩, ?_⟩
  · have := hr.posAll ▸ h1.pos
    rwa [BuildingData.posAll_pull] at this
  · have := hr.negAll ▸ h1.neg
    rwa [BuildingData.negAll_pull] at this
  · rw [f.orbit hk hδ hδ']; exact h1.orbit_pos
  · rw [f.orbit hk hδ hδ']; exact h1.orbit_neg
  · rw [hd _ (hp p), h1.a, hfl, add_assoc]
  · rw [f.comm_u _ (hp p), h1.u]
  · obtain ⟨y, rfl⟩ := h2
    exact ⟨y, rfl⟩

/-- The cylinders of `plus`. -/
theorem isStd_cyl {S : Type} [Finite S] {v : Building H k δ} {hv : v.data.top = 0} {P : S → orbits H} (s : S) : IsStd (plus P hk hδ hv) (P s) (par (P s)) 0 (cyl P hk hδ hv s) where
  emb := (agree_cyl P hk hδ hv s).emb
  pos := by rw [isFlat_plus.posAll]; exact (mem_pos_cyl s p0).2 rfl
  neg := by rw [isFlat_plus.negAll]; exact (mem_neg_cyl s pI).2 rfl
  orbit_pos := orbit_p0 s
  orbit_neg := orbit_pI s
  a p := (add_zero _).symm
  u p := rfl

theorem stdCyl_plus {S : Type} [Finite S] {v : Building H k δ} {hv : v.data.top = 0} {P : S → orbits H} (nv : ∀ x, ¬ v.data.IsTrivialCyl x) : StdCyl (plus P hk hδ hv) := fun x hx => by
  rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
  · exact (nv y ((isTrivialCyl_old y).1 hx)).elim
  · exact ⟨P s, par (P s), par_mem _, 0, _, isStd_cyl s, y, rfl⟩

theorem StdCyl.stack {α β : Building H k δ} (hα : StdCyl α) (hβ : StdCyl β) (M : Matching α β) : StdCyl (stack hk hδ M) := fun x hx => by
  rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨P, γ, hγ, c, κ, h1, h2, rfl⟩ := hα y ((M.agree_low.isTrivialCyl_iff M.floor_node y).2 hx)
    exact ⟨P, γ, hγ, c, _, h1.push (α := Building.stack hk hδ M) M.agree_low, h2, rfl⟩
  · obtain ⟨P, γ, hγ, c, κ, h1, h2, rfl⟩ := hβ y ((M.agree_upp.isTrivialCyl_iff M.floor_node y).2 hx)
    exact ⟨P, γ, hγ, c, _, h1.push (α := Building.stack hk hδ M) M.agree_upp, h2, rfl⟩

/-! ## 3. Buildings of height one -/

/-- **A building `α` of height one with standard trivial cylinders is `plus`**, formed from the part `v` without trivial cylinders. -/
theorem exists_plusIso (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {v α : Building H k δ} (hα : α.data.top = 0) (hs : StdCyl α) (hv : v.data.top = 0) {ι : v.dom.S → α.dom.S} (hA : BuildingData.Agree ι v.data α.data 0)
    (hι : ∀ x, x ∈ range ι ↔ ¬ α.data.IsTrivialCyl x) : ∃ (S : Type) (_ : Finite S) (P : S → orbits H) (F : Iso (plus P hk hδ hv) α), ∀ y, F.φ.φ (old P hk hδ hv y) = ι y := by
  have hf := α.isBuilding.isFlat hα
  let S : Type := {c : ConnectedComponents α.dom.S // ∃ x, ConnectedComponents.mk x = c ∧ α.data.IsTrivialCyl x}
  have : Finite (ConnectedComponents α.dom.S) := inferInstance
  have hS : Finite S := inferInstance
  have h1 : ∀ s : S, ∃ (P : orbits H) (κ : CylEnd.Sp.S → α.dom.S) (x : α.dom.S), ConnectedComponents.mk x = s.1 ∧ α.data.IsTrivialCyl x ∧ IsStd α P (par P) 0 κ ∧ x ∈ range κ := fun s => by
    obtain ⟨x, hx, ht⟩ := s.2
    obtain ⟨P, γ, hγ, c, κ, h1, h2⟩ := hs x ht
    obtain ⟨κ', h3, h4⟩ := h1.normalize hγ 0
    exact ⟨P, κ', x, hx, ht, h3, h4 ▸ h2⟩
  choose P κ b hb1 hb2 hκ hb3 using h1
  have hr : ∀ s, range (κ s) = connectedComponent (b s) := fun s => by
    obtain ⟨y, hy⟩ := hb3 s
    rw [(hκ s).range_eq y, hy]
  have hmk : ∀ s y, ConnectedComponents.mk (κ s y) = s.1 := fun s y => by
    rw [← hb1 s]
    exact ConnectedComponents.coe_eq_coe'.2 (hr s ▸ ⟨y, rfl⟩)
  have htr : ∀ s y, α.data.IsTrivialCyl (κ s y) := fun s y => by
    refine (BuildingData.isClopen_trivialCyl (B := α.data)).connectedComponent_subset (hb2 s) ?_
    rw [← hr s]; exact ⟨y, rfl⟩
  have hsp : ∀ s y, κ s y ∈ α.data.special → y = p0 ∨ y = pI := fun s y hy => (hκ s).special (hb2 s) (hb3 s) hy
  let κ' : ∀ i : Option S, (famS v.dom CylEnd.Sp S i).S → α.dom.S := fun i => match i with
    | none => ι
    | some s => κ s
  have hemb : NodedSurface.IsEmb (Y := (plus P hk hδ hv).dom) (X := α.dom) fun x : Σ i, (famS v.dom CylEnd.Sp S i).S => κ' x.1 x.2 := by
    refine NodedSurface.isEmb_dDesc (𝒴 := famS v.dom CylEnd.Sp S) (X := α.dom) (κ := κ') (fun i => ?_) fun i j y y' h => ?_
    · cases i with
      | none => exact hA.emb
      | some s => exact (hκ s).emb
    · cases i with
      | none =>
        cases j with
        | none => rfl
        | some s => exact ((hι _).1 ⟨y, h⟩ (htr s y')).elim
      | some s =>
        cases j with
        | none => exact ((hι _).1 ⟨y', h.symm⟩ (htr s y)).elim
        | some s' => exact congrArg some (Subtype.ext ((hmk s y).symm.trans ((congrArg ConnectedComponents.mk h).trans (hmk s' y'))))
  have hno : ∀ s y x, s(κ s y, x) ∉ α.dom.nodes := fun s y x h =>
    α.isBuilding.not_isTrivialCyl_of_isNode ⟨h, by rw [hf.floor, hf.floor]⟩ (htr s y)
  let e : (plus P hk hδ hv).dom.Iso α.dom := hemb.iso (fun x => by
    by_cases hx : α.data.IsTrivialCyl x
    · let s : S := ⟨ConnectedComponents.mk x, x, rfl, hx⟩
      have h2 : x ∈ range (κ s) := by
        rw [hr s]
        exact ConnectedComponents.coe_eq_coe'.1 (hb1 s).symm
      obtain ⟨y, hy⟩ := h2
      exact ⟨cyl P hk hδ hv s y, hy⟩
    · obtain ⟨y, rfl⟩ := (hι x).2 hx
      exact ⟨old P hk hδ hv y, rfl⟩) fun x x' => by
    rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
    · rcases plus_cases x' with ⟨y', rfl⟩ | ⟨s, y', rfl⟩
      · exact (hA.nodes _ _).trans ((agree_old P hk hδ hv).nodes _ _).symm
      · refine iff_of_false (fun h => ?_) fun h => ?_
        · rw [Sym2.eq_swap] at h; exact hno _ _ _ h
        · rw [Sym2.eq_swap] at h; exact not_node_cyl hk hδ hv P h
    · exact iff_of_false (hno _ _ _) (not_node_cyl hk hδ hv P)
  have hvf := v.isBuilding.isFlat hv
  have hneg : ∀ y, ι y ∈ α.data.neg ↔ y ∈ v.data.neg := fun y => by rw [← hf.negAll, ← hvf.negAll, hA.neg]
  have hpos : ∀ y, ι y ∈ α.data.pos ↔ y ∈ v.data.pos := fun y => by rw [← hf.posAll, ← hvf.posAll, hA.pos]
  have k0 : ∀ s, κ s p0 ∈ α.data.pos := fun s => hf.posAll ▸ (hκ s).pos
  have kI : ∀ s, κ s pI ∈ α.data.neg := fun s => hf.negAll ▸ (hκ s).neg
  refine ⟨S, hS, P, ⟨e, ?_, ?_, ?_, fun x => ?_, fun z z' => ?_, fun x hx => ?_, 0, fun x hx => ?_⟩, fun y => rfl⟩
  · refine image_eq_of_iff' e.surjective fun x => ?_
    rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
    · exact hneg y
    · refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (mem_neg_cyl s y).symm
      · refine (hsp s y (Or.inl (Or.inl (Or.inl h)))).resolve_left ?_
        rintro rfl
        exact disjoint_left.1 α.isBuilding.neg_pos h (k0 s)
      · subst h; exact kI s
  · refine image_eq_of_iff' e.surjective fun x => ?_
    rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
    · exact hA.mark y
    · refine iff_of_false (fun h => ?_) (notMem_empty y)
      rcases hsp s y (Or.inl (Or.inl (Or.inr h))) with rfl | rfl
      · exact disjoint_left.1 α.isBuilding.mark_pos h (k0 s)
      · exact disjoint_left.1 α.isBuilding.neg_mark (kI s) h
  · refine image_eq_of_iff' e.surjective fun x => ?_
    rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
    · exact hpos y
    · refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (mem_pos_cyl s y).symm
      · refine (hsp s y (Or.inl (Or.inr h))).resolve_right ?_
        rintro rfl
        exact disjoint_left.1 α.isBuilding.neg_pos (kI s) h
      · subst h; exact k0 s
  · rw [hf.floor]; rfl
  · rw [hf.angle]; exact (image_empty _).symm
  · rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
    · exact (hA.u y).symm
    · obtain ⟨p, rfl⟩ := exists_pt_eq (fun h => hx (punct_plus_cyl.2 (Or.inl h))) fun h => hx (punct_plus_cyl.2 (Or.inr h))
      exact (hκ s).u p
  · rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
    · exact (hA.a y).symm.trans (add_zero _).symm
    · obtain ⟨p, rfl⟩ := exists_pt_eq (fun h => hx (punct_plus_cyl.2 (Or.inl h))) fun h => hx (punct_plus_cyl.2 (Or.inr h))
      exact (hκ s).a p

end Building

end SFT
