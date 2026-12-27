import SFT.Building.CylPlusIso

/-!
# Matchings of a part of the punctures

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.6 and §2.2 (the compositions at a part of the ends); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3.4: the matching
angles at an interface.

Let `v`, `u` be buildings of height one without trivial cylinders.

* **`Building.PMatching v u`**: a bijection of a set of positive punctures of `v` with a set of negative punctures of `u`, with a matching angle at every pair. `PMatching.finite`: there are finitely many.
* `Building.IsCore N M`: the matching `N` of the buildings with additional trivial cylinders is the partial matching `M`, and all other punctures of `v` and `u` are matched to trivial cylinders.
* **`Building.exists_isMap_of_core`**, `Building.isPMap_of_isMap`, **`Building.isMap_unique`**: the isomorphisms of `N` and `N'` are the pairs of isomorphisms `v ≅ v'`, `u ≅ u'` which map `M` to `M'`. The isomorphisms of the
  cylinders are determined by these.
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

/-- Embeddings with the identity as differential preserve the classes of angles. -/
theorem NodedSurface.crossAngle_of_emb {X X' Y Y' : NodedSurface} {ι : Y.S → X.S} {κ : Y'.S → X'.S} (h : NodedSurface.IsEmb (X := X) (Y := Y) ι) (h' : NodedSurface.IsEmb (X := X') (Y := Y') κ)
    (t : ∀ y, tm Y X ι y = ContinuousLinearMap.id ℝ E2) (t' : ∀ y, tm Y' X' κ y = ContinuousLinearMap.id ℝ E2) (x : Y.S) (y : Y'.S) (v w : E2) :
    crossAngle X X' (ι x) (κ y) v w = crossAngle Y Y' x y v w := by
  have r : ∀ θ, X.rot (ι x) θ v = Y.rot x θ v := fun θ => by have := h.tm_rot x θ v; rw [t] at this; exact this.symm
  have r' : ∀ θ, X'.rot (κ y) θ w = Y'.rot y θ w := fun θ => by have := h'.tm_rot y θ w; rw [t'] at this; exact this.symm
  simp only [crossAngle, r, r']

namespace Building

open CylEnd NodedSurface

/-! ## 1. Partial matchings -/

theorem D_ne_zero {X Y : NodedSurface} (f : X.Iso Y) (x : X.S) {w : E2} (hw : w ≠ 0) : f.D x w ≠ 0 := fun h => hw ((isEmb_iso f).tm_injective x (h.trans (map_zero (f.D x)).symm))

/-- **A matching of a part of the positive free punctures of `v` with a part of the negative free punctures of `u`**, with an angle at every pair. -/
structure PMatching (v u : Building H k δ) where
  dom : Set v.data.pos
  e : dom ↪ u.data.neg
  orbit : ∀ z, v.data.orbit z.1.1 = u.data.orbit (e z).1
  angle : dom → Set (E2 × E2)
  isAngle : ∀ z, ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ angle z = crossAngle v.dom u.dom z.1.1 (e z).1 x y
  lim : ∀ z, ∀ w ∈ angle z, ∃ q, v.dom.IsDirLimit v.data.u z.1.1 w.1 q ∧ u.dom.IsDirLimit u.data.u (e z).1 w.2 q

variable {v u v' u' : Building H k δ}

/-- `(f, g)` maps `M` to `M'`. -/
structure IsPMap (f : Iso v v') (g : Iso u u') (M : PMatching v u) (M' : PMatching v' u') : Prop where
  dom : ∀ z, f.posE z ∈ M'.dom ↔ z ∈ M.dom
  e : ∀ z (h : z ∈ M.dom) (h' : f.posE z ∈ M'.dom), M'.e ⟨f.posE z, h'⟩ = g.negE (M.e ⟨z, h⟩)
  angle : ∀ z (h : z ∈ M.dom) (h' : f.posE z ∈ M'.dom), M'.angle ⟨f.posE z, h'⟩ = Prod.map (f.φ.D z.1) (g.φ.D (M.e ⟨z, h⟩).1) '' M.angle ⟨z, h⟩

theorem PMatching.ext' {M M' : PMatching v u} (h : ∀ z, z ∈ M.dom ↔ z ∈ M'.dom) (he : ∀ z h h', M.e ⟨z, h⟩ = M'.e ⟨z, h'⟩) (ha : ∀ z h h', M.angle ⟨z, h⟩ = M'.angle ⟨z, h'⟩) : M = M' := by
  obtain ⟨D, e, o, A, i, l⟩ := M
  obtain ⟨D', e', o', A', i', l'⟩ := M'
  obtain rfl : D = D' := Set.ext h
  obtain rfl : e = e' := DFunLike.ext _ _ fun z => he z.1 z.2 z.2
  obtain rfl : A = A' := funext fun z => ha z.1 z.2 z.2
  rfl

theorem IsPMap.unique {f : Iso v v'} {g : Iso u u'} {M : PMatching v u} {M' M'' : PMatching v' u'} (h : IsPMap f g M M') (h' : IsPMap f g M M'') : M' = M'' := by
  refine PMatching.ext' (fun z' => ?_) (fun z' h1 h2 => ?_) fun z' h1 h2 => ?_ <;> obtain ⟨z, rfl⟩ := f.posE.surjective z'
  · rw [h.dom, h'.dom]
  · rw [h.e z ((h.dom z).1 h1), h'.e z ((h.dom z).1 h1)]
  · rw [h.angle z ((h.dom z).1 h1), h'.angle z ((h.dom z).1 h1)]

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi)

include hk hδ hδ' in
/-- **There are finitely many partial matchings.** -/
theorem PMatching.finite (v u : Building H k δ) : Finite (PMatching v u) := by
  have i1 : Finite v.data.pos := v.isBuilding.finite_pos
  have i2 : Finite u.data.neg := u.isBuilding.finite_neg
  let T : Type := Σ D : Set v.data.pos, {e : D ↪ u.data.neg // ∀ z, v.data.orbit z.1.1 = u.data.orbit (e z).1}
  have : ∀ (t : T) (z : t.1), Finite (MatchAngle v u z.1.1 (t.2.1 z).1) := fun t z => finite_matchAngle hk hδ hδ' z.1.2 (t.2.1 z).2 (t.2.2 z)
  have : Finite (Σ t : T, ∀ z : t.1, MatchAngle v u z.1.1 (t.2.1 z).1) := inferInstance
  refine Finite.of_injective (fun M : PMatching v u => (⟨⟨M.dom, M.e, M.orbit⟩, fun z => ⟨M.angle z, M.isAngle z, M.lim z⟩⟩ : Σ t : T, ∀ z : t.1, MatchAngle v u z.1.1 (t.2.1 z).1)) ?_
  refine LeftInverse.injective (g := fun p => ⟨p.1.1, p.1.2.1, p.1.2.2, fun z => (p.2 z).1, fun z => (p.2 z).2.1, fun z => (p.2 z).2.2⟩) fun M => rfl

include hk hδ hδ' in
/-- The image of a partial matching. -/
theorem PMatching.exists_isPMap (f : Iso v v') (g : Iso u u') (M : PMatching v u) : ∃ M' : PMatching v' u', IsPMap f g M M' := by
  let ρ : (f.posE.symm ⁻¹' M.dom : Set v'.data.pos) → M.dom := fun z => ⟨f.posE.symm z.1, z.2⟩
  have hρ : Injective ρ := fun z z' h => Subtype.ext (f.posE.symm.injective (congrArg Subtype.val h))
  have hz : ∀ z, f.φ.φ (ρ z).1.1 = z.1.1 := fun z => congrArg Subtype.val (f.posE.apply_symm_apply z.1)
  have hρ' : ∀ z (h : z ∈ M.dom) (h'), ρ ⟨f.posE z, h'⟩ = ⟨z, h⟩ := fun z h h' => Subtype.ext (f.posE.symm_apply_apply z)
  refine ⟨⟨f.posE.symm ⁻¹' M.dom, (⟨ρ, hρ⟩ : _ ↪ M.dom).trans (M.e.trans g.negE.toEmbedding), fun z => ?_, fun z => Prod.map (f.φ.D (ρ z).1.1) (g.φ.D (M.e (ρ z)).1) '' M.angle (ρ z), fun z => ?_, fun z => ?_⟩, fun z => ?_, fun z h h' => ?_, fun z h h' => ?_⟩
  · have h1 := M.orbit (ρ z)
    rw [← f.orbit hk hδ hδ', ← g.orbit hk hδ hδ', hz] at h1
    exact h1
  · obtain ⟨x, y, hx, hy, h⟩ := M.isAngle (ρ z)
    refine ⟨f.φ.D (ρ z).1.1 x, g.φ.D (M.e (ρ z)).1 y, D_ne_zero f.φ _ hx, D_ne_zero g.φ _ hy, ?_⟩
    rw [h, image_crossAngle, hz]; rfl
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨q, h1, h2⟩ := M.lim (ρ z) w hw
    refine ⟨q, ?_, g.isDirLimit_iff.2 h2⟩
    have h3 := f.isDirLimit_iff.2 h1
    rwa [hz] at h3
  · change f.posE.symm (f.posE z) ∈ M.dom ↔ _
    rw [Equiv.symm_apply_apply]
  · change g.negE (M.e (ρ ⟨f.posE z, h'⟩)) = _
    rw [hρ' z h]
  · change Prod.map (f.φ.D (ρ ⟨f.posE z, h'⟩).1.1) (g.φ.D (M.e (ρ ⟨f.posE z, h'⟩)).1) '' M.angle (ρ ⟨f.posE z, h'⟩) = _
    rw [hρ' z h]

/-! ## 2. Matchings of the buildings with cylinders -/

variable {S S' S₁ S₁' : Type} [Finite S] [Finite S'] [Finite S₁] [Finite S₁'] {hk hδ} {hv : v.data.top = 0} {hu : u.data.top = 0} {hv' : v'.data.top = 0} {hu' : u'.data.top = 0}
  {P : S → orbits H} {P' : S' → orbits H} {P₁ : S₁ → orbits H} {P₁' : S₁' → orbits H}

/-- The positive punctures of `v`. -/
def oldP (z : v.data.pos) : (plus P hk hδ hv).data.pos := ⟨old P hk hδ hv z.1, z.2⟩

/-- The negative punctures of `u`. -/
def oldN (z : u.data.neg) : (plus P' hk hδ hu).data.neg := ⟨old P' hk hδ hu z.1, z.2⟩

/-- The positive puncture of the cylinder `s`. -/
def cylP (s : S) : (plus P hk hδ hv).data.pos := ⟨cyl P hk hδ hv s p0, rfl⟩

/-- The negative puncture of the cylinder `s`. -/
def cylN (s : S') : (plus P' hk hδ hu).data.neg := ⟨cyl P' hk hδ hu s pI, rfl⟩

theorem pos_cases (x : (plus P hk hδ hv).data.pos) : (∃ z, x = oldP z) ∨ ∃ s, x = cylP s := by
  obtain ⟨x, hx⟩ := x
  rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
  · exact Or.inl ⟨⟨y, hx⟩, rfl⟩
  · exact Or.inr ⟨s, Subtype.ext (congrArg (cyl P hk hδ hv s) ((mem_pos_cyl s y).1 hx))⟩

theorem neg_cases (x : (plus P' hk hδ hu).data.neg) : (∃ z, x = oldN z) ∨ ∃ s, x = cylN s := by
  obtain ⟨x, hx⟩ := x
  rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
  · exact Or.inl ⟨⟨y, hx⟩, rfl⟩
  · exact Or.inr ⟨s, Subtype.ext (congrArg (cyl P' hk hδ hu s) ((mem_neg_cyl s y).1 hx))⟩

theorem oldP_inj {z z' : v.data.pos} (h : (oldP z : (plus P hk hδ hv).data.pos) = oldP z') : z = z' := Subtype.ext (old_inj (congrArg Subtype.val h))

theorem oldN_inj {z z' : u.data.neg} (h : (oldN z : (plus P' hk hδ hu).data.neg) = oldN z') : z = z' := Subtype.ext (old_inj (congrArg Subtype.val h))

theorem cylP_inj {s s' : S} (h : (cylP s : (plus P hk hδ hv).data.pos) = cylP s') : s = s' := cyl_fst (congrArg Subtype.val h)

theorem cylN_inj {s s' : S'} (h : (cylN s : (plus P' hk hδ hu).data.neg) = cylN s') : s = s' := cyl_fst (congrArg Subtype.val h)

theorem oldP_ne {z : v.data.pos} {s : S} (h : (oldP z : (plus P hk hδ hv).data.pos) = cylP s) : False := old_ne_cyl _ _ _ (congrArg Subtype.val h)

theorem oldN_ne {z : u.data.neg} {s : S'} (h : (oldN z : (plus P' hk hδ hu).data.neg) = cylN s) : False := old_ne_cyl _ _ _ (congrArg Subtype.val h)

/-- **`N` is `M` on the punctures of `M`, and matches the other punctures of `v` and `u` to trivial cylinders.** -/
structure IsCore (N : Matching (plus P hk hδ hv) (plus P' hk hδ hu)) (M : PMatching v u) : Prop where
  e_old : ∀ z : M.dom, N.e (oldP z.1) = oldN (M.e z)
  e_cyl : ∀ s, ∃ y, N.e (cylP s) = oldN y
  e_free : ∀ z, z ∉ M.dom → ∃ s, N.e (oldP z) = cylN s
  angle : ∀ z : M.dom, N.angle (oldP z.1) = M.angle z

section Core

variable {N : Matching (plus P hk hδ hv) (plus P' hk hδ hu)} {M : PMatching v u}

theorem IsCore.mem_dom (h : IsCore N M) (z : v.data.pos) : z ∈ M.dom ↔ ∃ y, N.e (oldP z) = oldN y := by
  refine ⟨fun hz => ⟨_, h.e_old ⟨z, hz⟩⟩, fun ⟨y, hy⟩ => ?_⟩
  by_contra hz
  obtain ⟨s, hs⟩ := h.e_free z hz
  exact oldN_ne (hy.symm.trans hs)

theorem IsCore.exists_cylP (h : IsCore N M) {y : u.data.neg} (hy : y ∉ range M.e) : ∃ s, N.e (cylP s) = oldN y := by
  obtain ⟨x, hx⟩ := N.e.surjective (oldN y)
  rcases pos_cases x with ⟨z, rfl⟩ | ⟨s, rfl⟩
  · have hz := (h.mem_dom z).2 ⟨y, hx⟩
    exact (hy ⟨⟨z, hz⟩, oldN_inj ((h.e_old ⟨z, hz⟩).symm.trans hx)⟩).elim
  · exact ⟨s, hx⟩

theorem IsCore.notMem_range (h : IsCore N M) {s : S} {y : u.data.neg} (hy : N.e (cylP s) = oldN y) : y ∉ range M.e := by
  rintro ⟨z, rfl⟩
  exact oldP_ne (N.e.injective ((h.e_old z).trans hy.symm))

theorem IsCore.exists_oldP (h : IsCore N M) (s : S') : ∃ z, N.e (oldP z) = cylN s := by
  obtain ⟨x, hx⟩ := N.e.surjective (cylN s)
  rcases pos_cases x with ⟨z, rfl⟩ | ⟨s', rfl⟩
  · exact ⟨z, hx⟩
  · obtain ⟨y, hy⟩ := h.e_cyl s'
    exact (oldN_ne (hy.symm.trans hx)).elim

theorem IsCore.notMem_dom (h : IsCore N M) {s : S'} {z : v.data.pos} (hz : N.e (oldP z) = cylN s) : z ∉ M.dom := fun h1 => oldN_ne ((h.e_old ⟨z, h1⟩).symm.trans hz)

/-! ## 3. The angles at the cylinders -/

/-- The angle at the pair of a cylinder below and a puncture of `u`. -/
theorem angle_cylP (N : Matching (plus P hk hδ hv) (plus P' hk hδ hu)) {s : S} {y : u.data.neg} (hy : N.e (cylP s) = oldN y) :
    (∃ x w, x ≠ 0 ∧ w ≠ 0 ∧ N.angle (cylP s) = crossAngle CylEnd.Sp u.dom p0 y.1 x w) ∧
      ∀ z ∈ N.angle (cylP s), ∃ q, CylEnd.Sp.IsDirLimit (cylU (P s).1 (par (P s))) p0 z.1 q ∧ u.dom.IsDirLimit u.data.u y.1 z.2 q := by
  constructor
  · obtain ⟨x, w, hx, hw, h⟩ := N.isAngle (cylP s)
    refine ⟨x, w, hx, hw, h.trans ?_⟩
    rw [hy]
    exact crossAngle_of_emb (agree_cyl P hk hδ hv s).emb (agree_old P' hk hδ hu).emb (tm_cyl s) tm_old p0 y.1 x w
  · intro z hz
    obtain ⟨q, h1, h2⟩ := N.lim (cylP s) z hz
    rw [hy] at h2
    refine ⟨q, (agree_cyl P hk hδ hv s).isDirLimit_iff.2 ?_, (agree_old P' hk hδ hu).isDirLimit_iff.2 ?_⟩
    · rw [tm_cyl]; exact h1
    · rw [tm_old]; exact h2

/-- The angle at the pair of a puncture of `v` and a cylinder above. -/
theorem angle_cylN (N : Matching (plus P hk hδ hv) (plus P' hk hδ hu)) {s : S'} {y : v.data.pos} (hy : N.e (oldP y) = cylN s) :
    (∃ x w, x ≠ 0 ∧ w ≠ 0 ∧ N.angle (oldP y) = crossAngle v.dom CylEnd.Sp y.1 pI x w) ∧
      ∀ z ∈ N.angle (oldP y), ∃ q, v.dom.IsDirLimit v.data.u y.1 z.1 q ∧ CylEnd.Sp.IsDirLimit (cylU (P' s).1 (par (P' s))) pI z.2 q := by
  constructor
  · obtain ⟨x, w, hx, hw, h⟩ := N.isAngle (oldP y)
    refine ⟨x, w, hx, hw, h.trans ?_⟩
    rw [hy]
    exact crossAngle_of_emb (agree_old P hk hδ hv).emb (agree_cyl P' hk hδ hu s).emb tm_old (tm_cyl s) y.1 pI x w
  · intro z hz
    obtain ⟨q, h1, h2⟩ := N.lim (oldP y) z hz
    rw [hy] at h2
    refine ⟨q, (agree_old P hk hδ hv).isDirLimit_iff.2 ?_, (agree_cyl P' hk hδ hu s).isDirLimit_iff.2 ?_⟩
    · rw [tm_old]; exact h1
    · rw [tm_cyl]; exact h2

end Core

section Unique

include hk hδ hδ'

/-- Limits along rays are unique. -/
theorem dirLimit_unique (α : Building H k δ) {z : α.dom.S} (hz : z ∈ α.data.pos ∨ z ∈ α.data.neg) {w : E2} (hw : w ≠ 0) {q q' : Q} (h : α.dom.IsDirLimit α.data.u z w q) (h' : α.dom.IsDirLimit α.data.u z w q') : q = q' := by
  obtain ⟨P, hP⟩ := α.isBuilding.exists_orbit (z := z) (hz.imp Or.inl Or.inl)
  have key : ∀ ε, IsEndSign ε → α.dom.HasEnd k (δ (some P)) ε P.1 α.data.a α.data.u z → q = q' := fun ε hε h1 => by
    obtain ⟨φ, hφ, c, γ, -, r1⟩ := α.exists_endRep hδ hε h1
    obtain ⟨r, hr, θ, h2⟩ := hφ.exists_dir hw
    have h3 := r1.isDirLimit_iff hε hk (hδ' _) hφ hr h2 (q := q)
    have h4 := r1.isDirLimit_iff hε hk (hδ' _) hφ hr h2 (q := q')
    exact (h3.1 h).trans (h4.1 h').symm
  rcases hz with hz | hz
  · exact key 1 (Or.inl rfl) (α.isBuilding.end_pos z (Or.inl hz) P hP)
  · exact key (-1) (Or.inr rfl) (α.isBuilding.end_neg z (Or.inl hz) P hP)

end Unique

/-- The rotation of a cylinder below which maps an angle to a given one. -/
theorem exists_rot_z {β β' : NodedSurface} {l : E2 → Q → Prop} {l' : E2 → Q → Prop} (g : β.Iso β') {y : β.S} (hl : ∀ {w q}, l w q → l' (g.D y w) q) (hu : ∀ {w q q'}, w ≠ 0 → l' w q → l' w q' → q = q')
    {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} {A A' : Set (E2 × E2)} (hA : ∃ x w, x ≠ 0 ∧ w ≠ 0 ∧ A = crossAngle CylEnd.Sp β p0 y x w) (hA' : ∃ x w, x ≠ 0 ∧ w ≠ 0 ∧ A' = crossAngle CylEnd.Sp β' p0 (g.φ y) x w)
    (h : ∀ z ∈ A, ∃ q, CylEnd.Sp.IsDirLimit (cylU P γ) p0 z.1 q ∧ l z.2 q) (h' : ∀ z ∈ A', ∃ q, CylEnd.Sp.IsDirLimit (cylU P γ) p0 z.1 q ∧ l' z.2 q) :
    ∃ b : ℝ, P.k • (b : S¹) = 0 ∧ ∀ r : ℝ, A' = Prod.map ((shift (r, b)).D p0) (g.D y) '' A := by
  obtain ⟨x, w, hx, hw, rfl⟩ := hA
  obtain ⟨x', w', hx', hw', rfl⟩ := hA'
  obtain ⟨ψ, hψ⟩ := β'.exists_isHolChart (g.φ y)
  have hgw := D_ne_zero g y hw
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective (CylEnd.Sp.dir zt p0 x' + β'.dir ψ (g.φ y) w' - β'.dir ψ (g.φ y) (g.D y w))
  obtain ⟨x'', hx'', h1⟩ := hz.exists_vec θ
  have hd : CylEnd.Sp.dir zt p0 x'' = (θ : S¹) := NodedSurface.dir_eq one_pos (by rw [h1, Complex.ofReal_one, one_mul])
  obtain ⟨q, l1, l2⟩ := h (x, w) ((mem_crossAngle_iff hz (IsHolChart.comp_iso g hψ) hx hw).2 ⟨hx, hw, rfl⟩)
  obtain ⟨q', l3, l4⟩ := h' (x'', g.D y w) ((mem_crossAngle_iff hz hψ hx' hw').2 ⟨hx'', hgw, by rw [hd]; exact (congrArg (· + _) hθ).trans (sub_add_cancel _ _)⟩)
  have h2 : q = q' := hu hgw (hl l2) l4
  have h3 : P.k • CylEnd.Sp.dir zt p0 x = P.k • CylEnd.Sp.dir zt p0 x'' := γ.2.inj (((isDirLimit_z hx).1 l1).symm.trans (h2.trans ((isDirLimit_z hx'').1 l3)))
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (CylEnd.Sp.dir zt p0 x'' - CylEnd.Sp.dir zt p0 x)
  refine ⟨b, by rw [show (b : S¹) = _ from hb, smul_sub, h3, sub_self], fun r => ?_⟩
  have h4 := image_crossAngle (shift (r, b)) g p0 y x w
  rw [h4]
  have h5 : (shift (r, b)).φ p0 = p0 := shift_p0 _
  rw [h5]
  refine (crossAngle_eq_iff hz hψ hx' hw' (D_ne_zero _ _ hx) hgw).2 ?_
  rw [dir_shift_z _ hx, show (((r, b) : ℝ × ℝ).2 : S¹) = _ from hb, add_sub_cancel, hd, show (θ : S¹) = _ from hθ, sub_add_cancel]

/-- The rotation of a cylinder above which maps an angle to a given one. -/
theorem exists_rot_e {β β' : NodedSurface} {l : E2 → Q → Prop} {l' : E2 → Q → Prop} (g : β.Iso β') {y : β.S} (hl : ∀ {w q}, l w q → l' (g.D y w) q) (hu : ∀ {w q q'}, w ≠ 0 → l' w q → l' w q' → q = q')
    {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} {A A' : Set (E2 × E2)} (hA : ∃ w x, w ≠ 0 ∧ x ≠ 0 ∧ A = crossAngle β CylEnd.Sp y pI w x) (hA' : ∃ w x, w ≠ 0 ∧ x ≠ 0 ∧ A' = crossAngle β' CylEnd.Sp (g.φ y) pI w x)
    (h : ∀ z ∈ A, ∃ q, l z.1 q ∧ CylEnd.Sp.IsDirLimit (cylU P γ) pI z.2 q) (h' : ∀ z ∈ A', ∃ q, l' z.1 q ∧ CylEnd.Sp.IsDirLimit (cylU P γ) pI z.2 q) :
    ∃ b : ℝ, P.k • (b : S¹) = 0 ∧ ∀ r : ℝ, A' = Prod.map (g.D y) ((shift (r, b)).D pI) '' A := by
  obtain ⟨w, x, hw, hx, rfl⟩ := hA
  obtain ⟨w', x', hw', hx', rfl⟩ := hA'
  obtain ⟨ψ, hψ⟩ := β'.exists_isHolChart (g.φ y)
  have hgw := D_ne_zero g y hw
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective (β'.dir ψ (g.φ y) w' + CylEnd.Sp.dir et pI x' - β'.dir ψ (g.φ y) (g.D y w))
  obtain ⟨x'', hx'', h1⟩ := he.exists_vec θ
  have hd : CylEnd.Sp.dir et pI x'' = (θ : S¹) := NodedSurface.dir_eq one_pos (by rw [h1, Complex.ofReal_one, one_mul])
  obtain ⟨q, l2, l1⟩ := h (w, x) ((mem_crossAngle_iff (IsHolChart.comp_iso g hψ) he hw hx).2 ⟨hw, hx, rfl⟩)
  obtain ⟨q', l4, l3⟩ := h' (g.D y w, x'') ((mem_crossAngle_iff hψ he hw' hx').2 ⟨hgw, hx'', by rw [hd]; exact (congrArg (_ + ·) hθ).trans (add_sub_cancel _ _)⟩)
  have h2 : q = q' := hu hgw (hl l2) l4
  have h3 : P.k • CylEnd.Sp.dir et pI x = P.k • CylEnd.Sp.dir et pI x'' := neg_injective (γ.2.inj (((isDirLimit_e hx).1 l1).symm.trans (h2.trans ((isDirLimit_e hx'').1 l3))))
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (CylEnd.Sp.dir et pI x - CylEnd.Sp.dir et pI x'')
  refine ⟨b, by rw [show (b : S¹) = _ from hb, smul_sub, h3, sub_self], fun r => ?_⟩
  have h4 := image_crossAngle g (shift (r, b)) y pI w x
  rw [h4]
  have h5 : (shift (r, b)).φ pI = pI := shift_pI _
  rw [h5]
  refine (crossAngle_eq_iff hψ he hw' hx' hgw (D_ne_zero _ _ hx)).2 ?_
  rw [dir_shift_e _ hx, show (((r, b) : ℝ × ℝ).2 : S¹) = _ from hb, sub_sub_cancel, hd, show (θ : S¹) = _ from hθ, add_sub_cancel]

end Building

end SFT
