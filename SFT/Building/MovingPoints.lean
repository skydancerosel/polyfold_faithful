import SFT.Building.MultiUniversal

/-!
# Moving the marked points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §8.4 and Section 9; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.19.

Let `o ↦ α_o`, `o = (a, v)`, be a uniformizing family with the marked points `z`, and let `x = (x_z)_z` be points of `S` near them. The surface `α_o` with the marked points
`x_z` instead of `z` is isomorphic to a member `α_{μ(o,x)}` of the family, by the germ `φ_x = φ_{o,x}` of isomorphisms with `φ_{0,z} = Id`:

  `φ_{o,x} : (S_a, j(v), x) → (S_{a'}, j(v'), z)`, `(a', v') = μ(o, x)`.

* **`MovingGerm`**, **`exists_movingGerm`**: the germ. It is the identity for `x = z`, for all `o` near `0`.
* **`MovingGerm.apply_point`**: `φ_{o,x}(x_z) = z` for every `z`, also if the labels of the points are equal.
* **`MovingGerm.smoothIsoAt`**: `φ_{o,x}` and its inverse are smooth families in `(o, x) = (a, v, x)`, in the coordinates `movePt`;
  **`MovingGerm.exists_lift`**, **`MovingGerm.exists_lift_inv`**: they are smooth maps of `(a, v, x, p)` for `p` off the nodal points.
* **`FamilySystem.exists_movingGerm`**, `FamilySystem.movingGerm`: for a disjoint union of surfaces there is one such germ for each piece. So `φ_x` acts on each piece by its own points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

variable {L : Type} {α : MarkedSurface L}

/-! ## 1. The parameters `(a, v, x)` -/

/-- **The parameter `(a, j(v), x)`**: the surface `α_o` with the marked points `x`. -/
def movePar (F : LocalFamily α) (o : F.O) (x : α.marks → α.X.S) : DomainPar F.𝒟 α.marks := (F.a o, ⟨F.𝔡.j o.1.2, F.agreesOn o⟩, x)

theorem movePar_val (F : LocalFamily α) (o : F.O) : movePar F o Subtype.val = F.toDomainPar o := rfl

theorem smoothInto_movePar (F : LocalFamily α) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {o : W → F.O} {x : W → α.marks → α.X.S} {w₀ : W}
    (ho : ContDiffAt ℝ ∞ (fun w => (o w).1) w₀) (hx : ∀ i, ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, E2) ∞ (fun w => x w i) w₀) :
    SmoothInto (fun w => movePar F (o w) (x w)) w₀ :=
  ⟨contDiffAt_fst.comp w₀ ho, SmoothFamilyAt.comp (τ := fun w => (o w).1.2) (F.smoothJ (o w₀)) (contDiffAt_snd.comp w₀ ho), hx⟩

/-- The coordinates `(a, v, ξ)` of the parameters `(a, v, x)`: `ξ_z` is the coordinate of `x_z` in the chart at `z`. -/
abbrev MoveSpace (F : LocalFamily α) : Type := F.Param × (α.marks → E2)

open Classical in
/-- The parameter `o = (a, v)`; it is `0` off the set `O`. -/
def moveO (F : LocalFamily α) (w : MoveSpace F) : F.O := if h : w.1 ∈ F.O then ⟨w.1, h⟩ else 0

/-- The points `x_z`. -/
def movePt (α : MarkedSurface L) (ξ : α.marks → E2) (i : α.marks) : α.X.S := (chartAt E2 i.1).symm (ξ i)

/-- The coordinates of the marked points. -/
def movePtZero (α : MarkedSurface L) : α.marks → E2 := fun i => chartAt E2 i.1 i.1

/-- The centre `(0, z)`. -/
def moveZero (F : LocalFamily α) : MoveSpace F := (0, movePtZero α)

theorem moveO_eq (F : LocalFamily α) {w : MoveSpace F} (h : w.1 ∈ F.O) : moveO F w = ⟨w.1, h⟩ := dif_pos h

theorem moveO_zero (F : LocalFamily α) : moveO F (moveZero F) = 0 := moveO_eq F F.zero_mem

theorem movePt_zero (α : MarkedSurface L) : movePt α (movePtZero α) = Subtype.val :=
  funext fun i => (chartAt E2 i.1).left_inv (mem_chart_source E2 i.1)

theorem eventually_moveO (F : LocalFamily α) : ∀ᶠ w in 𝓝 (moveZero F), ∃ h : w.1 ∈ F.O, moveO F w = ⟨w.1, h⟩ := by
  have h1 : ∀ᶠ w : MoveSpace F in 𝓝 (moveZero F), w.1 ∈ F.O := continuousAt_fst.eventually (F.isOpen_O.mem_nhds F.zero_mem)
  exact h1.mono fun w h => ⟨h, moveO_eq F h⟩

/-- The parameters `(a, v, x)` in the coordinates. -/
def moveTau (F : LocalFamily α) (w : MoveSpace F) : DomainPar F.𝒟 α.marks := movePar F (moveO F w) (movePt α w.2)

theorem moveTau_zero (F : LocalFamily α) : moveTau F (moveZero F) = F.toDomainPar 0 :=
  (congrArg₂ (movePar F) (moveO_zero F) (movePt_zero α))

theorem eventually_smoothInto_moveTau [Fintype α.marks] (F : LocalFamily α) : ∀ᶠ w in 𝓝 (moveZero F), SmoothInto (moveTau F) w := by
  have h1 := (eventually_moveO F).eventually_nhds
  have h2 : ∀ᶠ w : MoveSpace F in 𝓝 (moveZero F), ∀ i : α.marks, w.2 i ∈ (chartAt E2 i.1).target := eventually_all.2 fun i => by
    have h3 : ContinuousAt (fun w : MoveSpace F => w.2 i) (moveZero F) := ((continuous_apply i).comp continuous_snd).continuousAt
    exact h3.eventually ((chartAt E2 i.1).open_target.mem_nhds (mem_chart_target E2 i.1))
  filter_upwards [h1, h2] with w a1 a2
  refine smoothInto_movePar F ?_ fun i => ?_
  · refine (contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := w)).congr_of_eventuallyEq (a1.mono fun w' h => ?_)
    obtain ⟨h, e⟩ := h
    exact congrArg Subtype.val e
  · have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 i.1).symm (w.2 i) := (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (n := ∞) (x := i.1)).contMDiffAt
      ((chartAt E2 i.1).open_target.mem_nhds (a2 i))
    have h4 : ContDiff ℝ ∞ fun w : MoveSpace F => w.2 i := (contDiff_pi.1 contDiff_id i).comp contDiff_snd
    exact ContMDiffAt.comp w h3 h4.contMDiff.contMDiffAt

/-! ## 2. The germ -/

/-- **The germ `φ_{o,x} : (S_a, j(v), x) → α_{μ(o,x)}`**, with `φ_{o,x} = Id` for `x = z`. -/
structure MovingGerm (F : LocalFamily α) where
  /-- the parameter of the target -/
  μ : DomainPar F.𝒟 α.marks → F.O
  /-- the isomorphisms -/
  φ : ∀ t : DomainPar F.𝒟 α.marks, F.𝒟.Glued (GluingProfile.exponential.par t.1) → F.𝒟.Glued (F.c .exponential (μ t))
  smooth : ∀ᶠ t in 𝓝 (F.toDomainPar 0), IsSmoothGermAt .exponential (markLabel α) F μ φ t
  /-- the identity for `x = z` -/
  ident : ∀ᶠ o in 𝓝 (0 : F.O), μ (F.toDomainPar o) = o ∧
    ∀ p ∈ F.𝒟.dom (F.c .exponential o), φ (F.toDomainPar o) (F.𝒟.proj (F.c .exponential o) p) = F.𝒟.proj (F.c .exponential (μ (F.toDomainPar o))) p

/-- **The germ exists**, for every uniformizing family. -/
theorem exists_movingGerm {F : LocalFamily α} (h : IsUniformizing .exponential F) : Nonempty (MovingGerm F) := by
  have : Finite α.marks := h.adm.finite
  obtain ⟨μ, φ, h1, h2, h3⟩ := theorem_2_19 L _ _ h α.X F.𝒟 α.marks (markLabel α) (F.toDomainPar 0) (F.goodPoints h.adm 0) 0 (F.toDomIso h.adm 0)
  refine ⟨⟨μ, φ, h3, ?_⟩⟩
  have hsc : ContinuousAt F.toDomainPar (0 : F.O) := (F.smoothVia 0).continuousAt continuousAt_subtype_val
  have hdom : ∀ c : PlumbingPar α.X, ∀ q, q ∉ F.𝒟.union → q ∈ F.𝒟.dom c := fun c q hq =>
    mem_dom_of_not_mem fun x hx => hq (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
  have hid : CoreContinuousAt F.𝒟 F.𝒟 (F.c .exponential) (F.c .exponential) (fun _ ζ => ζ) (0 : F.O) :=
    (coreSmoothAt_id F.𝒟 (Subtype.val : F.O → F.Param) (F.continuous_c .exponential).continuousAt).coreContinuousAt continuousAt_subtype_val
  have key := h.germ_unique (T := F.O) (t₀ := 0) (𝒟' := F.𝒟) (c' := F.c .exponential) (μ := fun o => o) (μ' := fun o => μ (F.toDomainPar o)) (f := fun _ ζ => ζ)
    (f' := fun o ζ => φ (F.toDomainPar o) ζ) continuousAt_id (ContinuousAt.comp (g := μ) h3.self_of_nhds.continuousAt hsc) hid
    (h3.self_of_nhds.coreContinuousAt.pullback (s := F.toDomainPar) hsc) (by
      filter_upwards [hsc.eventually h3] with o ho
      obtain ⟨χ, hχ⟩ := ho.iso
      exact ⟨(F.toDomIso h.adm o).symm.trans χ, hχ⟩) fun p hp =>
      ⟨p, hdom _ p hp, fun hn => hp (mem_union.2 ⟨⟨p, hn⟩, self_mem_cdisk ⟨p, hn⟩ zero_le_one⟩), rfl, h2 _ p (hdom _ p hp) rfl⟩
  filter_upwards [key] with o ho
  exact ⟨ho.1, fun p hp => ho.2 _ p hp rfl⟩

namespace MovingGerm

variable {F : LocalFamily α} (g : MovingGerm F)

/-- The inverse isomorphisms. -/
def inv (t : DomainPar F.𝒟 α.marks) : F.𝒟.Glued (F.c .exponential (g.μ t)) → F.𝒟.Glued (GluingProfile.exponential.par t.1) := invFam g.φ t

theorem inv_apply : ∀ᶠ t in 𝓝 (F.toDomainPar 0), (∀ ζ, g.inv t (g.φ t ζ) = ζ) ∧ ∀ ζ, g.φ t (g.inv t ζ) = ζ := by
  filter_upwards [g.smooth] with t ht
  obtain ⟨χ, hχ⟩ := ht.iso
  have h1 : Injective (g.φ t) := fun x y hxy => χ.φ.injective ((hχ x).trans (hxy.trans (hχ y).symm))
  have h2 : Surjective (g.φ t) := fun y => by obtain ⟨x, hx⟩ := χ.φ.surjective y; exact ⟨x, (hχ x).symm.trans hx⟩
  exact ⟨leftInverse_invFun h1, rightInverse_invFun h2⟩

theorem μ_zero : g.μ (F.toDomainPar 0) = 0 := g.ident.self_of_nhds.1

/-- **`φ_{o,x}(x_z) = z`**, for every marked point `z`; the points with one label are not interchanged. -/
theorem apply_point [Finite α.marks] (hα : α.Admissible) : ∀ᶠ t in 𝓝 (F.toDomainPar 0), ∀ i,
    g.φ t (F.𝒟.proj (GluingProfile.exponential.par t.1) (t.2.2 i)) = F.𝒟.proj (F.c .exponential (g.μ t)) i.1 := by
  refine eventually_all.2 fun i => ?_
  have hiu : i.1 ∉ F.𝒟.union := fun h => disjoint_left.1 F.off_marks h i.2
  have hin : i.1 ∉ nodalPts α.X := disjoint_left.1 hα.off_nodes i.2
  have hid : i.1 ∈ F.𝒟.dom (GluingProfile.exponential.par (F.toDomainPar (0 : F.O)).1) := F.marks_dom .exponential 0 i.2
  obtain ⟨Φ, a1, a2, a3⟩ := g.smooth.self_of_nhds.coreContinuousAt i.1 hid hin
  have key : ∀ {c : PlumbingPar α.X} {p q : α.X.S}, p ∉ F.𝒟.union → p ∈ F.𝒟.dom c → q ∈ F.𝒟.dom c → F.𝒟.proj c p = F.𝒟.proj c q → p = q := fun hp hpd hqd h => by
    rcases (proj_eq_iff hpd hqd).1 h with h | ⟨x, h⟩
    · exact h
    · exact absurd (mem_union.2 ⟨x, disk_subset_cdisk _ _ h.2.1⟩) hp
  have b0 : Φ (F.toDomainPar 0, i.1) = i.1 := by
    obtain ⟨b1, b2⟩ := a3.self_of_nhds
    refine (key hiu (F.marks_dom .exponential _ i.2) b1 ?_).symm
    exact (b2.trans (g.ident.self_of_nhds.2 i.1 hid)).symm
  have hι : ContinuousAt (fun t : DomainPar F.𝒟 α.marks => (t, t.2.2 i)) (F.toDomainPar 0) :=
    continuousAt_id.prodMk ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).continuousAt
  have hΦ : ContinuousAt (fun t : DomainPar F.𝒟 α.marks => Φ (t, t.2.2 i)) (F.toDomainPar 0) := ContinuousAt.comp (f := fun t : DomainPar F.𝒟 α.marks => (t, t.2.2 i)) a1 hι
  -- near `i` there is no other marked point
  have hN : F.𝒟.unionᶜ ∩ (α.marks \ {i.1})ᶜ ∈ 𝓝 (Φ (F.toDomainPar 0, (F.toDomainPar 0).2.2 i)) := by
    change _ ∈ 𝓝 (Φ (F.toDomainPar 0, i.1))
    rw [b0]
    exact inter_mem (isClosed_union.isOpen_compl.mem_nhds hiu) ((((toFinite α.marks).subset sdiff_subset).isClosed).isOpen_compl.mem_nhds fun h => h.2 rfl)
  filter_upwards [hΦ.eventually hN, hι.eventually a3, g.smooth] with t c1 c2 c3
  obtain ⟨χ, hχ⟩ := c3.iso
  have c4 : g.φ t (F.𝒟.proj (GluingProfile.exponential.par t.1) (t.2.2 i)) ∈ (F.surf .exponential (g.μ t)).P (markLabel α i) := by
    have d1 : F.𝒟.proj (GluingProfile.exponential.par t.1) (t.2.2 i) ∈ (domSurf .exponential (markLabel α) t).P (markLabel α i) :=
      mem_image_of_mem _ (mem_image_of_mem _ rfl)
    have d2 := (χ.2 (markLabel α i)).subset (mem_image_of_mem _ d1)
    exact (hχ _) ▸ d2
  obtain ⟨m, hm, c5⟩ := c4
  have hm' : m ∈ α.marks := mem_iUnion_of_mem _ hm
  have c6 : Φ (t, t.2.2 i) = m := key c1.1 c2.1 (F.marks_dom .exponential _ hm') (c2.2.trans c5.symm)
  have c7 : m = i.1 := by
    by_contra hne
    exact c1.2 (c6 ▸ ⟨hm', hne⟩)
  exact c5.symm.trans (congrArg _ c7)

/-! ## 3. Smoothness in `(a, v, x)` -/

/-- **`φ_{o,x}` and `φ_{o,x}⁻¹` are smooth families of isomorphisms** in every smooth family of parameters `(o(w), x(w))`. -/
theorem smoothIsoAt_of {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {τ : W → DomainPar F.𝒟 α.marks} {w₀ : W}
    (h0 : ∀ᶠ t in 𝓝 (τ w₀), IsSmoothGermAt .exponential (markLabel α) F g.μ g.φ t) (hτ : ∀ᶠ w in 𝓝 w₀, SmoothInto τ w) :
    SmoothIsoAt F.𝒟 F.𝒟 id (fun w => (τ w).1) (fun w => F.a (g.μ (τ w))) (fun w => g.φ (τ w)) (fun w => g.inv (τ w)) w₀ :=
  IsSmoothGermAt.smoothIsoAt h0 rfl hτ

/-- **`φ_{o,x}` and `φ_{o,x}⁻¹` are smooth families in `(a, v, x)`**, near `(0, 0, z)`. -/
theorem smoothIsoAt [Fintype α.marks] : ∀ᶠ w in 𝓝 (moveZero F), SmoothIsoAt F.𝒟 F.𝒟 id (fun w => (moveTau F w).1) (fun w => F.a (g.μ (moveTau F w)))
    (fun w => g.φ (moveTau F w)) (fun w => g.inv (moveTau F w)) w := by
  have h1 := eventually_smoothInto_moveTau F
  have h2 : ∀ᶠ w in 𝓝 (moveZero F), ∀ᶠ t in 𝓝 (moveTau F w), IsSmoothGermAt .exponential (markLabel α) F g.μ g.φ t :=
    h1.self_of_nhds.continuousAt.eventually (by rw [moveTau_zero]; exact g.smooth.eventually_nhds)
  filter_upwards [h1.eventually_nhds, h2] with w a1 a2 using g.smoothIsoAt_of a2 a1

/-- **`μ(a, v, x)` is a smooth function.** -/
theorem contDiffAt_μ [Fintype α.marks] : ∀ᶠ w in 𝓝 (moveZero F), ContDiffAt ℝ ∞ (fun w => (g.μ (moveTau F w)).1) w := by
  have h1 := eventually_smoothInto_moveTau F
  have h2 : ∀ᶠ w in 𝓝 (moveZero F), IsSmoothGermAt .exponential (markLabel α) F g.μ g.φ (moveTau F w) :=
    h1.self_of_nhds.continuousAt.eventually (by rw [moveTau_zero]; exact g.smooth)
  filter_upwards [h1, h2] with w a1 a2 using (a2.smooth _ _ w rfl a1).1

/-- **`φ_{o,x}(p)` is smooth in `(a, v, x, p)`** near `(0, 0, z, p₀)`, for every `p₀` which is not a nodal point: it is the class of `Φ(a, v, x, p)`, with `Φ(0, 0, z, p₀) = p₀` off the discs. -/
theorem exists_lift [Fintype α.marks] {p₀ : α.X.S} (hp : p₀ ∉ F.𝒟.union) : ∃ Φ : MoveSpace F × α.X.S → α.X.S,
    (∀ᶠ y in 𝓝 (moveZero F, p₀), ContMDiffAt (𝓘(ℝ, MoveSpace F).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Φ y) ∧ Φ (moveZero F, p₀) = p₀ ∧
    ∀ᶠ z in 𝓝 (moveZero F, p₀), Φ z ∈ F.𝒟.dom (F.c .exponential (g.μ (moveTau F z.1))) ∧
      F.𝒟.proj (F.c .exponential (g.μ (moveTau F z.1))) (Φ z) = g.φ (moveTau F z.1) (F.𝒟.proj (GluingProfile.exponential.par (moveTau F z.1).1) z.2) := by
  have hn : p₀ ∉ nodalPts α.X := fun hn => hp (mem_union.2 ⟨⟨p₀, hn⟩, self_mem_cdisk ⟨p₀, hn⟩ zero_le_one⟩)
  have hd : ∀ c : PlumbingPar α.X, p₀ ∈ F.𝒟.dom c := fun c => mem_dom_of_not_mem fun x hx => hp (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
  obtain ⟨Φ, a1, -, a3⟩ := g.smoothIsoAt.self_of_nhds.lifts p₀ (hd _) hn
  refine ⟨Φ, a1, ?_, a3⟩
  obtain ⟨b1, b2⟩ := a3.self_of_nhds
  have b3 : g.φ (moveTau F (moveZero F)) (F.𝒟.proj (GluingProfile.exponential.par (moveTau F (moveZero F)).1) p₀) = F.𝒟.proj (F.c .exponential (g.μ (moveTau F (moveZero F)))) p₀ := by
    rw [moveTau_zero]; exact g.ident.self_of_nhds.2 p₀ (hd _)
  rcases (proj_eq_iff (hd _) b1).1 (b3.symm.trans b2.symm) with h | ⟨x, h⟩
  · exact h.symm
  · exact absurd (mem_union.2 ⟨x, disk_subset_cdisk _ _ h.2.1⟩) hp

/-- **`φ_{o,x}⁻¹(p)` is smooth in `(a, v, x, p)`** near `(0, 0, z, p₀)`, for `p₀` off the discs. -/
theorem exists_lift_inv [Fintype α.marks] {p₀ : α.X.S} (hp : p₀ ∉ F.𝒟.union) : ∃ Φ : MoveSpace F × α.X.S → α.X.S,
    (∀ᶠ y in 𝓝 (moveZero F, p₀), ContMDiffAt (𝓘(ℝ, MoveSpace F).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Φ y) ∧ Φ (moveZero F, p₀) = p₀ ∧
    ∀ᶠ z in 𝓝 (moveZero F, p₀), Φ z ∈ F.𝒟.dom (GluingProfile.exponential.par (moveTau F z.1).1) ∧
      F.𝒟.proj (GluingProfile.exponential.par (moveTau F z.1).1) (Φ z) = g.inv (moveTau F z.1) (F.𝒟.proj (F.c .exponential (g.μ (moveTau F z.1))) z.2) := by
  have hn : p₀ ∉ nodalPts α.X := fun hn => hp (mem_union.2 ⟨⟨p₀, hn⟩, self_mem_cdisk ⟨p₀, hn⟩ zero_le_one⟩)
  have hd : ∀ c : PlumbingPar α.X, p₀ ∈ F.𝒟.dom c := fun c => mem_dom_of_not_mem fun x hx => hp (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
  obtain ⟨Φ, a1, -, a3⟩ := g.smoothIsoAt.self_of_nhds.lifts' p₀ (hd _) hn
  refine ⟨Φ, a1, ?_, a3⟩
  obtain ⟨b1, b2⟩ := a3.self_of_nhds
  have b3 : g.inv (moveTau F (moveZero F)) (F.𝒟.proj (F.c .exponential (g.μ (moveTau F (moveZero F)))) p₀) = F.𝒟.proj (GluingProfile.exponential.par (moveTau F (moveZero F)).1) p₀ := by
    rw [moveTau_zero]
    exact (congrArg (g.inv _) (g.ident.self_of_nhds.2 p₀ (hd _))).symm.trans (g.inv_apply.self_of_nhds.1 _)
  rcases (proj_eq_iff (hd _) b1).1 (b3.symm.trans b2.symm) with h | ⟨x, h⟩
  · exact h.symm
  · exact absurd (mem_union.2 ⟨x, disk_subset_cdisk _ _ h.2.1⟩) hp

end MovingGerm

/-! ## 4. Disjoint unions -/

namespace FamilySystem

variable {I : Type} [Finite I] {β : I → MarkedSurface L} {S : GluingSystem β} (T : FamilySystem S)

theorem exists_movingGerm : Nonempty (∀ c, MovingGerm (T.F c)) := ⟨fun c => (SFT.exists_movingGerm (T.isUniformizing c)).some⟩

/-- **The germs `φ_x`**, one for each piece. -/
def movingGerm (c : I) : MovingGerm (T.F c) := (SFT.exists_movingGerm (T.isUniformizing c)).some

/-- The germs `φ_x` as a germ of isomorphisms of the disjoint unions. -/
def movingTotal : Germ T (fun c => markLabel (β c)) fun c => (T.F c).toDomainPar 0 where
  e := Equiv.refl I
  μ c := (T.movingGerm c).μ
  φ c := (T.movingGerm c).φ
  smooth c := (T.movingGerm c).smooth

end FamilySystem

end SFT
