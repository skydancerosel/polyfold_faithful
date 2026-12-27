import SFT.Building.MatchCount
import SFT.Building.BuildingAut

/-!
# Isomorphisms of stacked buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4: a morphism of buildings `(α₀, b̂₁, …, α_d) → (α₀', b̂₁', …, α_d')` consists of morphisms of the floors
which are compatible with the `b̂ᵢ`.

* `Building.Iso.posE`, `negE`: an isomorphism maps the free punctures to the free punctures.
* **`Building.Matching.map f g M`**: isomorphisms `f : α ≅ α'`, `g : β ≅ β'` carry a matching of `α`, `β` to one of `α'`, `β'`; `IsMap f g M M'` says that `M'` is the image of `M`; `isMap_iff`.
* `Building.stackMap`: compatible isomorphisms of `α` and `β` give an isomorphism of the stacked buildings; `lowerOf`, `upperOf`: the converse.
* **`Building.stackIsoEquiv`**: the isomorphisms of the stacked buildings are the pairs `(f, g)` with `M.map f g = M'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-- Isomorphisms carry angle classes to angle classes. -/
theorem NodedSurface.image_crossAngle {X X' Y Y' : NodedSurface} (f : X.Iso X') (g : Y.Iso Y') (x : X.S) (y : Y.S) (v w : E2) :
    Prod.map (f.D x) (g.D y) '' crossAngle X Y x y v w = crossAngle X' Y' (f.φ x) (g.φ y) (f.D x v) (g.D y w) := by
  ext z
  constructor
  · rintro ⟨_, ⟨r, r', hr, hr', θ, rfl⟩, rfl⟩
    exact ⟨r, r', hr, hr', θ, by simp only [Prod.map_apply, map_smul, f.D_rot, g.D_rot]⟩
  · rintro ⟨r, r', hr, hr', θ, rfl⟩
    exact ⟨_, ⟨r, r', hr, hr', θ, rfl⟩, by simp only [Prod.map_apply, map_smul, f.D_rot, g.D_rot]⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ : OrbitsStar H → ℝ}

namespace Building

variable {α α' α'' β β' β'' : Building H k δ}

/-! ## 1. Free punctures and directional limits -/

theorem Iso.mem_pos (f : Iso α α') (x : α.dom.S) : f.φ.φ x ∈ α'.data.pos ↔ x ∈ α.data.pos := by rw [← f.pos]; exact f.φ.injective.mem_set_image

theorem Iso.mem_neg (f : Iso α α') (x : α.dom.S) : f.φ.φ x ∈ α'.data.neg ↔ x ∈ α.data.neg := by rw [← f.neg]; exact f.φ.injective.mem_set_image

theorem Iso.mem_mark (f : Iso α α') (x : α.dom.S) : f.φ.φ x ∈ α'.data.mark ↔ x ∈ α.data.mark := by rw [← f.mark]; exact f.φ.injective.mem_set_image

/-- The bijection of the positive free punctures. -/
def Iso.posE (f : Iso α α') : α.data.pos ≃ α'.data.pos := f.φ.φ.toEquiv.subtypeEquiv fun x => (f.mem_pos x).symm

/-- The bijection of the negative free punctures. -/
def Iso.negE (f : Iso α α') : α.data.neg ≃ α'.data.neg := f.φ.φ.toEquiv.subtypeEquiv fun x => (f.mem_neg x).symm

@[simp] theorem Iso.posE_coe (f : Iso α α') (z : α.data.pos) : (f.posE z).1 = f.φ.φ z.1 := rfl

@[simp] theorem Iso.negE_coe (f : Iso α α') (z : α.data.neg) : (f.negE z).1 = f.φ.φ z.1 := rfl

/-- **Isomorphisms preserve the directional limits.** -/
theorem Iso.isDirLimit_iff (f : Iso α α') {x : α.dom.S} {v : E2} {q : Q} : α'.dom.IsDirLimit α'.data.u (f.φ.φ x) (f.φ.D x v) q ↔ α.dom.IsDirLimit α.data.u x v q := by
  refine (NodedSurface.isEmb_iso f.φ).isDirLimit_iff.symm.trans ?_
  have h : ∀ᶠ y in 𝓝[≠] x, α'.data.u (f.φ.φ y) = α.data.u y := (α.isBuilding.eventually_punct x).mono fun y hy => f.comm_u y hy.1
  exact ⟨fun h1 => h1.congr_near (h.mono fun _ h => h.symm), fun h1 => h1.congr_near h⟩

/-! ## 2. The image of a matching -/

namespace Matching

@[ext] theorem ext' {M M' : Matching α β} (h : M.e = M'.e) (h' : ∀ z, M.angle z = M'.angle z) : M = M' := by
  obtain ⟨e, _, A, _, _⟩ := M
  obtain ⟨e', _, A', _, _⟩ := M'
  obtain rfl : e = e' := h
  obtain rfl : A = A' := funext h'
  rfl

/-- `M'` is the image of `M` under the isomorphisms `f`, `g`. -/
structure IsMap (f : Iso α α') (g : Iso β β') (M : Matching α β) (M' : Matching α' β') : Prop where
  e : ∀ z, M'.e (f.posE z) = g.negE (M.e z)
  angle : ∀ z, M'.angle (f.posE z) = Prod.map (f.φ.D z.1) (g.φ.D (M.e z).1) '' M.angle z

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi)

/-- **The image of a matching under isomorphisms.** -/
def map (f : Iso α α') (g : Iso β β') (M : Matching α β) : Matching α' β' where
  e := f.posE.symm.trans (M.e.trans g.negE)
  orbit z' := by
    obtain ⟨z, rfl⟩ := f.posE.surjective z'
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Iso.posE_coe, Iso.negE_coe, f.orbit hk hδ hδ', g.orbit hk hδ hδ']
    exact M.orbit z
  angle z' := Prod.map (f.φ.D (f.posE.symm z').1) (g.φ.D (M.e (f.posE.symm z')).1) '' M.angle (f.posE.symm z')
  isAngle z' := by
    obtain ⟨z, rfl⟩ := f.posE.surjective z'
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    obtain ⟨v, w, hv, hw, h⟩ := M.isAngle z
    refine ⟨f.φ.D z.1 v, g.φ.D (M.e z).1 w, fun h0 => hv (f.φ.D_injective _ (h0.trans (map_zero _).symm)), fun h0 => hw (g.φ.D_injective _ (h0.trans (map_zero _).symm)), ?_⟩
    rw [h, NodedSurface.image_crossAngle]; rfl
  lim z' := by
    obtain ⟨z, rfl⟩ := f.posE.surjective z'
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨q, h1, h2⟩ := M.lim z v hv
    exact ⟨q, f.isDirLimit_iff.2 h1, g.isDirLimit_iff.2 h2⟩

theorem isMap_map (f : Iso α α') (g : Iso β β') (M : Matching α β) : IsMap f g M (M.map hk hδ hδ' f g) where
  e z := by
    change g.negE (M.e (f.posE.symm (f.posE z))) = _
    rw [Equiv.symm_apply_apply]
  angle z := by
    change Prod.map (f.φ.D (f.posE.symm (f.posE z)).1) (g.φ.D (M.e (f.posE.symm (f.posE z))).1) '' M.angle (f.posE.symm (f.posE z)) = _
    rw [Equiv.symm_apply_apply]

theorem IsMap.unique {f : Iso α α'} {g : Iso β β'} {M : Matching α β} {M' M'' : Matching α' β'} (h : IsMap f g M M') (h' : IsMap f g M M'') : M' = M'' := by
  refine ext' (Equiv.ext fun z' => ?_) fun z' => ?_ <;> obtain ⟨z, rfl⟩ := f.posE.surjective z'
  · rw [h.e, h'.e]
  · rw [h.angle, h'.angle]

theorem isMap_iff {f : Iso α α'} {g : Iso β β'} {M : Matching α β} {M' : Matching α' β'} : IsMap f g M M' ↔ M.map hk hδ hδ' f g = M' :=
  ⟨fun h => (isMap_map hk hδ hδ' f g M).unique h, fun h => h ▸ isMap_map hk hδ hδ' f g M⟩

theorem map_refl (M : Matching α β) : M.map hk hδ hδ' (Iso.refl α) (Iso.refl β) = M := by
  refine (isMap_iff hk hδ hδ').1 ⟨fun z => rfl, fun z => ?_⟩
  have h : ∀ (X : NodedSurface) (x : X.S), ⇑((NodedSurface.Iso.refl X).D x) = id := fun X x => congrArg DFunLike.coe (mfderiv_id (I := 𝓘(ℝ, E2)) (M := X.S) (x := x))
  change M.angle z = Prod.map ⇑((NodedSurface.Iso.refl _).D z.1) ⇑((NodedSurface.Iso.refl _).D (M.e z).1) '' M.angle z
  rw [h, h, Prod.map_id, image_id]

theorem IsMap.trans {f : Iso α α'} {g : Iso β β'} {f' : Iso α' α''} {g' : Iso β' β''} {M : Matching α β} {M' : Matching α' β'} {M'' : Matching α'' β''}
    (h : IsMap f g M M') (h' : IsMap f' g' M' M'') : IsMap (f.trans f') (g.trans g') M M'' where
  e z := by
    have h1 := h'.e (f.posE z)
    rw [h.e] at h1; exact h1
  angle z := by
    have h1 := h'.angle (f.posE z)
    rw [h.angle, h.e, ← image_comp, Prod.map_comp_map] at h1
    refine h1.trans ?_
    have h2 : ∀ {X Y Z : NodedSurface} (a : X.Iso Y) (b : Y.Iso Z) (x : X.S), ⇑(b.D (a.φ x)) ∘ ⇑(a.D x) = ⇑((a.trans b).D x) := fun a b x =>
      funext fun v => ((NodedSurface.isEmb_iso b).tm_comp (NodedSurface.isEmb_iso a) x v).symm
    exact congrArg₂ (fun p q => Prod.map p q '' M.angle z) (h2 _ _ _) (h2 _ _ _)

theorem map_trans (f : Iso α α') (g : Iso β β') (f' : Iso α' α'') (g' : Iso β' β'') (M : Matching α β) :
    M.map hk hδ hδ' (f.trans f') (g.trans g') = (M.map hk hδ hδ' f g).map hk hδ hδ' f' g' :=
  (isMap_iff hk hδ hδ').1 ((isMap_map hk hδ hδ' f g M).trans (isMap_map hk hδ hδ' f' g' _))

end Matching

/-! ## 3. Isomorphisms of stacked buildings from isomorphisms of the parts -/

section StackMap

variable {f : Iso α α'} {g : Iso β β'} {M : Matching α β} {M' : Matching α' β'} (h : Matching.IsMap f g M M')

/-- The map of the surfaces. -/
def stackFun (f : Iso α α') (g : Iso β β') (M : Matching α β) (M' : Matching α' β') : M.dom.S → M'.dom.S := glueFun (α := α) (β := β) (fun y => M'.low (f.φ.φ y)) fun y => M'.upp (g.φ.φ y)

theorem isEmb_stackFun (f : Iso α α') (g : Iso β β') (M : Matching α β) (M' : Matching α' β') : NodedSurface.IsEmb (X := M'.dom) (Y := M.dom) (stackFun f g M M') :=
  M.isEmb_glue (M'.isEmb_low.comp (NodedSurface.isEmb_iso f.φ)) (M'.isEmb_upp.comp (NodedSurface.isEmb_iso g.φ)) fun _ _ => M'.low_ne_upp _ _

theorem stackFun_surjective : Surjective (stackFun f g M M') := fun x => by
  rcases M'.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨y, rfl⟩ := f.φ.surjective y
    exact ⟨M.low y, rfl⟩
  · obtain ⟨y, rfl⟩ := g.φ.surjective y
    exact ⟨M.upp y, rfl⟩

include h in
theorem nodes_stackFun (x x' : M.dom.S) : s(stackFun f g M M' x, stackFun f g M M' x') ∈ M'.dom.nodes ↔ s(x, x') ∈ M.dom.nodes := by
  have key : ∀ y y', s(M'.low (f.φ.φ y), M'.upp (g.φ.φ y')) ∈ M'.dom.nodes ↔ s(M.low y, M.upp y') ∈ M.dom.nodes := fun y y' => by
    rw [Matching.mem_nodes_cross, Matching.mem_nodes_cross]
    constructor
    · rintro ⟨z', h1, h2⟩
      obtain ⟨z, rfl⟩ := f.posE.surjective z'
      rw [h.e] at h2
      exact ⟨z, f.φ.injective h1, g.φ.injective h2⟩
    · rintro ⟨z, rfl, rfl⟩
      exact ⟨f.posE z, rfl, by rw [h.e]; rfl⟩
  rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> rcases M.cases x' with ⟨y', rfl⟩ | ⟨y', rfl⟩
  · exact M'.mem_nodes_low.trans ((f.φ.mem_nodes_iff y y').trans M.mem_nodes_low.symm)
  · exact key y y'
  · rw [Sym2.eq_swap, Sym2.eq_swap (a := M.upp y)]; exact key y' y
  · exact M'.mem_nodes_upp.trans ((g.φ.mem_nodes_iff y y').trans M.mem_nodes_upp.symm)

/-- The isomorphism of the surfaces. -/
def stackDom : M.dom.Iso M'.dom := (isEmb_stackFun f g M M').iso stackFun_surjective (nodes_stackFun h)

theorem stackDom_low (y : α.dom.S) : (stackDom h).φ (M.low y) = M'.low (f.φ.φ y) := rfl

theorem stackDom_upp (y : β.dom.S) : (stackDom h).φ (M.upp y) = M'.upp (g.φ.φ y) := rfl

theorem D_stackDom_low (y : α.dom.S) : (stackDom h).D (M.low y) = f.φ.D y := ContinuousLinearMap.ext fun v => by
  have h1 := (NodedSurface.isEmb_iso (stackDom h)).tm_comp M.isEmb_low y v
  have h2 := M'.isEmb_low.tm_comp (NodedSurface.isEmb_iso f.φ) y v
  rw [M.tm_low] at h1
  rw [M'.tm_low] at h2
  exact h1.symm.trans h2

theorem D_stackDom_upp (y : β.dom.S) : (stackDom h).D (M.upp y) = g.φ.D y := ContinuousLinearMap.ext fun v => by
  have h1 := (NodedSurface.isEmb_iso (stackDom h)).tm_comp M.isEmb_upp y v
  have h2 := M'.isEmb_upp.tm_comp (NodedSurface.isEmb_iso g.φ) y v
  rw [M.tm_upp] at h1
  rw [M'.tm_upp] at h2
  exact h1.symm.trans h2

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o)

/-- The preimage of a set under a map which maps a set onto it. -/
private theorem image_eq_of_iff {S S' : Type} {κ : S → S'} (hs : Surjective κ) {A : Set S} {B : Set S'} (h : ∀ x, κ x ∈ B ↔ x ∈ A) : κ '' A = B := by
  ext y
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨fun ⟨x', h1, h2⟩ => h2 ▸ (h x').2 h1, fun h1 => ⟨x, (h x).1 h1, rfl⟩⟩

/-- **Compatible isomorphisms of `α` and `β` give an isomorphism of the stacked buildings.** -/
def stackMap : Iso (stack hk hδ M) (stack hk hδ M') where
  φ := stackDom h
  neg := image_eq_of_iff (stackDom h).surjective fun x => by
    rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact f.mem_neg y
    · exact Iff.rfl
  mark := image_eq_of_iff (stackDom h).surjective fun x => by
    rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact f.mem_mark y
    · exact g.mem_mark y
  pos := image_eq_of_iff (stackDom h).surjective fun x => by
    rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact Iff.rfl
    · exact g.mem_pos y
  floor x := by
    rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact f.floor y
    · change β'.data.floor (g.φ.φ y) + (α'.data.top + 1) = β.data.floor y + (α.data.top + 1)
      rw [g.floor, f.top]
  angle x x' := by
    change M'.data.angle ((stackDom h).φ x) ((stackDom h).φ x') = Prod.map ((stackDom h).D x) ((stackDom h).D x') '' M.data.angle x x'
    rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> rcases M.cases x' with ⟨y', rfl⟩ | ⟨y', rfl⟩
    · rw [D_stackDom_low, D_stackDom_low]; exact f.angle y y'
    · rw [D_stackDom_low, D_stackDom_upp]
      change {v | ∃ z, f.φ.φ y = z.1 ∧ g.φ.φ y' = (M'.e z).1 ∧ v ∈ M'.angle z} = Prod.map (f.φ.D y) (g.φ.D y') '' {v | ∃ z, y = z.1 ∧ y' = (M.e z).1 ∧ v ∈ M.angle z}
      ext v
      constructor
      · rintro ⟨z', h1, h2, h3⟩
        obtain ⟨z, rfl⟩ := f.posE.surjective z'
        obtain rfl := f.φ.injective h1
        rw [h.e] at h2
        obtain rfl := g.φ.injective h2
        rw [h.angle] at h3
        obtain ⟨w, h3, rfl⟩ := h3
        exact ⟨w, ⟨z, rfl, rfl, h3⟩, rfl⟩
      · rintro ⟨w, ⟨z, rfl, rfl, h3⟩, rfl⟩
        refine ⟨f.posE z, rfl, by rw [h.e]; rfl, ?_⟩
        rw [h.angle]; exact ⟨w, h3, rfl⟩
    · exact (image_empty _).symm
    · rw [D_stackDom_upp, D_stackDom_upp]; exact g.angle y y'
  comm_u x hx := by
    rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact f.comm_u y fun h1 => hx (h1.imp (M.agree_low.pos y).2 (M.agree_low.neg y).2)
    · exact g.comm_u y fun h1 => hx (h1.imp (M.agree_upp.pos y).2 (M.agree_upp.neg y).2)
  comm_a := by
    obtain ⟨c, hc⟩ := f.comm_a
    obtain ⟨c', hc'⟩ := g.comm_a
    refine ⟨fun i => if i ≤ α.data.top then c i else c' (i - (α.data.top + 1)), fun x hx => ?_⟩
    rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · refine (hc y fun h1 => hx (h1.imp (M.agree_low.pos y).2 (M.agree_low.neg y).2)).trans ?_
      change _ = α.data.a y + if α.data.floor y ≤ α.data.top then c (α.data.floor y) else _
      rw [if_pos (α.isBuilding.floor_le y)]
    · refine (hc' y fun h1 => hx (h1.imp (M.agree_upp.pos y).2 (M.agree_upp.neg y).2)).trans ?_
      change _ = β.data.a y + if β.data.floor y + (α.data.top + 1) ≤ α.data.top then _ else c' (β.data.floor y + (α.data.top + 1) - (α.data.top + 1))
      rw [if_neg (by omega), Nat.add_sub_cancel]

end StackMap

/-! ## 4. The isomorphisms of the parts -/

section Parts

variable [T2Space Q] {hk : 3 ≤ k} {hδ : ∀ o, 0 < δ o} {M : Matching α β} {M' : Matching α' β'} (ht : α.data.top = α'.data.top) (F : Iso (stack hk hδ M) (stack hk hδ M'))

theorem range_low (M : Matching α β) : range M.low = {x | M.data.floor x ≤ α.data.top} := by
  ext x
  rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact iff_of_true ⟨y, rfl⟩ (α.isBuilding.floor_le y)
  · refine iff_of_false (fun ⟨y', h⟩ => M.low_ne_upp _ _ h) fun h => ?_
    change β.data.floor y + (α.data.top + 1) ≤ α.data.top at h; omega

theorem range_upp (M : Matching α β) : range M.upp = {x | α.data.top < M.data.floor x} := by
  ext x
  rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact iff_of_false (fun ⟨y', h⟩ => M.low_ne_upp _ _ h.symm) fun h => absurd (α.isBuilding.floor_le y) (not_le.2 h)
  · refine iff_of_true ⟨y, rfl⟩ ?_
    change α.data.top < β.data.floor y + (α.data.top + 1); omega

include ht in
theorem image_low : (fun y => F.φ.φ (M.low y)) '' univ = range M'.low := by
  rw [image_univ, range_low, ← ht]
  refine (range_comp F.φ.φ M.low).trans ((congrArg (F.φ.φ '' ·) (range_low M)).trans ?_)
  exact image_floor F (· ≤ α.data.top)

include ht in
theorem image_upp : (fun y => F.φ.φ (M.upp y)) '' univ = range M'.upp := by
  rw [image_univ, range_upp, ← ht]
  refine (range_comp F.φ.φ M.upp).trans ((congrArg (F.φ.φ '' ·) (range_upp M)).trans ?_)
  exact image_floor F (α.data.top < ·)

/-- The isomorphism of the lower parts. -/
def lowerOf : Iso α α' := isoOfAgree (β₁ := stack hk hδ M) (β₂ := stack hk hδ M') M.agree_low M'.agree_low F (image_low ht F)

/-- The isomorphism of the upper parts. -/
def upperOf : Iso β β' := isoOfAgree (β₁ := stack hk hδ M) (β₂ := stack hk hδ M') M.agree_upp (ht ▸ M'.agree_upp) F (image_upp ht F)

theorem low_lowerOf (y : α.dom.S) : M'.low ((lowerOf ht F).φ.φ y) = F.φ.φ (M.low y) := isoOfAgree_apply _ _ _ _ y

theorem upp_upperOf (y : β.dom.S) : M'.upp ((upperOf ht F).φ.φ y) = F.φ.φ (M.upp y) := isoOfAgree_apply _ _ _ _ y

theorem D_lowerOf (y : α.dom.S) : F.φ.D (M.low y) = (lowerOf ht F).φ.D y := ContinuousLinearMap.ext fun v => by
  have h1 : tm α.dom M'.dom (fun z => F.φ.φ (M.low z)) y v = F.φ.D (M.low y) (tm α.dom M.dom M.low y v) := (NodedSurface.isEmb_iso F.φ).tm_comp M.isEmb_low y v
  have h2 := M'.isEmb_low.tm_comp (NodedSurface.isEmb_iso (lowerOf ht F).φ) y v
  rw [M.tm_low] at h1
  rw [M'.tm_low, funext (low_lowerOf ht F)] at h2
  exact h1.symm.trans h2

theorem D_upperOf (y : β.dom.S) : F.φ.D (M.upp y) = (upperOf ht F).φ.D y := ContinuousLinearMap.ext fun v => by
  have h1 : tm β.dom M'.dom (fun z => F.φ.φ (M.upp z)) y v = F.φ.D (M.upp y) (tm β.dom M.dom M.upp y v) := (NodedSurface.isEmb_iso F.φ).tm_comp M.isEmb_upp y v
  have h2 := M'.isEmb_upp.tm_comp (NodedSurface.isEmb_iso (upperOf ht F).φ) y v
  rw [M.tm_upp] at h1
  rw [M'.tm_upp, funext (upp_upperOf ht F)] at h2
  exact h1.symm.trans h2

/-- The isomorphisms of the parts are compatible with the matchings. -/
theorem isMap_parts : Matching.IsMap (lowerOf ht F) (upperOf ht F) M M' := by
  have he : ∀ z, M'.e ((lowerOf ht F).posE z) = (upperOf ht F).negE (M.e z) := fun z => by
    have h1 : s(M.low z.1, M.upp (M.e z).1) ∈ M.dom.nodes := M.mem_nodes_cross.2 ⟨z, rfl, rfl⟩
    have h2 := (F.φ.mem_nodes_iff _ _).2 h1
    rw [← low_lowerOf ht F, ← upp_upperOf ht F] at h2
    obtain ⟨z', h3, h4⟩ := M'.mem_nodes_cross.1 h2
    obtain rfl : (lowerOf ht F).posE z = z' := Subtype.ext h3
    exact Subtype.ext h4.symm
  refine ⟨he, fun z => ?_⟩
  have ha : ∀ {α β : Building H k δ} (M : Matching α β) (z : α.data.pos), M.data.angle (M.low z.1) (M.upp (M.e z).1) = M.angle z := fun M z => by
    ext v
    refine ⟨fun ⟨z', h1, _, h2⟩ => ?_, fun h => ⟨z, rfl, rfl, h⟩⟩
    rwa [Subtype.ext h1]
  have h1 := F.angle (M.low z.1) (M.upp (M.e z).1)
  change M'.data.angle (F.φ.φ _) (F.φ.φ _) = Prod.map (F.φ.D _) (F.φ.D _) '' M.data.angle _ _ at h1
  rw [ha, D_lowerOf ht F, D_upperOf ht F, ← low_lowerOf ht F, ← upp_upperOf ht F] at h1
  rw [← h1, ← ha, he]; rfl

variable (hk hδ) in
/-- **The isomorphisms of stacked buildings** are the pairs of isomorphisms of the two parts which carry one matching to the other. -/
def stackIsoEquiv (hδ' : ∀ o, δ o < 2 * Real.pi) (M : Matching α β) (M' : Matching α' β') : Iso (stack hk hδ M) (stack hk hδ M') ≃ {p : Iso α α' × Iso β β' // M.map hk hδ hδ' p.1 p.2 = M'} where
  toFun F := ⟨(lowerOf ht F, upperOf ht F), (Matching.isMap_iff hk hδ hδ').1 (isMap_parts ht F)⟩
  invFun p := stackMap ((Matching.isMap_iff hk hδ hδ').2 p.2) hk hδ
  left_inv F := Iso.ext (NodedSurface.Iso.ext fun x => by
    rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact low_lowerOf ht F y
    · exact upp_upperOf ht F y)
  right_inv p := by
    refine Subtype.ext (Prod.ext (Iso.ext (NodedSurface.Iso.ext fun y => ?_)) (Iso.ext (NodedSurface.Iso.ext fun y => ?_)))
    · exact M'.low_injective (low_lowerOf ht (stackMap ((Matching.isMap_iff hk hδ hδ').2 p.2) hk hδ) y)
    · exact M'.upp_injective (upp_upperOf ht (stackMap ((Matching.isMap_iff hk hδ hδ').2 p.2) hk hδ) y)

end Parts

end Building

end SFT
