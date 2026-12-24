import SFT.Building.MultiGlue
import GWMemoir.General.DeformationFamily

/-!
# Isomorphisms of finite families of noded surfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §2.4 and Section 17. The domain of a building is a disjoint union of surfaces `Y c`, each of
which is connected after the identification of the nodal pairs.

* **`NodedSurface.Iso.exists_pieces`**: an isomorphism of the disjoint unions of `Y` and of `Y'` consists of a bijection `f` of the index sets and isomorphisms
  `Y c → Y' (f c)`.
* `MultiIso α α'`: isomorphisms of the disjoint unions of two families of noded surfaces with labelled finite sets of marked points; the points with one label are
  not ordered. `MultiIso.perm`, `MultiIso.piece`: the bijection and the isomorphisms `α c → α' (f c)`; `MultiIso.ofPieces`: the converse.
* `MultiAut α`: the automorphism group. **`finite_multiAut`**: it is finite if all `α c` are stable.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

/-! ## 1. The pieces of an isomorphism -/

section Pieces

variable {I I' : Type} [Finite I] [Finite I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}

/-- The nodal pairs of a disjoint union, on one piece. -/
theorem mk_mem_nodes_sigma {c : I} {x y : (Y c).S} :
    s((⟨c, x⟩ : (NodedSurface.sigma Y).S), ⟨c, y⟩) ∈ (NodedSurface.sigma Y).nodes ↔ s(x, y) ∈ (Y c).nodes := by
  constructor
  · rintro ⟨c', q, hq, h⟩
    induction q using Sym2.inductionOn with
    | _ p p' =>
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain rfl : c = c' := congrArg Sigma.fst h1
        obtain rfl : x = p := sigma_mk_injective (β := fun c => (Y c).S) h1
        obtain rfl : y = p' := sigma_mk_injective (β := fun c => (Y c).S) h2
        exact hq
      · obtain rfl : c = c' := congrArg Sigma.fst h1
        obtain rfl : x = p' := sigma_mk_injective (β := fun c => (Y c).S) h1
        obtain rfl : y = p := sigma_mk_injective (β := fun c => (Y c).S) h2
        rwa [Sym2.eq_swap]
  · intro h; exact ⟨c, _, h, rfl⟩

theorem fst_eq_of_mem_nodes_sigma {z z' : (NodedSurface.sigma Y).S} (h : s(z, z') ∈ (NodedSurface.sigma Y).nodes) : z.1 = z'.1 := by
  obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 h; rfl

/-- Each piece is not empty. -/
theorem nonempty_piece (X : NodalSurface 0) : Nonempty X.S := by
  have := X.connected
  obtain ⟨q⟩ := (inferInstance : Nonempty (Quot fun x y : X.S => s(x, y) ∈ X.nodes))
  induction q using Quot.ind with
  | mk x => exact ⟨x⟩

/-- An isomorphism maps a piece into a piece. -/
theorem NodedSurface.Iso.fst_eq (g : (NodedSurface.sigma Y).Iso (NodedSurface.sigma Y')) (c : I) (x y : (Y c).S) : (g.φ ⟨c, x⟩).1 = (g.φ ⟨c, y⟩).1 := by
  let _ : TopologicalSpace I' := ⊥
  have : DiscreteTopology I' := ⟨rfl⟩
  have h1 : Continuous fun z : (NodedSurface.sigma Y').S => z.1 := continuous_sigma fun c => continuous_const
  have h2 : Continuous fun x : (Y c).S => (g.φ ⟨c, x⟩).1 := h1.comp (g.φ.continuous.comp (continuous_sigmaMk (σ := fun c => (Y c).S) (i := c)))
  let F : (Quot fun x y : (Y c).S => s(x, y) ∈ (Y c).nodes) → I' := Quot.lift (fun x => (g.φ ⟨c, x⟩).1) fun x y h =>
    fst_eq_of_mem_nodes_sigma ((g.mem_nodes_iff _ _).2 (mk_mem_nodes_sigma.2 h))
  have := (Y c).connected
  exact PreconnectedSpace.constant inferInstance (f := F) (continuous_quot_lift _ h2) (x := Quot.mk _ x) (y := Quot.mk _ y)

variable (Y') in
open Classical in
/-- The projection of a disjoint union to one piece; constant on the other pieces. -/
def pieceRetr (c' : I') (z : (NodedSurface.sigma Y').S) : (Y' c').S := if h : z.1 = c' then h ▸ z.2 else (nonempty_piece (Y' c')).some

theorem pieceRetr_mk (c' : I') (y : (Y' c').S) : pieceRetr Y' c' ⟨c', y⟩ = y := dif_pos rfl

theorem contMDiff_pieceRetr (c' : I') : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (pieceRetr Y' c') := by
  refine contMDiff_sigma_iff.2 fun c => ?_
  by_cases h : c = c'
  · subst h
    exact contMDiff_id.congr fun y => pieceRetr_mk c y
  · exact contMDiff_const.congr fun y => dif_neg h

/-- One piece of an isomorphism, if it is given by a map `f` with an inverse `f'`. -/
theorem NodedSurface.Iso.exists_piece (g : (NodedSurface.sigma Y).Iso (NodedSurface.sigma Y')) {c : I} {c' : I'} (h : ∀ x, (g.φ ⟨c, x⟩).1 = c') :
    ∃ e : (Y c).Iso (Y' c'), ∀ x, g.φ ⟨c, x⟩ = ⟨c', e.φ x⟩ := by
  have h1 : ∀ x : (Y c).S, g.φ ⟨c, x⟩ = ⟨c', pieceRetr Y' c' (g.φ ⟨c, x⟩)⟩ := fun x => by
    obtain ⟨y, hy⟩ : ∃ y : (Y' c').S, g.φ ⟨c, x⟩ = ⟨c', y⟩ := by
      have := h x
      generalize g.φ ⟨c, x⟩ = z at this
      obtain ⟨d, z⟩ := z
      obtain rfl : d = c' := this
      exact ⟨z, rfl⟩
    rw [hy, pieceRetr_mk]
  have h2 : ∀ y : (Y' c').S, g.symm.φ ⟨c', y⟩ = ⟨c, pieceRetr Y c (g.symm.φ ⟨c', y⟩)⟩ := fun y => by
    obtain ⟨x₀⟩ := nonempty_piece (Y c)
    have h3 : (g.symm.φ ⟨c', y⟩).1 = c := by
      have h4 := g.symm.fst_eq c' y (pieceRetr Y' c' (g.φ ⟨c, x₀⟩))
      exact h4.trans ((congrArg (fun z => (g.symm.φ z).1) (h1 x₀).symm).trans (congrArg Sigma.fst (g.symm_φ_apply ⟨c, x₀⟩)))
    generalize g.symm.φ ⟨c', y⟩ = z at h3
    obtain ⟨d, z⟩ := z
    obtain rfl : d = c := h3
    rw [pieceRetr_mk]
  let e : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Y c).S (Y' c').S ∞ :=
    { toFun := fun x => pieceRetr Y' c' (g.φ ⟨c, x⟩)
      invFun := fun y => pieceRetr Y c (g.symm.φ ⟨c', y⟩)
      left_inv := fun x => by
        have h3 := g.symm_φ_apply ⟨c, x⟩
        rw [h1 x] at h3
        exact (congrArg (pieceRetr Y c) h3).trans (pieceRetr_mk c x)
      right_inv := fun y => by
        have h3 := g.φ_symm_apply ⟨c', y⟩
        rw [h2 y] at h3
        exact (congrArg (pieceRetr Y' c') h3).trans (pieceRetr_mk c' y)
      contMDiff_toFun := (contMDiff_pieceRetr c').comp (g.φ.contMDiff.comp (contMDiff_sigmaMk (M := fun c => (Y c).S) (J₀ := 𝓘(ℝ, E2)) c))
      contMDiff_invFun := (contMDiff_pieceRetr c).comp (g.symm.φ.contMDiff.comp (contMDiff_sigmaMk (M := fun c => (Y' c).S) (J₀ := 𝓘(ℝ, E2)) c')) }
  have hd : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e x : E2 →L[ℝ] E2) = g.D ⟨c, x⟩ := fun x => by
    have a1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) e x := (e.contMDiff x).mdifferentiableAt (by simp)
    have a2 := (contMDiff_sigmaMk (M := fun c => (Y' c).S) (J₀ := 𝓘(ℝ, E2)) (n := ∞) c' (e x)).mdifferentiableAt (by simp)
    have a3 : (g.D ⟨c, x⟩ : E2 →L[ℝ] E2) = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Sigma.mk (β := fun c => (Y' c).S) c' ∘ e) x := by
      refine (mfderiv_sigma (M := fun c => (Y c).S) (J₀ := 𝓘(ℝ, E2)) (J₁ := 𝓘(ℝ, E2)) g.φ c x).trans ?_
      exact congrArg (fun F : (Y c).S → Σ c, (Y' c).S => (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x)) (funext h1)
    refine Eq.symm (a3.trans ((mfderiv_comp x a2 a1).trans (ContinuousLinearMap.ext fun v => ?_)))
    exact congrArg (fun T : E2 →L[ℝ] E2 => T ((show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e x) v))
      (mfderiv_sigmaMk (M := fun c => (Y' c).S) (J₀ := 𝓘(ℝ, E2)) c' (e x))
  refine ⟨{ φ := e, holo := fun x => ?_, marked := fun i => i.elim0, nodes := ?_ }, h1⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    have a1 : g.D ⟨c, x⟩ ((Y c).j.J x v) = (NodedSurface.sigma Y').j.J (g.φ ⟨c, x⟩) (g.D ⟨c, x⟩ v) := g.D_J ⟨c, x⟩ v
    rw [h1 x] at a1
    have a2 := fun w => (congrArg (fun T : E2 →L[ℝ] E2 => T w) (hd x))
    exact (a2 _).trans (a1.trans (congrArg ((Y' c').j.J (e x)) (a2 v).symm))
  · have h3 : ∀ x y, s(e x, e y) ∈ (Y' c').nodes ↔ s(x, y) ∈ (Y c).nodes := fun x y => by
      have a1 := g.mem_nodes_iff ⟨c, x⟩ ⟨c, y⟩
      rw [h1 x, h1 y] at a1
      exact (mk_mem_nodes_sigma (Y := Y')).symm.trans (a1.trans mk_mem_nodes_sigma)
    ext p
    induction p using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨x, rfl⟩ := e.surjective a
      obtain ⟨y, rfl⟩ := e.surjective b
      refine Iff.trans ?_ (h3 x y).symm
      constructor
      · rintro ⟨q, hq, h⟩
        have h4 : q = s(x, y) := Sym2.map.injective e.injective h
        exact h4 ▸ hq
      · intro h; exact ⟨_, h, rfl⟩

/-- **An isomorphism of disjoint unions** is given by a bijection of the index sets and isomorphisms of the pieces. -/
theorem NodedSurface.Iso.exists_pieces (g : (NodedSurface.sigma Y).Iso (NodedSurface.sigma Y')) :
    ∃ (f : I ≃ I') (e : ∀ c, (Y c).Iso (Y' (f c))), ∀ c x, g.φ ⟨c, x⟩ = ⟨f c, (e c).φ x⟩ := by
  let f : I → I' := fun c => (g.φ ⟨c, (nonempty_piece (Y c)).some⟩).1
  let f' : I' → I := fun c => (g.symm.φ ⟨c, (nonempty_piece (Y' c)).some⟩).1
  have h1 : ∀ c x, (g.φ ⟨c, x⟩).1 = f c := fun c x => g.fst_eq c _ _
  have h2 : ∀ c x, (g.symm.φ ⟨c, x⟩).1 = f' c := fun c x => g.symm.fst_eq c _ _
  have h3 : ∀ c, f' (f c) = c := fun c => by
    rw [← h2 (f c) (g.φ ⟨c, (nonempty_piece (Y c)).some⟩).2]
    exact congrArg Sigma.fst (g.symm_φ_apply ⟨c, _⟩)
  have h4 : ∀ c, f (f' c) = c := fun c => by
    rw [← h1 (f' c) (g.symm.φ ⟨c, (nonempty_piece (Y' c)).some⟩).2]
    exact congrArg Sigma.fst (g.φ_symm_apply ⟨c, _⟩)
  choose e he using fun c => g.exists_piece (c := c) (c' := f c) (h1 c)
  exact ⟨⟨f, f', h3, h4⟩, e, he⟩

end Pieces

/-! ## 2. Families with labelled marked points -/

variable {L : Type} {I I' I'' : Type} [Finite I] [Finite I'] [Finite I'']

/-- **The disjoint union** of a finite family of marked noded surfaces. -/
abbrev multi (α : I → MarkedSurface L) : NodedSurface := NodedSurface.sigma fun c => (α c).X

/-- The marked points with the label `l` on the disjoint union. -/
def multiMarks (α : I → MarkedSurface L) (l : L) : Set (multi α).S := {p | p.2 ∈ (α p.1).P l}

/-- **Isomorphisms of families**: the isomorphisms of the disjoint unions which preserve the sets of marked points with one label. -/
def MultiIso (α : I → MarkedSurface L) (α' : I' → MarkedSurface L) : Type :=
  {g : (multi α).Iso (multi α') // ∀ l, g.φ '' multiMarks α l = multiMarks α' l}

namespace MultiIso

variable {α : I → MarkedSurface L} {α' : I' → MarkedSurface L} {α'' : I'' → MarkedSurface L}

/-- The map of the points. -/
def app (g : MultiIso α α') (c : I) (x : (α c).X.S) : (multi α').S := g.1.φ ⟨c, x⟩

@[ext] theorem ext {g h : MultiIso α α'} (H : ∀ c x, g.app c x = h.app c x) : g = h :=
  Subtype.ext (NodedSurface.Iso.ext fun z => H z.1 z.2)

/-- The identity. -/
def refl (α : I → MarkedSurface L) : MultiIso α α := ⟨NodedSurface.Iso.refl _, fun l => image_id' (multiMarks α l)⟩

/-- The composition. -/
def trans (g : MultiIso α α') (h : MultiIso α' α'') : MultiIso α α'' :=
  ⟨g.1.trans h.1, fun l => by
    change (fun x => h.1.φ (g.1.φ x)) '' multiMarks α l = multiMarks α'' l
    rw [← image_image h.1.φ g.1.φ, g.2, h.2]⟩

/-- The inverse. -/
def symm (g : MultiIso α α') : MultiIso α' α :=
  ⟨g.1.symm, fun l => by
    rw [← g.2 l, image_image]
    simp only [NodedSurface.Iso.symm_φ_apply, image_id']⟩

theorem mem_marks (g : MultiIso α α') {l : L} (z : (multi α).S) : g.1.φ z ∈ multiMarks α' l ↔ z ∈ multiMarks α l := by
  rw [← g.2 l]; exact g.1.φ.injective.mem_set_image

theorem exists_pieces (g : MultiIso α α') : ∃ (f : I ≃ I') (e : ∀ c, MarkedSurface.Iso (α c) (α' (f c))), ∀ c x, g.app c x = ⟨f c, (e c).φ x⟩ := by
  obtain ⟨f, e, he⟩ := g.1.exists_pieces
  refine ⟨f, fun c => ⟨e c, fun l => ?_⟩, he⟩
  have h1 : ∀ x : (α c).X.S, (e c).φ x ∈ (α' (f c)).P l ↔ x ∈ (α c).P l := fun x => by
    have h2 := g.mem_marks (l := l) ⟨c, x⟩
    rw [he c x] at h2
    exact h2
  ext y
  obtain ⟨x, rfl⟩ := (e c).φ.surjective y
  exact ((e c).φ.injective.mem_set_image).trans (h1 x).symm

/-- **The bijection of the index sets.** -/
def perm (g : MultiIso α α') : I ≃ I' := g.exists_pieces.choose

/-- **The isomorphisms of the pieces.** -/
def piece (g : MultiIso α α') (c : I) : MarkedSurface.Iso (α c) (α' (g.perm c)) := g.exists_pieces.choose_spec.choose c

theorem app_eq (g : MultiIso α α') (c : I) (x : (α c).X.S) : g.app c x = ⟨g.perm c, (g.piece c).φ x⟩ := g.exists_pieces.choose_spec.choose_spec c x

/-- The index and the isomorphism are determined by the map. -/
theorem perm_eq (g : MultiIso α α') {c : I} {c' : I'} {x : (α c).X.S} {y : (α' c').X.S} (h : g.app c x = ⟨c', y⟩) : g.perm c = c' :=
  congrArg Sigma.fst ((g.app_eq c x).symm.trans h)

/-- The isomorphism of the piece `c`, if `g` maps it to the piece `c'`. -/
theorem exists_pieceTo (g : MultiIso α α') {c : I} {c' : I'} (h : g.perm c = c') : ∃ θ : MarkedSurface.Iso (α c) (α' c'), ∀ x, g.app c x = ⟨c', θ.φ x⟩ := by
  subst h; exact ⟨g.piece c, g.app_eq c⟩

/-- The isomorphism of the piece `c`, if `g` maps it to the piece `c'`. -/
def pieceTo (g : MultiIso α α') {c : I} {c' : I'} (h : g.perm c = c') : MarkedSurface.Iso (α c) (α' c') := (g.exists_pieceTo h).choose

theorem app_eq_pieceTo (g : MultiIso α α') {c : I} {c' : I'} (h : g.perm c = c') (x : (α c).X.S) : g.app c x = ⟨c', (g.pieceTo h).φ x⟩ :=
  (g.exists_pieceTo h).choose_spec x

theorem eq_pieceTo (g : MultiIso α α') {c : I} {c' : I'} (h : g.perm c = c') {θ : MarkedSurface.Iso (α c) (α' c')} (hθ : ∀ x, g.app c x = ⟨c', θ.φ x⟩) :
    g.pieceTo h = θ := MarkedSurface.Iso.ext fun x =>
  sigma_mk_injective (β := fun c => (α' c).X.S) ((g.app_eq_pieceTo h x).symm.trans (hθ x))

theorem perm_refl (c : I) : (refl α).perm c = c := by
  obtain ⟨x⟩ := nonempty_piece (α c).X
  exact (refl α).perm_eq (x := x) (y := x) rfl

theorem perm_trans (g : MultiIso α α') (h : MultiIso α' α'') (c : I) : (g.trans h).perm c = h.perm (g.perm c) := by
  obtain ⟨x⟩ := nonempty_piece (α c).X
  refine (g.trans h).perm_eq (x := x) (y := (h.piece _).φ ((g.piece c).φ x)) ?_
  exact (congrArg h.1.φ (g.app_eq c x)).trans (h.app_eq _ _)

theorem pieceTo_refl {c : I} (h : (refl α).perm c = c) : (refl α).pieceTo h = MarkedSurface.Iso.refl (α c) := eq_pieceTo _ _ fun _ => rfl

theorem pieceTo_trans (g : MultiIso α α') (h : MultiIso α' α'') {c : I} {c' : I'} {c'' : I''} (h1 : g.perm c = c') (h2 : h.perm c' = c'')
    (h3 : (g.trans h).perm c = c'') : (g.trans h).pieceTo h3 = (g.pieceTo h1).trans (h.pieceTo h2) :=
  eq_pieceTo _ _ fun x => (congrArg h.1.φ (g.app_eq_pieceTo h1 x)).trans (h.app_eq_pieceTo h2 _)

/-- **The isomorphism given by a bijection `f` and isomorphisms `α c → α' (f c)`.** -/
def ofPieces (f : I ≃ I') (e : ∀ c, MarkedSurface.Iso (α c) (α' (f c))) : MultiIso α α' :=
  ⟨NodedSurface.sigmaIso (Y := fun c => (α c).X) (Y' := fun c => (α' c).X) f fun c => (e c).1, fun l => by
    have h1 : ∀ z : (multi α).S, (NodedSurface.sigmaIso (Y := fun c => (α c).X) (Y' := fun c => (α' c).X) f fun c => (e c).1).φ z ∈ multiMarks α' l ↔ z ∈ multiMarks α l := fun z => by
      change (e z.1).φ z.2 ∈ (α' (f z.1)).P l ↔ z.2 ∈ (α z.1).P l
      rw [← (e z.1).2 l]; exact (e z.1).φ.injective.mem_set_image
    ext z
    obtain ⟨z, rfl⟩ := (NodedSurface.sigmaIso (Y := fun c => (α c).X) (Y' := fun c => (α' c).X) f fun c => (e c).1).φ.surjective z
    exact ((NodedSurface.sigmaIso (Y := fun c => (α c).X) (Y' := fun c => (α' c).X) f fun c => (e c).1).φ.injective.mem_set_image).trans (h1 z).symm⟩

theorem ofPieces_app (f : I ≃ I') (e : ∀ c, MarkedSurface.Iso (α c) (α' (f c))) (c : I) (x : (α c).X.S) :
    (ofPieces f e).app c x = ⟨f c, (e c).φ x⟩ := rfl

theorem perm_ofPieces (f : I ≃ I') (e : ∀ c, MarkedSurface.Iso (α c) (α' (f c))) (c : I) : (ofPieces f e).perm c = f c := by
  obtain ⟨x⟩ := nonempty_piece (α c).X
  exact (ofPieces f e).perm_eq (ofPieces_app f e c x)

theorem pieceTo_ofPieces (f : I ≃ I') (e : ∀ c, MarkedSurface.Iso (α c) (α' (f c))) (c : I) :
    (ofPieces f e).pieceTo (perm_ofPieces f e c) = e c := eq_pieceTo _ _ fun _ => rfl

end MultiIso

/-- **The automorphism group** of a family of marked noded surfaces: the pieces may be interchanged, and also the marked points with the same label. -/
abbrev MultiAut (α : I → MarkedSurface L) : Type := MultiIso α α

instance multiAutGroup (α : I → MarkedSurface L) : Group (MultiAut α) where
  mul f g := g.trans f
  one := MultiIso.refl α
  inv g := g.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel g := MultiIso.ext fun c x => g.1.symm_φ_apply ⟨c, x⟩

theorem multiAut_mul_app {α : I → MarkedSurface L} (f g : MultiAut α) : f * g = MultiIso.trans g f := rfl

/-- There are finitely many isomorphisms between two surfaces, if one is stable. -/
theorem finite_iso {α β : MarkedSurface L} (hst : α.IsStable) : Finite (MarkedSurface.Iso α β) := by
  have : Finite α.Aut := hst
  rcases isEmpty_or_nonempty (MarkedSurface.Iso α β) with h | ⟨⟨g⟩⟩
  · infer_instance
  · refine Finite.of_injective (fun f : MarkedSurface.Iso α β => (f.trans g.symm).aut) fun f f' h => MarkedSurface.Iso.ext fun x => ?_
    have h1 : g.symm.φ (f.φ x) = g.symm.φ (f'.φ x) := congrArg (fun u : α.Aut => (MarkedSurface.autIso u).φ x) h
    exact g.symm.φ.injective h1

/-- **The automorphism group is finite** if all pieces are stable. -/
theorem finite_multiAut {α : I → MarkedSurface L} (hst : ∀ c, (α c).IsStable) : Finite (MultiAut α) := by
  have h1 : ∀ c c', Finite (MarkedSurface.Iso (α c) (α c')) := fun c _ => finite_iso (hst c)
  refine Finite.of_injective (β := Σ f : I ≃ I, ∀ c, MarkedSurface.Iso (α c) (α (f c))) (fun g => ⟨g.perm, g.piece⟩) fun g h H => MultiIso.ext fun c x => ?_
  rw [g.app_eq, h.app_eq]
  exact congrArg (fun q : Σ f : I ≃ I, ∀ c, MarkedSurface.Iso (α c) (α (f c)) => (⟨q.1 c, (q.2 c).φ x⟩ : (multi α).S)) H

end SFT
