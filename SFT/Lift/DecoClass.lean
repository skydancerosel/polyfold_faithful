import SFT.Hamiltonian.Hamiltonian

/-!
# Decorated buildings: classes of decorations and their transport

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), the groupoid `S̃` at the end of Part 1 and Section 15.1: a stable building together with a numbering of the marked
points, of the negative and of the positive punctures, and with a ray at each free puncture along which the map converges to the base point of the orbit.

* `Building.NumDeco bp α`: a decoration `Building.Deco bp α` with a numbering of the marked points. **`Building.DecoClass bp α`**: the classes, for rays up to positive factors.
* **`Building.DecoMap bp α β`**: a map which carries decorations to decorations: a bijection of the free punctures and of the marked points, with linear isomorphisms of the tangent spaces at the free punctures
  which preserve the markers. **`DecoMap.map`** is the bijection of the classes; `DecoMap.map_mk_iff`, `DecoMap.map_map`, `DecoMap.map_congr`, `DecoMap.map_square`.
* `DecoMap.ofIso`: isomorphisms of buildings. **`DecoClass.mapIso`**, with `mapIso_refl`, `mapIso_trans`, `mapIso_mk`.
* **`DecoClass.card_eq`**: the number of the classes is `m! · ℓ₋! · ℓ₊! · ∏ κ_x`, the product over the free punctures. (The lectures print the factors `κ_x!`; this does not hold as we read it for `κ_x ≥ 3`. The
  text before the formula says that a puncture has `κ_x` decorations.) `DecoClass.finite`, `DecoClass.nonempty`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

namespace Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ : OrbitsStar H → ℝ} {bp : orbits H → Q} {α β γ : Building H k δ}

/-! ## 1. Classes of decorations -/

/-- `x` is a free puncture. -/
def IsFree (α : Building H k δ) (x : α.dom.S) : Prop := x ∈ α.data.pos ∨ x ∈ α.data.neg

theorem finite_isFree (α : Building H k δ) : {x | α.IsFree x}.Finite := α.isBuilding.finite_pos.union α.isBuilding.finite_neg

theorem exists_orbit_of_isFree {x : α.dom.S} (hx : α.IsFree x) : ∃ P, α.data.orbit x = some P :=
  α.isBuilding.exists_orbit (hx.elim (fun h => Or.inl (Or.inl h)) fun h => Or.inr (Or.inl h))

variable (bp) in
/-- **A decoration with a numbering of the marked points.** -/
structure NumDeco (α : Building H k δ) extends Deco bp α where
  M : List α.dom.S
  nodupM : M.Nodup
  memM : ∀ x, x ∈ M ↔ x ∈ α.data.mark

/-- The same numberings, and the same rays at the free punctures up to positive factors. -/
def NumDeco.Same (d d' : NumDeco bp α) : Prop :=
  d'.N = d.N ∧ d'.P = d.P ∧ d'.M = d.M ∧ ∀ x, α.IsFree x → ∃ r : ℝ, 0 < r ∧ d'.ray x = r • d.ray x

theorem NumDeco.Same.refl (d : NumDeco bp α) : d.Same d := ⟨rfl, rfl, rfl, fun _ _ => ⟨1, one_pos, (one_smul _ _).symm⟩⟩

theorem NumDeco.Same.symm {d d' : NumDeco bp α} (h : d.Same d') : d'.Same d :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, fun x hx => by
    obtain ⟨r, hr, e⟩ := h.2.2.2 x hx
    exact ⟨r⁻¹, inv_pos.2 hr, by rw [e, inv_smul_smul₀ hr.ne']⟩⟩

theorem NumDeco.Same.trans {d d' d'' : NumDeco bp α} (h : d.Same d') (h' : d'.Same d'') : d.Same d'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, fun x hx => by
    obtain ⟨r, hr, e⟩ := h.2.2.2 x hx
    obtain ⟨r', hr', e'⟩ := h'.2.2.2 x hx
    exact ⟨r' * r, mul_pos hr' hr, by rw [e', e, mul_smul]⟩⟩

instance NumDeco.setoid (α : Building H k δ) : Setoid (NumDeco bp α) := ⟨NumDeco.Same, .refl, .symm, .trans⟩

variable (bp) in
/-- **The classes of decorations** of a building. -/
def DecoClass (α : Building H k δ) : Type := Quotient (NumDeco.setoid (bp := bp) α)

/-- The class of a decoration. -/
def NumDeco.cls (d : NumDeco bp α) : DecoClass bp α := Quotient.mk _ d

theorem DecoClass.exists_rep (c : DecoClass bp α) : ∃ d : NumDeco bp α, d.cls = c := Quotient.exists_rep c

theorem NumDeco.cls_eq_iff {d d' : NumDeco bp α} : d.cls = d'.cls ↔ d.Same d' := Quotient.eq (r := NumDeco.setoid (bp := bp) α)

/-! ## 2. Maps of decorations -/

variable (bp) in
/-- **A map which carries decorations of `α` to decorations of `β`**: a map `f` which is a bijection of the negative punctures, of the positive punctures and of the marked points, and linear isomorphisms
`L x` of the tangent spaces at the free punctures which preserve the limits at the base points. -/
structure DecoMap (α β : Building H k δ) where
  f : α.dom.S → β.dom.S
  L : α.dom.S → E2 →L[ℝ] E2
  injFree : InjOn f {x | α.IsFree x}
  injMark : InjOn f α.data.mark
  neg : f '' α.data.neg = β.data.neg
  pos : f '' α.data.pos = β.data.pos
  mark : f '' α.data.mark = β.data.mark
  bij : ∀ x, α.IsFree x → Bijective (L x)
  orbit : ∀ x, α.IsFree x → β.data.orbit (f x) = α.data.orbit x
  lim : ∀ x, α.IsFree x → ∀ o, α.data.orbit x = some o → ∀ v, v ≠ 0 → (β.dom.IsDirLimit β.data.u (f x) (L x v) (bp o) ↔ α.dom.IsDirLimit α.data.u x v (bp o))

namespace DecoMap

variable (F : DecoMap bp α β)

theorem isFree {x : α.dom.S} (hx : α.IsFree x) : β.IsFree (F.f x) :=
  hx.elim (fun h => Or.inl (F.pos ▸ mem_image_of_mem _ h)) fun h => Or.inr (F.neg ▸ mem_image_of_mem _ h)

theorem exists_isFree {y : β.dom.S} (hy : β.IsFree y) : ∃ x, α.IsFree x ∧ F.f x = y := by
  rcases hy with h | h
  · rw [← F.pos] at h; obtain ⟨x, hx, rfl⟩ := h; exact ⟨x, Or.inl hx, rfl⟩
  · rw [← F.neg] at h; obtain ⟨x, hx, rfl⟩ := h; exact ⟨x, Or.inr hx, rfl⟩

theorem L_ne {x : α.dom.S} (hx : α.IsFree x) {v : E2} (hv : v ≠ 0) : F.L x v ≠ 0 := fun h => hv ((F.bij x hx).1 (h.trans (map_zero _).symm))

/-- `d'` is the image of `d`. -/
def Rel (d : NumDeco bp α) (d' : NumDeco bp β) : Prop :=
  d'.N = d.N.map F.f ∧ d'.P = d.P.map F.f ∧ d'.M = d.M.map F.f ∧ ∀ x, α.IsFree x → ∃ r : ℝ, 0 < r ∧ d'.ray (F.f x) = r • F.L x (d.ray x)

variable {F}

theorem Rel.same_right {d : NumDeco bp α} {d' e' : NumDeco bp β} (h : F.Rel d d') : d'.Same e' ↔ F.Rel d e' := by
  constructor
  · intro h1
    refine ⟨h1.1.trans h.1, h1.2.1.trans h.2.1, h1.2.2.1.trans h.2.2.1, fun x hx => ?_⟩
    obtain ⟨r, hr, e⟩ := h.2.2.2 x hx
    obtain ⟨r', hr', e'⟩ := h1.2.2.2 _ (F.isFree hx)
    exact ⟨r' * r, mul_pos hr' hr, by rw [e', e, mul_smul]⟩
  · intro h1
    refine ⟨h1.1.trans h.1.symm, h1.2.1.trans h.2.1.symm, h1.2.2.1.trans h.2.2.1.symm, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := F.exists_isFree hy
    obtain ⟨r, hr, e⟩ := h.2.2.2 x hx
    obtain ⟨r', hr', e'⟩ := h1.2.2.2 x hx
    exact ⟨r' * r⁻¹, mul_pos hr' (inv_pos.2 hr), by rw [e', e, mul_smul, inv_smul_smul₀ hr.ne']⟩

theorem _root_.SFT.Building.list_map_injOn {S T : Type} {f : S → T} {s : Set S} (hf : InjOn f s) {l l' : List S} (h : ∀ x ∈ l, x ∈ s) (h' : ∀ x ∈ l', x ∈ s) (e : l.map f = l'.map f) : l = l' := by
  induction l generalizing l' with
  | nil => exact (List.map_eq_nil_iff.1 e.symm).symm
  | cons a l ih =>
    cases l' with
    | nil => simp at e
    | cons b l' =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at e
      rw [hf (h a List.mem_cons_self) (h' b List.mem_cons_self) e.1, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (fun x hx => h' x (List.mem_cons_of_mem _ hx)) e.2]

theorem Rel.same_left {d e : NumDeco bp α} {d' : NumDeco bp β} (h : F.Rel d d') : d.Same e ↔ F.Rel e d' := by
  constructor
  · intro h1
    refine ⟨by rw [h1.1, h.1], by rw [h1.2.1, h.2.1], by rw [h1.2.2.1, h.2.2.1], fun x hx => ?_⟩
    obtain ⟨r, hr, e1⟩ := h.2.2.2 x hx
    obtain ⟨r', hr', e'⟩ := h1.2.2.2 x hx
    exact ⟨r * r'⁻¹, mul_pos hr (inv_pos.2 hr'), by rw [e1, e', map_smul, mul_smul, inv_smul_smul₀ hr'.ne']⟩
  · intro h1
    refine ⟨list_map_injOn F.injFree (fun x hx => Or.inr ((e.memN x).1 hx)) (fun x hx => Or.inr ((d.memN x).1 hx)) (h1.1.symm.trans h.1),
      list_map_injOn F.injFree (fun x hx => Or.inl ((e.memP x).1 hx)) (fun x hx => Or.inl ((d.memP x).1 hx)) (h1.2.1.symm.trans h.2.1),
      list_map_injOn F.injMark (fun x hx => (e.memM x).1 hx) (fun x hx => (d.memM x).1 hx) (h1.2.2.1.symm.trans h.2.2.1), fun x hx => ?_⟩
    obtain ⟨r, hr, e1⟩ := h.2.2.2 x hx
    obtain ⟨r', hr', e'⟩ := h1.2.2.2 x hx
    refine ⟨r'⁻¹ * r, mul_pos (inv_pos.2 hr') hr, (F.bij x hx).1 ?_⟩
    rw [map_smul, mul_smul, ← e1, e', inv_smul_smul₀ hr'.ne']

variable (F)

theorem _root_.SFT.Building.nodup_map_injOn {S T : Type} {f : S → T} {s : Set S} (hf : InjOn f s) {l : List S} (h : ∀ x ∈ l, x ∈ s) (hl : l.Nodup) : (l.map f).Nodup :=
  List.Nodup.map_on (fun x hx y hy e => hf (h x hx) (h y hy) e) hl

theorem _root_.SFT.Building.mem_map_image {S T : Type} {f : S → T} {s : Set S} {t : Set T} (h : f '' s = t) {l : List S} (hl : ∀ x, x ∈ l ↔ x ∈ s) (y : T) : y ∈ l.map f ↔ y ∈ t := by
  rw [List.mem_map, ← h]; simp only [hl, mem_image]

/-- **Every decoration has an image.** -/
theorem exists_rel (d : NumDeco bp α) : ∃ d', F.Rel d d' := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E2)
  let ray : β.dom.S → E2 := fun y => if h : ∃ x, α.IsFree x ∧ F.f x = y then F.L h.choose (d.ray h.choose) else v₀
  have hray : ∀ x, α.IsFree x → ray (F.f x) = F.L x (d.ray x) := fun x hx => by
    have h : ∃ x', α.IsFree x' ∧ F.f x' = F.f x := ⟨x, hx, rfl⟩
    simp only [ray, dif_pos h]
    rw [F.injFree h.choose_spec.1 hx h.choose_spec.2]
  refine ⟨{ N := d.N.map F.f, P := d.P.map F.f, M := d.M.map F.f, ray := ray
            nodupN := nodup_map_injOn F.injFree (fun x hx => Or.inr ((d.memN x).1 hx)) d.nodupN
            nodupP := nodup_map_injOn F.injFree (fun x hx => Or.inl ((d.memP x).1 hx)) d.nodupP
            nodupM := nodup_map_injOn F.injMark (fun x hx => (d.memM x).1 hx) d.nodupM
            memN := mem_map_image F.neg d.memN, memP := mem_map_image F.pos d.memP, memM := mem_map_image F.mark d.memM
            ray_ne := fun y => ?_, lim := fun y hy o ho => ?_ }, rfl, rfl, rfl, fun x hx => ⟨1, one_pos, by rw [one_smul]; exact hray x hx⟩⟩
  · by_cases h : ∃ x, α.IsFree x ∧ F.f x = y
    · obtain ⟨x, hx, rfl⟩ := h
      rw [hray x hx]; exact F.L_ne hx (d.ray_ne x)
    · simp only [ray, dif_neg h]; exact hv₀
  · obtain ⟨x, hx, rfl⟩ := F.exists_isFree hy
    rw [hray x hx]
    rw [F.orbit x hx] at ho
    exact (F.lim x hx o ho _ (d.ray_ne x)).2 (d.lim x hx o ho)

/-- **Every decoration is an image.** -/
theorem exists_rel' (d' : NumDeco bp β) : ∃ d, F.Rel d d' := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E2)
  have hs : ∀ x, ∃ v : E2, v ≠ 0 ∧ (α.IsFree x → F.L x v = d'.ray (F.f x)) := fun x => by
    by_cases hx : α.IsFree x
    · obtain ⟨v, hv⟩ := (F.bij x hx).2 (d'.ray (F.f x))
      exact ⟨v, fun h => d'.ray_ne (F.f x) (by rw [← hv, h, map_zero]), fun _ => hv⟩
    · exact ⟨v₀, hv₀, fun h => (hx h).elim⟩
  choose ray h1 h2 using hs
  have hl : ∀ {s : Set α.dom.S} {t : Set β.dom.S} (_ : InjOn F.f s) (_ : F.f '' s = t) (l : List β.dom.S) (_ : l.Nodup) (_ : ∀ y, y ∈ l ↔ y ∈ t),
      ∃ l' : List α.dom.S, l'.Nodup ∧ (∀ x, x ∈ l' ↔ x ∈ s) ∧ l'.map F.f = l := by
    intro s t hi e l hn hm
    have hg : ∀ y ∈ l, ∃ x, x ∈ s ∧ F.f x = y := fun y hy => by have := (hm y).1 hy; rwa [← e] at this
    have h3 : (l.attach.map fun y => (hg y.1 y.2).choose).map F.f = l := by
      rw [List.map_map]
      refine Eq.trans (List.map_congr_left fun y _ => (hg y.1 y.2).choose_spec.2) l.attach_map_subtype_val
    have h4 : ∀ x ∈ l.attach.map fun y => (hg y.1 y.2).choose, x ∈ s := fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact (hg y.1 y.2).choose_spec.1
    refine ⟨_, List.Nodup.of_map F.f (by rw [h3]; exact hn), fun x => ⟨h4 x, fun hx => ?_⟩, h3⟩
    have h5 : F.f x ∈ l := (hm _).2 (e ▸ mem_image_of_mem _ hx)
    rw [← h3] at h5
    obtain ⟨x', hx', e'⟩ := List.mem_map.1 h5
    rwa [← hi (h4 x' hx') hx e']
  obtain ⟨N, n1, n2, n3⟩ := hl (F.injFree.mono fun _ h => Or.inr h) F.neg d'.N d'.nodupN d'.memN
  obtain ⟨P, p1, p2, p3⟩ := hl (F.injFree.mono fun _ h => Or.inl h) F.pos d'.P d'.nodupP d'.memP
  obtain ⟨M, m1, m2, m3⟩ := hl F.injMark F.mark d'.M d'.nodupM d'.memM
  refine ⟨{ N := N, P := P, M := M, ray := ray, nodupN := n1, nodupP := p1, nodupM := m1, memN := n2, memP := p2, memM := m2, ray_ne := h1, lim := fun x hx o ho => ?_ },
    n3.symm, p3.symm, m3.symm, fun x hx => ⟨1, one_pos, by rw [one_smul]; exact (h2 x hx).symm⟩⟩
  refine (F.lim x hx o ho _ (h1 x)).1 ?_
  rw [h2 x hx]
  exact d'.lim _ (F.isFree hx) o ((F.orbit x hx).trans ho)

/-- The image of a class. -/
def mapFun : DecoClass bp α → DecoClass bp β := Quotient.lift (fun d => (F.exists_rel d).choose.cls) fun d e h =>
  NumDeco.cls_eq_iff.2 ((Rel.same_right (F.exists_rel d).choose_spec).2 ((Rel.same_left (F.exists_rel e).choose_spec).1 (NumDeco.Same.symm h)))

theorem mapFun_mk_iff {d : NumDeco bp α} {d' : NumDeco bp β} : F.mapFun d.cls = d'.cls ↔ F.Rel d d' :=
  NumDeco.cls_eq_iff.trans (Rel.same_right (F.exists_rel d).choose_spec)

theorem bijective_mapFun : Bijective F.mapFun := by
  refine ⟨fun c c' h => ?_, fun c' => ?_⟩
  · obtain ⟨d, rfl⟩ := c.exists_rep
    obtain ⟨e, rfl⟩ := c'.exists_rep
    obtain ⟨d', hd⟩ := F.exists_rel d
    exact NumDeco.cls_eq_iff.2 ((Rel.same_left hd).2 (F.mapFun_mk_iff.1 (h.symm.trans (F.mapFun_mk_iff.2 hd))))
  · obtain ⟨d', rfl⟩ := c'.exists_rep
    obtain ⟨d, hd⟩ := F.exists_rel' d'
    exact ⟨d.cls, F.mapFun_mk_iff.2 hd⟩

/-- **The bijection of the classes of decorations.** -/
def map : DecoClass bp α ≃ DecoClass bp β := Equiv.ofBijective F.mapFun F.bijective_mapFun

/-- **The image of the class of `d` is the class of `d'` if and only if `d'` is an image of `d`.** -/
theorem map_mk_iff {d : NumDeco bp α} {d' : NumDeco bp β} : F.map d.cls = d'.cls ↔ F.Rel d d' := F.mapFun_mk_iff

theorem Rel.comp {F : DecoMap bp α β} {G : DecoMap bp β γ} {K : DecoMap bp α γ} (h1 : ∀ x, α.IsFree x ∨ x ∈ α.data.mark → K.f x = G.f (F.f x))
    (h2 : ∀ x, α.IsFree x → ∀ v, ∃ r : ℝ, 0 < r ∧ K.L x v = r • G.L (F.f x) (F.L x v)) {d : NumDeco bp α} {d' : NumDeco bp β} {d'' : NumDeco bp γ} (h : F.Rel d d') (h' : G.Rel d' d'') : K.Rel d d'' := by
  have hl : ∀ l : List α.dom.S, (∀ x ∈ l, α.IsFree x ∨ x ∈ α.data.mark) → (l.map F.f).map G.f = l.map K.f := fun l hl => by
    rw [List.map_map]; exact List.map_congr_left fun x hx => (h1 x (hl x hx)).symm
  refine ⟨?_, ?_, ?_, fun x hx => ?_⟩
  · rw [h'.1, h.1, hl _ fun x hx => Or.inl (Or.inr ((d.memN x).1 hx))]
  · rw [h'.2.1, h.2.1, hl _ fun x hx => Or.inl (Or.inl ((d.memP x).1 hx))]
  · rw [h'.2.2.1, h.2.2.1, hl _ fun x hx => Or.inr ((d.memM x).1 hx)]
  · obtain ⟨r, hr, e⟩ := h.2.2.2 x hx
    obtain ⟨r', hr', e'⟩ := h'.2.2.2 _ (F.isFree hx)
    obtain ⟨s, hs, e2⟩ := h2 x hx (d.ray x)
    refine ⟨r' * r * s⁻¹, mul_pos (mul_pos hr' hr) (inv_pos.2 hs), ?_⟩
    rw [h1 x (Or.inl hx), e', e, map_smul, e2, mul_smul, inv_smul_smul₀ hs.ne', mul_smul]

/-- **Composition.** Only the values at the free punctures and at the marked points matter, and the linear maps only up to positive factors. -/
theorem map_map (G : DecoMap bp β γ) (K : DecoMap bp α γ) (h1 : ∀ x, α.IsFree x ∨ x ∈ α.data.mark → K.f x = G.f (F.f x))
    (h2 : ∀ x, α.IsFree x → ∀ v, ∃ r : ℝ, 0 < r ∧ K.L x v = r • G.L (F.f x) (F.L x v)) (c : DecoClass bp α) : G.map (F.map c) = K.map c := by
  obtain ⟨d, rfl⟩ := c.exists_rep
  obtain ⟨d', hd⟩ := F.exists_rel d
  obtain ⟨d'', hd'⟩ := G.exists_rel d'
  rw [F.map_mk_iff.2 hd, G.map_mk_iff.2 hd', K.map_mk_iff.2 (Rel.comp h1 h2 hd hd')]

/-- The composition. -/
def comp (G : DecoMap bp β γ) : DecoMap bp α γ where
  f := G.f ∘ F.f
  L x := (G.L (F.f x)).comp (F.L x)
  injFree := G.injFree.comp F.injFree fun _ hx => F.isFree hx
  injMark := G.injMark.comp F.injMark fun _ hx => F.mark ▸ mem_image_of_mem _ hx
  neg := by rw [image_comp, F.neg, G.neg]
  pos := by rw [image_comp, F.pos, G.pos]
  mark := by rw [image_comp, F.mark, G.mark]
  bij x hx := (G.bij _ (F.isFree hx)).comp (F.bij x hx)
  orbit x hx := (G.orbit _ (F.isFree hx)).trans (F.orbit x hx)
  lim x hx o ho v hv := (G.lim _ (F.isFree hx) o ((F.orbit x hx).trans ho) _ (F.L_ne hx hv)).trans (F.lim x hx o ho v hv)

theorem map_comp (G : DecoMap bp β γ) (c : DecoClass bp α) : (F.comp G).map c = G.map (F.map c) :=
  (map_map F G (F.comp G) (fun _ _ => rfl) (fun _ _ _ => ⟨1, one_pos, (one_smul _ _).symm⟩) c).symm

/-- **Two maps which agree** at the free punctures and at the marked points, up to positive factors, give the same bijection. -/
theorem map_congr (F' : DecoMap bp α β) (h1 : ∀ x, α.IsFree x ∨ x ∈ α.data.mark → F'.f x = F.f x) (h2 : ∀ x, α.IsFree x → ∀ v, ∃ r : ℝ, 0 < r ∧ F'.L x v = r • F.L x v) : F'.map = F.map := by
  ext c
  obtain ⟨d, rfl⟩ := c.exists_rep
  obtain ⟨d', hd⟩ := F.exists_rel d
  have hl : ∀ l : List α.dom.S, (∀ x ∈ l, α.IsFree x ∨ x ∈ α.data.mark) → l.map F.f = l.map F'.f := fun l hl => List.map_congr_left fun x hx => (h1 x (hl x hx)).symm
  rw [F.map_mk_iff.2 hd, F'.map_mk_iff]
  refine ⟨?_, ?_, ?_, fun x hx => ?_⟩
  · rw [hd.1, hl _ fun x hx => Or.inl (Or.inr ((d.memN x).1 hx))]
  · rw [hd.2.1, hl _ fun x hx => Or.inl (Or.inl ((d.memP x).1 hx))]
  · rw [hd.2.2.1, hl _ fun x hx => Or.inr ((d.memM x).1 hx)]
  · obtain ⟨r, hr, e⟩ := hd.2.2.2 x hx
    obtain ⟨s, hs, e2⟩ := h2 x hx (d.ray x)
    exact ⟨r * s⁻¹, mul_pos hr (inv_pos.2 hs), by rw [h1 x (Or.inl hx), e, e2, mul_smul, inv_smul_smul₀ hs.ne']⟩

/-- **Commutative squares.** -/
theorem map_square {β' : Building H k δ} (G : DecoMap bp β γ) (F' : DecoMap bp α β') (G' : DecoMap bp β' γ) (h1 : ∀ x, α.IsFree x ∨ x ∈ α.data.mark → G.f (F.f x) = G'.f (F'.f x))
    (h2 : ∀ x, α.IsFree x → ∀ v, ∃ r : ℝ, 0 < r ∧ G.L (F.f x) (F.L x v) = r • G'.L (F'.f x) (F'.L x v)) (c : DecoClass bp α) : G.map (F.map c) = G'.map (F'.map c) := by
  rw [← map_comp, ← map_comp]
  exact congrArg (fun e : DecoClass bp α ≃ DecoClass bp γ => e c) ((F'.comp G').map_congr (F.comp G) h1 h2)

/-! ## 3. Isomorphisms -/

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi)

/-- An isomorphism of buildings carries decorations to decorations. -/
def ofIso (f : Iso α β) : DecoMap bp α β where
  f := f.φ.φ
  L := f.φ.D
  injFree := f.φ.injective.injOn
  injMark := f.φ.injective.injOn
  neg := f.neg
  pos := f.pos
  mark := f.mark
  bij x _ := ⟨f.φ.D_injective x, LinearMap.injective_iff_surjective (f := (f.φ.D x : E2 →ₗ[ℝ] E2)) |>.1 (f.φ.D_injective x)⟩
  orbit x _ := f.orbit hk hδ hδ' x
  lim _ _ _ _ _ _ := f.isDirLimit_iff

end DecoMap

section MapIso

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi)

/-- **The action of an isomorphism on the classes of decorations**: the numberings and the rays are transported by the isomorphism and its derivative. -/
def DecoClass.mapIso (f : Iso α β) : DecoClass bp α ≃ DecoClass bp β := (DecoMap.ofIso hk hδ hδ' f).map

theorem DecoClass.mapIso_mk_iff (f : Iso α β) {d : NumDeco bp α} {d' : NumDeco bp β} : DecoClass.mapIso hk hδ hδ' f d.cls = d'.cls ↔ (DecoMap.ofIso hk hδ hδ' f).Rel d d' := DecoMap.map_mk_iff _

theorem DecoClass.mapIso_refl (c : DecoClass bp α) : DecoClass.mapIso hk hδ hδ' (Iso.refl α) c = c := by
  obtain ⟨d, rfl⟩ := c.exists_rep
  refine (DecoClass.mapIso_mk_iff hk hδ hδ' _).2 ⟨(List.map_id _).symm, (List.map_id _).symm, (List.map_id _).symm, fun x _ => ⟨1, one_pos, ?_⟩⟩
  rw [one_smul]
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T (d.ray x)) (NodedSurface.Iso.D_refl x)).symm

theorem DecoClass.mapIso_trans (f : Iso α β) (g : Iso β γ) (c : DecoClass bp α) : DecoClass.mapIso hk hδ hδ' (f.trans g) c = DecoClass.mapIso hk hδ hδ' g (DecoClass.mapIso hk hδ hδ' f c) :=
  (DecoMap.map_map _ _ _ (fun _ _ => rfl) (fun x _ v => ⟨1, one_pos, by rw [one_smul]; exact congrArg (fun T : E2 →L[ℝ] E2 => T v) (NodedSurface.Iso.D_trans f.φ g.φ x)⟩) c).symm

end MapIso

/-! ## 4. The number of the classes -/

section Count

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi)

theorem nonempty_numDeco (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) (hbp : IsBase H bp) (α : Building H k δ) : Nonempty (NumDeco bp α) := by
  obtain ⟨d⟩ := Deco.exists_deco hk hδ hδ' hbp α
  exact ⟨{ d with M := α.isBuilding.finite_mark.toFinset.toList, nodupM := Finset.nodup_toList _, memM := fun x => by simp }⟩

theorem DecoClass.nonempty (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) (hbp : IsBase H bp) (α : Building H k δ) : Nonempty (DecoClass bp α) :=
  (nonempty_numDeco hk hδ hδ' hbp α).map NumDeco.cls

/-- The free punctures. -/
abbrev Free (α : Building H k δ) : Type := {x // α.IsFree x}

instance (α : Building H k δ) : Finite (Free α) := α.finite_isFree.to_subtype

/-- The orbit at a free puncture. -/
def orbitAt (x : Free α) : orbits H := (exists_orbit_of_isFree x.2).choose

theorem orbitAt_spec (x : Free α) : α.data.orbit x.1 = some (orbitAt x) := (exists_orbit_of_isFree x.2).choose_spec

/-- The lists with the same members as a given list without repetition. -/
abbrev Orders {S : Type} (l : List S) : Type := {l' : List S // l'.Perm l}

theorem card_orders {S : Type} {l : List S} (hl : l.Nodup) : Nat.card (Orders l) = l.length.factorial := by
  classical
  have h1 : Nat.card (Orders l) = Nat.card {l' // l' ∈ l.permutations.toFinset} := Nat.card_congr (Equiv.subtypeEquivRight fun l' => by rw [List.mem_toFinset, List.mem_permutations])
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup (List.nodup_permutations _ hl), List.length_permutations]

instance {S : Type} (l : List S) : Finite (Orders l) := by
  classical
  exact Finite.of_equiv {l' // l' ∈ l.permutations.toFinset} (Equiv.subtypeEquivRight fun l' => by rw [List.mem_toFinset, List.mem_permutations])

/-- The decoration with other numberings and with the rays rotated by `j x/κ_x`. -/
def NumDeco.change (d : NumDeco bp α) (N : Orders d.N) (P : Orders d.P) (M : Orders d.M) (j : ∀ x : Free α, Fin (orbitAt x).1.k) : NumDeco bp α := by
  classical
  exact
  { N := N.1, P := P.1, M := M.1
    nodupN := N.2.nodup_iff.2 d.nodupN, nodupP := P.2.nodup_iff.2 d.nodupP, nodupM := M.2.nodup_iff.2 d.nodupM
    memN := fun x => (N.2.mem_iff).trans (d.memN x), memP := fun x => (P.2.mem_iff).trans (d.memP x), memM := fun x => (M.2.mem_iff).trans (d.memM x)
    ray := fun x => if h : α.IsFree x then (1 : ℝ) • α.dom.rot x ((j ⟨x, h⟩ : ℕ) / (orbitAt ⟨x, h⟩).1.k) (d.ray x) else d.ray x
    ray_ne := fun x => by
      by_cases h : α.IsFree x
      · rw [dif_pos h]; exact (isDirLimit_rot hk hδ hδ' h (orbitAt_spec ⟨x, h⟩) (d.ray_ne x) (d.lim x h _ (orbitAt_spec ⟨x, h⟩)) one_pos _).1
      · rw [dif_neg h]; exact d.ray_ne x
    lim := fun x h o ho => by
      have h' : α.IsFree x := h
      obtain rfl : orbitAt ⟨x, h'⟩ = o := Option.some.inj ((orbitAt_spec ⟨x, h'⟩).symm.trans ho)
      simp only [dif_pos h']
      exact (isDirLimit_rot hk hδ hδ' h (orbitAt_spec ⟨x, h'⟩) (d.ray_ne x) (d.lim x h _ (orbitAt_spec ⟨x, h'⟩)) one_pos _).2 }

theorem NumDeco.change_ray (d : NumDeco bp α) (N : Orders d.N) (P : Orders d.P) (M : Orders d.M) (j : ∀ x : Free α, Fin (orbitAt x).1.k) (x : Free α) :
    (d.change hk hδ hδ' N P M j).ray x.1 = (1 : ℝ) • α.dom.rot x.1 ((j x : ℕ) / (orbitAt x).1.k) (d.ray x.1) := dif_pos x.2

theorem bijective_change (d : NumDeco bp α) :
    Bijective fun q : (Orders d.N × Orders d.P × Orders d.M) × (∀ x : Free α, Fin (orbitAt x).1.k) => (d.change hk hδ hδ' q.1.1 q.1.2.1 q.1.2.2 q.2).cls := by
  refine ⟨?_, fun c => ?_⟩
  · rintro ⟨⟨N, P, M⟩, j⟩ ⟨⟨N', P', M'⟩, j'⟩ h
    obtain ⟨h1, h2, h3, h4⟩ := NumDeco.cls_eq_iff.1 h
    obtain rfl : N' = N := Subtype.ext h1
    obtain rfl : P' = P := Subtype.ext h2
    obtain rfl : M' = M := Subtype.ext h3
    refine Prod.ext rfl (funext fun x => ?_)
    obtain ⟨r, hr, e⟩ := h4 x.1 x.2
    simp only at e
    rw [NumDeco.change_ray, NumDeco.change_ray, smul_smul] at e
    exact (rot_unique hk hδ hδ' x.2 (orbitAt_spec x) (d.ray_ne x.1) one_pos (mul_pos hr one_pos) e).symm
  · obtain ⟨e, rfl⟩ := c.exists_rep
    choose j r hr hj using fun x : Free α => exists_rot_eq hk hδ hδ' x.2 (orbitAt_spec x) (d.ray_ne x.1) (e.ray_ne x.1) (d.lim x.1 x.2 _ (orbitAt_spec x)) (e.lim x.1 x.2 _ (orbitAt_spec x))
    refine ⟨((⟨e.N, (List.perm_ext_iff_of_nodup e.nodupN d.nodupN).2 fun x => (e.memN x).trans (d.memN x).symm⟩, ⟨e.P, (List.perm_ext_iff_of_nodup e.nodupP d.nodupP).2 fun x => (e.memP x).trans (d.memP x).symm⟩,
      ⟨e.M, (List.perm_ext_iff_of_nodup e.nodupM d.nodupM).2 fun x => (e.memM x).trans (d.memM x).symm⟩), j), NumDeco.cls_eq_iff.2 ⟨rfl, rfl, rfl, fun x hx => ⟨r ⟨x, hx⟩, hr _, ?_⟩⟩⟩
    rw [NumDeco.change_ray hk hδ hδ' d _ _ _ j ⟨x, hx⟩, one_smul]
    exact hj ⟨x, hx⟩

include hk hδ hδ' in
/-- **There are finitely many classes of decorations.** -/
theorem DecoClass.finite (α : Building H k δ) : Finite (DecoClass bp α) := by
  rcases isEmpty_or_nonempty (NumDeco bp α) with h | ⟨⟨d⟩⟩
  · exact Finite.of_surjective _ (Quotient.mk_surjective (s := NumDeco.setoid (bp := bp) α))
  · exact Finite.of_surjective _ (bijective_change hk hδ hδ' d).2

include hk hδ hδ' in
/-- **The number of the classes of decorations** is `m! · ℓ₋! · ℓ₊! · ∏ κ_x`, the product over the free punctures. -/
theorem DecoClass.card_eq (hbp : IsBase H bp) (α : Building H k δ) :
    Nat.card (DecoClass bp α) = α.data.mark.ncard.factorial * α.data.neg.ncard.factorial * α.data.pos.ncard.factorial * ∏ᶠ x : Free α, (orbitAt x).1.k := by
  classical
  let _ := Fintype.ofFinite (Free α)
  obtain ⟨d⟩ := nonempty_numDeco hk hδ hδ' hbp α
  have hl : ∀ {l : List α.dom.S} {s : Set α.dom.S}, l.Nodup → (∀ x, x ∈ l ↔ x ∈ s) → l.length = s.ncard := fun {l s} h1 h2 => by
    rw [show s = (l.toFinset : Set α.dom.S) from Set.ext fun x => by simp [h2], ncard_coe_finset, List.toFinset_card_of_nodup h1]
  rw [← Nat.card_congr (Equiv.ofBijective _ (bijective_change hk hδ hδ' d)), Nat.card_prod, Nat.card_prod, Nat.card_prod, card_orders d.nodupN, card_orders d.nodupP, card_orders d.nodupM,
    hl d.nodupN d.memN, hl d.nodupP d.memP, hl d.nodupM d.memM, Nat.card_pi, finprod_eq_prod_of_fintype]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  ring

end Count

end Building

end SFT
