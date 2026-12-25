import SFT.Building.CoreSmoothFamily

/-!
# Operations on core-smooth families

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10 and 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17;
blueprint for the stable buildings, 12.5.

An isomorphism `Φ : Ψ(p) → Ψ'(p')` of glued buildings maps the pieces of the domain to pieces. `pieceMap Φ c c'` is the map between the pieces `c` and `c'` of the glued surfaces.

* **`smoothFamilyAt_iff`**: a family `Φ_t` is core-smooth if and only if there is a bijection `e` of the pieces such that the maps `pieceMap Φ_t c (e c)` with the inverses are smooth families in the sense
  of `SmoothIsoAt`.
* `SmoothFamilyAt.congr`, `.congr_param`, `.comp_map`, `.change`, **`.symm`**, **`.comp`**: the operations.
* **`smoothFamilyAt_act`**: the isomorphisms `Ψ(p) → Ψ(f ∗ p)` of the action of an automorphism `f` are a core-smooth family.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface
open GroupoidStr (TransitionSet)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace ChartData

variable {X X' X'' : ChartData δ}

/-! ## 1. The pieces of the glued surface -/

/-- The piece `c` of the glued surface, as the glued surface of the nodal surface `Y c`. -/
abbrev Piece (p : X.Sp 0) (c : X.I) : Type := (X.disks c).Glued (gpar p c).toPlumbing

/-- The projection of `Y c`. -/
abbrev pj (p : X.Sp 0) (c : X.I) (y : (X.Y c).S) : Piece p c := (X.disks c).proj (gpar p c).toPlumbing y

theorem exists_pj (p : X.Sp 0) (c : X.I) (ζ : Piece p c) : ∃ y ∈ (X.disks c).dom (gpar p c).toPlumbing, pj p c y = ζ := GluingRel.exists_rep (G := (X.disks c).plumb (gpar p c).toPlumbing) ζ

theorem mem_dom_piece {p : X.Sp 0} (hp : p ∈ X.O) {c : X.I} {y : (X.Y c).S} :
    (⟨c, y⟩ : (NodedSurface.sigma X.Y).S) ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) ↔ y ∈ (X.disks c).dom (gpar p c).toPlumbing := BuildingFamily.mem_dom_iff_member (glueReg hp) (goodAt hp).param

private theorem proj_eq_aux {𝒟 𝒟₀ : MultiDisks X.Y} {a a₀ : MultiPar X.Y} {k : ∀ c, AlmostComplexStructure E2 (X.Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c)) (h : 𝒟 = 𝒟₀) (h' : a = a₀) {c : X.I}
    {y y₁ : (X.Y c).S} : MultiDisks.proj 𝒟 a hk ⟨c, y⟩ = MultiDisks.proj 𝒟 a hk ⟨c, y₁⟩ ↔ (𝒟₀ c).proj (a₀ c) y = (𝒟₀ c).proj (a₀ c) y₁ := by
  subst h; subst h'
  exact ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => congrArg (Sigma.mk c) h⟩

/-- `[y] = [y₁]` in the glued surface and in the piece. -/
theorem pr_eq_iff {p : X.Sp 0} (hp : p ∈ X.O) {c : X.I} {y y₁ : (X.Y c).S} : pr p ⟨c, y⟩ = pr p ⟨c, y₁⟩ ↔ pj p c y = pj p c y₁ :=
  proj_eq_aux (X.𝓕.agrees_parO p) X.𝓕.discs_eq (BuildingFamily.gluePar_eq (glueReg hp) (goodAt hp).param)

/-- The points of the piece as points of the glued surface. -/
def incl (p : X.Sp 0) (c : X.I) (ζ : Piece p c) : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S := pr p ⟨c, (exists_pj p c ζ).choose⟩

theorem incl_pj {p : X.Sp 0} (hp : p ∈ X.O) (c : X.I) (y : (X.Y c).S) : incl p c (pj p c y) = pr p ⟨c, y⟩ := (pr_eq_iff hp).2 (exists_pj p c (pj p c y)).choose_spec.2

theorem incl_fst (p : X.Sp 0) (c : X.I) (ζ : Piece p c) : (incl p c ζ).1 = c := rfl

theorem incl_injective {p : X.Sp 0} (hp : p ∈ X.O) (c : X.I) : Injective (incl p c) := fun ζ ζ' h => by
  obtain ⟨y, -, rfl⟩ := exists_pj p c ζ
  obtain ⟨y', -, rfl⟩ := exists_pj p c ζ'
  rw [incl_pj hp, incl_pj hp] at h
  exact (pr_eq_iff hp).1 h

theorem exists_incl {p : X.Sp 0} (hp : p ∈ X.O) (z : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S) : ∃ c ζ, incl p c ζ = z := by
  obtain ⟨⟨c, y⟩, -, rfl⟩ := exists_pr p z
  exact ⟨c, pj p c y, incl_pj hp c y⟩

/-! ## 2. The maps of the pieces -/

section PieceMap

variable {p : X.Sp 0} {p' : X'.Sp 0} {hp : p ∈ X.O} {hp' : p' ∈ X'.O} (Φ : Building.Iso (glued p hp) (glued p' hp'))

/-- `Φ` maps the piece `c` to the piece `c'`. -/
def MapsPiece (c : X.I) (c' : X'.I) : Prop := ∀ ζ : Piece p c, ∃ ζ' : Piece p' c', Φ.φ.φ (incl p c ζ) = incl p' c' ζ'

open Classical in
/-- **The map of the piece `c` to the piece `c'`** given by `Φ` (a constant map, if `Φ` does not map `c` to `c'`). -/
def pieceMap (c : X.I) (c' : X'.I) (ζ : Piece p c) : Piece p' c' :=
  if h : ∃ ζ' : Piece p' c', Φ.φ.φ (incl p c ζ) = incl p' c' ζ' then h.choose else pj p' c' (dom_nonempty (𝒟 := X'.disks c') (c := (gpar p' c').toPlumbing)).some

variable {Φ}

theorem MapsPiece.spec {c : X.I} {c' : X'.I} (h : MapsPiece Φ c c') (ζ : Piece p c) : Φ.φ.φ (incl p c ζ) = incl p' c' (pieceMap Φ c c' ζ) := by
  rw [pieceMap, dif_pos (h ζ)]; exact (h ζ).choose_spec

theorem MapsPiece.eq {c : X.I} {c' : X'.I} (h : MapsPiece Φ c c') {ζ : Piece p c} {ζ' : Piece p' c'} (e : Φ.φ.φ (incl p c ζ) = incl p' c' ζ') : pieceMap Φ c c' ζ = ζ' :=
  incl_injective hp' c' ((h.spec ζ).symm.trans e)

theorem MapsPiece.eq_iff {c : X.I} {c' : X'.I} (h : MapsPiece Φ c c') {y : (X.Y c).S} {y' : (X'.Y c').S} :
    pieceMap Φ c c' (pj p c y) = pj p' c' y' ↔ Φ.φ.φ (pr p ⟨c, y⟩) = pr p' ⟨c', y'⟩ := by
  rw [← incl_pj hp, ← incl_pj hp']
  exact ⟨fun e => by rw [h.spec, e], h.eq⟩

theorem symm_apply_eq {z z'} (h : Φ.φ.φ z = z') : Φ.symm.φ.φ z' = z := by rw [← h]; exact NodedSurface.Iso.symm_φ_apply Φ.φ z

theorem apply_eq_of_symm {z z'} (h : Φ.symm.φ.φ z' = z) : Φ.φ.φ z = z' := by rw [← h]; exact NodedSurface.Iso.φ_symm_apply Φ.φ z'

/-- Isomorphisms with the same values on representatives are equal. -/
theorem iso_eq_of_rel {Φ₁ : Building.Iso (glued p hp) (glued p' hp')} (h : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), ∀ y', Φ.φ.φ (pr p y) = pr p' y' → Φ₁.φ.φ (pr p y) = pr p' y') : Φ₁ = Φ := by
  refine iso_ext hp fun y hy => ?_
  obtain ⟨y', -, h1⟩ := exists_pr p' (Φ.φ.φ (pr p y))
  exact (h y hy y' h1.symm).trans h1

/-- **The inverse** maps the pieces back, if `Φ` maps the pieces by a bijection. -/
theorem MapsPiece.symm {e : X.I ≃ X'.I} (h : ∀ c, MapsPiece Φ c (e c)) (c : X.I) : MapsPiece Φ.symm (e c) c := fun ζ' => by
  obtain ⟨c₁, ζ, h1⟩ := exists_incl hp (Φ.symm.φ.φ (incl p' (e c) ζ'))
  have h2 : Φ.φ.φ (incl p c₁ ζ) = incl p' (e c) ζ' := by rw [h1]; exact NodedSurface.Iso.φ_symm_apply Φ.φ _
  obtain ⟨ζ₁, h3⟩ := h c₁ ζ
  obtain rfl : c₁ = c := e.injective (congrArg Sigma.fst (h3.symm.trans h2))
  exact ⟨ζ, h1.symm⟩

theorem pieceMap_symm_apply {c : X.I} {c' : X'.I} (h : MapsPiece Φ c c') (h' : MapsPiece Φ.symm c' c) (ζ : Piece p c) : pieceMap Φ.symm c' c (pieceMap Φ c c' ζ) = ζ :=
  h'.eq (symm_apply_eq (h.spec ζ))

/-- The map given by representatives. -/
theorem mapsPiece_of_rel {c : X.I} {c' : X'.I} (h : ∀ y ∈ (X.disks c).dom (gpar p c).toPlumbing, ∃ y', Φ.φ.φ (pr p ⟨c, y⟩) = pr p' ⟨c', y'⟩) : MapsPiece Φ c c' := fun ζ => by
  obtain ⟨y, hy, rfl⟩ := exists_pj p c ζ
  obtain ⟨y', h1⟩ := h y hy
  exact ⟨pj p' c' y', by rw [incl_pj hp, incl_pj hp', h1]⟩

end PieceMap

/-! ## 3. The normal form of a core-smooth family -/

section Family

variable {T : Type*} [TopologicalSpace T] {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] {θ : T → W} {t₀ : T}

/-- The relation of a family of isomorphisms, `Φ_t([y]) = [y']`. -/
def isoRel {p : T → X.Sp 0} {p' : T → X'.Sp 0} {hp : ∀ t, p t ∈ X.O} {hp' : ∀ t, p' t ∈ X'.O} (Φ : ∀ t, Building.Iso (glued (p t) (hp t)) (glued (p' t) (hp' t))) (t : T)
    (y : (NodedSurface.sigma X.Y).S) (y' : (NodedSurface.sigma X'.Y).S) : Prop := (Φ t).φ.φ (pr (p t) y) = pr (p' t) y'

variable {p : T → X.Sp 0} {p' : T → X'.Sp 0} {hp : ∀ t, p t ∈ X.O} {hp' : ∀ t, p' t ∈ X'.O} {Φ : ∀ t, Building.Iso (glued (p t) (hp t)) (glued (p' t) (hp' t))}

/-- **The normal form**: a family `Φ_t` is core-smooth if and only if it maps, near `t₀`, the pieces `c` to pieces `e c` by a bijection `e`, and its maps on the pieces with their inverses are smooth
families. -/
theorem smoothFamilyAt_iff : SmoothFamilyAt θ p p' (isoRel Φ) t₀ ↔ ∃ e : X.I ≃ X'.I, (∀ᶠ t in 𝓝 t₀, ∀ c, MapsPiece (Φ t) c (e c)) ∧
    ∀ c, SmoothIsoAt (X.disks c) (X'.disks (e c)) θ (fun t => gpar (p t) c) (fun t => gpar (p' t) (e c)) (fun t => pieceMap (Φ t) c (e c)) (fun t => pieceMap (Φ t).symm (e c) c) t₀ := by
  constructor
  · rintro ⟨e, h⟩
    choose φ ψ h1 h2 using h
    -- the maps `φ` are those of `Φ`
    have h3 : ∀ᶠ t in 𝓝 t₀, ∀ c, ∀ ζ, (Φ t).φ.φ (incl (p t) c ζ) = incl (p' t) (e c) (φ c t ζ) := eventually_all.2 fun c => by
      filter_upwards [h2 c] with t ht ζ
      obtain ⟨y, hy, rfl⟩ := exists_pj (p t) c ζ
      obtain ⟨y', hy', h4⟩ := exists_pj (p' t) (e c) (φ c t (pj (p t) c y))
      rw [← h4, incl_pj (hp t), incl_pj (hp' t)]
      exact ht.2 y hy y' hy' h4.symm
    have h4 : ∀ᶠ t in 𝓝 t₀, ∀ c, MapsPiece (Φ t) c (e c) := h3.mono fun t ht c ζ => ⟨_, ht c ζ⟩
    refine ⟨e, h4, fun c => (h1 c).congr (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl) ?_ ?_⟩
    · filter_upwards [h3, h4] with t a1 a2 y y' hy
      exact ((a2 c).eq (a1 c _)).trans hy
    · filter_upwards [h3, h4, h2 c] with t a1 a2 a3 y' y hy
      refine (MapsPiece.symm a2 c).eq (symm_apply_eq ?_)
      -- `[y'] = φ(ζ)` for a point `ζ`
      obtain ⟨ζ, hζ⟩ := MapsPiece.symm a2 c (pj (p' t) (e c) y')
      have h5 : (Φ t).φ.φ (incl (p t) c ζ) = incl (p' t) (e c) (pj (p' t) (e c) y') := by rw [← hζ]; exact NodedSurface.Iso.φ_symm_apply (Φ t).φ _
      have h6 : φ c t ζ = pj (p' t) (e c) y' := incl_injective (hp' t) _ ((a1 c ζ).symm.trans h5)
      have h7 : ζ = pj (p t) c y := by rw [← a3.1 ζ, h6]; exact hy
      exact (congrArg (fun z => (Φ t).φ.φ (incl (p t) c z)) h7.symm).trans h5
  · rintro ⟨e, h1, h2⟩
    refine ⟨e, fun c => ⟨_, _, h2 c, ?_⟩⟩
    filter_upwards [h1] with t ht
    exact ⟨pieceMap_symm_apply (ht c) (MapsPiece.symm ht c), fun y _ y' _ h => (ht c).eq_iff.1 h⟩

/-! ## 4. The operations -/

private theorem congr_aux {p q : X.Sp 0} {p' q' : X'.Sp 0} {hp : p ∈ X.O} {hq : q ∈ X.O} {hp' : p' ∈ X'.O} {hq' : q' ∈ X'.O} {Φ : Building.Iso (glued p hp) (glued p' hp')}
    {Φ₁ : Building.Iso (glued q hq) (glued q' hq')} (h : q = p ∧ q' = p' ∧ ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), ∀ y', Φ.φ.φ (pr p y) = pr p' y' → Φ₁.φ.φ (pr q y) = pr q' y') (c : X.I)
    (c' : X'.I) : (MapsPiece Φ c c' → MapsPiece Φ₁ c c') ∧ (∀ y y', pieceMap Φ c c' (pj p c y) = pj p' c' y' → pieceMap Φ₁ c c' (pj q c y) = pj q' c' y') ∧
      ∀ y' y, pieceMap Φ.symm c' c (pj p' c' y') = pj p c y → pieceMap Φ₁.symm c' c (pj q' c' y') = pj q c y := by
  obtain ⟨rfl, rfl, h⟩ := h
  obtain rfl := iso_eq_of_rel h
  exact ⟨id, fun _ _ => id, fun _ _ => id⟩

/-- **The same family**, given by other expressions near `t₀`. -/
theorem SmoothFamilyAt.congr {q : T → X.Sp 0} {q' : T → X'.Sp 0} {hq : ∀ t, q t ∈ X.O} {hq' : ∀ t, q' t ∈ X'.O} {Φ₁ : ∀ t, Building.Iso (glued (q t) (hq t)) (glued (q' t) (hq' t))}
    (h : SmoothFamilyAt θ p p' (isoRel Φ) t₀) (e : ∀ᶠ t in 𝓝 t₀, q t = p t ∧ q' t = p' t ∧ ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (p t).1), ∀ y', isoRel Φ t y y' → isoRel Φ₁ t y y') :
    SmoothFamilyAt θ q q' (isoRel Φ₁) t₀ := by
  obtain ⟨b, h1, h2⟩ := smoothFamilyAt_iff.1 h
  refine smoothFamilyAt_iff.2 ⟨b, ?_, fun c => (h2 c).congr (e.mono fun t ht => by rw [ht.1]) (e.mono fun t ht => by rw [ht.2.1]) (e.mono fun t ht => (congr_aux ht _ _).2.1)
    (e.mono fun t ht => (congr_aux ht _ _).2.2)⟩
  filter_upwards [h1, e] with t a1 a2 c using (congr_aux a2 _ _).1 (a1 c)

/-- Parameters which agree near `t₀`. -/
theorem SmoothFamilyAt.congr_param {R : T → (NodedSurface.sigma X.Y).S → (NodedSurface.sigma X'.Y).S → Prop} {θ₁ : T → W} (h : SmoothFamilyAt θ p p' R t₀) (e : ∀ᶠ t in 𝓝 t₀, θ₁ t = θ t) :
    SmoothFamilyAt θ₁ p p' R t₀ := by
  obtain ⟨b, h⟩ := h
  exact ⟨b, fun c => let ⟨φ, ψ, h1, h2⟩ := h c; ⟨φ, ψ, h1.congr_param e, h2⟩⟩

/-- After a map into the parameters. -/
theorem SmoothFamilyAt.comp_map {T' : Type*} [TopologicalSpace T'] {r : T' → T} {t₁ : T'} {R : T → (NodedSurface.sigma X.Y).S → (NodedSurface.sigma X'.Y).S → Prop} (h : SmoothFamilyAt θ p p' R (r t₁))
    (hr : ContinuousAt r t₁) : SmoothFamilyAt (fun t => θ (r t)) (fun t => p (r t)) (fun t => p' (r t)) (fun t => R (r t)) t₁ := by
  obtain ⟨b, h⟩ := h
  exact ⟨b, fun c => let ⟨_, _, h1, h2⟩ := h c; ⟨_, _, h1.comp_map hr, hr.eventually h2⟩⟩

/-- Change of the finitely many parameters. -/
theorem SmoothFamilyAt.change {R : T → (NodedSurface.sigma X.Y).S → (NodedSurface.sigma X'.Y).S → Prop} {θ' : T → W'} {π : W' → W} (hπ : ContDiff ℝ ∞ π) (hθ : ∀ t, θ t = π (θ' t))
    (h : SmoothFamilyAt θ p p' R t₀) : SmoothFamilyAt θ' p p' R t₀ := by
  obtain ⟨b, h⟩ := h
  exact ⟨b, fun c => let ⟨_, _, h1, h2⟩ := h c; ⟨_, _, h1.change hπ hθ, h2⟩⟩

/-- **The inverse family.** -/
theorem SmoothFamilyAt.symm (h : SmoothFamilyAt θ p p' (isoRel Φ) t₀) : SmoothFamilyAt θ p' p (isoRel fun t => (Φ t).symm) t₀ := by
  obtain ⟨b, h1, h2⟩ := smoothFamilyAt_iff.1 h
  refine smoothFamilyAt_iff.2 ⟨b.symm, h1.mono fun t ht c' => ?_, fun c' => ?_⟩
  · obtain ⟨c, rfl⟩ := b.surjective c'
    rw [b.symm_apply_apply]
    exact MapsPiece.symm ht c
  · obtain ⟨c, rfl⟩ := b.surjective c'
    rw [b.symm_apply_apply]
    exact (h2 c).symm

/-- **The composition** of `Φ_t : Ψ(p(t)) → Ψ'(p'(t))` and `Φ'_t : Ψ'(p₂(t)) → Ψ''(p''(t))`, `p₂(t) = p'(t)` near `t₀`, for a family `Ξ` which is the composite near `t₀`. -/
theorem SmoothFamilyAt.comp {θ' : T → W'} {p₂ : T → X'.Sp 0} {p'' : T → X''.Sp 0} {hp₂ : ∀ t, p₂ t ∈ X'.O} {hp'' : ∀ t, p'' t ∈ X''.O}
    {Φ' : ∀ t, Building.Iso (glued (p₂ t) (hp₂ t)) (glued (p'' t) (hp'' t))} {q : T → X.Sp 0} {q'' : T → X''.Sp 0} {hq : ∀ t, q t ∈ X.O} {hq'' : ∀ t, q'' t ∈ X''.O}
    {Ξ : ∀ t, Building.Iso (glued (q t) (hq t)) (glued (q'' t) (hq'' t))} (h : SmoothFamilyAt θ p p' (isoRel Φ) t₀) (h' : SmoothFamilyAt θ' p₂ p'' (isoRel Φ') t₀) (hθ : ContinuousAt θ t₀)
    (hθ' : ContinuousAt θ' t₀)
    (e : ∀ᶠ t in 𝓝 t₀, p₂ t = p' t ∧ q t = p t ∧ q'' t = p'' t ∧ ∀ y y' y'', isoRel Φ t y y' → isoRel Φ' t y' y'' → isoRel Ξ t y y'') :
    SmoothFamilyAt (fun t => (θ t, θ' t)) q q'' (isoRel Ξ) t₀ := by
  obtain ⟨b, h1, h2⟩ := smoothFamilyAt_iff.1 h
  obtain ⟨b', h1', h2'⟩ := smoothFamilyAt_iff.1 h'
  -- the composite at one parameter
  have key : ∀ {p q : X.Sp 0} {p' p₂ : X'.Sp 0} {p'' q'' : X''.Sp 0} (hp : p ∈ X.O) (hq : q ∈ X.O) (hp' : p' ∈ X'.O) (hp₂ : p₂ ∈ X'.O) (hp'' : p'' ∈ X''.O) (hq'' : q'' ∈ X''.O)
      (Φ : Building.Iso (glued p hp) (glued p' hp')) (Φ' : Building.Iso (glued p₂ hp₂) (glued p'' hp'')) (Ξ : Building.Iso (glued q hq) (glued q'' hq'')) (c : X.I) (c' : X'.I) (c'' : X''.I),
      ∃ (χ : Piece p c → Piece p'' c'') (χi : Piece p'' c'' → Piece p c),
        (p₂ = p' ∧ q = p ∧ q'' = p'' ∧ ∀ y y' y'', Φ.φ.φ (pr p y) = pr p' y' → Φ'.φ.φ (pr p₂ y') = pr p'' y'' → Ξ.φ.φ (pr q y) = pr q'' y'') → MapsPiece Φ c c' → MapsPiece Φ' c' c'' →
        MapsPiece Φ.symm c' c → MapsPiece Φ'.symm c'' c' → MapsPiece Ξ c c'' ∧
          (∀ y y' y'', pieceMap Φ c c' (pj p c y) = pj p' c' y' → pieceMap Φ' c' c'' (pj p₂ c' y') = pj p'' c'' y'' → χ (pj p c y) = pj p'' c'' y'') ∧
          (∀ y y' y'', pieceMap Φ'.symm c'' c' (pj p'' c'' y'') = pj p₂ c' y' → pieceMap Φ.symm c' c (pj p' c' y') = pj p c y → χi (pj p'' c'' y'') = pj p c y) ∧
          (∀ y y'', χ (pj p c y) = pj p'' c'' y'' → pieceMap Ξ c c'' (pj q c y) = pj q'' c'' y'') ∧
          ∀ y'' y, χi (pj p'' c'' y'') = pj p c y → pieceMap Ξ.symm c'' c (pj q'' c'' y'') = pj q c y := by
    intro p q p' p₂ p'' q'' hp hq hp' hp₂ hp'' hq'' Φ Φ' Ξ c c' c''
    by_cases hG : p₂ = p' ∧ q = p ∧ q'' = p'' ∧ ∀ y y' y'', Φ.φ.φ (pr p y) = pr p' y' → Φ'.φ.φ (pr p₂ y') = pr p'' y'' → Ξ.φ.φ (pr q y) = pr q'' y''
    · obtain ⟨rfl, rfl, rfl, hG⟩ := hG
      have hΞ : ∀ z, Ξ.φ.φ z = Φ'.φ.φ (Φ.φ.φ z) := fun z => by
        obtain ⟨y, -, rfl⟩ := exists_pr _ z
        obtain ⟨y', -, a1⟩ := exists_pr _ (Φ.φ.φ (pr _ y))
        obtain ⟨y'', -, a2⟩ := exists_pr _ (Φ'.φ.φ (pr _ y'))
        exact (hG y y' y'' a1.symm a2.symm).trans (a2.trans (congrArg Φ'.φ.φ a1))
      refine ⟨pieceMap Ξ c c'', pieceMap Ξ.symm c'' c, fun _ m1 m2 m3 m4 => ?_⟩
      have m : MapsPiece Ξ c c'' := fun ζ => ⟨_, (hΞ _).trans ((congrArg Φ'.φ.φ (m1.spec ζ)).trans (m2.spec _))⟩
      have m' : MapsPiece Ξ.symm c'' c := fun ζ => ⟨pieceMap Φ.symm c' c (pieceMap Φ'.symm c'' c' ζ),
        symm_apply_eq ((hΞ _).trans ((congrArg Φ'.φ.φ (apply_eq_of_symm (m3.spec _))).trans (apply_eq_of_symm (m4.spec ζ))))⟩
      refine ⟨m, fun y y' y'' a1 a2 => ?_, fun y y' y'' a1 a2 => ?_, fun _ _ => id, fun _ _ => id⟩
      · exact m.eq_iff.2 (hG _ _ _ (m1.eq_iff.1 a1) (m2.eq_iff.1 a2))
      · exact m'.eq_iff.2 (symm_apply_eq ((hΞ _).trans ((congrArg Φ'.φ.φ (apply_eq_of_symm (m3.eq_iff.1 a2))).trans (apply_eq_of_symm (m4.eq_iff.1 a1)))))
    · exact ⟨fun _ => pj p'' c'' (dom_nonempty (𝒟 := X''.disks c'') (c := (gpar p'' c'').toPlumbing)).some, fun _ => pj p c (dom_nonempty (𝒟 := X.disks c) (c := (gpar p c).toPlumbing)).some,
        fun h => absurd h hG⟩
  choose χ χi hχ using fun (t : T) (c : X.I) => key (hp t) (hq t) (hp' t) (hp₂ t) (hp'' t) (hq'' t) (Φ t) (Φ' t) (Ξ t) c (b c) (b' (b c))
  have g0 := fun (t : T) a1 (a2 : ∀ c, MapsPiece (Φ t) c (b c)) (a3 : ∀ c, MapsPiece (Φ' t) c (b' c)) (c : X.I) => hχ t c a1 (a2 c) (a3 (b c)) (MapsPiece.symm a2 c) (MapsPiece.symm a3 (b c))
  have good := (e.and (h1.and h1')).mono fun t a => g0 t a.1 a.2.1 a.2.2
  refine smoothFamilyAt_iff.2 ⟨b.trans b', good.mono fun t ht c => (ht c).1, fun c => ?_⟩
  have h3 := (h2 c).comp (h2' (b c)) hθ hθ' (e.mono fun t ht => by rw [ht.1]) (χ := fun t => χ t c) (χi := fun t => χi t c) (good.mono fun t ht => (ht c).2.1) (good.mono fun t ht => (ht c).2.2.1)
  exact h3.congr (e.mono fun t ht => by rw [ht.2.1]) (e.mono fun t ht => by rw [ht.2.2.1]; rfl) (good.mono fun t ht => (ht c).2.2.2.1) (good.mono fun t ht => (ht c).2.2.2.2)

/-! ## 5. The action of the group -/

/-- **The isomorphisms `Ψ(p) → Ψ(f ∗ p)`, `[y] ↦ [f(y)]`, are a core-smooth family**, if the gluing parameters of `p(t)` are smooth functions of `θ(t)`. -/
theorem smoothFamilyAt_act (f : X.Aut) {r : T → X.Sp 0} {hr : ∀ t, r t ∈ X.O} {r' : T → X.Sp 0} {hr' : ∀ t, r' t ∈ X.O} (e : ∀ t, r' t = act f (r t)) (hθ : ContinuousAt θ t₀)
    (ha : ∀ c, SmoothGluingAt θ (fun t => gpar (r t) c) t₀) : SmoothFamilyAt θ r r' (isoRel fun t => famIso f (hr t) (hr' t) (e t)) t₀ := by
  let g := isoMulti f (X.hP f)
  have h1 : ∀ t, X.𝓕.parO (r' t) = g • X.𝓕.parO (r t) := fun t => by rw [e t]; exact BuildingFamily.parO_smulP X.h₀ X.hP X.hL f (goodAt (hr t)).param
  have h2 : ∀ t c, (X.𝓕.parO (r' t) (g.perm c)).1 = X.𝓕.S.act (g.pieceTo rfl) (X.𝓕.parO (r t) c).1 := fun t c => by rw [h1 t]; exact ParamSystem.smul_eq g (X.𝓕.parO (r t)) rfl
  have h3 : ∀ t c, ∀ y ∈ (X.disks c).dom (gpar (r t) c).toPlumbing, (famIso f (hr t) (hr' t) (e t)).φ.φ (pr (r t) ⟨c, y⟩) = pr (r' t) ⟨g.perm c, (g.pieceTo rfl).φ y⟩ := fun t c y hy =>
    (famIso_pr f (hr t) (hr' t) (e t) ((mem_dom_piece (hr t)).2 hy)).trans (congrArg (pr (r' t)) (g.app_eq_pieceTo rfl y))
  have h4 : ∀ t c, MapsPiece (famIso f (hr t) (hr' t) (e t)) c (g.perm c) := fun t c => mapsPiece_of_rel fun y hy => ⟨_, h3 t c y hy⟩
  refine smoothFamilyAt_iff.2 ⟨g.perm, Eventually.of_forall h4, fun c => ?_⟩
  exact smoothIsoAt_of_transports (X.𝓕.S.mapsDisks (g.pieceTo rfl)) hθ (ha c) (fun t => congrArg Prod.fst (h2 t c)) (fun t => ParamSystem.transports (T := X.𝓕.T.toParamSystem) _ (h2 t c))
    (fun t y hy => (h4 t c).eq_iff.2 (h3 t c y hy)) fun t ζ => pieceMap_symm_apply (h4 t c) (MapsPiece.symm (h4 t) c) ζ

end Family

end ChartData

end SFT
