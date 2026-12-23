import GWMemoir.P1Hc3
import GWMemoir.P1Off2Dom

/-!
# The normal forms of all stable maps of the class `[ℙ¹]`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4, 1.5,
for all stable maps `S → S²` of the class `(k, δ)`, `k ≥ 3`, `0 < δ ≤ 2π`, of arithmetic genus
zero with three marked points and of the class `[ℙ¹]`, not necessarily holomorphic.

The model domains `P1hcDom t D x₀`, with `x₀` on the main component, for the eight types `P1hcTy`:

* `sm`: `sphere3`, the sphere `S²` with the marked points `e₀, e₁, e₂`;
* `nod s`, `s = 0, 1, 2`: `p1NDom0 s`, two spheres with the node `{e₂, e₂}`, the marked point
  `p1NMain s` at `e₀` on the main sphere, the marked points `p1NGhost s 0`, `p1NGhost s 1` at
  `e₀, e₁` on the ghost;
* `trip`: `p1TripDom0F λ κ`, two spheres with the node `{e₂, e₂}` and the three marked points
  `χ⁻¹(λ), −e₂, χ⁻¹(λκ)` on the ghost;
* `chain m`, `m = 0, 1, 2`: `chain3Dom (p1cdTau m)`, three spheres with the nodes `{e₂, e₂}` between
  the main sphere and the middle one, `{−e₂, e₂}` between the middle one and the end; the marked
  point `m` at `e₀` on the middle sphere, the two others at `e₀, e₁` on the end sphere.

The maps on a model domain are the elements of `P1hcMap D x₀ k δ`: maps `u` of the class `(k, δ)`
which agree at the nodes, with area `area(S²)` on the main sphere and `0` on the others.

* `P1hcMap.toMap`: the stable map given by such a map.
* **`p1hc_form_sm`**, **`p1hc_form_nod`**, **`p1hc_form_trip`**, **`p1hc_form_chain`**: for each
  shape of the domain the isomorphism onto the model.
* **`p1hc_nf`**: every stable map of the class `[ℙ¹]` is isomorphic to a model of exactly one type;
  **`p1hc_nf_iff`**: these are all; **`p1hc_zfM_nf`**: the same for the elements of `P1zfM`.
* **`p1hc_types`**: all eight types occur in `P1zfMap`.
* `p1hc_trip_kappa`: in the type `trip` the cross-ratio `κ` is determined by the map.

The isomorphism is not unique as a map onto the model: the parametrization of the main sphere may
be changed by the automorphisms of `S²` which fix its special points (`e₀, e₂` for `nod s`, `e₂`
for `trip` and `chain m`), which changes `u` accordingly.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir

/-! ## 1. The model domains -/

/-- The eight types of domains. -/
inductive P1hcTy
  | sm
  | nod (s : Fin 3)
  | trip
  | chain (m : Fin 3)
  deriving DecidableEq

/-- **The model domains** of each type, with a point of the main component. -/
inductive P1hcDom : P1hcTy → (D : NodalSurface 3) → D.S → Prop
  | sm : P1hcDom .sm sphere3 (pt 2)
  | nod (s : Fin 3) : P1hcDom (.nod s) (p1NDom0 s) (Sum.inl (pt 2) : S22)
  | trip (l κ : ℂ) (h : P1TripLam l κ) :
      P1hcDom .trip (p1TripDom0F l κ h) (Sum.inl (pt 2) : S22)
  | chain (m : Fin 3) : P1hcDom (.chain m) (chain3Dom (p1cdTau m)) (NTSph.comp 2 0 (pt 2))

lemma p1hc_K_psi {m n : ℕ} {X : NodalSurface m}
    {ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S (NTSph n) ∞} (hψ : P1soPsiHol ψ) (v w : Fin (n + 1))
    (z z' : S2) : p1soK X (p1soG ψ v z) = p1soK X (p1soG ψ w z') ↔ v = w := by
  rw [p1soG_comp_mk hψ, p1soG_comp_mk hψ w]
  exact ⟨p1soG_comp_inj hψ, fun h => by rw [h]⟩

lemma p1hc_holo_id {m : ℕ} (X : NodalSurface m) (y : X.S) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.refl 𝓘(ℝ, E2) X.S ∞) y : E2 →L[ℝ] E2).comp (X.j.J y) =
      (X.j.J y : E2 →L[ℝ] E2).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.refl 𝓘(ℝ, E2) X.S ∞) y) := by
  rw [Diffeomorph.coe_refl, mfderiv_id]; rfl

/-- The number of nodes and the distribution of the marked points for each type. -/
def P1hcInv : P1hcTy → (D : NodalSurface 3) → D.S → Prop
  | .sm, D, _ => D.nodes.ncard = 0
  | .nod s, D, x₀ => D.nodes.ncard = 1 ∧
      ∀ i, p1soK D (D.marked i) = p1soK D x₀ ↔ i = p1NMain s
  | .trip, D, x₀ => D.nodes.ncard = 1 ∧ ∀ i, p1soK D (D.marked i) ≠ p1soK D x₀
  | .chain m, D, _ => D.nodes.ncard = 2 ∧
      ∀ i j, p1soK D (D.marked i) = p1soK D (D.marked j) ↔ (i = m ↔ j = m)

/-- The type is determined by these data. -/
lemma p1hc_inv_unique {t t' : P1hcTy} {D : NodalSurface 3} {x₀ : D.S} (h : P1hcInv t D x₀)
    (h' : P1hcInv t' D x₀) : t = t' := by
  have hM : ∀ s s' : Fin 3, p1NMain s = p1NMain s' → s = s' := by decide
  have hC : ∀ m m' : Fin 3, (∀ i j : Fin 3, (i = m ↔ j = m) ↔ (i = m' ↔ j = m')) → m = m' := by
    decide
  rcases t with _ | s | _ | m <;> rcases t' with _ | s' | _ | m' <;>
    simp only [P1hcInv] at h h' <;> try omega
  · rfl
  · rw [hM s s' ((h'.2 _).1 ((h.2 _).2 rfl))]
  · exact absurd ((h.2 _).2 rfl) (h'.2 _)
  · exact absurd ((h'.2 _).2 rfl) (h.2 _)
  · rfl
  · rw [hC m m' fun i j => (h.2 i j).symm.trans (h'.2 i j)]

/-- The data are invariant under isomorphisms. -/
lemma p1hc_inv_iso {t : P1hcTy} {D D' : NodalSurface 3} {x₀ : D.S} {x₁ : D'.S} (f : D.Iso D')
    (hx : p1soK D' (f.φ x₀) = p1soK D' x₁) (h : P1hcInv t D x₀) : P1hcInv t D' x₁ := by
  have hn : D'.nodes.ncard = D.nodes.ncard := (p1so_iso_ncard f).symm
  have h0 : ∀ i, p1soK D' (D'.marked i) = p1soK D' x₁ ↔ p1soK D (D.marked i) = p1soK D x₀ :=
    fun i => by rw [← hx, ← f.marked, p1hc_K_iff]
  have h1 : ∀ i j, p1soK D' (D'.marked i) = p1soK D' (D'.marked j) ↔
      p1soK D (D.marked i) = p1soK D (D.marked j) :=
    fun i j => by rw [← f.marked, ← f.marked, p1hc_K_iff]
  rcases t with _ | s | _ | m
  · exact hn.trans h
  · exact ⟨hn.trans h.1, fun i => (h0 i).trans (h.2 i)⟩
  · exact ⟨hn.trans h.1, fun i => fun e => h.2 i ((h0 i).1 e)⟩
  · exact ⟨hn.trans h.1, fun i j => (h1 i j).trans (h.2 i j)⟩

/-- The components of a union of two spheres. -/
lemma p1hc_K_S22 {m : ℕ} {X : NodalSurface m} (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S S22 ∞)
    (hψ : P1soPsiHol (k := 1) ψ) (z z' : S2) :
    p1soK X (ψ.symm (Sum.inl z)) = p1soK X (ψ.symm (Sum.inl z')) ∧
      p1soK X (ψ.symm (Sum.inr z)) = p1soK X (ψ.symm (Sum.inr z')) ∧
      p1soK X (ψ.symm (Sum.inr z)) ≠ p1soK X (ψ.symm (Sum.inl z')) :=
  ⟨(p1hc_K_psi (n := 1) hψ 0 0 z z').2 rfl, (p1hc_K_psi (n := 1) hψ 1 1 z z').2 rfl,
    fun h => absurd ((p1hc_K_psi (n := 1) hψ 1 0 z z').1 h) (by decide)⟩

lemma p1hc_K_nod (s : Fin 3) (z z' : S2) :
    p1soK (p1NDom0 s) (Sum.inl z : S22) = p1soK (p1NDom0 s) (Sum.inl z' : S22) ∧
      p1soK (p1NDom0 s) (Sum.inr z : S22) = p1soK (p1NDom0 s) (Sum.inr z' : S22) ∧
      p1soK (p1NDom0 s) (Sum.inr z : S22) ≠ p1soK (p1NDom0 s) (Sum.inl z' : S22) :=
  p1hc_K_S22 (X := p1NDom0 s) (Diffeomorph.refl 𝓘(ℝ, E2) S22 ∞) (p1hc_holo_id (p1NDom0 s)) z z'

lemma p1hc_K_trip {l κ : ℂ} (h : P1TripLam l κ) (z z' : S2) :
    p1soK (p1TripDom0F l κ h) (Sum.inl z : S22) = p1soK (p1TripDom0F l κ h) (Sum.inl z' : S22) ∧
      p1soK (p1TripDom0F l κ h) (Sum.inr z : S22) = p1soK (p1TripDom0F l κ h) (Sum.inr z' : S22) ∧
      p1soK (p1TripDom0F l κ h) (Sum.inr z : S22) ≠ p1soK (p1TripDom0F l κ h) (Sum.inl z' : S22) :=
  p1hc_K_S22 (X := p1TripDom0F l κ h) (Diffeomorph.refl 𝓘(ℝ, E2) S22 ∞)
    (p1hc_holo_id (p1TripDom0F l κ h)) z z'

lemma p1hc_K_chain (τ : Equiv.Perm (Fin 3)) (v w : Fin 3) (z z' : S2) :
    p1soK (chain3Dom τ) (NTSph.comp 2 v z) = p1soK (chain3Dom τ) (NTSph.comp 2 w z') ↔ v = w :=
  p1hc_K_psi (X := chain3Dom τ) (n := 2) (ψ := Diffeomorph.refl 𝓘(ℝ, E2) (NTSph 2) ∞)
    (p1hc_holo_id (chain3Dom τ)) v w z z'

lemma p1hc_chain_ncard (τ : Equiv.Perm (Fin 3)) : (chain3Dom τ).nodes.ncard = 2 := by
  change chain3.X.nodes.ncard = 2
  rw [chain3_nodes]
  refine ncard_pair (α := Sym2 (NTSph 2)) fun h => ?_
  have h1 : NTSph.comp 2 0 (pt 2) ∈ s(NTSph.comp 2 1 (-pt 2), NTSph.comp 2 2 (pt 2)) := by
    rw [← h]; exact Sym2.mem_mk_left _ _
  rcases Sym2.mem_iff.1 h1 with h2 | h2
  · exact absurd (NTSph.comp_inj.1 h2).1 (by decide)
  · exact absurd (NTSph.comp_inj.1 h2).1 (by decide)

namespace P1hcDom

variable {t : P1hcTy} {D : NodalSurface 3} {x₀ : D.S}

/-- The model domains have the data of their type. -/
theorem inv (h : P1hcDom t D x₀) : P1hcInv t D x₀ := by
  cases h with
  | sm => exact ncard_empty _
  | nod s =>
    refine ⟨ncard_singleton _, fun i => ?_⟩
    have h3 : ∀ s i : Fin 3, i = p1NMain s ∨ i = p1NGhost s 0 ∨ i = p1NGhost s 1 := by decide
    have h4 : ∀ s : Fin 3, p1NGhost s 0 ≠ p1NMain s ∧ p1NGhost s 1 ≠ p1NMain s := by decide
    rcases h3 s i with rfl | rfl | rfl
    · rw [p1NDom0_marked_main]
      exact ⟨fun _ => rfl, fun _ => (p1hc_K_nod s _ _).1⟩
    · rw [p1NDom0_marked_ghost0]
      exact ⟨fun h => absurd h (p1hc_K_nod s _ _).2.2, fun h => absurd h (h4 s).1⟩
    · rw [p1NDom0_marked_ghost1]
      exact ⟨fun h => absurd h (p1hc_K_nod s _ _).2.2, fun h => absurd h (h4 s).2⟩
  | trip l κ h =>
    refine ⟨ncard_singleton _, fun i => ?_⟩
    rw [p1TripDom0F_marked, p1TripMarked_lab]
    exact (p1hc_K_trip h _ _).2.2
  | chain m =>
    refine ⟨p1hc_chain_ncard _, fun i j => ?_⟩
    have h3 : ∀ m i j : Fin 3,
        chain3V (chain3Lab (p1cdTau m i)) = chain3V (chain3Lab (p1cdTau m j)) ↔
        (i = m ↔ j = m) := by decide
    exact (p1hc_K_chain (p1cdTau m) _ _ (pt (chain3Z (chain3Lab (p1cdTau m i))))
      (pt (chain3Z (chain3Lab (p1cdTau m j))))).trans (h3 m i j)

/-- **The components other than the main one are stable.** -/
theorem stable (h : P1hcDom t D x₀) :
    ∀ x, p1soK D x ≠ p1soK D x₀ → ¬ D.IsUnstableComponent x := by
  cases h with
  | sm => exact fun x _ => sphere3_not_unstable x
  | nod s =>
    rintro (x | x) hx
    · exact absurd (p1hc_K_nod s _ _).1 hx
    · exact p1NDom0_not_unstable_inr s x
  | trip l κ h =>
    rintro (x | x) hx
    · exact absurd (p1hc_K_trip h _ _).1 hx
    · exact p1to_dom0F_ghost h x
  | chain m =>
    intro x hx
    obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := 2) x
    exact p1co00F_ghost (p1cdTau m) (fun hv => hx ((p1hc_K_chain _ _ _ _ _).2 hv)) z

/-- The model domains have arithmetic genus zero. -/
theorem genus (h : P1hcDom t D x₀) : D.arithGenus = 0 := by
  cases h with
  | sm =>
    exact p1soG_genus (X := sphere3) (k := 0) (ψ := Diffeomorph.refl 𝓘(ℝ, E2) S2 ∞)
      (p1hc_holo_id sphere3) (ncard_empty _)
  | nod s =>
    exact p1soG_genus (X := p1NDom0 s) (k := 1) (ψ := Diffeomorph.refl 𝓘(ℝ, E2) S22 ∞)
      (p1hc_holo_id (p1NDom0 s)) (ncard_singleton _)
  | trip l κ h =>
    exact p1soG_genus (X := p1TripDom0F l κ h) (k := 1) (ψ := Diffeomorph.refl 𝓘(ℝ, E2) S22 ∞)
      (p1hc_holo_id (p1TripDom0F l κ h)) (ncard_singleton _)
  | chain m =>
    exact p1soG_genus (X := chain3Dom (p1cdTau m)) (k := 2)
      (ψ := Diffeomorph.refl 𝓘(ℝ, E2) (NTSph 2) ∞) (p1hc_holo_id (chain3Dom (p1cdTau m)))
      (p1hc_chain_ncard _)

end P1hcDom

/-! ## 2. Maps on a domain -/

section Maps

variable {k : ℕ} {δ : ℝ}

/-- **The maps of the class `[ℙ¹]` on a fixed domain `D`** with the main component of `x₀`: maps
`D → S²` of the class `(k, δ)` which agree at the nodes, with area `area(S²)` on the main
component and `0` on the others. -/
structure P1hcMap (D : NodalSurface 3) (x₀ : D.S) (k : ℕ) (δ : ℝ) where
  u : D.S → S2
  reg : P1jcReg D k δ u
  matching : ∀ x y, s(x, y) ∈ D.nodes → u x = u y
  main : D.area omS2 u x₀ = p1soA
  ghost : ∀ x, p1soK D x ≠ p1soK D x₀ → D.area omS2 u x = 0

/-- The stable map of such a map, for `D` with stable components off the main one. -/
def P1hcMap.toMap {D : NodalSurface 3} {x₀ : D.S} (U : P1hcMap D x₀ k δ)
    (hD : ∀ x, p1soK D x ≠ p1soK D x₀ → ¬ D.IsUnstableComponent x) : StableMap omS2 3 k δ where
  dom := D
  u := U.u
  continuous := U.reg.continuous
  nodal := U.reg.nodal
  regular := U.reg.regular
  matching := U.matching
  area_nonneg x := by
    by_cases h : p1soK D x = p1soK D x₀
    · rw [p1so_area_congr_comp (p1soK_eq'.1 h), U.main]; exact p1soA_pos.le
    · rw [U.ghost x h]
  stable x hx := by
    by_cases h : p1soK D x = p1soK D x₀
    · rw [p1so_area_congr_comp (p1soK_eq'.1 h), U.main]; exact p1soA_pos
    · exact absurd hx (hD x h)

/-- **The class from the areas.** -/
lemma p1hc_class_of {D : NodalSurface 3} {x₀ : D.S} {u : D.S → S2} (h : D.area omS2 u x₀ = p1soA)
    (h0 : ∀ x, p1soK D x ≠ p1soK D x₀ → D.area omS2 u x = 0) : P1soClass D u := by
  rw [P1soClass, finsum_eq_single _ (p1soK D x₀) fun C hC => ?_]
  · rw [← h]; exact p1so_area_congr_comp (p1so_out_comp x₀)
  · exact h0 _ (by rw [p1soK_out]; exact hC)

/-- **`α` has the type `t`**: it is isomorphic to a map on a model domain of this type. -/
def P1hcForm (t : P1hcTy) (α : StableMap omS2 3 k δ) : Prop :=
  ∃ (D : NodalSurface 3) (x₀ : D.S) (h : P1hcDom t D x₀) (U : P1hcMap D x₀ k δ),
    Nonempty (α.Iso (U.toMap h.stable))

variable {α β : StableMap omS2 3 k δ}

/-- **Transport of a map** along an isomorphism of its domain which respects the main
components. -/
theorem p1hc_transport (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) {x₀ : α.dom.S}
    (H : P1hcMain α x₀) {D : NodalSurface 3} {x₁ : D.S} (f : α.dom.Iso D)
    (hx : p1soK D (f.φ x₀) = p1soK D x₁)
    (hD : ∀ x, p1soK D x ≠ p1soK D x₁ → ¬ D.IsUnstableComponent x) :
    ∃ (U : P1hcMap D x₁ k δ) (F : α.Iso (U.toMap hD)), F.φ = f := by
  have hr := p1jc_reg α
  have ha : ∀ y, D.area omS2 (fun y => α.u (f.symm.φ y)) y = α.dom.area omS2 α.u (f.symm.φ y) :=
    p1hc_area_comp f.symm hk hδ hδ' hr
  have hsf : ∀ x, f.symm.φ (f.φ x) = x := f.φ.symm_apply_apply
  have hfs : ∀ y, f.φ (f.symm.φ y) = y := f.φ.apply_symm_apply
  refine ⟨⟨fun y => α.u (f.symm.φ y), p1hc_reg_comp f.symm hr, fun x y hxy => ?_, ?_,
    fun y hy => ?_⟩, ⟨f, fun x => congrArg α.u (hsf x)⟩, rfl⟩
  · refine α.matching _ _ ?_
    have := mem_image_of_mem (Sym2.map f.symm.φ) hxy
    rwa [f.symm.nodes, Sym2.map_mk] at this
  · rw [← p1so_area_congr_comp (p1soK_eq'.1 hx), ha, hsf, H.main]
  · rw [ha]
    refine H.ghost _ fun h => hy ?_
    rw [← hx, ← hfs y, p1hc_K_iff]
    exact h

lemma p1hc_form_of (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) {x₀ : α.dom.S}
    (H : P1hcMain α x₀) {t : P1hcTy} {D : NodalSurface 3} {x₁ : D.S} (h : P1hcDom t D x₁)
    (f : α.dom.Iso D) (hx : p1soK D (f.φ x₀) = p1soK D x₁) : P1hcForm t α := by
  obtain ⟨U, F, -⟩ := p1hc_transport hk hδ hδ' H f hx h.stable
  exact ⟨D, x₁, h, U, ⟨F⟩⟩

end Maps

/-! ## 3. The isomorphisms onto the model domains -/

section Dom

variable {X : NodalSurface 3} {x₀ : X.S} (hpar : ∀ x, ∃ g, P1soPar X x g)

include hpar

lemma p1hc_cov (x : X.S) : ∃ g, P1soPar X x g ∧ ∀ y, p1soK X y = p1soK X x → ∃ r, g r = y := by
  obtain ⟨g, hg⟩ := hpar x
  refine ⟨g, hg, fun y hy => ?_⟩
  have := p1soK_eq.1 hy
  rwa [← hg.range_eq] at this

/-- **No node.** -/
theorem p1hc_dom_sm (h : P1soShS X x₀) : Nonempty (X.Iso sphere3) := by
  obtain ⟨hn, hc⟩ := h
  obtain ⟨g₀, hg₀, hcov⟩ := p1hc_cov hpar x₀
  choose r hr using fun i => hcov _ (hc (X.marked i))
  obtain ⟨p, hp⟩ := p1so_conf (q := r) fun i j hij => X.marked.injective (by rw [← hr, ← hr, hij])
  obtain ⟨ψ, hψh, hψ⟩ := p1so_union (k := 0) (fun _ => x₀) (fun _ => g₀ ∘ (p1MobAut p).φ)
    (fun _ => hg₀.comp _) (fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _)
    fun y => ⟨0, p1soK_eq.1 (hc y)⟩
  have hψ' : ∀ y, ψ (g₀ (p1Mob p y)) = y := fun y => hψ 0 y
  exact ⟨{ φ := ψ
           holo := hψh
           marked := fun i => by
            have h1 : g₀ (p1Mob p (pt i)) = X.marked i := by rw [p1Mob_eval, hp, hr]
            exact (congrArg ψ h1.symm).trans (hψ' (pt i))
           nodes := by rw [hn, image_empty]; rfl }⟩

omit hpar in
/-- Two spheres with prescribed parametrizations. -/
lemma p1hc_two {a b : X.S} (hn : X.nodes = {s(a, b)}) (hb : p1soK X b ≠ p1soK X x₀)
    (hc : ∀ y, p1soK X y = p1soK X x₀ ∨ p1soK X y = p1soK X b) {g₀ g₁ : S2 → X.S}
    (hg₀ : P1soPar X x₀ g₀) (hg₁ : P1soPar X b g₁) (B A : HolAutS2) (hB : g₀ (B.φ (pt 2)) = a)
    (hA : g₁ (A.φ (pt 2)) = b) :
    ∃ ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S S22 ∞,
      (∀ y, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ y : E2 →L[ℝ] E2).comp (X.j.J y) =
        ((jStd.sum jStd).J (ψ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ y)) ∧
      Sym2.map ψ '' X.nodes = twoSpheres.nodes ∧
      (∀ z, ψ (g₀ (B.φ z)) = Sum.inl z) ∧ (∀ z, ψ (g₁ (A.φ z)) = Sum.inr z) := by
  obtain ⟨ψ, hψh, hψ⟩ := p1so_union (X := X) (k := 1) ![x₀, b] ![g₀ ∘ B.φ, g₁ ∘ A.φ]
    (fun v => by
      fin_cases v
      · exact hg₀.comp _
      · exact hg₁.comp _)
    (fun v w h => by
      fin_cases v <;> fin_cases w
      · rfl
      · exact absurd (p1soK_eq'.2 h).symm hb
      · exact absurd (p1soK_eq'.2 h) hb
      · rfl)
    (fun y => by
      rcases hc y with h | h
      · exact ⟨0, p1soK_eq.1 h⟩
      · exact ⟨1, p1soK_eq.1 h⟩)
  have h0 : ∀ z, ψ (g₀ (B.φ z)) = (Sum.inl z : S22) := fun z => hψ 0 z
  have h1 : ∀ z, ψ (g₁ (A.φ z)) = (Sum.inr z : S22) := fun z => hψ 1 z
  refine ⟨ψ, hψh, ?_, h0, h1⟩
  have ea : ψ a = (Sum.inl (pt 2) : S22) := (congrArg ψ hB.symm).trans (h0 _)
  have eb : ψ b = (Sum.inr (pt 2) : S22) := (congrArg ψ hA.symm).trans (h1 _)
  rw [hn, image_singleton, Sym2.map_mk]
  exact congrArg₂ (fun x y : S22 => ({s(x, y)} : Set (Sym2 S22))) ea eb

/-- **One node, one marked point on the main component.** -/
theorem p1hc_dom_nod {i : Fin 3} {a b : X.S} (h : P1soShN X x₀ i a b) :
    ∃ s, p1NMain s = i ∧ ∃ f : X.Iso (p1NDom0 s), f.φ a = (Sum.inl (pt 2) : S22) := by
  obtain ⟨hn, ha, hb, hc, hi, hj⟩ := h
  have hab : s(a, b) ∈ X.nodes := by rw [hn]; rfl
  obtain ⟨g₀, hg₀, hcov₀⟩ := p1hc_cov hpar x₀
  obtain ⟨g₁, hg₁, hcov⟩ := p1hc_cov hpar b
  obtain ⟨ra, hra⟩ := hcov₀ _ ha
  obtain ⟨ri, hri⟩ := hcov₀ _ hi
  obtain ⟨c, hc0, hc2⟩ := p1so_conf02 (a := ri) (b := ra) fun e =>
    X.marked_not_nodal i _ hab (by rw [← hri, e, hra]; exact Sym2.mem_mk_left _ _)
  -- the stratum
  obtain ⟨s, hs⟩ : ∃ s, p1NMain s = i := by fin_cases i; exacts [⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
  have hg0 : p1NGhost s 0 ≠ i := by rw [← hs]; fin_cases s <;> decide
  have hg1 : p1NGhost s 1 ≠ i := by rw [← hs]; fin_cases s <;> decide
  have hg01 : p1NGhost s 0 ≠ p1NGhost s 1 := by fin_cases s <;> decide
  obtain ⟨r0, hr0⟩ := hcov _ (hj _ hg0)
  obtain ⟨r1, hr1⟩ := hcov _ (hj _ hg1)
  obtain ⟨rb, hrb⟩ := hcov b rfl
  have hmb : ∀ j, X.marked j ≠ b := fun j e =>
    X.marked_not_nodal j _ hab (by rw [e]; exact Sym2.mem_mk_right _ _)
  obtain ⟨q, hq⟩ := p1so_conf (q := ![r0, r1, rb]) (p1so_inj3
    (fun e => hg01 (X.marked.injective (by rw [← hr0, ← hr1, e])))
    (fun e => hmb _ (by rw [← hr0, e, hrb])) (fun e => hmb _ (by rw [← hr1, e, hrb])))
  have hA : ∀ i, (p1MobAut q).φ (pt i) = ![r0, r1, rb] i := fun i => (p1Mob_eval q i).trans (hq i)
  have hB : ∀ i, (p1MobAut c).φ (pt i) = p1Pt c i := p1Mob_eval c
  obtain ⟨ψ, hψh, hψn, h0, h1⟩ := p1hc_two hn hb hc hg₀ hg₁ (p1MobAut c) (p1MobAut q)
    (by rw [hB, hc2, hra]) (by rw [hA]; exact hrb)
  have hm0 : ψ (X.marked i) = Sum.inl (pt 0) := by rw [← h0, hB, hc0, hri]
  have hm1 : ψ (X.marked (p1NGhost s 0)) = Sum.inr (pt 0) := by
    rw [← h1, hA]; exact congrArg ψ hr0.symm
  have hm2 : ψ (X.marked (p1NGhost s 1)) = Sum.inr (pt 1) := by
    rw [← h1, hA]; exact congrArg ψ hr1.symm
  let f : X.Iso (p1NDom0 s) :=
    { φ := ψ
      holo := hψh
      marked := fun l => by
        subst hs
        change ψ (X.marked l) = markedTwo (p1NLab s l)
        fin_cases s <;> fin_cases l <;> first | exact hm0 | exact hm1 | exact hm2
      nodes := hψn }
  refine ⟨s, hs, f, ?_⟩
  change ψ a = _
  rw [← h0, hB, hc2, hra]

/-- **One node, no marked point on the main component.** -/
theorem p1hc_dom_trip {a b : X.S} (h : P1soShT X x₀ a b) :
    ∃ l κ h, ∃ f : X.Iso (p1TripDom0F l κ h), f.φ a = (Sum.inl (pt 2) : S22) := by
  obtain ⟨hn, ha, hb, hc, hj⟩ := h
  have hab : s(a, b) ∈ X.nodes := by rw [hn]; rfl
  obtain ⟨g₀, hg₀, hcov₀⟩ := p1hc_cov hpar x₀
  obtain ⟨g₁, hg₁, hcov⟩ := p1hc_cov hpar b
  obtain ⟨ra, hra⟩ := hcov₀ _ ha
  obtain ⟨c, hc2⟩ : ∃ c : p1Conf3, p1Pt c 2 = ra := p1cls_exists_conf ra
  have hB2 : (p1MobAut c).φ (pt 2) = ra := (p1Mob_eval c 2).trans hc2
  choose r hr using fun j => hcov _ (hj j)
  obtain ⟨rb, hrb⟩ := hcov b rfl
  have hmb : ∀ j, X.marked j ≠ b := fun j e =>
    X.marked_not_nodal j _ hab (by rw [e]; exact Sym2.mem_mk_right _ _)
  have hrr : ∀ i j, i ≠ j → r i ≠ r j := fun i j hij e =>
    hij (X.marked.injective (by rw [← hr, ← hr, e]))
  have hrrb : ∀ i, r i ≠ rb := fun i e => hmb i (by rw [← hr, e, hrb])
  obtain ⟨A, hA0, hA1, hA2⟩ := p1so_aut_neg (q := ![r 0, r 1, rb])
    (p1so_inj3 (hrr 0 1 (by decide)) (hrrb 0) (hrrb 1))
  -- the fourth point
  set z := A.ψ (r 2) with hz
  have hAz : A.φ z = r 2 := A.right _
  have hzn : z ≠ -pt 2 := fun e => hrr 2 1 (by decide) (by rw [← hAz, e, hA1]; rfl)
  have hz2 : z ≠ pt 2 := fun e => hrrb 2 (by rw [← hAz, e, hA2]; rfl)
  have hz0 : z ≠ pt 0 := fun e => hrr 2 0 (by decide) (by rw [← hAz, e, hA0]; rfl)
  set κ := nodeU_chart z with hκ
  have hzκ : nodeU_chart.symm κ = z := nodeSa_chi_symm_chi hzn
  have hκ0 : κ ≠ 0 := fun e => hz2 (by rw [← hzκ, e, nodeSa_chi_symm_zero])
  have hκ1 : κ ≠ 1 := fun e => hz0 (by rw [← hzκ, e, nodeSa_chi_symm_one])
  have hκp : 0 < ‖κ‖ := norm_pos_iff.2 hκ0
  -- the scale
  set t : ℝ := 1 + ‖κ‖⁻¹ with ht
  have htp : 0 < t := by positivity
  have hln : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos htp]
  have hexp : Real.exp (-2 * Real.pi) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hl0 : (t : ℂ) ≠ 0 := by exact_mod_cast htp.ne'
  have hL : P1TripLam (t : ℂ) κ := by
    refine ⟨hκ0, hκ1, ?_, ?_⟩
    · rw [hln]; have : 0 < ‖κ‖⁻¹ := by positivity
      linarith
    · rw [norm_mul, hln, ht, add_mul, one_mul, inv_mul_cancel₀ hκp.ne']; linarith
  set B := p1MAutComp (p1propScAut (t : ℂ)⁻¹ (inv_ne_zero hl0)) A with hB
  have hBφ : ∀ y, B.φ y = A.φ (sdlJ_scale (t : ℂ)⁻¹ (inv_ne_zero hl0) y) := fun y => rfl
  have hBχ : ∀ w, B.φ (nodeU_chart.symm w) = A.φ (nodeU_chart.symm ((t : ℂ)⁻¹ * w)) := fun w => by
    rw [hBφ, sdlJ_scale_chi]
  have hBt : B.φ (pt 2) = rb := by
    rw [← nodeSa_chi_symm_zero, hBχ, mul_zero, nodeSa_chi_symm_zero, hA2]; rfl
  obtain ⟨ψ, hψh, hψn, h0, h1⟩ := p1hc_two hn hb hc hg₀ hg₁ (p1MobAut c) B
    (by rw [hB2, hra]) (by rw [hBt]; exact hrb)
  have hm0 : ψ (X.marked 0) = Sum.inr (nodeU_chart.symm (t : ℂ)) := by
    rw [← h1, hBχ, inv_mul_cancel₀ hl0, nodeSa_chi_symm_one, hA0]; exact congrArg ψ (hr 0).symm
  have hm1 : ψ (X.marked 1) = Sum.inr (-pt 2) := by
    rw [← h1, hBφ, p1iny_scale_neg, hA1]; exact congrArg ψ (hr 1).symm
  have hm2 : ψ (X.marked 2) = Sum.inr (nodeU_chart.symm ((t : ℂ) * κ)) := by
    rw [← h1, hBχ, ← mul_assoc, inv_mul_cancel₀ hl0, one_mul, hzκ, hAz]
    exact congrArg ψ (hr 2).symm
  let f : X.Iso (p1TripDom0F (t : ℂ) κ hL) :=
    { φ := ψ
      holo := hψh
      marked := fun l => by
        fin_cases l
        exacts [hm0, hm1, hm2]
      nodes := hψn }
  refine ⟨_, _, hL, f, ?_⟩
  change ψ a = _
  rw [← h0, hB2, hra]

/-- **Two nodes: a chain.** -/
theorem p1hc_dom_chain {i : Fin 3} {a b c d : X.S} (h : P1soShC X x₀ i a b c d) :
    ∃ f : X.Iso (chain3Dom (p1cdTau i)), f.φ a = NTSph.comp 2 0 (pt 2) := by
  obtain ⟨hn, ha, hb, hd, hdb, hcb, hbc, hcv, hi, hj⟩ := h
  have hab : s(a, b) ∈ X.nodes := by rw [hn]; exact Or.inl rfl
  have hcd : s(c, d) ∈ X.nodes := by rw [hn]; exact Or.inr rfl
  obtain ⟨g₀, hg₀, hcov₀⟩ := p1hc_cov hpar x₀
  obtain ⟨g₁, hg₁, hcov₁⟩ := p1hc_cov hpar b
  obtain ⟨g₂, hg₂, hcov₂⟩ := p1hc_cov hpar d
  obtain ⟨ra, hra⟩ := hcov₀ _ ha
  obtain ⟨e, he2⟩ : ∃ e : p1Conf3, p1Pt e 2 = ra := p1cls_exists_conf ra
  -- the middle ghost
  obtain ⟨ri, hri⟩ := hcov₁ _ hi
  obtain ⟨rc, hrc⟩ := hcov₁ _ hcb
  obtain ⟨rb, hrb⟩ := hcov₁ b rfl
  obtain ⟨A, hA0, hA1, hA2⟩ := p1so_aut_neg (q := ![ri, rc, rb]) (p1so_inj3
    (fun h => X.marked_not_nodal i _ hcd (by rw [← hri, h, hrc]; exact Sym2.mem_mk_left _ _))
    (fun h => X.marked_not_nodal i _ hab (by rw [← hri, h, hrb]; exact Sym2.mem_mk_right _ _))
    (fun h => hbc (by rw [← hrb, ← hrc, h])))
  -- the end ghost
  set τ := p1cdTau i with hτ
  have hτi : τ i = 2 := p1cdTau_self i
  have hne : ∀ j : Fin 3, j ≠ 2 → τ.symm j ≠ i := fun j hj h => hj (by
    rw [← hτi, ← h, Equiv.apply_symm_apply])
  obtain ⟨r0, hr0⟩ := hcov₂ _ (hj _ (hne 0 (by decide)))
  obtain ⟨r1, hr1⟩ := hcov₂ _ (hj _ (hne 1 (by decide)))
  obtain ⟨rd, hrd⟩ := hcov₂ d rfl
  have hmd : ∀ j, X.marked j ≠ d := fun j e =>
    X.marked_not_nodal j _ hcd (by rw [e]; exact Sym2.mem_mk_right _ _)
  obtain ⟨q, hq⟩ := p1so_conf (q := ![r0, r1, rd]) (p1so_inj3
    (fun e => absurd (τ.symm.injective (X.marked.injective (by rw [← hr0, ← hr1, e])))
      (by decide : (0 : Fin 3) ≠ 1))
    (fun e => hmd _ (by rw [← hr0, e, hrd])) (fun e => hmd _ (by rw [← hr1, e, hrd])))
  have hB : ∀ i, (p1MobAut q).φ (pt i) = ![r0, r1, rd] i := fun i => (p1Mob_eval q i).trans (hq i)
  obtain ⟨ψ, hψh, hψ⟩ := p1so_union (X := X) (k := 2) ![x₀, b, d]
    ![g₀ ∘ (p1MobAut e).φ, g₁ ∘ A.φ, g₂ ∘ (p1MobAut q).φ]
    (fun v => by
      fin_cases v
      · exact hg₀.comp _
      · exact hg₁.comp _
      · exact hg₂.comp _)
    (fun v w h => by
      have h := p1soK_eq'.2 h
      fin_cases v <;> fin_cases w
      · rfl
      · exact absurd h.symm hb
      · exact absurd h.symm hd
      · exact absurd h hb
      · rfl
      · exact absurd h.symm hdb
      · exact absurd h hd
      · exact absurd h hdb
      · rfl)
    (fun y => by
      rcases hcv y with h | h | h
      · exact ⟨0, p1soK_eq.1 h⟩
      · exact ⟨1, p1soK_eq.1 h⟩
      · exact ⟨2, p1soK_eq.1 h⟩)
  have h0 : ∀ z, ψ (g₀ (p1Mob e z)) = NTSph.comp 2 0 z := fun z => hψ 0 z
  have h1 : ∀ z, ψ (g₁ (A.φ z)) = NTSph.comp 2 1 z := fun z => hψ 1 z
  have h2 : ∀ z, ψ (g₂ ((p1MobAut q).φ z)) = NTSph.comp 2 2 z := fun z => hψ 2 z
  have ea : ψ a = NTSph.comp 2 0 (pt 2) := by rw [← h0, p1Mob_eval, he2, hra]
  have eb : ψ b = NTSph.comp 2 1 (pt 2) := by rw [← h1, hA2]; exact congrArg ψ hrb.symm
  have ec : ψ c = NTSph.comp 2 1 (-pt 2) := by rw [← h1, hA1]; exact congrArg ψ hrc.symm
  have ed : ψ d = NTSph.comp 2 2 (pt 2) := by rw [← h2, hB]; exact congrArg ψ hrd.symm
  have em : ∀ j, ψ (X.marked (τ.symm j)) = chain3.X.marked (chain3Lab j) := fun j => by
    fin_cases j
    · change ψ (X.marked (τ.symm 0)) = NTSph.comp 2 2 (pt 0)
      rw [← h2, hB]; exact congrArg ψ hr0.symm
    · change ψ (X.marked (τ.symm 1)) = NTSph.comp 2 2 (pt 1)
      rw [← h2, hB]; exact congrArg ψ hr1.symm
    · change ψ (X.marked (τ.symm 2)) = NTSph.comp 2 1 (pt 0)
      rw [← hτi, Equiv.symm_apply_apply, ← h1, hA0]; exact congrArg ψ hri.symm
  let f : X.Iso (chain3Dom τ) :=
    { φ := ψ
      holo := hψh
      marked := fun l => by
        have := em (τ l)
        rwa [Equiv.symm_apply_apply] at this
      nodes := by
        change _ = chain3.X.nodes
        rw [chain3_nodes, hn, image_pair, Sym2.map_mk, Sym2.map_mk]
        exact congrArg₂ (fun x y : Sym2 (NTSph 2) => ({x, y} : Set (Sym2 (NTSph 2))))
          (congrArg₂ (fun x y : NTSph 2 => s(x, y)) ea eb)
          (congrArg₂ (fun x y : NTSph 2 => s(x, y)) ec ed) }
  exact ⟨f, ea⟩

end Dom

/-! ## 4. The normal forms -/

section NF

variable {k : ℕ} {δ : ℝ} {α : StableMap omS2 3 k δ} (hk : 3 ≤ k) (hδ : 0 < δ)
  (hδ' : δ ≤ 2 * Real.pi) {x₀ : α.dom.S} (H : P1hcMain α x₀)

include hk hδ hδ' H

/-- **Smooth domain**: `α` is isomorphic to a map on `sphere3`. -/
theorem p1hc_form_sm (h : P1soShS α.dom x₀) : P1hcForm .sm α := by
  obtain ⟨f⟩ := p1hc_dom_sm H.par h
  refine p1hc_form_of hk hδ hδ' H .sm f ?_
  exact p1soK_eq.2 (by
    have : PreconnectedSpace S2 := (inferInstance : ConnectedSpace S2).toPreconnectedSpace
    exact (PreconnectedSpace.connectedComponent_eq_univ (X := S2) (pt 2)).symm ▸ mem_univ _)

/-- **One node, the marked point `i` on the main component.** -/
theorem p1hc_form_nod {i : Fin 3} {a b : α.dom.S} (h : P1soShN α.dom x₀ i a b) :
    ∃ s, p1NMain s = i ∧ P1hcForm (.nod s) α := by
  obtain ⟨s, hs, f, hf⟩ := p1hc_dom_nod H.par h
  refine ⟨s, hs, p1hc_form_of hk hδ hδ' H (.nod s) f ?_⟩
  exact ((p1hc_K_iff f x₀ a).2 h.2.1.symm).trans (congrArg _ hf)

/-- **One node, the three marked points on the ghost.** -/
theorem p1hc_form_trip {a b : α.dom.S} (h : P1soShT α.dom x₀ a b) : P1hcForm .trip α := by
  obtain ⟨l, κ, hL, f, hf⟩ := p1hc_dom_trip H.par h
  refine p1hc_form_of hk hδ hδ' H (.trip l κ hL) f ?_
  exact ((p1hc_K_iff f x₀ a).2 h.2.1.symm).trans (congrArg _ hf)

/-- **Two nodes, the marked point `i` on the middle component.** -/
theorem p1hc_form_chain {i : Fin 3} {a b c d : α.dom.S} (h : P1soShC α.dom x₀ i a b c d) :
    P1hcForm (.chain i) α := by
  obtain ⟨f, hf⟩ := p1hc_dom_chain H.par h
  refine p1hc_form_of hk hδ hδ' H (.chain i) f ?_
  exact ((p1hc_K_iff f x₀ a).2 h.2.1.symm).trans (congrArg _ hf)

end NF

section Main

variable {k : ℕ} {δ : ℝ} {α β : StableMap omS2 3 k δ}

/-- The arithmetic genus of a surface whose components are standard spheres. -/
lemma p1hc_genus_par {X : NodalSurface 3} (hpar : ∀ x, ∃ g, P1soPar X x g) :
    X.arithGenus = 1 + X.nodes.ncard - Nat.card (ConnectedComponents X.S) := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  let _ := Fintype.ofFinite (ConnectedComponents X.S)
  have h1 : ∀ C : ConnectedComponents X.S, ((NodalSurface.genusOf (connectedComponent C.out)
      ⟨C.out, mem_connectedComponent⟩ : ℤ) - 1) = -1 := fun C => by
    obtain ⟨g, hg⟩ := hpar C.out
    have := hg.simplyConnected
    rw [p1so_genus_sc]; rfl
  rw [NodalSurface.arithGenus, finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun C _ => h1 C,
    Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
  simp only [nsmul_eq_mul]; ring

/-- The arithmetic genus of two isomorphic surfaces whose components are standard spheres. -/
lemma p1hc_genus_iso {X D : NodalSurface 3} (f : X.Iso D) (hX : ∀ x, ∃ g, P1soPar X x g)
    (hD : ∀ x, ∃ g, P1soPar D x g) : X.arithGenus = D.arithGenus := by
  have hb : Bijective fun C : ConnectedComponents X.S => p1soK D (f.φ (Quotient.out C)) := by
    refine ⟨fun C C' h => ?_, fun C => ?_⟩
    · have := (p1hc_K_iff f _ _).1 h
      rwa [p1soK_out, p1soK_out] at this
    · refine ⟨p1soK X (f.φ.symm (Quotient.out C)), ?_⟩
      refine ((p1hc_K_iff f _ (f.φ.symm (Quotient.out C))).2 (p1soK_out _)).trans ?_
      rw [f.φ.apply_symm_apply, p1soK_out]
  rw [p1hc_genus_par hX, p1hc_genus_par hD, p1so_iso_ncard f, Nat.card_eq_of_bijective _ hb]

/-- The main component of a map on a model domain. -/
lemma P1hcMap.mainOf {t : P1hcTy} {D : NodalSurface 3} {x₀ : D.S} (h : P1hcDom t D x₀)
    (U : P1hcMap D x₀ k δ) : P1hcMain (U.toMap h.stable) x₀ :=
  ⟨U.main, U.ghost, fun x => by
    obtain ⟨g, hg⟩ := p1ua_unif 3 D _ ((p1so_tree D h.genus).2 (p1soK D x))
    exact ⟨g, hg.smooth, hg.inj, hg.range_eq.trans (p1so_out_comp x), hg.dinj, hg.holo⟩⟩

/-- **A stable map has at most one type.** -/
theorem p1hc_form_unique (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) {t t' : P1hcTy}
    (h : P1hcForm t α) (h' : P1hcForm t' α) : t = t' := by
  obtain ⟨D, x₀, hD, U, ⟨F⟩⟩ := h
  obtain ⟨D', x₁, hD', U', ⟨F'⟩⟩ := h'
  have G := F.symm.trans F'
  have h1 := ((U.mainOf hD).of_iso hk hδ hδ' G).main
  exact p1hc_inv_unique (p1hc_inv_iso G.φ ((U'.mainOf hD').unique (by
    rw [h1]; exact p1soA_pos.ne')) hD.inv) hD'.inv

/-- The types are invariant under isomorphisms. -/
lemma P1hcForm.of_iso {t : P1hcTy} (f : α.Iso β) (h : P1hcForm t α) : P1hcForm t β := by
  obtain ⟨D, x₀, hD, U, ⟨F⟩⟩ := h
  exact ⟨D, x₀, hD, U, ⟨f.symm.trans F⟩⟩

/-- **The normal forms**: every stable map of arithmetic genus zero with three marked points and of
the class `[ℙ¹]` is isomorphic to a map on a model domain of exactly one of the eight types. -/
theorem p1hc_nf (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) (hg : α.dom.arithGenus = 0)
    (hcl : P1soClass α.dom α.u) : ∃! t, P1hcForm t α := by
  obtain ⟨x₀, H⟩ := p1hc_main hk hδ hδ' hg hcl
  obtain ⟨t, ht⟩ : ∃ t, P1hcForm t α := by
    rcases H.shape hg with h | ⟨i, a, b, h⟩ | ⟨a, b, h⟩ | ⟨i, a, b, c, d, h⟩
    · exact ⟨_, p1hc_form_sm hk hδ hδ' H h⟩
    · obtain ⟨s, -, h⟩ := p1hc_form_nod hk hδ hδ' H h
      exact ⟨_, h⟩
    · exact ⟨_, p1hc_form_trip hk hδ hδ' H h⟩
    · exact ⟨_, p1hc_form_chain hk hδ hδ' H h⟩
  exact ⟨t, ht, fun t' ht' => p1hc_form_unique hk hδ hδ' ht' ht⟩

/-- **The models are maps of the class `[ℙ¹]`**: the converse of `p1hc_nf`. -/
theorem p1hc_nf_iff (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) :
    (α.dom.arithGenus = 0 ∧ P1soClass α.dom α.u) ↔ ∃ t, P1hcForm t α := by
  refine ⟨fun h => (p1hc_nf hk hδ hδ' h.1 h.2).exists, ?_⟩
  rintro ⟨t, D, x₀, hD, U, ⟨F⟩⟩
  have hM := (U.mainOf hD).of_iso hk hδ hδ' F.symm
  exact ⟨(p1hc_genus_iso F.φ hM.par (U.mainOf hD).par).trans hD.genus,
    p1hc_class_of hM.main hM.ghost⟩

/-- **The elements of the space of all stable maps**: each is the class of a map of exactly one of
the eight types, and all its representatives have this type. -/
theorem p1hc_zfM_nf {ρ : P1zfRho} (z : P1zfM ρ) :
    ∃! t, ∀ α : P1zfMap, p1zfCl ρ α = z → P1hcForm t α.1 := by
  obtain ⟨α, rfl⟩ := p1zfCl_surj z
  obtain ⟨t, ht, hu⟩ := p1hc_nf le_rfl p1hc_zfd.1 p1hc_zfd.2 α.2.1 α.2.2
  refine ⟨t, fun β hβ => ?_, fun t' h => hu t' (h α rfl)⟩
  obtain ⟨f⟩ := p1zfCl_eq.1 hβ
  exact ht.of_iso f.symm

/-- **The cross-ratio of the type `trip`** is determined by the map. -/
theorem p1hc_trip_kappa {l κ l' κ' : ℂ} (h : P1TripLam l κ) (h' : P1TripLam l' κ')
    (U : P1hcMap (p1TripDom0F l κ h) (Sum.inl (pt 2) : S22) k δ)
    (U' : P1hcMap (p1TripDom0F l' κ' h') (Sum.inl (pt 2) : S22) k δ)
    (f : α.Iso (U.toMap (P1hcDom.trip l κ h).stable))
    (f' : α.Iso (U'.toMap (P1hcDom.trip l' κ' h').stable)) : κ = κ' :=
  p1off_coreT0_T0 h h' (f.symm.trans f').φ

end Main

/-! ## 5. The maps on the models as tuples of maps of `S²`, and witnesses -/

section Read

variable {k : ℕ} {δ : ℝ}

/-- On the types `nod s` and `trip` the maps `U = u ∘ inl`, `V = u ∘ inr` agree at `e₂`. -/
lemma p1hc_nod_node {s : Fin 3} {x₀ : (p1NDom0 s).S} (U : P1hcMap (p1NDom0 s) x₀ k δ) :
    U.u (Sum.inl (pt 2) : S22) = U.u (Sum.inr (pt 2) : S22) := U.matching _ _ rfl

lemma p1hc_trip_node {l κ : ℂ} {h : P1TripLam l κ} {x₀ : (p1TripDom0F l κ h).S}
    (U : P1hcMap (p1TripDom0F l κ h) x₀ k δ) :
    U.u (Sum.inl (pt 2) : S22) = U.u (Sum.inr (pt 2) : S22) := U.matching _ _ rfl

/-- On the type `chain m` the maps `U_v = u ∘ comp v`, `v = 0, 1, 2`, satisfy `U₀(e₂) = U₁(e₂)`
and `U₁(−e₂) = U₂(e₂)`. -/
lemma p1hc_chain_node {τ : Equiv.Perm (Fin 3)} {x₀ : (chain3Dom τ).S}
    (U : P1hcMap (chain3Dom τ) x₀ k δ) :
    U.u (NTSph.comp 2 0 (pt 2)) = U.u (NTSph.comp 2 1 (pt 2)) ∧
      U.u (NTSph.comp 2 1 (-pt 2)) = U.u (NTSph.comp 2 2 (pt 2)) := by
  have h : (chain3Dom τ).nodes = _ := chain3_nodes
  exact ⟨U.matching _ _ (by rw [h]; exact Or.inl rfl), U.matching _ _ (by rw [h]; exact Or.inr rfl)⟩

/-- The marked points of `chain3Dom (p1cdTau m)`: the point `m` is `e₀` on the middle sphere, the
others are `e₀` or `e₁` on the end sphere. -/
lemma p1hc_chain_marked (m : Fin 3) :
    (chain3Dom (p1cdTau m)).marked m = NTSph.comp 2 1 (pt 0) ∧
      (chain3Dom (p1cdTau m)).marked ((p1cdTau m).symm 0) = NTSph.comp 2 2 (pt 0) ∧
      (chain3Dom (p1cdTau m)).marked ((p1cdTau m).symm 1) = NTSph.comp 2 2 (pt 1) := by
  have h : ∀ i, (chain3Dom (p1cdTau m)).marked i =
      NTSph.comp 2 (chain3V (chain3Lab (p1cdTau m i))) (pt (chain3Z (chain3Lab (p1cdTau m i)))) :=
    fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h, p1cdTau_self]; rfl
  · rw [h, Equiv.apply_symm_apply]; rfl
  · rw [h, Equiv.apply_symm_apply]; rfl

end Read

/-- A stable map of the class `[ℙ¹]` on a model domain, with positive area on the main sphere, has
the type of the domain. -/
lemma p1hc_form_self {α : StableMap omS2 3 3 p1zfd} (h : α.dom.arithGenus = 0 ∧ P1soClass α.dom α.u)
    {t : P1hcTy} {D : NodalSurface 3} {x₁ : D.S} (hD : P1hcDom t D x₁) (f : α.dom.Iso D)
    (hA : α.dom.area omS2 α.u (f.φ.symm x₁) ≠ 0) : P1hcForm t α := by
  obtain ⟨x₀, H⟩ := p1hc_main le_rfl p1hc_zfd.1 p1hc_zfd.2 h.1 h.2
  refine p1hc_form_of le_rfl p1hc_zfd.1 p1hc_zfd.2 H hD f ?_
  rw [← f.φ.apply_symm_apply x₁]
  exact (p1hc_K_iff f _ _).2 (H.unique hA).symm

/-- **All eight types occur.** -/
theorem p1hc_types (t : P1hcTy) : ∃ α : P1zfMap, P1hcForm t α.1 := by
  have hd : p1zfd < 2 * Real.pi := p1mob8CT.hδ 0
  have key : ∀ α : StableMap omS2 3 3 p1zfd, P1ClsNF α ∨ P1ClsDNF α →
      α.dom.arithGenus = 0 ∧ P1soClass α.dom α.u := fun α h =>
    ⟨(p1so_sol_of_nf h).1.genus, (p1so_sol_of_nf h).1.cls⟩
  rcases t with _ | s | _ | m
  · have h := key _ (Or.inl (Or.inl ⟨_, p1cls_smNF_mob p1Std p1zfd⟩))
    refine ⟨⟨_, h⟩, ?_⟩
    obtain ⟨x₀, H⟩ := p1hc_main le_rfl p1hc_zfd.1 p1hc_zfd.2 h.1 h.2
    refine p1hc_form_sm le_rfl p1hc_zfd.1 p1hc_zfd.2 H ⟨rfl, fun y => ?_⟩
    exact p1soK_eq.2 (by
      have : PreconnectedSpace S2 := (inferInstance : ConnectedSpace S2).toPreconnectedSpace
      exact (PreconnectedSpace.connectedComponent_eq_univ (X := S2) x₀).symm ▸ mem_univ _)
  · have h := key _ (Or.inl (Or.inr ⟨_, _, p1cls_NNF_centre s p1Std p1zfd hd⟩))
    exact ⟨⟨_, h⟩, p1hc_form_self h (.nod s) (NodalSurface.Iso.refl _)
      (p1NCentre_area_pos p1Std (pt 2)).ne'⟩
  · have h := key _ (Or.inr (Or.inl ⟨_, _, _, _, p1cls_TNF_centre p1tco_lam_one_neg_one p1Std hd⟩))
    exact ⟨⟨_, h⟩, p1hc_form_self h (.trip _ _ p1tco_lam_one_neg_one) (NodalSurface.Iso.refl _)
      (p1NCentre_area_pos p1Std (pt 2)).ne'⟩
  · let C := p1gCC p1mob8CC p1mob8CT
    have h := key (p1CCentreF (p1cdTau m) C p1Std)
      (Or.inr (Or.inr ⟨_, _, p1cls_CNF_centre m C p1Std⟩))
    exact ⟨⟨_, h⟩, p1hc_form_self h (.chain m) (NodalSurface.Iso.refl _)
      ((p1co_centre_reg C p1Std).2.main (pt 2)).ne'⟩

end GWMemoir
