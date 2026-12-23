import GWMemoir.G1YD3
import GWMemoir.GwIsoFullUnif
import GWMemoir.Torus4GlobObj

/-!
# Stable maps into `E` and null-homotopic stable maps into `E/Λ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.4 (p. 4), for
the targets `(E, ω₀)` (`flatOmega`) and `(E/Λ, ω₀)` (`torusOmega`).

* `g1ydPush α`: the stable map `π ∘ α.u : S → E/Λ` for a stable map `α` into `E`; the domain and
  the class `(k, d)`, `d ≥ 0`, are kept.
* `g1ydTr α c`: the stable map `α.u + c`.
* `g1ydPush_eq_iff`: `π ∘ α = π ∘ β` iff `β = α + l` for some `l ∈ Λ`.
* **`g1yd_exists_pull`**: every null-homotopic stable map into `E/Λ` is `π ∘ α`;
  `g1ydNull_push`, `g1ydNull_iso`: `π ∘ α` is null-homotopic, and so is every stable map
  isomorphic to it.
* `g1ydPushIso`, `g1ydPushMor`: the functor `π ∘ ·` on isomorphisms; **`g1yd_exists_isoLift`**:
  every isomorphism `π ∘ α → π ∘ β` is `π ∘ f` for an isomorphism `f : α → β + l`, `l ∈ Λ`.
* `g1yd_area_zero`: the area of `π ∘ α` vanishes on every component if `α.u` is `C¹`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)} {m k : ℕ} {d : ℝ}

/-! ## 1. Objects -/

section Obj

lemma g1yd_sobInvHloc_add_const {X : NodalSurface m} {f : X.S → E} {y : X.S}
    (h : SobInvHloc k f y) (c : E) : SobInvHloc k (fun z => f z + c) y := by
  refine ⟨h.1.add continuousAt_const, h.2.mono fun ε hε ℓ => ?_⟩
  refine (sobInvGood_add' (hε ℓ) (sobInvGood_cut_const k (ℓ c))).congr_ae
    (Eventually.of_forall fun p => ?_)
  simp only [sobInv_cut, Function.comp_apply, map_add, mul_add]

lemma g1yd_isClassNear_add_const {X : NodalSurface m} {f : X.S → E} {y : X.S}
    (h : X.IsClassNear (E := E) k d f y) (c : E) :
    X.IsClassNear (E := E) k d (fun z => f z + c) y := by
  obtain ⟨φ, hφ, s₀, hs, hH⟩ := h
  refine ⟨φ, hφ, s₀, fun p hp => ⟨(hs p hp).1, by
    rw [extChartAt_model_space_eq_id]; trivial⟩, fun ℓ => ?_⟩
  have := hH ℓ
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
    add_sub_add_right_eq_sub] at this ⊢
  exact this

lemma g1yd_area_add_const (X : NodalSurface m) (f : X.S → E) (c : E) (x : X.S) :
    X.area (flatOmega L hsq hskew) (fun z => f z + c) x = X.area (flatOmega L hsq hskew) f x := by
  have h : ∀ z, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun z => f z + c) z =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) f z := by
    intro z
    by_cases hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) f z
    · have h1 := (hf.hasMFDerivAt.add
        (hasMFDerivAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E)) c z)).mfderiv
      refine h1.trans ?_
      exact add_zero _
    · rw [mfderiv_zero_of_not_mdifferentiableAt hf, mfderiv_zero_of_not_mdifferentiableAt]
      · rfl
      · intro h'
        refine hf ((h'.sub (mdifferentiableAt_const (c := c))).congr_of_eventuallyEq
          (Eventually.of_forall fun y => ?_))
        exact (add_sub_cancel_right (f y) c).symm
  unfold NodalSurface.area
  congr 1
  funext y
  congr 1
  funext z
  rw [h z]
  rfl

/-- **The stable map `π ∘ α : S → E/Λ`** for a stable map `α` into `E`. -/
def g1ydPush (hd : 0 ≤ d) (α : StableMap (flatOmega L hsq hskew) m k d) :
    StableMap (torusOmega L J₀ hsq hskew) m k d where
  dom := α.dom
  u := torusPi L ∘ α.u
  continuous := (torus_continuous_pi L).comp α.continuous
  nodal p hp x hx := g1yd_isClassNear L α.dom hd α.continuous (α.nodal p hp x hx)
  regular x hx := g1yd_isHlocNear L α.dom
    ((g1yd_flat_isHlocNear_iff α.dom α.continuous x).1 (α.regular x hx))
  matching x y h := congrArg (torusPi L) (α.matching x y h)
  area_nonneg x := by
    rw [g1yd_area_comp L hsq hskew α.dom α.continuous]; exact α.area_nonneg x
  stable x h := by
    rw [g1yd_area_comp L hsq hskew α.dom α.continuous]; exact α.stable x h

/-- **The translate `α + c`** of a stable map into `E`. -/
def g1ydTr (α : StableMap (flatOmega L hsq hskew) m k d) (c : E) :
    StableMap (flatOmega L hsq hskew) m k d where
  dom := α.dom
  u := fun x => α.u x + c
  continuous := α.continuous.add continuous_const
  nodal p hp x hx := g1yd_isClassNear_add_const (α.nodal p hp x hx) c
  regular x hx := (g1yd_flat_isHlocNear_iff α.dom (α.continuous.add continuous_const) x).2
    (g1yd_sobInvHloc_add_const
      ((g1yd_flat_isHlocNear_iff α.dom α.continuous x).1 (α.regular x hx)) c)
  matching x y h := congrArg (· + c) (α.matching x y h)
  area_nonneg x := by rw [g1yd_area_add_const]; exact α.area_nonneg x
  stable x h := by rw [g1yd_area_add_const]; exact α.stable x h

variable (hd : 0 ≤ d) (α β : StableMap (flatOmega L hsq hskew) m k d)

lemma g1ydPush_dom : (g1ydPush hd α).dom = α.dom := rfl

lemma g1ydPush_u : (g1ydPush hd α).u = torusPi L ∘ α.u := rfl

lemma g1ydTr_dom (c : E) : (g1ydTr α c).dom = α.dom := rfl

lemma g1ydTr_u (c : E) (x : α.dom.S) : (g1ydTr α c).u x = α.u x + c := rfl

variable {α β}

/-- A stable map with the domain of `α` and the map `α.u + c` is `α + c`. -/
lemma g1ydTr_eq {c : E} (hdom : α.dom = β.dom) (hu : HEq (fun x => α.u x + c) β.u) :
    g1ydTr α c = β := t4g_stableMap_eq hdom hu

lemma g1ydTr_zero : g1ydTr α 0 = α := g1ydTr_eq rfl (heq_of_eq (funext fun _ => add_zero _))

lemma g1ydTr_tr (c c' : E) : g1ydTr (g1ydTr α c) c' = g1ydTr α (c + c') :=
  t4g_stableMap_eq rfl (heq_of_eq (funext fun _ => add_assoc _ _ _))

/-- `π ∘ (α + l) = π ∘ α` for `l ∈ Λ`. -/
theorem g1ydPush_tr {l : E} (hl : l ∈ L.Λ) : g1ydPush hd (g1ydTr α l) = g1ydPush hd α := by
  refine t4g_stableMap_eq rfl (heq_of_eq (funext fun x => ?_))
  change torusPi L (α.u x + l) = torusPi L (α.u x)
  rw [map_add, (torus_pi_eq_zero_iff L l).2 hl, add_zero]

/-- **`π ∘ α = π ∘ β` iff `β = α + l` with `l ∈ Λ`.** -/
theorem g1ydPush_eq_iff : g1ydPush hd α = g1ydPush hd β ↔ ∃ l ∈ L.Λ, β = g1ydTr α l := by
  constructor
  · intro h
    have hdom : (g1ydPush hd α).dom = (g1ydPush hd β).dom := congrArg StableMap.dom h
    have hu : HEq (torusPi L ∘ α.u) (torusPi L ∘ β.u) := congr_arg_heq StableMap.u h
    obtain ⟨dom, u, hc, hn, hr, hm, ha, hs⟩ := α
    obtain ⟨dom', u', hc', hn', hr', hm', ha', hs'⟩ := β
    obtain rfl : dom = dom' := hdom
    obtain ⟨l, hl, hu'⟩ := g1ydNull_unique (L := L) hc hc' hm hm' (eq_of_heq hu)
    exact ⟨l, hl, t4g_stableMap_eq rfl (heq_of_eq hu')⟩
  · rintro ⟨l, hl, rfl⟩
    exact (g1ydPush_tr hd hl).symm

/-! ## 2. Null-homotopic stable maps -/

variable (α) in
/-- `π ∘ α` is null-homotopic. -/
theorem g1ydNull_push : G1ydNull L (g1ydPush hd α).dom (g1ydPush hd α).u :=
  ⟨α.u, α.continuous, rfl, α.matching⟩

/-- **Every null-homotopic stable map into `E/Λ` is `π ∘ α`** for a stable map `α` into `E`. -/
theorem g1yd_exists_pull (β : StableMap (torusOmega L J₀ hsq hskew) m k d)
    (h : G1ydNull L β.dom β.u) : ∃ α : StableMap (flatOmega L hsq hskew) m k d,
      g1ydPush hd α = β := by
  obtain ⟨dom, u, hc, hn, hr, hm, ha, hs⟩ := β
  have h' : ∃ f : dom.S → E, Continuous f ∧ torusPi L ∘ f = u ∧
      ∀ x y, s(x, y) ∈ dom.nodes → f x = f y := h
  clear h
  obtain ⟨f, hf, rfl, hfm⟩ := h'
  refine ⟨{
    dom := dom
    u := f
    continuous := hf
    nodal := fun p hp x hx => g1yd_isClassNear_lift L dom hd hf (hn p hp x hx)
    regular := fun x hx => gwIsoG_isHlocNear dom (g1yd_sobInvHloc L dom hf (hr x hx))
    matching := hfm
    area_nonneg := fun x => by
      rw [← g1yd_area_comp L hsq hskew dom hf]; exact ha x
    stable := fun x hx => by
      rw [← g1yd_area_comp L hsq hskew dom hf]; exact hs x hx }, rfl⟩

/-- Null-homotopy is a property of the isomorphism class. -/
theorem g1ydNull_iso {α β : StableMap (torusOmega L J₀ hsq hskew) m k d} (f : α.Iso β)
    (h : G1ydNull L α.dom α.u) : G1ydNull L β.dom β.u := by
  have h1 := h.comp (Y := β.dom) (φ := f.φ.φ.symm) f.φ.φ.symm.continuous
    fun x y hxy => g1yd_iso_nodes_symm f.φ hxy
  have e : α.u ∘ f.φ.φ.symm = β.u := funext fun y => by
    have := f.comm (f.φ.φ.symm y)
    rw [Diffeomorph.apply_symm_apply] at this
    exact this.symm
  rwa [e] at h1

theorem g1ydNull_iso_iff {α β : StableMap (torusOmega L J₀ hsq hskew) m k d} (f : α.Iso β) :
    G1ydNull L α.dom α.u ↔ G1ydNull L β.dom β.u := ⟨g1ydNull_iso f, g1ydNull_iso f.symm⟩

/-- **The area of `π ∘ α` vanishes on every component** if `α.u` is `C¹`. -/
theorem g1yd_area_zero (hα : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 α.u) (x : α.dom.S) :
    (g1ydPush hd α).dom.area (torusOmega L J₀ hsq hskew) (g1ydPush hd α).u x = 0 :=
  torus_area_eq_zero L hsq hskew α.dom hα x

/-- The area of `π ∘ α` is that of `α`. -/
theorem g1yd_area_push (x : α.dom.S) :
    (g1ydPush hd α).dom.area (torusOmega L J₀ hsq hskew) (g1ydPush hd α).u x =
      α.dom.area (flatOmega L hsq hskew) α.u x :=
  g1yd_area_comp L hsq hskew α.dom α.continuous x

end Obj

/-! ## 3. Isomorphisms -/

section Iso

variable (hd : 0 ≤ d) {α β γ : StableMap (flatOmega L hsq hskew) m k d}

/-- The isomorphism `π ∘ α → π ∘ β` of an isomorphism `α → β`. -/
def g1ydPushIso (f : α.Iso β) : (g1ydPush hd α).Iso (g1ydPush hd β) :=
  ⟨f.φ, fun x => congrArg (torusPi L) (f.comm x)⟩

/-- The isomorphism `α + c → β + c` of an isomorphism `α → β`. -/
def g1ydTrIso (c : E) (f : α.Iso β) : (g1ydTr α c).Iso (g1ydTr β c) :=
  ⟨f.φ, fun x => congrArg (· + c) (f.comm x)⟩

/-- **`π ∘ ·` on morphisms.** -/
def g1ydPushMor (φ : GWMor (flatOmega L hsq hskew) m k d) :
    GWMor (torusOmega L J₀ hsq hskew) m k d := ⟨_, _, g1ydPushIso hd φ.2.2⟩

/-- **The translate of a morphism.** -/
def g1ydTrMor (c : E) (φ : GWMor (flatOmega L hsq hskew) m k d) :
    GWMor (flatOmega L hsq hskew) m k d := ⟨_, _, g1ydTrIso c φ.2.2⟩

/-- Morphisms between equal stable maps, with the same map of the domains, are equal. -/
lemma g1yd_mor_eq {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
    {om : SymplecticForm E Q} {α β α' β' : StableMap om m k d} (f : α.Iso β) (f' : α'.Iso β')
    (hα : α = α') (hβ : β = β') (hφ : HEq f.φ f'.φ) :
    (⟨α, β, f⟩ : GWMor om m k d) = ⟨α', β', f'⟩ := by
  subst hα hβ
  obtain ⟨φ, hc⟩ := f
  obtain ⟨φ', hc'⟩ := f'
  obtain rfl : φ = φ' := eq_of_heq hφ
  rfl

lemma g1yd_mor_dom {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
    {om : SymplecticForm E Q} {φ φ' : GWMor om m k d} (h : φ = φ') : HEq φ.2.2.φ φ'.2.2.φ := by
  subst h; rfl

theorem g1ydPushMor_tr {l : E} (hl : l ∈ L.Λ) (φ : GWMor (flatOmega L hsq hskew) m k d) :
    g1ydPushMor hd (g1ydTrMor l φ) = g1ydPushMor hd φ :=
  g1yd_mor_eq _ _ (g1ydPush_tr hd hl) (g1ydPush_tr hd hl) HEq.rfl

theorem g1ydPushMor_comp (φ ψ : GWMor (flatOmega L hsq hskew) m k d) (h : φ.1 = ψ.2.1) :
    g1ydPushMor hd (GWMor.comp φ ψ) = GWMor.comp (g1ydPushMor hd φ) (g1ydPushMor hd ψ) := by
  obtain ⟨β, γ, f⟩ := φ
  obtain ⟨α, β', g⟩ := ψ
  obtain rfl : β = β' := h
  rw [GWMor.comp_mk]
  exact (GWMor.comp_mk (g1ydPushIso hd f) (g1ydPushIso hd g)).symm

theorem g1ydPushMor_one (α : StableMap (flatOmega L hsq hskew) m k d) :
    g1ydPushMor hd ⟨α, α, StableMap.Iso.refl α⟩ =
      ⟨g1ydPush hd α, g1ydPush hd α, StableMap.Iso.refl _⟩ := rfl

/-- **`π ∘ ·` is faithful on the morphisms out of one stable map.** -/
theorem g1ydPushMor_inj {φ φ' : GWMor (flatOmega L hsq hskew) m k d} (hs : φ.1 = φ'.1)
    (h : g1ydPushMor hd φ = g1ydPushMor hd φ') : φ = φ' := by
  obtain ⟨α, β, f⟩ := φ
  obtain ⟨α', β', f'⟩ := φ'
  obtain rfl : α = α' := hs
  have hβ : g1ydPush hd β = g1ydPush hd β' := congrArg (fun ψ => ψ.2.1) h
  obtain ⟨l, hl, rfl⟩ := (g1ydPush_eq_iff hd).1 hβ
  have hφ : f.φ = f'.φ := eq_of_heq (g1yd_mor_dom h)
  obtain ⟨x⟩ := α.dom.nonempty
  have h1 : β.u (f.φ.φ x) = α.u x := f.comm x
  have h2 : β.u (f'.φ.φ x) + l = α.u x := f'.comm x
  rw [← hφ] at h2
  obtain rfl : l = 0 := add_eq_left.1 ((congrArg (· + l) h1.symm).trans h2)
  exact g1yd_mor_eq _ _ rfl g1ydTr_zero.symm (heq_of_eq hφ)

/-- **Every isomorphism `π ∘ α → π ∘ β` is `π ∘ f`** for an isomorphism `f : α → β + l` with
the same map of the domains, `l ∈ Λ`. -/
theorem g1yd_exists_isoLift (f : (g1ydPush hd α).Iso (g1ydPush hd β)) :
    ∃ l ∈ L.Λ, ∃ f' : α.Iso (g1ydTr β l), f'.φ = f.φ := by
  set φ : α.dom.Iso β.dom := f.φ
  obtain ⟨l, hl, h⟩ := g1ydNull_unique (L := L) (X := α.dom) (f := fun x => β.u (φ.φ x)) (f' := α.u)
    (β.continuous.comp φ.φ.continuous) α.continuous
    (fun x y hxy => β.matching _ _ (g1yd_iso_nodes φ hxy)) α.matching (funext fun x => f.comm x)
  exact ⟨l, hl, ⟨φ, fun x => (congrFun h x).symm⟩, rfl⟩

/-- The form of `g1yd_exists_isoLift` for morphisms. -/
theorem g1yd_exists_morLift (ψ : GWMor (torusOmega L J₀ hsq hskew) m k d)
    (hα : ψ.1 = g1ydPush hd α) (hβ : ψ.2.1 = g1ydPush hd β) :
    ∃ l ∈ L.Λ, ∃ f' : α.Iso (g1ydTr β l), g1ydPushMor hd ⟨_, _, f'⟩ = ψ := by
  obtain ⟨α', β', f⟩ := ψ
  obtain rfl : α' = _ := hα
  obtain rfl : β' = _ := hβ
  obtain ⟨l, hl, f', hf'⟩ := g1yd_exists_isoLift hd f
  exact ⟨l, hl, f', g1yd_mor_eq _ _ rfl (g1ydPush_tr hd hl) (heq_of_eq hf')⟩

/-- The isomorphisms between `π ∘ α` and `π ∘ β` are finite in number if those between the
domains are. -/
theorem g1yd_iso_finite (h : Finite (α.dom.Iso β.dom)) :
    Finite ((g1ydPush hd α).Iso (g1ydPush hd β)) :=
  Finite.of_injective (β := α.dom.Iso β.dom) (fun f => f.φ) fun _ _ h =>
    StableMap.Iso.ext fun y => congrArg (fun φ : α.dom.Iso β.dom => φ.φ y) h

end Iso

end GWMemoir
