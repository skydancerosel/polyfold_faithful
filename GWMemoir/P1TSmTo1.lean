import GWMemoir.P1NSmTo3
import GWMemoir.P1TripOne
import GWMemoir.P1EvSep

/-!
# The charts at `D₁₂₃` and the smooth chart: the objects they share, the overlap, the chart map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69),
Theorem 3.13 and Lemma 3.17 (pp. 70–74), for Theorem 1.12 (p. 9) with genus `0`, three marked
points and `Q = ℙ¹ = S²`: the overlap of a chart `T` at the stratum `D₁₂₃` (`p1t1Unif`, objects
`p1TripObjNTF (κ₀ + λ) (a, η)`) with the smooth chart `Ψ_sm(p, ξ) = (sphere3, M_p ∘ ex_id(ξ))`
(`p1SmUnif`).

The objects of `T` are read on the ghost-bubble set `O` of `twoSpheres` through `p1toPt`.  Over
`a = 0` their domain `p1TripDom0F` has a nodal pair, so no such object is isomorphic to an object
of the smooth chart (`p1tst_isEmpty_zero`).  Over `a ≠ 0` the domain is the sphere model of `S_a`
with the three marked points `Ψ_a(χ⁻¹(λ)), Ψ_a(-e₂), Ψ_a(χ⁻¹(λκ))` of the ghost
(`p1TripDomSaF`), a point `W_T(a, κ)` of `Conf₃` (`p1tstW`), and the map is the map `u_x` of the
ghost-bubble chart (`p1nstU`).  As for `N_s` (`GWMemoir.P1NSmTo1`), a domain isomorphism with
`sphere3` is `M_{W_T}⁻¹`, and:

* **`p1tst_iso_sph`**: for a stable map on a marked sphere `(S², w)` with map `U`, the
  isomorphisms with `Ψ_sm(p, ξ)` exist iff `M_p ∘ ex_id(ξ) = U ∘ M_W`, `W` the triple `w`;
* **`p1tst_iso_iff`**: `T(x) ≅ Ψ_sm(p, ξ)` iff `a ≠ 0`, `p` is the triple of values of `u_x` at
  the three marked points of the ghost (`p1tstEv`, by `p1es_trip_marked`) and
  `ex_id(ξ) = M_p⁻¹ ∘ u_x ∘ M_{W_T}` (`p1tstNorm`); `p1tst_iso_unique`: at most one `(p, ξ)`.

On a family `t4gCat Ob haut` containing the objects of both charts (`p1tstT`, `p1ssLift`):

* **`p1tst_mem_V_iff`**: the overlap `p1nstV` explicitly; `p1tst_V_ne_zero`;
* **`p1tst_tau_spec`**: the chart map `τ(q) = (p1tstEv, ξ)` with
  `ex_id(ξ) = M_p⁻¹ ∘ u_q ∘ M_{W_T}`;
* `P1TSmScLoc`: the local form `P1nstScLoc` for the pair; **`p1tst_chartTo`**,
  **`p1tst_localTrans`**, **`p1tst_localTrans_inv`** under it;
* `p1tst_haut`, `p1tst_haut_pair`, `p1tst_chartTo_pair`: the family of the two charts satisfies
  `haut` and contains both.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. The three marked points of the glued domain at `D₁₂₃` -/

section Conf

variable {a l κ : ℂ}

lemma p1tst_lab_ne (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ) {i j : Fin 3}
    (hij : i ≠ j) :
    (p1TripDomSaF a l κ ha0 ha h).marked i ≠ (p1TripDomSaF a l κ ha0 ha h).marked j :=
  fun e => hij ((p1TripDomSaF a l κ ha0 ha h).marked.injective e)

/-- **The three marked points of the glued domain at `D₁₂₃`** as a point `W_T(a, κ)` of
`Conf₃(S²)`. -/
def p1tstW (a l κ : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ) : p1Conf3 :=
  ⟨((p1TripDomSaF a l κ ha0 ha h).marked 0, (p1TripDomSaF a l κ ha0 ha h).marked 1,
      (p1TripDomSaF a l κ ha0 ha h).marked 2),
    p1tst_lab_ne ha0 ha h (by decide), p1tst_lab_ne ha0 ha h (by decide),
    p1tst_lab_ne ha0 ha h (by decide)⟩

lemma p1Pt_p1tstW (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ) (i : Fin 3) :
    p1Pt (p1tstW a l κ ha0 ha h) i = (p1TripDomSaF a l κ ha0 ha h).marked i := by
  fin_cases i <;> rfl

/-- The glued domain at `D₁₂₃` is the marked sphere of its three marked points. -/
lemma p1TripDomSaF_eq_sph (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ) :
    p1TripDomSaF a l κ ha0 ha h =
      p1nmSph (fun i => (p1TripDomSaF a l κ ha0 ha h).marked i)
        (p1TripDomSaF a l κ ha0 ha h).marked.injective := rfl

end Conf

/-! ## 2. Isomorphisms of a stable map on a marked sphere with the smooth chart -/

section Sph

variable {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}

/-- **The isomorphisms of a stable map on a marked sphere `(S², w)` with map `U` and an object
`Ψ_sm(p, ξ)` of the smooth chart**: they exist iff `M_p ∘ ex_id(ξ) = U ∘ M_W`, `W` the triple
`w` (the domain isomorphism is `M_W⁻¹`, `p1nst_domIso_apply`). -/
theorem p1tst_iso_sph {d : ℝ} {α : StableMap omS2 3 3 d} {w : Fin 3 → S2} {hw : Injective w}
    (hd : α.dom = p1nmSph w hw) {U : S2 → S2} (hu : HEq α.u U) (W : p1Conf3)
    (hW : ∀ i, p1Pt W i = w i) (p : p1Conf3) (ξ : (p1H0 hAs δs h0s hmonos) 0)
    (hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos) :
    Nonempty (α.Iso (p1SmStableMap hAs δs h0s hmonos p ξ hξ d)) ↔
      ∀ y, p1SmU hAs δs h0s hmonos p ξ y = U (p1Mob W y) := by
  obtain ⟨dom, u, _, _, _, _, _, _⟩ := α
  dsimp only at hd hu
  subst hd
  obtain rfl := eq_of_heq hu
  constructor
  · rintro ⟨f⟩ y
    have e : f.φ.φ (p1Mob W y) = y :=
      (p1nst_domIso_apply (w := w) _ hW f.φ _).trans (p1MobInv_p1Mob _ _)
    have hc := f.comm (p1Mob W y)
    exact (congrArg (p1SmU hAs δs h0s hmonos p ξ) e).symm.trans hc
  · intro hu'
    refine ⟨⟨p1nstDomIso (w := w) _ hW, fun z => ?_⟩⟩
    exact (hu' _).trans (congrArg _ (p1Mob_p1MobInv _ _))

end Sph

/-! ## 3. The objects at `D₁₂₃` and of the smooth chart -/

section Obj

variable {c : p1Conf3} {r : ℝ} {l κ : ℂ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}

/-- The triple `W_T(a, κ)` of the point `x = (a, η)`, `a ≠ 0`. -/
abbrev p1tstWx (h : P1TripLam l κ) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0) :
    p1Conf3 :=
  p1tstW x.1.1 l κ ha0 (p1to_half x) h

/-- The three marked points of the ghost at `D₁₂₃`: `χ⁻¹(λ), -e₂, χ⁻¹(λκ)`. -/
def p1tstGh (l κ : ℂ) (i : Fin 3) : S2 :=
  ![nodeU_chart.symm l, -pt 2, nodeU_chart.symm (l * κ)] i

lemma p1tstGh_lab (l κ : ℂ) (i : Fin 3) :
    p1TripMarked l κ (p1TripLab i) = Sum.inr (p1tstGh l κ i) :=
  p1TripMarked_lab i

variable (hA δ h0 hmono hD) in
/-- **The values at the three marked points of the ghost at `D₁₂₃`**: `M_c ∘ exp_{u₀}(η)` at
`(χ⁻¹(λ), ghost)`, `(-e₂, ghost)`, `(χ⁻¹(λκ), ghost)`. -/
def p1tstEv (l κ : ℂ) (c : p1Conf3) (x : (p1NEuSc hA δ h0 hmono hD) 0) : Fin 3 → S2 :=
  fun i => p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x) (Sum.inr (p1tstGh l κ i))

variable (c β) in
/-- **The normalized map** `M_p⁻¹ ∘ u_x ∘ M_{W_T(a, κ)}`. -/
def p1tstNorm (h : P1TripLam l κ) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0)
    (p : p1Conf3) (y : S2) : S2 :=
  p1MobInv p (p1nstU c β x (p1Mob (p1tstWx h x ha0) y))

variable (h : P1TripLam l κ) (hR : P1NFRad hA δ h0 hmono hD c r)

/-- **Over `a = 0` an object at `D₁₂₃` is isomorphic to no stable map without nodal pairs.** -/
theorem p1tst_isEmpty_zero (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 = 0)
    {α : StableMap omS2 3 3 (δ 0)} (hα : α.dom.nodes = ∅) :
    IsEmpty ((p1TripObjF h hR x).Iso α) := by
  refine ⟨fun f => ?_⟩
  have hn := f.φ.nodes
  rw [hα] at hn
  have hne : (p1TripObjF h hR x).dom.nodes.Nonempty := by
    rw [p1TripObjF_dom_zero h hR x ha0]
    exact ⟨_, mem_singleton _⟩
  exact (hne.image _).ne_empty hn

/-- **The isomorphisms `T(x) → Ψ_sm(p, ξ)` over `a ≠ 0`**: they exist iff
`M_p ∘ ex_id(ξ) = u_x ∘ M_{W_T}`. -/
theorem p1tst_iso_iff_ne (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0)
    (p : p1Conf3) (ξ : (p1H0 hAs δs h0s hmonos) 0) (hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos) :
    Nonempty ((p1TripObjF h hR x).Iso (p1SmStableMap hAs δs h0s hmonos p ξ hξ (δ 0))) ↔
      ∀ y, p1SmU hAs δs h0s hmonos p ξ y = p1nstU c β x (p1Mob (p1tstWx h x ha0) y) :=
  p1tst_iso_sph ((p1TripObjF_dom_ne h hR x ha0).trans (p1TripDomSaF_eq_sph _ _ h))
    (p1TripObj_ne_dom_u h hR x ha0).2 _ (p1Pt_p1tstW ha0 (p1to_half x) h) p ξ hξ

/-- **The values of the object at its three marked points** are `p1tstEv`, for `a = 0` and for
`a ≠ 0` (`p1es_trip_marked`). -/
theorem p1tst_obj_ev (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (i : Fin 3) :
    (p1TripObjF h hR x).u ((p1TripObjF h hR x).dom.marked i) =
      p1tstEv hA δ h0 hmono hD l κ c x.1.2 i :=
  p1es_trip_marked h hR x (p1tstGh_lab l κ i)

/-- **An isomorphism `T(x) → Ψ_sm(p, ξ)` forces `p` to be the triple of values.** -/
theorem p1tst_iso_ev (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (p : p1Conf3)
    (ξ : (p1H0 hAs δs h0s hmonos) 0) (hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos)
    (f : (p1TripObjF h hR x).Iso (p1SmStableMap hAs δs h0s hmonos p ξ hξ (δ 0))) (i : Fin 3) :
    p1Pt p i = p1tstEv hA δ h0 hmono hD l κ c x.1.2 i := by
  have e := p1nst_iso_marked f i
  rw [p1tst_obj_ev h hR x i] at e
  rw [← e]
  exact (p1SmU_eval hAs δs h0s hmonos p ξ i).symm

/-- **An isomorphism `T(x) → Ψ_sm(p, ξ)` forces `ex_id(ξ) = M_p⁻¹ ∘ u_x ∘ M_{W_T}`.** -/
theorem p1tst_iso_ex (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0)
    (p : p1Conf3) (ξ : (p1H0 hAs δs h0s hmonos) 0) (hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos)
    (f : (p1TripObjF h hR x).Iso (p1SmStableMap hAs δs h0s hmonos p ξ hξ (δ 0))) (y : S2) :
    p1SmEx (p1H0Sec hAs δs h0s hmonos ξ.1) y = p1tstNorm c β h x ha0 p y := by
  have hu := (p1tst_iso_iff_ne h hR x ha0 p ξ hξ).1 ⟨f⟩ y
  rw [p1tstNorm, ← hu]
  exact (p1MobInv_p1Mob p _).symm

/-- **The isomorphisms `T(x) → Ψ_sm(p, ξ)`**: they exist iff `a ≠ 0`, `p` is the triple of
values at the three marked points of the ghost, and `ex_id(ξ) = M_p⁻¹ ∘ u_x ∘ M_{W_T}`. -/
theorem p1tst_iso_iff (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (p : p1Conf3)
    (ξ : (p1H0 hAs δs h0s hmonos) 0) (hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos) :
    Nonempty ((p1TripObjF h hR x).Iso (p1SmStableMap hAs δs h0s hmonos p ξ hξ (δ 0))) ↔
      ∃ ha0 : x.1.1 ≠ 0, (∀ i, p1Pt p i = p1tstEv hA δ h0 hmono hD l κ c x.1.2 i) ∧
        ∀ y, p1SmEx (p1H0Sec hAs δs h0s hmonos ξ.1) y = p1tstNorm c β h x ha0 p y := by
  constructor
  · rintro ⟨f⟩
    have ha0 : x.1.1 ≠ 0 := fun ha0 =>
      (p1tst_isEmpty_zero h hR x ha0 (p1nst_sm_nodes p ξ hξ (δ 0))).false f
    exact ⟨ha0, p1tst_iso_ev h hR x p ξ hξ f, p1tst_iso_ex h hR x ha0 p ξ hξ f⟩
  · rintro ⟨ha0, -, hex⟩
    refine (p1tst_iso_iff_ne h hR x ha0 p ξ hξ).2 fun y => ?_
    change p1Mob p (p1SmEx (p1H0Sec hAs δs h0s hmonos ξ.1) y) = _
    rw [hex, p1tstNorm, p1Mob_p1MobInv]

/-- **The converse in the form used for the chart map.** -/
theorem p1tst_iso_of_norm (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0)
    (p : p1Conf3) (ξ : (p1H0 hAs δs h0s hmonos) 0) (hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos)
    (hex : ∀ y, p1SmEx (p1H0Sec hAs δs h0s hmonos ξ.1) y = p1tstNorm c β h x ha0 p y) :
    Nonempty ((p1TripObjF h hR x).Iso (p1SmStableMap hAs δs h0s hmonos p ξ hξ (δ 0))) := by
  refine (p1tst_iso_iff_ne h hR x ha0 p ξ hξ).2 fun y => ?_
  change p1Mob p (p1SmEx (p1H0Sec hAs δs h0s hmonos ξ.1) y) = _
  rw [hex, p1tstNorm, p1Mob_p1MobInv]

/-- **An object at `D₁₂₃` is isomorphic to at most one object of the smooth chart.** -/
theorem p1tst_iso_unique (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) {p p' : p1Conf3}
    {ξ ξ' : (p1H0 hAs δs h0s hmonos) 0} {hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos}
    {hξ' : ‖ξ'‖ < p1SmRad hAs δs h0s hmonos}
    (f : (p1TripObjF h hR x).Iso (p1SmStableMap hAs δs h0s hmonos p ξ hξ (δ 0)))
    (f' : (p1TripObjF h hR x).Iso (p1SmStableMap hAs δs h0s hmonos p' ξ' hξ' (δ 0))) :
    p = p' ∧ ξ = ξ' :=
  p1ss_iso_iff.1 ⟨f.symm.trans f'⟩

end Obj

/-! ## 4. The chart at `D₁₂₃` and the smooth chart on one family -/

section Pair

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {l : ℂ} {Λ₀ : Set ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) {κ₀ : ℂ} {c : p1Conf3} {r ρ : ℝ}
  (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r)
  (hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r)
  (hE : P1TripObjE0 C) (h1 : ∀ j, (ntA2 C).s0 j = 1) (hΛo : IsOpen Λ₀) (hκ : κ₀ ∈ Λ₀)
  (hρ : 0 < ρ)
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hT : p1t1Ob C hle hβ hΛ κ₀ ρ hR ⊆ ⋃ i, Ob i)
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

/-- **The chart `T` at `D₁₂₃` on the family `t4gCat Ob haut`** (`t4gLiftU`). -/
abbrev p1tstT : (t4gCat Ob haut).Uniformizer :=
  t4gLiftU (hfin' := t4gOb_finite Ob haut) hT (p1t1Unif C hle hβ hΛ hR hS hE h1 hΛo hκ hρ)

instance p1tstT_subsingleton :
    Subsingleton (p1tstT C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT (haut := haut)).G :=
  inferInstanceAs (Subsingleton PUnit)

instance p1tstT_nonempty :
    Nonempty (p1tstT C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT (haut := haut)).O :=
  ⟨ULift.up (p1t1O0 C hβ hκ hR.pos hρ)⟩

local notation "ΦT" => p1tstT C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

variable {C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT}

/-- The point `(a, η)` of the ghost-bubble set `O` of `twoSpheres` of a point of `T`. -/
abbrev p1tstX (q : (ΦT).O) :
    p1NO (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
      (p1nb_sigDisc C) C.hδ0 hβ r :=
  p1toPt C hle hβ (p1tuPt (p1t1In q.down)) (p1tuPt_lt (p1t1In q.down))

/-- The cross-ratio `κ = κ₀ + λ` of a point of `T`. -/
abbrev p1tstK (q : (ΦT).O) : ℂ := κ₀ + q.down.1.1.1

lemma p1tstK_lam (q : (ΦT).O) : P1TripLam l (p1tstK (κ₀ := κ₀) q) :=
  p1tuLam hΛ (p1t1In q.down)

lemma p1tstT_obj (q : (ΦT).O) :
    ((ΦT).obj q).1 = p1TripObjF (p1tstK_lam q) hR (p1tstX q) := rfl

/-- **The overlap of `T` with the smooth chart**: `q = (λ, a, η)` lies in it iff `a ≠ 0` and
there are `p ∈ Conf₃`, `ξ ∈ H₀` with `‖ξ‖ < r'` such that `p` is the triple of values at the
three marked points of the ghost and `ex_id(ξ) = M_p⁻¹ ∘ u_q ∘ M_{W_T(a, κ)}`. -/
theorem p1tst_mem_V_iff (q : (ΦT).O) :
    q ∈ p1nstV ΦT Φs ↔ ∃ ha0 : (p1tstX q).1.1 ≠ 0, ∃ (p : p1Conf3)
      (ξ : (p1H0 hAs δs h0s hmonos) 0), ‖ξ‖ < r' ∧
        (∀ i, p1Pt p i = p1tstEv (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) l
          (p1tstK q) c (p1tstX q).1.2 i) ∧
        ∀ y, p1SmEx (p1H0Sec hAs δs h0s hmonos ξ.1) y =
          p1tstNorm c β (p1tstK_lam q) (p1tstX q) ha0 p y := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨ha0, hev, hex⟩ := (p1tst_iso_iff (p1tstK_lam q) hR (p1tstX q) z.1
      (p1ssXi hAs δs h0s hmonos z) (p1SmB_lt hAs δs h0s hmonos hrR' z.2.down)).1 hz
    exact ⟨ha0, z.1, p1ssXi hAs δs h0s hmonos z, p1ss_xi_lt z, hev, hex⟩
  · rintro ⟨ha0, p, ξ, hξ, hev, hex⟩
    exact ⟨(p, ULift.up ⟨ξ, mem_ball_zero_iff.2 hξ⟩), (p1tst_iso_iff (p1tstK_lam q) hR
      (p1tstX q) p ξ (p1SmB_lt hAs δs h0s hmonos hrR' ⟨ξ, mem_ball_zero_iff.2 hξ⟩)).2
        ⟨ha0, hev, hex⟩⟩

/-- **The overlap lies over `a ≠ 0`.** -/
theorem p1tst_V_ne_zero {q : (ΦT).O} (hq : q ∈ p1nstV ΦT Φs) : (p1tstX q).1.1 ≠ 0 :=
  ((p1tst_mem_V_iff hr' hrR' h₂ q).1 hq).1

/-- **The chart map on the overlap**: `τ(q) = (p, ξ)` with `p` the triple of values at the
three marked points of the ghost and `ex_id(ξ) = M_p⁻¹ ∘ u_q ∘ M_{W_T(a, κ)}`. -/
theorem p1tst_tau_spec {q : (ΦT).O} (hq : q ∈ p1nstV ΦT Φs) :
    ∃ ha0 : (p1tstX q).1.1 ≠ 0,
      (∀ i, p1Pt (p1nstTau ΦT Φs q).1 i = p1tstEv (p1nb_isStdNeck C) C.δ C.h0 C.hmono
        (p1nb_dense C) l (p1tstK q) c (p1tstX q).1.2 i) ∧
      ∀ y, p1SmEx (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau ΦT Φs q)).1) y =
        p1tstNorm c β (p1tstK_lam q) (p1tstX q) ha0 (p1nstTau ΦT Φs q).1 y := by
  have hz := p1nstTau_iso hq
  set z := p1nstTau (ΦT) (Φs) q
  exact (p1tst_iso_iff (p1tstK_lam q) hR (p1tstX q) z.1 (p1ssXi hAs δs h0s hmonos z)
    (p1SmB_lt hAs δs h0s hmonos hrR' z.2.down)).1 hz

/-- **`τ` is determined by the identification of objects.** -/
theorem p1tst_tau_eq {q : (ΦT).O} {z : (Φs).O}
    (f : StableMap.Iso ((ΦT).obj q).1 ((Φs).obj z).1) : z = p1nstTau ΦT Φs q :=
  p1nstTau_eq_of_iso f

/-- **The `Conf₃` component of `τ` on the overlap** is the triple of values. -/
theorem p1tst_tau_fst {q : (ΦT).O} (hq : q ∈ p1nstV ΦT Φs) :
    p1Pt (p1nstTau ΦT Φs q).1 = p1tstEv (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) l
      (p1tstK q) c (p1tstX q).1.2 :=
  funext (p1tst_tau_spec hr' hrR' h₂ hq).2.1

/-- **The section part of `τ`, pointwise**: `y ↦ ex_y⁻¹(M_p⁻¹ u_q M_{W_T}(y))`. -/
theorem p1tst_tau_xi_apply {q : (ΦT).O} (hq : q ∈ p1nstV ΦT Φs) :
    ∃ ha0 : (p1tstX q).1.1 ≠ 0, ∀ y : S2,
      p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau ΦT Φs q)).1 y =
        ncM_exInv y (p1tstNorm c β (p1tstK_lam q) (p1tstX q) ha0 (p1nstTau ΦT Φs q).1 y) := by
  obtain ⟨ha0, -, hex⟩ := p1tst_tau_spec hr' hrR' h₂ hq
  exact ⟨ha0, fun y => (ncM_exInv_ex y _).symm.trans (congrArg (ncM_exInv y) (hex y))⟩

/-- **On the overlap the normalized map moves no point to the closed hemisphere opposite to
it.** -/
theorem p1tst_norm_hemi {q : (ΦT).O} (hq : q ∈ p1nstV ΦT Φs) :
    ∃ ha0 : (p1tstX q).1.1 ≠ 0, ∀ y : S2,
      p1tstNorm c β (p1tstK_lam q) (p1tstX q) ha0 (p1nstTau ΦT Φs q).1 y ∈ ncM_hemi y := by
  obtain ⟨ha0, -, hex⟩ := p1tst_tau_spec hr' hrR' h₂ hq
  exact ⟨ha0, fun y => hex y ▸ ncM_ex_mem_hemi y _⟩

variable (C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT) in
/-- **The analytic part of the transition `T → Ψ_sm`** (Lemma 3.17 with Theorem 2.55 on the
region `a ≠ 0`): near every point of the overlap, `τ` is an sc-diffeomorphism of a
neighbourhood onto its image. -/
def P1TSmScLoc : Prop := P1nstScLoc ΦT Φs

/-- **The chart map `T → Ψ_sm` on the overlap** (`T4gChartTo`), from `P1TSmScLoc`. -/
theorem p1tst_chartTo
    (H : P1TSmScLoc C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT hr' hrR' h₂ (haut := haut)) :
    ∃ g, T4gChartTo ΦT Φs (p1nstV ΦT Φs) (p1nstTau ΦT Φs) g :=
  p1nst_chartTo_of_loc H

/-- **The local transition property of `(T, Ψ_sm)`** (Theorem 3.13 for the pair). -/
theorem p1tst_localTrans
    (H : P1TSmScLoc C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT hr' hrR' h₂ (haut := haut)) :
    T4gLocalTrans Ob haut ΦT Φs :=
  p1nst_localTrans_of_loc H

/-- **The local transition property of `(Ψ_sm, T)`.** -/
theorem p1tst_localTrans_inv
    (H : P1TSmScLoc C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT hr' hrR' h₂ (haut := haut)) :
    T4gLocalTrans Ob haut Φs ΦT :=
  p1nst_localTrans_inv_of_loc H

end Pair

/-! ## 5. The family of the two charts -/

section Haut

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {l : ℂ} {Λ₀ : Set ℂ} (hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}) (κ₀ : ℂ) {c : p1Conf3} {r : ℝ}
  (ρ : ℝ)
  (hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r)
  (hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r)
  (hE : P1TripObjE0 C)
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {r' : ℝ} (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)

include hS hE in
/-- **Every object of the chart at `D₁₂₃` has only the identity as automorphism**
(`p1tripNT_autF`). -/
theorem p1tst_haut :
    ∀ α ∈ p1t1Ob C hle hβ hΛ κ₀ ρ hR, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := by
  rintro _ ⟨z, rfl⟩ g
  exact p1tripNT_autF C hle hR hS hE (p1tuLam hΛ (p1t1In z.down)) (p1tuPt (p1t1In z.down))
    (p1tuPt_lt (p1t1In z.down)) g

/-- **The family of the two charts** `T` (`true`) and `Ψ_sm` (`false`). -/
def p1tstOb (b : Bool) : Set (StableMap omS2 3 3 (C.δ 0)) :=
  cond b (p1t1Ob C hle hβ hΛ κ₀ ρ hR) (p1SmOb hAs δs h0s hmonos hrR' (C.δ 0))

include hS hE in
/-- **The hypothesis `haut` holds for the family of the two charts.** -/
theorem p1tst_haut_pair :
    ∀ α ∈ ⋃ b, p1tstOb C hle hβ hΛ κ₀ ρ hR hrR' b,
      ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := by
  intro α hα g
  obtain ⟨b, hb⟩ := mem_iUnion.1 hα
  cases b
  · exact p1ss_haut hAs δs h0s hmonos hrR' (C.δ 0) α hb g
  · exact p1tst_haut C hle hβ hΛ κ₀ ρ hR hS hE α hb g

lemma p1tstOb_sub_true :
    p1t1Ob C hle hβ hΛ κ₀ ρ hR ⊆ ⋃ b, p1tstOb C hle hβ hΛ κ₀ ρ hR hrR' b :=
  subset_iUnion (p1tstOb C hle hβ hΛ κ₀ ρ hR hrR') true

lemma p1tstOb_sub_false :
    p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ b, p1tstOb C hle hβ hΛ κ₀ ρ hR hrR' b :=
  subset_iUnion (p1tstOb C hle hβ hΛ κ₀ ρ hR hrR') false

/-- **The hypotheses of `p1tst_chartTo` other than `P1TSmScLoc` are satisfiable**: on the family
of the two charts (`p1tstOb`, with `haut` from `p1tst_haut_pair`), `P1TSmScLoc` gives the chart
map. -/
theorem p1tst_chartTo_pair (h1 : ∀ j, (ntA2 C).s0 j = 1) (hΛo : IsOpen Λ₀) (hκ : κ₀ ∈ Λ₀)
    (hρ : 0 < ρ) (hr' : 0 < r')
    (H : P1TSmScLoc C hle hβ hΛ hR hS hE h1 hΛo hκ hρ
      (p1tstOb_sub_true C hle hβ hΛ κ₀ ρ hR hrR') hr' hrR'
      (p1tstOb_sub_false C hle hβ hΛ κ₀ ρ hR hrR')
      (haut := p1tst_haut_pair C hle hβ hΛ κ₀ ρ hR hS hE hrR')) :
    let hu := p1tst_haut_pair C hle hβ hΛ κ₀ ρ hR hS hE hrR'
    let ΦT := p1tstT C hle hβ hΛ hR hS hE h1 hΛo hκ hρ
      (p1tstOb_sub_true C hle hβ hΛ κ₀ ρ hR hrR') (haut := hu)
    let Φs := p1ssLift (δ := δs) hr' hrR' (p1tstOb_sub_false C hle hβ hΛ κ₀ ρ hR hrR')
      (haut := hu)
    ∃ g, T4gChartTo ΦT Φs (p1nstV ΦT Φs) (p1nstTau ΦT Φs) g :=
  p1tst_chartTo hr' hrR' _ H

end Haut

end GWMemoir
