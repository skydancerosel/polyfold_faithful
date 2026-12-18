import GWMemoir.P1TSmTo1
import GWMemoir.P1CornerEv

/-!
# The corner charts and the smooth chart: the objects they share, the overlap, the chart map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69),
Theorem 3.13 and Lemma 3.17 (pp. 70–74), for Theorem 1.12 (p. 9) with genus `0`, three marked
points and `Q = ℙ¹ = S²`: the overlap of a corner chart `C` (`p1CornerUnif`, on the chain
`chain3` of a main sphere `A` and two ghosts `B`, `C`, with the gluing parameters `(a₁, a₂)`,
objects `p1CObjF hR hβ q τ`) with the smooth chart `Ψ_sm(p, ξ) = (sphere3, M_p ∘ ex_id(ξ))`
(`p1SmUnif`).

Over `a₁ = 0` or `a₂ = 0` the domain of a corner object has a nodal pair, so no such object is
isomorphic to an object of the smooth chart (`p1cst_isEmpty_zero`).  Over `a₁, a₂ ≠ 0` the
domain is the sphere with the three marked points `χ⁻¹(V(lab(τ l)))`,
`V = (1/c₁, i/c₁, 1, c₂, -i c₂)`, `cᵢ = c(aᵢ)` (`p1CDom11F`), a point `W_C(a₁, a₂)` of `Conf₃`
(`p1cstW`), and the map is the glued map `u_q = M_κ ∘ ⊕_{a₂}(⊕_{a₁}(…))` (`p1cstU`, `p1CMap11`).
As for the charts at `D₁₂₃` (`GWMemoir.P1TSmTo1`), a domain isomorphism with `sphere3` is
`M_{W_C}⁻¹`, and:

* **`p1cst_iso_iff`**: `C(q) ≅ Ψ_sm(p, ξ)` iff `a₁, a₂ ≠ 0`, `p` is the triple of values of the
  corner object at its marked points (`p1cEv`, `p1cEv_marked`) and
  `ex_id(ξ) = M_p⁻¹ ∘ u_q ∘ M_{W_C}` (`p1cstNorm`); **`p1cst_iso_unique`**: at most one
  `(p, ξ)`.

On a family `t4gCat Ob haut` containing the objects of both charts (`p1cstT`, `p1ssLift`):

* **`p1cst_mem_V_iff`**: the overlap `p1nstV` explicitly; `p1cst_V_ne_zero`;
* **`p1cst_tau_spec`**: the chart map `τ_C(q) = (p1cEv q, ξ)` with
  `ex_id(ξ) = M_p⁻¹ ∘ u_q ∘ M_{W_C}`; `p1cst_tau_fst`, `p1cst_tau_xi_apply`, `p1cst_norm_hemi`;
* `P1CSmScLoc`: the local form `P1nstScLoc` for the pair; **`p1cst_chartTo`**,
  **`p1cst_localTrans`**, **`p1cst_localTrans_inv`** under it;
* `p1cst_haut`, `p1cst_haut_pair`, `p1cst_chartTo_pair`: the family of the two charts satisfies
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

/-! ## 1. The three marked points of the glued sphere of type `11` -/

section Conf

variable (τ : Equiv.Perm (Fin 3)) {c₁ c₂ : ℂ} (h₁ : P1cdPar c₁) (h₂ : P1cdPar c₂)

include h₁ h₂ in
lemma p1cst_lab_ne {i j : Fin 3} (hij : i ≠ j) :
    p1cdW c₁ c₂ (p1cdLab τ i) ≠ p1cdW c₁ c₂ (p1cdLab τ j) :=
  fun e => hij (((p1cdW_injective h₁ h₂).comp (p1cdLab τ).injective) e)

/-- **The three marked points of the glued sphere of type `11`** over the constants `(c₁, c₂)`,
`χ⁻¹(V(lab(τ l)))`, as a point of `Conf₃(S²)`. -/
def p1cstWc : p1Conf3 :=
  ⟨(p1cdW c₁ c₂ (p1cdLab τ 0), p1cdW c₁ c₂ (p1cdLab τ 1), p1cdW c₁ c₂ (p1cdLab τ 2)),
    p1cst_lab_ne τ h₁ h₂ (by decide), p1cst_lab_ne τ h₁ h₂ (by decide),
    p1cst_lab_ne τ h₁ h₂ (by decide)⟩

lemma p1Pt_p1cstWc (i : Fin 3) : p1Pt (p1cstWc τ h₁ h₂) i = p1cdW c₁ c₂ (p1cdLab τ i) := by
  fin_cases i <;> rfl

/-- **The point `W_C(a₁, a₂)` of `Conf₃`**: the marked points of the forgetful domain of
type `11`. -/
abbrev p1cstW {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0)
    (ha₂ : ‖a₂‖ < 1 / 2) : p1Conf3 :=
  p1cstWc τ (p1cdPar_c ha0₁ ha₁) (p1cdPar_c ha0₂ ha₂)

lemma p1Pt_p1cstW {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0)
    (ha₂ : ‖a₂‖ < 1 / 2) (i : Fin 3) :
    p1Pt (p1cstW τ ha0₁ ha₁ ha0₂ ha₂) i =
      (p1CDom11F τ a₁ a₂ ha0₁ ha₁ ha0₂ ha₂).marked i :=
  p1Pt_p1cstWc τ _ _ i

/-- **The forgetful domain of type `11` is the marked sphere of its three marked points.** -/
lemma p1CDom11F_eq_sph {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0)
    (ha₂ : ‖a₂‖ < 1 / 2) :
    p1CDom11F τ a₁ a₂ ha0₁ ha₁ ha0₂ ha₂ =
      p1nmSph (p1cdW (nodeSa_c a₁) (nodeSa_c a₂) ∘ p1cdLab τ)
        ((p1cdW_injective (p1cdPar_c ha0₁ ha₁) (p1cdPar_c ha0₂ ha₂)).comp
          (p1cdLab τ).injective) := rfl

end Conf

/-! ## 2. The objects of the corner chart and of the smooth chart -/

section Obj

variable {C : NTChart chain3 ntCentre3} {κ : p1Conf3} {r : ℝ} (hR : P1coRad C κ r)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (τ : Equiv.Perm (Fin 3))
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}

variable (C κ β) in
/-- **The glued map of type `11` of a point `q = ((a₁, a₂), x)`**:
`u_q = M_κ ∘ ⊕_{a₂}(⊕_{a₁}(exp(η_x)))` on the sphere (`p1CMap11`). -/
def p1cstU (q : (parDom (ℂ × ℂ) (ntEuSc C)) 0) : S2 → S2 :=
  p1CMap11 C.L κ β q.1.1 q.1.2 (ntocEta C q.2)

/-- The triple `W_C(a₁, a₂)` of a point `q` with `a₁, a₂ ≠ 0`. -/
abbrev p1cstWq (q : p1coO C r) (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0) : p1Conf3 :=
  p1cstW τ h₁ (p1co_half₁ q) h₂ (p1co_half₂ q)

variable (C κ β) in
/-- **The normalized map** `M_p⁻¹ ∘ u_q ∘ M_{W_C(a₁, a₂)}`. -/
def p1cstNorm (q : p1coO C r) (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0) (p : p1Conf3) (y : S2) :
    S2 :=
  p1MobInv p (p1cstU C κ β q.1 (p1Mob (p1cstWq τ q h₁ h₂) y))

/-- **The domain of a corner object over `a₁ = 0` or `a₂ = 0` has a nodal pair.** -/
theorem p1cst_nodes_nonempty (q : p1coO C r) (h : q.1.1.1 = 0 ∨ q.1.1.2 = 0) :
    (p1CObjF hR hβ q τ).dom.nodes.Nonempty := by
  by_cases h₁ : q.1.1.1 = 0
  · by_cases h₂ : q.1.1.2 = 0
    · rw [p1CObjF_dom_00 hR hβ q τ h₁ h₂]
      exact ⟨_, p1cd00_node0⟩
    · rw [p1CObjF_dom_01 hR hβ q τ h₁ h₂]
      exact ⟨_, mem_singleton _⟩
  · have h₂ : q.1.1.2 = 0 := h.resolve_left h₁
    rw [p1CObjF_dom_10 hR hβ q τ h₁ h₂]
    exact ⟨_, mem_singleton _⟩

/-- **Over `a₁ = 0` or `a₂ = 0` a corner object is isomorphic to no stable map without nodal
pairs.** -/
theorem p1cst_isEmpty_zero (q : p1coO C r) (h : q.1.1.1 = 0 ∨ q.1.1.2 = 0)
    {α : StableMap omS2 3 3 (C.δ 0)} (hα : α.dom.nodes = ∅) :
    IsEmpty ((p1CObjF hR hβ q τ).Iso α) := by
  refine ⟨fun f => ?_⟩
  have hn := f.φ.nodes
  rw [hα] at hn
  exact ((p1cst_nodes_nonempty hR hβ τ q h).image _).ne_empty hn

/-- **Over `a₁, a₂ ≠ 0` the corner object is the forgetful object of type `11`.** -/
theorem p1cst_objF_11 (q : p1coO C r) (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0) :
    p1CObjF hR hβ q τ = p1CObj11F (hR.adm _ (p1co_lt q)) hβ κ τ h₁ (p1co_half₁ q) h₂
      (p1co_half₂ q) := by
  unfold p1CObjF p1CObj11F
  congr 1
  exact p1CObj_of_11 hR hβ q h₁ h₂

/-- **The corner object over `a₁, a₂ ≠ 0`**: domain the marked sphere of `W_C(a₁, a₂)`, map
`u_q`. -/
lemma p1cst_obj_ne (q : p1coO C r) (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0) :
    (p1CObjF hR hβ q τ).dom = p1nmSph (p1cdW (nodeSa_c q.1.1.1) (nodeSa_c q.1.1.2) ∘ p1cdLab τ)
        ((p1cdW_injective (p1cdPar_c h₁ (p1co_half₁ q)) (p1cdPar_c h₂ (p1co_half₂ q))).comp
          (p1cdLab τ).injective) ∧
      HEq (p1CObjF hR hβ q τ).u (p1cstU C κ β q.1) := by
  rw [p1cst_objF_11 hR hβ τ q h₁ h₂]
  exact ⟨rfl, HEq.rfl⟩

/-- **The isomorphisms `C(q) → Ψ_sm(p, ξ)` over `a₁, a₂ ≠ 0`**: they exist iff
`M_p ∘ ex_id(ξ) = u_q ∘ M_{W_C}`. -/
theorem p1cst_iso_iff_ne (q : p1coO C r) (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0)
    (p : p1Conf3) (ξ : (p1H0 hAs δs h0s hmonos) 0) (hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos) :
    Nonempty ((p1CObjF hR hβ q τ).Iso (p1SmStableMap hAs δs h0s hmonos p ξ hξ (C.δ 0))) ↔
      ∀ y, p1SmU hAs δs h0s hmonos p ξ y = p1cstU C κ β q.1 (p1Mob (p1cstWq τ q h₁ h₂) y) :=
  p1tst_iso_sph (p1cst_obj_ne hR hβ τ q h₁ h₂).1 (p1cst_obj_ne hR hβ τ q h₁ h₂).2 _
    (p1Pt_p1cstWc τ _ _) p ξ hξ

variable (hL : C.L = p1NLoc)

include hL in
/-- **An isomorphism `C(q) → Ψ_sm(p, ξ)` forces `p` to be the triple of values** `p1cEv`. -/
theorem p1cst_iso_ev (q : p1coO C r) (p : p1Conf3) (ξ : (p1H0 hAs δs h0s hmonos) 0)
    (hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos)
    (f : (p1CObjF hR hβ q τ).Iso (p1SmStableMap hAs δs h0s hmonos p ξ hξ (C.δ 0))) (i : Fin 3) :
    p1Pt p i = p1cEv C κ τ q.1 i := by
  have e := p1nst_iso_marked f i
  rw [p1cEv_marked hL hβ hR q τ i] at e
  rw [← e]
  exact (p1SmU_eval hAs δs h0s hmonos p ξ i).symm

/-- **An isomorphism `C(q) → Ψ_sm(p, ξ)` forces `ex_id(ξ) = M_p⁻¹ ∘ u_q ∘ M_{W_C}`.** -/
theorem p1cst_iso_ex (q : p1coO C r) (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0) (p : p1Conf3)
    (ξ : (p1H0 hAs δs h0s hmonos) 0) (hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos)
    (f : (p1CObjF hR hβ q τ).Iso (p1SmStableMap hAs δs h0s hmonos p ξ hξ (C.δ 0))) (y : S2) :
    p1SmEx (p1H0Sec hAs δs h0s hmonos ξ.1) y = p1cstNorm C κ β τ q h₁ h₂ p y := by
  have hu := (p1cst_iso_iff_ne hR hβ τ q h₁ h₂ p ξ hξ).1 ⟨f⟩ y
  rw [p1cstNorm, ← hu]
  exact (p1MobInv_p1Mob p _).symm

include hL in
/-- **The isomorphisms `C(q) → Ψ_sm(p, ξ)`**: they exist iff `a₁, a₂ ≠ 0`, `p` is the triple of
values `p1cEv` at the three marked points, and `ex_id(ξ) = M_p⁻¹ ∘ u_q ∘ M_{W_C}`. -/
theorem p1cst_iso_iff (q : p1coO C r) (p : p1Conf3) (ξ : (p1H0 hAs δs h0s hmonos) 0)
    (hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos) :
    Nonempty ((p1CObjF hR hβ q τ).Iso (p1SmStableMap hAs δs h0s hmonos p ξ hξ (C.δ 0))) ↔
      ∃ (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0), (∀ i, p1Pt p i = p1cEv C κ τ q.1 i) ∧
        ∀ y, p1SmEx (p1H0Sec hAs δs h0s hmonos ξ.1) y = p1cstNorm C κ β τ q h₁ h₂ p y := by
  constructor
  · rintro ⟨f⟩
    have h12 : q.1.1.1 ≠ 0 ∧ q.1.1.2 ≠ 0 := by
      by_contra hc
      rw [not_and_or, not_not, not_not] at hc
      exact (p1cst_isEmpty_zero hR hβ τ q hc (p1nst_sm_nodes p ξ hξ (C.δ 0))).false f
    exact ⟨h12.1, h12.2, p1cst_iso_ev hR hβ τ hL q p ξ hξ f,
      p1cst_iso_ex hR hβ τ q h12.1 h12.2 p ξ hξ f⟩
  · rintro ⟨h₁, h₂, -, hex⟩
    refine (p1cst_iso_iff_ne hR hβ τ q h₁ h₂ p ξ hξ).2 fun y => ?_
    change p1Mob p (p1SmEx (p1H0Sec hAs δs h0s hmonos ξ.1) y) = _
    rw [hex, p1cstNorm, p1Mob_p1MobInv]

/-- **The converse in the form used for the chart map.** -/
theorem p1cst_iso_of_norm (q : p1coO C r) (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0) (p : p1Conf3)
    (ξ : (p1H0 hAs δs h0s hmonos) 0) (hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos)
    (hex : ∀ y, p1SmEx (p1H0Sec hAs δs h0s hmonos ξ.1) y = p1cstNorm C κ β τ q h₁ h₂ p y) :
    Nonempty ((p1CObjF hR hβ q τ).Iso (p1SmStableMap hAs δs h0s hmonos p ξ hξ (C.δ 0))) := by
  refine (p1cst_iso_iff_ne hR hβ τ q h₁ h₂ p ξ hξ).2 fun y => ?_
  change p1Mob p (p1SmEx (p1H0Sec hAs δs h0s hmonos ξ.1) y) = _
  rw [hex, p1cstNorm, p1Mob_p1MobInv]

/-- **A corner object is isomorphic to at most one object of the smooth chart.** -/
theorem p1cst_iso_unique (q : p1coO C r) {p p' : p1Conf3}
    {ξ ξ' : (p1H0 hAs δs h0s hmonos) 0} {hξ : ‖ξ‖ < p1SmRad hAs δs h0s hmonos}
    {hξ' : ‖ξ'‖ < p1SmRad hAs δs h0s hmonos}
    (f : (p1CObjF hR hβ q τ).Iso (p1SmStableMap hAs δs h0s hmonos p ξ hξ (C.δ 0)))
    (f' : (p1CObjF hR hβ q τ).Iso (p1SmStableMap hAs δs h0s hmonos p' ξ' hξ' (C.δ 0))) :
    p = p' ∧ ξ = ξ' :=
  p1ss_iso_iff.1 ⟨f.symm.trans f'⟩

end Obj

/-! ## 3. The corner chart and the smooth chart on one family -/

section Pair

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {κ : p1Conf3} {r : ℝ} (hR : P1coRad C κ r)
  (hD : P1csgRad C r) (τ : Equiv.Perm (Fin 3))
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hC : p1cuOb C hβ hR τ ⊆ ⋃ i, Ob i)
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

/-- **The corner chart on the family `t4gCat Ob haut`** (`t4gLiftU`). -/
abbrev p1cstT : (t4gCat Ob haut).Uniformizer :=
  t4gLiftU (hfin' := t4gOb_finite Ob haut) hC (p1CornerUnif C h1 hL hβ hR hD τ)

instance p1cstT_subsingleton :
    Subsingleton (p1cstT C h1 hL hβ hR hD τ hC (haut := haut)).G :=
  inferInstanceAs (Subsingleton PUnit)

instance p1cstT_nonempty : Nonempty (p1cstT C h1 hL hβ hR hD τ hC (haut := haut)).O :=
  ⟨ULift.up (p1cuO0 C hβ hR.pos)⟩

local notation "ΦC" => p1cstT C h1 hL hβ hR hD τ hC (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

variable {C h1 hL hβ hR hD τ hC}

/-- The point `((a₁, a₂), x)` of `p1coO C r` of a point of the corner chart. -/
abbrev p1cstQ (q : (ΦC).O) : p1coO C r := p1cuPt q.down

lemma p1cstT_obj (q : (ΦC).O) : ((ΦC).obj q).1 = p1CObjF hR hβ (p1cstQ q) τ := rfl

/-- **The overlap of the corner chart with the smooth chart**: `q = ((a₁, a₂), x)` lies in it
iff `a₁, a₂ ≠ 0` and there are `p ∈ Conf₃`, `ξ ∈ H₀` with `‖ξ‖ < r'` such that `p` is the triple
of values `p1cEv` and `ex_id(ξ) = M_p⁻¹ ∘ u_q ∘ M_{W_C(a₁, a₂)}`. -/
theorem p1cst_mem_V_iff (q : (ΦC).O) :
    q ∈ p1nstV ΦC Φs ↔ ∃ (ha₁ : (p1cstQ q).1.1.1 ≠ 0) (ha₂ : (p1cstQ q).1.1.2 ≠ 0)
      (p : p1Conf3) (ξ : (p1H0 hAs δs h0s hmonos) 0), ‖ξ‖ < r' ∧
        (∀ i, p1Pt p i = p1cEv C κ τ q.down.1 i) ∧
        ∀ y, p1SmEx (p1H0Sec hAs δs h0s hmonos ξ.1) y =
          p1cstNorm C κ β τ (p1cstQ q) ha₁ ha₂ p y := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨ha₁, ha₂, hev, hex⟩ := (p1cst_iso_iff hR hβ τ hL (p1cstQ q) z.1
      (p1ssXi hAs δs h0s hmonos z) (p1SmB_lt hAs δs h0s hmonos hrR' z.2.down)).1 hz
    exact ⟨ha₁, ha₂, z.1, p1ssXi hAs δs h0s hmonos z, p1ss_xi_lt z, hev, hex⟩
  · rintro ⟨ha₁, ha₂, p, ξ, hξ, hev, hex⟩
    exact ⟨(p, ULift.up ⟨ξ, mem_ball_zero_iff.2 hξ⟩), (p1cst_iso_iff hR hβ τ hL (p1cstQ q) p ξ
      (p1SmB_lt hAs δs h0s hmonos hrR' ⟨ξ, mem_ball_zero_iff.2 hξ⟩)).2 ⟨ha₁, ha₂, hev, hex⟩⟩

/-- **The overlap lies over `a₁ ≠ 0` and `a₂ ≠ 0`.** -/
theorem p1cst_V_ne_zero {q : (ΦC).O} (hq : q ∈ p1nstV ΦC Φs) :
    (p1cstQ q).1.1.1 ≠ 0 ∧ (p1cstQ q).1.1.2 ≠ 0 :=
  have h := (p1cst_mem_V_iff hr' hrR' h₂ q).1 hq
  ⟨h.1, h.2.1⟩

/-- **The chart map on the overlap**: `τ_C(q) = (p, ξ)` with `p` the triple of values `p1cEv`
and `ex_id(ξ) = M_p⁻¹ ∘ u_q ∘ M_{W_C(a₁, a₂)}`. -/
theorem p1cst_tau_spec {q : (ΦC).O} (hq : q ∈ p1nstV ΦC Φs) :
    ∃ (ha₁ : (p1cstQ q).1.1.1 ≠ 0) (ha₂ : (p1cstQ q).1.1.2 ≠ 0),
      (∀ i, p1Pt (p1nstTau ΦC Φs q).1 i = p1cEv C κ τ q.down.1 i) ∧
      ∀ y, p1SmEx (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau ΦC Φs q)).1) y =
        p1cstNorm C κ β τ (p1cstQ q) ha₁ ha₂ (p1nstTau ΦC Φs q).1 y := by
  have hz := p1nstTau_iso hq
  set z := p1nstTau (ΦC) (Φs) q
  exact (p1cst_iso_iff hR hβ τ hL (p1cstQ q) z.1 (p1ssXi hAs δs h0s hmonos z)
    (p1SmB_lt hAs δs h0s hmonos hrR' z.2.down)).1 hz

/-- **`τ_C` is determined by the identification of objects.** -/
theorem p1cst_tau_eq {q : (ΦC).O} {z : (Φs).O}
    (f : StableMap.Iso ((ΦC).obj q).1 ((Φs).obj z).1) : z = p1nstTau ΦC Φs q :=
  p1nstTau_eq_of_iso f

/-- **The `Conf₃` component of `τ_C` on the overlap** is the triple of values `p1cEv`. -/
theorem p1cst_tau_fst {q : (ΦC).O} (hq : q ∈ p1nstV ΦC Φs) :
    p1Pt (p1nstTau ΦC Φs q).1 = p1cEv C κ τ q.down.1 :=
  funext (p1cst_tau_spec hr' hrR' h₂ hq).2.2.1

/-- **The section part of `τ_C`, pointwise**: `y ↦ ex_y⁻¹(M_p⁻¹ u_q M_{W_C}(y))`. -/
theorem p1cst_tau_xi_apply {q : (ΦC).O} (hq : q ∈ p1nstV ΦC Φs) :
    ∃ (ha₁ : (p1cstQ q).1.1.1 ≠ 0) (ha₂ : (p1cstQ q).1.1.2 ≠ 0), ∀ y : S2,
      p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau ΦC Φs q)).1 y =
        ncM_exInv y (p1cstNorm C κ β τ (p1cstQ q) ha₁ ha₂ (p1nstTau ΦC Φs q).1 y) := by
  obtain ⟨ha₁, ha₂, -, hex⟩ := p1cst_tau_spec hr' hrR' h₂ hq
  exact ⟨ha₁, ha₂, fun y => (ncM_exInv_ex y _).symm.trans (congrArg (ncM_exInv y) (hex y))⟩

/-- **On the overlap the normalized map moves no point to the closed hemisphere opposite to
it.** -/
theorem p1cst_norm_hemi {q : (ΦC).O} (hq : q ∈ p1nstV ΦC Φs) :
    ∃ (ha₁ : (p1cstQ q).1.1.1 ≠ 0) (ha₂ : (p1cstQ q).1.1.2 ≠ 0), ∀ y : S2,
      p1cstNorm C κ β τ (p1cstQ q) ha₁ ha₂ (p1nstTau ΦC Φs q).1 y ∈ ncM_hemi y := by
  obtain ⟨ha₁, ha₂, -, hex⟩ := p1cst_tau_spec hr' hrR' h₂ hq
  exact ⟨ha₁, ha₂, fun y => hex y ▸ ncM_ex_mem_hemi y _⟩

variable (C h1 hL hβ hR hD τ hC) in
/-- **The analytic part of the transition `C → Ψ_sm`** (Lemma 3.17 with Theorem 2.55 on the
region `a₁ a₂ ≠ 0`): near every point of the overlap, `τ_C` is an sc-diffeomorphism of a
neighbourhood onto its image. -/
def P1CSmScLoc : Prop := P1nstScLoc ΦC Φs

/-- **The chart map `C → Ψ_sm` on the overlap** (`T4gChartTo`), from `P1CSmScLoc`. -/
theorem p1cst_chartTo
    (H : P1CSmScLoc C h1 hL hβ hR hD τ hC hr' hrR' h₂ (haut := haut)) :
    ∃ g, T4gChartTo ΦC Φs (p1nstV ΦC Φs) (p1nstTau ΦC Φs) g :=
  p1nst_chartTo_of_loc H

/-- **The local transition property of `(C, Ψ_sm)`** (Theorem 3.13 for the pair). -/
theorem p1cst_localTrans
    (H : P1CSmScLoc C h1 hL hβ hR hD τ hC hr' hrR' h₂ (haut := haut)) :
    T4gLocalTrans Ob haut ΦC Φs :=
  p1nst_localTrans_of_loc H

/-- **The local transition property of `(Ψ_sm, C)`.** -/
theorem p1cst_localTrans_inv
    (H : P1CSmScLoc C h1 hL hβ hR hD τ hC hr' hrR' h₂ (haut := haut)) :
    T4gLocalTrans Ob haut Φs ΦC :=
  p1nst_localTrans_inv_of_loc H

end Pair

/-! ## 4. The family of the two charts -/

section Haut

variable (C : NTChart chain3 ntCentre3) {β : ℝ → ℝ} (hβ : IsCutoff β) {κ : p1Conf3} {r : ℝ}
  (hR : P1coRad C κ r) (hD : P1csgRad C r) (τ : Equiv.Perm (Fin 3))
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {r' : ℝ} (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)

include hD in
/-- **Every object of the corner chart has only the identity as automorphism**
(`p1c_autF_all`). -/
theorem p1cst_haut :
    ∀ α ∈ p1cuOb C hβ hR τ, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := by
  rintro _ ⟨z, rfl⟩ g
  exact p1c_autF_all hD hR le_rfl hβ τ (p1cuPt z.down) g

/-- **The family of the two charts**: the corner chart (`true`) and `Ψ_sm` (`false`). -/
def p1cstOb (b : Bool) : Set (StableMap omS2 3 3 (C.δ 0)) :=
  cond b (p1cuOb C hβ hR τ) (p1SmOb hAs δs h0s hmonos hrR' (C.δ 0))

include hD in
/-- **The hypothesis `haut` holds for the family of the two charts.** -/
theorem p1cst_haut_pair :
    ∀ α ∈ ⋃ b, p1cstOb C hβ hR τ hrR' b, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := by
  intro α hα g
  obtain ⟨b, hb⟩ := mem_iUnion.1 hα
  cases b
  · exact p1ss_haut hAs δs h0s hmonos hrR' (C.δ 0) α hb g
  · exact p1cst_haut C hβ hR hD τ α hb g

lemma p1cstOb_sub_true : p1cuOb C hβ hR τ ⊆ ⋃ b, p1cstOb C hβ hR τ hrR' b :=
  subset_iUnion (p1cstOb C hβ hR τ hrR') true

lemma p1cstOb_sub_false :
    p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ b, p1cstOb C hβ hR τ hrR' b :=
  subset_iUnion (p1cstOb C hβ hR τ hrR') false

/-- **The hypotheses of `p1cst_chartTo` other than `P1CSmScLoc` are satisfiable**: on the
family of the two charts (`p1cstOb`, with `haut` from `p1cst_haut_pair`), `P1CSmScLoc` gives
the chart map. -/
theorem p1cst_chartTo_pair (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc) (hr' : 0 < r')
    (H : P1CSmScLoc C h1 hL hβ hR hD τ (p1cstOb_sub_true C hβ hR τ hrR') hr' hrR'
      (p1cstOb_sub_false C hβ hR τ hrR') (haut := p1cst_haut_pair C hβ hR hD τ hrR')) :
    let hu := p1cst_haut_pair C hβ hR hD τ hrR'
    let ΦC := p1cstT C h1 hL hβ hR hD τ (p1cstOb_sub_true C hβ hR τ hrR') (haut := hu)
    let Φs := p1ssLift (δ := δs) hr' hrR' (p1cstOb_sub_false C hβ hR τ hrR') (haut := hu)
    ∃ g, T4gChartTo ΦC Φs (p1nstV ΦC Φs) (p1nstTau ΦC Φs) g :=
  p1cst_chartTo hr' hrR' _ H

end Haut

end GWMemoir
