import GWMemoir.P1NSmTo1
import GWMemoir.Torus4GlobS1

/-!
# The ghost-bubble chart and the smooth chart: the overlap and the chart map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 and
Lemma 3.17 (pp. 70–74), for Theorem 1.12 (p. 9) with genus `0`, three marked points and
`Q = ℙ¹ = S²`: the chart map of a ghost-bubble chart `N_s` (`p1npUnif`) into the smooth chart
`Ψ_sm` (`p1SmUnif`) on their overlap, on a family `t4gCat Ob haut` containing the objects of both
(`t4gLiftU`).

## The overlap of two charts with trivial groups

For uniformizers `Ψ`, `Ψ₀` on `t4gCat` with trivial groups:

* `p1nstV Ψ Ψ₀`: the points of `O` whose object is isomorphic to an object of `Ψ₀`;
* `p1nstTau Ψ Ψ₀ q`: the point of `O₀` whose object is isomorphic to `Ψ(q)` (unique by
  `t4g_eq_of_iso`), and `p1nstG Ψ Ψ₀ z` the point of `O` whose object is isomorphic to `Ψ₀(z)`;
* **`p1nstTau_iso`**, `p1nstTau_eq_of_iso`: `Ψ(q) ≅ Ψ₀(τ q)` on `V`, and `τ q` is the only such
  point; `p1nstTau_injOn`, `p1nstG_tau`, `p1nstTau_g`: `τ` is a bijection of `V` onto
  `τ(V)` with inverse `g`, and `τ(V) = p1nstV Ψ₀ Ψ` (`p1nstTau_image`).
* `P1nstScLoc Ψ Ψ₀`: near every point of `V`, `τ` is an sc-diffeomorphism onto the image of a
  neighbourhood (the local form of Lemma 3.17 with Theorem 2.55); **`p1nst_chartTo_of_loc`**: under
  it `τ` is a chart map `Ψ → Ψ₀` on `V` (`T4gChartTo`, through `t4g_isScDiffeoOn_of_local`), and
  **`p1nst_localTrans_of_loc`**, **`p1nst_localTrans_inv_of_loc`**: the local transition property of
  `(Ψ, Ψ₀)` and of `(Ψ₀, Ψ)`.

## For `N_s` and `Ψ_sm`

* `p1nstN`: `N_s` on the family; `p1nstN_obj`.
* **`p1nst_mem_V_iff`**: `q = (a, η)` lies in the overlap iff `a ≠ 0` and there are `p ∈ Conf₃`,
  `ξ ∈ H₀` with `‖ξ‖ < r'` such that `p` is the triple of values at the marked points and
  `ex_id(ξ) = M_p⁻¹ ∘ u_q ∘ M_{W(a)}` (from `p1nst_iso_iff`).
* **`p1nst_tau_spec`**: on the overlap, `τ(q) = (p, ξ)` with `p = p1nfEv s c η` and
  `ex_id(ξ) = M_p⁻¹ ∘ u_q ∘ M_{W(a)}`; `p1nst_V_ne_zero`: the overlap lies in `a ≠ 0`.
* `P1NSmScLoc`: `P1nstScLoc` for the pair; **`p1nst_chartTo`**, **`p1nst_localTrans`**,
  **`p1nst_localTrans_inv`** under it.
* `p1nst_haut`: the objects of `N_s` and of `Ψ_sm` have only the identity as automorphism, so the
  family of the two charts satisfies `haut` (`p1nst_haut_pair`), and both are contained in it;
  `p1nst_chartTo_pair`: the chart map on that family under `P1NSmScLoc`.
* Witness for the form of `P1nstScLoc`: a chart with itself (`p1nstTau_self`,
  `p1nst_scLoc_self`).

The sc-smoothness of `τ` near the points of the overlap, `P1NSmScLoc`, is the analytic part of
the transition (the splicing inverse at `a ≠ 0`, the Möbius normalization and the change of local
addition); it is not yet formalized.  Its `Conf₃` component, the evaluation `p1nfEv`, is
sc-smooth (`GWMemoir.P1NSmTo3`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. The overlap of two charts with trivial groups -/

section Gen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}
  {ι : Type} {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

variable (Φ Φ₀ : (t4gCat Ob haut).Uniformizer)

/-- **The overlap**: the points of `O` whose object is isomorphic to an object of `Ψ₀`. -/
def p1nstV : Set Φ.O := {q | ∃ z : Φ₀.O, Nonempty (StableMap.Iso (Φ.obj q).1 (Φ₀.obj z).1)}

open Classical in
/-- **The point of `O₀` whose object is isomorphic to `Ψ(q)`** (any point off the overlap). -/
def p1nstTau [Nonempty Φ₀.O] (q : Φ.O) : Φ₀.O :=
  if hq : q ∈ p1nstV Φ Φ₀ then hq.choose else Classical.arbitrary _

open Classical in
/-- **The point of `O` whose object is isomorphic to `Ψ₀(z)`** (any point off the overlap). -/
def p1nstG [Nonempty Φ.O] (z : Φ₀.O) : Φ.O :=
  if hz : ∃ q : Φ.O, Nonempty (StableMap.Iso (Φ.obj q).1 (Φ₀.obj z).1) then hz.choose
  else Classical.arbitrary _

variable {Φ Φ₀}

/-- `Ψ(q) ≅ Ψ₀(τ q)` on the overlap. -/
theorem p1nstTau_iso [Nonempty Φ₀.O] {q : Φ.O} (hq : q ∈ p1nstV Φ Φ₀) :
    Nonempty (StableMap.Iso (Φ.obj q).1 (Φ₀.obj (p1nstTau Φ Φ₀ q)).1) := by
  unfold p1nstTau
  rw [dif_pos hq]
  exact hq.choose_spec

/-- **`τ q` is the only point of `O₀` whose object is isomorphic to `Ψ(q)`.** -/
theorem p1nstTau_eq_of_iso [Nonempty Φ₀.O] [Subsingleton Φ₀.G] {q : Φ.O} {z : Φ₀.O}
    (f : StableMap.Iso (Φ.obj q).1 (Φ₀.obj z).1) : z = p1nstTau Φ Φ₀ q := by
  obtain ⟨f'⟩ := p1nstTau_iso (Φ₀ := Φ₀) ⟨z, ⟨f⟩⟩
  exact t4g_eq_of_iso (f.symm.trans f')

/-- `Ψ(g z) ≅ Ψ₀(z)` whenever `Ψ₀(z)` is isomorphic to an object of `Ψ`. -/
theorem p1nstG_iso [Nonempty Φ.O] {z : Φ₀.O}
    (hz : ∃ q : Φ.O, Nonempty (StableMap.Iso (Φ.obj q).1 (Φ₀.obj z).1)) :
    Nonempty (StableMap.Iso (Φ.obj (p1nstG Φ Φ₀ z)).1 (Φ₀.obj z).1) := by
  unfold p1nstG
  rw [dif_pos hz]
  exact hz.choose_spec

/-- **`τ` is injective on the overlap.** -/
theorem p1nstTau_injOn [Nonempty Φ₀.O] [Subsingleton Φ.G] :
    InjOn (p1nstTau Φ Φ₀) (p1nstV Φ Φ₀) := fun q hq q' hq' e => by
  obtain ⟨f⟩ := p1nstTau_iso hq
  obtain ⟨f'⟩ := p1nstTau_iso hq'
  rw [e] at f
  exact t4g_eq_of_iso (f.trans f'.symm)

/-- **`g ∘ τ = id` on the overlap.** -/
theorem p1nstG_tau [Nonempty Φ.O] [Nonempty Φ₀.O] [Subsingleton Φ.G] {q : Φ.O}
    (hq : q ∈ p1nstV Φ Φ₀) : p1nstG Φ Φ₀ (p1nstTau Φ Φ₀ q) = q := by
  obtain ⟨f⟩ := p1nstTau_iso hq
  obtain ⟨f'⟩ := p1nstG_iso (Φ := Φ) (Φ₀ := Φ₀) ⟨q, ⟨f⟩⟩
  exact t4g_eq_of_iso (f'.trans f.symm)

/-- **`τ ∘ g = id` on `τ(V)`.** -/
theorem p1nstTau_g [Nonempty Φ.O] [Nonempty Φ₀.O] [Subsingleton Φ.G] {z : Φ₀.O}
    (hz : z ∈ p1nstTau Φ Φ₀ '' p1nstV Φ Φ₀) : p1nstTau Φ Φ₀ (p1nstG Φ Φ₀ z) = z := by
  obtain ⟨q, hq, rfl⟩ := hz
  rw [p1nstG_tau hq]

/-- **`τ(V)` is the overlap seen from `Ψ₀`.** -/
theorem p1nstTau_image [Nonempty Φ₀.O] [Subsingleton Φ₀.G] :
    p1nstTau Φ Φ₀ '' p1nstV Φ Φ₀ = p1nstV Φ₀ Φ := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨f⟩ := p1nstTau_iso hq
    exact ⟨q, ⟨f.symm⟩⟩
  · rintro ⟨q, ⟨f⟩⟩
    exact ⟨q, ⟨z, ⟨f.symm⟩⟩, (p1nstTau_eq_of_iso f.symm).symm⟩

variable (Φ Φ₀) in
/-- **The local form of the chart map `Ψ → Ψ₀`**: near every point of the overlap, `τ` is an
sc-diffeomorphism of a neighbourhood onto its image. -/
def P1nstScLoc [Nonempty Φ₀.O] : Prop :=
  ∀ q ∈ p1nstV Φ Φ₀, ∃ (W : Set Φ.O) (g : Φ₀.O → Φ.O), q ∈ W ∧ W ⊆ p1nstV Φ Φ₀ ∧
    Φ.P.IsScDiffeoOn Φ₀.P (p1nstTau Φ Φ₀) g W (p1nstTau Φ Φ₀ '' W)

/-- **The chart map `Ψ → Ψ₀` on the overlap from its local form** (`T4gChartTo`). -/
theorem p1nst_chartTo_of_loc [Nonempty Φ.O] [Nonempty Φ₀.O] [Subsingleton Φ.G]
    (H : P1nstScLoc Φ Φ₀) :
    ∃ g, T4gChartTo Φ Φ₀ (p1nstV Φ Φ₀) (p1nstTau Φ Φ₀) g := by
  obtain ⟨g, hg⟩ := t4g_isScDiffeoOn_of_local (P := Φ.P) (P' := Φ₀.P) p1nstTau_injOn H
  exact ⟨g, hg, fun q hq => p1nstTau_iso hq, fun q z hqz => ⟨z, hqz⟩⟩

/-- **The local transition property of `(Ψ, Ψ₀)` from the local form.** -/
theorem p1nst_localTrans_of_loc [Nonempty Φ.O] [Nonempty Φ₀.O] [Subsingleton Φ.G]
    [Subsingleton Φ₀.G] (H : P1nstScLoc Φ Φ₀) : T4gLocalTrans Ob haut Φ Φ₀ := by
  obtain ⟨g, hg⟩ := p1nst_chartTo_of_loc H
  exact hg.localTrans

/-- **The local transition property of `(Ψ₀, Ψ)` from the local form.** -/
theorem p1nst_localTrans_inv_of_loc [Nonempty Φ.O] [Nonempty Φ₀.O] [Subsingleton Φ.G]
    [Subsingleton Φ₀.G] (H : P1nstScLoc Φ Φ₀) : T4gLocalTrans Ob haut Φ₀ Φ := by
  obtain ⟨g, hg⟩ := p1nst_chartTo_of_loc H
  exact hg.localTrans_inv

/-- **`τ` of a chart with itself is the identity.** -/
theorem p1nstTau_self [Nonempty Φ.O] [Subsingleton Φ.G] (q : Φ.O) : p1nstTau Φ Φ q = q :=
  (p1nstTau_eq_of_iso (StableMap.Iso.refl _)).symm

/-- **Witness for `P1nstScLoc`**: a chart with a trivial group and itself, `τ = id` on all of
`O`. -/
theorem p1nst_scLoc_self [Nonempty Φ.O] [Subsingleton Φ.G] : P1nstScLoc Φ Φ := by
  intro q _
  have e : p1nstTau Φ Φ = id := funext p1nstTau_self
  refine ⟨univ, id, mem_univ _, fun q' _ => ⟨q', ⟨StableMap.Iso.refl _⟩⟩, ?_⟩
  rw [e, image_id]
  exact ⟨MPolyfold.isScSmoothMap_id, MPolyfold.isScSmoothMap_id, mapsTo_id _, mapsTo_id _,
    fun _ _ => rfl, fun _ _ => rfl⟩

end Gen

/-! ## 2. The ghost-bubble chart and the smooth chart on one family -/

section Pair

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (δ 0) ⊆ ⋃ i, Ob i)

/-- **The chart `N_s` on the family `t4gCat Ob haut`** (`t4gLiftU`). -/
abbrev p1nstN : (t4gCat Ob haut).Uniformizer :=
  t4gLiftU (hfin' := t4gOb_finite Ob haut) hN
    (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1)

instance p1nstN_subsingleton : Subsingleton (p1nstN s h hS h1 hN (haut := haut)).G :=
  inferInstanceAs (Subsingleton PUnit)

instance p1nstN_nonempty : Nonempty (p1nstN s h hS h1 hN (haut := haut)).O :=
  ⟨ULift.up (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h.pos)⟩

instance p1nst_sm_nonempty :
    Nonempty (p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)).O :=
  ⟨(p1Std, ULift.up ⟨0, mem_ball_self hr'⟩)⟩

lemma p1nstN_obj (q : (p1nstN s h hS h1 hN (haut := haut)).O) :
    ((p1nstN s h hS h1 hN (haut := haut)).obj q).1 = p1nfObj s h q.down := rfl

local notation "ΦN" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- **The overlap of `N_s` with the smooth chart**: `q = (a, η)` lies in it iff `a ≠ 0` and
there are `p ∈ Conf₃`, `ξ ∈ H₀` with `‖ξ‖ < r'` such that `p` is the triple of values of `u_q` at
the marked points and `ex_id(ξ) = M_p⁻¹ ∘ u_q ∘ M_{W(a)}`. -/
theorem p1nst_mem_V_iff (q : (ΦN).O) :
    q ∈ p1nstV ΦN Φs ↔ ∃ ha0 : q.down.1.1 ≠ 0, ∃ (p : p1Conf3) (ξ : (p1H0 hAs δs h0s hmonos) 0),
      ‖ξ‖ < r' ∧ (∀ i, p1Pt p i = p1nfEv hA δ h0 hmono hD s c q.down.1.2 i) ∧
        ∀ y, p1SmEx (p1H0Sec hAs δs h0s hmonos ξ.1) y = p1nstNorm c β s q.down ha0 p y := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨ha0, hev, hex⟩ := (p1nst_iso_iff s h q.down z.1 (p1ssXi hAs δs h0s hmonos z)
      (p1SmB_lt hAs δs h0s hmonos hrR' z.2.down)).1 hz
    exact ⟨ha0, z.1, p1ssXi hAs δs h0s hmonos z, p1ss_xi_lt z, hev, hex⟩
  · rintro ⟨ha0, p, ξ, hξ, hev, hex⟩
    exact ⟨(p, ULift.up ⟨ξ, mem_ball_zero_iff.2 hξ⟩), (p1nst_iso_iff s h q.down p ξ
      (p1SmB_lt hAs δs h0s hmonos hrR' ⟨ξ, mem_ball_zero_iff.2 hξ⟩)).2 ⟨ha0, hev, hex⟩⟩

/-- **The overlap lies over `a ≠ 0`.** -/
theorem p1nst_V_ne_zero {q : (ΦN).O} (hq : q ∈ p1nstV ΦN Φs) : q.down.1.1 ≠ 0 :=
  ((p1nst_mem_V_iff s h hS h1 hN hr' hrR' h₂ q).1 hq).1

/-- **The chart map on the overlap**: `τ(q) = (p, ξ)` with `p` the triple of values of `u_q` at
the marked points (`p1nfEv`) and `ex_id(ξ) = M_p⁻¹ ∘ u_q ∘ M_{W(a)}`. -/
theorem p1nst_tau_spec {q : (ΦN).O} (hq : q ∈ p1nstV ΦN Φs) :
    ∃ ha0 : q.down.1.1 ≠ 0,
      (∀ i, p1Pt (p1nstTau ΦN Φs q).1 i = p1nfEv hA δ h0 hmono hD s c q.down.1.2 i) ∧
      ∀ y, p1SmEx (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau ΦN Φs q)).1) y =
        p1nstNorm c β s q.down ha0 (p1nstTau ΦN Φs q).1 y := by
  have hz := p1nstTau_iso hq
  set z := p1nstTau (ΦN) (Φs) q
  exact (p1nst_iso_iff s h q.down z.1 (p1ssXi hAs δs h0s hmonos z)
    (p1SmB_lt hAs δs h0s hmonos hrR' z.2.down)).1 hz

/-- **`τ` is determined by the identification of objects**: if `N_s(q) ≅ Ψ_sm(z)` then
`z = τ(q)`. -/
theorem p1nst_tau_eq {q : (ΦN).O} {z : (Φs).O}
    (f : StableMap.Iso ((ΦN).obj q).1 ((Φs).obj z).1) : z = p1nstTau ΦN Φs q :=
  p1nstTau_eq_of_iso f

/-- **The analytic part of the transition `N_s → Ψ_sm`** (Lemma 3.17 with Theorem 2.55 on the
region `a ≠ 0`): near every point of the overlap, `q ↦ (p, ξ)` is an sc-diffeomorphism of a
neighbourhood onto its image. -/
def P1NSmScLoc : Prop := P1nstScLoc ΦN Φs

/-- **The chart map `N_s → Ψ_sm` on the overlap** (`T4gChartTo`), from `P1NSmScLoc`. -/
theorem p1nst_chartTo (H : P1NSmScLoc s h hS h1 hN hr' hrR' h₂ (haut := haut)) :
    ∃ g, T4gChartTo ΦN Φs (p1nstV ΦN Φs) (p1nstTau ΦN Φs) g :=
  p1nst_chartTo_of_loc H

/-- **The local transition property of `(N_s, Ψ_sm)`** (Theorem 3.13 for the pair). -/
theorem p1nst_localTrans (H : P1NSmScLoc s h hS h1 hN hr' hrR' h₂ (haut := haut)) :
    T4gLocalTrans Ob haut ΦN Φs :=
  p1nst_localTrans_of_loc H

/-- **The local transition property of `(Ψ_sm, N_s)`.** -/
theorem p1nst_localTrans_inv (H : P1NSmScLoc s h hS h1 hN hr' hrR' h₂ (haut := haut)) :
    T4gLocalTrans Ob haut Φs ΦN :=
  p1nst_localTrans_inv_of_loc H

end Pair

/-! ## 3. The family of the two charts -/

section Haut

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  {r' : ℝ} (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)

include hS in
/-- **Every object of `N_s` has only the identity as automorphism** (`p1np_aut`). -/
theorem p1nst_haut :
    ∀ α ∈ p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h, ∀ g : StableMap.Iso α α,
      g = StableMap.Iso.refl α := by
  rintro _ ⟨z, rfl⟩ g
  exact p1np_aut s h hS z.down g

/-- **The family of the two charts** `N_s` (`true`) and `Ψ_sm` (`false`). -/
def p1nstOb (b : Bool) : Set (StableMap omS2 3 3 (δ 0)) :=
  cond b (p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h) (p1SmOb hAs δs h0s hmonos hrR' (δ 0))

include hS in
/-- **The hypothesis `haut` holds for the family of the two charts.** -/
theorem p1nst_haut_pair :
    ∀ α ∈ ⋃ b, p1nstOb (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h hrR' b,
      ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := by
  intro α hα g
  obtain ⟨b, hb⟩ := mem_iUnion.1 hα
  cases b
  · exact p1ss_haut hAs δs h0s hmonos hrR' (δ 0) α hb g
  · exact p1nst_haut s h hS α hb g

lemma p1nstOb_sub_true :
    p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆
      ⋃ b, p1nstOb (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h hrR' b :=
  subset_iUnion (p1nstOb (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h hrR') true

lemma p1nstOb_sub_false :
    p1SmOb hAs δs h0s hmonos hrR' (δ 0) ⊆
      ⋃ b, p1nstOb (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h hrR' b :=
  subset_iUnion (p1nstOb (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h hrR') false

/-- **The hypotheses of `p1nst_chartTo` other than `P1NSmScLoc` are satisfiable**: on the family
of the two charts (`p1nstOb`, with `haut` from `p1nst_haut_pair`), `P1NSmScLoc` gives the chart
map. -/
theorem p1nst_chartTo_pair (h1 : ∀ j, A.s0 j = 1) (hr' : 0 < r')
    (H : P1NSmScLoc s h hS h1 (p1nstOb_sub_true (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ)
      s h hrR') hr' hrR' (p1nstOb_sub_false (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ)
      s h hrR') (haut := p1nst_haut_pair (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ)
      s h hS hrR')) :
    let hu := p1nst_haut_pair (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h hS hrR'
    let ΦN := p1nstN s h hS h1 (p1nstOb_sub_true (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ)
      s h hrR') (haut := hu)
    let Φs := p1ssLift (δ := δs) hr' hrR' (p1nstOb_sub_false (hG := hG) (hσ := hσ) (hδ0 := hδ0)
      (hβ := hβ) s h hrR') (haut := hu)
    ∃ g, T4gChartTo ΦN Φs (p1nstV ΦN Φs) (p1nstTau ΦN Φs) g :=
  p1nst_chartTo s h hS h1 _ hr' hrR' _ H

end Haut

end GWMemoir
