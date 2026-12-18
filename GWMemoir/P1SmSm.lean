import GWMemoir.P1SmUnif
import GWMemoir.Torus4GlobT1
import GWMemoir.SaCoreShrink

/-!
# The transitions of the smooth chart `Ψ_sm` with itself

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 and
Theorem 3.13 (pp. 69–70), for Theorem 1.12 (p. 9) with genus `0`, three marked points and
`Q = ℙ¹ = S²`, on the smooth chart `Ψ_sm(p, ξ) = (sphere3, M_p ∘ ex_id(ξ))` on
`O_sm = Conf₃(S²) × (H₀ ∩ B_r)` (`GWMemoir.P1SmUnif`, `p1SmUnif`).

An isomorphism `Ψ_sm(p, ξ) → Ψ_sm(p', ξ')` is a holomorphic automorphism of the domain `S²`
with `eᵢ ↦ eᵢ` for the three marked points, hence the identity; so `M_{p'} ∘ ex_id(ξ') =
M_p ∘ ex_id(ξ)`, and evaluation at `eᵢ` and injectivity of `ex` give `p' = p`, `ξ' = ξ`
(`p1Sm_iso_eq`).  Hence:

* **`p1ss_iso_eq`**: every isomorphism of two objects of the smooth chart is the identity of
  `S²`, and the parameters agree; `p1ss_iso_iff`: `Ψ_sm(p, ξ) ≅ Ψ_sm(p', ξ')` iff
  `(p, ξ) = (p', ξ')`.
* **`p1ss_haut`**, `p1ss_haut_iUnion`: every object of the smooth chart (for any radius, or a
  family of radii) has only the identity as automorphism.  This is the smooth-chart case of the
  hypothesis `haut` of `GWMemoir.Torus4GlobUnion`.
* For the smooth chart lifted to a family `t4gCat Ob haut` (`t4gLiftU`), with radii `r` and `r'`:
  `p1ssTau r'`, `(p, ξ) ↦ (p, ξ)` from `{‖ξ‖ < r'} ⊆ O_r` to `O_{r'}`, is an sc-diffeomorphism
  onto `{‖ξ‖ < r} ⊆ O_{r'}` with inverse `p1ssTau r` (`p1ssTau_isScDiffeoOn`), and it is a chart
  map in the sense of `GWMemoir.Torus4GlobT1` (**`p1ss_chartTo`**).  So the local transition
  property `T4gLocalTrans` holds for the pair in both orders (**`p1ss_localTrans`**,
  **`p1ss_localTrans_inv`**), and every element of the transition set `M(Ψ_r, Ψ_{r'})` has
  target equal to its source (**`p1ss_trans_tgt`**).
* The same chart twice (`r = r'`, same inclusion): every element of `M(Ψ_sm, Ψ_sm)` is a unit,
  its target is its source (**`p1ss_trans_self`**), and the transition is the identity on all of
  `O_sm` (**`p1ss_localTrans_self`**, also `t4g_localTrans_self`).
* Witnesses: the family of the two radii `p1SmRad` and `p1SmRad / 2` (`p1ssR`), its `haut`
  (`p1ss_haut_witness`), and the chart map between them (`p1ss_chartTo_witness`).

## For the global family

In a family `t4gCat Ob haut` with one smooth chart, the pair (smooth, smooth) is the pair `i = i`,
for which `t4g_theorem_3_13` needs nothing beyond `Subsingleton G` (`G = {1}`); the only input
from this chart is its part of `haut`, `p1ss_haut`.  If several smooth charts of different radii
are used, `p1ss_localTrans` gives the pairs between them.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. Isomorphisms of objects of the smooth chart -/

section Iso

variable {A : SectionAtlas (E := E2) sphere3 ncMU} {hA : DiscsInCharts A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **Proposition 3.12 for two objects of `Ψ_sm`**: an isomorphism
`Ψ_sm(p, ξ) → Ψ_sm(p', ξ')` is the identity of the domain `S²` (a holomorphic automorphism with
`eᵢ ↦ eᵢ`), and `p = p'`, `ξ = ξ'`. -/
theorem p1ss_iso_eq {p p' : p1Conf3} {ξ ξ' : (p1H0 hA δ h0 hmono) 0}
    {hξ : ‖ξ‖ < p1SmRad hA δ h0 hmono} {hξ' : ‖ξ'‖ < p1SmRad hA δ h0 hmono} {d : ℝ}
    (f : (p1SmStableMap hA δ h0 hmono p ξ hξ d).Iso (p1SmStableMap hA δ h0 hmono p' ξ' hξ' d)) :
    (∀ y : S2, f.φ.φ y = y) ∧ p = p' ∧ ξ = ξ' :=
  p1Sm_iso_eq hA δ h0 hmono f.φ f.comm

/-- The stable map `Ψ_sm(p, ξ)` depends only on `p` and `ξ`. -/
lemma p1ss_stableMap_congr {p : p1Conf3} {ξ ξ' : (p1H0 hA δ h0 hmono) 0} (e : ξ = ξ')
    (hξ : ‖ξ‖ < p1SmRad hA δ h0 hmono) (hξ' : ‖ξ'‖ < p1SmRad hA δ h0 hmono) (d : ℝ) :
    p1SmStableMap hA δ h0 hmono p ξ hξ d = p1SmStableMap hA δ h0 hmono p ξ' hξ' d := by
  subst e
  rfl

/-- **`Ψ_sm(p, ξ) ≅ Ψ_sm(p', ξ')` iff `p = p'` and `ξ = ξ'`.** -/
theorem p1ss_iso_iff {p p' : p1Conf3} {ξ ξ' : (p1H0 hA δ h0 hmono) 0}
    {hξ : ‖ξ‖ < p1SmRad hA δ h0 hmono} {hξ' : ‖ξ'‖ < p1SmRad hA δ h0 hmono} {d : ℝ} :
    Nonempty ((p1SmStableMap hA δ h0 hmono p ξ hξ d).Iso
      (p1SmStableMap hA δ h0 hmono p' ξ' hξ' d)) ↔ p = p' ∧ ξ = ξ' := by
  constructor
  · rintro ⟨f⟩
    exact (p1ss_iso_eq f).2
  · rintro ⟨rfl, e⟩
    rw [p1ss_stableMap_congr e hξ hξ' d]
    exact ⟨StableMap.Iso.refl _⟩

end Iso

/-! ## 2. Trivial automorphisms -/

section Aut

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Every object of the smooth chart has only the identity as automorphism.** -/
theorem p1ss_haut {r : ℝ} (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ) :
    ∀ α ∈ p1SmOb hA δ h0 hmono hrR d, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := by
  rintro _ ⟨z, rfl⟩ g
  exact p1SmStableMap_iso_eq _ _

/-- **The same for the union over a family of radii.** -/
theorem p1ss_haut_iUnion {ι : Type} (r : ι → ℝ) (hrR : ∀ i, r i ≤ p1SmRad hA δ h0 hmono)
    (d : ℝ) : ∀ α ∈ ⋃ i, p1SmOb hA δ h0 hmono (hrR i) d,
      ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := by
  intro α hα g
  obtain ⟨i, hi⟩ := mem_iUnion.1 hα
  exact p1ss_haut hA δ h0 hmono (hrR i) d α hi g

end Aut

/-! ## 3. The change of radius -/

section Tau

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The section part of a point of `O_r`. -/
abbrev p1ssXi {r : ℝ} (z : p1SmO hA δ h0 hmono r) : (p1H0 hA δ h0 hmono) 0 := z.2.down.1

/-- **The inclusion `B_r ∩ B_{r'} → B_{r'}`**, extended by `0` off `B_{r'}`. -/
def p1ssIncl {r : ℝ} (r' : ℝ) (hr' : 0 < r') (b : ULift.{1} (p1SmB hA δ h0 hmono r)) :
    ULift.{1} (p1SmB hA δ h0 hmono r') := by
  classical
  exact ULift.up (if h : ‖b.down.1‖ < r' then ⟨b.down.1, mem_ball_zero_iff.2 h⟩
    else ⟨0, mem_ball_self hr'⟩)

/-- **`(p, ξ) ↦ (p, ξ)` from `{‖ξ‖ < r'} ⊆ O_r` to `O_{r'}`**, extended by `ξ = 0` elsewhere. -/
def p1ssTau {r : ℝ} (r' : ℝ) (hr' : 0 < r') (z : p1SmO hA δ h0 hmono r) :
    p1SmO hA δ h0 hmono r' :=
  (z.1, p1ssIncl hA δ h0 hmono r' hr' z.2)

/-- The domain `{‖ξ‖ < r'}` of the change of radius. -/
def p1ssV (r r' : ℝ) : Set (p1SmO hA δ h0 hmono r) := {z | ‖p1ssXi hA δ h0 hmono z‖ < r'}

variable {hA δ h0 hmono}

lemma p1ssIncl_val {r r' : ℝ} {hr' : 0 < r'} {b : ULift.{1} (p1SmB hA δ h0 hmono r)}
    (hb : ‖b.down.1‖ < r') : (p1ssIncl hA δ h0 hmono r' hr' b).down.1 = b.down.1 := by
  simp only [p1ssIncl, dif_pos hb]

lemma p1ssTau_fst {r r' : ℝ} {hr' : 0 < r'} (z : p1SmO hA δ h0 hmono r) :
    (p1ssTau hA δ h0 hmono r' hr' z).1 = z.1 := rfl

lemma p1ssTau_xi {r r' : ℝ} {hr' : 0 < r'} {z : p1SmO hA δ h0 hmono r}
    (hz : z ∈ p1ssV hA δ h0 hmono r r') :
    p1ssXi hA δ h0 hmono (p1ssTau hA δ h0 hmono r' hr' z) = p1ssXi hA δ h0 hmono z :=
  p1ssIncl_val (hr' := hr') hz

lemma p1ss_xi_lt {r : ℝ} (z : p1SmO hA δ h0 hmono r) : ‖p1ssXi hA δ h0 hmono z‖ < r :=
  mem_ball_zero_iff.1 z.2.down.2

lemma isOpen_p1ssV (r r' : ℝ) : IsOpen (p1ssV hA δ h0 hmono r r') :=
  isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp
    (continuous_uliftDown.comp continuous_snd))) continuous_const

/-- **The change of radius maps `{‖ξ‖ < r'} ⊆ O_r` into `{‖ξ‖ < r} ⊆ O_{r'}`.** -/
lemma p1ssTau_mapsTo {r r' : ℝ} (hr' : 0 < r') :
    MapsTo (p1ssTau hA δ h0 hmono r' hr') (p1ssV hA δ h0 hmono r r')
      (p1ssV hA δ h0 hmono r' r) := fun z hz => by
  change ‖p1ssXi hA δ h0 hmono (p1ssTau hA δ h0 hmono r' hr' z)‖ < r
  rw [p1ssTau_xi hz]
  exact p1ss_xi_lt z

/-- **The change of radius back and forth is the identity** on `{‖ξ‖ < r'} ⊆ O_r`. -/
lemma p1ssTau_tau {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') {z : p1SmO hA δ h0 hmono r}
    (hz : z ∈ p1ssV hA δ h0 hmono r r') :
    p1ssTau hA δ h0 hmono r hr (p1ssTau hA δ h0 hmono r' hr' z) = z := by
  have h1 := p1ssTau_mapsTo hr' hz
  refine Prod.ext rfl (ULift.ext _ _ (Subtype.ext ?_))
  change p1ssXi hA δ h0 hmono (p1ssTau hA δ h0 hmono r hr (p1ssTau hA δ h0 hmono r' hr' z)) =
    p1ssXi hA δ h0 hmono z
  rw [p1ssTau_xi h1, p1ssTau_xi hz]

/-- **The image of `{‖ξ‖ < r'} ⊆ O_r` is `{‖ξ‖ < r} ⊆ O_{r'}`.** -/
lemma p1ssTau_image {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    p1ssTau hA δ h0 hmono r' hr' '' p1ssV hA δ h0 hmono r r' = p1ssV hA δ h0 hmono r' r :=
  (InvOn.bijOn (f' := p1ssTau hA δ h0 hmono r hr)
    ⟨fun _ hz => p1ssTau_tau hr hr' hz, fun _ hz => p1ssTau_tau hr' hr hz⟩
    (p1ssTau_mapsTo hr') (p1ssTau_mapsTo hr)).image_eq

/-- **The change of radius is sc-smooth on `{‖ξ‖ < r'}`**: the identity on `Conf₃(S²)` times
the restriction of the identity of `H₀`. -/
theorem p1ssTau_isScSmoothOn {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    (p1SmPoly hA δ h0 hmono hr).IsScSmoothOn (p1SmPoly hA δ h0 hmono hr')
      (p1ssTau hA δ h0 hmono r' hr') (p1ssV hA δ h0 hmono r r') := by
  have := p1SmO_paracompact hA δ h0 hmono hr
  have := p1SmO_paracompact hA δ h0 hmono hr'
  have hV := isOpen_p1ssV (hA := hA) (δ := δ) (h0 := h0) (hmono := hmono) r r'
  -- the inclusion of balls, on `{‖ξ‖ < r'}`
  have hUo : IsOpen {b : ULift.{1} (p1SmB hA δ h0 hmono r) | ‖b.down.1‖ < r'} :=
    isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_uliftDown))
      continuous_const
  have hincl : (saUPolyR (p1sm_isScRetract_ball hA δ h0 hmono r) ⟨0, mem_ball_self hr⟩).IsScSmoothOn
      (saUPolyR (p1sm_isScRetract_ball hA δ h0 hmono r') ⟨0, mem_ball_self hr'⟩)
      (p1ssIncl hA δ h0 hmono r' hr') {b | ‖b.down.1‖ < r'} :=
    saC_isScSmoothOn_retract _ _ _ _ hUo (isScDomain_univ _)
      (isScSmooth_id (isScDomain_univ _)) (fun _ _ => trivial) fun _ hb => p1ssIncl_val hb
  have hsnd := (MPolyfold.isScSmoothMap_snd (P := p1ConfPoly)
    (Q := saUPolyR (p1sm_isScRetract_ball hA δ h0 hmono r) ⟨0, mem_ball_self hr⟩)).mono hV
      (subset_univ _)
  have hfst := (MPolyfold.isScSmoothMap_fst (P := p1ConfPoly)
    (Q := saUPolyR (p1sm_isScRetract_ball hA δ h0 hmono r) ⟨0, mem_ball_self hr⟩)).mono hV
      (subset_univ _)
  exact hfst.prodMk (hincl.comp hsnd fun _ hz => hz)

/-- **The change of radius is an sc-diffeomorphism** from `{‖ξ‖ < r'} ⊆ O_r` onto
`{‖ξ‖ < r} ⊆ O_{r'}`, with inverse the change of radius back. -/
theorem p1ssTau_isScDiffeoOn {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    (p1SmPoly hA δ h0 hmono hr).IsScDiffeoOn (p1SmPoly hA δ h0 hmono hr')
      (p1ssTau hA δ h0 hmono r' hr') (p1ssTau hA δ h0 hmono r hr)
      (p1ssV hA δ h0 hmono r r') (p1ssV hA δ h0 hmono r' r) :=
  ⟨p1ssTau_isScSmoothOn hr hr', p1ssTau_isScSmoothOn hr' hr, p1ssTau_mapsTo hr',
    p1ssTau_mapsTo hr, fun _ hz => p1ssTau_tau hr hr' hz, fun _ hz => p1ssTau_tau hr' hr hz⟩

/-- **For `r ≤ r'` the change of radius is defined on all of `O_r`.** -/
lemma p1ssV_eq_univ {r r' : ℝ} (h : r ≤ r') : p1ssV hA δ h0 hmono r r' = univ :=
  eq_univ_of_forall fun z => lt_of_lt_of_le (p1ss_xi_lt z) h

/-- **For `r = r'` the change of radius is the identity.** -/
lemma p1ssTau_self {r : ℝ} (hr : 0 < r) (z : p1SmO hA δ h0 hmono r) :
    p1ssTau hA δ h0 hmono r hr z = z := by
  refine Prod.ext rfl (ULift.ext _ _ (Subtype.ext ?_))
  change (p1ssIncl hA δ h0 hmono r hr z.2).down.1 = z.2.down.1
  exact p1ssIncl_val (p1ss_xi_lt z)

end Tau

/-! ## 4. The transition sets of the smooth chart -/

section Trans

variable {A : SectionAtlas (E := E2) sphere3 ncMU} {hA : DiscsInCharts A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {r r' : ℝ} (hr : 0 < r) (hrR : r ≤ p1SmRad hA δ h0 hmono) (hr' : 0 < r')
  (hrR' : r' ≤ p1SmRad hA δ h0 hmono) {d : ℝ}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (h₁ : p1SmOb hA δ h0 hmono hrR d ⊆ ⋃ i, Ob i) (h₂ : p1SmOb hA δ h0 hmono hrR' d ⊆ ⋃ i, Ob i)

/-- **The smooth chart of radius `r` on the family `t4gCat Ob haut`** (`t4gLiftU`). -/
abbrev p1ssLift : (t4gCat Ob haut).Uniformizer :=
  t4gLiftU (hfin' := t4gOb_finite Ob haut) h₁ (p1SmUnif hA δ h0 hmono hr hrR d)

instance p1ssLift_subsingleton : Subsingleton (p1ssLift hr hrR h₁ (haut := haut)).G :=
  inferInstanceAs (Subsingleton PUnit)

lemma p1ssLift_obj (z : p1SmO hA δ h0 hmono r) :
    ((p1ssLift hr hrR h₁ (haut := haut)).obj z).1 =
      p1SmStableMap hA δ h0 hmono z.1 (p1ssXi hA δ h0 hmono z)
        (p1SmB_lt hA δ h0 hmono hrR z.2.down) d := rfl

/-- **Two objects of the smooth charts of radii `r`, `r'` are isomorphic iff they are at the same
point** `(p, ξ)`. -/
theorem p1ss_lift_iso_iff (z : p1SmO hA δ h0 hmono r) (z' : p1SmO hA δ h0 hmono r') :
    Nonempty (StableMap.Iso ((p1ssLift hr hrR h₁ (haut := haut)).obj z).1
      ((p1ssLift hr' hrR' h₂ (haut := haut)).obj z').1) ↔
      z.1 = z'.1 ∧ p1ssXi hA δ h0 hmono z = p1ssXi hA δ h0 hmono z' := by
  rw [p1ssLift_obj, p1ssLift_obj]
  exact p1ss_iso_iff

/-- **Every isomorphism between objects of the smooth charts is the identity of `S²`.** -/
theorem p1ss_lift_iso_apply {z : p1SmO hA δ h0 hmono r} {z' : p1SmO hA δ h0 hmono r'}
    (f : StableMap.Iso ((p1ssLift hr hrR h₁ (haut := haut)).obj z).1
      ((p1ssLift hr' hrR' h₂ (haut := haut)).obj z').1) (y : S2) : f.φ.φ y = y :=
  (p1ss_iso_eq (hξ := p1SmB_lt hA δ h0 hmono hrR z.2.down)
    (hξ' := p1SmB_lt hA δ h0 hmono hrR' z'.2.down) f).1 y

/-- **The change of radius is a chart map** `Ψ_r → Ψ_{r'}` on `{‖ξ‖ < r'}`
(`T4gChartTo`): an sc-diffeomorphism onto `{‖ξ‖ < r}`, with `Ψ_r(q) = Ψ_{r'}(τ q)`, and every
object of `Ψ_r` isomorphic to an object of `Ψ_{r'}` is at a point with `‖ξ‖ < r'`. -/
theorem p1ss_chartTo :
    T4gChartTo (p1ssLift hr hrR h₁ (haut := haut)) (p1ssLift hr' hrR' h₂ (haut := haut))
      (p1ssV hA δ h0 hmono r r') (p1ssTau hA δ h0 hmono r' hr')
      (p1ssTau hA δ h0 hmono r hr) where
  diffeo := by
    have hd := p1ssTau_isScDiffeoOn (hA := hA) (δ := δ) (h0 := h0) (hmono := hmono) hr hr'
    rw [← p1ssTau_image hr hr'] at hd
    exact hd
  iso q hq := (p1ss_lift_iso_iff hr hrR hr' hrR' h₁ h₂ _ _).2 ⟨rfl, (p1ssTau_xi hq).symm⟩
  dom q z hqz := by
    obtain ⟨-, e⟩ := (p1ss_lift_iso_iff hr hrR hr' hrR' h₁ h₂ q z).1 hqz
    change ‖p1ssXi hA δ h0 hmono q‖ < r'
    rw [e]
    exact p1ss_xi_lt z

/-- **The local transition property of `(Ψ_r, Ψ_{r'})`** (Theorem 3.13 for this pair). -/
theorem p1ss_localTrans :
    T4gLocalTrans Ob haut (p1ssLift hr hrR h₁ (haut := haut))
      (p1ssLift hr' hrR' h₂ (haut := haut)) :=
  (p1ss_chartTo hr hrR hr' hrR' h₁ h₂).localTrans

/-- **The local transition property of `(Ψ_{r'}, Ψ_r)`.** -/
theorem p1ss_localTrans_inv :
    T4gLocalTrans Ob haut (p1ssLift hr' hrR' h₂ (haut := haut))
      (p1ssLift hr hrR h₁ (haut := haut)) :=
  (p1ss_chartTo hr hrR hr' hrR' h₁ h₂).localTrans_inv

/-- **Every element of `M(Ψ_r, Ψ_{r'})` has the target `τ(source)`**: the same `p` and `ξ`. -/
theorem p1ss_trans_tgt
    (h : (p1ssLift hr hrR h₁ (haut := haut)).Trans (p1ssLift hr' hrR' h₂ (haut := haut))) :
    h.src ∈ p1ssV hA δ h0 hmono r r' ∧ h.tgt = p1ssTau hA δ h0 hmono r' hr' h.src ∧
      h.tgt.1 = h.src.1 ∧ p1ssXi hA δ h0 hmono h.tgt = p1ssXi hA δ h0 hmono h.src := by
  obtain ⟨f⟩ := t4g_iso_of_trans h
  obtain ⟨hV, e⟩ := (p1ss_chartTo hr hrR hr' hrR' h₁ h₂).eq_tau f
  refine ⟨hV, e, ?_, ?_⟩
  · rw [e]; rfl
  · rw [e]; exact p1ssTau_xi hV

/-- **The same chart twice: every element of `M(Ψ_sm, Ψ_sm)` has target equal to its source.** -/
theorem p1ss_trans_self
    (h : (p1ssLift hr hrR h₁ (haut := haut)).Trans (p1ssLift hr hrR h₁ (haut := haut))) :
    h.tgt = h.src := by
  rw [(p1ss_trans_tgt hr hrR hr hrR h₁ h₁ h).2.1]
  exact p1ssTau_self hr _

/-- **The same chart twice: the local transition property with `τ = id` on all of `O_sm`.** -/
theorem p1ss_localTrans_self :
    T4gLocalTrans Ob haut (p1ssLift hr hrR h₁ (haut := haut))
      (p1ssLift hr hrR h₁ (haut := haut)) := by
  intro h
  refine ⟨univ, id, id, isOpen_univ, mem_univ _, (p1ss_trans_self hr hrR h₁ h).symm,
    fun q _ => ⟨StableMap.Iso.refl _⟩, ?_⟩
  rw [image_id]
  exact ⟨MPolyfold.isScSmoothMap_id, MPolyfold.isScSmoothMap_id, mapsTo_id _, mapsTo_id _,
    fun _ _ => rfl, fun _ _ => rfl⟩

end Trans

/-! ## 5. Witnesses -/

section Witness

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ)

/-- The two radii `p1SmRad` and `p1SmRad / 2`. -/
def p1ssR (b : Bool) : ℝ := cond b (p1SmRad hA δ h0 hmono) (p1SmRad hA δ h0 hmono / 2)

lemma p1ssR_pos (b : Bool) : 0 < p1ssR hA δ h0 hmono b := by
  have := p1SmRad_pos hA δ h0 hmono
  cases b
  · exact half_pos this
  · exact this

lemma p1ssR_le (b : Bool) : p1ssR hA δ h0 hmono b ≤ p1SmRad hA δ h0 hmono := by
  have := p1SmRad_pos hA δ h0 hmono
  cases b
  · exact half_le_self this.le
  · exact le_rfl

/-- **The hypothesis `haut` holds for the family of the two smooth charts.** -/
theorem p1ss_haut_witness :
    ∀ α ∈ ⋃ b, p1SmOb hA δ h0 hmono (p1ssR_le hA δ h0 hmono b) d,
      ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α :=
  p1ss_haut_iUnion hA δ h0 hmono (p1ssR hA δ h0 hmono) (p1ssR_le hA δ h0 hmono) d

/-- **The hypotheses of `p1ss_chartTo` are satisfiable**: the smooth charts of radii
`p1SmRad / 2` and `p1SmRad` in the family of the two. -/
theorem p1ss_chartTo_witness :
    T4gChartTo
      (p1ssLift (p1ssR_pos hA δ h0 hmono false) (p1ssR_le hA δ h0 hmono false)
        (subset_iUnion (fun b => p1SmOb hA δ h0 hmono (p1ssR_le hA δ h0 hmono b) d) false)
        (haut := p1ss_haut_witness hA δ h0 hmono d))
      (p1ssLift (p1ssR_pos hA δ h0 hmono true) (p1ssR_le hA δ h0 hmono true)
        (subset_iUnion (fun b => p1SmOb hA δ h0 hmono (p1ssR_le hA δ h0 hmono b) d) true)
        (haut := p1ss_haut_witness hA δ h0 hmono d))
      (p1ssV hA δ h0 hmono (p1ssR hA δ h0 hmono false) (p1ssR hA δ h0 hmono true))
      (p1ssTau hA δ h0 hmono _ (p1ssR_pos hA δ h0 hmono true))
      (p1ssTau hA δ h0 hmono _ (p1ssR_pos hA δ h0 hmono false)) :=
  p1ss_chartTo _ _ _ _ _ _

end Witness

end GWMemoir
