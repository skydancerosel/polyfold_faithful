import GWMemoir.GwIsoTransSet
import GWMemoir.GwIsoFullFaith
import GWMemoir.SaQFredS
import GWMemoir.Reductions
import GWMemoir.Evaluation

/-!
# Core-smoothness and Theorem 3.13 for the uniformizer at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (core-smoothness,
pp. 27–28) and Theorem 3.13 (p. 70), for the uniformizer `Ψ = gwIsoF_unif` over the full core
`O = {(a, v) : |a| < a₁, π_a v = v}` at the self-node `sphereNode`, with isotropy
`ℤ/2 = {1, σ}`, `σ ∗ (a, v) = (a, R v)`.

The domain of `Ψ(a, v)` is `sphereNode` for `a = 0` and the torus `S_a` for `a ≠ 0`. Both
contain the core `S² \ (D_x ∪ D_y)` (`gwIsoT_Core`) canonically; a domain isomorphism is read on
it as a map of `S²` (`gwIsoTC_coreMap`). Core-smoothness of a germ `q ↦ Φ(q)` on `V` asks that
`(q, z) ↦ φ_q(z)` be sc-smooth on `V × core`, `S²` with its constant sc-structure.

* `gwIsoTC_core`, `gwIsoTC_isOpen_core`, `gwIsoTC_dom_core`: the core is open and invariant
  under `R`; `gwIsoTC_pt1_core`, `gwIsoTC_R_pt1_ne`: `e₁` lies in the core and `R e₁ ≠ e₁`.
* `gwIsoTC_isScSmoothMap_of_contMDiff`: a smooth self-map of a finite-dimensional manifold is
  sc-smooth for the constant sc-structure; so `R` is (`gwIsoTC_dom_isScSmooth`).
* `gwIsoTC_IsCorePt`, `gwIsoTC_IsCorePt_inj`, `gwIsoTC_IsCorePt_val`: the core points of
  `sphereNode` and of `S_a`; `S_a` determines `a` (`gwIsoF_surf_eq`), so the reading is
  well defined.
* **`gwIsoTC_coreMap_morG`**: the morphism `Ψ(g, (a, v))` reads on the core as `g` acting on
  `S²`, for every `a` (on `S_a` through `gwIsoT_dIso_core`).
* **`gwIsoTC_CS`**: core-smoothness, for every uniformizer construction on `gwIsoF_cat`.
* **`gwIsoTC_CS_hat`**: the germs `q ↦ Ψ̂(g, q)`, i.e. `(a, v) ↦ (a, g v)` with `g_a`, are
  core-smooth on every open set.
* **`gwIsoTC_germ_eventually_hat`**: a core-smooth germ with `s ∘ Φ = id` agrees near each
  point with one of the two germs `q ↦ Ψ̂(1, q)`, `q ↦ Ψ̂(σ, q)`: the element `g_q` with
  `Φ(q) = Ψ̂(g_q, q)` is locally constant, since `φ_q(e₁) ∈ {e₁, R e₁}` depends continuously
  on `q`. This holds also at the fixed points of `σ`, where the targets of the two germs meet.
* **`gwIsoTC_theorem_3_13`**: Theorem 3.13 for the uniformizer construction `F(α) = {Ψ}` on
  `gwIsoF_cat` and this core-smoothness: existence and uniqueness of the transition germs.
* **`gwIsoTC_open_not_unique`**: for `E ≠ 0` the openness of `V` alone does not give uniqueness:
  the germ that is `Ψ̂(σ, q)` on the fixed points of `σ` and `Ψ̂(1, q)` elsewhere has an open
  domain, `s ∘ Φ = id`, the identity as target map and `Φ(0) = Ψ̂(σ, 0)`, and agrees with
  `q ↦ Ψ̂(σ, q)` on no neighbourhood of the centre (local faithfulness,
  `gwIsoF_isLocallyFaithful`). It is not core-smooth.
* `gwIsoTC_witness`: for every `E ≠ 0`, `ω` and cut-off, all hypotheses hold, Theorem 3.13
  holds and the germ above exists.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The core of `S²` -/

section Core

/-- **The core** `S² \ (D_x ∪ D_y)`, `D_y = R(D_x)`, as a subset of `S²`. -/
def gwIsoTC_core : Set S2 := {p | ¬ nodeSa_disc p ∧ ¬ nodeSa_disc (gwIso_R p)}

lemma gwIsoTC_isOpen_core : IsOpen gwIsoTC_core :=
  saQS_isOpen_core.inter (saQS_isOpen_core.preimage gwIso_R.continuous)

lemma gwIsoTC_dom_core (g : Multiplicative (ZMod 2)) {z : S2} (hz : z ∈ gwIsoTC_core) :
    gwIso_dom g z ∈ gwIsoTC_core := by
  unfold gwIso_dom
  split_ifs
  · exact hz
  · exact (gwIsoT_Rcore ⟨z, hz⟩).2

lemma gwIsoTC_dom_one (z : S2) : gwIso_dom 1 z = z := if_pos rfl

lemma gwIsoTC_dom_sigma (z : S2) : gwIso_dom (Multiplicative.ofAdd 1) z = gwIso_R z :=
  if_neg gwIso_one_ne_zero

lemma gwIsoTC_pt1_ne_pt2 : pt 1 ≠ pt 2 := by
  intro h
  have h1 : nodeU_chart (pt 2) = Complex.I := h ▸ nodeU_chart_pt1
  have h2 : nodeU_chart (pt 2) = 0 := (nodeSa_chi_eq_zero_iff (pt_ne_neg 2)).2 rfl
  exact Complex.I_ne_zero (h1.symm.trans h2)

/-- `e₁` lies in the core: `χ(e₁) = i`. -/
lemma gwIsoTC_pt1_core : pt 1 ∈ gwIsoTC_core := by
  change ¬ nodeSa_disc (pt 1) ∧ ¬ nodeSa_disc (gwIso_R (pt 1))
  rw [gwIsoT_core_iff, nodeU_chart_pt1, Complex.norm_I]
  refine ⟨pt_ne_neg 1, gwIsoTC_pt1_ne_pt2, ?_, ?_⟩
  · rw [← Real.exp_zero, Real.exp_lt_exp]; nlinarith [Real.pi_pos]
  · rw [← Real.exp_zero, Real.exp_lt_exp]; nlinarith [Real.pi_pos]

/-- `R` moves `e₁`. -/
lemma gwIsoTC_R_pt1_ne : gwIso_R (pt 1) ≠ pt 1 := by
  intro h
  have e := gwIso_R_pt1
  rw [h] at e
  have : ((pt 1 : S2) : E3) 1 = 1 := by simp [pt]
  rw [this] at e
  norm_num at e

end Core

/-! ## 2. `S²` with the constant sc-structure -/

section Sphere

/-- `S²` as an M-polyfold (constant sc-structure). -/
abbrev gwIsoTC_S2Poly : MPolyfold S2 := manifoldMPolyfold 𝓘(ℝ, E2) S2 (Homeomorph.refl S2)

/-- **A smooth self-map of `S²` is sc-smooth** for the constant sc-structure. -/
theorem gwIsoTC_isScSmoothMap_of_contMDiff {f : S2 → S2}
    (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f) :
    gwIsoTC_S2Poly.IsScSmoothMap gwIsoTC_S2Poly f := by
  refine MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ hf.continuous.continuousOn
    fun x _ => ?_
  set e := chartAt E2 x
  set e' := chartAt E2 (f x)
  set φ := manifoldChart 𝓘(ℝ, E2) (Homeomorph.refl S2) e
  set ψ := manifoldChart 𝓘(ℝ, E2) (Homeomorph.refl S2) e'
  set V : Set S2 := e.source ∩ f ⁻¹' e'.source
  have hVo : IsOpen V := e.open_source.inter (e'.open_source.preimage hf.continuous)
  have hVφ : V ⊆ φ.source := fun y hy => hy.1
  refine ⟨φ, ψ, V, isChart_manifoldChart_chartAt _ x, isChart_manifoldChart_chartAt _ (f x), hVo,
    ⟨mem_chart_source E2 x, mem_chart_source E2 (f x)⟩, fun y hy => ⟨trivial, hy.1⟩,
    fun y hy => hy.2, ?_⟩
  obtain ⟨W, hW, hWeq⟩ := φ.exists_isOpen_image_eq hVφ hVo
  have hS : IsOpen (φ '' V) := by
    rw [hWeq]
    exact (e.isOpen_extend_target (I := 𝓘(ℝ, E2))).inter hW
  have hc := (contMDiffOn_iff.1 (hf.contMDiffOn (s := univ))).2 x (f x)
  refine isScSmoothRetractMap_const_of_contDiffOn (V := E2) (V' := E2) hS (hc.mono ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨(extChartAt 𝓘(ℝ, E2) x).map_source (by rw [extChartAt_source]; exact hy.1), ?_⟩
    change (extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x y) ∈
      univ ∩ f ⁻¹' (extChartAt 𝓘(ℝ, E2) (f x)).source
    rw [(extChartAt 𝓘(ℝ, E2) x).left_inv (by rw [extChartAt_source]; exact hy.1),
      extChartAt_source]
    exact ⟨trivial, hy.2⟩
  · rintro _ ⟨y, hy, rfl⟩
    change ψ (f (φ.symm (φ y))) ∈ ψ.model.O
    rw [φ.symm_apply_apply (hVφ hy)]
    exact ψ.mapsTo_model _ hy.2

/-- `g ∈ ℤ/2` acts on `S²` by sc-smooth maps (`1` and `R`). -/
theorem gwIsoTC_dom_isScSmooth (g : Multiplicative (ZMod 2)) :
    gwIsoTC_S2Poly.IsScSmoothMap gwIsoTC_S2Poly (gwIso_dom g) := by
  rcases gwIso_dom_cases g with ⟨-, h⟩ | ⟨-, h⟩
  · rw [show gwIso_dom g = id from funext h]
    exact MPolyfold.isScSmoothMap_id
  · rw [show gwIso_dom g = gwIso_R from funext h]
    exact gwIsoTC_isScSmoothMap_of_contMDiff gwIso_R.contMDiff

end Sphere

/-! ## 3. Domain isomorphisms read on the core -/

section Read

/-- **The core points** of the domains `sphereNode` and `S_a`: `x ∈ X` is the core point `z`
when `X = sphereNode` and `x = z`, or `X = S_a` and `x` is `z` in the copy of the core in
`S_a`. -/
def gwIsoTC_IsCorePt (X : NodalSurface 1) (x : X.S) (z : S2) : Prop :=
  ∃ hz : z ∈ gwIsoTC_core,
    (∃ h : X = sphereNode, cast (congrArg NodalSurface.S h) x = z) ∨
    ∃ (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : X = gwIsoT_surf ha0 ha),
      cast (congrArg NodalSurface.S h) x = (Sum.inl ⟨z, hz⟩ : gwIsoT_Sa a)

lemma gwIsoTC_surf_ne_sphere {a : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2}
    (h : gwIsoT_surf ha0 ha = sphereNode) : False :=
  gwIsoF_no_iso_TS (gwIsoF_iso_of_eq h).some

lemma gwIsoTC_surf_inj {a a' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {ha0' : a' ≠ 0}
    {ha' : ‖a'‖ < 1 / 2} (h : gwIsoT_surf ha0 ha = gwIsoT_surf ha0' ha') : a = a' :=
  gwIsoF_surf_eq ha0 ha ha0' ha' (gwIsoF_iso_of_eq h).some

/-- A core point `z` has at most one point `x` of the domain. -/
lemma gwIsoTC_IsCorePt_inj {X : NodalSurface 1} {x x' : X.S} {z : S2}
    (h1 : gwIsoTC_IsCorePt X x z) (h2 : gwIsoTC_IsCorePt X x' z) : x = x' := by
  obtain ⟨hz, ⟨hX, e⟩ | ⟨a, ha0, ha, hX, e⟩⟩ := h1 <;>
    obtain ⟨hz', ⟨hX', e'⟩ | ⟨a', ha0', ha', hX', e'⟩⟩ := h2
  · subst hX
    rw [cast_eq] at e e'
    exact e.trans e'.symm
  · exact (gwIsoTC_surf_ne_sphere (hX'.symm.trans hX)).elim
  · exact (gwIsoTC_surf_ne_sphere (hX.symm.trans hX')).elim
  · obtain rfl := gwIsoTC_surf_inj (hX.symm.trans hX')
    obtain rfl : ha0 = ha0' := rfl
    obtain rfl : ha = ha' := rfl
    subst hX
    rw [cast_eq] at e e'
    rw [e, e']

/-- A point `x` of the domain is at most one core point. -/
lemma gwIsoTC_IsCorePt_val {X : NodalSurface 1} {x : X.S} {z z' : S2}
    (h1 : gwIsoTC_IsCorePt X x z) (h2 : gwIsoTC_IsCorePt X x z') : z = z' := by
  obtain ⟨hz, ⟨hX, e⟩ | ⟨a, ha0, ha, hX, e⟩⟩ := h1 <;>
    obtain ⟨hz', ⟨hX', e'⟩ | ⟨a', ha0', ha', hX', e'⟩⟩ := h2
  · subst hX
    rw [cast_eq] at e e'
    exact e.symm.trans e'
  · exact (gwIsoTC_surf_ne_sphere (hX'.symm.trans hX)).elim
  · exact (gwIsoTC_surf_ne_sphere (hX.symm.trans hX')).elim
  · obtain rfl := gwIsoTC_surf_inj (hX.symm.trans hX')
    obtain rfl : ha0 = ha0' := rfl
    obtain rfl : ha = ha' := rfl
    subst hX
    rw [cast_eq] at e e'
    exact congrArg Subtype.val (Sum.inl_injective (e.symm.trans e'))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {om : SymplecticForm E E}
  {k : ℕ} {d : ℝ}

/-- **The domain isomorphism of a morphism `φ : α → α'`, read on the core** (memoir
pp. 27–28): `z ↦ z'` with `φ(x) = x'` for the core points `x ↦ z` of `S_α` and `x' ↦ z'` of
`S_{α'}`. -/
def gwIsoTC_coreMap (φ : GWMor om 1 k d) (z : S2) : S2 :=
  @Classical.epsilon S2 ⟨pt 0⟩ fun z' => ∃ x, gwIsoTC_IsCorePt φ.1.dom x z ∧
    gwIsoTC_IsCorePt φ.2.1.dom (φ.2.2.φ.φ x) z'

lemma gwIsoTC_coreMap_eq {φ : GWMor om 1 k d} {z z' : S2} {x : φ.1.dom.S}
    (h1 : gwIsoTC_IsCorePt φ.1.dom x z) (h2 : gwIsoTC_IsCorePt φ.2.1.dom (φ.2.2.φ.φ x) z') :
    gwIsoTC_coreMap φ z = z' := by
  have hex : ∃ z'', ∃ x, gwIsoTC_IsCorePt φ.1.dom x z ∧
      gwIsoTC_IsCorePt φ.2.1.dom (φ.2.2.φ.φ x) z'' := ⟨z', x, h1, h2⟩
  have hs : ∃ x, gwIsoTC_IsCorePt φ.1.dom x z ∧
      gwIsoTC_IsCorePt φ.2.1.dom (φ.2.2.φ.φ x) (gwIsoTC_coreMap φ z) :=
    Classical.epsilon_spec hex
  obtain ⟨x', h1', h2'⟩ := hs
  obtain rfl := gwIsoTC_IsCorePt_inj h1' h1
  exact gwIsoTC_IsCorePt_val h2' h2

end Read

section Mor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "KK" => ScSplicing.core (gwIsoKS_splicing S j hβ hF hD hδ0)
local notation "MG" => gwIsoF_morG om S j hD hS hF hδ0 hδ hβ

/-- **`Ψ(g, (a, v))` reads on the core as `g` acting on `S²`**, for `a = 0` (on `sphereNode`)
and for `a ≠ 0` (on `S_a`, `gwIsoT_dIso_core`). -/
theorem gwIsoTC_coreMap_morG (g : Multiplicative (ZMod 2)) (q : KK) {z : S2}
    (hz : z ∈ gwIsoTC_core) : gwIsoTC_coreMap (MG g q) z = gwIso_dom g z := by
  by_cases h : q.1.1 = 0
  · rw [gwIsoF_morG_zero om S j hD hS hF hδ0 hδ hβ g h]
    refine gwIsoTC_coreMap_eq (x := z) ⟨hz, Or.inl ⟨rfl, rfl⟩⟩
      ⟨gwIsoTC_dom_core g hz, Or.inl ⟨rfl, ?_⟩⟩
    exact gwIsoU_dIso_apply g z
  · rw [gwIsoF_morG_ne om S j hD hS hF hδ0 hδ hβ g h]
    have hlt := gwIsoG_core_lt S j hD hF hδ0 hβ q.2
    obtain ⟨hp, e⟩ := gwIsoT_dIso_core h hlt g ⟨z, hz⟩
    refine gwIsoTC_coreMap_eq (x := (Sum.inl ⟨z, hz⟩ : gwIsoT_Sa q.1.1))
      ⟨hz, Or.inr ⟨q.1.1, h, hlt, rfl, rfl⟩⟩ ⟨hp, Or.inr ⟨q.1.1, h, hlt, rfl, ?_⟩⟩
    exact e

end Mor

/-! ## 4. Core-smoothness and Theorem 3.13 -/

section Thm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "CC" => gwIsoF_cat om S j hD hS hF hδ0 hδ hβ
local notation "PSI" => gwIsoF_unif om S j hD hS hF hδ0 hδ hβ
local notation "UC" => gwIsoF_UC om S j hD hS hF hδ0 hδ hβ
local notation "SIG" => gwIsoTS_sig om S j hD hS hF hδ0 hδ hβ

/-- **Core-smoothness** (memoir pp. 27–28) for a uniformizer construction on `gwIsoF_cat`: the
domain isomorphisms of a germ `q ↦ Φ(q)`, read on the core, form an sc-smooth family
`(q, z) ↦ φ_q(z)` on `V × (S² \ (D_x ∪ D_y))`. -/
def gwIsoTC_CS (U : (CC).UniformizerConstruction) : CSPred U := fun Ψ _ Φ V =>
  letI := MPolyfold.paracompactSpace_prod Ψ.1.P gwIsoTC_S2Poly
  (Ψ.1.P.prod gwIsoTC_S2Poly).IsScSmoothOn gwIsoTC_S2Poly
    (fun x => gwIsoTC_coreMap (Φ x.1).mor.1 x.2) (V ×ˢ gwIsoTC_core)

/-- `Ψ` as a member of its uniformizer construction. -/
abbrev gwIsoTC_unif : (UC).Unif :=
  ⟨PSI, gwIsoF_center om S j hD hS hF hδ0 hδ hβ, mem_singleton _⟩

/-- **The germs `q ↦ Ψ̂(g, q)` are core-smooth** on every open set: on the core they read as
`(q, z) ↦ g z`. -/
theorem gwIsoTC_CS_hat (Ψ : (UC).Unif) (g : Ψ.1.G) {V : Set Ψ.1.O} (hV : IsOpen V) :
    gwIsoTC_CS om S j hD hS hF hδ0 hδ hβ UC Ψ Ψ (fun q => Ψ.1.hat (g, q)) V := by
  obtain ⟨Ψ, α, hΨ⟩ := Ψ
  obtain rfl : Ψ = PSI := hΨ
  let _ := MPolyfold.paracompactSpace_prod (PSI).P gwIsoTC_S2Poly
  have hsm : ((PSI).P.prod gwIsoTC_S2Poly).IsScSmoothOn gwIsoTC_S2Poly
      (gwIso_dom g.down ∘ Prod.snd) (V ×ˢ gwIsoTC_core) :=
    (MPolyfold.IsScSmoothMap.comp (gwIsoTC_dom_isScSmooth g.down)
      (MPolyfold.isScSmoothMap_snd (PSI).P gwIsoTC_S2Poly)).mono
      (hV.prod gwIsoTC_isOpen_core) (subset_univ _)
  refine hsm.congr fun x hx => ?_
  exact (gwIsoTC_coreMap_morG om S j hD hS hF hδ0 hδ hβ g.down x.1.down hx.2).symm

lemma gwIsoTC_R_dom_ne (g : GwIsoUG) :
    gwIso_R (gwIso_dom g.down (pt 1)) ≠ gwIso_dom g.down (pt 1) := by
  rcases gwIsoTS_G_cases g with rfl | rfl
  · rw [show (1 : GwIsoUG).down = 1 from rfl, gwIsoTC_dom_one]
    exact gwIsoTC_R_pt1_ne
  · rw [show gwIsoTS_σ.down = Multiplicative.ofAdd 1 from rfl, gwIsoTC_dom_sigma, gwIso_R_R]
    exact gwIsoTC_R_pt1_ne.symm

lemma gwIsoTC_dom_eq_or (g g₀ : GwIsoUG) :
    g = g₀ ∨ gwIso_dom g.down (pt 1) = gwIso_R (gwIso_dom g₀.down (pt 1)) := by
  have e1 : (1 : GwIsoUG).down = 1 := rfl
  have eσ : gwIsoTS_σ.down = Multiplicative.ofAdd 1 := rfl
  rcases gwIsoTS_G_cases g with rfl | rfl <;> rcases gwIsoTS_G_cases g₀ with rfl | rfl
  · exact Or.inl rfl
  · right
    rw [e1, eσ, gwIsoTC_dom_one, gwIsoTC_dom_sigma, gwIso_R_R]
  · right
    rw [e1, eσ, gwIsoTC_dom_one, gwIsoTC_dom_sigma]
  · exact Or.inl rfl

/-- **A core-smooth germ is locally one of the two germs `q ↦ Ψ̂(g, q)`**: if `s ∘ Φ = id` on
the open set `V` and `Φ(q₀) = Ψ̂(g₀, q₀)`, then `Φ(q) = Ψ̂(g₀, q)` near `q₀`. The value
`φ_q(e₁)` is `e₁` or `R e₁ ≠ e₁` and depends continuously on `q`. -/
theorem gwIsoTC_germ_eventually_hat (Ψ : (UC).Unif) {Φ : Ψ.1.O → Ψ.1.Trans Ψ.1}
    {V : Set Ψ.1.O} (hV : IsOpen V) (hs : ∀ q ∈ V, (Φ q).src = q)
    (hCS : gwIsoTC_CS om S j hD hS hF hδ0 hδ hβ UC Ψ Ψ Φ V) {q₀ : Ψ.1.O} (hq₀ : q₀ ∈ V)
    {g₀ : Ψ.1.G} (h₀ : Φ q₀ = Ψ.1.hat (g₀, q₀)) :
    ∃ W : Set Ψ.1.O, IsOpen W ∧ q₀ ∈ W ∧ W ⊆ V ∧ ∀ q ∈ W, Φ q = Ψ.1.hat (g₀, q) := by
  obtain ⟨Ψ, α, hΨ⟩ := Ψ
  obtain rfl : Ψ = PSI := hΨ
  let _ := MPolyfold.paracompactSpace_prod (PSI).P gwIsoTC_S2Poly
  set f : (PSI).O → S2 := fun q => gwIsoTC_coreMap (Φ q).mor.1 (pt 1) with hf_def
  have hf : ContinuousOn f V :=
    hCS.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun q hq => ⟨hq, gwIsoTC_pt1_core⟩
  have hval : ∀ q (g : (PSI).G), Φ q = (PSI).hat (g, q) → f q = gwIso_dom g.down (pt 1) := by
    intro q g hg
    rw [hf_def]
    dsimp only
    rw [hg]
    exact gwIsoTC_coreMap_morG om S j hD hS hF hδ0 hδ hβ g.down q.down gwIsoTC_pt1_core
  set w := gwIso_dom g₀.down (pt 1)
  refine ⟨V ∩ f ⁻¹' {gwIso_R w}ᶜ, hf.isOpen_inter_preimage hV isOpen_compl_singleton,
    ⟨hq₀, ?_⟩, inter_subset_left, ?_⟩
  · change f q₀ ≠ gwIso_R w
    rw [hval q₀ g₀ h₀]
    exact (gwIsoTC_R_dom_ne g₀).symm
  · rintro q ⟨hq, hqf⟩
    obtain ⟨g, hg⟩ := gwIsoTS_trans_eq_hat om S j hD hS hF hδ0 hδ hβ (Φ q)
    rw [hs q hq] at hg
    rcases gwIsoTC_dom_eq_or g g₀ with e | e
    · rw [hg, e]
    · exact absurd ((hval q g hg).trans e) hqf

/-- **Memoir Theorem 3.13 at the self-node**: every `h ∈ M(Ψ, Ψ)` extends to a core-smooth
transition germ, namely `q ↦ Ψ̂(g, q)` with `h = Ψ̂(g, s(h))`, and two core-smooth germs
through `h` agree near `s(h)`. -/
theorem gwIsoTC_thm313 : Thm313 UC (gwIsoTC_CS om S j hD hS hF hδ0 hδ hβ UC) := by
  intro Ψ Ψ' h
  obtain ⟨Ψ, α, hΨ⟩ := Ψ
  obtain rfl : Ψ = PSI := hΨ
  obtain ⟨Ψ', α', hΨ'⟩ := Ψ'
  obtain rfl : Ψ' = PSI := hΨ'
  obtain ⟨g₀, hg₀⟩ := gwIsoTS_trans_eq_hat om S j hD hS hF hδ0 hδ hβ h
  refine ⟨⟨univ, fun q => (PSI).hat (g₀, q), isOpen_univ, mem_univ _, hg₀.symm,
    fun q _ => rfl, ⟨fun y => g₀⁻¹ • y, ?_⟩,
    gwIsoTC_CS_hat om S j hD hS hF hδ0 hδ hβ ⟨PSI, α, mem_singleton _⟩ g₀ isOpen_univ⟩, ?_⟩
  · have hs := gwIsoTS_isScDiffeo om S j hD hS hF hδ0 hδ hβ g₀
    rw [hs.image_eq]
    exact hs
  · intro V₁ Φ₁ V₂ Φ₂ h₁ h₂
    obtain ⟨W₁, hW₁, hq₁, hW₁V, hE₁⟩ := gwIsoTC_germ_eventually_hat om S j hD hS hF hδ0 hδ hβ
      ⟨PSI, α, mem_singleton _⟩ h₁.1 h₁.2.2.2.1 h₁.2.2.2.2.2 h₁.2.1 (h₁.2.2.1.trans hg₀)
    obtain ⟨W₂, hW₂, hq₂, hW₂V, hE₂⟩ := gwIsoTC_germ_eventually_hat om S j hD hS hF hδ0 hδ hβ
      ⟨PSI, α, mem_singleton _⟩ h₂.1 h₂.2.2.2.1 h₂.2.2.2.2.2 h₂.2.1 (h₂.2.2.1.trans hg₀)
    exact ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hq₁, hq₂⟩, inter_subset_inter hW₁V hW₂V,
      fun q hq => (hE₁ q hq.1).trans (hE₂ q hq.2).symm⟩

/-- **Theorem 3.13** in the form of `GWMemoir.Skeleton`. -/
theorem gwIsoTC_theorem_3_13 : Theorem_3_13 UC (gwIsoTC_CS om S j hD hS hF hδ0 hδ hβ UC) :=
  (theorem_3_13_iff _ _).2 (gwIsoTC_thm313 om S j hD hS hF hδ0 hδ hβ)

/-! ## 5. The openness of `V` alone does not give uniqueness -/

include hS hδ in
/-- **For `E ≠ 0`, uniqueness in Theorem 3.13 needs core-smoothness.** The germ `Φ` with
`Φ(q) = Ψ̂(σ, q)` on the fixed points of `σ` and `Φ(q) = Ψ̂(1, q)` elsewhere satisfies every
clause of a transition germ through `Ψ̂(σ, 0)` with "`V` is open" in place of core-smoothness,
as does `q ↦ Ψ̂(σ, q)`; the two agree on no neighbourhood of the centre `0` (local faithfulness),
and `Φ` is not core-smooth. -/
theorem gwIsoTC_open_not_unique [Nontrivial E] :
    ∃ Φ : (PSI).O → (PSI).Trans (PSI),
      TransGerm UC (fun _ _ _ V => IsOpen V) (gwIsoTC_unif om S j hD hS hF hδ0 hδ hβ)
        (gwIsoTC_unif om S j hD hS hF hδ0 hδ hβ)
        ((PSI).hat (SIG, gwIsoF_zero S j hD hF hδ0 hβ)) univ Φ ∧
      TransGerm UC (fun _ _ _ V => IsOpen V) (gwIsoTC_unif om S j hD hS hF hδ0 hδ hβ)
        (gwIsoTC_unif om S j hD hS hF hδ0 hδ hβ)
        ((PSI).hat (SIG, gwIsoF_zero S j hD hF hδ0 hβ)) univ (fun q => (PSI).hat (SIG, q)) ∧
      (∀ W : Set (PSI).O, IsOpen W → gwIsoF_zero S j hD hF hδ0 hβ ∈ W →
        ¬ EqOn Φ (fun q => (PSI).hat (SIG, q)) W) ∧
      ¬ gwIsoTC_CS om S j hD hS hF hδ0 hδ hβ UC (gwIsoTC_unif om S j hD hS hF hδ0 hδ hβ)
        (gwIsoTC_unif om S j hD hS hF hδ0 hδ hβ) Φ univ := by
  classical
  set z : (PSI).O := gwIsoF_zero S j hD hF hδ0 hβ
  have hz : SIG • z = z := ULift.ext _ _ (Subtype.ext (Prod.ext rfl (map_zero _)))
  let Φ : (PSI).O → (PSI).Trans (PSI) := fun q =>
    if SIG • q = q then (PSI).hat (SIG, q) else (PSI).hat (1, q)
  have hsrc : ∀ q, (Φ q).src = q := fun q => by
    simp only [Φ]
    split_ifs <;> rfl
  have htgt : ∀ q, (Φ q).tgt = q := fun q => by
    simp only [Φ]
    split_ifs with h
    · exact h
    · exact one_smul _ q
  have hΦz : Φ z = (PSI).hat (SIG, z) := if_pos hz
  have hne : ∀ W : Set (PSI).O, IsOpen W → z ∈ W →
      ¬ EqOn Φ (fun q => (PSI).hat (SIG, q)) W := by
    intro W hW hzW hE
    have hfix : ∀ q ∈ W, SIG • q = q := fun q hq => by
      by_contra h
      have e := hE hq
      simp only [Φ, if_neg h] at e
      exact gwIsoTS_hat_ne om S j hD hS hF hδ0 hδ hβ q e
    exact gwIsoTS_σ_ne_one (gwIsoF_isLocallyFaithful om S j hD hS hF hδ0 hδ hβ SIG z
      (Filter.mem_of_superset (hW.mem_nhds hzW) hfix))
  have hid : (fun q => (Φ q).tgt) = id := funext htgt
  have hs := gwIsoTS_isScDiffeo om S j hD hS hF hδ0 hδ hβ SIG
  refine ⟨Φ, ⟨isOpen_univ, mem_univ _, hΦz, fun q _ => hsrc q, ⟨id, ?_⟩, isOpen_univ⟩,
    ⟨isOpen_univ, mem_univ _, rfl, fun _ _ => rfl, ⟨fun y => SIG⁻¹ • y, ?_⟩, isOpen_univ⟩, hne,
    fun hCS => ?_⟩
  · rw [hid, image_id]
    exact ⟨MPolyfold.isScSmoothMap_id, MPolyfold.isScSmoothMap_id, mapsTo_univ _ _,
      mapsTo_univ _ _, fun _ _ => rfl, fun _ _ => rfl⟩
  · rw [hs.image_eq]
    exact hs
  · obtain ⟨W, hW, hzW, -, hE⟩ := gwIsoTC_germ_eventually_hat om S j hD hS hF hδ0 hδ hβ
      (gwIsoTC_unif om S j hD hS hF hδ0 hδ hβ) isOpen_univ (fun q _ => hsrc q) hCS
      (mem_univ z) hΦz
    exact hne W hW hzW fun q hq => hE q hq

end Thm

/-! ## 6. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Witness**: for every `E ≠ 0`, every symplectic form and every cut-off there are an atlas,
an `R`-symmetry, a neck and weights with all hypotheses; Theorem 3.13 holds for the
uniformizer at the self-node with core-smoothness, and `σ` moves a point of the core (so the
transition set has two distinct graphs, and `gwIsoTC_open_not_unique` applies). -/
theorem gwIsoTC_witness [Nontrivial E] (om : SymplecticForm E E) {β : ℝ → ℝ}
    (hβ : IsCutoff β) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A),
      Theorem_3_13 (gwIsoF_UC om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ)
        (gwIsoTC_CS om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ
          (gwIsoF_UC om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ)) ∧
      ∃ q : (gwIsoF_unif om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ).O,
        gwIsoTS_sig om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ • q ≠ q := by
  obtain ⟨A, S, j, hD, hS, hF, -, -, ⟨g, q, hg, hq, -⟩, -, -⟩ := gwIsoF_witness om hβ
  refine ⟨A, S, j, hD, hS, hF, gwIsoTC_theorem_3_13 om S j hD hS hF _ _ hβ, q, ?_⟩
  rcases gwIsoTS_G_cases g with rfl | rfl
  · exact absurd rfl hg
  · exact hq

end Witness

end GWMemoir
