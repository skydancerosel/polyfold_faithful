import GWMemoir.GwIsoPairCat
import GWMemoir.GwIsoTransCS

/-!
# Core-smoothness and the uniqueness of Theorem 3.13 for `{Ψ, Ψ'}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (core-smoothness,
pp. 27–28) and Theorem 3.13 (p. 70), for the family `{Ψ, Ψ'}` of `GWMemoir.GwIsoPairCat`:
`Ψ` over the core of the anti-gluing at the self-node, `Ψ'` at the glued torus `S_{a₀}`.

Domain isomorphisms are read on the core `S² \ (D_x ∪ D_y)` for the domains of `Ψ`
(`gwIsoTC_IsCorePt`, as in `GWMemoir.GwIsoTransCS`) and on the torus `T = (ℝ/ℤ)²` through
`Φ_{a₀} : S_{a₀} → T` for the domains of `Ψ'` (`gwIsoPa_IsTorPt`); for `M(Ψ', Ψ)` the targets
`S_a`, `a ≠ 0`, are read through `Φ_a` (`gwIsoPa_IsTorPtF`). On `T` the involution `R` is
`x ↦ -x` (`gwIsoT_Phi_Rsa`).

* `gwIsoPa_germ_unique`: two germs through the same point agree near it when a continuous
  reading separates the two elements of each fibre of `s`.
* **`gwIsoPa_iso_R`**: every isomorphism `S_a → S_{a₀}` (any complex structure `j_P` on
  `S_{a₀}`) intertwines `R_a` and `R_{a₀}`.
* **`gwIsoPa_CS`**: core-smoothness on `gwIsoPa_cat`: for each of the four pairs, the reading
  `(q, x) ↦ φ_q(x)` is sc-smooth on `V × (core or T)`.
* **`gwIsoPa_CS_hat_F`**, **`gwIsoPa_CS_hat_O`**: the germs `q ↦ Ψ̂(g, q)` are core-smooth.
* **`gwIsoPa_unique`**: for every pair `(Ψ_i, Ψ_j)` two core-smooth transition germs through the
  same element agree near its source.
* **`gwIsoPa_thm313_partial`**: Theorem 3.13 for `{Ψ, Ψ'}` with the existence restricted to the
  pairs `(Ψ, Ψ)` and `(Ψ', Ψ')`; `gwIsoPa_witness`: all hypotheses hold.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Germs separated by a reading -/

section Unique

variable {C : GroupoidalCategory.{1}} {Ψ Ψ' : C.Uniformizer}

/-- **Two germs agree near a common point** when a continuous reading `r` of the transition set
takes the values `y` and `ρ(y) ≠ y` on the two elements of a fibre of `s`. -/
theorem gwIsoPa_germ_unique {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (r : Ψ.Trans Ψ' → Y) {ρ : Y → Y} (hρ : Continuous ρ)
    (htwo : ∀ k k' : Ψ.Trans Ψ', k'.src = k.src → k' = k ∨ r k' = ρ (r k))
    (hne : ∀ k, ρ (r k) ≠ r k) {V₁ V₂ : Set Ψ.O} {Φ₁ Φ₂ : Ψ.O → Ψ.Trans Ψ'}
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (hs₁ : ∀ q ∈ V₁, (Φ₁ q).src = q)
    (hs₂ : ∀ q ∈ V₂, (Φ₂ q).src = q) (hc₁ : ContinuousOn (fun q => r (Φ₁ q)) V₁)
    (hc₂ : ContinuousOn (fun q => r (Φ₂ q)) V₂) {q₀ : Ψ.O} (hq₁ : q₀ ∈ V₁) (hq₂ : q₀ ∈ V₂)
    (h₀ : Φ₁ q₀ = Φ₂ q₀) :
    ∃ W : Set Ψ.O, IsOpen W ∧ q₀ ∈ W ∧ W ⊆ V₁ ∩ V₂ ∧ EqOn Φ₁ Φ₂ W := by
  have hc : ContinuousOn (fun q => (r (Φ₂ q), ρ (r (Φ₁ q)))) (V₁ ∩ V₂) :=
    (hc₂.mono inter_subset_right).prodMk (hρ.comp_continuousOn (hc₁.mono inter_subset_left))
  refine ⟨(V₁ ∩ V₂) ∩ (fun q => (r (Φ₂ q), ρ (r (Φ₁ q)))) ⁻¹' (diagonal Y)ᶜ,
    hc.isOpen_inter_preimage (hV₁.inter hV₂) isClosed_diagonal.isOpen_compl,
    ⟨⟨hq₁, hq₂⟩, ?_⟩, inter_subset_left, ?_⟩
  · change r (Φ₂ q₀) ≠ ρ (r (Φ₁ q₀))
    rw [← h₀]
    exact (hne _).symm
  · rintro q ⟨⟨h1, h2⟩, hq⟩
    rcases htwo (Φ₁ q) (Φ₂ q) ((hs₂ q h2).trans (hs₁ q h1).symm) with e | e
    · exact e.symm
    · exact (hq e).elim

/-- The two elements of a fibre of `s` differ by `σ` (Proposition 3.12). -/
theorem gwIsoPa_two_of_transl {Y : Type*} {σ : Ψ'.G} (hG : ∀ g : Ψ'.G, g = 1 ∨ g = σ)
    (r : Ψ.Trans Ψ' → Y) {ρ : Y → Y} (htr : ∀ k, r (transl σ k) = ρ (r k))
    (k k' : Ψ.Trans Ψ') (h : k'.src = k.src) : k' = k ∨ r k' = ρ (r k) := by
  obtain ⟨g, rfl⟩ := exists_transl h
  rcases hG g with rfl | rfl
  · exact Or.inl (transl_one k)
  · exact Or.inr (htr k)

end Unique

/-! ## 2. Readings of domain isomorphisms -/

section Read

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {om : SymplecticForm E E}
  {k : ℕ} {d : ℝ} {Y₁ Y₂ : Type*}

/-- **The reading of a morphism `φ`** through relations `Rs` (on its source domain) and `Rt`
(on its target domain): `z ↦ y` with `φ(x) = x'` for `x ↦ z` and `x' ↦ y`. -/
def gwIsoPa_read [Nonempty Y₂] (Rs : ∀ X : NodalSurface 1, X.S → Y₁ → Prop)
    (Rt : ∀ X : NodalSurface 1, X.S → Y₂ → Prop) (φ : GWMor om 1 k d) (z : Y₁) : Y₂ :=
  Classical.epsilon fun y => ∃ x, Rs φ.1.dom x z ∧ Rt φ.2.1.dom (φ.2.2.φ.φ x) y

lemma gwIsoPa_read_eq [Nonempty Y₂] {Rs : ∀ X : NodalSurface 1, X.S → Y₁ → Prop}
    {Rt : ∀ X : NodalSurface 1, X.S → Y₂ → Prop}
    (hinj : ∀ X x x' z, Rs X x z → Rs X x' z → x = x')
    (hval : ∀ X x y y', Rt X x y → Rt X x y' → y = y') {φ : GWMor om 1 k d} {z : Y₁}
    {x : φ.1.dom.S} {y : Y₂} (h1 : Rs φ.1.dom x z) (h2 : Rt φ.2.1.dom (φ.2.2.φ.φ x) y) :
    gwIsoPa_read Rs Rt φ z = y := by
  obtain ⟨x', h1', h2'⟩ := Classical.epsilon_spec
    (p := fun y => ∃ x, Rs φ.1.dom x z ∧ Rt φ.2.1.dom (φ.2.2.φ.φ x) y) ⟨y, x, h1, h2⟩
  obtain rfl := hinj _ _ _ _ h1' h1
  exact hval _ _ _ _ h2' h2

/-- **The reading of a composite** `ψ ∘ φ`. -/
lemma gwIsoPa_comp_rel {Rs : ∀ X : NodalSurface 1, X.S → Y₁ → Prop}
    {Rt : ∀ X : NodalSurface 1, X.S → Y₂ → Prop} {ψ φ : GWMor om 1 k d} (h : ψ.1 = φ.2.1)
    {z : Y₁} {y y' : Y₂} {x : φ.1.dom.S} (h1 : Rs φ.1.dom x z)
    (h2 : Rt φ.2.1.dom (φ.2.2.φ.φ x) y)
    (h3 : ∀ x', Rt ψ.1.dom x' y → Rt ψ.2.1.dom (ψ.2.2.φ.φ x') y') :
    ∃ x, Rs (GWMor.comp ψ φ).1.dom x z ∧
      Rt (GWMor.comp ψ φ).2.1.dom ((GWMor.comp ψ φ).2.2.φ.φ x) y' := by
  obtain ⟨α, β, f⟩ := φ
  obtain ⟨β', γ, g⟩ := ψ
  change β' = β at h
  subst h
  rw [GWMor.comp_mk]
  exact ⟨x, h1, h3 _ h2⟩

variable {Ob : Set (StableMap om 1 k d)} {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}

/-- In a full subcategory of stable maps, `t ↦ g ∗ t` composes with `Ψ'(g, t(k))`. -/
lemma gwIsoPa_transl_mor {Ψ Ψ' : (gwSub Ob hfin).Uniformizer} (g : Ψ'.G) (e : Ψ.Trans Ψ') :
    (transl g e).mor.1 = GWMor.comp (Ψ'.mor (g, e.tgt)).1 e.mor.1 := by
  have h' : (gwGroupoid om 1 k d).src (Ψ'.mor (g, e.tgt)).1 =
      (gwGroupoid om 1 k d).tgt e.mor.1 :=
    congrArg Subtype.val ((Ψ'.src_mor (g, e.tgt)).trans e.tgt_mor.symm)
  change (((gwGroupoid om 1 k d).fullSub Ob).comp (Ψ'.mor (g, e.tgt)) e.mor).1 = _
  unfold GroupoidStr.fullSub
  dsimp only
  exact congrArg Subtype.val (dif_pos h')

lemma gwIsoPa_transl_src {Ψ Ψ' : (gwSub Ob hfin).Uniformizer} (g : Ψ'.G) (e : Ψ.Trans Ψ') :
    (Ψ'.mor (g, e.tgt)).1.1 = e.mor.1.2.1 :=
  congrArg Subtype.val ((Ψ'.src_mor (g, e.tgt)).trans e.tgt_mor.symm)

lemma gwIsoPa_mor_src {Ψ Ψ' : (gwSub Ob hfin).Uniformizer} (e : Ψ.Trans Ψ') :
    e.mor.1.1 = (Ψ.obj e.src).1 :=
  congrArg Subtype.val e.src_mor

lemma gwIsoPa_mor_tgt {Ψ Ψ' : (gwSub Ob hfin).Uniformizer} (e : Ψ.Trans Ψ') :
    e.mor.1.2.1 = (Ψ'.obj e.tgt).1 :=
  congrArg Subtype.val e.tgt_mor

end Read

/-! ## 3. Points of the torus -/

section Tor

/-- The torus parameter `L = 1`, `ϑ = 0`, which sets the charts of `T`. -/
def gwIsoPa_P1 : GwIsoTP := ⟨1, 0, le_rfl⟩

/-- `T = (ℝ/ℤ)²` with the charts of `gwIsoPa_P1`. -/
abbrev GwIsoPaT : Type := GwIsoTor gwIsoPa_P1

variable {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2)

/-- **The torus points of the domains of `Ψ'`**: `x ∈ X` reads as `t ∈ T` when
`X = (S_{a₀}, j_P)` for some `P` and `Φ_{a₀}(x) = t`. -/
def gwIsoPa_IsTorPt (X : NodalSurface 1) (x : X.S) (t : GwIsoPaT) : Prop :=
  ∃ (P : GwIsoTP) (h : X = gwIsoO_surf ha0 ha P),
    (gwIsoT_Phi a₀ (cast (congrArg NodalSurface.S h) x) : GwIsoPaT) = t

/-- **The torus points of the domains `S_a`, `a ≠ 0`, of `Ψ`**: `x` reads as `Φ_a(x)`. -/
def gwIsoPa_IsTorPtF (X : NodalSurface 1) (x : X.S) (t : GwIsoPaT) : Prop :=
  ∃ (a : ℂ) (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (h : X = gwIsoT_surf ha0' ha'),
    (gwIsoT_Phi a (cast (congrArg NodalSurface.S h) x) : GwIsoPaT) = t

lemma gwIsoPa_IsTorPt_val {X : NodalSurface 1} {x : X.S} {t t' : GwIsoPaT}
    (h1 : gwIsoPa_IsTorPt ha0 ha X x t) (h2 : gwIsoPa_IsTorPt ha0 ha X x t') : t = t' := by
  obtain ⟨P, hX, e⟩ := h1
  obtain ⟨P', hX', e'⟩ := h2
  subst hX
  change (gwIsoT_Phi a₀ x : GwIsoPaT) = t at e
  change (gwIsoT_Phi a₀ x : GwIsoPaT) = t' at e'
  exact e.symm.trans e'

lemma gwIsoPa_IsTorPt_inj {X : NodalSurface 1} {x x' : X.S} {t : GwIsoPaT}
    (h1 : gwIsoPa_IsTorPt ha0 ha X x t) (h2 : gwIsoPa_IsTorPt ha0 ha X x' t) : x = x' := by
  obtain ⟨P, hX, e⟩ := h1
  obtain ⟨P', hX', e'⟩ := h2
  subst hX
  change (gwIsoT_Phi a₀ x : GwIsoPaT) = t at e
  change (gwIsoT_Phi a₀ x' : GwIsoPaT) = t at e'
  exact (gwIsoT_Phi_bijective ha0 ha).1 (e.trans e'.symm)

lemma gwIsoPa_IsTorPt_mk (P : GwIsoTP) (x : (gwIsoO_surf ha0 ha P).S) :
    gwIsoPa_IsTorPt ha0 ha (gwIsoO_surf ha0 ha P) x (gwIsoT_Phi a₀ x) :=
  ⟨P, rfl, rfl⟩

lemma gwIsoPa_IsTorPt_of_eq {X : NodalSurface 1} {P : GwIsoTP} (h : X = gwIsoO_surf ha0 ha P)
    (x : X.S) : gwIsoPa_IsTorPt ha0 ha X x (gwIsoT_Phi a₀ (cast (congrArg NodalSurface.S h) x)) :=
  ⟨P, h, rfl⟩

lemma gwIsoPa_IsTorPt_exists {X : NodalSurface 1} {P : GwIsoTP} (h : X = gwIsoO_surf ha0 ha P)
    (t : GwIsoPaT) : ∃ x, gwIsoPa_IsTorPt ha0 ha X x t := by
  subst h
  obtain ⟨x, hx⟩ := (gwIsoT_Phi_bijective ha0 ha).2 t
  exact ⟨x, P, rfl, hx⟩

lemma gwIsoPa_IsTorPtF_val {X : NodalSurface 1} {x : X.S} {t t' : GwIsoPaT}
    (h1 : gwIsoPa_IsTorPtF X x t) (h2 : gwIsoPa_IsTorPtF X x t') : t = t' := by
  obtain ⟨a, ha0', ha', hX, e⟩ := h1
  obtain ⟨b, hb0, hb, hX', e'⟩ := h2
  subst hX
  obtain rfl := gwIsoTC_surf_inj hX'
  change (gwIsoT_Phi a x : GwIsoPaT) = t at e
  change (gwIsoT_Phi a x : GwIsoPaT) = t' at e'
  exact e.symm.trans e'

lemma gwIsoPa_IsTorPtF_inj {X : NodalSurface 1} {x x' : X.S} {t : GwIsoPaT}
    (h1 : gwIsoPa_IsTorPtF X x t) (h2 : gwIsoPa_IsTorPtF X x' t) : x = x' := by
  obtain ⟨a, ha0', ha', hX, e⟩ := h1
  obtain ⟨b, hb0, hb, hX', e'⟩ := h2
  subst hX
  obtain rfl := gwIsoTC_surf_inj hX'
  change (gwIsoT_Phi a x : GwIsoPaT) = t at e
  change (gwIsoT_Phi a x' : GwIsoPaT) = t at e'
  exact (gwIsoT_Phi_bijective ha0' ha').1 (e.trans e'.symm)

lemma gwIsoPa_IsTorPtF_of_eq {X : NodalSurface 1} {a : ℂ} {ha0' : a ≠ 0} {ha' : ‖a‖ < 1 / 2}
    (h : X = gwIsoT_surf ha0' ha') (x : X.S) :
    gwIsoPa_IsTorPtF X x (gwIsoT_Phi a (cast (congrArg NodalSurface.S h) x)) :=
  ⟨a, ha0', ha', h, rfl⟩

lemma gwIsoPa_IsCorePt_exists {X : NodalSurface 1} {a : ℂ} {ha0' : a ≠ 0}
    {ha' : ‖a‖ < 1 / 2} (h : X = gwIsoT_surf ha0' ha') {z : S2} (hz : z ∈ gwIsoTC_core) :
    ∃ x, gwIsoTC_IsCorePt X x z := by
  subst h
  exact ⟨Sum.inl ⟨z, hz⟩, hz, Or.inr ⟨a, ha0', ha', rfl, rfl⟩⟩

/-- The core point `z` of `S_a` is `Sum.inl z`. -/
lemma gwIsoPa_IsCorePt_surf {a : ℂ} {ha0' : a ≠ 0} {ha' : ‖a‖ < 1 / 2}
    {x : (gwIsoT_surf ha0' ha').S} {z : S2} (h : gwIsoTC_IsCorePt (gwIsoT_surf ha0' ha') x z) :
    ∃ hz : z ∈ gwIsoTC_core, x = (Sum.inl ⟨z, hz⟩ : gwIsoT_Sa a) := by
  obtain ⟨hz, ⟨hX, -⟩ | ⟨b, hb0, hb, hX, e⟩⟩ := h
  · exact (gwIsoTC_surf_ne_sphere hX).elim
  · obtain rfl := gwIsoTC_surf_inj hX
    exact ⟨hz, e⟩

lemma gwIsoPa_neg_ne_of_R {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) {x : gwIsoT_Sa a}
    (hx : gwIsoT_Rsa a x ≠ x) : -(gwIsoT_Phi a x : GwIsoPaT) ≠ gwIsoT_Phi a x := by
  intro h
  apply hx
  apply (gwIsoT_Phi_bijective ha0' ha').1
  rw [gwIsoT_Phi_Rsa ha0' ha' x]
  exact h

lemma gwIsoPa_R_pt1 {a : ℂ} :
    gwIsoT_Rsa a (Sum.inl ⟨pt 1, gwIsoTC_pt1_core⟩ : gwIsoT_Sa a) ≠
      Sum.inl ⟨pt 1, gwIsoTC_pt1_core⟩ := by
  intro h
  have h' : (Sum.inl (gwIsoT_Rcore ⟨pt 1, gwIsoTC_pt1_core⟩) : gwIsoT_Sa a) =
      Sum.inl ⟨pt 1, gwIsoTC_pt1_core⟩ := h
  exact gwIsoTC_R_pt1_ne (congrArg Subtype.val (Sum.inl_injective h'))

/-- The base point `t₀ = Φ_{a₀}(e₁)` of `T`, `e₁` the core point `pt 1`. -/
def gwIsoPa_t0 (a : ℂ) : GwIsoPaT := gwIsoT_Phi a (Sum.inl ⟨pt 1, gwIsoTC_pt1_core⟩ : gwIsoT_Sa a)

include ha0 ha in
lemma gwIsoPa_t0_ne : -gwIsoPa_t0 a₀ ≠ gwIsoPa_t0 a₀ :=
  gwIsoPa_neg_ne_of_R ha0 ha gwIsoPa_R_pt1

end Tor

/-! ## 4. Isomorphisms `S_a → S_{a₀}` commute with `R` -/

section IsoR

variable {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2)

/-- **Every isomorphism `S_a → (S_{a₀}, j_P)` intertwines `R_a` and `R_{a₀}`**: `f⁻¹ R_{a₀} f`
is an automorphism of `S_a` other than the identity, hence `R_a`. -/
theorem gwIsoPa_iso_R {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) {P : GwIsoTP}
    (f : (gwIsoT_surf ha0' ha').Iso (gwIsoO_surf ha0 ha P)) (y : gwIsoT_Sa a) :
    f.φ (gwIsoT_Rsa a y) = gwIsoT_Rsa a₀ (f.φ y) := by
  have hP : 1 < (gwIsoT_P a).L := by
    rw [gwIsoT_P_L ha0' ha']
    linarith [four_lt_glLength ha0' ha']
  let g : (gwIsoO_surf ha0' ha' (gwIsoT_P a)).Iso (gwIsoO_surf ha0' ha' (gwIsoT_P a)) :=
    f.trans ((gwIsoO_Rn ha0 ha P).trans f.symm)
  have hg : ∀ y, g.φ y = f.symm.φ ((gwIsoO_Rn ha0 ha P).φ (f.φ y)) := fun _ => rfl
  rcases gwIsoO_aut_cases ha0' ha' hP g with h | h
  · exfalso
    apply gwIsoO_Rn_ne_refl ha0 ha P
    refine NodalSurface.Iso.ext fun z => ?_
    obtain ⟨y, rfl⟩ := f.φ.surjective z
    have e : f.symm.φ ((gwIsoO_Rn ha0 ha P).φ (f.φ y)) = y := by
      have h1 := hg y
      rw [h] at h1
      exact h1.symm
    have e' := congrArg f.φ e
    rw [NodalSurface.Iso.apply_symm_apply] at e'
    exact e'
  · have e : f.symm.φ ((gwIsoO_Rn ha0 ha P).φ (f.φ y)) = gwIsoT_Rsa a y := by
      have h1 := hg y
      rw [h] at h1
      exact h1.symm.trans (gwIsoO_Rn_apply ha0' ha' (gwIsoT_P a) y)
    have e' := congrArg f.φ e
    rw [NodalSurface.Iso.apply_symm_apply, gwIsoO_Rn_apply] at e'
    exact e'.symm

end IsoR

/-! ## 5. The torus with the constant sc-structure; `ℤ/2` on `T` -/

section Sm

/-- `T` as an M-polyfold (constant sc-structure). -/
abbrev gwIsoPa_TPoly : MPolyfold GwIsoPaT :=
  manifoldMPolyfold 𝓘(ℝ, E2) GwIsoPaT (Homeomorph.refl GwIsoPaT)

/-- **A smooth self-map of `T` is sc-smooth** for the constant sc-structure. -/
theorem gwIsoPa_isScSmoothMap_of_contMDiff {f : GwIsoPaT → GwIsoPaT}
    (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f) :
    gwIsoPa_TPoly.IsScSmoothMap gwIsoPa_TPoly f := by
  refine MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ hf.continuous.continuousOn
    fun x _ => ?_
  set e := chartAt E2 x
  set e' := chartAt E2 (f x)
  set φ := manifoldChart 𝓘(ℝ, E2) (Homeomorph.refl GwIsoPaT) e
  set ψ := manifoldChart 𝓘(ℝ, E2) (Homeomorph.refl GwIsoPaT) e'
  set V : Set GwIsoPaT := e.source ∩ f ⁻¹' e'.source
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

/-- `g ∈ ℤ/2` on `T`: `1` is the identity, `σ` is `x ↦ -x`. -/
def gwIsoPa_sgn (g : Multiplicative (ZMod 2)) (t : GwIsoPaT) : GwIsoPaT :=
  if Multiplicative.toAdd g = 0 then t else -t

lemma gwIsoPa_sgn_isScSmooth (g : Multiplicative (ZMod 2)) :
    gwIsoPa_TPoly.IsScSmoothMap gwIsoPa_TPoly (gwIsoPa_sgn g) := by
  by_cases h : Multiplicative.toAdd g = 0
  · rw [show gwIsoPa_sgn g = id from funext fun t => if_pos h]
    exact MPolyfold.isScSmoothMap_id
  · rw [show gwIsoPa_sgn g = fun t => -t from funext fun t => if_neg h]
    exact gwIsoPa_isScSmoothMap_of_contMDiff (gwIsoT_neg_diffeo gwIsoPa_P1).contMDiff

lemma gwIsoPa_sgn_sigma (t : GwIsoPaT) : gwIsoPa_sgn gwIsoTS_σ.down t = -t :=
  if_neg gwIso_one_ne_zero

lemma gwIsoPa_sgn_two (g g' : GwIsoUG) (t : GwIsoPaT) :
    g' = g ∨ gwIsoPa_sgn g'.down t = -gwIsoPa_sgn g.down t := by
  have e1 : Multiplicative.toAdd (1 : GwIsoUG).down = 0 := rfl
  have eσ : Multiplicative.toAdd gwIsoTS_σ.down ≠ 0 := gwIso_one_ne_zero
  rcases gwIsoTS_G_cases g with rfl | rfl <;> rcases gwIsoTS_G_cases g' with rfl | rfl
  · exact Or.inl rfl
  · right
    simp only [gwIsoPa_sgn, if_pos e1, if_neg eσ]
  · right
    simp only [gwIsoPa_sgn, if_pos e1, if_neg eσ, neg_neg]
  · exact Or.inl rfl

lemma gwIsoPa_sgn_ne {t : GwIsoPaT} (ht : -t ≠ t) (g : GwIsoUG) :
    -gwIsoPa_sgn g.down t ≠ gwIsoPa_sgn g.down t := by
  unfold gwIsoPa_sgn
  split_ifs
  · exact ht
  · rw [neg_neg]
    exact ht.symm

/-- **`g ∈ ℤ/2` on `S_a`, read on `T` through `Φ_a`.** -/
lemma gwIsoPa_Phi_dIso {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2)
    (g : Multiplicative (ZMod 2)) (x : gwIsoT_Sa a) :
    (gwIsoT_Phi a ((gwIsoT_dIso ha0' ha' g).φ x) : GwIsoPaT) =
      gwIsoPa_sgn g (gwIsoT_Phi a x) := by
  by_cases h : Multiplicative.toAdd g = 0
  · have e : gwIsoT_dIso ha0' ha' g = NodalSurface.Iso.refl _ := if_pos h
    rw [e]
    exact (if_pos h).symm
  · have e : gwIsoT_dIso ha0' ha' g = gwIsoT_Rn ha0' ha' := if_neg h
    rw [e]
    exact ((congrArg (gwIsoT_Phi a) (gwIsoT_Rn_apply ha0' ha' x)).trans
      (gwIsoT_Phi_Rsa ha0' ha' x)).trans (if_neg h).symm

end Sm

/-! ## 6. The readings of the four transition sets -/

section Pair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "KO" => ScSplicing.core (gwIsoO_splicing S j hD hF hδ0 hβ ha1)
local notation "KK" => ScSplicing.core (gwIsoKS_splicing S j hβ hF hD hδ0)
local notation "PF" => gwIsoF_Psi om S j hD hS hF hδ0 hδ hβ
local notation "PO" => gwIsoO_Psi om S j hD hS hF hδ0 hβ ha0 ha1
local notation "MGF" => gwIsoF_morG om S j hD hS hF hδ0 hδ hβ
local notation "MGO" => gwIsoO_morG om S j hD hS hF hδ0 hβ ha0 ha1
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "ΨF" => gwIsoPa_PsiF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨO" => gwIsoPa_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "UP" => gwIsoPa_UC om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "RT" => gwIsoPa_IsTorPt ha0 (ha)

/-- **`Ψ'(g, q)` on `T`**: a torus point `t` of `Ψ'(q)` goes to `g t` of `Ψ'(g ∗ q)`. -/
lemma gwIsoPa_morO_rel (g : Multiplicative (ZMod 2)) (q' : KO) (x : (MGO g q').1.dom.S)
    (t : GwIsoPaT) (h : RT (MGO g q').1.dom x t) :
    RT (MGO g q').2.1.dom ((MGO g q').2.2.φ.φ x) (gwIsoPa_sgn g t) := by
  have e : t = gwIsoT_Phi a₀ x :=
    gwIsoPa_IsTorPt_val ha0 (ha) h (gwIsoPa_IsTorPt_mk ha0 (ha) (gwIsoO_P a₀ q'.1.1) x)
  subst e
  have e1 := gwIsoO_dIso_apply ha0 (ha) (gwIsoO_P a₀ q'.1.1) g x
  refine ⟨gwIsoO_P a₀ q'.1.1, rfl, ?_⟩
  exact (congrArg (gwIsoT_Phi a₀) e1).trans (gwIsoPa_Phi_dIso ha0 (ha) g x)

/-- **`Ψ(g, q)` on `T`**: a torus point `t` of `Ψ(q) = (S_a, …)` goes to `g t`. -/
lemma gwIsoPa_morF_rel (g : Multiplicative (ZMod 2)) (q : KK) (x : (MGF g q).1.dom.S)
    (t : GwIsoPaT) (h : gwIsoPa_IsTorPtF (MGF g q).1.dom x t) :
    gwIsoPa_IsTorPtF (MGF g q).2.1.dom ((MGF g q).2.2.φ.φ x) (gwIsoPa_sgn g t) := by
  by_cases hq : q.1.1 = 0
  · obtain ⟨a, ha0', ha', hX, -⟩ := h
    have e : (MGF g q).1.dom = sphereNode := by
      rw [gwIsoF_morG_src, gwIsoF_Psi_zero om S j hD hS hF hδ0 hδ hβ hq]
      rfl
    exact (gwIsoTC_surf_ne_sphere (hX.symm.trans e)).elim
  · revert x h
    rw [gwIsoF_morG_ne om S j hD hS hF hδ0 hδ hβ g hq]
    intro x h
    have hlt := gwIsoG_core_lt S j hD hF hδ0 hβ q.2
    have e : t = gwIsoT_Phi q.1.1 x :=
      gwIsoPa_IsTorPtF_val h (gwIsoPa_IsTorPtF_of_eq (ha0' := hq) (ha' := hlt) rfl x)
    subst e
    exact ⟨q.1.1, hq, hlt, rfl, gwIsoPa_Phi_dIso hq hlt g x⟩

lemma gwIsoPa_read_morO (g : Multiplicative (ZMod 2)) (q' : KO) (t : GwIsoPaT) :
    gwIsoPa_read RT RT (MGO g q') t = gwIsoPa_sgn g t := by
  obtain ⟨x, hx⟩ := gwIsoPa_IsTorPt_exists ha0 (ha) (X := (MGO g q').1.dom)
    (P := gwIsoO_P a₀ q'.1.1) rfl t
  exact gwIsoPa_read_eq (Rs := RT) (Rt := RT) (fun _ _ _ _ => gwIsoPa_IsTorPt_inj ha0 (ha))
    (fun _ _ _ _ => gwIsoPa_IsTorPt_val ha0 (ha)) hx
    (gwIsoPa_morO_rel om S j hD hS hF hδ0 hβ ha0 ha1 g q' x t hx)

/-- The domains of an element of `M(Ψ, Ψ')`: `S_a`, `a ≠ 0`, and `(S_{a₀}, j_P)`. -/
lemma gwIsoPa_FO_dom (k : (ΨF).Trans (ΨO)) :
    ∃ (a : ℂ) (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (P : GwIsoTP),
      k.mor.1.1.dom = gwIsoT_surf ha0' ha' ∧ k.mor.1.2.1.dom = gwIsoO_surf ha0 (ha) P := by
  have f := ((gwIsoPa_trans_exists_iff k.src k.tgt).1 ⟨k, rfl, rfl⟩).some
  have hne := gwIsoPa_FO_ne om S j hD hS hF hδ0 hδ hβ ha0 ha1 k.src k.tgt f
  have hlt := gwIsoG_core_lt S j hD hF hδ0 hβ k.src.down.2
  refine ⟨_, hne, hlt, gwIsoO_P a₀ k.tgt.down.1.1, ?_, ?_⟩
  · exact congrArg StableMap.dom ((gwIsoPa_mor_src k).trans
      (gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ hne))
  · exact congrArg StableMap.dom (gwIsoPa_mor_tgt k)

/-- The domains of an element of `M(Ψ', Ψ)`. -/
lemma gwIsoPa_OF_dom (k : (ΨO).Trans (ΨF)) :
    ∃ (a : ℂ) (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (P : GwIsoTP),
      k.mor.1.1.dom = gwIsoO_surf ha0 (ha) P ∧ k.mor.1.2.1.dom = gwIsoT_surf ha0' ha' := by
  have f := ((gwIsoPa_trans_exists_iff k.tgt k.src).1 ⟨k.inv, rfl, rfl⟩).some
  have hne := gwIsoPa_FO_ne om S j hD hS hF hδ0 hδ hβ ha0 ha1 k.tgt k.src f
  have hlt := gwIsoG_core_lt S j hD hF hδ0 hβ k.tgt.down.2
  refine ⟨_, hne, hlt, gwIsoO_P a₀ k.src.down.1.1, ?_, ?_⟩
  · exact congrArg StableMap.dom (gwIsoPa_mor_src k)
  · exact congrArg StableMap.dom ((gwIsoPa_mor_tgt k).trans
      (gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ hne))

/-- The reading of `M(Ψ, Ψ)`: `φ(e₁)` on the core. -/
def gwIsoPa_rFF (k : (ΨF).Trans (ΨF)) : S2 := gwIsoTC_coreMap k.mor.1 (pt 1)

/-- The reading of `M(Ψ, Ψ')`: `φ(e₁)` on `T`. -/
def gwIsoPa_rFO (k : (ΨF).Trans (ΨO)) : GwIsoPaT :=
  gwIsoPa_read gwIsoTC_IsCorePt RT k.mor.1 (pt 1)

/-- The reading of `M(Ψ', Ψ')`: `φ(Φ_{a₀}⁻¹ t₀)` on `T`. -/
def gwIsoPa_rOO (k : (ΨO).Trans (ΨO)) : GwIsoPaT :=
  gwIsoPa_read RT RT k.mor.1 (gwIsoPa_t0 a₀)

/-- The reading of `M(Ψ', Ψ)`: `φ(Φ_{a₀}⁻¹ t₀)` on `T` through `Φ_a`. -/
def gwIsoPa_rOF (k : (ΨO).Trans (ΨF)) : GwIsoPaT :=
  gwIsoPa_read RT gwIsoPa_IsTorPtF k.mor.1 (gwIsoPa_t0 a₀)

lemma gwIsoPa_rFF_hat (g : GwIsoUG) (q : (ΨF).O) :
    gwIsoPa_rFF om S j hD hS hF hδ0 hδ hβ ha0 ha1 ((ΨF).hat (g, q)) =
      gwIso_dom g.down (pt 1) :=
  gwIsoTC_coreMap_morG om S j hD hS hF hδ0 hδ hβ g.down q.down gwIsoTC_pt1_core

lemma gwIsoPa_rOO_hat (g : GwIsoUG) (q : (ΨO).O) :
    gwIsoPa_rOO om S j hD hS hF hδ0 hδ hβ ha0 ha1 ((ΨO).hat (g, q)) =
      gwIsoPa_sgn g.down (gwIsoPa_t0 a₀) :=
  gwIsoPa_read_morO om S j hD hS hF hδ0 hβ ha0 ha1 g.down q.down _

lemma gwIsoPa_FF_two (k k' : (ΨF).Trans (ΨF)) (h : k'.src = k.src) :
    k' = k ∨ gwIsoPa_rFF om S j hD hS hF hδ0 hδ hβ ha0 ha1 k' =
      gwIso_R (gwIsoPa_rFF om S j hD hS hF hδ0 hδ hβ ha0 ha1 k) := by
  obtain ⟨g, hg⟩ := gwIsoPa_trans_eq_hat k
  obtain ⟨g', hg'⟩ := gwIsoPa_trans_eq_hat k'
  rw [h] at hg'
  rcases gwIsoTC_dom_eq_or g' g with rfl | e
  · exact Or.inl (hg'.trans hg.symm)
  · right
    rw [(congrArg (gwIsoPa_rFF om S j hD hS hF hδ0 hδ hβ ha0 ha1) hg).trans
        (gwIsoPa_rFF_hat om S j hD hS hF hδ0 hδ hβ ha0 ha1 g k.src),
      (congrArg (gwIsoPa_rFF om S j hD hS hF hδ0 hδ hβ ha0 ha1) hg').trans
        (gwIsoPa_rFF_hat om S j hD hS hF hδ0 hδ hβ ha0 ha1 g' k.src)]
    exact e

lemma gwIsoPa_FF_ne (k : (ΨF).Trans (ΨF)) :
    gwIso_R (gwIsoPa_rFF om S j hD hS hF hδ0 hδ hβ ha0 ha1 k) ≠
      gwIsoPa_rFF om S j hD hS hF hδ0 hδ hβ ha0 ha1 k := by
  obtain ⟨g, hg⟩ := gwIsoPa_trans_eq_hat k
  rw [(congrArg (gwIsoPa_rFF om S j hD hS hF hδ0 hδ hβ ha0 ha1) hg).trans
    (gwIsoPa_rFF_hat om S j hD hS hF hδ0 hδ hβ ha0 ha1 g k.src)]
  exact gwIsoTC_R_dom_ne g

lemma gwIsoPa_OO_two (k k' : (ΨO).Trans (ΨO)) (h : k'.src = k.src) :
    k' = k ∨ gwIsoPa_rOO om S j hD hS hF hδ0 hδ hβ ha0 ha1 k' =
      -gwIsoPa_rOO om S j hD hS hF hδ0 hδ hβ ha0 ha1 k := by
  obtain ⟨g, hg⟩ := gwIsoPa_trans_eq_hat k
  obtain ⟨g', hg'⟩ := gwIsoPa_trans_eq_hat k'
  rw [h] at hg'
  rcases gwIsoPa_sgn_two g g' (gwIsoPa_t0 a₀) with rfl | e
  · exact Or.inl (hg'.trans hg.symm)
  · right
    rw [(congrArg (gwIsoPa_rOO om S j hD hS hF hδ0 hδ hβ ha0 ha1) hg).trans
        (gwIsoPa_rOO_hat om S j hD hS hF hδ0 hδ hβ ha0 ha1 g k.src),
      (congrArg (gwIsoPa_rOO om S j hD hS hF hδ0 hδ hβ ha0 ha1) hg').trans
        (gwIsoPa_rOO_hat om S j hD hS hF hδ0 hδ hβ ha0 ha1 g' k.src)]
    exact e

lemma gwIsoPa_OO_ne (k : (ΨO).Trans (ΨO)) :
    -gwIsoPa_rOO om S j hD hS hF hδ0 hδ hβ ha0 ha1 k ≠
      gwIsoPa_rOO om S j hD hS hF hδ0 hδ hβ ha0 ha1 k := by
  obtain ⟨g, hg⟩ := gwIsoPa_trans_eq_hat k
  rw [(congrArg (gwIsoPa_rOO om S j hD hS hF hδ0 hδ hβ ha0 ha1) hg).trans
    (gwIsoPa_rOO_hat om S j hD hS hF hδ0 hδ hβ ha0 ha1 g k.src)]
  exact gwIsoPa_sgn_ne (gwIsoPa_t0_ne ha0 (ha)) g

lemma gwIsoPa_FO_val (k : (ΨF).Trans (ΨO)) :
    ∃ x, gwIsoTC_IsCorePt k.mor.1.1.dom x (pt 1) ∧
      RT k.mor.1.2.1.dom (k.mor.1.2.2.φ.φ x) (gwIsoPa_rFO om S j hD hS hF hδ0 hδ hβ ha0 ha1 k) := by
  obtain ⟨a, ha0', ha', P, hX, hY⟩ := gwIsoPa_FO_dom om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
  obtain ⟨x, hx⟩ := gwIsoPa_IsCorePt_exists hX gwIsoTC_pt1_core
  have hy := gwIsoPa_IsTorPt_of_eq ha0 (ha) hY (k.mor.1.2.2.φ.φ x)
  have e := gwIsoPa_read_eq (Rs := gwIsoTC_IsCorePt) (Rt := RT)
    (fun _ _ _ _ => gwIsoTC_IsCorePt_inj) (fun _ _ _ _ => gwIsoPa_IsTorPt_val ha0 (ha)) hx hy
  refine ⟨x, hx, ?_⟩
  change RT _ _ (gwIsoPa_read gwIsoTC_IsCorePt RT k.mor.1 (pt 1))
  rw [e]
  exact hy

lemma gwIsoPa_OF_val (k : (ΨO).Trans (ΨF)) :
    ∃ x, RT k.mor.1.1.dom x (gwIsoPa_t0 a₀) ∧ gwIsoPa_IsTorPtF k.mor.1.2.1.dom
      (k.mor.1.2.2.φ.φ x) (gwIsoPa_rOF om S j hD hS hF hδ0 hδ hβ ha0 ha1 k) := by
  obtain ⟨a, ha0', ha', P, hX, hY⟩ := gwIsoPa_OF_dom om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
  obtain ⟨x, hx⟩ := gwIsoPa_IsTorPt_exists ha0 (ha) hX (gwIsoPa_t0 a₀)
  have hy := gwIsoPa_IsTorPtF_of_eq hY (k.mor.1.2.2.φ.φ x)
  have e := gwIsoPa_read_eq (Rs := RT) (Rt := gwIsoPa_IsTorPtF)
    (fun _ _ _ _ => gwIsoPa_IsTorPt_inj ha0 (ha)) (fun _ _ _ _ => gwIsoPa_IsTorPtF_val) hx hy
  refine ⟨x, hx, ?_⟩
  change gwIsoPa_IsTorPtF _ _ (gwIsoPa_read RT gwIsoPa_IsTorPtF k.mor.1 (gwIsoPa_t0 a₀))
  rw [e]
  exact hy

lemma gwIsoPa_FO_tr (k : (ΨF).Trans (ΨO)) :
    gwIsoPa_rFO om S j hD hS hF hδ0 hδ hβ ha0 ha1 (transl gwIsoTS_σ k) =
      -gwIsoPa_rFO om S j hD hS hF hδ0 hδ hβ ha0 ha1 k := by
  obtain ⟨x, hx, hy⟩ := gwIsoPa_FO_val om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
  have t1 := gwIsoPa_transl_src (Ψ' := (ΨO)) gwIsoTS_σ k
  have h3 : ∀ x', RT (((ΨO).mor (gwIsoTS_σ, k.tgt)).1).1.dom x'
      (gwIsoPa_rFO om S j hD hS hF hδ0 hδ hβ ha0 ha1 k) →
      RT (((ΨO).mor (gwIsoTS_σ, k.tgt)).1).2.1.dom
        ((((ΨO).mor (gwIsoTS_σ, k.tgt)).1).2.2.φ.φ x')
        (-gwIsoPa_rFO om S j hD hS hF hδ0 hδ hβ ha0 ha1 k) := by
    intro x' hx'
    have h4 := gwIsoPa_morO_rel om S j hD hS hF hδ0 hβ ha0 ha1 gwIsoTS_σ.down k.tgt.down x' _
      hx'
    rw [gwIsoPa_sgn_sigma] at h4
    exact h4
  obtain ⟨x2, h1, h2⟩ := gwIsoPa_comp_rel (Rs := gwIsoTC_IsCorePt) (Rt := RT) t1 hx hy h3
  have e2 := gwIsoPa_read_eq (Rs := gwIsoTC_IsCorePt) (Rt := RT)
    (fun _ _ _ _ => gwIsoTC_IsCorePt_inj) (fun _ _ _ _ => gwIsoPa_IsTorPt_val ha0 (ha)) h1 h2
  have e3 := gwIsoPa_transl_mor (Ψ' := (ΨO)) gwIsoTS_σ k
  have e4 := congrArg (fun φ => gwIsoPa_read gwIsoTC_IsCorePt RT φ (pt 1)) e3
  exact e4.trans e2

lemma gwIsoPa_OF_tr (k : (ΨO).Trans (ΨF)) :
    gwIsoPa_rOF om S j hD hS hF hδ0 hδ hβ ha0 ha1 (transl gwIsoTS_σ k) =
      -gwIsoPa_rOF om S j hD hS hF hδ0 hδ hβ ha0 ha1 k := by
  obtain ⟨x, hx, hy⟩ := gwIsoPa_OF_val om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
  have t1 := gwIsoPa_transl_src (Ψ' := (ΨF)) gwIsoTS_σ k
  have h3 : ∀ x', gwIsoPa_IsTorPtF (((ΨF).mor (gwIsoTS_σ, k.tgt)).1).1.dom x'
      (gwIsoPa_rOF om S j hD hS hF hδ0 hδ hβ ha0 ha1 k) →
      gwIsoPa_IsTorPtF (((ΨF).mor (gwIsoTS_σ, k.tgt)).1).2.1.dom
        ((((ΨF).mor (gwIsoTS_σ, k.tgt)).1).2.2.φ.φ x')
        (-gwIsoPa_rOF om S j hD hS hF hδ0 hδ hβ ha0 ha1 k) := by
    intro x' hx'
    have h4 := gwIsoPa_morF_rel om S j hD hS hF hδ0 hδ hβ gwIsoTS_σ.down k.tgt.down x' _
      hx'
    rw [gwIsoPa_sgn_sigma] at h4
    exact h4
  obtain ⟨x2, h1, h2⟩ := gwIsoPa_comp_rel (Rs := RT) (Rt := gwIsoPa_IsTorPtF) t1 hx hy h3
  have e2 := gwIsoPa_read_eq (Rs := RT) (Rt := gwIsoPa_IsTorPtF)
    (fun _ _ _ _ => gwIsoPa_IsTorPt_inj ha0 (ha)) (fun _ _ _ _ => gwIsoPa_IsTorPtF_val) h1 h2
  have e3 := gwIsoPa_transl_mor (Ψ' := (ΨF)) gwIsoTS_σ k
  have e4 := congrArg (fun φ => gwIsoPa_read RT gwIsoPa_IsTorPtF φ (gwIsoPa_t0 a₀)) e3
  exact e4.trans e2

lemma gwIsoPa_FO_ne_gen {X Y : NodalSurface 1} (φ : X.Iso Y) {a : ℂ} {ha0' : a ≠ 0}
    {ha' : ‖a‖ < 1 / 2} (hX : X = gwIsoT_surf ha0' ha') {P : GwIsoTP}
    (hY : Y = gwIsoO_surf ha0 (ha) P) {x : X.S} {t : GwIsoPaT}
    (hx : gwIsoTC_IsCorePt X x (pt 1)) (hy : RT Y (φ.φ x) t) : -t ≠ t := by
  subst hX hY
  obtain ⟨hz, ex⟩ := gwIsoPa_IsCorePt_surf hx
  subst ex
  have e := gwIsoPa_IsTorPt_val ha0 (ha) hy (gwIsoPa_IsTorPt_mk ha0 (ha) P _)
  subst e
  intro h
  have h1 : gwIsoT_Rsa a₀ (φ.φ _) = φ.φ _ :=
    (gwIsoT_Phi_bijective ha0 (ha)).1 ((gwIsoT_Phi_Rsa ha0 (ha) _).trans h)
  have h2 := φ.φ.injective ((gwIsoPa_iso_R ha0 (ha) ha0' ha' φ _).trans h1)
  exact gwIsoPa_R_pt1 h2

lemma gwIsoPa_OF_ne_gen {X Y : NodalSurface 1} (φ : X.Iso Y) {P : GwIsoTP}
    (hX : X = gwIsoO_surf ha0 (ha) P) {a : ℂ} {ha0' : a ≠ 0} {ha' : ‖a‖ < 1 / 2}
    (hY : Y = gwIsoT_surf ha0' ha') {x : X.S} {t : GwIsoPaT}
    (hx : RT X x (gwIsoPa_t0 a₀)) (hy : gwIsoPa_IsTorPtF Y (φ.φ x) t) : -t ≠ t := by
  subst hX hY
  have ex : x = Sum.inl ⟨pt 1, gwIsoTC_pt1_core⟩ :=
    gwIsoPa_IsTorPt_inj ha0 (ha) hx (gwIsoPa_IsTorPt_mk ha0 (ha) P _)
  subst ex
  have ey := gwIsoPa_IsTorPtF_val hy (gwIsoPa_IsTorPtF_of_eq (ha0' := ha0') (ha' := ha') rfl _)
  subst ey
  intro h
  have h1 : gwIsoT_Rsa a (φ.φ _) = φ.φ _ :=
    (gwIsoT_Phi_bijective ha0' ha').1 ((gwIsoT_Phi_Rsa ha0' ha' _).trans h)
  set x : gwIsoT_Sa a₀ := Sum.inl ⟨pt 1, gwIsoTC_pt1_core⟩
  have h2 := gwIsoPa_iso_R ha0 (ha) ha0' ha' φ.symm (φ.φ x)
  have h5 : gwIsoT_Rsa a₀ x = x :=
    (congrArg (gwIsoT_Rsa a₀) (NodalSurface.Iso.symm_apply_apply φ x).symm).trans
      (h2.symm.trans ((congrArg φ.symm.φ h1).trans (NodalSurface.Iso.symm_apply_apply φ x)))
  exact gwIsoPa_R_pt1 h5

lemma gwIsoPa_FO_rne (k : (ΨF).Trans (ΨO)) :
    -gwIsoPa_rFO om S j hD hS hF hδ0 hδ hβ ha0 ha1 k ≠
      gwIsoPa_rFO om S j hD hS hF hδ0 hδ hβ ha0 ha1 k := by
  obtain ⟨a, ha0', ha', P, hX, hY⟩ := gwIsoPa_FO_dom om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
  obtain ⟨x, hx, hy⟩ := gwIsoPa_FO_val om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
  exact gwIsoPa_FO_ne_gen hF ha0 ha1 k.mor.1.2.2.φ hX hY hx hy

lemma gwIsoPa_OF_rne (k : (ΨO).Trans (ΨF)) :
    -gwIsoPa_rOF om S j hD hS hF hδ0 hδ hβ ha0 ha1 k ≠
      gwIsoPa_rOF om S j hD hS hF hδ0 hδ hβ ha0 ha1 k := by
  obtain ⟨a, ha0', ha', P, hX, hY⟩ := gwIsoPa_OF_dom om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
  obtain ⟨x, hx, hy⟩ := gwIsoPa_OF_val om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
  exact gwIsoPa_OF_ne_gen hF ha0 ha1 k.mor.1.2.2.φ hX hY hx hy

end Pair

/-! ## 7. Core-smoothness and Theorem 3.13 -/

section Thm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "ΨF" => gwIsoPa_PsiF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨO" => gwIsoPa_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "UP" => gwIsoPa_UC om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "RT" => gwIsoPa_IsTorPt ha0 (ha)

/-- **Core-smoothness** (memoir pp. 27–28) on `gwIsoPa_cat`: the domain isomorphisms of a germ
`q ↦ Φ(q)`, read on the core of the domains of `Ψ` and on `T` for the domains of `Ψ'`, form
an sc-smooth family `(q, x) ↦ φ_q(x)` on `V × (S² \ (D_x ∪ D_y))` (source `Ψ`) or `V × T`
(source `Ψ'`). -/
def gwIsoPa_CS : CSPred (UP) := fun Ψ Ψ' Φ V =>
  (Ψ.1 = ΨF → Ψ'.1 = ΨF →
    letI := MPolyfold.paracompactSpace_prod Ψ.1.P gwIsoTC_S2Poly
    (Ψ.1.P.prod gwIsoTC_S2Poly).IsScSmoothOn gwIsoTC_S2Poly
      (fun x => gwIsoTC_coreMap (Φ x.1).mor.1 x.2) (V ×ˢ gwIsoTC_core)) ∧
  (Ψ.1 = ΨF → Ψ'.1 = ΨO →
    letI := MPolyfold.paracompactSpace_prod Ψ.1.P gwIsoTC_S2Poly
    (Ψ.1.P.prod gwIsoTC_S2Poly).IsScSmoothOn gwIsoPa_TPoly
      (fun x => gwIsoPa_read gwIsoTC_IsCorePt RT (Φ x.1).mor.1 x.2) (V ×ˢ gwIsoTC_core)) ∧
  (Ψ.1 = ΨO → Ψ'.1 = ΨO →
    letI := MPolyfold.paracompactSpace_prod Ψ.1.P gwIsoPa_TPoly
    (Ψ.1.P.prod gwIsoPa_TPoly).IsScSmoothOn gwIsoPa_TPoly
      (fun x => gwIsoPa_read RT RT (Φ x.1).mor.1 x.2) (V ×ˢ univ)) ∧
  (Ψ.1 = ΨO → Ψ'.1 = ΨF →
    letI := MPolyfold.paracompactSpace_prod Ψ.1.P gwIsoPa_TPoly
    (Ψ.1.P.prod gwIsoPa_TPoly).IsScSmoothOn gwIsoPa_TPoly
      (fun x => gwIsoPa_read RT gwIsoPa_IsTorPtF (Φ x.1).mor.1 x.2) (V ×ˢ univ))

local notation "CSP" => gwIsoPa_CS om S j hD hS hF hδ0 hδ hβ ha0 ha1

lemma gwIsoPa_cont_slice {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X × Y → Z} {V : Set X} {s : Set Y} (hf : ContinuousOn f (V ×ˢ s))
    {y : Y} (hy : y ∈ s) : ContinuousOn (fun q => f (q, y)) V :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hq => ⟨hq, hy⟩

/-- **The germs `q ↦ Ψ̂(g, q)` are core-smooth** on every open set: on the core they read as
`(q, z) ↦ g z`. -/
theorem gwIsoPa_CS_hat_F (Ψ : (UP).Unif) (hΨ : Ψ.1 = ΨF) (g : Ψ.1.G) {V : Set Ψ.1.O}
    (hV : IsOpen V) : CSP Ψ Ψ (fun q => Ψ.1.hat (g, q)) V := by
  obtain ⟨Ψ, hm⟩ := Ψ
  change Ψ = ΨF at hΨ
  subst hΨ
  have hne := gwIsoPa_PsiF_ne_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
  refine ⟨fun _ _ => ?_, fun _ h2 => (hne h2).elim, fun h1 _ => (hne h1).elim,
    fun h1 _ => (hne h1).elim⟩
  let _ := MPolyfold.paracompactSpace_prod (ΨF).P gwIsoTC_S2Poly
  have hsm : ((ΨF).P.prod gwIsoTC_S2Poly).IsScSmoothOn gwIsoTC_S2Poly
      (gwIso_dom g.down ∘ Prod.snd) (V ×ˢ gwIsoTC_core) :=
    (MPolyfold.IsScSmoothMap.comp (gwIsoTC_dom_isScSmooth g.down)
      (MPolyfold.isScSmoothMap_snd (ΨF).P gwIsoTC_S2Poly)).mono
      (hV.prod gwIsoTC_isOpen_core) (subset_univ _)
  refine hsm.congr fun x hx => ?_
  exact (gwIsoTC_coreMap_morG om S j hD hS hF hδ0 hδ hβ g.down x.1.down hx.2).symm

/-- **The germs `q ↦ Ψ'̂(g, q)` are core-smooth** on every open set: on `T` they read as
`(q, t) ↦ ±t`. -/
theorem gwIsoPa_CS_hat_O (Ψ : (UP).Unif) (hΨ : Ψ.1 = ΨO) (g : Ψ.1.G) {V : Set Ψ.1.O}
    (hV : IsOpen V) : CSP Ψ Ψ (fun q => Ψ.1.hat (g, q)) V := by
  obtain ⟨Ψ, hm⟩ := Ψ
  change Ψ = ΨO at hΨ
  subst hΨ
  have hne := gwIsoPa_PsiF_ne_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
  refine ⟨fun h1 _ => (hne h1.symm).elim, fun h1 _ => (hne h1.symm).elim, fun _ _ => ?_,
    fun _ h2 => (hne h2.symm).elim⟩
  let _ := MPolyfold.paracompactSpace_prod (ΨO).P gwIsoPa_TPoly
  have hsm : ((ΨO).P.prod gwIsoPa_TPoly).IsScSmoothOn gwIsoPa_TPoly
      (gwIsoPa_sgn g.down ∘ Prod.snd) (V ×ˢ univ) :=
    (MPolyfold.IsScSmoothMap.comp (gwIsoPa_sgn_isScSmooth g.down)
      (MPolyfold.isScSmoothMap_snd (ΨO).P gwIsoPa_TPoly)).mono
      (hV.prod isOpen_univ) (subset_univ _)
  refine hsm.congr fun x _ => ?_
  exact (gwIsoPa_read_morO om S j hD hS hF hδ0 hβ ha0 ha1 g.down x.1.down x.2).symm

/-- **Uniqueness in Theorem 3.13 for `{Ψ, Ψ'}`**: for every pair `(Ψ_i, Ψ_j)`, two
core-smooth transition germs through `h` agree near `s(h)`. The reading of `φ_q` at one point
(`e₁` on the core, or `t₀` on `T`) takes the values `y` and `R y ≠ y` (or `-y ≠ y`) on the two
elements over `q` and depends continuously on `q`. -/
theorem gwIsoPa_unique (Ψ Ψ' : (UP).Unif) (h : Ψ.1.Trans Ψ'.1) (V₁ : Set Ψ.1.O)
    (Φ₁ : Ψ.1.O → Ψ.1.Trans Ψ'.1) (V₂ : Set Ψ.1.O) (Φ₂ : Ψ.1.O → Ψ.1.Trans Ψ'.1)
    (h₁ : TransGerm UP CSP Ψ Ψ' h V₁ Φ₁) (h₂ : TransGerm UP CSP Ψ Ψ' h V₂ Φ₂) :
    ∃ W : Set Ψ.1.O, IsOpen W ∧ h.src ∈ W ∧ W ⊆ V₁ ∩ V₂ ∧ EqOn Φ₁ Φ₂ W := by
  obtain ⟨Ψ, α, hΨ, hα⟩ := Ψ
  obtain ⟨Ψ', α', hΨ', hα'⟩ := Ψ'
  have e₀ : Φ₁ h.src = Φ₂ h.src := h₁.2.2.1.trans h₂.2.2.1.symm
  rcases hΨ with rfl | rfl <;> rcases hΨ' with rfl | rfl
  · have c₁ := h₁.2.2.2.2.2.1 rfl rfl
    have c₂ := h₂.2.2.2.2.2.1 rfl rfl
    exact gwIsoPa_germ_unique (gwIsoPa_rFF om S j hD hS hF hδ0 hδ hβ ha0 ha1)
      gwIso_R.continuous (gwIsoPa_FF_two om S j hD hS hF hδ0 hδ hβ ha0 ha1)
      (gwIsoPa_FF_ne om S j hD hS hF hδ0 hδ hβ ha0 ha1) h₁.1 h₂.1 h₁.2.2.2.1 h₂.2.2.2.1
      (gwIsoPa_cont_slice c₁.continuousOn gwIsoTC_pt1_core)
      (gwIsoPa_cont_slice c₂.continuousOn gwIsoTC_pt1_core) h₁.2.1 h₂.2.1 e₀
  · have c₁ := h₁.2.2.2.2.2.2.1 rfl rfl
    have c₂ := h₂.2.2.2.2.2.2.1 rfl rfl
    exact gwIsoPa_germ_unique (gwIsoPa_rFO om S j hD hS hF hδ0 hδ hβ ha0 ha1)
      continuous_neg (gwIsoPa_two_of_transl gwIsoTS_G_cases _
        (gwIsoPa_FO_tr om S j hD hS hF hδ0 hδ hβ ha0 ha1))
      (gwIsoPa_FO_rne om S j hD hS hF hδ0 hδ hβ ha0 ha1) h₁.1 h₂.1 h₁.2.2.2.1 h₂.2.2.2.1
      (gwIsoPa_cont_slice c₁.continuousOn gwIsoTC_pt1_core)
      (gwIsoPa_cont_slice c₂.continuousOn gwIsoTC_pt1_core) h₁.2.1 h₂.2.1 e₀
  · have c₁ := h₁.2.2.2.2.2.2.2.2 rfl rfl
    have c₂ := h₂.2.2.2.2.2.2.2.2 rfl rfl
    exact gwIsoPa_germ_unique (gwIsoPa_rOF om S j hD hS hF hδ0 hδ hβ ha0 ha1)
      continuous_neg (gwIsoPa_two_of_transl gwIsoTS_G_cases _
        (gwIsoPa_OF_tr om S j hD hS hF hδ0 hδ hβ ha0 ha1))
      (gwIsoPa_OF_rne om S j hD hS hF hδ0 hδ hβ ha0 ha1) h₁.1 h₂.1 h₁.2.2.2.1 h₂.2.2.2.1
      (gwIsoPa_cont_slice c₁.continuousOn (mem_univ (gwIsoPa_t0 a₀)))
      (gwIsoPa_cont_slice c₂.continuousOn (mem_univ (gwIsoPa_t0 a₀))) h₁.2.1 h₂.2.1 e₀
  · have c₁ := h₁.2.2.2.2.2.2.2.1 rfl rfl
    have c₂ := h₂.2.2.2.2.2.2.2.1 rfl rfl
    exact gwIsoPa_germ_unique (gwIsoPa_rOO om S j hD hS hF hδ0 hδ hβ ha0 ha1)
      continuous_neg (gwIsoPa_OO_two om S j hD hS hF hδ0 hδ hβ ha0 ha1)
      (gwIsoPa_OO_ne om S j hD hS hF hδ0 hδ hβ ha0 ha1) h₁.1 h₂.1 h₁.2.2.2.1 h₂.2.2.2.1
      (gwIsoPa_cont_slice c₁.continuousOn (mem_univ (gwIsoPa_t0 a₀)))
      (gwIsoPa_cont_slice c₂.continuousOn (mem_univ (gwIsoPa_t0 a₀))) h₁.2.1 h₂.2.1 e₀

/-- **Existence in Theorem 3.13 for `(Ψ, Ψ)` and `(Ψ', Ψ')`**: `h = Ψ̂(g, s(h))` extends to the
core-smooth germ `q ↦ Ψ̂(g, q)` on all of `O`. -/
theorem gwIsoPa_exists_self (Ψ : (UP).Unif) (h : Ψ.1.Trans Ψ.1) :
    ∃ V Φ, TransGerm UP CSP Ψ Ψ h V Φ := by
  obtain ⟨g, hg⟩ := gwIsoPa_trans_eq_hat h
  have hs : Ψ.1.P.IsScDiffeoOn Ψ.1.P (fun y => g • y) (fun y => g⁻¹ • y) univ univ :=
    ⟨Ψ.1.smooth_smul g, Ψ.1.smooth_smul g⁻¹, mapsTo_univ _ _, mapsTo_univ _ _,
      fun y _ => inv_smul_smul g y, fun y _ => smul_inv_smul g y⟩
  refine ⟨univ, fun q => Ψ.1.hat (g, q), isOpen_univ, mem_univ _, hg.symm, fun q _ => rfl,
    ⟨fun y => g⁻¹ • y, ?_⟩, ?_⟩
  · have he : (fun q => (Ψ.1.hat (g, q)).tgt) = fun y => g • y := rfl
    rw [he, hs.image_eq]
    exact hs
  · rcases gwIsoPa_unif_cases om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ with hΨ | hΨ
    · exact gwIsoPa_CS_hat_F om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ hΨ g isOpen_univ
    · exact gwIsoPa_CS_hat_O om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ hΨ g isOpen_univ

/-- **Memoir Theorem 3.13 for `{Ψ, Ψ'}`, partial**: uniqueness of core-smooth transition germs
for all four pairs, and existence for the pairs `(Ψ, Ψ)` and `(Ψ', Ψ')`. Existence for
`(Ψ, Ψ')` and `(Ψ', Ψ)` needs the sc-smoothness of `(a, v) ↦ w(a, v)` on an open set
(`GWMemoir.GwIsoPairTrans`), which is not proved here. -/
theorem gwIsoPa_thm313_partial (Ψ Ψ' : (UP).Unif) (h : Ψ.1.Trans Ψ'.1) :
    (Ψ = Ψ' → ∃ V Φ, TransGerm UP CSP Ψ Ψ' h V Φ) ∧
      ∀ V₁ Φ₁ V₂ Φ₂, TransGerm UP CSP Ψ Ψ' h V₁ Φ₁ → TransGerm UP CSP Ψ Ψ' h V₂ Φ₂ →
        ∃ W : Set Ψ.1.O, IsOpen W ∧ h.src ∈ W ∧ W ⊆ V₁ ∩ V₂ ∧ EqOn Φ₁ Φ₂ W := by
  refine ⟨fun e => ?_, gwIsoPa_unique om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ Ψ' h⟩
  subst e
  exact gwIsoPa_exists_self om S j hD hS hF hδ0 hδ hβ ha0 ha1 Ψ h

/-- **`M(Ψ, Ψ')` is not empty**: `Ψ(a₀, 0) ≅ Ψ'(0, 0)`. -/
theorem gwIsoPa_FO_nonempty : Nonempty ((ΨF).Trans (ΨO)) := by
  have hW := gwIsoPa_mem_W ha0 (ha)
  obtain ⟨hD', ht⟩ := gwIsoPa_tmap_self S j hD hS hF hδ0 hβ ha0 ha1 0 (map_zero _)
  have hiso := (gwIsoPa_trans_graph om S j hD hS hF hδ0 hβ ha0 ha1 hW 0
    (gwIsoO_o0 S j hD hF hδ0 hβ ha1)).2 ⟨hD', Or.inl (by rw [ht]; rfl)⟩
  let q : (ΨF).O := ULift.up ⟨(a₀, 0), ha1, map_zero _⟩
  let q' : (ΨO).O := ULift.up (gwIsoO_o0 S j hD hF hδ0 hβ ha1)
  have e : ((ΨF).obj q).1 = _ := gwIsoF_Psi_ne om S j hD hS hF hδ0 hδ hβ (q := q.down) ha0
  have hiso' : Nonempty (StableMap.Iso ((ΨF).obj q).1 ((ΨO).obj q').1) := by
    rw [e]
    exact hiso
  obtain ⟨k, -, -⟩ := (gwIsoPa_trans_exists_iff q q').2 hiso'
  exact ⟨k⟩

end Thm

/-! ## 8. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Witness**: for every symplectic form and cut-off there are an atlas, an `R`-symmetry, a
neck, weights and `a₀ ≠ 0` with all hypotheses; then `gwIsoPa_thm313_partial` applies, and
`M(Ψ, Ψ')` is not empty, so the uniqueness for the mixed pairs is not vacuous. -/
theorem gwIsoPa_witness (om : SymplecticForm E E) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ)
      (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
      Nonempty ((gwIsoPa_PsiF om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ
        ha0 ha1).Trans (gwIsoPa_PsiO om S j hD hS hF nodeWeights_spec.1
          (nodeWeights_spec.2.2 0) hβ ha0 ha1)) := by
  obtain ⟨A, -, ⟨S⟩, hS, hF⟩ := gwIsoKW_exists_atlas (E := E) (fun _ => (0 : E))
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  have hD := gwIsoKD_sectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hF hS
  have ha1 := gwIsoKP_a1_pos (A := A) hF
  set a : ℂ := ((gwIsoKP_a1 A hF / 2 : ℝ) : ℂ)
  have hna : ‖a‖ = gwIsoKP_a1 A hF / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hlt : ‖a‖ < gwIsoKP_a1 A hF := by rw [hna]; linarith
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at hna; linarith
  exact ⟨A, S, j, hD, hS, hF, a, ha0, hlt, gwIsoPa_FO_nonempty om S j hD hS hF
    nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ ha0 hlt⟩

end Witness

end GWMemoir
