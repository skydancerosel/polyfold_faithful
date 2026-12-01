import GWMemoir.GwIsoPairClosedG

/-!
# Readings of translates and composites in `gwIsoPb_cat`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (core-smoothness,
pp. 27–28) and Proposition 3.12 (p. 69), for the family `{Ψ = gwIsoLF_unif, Ψ' = gwIsoO_unif}`
on `gwIsoPb_cat`: how the readings of `gwIsoPb_CS` behave under translation by `ℤ/2` and
under composition.

* **`gwIsoPc_t0_eq`**: the base point `t₀ = Φ_a(e₁)` of `T` does not depend on `a`
  (`e₁` has the cylinder coordinate `s = 0`).
* `gwIsoPc_comp_mor`, `gwIsoPc_comp_rel3`: the morphism of a composite in `gwSub` and its
  readings.
* `gwIsoPc_FO_transl`, `gwIsoPc_OF_transl`: translation by `g` reads as `t ↦ ±t` after the
  reading.
* `gwIsoPc_FFO_read`, `gwIsoPc_OOF_read`: precomposition with `Ψ̂(g, q)` reads as `g` before
  the reading.
* **`gwIsoPc_FOF_read`**: for `k ∈ M(Ψ, Ψ')` and `k' ∈ M(Ψ', Ψ)`, the reading of `k'` at the
  reading of `k` at `e₁` is `±t₀`, the sign being the group element of `k' ∘ k`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The base point of `T` -/

/-- **`t₀ = Φ_a(e₁)` does not depend on `a`**: `e₁` has the cylinder coordinate `s = 0`, and
`κ(0, t)` does not involve the torus parameters. -/
lemma gwIsoPc_t0_eq (a b : ℂ) : gwIsoPa_t0 a = gwIsoPa_t0 b := by
  have e : (gwIsoT_q (nodeU_chart (pt 1))).1 + 1 = 0 := by
    rw [nodeU_chart_pt1]
    simp [gwIsoT_q]
  have h : ∀ c : ℂ, gwIsoPa_t0 c = ((((0 : ℝ) : UnitAddCircle),
      (gwIsoT_q (nodeU_chart (pt 1))).2 - (((0 : ℝ)) : UnitAddCircle)) : GwIsoPaT) := by
    intro c
    have hc : gwIsoT_coord c (Sum.inl ⟨pt 1, gwIsoTC_pt1_core⟩) =
        (0, (gwIsoT_q (nodeU_chart (pt 1))).2) := Prod.ext e rfl
    change gwIsoT_kap _ (gwIsoT_coord c _) = _
    rw [hc]
    simp only [gwIsoT_kap, zero_div, mul_zero]
    rfl
  rw [h a, h b]

/-- **The shears leave `t₀` unchanged**: its first coordinate is `0`. -/
lemma gwIsoPc_sh_t0 (m : ℤ) (a : ℂ) : gwIsoPa_sh m (gwIsoPa_t0 a) = gwIsoPa_t0 a := by
  have e : (gwIsoT_q (nodeU_chart (pt 1))).1 + 1 = 0 := by
    rw [nodeU_chart_pt1]
    simp [gwIsoT_q]
  have hc : gwIsoT_coord a (Sum.inl ⟨pt 1, gwIsoTC_pt1_core⟩) =
      (0, (gwIsoT_q (nodeU_chart (pt 1))).2) := Prod.ext e rfl
  have h1 : (gwIsoPa_t0 a).1 = 0 := by
    change (gwIsoT_kap _ (gwIsoT_coord a _)).1 = 0
    rw [hc]
    simp only [gwIsoT_kap, zero_div]
    rfl
  refine Prod.ext rfl ?_
  change (gwIsoPa_t0 a).2 - m • (gwIsoPa_t0 a).1 = (gwIsoPa_t0 a).2
  rw [h1, smul_zero, sub_zero]

/-! ## 2. Composites in a full subcategory of stable maps -/

section Comp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {om : SymplecticForm E E}
  {k : ℕ} {d : ℝ} {Ob : Set (StableMap om 1 k d)}
  {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}

/-- The morphism of a composite of transitions is the composite of the morphisms. -/
lemma gwIsoPc_comp_mor {Ψ Ψ' Ψ'' : (gwSub Ob hfin).Uniformizer} (a : Ψ'.Trans Ψ'')
    (b : Ψ.Trans Ψ')
    (h : (gwSub Ob hfin).toGroupoidStr.src a.mor = (gwSub Ob hfin).toGroupoidStr.tgt b.mor) :
    (GroupoidStr.TransitionSet.comp a b h).mor.1 = GWMor.comp a.mor.1 b.mor.1 := by
  have h' : (gwGroupoid om 1 k d).src a.mor.1 = (gwGroupoid om 1 k d).tgt b.mor.1 :=
    congrArg Subtype.val h
  change (((gwGroupoid om 1 k d).fullSub Ob).comp a.mor b.mor).1 = _
  unfold GroupoidStr.fullSub
  dsimp only
  exact congrArg Subtype.val (dif_pos h')

lemma gwIsoPc_comp_src {Ψ Ψ' Ψ'' : (gwSub Ob hfin).Uniformizer} (a : Ψ'.Trans Ψ'')
    (b : Ψ.Trans Ψ')
    (h : (gwSub Ob hfin).toGroupoidStr.src a.mor = (gwSub Ob hfin).toGroupoidStr.tgt b.mor) :
    a.mor.1.1 = b.mor.1.2.1 :=
  congrArg Subtype.val h

/-- **The reading of a composite** `ψ ∘ φ` through three relations. -/
lemma gwIsoPc_comp_rel3 {Y₁ Y₂ Y₃ : Type*} {Rs : ∀ X : NodalSurface 1, X.S → Y₁ → Prop}
    {Rm : ∀ X : NodalSurface 1, X.S → Y₂ → Prop} {Rt : ∀ X : NodalSurface 1, X.S → Y₃ → Prop}
    {ψ φ : GWMor om 1 k d} (h : ψ.1 = φ.2.1) {z : Y₁} {y : Y₂} {y' : Y₃} {x : φ.1.dom.S}
    (h1 : Rs φ.1.dom x z) (h2 : Rm φ.2.1.dom (φ.2.2.φ.φ x) y)
    (h3 : ∀ x', Rm ψ.1.dom x' y → Rt ψ.2.1.dom (ψ.2.2.φ.φ x') y') :
    ∃ x, Rs (GWMor.comp ψ φ).1.dom x z ∧
      Rt (GWMor.comp ψ φ).2.1.dom ((GWMor.comp ψ φ).2.2.φ.φ x) y' := by
  obtain ⟨α, β, f⟩ := φ
  obtain ⟨β', γ, g⟩ := ψ
  change β' = β at h
  subst h
  rw [GWMor.comp_mk]
  exact ⟨x, h1, h3 _ h2⟩

end Comp

/-- A composite with `Ψ̂(g, t(b))` is the translate of `b`. -/
lemma gwIsoPc_comp_hat_eq {C : GroupoidalCategory.{1}} {Ψ Ψ' : C.Uniformizer}
    {a : Ψ'.Trans Ψ'} {b : Ψ.Trans Ψ'}
    (h : C.toGroupoidStr.src a.mor = C.toGroupoidStr.tgt b.mor) {g : Ψ'.G}
    (e : a = Ψ'.hat (g, b.tgt)) : GroupoidStr.TransitionSet.comp a b h = transl g b := by
  subst e
  rfl

/-! ## 3. The readings in `gwIsoPb_cat` -/

section Read

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "KK" => ScSplicing.core (gwIsoLS_splicing S j hβ hF hD hδ0)
local notation "MGF" => gwIsoLF_morG om S j hD hS hF hδ0 hδ hβ
local notation "ha" => gwIsoKP_a1_half hF ha1
local notation "CP" => gwIsoPb_cat om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨF" => gwIsoPb_PsiF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨO" => gwIsoPb_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "RT" => gwIsoPa_IsTorPt ha0 (ha)
local notation "RFO" => gwIsoPa_read gwIsoTC_IsCorePt RT
local notation "ROF" => gwIsoPa_read RT (gwIsoPb_IsTorPtB a₀)

/-- `Ψ(g, q)` on the core: a core point `z` goes to `g z`. -/
lemma gwIsoPc_morF_core (g : Multiplicative (ZMod 2)) (q : KK) {z : S2}
    (hz : z ∈ gwIsoTC_core) :
    ∃ x, gwIsoTC_IsCorePt (MGF g q).1.dom x z ∧
      gwIsoTC_IsCorePt (MGF g q).2.1.dom ((MGF g q).2.2.φ.φ x) (gwIso_dom g z) := by
  by_cases h : q.1.1 = 0
  · rw [gwIsoLF_morG_zero om S j hD hS hF hδ0 hδ hβ g h]
    exact ⟨z, ⟨hz, Or.inl ⟨rfl, rfl⟩⟩,
      ⟨gwIsoTC_dom_core g hz, Or.inl ⟨rfl, gwIsoU_dIso_apply g z⟩⟩⟩
  · rw [gwIsoLF_morG_ne om S j hD hS hF hδ0 hδ hβ g h]
    have hlt := gwIsoLG_core_lt S j hD hF hδ0 hβ q.2
    obtain ⟨hp, e⟩ := gwIsoT_dIso_core h hlt g ⟨z, hz⟩
    exact ⟨(Sum.inl ⟨z, hz⟩ : gwIsoT_Sa q.1.1), ⟨hz, Or.inr ⟨q.1.1, h, hlt, rfl, rfl⟩⟩,
      ⟨hp, Or.inr ⟨q.1.1, h, hlt, rfl, e⟩⟩⟩

/-- The core point `e₁` of `S_a` reads as `t₀` on `T`. -/
lemma gwIsoPc_morF_t0 (g : Multiplicative (ZMod 2)) (q : KK) (hq : q.1.1 ≠ 0)
    (x : (MGF g q).1.dom.S) (h : gwIsoTC_IsCorePt (MGF g q).1.dom x (pt 1)) :
    gwIsoPb_IsTorPtB a₀ (MGF g q).1.dom x (gwIsoPa_t0 a₀) := by
  rw [gwIsoPc_t0_eq a₀ q.1.1, ← gwIsoPc_sh_t0 (round (gwIsoPa_theta a₀ q.1.1 - glTwist q.1.1))]
  revert x h
  rw [gwIsoLF_morG_ne om S j hD hS hF hδ0 hδ hβ g hq]
  intro x h
  have hlt := gwIsoLG_core_lt S j hD hF hδ0 hβ q.2
  obtain ⟨hz, e⟩ := gwIsoPa_IsCorePt_surf (ha0' := hq) (ha' := hlt) h
  subst e
  exact gwIsoPb_IsTorPtB_of_eq a₀ (ha0' := hq) (ha' := hlt) rfl _

/-- The relation of `k ∈ M(Ψ, Ψ')` with its reading at a core point `z`. -/
lemma gwIsoPc_FO_val (k : (ΨF).Trans (ΨO)) {z : S2} (hz : z ∈ gwIsoTC_core) :
    ∃ x, gwIsoTC_IsCorePt k.mor.1.1.dom x z ∧
      RT k.mor.1.2.1.dom (k.mor.1.2.2.φ.φ x) (RFO k.mor.1 z) := by
  obtain ⟨a, ha0', ha', P, hX, hY⟩ := gwIsoPb_FO_dom om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
  obtain ⟨x, hx⟩ := gwIsoPa_IsCorePt_exists hX hz
  have hy := gwIsoPa_IsTorPt_of_eq ha0 (ha) hY (k.mor.1.2.2.φ.φ x)
  have e := gwIsoPa_read_eq (Rs := gwIsoTC_IsCorePt) (Rt := RT)
    (fun _ _ _ _ => gwIsoTC_IsCorePt_inj) (fun _ _ _ _ => gwIsoPa_IsTorPt_val ha0 (ha)) hx hy
  refine ⟨x, hx, ?_⟩
  rw [e]
  exact hy

/-- The relation of `k ∈ M(Ψ', Ψ)` with its reading at `t ∈ T`. -/
lemma gwIsoPc_OF_val (k : (ΨO).Trans (ΨF)) (t : GwIsoPaT) :
    ∃ x, RT k.mor.1.1.dom x t ∧
      gwIsoPb_IsTorPtB a₀ k.mor.1.2.1.dom (k.mor.1.2.2.φ.φ x) (ROF k.mor.1 t) := by
  obtain ⟨a, ha0', ha', P, hX, hY⟩ := gwIsoPb_OF_dom om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
  obtain ⟨x, hx⟩ := gwIsoPa_IsTorPt_exists ha0 (ha) hX t
  have hy := gwIsoPb_IsTorPtB_of_eq a₀ hY (k.mor.1.2.2.φ.φ x)
  have e := gwIsoPa_read_eq (Rs := RT) (Rt := gwIsoPb_IsTorPtB a₀)
    (fun _ _ _ _ => gwIsoPa_IsTorPt_inj ha0 (ha)) (fun _ _ _ _ => gwIsoPb_IsTorPtB_val) hx hy
  refine ⟨x, hx, ?_⟩
  rw [e]
  exact hy

/-- **Translation on `M(Ψ, Ψ')`**: the reading of `transl g k` is `±` the reading of `k`. -/
lemma gwIsoPc_FO_transl (g : (ΨO).G) (k : (ΨF).Trans (ΨO)) {z : S2}
    (hz : z ∈ gwIsoTC_core) :
    RFO (transl g k).mor.1 z = gwIsoPa_sgn g.down (RFO k.mor.1 z) := by
  obtain ⟨x, hx, hy⟩ := gwIsoPc_FO_val om S j hD hS hF hδ0 hδ hβ ha0 ha1 k hz
  have t1 := gwIsoPa_transl_src (Ψ' := (ΨO)) g k
  have h3 : ∀ x', RT ((ΨO).mor (g, k.tgt)).1.1.dom x' (RFO k.mor.1 z) →
      RT ((ΨO).mor (g, k.tgt)).1.2.1.dom (((ΨO).mor (g, k.tgt)).1.2.2.φ.φ x')
        (gwIsoPa_sgn g.down (RFO k.mor.1 z)) := fun x' hx' =>
    gwIsoPb_morO_rel om S j hD hS hF hδ0 hβ ha0 ha1 g.down k.tgt.down x' _ hx'
  obtain ⟨x2, h1, h2⟩ := gwIsoPa_comp_rel (Rs := gwIsoTC_IsCorePt) (Rt := RT) t1 hx hy h3
  have e2 := gwIsoPa_read_eq (Rs := gwIsoTC_IsCorePt) (Rt := RT)
    (fun _ _ _ _ => gwIsoTC_IsCorePt_inj) (fun _ _ _ _ => gwIsoPa_IsTorPt_val ha0 (ha)) h1 h2
  exact (congrArg (fun φ => RFO φ z) (gwIsoPa_transl_mor g k)).trans e2

/-- **Translation on `M(Ψ', Ψ)`**: the reading of `transl g k` is `±` the reading of `k`. -/
lemma gwIsoPc_OF_transl (g : (ΨF).G) (k : (ΨO).Trans (ΨF)) (t : GwIsoPaT) :
    ROF (transl g k).mor.1 t = gwIsoPa_sgn g.down (ROF k.mor.1 t) := by
  obtain ⟨x, hx, hy⟩ := gwIsoPc_OF_val om S j hD hS hF hδ0 hδ hβ ha0 ha1 k t
  have t1 := gwIsoPa_transl_src (Ψ' := (ΨF)) g k
  have h3 : ∀ x', gwIsoPb_IsTorPtB a₀ ((ΨF).mor (g, k.tgt)).1.1.dom x' (ROF k.mor.1 t) →
      gwIsoPb_IsTorPtB a₀ ((ΨF).mor (g, k.tgt)).1.2.1.dom (((ΨF).mor (g, k.tgt)).1.2.2.φ.φ x')
        (gwIsoPa_sgn g.down (ROF k.mor.1 t)) := fun x' hx' =>
    gwIsoPb_morF_rel om S j hD hS hF hδ0 hδ hβ g.down k.tgt.down x' _ hx'
  obtain ⟨x2, h1, h2⟩ := gwIsoPa_comp_rel (Rs := RT) (Rt := gwIsoPb_IsTorPtB a₀) t1 hx hy h3
  have e2 := gwIsoPa_read_eq (Rs := RT) (Rt := gwIsoPb_IsTorPtB a₀)
    (fun _ _ _ _ => gwIsoPa_IsTorPt_inj ha0 (ha)) (fun _ _ _ _ => gwIsoPb_IsTorPtB_val) h1 h2
  exact (congrArg (fun φ => ROF φ t) (gwIsoPa_transl_mor g k)).trans e2

/-- **Precomposition with `Ψ̂(g, q)` on `M(Ψ, Ψ')`**: reads as `g` acting on the core. -/
lemma gwIsoPc_FFO_read (k : (ΨF).Trans (ΨO)) (k₁ : (ΨF).Trans (ΨF))
    (hc : (CP).toGroupoidStr.src k.mor = (CP).toGroupoidStr.tgt k₁.mor) {z : S2}
    (hz : z ∈ gwIsoTC_core) :
    RFO (GroupoidStr.TransitionSet.comp k k₁ hc).mor.1 z =
      RFO k.mor.1 (gwIso_dom (gwIsoPc_g (ΨF) k₁).down z) := by
  have em : k₁.mor.1 = MGF (gwIsoPc_g (ΨF) k₁).down k₁.src.down :=
    (congrArg Subtype.val (gwIsoPc_mor_g k₁)).symm
  have hrel : ∃ x, gwIsoTC_IsCorePt k₁.mor.1.1.dom x z ∧ gwIsoTC_IsCorePt k₁.mor.1.2.1.dom
      (k₁.mor.1.2.2.φ.φ x) (gwIso_dom (gwIsoPc_g (ΨF) k₁).down z) := by
    rw [em]
    exact gwIsoPc_morF_core om S j hD hS hF hδ0 hδ hβ _ _ hz
  obtain ⟨x, hx, hy⟩ := hrel
  obtain ⟨x', hx', hy'⟩ := gwIsoPc_FO_val om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
    (gwIsoTC_dom_core (gwIsoPc_g (ΨF) k₁).down hz)
  have h3 : ∀ x'', gwIsoTC_IsCorePt k.mor.1.1.dom x'' (gwIso_dom (gwIsoPc_g (ΨF) k₁).down z) →
      RT k.mor.1.2.1.dom (k.mor.1.2.2.φ.φ x'')
        (RFO k.mor.1 (gwIso_dom (gwIsoPc_g (ΨF) k₁).down z)) := fun x'' h => by
    rw [gwIsoTC_IsCorePt_inj h hx']
    exact hy'
  obtain ⟨x2, h1, h2⟩ := gwIsoPc_comp_rel3 (Rs := gwIsoTC_IsCorePt) (Rm := gwIsoTC_IsCorePt)
    (Rt := RT) (gwIsoPc_comp_src k k₁ hc) hx hy h3
  rw [gwIsoPc_comp_mor]
  exact gwIsoPa_read_eq (Rs := gwIsoTC_IsCorePt) (Rt := RT)
    (fun _ _ _ _ => gwIsoTC_IsCorePt_inj) (fun _ _ _ _ => gwIsoPa_IsTorPt_val ha0 (ha)) h1 h2

/-- **Precomposition with `Ψ'̂(g, q)` on `M(Ψ', Ψ)`**: reads as `t ↦ ±t` on `T`. -/
lemma gwIsoPc_OOF_read (k : (ΨO).Trans (ΨF)) (k₁ : (ΨO).Trans (ΨO))
    (hc : (CP).toGroupoidStr.src k.mor = (CP).toGroupoidStr.tgt k₁.mor) (t : GwIsoPaT) :
    ROF (GroupoidStr.TransitionSet.comp k k₁ hc).mor.1 t =
      ROF k.mor.1 (gwIsoPa_sgn (gwIsoPc_g (ΨO) k₁).down t) := by
  have em : k₁.mor.1 = gwIsoIU_morG om S j hD hS hF hδ0 hβ ha0 ha1 (gwIsoPc_g (ΨO) k₁).down
      k₁.src.down :=
    (congrArg Subtype.val (gwIsoPc_mor_g k₁)).symm
  have hrel : ∃ x, RT k₁.mor.1.1.dom x t ∧ RT k₁.mor.1.2.1.dom
      (k₁.mor.1.2.2.φ.φ x) (gwIsoPa_sgn (gwIsoPc_g (ΨO) k₁).down t) := by
    rw [em]
    obtain ⟨x, hx⟩ := gwIsoPa_IsTorPt_exists ha0 (ha)
      (X := (gwIsoIU_morG om S j hD hS hF hδ0 hβ ha0 ha1 (gwIsoPc_g (ΨO) k₁).down
        k₁.src.down).1.dom) (P := gwIsoO_P a₀ k₁.src.down.1.1) rfl t
    exact ⟨x, hx, gwIsoPb_morO_rel om S j hD hS hF hδ0 hβ ha0 ha1 _ _ x t hx⟩
  obtain ⟨x, hx, hy⟩ := hrel
  obtain ⟨x', hx', hy'⟩ := gwIsoPc_OF_val om S j hD hS hF hδ0 hδ hβ ha0 ha1 k
    (gwIsoPa_sgn (gwIsoPc_g (ΨO) k₁).down t)
  have h3 : ∀ x'', RT k.mor.1.1.dom x'' (gwIsoPa_sgn (gwIsoPc_g (ΨO) k₁).down t) →
      gwIsoPb_IsTorPtB a₀ k.mor.1.2.1.dom (k.mor.1.2.2.φ.φ x'')
        (ROF k.mor.1 (gwIsoPa_sgn (gwIsoPc_g (ΨO) k₁).down t)) := fun x'' h => by
    rw [gwIsoPa_IsTorPt_inj ha0 (ha) h hx']
    exact hy'
  obtain ⟨x2, h1, h2⟩ := gwIsoPc_comp_rel3 (Rs := RT) (Rm := RT)
    (Rt := gwIsoPb_IsTorPtB a₀) (gwIsoPc_comp_src k k₁ hc) hx hy h3
  rw [gwIsoPc_comp_mor]
  exact gwIsoPa_read_eq (Rs := RT) (Rt := gwIsoPb_IsTorPtB a₀)
    (fun _ _ _ _ => gwIsoPa_IsTorPt_inj ha0 (ha)) (fun _ _ _ _ => gwIsoPb_IsTorPtB_val) h1 h2

/-- **The composite `k' ∘ k`, `k ∈ M(Ψ, Ψ')`, `k' ∈ M(Ψ', Ψ)`**: the reading of `k'` at the
reading of `k` at `e₁` is `±t₀`, with the sign of the group element of `k' ∘ k ∈ M(Ψ, Ψ)`. -/
lemma gwIsoPc_FOF_read (k : (ΨF).Trans (ΨO)) (k' : (ΨO).Trans (ΨF))
    (hc : (CP).toGroupoidStr.src k'.mor = (CP).toGroupoidStr.tgt k.mor) :
    ROF k'.mor.1 (RFO k.mor.1 (pt 1)) = gwIsoPa_sgn
      (gwIsoPc_g (ΨF) (GroupoidStr.TransitionSet.comp k' k hc)).down (gwIsoPa_t0 a₀) := by
  set c := GroupoidStr.TransitionSet.comp k' k hc with hc_def
  obtain ⟨x, hx, hy⟩ := gwIsoPc_FO_val om S j hD hS hF hδ0 hδ hβ ha0 ha1 k gwIsoTC_pt1_core
  obtain ⟨x', hx', hy'⟩ := gwIsoPc_OF_val om S j hD hS hF hδ0 hδ hβ ha0 ha1 k'
    (RFO k.mor.1 (pt 1))
  have h3 : ∀ x'', RT k'.mor.1.1.dom x'' (RFO k.mor.1 (pt 1)) →
      gwIsoPb_IsTorPtB a₀ k'.mor.1.2.1.dom (k'.mor.1.2.2.φ.φ x'')
        (ROF k'.mor.1 (RFO k.mor.1 (pt 1))) := fun x'' h => by
    rw [gwIsoPa_IsTorPt_inj ha0 (ha) h hx']
    exact hy'
  have hrel := gwIsoPc_comp_rel3 (Rs := gwIsoTC_IsCorePt) (Rm := RT)
    (Rt := gwIsoPb_IsTorPtB a₀) (gwIsoPc_comp_src k' k hc) hx hy h3
  rw [← gwIsoPc_comp_mor k' k hc] at hrel
  have em : c.mor.1 = MGF (gwIsoPc_g (ΨF) c).down c.src.down :=
    (congrArg Subtype.val (gwIsoPc_mor_g c)).symm
  have hne : c.src.down.1.1 ≠ 0 := by
    have f := ((gwIsoPa_trans_exists_iff k.src k.tgt).1 ⟨k, rfl, rfl⟩).some
    exact gwIsoPb_FO_ne om S j hD hS hF hδ0 hδ hβ ha0 ha1 k.src k.tgt f
  have key : ∀ φ : GWMor om 1 3 (δ 0), φ = MGF (gwIsoPc_g (ΨF) c).down c.src.down →
      (∃ x, gwIsoTC_IsCorePt φ.1.dom x (pt 1) ∧ gwIsoPb_IsTorPtB a₀ φ.2.1.dom (φ.2.2.φ.φ x)
        (ROF k'.mor.1 (RFO k.mor.1 (pt 1)))) →
      ROF k'.mor.1 (RFO k.mor.1 (pt 1)) =
        gwIsoPa_sgn (gwIsoPc_g (ΨF) c).down (gwIsoPa_t0 a₀) := by
    rintro φ rfl ⟨x, h1, h2⟩
    exact gwIsoPb_IsTorPtB_val h2 (gwIsoPb_morF_rel om S j hD hS hF hδ0 hδ hβ _ _ x _
      (gwIsoPc_morF_t0 om S j hD hS hF hδ0 hδ hβ _ _ hne x h1))
  exact key c.mor.1 em hrel

end Read

end GWMemoir
