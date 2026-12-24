import GWMemoir.G2D3
import GWMemoir.G1YE4
import GWMemoir.G1YC4

/-!
# Pull-back of forms and the maps `T_h` between the fibres of the chart bundles

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (the fibre of `W` and its
morphisms `ξ' ↦ ξ' ∘ Tφ`, pp. 6–8) and §3.6 (pp. 91–98), for stable maps with one marked point.

A uniformizer `Ψ` of the category of stable maps carries the bundle data `G2dBd` of `GWMemoir.G2D3`:
the fibre over `q` is a space `L(q) ⊂ X` of coordinates.  The coordinates are read as forms on the
surface of the object `Ψ(q)`.

* `G2dSig E`: a nodal surface with a form on it; **`G2dRel m s s'`**, for an isomorphism
  `m : α → β` of stable maps: `s` is a form `θ` on `α`, `s'` a form `θ'` on `β` and `θ = m^* θ'`;
  `G2dRel.comp`, `G2dRel.symm`, `G2dRel.unique`.
* **`G2dCh Ψ Φ`**: bundle data with a reading `σ_q : L(q) → {forms on Ψ(q)}`, injective, such that
  the action of `g` is the pull-back by the inverse of `Ψ(g, q) : Ψ(q) → Ψ(g q)`.
* `G2dIso C₁ C₂ h`: over the transition `h` there are sc-operators `S`, `S'`, inverse to each other
  on the fibres, with `σ(ξ) = h^* σ(S ξ)`; `G2dIso.symm`, `G2dIso.of_src`.
* **`G2dLoc C₁ C₂`**: near every transition these operators form families which are sc-smooth in a
  complex parameter, over an sc-diffeomorphism with continuous multiplier.
* `G2dCh.slice`, `G2dLoc.slice`: restriction to a slice.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT BasicConstruction GroupoidStr

noncomputable section

namespace GWMemoir

open Neck

section Rel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {k : ℕ} {d : ℝ}

variable (E) in
/-- **A nodal surface with a form on it.** -/
abbrev G2dSig : Type 1 := Σ X : NodalSurface 1, Form E X

/-- **`θ = m^* θ'`**: `s` is a form on the domain of the source of `m`, `s'` a form on the domain
of the target, and `s` is the pull-back of `s'` by the isomorphism `m`. -/
def G2dRel (m : GWMor om 1 k d) (s s' : G2dSig E) : Prop :=
  ∃ (θ : Form E m.1.dom) (θ' : Form E m.2.1.dom), s = ⟨m.1.dom, θ⟩ ∧ s' = ⟨m.2.1.dom, θ'⟩ ∧
    m.2.2.φ.pullbackForm θ' = θ

theorem G2dRel.comp {m m' : GWMor om 1 k d} (h : m.1 = m'.2.1) {s s' s'' : G2dSig E}
    (h1 : G2dRel m' s s') (h2 : G2dRel m s' s'') : G2dRel (GWMor.comp m m') s s'' := by
  obtain ⟨β, γ, f⟩ := m
  obtain ⟨α, β', g⟩ := m'
  obtain rfl : β = β' := h
  rw [GWMor.comp_mk]
  obtain ⟨θ, θ', rfl, rfl, h3⟩ := h1
  obtain ⟨η, η', h4, rfl, h5⟩ := h2
  have h6 : θ' = η := eq_of_heq (Sigma.mk.inj_iff.1 h4).2
  refine ⟨θ, η', rfl, rfl, ?_⟩
  refine (NodalSurface.Iso.pullbackForm_trans g.φ f.φ η').trans ?_
  refine Eq.trans ?_ h3
  exact congrArg _ (h5.trans h6.symm)

theorem G2dRel.symm {α β : StableMap om 1 k d} {f : StableMap.Iso α β} {s s' : G2dSig E}
    (h : G2dRel (⟨α, β, f⟩ : GWMor om 1 k d) s s') :
    G2dRel (⟨β, α, f.symm⟩ : GWMor om 1 k d) s' s := by
  obtain ⟨θ, θ', rfl, rfl, h3⟩ := h
  refine ⟨θ', θ, rfl, rfl, ?_⟩
  have h4 : f.φ.pullbackForm θ' = θ := h3
  rw [← h4]
  exact pullbackForm_symm_trans f θ'

/-- **A form is determined by its pull-back.** -/
theorem G2dRel.unique {m : GWMor om 1 k d} {s s' s'' : G2dSig E} (h1 : G2dRel m s s')
    (h2 : G2dRel m s s'') : s' = s'' := by
  obtain ⟨θ, θ', rfl, rfl, h3⟩ := h1
  obtain ⟨η, η', h4, rfl, h5⟩ := h2
  have h6 : θ = η := eq_of_heq (Sigma.mk.inj_iff.1 h4).2
  have h7 : θ' = η' := m.2.2.φ.pullbackForm_injective (h3.trans (h6.trans h5.symm))
  rw [h7]

end Rel

section Ch

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {k : ℕ} {d : ℝ} {Ob : Set (StableMap om 1 k d)}
  {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}

/-- The composition of the full subcategory. -/
theorem G2dRel.comp_sub {φ ψ : (gwSub Ob hfin).Mor}
    (h : (gwSub Ob hfin).toGroupoidStr.src φ = (gwSub Ob hfin).toGroupoidStr.tgt ψ)
    {s s' s'' : G2dSig E} (h1 : G2dRel ψ.1 s s') (h2 : G2dRel φ.1 s' s'') :
    G2dRel ((gwSub Ob hfin).toGroupoidStr.comp φ ψ).1 s s'' := by
  have h' : φ.1.1 = ψ.1.2.1 := congrArg Subtype.val h
  exact (g1ye_fullSub_comp (Ob := Ob) φ ψ h').symm ▸ h1.comp h' h2

theorem G2dRel.inv_sub {φ : (gwSub Ob hfin).Mor} {s s' : G2dSig E} (h : G2dRel φ.1 s s') :
    G2dRel ((gwSub Ob hfin).toGroupoidStr.inv φ).1 s' s := G2dRel.symm h

/-- **Bundle data with a reading as forms**: `σ_q ξ` is a form on the surface of `Ψ(q)`, injective
in `ξ ∈ L(q)`, and `Ψ(g, q)^* σ_{g q}(S_g ξ) = σ_q(ξ)`. -/
structure G2dCh (Ψ : (gwSub Ob hfin).Uniformizer) (Φ : GwIsoFormFam) extends G2dBd Ψ Φ where
  /-- The reading as a form. -/
  sg : Ψ.O → Φ.X 0 → G2dSig E
  sg_inj : ∀ q, ∀ ξ ∈ gwIsoFB_L Φ (a q).down.1, ∀ η ∈ gwIsoFB_L Φ (a q).down.1,
    sg q ξ = sg q η → ξ = η
  sg_rel : ∀ (g : Ψ.G) (q : Ψ.O), ∀ ξ ∈ gwIsoFB_L Φ (a q).down.1,
    G2dRel (Ψ.mor (g, q)).1 (sg q ξ) (sg (g • q) (act g 0 ξ))

variable {Ψ₁ Ψ₂ : (gwSub Ob hfin).Uniformizer} {Φ : GwIsoFormFam}

/-- **The operators over a transition `h`**: sc-operators `S : L₁(s h) → L₂(t h)` and `S'`, inverse
to each other on the fibres, with `h^* σ(S ξ) = σ(ξ)`. -/
def G2dOps (C₁ : G2dCh Ψ₁ Φ) (C₂ : G2dCh Ψ₂ Φ) (h : Ψ₁.Trans Ψ₂) (S S' : ScOperator Φ.X Φ.X) :
    Prop :=
  (∀ ξ ∈ gwIsoFB_L Φ (C₁.a h.src).down.1, S 0 ξ ∈ gwIsoFB_L Φ (C₂.a h.tgt).down.1 ∧
      S' 0 (S 0 ξ) = ξ ∧ G2dRel h.mor.1 (C₁.sg h.src ξ) (C₂.sg h.tgt (S 0 ξ))) ∧
    ∀ ξ ∈ gwIsoFB_L Φ (C₂.a h.tgt).down.1, S' 0 ξ ∈ gwIsoFB_L Φ (C₁.a h.src).down.1 ∧
      S 0 (S' 0 ξ) = ξ

/-- There are operators over the transition `h`. -/
def G2dIso (C₁ : G2dCh Ψ₁ Φ) (C₂ : G2dCh Ψ₂ Φ) (h : Ψ₁.Trans Ψ₂) : Prop :=
  ∃ S S', G2dOps C₁ C₂ h S S'

variable {C₁ : G2dCh Ψ₁ Φ} {C₂ : G2dCh Ψ₂ Φ}

theorem G2dIso.symm {h : Ψ₁.Trans Ψ₂} (H : G2dIso C₁ C₂ h) : G2dIso C₂ C₁ h.inv := by
  obtain ⟨S, S', h1, h2⟩ := H
  refine ⟨S', S, fun ξ hξ => ⟨(h2 ξ hξ).1, (h2 ξ hξ).2, ?_⟩, fun ξ hξ =>
    ⟨(h1 ξ hξ).1, (h1 ξ hξ).2.1⟩⟩
  have h3 := (h1 _ (h2 ξ hξ).1).2.2
  rw [(h2 ξ hξ).2] at h3
  exact G2dRel.inv_sub h3

/-- The operators of the action. -/
theorem G2dIso.hat (C₁ : G2dCh Ψ₁ Φ) (g : Ψ₁.G) (q : Ψ₁.O) : G2dIso C₁ C₁ (Ψ₁.hat (g, q)) := by
  refine ⟨C₁.act g, C₁.act g⁻¹, fun ξ hξ => ⟨?_, ?_, C₁.sg_rel g q ξ hξ⟩, fun ξ hξ => ⟨?_, ?_⟩⟩
  · change _ ∈ gwIsoFB_L Φ (C₁.a (g • q)).down.1
    rw [C₁.a_smul]
    exact C₁.act_mem g q ξ hξ
  · rw [← C₁.act_mul, inv_mul_cancel, C₁.act_one]
  · change ξ ∈ gwIsoFB_L Φ (C₁.a (g • q)).down.1 at hξ
    rw [C₁.a_smul] at hξ
    exact C₁.act_mem g⁻¹ q ξ hξ
  · rw [← C₁.act_mul, mul_inv_cancel, C₁.act_one]

theorem G2dIso.self (C₁ : G2dCh Ψ₁ Φ) (h : Ψ₁.Trans Ψ₁) : G2dIso C₁ C₁ h := by
  obtain ⟨⟨g, q⟩, rfl⟩ := Ψ₁.hat_bijective.2 h
  exact .hat C₁ g q

/-- **Operators over one transition from `q` give operators over all transitions from `q`.** -/
theorem G2dIso.of_src {a h : Ψ₁.Trans Ψ₂} (H : G2dIso C₁ C₂ a) (hs : a.src = h.src) :
    G2dIso C₁ C₂ h := by
  obtain ⟨S, S', h1, h2⟩ := H
  obtain ⟨g, hh⟩ := exists_transl hs.symm
  have ht : g • a.tgt = h.tgt := congrArg TransitionSet.tgt hh
  have hL : gwIsoFB_L Φ (C₂.a h.tgt).down.1 = gwIsoFB_L Φ (C₂.a a.tgt).down.1 := by
    rw [← ht, C₂.a_smul]
  refine ⟨(C₂.act g).comp S, S'.comp (C₂.act g⁻¹), fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · have hξ' : ξ ∈ gwIsoFB_L Φ (C₁.a a.src).down.1 := by rw [hs]; exact hξ
    obtain ⟨h3, h4, h5⟩ := h1 ξ hξ'
    refine ⟨?_, ?_, ?_⟩
    · rw [hL]; exact C₂.act_mem g _ _ h3
    · change S' 0 (C₂.act g⁻¹ 0 (C₂.act g 0 (S 0 ξ))) = ξ
      rw [← C₂.act_mul, inv_mul_cancel, C₂.act_one, h4]
    · have h6 := G2dRel.comp_sub (φ := Ψ₂.mor (g, a.tgt)) (ψ := a.mor)
        ((Ψ₂.src_mor _).trans a.tgt_mor.symm) h5 (C₂.sg_rel g a.tgt _ h3)
      rw [ht, hs] at h6
      have h7 : h.mor = (gwSub Ob hfin).toGroupoidStr.comp (Ψ₂.mor (g, a.tgt)) a.mor :=
        (congrArg TransitionSet.mor hh).symm
      rw [h7]
      exact h6
  · rw [hL] at hξ
    obtain ⟨h3, h4⟩ := h2 _ (C₂.act_mem g⁻¹ _ _ hξ)
    refine ⟨by rw [← hs]; exact h3, ?_⟩
    change C₂.act g 0 (S 0 (S' 0 (C₂.act g⁻¹ 0 ξ))) = ξ
    rw [h4, ← C₂.act_mul, mul_inv_cancel, C₂.act_one]

/-- **The local condition**: near every transition `h` there are an sc-diffeomorphism `f`,
transitions `a_q : q → f(q)` with continuous multiplier, an sc-smooth complex parameter `b(q)` and
families `S_b`, `S'_b` of sc-operators, sc-smooth in `b`, such that `S_{b(q)}`, `S'_{b(q)}` are
operators over `a_q`. -/
def G2dLoc (C₁ : G2dCh Ψ₁ Φ) (C₂ : G2dCh Ψ₂ Φ) : Prop :=
  ∀ h : Ψ₁.Trans Ψ₂, ∃ (U : Set Ψ₁.O) (U' : Set Ψ₂.O) (f : Ψ₁.O → Ψ₂.O) (g : Ψ₂.O → Ψ₁.O)
    (c : Ψ₁.O → ℂˣ) (b : Ψ₁.O → ℂ) (B : Set ℂ) (S S' : ℂ → ScOperator Φ.X Φ.X),
    h.src ∈ U ∧ Ψ₁.P.IsScDiffeoOn Ψ₂.P f g U U' ∧ ContinuousOn c U ∧
      Ψ₁.P.IsScSmoothOn (g2dSc (ScBanach.const ℂ)) b U ∧ IsOpen B ∧ MapsTo b U B ∧
      IsScSmooth (E := (ScBanach.const ℂ).prod Φ.X) (F := Φ.X) (famDom Φ.X B)
        (fun p => S p.1 0 p.2) ∧
      IsScSmooth (E := (ScBanach.const ℂ).prod Φ.X) (F := Φ.X) (famDom Φ.X B)
        (fun p => S' p.1 0 p.2) ∧
      ∀ q ∈ U, ∃ a : Ψ₁.Trans Ψ₂, a.src = q ∧ a.tgt = f q ∧ g1ye_lamT a = c q ∧
        G2dOps C₁ C₂ a (S (b q)) (S' (b q))

theorem G2dLoc.iso (H : G2dLoc C₁ C₂) (h : Ψ₁.Trans Ψ₂) : G2dIso C₁ C₂ h := by
  obtain ⟨U, U', f, g, c, b, B, S, S', hU, -, -, -, -, -, -, -, ha⟩ := H h
  obtain ⟨a, h1, -, -, h2⟩ := ha h.src hU
  exact G2dIso.of_src ⟨_, _, h2⟩ h1

/-! ### Slices -/

/-- **The restriction to a slice.** -/
def G2dCh.slice (C₁ : G2dCh Ψ₁ Φ) (s : G1ycSl Ψ₁) : G2dCh s.unif Φ where
  a v := C₁.a (show s.V from v).1
  a_smooth := C₁.a_smooth.comp (MPolyfold.isScSmoothMap_subtypeVal s.isOpen)
  a_smul g v := C₁.a_smul (show s.H from g).1 (show s.V from v).1
  act g := C₁.act (show s.H from g).1
  act_one := C₁.act_one
  act_mul g h := C₁.act_mul (show s.H from g).1 (show s.H from h).1
  act_mem g v := C₁.act_mem (show s.H from g).1 (show s.V from v).1
  sg v := C₁.sg (show s.V from v).1
  sg_inj v := C₁.sg_inj (show s.V from v).1
  sg_rel g v := C₁.sg_rel (show s.H from g).1 (show s.V from v).1

/-- **The local condition passes to a slice.** -/
theorem G2dLoc.slice (H : G2dLoc C₁ C₂) (s : G1ycSl Ψ₁) : G2dLoc (C₁.slice s) C₂ := by
  intro h
  let h' : Ψ₁.Trans Ψ₂ := ⟨(show s.V from h.src).1, h.mor, h.tgt, h.src_mor, h.tgt_mor⟩
  obtain ⟨U, U', f, g, c, b, B, S, S', hU, hfg, hc, hb, hB, hbB, hS, hS', ha⟩ := H h'
  have dd := (MPolyfold.isScDiffeoOn_subtypeVal (P := Ψ₁.P) s.isOpen).comp_inter hfg
  have hU0 : ∀ v : s.V, v ∈ univ ∩ Subtype.val ⁻¹' U ↔ v.1 ∈ U := fun v =>
    ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  refine ⟨_, _, _, _, fun v => c (show s.V from v).1, fun v => b (show s.V from v).1, B, S, S',
    (hU0 (show s.V from h.src)).2 hU, dd, ?_, ?_, hB, fun v hv => hbB ((hU0 v).1 hv), hS, hS',
    fun v hv => ?_⟩
  · exact hc.comp continuous_subtype_val.continuousOn fun v hv => (hU0 v).1 hv
  · exact MPolyfold.IsScSmoothOn.comp hb
      ((MPolyfold.isScSmoothMap_subtypeVal s.isOpen).mono dd.isScSmoothOn.isOpen (subset_univ _))
      fun v hv => (hU0 v).1 hv
  · obtain ⟨a, h1, h2, h3, h4⟩ := ha _ ((hU0 v).1 hv)
    obtain ⟨p, m, p', hm, hm'⟩ := a
    obtain rfl : p = (show s.V from v).1 := h1
    exact ⟨⟨v, m, p', hm, hm'⟩, rfl, h2, h3, h4⟩

end Ch

end GWMemoir
