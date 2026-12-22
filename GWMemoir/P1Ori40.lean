import GWMemoir.P1Ori39
import GWMemoir.P1Fin8
import GWMemoir.P1BunV7

/-!
# Evaluations of the glued stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: the natural orientation) and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

A glued stable map `x` with three marked points has a value `T_z(x) ∈ S²` at every `z ∈ S²`, after
the domain is identified with `S²` by its marked points.  These values are preserved by all
morphisms of the model.

* `p1olEvS`, `p1olEvS_iso`: the evaluations and their invariance under isomorphisms;
* `p1olT`, `p1olT_mor`: the evaluations on the objects of the model;
* `P1olIsEv`: `J` is the complex structure characterized by the evaluations at `x`;
* `P1olEvLoc`: local data `P1olAt` at the smooth glued points of the nodal charts;
* `P1olEvSm`: on `O_sm` the structure `j ⊕ C_ξ⁻¹ j C_ξ` is the one of the evaluations;
* **`p1ol_nodal_of_ev`**: `P1okNodal` from `P1olEvSm` and `P1olEvLoc`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

universe u

/-! ## 1. The evaluations of a stable map with domain `S²` -/

section Stable

variable {d : ℝ}

/-- **`T_z(α) = u(φ⁻¹ z)`** in `ℝ³`, for a stable map `α = [u]` with `φ : dom u ≅ S²`; `0` if the
domain is not `S²`. -/
def p1olEvS (α : StableMap omS2 3 3 d) (z : S2) : E3 := by
  classical
  exact if h : Nonempty (α.dom.Iso sphere3) then ((α.u (h.some.symm.φ z) : S2) : E3) else 0

/-- The identification of the domain with `S²` is unique. -/
theorem p1ol_iso_sub {α : StableMap omS2 3 3 d} (φ ψ : α.dom.Iso sphere3) (z : S2) :
    φ.symm.φ z = ψ.symm.φ z := by
  have h := sphere3_iso_apply (φ.symm.trans ψ) z
  have h' : ψ.φ (φ.symm.φ z) = z := h
  exact (ψ.φ.symm_apply_apply (φ.symm.φ z)).symm.trans (congrArg ψ.φ.symm h')

theorem p1olEvS_eq {α : StableMap omS2 3 3 d} (φ : α.dom.Iso sphere3) (z : S2) :
    p1olEvS α z = ((α.u (φ.symm.φ z) : S2) : E3) := by
  have h : Nonempty (α.dom.Iso sphere3) := ⟨φ⟩
  rw [p1olEvS, dif_pos h, p1ol_iso_sub h.some φ z]

/-- **Isomorphic stable maps have the same evaluations.** -/
theorem p1olEvS_iso {α β : StableMap omS2 3 3 d} (f : α.Iso β) (z : S2) :
    p1olEvS α z = p1olEvS β z := by
  by_cases h : Nonempty (α.dom.Iso sphere3)
  · obtain ⟨φ⟩ := h
    rw [p1olEvS_eq φ, p1olEvS_eq (f.symm.φ.trans φ)]
    exact congrArg Subtype.val (f.comm (φ.symm.φ z)).symm
  · have h' : ¬ Nonempty (β.dom.Iso sphere3) := fun ⟨φ⟩ => h ⟨f.φ.trans φ⟩
    rw [p1olEvS, p1olEvS, dif_neg h, dif_neg h']

end Stable

/-! ## 2. Complex structures from evaluations, given over a part of `R` -/

section Ep

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] {E : EpStrongBundle X B}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : Obj → W} {S : Type} {j : V → V → V} {T : S → Obj → V}
  {JKx : ∀ x (hs : x ∈ X.PObj.smoothSet), ↥(orPt B x hs).K →L[ℝ] ↥(orPt B x hs).K}

/-- **`J` is the structure of the evaluations at `x`**: the derivatives `dT_z(x)` exist, separate the
points of `T_xX`, and satisfy `dT_z(x)(J v) = j_{T_z(x)}(dT_z(x) v)`. -/
structure P1olIsEv (j : V → V → V) (T : S → Obj → V) (x : Obj) (hs : x ∈ X.PObj.smoothSet)
    (JT : ↥(orPt B x hs).T → ↥(orPt B x hs).T) : Prop where
  ex : ∀ z, ∃ L : ↥(orPt B x hs).T → V, P1olEv (orPt B x hs) (T z) L
  sep : ∀ w w', (∀ (z : S) (L : ↥(orPt B x hs).T → V), P1olEv (orPt B x hs) (T z) L →
    L w = L w') → w = w'
  isJ : P1olIsJ (B := B) j T x hs JT

/-- **Complex structures over `R` which extend given ones over `S₀`**: if the structures `𝒥` over
`S₀` are those of the evaluations, and there are local data at the smooth points of `R` off `S₀`,
then there are complex structures over `R` which agree with `𝒥` over `S₀` and have local data at the
smooth points of `R` off `S₀`. -/
theorem p1ol_extend_cxStr {R S₀ : Set Obj} (hR : IsOpen R)
    (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough) (𝒥 : P1ohCxStr E f S₀)
    (hT : ∀ (z : S) (τ : Mor), X.src τ ∈ R → X.tgt τ ∈ R → T z (X.tgt τ) = T z (X.src τ))
    (hJK : ∀ x hs, x ∈ S₀ → 𝒥.JK x hs = JKx x hs)
    (hK2 : ∀ x hs, x ∈ R → ∀ k, JKx x hs (JKx x hs k) = -k)
    (hKm : ∀ (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') hs hs', x ∈ R →
      x' ∈ R → ∀ k, E.morKx σ hx hx' hs hs' (JKx x hs k) = JKx x' hs' (E.morKx σ hx hx' hs hs' k))
    (h𝒥 : ∀ x hs, x ∈ S₀ → P1olIsEv (B := B) j T x hs (𝒥.JT x hs))
    (hA : ∀ x, x ∈ R → x ∉ S₀ → x ∈ X.PObj.smoothSet → Nonempty (P1olAt (f := f) j T JKx x)) :
    ∃ 𝒦 : P1ohCxStr E f R, (∀ x hs, x ∈ S₀ → 𝒦.JT x hs = 𝒥.JT x hs) ∧ 𝒦.JK = JKx ∧
      ∀ x, x ∈ R → x ∉ S₀ → x ∈ X.PObj.smoothSet → P1olLoc 𝒦 x := by
  classical
  let JT : ∀ x (hs : x ∈ X.PObj.smoothSet), ↥(orPt B x hs).T →L[ℝ] ↥(orPt B x hs).T :=
    fun x hs => if hx : x ∈ R ∧ x ∉ S₀ then ((hA x hx.1 hx.2 hs).some.exists_J hs hf hsec).choose
      else 𝒥.JT x hs
  have hJT : ∀ x hs (hx : x ∈ R) (hx' : x ∉ S₀),
      JT x hs = ((hA x hx hx' hs).some.exists_J hs hf hsec).choose := fun x hs hx hx' =>
    dif_pos ⟨hx, hx'⟩
  have hJT' : ∀ x hs, x ∈ S₀ → JT x hs = 𝒥.JT x hs := fun x hs hx => dif_neg fun h => h.2 hx
  have hJ : ∀ x hs, x ∈ R → P1olIsEv (B := B) j T x hs (JT x hs) := fun x hs hx => by
    by_cases hx' : x ∈ S₀
    · rw [hJT' x hs hx']; exact h𝒥 x hs hx'
    · have A := (hA x hx hx' hs).some
      rw [hJT x hs hx hx']
      exact ⟨fun z => ⟨_, A.ev_orPt A.mem hs (mem_ball_self A.ρ_pos) z⟩,
        fun w w' h => A.sep A.mem hs (mem_ball_self A.ρ_pos) h,
        ((hA x hx hx' hs).some.exists_J hs hf hsec).choose_spec.1⟩
  refine ⟨⟨JT, JKx, fun x hs hx => ?_, hK2, fun x hs hx => ?_, ?_, hKm⟩, hJT', rfl, ?_⟩
  · by_cases hx' : x ∈ S₀
    · rw [hJT' x hs hx']; exact 𝒥.JT_sq x hs hx'
    · rw [hJT x hs hx hx']; exact ((hA x hx hx' hs).some.exists_J hs hf hsec).choose_spec.2.1
  · by_cases hx' : x ∈ S₀
    · rw [hJT' x hs hx', ← hJK x hs hx']; exact 𝒥.lin x hs hx'
    · obtain ⟨L, hL, hLJ⟩ := ((hA x hx hx' hs).some.exists_J hs hf hsec).choose_spec.2.2
      refine ⟨L, hL, ?_⟩
      rw [hJT x hs hx hx']
      exact p1oh_scPlus_of_cx (orPt B x hs) hs (hK2 x hs hx) hLJ
  · intro σ x x' hx hx' hs hs' hxR hxR' v
    refine (hJ x' hs' hxR').sep _ _ fun z L hL => ?_
    obtain ⟨L₀, hL₀⟩ := (hJ x hs hxR).ex z
    have k := p1olEv_mor E hR (hT z) σ hx hx' hs hs' hxR hxR' hL₀ hL
    rw [(hJ x' hs' hxR').isJ z L hL, k, k, (hJ x hs hxR).isJ z _ hL₀]
    congr 1
    have := hT z σ (hx ▸ hxR) (hx' ▸ hxR')
    rw [hx, hx'] at this
    exact this.symm
  · intro x hx hx' hs
    have A := (hA x hx hx' hs).some
    exact ⟨A.c, A.hc, A.ρ, A.D, A.mem, A.ρ_pos, fun y hy hsy hb hyR =>
      A.read hy hsy hb (hJ y hsy hyR).isJ⟩

end Ep

/-! ## 3. The model -/

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

section Model

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "MX" => p1ohMX D In h322 N hT
local notation "FF" => dbarFunctor (p1gbFb D In h322 hT) (p1gb_proposition_3_39 D In h322 hT)
  (p1gbFibRep D In h322 hT (p1gbAll_chartCR N) k' δ')
  (p1gbFibRep_dbarInDom D In h322 hT (p1gbAll_chartCR N) k' δ') (p1gbCover D In h322 hT)
local notation "RR" => p1ohR D In h322 N hT
local notation "SM" => p1okSm D In h322 N hT

/-- **The evaluations on the model**: `T_z(i, q) = T_z(Ψ_i(q))`. -/
def p1olT (z : S2) (x : (MX).Obj) : E3 := p1olEvS (p1bz7Ob D x.1.down x.2) z

/-- **The evaluations do not change along morphisms.** -/
theorem p1olT_mor (z : S2) (τ : (MX).Mor) :
    p1olT D In h322 N hT z ((MX).X.tgt τ) = p1olT D In h322 N hT z ((MX).X.src τ) := by
  obtain ⟨hr, -⟩ := p1oh_transAct (p1gb_hcov D In h322) hT.choose (p1gb_hG D In h322)
    (p1g2SZ D In h322) (p1gb_memS D In h322) hT.choose_spec.1 τ rfl rfl 0
    ⟨(MX).E.μ ⟨(τ, ((0 : (MX).P ⁻¹' {(MX).X.src τ}) : (MX).W)), (0 : (MX).P ⁻¹' {(MX).X.src τ}).2⟩,
      (MX).E.P_μ _⟩ rfl
  obtain ⟨f⟩ := (p1bt_rel_iff _ _).1 hr
  exact (p1olEvS_iso f z).symm

variable (J : ∀ i (x : (p1gbΨ D In h322 i).O),
    (p1gbAllB N i).rep.L x →L[ℝ] (p1gbAllB N i).rep.L x)
  (hJ : ∀ y v, J .sm y v = -((1 : ℝ) • p1ordJL D In h322 y v))

/-- **Local data for the evaluations at the smooth glued points of the nodal charts**: at every
smooth point `x` of `R` in a nodal chart there are complex linear operators over a ball of a chart
with full fibres, for the structures with `dT_z(J v) = T_z × dT_z v` on the tangent spaces and
`p1ohJK` on the fibres. -/
def P1olEvLoc : Prop :=
  ∀ x, x ∈ RR → x ∉ SM → x ∈ (MX).X.PObj.smoothSet →
    Nonempty (P1olAt (B := (MX).B) (f := FF) (fun w v => crossL w v)
      (p1olT D In h322 N hT) (p1ohJK D In h322 N hT J) x)

/-- **On `O_sm`** the structure `j ⊕ C_ξ⁻¹ j C_ξ` is the one of the evaluations. -/
def P1olEvSm : Prop :=
  ∀ x hs, x ∈ SM → P1olIsEv (B := (MX).B) (fun w v => crossL w v) (p1olT D In h322 N hT) x hs
      ((p1okCxSm D In h322 N hT k' δ' J 1 (one_mul 1) hJ).JT x hs)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The orientation over the glued points of the nodal charts from the evaluations.** -/
theorem p1ol_nodal_of_ev (hM : P1ohMorK D In h322 N hT J)
    (hm : P1olEvSm D In h322 N hT k' δ' J hJ) (hA : P1olEvLoc D In h322 N hT k' δ' J) :
    P1okNodal D In h322 N hT k' δ' (p1okCxSm D In h322 N hT k' δ' J 1 (one_mul 1) hJ) := by
  obtain ⟨𝒦, h1, h2, h3⟩ := p1ol_extend_cxStr (E := (MX).E) (f := FF)
    (j := fun w v => crossL w v) (T := p1olT D In h322 N hT) (JKx := p1ohJK D In h322 N hT J)
    (p1oh_thin D In h322 N hT).isOpen
    (p1ori_fredholmTame D In h322 N hT k' δ').toIsScFredholmSection
    (p1ori_bump D In h322 N hT).hasScPlusSectionsThrough
    (p1okCxSm D In h322 N hT k' δ' J 1 (one_mul 1) hJ)
    (fun z τ _ _ => p1olT_mor D In h322 N hT z τ) (fun _ _ _ => rfl) (fun x hs _ => hM.1 x hs)
    (fun σ _ _ hx hx' hs hs' _ _ k => hM.2 σ hx hx' hs hs' k) hm hA
  exact p1ol_nodal_of_loc D In h322 N hT k' δ' _ 𝒦 (fun x hs hx => ⟨h1 x hs hx, by rw [h2]; rfl⟩)
    fun x hx hs => h3 x hx.1 hx.2 hs

end Model

end GWMemoir
